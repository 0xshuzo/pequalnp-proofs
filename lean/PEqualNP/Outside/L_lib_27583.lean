import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27583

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

end PEqualNP.Outside.L_lib_27583

open PEqualNP.Outside.L_lib_27583 in
theorem PEqualNP.Outside.L_lib_27583 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 26), (0, 28), (0, 43), (1, 13), (1, 34), (1, 43), (2, 32), (2, 43), (2, 45), (3, 8), (3, 21), (3, 30), (3, 36), (4, 20), (4, 23), (4, 32), (4, 36), (5, 15), (5, 24), (5, 31), (5, 33), (6, 14), (6, 40), (6, 43), (7, 9), (7, 10), (7, 15), (7, 19), (7, 25), (7, 27), (7, 37), (7, 41), (8, 26), (8, 29), (8, 38), (9, 11), (9, 18), (10, 29), (10, 38), (10, 39), (11, 14), (11, 22), (11, 37), (12, 23), (12, 32), (12, 43), (13, 16), (13, 20), (13, 42), (14, 17), (14, 27), (15, 29), (15, 47), (16, 31), (16, 33), (16, 46), (17, 19), (17, 37), (17, 40), (18, 22), (18, 41), (18, 44), (19, 44), (20, 34), (20, 46), (21, 26), (21, 43), (22, 25), (22, 27), (23, 38), (23, 39), (24, 26), (24, 28), (24, 29), (25, 44), (28, 31), (28, 35), (30, 34), (30, 43), (31, 45), (32, 46), (33, 42), (33, 47), (34, 36), (35, 43), (35, 45), (36, 38), (39, 43), (40, 41), (40, 44), (42, 43), (43, 47), (45, 46)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 0) (col0 43) (col0 n)
  have h : ∀ e ∈ [(0, 26), (0, 28), (0, 43), (1, 13), (1, 34), (1, 43), (2, 32), (2, 43), (2, 45), (3, 8), (3, 21), (3, 30), (3, 36), (4, 20), (4, 23), (4, 32), (4, 36), (5, 15), (5, 24), (5, 31), (5, 33), (6, 14), (6, 40), (6, 43), (7, 9), (7, 10), (7, 15), (7, 19), (7, 25), (7, 27), (7, 37), (7, 41), (8, 26), (8, 29), (8, 38), (9, 11), (9, 18), (10, 29), (10, 38), (10, 39), (11, 14), (11, 22), (11, 37), (12, 23), (12, 32), (12, 43), (13, 16), (13, 20), (13, 42), (14, 17), (14, 27), (15, 29), (15, 47), (16, 31), (16, 33), (16, 46), (17, 19), (17, 37), (17, 40), (18, 22), (18, 41), (18, 44), (19, 44), (20, 34), (20, 46), (21, 26), (21, 43), (22, 25), (22, 27), (23, 38), (23, 39), (24, 26), (24, 28), (24, 29), (25, 44), (28, 31), (28, 35), (30, 34), (30, 43), (31, 45), (32, 46), (33, 42), (33, 47), (34, 36), (35, 43), (35, 45), (36, 38), (39, 43), (40, 41), (40, 44), (42, 43), (43, 47), (45, 46)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 43) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 0 = 0 := perm_left (col0 0) (col0 43)
  have cv0 : c 43 = 1 := perm_right (col0 0) (col0 43) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e92 := (peel h).1
  have k0 : c 0 ≠ 0 → False := fun h => h cu0
  have k1 : c 43 ≠ 1 → False := fun h => h cv0
  have k2 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k3 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k4 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k5 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k6 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k7 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k10 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k11 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k12 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k13 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k14 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k15 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k16 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k17 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k18 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k19 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k20 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k21 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k22 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k23 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k24 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k25 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k26 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k27 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k28 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k29 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k30 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k31 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k32 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k33 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k34 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k35 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k36 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k37 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k38 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k39 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k40 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k41 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k42 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k43 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k44 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k45 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k46 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k47 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k48 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k49 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k50 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k51 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k52 : c 45 = 0 → c 45 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k53 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k54 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k55 : c 0 = 0 → c 26 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k56 : c 0 = 0 → c 28 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k57 : c 1 = 0 → c 13 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k58 : c 1 = 2 → c 13 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k59 : c 1 = 0 → c 34 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k60 : c 1 = 2 → c 34 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k61 : c 1 = 1 → c 43 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k62 : c 2 = 0 → c 32 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k63 : c 2 = 2 → c 32 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k64 : c 2 = 1 → c 43 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k65 : c 2 = 0 → c 45 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k66 : c 2 = 2 → c 45 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k67 : c 3 = 0 → c 8 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k68 : c 3 = 1 → c 8 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k69 : c 3 = 2 → c 8 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k70 : c 3 = 0 → c 21 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k71 : c 3 = 0 → c 30 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k72 : c 3 = 2 → c 30 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k73 : c 3 = 1 → c 36 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k74 : c 3 = 2 → c 36 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k75 : c 4 = 0 → c 20 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k76 : c 4 = 1 → c 20 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k77 : c 4 = 2 → c 20 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k78 : c 4 = 0 → c 23 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k79 : c 4 = 1 → c 23 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k80 : c 4 = 2 → c 23 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k81 : c 4 = 0 → c 32 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k82 : c 4 = 1 → c 32 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k83 : c 4 = 2 → c 32 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k84 : c 4 = 0 → c 36 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k85 : c 4 = 1 → c 36 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k86 : c 4 = 2 → c 36 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k87 : c 5 = 0 → c 15 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k88 : c 5 = 1 → c 15 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k89 : c 5 = 2 → c 15 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k90 : c 5 = 0 → c 24 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k91 : c 5 = 1 → c 24 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k92 : c 5 = 2 → c 24 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k93 : c 5 = 0 → c 31 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k94 : c 5 = 1 → c 31 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k95 : c 5 = 2 → c 31 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k96 : c 5 = 0 → c 33 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k97 : c 5 = 1 → c 33 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k98 : c 5 = 2 → c 33 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k99 : c 6 = 0 → c 14 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k100 : c 6 = 2 → c 14 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k101 : c 6 = 0 → c 40 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k102 : c 6 = 2 → c 40 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k103 : c 6 = 1 → c 43 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k104 : c 7 = 1 → c 9 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k105 : c 7 = 0 → c 10 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k106 : c 7 = 1 → c 10 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k107 : c 7 = 2 → c 10 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k108 : c 7 = 0 → c 15 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k109 : c 7 = 1 → c 15 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k110 : c 7 = 2 → c 15 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k111 : c 7 = 1 → c 19 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k112 : c 7 = 1 → c 25 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k113 : c 7 = 1 → c 27 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k114 : c 7 = 1 → c 37 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k115 : c 7 = 1 → c 41 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k116 : c 8 = 1 → c 26 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k117 : c 8 = 2 → c 26 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k118 : c 8 = 0 → c 29 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k119 : c 8 = 1 → c 29 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k120 : c 8 = 2 → c 29 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k121 : c 8 = 0 → c 38 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k122 : c 8 = 1 → c 38 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k123 : c 8 = 2 → c 38 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k124 : c 9 = 0 → c 11 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k125 : c 9 = 2 → c 11 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k126 : c 9 = 0 → c 18 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k127 : c 9 = 2 → c 18 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k128 : c 10 = 0 → c 29 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k129 : c 10 = 1 → c 29 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k130 : c 10 = 2 → c 29 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k131 : c 10 = 0 → c 38 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k132 : c 10 = 1 → c 38 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k133 : c 10 = 2 → c 38 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k134 : c 10 = 0 → c 39 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k135 : c 10 = 2 → c 39 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k136 : c 11 = 0 → c 14 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k137 : c 11 = 1 → c 14 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k138 : c 11 = 2 → c 14 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k139 : c 11 = 0 → c 22 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k140 : c 11 = 1 → c 22 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k141 : c 11 = 2 → c 22 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k142 : c 11 = 0 → c 37 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k143 : c 11 = 2 → c 37 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k144 : c 12 = 0 → c 23 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k145 : c 12 = 2 → c 23 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k146 : c 12 = 0 → c 32 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k147 : c 12 = 2 → c 32 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k148 : c 12 = 1 → c 43 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k149 : c 13 = 0 → c 16 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k150 : c 13 = 1 → c 16 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k151 : c 13 = 2 → c 16 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k152 : c 13 = 0 → c 20 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k153 : c 13 = 1 → c 20 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k154 : c 13 = 2 → c 20 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k155 : c 13 = 0 → c 42 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k156 : c 13 = 2 → c 42 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k157 : c 14 = 0 → c 17 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k158 : c 14 = 1 → c 17 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k159 : c 14 = 2 → c 17 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k160 : c 14 = 0 → c 27 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k161 : c 14 = 2 → c 27 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k162 : c 15 = 0 → c 29 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k163 : c 15 = 1 → c 29 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k164 : c 15 = 2 → c 29 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k165 : c 15 = 0 → c 47 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k166 : c 15 = 2 → c 47 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k167 : c 16 = 0 → c 31 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k168 : c 16 = 1 → c 31 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k169 : c 16 = 2 → c 31 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k170 : c 16 = 0 → c 33 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k171 : c 16 = 1 → c 33 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k172 : c 16 = 2 → c 33 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k173 : c 16 = 0 → c 46 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k174 : c 16 = 1 → c 46 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k175 : c 16 = 2 → c 46 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k176 : c 17 = 0 → c 19 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k177 : c 17 = 2 → c 19 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k178 : c 17 = 0 → c 37 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k179 : c 17 = 2 → c 37 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k180 : c 17 = 0 → c 40 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k181 : c 17 = 1 → c 40 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k182 : c 17 = 2 → c 40 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k183 : c 18 = 0 → c 22 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k184 : c 18 = 1 → c 22 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k185 : c 18 = 2 → c 22 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k186 : c 18 = 0 → c 41 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k187 : c 18 = 2 → c 41 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k188 : c 18 = 0 → c 44 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k189 : c 18 = 1 → c 44 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k190 : c 18 = 2 → c 44 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k191 : c 19 = 0 → c 44 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k192 : c 19 = 2 → c 44 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k193 : c 20 = 0 → c 34 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k194 : c 20 = 1 → c 34 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k195 : c 20 = 2 → c 34 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k196 : c 20 = 0 → c 46 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k197 : c 20 = 1 → c 46 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k198 : c 20 = 2 → c 46 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k199 : c 21 = 2 → c 26 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k200 : c 21 = 1 → c 43 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k201 : c 22 = 0 → c 25 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k202 : c 22 = 2 → c 25 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k203 : c 22 = 0 → c 27 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k204 : c 22 = 2 → c 27 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k205 : c 23 = 0 → c 38 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k206 : c 23 = 1 → c 38 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k207 : c 23 = 2 → c 38 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k208 : c 23 = 0 → c 39 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k209 : c 23 = 2 → c 39 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k210 : c 24 = 1 → c 26 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k211 : c 24 = 2 → c 26 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k212 : c 24 = 1 → c 28 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k213 : c 24 = 2 → c 28 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k214 : c 24 = 0 → c 29 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k215 : c 24 = 1 → c 29 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k216 : c 24 = 2 → c 29 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k217 : c 25 = 0 → c 44 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k218 : c 25 = 2 → c 44 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k219 : c 28 = 1 → c 31 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k220 : c 28 = 2 → c 31 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k221 : c 28 = 2 → c 35 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k222 : c 30 = 0 → c 34 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k223 : c 30 = 2 → c 34 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k224 : c 30 = 1 → c 43 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k225 : c 31 = 0 → c 45 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k226 : c 31 = 1 → c 45 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k227 : c 31 = 2 → c 45 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k228 : c 32 = 0 → c 46 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k229 : c 32 = 1 → c 46 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k230 : c 32 = 2 → c 46 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k231 : c 33 = 0 → c 42 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k232 : c 33 = 2 → c 42 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k233 : c 33 = 0 → c 47 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k234 : c 33 = 2 → c 47 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k235 : c 34 = 0 → c 36 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k236 : c 34 = 1 → c 36 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k237 : c 34 = 2 → c 36 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k238 : c 35 = 1 → c 43 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k239 : c 35 = 0 → c 45 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k240 : c 36 = 0 → c 38 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k241 : c 36 = 1 → c 38 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k242 : c 36 = 2 → c 38 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k243 : c 39 = 1 → c 43 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k244 : c 40 = 0 → c 41 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k245 : c 40 = 2 → c 41 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k246 : c 40 = 0 → c 44 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k247 : c 40 = 1 → c 44 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k248 : c 40 = 2 → c 44 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k249 : c 42 = 1 → c 43 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k250 : c 43 = 1 → c 47 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k251 : c 45 = 0 → c 46 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k252 : c 45 = 1 → c 46 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k253 : c 45 = 2 → c 46 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k254:c 26 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k55 p0 a0
  have k255:c 28 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k56 p0 a0
  have k256:c 1 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k61 a0 p0
  have k257:c 2 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k64 a0 p0
  have k258:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k103 a0 p0
  have k259:c 12 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k148 a0 p0
  have k260:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k200 a0 p0
  have k261:c 30 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k224 a0 p0
  have k262:c 35 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k238 a0 p0
  have k263:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k243 a0 p0
  have k264:c 42 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k249 a0 p0
  have k265:c 47 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k250 p0 a0
  have k266:c 24 = 2 → c 29 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k216 a0 hu
   let p1:=nn (fun hu=>k33 hu a1 p0)
   let p2:=fun hu=>k118 hu p1
   let p3:=fun hu=>k254 hu
   let p4:=fun hu=>k211 a0 hu
   let p5:=nn (fun hu=>k30 p3 hu p4)
   let p6:=fun hu=>k116 hu p5
   k10 p2 p6 a2
  have k267:c 3 = 0 → c 8 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k254 hu
   let p1:=fun hu=>k67 a0 hu
   let p2:=nn (fun hu=>k10 p1 hu a1)
   let p3:=fun hu=>k116 p2 hu
   let p4:=fun hu=>k70 a0 hu
   let p5:=fun hu=>k260 hu
   let p6:=nn (fun hu=>k25 p4 p5 hu)
   let p7:=fun hu=>k199 p6 hu
   k30 p0 p3 p7
  have k268:c 31 = 2 → c 24 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k95 hu a0
   let p1:=nn (fun hu=>k6 hu a2 p0)
   let p2:=fun hu=>k90 p1 hu
   let p3:=fun hu=>k255 hu
   let p4:=fun hu=>k220 hu a0
   let p5:=nn (fun hu=>k32 p3 hu p4)
   let p6:=fun hu=>k212 hu p5
   k28 p2 p6 a1
  have k269:c 34 = 0 → c 38 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k123 hu a1
   let p1:=fun hu=>k267 hu p0
   let p2:=fun hu=>k235 a0 hu
   let p3:=fun hu=>k242 hu a1
   let p4:=nn (fun hu=>k43 p2 hu p3)
   let p5:=fun hu=>k73 hu p4
   let p6:=fun hu=>k222 hu a0
   let p7:=fun hu=>k261 hu
   let p8:=nn (fun hu=>k35 p6 p7 hu)
   let p9:=fun hu=>k72 hu p8
   k4 p1 p5 p9
  have k270:c 16 = 0 → c 8 ≠ 2 → c 31 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k170 a0 hu
   let p1:=fun hu=>k234 hu a3
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k97 hu p2
   let p4:=fun hu=>k167 a0 hu
   let p5:=nn (fun hu=>k36 p4 a2 hu)
   let p6:=fun hu=>k95 hu p5
   let p7:=nn (fun hu=>k6 hu p3 p6)
   let p8:=fun hu=>k87 p7 hu
   let p9:=fun hu=>k166 hu a3
   let p10:=nn (fun hu=>k18 p8 hu p9)
   let p11:=nn (fun hu=>k268 p5 hu p3)
   let p12:=nn (fun hu=>k266 p11 hu a1)
   k163 p10 p12
  have k271:c 38 = 2 → c 13 ≠ 2 → c 31 ≠ 1 → c 46 = 2 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k269 hu a0
   let p1:=fun hu=>k123 hu a0
   let p2:=fun hu=>k270 hu p1 a2 a4
   let p3:=fun hu=>k175 hu a3
   let p4:=nn (fun hu=>k19 p2 hu p3)
   let p5:=fun hu=>k150 hu p4
   let p6:=nn (fun hu=>k16 hu p5 a1)
   let p7:=fun hu=>k152 p6 hu
   let p8:=fun hu=>k198 hu a3
   let p9:=nn (fun hu=>k24 p7 hu p8)
   let p10:=fun hu=>k194 p9 hu
   let p11:=fun hu=>k57 hu p6
   let p12:=fun hu=>k256 hu
   let p13:=nn (fun hu=>k2 p11 p12 hu)
   let p14:=fun hu=>k60 p13 hu
   k40 p0 p10 p14
  have k272:c 8 ≠ 2 → c 23 ≠ 2 → c 13 ≠ 2 → c 31 ≠ 1 → c 46 = 2 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k270 hu a0 a3 a5
   let p1:=fun hu=>k175 hu a4
   let p2:=nn (fun hu=>k19 p0 hu p1)
   let p3:=fun hu=>k150 hu p2
   let p4:=nn (fun hu=>k16 hu p3 a2)
   let p5:=fun hu=>k152 p4 hu
   let p6:=fun hu=>k198 hu a4
   let p7:=nn (fun hu=>k24 p5 hu p6)
   let p8:=fun hu=>k76 hu p7
   let p9:=fun hu=>k194 p7 hu
   let p10:=fun hu=>k57 hu p4
   let p11:=fun hu=>k256 hu
   let p12:=nn (fun hu=>k2 p10 p11 hu)
   let p13:=fun hu=>k60 p12 hu
   let p14:=nn (fun hu=>k40 hu p9 p13)
   let p15:=fun hu=>k235 p14 hu
   let p16:=fun hu=>k267 hu a0
   let p17:=fun hu=>k222 hu p14
   let p18:=fun hu=>k261 hu
   let p19:=nn (fun hu=>k35 p17 p18 hu)
   let p20:=fun hu=>k72 hu p19
   let p21:=nn (fun hu=>k4 p16 hu p20)
   let p22:=fun hu=>k73 p21 hu
   let p23:=nn (fun hu=>k43 p15 p22 hu)
   let p24:=fun hu=>k86 hu p23
   let p25:=nn (fun hu=>k5 hu p8 p24)
   let p26:=fun hu=>k78 p25 hu
   let p27:=fun hu=>k68 p21 hu
   let p28:=nn (fun hu=>k10 hu p27 a0)
   let p29:=fun hu=>k121 p28 hu
   let p30:=fun hu=>k271 hu a2 a3 a4 a5
   let p31:=nn (fun hu=>k45 p29 hu p30)
   let p32:=fun hu=>k206 hu p31
   k27 p26 p32 a1
  have k273:c 10 = 1 → c 5 ≠ 0 → c 8 = 2 → c 7 ≠ 2 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k106 hu a0
   let p1:=nn (fun hu=>k9 hu p0 a3)
   let p2:=fun hu=>k108 p1 hu
   let p3:=nn (fun hu=>k18 p2 hu a4)
   let p4:=fun hu=>k88 hu p3
   let p5:=fun hu=>k129 a0 hu
   let p6:=fun hu=>k120 a2 hu
   let p7:=nn (fun hu=>k33 hu p5 p6)
   let p8:=fun hu=>k214 hu p7
   let p9:=fun hu=>k254 hu
   let p10:=fun hu=>k117 a2 hu
   let p11:=nn (fun hu=>k30 p9 hu p10)
   let p12:=fun hu=>k210 hu p11
   let p13:=nn (fun hu=>k28 p8 p12 hu)
   let p14:=fun hu=>k92 hu p13
   k6 a1 p4 p14
  have k274:c 16 = 1 → c 8 = 2 → c 23 ≠ 2 → c 10 ≠ 2 → c 7 ≠ 2 → c 38 ≠ 2 → c 13 ≠ 2 → c 20 ≠ 2 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k171 a0 hu
   let p1:=fun hu=>k234 hu a8
   let p2:=nn (fun hu=>k39 hu p0 p1)
   let p3:=fun hu=>k96 hu p2
   let p4:=fun hu=>k166 hu a8
   let p5:=fun hu=>k273 hu p3 a1 a4 p4
   let p6:=nn (fun hu=>k13 hu p5 a3)
   let p7:=fun hu=>k131 p6 hu
   let p8:=nn (fun hu=>k45 p7 hu a5)
   let p9:=fun hu=>k206 hu p8
   let p10:=nn (fun hu=>k27 hu p9 a2)
   let p11:=fun hu=>k78 hu p10
   let p12:=fun hu=>k150 hu a0
   let p13:=nn (fun hu=>k16 hu p12 a6)
   let p14:=fun hu=>k152 p13 hu
   let p15:=nn (fun hu=>k24 p14 hu a7)
   let p16:=fun hu=>k76 hu p15
   let p17:=fun hu=>k194 p15 hu
   let p18:=fun hu=>k57 hu p13
   let p19:=fun hu=>k256 hu
   let p20:=nn (fun hu=>k2 p18 p19 hu)
   let p21:=fun hu=>k60 p20 hu
   let p22:=nn (fun hu=>k40 hu p17 p21)
   let p23:=fun hu=>k235 p22 hu
   let p24:=fun hu=>k241 hu p8
   let p25:=nn (fun hu=>k43 p23 p24 hu)
   let p26:=fun hu=>k86 hu p25
   k5 p11 p16 p26
  have k275:c 39 = 2 → c 7 ≠ 2 → c 13 ≠ 2 → c 31 ≠ 1 → c 46 = 2 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k209 hu a0
   let p1:=nn (fun hu=>k272 hu p0 a2 a3 a4 a5)
   let p2:=fun hu=>k135 hu a0
   let p3:=fun hu=>k271 hu a2 a3 a4 a5
   let p4:=fun hu=>k198 hu a4
   let p5:=fun hu=>k274 hu p1 p0 p2 a1 p3 a2 p4 a5
   let p6:=fun hu=>k175 hu a4
   let p7:=nn (fun hu=>k19 hu p5 p6)
   let p8:=fun hu=>k170 p7 hu
   let p9:=fun hu=>k234 hu a5
   let p10:=nn (fun hu=>k39 p8 hu p9)
   let p11:=fun hu=>k97 hu p10
   let p12:=fun hu=>k167 p7 hu
   let p13:=nn (fun hu=>k36 p12 a3 hu)
   let p14:=fun hu=>k95 hu p13
   let p15:=nn (fun hu=>k6 hu p11 p14)
   let p16:=fun hu=>k87 p15 hu
   let p17:=fun hu=>k166 hu a5
   let p18:=nn (fun hu=>k18 p16 hu p17)
   let p19:=fun hu=>k109 hu p18
   let p20:=nn (fun hu=>k9 hu p19 a1)
   let p21:=fun hu=>k105 p20 hu
   let p22:=nn (fun hu=>k13 p21 hu p2)
   let p23:=fun hu=>k132 p22 hu
   let p24:=nn (fun hu=>k45 hu p23 p3)
   let p25:=fun hu=>k240 hu p24
   let p26:=fun hu=>k149 hu p7
   let p27:=nn (fun hu=>k16 p26 hu a2)
   let p28:=fun hu=>k153 p27 hu
   let p29:=nn (fun hu=>k24 hu p28 p4)
   let p30:=fun hu=>k75 hu p29
   let p31:=fun hu=>k205 hu p24
   let p32:=nn (fun hu=>k27 p31 hu p0)
   let p33:=fun hu=>k79 hu p32
   let p34:=nn (fun hu=>k5 p30 p33 hu)
   let p35:=fun hu=>k86 p34 hu
   let p36:=nn (fun hu=>k43 p25 hu p35)
   let p37:=fun hu=>k73 hu p36
   let p38:=fun hu=>k69 hu p1
   let p39:=nn (fun hu=>k4 hu p37 p38)
   let p40:=fun hu=>k71 p39 hu
   let p41:=fun hu=>k261 hu
   let p42:=fun hu=>k193 p29 hu
   let p43:=fun hu=>k236 hu p36
   let p44:=nn (fun hu=>k40 p42 p43 hu)
   let p45:=fun hu=>k223 hu p44
   k35 p40 p41 p45
  have k276:c 20 = 0 → c 36 ≠ 0 → c 4 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k75 hu a0
   let p1:=nn (fun hu=>k5 p0 a2 hu)
   let p2:=fun hu=>k86 p1 hu
   let p3:=nn (fun hu=>k43 a1 hu p2)
   let p4:=fun hu=>k73 hu p3
   let p5:=nn (fun hu=>k4 hu p4 a3)
   let p6:=fun hu=>k71 p5 hu
   let p7:=fun hu=>k261 hu
   let p8:=fun hu=>k193 a0 hu
   let p9:=fun hu=>k236 hu p3
   let p10:=nn (fun hu=>k40 p8 p9 hu)
   let p11:=fun hu=>k223 hu p10
   k35 p6 p7 p11
  have k277:c 15 = 1 → c 5 ≠ 0 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=fun hu=>k120 a2 hu
   let p2:=nn (fun hu=>k33 hu p0 p1)
   let p3:=fun hu=>k214 hu p2
   let p4:=fun hu=>k254 hu
   let p5:=fun hu=>k117 a2 hu
   let p6:=nn (fun hu=>k30 p4 hu p5)
   let p7:=fun hu=>k210 hu p6
   let p8:=fun hu=>k88 hu a0
   let p9:=nn (fun hu=>k6 a1 p8 hu)
   let p10:=fun hu=>k92 p9 hu
   k28 p3 p7 p10
  have k278:c 22 = 1 → c 11 ≠ 0 → c 9 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k184 hu a0
   let p1:=nn (fun hu=>k22 hu p0 a3)
   let p2:=fun hu=>k126 hu p1
   let p3:=fun hu=>k140 hu a0
   let p4:=nn (fun hu=>k14 a1 p3 hu)
   let p5:=fun hu=>k125 hu p4
   k12 p2 a2 p5
  have k279:c 7 = 1 → c 17 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=fun hu=>k112 a0 hu
   let p2:=fun hu=>k218 hu a2
   let p3:=nn (fun hu=>k29 hu p1 p2)
   let p4:=fun hu=>k201 hu p3
   let p5:=fun hu=>k114 a0 hu
   let p6:=fun hu=>k111 a0 hu
   let p7:=fun hu=>k192 hu a2
   let p8:=nn (fun hu=>k23 hu p6 p7)
   let p9:=fun hu=>k176 hu p8
   let p10:=nn (fun hu=>k21 p9 a1 hu)
   let p11:=fun hu=>k179 p10 hu
   let p12:=nn (fun hu=>k44 hu p5 p11)
   let p13:=fun hu=>k142 hu p12
   let p14:=fun hu=>k104 a0 hu
   let p15:=fun hu=>k190 hu a2
   let p16:=fun hu=>k278 hu p13 p14 p15
   let p17:=nn (fun hu=>k26 p4 p16 hu)
   let p18:=fun hu=>k204 p17 hu
   let p19:=nn (fun hu=>k31 hu p0 p18)
   let p20:=fun hu=>k160 hu p19
   let p21:=fun hu=>k141 hu p17
   let p22:=nn (fun hu=>k14 p13 hu p21)
   let p23:=fun hu=>k137 p22 hu
   let p24:=fun hu=>k159 hu p10
   k17 p20 p23 p24
  have k280:c 23 = 2 → c 4 ≠ 0 → c 32 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k259 hu
   let p1:=fun hu=>k145 hu a0
   let p2:=nn (fun hu=>k15 hu p0 p1)
   let p3:=fun hu=>k146 p2 hu
   let p4:=fun hu=>k80 hu a0
   let p5:=nn (fun hu=>k5 a1 hu p4)
   let p6:=fun hu=>k82 p5 hu
   k37 p3 p6 a2
  have k281:c 8 = 2 → c 15 = 1 → c 23 ≠ 0 → c 38 ≠ 2 → c 13 ≠ 2 → c 46 = 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k277 a1 hu a0)
   let p1:=fun hu=>k96 p0 hu
   let p2:=nn (fun hu=>k39 p1 hu a6)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k175 hu a5
   let p5:=nn (fun hu=>k19 hu p3 p4)
   let p6:=fun hu=>k149 hu p5
   let p7:=nn (fun hu=>k16 p6 hu a4)
   let p8:=fun hu=>k153 p7 hu
   let p9:=fun hu=>k198 hu a5
   let p10:=nn (fun hu=>k24 hu p8 p9)
   let p11:=fun hu=>k75 hu p10
   let p12:=fun hu=>k230 hu a5
   let p13:=fun hu=>k280 hu p11 p12
   let p14:=nn (fun hu=>k27 a2 hu p13)
   let p15:=fun hu=>k79 hu p14
   let p16:=fun hu=>k69 hu a0
   let p17:=nn (fun hu=>k276 p10 hu p15 p16)
   let p18:=fun hu=>k206 p14 hu
   let p19:=nn (fun hu=>k45 hu p18 a3)
   k240 p17 p19
  have k282:c 15 = 1 → c 39 = 0 → c 13 ≠ 2 → c 31 ≠ 1 → c 46 = 2 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k134 hu a1
   let p1:=fun hu=>k208 hu a1
   let p2:=fun hu=>k271 hu a2 a3 a4 a5
   let p3:=fun hu=>k234 hu a5
   let p4:=fun hu=>k281 hu a0 p1 p2 a2 a4 p3
   let p5:=fun hu=>k267 hu p4
   let p6:=nn (fun hu=>k272 p4 hu a2 a3 a4 a5)
   let p7:=fun hu=>k230 hu a4
   let p8:=nn (fun hu=>k280 p6 hu p7)
   let p9:=fun hu=>k75 p8 hu
   let p10:=fun hu=>k198 hu a4
   let p11:=nn (fun hu=>k24 p9 hu p10)
   let p12:=fun hu=>k194 p11 hu
   let p13:=fun hu=>k270 hu p4 a3 a5
   let p14:=fun hu=>k175 hu a4
   let p15:=nn (fun hu=>k19 p13 hu p14)
   let p16:=fun hu=>k150 hu p15
   let p17:=nn (fun hu=>k16 hu p16 a2)
   let p18:=fun hu=>k57 hu p17
   let p19:=fun hu=>k256 hu
   let p20:=nn (fun hu=>k2 p18 p19 hu)
   let p21:=fun hu=>k60 p20 hu
   let p22:=nn (fun hu=>k40 hu p12 p21)
   let p23:=fun hu=>k222 hu p22
   let p24:=fun hu=>k261 hu
   let p25:=nn (fun hu=>k35 p23 p24 hu)
   let p26:=fun hu=>k72 hu p25
   let p27:=nn (fun hu=>k4 p5 hu p26)
   let p28:=fun hu=>k68 p27 hu
   let p29:=nn (fun hu=>k10 hu p28 p4)
   let p30:=fun hu=>k121 p29 hu
   let p31:=nn (fun hu=>k45 p30 hu p2)
   let p32:=fun hu=>k132 hu p31
   let p33:=fun hu=>k118 p29 hu
   let p34:=fun hu=>k163 a0 hu
   let p35:=nn (fun hu=>k33 p33 p34 hu)
   let p36:=fun hu=>k130 hu p35
   k13 p0 p32 p36
  have k283:c 7 = 1 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k112 a0 hu
   let p1:=fun hu=>k218 hu a1
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k201 hu p2
   let p4:=nn (fun hu=>k279 a0 hu a1)
   let p5:=fun hu=>k158 hu p4
   let p6:=fun hu=>k181 p4 hu
   let p7:=fun hu=>k248 hu a1
   let p8:=nn (fun hu=>k47 hu p6 p7)
   let p9:=fun hu=>k101 hu p8
   let p10:=fun hu=>k258 hu
   let p11:=nn (fun hu=>k8 p9 p10 hu)
   let p12:=fun hu=>k100 p11 hu
   let p13:=nn (fun hu=>k17 hu p5 p12)
   let p14:=fun hu=>k136 hu p13
   let p15:=fun hu=>k104 a0 hu
   let p16:=fun hu=>k190 hu a1
   let p17:=fun hu=>k278 hu p14 p15 p16
   let p18:=nn (fun hu=>k26 p3 p17 hu)
   let p19:=fun hu=>k160 p13 hu
   let p20:=fun hu=>k113 a0 hu
   let p21:=nn (fun hu=>k31 p19 p20 hu)
   k204 p18 p21
  have k284:c 7 ≠ 2 → c 13 ≠ 2 → c 7 ≠ 1 → c 31 ≠ 1 → c 46 = 2 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k9 hu a2 a0)
   let p1:=fun hu=>k108 p0 hu
   let p2:=fun hu=>k166 hu a5
   let p3:=nn (fun hu=>k18 p1 hu p2)
   let p4:=fun hu=>k263 hu
   let p5:=fun hu=>k275 hu a0 a1 a3 a4 a5
   let p6:=nn (fun hu=>k46 hu p4 p5)
   k282 p3 p6 a1 a3 a4 a5
  have k285:c 10 = 1 → c 29 ≠ 0 → c 13 ≠ 2 → c 31 ≠ 1 → c 46 = 2 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k261 hu
   let p1:=fun hu=>k129 a0 hu
   let p2:=nn (fun hu=>k33 a1 p1 hu)
   let p3:=fun hu=>k120 hu p2
   let p4:=fun hu=>k267 hu p3
   let p5:=fun hu=>k132 a0 hu
   let p6:=fun hu=>k271 hu a2 a3 a4 a5
   let p7:=nn (fun hu=>k45 hu p5 p6)
   let p8:=fun hu=>k121 hu p7
   let p9:=nn (fun hu=>k10 p8 hu p3)
   let p10:=fun hu=>k68 hu p9
   let p11:=nn (fun hu=>k4 p4 p10 hu)
   let p12:=fun hu=>k72 p11 hu
   let p13:=nn (fun hu=>k35 hu p0 p12)
   let p14:=fun hu=>k222 p13 hu
   let p15:=nn (fun hu=>k272 p3 hu a2 a3 a4 a5)
   let p16:=fun hu=>k230 hu a4
   let p17:=nn (fun hu=>k280 p15 hu p16)
   let p18:=fun hu=>k75 p17 hu
   let p19:=fun hu=>k198 hu a4
   let p20:=nn (fun hu=>k24 p18 hu p19)
   let p21:=fun hu=>k194 p20 hu
   let p22:=fun hu=>k270 hu p3 a3 a5
   let p23:=fun hu=>k175 hu a4
   let p24:=nn (fun hu=>k19 p22 hu p23)
   let p25:=fun hu=>k150 hu p24
   let p26:=nn (fun hu=>k16 hu p25 a2)
   let p27:=fun hu=>k57 hu p26
   let p28:=fun hu=>k256 hu
   let p29:=nn (fun hu=>k2 p27 p28 hu)
   let p30:=fun hu=>k60 p29 hu
   k40 p14 p21 p30
  have k286:c 20 = 1 → c 4 ≠ 0 → c 36 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k76 hu a0
   let p1:=nn (fun hu=>k5 a1 p0 hu)
   let p2:=fun hu=>k86 p1 hu
   let p3:=nn (fun hu=>k43 hu a2 p2)
   let p4:=fun hu=>k235 hu p3
   let p5:=fun hu=>k194 a0 hu
   let p6:=fun hu=>k153 hu a0
   let p7:=nn (fun hu=>k16 hu p6 a3)
   let p8:=fun hu=>k57 hu p7
   let p9:=fun hu=>k256 hu
   let p10:=nn (fun hu=>k2 p8 p9 hu)
   let p11:=fun hu=>k60 p10 hu
   k40 p4 p5 p11
  have k287:c 15 = 0 → c 10 ≠ 2 → c 13 ≠ 2 → c 31 ≠ 1 → c 46 = 2 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k87 hu a0
   let p1:=fun hu=>k162 a0 hu
   let p2:=fun hu=>k285 hu p1 a2 a3 a4 a5
   let p3:=nn (fun hu=>k13 hu p2 a1)
   let p4:=fun hu=>k131 p3 hu
   let p5:=fun hu=>k271 hu a2 a3 a4 a5
   let p6:=nn (fun hu=>k45 p4 hu p5)
   let p7:=fun hu=>k206 hu p6
   let p8:=fun hu=>k134 p3 hu
   let p9:=fun hu=>k263 hu
   let p10:=nn (fun hu=>k46 p8 p9 hu)
   let p11:=fun hu=>k209 hu p10
   let p12:=nn (fun hu=>k27 hu p7 p11)
   let p13:=fun hu=>k78 hu p12
   let p14:=fun hu=>k241 hu p6
   let p15:=fun hu=>k286 hu p13 p14 a2
   let p16:=fun hu=>k198 hu a4
   let p17:=nn (fun hu=>k24 hu p15 p16)
   let p18:=fun hu=>k152 hu p17
   let p19:=nn (fun hu=>k16 p18 hu a2)
   let p20:=fun hu=>k150 p19 hu
   let p21:=fun hu=>k175 hu a4
   let p22:=nn (fun hu=>k19 hu p20 p21)
   let p23:=fun hu=>k170 p22 hu
   let p24:=fun hu=>k234 hu a5
   let p25:=nn (fun hu=>k39 p23 hu p24)
   let p26:=fun hu=>k97 hu p25
   let p27:=fun hu=>k167 p22 hu
   let p28:=nn (fun hu=>k36 p27 a3 hu)
   let p29:=fun hu=>k95 hu p28
   k6 p0 p26 p29
  have k288:c 13 ≠ 2 → c 7 ≠ 1 → c 31 ≠ 1 → c 46 = 2 → c 47 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k284 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k107 p0 hu
   let p2:=fun hu=>k287 hu p1 a0 a2 a3 a4
   let p3:=fun hu=>k166 hu a4
   let p4:=nn (fun hu=>k18 p2 hu p3)
   let p5:=fun hu=>k163 p4 hu
   let p6:=fun hu=>k282 p4 hu a0 a2 a3 a4
   let p7:=fun hu=>k263 hu
   let p8:=nn (fun hu=>k46 p6 p7 hu)
   let p9:=fun hu=>k209 hu p8
   let p10:=nn (fun hu=>k272 hu p9 a0 a2 a3 a4)
   let p11:=fun hu=>k120 p10 hu
   let p12:=nn (fun hu=>k33 hu p5 p11)
   let p13:=fun hu=>k128 hu p12
   let p14:=fun hu=>k271 hu a0 a2 a3 a4
   let p15:=fun hu=>k234 hu a4
   let p16:=nn (fun hu=>k281 p10 p4 hu p14 a0 a3 p15)
   let p17:=fun hu=>k205 p16 hu
   let p18:=nn (fun hu=>k45 p17 hu p14)
   let p19:=fun hu=>k132 hu p18
   k13 p13 p19 p1
  have k289:c 38 = 1 → c 10 ≠ 0 → c 34 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k263 hu
   let p1:=fun hu=>k132 hu a0
   let p2:=nn (fun hu=>k13 a1 p1 hu)
   let p3:=fun hu=>k135 p2 hu
   let p4:=nn (fun hu=>k46 hu p0 p3)
   let p5:=fun hu=>k208 hu p4
   let p6:=fun hu=>k206 hu a0
   let p7:=nn (fun hu=>k27 p5 p6 hu)
   let p8:=fun hu=>k230 hu a3
   let p9:=nn (fun hu=>k280 p7 hu p8)
   let p10:=fun hu=>k75 p9 hu
   let p11:=fun hu=>k198 hu a3
   let p12:=nn (fun hu=>k24 p10 hu p11)
   let p13:=fun hu=>k194 p12 hu
   let p14:=fun hu=>k84 p9 hu
   let p15:=fun hu=>k241 hu a0
   let p16:=nn (fun hu=>k43 p14 p15 hu)
   let p17:=fun hu=>k237 hu p16
   k40 a2 p13 p17
  have k290:c 34 = 2 → c 36 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k261 hu
   let p1:=fun hu=>k223 hu a0
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k71 hu p2
   let p4:=fun hu=>k237 a0 hu
   let p5:=nn (fun hu=>k43 a1 hu p4)
   let p6:=fun hu=>k73 hu p5
   k4 p3 p6 a2
  have k291:c 13 = 2 → c 31 ≠ 1 → c 46 = 2 → c 47 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k256 hu
   let p1:=fun hu=>k58 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k59 p2 hu
   let p4:=fun hu=>k264 hu
   let p5:=fun hu=>k156 a0 hu
   let p6:=nn (fun hu=>k49 hu p4 p5)
   let p7:=fun hu=>k231 hu p6
   let p8:=fun hu=>k234 hu a3
   let p9:=nn (fun hu=>k39 p7 hu p8)
   let p10:=fun hu=>k97 hu p9
   let p11:=fun hu=>k171 hu p9
   let p12:=fun hu=>k151 a0 hu
   let p13:=nn (fun hu=>k19 hu p11 p12)
   let p14:=fun hu=>k167 p13 hu
   let p15:=nn (fun hu=>k36 p14 a1 hu)
   let p16:=fun hu=>k95 hu p15
   let p17:=nn (fun hu=>k6 hu p10 p16)
   let p18:=fun hu=>k87 p17 hu
   let p19:=fun hu=>k166 hu a3
   let p20:=nn (fun hu=>k18 p18 hu p19)
   let p21:=fun hu=>k163 p20 hu
   let p22:=nn (fun hu=>k270 p13 hu a1 a3)
   let p23:=fun hu=>k120 p22 hu
   let p24:=nn (fun hu=>k33 hu p21 p23)
   let p25:=fun hu=>k128 hu p24
   let p26:=fun hu=>k289 hu p25 p3 a2
   let p27:=fun hu=>k123 p22 hu
   let p28:=nn (fun hu=>k45 hu p26 p27)
   let p29:=fun hu=>k240 hu p28
   let p30:=fun hu=>k69 hu p22
   let p31:=fun hu=>k290 hu p29 p30
   let p32:=nn (fun hu=>k40 p3 hu p31)
   let p33:=fun hu=>k194 hu p32
   let p34:=fun hu=>k154 a0 hu
   let p35:=nn (fun hu=>k24 hu p33 p34)
   let p36:=nn (fun hu=>k276 p35 p29 hu p30)
   let p37:=fun hu=>k205 hu p28
   let p38:=fun hu=>k75 hu p35
   let p39:=fun hu=>k230 hu a2
   let p40:=fun hu=>k280 hu p38 p39
   let p41:=nn (fun hu=>k27 p37 hu p40)
   k79 p36 p41
  have k292:c 34 = 1 → c 8 ≠ 1 → c 23 ≠ 0 → c 10 ≠ 0 → c 38 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k194 hu a0
   let p1:=fun hu=>k198 hu a5
   let p2:=nn (fun hu=>k24 hu p0 p1)
   let p3:=fun hu=>k41 hu a0
   let p4:=fun hu=>k289 hu a3 p3 a5
   let p5:=nn (fun hu=>k45 hu p4 a4)
   let p6:=fun hu=>k240 hu p5
   let p7:=fun hu=>k75 hu p2
   let p8:=fun hu=>k230 hu a5
   let p9:=fun hu=>k280 hu p7 p8
   let p10:=nn (fun hu=>k27 a2 hu p9)
   let p11:=fun hu=>k79 hu p10
   let p12:=fun hu=>k121 hu p5
   let p13:=nn (fun hu=>k10 p12 a1 hu)
   let p14:=fun hu=>k69 hu p13
   k276 p2 p6 p11 p14
  have k293:c 22 = 2 → c 7 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k113 a1 hu
   let p1:=fun hu=>k204 a0 hu
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k160 hu p2
   let p4:=fun hu=>k112 a1 hu
   let p5:=fun hu=>k202 a0 hu
   let p6:=nn (fun hu=>k29 hu p4 p5)
   let p7:=fun hu=>k217 p6 hu
   let p8:=fun hu=>k283 a1 hu
   let p9:=nn (fun hu=>k50 p7 hu p8)
   let p10:=fun hu=>k247 hu p9
   let p11:=fun hu=>k189 hu p9
   let p12:=fun hu=>k185 hu a0
   let p13:=nn (fun hu=>k22 hu p11 p12)
   let p14:=fun hu=>k186 p13 hu
   let p15:=fun hu=>k115 a1 hu
   let p16:=nn (fun hu=>k48 p14 p15 hu)
   let p17:=fun hu=>k245 hu p16
   let p18:=nn (fun hu=>k47 hu p10 p17)
   let p19:=fun hu=>k101 hu p18
   let p20:=fun hu=>k258 hu
   let p21:=nn (fun hu=>k8 p19 p20 hu)
   let p22:=fun hu=>k100 p21 hu
   let p23:=nn (fun hu=>k17 p3 hu p22)
   let p24:=fun hu=>k137 hu p23
   let p25:=fun hu=>k141 hu a0
   let p26:=nn (fun hu=>k14 hu p24 p25)
   let p27:=fun hu=>k142 p26 hu
   let p28:=fun hu=>k114 a1 hu
   let p29:=fun hu=>k180 hu p18
   let p30:=fun hu=>k158 p23 hu
   let p31:=nn (fun hu=>k21 p29 p30 hu)
   let p32:=fun hu=>k179 p31 hu
   k44 p27 p28 p32
  have k294:c 11 = 0 → c 18 ≠ 2 → c 7 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k136 a0 hu
   let p1:=fun hu=>k139 a0 hu
   let p2:=fun hu=>k293 hu a2
   let p3:=nn (fun hu=>k26 p1 hu p2)
   let p4:=fun hu=>k184 hu p3
   let p5:=nn (fun hu=>k22 hu p4 a1)
   let p6:=fun hu=>k188 p5 hu
   let p7:=fun hu=>k283 a2 hu
   let p8:=nn (fun hu=>k50 p6 hu p7)
   let p9:=fun hu=>k247 hu p8
   let p10:=fun hu=>k186 p5 hu
   let p11:=fun hu=>k115 a2 hu
   let p12:=nn (fun hu=>k48 p10 p11 hu)
   let p13:=fun hu=>k245 hu p12
   let p14:=nn (fun hu=>k47 hu p9 p13)
   let p15:=fun hu=>k180 hu p14
   let p16:=fun hu=>k142 a0 hu
   let p17:=fun hu=>k114 a2 hu
   let p18:=nn (fun hu=>k44 p16 p17 hu)
   let p19:=fun hu=>k179 hu p18
   let p20:=nn (fun hu=>k21 p15 hu p19)
   let p21:=fun hu=>k158 hu p20
   let p22:=fun hu=>k101 hu p14
   let p23:=fun hu=>k258 hu
   let p24:=nn (fun hu=>k8 p22 p23 hu)
   let p25:=fun hu=>k100 p24 hu
   k17 p0 p21 p25
  have k295:c 14 = 1 → c 17 ≠ 2 → c 11 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k158 a0 hu
   let p1:=nn (fun hu=>k21 hu p0 a1)
   let p2:=fun hu=>k178 p1 hu
   let p3:=fun hu=>k137 hu a0
   let p4:=nn (fun hu=>k14 a2 p3 hu)
   let p5:=fun hu=>k143 p4 hu
   k44 p2 a3 p5
  have k296:c 18 ≠ 2 → c 7 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k294 hu a0 a1
   let p1:=fun hu=>k104 a1 hu
   let p2:=fun hu=>k278 hu p0 p1 a0
   let p3:=fun hu=>k293 hu a1
   let p4:=nn (fun hu=>k26 hu p2 p3)
   let p5:=fun hu=>k183 hu p4
   let p6:=nn (fun hu=>k22 p5 hu a0)
   let p7:=fun hu=>k189 p6 hu
   let p8:=fun hu=>k283 a1 hu
   let p9:=nn (fun hu=>k50 hu p7 p8)
   let p10:=fun hu=>k246 hu p9
   let p11:=fun hu=>k191 hu p9
   let p12:=fun hu=>k111 a1 hu
   let p13:=nn (fun hu=>k23 p11 p12 hu)
   let p14:=fun hu=>k177 hu p13
   let p15:=fun hu=>k114 a1 hu
   let p16:=fun hu=>k295 hu p14 p0 p15
   let p17:=fun hu=>k203 p4 hu
   let p18:=fun hu=>k113 a1 hu
   let p19:=nn (fun hu=>k31 p17 p18 hu)
   let p20:=fun hu=>k161 hu p19
   let p21:=nn (fun hu=>k17 hu p16 p20)
   let p22:=fun hu=>k157 p21 hu
   let p23:=nn (fun hu=>k21 p22 hu p14)
   let p24:=fun hu=>k181 p23 hu
   let p25:=fun hu=>k99 hu p21
   let p26:=fun hu=>k258 hu
   let p27:=nn (fun hu=>k8 p25 p26 hu)
   let p28:=fun hu=>k102 p27 hu
   k47 p10 p24 p28
  have k297:c 14 = 2 → c 7 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k104 a1 hu
   let p1:=nn (fun hu=>k296 hu a1)
   let p2:=fun hu=>k127 hu p1
   let p3:=nn (fun hu=>k12 hu p0 p2)
   let p4:=fun hu=>k124 p3 hu
   let p5:=fun hu=>k113 a1 hu
   let p6:=fun hu=>k161 a0 hu
   let p7:=nn (fun hu=>k31 hu p5 p6)
   let p8:=fun hu=>k203 hu p7
   let p9:=fun hu=>k293 hu a1
   let p10:=nn (fun hu=>k26 p8 hu p9)
   let p11:=fun hu=>k140 hu p10
   let p12:=fun hu=>k138 hu a0
   k14 p4 p11 p12
  have k298:c 14 = 0 → c 7 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k115 a1 hu
   let p1:=nn (fun hu=>k296 hu a1)
   let p2:=fun hu=>k187 p1 hu
   let p3:=nn (fun hu=>k48 hu p0 p2)
   let p4:=fun hu=>k244 hu p3
   let p5:=fun hu=>k99 hu a0
   let p6:=fun hu=>k258 hu
   let p7:=nn (fun hu=>k8 p5 p6 hu)
   let p8:=fun hu=>k102 p7 hu
   let p9:=nn (fun hu=>k47 p4 hu p8)
   let p10:=fun hu=>k247 p9 hu
   let p11:=fun hu=>k283 a1 hu
   let p12:=nn (fun hu=>k50 hu p10 p11)
   let p13:=fun hu=>k191 hu p12
   let p14:=fun hu=>k111 a1 hu
   let p15:=fun hu=>k157 a0 hu
   let p16:=fun hu=>k181 hu p9
   let p17:=nn (fun hu=>k21 p15 p16 hu)
   let p18:=fun hu=>k177 p17 hu
   k23 p13 p14 p18
  have k299:c 7 = 1 → False :=fun a0=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=fun hu=>k298 hu a0
   let p2:=fun hu=>k297 hu a0
   let p3:=nn (fun hu=>k17 p1 hu p2)
   let p4:=fun hu=>k104 a0 hu
   let p5:=nn (fun hu=>k296 hu a0)
   let p6:=fun hu=>k127 hu p5
   let p7:=nn (fun hu=>k12 hu p4 p6)
   let p8:=fun hu=>k124 p7 hu
   let p9:=fun hu=>k114 a0 hu
   let p10:=nn (fun hu=>k295 p3 hu p8 p9)
   let p11:=fun hu=>k177 p10 hu
   let p12:=nn (fun hu=>k23 hu p0 p11)
   let p13:=fun hu=>k191 p12 hu
   let p14:=fun hu=>k115 a0 hu
   let p15:=fun hu=>k187 p5 hu
   let p16:=nn (fun hu=>k48 hu p14 p15)
   let p17:=fun hu=>k244 hu p16
   let p18:=fun hu=>k182 p10 hu
   let p19:=nn (fun hu=>k47 p17 hu p18)
   let p20:=fun hu=>k247 p19 hu
   let p21:=fun hu=>k283 a0 hu
   k50 p13 p20 p21
  have k300:c 31 = 1 → c 45 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k226 a0 hu
   let p1:=nn (fun hu=>k51 hu p0 a1)
   let p2:=fun hu=>k239 hu p1
   let p3:=fun hu=>k262 hu
   let p4:=fun hu=>k255 hu
   let p5:=fun hu=>k219 hu a0
   let p6:=nn (fun hu=>k32 p4 p5 hu)
   let p7:=fun hu=>k221 p6 hu
   k42 p2 p3 p7
  have k301:c 31 ≠ 1 → c 46 = 2 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k291 hu a0 a1 a2
   let p1:=fun hu=>k299 hu
   k288 p0 p1 a0 a1 a2
  have k302:c 46 = 2 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k253 hu a0
   let p1:=fun hu=>k300 hu p0
   k301 p1 a0 a1
  have k303:c 38 = 0 → c 23 ≠ 2 → c 3 ≠ 2 → c 4 ≠ 0 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k205 hu a0
   let p1:=nn (fun hu=>k27 p0 hu a1)
   let p2:=fun hu=>k79 hu p1
   let p3:=nn (fun hu=>k5 a3 p2 hu)
   let p4:=fun hu=>k240 hu a0
   let p5:=fun hu=>k276 hu p4 p2 a2
   let p6:=nn (fun hu=>k24 p5 a4 hu)
   k77 p3 p6
  have k304:c 45 = 0 → c 31 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=fun hu=>k302 hu a2
   let p2:=nn (fun hu=>k53 p0 hu p1)
   let p3:=fun hu=>k174 hu p2
   let p4:=fun hu=>k225 hu a0
   let p5:=nn (fun hu=>k36 p4 a1 hu)
   let p6:=fun hu=>k169 hu p5
   let p7:=nn (fun hu=>k19 hu p3 p6)
   let p8:=fun hu=>k170 p7 hu
   let p9:=fun hu=>k234 hu a2
   let p10:=nn (fun hu=>k39 p8 hu p9)
   let p11:=fun hu=>k97 hu p10
   let p12:=fun hu=>k95 hu p5
   let p13:=nn (fun hu=>k6 hu p11 p12)
   let p14:=fun hu=>k87 p13 hu
   let p15:=fun hu=>k166 hu a2
   let p16:=nn (fun hu=>k18 p14 hu p15)
   let p17:=fun hu=>k163 p16 hu
   let p18:=nn (fun hu=>k270 p7 hu a1 a2)
   let p19:=fun hu=>k120 p18 hu
   let p20:=nn (fun hu=>k33 hu p17 p19)
   let p21:=fun hu=>k128 hu p20
   let p22:=fun hu=>k229 hu p2
   let p23:=fun hu=>k65 hu a0
   let p24:=fun hu=>k257 hu
   let p25:=nn (fun hu=>k3 p23 p24 hu)
   let p26:=fun hu=>k63 p25 hu
   let p27:=nn (fun hu=>k37 hu p22 p26)
   let p28:=fun hu=>k81 hu p27
   let p29:=fun hu=>k280 hu p28 p26
   let p30:=fun hu=>k69 hu p18
   let p31:=fun hu=>k197 hu p2
   let p32:=fun hu=>k303 hu p29 p30 p28 p31
   let p33:=fun hu=>k123 p18 hu
   let p34:=nn (fun hu=>k45 p32 hu p33)
   let p35:=fun hu=>k132 hu p34
   let p36:=fun hu=>k206 hu p34
   let p37:=nn (fun hu=>k27 hu p36 p29)
   let p38:=fun hu=>k208 p37 hu
   let p39:=fun hu=>k263 hu
   let p40:=nn (fun hu=>k46 p38 p39 hu)
   let p41:=fun hu=>k135 hu p40
   k13 p21 p35 p41
  have k305:c 23 = 0 → c 36 ≠ 1 → c 13 ≠ 2 → c 46 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k78 hu a0
   let p1:=fun hu=>k196 hu a3
   let p2:=fun hu=>k286 hu p0 a1 a2
   let p3:=nn (fun hu=>k24 p1 p2 hu)
   let p4:=fun hu=>k77 hu p3
   let p5:=nn (fun hu=>k5 p0 hu p4)
   let p6:=fun hu=>k228 hu a3
   let p7:=fun hu=>k144 hu a0
   let p8:=fun hu=>k259 hu
   let p9:=nn (fun hu=>k15 p7 p8 hu)
   let p10:=fun hu=>k147 p9 hu
   let p11:=nn (fun hu=>k37 p6 hu p10)
   k82 p5 p11
  have k306:c 5 = 0 → c 16 ≠ 0 → c 31 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k96 a0 hu
   let p1:=nn (fun hu=>k39 p0 hu a3)
   let p2:=fun hu=>k171 hu p1
   let p3:=fun hu=>k93 a0 hu
   let p4:=nn (fun hu=>k36 p3 a2 hu)
   let p5:=fun hu=>k169 hu p4
   k19 a1 p2 p5
  have k307:c 8 = 2 → c 13 ≠ 2 → c 5 ≠ 0 → c 46 = 0 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k277 hu a2 a0
   let p1:=nn (fun hu=>k18 hu p0 a4)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k120 a0 hu
   let p4:=nn (fun hu=>k33 p2 hu p3)
   let p5:=fun hu=>k129 hu p4
   let p6:=fun hu=>k108 hu p1
   let p7:=fun hu=>k299 hu
   let p8:=nn (fun hu=>k9 p6 p7 hu)
   let p9:=fun hu=>k107 p8 hu
   let p10:=nn (fun hu=>k13 hu p5 p9)
   let p11:=fun hu=>k131 p10 hu
   let p12:=fun hu=>k123 a0 hu
   let p13:=nn (fun hu=>k45 p11 hu p12)
   let p14:=fun hu=>k241 hu p13
   let p15:=fun hu=>k305 hu p14 a1 a3
   let p16:=fun hu=>k206 hu p13
   let p17:=fun hu=>k134 p10 hu
   let p18:=fun hu=>k263 hu
   let p19:=nn (fun hu=>k46 p17 p18 hu)
   let p20:=fun hu=>k209 hu p19
   k27 p15 p16 p20
  have k308:c 38 = 1 → c 10 ≠ 2 → c 13 ≠ 2 → c 46 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k132 hu a0
   let p1:=nn (fun hu=>k13 hu p0 a1)
   let p2:=fun hu=>k134 p1 hu
   let p3:=fun hu=>k263 hu
   let p4:=fun hu=>k241 hu a0
   let p5:=fun hu=>k305 hu p4 a2 a3
   let p6:=fun hu=>k206 hu a0
   let p7:=nn (fun hu=>k27 p5 p6 hu)
   let p8:=fun hu=>k209 p7 hu
   k46 p2 p3 p8
  have k309:c 38 = 0 → c 36 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k267 hu a2
   let p1:=fun hu=>k121 hu a0
   let p2:=nn (fun hu=>k10 p1 hu a2)
   let p3:=fun hu=>k68 hu p2
   let p4:=fun hu=>k240 hu a0
   let p5:=nn (fun hu=>k43 p4 a1 hu)
   let p6:=fun hu=>k74 hu p5
   k4 p0 p3 p6
  have k310:c 36 ≠ 1 → c 23 ≠ 0 → c 38 ≠ 1 → c 8 ≠ 2 → c 13 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k309 hu a0 a3
   let p1:=nn (fun hu=>k45 p0 a2 hu)
   let p2:=fun hu=>k242 hu p1
   let p3:=nn (fun hu=>k43 hu a0 p2)
   let p4:=fun hu=>k84 hu p3
   let p5:=fun hu=>k207 hu p1
   let p6:=nn (fun hu=>k27 a1 hu p5)
   let p7:=fun hu=>k79 hu p6
   let p8:=nn (fun hu=>k5 p4 p7 hu)
   let p9:=fun hu=>k286 hu p4 a0 a4
   let p10:=nn (fun hu=>k24 a5 p9 hu)
   k77 p8 p10
  have k311:c 34 = 2 → c 13 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k256 hu
   let p1:=fun hu=>k60 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k57 p2 hu
   let p4:=fun hu=>k195 hu a0
   let p5:=nn (fun hu=>k24 a2 hu p4)
   let p6:=fun hu=>k153 hu p5
   k16 p3 p6 a1
  have k312:c 34 = 0 → c 38 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k267 hu a2
   let p1:=fun hu=>k222 hu a0
   let p2:=fun hu=>k261 hu
   let p3:=nn (fun hu=>k35 p1 p2 hu)
   let p4:=fun hu=>k72 hu p3
   let p5:=nn (fun hu=>k4 p0 hu p4)
   let p6:=fun hu=>k269 a0 hu
   let p7:=nn (fun hu=>k45 hu a1 p6)
   let p8:=fun hu=>k121 hu p7
   let p9:=nn (fun hu=>k10 p8 hu a2)
   k68 p5 p9
  have k313:c 38 ≠ 1 → c 8 ≠ 2 → c 13 ≠ 2 → c 46 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k312 hu a0 a1
   let p1:=fun hu=>k196 hu a3
   let p2:=fun hu=>k311 hu a2 p1
   let p3:=nn (fun hu=>k40 p0 hu p2)
   let p4:=fun hu=>k236 p3 hu
   let p5:=fun hu=>k305 hu p4 a2 a3
   k310 p4 p5 a0 a1 a2 p1
  have k314:c 13 ≠ 2 → c 5 ≠ 0 → c 15 ≠ 2 → c 46 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 hu
   let p1:=fun hu=>k307 hu a0 a1 a3 a2
   let p2:=nn (fun hu=>k313 hu p1 a0 a3)
   let p3:=nn (fun hu=>k308 p2 hu a0 a3)
   let p4:=fun hu=>k107 hu p3
   let p5:=nn (fun hu=>k9 hu p0 p4)
   let p6:=fun hu=>k108 p5 hu
   let p7:=fun hu=>k122 hu p2
   let p8:=nn (fun hu=>k10 hu p7 p1)
   let p9:=fun hu=>k118 p8 hu
   let p10:=fun hu=>k130 p3 hu
   let p11:=nn (fun hu=>k33 p9 hu p10)
   let p12:=fun hu=>k163 hu p11
   k18 p6 p12 a2
  have k315:c 46 = 0 → c 31 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k264 hu
   let p1:=fun hu=>k173 hu a0
   let p2:=fun hu=>k234 hu a2
   let p3:=fun hu=>k306 hu p1 a1 p2
   let p4:=fun hu=>k166 hu a2
   let p5:=nn (fun hu=>k314 hu p3 p4 a0)
   let p6:=fun hu=>k156 p5 hu
   let p7:=nn (fun hu=>k49 hu p0 p6)
   let p8:=fun hu=>k231 hu p7
   let p9:=fun hu=>k151 p5 hu
   let p10:=nn (fun hu=>k19 p1 hu p9)
   let p11:=fun hu=>k171 p10 hu
   k39 p8 p11 p2
  have k316:c 38 = 1 → c 23 ≠ 0 → c 5 ≠ 0 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k122 hu a0
   let p1:=fun hu=>k299 hu
   let p2:=fun hu=>k263 hu
   let p3:=fun hu=>k206 hu a0
   let p4:=nn (fun hu=>k27 a1 p3 hu)
   let p5:=fun hu=>k209 p4 hu
   let p6:=nn (fun hu=>k46 hu p2 p5)
   let p7:=fun hu=>k134 hu p6
   let p8:=fun hu=>k132 hu a0
   let p9:=nn (fun hu=>k13 p7 p8 hu)
   let p10:=fun hu=>k107 hu p9
   let p11:=nn (fun hu=>k9 hu p1 p10)
   let p12:=fun hu=>k108 p11 hu
   let p13:=nn (fun hu=>k18 p12 hu a3)
   let p14:=fun hu=>k277 p13 a2 hu
   let p15:=nn (fun hu=>k10 hu p0 p14)
   let p16:=fun hu=>k163 p13 hu
   let p17:=fun hu=>k130 p9 hu
   let p18:=nn (fun hu=>k33 hu p16 p17)
   k118 p15 p18
  have k317:c 36 = 1 → c 34 ≠ 0 → c 13 ≠ 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k236 hu a0
   let p1:=nn (fun hu=>k40 a1 p0 hu)
   let p2:=fun hu=>k85 hu a0
   let p3:=nn (fun hu=>k5 hu p2 a3)
   let p4:=fun hu=>k75 p3 hu
   k311 p1 a2 p4
  have k318:c 8 ≠ 2 → c 38 ≠ 1 → c 23 ≠ 0 → c 13 ≠ 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k312 hu a1 a0
   let p1:=fun hu=>k317 hu p0 a3 a4
   let p2:=nn (fun hu=>k310 p1 a2 a1 a0 a3 hu)
   let p3:=fun hu=>k75 hu p2
   let p4:=nn (fun hu=>k5 p3 hu a4)
   let p5:=fun hu=>k309 hu p1 a0
   let p6:=nn (fun hu=>k45 p5 a1 hu)
   let p7:=fun hu=>k207 hu p6
   let p8:=nn (fun hu=>k27 a2 hu p7)
   k79 p4 p8
  have k319:c 31 ≠ 1 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k259 hu
   let p1:=fun hu=>k257 hu
   let p2:=fun hu=>k304 hu a0 a1
   let p3:=fun hu=>k315 hu a0 a1
   let p4:=fun hu=>k302 hu a1
   let p5:=nn (fun hu=>k53 p3 hu p4)
   let p6:=fun hu=>k252 hu p5
   let p7:=nn (fun hu=>k51 p2 p6 hu)
   let p8:=fun hu=>k66 hu p7
   let p9:=nn (fun hu=>k3 hu p1 p8)
   let p10:=fun hu=>k62 p9 hu
   let p11:=fun hu=>k229 hu p5
   let p12:=nn (fun hu=>k37 p10 p11 hu)
   let p13:=fun hu=>k147 hu p12
   let p14:=nn (fun hu=>k15 hu p0 p13)
   let p15:=fun hu=>k144 p14 hu
   let p16:=fun hu=>k227 hu p7
   let p17:=nn (fun hu=>k36 hu a0 p16)
   let p18:=fun hu=>k93 hu p17
   let p19:=fun hu=>k166 hu a1
   let p20:=fun hu=>k316 hu p15 p18 p19
   let p21:=fun hu=>k167 hu p17
   let p22:=fun hu=>k174 hu p5
   let p23:=nn (fun hu=>k19 p21 p22 hu)
   let p24:=fun hu=>k151 hu p23
   let p25:=fun hu=>k83 hu p12
   let p26:=nn (fun hu=>k318 hu p20 p15 p24 p25)
   let p27:=fun hu=>k123 p26 hu
   let p28:=nn (fun hu=>k45 hu p20 p27)
   let p29:=fun hu=>k131 hu p28
   let p30:=fun hu=>k277 hu p18 p26
   let p31:=nn (fun hu=>k18 hu p30 p19)
   let p32:=fun hu=>k162 p31 hu
   let p33:=fun hu=>k120 p26 hu
   let p34:=nn (fun hu=>k33 p32 hu p33)
   let p35:=fun hu=>k129 hu p34
   let p36:=fun hu=>k108 hu p31
   let p37:=fun hu=>k299 hu
   let p38:=nn (fun hu=>k9 p36 p37 hu)
   let p39:=fun hu=>k107 p38 hu
   k13 p29 p35 p39
  have k320:c 8 = 2 → c 38 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k254 hu
   let p1:=fun hu=>k117 a0 hu
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k210 hu p2
   let p4:=fun hu=>k255 hu
   let p5:=nn (fun hu=>k319 hu a2)
   let p6:=fun hu=>k219 hu p5
   let p7:=nn (fun hu=>k32 p4 p6 hu)
   let p8:=fun hu=>k213 hu p7
   let p9:=nn (fun hu=>k28 hu p3 p8)
   let p10:=fun hu=>k90 hu p9
   let p11:=fun hu=>k277 hu p10 a0
   let p12:=fun hu=>k166 hu a2
   let p13:=nn (fun hu=>k18 hu p11 p12)
   let p14:=fun hu=>k108 hu p13
   let p15:=fun hu=>k299 hu
   let p16:=nn (fun hu=>k9 p14 p15 hu)
   let p17:=fun hu=>k123 a0 hu
   let p18:=nn (fun hu=>k45 hu a1 p17)
   let p19:=fun hu=>k131 hu p18
   let p20:=fun hu=>k214 p9 hu
   let p21:=fun hu=>k120 a0 hu
   let p22:=nn (fun hu=>k33 p20 hu p21)
   let p23:=fun hu=>k129 hu p22
   let p24:=nn (fun hu=>k13 p19 p23 hu)
   k107 p16 p24
  have k321:c 46 = 1 → c 20 ≠ 2 → c 4 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 hu a0
   let p1:=nn (fun hu=>k24 hu p0 a1)
   let p2:=fun hu=>k75 hu p1
   let p3:=fun hu=>k229 hu a0
   let p4:=nn (fun hu=>k37 a3 p3 hu)
   let p5:=fun hu=>k83 hu p4
   k5 p2 a2 p5
  have k322:c 46 = 0 → c 8 ≠ 2 → c 38 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k313 a2 a1 hu a0)
   let p1:=fun hu=>k173 hu a0
   let p2:=nn (fun hu=>k19 p1 a3 hu)
   k151 p0 p2
  have k323:c 38 ≠ 1 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k259 hu
   let p1:=fun hu=>k257 hu
   let p2:=nn (fun hu=>k319 hu a1)
   let p3:=nn (fun hu=>k300 p2 hu)
   let p4:=fun hu=>k66 hu p3
   let p5:=nn (fun hu=>k3 hu p1 p4)
   let p6:=fun hu=>k62 p5 hu
   let p7:=fun hu=>k320 hu a0 a1
   let p8:=fun hu=>k168 hu p2
   let p9:=fun hu=>k322 hu p7 a0 p8
   let p10:=fun hu=>k302 hu a1
   let p11:=nn (fun hu=>k53 p9 hu p10)
   let p12:=fun hu=>k229 hu p11
   let p13:=nn (fun hu=>k37 p6 p12 hu)
   let p14:=fun hu=>k147 hu p13
   let p15:=nn (fun hu=>k15 hu p0 p14)
   let p16:=fun hu=>k144 p15 hu
   let p17:=fun hu=>k83 hu p13
   let p18:=nn (fun hu=>k318 p7 a0 p16 hu p17)
   let p19:=fun hu=>k154 p18 hu
   let p20:=nn (fun hu=>k321 p11 p19 hu p6)
   let p21:=fun hu=>k79 p20 hu
   let p22:=nn (fun hu=>k27 p16 p21 hu)
   let p23:=fun hu=>k85 p20 hu
   let p24:=fun hu=>k309 hu p23 p7
   let p25:=nn (fun hu=>k45 p24 a0 hu)
   k207 p22 p25
  have k324:c 23 ≠ 0 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k323 hu a1)
   let p1:=fun hu=>k122 hu p0
   let p2:=fun hu=>k254 hu
   let p3:=fun hu=>k166 hu a1
   let p4:=nn (fun hu=>k316 p0 a0 hu p3)
   let p5:=fun hu=>k90 p4 hu
   let p6:=fun hu=>k255 hu
   let p7:=nn (fun hu=>k319 hu a1)
   let p8:=fun hu=>k219 hu p7
   let p9:=nn (fun hu=>k32 p6 p8 hu)
   let p10:=fun hu=>k213 hu p9
   let p11:=nn (fun hu=>k28 p5 hu p10)
   let p12:=fun hu=>k210 p11 hu
   let p13:=nn (fun hu=>k30 p2 p12 hu)
   let p14:=fun hu=>k117 hu p13
   let p15:=nn (fun hu=>k10 hu p1 p14)
   let p16:=fun hu=>k87 p4 hu
   let p17:=nn (fun hu=>k18 p16 hu p3)
   let p18:=fun hu=>k163 p17 hu
   let p19:=fun hu=>k263 hu
   let p20:=fun hu=>k206 hu p0
   let p21:=nn (fun hu=>k27 a0 p20 hu)
   let p22:=fun hu=>k209 p21 hu
   let p23:=nn (fun hu=>k46 hu p19 p22)
   let p24:=fun hu=>k134 hu p23
   let p25:=fun hu=>k132 hu p0
   let p26:=nn (fun hu=>k13 p24 p25 hu)
   let p27:=fun hu=>k130 p26 hu
   let p28:=nn (fun hu=>k33 hu p18 p27)
   k118 p15 p28
  have k325:c 47 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k324 hu a0)
   let p1:=nn (fun hu=>k323 hu a0)
   let p2:=fun hu=>k241 hu p1
   let p3:=fun hu=>k257 hu
   let p4:=nn (fun hu=>k319 hu a0)
   let p5:=nn (fun hu=>k300 p4 hu)
   let p6:=fun hu=>k66 hu p5
   let p7:=nn (fun hu=>k3 hu p3 p6)
   let p8:=fun hu=>k62 p7 hu
   let p9:=fun hu=>k144 hu p0
   let p10:=fun hu=>k259 hu
   let p11:=nn (fun hu=>k15 p9 p10 hu)
   let p12:=fun hu=>k147 p11 hu
   let p13:=nn (fun hu=>k37 p8 hu p12)
   let p14:=fun hu=>k229 p13 hu
   let p15:=fun hu=>k302 hu a0
   let p16:=nn (fun hu=>k53 hu p14 p15)
   let p17:=nn (fun hu=>k305 p0 p2 hu p16)
   let p18:=fun hu=>k173 hu p16
   let p19:=fun hu=>k168 hu p4
   let p20:=nn (fun hu=>k19 p18 p19 hu)
   k151 p17 p20
  have k326:c 47 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k265 hu
   let p1:=fun hu=>k325 hu
   k54 a0 p0 p1
  have k327:c 15 = 0 → False :=fun a0=>
   let p0:=fun hu=>k165 a0 hu
   k326 p0
  have k328:c 33 = 0 → False :=fun a0=>
   let p0:=fun hu=>k233 a0 hu
   k326 p0
  have k329:c 31 = 1 → c 23 = 0 → c 38 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k241 hu a2
   let p1:=fun hu=>k257 hu
   let p2:=nn (fun hu=>k300 a0 hu)
   let p3:=fun hu=>k66 hu p2
   let p4:=nn (fun hu=>k3 hu p1 p3)
   let p5:=fun hu=>k62 p4 hu
   let p6:=fun hu=>k144 hu a1
   let p7:=fun hu=>k259 hu
   let p8:=nn (fun hu=>k15 p6 p7 hu)
   let p9:=fun hu=>k147 p8 hu
   let p10:=nn (fun hu=>k37 p5 hu p9)
   let p11:=fun hu=>k229 p10 hu
   let p12:=fun hu=>k253 p2 hu
   let p13:=nn (fun hu=>k53 hu p11 p12)
   let p14:=nn (fun hu=>k305 a1 p0 hu p13)
   let p15:=fun hu=>k173 hu p13
   let p16:=fun hu=>k168 hu a0
   let p17:=nn (fun hu=>k19 p15 p16 hu)
   k151 p14 p17
  have k330:c 23 = 0 → c 8 ≠ 2 → c 38 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k241 hu a2
   let p1:=fun hu=>k329 hu a0 a2
   let p2:=fun hu=>k327 hu
   let p3:=fun hu=>k132 hu a2
   let p4:=fun hu=>k208 a0 hu
   let p5:=fun hu=>k263 hu
   let p6:=nn (fun hu=>k46 p4 p5 hu)
   let p7:=fun hu=>k135 hu p6
   let p8:=nn (fun hu=>k13 hu p3 p7)
   let p9:=fun hu=>k105 hu p8
   let p10:=fun hu=>k299 hu
   let p11:=nn (fun hu=>k9 p9 p10 hu)
   let p12:=fun hu=>k110 p11 hu
   let p13:=nn (fun hu=>k18 p2 hu p12)
   let p14:=fun hu=>k163 p13 hu
   let p15:=fun hu=>k266 hu p14 a1
   let p16:=fun hu=>k88 hu p13
   let p17:=fun hu=>k268 hu p15 p16
   let p18:=nn (fun hu=>k36 hu p1 p17)
   let p19:=fun hu=>k167 hu p18
   let p20:=fun hu=>k328 hu
   let p21:=fun hu=>k93 hu p18
   let p22:=nn (fun hu=>k6 p21 p16 hu)
   let p23:=fun hu=>k98 p22 hu
   let p24:=nn (fun hu=>k39 p20 hu p23)
   let p25:=fun hu=>k171 hu p24
   let p26:=nn (fun hu=>k19 p19 p25 hu)
   let p27:=fun hu=>k151 hu p26
   let p28:=fun hu=>k305 a0 p0 p27 hu
   let p29:=fun hu=>k175 p26 hu
   let p30:=nn (fun hu=>k53 p28 hu p29)
   let p31:=fun hu=>k229 hu p30
   let p32:=fun hu=>k144 hu a0
   let p33:=fun hu=>k259 hu
   let p34:=nn (fun hu=>k15 p32 p33 hu)
   let p35:=fun hu=>k147 p34 hu
   let p36:=nn (fun hu=>k37 hu p31 p35)
   let p37:=fun hu=>k62 hu p36
   let p38:=fun hu=>k257 hu
   let p39:=fun hu=>k225 p18 hu
   let p40:=fun hu=>k252 hu p30
   let p41:=nn (fun hu=>k51 p39 p40 hu)
   let p42:=fun hu=>k66 hu p41
   k3 p37 p38 p42
  have k331:c 16 = 2 → c 29 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k255 hu
   let p1:=fun hu=>k328 hu
   let p2:=fun hu=>k172 a0 hu
   let p3:=nn (fun hu=>k39 p1 hu p2)
   let p4:=fun hu=>k97 hu p3
   let p5:=fun hu=>k327 hu
   let p6:=fun hu=>k163 hu a1
   let p7:=nn (fun hu=>k18 p5 p6 hu)
   let p8:=fun hu=>k89 hu p7
   let p9:=nn (fun hu=>k6 hu p4 p8)
   let p10:=fun hu=>k20 hu a0
   let p11:=nn (fun hu=>k306 p9 p10 hu p2)
   let p12:=fun hu=>k219 hu p11
   let p13:=fun hu=>k90 p9 hu
   let p14:=fun hu=>k215 hu a1
   let p15:=nn (fun hu=>k28 p13 p14 hu)
   let p16:=fun hu=>k213 p15 hu
   k32 p0 p12 p16
  have k332:c 31 = 1 → c 29 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k94 hu a0
   let p1:=fun hu=>k327 hu
   let p2:=fun hu=>k163 hu a1
   let p3:=nn (fun hu=>k18 p1 p2 hu)
   let p4:=fun hu=>k89 hu p3
   let p5:=nn (fun hu=>k6 hu p0 p4)
   let p6:=fun hu=>k215 hu a1
   let p7:=fun hu=>k255 hu
   let p8:=fun hu=>k219 hu a0
   let p9:=nn (fun hu=>k32 p7 p8 hu)
   let p10:=fun hu=>k213 hu p9
   let p11:=nn (fun hu=>k28 hu p6 p10)
   k90 p5 p11
  have k333:c 46 = 1 → c 45 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k252 hu a0
   let p1:=nn (fun hu=>k51 hu p0 a1)
   let p2:=fun hu=>k65 hu p1
   let p3:=fun hu=>k257 hu
   let p4:=fun hu=>k229 hu a0
   let p5:=nn (fun hu=>k37 a2 p4 hu)
   let p6:=fun hu=>k63 hu p5
   k3 p2 p3 p6
  have k334:c 5 = 0 → c 46 ≠ 0 → c 8 ≠ 2 → c 38 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k330 hu a2 a3
   let p1:=fun hu=>k206 hu a3
   let p2:=nn (fun hu=>k27 p0 p1 hu)
   let p3:=fun hu=>k93 a0 hu
   let p4:=fun hu=>k122 hu a3
   let p5:=nn (fun hu=>k10 hu p4 a2)
   let p6:=fun hu=>k118 p5 hu
   let p7:=fun hu=>k263 hu
   let p8:=fun hu=>k209 p2 hu
   let p9:=nn (fun hu=>k46 hu p7 p8)
   let p10:=fun hu=>k134 hu p9
   let p11:=fun hu=>k132 hu a3
   let p12:=nn (fun hu=>k13 p10 p11 hu)
   let p13:=fun hu=>k130 p12 hu
   let p14:=nn (fun hu=>k33 p6 hu p13)
   let p15:=fun hu=>k332 hu p14
   let p16:=nn (fun hu=>k36 p3 p15 hu)
   let p17:=fun hu=>k227 p16 hu
   let p18:=fun hu=>k259 hu
   let p19:=fun hu=>k145 hu p2
   let p20:=nn (fun hu=>k15 hu p18 p19)
   let p21:=fun hu=>k146 p20 hu
   let p22:=fun hu=>k333 hu p17 p21
   let p23:=nn (fun hu=>k53 a1 p22 hu)
   let p24:=fun hu=>k230 hu p23
   let p25:=nn (fun hu=>k280 p2 hu p24)
   let p26:=fun hu=>k75 p25 hu
   let p27:=fun hu=>k198 hu p23
   let p28:=nn (fun hu=>k24 p26 hu p27)
   let p29:=fun hu=>k153 hu p28
   let p30:=nn (fun hu=>k289 a3 p10 hu p23)
   let p31:=fun hu=>k59 hu p30
   let p32:=fun hu=>k256 hu
   let p33:=nn (fun hu=>k2 p31 p32 hu)
   let p34:=fun hu=>k58 p33 hu
   let p35:=nn (fun hu=>k16 hu p29 p34)
   let p36:=fun hu=>k149 p35 hu
   let p37:=nn (fun hu=>k306 a0 p36 p15 hu)
   let p38:=fun hu=>k155 p35 hu
   let p39:=fun hu=>k264 hu
   let p40:=nn (fun hu=>k49 p38 p39 hu)
   k232 p37 p40
  have k335:c 46 = 2 → c 13 ≠ 0 → c 10 ≠ 0 → c 38 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k289 a3 a2 hu a0)
   let p1:=fun hu=>k193 hu p0
   let p2:=fun hu=>k198 hu a0
   let p3:=nn (fun hu=>k24 p1 hu p2)
   let p4:=fun hu=>k153 hu p3
   let p5:=fun hu=>k59 hu p0
   let p6:=fun hu=>k256 hu
   let p7:=nn (fun hu=>k2 p5 p6 hu)
   let p8:=fun hu=>k58 p7 hu
   k16 a1 p4 p8
  have k336:c 46 = 1 → c 31 ≠ 1 → c 16 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a2)
   let p2:=fun hu=>k167 p1 hu
   let p3:=nn (fun hu=>k333 a0 hu a3)
   let p4:=fun hu=>k227 hu p3
   k36 p2 a1 p4
  have k337:c 46 ≠ 0 → c 8 ≠ 2 → c 38 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k334 hu a0 a1 a2
   let p1:=fun hu=>k330 hu a1 a2
   let p2:=nn (fun hu=>k316 a2 p1 p0 hu)
   let p3:=fun hu=>k89 hu p2
   let p4:=nn (fun hu=>k6 p0 hu p3)
   let p5:=fun hu=>k94 p4 hu
   let p6:=fun hu=>k122 hu a2
   let p7:=nn (fun hu=>k10 hu p6 a1)
   let p8:=fun hu=>k118 p7 hu
   let p9:=fun hu=>k164 p2 hu
   let p10:=nn (fun hu=>k33 p8 hu p9)
   let p11:=fun hu=>k331 hu p10
   let p12:=fun hu=>k259 hu
   let p13:=fun hu=>k206 hu a2
   let p14:=nn (fun hu=>k27 p1 p13 hu)
   let p15:=fun hu=>k145 hu p14
   let p16:=nn (fun hu=>k15 hu p12 p15)
   let p17:=fun hu=>k146 p16 hu
   let p18:=fun hu=>k336 hu p5 p11 p17
   let p19:=nn (fun hu=>k53 a0 p18 hu)
   let p20:=fun hu=>k263 hu
   let p21:=fun hu=>k209 p14 hu
   let p22:=nn (fun hu=>k46 hu p20 p21)
   let p23:=fun hu=>k134 hu p22
   let p24:=nn (fun hu=>k335 p19 hu p23 a2)
   let p25:=fun hu=>k264 hu
   let p26:=fun hu=>k328 hu
   let p27:=fun hu=>k97 p4 hu
   let p28:=nn (fun hu=>k39 p26 p27 hu)
   let p29:=fun hu=>k232 p28 hu
   let p30:=nn (fun hu=>k49 hu p25 p29)
   k155 p24 p30
  have k338:c 8 ≠ 2 → c 38 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k337 hu a0 a1)
   let p1:=fun hu=>k196 hu p0
   let p2:=fun hu=>k264 hu
   let p3:=fun hu=>k328 hu
   let p4:=fun hu=>k173 hu p0
   let p5:=fun hu=>k122 hu a1
   let p6:=nn (fun hu=>k10 hu p5 a0)
   let p7:=fun hu=>k118 p6 hu
   let p8:=fun hu=>k263 hu
   let p9:=fun hu=>k330 hu a0 a1
   let p10:=fun hu=>k206 hu a1
   let p11:=nn (fun hu=>k27 p9 p10 hu)
   let p12:=fun hu=>k209 p11 hu
   let p13:=nn (fun hu=>k46 hu p8 p12)
   let p14:=fun hu=>k134 hu p13
   let p15:=fun hu=>k132 hu a1
   let p16:=nn (fun hu=>k13 p14 p15 hu)
   let p17:=fun hu=>k130 p16 hu
   let p18:=nn (fun hu=>k33 p7 hu p17)
   let p19:=fun hu=>k331 hu p18
   let p20:=nn (fun hu=>k19 p4 hu p19)
   let p21:=fun hu=>k171 p20 hu
   let p22:=nn (fun hu=>k39 p3 p21 hu)
   let p23:=fun hu=>k232 p22 hu
   let p24:=nn (fun hu=>k49 hu p2 p23)
   let p25:=fun hu=>k155 hu p24
   let p26:=fun hu=>k150 hu p20
   let p27:=nn (fun hu=>k16 p25 p26 hu)
   let p28:=fun hu=>k154 p27 hu
   let p29:=nn (fun hu=>k24 p1 hu p28)
   let p30:=fun hu=>k76 hu p29
   let p31:=fun hu=>k80 hu p11
   let p32:=nn (fun hu=>k5 hu p30 p31)
   let p33:=fun hu=>k84 p32 hu
   let p34:=fun hu=>k241 hu a1
   let p35:=fun hu=>k256 hu
   let p36:=fun hu=>k58 hu p27
   let p37:=nn (fun hu=>k2 hu p35 p36)
   let p38:=fun hu=>k59 p37 hu
   let p39:=fun hu=>k194 p29 hu
   let p40:=nn (fun hu=>k40 p38 p39 hu)
   let p41:=fun hu=>k237 p40 hu
   k43 p33 p34 p41
  have k339:c 13 = 2 → c 4 ≠ 2 → c 20 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k256 hu
   let p1:=fun hu=>k58 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k59 p2 hu
   let p4:=fun hu=>k154 a0 hu
   let p5:=nn (fun hu=>k24 a2 hu p4)
   let p6:=fun hu=>k194 p5 hu
   let p7:=nn (fun hu=>k40 p3 p6 hu)
   let p8:=fun hu=>k76 hu p5
   let p9:=nn (fun hu=>k5 hu p8 a1)
   let p10:=fun hu=>k84 p9 hu
   k290 p7 p10 a3
  have k340:c 16 = 2 → c 16 ≠ 0 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k172 a0 hu
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k97 hu p2
   let p4:=fun hu=>k331 a0 hu
   let p5:=fun hu=>k120 a2 hu
   let p6:=nn (fun hu=>k33 hu p4 p5)
   let p7:=fun hu=>k214 hu p6
   let p8:=fun hu=>k254 hu
   let p9:=fun hu=>k117 a2 hu
   let p10:=nn (fun hu=>k30 p8 hu p9)
   let p11:=fun hu=>k210 hu p10
   let p12:=nn (fun hu=>k28 p7 p11 hu)
   let p13:=fun hu=>k92 hu p12
   let p14:=nn (fun hu=>k6 hu p3 p13)
   let p15:=fun hu=>k255 hu
   let p16:=fun hu=>k213 p12 hu
   let p17:=nn (fun hu=>k32 p15 hu p16)
   let p18:=fun hu=>k219 p17 hu
   k306 p14 a1 p18 p1
  have k341:c 10 = 0 → c 29 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k128 a0 hu
   let p2:=nn (fun hu=>k33 p1 hu a1)
   let p3:=fun hu=>k163 hu p2
   let p4:=fun hu=>k105 hu a0
   let p5:=fun hu=>k299 hu
   let p6:=nn (fun hu=>k9 p4 p5 hu)
   let p7:=fun hu=>k110 p6 hu
   k18 p0 p3 p7
  have k342:c 46 = 0 → c 16 ≠ 2 → c 38 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k264 hu
   let p1:=fun hu=>k328 hu
   let p2:=fun hu=>k173 hu a0
   let p3:=nn (fun hu=>k19 p2 hu a1)
   let p4:=fun hu=>k171 p3 hu
   let p5:=nn (fun hu=>k39 p1 p4 hu)
   let p6:=fun hu=>k232 p5 hu
   let p7:=nn (fun hu=>k49 hu p0 p6)
   let p8:=fun hu=>k155 hu p7
   let p9:=fun hu=>k150 hu p3
   let p10:=nn (fun hu=>k16 p8 p9 hu)
   let p11:=fun hu=>k263 hu
   let p12:=nn (fun hu=>k338 hu a2)
   let p13:=fun hu=>k120 p12 hu
   let p14:=fun hu=>k341 hu p13
   let p15:=fun hu=>k132 hu a2
   let p16:=nn (fun hu=>k13 p14 p15 hu)
   let p17:=fun hu=>k135 p16 hu
   let p18:=nn (fun hu=>k46 hu p11 p17)
   let p19:=fun hu=>k208 hu p18
   let p20:=fun hu=>k206 hu a2
   let p21:=nn (fun hu=>k27 p19 p20 hu)
   let p22:=fun hu=>k80 hu p21
   let p23:=fun hu=>k196 hu a0
   let p24:=fun hu=>k69 hu p12
   k339 p10 p22 p23 p24
  have k343:c 29 = 1 → c 38 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k331 hu a0
   let p2:=fun hu=>k342 hu p1 a1
   let p3:=fun hu=>k332 hu a0
   let p4:=fun hu=>k259 hu
   let p5:=fun hu=>k263 hu
   let p6:=fun hu=>k34 a0 hu
   let p7:=fun hu=>k341 hu p6
   let p8:=fun hu=>k129 hu a0
   let p9:=nn (fun hu=>k13 p7 p8 hu)
   let p10:=fun hu=>k135 p9 hu
   let p11:=nn (fun hu=>k46 hu p5 p10)
   let p12:=fun hu=>k208 hu p11
   let p13:=fun hu=>k206 hu a1
   let p14:=nn (fun hu=>k27 p12 p13 hu)
   let p15:=fun hu=>k145 hu p14
   let p16:=nn (fun hu=>k15 hu p4 p15)
   let p17:=fun hu=>k146 p16 hu
   let p18:=fun hu=>k336 hu p3 p1 p17
   let p19:=nn (fun hu=>k53 p2 p18 hu)
   let p20:=nn (fun hu=>k335 p19 hu p7 a1)
   let p21:=fun hu=>k149 p20 hu
   let p22:=nn (fun hu=>k19 p21 hu p1)
   let p23:=fun hu=>k171 p22 hu
   let p24:=fun hu=>k155 p20 hu
   let p25:=fun hu=>k264 hu
   let p26:=nn (fun hu=>k49 p24 p25 hu)
   let p27:=fun hu=>k232 hu p26
   k39 p0 p23 p27
  have k344:c 16 = 0 → c 46 ≠ 0 → c 38 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k259 hu
   let p1:=fun hu=>k263 hu
   let p2:=nn (fun hu=>k338 hu a2)
   let p3:=fun hu=>k120 p2 hu
   let p4:=fun hu=>k341 hu p3
   let p5:=fun hu=>k132 hu a2
   let p6:=nn (fun hu=>k13 p4 p5 hu)
   let p7:=fun hu=>k135 p6 hu
   let p8:=nn (fun hu=>k46 hu p1 p7)
   let p9:=fun hu=>k208 hu p8
   let p10:=fun hu=>k206 hu a2
   let p11:=nn (fun hu=>k27 p9 p10 hu)
   let p12:=fun hu=>k145 hu p11
   let p13:=nn (fun hu=>k15 hu p0 p12)
   let p14:=fun hu=>k149 hu a0
   let p15:=fun hu=>k335 hu p14 p4 a2
   let p16:=nn (fun hu=>k53 a1 hu p15)
   let p17:=fun hu=>k255 hu
   let p18:=fun hu=>k343 hu a2
   let p19:=nn (fun hu=>k33 hu p18 p3)
   let p20:=fun hu=>k214 hu p19
   let p21:=fun hu=>k254 hu
   let p22:=fun hu=>k117 p2 hu
   let p23:=nn (fun hu=>k30 p21 hu p22)
   let p24:=fun hu=>k210 hu p23
   let p25:=nn (fun hu=>k28 p20 p24 hu)
   let p26:=fun hu=>k213 p25 hu
   let p27:=nn (fun hu=>k32 p17 hu p26)
   let p28:=fun hu=>k219 p27 hu
   let p29:=fun hu=>k20 a0 hu
   let p30:=nn (fun hu=>k336 p16 p28 p29 hu)
   k146 p13 p30
  have k345:c 46 ≠ 0 → c 38 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k344 hu a0 a1
   let p1:=nn (fun hu=>k338 hu a1)
   let p2:=fun hu=>k340 hu p0 p1
   let p3:=nn (fun hu=>k19 p0 hu p2)
   let p4:=fun hu=>k174 p3 hu
   let p5:=nn (fun hu=>k53 a0 p4 hu)
   let p6:=fun hu=>k120 p1 hu
   let p7:=fun hu=>k341 hu p6
   let p8:=nn (fun hu=>k335 p5 hu p7 a1)
   let p9:=fun hu=>k264 hu
   let p10:=fun hu=>k328 hu
   let p11:=fun hu=>k171 p3 hu
   let p12:=nn (fun hu=>k39 p10 p11 hu)
   let p13:=fun hu=>k232 p12 hu
   let p14:=nn (fun hu=>k49 hu p9 p13)
   k155 p8 p14
  have k346:c 38 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k345 hu a0)
   let p1:=fun hu=>k173 hu p0
   let p2:=nn (fun hu=>k338 hu a0)
   let p3:=fun hu=>k340 hu p1 p2
   k342 p0 p3 a0
  have k347:c 8 = 2 → c 34 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k69 hu a0
   let p1:=nn (fun hu=>k290 a1 hu p0)
   let p2:=fun hu=>k346 hu
   let p3:=fun hu=>k123 a0 hu
   let p4:=nn (fun hu=>k45 hu p2 p3)
   k240 p1 p4
  have k348:c 5 = 0 → c 24 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k93 a0 hu
   let p1:=fun hu=>k7 a0 hu
   let p2:=fun hu=>k268 hu a1 p1
   k36 p0 a2 p2
  have k349:c 29 ≠ 1 → c 8 ≠ 2 → c 31 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k266 hu a0 a1
   let p1:=fun hu=>k348 hu p0 a2
   let p2:=nn (fun hu=>k6 p1 hu a3)
   let p3:=fun hu=>k91 p2 hu
   let p4:=nn (fun hu=>k28 hu p3 p0)
   let p5:=fun hu=>k214 p4 hu
   let p6:=fun hu=>k327 hu
   let p7:=fun hu=>k88 p2 hu
   let p8:=nn (fun hu=>k18 p6 p7 hu)
   let p9:=fun hu=>k164 p8 hu
   k33 p5 a0 p9
  have k350:c 8 ≠ 2 → c 5 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k349 hu a0 a2 a1)
   let p1:=fun hu=>k119 hu p0
   let p2:=nn (fun hu=>k10 hu p1 a0)
   let p3:=fun hu=>k121 p2 hu
   let p4:=fun hu=>k338 a0 hu
   let p5:=fun hu=>k34 p0 hu
   let p6:=fun hu=>k341 hu p5
   let p7:=fun hu=>k129 hu p0
   let p8:=nn (fun hu=>k13 p6 p7 hu)
   let p9:=fun hu=>k133 p8 hu
   k45 p3 p4 p9
  have k351:c 33 = 2 → c 46 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k256 hu
   let p1:=fun hu=>k264 hu
   let p2:=fun hu=>k232 a0 hu
   let p3:=nn (fun hu=>k49 hu p1 p2)
   let p4:=fun hu=>k155 hu p3
   let p5:=fun hu=>k173 hu a1
   let p6:=fun hu=>k172 hu a0
   let p7:=nn (fun hu=>k19 p5 hu p6)
   let p8:=fun hu=>k150 hu p7
   let p9:=nn (fun hu=>k16 p4 p8 hu)
   let p10:=fun hu=>k58 hu p9
   let p11:=nn (fun hu=>k2 hu p0 p10)
   let p12:=fun hu=>k59 p11 hu
   let p13:=fun hu=>k196 hu a1
   let p14:=fun hu=>k154 p9 hu
   let p15:=nn (fun hu=>k24 p13 hu p14)
   let p16:=fun hu=>k194 p15 hu
   let p17:=fun hu=>k98 hu a0
   let p18:=fun hu=>k168 p7 hu
   let p19:=nn (fun hu=>k350 hu p17 p18)
   let p20:=fun hu=>k347 p19 hu
   k40 p12 p16 p20
  have k352:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k173 hu a0
   let p1:=fun hu=>k328 hu
   let p2:=fun hu=>k351 hu a0
   let p3:=nn (fun hu=>k39 p1 hu p2)
   let p4:=fun hu=>k171 hu p3
   let p5:=fun hu=>k346 hu
   let p6:=nn (fun hu=>k322 a0 hu p5 p4)
   let p7:=fun hu=>k340 hu p0 p6
   k19 p0 p4 p7
  have k353:c 34 = 1 → c 45 ≠ 2 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k123 a2 hu
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k352 hu
   let p4:=fun hu=>k11 hu a2
   let p5:=fun hu=>k205 hu p2
   let p6:=fun hu=>k120 a2 hu
   let p7:=fun hu=>k341 hu p6
   let p8:=fun hu=>k292 a0 p4 p5 p7 p1 hu
   let p9:=nn (fun hu=>k53 p3 hu p8)
   let p10:=nn (fun hu=>k333 p9 a1 hu)
   let p11:=fun hu=>k81 hu p10
   let p12:=fun hu=>k38 p10 hu
   let p13:=fun hu=>k280 hu p11 p12
   let p14:=fun hu=>k69 hu a2
   let p15:=fun hu=>k194 hu a0
   k303 p2 p13 p14 p11 p15
  have k354:c 16 = 0 → c 31 ≠ 1 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=fun hu=>k345 p0 hu
   let p2:=fun hu=>k123 a2 hu
   let p3:=nn (fun hu=>k45 hu p1 p2)
   let p4:=fun hu=>k167 a0 hu
   let p5:=nn (fun hu=>k36 p4 a1 hu)
   let p6:=fun hu=>k227 p5 hu
   let p7:=fun hu=>k353 hu p6 a2
   let p8:=fun hu=>k347 a2 hu
   let p9:=nn (fun hu=>k40 hu p7 p8)
   let p10:=fun hu=>k193 hu p9
   let p11:=fun hu=>k149 hu a0
   let p12:=fun hu=>k59 hu p9
   let p13:=fun hu=>k256 hu
   let p14:=nn (fun hu=>k2 p12 p13 hu)
   let p15:=fun hu=>k58 p14 hu
   let p16:=nn (fun hu=>k16 p11 hu p15)
   let p17:=fun hu=>k153 p16 hu
   let p18:=nn (fun hu=>k24 p10 p17 hu)
   let p19:=fun hu=>k198 p18 hu
   let p20:=nn (fun hu=>k53 p0 hu p19)
   let p21:=nn (fun hu=>k333 p20 p6 hu)
   let p22:=fun hu=>k81 hu p21
   let p23:=fun hu=>k38 p21 hu
   let p24:=fun hu=>k280 hu p22 p23
   let p25:=fun hu=>k69 hu a2
   k303 p3 p24 p25 p22 p17
  have k355:c 33 = 2 → c 16 ≠ 0 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k256 hu
   let p1:=fun hu=>k264 hu
   let p2:=fun hu=>k232 a0 hu
   let p3:=nn (fun hu=>k49 hu p1 p2)
   let p4:=fun hu=>k155 hu p3
   let p5:=fun hu=>k172 hu a0
   let p6:=nn (fun hu=>k19 a1 hu p5)
   let p7:=fun hu=>k150 hu p6
   let p8:=nn (fun hu=>k16 p4 p7 hu)
   let p9:=fun hu=>k58 hu p8
   let p10:=nn (fun hu=>k2 hu p0 p9)
   let p11:=fun hu=>k11 hu a2
   let p12:=fun hu=>k346 hu
   let p13:=fun hu=>k123 a2 hu
   let p14:=nn (fun hu=>k45 hu p12 p13)
   let p15:=fun hu=>k205 hu p14
   let p16:=fun hu=>k120 a2 hu
   let p17:=fun hu=>k341 hu p16
   let p18:=fun hu=>k351 a0 hu
   let p19:=fun hu=>k174 p6 hu
   let p20:=nn (fun hu=>k53 p18 p19 hu)
   let p21:=fun hu=>k292 hu p11 p15 p17 p13 p20
   let p22:=fun hu=>k347 a2 hu
   let p23:=nn (fun hu=>k40 hu p21 p22)
   k59 p10 p23
  have k356:c 16 ≠ 0 → c 8 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k340 hu a0 a1
   let p1:=nn (fun hu=>k19 a0 hu p0)
   let p2:=fun hu=>k328 hu
   let p3:=fun hu=>k355 hu a0 a1
   let p4:=nn (fun hu=>k39 p2 hu p3)
   k171 p1 p4
  have k357:c 8 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k356 hu a0)
   let p1:=nn (fun hu=>k354 p0 hu a0)
   let p2:=fun hu=>k332 p1 hu
   let p3:=fun hu=>k120 a0 hu
   let p4:=nn (fun hu=>k33 hu p2 p3)
   let p5:=fun hu=>k214 hu p4
   let p6:=fun hu=>k254 hu
   let p7:=fun hu=>k117 a0 hu
   let p8:=nn (fun hu=>k30 p6 hu p7)
   let p9:=fun hu=>k210 hu p8
   let p10:=fun hu=>k255 hu
   let p11:=fun hu=>k219 hu p1
   let p12:=nn (fun hu=>k32 p10 p11 hu)
   let p13:=fun hu=>k213 hu p12
   k28 p5 p9 p13
  have k358:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k346 hu
   let p1:=fun hu=>k357 hu
   k312 a0 p0 p1
  have k359:c 32 = 2 → c 36 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k352 hu
   let p1:=fun hu=>k230 a0 hu
   let p2:=nn (fun hu=>k53 p0 hu p1)
   let p3:=fun hu=>k357 hu
   let p4:=fun hu=>k346 hu
   let p5:=fun hu=>k259 hu
   let p6:=fun hu=>k147 hu a0
   let p7:=nn (fun hu=>k15 hu p5 p6)
   let p8:=fun hu=>k144 p7 hu
   let p9:=fun hu=>k83 hu a0
   let p10:=nn (fun hu=>k318 p3 p4 p8 hu p9)
   let p11:=fun hu=>k154 p10 hu
   let p12:=fun hu=>k38 hu a0
   let p13:=nn (fun hu=>k321 p2 p11 hu p12)
   let p14:=fun hu=>k309 hu a1 p3
   let p15:=nn (fun hu=>k45 p14 p4 hu)
   let p16:=fun hu=>k207 hu p15
   let p17:=nn (fun hu=>k27 p8 hu p16)
   k79 p13 p17
  have k360:c 31 ≠ 1 → c 31 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k36 a1 a0 hu)
   let p1:=fun hu=>k95 hu p0
   let p2:=nn (fun hu=>k350 hu p1 a0)
   let p3:=fun hu=>k354 hu a0 p2
   k356 p3 p2
  have k361:c 45 = 2 → False :=fun a0=>
   let p0:=fun hu=>k257 hu
   let p1:=fun hu=>k66 hu a0
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k62 p2 hu
   let p4:=fun hu=>k352 hu
   let p5:=fun hu=>k253 a0 hu
   let p6:=nn (fun hu=>k53 p4 hu p5)
   let p7:=fun hu=>k229 hu p6
   let p8:=nn (fun hu=>k37 p3 p7 hu)
   let p9:=nn (fun hu=>k359 p8 hu)
   let p10:=fun hu=>k358 hu
   let p11:=fun hu=>k83 hu p8
   let p12:=nn (fun hu=>k317 p9 p10 hu p11)
   let p13:=fun hu=>k85 hu p9
   let p14:=nn (fun hu=>k321 p6 hu p13 p3)
   k154 p12 p14
  have k362:c 31 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k300 a0 hu)
   k361 p0
  have k363:c 5 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k362 hu
   k350 p0 a0 p1
  have k364:c 33 = 2 → False :=fun a0=>
   let p0:=fun hu=>k98 hu a0
   k363 p0
  have k365:c 16 = 0 → False :=fun a0=>
   let p0:=fun hu=>k167 a0 hu
   let p1:=nn (fun hu=>k360 hu p0)
   k362 p1
  have k366:c 45 = 0 → False :=fun a0=>
   let p0:=fun hu=>k52 a0 hu
   let p1:=fun hu=>k300 hu p0
   let p2:=fun hu=>k225 hu a0
   k360 p1 p2
  have k367:c 33 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k364 hu
   k39 p0 a0 p1
  have k368:c 45 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k361 hu
   k51 p0 a0 p1
  have k369:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k171 a0 hu
   k367 p0
  have k370:c 46 = 1 → False :=fun a0=>
   let p0:=fun hu=>k252 hu a0
   k368 p0
  have k371:c 16 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k365 hu
   let p1:=fun hu=>k369 hu
   k19 p0 p1 a0
  have k372:c 46 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k352 hu
   let p1:=fun hu=>k370 hu
   k53 p0 p1 a0
  have k373:False :=
   let p0:=nn (fun hu=>k371 hu)
   let p1:=nn (fun hu=>k372 hu)
   k175 p0 p1
  exact k373
