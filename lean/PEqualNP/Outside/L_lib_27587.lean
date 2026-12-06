import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27587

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

end PEqualNP.Outside.L_lib_27587

open PEqualNP.Outside.L_lib_27587 in
theorem PEqualNP.Outside.L_lib_27587 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 12), (0, 14), (0, 47), (1, 3), (1, 9), (1, 30), (1, 32), (2, 8), (2, 20), (2, 38), (3, 20), (3, 38), (4, 6), (4, 7), (4, 10), (4, 23), (5, 22), (5, 46), (5, 47), (6, 18), (6, 27), (7, 16), (7, 27), (7, 34), (8, 13), (8, 33), (8, 39), (9, 13), (9, 35), (9, 39), (10, 18), (10, 36), (11, 18), (11, 29), (11, 33), (12, 28), (12, 41), (13, 26), (13, 30), (14, 18), (14, 22), (14, 36), (15, 25), (15, 36), (15, 45), (15, 48), (16, 18), (16, 19), (17, 21), (17, 42), (17, 45), (17, 48), (18, 25), (18, 34), (18, 37), (18, 40), (18, 42), (18, 43), (18, 44), (18, 45), (19, 27), (19, 33), (19, 44), (20, 32), (20, 33), (21, 29), (21, 37), (21, 40), (22, 41), (22, 47), (23, 25), (23, 34), (23, 36), (24, 32), (24, 33), (24, 38), (26, 31), (26, 38), (27, 43), (28, 41), (28, 46), (28, 47), (29, 31), (29, 42), (30, 38), (31, 40), (31, 44), (32, 35), (33, 43), (35, 38), (37, 48), (38, 39), (41, 48), (46, 47)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 5) (col0 47) (col0 n)
  have h : ∀ e ∈ [(0, 12), (0, 14), (0, 47), (1, 3), (1, 9), (1, 30), (1, 32), (2, 8), (2, 20), (2, 38), (3, 20), (3, 38), (4, 6), (4, 7), (4, 10), (4, 23), (5, 22), (5, 46), (5, 47), (6, 18), (6, 27), (7, 16), (7, 27), (7, 34), (8, 13), (8, 33), (8, 39), (9, 13), (9, 35), (9, 39), (10, 18), (10, 36), (11, 18), (11, 29), (11, 33), (12, 28), (12, 41), (13, 26), (13, 30), (14, 18), (14, 22), (14, 36), (15, 25), (15, 36), (15, 45), (15, 48), (16, 18), (16, 19), (17, 21), (17, 42), (17, 45), (17, 48), (18, 25), (18, 34), (18, 37), (18, 40), (18, 42), (18, 43), (18, 44), (18, 45), (19, 27), (19, 33), (19, 44), (20, 32), (20, 33), (21, 29), (21, 37), (21, 40), (22, 41), (22, 47), (23, 25), (23, 34), (23, 36), (24, 32), (24, 33), (24, 38), (26, 31), (26, 38), (27, 43), (28, 41), (28, 46), (28, 47), (29, 31), (29, 42), (30, 38), (31, 40), (31, 44), (32, 35), (33, 43), (35, 38), (37, 48), (38, 39), (41, 48), (46, 47)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 5) (col0 47) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 5 = 0 := perm_left (col0 5) (col0 47)
  have cv0 : c 47 = 1 := perm_right (col0 5) (col0 47) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e93 := (peel h).1
  have k0 : c 5 ≠ 0 → False := fun h => h cu0
  have k1 : c 47 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k8 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k9 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k10 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k11 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k12 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k13 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k14 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k15 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k16 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k17 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k18 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k19 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k20 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k21 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k22 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k23 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k24 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k25 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k26 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k27 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k28 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k29 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k30 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k31 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k32 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k33 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k34 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k35 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k36 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k37 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k38 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k39 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k40 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k41 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k42 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k43 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k44 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k45 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k46 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k47 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k48 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k49 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k50 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k51 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k52 : c 0 = 2 → c 12 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k53 : c 0 = 0 → c 14 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k54 : c 0 = 1 → c 47 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k55 : c 1 = 0 → c 3 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k56 : c 1 = 1 → c 3 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k57 : c 1 = 2 → c 3 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k58 : c 1 = 0 → c 9 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k59 : c 1 = 1 → c 9 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k60 : c 1 = 2 → c 9 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k61 : c 1 = 0 → c 30 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k62 : c 1 = 1 → c 30 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k63 : c 1 = 2 → c 30 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k64 : c 1 = 0 → c 32 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k65 : c 1 = 1 → c 32 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k66 : c 1 = 2 → c 32 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k67 : c 2 = 0 → c 8 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k68 : c 2 = 1 → c 8 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k69 : c 2 = 2 → c 8 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k70 : c 2 = 0 → c 20 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k71 : c 2 = 1 → c 20 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k72 : c 2 = 2 → c 20 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k73 : c 2 = 0 → c 38 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k74 : c 2 = 1 → c 38 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k75 : c 2 = 2 → c 38 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k76 : c 3 = 0 → c 20 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k77 : c 3 = 1 → c 20 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k78 : c 3 = 2 → c 20 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k79 : c 3 = 0 → c 38 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k80 : c 3 = 1 → c 38 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k81 : c 3 = 2 → c 38 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k82 : c 4 = 0 → c 6 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k83 : c 4 = 1 → c 6 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k84 : c 4 = 2 → c 6 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k85 : c 4 = 0 → c 7 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k86 : c 4 = 2 → c 7 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k87 : c 4 = 1 → c 10 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k88 : c 4 = 0 → c 23 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k89 : c 4 = 1 → c 23 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k90 : c 4 = 2 → c 23 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k91 : c 5 = 0 → c 22 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k92 : c 5 = 0 → c 46 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k93 : c 6 = 0 → c 18 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k94 : c 6 = 2 → c 18 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k95 : c 6 = 0 → c 27 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k96 : c 6 = 1 → c 27 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k97 : c 6 = 2 → c 27 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k98 : c 7 = 0 → c 16 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k99 : c 7 = 1 → c 16 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k100 : c 7 = 2 → c 16 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k101 : c 7 = 0 → c 27 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k102 : c 7 = 1 → c 27 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k103 : c 7 = 2 → c 27 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k104 : c 7 = 0 → c 34 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k105 : c 7 = 1 → c 34 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k106 : c 7 = 2 → c 34 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k107 : c 8 = 0 → c 13 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k108 : c 8 = 1 → c 13 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k109 : c 8 = 2 → c 13 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k110 : c 8 = 0 → c 33 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k111 : c 8 = 1 → c 33 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k112 : c 8 = 2 → c 33 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k113 : c 8 = 0 → c 39 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k114 : c 8 = 1 → c 39 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k115 : c 8 = 2 → c 39 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k116 : c 9 = 0 → c 13 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k117 : c 9 = 1 → c 13 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k118 : c 9 = 2 → c 13 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k119 : c 9 = 0 → c 35 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k120 : c 9 = 1 → c 35 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k121 : c 9 = 2 → c 35 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k122 : c 9 = 0 → c 39 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k123 : c 9 = 1 → c 39 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k124 : c 9 = 2 → c 39 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k125 : c 10 = 0 → c 18 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k126 : c 10 = 2 → c 18 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k127 : c 10 = 0 → c 36 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k128 : c 10 = 2 → c 36 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k129 : c 11 = 0 → c 18 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k130 : c 11 = 2 → c 18 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k131 : c 11 = 0 → c 29 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k132 : c 11 = 1 → c 29 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k133 : c 11 = 2 → c 29 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k134 : c 11 = 0 → c 33 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k135 : c 11 = 1 → c 33 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k136 : c 11 = 2 → c 33 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k137 : c 12 = 0 → c 28 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k138 : c 12 = 1 → c 41 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k139 : c 13 = 0 → c 26 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k140 : c 13 = 1 → c 26 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k141 : c 13 = 2 → c 26 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k142 : c 13 = 0 → c 30 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k143 : c 13 = 1 → c 30 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k144 : c 13 = 2 → c 30 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k145 : c 14 = 1 → c 18 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k146 : c 14 = 2 → c 22 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k147 : c 14 = 1 → c 36 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k148 : c 15 = 0 → c 25 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k149 : c 15 = 1 → c 25 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k150 : c 15 = 2 → c 25 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k151 : c 15 = 0 → c 36 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k152 : c 15 = 2 → c 36 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k153 : c 15 = 0 → c 45 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k154 : c 15 = 1 → c 45 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k155 : c 15 = 2 → c 45 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k156 : c 15 = 0 → c 48 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k157 : c 15 = 2 → c 48 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k158 : c 16 = 0 → c 18 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k159 : c 16 = 2 → c 18 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k160 : c 16 = 0 → c 19 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k161 : c 16 = 1 → c 19 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k162 : c 16 = 2 → c 19 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k163 : c 17 = 0 → c 21 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k164 : c 17 = 1 → c 21 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k165 : c 17 = 2 → c 21 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k166 : c 17 = 0 → c 42 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k167 : c 17 = 1 → c 42 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k168 : c 17 = 2 → c 42 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k169 : c 17 = 0 → c 45 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k170 : c 17 = 1 → c 45 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k171 : c 17 = 2 → c 45 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k172 : c 17 = 0 → c 48 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k173 : c 17 = 2 → c 48 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k174 : c 18 = 0 → c 25 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k175 : c 18 = 2 → c 25 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k176 : c 18 = 0 → c 34 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k177 : c 18 = 2 → c 34 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k178 : c 18 = 0 → c 37 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k179 : c 18 = 2 → c 37 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k180 : c 18 = 0 → c 40 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k181 : c 18 = 2 → c 40 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k182 : c 18 = 0 → c 42 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k183 : c 18 = 1 → c 42 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k184 : c 18 = 2 → c 42 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k185 : c 18 = 0 → c 43 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k186 : c 18 = 2 → c 43 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k187 : c 18 = 0 → c 44 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k188 : c 18 = 2 → c 44 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k189 : c 18 = 0 → c 45 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k190 : c 18 = 2 → c 45 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k191 : c 19 = 0 → c 27 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k192 : c 19 = 1 → c 27 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k193 : c 19 = 2 → c 27 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k194 : c 19 = 0 → c 33 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k195 : c 19 = 1 → c 33 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k196 : c 19 = 2 → c 33 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k197 : c 19 = 0 → c 44 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k198 : c 19 = 1 → c 44 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k199 : c 19 = 2 → c 44 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k200 : c 20 = 0 → c 32 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k201 : c 20 = 1 → c 32 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k202 : c 20 = 2 → c 32 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k203 : c 20 = 0 → c 33 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k204 : c 20 = 1 → c 33 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k205 : c 20 = 2 → c 33 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k206 : c 21 = 0 → c 29 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k207 : c 21 = 2 → c 29 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k208 : c 21 = 1 → c 37 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k209 : c 21 = 0 → c 40 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k210 : c 21 = 1 → c 40 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k211 : c 21 = 2 → c 40 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k212 : c 22 = 2 → c 41 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k213 : c 22 = 1 → c 47 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k214 : c 23 = 0 → c 25 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k215 : c 23 = 1 → c 25 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k216 : c 23 = 2 → c 25 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k217 : c 23 = 0 → c 34 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k218 : c 23 = 1 → c 34 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k219 : c 23 = 2 → c 34 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k220 : c 23 = 0 → c 36 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k221 : c 23 = 2 → c 36 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k222 : c 24 = 0 → c 32 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k223 : c 24 = 1 → c 32 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k224 : c 24 = 2 → c 32 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k225 : c 24 = 0 → c 33 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k226 : c 24 = 1 → c 33 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k227 : c 24 = 2 → c 33 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k228 : c 24 = 0 → c 38 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k229 : c 24 = 1 → c 38 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k230 : c 24 = 2 → c 38 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k231 : c 26 = 0 → c 31 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k232 : c 26 = 1 → c 31 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k233 : c 26 = 2 → c 31 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k234 : c 26 = 0 → c 38 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k235 : c 26 = 1 → c 38 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k236 : c 26 = 2 → c 38 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k237 : c 27 = 0 → c 43 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k238 : c 27 = 1 → c 43 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k239 : c 27 = 2 → c 43 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k240 : c 28 = 0 → c 41 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k241 : c 28 = 2 → c 46 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k242 : c 28 = 1 → c 47 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k243 : c 29 = 0 → c 31 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k244 : c 29 = 1 → c 31 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k245 : c 29 = 2 → c 31 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k246 : c 29 = 0 → c 42 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k247 : c 29 = 1 → c 42 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k248 : c 29 = 2 → c 42 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k249 : c 30 = 0 → c 38 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k250 : c 30 = 1 → c 38 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k251 : c 30 = 2 → c 38 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k252 : c 31 = 0 → c 40 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k253 : c 31 = 1 → c 40 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k254 : c 31 = 2 → c 40 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k255 : c 31 = 0 → c 44 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k256 : c 31 = 1 → c 44 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k257 : c 31 = 2 → c 44 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k258 : c 32 = 0 → c 35 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k259 : c 32 = 1 → c 35 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k260 : c 32 = 2 → c 35 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k261 : c 33 = 0 → c 43 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k262 : c 33 = 1 → c 43 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k263 : c 33 = 2 → c 43 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k264 : c 35 = 0 → c 38 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k265 : c 35 = 1 → c 38 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k266 : c 35 = 2 → c 38 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k267 : c 37 = 0 → c 48 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k268 : c 37 = 2 → c 48 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k269 : c 38 = 0 → c 39 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k270 : c 38 = 1 → c 39 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k271 : c 38 = 2 → c 39 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k272 : c 41 = 1 → c 48 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k273 : c 46 = 1 → c 47 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k274 : c 0 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k54 a0 p0
  have k275 : c 22 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k91 p0 a0
  have k276 : c 46 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k92 p0 a0
  have k277 : c 22 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k213 a0 p0
  have k278 : c 22 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k275 hu
    let p1 := fun hu => k277 hu
    k24 p0 p1 a0
  have k279 : c 14 = 2 → False := fun a0 =>
    let p0 := fun hu => k146 a0 hu
    k278 p0
  have k280 : c 41 = 2 → False := fun a0 =>
    let p0 := fun hu => k212 hu a0
    k278 p0
  have k281 : c 28 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k242 a0 p0
  have k282 : c 46 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k273 a0 p0
  have k283 : c 46 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k276 hu
    let p1 := fun hu => k282 hu
    k50 p0 p1 a0
  have k284 : c 28 = 2 → False := fun a0 =>
    let p0 := fun hu => k241 a0 hu
    k283 p0
  have k285 : c 28 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k281 hu
    let p1 := fun hu => k284 hu
    k31 a0 p0 p1
  have k286 : c 12 = 0 → False := fun a0 =>
    let p0 := fun hu => k137 a0 hu
    k285 p0
  have k287 : c 41 = 0 → False := fun a0 =>
    let p0 := fun hu => k240 hu a0
    k285 p0
  have k288 : c 41 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k287 hu
    let p1 := fun hu => k280 hu
    k45 p0 a0 p1
  have k289 : c 12 = 1 → False := fun a0 =>
    let p0 := fun hu => k138 a0 hu
    k288 p0
  have k290 : c 48 = 1 → False := fun a0 =>
    let p0 := fun hu => k272 hu a0
    k288 p0
  have k291 : c 12 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k286 hu
    let p1 := fun hu => k289 hu
    k13 p0 p1 a0
  have k292 : c 0 = 2 → False := fun a0 =>
    let p0 := fun hu => k52 a0 hu
    k291 p0
  have k293 : c 0 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k274 hu
    let p1 := fun hu => k292 hu
    k2 a0 p0 p1
  have k294 : c 14 = 0 → False := fun a0 =>
    let p0 := fun hu => k53 hu a0
    k293 p0
  have k295 : c 14 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k294 hu
    let p1 := fun hu => k279 hu
    k16 p0 a0 p1
  have k296 : c 18 = 1 → False := fun a0 =>
    let p0 := fun hu => k145 hu a0
    k295 p0
  have k297 : c 36 = 1 → False := fun a0 =>
    let p0 := fun hu => k147 hu a0
    k295 p0
  have k298 : c 27 = 1 → c 7 ≠ 2 → c 4 ≠ 1 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k102 hu a0
    let p1 := of_not_ne (fun hu => k8 hu p0 a1)
    let p2 := fun hu => k85 hu p1
    let p3 := fun hu => k96 hu a0
    let p4 := of_not_ne (fun hu => k7 a3 p3 hu)
    let p5 := fun hu => k84 hu p4
    k6 p2 a2 p5
  have k299 : c 33 = 0 → c 32 ≠ 2 → c 13 ≠ 2 → c 30 ≠ 1 → c 3 ≠ 1 → c 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k203 hu a0
    let p1 := fun hu => k110 hu a0
    let p2 := fun hu => k115 hu a5
    let p3 := of_not_ne (fun hu => k9 p1 hu p2)
    let p4 := fun hu => k108 p3 hu
    let p5 := of_not_ne (fun hu => k14 hu p4 a2)
    let p6 := fun hu => k116 hu p5
    let p7 := fun hu => k124 hu a5
    let p8 := of_not_ne (fun hu => k10 p6 hu p7)
    let p9 := fun hu => k59 hu p8
    let p10 := fun hu => k142 p5 hu
    let p11 := of_not_ne (fun hu => k33 p10 a3 hu)
    let p12 := fun hu => k63 hu p11
    let p13 := of_not_ne (fun hu => k3 hu p9 p12)
    let p14 := fun hu => k64 p13 hu
    let p15 := of_not_ne (fun hu => k35 p14 hu a1)
    let p16 := fun hu => k201 hu p15
    let p17 := fun hu => k55 p13 hu
    let p18 := of_not_ne (fun hu => k5 p17 a4 hu)
    let p19 := fun hu => k78 p18 hu
    k22 p0 p16 p19
  have k300 : c 7 = 2 → c 4 ≠ 1 → c 23 ≠ 2 → c 34 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k86 hu a0
    let p1 := of_not_ne (fun hu => k6 hu a1 p0)
    let p2 := fun hu => k88 p1 hu
    let p3 := fun hu => k106 a0 hu
    let p4 := of_not_ne (fun hu => k37 a3 hu p3)
    let p5 := fun hu => k218 hu p4
    k25 p2 p5 a2
  have k301 : c 33 = 0 → c 13 ≠ 2 → c 30 ≠ 1 → c 24 ≠ 1 → c 3 ≠ 1 → c 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k225 hu a0
    let p1 := of_not_ne (fun hu => k27 p0 a3 hu)
    let p2 := of_not_ne (fun hu => k299 a0 hu a1 a2 a4 a5)
    k224 p1 p2
  have k302 : c 38 = 1 → c 39 = 2 → c 26 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k235 hu a0
    let p1 := of_not_ne (fun hu => k29 a2 p0 hu)
    let p2 := fun hu => k141 hu p1
    let p3 := fun hu => k250 hu a0
    let p4 := fun hu => k229 hu a0
    let p5 := fun hu => k80 hu a0
    let p6 := fun hu => k301 hu p2 p3 p4 p5 a1
    let p7 := of_not_ne (fun hu => k36 p6 hu a3)
    let p8 := fun hu => k111 hu p7
    let p9 := fun hu => k115 hu a1
    let p10 := of_not_ne (fun hu => k9 hu p8 p9)
    let p11 := fun hu => k107 p10 hu
    let p12 := of_not_ne (fun hu => k14 p11 hu p2)
    let p13 := fun hu => k117 hu p12
    let p14 := fun hu => k124 hu a1
    let p15 := of_not_ne (fun hu => k10 hu p13 p14)
    let p16 := fun hu => k58 hu p15
    let p17 := fun hu => k204 hu p7
    let p18 := fun hu => k67 hu p10
    let p19 := fun hu => k74 hu a0
    let p20 := of_not_ne (fun hu => k4 p18 p19 hu)
    let p21 := fun hu => k72 p20 hu
    let p22 := of_not_ne (fun hu => k22 hu p17 p21)
    let p23 := fun hu => k76 hu p22
    let p24 := of_not_ne (fun hu => k5 p23 p5 hu)
    let p25 := fun hu => k57 hu p24
    let p26 := of_not_ne (fun hu => k3 p16 hu p25)
    let p27 := fun hu => k200 p22 hu
    let p28 := fun hu => k119 p15 hu
    let p29 := fun hu => k265 hu a0
    let p30 := of_not_ne (fun hu => k38 p28 p29 hu)
    let p31 := fun hu => k260 hu p30
    let p32 := of_not_ne (fun hu => k35 p27 hu p31)
    k65 p26 p32
  have k303 : c 1 = 1 → c 32 ≠ 2 → c 20 ≠ 1 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k65 a0 hu
    let p1 := of_not_ne (fun hu => k35 hu p0 a1)
    let p2 := fun hu => k200 hu p1
    let p3 := fun hu => k56 a0 hu
    let p4 := of_not_ne (fun hu => k5 a3 p3 hu)
    let p5 := fun hu => k78 p4 hu
    k22 p2 a2 p5
  have k304 : c 34 = 2 → c 27 = 1 → c 18 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k106 hu a0
    let p1 := fun hu => k93 hu a2
    let p2 := of_not_ne (fun hu => k298 a1 p0 hu p1)
    let p3 := fun hu => k89 p2 hu
    let p4 := fun hu => k219 hu a0
    let p5 := of_not_ne (fun hu => k25 hu p3 p4)
    let p6 := fun hu => k220 p5 hu
    let p7 := fun hu => k297 hu
    let p8 := fun hu => k125 hu a2
    let p9 := fun hu => k87 p2 hu
    let p10 := of_not_ne (fun hu => k11 p8 p9 hu)
    let p11 := fun hu => k128 p10 hu
    k39 p6 p7 p11
  have k305 : c 36 = 0 → c 23 ≠ 1 → c 25 ≠ 0 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k151 hu a0
    let p1 := of_not_ne (fun hu => k17 p0 hu a3)
    let p2 := fun hu => k149 p1 hu
    let p3 := fun hu => k220 hu a0
    let p4 := of_not_ne (fun hu => k25 p3 a1 hu)
    let p5 := fun hu => k216 p4 hu
    k28 a2 p2 p5
  have k306 : c 27 = 1 → c 18 = 0 → c 15 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k125 hu a1
    let p1 := fun hu => k176 a1 hu
    let p2 := fun hu => k304 hu a0 a1
    let p3 := of_not_ne (fun hu => k37 p1 hu p2)
    let p4 := fun hu => k218 hu p3
    let p5 := fun hu => k174 a1 hu
    let p6 := fun hu => k305 hu p4 p5 a2
    let p7 := fun hu => k297 hu
    let p8 := of_not_ne (fun hu => k39 p6 p7 hu)
    let p9 := fun hu => k128 hu p8
    let p10 := of_not_ne (fun hu => k11 p0 hu p9)
    let p11 := fun hu => k87 hu p10
    let p12 := fun hu => k93 hu a1
    let p13 := of_not_ne (fun hu => k298 a0 hu p11 p12)
    let p14 := fun hu => k221 hu p8
    k300 p13 p11 p14 p1
  have k307 : c 32 ≠ 2 → c 1 ≠ 2 → c 32 ≠ 1 → c 3 ≠ 1 → c 30 ≠ 0 → c 39 = 2 → c 33 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k35 hu a2 a0)
    let p1 := fun hu => k64 hu p0
    let p2 := of_not_ne (fun hu => k3 p1 hu a1)
    let p3 := fun hu => k62 p2 hu
    let p4 := of_not_ne (fun hu => k299 a6 a0 hu p3 a3 a5)
    let p5 := of_not_ne (fun hu => k33 a4 p3 hu)
    k144 p4 p5
  have k308 : c 39 = 2 → c 26 ≠ 0 → c 33 = 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k302 hu a0 a1 a3
    let p1 := fun hu => k271 hu a0
    let p2 := of_not_ne (fun hu => k41 hu p0 p1)
    let p3 := fun hu => k249 hu p2
    let p4 := fun hu => k264 hu p2
    let p5 := fun hu => k79 hu p2
    let p6 := fun hu => k203 hu a2
    let p7 := fun hu => k73 hu p2
    let p8 := fun hu => k110 hu a2
    let p9 := fun hu => k115 hu a0
    let p10 := of_not_ne (fun hu => k9 p8 hu p9)
    let p11 := fun hu => k68 hu p10
    let p12 := of_not_ne (fun hu => k4 p7 p11 hu)
    let p13 := fun hu => k72 p12 hu
    let p14 := of_not_ne (fun hu => k22 p6 hu p13)
    let p15 := fun hu => k77 hu p14
    let p16 := of_not_ne (fun hu => k5 p5 p15 hu)
    let p17 := fun hu => k57 hu p16
    let p18 := fun hu => k201 p14 hu
    let p19 := of_not_ne (fun hu => k307 hu p17 p18 p15 p3 a0 a2)
    let p20 := fun hu => k260 p19 hu
    let p21 := of_not_ne (fun hu => k38 p4 hu p20)
    let p22 := fun hu => k120 hu p21
    let p23 := fun hu => k124 hu a0
    let p24 := of_not_ne (fun hu => k10 hu p22 p23)
    let p25 := fun hu => k58 hu p24
    let p26 := of_not_ne (fun hu => k3 p25 hu p17)
    let p27 := fun hu => k62 p26 hu
    let p28 := fun hu => k116 p24 hu
    let p29 := fun hu => k108 p10 hu
    let p30 := of_not_ne (fun hu => k14 p28 p29 hu)
    let p31 := fun hu => k144 p30 hu
    k33 p3 p27 p31
  have k309 : c 38 = 0 → c 2 ≠ 1 → c 39 ≠ 2 → c 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k269 a0 hu
    let p1 := of_not_ne (fun hu => k43 p0 hu a2)
    let p2 := fun hu => k114 hu p1
    let p3 := fun hu => k73 hu a0
    let p4 := of_not_ne (fun hu => k4 p3 a1 hu)
    let p5 := fun hu => k69 p4 hu
    k9 a3 p2 p5
  have k310 : c 32 = 2 → c 39 ≠ 2 → c 26 ≠ 0 → c 33 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k203 hu a3
    let p1 := fun hu => k202 hu a0
    let p2 := of_not_ne (fun hu => k22 p0 hu p1)
    let p3 := fun hu => k77 hu p2
    let p4 := fun hu => k71 hu p2
    let p5 := fun hu => k110 hu a3
    let p6 := fun hu => k309 hu p4 a1 p5
    let p7 := fun hu => k225 hu a3
    let p8 := fun hu => k224 hu a0
    let p9 := of_not_ne (fun hu => k27 p7 hu p8)
    let p10 := fun hu => k229 p9 hu
    let p11 := of_not_ne (fun hu => k41 p6 p10 hu)
    let p12 := fun hu => k81 hu p11
    let p13 := of_not_ne (fun hu => k5 hu p3 p12)
    let p14 := fun hu => k55 hu p13
    let p15 := fun hu => k66 hu a0
    let p16 := of_not_ne (fun hu => k3 p14 hu p15)
    let p17 := fun hu => k59 p16 hu
    let p18 := fun hu => k62 p16 hu
    let p19 := fun hu => k251 hu p11
    let p20 := of_not_ne (fun hu => k33 hu p18 p19)
    let p21 := fun hu => k142 hu p20
    let p22 := fun hu => k236 hu p11
    let p23 := of_not_ne (fun hu => k29 a2 hu p22)
    let p24 := fun hu => k140 hu p23
    let p25 := of_not_ne (fun hu => k14 p21 p24 hu)
    let p26 := fun hu => k118 hu p25
    let p27 := of_not_ne (fun hu => k10 hu p17 p26)
    let p28 := fun hu => k122 p27 hu
    let p29 := fun hu => k109 hu p25
    let p30 := of_not_ne (fun hu => k9 p5 hu p29)
    let p31 := fun hu => k114 p30 hu
    k43 p28 p31 a1
  have k311 : c 9 = 2 → c 13 ≠ 1 → c 30 ≠ 2 → c 1 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k118 a0 hu
    let p1 := of_not_ne (fun hu => k14 hu a1 p0)
    let p2 := fun hu => k142 p1 hu
    let p3 := fun hu => k60 hu a0
    let p4 := of_not_ne (fun hu => k3 a3 hu p3)
    let p5 := fun hu => k62 p4 hu
    k33 p2 p5 a2
  have k312 : c 38 = 2 → c 32 = 0 → c 39 ≠ 2 → c 26 ≠ 0 → c 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k258 a1 hu
    let p1 := fun hu => k266 hu a0
    let p2 := of_not_ne (fun hu => k38 p0 hu p1)
    let p3 := fun hu => k120 hu p2
    let p4 := fun hu => k236 hu a0
    let p5 := of_not_ne (fun hu => k29 a3 hu p4)
    let p6 := fun hu => k140 hu p5
    let p7 := fun hu => k251 hu a0
    let p8 := fun hu => k64 hu a1
    let p9 := fun hu => k311 hu p6 p7 p8
    let p10 := of_not_ne (fun hu => k10 hu p3 p9)
    let p11 := fun hu => k122 p10 hu
    let p12 := of_not_ne (fun hu => k43 p11 hu a2)
    let p13 := fun hu => k114 hu p12
    let p14 := fun hu => k116 p10 hu
    let p15 := of_not_ne (fun hu => k14 p14 p6 hu)
    let p16 := fun hu => k109 hu p15
    k9 a4 p13 p16
  have k313 : c 20 = 1 → c 32 ≠ 2 → c 39 ≠ 2 → c 26 ≠ 0 → c 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k71 hu a0
    let p1 := fun hu => k309 hu p0 a2 a4
    let p2 := fun hu => k201 a0 hu
    let p3 := of_not_ne (fun hu => k35 hu p2 a1)
    let p4 := fun hu => k312 hu p3 a2 a3 a4
    let p5 := of_not_ne (fun hu => k41 p1 hu p4)
    let p6 := fun hu => k270 p5 hu
    let p7 := of_not_ne (fun hu => k43 hu p6 a2)
    let p8 := fun hu => k122 hu p7
    let p9 := fun hu => k258 p3 hu
    let p10 := fun hu => k265 hu p5
    let p11 := of_not_ne (fun hu => k38 p9 p10 hu)
    let p12 := fun hu => k121 hu p11
    let p13 := of_not_ne (fun hu => k10 p8 hu p12)
    let p14 := fun hu => k117 p13 hu
    let p15 := fun hu => k235 hu p5
    let p16 := of_not_ne (fun hu => k29 a3 p15 hu)
    let p17 := fun hu => k141 hu p16
    let p18 := of_not_ne (fun hu => k14 hu p14 p17)
    let p19 := fun hu => k142 p18 hu
    let p20 := fun hu => k250 hu p5
    let p21 := fun hu => k64 hu p3
    let p22 := fun hu => k59 hu p13
    let p23 := of_not_ne (fun hu => k3 p21 p22 hu)
    let p24 := fun hu => k63 p23 hu
    k33 p19 p20 p24
  have k314 : c 13 ≠ 1 → c 30 ≠ 2 → c 13 ≠ 2 → c 1 ≠ 0 → c 38 ≠ 2 → c 39 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k14 hu a0 a2)
    let p1 := fun hu => k142 p0 hu
    let p2 := of_not_ne (fun hu => k33 p1 hu a1)
    let p3 := fun hu => k250 p2 hu
    let p4 := of_not_ne (fun hu => k41 hu p3 a4)
    let p5 := fun hu => k116 hu p0
    let p6 := fun hu => k311 hu a0 a1 a3
    let p7 := of_not_ne (fun hu => k10 p5 hu p6)
    let p8 := fun hu => k123 p7 hu
    let p9 := of_not_ne (fun hu => k43 hu p8 a5)
    k269 p4 p9
  have k315 : c 30 ≠ 2 → c 13 ≠ 2 → c 1 ≠ 0 → c 38 ≠ 2 → c 32 ≠ 2 → c 39 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k314 hu a0 a1 a2 a3 a5)
    let p1 := fun hu => k143 p0 hu
    let p2 := of_not_ne (fun hu => k33 hu p1 a0)
    let p3 := fun hu => k249 p2 hu
    let p4 := of_not_ne (fun hu => k41 p3 hu a3)
    let p5 := fun hu => k265 hu p4
    let p6 := fun hu => k270 p4 hu
    let p7 := of_not_ne (fun hu => k43 hu p6 a5)
    let p8 := fun hu => k122 hu p7
    let p9 := fun hu => k117 hu p0
    let p10 := of_not_ne (fun hu => k10 p8 p9 hu)
    let p11 := fun hu => k121 p10 hu
    let p12 := of_not_ne (fun hu => k38 hu p5 p11)
    let p13 := fun hu => k258 hu p12
    let p14 := fun hu => k60 hu p10
    let p15 := of_not_ne (fun hu => k3 a2 hu p14)
    let p16 := fun hu => k65 p15 hu
    k35 p13 p16 a4
  have k316 : c 1 = 1 → c 38 ≠ 2 → c 20 ≠ 1 → c 32 ≠ 2 → c 39 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k303 a0 a3 a2 hu)
    let p1 := fun hu => k79 p0 hu
    let p2 := of_not_ne (fun hu => k41 p1 hu a1)
    let p3 := fun hu => k270 p2 hu
    let p4 := of_not_ne (fun hu => k43 hu p3 a4)
    let p5 := fun hu => k122 hu p4
    let p6 := fun hu => k59 a0 hu
    let p7 := fun hu => k65 a0 hu
    let p8 := of_not_ne (fun hu => k35 hu p7 a3)
    let p9 := fun hu => k258 p8 hu
    let p10 := fun hu => k265 hu p2
    let p11 := of_not_ne (fun hu => k38 p9 p10 hu)
    let p12 := fun hu => k121 hu p11
    k10 p5 p6 p12
  have k317 : c 13 = 2 → c 38 ≠ 2 → c 39 ≠ 2 → c 26 ≠ 0 → c 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k109 hu a0
    let p1 := of_not_ne (fun hu => k9 a4 hu p0)
    let p2 := fun hu => k68 hu p1
    let p3 := fun hu => k309 hu p2 a2 a4
    let p4 := fun hu => k141 a0 hu
    let p5 := of_not_ne (fun hu => k29 a3 hu p4)
    let p6 := fun hu => k235 p5 hu
    k41 p3 p6 a1
  have k318 : c 1 ≠ 0 → c 13 ≠ 2 → c 1 ≠ 1 → c 38 ≠ 2 → c 32 ≠ 2 → c 39 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k3 a0 a2 hu)
    let p1 := fun hu => k63 p0 hu
    k315 p1 a1 a0 a3 a4 a5
  have k319 : c 38 ≠ 2 → c 3 ≠ 2 → c 32 ≠ 2 → c 39 ≠ 2 → c 26 ≠ 0 → c 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k317 hu a0 a3 a4 a5
    let p1 := fun hu => k313 hu a2 a3 a4 a5
    let p2 := fun hu => k316 hu a0 p1 a2 a3
    let p3 := of_not_ne (fun hu => k318 hu p0 p2 a0 a2 a3)
    let p4 := fun hu => k58 p3 hu
    let p5 := fun hu => k55 p3 hu
    let p6 := of_not_ne (fun hu => k5 p5 hu a1)
    let p7 := fun hu => k80 p6 hu
    let p8 := of_not_ne (fun hu => k41 hu p7 a0)
    let p9 := fun hu => k269 p8 hu
    let p10 := of_not_ne (fun hu => k43 p9 hu a3)
    let p11 := fun hu => k123 hu p10
    let p12 := fun hu => k264 hu p8
    let p13 := fun hu => k64 p3 hu
    let p14 := of_not_ne (fun hu => k35 p13 hu a2)
    let p15 := fun hu => k259 p14 hu
    let p16 := of_not_ne (fun hu => k38 p12 p15 hu)
    let p17 := fun hu => k121 hu p16
    k10 p4 p11 p17
  have k320 : c 26 ≠ 0 → c 33 = 0 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k225 hu a1
    let p1 := fun hu => k203 hu a1
    let p2 := fun hu => k308 hu a0 a1 a2
    let p3 := fun hu => k310 hu p2 a0 a1
    let p4 := fun hu => k110 hu a1
    let p5 := fun hu => k313 hu p3 p2 a0 p4
    let p6 := of_not_ne (fun hu => k22 p1 p5 hu)
    let p7 := fun hu => k78 hu p6
    let p8 := of_not_ne (fun hu => k319 hu p7 p3 p2 a0 p4)
    let p9 := fun hu => k230 hu p8
    let p10 := of_not_ne (fun hu => k27 p0 hu p9)
    let p11 := fun hu => k312 p8 hu p2 a0 p4
    let p12 := of_not_ne (fun hu => k35 p11 hu p3)
    k223 p10 p12
  have k321 : c 31 = 1 → c 21 ≠ 1 → c 42 ≠ 0 → c 40 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k253 a0 hu
    let p1 := of_not_ne (fun hu => k44 a3 p0 hu)
    let p2 := fun hu => k211 hu p1
    let p3 := of_not_ne (fun hu => k23 hu a1 p2)
    let p4 := fun hu => k163 hu p3
    let p5 := of_not_ne (fun hu => k19 p4 hu a4)
    let p6 := fun hu => k167 p5 hu
    let p7 := fun hu => k206 p3 hu
    let p8 := fun hu => k244 hu a0
    let p9 := of_not_ne (fun hu => k32 p7 p8 hu)
    let p10 := fun hu => k248 p9 hu
    k46 a2 p6 p10
  have k322 : c 42 = 1 → c 29 ≠ 0 → c 21 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k167 hu a0
    let p1 := of_not_ne (fun hu => k19 hu p0 a3)
    let p2 := fun hu => k163 p1 hu
    let p3 := fun hu => k247 hu a0
    let p4 := of_not_ne (fun hu => k32 a1 p3 hu)
    let p5 := fun hu => k207 hu p4
    k23 p2 a2 p5
  have k323 : c 44 = 2 → c 31 ≠ 1 → c 27 ≠ 1 → c 21 ≠ 1 → c 43 ≠ 0 → c 42 ≠ 0 → c 11 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k257 hu a0
    let p1 := of_not_ne (fun hu => k34 hu a1 p0)
    let p2 := fun hu => k231 hu p1
    let p3 := fun hu => k243 hu p1
    let p4 := fun hu => k322 hu p3 a3 a7
    let p5 := of_not_ne (fun hu => k46 a5 p4 hu)
    let p6 := fun hu => k248 hu p5
    let p7 := of_not_ne (fun hu => k32 p3 hu p6)
    let p8 := fun hu => k132 hu p7
    let p9 := of_not_ne (fun hu => k12 a6 p8 hu)
    let p10 := fun hu => k136 p9 hu
    let p11 := fun hu => k320 p2 hu p10
    let p12 := of_not_ne (fun hu => k36 p11 hu p10)
    let p13 := fun hu => k195 hu p12
    let p14 := fun hu => k199 hu a0
    let p15 := of_not_ne (fun hu => k21 hu p13 p14)
    let p16 := fun hu => k191 p15 hu
    let p17 := fun hu => k262 p12 hu
    let p18 := of_not_ne (fun hu => k47 a4 p17 hu)
    let p19 := fun hu => k239 hu p18
    k30 p16 a2 p19
  have k324 : c 7 = 2 → c 18 = 0 → c 15 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k176 a1 hu
    let p1 := fun hu => k106 a0 hu
    let p2 := of_not_ne (fun hu => k37 p0 hu p1)
    let p3 := fun hu => k218 hu p2
    let p4 := fun hu => k174 a1 hu
    let p5 := fun hu => k305 hu p3 p4 a2
    let p6 := fun hu => k297 hu
    let p7 := of_not_ne (fun hu => k39 p5 p6 hu)
    let p8 := fun hu => k221 hu p7
    let p9 := of_not_ne (fun hu => k300 a0 hu p8 p0)
    let p10 := fun hu => k125 hu a1
    let p11 := fun hu => k128 hu p7
    let p12 := of_not_ne (fun hu => k11 p10 hu p11)
    k87 p9 p12
  have k325 : c 29 ≠ 0 → c 29 ≠ 1 → c 21 ≠ 1 → c 42 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k322 hu a0 a2 a4
    let p1 := of_not_ne (fun hu => k32 a0 a1 hu)
    let p2 := fun hu => k248 p1 hu
    k46 a3 p0 p2
  have k326 : c 8 ≠ 0 → c 32 ≠ 2 → c 38 = 2 → c 26 ≠ 0 → c 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k271 a2 hu
    let p1 := fun hu => k313 hu a1 p0 a3 a0
    let p2 := fun hu => k205 hu a4
    let p3 := of_not_ne (fun hu => k22 hu p1 p2)
    let p4 := fun hu => k70 hu p3
    let p5 := fun hu => k112 hu a4
    let p6 := of_not_ne (fun hu => k9 a0 hu p5)
    let p7 := fun hu => k68 hu p6
    let p8 := fun hu => k75 hu a2
    k4 p4 p7 p8
  have k327 : c 32 ≠ 2 → c 38 = 2 → c 13 ≠ 1 → c 26 ≠ 0 → c 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k326 hu a0 a1 a3 a4)
    let p1 := fun hu => k67 hu p0
    let p2 := fun hu => k75 hu a1
    let p3 := of_not_ne (fun hu => k4 p1 hu p2)
    let p4 := fun hu => k71 p3 hu
    let p5 := fun hu => k205 hu a4
    let p6 := of_not_ne (fun hu => k22 hu p4 p5)
    let p7 := fun hu => k200 p6 hu
    let p8 := of_not_ne (fun hu => k35 p7 hu a0)
    let p9 := fun hu => k113 p0 hu
    let p10 := fun hu => k271 a1 hu
    let p11 := of_not_ne (fun hu => k43 p9 hu p10)
    let p12 := fun hu => k123 hu p11
    let p13 := fun hu => k107 p0 hu
    let p14 := of_not_ne (fun hu => k14 p13 a2 hu)
    let p15 := fun hu => k118 hu p14
    let p16 := of_not_ne (fun hu => k10 hu p12 p15)
    let p17 := fun hu => k119 p16 hu
    let p18 := fun hu => k266 hu a1
    let p19 := of_not_ne (fun hu => k38 p17 hu p18)
    k259 p8 p19
  have k328 : c 8 = 0 → c 1 ≠ 2 → c 39 ≠ 2 → c 3 ≠ 2 → c 2 ≠ 2 → c 13 ≠ 1 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k113 a0 hu
    let p1 := of_not_ne (fun hu => k43 p0 hu a2)
    let p2 := fun hu => k123 hu p1
    let p3 := fun hu => k107 a0 hu
    let p4 := of_not_ne (fun hu => k14 p3 a5 hu)
    let p5 := fun hu => k118 hu p4
    let p6 := of_not_ne (fun hu => k10 hu p2 p5)
    let p7 := fun hu => k58 hu p6
    let p8 := of_not_ne (fun hu => k3 p7 hu a1)
    let p9 := fun hu => k67 hu a0
    let p10 := of_not_ne (fun hu => k4 p9 hu a4)
    let p11 := fun hu => k71 p10 hu
    let p12 := of_not_ne (fun hu => k22 hu p11 a6)
    let p13 := fun hu => k76 hu p12
    let p14 := of_not_ne (fun hu => k5 p13 hu a3)
    k56 p8 p14
  have k329 : c 38 = 2 → c 13 ≠ 1 → c 26 ≠ 0 → c 33 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k327 hu a0 a1 a2 a3)
    let p1 := fun hu => k66 hu p0
    let p2 := fun hu => k271 a0 hu
    let p3 := fun hu => k81 hu a0
    let p4 := fun hu => k75 hu a0
    let p5 := fun hu => k205 hu a3
    let p6 := fun hu => k328 hu p1 p2 p3 p4 a1 p5
    let p7 := fun hu => k112 hu a3
    let p8 := of_not_ne (fun hu => k9 p6 hu p7)
    let p9 := fun hu => k68 hu p8
    let p10 := of_not_ne (fun hu => k4 hu p9 p4)
    let p11 := fun hu => k70 p10 hu
    let p12 := of_not_ne (fun hu => k22 p11 hu p5)
    let p13 := fun hu => k77 hu p12
    let p14 := of_not_ne (fun hu => k5 hu p13 p3)
    let p15 := fun hu => k55 hu p14
    let p16 := of_not_ne (fun hu => k3 p15 hu p1)
    let p17 := fun hu => k114 p8 hu
    let p18 := of_not_ne (fun hu => k43 hu p17 p2)
    let p19 := fun hu => k122 hu p18
    let p20 := fun hu => k251 hu a0
    let p21 := fun hu => k311 hu a1 p20 p15
    let p22 := of_not_ne (fun hu => k10 p19 hu p21)
    k59 p16 p22
  have k330 : c 1 = 2 → c 32 ≠ 1 → c 3 ≠ 0 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k66 a0 hu
    let p1 := of_not_ne (fun hu => k35 hu a1 p0)
    let p2 := fun hu => k200 hu p1
    let p3 := fun hu => k57 a0 hu
    let p4 := of_not_ne (fun hu => k5 a2 hu p3)
    let p5 := fun hu => k77 p4 hu
    k22 p2 p5 a3
  have k331 : c 32 ≠ 2 → c 1 ≠ 2 → c 32 ≠ 1 → c 30 ≠ 0 → c 13 ≠ 1 → c 26 ≠ 0 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k35 hu a2 a0)
    let p1 := fun hu => k64 hu p0
    let p2 := of_not_ne (fun hu => k3 p1 hu a1)
    let p3 := fun hu => k62 p2 hu
    let p4 := of_not_ne (fun hu => k33 a3 p3 hu)
    let p5 := fun hu => k144 hu p4
    let p6 := of_not_ne (fun hu => k14 hu a4 p5)
    let p7 := fun hu => k116 hu p6
    let p8 := fun hu => k59 p2 hu
    let p9 := of_not_ne (fun hu => k10 p7 p8 hu)
    let p10 := fun hu => k200 hu p0
    let p11 := of_not_ne (fun hu => k22 p10 hu a6)
    let p12 := fun hu => k107 hu p6
    let p13 := of_not_ne (fun hu => k313 p11 a0 hu a5 p12)
    k124 p9 p13
  have k332 : c 13 = 0 → c 2 ≠ 1 → c 9 ≠ 1 → c 38 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k116 hu a0
    let p1 := of_not_ne (fun hu => k10 p0 a2 hu)
    let p2 := fun hu => k107 hu a0
    let p3 := of_not_ne (fun hu => k309 a3 a1 hu p2)
    k124 p1 p3
  have k333 : c 13 = 2 → c 9 ≠ 1 → c 1 ≠ 2 → c 30 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k118 hu a0
    let p1 := of_not_ne (fun hu => k10 hu a1 p0)
    let p2 := fun hu => k58 hu p1
    let p3 := fun hu => k144 a0 hu
    let p4 := of_not_ne (fun hu => k33 a3 hu p3)
    let p5 := fun hu => k62 hu p4
    k3 p2 p5 a2
  have k334 : c 26 ≠ 0 → c 26 ≠ 2 → c 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k29 a0 hu a1)
    let p1 := fun hu => k140 hu p0
    let p2 := fun hu => k235 p0 hu
    let p3 := fun hu => k329 hu p1 a0 a2
    let p4 := of_not_ne (fun hu => k41 hu p2 p3)
    let p5 := fun hu => k264 hu p4
    let p6 := fun hu => k228 hu p4
    let p7 := fun hu => k227 hu a2
    let p8 := of_not_ne (fun hu => k27 p6 hu p7)
    let p9 := fun hu => k223 p8 hu
    let p10 := fun hu => k79 hu p4
    let p11 := fun hu => k205 hu a2
    let p12 := fun hu => k330 hu p9 p10 p11
    let p13 := fun hu => k249 hu p4
    let p14 := of_not_ne (fun hu => k331 hu p12 p9 p13 p1 a0 p11)
    let p15 := fun hu => k260 p14 hu
    let p16 := of_not_ne (fun hu => k38 p5 hu p15)
    let p17 := fun hu => k120 hu p16
    let p18 := fun hu => k333 hu p17 p12 p13
    let p19 := of_not_ne (fun hu => k14 hu p1 p18)
    let p20 := of_not_ne (fun hu => k332 p19 hu p17 p4)
    let p21 := fun hu => k107 hu p19
    let p22 := fun hu => k112 hu a2
    let p23 := of_not_ne (fun hu => k9 p21 hu p22)
    k68 p20 p23
  have k335 : c 35 = 1 → c 39 ≠ 0 → c 13 ≠ 1 → c 38 ≠ 0 → c 20 ≠ 2 → c 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k265 a0 hu
    let p1 := of_not_ne (fun hu => k41 a3 p0 hu)
    let p2 := fun hu => k271 p1 hu
    let p3 := of_not_ne (fun hu => k43 a1 hu p2)
    let p4 := fun hu => k114 hu p3
    let p5 := of_not_ne (fun hu => k9 hu p4 a5)
    let p6 := fun hu => k81 hu p1
    let p7 := fun hu => k75 hu p1
    let p8 := of_not_ne (fun hu => k328 p5 hu p2 p6 p7 a2 a4)
    let p9 := fun hu => k259 hu a0
    let p10 := of_not_ne (fun hu => k330 p8 p9 hu a4)
    let p11 := fun hu => k76 p10 hu
    let p12 := fun hu => k67 hu p5
    let p13 := of_not_ne (fun hu => k4 p12 hu p7)
    let p14 := fun hu => k71 p13 hu
    k22 p11 p14 a4
  have k336 : c 13 ≠ 1 → c 9 ≠ 1 → c 38 ≠ 0 → c 13 ≠ 0 → c 24 ≠ 2 → c 20 ≠ 2 → c 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k14 a3 a0 hu)
    let p1 := fun hu => k118 hu p0
    let p2 := of_not_ne (fun hu => k10 hu a1 p1)
    let p3 := fun hu => k119 p2 hu
    let p4 := fun hu => k122 p2 hu
    let p5 := fun hu => k335 hu p4 a0 a2 a5 a6
    let p6 := of_not_ne (fun hu => k38 p3 p5 hu)
    let p7 := fun hu => k266 p6 hu
    let p8 := of_not_ne (fun hu => k41 a2 hu p7)
    let p9 := fun hu => k229 hu p8
    let p10 := of_not_ne (fun hu => k27 hu p9 a4)
    let p11 := fun hu => k222 p10 hu
    let p12 := fun hu => k260 hu p6
    let p13 := of_not_ne (fun hu => k35 p11 hu p12)
    let p14 := fun hu => k201 hu p13
    let p15 := of_not_ne (fun hu => k22 hu p14 a5)
    let p16 := fun hu => k76 hu p15
    let p17 := fun hu => k80 hu p8
    let p18 := fun hu => k58 hu p2
    let p19 := fun hu => k65 hu p13
    let p20 := of_not_ne (fun hu => k3 p18 p19 hu)
    let p21 := fun hu => k57 p20 hu
    k5 p16 p17 p21
  have k337 : c 1 = 2 → c 3 ≠ 0 → c 35 ≠ 1 → c 9 ≠ 1 → c 38 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k60 a0 hu
    let p1 := of_not_ne (fun hu => k10 hu a3 p0)
    let p2 := fun hu => k119 p1 hu
    let p3 := of_not_ne (fun hu => k38 p2 a2 hu)
    let p4 := fun hu => k57 a0 hu
    let p5 := of_not_ne (fun hu => k5 a1 hu p4)
    let p6 := fun hu => k80 p5 hu
    let p7 := of_not_ne (fun hu => k41 a4 p6 hu)
    k266 p3 p7
  have k338 : c 38 = 2 → c 1 ≠ 2 → c 3 ≠ 0 → c 30 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k251 hu a0
    let p1 := of_not_ne (fun hu => k33 hu a3 p0)
    let p2 := fun hu => k61 hu p1
    let p3 := fun hu => k81 hu a0
    let p4 := of_not_ne (fun hu => k5 a2 hu p3)
    let p5 := fun hu => k56 hu p4
    k3 p2 p5 a1
  have k339 : c 3 ≠ 0 → c 35 ≠ 1 → c 39 ≠ 0 → c 30 ≠ 1 → c 9 ≠ 1 → c 38 ≠ 0 → c 24 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k337 hu a0 a1 a4 a5
    let p1 := fun hu => k338 hu p0 a0 a3
    let p2 := of_not_ne (fun hu => k41 a5 hu p1)
    let p3 := fun hu => k229 hu p2
    let p4 := of_not_ne (fun hu => k27 hu p3 a6)
    let p5 := fun hu => k222 p4 hu
    let p6 := fun hu => k270 p2 hu
    let p7 := of_not_ne (fun hu => k43 a2 p6 hu)
    let p8 := fun hu => k124 hu p7
    let p9 := of_not_ne (fun hu => k10 hu a4 p8)
    let p10 := fun hu => k58 hu p9
    let p11 := of_not_ne (fun hu => k3 p10 hu p0)
    let p12 := fun hu => k65 p11 hu
    let p13 := fun hu => k119 p9 hu
    let p14 := of_not_ne (fun hu => k38 p13 a1 hu)
    let p15 := fun hu => k260 hu p14
    k35 p5 p12 p15
  have k340 : c 35 ≠ 1 → c 39 ≠ 0 → c 2 ≠ 0 → c 30 ≠ 1 → c 9 ≠ 1 → c 38 ≠ 0 → c 24 ≠ 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k339 hu a0 a1 a3 a4 a5 a6)
    let p1 := fun hu => k76 p0 hu
    let p2 := of_not_ne (fun hu => k22 p1 hu a7)
    let p3 := fun hu => k71 hu p2
    let p4 := of_not_ne (fun hu => k4 a2 p3 hu)
    let p5 := fun hu => k75 p4 hu
    let p6 := of_not_ne (fun hu => k41 a5 hu p5)
    let p7 := fun hu => k270 p6 hu
    let p8 := of_not_ne (fun hu => k43 a1 p7 hu)
    let p9 := fun hu => k124 hu p8
    let p10 := of_not_ne (fun hu => k10 hu a4 p9)
    let p11 := fun hu => k119 p10 hu
    let p12 := fun hu => k229 hu p6
    let p13 := of_not_ne (fun hu => k27 hu p12 a6)
    let p14 := fun hu => k222 p13 hu
    let p15 := fun hu => k201 p2 hu
    let p16 := of_not_ne (fun hu => k35 p14 p15 hu)
    let p17 := fun hu => k260 p16 hu
    k38 p11 a0 p17
  have k341 : c 39 ≠ 0 → c 2 ≠ 0 → c 20 ≠ 2 → c 30 ≠ 1 → c 9 ≠ 1 → c 38 ≠ 0 → c 24 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k340 hu a0 a1 a3 a4 a5 a6 a2)
    let p1 := fun hu => k265 p0 hu
    let p2 := of_not_ne (fun hu => k41 a5 p1 hu)
    let p3 := fun hu => k259 hu p0
    let p4 := fun hu => k75 hu p2
    let p5 := of_not_ne (fun hu => k4 a1 hu p4)
    let p6 := fun hu => k71 p5 hu
    let p7 := of_not_ne (fun hu => k22 hu p6 a2)
    let p8 := fun hu => k76 hu p7
    let p9 := fun hu => k330 hu p3 p8 a2
    k338 p2 p9 p8 a3
  have k342 : c 9 ≠ 1 → c 8 ≠ 2 → c 38 ≠ 0 → c 13 ≠ 0 → c 24 ≠ 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k336 hu a0 a2 a3 a4 a5 a1)
    let p1 := fun hu => k108 hu p0
    let p2 := of_not_ne (fun hu => k9 hu p1 a1)
    let p3 := fun hu => k113 p2 hu
    let p4 := fun hu => k67 hu p2
    let p5 := fun hu => k143 p0 hu
    k341 p3 p4 a5 p5 a0 a2 a4
  have k343 : c 38 = 1 → c 1 = 2 → c 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k80 hu a0
    let p1 := fun hu => k57 a1 hu
    let p2 := of_not_ne (fun hu => k5 hu p0 p1)
    let p3 := fun hu => k76 p2 hu
    let p4 := fun hu => k205 hu a2
    let p5 := of_not_ne (fun hu => k22 p3 hu p4)
    let p6 := fun hu => k229 hu a0
    let p7 := fun hu => k227 hu a2
    let p8 := of_not_ne (fun hu => k27 hu p6 p7)
    let p9 := fun hu => k222 p8 hu
    let p10 := fun hu => k66 a1 hu
    let p11 := of_not_ne (fun hu => k35 p9 hu p10)
    k201 p5 p11
  have k344 : c 1 = 2 → c 39 ≠ 1 → c 35 ≠ 1 → c 38 ≠ 0 → c 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k343 hu a0 a4
    let p1 := of_not_ne (fun hu => k41 a3 p0 hu)
    let p2 := fun hu => k271 p1 hu
    let p3 := of_not_ne (fun hu => k43 hu a1 p2)
    let p4 := fun hu => k113 hu p3
    let p5 := fun hu => k112 hu a4
    let p6 := of_not_ne (fun hu => k9 p4 hu p5)
    let p7 := fun hu => k68 hu p6
    let p8 := fun hu => k75 hu p1
    let p9 := of_not_ne (fun hu => k4 hu p7 p8)
    let p10 := fun hu => k266 hu p1
    let p11 := of_not_ne (fun hu => k38 hu a2 p10)
    let p12 := fun hu => k258 hu p11
    let p13 := fun hu => k66 a0 hu
    let p14 := of_not_ne (fun hu => k35 p12 hu p13)
    let p15 := fun hu => k201 hu p14
    let p16 := fun hu => k205 hu a4
    let p17 := of_not_ne (fun hu => k22 hu p15 p16)
    k70 p9 p17
  have k345 : c 33 = 2 → c 31 ≠ 1 → c 21 ≠ 1 → c 42 ≠ 0 → c 11 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k112 hu a0
    let p1 := fun hu => k136 hu a0
    let p2 := of_not_ne (fun hu => k12 a4 hu p1)
    let p3 := fun hu => k132 p2 hu
    let p4 := of_not_ne (fun hu => k325 hu p3 a2 a3 a5)
    let p5 := fun hu => k243 p4 hu
    let p6 := of_not_ne (fun hu => k34 p5 a1 hu)
    let p7 := fun hu => k233 hu p6
    let p8 := of_not_ne (fun hu => k334 hu p7 a0)
    let p9 := fun hu => k234 p8 hu
    let p10 := fun hu => k139 hu p8
    let p11 := fun hu => k227 hu a0
    let p12 := fun hu => k205 hu a0
    let p13 := of_not_ne (fun hu => k342 hu p0 p9 p10 p11 p12)
    let p14 := fun hu => k123 p13 hu
    let p15 := fun hu => k120 p13 hu
    let p16 := fun hu => k344 hu p14 p15 p9 a0
    let p17 := fun hu => k59 hu p13
    let p18 := of_not_ne (fun hu => k3 hu p17 p16)
    let p19 := fun hu => k61 p18 hu
    let p20 := fun hu => k117 p13 hu
    let p21 := of_not_ne (fun hu => k14 p10 p20 hu)
    let p22 := fun hu => k144 p21 hu
    let p23 := of_not_ne (fun hu => k33 p19 hu p22)
    let p24 := fun hu => k250 p23 hu
    let p25 := of_not_ne (fun hu => k41 p9 p24 hu)
    let p26 := fun hu => k271 p25 hu
    let p27 := fun hu => k81 hu p25
    let p28 := fun hu => k75 hu p25
    let p29 := fun hu => k328 hu p16 p26 p27 p28 p20 p12
    let p30 := of_not_ne (fun hu => k9 p29 hu p0)
    let p31 := fun hu => k68 hu p30
    let p32 := of_not_ne (fun hu => k4 hu p31 p28)
    let p33 := fun hu => k55 p18 hu
    let p34 := of_not_ne (fun hu => k5 p33 hu p27)
    let p35 := fun hu => k77 p34 hu
    let p36 := of_not_ne (fun hu => k22 hu p35 p12)
    k70 p32 p36
  have k346 : c 27 = 0 → c 7 ≠ 2 → c 19 ≠ 1 → c 16 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k101 hu a0
    let p1 := of_not_ne (fun hu => k8 p0 hu a1)
    let p2 := fun hu => k99 p1 hu
    let p3 := fun hu => k191 hu a0
    let p4 := of_not_ne (fun hu => k21 p3 a2 hu)
    let p5 := fun hu => k162 hu p4
    k18 a3 p2 p5
  have k347 : c 18 = 0 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k187 a0 hu
    let p1 := fun hu => k178 a0 hu
    let p2 := fun hu => k268 hu a1
    let p3 := of_not_ne (fun hu => k40 p1 hu p2)
    let p4 := fun hu => k208 hu p3
    let p5 := fun hu => k182 a0 hu
    let p6 := fun hu => k180 a0 hu
    let p7 := fun hu => k173 hu a1
    let p8 := fun hu => k321 hu p4 p5 p6 p7
    let p9 := fun hu => k157 hu a1
    let p10 := fun hu => k306 hu a0 p9
    let p11 := fun hu => k185 a0 hu
    let p12 := fun hu => k129 hu a0
    let p13 := fun hu => k323 hu p8 p10 p4 p11 p5 p12 p7
    let p14 := of_not_ne (fun hu => k48 p0 hu p13)
    let p15 := fun hu => k198 hu p14
    let p16 := fun hu => k324 hu a0 p9
    let p17 := fun hu => k158 hu a0
    let p18 := fun hu => k346 hu p16 p15 p17
    let p19 := of_not_ne (fun hu => k30 p18 p10 hu)
    let p20 := fun hu => k193 hu p19
    let p21 := of_not_ne (fun hu => k21 hu p15 p20)
    let p22 := fun hu => k194 p21 hu
    let p23 := fun hu => k239 p19 hu
    let p24 := of_not_ne (fun hu => k47 p11 hu p23)
    let p25 := fun hu => k262 hu p24
    let p26 := fun hu => k345 hu p8 p4 p5 p12 p7
    k36 p22 p25 p26
  have k348 : c 42 = 1 → c 29 ≠ 0 → c 31 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k247 hu a0
    let p1 := of_not_ne (fun hu => k32 a1 p0 hu)
    let p2 := fun hu => k245 p1 hu
    let p3 := of_not_ne (fun hu => k34 hu a2 p2)
    let p4 := fun hu => k173 hu a3
    let p5 := of_not_ne (fun hu => k322 a0 a1 hu p4)
    let p6 := fun hu => k210 p5 hu
    let p7 := fun hu => k347 hu a3
    let p8 := fun hu => k183 hu a0
    let p9 := of_not_ne (fun hu => k20 p7 p8 hu)
    let p10 := fun hu => k181 p9 hu
    let p11 := of_not_ne (fun hu => k44 hu p6 p10)
    k252 p3 p11
  have k349 : c 23 = 2 → c 4 ≠ 0 → c 10 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k297 hu
    let p1 := fun hu => k221 a0 hu
    let p2 := of_not_ne (fun hu => k39 hu p0 p1)
    let p3 := fun hu => k127 hu p2
    let p4 := fun hu => k90 hu a0
    let p5 := of_not_ne (fun hu => k6 a1 hu p4)
    let p6 := fun hu => k87 p5 hu
    k11 p3 p6 a2
  have k350 : c 26 ≠ 2 → c 33 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k112 hu a1
    let p1 := of_not_ne (fun hu => k334 hu a0 a1)
    let p2 := fun hu => k234 p1 hu
    let p3 := fun hu => k139 hu p1
    let p4 := fun hu => k227 hu a1
    let p5 := fun hu => k205 hu a1
    let p6 := of_not_ne (fun hu => k342 hu p0 p2 p3 p4 p5)
    let p7 := fun hu => k123 p6 hu
    let p8 := fun hu => k120 p6 hu
    let p9 := fun hu => k344 hu p7 p8 p2 a1
    let p10 := fun hu => k59 hu p6
    let p11 := of_not_ne (fun hu => k3 hu p10 p9)
    let p12 := fun hu => k61 p11 hu
    let p13 := fun hu => k117 p6 hu
    let p14 := of_not_ne (fun hu => k14 p3 p13 hu)
    let p15 := fun hu => k144 p14 hu
    let p16 := of_not_ne (fun hu => k33 p12 hu p15)
    let p17 := fun hu => k250 p16 hu
    let p18 := of_not_ne (fun hu => k41 p2 p17 hu)
    let p19 := fun hu => k271 p18 hu
    let p20 := fun hu => k81 hu p18
    let p21 := fun hu => k75 hu p18
    let p22 := fun hu => k328 hu p9 p19 p20 p21 p13 p5
    let p23 := of_not_ne (fun hu => k9 p22 hu p0)
    let p24 := fun hu => k68 hu p23
    let p25 := of_not_ne (fun hu => k4 hu p24 p21)
    let p26 := fun hu => k55 p11 hu
    let p27 := of_not_ne (fun hu => k5 p26 hu p20)
    let p28 := fun hu => k77 p27 hu
    let p29 := of_not_ne (fun hu => k22 hu p28 p5)
    k70 p25 p29
  have k351 : c 19 = 0 → c 7 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k194 a0 hu
    let p1 := fun hu => k160 hu a0
    let p2 := fun hu => k347 hu a2
    let p3 := fun hu => k296 hu
    let p4 := of_not_ne (fun hu => k20 p2 p3 hu)
    let p5 := fun hu => k159 hu p4
    let p6 := of_not_ne (fun hu => k18 p1 hu p5)
    let p7 := fun hu => k99 hu p6
    let p8 := of_not_ne (fun hu => k8 hu p7 a1)
    let p9 := fun hu => k104 p8 hu
    let p10 := fun hu => k177 p4 hu
    let p11 := of_not_ne (fun hu => k37 p9 hu p10)
    let p12 := fun hu => k218 hu p11
    let p13 := fun hu => k85 hu p8
    let p14 := fun hu => k126 hu p4
    let p15 := fun hu => k349 hu p13 p14
    let p16 := of_not_ne (fun hu => k25 hu p12 p15)
    let p17 := fun hu => k214 p16 hu
    let p18 := fun hu => k175 p4 hu
    let p19 := of_not_ne (fun hu => k28 p17 hu p18)
    let p20 := fun hu => k149 hu p19
    let p21 := fun hu => k157 hu a2
    let p22 := of_not_ne (fun hu => k17 hu p20 p21)
    let p23 := fun hu => k153 p22 hu
    let p24 := fun hu => k190 p4 hu
    let p25 := of_not_ne (fun hu => k49 p23 hu p24)
    let p26 := fun hu => k170 hu p25
    let p27 := fun hu => k173 hu a2
    let p28 := of_not_ne (fun hu => k19 hu p26 p27)
    let p29 := fun hu => k166 p28 hu
    let p30 := fun hu => k184 p4 hu
    let p31 := of_not_ne (fun hu => k46 p29 hu p30)
    let p32 := fun hu => k197 a0 hu
    let p33 := fun hu => k188 p4 hu
    let p34 := of_not_ne (fun hu => k48 p32 hu p33)
    let p35 := fun hu => k256 hu p34
    let p36 := of_not_ne (fun hu => k348 p31 hu p35 a2)
    let p37 := fun hu => k131 hu p36
    let p38 := fun hu => k130 hu p4
    let p39 := of_not_ne (fun hu => k12 p37 hu p38)
    let p40 := fun hu => k135 p39 hu
    let p41 := fun hu => k243 p36 hu
    let p42 := of_not_ne (fun hu => k34 p41 p35 hu)
    let p43 := fun hu => k233 hu p42
    let p44 := fun hu => k350 p43 hu
    k36 p0 p40 p44
  have k352 : c 17 = 1 → c 21 ≠ 0 → c 29 ≠ 1 → c 42 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k167 a0 hu
    let p1 := of_not_ne (fun hu => k46 hu p0 a3)
    let p2 := fun hu => k246 hu p1
    let p3 := fun hu => k164 a0 hu
    let p4 := of_not_ne (fun hu => k23 a1 p3 hu)
    let p5 := fun hu => k207 p4 hu
    k32 p2 a2 p5
  have k353 : c 15 = 0 → c 23 ≠ 0 → c 25 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k148 a0 hu
    let p1 := of_not_ne (fun hu => k28 p0 hu a2)
    let p2 := fun hu => k215 hu p1
    let p3 := fun hu => k151 a0 hu
    let p4 := fun hu => k297 hu
    let p5 := of_not_ne (fun hu => k39 p3 p4 hu)
    let p6 := fun hu => k221 hu p5
    k25 a1 p2 p6
  have k354 : c 31 = 1 → c 17 = 1 → c 18 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k244 hu a0
    let p1 := fun hu => k184 a2 hu
    let p2 := of_not_ne (fun hu => k352 a1 hu p0 p1)
    let p3 := fun hu => k253 a0 hu
    let p4 := fun hu => k181 a2 hu
    let p5 := of_not_ne (fun hu => k44 hu p3 p4)
    k209 p2 p5
  have k355 : c 19 = 1 → c 7 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k195 a0 hu
    let p1 := fun hu => k198 a0 hu
    let p2 := fun hu => k347 hu a2
    let p3 := fun hu => k296 hu
    let p4 := of_not_ne (fun hu => k20 p2 p3 hu)
    let p5 := fun hu => k188 p4 hu
    let p6 := of_not_ne (fun hu => k48 hu p1 p5)
    let p7 := fun hu => k255 hu p6
    let p8 := fun hu => k161 hu a0
    let p9 := fun hu => k159 hu p4
    let p10 := of_not_ne (fun hu => k18 hu p8 p9)
    let p11 := fun hu => k98 hu p10
    let p12 := of_not_ne (fun hu => k8 p11 hu a1)
    let p13 := fun hu => k105 p12 hu
    let p14 := fun hu => k177 p4 hu
    let p15 := of_not_ne (fun hu => k37 hu p13 p14)
    let p16 := fun hu => k217 hu p15
    let p17 := fun hu => k175 p4 hu
    let p18 := fun hu => k353 hu p16 p17
    let p19 := fun hu => k157 hu a2
    let p20 := of_not_ne (fun hu => k17 p18 hu p19)
    let p21 := fun hu => k154 p20 hu
    let p22 := fun hu => k190 p4 hu
    let p23 := of_not_ne (fun hu => k49 hu p21 p22)
    let p24 := fun hu => k169 hu p23
    let p25 := fun hu => k173 hu a2
    let p26 := of_not_ne (fun hu => k19 p24 hu p25)
    let p27 := fun hu => k354 hu p26 p4
    let p28 := of_not_ne (fun hu => k34 p7 p27 hu)
    let p29 := fun hu => k233 hu p28
    let p30 := fun hu => k350 p29 hu
    let p31 := of_not_ne (fun hu => k36 hu p0 p30)
    let p32 := fun hu => k134 hu p31
    let p33 := fun hu => k167 p26 hu
    let p34 := fun hu => k184 p4 hu
    let p35 := of_not_ne (fun hu => k46 hu p33 p34)
    let p36 := fun hu => k246 hu p35
    let p37 := fun hu => k245 hu p28
    let p38 := of_not_ne (fun hu => k32 p36 hu p37)
    let p39 := fun hu => k132 hu p38
    let p40 := fun hu => k130 hu p4
    k12 p32 p39 p40
  have k356 : c 27 = 0 → c 7 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k101 hu a0
    let p1 := of_not_ne (fun hu => k8 p0 hu a1)
    let p2 := fun hu => k105 p1 hu
    let p3 := fun hu => k347 hu a2
    let p4 := fun hu => k296 hu
    let p5 := of_not_ne (fun hu => k20 p3 p4 hu)
    let p6 := fun hu => k177 p5 hu
    let p7 := of_not_ne (fun hu => k37 hu p2 p6)
    let p8 := fun hu => k217 hu p7
    let p9 := fun hu => k175 p5 hu
    let p10 := fun hu => k353 hu p8 p9
    let p11 := fun hu => k157 hu a2
    let p12 := of_not_ne (fun hu => k17 p10 hu p11)
    let p13 := fun hu => k154 p12 hu
    let p14 := fun hu => k190 p5 hu
    let p15 := of_not_ne (fun hu => k49 hu p13 p14)
    let p16 := fun hu => k169 hu p15
    let p17 := fun hu => k173 hu a2
    let p18 := of_not_ne (fun hu => k19 p16 hu p17)
    let p19 := fun hu => k237 a0 hu
    let p20 := fun hu => k186 p5 hu
    let p21 := of_not_ne (fun hu => k47 p19 hu p20)
    let p22 := fun hu => k262 hu p21
    let p23 := fun hu => k191 hu a0
    let p24 := fun hu => k355 hu a1 a2
    let p25 := of_not_ne (fun hu => k21 p23 p24 hu)
    let p26 := fun hu => k196 p25 hu
    let p27 := of_not_ne (fun hu => k36 hu p22 p26)
    let p28 := fun hu => k134 hu p27
    let p29 := fun hu => k130 hu p5
    let p30 := of_not_ne (fun hu => k12 p28 hu p29)
    let p31 := fun hu => k132 p30 hu
    let p32 := fun hu => k184 p5 hu
    let p33 := of_not_ne (fun hu => k352 p18 hu p31 p32)
    let p34 := fun hu => k206 p33 hu
    let p35 := of_not_ne (fun hu => k320 hu p27 p26)
    let p36 := fun hu => k231 p35 hu
    let p37 := fun hu => k354 hu p18 p5
    let p38 := of_not_ne (fun hu => k34 p36 p37 hu)
    let p39 := fun hu => k245 hu p38
    k32 p34 p31 p39
  have k357 : c 1 = 0 → c 9 ≠ 2 → c 30 ≠ 1 → c 13 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k58 a0 hu
    let p1 := of_not_ne (fun hu => k10 p0 hu a1)
    let p2 := fun hu => k117 p1 hu
    let p3 := fun hu => k61 a0 hu
    let p4 := of_not_ne (fun hu => k33 p3 a2 hu)
    let p5 := fun hu => k144 hu p4
    k14 a3 p2 p5
  have k358 : c 38 = 1 → c 20 ≠ 2 → c 26 = 0 → c 33 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k204 hu a3
    let p1 := of_not_ne (fun hu => k22 hu p0 a1)
    let p2 := fun hu => k76 hu p1
    let p3 := fun hu => k265 hu a0
    let p4 := fun hu => k111 hu a3
    let p5 := fun hu => k70 hu p1
    let p6 := fun hu => k74 hu a0
    let p7 := of_not_ne (fun hu => k4 p5 p6 hu)
    let p8 := fun hu => k69 p7 hu
    let p9 := of_not_ne (fun hu => k9 hu p4 p8)
    let p10 := fun hu => k113 p9 hu
    let p11 := fun hu => k250 hu a0
    let p12 := fun hu => k270 a0 hu
    let p13 := of_not_ne (fun hu => k43 p10 p12 hu)
    let p14 := fun hu => k124 hu p13
    let p15 := fun hu => k139 hu a2
    let p16 := fun hu => k357 hu p14 p11 p15
    let p17 := fun hu => k80 hu a0
    let p18 := of_not_ne (fun hu => k5 p2 p17 hu)
    let p19 := fun hu => k57 hu p18
    let p20 := of_not_ne (fun hu => k3 p16 hu p19)
    let p21 := fun hu => k59 p20 hu
    let p22 := fun hu => k42 hu a0
    let p23 := of_not_ne (fun hu => k339 p2 p3 p10 p11 p21 p22 hu)
    let p24 := of_not_ne (fun hu => k303 p20 hu p0 p2)
    k224 p23 p24
  have k359 : c 9 = 1 → c 39 ≠ 2 → c 13 ≠ 0 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k123 a0 hu
    let p1 := of_not_ne (fun hu => k43 hu p0 a1)
    let p2 := fun hu => k113 hu p1
    let p3 := fun hu => k117 a0 hu
    let p4 := of_not_ne (fun hu => k14 a2 p3 hu)
    let p5 := fun hu => k109 hu p4
    k9 p2 a3 p5
  have k360 : c 20 ≠ 2 → c 26 = 0 → c 33 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k204 hu a2
    let p1 := of_not_ne (fun hu => k22 hu p0 a0)
    let p2 := fun hu => k70 hu p1
    let p3 := fun hu => k139 hu a1
    let p4 := fun hu => k234 a1 hu
    let p5 := fun hu => k358 hu a0 a1 a2
    let p6 := of_not_ne (fun hu => k41 p4 p5 hu)
    let p7 := fun hu => k271 p6 hu
    let p8 := fun hu => k111 hu a2
    let p9 := fun hu => k359 hu p7 p3 p8
    let p10 := fun hu => k230 hu p6
    let p11 := of_not_ne (fun hu => k342 p9 hu p4 p3 p10 a0)
    let p12 := fun hu => k109 p11 hu
    let p13 := of_not_ne (fun hu => k14 p3 hu p12)
    let p14 := fun hu => k143 p13 hu
    let p15 := of_not_ne (fun hu => k341 hu p2 a0 p14 p9 p4 p10)
    let p16 := fun hu => k122 hu p15
    let p17 := fun hu => k76 hu p1
    let p18 := of_not_ne (fun hu => k338 p6 hu p17 p14)
    let p19 := fun hu => k60 p18 hu
    k10 p16 p9 p19
  have k361 : c 38 = 2 → c 9 ≠ 1 → c 32 ≠ 2 → c 13 ≠ 0 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k230 hu a0
    let p1 := of_not_ne (fun hu => k27 hu a4 p0)
    let p2 := fun hu => k222 p1 hu
    let p3 := of_not_ne (fun hu => k35 p2 hu a2)
    let p4 := fun hu => k259 p3 hu
    let p5 := fun hu => k266 hu a0
    let p6 := of_not_ne (fun hu => k38 hu p4 p5)
    let p7 := fun hu => k119 hu p6
    let p8 := of_not_ne (fun hu => k10 p7 a1 hu)
    let p9 := fun hu => k60 hu p8
    let p10 := fun hu => k65 hu p3
    let p11 := of_not_ne (fun hu => k3 hu p10 p9)
    let p12 := fun hu => k55 p11 hu
    let p13 := fun hu => k118 p8 hu
    let p14 := of_not_ne (fun hu => k14 a3 hu p13)
    let p15 := fun hu => k143 p14 hu
    k338 a0 p9 p12 p15
  have k362 : c 38 ≠ 2 → c 26 = 0 → c 33 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k234 a1 hu
    let p1 := of_not_ne (fun hu => k41 p0 hu a0)
    let p2 := fun hu => k80 hu p1
    let p3 := of_not_ne (fun hu => k360 hu a1 a2)
    let p4 := fun hu => k78 hu p3
    let p5 := of_not_ne (fun hu => k5 hu p2 p4)
    let p6 := fun hu => k55 hu p5
    let p7 := fun hu => k74 hu p1
    let p8 := fun hu => k72 hu p3
    let p9 := of_not_ne (fun hu => k4 hu p7 p8)
    let p10 := fun hu => k67 p9 hu
    let p11 := fun hu => k111 hu a2
    let p12 := of_not_ne (fun hu => k9 p10 p11 hu)
    let p13 := fun hu => k109 p12 hu
    let p14 := fun hu => k204 hu a2
    let p15 := fun hu => k202 p3 hu
    let p16 := fun hu => k115 p12 hu
    let p17 := fun hu => k316 hu a0 p14 p15 p16
    k318 p6 p13 p17 a0 p15 p16
  have k363 : c 26 = 0 → c 33 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k362 hu a0 a1)
    let p1 := fun hu => k271 p0 hu
    let p2 := fun hu => k139 hu a0
    let p3 := fun hu => k111 hu a1
    let p4 := fun hu => k359 hu p1 p2 p3
    let p5 := of_not_ne (fun hu => k360 hu a0 a1)
    let p6 := fun hu => k202 p5 hu
    let p7 := fun hu => k226 hu a1
    k361 p0 p4 p6 p2 p7
  have k364 : c 9 = 1 → c 38 ≠ 2 → c 13 ≠ 2 → c 26 ≠ 0 → c 20 ≠ 1 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k123 a0 hu
    let p1 := fun hu => k117 a0 hu
    let p2 := of_not_ne (fun hu => k14 hu p1 a2)
    let p3 := fun hu => k107 hu p2
    let p4 := of_not_ne (fun hu => k9 p3 a5 hu)
    let p5 := fun hu => k115 p4 hu
    let p6 := of_not_ne (fun hu => k43 hu p0 p5)
    let p7 := fun hu => k269 hu p6
    let p8 := of_not_ne (fun hu => k41 p7 hu a1)
    let p9 := fun hu => k74 hu p8
    let p10 := fun hu => k69 hu p4
    let p11 := of_not_ne (fun hu => k4 hu p9 p10)
    let p12 := fun hu => k70 p11 hu
    let p13 := of_not_ne (fun hu => k22 p12 a4 hu)
    let p14 := fun hu => k78 hu p13
    let p15 := fun hu => k202 p13 hu
    k319 a1 p14 p15 p5 a3 p3
  have k365 : c 32 ≠ 2 → c 35 ≠ 2 → c 1 ≠ 2 → c 39 ≠ 2 → c 2 ≠ 2 → c 30 ≠ 0 → c 8 ≠ 0 → c 13 ≠ 1 → c 38 ≠ 2 → c 26 ≠ 0 → c 20 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => k319 a8 hu a0 a3 a9 a6)
    let p1 := fun hu => k78 p0 hu
    let p2 := of_not_ne (fun hu => k331 a0 a2 hu a5 a7 a9 p1)
    let p3 := fun hu => k259 p2 hu
    let p4 := of_not_ne (fun hu => k38 hu p3 a1)
    let p5 := fun hu => k264 p4 hu
    let p6 := of_not_ne (fun hu => k22 hu a10 p1)
    let p7 := fun hu => k70 hu p6
    let p8 := of_not_ne (fun hu => k4 p7 hu a4)
    let p9 := fun hu => k74 p8 hu
    k41 p5 p9 a8
  have k366 : c 13 = 0 → c 9 ≠ 1 → c 38 ≠ 2 → c 26 ≠ 0 → c 24 ≠ 1 → c 20 ≠ 1 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k116 hu a0
    let p1 := of_not_ne (fun hu => k10 p0 a1 hu)
    let p2 := fun hu => k121 p1 hu
    let p3 := fun hu => k60 hu p1
    let p4 := fun hu => k107 hu a0
    let p5 := of_not_ne (fun hu => k9 p4 a6 hu)
    let p6 := fun hu => k115 p5 hu
    let p7 := fun hu => k69 hu p5
    let p8 := fun hu => k142 a0 hu
    let p9 := fun hu => k15 a0 hu
    let p10 := of_not_ne (fun hu => k365 hu p2 p3 p6 p7 p8 p4 p9 a2 a3 a5)
    let p11 := fun hu => k202 hu p10
    let p12 := of_not_ne (fun hu => k22 hu a5 p11)
    let p13 := fun hu => k70 hu p12
    let p14 := of_not_ne (fun hu => k4 p13 hu p7)
    let p15 := fun hu => k224 hu p10
    let p16 := of_not_ne (fun hu => k27 hu a4 p15)
    let p17 := fun hu => k228 p16 hu
    let p18 := of_not_ne (fun hu => k41 p17 hu a2)
    k74 p14 p18
  have k367 : c 32 = 2 → c 13 ≠ 0 → c 9 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 1 → c 20 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k202 hu a0
    let p1 := of_not_ne (fun hu => k22 hu a5 p0)
    let p2 := fun hu => k70 hu p1
    let p3 := fun hu => k224 hu a0
    let p4 := of_not_ne (fun hu => k27 hu a4 p3)
    let p5 := fun hu => k228 p4 hu
    let p6 := of_not_ne (fun hu => k41 p5 hu a3)
    let p7 := fun hu => k74 hu p6
    let p8 := of_not_ne (fun hu => k342 a2 hu p5 a1 p3 p0)
    let p9 := fun hu => k69 hu p8
    k4 p2 p7 p9
  have k368 : c 38 = 1 → c 2 ≠ 0 → c 26 ≠ 0 → c 8 ≠ 1 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k270 a0 hu
    let p1 := fun hu => k302 a0 hu a2 a4
    let p2 := of_not_ne (fun hu => k43 hu p0 p1)
    let p3 := fun hu => k113 hu p2
    let p4 := fun hu => k74 hu a0
    let p5 := of_not_ne (fun hu => k4 a1 p4 hu)
    let p6 := fun hu => k69 p5 hu
    k9 p3 a3 p6
  have k369 : c 20 = 0 → c 32 ≠ 2 → c 30 ≠ 1 → c 13 ≠ 0 → c 38 ≠ 2 → c 26 ≠ 0 → c 20 ≠ 1 → c 8 ≠ 1 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k70 hu a0
    let p1 := fun hu => k368 hu p0 a5 a7 a8
    let p2 := of_not_ne (fun hu => k41 hu p1 a4)
    let p3 := fun hu => k264 hu p2
    let p4 := fun hu => k200 a0 hu
    let p5 := of_not_ne (fun hu => k35 p4 hu a1)
    let p6 := fun hu => k259 p5 hu
    let p7 := of_not_ne (fun hu => k38 p3 p6 hu)
    let p8 := fun hu => k121 hu p7
    let p9 := fun hu => k357 hu p8 a2 a3
    let p10 := fun hu => k76 hu a0
    let p11 := fun hu => k303 hu a1 a6 p10
    let p12 := fun hu => k249 hu p2
    let p13 := of_not_ne (fun hu => k33 p12 a2 hu)
    let p14 := fun hu => k63 hu p13
    k3 p9 p11 p14
  have k370 : c 38 = 0 → c 32 ≠ 2 → c 30 ≠ 1 → c 13 ≠ 0 → c 20 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k264 hu a0
    let p1 := fun hu => k79 hu a0
    let p2 := fun hu => k303 hu a1 a4 p1
    let p3 := fun hu => k249 hu a0
    let p4 := of_not_ne (fun hu => k33 p3 a2 hu)
    let p5 := fun hu => k63 hu p4
    let p6 := of_not_ne (fun hu => k3 hu p2 p5)
    let p7 := fun hu => k64 p6 hu
    let p8 := of_not_ne (fun hu => k35 p7 hu a1)
    let p9 := fun hu => k259 p8 hu
    let p10 := of_not_ne (fun hu => k357 p6 hu a2 a3)
    let p11 := fun hu => k121 p10 hu
    k38 p0 p9 p11
  have k371 : c 32 ≠ 2 → c 33 ≠ 2 → c 30 ≠ 1 → c 13 ≠ 0 → c 38 ≠ 2 → c 26 ≠ 0 → c 20 ≠ 1 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k370 hu a0 a2 a3 a6
    let p1 := of_not_ne (fun hu => k41 p0 hu a4)
    let p2 := of_not_ne (fun hu => k368 p1 hu a5 a7 a1)
    let p3 := fun hu => k369 hu a0 a2 a3 a4 a5 a6 a7 a1
    let p4 := of_not_ne (fun hu => k22 p3 a6 hu)
    let p5 := fun hu => k78 hu p4
    let p6 := fun hu => k302 p1 hu a5 a1
    let p7 := of_not_ne (fun hu => k319 a4 p5 a0 p6 a5 hu)
    k67 p2 p7
  have k372 : c 7 ≠ 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k356 hu a0 a1
    let p1 := fun hu => k351 hu a0 a1
    let p2 := fun hu => k355 hu a0 a1
    let p3 := of_not_ne (fun hu => k21 p1 p2 hu)
    let p4 := fun hu => k193 p3 hu
    let p5 := of_not_ne (fun hu => k30 p0 hu p4)
    let p6 := fun hu => k238 p5 hu
    let p7 := fun hu => k347 hu a1
    let p8 := fun hu => k296 hu
    let p9 := of_not_ne (fun hu => k20 p7 p8 hu)
    let p10 := fun hu => k186 p9 hu
    let p11 := of_not_ne (fun hu => k47 hu p6 p10)
    let p12 := fun hu => k261 hu p11
    let p13 := fun hu => k196 p3 hu
    let p14 := of_not_ne (fun hu => k36 p12 hu p13)
    let p15 := fun hu => k363 hu p14
    let p16 := fun hu => k102 hu p5
    let p17 := of_not_ne (fun hu => k8 hu p16 a0)
    let p18 := fun hu => k104 p17 hu
    let p19 := fun hu => k177 p9 hu
    let p20 := of_not_ne (fun hu => k37 p18 hu p19)
    let p21 := fun hu => k218 hu p20
    let p22 := fun hu => k96 hu p5
    let p23 := fun hu => k94 hu p9
    let p24 := of_not_ne (fun hu => k7 hu p22 p23)
    let p25 := fun hu => k82 hu p24
    let p26 := fun hu => k126 hu p9
    let p27 := fun hu => k349 hu p25 p26
    let p28 := of_not_ne (fun hu => k25 hu p21 p27)
    let p29 := fun hu => k214 p28 hu
    let p30 := fun hu => k175 p9 hu
    let p31 := of_not_ne (fun hu => k28 p29 hu p30)
    let p32 := fun hu => k149 hu p31
    let p33 := fun hu => k157 hu a1
    let p34 := of_not_ne (fun hu => k17 hu p32 p33)
    let p35 := fun hu => k153 p34 hu
    let p36 := fun hu => k190 p9 hu
    let p37 := of_not_ne (fun hu => k49 p35 hu p36)
    let p38 := fun hu => k170 hu p37
    let p39 := fun hu => k173 hu a1
    let p40 := of_not_ne (fun hu => k19 hu p38 p39)
    let p41 := fun hu => k166 p40 hu
    let p42 := fun hu => k184 p9 hu
    let p43 := of_not_ne (fun hu => k46 p41 hu p42)
    let p44 := fun hu => k135 hu p14
    let p45 := fun hu => k130 hu p9
    let p46 := of_not_ne (fun hu => k12 hu p44 p45)
    let p47 := fun hu => k131 p46 hu
    let p48 := of_not_ne (fun hu => k348 p43 p47 hu a1)
    let p49 := fun hu => k232 hu p48
    let p50 := of_not_ne (fun hu => k29 p15 p49 hu)
    let p51 := fun hu => k236 p50 hu
    let p52 := fun hu => k141 hu p50
    let p53 := fun hu => k204 hu p14
    let p54 := fun hu => k111 hu p14
    let p55 := fun hu => k364 hu p51 p52 p15 p53 p54
    let p56 := fun hu => k226 hu p14
    let p57 := fun hu => k366 hu p55 p51 p15 p56 p53 p54
    let p58 := of_not_ne (fun hu => k14 p57 hu p52)
    let p59 := fun hu => k367 hu p57 p55 p51 p56 p53
    let p60 := of_not_ne (fun hu => k371 p59 p13 hu p57 p51 p15 p53 p54)
    k143 p58 p60
  have k373 : c 30 ≠ 1 → c 20 ≠ 1 → c 32 ≠ 2 → c 13 ≠ 0 → c 38 ≠ 2 → c 26 ≠ 0 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k371 a2 hu a0 a3 a4 a5 a1 a6)
    let p1 := fun hu => k112 hu p0
    let p2 := fun hu => k370 hu a2 a0 a3 a1
    let p3 := fun hu => k227 hu p0
    let p4 := fun hu => k205 hu p0
    let p5 := of_not_ne (fun hu => k342 hu p1 p2 a3 p3 p4)
    let p6 := of_not_ne (fun hu => k364 p5 a4 hu a5 a1 a6)
    let p7 := of_not_ne (fun hu => k350 hu p0)
    k141 p6 p7
  have k374 : c 13 = 2 → c 8 ≠ 1 → c 26 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k109 hu a0
    let p1 := of_not_ne (fun hu => k9 hu a1 p0)
    let p2 := fun hu => k110 p1 hu
    let p3 := fun hu => k141 a0 hu
    let p4 := fun hu => k350 p3 hu
    let p5 := of_not_ne (fun hu => k36 p2 hu p4)
    let p6 := fun hu => k262 p5 hu
    let p7 := fun hu => k347 hu a3
    let p8 := fun hu => k296 hu
    let p9 := of_not_ne (fun hu => k20 p7 p8 hu)
    let p10 := fun hu => k186 p9 hu
    let p11 := of_not_ne (fun hu => k47 hu p6 p10)
    let p12 := fun hu => k237 hu p11
    let p13 := of_not_ne (fun hu => k372 hu a3)
    let p14 := fun hu => k103 p13 hu
    let p15 := of_not_ne (fun hu => k30 p12 hu p14)
    let p16 := fun hu => k96 hu p15
    let p17 := fun hu => k94 hu p9
    let p18 := of_not_ne (fun hu => k7 hu p16 p17)
    let p19 := fun hu => k82 hu p18
    let p20 := fun hu => k86 hu p13
    let p21 := of_not_ne (fun hu => k6 p19 hu p20)
    let p22 := fun hu => k89 p21 hu
    let p23 := fun hu => k126 hu p9
    let p24 := fun hu => k349 hu p19 p23
    let p25 := of_not_ne (fun hu => k25 hu p22 p24)
    let p26 := fun hu => k214 p25 hu
    let p27 := fun hu => k135 hu p5
    let p28 := fun hu => k130 hu p9
    let p29 := of_not_ne (fun hu => k12 hu p27 p28)
    let p30 := fun hu => k131 p29 hu
    let p31 := of_not_ne (fun hu => k29 a2 hu p3)
    let p32 := fun hu => k232 p31 hu
    let p33 := fun hu => k348 hu p30 p32 a3
    let p34 := fun hu => k184 p9 hu
    let p35 := of_not_ne (fun hu => k46 hu p33 p34)
    let p36 := fun hu => k166 hu p35
    let p37 := fun hu => k173 hu a3
    let p38 := of_not_ne (fun hu => k19 p36 hu p37)
    let p39 := fun hu => k170 p38 hu
    let p40 := fun hu => k190 p9 hu
    let p41 := of_not_ne (fun hu => k49 hu p39 p40)
    let p42 := fun hu => k153 hu p41
    let p43 := fun hu => k157 hu a3
    let p44 := of_not_ne (fun hu => k17 p42 hu p43)
    let p45 := fun hu => k149 p44 hu
    let p46 := fun hu => k175 p9 hu
    k28 p26 p45 p46
  have k375 : c 33 = 1 → c 30 ≠ 1 → c 9 ≠ 1 → c 13 ≠ 0 → c 8 ≠ 1 → c 38 ≠ 2 → c 26 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k204 hu a0
    let p1 := fun hu => k226 hu a0
    let p2 := fun hu => k367 hu a3 a2 a5 p1 p0
    k373 a1 p0 p2 a3 a5 a6 a4
  have k376 : c 33 ≠ 2 → c 33 ≠ 1 → c 26 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k36 hu a1 a0)
    k320 a2 p0 a0
  have k377 : c 31 ≠ 1 → c 19 ≠ 2 → c 31 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k34 hu a0 a2)
    let p1 := fun hu => k243 hu p0
    let p2 := fun hu => k348 hu p1 a0 a3
    let p3 := fun hu => k347 hu a3
    let p4 := fun hu => k296 hu
    let p5 := of_not_ne (fun hu => k20 p3 p4 hu)
    let p6 := fun hu => k184 p5 hu
    let p7 := of_not_ne (fun hu => k46 hu p2 p6)
    let p8 := fun hu => k166 hu p7
    let p9 := fun hu => k173 hu a3
    let p10 := of_not_ne (fun hu => k19 p8 hu p9)
    let p11 := fun hu => k170 p10 hu
    let p12 := fun hu => k190 p5 hu
    let p13 := of_not_ne (fun hu => k49 hu p11 p12)
    let p14 := fun hu => k153 hu p13
    let p15 := fun hu => k157 hu a3
    let p16 := of_not_ne (fun hu => k17 p14 hu p15)
    let p17 := fun hu => k149 p16 hu
    let p18 := fun hu => k175 p5 hu
    let p19 := of_not_ne (fun hu => k28 hu p17 p18)
    let p20 := fun hu => k214 hu p19
    let p21 := fun hu => k255 p0 hu
    let p22 := fun hu => k188 p5 hu
    let p23 := of_not_ne (fun hu => k48 p21 hu p22)
    let p24 := fun hu => k198 hu p23
    let p25 := of_not_ne (fun hu => k21 hu p24 a1)
    let p26 := fun hu => k191 p25 hu
    let p27 := of_not_ne (fun hu => k372 hu a3)
    let p28 := fun hu => k103 p27 hu
    let p29 := of_not_ne (fun hu => k30 p26 hu p28)
    let p30 := fun hu => k96 hu p29
    let p31 := fun hu => k94 hu p5
    let p32 := of_not_ne (fun hu => k7 hu p30 p31)
    let p33 := fun hu => k82 hu p32
    let p34 := fun hu => k86 hu p27
    let p35 := of_not_ne (fun hu => k6 p33 hu p34)
    let p36 := fun hu => k89 p35 hu
    let p37 := fun hu => k126 hu p5
    let p38 := fun hu => k349 hu p33 p37
    k25 p20 p36 p38
  have k378 : c 13 ≠ 0 → c 8 ≠ 1 → c 38 ≠ 2 → c 26 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k372 hu a4)
    let p1 := fun hu => k374 hu a1 a3 a4
    let p2 := of_not_ne (fun hu => k14 a0 hu p1)
    let p3 := fun hu => k143 p2 hu
    let p4 := fun hu => k117 hu p2
    let p5 := fun hu => k375 hu p3 p4 a0 a1 a2 a3
    let p6 := of_not_ne (fun hu => k376 hu p5 a3)
    let p7 := fun hu => k196 hu p6
    let p8 := fun hu => k140 p2 hu
    let p9 := of_not_ne (fun hu => k29 a3 p8 hu)
    let p10 := fun hu => k233 p9 hu
    let p11 := of_not_ne (fun hu => k377 hu p7 p10 a4)
    let p12 := fun hu => k256 p11 hu
    let p13 := fun hu => k347 hu a4
    let p14 := fun hu => k296 hu
    let p15 := of_not_ne (fun hu => k20 p13 p14 hu)
    let p16 := fun hu => k188 p15 hu
    let p17 := of_not_ne (fun hu => k48 hu p12 p16)
    let p18 := fun hu => k197 hu p17
    let p19 := of_not_ne (fun hu => k21 p18 hu p7)
    let p20 := fun hu => k192 p19 hu
    let p21 := fun hu => k103 p0 hu
    let p22 := of_not_ne (fun hu => k30 hu p20 p21)
    let p23 := fun hu => k95 hu p22
    let p24 := fun hu => k94 hu p15
    let p25 := of_not_ne (fun hu => k7 p23 hu p24)
    let p26 := fun hu => k83 hu p25
    let p27 := fun hu => k354 p11 hu p15
    let p28 := fun hu => k173 hu a4
    let p29 := of_not_ne (fun hu => k19 hu p27 p28)
    let p30 := fun hu => k169 p29 hu
    let p31 := fun hu => k190 p15 hu
    let p32 := of_not_ne (fun hu => k49 p30 hu p31)
    let p33 := fun hu => k154 hu p32
    let p34 := fun hu => k157 hu a4
    let p35 := of_not_ne (fun hu => k17 hu p33 p34)
    let p36 := fun hu => k175 p15 hu
    let p37 := of_not_ne (fun hu => k353 p35 hu p36)
    let p38 := fun hu => k26 p37 hu
    let p39 := fun hu => k217 p37 hu
    k300 p0 p26 p38 p39
  have k379 : c 8 ≠ 1 → c 38 ≠ 2 → c 26 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k378 hu a0 a1 a2 a3)
    let p1 := fun hu => k374 hu a0 a2 a3
    let p2 := fun hu => k107 hu p0
    let p3 := of_not_ne (fun hu => k9 p2 a0 hu)
    let p4 := fun hu => k112 p3 hu
    let p5 := of_not_ne (fun hu => k376 p4 hu a2)
    let p6 := fun hu => k204 hu p5
    let p7 := fun hu => k364 hu a1 p1 a2 p6 a0
    let p8 := fun hu => k226 hu p5
    k366 p0 p7 a1 a2 p8 p6 a0
  have k380 : c 33 = 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k372 hu a1)
    let p1 := fun hu => k196 hu a0
    let p2 := of_not_ne (fun hu => k350 hu a0)
    let p3 := fun hu => k233 p2 hu
    let p4 := of_not_ne (fun hu => k377 hu p1 p3 a1)
    let p5 := fun hu => k256 p4 hu
    let p6 := fun hu => k347 hu a1
    let p7 := fun hu => k296 hu
    let p8 := of_not_ne (fun hu => k20 p6 p7 hu)
    let p9 := fun hu => k188 p8 hu
    let p10 := of_not_ne (fun hu => k48 hu p5 p9)
    let p11 := fun hu => k197 hu p10
    let p12 := of_not_ne (fun hu => k21 p11 hu p1)
    let p13 := fun hu => k192 p12 hu
    let p14 := fun hu => k103 p0 hu
    let p15 := of_not_ne (fun hu => k30 hu p13 p14)
    let p16 := fun hu => k95 hu p15
    let p17 := fun hu => k94 hu p8
    let p18 := of_not_ne (fun hu => k7 p16 hu p17)
    let p19 := fun hu => k83 hu p18
    let p20 := fun hu => k354 p4 hu p8
    let p21 := fun hu => k173 hu a1
    let p22 := of_not_ne (fun hu => k19 hu p20 p21)
    let p23 := fun hu => k169 p22 hu
    let p24 := fun hu => k190 p8 hu
    let p25 := of_not_ne (fun hu => k49 p23 hu p24)
    let p26 := fun hu => k154 hu p25
    let p27 := fun hu => k157 hu a1
    let p28 := of_not_ne (fun hu => k17 hu p26 p27)
    let p29 := fun hu => k175 p8 hu
    let p30 := of_not_ne (fun hu => k353 p28 hu p29)
    let p31 := fun hu => k26 p30 hu
    let p32 := fun hu => k217 p30 hu
    k300 p0 p19 p31 p32
  have k381 : c 26 ≠ 0 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k380 hu a1
    let p1 := of_not_ne (fun hu => k376 p0 hu a0)
    let p2 := fun hu => k135 hu p1
    let p3 := fun hu => k347 hu a1
    let p4 := fun hu => k296 hu
    let p5 := of_not_ne (fun hu => k20 p3 p4 hu)
    let p6 := fun hu => k130 hu p5
    let p7 := of_not_ne (fun hu => k12 hu p2 p6)
    let p8 := fun hu => k131 p7 hu
    let p9 := fun hu => k111 hu p1
    let p10 := of_not_ne (fun hu => k379 p9 hu a0 a1)
    let p11 := fun hu => k236 hu p10
    let p12 := of_not_ne (fun hu => k29 a0 hu p11)
    let p13 := fun hu => k232 p12 hu
    let p14 := fun hu => k348 hu p8 p13 a1
    let p15 := fun hu => k184 p5 hu
    let p16 := of_not_ne (fun hu => k46 hu p14 p15)
    let p17 := fun hu => k166 hu p16
    let p18 := fun hu => k173 hu a1
    let p19 := of_not_ne (fun hu => k19 p17 hu p18)
    let p20 := fun hu => k170 p19 hu
    let p21 := fun hu => k190 p5 hu
    let p22 := of_not_ne (fun hu => k49 hu p20 p21)
    let p23 := fun hu => k153 hu p22
    let p24 := fun hu => k157 hu a1
    let p25 := of_not_ne (fun hu => k17 p23 hu p24)
    let p26 := fun hu => k262 p1 hu
    let p27 := fun hu => k186 p5 hu
    let p28 := of_not_ne (fun hu => k47 hu p26 p27)
    let p29 := fun hu => k237 hu p28
    let p30 := of_not_ne (fun hu => k372 hu a1)
    let p31 := fun hu => k103 p30 hu
    let p32 := of_not_ne (fun hu => k30 p29 hu p31)
    let p33 := fun hu => k96 hu p32
    let p34 := fun hu => k94 hu p5
    let p35 := of_not_ne (fun hu => k7 hu p33 p34)
    let p36 := fun hu => k82 hu p35
    let p37 := fun hu => k86 hu p30
    let p38 := of_not_ne (fun hu => k6 p36 hu p37)
    let p39 := fun hu => k89 p38 hu
    let p40 := fun hu => k126 hu p5
    let p41 := fun hu => k349 hu p36 p40
    let p42 := of_not_ne (fun hu => k25 hu p39 p41)
    let p43 := fun hu => k214 p42 hu
    let p44 := fun hu => k175 p5 hu
    let p45 := of_not_ne (fun hu => k28 p43 hu p44)
    k149 p25 p45
  have k382 : c 48 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k381 hu a0)
    let p1 := fun hu => k363 p0 hu
    let p2 := fun hu => k380 hu a0
    let p3 := of_not_ne (fun hu => k36 hu p1 p2)
    let p4 := fun hu => k261 p3 hu
    let p5 := fun hu => k347 hu a0
    let p6 := fun hu => k296 hu
    let p7 := of_not_ne (fun hu => k20 p5 p6 hu)
    let p8 := fun hu => k186 p7 hu
    let p9 := of_not_ne (fun hu => k47 p4 hu p8)
    let p10 := fun hu => k238 hu p9
    let p11 := of_not_ne (fun hu => k372 hu a0)
    let p12 := fun hu => k103 p11 hu
    let p13 := of_not_ne (fun hu => k30 hu p10 p12)
    let p14 := fun hu => k95 hu p13
    let p15 := fun hu => k94 hu p7
    let p16 := of_not_ne (fun hu => k7 p14 hu p15)
    let p17 := fun hu => k83 hu p16
    let p18 := fun hu => k86 hu p11
    let p19 := of_not_ne (fun hu => k6 hu p17 p18)
    let p20 := fun hu => k88 p19 hu
    let p21 := fun hu => k175 p7 hu
    let p22 := fun hu => k353 hu p20 p21
    let p23 := fun hu => k157 hu a0
    let p24 := of_not_ne (fun hu => k17 p22 hu p23)
    let p25 := fun hu => k154 p24 hu
    let p26 := fun hu => k190 p7 hu
    let p27 := of_not_ne (fun hu => k49 hu p25 p26)
    let p28 := fun hu => k169 hu p27
    let p29 := fun hu => k173 hu a0
    let p30 := of_not_ne (fun hu => k19 p28 hu p29)
    let p31 := fun hu => k134 hu p3
    let p32 := fun hu => k130 hu p7
    let p33 := of_not_ne (fun hu => k12 p31 hu p32)
    let p34 := fun hu => k132 p33 hu
    let p35 := fun hu => k184 p7 hu
    let p36 := of_not_ne (fun hu => k352 p30 hu p34 p35)
    let p37 := fun hu => k206 p36 hu
    let p38 := fun hu => k231 p0 hu
    let p39 := fun hu => k354 hu p30 p7
    let p40 := of_not_ne (fun hu => k34 p38 p39 hu)
    let p41 := fun hu => k245 hu p40
    k32 p37 p34 p41
  have k383 : c 48 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k290 hu
    let p1 := fun hu => k382 hu
    k51 a0 p0 p1
  have k384 : c 15 = 0 → False := fun a0 =>
    let p0 := fun hu => k156 a0 hu
    k383 p0
  have k385 : c 17 = 0 → False := fun a0 =>
    let p0 := fun hu => k172 a0 hu
    k383 p0
  have k386 : c 37 = 0 → False := fun a0 =>
    let p0 := fun hu => k267 a0 hu
    k383 p0
  have k387 : c 18 = 2 → c 29 ≠ 2 → c 42 ≠ 1 → c 11 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k184 a0 hu
    let p1 := of_not_ne (fun hu => k46 hu a2 p0)
    let p2 := fun hu => k246 hu p1
    let p3 := fun hu => k130 hu a0
    let p4 := of_not_ne (fun hu => k12 a3 hu p3)
    let p5 := fun hu => k132 p4 hu
    k32 p2 p5 a1
  have k388 : c 15 ≠ 2 → c 27 ≠ 2 → c 19 ≠ 1 → c 18 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k324 hu a3 a0
    let p1 := fun hu => k158 hu a3
    let p2 := fun hu => k346 hu p0 a2 p1
    let p3 := fun hu => k306 hu a3 a0
    k30 p2 p3 a1
  have k389 : c 31 = 2 → c 17 = 1 → c 33 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k194 hu a2
    let p1 := fun hu => k296 hu
    let p2 := fun hu => k245 hu a0
    let p3 := fun hu => k167 a1 hu
    let p4 := fun hu => k134 hu a2
    let p5 := fun hu => k387 hu p2 p3 p4
    let p6 := of_not_ne (fun hu => k20 hu p1 p5)
    let p7 := fun hu => k187 p6 hu
    let p8 := fun hu => k257 a0 hu
    let p9 := of_not_ne (fun hu => k48 p7 hu p8)
    let p10 := fun hu => k198 hu p9
    let p11 := of_not_ne (fun hu => k21 p0 p10 hu)
    let p12 := fun hu => k189 p6 hu
    let p13 := fun hu => k170 a1 hu
    let p14 := of_not_ne (fun hu => k49 p12 p13 hu)
    let p15 := fun hu => k155 hu p14
    let p16 := of_not_ne (fun hu => k388 p15 hu p10 p6)
    k193 p11 p16
  have k390 : c 17 ≠ 2 → c 33 = 0 → c 31 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k385 hu
    let p1 := of_not_ne (fun hu => k19 p0 hu a0)
    let p2 := fun hu => k389 hu p1 a1
    let p3 := of_not_ne (fun hu => k34 a2 hu p2)
    let p4 := fun hu => k164 p1 hu
    let p5 := fun hu => k296 hu
    let p6 := fun hu => k354 p3 p1 hu
    let p7 := of_not_ne (fun hu => k20 hu p5 p6)
    let p8 := fun hu => k182 p7 hu
    let p9 := fun hu => k180 p7 hu
    k321 p3 p4 p8 p9 a0
  have k391 : c 19 = 1 → c 7 ≠ 1 → c 4 ≠ 2 → c 16 ≠ 0 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k161 hu a0
    let p1 := of_not_ne (fun hu => k18 a3 p0 hu)
    let p2 := fun hu => k100 hu p1
    let p3 := of_not_ne (fun hu => k8 hu a1 p2)
    let p4 := fun hu => k85 hu p3
    let p5 := of_not_ne (fun hu => k6 p4 hu a2)
    let p6 := fun hu => k83 p5 hu
    let p7 := fun hu => k101 p3 hu
    let p8 := fun hu => k192 a0 hu
    let p9 := of_not_ne (fun hu => k30 p7 p8 hu)
    let p10 := fun hu => k97 hu p9
    k7 a4 p6 p10
  have k392 : c 18 = 0 → c 45 ≠ 2 → c 42 ≠ 2 → c 21 ≠ 2 → c 19 ≠ 0 → c 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k182 a0 hu
    let p1 := of_not_ne (fun hu => k46 p0 hu a2)
    let p2 := fun hu => k247 hu p1
    let p3 := fun hu => k187 a0 hu
    let p4 := fun hu => k176 a0 hu
    let p5 := fun hu => k297 hu
    let p6 := fun hu => k384 hu
    let p7 := fun hu => k189 a0 hu
    let p8 := of_not_ne (fun hu => k49 p7 hu a1)
    let p9 := fun hu => k154 hu p8
    let p10 := of_not_ne (fun hu => k17 p6 p9 hu)
    let p11 := fun hu => k152 p10 hu
    let p12 := of_not_ne (fun hu => k39 hu p5 p11)
    let p13 := fun hu => k220 hu p12
    let p14 := fun hu => k174 a0 hu
    let p15 := fun hu => k150 p10 hu
    let p16 := of_not_ne (fun hu => k28 p14 hu p15)
    let p17 := fun hu => k215 hu p16
    let p18 := of_not_ne (fun hu => k25 p13 p17 hu)
    let p19 := fun hu => k219 p18 hu
    let p20 := of_not_ne (fun hu => k37 p4 hu p19)
    let p21 := fun hu => k105 hu p20
    let p22 := fun hu => k90 hu p18
    let p23 := fun hu => k158 hu a0
    let p24 := fun hu => k93 hu a0
    let p25 := fun hu => k391 hu p21 p22 p23 p24
    let p26 := of_not_ne (fun hu => k21 a4 p25 hu)
    let p27 := fun hu => k199 p26 hu
    let p28 := of_not_ne (fun hu => k48 p3 hu p27)
    let p29 := fun hu => k256 hu p28
    let p30 := of_not_ne (fun hu => k34 a5 p29 hu)
    let p31 := fun hu => k245 hu p30
    let p32 := of_not_ne (fun hu => k32 hu p2 p31)
    let p33 := fun hu => k206 hu p32
    let p34 := fun hu => k180 a0 hu
    let p35 := fun hu => k254 p30 hu
    let p36 := of_not_ne (fun hu => k44 p34 hu p35)
    let p37 := fun hu => k210 hu p36
    k23 p33 p37 a3
  have k393 : c 26 = 0 → c 33 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k231 a0 hu
    let p1 := fun hu => k386 hu
    let p2 := fun hu => k363 a0 hu
    let p3 := of_not_ne (fun hu => k36 hu p2 a1)
    let p4 := of_not_ne (fun hu => k390 hu p3 p0)
    let p5 := fun hu => k171 p4 hu
    let p6 := fun hu => k168 p4 hu
    let p7 := fun hu => k165 p4 hu
    let p8 := fun hu => k194 hu p3
    let p9 := fun hu => k392 hu p5 p6 p7 p8 p0
    let p10 := fun hu => k296 hu
    let p11 := of_not_ne (fun hu => k20 p9 p10 hu)
    let p12 := fun hu => k179 p11 hu
    let p13 := of_not_ne (fun hu => k40 p1 hu p12)
    let p14 := fun hu => k208 hu p13
    let p15 := of_not_ne (fun hu => k23 hu p14 p7)
    let p16 := fun hu => k209 p15 hu
    let p17 := fun hu => k181 p11 hu
    let p18 := of_not_ne (fun hu => k44 p16 hu p17)
    let p19 := fun hu => k253 hu p18
    let p20 := fun hu => k206 p15 hu
    let p21 := fun hu => k134 hu p3
    let p22 := fun hu => k130 hu p11
    let p23 := of_not_ne (fun hu => k12 p21 hu p22)
    let p24 := fun hu => k132 p23 hu
    let p25 := of_not_ne (fun hu => k32 p20 p24 hu)
    let p26 := fun hu => k245 p25 hu
    k34 p0 p19 p26
  have k394 : c 4 = 1 → c 23 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k384 hu
    let p1 := fun hu => k89 a0 hu
    let p2 := of_not_ne (fun hu => k25 hu p1 a1)
    let p3 := fun hu => k214 p2 hu
    let p4 := fun hu => k175 a2 hu
    let p5 := of_not_ne (fun hu => k28 p3 hu p4)
    let p6 := fun hu => k149 hu p5
    let p7 := fun hu => k87 a0 hu
    let p8 := fun hu => k126 hu a2
    let p9 := of_not_ne (fun hu => k11 hu p7 p8)
    let p10 := fun hu => k127 p9 hu
    let p11 := fun hu => k297 hu
    let p12 := of_not_ne (fun hu => k39 p10 p11 hu)
    let p13 := fun hu => k152 hu p12
    k17 p0 p6 p13
  have k395 : c 23 = 0 → c 25 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k384 hu
    let p1 := fun hu => k214 a0 hu
    let p2 := of_not_ne (fun hu => k28 p1 hu a1)
    let p3 := fun hu => k149 hu p2
    let p4 := fun hu => k220 a0 hu
    let p5 := fun hu => k297 hu
    let p6 := of_not_ne (fun hu => k39 p4 p5 hu)
    let p7 := fun hu => k152 hu p6
    k17 p0 p3 p7
  have k396 : c 7 = 1 → c 27 ≠ 0 → c 16 ≠ 2 → c 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k99 a0 hu
    let p1 := of_not_ne (fun hu => k18 hu p0 a2)
    let p2 := fun hu => k160 p1 hu
    let p3 := fun hu => k102 a0 hu
    let p4 := of_not_ne (fun hu => k30 a1 p3 hu)
    let p5 := fun hu => k193 hu p4
    k21 p2 a3 p5
  have k397 : c 23 ≠ 2 → c 7 ≠ 1 → c 27 ≠ 0 → c 18 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k394 hu a0 a3
    let p1 := fun hu => k175 a3 hu
    let p2 := fun hu => k395 hu p1
    let p3 := of_not_ne (fun hu => k25 p2 hu a0)
    let p4 := fun hu => k218 p3 hu
    let p5 := fun hu => k177 a3 hu
    let p6 := of_not_ne (fun hu => k37 hu p4 p5)
    let p7 := fun hu => k104 hu p6
    let p8 := of_not_ne (fun hu => k8 p7 a1 hu)
    let p9 := fun hu => k86 hu p8
    let p10 := of_not_ne (fun hu => k6 hu p0 p9)
    let p11 := fun hu => k82 p10 hu
    let p12 := fun hu => k103 p8 hu
    let p13 := of_not_ne (fun hu => k30 a2 hu p12)
    let p14 := fun hu => k96 hu p13
    let p15 := fun hu => k94 hu a3
    k7 p11 p14 p15
  have k398 : c 18 = 2 → c 33 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k262 a1 hu
    let p1 := fun hu => k186 a0 hu
    let p2 := of_not_ne (fun hu => k47 hu p0 p1)
    let p3 := fun hu => k237 hu p2
    let p4 := fun hu => k159 hu a0
    let p5 := fun hu => k195 hu a1
    let p6 := fun hu => k396 hu p3 p4 p5
    let p7 := of_not_ne (fun hu => k397 hu p6 p3 a0)
    let p8 := fun hu => k126 hu a0
    let p9 := of_not_ne (fun hu => k349 p7 hu p8)
    let p10 := fun hu => k82 p9 hu
    let p11 := fun hu => k94 hu a0
    let p12 := of_not_ne (fun hu => k7 p10 hu p11)
    let p13 := fun hu => k96 p12 hu
    let p14 := fun hu => k85 p9 hu
    let p15 := of_not_ne (fun hu => k8 p14 p6 hu)
    let p16 := fun hu => k103 p15 hu
    k30 p3 p13 p16
  have k399 : c 26 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k296 hu
    let p1 := of_not_ne (fun hu => k376 a1 hu a0)
    let p2 := fun hu => k398 hu p1
    let p3 := of_not_ne (fun hu => k20 hu p0 p2)
    let p4 := fun hu => k182 p3 hu
    let p5 := fun hu => k385 hu
    let p6 := fun hu => k189 p3 hu
    let p7 := fun hu => k185 p3 hu
    let p8 := fun hu => k262 p1 hu
    let p9 := of_not_ne (fun hu => k47 p7 p8 hu)
    let p10 := fun hu => k239 hu p9
    let p11 := fun hu => k195 hu p1
    let p12 := of_not_ne (fun hu => k388 hu p10 p11 p3)
    let p13 := fun hu => k155 p12 hu
    let p14 := of_not_ne (fun hu => k49 p6 hu p13)
    let p15 := fun hu => k170 hu p14
    let p16 := of_not_ne (fun hu => k19 p5 p15 hu)
    let p17 := fun hu => k168 p16 hu
    let p18 := of_not_ne (fun hu => k46 p4 hu p17)
    let p19 := fun hu => k247 hu p18
    let p20 := fun hu => k129 hu p3
    let p21 := fun hu => k135 hu p1
    let p22 := of_not_ne (fun hu => k12 p20 p21 hu)
    let p23 := fun hu => k133 p22 hu
    let p24 := of_not_ne (fun hu => k32 hu p19 p23)
    let p25 := fun hu => k243 p24 hu
    let p26 := fun hu => k180 p3 hu
    let p27 := fun hu => k206 hu p24
    let p28 := fun hu => k165 p16 hu
    let p29 := of_not_ne (fun hu => k23 p27 hu p28)
    let p30 := fun hu => k210 p29 hu
    let p31 := of_not_ne (fun hu => k44 p26 p30 hu)
    let p32 := fun hu => k254 hu p31
    let p33 := of_not_ne (fun hu => k34 p25 hu p32)
    let p34 := fun hu => k232 hu p33
    let p35 := of_not_ne (fun hu => k29 a0 p34 hu)
    let p36 := fun hu => k236 p35 hu
    let p37 := fun hu => k141 hu p35
    let p38 := fun hu => k204 hu p1
    let p39 := fun hu => k111 hu p1
    let p40 := fun hu => k364 hu p36 p37 a0 p38 p39
    let p41 := fun hu => k226 hu p1
    let p42 := fun hu => k366 hu p40 p36 a0 p41 p38 p39
    let p43 := of_not_ne (fun hu => k14 p42 hu p37)
    let p44 := fun hu => k367 hu p42 p40 p36 p41 p38
    let p45 := of_not_ne (fun hu => k373 hu p38 p44 p42 p36 a0 p39)
    k143 p43 p45
  have k400 : c 33 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k393 hu a0
    k399 p0 a0
  have k401 : c 19 = 2 → False := fun a0 =>
    let p0 := fun hu => k196 a0 hu
    let p1 := fun hu => k393 hu p0
    k399 p1 p0
  have k402 : c 43 = 2 → False := fun a0 =>
    let p0 := fun hu => k263 hu a0
    let p1 := fun hu => k393 hu p0
    k399 p1 p0
  have k403 : c 31 = 2 → False := fun a0 =>
    let p0 := fun hu => k233 hu a0
    let p1 := fun hu => k350 p0 hu
    let p2 := fun hu => k393 hu p1
    k399 p2 p1
  have k404 : c 23 = 2 → c 4 ≠ 1 → c 7 ≠ 2 → c 34 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k90 hu a0
    let p1 := of_not_ne (fun hu => k6 hu a1 p0)
    let p2 := fun hu => k85 p1 hu
    let p3 := fun hu => k219 a0 hu
    let p4 := of_not_ne (fun hu => k37 a3 hu p3)
    let p5 := fun hu => k105 hu p4
    k8 p2 p5 a2
  have k405 : c 17 ≠ 2 → c 18 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k400 hu)
    let p1 := fun hu => k385 hu
    let p2 := of_not_ne (fun hu => k19 p1 hu a0)
    let p3 := fun hu => k164 p2 hu
    let p4 := fun hu => k182 a1 hu
    let p5 := fun hu => k180 a1 hu
    let p6 := fun hu => k321 hu p3 p4 p5 a0
    let p7 := fun hu => k129 hu a1
    k345 p0 p6 p3 p4 p7 a0
  have k406 : c 18 = 0 → False := fun a0 =>
    let p0 := fun hu => k384 hu
    let p1 := fun hu => k189 a0 hu
    let p2 := of_not_ne (fun hu => k405 hu a0)
    let p3 := fun hu => k171 p2 hu
    let p4 := of_not_ne (fun hu => k49 p1 hu p3)
    let p5 := fun hu => k154 hu p4
    let p6 := of_not_ne (fun hu => k17 p0 p5 hu)
    let p7 := fun hu => k150 p6 hu
    let p8 := fun hu => k395 hu p7
    let p9 := fun hu => k174 a0 hu
    let p10 := of_not_ne (fun hu => k28 p9 hu p7)
    let p11 := fun hu => k215 hu p10
    let p12 := of_not_ne (fun hu => k25 p8 p11 hu)
    let p13 := fun hu => k176 a0 hu
    let p14 := fun hu => k219 p12 hu
    let p15 := of_not_ne (fun hu => k37 p13 hu p14)
    let p16 := fun hu => k105 hu p15
    let p17 := fun hu => k90 hu p12
    let p18 := fun hu => k158 hu a0
    let p19 := fun hu => k93 hu a0
    let p20 := fun hu => k391 hu p16 p17 p18 p19
    let p21 := fun hu => k401 hu
    let p22 := of_not_ne (fun hu => k21 hu p20 p21)
    let p23 := fun hu => k191 p22 hu
    let p24 := fun hu => k185 a0 hu
    let p25 := fun hu => k402 hu
    let p26 := of_not_ne (fun hu => k47 p24 hu p25)
    let p27 := fun hu => k238 hu p26
    let p28 := of_not_ne (fun hu => k30 p23 p27 hu)
    let p29 := fun hu => k103 hu p28
    let p30 := of_not_ne (fun hu => k404 p12 hu p29 p13)
    let p31 := fun hu => k97 hu p28
    let p32 := of_not_ne (fun hu => k7 p19 hu p31)
    k83 p30 p32
  have k407 : c 18 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k406 hu
    let p1 := fun hu => k296 hu
    k20 p0 p1 a0
  have k408 : c 6 = 2 → False := fun a0 =>
    let p0 := fun hu => k94 a0 hu
    k407 p0
  have k409 : c 10 = 2 → False := fun a0 =>
    let p0 := fun hu => k126 a0 hu
    k407 p0
  have k410 : c 16 = 2 → False := fun a0 =>
    let p0 := fun hu => k159 a0 hu
    k407 p0
  have k411 : c 37 = 2 → False := fun a0 =>
    let p0 := fun hu => k179 hu a0
    k407 p0
  have k412 : c 40 = 2 → False := fun a0 =>
    let p0 := fun hu => k181 hu a0
    k407 p0
  have k413 : c 42 = 2 → False := fun a0 =>
    let p0 := fun hu => k184 hu a0
    k407 p0
  have k414 : c 44 = 2 → False := fun a0 =>
    let p0 := fun hu => k188 hu a0
    k407 p0
  have k415 : c 37 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k386 hu
    let p1 := fun hu => k411 hu
    k40 p0 a0 p1
  have k416 : c 21 = 1 → False := fun a0 =>
    let p0 := fun hu => k208 a0 hu
    k415 p0
  have k417 : c 7 ≠ 1 → c 27 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k407 hu)
    let p1 := of_not_ne (fun hu => k397 hu a0 a1 p0)
    let p2 := fun hu => k409 hu
    let p3 := of_not_ne (fun hu => k349 p1 hu p2)
    let p4 := fun hu => k82 p3 hu
    let p5 := fun hu => k408 hu
    let p6 := of_not_ne (fun hu => k7 p4 hu p5)
    let p7 := fun hu => k96 p6 hu
    let p8 := fun hu => k85 p3 hu
    let p9 := of_not_ne (fun hu => k8 p8 a0 hu)
    let p10 := fun hu => k103 p9 hu
    k30 a1 p7 p10
  have k418 : c 27 ≠ 0 → c 19 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k417 hu a0)
    let p1 := fun hu => k410 hu
    k396 p0 a0 p1 a1
  have k419 : c 19 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k401 hu
    let p1 := of_not_ne (fun hu => k21 hu a0 p0)
    let p2 := of_not_ne (fun hu => k418 hu a0)
    k191 p1 p2
  have k420 : c 44 = 1 → False := fun a0 =>
    let p0 := fun hu => k198 hu a0
    k419 p0
  have k421 : c 44 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k420 hu
    let p1 := fun hu => k414 hu
    k48 a0 p0 p1
  have k422 : c 31 = 0 → False := fun a0 =>
    let p0 := fun hu => k255 a0 hu
    k421 p0
  have k423 : c 31 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k422 hu
    let p1 := fun hu => k403 hu
    k34 p0 a0 p1
  have k424 : c 29 = 1 → False := fun a0 =>
    let p0 := fun hu => k244 a0 hu
    k423 p0
  have k425 : c 40 = 1 → False := fun a0 =>
    let p0 := fun hu => k253 hu a0
    k423 p0
  have k426 : c 17 = 1 → False := fun a0 =>
    let p0 := fun hu => k425 hu
    let p1 := fun hu => k412 hu
    let p2 := of_not_ne (fun hu => k44 hu p0 p1)
    let p3 := fun hu => k209 hu p2
    let p4 := fun hu => k424 hu
    let p5 := fun hu => k413 hu
    k352 a0 p3 p4 p5
  have k427 : c 40 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k425 hu
    let p1 := fun hu => k412 hu
    k44 a0 p0 p1
  have k428 : c 17 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k385 hu
    let p1 := fun hu => k426 hu
    k19 p0 p1 a0
  have k429 : c 21 = 0 → False := fun a0 =>
    let p0 := fun hu => k209 a0 hu
    k427 p0
  have k430 : c 21 = 2 → False := fun a0 =>
    let p0 := fun hu => k165 hu a0
    k428 p0
  have k431 : False := 
    let p0 := fun hu => k429 hu
    let p1 := fun hu => k416 hu
    let p2 := fun hu => k430 hu
    k23 p0 p1 p2
  exact k431
