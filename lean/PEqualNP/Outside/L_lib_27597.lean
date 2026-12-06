import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27597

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

end PEqualNP.Outside.L_lib_27597

open PEqualNP.Outside.L_lib_27597 in
theorem PEqualNP.Outside.L_lib_27597 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 31), (0, 32), (1, 4), (1, 10), (1, 13), (1, 27), (1, 37), (1, 45), (2, 18), (2, 22), (2, 26), (2, 29), (3, 15), (3, 17), (3, 38), (3, 46), (4, 33), (4, 39), (5, 18), (5, 26), (5, 28), (5, 30), (6, 14), (6, 17), (6, 20), (6, 38), (7, 10), (7, 20), (7, 23), (7, 43), (8, 12), (8, 35), (8, 49), (9, 24), (9, 34), (9, 35), (9, 49), (10, 19), (10, 21), (10, 48), (11, 12), (11, 23), (11, 38), (11, 44), (12, 16), (12, 24), (12, 34), (13, 32), (13, 39), (14, 23), (14, 44), (14, 48), (15, 36), (15, 41), (15, 43), (16, 35), (16, 47), (17, 23), (17, 43), (18, 25), (19, 32), (19, 37), (19, 39), (20, 42), (20, 48), (20, 49), (21, 28), (21, 36), (21, 43), (22, 38), (22, 44), (22, 46), (24, 42), (25, 28), (25, 29), (25, 36), (25, 41), (26, 44), (26, 48), (27, 33), (27, 40), (29, 46), (30, 33), (30, 39), (30, 45), (31, 33), (31, 40), (31, 45), (32, 40), (34, 47), (35, 42), (37, 40), (41, 46), (42, 47), (47, 49)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 1) (col0 10) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 31), (0, 32), (1, 4), (1, 10), (1, 13), (1, 27), (1, 37), (1, 45), (2, 18), (2, 22), (2, 26), (2, 29), (3, 15), (3, 17), (3, 38), (3, 46), (4, 33), (4, 39), (5, 18), (5, 26), (5, 28), (5, 30), (6, 14), (6, 17), (6, 20), (6, 38), (7, 10), (7, 20), (7, 23), (7, 43), (8, 12), (8, 35), (8, 49), (9, 24), (9, 34), (9, 35), (9, 49), (10, 19), (10, 21), (10, 48), (11, 12), (11, 23), (11, 38), (11, 44), (12, 16), (12, 24), (12, 34), (13, 32), (13, 39), (14, 23), (14, 44), (14, 48), (15, 36), (15, 41), (15, 43), (16, 35), (16, 47), (17, 23), (17, 43), (18, 25), (19, 32), (19, 37), (19, 39), (20, 42), (20, 48), (20, 49), (21, 28), (21, 36), (21, 43), (22, 38), (22, 44), (22, 46), (24, 42), (25, 28), (25, 29), (25, 36), (25, 41), (26, 44), (26, 48), (27, 33), (27, 40), (29, 46), (30, 33), (30, 39), (30, 45), (31, 33), (31, 40), (31, 45), (32, 40), (34, 47), (35, 42), (37, 40), (41, 46), (42, 47), (47, 49)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 1) (col0 10) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 1 = 0 := perm_left (col0 1) (col0 10)
  have cv0 : c 10 = 1 := perm_right (col0 1) (col0 10) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e95 := (peel h).1
  have k0 : c 1 ≠ 0 → False := fun h => h cu0
  have k1 : c 10 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k4 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 3 = 0 → c 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k7 : c 3 = 0 → c 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k8 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k12 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k13 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k14 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k15 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k16 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k17 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k19 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k20 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k21 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k22 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k23 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k24 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k25 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k26 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k27 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k28 : c 20 = 1 → c 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k30 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k31 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k32 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k33 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k34 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k35 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k36 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k38 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k39 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k40 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k41 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k42 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k43 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k44 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k45 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k46 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k47 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k48 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k49 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k50 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k51 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k52 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k53 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k54 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k55 : c 43 = 0 → c 43 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k56 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k57 : c 44 = 0 → c 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k59 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k60 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k61 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k62 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k63 : c 0 = 0 → c 1 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k64 : c 0 = 1 → c 31 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k65 : c 0 = 2 → c 31 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k66 : c 0 = 1 → c 32 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k67 : c 0 = 2 → c 32 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k68 : c 1 = 0 → c 4 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k69 : c 1 = 0 → c 13 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k70 : c 1 = 0 → c 27 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k71 : c 1 = 0 → c 37 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k72 : c 1 = 0 → c 45 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k73 : c 2 = 0 → c 18 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k74 : c 2 = 1 → c 18 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k75 : c 2 = 2 → c 18 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k76 : c 2 = 0 → c 22 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k77 : c 2 = 1 → c 22 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k78 : c 2 = 2 → c 22 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k79 : c 2 = 0 → c 26 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k80 : c 2 = 1 → c 26 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k81 : c 2 = 2 → c 26 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k82 : c 2 = 0 → c 29 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k83 : c 2 = 1 → c 29 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k84 : c 2 = 2 → c 29 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k85 : c 3 = 0 → c 15 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k86 : c 3 = 1 → c 15 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k87 : c 3 = 2 → c 15 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k88 : c 3 = 0 → c 17 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k89 : c 3 = 1 → c 17 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k90 : c 3 = 2 → c 17 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k91 : c 3 = 0 → c 38 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k92 : c 3 = 1 → c 38 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k93 : c 3 = 2 → c 38 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k94 : c 3 = 0 → c 46 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k95 : c 3 = 1 → c 46 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k96 : c 3 = 2 → c 46 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k97 : c 4 = 1 → c 33 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k98 : c 4 = 2 → c 33 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k99 : c 4 = 1 → c 39 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k100 : c 4 = 2 → c 39 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k101 : c 5 = 0 → c 18 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k102 : c 5 = 2 → c 18 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k103 : c 5 = 0 → c 26 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k104 : c 5 = 2 → c 26 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k105 : c 5 = 0 → c 28 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k106 : c 5 = 2 → c 28 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k107 : c 5 = 1 → c 30 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k108 : c 6 = 0 → c 14 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k109 : c 6 = 1 → c 14 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k110 : c 6 = 2 → c 14 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k111 : c 6 = 0 → c 17 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k112 : c 6 = 1 → c 17 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k113 : c 6 = 2 → c 17 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k114 : c 6 = 0 → c 20 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k115 : c 6 = 1 → c 20 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k116 : c 6 = 2 → c 20 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k117 : c 6 = 0 → c 38 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k118 : c 6 = 1 → c 38 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k119 : c 6 = 2 → c 38 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k120 : c 7 = 1 → c 10 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k121 : c 7 = 0 → c 20 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k122 : c 7 = 2 → c 20 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k123 : c 7 = 0 → c 23 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k124 : c 7 = 2 → c 23 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k125 : c 7 = 0 → c 43 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k126 : c 7 = 2 → c 43 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k127 : c 8 = 0 → c 12 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k128 : c 8 = 1 → c 12 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k129 : c 8 = 2 → c 12 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k130 : c 8 = 0 → c 35 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k131 : c 8 = 1 → c 35 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k132 : c 8 = 2 → c 35 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k133 : c 8 = 0 → c 49 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k134 : c 8 = 1 → c 49 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k135 : c 8 = 2 → c 49 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k136 : c 9 = 0 → c 24 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k137 : c 9 = 1 → c 24 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k138 : c 9 = 2 → c 24 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k139 : c 9 = 0 → c 34 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k140 : c 9 = 1 → c 34 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k141 : c 9 = 2 → c 34 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k142 : c 9 = 0 → c 35 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k143 : c 9 = 1 → c 35 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k144 : c 9 = 2 → c 35 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k145 : c 9 = 0 → c 49 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k146 : c 9 = 1 → c 49 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k147 : c 9 = 2 → c 49 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k148 : c 10 = 1 → c 19 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k149 : c 10 = 1 → c 21 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k150 : c 10 = 1 → c 48 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k151 : c 11 = 0 → c 12 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k152 : c 11 = 1 → c 12 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k153 : c 11 = 2 → c 12 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k154 : c 11 = 0 → c 23 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k155 : c 11 = 1 → c 23 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k156 : c 11 = 2 → c 23 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k157 : c 11 = 0 → c 38 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k158 : c 11 = 1 → c 38 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k159 : c 11 = 2 → c 38 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k160 : c 11 = 0 → c 44 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k161 : c 11 = 2 → c 44 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k162 : c 12 = 0 → c 16 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k163 : c 12 = 1 → c 16 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k164 : c 12 = 2 → c 16 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k165 : c 12 = 0 → c 24 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k166 : c 12 = 1 → c 24 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k167 : c 12 = 2 → c 24 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k168 : c 12 = 0 → c 34 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k169 : c 12 = 1 → c 34 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k170 : c 12 = 2 → c 34 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k171 : c 13 = 1 → c 32 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k172 : c 13 = 2 → c 32 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k173 : c 13 = 1 → c 39 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k174 : c 13 = 2 → c 39 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k175 : c 14 = 0 → c 23 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k176 : c 14 = 1 → c 23 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k177 : c 14 = 2 → c 23 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k178 : c 14 = 0 → c 44 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k179 : c 14 = 1 → c 44 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k180 : c 14 = 2 → c 44 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k181 : c 14 = 0 → c 48 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k182 : c 14 = 2 → c 48 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k183 : c 15 = 0 → c 36 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k184 : c 15 = 1 → c 36 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k185 : c 15 = 2 → c 36 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k186 : c 15 = 0 → c 41 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k187 : c 15 = 1 → c 41 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k188 : c 15 = 2 → c 41 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k189 : c 15 = 0 → c 43 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k190 : c 15 = 1 → c 43 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k191 : c 15 = 2 → c 43 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k192 : c 16 = 0 → c 35 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k193 : c 16 = 1 → c 35 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k194 : c 16 = 2 → c 35 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k195 : c 16 = 0 → c 47 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k196 : c 16 = 1 → c 47 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k197 : c 16 = 2 → c 47 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k198 : c 17 = 0 → c 23 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k199 : c 17 = 1 → c 23 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k200 : c 17 = 2 → c 23 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k201 : c 17 = 0 → c 43 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k202 : c 17 = 1 → c 43 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k203 : c 17 = 2 → c 43 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k204 : c 18 = 0 → c 25 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k205 : c 18 = 1 → c 25 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k206 : c 18 = 2 → c 25 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k207 : c 19 = 0 → c 32 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k208 : c 19 = 2 → c 32 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k209 : c 19 = 2 → c 37 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k210 : c 19 = 0 → c 39 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k211 : c 19 = 2 → c 39 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k212 : c 20 = 0 → c 42 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k213 : c 20 = 1 → c 42 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k214 : c 20 = 2 → c 42 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k215 : c 20 = 0 → c 48 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k216 : c 20 = 2 → c 48 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k217 : c 20 = 0 → c 49 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k218 : c 20 = 1 → c 49 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k219 : c 20 = 2 → c 49 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k220 : c 21 = 0 → c 28 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k221 : c 21 = 2 → c 28 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k222 : c 21 = 0 → c 36 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k223 : c 21 = 2 → c 36 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k224 : c 21 = 0 → c 43 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k225 : c 21 = 2 → c 43 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k226 : c 22 = 0 → c 38 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k227 : c 22 = 1 → c 38 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k228 : c 22 = 2 → c 38 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k229 : c 22 = 0 → c 44 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k230 : c 22 = 1 → c 44 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k231 : c 22 = 2 → c 44 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k232 : c 22 = 0 → c 46 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k233 : c 22 = 1 → c 46 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k234 : c 22 = 2 → c 46 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k235 : c 24 = 0 → c 42 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k236 : c 24 = 1 → c 42 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k237 : c 24 = 2 → c 42 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k238 : c 25 = 0 → c 28 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k239 : c 25 = 1 → c 28 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k240 : c 25 = 0 → c 29 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k241 : c 25 = 1 → c 29 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k242 : c 25 = 2 → c 29 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k243 : c 25 = 0 → c 36 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k244 : c 25 = 1 → c 36 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k245 : c 25 = 2 → c 36 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k246 : c 25 = 0 → c 41 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k247 : c 25 = 1 → c 41 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k248 : c 25 = 2 → c 41 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k249 : c 26 = 0 → c 44 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k250 : c 26 = 1 → c 44 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k251 : c 26 = 2 → c 44 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k252 : c 26 = 0 → c 48 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k253 : c 26 = 2 → c 48 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k254 : c 27 = 1 → c 33 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k255 : c 27 = 2 → c 33 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k256 : c 27 = 1 → c 40 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k257 : c 27 = 2 → c 40 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k258 : c 29 = 0 → c 46 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k259 : c 29 = 1 → c 46 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k260 : c 29 = 2 → c 46 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k261 : c 30 = 0 → c 33 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k262 : c 30 = 2 → c 33 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k263 : c 30 = 0 → c 39 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k264 : c 30 = 2 → c 39 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k265 : c 30 = 2 → c 45 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k266 : c 31 = 0 → c 33 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k267 : c 31 = 1 → c 33 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k268 : c 31 = 2 → c 33 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k269 : c 31 = 0 → c 40 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k270 : c 31 = 2 → c 40 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k271 : c 31 = 1 → c 45 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k272 : c 32 = 0 → c 40 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k273 : c 32 = 1 → c 40 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k274 : c 32 = 2 → c 40 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k275 : c 34 = 0 → c 47 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k276 : c 34 = 1 → c 47 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k277 : c 34 = 2 → c 47 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k278 : c 35 = 0 → c 42 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k279 : c 35 = 1 → c 42 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k280 : c 35 = 2 → c 42 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k281 : c 37 = 1 → c 40 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k282 : c 41 = 0 → c 46 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k283 : c 41 = 1 → c 46 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k284 : c 41 = 2 → c 46 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k285 : c 42 = 0 → c 47 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k286 : c 42 = 1 → c 47 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k287 : c 42 = 2 → c 47 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k288 : c 47 = 0 → c 49 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k289 : c 47 = 1 → c 49 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k290 : c 47 = 2 → c 49 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k291 : c 0 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k63 a0 p0
  have k292 : c 4 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k68 p0 a0
  have k293 : c 13 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k69 p0 a0
  have k294 : c 27 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k70 p0 a0
  have k295 : c 37 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k71 p0 a0
  have k296 : c 45 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k72 p0 a0
  have k297 : c 7 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k120 a0 p0
  have k298 : c 19 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k148 p0 a0
  have k299 : c 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k149 p0 a0
  have k300 : c 48 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k150 p0 a0
  have k301 : c 39 = 2 → c 32 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k298 hu
    let p1 := fun hu => k211 hu a0
    let p2 := of_not_ne (fun hu => k25 hu p0 p1)
    let p3 := fun hu => k207 p2 hu
    let p4 := fun hu => k293 hu
    let p5 := fun hu => k174 hu a0
    let p6 := of_not_ne (fun hu => k19 p4 hu p5)
    let p7 := fun hu => k171 p6 hu
    k43 p3 p7 a1
  have k302 : c 35 = 1 → c 12 ≠ 1 → c 34 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k131 hu a0
    let p1 := fun hu => k135 hu a3
    let p2 := of_not_ne (fun hu => k12 hu p0 p1)
    let p3 := fun hu => k127 p2 hu
    let p4 := of_not_ne (fun hu => k16 p3 a1 hu)
    let p5 := fun hu => k143 hu a0
    let p6 := fun hu => k147 hu a3
    let p7 := of_not_ne (fun hu => k13 hu p5 p6)
    let p8 := fun hu => k139 p7 hu
    let p9 := of_not_ne (fun hu => k45 p8 a2 hu)
    k170 p4 p9
  have k303 : c 12 ≠ 1 → c 42 = 2 → c 47 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k276 hu a2
    let p1 := fun hu => k302 hu a0 p0 a3
    let p2 := fun hu => k280 hu a1
    let p3 := of_not_ne (fun hu => k46 hu p1 p2)
    let p4 := fun hu => k192 hu p3
    let p5 := fun hu => k196 hu a2
    let p6 := of_not_ne (fun hu => k22 p4 p5 hu)
    let p7 := fun hu => k164 hu p6
    let p8 := of_not_ne (fun hu => k16 hu a0 p7)
    let p9 := fun hu => k142 hu p3
    let p10 := fun hu => k147 hu a3
    let p11 := of_not_ne (fun hu => k13 p9 hu p10)
    let p12 := fun hu => k137 p11 hu
    let p13 := fun hu => k237 hu a1
    let p14 := of_not_ne (fun hu => k34 hu p12 p13)
    k165 p8 p14
  have k304 : c 42 = 2 → c 47 = 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k303 hu a0 a1 a2)
    let p1 := fun hu => k166 p0 hu
    let p2 := fun hu => k237 hu a0
    let p3 := of_not_ne (fun hu => k34 hu p1 p2)
    let p4 := fun hu => k136 hu p3
    let p5 := fun hu => k147 hu a2
    let p6 := of_not_ne (fun hu => k13 p4 hu p5)
    let p7 := fun hu => k128 hu p0
    let p8 := fun hu => k135 hu a2
    let p9 := of_not_ne (fun hu => k12 hu p7 p8)
    let p10 := fun hu => k130 p9 hu
    let p11 := fun hu => k280 hu a0
    let p12 := of_not_ne (fun hu => k46 p10 hu p11)
    k143 p6 p12
  have k305 : c 3 = 1 → c 38 ≠ 0 → c 6 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k89 a0 hu
    let p1 := of_not_ne (fun hu => k23 hu p0 a3)
    let p2 := fun hu => k111 hu p1
    let p3 := fun hu => k92 a0 hu
    let p4 := of_not_ne (fun hu => k49 a1 p3 hu)
    let p5 := fun hu => k119 hu p4
    k10 p2 a2 p5
  have k306 : c 5 = 0 → c 2 ≠ 0 → c 18 ≠ 1 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k103 a0 hu
    let p1 := of_not_ne (fun hu => k37 p0 hu a3)
    let p2 := fun hu => k80 hu p1
    let p3 := fun hu => k101 a0 hu
    let p4 := of_not_ne (fun hu => k24 p3 a2 hu)
    let p5 := fun hu => k75 hu p4
    k3 a1 p2 p5
  have k307 : c 40 = 2 → c 30 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k292 hu
    let p1 := fun hu => k263 a1 hu
    let p2 := fun hu => k274 hu a0
    let p3 := fun hu => k301 hu p2
    let p4 := of_not_ne (fun hu => k50 p1 hu p3)
    let p5 := fun hu => k99 hu p4
    let p6 := of_not_ne (fun hu => k8 p0 p5 hu)
    let p7 := fun hu => k261 a1 hu
    let p8 := fun hu => k294 hu
    let p9 := fun hu => k257 hu a0
    let p10 := of_not_ne (fun hu => k38 p8 hu p9)
    let p11 := fun hu => k254 p10 hu
    let p12 := of_not_ne (fun hu => k44 p7 p11 hu)
    k98 p6 p12
  have k308 : c 39 = 1 → c 30 = 0 → c 31 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k261 a1 hu
    let p1 := fun hu => k292 hu
    let p2 := fun hu => k99 hu a0
    let p3 := of_not_ne (fun hu => k8 p1 p2 hu)
    let p4 := fun hu => k98 p3 hu
    let p5 := of_not_ne (fun hu => k44 p0 hu p4)
    let p6 := fun hu => k267 hu p5
    let p7 := of_not_ne (fun hu => k42 hu p6 a2)
    let p8 := fun hu => k269 p7 hu
    let p9 := fun hu => k307 hu a1
    let p10 := of_not_ne (fun hu => k51 p8 hu p9)
    let p11 := fun hu => k273 hu p10
    let p12 := fun hu => k293 hu
    let p13 := fun hu => k173 hu a0
    let p14 := of_not_ne (fun hu => k19 p12 p13 hu)
    let p15 := fun hu => k172 p14 hu
    let p16 := of_not_ne (fun hu => k43 hu p11 p15)
    let p17 := fun hu => k207 hu p16
    let p18 := fun hu => k298 hu
    let p19 := fun hu => k295 hu
    let p20 := fun hu => k281 hu p10
    let p21 := of_not_ne (fun hu => k48 p19 p20 hu)
    let p22 := fun hu => k209 hu p21
    k25 p17 p18 p22
  have k309 : c 30 = 0 → c 31 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k291 hu
    let p1 := fun hu => k263 a0 hu
    let p2 := fun hu => k308 hu a0 a1
    let p3 := of_not_ne (fun hu => k50 p1 p2 hu)
    let p4 := of_not_ne (fun hu => k301 p3 hu)
    let p5 := fun hu => k67 hu p4
    let p6 := of_not_ne (fun hu => k2 p0 hu p5)
    let p7 := fun hu => k64 p6 hu
    let p8 := of_not_ne (fun hu => k42 hu p7 a1)
    let p9 := fun hu => k269 p8 hu
    let p10 := fun hu => k294 hu
    let p11 := fun hu => k261 a0 hu
    let p12 := fun hu => k292 hu
    let p13 := fun hu => k100 hu p3
    let p14 := of_not_ne (fun hu => k8 p12 hu p13)
    let p15 := fun hu => k97 p14 hu
    let p16 := of_not_ne (fun hu => k44 p11 p15 hu)
    let p17 := fun hu => k255 hu p16
    let p18 := of_not_ne (fun hu => k38 p10 hu p17)
    let p19 := fun hu => k256 p18 hu
    let p20 := fun hu => k307 hu a0
    k51 p9 p19 p20
  have k310 : c 12 = 2 → c 24 ≠ 0 → c 34 ≠ 1 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k170 a0 hu
    let p1 := of_not_ne (fun hu => k45 hu a2 p0)
    let p2 := fun hu => k139 hu p1
    let p3 := fun hu => k167 a0 hu
    let p4 := of_not_ne (fun hu => k34 a1 hu p3)
    let p5 := fun hu => k137 hu p4
    k13 p2 p5 a3
  have k311 : c 12 ≠ 1 → c 47 = 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k286 hu a1
    let p1 := fun hu => k304 hu a1 a2
    let p2 := of_not_ne (fun hu => k53 hu p0 p1)
    let p3 := fun hu => k235 hu p2
    let p4 := fun hu => k276 hu a1
    let p5 := fun hu => k147 hu a2
    let p6 := fun hu => k310 hu p3 p4 p5
    let p7 := of_not_ne (fun hu => k16 hu a0 p6)
    let p8 := fun hu => k162 p7 hu
    let p9 := fun hu => k196 hu a1
    let p10 := fun hu => k278 hu p2
    let p11 := fun hu => k302 hu a0 p4 a2
    let p12 := of_not_ne (fun hu => k46 p10 p11 hu)
    let p13 := fun hu => k194 hu p12
    k22 p8 p9 p13
  have k312 : c 29 = 0 → c 25 ≠ 2 → c 28 ≠ 0 → c 5 ≠ 1 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k82 hu a0
    let p1 := fun hu => k240 hu a0
    let p2 := of_not_ne (fun hu => k35 p1 hu a1)
    let p3 := fun hu => k205 hu p2
    let p4 := fun hu => k306 hu p0 p3 a4
    let p5 := of_not_ne (fun hu => k9 p4 a3 hu)
    let p6 := fun hu => k239 p2 hu
    let p7 := of_not_ne (fun hu => k39 a2 p6 hu)
    k106 p5 p7
  have k313 : c 43 = 2 → c 38 ≠ 0 → c 5 ≠ 1 → c 46 = 2 → c 26 ≠ 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k297 hu
    let p1 := fun hu => k126 hu a0
    let p2 := of_not_ne (fun hu => k11 hu p0 p1)
    let p3 := fun hu => k121 p2 hu
    let p4 := of_not_ne (fun hu => k26 p3 hu a5)
    let p5 := fun hu => k115 hu p4
    let p6 := fun hu => k203 hu a0
    let p7 := fun hu => k305 hu a1 p5 p6
    let p8 := fun hu => k96 hu a3
    let p9 := of_not_ne (fun hu => k5 hu p7 p8)
    let p10 := fun hu => k85 p9 hu
    let p11 := fun hu => k191 hu a0
    let p12 := of_not_ne (fun hu => k21 p10 hu p11)
    let p13 := fun hu => k187 p12 hu
    let p14 := fun hu => k284 hu a3
    let p15 := of_not_ne (fun hu => k52 hu p13 p14)
    let p16 := fun hu => k246 hu p15
    let p17 := fun hu => k299 hu
    let p18 := fun hu => k225 hu a0
    let p19 := of_not_ne (fun hu => k29 hu p17 p18)
    let p20 := fun hu => k222 p19 hu
    let p21 := fun hu => k184 p12 hu
    let p22 := of_not_ne (fun hu => k47 p20 p21 hu)
    let p23 := fun hu => k245 hu p22
    let p24 := of_not_ne (fun hu => k35 p16 hu p23)
    let p25 := fun hu => k220 p19 hu
    let p26 := fun hu => k312 hu p23 p25 a2 a4
    let p27 := fun hu => k260 hu a3
    let p28 := of_not_ne (fun hu => k40 p26 hu p27)
    k241 p24 p28
  have k314 : c 17 = 2 → c 23 ≠ 0 → c 6 ≠ 1 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k113 hu a0
    let p1 := of_not_ne (fun hu => k10 hu a2 p0)
    let p2 := fun hu => k108 p1 hu
    let p3 := fun hu => k200 a0 hu
    let p4 := of_not_ne (fun hu => k32 a1 hu p3)
    let p5 := fun hu => k176 hu p4
    k20 p2 p5 a3
  have k315 : c 11 = 0 → c 5 ≠ 1 → c 46 = 2 → c 6 ≠ 1 → c 48 = 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k157 a0 hu
    let p1 := fun hu => k154 a0 hu
    let p2 := fun hu => k182 hu a4
    let p3 := fun hu => k314 hu p1 a3 p2
    let p4 := fun hu => k305 hu p0 a3 p3
    let p5 := fun hu => k96 hu a2
    let p6 := of_not_ne (fun hu => k5 hu p4 p5)
    let p7 := fun hu => k88 p6 hu
    let p8 := of_not_ne (fun hu => k23 p7 hu p3)
    let p9 := fun hu => k202 p8 hu
    let p10 := fun hu => k253 hu a4
    let p11 := fun hu => k313 hu p0 a1 a2 p10 a5
    let p12 := of_not_ne (fun hu => k54 hu p9 p11)
    let p13 := fun hu => k125 hu p12
    let p14 := fun hu => k297 hu
    let p15 := fun hu => k199 p8 hu
    let p16 := of_not_ne (fun hu => k32 p1 p15 hu)
    let p17 := fun hu => k124 hu p16
    k11 p13 p14 p17
  have k316 : c 38 = 1 → c 11 = 2 → c 46 = 2 → c 6 ≠ 1 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k92 hu a0
    let p1 := fun hu => k96 hu a2
    let p2 := of_not_ne (fun hu => k5 hu p0 p1)
    let p3 := fun hu => k88 p2 hu
    let p4 := fun hu => k227 hu a0
    let p5 := fun hu => k234 hu a2
    let p6 := of_not_ne (fun hu => k30 hu p4 p5)
    let p7 := fun hu => k229 p6 hu
    let p8 := fun hu => k161 a1 hu
    let p9 := of_not_ne (fun hu => k56 p7 hu p8)
    let p10 := fun hu => k179 hu p9
    let p11 := of_not_ne (fun hu => k20 hu p10 a4)
    let p12 := fun hu => k175 p11 hu
    let p13 := fun hu => k314 hu p12 a3 a4
    let p14 := of_not_ne (fun hu => k23 p3 hu p13)
    let p15 := fun hu => k156 a1 hu
    let p16 := of_not_ne (fun hu => k32 p12 hu p15)
    k199 p14 p16
  have k317 : c 11 = 2 → c 46 = 2 → c 6 ≠ 1 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k316 hu a0 a1 a2 a3
    let p1 := fun hu => k159 a0 hu
    let p2 := of_not_ne (fun hu => k49 hu p0 p1)
    let p3 := fun hu => k226 hu p2
    let p4 := fun hu => k234 hu a1
    let p5 := of_not_ne (fun hu => k30 p3 hu p4)
    let p6 := fun hu => k230 p5 hu
    let p7 := fun hu => k161 a0 hu
    let p8 := of_not_ne (fun hu => k56 hu p6 p7)
    let p9 := fun hu => k178 hu p8
    let p10 := of_not_ne (fun hu => k20 p9 hu a3)
    let p11 := fun hu => k91 hu p2
    let p12 := fun hu => k96 hu a1
    let p13 := of_not_ne (fun hu => k5 p11 hu p12)
    let p14 := fun hu => k89 p13 hu
    let p15 := fun hu => k117 hu p2
    let p16 := of_not_ne (fun hu => k10 p15 a2 hu)
    let p17 := fun hu => k113 p16 hu
    let p18 := of_not_ne (fun hu => k23 hu p14 p17)
    let p19 := fun hu => k198 p18 hu
    let p20 := fun hu => k156 a0 hu
    let p21 := of_not_ne (fun hu => k32 p19 hu p20)
    k176 p10 p21
  have k318 : c 33 = 2 → c 30 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k268 hu a0
    let p1 := fun hu => k309 hu p0
    let p2 := fun hu => k262 hu a0
    k41 p1 a1 p2
  have k319 : c 31 ≠ 2 → c 40 ≠ 2 → c 30 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k293 hu
    let p1 := fun hu => k298 hu
    let p2 := fun hu => k295 hu
    let p3 := fun hu => k296 hu
    let p4 := fun hu => k309 hu a0
    let p5 := of_not_ne (fun hu => k41 p4 a2 hu)
    let p6 := fun hu => k265 p5 hu
    let p7 := of_not_ne (fun hu => k58 p3 hu p6)
    let p8 := fun hu => k271 hu p7
    let p9 := of_not_ne (fun hu => k42 hu p8 a0)
    let p10 := fun hu => k269 p9 hu
    let p11 := of_not_ne (fun hu => k51 p10 hu a1)
    let p12 := fun hu => k281 hu p11
    let p13 := of_not_ne (fun hu => k48 p2 p12 hu)
    let p14 := fun hu => k209 hu p13
    let p15 := of_not_ne (fun hu => k25 hu p1 p14)
    let p16 := fun hu => k210 p15 hu
    let p17 := fun hu => k264 p5 hu
    let p18 := of_not_ne (fun hu => k50 p16 hu p17)
    let p19 := fun hu => k173 hu p18
    let p20 := fun hu => k207 p15 hu
    let p21 := fun hu => k273 hu p11
    let p22 := of_not_ne (fun hu => k43 p20 p21 hu)
    let p23 := fun hu => k172 hu p22
    k19 p0 p19 p23
  have k320 : c 19 = 0 → c 39 ≠ 2 → c 32 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k293 hu
    let p1 := fun hu => k210 a0 hu
    let p2 := of_not_ne (fun hu => k50 p1 hu a1)
    let p3 := fun hu => k173 hu p2
    let p4 := fun hu => k207 a0 hu
    let p5 := of_not_ne (fun hu => k43 p4 a2 hu)
    let p6 := fun hu => k172 hu p5
    k19 p0 p3 p6
  have k321 : c 19 = 2 → c 32 ≠ 1 → c 40 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k208 a0 hu
    let p1 := of_not_ne (fun hu => k43 hu a1 p0)
    let p2 := fun hu => k272 p1 hu
    let p3 := fun hu => k295 hu
    let p4 := fun hu => k209 a0 hu
    let p5 := of_not_ne (fun hu => k48 p3 hu p4)
    let p6 := fun hu => k281 p5 hu
    k51 p2 p6 a2
  have k322 : c 39 = 2 → c 30 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k264 hu a0
    let p1 := of_not_ne (fun hu => k41 hu a1 p0)
    let p2 := fun hu => k261 p1 hu
    let p3 := fun hu => k292 hu
    let p4 := fun hu => k100 hu a0
    let p5 := of_not_ne (fun hu => k8 p3 hu p4)
    let p6 := fun hu => k97 p5 hu
    let p7 := fun hu => k318 hu a1
    k44 p2 p6 p7
  have k323 : c 40 = 2 → c 30 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k294 hu
    let p1 := fun hu => k257 hu a0
    let p2 := of_not_ne (fun hu => k38 p0 hu p1)
    let p3 := fun hu => k254 p2 hu
    let p4 := fun hu => k318 hu a1
    let p5 := of_not_ne (fun hu => k44 hu p3 p4)
    let p6 := fun hu => k266 hu p5
    let p7 := fun hu => k296 hu
    let p8 := fun hu => k307 a0 hu
    let p9 := of_not_ne (fun hu => k41 p8 a1 hu)
    let p10 := fun hu => k265 p9 hu
    let p11 := of_not_ne (fun hu => k58 p7 hu p10)
    let p12 := fun hu => k271 hu p11
    let p13 := fun hu => k270 hu a0
    k42 p6 p12 p13
  have k324 : c 30 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k322 hu a0
    let p1 := fun hu => k291 hu
    let p2 := fun hu => k323 hu a0
    let p3 := of_not_ne (fun hu => k319 hu p2 a0)
    let p4 := fun hu => k65 hu p3
    let p5 := of_not_ne (fun hu => k2 p1 hu p4)
    let p6 := fun hu => k66 p5 hu
    let p7 := fun hu => k320 hu p0 p6
    let p8 := fun hu => k298 hu
    let p9 := fun hu => k321 hu p6 p2
    k25 p7 p8 p9
  have k325 : c 5 = 1 → False := fun a0 =>
    let p0 := fun hu => k107 a0 hu
    k324 p0
  have k326 : c 2 ≠ 0 → c 2 ≠ 2 → c 25 ≠ 2 → c 28 ≠ 0 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k3 a0 hu a1)
    let p1 := fun hu => k74 p0 hu
    let p2 := fun hu => k306 hu a0 p1 a4
    let p3 := fun hu => k325 hu
    let p4 := of_not_ne (fun hu => k9 p2 p3 hu)
    let p5 := fun hu => k102 p4 hu
    let p6 := of_not_ne (fun hu => k24 hu p1 p5)
    let p7 := fun hu => k204 p6 hu
    let p8 := fun hu => k106 p4 hu
    let p9 := of_not_ne (fun hu => k39 a3 hu p8)
    let p10 := fun hu => k239 hu p9
    k35 p7 p10 a2
  have k327 : c 3 = 0 → c 43 ≠ 0 → c 46 ≠ 2 → c 44 ≠ 0 → c 17 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k299 hu
    let p1 := fun hu => k88 a0 hu
    let p2 := of_not_ne (fun hu => k23 p1 hu a4)
    let p3 := fun hu => k202 p2 hu
    let p4 := of_not_ne (fun hu => k54 a1 p3 hu)
    let p5 := fun hu => k225 hu p4
    let p6 := of_not_ne (fun hu => k29 hu p0 p5)
    let p7 := fun hu => k222 p6 hu
    let p8 := fun hu => k85 a0 hu
    let p9 := fun hu => k191 hu p4
    let p10 := of_not_ne (fun hu => k21 p8 hu p9)
    let p11 := fun hu => k184 p10 hu
    let p12 := of_not_ne (fun hu => k47 p7 p11 hu)
    let p13 := fun hu => k245 hu p12
    let p14 := fun hu => k220 p6 hu
    let p15 := fun hu => k325 hu
    let p16 := fun hu => k312 hu p13 p14 p15 a5
    let p17 := fun hu => k94 a0 hu
    let p18 := of_not_ne (fun hu => k59 p17 hu a2)
    let p19 := fun hu => k259 hu p18
    let p20 := of_not_ne (fun hu => k40 p16 p19 hu)
    let p21 := fun hu => k84 hu p20
    let p22 := of_not_ne (fun hu => k326 hu p21 p13 p14 a5)
    let p23 := fun hu => k79 p22 hu
    let p24 := of_not_ne (fun hu => k37 p23 hu a5)
    let p25 := fun hu => k250 p24 hu
    let p26 := fun hu => k76 p22 hu
    let p27 := fun hu => k233 hu p18
    let p28 := of_not_ne (fun hu => k30 p26 p27 hu)
    let p29 := fun hu => k231 p28 hu
    k56 a3 p25 p29
  have k328 : c 36 = 2 → c 2 ≠ 0 → c 2 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k299 hu
    let p1 := fun hu => k223 hu a0
    let p2 := of_not_ne (fun hu => k29 hu p0 p1)
    let p3 := fun hu => k245 hu a0
    let p4 := of_not_ne (fun hu => k326 a1 a2 p3 hu a3)
    k220 p2 p4
  have k329 : c 15 = 0 → c 36 ≠ 2 → c 25 ≠ 0 → c 29 ≠ 1 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k183 a0 hu
    let p1 := of_not_ne (fun hu => k47 p0 hu a1)
    let p2 := fun hu => k244 hu p1
    let p3 := of_not_ne (fun hu => k35 a2 p2 hu)
    let p4 := fun hu => k242 p3 hu
    let p5 := of_not_ne (fun hu => k40 hu a3 p4)
    let p6 := fun hu => k258 p5 hu
    let p7 := fun hu => k186 a0 hu
    let p8 := fun hu => k248 p3 hu
    let p9 := of_not_ne (fun hu => k52 p7 hu p8)
    let p10 := fun hu => k283 p9 hu
    k59 p6 p10 a4
  have k330 : c 22 = 2 → c 15 ≠ 2 → c 43 ≠ 0 → c 46 ≠ 2 → c 44 ≠ 0 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k231 a0 hu
    let p1 := of_not_ne (fun hu => k56 a4 hu p0)
    let p2 := fun hu => k250 hu p1
    let p3 := of_not_ne (fun hu => k37 hu p2 a5)
    let p4 := fun hu => k79 hu p3
    let p5 := fun hu => k78 hu a0
    let p6 := fun hu => k328 hu p4 p5 a5
    let p7 := of_not_ne (fun hu => k3 p4 hu p5)
    let p8 := fun hu => k74 p7 hu
    let p9 := fun hu => k103 hu p3
    let p10 := fun hu => k325 hu
    let p11 := of_not_ne (fun hu => k9 p9 p10 hu)
    let p12 := fun hu => k102 p11 hu
    let p13 := of_not_ne (fun hu => k24 hu p8 p12)
    let p14 := fun hu => k204 p13 hu
    let p15 := fun hu => k83 p7 hu
    let p16 := fun hu => k329 hu p6 p14 p15 a3
    let p17 := of_not_ne (fun hu => k21 p16 hu a1)
    let p18 := fun hu => k184 p17 hu
    let p19 := of_not_ne (fun hu => k47 hu p18 p6)
    let p20 := fun hu => k222 hu p19
    let p21 := fun hu => k299 hu
    let p22 := fun hu => k190 p17 hu
    let p23 := of_not_ne (fun hu => k54 a2 p22 hu)
    let p24 := fun hu => k225 hu p23
    k29 p20 p21 p24
  have k331 : c 15 = 1 → c 36 ≠ 2 → c 43 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k184 a0 hu
    let p1 := of_not_ne (fun hu => k47 hu p0 a1)
    let p2 := fun hu => k222 hu p1
    let p3 := fun hu => k299 hu
    let p4 := fun hu => k190 a0 hu
    let p5 := of_not_ne (fun hu => k54 a2 p4 hu)
    let p6 := fun hu => k225 hu p5
    k29 p2 p3 p6
  have k332 : c 25 = 0 → c 29 ≠ 1 → c 2 ≠ 0 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k36 a0 hu
    let p1 := fun hu => k238 a0 hu
    let p2 := of_not_ne (fun hu => k326 a2 hu p0 p1 a3)
    let p3 := fun hu => k240 a0 hu
    let p4 := of_not_ne (fun hu => k40 p3 a1 hu)
    k84 p2 p4
  have k333 : c 36 ≠ 2 → c 25 ≠ 0 → c 29 ≠ 1 → c 15 ≠ 2 → c 43 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k329 hu a0 a1 a2 a5
    let p1 := fun hu => k331 hu a0 a4
    k21 p0 p1 a3
  have k334 : c 43 ≠ 0 → c 46 ≠ 2 → c 44 ≠ 0 → c 3 ≠ 1 → c 17 ≠ 2 → c 38 ≠ 0 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k327 hu a0 a1 a2 a4 a6
    let p1 := of_not_ne (fun hu => k5 p0 a3 hu)
    let p2 := fun hu => k93 p1 hu
    let p3 := of_not_ne (fun hu => k49 a5 hu p2)
    let p4 := fun hu => k227 hu p3
    let p5 := fun hu => k87 p1 hu
    let p6 := fun hu => k330 hu p5 a0 a1 a2 a6
    let p7 := of_not_ne (fun hu => k30 hu p4 p6)
    let p8 := fun hu => k232 p7 hu
    let p9 := of_not_ne (fun hu => k59 p8 hu a1)
    let p10 := fun hu => k259 hu p9
    let p11 := fun hu => k76 hu p7
    let p12 := fun hu => k332 hu p10 p11 a6
    let p13 := of_not_ne (fun hu => k333 hu p12 p10 p5 a0 a1)
    let p14 := fun hu => k245 hu p13
    let p15 := fun hu => k299 hu
    let p16 := fun hu => k223 hu p13
    let p17 := of_not_ne (fun hu => k29 hu p15 p16)
    let p18 := fun hu => k220 p17 hu
    let p19 := fun hu => k325 hu
    let p20 := fun hu => k312 hu p14 p18 p19 a6
    let p21 := of_not_ne (fun hu => k328 p13 p11 hu a6)
    let p22 := fun hu => k84 p21 hu
    k40 p20 p10 p22
  have k335 : c 11 = 0 → c 17 ≠ 2 → c 38 ≠ 0 → c 6 ≠ 1 → c 48 = 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k154 a0 hu
    let p1 := fun hu => k325 hu
    let p2 := fun hu => k315 a0 p1 hu a3 a4 a5
    let p3 := fun hu => k160 a0 hu
    let p4 := fun hu => k305 hu a2 a3 a1
    let p5 := fun hu => k253 hu a4
    let p6 := of_not_ne (fun hu => k334 hu p2 p3 p4 a1 a2 p5)
    let p7 := fun hu => k201 hu p6
    let p8 := of_not_ne (fun hu => k23 p7 hu a1)
    let p9 := fun hu => k199 p8 hu
    let p10 := fun hu => k125 hu p6
    let p11 := fun hu => k297 hu
    let p12 := of_not_ne (fun hu => k11 p10 p11 hu)
    let p13 := fun hu => k124 p12 hu
    k32 p0 p9 p13
  have k336 : c 25 = 1 → c 18 ≠ 0 → c 28 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k239 a0 hu
    let p1 := of_not_ne (fun hu => k39 hu p0 a2)
    let p2 := fun hu => k105 hu p1
    let p3 := fun hu => k325 hu
    let p4 := fun hu => k205 hu a0
    let p5 := of_not_ne (fun hu => k24 a1 p4 hu)
    let p6 := fun hu => k102 hu p5
    k9 p2 p3 p6
  have k337 : c 25 = 0 → c 43 = 0 → c 46 ≠ 2 → c 3 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k189 hu a1
    let p1 := fun hu => k243 a0 hu
    let p2 := fun hu => k224 hu a1
    let p3 := fun hu => k299 hu
    let p4 := of_not_ne (fun hu => k29 p2 p3 hu)
    let p5 := fun hu => k223 p4 hu
    let p6 := of_not_ne (fun hu => k47 p1 hu p5)
    let p7 := fun hu => k184 hu p6
    let p8 := of_not_ne (fun hu => k21 p0 p7 hu)
    let p9 := fun hu => k87 hu p8
    let p10 := of_not_ne (fun hu => k5 hu a3 p9)
    let p11 := fun hu => k94 p10 hu
    let p12 := fun hu => k246 a0 hu
    let p13 := fun hu => k188 p8 hu
    let p14 := of_not_ne (fun hu => k52 p12 hu p13)
    let p15 := fun hu => k283 p14 hu
    k59 p11 p15 a2
  have k338 : c 43 = 0 → c 22 ≠ 1 → c 46 ≠ 2 → c 44 ≠ 2 → c 23 ≠ 2 → c 3 ≠ 1 → c 17 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k189 hu a0
    let p1 := fun hu => k201 hu a0
    let p2 := of_not_ne (fun hu => k23 p1 hu a6)
    let p3 := fun hu => k199 p2 hu
    let p4 := of_not_ne (fun hu => k32 hu p3 a4)
    let p5 := fun hu => k175 hu p4
    let p6 := fun hu => k182 hu a7
    let p7 := of_not_ne (fun hu => k20 p5 hu p6)
    let p8 := fun hu => k179 p7 hu
    let p9 := of_not_ne (fun hu => k56 hu p8 a3)
    let p10 := fun hu => k249 hu p9
    let p11 := fun hu => k253 hu a7
    let p12 := of_not_ne (fun hu => k37 p10 hu p11)
    let p13 := fun hu => k80 hu p12
    let p14 := fun hu => k229 hu p9
    let p15 := of_not_ne (fun hu => k30 p14 a1 hu)
    let p16 := fun hu => k78 hu p15
    let p17 := of_not_ne (fun hu => k3 hu p13 p16)
    let p18 := fun hu => k82 p17 hu
    let p19 := fun hu => k337 hu a0 a2 a5
    let p20 := fun hu => k73 p17 hu
    let p21 := fun hu => k224 hu a0
    let p22 := fun hu => k299 hu
    let p23 := of_not_ne (fun hu => k29 p21 p22 hu)
    let p24 := fun hu => k221 p23 hu
    let p25 := fun hu => k336 hu p20 p24
    let p26 := of_not_ne (fun hu => k35 p19 p25 hu)
    let p27 := fun hu => k242 p26 hu
    let p28 := of_not_ne (fun hu => k40 p18 hu p27)
    let p29 := fun hu => k259 p28 hu
    let p30 := of_not_ne (fun hu => k59 hu p29 a2)
    let p31 := fun hu => k282 hu p30
    let p32 := fun hu => k248 p26 hu
    let p33 := of_not_ne (fun hu => k52 p31 hu p32)
    let p34 := fun hu => k187 hu p33
    let p35 := fun hu => k94 hu p30
    let p36 := of_not_ne (fun hu => k5 p35 a5 hu)
    let p37 := fun hu => k87 p36 hu
    k21 p0 p34 p37
  have k339 : c 17 ≠ 2 → c 38 ≠ 0 → c 6 ≠ 1 → c 11 ≠ 1 → c 48 = 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k335 hu a0 a1 a2 a4 a5
    let p1 := of_not_ne (fun hu => k15 p0 a3 hu)
    let p2 := fun hu => k159 p1 hu
    let p3 := of_not_ne (fun hu => k49 a1 hu p2)
    let p4 := fun hu => k227 hu p3
    let p5 := fun hu => k182 hu a4
    let p6 := fun hu => k317 p1 hu a2 p5
    let p7 := fun hu => k161 p1 hu
    let p8 := fun hu => k156 p1 hu
    let p9 := fun hu => k305 hu a1 a2 a0
    let p10 := fun hu => k338 hu p4 p6 p7 p8 p9 a0 a4
    let p11 := fun hu => k253 hu a4
    let p12 := of_not_ne (fun hu => k334 p10 p6 hu p9 a0 a1 p11)
    let p13 := fun hu => k178 hu p12
    let p14 := of_not_ne (fun hu => k20 p13 hu p5)
    let p15 := fun hu => k176 p14 hu
    let p16 := of_not_ne (fun hu => k32 hu p15 p8)
    let p17 := fun hu => k198 hu p16
    let p18 := of_not_ne (fun hu => k23 p17 hu a0)
    let p19 := fun hu => k202 p18 hu
    let p20 := fun hu => k123 hu p16
    let p21 := fun hu => k297 hu
    let p22 := of_not_ne (fun hu => k11 p20 p21 hu)
    let p23 := fun hu => k126 p22 hu
    k54 p10 p19 p23
  have k340 : c 15 = 2 → c 25 ≠ 2 → c 18 ≠ 0 → c 41 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k188 a0 hu
    let p1 := of_not_ne (fun hu => k52 hu a3 p0)
    let p2 := fun hu => k246 hu p1
    let p3 := of_not_ne (fun hu => k35 p2 hu a1)
    let p4 := fun hu => k244 p3 hu
    let p5 := fun hu => k185 a0 hu
    let p6 := of_not_ne (fun hu => k47 hu p4 p5)
    let p7 := fun hu => k222 hu p6
    let p8 := fun hu => k299 hu
    let p9 := of_not_ne (fun hu => k336 p3 a2 hu)
    let p10 := fun hu => k221 hu p9
    k29 p7 p8 p10
  have k341 : c 38 ≠ 0 → c 6 ≠ 1 → c 11 ≠ 1 → c 48 = 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k339 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k182 hu a3
    let p2 := of_not_ne (fun hu => k314 p0 hu a1 p1)
    let p3 := fun hu => k154 hu p2
    let p4 := of_not_ne (fun hu => k15 p3 a2 hu)
    let p5 := fun hu => k159 p4 hu
    let p6 := of_not_ne (fun hu => k49 a0 hu p5)
    let p7 := fun hu => k92 hu p6
    let p8 := fun hu => k90 hu p0
    let p9 := of_not_ne (fun hu => k5 hu p7 p8)
    let p10 := fun hu => k85 p9 hu
    let p11 := fun hu => k113 hu p0
    let p12 := of_not_ne (fun hu => k10 hu a1 p11)
    let p13 := fun hu => k108 p12 hu
    let p14 := of_not_ne (fun hu => k20 p13 hu p1)
    let p15 := fun hu => k179 p14 hu
    let p16 := fun hu => k161 p4 hu
    let p17 := of_not_ne (fun hu => k56 hu p15 p16)
    let p18 := fun hu => k249 hu p17
    let p19 := fun hu => k253 hu a3
    let p20 := of_not_ne (fun hu => k37 p18 hu p19)
    let p21 := fun hu => k80 hu p20
    let p22 := fun hu => k229 hu p17
    let p23 := fun hu => k227 hu p6
    let p24 := of_not_ne (fun hu => k30 p22 p23 hu)
    let p25 := fun hu => k78 hu p24
    let p26 := of_not_ne (fun hu => k3 hu p21 p25)
    let p27 := fun hu => k82 p26 hu
    let p28 := fun hu => k94 p9 hu
    let p29 := fun hu => k317 p4 hu a1 p1
    let p30 := of_not_ne (fun hu => k59 p28 hu p29)
    let p31 := fun hu => k259 hu p30
    let p32 := of_not_ne (fun hu => k40 p27 p31 hu)
    let p33 := fun hu => k242 hu p32
    let p34 := fun hu => k73 p26 hu
    let p35 := fun hu => k283 hu p30
    let p36 := fun hu => k340 hu p33 p34 p35
    let p37 := of_not_ne (fun hu => k21 p10 hu p36)
    let p38 := fun hu => k190 p37 hu
    let p39 := fun hu => k203 p0 hu
    let p40 := of_not_ne (fun hu => k54 hu p38 p39)
    let p41 := fun hu => k337 hu p40 p29 p7
    let p42 := of_not_ne (fun hu => k35 p41 hu p33)
    let p43 := fun hu => k224 hu p40
    let p44 := fun hu => k299 hu
    let p45 := of_not_ne (fun hu => k29 p43 p44 hu)
    let p46 := fun hu => k221 p45 hu
    k336 p42 p34 p46
  have k342 : c 46 = 1 → c 46 ≠ 2 → c 44 ≠ 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 22 ≠ 0 → c 3 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k233 hu a0
    let p1 := fun hu => k95 hu a0
    let p2 := fun hu => k338 hu p0 a1 a2 a3 p1 a4 a7
    let p3 := of_not_ne (fun hu => k30 a5 p0 hu)
    let p4 := of_not_ne (fun hu => k5 a6 p1 hu)
    let p5 := fun hu => k87 p4 hu
    let p6 := fun hu => k253 hu a7
    let p7 := of_not_ne (fun hu => k330 p3 p5 p2 a1 hu p6)
    let p8 := fun hu => k178 hu p7
    let p9 := fun hu => k182 hu a7
    let p10 := of_not_ne (fun hu => k20 p8 hu p9)
    let p11 := fun hu => k176 p10 hu
    let p12 := of_not_ne (fun hu => k32 hu p11 a3)
    let p13 := fun hu => k198 hu p12
    let p14 := of_not_ne (fun hu => k23 p13 hu a4)
    let p15 := fun hu => k202 p14 hu
    let p16 := fun hu => k123 hu p12
    let p17 := fun hu => k297 hu
    let p18 := of_not_ne (fun hu => k11 p16 p17 hu)
    let p19 := fun hu => k126 p18 hu
    k54 p2 p15 p19
  have k343 : c 43 ≠ 0 → c 15 ≠ 2 → c 2 ≠ 2 → c 29 ≠ 1 → c 25 ≠ 0 → c 46 ≠ 2 → c 44 ≠ 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k333 hu a4 a3 a1 a0 a5)
    let p1 := fun hu => k253 hu a9
    let p2 := of_not_ne (fun hu => k328 p0 hu a2 p1)
    let p3 := fun hu => k79 p2 hu
    let p4 := of_not_ne (fun hu => k37 p3 hu p1)
    let p5 := fun hu => k250 p4 hu
    let p6 := of_not_ne (fun hu => k56 hu p5 a6)
    let p7 := fun hu => k178 hu p6
    let p8 := fun hu => k182 hu a9
    let p9 := of_not_ne (fun hu => k20 p7 hu p8)
    let p10 := fun hu => k176 p9 hu
    let p11 := of_not_ne (fun hu => k32 hu p10 a7)
    let p12 := fun hu => k198 hu p11
    let p13 := of_not_ne (fun hu => k23 p12 hu a8)
    let p14 := fun hu => k202 p13 hu
    let p15 := fun hu => k123 hu p11
    let p16 := fun hu => k297 hu
    let p17 := of_not_ne (fun hu => k11 p15 p16 hu)
    let p18 := fun hu => k126 p17 hu
    k54 a0 p14 p18
  have k344 : c 25 = 1 → c 25 ≠ 0 → c 41 ≠ 0 → c 29 ≠ 0 → c 46 ≠ 2 → c 44 ≠ 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k247 a0 hu
    let p1 := of_not_ne (fun hu => k52 a2 p0 hu)
    let p2 := fun hu => k188 hu p1
    let p3 := fun hu => k241 a0 hu
    let p4 := of_not_ne (fun hu => k40 a3 p3 hu)
    let p5 := fun hu => k84 hu p4
    let p6 := of_not_ne (fun hu => k343 hu p2 p5 p3 a1 a4 a5 a6 a7 a8)
    let p7 := fun hu => k224 hu p6
    let p8 := fun hu => k299 hu
    let p9 := of_not_ne (fun hu => k29 p7 p8 hu)
    let p10 := fun hu => k221 p9 hu
    let p11 := of_not_ne (fun hu => k336 a0 hu p10)
    let p12 := fun hu => k73 hu p11
    let p13 := fun hu => k189 hu p6
    let p14 := of_not_ne (fun hu => k21 p13 hu p2)
    let p15 := fun hu => k86 hu p14
    let p16 := of_not_ne (fun hu => k338 p6 hu a4 a5 a6 p15 a7 a8)
    let p17 := fun hu => k77 hu p16
    k3 p12 p17 p5
  have k345 : c 23 = 0 → c 43 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k198 hu a0
    let p1 := of_not_ne (fun hu => k23 p0 hu a2)
    let p2 := fun hu => k202 p1 hu
    let p3 := fun hu => k123 hu a0
    let p4 := fun hu => k297 hu
    let p5 := of_not_ne (fun hu => k11 p3 p4 hu)
    let p6 := fun hu => k126 p5 hu
    k54 a1 p2 p6
  have k346 : c 15 ≠ 2 → c 15 ≠ 1 → c 46 ≠ 2 → c 44 ≠ 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 22 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k21 hu a1 a0)
    let p1 := fun hu => k189 p0 hu
    let p2 := fun hu => k345 hu p1 a5
    let p3 := of_not_ne (fun hu => k32 p2 hu a4)
    let p4 := fun hu => k176 hu p3
    let p5 := fun hu => k182 hu a7
    let p6 := of_not_ne (fun hu => k20 hu p4 p5)
    let p7 := fun hu => k178 p6 hu
    let p8 := fun hu => k253 hu a7
    let p9 := fun hu => k330 hu a0 p1 a2 p7 p8
    let p10 := of_not_ne (fun hu => k30 a6 hu p9)
    let p11 := of_not_ne (fun hu => k56 p7 hu a3)
    k230 p10 p11
  have k347 : c 25 = 2 → c 46 ≠ 2 → c 44 ≠ 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 22 ≠ 0 → c 3 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k342 hu a1 a2 a3 a4 a5 a6 a7
    let p1 := of_not_ne (fun hu => k59 hu p0 a1)
    let p2 := fun hu => k282 hu p1
    let p3 := fun hu => k248 a0 hu
    let p4 := of_not_ne (fun hu => k52 p2 hu p3)
    let p5 := fun hu => k187 hu p4
    let p6 := of_not_ne (fun hu => k346 hu p5 a1 a2 a3 a4 a5 a7)
    let p7 := fun hu => k87 hu p6
    let p8 := of_not_ne (fun hu => k5 a6 hu p7)
    let p9 := fun hu => k89 p8 hu
    let p10 := of_not_ne (fun hu => k23 hu p9 a4)
    let p11 := fun hu => k198 p10 hu
    let p12 := of_not_ne (fun hu => k32 p11 hu a3)
    let p13 := fun hu => k176 hu p12
    let p14 := fun hu => k182 hu a7
    let p15 := of_not_ne (fun hu => k20 hu p13 p14)
    let p16 := fun hu => k178 p15 hu
    let p17 := of_not_ne (fun hu => k56 p16 hu a2)
    let p18 := fun hu => k250 hu p17
    let p19 := fun hu => k253 hu a7
    let p20 := of_not_ne (fun hu => k37 hu p18 p19)
    let p21 := fun hu => k79 hu p20
    let p22 := fun hu => k258 hu p1
    let p23 := fun hu => k242 a0 hu
    let p24 := of_not_ne (fun hu => k40 p22 hu p23)
    let p25 := fun hu => k83 hu p24
    let p26 := fun hu => k230 hu p17
    let p27 := of_not_ne (fun hu => k30 a5 p26 hu)
    let p28 := fun hu => k78 hu p27
    k3 p21 p25 p28
  have k348 : c 23 = 1 → c 25 ≠ 2 → c 41 ≠ 0 → c 46 ≠ 2 → c 44 ≠ 2 → c 17 ≠ 2 → c 22 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k176 hu a0
    let p1 := fun hu => k182 hu a7
    let p2 := of_not_ne (fun hu => k20 hu p0 p1)
    let p3 := fun hu => k178 p2 hu
    let p4 := of_not_ne (fun hu => k56 p3 hu a4)
    let p5 := fun hu => k250 hu p4
    let p6 := fun hu => k253 hu a7
    let p7 := of_not_ne (fun hu => k37 hu p5 p6)
    let p8 := fun hu => k79 hu p7
    let p9 := fun hu => k230 hu p4
    let p10 := of_not_ne (fun hu => k30 a6 p9 hu)
    let p11 := fun hu => k78 hu p10
    let p12 := of_not_ne (fun hu => k326 p8 p11 a1 hu p6)
    let p13 := fun hu => k238 hu p12
    let p14 := fun hu => k33 a0 hu
    let p15 := fun hu => k199 hu a0
    let p16 := of_not_ne (fun hu => k23 hu p15 a5)
    let p17 := fun hu => k88 hu p16
    let p18 := fun hu => k342 hu a3 a4 p14 a5 a6 p17 a7
    let p19 := of_not_ne (fun hu => k59 hu p18 a3)
    let p20 := fun hu => k258 hu p19
    let p21 := fun hu => k344 hu p13 a2 p20 a3 a4 p14 a5 a7
    k35 p13 p21 a1
  have k349 : c 46 ≠ 2 → c 44 ≠ 2 → c 48 = 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 22 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k347 hu a0 a1 a3 a4 a5 a6 a2
    let p1 := fun hu => k342 hu a0 a1 a3 a4 a5 a6 a2
    let p2 := of_not_ne (fun hu => k59 hu p1 a0)
    let p3 := fun hu => k282 hu p2
    let p4 := fun hu => k348 hu p0 p3 a0 a1 a4 a5 a2
    let p5 := of_not_ne (fun hu => k32 hu p4 a3)
    let p6 := of_not_ne (fun hu => k345 p5 hu a4)
    let p7 := fun hu => k198 hu p5
    let p8 := of_not_ne (fun hu => k23 p7 hu a4)
    let p9 := fun hu => k89 hu p8
    let p10 := fun hu => k337 hu p6 a0 p9
    let p11 := fun hu => k258 hu p2
    let p12 := fun hu => k344 hu p10 p3 p11 a0 a1 a3 a4 a2
    k35 p10 p12 p0
  have k350 : c 47 = 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k286 hu a0
    let p1 := fun hu => k304 hu a0 a2
    let p2 := of_not_ne (fun hu => k53 hu p0 p1)
    let p3 := fun hu => k212 hu p2
    let p4 := fun hu => k216 hu a1
    let p5 := of_not_ne (fun hu => k26 p3 hu p4)
    let p6 := fun hu => k115 hu p5
    let p7 := of_not_ne (fun hu => k311 hu a0 a2)
    let p8 := fun hu => k152 hu p7
    let p9 := of_not_ne (fun hu => k341 hu p6 p8 a1 p4)
    let p10 := fun hu => k157 hu p9
    let p11 := of_not_ne (fun hu => k15 p10 p8 hu)
    let p12 := fun hu => k182 hu a1
    let p13 := fun hu => k317 p11 hu p6 p12
    let p14 := fun hu => k161 p11 hu
    let p15 := fun hu => k156 p11 hu
    let p16 := fun hu => k117 hu p9
    let p17 := of_not_ne (fun hu => k10 p16 p6 hu)
    let p18 := fun hu => k113 p17 hu
    let p19 := fun hu => k226 hu p9
    let p20 := fun hu => k91 hu p9
    k349 p13 p14 a1 p15 p18 p19 p20
  have k351 : c 3 = 0 → c 44 ≠ 2 → c 46 ≠ 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k94 a0 hu
    let p1 := of_not_ne (fun hu => k59 p0 hu a2)
    let p2 := fun hu => k233 hu p1
    let p3 := fun hu => k6 a0 hu
    let p4 := fun hu => k338 hu p2 a2 a1 a3 p3 a4 a5
    let p5 := fun hu => k345 hu p4 a4
    let p6 := fun hu => k88 a0 hu
    let p7 := of_not_ne (fun hu => k23 p6 hu a4)
    let p8 := fun hu => k199 p7 hu
    k32 p5 p8 a3
  have k352 : c 44 ≠ 2 → c 46 ≠ 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k351 hu a0 a1 a2 a3 a4
    let p1 := of_not_ne (fun hu => k349 a1 a0 a4 a2 a3 hu p0)
    let p2 := fun hu => k229 p1 hu
    let p3 := fun hu => k232 p1 hu
    let p4 := of_not_ne (fun hu => k59 p3 hu a1)
    let p5 := fun hu => k95 hu p4
    let p6 := fun hu => k226 p1 hu
    let p7 := fun hu => k253 hu a4
    let p8 := of_not_ne (fun hu => k334 hu a1 p2 p5 a3 p6 p7)
    let p9 := fun hu => k31 p1 hu
    k338 p8 p9 a1 a0 a2 p5 a3 a4
  have k353 : c 34 ≠ 1 → c 35 ≠ 2 → c 24 ≠ 2 → c 12 ≠ 1 → c 34 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k302 hu a3 a0 a5
    let p1 := of_not_ne (fun hu => k46 hu p0 a1)
    let p2 := fun hu => k142 hu p1
    let p3 := of_not_ne (fun hu => k45 a4 a0 hu)
    let p4 := fun hu => k141 hu p3
    let p5 := of_not_ne (fun hu => k13 p2 hu p4)
    let p6 := fun hu => k170 hu p3
    let p7 := of_not_ne (fun hu => k16 hu a3 p6)
    let p8 := fun hu => k165 p7 hu
    let p9 := of_not_ne (fun hu => k34 p8 hu a2)
    k137 p5 p9
  have k354 : c 22 = 0 → c 44 ≠ 0 → c 46 ≠ 2 → c 17 ≠ 2 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k350 hu a4 a5
    let p1 := fun hu => k290 hu a5
    let p2 := of_not_ne (fun hu => k60 hu p0 p1)
    let p3 := fun hu => k285 hu p2
    let p4 := fun hu => k232 a0 hu
    let p5 := of_not_ne (fun hu => k59 p4 hu a2)
    let p6 := fun hu => k95 hu p5
    let p7 := fun hu => k226 a0 hu
    let p8 := fun hu => k253 hu a4
    let p9 := of_not_ne (fun hu => k334 hu a2 a1 p6 a3 p7 p8)
    let p10 := fun hu => k201 hu p9
    let p11 := of_not_ne (fun hu => k23 p10 hu a3)
    let p12 := fun hu => k112 hu p11
    let p13 := fun hu => k216 hu a4
    let p14 := of_not_ne (fun hu => k341 p7 p12 hu a4 p13)
    let p15 := fun hu => k158 p14 hu
    let p16 := of_not_ne (fun hu => k49 p7 p15 hu)
    let p17 := fun hu => k119 hu p16
    let p18 := of_not_ne (fun hu => k10 hu p12 p17)
    let p19 := fun hu => k114 p18 hu
    let p20 := of_not_ne (fun hu => k26 p19 hu p13)
    let p21 := fun hu => k213 p20 hu
    let p22 := of_not_ne (fun hu => k53 p3 p21 hu)
    let p23 := fun hu => k280 hu p22
    let p24 := fun hu => k237 hu p22
    let p25 := fun hu => k152 p14 hu
    let p26 := fun hu => k275 hu p2
    let p27 := of_not_ne (fun hu => k353 hu p23 p24 p25 p26 a5)
    let p28 := fun hu => k140 hu p27
    let p29 := fun hu => k147 hu a5
    let p30 := of_not_ne (fun hu => k13 hu p28 p29)
    let p31 := fun hu => k142 p30 hu
    let p32 := of_not_ne (fun hu => k46 p31 hu p23)
    let p33 := fun hu => k131 hu p32
    let p34 := fun hu => k135 hu a5
    let p35 := of_not_ne (fun hu => k12 hu p33 p34)
    let p36 := fun hu => k127 p35 hu
    let p37 := fun hu => k195 hu p2
    let p38 := fun hu => k193 hu p32
    let p39 := of_not_ne (fun hu => k22 p37 p38 hu)
    let p40 := fun hu => k164 hu p39
    k16 p36 p25 p40
  have k355 : c 23 = 0 → c 41 ≠ 0 → c 29 ≠ 0 → c 3 ≠ 0 → c 2 ≠ 1 → c 46 ≠ 2 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k345 a0 hu a6)
    let p1 := fun hu => k198 hu a0
    let p2 := of_not_ne (fun hu => k23 p1 hu a6)
    let p3 := fun hu => k89 hu p2
    let p4 := fun hu => k337 hu p0 a5 p3
    let p5 := fun hu => k189 hu p0
    let p6 := of_not_ne (fun hu => k5 a3 p3 hu)
    let p7 := fun hu => k87 p6 hu
    let p8 := of_not_ne (fun hu => k21 p5 hu p7)
    let p9 := fun hu => k187 p8 hu
    let p10 := of_not_ne (fun hu => k52 a1 p9 hu)
    let p11 := fun hu => k248 hu p10
    let p12 := of_not_ne (fun hu => k35 p4 hu p11)
    let p13 := fun hu => k224 hu p0
    let p14 := fun hu => k299 hu
    let p15 := of_not_ne (fun hu => k29 p13 p14 hu)
    let p16 := fun hu => k221 p15 hu
    let p17 := of_not_ne (fun hu => k336 p12 hu p16)
    let p18 := fun hu => k73 hu p17
    let p19 := fun hu => k241 p12 hu
    let p20 := of_not_ne (fun hu => k40 a2 p19 hu)
    let p21 := fun hu => k84 hu p20
    k3 p18 a4 p21
  have k356 : c 12 = 2 → c 47 = 0 → c 9 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k285 hu a1
    let p1 := fun hu => k275 hu a1
    let p2 := fun hu => k170 a0 hu
    let p3 := of_not_ne (fun hu => k45 p1 hu p2)
    let p4 := fun hu => k140 hu p3
    let p5 := of_not_ne (fun hu => k13 hu p4 a2)
    let p6 := fun hu => k136 p5 hu
    let p7 := fun hu => k167 a0 hu
    let p8 := of_not_ne (fun hu => k34 p6 hu p7)
    let p9 := fun hu => k236 p8 hu
    let p10 := fun hu => k142 p5 hu
    let p11 := fun hu => k195 hu a1
    let p12 := fun hu => k164 a0 hu
    let p13 := of_not_ne (fun hu => k22 p11 hu p12)
    let p14 := fun hu => k193 p13 hu
    let p15 := of_not_ne (fun hu => k46 p10 p14 hu)
    let p16 := fun hu => k280 p15 hu
    k53 p0 p9 p16
  have k357 : c 12 = 1 → c 47 = 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k128 hu a0
    let p1 := fun hu => k135 hu a2
    let p2 := of_not_ne (fun hu => k12 hu p0 p1)
    let p3 := fun hu => k130 p2 hu
    let p4 := fun hu => k195 hu a1
    let p5 := fun hu => k163 a0 hu
    let p6 := of_not_ne (fun hu => k22 p4 p5 hu)
    let p7 := fun hu => k194 p6 hu
    let p8 := of_not_ne (fun hu => k46 p3 hu p7)
    let p9 := fun hu => k143 hu p8
    let p10 := fun hu => k147 hu a2
    let p11 := of_not_ne (fun hu => k13 hu p9 p10)
    let p12 := fun hu => k136 p11 hu
    let p13 := fun hu => k166 a0 hu
    let p14 := fun hu => k285 hu a1
    let p15 := fun hu => k279 p8 hu
    let p16 := of_not_ne (fun hu => k53 p14 p15 hu)
    let p17 := fun hu => k237 hu p16
    k34 p12 p13 p17
  have k358 : c 42 = 2 → c 35 ≠ 1 → c 24 ≠ 0 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k280 hu a0
    let p1 := of_not_ne (fun hu => k46 hu a1 p0)
    let p2 := fun hu => k142 hu p1
    let p3 := fun hu => k237 hu a0
    let p4 := of_not_ne (fun hu => k34 a2 hu p3)
    let p5 := fun hu => k137 hu p4
    k13 p2 p5 a3
  have k359 : c 46 ≠ 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k352 hu a0 a1 a2 a3)
    let p1 := fun hu => k57 hu p0
    let p2 := fun hu => k354 hu p1 a0 a2 a3 a4
    let p3 := fun hu => k231 hu p0
    let p4 := of_not_ne (fun hu => k30 p2 hu p3)
    let p5 := fun hu => k233 p4 hu
    let p6 := of_not_ne (fun hu => k59 hu p5 a0)
    let p7 := fun hu => k282 hu p6
    let p8 := fun hu => k258 hu p6
    let p9 := fun hu => k94 hu p6
    let p10 := fun hu => k77 hu p4
    let p11 := fun hu => k355 hu p7 p8 p9 p10 a0 a2
    let p12 := fun hu => k350 hu a3 a4
    let p13 := fun hu => k290 hu a4
    let p14 := of_not_ne (fun hu => k60 hu p12 p13)
    let p15 := fun hu => k357 hu p14 a4
    let p16 := fun hu => k147 hu a4
    let p17 := fun hu => k356 hu p14 p16
    let p18 := of_not_ne (fun hu => k16 hu p15 p17)
    let p19 := fun hu => k151 hu p18
    let p20 := fun hu => k161 hu p0
    let p21 := of_not_ne (fun hu => k15 p19 hu p20)
    let p22 := fun hu => k155 p21 hu
    k32 p11 p22 a1
  have k360 : c 3 = 1 → c 22 ≠ 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 11 ≠ 0 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k92 a0 hu
    let p1 := fun hu => k89 a0 hu
    let p2 := of_not_ne (fun hu => k23 hu p1 a3)
    let p3 := fun hu => k198 p2 hu
    let p4 := of_not_ne (fun hu => k32 p3 hu a2)
    let p5 := fun hu => k155 hu p4
    let p6 := of_not_ne (fun hu => k15 a4 p5 hu)
    let p7 := fun hu => k159 p6 hu
    let p8 := of_not_ne (fun hu => k49 hu p0 p7)
    let p9 := fun hu => k226 hu p8
    let p10 := fun hu => k176 hu p4
    let p11 := of_not_ne (fun hu => k20 hu p10 a5)
    let p12 := fun hu => k178 p11 hu
    let p13 := fun hu => k161 p6 hu
    let p14 := of_not_ne (fun hu => k56 p12 hu p13)
    let p15 := fun hu => k230 hu p14
    k30 p9 p15 a1
  have k361 : c 3 = 0 → c 17 ≠ 2 → c 6 ≠ 0 → c 48 = 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k91 a0 hu
    let p1 := fun hu => k88 a0 hu
    let p2 := of_not_ne (fun hu => k23 p1 hu a1)
    let p3 := fun hu => k112 hu p2
    let p4 := of_not_ne (fun hu => k341 p0 p3 hu a3 a4)
    let p5 := fun hu => k158 p4 hu
    let p6 := of_not_ne (fun hu => k10 a2 p3 hu)
    let p7 := fun hu => k119 p6 hu
    k49 p0 p5 p7
  have k362 : c 17 ≠ 2 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k350 hu a1 a2
    let p1 := fun hu => k290 hu a2
    let p2 := of_not_ne (fun hu => k60 hu p0 p1)
    let p3 := fun hu => k285 hu p2
    let p4 := fun hu => k357 hu p2 a2
    let p5 := fun hu => k147 hu a2
    let p6 := fun hu => k356 hu p2 p5
    let p7 := of_not_ne (fun hu => k16 hu p4 p6)
    let p8 := fun hu => k127 hu p7
    let p9 := fun hu => k135 hu a2
    let p10 := of_not_ne (fun hu => k12 p8 hu p9)
    let p11 := fun hu => k131 p10 hu
    let p12 := fun hu => k165 p7 hu
    let p13 := fun hu => k358 hu p11 p12 p5
    let p14 := of_not_ne (fun hu => k53 p3 hu p13)
    let p15 := fun hu => k213 hu p14
    let p16 := fun hu => k216 hu a1
    let p17 := of_not_ne (fun hu => k26 hu p15 p16)
    let p18 := fun hu => k114 hu p17
    let p19 := fun hu => k361 hu a0 p18 a1 p16
    let p20 := fun hu => k121 hu p17
    let p21 := fun hu => k297 hu
    let p22 := of_not_ne (fun hu => k11 p20 p21 hu)
    let p23 := fun hu => k124 p22 hu
    let p24 := of_not_ne (fun hu => k359 hu p23 a0 a1 a2)
    let p25 := fun hu => k234 hu p24
    let p26 := fun hu => k151 hu p7
    let p27 := fun hu => k182 hu a1
    let p28 := fun hu => k360 hu p25 p23 a0 p26 p27
    let p29 := fun hu => k96 hu p24
    k5 p19 p28 p29
  have k363 : c 48 = 2 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k350 hu a0 a1
    let p1 := fun hu => k290 hu a1
    let p2 := of_not_ne (fun hu => k60 hu p0 p1)
    let p3 := fun hu => k285 hu p2
    let p4 := fun hu => k357 hu p2 a1
    let p5 := fun hu => k147 hu a1
    let p6 := fun hu => k356 hu p2 p5
    let p7 := of_not_ne (fun hu => k16 hu p4 p6)
    let p8 := fun hu => k127 hu p7
    let p9 := fun hu => k135 hu a1
    let p10 := of_not_ne (fun hu => k12 p8 hu p9)
    let p11 := fun hu => k131 p10 hu
    let p12 := fun hu => k165 p7 hu
    let p13 := fun hu => k358 hu p11 p12 p5
    let p14 := of_not_ne (fun hu => k53 p3 hu p13)
    let p15 := fun hu => k213 hu p14
    let p16 := fun hu => k216 hu a0
    let p17 := of_not_ne (fun hu => k26 hu p15 p16)
    let p18 := fun hu => k114 hu p17
    let p19 := of_not_ne (fun hu => k362 hu a0 a1)
    let p20 := fun hu => k113 hu p19
    let p21 := of_not_ne (fun hu => k10 p18 hu p20)
    let p22 := fun hu => k118 p21 hu
    let p23 := fun hu => k151 hu p7
    let p24 := fun hu => k109 p21 hu
    let p25 := fun hu => k182 hu a0
    let p26 := of_not_ne (fun hu => k20 hu p24 p25)
    let p27 := fun hu => k175 p26 hu
    let p28 := fun hu => k200 p19 hu
    let p29 := of_not_ne (fun hu => k32 p27 hu p28)
    let p30 := fun hu => k155 hu p29
    let p31 := of_not_ne (fun hu => k15 p23 p30 hu)
    let p32 := fun hu => k159 p31 hu
    let p33 := of_not_ne (fun hu => k49 hu p22 p32)
    let p34 := fun hu => k91 hu p33
    let p35 := fun hu => k90 hu p19
    let p36 := of_not_ne (fun hu => k5 p34 hu p35)
    let p37 := fun hu => k95 p36 hu
    let p38 := fun hu => k226 hu p33
    let p39 := fun hu => k178 p26 hu
    let p40 := fun hu => k161 p31 hu
    let p41 := of_not_ne (fun hu => k56 p39 hu p40)
    let p42 := fun hu => k230 hu p41
    let p43 := of_not_ne (fun hu => k30 p38 p42 hu)
    let p44 := fun hu => k234 p43 hu
    let p45 := of_not_ne (fun hu => k59 hu p37 p44)
    let p46 := fun hu => k282 hu p45
    let p47 := fun hu => k250 hu p41
    let p48 := fun hu => k253 hu a0
    let p49 := of_not_ne (fun hu => k37 hu p47 p48)
    let p50 := fun hu => k79 hu p49
    let p51 := fun hu => k78 hu p43
    let p52 := of_not_ne (fun hu => k3 p50 hu p51)
    let p53 := fun hu => k83 p52 hu
    let p54 := fun hu => k332 hu p53 p50 p48
    let p55 := fun hu => k258 hu p45
    let p56 := of_not_ne (fun hu => k40 p55 p53 hu)
    let p57 := fun hu => k242 hu p56
    let p58 := of_not_ne (fun hu => k35 p54 hu p57)
    let p59 := fun hu => k247 p58 hu
    let p60 := fun hu => k328 hu p50 p51 p48
    let p61 := fun hu => k329 hu p60 p54 p53 p44
    let p62 := fun hu => k86 p36 hu
    let p63 := of_not_ne (fun hu => k21 p61 p62 hu)
    let p64 := fun hu => k188 p63 hu
    k52 p46 p59 p64
  have k364 : c 12 ≠ 1 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k311 a0 hu a1
    let p1 := fun hu => k290 hu a1
    let p2 := of_not_ne (fun hu => k60 hu p0 p1)
    let p3 := fun hu => k285 hu p2
    let p4 := fun hu => k300 hu
    let p5 := fun hu => k363 hu a1
    let p6 := of_not_ne (fun hu => k61 hu p4 p5)
    let p7 := fun hu => k215 hu p6
    let p8 := fun hu => k219 hu a1
    let p9 := of_not_ne (fun hu => k26 p7 hu p8)
    let p10 := fun hu => k213 p9 hu
    let p11 := of_not_ne (fun hu => k53 p3 p10 hu)
    let p12 := fun hu => k147 hu a1
    let p13 := fun hu => k356 hu p2 p12
    let p14 := of_not_ne (fun hu => k16 hu a0 p13)
    let p15 := fun hu => k127 hu p14
    let p16 := fun hu => k135 hu a1
    let p17 := of_not_ne (fun hu => k12 p15 hu p16)
    let p18 := fun hu => k131 p17 hu
    let p19 := fun hu => k165 p14 hu
    k358 p11 p18 p19 p12
  have k365 : c 3 = 1 → c 17 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k86 a0 hu
    let p1 := fun hu => k325 hu
    let p2 := fun hu => k300 hu
    let p3 := fun hu => k363 hu a2
    let p4 := of_not_ne (fun hu => k61 hu p2 p3)
    let p5 := fun hu => k252 hu p4
    let p6 := of_not_ne (fun hu => k364 hu a2)
    let p7 := fun hu => k152 hu p6
    let p8 := fun hu => k215 hu p4
    let p9 := fun hu => k219 hu a2
    let p10 := of_not_ne (fun hu => k26 p8 hu p9)
    let p11 := fun hu => k115 hu p10
    let p12 := fun hu => k113 hu a1
    let p13 := of_not_ne (fun hu => k10 hu p11 p12)
    let p14 := fun hu => k117 p13 hu
    let p15 := fun hu => k92 a0 hu
    let p16 := of_not_ne (fun hu => k49 p14 p15 hu)
    let p17 := fun hu => k159 hu p16
    let p18 := of_not_ne (fun hu => k15 hu p7 p17)
    let p19 := fun hu => k160 p18 hu
    let p20 := fun hu => k154 p18 hu
    let p21 := of_not_ne (fun hu => k314 a1 p20 p11 hu)
    let p22 := fun hu => k180 p21 hu
    let p23 := of_not_ne (fun hu => k56 p19 hu p22)
    let p24 := fun hu => k250 hu p23
    let p25 := of_not_ne (fun hu => k37 p5 p24 hu)
    let p26 := fun hu => k104 hu p25
    let p27 := of_not_ne (fun hu => k9 hu p1 p26)
    let p28 := fun hu => k101 p27 hu
    let p29 := fun hu => k230 hu p23
    let p30 := fun hu => k228 hu p16
    let p31 := of_not_ne (fun hu => k30 hu p29 p30)
    let p32 := fun hu => k76 hu p31
    let p33 := fun hu => k81 hu p25
    let p34 := of_not_ne (fun hu => k3 p32 hu p33)
    let p35 := fun hu => k74 p34 hu
    let p36 := of_not_ne (fun hu => k24 p28 p35 hu)
    let p37 := fun hu => k206 p36 hu
    let p38 := fun hu => k83 p34 hu
    let p39 := fun hu => k232 p31 hu
    let p40 := fun hu => k95 a0 hu
    let p41 := of_not_ne (fun hu => k59 p39 p40 hu)
    let p42 := fun hu => k260 hu p41
    let p43 := of_not_ne (fun hu => k40 hu p38 p42)
    let p44 := fun hu => k240 hu p43
    let p45 := of_not_ne (fun hu => k35 p44 hu p37)
    let p46 := fun hu => k247 p45 hu
    let p47 := fun hu => k340 hu p37 p28 p46
    let p48 := of_not_ne (fun hu => k21 hu p0 p47)
    let p49 := fun hu => k284 hu p41
    let p50 := of_not_ne (fun hu => k52 hu p46 p49)
    k186 p48 p50
  have k366 : c 44 = 1 → c 46 = 2 → c 15 ≠ 0 → c 43 ≠ 2 → c 26 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k299 hu
    let p1 := fun hu => k230 hu a0
    let p2 := fun hu => k234 hu a1
    let p3 := of_not_ne (fun hu => k30 hu p1 p2)
    let p4 := fun hu => k76 hu p3
    let p5 := fun hu => k250 hu a0
    let p6 := of_not_ne (fun hu => k37 a4 p5 hu)
    let p7 := fun hu => k81 hu p6
    let p8 := of_not_ne (fun hu => k3 p4 hu p7)
    let p9 := fun hu => k83 p8 hu
    let p10 := fun hu => k260 hu a1
    let p11 := of_not_ne (fun hu => k40 hu p9 p10)
    let p12 := fun hu => k240 hu p11
    let p13 := fun hu => k325 hu
    let p14 := fun hu => k104 hu p6
    let p15 := of_not_ne (fun hu => k9 hu p13 p14)
    let p16 := fun hu => k101 p15 hu
    let p17 := fun hu => k74 p8 hu
    let p18 := of_not_ne (fun hu => k24 p16 p17 hu)
    let p19 := fun hu => k206 p18 hu
    let p20 := of_not_ne (fun hu => k35 p12 hu p19)
    let p21 := of_not_ne (fun hu => k336 p20 p16 hu)
    let p22 := fun hu => k221 hu p21
    let p23 := of_not_ne (fun hu => k29 hu p0 p22)
    let p24 := fun hu => k247 p20 hu
    let p25 := fun hu => k340 hu p19 p16 p24
    let p26 := of_not_ne (fun hu => k21 a2 hu p25)
    let p27 := fun hu => k190 p26 hu
    let p28 := of_not_ne (fun hu => k54 hu p27 a3)
    k224 p23 p28
  have k367 : c 44 = 2 → c 17 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k364 hu a2)
    let p1 := fun hu => k152 hu p0
    let p2 := fun hu => k161 hu a0
    let p3 := of_not_ne (fun hu => k15 hu p1 p2)
    let p4 := fun hu => k154 p3 hu
    let p5 := fun hu => k300 hu
    let p6 := fun hu => k363 hu a2
    let p7 := of_not_ne (fun hu => k61 hu p5 p6)
    let p8 := fun hu => k181 hu p7
    let p9 := fun hu => k180 hu a0
    let p10 := of_not_ne (fun hu => k20 p8 hu p9)
    let p11 := fun hu => k109 hu p10
    k314 a1 p4 p11 p9
  have k368 : c 46 = 2 → c 17 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k365 hu a1 a2
    let p1 := fun hu => k90 hu a1
    let p2 := of_not_ne (fun hu => k5 hu p0 p1)
    let p3 := fun hu => k91 p2 hu
    let p4 := fun hu => k85 p2 hu
    let p5 := fun hu => k203 a1 hu
    let p6 := fun hu => k300 hu
    let p7 := fun hu => k363 hu a2
    let p8 := of_not_ne (fun hu => k61 hu p6 p7)
    let p9 := fun hu => k252 hu p8
    let p10 := fun hu => k366 hu a0 p4 p5 p9
    let p11 := fun hu => k367 hu a1 a2
    let p12 := of_not_ne (fun hu => k56 hu p10 p11)
    let p13 := fun hu => k229 hu p12
    let p14 := fun hu => k234 hu a0
    let p15 := of_not_ne (fun hu => k30 p13 hu p14)
    let p16 := fun hu => k227 p15 hu
    let p17 := fun hu => k160 hu p12
    let p18 := of_not_ne (fun hu => k364 hu a2)
    let p19 := fun hu => k152 hu p18
    let p20 := of_not_ne (fun hu => k15 p17 p19 hu)
    let p21 := fun hu => k159 p20 hu
    k49 p3 p16 p21
  have k369 : c 29 = 0 → c 2 ≠ 2 → c 41 ≠ 1 → c 15 ≠ 0 → c 43 ≠ 2 → c 26 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k325 hu
    let p1 := fun hu => k82 hu a0
    let p2 := of_not_ne (fun hu => k3 p1 hu a1)
    let p3 := fun hu => k80 p2 hu
    let p4 := of_not_ne (fun hu => k37 a5 p3 hu)
    let p5 := fun hu => k104 hu p4
    let p6 := of_not_ne (fun hu => k9 hu p0 p5)
    let p7 := fun hu => k101 p6 hu
    let p8 := fun hu => k74 p2 hu
    let p9 := of_not_ne (fun hu => k24 p7 p8 hu)
    let p10 := fun hu => k206 p9 hu
    let p11 := fun hu => k340 hu p10 p7 a2
    let p12 := of_not_ne (fun hu => k21 a3 hu p11)
    let p13 := fun hu => k190 p12 hu
    let p14 := of_not_ne (fun hu => k54 hu p13 a4)
    let p15 := fun hu => k224 hu p14
    let p16 := fun hu => k299 hu
    let p17 := fun hu => k240 hu a0
    let p18 := of_not_ne (fun hu => k35 p17 hu p10)
    let p19 := of_not_ne (fun hu => k336 p18 p7 hu)
    let p20 := fun hu => k221 hu p19
    k29 p15 p16 p20
  have k370 : c 18 ≠ 0 → c 25 ≠ 2 → c 41 ≠ 1 → c 46 ≠ 2 → c 15 ≠ 0 → c 3 ≠ 1 → c 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k340 hu a1 a0 a2
    let p1 := of_not_ne (fun hu => k21 a4 hu p0)
    let p2 := fun hu => k190 p1 hu
    let p3 := of_not_ne (fun hu => k54 hu p2 a6)
    let p4 := fun hu => k337 hu p3 a3 a5
    let p5 := of_not_ne (fun hu => k35 p4 hu a1)
    let p6 := fun hu => k224 hu p3
    let p7 := fun hu => k299 hu
    let p8 := of_not_ne (fun hu => k29 p6 p7 hu)
    let p9 := fun hu => k221 p8 hu
    k336 p5 a0 p9
  have k371 : c 2 ≠ 2 → c 41 ≠ 1 → c 29 ≠ 1 → c 46 ≠ 2 → c 15 ≠ 0 → c 3 ≠ 1 → c 43 ≠ 2 → c 26 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k369 hu a0 a1 a4 a6 a7
    let p1 := of_not_ne (fun hu => k40 p0 a2 hu)
    let p2 := fun hu => k242 hu p1
    let p3 := of_not_ne (fun hu => k370 hu p2 a1 a3 a4 a5 a6)
    let p4 := fun hu => k73 hu p3
    let p5 := of_not_ne (fun hu => k3 p4 hu a0)
    let p6 := fun hu => k80 p5 hu
    let p7 := fun hu => k101 hu p3
    let p8 := fun hu => k325 hu
    let p9 := of_not_ne (fun hu => k9 p7 p8 hu)
    let p10 := fun hu => k104 p9 hu
    k37 a7 p6 p10
  have k372 : c 17 = 2 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k365 hu a0 a1
    let p1 := fun hu => k90 hu a0
    let p2 := of_not_ne (fun hu => k5 hu p0 p1)
    let p3 := fun hu => k94 p2 hu
    let p4 := fun hu => k368 hu a0 a1
    let p5 := of_not_ne (fun hu => k59 p3 hu p4)
    let p6 := fun hu => k233 hu p5
    let p7 := fun hu => k283 hu p5
    let p8 := fun hu => k259 hu p5
    let p9 := fun hu => k85 p2 hu
    let p10 := fun hu => k203 a0 hu
    let p11 := fun hu => k300 hu
    let p12 := fun hu => k363 hu a1
    let p13 := of_not_ne (fun hu => k61 hu p11 p12)
    let p14 := fun hu => k252 hu p13
    let p15 := of_not_ne (fun hu => k371 hu p7 p8 p4 p9 p0 p10 p14)
    let p16 := fun hu => k78 p15 hu
    let p17 := of_not_ne (fun hu => k30 hu p6 p16)
    let p18 := fun hu => k229 p17 hu
    let p19 := fun hu => k81 p15 hu
    let p20 := of_not_ne (fun hu => k37 p14 hu p19)
    let p21 := fun hu => k250 p20 hu
    let p22 := fun hu => k367 hu a0 a1
    k56 p18 p21 p22
  have k373 : c 2 = 2 → c 22 ≠ 1 → c 44 ≠ 2 → c 26 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k78 a0 hu
    let p1 := of_not_ne (fun hu => k30 hu a1 p0)
    let p2 := fun hu => k229 p1 hu
    let p3 := fun hu => k81 a0 hu
    let p4 := of_not_ne (fun hu => k37 a3 hu p3)
    let p5 := fun hu => k250 p4 hu
    k56 p2 p5 a2
  have k374 : c 46 ≠ 2 → c 41 ≠ 1 → c 2 ≠ 2 → c 46 ≠ 0 → c 3 ≠ 1 → c 43 ≠ 2 → c 15 ≠ 0 → c 26 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k59 a3 hu a0)
    let p1 := fun hu => k259 hu p0
    k371 a2 a1 p1 a0 a6 a4 a5 a7
  have k375 : c 46 = 2 → c 22 ≠ 1 → c 44 ≠ 2 → c 43 ≠ 2 → c 15 ≠ 0 → c 26 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k234 hu a0
    let p1 := of_not_ne (fun hu => k30 hu a1 p0)
    let p2 := fun hu => k366 hu a0 a4 a3 a5
    let p3 := of_not_ne (fun hu => k56 hu p2 a2)
    k229 p1 p3
  have k376 : c 3 = 0 → c 43 ≠ 2 → c 15 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k91 a0 hu
    let p1 := fun hu => k88 a0 hu
    let p2 := fun hu => k372 hu a3
    let p3 := of_not_ne (fun hu => k23 p1 hu p2)
    let p4 := fun hu => k199 p3 hu
    let p5 := fun hu => k202 p3 hu
    let p6 := of_not_ne (fun hu => k54 hu p5 a1)
    let p7 := fun hu => k125 hu p6
    let p8 := fun hu => k297 hu
    let p9 := of_not_ne (fun hu => k11 p7 p8 hu)
    let p10 := fun hu => k124 p9 hu
    let p11 := of_not_ne (fun hu => k32 hu p4 p10)
    let p12 := fun hu => k154 hu p11
    let p13 := of_not_ne (fun hu => k364 hu a3)
    let p14 := fun hu => k152 hu p13
    let p15 := of_not_ne (fun hu => k15 p12 p14 hu)
    let p16 := fun hu => k159 p15 hu
    let p17 := of_not_ne (fun hu => k49 p0 hu p16)
    let p18 := fun hu => k227 hu p17
    let p19 := fun hu => k161 p15 hu
    let p20 := fun hu => k300 hu
    let p21 := fun hu => k363 hu a3
    let p22 := of_not_ne (fun hu => k61 hu p20 p21)
    let p23 := fun hu => k252 hu p22
    let p24 := fun hu => k373 hu p18 p19 p23
    let p25 := fun hu => k94 a0 hu
    let p26 := fun hu => k375 hu p18 p19 a1 a2 p23
    let p27 := of_not_ne (fun hu => k59 p25 hu p26)
    let p28 := fun hu => k283 hu p27
    let p29 := fun hu => k259 hu p27
    let p30 := fun hu => k6 a0 hu
    k371 p24 p28 p29 p26 a2 p30 a1 p23
  have k377 : c 3 = 1 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k89 a0 hu
    let p1 := fun hu => k372 hu a1
    let p2 := of_not_ne (fun hu => k23 hu p0 p1)
    let p3 := fun hu => k198 p2 hu
    let p4 := fun hu => k300 hu
    let p5 := fun hu => k363 hu a1
    let p6 := of_not_ne (fun hu => k61 hu p4 p5)
    let p7 := fun hu => k181 hu p6
    let p8 := fun hu => k111 hu p2
    let p9 := fun hu => k215 hu p6
    let p10 := fun hu => k219 hu a1
    let p11 := of_not_ne (fun hu => k26 p9 hu p10)
    let p12 := fun hu => k115 hu p11
    let p13 := of_not_ne (fun hu => k10 p8 p12 hu)
    let p14 := fun hu => k110 p13 hu
    let p15 := of_not_ne (fun hu => k20 p7 hu p14)
    let p16 := fun hu => k176 p15 hu
    let p17 := of_not_ne (fun hu => k305 a0 hu p12 p1)
    let p18 := fun hu => k157 hu p17
    let p19 := of_not_ne (fun hu => k364 hu a1)
    let p20 := fun hu => k152 hu p19
    let p21 := of_not_ne (fun hu => k15 p18 p20 hu)
    let p22 := fun hu => k156 p21 hu
    k32 p3 p16 p22
  have k378 : c 2 ≠ 2 → c 43 ≠ 2 → c 15 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k376 hu a1 a2 a3
    let p1 := fun hu => k377 hu a3
    let p2 := of_not_ne (fun hu => k5 p0 p1 hu)
    let p3 := fun hu => k87 p2 hu
    let p4 := of_not_ne (fun hu => k21 a2 hu p3)
    let p5 := fun hu => k190 p4 hu
    let p6 := of_not_ne (fun hu => k54 hu p5 a1)
    let p7 := fun hu => k96 p2 hu
    let p8 := fun hu => k337 hu p6 p7 p1
    let p9 := fun hu => k187 p4 hu
    let p10 := fun hu => k300 hu
    let p11 := fun hu => k363 hu a3
    let p12 := of_not_ne (fun hu => k61 hu p10 p11)
    let p13 := fun hu => k252 hu p12
    let p14 := of_not_ne (fun hu => k371 a0 p9 hu p7 a2 p1 a1 p13)
    let p15 := fun hu => k241 hu p14
    let p16 := of_not_ne (fun hu => k35 p8 p15 hu)
    let p17 := of_not_ne (fun hu => k374 p7 p9 a0 hu p1 a1 a2 p13)
    let p18 := fun hu => k282 hu p17
    let p19 := of_not_ne (fun hu => k52 p18 p9 hu)
    k248 p16 p19
  have k379 : c 43 ≠ 2 → c 15 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k376 hu a0 a1 a2
    let p1 := fun hu => k377 hu a2
    let p2 := of_not_ne (fun hu => k5 p0 p1 hu)
    let p3 := fun hu => k87 p2 hu
    let p4 := of_not_ne (fun hu => k21 a1 hu p3)
    let p5 := fun hu => k190 p4 hu
    let p6 := of_not_ne (fun hu => k54 hu p5 a0)
    let p7 := fun hu => k201 hu p6
    let p8 := fun hu => k372 hu a2
    let p9 := of_not_ne (fun hu => k23 p7 hu p8)
    let p10 := fun hu => k199 p9 hu
    let p11 := fun hu => k125 hu p6
    let p12 := fun hu => k297 hu
    let p13 := of_not_ne (fun hu => k11 p11 p12 hu)
    let p14 := fun hu => k124 p13 hu
    let p15 := of_not_ne (fun hu => k32 hu p10 p14)
    let p16 := of_not_ne (fun hu => k378 hu a0 a1 a2)
    let p17 := fun hu => k154 hu p15
    let p18 := of_not_ne (fun hu => k364 hu a2)
    let p19 := fun hu => k152 hu p18
    let p20 := of_not_ne (fun hu => k15 p17 p19 hu)
    let p21 := fun hu => k161 p20 hu
    let p22 := fun hu => k300 hu
    let p23 := fun hu => k363 hu a2
    let p24 := of_not_ne (fun hu => k61 hu p22 p23)
    let p25 := fun hu => k252 hu p24
    let p26 := of_not_ne (fun hu => k373 p16 hu p21 p25)
    let p27 := fun hu => k233 p26 hu
    let p28 := fun hu => k96 p2 hu
    let p29 := of_not_ne (fun hu => k59 hu p27 p28)
    let p30 := fun hu => k282 hu p29
    let p31 := fun hu => k258 hu p29
    let p32 := fun hu => k4 hu p16
    k355 p15 p30 p31 p0 p32 p28 p8
  have k380 : c 38 = 0 → c 23 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k300 hu
    let p1 := fun hu => k363 hu a2
    let p2 := of_not_ne (fun hu => k61 hu p0 p1)
    let p3 := fun hu => k181 hu p2
    let p4 := fun hu => k157 hu a0
    let p5 := of_not_ne (fun hu => k364 hu a2)
    let p6 := fun hu => k152 hu p5
    let p7 := of_not_ne (fun hu => k15 p4 p6 hu)
    let p8 := fun hu => k156 p7 hu
    let p9 := of_not_ne (fun hu => k32 a1 hu p8)
    let p10 := fun hu => k176 hu p9
    let p11 := fun hu => k117 hu a0
    let p12 := fun hu => k215 hu p2
    let p13 := fun hu => k219 hu a2
    let p14 := of_not_ne (fun hu => k26 p12 hu p13)
    let p15 := fun hu => k115 hu p14
    let p16 := of_not_ne (fun hu => k10 p11 p15 hu)
    let p17 := fun hu => k110 p16 hu
    k20 p3 p10 p17
  have k381 : c 23 = 1 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k199 hu a0
    let p1 := fun hu => k372 hu a1
    let p2 := of_not_ne (fun hu => k23 hu p0 p1)
    let p3 := fun hu => k111 hu p2
    let p4 := fun hu => k300 hu
    let p5 := fun hu => k363 hu a1
    let p6 := of_not_ne (fun hu => k61 hu p4 p5)
    let p7 := fun hu => k215 hu p6
    let p8 := fun hu => k219 hu a1
    let p9 := of_not_ne (fun hu => k26 p7 hu p8)
    let p10 := fun hu => k115 hu p9
    let p11 := fun hu => k181 hu p6
    let p12 := fun hu => k176 hu a0
    let p13 := of_not_ne (fun hu => k20 p11 p12 hu)
    let p14 := fun hu => k110 hu p13
    k10 p3 p10 p14
  have k382 : c 43 = 2 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k55 hu a0
    let p1 := fun hu => k203 hu a0
    let p2 := fun hu => k345 hu p0 p1
    let p3 := fun hu => k380 hu p2 a1
    let p4 := fun hu => k325 hu
    let p5 := of_not_ne (fun hu => k364 hu a1)
    let p6 := fun hu => k152 hu p5
    let p7 := fun hu => k381 hu a1
    let p8 := of_not_ne (fun hu => k32 p2 p7 hu)
    let p9 := fun hu => k156 hu p8
    let p10 := of_not_ne (fun hu => k15 hu p6 p9)
    let p11 := fun hu => k160 p10 hu
    let p12 := fun hu => k300 hu
    let p13 := fun hu => k363 hu a1
    let p14 := of_not_ne (fun hu => k61 hu p12 p13)
    let p15 := fun hu => k181 hu p14
    let p16 := fun hu => k177 hu p8
    let p17 := of_not_ne (fun hu => k20 p15 hu p16)
    let p18 := fun hu => k179 p17 hu
    let p19 := of_not_ne (fun hu => k56 p11 p18 hu)
    let p20 := fun hu => k251 hu p19
    let p21 := fun hu => k219 hu a1
    let p22 := fun hu => k313 a0 p3 p4 hu p20 p21
    let p23 := fun hu => k377 hu a1
    k334 p0 p22 p11 p23 p1 p3 p20
  have k383 : c 49 = 2 → False := fun a0 =>
    let p0 := fun hu => k382 hu a0
    let p1 := of_not_ne (fun hu => k379 p0 hu a0)
    let p2 := fun hu => k189 p1 hu
    let p3 := fun hu => k85 hu p1
    let p4 := fun hu => k377 hu a0
    let p5 := of_not_ne (fun hu => k5 p3 p4 hu)
    let p6 := fun hu => k96 p5 hu
    let p7 := of_not_ne (fun hu => k364 hu a0)
    let p8 := fun hu => k152 hu p7
    let p9 := fun hu => k372 hu a0
    let p10 := fun hu => k345 hu p2 p9
    let p11 := fun hu => k381 hu a0
    let p12 := of_not_ne (fun hu => k32 p10 p11 hu)
    let p13 := fun hu => k156 hu p12
    let p14 := of_not_ne (fun hu => k15 hu p8 p13)
    let p15 := fun hu => k160 p14 hu
    let p16 := fun hu => k380 hu p10 a0
    let p17 := of_not_ne (fun hu => k334 p2 p6 p15 p4 p9 p16 hu)
    let p18 := fun hu => k300 hu
    let p19 := fun hu => k363 hu a0
    let p20 := of_not_ne (fun hu => k61 hu p18 p19)
    let p21 := fun hu => k181 hu p20
    let p22 := fun hu => k177 hu p12
    let p23 := of_not_ne (fun hu => k20 p21 hu p22)
    let p24 := fun hu => k179 p23 hu
    let p25 := of_not_ne (fun hu => k56 p15 p24 hu)
    k251 p17 p25
  have k384 : c 26 ≠ 2 → c 38 ≠ 0 → c 44 ≠ 0 → c 3 ≠ 1 → c 17 ≠ 2 → c 43 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k334 a5 hu a2 a3 a4 a1 a0)
    let p1 := fun hu => k96 hu p0
    let p2 := of_not_ne (fun hu => k5 hu a3 p1)
    let p3 := fun hu => k85 p2 hu
    let p4 := fun hu => k88 p2 hu
    let p5 := of_not_ne (fun hu => k23 p4 hu a4)
    let p6 := fun hu => k202 p5 hu
    let p7 := of_not_ne (fun hu => k54 a5 p6 hu)
    let p8 := fun hu => k191 hu p7
    let p9 := of_not_ne (fun hu => k21 p3 hu p8)
    let p10 := fun hu => k187 p9 hu
    let p11 := fun hu => k284 hu p0
    let p12 := of_not_ne (fun hu => k52 hu p10 p11)
    let p13 := fun hu => k246 hu p12
    let p14 := of_not_ne (fun hu => k331 p9 hu a5)
    let p15 := fun hu => k245 hu p14
    let p16 := of_not_ne (fun hu => k35 p13 hu p15)
    let p17 := fun hu => k299 hu
    let p18 := fun hu => k225 hu p7
    let p19 := of_not_ne (fun hu => k29 hu p17 p18)
    let p20 := fun hu => k220 p19 hu
    let p21 := fun hu => k325 hu
    let p22 := fun hu => k312 hu p15 p20 p21 a0
    let p23 := fun hu => k260 hu p0
    let p24 := of_not_ne (fun hu => k40 p22 hu p23)
    k241 p16 p24
  have k385 : c 11 = 0 → c 14 = 1 → c 43 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k157 a0 hu
    let p1 := fun hu => k160 a0 hu
    let p2 := fun hu => k109 hu a1
    let p3 := fun hu => k305 hu p0 p2 a3
    let p4 := of_not_ne (fun hu => k384 hu p0 p1 p3 a3 a2)
    let p5 := fun hu => k179 a1 hu
    let p6 := of_not_ne (fun hu => k56 p1 p5 hu)
    k251 p4 p6
  have k386 : c 44 ≠ 0 → c 3 ≠ 1 → c 38 ≠ 0 → c 44 ≠ 1 → c 43 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k56 a0 a3 hu)
    let p1 := fun hu => k251 hu p0
    k384 p1 a2 a0 a1 a5 a4
  have k387 : c 38 ≠ 0 → c 38 ≠ 1 → c 44 ≠ 1 → c 6 ≠ 1 → c 43 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k305 hu a0 a3 a5
    let p1 := of_not_ne (fun hu => k49 a0 a1 hu)
    let p2 := fun hu => k93 hu p1
    let p3 := of_not_ne (fun hu => k5 hu p0 p2)
    let p4 := fun hu => k85 p3 hu
    let p5 := fun hu => k88 p3 hu
    let p6 := of_not_ne (fun hu => k23 p5 hu a5)
    let p7 := fun hu => k202 p6 hu
    let p8 := of_not_ne (fun hu => k54 a4 p7 hu)
    let p9 := fun hu => k191 hu p8
    let p10 := of_not_ne (fun hu => k21 p4 hu p9)
    let p11 := fun hu => k187 p10 hu
    let p12 := fun hu => k94 p3 hu
    let p13 := of_not_ne (fun hu => k386 hu p0 a0 a2 a4 a5)
    let p14 := fun hu => k229 hu p13
    let p15 := fun hu => k228 hu p1
    let p16 := of_not_ne (fun hu => k30 p14 hu p15)
    let p17 := fun hu => k233 p16 hu
    let p18 := of_not_ne (fun hu => k59 p12 p17 hu)
    let p19 := fun hu => k284 hu p18
    let p20 := of_not_ne (fun hu => k52 hu p11 p19)
    let p21 := fun hu => k246 hu p20
    let p22 := of_not_ne (fun hu => k331 p10 hu a4)
    let p23 := fun hu => k245 hu p22
    let p24 := of_not_ne (fun hu => k35 p21 hu p23)
    let p25 := fun hu => k241 p24 hu
    let p26 := fun hu => k260 hu p18
    let p27 := of_not_ne (fun hu => k40 hu p25 p26)
    let p28 := fun hu => k82 hu p27
    let p29 := fun hu => k77 hu p16
    let p30 := of_not_ne (fun hu => k3 p28 p29 hu)
    let p31 := fun hu => k299 hu
    let p32 := fun hu => k225 hu p8
    let p33 := of_not_ne (fun hu => k29 hu p31 p32)
    let p34 := fun hu => k220 p33 hu
    let p35 := fun hu => k325 hu
    let p36 := of_not_ne (fun hu => k312 p27 p23 p34 p35 hu)
    k81 p30 p36
  have k388 : c 42 = 0 → c 35 ≠ 1 → c 24 ≠ 2 → c 9 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k235 hu a0
    let p1 := of_not_ne (fun hu => k34 p0 hu a2)
    let p2 := fun hu => k137 hu p1
    let p3 := fun hu => k278 hu a0
    let p4 := of_not_ne (fun hu => k46 p3 a1 hu)
    let p5 := fun hu => k144 hu p4
    k13 a3 p2 p5
  have k389 : c 12 = 2 → c 20 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k218 a1 hu
    let p1 := fun hu => k18 hu a0
    let p2 := fun hu => k364 p1 hu
    let p3 := of_not_ne (fun hu => k62 hu p0 p2)
    let p4 := fun hu => k133 hu p3
    let p5 := fun hu => k129 hu a0
    let p6 := of_not_ne (fun hu => k12 p4 hu p5)
    let p7 := fun hu => k131 p6 hu
    let p8 := fun hu => k167 a0 hu
    let p9 := fun hu => k145 hu p3
    let p10 := fun hu => k388 hu p7 p8 p9
    let p11 := fun hu => k213 a1 hu
    let p12 := of_not_ne (fun hu => k53 p10 p11 hu)
    let p13 := fun hu => k280 hu p12
    let p14 := of_not_ne (fun hu => k46 hu p7 p13)
    let p15 := fun hu => k192 hu p14
    let p16 := fun hu => k288 hu p3
    let p17 := fun hu => k287 p12 hu
    let p18 := of_not_ne (fun hu => k60 p16 hu p17)
    let p19 := fun hu => k196 hu p18
    let p20 := fun hu => k164 a0 hu
    k22 p15 p19 p20
  have k390 : c 42 = 2 → c 34 ≠ 0 → c 24 ≠ 0 → c 47 ≠ 0 → c 9 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k237 hu a0
    let p1 := of_not_ne (fun hu => k34 a2 hu p0)
    let p2 := fun hu => k137 hu p1
    let p3 := of_not_ne (fun hu => k13 a4 p2 hu)
    let p4 := fun hu => k287 a0 hu
    let p5 := of_not_ne (fun hu => k60 a3 hu p4)
    let p6 := fun hu => k276 hu p5
    let p7 := of_not_ne (fun hu => k45 a1 p6 hu)
    k141 p3 p7
  have k391 : c 24 ≠ 2 → c 42 = 0 → c 34 ≠ 0 → c 24 ≠ 0 → c 16 ≠ 0 → c 47 ≠ 0 → c 9 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k34 a3 hu a0)
    let p1 := fun hu => k137 hu p0
    let p2 := of_not_ne (fun hu => k13 a6 p1 hu)
    let p3 := fun hu => k141 p2 hu
    let p4 := of_not_ne (fun hu => k45 a2 hu p3)
    let p5 := fun hu => k276 p4 hu
    let p6 := of_not_ne (fun hu => k388 a1 hu a0 a6)
    let p7 := fun hu => k193 hu p6
    let p8 := of_not_ne (fun hu => k22 a4 p7 hu)
    let p9 := fun hu => k197 p8 hu
    k60 a5 p5 p9
  have k392 : c 14 = 1 → c 23 = 2 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k297 hu
    let p1 := fun hu => k124 hu a1
    let p2 := of_not_ne (fun hu => k11 hu p0 p1)
    let p3 := fun hu => k125 p2 hu
    let p4 := fun hu => k385 hu a0 p3 a2
    let p5 := fun hu => k156 hu a1
    let p6 := of_not_ne (fun hu => k15 p4 hu p5)
    let p7 := fun hu => k152 p6 hu
    let p8 := fun hu => k121 p2 hu
    let p9 := fun hu => k158 p6 hu
    let p10 := fun hu => k179 a0 hu
    let p11 := fun hu => k109 hu a0
    let p12 := of_not_ne (fun hu => k387 hu p9 p10 p11 p3 a2)
    let p13 := fun hu => k117 hu p12
    let p14 := of_not_ne (fun hu => k10 p13 p11 hu)
    let p15 := fun hu => k116 p14 hu
    let p16 := of_not_ne (fun hu => k26 p8 hu p15)
    let p17 := fun hu => k389 hu p16
    let p18 := of_not_ne (fun hu => k16 hu p7 p17)
    let p19 := fun hu => k162 p18 hu
    let p20 := fun hu => k213 p16 hu
    let p21 := fun hu => k168 p18 hu
    let p22 := fun hu => k165 p18 hu
    let p23 := fun hu => k218 p16 hu
    let p24 := fun hu => k383 hu
    let p25 := of_not_ne (fun hu => k62 hu p23 p24)
    let p26 := fun hu => k288 hu p25
    let p27 := fun hu => k145 hu p25
    let p28 := fun hu => k390 hu p21 p22 p26 p27
    let p29 := of_not_ne (fun hu => k53 hu p20 p28)
    let p30 := fun hu => k278 hu p29
    let p31 := of_not_ne (fun hu => k391 hu p29 p21 p22 p19 p26 p27)
    let p32 := fun hu => k138 hu p31
    let p33 := of_not_ne (fun hu => k13 p27 hu p32)
    let p34 := fun hu => k143 p33 hu
    let p35 := of_not_ne (fun hu => k46 p30 p34 hu)
    let p36 := fun hu => k194 hu p35
    let p37 := of_not_ne (fun hu => k22 p19 hu p36)
    let p38 := fun hu => k140 p33 hu
    let p39 := of_not_ne (fun hu => k45 p21 p38 hu)
    let p40 := fun hu => k277 p39 hu
    let p41 := of_not_ne (fun hu => k60 p26 hu p40)
    k196 p37 p41
  have k393 : c 9 = 1 → c 35 ≠ 0 → c 20 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k146 a0 hu
    let p1 := fun hu => k383 hu
    let p2 := of_not_ne (fun hu => k62 hu p0 p1)
    let p3 := fun hu => k288 hu p2
    let p4 := fun hu => k133 hu p2
    let p5 := fun hu => k143 a0 hu
    let p6 := of_not_ne (fun hu => k46 a1 p5 hu)
    let p7 := fun hu => k132 hu p6
    let p8 := of_not_ne (fun hu => k12 p4 hu p7)
    let p9 := fun hu => k128 p8 hu
    let p10 := fun hu => k389 hu a2
    let p11 := of_not_ne (fun hu => k16 hu p9 p10)
    let p12 := fun hu => k162 p11 hu
    let p13 := fun hu => k194 hu p6
    let p14 := of_not_ne (fun hu => k22 p12 hu p13)
    let p15 := fun hu => k196 p14 hu
    let p16 := fun hu => k168 p11 hu
    let p17 := fun hu => k140 a0 hu
    let p18 := of_not_ne (fun hu => k45 p16 p17 hu)
    let p19 := fun hu => k277 p18 hu
    k60 p3 p15 p19
  have k394 : c 42 = 0 → c 20 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k218 a1 hu
    let p1 := fun hu => k383 hu
    let p2 := of_not_ne (fun hu => k62 hu p0 p1)
    let p3 := fun hu => k145 hu p2
    let p4 := fun hu => k278 hu a0
    let p5 := fun hu => k393 hu p4 a1
    let p6 := of_not_ne (fun hu => k13 p3 p5 hu)
    let p7 := fun hu => k138 p6 hu
    let p8 := fun hu => k235 hu a0
    let p9 := of_not_ne (fun hu => k34 p8 hu p7)
    let p10 := fun hu => k166 hu p9
    let p11 := fun hu => k389 hu a1
    let p12 := of_not_ne (fun hu => k16 hu p10 p11)
    let p13 := fun hu => k168 p12 hu
    let p14 := fun hu => k162 p12 hu
    let p15 := fun hu => k285 a0 hu
    k391 p7 a0 p13 p8 p14 p15 p3
  have k395 : c 12 = 0 → c 20 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k394 hu a1
    let p1 := fun hu => k213 a1 hu
    let p2 := of_not_ne (fun hu => k53 p0 p1 hu)
    let p3 := fun hu => k168 a0 hu
    let p4 := fun hu => k165 a0 hu
    let p5 := fun hu => k218 a1 hu
    let p6 := fun hu => k17 a0 hu
    let p7 := fun hu => k364 p6 hu
    let p8 := of_not_ne (fun hu => k62 hu p5 p7)
    let p9 := fun hu => k288 hu p8
    let p10 := fun hu => k145 hu p8
    k390 p2 p3 p4 p9 p10
  have k396 : c 23 = 2 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k297 hu
    let p1 := fun hu => k124 hu a0
    let p2 := of_not_ne (fun hu => k11 hu p0 p1)
    let p3 := fun hu => k121 p2 hu
    let p4 := fun hu => k392 hu a0 a1
    let p5 := fun hu => k177 hu a0
    let p6 := of_not_ne (fun hu => k20 hu p4 p5)
    let p7 := fun hu => k181 p6 hu
    let p8 := fun hu => k300 hu
    let p9 := of_not_ne (fun hu => k61 p7 p8 hu)
    let p10 := fun hu => k216 hu p9
    let p11 := of_not_ne (fun hu => k26 p3 hu p10)
    let p12 := fun hu => k395 hu p11
    let p13 := fun hu => k389 hu p11
    let p14 := of_not_ne (fun hu => k16 p12 hu p13)
    let p15 := fun hu => k152 hu p14
    let p16 := fun hu => k156 hu a0
    let p17 := of_not_ne (fun hu => k15 hu p15 p16)
    let p18 := fun hu => k115 hu p11
    let p19 := of_not_ne (fun hu => k341 hu p18 p15 p9 p10)
    k157 p17 p19
  have k397 : c 6 ≠ 1 → c 20 ≠ 2 → c 23 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k155 hu a2
    let p1 := fun hu => k176 hu a2
    let p2 := fun hu => k199 hu a2
    let p3 := of_not_ne (fun hu => k23 hu p2 a3)
    let p4 := fun hu => k111 hu p3
    let p5 := of_not_ne (fun hu => k10 p4 a0 hu)
    let p6 := fun hu => k110 p5 hu
    let p7 := of_not_ne (fun hu => k20 hu p1 p6)
    let p8 := fun hu => k181 p7 hu
    let p9 := fun hu => k300 hu
    let p10 := of_not_ne (fun hu => k61 p8 p9 hu)
    let p11 := of_not_ne (fun hu => k341 hu a0 p0 p10 a1)
    let p12 := fun hu => k157 hu p11
    let p13 := of_not_ne (fun hu => k15 p12 p0 hu)
    let p14 := fun hu => k161 p13 hu
    let p15 := fun hu => k317 p13 hu a0 p6
    let p16 := fun hu => k33 a2 hu
    k352 p14 p15 p16 a3 p10
  have k398 : c 38 = 0 → c 44 ≠ 0 → c 48 = 2 → c 11 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k91 hu a0
    let p1 := fun hu => k157 hu a0
    let p2 := of_not_ne (fun hu => k15 p1 a3 hu)
    let p3 := fun hu => k161 p2 hu
    let p4 := fun hu => k396 hu a4
    let p5 := of_not_ne (fun hu => k352 p3 hu p4 a4 a2)
    let p6 := fun hu => k234 hu p5
    let p7 := fun hu => k182 hu a2
    let p8 := fun hu => k360 hu p6 p4 a4 p1 p7
    let p9 := fun hu => k96 hu p5
    k5 p0 p8 p9
  have k399 : c 9 = 2 → c 12 = 1 → c 20 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k163 a1 hu
    let p1 := fun hu => k169 a1 hu
    let p2 := fun hu => k141 a0 hu
    let p3 := of_not_ne (fun hu => k45 hu p1 p2)
    let p4 := fun hu => k275 p3 hu
    let p5 := fun hu => k217 a2 hu
    let p6 := fun hu => k147 a0 hu
    let p7 := of_not_ne (fun hu => k62 p5 hu p6)
    let p8 := fun hu => k289 hu p7
    let p9 := of_not_ne (fun hu => k60 p4 p8 hu)
    let p10 := fun hu => k197 hu p9
    let p11 := of_not_ne (fun hu => k22 hu p0 p10)
    let p12 := fun hu => k192 p11 hu
    let p13 := fun hu => k212 a2 hu
    let p14 := fun hu => k287 hu p9
    let p15 := of_not_ne (fun hu => k53 p13 hu p14)
    let p16 := fun hu => k279 hu p15
    let p17 := fun hu => k144 a0 hu
    k46 p12 p16 p17
  have k400 : c 12 = 1 → c 20 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k217 a1 hu
    let p1 := fun hu => k383 hu
    let p2 := of_not_ne (fun hu => k62 p0 hu p1)
    let p3 := fun hu => k289 hu p2
    let p4 := fun hu => k146 hu p2
    let p5 := fun hu => k399 hu a0 a1
    let p6 := of_not_ne (fun hu => k13 hu p4 p5)
    let p7 := fun hu => k139 p6 hu
    let p8 := fun hu => k169 a0 hu
    let p9 := of_not_ne (fun hu => k45 p7 p8 hu)
    let p10 := fun hu => k277 p9 hu
    let p11 := of_not_ne (fun hu => k60 hu p3 p10)
    let p12 := fun hu => k195 hu p11
    let p13 := fun hu => k163 a0 hu
    let p14 := of_not_ne (fun hu => k22 p12 p13 hu)
    let p15 := fun hu => k142 p6 hu
    let p16 := fun hu => k212 a1 hu
    let p17 := fun hu => k136 p6 hu
    let p18 := fun hu => k166 a0 hu
    let p19 := of_not_ne (fun hu => k34 p17 p18 hu)
    let p20 := fun hu => k237 p19 hu
    let p21 := of_not_ne (fun hu => k53 p16 hu p20)
    let p22 := fun hu => k279 hu p21
    let p23 := of_not_ne (fun hu => k46 p15 p22 hu)
    k194 p14 p23
  have k401 : c 9 = 0 → c 12 = 2 → c 47 ≠ 1 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k136 a0 hu
    let p1 := fun hu => k167 a1 hu
    let p2 := of_not_ne (fun hu => k34 p0 hu p1)
    let p3 := fun hu => k236 p2 hu
    let p4 := fun hu => k14 a0 hu
    let p5 := fun hu => k356 a1 hu p4
    let p6 := of_not_ne (fun hu => k60 p5 a2 hu)
    let p7 := fun hu => k287 hu p6
    k53 a3 p3 p7
  have k402 : c 20 = 0 → c 12 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k217 a0 hu
    let p1 := fun hu => k383 hu
    let p2 := of_not_ne (fun hu => k62 p0 hu p1)
    let p3 := fun hu => k134 hu p2
    let p4 := fun hu => k400 hu a0
    let p5 := of_not_ne (fun hu => k16 a1 p4 hu)
    let p6 := fun hu => k129 hu p5
    let p7 := of_not_ne (fun hu => k12 hu p3 p6)
    let p8 := fun hu => k130 p7 hu
    let p9 := fun hu => k289 hu p2
    let p10 := fun hu => k212 a0 hu
    let p11 := fun hu => k401 hu p5 p9 p10
    let p12 := fun hu => k146 hu p2
    let p13 := of_not_ne (fun hu => k13 p11 p12 hu)
    let p14 := fun hu => k144 p13 hu
    let p15 := of_not_ne (fun hu => k46 p8 hu p14)
    let p16 := fun hu => k193 hu p15
    let p17 := fun hu => k164 p5 hu
    let p18 := of_not_ne (fun hu => k22 hu p16 p17)
    let p19 := fun hu => k195 p18 hu
    let p20 := fun hu => k279 p15 hu
    let p21 := of_not_ne (fun hu => k53 p10 p20 hu)
    let p22 := fun hu => k287 p21 hu
    k60 p19 p9 p22
  have k403 : c 12 = 2 → c 20 ≠ 0 → c 6 ≠ 0 → c 3 ≠ 0 → c 14 ≠ 1 → c 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k153 hu a0
    let p1 := of_not_ne (fun hu => k15 hu a5 p0)
    let p2 := fun hu => k157 p1 hu
    let p3 := fun hu => k389 a0 hu
    let p4 := of_not_ne (fun hu => k26 a1 p3 hu)
    let p5 := fun hu => k116 hu p4
    let p6 := of_not_ne (fun hu => k10 a2 hu p5)
    let p7 := fun hu => k118 p6 hu
    let p8 := of_not_ne (fun hu => k49 p2 p7 hu)
    let p9 := fun hu => k93 hu p8
    let p10 := of_not_ne (fun hu => k5 a3 hu p9)
    let p11 := fun hu => k86 p10 hu
    let p12 := fun hu => k325 hu
    let p13 := fun hu => k300 hu
    let p14 := fun hu => k216 p4 hu
    let p15 := of_not_ne (fun hu => k61 hu p13 p14)
    let p16 := fun hu => k252 hu p15
    let p17 := fun hu => k160 p1 hu
    let p18 := fun hu => k181 hu p15
    let p19 := of_not_ne (fun hu => k20 p18 a4 hu)
    let p20 := fun hu => k180 p19 hu
    let p21 := of_not_ne (fun hu => k56 p17 hu p20)
    let p22 := fun hu => k250 hu p21
    let p23 := of_not_ne (fun hu => k37 p16 p22 hu)
    let p24 := fun hu => k104 hu p23
    let p25 := of_not_ne (fun hu => k9 hu p12 p24)
    let p26 := fun hu => k101 p25 hu
    let p27 := fun hu => k230 hu p21
    let p28 := fun hu => k228 hu p8
    let p29 := of_not_ne (fun hu => k30 hu p27 p28)
    let p30 := fun hu => k76 hu p29
    let p31 := fun hu => k373 hu p27 p20 p16
    let p32 := of_not_ne (fun hu => k3 p30 hu p31)
    let p33 := fun hu => k74 p32 hu
    let p34 := of_not_ne (fun hu => k24 p26 p33 hu)
    let p35 := fun hu => k206 p34 hu
    let p36 := fun hu => k83 p32 hu
    let p37 := fun hu => k232 p29 hu
    let p38 := fun hu => k95 p10 hu
    let p39 := of_not_ne (fun hu => k59 p37 p38 hu)
    let p40 := fun hu => k260 hu p39
    let p41 := of_not_ne (fun hu => k40 hu p36 p40)
    let p42 := fun hu => k240 hu p41
    let p43 := of_not_ne (fun hu => k35 p42 hu p35)
    let p44 := fun hu => k247 p43 hu
    let p45 := fun hu => k340 hu p35 p26 p44
    let p46 := of_not_ne (fun hu => k21 hu p11 p45)
    let p47 := fun hu => k284 hu p39
    let p48 := of_not_ne (fun hu => k52 hu p44 p47)
    k186 p46 p48
  have k404 : c 38 = 2 → c 44 ≠ 2 → c 26 ≠ 0 → c 3 ≠ 0 → c 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k93 hu a0
    let p1 := of_not_ne (fun hu => k5 a3 hu p0)
    let p2 := fun hu => k86 p1 hu
    let p3 := fun hu => k325 hu
    let p4 := fun hu => k159 hu a0
    let p5 := of_not_ne (fun hu => k15 hu a4 p4)
    let p6 := fun hu => k160 p5 hu
    let p7 := of_not_ne (fun hu => k56 p6 hu a1)
    let p8 := fun hu => k250 hu p7
    let p9 := of_not_ne (fun hu => k37 a2 p8 hu)
    let p10 := fun hu => k104 hu p9
    let p11 := of_not_ne (fun hu => k9 hu p3 p10)
    let p12 := fun hu => k101 p11 hu
    let p13 := fun hu => k230 hu p7
    let p14 := fun hu => k228 hu a0
    let p15 := of_not_ne (fun hu => k30 hu p13 p14)
    let p16 := fun hu => k76 hu p15
    let p17 := fun hu => k373 hu p13 a1 a2
    let p18 := of_not_ne (fun hu => k3 p16 hu p17)
    let p19 := fun hu => k74 p18 hu
    let p20 := of_not_ne (fun hu => k24 p12 p19 hu)
    let p21 := fun hu => k206 p20 hu
    let p22 := fun hu => k83 p18 hu
    let p23 := fun hu => k232 p15 hu
    let p24 := fun hu => k95 p1 hu
    let p25 := of_not_ne (fun hu => k59 p23 p24 hu)
    let p26 := fun hu => k260 hu p25
    let p27 := of_not_ne (fun hu => k40 hu p22 p26)
    let p28 := fun hu => k240 hu p27
    let p29 := of_not_ne (fun hu => k35 p28 hu p21)
    let p30 := fun hu => k247 p29 hu
    let p31 := fun hu => k340 hu p21 p12 p30
    let p32 := of_not_ne (fun hu => k21 hu p2 p31)
    let p33 := fun hu => k284 hu p25
    let p34 := of_not_ne (fun hu => k52 hu p30 p33)
    k186 p32 p34
  have k405 : c 9 = 2 → c 47 ≠ 0 → c 42 ≠ 2 → c 12 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k166 a3 hu
    let p1 := fun hu => k138 a0 hu
    let p2 := of_not_ne (fun hu => k34 hu p0 p1)
    let p3 := fun hu => k235 p2 hu
    let p4 := of_not_ne (fun hu => k53 p3 hu a2)
    let p5 := fun hu => k279 hu p4
    let p6 := fun hu => k144 a0 hu
    let p7 := of_not_ne (fun hu => k46 hu p5 p6)
    let p8 := fun hu => k192 hu p7
    let p9 := fun hu => k163 a3 hu
    let p10 := fun hu => k286 p4 hu
    let p11 := of_not_ne (fun hu => k60 a1 p10 hu)
    let p12 := fun hu => k197 hu p11
    k22 p8 p9 p12
  have k406 : c 47 ≠ 0 → c 9 ≠ 0 → c 42 ≠ 2 → c 12 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k405 hu a0 a2 a3
    let p1 := of_not_ne (fun hu => k13 a1 hu p0)
    let p2 := fun hu => k143 p1 hu
    let p3 := fun hu => k146 p1 hu
    let p4 := fun hu => k383 hu
    let p5 := of_not_ne (fun hu => k62 hu p3 p4)
    let p6 := fun hu => k133 hu p5
    let p7 := fun hu => k128 hu a3
    let p8 := of_not_ne (fun hu => k12 p6 p7 hu)
    let p9 := fun hu => k132 p8 hu
    let p10 := of_not_ne (fun hu => k46 hu p2 p9)
    let p11 := fun hu => k278 p10 hu
    let p12 := of_not_ne (fun hu => k53 p11 hu a2)
    let p13 := fun hu => k286 p12 hu
    let p14 := fun hu => k192 hu p10
    let p15 := fun hu => k163 a3 hu
    let p16 := of_not_ne (fun hu => k22 p14 p15 hu)
    let p17 := fun hu => k197 p16 hu
    k60 a0 p13 p17
  have k407 : c 9 ≠ 0 → c 42 ≠ 2 → c 12 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k406 hu a0 a1 a2)
    let p1 := fun hu => k288 p0 hu
    let p2 := fun hu => k383 hu
    let p3 := of_not_ne (fun hu => k62 p1 hu p2)
    let p4 := fun hu => k146 hu p3
    let p5 := fun hu => k275 hu p0
    let p6 := fun hu => k169 a2 hu
    let p7 := of_not_ne (fun hu => k45 p5 p6 hu)
    let p8 := fun hu => k141 hu p7
    k13 a0 p4 p8
  have k408 : c 42 ≠ 2 → c 12 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k407 hu a0 a1)
    let p1 := fun hu => k142 p0 hu
    let p2 := fun hu => k145 p0 hu
    let p3 := fun hu => k383 hu
    let p4 := of_not_ne (fun hu => k62 p2 hu p3)
    let p5 := fun hu => k289 hu p4
    let p6 := fun hu => k139 p0 hu
    let p7 := fun hu => k169 a1 hu
    let p8 := of_not_ne (fun hu => k45 p6 p7 hu)
    let p9 := fun hu => k277 p8 hu
    let p10 := of_not_ne (fun hu => k60 hu p5 p9)
    let p11 := fun hu => k285 hu p10
    let p12 := of_not_ne (fun hu => k53 p11 hu a0)
    let p13 := fun hu => k279 hu p12
    let p14 := fun hu => k195 hu p10
    let p15 := fun hu => k163 a1 hu
    let p16 := of_not_ne (fun hu => k22 p14 p15 hu)
    let p17 := fun hu => k194 p16 hu
    k46 p1 p13 p17
  have k409 : c 12 ≠ 0 → c 23 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k402 hu a0
    let p1 := fun hu => k199 hu a1
    let p2 := of_not_ne (fun hu => k23 hu p1 a2)
    let p3 := fun hu => k111 hu p2
    let p4 := fun hu => k88 hu p2
    let p5 := fun hu => k176 hu a1
    let p6 := fun hu => k155 hu a1
    let p7 := fun hu => k403 hu p0 p3 p4 p5 p6
    let p8 := of_not_ne (fun hu => k16 a0 hu p7)
    let p9 := of_not_ne (fun hu => k408 hu p8)
    let p10 := fun hu => k214 hu p9
    let p11 := of_not_ne (fun hu => k397 hu p10 a1 a2)
    let p12 := of_not_ne (fun hu => k26 p0 hu p10)
    k115 p11 p12
  have k410 : c 20 ≠ 2 → c 23 = 1 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k176 hu a1
    let p1 := of_not_ne (fun hu => k397 hu a0 a1 a2)
    let p2 := fun hu => k115 p1 hu
    let p3 := of_not_ne (fun hu => k26 hu p2 a0)
    let p4 := fun hu => k215 p3 hu
    let p5 := fun hu => k300 hu
    let p6 := of_not_ne (fun hu => k61 p4 p5 hu)
    let p7 := fun hu => k182 hu p6
    let p8 := of_not_ne (fun hu => k20 hu p0 p7)
    let p9 := fun hu => k118 p1 hu
    let p10 := of_not_ne (fun hu => k409 hu a1 a2)
    let p11 := fun hu => k151 hu p10
    let p12 := fun hu => k155 hu a1
    let p13 := of_not_ne (fun hu => k15 p11 p12 hu)
    let p14 := fun hu => k159 p13 hu
    let p15 := of_not_ne (fun hu => k49 hu p9 p14)
    let p16 := of_not_ne (fun hu => k398 p15 hu p6 p12 a2)
    k178 p8 p16
  have k411 : c 47 = 0 → c 42 ≠ 2 → c 24 ≠ 0 → c 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k288 a0 hu
    let p1 := fun hu => k383 hu
    let p2 := of_not_ne (fun hu => k62 p0 hu p1)
    let p3 := fun hu => k146 hu p2
    let p4 := fun hu => k285 hu a0
    let p5 := of_not_ne (fun hu => k53 p4 hu a1)
    let p6 := fun hu => k236 hu p5
    let p7 := of_not_ne (fun hu => k34 a2 p6 hu)
    let p8 := fun hu => k138 hu p7
    let p9 := of_not_ne (fun hu => k13 hu p3 p8)
    let p10 := fun hu => k279 hu p5
    let p11 := fun hu => k134 hu p2
    let p12 := of_not_ne (fun hu => k12 a3 p11 hu)
    let p13 := fun hu => k132 p12 hu
    let p14 := of_not_ne (fun hu => k46 hu p10 p13)
    k142 p9 p14
  have k412 : c 9 = 0 → c 47 ≠ 0 → c 16 ≠ 0 → c 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k145 a0 hu
    let p1 := fun hu => k383 hu
    let p2 := of_not_ne (fun hu => k62 p0 hu p1)
    let p3 := fun hu => k289 hu p2
    let p4 := of_not_ne (fun hu => k60 a1 p3 hu)
    let p5 := fun hu => k197 hu p4
    let p6 := of_not_ne (fun hu => k22 a2 hu p5)
    let p7 := fun hu => k142 a0 hu
    let p8 := fun hu => k134 hu p2
    let p9 := of_not_ne (fun hu => k12 a3 p8 hu)
    let p10 := fun hu => k132 p9 hu
    let p11 := of_not_ne (fun hu => k46 p7 hu p10)
    k193 p6 p11
  have k413 : c 24 ≠ 2 → c 9 ≠ 0 → c 47 ≠ 0 → c 42 ≠ 2 → c 34 ≠ 0 → c 24 ≠ 0 → c 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k391 a0 hu a4 a5 a6 a2 a1
    let p1 := of_not_ne (fun hu => k34 a5 hu a0)
    let p2 := fun hu => k236 p1 hu
    k53 p0 p2 a3
  have k414 : c 9 ≠ 0 → c 16 ≠ 0 → c 47 ≠ 0 → c 42 ≠ 2 → c 34 ≠ 0 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k413 hu a0 a2 a3 a4 a5 a1)
    let p1 := fun hu => k138 hu p0
    let p2 := of_not_ne (fun hu => k13 a0 hu p1)
    let p3 := fun hu => k140 p2 hu
    let p4 := of_not_ne (fun hu => k45 a4 p3 hu)
    let p5 := fun hu => k277 p4 hu
    let p6 := of_not_ne (fun hu => k60 a2 hu p5)
    let p7 := fun hu => k286 hu p6
    let p8 := of_not_ne (fun hu => k53 hu p7 a3)
    let p9 := fun hu => k278 hu p8
    let p10 := fun hu => k143 p2 hu
    let p11 := fun hu => k196 hu p6
    let p12 := of_not_ne (fun hu => k22 a1 p11 hu)
    let p13 := fun hu => k194 p12 hu
    k46 p9 p10 p13
  have k415 : c 23 = 1 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k410 hu a0 a1)
    let p1 := fun hu => k214 p0 hu
    let p2 := of_not_ne (fun hu => k409 hu a0 a1)
    let p3 := fun hu => k165 p2 hu
    let p4 := fun hu => k127 hu p2
    let p5 := fun hu => k411 hu p1 p3 p4
    let p6 := fun hu => k162 p2 hu
    let p7 := fun hu => k412 hu p5 p6 p4
    let p8 := fun hu => k168 p2 hu
    k414 p7 p6 p5 p1 p8 p3
  have k416 : c 12 ≠ 0 → c 12 ≠ 1 → c 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k402 hu a0
    let p1 := of_not_ne (fun hu => k16 a0 a1 hu)
    let p2 := fun hu => k389 p1 hu
    k26 p0 p2 a2
  have k417 : c 20 = 0 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k27 a0 hu
    let p1 := fun hu => k410 p0 hu a1
    let p2 := fun hu => k396 hu a1
    let p3 := of_not_ne (fun hu => k32 hu p1 p2)
    let p4 := of_not_ne (fun hu => k402 a0 hu)
    let p5 := fun hu => k151 hu p4
    let p6 := fun hu => k114 hu a0
    let p7 := fun hu => k215 a0 hu
    let p8 := fun hu => k300 hu
    let p9 := of_not_ne (fun hu => k61 p7 p8 hu)
    let p10 := fun hu => k361 hu a1 p6 p9 p0
    let p11 := fun hu => k198 hu p3
    let p12 := of_not_ne (fun hu => k23 p11 hu a1)
    let p13 := fun hu => k89 hu p12
    let p14 := of_not_ne (fun hu => k5 p10 p13 hu)
    let p15 := fun hu => k96 p14 hu
    let p16 := of_not_ne (fun hu => k352 hu p15 p2 a1 p9)
    let p17 := fun hu => k161 hu p16
    let p18 := of_not_ne (fun hu => k15 p5 hu p17)
    let p19 := fun hu => k158 p18 hu
    let p20 := fun hu => k93 p14 hu
    let p21 := of_not_ne (fun hu => k49 hu p19 p20)
    let p22 := fun hu => k226 hu p21
    let p23 := fun hu => k231 hu p16
    let p24 := of_not_ne (fun hu => k30 p22 hu p23)
    let p25 := fun hu => k233 p24 hu
    let p26 := of_not_ne (fun hu => k59 hu p25 p15)
    let p27 := fun hu => k282 hu p26
    let p28 := fun hu => k258 hu p26
    let p29 := fun hu => k77 hu p24
    k355 p3 p27 p28 p10 p29 p15 a1
  have k418 : c 22 = 1 → c 3 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k415 hu a2
    let p1 := fun hu => k396 hu a2
    let p2 := of_not_ne (fun hu => k32 hu p0 p1)
    let p3 := fun hu => k233 a0 hu
    let p4 := fun hu => k198 hu p2
    let p5 := of_not_ne (fun hu => k23 p4 hu a2)
    let p6 := fun hu => k89 hu p5
    let p7 := of_not_ne (fun hu => k5 a1 p6 hu)
    let p8 := fun hu => k96 p7 hu
    let p9 := of_not_ne (fun hu => k59 hu p3 p8)
    let p10 := fun hu => k282 hu p9
    let p11 := fun hu => k258 hu p9
    let p12 := fun hu => k77 hu a0
    k355 p2 p10 p11 a1 p12 p8 a2
  have k419 : c 3 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k415 hu a1
    let p1 := fun hu => k396 hu a1
    let p2 := of_not_ne (fun hu => k32 hu p0 p1)
    let p3 := fun hu => k198 hu p2
    let p4 := of_not_ne (fun hu => k23 p3 hu a1)
    let p5 := fun hu => k89 hu p4
    let p6 := of_not_ne (fun hu => k5 a0 p5 hu)
    let p7 := fun hu => k96 p6 hu
    let p8 := of_not_ne (fun hu => k345 p2 hu a1)
    let p9 := fun hu => k189 hu p8
    let p10 := fun hu => k87 p6 hu
    let p11 := of_not_ne (fun hu => k21 p9 hu p10)
    let p12 := fun hu => k187 p11 hu
    let p13 := fun hu => k418 hu a0 a1
    let p14 := fun hu => k154 hu p2
    let p15 := fun hu => k417 hu a1
    let p16 := fun hu => k123 hu p2
    let p17 := fun hu => k297 hu
    let p18 := of_not_ne (fun hu => k11 p16 p17 hu)
    let p19 := fun hu => k122 p18 hu
    let p20 := of_not_ne (fun hu => k26 p15 hu p19)
    let p21 := fun hu => k395 hu p20
    let p22 := of_not_ne (fun hu => k416 p21 hu p19)
    let p23 := fun hu => k152 hu p22
    let p24 := of_not_ne (fun hu => k15 p14 p23 hu)
    let p25 := fun hu => k161 p24 hu
    let p26 := fun hu => k300 hu
    let p27 := fun hu => k352 p25 p7 p1 a1 hu
    let p28 := of_not_ne (fun hu => k61 hu p26 p27)
    let p29 := fun hu => k252 hu p28
    let p30 := fun hu => k373 hu p13 p25 p29
    let p31 := fun hu => k55 p8 hu
    let p32 := of_not_ne (fun hu => k374 p7 p12 p30 hu p5 p31 p9 p29)
    let p33 := fun hu => k282 hu p32
    let p34 := fun hu => k258 hu p32
    let p35 := of_not_ne (fun hu => k355 p2 p33 p34 a0 hu p7 a1)
    let p36 := of_not_ne (fun hu => k371 p30 p12 hu p7 p9 p5 p31 p29)
    k83 p35 p36
  have k420 : c 2 ≠ 2 → c 26 ≠ 0 → c 15 ≠ 0 → c 46 ≠ 2 → c 3 ≠ 1 → c 43 ≠ 2 → c 46 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k59 a6 hu a3)
    let p1 := fun hu => k283 hu p0
    let p2 := fun hu => k259 hu p0
    k371 a0 p1 p2 a3 a2 a4 a5 a1
  have k421 : c 17 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k419 hu a0)
    let p1 := fun hu => k91 p0 hu
    let p2 := fun hu => k415 hu a0
    let p3 := fun hu => k396 hu a0
    let p4 := of_not_ne (fun hu => k32 hu p2 p3)
    let p5 := fun hu => k154 hu p4
    let p6 := fun hu => k417 hu a0
    let p7 := fun hu => k123 hu p4
    let p8 := fun hu => k297 hu
    let p9 := of_not_ne (fun hu => k11 p7 p8 hu)
    let p10 := fun hu => k122 p9 hu
    let p11 := of_not_ne (fun hu => k26 p6 hu p10)
    let p12 := fun hu => k395 hu p11
    let p13 := of_not_ne (fun hu => k416 p12 hu p10)
    let p14 := fun hu => k152 hu p13
    let p15 := of_not_ne (fun hu => k15 p5 p14 hu)
    let p16 := fun hu => k159 p15 hu
    let p17 := of_not_ne (fun hu => k49 p1 hu p16)
    let p18 := fun hu => k227 hu p17
    let p19 := fun hu => k161 p15 hu
    let p20 := fun hu => k300 hu
    let p21 := fun hu => k88 p0 hu
    let p22 := of_not_ne (fun hu => k23 p21 hu a0)
    let p23 := fun hu => k112 hu p22
    let p24 := fun hu => k341 p1 p23 p14 hu p10
    let p25 := of_not_ne (fun hu => k61 hu p20 p24)
    let p26 := fun hu => k252 hu p25
    let p27 := fun hu => k373 hu p18 p19 p26
    let p28 := fun hu => k85 p0 hu
    let p29 := of_not_ne (fun hu => k345 p4 hu a0)
    let p30 := fun hu => k55 p29 hu
    let p31 := fun hu => k375 hu p18 p19 p30 p28 p26
    let p32 := fun hu => k6 p0 hu
    let p33 := fun hu => k94 p0 hu
    k420 p27 p26 p28 p31 p32 p30 p33
  have k422 : c 3 = 2 → False := fun a0 =>
    let p0 := fun hu => k7 hu a0
    let p1 := fun hu => k90 a0 hu
    k419 p0 p1
  have k423 : c 6 = 2 → False := fun a0 =>
    let p0 := fun hu => k113 a0 hu
    k421 p0
  have k424 : c 23 = 2 → False := fun a0 =>
    let p0 := fun hu => k200 hu a0
    k396 a0 p0
  have k425 : c 43 = 2 → False := fun a0 =>
    let p0 := fun hu => k203 hu a0
    k421 p0
  have k426 : c 6 ≠ 1 → c 48 = 2 → c 38 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k216 hu a1
    let p1 := of_not_ne (fun hu => k341 a2 a0 hu a1 p0)
    let p2 := fun hu => k152 p1 hu
    let p3 := of_not_ne (fun hu => k416 hu p2 p0)
    let p4 := fun hu => k423 hu
    let p5 := of_not_ne (fun hu => k10 hu a0 p4)
    let p6 := fun hu => k114 p5 hu
    let p7 := of_not_ne (fun hu => k26 p6 hu p0)
    k395 p3 p7
  have k427 : c 48 = 2 → c 38 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k426 hu a0 a1)
    let p1 := fun hu => k115 p0 hu
    let p2 := fun hu => k216 hu a0
    let p3 := of_not_ne (fun hu => k26 hu p1 p2)
    let p4 := of_not_ne (fun hu => k402 p3 hu)
    let p5 := fun hu => k151 hu p4
    let p6 := fun hu => k109 p0 hu
    let p7 := fun hu => k182 hu a0
    let p8 := of_not_ne (fun hu => k20 hu p6 p7)
    let p9 := fun hu => k175 p8 hu
    let p10 := fun hu => k424 hu
    let p11 := of_not_ne (fun hu => k32 p9 hu p10)
    let p12 := fun hu => k155 hu p11
    let p13 := fun hu => k118 p0 hu
    let p14 := of_not_ne (fun hu => k49 a1 p13 hu)
    let p15 := fun hu => k159 hu p14
    k15 p5 p12 p15
  have k428 : c 46 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k421 hu)
    let p1 := fun hu => k300 hu
    let p2 := of_not_ne (fun hu => k59 a0 hu a1)
    let p3 := fun hu => k95 hu p2
    let p4 := fun hu => k422 hu
    let p5 := of_not_ne (fun hu => k5 hu p3 p4)
    let p6 := fun hu => k91 p5 hu
    let p7 := fun hu => k427 hu p6
    let p8 := of_not_ne (fun hu => k61 hu p1 p7)
    let p9 := fun hu => k181 hu p8
    let p10 := fun hu => k283 hu p2
    let p11 := fun hu => k259 hu p2
    let p12 := fun hu => k85 p5 hu
    let p13 := fun hu => k425 hu
    let p14 := fun hu => k252 hu p8
    let p15 := of_not_ne (fun hu => k371 hu p10 p11 a1 p12 p3 p13 p14)
    let p16 := fun hu => k233 hu p2
    let p17 := of_not_ne (fun hu => k373 p15 p16 hu p14)
    let p18 := fun hu => k180 hu p17
    let p19 := of_not_ne (fun hu => k20 p9 hu p18)
    let p20 := fun hu => k109 hu p19
    let p21 := of_not_ne (fun hu => k314 p0 hu p20 p18)
    let p22 := fun hu => k154 hu p21
    let p23 := fun hu => k161 hu p17
    let p24 := of_not_ne (fun hu => k15 p22 hu p23)
    let p25 := fun hu => k152 p24 hu
    let p26 := fun hu => k123 hu p21
    let p27 := fun hu => k297 hu
    let p28 := of_not_ne (fun hu => k11 p26 p27 hu)
    let p29 := fun hu => k122 p28 hu
    let p30 := of_not_ne (fun hu => k416 hu p25 p29)
    let p31 := fun hu => k215 hu p8
    let p32 := of_not_ne (fun hu => k26 p31 hu p29)
    k395 p30 p32
  have k429 : c 20 = 1 → c 38 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k419 a2 hu)
    let p1 := fun hu => k395 hu a0
    let p2 := fun hu => k28 a0 hu
    let p3 := of_not_ne (fun hu => k416 p1 hu p2)
    let p4 := fun hu => k152 hu p3
    let p5 := fun hu => k422 hu
    let p6 := of_not_ne (fun hu => k5 a2 hu p5)
    let p7 := fun hu => k92 p6 hu
    let p8 := of_not_ne (fun hu => k49 a1 p7 hu)
    let p9 := fun hu => k159 hu p8
    let p10 := of_not_ne (fun hu => k15 hu p4 p9)
    let p11 := fun hu => k154 p10 hu
    let p12 := fun hu => k115 hu a0
    let p13 := fun hu => k300 hu
    let p14 := fun hu => k427 hu a1
    let p15 := of_not_ne (fun hu => k61 hu p13 p14)
    let p16 := fun hu => k252 hu p15
    let p17 := of_not_ne (fun hu => k404 p8 hu p16 a2 p4)
    let p18 := fun hu => k180 hu p17
    k314 p0 p11 p12 p18
  have k430 : c 38 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k300 hu
    let p1 := fun hu => k427 hu a0
    let p2 := of_not_ne (fun hu => k61 hu p0 p1)
    let p3 := fun hu => k181 hu p2
    let p4 := fun hu => k297 hu
    let p5 := fun hu => k215 hu p2
    let p6 := fun hu => k429 hu a0 a1
    let p7 := of_not_ne (fun hu => k26 p5 p6 hu)
    let p8 := fun hu => k122 hu p7
    let p9 := of_not_ne (fun hu => k11 hu p4 p8)
    let p10 := fun hu => k123 p9 hu
    let p11 := fun hu => k424 hu
    let p12 := of_not_ne (fun hu => k32 p10 hu p11)
    let p13 := fun hu => k176 hu p12
    let p14 := of_not_ne (fun hu => k20 p3 p13 hu)
    let p15 := fun hu => k422 hu
    let p16 := of_not_ne (fun hu => k5 a1 hu p15)
    let p17 := fun hu => k92 p16 hu
    let p18 := of_not_ne (fun hu => k49 a0 p17 hu)
    let p19 := fun hu => k252 hu p2
    let p20 := fun hu => k155 hu p12
    let p21 := of_not_ne (fun hu => k404 p18 hu p19 a1 p20)
    k180 p14 p21
  have k431 : c 20 = 2 → c 3 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k214 a0 hu
    let p1 := fun hu => k408 p0 hu
    let p2 := fun hu => k27 hu a0
    let p3 := of_not_ne (fun hu => k430 hu a1)
    let p4 := fun hu => k117 hu p3
    let p5 := fun hu => k116 hu a0
    let p6 := of_not_ne (fun hu => k10 p4 hu p5)
    let p7 := fun hu => k109 p6 hu
    let p8 := fun hu => k297 hu
    let p9 := fun hu => k122 hu a0
    let p10 := of_not_ne (fun hu => k11 hu p8 p9)
    let p11 := fun hu => k123 p10 hu
    let p12 := fun hu => k424 hu
    let p13 := of_not_ne (fun hu => k32 p11 hu p12)
    let p14 := fun hu => k155 hu p13
    let p15 := fun hu => k403 hu p2 p4 a1 p7 p14
    let p16 := of_not_ne (fun hu => k16 hu p1 p15)
    let p17 := fun hu => k165 p16 hu
    let p18 := fun hu => k127 hu p16
    let p19 := fun hu => k411 hu p0 p17 p18
    let p20 := fun hu => k162 p16 hu
    let p21 := fun hu => k412 hu p19 p20 p18
    let p22 := fun hu => k168 p16 hu
    k414 p21 p20 p19 p0 p22 p17
  have k432 : c 46 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k428 hu a0)
    let p1 := fun hu => k282 hu p0
    let p2 := fun hu => k94 hu p0
    let p3 := of_not_ne (fun hu => k430 hu p2)
    let p4 := fun hu => k117 hu p3
    let p5 := fun hu => k423 hu
    let p6 := of_not_ne (fun hu => k10 p4 hu p5)
    let p7 := fun hu => k109 p6 hu
    let p8 := fun hu => k115 p6 hu
    let p9 := fun hu => k431 hu p2
    let p10 := of_not_ne (fun hu => k26 hu p8 p9)
    let p11 := fun hu => k215 p10 hu
    let p12 := fun hu => k300 hu
    let p13 := of_not_ne (fun hu => k61 p11 p12 hu)
    let p14 := fun hu => k182 hu p13
    let p15 := of_not_ne (fun hu => k20 hu p7 p14)
    let p16 := fun hu => k178 p15 hu
    let p17 := fun hu => k157 hu p3
    let p18 := fun hu => k175 p15 hu
    let p19 := fun hu => k424 hu
    let p20 := of_not_ne (fun hu => k32 p18 hu p19)
    let p21 := fun hu => k155 hu p20
    let p22 := of_not_ne (fun hu => k15 p17 p21 hu)
    let p23 := fun hu => k161 p22 hu
    let p24 := of_not_ne (fun hu => k56 p16 hu p23)
    let p25 := fun hu => k250 hu p24
    let p26 := fun hu => k253 hu p13
    let p27 := of_not_ne (fun hu => k37 hu p25 p26)
    let p28 := fun hu => k79 hu p27
    let p29 := fun hu => k232 hu p0
    let p30 := fun hu => k230 hu p24
    let p31 := of_not_ne (fun hu => k30 p29 p30 hu)
    let p32 := fun hu => k78 hu p31
    let p33 := of_not_ne (fun hu => k3 p28 hu p32)
    let p34 := fun hu => k83 p33 hu
    let p35 := fun hu => k332 hu p34 p28 p26
    let p36 := fun hu => k258 hu p0
    let p37 := of_not_ne (fun hu => k40 p36 p34 hu)
    let p38 := fun hu => k242 hu p37
    let p39 := of_not_ne (fun hu => k35 p35 hu p38)
    let p40 := fun hu => k247 p39 hu
    let p41 := fun hu => k328 hu p28 p32 p26
    let p42 := fun hu => k329 hu p41 p35 p34 a0
    let p43 := fun hu => k422 hu
    let p44 := of_not_ne (fun hu => k5 p2 hu p43)
    let p45 := fun hu => k86 p44 hu
    let p46 := of_not_ne (fun hu => k21 p42 p45 hu)
    let p47 := fun hu => k188 p46 hu
    k52 p1 p40 p47
  have k433 : c 22 = 2 → False := fun a0 =>
    let p0 := fun hu => k234 a0 hu
    k432 p0
  have k434 : c 3 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k430 hu a0)
    let p1 := fun hu => k157 hu p0
    let p2 := fun hu => k117 hu p0
    let p3 := fun hu => k423 hu
    let p4 := of_not_ne (fun hu => k10 p2 hu p3)
    let p5 := fun hu => k109 p4 hu
    let p6 := fun hu => k115 p4 hu
    let p7 := fun hu => k431 hu a0
    let p8 := of_not_ne (fun hu => k26 hu p6 p7)
    let p9 := fun hu => k215 p8 hu
    let p10 := fun hu => k300 hu
    let p11 := of_not_ne (fun hu => k61 p9 p10 hu)
    let p12 := fun hu => k182 hu p11
    let p13 := of_not_ne (fun hu => k20 hu p5 p12)
    let p14 := fun hu => k175 p13 hu
    let p15 := fun hu => k424 hu
    let p16 := of_not_ne (fun hu => k32 p14 hu p15)
    let p17 := fun hu => k155 hu p16
    let p18 := fun hu => k178 p13 hu
    let p19 := fun hu => k226 hu p0
    let p20 := fun hu => k433 hu
    let p21 := of_not_ne (fun hu => k30 p19 hu p20)
    let p22 := fun hu => k230 p21 hu
    let p23 := of_not_ne (fun hu => k56 p18 p22 hu)
    let p24 := fun hu => k161 hu p23
    k15 p1 p17 p24
  have k435 : c 15 = 0 → False := fun a0 =>
    let p0 := fun hu => k85 hu a0
    k434 p0
  have k436 : c 38 = 0 → False := fun a0 =>
    let p0 := fun hu => k91 hu a0
    k434 p0
  have k437 : c 48 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k427 a0 hu)
    k436 p0
  have k438 : c 48 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k300 hu
    let p1 := fun hu => k437 hu
    k61 a0 p0 p1
  have k439 : c 14 = 0 → False := fun a0 =>
    let p0 := fun hu => k181 a0 hu
    k438 p0
  have k440 : c 20 = 0 → False := fun a0 =>
    let p0 := fun hu => k215 a0 hu
    k438 p0
  have k441 : c 26 = 0 → False := fun a0 =>
    let p0 := fun hu => k252 a0 hu
    k438 p0
  have k442 : c 44 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k432 hu)
    let p1 := fun hu => k435 hu
    let p2 := fun hu => k425 hu
    let p3 := fun hu => k441 hu
    k366 a0 p0 p1 p2 p3
  have k443 : c 44 ≠ 2 → c 11 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k436 hu
    let p1 := of_not_ne (fun hu => k432 hu)
    let p2 := fun hu => k425 hu
    let p3 := fun hu => k435 hu
    let p4 := fun hu => k441 hu
    let p5 := of_not_ne (fun hu => k375 p1 hu a0 p2 p3 p4)
    let p6 := fun hu => k227 p5 hu
    let p7 := fun hu => k442 hu
    let p8 := of_not_ne (fun hu => k56 hu p7 a0)
    let p9 := fun hu => k160 hu p8
    let p10 := of_not_ne (fun hu => k15 p9 a1 hu)
    let p11 := fun hu => k159 p10 hu
    k49 p0 p6 p11
  have k444 : c 20 = 1 → False := fun a0 =>
    let p0 := fun hu => k395 hu a0
    let p1 := fun hu => k28 a0 hu
    let p2 := of_not_ne (fun hu => k416 p0 hu p1)
    let p3 := fun hu => k152 hu p2
    let p4 := of_not_ne (fun hu => k443 hu p3)
    let p5 := fun hu => k161 hu p4
    let p6 := of_not_ne (fun hu => k15 hu p3 p5)
    let p7 := of_not_ne (fun hu => k421 hu)
    let p8 := fun hu => k115 hu a0
    let p9 := fun hu => k180 hu p4
    let p10 := of_not_ne (fun hu => k314 p7 hu p8 p9)
    k154 p6 p10
  have k445 : c 20 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k440 hu
    let p1 := fun hu => k444 hu
    k26 p0 p1 a0
  have k446 : c 7 = 2 → False := fun a0 =>
    let p0 := fun hu => k122 a0 hu
    k445 p0
  have k447 : c 7 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k297 hu
    let p1 := fun hu => k446 hu
    k11 a0 p0 p1
  have k448 : c 23 = 0 → False := fun a0 =>
    let p0 := fun hu => k123 hu a0
    k447 p0
  have k449 : c 23 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k448 hu
    let p1 := fun hu => k424 hu
    k32 p0 a0 p1
  have k450 : c 11 = 1 → False := fun a0 =>
    let p0 := fun hu => k155 a0 hu
    k449 p0
  have k451 : c 14 = 1 → False := fun a0 =>
    let p0 := fun hu => k176 a0 hu
    k449 p0
  have k452 : c 44 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k443 a0 hu)
    k450 p0
  have k453 : c 14 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k439 hu
    let p1 := fun hu => k451 hu
    k20 p0 p1 a0
  have k454 : False := 
    let p0 := of_not_ne (fun hu => k453 hu)
    let p1 := of_not_ne (fun hu => k452 hu)
    k180 p0 p1
  exact k454
