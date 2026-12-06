import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27593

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

end PEqualNP.Outside.L_lib_27593

open PEqualNP.Outside.L_lib_27593 in
theorem PEqualNP.Outside.L_lib_27593 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 31), (0, 45), (1, 6), (1, 24), (1, 39), (1, 44), (2, 4), (2, 10), (2, 22), (2, 28), (3, 10), (3, 18), (3, 30), (4, 18), (4, 45), (5, 9), (5, 11), (5, 31), (5, 36), (5, 37), (5, 43), (5, 47), (6, 11), (6, 33), (6, 43), (7, 8), (7, 15), (7, 19), (7, 38), (8, 20), (8, 39), (8, 46), (9, 13), (9, 21), (10, 36), (10, 45), (11, 44), (12, 17), (12, 18), (12, 28), (13, 18), (13, 20), (13, 46), (14, 17), (14, 18), (14, 41), (15, 23), (15, 40), (15, 48), (16, 18), (16, 34), (16, 35), (16, 42), (17, 34), (17, 35), (18, 22), (18, 25), (18, 26), (18, 32), (19, 20), (19, 33), (19, 40), (20, 21), (21, 33), (21, 43), (22, 35), (23, 27), (23, 37), (23, 47), (24, 29), (24, 33), (24, 40), (25, 30), (25, 34), (26, 27), (26, 37), (26, 46), (27, 29), (27, 40), (27, 42), (28, 35), (28, 36), (29, 39), (29, 46), (30, 41), (30, 45), (31, 42), (31, 44), (31, 48), (32, 41), (32, 45), (34, 41), (38, 39), (38, 44), (38, 48), (43, 46), (47, 48)] →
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
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 13) (col0 18) (col0 n)
  have h : ∀ e ∈ [(0, 31), (0, 45), (1, 6), (1, 24), (1, 39), (1, 44), (2, 4), (2, 10), (2, 22), (2, 28), (3, 10), (3, 18), (3, 30), (4, 18), (4, 45), (5, 9), (5, 11), (5, 31), (5, 36), (5, 37), (5, 43), (5, 47), (6, 11), (6, 33), (6, 43), (7, 8), (7, 15), (7, 19), (7, 38), (8, 20), (8, 39), (8, 46), (9, 13), (9, 21), (10, 36), (10, 45), (11, 44), (12, 17), (12, 18), (12, 28), (13, 18), (13, 20), (13, 46), (14, 17), (14, 18), (14, 41), (15, 23), (15, 40), (15, 48), (16, 18), (16, 34), (16, 35), (16, 42), (17, 34), (17, 35), (18, 22), (18, 25), (18, 26), (18, 32), (19, 20), (19, 33), (19, 40), (20, 21), (21, 33), (21, 43), (22, 35), (23, 27), (23, 37), (23, 47), (24, 29), (24, 33), (24, 40), (25, 30), (25, 34), (26, 27), (26, 37), (26, 46), (27, 29), (27, 40), (27, 42), (28, 35), (28, 36), (29, 39), (29, 46), (30, 41), (30, 45), (31, 42), (31, 44), (31, 48), (32, 41), (32, 45), (34, 41), (38, 39), (38, 44), (38, 48), (43, 46), (47, 48)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 13) (col0 18) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 13 = 0 := perm_left (col0 13) (col0 18)
  have cv0 : c 18 = 1 := perm_right (col0 13) (col0 18) h_uv
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨e37, h⟩ := peel h
  have ⟨e38, h⟩ := peel h
  have ⟨e39, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e96 := (peel h).1
  have k0 : c 13 ≠ 0 → False := fun h => h cu0
  have k1 : c 18 ≠ 1 → False := fun h => h cv0
  have k2 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k3 : c 1 = 1 → c 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k9 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k12 : c 7 = 1 → c 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k13 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k14 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k15 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k18 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k19 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k20 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k21 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k22 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k23 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k24 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k25 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k26 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k27 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k28 : c 24 = 0 → c 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k29 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k30 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k31 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k32 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k33 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k34 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k35 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k36 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k37 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k38 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k39 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k40 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k41 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k42 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k43 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k44 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k45 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k46 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k48 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k49 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k50 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k51 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k52 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k53 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k54 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k55 : c 1 = 0 → c 6 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k56 : c 1 = 1 → c 6 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k57 : c 1 = 2 → c 6 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k58 : c 1 = 0 → c 24 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k59 : c 1 = 1 → c 24 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k60 : c 1 = 2 → c 24 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k61 : c 1 = 0 → c 39 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k62 : c 1 = 1 → c 39 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k63 : c 1 = 2 → c 39 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k64 : c 1 = 0 → c 44 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k65 : c 1 = 1 → c 44 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k66 : c 1 = 2 → c 44 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k67 : c 2 = 0 → c 4 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k68 : c 2 = 2 → c 4 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k69 : c 2 = 0 → c 10 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k70 : c 2 = 1 → c 10 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k71 : c 2 = 2 → c 10 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k72 : c 2 = 0 → c 22 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k73 : c 2 = 2 → c 22 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k74 : c 2 = 0 → c 28 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k75 : c 2 = 1 → c 28 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k76 : c 2 = 2 → c 28 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k77 : c 3 = 0 → c 10 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k78 : c 3 = 2 → c 10 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k79 : c 3 = 1 → c 18 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k80 : c 3 = 0 → c 30 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k81 : c 3 = 2 → c 30 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k82 : c 4 = 1 → c 18 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k83 : c 4 = 0 → c 45 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k84 : c 4 = 2 → c 45 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k85 : c 5 = 2 → c 9 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k86 : c 5 = 0 → c 11 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k87 : c 5 = 2 → c 11 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k88 : c 5 = 0 → c 31 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k89 : c 5 = 1 → c 31 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k90 : c 5 = 2 → c 31 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k91 : c 5 = 1 → c 36 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k92 : c 5 = 0 → c 37 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k93 : c 5 = 2 → c 37 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k94 : c 5 = 0 → c 43 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k95 : c 5 = 1 → c 43 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k96 : c 5 = 2 → c 43 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k97 : c 5 = 0 → c 47 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k98 : c 5 = 1 → c 47 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k99 : c 5 = 2 → c 47 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k100 : c 6 = 0 → c 11 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k101 : c 6 = 1 → c 11 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k102 : c 6 = 2 → c 11 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k103 : c 6 = 0 → c 33 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k104 : c 6 = 1 → c 33 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k105 : c 6 = 2 → c 33 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k106 : c 6 = 0 → c 43 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k107 : c 6 = 1 → c 43 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k108 : c 6 = 2 → c 43 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k109 : c 7 = 0 → c 8 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k110 : c 7 = 1 → c 8 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k111 : c 7 = 2 → c 8 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k112 : c 7 = 0 → c 15 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k113 : c 7 = 1 → c 15 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k114 : c 7 = 2 → c 15 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k115 : c 7 = 0 → c 19 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k116 : c 7 = 1 → c 19 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k117 : c 7 = 2 → c 19 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k118 : c 7 = 0 → c 38 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k119 : c 7 = 1 → c 38 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k120 : c 7 = 2 → c 38 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k121 : c 8 = 1 → c 20 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k122 : c 8 = 2 → c 20 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k123 : c 8 = 0 → c 39 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k124 : c 8 = 1 → c 39 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k125 : c 8 = 2 → c 39 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k126 : c 8 = 1 → c 46 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k127 : c 8 = 2 → c 46 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k128 : c 9 = 0 → c 13 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k129 : c 9 = 1 → c 21 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k130 : c 10 = 0 → c 36 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k131 : c 10 = 2 → c 36 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k132 : c 10 = 0 → c 45 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k133 : c 10 = 1 → c 45 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k134 : c 10 = 2 → c 45 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k135 : c 11 = 0 → c 44 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k136 : c 11 = 1 → c 44 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k137 : c 11 = 2 → c 44 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k138 : c 12 = 0 → c 17 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k139 : c 12 = 2 → c 17 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k140 : c 12 = 1 → c 18 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k141 : c 12 = 0 → c 28 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k142 : c 12 = 2 → c 28 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k143 : c 13 = 0 → c 20 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k144 : c 13 = 0 → c 46 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k145 : c 14 = 0 → c 17 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k146 : c 14 = 2 → c 17 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k147 : c 14 = 1 → c 18 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k148 : c 14 = 0 → c 41 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k149 : c 14 = 2 → c 41 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k150 : c 15 = 0 → c 23 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k151 : c 15 = 1 → c 23 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k152 : c 15 = 2 → c 23 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k153 : c 15 = 0 → c 40 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k154 : c 15 = 1 → c 40 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k155 : c 15 = 2 → c 40 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k156 : c 15 = 0 → c 48 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k157 : c 15 = 1 → c 48 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k158 : c 15 = 2 → c 48 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k159 : c 16 = 1 → c 18 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k160 : c 16 = 0 → c 34 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k161 : c 16 = 2 → c 34 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k162 : c 16 = 0 → c 35 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k163 : c 16 = 2 → c 35 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k164 : c 16 = 2 → c 42 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k165 : c 17 = 0 → c 34 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k166 : c 17 = 1 → c 34 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k167 : c 17 = 2 → c 34 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k168 : c 17 = 0 → c 35 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k169 : c 17 = 1 → c 35 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k170 : c 17 = 2 → c 35 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k171 : c 18 = 1 → c 22 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k172 : c 18 = 1 → c 25 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k173 : c 18 = 1 → c 26 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k174 : c 18 = 1 → c 32 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k175 : c 19 = 1 → c 20 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k176 : c 19 = 2 → c 20 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k177 : c 19 = 0 → c 33 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k178 : c 19 = 1 → c 33 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k179 : c 19 = 2 → c 33 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k180 : c 19 = 0 → c 40 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k181 : c 19 = 1 → c 40 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k182 : c 19 = 2 → c 40 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k183 : c 20 = 1 → c 21 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k184 : c 20 = 2 → c 21 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k185 : c 21 = 0 → c 33 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k186 : c 21 = 1 → c 33 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k187 : c 21 = 2 → c 33 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k188 : c 21 = 0 → c 43 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k189 : c 21 = 1 → c 43 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k190 : c 21 = 2 → c 43 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k191 : c 22 = 0 → c 35 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k192 : c 22 = 2 → c 35 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k193 : c 23 = 0 → c 27 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k194 : c 23 = 1 → c 27 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k195 : c 23 = 2 → c 27 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k196 : c 23 = 1 → c 37 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k197 : c 23 = 0 → c 47 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k198 : c 23 = 1 → c 47 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k199 : c 23 = 2 → c 47 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k200 : c 24 = 0 → c 29 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k201 : c 24 = 1 → c 29 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k202 : c 24 = 2 → c 29 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k203 : c 24 = 0 → c 33 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k204 : c 24 = 1 → c 33 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k205 : c 24 = 2 → c 33 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k206 : c 24 = 0 → c 40 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k207 : c 24 = 1 → c 40 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k208 : c 24 = 2 → c 40 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k209 : c 25 = 0 → c 30 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k210 : c 25 = 2 → c 30 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k211 : c 25 = 0 → c 34 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k212 : c 25 = 2 → c 34 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k213 : c 26 = 0 → c 27 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k214 : c 26 = 2 → c 27 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k215 : c 26 = 0 → c 37 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k216 : c 26 = 2 → c 37 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k217 : c 26 = 2 → c 46 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k218 : c 27 = 0 → c 29 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k219 : c 27 = 1 → c 29 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k220 : c 27 = 2 → c 29 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k221 : c 27 = 0 → c 40 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k222 : c 27 = 1 → c 40 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k223 : c 27 = 2 → c 40 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k224 : c 27 = 1 → c 42 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k225 : c 28 = 0 → c 35 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k226 : c 28 = 1 → c 35 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k227 : c 28 = 2 → c 35 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k228 : c 28 = 0 → c 36 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k229 : c 28 = 2 → c 36 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k230 : c 29 = 0 → c 39 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k231 : c 29 = 1 → c 39 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k232 : c 29 = 2 → c 39 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k233 : c 29 = 1 → c 46 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k234 : c 29 = 2 → c 46 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k235 : c 30 = 0 → c 41 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k236 : c 30 = 1 → c 41 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k237 : c 30 = 2 → c 41 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k238 : c 30 = 0 → c 45 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k239 : c 30 = 1 → c 45 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k240 : c 30 = 2 → c 45 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k241 : c 31 = 0 → c 42 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k242 : c 31 = 0 → c 44 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k243 : c 31 = 1 → c 44 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k244 : c 31 = 2 → c 44 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k245 : c 31 = 0 → c 48 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k246 : c 31 = 1 → c 48 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k247 : c 31 = 2 → c 48 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k248 : c 32 = 0 → c 41 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k249 : c 32 = 2 → c 41 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k250 : c 32 = 0 → c 45 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k251 : c 32 = 2 → c 45 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k252 : c 34 = 0 → c 41 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k253 : c 34 = 1 → c 41 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k254 : c 34 = 2 → c 41 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k255 : c 38 = 0 → c 39 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k256 : c 38 = 1 → c 39 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k257 : c 38 = 2 → c 39 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k258 : c 38 = 0 → c 44 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k259 : c 38 = 1 → c 44 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k260 : c 38 = 2 → c 44 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k261 : c 38 = 0 → c 48 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k262 : c 38 = 1 → c 48 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k263 : c 38 = 2 → c 48 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k264 : c 43 = 1 → c 46 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k265 : c 43 = 2 → c 46 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k266 : c 47 = 0 → c 48 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k267 : c 47 = 1 → c 48 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k268 : c 47 = 2 → c 48 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k269 : c 3 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k79 a0 p0
  have k270 : c 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k82 a0 p0
  have k271 : c 9 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k128 a0 p0
  have k272 : c 12 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k140 a0 p0
  have k273 : c 20 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k143 p0 a0
  have k274 : c 46 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k144 p0 a0
  have k275 : c 14 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k147 a0 p0
  have k276 : c 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k159 a0 p0
  have k277 : c 22 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k171 p0 a0
  have k278 : c 25 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k172 p0 a0
  have k279 : c 26 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k173 p0 a0
  have k280 : c 32 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k174 p0 a0
  have k281 : c 40 = 2 → c 24 ≠ 0 → c 43 = 1 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k273 hu
    let p1 := fun hu => k208 hu a0
    let p2 := of_not_ne (fun hu => k27 a1 hu p1)
    let p3 := fun hu => k204 p2 hu
    let p4 := fun hu => k59 hu p2
    let p5 := of_not_ne (fun hu => k2 hu p4 a3)
    let p6 := fun hu => k55 p5 hu
    let p7 := fun hu => k107 hu a2
    let p8 := of_not_ne (fun hu => k10 p6 p7 hu)
    let p9 := fun hu => k105 p8 hu
    let p10 := of_not_ne (fun hu => k38 hu p3 p9)
    let p11 := fun hu => k177 hu p10
    let p12 := fun hu => k182 hu a0
    let p13 := of_not_ne (fun hu => k22 p11 hu p12)
    let p14 := fun hu => k175 p13 hu
    let p15 := fun hu => k185 hu p10
    let p16 := fun hu => k189 hu a2
    let p17 := of_not_ne (fun hu => k24 p15 p16 hu)
    let p18 := fun hu => k184 hu p17
    k23 p0 p14 p18
  have k282 : c 20 = 1 → c 7 ≠ 1 → c 19 ≠ 0 → c 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k121 hu a0
    let p1 := of_not_ne (fun hu => k13 hu p0 a3)
    let p2 := fun hu => k109 hu p1
    let p3 := fun hu => k175 hu a0
    let p4 := of_not_ne (fun hu => k22 a2 p3 hu)
    let p5 := fun hu => k117 hu p4
    k11 p2 a1 p5
  have k283 : c 27 = 1 → c 43 = 1 → c 1 ≠ 2 → c 46 = 2 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k107 hu a1
    let p1 := fun hu => k189 hu a1
    let p2 := fun hu => k273 hu
    let p3 := fun hu => k222 a0 hu
    let p4 := fun hu => k219 a0 hu
    let p5 := fun hu => k234 hu a3
    let p6 := of_not_ne (fun hu => k34 hu p4 p5)
    let p7 := fun hu => k200 hu p6
    let p8 := fun hu => k281 hu p7 a1 a2
    let p9 := of_not_ne (fun hu => k45 hu p3 p8)
    let p10 := fun hu => k153 hu p9
    let p11 := of_not_ne (fun hu => k19 p10 hu a4)
    let p12 := fun hu => k113 hu p11
    let p13 := fun hu => k180 hu p9
    let p14 := fun hu => k127 hu a3
    let p15 := fun hu => k282 hu p12 p13 p14
    let p16 := of_not_ne (fun hu => k23 p2 p15 hu)
    let p17 := fun hu => k184 p16 hu
    let p18 := of_not_ne (fun hu => k24 hu p1 p17)
    let p19 := fun hu => k185 p18 hu
    let p20 := fun hu => k176 hu p16
    let p21 := of_not_ne (fun hu => k22 p13 hu p20)
    let p22 := fun hu => k178 p21 hu
    let p23 := of_not_ne (fun hu => k38 p19 p22 hu)
    let p24 := fun hu => k105 hu p23
    let p25 := of_not_ne (fun hu => k10 hu p0 p24)
    let p26 := fun hu => k55 hu p25
    let p27 := fun hu => k205 hu p23
    let p28 := of_not_ne (fun hu => k27 p7 hu p27)
    let p29 := fun hu => k59 hu p28
    k2 p26 p29 a2
  have k284 : c 43 = 1 → c 1 ≠ 2 → c 46 = 2 → c 23 ≠ 1 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k107 hu a0
    let p1 := fun hu => k189 hu a0
    let p2 := fun hu => k273 hu
    let p3 := fun hu => k279 hu
    let p4 := fun hu => k217 hu a2
    let p5 := of_not_ne (fun hu => k31 hu p3 p4)
    let p6 := fun hu => k213 p5 hu
    let p7 := fun hu => k283 hu a0 a1 a2 a4
    let p8 := of_not_ne (fun hu => k32 p6 p7 hu)
    let p9 := fun hu => k195 hu p8
    let p10 := of_not_ne (fun hu => k26 hu a3 p9)
    let p11 := fun hu => k150 hu p10
    let p12 := of_not_ne (fun hu => k19 p11 hu a4)
    let p13 := fun hu => k113 hu p12
    let p14 := fun hu => k154 p12 hu
    let p15 := fun hu => k223 p8 hu
    let p16 := of_not_ne (fun hu => k45 hu p14 p15)
    let p17 := fun hu => k180 hu p16
    let p18 := fun hu => k127 hu a2
    let p19 := fun hu => k282 hu p13 p17 p18
    let p20 := of_not_ne (fun hu => k23 p2 p19 hu)
    let p21 := fun hu => k184 p20 hu
    let p22 := of_not_ne (fun hu => k24 hu p1 p21)
    let p23 := fun hu => k185 p22 hu
    let p24 := fun hu => k176 hu p20
    let p25 := of_not_ne (fun hu => k22 p17 hu p24)
    let p26 := fun hu => k178 p25 hu
    let p27 := of_not_ne (fun hu => k38 p23 p26 hu)
    let p28 := fun hu => k105 hu p27
    let p29 := of_not_ne (fun hu => k10 hu p0 p28)
    let p30 := fun hu => k55 hu p29
    let p31 := fun hu => k206 hu p16
    let p32 := fun hu => k205 hu p27
    let p33 := of_not_ne (fun hu => k27 p31 hu p32)
    let p34 := fun hu => k59 hu p33
    k2 p30 p34 a1
  have k285 : c 40 = 2 → c 24 ≠ 1 → c 46 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k279 hu
    let p1 := fun hu => k217 hu a2
    let p2 := of_not_ne (fun hu => k31 hu p0 p1)
    let p3 := fun hu => k213 p2 hu
    let p4 := fun hu => k223 hu a0
    let p5 := of_not_ne (fun hu => k32 p3 hu p4)
    let p6 := fun hu => k208 hu a0
    let p7 := of_not_ne (fun hu => k27 hu a1 p6)
    let p8 := fun hu => k200 p7 hu
    let p9 := fun hu => k234 hu a2
    let p10 := of_not_ne (fun hu => k34 p8 hu p9)
    k219 p5 p10
  have k286 : c 40 = 1 → c 27 ≠ 0 → c 23 ≠ 1 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k154 hu a0
    let p1 := of_not_ne (fun hu => k19 hu p0 a3)
    let p2 := fun hu => k150 p1 hu
    let p3 := fun hu => k222 hu a0
    let p4 := of_not_ne (fun hu => k32 a1 p3 hu)
    let p5 := fun hu => k195 hu p4
    k26 p2 a2 p5
  have k287 : c 40 = 2 → c 21 = 2 → c 46 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k273 hu
    let p1 := fun hu => k184 hu a1
    let p2 := of_not_ne (fun hu => k23 p0 hu p1)
    let p3 := fun hu => k175 hu p2
    let p4 := fun hu => k182 hu a0
    let p5 := of_not_ne (fun hu => k22 hu p3 p4)
    let p6 := of_not_ne (fun hu => k285 a0 hu a2)
    let p7 := fun hu => k204 p6 hu
    let p8 := fun hu => k187 a1 hu
    let p9 := of_not_ne (fun hu => k38 hu p7 p8)
    k177 p5 p9
  have k288 : c 21 = 2 → c 40 ≠ 1 → c 46 = 2 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k273 hu
    let p1 := fun hu => k184 hu a0
    let p2 := of_not_ne (fun hu => k23 p0 hu p1)
    let p3 := fun hu => k287 hu a0 a2
    let p4 := of_not_ne (fun hu => k45 hu a1 p3)
    let p5 := fun hu => k180 hu p4
    let p6 := fun hu => k127 hu a2
    let p7 := of_not_ne (fun hu => k282 p2 hu p5 p6)
    let p8 := fun hu => k153 hu p4
    let p9 := of_not_ne (fun hu => k19 p8 hu a3)
    k113 p7 p9
  have k289 : c 21 = 0 → c 40 = 0 → c 46 = 2 → c 47 = 1 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k206 hu a1
    let p1 := fun hu => k188 a0 hu
    let p2 := fun hu => k265 hu a2
    let p3 := of_not_ne (fun hu => k49 p1 hu p2)
    let p4 := fun hu => k198 hu a3
    let p5 := fun hu => k158 hu a4
    let p6 := of_not_ne (fun hu => k284 p3 hu a2 p4 p5)
    let p7 := fun hu => k60 p6 hu
    let p8 := of_not_ne (fun hu => k27 p0 hu p7)
    let p9 := fun hu => k201 p8 hu
    let p10 := fun hu => k234 hu a2
    let p11 := of_not_ne (fun hu => k34 hu p9 p10)
    let p12 := fun hu => k230 p11 hu
    let p13 := fun hu => k63 p6 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k256 hu p14
    let p16 := fun hu => k263 hu a4
    let p17 := of_not_ne (fun hu => k43 hu p15 p16)
    let p18 := fun hu => k258 p17 hu
    let p19 := fun hu => k66 p6 hu
    let p20 := of_not_ne (fun hu => k50 p18 hu p19)
    let p21 := fun hu => k243 hu p20
    let p22 := fun hu => k247 hu a4
    let p23 := of_not_ne (fun hu => k36 hu p21 p22)
    let p24 := fun hu => k88 hu p23
    let p25 := fun hu => k98 hu a3
    let p26 := fun hu => k107 hu p3
    let p27 := fun hu => k57 p6 hu
    let p28 := of_not_ne (fun hu => k10 hu p26 p27)
    let p29 := fun hu => k100 p28 hu
    let p30 := fun hu => k136 hu p20
    let p31 := of_not_ne (fun hu => k16 p29 p30 hu)
    let p32 := fun hu => k87 hu p31
    k7 p24 p25 p32
  have k290 : c 21 = 1 → c 43 ≠ 2 → c 5 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k189 a0 hu
    let p1 := of_not_ne (fun hu => k49 hu p0 a1)
    let p2 := fun hu => k94 hu p1
    let p3 := fun hu => k271 hu
    let p4 := fun hu => k129 hu a0
    let p5 := of_not_ne (fun hu => k14 p3 p4 hu)
    let p6 := fun hu => k85 hu p5
    k7 p2 a2 p6
  have k291 : c 46 = 2 → c 47 = 1 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k265 hu a0
    let p1 := fun hu => k98 hu a1
    let p2 := fun hu => k290 hu p0 p1
    let p3 := fun hu => k279 hu
    let p4 := fun hu => k217 hu a0
    let p5 := of_not_ne (fun hu => k31 hu p3 p4)
    let p6 := fun hu => k213 p5 hu
    let p7 := fun hu => k198 hu a1
    let p8 := fun hu => k158 hu a2
    let p9 := fun hu => k286 hu p6 p7 p8
    let p10 := fun hu => k288 hu p9 a0 p8
    let p11 := of_not_ne (fun hu => k24 hu p2 p10)
    let p12 := fun hu => k289 p11 hu a0 a1 a2
    let p13 := of_not_ne (fun hu => k45 p12 p9 hu)
    let p14 := of_not_ne (fun hu => k285 p13 hu a0)
    let p15 := fun hu => k201 p14 hu
    let p16 := fun hu => k234 hu a0
    let p17 := of_not_ne (fun hu => k34 hu p15 p16)
    let p18 := fun hu => k230 p17 hu
    let p19 := fun hu => k188 p11 hu
    let p20 := of_not_ne (fun hu => k49 p19 hu p0)
    let p21 := of_not_ne (fun hu => k284 p20 hu a0 p7 p8)
    let p22 := fun hu => k63 p21 hu
    let p23 := of_not_ne (fun hu => k44 p18 hu p22)
    let p24 := fun hu => k256 hu p23
    let p25 := fun hu => k263 hu a2
    let p26 := of_not_ne (fun hu => k43 hu p24 p25)
    let p27 := fun hu => k258 p26 hu
    let p28 := fun hu => k66 p21 hu
    let p29 := of_not_ne (fun hu => k50 p27 hu p28)
    let p30 := fun hu => k243 hu p29
    let p31 := fun hu => k247 hu a2
    let p32 := of_not_ne (fun hu => k36 hu p30 p31)
    let p33 := fun hu => k88 hu p32
    let p34 := fun hu => k107 hu p20
    let p35 := fun hu => k57 p21 hu
    let p36 := of_not_ne (fun hu => k10 hu p34 p35)
    let p37 := fun hu => k100 p36 hu
    let p38 := fun hu => k136 hu p29
    let p39 := of_not_ne (fun hu => k16 p37 p38 hu)
    let p40 := fun hu => k87 hu p39
    k7 p33 p1 p40
  have k292 : c 44 = 0 → c 39 ≠ 0 → c 1 ≠ 1 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k258 hu a0
    let p1 := of_not_ne (fun hu => k43 p0 hu a3)
    let p2 := fun hu => k256 p1 hu
    let p3 := fun hu => k64 hu a0
    let p4 := of_not_ne (fun hu => k2 p3 a2 hu)
    let p5 := fun hu => k63 p4 hu
    k44 a1 p2 p5
  have k293 : c 44 = 2 → c 1 ≠ 1 → c 11 ≠ 0 → c 6 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k66 hu a0
    let p1 := of_not_ne (fun hu => k2 hu a1 p0)
    let p2 := fun hu => k55 p1 hu
    let p3 := fun hu => k137 hu a0
    let p4 := of_not_ne (fun hu => k16 a2 hu p3)
    let p5 := fun hu => k101 hu p4
    k10 p2 p5 a3
  have k294 : c 24 = 1 → c 44 ≠ 1 → c 11 ≠ 0 → c 6 ≠ 2 → c 33 ≠ 0 → c 8 ≠ 1 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k59 hu a0
    let p1 := fun hu => k293 hu p0 a2 a3
    let p2 := of_not_ne (fun hu => k50 hu a1 p1)
    let p3 := fun hu => k258 hu p2
    let p4 := of_not_ne (fun hu => k43 p3 hu a6)
    let p5 := fun hu => k119 hu p4
    let p6 := of_not_ne (fun hu => k292 p2 hu p0 a6)
    let p7 := fun hu => k123 hu p6
    let p8 := of_not_ne (fun hu => k13 p7 a5 hu)
    let p9 := fun hu => k111 hu p8
    let p10 := of_not_ne (fun hu => k11 hu p5 p9)
    let p11 := fun hu => k115 p10 hu
    let p12 := fun hu => k273 hu
    let p13 := fun hu => k122 p8 hu
    let p14 := of_not_ne (fun hu => k23 p12 hu p13)
    let p15 := fun hu => k175 hu p14
    let p16 := fun hu => k204 a0 hu
    let p17 := of_not_ne (fun hu => k38 a4 p16 hu)
    let p18 := fun hu => k179 hu p17
    k22 p11 p15 p18
  have k295 : c 8 = 2 → c 7 ≠ 1 → c 40 ≠ 0 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k111 hu a0
    let p1 := of_not_ne (fun hu => k11 hu a1 p0)
    let p2 := fun hu => k112 p1 hu
    let p3 := of_not_ne (fun hu => k19 p2 hu a3)
    let p4 := fun hu => k154 p3 hu
    let p5 := fun hu => k115 p1 hu
    let p6 := fun hu => k273 hu
    let p7 := fun hu => k122 a0 hu
    let p8 := of_not_ne (fun hu => k23 p6 hu p7)
    let p9 := fun hu => k175 hu p8
    let p10 := of_not_ne (fun hu => k22 p5 p9 hu)
    let p11 := fun hu => k182 p10 hu
    k45 a2 p4 p11
  have k296 : c 29 = 0 → c 40 ≠ 0 → c 24 ≠ 1 → c 23 ≠ 1 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k200 hu a0
    let p1 := of_not_ne (fun hu => k27 p0 a2 hu)
    let p2 := fun hu => k218 hu a0
    let p3 := fun hu => k286 hu p2 a3 a4
    let p4 := of_not_ne (fun hu => k45 a1 p3 hu)
    k208 p1 p4
  have k297 : c 38 = 1 → c 39 ≠ 2 → c 40 ≠ 0 → c 8 ≠ 1 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k119 hu a0
    let p1 := fun hu => k295 hu p0 a2 a4
    let p2 := of_not_ne (fun hu => k13 hu a3 p1)
    let p3 := fun hu => k256 a0 hu
    let p4 := of_not_ne (fun hu => k44 hu p3 a1)
    k123 p2 p4
  have k298 : c 40 ≠ 0 → c 21 = 0 → c 47 = 1 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k98 hu a2
    let p1 := fun hu => k188 a1 hu
    let p2 := fun hu => k274 hu
    let p3 := fun hu => k291 hu a2 a3
    let p4 := of_not_ne (fun hu => k52 p2 hu p3)
    let p5 := fun hu => k264 hu p4
    let p6 := of_not_ne (fun hu => k49 p1 p5 hu)
    let p7 := fun hu => k96 hu p6
    let p8 := of_not_ne (fun hu => k7 hu p0 p7)
    let p9 := fun hu => k88 p8 hu
    let p10 := fun hu => k247 hu a3
    let p11 := of_not_ne (fun hu => k36 p9 hu p10)
    let p12 := fun hu => k243 p11 hu
    let p13 := fun hu => k86 p8 hu
    let p14 := fun hu => k108 hu p6
    let p15 := fun hu => k185 a1 hu
    let p16 := fun hu => k126 hu p4
    let p17 := fun hu => k263 hu a3
    let p18 := fun hu => k294 hu p12 p13 p14 p15 p16 p17
    let p19 := fun hu => k198 hu a2
    let p20 := fun hu => k158 hu a3
    let p21 := fun hu => k296 hu a0 p18 p19 p20
    let p22 := fun hu => k233 hu p4
    let p23 := of_not_ne (fun hu => k34 p21 p22 hu)
    let p24 := fun hu => k232 p23 hu
    let p25 := fun hu => k297 hu p24 a0 p16 p20
    let p26 := of_not_ne (fun hu => k43 hu p25 p17)
    let p27 := fun hu => k258 p26 hu
    let p28 := of_not_ne (fun hu => k50 p27 p12 hu)
    let p29 := fun hu => k255 p26 hu
    let p30 := of_not_ne (fun hu => k44 p29 hu p24)
    let p31 := fun hu => k62 hu p30
    k293 p28 p31 p13 p14
  have k299 : c 21 = 0 → c 47 = 1 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k273 hu
    let p1 := of_not_ne (fun hu => k298 hu a0 a1 a2)
    let p2 := fun hu => k180 hu p1
    let p3 := fun hu => k185 a0 hu
    let p4 := fun hu => k206 hu p1
    let p5 := fun hu => k98 hu a1
    let p6 := fun hu => k188 a0 hu
    let p7 := fun hu => k274 hu
    let p8 := fun hu => k291 hu a1 a2
    let p9 := of_not_ne (fun hu => k52 p7 hu p8)
    let p10 := fun hu => k264 hu p9
    let p11 := of_not_ne (fun hu => k49 p6 p10 hu)
    let p12 := fun hu => k96 hu p11
    let p13 := of_not_ne (fun hu => k7 hu p5 p12)
    let p14 := fun hu => k88 p13 hu
    let p15 := fun hu => k247 hu a2
    let p16 := of_not_ne (fun hu => k36 p14 hu p15)
    let p17 := fun hu => k243 p16 hu
    let p18 := fun hu => k86 p13 hu
    let p19 := fun hu => k108 hu p11
    let p20 := fun hu => k126 hu p9
    let p21 := fun hu => k263 hu a2
    let p22 := fun hu => k294 hu p17 p18 p19 p3 p20 p21
    let p23 := of_not_ne (fun hu => k27 p4 p22 hu)
    let p24 := fun hu => k205 p23 hu
    let p25 := of_not_ne (fun hu => k38 p3 hu p24)
    let p26 := fun hu => k178 hu p25
    let p27 := of_not_ne (fun hu => k22 p2 p26 hu)
    let p28 := fun hu => k176 p27 hu
    let p29 := of_not_ne (fun hu => k23 p0 hu p28)
    let p30 := fun hu => k153 hu p1
    let p31 := fun hu => k158 hu a2
    let p32 := of_not_ne (fun hu => k19 p30 hu p31)
    let p33 := fun hu => k113 hu p32
    let p34 := of_not_ne (fun hu => k282 p29 p33 p2 hu)
    let p35 := fun hu => k233 hu p9
    let p36 := fun hu => k202 p23 hu
    let p37 := of_not_ne (fun hu => k34 hu p35 p36)
    let p38 := fun hu => k230 p37 hu
    let p39 := fun hu => k104 hu p25
    let p40 := of_not_ne (fun hu => k10 hu p39 p19)
    let p41 := fun hu => k55 hu p40
    let p42 := fun hu => k60 hu p23
    let p43 := of_not_ne (fun hu => k2 p41 hu p42)
    let p44 := fun hu => k62 p43 hu
    let p45 := of_not_ne (fun hu => k44 p38 p44 hu)
    k125 p34 p45
  have k300 : c 1 ≠ 1 → c 44 ≠ 1 → c 39 ≠ 0 → c 11 ≠ 0 → c 6 ≠ 2 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k292 hu a2 a0 a5
    let p1 := fun hu => k293 hu a0 a3 a4
    k50 p0 a1 p1
  have k301 : c 21 = 1 → c 47 = 1 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k274 hu
    let p1 := fun hu => k291 hu a1 a2
    let p2 := of_not_ne (fun hu => k52 p0 hu p1)
    let p3 := fun hu => k233 hu p2
    let p4 := fun hu => k126 hu p2
    let p5 := fun hu => k273 hu
    let p6 := fun hu => k183 hu a0
    let p7 := of_not_ne (fun hu => k23 p5 p6 hu)
    let p8 := fun hu => k122 hu p7
    let p9 := of_not_ne (fun hu => k13 hu p4 p8)
    let p10 := fun hu => k123 p9 hu
    let p11 := fun hu => k98 hu a1
    let p12 := fun hu => k271 hu
    let p13 := fun hu => k129 hu a0
    let p14 := of_not_ne (fun hu => k14 p12 p13 hu)
    let p15 := fun hu => k85 hu p14
    let p16 := of_not_ne (fun hu => k7 hu p11 p15)
    let p17 := fun hu => k88 p16 hu
    let p18 := fun hu => k247 hu a2
    let p19 := of_not_ne (fun hu => k36 p17 hu p18)
    let p20 := fun hu => k243 p19 hu
    let p21 := fun hu => k86 p16 hu
    let p22 := of_not_ne (fun hu => k290 a0 hu p11)
    let p23 := fun hu => k108 hu p22
    let p24 := fun hu => k263 hu a2
    let p25 := of_not_ne (fun hu => k300 hu p20 p10 p21 p23 p24)
    let p26 := fun hu => k62 p25 hu
    let p27 := of_not_ne (fun hu => k44 p10 p26 hu)
    let p28 := fun hu => k232 hu p27
    let p29 := of_not_ne (fun hu => k34 hu p3 p28)
    let p30 := fun hu => k200 hu p29
    let p31 := fun hu => k59 p25 hu
    let p32 := fun hu => k56 p25 hu
    let p33 := of_not_ne (fun hu => k10 hu p32 p23)
    let p34 := fun hu => k103 p33 hu
    let p35 := fun hu => k186 a0 hu
    let p36 := of_not_ne (fun hu => k38 p34 p35 hu)
    let p37 := fun hu => k205 hu p36
    k27 p30 p31 p37
  have k302 : c 40 ≠ 0 → c 40 ≠ 2 → c 24 ≠ 0 → c 29 ≠ 1 → c 23 ≠ 1 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k45 a0 hu a1)
    let p1 := fun hu => k207 hu p0
    let p2 := of_not_ne (fun hu => k27 a2 p1 hu)
    let p3 := fun hu => k296 hu a0 p1 a4 a5
    let p4 := of_not_ne (fun hu => k34 p3 a3 hu)
    k202 p2 p4
  have k303 : c 33 = 0 → c 39 ≠ 0 → c 47 = 1 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k177 hu a0
    let p1 := fun hu => k273 hu
    let p2 := fun hu => k185 hu a0
    let p3 := fun hu => k301 hu a2 a3
    let p4 := of_not_ne (fun hu => k24 p2 p3 hu)
    let p5 := fun hu => k184 hu p4
    let p6 := of_not_ne (fun hu => k23 p1 hu p5)
    let p7 := fun hu => k175 hu p6
    let p8 := of_not_ne (fun hu => k22 p0 p7 hu)
    let p9 := fun hu => k182 p8 hu
    let p10 := fun hu => k203 hu a0
    let p11 := fun hu => k274 hu
    let p12 := fun hu => k291 hu a2 a3
    let p13 := of_not_ne (fun hu => k52 p11 hu p12)
    let p14 := fun hu => k233 hu p13
    let p15 := fun hu => k198 hu a2
    let p16 := fun hu => k158 hu a3
    let p17 := of_not_ne (fun hu => k302 hu p9 p10 p14 p15 p16)
    let p18 := fun hu => k153 hu p17
    let p19 := of_not_ne (fun hu => k19 p18 hu p16)
    let p20 := fun hu => k113 hu p19
    let p21 := fun hu => k117 hu p8
    let p22 := of_not_ne (fun hu => k11 hu p20 p21)
    let p23 := fun hu => k118 p22 hu
    let p24 := fun hu => k263 hu a3
    let p25 := of_not_ne (fun hu => k43 p23 hu p24)
    let p26 := of_not_ne (fun hu => k282 p6 p20 p0 hu)
    let p27 := fun hu => k125 p26 hu
    let p28 := of_not_ne (fun hu => k44 a1 hu p27)
    k256 p25 p28
  have k304 : c 40 = 0 → c 39 ≠ 0 → c 20 = 1 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k153 hu a0
    let p1 := fun hu => k158 hu a3
    let p2 := of_not_ne (fun hu => k19 p0 hu p1)
    let p3 := fun hu => k113 hu p2
    let p4 := fun hu => k180 hu a0
    let p5 := fun hu => k175 hu a2
    let p6 := of_not_ne (fun hu => k22 p4 p5 hu)
    let p7 := fun hu => k117 hu p6
    let p8 := of_not_ne (fun hu => k11 hu p3 p7)
    let p9 := fun hu => k118 p8 hu
    let p10 := fun hu => k263 hu a3
    let p11 := of_not_ne (fun hu => k43 p9 hu p10)
    let p12 := of_not_ne (fun hu => k282 a2 p3 p4 hu)
    let p13 := fun hu => k125 p12 hu
    let p14 := of_not_ne (fun hu => k44 a1 hu p13)
    k256 p11 p14
  have k305 : c 39 ≠ 0 → c 47 = 1 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k303 hu a0 a1 a2
    let p1 := fun hu => k299 hu a1 a2
    let p2 := fun hu => k301 hu a1 a2
    let p3 := of_not_ne (fun hu => k24 p1 p2 hu)
    let p4 := fun hu => k187 p3 hu
    let p5 := of_not_ne (fun hu => k38 p0 hu p4)
    let p6 := fun hu => k204 hu p5
    let p7 := fun hu => k273 hu
    let p8 := fun hu => k184 hu p3
    let p9 := of_not_ne (fun hu => k23 p7 hu p8)
    let p10 := fun hu => k304 hu a0 p9 a2
    let p11 := fun hu => k198 hu a1
    let p12 := fun hu => k158 hu a2
    let p13 := fun hu => k296 hu p10 p6 p11 p12
    let p14 := fun hu => k274 hu
    let p15 := fun hu => k291 hu a1 a2
    let p16 := of_not_ne (fun hu => k52 p14 hu p15)
    let p17 := fun hu => k233 hu p16
    let p18 := of_not_ne (fun hu => k34 p13 p17 hu)
    let p19 := fun hu => k202 hu p18
    let p20 := of_not_ne (fun hu => k27 hu p6 p19)
    let p21 := fun hu => k58 hu p20
    let p22 := fun hu => k232 p18 hu
    let p23 := of_not_ne (fun hu => k44 a0 hu p22)
    let p24 := fun hu => k62 hu p23
    let p25 := fun hu => k264 hu p16
    let p26 := fun hu => k190 p3 hu
    let p27 := of_not_ne (fun hu => k49 hu p25 p26)
    let p28 := fun hu => k106 hu p27
    let p29 := fun hu => k104 hu p5
    let p30 := of_not_ne (fun hu => k10 p28 p29 hu)
    let p31 := fun hu => k57 hu p30
    k2 p21 p24 p31
  have k306 : c 47 = 1 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k305 hu a0 a1)
    let p1 := fun hu => k255 hu p0
    let p2 := fun hu => k263 hu a1
    let p3 := of_not_ne (fun hu => k43 p1 hu p2)
    let p4 := fun hu => k259 p3 hu
    let p5 := fun hu => k61 hu p0
    let p6 := fun hu => k123 hu p0
    let p7 := fun hu => k274 hu
    let p8 := fun hu => k291 hu a0 a1
    let p9 := of_not_ne (fun hu => k52 p7 hu p8)
    let p10 := fun hu => k126 hu p9
    let p11 := of_not_ne (fun hu => k13 p6 p10 hu)
    let p12 := fun hu => k119 hu p3
    let p13 := fun hu => k158 hu a1
    let p14 := of_not_ne (fun hu => k295 p11 p12 hu p13)
    let p15 := fun hu => k206 hu p14
    let p16 := fun hu => k230 hu p0
    let p17 := fun hu => k233 hu p9
    let p18 := of_not_ne (fun hu => k34 p16 p17 hu)
    let p19 := fun hu => k202 hu p18
    let p20 := of_not_ne (fun hu => k27 p15 hu p19)
    let p21 := fun hu => k59 hu p20
    let p22 := of_not_ne (fun hu => k2 p5 p21 hu)
    let p23 := fun hu => k66 p22 hu
    let p24 := of_not_ne (fun hu => k50 hu p4 p23)
    let p25 := fun hu => k135 hu p24
    let p26 := fun hu => k264 hu p9
    let p27 := fun hu => k299 hu a0 a1
    let p28 := fun hu => k301 hu a0 a1
    let p29 := of_not_ne (fun hu => k24 p27 p28 hu)
    let p30 := fun hu => k190 p29 hu
    let p31 := of_not_ne (fun hu => k49 hu p26 p30)
    let p32 := fun hu => k106 hu p31
    let p33 := fun hu => k57 p22 hu
    let p34 := of_not_ne (fun hu => k10 p32 hu p33)
    let p35 := fun hu => k101 p34 hu
    let p36 := fun hu => k94 hu p31
    let p37 := fun hu => k98 hu a0
    let p38 := of_not_ne (fun hu => k7 p36 p37 hu)
    let p39 := fun hu => k87 p38 hu
    k16 p25 p35 p39
  have k307 : c 39 = 0 → c 24 ≠ 0 → c 29 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k255 hu a0
    let p1 := fun hu => k263 hu a3
    let p2 := of_not_ne (fun hu => k43 p0 hu p1)
    let p3 := fun hu => k259 p2 hu
    let p4 := fun hu => k61 hu a0
    let p5 := fun hu => k230 hu a0
    let p6 := of_not_ne (fun hu => k34 p5 a2 hu)
    let p7 := fun hu => k202 hu p6
    let p8 := of_not_ne (fun hu => k27 a1 hu p7)
    let p9 := fun hu => k59 hu p8
    let p10 := of_not_ne (fun hu => k2 p4 p9 hu)
    let p11 := fun hu => k66 p10 hu
    let p12 := of_not_ne (fun hu => k50 hu p3 p11)
    let p13 := fun hu => k135 hu p12
    let p14 := fun hu => k57 p10 hu
    let p15 := fun hu => k274 hu
    let p16 := fun hu => k234 p6 hu
    let p17 := of_not_ne (fun hu => k52 p15 hu p16)
    let p18 := fun hu => k126 hu p17
    let p19 := of_not_ne (fun hu => k294 p8 p3 p13 p14 hu p18 p1)
    let p20 := fun hu => k103 hu p19
    let p21 := of_not_ne (fun hu => k10 p20 hu p14)
    let p22 := fun hu => k101 p21 hu
    let p23 := fun hu => k306 hu a3
    let p24 := fun hu => k268 hu a3
    let p25 := of_not_ne (fun hu => k53 hu p23 p24)
    let p26 := fun hu => k97 hu p25
    let p27 := fun hu => k242 hu p12
    let p28 := fun hu => k247 hu a3
    let p29 := of_not_ne (fun hu => k36 p27 hu p28)
    let p30 := fun hu => k89 hu p29
    let p31 := of_not_ne (fun hu => k7 p26 p30 hu)
    let p32 := fun hu => k87 p31 hu
    k16 p13 p22 p32
  have k308 : c 28 = 2 → c 45 = 2 → c 36 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k270 hu
    let p1 := fun hu => k84 hu a1
    let p2 := of_not_ne (fun hu => k6 hu p0 p1)
    let p3 := fun hu => k67 hu p2
    let p4 := fun hu => k76 hu a0
    let p5 := of_not_ne (fun hu => k4 p3 hu p4)
    let p6 := fun hu => k229 a0 hu
    let p7 := of_not_ne (fun hu => k41 hu a2 p6)
    let p8 := fun hu => k130 hu p7
    let p9 := fun hu => k134 hu a1
    let p10 := of_not_ne (fun hu => k15 p8 hu p9)
    k70 p5 p10
  have k309 : c 41 = 2 → c 17 ≠ 2 → c 34 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k275 hu
    let p1 := fun hu => k149 hu a0
    let p2 := of_not_ne (fun hu => k18 hu p0 p1)
    let p3 := fun hu => k145 p2 hu
    let p4 := fun hu => k254 hu a0
    let p5 := of_not_ne (fun hu => k39 a2 hu p4)
    let p6 := fun hu => k166 hu p5
    k21 p3 p6 a1
  have k310 : c 41 = 1 → c 30 ≠ 2 → c 34 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k236 hu a0
    let p1 := of_not_ne (fun hu => k35 hu p0 a1)
    let p2 := fun hu => k209 hu p1
    let p3 := fun hu => k278 hu
    let p4 := fun hu => k253 hu a0
    let p5 := of_not_ne (fun hu => k39 a2 p4 hu)
    let p6 := fun hu => k212 hu p5
    k30 p2 p3 p6
  have k311 : c 45 = 2 → c 36 ≠ 1 → c 16 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k280 hu
    let p2 := fun hu => k251 hu a0
    let p3 := of_not_ne (fun hu => k37 hu p1 p2)
    let p4 := fun hu => k248 p3 hu
    let p5 := fun hu => k240 hu a0
    let p6 := fun hu => k160 a2 hu
    let p7 := fun hu => k310 hu p5 p6
    let p8 := of_not_ne (fun hu => k47 p4 p7 hu)
    let p9 := of_not_ne (fun hu => k309 p8 hu p6)
    let p10 := fun hu => k139 hu p9
    let p11 := of_not_ne (fun hu => k17 hu p0 p10)
    let p12 := fun hu => k141 p11 hu
    let p13 := fun hu => k162 a2 hu
    let p14 := fun hu => k170 p9 hu
    let p15 := of_not_ne (fun hu => k40 p13 hu p14)
    let p16 := fun hu => k226 hu p15
    let p17 := fun hu => k308 hu a0 a1
    k33 p12 p16 p17
  have k312 : c 41 = 2 → c 36 ≠ 1 → c 16 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k160 a2 hu
    let p2 := of_not_ne (fun hu => k309 a0 hu p1)
    let p3 := fun hu => k139 hu p2
    let p4 := of_not_ne (fun hu => k17 hu p0 p3)
    let p5 := fun hu => k141 p4 hu
    let p6 := fun hu => k162 a2 hu
    let p7 := fun hu => k170 p2 hu
    let p8 := of_not_ne (fun hu => k40 p6 hu p7)
    let p9 := fun hu => k226 hu p8
    let p10 := of_not_ne (fun hu => k33 p5 p9 hu)
    let p11 := fun hu => k229 p10 hu
    let p12 := of_not_ne (fun hu => k41 hu a1 p11)
    let p13 := fun hu => k130 hu p12
    let p14 := fun hu => k280 hu
    let p15 := fun hu => k249 hu a0
    let p16 := of_not_ne (fun hu => k37 hu p14 p15)
    let p17 := fun hu => k250 p16 hu
    let p18 := fun hu => k311 hu a1 a2
    let p19 := of_not_ne (fun hu => k51 p17 hu p18)
    let p20 := fun hu => k133 hu p19
    let p21 := fun hu => k239 hu p19
    let p22 := fun hu => k237 hu a0
    let p23 := of_not_ne (fun hu => k35 hu p21 p22)
    let p24 := fun hu => k80 hu p23
    let p25 := fun hu => k269 hu
    let p26 := of_not_ne (fun hu => k5 p24 p25 hu)
    let p27 := fun hu => k78 p26 hu
    k15 p13 p20 p27
  have k313 : c 28 = 0 → c 45 = 0 → c 36 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k74 hu a0
    let p1 := fun hu => k83 hu a1
    let p2 := fun hu => k270 hu
    let p3 := of_not_ne (fun hu => k6 p1 p2 hu)
    let p4 := fun hu => k68 hu p3
    let p5 := of_not_ne (fun hu => k4 p0 hu p4)
    let p6 := fun hu => k132 hu a1
    let p7 := fun hu => k228 a0 hu
    let p8 := of_not_ne (fun hu => k41 p7 a2 hu)
    let p9 := fun hu => k131 hu p8
    let p10 := of_not_ne (fun hu => k15 p6 hu p9)
    k70 p5 p10
  have k314 : c 28 = 1 → c 2 ≠ 2 → c 35 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k75 hu a0
    let p1 := of_not_ne (fun hu => k4 hu p0 a1)
    let p2 := fun hu => k72 p1 hu
    let p3 := fun hu => k277 hu
    let p4 := fun hu => k226 a0 hu
    let p5 := of_not_ne (fun hu => k40 a2 p4 hu)
    let p6 := fun hu => k192 hu p5
    k25 p2 p3 p6
  have k315 : c 30 ≠ 2 → c 36 ≠ 1 → c 16 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k160 a2 hu
    let p2 := fun hu => k310 hu a0 p1
    let p3 := fun hu => k312 hu a1 a2
    let p4 := of_not_ne (fun hu => k47 hu p2 p3)
    let p5 := fun hu => k235 hu p4
    let p6 := of_not_ne (fun hu => k35 p5 hu a0)
    let p7 := fun hu => k239 p6 hu
    let p8 := fun hu => k311 hu a1 a2
    let p9 := of_not_ne (fun hu => k51 hu p7 p8)
    let p10 := fun hu => k313 hu p9 a1
    let p11 := fun hu => k83 hu p9
    let p12 := fun hu => k270 hu
    let p13 := of_not_ne (fun hu => k6 p11 p12 hu)
    let p14 := fun hu => k68 hu p13
    let p15 := fun hu => k162 a2 hu
    let p16 := fun hu => k314 hu p14 p15
    let p17 := of_not_ne (fun hu => k33 p10 p16 hu)
    let p18 := fun hu => k142 hu p17
    let p19 := of_not_ne (fun hu => k17 hu p0 p18)
    let p20 := fun hu => k138 p19 hu
    let p21 := fun hu => k227 p17 hu
    let p22 := of_not_ne (fun hu => k40 p15 hu p21)
    let p23 := fun hu => k169 hu p22
    let p24 := fun hu => k148 hu p4
    let p25 := fun hu => k275 hu
    let p26 := of_not_ne (fun hu => k18 p24 p25 hu)
    let p27 := fun hu => k146 p26 hu
    k21 p20 p23 p27
  have k316 : c 17 = 2 → c 41 ≠ 2 → c 34 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k275 hu
    let p1 := fun hu => k146 hu a0
    let p2 := of_not_ne (fun hu => k18 hu p0 p1)
    let p3 := fun hu => k148 p2 hu
    let p4 := fun hu => k167 a0 hu
    let p5 := of_not_ne (fun hu => k39 a2 hu p4)
    let p6 := fun hu => k253 p5 hu
    k47 p3 p6 a1
  have k317 : c 28 = 0 → c 10 ≠ 0 → c 45 ≠ 2 → c 36 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k313 a0 hu a3
    let p1 := of_not_ne (fun hu => k51 p0 hu a2)
    let p2 := fun hu => k133 hu p1
    let p3 := fun hu => k228 a0 hu
    let p4 := of_not_ne (fun hu => k41 p3 a3 hu)
    let p5 := fun hu => k131 hu p4
    k15 a1 p2 p5
  have k318 : c 2 = 2 → c 10 ≠ 0 → c 45 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k270 hu
    let p1 := fun hu => k68 a0 hu
    let p2 := of_not_ne (fun hu => k6 hu p0 p1)
    let p3 := fun hu => k83 p2 hu
    let p4 := fun hu => k71 a0 hu
    let p5 := of_not_ne (fun hu => k15 a1 hu p4)
    let p6 := fun hu => k133 p5 hu
    k51 p3 p6 a2
  have k319 : c 36 ≠ 1 → c 16 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k269 hu
    let p2 := of_not_ne (fun hu => k315 hu a0 a1)
    let p3 := fun hu => k81 hu p2
    let p4 := of_not_ne (fun hu => k5 hu p1 p3)
    let p5 := fun hu => k77 p4 hu
    let p6 := fun hu => k311 hu a0 a1
    let p7 := fun hu => k317 hu p5 p6 a0
    let p8 := fun hu => k318 hu p5 p6
    let p9 := fun hu => k162 a1 hu
    let p10 := fun hu => k314 hu p8 p9
    let p11 := of_not_ne (fun hu => k33 p7 p10 hu)
    let p12 := fun hu => k142 hu p11
    let p13 := of_not_ne (fun hu => k17 hu p0 p12)
    let p14 := fun hu => k138 p13 hu
    let p15 := fun hu => k227 p11 hu
    let p16 := of_not_ne (fun hu => k40 p9 hu p15)
    let p17 := fun hu => k169 hu p16
    let p18 := fun hu => k312 hu a0 a1
    let p19 := fun hu => k160 a1 hu
    let p20 := fun hu => k316 hu p18 p19
    k21 p14 p17 p20
  have k320 : c 5 ≠ 1 → c 43 ≠ 1 → c 21 ≠ 2 → c 5 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k7 a3 a0 hu)
    let p1 := fun hu => k96 p0 hu
    let p2 := fun hu => k290 hu p1 a0
    let p3 := of_not_ne (fun hu => k24 hu p2 a2)
    let p4 := of_not_ne (fun hu => k49 hu a1 p1)
    k188 p3 p4
  have k321 : c 5 = 1 → c 42 ≠ 1 → c 31 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k89 a0 hu
    let p1 := of_not_ne (fun hu => k36 hu p0 a2)
    let p2 := fun hu => k241 p1 hu
    let p3 := fun hu => k91 a0 hu
    let p4 := fun hu => k319 p3 hu
    let p5 := fun hu => k276 hu
    let p6 := of_not_ne (fun hu => k20 p4 p5 hu)
    let p7 := fun hu => k164 p6 hu
    k48 p2 a1 p7
  have k322 : c 40 = 0 → c 39 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k221 hu a0
    let p1 := fun hu => k306 hu a2
    let p2 := fun hu => k268 hu a2
    let p3 := of_not_ne (fun hu => k53 hu p1 p2)
    let p4 := fun hu => k197 hu p3
    let p5 := fun hu => k153 hu a0
    let p6 := fun hu => k158 hu a2
    let p7 := of_not_ne (fun hu => k19 p5 hu p6)
    let p8 := fun hu => k151 p7 hu
    let p9 := of_not_ne (fun hu => k26 p4 p8 hu)
    let p10 := fun hu => k195 p9 hu
    let p11 := of_not_ne (fun hu => k32 p0 hu p10)
    let p12 := fun hu => k224 p11 hu
    let p13 := fun hu => k247 hu a2
    let p14 := fun hu => k321 hu p12 p13
    let p15 := fun hu => k273 hu
    let p16 := fun hu => k304 a0 a1 hu a2
    let p17 := of_not_ne (fun hu => k23 p15 p16 hu)
    let p18 := fun hu => k184 p17 hu
    let p19 := fun hu => k97 hu p3
    let p20 := of_not_ne (fun hu => k320 p14 hu p18 p19)
    let p21 := fun hu => k107 hu p20
    let p22 := of_not_ne (fun hu => k7 p19 p14 hu)
    let p23 := fun hu => k96 p22 hu
    let p24 := fun hu => k290 hu p23 p14
    let p25 := of_not_ne (fun hu => k24 hu p24 p18)
    let p26 := fun hu => k185 p25 hu
    let p27 := fun hu => k180 hu a0
    let p28 := fun hu => k176 hu p17
    let p29 := of_not_ne (fun hu => k22 p27 hu p28)
    let p30 := fun hu => k178 p29 hu
    let p31 := of_not_ne (fun hu => k38 p26 p30 hu)
    let p32 := fun hu => k105 hu p31
    let p33 := of_not_ne (fun hu => k10 hu p21 p32)
    let p34 := fun hu => k100 p33 hu
    let p35 := fun hu => k87 p22 hu
    let p36 := of_not_ne (fun hu => k16 p34 hu p35)
    let p37 := fun hu => k274 hu
    let p38 := fun hu => k264 p20 hu
    let p39 := of_not_ne (fun hu => k52 p37 p38 hu)
    let p40 := of_not_ne (fun hu => k283 p11 p20 hu p39 p6)
    let p41 := fun hu => k3 hu p40
    let p42 := fun hu => k263 hu a2
    let p43 := of_not_ne (fun hu => k300 p41 hu a1 p34 p32 p42)
    k136 p36 p43
  have k323 : c 43 = 1 → c 5 = 2 → c 39 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k107 hu a0
    let p1 := fun hu => k274 hu
    let p2 := fun hu => k264 a0 hu
    let p3 := of_not_ne (fun hu => k52 p1 p2 hu)
    let p4 := fun hu => k279 hu
    let p5 := fun hu => k217 hu p3
    let p6 := of_not_ne (fun hu => k31 hu p4 p5)
    let p7 := fun hu => k215 p6 hu
    let p8 := fun hu => k93 a1 hu
    let p9 := of_not_ne (fun hu => k42 p7 hu p8)
    let p10 := fun hu => k196 hu p9
    let p11 := fun hu => k158 hu a3
    let p12 := of_not_ne (fun hu => k284 a0 hu p3 p10 p11)
    let p13 := fun hu => k57 p12 hu
    let p14 := of_not_ne (fun hu => k10 hu p0 p13)
    let p15 := fun hu => k100 p14 hu
    let p16 := fun hu => k3 hu p12
    let p17 := fun hu => k263 hu a3
    let p18 := fun hu => k292 hu a2 p16 p17
    let p19 := fun hu => k66 p12 hu
    let p20 := of_not_ne (fun hu => k50 p18 hu p19)
    let p21 := fun hu => k136 hu p20
    let p22 := fun hu => k87 a1 hu
    k16 p15 p21 p22
  have k324 : c 24 = 1 → c 21 = 2 → c 40 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k204 a0 hu
    let p1 := fun hu => k187 a1 hu
    let p2 := of_not_ne (fun hu => k38 hu p0 p1)
    let p3 := fun hu => k177 hu p2
    let p4 := fun hu => k273 hu
    let p5 := fun hu => k184 hu a1
    let p6 := of_not_ne (fun hu => k23 p4 hu p5)
    let p7 := fun hu => k175 hu p6
    let p8 := fun hu => k207 a0 hu
    let p9 := of_not_ne (fun hu => k45 a2 p8 hu)
    let p10 := fun hu => k182 hu p9
    k22 p3 p7 p10
  have k325 : c 5 ≠ 1 → c 24 ≠ 0 → c 29 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k307 hu a1 a2 a3
    let p1 := fun hu => k322 hu p0 a3
    let p2 := fun hu => k306 hu a3
    let p3 := fun hu => k268 hu a3
    let p4 := of_not_ne (fun hu => k53 hu p2 p3)
    let p5 := fun hu => k97 hu p4
    let p6 := of_not_ne (fun hu => k7 p5 a0 hu)
    let p7 := fun hu => k323 hu p6 p0 a3
    let p8 := of_not_ne (fun hu => k320 a0 p7 hu p5)
    let p9 := fun hu => k324 hu p8 p1
    let p10 := of_not_ne (fun hu => k27 a1 p9 hu)
    let p11 := fun hu => k208 p10 hu
    let p12 := fun hu => k158 hu a3
    let p13 := of_not_ne (fun hu => k302 p1 p11 a1 a2 hu p12)
    let p14 := fun hu => k196 p13 hu
    let p15 := fun hu => k93 p6 hu
    let p16 := of_not_ne (fun hu => k42 hu p14 p15)
    let p17 := fun hu => k215 hu p16
    let p18 := fun hu => k279 hu
    let p19 := fun hu => k202 p10 hu
    let p20 := of_not_ne (fun hu => k34 hu a2 p19)
    let p21 := fun hu => k218 hu p20
    let p22 := fun hu => k194 p13 hu
    let p23 := of_not_ne (fun hu => k32 p21 p22 hu)
    let p24 := fun hu => k214 hu p23
    k31 p17 p18 p24
  have k326 : c 33 = 0 → c 19 ≠ 1 → c 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k273 hu
    let p1 := fun hu => k185 hu a0
    let p2 := of_not_ne (fun hu => k24 p1 hu a2)
    let p3 := fun hu => k183 hu p2
    let p4 := fun hu => k177 hu a0
    let p5 := of_not_ne (fun hu => k22 p4 a1 hu)
    let p6 := fun hu => k176 p5 hu
    k23 p0 p3 p6
  have k327 : c 41 ≠ 2 → c 17 = 2 → c 30 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k275 hu
    let p1 := fun hu => k146 hu a1
    let p2 := of_not_ne (fun hu => k18 hu p0 p1)
    let p3 := fun hu => k148 p2 hu
    let p4 := of_not_ne (fun hu => k47 p3 hu a0)
    let p5 := fun hu => k236 hu p4
    let p6 := of_not_ne (fun hu => k316 a1 a0 hu)
    let p7 := fun hu => k211 hu p6
    let p8 := fun hu => k278 hu
    let p9 := of_not_ne (fun hu => k30 p7 p8 hu)
    let p10 := fun hu => k210 p9 hu
    k35 a2 p5 p10
  have k328 : c 41 = 2 → c 30 ≠ 0 → c 45 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k280 hu
    let p1 := fun hu => k249 hu a0
    let p2 := of_not_ne (fun hu => k37 hu p0 p1)
    let p3 := fun hu => k250 p2 hu
    let p4 := fun hu => k237 hu a0
    let p5 := of_not_ne (fun hu => k35 a1 hu p4)
    let p6 := fun hu => k239 p5 hu
    k51 p3 p6 a2
  have k329 : c 30 ≠ 0 → c 17 ≠ 0 → c 45 ≠ 2 → c 34 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k328 hu a0 a2
    let p1 := fun hu => k327 p0 hu a0
    let p2 := of_not_ne (fun hu => k21 a1 hu p1)
    let p3 := fun hu => k166 p2 hu
    let p4 := of_not_ne (fun hu => k39 hu p3 a3)
    let p5 := fun hu => k252 p4 hu
    let p6 := of_not_ne (fun hu => k47 p5 hu p0)
    let p7 := fun hu => k236 hu p6
    let p8 := fun hu => k211 hu p4
    let p9 := fun hu => k278 hu
    let p10 := of_not_ne (fun hu => k30 p8 p9 hu)
    let p11 := fun hu => k210 p10 hu
    k35 a0 p7 p11
  have k330 : c 10 ≠ 0 → c 45 ≠ 2 → c 28 ≠ 1 → c 36 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k317 hu a0 a1 a3
    let p2 := of_not_ne (fun hu => k33 p1 a2 hu)
    let p3 := fun hu => k142 hu p2
    let p4 := of_not_ne (fun hu => k17 hu p0 p3)
    let p5 := fun hu => k138 p4 hu
    let p6 := fun hu => k319 a3 hu
    let p7 := fun hu => k276 hu
    let p8 := of_not_ne (fun hu => k20 p6 p7 hu)
    let p9 := fun hu => k161 p8 hu
    let p10 := of_not_ne (fun hu => k329 hu p5 a1 p9)
    let p11 := fun hu => k238 p10 hu
    let p12 := of_not_ne (fun hu => k51 p11 hu a1)
    let p13 := fun hu => k133 hu p12
    let p14 := fun hu => k80 hu p10
    let p15 := fun hu => k269 hu
    let p16 := of_not_ne (fun hu => k5 p14 p15 hu)
    let p17 := fun hu => k78 p16 hu
    k15 a0 p13 p17
  have k331 : c 45 ≠ 2 → c 28 ≠ 1 → c 36 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k330 hu a0 a1 a2)
    let p1 := fun hu => k132 p0 hu
    let p2 := of_not_ne (fun hu => k51 p1 hu a0)
    let p3 := fun hu => k239 hu p2
    let p4 := fun hu => k77 hu p0
    let p5 := fun hu => k269 hu
    let p6 := of_not_ne (fun hu => k5 p4 p5 hu)
    let p7 := fun hu => k81 p6 hu
    let p8 := of_not_ne (fun hu => k35 hu p3 p7)
    let p9 := fun hu => k235 p8 hu
    let p10 := fun hu => k130 p0 hu
    let p11 := of_not_ne (fun hu => k41 p10 a2 hu)
    let p12 := fun hu => k229 hu p11
    let p13 := of_not_ne (fun hu => k33 hu a1 p12)
    let p14 := fun hu => k225 p13 hu
    let p15 := fun hu => k319 a2 hu
    let p16 := fun hu => k276 hu
    let p17 := of_not_ne (fun hu => k20 p15 p16 hu)
    let p18 := fun hu => k163 p17 hu
    let p19 := of_not_ne (fun hu => k40 p14 hu p18)
    let p20 := fun hu => k169 hu p19
    let p21 := fun hu => k141 hu p13
    let p22 := fun hu => k272 hu
    let p23 := of_not_ne (fun hu => k17 p21 p22 hu)
    let p24 := fun hu => k139 p23 hu
    let p25 := of_not_ne (fun hu => k21 hu p20 p24)
    let p26 := fun hu => k165 p25 hu
    let p27 := fun hu => k310 hu p7 p26
    let p28 := fun hu => k309 hu p24 p26
    k47 p9 p27 p28
  have k332 : c 28 ≠ 1 → c 36 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k280 hu
    let p1 := of_not_ne (fun hu => k331 hu a0 a1)
    let p2 := fun hu => k251 hu p1
    let p3 := of_not_ne (fun hu => k37 hu p0 p2)
    let p4 := fun hu => k248 p3 hu
    let p5 := fun hu => k240 hu p1
    let p6 := fun hu => k308 hu p1 a1
    let p7 := of_not_ne (fun hu => k33 hu a0 p6)
    let p8 := fun hu => k225 p7 hu
    let p9 := fun hu => k319 a1 hu
    let p10 := fun hu => k276 hu
    let p11 := of_not_ne (fun hu => k20 p9 p10 hu)
    let p12 := fun hu => k163 p11 hu
    let p13 := of_not_ne (fun hu => k40 p8 hu p12)
    let p14 := fun hu => k169 hu p13
    let p15 := fun hu => k141 hu p7
    let p16 := fun hu => k272 hu
    let p17 := of_not_ne (fun hu => k17 p15 p16 hu)
    let p18 := fun hu => k139 p17 hu
    let p19 := of_not_ne (fun hu => k21 hu p14 p18)
    let p20 := fun hu => k165 p19 hu
    let p21 := fun hu => k310 hu p5 p20
    let p22 := fun hu => k309 hu p18 p20
    k47 p4 p21 p22
  have k333 : c 36 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k332 hu a0)
    let p1 := fun hu => k75 hu p0
    let p2 := fun hu => k226 p0 hu
    let p3 := fun hu => k319 a0 hu
    let p4 := fun hu => k276 hu
    let p5 := of_not_ne (fun hu => k20 p3 p4 hu)
    let p6 := fun hu => k163 p5 hu
    let p7 := of_not_ne (fun hu => k40 hu p2 p6)
    let p8 := fun hu => k191 hu p7
    let p9 := fun hu => k277 hu
    let p10 := of_not_ne (fun hu => k25 p8 p9 hu)
    let p11 := fun hu => k73 hu p10
    let p12 := of_not_ne (fun hu => k4 hu p1 p11)
    let p13 := fun hu => k69 p12 hu
    let p14 := fun hu => k168 hu p7
    let p15 := fun hu => k67 p12 hu
    let p16 := fun hu => k270 hu
    let p17 := of_not_ne (fun hu => k6 p15 p16 hu)
    let p18 := fun hu => k84 p17 hu
    let p19 := fun hu => k161 p5 hu
    let p20 := of_not_ne (fun hu => k329 hu p14 p18 p19)
    let p21 := fun hu => k238 p20 hu
    let p22 := of_not_ne (fun hu => k51 p21 hu p18)
    let p23 := fun hu => k133 hu p22
    let p24 := fun hu => k80 hu p20
    let p25 := fun hu => k269 hu
    let p26 := of_not_ne (fun hu => k5 p24 p25 hu)
    let p27 := fun hu => k78 p26 hu
    k15 p13 p23 p27
  have k334 : c 5 = 1 → False := fun a0 =>
    let p0 := fun hu => k91 a0 hu
    k333 p0
  have k335 : c 29 ≠ 1 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k334 hu
    let p1 := of_not_ne (fun hu => k325 p0 hu a0 a1)
    let p2 := fun hu => k58 hu p1
    let p3 := fun hu => k200 p1 hu
    let p4 := of_not_ne (fun hu => k34 p3 a0 hu)
    let p5 := fun hu => k232 p4 hu
    let p6 := fun hu => k206 p1 hu
    let p7 := fun hu => k274 hu
    let p8 := fun hu => k234 p4 hu
    let p9 := of_not_ne (fun hu => k52 p7 hu p8)
    let p10 := fun hu => k126 hu p9
    let p11 := fun hu => k158 hu a1
    let p12 := fun hu => k297 hu p5 p6 p10 p11
    let p13 := fun hu => k263 hu a1
    let p14 := of_not_ne (fun hu => k43 hu p12 p13)
    let p15 := fun hu => k255 p14 hu
    let p16 := of_not_ne (fun hu => k44 p15 hu p5)
    let p17 := fun hu => k62 hu p16
    let p18 := of_not_ne (fun hu => k2 p2 p17 hu)
    let p19 := fun hu => k264 hu p9
    let p20 := fun hu => k306 hu a1
    let p21 := fun hu => k268 hu a1
    let p22 := of_not_ne (fun hu => k53 hu p20 p21)
    let p23 := fun hu => k97 hu p22
    let p24 := of_not_ne (fun hu => k7 p23 p0 hu)
    let p25 := fun hu => k96 p24 hu
    let p26 := of_not_ne (fun hu => k49 hu p19 p25)
    let p27 := fun hu => k106 hu p26
    let p28 := fun hu => k203 p1 hu
    let p29 := of_not_ne (fun hu => k320 p0 p19 hu p23)
    let p30 := fun hu => k187 p29 hu
    let p31 := of_not_ne (fun hu => k38 p28 hu p30)
    let p32 := fun hu => k104 hu p31
    let p33 := of_not_ne (fun hu => k10 p27 p32 hu)
    k57 p18 p33
  have k336 : c 48 = 2 → False := fun a0 =>
    let p0 := fun hu => k306 hu a0
    let p1 := fun hu => k268 hu a0
    let p2 := of_not_ne (fun hu => k53 hu p0 p1)
    let p3 := fun hu => k197 hu p2
    let p4 := fun hu => k279 hu
    let p5 := fun hu => k274 hu
    let p6 := of_not_ne (fun hu => k335 hu a0)
    let p7 := fun hu => k233 p6 hu
    let p8 := of_not_ne (fun hu => k52 p5 p7 hu)
    let p9 := fun hu => k217 hu p8
    let p10 := of_not_ne (fun hu => k31 hu p4 p9)
    let p11 := fun hu => k215 p10 hu
    let p12 := fun hu => k97 hu p2
    let p13 := fun hu => k334 hu
    let p14 := of_not_ne (fun hu => k7 p12 p13 hu)
    let p15 := fun hu => k93 p14 hu
    let p16 := of_not_ne (fun hu => k42 p11 hu p15)
    let p17 := fun hu => k196 hu p16
    let p18 := fun hu => k213 p10 hu
    let p19 := fun hu => k219 hu p6
    let p20 := of_not_ne (fun hu => k32 p18 p19 hu)
    let p21 := fun hu => k195 hu p20
    k26 p3 p17 p21
  have k337 : c 39 = 2 → c 24 = 0 → c 5 = 2 → c 24 ≠ 1 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k125 hu a0
    let p1 := of_not_ne (fun hu => k13 hu a4 p0)
    let p2 := fun hu => k109 hu p1
    let p3 := fun hu => k206 a1 hu
    let p4 := fun hu => k274 hu
    let p5 := fun hu => k200 a1 hu
    let p6 := fun hu => k232 hu a0
    let p7 := of_not_ne (fun hu => k34 p5 hu p6)
    let p8 := fun hu => k233 p7 hu
    let p9 := of_not_ne (fun hu => k52 p4 p8 hu)
    let p10 := fun hu => k285 hu a3 p9
    let p11 := of_not_ne (fun hu => k45 p3 hu p10)
    let p12 := fun hu => k279 hu
    let p13 := fun hu => k217 hu p9
    let p14 := of_not_ne (fun hu => k31 hu p12 p13)
    let p15 := fun hu => k213 p14 hu
    let p16 := fun hu => k215 p14 hu
    let p17 := fun hu => k93 a2 hu
    let p18 := of_not_ne (fun hu => k42 p16 hu p17)
    let p19 := fun hu => k196 hu p18
    let p20 := of_not_ne (fun hu => k286 p11 p15 p19 hu)
    let p21 := fun hu => k114 hu p20
    let p22 := of_not_ne (fun hu => k11 p2 hu p21)
    let p23 := fun hu => k119 p22 hu
    let p24 := fun hu => k257 hu a0
    let p25 := of_not_ne (fun hu => k43 hu p23 p24)
    let p26 := fun hu => k219 hu p7
    let p27 := of_not_ne (fun hu => k32 p15 p26 hu)
    let p28 := fun hu => k195 hu p27
    let p29 := of_not_ne (fun hu => k26 hu p19 p28)
    let p30 := fun hu => k197 p29 hu
    let p31 := fun hu => k99 a2 hu
    let p32 := of_not_ne (fun hu => k53 p30 hu p31)
    let p33 := fun hu => k267 p32 hu
    let p34 := fun hu => k336 hu
    let p35 := of_not_ne (fun hu => k54 hu p33 p34)
    k261 p25 p35
  have k338 : c 48 = 1 → c 38 ≠ 0 → c 44 ≠ 1 → c 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k246 hu a0
    let p1 := of_not_ne (fun hu => k36 hu p0 a3)
    let p2 := fun hu => k242 p1 hu
    let p3 := fun hu => k262 hu a0
    let p4 := of_not_ne (fun hu => k43 a1 p3 hu)
    let p5 := fun hu => k260 p4 hu
    k50 p2 a2 p5
  have k339 : c 15 = 2 → c 23 ≠ 1 → c 27 ≠ 2 → c 40 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k152 a0 hu
    let p1 := of_not_ne (fun hu => k26 hu a1 p0)
    let p2 := fun hu => k193 p1 hu
    let p3 := fun hu => k155 a0 hu
    let p4 := of_not_ne (fun hu => k45 a3 hu p3)
    let p5 := fun hu => k222 hu p4
    k32 p2 p5 a2
  have k340 : c 24 = 0 → c 1 ≠ 2 → c 5 = 2 → c 24 ≠ 1 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k58 hu a0
    let p1 := of_not_ne (fun hu => k2 p0 hu a1)
    let p2 := fun hu => k62 p1 hu
    let p3 := fun hu => k337 hu a0 a2 a3 a4
    let p4 := of_not_ne (fun hu => k44 hu p2 p3)
    let p5 := fun hu => k123 hu p4
    let p6 := of_not_ne (fun hu => k13 p5 a4 hu)
    let p7 := fun hu => k255 hu p4
    let p8 := fun hu => k65 p1 hu
    let p9 := fun hu => k90 a2 hu
    let p10 := fun hu => k338 hu p7 p8 p9
    let p11 := fun hu => k336 hu
    let p12 := of_not_ne (fun hu => k54 hu p10 p11)
    let p13 := fun hu => k156 hu p12
    let p14 := fun hu => k266 hu p12
    let p15 := fun hu => k99 a2 hu
    let p16 := of_not_ne (fun hu => k53 p14 hu p15)
    let p17 := fun hu => k198 hu p16
    let p18 := fun hu => k200 a0 hu
    let p19 := fun hu => k274 hu
    let p20 := fun hu => k127 p6 hu
    let p21 := of_not_ne (fun hu => k52 p19 hu p20)
    let p22 := fun hu => k233 hu p21
    let p23 := of_not_ne (fun hu => k34 p18 p22 hu)
    let p24 := fun hu => k220 hu p23
    let p25 := fun hu => k206 a0 hu
    let p26 := fun hu => k339 hu p17 p24 p25
    let p27 := of_not_ne (fun hu => k19 p13 hu p26)
    let p28 := fun hu => k113 hu p27
    k295 p6 p28 p25 p26
  have k341 : c 23 ≠ 1 → c 15 ≠ 2 → c 40 ≠ 0 → c 40 ≠ 2 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k45 a2 hu a3)
    let p1 := of_not_ne (fun hu => k286 p0 hu a0 a1)
    let p2 := fun hu => k213 hu p1
    let p3 := fun hu => k279 hu
    let p4 := of_not_ne (fun hu => k31 p2 p3 hu)
    let p5 := fun hu => k274 hu
    let p6 := of_not_ne (fun hu => k302 a2 a3 a4 hu a0 a1)
    let p7 := fun hu => k233 p6 hu
    let p8 := of_not_ne (fun hu => k52 p5 p7 hu)
    k217 p4 p8
  have k342 : c 26 = 2 → c 27 ≠ 1 → c 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k214 a0 hu
    let p1 := of_not_ne (fun hu => k32 hu a1 p0)
    let p2 := fun hu => k218 p1 hu
    let p3 := fun hu => k274 hu
    let p4 := fun hu => k217 a0 hu
    let p5 := of_not_ne (fun hu => k52 p3 hu p4)
    let p6 := fun hu => k233 hu p5
    k34 p2 p6 a2
  have k343 : c 39 = 2 → c 38 ≠ 0 → c 7 ≠ 2 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k125 hu a0
    let p1 := of_not_ne (fun hu => k13 hu a3 p0)
    let p2 := fun hu => k109 hu p1
    let p3 := fun hu => k257 hu a0
    let p4 := of_not_ne (fun hu => k43 a1 hu p3)
    let p5 := fun hu => k119 hu p4
    k11 p2 p5 a2
  have k344 : c 39 = 1 → c 44 ≠ 1 → c 38 ≠ 0 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k62 hu a0
    let p1 := of_not_ne (fun hu => k2 hu p0 a3)
    let p2 := fun hu => k64 p1 hu
    let p3 := fun hu => k256 hu a0
    let p4 := of_not_ne (fun hu => k43 a2 p3 hu)
    let p5 := fun hu => k260 p4 hu
    k50 p2 a1 p5
  have k345 : c 39 = 0 → c 29 ≠ 2 → c 8 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k274 hu
    let p1 := fun hu => k230 hu a0
    let p2 := of_not_ne (fun hu => k34 p1 hu a1)
    let p3 := fun hu => k233 p2 hu
    let p4 := fun hu => k123 hu a0
    let p5 := of_not_ne (fun hu => k13 p4 a2 hu)
    let p6 := fun hu => k127 p5 hu
    k52 p0 p3 p6
  have k346 : c 23 = 1 → c 29 ≠ 2 → c 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k279 hu
    let p1 := fun hu => k194 a0 hu
    let p2 := fun hu => k342 hu p1 a1
    let p3 := of_not_ne (fun hu => k31 hu p0 p2)
    let p4 := fun hu => k196 a0 hu
    let p5 := of_not_ne (fun hu => k42 hu p4 a2)
    k215 p3 p5
  have k347 : c 48 = 1 → c 23 ≠ 1 → c 40 ≠ 2 → c 24 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k157 hu a0
    let p1 := fun hu => k267 hu a0
    let p2 := of_not_ne (fun hu => k53 hu p1 a4)
    let p3 := fun hu => k197 hu p2
    let p4 := of_not_ne (fun hu => k26 p3 a1 hu)
    let p5 := fun hu => k152 hu p4
    let p6 := of_not_ne (fun hu => k19 hu p0 p5)
    let p7 := of_not_ne (fun hu => k341 a1 p5 hu a2 a3)
    k153 p6 p7
  have k348 : c 43 = 0 → c 33 = 1 → c 20 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k106 hu a0
    let p1 := fun hu => k104 hu a1
    let p2 := of_not_ne (fun hu => k10 p0 p1 hu)
    let p3 := fun hu => k57 hu p2
    let p4 := fun hu => k94 hu a0
    let p5 := fun hu => k334 hu
    let p6 := of_not_ne (fun hu => k7 p4 p5 hu)
    let p7 := fun hu => k204 hu a1
    let p8 := fun hu => k121 hu a2
    let p9 := fun hu => k340 hu p3 p6 p7 p8
    let p10 := of_not_ne (fun hu => k27 p9 p7 hu)
    let p11 := fun hu => k202 p10 hu
    let p12 := fun hu => k345 hu p11 p8
    let p13 := fun hu => k93 p6 hu
    let p14 := fun hu => k346 hu p11 p13
    let p15 := fun hu => k208 p10 hu
    let p16 := fun hu => k99 p6 hu
    let p17 := fun hu => k347 hu p14 p15 p9 p16
    let p18 := fun hu => k336 hu
    let p19 := of_not_ne (fun hu => k54 hu p17 p18)
    let p20 := fun hu => k245 hu p19
    let p21 := fun hu => k90 p6 hu
    let p22 := of_not_ne (fun hu => k36 p20 hu p21)
    let p23 := fun hu => k243 p22 hu
    let p24 := fun hu => k261 hu p19
    let p25 := fun hu => k344 hu p23 p24 p3
    let p26 := of_not_ne (fun hu => k44 p12 p25 hu)
    let p27 := of_not_ne (fun hu => k343 p26 p24 hu p8)
    let p28 := fun hu => k12 hu p27
    let p29 := fun hu => k125 hu p26
    let p30 := of_not_ne (fun hu => k282 a2 p28 hu p29)
    let p31 := fun hu => k114 p27 hu
    let p32 := of_not_ne (fun hu => k341 p14 p31 hu p15 p9)
    k180 p30 p32
  have k349 : c 5 = 2 → c 7 ≠ 2 → c 23 ≠ 1 → c 24 = 2 → c 39 ≠ 0 → c 40 ≠ 2 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k29 hu a3
    let p1 := fun hu => k99 a0 hu
    let p2 := fun hu => k347 hu a2 a5 p0 p1
    let p3 := fun hu => k336 hu
    let p4 := of_not_ne (fun hu => k54 hu p2 p3)
    let p5 := fun hu => k261 hu p4
    let p6 := fun hu => k343 hu p5 a1 a6
    let p7 := of_not_ne (fun hu => k44 a4 hu p6)
    let p8 := fun hu => k245 hu p4
    let p9 := fun hu => k90 a0 hu
    let p10 := of_not_ne (fun hu => k36 p8 hu p9)
    let p11 := fun hu => k243 p10 hu
    let p12 := fun hu => k60 hu a3
    k344 p7 p11 p5 p12
  have k350 : c 38 ≠ 0 → c 11 ≠ 0 → c 7 ≠ 2 → c 1 ≠ 2 → c 39 ≠ 0 → c 6 ≠ 1 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k343 hu a0 a2 a6
    let p1 := of_not_ne (fun hu => k44 a4 hu p0)
    let p2 := fun hu => k62 hu p1
    let p3 := of_not_ne (fun hu => k2 hu p2 a3)
    let p4 := fun hu => k55 p3 hu
    let p5 := of_not_ne (fun hu => k10 p4 a5 hu)
    let p6 := of_not_ne (fun hu => k344 p1 hu a0 a3)
    let p7 := fun hu => k136 hu p6
    let p8 := of_not_ne (fun hu => k16 a1 p7 hu)
    k102 p5 p8
  have k351 : c 23 ≠ 1 → c 24 = 2 → c 40 ≠ 2 → c 43 = 1 → c 6 ≠ 1 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k95 hu a3
    let p1 := fun hu => k60 hu a1
    let p2 := fun hu => k274 hu
    let p3 := fun hu => k264 a3 hu
    let p4 := of_not_ne (fun hu => k52 p2 p3 hu)
    let p5 := of_not_ne (fun hu => k284 a3 p1 p4 a0 hu)
    let p6 := fun hu => k114 hu p5
    let p7 := fun hu => k202 a1 hu
    let p8 := fun hu => k345 hu p7 a5
    let p9 := fun hu => k349 hu p6 a0 a1 p8 a2 a5
    let p10 := of_not_ne (fun hu => k7 hu p0 p9)
    let p11 := fun hu => k86 p10 hu
    let p12 := of_not_ne (fun hu => k350 hu p11 p6 p1 p8 a4 a5)
    let p13 := fun hu => k258 p12 hu
    let p14 := fun hu => k88 p10 hu
    let p15 := fun hu => k261 p12 hu
    let p16 := fun hu => k336 hu
    let p17 := of_not_ne (fun hu => k54 p15 hu p16)
    let p18 := fun hu => k246 hu p17
    let p19 := of_not_ne (fun hu => k36 p14 p18 hu)
    let p20 := fun hu => k244 p19 hu
    let p21 := of_not_ne (fun hu => k50 p13 hu p20)
    let p22 := fun hu => k65 hu p21
    let p23 := of_not_ne (fun hu => k2 hu p22 p1)
    let p24 := fun hu => k55 p23 hu
    let p25 := fun hu => k136 hu p21
    let p26 := of_not_ne (fun hu => k16 p11 p25 hu)
    let p27 := fun hu => k102 hu p26
    k10 p24 a4 p27
  have k352 : c 44 = 1 → c 11 ≠ 0 → c 1 ≠ 2 → c 6 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k65 hu a0
    let p1 := of_not_ne (fun hu => k2 hu p0 a2)
    let p2 := fun hu => k55 p1 hu
    let p3 := fun hu => k136 hu a0
    let p4 := of_not_ne (fun hu => k16 a1 p3 hu)
    let p5 := fun hu => k102 hu p4
    k10 p2 a3 p5
  have k353 : c 48 = 1 → c 31 ≠ 0 → c 11 ≠ 0 → c 1 ≠ 2 → c 39 ≠ 0 → c 6 ≠ 1 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k352 hu a2 a3 a5
    let p1 := fun hu => k246 hu a0
    let p2 := of_not_ne (fun hu => k36 a1 p1 hu)
    let p3 := fun hu => k244 p2 hu
    let p4 := of_not_ne (fun hu => k50 hu p0 p3)
    let p5 := fun hu => k258 hu p4
    let p6 := of_not_ne (fun hu => k350 p5 a2 hu a3 a4 a5 a6)
    let p7 := fun hu => k262 hu a0
    let p8 := of_not_ne (fun hu => k43 p5 p7 hu)
    k120 p6 p8
  have k354 : c 24 = 2 → c 40 ≠ 2 → c 43 = 1 → c 6 ≠ 1 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k95 hu a2
    let p1 := of_not_ne (fun hu => k351 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => k202 a0 hu
    let p3 := of_not_ne (fun hu => k346 p1 p2 hu)
    let p4 := fun hu => k93 hu p3
    let p5 := of_not_ne (fun hu => k7 hu p0 p4)
    let p6 := fun hu => k88 p5 hu
    let p7 := fun hu => k86 p5 hu
    let p8 := fun hu => k60 hu a0
    let p9 := fun hu => k345 hu p2 a4
    let p10 := fun hu => k353 hu p6 p7 p8 p9 a3 a4
    let p11 := fun hu => k336 hu
    let p12 := of_not_ne (fun hu => k54 hu p10 p11)
    let p13 := fun hu => k261 hu p12
    let p14 := of_not_ne (fun hu => k350 p13 p7 hu p8 p9 a3 a4)
    let p15 := fun hu => k156 hu p12
    let p16 := fun hu => k151 hu p1
    let p17 := of_not_ne (fun hu => k19 p15 p16 hu)
    k114 p14 p17
  have k355 : c 33 = 1 → c 21 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k274 hu
    let p1 := fun hu => k273 hu
    let p2 := fun hu => k184 hu a1
    let p3 := of_not_ne (fun hu => k23 p1 hu p2)
    let p4 := fun hu => k348 hu a0 p3
    let p5 := fun hu => k190 a1 hu
    let p6 := of_not_ne (fun hu => k49 p4 hu p5)
    let p7 := fun hu => k264 p6 hu
    let p8 := of_not_ne (fun hu => k52 p0 p7 hu)
    let p9 := fun hu => k234 hu p8
    let p10 := fun hu => k121 hu p3
    let p11 := fun hu => k345 hu p9 p10
    let p12 := fun hu => k204 hu a0
    let p13 := fun hu => k285 hu p12 p8
    let p14 := fun hu => k104 hu a0
    let p15 := fun hu => k354 hu p13 p6 p14 p10
    let p16 := of_not_ne (fun hu => k27 hu p12 p15)
    let p17 := fun hu => k200 p16 hu
    let p18 := of_not_ne (fun hu => k34 p17 hu p9)
    let p19 := fun hu => k231 p18 hu
    let p20 := of_not_ne (fun hu => k44 p11 p19 hu)
    let p21 := fun hu => k334 hu
    let p22 := fun hu => k337 p20 p16 hu p12 p10
    let p23 := of_not_ne (fun hu => k7 hu p21 p22)
    let p24 := fun hu => k88 p23 hu
    let p25 := fun hu => k86 p23 hu
    let p26 := fun hu => k63 hu p20
    let p27 := fun hu => k353 hu p24 p25 p26 p11 p14 p10
    let p28 := fun hu => k336 hu
    let p29 := of_not_ne (fun hu => k54 hu p27 p28)
    let p30 := fun hu => k261 hu p29
    let p31 := of_not_ne (fun hu => k343 p20 p30 hu p10)
    let p32 := fun hu => k156 hu p29
    let p33 := fun hu => k206 p16 hu
    let p34 := of_not_ne (fun hu => k45 p33 hu p13)
    let p35 := fun hu => k154 hu p34
    let p36 := of_not_ne (fun hu => k19 p32 p35 hu)
    k114 p31 p36
  have k356 : c 5 = 0 → c 39 ≠ 0 → c 1 ≠ 2 → c 21 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k88 a0 hu
    let p1 := fun hu => k86 a0 hu
    let p2 := fun hu => k94 a0 hu
    let p3 := fun hu => k190 a3 hu
    let p4 := of_not_ne (fun hu => k49 p2 hu p3)
    let p5 := fun hu => k107 hu p4
    let p6 := fun hu => k273 hu
    let p7 := fun hu => k184 hu a3
    let p8 := of_not_ne (fun hu => k23 p6 hu p7)
    let p9 := fun hu => k121 hu p8
    let p10 := fun hu => k353 hu p0 p1 a2 a1 p5 p9
    let p11 := fun hu => k336 hu
    let p12 := of_not_ne (fun hu => k54 hu p10 p11)
    let p13 := fun hu => k261 hu p12
    let p14 := fun hu => k355 hu a3
    let p15 := fun hu => k187 a3 hu
    let p16 := of_not_ne (fun hu => k38 hu p14 p15)
    let p17 := fun hu => k177 hu p16
    let p18 := fun hu => k175 hu p8
    let p19 := of_not_ne (fun hu => k22 p17 p18 hu)
    let p20 := fun hu => k117 hu p19
    k350 p13 p1 p20 a2 a1 p5 p9
  have k357 : c 23 = 1 → c 37 ≠ 2 → c 27 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k194 a0 hu
    let p1 := of_not_ne (fun hu => k32 a2 p0 hu)
    let p2 := of_not_ne (fun hu => k346 a0 hu a1)
    k220 p1 p2
  have k358 : c 1 ≠ 2 → c 24 = 1 → c 21 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k59 hu a1
    let p1 := of_not_ne (fun hu => k2 hu p0 a0)
    let p2 := fun hu => k61 p1 hu
    let p3 := fun hu => k356 hu p2 a0 a2
    let p4 := fun hu => k334 hu
    let p5 := of_not_ne (fun hu => k7 p3 p4 hu)
    let p6 := fun hu => k93 p5 hu
    let p7 := of_not_ne (fun hu => k324 a1 a2 hu)
    let p8 := fun hu => k221 hu p7
    let p9 := fun hu => k357 hu p6 p8
    let p10 := fun hu => k46 p7 hu
    let p11 := fun hu => k28 hu a1
    let p12 := fun hu => k99 p5 hu
    let p13 := fun hu => k347 hu p9 p10 p11 p12
    let p14 := fun hu => k201 a1 hu
    let p15 := fun hu => k335 p14 hu
    let p16 := of_not_ne (fun hu => k54 hu p13 p15)
    let p17 := fun hu => k261 hu p16
    let p18 := fun hu => k204 a1 hu
    let p19 := fun hu => k187 a2 hu
    let p20 := of_not_ne (fun hu => k38 hu p18 p19)
    let p21 := fun hu => k177 hu p20
    let p22 := fun hu => k273 hu
    let p23 := fun hu => k184 hu a2
    let p24 := of_not_ne (fun hu => k23 p22 hu p23)
    let p25 := fun hu => k175 hu p24
    let p26 := of_not_ne (fun hu => k22 p21 p25 hu)
    let p27 := fun hu => k117 hu p26
    let p28 := fun hu => k121 hu p24
    let p29 := fun hu => k343 hu p17 p27 p28
    let p30 := of_not_ne (fun hu => k44 p2 hu p29)
    let p31 := fun hu => k245 hu p16
    let p32 := fun hu => k90 p5 hu
    let p33 := of_not_ne (fun hu => k36 p31 hu p32)
    let p34 := fun hu => k243 p33 hu
    k344 p30 p34 p17 a0
  have k359 : c 24 = 1 → c 21 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k204 a0 hu
    let p1 := fun hu => k187 a1 hu
    let p2 := of_not_ne (fun hu => k38 hu p0 p1)
    let p3 := fun hu => k103 hu p2
    let p4 := of_not_ne (fun hu => k358 hu a0 a1)
    let p5 := fun hu => k57 p4 hu
    let p6 := of_not_ne (fun hu => k10 p3 hu p5)
    let p7 := fun hu => k107 p6 hu
    let p8 := fun hu => k190 a1 hu
    let p9 := of_not_ne (fun hu => k49 hu p7 p8)
    let p10 := fun hu => k94 hu p9
    let p11 := fun hu => k334 hu
    let p12 := of_not_ne (fun hu => k7 p10 p11 hu)
    let p13 := fun hu => k93 p12 hu
    let p14 := of_not_ne (fun hu => k324 a0 a1 hu)
    let p15 := fun hu => k221 hu p14
    let p16 := fun hu => k357 hu p13 p15
    let p17 := fun hu => k46 p14 hu
    let p18 := fun hu => k28 hu a0
    let p19 := fun hu => k99 p12 hu
    let p20 := fun hu => k347 hu p16 p17 p18 p19
    let p21 := fun hu => k201 a0 hu
    let p22 := fun hu => k335 p21 hu
    let p23 := of_not_ne (fun hu => k54 hu p20 p22)
    let p24 := fun hu => k245 hu p23
    let p25 := fun hu => k101 p6 hu
    let p26 := fun hu => k87 p12 hu
    let p27 := of_not_ne (fun hu => k16 hu p25 p26)
    let p28 := fun hu => k135 p27 hu
    let p29 := fun hu => k66 p4 hu
    let p30 := of_not_ne (fun hu => k50 p28 hu p29)
    let p31 := fun hu => k243 hu p30
    let p32 := fun hu => k90 p12 hu
    k36 p24 p31 p32
  have k360 : c 21 = 2 → False := fun a0 =>
    let p0 := fun hu => k355 hu a0
    let p1 := fun hu => k187 a0 hu
    let p2 := of_not_ne (fun hu => k38 hu p0 p1)
    let p3 := fun hu => k203 hu p2
    let p4 := fun hu => k359 hu a0
    let p5 := of_not_ne (fun hu => k27 p3 p4 hu)
    let p6 := fun hu => k202 p5 hu
    let p7 := fun hu => k273 hu
    let p8 := fun hu => k184 hu a0
    let p9 := of_not_ne (fun hu => k23 p7 hu p8)
    let p10 := fun hu => k121 hu p9
    let p11 := fun hu => k345 hu p6 p10
    let p12 := fun hu => k60 hu p5
    let p13 := fun hu => k356 hu p11 p12 a0
    let p14 := fun hu => k334 hu
    let p15 := of_not_ne (fun hu => k7 p13 p14 hu)
    let p16 := fun hu => k177 hu p2
    let p17 := fun hu => k175 hu p9
    let p18 := of_not_ne (fun hu => k22 p16 p17 hu)
    let p19 := fun hu => k117 hu p18
    let p20 := fun hu => k93 p15 hu
    let p21 := fun hu => k346 hu p6 p20
    let p22 := fun hu => k182 p18 hu
    k349 p15 p19 p21 p5 p11 p22 p10
  have k361 : c 24 = 2 → c 7 ≠ 2 → c 40 ≠ 2 → c 5 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k9 hu a3
    let p1 := fun hu => k360 hu
    let p2 := fun hu => k8 hu a3
    let p3 := of_not_ne (fun hu => k320 p0 hu p1 p2)
    let p4 := fun hu => k96 a3 hu
    let p5 := fun hu => k290 hu p4 p0
    let p6 := of_not_ne (fun hu => k24 hu p5 p1)
    let p7 := fun hu => k185 p6 hu
    let p8 := fun hu => k205 a0 hu
    let p9 := of_not_ne (fun hu => k38 p7 hu p8)
    let p10 := fun hu => k104 hu p9
    let p11 := of_not_ne (fun hu => k354 a0 a2 p3 p10 hu)
    let p12 := fun hu => k110 hu p11
    let p13 := of_not_ne (fun hu => k11 hu p12 a1)
    let p14 := fun hu => k115 p13 hu
    let p15 := fun hu => k178 hu p9
    let p16 := fun hu => k273 hu
    let p17 := fun hu => k121 p11 hu
    let p18 := of_not_ne (fun hu => k23 p16 p17 hu)
    let p19 := fun hu => k176 hu p18
    k22 p14 p15 p19
  have k362 : c 1 ≠ 2 → c 24 ≠ 0 → c 40 ≠ 2 → c 23 ≠ 1 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k9 hu a4
    let p1 := fun hu => k360 hu
    let p2 := fun hu => k8 hu a4
    let p3 := of_not_ne (fun hu => k320 p0 hu p1 p2)
    let p4 := fun hu => k274 hu
    let p5 := fun hu => k264 p3 hu
    let p6 := of_not_ne (fun hu => k52 p4 p5 hu)
    let p7 := of_not_ne (fun hu => k284 p3 a0 p6 a3 hu)
    let p8 := fun hu => k114 hu p7
    let p9 := fun hu => k361 hu p8 a2 a4
    let p10 := of_not_ne (fun hu => k27 a1 hu p9)
    let p11 := fun hu => k59 hu p10
    let p12 := of_not_ne (fun hu => k2 hu p11 a0)
    let p13 := fun hu => k55 p12 hu
    let p14 := fun hu => k107 hu p3
    let p15 := fun hu => k96 a4 hu
    let p16 := fun hu => k290 hu p15 p0
    let p17 := of_not_ne (fun hu => k24 hu p16 p1)
    let p18 := fun hu => k185 p17 hu
    let p19 := fun hu => k204 p10 hu
    let p20 := of_not_ne (fun hu => k38 p18 p19 hu)
    let p21 := fun hu => k105 hu p20
    k10 p13 p14 p21
  have k363 : c 24 ≠ 0 → c 40 ≠ 2 → c 23 ≠ 1 → c 44 ≠ 1 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k362 hu a0 a1 a2 a4)
    let p1 := fun hu => k60 p0 hu
    let p2 := of_not_ne (fun hu => k27 a0 hu p1)
    let p3 := fun hu => k207 p2 hu
    let p4 := of_not_ne (fun hu => k45 hu p3 a1)
    let p5 := fun hu => k180 hu p4
    let p6 := fun hu => k96 a4 hu
    let p7 := fun hu => k9 hu a4
    let p8 := fun hu => k290 hu p6 p7
    let p9 := fun hu => k360 hu
    let p10 := of_not_ne (fun hu => k24 hu p8 p9)
    let p11 := fun hu => k185 p10 hu
    let p12 := fun hu => k204 p2 hu
    let p13 := of_not_ne (fun hu => k38 p11 p12 hu)
    let p14 := fun hu => k179 hu p13
    let p15 := of_not_ne (fun hu => k22 p5 hu p14)
    let p16 := fun hu => k116 hu p15
    let p17 := fun hu => k66 p0 hu
    let p18 := of_not_ne (fun hu => k50 hu a3 p17)
    let p19 := fun hu => k201 p2 hu
    let p20 := fun hu => k274 hu
    let p21 := fun hu => k8 hu a4
    let p22 := of_not_ne (fun hu => k320 p7 hu p9 p21)
    let p23 := fun hu => k264 p22 hu
    let p24 := of_not_ne (fun hu => k52 p20 p23 hu)
    let p25 := fun hu => k234 hu p24
    let p26 := of_not_ne (fun hu => k34 hu p19 p25)
    let p27 := fun hu => k230 p26 hu
    let p28 := fun hu => k3 hu p0
    let p29 := of_not_ne (fun hu => k292 p18 p27 p28 hu)
    let p30 := fun hu => k120 hu p29
    let p31 := of_not_ne (fun hu => k11 hu p16 p30)
    let p32 := fun hu => k63 p0 hu
    let p33 := of_not_ne (fun hu => k44 p27 hu p32)
    let p34 := fun hu => k124 hu p33
    let p35 := fun hu => k127 hu p24
    let p36 := of_not_ne (fun hu => k13 hu p34 p35)
    k109 p31 p36
  have k364 : c 8 ≠ 1 → c 7 ≠ 2 → c 39 ≠ 1 → c 29 ≠ 2 → c 38 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k345 hu a3 a0
    let p1 := fun hu => k343 hu a4 a1 a0
    k44 p0 a2 p1
  have k365 : c 40 ≠ 2 → c 23 ≠ 1 → c 44 ≠ 1 → c 5 = 2 → c 38 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k90 a3 hu
    let p1 := fun hu => k338 hu a4 a2 p0
    let p2 := fun hu => k336 hu
    let p3 := of_not_ne (fun hu => k54 hu p1 p2)
    let p4 := fun hu => k156 hu p3
    let p5 := of_not_ne (fun hu => k363 hu a0 a1 a2 a3)
    let p6 := fun hu => k206 p5 hu
    let p7 := of_not_ne (fun hu => k45 p6 hu a0)
    let p8 := fun hu => k154 hu p7
    let p9 := of_not_ne (fun hu => k19 p4 p8 hu)
    let p10 := fun hu => k114 hu p9
    let p11 := fun hu => k200 p5 hu
    let p12 := fun hu => k274 hu
    let p13 := fun hu => k9 hu a3
    let p14 := fun hu => k360 hu
    let p15 := fun hu => k8 hu a3
    let p16 := of_not_ne (fun hu => k320 p13 hu p14 p15)
    let p17 := fun hu => k264 p16 hu
    let p18 := of_not_ne (fun hu => k52 p12 p17 hu)
    let p19 := fun hu => k234 hu p18
    let p20 := of_not_ne (fun hu => k34 p11 hu p19)
    let p21 := fun hu => k231 p20 hu
    let p22 := of_not_ne (fun hu => k364 hu p10 p21 p19 a4)
    let p23 := fun hu => k110 hu p22
    let p24 := of_not_ne (fun hu => k11 hu p23 p10)
    let p25 := fun hu => k115 p24 hu
    let p26 := fun hu => k181 hu p7
    let p27 := fun hu => k273 hu
    let p28 := fun hu => k121 p22 hu
    let p29 := of_not_ne (fun hu => k23 p27 p28 hu)
    let p30 := fun hu => k176 hu p29
    k22 p25 p26 p30
  have k366 : c 5 = 2 → c 48 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k156 hu a1
    let p1 := fun hu => k266 hu a1
    let p2 := fun hu => k99 a0 hu
    let p3 := of_not_ne (fun hu => k53 p1 hu p2)
    let p4 := fun hu => k198 hu p3
    let p5 := fun hu => k245 hu a1
    let p6 := fun hu => k90 a0 hu
    let p7 := of_not_ne (fun hu => k36 p5 hu p6)
    let p8 := fun hu => k243 p7 hu
    let p9 := fun hu => k261 hu a1
    let p10 := of_not_ne (fun hu => k365 hu p4 p8 a0 p9)
    let p11 := fun hu => k155 hu p10
    let p12 := of_not_ne (fun hu => k19 p0 hu p11)
    let p13 := fun hu => k113 hu p12
    let p14 := fun hu => k9 hu a0
    let p15 := fun hu => k360 hu
    let p16 := fun hu => k8 hu a0
    let p17 := of_not_ne (fun hu => k320 p14 hu p15 p16)
    let p18 := fun hu => k274 hu
    let p19 := fun hu => k264 p17 hu
    let p20 := of_not_ne (fun hu => k52 p18 p19 hu)
    let p21 := of_not_ne (fun hu => k284 p17 hu p20 p4 p11)
    let p22 := fun hu => k66 p21 hu
    let p23 := of_not_ne (fun hu => k50 hu p8 p22)
    let p24 := of_not_ne (fun hu => k285 p10 hu p20)
    let p25 := fun hu => k201 p24 hu
    let p26 := fun hu => k234 hu p20
    let p27 := of_not_ne (fun hu => k34 hu p25 p26)
    let p28 := fun hu => k230 p27 hu
    let p29 := fun hu => k3 hu p21
    let p30 := of_not_ne (fun hu => k292 p23 p28 p29 hu)
    let p31 := fun hu => k120 hu p30
    let p32 := of_not_ne (fun hu => k11 hu p13 p31)
    let p33 := fun hu => k63 p21 hu
    let p34 := of_not_ne (fun hu => k44 p28 hu p33)
    let p35 := fun hu => k124 hu p34
    let p36 := fun hu => k127 hu p20
    let p37 := of_not_ne (fun hu => k13 hu p35 p36)
    k109 p32 p37
  have k367 : c 24 = 0 → c 40 ≠ 2 → c 8 = 2 → c 7 ≠ 1 → c 37 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k206 a0 hu
    let p1 := of_not_ne (fun hu => k45 p0 hu a1)
    let p2 := fun hu => k222 hu p1
    let p3 := fun hu => k200 a0 hu
    let p4 := fun hu => k274 hu
    let p5 := fun hu => k127 a2 hu
    let p6 := of_not_ne (fun hu => k52 p4 hu p5)
    let p7 := fun hu => k233 hu p6
    let p8 := of_not_ne (fun hu => k34 p3 p7 hu)
    let p9 := fun hu => k220 hu p8
    let p10 := of_not_ne (fun hu => k32 hu p2 p9)
    let p11 := fun hu => k213 hu p10
    let p12 := fun hu => k279 hu
    let p13 := of_not_ne (fun hu => k31 p11 p12 hu)
    let p14 := of_not_ne (fun hu => k295 a2 a3 p0 hu)
    let p15 := of_not_ne (fun hu => k339 p14 hu p9 p0)
    let p16 := fun hu => k196 p15 hu
    let p17 := of_not_ne (fun hu => k42 a4 p16 hu)
    k216 p13 p17
  have k368 : c 7 ≠ 1 → c 8 ≠ 1 → c 7 ≠ 2 → c 48 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k11 hu a0 a2)
    let p1 := fun hu => k118 p0 hu
    let p2 := fun hu => k334 hu
    let p3 := fun hu => k366 hu a3
    let p4 := of_not_ne (fun hu => k7 hu p2 p3)
    let p5 := fun hu => k86 p4 hu
    let p6 := fun hu => k115 p0 hu
    let p7 := fun hu => k273 hu
    let p8 := fun hu => k109 p0 hu
    let p9 := of_not_ne (fun hu => k13 p8 a1 hu)
    let p10 := fun hu => k122 p9 hu
    let p11 := of_not_ne (fun hu => k23 p7 hu p10)
    let p12 := fun hu => k175 hu p11
    let p13 := of_not_ne (fun hu => k22 p6 p12 hu)
    let p14 := fun hu => k182 p13 hu
    let p15 := fun hu => k92 p4 hu
    let p16 := fun hu => k367 hu p14 p9 a0 p15
    let p17 := fun hu => k360 hu
    let p18 := fun hu => k326 hu p12 p17
    let p19 := fun hu => k179 p13 hu
    let p20 := of_not_ne (fun hu => k38 p18 hu p19)
    let p21 := fun hu => k204 hu p20
    let p22 := of_not_ne (fun hu => k27 p16 p21 hu)
    let p23 := fun hu => k60 hu p22
    let p24 := fun hu => k202 p22 hu
    let p25 := fun hu => k345 hu p24 a1
    let p26 := fun hu => k104 hu p20
    k350 p1 p5 a2 p23 p25 p26 a1
  have k369 : c 24 = 2 → c 39 ≠ 0 → c 8 ≠ 1 → c 7 ≠ 2 → c 48 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k261 hu a4
    let p1 := fun hu => k334 hu
    let p2 := fun hu => k208 a0 hu
    let p3 := fun hu => k361 a0 a3 p2 hu
    let p4 := of_not_ne (fun hu => k7 hu p1 p3)
    let p5 := fun hu => k86 p4 hu
    let p6 := fun hu => k60 hu a0
    let p7 := of_not_ne (fun hu => k350 p0 p5 a3 p6 a1 hu a2)
    let p8 := of_not_ne (fun hu => k368 hu a2 a3 a4)
    let p9 := fun hu => k116 p8 hu
    let p10 := fun hu => k360 hu
    let p11 := fun hu => k326 hu p9 p10
    let p12 := fun hu => k205 a0 hu
    let p13 := of_not_ne (fun hu => k38 p11 hu p12)
    k104 p7 p13
  have k370 : c 24 = 1 → c 40 ≠ 2 → c 19 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k207 a0 hu
    let p1 := of_not_ne (fun hu => k45 hu p0 a1)
    let p2 := fun hu => k180 hu p1
    let p3 := of_not_ne (fun hu => k22 p2 a2 hu)
    let p4 := fun hu => k359 a0 hu
    let p5 := fun hu => k326 hu a2 p4
    let p6 := fun hu => k204 a0 hu
    let p7 := of_not_ne (fun hu => k38 p5 p6 hu)
    k179 p3 p7
  have k371 : c 24 = 2 → c 8 ≠ 1 → c 7 ≠ 2 → c 48 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k202 a0 hu
    let p1 := fun hu => k345 hu p0 a1
    k369 a0 p1 a1 a2 a3
  have k372 : c 29 ≠ 2 → c 29 ≠ 0 → c 8 ≠ 1 → c 7 ≠ 2 → c 38 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k34 a1 hu a0)
    let p1 := fun hu => k231 p0 hu
    k364 a2 a3 p1 a0 a4
  have k373 : c 8 ≠ 1 → c 7 ≠ 2 → c 48 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k156 hu a2
    let p1 := of_not_ne (fun hu => k368 hu a0 a1 a2)
    let p2 := fun hu => k113 p1 hu
    let p3 := of_not_ne (fun hu => k19 p0 p2 hu)
    let p4 := fun hu => k155 p3 hu
    let p5 := fun hu => k116 p1 hu
    let p6 := fun hu => k370 hu p4 p5
    let p7 := fun hu => k371 hu a0 a1 a2
    let p8 := of_not_ne (fun hu => k27 hu p6 p7)
    let p9 := fun hu => k206 p8 hu
    let p10 := of_not_ne (fun hu => k45 p9 hu p4)
    let p11 := fun hu => k222 hu p10
    let p12 := fun hu => k200 p8 hu
    let p13 := fun hu => k261 hu a2
    let p14 := of_not_ne (fun hu => k372 hu p12 a0 a1 p13)
    let p15 := fun hu => k220 hu p14
    let p16 := of_not_ne (fun hu => k32 hu p11 p15)
    let p17 := fun hu => k213 hu p16
    let p18 := fun hu => k279 hu
    let p19 := of_not_ne (fun hu => k31 p17 p18 hu)
    let p20 := fun hu => k334 hu
    let p21 := fun hu => k366 hu a2
    let p22 := of_not_ne (fun hu => k7 hu p20 p21)
    let p23 := fun hu => k92 p22 hu
    let p24 := of_not_ne (fun hu => k339 p3 hu p15 p9)
    let p25 := fun hu => k196 p24 hu
    let p26 := of_not_ne (fun hu => k42 p23 p25 hu)
    k216 p19 p26
  have k374 : c 24 = 0 → c 40 ≠ 1 → c 46 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k206 a0 hu
    let p1 := fun hu => k28 a0 hu
    let p2 := fun hu => k285 hu p1 a2
    k45 p0 a1 p2
  have k375 : c 7 ≠ 2 → c 48 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k373 hu a0 a1)
    let p1 := fun hu => k110 hu p0
    let p2 := of_not_ne (fun hu => k11 hu p1 a0)
    let p3 := fun hu => k115 p2 hu
    let p4 := fun hu => k273 hu
    let p5 := fun hu => k121 p0 hu
    let p6 := of_not_ne (fun hu => k23 p4 p5 hu)
    let p7 := fun hu => k176 hu p6
    let p8 := of_not_ne (fun hu => k22 p3 hu p7)
    let p9 := fun hu => k181 p8 hu
    let p10 := fun hu => k274 hu
    let p11 := fun hu => k126 p0 hu
    let p12 := of_not_ne (fun hu => k52 p10 p11 hu)
    let p13 := fun hu => k374 hu p9 p12
    let p14 := fun hu => k265 hu p12
    let p15 := fun hu => k334 hu
    let p16 := fun hu => k290 hu p14 p15
    let p17 := fun hu => k360 hu
    let p18 := of_not_ne (fun hu => k24 hu p16 p17)
    let p19 := fun hu => k185 p18 hu
    let p20 := fun hu => k178 p8 hu
    let p21 := of_not_ne (fun hu => k38 p19 p20 hu)
    let p22 := fun hu => k205 hu p21
    let p23 := of_not_ne (fun hu => k27 p13 hu p22)
    let p24 := fun hu => k201 p23 hu
    let p25 := fun hu => k234 hu p12
    let p26 := of_not_ne (fun hu => k34 hu p24 p25)
    let p27 := fun hu => k230 p26 hu
    let p28 := fun hu => k124 p0 hu
    let p29 := fun hu => k366 hu a1
    let p30 := of_not_ne (fun hu => k7 hu p15 p29)
    let p31 := fun hu => k94 p30 hu
    let p32 := of_not_ne (fun hu => k49 p31 hu p14)
    let p33 := fun hu => k107 hu p32
    let p34 := fun hu => k105 hu p21
    let p35 := of_not_ne (fun hu => k10 hu p33 p34)
    let p36 := fun hu => k55 hu p35
    let p37 := fun hu => k59 hu p23
    let p38 := of_not_ne (fun hu => k2 p36 p37 hu)
    let p39 := fun hu => k63 p38 hu
    k44 p27 p28 p39
  have k376 : c 46 = 2 → c 29 ≠ 1 → c 48 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k334 hu
    let p1 := fun hu => k366 hu a2
    let p2 := of_not_ne (fun hu => k7 hu p0 p1)
    let p3 := fun hu => k94 p2 hu
    let p4 := fun hu => k265 hu a0
    let p5 := of_not_ne (fun hu => k49 p3 hu p4)
    let p6 := fun hu => k156 hu a2
    let p7 := of_not_ne (fun hu => k375 hu a2)
    let p8 := fun hu => k114 p7 hu
    let p9 := of_not_ne (fun hu => k19 p6 hu p8)
    let p10 := fun hu => k151 p9 hu
    let p11 := of_not_ne (fun hu => k284 p5 hu a0 p10 p8)
    let p12 := fun hu => k234 hu a0
    let p13 := of_not_ne (fun hu => k34 hu a1 p12)
    let p14 := fun hu => k230 p13 hu
    let p15 := fun hu => k261 hu a2
    let p16 := fun hu => k120 p7 hu
    let p17 := of_not_ne (fun hu => k43 p15 hu p16)
    let p18 := fun hu => k256 p17 hu
    let p19 := of_not_ne (fun hu => k44 p14 p18 hu)
    k63 p11 p19
  have k377 : c 24 = 1 → c 48 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k59 hu a0
    let p1 := fun hu => k261 hu a1
    let p2 := of_not_ne (fun hu => k375 hu a1)
    let p3 := fun hu => k120 p2 hu
    let p4 := of_not_ne (fun hu => k43 p1 hu p3)
    let p5 := fun hu => k259 p4 hu
    let p6 := fun hu => k274 hu
    let p7 := fun hu => k201 a0 hu
    let p8 := fun hu => k376 hu p7 a1
    let p9 := of_not_ne (fun hu => k52 p6 hu p8)
    let p10 := fun hu => k126 hu p9
    let p11 := fun hu => k111 p2 hu
    let p12 := of_not_ne (fun hu => k13 hu p10 p11)
    let p13 := fun hu => k123 p12 hu
    let p14 := fun hu => k334 hu
    let p15 := fun hu => k366 hu a1
    let p16 := of_not_ne (fun hu => k7 hu p14 p15)
    let p17 := fun hu => k86 p16 hu
    let p18 := fun hu => k94 p16 hu
    let p19 := fun hu => k264 hu p9
    let p20 := of_not_ne (fun hu => k49 p18 p19 hu)
    let p21 := fun hu => k108 hu p20
    k300 p0 p5 p13 p17 p21 p3
  have k378 : c 24 = 2 → c 48 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k156 hu a1
    let p1 := of_not_ne (fun hu => k375 hu a1)
    let p2 := fun hu => k114 p1 hu
    let p3 := of_not_ne (fun hu => k19 p0 hu p2)
    let p4 := fun hu => k151 p3 hu
    let p5 := fun hu => k208 a0 hu
    let p6 := fun hu => k29 hu a0
    let p7 := of_not_ne (fun hu => k341 p4 p2 hu p5 p6)
    let p8 := fun hu => k180 hu p7
    let p9 := fun hu => k117 p1 hu
    let p10 := of_not_ne (fun hu => k22 p8 hu p9)
    let p11 := fun hu => k178 p10 hu
    let p12 := fun hu => k205 a0 hu
    let p13 := of_not_ne (fun hu => k38 hu p11 p12)
    let p14 := fun hu => k103 hu p13
    let p15 := fun hu => k185 hu p13
    let p16 := fun hu => k360 hu
    let p17 := of_not_ne (fun hu => k24 p15 hu p16)
    let p18 := fun hu => k334 hu
    let p19 := of_not_ne (fun hu => k290 p17 hu p18)
    let p20 := fun hu => k108 hu p19
    let p21 := of_not_ne (fun hu => k10 p14 hu p20)
    let p22 := fun hu => k56 hu p21
    let p23 := fun hu => k261 hu a1
    let p24 := fun hu => k120 p1 hu
    let p25 := of_not_ne (fun hu => k43 p23 hu p24)
    let p26 := fun hu => k259 p25 hu
    let p27 := fun hu => k366 hu a1
    let p28 := of_not_ne (fun hu => k7 hu p18 p27)
    let p29 := fun hu => k86 p28 hu
    let p30 := of_not_ne (fun hu => k300 p22 p26 hu p29 p20 p24)
    let p31 := fun hu => k202 a0 hu
    let p32 := fun hu => k274 hu
    let p33 := fun hu => k265 p19 hu
    let p34 := of_not_ne (fun hu => k52 p32 hu p33)
    let p35 := fun hu => k126 hu p34
    k345 p30 p31 p35
  have k379 : c 48 = 0 → False := fun a0 =>
    let p0 := fun hu => k377 hu a0
    let p1 := fun hu => k378 hu a0
    let p2 := of_not_ne (fun hu => k27 hu p0 p1)
    let p3 := fun hu => k200 p2 hu
    let p4 := fun hu => k274 hu
    let p5 := fun hu => k156 hu a0
    let p6 := of_not_ne (fun hu => k375 hu a0)
    let p7 := fun hu => k114 p6 hu
    let p8 := of_not_ne (fun hu => k19 p5 hu p7)
    let p9 := fun hu => k154 p8 hu
    let p10 := fun hu => k374 p2 p9 hu
    let p11 := of_not_ne (fun hu => k52 p4 hu p10)
    let p12 := fun hu => k233 hu p11
    let p13 := of_not_ne (fun hu => k34 p3 p12 hu)
    let p14 := fun hu => k261 hu a0
    let p15 := fun hu => k120 p6 hu
    let p16 := of_not_ne (fun hu => k43 p14 hu p15)
    let p17 := fun hu => k206 p2 hu
    let p18 := fun hu => k126 hu p11
    let p19 := of_not_ne (fun hu => k297 p16 hu p17 p18 p7)
    k232 p13 p19
  have k380 : c 48 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k379 hu
    let p1 := fun hu => k336 hu
    k54 p0 a0 p1
  have k381 : c 15 = 1 → False := fun a0 =>
    let p0 := fun hu => k157 a0 hu
    k380 p0
  have k382 : c 31 = 1 → False := fun a0 =>
    let p0 := fun hu => k246 a0 hu
    k380 p0
  have k383 : c 38 = 1 → False := fun a0 =>
    let p0 := fun hu => k262 a0 hu
    k380 p0
  have k384 : c 47 = 1 → False := fun a0 =>
    let p0 := fun hu => k267 a0 hu
    k380 p0
  have k385 : c 19 = 1 → c 7 ≠ 2 → c 8 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k116 hu a0
    let p1 := of_not_ne (fun hu => k11 hu p0 a1)
    let p2 := fun hu => k109 p1 hu
    let p3 := fun hu => k273 hu
    let p4 := fun hu => k175 a0 hu
    let p5 := of_not_ne (fun hu => k23 p3 p4 hu)
    let p6 := fun hu => k122 hu p5
    k13 p2 a2 p6
  have k386 : c 23 = 1 → c 27 ≠ 2 → c 37 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k194 a0 hu
    let p1 := of_not_ne (fun hu => k32 hu p0 a1)
    let p2 := fun hu => k213 hu p1
    let p3 := fun hu => k279 hu
    let p4 := fun hu => k196 a0 hu
    let p5 := of_not_ne (fun hu => k42 a2 p4 hu)
    let p6 := fun hu => k216 hu p5
    k31 p2 p3 p6
  have k387 : c 24 = 0 → c 46 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k381 hu
    let p1 := fun hu => k200 a0 hu
    let p2 := fun hu => k233 hu a1
    let p3 := of_not_ne (fun hu => k34 p1 p2 hu)
    let p4 := fun hu => k220 hu p3
    let p5 := fun hu => k334 hu
    let p6 := fun hu => k264 hu a1
    let p7 := fun hu => k360 hu
    let p8 := of_not_ne (fun hu => k320 p5 p6 p7 hu)
    let p9 := fun hu => k92 p8 hu
    let p10 := fun hu => k386 hu p4 p9
    let p11 := fun hu => k206 a0 hu
    let p12 := fun hu => k339 hu p10 p4 p11
    let p13 := of_not_ne (fun hu => k19 hu p0 p12)
    let p14 := fun hu => k97 p8 hu
    let p15 := fun hu => k384 hu
    let p16 := of_not_ne (fun hu => k53 p14 p15 hu)
    let p17 := fun hu => k199 hu p16
    let p18 := of_not_ne (fun hu => k26 hu p10 p17)
    k150 p13 p18
  have k388 : c 19 = 1 → c 40 ≠ 2 → c 8 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k181 a0 hu
    let p1 := of_not_ne (fun hu => k45 hu p0 a1)
    let p2 := fun hu => k153 hu p1
    let p3 := fun hu => k381 hu
    let p4 := of_not_ne (fun hu => k385 a0 hu a2)
    let p5 := fun hu => k114 p4 hu
    k19 p2 p3 p5
  have k389 : c 46 = 1 → c 24 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k380 hu)
    let p1 := fun hu => k334 hu
    let p2 := fun hu => k264 hu a0
    let p3 := fun hu => k360 hu
    let p4 := of_not_ne (fun hu => k320 p1 p2 p3 hu)
    let p5 := fun hu => k88 p4 hu
    let p6 := fun hu => k86 p4 hu
    let p7 := fun hu => k387 hu a0
    let p8 := of_not_ne (fun hu => k27 p7 a1 hu)
    let p9 := fun hu => k60 hu p8
    let p10 := fun hu => k202 p8 hu
    let p11 := fun hu => k126 hu a0
    let p12 := fun hu => k345 hu p10 p11
    let p13 := of_not_ne (fun hu => k353 p0 p5 p6 p9 p12 hu p11)
    let p14 := fun hu => k208 p8 hu
    let p15 := fun hu => k388 hu p14 p11
    let p16 := fun hu => k326 hu p15 p3
    let p17 := fun hu => k205 p8 hu
    let p18 := of_not_ne (fun hu => k38 p16 hu p17)
    k104 p13 p18
  have k390 : c 24 = 2 → c 24 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k334 hu
    let p1 := fun hu => k274 hu
    let p2 := fun hu => k389 hu a1
    let p3 := of_not_ne (fun hu => k52 p1 p2 hu)
    let p4 := fun hu => k265 hu p3
    let p5 := fun hu => k290 hu p4 p0
    let p6 := fun hu => k360 hu
    let p7 := of_not_ne (fun hu => k24 hu p5 p6)
    let p8 := fun hu => k188 p7 hu
    let p9 := of_not_ne (fun hu => k49 p8 hu p4)
    let p10 := fun hu => k60 hu a0
    let p11 := fun hu => k185 p7 hu
    let p12 := fun hu => k205 a0 hu
    let p13 := of_not_ne (fun hu => k38 p11 hu p12)
    let p14 := fun hu => k178 hu p13
    let p15 := fun hu => k273 hu
    let p16 := fun hu => k208 a0 hu
    let p17 := fun hu => k104 hu p13
    let p18 := of_not_ne (fun hu => k354 a0 p16 p9 p17 hu)
    let p19 := fun hu => k121 p18 hu
    let p20 := of_not_ne (fun hu => k23 p15 p19 hu)
    let p21 := fun hu => k176 hu p20
    let p22 := of_not_ne (fun hu => k22 hu p14 p21)
    let p23 := fun hu => k115 hu p22
    let p24 := fun hu => k110 hu p18
    let p25 := of_not_ne (fun hu => k11 p23 p24 hu)
    let p26 := fun hu => k114 p25 hu
    let p27 := of_not_ne (fun hu => k284 p9 p10 p3 hu p26)
    let p28 := fun hu => k202 a0 hu
    let p29 := of_not_ne (fun hu => k346 p27 p28 hu)
    let p30 := fun hu => k93 hu p29
    let p31 := of_not_ne (fun hu => k7 hu p0 p30)
    let p32 := fun hu => k88 p31 hu
    let p33 := fun hu => k382 hu
    let p34 := of_not_ne (fun hu => k36 p32 p33 hu)
    let p35 := fun hu => k383 hu
    let p36 := fun hu => k120 p25 hu
    let p37 := of_not_ne (fun hu => k43 hu p35 p36)
    let p38 := fun hu => k258 p37 hu
    let p39 := fun hu => k86 p31 hu
    let p40 := fun hu => k352 hu p39 p10 p17
    let p41 := of_not_ne (fun hu => k50 p38 p40 hu)
    k244 p34 p41
  have k391 : c 7 = 2 → c 24 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k334 hu
    let p1 := fun hu => k390 hu a1
    let p2 := of_not_ne (fun hu => k27 hu a1 p1)
    let p3 := fun hu => k274 hu
    let p4 := fun hu => k389 hu a1
    let p5 := of_not_ne (fun hu => k52 p3 p4 hu)
    let p6 := of_not_ne (fun hu => k374 p2 hu p5)
    let p7 := fun hu => k279 hu
    let p8 := fun hu => k217 hu p5
    let p9 := of_not_ne (fun hu => k31 hu p7 p8)
    let p10 := fun hu => k213 p9 hu
    let p11 := fun hu => k114 a0 hu
    let p12 := of_not_ne (fun hu => k286 p6 p10 hu p11)
    let p13 := fun hu => k234 hu p5
    let p14 := of_not_ne (fun hu => k346 p12 p13 hu)
    let p15 := fun hu => k93 hu p14
    let p16 := of_not_ne (fun hu => k7 hu p0 p15)
    let p17 := fun hu => k88 p16 hu
    let p18 := fun hu => k382 hu
    let p19 := of_not_ne (fun hu => k36 p17 p18 hu)
    let p20 := fun hu => k383 hu
    let p21 := fun hu => k120 a0 hu
    let p22 := of_not_ne (fun hu => k43 hu p20 p21)
    let p23 := fun hu => k258 p22 hu
    let p24 := fun hu => k58 hu p2
    let p25 := fun hu => k255 p22 hu
    let p26 := fun hu => k200 p2 hu
    let p27 := of_not_ne (fun hu => k34 p26 hu p13)
    let p28 := fun hu => k231 p27 hu
    let p29 := of_not_ne (fun hu => k44 p25 p28 hu)
    let p30 := fun hu => k63 hu p29
    let p31 := of_not_ne (fun hu => k2 p24 hu p30)
    let p32 := fun hu => k65 p31 hu
    let p33 := of_not_ne (fun hu => k50 p23 p32 hu)
    k244 p19 p33
  have k392 : c 8 = 1 → c 24 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k110 hu a0
    let p1 := fun hu => k391 hu a1
    let p2 := of_not_ne (fun hu => k11 hu p0 p1)
    let p3 := fun hu => k115 p2 hu
    let p4 := fun hu => k273 hu
    let p5 := fun hu => k121 a0 hu
    let p6 := of_not_ne (fun hu => k23 p4 p5 hu)
    let p7 := fun hu => k176 hu p6
    let p8 := of_not_ne (fun hu => k22 p3 hu p7)
    let p9 := fun hu => k390 hu a1
    let p10 := of_not_ne (fun hu => k27 hu a1 p9)
    let p11 := fun hu => k274 hu
    let p12 := fun hu => k126 a0 hu
    let p13 := of_not_ne (fun hu => k52 p11 p12 hu)
    let p14 := of_not_ne (fun hu => k374 p10 hu p13)
    k181 p8 p14
  have k393 : c 24 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k380 hu)
    let p1 := fun hu => k334 hu
    let p2 := fun hu => k274 hu
    let p3 := fun hu => k389 hu a0
    let p4 := of_not_ne (fun hu => k52 p2 p3 hu)
    let p5 := fun hu => k234 hu p4
    let p6 := fun hu => k392 hu a0
    let p7 := fun hu => k345 hu p5 p6
    let p8 := fun hu => k390 hu a0
    let p9 := of_not_ne (fun hu => k27 hu a0 p8)
    let p10 := fun hu => k200 p9 hu
    let p11 := of_not_ne (fun hu => k34 p10 hu p5)
    let p12 := fun hu => k231 p11 hu
    let p13 := of_not_ne (fun hu => k44 p7 p12 hu)
    let p14 := fun hu => k337 p13 p9 hu a0 p6
    let p15 := of_not_ne (fun hu => k7 hu p1 p14)
    let p16 := fun hu => k88 p15 hu
    let p17 := fun hu => k86 p15 hu
    let p18 := fun hu => k63 hu p13
    let p19 := fun hu => k265 hu p4
    let p20 := fun hu => k290 hu p19 p1
    let p21 := fun hu => k360 hu
    let p22 := of_not_ne (fun hu => k24 hu p20 p21)
    let p23 := fun hu => k188 p22 hu
    let p24 := of_not_ne (fun hu => k49 p23 hu p19)
    let p25 := fun hu => k107 hu p24
    k353 p0 p16 p17 p18 p7 p25 p6
  have k394 : c 24 = 0 → False := fun a0 =>
    let p0 := fun hu => k28 a0 hu
    k393 p0
  have k395 : c 1 = 1 → False := fun a0 =>
    let p0 := fun hu => k59 a0 hu
    k393 p0
  have k396 : c 29 = 1 → False := fun a0 =>
    let p0 := fun hu => k201 hu a0
    k393 p0
  have k397 : c 33 = 1 → False := fun a0 =>
    let p0 := fun hu => k204 hu a0
    k393 p0
  have k398 : c 40 = 1 → False := fun a0 =>
    let p0 := fun hu => k207 hu a0
    k393 p0
  have k399 : c 19 ≠ 1 → c 27 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k334 hu
    let p1 := fun hu => k360 hu
    let p2 := fun hu => k384 hu
    let p3 := fun hu => k381 hu
    let p4 := of_not_ne (fun hu => k393 hu)
    let p5 := of_not_ne (fun hu => k370 p4 hu a0)
    let p6 := fun hu => k155 hu p5
    let p7 := of_not_ne (fun hu => k19 hu p3 p6)
    let p8 := fun hu => k150 p7 hu
    let p9 := fun hu => k223 hu p5
    let p10 := of_not_ne (fun hu => k32 a1 hu p9)
    let p11 := fun hu => k194 hu p10
    let p12 := of_not_ne (fun hu => k26 p8 p11 hu)
    let p13 := fun hu => k199 p12 hu
    let p14 := of_not_ne (fun hu => k53 hu p2 p13)
    let p15 := fun hu => k97 hu p14
    let p16 := of_not_ne (fun hu => k320 p0 hu p1 p15)
    let p17 := fun hu => k107 hu p16
    let p18 := fun hu => k326 hu a0 p1
    let p19 := fun hu => k397 hu
    let p20 := of_not_ne (fun hu => k38 p18 p19 hu)
    let p21 := fun hu => k105 hu p20
    let p22 := of_not_ne (fun hu => k10 hu p17 p21)
    let p23 := fun hu => k100 p22 hu
    let p24 := of_not_ne (fun hu => k7 p15 p0 hu)
    let p25 := fun hu => k87 p24 hu
    let p26 := of_not_ne (fun hu => k16 p23 hu p25)
    let p27 := fun hu => k382 hu
    let p28 := fun hu => k90 p24 hu
    let p29 := of_not_ne (fun hu => k36 hu p27 p28)
    let p30 := fun hu => k242 p29 hu
    let p31 := fun hu => k394 hu
    let p32 := of_not_ne (fun hu => k281 p5 p31 p16 hu)
    let p33 := fun hu => k66 p32 hu
    let p34 := of_not_ne (fun hu => k50 p30 hu p33)
    k136 p26 p34
  have k400 : c 7 ≠ 2 → c 29 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k218 hu a1
    let p1 := of_not_ne (fun hu => k399 hu p0)
    let p2 := fun hu => k116 hu p1
    let p3 := of_not_ne (fun hu => k11 hu p2 a0)
    let p4 := fun hu => k118 p3 hu
    let p5 := fun hu => k383 hu
    let p6 := of_not_ne (fun hu => k43 p4 p5 hu)
    let p7 := fun hu => k230 a1 hu
    let p8 := of_not_ne (fun hu => k385 p1 a0 hu)
    let p9 := fun hu => k124 p8 hu
    let p10 := of_not_ne (fun hu => k44 p7 p9 hu)
    k257 p6 p10
  have k401 : c 29 = 0 → False := fun a0 =>
    let p0 := fun hu => k334 hu
    let p1 := fun hu => k360 hu
    let p2 := fun hu => k384 hu
    let p3 := fun hu => k381 hu
    let p4 := of_not_ne (fun hu => k400 hu a0)
    let p5 := fun hu => k114 p4 hu
    let p6 := of_not_ne (fun hu => k19 hu p3 p5)
    let p7 := fun hu => k150 p6 hu
    let p8 := fun hu => k218 hu a0
    let p9 := fun hu => k153 p6 hu
    let p10 := fun hu => k398 hu
    let p11 := of_not_ne (fun hu => k45 p9 p10 hu)
    let p12 := fun hu => k223 hu p11
    let p13 := of_not_ne (fun hu => k32 p8 hu p12)
    let p14 := fun hu => k194 hu p13
    let p15 := of_not_ne (fun hu => k26 p7 p14 hu)
    let p16 := fun hu => k199 p15 hu
    let p17 := of_not_ne (fun hu => k53 hu p2 p16)
    let p18 := fun hu => k97 hu p17
    let p19 := of_not_ne (fun hu => k320 p0 hu p1 p18)
    let p20 := fun hu => k107 hu p19
    let p21 := fun hu => k200 hu a0
    let p22 := of_not_ne (fun hu => k281 p11 p21 p19 hu)
    let p23 := fun hu => k57 p22 hu
    let p24 := of_not_ne (fun hu => k10 hu p20 p23)
    let p25 := fun hu => k100 p24 hu
    let p26 := fun hu => k230 a0 hu
    let p27 := fun hu => k395 hu
    let p28 := fun hu => k120 p4 hu
    let p29 := fun hu => k292 hu p26 p27 p28
    let p30 := fun hu => k66 p22 hu
    let p31 := of_not_ne (fun hu => k50 p29 hu p30)
    let p32 := fun hu => k136 hu p31
    let p33 := of_not_ne (fun hu => k7 p18 p0 hu)
    let p34 := fun hu => k87 p33 hu
    k16 p25 p32 p34
  have k402 : c 29 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k401 hu
    let p1 := fun hu => k396 hu
    k34 p0 p1 a0
  have k403 : c 27 = 2 → False := fun a0 =>
    let p0 := fun hu => k220 a0 hu
    k402 p0
  have k404 : c 46 = 2 → False := fun a0 =>
    let p0 := fun hu => k234 hu a0
    k402 p0
  have k405 : c 46 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k274 hu
    let p1 := fun hu => k404 hu
    k52 p0 a0 p1
  have k406 : c 8 = 1 → False := fun a0 =>
    let p0 := fun hu => k126 a0 hu
    k405 p0
  have k407 : c 43 = 1 → False := fun a0 =>
    let p0 := fun hu => k264 a0 hu
    k405 p0
  have k408 : c 5 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k334 hu
    let p1 := fun hu => k407 hu
    let p2 := fun hu => k360 hu
    k320 p0 p1 p2 a0
  have k409 : c 37 = 0 → False := fun a0 =>
    let p0 := fun hu => k92 hu a0
    k408 p0
  have k410 : c 47 = 0 → False := fun a0 =>
    let p0 := fun hu => k97 hu a0
    k408 p0
  have k411 : c 23 = 1 → False := fun a0 =>
    let p0 := fun hu => k403 hu
    let p1 := fun hu => k409 hu
    k386 a0 p0 p1
  have k412 : c 47 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k410 hu
    let p1 := fun hu => k384 hu
    k53 p0 p1 a0
  have k413 : c 23 = 2 → False := fun a0 =>
    let p0 := fun hu => k199 a0 hu
    k412 p0
  have k414 : c 23 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k411 hu
    let p1 := fun hu => k413 hu
    k26 a0 p0 p1
  have k415 : c 15 = 0 → False := fun a0 =>
    let p0 := fun hu => k150 a0 hu
    k414 p0
  have k416 : c 27 = 0 → False := fun a0 =>
    let p0 := fun hu => k193 hu a0
    k414 p0
  have k417 : c 15 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k415 hu
    let p1 := fun hu => k381 hu
    k19 p0 p1 a0
  have k418 : c 19 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k399 a0 hu)
    k416 p0
  have k419 : c 7 = 2 → False := fun a0 =>
    let p0 := fun hu => k114 a0 hu
    k417 p0
  have k420 : False := 
    let p0 := of_not_ne (fun hu => k418 hu)
    let p1 := fun hu => k419 hu
    let p2 := fun hu => k406 hu
    k385 p0 p1 p2
  exact k420
