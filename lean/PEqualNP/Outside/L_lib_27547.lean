import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27547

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

end PEqualNP.Outside.L_lib_27547

open PEqualNP.Outside.L_lib_27547 in
theorem PEqualNP.Outside.L_lib_27547 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 23), (0, 36), (0, 45), (1, 17), (1, 40), (1, 42), (1, 43), (2, 18), (2, 20), (2, 27), (2, 36), (3, 5), (3, 21), (3, 25), (3, 43), (4, 5), (4, 12), (4, 22), (5, 15), (5, 26), (6, 30), (6, 34), (6, 40), (6, 42), (7, 9), (7, 16), (7, 22), (8, 15), (8, 16), (8, 17), (8, 35), (9, 14), (9, 20), (9, 36), (10, 23), (10, 33), (10, 36), (11, 17), (11, 37), (11, 40), (12, 14), (12, 17), (12, 20), (13, 17), (13, 20), (13, 27), (13, 35), (14, 22), (15, 18), (15, 24), (16, 36), (16, 44), (17, 41), (18, 19), (18, 26), (19, 22), (19, 27), (21, 28), (21, 29), (21, 41), (22, 26), (22, 31), (22, 44), (23, 33), (23, 45), (24, 33), (24, 45), (25, 29), (25, 37), (27, 31), (28, 37), (28, 38), (29, 32), (29, 38), (30, 32), (30, 38), (30, 39), (31, 35), (32, 37), (33, 45), (34, 37), (34, 38), (35, 44), (37, 39), (37, 41), (37, 42), (37, 43), (39, 40)] →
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
  let c : ℕ → Fin 3 := fun n => perm (col0 23) (col0 33) (col0 n)
  have h : ∀ e ∈ [(0, 23), (0, 36), (0, 45), (1, 17), (1, 40), (1, 42), (1, 43), (2, 18), (2, 20), (2, 27), (2, 36), (3, 5), (3, 21), (3, 25), (3, 43), (4, 5), (4, 12), (4, 22), (5, 15), (5, 26), (6, 30), (6, 34), (6, 40), (6, 42), (7, 9), (7, 16), (7, 22), (8, 15), (8, 16), (8, 17), (8, 35), (9, 14), (9, 20), (9, 36), (10, 23), (10, 33), (10, 36), (11, 17), (11, 37), (11, 40), (12, 14), (12, 17), (12, 20), (13, 17), (13, 20), (13, 27), (13, 35), (14, 22), (15, 18), (15, 24), (16, 36), (16, 44), (17, 41), (18, 19), (18, 26), (19, 22), (19, 27), (21, 28), (21, 29), (21, 41), (22, 26), (22, 31), (22, 44), (23, 33), (23, 45), (24, 33), (24, 45), (25, 29), (25, 37), (27, 31), (28, 37), (28, 38), (29, 32), (29, 38), (30, 32), (30, 38), (30, 39), (31, 35), (32, 37), (33, 45), (34, 37), (34, 38), (35, 44), (37, 39), (37, 41), (37, 42), (37, 43), (39, 40)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 23) (col0 33) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 23 = 0 := perm_left (col0 23) (col0 33)
  have cv0 : c 33 = 1 := perm_right (col0 23) (col0 33) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e87 := (peel h).1
  have k0 : c 23 ≠ 0 → False := fun h => h cu0
  have k1 : c 33 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 3 = 0 → c 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k9 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k12 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k13 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k14 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k15 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k18 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k19 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k20 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k21 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k22 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k23 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k24 : c 17 = 1 → c 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k25 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k26 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k27 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k28 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k29 : c 21 = 0 → c 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k30 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k31 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k32 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k33 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k34 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k35 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k36 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k37 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k38 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k39 : c 29 = 0 → c 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k40 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k41 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k42 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k43 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k44 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k45 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k46 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k47 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k48 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k49 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k50 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k51 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k52 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k53 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k54 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k55 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k56 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k57 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k58 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k59 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k60 : c 0 = 0 → c 23 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k61 : c 0 = 1 → c 36 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k62 : c 0 = 2 → c 45 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k63 : c 1 = 0 → c 17 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k64 : c 1 = 1 → c 17 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k65 : c 1 = 2 → c 17 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k66 : c 1 = 0 → c 40 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k67 : c 1 = 1 → c 40 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k68 : c 1 = 2 → c 40 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k69 : c 1 = 0 → c 42 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k70 : c 1 = 1 → c 42 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k71 : c 1 = 2 → c 42 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k72 : c 1 = 0 → c 43 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k73 : c 1 = 1 → c 43 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k74 : c 1 = 2 → c 43 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k75 : c 2 = 1 → c 18 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k76 : c 2 = 2 → c 18 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k77 : c 2 = 1 → c 20 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k78 : c 2 = 2 → c 20 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k79 : c 2 = 1 → c 27 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k80 : c 2 = 2 → c 27 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k81 : c 2 = 0 → c 36 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k82 : c 3 = 0 → c 5 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k83 : c 3 = 1 → c 5 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k84 : c 3 = 2 → c 5 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k85 : c 3 = 0 → c 21 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k86 : c 3 = 1 → c 21 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k87 : c 3 = 2 → c 21 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k88 : c 3 = 0 → c 25 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k89 : c 3 = 1 → c 25 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k90 : c 3 = 2 → c 25 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k91 : c 3 = 0 → c 43 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k92 : c 3 = 1 → c 43 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k93 : c 3 = 2 → c 43 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k94 : c 4 = 0 → c 5 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k95 : c 4 = 1 → c 5 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k96 : c 4 = 2 → c 5 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k97 : c 4 = 0 → c 12 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k98 : c 4 = 1 → c 12 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k99 : c 4 = 2 → c 12 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k100 : c 4 = 0 → c 22 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k101 : c 4 = 1 → c 22 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k102 : c 4 = 2 → c 22 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k103 : c 5 = 1 → c 15 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k104 : c 5 = 2 → c 15 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k105 : c 5 = 0 → c 26 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k106 : c 5 = 1 → c 26 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k107 : c 5 = 2 → c 26 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k108 : c 6 = 0 → c 30 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k109 : c 6 = 1 → c 30 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k110 : c 6 = 2 → c 30 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k111 : c 6 = 0 → c 34 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k112 : c 6 = 1 → c 34 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k113 : c 6 = 2 → c 34 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k114 : c 6 = 0 → c 40 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k115 : c 6 = 1 → c 40 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k116 : c 6 = 2 → c 40 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k117 : c 6 = 0 → c 42 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k118 : c 6 = 1 → c 42 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k119 : c 6 = 2 → c 42 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k120 : c 7 = 1 → c 9 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k121 : c 7 = 2 → c 9 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k122 : c 7 = 1 → c 16 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k123 : c 7 = 2 → c 16 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k124 : c 7 = 0 → c 22 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k125 : c 8 = 1 → c 15 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k126 : c 8 = 2 → c 15 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k127 : c 8 = 1 → c 16 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k128 : c 8 = 2 → c 16 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k129 : c 8 = 0 → c 17 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k130 : c 8 = 1 → c 17 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k131 : c 8 = 2 → c 17 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k132 : c 8 = 0 → c 35 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k133 : c 8 = 1 → c 35 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k134 : c 8 = 2 → c 35 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k135 : c 9 = 1 → c 14 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k136 : c 9 = 2 → c 14 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k137 : c 9 = 1 → c 20 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k138 : c 9 = 2 → c 20 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k139 : c 9 = 0 → c 36 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k140 : c 10 = 0 → c 23 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k141 : c 10 = 1 → c 33 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k142 : c 10 = 2 → c 36 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k143 : c 11 = 0 → c 17 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k144 : c 11 = 1 → c 17 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k145 : c 11 = 2 → c 17 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k146 : c 11 = 0 → c 37 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k147 : c 11 = 1 → c 37 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k148 : c 11 = 2 → c 37 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k149 : c 11 = 0 → c 40 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k150 : c 11 = 1 → c 40 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k151 : c 11 = 2 → c 40 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k152 : c 12 = 0 → c 14 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k153 : c 12 = 1 → c 14 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k154 : c 12 = 2 → c 14 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k155 : c 12 = 0 → c 17 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k156 : c 12 = 1 → c 17 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k157 : c 12 = 2 → c 17 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k158 : c 12 = 0 → c 20 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k159 : c 12 = 1 → c 20 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k160 : c 12 = 2 → c 20 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k161 : c 13 = 0 → c 17 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k162 : c 13 = 1 → c 17 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k163 : c 13 = 2 → c 17 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k164 : c 13 = 0 → c 20 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k165 : c 13 = 1 → c 20 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k166 : c 13 = 2 → c 20 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k167 : c 13 = 0 → c 27 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k168 : c 13 = 1 → c 27 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k169 : c 13 = 2 → c 27 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k170 : c 13 = 0 → c 35 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k171 : c 13 = 1 → c 35 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k172 : c 13 = 2 → c 35 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k173 : c 14 = 0 → c 22 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k174 : c 14 = 1 → c 22 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k175 : c 14 = 2 → c 22 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k176 : c 15 = 1 → c 18 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k177 : c 15 = 2 → c 18 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k178 : c 15 = 0 → c 24 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k179 : c 16 = 0 → c 36 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k180 : c 16 = 1 → c 44 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k181 : c 16 = 2 → c 44 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k182 : c 17 = 0 → c 41 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k183 : c 17 = 1 → c 41 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k184 : c 17 = 2 → c 41 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k185 : c 18 = 0 → c 19 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k186 : c 18 = 1 → c 19 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k187 : c 18 = 2 → c 19 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k188 : c 18 = 0 → c 26 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k189 : c 18 = 1 → c 26 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k190 : c 18 = 2 → c 26 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k191 : c 19 = 1 → c 22 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k192 : c 19 = 2 → c 22 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k193 : c 19 = 0 → c 27 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k194 : c 19 = 1 → c 27 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k195 : c 19 = 2 → c 27 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k196 : c 21 = 0 → c 28 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k197 : c 21 = 1 → c 28 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k198 : c 21 = 2 → c 28 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k199 : c 21 = 0 → c 29 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k200 : c 21 = 1 → c 29 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k201 : c 21 = 2 → c 29 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k202 : c 21 = 0 → c 41 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k203 : c 21 = 1 → c 41 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k204 : c 21 = 2 → c 41 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k205 : c 22 = 1 → c 26 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k206 : c 22 = 2 → c 26 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k207 : c 22 = 0 → c 31 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k208 : c 22 = 1 → c 31 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k209 : c 22 = 2 → c 31 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k210 : c 22 = 0 → c 44 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k211 : c 22 = 1 → c 44 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k212 : c 22 = 2 → c 44 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k213 : c 23 = 0 → c 45 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k214 : c 24 = 1 → c 33 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k215 : c 24 = 2 → c 45 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k216 : c 25 = 0 → c 29 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k217 : c 25 = 1 → c 29 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k218 : c 25 = 2 → c 29 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k219 : c 25 = 0 → c 37 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k220 : c 25 = 1 → c 37 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k221 : c 25 = 2 → c 37 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k222 : c 27 = 0 → c 31 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k223 : c 27 = 1 → c 31 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k224 : c 27 = 2 → c 31 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k225 : c 28 = 0 → c 37 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k226 : c 28 = 1 → c 37 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k227 : c 28 = 2 → c 37 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k228 : c 28 = 0 → c 38 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k229 : c 28 = 1 → c 38 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k230 : c 28 = 2 → c 38 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k231 : c 29 = 0 → c 32 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k232 : c 29 = 1 → c 32 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k233 : c 29 = 2 → c 32 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k234 : c 29 = 0 → c 38 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k235 : c 29 = 1 → c 38 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k236 : c 29 = 2 → c 38 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k237 : c 30 = 0 → c 32 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k238 : c 30 = 1 → c 32 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k239 : c 30 = 2 → c 32 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k240 : c 30 = 0 → c 38 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k241 : c 30 = 1 → c 38 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k242 : c 30 = 2 → c 38 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k243 : c 30 = 0 → c 39 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k244 : c 30 = 1 → c 39 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k245 : c 30 = 2 → c 39 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k246 : c 31 = 0 → c 35 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k247 : c 31 = 1 → c 35 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k248 : c 31 = 2 → c 35 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k249 : c 32 = 0 → c 37 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k250 : c 32 = 1 → c 37 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k251 : c 32 = 2 → c 37 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k252 : c 33 = 1 → c 45 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k253 : c 34 = 0 → c 37 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k254 : c 34 = 1 → c 37 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k255 : c 34 = 2 → c 37 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k256 : c 34 = 0 → c 38 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k257 : c 34 = 1 → c 38 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k258 : c 34 = 2 → c 38 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k259 : c 35 = 0 → c 44 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k260 : c 35 = 1 → c 44 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k261 : c 35 = 2 → c 44 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k262 : c 37 = 0 → c 39 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k263 : c 37 = 1 → c 39 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k264 : c 37 = 2 → c 39 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k265 : c 37 = 0 → c 41 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k266 : c 37 = 1 → c 41 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k267 : c 37 = 2 → c 41 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k268 : c 37 = 0 → c 42 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k269 : c 37 = 1 → c 42 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k270 : c 37 = 2 → c 42 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k271 : c 37 = 0 → c 43 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k272 : c 37 = 1 → c 43 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k273 : c 37 = 2 → c 43 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k274 : c 39 = 0 → c 40 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k275 : c 39 = 1 → c 40 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k276 : c 39 = 2 → c 40 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k277:c 0 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k60 a0 p0
  have k278:c 10 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k140 a0 p0
  have k279:c 10 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k141 a0 p0
  have k280:c 10 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k278 hu
   let p1:=fun hu=>k279 hu
   k15 p0 p1 a0
  have k281:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k142 hu a0
   k280 p0
  have k282:c 45 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k213 p0 a0
  have k283:c 24 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k214 a0 p0
  have k284:c 45 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k252 p0 a0
  have k285:c 45 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k284 hu
   k59 p0 p1 a0
  have k286:c 0 = 2 → False :=fun a0=>
   let p0:=fun hu=>k62 a0 hu
   k285 p0
  have k287:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k215 a0 hu
   k285 p0
  have k288:c 0 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k277 hu
   let p1:=fun hu=>k286 hu
   k2 p0 a0 p1
  have k289:c 24 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k287 hu
   k32 a0 p0 p1
  have k290:c 36 = 1 → False :=fun a0=>
   let p0:=fun hu=>k61 hu a0
   k288 p0
  have k291:c 15 = 0 → False :=fun a0=>
   let p0:=fun hu=>k178 a0 hu
   k289 p0
  have k292:c 36 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k290 hu
   let p1:=fun hu=>k281 hu
   k46 a0 p0 p1
  have k293:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k81 a0 hu
   k292 p0
  have k294:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k139 a0 hu
   k292 p0
  have k295:c 16 = 0 → False :=fun a0=>
   let p0:=fun hu=>k179 a0 hu
   k292 p0
  have k296:c 38 = 2 → c 34 ≠ 0 → c 30 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 hu a0
   let p1:=nn (fun hu=>k40 hu a2 p0)
   let p2:=fun hu=>k108 hu p1
   let p3:=fun hu=>k258 hu a0
   let p4:=nn (fun hu=>k44 a1 hu p3)
   let p5:=fun hu=>k112 hu p4
   k10 p2 p5 a3
  have k297:c 22 = 0 → c 4 ≠ 2 → c 12 ≠ 0 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k173 hu a0
   let p1:=fun hu=>k294 hu
   let p2:=fun hu=>k124 hu a0
   let p3:=nn (fun hu=>k12 p2 a3 hu)
   let p4:=fun hu=>k121 p3 hu
   let p5:=nn (fun hu=>k14 p1 hu p4)
   let p6:=fun hu=>k135 p5 hu
   let p7:=fun hu=>k100 hu a0
   let p8:=nn (fun hu=>k7 p7 hu a1)
   let p9:=fun hu=>k98 p8 hu
   let p10:=nn (fun hu=>k17 a2 p9 hu)
   let p11:=fun hu=>k154 p10 hu
   k20 p0 p6 p11
  have k298:c 5 = 2 → c 17 = 0 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k96 hu a0
   let p1:=fun hu=>k155 hu a1
   let p2:=fun hu=>k295 hu
   let p3:=fun hu=>k181 hu a2
   let p4:=nn (fun hu=>k22 p2 hu p3)
   let p5:=fun hu=>k122 hu p4
   let p6:=fun hu=>k297 hu p0 p1 p5
   let p7:=fun hu=>k212 hu a2
   let p8:=nn (fun hu=>k31 p6 hu p7)
   let p9:=fun hu=>k208 p8 hu
   let p10:=fun hu=>k191 hu p8
   let p11:=fun hu=>k205 p8 hu
   let p12:=fun hu=>k107 a0 hu
   let p13:=nn (fun hu=>k35 hu p11 p12)
   let p14:=fun hu=>k188 hu p13
   let p15:=fun hu=>k291 hu
   let p16:=fun hu=>k104 a0 hu
   let p17:=nn (fun hu=>k21 p15 hu p16)
   let p18:=fun hu=>k176 p17 hu
   let p19:=nn (fun hu=>k25 p14 p18 hu)
   let p20:=fun hu=>k187 p19 hu
   let p21:=nn (fun hu=>k26 hu p10 p20)
   let p22:=fun hu=>k193 p21 hu
   let p23:=fun hu=>k293 hu
   let p24:=fun hu=>k76 hu p19
   let p25:=nn (fun hu=>k4 p23 hu p24)
   let p26:=fun hu=>k79 p25 hu
   let p27:=nn (fun hu=>k36 p22 p26 hu)
   let p28:=fun hu=>k224 p27 hu
   let p29:=nn (fun hu=>k42 hu p9 p28)
   let p30:=fun hu=>k246 p29 hu
   let p31:=fun hu=>k161 hu a1
   let p32:=fun hu=>k169 hu p27
   let p33:=nn (fun hu=>k18 p31 hu p32)
   let p34:=fun hu=>k171 p33 hu
   let p35:=fun hu=>k261 hu a2
   k45 p30 p34 p35
  have k299:c 39 = 1 → c 11 ≠ 2 → c 41 = 2 → c 6 ≠ 2 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k291 hu
   let p1:=fun hu=>k263 hu a0
   let p2:=fun hu=>k267 hu a2
   let p3:=nn (fun hu=>k47 hu p1 p2)
   let p4:=fun hu=>k146 hu p3
   let p5:=nn (fun hu=>k16 p4 hu a1)
   let p6:=fun hu=>k144 p5 hu
   let p7:=fun hu=>k184 hu a2
   let p8:=nn (fun hu=>k23 hu p6 p7)
   let p9:=fun hu=>k129 hu p8
   let p10:=fun hu=>k295 hu
   let p11:=fun hu=>k181 hu a5
   let p12:=nn (fun hu=>k22 p10 hu p11)
   let p13:=fun hu=>k127 hu p12
   let p14:=nn (fun hu=>k13 p9 p13 hu)
   let p15:=fun hu=>k126 p14 hu
   let p16:=nn (fun hu=>k21 p0 hu p15)
   let p17:=fun hu=>k103 hu p16
   let p18:=fun hu=>k298 hu p8 a5
   let p19:=nn (fun hu=>k8 hu p17 p18)
   let p20:=fun hu=>k82 hu p19
   let p21:=fun hu=>k93 hu a4
   let p22:=nn (fun hu=>k5 p20 hu p21)
   let p23:=fun hu=>k86 p22 hu
   let p24:=fun hu=>k204 hu a2
   let p25:=nn (fun hu=>k28 hu p23 p24)
   let p26:=fun hu=>k199 p25 hu
   let p27:=fun hu=>k219 hu p3
   let p28:=fun hu=>k89 p22 hu
   let p29:=nn (fun hu=>k33 p27 p28 hu)
   let p30:=fun hu=>k218 p29 hu
   let p31:=nn (fun hu=>k38 p26 hu p30)
   let p32:=fun hu=>k235 p31 hu
   let p33:=fun hu=>k253 hu p3
   let p34:=fun hu=>k244 hu a0
   let p35:=fun hu=>k296 hu p33 p34 a3
   let p36:=nn (fun hu=>k51 hu p32 p35)
   let p37:=fun hu=>k240 hu p36
   let p38:=fun hu=>k249 hu p3
   let p39:=fun hu=>k232 p31 hu
   let p40:=nn (fun hu=>k43 p38 p39 hu)
   let p41:=fun hu=>k239 hu p40
   k40 p37 p34 p41
  have k300:c 22 = 1 → c 18 ≠ 1 → c 5 = 0 → c 17 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k162 hu a3
   let p1:=fun hu=>k156 hu a3
   let p2:=fun hu=>k94 hu a2
   let p3:=fun hu=>k101 hu a0
   let p4:=nn (fun hu=>k7 p2 p3 hu)
   let p5:=fun hu=>k99 p4 hu
   let p6:=nn (fun hu=>k17 hu p1 p5)
   let p7:=fun hu=>k158 p6 hu
   let p8:=fun hu=>k294 hu
   let p9:=fun hu=>k152 p6 hu
   let p10:=fun hu=>k174 hu a0
   let p11:=nn (fun hu=>k20 p9 p10 hu)
   let p12:=fun hu=>k136 hu p11
   let p13:=nn (fun hu=>k14 p8 hu p12)
   let p14:=fun hu=>k137 p13 hu
   let p15:=nn (fun hu=>k27 p7 p14 hu)
   let p16:=fun hu=>k166 hu p15
   let p17:=nn (fun hu=>k18 hu p0 p16)
   let p18:=fun hu=>k167 p17 hu
   let p19:=fun hu=>k293 hu
   let p20:=fun hu=>k78 hu p15
   let p21:=nn (fun hu=>k4 p19 hu p20)
   let p22:=fun hu=>k79 p21 hu
   let p23:=fun hu=>k105 a2 hu
   let p24:=fun hu=>k205 a0 hu
   let p25:=nn (fun hu=>k35 p23 p24 hu)
   let p26:=fun hu=>k190 hu p25
   let p27:=nn (fun hu=>k25 hu a1 p26)
   let p28:=fun hu=>k185 p27 hu
   let p29:=fun hu=>k191 hu a0
   let p30:=nn (fun hu=>k26 p28 p29 hu)
   let p31:=fun hu=>k195 p30 hu
   k36 p18 p22 p31
  have k301:c 22 = 0 → c 17 = 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=fun hu=>k162 hu a1
   let p2:=fun hu=>k156 hu a1
   let p3:=fun hu=>k173 hu a0
   let p4:=fun hu=>k294 hu
   let p5:=fun hu=>k124 hu a0
   let p6:=fun hu=>k295 hu
   let p7:=fun hu=>k181 hu a2
   let p8:=nn (fun hu=>k22 p6 hu p7)
   let p9:=fun hu=>k122 hu p8
   let p10:=nn (fun hu=>k12 p5 p9 hu)
   let p11:=fun hu=>k121 p10 hu
   let p12:=nn (fun hu=>k14 p4 hu p11)
   let p13:=fun hu=>k135 p12 hu
   let p14:=nn (fun hu=>k20 p3 p13 hu)
   let p15:=fun hu=>k154 hu p14
   let p16:=nn (fun hu=>k17 hu p2 p15)
   let p17:=fun hu=>k158 p16 hu
   let p18:=fun hu=>k137 p12 hu
   let p19:=nn (fun hu=>k27 p17 p18 hu)
   let p20:=fun hu=>k166 hu p19
   let p21:=nn (fun hu=>k18 hu p1 p20)
   let p22:=fun hu=>k170 p21 hu
   let p23:=fun hu=>k261 hu a2
   let p24:=nn (fun hu=>k45 p22 hu p23)
   let p25:=fun hu=>k247 hu p24
   let p26:=fun hu=>k167 p21 hu
   let p27:=fun hu=>k293 hu
   let p28:=fun hu=>k78 hu p19
   let p29:=nn (fun hu=>k4 p27 hu p28)
   let p30:=fun hu=>k79 p29 hu
   let p31:=nn (fun hu=>k36 p26 p30 hu)
   let p32:=fun hu=>k224 p31 hu
   k42 p0 p25 p32
  have k302:c 5 = 0 → c 22 = 1 → c 17 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k294 hu
   let p1:=fun hu=>k156 hu a2
   let p2:=fun hu=>k94 hu a0
   let p3:=fun hu=>k101 hu a1
   let p4:=nn (fun hu=>k7 p2 p3 hu)
   let p5:=fun hu=>k99 p4 hu
   let p6:=nn (fun hu=>k17 hu p1 p5)
   let p7:=fun hu=>k158 p6 hu
   let p8:=fun hu=>k293 hu
   let p9:=nn (fun hu=>k300 a1 hu a0 a2)
   let p10:=fun hu=>k75 hu p9
   let p11:=nn (fun hu=>k4 p8 p10 hu)
   let p12:=fun hu=>k78 p11 hu
   let p13:=nn (fun hu=>k27 p7 hu p12)
   let p14:=fun hu=>k137 hu p13
   let p15:=fun hu=>k152 p6 hu
   let p16:=fun hu=>k174 hu a1
   let p17:=nn (fun hu=>k20 p15 p16 hu)
   let p18:=fun hu=>k136 hu p17
   k14 p0 p14 p18
  have k303:c 29 = 0 → c 34 ≠ 1 → c 32 ≠ 1 → c 30 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=nn (fun hu=>k43 p0 a2 hu)
   let p2:=fun hu=>k239 hu p1
   let p3:=nn (fun hu=>k40 a3 hu p2)
   let p4:=fun hu=>k109 hu p3
   let p5:=nn (fun hu=>k10 hu p4 a4)
   let p6:=fun hu=>k111 p5 hu
   let p7:=fun hu=>k234 a0 hu
   let p8:=fun hu=>k241 p3 hu
   let p9:=nn (fun hu=>k51 p7 p8 hu)
   let p10:=fun hu=>k258 hu p9
   k44 p6 a1 p10
  have k304:c 38 = 2 → c 29 ≠ 0 → c 28 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 hu a0
   let p1:=nn (fun hu=>k37 hu a2 p0)
   let p2:=fun hu=>k196 hu p1
   let p3:=fun hu=>k236 hu a0
   let p4:=nn (fun hu=>k38 a1 hu p3)
   let p5:=fun hu=>k200 hu p4
   k28 p2 p5 a3
  have k305:c 5 = 2 → c 26 ≠ 1 → c 19 ≠ 1 → c 4 ≠ 1 → c 13 ≠ 1 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k293 hu
   let p1:=fun hu=>k107 a0 hu
   let p2:=nn (fun hu=>k35 hu a1 p1)
   let p3:=fun hu=>k188 hu p2
   let p4:=fun hu=>k291 hu
   let p5:=fun hu=>k104 a0 hu
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k176 p6 hu
   let p8:=nn (fun hu=>k25 p3 p7 hu)
   let p9:=fun hu=>k76 hu p8
   let p10:=nn (fun hu=>k4 p0 hu p9)
   let p11:=fun hu=>k77 p10 hu
   let p12:=fun hu=>k96 hu a0
   let p13:=nn (fun hu=>k7 hu a3 p12)
   let p14:=fun hu=>k97 p13 hu
   let p15:=nn (fun hu=>k17 p14 a5 hu)
   let p16:=fun hu=>k160 p15 hu
   let p17:=nn (fun hu=>k27 hu p11 p16)
   let p18:=fun hu=>k164 hu p17
   let p19:=fun hu=>k187 p8 hu
   let p20:=nn (fun hu=>k26 hu a2 p19)
   let p21:=fun hu=>k193 p20 hu
   let p22:=fun hu=>k79 p10 hu
   let p23:=nn (fun hu=>k36 p21 p22 hu)
   let p24:=fun hu=>k169 hu p23
   k18 p18 a4 p24
  have k306:c 40 = 2 → c 41 = 2 → c 6 ≠ 2 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k151 hu a0
   let p1:=fun hu=>k299 hu p0 a1 a2 a3 a4
   let p2:=fun hu=>k276 hu a0
   let p3:=nn (fun hu=>k53 hu p1 p2)
   let p4:=fun hu=>k262 hu p3
   let p5:=fun hu=>k267 hu a1
   let p6:=nn (fun hu=>k47 p4 hu p5)
   let p7:=fun hu=>k254 hu p6
   let p8:=fun hu=>k250 hu p6
   let p9:=fun hu=>k243 hu p3
   let p10:=fun hu=>k303 hu p7 p8 p9 a2
   let p11:=fun hu=>k147 hu p6
   let p12:=nn (fun hu=>k16 hu p11 p0)
   let p13:=fun hu=>k143 p12 hu
   let p14:=fun hu=>k184 hu a1
   let p15:=nn (fun hu=>k23 p13 hu p14)
   let p16:=fun hu=>k301 hu p15 a4
   let p17:=fun hu=>k212 hu a4
   let p18:=nn (fun hu=>k31 p16 hu p17)
   let p19:=fun hu=>k302 hu p18 p15
   let p20:=fun hu=>k205 p18 hu
   let p21:=fun hu=>k191 hu p18
   let p22:=fun hu=>k101 hu p18
   let p23:=fun hu=>k162 hu p15
   let p24:=fun hu=>k156 hu p15
   let p25:=fun hu=>k305 hu p20 p21 p22 p23 p24
   let p26:=nn (fun hu=>k8 p19 hu p25)
   let p27:=fun hu=>k83 hu p26
   let p28:=fun hu=>k93 hu a3
   let p29:=nn (fun hu=>k5 hu p27 p28)
   let p30:=fun hu=>k85 p29 hu
   let p31:=fun hu=>k204 hu a1
   let p32:=nn (fun hu=>k28 p30 hu p31)
   let p33:=fun hu=>k200 p32 hu
   let p34:=fun hu=>k88 p29 hu
   let p35:=fun hu=>k220 hu p6
   let p36:=nn (fun hu=>k33 p34 p35 hu)
   let p37:=fun hu=>k218 p36 hu
   k38 p10 p33 p37
  have k307:c 37 = 1 → c 29 ≠ 1 → c 25 ≠ 0 → c 30 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k33 a2 p0 hu)
   let p2:=fun hu=>k254 hu a0
   let p3:=fun hu=>k250 hu a0
   let p4:=fun hu=>k303 hu p2 p3 a3 a4
   let p5:=nn (fun hu=>k38 p4 a1 hu)
   k218 p1 p5
  have k308:c 17 = 1 → c 41 = 2 → c 6 ≠ 2 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k64 hu a0
   let p1:=fun hu=>k74 hu a3
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k66 p2 hu
   let p4:=fun hu=>k306 hu a1 a2 a3 a4
   let p5:=nn (fun hu=>k54 p3 hu p4)
   let p6:=fun hu=>k115 hu p5
   let p7:=nn (fun hu=>k10 hu p6 a2)
   let p8:=fun hu=>k108 p7 hu
   let p9:=fun hu=>k301 hu a0 a4
   let p10:=fun hu=>k212 hu a4
   let p11:=nn (fun hu=>k31 p9 hu p10)
   let p12:=fun hu=>k302 hu p11 a0
   let p13:=fun hu=>k205 p11 hu
   let p14:=fun hu=>k191 hu p11
   let p15:=fun hu=>k101 hu p11
   let p16:=fun hu=>k162 hu a0
   let p17:=fun hu=>k156 hu a0
   let p18:=fun hu=>k305 hu p13 p14 p15 p16 p17
   let p19:=nn (fun hu=>k8 p12 hu p18)
   let p20:=fun hu=>k83 hu p19
   let p21:=fun hu=>k93 hu a3
   let p22:=nn (fun hu=>k5 hu p20 p21)
   let p23:=fun hu=>k85 p22 hu
   let p24:=fun hu=>k204 hu a1
   let p25:=nn (fun hu=>k28 p23 hu p24)
   let p26:=fun hu=>k200 p25 hu
   let p27:=fun hu=>k88 p22 hu
   let p28:=fun hu=>k307 hu p26 p27 p8 a2
   let p29:=fun hu=>k267 hu a1
   let p30:=nn (fun hu=>k47 hu p28 p29)
   let p31:=fun hu=>k262 p30 hu
   let p32:=fun hu=>k275 hu p5
   let p33:=nn (fun hu=>k53 p31 p32 hu)
   let p34:=fun hu=>k245 hu p33
   let p35:=nn (fun hu=>k40 p8 hu p34)
   let p36:=fun hu=>k241 p35 hu
   let p37:=fun hu=>k225 hu p30
   let p38:=fun hu=>k197 p25 hu
   let p39:=nn (fun hu=>k37 p37 p38 hu)
   let p40:=fun hu=>k230 p39 hu
   let p41:=nn (fun hu=>k51 hu p36 p40)
   let p42:=fun hu=>k234 hu p41
   let p43:=fun hu=>k249 hu p30
   let p44:=fun hu=>k238 p35 hu
   let p45:=nn (fun hu=>k43 p43 p44 hu)
   let p46:=fun hu=>k233 hu p45
   k38 p42 p26 p46
  have k309:c 30 = 2 → c 29 ≠ 0 → c 25 ≠ 1 → c 39 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k245 a0 hu
   let p1:=nn (fun hu=>k53 a3 hu p0)
   let p2:=fun hu=>k263 hu p1
   let p3:=nn (fun hu=>k47 hu p2 a4)
   let p4:=fun hu=>k249 hu p3
   let p5:=fun hu=>k239 a0 hu
   let p6:=nn (fun hu=>k43 p4 hu p5)
   let p7:=fun hu=>k232 hu p6
   let p8:=fun hu=>k219 hu p3
   let p9:=nn (fun hu=>k33 p8 a2 hu)
   let p10:=fun hu=>k218 p9 hu
   k38 a1 p7 p10
  have k310:c 37 = 0 → c 38 ≠ 0 → c 29 ≠ 0 → c 25 ≠ 1 → c 30 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k253 hu a0
   let p1:=fun hu=>k296 hu p0 a4 a5
   let p2:=nn (fun hu=>k51 a1 hu p1)
   let p3:=fun hu=>k235 hu p2
   let p4:=fun hu=>k219 hu a0
   let p5:=nn (fun hu=>k33 p4 a3 hu)
   let p6:=fun hu=>k218 p5 hu
   k38 a2 p3 p6
  have k311:c 41 = 2 → c 6 ≠ 2 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu
   let p1:=fun hu=>k308 hu a0 a1 a2 a3
   let p2:=fun hu=>k184 hu a0
   let p3:=nn (fun hu=>k23 hu p1 p2)
   let p4:=fun hu=>k129 hu p3
   let p5:=fun hu=>k295 hu
   let p6:=fun hu=>k181 hu a3
   let p7:=nn (fun hu=>k22 p5 hu p6)
   let p8:=fun hu=>k127 hu p7
   let p9:=nn (fun hu=>k13 p4 p8 hu)
   let p10:=fun hu=>k126 p9 hu
   let p11:=nn (fun hu=>k21 p0 hu p10)
   let p12:=fun hu=>k103 hu p11
   let p13:=fun hu=>k298 hu p3 a3
   let p14:=nn (fun hu=>k8 hu p12 p13)
   let p15:=fun hu=>k82 hu p14
   let p16:=fun hu=>k93 hu a2
   let p17:=nn (fun hu=>k5 p15 hu p16)
   let p18:=fun hu=>k86 p17 hu
   let p19:=fun hu=>k204 hu a0
   let p20:=nn (fun hu=>k28 hu p18 p19)
   let p21:=fun hu=>k199 p20 hu
   let p22:=fun hu=>k63 hu p3
   let p23:=fun hu=>k74 hu a2
   let p24:=nn (fun hu=>k3 p22 hu p23)
   let p25:=fun hu=>k67 p24 hu
   let p26:=fun hu=>k306 hu a0 a1 a2 a3
   let p27:=nn (fun hu=>k54 hu p25 p26)
   let p28:=fun hu=>k114 hu p27
   let p29:=nn (fun hu=>k10 p28 hu a1)
   let p30:=fun hu=>k109 p29 hu
   let p31:=fun hu=>k89 p17 hu
   let p32:=fun hu=>k274 hu p27
   let p33:=fun hu=>k267 hu a0
   let p34:=fun hu=>k309 hu p21 p31 p32 p33
   let p35:=nn (fun hu=>k40 hu p30 p34)
   let p36:=fun hu=>k240 p35 hu
   let p37:=fun hu=>k310 hu p36 p21 p31 p30 a1
   let p38:=nn (fun hu=>k47 p37 hu p33)
   let p39:=fun hu=>k226 hu p38
   let p40:=fun hu=>k304 hu p21 p39 p19
   let p41:=nn (fun hu=>k51 p36 hu p40)
   let p42:=fun hu=>k235 hu p41
   let p43:=fun hu=>k237 p35 hu
   let p44:=fun hu=>k250 hu p38
   let p45:=nn (fun hu=>k43 p43 p44 hu)
   let p46:=fun hu=>k233 hu p45
   k38 p21 p42 p46
  have k312:c 37 = 1 → c 40 ≠ 1 → c 39 ≠ 0 → c 41 ≠ 2 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k266 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a3)
   let p2:=fun hu=>k182 hu p1
   let p3:=fun hu=>k263 a0 hu
   let p4:=nn (fun hu=>k53 a2 p3 hu)
   let p5:=fun hu=>k276 p4 hu
   let p6:=nn (fun hu=>k54 hu a1 p5)
   let p7:=fun hu=>k66 hu p6
   let p8:=nn (fun hu=>k3 p7 hu a4)
   let p9:=fun hu=>k64 p8 hu
   let p10:=fun hu=>k149 hu p6
   let p11:=fun hu=>k147 hu a0
   let p12:=nn (fun hu=>k16 p10 p11 hu)
   let p13:=fun hu=>k145 p12 hu
   k23 p2 p9 p13
  have k313:c 30 = 0 → c 41 ≠ 2 → c 6 ≠ 2 → c 43 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k108 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a2)
   let p2:=fun hu=>k115 p1 hu
   let p3:=fun hu=>k243 a0 hu
   let p4:=fun hu=>k74 hu a3
   let p5:=fun hu=>k312 hu p2 p3 a1 p4
   let p6:=fun hu=>k273 hu a3
   let p7:=nn (fun hu=>k47 hu p5 p6)
   let p8:=fun hu=>k265 p7 hu
   let p9:=nn (fun hu=>k55 p8 hu a1)
   let p10:=fun hu=>k203 hu p9
   let p11:=fun hu=>k225 hu p7
   let p12:=fun hu=>k240 a0 hu
   let p13:=fun hu=>k253 hu p7
   let p14:=fun hu=>k41 a0 hu
   let p15:=fun hu=>k296 hu p13 p14 a2
   let p16:=nn (fun hu=>k51 p12 hu p15)
   let p17:=fun hu=>k229 hu p16
   let p18:=nn (fun hu=>k37 p11 p17 hu)
   let p19:=fun hu=>k198 hu p18
   let p20:=nn (fun hu=>k28 hu p10 p19)
   let p21:=fun hu=>k85 hu p20
   let p22:=fun hu=>k93 hu a3
   let p23:=nn (fun hu=>k5 p21 hu p22)
   let p24:=fun hu=>k199 p20 hu
   let p25:=nn (fun hu=>k310 p7 p12 p24 hu p14 a2)
   k89 p23 p25
  have k314:c 29 ≠ 0 → c 29 ≠ 1 → c 30 = 2 → c 21 ≠ 1 → c 39 ≠ 0 → c 43 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k38 a0 a1 hu)
   let p1:=fun hu=>k201 hu p0
   let p2:=nn (fun hu=>k28 hu a3 p1)
   let p3:=fun hu=>k85 hu p2
   let p4:=fun hu=>k273 hu a5
   let p5:=nn (fun hu=>k309 a2 a0 hu a4 p4)
   let p6:=fun hu=>k89 hu p5
   let p7:=fun hu=>k93 hu a5
   k5 p3 p6 p7
  have k315:c 30 ≠ 1 → c 21 ≠ 1 → c 39 ≠ 0 → c 34 ≠ 0 → c 32 ≠ 0 → c 28 ≠ 0 → c 30 ≠ 0 → c 6 ≠ 2 → c 43 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k40 a6 a0 hu)
   let p1:=fun hu=>k239 p0 hu
   let p2:=nn (fun hu=>k43 a4 hu p1)
   let p3:=fun hu=>k232 hu p2
   let p4:=nn (fun hu=>k314 hu p3 p0 a1 a2 a8)
   let p5:=fun hu=>k234 p4 hu
   let p6:=fun hu=>k242 p0 hu
   let p7:=nn (fun hu=>k51 p5 hu p6)
   let p8:=fun hu=>k229 hu p7
   let p9:=fun hu=>k199 hu p4
   let p10:=nn (fun hu=>k28 p9 a1 hu)
   let p11:=fun hu=>k198 p10 hu
   k37 a5 p8 p11
  have k316:c 37 = 0 → c 41 ≠ 2 → c 6 ≠ 2 → c 43 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=nn (fun hu=>k55 p0 hu a1)
   let p2:=fun hu=>k203 hu p1
   let p3:=fun hu=>k262 a0 hu
   let p4:=fun hu=>k253 hu a0
   let p5:=fun hu=>k249 hu a0
   let p6:=fun hu=>k225 hu a0
   let p7:=fun hu=>k313 hu a1 a2 a3
   let p8:=nn (fun hu=>k315 hu p2 p3 p4 p5 p6 p7 a2 a3)
   let p9:=fun hu=>k109 hu p8
   let p10:=nn (fun hu=>k10 hu p9 a2)
   let p11:=fun hu=>k114 p10 hu
   let p12:=fun hu=>k244 p8 hu
   let p13:=nn (fun hu=>k53 p3 p12 hu)
   let p14:=fun hu=>k276 p13 hu
   let p15:=nn (fun hu=>k54 p11 hu p14)
   let p16:=fun hu=>k67 hu p15
   let p17:=fun hu=>k74 hu a3
   let p18:=nn (fun hu=>k3 hu p16 p17)
   let p19:=fun hu=>k63 p18 hu
   let p20:=fun hu=>k183 hu p1
   let p21:=fun hu=>k146 hu a0
   let p22:=fun hu=>k150 hu p15
   let p23:=nn (fun hu=>k16 p21 p22 hu)
   let p24:=fun hu=>k145 p23 hu
   k23 p19 p20 p24
  have k317:c 21 = 1 → c 37 = 1 → c 30 ≠ 0 → c 6 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k86 hu a0
   let p1:=nn (fun hu=>k5 hu p0 a4)
   let p2:=fun hu=>k200 a0 hu
   let p3:=nn (fun hu=>k307 a1 p2 hu a2 a3)
   k88 p1 p3
  have k318:c 6 ≠ 2 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k311 hu a0 a1 a2
   let p1:=fun hu=>k316 hu p0 a0 a1
   let p2:=fun hu=>k273 hu a1
   let p3:=nn (fun hu=>k47 p1 hu p2)
   let p4:=fun hu=>k254 hu p3
   let p5:=fun hu=>k226 hu p3
   let p6:=fun hu=>k266 p3 hu
   let p7:=nn (fun hu=>k55 hu p6 p0)
   let p8:=fun hu=>k202 hu p7
   let p9:=fun hu=>k313 hu p0 a0 a1
   let p10:=fun hu=>k93 hu a1
   let p11:=fun hu=>k317 hu p3 p9 a0 p10
   let p12:=nn (fun hu=>k28 p8 p11 hu)
   let p13:=fun hu=>k198 p12 hu
   let p14:=nn (fun hu=>k37 hu p5 p13)
   let p15:=fun hu=>k228 p14 hu
   let p16:=fun hu=>k250 hu p3
   let p17:=fun hu=>k303 hu p4 p16 p9 a0
   let p18:=fun hu=>k201 p12 hu
   let p19:=nn (fun hu=>k38 p17 hu p18)
   let p20:=fun hu=>k235 p19 hu
   let p21:=nn (fun hu=>k51 p15 p20 hu)
   let p22:=fun hu=>k258 hu p21
   let p23:=nn (fun hu=>k44 hu p4 p22)
   let p24:=fun hu=>k111 hu p23
   let p25:=fun hu=>k242 hu p21
   let p26:=nn (fun hu=>k40 p9 hu p25)
   let p27:=fun hu=>k109 hu p26
   k10 p24 p27 a0
  have k319:c 37 = 1 → c 38 ≠ 1 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k226 hu a0
   let p1:=fun hu=>k254 hu a0
   let p2:=nn (fun hu=>k318 hu a2 a3)
   let p3:=fun hu=>k113 p2 hu
   let p4:=nn (fun hu=>k44 hu p1 p3)
   let p5:=fun hu=>k256 p4 hu
   let p6:=nn (fun hu=>k51 p5 a1 hu)
   let p7:=fun hu=>k230 hu p6
   let p8:=nn (fun hu=>k37 hu p0 p7)
   let p9:=fun hu=>k196 hu p8
   let p10:=fun hu=>k269 a0 hu
   let p11:=fun hu=>k119 p2 hu
   let p12:=nn (fun hu=>k56 hu p10 p11)
   let p13:=fun hu=>k69 hu p12
   let p14:=fun hu=>k74 hu a2
   let p15:=nn (fun hu=>k3 p13 hu p14)
   let p16:=fun hu=>k67 p15 hu
   let p17:=fun hu=>k116 p2 hu
   let p18:=nn (fun hu=>k54 hu p16 p17)
   let p19:=fun hu=>k274 hu p18
   let p20:=nn (fun hu=>k312 a0 p16 p19 hu p14)
   let p21:=fun hu=>k204 hu p20
   let p22:=nn (fun hu=>k28 p9 hu p21)
   let p23:=fun hu=>k86 hu p22
   let p24:=fun hu=>k93 hu a2
   let p25:=nn (fun hu=>k5 hu p23 p24)
   let p26:=fun hu=>k82 p25 hu
   let p27:=fun hu=>k64 p15 hu
   let p28:=fun hu=>k149 hu p18
   let p29:=fun hu=>k147 hu a0
   let p30:=nn (fun hu=>k16 p28 p29 hu)
   let p31:=fun hu=>k145 p30 hu
   let p32:=nn (fun hu=>k23 hu p27 p31)
   let p33:=fun hu=>k298 hu p32 a3
   let p34:=nn (fun hu=>k8 p26 hu p33)
   let p35:=fun hu=>k291 hu
   let p36:=fun hu=>k129 hu p32
   let p37:=fun hu=>k295 hu
   let p38:=fun hu=>k181 hu a3
   let p39:=nn (fun hu=>k22 p37 hu p38)
   let p40:=fun hu=>k127 hu p39
   let p41:=nn (fun hu=>k13 p36 p40 hu)
   let p42:=fun hu=>k126 p41 hu
   let p43:=nn (fun hu=>k21 p35 hu p42)
   k103 p34 p43
  have k320:c 30 = 1 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=fun hu=>k319 hu p0 a1 a2
   let p2:=fun hu=>k273 hu a1
   let p3:=nn (fun hu=>k47 hu p1 p2)
   let p4:=fun hu=>k268 p3 hu
   let p5:=nn (fun hu=>k318 hu a1 a2)
   let p6:=fun hu=>k119 p5 hu
   let p7:=nn (fun hu=>k56 p4 hu p6)
   let p8:=fun hu=>k70 hu p7
   let p9:=fun hu=>k74 hu a1
   let p10:=nn (fun hu=>k3 hu p8 p9)
   let p11:=fun hu=>k63 p10 hu
   let p12:=fun hu=>k146 hu p3
   let p13:=fun hu=>k66 p10 hu
   let p14:=fun hu=>k116 p5 hu
   let p15:=nn (fun hu=>k54 p13 hu p14)
   let p16:=fun hu=>k150 hu p15
   let p17:=nn (fun hu=>k16 p12 p16 hu)
   let p18:=fun hu=>k145 p17 hu
   let p19:=nn (fun hu=>k23 p11 hu p18)
   let p20:=fun hu=>k301 hu p19 a2
   let p21:=fun hu=>k212 hu a2
   let p22:=nn (fun hu=>k31 p20 hu p21)
   let p23:=fun hu=>k302 hu p22 p19
   let p24:=fun hu=>k205 p22 hu
   let p25:=fun hu=>k191 hu p22
   let p26:=fun hu=>k101 hu p22
   let p27:=fun hu=>k162 hu p19
   let p28:=fun hu=>k156 hu p19
   let p29:=fun hu=>k305 hu p24 p25 p26 p27 p28
   let p30:=nn (fun hu=>k8 p23 hu p29)
   let p31:=fun hu=>k83 hu p30
   let p32:=fun hu=>k93 hu a1
   let p33:=nn (fun hu=>k5 hu p31 p32)
   let p34:=fun hu=>k85 p33 hu
   let p35:=fun hu=>k265 p3 hu
   let p36:=fun hu=>k183 p19 hu
   let p37:=nn (fun hu=>k55 p35 p36 hu)
   let p38:=fun hu=>k204 hu p37
   let p39:=nn (fun hu=>k28 p34 hu p38)
   let p40:=fun hu=>k200 p39 hu
   let p41:=fun hu=>k249 hu p3
   let p42:=fun hu=>k238 a0 hu
   let p43:=nn (fun hu=>k43 p41 p42 hu)
   let p44:=fun hu=>k233 hu p43
   let p45:=nn (fun hu=>k38 hu p40 p44)
   let p46:=fun hu=>k234 p45 hu
   let p47:=fun hu=>k225 hu p3
   let p48:=fun hu=>k197 p39 hu
   let p49:=nn (fun hu=>k37 p47 p48 hu)
   let p50:=fun hu=>k230 p49 hu
   k51 p46 p0 p50
  have k321:c 37 = 0 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k225 hu a0
   let p1:=fun hu=>k320 hu a1 a2
   let p2:=nn (fun hu=>k318 hu a1 a2)
   let p3:=fun hu=>k110 p2 hu
   let p4:=nn (fun hu=>k40 hu p1 p3)
   let p5:=fun hu=>k240 p4 hu
   let p6:=fun hu=>k253 hu a0
   let p7:=fun hu=>k113 p2 hu
   let p8:=nn (fun hu=>k44 p6 hu p7)
   let p9:=fun hu=>k257 p8 hu
   let p10:=nn (fun hu=>k51 p5 p9 hu)
   let p11:=fun hu=>k230 hu p10
   let p12:=nn (fun hu=>k37 p0 hu p11)
   let p13:=fun hu=>k197 hu p12
   let p14:=fun hu=>k265 a0 hu
   let p15:=fun hu=>k268 a0 hu
   let p16:=fun hu=>k119 p2 hu
   let p17:=nn (fun hu=>k56 p15 hu p16)
   let p18:=fun hu=>k70 hu p17
   let p19:=fun hu=>k74 hu a1
   let p20:=nn (fun hu=>k3 hu p18 p19)
   let p21:=fun hu=>k63 p20 hu
   let p22:=fun hu=>k146 hu a0
   let p23:=fun hu=>k66 p20 hu
   let p24:=fun hu=>k116 p2 hu
   let p25:=nn (fun hu=>k54 p23 hu p24)
   let p26:=fun hu=>k150 hu p25
   let p27:=nn (fun hu=>k16 p22 p26 hu)
   let p28:=fun hu=>k145 p27 hu
   let p29:=nn (fun hu=>k23 p21 hu p28)
   let p30:=fun hu=>k183 p29 hu
   let p31:=nn (fun hu=>k55 p14 p30 hu)
   let p32:=fun hu=>k204 hu p31
   let p33:=nn (fun hu=>k28 hu p13 p32)
   let p34:=fun hu=>k85 hu p33
   let p35:=fun hu=>k301 hu p29 a2
   let p36:=fun hu=>k212 hu a2
   let p37:=nn (fun hu=>k31 p35 hu p36)
   let p38:=fun hu=>k302 hu p37 p29
   let p39:=fun hu=>k205 p37 hu
   let p40:=fun hu=>k191 hu p37
   let p41:=fun hu=>k101 hu p37
   let p42:=fun hu=>k162 hu p29
   let p43:=fun hu=>k156 hu p29
   let p44:=fun hu=>k305 hu p39 p40 p41 p42 p43
   let p45:=nn (fun hu=>k8 p38 hu p44)
   let p46:=fun hu=>k83 hu p45
   let p47:=fun hu=>k93 hu a1
   k5 p34 p46 p47
  have k322:c 43 = 2 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k321 hu a0 a1
   let p1:=fun hu=>k273 hu a0
   let p2:=nn (fun hu=>k47 p0 hu p1)
   let p3:=nn (fun hu=>k319 p2 hu a0 a1)
   let p4:=fun hu=>k235 hu p3
   let p5:=fun hu=>k320 hu a0 a1
   let p6:=nn (fun hu=>k318 hu a0 a1)
   let p7:=fun hu=>k110 p6 hu
   let p8:=nn (fun hu=>k40 hu p5 p7)
   let p9:=fun hu=>k237 p8 hu
   let p10:=fun hu=>k250 hu p2
   let p11:=nn (fun hu=>k43 p9 p10 hu)
   let p12:=fun hu=>k233 hu p11
   let p13:=nn (fun hu=>k38 hu p4 p12)
   let p14:=fun hu=>k199 hu p13
   let p15:=fun hu=>k269 p2 hu
   let p16:=fun hu=>k119 p6 hu
   let p17:=nn (fun hu=>k56 hu p15 p16)
   let p18:=fun hu=>k69 hu p17
   let p19:=fun hu=>k74 hu a0
   let p20:=nn (fun hu=>k3 p18 hu p19)
   let p21:=fun hu=>k67 p20 hu
   let p22:=fun hu=>k243 p8 hu
   let p23:=nn (fun hu=>k312 p2 p21 p22 hu p19)
   let p24:=fun hu=>k204 hu p23
   let p25:=nn (fun hu=>k28 p14 hu p24)
   let p26:=fun hu=>k86 hu p25
   let p27:=fun hu=>k93 hu a0
   let p28:=nn (fun hu=>k5 hu p26 p27)
   let p29:=fun hu=>k82 p28 hu
   let p30:=fun hu=>k64 p20 hu
   let p31:=fun hu=>k184 hu p23
   let p32:=nn (fun hu=>k23 hu p30 p31)
   let p33:=fun hu=>k298 hu p32 a1
   let p34:=nn (fun hu=>k8 p29 hu p33)
   let p35:=fun hu=>k291 hu
   let p36:=fun hu=>k129 hu p32
   let p37:=fun hu=>k295 hu
   let p38:=fun hu=>k181 hu a1
   let p39:=nn (fun hu=>k22 p37 hu p38)
   let p40:=fun hu=>k127 hu p39
   let p41:=nn (fun hu=>k13 p36 p40 hu)
   let p42:=fun hu=>k126 p41 hu
   let p43:=nn (fun hu=>k21 p35 hu p42)
   k103 p34 p43
  have k323:c 40 = 2 → c 1 ≠ 0 → c 11 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k151 hu a0
   let p1:=nn (fun hu=>k16 hu a2 p0)
   let p2:=fun hu=>k143 p1 hu
   let p3:=fun hu=>k68 hu a0
   let p4:=nn (fun hu=>k3 a1 hu p3)
   let p5:=fun hu=>k64 p4 hu
   k23 p2 p5 a3
  have k324:c 30 = 1 → c 6 ≠ 0 → c 38 ≠ 2 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=nn (fun hu=>k51 hu p0 a2)
   let p2:=fun hu=>k256 hu p1
   let p3:=fun hu=>k109 hu a0
   let p4:=nn (fun hu=>k10 a1 p3 hu)
   let p5:=fun hu=>k113 p4 hu
   k44 p2 a3 p5
  have k325:c 6 ≠ 0 → c 40 ≠ 2 → c 30 ≠ 0 → c 38 ≠ 2 → c 29 ≠ 0 → c 34 ≠ 1 → c 25 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k324 hu a0 a3 a5
   let p1:=nn (fun hu=>k40 a2 p0 hu)
   let p2:=nn (fun hu=>k309 p1 a4 a6 hu a7)
   let p3:=fun hu=>k274 p2 hu
   let p4:=fun hu=>k110 hu p1
   let p5:=nn (fun hu=>k10 a0 hu p4)
   let p6:=fun hu=>k115 p5 hu
   k54 p3 p6 a1
  have k326:c 41 = 2 → c 21 = 1 → c 37 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k267 hu a0
   let p1:=nn (fun hu=>k47 a2 hu p0)
   let p2:=fun hu=>k272 p1 hu
   let p3:=nn (fun hu=>k57 hu p2 a3)
   let p4:=fun hu=>k72 hu p3
   let p5:=fun hu=>k147 hu p1
   let p6:=fun hu=>k184 hu a0
   let p7:=fun hu=>k323 hu p4 p5 p6
   let p8:=fun hu=>k250 hu p1
   let p9:=fun hu=>k220 hu p1
   let p10:=fun hu=>k91 hu p3
   let p11:=fun hu=>k86 hu a1
   let p12:=nn (fun hu=>k5 p10 p11 hu)
   let p13:=fun hu=>k90 p12 hu
   let p14:=nn (fun hu=>k33 hu p9 p13)
   let p15:=fun hu=>k216 p14 hu
   let p16:=fun hu=>k200 a1 hu
   let p17:=nn (fun hu=>k38 p15 p16 hu)
   let p18:=fun hu=>k233 p17 hu
   let p19:=nn (fun hu=>k43 hu p8 p18)
   let p20:=fun hu=>k237 hu p19
   let p21:=fun hu=>k197 a1 hu
   let p22:=fun hu=>k30 a1 hu
   let p23:=fun hu=>k304 hu p15 p21 p22
   let p24:=fun hu=>k254 hu p1
   let p25:=nn (fun hu=>k325 hu p7 p20 p23 p15 p24 p9 p0)
   let p26:=fun hu=>k114 p25 hu
   let p27:=nn (fun hu=>k54 p26 hu p7)
   let p28:=fun hu=>k67 hu p27
   let p29:=fun hu=>k117 p25 hu
   let p30:=fun hu=>k269 p1 hu
   let p31:=nn (fun hu=>k56 p29 p30 hu)
   let p32:=fun hu=>k71 hu p31
   k3 p4 p28 p32
  have k327:c 2 = 1 → c 19 ≠ 1 → c 18 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k75 a0 hu
   let p1:=nn (fun hu=>k25 hu p0 a2)
   let p2:=fun hu=>k185 p1 hu
   let p3:=fun hu=>k79 a0 hu
   let p4:=nn (fun hu=>k36 a3 p3 hu)
   let p5:=fun hu=>k195 hu p4
   k26 p2 a1 p5
  have k328:c 22 = 1 → c 18 ≠ 2 → c 27 ≠ 0 → c 20 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k293 hu
   let p1:=fun hu=>k191 hu a0
   let p2:=fun hu=>k327 hu p1 a1 a2
   let p3:=nn (fun hu=>k4 p0 p2 hu)
   let p4:=fun hu=>k78 p3 hu
   let p5:=nn (fun hu=>k27 a3 hu p4)
   let p6:=fun hu=>k159 hu p5
   let p7:=nn (fun hu=>k17 hu p6 a4)
   let p8:=fun hu=>k152 p7 hu
   let p9:=fun hu=>k174 hu a0
   let p10:=fun hu=>k294 hu
   let p11:=fun hu=>k137 hu p5
   let p12:=nn (fun hu=>k14 p10 p11 hu)
   let p13:=fun hu=>k136 p12 hu
   k20 p8 p9 p13
  have k329:c 22 = 0 → c 27 ≠ 0 → c 20 ≠ 0 → c 31 ≠ 1 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k293 hu
   let p1:=fun hu=>k207 a0 hu
   let p2:=nn (fun hu=>k42 p1 a3 hu)
   let p3:=fun hu=>k224 hu p2
   let p4:=nn (fun hu=>k36 a1 hu p3)
   let p5:=fun hu=>k79 hu p4
   let p6:=nn (fun hu=>k4 p0 p5 hu)
   let p7:=fun hu=>k294 hu
   let p8:=fun hu=>k124 hu a0
   let p9:=nn (fun hu=>k12 p8 a4 hu)
   let p10:=fun hu=>k121 p9 hu
   let p11:=nn (fun hu=>k14 p7 hu p10)
   let p12:=fun hu=>k137 p11 hu
   let p13:=nn (fun hu=>k27 a2 p12 hu)
   k78 p6 p13
  have k330:c 17 = 2 → c 5 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k295 hu
   let p1:=fun hu=>k181 hu a2
   let p2:=nn (fun hu=>k22 p0 hu p1)
   let p3:=fun hu=>k127 hu p2
   let p4:=fun hu=>k131 hu a0
   let p5:=nn (fun hu=>k13 hu p3 p4)
   let p6:=fun hu=>k132 p5 hu
   let p7:=fun hu=>k261 hu a2
   let p8:=nn (fun hu=>k45 p6 hu p7)
   let p9:=fun hu=>k171 hu p8
   let p10:=fun hu=>k163 hu a0
   let p11:=nn (fun hu=>k18 hu p9 p10)
   let p12:=fun hu=>k167 p11 hu
   let p13:=fun hu=>k164 p11 hu
   let p14:=fun hu=>k247 hu p8
   let p15:=fun hu=>k122 hu p2
   let p16:=fun hu=>k329 hu p12 p13 p14 p15
   let p17:=fun hu=>k212 hu a2
   let p18:=nn (fun hu=>k31 p16 hu p17)
   let p19:=fun hu=>k205 p18 hu
   let p20:=fun hu=>k157 hu a0
   let p21:=nn (fun hu=>k328 p18 hu p12 p13 p20)
   let p22:=fun hu=>k190 p21 hu
   let p23:=nn (fun hu=>k35 hu p19 p22)
   let p24:=fun hu=>k105 hu p23
   let p25:=fun hu=>k291 hu
   let p26:=fun hu=>k177 hu p21
   let p27:=nn (fun hu=>k21 p25 hu p26)
   let p28:=fun hu=>k103 hu p27
   k8 p24 p28 a1
  have k331:c 37 = 1 → c 17 ≠ 0 → c 29 ≠ 1 → c 28 ≠ 1 → c 3 ≠ 1 → c 21 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k269 a0 hu
   let p1:=fun hu=>k272 a0 hu
   let p2:=fun hu=>k322 hu a6
   let p3:=nn (fun hu=>k57 hu p1 p2)
   let p4:=fun hu=>k72 hu p3
   let p5:=fun hu=>k91 hu p3
   let p6:=nn (fun hu=>k5 p5 a4 hu)
   let p7:=fun hu=>k84 p6 hu
   let p8:=fun hu=>k330 hu p7 a6
   let p9:=nn (fun hu=>k23 a1 hu p8)
   let p10:=fun hu=>k64 hu p9
   let p11:=nn (fun hu=>k3 p4 p10 hu)
   let p12:=fun hu=>k71 p11 hu
   let p13:=nn (fun hu=>k56 hu p0 p12)
   let p14:=fun hu=>k117 hu p13
   let p15:=fun hu=>k147 hu a0
   let p16:=fun hu=>k323 hu p4 p15 p8
   let p17:=fun hu=>k250 hu a0
   let p18:=fun hu=>k220 hu a0
   let p19:=fun hu=>k90 p6 hu
   let p20:=nn (fun hu=>k33 hu p18 p19)
   let p21:=fun hu=>k216 p20 hu
   let p22:=nn (fun hu=>k38 p21 a2 hu)
   let p23:=fun hu=>k233 p22 hu
   let p24:=nn (fun hu=>k43 hu p17 p23)
   let p25:=fun hu=>k237 hu p24
   let p26:=fun hu=>k304 hu p21 a3 a5
   let p27:=fun hu=>k254 hu a0
   let p28:=fun hu=>k50 a0 hu
   k325 p14 p16 p25 p26 p21 p27 p18 p28
  have k332:c 38 = 1 → c 30 ≠ 0 → c 6 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 hu a0
   let p1:=nn (fun hu=>k44 hu p0 a3)
   let p2:=fun hu=>k111 hu p1
   let p3:=fun hu=>k241 hu a0
   let p4:=nn (fun hu=>k40 a1 p3 hu)
   let p5:=fun hu=>k110 hu p4
   k10 p2 a2 p5
  have k333:c 30 ≠ 0 → c 6 ≠ 1 → c 38 ≠ 0 → c 34 ≠ 2 → c 32 ≠ 2 → c 28 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k332 hu a0 a1 a3
   let p1:=nn (fun hu=>k51 a2 p0 hu)
   let p2:=nn (fun hu=>k304 p1 hu a5 a6)
   let p3:=fun hu=>k231 p2 hu
   let p4:=fun hu=>k242 hu p1
   let p5:=nn (fun hu=>k40 a0 hu p4)
   let p6:=fun hu=>k238 p5 hu
   k43 p3 p6 a4
  have k334:c 6 ≠ 1 → c 40 ≠ 0 → c 38 ≠ 0 → c 39 ≠ 2 → c 34 ≠ 2 → c 32 ≠ 2 → c 28 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k333 hu a0 a2 a4 a5 a6 a7)
   let p1:=fun hu=>k243 p0 hu
   let p2:=nn (fun hu=>k53 p1 hu a3)
   let p3:=fun hu=>k275 p2 hu
   let p4:=fun hu=>k108 hu p0
   let p5:=nn (fun hu=>k10 p4 a0 hu)
   let p6:=fun hu=>k116 p5 hu
   k54 a1 p3 p6
  have k335:c 17 ≠ 2 → c 38 ≠ 0 → c 42 ≠ 2 → c 39 ≠ 2 → c 34 ≠ 2 → c 32 ≠ 2 → c 11 ≠ 2 → c 17 ≠ 0 → c 28 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k23 a7 hu a0)
   let p1:=fun hu=>k144 hu p0
   let p2:=nn (fun hu=>k16 hu p1 a6)
   let p3:=fun hu=>k149 p2 hu
   let p4:=nn (fun hu=>k334 hu p3 a1 a3 a4 a5 a8 a9)
   let p5:=fun hu=>k115 p4 hu
   let p6:=nn (fun hu=>k54 p3 p5 hu)
   let p7:=fun hu=>k118 p4 hu
   let p8:=nn (fun hu=>k56 hu p7 a2)
   let p9:=fun hu=>k69 hu p8
   k323 p6 p9 p1 a0
  have k336:c 21 = 1 → c 37 ≠ 0 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k86 hu a0
   let p1:=fun hu=>k197 a0 hu
   let p2:=fun hu=>k203 a0 hu
   let p3:=fun hu=>k322 hu a2
   let p4:=fun hu=>k326 hu a0 a1 p3
   let p5:=nn (fun hu=>k55 hu p2 p4)
   let p6:=fun hu=>k182 hu p5
   let p7:=fun hu=>k200 a0 hu
   let p8:=fun hu=>k30 a0 hu
   let p9:=fun hu=>k331 hu p6 p7 p1 p0 p8 a2
   let p10:=nn (fun hu=>k47 a1 p9 hu)
   let p11:=fun hu=>k227 hu p10
   let p12:=nn (fun hu=>k37 hu p1 p11)
   let p13:=fun hu=>k228 p12 hu
   let p14:=fun hu=>k270 p10 hu
   let p15:=fun hu=>k264 p10 hu
   let p16:=fun hu=>k255 hu p10
   let p17:=fun hu=>k251 hu p10
   let p18:=fun hu=>k148 hu p10
   let p19:=nn (fun hu=>k335 hu p13 p14 p15 p16 p17 p18 p6 p1 p8)
   let p20:=nn (fun hu=>k330 p19 hu a2)
   let p21:=fun hu=>k84 hu p20
   let p22:=nn (fun hu=>k5 hu p0 p21)
   let p23:=fun hu=>k91 p22 hu
   let p24:=nn (fun hu=>k57 p23 hu p3)
   let p25:=fun hu=>k73 hu p24
   let p26:=fun hu=>k65 hu p19
   let p27:=nn (fun hu=>k3 hu p25 p26)
   let p28:=fun hu=>k66 p27 hu
   let p29:=nn (fun hu=>k334 hu p28 p13 p15 p16 p17 p1 p8)
   let p30:=fun hu=>k69 p27 hu
   let p31:=nn (fun hu=>k56 p30 hu p14)
   k118 p29 p31
  have k337:c 17 = 2 → c 3 ≠ 0 → c 1 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k330 a0 hu a3)
   let p1:=fun hu=>k84 hu p0
   let p2:=nn (fun hu=>k5 a1 hu p1)
   let p3:=fun hu=>k65 hu a0
   let p4:=nn (fun hu=>k3 hu a2 p3)
   let p5:=fun hu=>k72 p4 hu
   let p6:=fun hu=>k322 hu a3
   let p7:=nn (fun hu=>k57 p5 hu p6)
   k92 p2 p7
  have k338:c 21 = 0 → c 38 ≠ 0 → c 1 ≠ 1 → c 37 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=fun hu=>k196 a0 hu
   let p2:=fun hu=>k227 hu a3
   let p3:=nn (fun hu=>k37 p1 hu p2)
   let p4:=fun hu=>k229 p3 hu
   let p5:=nn (fun hu=>k51 a1 p4 hu)
   let p6:=fun hu=>k236 hu p5
   let p7:=nn (fun hu=>k38 p0 hu p6)
   let p8:=fun hu=>k232 p7 hu
   let p9:=fun hu=>k251 hu a3
   let p10:=nn (fun hu=>k43 hu p8 p9)
   let p11:=fun hu=>k237 hu p10
   let p12:=fun hu=>k242 hu p5
   let p13:=nn (fun hu=>k40 p11 hu p12)
   let p14:=fun hu=>k202 a0 hu
   let p15:=fun hu=>k267 a3 hu
   let p16:=nn (fun hu=>k55 p14 hu p15)
   let p17:=fun hu=>k183 hu p16
   let p18:=fun hu=>k85 hu a0
   let p19:=fun hu=>k337 hu p18 a2 a4
   let p20:=nn (fun hu=>k23 hu p17 p19)
   let p21:=fun hu=>k143 hu p20
   let p22:=fun hu=>k148 hu a3
   let p23:=nn (fun hu=>k16 p21 hu p22)
   let p24:=fun hu=>k150 p23 hu
   let p25:=fun hu=>k63 hu p20
   let p26:=nn (fun hu=>k3 p25 a2 hu)
   let p27:=fun hu=>k68 p26 hu
   let p28:=nn (fun hu=>k54 hu p24 p27)
   let p29:=fun hu=>k274 hu p28
   let p30:=fun hu=>k264 a3 hu
   let p31:=nn (fun hu=>k53 p29 hu p30)
   k244 p13 p31
  have k339:c 3 = 1 → c 40 ≠ 2 → c 17 ≠ 2 → c 29 ≠ 2 → c 38 ≠ 0 → c 37 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k89 a0 hu
   let p1:=fun hu=>k221 hu a5
   let p2:=nn (fun hu=>k33 hu p0 p1)
   let p3:=fun hu=>k216 p2 hu
   let p4:=nn (fun hu=>k38 p3 hu a3)
   let p5:=fun hu=>k232 p4 hu
   let p6:=fun hu=>k251 hu a5
   let p7:=nn (fun hu=>k43 hu p5 p6)
   let p8:=fun hu=>k237 hu p7
   let p9:=fun hu=>k235 p4 hu
   let p10:=nn (fun hu=>k51 a4 p9 hu)
   let p11:=fun hu=>k242 hu p10
   let p12:=nn (fun hu=>k40 p8 hu p11)
   let p13:=fun hu=>k244 p12 hu
   let p14:=fun hu=>k264 a5 hu
   let p15:=nn (fun hu=>k53 hu p13 p14)
   let p16:=fun hu=>k274 p15 hu
   let p17:=nn (fun hu=>k54 p16 hu a1)
   let p18:=fun hu=>k150 hu p17
   let p19:=fun hu=>k148 hu a5
   let p20:=nn (fun hu=>k16 hu p18 p19)
   let p21:=fun hu=>k143 p20 hu
   let p22:=nn (fun hu=>k23 p21 hu a2)
   let p23:=fun hu=>k301 hu p22 a6
   let p24:=fun hu=>k212 hu a6
   let p25:=nn (fun hu=>k31 p23 hu p24)
   let p26:=fun hu=>k302 hu p25 p22
   let p27:=fun hu=>k83 a0 hu
   let p28:=fun hu=>k205 p25 hu
   let p29:=fun hu=>k191 hu p25
   let p30:=fun hu=>k101 hu p25
   let p31:=fun hu=>k162 hu p22
   let p32:=fun hu=>k156 hu p22
   let p33:=fun hu=>k305 hu p28 p29 p30 p31 p32
   k8 p26 p27 p33
  have k340:c 30 ≠ 0 → c 30 ≠ 1 → c 38 ≠ 0 → c 6 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k332 hu a0 a3 a4
   let p1:=nn (fun hu=>k40 a0 a1 hu)
   let p2:=fun hu=>k242 p1 hu
   k51 a2 p0 p2
  have k341:c 40 ≠ 2 → c 17 ≠ 2 → c 29 ≠ 2 → c 3 ≠ 2 → c 38 ≠ 0 → c 6 ≠ 1 → c 37 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k291 hu
   let p1:=fun hu=>k339 hu a0 a1 a2 a4 a6 a7
   let p2:=nn (fun hu=>k5 hu p1 a3)
   let p3:=fun hu=>k82 p2 hu
   let p4:=fun hu=>k88 p2 hu
   let p5:=fun hu=>k221 hu a6
   let p6:=nn (fun hu=>k33 p4 hu p5)
   let p7:=fun hu=>k217 p6 hu
   let p8:=nn (fun hu=>k38 hu p7 a2)
   let p9:=fun hu=>k231 p8 hu
   let p10:=fun hu=>k251 hu a6
   let p11:=nn (fun hu=>k43 p9 hu p10)
   let p12:=fun hu=>k238 hu p11
   let p13:=fun hu=>k255 hu a6
   let p14:=nn (fun hu=>k340 hu p12 a4 a5 p13)
   let p15:=fun hu=>k243 p14 hu
   let p16:=fun hu=>k264 a6 hu
   let p17:=nn (fun hu=>k53 p15 hu p16)
   let p18:=fun hu=>k275 p17 hu
   let p19:=nn (fun hu=>k54 hu p18 a0)
   let p20:=fun hu=>k149 hu p19
   let p21:=fun hu=>k148 hu a6
   let p22:=nn (fun hu=>k16 p20 hu p21)
   let p23:=fun hu=>k144 p22 hu
   let p24:=nn (fun hu=>k23 hu p23 a1)
   let p25:=fun hu=>k298 hu p24 a7
   let p26:=nn (fun hu=>k8 p3 hu p25)
   let p27:=fun hu=>k103 p26 hu
   let p28:=fun hu=>k129 hu p24
   let p29:=fun hu=>k295 hu
   let p30:=fun hu=>k181 hu a7
   let p31:=nn (fun hu=>k22 p29 hu p30)
   let p32:=fun hu=>k127 hu p31
   let p33:=nn (fun hu=>k13 p28 p32 hu)
   let p34:=fun hu=>k126 p33 hu
   k21 p0 p27 p34
  have k342:c 40 = 2 → c 29 ≠ 2 → c 3 ≠ 2 → c 38 ≠ 0 → c 42 = 1 → c 37 = 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k70 hu a4
   let p1:=fun hu=>k68 hu a0
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k72 p2 hu
   let p4:=nn (fun hu=>k57 p3 hu a6)
   let p5:=fun hu=>k92 hu p4
   let p6:=nn (fun hu=>k5 hu p5 a2)
   let p7:=fun hu=>k88 p6 hu
   let p8:=fun hu=>k221 hu a5
   let p9:=nn (fun hu=>k33 p7 hu p8)
   let p10:=fun hu=>k118 hu a4
   let p11:=fun hu=>k116 hu a0
   let p12:=nn (fun hu=>k10 hu p10 p11)
   let p13:=fun hu=>k108 p12 hu
   let p14:=fun hu=>k255 hu a5
   let p15:=nn (fun hu=>k340 p13 hu a3 p10 p14)
   let p16:=fun hu=>k238 p15 hu
   let p17:=fun hu=>k251 hu a5
   let p18:=nn (fun hu=>k43 hu p16 p17)
   let p19:=fun hu=>k231 hu p18
   let p20:=nn (fun hu=>k38 p19 hu a1)
   k217 p9 p20
  have k343:c 38 ≠ 0 → c 42 = 1 → c 37 = 2 → c 21 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k70 hu a1
   let p1:=fun hu=>k338 hu a0 p0 a2 a4
   let p2:=nn (fun hu=>k28 p1 a3 hu)
   let p3:=fun hu=>k201 p2 hu
   let p4:=fun hu=>k87 hu p2
   let p5:=fun hu=>k273 a2 hu
   let p6:=fun hu=>k342 hu p3 p4 a0 a1 a2 p5
   let p7:=fun hu=>k118 hu a1
   let p8:=nn (fun hu=>k341 p6 hu p3 p4 a0 p7 a2 a4)
   let p9:=fun hu=>k65 hu p8
   let p10:=nn (fun hu=>k3 hu p0 p9)
   let p11:=fun hu=>k66 p10 hu
   let p12:=nn (fun hu=>k54 p11 hu p6)
   let p13:=fun hu=>k275 hu p12
   let p14:=fun hu=>k264 a2 hu
   let p15:=nn (fun hu=>k53 hu p13 p14)
   let p16:=fun hu=>k243 hu p15
   let p17:=fun hu=>k255 hu a2
   let p18:=nn (fun hu=>k340 p16 hu a0 p7 p17)
   let p19:=nn (fun hu=>k337 p8 hu p0 a4)
   let p20:=fun hu=>k88 p19 hu
   let p21:=fun hu=>k221 hu a2
   let p22:=nn (fun hu=>k33 p20 hu p21)
   let p23:=fun hu=>k217 p22 hu
   let p24:=nn (fun hu=>k38 hu p23 p3)
   let p25:=fun hu=>k231 p24 hu
   let p26:=fun hu=>k251 hu a2
   let p27:=nn (fun hu=>k43 p25 hu p26)
   k238 p18 p27
  have k344:c 3 = 0 → c 29 ≠ 0 → c 25 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k88 a0 hu
   let p1:=nn (fun hu=>k33 p0 hu a2)
   let p2:=fun hu=>k217 p1 hu
   let p3:=fun hu=>k85 a0 hu
   let p4:=nn (fun hu=>k28 p3 a3 hu)
   let p5:=fun hu=>k201 p4 hu
   k38 a1 p2 p5
  have k345:c 3 = 1 → c 40 ≠ 0 → c 17 ≠ 2 → c 1 ≠ 1 → c 11 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k92 a0 hu
   let p1:=fun hu=>k322 hu a5
   let p2:=nn (fun hu=>k57 hu p0 p1)
   let p3:=fun hu=>k72 hu p2
   let p4:=nn (fun hu=>k3 p3 a3 hu)
   let p5:=fun hu=>k68 p4 hu
   let p6:=nn (fun hu=>k54 a1 hu p5)
   let p7:=fun hu=>k150 hu p6
   let p8:=nn (fun hu=>k16 hu p7 a4)
   let p9:=fun hu=>k143 p8 hu
   let p10:=nn (fun hu=>k23 p9 hu a2)
   let p11:=fun hu=>k301 hu p10 a5
   let p12:=fun hu=>k212 hu a5
   let p13:=nn (fun hu=>k31 p11 hu p12)
   let p14:=fun hu=>k302 hu p13 p10
   let p15:=fun hu=>k83 a0 hu
   let p16:=fun hu=>k205 p13 hu
   let p17:=fun hu=>k191 hu p13
   let p18:=fun hu=>k101 hu p13
   let p19:=fun hu=>k162 hu p10
   let p20:=fun hu=>k156 hu p10
   let p21:=fun hu=>k305 hu p16 p17 p18 p19 p20
   k8 p14 p15 p21
  have k346:c 40 ≠ 0 → c 42 = 1 → c 37 = 2 → c 21 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k343 hu a1 a2 a3 a4)
   let p1:=fun hu=>k234 hu p0
   let p2:=fun hu=>k221 hu a2
   let p3:=fun hu=>k344 hu p1 p2 a3
   let p4:=fun hu=>k70 hu a1
   let p5:=fun hu=>k337 hu p3 p4 a4
   let p6:=fun hu=>k148 hu a2
   let p7:=fun hu=>k345 hu a0 p5 p4 p6 a4
   let p8:=nn (fun hu=>k5 p3 p7 hu)
   let p9:=fun hu=>k87 p8 hu
   let p10:=nn (fun hu=>k28 hu a3 p9)
   let p11:=fun hu=>k202 p10 hu
   let p12:=fun hu=>k267 a2 hu
   let p13:=nn (fun hu=>k55 p11 hu p12)
   let p14:=fun hu=>k183 hu p13
   let p15:=nn (fun hu=>k23 hu p14 p5)
   let p16:=fun hu=>k143 hu p15
   let p17:=nn (fun hu=>k16 p16 hu p6)
   let p18:=fun hu=>k150 p17 hu
   let p19:=fun hu=>k63 hu p15
   let p20:=nn (fun hu=>k3 p19 p4 hu)
   let p21:=fun hu=>k68 p20 hu
   k54 a0 p18 p21
  have k347:c 42 = 1 → c 37 = 2 → c 21 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k343 hu a0 a1 a2 a3)
   let p1:=fun hu=>k240 hu p0
   let p2:=nn (fun hu=>k346 hu a0 a1 a2 a3)
   let p3:=fun hu=>k274 hu p2
   let p4:=fun hu=>k264 a1 hu
   let p5:=nn (fun hu=>k53 p3 hu p4)
   let p6:=fun hu=>k244 hu p5
   let p7:=fun hu=>k114 hu p2
   let p8:=fun hu=>k118 hu a0
   let p9:=nn (fun hu=>k10 p7 p8 hu)
   let p10:=fun hu=>k110 p9 hu
   k40 p1 p6 p10
  have k348:c 38 = 0 → c 30 ≠ 1 → c 6 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k256 hu a0
   let p1:=nn (fun hu=>k44 p0 hu a3)
   let p2:=fun hu=>k112 hu p1
   let p3:=fun hu=>k240 hu a0
   let p4:=nn (fun hu=>k40 p3 a1 hu)
   let p5:=fun hu=>k110 hu p4
   k10 a2 p2 p5
  have k349:c 3 = 0 → c 17 ≠ 1 → c 1 ≠ 0 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu
   let p1:=fun hu=>k82 a0 hu
   let p2:=fun hu=>k91 a0 hu
   let p3:=fun hu=>k322 hu a3
   let p4:=nn (fun hu=>k57 p2 hu p3)
   let p5:=fun hu=>k73 hu p4
   let p6:=nn (fun hu=>k3 a2 p5 hu)
   let p7:=fun hu=>k65 p6 hu
   let p8:=nn (fun hu=>k23 hu a1 p7)
   let p9:=fun hu=>k298 hu p8 a3
   let p10:=nn (fun hu=>k8 p1 hu p9)
   let p11:=fun hu=>k103 p10 hu
   let p12:=fun hu=>k129 hu p8
   let p13:=fun hu=>k295 hu
   let p14:=fun hu=>k181 hu a3
   let p15:=nn (fun hu=>k22 p13 hu p14)
   let p16:=fun hu=>k127 hu p15
   let p17:=nn (fun hu=>k13 p12 p16 hu)
   let p18:=fun hu=>k126 p17 hu
   k21 p0 p11 p18
  have k350:c 21 = 2 → c 17 ≠ 2 → c 3 ≠ 0 → c 40 ≠ 2 → c 38 ≠ 0 → c 37 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k201 a0 hu
   let p1:=fun hu=>k339 hu a3 a1 p0 a4 a5 a6
   let p2:=fun hu=>k87 hu a0
   k5 a2 p1 p2
  have k351:c 21 = 0 → c 38 ≠ 0 → c 30 ≠ 1 → c 37 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k196 a0 hu
   let p1:=fun hu=>k227 hu a3
   let p2:=nn (fun hu=>k37 p0 hu p1)
   let p3:=fun hu=>k229 p2 hu
   let p4:=nn (fun hu=>k51 a1 p3 hu)
   let p5:=fun hu=>k242 hu p4
   let p6:=nn (fun hu=>k40 hu a2 p5)
   let p7:=fun hu=>k237 p6 hu
   let p8:=fun hu=>k199 a0 hu
   let p9:=fun hu=>k236 hu p4
   let p10:=nn (fun hu=>k38 p8 hu p9)
   let p11:=fun hu=>k232 p10 hu
   let p12:=fun hu=>k251 hu a3
   k43 p7 p11 p12
  have k352:c 29 = 1 → c 38 ≠ 0 → c 30 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k232 a0 hu
   let p1:=nn (fun hu=>k43 hu p0 a3)
   let p2:=fun hu=>k237 hu p1
   let p3:=fun hu=>k235 a0 hu
   let p4:=nn (fun hu=>k51 a1 p3 hu)
   let p5:=fun hu=>k242 hu p4
   k40 p2 a2 p5
  have k353:c 39 = 1 → c 37 = 2 → c 21 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k244 hu a0
   let p1:=fun hu=>k347 hu a1 a2 a3
   let p2:=fun hu=>k270 a1 hu
   let p3:=nn (fun hu=>k56 hu p1 p2)
   let p4:=fun hu=>k117 hu p3
   let p5:=fun hu=>k255 hu a1
   let p6:=fun hu=>k348 hu p0 p4 p5
   let p7:=fun hu=>k251 hu a1
   let p8:=fun hu=>k352 hu p6 p0 p7
   let p9:=fun hu=>k351 hu p6 p0 a1
   let p10:=nn (fun hu=>k28 p9 a2 hu)
   let p11:=fun hu=>k201 p10 hu
   let p12:=nn (fun hu=>k38 hu p8 p11)
   let p13:=fun hu=>k216 hu p12
   let p14:=fun hu=>k221 hu a1
   let p15:=nn (fun hu=>k33 p13 hu p14)
   let p16:=fun hu=>k89 hu p15
   let p17:=fun hu=>k87 hu p10
   let p18:=nn (fun hu=>k5 hu p16 p17)
   let p19:=fun hu=>k69 hu p3
   let p20:=nn (fun hu=>k349 p18 hu p19 a3)
   let p21:=fun hu=>k144 hu p20
   let p22:=fun hu=>k148 hu a1
   let p23:=nn (fun hu=>k16 hu p21 p22)
   let p24:=fun hu=>k275 a0 hu
   let p25:=fun hu=>k24 p20 hu
   let p26:=fun hu=>k323 hu p19 p21 p25
   let p27:=nn (fun hu=>k54 hu p24 p26)
   k149 p23 p27
  have k354:c 30 ≠ 1 → c 38 ≠ 0 → c 37 = 2 → c 21 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k251 hu a2
   let p1:=fun hu=>k352 hu a1 a0 p0
   let p2:=fun hu=>k351 hu a1 a0 a2
   let p3:=nn (fun hu=>k28 p2 a3 hu)
   let p4:=fun hu=>k201 p3 hu
   let p5:=nn (fun hu=>k38 hu p1 p4)
   let p6:=fun hu=>k216 hu p5
   let p7:=fun hu=>k221 hu a2
   let p8:=nn (fun hu=>k33 p6 hu p7)
   let p9:=fun hu=>k89 hu p8
   let p10:=fun hu=>k87 hu p3
   let p11:=nn (fun hu=>k5 hu p9 p10)
   let p12:=fun hu=>k347 hu a2 a3 a4
   let p13:=fun hu=>k270 a2 hu
   let p14:=nn (fun hu=>k56 hu p12 p13)
   let p15:=fun hu=>k69 hu p14
   let p16:=fun hu=>k353 hu a2 a3 a4
   let p17:=fun hu=>k264 a2 hu
   let p18:=nn (fun hu=>k53 hu p16 p17)
   let p19:=fun hu=>k274 p18 hu
   let p20:=fun hu=>k243 hu p18
   let p21:=fun hu=>k255 hu a2
   let p22:=nn (fun hu=>k340 p20 a0 a1 hu p21)
   let p23:=fun hu=>k115 p22 hu
   let p24:=nn (fun hu=>k54 p19 p23 hu)
   let p25:=fun hu=>k68 hu p24
   let p26:=nn (fun hu=>k3 p15 hu p25)
   let p27:=fun hu=>k64 p26 hu
   k349 p11 p27 p15 a4
  have k355:c 38 ≠ 0 → c 37 = 2 → c 21 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k353 hu a1 a2 a3
   let p1:=fun hu=>k264 a1 hu
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k274 p2 hu
   let p4:=fun hu=>k347 hu a1 a2 a3
   let p5:=fun hu=>k270 a1 hu
   let p6:=nn (fun hu=>k56 hu p4 p5)
   let p7:=fun hu=>k117 hu p6
   let p8:=nn (fun hu=>k354 hu a0 a1 a2 a3)
   let p9:=fun hu=>k109 hu p8
   let p10:=nn (fun hu=>k10 p7 p9 hu)
   let p11:=fun hu=>k116 p10 hu
   let p12:=nn (fun hu=>k54 p3 hu p11)
   let p13:=fun hu=>k67 hu p12
   let p14:=fun hu=>k338 hu a0 p13 a1 a3
   let p15:=fun hu=>k238 p8 hu
   let p16:=fun hu=>k251 hu a1
   let p17:=nn (fun hu=>k43 hu p15 p16)
   let p18:=fun hu=>k231 hu p17
   let p19:=fun hu=>k221 hu a1
   let p20:=fun hu=>k344 hu p18 p19 a2
   let p21:=fun hu=>k337 hu p20 p13 a3
   let p22:=fun hu=>k350 hu p21 p20 p11 a0 a1 a3
   k28 p14 a2 p22
  have k356:c 37 = 2 → c 21 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k355 hu a0 a1 a2)
   let p1:=fun hu=>k234 hu p0
   let p2:=fun hu=>k221 hu a0
   let p3:=fun hu=>k344 hu p1 p2 a1
   let p4:=fun hu=>k353 hu a0 a1 a2
   let p5:=fun hu=>k264 a0 hu
   let p6:=nn (fun hu=>k53 hu p4 p5)
   let p7:=fun hu=>k274 p6 hu
   let p8:=fun hu=>k347 hu a0 a1 a2
   let p9:=fun hu=>k270 a0 hu
   let p10:=nn (fun hu=>k56 hu p8 p9)
   let p11:=fun hu=>k117 hu p10
   let p12:=fun hu=>k255 hu a0
   let p13:=nn (fun hu=>k348 p0 hu p11 p12)
   let p14:=fun hu=>k109 hu p13
   let p15:=nn (fun hu=>k10 p11 p14 hu)
   let p16:=fun hu=>k116 p15 hu
   let p17:=nn (fun hu=>k54 p7 hu p16)
   let p18:=fun hu=>k67 hu p17
   let p19:=fun hu=>k337 hu p3 p18 a2
   let p20:=fun hu=>k148 hu a0
   let p21:=fun hu=>k345 hu p7 p19 p18 p20 a2
   let p22:=nn (fun hu=>k5 p3 p21 hu)
   let p23:=fun hu=>k87 p22 hu
   let p24:=nn (fun hu=>k28 hu a1 p23)
   let p25:=fun hu=>k202 p24 hu
   let p26:=fun hu=>k150 hu p17
   let p27:=nn (fun hu=>k16 hu p26 p20)
   let p28:=fun hu=>k143 p27 hu
   let p29:=nn (fun hu=>k23 p28 hu p19)
   let p30:=fun hu=>k183 p29 hu
   let p31:=fun hu=>k267 a0 hu
   k55 p25 p30 p31
  have k357:c 38 = 0 → c 1 ≠ 0 → c 42 ≠ 1 → c 41 ≠ 1 → c 34 ≠ 1 → c 28 ≠ 1 → c 25 ≠ 1 → c 11 ≠ 1 → c 37 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k228 hu a0
   let p1:=nn (fun hu=>k37 p0 a5 hu)
   let p2:=fun hu=>k198 hu p1
   let p3:=nn (fun hu=>k28 hu a9 p2)
   let p4:=fun hu=>k202 p3 hu
   let p5:=nn (fun hu=>k55 p4 a3 hu)
   let p6:=fun hu=>k184 hu p5
   let p7:=fun hu=>k323 hu a1 a7 p6
   let p8:=fun hu=>k240 hu a0
   let p9:=fun hu=>k52 a0 hu
   let p10:=fun hu=>k234 hu a0
   let p11:=nn (fun hu=>k325 hu p7 p8 p9 p10 a4 a6 a8)
   let p12:=fun hu=>k114 p11 hu
   let p13:=nn (fun hu=>k54 p12 hu p7)
   let p14:=fun hu=>k67 hu p13
   let p15:=fun hu=>k117 p11 hu
   let p16:=nn (fun hu=>k56 p15 a2 hu)
   let p17:=fun hu=>k71 hu p16
   k3 a1 p14 p17
  have k358:c 21 ≠ 2 → c 29 ≠ 0 → c 1 ≠ 0 → c 42 ≠ 1 → c 41 ≠ 1 → c 34 ≠ 1 → c 32 ≠ 1 → c 28 ≠ 1 → c 25 ≠ 1 → c 11 ≠ 1 → c 37 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k28 hu a11 a0)
   let p1:=fun hu=>k202 p0 hu
   let p2:=nn (fun hu=>k55 p1 a4 hu)
   let p3:=fun hu=>k184 hu p2
   let p4:=fun hu=>k323 hu a2 a9 p3
   let p5:=fun hu=>k357 hu a2 a3 a4 a5 a7 a8 a9 a10 a11
   let p6:=fun hu=>k304 hu a1 a7 a0
   let p7:=nn (fun hu=>k51 p5 hu p6)
   let p8:=fun hu=>k235 hu p7
   let p9:=nn (fun hu=>k38 a1 p8 hu)
   let p10:=fun hu=>k233 p9 hu
   let p11:=nn (fun hu=>k43 hu a6 p10)
   let p12:=fun hu=>k237 hu p11
   let p13:=nn (fun hu=>k325 hu p4 p12 p6 a1 a5 a8 a10)
   let p14:=fun hu=>k114 p13 hu
   let p15:=nn (fun hu=>k54 p14 hu p4)
   let p16:=fun hu=>k67 hu p15
   let p17:=fun hu=>k117 p13 hu
   let p18:=nn (fun hu=>k56 p17 a3 hu)
   let p19:=fun hu=>k71 hu p18
   k3 a2 p16 p19
  have k359:c 17 = 1 → c 5 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k301 hu a0 a2
   let p1:=fun hu=>k212 hu a2
   let p2:=nn (fun hu=>k31 p0 hu p1)
   let p3:=fun hu=>k302 hu p2 a0
   let p4:=fun hu=>k205 p2 hu
   let p5:=fun hu=>k191 hu p2
   let p6:=fun hu=>k101 hu p2
   let p7:=fun hu=>k162 hu a0
   let p8:=fun hu=>k156 hu a0
   let p9:=fun hu=>k305 hu p4 p5 p6 p7 p8
   k8 p3 a1 p9
  have k360:c 29 ≠ 0 → c 37 ≠ 0 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k336 hu a1 a2
   let p1:=fun hu=>k356 hu p0 a2
   let p2:=nn (fun hu=>k47 a1 hu p1)
   let p3:=fun hu=>k254 hu p2
   let p4:=fun hu=>k272 p2 hu
   let p5:=fun hu=>k322 hu a2
   let p6:=nn (fun hu=>k57 hu p4 p5)
   let p7:=fun hu=>k72 hu p6
   let p8:=fun hu=>k269 p2 hu
   let p9:=fun hu=>k266 p2 hu
   let p10:=fun hu=>k226 hu p2
   let p11:=fun hu=>k220 hu p2
   let p12:=fun hu=>k147 hu p2
   let p13:=fun hu=>k357 hu p7 p8 p9 p3 p10 p11 p12 p1 p0
   let p14:=fun hu=>k250 hu p2
   let p15:=nn (fun hu=>k358 hu a0 p7 p8 p9 p3 p14 p10 p11 p12 p1 p0)
   let p16:=fun hu=>k201 p15 hu
   let p17:=nn (fun hu=>k38 a0 hu p16)
   let p18:=fun hu=>k235 p17 hu
   let p19:=nn (fun hu=>k51 p13 p18 hu)
   let p20:=fun hu=>k258 hu p19
   let p21:=nn (fun hu=>k44 hu p3 p20)
   let p22:=fun hu=>k111 hu p21
   let p23:=fun hu=>k204 p15 hu
   let p24:=nn (fun hu=>k55 hu p9 p23)
   let p25:=fun hu=>k182 hu p24
   let p26:=fun hu=>k91 hu p6
   let p27:=fun hu=>k87 hu p15
   let p28:=nn (fun hu=>k5 p26 hu p27)
   let p29:=fun hu=>k83 p28 hu
   let p30:=fun hu=>k359 hu p29 a2
   let p31:=nn (fun hu=>k23 p25 p30 hu)
   let p32:=fun hu=>k145 hu p31
   let p33:=nn (fun hu=>k16 hu p12 p32)
   let p34:=fun hu=>k149 p33 hu
   let p35:=nn (fun hu=>k337 p31 p26 hu a2)
   let p36:=fun hu=>k67 p35 hu
   let p37:=nn (fun hu=>k54 p34 p36 hu)
   let p38:=fun hu=>k116 hu p37
   let p39:=nn (fun hu=>k10 p22 hu p38)
   let p40:=fun hu=>k65 hu p31
   let p41:=nn (fun hu=>k312 p2 p36 hu p23 p40)
   let p42:=fun hu=>k243 hu p41
   let p43:=fun hu=>k242 hu p19
   let p44:=nn (fun hu=>k40 p42 hu p43)
   k109 p39 p44
  have k361:c 37 ≠ 0 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k360 hu a0 a1)
   let p1:=fun hu=>k336 hu a0 a1
   let p2:=fun hu=>k356 hu p1 a1
   let p3:=nn (fun hu=>k47 a0 hu p2)
   let p4:=fun hu=>k254 hu p3
   let p5:=fun hu=>k250 hu p3
   let p6:=fun hu=>k266 p3 hu
   let p7:=fun hu=>k199 hu p0
   let p8:=nn (fun hu=>k28 p7 p1 hu)
   let p9:=fun hu=>k204 p8 hu
   let p10:=nn (fun hu=>k55 hu p6 p9)
   let p11:=fun hu=>k182 hu p10
   let p12:=fun hu=>k272 p3 hu
   let p13:=fun hu=>k322 hu a1
   let p14:=nn (fun hu=>k57 hu p12 p13)
   let p15:=fun hu=>k91 hu p14
   let p16:=fun hu=>k87 hu p8
   let p17:=nn (fun hu=>k5 p15 hu p16)
   let p18:=fun hu=>k83 p17 hu
   let p19:=fun hu=>k359 hu p18 a1
   let p20:=nn (fun hu=>k23 p11 p19 hu)
   let p21:=nn (fun hu=>k337 p20 p15 hu a1)
   let p22:=fun hu=>k67 p21 hu
   let p23:=fun hu=>k65 hu p20
   let p24:=nn (fun hu=>k312 p3 p22 hu p9 p23)
   let p25:=fun hu=>k243 hu p24
   let p26:=fun hu=>k147 hu p3
   let p27:=fun hu=>k145 hu p20
   let p28:=nn (fun hu=>k16 hu p26 p27)
   let p29:=fun hu=>k149 p28 hu
   let p30:=nn (fun hu=>k54 p29 p22 hu)
   let p31:=fun hu=>k116 hu p30
   k303 p0 p4 p5 p25 p31
  have k362:c 17 = 2 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k361 hu a1)
   let p1:=fun hu=>k225 hu p0
   let p2:=fun hu=>k271 p0 hu
   let p3:=fun hu=>k322 hu a1
   let p4:=nn (fun hu=>k57 p2 hu p3)
   let p5:=fun hu=>k73 hu p4
   let p6:=nn (fun hu=>k337 a0 hu p5 a1)
   let p7:=fun hu=>k85 p6 hu
   let p8:=fun hu=>k265 p0 hu
   let p9:=fun hu=>k184 a0 hu
   let p10:=nn (fun hu=>k55 p8 hu p9)
   let p11:=fun hu=>k203 hu p10
   let p12:=nn (fun hu=>k28 p7 p11 hu)
   let p13:=fun hu=>k198 p12 hu
   let p14:=nn (fun hu=>k37 p1 hu p13)
   let p15:=fun hu=>k229 p14 hu
   let p16:=fun hu=>k253 hu p0
   let p17:=fun hu=>k262 p0 hu
   let p18:=fun hu=>k24 hu a0
   let p19:=nn (fun hu=>k349 p6 p18 hu a1)
   let p20:=fun hu=>k66 p19 hu
   let p21:=fun hu=>k146 hu p0
   let p22:=fun hu=>k145 hu a0
   let p23:=nn (fun hu=>k16 p21 hu p22)
   let p24:=fun hu=>k150 p23 hu
   let p25:=nn (fun hu=>k54 p20 p24 hu)
   let p26:=fun hu=>k276 hu p25
   let p27:=nn (fun hu=>k53 p17 hu p26)
   let p28:=fun hu=>k244 hu p27
   let p29:=fun hu=>k116 hu p25
   let p30:=fun hu=>k296 hu p16 p28 p29
   let p31:=nn (fun hu=>k51 hu p15 p30)
   let p32:=fun hu=>k240 hu p31
   let p33:=nn (fun hu=>k40 p32 p28 hu)
   let p34:=fun hu=>k234 hu p31
   let p35:=nn (fun hu=>k344 p6 p34 hu p11)
   let p36:=fun hu=>k34 hu p35
   let p37:=fun hu=>k49 p0 hu
   k309 p33 p34 p36 p17 p37
  have k363:c 21 = 2 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k361 hu a1)
   let p1:=fun hu=>k271 p0 hu
   let p2:=fun hu=>k322 hu a1
   let p3:=nn (fun hu=>k57 p1 hu p2)
   let p4:=fun hu=>k92 hu p3
   let p5:=fun hu=>k87 hu a0
   let p6:=nn (fun hu=>k5 hu p4 p5)
   let p7:=fun hu=>k265 p0 hu
   let p8:=fun hu=>k204 a0 hu
   let p9:=nn (fun hu=>k55 p7 hu p8)
   let p10:=fun hu=>k183 hu p9
   let p11:=fun hu=>k362 hu a1
   let p12:=nn (fun hu=>k23 hu p10 p11)
   let p13:=fun hu=>k63 hu p12
   k349 p6 p10 p13 a1
  have k364:c 30 = 0 → c 6 ≠ 1 → c 38 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=nn (fun hu=>k51 p0 hu a2)
   let p2:=fun hu=>k257 hu p1
   let p3:=fun hu=>k108 hu a0
   let p4:=nn (fun hu=>k10 p3 a1 hu)
   let p5:=fun hu=>k113 p4 hu
   k44 a3 p2 p5
  have k365:c 1 = 2 → c 29 = 2 → c 37 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k268 a2 hu
   let p1:=fun hu=>k71 a0 hu
   let p2:=nn (fun hu=>k56 p0 hu p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k236 a1 hu
   let p5:=fun hu=>k253 hu a2
   let p6:=fun hu=>k364 hu p3 p4 p5
   let p7:=fun hu=>k249 hu a2
   let p8:=fun hu=>k233 a1 hu
   let p9:=nn (fun hu=>k43 p7 hu p8)
   let p10:=fun hu=>k238 hu p9
   let p11:=nn (fun hu=>k40 p6 p10 hu)
   let p12:=fun hu=>k110 hu p11
   let p13:=nn (fun hu=>k10 hu p3 p12)
   let p14:=fun hu=>k114 p13 hu
   let p15:=fun hu=>k262 a2 hu
   let p16:=fun hu=>k245 p11 hu
   let p17:=nn (fun hu=>k53 p15 hu p16)
   let p18:=fun hu=>k275 p17 hu
   let p19:=fun hu=>k68 a0 hu
   k54 p14 p18 p19
  have k366:c 29 = 2 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k361 hu a1)
   let p1:=fun hu=>k271 p0 hu
   let p2:=fun hu=>k322 hu a1
   let p3:=nn (fun hu=>k57 p1 hu p2)
   let p4:=fun hu=>k73 hu p3
   let p5:=fun hu=>k365 hu a0 p0
   let p6:=nn (fun hu=>k3 hu p4 p5)
   let p7:=fun hu=>k66 p6 hu
   let p8:=fun hu=>k146 hu p0
   let p9:=fun hu=>k63 p6 hu
   let p10:=fun hu=>k362 hu a1
   let p11:=nn (fun hu=>k23 p9 hu p10)
   let p12:=fun hu=>k144 hu p11
   let p13:=nn (fun hu=>k16 p8 p12 hu)
   let p14:=fun hu=>k151 p13 hu
   let p15:=nn (fun hu=>k54 p7 hu p14)
   let p16:=fun hu=>k115 hu p15
   let p17:=fun hu=>k236 a0 hu
   let p18:=fun hu=>k253 hu p0
   let p19:=fun hu=>k364 hu p16 p17 p18
   let p20:=fun hu=>k249 hu p0
   let p21:=fun hu=>k233 a0 hu
   let p22:=nn (fun hu=>k43 p20 hu p21)
   let p23:=fun hu=>k238 hu p22
   let p24:=nn (fun hu=>k40 p19 p23 hu)
   let p25:=fun hu=>k262 p0 hu
   let p26:=fun hu=>k275 hu p15
   let p27:=nn (fun hu=>k53 p25 p26 hu)
   k245 p24 p27
  have k367:c 29 = 1 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k200 hu a0
   let p1:=fun hu=>k363 hu a1
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k85 hu p2
   let p4:=nn (fun hu=>k361 hu a1)
   let p5:=fun hu=>k271 p4 hu
   let p6:=fun hu=>k322 hu a1
   let p7:=nn (fun hu=>k57 p5 hu p6)
   let p8:=fun hu=>k92 hu p7
   let p9:=fun hu=>k219 hu p4
   let p10:=fun hu=>k217 hu a0
   let p11:=nn (fun hu=>k33 p9 p10 hu)
   let p12:=fun hu=>k90 hu p11
   k5 p3 p8 p12
  have k368:c 40 = 2 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k361 hu a1)
   let p1:=fun hu=>k271 p0 hu
   let p2:=fun hu=>k322 hu a1
   let p3:=nn (fun hu=>k57 p1 hu p2)
   let p4:=fun hu=>k73 hu p3
   let p5:=fun hu=>k68 hu a0
   let p6:=nn (fun hu=>k3 hu p4 p5)
   let p7:=fun hu=>k146 hu p0
   let p8:=fun hu=>k151 hu a0
   let p9:=nn (fun hu=>k16 p7 hu p8)
   let p10:=fun hu=>k144 p9 hu
   let p11:=fun hu=>k362 hu a1
   let p12:=nn (fun hu=>k23 hu p10 p11)
   k63 p6 p12
  have k369:c 40 = 0 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k114 hu a0
   let p1:=nn (fun hu=>k361 hu a1)
   let p2:=fun hu=>k268 p1 hu
   let p3:=fun hu=>k66 hu a0
   let p4:=fun hu=>k271 p1 hu
   let p5:=fun hu=>k322 hu a1
   let p6:=nn (fun hu=>k57 p4 hu p5)
   let p7:=fun hu=>k73 hu p6
   let p8:=nn (fun hu=>k3 p3 p7 hu)
   let p9:=fun hu=>k71 p8 hu
   let p10:=nn (fun hu=>k56 p2 hu p9)
   let p11:=fun hu=>k118 hu p10
   let p12:=nn (fun hu=>k10 p0 p11 hu)
   let p13:=fun hu=>k225 hu p1
   let p14:=fun hu=>k367 hu a1
   let p15:=fun hu=>k366 hu a1
   let p16:=nn (fun hu=>k38 hu p14 p15)
   let p17:=fun hu=>k199 hu p16
   let p18:=fun hu=>k363 hu a1
   let p19:=nn (fun hu=>k28 p17 hu p18)
   let p20:=fun hu=>k197 p19 hu
   let p21:=nn (fun hu=>k37 p13 p20 hu)
   let p22:=fun hu=>k230 p21 hu
   let p23:=fun hu=>k253 hu p1
   let p24:=fun hu=>k364 hu p11 p22 p23
   let p25:=fun hu=>k234 p16 hu
   let p26:=nn (fun hu=>k51 p25 hu p22)
   let p27:=fun hu=>k241 hu p26
   let p28:=nn (fun hu=>k40 p24 p27 hu)
   k110 p12 p28
  have k370:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k369 hu a0
   let p1:=fun hu=>k368 hu a0
   let p2:=nn (fun hu=>k54 p0 hu p1)
   let p3:=fun hu=>k115 hu p2
   let p4:=nn (fun hu=>k361 hu a0)
   let p5:=fun hu=>k225 hu p4
   let p6:=fun hu=>k367 hu a0
   let p7:=fun hu=>k366 hu a0
   let p8:=nn (fun hu=>k38 hu p6 p7)
   let p9:=fun hu=>k199 hu p8
   let p10:=fun hu=>k363 hu a0
   let p11:=nn (fun hu=>k28 p9 hu p10)
   let p12:=fun hu=>k197 p11 hu
   let p13:=nn (fun hu=>k37 p5 p12 hu)
   let p14:=fun hu=>k230 p13 hu
   let p15:=fun hu=>k253 hu p4
   let p16:=fun hu=>k364 hu p3 p14 p15
   let p17:=fun hu=>k262 p4 hu
   let p18:=fun hu=>k275 hu p2
   let p19:=nn (fun hu=>k53 p17 p18 hu)
   let p20:=fun hu=>k245 hu p19
   let p21:=nn (fun hu=>k40 p16 hu p20)
   let p22:=fun hu=>k234 p8 hu
   let p23:=nn (fun hu=>k51 p22 hu p14)
   k241 p21 p23
  have k371:c 22 = 1 → c 35 ≠ 1 → c 18 ≠ 2 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 hu
   let p1:=fun hu=>k191 hu a0
   let p2:=fun hu=>k208 a0 hu
   let p3:=fun hu=>k211 a0 hu
   let p4:=fun hu=>k370 hu
   let p5:=nn (fun hu=>k58 hu p3 p4)
   let p6:=fun hu=>k259 hu p5
   let p7:=nn (fun hu=>k45 p6 a1 hu)
   let p8:=fun hu=>k248 hu p7
   let p9:=nn (fun hu=>k42 hu p2 p8)
   let p10:=fun hu=>k222 hu p9
   let p11:=fun hu=>k327 hu p1 a2 p10
   let p12:=nn (fun hu=>k4 p0 p11 hu)
   let p13:=fun hu=>k172 hu p7
   let p14:=nn (fun hu=>k18 a3 hu p13)
   let p15:=fun hu=>k168 p14 hu
   let p16:=nn (fun hu=>k36 p10 p15 hu)
   k80 p12 p16
  have k372:c 27 ≠ 0 → c 19 ≠ 1 → c 27 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 hu
   let p1:=fun hu=>k327 hu a1 a3 a0
   let p2:=nn (fun hu=>k36 a0 a2 hu)
   let p3:=fun hu=>k80 hu p2
   k4 p0 p1 p3
  have k373:c 22 = 0 → c 7 ≠ 2 → c 4 ≠ 1 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k173 hu a0
   let p1:=fun hu=>k100 hu a0
   let p2:=nn (fun hu=>k7 p1 a2 hu)
   let p3:=fun hu=>k99 p2 hu
   let p4:=nn (fun hu=>k17 a3 hu p3)
   let p5:=fun hu=>k153 p4 hu
   let p6:=fun hu=>k294 hu
   let p7:=fun hu=>k124 hu a0
   let p8:=nn (fun hu=>k12 p7 hu a1)
   let p9:=fun hu=>k120 p8 hu
   let p10:=nn (fun hu=>k14 p6 p9 hu)
   let p11:=fun hu=>k136 p10 hu
   k20 p0 p5 p11
  have k374:c 5 = 1 → c 17 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k106 a0 hu
   let p1:=fun hu=>k295 hu
   let p2:=fun hu=>k129 hu a1
   let p3:=fun hu=>k291 hu
   let p4:=fun hu=>k103 a0 hu
   let p5:=nn (fun hu=>k21 p3 p4 hu)
   let p6:=fun hu=>k126 hu p5
   let p7:=nn (fun hu=>k13 p2 hu p6)
   let p8:=fun hu=>k127 p7 hu
   let p9:=nn (fun hu=>k22 p1 p8 hu)
   let p10:=fun hu=>k123 hu p9
   let p11:=fun hu=>k95 hu a0
   let p12:=fun hu=>k155 hu a1
   let p13:=fun hu=>k373 hu p10 p11 p12
   let p14:=fun hu=>k133 p7 hu
   let p15:=fun hu=>k177 p5 hu
   let p16:=fun hu=>k161 hu a1
   let p17:=fun hu=>k371 hu p14 p15 p16
   let p18:=nn (fun hu=>k31 p13 p17 hu)
   let p19:=fun hu=>k206 p18 hu
   let p20:=nn (fun hu=>k35 hu p0 p19)
   let p21:=fun hu=>k188 hu p20
   let p22:=nn (fun hu=>k25 p21 hu p15)
   let p23:=fun hu=>k186 p22 hu
   let p24:=fun hu=>k192 hu p18
   let p25:=nn (fun hu=>k26 hu p23 p24)
   let p26:=fun hu=>k193 p25 hu
   let p27:=nn (fun hu=>k372 p26 p23 hu p15)
   let p28:=fun hu=>k223 p27 hu
   let p29:=fun hu=>k209 p18 hu
   let p30:=nn (fun hu=>k42 hu p28 p29)
   let p31:=fun hu=>k246 p30 hu
   let p32:=fun hu=>k168 hu p27
   let p33:=nn (fun hu=>k18 p16 p32 hu)
   let p34:=fun hu=>k172 p33 hu
   k45 p31 p14 p34
  have k375:c 22 = 2 → c 27 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k209 a0 hu
   let p1:=nn (fun hu=>k42 hu a2 p0)
   let p2:=fun hu=>k222 hu p1
   let p3:=nn (fun hu=>k36 p2 hu a1)
   let p4:=fun hu=>k194 hu p3
   let p5:=fun hu=>k192 hu a0
   let p6:=nn (fun hu=>k26 hu p4 p5)
   let p7:=fun hu=>k185 hu p6
   let p8:=fun hu=>k293 hu
   let p9:=fun hu=>k79 hu p3
   let p10:=nn (fun hu=>k4 p8 p9 hu)
   let p11:=fun hu=>k76 p10 hu
   k25 p7 a3 p11
  have k376:c 5 = 2 → c 17 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k96 hu a0
   let p1:=fun hu=>k155 hu a1
   let p2:=fun hu=>k295 hu
   let p3:=fun hu=>k129 hu a1
   let p4:=fun hu=>k291 hu
   let p5:=fun hu=>k104 a0 hu
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k125 hu p6
   let p8:=nn (fun hu=>k13 p3 p7 hu)
   let p9:=fun hu=>k128 p8 hu
   let p10:=nn (fun hu=>k22 p2 hu p9)
   let p11:=fun hu=>k122 hu p10
   let p12:=fun hu=>k297 hu p0 p1 p11
   let p13:=fun hu=>k161 hu a1
   let p14:=fun hu=>k180 p10 hu
   let p15:=fun hu=>k298 a0 a1 hu
   let p16:=nn (fun hu=>k58 hu p14 p15)
   let p17:=fun hu=>k259 hu p16
   let p18:=fun hu=>k134 p8 hu
   let p19:=nn (fun hu=>k45 p17 hu p18)
   let p20:=fun hu=>k171 hu p19
   let p21:=nn (fun hu=>k18 p13 p20 hu)
   let p22:=fun hu=>k169 p21 hu
   let p23:=fun hu=>k247 hu p19
   let p24:=fun hu=>k176 p6 hu
   let p25:=fun hu=>k375 hu p22 p23 p24
   let p26:=nn (fun hu=>k31 p12 hu p25)
   let p27:=fun hu=>k191 hu p26
   let p28:=fun hu=>k205 p26 hu
   let p29:=fun hu=>k107 a0 hu
   let p30:=nn (fun hu=>k35 hu p28 p29)
   let p31:=fun hu=>k188 hu p30
   let p32:=nn (fun hu=>k25 p31 p24 hu)
   let p33:=fun hu=>k187 p32 hu
   let p34:=nn (fun hu=>k26 hu p27 p33)
   let p35:=fun hu=>k193 p34 hu
   let p36:=fun hu=>k293 hu
   let p37:=fun hu=>k76 hu p32
   let p38:=nn (fun hu=>k4 p36 hu p37)
   let p39:=fun hu=>k79 p38 hu
   k36 p35 p39 p22
  have k377:c 17 = 0 → c 6 = 0 → c 1 = 2 → c 39 ≠ 1 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k117 a1 hu
   let p1:=fun hu=>k71 a2 hu
   let p2:=nn (fun hu=>k56 p0 hu p1)
   let p3:=fun hu=>k269 hu p2
   let p4:=fun hu=>k143 hu a0
   let p5:=nn (fun hu=>k16 p4 a4 hu)
   let p6:=fun hu=>k148 p5 hu
   let p7:=nn (fun hu=>k47 hu p3 p6)
   let p8:=fun hu=>k225 hu p7
   let p9:=fun hu=>k219 hu p7
   let p10:=fun hu=>k374 hu a0
   let p11:=fun hu=>k376 hu a0
   let p12:=nn (fun hu=>k8 hu p10 p11)
   let p13:=fun hu=>k82 hu p12
   let p14:=fun hu=>k271 p7 hu
   let p15:=fun hu=>k74 a2 hu
   let p16:=nn (fun hu=>k57 p14 hu p15)
   let p17:=fun hu=>k92 hu p16
   let p18:=nn (fun hu=>k5 p13 p17 hu)
   let p19:=fun hu=>k90 p18 hu
   let p20:=nn (fun hu=>k33 p9 hu p19)
   let p21:=fun hu=>k217 p20 hu
   let p22:=fun hu=>k365 a2 hu p7
   let p23:=nn (fun hu=>k38 hu p21 p22)
   let p24:=fun hu=>k199 hu p23
   let p25:=fun hu=>k87 p18 hu
   let p26:=nn (fun hu=>k28 p24 hu p25)
   let p27:=fun hu=>k197 p26 hu
   let p28:=fun hu=>k234 p23 hu
   let p29:=fun hu=>k108 a1 hu
   let p30:=fun hu=>k262 p7 hu
   let p31:=nn (fun hu=>k53 p30 a3 hu)
   let p32:=fun hu=>k245 hu p31
   let p33:=nn (fun hu=>k40 p29 hu p32)
   let p34:=fun hu=>k241 p33 hu
   let p35:=nn (fun hu=>k51 p28 p34 hu)
   let p36:=fun hu=>k230 hu p35
   k37 p8 p27 p36
  have k378:c 37 = 0 → c 3 ≠ 0 → c 41 ≠ 1 → c 30 ≠ 0 → c 1 = 2 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k225 hu a0
   let p1:=fun hu=>k219 hu a0
   let p2:=fun hu=>k271 a0 hu
   let p3:=fun hu=>k74 a4 hu
   let p4:=nn (fun hu=>k57 p2 hu p3)
   let p5:=fun hu=>k92 hu p4
   let p6:=nn (fun hu=>k5 a1 p5 hu)
   let p7:=fun hu=>k90 p6 hu
   let p8:=nn (fun hu=>k33 p1 hu p7)
   let p9:=fun hu=>k217 p8 hu
   let p10:=fun hu=>k365 a4 hu a0
   let p11:=nn (fun hu=>k38 hu p9 p10)
   let p12:=fun hu=>k199 hu p11
   let p13:=fun hu=>k265 a0 hu
   let p14:=nn (fun hu=>k55 p13 a2 hu)
   let p15:=fun hu=>k204 hu p14
   let p16:=nn (fun hu=>k28 p12 hu p15)
   let p17:=fun hu=>k197 p16 hu
   let p18:=fun hu=>k234 p11 hu
   let p19:=fun hu=>k262 a0 hu
   let p20:=nn (fun hu=>k53 p19 a5 hu)
   let p21:=fun hu=>k245 hu p20
   let p22:=nn (fun hu=>k40 a3 hu p21)
   let p23:=fun hu=>k241 p22 hu
   let p24:=nn (fun hu=>k51 p18 p23 hu)
   let p25:=fun hu=>k230 hu p24
   k37 p0 p17 p25
  have k379:c 29 = 0 → c 37 = 2 → c 30 ≠ 0 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k234 a0 hu
   let p1:=fun hu=>k255 hu a1
   let p2:=nn (fun hu=>k340 a2 hu p0 a3 p1)
   let p3:=fun hu=>k231 a0 hu
   let p4:=fun hu=>k251 hu a1
   let p5:=nn (fun hu=>k43 p3 hu p4)
   k238 p2 p5
  have k380:c 22 = 0 → c 17 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k293 hu
   let p1:=fun hu=>k162 hu a1
   let p2:=fun hu=>k130 hu a1
   let p3:=fun hu=>k295 hu
   let p4:=fun hu=>k210 a0 hu
   let p5:=fun hu=>k301 a0 a1 hu
   let p6:=nn (fun hu=>k58 p4 hu p5)
   let p7:=fun hu=>k180 hu p6
   let p8:=nn (fun hu=>k22 p3 p7 hu)
   let p9:=fun hu=>k128 hu p8
   let p10:=nn (fun hu=>k13 hu p2 p9)
   let p11:=fun hu=>k132 p10 hu
   let p12:=fun hu=>k260 hu p6
   let p13:=nn (fun hu=>k45 p11 p12 hu)
   let p14:=fun hu=>k172 hu p13
   let p15:=nn (fun hu=>k18 hu p1 p14)
   let p16:=fun hu=>k164 p15 hu
   let p17:=fun hu=>k294 hu
   let p18:=fun hu=>k124 hu a0
   let p19:=fun hu=>k123 hu p8
   let p20:=nn (fun hu=>k12 p18 hu p19)
   let p21:=fun hu=>k120 p20 hu
   let p22:=nn (fun hu=>k14 p17 p21 hu)
   let p23:=fun hu=>k138 p22 hu
   let p24:=nn (fun hu=>k27 p16 hu p23)
   let p25:=fun hu=>k77 hu p24
   let p26:=fun hu=>k167 p15 hu
   let p27:=fun hu=>k207 a0 hu
   let p28:=fun hu=>k248 hu p13
   let p29:=nn (fun hu=>k42 p27 hu p28)
   let p30:=fun hu=>k223 hu p29
   let p31:=nn (fun hu=>k36 p26 p30 hu)
   let p32:=fun hu=>k80 hu p31
   k4 p0 p25 p32
  have k381:c 20 = 2 → c 14 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k160 hu a0
   let p1:=nn (fun hu=>k17 hu a2 p0)
   let p2:=fun hu=>k152 p1 hu
   let p3:=fun hu=>k294 hu
   let p4:=fun hu=>k138 hu a0
   let p5:=nn (fun hu=>k14 p3 hu p4)
   let p6:=fun hu=>k135 p5 hu
   k20 p2 p6 a1
  have k382:c 27 ≠ 2 → c 27 ≠ 0 → c 18 ≠ 1 → c 22 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k36 a1 hu a0)
   let p1:=fun hu=>k223 p0 hu
   k375 a3 a0 p1 a2
  have k383:c 27 = 2 → c 20 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k169 hu a0
   let p1:=nn (fun hu=>k18 hu a2 p0)
   let p2:=fun hu=>k164 p1 hu
   let p3:=fun hu=>k293 hu
   let p4:=fun hu=>k80 hu a0
   let p5:=nn (fun hu=>k4 p3 hu p4)
   let p6:=fun hu=>k77 p5 hu
   k27 p2 p6 a1
  have k384:c 35 = 0 → c 8 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k295 hu
   let p1:=fun hu=>k259 a0 hu
   let p2:=fun hu=>k370 hu
   let p3:=nn (fun hu=>k58 p1 hu p2)
   let p4:=fun hu=>k180 hu p3
   let p5:=fun hu=>k132 hu a0
   let p6:=nn (fun hu=>k13 p5 a1 hu)
   let p7:=fun hu=>k128 p6 hu
   k22 p0 p4 p7
  have k385:c 22 = 2 → c 27 ≠ 0 → c 5 ≠ 1 → c 17 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k175 hu a0
   let p1:=fun hu=>k156 hu a3
   let p2:=fun hu=>k381 hu p0 p1
   let p3:=fun hu=>k162 hu a3
   let p4:=fun hu=>k383 hu p2 p3
   let p5:=nn (fun hu=>k36 a1 hu p4)
   let p6:=fun hu=>k223 p5 hu
   let p7:=nn (fun hu=>k375 a0 p4 p6 hu)
   let p8:=fun hu=>k189 p7 hu
   let p9:=fun hu=>k206 a0 hu
   let p10:=nn (fun hu=>k35 hu p8 p9)
   let p11:=fun hu=>k105 hu p10
   let p12:=fun hu=>k291 hu
   let p13:=fun hu=>k176 hu p7
   let p14:=nn (fun hu=>k21 p12 p13 hu)
   let p15:=fun hu=>k104 hu p14
   k8 p11 a2 p15
  have k386:c 22 = 1 → c 5 ≠ 1 → c 17 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k302 hu a0 a2
   let p1:=fun hu=>k205 a0 hu
   let p2:=fun hu=>k191 hu a0
   let p3:=fun hu=>k101 hu a0
   let p4:=fun hu=>k162 hu a2
   let p5:=fun hu=>k156 hu a2
   let p6:=fun hu=>k305 hu p1 p2 p3 p4 p5
   k8 p0 a1 p6
  have k387:c 5 ≠ 1 → c 17 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k130 hu a1
   let p1:=fun hu=>k384 hu p0
   let p2:=fun hu=>k380 hu a1
   let p3:=fun hu=>k386 hu a0 a1
   let p4:=nn (fun hu=>k31 p2 p3 hu)
   let p5:=nn (fun hu=>k385 p4 hu a0 a1)
   let p6:=fun hu=>k222 p5 hu
   let p7:=fun hu=>k209 p4 hu
   let p8:=nn (fun hu=>k42 p6 hu p7)
   let p9:=fun hu=>k247 p8 hu
   let p10:=fun hu=>k167 hu p5
   let p11:=fun hu=>k162 hu a1
   let p12:=nn (fun hu=>k18 p10 p11 hu)
   let p13:=fun hu=>k172 p12 hu
   k45 p1 p9 p13
  have k388:c 21 ≠ 1 → c 21 ≠ 0 → c 25 ≠ 2 → c 29 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k344 hu a3 a2 a0
   let p1:=nn (fun hu=>k28 a1 a0 hu)
   let p2:=fun hu=>k87 hu p1
   k5 p0 a4 p2
  have k389:c 37 = 2 → c 29 ≠ 0 → c 3 ≠ 1 → c 41 ≠ 1 → c 30 ≠ 0 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=nn (fun hu=>k55 hu a3 p0)
   let p2:=fun hu=>k202 hu p1
   let p3:=fun hu=>k221 hu a0
   let p4:=nn (fun hu=>k388 hu p2 p3 a1 a2)
   let p5:=fun hu=>k197 p4 hu
   let p6:=fun hu=>k227 hu a0
   let p7:=nn (fun hu=>k37 hu p5 p6)
   let p8:=fun hu=>k255 hu a0
   let p9:=fun hu=>k251 hu a0
   let p10:=fun hu=>k30 p4 hu
   let p11:=nn (fun hu=>k333 a4 a5 hu p8 p9 p5 p10)
   k228 p7 p11
  have k390:c 29 ≠ 0 → c 3 ≠ 1 → c 41 ≠ 1 → c 37 ≠ 1 → c 30 ≠ 0 → c 1 = 2 → c 39 ≠ 1 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k389 hu a0 a1 a2 a4 a7
   let p1:=nn (fun hu=>k47 hu a3 p0)
   let p2:=nn (fun hu=>k378 p1 hu a2 a4 a5 a6)
   let p3:=fun hu=>k85 p2 hu
   let p4:=fun hu=>k365 a5 hu p1
   let p5:=nn (fun hu=>k38 a0 hu p4)
   let p6:=fun hu=>k200 hu p5
   let p7:=fun hu=>k265 p1 hu
   let p8:=nn (fun hu=>k55 p7 a2 hu)
   let p9:=fun hu=>k204 hu p8
   k28 p3 p6 p9
  have k391:c 3 ≠ 1 → c 41 ≠ 1 → c 6 ≠ 1 → c 37 ≠ 1 → c 30 ≠ 0 → c 1 = 2 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k390 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k379 p0 hu a4 a2
   let p2:=nn (fun hu=>k47 hu a3 p1)
   let p3:=fun hu=>k225 hu p2
   let p4:=fun hu=>k199 hu p0
   let p5:=fun hu=>k265 p2 hu
   let p6:=nn (fun hu=>k55 p5 a1 hu)
   let p7:=fun hu=>k204 hu p6
   let p8:=nn (fun hu=>k28 p4 hu p7)
   let p9:=fun hu=>k197 p8 hu
   let p10:=nn (fun hu=>k37 p3 p9 hu)
   let p11:=fun hu=>k234 p0 hu
   let p12:=fun hu=>k262 p2 hu
   let p13:=nn (fun hu=>k53 p12 a6 hu)
   let p14:=fun hu=>k245 hu p13
   let p15:=nn (fun hu=>k40 a4 hu p14)
   let p16:=fun hu=>k241 p15 hu
   let p17:=nn (fun hu=>k51 p11 p16 hu)
   k230 p10 p17
  have k392:c 6 = 0 → c 1 = 2 → c 39 ≠ 1 → c 11 ≠ 1 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k377 hu a0 a1 a2 a3
   let p1:=fun hu=>k65 a1 hu
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k183 p2 hu
   let p4:=fun hu=>k117 a0 hu
   let p5:=fun hu=>k71 a1 hu
   let p6:=nn (fun hu=>k56 p4 hu p5)
   let p7:=fun hu=>k269 hu p6
   let p8:=fun hu=>k108 a0 hu
   let p9:=nn (fun hu=>k391 hu p3 a4 p7 p8 a1 a2)
   let p10:=nn (fun hu=>k387 hu p2)
   k83 p9 p10
  have k393:c 37 ≠ 1 → c 30 ≠ 0 → c 3 ≠ 1 → c 1 = 2 → c 39 ≠ 1 → c 11 ≠ 1 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k391 a2 hu a6 a0 a1 a3 a4)
   let p1:=fun hu=>k203 hu p0
   let p2:=fun hu=>k183 hu p0
   let p3:=fun hu=>k65 a3 hu
   let p4:=nn (fun hu=>k23 hu p2 p3)
   let p5:=fun hu=>k374 hu p4
   let p6:=fun hu=>k376 hu p4
   let p7:=nn (fun hu=>k8 hu p5 p6)
   let p8:=fun hu=>k82 hu p7
   let p9:=nn (fun hu=>k5 p8 a2 hu)
   let p10:=fun hu=>k87 p9 hu
   let p11:=nn (fun hu=>k28 hu p1 p10)
   let p12:=fun hu=>k199 p11 hu
   let p13:=fun hu=>k143 hu p4
   let p14:=nn (fun hu=>k16 p13 a5 hu)
   let p15:=fun hu=>k148 p14 hu
   let p16:=nn (fun hu=>k47 hu a0 p15)
   let p17:=fun hu=>k219 hu p16
   let p18:=fun hu=>k90 p9 hu
   let p19:=nn (fun hu=>k33 p17 hu p18)
   let p20:=fun hu=>k217 p19 hu
   let p21:=fun hu=>k365 a3 hu p16
   k38 p12 p20 p21
  have k394:c 30 ≠ 0 → c 3 ≠ 1 → c 1 = 2 → c 39 ≠ 1 → c 11 ≠ 1 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k393 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k220 hu p0
   let p2:=fun hu=>k272 p0 hu
   let p3:=fun hu=>k74 a2 hu
   let p4:=nn (fun hu=>k57 hu p2 p3)
   let p5:=fun hu=>k91 hu p4
   let p6:=nn (fun hu=>k5 p5 a1 hu)
   let p7:=fun hu=>k90 p6 hu
   let p8:=nn (fun hu=>k33 hu p1 p7)
   let p9:=fun hu=>k392 hu a2 a3 a4 a5
   let p10:=nn (fun hu=>k10 p9 a5 hu)
   let p11:=fun hu=>k110 p10 hu
   let p12:=nn (fun hu=>k40 a0 hu p11)
   let p13:=fun hu=>k254 hu p0
   let p14:=nn (fun hu=>k324 p12 p9 hu p13)
   let p15:=fun hu=>k226 hu p0
   let p16:=fun hu=>k87 p6 hu
   let p17:=nn (fun hu=>k304 p14 hu p15 p16)
   k216 p8 p17
  have k395:c 37 = 1 → c 3 ≠ 1 → c 40 = 1 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k272 a0 hu
   let p1:=fun hu=>k67 hu a2
   let p2:=nn (fun hu=>k3 a3 p1 hu)
   let p3:=fun hu=>k74 p2 hu
   let p4:=nn (fun hu=>k57 hu p0 p3)
   let p5:=fun hu=>k91 hu p4
   let p6:=nn (fun hu=>k5 p5 a1 hu)
   let p7:=fun hu=>k87 p6 hu
   let p8:=fun hu=>k220 hu a0
   let p9:=fun hu=>k90 p6 hu
   let p10:=nn (fun hu=>k33 hu p8 p9)
   let p11:=fun hu=>k216 p10 hu
   let p12:=fun hu=>k269 a0 hu
   let p13:=fun hu=>k266 a0 hu
   let p14:=fun hu=>k254 hu a0
   let p15:=fun hu=>k250 hu a0
   let p16:=fun hu=>k226 hu a0
   let p17:=fun hu=>k147 hu a0
   let p18:=fun hu=>k50 a0 hu
   let p19:=nn (fun hu=>k358 p7 p11 a3 p12 p13 p14 p15 p16 p8 p17 p18 hu)
   let p20:=fun hu=>k263 a0 hu
   let p21:=fun hu=>k115 hu a2
   let p22:=nn (fun hu=>k394 hu a1 p2 p20 p17 p21)
   let p23:=fun hu=>k237 p22 hu
   let p24:=nn (fun hu=>k43 p23 p15 hu)
   let p25:=fun hu=>k233 hu p24
   let p26:=nn (fun hu=>k38 p11 hu p25)
   k200 p19 p26
  have k396:c 3 = 0 → c 21 ≠ 1 → c 41 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k82 a0 hu
   let p1:=fun hu=>k85 a0 hu
   let p2:=nn (fun hu=>k28 p1 a1 hu)
   let p3:=fun hu=>k204 p2 hu
   let p4:=nn (fun hu=>k55 a2 hu p3)
   let p5:=fun hu=>k183 hu p4
   let p6:=nn (fun hu=>k23 hu p5 a3)
   let p7:=fun hu=>k374 hu p6
   let p8:=fun hu=>k376 hu p6
   k8 p0 p7 p8
  have k397:c 3 ≠ 1 → c 40 = 1 → c 1 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k395 hu a0 a1 a2
   let p1:=fun hu=>k67 hu a1
   let p2:=nn (fun hu=>k3 a2 p1 hu)
   let p3:=fun hu=>k275 hu a1
   let p4:=fun hu=>k150 hu a1
   let p5:=fun hu=>k115 hu a1
   let p6:=nn (fun hu=>k394 hu a0 p2 p3 p4 p5)
   let p7:=fun hu=>k243 p6 hu
   let p8:=nn (fun hu=>k53 p7 p3 hu)
   let p9:=fun hu=>k264 hu p8
   let p10:=nn (fun hu=>k47 hu p0 p9)
   let p11:=fun hu=>k225 hu p10
   let p12:=fun hu=>k253 hu p10
   let p13:=nn (fun hu=>k364 p6 p5 hu p12)
   let p14:=fun hu=>k230 hu p13
   let p15:=nn (fun hu=>k37 p11 hu p14)
   let p16:=fun hu=>k197 hu p15
   let p17:=fun hu=>k265 p10 hu
   let p18:=fun hu=>k65 p2 hu
   let p19:=fun hu=>k396 hu p16 p17 p18
   let p20:=nn (fun hu=>k5 p19 a0 hu)
   let p21:=fun hu=>k87 p20 hu
   let p22:=nn (fun hu=>k28 hu p16 p21)
   let p23:=fun hu=>k199 p22 hu
   let p24:=fun hu=>k219 hu p10
   let p25:=fun hu=>k90 p20 hu
   let p26:=nn (fun hu=>k33 p24 hu p25)
   let p27:=fun hu=>k217 p26 hu
   let p28:=fun hu=>k365 p2 hu p10
   k38 p23 p27 p28
  have k398:c 40 = 1 → c 1 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k397 hu a0 a1)
   let p1:=fun hu=>k86 p0 hu
   let p2:=fun hu=>k83 p0 hu
   let p3:=fun hu=>k387 p2 hu
   let p4:=fun hu=>k67 hu a0
   let p5:=nn (fun hu=>k3 a1 p4 hu)
   let p6:=fun hu=>k65 p5 hu
   let p7:=nn (fun hu=>k23 hu p3 p6)
   let p8:=fun hu=>k182 p7 hu
   let p9:=fun hu=>k92 p0 hu
   let p10:=fun hu=>k74 p5 hu
   let p11:=nn (fun hu=>k57 hu p9 p10)
   let p12:=fun hu=>k271 hu p11
   let p13:=fun hu=>k143 hu p7
   let p14:=fun hu=>k150 hu a0
   let p15:=nn (fun hu=>k16 p13 p14 hu)
   let p16:=fun hu=>k148 p15 hu
   let p17:=nn (fun hu=>k47 p12 hu p16)
   let p18:=fun hu=>k266 p17 hu
   let p19:=nn (fun hu=>k55 p8 p18 hu)
   let p20:=fun hu=>k204 hu p19
   let p21:=nn (fun hu=>k28 hu p1 p20)
   let p22:=fun hu=>k269 p17 hu
   let p23:=fun hu=>k254 hu p17
   let p24:=fun hu=>k250 hu p17
   let p25:=fun hu=>k226 hu p17
   let p26:=fun hu=>k89 p0 hu
   let p27:=nn (fun hu=>k358 p20 hu a1 p22 p18 p23 p24 p25 p26 p14 p16 p1)
   k199 p21 p27
  have k399:c 37 = 0 → c 21 = 0 → c 3 = 1 → c 43 ≠ 1 → c 39 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k262 a0 hu
   let p1:=nn (fun hu=>k53 p0 hu a4)
   let p2:=fun hu=>k244 hu p1
   let p3:=fun hu=>k29 a1 hu
   let p4:=fun hu=>k253 hu a0
   let p5:=fun hu=>k249 hu a0
   let p6:=fun hu=>k196 a1 hu
   let p7:=fun hu=>k271 a0 hu
   let p8:=nn (fun hu=>k57 p7 a3 hu)
   let p9:=nn (fun hu=>k315 p2 p3 p0 p4 p5 p6 hu a5 p8)
   let p10:=fun hu=>k199 a1 hu
   let p11:=fun hu=>k89 a2 hu
   let p12:=nn (fun hu=>k310 a0 hu p10 p11 p2 a5)
   k240 p9 p12
  have k400:c 28 ≠ 1 → c 37 ≠ 0 → c 21 ≠ 2 → c 3 = 1 → c 42 ≠ 1 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k86 a3 hu
   let p1:=nn (fun hu=>k28 hu p0 a2)
   let p2:=fun hu=>k199 p1 hu
   let p3:=fun hu=>k196 p1 hu
   let p4:=nn (fun hu=>k37 p3 a0 hu)
   let p5:=fun hu=>k227 p4 hu
   let p6:=nn (fun hu=>k47 a1 hu p5)
   let p7:=fun hu=>k266 p6 hu
   let p8:=fun hu=>k254 hu p6
   let p9:=fun hu=>k250 hu p6
   let p10:=fun hu=>k89 a3 hu
   let p11:=fun hu=>k147 hu p6
   k358 a2 p2 a5 a4 p7 p8 p9 a0 p10 p11 p5 p0
  have k401:c 21 ≠ 2 → c 3 = 1 → c 40 = 2 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k86 a1 hu
   let p1:=nn (fun hu=>k28 hu p0 a0)
   let p2:=fun hu=>k68 hu a2
   let p3:=nn (fun hu=>k3 a3 hu p2)
   let p4:=fun hu=>k70 p3 hu
   let p5:=fun hu=>k92 a1 hu
   let p6:=fun hu=>k276 hu a2
   let p7:=fun hu=>k116 hu a2
   let p8:=fun hu=>k399 hu p1 a1 p5 p6 p7
   let p9:=nn (fun hu=>k400 hu p8 a0 a1 p4 a3)
   let p10:=fun hu=>k226 p9 hu
   let p11:=nn (fun hu=>k47 p8 p10 hu)
   let p12:=fun hu=>k270 p11 hu
   let p13:=nn (fun hu=>k56 hu p4 p12)
   let p14:=fun hu=>k117 hu p13
   let p15:=nn (fun hu=>k10 p14 hu p7)
   let p16:=fun hu=>k109 p15 hu
   let p17:=fun hu=>k255 hu p11
   let p18:=fun hu=>k348 hu p16 p14 p17
   k351 p1 p18 p16 p11
  have k402:c 37 = 2 → c 29 ≠ 2 → c 25 ≠ 1 → c 42 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k221 hu a0
   let p1:=nn (fun hu=>k33 hu a2 p0)
   let p2:=fun hu=>k216 p1 hu
   let p3:=nn (fun hu=>k38 p2 hu a1)
   let p4:=fun hu=>k270 a0 hu
   let p5:=nn (fun hu=>k56 hu a3 p4)
   let p6:=fun hu=>k117 hu p5
   let p7:=nn (fun hu=>k10 p6 hu a4)
   let p8:=fun hu=>k109 p7 hu
   let p9:=fun hu=>k255 hu a0
   let p10:=fun hu=>k348 hu p8 p6 p9
   let p11:=fun hu=>k251 hu a0
   k352 p3 p10 p8 p11
  have k403:c 37 = 1 → c 3 = 1 → c 40 = 2 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 hu a0
   let p1:=fun hu=>k269 a0 hu
   let p2:=fun hu=>k266 a0 hu
   let p3:=fun hu=>k226 hu a0
   let p4:=fun hu=>k89 a1 hu
   let p5:=fun hu=>k147 hu a0
   let p6:=fun hu=>k50 a0 hu
   let p7:=fun hu=>k86 a1 hu
   let p8:=fun hu=>k357 hu a3 p1 p2 p0 p3 p4 p5 p6 p7
   let p9:=fun hu=>k250 hu a0
   let p10:=fun hu=>k263 a0 hu
   let p11:=fun hu=>k276 hu a2
   let p12:=nn (fun hu=>k53 hu p10 p11)
   let p13:=fun hu=>k243 hu p12
   let p14:=fun hu=>k116 hu a2
   let p15:=fun hu=>k303 hu p0 p9 p13 p14
   let p16:=fun hu=>k48 hu a0
   let p17:=nn (fun hu=>k400 p3 p16 hu a1 p1 a3)
   let p18:=fun hu=>k201 p17 hu
   let p19:=nn (fun hu=>k38 p15 hu p18)
   let p20:=fun hu=>k235 p19 hu
   let p21:=nn (fun hu=>k51 p8 p20 hu)
   let p22:=fun hu=>k258 hu p21
   let p23:=nn (fun hu=>k44 hu p0 p22)
   let p24:=fun hu=>k111 hu p23
   let p25:=fun hu=>k242 hu p21
   let p26:=nn (fun hu=>k40 p13 hu p25)
   let p27:=fun hu=>k109 hu p26
   k10 p24 p27 p14
  have k404:c 3 = 1 → c 40 = 2 → c 1 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k403 hu a0 a1 a2
   let p1:=nn (fun hu=>k401 hu a0 a1 a2)
   let p2:=fun hu=>k201 p1 hu
   let p3:=fun hu=>k89 a0 hu
   let p4:=fun hu=>k68 hu a1
   let p5:=nn (fun hu=>k3 a2 hu p4)
   let p6:=fun hu=>k70 p5 hu
   let p7:=fun hu=>k116 hu a1
   let p8:=fun hu=>k402 hu p2 p3 p6 p7
   let p9:=nn (fun hu=>k47 hu p0 p8)
   let p10:=fun hu=>k271 p9 hu
   let p11:=fun hu=>k92 a0 hu
   let p12:=fun hu=>k204 p1 hu
   let p13:=fun hu=>k316 p9 p12 p7 hu
   k57 p10 p11 p13
  have k405:c 37 = 0 → c 3 ≠ 1 → c 43 ≠ 1 → c 17 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k271 a0 hu
   let p1:=nn (fun hu=>k57 p0 a2 hu)
   let p2:=fun hu=>k93 hu p1
   let p3:=nn (fun hu=>k5 hu a1 p2)
   let p4:=fun hu=>k82 p3 hu
   let p5:=nn (fun hu=>k316 a0 hu a4 p1)
   let p6:=fun hu=>k184 hu p5
   let p7:=nn (fun hu=>k23 hu a3 p6)
   let p8:=fun hu=>k374 hu p7
   let p9:=fun hu=>k376 hu p7
   k8 p4 p8 p9
  have k406:c 41 = 2 → c 40 = 2 → c 1 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k404 hu a1 a2
   let p1:=fun hu=>k68 hu a1
   let p2:=nn (fun hu=>k3 a2 hu p1)
   let p3:=fun hu=>k73 p2 hu
   let p4:=fun hu=>k64 p2 hu
   let p5:=fun hu=>k116 hu a1
   let p6:=fun hu=>k405 hu p0 p3 p4 p5
   let p7:=fun hu=>k184 hu a0
   let p8:=nn (fun hu=>k323 a1 a2 hu p7)
   let p9:=fun hu=>k147 p8 hu
   let p10:=fun hu=>k267 hu a0
   k47 p6 p9 p10
  have k407:c 17 ≠ 2 → c 40 = 2 → c 1 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k68 hu a1
   let p1:=nn (fun hu=>k3 a2 hu p0)
   let p2:=fun hu=>k70 p1 hu
   let p3:=fun hu=>k404 hu a1 a2
   let p4:=fun hu=>k73 p1 hu
   let p5:=fun hu=>k64 p1 hu
   let p6:=fun hu=>k116 hu a1
   let p7:=fun hu=>k405 hu p3 p4 p5 p6
   let p8:=nn (fun hu=>k323 a1 a2 hu a0)
   let p9:=fun hu=>k147 p8 hu
   let p10:=nn (fun hu=>k47 p7 p9 hu)
   let p11:=fun hu=>k270 p10 hu
   let p12:=nn (fun hu=>k56 hu p2 p11)
   let p13:=fun hu=>k117 hu p12
   let p14:=nn (fun hu=>k10 p13 hu p6)
   let p15:=fun hu=>k109 p14 hu
   let p16:=fun hu=>k255 hu p10
   let p17:=fun hu=>k348 hu p15 p13 p16
   let p18:=fun hu=>k351 hu p17 p15 p10
   let p19:=nn (fun hu=>k23 hu p5 a0)
   let p20:=fun hu=>k182 p19 hu
   let p21:=fun hu=>k406 hu a1 a2
   let p22:=nn (fun hu=>k55 p20 hu p21)
   let p23:=fun hu=>k203 hu p22
   let p24:=fun hu=>k374 hu p19
   let p25:=fun hu=>k376 hu p19
   let p26:=nn (fun hu=>k8 hu p24 p25)
   let p27:=fun hu=>k82 hu p26
   let p28:=nn (fun hu=>k5 p27 p3 hu)
   let p29:=fun hu=>k87 p28 hu
   k28 p18 p23 p29
  have k408:c 22 = 2 → c 5 = 0 → c 17 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k175 hu a0
   let p1:=fun hu=>k94 hu a1
   let p2:=fun hu=>k102 hu a0
   let p3:=nn (fun hu=>k7 p1 hu p2)
   let p4:=fun hu=>k98 p3 hu
   let p5:=fun hu=>k381 hu p0 p4
   let p6:=fun hu=>k157 hu a2
   let p7:=nn (fun hu=>k17 hu p4 p6)
   let p8:=fun hu=>k158 p7 hu
   let p9:=nn (fun hu=>k27 p8 hu p5)
   let p10:=fun hu=>k165 hu p9
   let p11:=fun hu=>k383 hu p5 p10
   let p12:=fun hu=>k163 hu a2
   let p13:=nn (fun hu=>k18 hu p10 p12)
   let p14:=fun hu=>k167 p13 hu
   let p15:=fun hu=>k105 a1 hu
   let p16:=fun hu=>k206 a0 hu
   let p17:=nn (fun hu=>k35 p15 hu p16)
   let p18:=fun hu=>k189 hu p17
   k382 p11 p14 p18 a0
  have k409:c 22 = 0 → c 35 ≠ 0 → c 27 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=fun hu=>k210 a0 hu
   let p2:=fun hu=>k370 hu
   let p3:=nn (fun hu=>k58 p1 hu p2)
   let p4:=fun hu=>k260 hu p3
   let p5:=nn (fun hu=>k45 a1 p4 hu)
   let p6:=fun hu=>k248 hu p5
   let p7:=nn (fun hu=>k42 p0 hu p6)
   let p8:=fun hu=>k223 hu p7
   let p9:=nn (fun hu=>k36 a2 p8 hu)
   let p10:=fun hu=>k294 hu
   let p11:=fun hu=>k124 hu a0
   let p12:=fun hu=>k295 hu
   let p13:=fun hu=>k180 hu p3
   let p14:=nn (fun hu=>k22 p12 p13 hu)
   let p15:=fun hu=>k123 hu p14
   let p16:=nn (fun hu=>k12 p11 hu p15)
   let p17:=fun hu=>k120 p16 hu
   let p18:=nn (fun hu=>k14 p10 p17 hu)
   let p19:=fun hu=>k138 p18 hu
   k383 p9 p19 a3
  have k410:c 13 ≠ 1 → c 5 = 0 → c 17 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k163 hu a2
   let p1:=nn (fun hu=>k18 hu a0 p0)
   let p2:=fun hu=>k170 p1 hu
   let p3:=fun hu=>k167 p1 hu
   let p4:=fun hu=>k409 hu p2 p3 a0
   let p5:=fun hu=>k408 hu a1 a2
   let p6:=nn (fun hu=>k31 p4 hu p5)
   let p7:=fun hu=>k164 p1 hu
   let p8:=fun hu=>k157 hu a2
   let p9:=nn (fun hu=>k328 p6 hu p3 p7 p8)
   let p10:=fun hu=>k105 a1 hu
   let p11:=fun hu=>k205 p6 hu
   let p12:=nn (fun hu=>k35 p10 p11 hu)
   k190 p9 p12
  have k411:c 22 = 1 → c 35 ≠ 1 → c 13 ≠ 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k371 a0 a1 hu a2)
   let p1:=fun hu=>k205 a0 hu
   let p2:=nn (fun hu=>k35 a3 p1 hu)
   k190 p0 p2
  have k412:c 5 = 0 → c 17 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k410 hu a0 a1)
   let p1:=fun hu=>k165 p0 hu
   let p2:=fun hu=>k294 hu
   let p3:=fun hu=>k171 p0 hu
   let p4:=fun hu=>k19 hu p0
   let p5:=fun hu=>k105 a0 hu
   let p6:=fun hu=>k411 hu p3 p4 p5
   let p7:=fun hu=>k408 hu a0 a1
   let p8:=nn (fun hu=>k31 hu p6 p7)
   let p9:=fun hu=>k124 hu p8
   let p10:=fun hu=>k295 hu
   let p11:=fun hu=>k210 p8 hu
   let p12:=fun hu=>k9 a0 hu
   let p13:=fun hu=>k330 a1 p12 hu
   let p14:=nn (fun hu=>k58 p11 hu p13)
   let p15:=fun hu=>k180 hu p14
   let p16:=nn (fun hu=>k22 p10 p15 hu)
   let p17:=fun hu=>k123 hu p16
   let p18:=nn (fun hu=>k12 p9 hu p17)
   let p19:=fun hu=>k120 p18 hu
   let p20:=nn (fun hu=>k14 p2 p19 hu)
   let p21:=fun hu=>k138 p20 hu
   let p22:=nn (fun hu=>k27 hu p1 p21)
   let p23:=fun hu=>k158 hu p22
   let p24:=fun hu=>k173 hu p8
   let p25:=fun hu=>k136 p20 hu
   let p26:=nn (fun hu=>k20 p24 hu p25)
   let p27:=fun hu=>k153 hu p26
   let p28:=fun hu=>k157 hu a1
   k17 p23 p27 p28
  have k413:c 22 = 0 → c 20 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k294 hu
   let p1:=fun hu=>k124 hu a0
   let p2:=fun hu=>k295 hu
   let p3:=fun hu=>k210 a0 hu
   let p4:=fun hu=>k370 hu
   let p5:=nn (fun hu=>k58 p3 hu p4)
   let p6:=fun hu=>k180 hu p5
   let p7:=nn (fun hu=>k22 p2 p6 hu)
   let p8:=fun hu=>k123 hu p7
   let p9:=nn (fun hu=>k12 p1 hu p8)
   let p10:=fun hu=>k120 p9 hu
   let p11:=nn (fun hu=>k14 p0 p10 hu)
   let p12:=nn (fun hu=>k373 a0 p8 a2 hu)
   let p13:=fun hu=>k158 p12 hu
   let p14:=nn (fun hu=>k27 p13 a1 hu)
   k138 p11 p14
  have k414:c 13 = 1 → c 5 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k106 a1 hu
   let p1:=fun hu=>k165 a0 hu
   let p2:=fun hu=>k95 hu a1
   let p3:=fun hu=>k413 hu p1 p2
   let p4:=fun hu=>k171 a0 hu
   let p5:=fun hu=>k291 hu
   let p6:=fun hu=>k103 a1 hu
   let p7:=nn (fun hu=>k21 p5 p6 hu)
   let p8:=fun hu=>k177 p7 hu
   let p9:=fun hu=>k19 hu a0
   let p10:=fun hu=>k371 hu p4 p8 p9
   let p11:=nn (fun hu=>k31 p3 p10 hu)
   let p12:=fun hu=>k206 p11 hu
   let p13:=nn (fun hu=>k35 hu p0 p12)
   let p14:=fun hu=>k188 hu p13
   let p15:=nn (fun hu=>k25 p14 hu p8)
   let p16:=fun hu=>k186 p15 hu
   let p17:=fun hu=>k192 hu p11
   let p18:=nn (fun hu=>k26 hu p16 p17)
   let p19:=fun hu=>k168 a0 hu
   let p20:=nn (fun hu=>k372 hu p16 p19 p8)
   k193 p18 p20
  have k415:c 5 = 1 → c 17 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k293 hu
   let p1:=fun hu=>k106 a0 hu
   let p2:=fun hu=>k414 hu a0
   let p3:=fun hu=>k163 hu a1
   let p4:=nn (fun hu=>k18 hu p2 p3)
   let p5:=fun hu=>k170 p4 hu
   let p6:=fun hu=>k167 p4 hu
   let p7:=fun hu=>k409 hu p5 p6 p2
   let p8:=fun hu=>k291 hu
   let p9:=fun hu=>k103 a0 hu
   let p10:=nn (fun hu=>k21 p8 p9 hu)
   let p11:=fun hu=>k177 p10 hu
   let p12:=fun hu=>k164 p4 hu
   let p13:=fun hu=>k157 hu a1
   let p14:=fun hu=>k328 hu p11 p6 p12 p13
   let p15:=nn (fun hu=>k31 p7 p14 hu)
   let p16:=fun hu=>k206 p15 hu
   let p17:=nn (fun hu=>k35 hu p1 p16)
   let p18:=fun hu=>k188 hu p17
   let p19:=nn (fun hu=>k25 p18 hu p11)
   let p20:=fun hu=>k75 hu p19
   let p21:=nn (fun hu=>k4 p0 p20 hu)
   let p22:=fun hu=>k95 hu a0
   let p23:=fun hu=>k102 hu p15
   let p24:=nn (fun hu=>k7 hu p22 p23)
   let p25:=fun hu=>k97 p24 hu
   let p26:=nn (fun hu=>k17 p25 hu p13)
   let p27:=fun hu=>k159 p26 hu
   let p28:=nn (fun hu=>k27 p12 p27 hu)
   k78 p21 p28
  have k416:c 40 = 2 → c 1 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k404 hu a0 a1
   let p1:=fun hu=>k68 hu a0
   let p2:=nn (fun hu=>k3 a1 hu p1)
   let p3:=fun hu=>k73 p2 hu
   let p4:=nn (fun hu=>k407 hu a0 a1)
   let p5:=fun hu=>k24 hu p4
   let p6:=fun hu=>k116 hu a0
   let p7:=fun hu=>k405 hu p0 p3 p5 p6
   let p8:=fun hu=>k412 hu p4
   let p9:=fun hu=>k415 hu p4
   let p10:=nn (fun hu=>k8 p8 p9 hu)
   let p11:=fun hu=>k84 hu p10
   let p12:=nn (fun hu=>k5 hu p0 p11)
   let p13:=fun hu=>k91 p12 hu
   let p14:=nn (fun hu=>k57 p13 p3 hu)
   let p15:=fun hu=>k273 hu p14
   let p16:=nn (fun hu=>k47 p7 hu p15)
   let p17:=fun hu=>k254 hu p16
   let p18:=fun hu=>k70 p2 hu
   let p19:=fun hu=>k266 p16 hu
   let p20:=fun hu=>k226 hu p16
   let p21:=fun hu=>k220 hu p16
   let p22:=fun hu=>k147 hu p16
   let p23:=fun hu=>k406 hu a0 a1
   let p24:=fun hu=>k313 hu p23 p6 p14
   let p25:=fun hu=>k317 hu p16 p24 p6 p11
   let p26:=fun hu=>k357 hu a1 p18 p19 p17 p20 p21 p22 p15 p25
   let p27:=fun hu=>k88 p12 hu
   let p28:=nn (fun hu=>k307 p16 hu p27 p24 p6)
   let p29:=fun hu=>k235 p28 hu
   let p30:=nn (fun hu=>k51 p26 p29 hu)
   let p31:=fun hu=>k258 hu p30
   let p32:=nn (fun hu=>k44 hu p17 p31)
   let p33:=fun hu=>k111 hu p32
   let p34:=fun hu=>k242 hu p30
   let p35:=nn (fun hu=>k40 p24 hu p34)
   let p36:=fun hu=>k109 hu p35
   k10 p33 p36 p6
  have k417:c 37 = 2 → c 43 ≠ 1 → c 3 ≠ 2 → c 40 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 a0 hu
   let p1:=nn (fun hu=>k57 hu a1 p0)
   let p2:=fun hu=>k91 hu p1
   let p3:=nn (fun hu=>k5 p2 hu a2)
   let p4:=fun hu=>k89 p3 hu
   let p5:=fun hu=>k221 hu a0
   let p6:=nn (fun hu=>k33 hu p4 p5)
   let p7:=fun hu=>k216 p6 hu
   let p8:=fun hu=>k274 hu a3
   let p9:=fun hu=>k264 a0 hu
   let p10:=nn (fun hu=>k53 p8 hu p9)
   let p11:=fun hu=>k244 hu p10
   let p12:=fun hu=>k114 hu a3
   let p13:=fun hu=>k255 hu a0
   let p14:=fun hu=>k348 hu p11 p12 p13
   let p15:=fun hu=>k251 hu a0
   let p16:=fun hu=>k352 hu p14 p11 p15
   let p17:=fun hu=>k351 hu p14 p11 a0
   let p18:=fun hu=>k86 p3 hu
   let p19:=nn (fun hu=>k28 p17 p18 hu)
   let p20:=fun hu=>k201 p19 hu
   k38 p7 p16 p20
  have k418:c 5 = 2 → c 17 ≠ 1 → c 1 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k398 hu a2
   let p1:=fun hu=>k416 hu a2
   let p2:=nn (fun hu=>k54 hu p0 p1)
   let p3:=fun hu=>k274 hu p2
   let p4:=fun hu=>k376 a0 hu
   let p5:=nn (fun hu=>k23 p4 a1 hu)
   let p6:=fun hu=>k184 p5 hu
   let p7:=fun hu=>k65 hu p5
   let p8:=fun hu=>k312 hu p0 p3 p6 p7
   let p9:=nn (fun hu=>k3 a2 hu p7)
   let p10:=fun hu=>k73 p9 hu
   let p11:=fun hu=>k84 hu a0
   let p12:=fun hu=>k417 hu p10 p11 p2
   let p13:=nn (fun hu=>k47 hu p8 p12)
   let p14:=fun hu=>k268 p13 hu
   let p15:=fun hu=>k70 p9 hu
   let p16:=nn (fun hu=>k56 p14 p15 hu)
   let p17:=fun hu=>k119 hu p16
   let p18:=fun hu=>k271 p13 hu
   let p19:=nn (fun hu=>k57 p18 p10 hu)
   k316 p13 p6 p17 p19
  have k419:c 3 = 1 → c 37 = 0 → c 1 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k398 hu a2
   let p1:=fun hu=>k416 hu a2
   let p2:=nn (fun hu=>k54 hu p0 p1)
   let p3:=fun hu=>k114 hu p2
   let p4:=fun hu=>k268 a1 hu
   let p5:=fun hu=>k271 a1 hu
   let p6:=fun hu=>k92 a0 hu
   let p7:=nn (fun hu=>k57 p5 p6 hu)
   let p8:=fun hu=>k74 hu p7
   let p9:=nn (fun hu=>k3 a2 hu p8)
   let p10:=fun hu=>k70 p9 hu
   let p11:=nn (fun hu=>k56 p4 p10 hu)
   let p12:=fun hu=>k119 hu p11
   let p13:=nn (fun hu=>k10 p3 hu p12)
   let p14:=fun hu=>k109 p13 hu
   let p15:=fun hu=>k86 a0 hu
   let p16:=fun hu=>k262 a1 hu
   let p17:=fun hu=>k253 hu a1
   let p18:=fun hu=>k249 hu a1
   let p19:=fun hu=>k225 hu a1
   let p20:=nn (fun hu=>k315 p14 p15 p16 p17 p18 p19 hu p12 p7)
   let p21:=fun hu=>k240 p20 hu
   let p22:=nn (fun hu=>k316 a1 hu p12 p7)
   let p23:=fun hu=>k204 hu p22
   let p24:=nn (fun hu=>k28 hu p15 p23)
   let p25:=fun hu=>k199 p24 hu
   let p26:=fun hu=>k89 a0 hu
   k310 a1 p21 p25 p26 p14 p12
  have k420:c 37 = 0 → c 3 ≠ 0 → c 1 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k219 hu a0
   let p1:=fun hu=>k419 hu a0 a2
   let p2:=nn (fun hu=>k5 a1 p1 hu)
   let p3:=fun hu=>k90 p2 hu
   let p4:=nn (fun hu=>k33 p0 hu p3)
   let p5:=fun hu=>k217 p4 hu
   let p6:=fun hu=>k271 a0 hu
   let p7:=fun hu=>k93 p2 hu
   let p8:=nn (fun hu=>k57 p6 hu p7)
   let p9:=fun hu=>k73 hu p8
   let p10:=nn (fun hu=>k3 a2 p9 hu)
   let p11:=fun hu=>k365 p10 hu a0
   let p12:=nn (fun hu=>k38 hu p5 p11)
   let p13:=fun hu=>k234 p12 hu
   let p14:=fun hu=>k253 hu a0
   let p15:=fun hu=>k398 hu a2
   let p16:=fun hu=>k416 hu a2
   let p17:=nn (fun hu=>k54 hu p15 p16)
   let p18:=fun hu=>k114 hu p17
   let p19:=fun hu=>k268 a0 hu
   let p20:=fun hu=>k71 p10 hu
   let p21:=nn (fun hu=>k56 p19 hu p20)
   let p22:=fun hu=>k118 hu p21
   let p23:=nn (fun hu=>k10 p18 p22 hu)
   let p24:=fun hu=>k113 p23 hu
   let p25:=nn (fun hu=>k44 p14 hu p24)
   let p26:=fun hu=>k257 p25 hu
   let p27:=fun hu=>k225 hu a0
   let p28:=fun hu=>k199 hu p12
   let p29:=fun hu=>k87 p2 hu
   let p30:=nn (fun hu=>k28 p28 hu p29)
   let p31:=fun hu=>k197 p30 hu
   let p32:=nn (fun hu=>k37 p27 p31 hu)
   let p33:=fun hu=>k230 p32 hu
   k51 p13 p26 p33
  have k421:c 37 = 2 → c 21 ≠ 2 → c 41 ≠ 0 → c 40 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k274 hu a3
   let p1:=fun hu=>k264 a0 hu
   let p2:=nn (fun hu=>k53 p0 hu p1)
   let p3:=fun hu=>k244 hu p2
   let p4:=fun hu=>k114 hu a3
   let p5:=fun hu=>k255 hu a0
   let p6:=fun hu=>k348 hu p3 p4 p5
   let p7:=fun hu=>k351 hu p6 p3 a0
   let p8:=fun hu=>k267 a0 hu
   let p9:=nn (fun hu=>k55 a2 hu p8)
   let p10:=fun hu=>k203 hu p9
   k28 p7 p10 a1
  have k422:c 3 = 2 → c 5 ≠ 1 → c 1 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k87 a0 hu
   let p1:=fun hu=>k6 hu a0
   let p2:=fun hu=>k420 hu p1 a2
   let p3:=fun hu=>k387 a1 hu
   let p4:=fun hu=>k84 a0 hu
   let p5:=nn (fun hu=>k8 hu a1 p4)
   let p6:=fun hu=>k412 p5 hu
   let p7:=nn (fun hu=>k23 hu p3 p6)
   let p8:=fun hu=>k182 p7 hu
   let p9:=fun hu=>k398 hu a2
   let p10:=fun hu=>k416 hu a2
   let p11:=nn (fun hu=>k54 hu p9 p10)
   let p12:=fun hu=>k421 hu p0 p8 p11
   let p13:=nn (fun hu=>k47 p2 hu p12)
   let p14:=fun hu=>k220 hu p13
   let p15:=fun hu=>k90 a0 hu
   let p16:=nn (fun hu=>k33 hu p14 p15)
   let p17:=fun hu=>k216 p16 hu
   let p18:=fun hu=>k269 p13 hu
   let p19:=fun hu=>k266 p13 hu
   let p20:=fun hu=>k254 hu p13
   let p21:=fun hu=>k250 hu p13
   let p22:=fun hu=>k226 hu p13
   let p23:=fun hu=>k147 hu p13
   let p24:=nn (fun hu=>k55 p8 p19 hu)
   let p25:=fun hu=>k93 a0 hu
   let p26:=fun hu=>k326 p24 hu p2 p25
   k358 p0 p17 a2 p18 p19 p20 p21 p22 p14 p23 p12 p26
  have k423:c 5 ≠ 1 → c 1 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k387 a0 hu
   let p1:=fun hu=>k418 hu p0 a1
   let p2:=nn (fun hu=>k8 hu a0 p1)
   let p3:=fun hu=>k82 hu p2
   let p4:=fun hu=>k420 hu p3 a1
   let p5:=fun hu=>k422 hu a0 a1
   let p6:=nn (fun hu=>k5 p3 hu p5)
   let p7:=fun hu=>k92 p6 hu
   let p8:=fun hu=>k398 hu a1
   let p9:=fun hu=>k416 hu a1
   let p10:=nn (fun hu=>k54 hu p8 p9)
   let p11:=fun hu=>k417 hu p7 p5 p10
   let p12:=nn (fun hu=>k47 p4 hu p11)
   let p13:=fun hu=>k226 hu p12
   let p14:=fun hu=>k269 p12 hu
   let p15:=nn (fun hu=>k400 p13 p4 hu p6 p14 a1)
   let p16:=fun hu=>k412 p2 hu
   let p17:=nn (fun hu=>k23 hu p0 p16)
   let p18:=fun hu=>k182 p17 hu
   let p19:=fun hu=>k266 p12 hu
   let p20:=nn (fun hu=>k55 p18 p19 hu)
   k204 p15 p20
  have k424:c 37 = 1 → c 1 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k220 hu a0
   let p1:=fun hu=>k272 a0 hu
   let p2:=nn (fun hu=>k423 hu a1)
   let p3:=fun hu=>k374 p2 hu
   let p4:=fun hu=>k415 p2 hu
   let p5:=nn (fun hu=>k23 p3 hu p4)
   let p6:=fun hu=>k64 hu p5
   let p7:=nn (fun hu=>k3 a1 p6 hu)
   let p8:=fun hu=>k74 p7 hu
   let p9:=nn (fun hu=>k57 hu p1 p8)
   let p10:=fun hu=>k91 hu p9
   let p11:=fun hu=>k83 hu p2
   let p12:=nn (fun hu=>k5 p10 p11 hu)
   let p13:=fun hu=>k90 p12 hu
   let p14:=nn (fun hu=>k33 hu p0 p13)
   let p15:=fun hu=>k216 p14 hu
   let p16:=fun hu=>k87 p12 hu
   let p17:=fun hu=>k269 a0 hu
   let p18:=fun hu=>k266 a0 hu
   let p19:=fun hu=>k254 hu a0
   let p20:=fun hu=>k250 hu a0
   let p21:=fun hu=>k226 hu a0
   let p22:=fun hu=>k147 hu a0
   let p23:=fun hu=>k50 a0 hu
   let p24:=nn (fun hu=>k358 p16 p15 a1 p17 p18 p19 p20 p21 p0 p22 p23 hu)
   let p25:=fun hu=>k200 p24 hu
   let p26:=nn (fun hu=>k38 p15 p25 hu)
   let p27:=fun hu=>k398 hu a1
   let p28:=fun hu=>k416 hu a1
   let p29:=nn (fun hu=>k54 hu p27 p28)
   let p30:=fun hu=>k114 hu p29
   let p31:=fun hu=>k304 hu p15 p21 p16
   let p32:=nn (fun hu=>k325 p30 p28 hu p31 p15 p19 p0 p23)
   let p33:=fun hu=>k237 p32 hu
   let p34:=nn (fun hu=>k43 p33 p20 hu)
   k233 p26 p34
  have k425:c 1 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k424 hu a0
   let p1:=fun hu=>k398 hu a0
   let p2:=fun hu=>k416 hu a0
   let p3:=nn (fun hu=>k54 hu p1 p2)
   let p4:=fun hu=>k149 hu p3
   let p5:=nn (fun hu=>k423 hu a0)
   let p6:=fun hu=>k374 p5 hu
   let p7:=fun hu=>k415 p5 hu
   let p8:=nn (fun hu=>k23 p6 hu p7)
   let p9:=fun hu=>k144 hu p8
   let p10:=nn (fun hu=>k16 p4 p9 hu)
   let p11:=fun hu=>k148 p10 hu
   let p12:=nn (fun hu=>k47 hu p0 p11)
   let p13:=nn (fun hu=>k420 p12 hu a0)
   let p14:=fun hu=>k265 p12 hu
   let p15:=nn (fun hu=>k396 p13 hu p14 p7)
   let p16:=fun hu=>k200 p15 hu
   let p17:=fun hu=>k64 hu p8
   let p18:=nn (fun hu=>k3 a0 p17 hu)
   let p19:=fun hu=>k365 p18 hu p12
   let p20:=nn (fun hu=>k38 hu p16 p19)
   let p21:=fun hu=>k234 p20 hu
   let p22:=fun hu=>k253 hu p12
   let p23:=fun hu=>k114 hu p3
   let p24:=fun hu=>k268 p12 hu
   let p25:=fun hu=>k71 p18 hu
   let p26:=nn (fun hu=>k56 p24 hu p25)
   let p27:=fun hu=>k118 hu p26
   let p28:=nn (fun hu=>k10 p23 p27 hu)
   let p29:=fun hu=>k113 p28 hu
   let p30:=nn (fun hu=>k44 p22 hu p29)
   let p31:=fun hu=>k257 p30 hu
   let p32:=fun hu=>k225 hu p12
   let p33:=fun hu=>k197 p15 hu
   let p34:=nn (fun hu=>k37 p32 p33 hu)
   let p35:=fun hu=>k230 p34 hu
   k51 p21 p31 p35
  have k426:c 17 = 0 → False :=fun a0=>
   let p0:=fun hu=>k374 hu a0
   let p1:=fun hu=>k63 hu a0
   k423 p0 p1
  have k427:c 40 = 0 → False :=fun a0=>
   let p0:=fun hu=>k66 hu a0
   k425 p0
  have k428:c 42 = 0 → False :=fun a0=>
   let p0:=fun hu=>k69 hu a0
   k425 p0
  have k429:c 43 = 0 → False :=fun a0=>
   let p0:=fun hu=>k72 hu a0
   k425 p0
  have k430:c 17 ≠ 2 → c 3 ≠ 2 → c 37 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k427 hu
   let p1:=fun hu=>k146 hu a2
   let p2:=fun hu=>k426 hu
   let p3:=nn (fun hu=>k23 p2 hu a0)
   let p4:=fun hu=>k144 hu p3
   let p5:=nn (fun hu=>k16 p1 p4 hu)
   let p6:=fun hu=>k151 p5 hu
   let p7:=nn (fun hu=>k54 p0 hu p6)
   let p8:=fun hu=>k115 hu p7
   let p9:=fun hu=>k225 hu a2
   let p10:=nn (fun hu=>k387 hu p3)
   let p11:=fun hu=>k83 hu p10
   let p12:=nn (fun hu=>k5 hu p11 a1)
   let p13:=fun hu=>k265 a2 hu
   let p14:=nn (fun hu=>k396 p12 hu p13 a0)
   let p15:=fun hu=>k197 p14 hu
   let p16:=nn (fun hu=>k37 p9 p15 hu)
   let p17:=fun hu=>k230 p16 hu
   let p18:=fun hu=>k253 hu a2
   let p19:=fun hu=>k364 hu p8 p17 p18
   let p20:=fun hu=>k262 a2 hu
   let p21:=fun hu=>k275 hu p7
   let p22:=nn (fun hu=>k53 p20 p21 hu)
   let p23:=fun hu=>k245 hu p22
   let p24:=nn (fun hu=>k40 p19 hu p23)
   let p25:=fun hu=>k241 p24 hu
   let p26:=nn (fun hu=>k51 hu p25 p17)
   let p27:=fun hu=>k234 hu p26
   let p28:=fun hu=>k200 p14 hu
   let p29:=fun hu=>k249 hu a2
   let p30:=fun hu=>k238 p24 hu
   let p31:=nn (fun hu=>k43 p29 p30 hu)
   let p32:=fun hu=>k233 hu p31
   k38 p27 p28 p32
  have k431:c 3 ≠ 2 → c 37 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k225 hu a1
   let p1:=fun hu=>k271 a1 hu
   let p2:=nn (fun hu=>k430 hu a0 a1)
   let p3:=fun hu=>k184 p2 hu
   let p4:=fun hu=>k427 hu
   let p5:=fun hu=>k146 hu a1
   let p6:=fun hu=>k145 hu p2
   let p7:=nn (fun hu=>k16 p5 hu p6)
   let p8:=fun hu=>k150 p7 hu
   let p9:=nn (fun hu=>k54 p4 p8 hu)
   let p10:=fun hu=>k116 hu p9
   let p11:=fun hu=>k316 a1 p3 p10 hu
   let p12:=nn (fun hu=>k57 p1 hu p11)
   let p13:=fun hu=>k92 hu p12
   let p14:=nn (fun hu=>k5 hu p13 a0)
   let p15:=fun hu=>k85 p14 hu
   let p16:=fun hu=>k265 a1 hu
   let p17:=nn (fun hu=>k55 p16 hu p3)
   let p18:=fun hu=>k203 hu p17
   let p19:=nn (fun hu=>k28 p15 p18 hu)
   let p20:=fun hu=>k198 p19 hu
   let p21:=nn (fun hu=>k37 p0 hu p20)
   let p22:=fun hu=>k229 p21 hu
   let p23:=fun hu=>k253 hu a1
   let p24:=fun hu=>k262 a1 hu
   let p25:=fun hu=>k276 hu p9
   let p26:=nn (fun hu=>k53 p24 hu p25)
   let p27:=fun hu=>k244 hu p26
   let p28:=fun hu=>k296 hu p23 p27 p10
   let p29:=nn (fun hu=>k51 hu p22 p28)
   let p30:=fun hu=>k240 hu p29
   let p31:=nn (fun hu=>k40 p30 p27 hu)
   let p32:=fun hu=>k234 hu p29
   let p33:=nn (fun hu=>k344 p14 p32 hu p18)
   let p34:=fun hu=>k34 hu p33
   let p35:=fun hu=>k49 a1 hu
   k309 p31 p32 p34 p24 p35
  have k432:c 17 = 2 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k412 hu a0
   let p1:=fun hu=>k415 hu a0
   k8 p0 p1 a1
  have k433:c 29 = 2 → c 37 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k427 hu
   let p1:=fun hu=>k146 hu a1
   let p2:=fun hu=>k426 hu
   let p3:=nn (fun hu=>k431 hu a1)
   let p4:=fun hu=>k84 p3 hu
   let p5:=fun hu=>k432 hu p4
   let p6:=nn (fun hu=>k23 p2 hu p5)
   let p7:=fun hu=>k144 hu p6
   let p8:=nn (fun hu=>k16 p1 p7 hu)
   let p9:=fun hu=>k151 p8 hu
   let p10:=nn (fun hu=>k54 p0 hu p9)
   let p11:=fun hu=>k115 hu p10
   let p12:=fun hu=>k236 a0 hu
   let p13:=fun hu=>k253 hu a1
   let p14:=fun hu=>k364 hu p11 p12 p13
   let p15:=fun hu=>k249 hu a1
   let p16:=fun hu=>k233 a0 hu
   let p17:=nn (fun hu=>k43 p15 hu p16)
   let p18:=fun hu=>k238 hu p17
   let p19:=nn (fun hu=>k40 p14 p18 hu)
   let p20:=fun hu=>k262 a1 hu
   let p21:=fun hu=>k275 hu p10
   let p22:=nn (fun hu=>k53 p20 p21 hu)
   k245 p19 p22
  have k434:c 37 = 0 → False :=fun a0=>
   let p0:=fun hu=>k427 hu
   let p1:=fun hu=>k146 hu a0
   let p2:=fun hu=>k426 hu
   let p3:=nn (fun hu=>k431 hu a0)
   let p4:=fun hu=>k84 p3 hu
   let p5:=fun hu=>k432 hu p4
   let p6:=nn (fun hu=>k23 p2 hu p5)
   let p7:=fun hu=>k144 hu p6
   let p8:=nn (fun hu=>k16 p1 p7 hu)
   let p9:=fun hu=>k151 p8 hu
   let p10:=nn (fun hu=>k54 p0 hu p9)
   let p11:=fun hu=>k115 hu p10
   let p12:=fun hu=>k225 hu a0
   let p13:=fun hu=>k219 hu a0
   let p14:=fun hu=>k90 p3 hu
   let p15:=nn (fun hu=>k33 p13 hu p14)
   let p16:=fun hu=>k217 p15 hu
   let p17:=fun hu=>k433 hu a0
   let p18:=nn (fun hu=>k38 hu p16 p17)
   let p19:=fun hu=>k199 hu p18
   let p20:=fun hu=>k87 p3 hu
   let p21:=nn (fun hu=>k28 p19 hu p20)
   let p22:=fun hu=>k197 p21 hu
   let p23:=nn (fun hu=>k37 p12 p22 hu)
   let p24:=fun hu=>k230 p23 hu
   let p25:=fun hu=>k253 hu a0
   let p26:=fun hu=>k364 hu p11 p24 p25
   let p27:=fun hu=>k262 a0 hu
   let p28:=fun hu=>k275 hu p10
   let p29:=nn (fun hu=>k53 p27 p28 hu)
   let p30:=fun hu=>k245 hu p29
   let p31:=nn (fun hu=>k40 p26 hu p30)
   let p32:=fun hu=>k234 p18 hu
   let p33:=nn (fun hu=>k51 p32 hu p24)
   k241 p31 p33
  have k435:c 30 ≠ 0 → c 30 ≠ 1 → c 29 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k234 a2 hu
   let p1:=nn (fun hu=>k40 a0 a1 hu)
   let p2:=fun hu=>k242 p1 hu
   let p3:=nn (fun hu=>k51 p0 hu p2)
   let p4:=fun hu=>k434 hu
   let p5:=fun hu=>k39 a2 hu
   let p6:=fun hu=>k216 hu a2
   let p7:=fun hu=>k110 hu p1
   let p8:=fun hu=>k307 hu p5 p6 a0 p7
   let p9:=nn (fun hu=>k47 p4 p8 hu)
   let p10:=fun hu=>k255 hu p9
   let p11:=nn (fun hu=>k332 p3 a0 hu p10)
   let p12:=fun hu=>k428 hu
   let p13:=fun hu=>k270 p9 hu
   let p14:=nn (fun hu=>k56 p12 hu p13)
   k118 p11 p14
  have k436:c 6 = 1 → c 39 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k434 hu
   let p1:=fun hu=>k428 hu
   let p2:=fun hu=>k118 a0 hu
   let p3:=nn (fun hu=>k56 p1 p2 hu)
   let p4:=fun hu=>k270 hu p3
   let p5:=nn (fun hu=>k47 p0 hu p4)
   let p6:=fun hu=>k427 hu
   let p7:=fun hu=>k115 a0 hu
   let p8:=nn (fun hu=>k54 p6 p7 hu)
   let p9:=fun hu=>k276 hu p8
   let p10:=nn (fun hu=>k53 a1 hu p9)
   k263 p5 p10
  have k437:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k434 hu
   let p1:=fun hu=>k428 hu
   let p2:=fun hu=>k108 hu a0
   let p3:=fun hu=>k243 a0 hu
   let p4:=fun hu=>k436 hu p3
   let p5:=nn (fun hu=>k10 p2 p4 hu)
   let p6:=fun hu=>k119 p5 hu
   let p7:=nn (fun hu=>k56 p1 hu p6)
   let p8:=fun hu=>k269 hu p7
   let p9:=nn (fun hu=>k47 p0 p8 hu)
   let p10:=fun hu=>k427 hu
   let p11:=fun hu=>k116 p5 hu
   let p12:=nn (fun hu=>k54 p10 hu p11)
   let p13:=fun hu=>k275 hu p12
   let p14:=nn (fun hu=>k53 p3 p13 hu)
   k264 p9 p14
  have k438:c 29 = 0 → False :=fun a0=>
   let p0:=fun hu=>k434 hu
   let p1:=fun hu=>k437 hu
   let p2:=nn (fun hu=>k435 p1 hu a0)
   let p3:=fun hu=>k109 hu p2
   let p4:=fun hu=>k379 a0 hu p1 p3
   let p5:=nn (fun hu=>k47 p0 hu p4)
   let p6:=fun hu=>k254 hu p5
   let p7:=fun hu=>k238 p2 hu
   let p8:=nn (fun hu=>k303 a0 p6 p7 p1 hu)
   let p9:=fun hu=>k428 hu
   let p10:=fun hu=>k269 p5 hu
   let p11:=nn (fun hu=>k56 p9 p10 hu)
   k119 p8 p11
  have k439:c 21 = 0 → c 37 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k85 hu a0
   let p1:=fun hu=>k429 hu
   let p2:=fun hu=>k272 a1 hu
   let p3:=nn (fun hu=>k57 p1 p2 hu)
   let p4:=fun hu=>k93 hu p3
   let p5:=nn (fun hu=>k5 p0 hu p4)
   let p6:=fun hu=>k83 p5 hu
   let p7:=fun hu=>k426 hu
   let p8:=fun hu=>k202 a0 hu
   let p9:=fun hu=>k266 a1 hu
   let p10:=nn (fun hu=>k55 p8 p9 hu)
   let p11:=fun hu=>k184 hu p10
   let p12:=nn (fun hu=>k23 p7 hu p11)
   k387 p6 p12
  have k440:c 37 = 1 → c 6 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k226 hu a0
   let p1:=fun hu=>k439 hu a0
   let p2:=fun hu=>k437 hu
   let p3:=fun hu=>k428 hu
   let p4:=fun hu=>k269 a0 hu
   let p5:=nn (fun hu=>k56 p3 p4 hu)
   let p6:=fun hu=>k119 hu p5
   let p7:=fun hu=>k429 hu
   let p8:=fun hu=>k272 a0 hu
   let p9:=nn (fun hu=>k57 p7 p8 hu)
   let p10:=fun hu=>k93 hu p9
   let p11:=fun hu=>k317 hu a0 p2 p6 p10
   let p12:=nn (fun hu=>k28 p1 p11 hu)
   let p13:=fun hu=>k198 p12 hu
   let p14:=nn (fun hu=>k37 hu p0 p13)
   let p15:=fun hu=>k228 p14 hu
   let p16:=fun hu=>k438 hu
   let p17:=fun hu=>k201 p12 hu
   let p18:=nn (fun hu=>k38 p16 hu p17)
   let p19:=fun hu=>k235 p18 hu
   let p20:=nn (fun hu=>k10 hu a1 p6)
   let p21:=fun hu=>k111 p20 hu
   let p22:=fun hu=>k254 hu a0
   let p23:=nn (fun hu=>k44 p21 p22 hu)
   let p24:=fun hu=>k258 p23 hu
   k51 p15 p19 p24
  have k441:c 6 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k426 hu
   let p1:=fun hu=>k434 hu
   let p2:=fun hu=>k440 hu a0
   let p3:=nn (fun hu=>k47 p1 p2 hu)
   let p4:=fun hu=>k438 hu
   let p5:=fun hu=>k429 hu
   let p6:=fun hu=>k273 p3 hu
   let p7:=nn (fun hu=>k57 p5 hu p6)
   let p8:=fun hu=>k92 hu p7
   let p9:=fun hu=>k437 hu
   let p10:=nn (fun hu=>k389 p3 p4 p8 hu p9 a0)
   let p11:=fun hu=>k183 hu p10
   let p12:=nn (fun hu=>k23 p0 p11 hu)
   let p13:=fun hu=>k221 hu p3
   let p14:=fun hu=>k203 hu p10
   let p15:=fun hu=>k344 hu p4 p13 p14
   let p16:=nn (fun hu=>k5 p15 p8 hu)
   let p17:=fun hu=>k84 p16 hu
   k432 p12 p17
  have k442:c 6 = 2 → False :=fun a0=>
   let p0:=fun hu=>k11 hu a0
   k441 p0
  have k443:c 30 = 1 → False :=fun a0=>
   let p0:=fun hu=>k109 hu a0
   k441 p0
  have k444:c 42 = 1 → False :=fun a0=>
   let p0:=fun hu=>k118 hu a0
   k441 p0
  have k445:c 30 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k443 hu
   k40 p0 p1 a0
  have k446:c 42 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k428 hu
   let p1:=fun hu=>k444 hu
   k56 p0 p1 a0
  have k447:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k242 hu a0
   k445 p0
  have k448:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k270 a0 hu
   k446 p0
  have k449:c 37 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k434 hu
   let p1:=fun hu=>k448 hu
   k47 p0 a0 p1
  have k450:c 28 = 1 → False :=fun a0=>
   let p0:=fun hu=>k226 a0 hu
   k449 p0
  have k451:c 43 = 1 → False :=fun a0=>
   let p0:=fun hu=>k272 hu a0
   k449 p0
  have k452:c 21 = 0 → False :=fun a0=>
   let p0:=fun hu=>k439 a0 hu
   k449 p0
  have k453:c 43 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k429 hu
   let p1:=fun hu=>k451 hu
   k57 p0 p1 a0
  have k454:c 3 = 2 → False :=fun a0=>
   let p0:=fun hu=>k93 a0 hu
   k453 p0
  have k455:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k449 hu)
   let p1:=fun hu=>k200 a0 hu
   let p2:=fun hu=>k86 hu a0
   let p3:=fun hu=>k454 hu
   let p4:=nn (fun hu=>k5 hu p2 p3)
   let p5:=fun hu=>k88 p4 hu
   let p6:=fun hu=>k437 hu
   let p7:=fun hu=>k442 hu
   k307 p0 p1 p5 p6 p7
  have k456:c 21 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k452 hu
   let p1:=fun hu=>k455 hu
   k28 p0 p1 a0
  have k457:c 28 = 2 → False :=fun a0=>
   let p0:=fun hu=>k198 hu a0
   k456 p0
  have k458:c 29 = 2 → False :=fun a0=>
   let p0:=fun hu=>k201 hu a0
   k456 p0
  have k459:c 28 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k450 hu
   let p1:=fun hu=>k457 hu
   k37 a0 p0 p1
  have k460:c 29 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k458 hu
   k38 p0 a0 p1
  have k461:c 38 = 0 → False :=fun a0=>
   let p0:=fun hu=>k228 hu a0
   k459 p0
  have k462:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k235 hu a0
   k460 p0
  have k463:False :=
   let p0:=fun hu=>k461 hu
   let p1:=fun hu=>k462 hu
   let p2:=fun hu=>k447 hu
   k51 p0 p1 p2
  exact k463
