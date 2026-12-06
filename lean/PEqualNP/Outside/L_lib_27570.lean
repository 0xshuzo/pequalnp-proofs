import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27570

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

end PEqualNP.Outside.L_lib_27570

open PEqualNP.Outside.L_lib_27570 in
theorem PEqualNP.Outside.L_lib_27570 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 12), (0, 17), (0, 22), (0, 34), (1, 6), (1, 31), (1, 32), (1, 42), (2, 3), (2, 16), (2, 30), (2, 46), (3, 8), (3, 26), (3, 36), (4, 14), (4, 27), (4, 32), (4, 42), (5, 10), (5, 19), (5, 28), (5, 30), (6, 23), (6, 25), (7, 16), (7, 40), (7, 45), (7, 46), (8, 28), (8, 30), (8, 38), (9, 17), (9, 22), (9, 43), (9, 45), (10, 12), (10, 17), (10, 37), (11, 20), (11, 28), (11, 29), (11, 38), (12, 19), (12, 21), (13, 14), (13, 15), (13, 44), (14, 40), (14, 41), (14, 46), (15, 16), (15, 24), (15, 43), (15, 45), (16, 26), (17, 39), (18, 29), (18, 35), (18, 38), (18, 44), (19, 27), (19, 42), (20, 37), (20, 40), (20, 41), (21, 31), (21, 34), (21, 42), (22, 23), (23, 24), (23, 31), (23, 33), (23, 34), (23, 35), (23, 43), (23, 44), (24, 26), (25, 29), (25, 32), (25, 35), (26, 33), (27, 30), (27, 46), (28, 37), (29, 41), (32, 41), (33, 36), (36, 38), (36, 44), (37, 39), (39, 40), (39, 45)] →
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
  let c : ℕ → Fin 3 := fun n => perm (col0 23) (col0 44) (col0 n)
  have h : ∀ e ∈ [(0, 12), (0, 17), (0, 22), (0, 34), (1, 6), (1, 31), (1, 32), (1, 42), (2, 3), (2, 16), (2, 30), (2, 46), (3, 8), (3, 26), (3, 36), (4, 14), (4, 27), (4, 32), (4, 42), (5, 10), (5, 19), (5, 28), (5, 30), (6, 23), (6, 25), (7, 16), (7, 40), (7, 45), (7, 46), (8, 28), (8, 30), (8, 38), (9, 17), (9, 22), (9, 43), (9, 45), (10, 12), (10, 17), (10, 37), (11, 20), (11, 28), (11, 29), (11, 38), (12, 19), (12, 21), (13, 14), (13, 15), (13, 44), (14, 40), (14, 41), (14, 46), (15, 16), (15, 24), (15, 43), (15, 45), (16, 26), (17, 39), (18, 29), (18, 35), (18, 38), (18, 44), (19, 27), (19, 42), (20, 37), (20, 40), (20, 41), (21, 31), (21, 34), (21, 42), (22, 23), (23, 24), (23, 31), (23, 33), (23, 34), (23, 35), (23, 43), (23, 44), (24, 26), (25, 29), (25, 32), (25, 35), (26, 33), (27, 30), (27, 46), (28, 37), (29, 41), (32, 41), (33, 36), (36, 38), (36, 44), (37, 39), (39, 40), (39, 45)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 23) (col0 44) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 23 = 0 := perm_left (col0 23) (col0 44)
  have cv0 : c 44 = 1 := perm_right (col0 23) (col0 44) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have k0 : c 23 ≠ 0 → False := fun h => h cu0
  have k1 : c 44 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 1 = 1 → c 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 4 = 0 → c 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k9 : c 4 = 0 → c 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k10 : c 4 = 1 → c 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k11 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k12 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k13 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k14 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k15 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k16 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k17 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k18 : c 8 = 0 → c 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k20 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k21 : c 9 = 1 → c 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k22 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k23 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k24 : c 10 = 0 → c 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 10 = 1 → c 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k26 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k27 : c 11 = 0 → c 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k28 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k30 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k31 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k32 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k33 : c 14 = 0 → c 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k35 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k36 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k37 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k38 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k39 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k40 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k41 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k42 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k43 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k44 : c 19 = 0 → c 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k45 : c 19 = 0 → c 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k46 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k47 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k48 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k49 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k50 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k51 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k52 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k53 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k54 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k55 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k56 : c 27 = 1 → c 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k58 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k59 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k60 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k61 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k62 : c 29 = 0 → c 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k63 : c 29 = 0 → c 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k64 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k65 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k66 : c 30 = 0 → c 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k67 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k68 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k69 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k70 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k71 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k72 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k73 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k74 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k75 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k76 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k77 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k78 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k79 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k80 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k81 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k82 : c 40 = 0 → c 40 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k83 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k84 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k85 : c 41 = 0 → c 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k86 : c 41 = 1 → c 41 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k87 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k88 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k89 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k90 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k91 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k92 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k93 : c 0 = 0 → c 12 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k94 : c 0 = 1 → c 12 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k95 : c 0 = 2 → c 12 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k96 : c 0 = 0 → c 17 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k97 : c 0 = 1 → c 17 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k98 : c 0 = 2 → c 17 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k99 : c 0 = 1 → c 22 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k100 : c 0 = 2 → c 22 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k101 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k102 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k103 : c 1 = 1 → c 6 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k104 : c 1 = 2 → c 6 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k105 : c 1 = 1 → c 31 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k106 : c 1 = 2 → c 31 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k107 : c 1 = 0 → c 32 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k108 : c 1 = 1 → c 32 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k109 : c 1 = 2 → c 32 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k110 : c 1 = 0 → c 42 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k111 : c 1 = 1 → c 42 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k112 : c 1 = 2 → c 42 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k113 : c 2 = 0 → c 3 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k114 : c 2 = 1 → c 3 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k115 : c 2 = 2 → c 3 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k116 : c 2 = 0 → c 16 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k117 : c 2 = 1 → c 16 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k118 : c 2 = 2 → c 16 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k119 : c 2 = 0 → c 30 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k120 : c 2 = 1 → c 30 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k121 : c 2 = 2 → c 30 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k122 : c 2 = 0 → c 46 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k123 : c 2 = 1 → c 46 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k124 : c 2 = 2 → c 46 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k125 : c 3 = 0 → c 8 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k126 : c 3 = 1 → c 8 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k127 : c 3 = 2 → c 8 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k128 : c 3 = 0 → c 26 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k129 : c 3 = 1 → c 26 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k130 : c 3 = 2 → c 26 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k131 : c 3 = 0 → c 36 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k132 : c 3 = 2 → c 36 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k133 : c 4 = 0 → c 14 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k134 : c 4 = 1 → c 14 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k135 : c 4 = 2 → c 14 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k136 : c 4 = 0 → c 27 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k137 : c 4 = 1 → c 27 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k138 : c 4 = 2 → c 27 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k139 : c 4 = 0 → c 32 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k140 : c 4 = 1 → c 32 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k141 : c 4 = 2 → c 32 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k142 : c 4 = 0 → c 42 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k143 : c 4 = 1 → c 42 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k144 : c 4 = 2 → c 42 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k145 : c 5 = 0 → c 10 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k146 : c 5 = 1 → c 10 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k147 : c 5 = 2 → c 10 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k148 : c 5 = 0 → c 19 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k149 : c 5 = 1 → c 19 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k150 : c 5 = 2 → c 19 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k151 : c 5 = 0 → c 28 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k152 : c 5 = 1 → c 28 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k153 : c 5 = 2 → c 28 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k154 : c 5 = 0 → c 30 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k155 : c 5 = 1 → c 30 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k156 : c 5 = 2 → c 30 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k157 : c 6 = 0 → c 23 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k158 : c 6 = 1 → c 25 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k159 : c 6 = 2 → c 25 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k160 : c 7 = 0 → c 16 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k161 : c 7 = 1 → c 16 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k162 : c 7 = 2 → c 16 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k163 : c 7 = 0 → c 40 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k164 : c 7 = 1 → c 40 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k165 : c 7 = 2 → c 40 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k166 : c 7 = 0 → c 45 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k167 : c 7 = 1 → c 45 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k168 : c 7 = 2 → c 45 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k169 : c 7 = 0 → c 46 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k170 : c 7 = 1 → c 46 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k171 : c 7 = 2 → c 46 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k172 : c 8 = 0 → c 28 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k173 : c 8 = 1 → c 28 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k174 : c 8 = 2 → c 28 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k175 : c 8 = 0 → c 30 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k176 : c 8 = 1 → c 30 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k177 : c 8 = 2 → c 30 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k178 : c 8 = 0 → c 38 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k179 : c 8 = 1 → c 38 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k180 : c 8 = 2 → c 38 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k181 : c 9 = 0 → c 17 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k182 : c 9 = 1 → c 17 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k183 : c 9 = 2 → c 17 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k184 : c 9 = 1 → c 22 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k185 : c 9 = 2 → c 22 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k186 : c 9 = 1 → c 43 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k187 : c 9 = 2 → c 43 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k188 : c 9 = 0 → c 45 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k189 : c 9 = 1 → c 45 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k190 : c 9 = 2 → c 45 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k191 : c 10 = 0 → c 12 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k192 : c 10 = 1 → c 12 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k193 : c 10 = 2 → c 12 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k194 : c 10 = 0 → c 17 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k195 : c 10 = 1 → c 17 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k196 : c 10 = 2 → c 17 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k197 : c 10 = 0 → c 37 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k198 : c 10 = 1 → c 37 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k199 : c 10 = 2 → c 37 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k200 : c 11 = 0 → c 20 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k201 : c 11 = 1 → c 20 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k202 : c 11 = 2 → c 20 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k203 : c 11 = 0 → c 28 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k204 : c 11 = 1 → c 28 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k205 : c 11 = 2 → c 28 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k206 : c 11 = 0 → c 29 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k207 : c 11 = 1 → c 29 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k208 : c 11 = 2 → c 29 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k209 : c 11 = 0 → c 38 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k210 : c 11 = 1 → c 38 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k211 : c 11 = 2 → c 38 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k212 : c 12 = 0 → c 19 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k213 : c 12 = 1 → c 19 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k214 : c 12 = 2 → c 19 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k215 : c 12 = 0 → c 21 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k216 : c 12 = 1 → c 21 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k217 : c 12 = 2 → c 21 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k218 : c 13 = 0 → c 14 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k219 : c 13 = 2 → c 14 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k220 : c 13 = 0 → c 15 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k221 : c 13 = 2 → c 15 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k222 : c 13 = 1 → c 44 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k223 : c 14 = 0 → c 40 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k224 : c 14 = 1 → c 40 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k225 : c 14 = 2 → c 40 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k226 : c 14 = 0 → c 41 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k227 : c 14 = 1 → c 41 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k228 : c 14 = 2 → c 41 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k229 : c 14 = 0 → c 46 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k230 : c 14 = 1 → c 46 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k231 : c 14 = 2 → c 46 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k232 : c 15 = 0 → c 16 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k233 : c 15 = 1 → c 16 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k234 : c 15 = 2 → c 16 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k235 : c 15 = 1 → c 24 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k236 : c 15 = 2 → c 24 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k237 : c 15 = 1 → c 43 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k238 : c 15 = 2 → c 43 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k239 : c 15 = 0 → c 45 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k240 : c 15 = 1 → c 45 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k241 : c 15 = 2 → c 45 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k242 : c 16 = 0 → c 26 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k243 : c 16 = 1 → c 26 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k244 : c 16 = 2 → c 26 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k245 : c 17 = 0 → c 39 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k246 : c 17 = 1 → c 39 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k247 : c 17 = 2 → c 39 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k248 : c 18 = 0 → c 29 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k249 : c 18 = 2 → c 29 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k250 : c 18 = 2 → c 35 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k251 : c 18 = 0 → c 38 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k252 : c 18 = 2 → c 38 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k253 : c 18 = 1 → c 44 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k254 : c 19 = 0 → c 27 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k255 : c 19 = 1 → c 27 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k256 : c 19 = 2 → c 27 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k257 : c 19 = 0 → c 42 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k258 : c 19 = 1 → c 42 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k259 : c 19 = 2 → c 42 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k260 : c 20 = 0 → c 37 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k261 : c 20 = 1 → c 37 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k262 : c 20 = 2 → c 37 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k263 : c 20 = 0 → c 40 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k264 : c 20 = 1 → c 40 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k265 : c 20 = 2 → c 40 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k266 : c 20 = 0 → c 41 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k267 : c 20 = 1 → c 41 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k268 : c 20 = 2 → c 41 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k269 : c 21 = 1 → c 31 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k270 : c 21 = 2 → c 31 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k271 : c 21 = 1 → c 34 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k272 : c 21 = 2 → c 34 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k273 : c 21 = 0 → c 42 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k274 : c 21 = 1 → c 42 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k275 : c 21 = 2 → c 42 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k276 : c 22 = 0 → c 23 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k277 : c 23 = 0 → c 24 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k278 : c 23 = 0 → c 31 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k279 : c 23 = 0 → c 33 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k280 : c 23 = 0 → c 34 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k281 : c 23 = 0 → c 35 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k282 : c 23 = 0 → c 43 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k283 : c 24 = 1 → c 26 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k284 : c 24 = 2 → c 26 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k285 : c 25 = 0 → c 29 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k286 : c 25 = 1 → c 29 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k287 : c 25 = 2 → c 29 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k288 : c 25 = 0 → c 32 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k289 : c 25 = 2 → c 32 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k290 : c 25 = 1 → c 35 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k291 : c 26 = 1 → c 33 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k292 : c 27 = 0 → c 30 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k293 : c 27 = 1 → c 30 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k294 : c 27 = 2 → c 30 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k295 : c 27 = 0 → c 46 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k296 : c 27 = 1 → c 46 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k297 : c 27 = 2 → c 46 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k298 : c 28 = 0 → c 37 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k299 : c 28 = 1 → c 37 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k300 : c 28 = 2 → c 37 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k301 : c 29 = 0 → c 41 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k302 : c 29 = 1 → c 41 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k303 : c 29 = 2 → c 41 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k304 : c 32 = 0 → c 41 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k305 : c 32 = 1 → c 41 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k306 : c 32 = 2 → c 41 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k307 : c 33 = 2 → c 36 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k308 : c 36 = 0 → c 38 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k309 : c 36 = 2 → c 38 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k310 : c 36 = 1 → c 44 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k311 : c 37 = 0 → c 39 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k312 : c 37 = 1 → c 39 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k313 : c 37 = 2 → c 39 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k314 : c 39 = 0 → c 40 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k315 : c 39 = 1 → c 40 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k316 : c 39 = 2 → c 40 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k317 : c 39 = 0 → c 45 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k318 : c 39 = 1 → c 45 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k319 : c 39 = 2 → c 45 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k320:c 6 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k157 a0 p0
  have k321:c 13 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k222 a0 p0
  have k322:c 18 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k253 a0 p0
  have k323:c 22 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k276 a0 p0
  have k324:c 24 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k277 p0 a0
  have k325:c 31 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k278 p0 a0
  have k326:c 33 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k279 p0 a0
  have k327:c 34 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k280 p0 a0
  have k328:c 35 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k281 p0 a0
  have k329:c 43 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k282 p0 a0
  have k330:c 36 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k310 a0 p0
  have k331:c 27 = 1 → c 30 ≠ 0 → c 5 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k255 hu a0
   let p1:=nn (fun hu=>k43 hu p0 a3)
   let p2:=fun hu=>k148 hu p1
   let p3:=fun hu=>k293 a0 hu
   let p4:=nn (fun hu=>k64 a1 p3 hu)
   let p5:=fun hu=>k156 hu p4
   k11 p2 a2 p5
  have k332:c 32 = 0 → c 25 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k320 hu
   let p1:=fun hu=>k107 hu a0
   let p2:=nn (fun hu=>k3 p1 hu a2)
   let p3:=fun hu=>k103 p2 hu
   let p4:=fun hu=>k288 hu a0
   let p5:=nn (fun hu=>k52 p4 a1 hu)
   let p6:=fun hu=>k159 hu p5
   k15 p0 p3 p6
  have k333:c 10 = 2 → c 12 ≠ 0 → c 17 ≠ 1 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k323 hu
   let p1:=fun hu=>k196 a0 hu
   let p2:=nn (fun hu=>k40 hu a2 p1)
   let p3:=fun hu=>k181 hu p2
   let p4:=nn (fun hu=>k20 p3 hu a3)
   let p5:=fun hu=>k184 p4 hu
   let p6:=fun hu=>k96 hu p2
   let p7:=fun hu=>k193 a0 hu
   let p8:=nn (fun hu=>k29 a1 hu p7)
   let p9:=fun hu=>k94 hu p8
   let p10:=nn (fun hu=>k2 p6 p9 hu)
   let p11:=fun hu=>k100 p10 hu
   k50 p0 p5 p11
  have k334:c 28 = 1 → c 27 = 1 → c 8 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k173 hu a0
   let p1:=nn (fun hu=>k17 hu p0 a2)
   let p2:=fun hu=>k152 hu a0
   let p3:=nn (fun hu=>k331 a1 hu p2 a3)
   k175 p1 p3
  have k335:c 38 = 2 → c 39 = 1 → c 41 = 2 → c 42 = 2 → c 9 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k312 hu a1
   let p1:=fun hu=>k322 hu
   let p2:=fun hu=>k252 hu a0
   let p3:=nn (fun hu=>k42 hu p1 p2)
   let p4:=fun hu=>k248 p3 hu
   let p5:=fun hu=>k303 hu a2
   let p6:=nn (fun hu=>k61 p4 hu p5)
   let p7:=fun hu=>k207 hu p6
   let p8:=fun hu=>k211 hu a0
   let p9:=nn (fun hu=>k26 hu p7 p8)
   let p10:=fun hu=>k203 p9 hu
   let p11:=fun hu=>k286 hu p6
   let p12:=fun hu=>k112 hu a3
   let p13:=fun hu=>k332 hu p11 p12
   let p14:=fun hu=>k306 hu a2
   let p15:=nn (fun hu=>k68 p13 hu p14)
   let p16:=fun hu=>k140 hu p15
   let p17:=fun hu=>k144 hu a3
   let p18:=nn (fun hu=>k7 hu p16 p17)
   let p19:=fun hu=>k136 p18 hu
   let p20:=nn (fun hu=>k55 p19 hu a5)
   let p21:=fun hu=>k180 hu a0
   let p22:=fun hu=>k259 hu a3
   let p23:=fun hu=>k334 hu p20 p21 p22
   let p24:=nn (fun hu=>k57 p10 p23 hu)
   let p25:=fun hu=>k300 p24 hu
   let p26:=nn (fun hu=>k73 hu p0 p25)
   let p27:=fun hu=>k197 hu p26
   let p28:=fun hu=>k255 hu p20
   let p29:=nn (fun hu=>k43 hu p28 p22)
   let p30:=fun hu=>k148 hu p29
   let p31:=fun hu=>k153 hu p24
   let p32:=nn (fun hu=>k11 p30 hu p31)
   let p33:=fun hu=>k146 p32 hu
   let p34:=fun hu=>k212 hu p29
   let p35:=fun hu=>k246 hu a1
   let p36:=fun hu=>k333 hu p34 p35 a4
   k22 p27 p33 p36
  have k336:c 8 = 1 → c 38 ≠ 2 → c 15 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k126 hu a0
   let p1:=fun hu=>k179 a0 hu
   let p2:=nn (fun hu=>k76 hu p1 a1)
   let p3:=fun hu=>k308 hu p2
   let p4:=fun hu=>k330 hu
   let p5:=nn (fun hu=>k72 p3 p4 hu)
   let p6:=fun hu=>k132 hu p5
   let p7:=nn (fun hu=>k6 hu p0 p6)
   let p8:=fun hu=>k113 hu p7
   let p9:=nn (fun hu=>k5 p8 hu a3)
   let p10:=fun hu=>k117 p9 hu
   let p11:=fun hu=>k128 p7 hu
   let p12:=fun hu=>k326 hu
   let p13:=fun hu=>k307 hu p5
   let p14:=nn (fun hu=>k69 p12 hu p13)
   let p15:=fun hu=>k291 hu p14
   let p16:=nn (fun hu=>k54 p11 p15 hu)
   let p17:=fun hu=>k244 hu p16
   let p18:=nn (fun hu=>k38 hu p10 p17)
   let p19:=fun hu=>k232 hu p18
   let p20:=fun hu=>k324 hu
   let p21:=fun hu=>k284 hu p16
   let p22:=nn (fun hu=>k51 p20 hu p21)
   let p23:=fun hu=>k235 hu p22
   k36 p19 p23 a2
  have k337:c 8 = 2 → c 30 ≠ 1 → c 15 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k177 a0 hu
   let p1:=nn (fun hu=>k64 hu a1 p0)
   let p2:=fun hu=>k119 hu p1
   let p3:=nn (fun hu=>k5 p2 hu a3)
   let p4:=fun hu=>k117 p3 hu
   let p5:=fun hu=>k114 p3 hu
   let p6:=fun hu=>k127 hu a0
   let p7:=nn (fun hu=>k6 hu p5 p6)
   let p8:=fun hu=>k128 p7 hu
   let p9:=fun hu=>k326 hu
   let p10:=fun hu=>k131 p7 hu
   let p11:=fun hu=>k330 hu
   let p12:=nn (fun hu=>k72 p10 p11 hu)
   let p13:=fun hu=>k307 hu p12
   let p14:=nn (fun hu=>k69 p9 hu p13)
   let p15:=fun hu=>k291 hu p14
   let p16:=nn (fun hu=>k54 p8 p15 hu)
   let p17:=fun hu=>k244 hu p16
   let p18:=nn (fun hu=>k38 hu p4 p17)
   let p19:=fun hu=>k232 hu p18
   let p20:=fun hu=>k324 hu
   let p21:=fun hu=>k284 hu p16
   let p22:=nn (fun hu=>k51 p20 hu p21)
   let p23:=fun hu=>k235 hu p22
   k36 p19 p23 a2
  have k338:c 27 = 1 → c 28 ≠ 1 → c 8 ≠ 1 → c 37 ≠ 1 → c 17 ≠ 1 → c 19 ≠ 2 → c 45 = 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=fun hu=>k241 hu a6
   let p2:=fun hu=>k337 hu p0 p1 a7
   let p3:=nn (fun hu=>k17 hu a2 p2)
   let p4:=fun hu=>k175 p3 hu
   let p5:=nn (fun hu=>k331 a0 p4 hu a5)
   let p6:=fun hu=>k146 p5 hu
   let p7:=fun hu=>k255 hu a0
   let p8:=nn (fun hu=>k43 hu p7 a5)
   let p9:=fun hu=>k212 hu p8
   let p10:=fun hu=>k190 hu a6
   let p11:=fun hu=>k333 hu p9 a4 p10
   let p12:=nn (fun hu=>k22 hu p6 p11)
   let p13:=fun hu=>k172 p3 hu
   let p14:=nn (fun hu=>k57 p13 a1 hu)
   let p15:=fun hu=>k300 p14 hu
   let p16:=nn (fun hu=>k73 hu a3 p15)
   k197 p12 p16
  have k339:c 25 = 1 → c 29 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=nn (fun hu=>k61 hu p0 a1)
   let p2:=fun hu=>k248 hu p1
   let p3:=fun hu=>k322 hu
   let p4:=fun hu=>k328 hu
   let p5:=fun hu=>k290 a0 hu
   let p6:=nn (fun hu=>k71 p4 p5 hu)
   let p7:=fun hu=>k250 hu p6
   k42 p2 p3 p7
  have k340:c 29 = 0 → c 28 ≠ 1 → c 8 ≠ 2 → c 15 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k206 hu a0
   let p1:=fun hu=>k248 hu a0
   let p2:=fun hu=>k322 hu
   let p3:=nn (fun hu=>k42 p1 p2 hu)
   let p4:=fun hu=>k252 p3 hu
   let p5:=fun hu=>k336 hu p4 a3 a4
   let p6:=nn (fun hu=>k17 hu p5 a2)
   let p7:=fun hu=>k178 p6 hu
   let p8:=nn (fun hu=>k76 p7 hu p4)
   let p9:=fun hu=>k210 hu p8
   let p10:=fun hu=>k172 p6 hu
   let p11:=nn (fun hu=>k57 p10 a1 hu)
   let p12:=fun hu=>k205 hu p11
   k26 p0 p9 p12
  have k341:c 8 ≠ 1 → c 11 ≠ 1 → c 27 = 1 → c 20 ≠ 2 → c 19 ≠ 2 → c 45 = 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k293 a2 hu
   let p1:=fun hu=>k241 hu a5
   let p2:=fun hu=>k337 hu p0 p1 a6
   let p3:=nn (fun hu=>k17 hu a0 p2)
   let p4:=fun hu=>k172 p3 hu
   let p5:=fun hu=>k334 hu a2 p2 a4
   let p6:=nn (fun hu=>k57 p4 p5 hu)
   let p7:=fun hu=>k205 hu p6
   let p8:=nn (fun hu=>k26 hu a1 p7)
   let p9:=fun hu=>k200 p8 hu
   let p10:=nn (fun hu=>k46 p9 hu a3)
   let p11:=fun hu=>k261 p10 hu
   let p12:=fun hu=>k300 p6 hu
   let p13:=nn (fun hu=>k73 hu p11 p12)
   let p14:=fun hu=>k311 p13 hu
   let p15:=nn (fun hu=>k338 a2 p5 a0 p11 hu a4 a5 a6)
   let p16:=fun hu=>k246 p15 hu
   let p17:=fun hu=>k319 hu a5
   k78 p14 p16 p17
  have k342:c 41 = 2 → c 42 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k303 hu a0
   let p1:=fun hu=>k339 hu p0
   let p2:=fun hu=>k112 hu a1
   let p3:=fun hu=>k332 hu p1 p2
   let p4:=fun hu=>k306 hu a0
   let p5:=nn (fun hu=>k68 p3 hu p4)
   let p6:=fun hu=>k140 hu p5
   let p7:=fun hu=>k144 hu a1
   let p8:=nn (fun hu=>k7 hu p6 p7)
   let p9:=fun hu=>k136 p8 hu
   let p10:=fun hu=>k297 hu a3
   let p11:=nn (fun hu=>k55 p9 hu p10)
   let p12:=fun hu=>k293 p11 hu
   let p13:=fun hu=>k241 hu a2
   let p14:=fun hu=>k124 hu a3
   let p15:=fun hu=>k337 hu p12 p13 p14
   let p16:=fun hu=>k259 hu a1
   let p17:=fun hu=>k334 hu p11 p15 p16
   let p18:=fun hu=>k340 hu p17 p15 p13 p14
   let p19:=nn (fun hu=>k61 p18 hu p0)
   let p20:=fun hu=>k207 hu p19
   let p21:=fun hu=>k268 hu a0
   let p22:=nn (fun hu=>k341 hu p20 p11 p21 p16 a2 p14)
   let p23:=nn (fun hu=>k336 p22 hu p13 p14)
   let p24:=fun hu=>k190 hu a2
   let p25:=fun hu=>k335 p23 hu a0 a1 p24 p10
   let p26:=fun hu=>k319 hu a2
   let p27:=nn (fun hu=>k78 hu p25 p26)
   let p28:=fun hu=>k311 hu p27
   let p29:=fun hu=>k211 hu p23
   let p30:=nn (fun hu=>k26 hu p20 p29)
   let p31:=fun hu=>k200 p30 hu
   let p32:=nn (fun hu=>k46 p31 hu p21)
   let p33:=fun hu=>k261 p32 hu
   let p34:=fun hu=>k203 p30 hu
   let p35:=nn (fun hu=>k57 p34 p17 hu)
   let p36:=fun hu=>k300 p35 hu
   k73 p28 p33 p36
  have k343:c 39 = 0 → c 37 ≠ 2 → c 40 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a0
   let p1:=nn (fun hu=>k73 p0 hu a1)
   let p2:=fun hu=>k261 hu p1
   let p3:=fun hu=>k314 a0 hu
   let p4:=nn (fun hu=>k81 p3 a2 hu)
   let p5:=fun hu=>k265 hu p4
   k46 a3 p2 p5
  have k344:c 28 = 2 → c 12 ≠ 0 → c 5 ≠ 0 → c 40 ≠ 1 → c 20 ≠ 0 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k153 hu a0
   let p1:=nn (fun hu=>k11 a2 hu p0)
   let p2:=fun hu=>k146 p1 hu
   let p3:=fun hu=>k300 a0 hu
   let p4:=fun hu=>k343 hu p3 a3 a4
   let p5:=fun hu=>k319 hu a5
   let p6:=nn (fun hu=>k78 p4 hu p5)
   let p7:=fun hu=>k246 hu p6
   let p8:=fun hu=>k190 hu a5
   let p9:=fun hu=>k333 hu a1 p7 p8
   let p10:=nn (fun hu=>k22 hu p2 p9)
   let p11:=fun hu=>k312 hu p6
   let p12:=nn (fun hu=>k73 hu p11 p3)
   k197 p10 p12
  have k345:c 29 = 1 → c 42 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k302 a0 hu
   let p1:=fun hu=>k342 hu a1 a2 a3
   let p2:=nn (fun hu=>k84 hu p0 p1)
   let p3:=fun hu=>k226 hu p2
   let p4:=fun hu=>k231 hu a3
   let p5:=nn (fun hu=>k32 p3 hu p4)
   let p6:=fun hu=>k134 hu p5
   let p7:=fun hu=>k144 hu a1
   let p8:=nn (fun hu=>k7 hu p6 p7)
   let p9:=fun hu=>k136 p8 hu
   let p10:=fun hu=>k297 hu a3
   let p11:=nn (fun hu=>k55 p9 hu p10)
   let p12:=fun hu=>k293 p11 hu
   let p13:=fun hu=>k241 hu a2
   let p14:=fun hu=>k124 hu a3
   let p15:=fun hu=>k337 hu p12 p13 p14
   let p16:=fun hu=>k259 hu a1
   let p17:=fun hu=>k334 hu p11 p15 p16
   let p18:=fun hu=>k255 hu p11
   let p19:=nn (fun hu=>k43 hu p18 p16)
   let p20:=fun hu=>k212 hu p19
   let p21:=fun hu=>k148 hu p19
   let p22:=fun hu=>k224 p5 hu
   let p23:=fun hu=>k266 hu p2
   let p24:=fun hu=>k344 hu p20 p21 p22 p23 a2
   let p25:=nn (fun hu=>k57 hu p17 p24)
   let p26:=fun hu=>k172 hu p25
   let p27:=nn (fun hu=>k17 p26 hu p15)
   let p28:=fun hu=>k203 hu p25
   let p29:=fun hu=>k207 hu a0
   let p30:=nn (fun hu=>k26 p28 p29 hu)
   let p31:=fun hu=>k211 p30 hu
   k336 p27 p31 p13 p14
  have k346:c 41 = 0 → c 20 ≠ 0 → c 28 ≠ 2 → c 42 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k226 hu a0
   let p1:=fun hu=>k231 hu a5
   let p2:=nn (fun hu=>k32 p0 hu p1)
   let p3:=fun hu=>k134 hu p2
   let p4:=fun hu=>k144 hu a3
   let p5:=nn (fun hu=>k7 hu p3 p4)
   let p6:=fun hu=>k136 p5 hu
   let p7:=fun hu=>k297 hu a5
   let p8:=nn (fun hu=>k55 p6 hu p7)
   let p9:=fun hu=>k293 p8 hu
   let p10:=fun hu=>k241 hu a4
   let p11:=fun hu=>k124 hu a5
   let p12:=fun hu=>k337 hu p9 p10 p11
   let p13:=fun hu=>k259 hu a3
   let p14:=fun hu=>k334 hu p8 p12 p13
   let p15:=nn (fun hu=>k57 hu p14 a2)
   let p16:=fun hu=>k298 p15 hu
   let p17:=fun hu=>k203 hu p15
   let p18:=fun hu=>k301 hu a0
   let p19:=fun hu=>k345 hu a3 a4 a5
   let p20:=nn (fun hu=>k61 p18 p19 hu)
   let p21:=fun hu=>k208 hu p20
   let p22:=nn (fun hu=>k26 p17 hu p21)
   let p23:=fun hu=>k201 p22 hu
   let p24:=nn (fun hu=>k46 a1 p23 hu)
   let p25:=fun hu=>k262 p24 hu
   let p26:=nn (fun hu=>k73 p16 hu p25)
   let p27:=fun hu=>k224 p2 hu
   let p28:=fun hu=>k343 hu p25 p27 a1
   let p29:=fun hu=>k319 hu a4
   let p30:=nn (fun hu=>k78 p28 hu p29)
   k312 p26 p30
  have k347:c 20 ≠ 0 → c 28 ≠ 2 → c 42 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k345 hu a2 a3 a4
   let p1:=fun hu=>k346 hu a0 a1 a2 a3 a4
   let p2:=fun hu=>k342 hu a2 a3 a4
   let p3:=nn (fun hu=>k84 p1 hu p2)
   let p4:=fun hu=>k227 hu p3
   let p5:=fun hu=>k231 hu a4
   let p6:=nn (fun hu=>k32 hu p4 p5)
   let p7:=fun hu=>k223 p6 hu
   let p8:=fun hu=>k267 hu p3
   let p9:=nn (fun hu=>k46 a0 p8 hu)
   let p10:=fun hu=>k265 p9 hu
   let p11:=nn (fun hu=>k81 p7 hu p10)
   let p12:=fun hu=>k315 hu p11
   let p13:=fun hu=>k319 hu a3
   let p14:=nn (fun hu=>k78 hu p12 p13)
   let p15:=fun hu=>k311 hu p14
   let p16:=fun hu=>k262 p9 hu
   let p17:=nn (fun hu=>k73 p15 hu p16)
   let p18:=fun hu=>k299 hu p17
   let p19:=nn (fun hu=>k57 hu p18 a1)
   let p20:=fun hu=>k203 hu p19
   let p21:=fun hu=>k202 hu p9
   let p22:=nn (fun hu=>k26 p20 hu p21)
   let p23:=fun hu=>k210 p22 hu
   let p24:=fun hu=>k172 hu p19
   let p25:=fun hu=>k133 hu p6
   let p26:=fun hu=>k144 hu a2
   let p27:=nn (fun hu=>k7 p25 hu p26)
   let p28:=fun hu=>k137 p27 hu
   let p29:=fun hu=>k297 hu a4
   let p30:=nn (fun hu=>k55 hu p28 p29)
   let p31:=fun hu=>k292 p30 hu
   let p32:=fun hu=>k151 hu p19
   let p33:=fun hu=>k254 hu p30
   let p34:=fun hu=>k259 hu a2
   let p35:=nn (fun hu=>k43 p33 hu p34)
   let p36:=fun hu=>k149 hu p35
   let p37:=nn (fun hu=>k11 p32 p36 hu)
   let p38:=fun hu=>k156 p37 hu
   let p39:=nn (fun hu=>k64 p31 hu p38)
   let p40:=fun hu=>k176 hu p39
   let p41:=nn (fun hu=>k17 p24 p40 hu)
   let p42:=fun hu=>k180 p41 hu
   let p43:=nn (fun hu=>k76 hu p23 p42)
   let p44:=fun hu=>k251 hu p43
   let p45:=fun hu=>k322 hu
   let p46:=nn (fun hu=>k42 p44 p45 hu)
   let p47:=fun hu=>k249 p46 hu
   let p48:=nn (fun hu=>k61 hu p0 p47)
   let p49:=fun hu=>k285 hu p48
   let p50:=fun hu=>k339 hu p47
   let p51:=nn (fun hu=>k52 p49 p50 hu)
   let p52:=fun hu=>k112 hu a2
   let p53:=fun hu=>k332 hu p50 p52
   let p54:=fun hu=>k305 hu p3
   let p55:=nn (fun hu=>k68 p53 p54 hu)
   k289 p51 p55
  have k348:c 29 ≠ 2 → c 32 ≠ 1 → c 29 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 hu a0
   let p1:=fun hu=>k332 hu p0 a3
   let p2:=nn (fun hu=>k61 hu a2 a0)
   let p3:=fun hu=>k285 hu p2
   let p4:=nn (fun hu=>k52 p3 p0 hu)
   let p5:=fun hu=>k289 p4 hu
   k68 p1 a1 p5
  have k349:c 28 ≠ 2 → c 42 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k347 hu a0 a1 a2 a3)
   let p1:=fun hu=>k200 hu p0
   let p2:=fun hu=>k266 p0 hu
   let p3:=fun hu=>k342 hu a1 a2 a3
   let p4:=nn (fun hu=>k84 p2 hu p3)
   let p5:=fun hu=>k305 hu p4
   let p6:=fun hu=>k345 hu a1 a2 a3
   let p7:=fun hu=>k112 hu a1
   let p8:=nn (fun hu=>k348 hu p5 p6 p7)
   let p9:=fun hu=>k208 hu p8
   let p10:=nn (fun hu=>k26 p1 hu p9)
   let p11:=fun hu=>k204 p10 hu
   let p12:=nn (fun hu=>k57 hu p11 a0)
   let p13:=fun hu=>k151 hu p12
   let p14:=fun hu=>k227 hu p4
   let p15:=fun hu=>k231 hu a3
   let p16:=nn (fun hu=>k32 hu p14 p15)
   let p17:=fun hu=>k133 hu p16
   let p18:=fun hu=>k144 hu a1
   let p19:=nn (fun hu=>k7 p17 hu p18)
   let p20:=fun hu=>k137 p19 hu
   let p21:=fun hu=>k297 hu a3
   let p22:=nn (fun hu=>k55 hu p20 p21)
   let p23:=fun hu=>k254 hu p22
   let p24:=fun hu=>k259 hu a1
   let p25:=nn (fun hu=>k43 p23 hu p24)
   let p26:=fun hu=>k149 hu p25
   let p27:=nn (fun hu=>k11 p13 p26 hu)
   let p28:=fun hu=>k292 p22 hu
   let p29:=fun hu=>k172 hu p12
   let p30:=fun hu=>k322 hu
   let p31:=fun hu=>k249 hu p8
   let p32:=nn (fun hu=>k42 hu p30 p31)
   let p33:=fun hu=>k251 p32 hu
   let p34:=fun hu=>k210 p10 hu
   let p35:=nn (fun hu=>k76 p33 p34 hu)
   let p36:=fun hu=>k180 hu p35
   let p37:=nn (fun hu=>k17 p29 hu p36)
   let p38:=fun hu=>k176 p37 hu
   let p39:=nn (fun hu=>k64 p28 p38 hu)
   k156 p27 p39
  have k350:c 37 = 1 → c 10 ≠ 0 → c 12 ≠ 1 → c 21 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k198 hu a0
   let p2:=nn (fun hu=>k22 a1 p1 hu)
   let p3:=fun hu=>k193 p2 hu
   let p4:=nn (fun hu=>k29 hu a2 p3)
   let p5:=fun hu=>k215 p4 hu
   let p6:=nn (fun hu=>k48 p5 hu a3)
   let p7:=fun hu=>k271 p6 hu
   let p8:=fun hu=>k93 hu p4
   let p9:=fun hu=>k312 a0 hu
   let p10:=nn (fun hu=>k78 hu p9 a4)
   let p11:=fun hu=>k245 hu p10
   let p12:=fun hu=>k196 p2 hu
   let p13:=nn (fun hu=>k40 p11 hu p12)
   let p14:=fun hu=>k97 hu p13
   let p15:=nn (fun hu=>k2 p8 p14 hu)
   let p16:=fun hu=>k102 p15 hu
   k70 p0 p7 p16
  have k351:c 41 = 1 → c 37 ≠ 2 → c 5 ≠ 2 → c 21 ≠ 2 → c 19 ≠ 2 → c 4 ≠ 2 → c 39 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k227 hu a0
   let p1:=fun hu=>k231 hu a7
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k223 p2 hu
   let p4:=fun hu=>k133 hu p2
   let p5:=nn (fun hu=>k7 p4 hu a5)
   let p6:=fun hu=>k137 p5 hu
   let p7:=fun hu=>k297 hu a7
   let p8:=nn (fun hu=>k55 hu p6 p7)
   let p9:=fun hu=>k254 hu p8
   let p10:=nn (fun hu=>k43 p9 hu a4)
   let p11:=fun hu=>k149 hu p10
   let p12:=nn (fun hu=>k11 hu p11 a2)
   let p13:=fun hu=>k145 p12 hu
   let p14:=fun hu=>k213 hu p10
   let p15:=fun hu=>k350 hu p13 p14 a3 a6
   let p16:=nn (fun hu=>k73 hu p15 a1)
   let p17:=fun hu=>k311 p16 hu
   let p18:=nn (fun hu=>k78 p17 hu a6)
   let p19:=fun hu=>k315 p18 hu
   let p20:=fun hu=>k260 hu p16
   let p21:=fun hu=>k267 hu a0
   let p22:=nn (fun hu=>k46 p20 p21 hu)
   let p23:=fun hu=>k265 p22 hu
   k81 p3 p19 p23
  have k352:c 42 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k349 hu a0 a1 a2)
   let p1:=fun hu=>k300 p0 hu
   let p2:=fun hu=>k153 hu p0
   let p3:=fun hu=>k275 hu a0
   let p4:=fun hu=>k259 hu a0
   let p5:=fun hu=>k144 hu a0
   let p6:=fun hu=>k319 hu a1
   let p7:=fun hu=>k351 hu p1 p2 p3 p4 p5 p6 a2
   let p8:=fun hu=>k342 hu a0 a1 a2
   let p9:=nn (fun hu=>k84 hu p7 p8)
   let p10:=fun hu=>k226 hu p9
   let p11:=fun hu=>k231 hu a2
   let p12:=nn (fun hu=>k32 p10 hu p11)
   let p13:=fun hu=>k134 hu p12
   let p14:=nn (fun hu=>k7 hu p13 p5)
   let p15:=fun hu=>k136 p14 hu
   let p16:=fun hu=>k297 hu a2
   let p17:=nn (fun hu=>k55 p15 hu p16)
   let p18:=fun hu=>k255 hu p17
   let p19:=nn (fun hu=>k43 hu p18 p4)
   let p20:=fun hu=>k212 hu p19
   let p21:=fun hu=>k148 hu p19
   let p22:=fun hu=>k224 p12 hu
   let p23:=fun hu=>k266 hu p9
   k344 p0 p20 p21 p22 p23 a1
  have k353:c 14 = 1 → c 20 ≠ 0 → c 28 = 2 → c 41 ≠ 1 → c 21 ≠ 2 → c 5 ≠ 0 → c 42 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=nn (fun hu=>k344 a2 hu a5 p0 a1 a7)
   let p2:=fun hu=>k215 p1 hu
   let p3:=nn (fun hu=>k48 p2 hu a4)
   let p4:=fun hu=>k274 p3 hu
   let p5:=nn (fun hu=>k87 hu p4 a6)
   let p6:=fun hu=>k110 hu p5
   let p7:=fun hu=>k325 hu
   let p8:=fun hu=>k269 p3 hu
   let p9:=nn (fun hu=>k67 p7 p8 hu)
   let p10:=fun hu=>k106 hu p9
   let p11:=nn (fun hu=>k3 p6 hu p10)
   let p12:=fun hu=>k108 p11 hu
   let p13:=fun hu=>k142 hu p5
   let p14:=fun hu=>k134 hu a0
   let p15:=nn (fun hu=>k7 p13 p14 hu)
   let p16:=fun hu=>k141 p15 hu
   let p17:=nn (fun hu=>k68 hu p12 p16)
   let p18:=nn (fun hu=>k332 p17 hu p10)
   let p19:=nn (fun hu=>k339 p18 hu)
   let p20:=fun hu=>k304 p17 hu
   let p21:=nn (fun hu=>k84 p20 a3 hu)
   k303 p19 p21
  have k354:c 20 ≠ 0 → c 28 = 2 → c 41 ≠ 1 → c 21 ≠ 2 → c 5 ≠ 0 → c 42 ≠ 2 → c 45 = 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k353 hu a0 a1 a2 a3 a4 a5 a6
   let p1:=nn (fun hu=>k32 hu p0 a7)
   let p2:=fun hu=>k226 p1 hu
   let p3:=nn (fun hu=>k84 p2 a2 hu)
   let p4:=fun hu=>k268 hu p3
   let p5:=nn (fun hu=>k46 a0 hu p4)
   let p6:=fun hu=>k264 p5 hu
   let p7:=nn (fun hu=>k344 a1 hu a4 p6 a0 a6)
   let p8:=fun hu=>k215 p7 hu
   let p9:=nn (fun hu=>k48 p8 hu a3)
   let p10:=fun hu=>k274 p9 hu
   let p11:=nn (fun hu=>k87 hu p10 a5)
   let p12:=fun hu=>k110 hu p11
   let p13:=fun hu=>k325 hu
   let p14:=fun hu=>k269 p9 hu
   let p15:=nn (fun hu=>k67 p13 p14 hu)
   let p16:=fun hu=>k106 hu p15
   let p17:=nn (fun hu=>k3 p12 hu p16)
   let p18:=fun hu=>k303 hu p3
   let p19:=fun hu=>k339 hu p18
   let p20:=fun hu=>k332 hu p19 p16
   let p21:=fun hu=>k306 hu p3
   let p22:=nn (fun hu=>k68 p20 hu p21)
   k108 p17 p22
  have k355:c 28 = 2 → c 41 ≠ 1 → c 21 ≠ 2 → c 5 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k60 hu a0
   let p1:=fun hu=>k174 hu a0
   let p2:=fun hu=>k241 hu a4
   let p3:=fun hu=>k124 hu a5
   let p4:=fun hu=>k340 hu p0 p1 p2 p3
   let p5:=fun hu=>k352 hu a4 a5
   let p6:=fun hu=>k231 hu a5
   let p7:=nn (fun hu=>k354 hu a0 a1 a2 a3 p5 a4 p6)
   let p8:=fun hu=>k200 hu p7
   let p9:=fun hu=>k205 hu a0
   let p10:=nn (fun hu=>k26 p8 hu p9)
   let p11:=fun hu=>k207 p10 hu
   let p12:=fun hu=>k266 p7 hu
   let p13:=nn (fun hu=>k84 p12 a1 hu)
   let p14:=fun hu=>k303 hu p13
   k61 p4 p11 p14
  have k356:c 30 = 1 → c 19 ≠ 1 → c 5 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 hu a0
   let p1:=nn (fun hu=>k55 hu p0 a3)
   let p2:=fun hu=>k254 hu p1
   let p3:=fun hu=>k155 hu a0
   let p4:=nn (fun hu=>k11 a2 p3 hu)
   let p5:=fun hu=>k150 p4 hu
   k43 p2 a1 p5
  have k357:c 20 = 0 → c 28 ≠ 2 → c 41 ≠ 1 → c 37 ≠ 2 → c 8 ≠ 2 → c 15 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k260 a0 hu
   let p1:=nn (fun hu=>k73 p0 hu a3)
   let p2:=fun hu=>k299 hu p1
   let p3:=nn (fun hu=>k57 hu p2 a1)
   let p4:=fun hu=>k172 hu p3
   let p5:=nn (fun hu=>k17 p4 hu a4)
   let p6:=fun hu=>k200 hu a0
   let p7:=fun hu=>k340 hu p2 a4 a5 a6
   let p8:=fun hu=>k266 a0 hu
   let p9:=nn (fun hu=>k84 p8 a2 hu)
   let p10:=fun hu=>k303 hu p9
   let p11:=nn (fun hu=>k61 p7 hu p10)
   let p12:=fun hu=>k207 hu p11
   let p13:=nn (fun hu=>k26 p6 p12 hu)
   let p14:=fun hu=>k211 p13 hu
   k336 p5 p14 a5 a6
  have k358:c 28 = 1 → c 8 ≠ 2 → c 30 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k173 hu a0
   let p1:=nn (fun hu=>k17 hu p0 a1)
   let p2:=fun hu=>k175 p1 hu
   let p3:=fun hu=>k152 hu a0
   let p4:=nn (fun hu=>k11 a3 p3 hu)
   let p5:=fun hu=>k156 p4 hu
   k64 p2 a2 p5
  have k359:c 41 ≠ 1 → c 21 ≠ 2 → c 37 ≠ 2 → c 30 ≠ 1 → c 5 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k355 hu a0 a1 a4 a5 a6
   let p1:=fun hu=>k241 hu a5
   let p2:=fun hu=>k124 hu a6
   let p3:=fun hu=>k337 hu a3 p1 p2
   let p4:=fun hu=>k357 hu p0 a0 a2 p3 p1 p2
   let p5:=fun hu=>k358 hu p3 a3 a4
   let p6:=nn (fun hu=>k57 hu p5 p0)
   let p7:=fun hu=>k298 p6 hu
   let p8:=nn (fun hu=>k73 p7 hu a2)
   let p9:=fun hu=>k261 hu p8
   let p10:=nn (fun hu=>k46 p4 p9 hu)
   let p11:=fun hu=>k268 p10 hu
   let p12:=nn (fun hu=>k84 hu a0 p11)
   let p13:=fun hu=>k226 hu p12
   let p14:=fun hu=>k312 p8 hu
   let p15:=fun hu=>k319 hu a5
   let p16:=nn (fun hu=>k78 hu p14 p15)
   let p17:=nn (fun hu=>k343 p16 a2 hu p4)
   let p18:=fun hu=>k224 hu p17
   let p19:=fun hu=>k231 hu a6
   k32 p13 p18 p19
  have k360:c 19 = 0 → c 25 ≠ 2 → c 4 ≠ 0 → c 32 ≠ 1 → c 42 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k320 hu
   let p1:=fun hu=>k254 a0 hu
   let p2:=nn (fun hu=>k55 p1 hu a5)
   let p3:=fun hu=>k137 hu p2
   let p4:=nn (fun hu=>k7 a2 p3 hu)
   let p5:=fun hu=>k141 p4 hu
   let p6:=nn (fun hu=>k68 hu a3 p5)
   let p7:=fun hu=>k288 hu p6
   let p8:=nn (fun hu=>k52 p7 hu a1)
   let p9:=fun hu=>k158 hu p8
   let p10:=fun hu=>k107 hu p6
   let p11:=fun hu=>k257 a0 hu
   let p12:=nn (fun hu=>k87 p11 hu a4)
   let p13:=fun hu=>k111 hu p12
   let p14:=nn (fun hu=>k3 p10 p13 hu)
   let p15:=fun hu=>k104 p14 hu
   k15 p0 p9 p15
  have k361:c 12 ≠ 1 → c 37 = 1 → c 12 ≠ 2 → c 21 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k29 hu a0 a2)
   let p1:=fun hu=>k191 hu p0
   k350 a1 p1 a0 a3 a4
  have k362:c 42 = 1 → c 25 ≠ 2 → c 4 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k320 hu
   let p1:=fun hu=>k143 hu a0
   let p2:=nn (fun hu=>k7 a2 p1 hu)
   let p3:=fun hu=>k141 p2 hu
   let p4:=nn (fun hu=>k68 hu a3 p3)
   let p5:=fun hu=>k288 hu p4
   let p6:=nn (fun hu=>k52 p5 hu a1)
   let p7:=fun hu=>k158 hu p6
   let p8:=fun hu=>k107 hu p4
   let p9:=fun hu=>k111 hu a0
   let p10:=nn (fun hu=>k3 p8 p9 hu)
   let p11:=fun hu=>k104 p10 hu
   k15 p0 p7 p11
  have k363:c 21 ≠ 2 → c 37 ≠ 2 → c 19 ≠ 1 → c 5 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k297 hu a5
   let p1:=fun hu=>k356 hu a2 a3 p0
   let p2:=nn (fun hu=>k359 hu a0 a1 p1 a3 a4 a5)
   let p3:=fun hu=>k227 hu p2
   let p4:=fun hu=>k231 hu a5
   let p5:=nn (fun hu=>k32 hu p3 p4)
   let p6:=fun hu=>k223 p5 hu
   let p7:=fun hu=>k241 hu a4
   let p8:=fun hu=>k124 hu a5
   let p9:=fun hu=>k337 hu p1 p7 p8
   let p10:=fun hu=>k358 hu p9 p1 a3
   let p11:=fun hu=>k340 hu p10 p9 p7 p8
   let p12:=fun hu=>k302 hu p2
   let p13:=nn (fun hu=>k61 p11 p12 hu)
   let p14:=fun hu=>k287 hu p13
   let p15:=fun hu=>k133 hu p5
   let p16:=fun hu=>k305 hu p2
   let p17:=fun hu=>k362 hu p14 p15 p16
   let p18:=fun hu=>k352 hu a4 a5
   let p19:=nn (fun hu=>k87 hu p17 p18)
   let p20:=fun hu=>k273 hu p19
   let p21:=nn (fun hu=>k48 p20 hu a0)
   let p22:=fun hu=>k216 hu p21
   let p23:=fun hu=>k360 hu p14 p15 p16 p18 p0
   let p24:=nn (fun hu=>k43 p23 a2 hu)
   let p25:=fun hu=>k214 hu p24
   let p26:=fun hu=>k319 hu a4
   let p27:=fun hu=>k361 p22 hu p25 a0 p26
   let p28:=nn (fun hu=>k73 hu p27 a1)
   let p29:=fun hu=>k311 p28 hu
   let p30:=nn (fun hu=>k78 p29 hu p26)
   let p31:=fun hu=>k315 p30 hu
   let p32:=fun hu=>k260 hu p28
   let p33:=fun hu=>k267 hu p2
   let p34:=nn (fun hu=>k46 p32 p33 hu)
   let p35:=fun hu=>k265 p34 hu
   k81 p6 p31 p35
  have k364:c 41 = 1 → c 1 ≠ 1 → c 29 ≠ 0 → c 42 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k305 hu a0
   let p1:=fun hu=>k302 hu a0
   let p2:=nn (fun hu=>k61 a2 p1 hu)
   let p3:=fun hu=>k287 hu p2
   let p4:=fun hu=>k227 hu a0
   let p5:=nn (fun hu=>k32 hu p4 a4)
   let p6:=fun hu=>k133 hu p5
   let p7:=fun hu=>k362 hu p3 p6 p0
   let p8:=nn (fun hu=>k87 hu p7 a3)
   let p9:=fun hu=>k110 hu p8
   let p10:=nn (fun hu=>k3 p9 a1 hu)
   let p11:=fun hu=>k109 p10 hu
   let p12:=nn (fun hu=>k68 hu p0 p11)
   let p13:=fun hu=>k288 hu p12
   let p14:=fun hu=>k320 hu
   let p15:=fun hu=>k104 p10 hu
   let p16:=nn (fun hu=>k15 p14 hu p15)
   let p17:=fun hu=>k158 p16 hu
   k52 p13 p17 p3
  have k365:c 37 = 0 → c 10 ≠ 1 → c 20 ≠ 2 → c 0 ≠ 1 → c 28 ≠ 1 → c 5 ≠ 0 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k323 hu
   let p1:=fun hu=>k311 a0 hu
   let p2:=fun hu=>k319 hu a6
   let p3:=nn (fun hu=>k78 p1 hu p2)
   let p4:=fun hu=>k246 hu p3
   let p5:=fun hu=>k197 hu a0
   let p6:=nn (fun hu=>k22 p5 a1 hu)
   let p7:=fun hu=>k196 p6 hu
   let p8:=nn (fun hu=>k40 hu p4 p7)
   let p9:=fun hu=>k181 hu p8
   let p10:=fun hu=>k190 hu a6
   let p11:=nn (fun hu=>k20 p9 hu p10)
   let p12:=fun hu=>k184 p11 hu
   let p13:=nn (fun hu=>k333 p6 hu p4 p10)
   let p14:=fun hu=>k93 hu p13
   let p15:=nn (fun hu=>k2 p14 a3 hu)
   let p16:=fun hu=>k100 p15 hu
   k50 p0 p12 p16
  have k366:c 20 = 0 → c 11 ≠ 1 → c 41 ≠ 1 → c 37 ≠ 2 → c 8 ≠ 2 → c 15 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k26 p0 a1 hu)
   let p2:=nn (fun hu=>k357 a0 hu a2 a3 a4 a5 a6)
   k205 p1 p2
  have k367:c 41 = 2 → c 41 ≠ 1 → c 0 ≠ 1 → c 37 ≠ 2 → c 30 ≠ 1 → c 5 ≠ 0 → c 45 = 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k241 hu a6
   let p1:=fun hu=>k337 hu a4 p0 a7
   let p2:=fun hu=>k358 hu p1 a4 a5
   let p3:=fun hu=>k340 hu p2 p1 p0 a7
   let p4:=fun hu=>k303 hu a0
   let p5:=nn (fun hu=>k61 p3 hu p4)
   let p6:=fun hu=>k207 hu p5
   let p7:=fun hu=>k366 hu p6 a1 a3 p1 p0 a7
   let p8:=fun hu=>k268 hu a0
   let p9:=nn (fun hu=>k46 p7 hu p8)
   let p10:=fun hu=>k261 p9 hu
   let p11:=nn (fun hu=>k73 hu p10 a3)
   let p12:=nn (fun hu=>k365 p11 hu p8 a2 p2 a5 a6)
   let p13:=fun hu=>k146 hu p12
   let p14:=fun hu=>k298 hu p11
   let p15:=nn (fun hu=>k57 p14 p2 hu)
   let p16:=fun hu=>k153 hu p15
   k11 a5 p13 p16
  have k368:c 37 ≠ 2 → c 19 ≠ 1 → c 5 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k325 hu
   let p1:=nn (fun hu=>k363 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k270 p1 hu
   let p3:=nn (fun hu=>k67 p0 hu p2)
   let p4:=fun hu=>k105 hu p3
   let p5:=fun hu=>k297 hu a4
   let p6:=fun hu=>k356 hu a1 a2 p5
   let p7:=fun hu=>k241 hu a3
   let p8:=fun hu=>k124 hu a4
   let p9:=fun hu=>k337 hu p6 p7 p8
   let p10:=fun hu=>k358 hu p9 p6 a2
   let p11:=fun hu=>k340 hu p10 p9 p7 p8
   let p12:=fun hu=>k352 hu a3 a4
   let p13:=fun hu=>k231 hu a4
   let p14:=fun hu=>k364 hu p4 p11 p12 p13
   let p15:=fun hu=>k327 hu
   let p16:=fun hu=>k272 p1 hu
   let p17:=nn (fun hu=>k70 p15 hu p16)
   let p18:=fun hu=>k101 hu p17
   let p19:=fun hu=>k367 hu p14 p18 a0 p6 a2 a3 p8
   let p20:=nn (fun hu=>k84 hu p14 p19)
   let p21:=fun hu=>k226 hu p20
   let p22:=nn (fun hu=>k32 p21 hu p13)
   let p23:=fun hu=>k224 p22 hu
   let p24:=fun hu=>k266 hu p20
   let p25:=fun hu=>k343 hu a0 p23 p24
   let p26:=fun hu=>k319 hu a3
   let p27:=nn (fun hu=>k78 p25 hu p26)
   let p28:=fun hu=>k246 hu p27
   let p29:=fun hu=>k312 hu p27
   let p30:=nn (fun hu=>k73 hu p29 a0)
   let p31:=fun hu=>k298 hu p30
   let p32:=nn (fun hu=>k57 p31 p10 hu)
   let p33:=nn (fun hu=>k344 p32 hu a2 p23 p24 a3)
   let p34:=fun hu=>k93 hu p33
   let p35:=nn (fun hu=>k2 p34 p18 hu)
   let p36:=fun hu=>k98 p35 hu
   let p37:=nn (fun hu=>k40 hu p28 p36)
   let p38:=fun hu=>k181 hu p37
   let p39:=fun hu=>k323 hu
   let p40:=fun hu=>k100 p35 hu
   let p41:=nn (fun hu=>k50 p39 hu p40)
   let p42:=fun hu=>k184 hu p41
   let p43:=fun hu=>k190 hu a3
   k20 p38 p42 p43
  have k369:c 19 ≠ 1 → c 5 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k297 hu a3
   let p1:=fun hu=>k356 hu a0 a1 p0
   let p2:=fun hu=>k241 hu a2
   let p3:=fun hu=>k124 hu a3
   let p4:=fun hu=>k337 hu p1 p2 p3
   let p5:=fun hu=>k358 hu p4 p1 a1
   let p6:=fun hu=>k340 hu p5 p4 p2 p3
   let p7:=nn (fun hu=>k368 hu a0 a1 a2 a3)
   let p8:=fun hu=>k300 hu p7
   let p9:=nn (fun hu=>k57 hu p5 p8)
   let p10:=fun hu=>k203 hu p9
   let p11:=fun hu=>k172 hu p9
   let p12:=nn (fun hu=>k17 p11 hu p4)
   let p13:=nn (fun hu=>k336 p12 hu p2 p3)
   let p14:=fun hu=>k211 hu p13
   let p15:=nn (fun hu=>k26 p10 hu p14)
   let p16:=fun hu=>k207 p15 hu
   let p17:=nn (fun hu=>k61 p6 p16 hu)
   let p18:=fun hu=>k287 hu p17
   let p19:=fun hu=>k201 p15 hu
   let p20:=fun hu=>k262 hu p7
   let p21:=nn (fun hu=>k46 hu p19 p20)
   let p22:=fun hu=>k266 p21 hu
   let p23:=fun hu=>k303 p17 hu
   let p24:=nn (fun hu=>k84 p22 hu p23)
   let p25:=fun hu=>k227 hu p24
   let p26:=fun hu=>k231 hu a3
   let p27:=nn (fun hu=>k32 hu p25 p26)
   let p28:=fun hu=>k133 hu p27
   let p29:=fun hu=>k305 hu p24
   let p30:=fun hu=>k352 hu a2 a3
   let p31:=fun hu=>k360 hu p18 p28 p29 p30 p0
   let p32:=nn (fun hu=>k43 p31 a0 hu)
   let p33:=fun hu=>k150 hu p32
   let p34:=nn (fun hu=>k11 a1 hu p33)
   let p35:=fun hu=>k146 p34 hu
   let p36:=fun hu=>k199 hu p7
   let p37:=nn (fun hu=>k22 hu p35 p36)
   let p38:=nn (fun hu=>k364 p24 hu p6 p30 p26)
   let p39:=fun hu=>k111 p38 hu
   let p40:=nn (fun hu=>k87 hu p39 p30)
   let p41:=fun hu=>k273 hu p40
   let p42:=fun hu=>k325 hu
   let p43:=fun hu=>k105 p38 hu
   let p44:=nn (fun hu=>k67 p42 p43 hu)
   let p45:=fun hu=>k270 hu p44
   let p46:=nn (fun hu=>k48 p41 hu p45)
   let p47:=fun hu=>k216 hu p46
   let p48:=fun hu=>k214 hu p32
   let p49:=nn (fun hu=>k29 hu p47 p48)
   k191 p37 p49
  have k370:c 29 = 2 → c 11 ≠ 0 → c 8 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k208 hu a0
   let p1:=nn (fun hu=>k26 a1 hu p0)
   let p2:=fun hu=>k204 p1 hu
   let p3:=nn (fun hu=>k57 hu p2 a3)
   let p4:=fun hu=>k172 hu p3
   let p5:=fun hu=>k322 hu
   let p6:=fun hu=>k249 hu a0
   let p7:=nn (fun hu=>k42 hu p5 p6)
   let p8:=fun hu=>k251 p7 hu
   let p9:=fun hu=>k210 p1 hu
   let p10:=nn (fun hu=>k76 p8 p9 hu)
   let p11:=fun hu=>k180 hu p10
   k17 p4 a2 p11
  have k371:c 21 = 2 → c 10 ≠ 2 → c 12 ≠ 1 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k29 hu a2 p0)
   let p2:=fun hu=>k191 hu p1
   let p3:=nn (fun hu=>k22 p2 hu a1)
   let p4:=fun hu=>k195 p3 hu
   let p5:=fun hu=>k93 hu p1
   let p6:=fun hu=>k327 hu
   let p7:=fun hu=>k272 a0 hu
   let p8:=nn (fun hu=>k70 p6 hu p7)
   let p9:=fun hu=>k101 hu p8
   let p10:=nn (fun hu=>k2 p5 p9 hu)
   let p11:=fun hu=>k98 p10 hu
   let p12:=nn (fun hu=>k40 hu p4 p11)
   let p13:=fun hu=>k181 hu p12
   let p14:=fun hu=>k323 hu
   let p15:=fun hu=>k100 p10 hu
   let p16:=nn (fun hu=>k50 p14 hu p15)
   let p17:=fun hu=>k184 hu p16
   k20 p13 p17 a3
  have k372:c 20 = 0 → c 32 ≠ 1 → c 1 ≠ 2 → c 8 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k200 hu a0
   let p1:=fun hu=>k370 hu p0 a3 a4
   let p2:=fun hu=>k339 hu p1
   let p3:=fun hu=>k332 hu p2 a2
   let p4:=nn (fun hu=>k68 p3 a1 hu)
   let p5:=fun hu=>k266 a0 hu
   let p6:=nn (fun hu=>k348 p1 a1 hu a2)
   let p7:=fun hu=>k302 p6 hu
   let p8:=nn (fun hu=>k84 p5 p7 hu)
   k306 p4 p8
  have k373:c 32 = 2 → c 41 ≠ 1 → c 4 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 a0 hu
   let p1:=nn (fun hu=>k84 hu a1 p0)
   let p2:=fun hu=>k226 hu p1
   let p3:=fun hu=>k141 hu a0
   let p4:=nn (fun hu=>k7 a2 hu p3)
   let p5:=fun hu=>k134 p4 hu
   k32 p2 p5 a3
  have k374:c 41 ≠ 1 → c 32 ≠ 1 → c 1 ≠ 2 → c 4 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k373 hu a0 a3 a4
   let p1:=nn (fun hu=>k68 hu a1 p0)
   let p2:=nn (fun hu=>k332 p1 hu a2)
   let p3:=nn (fun hu=>k339 p2 hu)
   let p4:=fun hu=>k304 p1 hu
   let p5:=nn (fun hu=>k84 p4 a0 hu)
   k303 p3 p5
  have k375:c 5 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k369 hu a0 a1 a2)
   let p1:=fun hu=>k258 p0 hu
   let p2:=fun hu=>k352 hu a1 a2
   let p3:=nn (fun hu=>k87 hu p1 p2)
   let p4:=fun hu=>k110 hu p3
   let p5:=fun hu=>k325 hu
   let p6:=fun hu=>k273 hu p3
   let p7:=fun hu=>k149 hu p0
   let p8:=nn (fun hu=>k11 a0 p7 hu)
   let p9:=fun hu=>k147 p8 hu
   let p10:=fun hu=>k213 hu p0
   let p11:=fun hu=>k190 hu a1
   let p12:=fun hu=>k371 hu p9 p10 p11
   let p13:=nn (fun hu=>k48 p6 hu p12)
   let p14:=fun hu=>k269 p13 hu
   let p15:=nn (fun hu=>k67 p5 p14 hu)
   let p16:=fun hu=>k106 hu p15
   let p17:=nn (fun hu=>k3 p4 hu p16)
   let p18:=fun hu=>k108 p17 hu
   let p19:=fun hu=>k255 p0 hu
   let p20:=fun hu=>k297 hu a2
   let p21:=nn (fun hu=>k55 hu p19 p20)
   let p22:=fun hu=>k136 hu p21
   let p23:=fun hu=>k231 hu a2
   let p24:=nn (fun hu=>k374 hu p18 p16 p22 p23)
   let p25:=fun hu=>k302 hu p24
   let p26:=nn (fun hu=>k348 hu p18 p25 p16)
   let p27:=fun hu=>k292 p21 hu
   let p28:=fun hu=>k156 p8 hu
   let p29:=nn (fun hu=>k64 p27 hu p28)
   let p30:=fun hu=>k176 hu p29
   let p31:=fun hu=>k153 p8 hu
   let p32:=nn (fun hu=>k370 p26 hu p30 p31)
   let p33:=fun hu=>k203 p32 hu
   let p34:=nn (fun hu=>k57 p33 hu p31)
   let p35:=fun hu=>k299 p34 hu
   let p36:=fun hu=>k372 hu p18 p16 p30 p31
   let p37:=fun hu=>k267 hu p24
   let p38:=nn (fun hu=>k46 p36 p37 hu)
   let p39:=fun hu=>k262 p38 hu
   let p40:=nn (fun hu=>k73 hu p35 p39)
   let p41:=fun hu=>k227 hu p24
   let p42:=nn (fun hu=>k32 hu p41 p23)
   let p43:=fun hu=>k223 p42 hu
   let p44:=fun hu=>k265 p38 hu
   let p45:=nn (fun hu=>k81 p43 hu p44)
   let p46:=fun hu=>k315 hu p45
   let p47:=fun hu=>k319 hu a1
   let p48:=nn (fun hu=>k78 hu p46 p47)
   k311 p40 p48
  have k376:c 20 = 2 → c 37 ≠ 1 → c 40 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 a0 hu
   let p1:=nn (fun hu=>k73 hu a1 p0)
   let p2:=fun hu=>k311 p1 hu
   let p3:=fun hu=>k265 a0 hu
   let p4:=nn (fun hu=>k81 a2 hu p3)
   let p5:=fun hu=>k315 hu p4
   k78 p2 p5 a3
  have k377:c 29 = 2 → c 41 = 1 → c 28 ≠ 0 → c 10 ≠ 0 → c 42 ≠ 2 → c 39 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k267 hu a1
   let p1:=fun hu=>k63 hu a0
   let p2:=nn (fun hu=>k364 a1 hu p1 a4 a6)
   let p3:=fun hu=>k111 p2 hu
   let p4:=nn (fun hu=>k87 hu p3 a4)
   let p5:=fun hu=>k273 hu p4
   let p6:=fun hu=>k325 hu
   let p7:=fun hu=>k105 p2 hu
   let p8:=nn (fun hu=>k67 p6 p7 hu)
   let p9:=fun hu=>k270 hu p8
   let p10:=nn (fun hu=>k48 p5 hu p9)
   let p11:=fun hu=>k216 hu p10
   let p12:=fun hu=>k350 hu a3 p11 p9 a5
   let p13:=fun hu=>k227 hu a1
   let p14:=nn (fun hu=>k32 hu p13 a6)
   let p15:=fun hu=>k223 p14 hu
   let p16:=fun hu=>k376 hu p12 p15 a5
   let p17:=nn (fun hu=>k46 hu p0 p16)
   let p18:=fun hu=>k200 hu p17
   let p19:=fun hu=>k208 hu a0
   let p20:=nn (fun hu=>k26 p18 hu p19)
   let p21:=fun hu=>k204 p20 hu
   let p22:=fun hu=>k260 p17 hu
   let p23:=nn (fun hu=>k73 p22 p12 hu)
   let p24:=fun hu=>k300 hu p23
   k57 a2 p21 p24
  have k378:c 28 ≠ 1 → c 29 = 0 → c 28 ≠ 0 → c 15 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k57 a2 a0 hu)
   let p1:=fun hu=>k174 hu p0
   k340 a1 a0 p1 a3 a4
  have k379:c 10 ≠ 2 → c 21 ≠ 1 → c 19 ≠ 0 → c 10 ≠ 0 → c 42 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k22 a3 hu a0)
   let p1:=fun hu=>k192 p0 hu
   let p2:=fun hu=>k371 hu a0 p1 a5
   let p3:=nn (fun hu=>k48 hu a1 p2)
   let p4:=fun hu=>k273 p3 hu
   let p5:=nn (fun hu=>k87 p4 hu a4)
   let p6:=fun hu=>k258 hu p5
   let p7:=fun hu=>k215 hu p3
   let p8:=nn (fun hu=>k29 p7 p1 hu)
   let p9:=fun hu=>k214 p8 hu
   k43 a2 p6 p9
  have k380:c 41 = 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k325 hu
   let p1:=nn (fun hu=>k375 hu a1 a2)
   let p2:=fun hu=>k151 p1 hu
   let p3:=fun hu=>k145 p1 hu
   let p4:=fun hu=>k352 hu a1 a2
   let p5:=fun hu=>k319 hu a1
   let p6:=fun hu=>k231 hu a2
   let p7:=fun hu=>k377 hu a0 p2 p3 p4 p5 p6
   let p8:=fun hu=>k305 hu a0
   let p9:=fun hu=>k302 hu a0
   let p10:=nn (fun hu=>k348 p7 p8 p9 hu)
   let p11:=fun hu=>k106 p10 hu
   let p12:=nn (fun hu=>k67 p0 hu p11)
   let p13:=fun hu=>k269 hu p12
   let p14:=fun hu=>k148 p1 hu
   let p15:=fun hu=>k190 hu a1
   let p16:=nn (fun hu=>k379 hu p13 p14 p3 p4 p15)
   let p17:=fun hu=>k267 hu a0
   let p18:=nn (fun hu=>k61 hu p9 p7)
   let p19:=fun hu=>k241 hu a1
   let p20:=fun hu=>k124 hu a2
   let p21:=nn (fun hu=>k378 hu p18 p2 p19 p20)
   let p22:=fun hu=>k299 p21 hu
   let p23:=fun hu=>k227 hu a0
   let p24:=nn (fun hu=>k32 hu p23 p6)
   let p25:=fun hu=>k223 p24 hu
   let p26:=fun hu=>k376 hu p22 p25 p5
   let p27:=nn (fun hu=>k46 hu p17 p26)
   let p28:=fun hu=>k260 p27 hu
   let p29:=nn (fun hu=>k73 p28 p22 hu)
   k199 p16 p29
  have k381:c 17 ≠ 1 → c 10 = 2 → c 21 ≠ 1 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k333 a1 hu a0 a3)
   let p1:=fun hu=>k93 hu p0
   let p2:=fun hu=>k327 hu
   let p3:=fun hu=>k215 p0 hu
   let p4:=nn (fun hu=>k48 p3 a2 hu)
   let p5:=fun hu=>k272 p4 hu
   let p6:=nn (fun hu=>k70 p2 hu p5)
   let p7:=fun hu=>k101 hu p6
   let p8:=fun hu=>k323 hu
   let p9:=fun hu=>k196 a1 hu
   let p10:=nn (fun hu=>k40 hu a0 p9)
   let p11:=fun hu=>k181 hu p10
   let p12:=nn (fun hu=>k20 p11 hu a3)
   let p13:=fun hu=>k184 p12 hu
   let p14:=nn (fun hu=>k50 p8 p13 hu)
   let p15:=fun hu=>k100 hu p14
   k2 p1 p7 p15
  have k382:c 20 ≠ 0 → c 39 = 0 → c 37 ≠ 2 → c 41 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k343 a1 a2 hu a0)
   let p1:=fun hu=>k224 hu p0
   let p2:=nn (fun hu=>k32 hu p1 a4)
   let p3:=fun hu=>k226 p2 hu
   let p4:=fun hu=>k311 hu a1
   let p5:=nn (fun hu=>k73 p4 hu a2)
   let p6:=fun hu=>k261 hu p5
   let p7:=nn (fun hu=>k46 a0 p6 hu)
   let p8:=fun hu=>k268 p7 hu
   k84 p3 a3 p8
  have k383:c 39 = 0 → c 37 ≠ 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k380 hu a2 a3
   let p1:=fun hu=>k231 hu a3
   let p2:=nn (fun hu=>k382 hu a0 a1 p0 p1)
   let p3:=nn (fun hu=>k375 hu a2 a3)
   let p4:=fun hu=>k151 p3 hu
   let p5:=fun hu=>k311 hu a0
   let p6:=nn (fun hu=>k73 p5 hu a1)
   let p7:=fun hu=>k299 hu p6
   let p8:=nn (fun hu=>k57 p4 p7 hu)
   let p9:=fun hu=>k174 hu p8
   let p10:=fun hu=>k241 hu a2
   let p11:=fun hu=>k124 hu a3
   let p12:=nn (fun hu=>k366 p2 hu p0 a1 p9 p10 p11)
   let p13:=fun hu=>k378 p7 hu p4 p10 p11
   let p14:=fun hu=>k266 p2 hu
   let p15:=nn (fun hu=>k84 p14 p0 hu)
   let p16:=fun hu=>k303 hu p15
   let p17:=nn (fun hu=>k61 p13 hu p16)
   k207 p12 p17
  have k384:c 21 ≠ 1 → c 17 ≠ 1 → c 19 ≠ 0 → c 10 ≠ 0 → c 42 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k379 hu a0 a2 a3 a4 a5)
   k381 a1 p0 a0 a5
  have k385:c 21 = 1 → c 41 ≠ 1 → c 42 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k274 a0 hu
   let p1:=nn (fun hu=>k87 hu p0 a2)
   let p2:=fun hu=>k110 hu p1
   let p3:=fun hu=>k325 hu
   let p4:=fun hu=>k269 a0 hu
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=fun hu=>k106 hu p5
   let p7:=nn (fun hu=>k3 p2 hu p6)
   let p8:=fun hu=>k142 hu p1
   let p9:=nn (fun hu=>k374 a1 hu p6 p8 a3)
   k108 p7 p9
  have k386:c 45 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k380 hu a0 a1
   let p1:=fun hu=>k352 hu a0 a1
   let p2:=fun hu=>k231 hu a1
   let p3:=fun hu=>k385 hu p0 p1 p2
   let p4:=nn (fun hu=>k375 hu a0 a1)
   let p5:=fun hu=>k148 p4 hu
   let p6:=fun hu=>k145 p4 hu
   let p7:=fun hu=>k190 hu a0
   let p8:=nn (fun hu=>k379 hu p3 p5 p6 p1 p7)
   let p9:=fun hu=>k199 p8 hu
   let p10:=fun hu=>k383 hu p9 a0 a1
   let p11:=nn (fun hu=>k381 hu p8 p3 p7)
   let p12:=fun hu=>k246 p11 hu
   let p13:=fun hu=>k319 hu a0
   k78 p10 p12 p13
  have k387:c 39 = 0 → c 28 ≠ 0 → c 41 ≠ 1 → c 16 ≠ 0 → c 37 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k231 hu a5
   let p1:=nn (fun hu=>k382 hu a0 a4 a2 p0)
   let p2:=fun hu=>k200 hu p1
   let p3:=fun hu=>k311 hu a0
   let p4:=nn (fun hu=>k73 p3 hu a4)
   let p5:=fun hu=>k299 hu p4
   let p6:=nn (fun hu=>k57 a1 p5 hu)
   let p7:=fun hu=>k205 hu p6
   let p8:=nn (fun hu=>k26 p2 hu p7)
   let p9:=fun hu=>k207 p8 hu
   let p10:=fun hu=>k266 p1 hu
   let p11:=nn (fun hu=>k84 p10 a2 hu)
   let p12:=fun hu=>k303 hu p11
   let p13:=nn (fun hu=>k61 hu p9 p12)
   let p14:=fun hu=>k174 hu p6
   let p15:=fun hu=>k124 hu a5
   let p16:=nn (fun hu=>k340 p13 p5 p14 hu p15)
   let p17:=fun hu=>k234 p16 hu
   let p18:=nn (fun hu=>k38 a3 hu p17)
   let p19:=fun hu=>k117 hu p18
   let p20:=nn (fun hu=>k5 hu p19 p15)
   let p21:=fun hu=>k113 p20 hu
   let p22:=fun hu=>k210 p8 hu
   let p23:=fun hu=>k248 hu p13
   let p24:=fun hu=>k322 hu
   let p25:=nn (fun hu=>k42 p23 p24 hu)
   let p26:=fun hu=>k252 p25 hu
   let p27:=nn (fun hu=>k76 hu p22 p26)
   let p28:=fun hu=>k178 hu p27
   let p29:=nn (fun hu=>k17 p28 hu p14)
   let p30:=fun hu=>k126 hu p29
   let p31:=fun hu=>k308 hu p27
   let p32:=fun hu=>k330 hu
   let p33:=nn (fun hu=>k72 p31 p32 hu)
   let p34:=fun hu=>k132 hu p33
   k6 p21 p30 p34
  have k388:c 28 ≠ 0 → c 41 ≠ 1 → c 40 ≠ 0 → c 16 ≠ 0 → c 39 ≠ 1 → c 37 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k387 hu a0 a1 a3 a5 a6
   let p1:=nn (fun hu=>k78 p0 a4 hu)
   let p2:=fun hu=>k316 p1 hu
   let p3:=nn (fun hu=>k81 a2 hu p2)
   let p4:=fun hu=>k264 hu p3
   let p5:=fun hu=>k224 hu p3
   let p6:=fun hu=>k231 hu a6
   let p7:=nn (fun hu=>k32 hu p5 p6)
   let p8:=fun hu=>k226 p7 hu
   let p9:=nn (fun hu=>k84 p8 a1 hu)
   let p10:=fun hu=>k268 hu p9
   let p11:=nn (fun hu=>k46 hu p4 p10)
   let p12:=fun hu=>k260 p11 hu
   let p13:=nn (fun hu=>k73 p12 hu a5)
   let p14:=fun hu=>k299 hu p13
   let p15:=fun hu=>k218 hu p7
   let p16:=fun hu=>k321 hu
   let p17:=nn (fun hu=>k31 p15 p16 hu)
   let p18:=fun hu=>k221 p17 hu
   let p19:=fun hu=>k124 hu a6
   let p20:=fun hu=>k378 p14 hu a0 p18 p19
   let p21:=fun hu=>k303 hu p9
   let p22:=nn (fun hu=>k61 p20 hu p21)
   let p23:=fun hu=>k207 hu p22
   let p24:=nn (fun hu=>k57 a0 p14 hu)
   let p25:=fun hu=>k174 hu p24
   k366 p11 p23 a1 a5 p25 p18 p19
  have k389:c 14 = 0 → c 20 ≠ 1 → c 30 ≠ 1 → c 28 ≠ 2 → c 41 ≠ 1 → c 37 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k218 hu a0
   let p1:=fun hu=>k321 hu
   let p2:=nn (fun hu=>k31 p0 p1 hu)
   let p3:=fun hu=>k221 p2 hu
   let p4:=fun hu=>k337 hu a2 p3 a6
   let p5:=fun hu=>k357 hu a3 a4 a5 p4 p3 a6
   let p6:=fun hu=>k226 a0 hu
   let p7:=nn (fun hu=>k84 p6 a4 hu)
   let p8:=fun hu=>k268 hu p7
   k46 p5 a1 p8
  have k390:c 15 ≠ 2 → c 20 = 0 → c 30 ≠ 1 → c 28 ≠ 2 → c 41 ≠ 1 → c 37 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k337 hu a2 a0 a6
   k357 a1 a3 a4 a5 p0 a0 a6
  have k391:c 41 ≠ 1 → c 40 ≠ 0 → c 16 ≠ 0 → c 39 ≠ 1 → c 37 ≠ 2 → c 5 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k330 hu
   let p2:=nn (fun hu=>k388 hu a0 a1 a2 a3 a4 a6)
   let p3:=fun hu=>k298 p2 hu
   let p4:=nn (fun hu=>k73 p3 hu a4)
   let p5:=fun hu=>k261 hu p4
   let p6:=fun hu=>k151 hu p2
   let p7:=nn (fun hu=>k11 p6 hu a5)
   let p8:=fun hu=>k155 p7 hu
   let p9:=fun hu=>k59 p2 hu
   let p10:=fun hu=>k124 hu a6
   let p11:=fun hu=>k389 hu p5 p8 p9 a0 a4 p10
   let p12:=fun hu=>k231 hu a6
   let p13:=nn (fun hu=>k32 p11 hu p12)
   let p14:=fun hu=>k224 p13 hu
   let p15:=nn (fun hu=>k81 a1 p14 hu)
   let p16:=fun hu=>k265 hu p15
   let p17:=nn (fun hu=>k46 hu p5 p16)
   let p18:=nn (fun hu=>k390 hu p17 p8 p9 a0 a4 p10)
   let p19:=fun hu=>k234 p18 hu
   let p20:=nn (fun hu=>k38 a2 hu p19)
   let p21:=fun hu=>k117 hu p20
   let p22:=nn (fun hu=>k5 hu p21 p10)
   let p23:=fun hu=>k113 p22 hu
   let p24:=fun hu=>k172 hu p2
   let p25:=fun hu=>k119 p22 hu
   let p26:=nn (fun hu=>k64 p25 p8 hu)
   let p27:=fun hu=>k177 hu p26
   let p28:=nn (fun hu=>k17 p24 hu p27)
   let p29:=fun hu=>k126 hu p28
   let p30:=nn (fun hu=>k6 p23 p29 hu)
   let p31:=fun hu=>k132 p30 hu
   let p32:=nn (fun hu=>k72 hu p1 p31)
   let p33:=fun hu=>k308 p32 hu
   let p34:=fun hu=>k179 p28 hu
   let p35:=nn (fun hu=>k76 p33 p34 hu)
   let p36:=fun hu=>k252 hu p35
   let p37:=nn (fun hu=>k42 hu p0 p36)
   let p38:=fun hu=>k248 p37 hu
   let p39:=fun hu=>k203 hu p2
   let p40:=fun hu=>k211 hu p35
   let p41:=nn (fun hu=>k26 p39 hu p40)
   let p42:=fun hu=>k207 p41 hu
   let p43:=fun hu=>k266 p17 hu
   let p44:=nn (fun hu=>k84 p43 a0 hu)
   let p45:=fun hu=>k303 hu p44
   k61 p38 p42 p45
  have k392:c 1 = 1 → c 42 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=nn (fun hu=>k87 hu p0 a1)
   let p2:=fun hu=>k273 hu p1
   let p3:=fun hu=>k325 hu
   let p4:=fun hu=>k105 a0 hu
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=fun hu=>k270 hu p5
   k48 p2 a2 p6
  have k393:c 28 ≠ 1 → c 29 = 0 → c 15 ≠ 2 → c 5 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k378 a0 a1 hu a2 a4)
   let p1:=fun hu=>k151 hu p0
   let p2:=nn (fun hu=>k11 p1 hu a3)
   let p3:=nn (fun hu=>k340 a1 a0 hu a2 a4)
   let p4:=nn (fun hu=>k337 p3 hu a2 a4)
   k155 p2 p4
  have k394:c 19 ≠ 0 → c 9 ≠ 2 → c 42 ≠ 2 → c 21 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k379 hu a3 a0 a4 a2 a1)
   let p1:=nn (fun hu=>k381 hu p0 a3 a1)
   let p2:=fun hu=>k182 hu p1
   let p3:=nn (fun hu=>k20 hu p2 a1)
   let p4:=fun hu=>k188 p3 hu
   let p5:=fun hu=>k386 hu a5
   let p6:=nn (fun hu=>k90 p4 hu p5)
   let p7:=fun hu=>k167 hu p6
   let p8:=fun hu=>k171 hu a5
   let p9:=nn (fun hu=>k16 hu p7 p8)
   let p10:=fun hu=>k163 p9 hu
   let p11:=fun hu=>k160 p9 hu
   let p12:=fun hu=>k246 p1 hu
   let p13:=fun hu=>k199 p0 hu
   let p14:=fun hu=>k147 hu p0
   let p15:=nn (fun hu=>k391 hu p10 p11 p12 p13 p14 a5)
   let p16:=fun hu=>k392 hu a2 a3
   let p17:=fun hu=>k231 hu a5
   let p18:=nn (fun hu=>k364 p15 p16 hu a2 p17)
   let p19:=fun hu=>k227 hu p15
   let p20:=nn (fun hu=>k32 hu p19 p17)
   let p21:=fun hu=>k218 hu p20
   let p22:=fun hu=>k321 hu
   let p23:=nn (fun hu=>k31 p21 p22 hu)
   let p24:=fun hu=>k221 p23 hu
   let p25:=fun hu=>k124 hu a5
   let p26:=nn (fun hu=>k393 hu p18 p24 p14 p25)
   let p27:=fun hu=>k299 p26 hu
   let p28:=nn (fun hu=>k73 hu p27 p13)
   let p29:=fun hu=>k260 hu p28
   let p30:=fun hu=>k267 hu p15
   let p31:=fun hu=>k206 hu p18
   let p32:=fun hu=>k204 hu p26
   let p33:=nn (fun hu=>k26 p31 p32 hu)
   let p34:=fun hu=>k202 p33 hu
   k46 p29 p30 p34
  have k395:c 41 = 1 → c 19 = 0 → c 1 ≠ 1 → c 42 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k231 hu a4
   let p1:=nn (fun hu=>k364 a0 a2 hu a3 p0)
   let p2:=fun hu=>k44 a1 hu
   let p3:=fun hu=>k148 hu a1
   let p4:=fun hu=>k297 hu a4
   let p5:=fun hu=>k356 hu p2 p3 p4
   let p6:=fun hu=>k227 hu a0
   let p7:=nn (fun hu=>k32 hu p6 p0)
   let p8:=fun hu=>k218 hu p7
   let p9:=fun hu=>k321 hu
   let p10:=nn (fun hu=>k31 p8 p9 hu)
   let p11:=fun hu=>k221 p10 hu
   let p12:=fun hu=>k124 hu a4
   let p13:=fun hu=>k337 hu p5 p11 p12
   let p14:=nn (fun hu=>k340 p1 hu p13 p11 p12)
   k358 p14 p13 p5 p3
  have k396:c 15 ≠ 2 → c 29 = 0 → c 30 ≠ 1 → c 5 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k337 hu a2 a0 a4
   let p1:=nn (fun hu=>k340 a1 hu p0 a0 a4)
   k358 p1 p0 a2 a3
  have k397:c 15 = 2 → c 41 ≠ 1 → c 27 = 1 → c 19 ≠ 2 → c 9 ≠ 2 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k238 a0 hu
   let p2:=nn (fun hu=>k89 p0 hu p1)
   let p3:=fun hu=>k186 hu p2
   let p4:=nn (fun hu=>k20 hu p3 a4)
   let p5:=fun hu=>k188 p4 hu
   let p6:=fun hu=>k241 a0 hu
   let p7:=nn (fun hu=>k90 p5 hu p6)
   let p8:=fun hu=>k167 hu p7
   let p9:=fun hu=>k171 hu a6
   let p10:=nn (fun hu=>k16 hu p8 p9)
   let p11:=fun hu=>k160 p10 hu
   let p12:=fun hu=>k234 a0 hu
   let p13:=nn (fun hu=>k38 p11 hu p12)
   let p14:=fun hu=>k117 hu p13
   let p15:=fun hu=>k124 hu a6
   let p16:=nn (fun hu=>k5 hu p14 p15)
   let p17:=fun hu=>k119 p16 hu
   let p18:=nn (fun hu=>k331 a2 p17 hu a3)
   let p19:=fun hu=>k146 p18 hu
   let p20:=nn (fun hu=>k22 a5 p19 hu)
   let p21:=fun hu=>k163 p10 hu
   let p22:=fun hu=>k318 hu p7
   let p23:=fun hu=>k14 p18 hu
   let p24:=nn (fun hu=>k391 a1 p21 p11 p22 hu p23 a6)
   k199 p20 p24
  have k398:c 10 = 2 → c 41 ≠ 1 → c 9 ≠ 2 → c 21 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k381 hu a0 a3 a2)
   let p1:=fun hu=>k182 hu p0
   let p2:=nn (fun hu=>k20 hu p1 a2)
   let p3:=fun hu=>k188 p2 hu
   let p4:=fun hu=>k386 hu a4
   let p5:=nn (fun hu=>k90 p3 hu p4)
   let p6:=fun hu=>k167 hu p5
   let p7:=fun hu=>k171 hu a4
   let p8:=nn (fun hu=>k16 hu p6 p7)
   let p9:=fun hu=>k163 p8 hu
   let p10:=fun hu=>k160 p8 hu
   let p11:=fun hu=>k246 p0 hu
   let p12:=fun hu=>k199 a0 hu
   let p13:=fun hu=>k147 hu a0
   k391 a1 p9 p10 p11 p12 p13 a4
  have k399:c 9 ≠ 2 → c 42 ≠ 2 → c 21 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k394 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k44 p0 hu
   let p2:=fun hu=>k148 hu p0
   let p3:=fun hu=>k297 hu a4
   let p4:=fun hu=>k356 hu p1 p2 p3
   let p5:=fun hu=>k392 hu a1 a2
   let p6:=fun hu=>k395 hu p0 p5 a1 a4
   let p7:=fun hu=>k254 p0 hu
   let p8:=nn (fun hu=>k55 p7 hu p3)
   let p9:=fun hu=>k45 p0 hu
   let p10:=fun hu=>k397 hu p6 p8 p9 a0 a3 a4
   let p11:=fun hu=>k124 hu a4
   let p12:=fun hu=>k337 hu p4 p10 p11
   let p13:=fun hu=>k358 hu p12 p4 p2
   let p14:=fun hu=>k398 hu p6 a0 a2 a4
   let p15:=nn (fun hu=>k22 a3 hu p14)
   let p16:=fun hu=>k146 hu p15
   let p17:=nn (fun hu=>k11 p2 p16 hu)
   let p18:=fun hu=>k153 p17 hu
   let p19:=nn (fun hu=>k57 hu p13 p18)
   let p20:=fun hu=>k203 hu p19
   let p21:=nn (fun hu=>k331 p8 hu p16 p9)
   let p22:=fun hu=>k175 hu p21
   let p23:=nn (fun hu=>k17 p22 hu p12)
   let p24:=nn (fun hu=>k336 p23 hu p10 p11)
   let p25:=fun hu=>k211 hu p24
   let p26:=nn (fun hu=>k26 p20 hu p25)
   let p27:=fun hu=>k201 p26 hu
   let p28:=fun hu=>k298 p19 hu
   let p29:=fun hu=>k198 p15 hu
   let p30:=nn (fun hu=>k73 p28 p29 hu)
   let p31:=fun hu=>k262 hu p30
   let p32:=nn (fun hu=>k46 hu p27 p31)
   let p33:=fun hu=>k266 p32 hu
   let p34:=fun hu=>k396 p10 hu p4 p2 p11
   let p35:=fun hu=>k207 p26 hu
   let p36:=nn (fun hu=>k61 p34 p35 hu)
   let p37:=fun hu=>k303 p36 hu
   k84 p33 p6 p37
  have k400:c 10 = 1 → c 12 ≠ 0 → c 9 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k195 a0 hu
   let p1:=fun hu=>k183 a2 hu
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k96 hu p2
   let p4:=fun hu=>k323 hu
   let p5:=fun hu=>k185 a2 hu
   let p6:=nn (fun hu=>k50 p4 hu p5)
   let p7:=fun hu=>k99 hu p6
   let p8:=fun hu=>k192 a0 hu
   let p9:=nn (fun hu=>k29 a1 p8 hu)
   let p10:=fun hu=>k95 hu p9
   k2 p3 p7 p10
  have k401:c 15 = 0 → c 37 ≠ 2 → c 5 ≠ 2 → c 41 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k239 a0 hu
   let p1:=fun hu=>k386 hu a4
   let p2:=nn (fun hu=>k90 p0 hu p1)
   let p3:=fun hu=>k167 hu p2
   let p4:=fun hu=>k171 hu a4
   let p5:=nn (fun hu=>k16 hu p3 p4)
   let p6:=fun hu=>k232 a0 hu
   let p7:=fun hu=>k318 hu p2
   let p8:=nn (fun hu=>k391 a3 hu p6 p7 a1 a2 a4)
   k163 p5 p8
  have k402:c 11 = 2 → c 20 ≠ 0 → c 28 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=nn (fun hu=>k57 hu a2 p0)
   let p2:=fun hu=>k298 p1 hu
   let p3:=fun hu=>k202 a0 hu
   let p4:=nn (fun hu=>k46 a1 hu p3)
   let p5:=fun hu=>k261 p4 hu
   k73 p2 p5 a3
  have k403:c 38 = 0 → c 11 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k209 hu a0
   let p1:=nn (fun hu=>k26 p0 hu a1)
   let p2:=fun hu=>k207 p1 hu
   let p3:=fun hu=>k251 hu a0
   let p4:=fun hu=>k322 hu
   let p5:=nn (fun hu=>k42 p3 p4 hu)
   let p6:=fun hu=>k249 p5 hu
   k61 a2 p2 p6
  have k404:c 40 = 0 → c 29 ≠ 0 → c 26 ≠ 1 → c 16 ≠ 2 → c 28 ≠ 1 → c 37 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k263 hu a0
   let p1:=fun hu=>k402 hu p0 a4 a5
   let p2:=fun hu=>k403 hu p1 a1
   let p3:=fun hu=>k163 hu a0
   let p4:=fun hu=>k171 hu a6
   let p5:=nn (fun hu=>k16 p3 hu p4)
   let p6:=fun hu=>k161 p5 hu
   let p7:=nn (fun hu=>k38 hu p6 a3)
   let p8:=fun hu=>k116 hu p7
   let p9:=fun hu=>k124 hu a6
   let p10:=nn (fun hu=>k5 p8 hu p9)
   let p11:=fun hu=>k114 p10 hu
   let p12:=fun hu=>k242 p7 hu
   let p13:=nn (fun hu=>k54 p12 a2 hu)
   let p14:=fun hu=>k130 hu p13
   let p15:=nn (fun hu=>k6 hu p11 p14)
   let p16:=fun hu=>k131 p15 hu
   let p17:=fun hu=>k330 hu
   let p18:=nn (fun hu=>k72 p16 p17 hu)
   let p19:=fun hu=>k309 p18 hu
   let p20:=nn (fun hu=>k76 p2 hu p19)
   let p21:=fun hu=>k210 hu p20
   let p22:=nn (fun hu=>k26 hu p21 p1)
   let p23:=fun hu=>k203 p22 hu
   let p24:=fun hu=>k125 p15 hu
   let p25:=fun hu=>k179 hu p20
   let p26:=nn (fun hu=>k17 p24 p25 hu)
   let p27:=fun hu=>k174 p26 hu
   k57 p23 a4 p27
  have k405:c 29 ≠ 0 → c 39 ≠ 0 → c 40 ≠ 1 → c 26 ≠ 1 → c 16 ≠ 2 → c 28 ≠ 1 → c 37 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k404 hu a0 a3 a4 a5 a6 a7
   let p1:=nn (fun hu=>k81 p0 a2 hu)
   let p2:=fun hu=>k316 hu p1
   let p3:=nn (fun hu=>k78 a1 hu p2)
   let p4:=fun hu=>k312 hu p3
   let p5:=nn (fun hu=>k73 hu p4 a6)
   let p6:=fun hu=>k260 hu p5
   let p7:=fun hu=>k402 hu p6 a5 a6
   let p8:=fun hu=>k403 hu p7 a0
   let p9:=fun hu=>k318 p3 hu
   let p10:=fun hu=>k386 hu a7
   let p11:=nn (fun hu=>k90 hu p9 p10)
   let p12:=fun hu=>k166 hu p11
   let p13:=fun hu=>k171 hu a7
   let p14:=nn (fun hu=>k16 p12 hu p13)
   let p15:=fun hu=>k161 p14 hu
   let p16:=nn (fun hu=>k38 hu p15 a4)
   let p17:=fun hu=>k116 hu p16
   let p18:=fun hu=>k124 hu a7
   let p19:=nn (fun hu=>k5 p17 hu p18)
   let p20:=fun hu=>k114 p19 hu
   let p21:=fun hu=>k242 p16 hu
   let p22:=nn (fun hu=>k54 p21 a3 hu)
   let p23:=fun hu=>k130 hu p22
   let p24:=nn (fun hu=>k6 hu p20 p23)
   let p25:=fun hu=>k125 p24 hu
   let p26:=fun hu=>k298 hu p5
   let p27:=nn (fun hu=>k57 p26 a5 hu)
   let p28:=fun hu=>k174 hu p27
   let p29:=nn (fun hu=>k17 p25 hu p28)
   let p30:=fun hu=>k179 p29 hu
   let p31:=fun hu=>k131 p24 hu
   let p32:=fun hu=>k330 hu
   let p33:=nn (fun hu=>k72 p31 p32 hu)
   let p34:=fun hu=>k309 p33 hu
   k76 p8 p30 p34
  have k406:c 20 ≠ 0 → c 20 ≠ 2 → c 11 ≠ 0 → c 28 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k46 a0 hu a1)
   let p1:=fun hu=>k201 hu p0
   let p2:=fun hu=>k402 hu a0 a3 a4
   k26 a2 p1 p2
  have k407:c 39 ≠ 0 → c 40 ≠ 1 → c 26 ≠ 1 → c 16 ≠ 2 → c 28 ≠ 1 → c 37 ≠ 2 → c 41 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k405 hu a0 a1 a2 a3 a4 a5 a7)
   let p1:=fun hu=>k301 p0 hu
   let p2:=nn (fun hu=>k84 p1 a6 hu)
   let p3:=fun hu=>k268 hu p2
   let p4:=fun hu=>k206 hu p0
   let p5:=nn (fun hu=>k406 hu p3 p4 a4 a5)
   let p6:=fun hu=>k260 p5 hu
   let p7:=nn (fun hu=>k73 p6 hu a5)
   let p8:=fun hu=>k312 p7 hu
   let p9:=fun hu=>k263 p5 hu
   let p10:=nn (fun hu=>k81 p9 a1 hu)
   let p11:=fun hu=>k316 hu p10
   k78 a0 p8 p11
  have k408:c 19 = 0 → c 9 = 2 → c 1 ≠ 1 → c 42 ≠ 2 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k395 hu a0 a2 a3 a5
   let p1:=fun hu=>k321 hu
   let p2:=fun hu=>k212 hu a0
   let p3:=fun hu=>k400 hu p2 a1
   let p4:=nn (fun hu=>k22 a4 p3 hu)
   let p5:=fun hu=>k199 p4 hu
   let p6:=fun hu=>k147 hu p4
   let p7:=fun hu=>k401 hu p5 p6 p0 a5
   let p8:=fun hu=>k329 hu
   let p9:=fun hu=>k187 a1 hu
   let p10:=nn (fun hu=>k89 p8 hu p9)
   let p11:=fun hu=>k237 hu p10
   let p12:=nn (fun hu=>k36 p7 p11 hu)
   let p13:=fun hu=>k221 hu p12
   let p14:=nn (fun hu=>k31 hu p1 p13)
   let p15:=fun hu=>k218 p14 hu
   let p16:=fun hu=>k231 hu a5
   let p17:=nn (fun hu=>k32 p15 hu p16)
   let p18:=fun hu=>k224 p17 hu
   let p19:=fun hu=>k324 hu
   let p20:=fun hu=>k236 p12 hu
   let p21:=nn (fun hu=>k51 p19 hu p20)
   let p22:=fun hu=>k283 p21 hu
   let p23:=fun hu=>k234 p12 hu
   let p24:=fun hu=>k148 hu a0
   let p25:=nn (fun hu=>k11 p24 hu p6)
   let p26:=fun hu=>k152 p25 hu
   let p27:=nn (fun hu=>k407 hu p18 p22 p23 p26 p5 p0 a5)
   let p28:=fun hu=>k314 p27 hu
   let p29:=fun hu=>k79 p27 hu
   let p30:=nn (fun hu=>k391 p0 p28 hu p29 p5 p6 a5)
   let p31:=fun hu=>k160 hu p30
   let p32:=fun hu=>k317 p27 hu
   let p33:=fun hu=>k190 a1 hu
   let p34:=nn (fun hu=>k90 p32 hu p33)
   let p35:=fun hu=>k167 hu p34
   let p36:=fun hu=>k171 hu a5
   k16 p31 p35 p36
  have k409:c 15 = 2 → c 40 ≠ 0 → c 5 ≠ 2 → c 28 ≠ 1 → c 37 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k321 hu
   let p1:=fun hu=>k221 hu a0
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k218 p2 hu
   let p4:=fun hu=>k231 hu a5
   let p5:=nn (fun hu=>k32 p3 hu p4)
   let p6:=fun hu=>k227 p5 hu
   let p7:=fun hu=>k224 p5 hu
   let p8:=fun hu=>k324 hu
   let p9:=fun hu=>k236 a0 hu
   let p10:=nn (fun hu=>k51 p8 hu p9)
   let p11:=fun hu=>k283 p10 hu
   let p12:=fun hu=>k234 a0 hu
   let p13:=nn (fun hu=>k407 hu p7 p11 p12 a3 a4 p6 a5)
   let p14:=fun hu=>k79 p13 hu
   let p15:=nn (fun hu=>k391 p6 a1 hu p14 a4 a2 a5)
   let p16:=fun hu=>k160 hu p15
   let p17:=fun hu=>k317 p13 hu
   let p18:=fun hu=>k241 a0 hu
   let p19:=nn (fun hu=>k90 p17 hu p18)
   let p20:=fun hu=>k167 hu p19
   let p21:=fun hu=>k171 hu a5
   k16 p16 p20 p21
  have k410:c 15 = 2 → c 5 ≠ 2 → c 28 ≠ 1 → c 37 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k321 hu
   let p1:=fun hu=>k221 hu a0
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k218 p2 hu
   let p4:=fun hu=>k231 hu a4
   let p5:=nn (fun hu=>k32 p3 hu p4)
   let p6:=nn (fun hu=>k409 a0 hu a1 a2 a3 a4)
   let p7:=fun hu=>k314 hu p6
   let p8:=fun hu=>k82 p6 hu
   let p9:=fun hu=>k324 hu
   let p10:=fun hu=>k236 a0 hu
   let p11:=nn (fun hu=>k51 p9 hu p10)
   let p12:=fun hu=>k283 p11 hu
   let p13:=fun hu=>k234 a0 hu
   let p14:=nn (fun hu=>k407 p7 p8 p12 p13 a2 a3 hu a4)
   k227 p5 p14
  have k411:c 5 ≠ 2 → c 28 ≠ 1 → c 37 ≠ 2 → c 15 ≠ 1 → c 1 ≠ 1 → c 42 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k410 hu a0 a1 a2 a6
   let p1:=nn (fun hu=>k36 hu a3 p0)
   let p2:=nn (fun hu=>k401 p1 a2 a0 hu a6)
   let p3:=fun hu=>k124 hu a6
   let p4:=fun hu=>k393 a1 hu p0 a0 p3
   let p5:=fun hu=>k231 hu a6
   k364 p2 a4 p4 a5 p5
  have k412:c 28 ≠ 1 → c 37 ≠ 2 → c 15 ≠ 1 → c 1 ≠ 1 → c 42 ≠ 2 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k411 hu a0 a1 a2 a3 a4 a6)
   let p1:=fun hu=>k153 p0 hu
   let p2:=nn (fun hu=>k57 hu a0 p1)
   let p3:=fun hu=>k298 p2 hu
   let p4:=fun hu=>k147 p0 hu
   let p5:=nn (fun hu=>k22 a5 hu p4)
   let p6:=fun hu=>k198 p5 hu
   k73 p3 p6 a1
  have k413:c 41 = 1 → c 20 ≠ 0 → c 11 ≠ 1 → c 1 ≠ 1 → c 42 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k364 a0 a3 hu a4 a5)
   let p1:=fun hu=>k206 hu p0
   let p2:=fun hu=>k267 hu a0
   let p3:=nn (fun hu=>k46 a1 p2 hu)
   let p4:=fun hu=>k202 hu p3
   k26 p1 a2 p4
  have k414:c 45 = 0 → c 16 ≠ 0 → c 15 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k166 hu a0
   let p1:=nn (fun hu=>k16 p0 hu a3)
   let p2:=fun hu=>k161 p1 hu
   let p3:=fun hu=>k239 hu a0
   let p4:=nn (fun hu=>k36 p3 a2 hu)
   let p5:=fun hu=>k234 p4 hu
   k38 a1 p2 p5
  have k415:c 16 ≠ 0 → c 41 ≠ 1 → c 28 ≠ 0 → c 37 ≠ 2 → c 15 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k171 hu a5
   let p1:=fun hu=>k414 hu a0 a4 p0
   let p2:=fun hu=>k386 hu a5
   let p3:=nn (fun hu=>k90 p1 hu p2)
   let p4:=fun hu=>k167 hu p3
   let p5:=nn (fun hu=>k16 hu p4 p0)
   let p6:=fun hu=>k318 hu p3
   let p7:=nn (fun hu=>k388 a2 a1 hu a0 p6 a3 a5)
   k163 p5 p7
  have k416:c 37 ≠ 2 → c 19 ≠ 0 → c 15 ≠ 1 → c 1 ≠ 1 → c 42 ≠ 2 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k412 hu a0 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k299 p0 hu
   let p2:=nn (fun hu=>k73 hu p1 a0)
   let p3:=fun hu=>k260 hu p2
   let p4:=fun hu=>k204 hu p0
   let p5:=fun hu=>k231 hu a6
   let p6:=fun hu=>k413 hu p3 p4 a3 a4 p5
   let p7:=fun hu=>k58 hu p0
   let p8:=nn (fun hu=>k415 hu p6 p7 a0 a2 a6)
   let p9:=fun hu=>k116 hu p8
   let p10:=fun hu=>k124 hu a6
   let p11:=nn (fun hu=>k5 p9 hu p10)
   let p12:=fun hu=>k120 p11 hu
   let p13:=fun hu=>k114 p11 hu
   let p14:=fun hu=>k242 p8 hu
   let p15:=fun hu=>k324 hu
   let p16:=fun hu=>k232 hu p8
   let p17:=nn (fun hu=>k36 p16 a2 hu)
   let p18:=fun hu=>k236 p17 hu
   let p19:=nn (fun hu=>k51 p15 hu p18)
   let p20:=fun hu=>k283 p19 hu
   let p21:=nn (fun hu=>k54 p14 p20 hu)
   let p22:=fun hu=>k130 hu p21
   let p23:=nn (fun hu=>k6 hu p13 p22)
   let p24:=fun hu=>k125 p23 hu
   let p25:=fun hu=>k173 hu p0
   let p26:=nn (fun hu=>k17 p24 p25 hu)
   let p27:=fun hu=>k177 p26 hu
   let p28:=nn (fun hu=>k64 hu p12 p27)
   let p29:=fun hu=>k292 hu p28
   let p30:=fun hu=>k297 hu a6
   let p31:=nn (fun hu=>k55 p29 hu p30)
   let p32:=fun hu=>k255 hu p31
   let p33:=fun hu=>k154 hu p28
   let p34:=fun hu=>k152 hu p0
   let p35:=nn (fun hu=>k11 p33 p34 hu)
   let p36:=fun hu=>k150 p35 hu
   k43 a1 p32 p36
  have k417:c 30 = 0 → c 5 ≠ 1 → c 19 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 hu a0
   let p1:=nn (fun hu=>k55 p0 hu a3)
   let p2:=fun hu=>k255 hu p1
   let p3:=fun hu=>k154 hu a0
   let p4:=nn (fun hu=>k11 p3 a1 hu)
   let p5:=fun hu=>k150 p4 hu
   k43 a2 p2 p5
  have k418:c 42 ≠ 2 → c 21 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k399 hu a0 a1 a2 a3)
   let p1:=fun hu=>k392 hu a0 a1
   let p2:=fun hu=>k408 hu p0 p1 a0 a2 a3
   let p3:=fun hu=>k329 hu
   let p4:=fun hu=>k187 p0 hu
   let p5:=nn (fun hu=>k89 p3 hu p4)
   let p6:=fun hu=>k237 hu p5
   let p7:=nn (fun hu=>k416 hu p2 p6 p1 a0 a2 a3)
   let p8:=fun hu=>k199 hu p7
   let p9:=nn (fun hu=>k22 a2 hu p8)
   let p10:=fun hu=>k195 p9 hu
   let p11:=fun hu=>k183 p0 hu
   let p12:=nn (fun hu=>k40 hu p10 p11)
   let p13:=fun hu=>k245 p12 hu
   let p14:=fun hu=>k313 p7 hu
   let p15:=nn (fun hu=>k78 p13 hu p14)
   let p16:=fun hu=>k318 p15 hu
   let p17:=fun hu=>k386 hu a3
   let p18:=nn (fun hu=>k90 hu p16 p17)
   let p19:=fun hu=>k171 hu a3
   let p20:=nn (fun hu=>k414 p18 hu p6 p19)
   let p21:=fun hu=>k116 hu p20
   let p22:=fun hu=>k124 hu a3
   let p23:=nn (fun hu=>k5 p21 hu p22)
   let p24:=fun hu=>k114 p23 hu
   let p25:=fun hu=>k242 p20 hu
   let p26:=fun hu=>k324 hu
   let p27:=fun hu=>k239 hu p18
   let p28:=nn (fun hu=>k36 p27 p6 hu)
   let p29:=fun hu=>k236 p28 hu
   let p30:=nn (fun hu=>k51 p26 hu p29)
   let p31:=fun hu=>k283 p30 hu
   let p32:=nn (fun hu=>k54 p25 p31 hu)
   let p33:=fun hu=>k130 hu p32
   let p34:=nn (fun hu=>k6 hu p24 p33)
   let p35:=fun hu=>k125 p34 hu
   let p36:=fun hu=>k146 hu p9
   let p37:=fun hu=>k297 hu a3
   let p38:=fun hu=>k417 hu p36 p2 p37
   let p39:=fun hu=>k120 p23 hu
   let p40:=nn (fun hu=>k64 p38 p39 hu)
   let p41:=fun hu=>k177 hu p40
   let p42:=nn (fun hu=>k17 p35 hu p41)
   let p43:=fun hu=>k156 hu p40
   let p44:=nn (fun hu=>k11 hu p36 p43)
   let p45:=fun hu=>k151 p44 hu
   let p46:=fun hu=>k300 hu p7
   let p47:=nn (fun hu=>k57 p45 hu p46)
   k173 p42 p47
  have k419:c 40 = 2 → c 5 ≠ 1 → c 5 ≠ 2 → c 42 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k11 hu a1 a2)
   let p1:=fun hu=>k154 p0 hu
   let p2:=fun hu=>k259 hu a3
   let p3:=fun hu=>k331 hu p1 a1 p2
   let p4:=fun hu=>k297 hu a4
   let p5:=nn (fun hu=>k55 hu p3 p4)
   let p6:=fun hu=>k136 hu p5
   let p7:=fun hu=>k144 hu a3
   let p8:=nn (fun hu=>k7 p6 hu p7)
   let p9:=fun hu=>k140 p8 hu
   let p10:=fun hu=>k112 hu a3
   let p11:=fun hu=>k225 hu a0
   let p12:=nn (fun hu=>k374 hu p9 p10 p6 p11)
   let p13:=fun hu=>k302 hu p12
   let p14:=nn (fun hu=>k348 hu p9 p13 p10)
   let p15:=fun hu=>k267 hu p12
   let p16:=fun hu=>k265 hu a0
   let p17:=nn (fun hu=>k46 hu p15 p16)
   let p18:=fun hu=>k200 hu p17
   let p19:=fun hu=>k275 hu a3
   let p20:=fun hu=>k316 hu a0
   let p21:=nn (fun hu=>k351 p12 hu a2 p19 p2 p7 p20 a4)
   let p22:=fun hu=>k300 hu p21
   let p23:=nn (fun hu=>k370 p14 p18 hu p22)
   let p24:=fun hu=>k151 p0 hu
   let p25:=nn (fun hu=>k57 p24 hu p22)
   k173 p23 p25
  have k420:c 5 ≠ 1 → c 5 ≠ 2 → c 21 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k11 hu a0 a1)
   let p1:=fun hu=>k154 p0 hu
   let p2:=nn (fun hu=>k418 hu a2 a3 a4)
   let p3:=fun hu=>k259 hu p2
   let p4:=fun hu=>k331 hu p1 a0 p3
   let p5:=fun hu=>k297 hu a4
   let p6:=nn (fun hu=>k55 hu p4 p5)
   let p7:=fun hu=>k136 hu p6
   let p8:=fun hu=>k144 hu p2
   let p9:=nn (fun hu=>k7 p7 hu p8)
   let p10:=fun hu=>k140 p9 hu
   let p11:=fun hu=>k112 hu p2
   let p12:=fun hu=>k231 hu a4
   let p13:=nn (fun hu=>k374 hu p10 p11 p7 p12)
   let p14:=fun hu=>k302 hu p13
   let p15:=nn (fun hu=>k348 hu p10 p14 p11)
   let p16:=fun hu=>k267 hu p13
   let p17:=fun hu=>k275 hu p2
   let p18:=nn (fun hu=>k48 hu a2 p17)
   let p19:=fun hu=>k215 hu p18
   let p20:=fun hu=>k148 p0 hu
   let p21:=nn (fun hu=>k43 p20 hu p3)
   let p22:=fun hu=>k213 hu p21
   let p23:=nn (fun hu=>k29 p19 p22 hu)
   let p24:=fun hu=>k193 hu p23
   let p25:=nn (fun hu=>k22 a3 hu p24)
   let p26:=fun hu=>k198 p25 hu
   let p27:=fun hu=>k134 p9 hu
   let p28:=nn (fun hu=>k32 hu p27 p12)
   let p29:=fun hu=>k223 p28 hu
   let p30:=fun hu=>k419 hu a0 a1 p2 a4
   let p31:=nn (fun hu=>k81 p29 hu p30)
   let p32:=fun hu=>k164 hu p31
   let p33:=fun hu=>k171 hu a4
   let p34:=nn (fun hu=>k16 hu p32 p33)
   let p35:=fun hu=>k166 p34 hu
   let p36:=fun hu=>k386 hu a4
   let p37:=nn (fun hu=>k90 p35 hu p36)
   let p38:=fun hu=>k189 hu p37
   let p39:=fun hu=>k400 p25 p19 hu
   let p40:=nn (fun hu=>k20 hu p38 p39)
   let p41:=fun hu=>k181 p40 hu
   let p42:=fun hu=>k195 p25 hu
   let p43:=nn (fun hu=>k40 p41 p42 hu)
   let p44:=fun hu=>k247 p43 hu
   let p45:=fun hu=>k376 hu p26 p29 p44
   let p46:=nn (fun hu=>k46 hu p16 p45)
   let p47:=fun hu=>k200 hu p46
   let p48:=nn (fun hu=>k351 p13 hu a1 p17 p3 p8 p44 a4)
   let p49:=fun hu=>k300 hu p48
   let p50:=nn (fun hu=>k370 p15 p47 hu p49)
   let p51:=fun hu=>k151 p0 hu
   let p52:=nn (fun hu=>k57 p51 hu p49)
   k173 p50 p52
  have k421:c 5 ≠ 2 → c 21 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu
   let p1:=nn (fun hu=>k420 hu a0 a1 a2 a3)
   let p2:=fun hu=>k146 p1 hu
   let p3:=nn (fun hu=>k22 a2 p2 hu)
   let p4:=fun hu=>k199 p3 hu
   let p5:=fun hu=>k149 p1 hu
   let p6:=nn (fun hu=>k418 hu a1 a2 a3)
   let p7:=fun hu=>k259 hu p6
   let p8:=nn (fun hu=>k43 hu p5 p7)
   let p9:=fun hu=>k254 p8 hu
   let p10:=fun hu=>k297 hu a3
   let p11:=nn (fun hu=>k55 p9 hu p10)
   let p12:=fun hu=>k137 hu p11
   let p13:=fun hu=>k144 hu p6
   let p14:=nn (fun hu=>k7 hu p12 p13)
   let p15:=fun hu=>k133 p14 hu
   let p16:=fun hu=>k231 hu a3
   let p17:=nn (fun hu=>k32 p15 hu p16)
   let p18:=fun hu=>k227 p17 hu
   let p19:=fun hu=>k401 hu p4 a0 p18 a3
   let p20:=fun hu=>k152 p1 hu
   let p21:=fun hu=>k410 hu a0 p20 p4 a3
   let p22:=nn (fun hu=>k36 p19 hu p21)
   let p23:=fun hu=>k237 p22 hu
   let p24:=nn (fun hu=>k398 p3 p18 hu a1 a3)
   let p25:=fun hu=>k187 p24 hu
   k89 p0 p23 p25
  have k422:c 19 = 0 → c 41 ≠ 1 → c 28 = 1 → c 21 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k212 hu a0
   let p1:=fun hu=>k44 a0 hu
   let p2:=fun hu=>k148 hu a0
   let p3:=fun hu=>k297 hu a5
   let p4:=fun hu=>k356 hu p1 p2 p3
   let p5:=nn (fun hu=>k358 a2 hu p4 p2)
   let p6:=fun hu=>k124 hu a5
   let p7:=nn (fun hu=>k337 p5 p4 hu p6)
   let p8:=fun hu=>k254 a0 hu
   let p9:=nn (fun hu=>k55 p8 hu p3)
   let p10:=fun hu=>k45 a0 hu
   let p11:=nn (fun hu=>k397 p7 a1 p9 p10 hu a4 a5)
   let p12:=fun hu=>k400 hu p0 p11
   let p13:=nn (fun hu=>k421 hu a3 a4 a5)
   let p14:=fun hu=>k147 p13 hu
   k22 a4 p12 p14
  have k423:c 41 ≠ 1 → c 28 = 1 → c 21 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k422 hu a0 a1 a2 a3 a4
   let p1:=nn (fun hu=>k421 hu a2 a3 a4)
   let p2:=fun hu=>k150 p1 hu
   let p3:=nn (fun hu=>k43 p0 hu p2)
   let p4:=fun hu=>k255 p3 hu
   let p5:=fun hu=>k297 hu a4
   let p6:=nn (fun hu=>k55 hu p4 p5)
   let p7:=fun hu=>k136 hu p6
   let p8:=nn (fun hu=>k418 hu a2 a3 a4)
   let p9:=fun hu=>k144 hu p8
   let p10:=nn (fun hu=>k7 p7 hu p9)
   let p11:=fun hu=>k112 hu p8
   let p12:=fun hu=>k231 hu a4
   let p13:=nn (fun hu=>k374 a0 hu p11 p7 p12)
   k140 p10 p13
  have k424:c 37 = 0 → c 21 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k421 hu a1 a2 a3)
   let p1:=fun hu=>k147 p0 hu
   let p2:=nn (fun hu=>k22 a2 hu p1)
   let p3:=fun hu=>k195 p2 hu
   let p4:=fun hu=>k260 hu a0
   let p5:=fun hu=>k298 hu a0
   let p6:=fun hu=>k153 p0 hu
   let p7:=nn (fun hu=>k57 p5 hu p6)
   let p8:=nn (fun hu=>k423 hu p7 a1 a2 a3)
   let p9:=fun hu=>k267 hu p8
   let p10:=nn (fun hu=>k46 p4 p9 hu)
   let p11:=fun hu=>k74 a0 hu
   let p12:=fun hu=>k227 hu p8
   let p13:=fun hu=>k231 hu a3
   let p14:=nn (fun hu=>k32 hu p12 p13)
   let p15:=fun hu=>k223 p14 hu
   let p16:=nn (fun hu=>k376 p10 p11 p15 hu)
   let p17:=fun hu=>k247 hu p16
   let p18:=nn (fun hu=>k40 hu p3 p17)
   let p19:=fun hu=>k181 hu p18
   let p20:=nn (fun hu=>k418 hu a1 a2 a3)
   let p21:=fun hu=>k275 hu p20
   let p22:=nn (fun hu=>k48 hu a1 p21)
   let p23:=fun hu=>k215 hu p22
   let p24:=fun hu=>k400 p2 p23 hu
   let p25:=nn (fun hu=>k20 p19 hu p24)
   let p26:=fun hu=>k265 p10 hu
   let p27:=nn (fun hu=>k81 p15 hu p26)
   let p28:=fun hu=>k164 hu p27
   let p29:=fun hu=>k171 hu a3
   let p30:=nn (fun hu=>k16 hu p28 p29)
   let p31:=fun hu=>k166 p30 hu
   let p32:=fun hu=>k386 hu a3
   let p33:=nn (fun hu=>k90 p31 hu p32)
   k189 p25 p33
  have k425:c 28 = 1 → c 21 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k423 hu a0 a1 a2 a3)
   let p1:=fun hu=>k305 hu p0
   let p2:=nn (fun hu=>k418 hu a1 a2 a3)
   let p3:=fun hu=>k112 hu p2
   let p4:=fun hu=>k173 hu a0
   let p5:=fun hu=>k60 a0 hu
   let p6:=fun hu=>k372 hu p1 p3 p4 p5
   let p7:=fun hu=>k267 hu p0
   let p8:=fun hu=>k424 hu a1 a2 a3
   let p9:=fun hu=>k299 a0 hu
   let p10:=nn (fun hu=>k73 p8 p9 hu)
   let p11:=fun hu=>k262 hu p10
   k46 p6 p7 p11
  have k426:c 41 = 1 → c 20 ≠ 2 → c 30 ≠ 2 → c 28 ≠ 2 → c 4 ≠ 2 → c 1 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k227 hu a0
   let p1:=fun hu=>k231 hu a6
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k133 hu p2
   let p4:=nn (fun hu=>k7 p3 hu a4)
   let p5:=fun hu=>k137 p4 hu
   let p6:=fun hu=>k297 hu a6
   let p7:=nn (fun hu=>k55 hu p5 p6)
   let p8:=fun hu=>k305 hu a0
   let p9:=fun hu=>k302 hu a0
   let p10:=nn (fun hu=>k348 hu p8 p9 a5)
   let p11:=fun hu=>k267 hu a0
   let p12:=nn (fun hu=>k46 hu p11 a1)
   let p13:=fun hu=>k200 hu p12
   let p14:=nn (fun hu=>k370 p10 p13 hu a3)
   let p15:=fun hu=>k176 p14 hu
   let p16:=nn (fun hu=>k64 hu p15 a2)
   k292 p7 p16
  have k427:c 41 = 2 → c 32 ≠ 0 → c 21 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k425 hu a2 a3 a4
   let p1:=nn (fun hu=>k421 hu a2 a3 a4)
   let p2:=fun hu=>k153 p1 hu
   let p3:=nn (fun hu=>k57 hu p0 p2)
   let p4:=fun hu=>k203 hu p3
   let p5:=fun hu=>k306 hu a0
   let p6:=nn (fun hu=>k68 a1 hu p5)
   let p7:=fun hu=>k140 hu p6
   let p8:=nn (fun hu=>k418 hu a2 a3 a4)
   let p9:=fun hu=>k144 hu p8
   let p10:=nn (fun hu=>k7 hu p7 p9)
   let p11:=fun hu=>k136 p10 hu
   let p12:=fun hu=>k297 hu a4
   let p13:=nn (fun hu=>k55 p11 hu p12)
   let p14:=fun hu=>k293 p13 hu
   let p15:=fun hu=>k86 hu a0
   let p16:=fun hu=>k150 p1 hu
   let p17:=fun hu=>k147 p1 hu
   let p18:=nn (fun hu=>k22 a3 hu p17)
   let p19:=fun hu=>k275 hu p8
   let p20:=nn (fun hu=>k48 hu a2 p19)
   let p21:=fun hu=>k215 hu p20
   let p22:=fun hu=>k400 p18 p21 hu
   let p23:=fun hu=>k397 hu p15 p13 p16 p22 a3 a4
   let p24:=fun hu=>k124 hu a4
   let p25:=fun hu=>k337 hu p14 p23 p24
   let p26:=fun hu=>k340 hu p0 p25 p23 p24
   let p27:=fun hu=>k303 hu a0
   let p28:=nn (fun hu=>k61 p26 hu p27)
   let p29:=fun hu=>k207 hu p28
   let p30:=nn (fun hu=>k26 p4 p29 hu)
   let p31:=fun hu=>k172 hu p3
   let p32:=nn (fun hu=>k17 p31 hu p25)
   let p33:=nn (fun hu=>k336 p32 hu p23 p24)
   k211 p30 p33
  have k428:c 41 = 0 → c 21 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k425 hu a1 a2 a3
   let p1:=nn (fun hu=>k421 hu a1 a2 a3)
   let p2:=fun hu=>k153 p1 hu
   let p3:=nn (fun hu=>k57 hu p0 p2)
   let p4:=fun hu=>k172 hu p3
   let p5:=fun hu=>k226 hu a0
   let p6:=fun hu=>k231 hu a3
   let p7:=nn (fun hu=>k32 p5 hu p6)
   let p8:=fun hu=>k134 hu p7
   let p9:=nn (fun hu=>k418 hu a1 a2 a3)
   let p10:=fun hu=>k144 hu p9
   let p11:=nn (fun hu=>k7 hu p8 p10)
   let p12:=fun hu=>k136 p11 hu
   let p13:=fun hu=>k297 hu a3
   let p14:=nn (fun hu=>k55 p12 hu p13)
   let p15:=fun hu=>k293 p14 hu
   let p16:=fun hu=>k85 a0 hu
   let p17:=fun hu=>k150 p1 hu
   let p18:=fun hu=>k147 p1 hu
   let p19:=nn (fun hu=>k22 a2 hu p18)
   let p20:=fun hu=>k275 hu p9
   let p21:=nn (fun hu=>k48 hu a1 p20)
   let p22:=fun hu=>k215 hu p21
   let p23:=fun hu=>k400 p19 p22 hu
   let p24:=fun hu=>k397 hu p16 p14 p17 p23 a2 a3
   let p25:=fun hu=>k124 hu a3
   let p26:=fun hu=>k337 hu p15 p24 p25
   let p27:=nn (fun hu=>k17 p4 hu p26)
   let p28:=fun hu=>k203 hu p3
   let p29:=fun hu=>k266 hu a0
   let p30:=fun hu=>k424 hu a1 a2 a3
   let p31:=fun hu=>k198 p19 hu
   let p32:=nn (fun hu=>k73 p30 p31 hu)
   let p33:=fun hu=>k262 hu p32
   let p34:=nn (fun hu=>k46 p29 hu p33)
   let p35:=fun hu=>k201 hu p34
   let p36:=nn (fun hu=>k26 p28 p35 hu)
   let p37:=fun hu=>k211 p36 hu
   k336 p27 p37 p24 p25
  have k429:c 21 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k428 hu a0 a1 a2
   let p1:=fun hu=>k424 hu a0 a1 a2
   let p2:=nn (fun hu=>k421 hu a0 a1 a2)
   let p3:=fun hu=>k147 p2 hu
   let p4:=nn (fun hu=>k22 a1 hu p3)
   let p5:=fun hu=>k198 p4 hu
   let p6:=nn (fun hu=>k73 p1 p5 hu)
   let p7:=fun hu=>k262 hu p6
   let p8:=fun hu=>k156 p2 hu
   let p9:=fun hu=>k153 p2 hu
   let p10:=nn (fun hu=>k418 hu a0 a1 a2)
   let p11:=fun hu=>k144 hu p10
   let p12:=fun hu=>k112 hu p10
   let p13:=fun hu=>k426 hu p7 p8 p9 p11 p12 a2
   let p14:=nn (fun hu=>k84 p0 p13 hu)
   let p15:=nn (fun hu=>k427 p14 hu a0 a1 a2)
   let p16:=fun hu=>k303 hu p14
   let p17:=fun hu=>k339 hu p16
   k332 p15 p17 p12
  have k430:c 41 = 2 → c 41 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k303 hu a0
   let p1:=fun hu=>k339 hu p0
   let p2:=fun hu=>k325 hu
   let p3:=nn (fun hu=>k429 hu a2 a3)
   let p4:=fun hu=>k269 p3 hu
   let p5:=nn (fun hu=>k67 p2 p4 hu)
   let p6:=fun hu=>k106 hu p5
   let p7:=fun hu=>k332 hu p1 p6
   let p8:=fun hu=>k306 hu a0
   let p9:=nn (fun hu=>k68 p7 hu p8)
   let p10:=fun hu=>k140 hu p9
   let p11:=fun hu=>k228 hu a0
   let p12:=nn (fun hu=>k385 p3 a1 hu p11)
   let p13:=fun hu=>k144 hu p12
   let p14:=nn (fun hu=>k7 hu p10 p13)
   let p15:=fun hu=>k136 p14 hu
   let p16:=fun hu=>k297 hu a3
   let p17:=nn (fun hu=>k55 p15 hu p16)
   let p18:=fun hu=>k293 p17 hu
   let p19:=fun hu=>k259 hu p12
   let p20:=fun hu=>k255 hu p17
   let p21:=nn (fun hu=>k43 hu p20 p19)
   let p22:=fun hu=>k212 hu p21
   let p23:=fun hu=>k216 hu p3
   let p24:=nn (fun hu=>k29 p22 p23 hu)
   let p25:=fun hu=>k193 hu p24
   let p26:=nn (fun hu=>k22 a2 hu p25)
   let p27:=fun hu=>k400 p26 p22 hu
   let p28:=fun hu=>k397 hu a1 p17 p19 p27 a2 a3
   let p29:=fun hu=>k124 hu a3
   let p30:=fun hu=>k337 hu p18 p28 p29
   let p31:=fun hu=>k148 hu p21
   let p32:=fun hu=>k358 hu p30 p18 p31
   let p33:=fun hu=>k146 hu p26
   let p34:=nn (fun hu=>k11 p31 p33 hu)
   let p35:=fun hu=>k153 p34 hu
   let p36:=nn (fun hu=>k57 hu p32 p35)
   let p37:=fun hu=>k203 hu p36
   let p38:=fun hu=>k396 p28 hu p18 p31 p29
   let p39:=nn (fun hu=>k61 p38 hu p0)
   let p40:=fun hu=>k207 hu p39
   let p41:=nn (fun hu=>k26 p37 p40 hu)
   let p42:=nn (fun hu=>k331 p17 hu p33 p19)
   let p43:=fun hu=>k175 hu p42
   let p44:=nn (fun hu=>k17 p43 hu p30)
   let p45:=nn (fun hu=>k336 p44 hu p28 p29)
   k211 p41 p45
  have k431:c 41 ≠ 1 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k430 hu a0 a1 a2
   let p1:=nn (fun hu=>k84 hu a0 p0)
   let p2:=fun hu=>k226 hu p1
   let p3:=fun hu=>k231 hu a2
   let p4:=nn (fun hu=>k32 p2 hu p3)
   let p5:=fun hu=>k134 hu p4
   let p6:=nn (fun hu=>k429 hu a1 a2)
   let p7:=nn (fun hu=>k385 p6 a0 hu p3)
   let p8:=fun hu=>k144 hu p7
   let p9:=nn (fun hu=>k7 hu p5 p8)
   let p10:=fun hu=>k136 p9 hu
   let p11:=fun hu=>k297 hu a2
   let p12:=nn (fun hu=>k55 p10 hu p11)
   let p13:=fun hu=>k293 p12 hu
   let p14:=fun hu=>k259 hu p7
   let p15:=fun hu=>k255 hu p12
   let p16:=nn (fun hu=>k43 hu p15 p14)
   let p17:=fun hu=>k212 hu p16
   let p18:=fun hu=>k216 hu p6
   let p19:=nn (fun hu=>k29 p17 p18 hu)
   let p20:=fun hu=>k193 hu p19
   let p21:=nn (fun hu=>k22 a1 hu p20)
   let p22:=fun hu=>k400 p21 p17 hu
   let p23:=fun hu=>k397 hu a0 p12 p14 p22 a1 a2
   let p24:=fun hu=>k124 hu a2
   let p25:=fun hu=>k337 hu p13 p23 p24
   let p26:=fun hu=>k148 hu p16
   let p27:=fun hu=>k358 hu p25 p13 p26
   let p28:=fun hu=>k146 hu p21
   let p29:=nn (fun hu=>k11 p26 p28 hu)
   let p30:=fun hu=>k153 p29 hu
   let p31:=nn (fun hu=>k57 hu p27 p30)
   let p32:=fun hu=>k203 hu p31
   let p33:=nn (fun hu=>k331 p12 hu p28 p14)
   let p34:=fun hu=>k175 hu p33
   let p35:=nn (fun hu=>k17 p34 hu p25)
   let p36:=nn (fun hu=>k336 p35 hu p23 p24)
   let p37:=fun hu=>k211 hu p36
   let p38:=nn (fun hu=>k26 p32 hu p37)
   let p39:=fun hu=>k266 hu p1
   let p40:=fun hu=>k298 p31 hu
   let p41:=fun hu=>k198 p21 hu
   let p42:=nn (fun hu=>k73 p40 p41 hu)
   let p43:=fun hu=>k262 hu p42
   let p44:=nn (fun hu=>k46 p39 hu p43)
   k201 p38 p44
  have k432:c 5 = 2 → c 28 ≠ 2 → c 4 ≠ 2 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k22 a3 hu p0)
   let p2:=fun hu=>k195 p1 hu
   let p3:=nn (fun hu=>k431 hu a3 a4)
   let p4:=fun hu=>k156 a0 hu
   let p5:=fun hu=>k325 hu
   let p6:=nn (fun hu=>k429 hu a3 a4)
   let p7:=fun hu=>k269 p6 hu
   let p8:=nn (fun hu=>k67 p5 p7 hu)
   let p9:=fun hu=>k106 hu p8
   let p10:=nn (fun hu=>k426 p3 hu p4 a1 a2 p9 a4)
   let p11:=fun hu=>k198 p1 hu
   let p12:=fun hu=>k227 hu p3
   let p13:=fun hu=>k231 hu a4
   let p14:=nn (fun hu=>k32 hu p12 p13)
   let p15:=fun hu=>k223 p14 hu
   let p16:=nn (fun hu=>k376 p10 p11 p15 hu)
   let p17:=fun hu=>k247 hu p16
   let p18:=nn (fun hu=>k40 hu p2 p17)
   let p19:=fun hu=>k181 hu p18
   let p20:=fun hu=>k265 p10 hu
   let p21:=nn (fun hu=>k81 p15 hu p20)
   let p22:=fun hu=>k164 hu p21
   let p23:=fun hu=>k171 hu a4
   let p24:=nn (fun hu=>k16 hu p22 p23)
   let p25:=fun hu=>k166 p24 hu
   let p26:=fun hu=>k386 hu a4
   let p27:=nn (fun hu=>k90 p25 hu p26)
   let p28:=fun hu=>k189 hu p27
   let p29:=nn (fun hu=>k20 p19 p28 hu)
   let p30:=fun hu=>k323 hu
   let p31:=fun hu=>k96 hu p18
   let p32:=fun hu=>k327 hu
   let p33:=fun hu=>k271 p6 hu
   let p34:=nn (fun hu=>k70 p32 p33 hu)
   let p35:=fun hu=>k102 hu p34
   let p36:=nn (fun hu=>k2 p31 hu p35)
   let p37:=fun hu=>k99 p36 hu
   let p38:=nn (fun hu=>k50 p30 p37 hu)
   k185 p29 p38
  have k433:c 10 = 1 → c 5 ≠ 2 → c 28 ≠ 2 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k195 a0 hu
   let p1:=nn (fun hu=>k431 hu a3 a4)
   let p2:=fun hu=>k305 hu p1
   let p3:=fun hu=>k325 hu
   let p4:=nn (fun hu=>k421 a1 hu a3 a4)
   let p5:=fun hu=>k269 p4 hu
   let p6:=nn (fun hu=>k67 p3 p5 hu)
   let p7:=fun hu=>k106 hu p6
   let p8:=fun hu=>k146 hu a0
   let p9:=nn (fun hu=>k11 hu p8 a1)
   let p10:=fun hu=>k151 p9 hu
   let p11:=nn (fun hu=>k57 p10 hu a2)
   let p12:=fun hu=>k173 hu p11
   let p13:=fun hu=>k372 hu p2 p7 p12 a2
   let p14:=fun hu=>k267 hu p1
   let p15:=nn (fun hu=>k46 p13 p14 hu)
   let p16:=fun hu=>k198 a0 hu
   let p17:=fun hu=>k227 hu p1
   let p18:=fun hu=>k231 hu a4
   let p19:=nn (fun hu=>k32 hu p17 p18)
   let p20:=fun hu=>k223 p19 hu
   let p21:=nn (fun hu=>k376 p15 p16 p20 hu)
   let p22:=fun hu=>k247 hu p21
   let p23:=nn (fun hu=>k40 hu p0 p22)
   let p24:=fun hu=>k181 hu p23
   let p25:=fun hu=>k265 p15 hu
   let p26:=nn (fun hu=>k81 p20 hu p25)
   let p27:=fun hu=>k164 hu p26
   let p28:=fun hu=>k171 hu a4
   let p29:=nn (fun hu=>k16 hu p27 p28)
   let p30:=fun hu=>k166 p29 hu
   let p31:=fun hu=>k386 hu a4
   let p32:=nn (fun hu=>k90 p30 hu p31)
   let p33:=fun hu=>k189 hu p32
   let p34:=nn (fun hu=>k20 p24 p33 hu)
   let p35:=fun hu=>k323 hu
   let p36:=fun hu=>k96 hu p23
   let p37:=fun hu=>k327 hu
   let p38:=fun hu=>k271 p4 hu
   let p39:=nn (fun hu=>k70 p37 p38 hu)
   let p40:=fun hu=>k102 hu p39
   let p41:=nn (fun hu=>k2 p36 hu p40)
   let p42:=fun hu=>k99 p41 hu
   let p43:=nn (fun hu=>k50 p35 p42 hu)
   k185 p34 p43
  have k434:c 10 = 2 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k431 hu a1 a2)
   let p1:=fun hu=>k267 hu p0
   let p2:=fun hu=>k227 hu p0
   let p3:=fun hu=>k231 hu a2
   let p4:=nn (fun hu=>k32 hu p2 p3)
   let p5:=fun hu=>k223 p4 hu
   let p6:=fun hu=>k147 hu a0
   let p7:=nn (fun hu=>k421 p6 hu a1 a2)
   let p8:=fun hu=>k216 hu p7
   let p9:=fun hu=>k193 a0 hu
   let p10:=nn (fun hu=>k29 hu p8 p9)
   let p11:=fun hu=>k93 hu p10
   let p12:=fun hu=>k327 hu
   let p13:=fun hu=>k271 p7 hu
   let p14:=nn (fun hu=>k70 p12 p13 hu)
   let p15:=fun hu=>k102 hu p14
   let p16:=nn (fun hu=>k2 p11 hu p15)
   let p17:=fun hu=>k97 p16 hu
   let p18:=fun hu=>k196 a0 hu
   let p19:=nn (fun hu=>k40 hu p17 p18)
   let p20:=fun hu=>k181 hu p19
   let p21:=fun hu=>k323 hu
   let p22:=fun hu=>k99 p16 hu
   let p23:=nn (fun hu=>k50 p21 p22 hu)
   let p24:=fun hu=>k185 hu p23
   let p25:=nn (fun hu=>k20 p20 hu p24)
   let p26:=fun hu=>k189 p25 hu
   let p27:=fun hu=>k386 hu a2
   let p28:=nn (fun hu=>k90 hu p26 p27)
   let p29:=fun hu=>k166 hu p28
   let p30:=fun hu=>k171 hu a2
   let p31:=nn (fun hu=>k16 p29 hu p30)
   let p32:=fun hu=>k164 p31 hu
   let p33:=nn (fun hu=>k81 p5 p32 hu)
   let p34:=fun hu=>k265 hu p33
   let p35:=nn (fun hu=>k46 hu p1 p34)
   let p36:=fun hu=>k49 p7 hu
   let p37:=fun hu=>k316 hu p33
   let p38:=fun hu=>k350 hu a1 p8 p36 p37
   let p39:=fun hu=>k199 a0 hu
   let p40:=nn (fun hu=>k73 hu p38 p39)
   k260 p35 p40
  have k435:c 28 ≠ 2 → c 4 ≠ 2 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k432 hu a0 a1 a2 a3
   let p1:=fun hu=>k433 hu p0 a0 a2 a3
   let p2:=fun hu=>k434 hu a2 a3
   k22 a2 p1 p2
  have k436:c 20 = 2 → c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k434 hu a1 a2
   let p1:=nn (fun hu=>k22 a1 hu p0)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k198 p1 hu
   let p4:=nn (fun hu=>k431 hu a1 a2)
   let p5:=fun hu=>k227 hu p4
   let p6:=fun hu=>k231 hu a2
   let p7:=nn (fun hu=>k32 hu p5 p6)
   let p8:=fun hu=>k223 p7 hu
   let p9:=nn (fun hu=>k376 a0 p3 p8 hu)
   let p10:=fun hu=>k247 hu p9
   let p11:=nn (fun hu=>k40 hu p2 p10)
   let p12:=fun hu=>k181 hu p11
   let p13:=fun hu=>k265 a0 hu
   let p14:=nn (fun hu=>k81 p8 hu p13)
   let p15:=fun hu=>k164 hu p14
   let p16:=fun hu=>k171 hu a2
   let p17:=nn (fun hu=>k16 hu p15 p16)
   let p18:=fun hu=>k166 p17 hu
   let p19:=fun hu=>k386 hu a2
   let p20:=nn (fun hu=>k90 p18 hu p19)
   let p21:=fun hu=>k189 hu p20
   let p22:=nn (fun hu=>k20 p12 p21 hu)
   let p23:=fun hu=>k323 hu
   let p24:=fun hu=>k96 hu p11
   let p25:=fun hu=>k327 hu
   let p26:=nn (fun hu=>k429 hu a1 a2)
   let p27:=fun hu=>k271 p26 hu
   let p28:=nn (fun hu=>k70 p25 p27 hu)
   let p29:=fun hu=>k102 hu p28
   let p30:=nn (fun hu=>k2 p24 hu p29)
   let p31:=fun hu=>k99 p30 hu
   let p32:=nn (fun hu=>k50 p23 p31 hu)
   k185 p22 p32
  have k437:c 10 ≠ 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k434 hu a0 a1
   let p1:=nn (fun hu=>k22 a0 hu p0)
   let p2:=fun hu=>k146 hu p1
   let p3:=nn (fun hu=>k431 hu a0 a1)
   let p4:=fun hu=>k305 hu p3
   let p5:=fun hu=>k302 hu p3
   let p6:=fun hu=>k325 hu
   let p7:=nn (fun hu=>k429 hu a0 a1)
   let p8:=fun hu=>k269 p7 hu
   let p9:=nn (fun hu=>k67 p6 p8 hu)
   let p10:=fun hu=>k106 hu p9
   let p11:=nn (fun hu=>k348 hu p4 p5 p10)
   let p12:=fun hu=>k287 hu p11
   let p13:=fun hu=>k227 hu p3
   let p14:=fun hu=>k231 hu a1
   let p15:=nn (fun hu=>k32 hu p13 p14)
   let p16:=fun hu=>k133 hu p15
   let p17:=fun hu=>k267 hu p3
   let p18:=fun hu=>k436 hu a0 a1
   let p19:=nn (fun hu=>k46 hu p17 p18)
   let p20:=fun hu=>k260 p19 hu
   let p21:=fun hu=>k198 p1 hu
   let p22:=nn (fun hu=>k73 p20 p21 hu)
   let p23:=fun hu=>k300 hu p22
   let p24:=nn (fun hu=>k435 p23 hu a0 a1)
   let p25:=fun hu=>k144 p24 hu
   let p26:=fun hu=>k297 hu a1
   let p27:=fun hu=>k360 hu p12 p16 p4 p25 p26
   let p28:=fun hu=>k417 hu p2 p27 p26
   let p29:=fun hu=>k200 hu p19
   let p30:=nn (fun hu=>k370 p11 p29 hu p23)
   let p31:=fun hu=>k176 p30 hu
   let p32:=nn (fun hu=>k433 p1 hu p23 a0 a1)
   let p33:=fun hu=>k156 p32 hu
   k64 p28 p31 p33
  have k438:c 15 ≠ 2 → c 29 ≠ 2 → c 8 = 1 → c 11 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k173 a2 hu
   let p1:=fun hu=>k19 a2 hu
   let p2:=fun hu=>k124 hu a4
   let p3:=fun hu=>k340 hu p0 p1 a0 p2
   let p4:=nn (fun hu=>k61 p3 hu a1)
   let p5:=fun hu=>k207 hu p4
   let p6:=nn (fun hu=>k336 a2 hu a0 p2)
   let p7:=fun hu=>k211 hu p6
   k26 a3 p5 p7
  have k439:c 8 = 1 → c 5 = 2 → c 42 ≠ 2 → c 20 = 0 → c 39 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k437 hu a5)
   let p1:=fun hu=>k194 p0 hu
   let p2:=fun hu=>k176 a0 hu
   let p3:=fun hu=>k156 a1 hu
   let p4:=nn (fun hu=>k64 hu p2 p3)
   let p5:=fun hu=>k119 hu p4
   let p6:=fun hu=>k124 hu a5
   let p7:=nn (fun hu=>k5 p5 hu p6)
   let p8:=fun hu=>k117 p7 hu
   let p9:=fun hu=>k266 a3 hu
   let p10:=fun hu=>k14 hu a1
   let p11:=fun hu=>k297 hu a5
   let p12:=nn (fun hu=>k417 p4 p10 hu p11)
   let p13:=fun hu=>k257 p12 hu
   let p14:=nn (fun hu=>k87 p13 hu a2)
   let p15:=fun hu=>k111 hu p14
   let p16:=fun hu=>k395 hu p12 p15 a2 a5
   let p17:=nn (fun hu=>k84 p9 p16 hu)
   let p18:=fun hu=>k303 hu p17
   let p19:=fun hu=>k200 hu a3
   let p20:=nn (fun hu=>k438 hu p18 a0 p19 a5)
   let p21:=fun hu=>k234 p20 hu
   let p22:=nn (fun hu=>k38 hu p8 p21)
   let p23:=fun hu=>k160 hu p22
   let p24:=fun hu=>k171 hu a5
   let p25:=nn (fun hu=>k16 p23 hu p24)
   let p26:=fun hu=>k167 p25 hu
   let p27:=fun hu=>k386 hu a5
   let p28:=nn (fun hu=>k90 hu p26 p27)
   let p29:=fun hu=>k317 hu p28
   let p30:=nn (fun hu=>k78 p29 hu a4)
   let p31:=fun hu=>k246 hu p30
   let p32:=fun hu=>k188 hu p28
   let p33:=fun hu=>k329 hu
   let p34:=fun hu=>k238 p20 hu
   let p35:=nn (fun hu=>k89 p33 hu p34)
   let p36:=fun hu=>k186 hu p35
   let p37:=nn (fun hu=>k20 p32 p36 hu)
   let p38:=fun hu=>k183 p37 hu
   k40 p1 p31 p38
  have k440:c 30 ≠ 1 → c 8 ≠ 1 → c 30 ≠ 2 → c 39 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k437 hu a4)
   let p1:=fun hu=>k194 p0 hu
   let p2:=nn (fun hu=>k64 hu a0 a2)
   let p3:=fun hu=>k119 hu p2
   let p4:=fun hu=>k124 hu a4
   let p5:=nn (fun hu=>k5 p3 hu p4)
   let p6:=fun hu=>k117 p5 hu
   let p7:=fun hu=>k175 hu p2
   let p8:=nn (fun hu=>k17 p7 a1 hu)
   let p9:=nn (fun hu=>k337 p8 a0 hu p4)
   let p10:=fun hu=>k234 p9 hu
   let p11:=nn (fun hu=>k38 hu p6 p10)
   let p12:=fun hu=>k160 hu p11
   let p13:=fun hu=>k171 hu a4
   let p14:=nn (fun hu=>k16 p12 hu p13)
   let p15:=fun hu=>k167 p14 hu
   let p16:=fun hu=>k386 hu a4
   let p17:=nn (fun hu=>k90 hu p15 p16)
   let p18:=fun hu=>k317 hu p17
   let p19:=nn (fun hu=>k78 p18 hu a3)
   let p20:=fun hu=>k246 hu p19
   let p21:=fun hu=>k188 hu p17
   let p22:=fun hu=>k329 hu
   let p23:=fun hu=>k238 p9 hu
   let p24:=nn (fun hu=>k89 p22 hu p23)
   let p25:=fun hu=>k186 hu p24
   let p26:=nn (fun hu=>k20 p21 p25 hu)
   let p27:=fun hu=>k183 p26 hu
   k40 p1 p20 p27
  have k441:c 5 = 2 → c 42 ≠ 2 → c 20 = 0 → c 37 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k200 hu a2
   let p1:=fun hu=>k313 a3 hu
   let p2:=fun hu=>k439 hu a0 a1 a2 p1 a4
   let p3:=fun hu=>k153 a0 hu
   let p4:=fun hu=>k370 hu p0 p2 p3
   let p5:=fun hu=>k156 a0 hu
   let p6:=nn (fun hu=>k440 hu p2 p5 p1 a4)
   let p7:=fun hu=>k13 hu a0
   let p8:=fun hu=>k297 hu a4
   let p9:=nn (fun hu=>k356 p6 hu p7 p8)
   let p10:=fun hu=>k258 p9 hu
   let p11:=nn (fun hu=>k87 hu p10 a1)
   let p12:=fun hu=>k273 hu p11
   let p13:=nn (fun hu=>k437 hu a4)
   let p14:=fun hu=>k191 p13 hu
   let p15:=fun hu=>k213 hu p9
   let p16:=nn (fun hu=>k29 p14 p15 hu)
   let p17:=fun hu=>k217 p16 hu
   let p18:=nn (fun hu=>k48 p12 hu p17)
   let p19:=fun hu=>k231 hu a4
   let p20:=nn (fun hu=>k385 p18 hu a1 p19)
   let p21:=fun hu=>k305 hu p20
   let p22:=fun hu=>k302 hu p20
   let p23:=fun hu=>k325 hu
   let p24:=fun hu=>k269 p18 hu
   let p25:=nn (fun hu=>k67 p23 p24 hu)
   let p26:=fun hu=>k106 hu p25
   k348 p4 p21 p22 p26
  have k442:c 8 ≠ 1 → c 8 ≠ 0 → c 30 ≠ 1 → c 39 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k17 a1 a0 hu)
   let p1:=fun hu=>k177 p0 hu
   k440 a2 a0 p1 a3 a4
  have k443:c 45 = 0 → c 9 ≠ 1 → c 39 ≠ 2 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k317 hu a0
   let p1:=nn (fun hu=>k78 p0 hu a2)
   let p2:=fun hu=>k246 hu p1
   let p3:=fun hu=>k188 hu a0
   let p4:=nn (fun hu=>k20 p3 a1 hu)
   let p5:=fun hu=>k183 p4 hu
   k40 a3 p2 p5
  have k444:c 29 ≠ 2 → c 8 = 1 → c 11 ≠ 0 → c 39 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k330 hu
   let p2:=fun hu=>k329 hu
   let p3:=nn (fun hu=>k438 hu a0 a1 a2 a4)
   let p4:=fun hu=>k238 p3 hu
   let p5:=nn (fun hu=>k89 p2 hu p4)
   let p6:=fun hu=>k186 hu p5
   let p7:=nn (fun hu=>k437 hu a4)
   let p8:=fun hu=>k194 p7 hu
   let p9:=fun hu=>k443 hu p6 a3 p8
   let p10:=fun hu=>k386 hu a4
   let p11:=nn (fun hu=>k90 p9 hu p10)
   let p12:=fun hu=>k167 hu p11
   let p13:=fun hu=>k171 hu a4
   let p14:=nn (fun hu=>k16 hu p12 p13)
   let p15:=fun hu=>k160 p14 hu
   let p16:=fun hu=>k234 p3 hu
   let p17:=nn (fun hu=>k38 p15 hu p16)
   let p18:=fun hu=>k117 hu p17
   let p19:=fun hu=>k124 hu a4
   let p20:=nn (fun hu=>k5 hu p18 p19)
   let p21:=fun hu=>k113 p20 hu
   let p22:=fun hu=>k126 hu a1
   let p23:=nn (fun hu=>k6 p21 p22 hu)
   let p24:=fun hu=>k132 p23 hu
   let p25:=nn (fun hu=>k72 hu p1 p24)
   let p26:=fun hu=>k308 p25 hu
   let p27:=fun hu=>k179 a1 hu
   let p28:=nn (fun hu=>k76 p26 p27 hu)
   let p29:=fun hu=>k252 hu p28
   let p30:=nn (fun hu=>k42 hu p0 p29)
   let p31:=fun hu=>k248 p30 hu
   let p32:=fun hu=>k211 hu p28
   let p33:=nn (fun hu=>k26 a2 hu p32)
   let p34:=fun hu=>k207 p33 hu
   k61 p31 p34 a0
  have k445:c 4 = 2 → c 20 = 0 → c 37 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k437 hu a3)
   let p1:=fun hu=>k191 p0 hu
   let p2:=fun hu=>k266 a1 hu
   let p3:=fun hu=>k145 hu p0
   let p4:=fun hu=>k144 a0 hu
   let p5:=fun hu=>k441 hu p4 a1 a2 a3
   let p6:=nn (fun hu=>k11 p3 hu p5)
   let p7:=fun hu=>k152 p6 hu
   let p8:=fun hu=>k300 hu a2
   let p9:=nn (fun hu=>k57 hu p7 p8)
   let p10:=fun hu=>k172 hu p9
   let p11:=fun hu=>k155 p6 hu
   let p12:=fun hu=>k313 a2 hu
   let p13:=nn (fun hu=>k442 hu p10 p11 p12 a3)
   let p14:=fun hu=>k200 hu a1
   let p15:=nn (fun hu=>k444 hu p13 p14 p12 a3)
   let p16:=fun hu=>k303 p15 hu
   let p17:=nn (fun hu=>k84 p2 hu p16)
   let p18:=fun hu=>k63 hu p15
   let p19:=fun hu=>k135 a0 hu
   let p20:=nn (fun hu=>k364 p17 hu p18 p4 p19)
   let p21:=nn (fun hu=>k392 p20 p4 hu)
   let p22:=fun hu=>k216 hu p21
   let p23:=fun hu=>k287 hu p15
   let p24:=fun hu=>k9 hu a0
   let p25:=fun hu=>k305 hu p17
   let p26:=fun hu=>k138 a0 hu
   let p27:=fun hu=>k360 hu p23 p24 p25 p4 p26
   let p28:=fun hu=>k149 p6 hu
   let p29:=nn (fun hu=>k43 p27 p28 hu)
   let p30:=fun hu=>k214 hu p29
   k29 p1 p22 p30
  have k446:c 8 = 1 → c 4 ≠ 2 → c 41 ≠ 0 → c 11 ≠ 0 → c 39 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k437 hu a5)
   let p1:=fun hu=>k191 p0 hu
   let p2:=nn (fun hu=>k444 hu a0 a3 a4 a5)
   let p3:=fun hu=>k303 p2 hu
   let p4:=nn (fun hu=>k84 a2 hu p3)
   let p5:=fun hu=>k227 hu p4
   let p6:=fun hu=>k231 hu a5
   let p7:=nn (fun hu=>k32 hu p5 p6)
   let p8:=fun hu=>k133 hu p7
   let p9:=nn (fun hu=>k7 p8 hu a1)
   let p10:=fun hu=>k137 p9 hu
   let p11:=fun hu=>k297 hu a5
   let p12:=nn (fun hu=>k55 hu p10 p11)
   let p13:=fun hu=>k254 hu p12
   let p14:=fun hu=>k145 hu p0
   let p15:=fun hu=>k292 p12 hu
   let p16:=fun hu=>k176 a0 hu
   let p17:=nn (fun hu=>k64 p15 p16 hu)
   let p18:=fun hu=>k156 hu p17
   let p19:=nn (fun hu=>k11 p14 hu p18)
   let p20:=fun hu=>k149 p19 hu
   let p21:=nn (fun hu=>k43 p13 p20 hu)
   let p22:=fun hu=>k214 hu p21
   let p23:=nn (fun hu=>k29 p1 hu p22)
   let p24:=fun hu=>k63 hu p2
   let p25:=fun hu=>k259 p21 hu
   let p26:=nn (fun hu=>k364 p4 hu p24 p25 p6)
   let p27:=nn (fun hu=>k392 p26 p25 hu)
   k216 p23 p27
  have k447:c 30 ≠ 1 → c 8 ≠ 1 → c 37 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k313 a2 hu
   let p1:=nn (fun hu=>k442 a1 hu a0 p0 a3)
   let p2:=fun hu=>k172 p1 hu
   let p3:=fun hu=>k18 p1 hu
   let p4:=nn (fun hu=>k437 hu a3)
   let p5:=fun hu=>k145 hu p4
   let p6:=fun hu=>k358 hu p3 a0 p5
   let p7:=fun hu=>k300 hu a2
   k57 p2 p6 p7
  have k448:c 20 = 0 → c 37 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k445 hu a0 a1 a2
   let p1:=fun hu=>k266 a0 hu
   let p2:=fun hu=>k200 hu a0
   let p3:=fun hu=>k313 a1 hu
   let p4:=fun hu=>k446 hu p0 p1 p2 p3 a2
   let p5:=nn (fun hu=>k447 hu p4 a1 a2)
   let p6:=fun hu=>k293 hu p5
   let p7:=fun hu=>k297 hu a2
   let p8:=nn (fun hu=>k55 hu p6 p7)
   let p9:=fun hu=>k136 hu p8
   let p10:=nn (fun hu=>k7 p9 hu p0)
   let p11:=fun hu=>k140 p10 hu
   let p12:=nn (fun hu=>k437 hu a2)
   let p13:=fun hu=>k145 hu p12
   let p14:=fun hu=>k155 hu p5
   let p15:=nn (fun hu=>k11 p13 p14 hu)
   let p16:=nn (fun hu=>k441 p15 hu a0 a1 a2)
   let p17:=fun hu=>k112 hu p16
   let p18:=fun hu=>k300 hu a1
   k372 a0 p11 p17 p4 p18
  have k449:c 42 ≠ 2 → c 21 ≠ 2 → c 42 ≠ 1 → c 41 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k87 hu a2 a0)
   let p1:=fun hu=>k273 hu p0
   let p2:=fun hu=>k385 hu a3 a0 a4
   k48 p1 p2 a1
  have k450:c 30 = 1 → c 41 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k293 hu a0
   let p1:=fun hu=>k297 hu a2
   let p2:=nn (fun hu=>k55 hu p0 p1)
   let p3:=fun hu=>k136 hu p2
   let p4:=nn (fun hu=>k437 hu a2)
   let p5:=fun hu=>k191 p4 hu
   let p6:=fun hu=>k145 hu p4
   let p7:=nn (fun hu=>k356 a0 hu p6 p1)
   let p8:=fun hu=>k213 hu p7
   let p9:=nn (fun hu=>k29 p5 p8 hu)
   let p10:=fun hu=>k217 p9 hu
   let p11:=fun hu=>k258 p7 hu
   let p12:=fun hu=>k231 hu a2
   let p13:=nn (fun hu=>k449 hu p10 p11 a1 p12)
   let p14:=fun hu=>k144 hu p13
   let p15:=nn (fun hu=>k7 p3 hu p14)
   let p16:=fun hu=>k112 hu p13
   let p17:=nn (fun hu=>k374 a1 hu p16 p3 p12)
   k140 p15 p17
  have k451:c 37 = 2 → c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k448 hu a0 a2
   let p1:=nn (fun hu=>k46 p0 hu a1)
   let p2:=fun hu=>k267 p1 hu
   let p3:=fun hu=>k450 hu p2 a2
   let p4:=nn (fun hu=>k447 p3 hu a0 a2)
   let p5:=fun hu=>k173 p4 hu
   let p6:=fun hu=>k300 hu a0
   let p7:=nn (fun hu=>k57 hu p5 p6)
   let p8:=fun hu=>k203 hu p7
   let p9:=fun hu=>k201 hu p1
   let p10:=nn (fun hu=>k26 p8 p9 hu)
   let p11:=fun hu=>k313 a0 hu
   let p12:=nn (fun hu=>k444 hu p4 p8 p11 a2)
   k208 p10 p12
  have k452:c 40 = 1 → c 41 ≠ 1 → c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k82 hu a0
   let p1:=fun hu=>k164 hu a0
   let p2:=fun hu=>k171 hu a3
   let p3:=nn (fun hu=>k16 hu p1 p2)
   let p4:=fun hu=>k160 p3 hu
   let p5:=fun hu=>k315 hu a0
   let p6:=fun hu=>k451 hu a2 a3
   let p7:=nn (fun hu=>k388 hu a1 p0 p4 p5 p6 a3)
   let p8:=fun hu=>k224 hu a0
   let p9:=fun hu=>k231 hu a3
   let p10:=nn (fun hu=>k32 hu p8 p9)
   let p11:=fun hu=>k264 hu a0
   let p12:=fun hu=>k450 hu a1 a3
   let p13:=fun hu=>k124 hu a3
   let p14:=nn (fun hu=>k389 p10 p11 p12 hu a1 p6 p13)
   k59 p7 p14
  have k453:c 41 ≠ 1 → c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k451 hu a1 a2
   let p1:=fun hu=>k450 hu a0 a2
   let p2:=nn (fun hu=>k437 hu a2)
   let p3:=fun hu=>k197 p2 hu
   let p4:=nn (fun hu=>k73 p3 hu p0)
   let p5:=fun hu=>k261 hu p4
   let p6:=nn (fun hu=>k46 hu p5 a1)
   let p7:=fun hu=>k266 p6 hu
   let p8:=nn (fun hu=>k84 p7 a0 hu)
   let p9:=fun hu=>k303 hu p8
   let p10:=fun hu=>k200 hu p6
   let p11:=fun hu=>k263 p6 hu
   let p12:=fun hu=>k452 hu a0 a1 a2
   let p13:=nn (fun hu=>k81 p11 p12 hu)
   let p14:=fun hu=>k316 hu p13
   let p15:=fun hu=>k444 p9 hu p10 p14 a2
   let p16:=nn (fun hu=>k440 p1 p15 hu p14 a2)
   let p17:=fun hu=>k156 hu p16
   let p18:=fun hu=>k401 hu p0 p17 a0 a2
   let p19:=fun hu=>k312 p4 hu
   let p20:=nn (fun hu=>k78 hu p19 p14)
   let p21:=fun hu=>k317 p20 hu
   let p22:=fun hu=>k386 hu a2
   let p23:=nn (fun hu=>k90 p21 hu p22)
   let p24:=fun hu=>k240 hu p23
   let p25:=fun hu=>k299 hu p4
   let p26:=fun hu=>k410 hu p17 p25 p0 a2
   k36 p18 p24 p26
  have k454:c 29 ≠ 2 → c 41 = 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k227 hu a1
   let p1:=fun hu=>k231 hu a2
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k218 hu p2
   let p4:=fun hu=>k321 hu
   let p5:=nn (fun hu=>k31 p3 p4 hu)
   let p6:=fun hu=>k221 p5 hu
   let p7:=fun hu=>k302 hu a1
   let p8:=nn (fun hu=>k61 hu p7 a0)
   let p9:=nn (fun hu=>k437 hu a2)
   let p10:=fun hu=>k145 hu p9
   let p11:=fun hu=>k124 hu a2
   let p12:=nn (fun hu=>k396 p6 p8 hu p10 p11)
   let p13:=fun hu=>k297 hu a2
   let p14:=nn (fun hu=>k356 p12 hu p10 p13)
   let p15:=fun hu=>k258 p14 hu
   let p16:=fun hu=>k305 hu a1
   let p17:=nn (fun hu=>k348 a0 p16 p7 hu)
   let p18:=fun hu=>k112 p17 hu
   let p19:=nn (fun hu=>k87 hu p15 p18)
   let p20:=fun hu=>k273 hu p19
   let p21:=fun hu=>k325 hu
   let p22:=fun hu=>k106 p17 hu
   let p23:=nn (fun hu=>k67 p21 hu p22)
   let p24:=fun hu=>k269 hu p23
   let p25:=fun hu=>k191 p9 hu
   let p26:=fun hu=>k213 hu p14
   let p27:=nn (fun hu=>k29 p25 p26 hu)
   let p28:=fun hu=>k217 p27 hu
   k48 p20 p24 p28
  have k455:c 42 ≠ 2 → c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k453 hu a1 a2)
   let p1:=nn (fun hu=>k454 hu p0 a2)
   let p2:=fun hu=>k267 hu p0
   let p3:=nn (fun hu=>k46 hu p2 a1)
   let p4:=fun hu=>k200 hu p3
   let p5:=nn (fun hu=>k437 hu a2)
   let p6:=fun hu=>k145 hu p5
   let p7:=fun hu=>k287 hu p1
   let p8:=fun hu=>k227 hu p0
   let p9:=fun hu=>k231 hu a2
   let p10:=nn (fun hu=>k32 hu p8 p9)
   let p11:=fun hu=>k133 hu p10
   let p12:=fun hu=>k305 hu p0
   let p13:=fun hu=>k297 hu a2
   let p14:=fun hu=>k360 hu p7 p11 p12 a0 p13
   let p15:=fun hu=>k191 p5 hu
   let p16:=fun hu=>k63 hu p1
   let p17:=nn (fun hu=>k364 p0 hu p16 a0 p9)
   let p18:=nn (fun hu=>k392 p17 a0 hu)
   let p19:=fun hu=>k216 hu p18
   let p20:=nn (fun hu=>k29 p15 p19 hu)
   let p21:=fun hu=>k214 p20 hu
   let p22:=nn (fun hu=>k43 p14 hu p21)
   let p23:=fun hu=>k149 hu p22
   let p24:=nn (fun hu=>k11 p6 p23 hu)
   let p25:=fun hu=>k153 p24 hu
   let p26:=nn (fun hu=>k370 p1 p4 hu p25)
   let p27:=fun hu=>k417 hu p23 p14 p13
   let p28:=fun hu=>k156 p24 hu
   let p29:=nn (fun hu=>k64 p27 hu p28)
   k176 p26 p29
  have k456:c 20 ≠ 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k453 hu a0 a1)
   let p1:=nn (fun hu=>k437 hu a1)
   let p2:=fun hu=>k145 hu p1
   let p3:=fun hu=>k227 hu p0
   let p4:=fun hu=>k231 hu a1
   let p5:=nn (fun hu=>k32 hu p3 p4)
   let p6:=fun hu=>k133 hu p5
   let p7:=nn (fun hu=>k455 hu a0 a1)
   let p8:=fun hu=>k144 hu p7
   let p9:=nn (fun hu=>k7 p6 hu p8)
   let p10:=fun hu=>k137 p9 hu
   let p11:=fun hu=>k297 hu a1
   let p12:=nn (fun hu=>k55 hu p10 p11)
   let p13:=fun hu=>k254 hu p12
   let p14:=fun hu=>k259 hu p7
   let p15:=nn (fun hu=>k43 p13 hu p14)
   let p16:=fun hu=>k149 hu p15
   let p17:=nn (fun hu=>k11 p2 p16 hu)
   let p18:=fun hu=>k156 p17 hu
   let p19:=fun hu=>k153 p17 hu
   let p20:=fun hu=>k112 hu p7
   k426 p0 a0 p18 p19 p8 p20 a1
  have k457:c 19 = 1 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k437 hu a1)
   let p1:=fun hu=>k197 p0 hu
   let p2:=nn (fun hu=>k456 hu a1)
   let p3:=fun hu=>k262 p2 hu
   let p4:=nn (fun hu=>k73 p1 hu p3)
   let p5:=fun hu=>k299 hu p4
   let p6:=fun hu=>k145 hu p0
   let p7:=fun hu=>k149 hu a0
   let p8:=nn (fun hu=>k11 p6 p7 hu)
   let p9:=fun hu=>k153 p8 hu
   let p10:=nn (fun hu=>k57 hu p5 p9)
   let p11:=fun hu=>k203 hu p10
   let p12:=fun hu=>k44 hu a0
   let p13:=fun hu=>k297 hu a1
   let p14:=fun hu=>k417 hu p7 p12 p13
   let p15:=fun hu=>k156 p8 hu
   let p16:=nn (fun hu=>k64 p14 hu p15)
   let p17:=fun hu=>k176 hu p16
   let p18:=fun hu=>k370 hu p11 p17 p9
   let p19:=nn (fun hu=>k450 p16 hu a1)
   k454 p18 p19 a1
  have k458:c 14 = 1 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k324 hu
   let p1:=fun hu=>k224 a0 hu
   let p2:=nn (fun hu=>k456 hu a1)
   let p3:=fun hu=>k265 p2 hu
   let p4:=nn (fun hu=>k81 hu p1 p3)
   let p5:=fun hu=>k163 hu p4
   let p6:=fun hu=>k171 hu a1
   let p7:=nn (fun hu=>k16 p5 hu p6)
   let p8:=fun hu=>k167 p7 hu
   let p9:=fun hu=>k386 hu a1
   let p10:=nn (fun hu=>k90 hu p8 p9)
   let p11:=fun hu=>k239 hu p10
   let p12:=fun hu=>k329 hu
   let p13:=fun hu=>k188 hu p10
   let p14:=nn (fun hu=>k437 hu a1)
   let p15:=fun hu=>k194 p14 hu
   let p16:=fun hu=>k262 p2 hu
   let p17:=fun hu=>k47 hu p2
   let p18:=fun hu=>k343 hu p16 p1 p17
   let p19:=fun hu=>k197 p14 hu
   let p20:=nn (fun hu=>k73 p19 hu p16)
   let p21:=fun hu=>k312 p20 hu
   let p22:=nn (fun hu=>k78 p18 p21 hu)
   let p23:=fun hu=>k247 hu p22
   let p24:=nn (fun hu=>k40 p15 hu p23)
   let p25:=fun hu=>k182 hu p24
   let p26:=nn (fun hu=>k20 p13 p25 hu)
   let p27:=fun hu=>k187 p26 hu
   let p28:=nn (fun hu=>k89 p12 hu p27)
   let p29:=fun hu=>k237 hu p28
   let p30:=nn (fun hu=>k36 p11 p29 hu)
   let p31:=fun hu=>k236 p30 hu
   let p32:=nn (fun hu=>k51 p0 hu p31)
   let p33:=fun hu=>k227 a0 hu
   let p34:=fun hu=>k268 p2 hu
   let p35:=nn (fun hu=>k84 hu p33 p34)
   let p36:=fun hu=>k301 hu p35
   let p37:=nn (fun hu=>k414 p10 hu p29 p6)
   let p38:=fun hu=>k39 p37 hu
   let p39:=fun hu=>k299 hu p20
   let p40:=nn (fun hu=>k404 p4 p36 hu p38 p39 p16 a1)
   k283 p32 p40
  have k459:c 19 = 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k458 hu a1
   let p1:=fun hu=>k231 hu a1
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k226 p2 hu
   let p4:=nn (fun hu=>k456 hu a1)
   let p5:=fun hu=>k268 p4 hu
   let p6:=nn (fun hu=>k84 p3 hu p5)
   let p7:=nn (fun hu=>k437 hu a1)
   let p8:=fun hu=>k197 p7 hu
   let p9:=fun hu=>k262 p4 hu
   let p10:=nn (fun hu=>k73 p8 hu p9)
   let p11:=fun hu=>k299 hu p10
   let p12:=fun hu=>k44 a0 hu
   let p13:=fun hu=>k148 hu a0
   let p14:=fun hu=>k297 hu a1
   let p15:=fun hu=>k356 hu p12 p13 p14
   let p16:=fun hu=>k218 hu p2
   let p17:=fun hu=>k321 hu
   let p18:=nn (fun hu=>k31 p16 p17 hu)
   let p19:=fun hu=>k221 p18 hu
   let p20:=fun hu=>k124 hu a1
   let p21:=fun hu=>k337 hu p15 p19 p20
   let p22:=fun hu=>k340 hu p11 p21 p19 p20
   let p23:=fun hu=>k133 hu p2
   let p24:=fun hu=>k254 a0 hu
   let p25:=nn (fun hu=>k55 p24 hu p14)
   let p26:=fun hu=>k137 hu p25
   let p27:=nn (fun hu=>k7 p23 p26 hu)
   let p28:=fun hu=>k144 p27 hu
   let p29:=nn (fun hu=>k364 p6 hu p22 p28 p1)
   let p30:=fun hu=>k257 a0 hu
   let p31:=nn (fun hu=>k87 p30 hu p28)
   k111 p29 p31
  have k460:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k458 hu a0
   let p1:=fun hu=>k231 hu a0
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k226 p2 hu
   let p4:=nn (fun hu=>k456 hu a0)
   let p5:=fun hu=>k268 p4 hu
   let p6:=nn (fun hu=>k84 p3 hu p5)
   let p7:=nn (fun hu=>k437 hu a0)
   let p8:=fun hu=>k145 hu p7
   let p9:=fun hu=>k459 hu a0
   let p10:=fun hu=>k457 hu a0
   let p11:=nn (fun hu=>k43 p9 p10 hu)
   let p12:=fun hu=>k150 hu p11
   let p13:=nn (fun hu=>k11 p8 hu p12)
   let p14:=fun hu=>k152 p13 hu
   let p15:=fun hu=>k297 hu a0
   let p16:=fun hu=>k356 hu p10 p8 p15
   let p17:=fun hu=>k218 hu p2
   let p18:=fun hu=>k321 hu
   let p19:=nn (fun hu=>k31 p17 p18 hu)
   let p20:=fun hu=>k221 p19 hu
   let p21:=fun hu=>k124 hu a0
   let p22:=fun hu=>k337 hu p16 p20 p21
   let p23:=fun hu=>k340 hu p14 p22 p20 p21
   let p24:=fun hu=>k259 p11 hu
   let p25:=nn (fun hu=>k364 p6 hu p23 p24 p1)
   let p26:=fun hu=>k191 p7 hu
   let p27:=fun hu=>k214 hu p11
   let p28:=nn (fun hu=>k29 p26 hu p27)
   let p29:=fun hu=>k216 p28 hu
   k392 p25 p24 p29
  have k461:c 21 = 1 → c 12 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k216 hu a0
   let p1:=nn (fun hu=>k29 hu p0 a1)
   let p2:=fun hu=>k93 hu p1
   let p3:=fun hu=>k327 hu
   let p4:=fun hu=>k271 a0 hu
   let p5:=nn (fun hu=>k70 p3 p4 hu)
   let p6:=fun hu=>k102 hu p5
   k2 p2 a2 p6
  have k462:c 29 = 0 → c 25 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k285 hu a0
   let p1:=fun hu=>k63 a0 hu
   let p2:=fun hu=>k339 hu p1
   k52 p0 p2 a1
  have k463:c 5 = 2 → c 28 ≠ 1 → c 29 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=nn (fun hu=>k57 hu a1 p0)
   let p2:=fun hu=>k203 hu p1
   let p3:=fun hu=>k156 a0 hu
   let p4:=nn (fun hu=>k64 a3 hu p3)
   let p5:=fun hu=>k176 hu p4
   k370 a2 p2 p5 p0
  have k464:c 0 = 1 → c 9 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k97 a0 hu
   let p1:=nn (fun hu=>k40 hu p0 a2)
   let p2:=fun hu=>k181 hu p1
   let p3:=fun hu=>k323 hu
   let p4:=fun hu=>k99 a0 hu
   let p5:=nn (fun hu=>k50 p3 p4 hu)
   let p6:=fun hu=>k185 hu p5
   k20 p2 a1 p6
  have k465:c 0 ≠ 1 → c 17 ≠ 2 → c 21 = 1 → c 5 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k461 a2 hu a0)
   let p1:=fun hu=>k214 p0 hu
   let p2:=nn (fun hu=>k43 a4 hu p1)
   let p3:=fun hu=>k149 hu p2
   let p4:=nn (fun hu=>k11 hu p3 a3)
   let p5:=fun hu=>k145 p4 hu
   let p6:=fun hu=>k95 hu p0
   let p7:=nn (fun hu=>k2 hu a0 p6)
   let p8:=fun hu=>k96 p7 hu
   let p9:=nn (fun hu=>k40 p8 hu a1)
   let p10:=fun hu=>k195 hu p9
   let p11:=fun hu=>k193 hu p0
   k22 p5 p10 p11
  have k466:c 45 = 0 → c 15 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k239 hu a0
   let p1:=nn (fun hu=>k36 p0 hu a1)
   let p2:=fun hu=>k233 p1 hu
   let p3:=fun hu=>k166 hu a0
   let p4:=fun hu=>k170 hu a2
   let p5:=nn (fun hu=>k16 p3 p4 hu)
   let p6:=fun hu=>k162 p5 hu
   let p7:=nn (fun hu=>k38 hu p2 p6)
   let p8:=fun hu=>k242 p7 hu
   let p9:=fun hu=>k324 hu
   let p10:=fun hu=>k235 p1 hu
   let p11:=nn (fun hu=>k51 p9 p10 hu)
   let p12:=fun hu=>k284 p11 hu
   let p13:=nn (fun hu=>k54 p8 hu p12)
   let p14:=fun hu=>k129 hu p13
   let p15:=fun hu=>k116 hu p7
   let p16:=fun hu=>k123 hu a2
   let p17:=nn (fun hu=>k5 p15 p16 hu)
   let p18:=fun hu=>k115 p17 hu
   let p19:=nn (fun hu=>k6 hu p14 p18)
   let p20:=fun hu=>k131 p19 hu
   let p21:=fun hu=>k330 hu
   let p22:=fun hu=>k326 hu
   let p23:=fun hu=>k291 p13 hu
   let p24:=nn (fun hu=>k69 p22 p23 hu)
   let p25:=fun hu=>k307 p24 hu
   k72 p20 p21 p25
  have k467:c 5 = 0 → c 39 ≠ 2 → c 14 ≠ 2 → c 29 = 2 → c 41 = 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k151 a0 hu
   let p1:=fun hu=>k145 a0 hu
   k377 a3 a4 p0 p1 a5 a1 a2
  have k468:c 39 ≠ 2 → c 12 ≠ 1 → c 21 ≠ 2 → c 40 ≠ 0 → c 14 ≠ 2 → c 5 ≠ 2 → c 29 = 2 → c 41 = 1 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k467 hu a0 a4 a6 a7 a8
   let p1:=nn (fun hu=>k11 p0 hu a5)
   let p2:=fun hu=>k149 p1 hu
   let p3:=nn (fun hu=>k43 a9 p2 hu)
   let p4:=fun hu=>k214 hu p3
   let p5:=nn (fun hu=>k29 hu a1 p4)
   let p6:=fun hu=>k191 hu p5
   let p7:=fun hu=>k146 p1 hu
   let p8:=nn (fun hu=>k22 p6 p7 hu)
   let p9:=fun hu=>k267 hu a7
   let p10:=fun hu=>k361 a1 hu p4 a2 a0
   let p11:=fun hu=>k376 hu p10 a3 a0
   let p12:=nn (fun hu=>k46 hu p9 p11)
   let p13:=fun hu=>k260 p12 hu
   let p14:=nn (fun hu=>k73 p13 p10 hu)
   k199 p8 p14
  have k469:c 14 ≠ 2 → c 5 ≠ 2 → c 41 = 1 → c 29 ≠ 0 → c 46 = 1 → c 14 ≠ 1 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k364 a2 hu a3 a6 a0)
   let p1:=nn (fun hu=>k392 p0 a6 hu)
   let p2:=fun hu=>k216 hu p1
   let p3:=fun hu=>k49 p1 hu
   let p4:=nn (fun hu=>k32 hu a5 a0)
   let p5:=fun hu=>k223 p4 hu
   let p6:=fun hu=>k302 hu a2
   let p7:=nn (fun hu=>k61 a3 p6 hu)
   let p8:=nn (fun hu=>k468 hu p2 p3 p5 a0 a1 p7 a2 a6 a7)
   let p9:=fun hu=>k247 hu p8
   let p10:=nn (fun hu=>k465 hu p9 p1 a1 a7)
   let p11:=fun hu=>k218 hu p4
   let p12:=fun hu=>k321 hu
   let p13:=nn (fun hu=>k31 p11 p12 hu)
   let p14:=fun hu=>k221 p13 hu
   let p15:=fun hu=>k466 hu p14 a4
   let p16:=fun hu=>k319 p8 hu
   let p17:=nn (fun hu=>k90 p15 hu p16)
   let p18:=fun hu=>k189 hu p17
   k464 p10 p18 p9
  have k470:c 9 = 1 → c 45 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=nn (fun hu=>k90 hu p0 a1)
   let p2:=fun hu=>k329 hu
   let p3:=fun hu=>k186 a0 hu
   let p4:=nn (fun hu=>k89 p2 p3 hu)
   let p5:=fun hu=>k238 hu p4
   k466 p1 p5 a2
  have k471:c 1 = 2 → c 25 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k109 a0 hu
   let p1:=nn (fun hu=>k68 hu a2 p0)
   let p2:=fun hu=>k288 hu p1
   let p3:=fun hu=>k320 hu
   let p4:=fun hu=>k104 a0 hu
   let p5:=nn (fun hu=>k15 p3 hu p4)
   let p6:=fun hu=>k158 p5 hu
   k52 p2 p6 a1
  have k472:c 17 ≠ 2 → c 9 ≠ 1 → c 5 ≠ 2 → c 21 = 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k464 hu a1 a0
   k465 p0 a0 a3 a2 a4
  have k473:c 5 = 0 → c 37 ≠ 0 → c 39 ≠ 2 → c 28 ≠ 1 → c 21 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k151 a0 hu
   let p1:=nn (fun hu=>k57 p0 a3 hu)
   let p2:=fun hu=>k145 a0 hu
   let p3:=fun hu=>k216 hu a4
   let p4:=fun hu=>k49 a4 hu
   let p5:=fun hu=>k350 hu p2 p3 p4 a2
   let p6:=nn (fun hu=>k73 a1 p5 hu)
   k300 p1 p6
  have k474:c 45 ≠ 2 → c 5 ≠ 2 → c 28 ≠ 1 → c 21 = 1 → c 46 = 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k470 hu a0 a4
   let p1:=nn (fun hu=>k472 hu p0 a1 a3 a5)
   let p2:=fun hu=>k247 p1 hu
   let p3:=fun hu=>k41 hu p1
   let p4:=fun hu=>k443 hu p0 p2 p3
   let p5:=nn (fun hu=>k90 p4 hu a0)
   let p6:=fun hu=>k318 hu p5
   let p7:=nn (fun hu=>k78 hu p6 p2)
   let p8:=fun hu=>k311 hu p7
   let p9:=fun hu=>k473 hu p8 p2 a2 a3
   let p10:=nn (fun hu=>k11 p9 hu a1)
   let p11:=fun hu=>k146 p10 hu
   let p12:=fun hu=>k196 hu p1
   let p13:=nn (fun hu=>k22 hu p11 p12)
   let p14:=fun hu=>k191 p13 hu
   let p15:=fun hu=>k216 hu a3
   let p16:=fun hu=>k149 p10 hu
   let p17:=nn (fun hu=>k43 a5 p16 hu)
   let p18:=fun hu=>k214 hu p17
   k29 p14 p15 p18
  have k475:c 28 ≠ 1 → c 41 = 1 → c 21 = 1 → c 29 ≠ 0 → c 46 = 1 → c 30 ≠ 0 → c 14 ≠ 1 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k216 hu a2
   let p1:=fun hu=>k170 hu a4
   let p2:=fun hu=>k302 hu a1
   let p3:=nn (fun hu=>k61 a3 p2 hu)
   let p4:=fun hu=>k463 hu a0 p3 a5
   let p5:=nn (fun hu=>k474 hu p4 a0 a2 a4 a8)
   let p6:=fun hu=>k168 hu p5
   let p7:=nn (fun hu=>k16 hu p1 p6)
   let p8:=fun hu=>k163 p7 hu
   let p9:=nn (fun hu=>k469 hu p4 a1 a3 a4 a6 a7 a8)
   let p10:=fun hu=>k225 p9 hu
   let p11:=nn (fun hu=>k81 p8 hu p10)
   let p12:=fun hu=>k315 hu p11
   let p13:=fun hu=>k319 hu p5
   let p14:=nn (fun hu=>k78 hu p12 p13)
   let p15:=fun hu=>k311 hu p14
   let p16:=fun hu=>k473 hu p15 p13 a0 a2
   let p17:=nn (fun hu=>k11 p16 hu p4)
   let p18:=fun hu=>k149 p17 hu
   let p19:=nn (fun hu=>k43 a8 p18 hu)
   let p20:=fun hu=>k214 hu p19
   let p21:=nn (fun hu=>k29 hu p0 p20)
   let p22:=fun hu=>k191 hu p21
   let p23:=fun hu=>k146 p17 hu
   let p24:=fun hu=>k49 a2 hu
   let p25:=fun hu=>k361 p0 hu p20 p24 p13
   let p26:=nn (fun hu=>k73 p15 p25 hu)
   let p27:=fun hu=>k199 hu p26
   k22 p22 p23 p27
  have k476:c 39 ≠ 2 → c 5 ≠ 2 → c 20 = 2 → c 37 ≠ 1 → c 21 = 1 → c 46 = 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k262 a2 hu
   let p1:=nn (fun hu=>k73 hu a3 p0)
   let p2:=fun hu=>k311 p1 hu
   let p3:=nn (fun hu=>k78 p2 hu a0)
   let p4:=fun hu=>k318 p3 hu
   let p5:=nn (fun hu=>k376 a2 a3 hu a0)
   let p6:=fun hu=>k163 hu p5
   let p7:=fun hu=>k170 hu a5
   let p8:=nn (fun hu=>k16 p6 p7 hu)
   let p9:=fun hu=>k168 p8 hu
   let p10:=nn (fun hu=>k90 hu p4 p9)
   let p11:=fun hu=>k470 hu p9 a5
   let p12:=nn (fun hu=>k472 hu p11 a1 a4 a6)
   let p13:=fun hu=>k41 hu p12
   k443 p10 p11 a0 p13
  have k477:c 5 ≠ 2 → c 20 = 2 → c 19 ≠ 0 → c 37 ≠ 1 → c 21 = 1 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k476 hu a0 a1 a3 a4 a5 a2)
   let p1:=fun hu=>k247 hu p0
   let p2:=fun hu=>k319 p0 hu
   let p3:=fun hu=>k470 hu p2 a5
   k472 p1 p3 a0 a4 a2
  have k478:c 39 = 2 → c 17 ≠ 1 → c 0 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 hu a0
   let p1:=nn (fun hu=>k40 hu a1 p0)
   let p2:=fun hu=>k96 hu p1
   let p3:=fun hu=>k319 a0 hu
   let p4:=fun hu=>k470 hu p3 a3
   let p5:=fun hu=>k464 hu p4 p0
   k2 p2 p5 a2
  have k479:c 41 = 1 → c 21 = 1 → c 1 ≠ 2 → c 29 ≠ 0 → c 46 = 1 → c 30 ≠ 0 → c 32 ≠ 1 → c 14 ≠ 1 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k475 hu a0 a1 a3 a4 a5 a7 a8 a9)
   let p1:=fun hu=>k299 p0 hu
   let p2:=fun hu=>k173 hu p0
   let p3:=fun hu=>k60 p0 hu
   let p4:=fun hu=>k372 hu a6 a2 p2 p3
   let p5:=fun hu=>k267 hu a0
   let p6:=nn (fun hu=>k46 p4 p5 hu)
   let p7:=fun hu=>k262 p6 hu
   let p8:=nn (fun hu=>k73 hu p1 p7)
   let p9:=fun hu=>k311 p8 hu
   let p10:=fun hu=>k197 hu p8
   let p11:=nn (fun hu=>k477 hu p6 a9 p1 a1 a4)
   let p12:=fun hu=>k147 p11 hu
   let p13:=nn (fun hu=>k22 p10 hu p12)
   let p14:=fun hu=>k195 p13 hu
   let p15:=fun hu=>k327 hu
   let p16:=fun hu=>k271 a1 hu
   let p17:=nn (fun hu=>k70 p15 p16 hu)
   let p18:=fun hu=>k102 hu p17
   let p19:=fun hu=>k478 hu p14 p18 a4
   let p20:=nn (fun hu=>k78 p9 hu p19)
   let p21:=fun hu=>k318 p20 hu
   let p22:=nn (fun hu=>k376 p6 p1 hu p19)
   let p23:=fun hu=>k163 hu p22
   let p24:=fun hu=>k170 hu a4
   let p25:=nn (fun hu=>k16 p23 p24 hu)
   let p26:=fun hu=>k168 p25 hu
   let p27:=nn (fun hu=>k90 hu p21 p26)
   let p28:=fun hu=>k470 hu p26 a4
   let p29:=nn (fun hu=>k443 p27 p28 p19 hu)
   let p30:=fun hu=>k96 hu p29
   let p31:=fun hu=>k41 p29 hu
   let p32:=fun hu=>k464 hu p28 p31
   k2 p30 p32 p18
  have k480:c 17 ≠ 2 → c 9 ≠ 1 → c 39 ≠ 2 → c 20 ≠ 0 → c 40 ≠ 2 → c 21 = 1 → c 29 ≠ 0 → c 30 ≠ 0 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k464 hu a1 a0
   let p1:=fun hu=>k327 hu
   let p2:=fun hu=>k271 a5 hu
   let p3:=nn (fun hu=>k70 p1 p2 hu)
   let p4:=fun hu=>k102 hu p3
   let p5:=nn (fun hu=>k2 hu p0 p4)
   let p6:=fun hu=>k96 p5 hu
   let p7:=nn (fun hu=>k40 p6 hu a0)
   let p8:=fun hu=>k246 p7 hu
   let p9:=nn (fun hu=>k78 hu p8 a2)
   let p10:=fun hu=>k314 p9 hu
   let p11:=nn (fun hu=>k81 p10 hu a4)
   let p12:=fun hu=>k264 hu p11
   let p13:=nn (fun hu=>k46 a3 p12 hu)
   let p14:=nn (fun hu=>k376 p13 hu p10 a2)
   let p15:=fun hu=>k299 hu p14
   let p16:=nn (fun hu=>k465 p0 a0 a5 hu a8)
   let p17:=fun hu=>k153 p16 hu
   let p18:=nn (fun hu=>k57 hu p15 p17)
   let p19:=fun hu=>k203 hu p18
   let p20:=fun hu=>k463 p16 p15 hu a7
   let p21:=nn (fun hu=>k61 a6 hu p20)
   let p22:=fun hu=>k207 hu p21
   let p23:=fun hu=>k202 hu p13
   k26 p19 p22 p23
  have k481:c 45 ≠ 2 → c 39 ≠ 2 → c 20 ≠ 0 → c 40 ≠ 2 → c 21 = 1 → c 29 ≠ 0 → c 27 = 0 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k295 a6 hu
   let p1:=fun hu=>k460 hu
   let p2:=nn (fun hu=>k92 p0 hu p1)
   let p3:=fun hu=>k470 hu a0 p2
   let p4:=fun hu=>k292 a6 hu
   let p5:=nn (fun hu=>k480 hu p3 a1 a2 a3 a4 a5 p4 a7)
   let p6:=fun hu=>k41 hu p5
   let p7:=fun hu=>k443 hu p3 a1 p6
   let p8:=nn (fun hu=>k90 p7 hu a0)
   let p9:=fun hu=>k318 hu p8
   let p10:=nn (fun hu=>k78 hu p9 a1)
   let p11:=fun hu=>k314 p10 hu
   let p12:=nn (fun hu=>k81 p11 hu a3)
   let p13:=fun hu=>k264 hu p12
   let p14:=nn (fun hu=>k46 a2 p13 hu)
   let p15:=nn (fun hu=>k376 p14 hu p11 a1)
   let p16:=fun hu=>k299 hu p15
   let p17:=nn (fun hu=>k474 a0 hu p16 a4 p2 a7)
   let p18:=fun hu=>k153 p17 hu
   let p19:=nn (fun hu=>k57 hu p16 p18)
   let p20:=fun hu=>k203 hu p19
   let p21:=fun hu=>k463 p17 p16 hu p4
   let p22:=nn (fun hu=>k61 a5 hu p21)
   let p23:=fun hu=>k207 hu p22
   let p24:=fun hu=>k202 hu p14
   k26 p20 p23 p24
  have k482:c 39 ≠ 2 → c 20 ≠ 0 → c 40 ≠ 2 → c 21 = 1 → c 29 ≠ 0 → c 27 = 0 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k295 a5 hu
   let p1:=fun hu=>k460 hu
   let p2:=nn (fun hu=>k92 p0 hu p1)
   let p3:=fun hu=>k170 hu p2
   let p4:=nn (fun hu=>k481 hu a0 a1 a2 a3 a4 a5 a6)
   let p5:=fun hu=>k168 hu p4
   let p6:=nn (fun hu=>k16 hu p3 p5)
   let p7:=fun hu=>k163 p6 hu
   let p8:=nn (fun hu=>k81 p7 hu a2)
   let p9:=fun hu=>k264 hu p8
   let p10:=nn (fun hu=>k46 a1 p9 hu)
   let p11:=nn (fun hu=>k376 p10 hu p7 a0)
   let p12:=fun hu=>k299 hu p11
   let p13:=fun hu=>k315 hu p8
   let p14:=nn (fun hu=>k78 hu p13 a0)
   let p15:=fun hu=>k311 hu p14
   let p16:=fun hu=>k473 hu p15 a0 p12 a3
   let p17:=fun hu=>k216 hu a3
   let p18:=fun hu=>k49 a3 hu
   let p19:=nn (fun hu=>k361 p17 p11 hu p18 a0)
   let p20:=fun hu=>k214 p19 hu
   let p21:=nn (fun hu=>k43 a6 hu p20)
   let p22:=fun hu=>k149 hu p21
   let p23:=nn (fun hu=>k11 p16 p22 hu)
   let p24:=fun hu=>k153 p23 hu
   let p25:=nn (fun hu=>k57 hu p12 p24)
   let p26:=fun hu=>k203 hu p25
   let p27:=fun hu=>k292 a5 hu
   let p28:=fun hu=>k463 p23 p12 hu p27
   let p29:=nn (fun hu=>k61 a4 hu p28)
   let p30:=fun hu=>k207 hu p29
   let p31:=fun hu=>k202 hu p10
   k26 p26 p30 p31
  have k483:c 25 ≠ 2 → c 1 ≠ 0 → c 27 = 0 → c 32 ≠ 1 → c 14 ≠ 1 → c 4 ≠ 0 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k471 hu a0 a3
   let p1:=nn (fun hu=>k3 a1 hu p0)
   let p2:=nn (fun hu=>k392 p1 a6 hu)
   let p3:=fun hu=>k462 hu a0
   let p4:=fun hu=>k295 a2 hu
   let p5:=fun hu=>k460 hu
   let p6:=nn (fun hu=>k92 p4 hu p5)
   let p7:=fun hu=>k292 a2 hu
   let p8:=fun hu=>k479 hu p2 p0 p3 p6 p7 a3 a4 a6 a7
   let p9:=nn (fun hu=>k374 p8 a3 p0 a5 hu)
   let p10:=fun hu=>k228 p9 hu
   let p11:=nn (fun hu=>k84 hu p8 p10)
   let p12:=fun hu=>k266 hu p11
   let p13:=fun hu=>k225 p9 hu
   let p14:=nn (fun hu=>k482 hu p12 p13 p2 p3 a2 a7)
   let p15:=fun hu=>k327 hu
   let p16:=fun hu=>k271 p2 hu
   let p17:=nn (fun hu=>k70 p15 p16 hu)
   let p18:=fun hu=>k102 hu p17
   let p19:=nn (fun hu=>k478 p14 hu p18 p6)
   let p20:=fun hu=>k195 hu p19
   let p21:=fun hu=>k247 hu p14
   let p22:=fun hu=>k319 p14 hu
   let p23:=fun hu=>k470 hu p22 p6
   let p24:=nn (fun hu=>k472 p21 p23 hu p2 a7)
   let p25:=fun hu=>k147 p24 hu
   let p26:=nn (fun hu=>k22 hu p20 p25)
   let p27:=fun hu=>k197 p26 hu
   let p28:=fun hu=>k313 hu p14
   let p29:=nn (fun hu=>k73 p27 hu p28)
   let p30:=fun hu=>k299 hu p29
   let p31:=fun hu=>k153 p24 hu
   let p32:=nn (fun hu=>k57 hu p30 p31)
   let p33:=fun hu=>k203 hu p32
   let p34:=fun hu=>k463 p24 p30 hu p7
   let p35:=nn (fun hu=>k61 p3 hu p34)
   let p36:=fun hu=>k207 hu p35
   let p37:=fun hu=>k402 hu p12 p30 p28
   k26 p33 p36 p37
  have k484:c 41 = 2 → c 20 ≠ 0 → c 40 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k228 hu a0
   let p1:=nn (fun hu=>k32 hu a3 p0)
   let p2:=fun hu=>k223 p1 hu
   let p3:=fun hu=>k268 hu a0
   let p4:=nn (fun hu=>k46 a1 hu p3)
   let p5:=fun hu=>k264 p4 hu
   k81 p2 p5 a2
  have k485:c 5 = 2 → c 39 = 2 → c 12 ≠ 2 → c 41 ≠ 0 → c 29 ≠ 2 → c 14 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k43 a6 hu p0)
   let p2:=fun hu=>k213 hu p1
   let p3:=nn (fun hu=>k29 hu p2 a2)
   let p4:=fun hu=>k191 hu p3
   let p5:=fun hu=>k147 a0 hu
   let p6:=nn (fun hu=>k22 p4 hu p5)
   let p7:=fun hu=>k198 p6 hu
   let p8:=fun hu=>k313 hu a1
   let p9:=nn (fun hu=>k73 hu p7 p8)
   let p10:=fun hu=>k260 hu p9
   let p11:=fun hu=>k316 a1 hu
   let p12:=fun hu=>k484 hu p10 p11 a5
   let p13:=nn (fun hu=>k84 a3 hu p12)
   let p14:=fun hu=>k302 hu p13
   let p15:=nn (fun hu=>k61 hu p14 a4)
   let p16:=fun hu=>k206 hu p15
   let p17:=fun hu=>k298 hu p9
   let p18:=fun hu=>k153 a0 hu
   let p19:=nn (fun hu=>k57 p17 hu p18)
   let p20:=fun hu=>k204 hu p19
   let p21:=fun hu=>k267 hu p13
   let p22:=nn (fun hu=>k46 p10 p21 hu)
   let p23:=fun hu=>k202 hu p22
   k26 p16 p20 p23
  have k486:c 8 = 1 → c 3 ≠ 2 → c 27 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k126 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a1)
   let p2:=fun hu=>k113 hu p1
   let p3:=fun hu=>k295 a2 hu
   let p4:=fun hu=>k460 hu
   let p5:=nn (fun hu=>k92 p3 hu p4)
   let p6:=fun hu=>k123 hu p5
   let p7:=fun hu=>k292 a2 hu
   let p8:=fun hu=>k176 a0 hu
   let p9:=nn (fun hu=>k64 p7 p8 hu)
   let p10:=fun hu=>k121 hu p9
   k5 p2 p6 p10
  have k487:c 20 ≠ 0 → c 5 ≠ 2 → c 40 ≠ 2 → c 41 ≠ 0 → c 29 ≠ 2 → c 27 = 0 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k484 hu a0 a2 a6
   let p1:=nn (fun hu=>k84 a3 hu p0)
   let p2:=fun hu=>k302 hu p1
   let p3:=nn (fun hu=>k61 hu p2 a4)
   let p4:=fun hu=>k206 hu p3
   let p5:=fun hu=>k267 hu p1
   let p6:=nn (fun hu=>k46 a0 p5 hu)
   let p7:=fun hu=>k202 hu p6
   let p8:=nn (fun hu=>k26 p4 hu p7)
   let p9:=fun hu=>k204 p8 hu
   let p10:=fun hu=>k210 p8 hu
   let p11:=fun hu=>k248 hu p3
   let p12:=fun hu=>k322 hu
   let p13:=nn (fun hu=>k42 p11 p12 hu)
   let p14:=fun hu=>k252 p13 hu
   let p15:=nn (fun hu=>k76 hu p10 p14)
   let p16:=fun hu=>k178 hu p15
   let p17:=fun hu=>k308 hu p15
   let p18:=fun hu=>k330 hu
   let p19:=nn (fun hu=>k72 p17 p18 hu)
   let p20:=fun hu=>k132 hu p19
   let p21:=fun hu=>k486 hu p20 a5
   let p22:=nn (fun hu=>k17 p16 p21 hu)
   let p23:=fun hu=>k174 p22 hu
   let p24:=nn (fun hu=>k57 hu p9 p23)
   let p25:=fun hu=>k151 hu p24
   let p26:=fun hu=>k292 a5 hu
   let p27:=fun hu=>k177 p22 hu
   let p28:=nn (fun hu=>k64 p26 hu p27)
   let p29:=fun hu=>k155 hu p28
   k11 p25 p29 a1
  have k488:c 28 = 2 → c 38 ≠ 2 → c 8 ≠ 1 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k17 hu a2 p0)
   let p2:=fun hu=>k178 p1 hu
   let p3:=fun hu=>k205 hu a0
   let p4:=nn (fun hu=>k26 a3 hu p3)
   let p5:=fun hu=>k210 p4 hu
   k76 p2 p5 a1
  have k489:c 28 = 0 → c 8 ≠ 1 → c 5 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k151 hu a0
   let p1:=nn (fun hu=>k11 p0 hu a2)
   let p2:=fun hu=>k155 p1 hu
   let p3:=fun hu=>k172 hu a0
   let p4:=nn (fun hu=>k17 p3 a1 hu)
   let p5:=fun hu=>k177 p4 hu
   k64 a3 p2 p5
  have k490:c 8 ≠ 1 → c 28 ≠ 1 → c 11 ≠ 0 → c 5 ≠ 2 → c 29 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k489 hu a0 a3 a5
   let p2:=nn (fun hu=>k57 p1 a1 hu)
   let p3:=nn (fun hu=>k488 p2 hu a0 a2)
   let p4:=fun hu=>k252 hu p3
   let p5:=nn (fun hu=>k42 hu p0 p4)
   let p6:=fun hu=>k205 hu p2
   let p7:=nn (fun hu=>k26 a2 hu p6)
   let p8:=fun hu=>k207 p7 hu
   let p9:=nn (fun hu=>k61 hu p8 a4)
   k248 p5 p9
  have k491:c 39 = 2 → c 12 ≠ 2 → c 41 ≠ 0 → c 29 ≠ 2 → c 27 = 0 → c 14 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k330 hu
   let p2:=fun hu=>k485 hu a0 a1 a2 a3 a5 a6
   let p3:=fun hu=>k316 a0 hu
   let p4:=nn (fun hu=>k487 hu p2 p3 a2 a3 a4 a5)
   let p5:=fun hu=>k260 p4 hu
   let p6:=fun hu=>k313 hu a0
   let p7:=nn (fun hu=>k73 p5 hu p6)
   let p8:=fun hu=>k299 hu p7
   let p9:=fun hu=>k200 hu p4
   let p10:=fun hu=>k292 a4 hu
   let p11:=nn (fun hu=>k490 hu p8 p9 p2 a3 p10)
   let p12:=nn (fun hu=>k486 p11 hu a4)
   let p13:=fun hu=>k132 p12 hu
   let p14:=nn (fun hu=>k72 hu p1 p13)
   let p15:=fun hu=>k308 p14 hu
   let p16:=fun hu=>k179 p11 hu
   let p17:=nn (fun hu=>k76 p15 p16 hu)
   let p18:=fun hu=>k252 hu p17
   let p19:=nn (fun hu=>k42 hu p0 p18)
   let p20:=fun hu=>k248 p19 hu
   let p21:=fun hu=>k211 hu p17
   let p22:=nn (fun hu=>k26 p9 hu p21)
   let p23:=fun hu=>k207 p22 hu
   k61 p20 p23 a3
  have k492:c 8 = 1 → c 39 ≠ 2 → c 21 ≠ 1 → c 41 ≠ 0 → c 29 ≠ 2 → c 27 = 0 → c 14 ≠ 1 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k330 hu
   let p2:=nn (fun hu=>k486 a0 hu a5)
   let p3:=fun hu=>k132 p2 hu
   let p4:=nn (fun hu=>k72 hu p1 p3)
   let p5:=fun hu=>k308 p4 hu
   let p6:=fun hu=>k179 a0 hu
   let p7:=nn (fun hu=>k76 p5 p6 hu)
   let p8:=fun hu=>k252 hu p7
   let p9:=nn (fun hu=>k42 hu p0 p8)
   let p10:=fun hu=>k248 p9 hu
   let p11:=nn (fun hu=>k61 p10 hu a4)
   let p12:=fun hu=>k207 hu p11
   let p13:=fun hu=>k211 hu p7
   let p14:=nn (fun hu=>k26 hu p12 p13)
   let p15:=fun hu=>k203 p14 hu
   let p16:=fun hu=>k173 a0 hu
   let p17:=nn (fun hu=>k57 p15 p16 hu)
   let p18:=fun hu=>k300 p17 hu
   let p19:=fun hu=>k302 p11 hu
   let p20:=nn (fun hu=>k84 a3 p19 hu)
   let p21:=fun hu=>k200 p14 hu
   let p22:=nn (fun hu=>k484 p20 p21 hu a6)
   let p23:=fun hu=>k83 hu p22
   let p24:=fun hu=>k343 hu p18 p23 p21
   let p25:=nn (fun hu=>k78 p24 hu a1)
   let p26:=fun hu=>k246 hu p25
   let p27:=fun hu=>k268 hu p20
   let p28:=nn (fun hu=>k46 p21 hu p27)
   let p29:=fun hu=>k261 p28 hu
   let p30:=nn (fun hu=>k73 hu p29 p18)
   let p31:=fun hu=>k197 hu p30
   let p32:=nn (fun hu=>k384 a2 p26 a8 p31 a7 hu)
   let p33:=fun hu=>k295 a5 hu
   let p34:=fun hu=>k460 hu
   let p35:=nn (fun hu=>k92 p33 hu p34)
   let p36:=fun hu=>k170 hu p35
   let p37:=fun hu=>k165 hu p22
   let p38:=nn (fun hu=>k16 hu p36 p37)
   let p39:=fun hu=>k166 p38 hu
   let p40:=fun hu=>k318 p25 hu
   let p41:=nn (fun hu=>k90 p39 p40 hu)
   k190 p32 p41
  have k493:c 28 = 2 → c 20 ≠ 0 → c 39 ≠ 2 → c 21 ≠ 1 → c 41 ≠ 0 → c 29 ≠ 2 → c 27 = 0 → c 14 ≠ 1 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k300 a0 hu
   let p1:=fun hu=>k153 hu a0
   let p2:=nn (fun hu=>k487 a1 p1 hu a4 a5 a6 a7)
   let p3:=fun hu=>k83 hu p2
   let p4:=fun hu=>k343 hu p0 p3 a1
   let p5:=nn (fun hu=>k78 p4 hu a2)
   let p6:=fun hu=>k246 hu p5
   let p7:=fun hu=>k265 hu p2
   let p8:=nn (fun hu=>k46 a1 hu p7)
   let p9:=fun hu=>k261 p8 hu
   let p10:=nn (fun hu=>k73 hu p9 p0)
   let p11:=fun hu=>k197 hu p10
   let p12:=fun hu=>k295 a6 hu
   let p13:=fun hu=>k460 hu
   let p14:=nn (fun hu=>k92 p12 hu p13)
   let p15:=fun hu=>k170 hu p14
   let p16:=fun hu=>k165 hu p2
   let p17:=nn (fun hu=>k16 hu p15 p16)
   let p18:=fun hu=>k166 p17 hu
   let p19:=fun hu=>k318 p5 hu
   let p20:=nn (fun hu=>k90 p18 p19 hu)
   let p21:=fun hu=>k190 hu p20
   let p22:=nn (fun hu=>k379 hu a3 a9 p11 a8 p21)
   k381 p6 p22 a3 p21
  have k494:c 20 ≠ 0 → c 28 ≠ 1 → c 21 = 2 → c 21 ≠ 1 → c 41 ≠ 0 → c 29 ≠ 2 → c 27 = 0 → c 14 ≠ 1 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k217 hu a2
   let p1:=fun hu=>k491 hu p0 a4 a5 a6 a7 a9
   let p2:=fun hu=>k493 hu a0 p1 a3 a4 a5 a6 a7 a8 a9
   let p3:=nn (fun hu=>k57 hu a1 p2)
   let p4:=fun hu=>k492 hu p1 a3 a4 a5 a6 a7 a8 a9
   let p5:=fun hu=>k292 a6 hu
   let p6:=nn (fun hu=>k489 p3 p4 hu p5)
   let p7:=fun hu=>k150 p6 hu
   let p8:=nn (fun hu=>k43 a9 hu p7)
   let p9:=fun hu=>k213 hu p8
   let p10:=nn (fun hu=>k29 hu p9 p0)
   let p11:=fun hu=>k191 hu p10
   let p12:=fun hu=>k147 p6 hu
   let p13:=nn (fun hu=>k22 p11 hu p12)
   let p14:=fun hu=>k195 p13 hu
   let p15:=nn (fun hu=>k371 a2 p12 p9 hu)
   let p16:=fun hu=>k183 p15 hu
   let p17:=nn (fun hu=>k40 hu p14 p16)
   let p18:=fun hu=>k245 p17 hu
   let p19:=nn (fun hu=>k78 p18 hu p1)
   let p20:=fun hu=>k318 p19 hu
   let p21:=fun hu=>k190 p15 hu
   let p22:=nn (fun hu=>k90 hu p20 p21)
   let p23:=fun hu=>k166 hu p22
   let p24:=fun hu=>k295 a6 hu
   let p25:=fun hu=>k460 hu
   let p26:=nn (fun hu=>k92 p24 hu p25)
   let p27:=fun hu=>k170 hu p26
   let p28:=nn (fun hu=>k16 p23 p27 hu)
   let p29:=fun hu=>k298 p3 hu
   let p30:=fun hu=>k198 p13 hu
   let p31:=nn (fun hu=>k73 p29 p30 hu)
   let p32:=fun hu=>k262 hu p31
   let p33:=nn (fun hu=>k46 a0 hu p32)
   let p34:=fun hu=>k267 p33 hu
   let p35:=nn (fun hu=>k84 a4 p34 hu)
   let p36:=nn (fun hu=>k484 p35 a0 hu a7)
   k165 p28 p36
  have k495:c 28 ≠ 1 → c 21 = 2 → c 21 ≠ 1 → c 41 ≠ 0 → c 29 ≠ 2 → c 27 = 0 → c 14 ≠ 1 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k217 hu a1
   let p1:=fun hu=>k491 hu p0 a3 a4 a5 a6 a8
   let p2:=fun hu=>k492 hu p1 a2 a3 a4 a5 a6 a7 a8
   let p3:=nn (fun hu=>k494 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p4:=fun hu=>k200 hu p3
   let p5:=fun hu=>k292 a5 hu
   let p6:=nn (fun hu=>k490 p2 a0 p4 hu a4 p5)
   let p7:=fun hu=>k150 p6 hu
   let p8:=nn (fun hu=>k43 a8 hu p7)
   let p9:=fun hu=>k213 hu p8
   let p10:=nn (fun hu=>k29 hu p9 p0)
   let p11:=fun hu=>k191 hu p10
   let p12:=fun hu=>k147 p6 hu
   let p13:=nn (fun hu=>k22 p11 hu p12)
   let p14:=fun hu=>k195 p13 hu
   let p15:=nn (fun hu=>k371 a1 p12 p9 hu)
   let p16:=fun hu=>k183 p15 hu
   let p17:=nn (fun hu=>k40 hu p14 p16)
   let p18:=fun hu=>k245 p17 hu
   let p19:=nn (fun hu=>k78 p18 hu p1)
   let p20:=fun hu=>k318 p19 hu
   let p21:=fun hu=>k190 p15 hu
   let p22:=nn (fun hu=>k90 hu p20 p21)
   let p23:=fun hu=>k166 hu p22
   let p24:=fun hu=>k295 a5 hu
   let p25:=fun hu=>k460 hu
   let p26:=nn (fun hu=>k92 p24 hu p25)
   let p27:=fun hu=>k170 hu p26
   let p28:=fun hu=>k263 p3 hu
   let p29:=fun hu=>k315 p19 hu
   let p30:=nn (fun hu=>k81 p28 p29 hu)
   let p31:=fun hu=>k165 hu p30
   k16 p23 p27 p31
  have k496:c 10 ≠ 0 → c 45 ≠ 0 → c 10 ≠ 2 → c 39 ≠ 2 → c 21 ≠ 1 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k22 a0 hu a2)
   let p1:=fun hu=>k195 p0 hu
   let p2:=nn (fun hu=>k379 a2 a4 a6 a0 a5 hu)
   let p3:=fun hu=>k183 p2 hu
   let p4:=nn (fun hu=>k40 hu p1 p3)
   let p5:=fun hu=>k245 p4 hu
   let p6:=fun hu=>k190 p2 hu
   let p7:=nn (fun hu=>k90 a1 hu p6)
   let p8:=fun hu=>k318 hu p7
   k78 p5 p8 a3
  have k497:c 10 = 0 → c 5 ≠ 1 → c 12 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=nn (fun hu=>k29 p0 hu a2)
   let p2:=fun hu=>k213 p1 hu
   let p3:=fun hu=>k145 hu a0
   let p4:=nn (fun hu=>k11 p3 a1 hu)
   let p5:=fun hu=>k150 p4 hu
   k43 a3 p2 p5
  have k498:c 20 = 0 → c 10 ≠ 0 → c 37 ≠ 1 → c 39 ≠ 2 → c 21 ≠ 1 → c 7 ≠ 1 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k263 a0 hu
   let p1:=fun hu=>k260 a0 hu
   let p2:=nn (fun hu=>k73 p1 a2 hu)
   let p3:=fun hu=>k199 hu p2
   let p4:=nn (fun hu=>k496 a1 hu p3 a3 a4 a6 a7)
   let p5:=fun hu=>k317 hu p4
   let p6:=nn (fun hu=>k78 p5 hu a3)
   let p7:=fun hu=>k315 p6 hu
   let p8:=fun hu=>k166 hu p4
   let p9:=nn (fun hu=>k16 p8 a5 hu)
   let p10:=fun hu=>k165 p9 hu
   k81 p0 p7 p10
  have k499:c 41 = 1 → c 20 ≠ 0 → c 11 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k302 hu a0
   let p1:=nn (fun hu=>k61 hu p0 a3)
   let p2:=fun hu=>k206 hu p1
   let p3:=fun hu=>k267 hu a0
   let p4:=nn (fun hu=>k46 a1 p3 hu)
   let p5:=fun hu=>k202 hu p4
   k26 p2 a2 p5
  have k500:c 4 = 1 → c 4 ≠ 0 → c 42 ≠ 2 → c 19 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k143 a0 hu
   let p1:=nn (fun hu=>k87 hu p0 a2)
   let p2:=fun hu=>k273 hu p1
   let p3:=fun hu=>k325 hu
   let p4:=fun hu=>k140 a0 hu
   let p5:=fun hu=>k110 hu p1
   let p6:=fun hu=>k137 a0 hu
   let p7:=nn (fun hu=>k55 hu p6 a4)
   let p8:=fun hu=>k134 a0 hu
   let p9:=nn (fun hu=>k483 hu p5 p7 p4 p8 a1 a2 a3)
   let p10:=fun hu=>k289 p9 hu
   let p11:=nn (fun hu=>k68 hu p4 p10)
   let p12:=fun hu=>k53 hu p9
   let p13:=nn (fun hu=>k332 p11 p12 hu)
   let p14:=fun hu=>k106 p13 hu
   let p15:=nn (fun hu=>k67 p3 hu p14)
   let p16:=fun hu=>k269 hu p15
   let p17:=nn (fun hu=>k48 p2 p16 hu)
   let p18:=fun hu=>k304 p11 hu
   let p19:=fun hu=>k287 p9 hu
   let p20:=nn (fun hu=>k495 hu p17 p16 p18 p19 p7 p8 a2 a3)
   let p21:=fun hu=>k152 hu p20
   let p22:=fun hu=>k217 hu p17
   let p23:=fun hu=>k497 hu p21 p22 a3
   let p24:=fun hu=>k295 p7 hu
   let p25:=fun hu=>k460 hu
   let p26:=nn (fun hu=>k92 p24 hu p25)
   let p27:=fun hu=>k170 hu p26
   let p28:=fun hu=>k299 p20 hu
   let p29:=fun hu=>k491 hu p22 p18 p19 p7 p8 a3
   let p30:=fun hu=>k498 hu p23 p28 p29 p16 p27 a2 a3
   let p31:=fun hu=>k204 hu p20
   let p32:=fun hu=>k499 hu p30 p31 p19
   let p33:=nn (fun hu=>k84 p18 p32 hu)
   let p34:=nn (fun hu=>k484 p33 p30 hu p8)
   let p35:=fun hu=>k165 hu p34
   let p36:=nn (fun hu=>k16 hu p27 p35)
   let p37:=fun hu=>k166 p36 hu
   let p38:=nn (fun hu=>k496 p23 p37 hu p29 p16 a2 a3)
   let p39:=fun hu=>k199 p38 hu
   let p40:=fun hu=>k83 hu p34
   let p41:=fun hu=>k343 hu p39 p40 p30
   let p42:=nn (fun hu=>k78 p41 hu p29)
   let p43:=fun hu=>k246 hu p42
   let p44:=nn (fun hu=>k381 p43 p38 p16 hu)
   let p45:=fun hu=>k318 p42 hu
   let p46:=nn (fun hu=>k90 p37 p45 hu)
   k190 p44 p46
  have k501:c 45 ≠ 0 → c 41 ≠ 1 → c 20 ≠ 0 → c 21 ≠ 1 → c 10 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 2 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k496 a4 a0 hu a5 a3 a7 a8)
   let p1:=fun hu=>k199 p0 hu
   let p2:=fun hu=>k382 a2 hu p1 a1 a6
   let p3:=nn (fun hu=>k78 p2 hu a5)
   let p4:=fun hu=>k246 hu p3
   let p5:=nn (fun hu=>k381 p4 p0 a3 hu)
   let p6:=fun hu=>k318 p3 hu
   let p7:=nn (fun hu=>k90 a0 p6 hu)
   k190 p5 p7
  have k502:c 30 = 2 → c 8 ≠ 1 → c 26 ≠ 1 → c 16 ≠ 2 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k121 hu a0
   let p1:=nn (fun hu=>k5 a4 hu p0)
   let p2:=fun hu=>k117 p1 hu
   let p3:=nn (fun hu=>k38 hu p2 a3)
   let p4:=fun hu=>k242 p3 hu
   let p5:=fun hu=>k177 hu a0
   let p6:=nn (fun hu=>k17 hu a1 p5)
   let p7:=fun hu=>k125 hu p6
   let p8:=fun hu=>k114 p1 hu
   let p9:=nn (fun hu=>k6 p7 p8 hu)
   let p10:=fun hu=>k130 p9 hu
   k54 p4 a2 p10
  have k503:c 8 ≠ 1 → c 26 ≠ 1 → c 16 ≠ 2 → c 30 ≠ 1 → c 37 ≠ 1 → c 2 ≠ 0 → c 10 ≠ 0 → c 27 ≠ 2 → c 28 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k502 hu a0 a1 a2 a5
   let p1:=nn (fun hu=>k64 hu a3 p0)
   let p2:=fun hu=>k175 hu p1
   let p3:=nn (fun hu=>k17 p2 a0 hu)
   let p4:=fun hu=>k174 p3 hu
   let p5:=nn (fun hu=>k57 hu a8 p4)
   let p6:=fun hu=>k298 p5 hu
   let p7:=nn (fun hu=>k417 p1 hu a9 a7)
   let p8:=fun hu=>k146 p7 hu
   let p9:=nn (fun hu=>k22 a6 p8 hu)
   let p10:=fun hu=>k199 p9 hu
   k73 p6 a4 p10
  have k504:c 3 = 2 → c 26 ≠ 1 → c 16 ≠ 2 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k54 hu a1 p0)
   let p2:=fun hu=>k242 hu p1
   let p3:=fun hu=>k115 hu a0
   let p4:=nn (fun hu=>k5 a3 hu p3)
   let p5:=fun hu=>k117 p4 hu
   k38 p2 p5 a2
  have k505:c 37 = 2 → c 10 ≠ 0 → c 5 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 hu a0
   let p1:=nn (fun hu=>k57 hu a3 p0)
   let p2:=fun hu=>k151 hu p1
   let p3:=fun hu=>k199 hu a0
   let p4:=nn (fun hu=>k22 a1 hu p3)
   let p5:=fun hu=>k146 hu p4
   k11 p2 p5 a2
  have k506:c 41 = 1 → c 32 ≠ 2 → c 4 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 hu a0
   let p1:=nn (fun hu=>k68 hu p0 a1)
   let p2:=fun hu=>k139 hu p1
   let p3:=fun hu=>k227 hu a0
   let p4:=nn (fun hu=>k32 a3 p3 hu)
   let p5:=fun hu=>k135 hu p4
   k7 p2 a2 p5
  have k507:c 40 = 2 → c 39 ≠ 1 → c 45 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k316 hu a0
   let p1:=nn (fun hu=>k78 hu a1 p0)
   let p2:=fun hu=>k317 p1 hu
   let p3:=fun hu=>k165 hu a0
   let p4:=nn (fun hu=>k16 a3 hu p3)
   let p5:=fun hu=>k167 p4 hu
   k90 p2 p5 a2
  have k508:c 8 = 1 → c 38 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k126 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a2)
   let p2:=fun hu=>k131 p1 hu
   let p3:=fun hu=>k330 hu
   let p4:=fun hu=>k179 a0 hu
   let p5:=nn (fun hu=>k76 a1 p4 hu)
   let p6:=fun hu=>k309 hu p5
   k72 p2 p3 p6
  have k509:c 41 = 1 → c 30 ≠ 1 → c 4 ≠ 1 → c 15 = 2 → c 28 ≠ 1 → c 46 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k305 hu a0
   let p1:=fun hu=>k302 hu a0
   let p2:=fun hu=>k229 hu a5
   let p3:=nn (fun hu=>k506 a0 hu a2 p2)
   let p4:=fun hu=>k109 hu p3
   let p5:=nn (fun hu=>k348 hu p0 p1 p4)
   let p6:=fun hu=>k208 hu p5
   let p7:=fun hu=>k289 hu p3
   let p8:=fun hu=>k462 hu p7
   let p9:=fun hu=>k403 hu p6 p8
   let p10:=fun hu=>k324 hu
   let p11:=fun hu=>k236 a3 hu
   let p12:=nn (fun hu=>k51 p10 hu p11)
   let p13:=fun hu=>k283 p12 hu
   let p14:=fun hu=>k234 a3 hu
   let p15:=fun hu=>k122 hu a5
   let p16:=fun hu=>k504 hu p13 p14 p15
   let p17:=fun hu=>k508 hu p9 p16
   let p18:=fun hu=>k502 hu p17 p13 p14 p15
   let p19:=nn (fun hu=>k64 hu a1 p18)
   let p20:=fun hu=>k175 hu p19
   let p21:=nn (fun hu=>k17 p20 p17 hu)
   let p22:=fun hu=>k174 p21 hu
   let p23:=nn (fun hu=>k370 p5 hu p17 p22)
   let p24:=nn (fun hu=>k57 hu a4 p22)
   k203 p23 p24
  have k510:c 28 ≠ 2 → c 28 ≠ 1 → c 29 ≠ 0 → c 11 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k57 hu a1 a0)
   let p1:=fun hu=>k203 hu p0
   let p2:=nn (fun hu=>k26 p1 hu a3)
   let p3:=fun hu=>k370 hu p1 a4 a0
   let p4:=nn (fun hu=>k61 a2 hu p3)
   k207 p2 p4
  have k511:c 5 = 0 → c 42 ≠ 0 → c 19 ≠ 2 → c 9 ≠ 1 → c 5 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k148 a0 hu
   let p1:=nn (fun hu=>k43 p0 hu a2)
   let p2:=fun hu=>k213 hu p1
   let p3:=fun hu=>k145 a0 hu
   let p4:=nn (fun hu=>k22 p3 a5 hu)
   let p5:=fun hu=>k193 p4 hu
   let p6:=nn (fun hu=>k29 hu p2 p5)
   let p7:=fun hu=>k215 p6 hu
   let p8:=fun hu=>k196 p4 hu
   let p9:=fun hu=>k464 hu a3 p8
   let p10:=fun hu=>k465 p9 p8 hu a4 p0
   let p11:=fun hu=>k258 p1 hu
   let p12:=nn (fun hu=>k87 a1 p11 hu)
   let p13:=fun hu=>k275 hu p12
   k48 p7 p10 p13
  have k512:c 9 ≠ 1 → c 19 ≠ 2 → c 4 ≠ 2 → c 5 = 0 → c 5 ≠ 2 → c 10 ≠ 1 → c 14 ≠ 0 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k511 a3 hu a1 a0 a4 a5)
   let p1:=fun hu=>k110 hu p0
   let p2:=fun hu=>k88 p0 hu
   let p3:=fun hu=>k145 a3 hu
   let p4:=nn (fun hu=>k22 p3 a5 hu)
   let p5:=fun hu=>k196 p4 hu
   let p6:=fun hu=>k464 hu a0 p5
   let p7:=fun hu=>k148 a3 hu
   let p8:=fun hu=>k465 p6 p5 hu a4 p7
   let p9:=fun hu=>k392 hu p2 p8
   let p10:=nn (fun hu=>k3 p1 p9 hu)
   let p11:=fun hu=>k142 hu p0
   let p12:=nn (fun hu=>k7 p11 hu a2)
   let p13:=fun hu=>k140 p12 hu
   let p14:=nn (fun hu=>k471 p10 hu p13)
   let p15:=fun hu=>k287 p14 hu
   let p16:=nn (fun hu=>k61 a7 hu p15)
   let p17:=fun hu=>k109 p10 hu
   let p18:=nn (fun hu=>k68 hu p13 p17)
   let p19:=fun hu=>k304 p18 hu
   let p20:=fun hu=>k134 p12 hu
   let p21:=nn (fun hu=>k32 a6 p20 hu)
   let p22:=fun hu=>k228 p21 hu
   let p23:=nn (fun hu=>k84 p19 hu p22)
   k302 p16 p23
  have k513:c 15 = 1 → c 16 ≠ 2 → c 26 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k233 a0 hu
   let p1:=nn (fun hu=>k38 hu p0 a1)
   let p2:=fun hu=>k242 p1 hu
   let p3:=fun hu=>k324 hu
   let p4:=fun hu=>k235 a0 hu
   let p5:=nn (fun hu=>k51 p3 p4 hu)
   let p6:=fun hu=>k284 p5 hu
   k54 p2 a2 p6
  have k514:c 21 = 1 → c 46 = 1 → c 5 = 0 → c 5 ≠ 2 → c 37 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k145 a2 hu
   let p1:=fun hu=>k216 hu a0
   let p2:=fun hu=>k49 a0 hu
   let p3:=nn (fun hu=>k350 a4 p0 p1 p2 hu)
   let p4:=fun hu=>k299 hu a4
   let p5:=fun hu=>k148 a2 hu
   let p6:=nn (fun hu=>k474 hu a3 p4 a0 a1 p5)
   k319 p3 p6
  have k515:c 42 ≠ 2 → c 21 ≠ 1 → c 41 ≠ 0 → c 8 ≠ 1 → c 32 ≠ 1 → c 42 ≠ 1 → c 30 ≠ 0 → c 5 ≠ 2 → c 37 = 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k299 hu a8
   let p1:=nn (fun hu=>k87 hu a5 a0)
   let p2:=fun hu=>k110 hu p1
   let p3:=fun hu=>k392 hu a0 a1
   let p4:=nn (fun hu=>k3 p2 p3 hu)
   let p5:=nn (fun hu=>k471 p4 hu a4)
   let p6:=fun hu=>k287 p5 hu
   let p7:=nn (fun hu=>k490 a3 p0 hu a7 p6 a6)
   let p8:=fun hu=>k200 p7 hu
   let p9:=fun hu=>k261 hu a8
   let p10:=nn (fun hu=>k46 p8 p9 hu)
   let p11:=fun hu=>k206 p7 hu
   let p12:=fun hu=>k364 hu p3 p11 a0 a9
   let p13:=nn (fun hu=>k84 a2 p12 hu)
   k268 p10 p13
  have k516:c 27 = 2 → c 19 = 1 → c 5 = 0 → c 4 ≠ 0 → c 5 ≠ 2 → c 37 = 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k213 hu a1
   let p1:=fun hu=>k145 a2 hu
   let p2:=fun hu=>k198 hu a5
   let p3:=nn (fun hu=>k22 p1 p2 hu)
   let p4:=fun hu=>k193 p3 hu
   let p5:=nn (fun hu=>k29 hu p0 p4)
   let p6:=fun hu=>k215 p5 hu
   let p7:=fun hu=>k138 hu a0
   let p8:=nn (fun hu=>k7 a3 hu p7)
   let p9:=fun hu=>k134 p8 hu
   let p10:=nn (fun hu=>k32 hu p9 a6)
   let p11:=fun hu=>k229 p10 hu
   let p12:=fun hu=>k297 a0 hu
   let p13:=nn (fun hu=>k92 p11 hu p12)
   let p14:=fun hu=>k514 hu p13 a2 a4 a5
   let p15:=nn (fun hu=>k48 p6 p14 hu)
   let p16:=fun hu=>k226 p10 hu
   let p17:=fun hu=>k154 a2 hu
   let p18:=fun hu=>k294 a0 hu
   let p19:=nn (fun hu=>k64 p17 hu p18)
   let p20:=fun hu=>k176 hu p19
   let p21:=fun hu=>k140 p8 hu
   let p22:=fun hu=>k258 a1 hu
   let p23:=nn (fun hu=>k515 hu p14 p16 p20 p21 p22 p17 a4 a5 a6)
   k275 p15 p23
  have k517:c 19 ≠ 2 → c 5 ≠ 1 → c 4 ≠ 0 → c 5 ≠ 2 → c 37 = 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k11 hu a1 a3)
   let p1:=fun hu=>k154 p0 hu
   let p2:=fun hu=>k331 hu p1 a1 a0
   let p3:=fun hu=>k148 p0 hu
   let p4:=nn (fun hu=>k43 p3 hu a0)
   let p5:=fun hu=>k516 hu p4 p0 a2 a3 a4 a5
   let p6:=nn (fun hu=>k55 hu p2 p5)
   let p7:=fun hu=>k295 p6 hu
   let p8:=fun hu=>k145 p0 hu
   let p9:=fun hu=>k437 p8 hu
   let p10:=nn (fun hu=>k92 p7 hu p9)
   let p11:=fun hu=>k230 hu p10
   let p12:=nn (fun hu=>k32 hu p11 a5)
   let p13:=fun hu=>k226 p12 hu
   let p14:=fun hu=>k213 hu p4
   let p15:=fun hu=>k198 hu a4
   let p16:=nn (fun hu=>k22 p8 p15 hu)
   let p17:=fun hu=>k193 p16 hu
   let p18:=nn (fun hu=>k29 hu p14 p17)
   let p19:=fun hu=>k215 p18 hu
   let p20:=fun hu=>k514 hu p10 p0 a3 a4
   let p21:=nn (fun hu=>k48 p19 p20 hu)
   let p22:=fun hu=>k275 p21 hu
   let p23:=fun hu=>k392 hu p22 p20
   let p24:=fun hu=>k299 hu a4
   let p25:=nn (fun hu=>k495 p24 p21 p20 p13 hu p6 p11 p22 p3)
   let p26:=fun hu=>k63 hu p25
   let p27:=fun hu=>k364 hu p23 p26 p22 a5
   let p28:=fun hu=>k303 p25 hu
   k84 p13 p27 p28
  have k518:c 29 = 2 → c 14 ≠ 2 → c 41 ≠ 0 → c 42 ≠ 2 → c 46 = 1 → c 19 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k63 hu a0
   let p1:=fun hu=>k230 hu a4
   let p2:=fun hu=>k469 a1 a6 hu p0 a4 p1 a3 a5
   let p3:=fun hu=>k303 a0 hu
   k84 a2 p2 p3
  have k519:c 14 ≠ 2 → c 41 ≠ 0 → c 42 ≠ 2 → c 46 = 1 → c 21 ≠ 1 → c 5 = 0 → c 28 = 2 → c 37 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k145 a5 hu
   let p1:=fun hu=>k198 hu a7
   let p2:=nn (fun hu=>k22 p0 p1 hu)
   let p3:=fun hu=>k193 p2 hu
   let p4:=fun hu=>k148 a5 hu
   let p5:=fun hu=>k13 a5 hu
   let p6:=fun hu=>k518 hu a0 a1 a2 a3 p4 p5
   let p7:=fun hu=>k296 hu a3
   let p8:=fun hu=>k12 a5 hu
   let p9:=fun hu=>k230 hu a3
   let p10:=nn (fun hu=>k32 hu p9 a0)
   let p11:=fun hu=>k133 hu p10
   let p12:=nn (fun hu=>k517 hu p8 p11 p5 a7 a0)
   let p13:=fun hu=>k256 p12 hu
   let p14:=nn (fun hu=>k55 hu p7 p13)
   let p15:=fun hu=>k491 hu p3 a1 p6 p14 p9 p4
   let p16:=fun hu=>k492 hu p15 a4 a1 p6 p14 p9 a2 p4
   let p17:=fun hu=>k60 hu a6
   let p18:=nn (fun hu=>k493 a6 hu p15 a4 a1 p6 p14 p9 a2 p4)
   let p19:=fun hu=>k200 hu p18
   let p20:=fun hu=>k154 a5 hu
   k490 p16 p17 p19 p5 p6 p20
  have k520:c 29 ≠ 2 → c 41 = 1 → c 14 ≠ 0 → c 42 ≠ 2 → c 5 = 0 → c 5 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k305 hu a1
   let p1:=fun hu=>k302 hu a1
   let p2:=nn (fun hu=>k348 a0 p0 p1 hu)
   let p3:=fun hu=>k109 p2 hu
   let p4:=nn (fun hu=>k506 a1 p3 hu a2)
   let p5:=fun hu=>k8 hu p4
   let p6:=fun hu=>k148 a4 hu
   let p7:=nn (fun hu=>k500 p4 p5 a3 p6 hu)
   let p8:=fun hu=>k154 a4 hu
   let p9:=nn (fun hu=>k61 hu p1 a0)
   let p10:=fun hu=>k206 hu p9
   let p11:=nn (fun hu=>k490 hu a6 p10 a5 a0 p8)
   let p12:=fun hu=>k176 p11 hu
   let p13:=nn (fun hu=>k64 p8 p12 hu)
   k294 p7 p13
  have k521:c 41 ≠ 0 → c 42 ≠ 2 → c 46 = 1 → c 21 ≠ 1 → c 5 = 0 → c 28 = 2 → c 37 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k392 hu a1 a3
   let p1:=nn (fun hu=>k519 hu a0 a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k228 p1 hu
   let p3:=nn (fun hu=>k84 a0 hu p2)
   let p4:=fun hu=>k34 hu p1
   let p5:=fun hu=>k13 a4 hu
   let p6:=fun hu=>k60 hu a5
   let p7:=nn (fun hu=>k520 hu p3 p4 a1 a4 p5 p6)
   let p8:=fun hu=>k287 hu p7
   let p9:=fun hu=>k305 hu p3
   let p10:=fun hu=>k471 hu p8 p9
   let p11:=nn (fun hu=>k3 hu p0 p10)
   let p12:=fun hu=>k110 p11 hu
   let p13:=nn (fun hu=>k87 p12 hu a1)
   let p14:=nn (fun hu=>k362 p13 p8 hu p9)
   let p15:=fun hu=>k136 p14 hu
   let p16:=fun hu=>k296 hu a2
   let p17:=fun hu=>k148 a4 hu
   let p18:=fun hu=>k258 hu p13
   let p19:=nn (fun hu=>k43 p17 p18 hu)
   let p20:=fun hu=>k256 p19 hu
   k55 p15 p16 p20
  have k522:c 15 = 2 → c 21 = 1 → c 39 ≠ 0 → c 19 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k238 a0 hu
   let p2:=nn (fun hu=>k89 p0 hu p1)
   let p3:=fun hu=>k186 hu p2
   let p4:=nn (fun hu=>k472 hu p3 a4 a1 a3)
   let p5:=fun hu=>k247 p4 hu
   let p6:=nn (fun hu=>k78 a2 hu p5)
   let p7:=fun hu=>k41 hu p4
   let p8:=fun hu=>k443 hu p3 p5 p7
   let p9:=fun hu=>k241 a0 hu
   let p10:=nn (fun hu=>k90 p8 hu p9)
   k318 p6 p10
  have k523:c 14 = 2 → c 40 ≠ 1 → c 7 ≠ 2 → c 15 = 1 → c 4 ≠ 0 → c 42 ≠ 2 → c 5 = 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k154 a6 hu
   let p1:=fun hu=>k135 hu a0
   let p2:=nn (fun hu=>k7 a4 hu p1)
   let p3:=fun hu=>k148 a6 hu
   let p4:=nn (fun hu=>k500 p2 a4 a5 p3 hu)
   let p5:=fun hu=>k294 p4 hu
   let p6:=nn (fun hu=>k64 p0 hu p5)
   let p7:=fun hu=>k176 hu p6
   let p8:=nn (fun hu=>k17 hu p7 a7)
   let p9:=fun hu=>k125 hu p8
   let p10:=fun hu=>k225 a0 hu
   let p11:=nn (fun hu=>k81 hu a1 p10)
   let p12:=fun hu=>k163 hu p11
   let p13:=nn (fun hu=>k16 p12 hu a2)
   let p14:=fun hu=>k170 p13 hu
   let p15:=fun hu=>k231 a0 hu
   let p16:=nn (fun hu=>k92 hu p14 p15)
   let p17:=fun hu=>k122 hu p16
   let p18:=fun hu=>k120 hu p6
   let p19:=nn (fun hu=>k5 p17 p18 hu)
   let p20:=fun hu=>k115 p19 hu
   let p21:=nn (fun hu=>k6 p9 hu p20)
   let p22:=fun hu=>k118 p19 hu
   let p23:=nn (fun hu=>k513 a3 p22 hu)
   k129 p21 p23
  have k524:c 45 = 2 → c 15 = 1 → c 21 = 1 → c 42 ≠ 2 → c 5 = 0 → c 28 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k274 a2 hu
   let p1:=nn (fun hu=>k87 hu p0 a3)
   let p2:=fun hu=>k110 hu p1
   let p3:=fun hu=>k325 hu
   let p4:=fun hu=>k269 a2 hu
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=fun hu=>k106 hu p5
   let p7:=nn (fun hu=>k3 p2 hu p6)
   let p8:=fun hu=>k108 p7 hu
   let p9:=fun hu=>k142 hu p1
   let p10:=fun hu=>k319 hu a0
   let p11:=fun hu=>k60 hu a5
   let p12:=nn (fun hu=>k473 a4 hu p10 p11 a2)
   let p13:=fun hu=>k311 p12 hu
   let p14:=nn (fun hu=>k78 p13 hu p10)
   let p15:=fun hu=>k315 p14 hu
   let p16:=fun hu=>k168 hu a0
   let p17:=fun hu=>k174 hu a5
   let p18:=fun hu=>k523 hu p15 p16 a1 p9 a3 a4 p17
   let p19:=nn (fun hu=>k374 hu p8 p6 p9 p18)
   let p20:=fun hu=>k260 hu p12
   let p21:=fun hu=>k59 hu a5
   let p22:=fun hu=>k145 a4 hu
   let p23:=fun hu=>k377 hu p19 p21 p22 a3 p10 p18
   let p24:=nn (fun hu=>k499 p19 p20 hu p23)
   let p25:=fun hu=>k320 hu
   let p26:=fun hu=>k103 p7 hu
   let p27:=nn (fun hu=>k15 p25 p26 hu)
   let p28:=fun hu=>k159 p27 hu
   let p29:=fun hu=>k462 hu p28
   let p30:=nn (fun hu=>k61 p29 hu p23)
   k207 p24 p30
  have k525:c 14 ≠ 2 → c 14 ≠ 0 → c 21 = 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k32 a1 hu a0)
   let p1:=fun hu=>k227 p0 hu
   k385 a2 p1 a3 a0
  have k526:c 15 = 1 → c 21 = 1 → c 42 ≠ 2 → c 5 = 0 → c 28 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k154 a3 hu
   let p1:=fun hu=>k274 a1 hu
   let p2:=nn (fun hu=>k87 hu p1 a2)
   let p3:=fun hu=>k142 hu p2
   let p4:=fun hu=>k240 a0 hu
   let p5:=fun hu=>k524 hu a0 a1 a2 a3 a4
   let p6:=nn (fun hu=>k90 hu p4 p5)
   let p7:=fun hu=>k37 a0 hu
   let p8:=fun hu=>k466 p6 p7 hu
   let p9:=fun hu=>k145 a3 hu
   let p10:=fun hu=>k437 p9 hu
   let p11:=nn (fun hu=>k92 hu p8 p10)
   let p12:=fun hu=>k229 hu p11
   let p13:=nn (fun hu=>k525 hu p12 a1 a2)
   let p14:=fun hu=>k135 hu p13
   let p15:=nn (fun hu=>k7 p3 hu p14)
   let p16:=fun hu=>k148 a3 hu
   let p17:=nn (fun hu=>k500 p15 p3 a2 p16 hu)
   let p18:=fun hu=>k294 p17 hu
   let p19:=nn (fun hu=>k64 p0 hu p18)
   let p20:=fun hu=>k176 hu p19
   let p21:=fun hu=>k174 hu a4
   let p22:=nn (fun hu=>k17 hu p20 p21)
   let p23:=fun hu=>k125 hu p22
   let p24:=fun hu=>k122 hu p11
   let p25:=fun hu=>k120 hu p19
   let p26:=nn (fun hu=>k5 p24 p25 hu)
   let p27:=fun hu=>k115 p26 hu
   let p28:=nn (fun hu=>k6 p23 hu p27)
   let p29:=fun hu=>k118 p26 hu
   let p30:=nn (fun hu=>k513 a0 p29 hu)
   k129 p28 p30
  have k527:c 28 = 2 → c 14 = 2 → c 21 = 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k274 a2 hu
   let p1:=nn (fun hu=>k87 hu p0 a3)
   let p2:=fun hu=>k257 hu p1
   let p3:=fun hu=>k142 hu p1
   let p4:=fun hu=>k135 hu a1
   let p5:=nn (fun hu=>k7 p3 hu p4)
   let p6:=nn (fun hu=>k500 p5 p3 a3 p2 hu)
   let p7:=fun hu=>k256 hu p6
   let p8:=nn (fun hu=>k43 p2 hu p7)
   let p9:=fun hu=>k149 hu p8
   let p10:=fun hu=>k153 hu a0
   let p11:=nn (fun hu=>k11 hu p9 p10)
   let p12:=fun hu=>k321 hu
   let p13:=fun hu=>k219 hu a1
   let p14:=nn (fun hu=>k31 hu p12 p13)
   let p15:=fun hu=>k220 p14 hu
   let p16:=fun hu=>k526 hu a2 a3 p11 a0
   let p17:=nn (fun hu=>k36 p15 p16 hu)
   let p18:=nn (fun hu=>k522 p17 a2 hu p2 p10)
   let p19:=fun hu=>k311 hu p18
   let p20:=fun hu=>k80 p18 hu
   let p21:=fun hu=>k60 hu a0
   k473 p11 p19 p20 p21 a2
  have k528:c 39 = 0 → c 20 ≠ 0 → c 37 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k314 a0 hu
   let p1:=fun hu=>k80 a0 hu
   let p2:=fun hu=>k376 hu a2 p0 p1
   let p3:=nn (fun hu=>k46 a1 hu p2)
   let p4:=nn (fun hu=>k81 p0 hu a3)
   k264 p3 p4
  have k529:c 5 = 0 → c 2 ≠ 0 → c 28 ≠ 2 → c 30 ≠ 2 → c 15 ≠ 0 → c 40 ≠ 2 → c 32 ≠ 1 → c 19 ≠ 0 → c 21 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k269 a8 hu
   let p2:=nn (fun hu=>k67 p0 p1 hu)
   let p3:=fun hu=>k106 hu p2
   let p4:=fun hu=>k151 a0 hu
   let p5:=nn (fun hu=>k57 p4 hu a2)
   let p6:=fun hu=>k173 hu p5
   let p7:=fun hu=>k372 hu a6 p3 p6 a2
   let p8:=fun hu=>k299 p5 hu
   let p9:=fun hu=>k528 hu p7 p8 a5
   let p10:=fun hu=>k13 a0 hu
   let p11:=fun hu=>k522 hu a8 p9 a7 p10
   let p12:=nn (fun hu=>k36 a4 hu p11)
   let p13:=fun hu=>k154 a0 hu
   let p14:=nn (fun hu=>k64 p13 hu a3)
   let p15:=fun hu=>k120 hu p14
   let p16:=nn (fun hu=>k5 a1 p15 hu)
   let p17:=fun hu=>k118 p16 hu
   let p18:=nn (fun hu=>k513 p12 p17 hu)
   let p19:=fun hu=>k129 hu p18
   let p20:=fun hu=>k115 p16 hu
   let p21:=nn (fun hu=>k6 hu p19 p20)
   let p22:=fun hu=>k131 p21 hu
   let p23:=fun hu=>k330 hu
   let p24:=fun hu=>k326 hu
   let p25:=fun hu=>k291 p18 hu
   let p26:=nn (fun hu=>k69 p24 p25 hu)
   let p27:=fun hu=>k307 p26 hu
   k72 p22 p23 p27
  have k530:c 2 = 2 → c 15 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=nn (fun hu=>k513 a1 p0 hu)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k115 a0 hu
   let p4:=nn (fun hu=>k6 hu p2 p3)
   let p5:=fun hu=>k131 p4 hu
   let p6:=fun hu=>k330 hu
   let p7:=fun hu=>k326 hu
   let p8:=fun hu=>k291 p1 hu
   let p9:=nn (fun hu=>k69 p7 p8 hu)
   let p10:=fun hu=>k307 p9 hu
   k72 p5 p6 p10
  have k531:c 30 ≠ 1 → c 2 ≠ 2 → c 15 ≠ 2 → c 5 ≠ 0 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k337 hu a0 a2 a1
   k358 a4 p0 a0 a3
  have k532:c 15 ≠ 2 → c 5 ≠ 0 → c 28 = 1 → c 39 ≠ 0 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k321 hu
   let p1:=fun hu=>k219 hu a4
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k220 p2 hu
   let p4:=nn (fun hu=>k36 p3 hu a0)
   let p5:=fun hu=>k530 hu p4
   let p6:=nn (fun hu=>k531 hu p5 a0 a1 a2)
   let p7:=fun hu=>k120 hu p6
   let p8:=nn (fun hu=>k5 hu p7 p5)
   let p9:=fun hu=>k122 p8 hu
   let p10:=fun hu=>k231 a4 hu
   let p11:=nn (fun hu=>k92 p9 hu p10)
   let p12:=fun hu=>k466 hu a0 p11
   let p13:=fun hu=>k240 p4 hu
   let p14:=nn (fun hu=>k90 p12 p13 hu)
   let p15:=fun hu=>k319 hu p14
   let p16:=nn (fun hu=>k78 a3 hu p15)
   let p17:=fun hu=>k170 hu p11
   let p18:=fun hu=>k116 p8 hu
   let p19:=fun hu=>k233 p4 hu
   let p20:=nn (fun hu=>k38 p18 p19 hu)
   let p21:=fun hu=>k162 hu p20
   let p22:=nn (fun hu=>k16 hu p17 p21)
   let p23:=fun hu=>k163 p22 hu
   let p24:=fun hu=>k225 a4 hu
   let p25:=nn (fun hu=>k81 p23 hu p24)
   k315 p16 p25
  have k533:c 39 ≠ 2 → c 39 ≠ 0 → c 5 = 2 → c 11 ≠ 1 → c 14 = 2 → c 15 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k78 a1 hu a0)
   let p1:=fun hu=>k318 p0 hu
   let p2:=fun hu=>k241 a5 hu
   let p3:=nn (fun hu=>k90 hu p1 p2)
   let p4:=fun hu=>k329 hu
   let p5:=fun hu=>k238 a5 hu
   let p6:=nn (fun hu=>k89 p4 hu p5)
   let p7:=fun hu=>k186 hu p6
   let p8:=nn (fun hu=>k443 p3 p7 a0 hu)
   let p9:=fun hu=>k194 hu p8
   let p10:=fun hu=>k147 a2 hu
   let p11:=nn (fun hu=>k22 p9 hu p10)
   let p12:=fun hu=>k188 hu p3
   let p13:=nn (fun hu=>k20 p12 p7 hu)
   let p14:=nn (fun hu=>k400 p11 hu p13)
   let p15:=fun hu=>k212 p14 hu
   let p16:=fun hu=>k150 a2 hu
   let p17:=nn (fun hu=>k43 p15 hu p16)
   let p18:=fun hu=>k258 p17 hu
   let p19:=fun hu=>k215 p14 hu
   let p20:=fun hu=>k96 hu p8
   let p21:=fun hu=>k41 p8 hu
   let p22:=fun hu=>k464 hu p7 p21
   let p23:=nn (fun hu=>k2 p20 p22 hu)
   let p24:=fun hu=>k95 p23 hu
   let p25:=fun hu=>k461 hu p24 p22
   let p26:=nn (fun hu=>k48 p19 p25 hu)
   let p27:=fun hu=>k275 p26 hu
   let p28:=nn (fun hu=>k87 hu p18 p27)
   let p29:=fun hu=>k142 hu p28
   let p30:=fun hu=>k135 hu a4
   let p31:=nn (fun hu=>k7 p29 hu p30)
   let p32:=fun hu=>k140 p31 hu
   let p33:=fun hu=>k110 hu p28
   let p34:=fun hu=>k392 hu p27 p25
   let p35:=nn (fun hu=>k3 p33 p34 hu)
   let p36:=fun hu=>k109 p35 hu
   let p37:=nn (fun hu=>k68 hu p32 p36)
   let p38:=fun hu=>k304 p37 hu
   let p39:=fun hu=>k315 p0 hu
   let p40:=fun hu=>k225 a4 hu
   let p41:=nn (fun hu=>k81 hu p39 p40)
   let p42:=fun hu=>k263 hu p41
   let p43:=nn (fun hu=>k471 p35 hu p32)
   let p44:=fun hu=>k287 p43 hu
   let p45:=fun hu=>k499 hu p42 a3 p44
   let p46:=fun hu=>k228 a4 hu
   k84 p38 p45 p46
  have k534:c 39 = 2 → c 5 = 2 → c 37 ≠ 1 → c 4 ≠ 2 → c 46 = 1 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k313 hu a0
   let p1:=nn (fun hu=>k73 hu a2 p0)
   let p2:=fun hu=>k197 hu p1
   let p3:=fun hu=>k147 a1 hu
   let p4:=nn (fun hu=>k22 p2 hu p3)
   let p5:=fun hu=>k195 p4 hu
   let p6:=nn (fun hu=>k478 a0 p5 hu a4)
   let p7:=fun hu=>k95 p6 hu
   let p8:=fun hu=>k192 p4 hu
   let p9:=nn (fun hu=>k29 hu p8 p7)
   let p10:=fun hu=>k212 p9 hu
   let p11:=fun hu=>k150 a1 hu
   let p12:=nn (fun hu=>k43 p10 hu p11)
   let p13:=fun hu=>k258 p12 hu
   let p14:=fun hu=>k215 p9 hu
   let p15:=fun hu=>k247 hu a0
   let p16:=fun hu=>k464 hu a5 p15
   let p17:=fun hu=>k461 hu p7 p16
   let p18:=nn (fun hu=>k48 p14 p17 hu)
   let p19:=fun hu=>k275 p18 hu
   let p20:=nn (fun hu=>k87 hu p13 p19)
   let p21:=fun hu=>k142 hu p20
   let p22:=nn (fun hu=>k7 p21 hu a3)
   let p23:=fun hu=>k140 p22 hu
   let p24:=fun hu=>k110 hu p20
   let p25:=fun hu=>k392 hu p19 p17
   let p26:=nn (fun hu=>k3 p24 p25 hu)
   let p27:=fun hu=>k109 p26 hu
   let p28:=nn (fun hu=>k68 hu p23 p27)
   let p29:=fun hu=>k304 p28 hu
   let p30:=nn (fun hu=>k471 p26 hu p23)
   let p31:=fun hu=>k287 p30 hu
   let p32:=fun hu=>k230 hu a4
   k485 a1 a0 p7 p29 p31 p32 p10
  have k535:c 39 = 0 → c 14 = 2 → c 5 = 0 → c 28 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a0
   let p1:=fun hu=>k299 a3 hu
   let p2:=nn (fun hu=>k73 p0 p1 hu)
   let p3:=fun hu=>k199 hu p2
   let p4:=fun hu=>k148 a2 hu
   let p5:=fun hu=>k145 a2 hu
   let p6:=fun hu=>k225 a1 hu
   let p7:=nn (fun hu=>k528 a0 hu p1 p6)
   let p8:=fun hu=>k200 hu p7
   let p9:=fun hu=>k173 hu a3
   let p10:=fun hu=>k60 a3 hu
   let p11:=fun hu=>k370 hu p8 p9 p10
   let p12:=fun hu=>k266 p7 hu
   let p13:=fun hu=>k228 a1 hu
   let p14:=nn (fun hu=>k84 p12 hu p13)
   let p15:=fun hu=>k305 hu p14
   let p16:=fun hu=>k302 hu p14
   let p17:=nn (fun hu=>k348 p11 p15 p16 hu)
   let p18:=fun hu=>k112 p17 hu
   let p19:=fun hu=>k245 hu a0
   let p20:=nn (fun hu=>k22 p5 hu p3)
   let p21:=fun hu=>k195 p20 hu
   let p22:=nn (fun hu=>k40 p19 p21 hu)
   let p23:=fun hu=>k183 hu p22
   let p24:=nn (fun hu=>k379 p3 hu p4 p5 p18 p23)
   let p25:=fun hu=>k325 hu
   let p26:=fun hu=>k106 p17 hu
   let p27:=nn (fun hu=>k67 p25 hu p26)
   k269 p24 p27
  have k536:c 1 = 2 → c 32 ≠ 1 → c 20 ≠ 0 → c 41 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k109 a0 hu
   let p1:=nn (fun hu=>k68 hu a1 p0)
   let p2:=fun hu=>k304 p1 hu
   let p3:=nn (fun hu=>k471 a0 hu a1)
   let p4:=fun hu=>k287 p3 hu
   let p5:=fun hu=>k499 hu a2 a4 p4
   k84 p2 p5 a3
  have k537:c 27 = 1 → c 30 ≠ 0 → c 8 ≠ 1 → c 15 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=nn (fun hu=>k64 a1 p0 hu)
   let p2:=fun hu=>k324 hu
   let p3:=fun hu=>k236 a3 hu
   let p4:=nn (fun hu=>k51 p2 hu p3)
   let p5:=fun hu=>k283 p4 hu
   let p6:=fun hu=>k234 a3 hu
   let p7:=fun hu=>k296 a0 hu
   let p8:=fun hu=>k460 hu
   let p9:=nn (fun hu=>k92 hu p7 p8)
   let p10:=fun hu=>k122 hu p9
   k502 p1 a2 p5 p6 p10
  have k538:c 42 ≠ 2 → c 1 ≠ 2 → c 21 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k87 hu a3 a0)
   let p1:=fun hu=>k110 hu p0
   let p2:=fun hu=>k392 hu a0 a2
   k3 p1 p2 a1
  have k539:c 10 = 1 → c 12 ≠ 0 → c 39 ≠ 0 → c 15 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k238 a3 hu
   let p2:=nn (fun hu=>k89 p0 hu p1)
   let p3:=fun hu=>k186 hu p2
   let p4:=fun hu=>k400 a0 a1 hu
   let p5:=nn (fun hu=>k20 hu p3 p4)
   let p6:=fun hu=>k188 p5 hu
   let p7:=fun hu=>k241 a3 hu
   let p8:=nn (fun hu=>k90 p6 hu p7)
   let p9:=fun hu=>k318 hu p8
   let p10:=fun hu=>k181 p5 hu
   let p11:=fun hu=>k195 a0 hu
   let p12:=nn (fun hu=>k40 p10 p11 hu)
   let p13:=fun hu=>k247 p12 hu
   k78 a2 p9 p13
  have k540:c 42 = 2 → c 39 ≠ 0 → c 19 ≠ 2 → c 5 = 0 → c 15 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k88 hu a0
   let p1:=fun hu=>k329 hu
   let p2:=fun hu=>k238 a4 hu
   let p3:=nn (fun hu=>k89 p1 hu p2)
   let p4:=fun hu=>k186 hu p3
   let p5:=fun hu=>k13 a3 hu
   let p6:=nn (fun hu=>k511 a3 p0 a2 p4 p5 hu)
   let p7:=fun hu=>k148 a3 hu
   let p8:=fun hu=>k522 a4 hu a1 p7 p5
   let p9:=fun hu=>k275 hu a0
   let p10:=nn (fun hu=>k48 hu p8 p9)
   let p11:=fun hu=>k215 hu p10
   k539 p6 p11 a1 a4
  have k541:c 20 = 0 → c 39 ≠ 0 → c 40 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k263 a0 hu
   let p1:=nn (fun hu=>k81 p0 hu a2)
   let p2:=fun hu=>k315 hu p1
   let p3:=fun hu=>k260 a0 hu
   let p4:=nn (fun hu=>k73 p3 a3 hu)
   let p5:=fun hu=>k313 p4 hu
   k78 a1 p2 p5
  have k542:c 14 = 2 → c 27 = 2 → c 5 = 0 → c 28 = 1 → c 15 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k148 a2 hu
   let p1:=fun hu=>k256 hu a1
   let p2:=nn (fun hu=>k43 p0 hu p1)
   let p3:=fun hu=>k258 p2 hu
   let p4:=fun hu=>k535 hu a0 a2 a3
   let p5:=fun hu=>k540 hu p4 p1 a2 a4
   let p6:=nn (fun hu=>k87 hu p3 p5)
   let p7:=fun hu=>k142 hu p6
   let p8:=fun hu=>k135 hu a0
   let p9:=nn (fun hu=>k7 p7 hu p8)
   let p10:=fun hu=>k13 a2 hu
   let p11:=fun hu=>k522 a4 hu p4 p0 p10
   let p12:=nn (fun hu=>k538 p5 hu p11 p3)
   let p13:=fun hu=>k225 a0 hu
   let p14:=fun hu=>k299 a3 hu
   let p15:=fun hu=>k541 hu p4 p13 p14
   let p16:=fun hu=>k228 a0 hu
   let p17:=fun hu=>k204 hu a3
   let p18:=nn (fun hu=>k536 p12 hu p15 p16 p17)
   k140 p9 p18
  have k543:c 46 = 0 → c 5 = 0 → c 28 = 1 → c 15 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 hu a0
   let p1:=fun hu=>k295 hu a0
   let p2:=fun hu=>k154 a1 hu
   let p3:=fun hu=>k173 hu a2
   let p4:=fun hu=>k537 hu p2 p3 a3
   let p5:=nn (fun hu=>k55 p1 p4 hu)
   let p6:=fun hu=>k542 hu p5 a1 a2 a3
   let p7:=nn (fun hu=>k32 p0 hu p6)
   let p8:=fun hu=>k134 hu p7
   let p9:=fun hu=>k138 hu p5
   let p10:=nn (fun hu=>k7 hu p8 p9)
   let p11:=fun hu=>k142 p10 hu
   let p12:=fun hu=>k148 a1 hu
   let p13:=fun hu=>k256 hu p5
   let p14:=nn (fun hu=>k43 p12 hu p13)
   let p15:=fun hu=>k258 p14 hu
   let p16:=nn (fun hu=>k87 p11 p15 hu)
   let p17:=nn (fun hu=>k540 p16 hu p13 a1 a3)
   let p18:=fun hu=>k314 p17 hu
   let p19:=fun hu=>k224 p7 hu
   let p20:=fun hu=>k79 p17 hu
   let p21:=fun hu=>k241 a3 hu
   let p22:=fun hu=>k169 hu a0
   let p23:=fun hu=>k507 hu p20 p21 p22
   k81 p18 p19 p23
  have k544:c 5 = 0 → c 28 = 1 → c 15 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=fun hu=>k173 hu a1
   let p2:=fun hu=>k537 hu p0 p1 a2
   let p3:=fun hu=>k321 hu
   let p4:=fun hu=>k221 hu a2
   let p5:=nn (fun hu=>k31 hu p3 p4)
   let p6:=fun hu=>k218 p5 hu
   let p7:=fun hu=>k543 hu a0 a1 a2
   let p8:=fun hu=>k145 a0 hu
   let p9:=fun hu=>k437 p8 hu
   let p10:=nn (fun hu=>k92 p7 hu p9)
   let p11:=fun hu=>k230 hu p10
   let p12:=nn (fun hu=>k32 p6 p11 hu)
   let p13:=fun hu=>k542 p12 hu a0 a1 a2
   let p14:=nn (fun hu=>k55 hu p2 p13)
   let p15:=fun hu=>k136 hu p14
   let p16:=fun hu=>k135 hu p12
   let p17:=nn (fun hu=>k7 p15 hu p16)
   let p18:=fun hu=>k148 a0 hu
   let p19:=nn (fun hu=>k500 p17 p15 hu p18 p13)
   let p20:=fun hu=>k535 hu p12 a0 a1
   let p21:=nn (fun hu=>k540 p19 p20 hu a0 a2)
   k259 p21 p19
  have k545:c 14 = 2 → c 5 ≠ 0 → c 28 = 1 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 a2 hu
   let p1:=fun hu=>k152 hu a2
   let p2:=nn (fun hu=>k11 a1 p1 hu)
   let p3:=fun hu=>k204 hu a2
   let p4:=nn (fun hu=>k532 hu a1 a2 a3 a0)
   let p5:=nn (fun hu=>k533 hu a3 p2 p3 a0 p4)
   let p6:=fun hu=>k313 hu p5
   let p7:=nn (fun hu=>k73 hu p0 p6)
   let p8:=fun hu=>k197 hu p7
   let p9:=fun hu=>k147 p2 hu
   let p10:=nn (fun hu=>k22 p8 hu p9)
   let p11:=nn (fun hu=>k539 p10 hu a3 p4)
   let p12:=fun hu=>k212 p11 hu
   let p13:=fun hu=>k150 p2 hu
   let p14:=nn (fun hu=>k43 p12 hu p13)
   let p15:=fun hu=>k258 p14 hu
   let p16:=fun hu=>k215 p11 hu
   let p17:=fun hu=>k30 p11 hu
   let p18:=fun hu=>k329 hu
   let p19:=fun hu=>k238 p4 hu
   let p20:=nn (fun hu=>k89 p18 hu p19)
   let p21:=fun hu=>k186 hu p20
   let p22:=fun hu=>k247 hu p5
   let p23:=fun hu=>k464 hu p21 p22
   let p24:=fun hu=>k461 hu p17 p23
   let p25:=nn (fun hu=>k48 p16 p24 hu)
   let p26:=fun hu=>k275 p25 hu
   let p27:=nn (fun hu=>k87 hu p15 p26)
   let p28:=fun hu=>k142 hu p27
   let p29:=fun hu=>k135 hu a0
   let p30:=nn (fun hu=>k7 p28 hu p29)
   let p31:=nn (fun hu=>k538 p26 hu p24 p15)
   let p32:=fun hu=>k225 a0 hu
   let p33:=fun hu=>k541 hu a3 p32 p0
   let p34:=fun hu=>k228 a0 hu
   let p35:=nn (fun hu=>k536 p31 hu p33 p34 p3)
   k140 p30 p35
  have k546:c 10 = 0 → c 15 = 2 → c 37 ≠ 1 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=nn (fun hu=>k73 p0 a2 hu)
   let p2:=fun hu=>k313 p1 hu
   let p3:=nn (fun hu=>k78 a3 hu p2)
   let p4:=fun hu=>k329 hu
   let p5:=fun hu=>k238 a1 hu
   let p6:=nn (fun hu=>k89 p4 hu p5)
   let p7:=fun hu=>k186 hu p6
   let p8:=fun hu=>k194 a0 hu
   let p9:=fun hu=>k443 hu p7 p2 p8
   let p10:=fun hu=>k241 a1 hu
   let p11:=nn (fun hu=>k90 p9 hu p10)
   k318 p3 p11
  have k547:c 15 = 2 → c 14 ≠ 2 → c 19 ≠ 2 → c 10 ≠ 2 → c 37 ≠ 1 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k546 hu a0 a4 a5
   let p1:=nn (fun hu=>k22 p0 hu a3)
   let p2:=nn (fun hu=>k539 p1 hu a5 a0)
   let p3:=fun hu=>k215 p2 hu
   let p4:=fun hu=>k321 hu
   let p5:=fun hu=>k221 hu a0
   let p6:=nn (fun hu=>k31 hu p4 p5)
   let p7:=fun hu=>k218 p6 hu
   let p8:=nn (fun hu=>k32 p7 hu a1)
   let p9:=fun hu=>k134 hu p8
   let p10:=fun hu=>k230 p8 hu
   let p11:=fun hu=>k460 hu
   let p12:=nn (fun hu=>k92 hu p10 p11)
   let p13:=fun hu=>k295 hu p12
   let p14:=fun hu=>k212 p2 hu
   let p15:=nn (fun hu=>k43 p14 hu a2)
   let p16:=fun hu=>k255 p15 hu
   let p17:=nn (fun hu=>k55 p13 p16 hu)
   let p18:=fun hu=>k138 hu p17
   let p19:=nn (fun hu=>k7 hu p9 p18)
   let p20:=fun hu=>k142 p19 hu
   let p21:=fun hu=>k258 p15 hu
   let p22:=nn (fun hu=>k87 p20 p21 hu)
   let p23:=fun hu=>k275 hu p22
   let p24:=nn (fun hu=>k48 p3 hu p23)
   let p25:=fun hu=>k30 p2 hu
   let p26:=nn (fun hu=>k461 p24 p25 hu)
   let p27:=fun hu=>k329 hu
   let p28:=fun hu=>k238 a0 hu
   let p29:=nn (fun hu=>k89 p27 hu p28)
   let p30:=fun hu=>k186 hu p29
   let p31:=nn (fun hu=>k464 p26 p30 hu)
   let p32:=fun hu=>k247 p31 hu
   let p33:=nn (fun hu=>k78 a5 hu p32)
   let p34:=fun hu=>k41 hu p31
   let p35:=fun hu=>k443 hu p30 p32 p34
   let p36:=fun hu=>k241 a0 hu
   let p37:=nn (fun hu=>k90 p35 hu p36)
   k318 p33 p37
  have k548:c 45 = 0 → c 9 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k239 hu a0
   let p2:=nn (fun hu=>k36 p1 hu a2)
   let p3:=fun hu=>k237 p2 hu
   let p4:=fun hu=>k188 hu a0
   let p5:=nn (fun hu=>k20 p4 a1 hu)
   let p6:=fun hu=>k187 p5 hu
   k89 p0 p3 p6
  have k549:c 42 = 2 → c 20 ≠ 2 → c 4 ≠ 0 → c 14 ≠ 2 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k144 hu a0
   let p1:=nn (fun hu=>k7 a2 hu p0)
   let p2:=fun hu=>k140 p1 hu
   let p3:=fun hu=>k112 hu a0
   let p4:=fun hu=>k173 hu a4
   let p5:=fun hu=>k60 a4 hu
   let p6:=fun hu=>k372 hu p2 p3 p4 p5
   let p7:=nn (fun hu=>k46 p6 hu a1)
   let p8:=nn (fun hu=>k374 hu p2 p3 a2 a3)
   k267 p7 p8
  have k550:c 21 = 1 → c 42 ≠ 2 → c 14 ≠ 2 → c 10 ≠ 0 → c 39 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k385 a0 hu a1 a2)
   let p1:=fun hu=>k305 hu p0
   let p2:=fun hu=>k302 hu p0
   let p3:=fun hu=>k325 hu
   let p4:=fun hu=>k269 a0 hu
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=fun hu=>k106 hu p5
   let p7:=nn (fun hu=>k348 hu p1 p2 p6)
   k377 p7 p0 a5 a3 a1 a4 a2
  have k551:c 9 = 2 → c 15 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k21 hu a0
   let p1:=fun hu=>k548 hu p0 a1
   let p2:=fun hu=>k190 a0 hu
   k90 p1 a2 p2
  have k552:c 42 ≠ 2 → c 14 ≠ 2 → c 9 ≠ 2 → c 19 ≠ 0 → c 10 ≠ 0 → c 17 ≠ 1 → c 39 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k384 hu a5 a3 a4 a0 a2)
   k550 p0 a0 a1 a4 a6 a7
  have k553:c 45 = 0 → c 27 ≠ 1 → c 15 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k466 a0 a2 hu
   let p1:=fun hu=>k460 hu
   let p2:=nn (fun hu=>k92 hu p0 p1)
   let p3:=fun hu=>k122 hu p2
   let p4:=fun hu=>k239 hu a0
   let p5:=nn (fun hu=>k36 p4 hu a2)
   let p6:=fun hu=>k530 hu p5
   let p7:=nn (fun hu=>k5 p3 hu p6)
   let p8:=fun hu=>k120 p7 hu
   let p9:=fun hu=>k295 hu p2
   let p10:=nn (fun hu=>k55 p9 a1 hu)
   let p11:=fun hu=>k294 p10 hu
   k64 a3 p8 p11
  have k554:c 14 ≠ 2 → c 20 ≠ 2 → c 14 ≠ 1 → c 42 = 2 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k32 hu a2 a0)
   let p1:=fun hu=>k133 hu p0
   k549 a3 a1 p1 a0 a4
  have k555:c 46 = 1 → c 45 = 2 → c 42 = 2 → c 5 = 0 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k299 a4 hu
   let p1:=fun hu=>k170 hu a0
   let p2:=fun hu=>k168 hu a1
   let p3:=nn (fun hu=>k16 hu p1 p2)
   let p4:=fun hu=>k163 p3 hu
   let p5:=fun hu=>k319 hu a1
   let p6:=fun hu=>k376 hu p0 p4 p5
   let p7:=fun hu=>k230 hu a0
   let p8:=nn (fun hu=>k554 hu p6 p7 a2 a4)
   let p9:=fun hu=>k535 hu p8 a3 a4
   let p10:=fun hu=>k225 p8 hu
   let p11:=fun hu=>k541 hu p9 p10 p0
   let p12:=nn (fun hu=>k46 p11 hu p6)
   let p13:=nn (fun hu=>k81 p4 hu p10)
   k264 p12 p13
  have k556:c 2 = 2 → c 16 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k530 a0 hu
   let p1:=nn (fun hu=>k36 hu p0 a2)
   let p2:=fun hu=>k118 a0 hu
   let p3:=nn (fun hu=>k38 hu a1 p2)
   k232 p1 p3
  have k557:c 45 = 2 → c 42 = 2 → c 5 = 0 → c 28 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k555 hu a0 a1 a2 a3
   let p1:=fun hu=>k352 a1 a0 hu
   let p2:=nn (fun hu=>k92 hu p0 p1)
   let p3:=fun hu=>k122 hu p2
   let p4:=fun hu=>k169 hu p2
   let p5:=fun hu=>k168 hu a0
   let p6:=nn (fun hu=>k16 p4 hu p5)
   let p7:=fun hu=>k161 p6 hu
   let p8:=fun hu=>k241 hu a0
   let p9:=fun hu=>k556 hu p7 p8
   let p10:=nn (fun hu=>k5 p3 hu p9)
   let p11:=fun hu=>k154 a2 hu
   let p12:=fun hu=>k295 hu p2
   let p13:=fun hu=>k12 a2 hu
   let p14:=fun hu=>k259 hu a1
   let p15:=fun hu=>k331 hu p11 p13 p14
   let p16:=nn (fun hu=>k55 p12 p15 hu)
   let p17:=fun hu=>k294 p16 hu
   let p18:=nn (fun hu=>k64 p11 hu p17)
   k120 p10 p18
  have k558:c 39 ≠ 2 → c 14 ≠ 2 → c 39 ≠ 1 → c 45 ≠ 2 → c 42 = 2 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k78 hu a2 a0)
   let p1:=fun hu=>k314 p0 hu
   let p2:=fun hu=>k299 a5 hu
   let p3:=fun hu=>k376 hu p2 p1 a0
   let p4:=nn (fun hu=>k554 a1 p3 hu a4 a5)
   let p5:=fun hu=>k224 p4 hu
   let p6:=nn (fun hu=>k81 p1 p5 hu)
   let p7:=fun hu=>k230 p4 hu
   let p8:=fun hu=>k456 p3 hu
   let p9:=nn (fun hu=>k92 hu p7 p8)
   let p10:=fun hu=>k169 hu p9
   k507 p6 a2 a3 p10
  have k559:c 42 = 2 → c 5 = 0 → c 28 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k88 hu a0
   let p1:=fun hu=>k259 hu a0
   let p2:=fun hu=>k154 a1 hu
   let p3:=fun hu=>k12 a1 hu
   let p4:=fun hu=>k331 hu p2 p3 p1
   let p5:=fun hu=>k544 a1 a2 hu
   let p6:=fun hu=>k553 hu p4 p5 p2
   let p7:=fun hu=>k557 hu a0 a1 a2
   let p8:=nn (fun hu=>k90 p6 hu p7)
   let p9:=fun hu=>k189 hu p8
   let p10:=fun hu=>k13 a1 hu
   let p11:=nn (fun hu=>k511 a1 p0 p1 p9 p10 hu)
   let p12:=fun hu=>k195 p11 hu
   let p13:=fun hu=>k240 hu p8
   let p14:=nn (fun hu=>k36 hu p13 p5)
   let p15:=fun hu=>k220 hu p14
   let p16:=fun hu=>k321 hu
   let p17:=nn (fun hu=>k31 p15 p16 hu)
   let p18:=fun hu=>k219 p17 hu
   let p19:=fun hu=>k318 hu p8
   let p20:=nn (fun hu=>k558 hu p18 p19 p7 a0 a2)
   let p21:=fun hu=>k247 hu p20
   let p22:=nn (fun hu=>k40 hu p12 p21)
   let p23:=fun hu=>k181 hu p22
   let p24:=fun hu=>k464 hu p9 p21
   let p25:=fun hu=>k148 a1 hu
   let p26:=fun hu=>k465 p24 p21 hu p10 p25
   let p27:=fun hu=>k275 hu a0
   let p28:=nn (fun hu=>k48 hu p26 p27)
   let p29:=fun hu=>k215 hu p28
   let p30:=fun hu=>k400 p11 p29 hu
   k20 p23 p9 p30
  have k560:c 46 = 0 → c 4 ≠ 0 → c 27 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 hu a0
   let p1:=nn (fun hu=>k32 p0 hu a3)
   let p2:=fun hu=>k134 hu p1
   let p3:=fun hu=>k295 hu a0
   let p4:=nn (fun hu=>k55 p3 a2 hu)
   let p5:=fun hu=>k138 hu p4
   k7 a1 p2 p5
  have k561:c 14 ≠ 1 → c 41 ≠ 1 → c 20 ≠ 0 → c 40 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k32 hu a0 a4)
   let p1:=fun hu=>k226 p0 hu
   let p2:=fun hu=>k484 hu a2 a3 a0
   k84 p1 a1 p2
  have k562:c 27 ≠ 1 → c 46 = 0 → c 14 ≠ 2 → c 42 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k295 hu a1
   let p1:=nn (fun hu=>k55 p0 a0 hu)
   let p2:=fun hu=>k256 hu p1
   let p3:=nn (fun hu=>k43 a4 hu p2)
   let p4:=nn (fun hu=>k560 a1 hu a0 a2)
   let p5:=fun hu=>k142 p4 hu
   let p6:=nn (fun hu=>k87 p5 hu a3)
   k258 p3 p6
  have k563:c 39 = 2 → c 45 = 1 → c 5 = 0 → c 28 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k154 a2 hu
   let p1:=fun hu=>k80 hu a0
   let p2:=fun hu=>k316 a0 hu
   let p3:=fun hu=>k299 a3 hu
   let p4:=fun hu=>k541 hu p1 p2 p3
   let p5:=fun hu=>k204 hu a3
   let p6:=fun hu=>k559 hu a2 a3
   let p7:=fun hu=>k189 hu a1
   let p8:=fun hu=>k247 hu a0
   let p9:=fun hu=>k464 hu p7 p8
   let p10:=fun hu=>k13 a2 hu
   let p11:=fun hu=>k148 a2 hu
   let p12:=fun hu=>k465 p9 p8 hu p10 p11
   let p13:=fun hu=>k392 hu p6 p12
   let p14:=fun hu=>k240 hu a1
   let p15:=fun hu=>k544 a2 a3 hu
   let p16:=nn (fun hu=>k36 hu p14 p15)
   let p17:=fun hu=>k220 hu p16
   let p18:=fun hu=>k321 hu
   let p19:=nn (fun hu=>k31 p17 p18 hu)
   let p20:=fun hu=>k219 p19 hu
   let p21:=fun hu=>k413 hu p4 p5 p13 p6 p20
   let p22:=nn (fun hu=>k561 hu p21 p4 p2 p20)
   let p23:=fun hu=>k230 p22 hu
   let p24:=fun hu=>k145 a2 hu
   let p25:=fun hu=>k437 p24 hu
   let p26:=nn (fun hu=>k92 hu p23 p25)
   let p27:=nn (fun hu=>k562 hu p26 p20 p6 p11)
   let p28:=fun hu=>k293 p27 hu
   let p29:=nn (fun hu=>k64 p0 p28 hu)
   let p30:=fun hu=>k173 hu a3
   let p31:=fun hu=>k232 p16 hu
   let p32:=fun hu=>k224 p22 hu
   let p33:=nn (fun hu=>k81 hu p32 p2)
   let p34:=fun hu=>k163 hu p33
   let p35:=fun hu=>k167 hu a1
   let p36:=nn (fun hu=>k16 p34 p35 hu)
   let p37:=fun hu=>k162 p36 hu
   let p38:=nn (fun hu=>k38 p31 hu p37)
   let p39:=fun hu=>k243 p38 hu
   let p40:=fun hu=>k122 hu p26
   k502 p29 p30 p39 p37 p40
  have k564:c 45 = 1 → c 5 = 0 → c 28 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k145 a1 hu
   let p1:=fun hu=>k91 hu a0
   let p2:=fun hu=>k318 hu a0
   let p3:=fun hu=>k563 hu a0 a1 a2
   let p4:=nn (fun hu=>k78 hu p2 p3)
   let p5:=fun hu=>k311 hu p4
   let p6:=fun hu=>k299 a2 hu
   let p7:=nn (fun hu=>k73 p5 p6 hu)
   let p8:=fun hu=>k199 hu p7
   let p9:=fun hu=>k559 hu a1 a2
   let p10:=fun hu=>k535 p4 hu a1 a2
   let p11:=fun hu=>k58 hu a2
   let p12:=fun hu=>k550 hu p9 p10 p0 p3 p11
   let p13:=fun hu=>k148 a1 hu
   k496 p0 p1 p8 p3 p12 p9 p13
  have k565:c 39 ≠ 2 → c 14 ≠ 2 → c 5 = 0 → c 28 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k559 hu a2 a3
   let p1:=fun hu=>k544 a2 a3 hu
   let p2:=fun hu=>k564 hu a2 a3
   let p3:=fun hu=>k551 hu p1 p2
   let p4:=fun hu=>k148 a2 hu
   let p5:=fun hu=>k145 a2 hu
   let p6:=fun hu=>k58 hu a3
   let p7:=nn (fun hu=>k552 p0 a1 p3 p4 p5 hu a0 p6)
   let p8:=fun hu=>k246 p7 hu
   let p9:=nn (fun hu=>k78 hu p8 a0)
   let p10:=fun hu=>k311 hu p9
   let p11:=fun hu=>k299 a3 hu
   let p12:=fun hu=>k550 hu p0 a1 p5 a0 p6
   let p13:=nn (fun hu=>k379 hu p12 p4 p5 p0 p3)
   let p14:=fun hu=>k199 p13 hu
   k73 p10 p11 p14
  have k566:c 14 ≠ 2 → c 5 = 0 → c 28 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k564 hu a1 a2
   let p1:=nn (fun hu=>k565 hu a0 a1 a2)
   let p2:=fun hu=>k319 p1 hu
   let p3:=nn (fun hu=>k90 hu p0 p2)
   let p4:=fun hu=>k544 a1 a2 hu
   let p5:=fun hu=>k466 p3 p4 hu
   let p6:=fun hu=>k145 a1 hu
   let p7:=fun hu=>k437 p6 hu
   let p8:=nn (fun hu=>k92 hu p5 p7)
   let p9:=fun hu=>k229 hu p8
   let p10:=nn (fun hu=>k548 p3 hu p4)
   let p11:=fun hu=>k182 p10 hu
   let p12:=fun hu=>k148 a1 hu
   let p13:=fun hu=>k559 hu a1 a2
   let p14:=fun hu=>k551 hu p4 p0
   let p15:=nn (fun hu=>k384 hu p11 p12 p6 p13 p14)
   k525 a0 p9 p15 p13
  have k567:c 45 = 0 → c 4 ≠ 2 → c 9 ≠ 2 → c 42 ≠ 2 → c 15 ≠ 2 → c 30 ≠ 0 → c 19 ≠ 0 → c 10 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k553 a0 hu a4 a5)
   let p1:=fun hu=>k137 hu p0
   let p2:=nn (fun hu=>k7 hu p1 a1)
   let p3:=fun hu=>k142 p2 hu
   let p4:=nn (fun hu=>k548 a0 hu a4)
   let p5:=fun hu=>k182 p4 hu
   let p6:=nn (fun hu=>k384 hu p5 a6 a7 a3 a2)
   let p7:=fun hu=>k274 p6 hu
   k87 p3 p7 a3
  have k568:c 5 = 0 → c 28 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k566 hu a0 a1)
   let p1:=fun hu=>k535 hu p0 a0 a1
   let p2:=fun hu=>k135 hu p0
   let p3:=fun hu=>k544 a0 a1 hu
   let p4:=fun hu=>k564 hu a0 a1
   let p5:=fun hu=>k551 hu p3 p4
   let p6:=fun hu=>k559 hu a0 a1
   let p7:=fun hu=>k154 a0 hu
   let p8:=fun hu=>k148 a0 hu
   let p9:=fun hu=>k145 a0 hu
   let p10:=fun hu=>k567 hu p2 p5 p6 p3 p7 p8 p9
   let p11:=nn (fun hu=>k90 p10 p4 hu)
   let p12:=fun hu=>k319 hu p11
   let p13:=nn (fun hu=>k78 p1 hu p12)
   let p14:=fun hu=>k315 p13 hu
   let p15:=fun hu=>k225 p0 hu
   let p16:=nn (fun hu=>k81 hu p14 p15)
   let p17:=fun hu=>k163 hu p16
   let p18:=fun hu=>k168 hu p11
   let p19:=nn (fun hu=>k16 p17 hu p18)
   let p20:=fun hu=>k170 p19 hu
   let p21:=fun hu=>k437 p9 hu
   let p22:=nn (fun hu=>k92 hu p20 p21)
   let p23:=fun hu=>k122 hu p22
   let p24:=fun hu=>k60 a1 hu
   let p25:=fun hu=>k321 hu
   let p26:=fun hu=>k219 hu p0
   let p27:=nn (fun hu=>k31 hu p25 p26)
   let p28:=fun hu=>k220 p27 hu
   let p29:=nn (fun hu=>k36 p28 hu p3)
   let p30:=fun hu=>k246 hu p13
   let p31:=nn (fun hu=>k384 hu p30 p8 p9 p6 p5)
   let p32:=fun hu=>k274 p31 hu
   let p33:=nn (fun hu=>k87 hu p32 p6)
   let p34:=fun hu=>k142 hu p33
   let p35:=nn (fun hu=>k523 p0 p14 p18 p29 p34 p6 a0 hu)
   let p36:=fun hu=>k177 p35 hu
   let p37:=fun hu=>k110 hu p33
   let p38:=fun hu=>k325 hu
   let p39:=fun hu=>k269 p31 hu
   let p40:=nn (fun hu=>k67 p38 p39 hu)
   let p41:=fun hu=>k106 hu p40
   let p42:=nn (fun hu=>k3 p37 hu p41)
   let p43:=fun hu=>k108 p42 hu
   k529 a0 p23 p24 p36 p28 p15 p43 p8 p31
  have k569:c 14 = 2 → c 28 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k568 hu a1
   let p1:=nn (fun hu=>k545 a0 p0 a1 hu)
   let p2:=fun hu=>k317 p1 hu
   let p3:=fun hu=>k152 hu a1
   let p4:=nn (fun hu=>k11 p0 p3 hu)
   let p5:=fun hu=>k147 p4 hu
   let p6:=fun hu=>k80 p1 hu
   let p7:=fun hu=>k325 hu
   let p8:=fun hu=>k299 a1 hu
   let p9:=fun hu=>k225 a0 hu
   let p10:=nn (fun hu=>k528 p1 hu p8 p9)
   let p11:=fun hu=>k200 hu p10
   let p12:=fun hu=>k173 hu a1
   let p13:=fun hu=>k60 a1 hu
   let p14:=fun hu=>k370 hu p11 p12 p13
   let p15:=fun hu=>k266 p10 hu
   let p16:=fun hu=>k228 a0 hu
   let p17:=nn (fun hu=>k84 p15 hu p16)
   let p18:=fun hu=>k305 hu p17
   let p19:=fun hu=>k302 hu p17
   let p20:=nn (fun hu=>k348 p14 p18 p19 hu)
   let p21:=fun hu=>k106 p20 hu
   let p22:=nn (fun hu=>k67 p7 hu p21)
   let p23:=fun hu=>k269 hu p22
   let p24:=fun hu=>k112 p20 hu
   let p25:=fun hu=>k109 p20 hu
   let p26:=fun hu=>k34 hu a0
   let p27:=nn (fun hu=>k506 p17 p25 hu p26)
   let p28:=fun hu=>k143 p27 hu
   let p29:=nn (fun hu=>k87 hu p28 p24)
   let p30:=fun hu=>k257 hu p29
   let p31:=nn (fun hu=>k496 hu p2 p5 p6 p23 p24 p30)
   let p32:=nn (fun hu=>k497 p31 p3 hu p30)
   let p33:=fun hu=>k273 hu p29
   let p34:=nn (fun hu=>k48 p33 p23 hu)
   k217 p32 p34
  have k570:c 21 ≠ 1 → c 19 ≠ 0 → c 42 ≠ 2 → c 28 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k568 hu a3
   let p1:=fun hu=>k152 hu a3
   let p2:=nn (fun hu=>k11 p0 p1 hu)
   let p3:=fun hu=>k150 p2 hu
   let p4:=nn (fun hu=>k43 a1 hu p3)
   let p5:=fun hu=>k255 p4 hu
   let p6:=fun hu=>k569 hu a3
   let p7:=fun hu=>k562 p5 hu p6 a2 a1
   let p8:=fun hu=>k460 hu
   let p9:=nn (fun hu=>k92 p7 hu p8)
   let p10:=fun hu=>k230 hu p9
   let p11:=fun hu=>k258 p4 hu
   let p12:=nn (fun hu=>k87 hu p11 a2)
   let p13:=fun hu=>k273 hu p12
   let p14:=nn (fun hu=>k48 p13 a0 hu)
   let p15:=fun hu=>k217 hu p14
   let p16:=fun hu=>k497 hu p1 p15 a1
   let p17:=nn (fun hu=>k32 hu p10 p6)
   let p18:=fun hu=>k218 hu p17
   let p19:=fun hu=>k321 hu
   let p20:=nn (fun hu=>k31 p18 p19 hu)
   let p21:=fun hu=>k221 p20 hu
   let p22:=fun hu=>k466 hu p21 p9
   let p23:=fun hu=>k147 p2 hu
   let p24:=nn (fun hu=>k496 p16 p22 p23 hu a0 a2 a1)
   let p25:=fun hu=>k80 hu p24
   let p26:=fun hu=>k316 p24 hu
   let p27:=fun hu=>k299 a3 hu
   let p28:=fun hu=>k541 hu p25 p26 p27
   let p29:=nn (fun hu=>k561 p10 hu p28 p26 p6)
   let p30:=fun hu=>k392 hu a2 a0
   let p31:=fun hu=>k226 p17 hu
   let p32:=nn (fun hu=>k485 p2 p24 p15 p31 hu p10 a1)
   let p33:=fun hu=>k63 hu p32
   k364 p29 p30 p33 a2 p6
  have k571:c 19 ≠ 0 → c 42 ≠ 2 → c 28 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k570 hu a0 a1 a2)
   let p1:=fun hu=>k569 hu a2
   let p2:=nn (fun hu=>k385 p0 hu a1 p1)
   let p3:=fun hu=>k305 hu p2
   let p4:=fun hu=>k325 hu
   let p5:=fun hu=>k269 p0 hu
   let p6:=nn (fun hu=>k67 p4 p5 hu)
   let p7:=fun hu=>k106 hu p6
   let p8:=fun hu=>k173 hu a2
   let p9:=fun hu=>k60 a2 hu
   let p10:=fun hu=>k372 hu p3 p7 p8 p9
   let p11:=fun hu=>k267 hu p2
   let p12:=nn (fun hu=>k46 p10 p11 hu)
   let p13:=fun hu=>k299 a2 hu
   let p14:=nn (fun hu=>k525 p1 hu p0 a1)
   let p15:=fun hu=>k223 p14 hu
   let p16:=nn (fun hu=>k376 p12 p13 p15 hu)
   let p17:=fun hu=>k568 hu a2
   let p18:=fun hu=>k152 hu a2
   let p19:=nn (fun hu=>k11 p17 p18 hu)
   let p20:=fun hu=>k302 hu p2
   let p21:=nn (fun hu=>k348 hu p3 p20 p7)
   let p22:=fun hu=>k287 hu p21
   let p23:=fun hu=>k274 p0 hu
   let p24:=nn (fun hu=>k87 hu p23 a1)
   let p25:=fun hu=>k110 hu p24
   let p26:=fun hu=>k33 p14 hu
   let p27:=fun hu=>k133 hu p14
   let p28:=fun hu=>k483 p22 p25 hu p3 p26 p27 a1 a0
   let p29:=fun hu=>k150 p19 hu
   let p30:=nn (fun hu=>k43 a0 hu p29)
   let p31:=fun hu=>k255 p30 hu
   let p32:=nn (fun hu=>k55 p28 p31 hu)
   let p33:=fun hu=>k138 hu p32
   let p34:=fun hu=>k229 p14 hu
   let p35:=fun hu=>k460 hu
   let p36:=nn (fun hu=>k92 p34 hu p35)
   let p37:=fun hu=>k327 hu
   let p38:=fun hu=>k271 p0 hu
   let p39:=nn (fun hu=>k70 p37 p38 hu)
   let p40:=fun hu=>k102 hu p39
   let p41:=nn (fun hu=>k478 p16 hu p40 p36)
   let p42:=fun hu=>k182 hu p41
   k534 p16 p19 p13 p33 p36 p42
  have k572:c 39 = 2 → c 0 ≠ 2 → c 9 ≠ 2 → c 17 ≠ 1 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k478 a0 a3 a1 hu
   let p1:=fun hu=>k460 hu
   let p2:=nn (fun hu=>k92 hu p0 p1)
   let p3:=fun hu=>k122 hu p2
   let p4:=fun hu=>k247 hu a0
   let p5:=nn (fun hu=>k40 hu a3 p4)
   let p6:=fun hu=>k181 hu p5
   let p7:=nn (fun hu=>k20 p6 hu a2)
   let p8:=fun hu=>k189 p7 hu
   let p9:=fun hu=>k319 a0 hu
   let p10:=nn (fun hu=>k90 hu p8 p9)
   let p11:=fun hu=>k239 hu p10
   let p12:=fun hu=>k569 hu a4
   let p13:=fun hu=>k568 hu a4
   let p14:=fun hu=>k152 hu a4
   let p15:=nn (fun hu=>k11 p13 p14 hu)
   let p16:=fun hu=>k150 p15 hu
   let p17:=fun hu=>k147 p15 hu
   let p18:=fun hu=>k299 a4 hu
   let p19:=fun hu=>k80 hu a0
   let p20:=fun hu=>k547 hu p12 p16 p17 p18 p19
   let p21:=nn (fun hu=>k36 p11 hu p20)
   let p22:=fun hu=>k530 hu p21
   let p23:=nn (fun hu=>k5 p3 hu p22)
   let p24:=nn (fun hu=>k531 hu p22 p20 p13 a4)
   k120 p23 p24
  have k573:c 45 = 0 → c 2 ≠ 0 → c 28 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k239 hu a0
   let p1:=fun hu=>k569 hu a2
   let p2:=fun hu=>k568 hu a2
   let p3:=fun hu=>k152 hu a2
   let p4:=nn (fun hu=>k11 p2 p3 hu)
   let p5:=fun hu=>k150 p4 hu
   let p6:=fun hu=>k147 p4 hu
   let p7:=fun hu=>k299 a2 hu
   let p8:=fun hu=>k317 hu a0
   let p9:=fun hu=>k547 hu p1 p5 p6 p7 p8
   let p10:=nn (fun hu=>k36 p0 hu p9)
   let p11:=fun hu=>k530 hu p10
   let p12:=nn (fun hu=>k5 a1 hu p11)
   let p13:=nn (fun hu=>k531 hu p11 p9 p2 a2)
   k120 p12 p13
  have k574:c 46 = 1 → c 4 ≠ 1 → c 27 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 hu a0
   let p1:=nn (fun hu=>k32 hu p0 a3)
   let p2:=fun hu=>k133 hu p1
   let p3:=fun hu=>k296 hu a0
   let p4:=nn (fun hu=>k55 a2 p3 hu)
   let p5:=fun hu=>k138 hu p4
   k7 p2 a1 p5
  have k575:c 39 = 0 → c 46 = 0 → c 28 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k122 hu a1
   let p1:=fun hu=>k169 hu a1
   let p2:=fun hu=>k314 a0 hu
   let p3:=fun hu=>k229 hu a1
   let p4:=fun hu=>k569 hu a2
   let p5:=nn (fun hu=>k32 p3 hu p4)
   let p6:=fun hu=>k224 p5 hu
   let p7:=nn (fun hu=>k81 p2 p6 hu)
   let p8:=fun hu=>k165 hu p7
   let p9:=nn (fun hu=>k16 p1 hu p8)
   let p10:=fun hu=>k161 p9 hu
   let p11:=fun hu=>k79 a0 hu
   let p12:=nn (fun hu=>k507 p7 p11 hu p1)
   let p13:=fun hu=>k241 hu p12
   let p14:=fun hu=>k556 hu p10 p13
   let p15:=nn (fun hu=>k5 p0 hu p14)
   let p16:=fun hu=>k120 p15 hu
   let p17:=fun hu=>k337 hu p16 p13 p14
   let p18:=fun hu=>k568 hu a2
   k358 a2 p17 p16 p18
  have k576:c 2 ≠ 2 → c 46 = 0 → c 28 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k122 hu a1
   let p1:=nn (fun hu=>k5 p0 hu a0)
   let p2:=fun hu=>k120 p1 hu
   let p3:=fun hu=>k568 hu a2
   let p4:=nn (fun hu=>k531 p2 a0 hu p3 a2)
   let p5:=fun hu=>k569 hu a2
   let p6:=fun hu=>k152 hu a2
   let p7:=nn (fun hu=>k11 p3 p6 hu)
   let p8:=fun hu=>k150 p7 hu
   let p9:=fun hu=>k147 p7 hu
   let p10:=fun hu=>k299 a2 hu
   let p11:=fun hu=>k575 hu a1 a2
   k547 p4 p5 p8 p9 p10 p11
  have k577:c 42 ≠ 2 → c 28 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k571 hu a0 a1)
   let p1:=fun hu=>k257 p0 hu
   let p2:=nn (fun hu=>k87 p1 hu a0)
   let p3:=fun hu=>k143 hu p2
   let p4:=fun hu=>k254 p0 hu
   let p5:=fun hu=>k569 hu a1
   let p6:=fun hu=>k574 hu p3 p4 p5
   let p7:=fun hu=>k460 hu
   let p8:=nn (fun hu=>k92 hu p6 p7)
   let p9:=fun hu=>k575 hu p8 a1
   let p10:=fun hu=>k122 hu p8
   let p11:=fun hu=>k573 hu p10 a1
   let p12:=fun hu=>k169 hu p8
   let p13:=nn (fun hu=>k576 hu p8 a1)
   let p14:=fun hu=>k45 p0 hu
   let p15:=fun hu=>k568 hu a1
   let p16:=fun hu=>k152 hu a1
   let p17:=nn (fun hu=>k11 p15 p16 hu)
   let p18:=fun hu=>k147 p17 hu
   let p19:=fun hu=>k299 a1 hu
   let p20:=fun hu=>k547 hu p5 p14 p18 p19 p9
   let p21:=nn (fun hu=>k556 p13 hu p20)
   let p22:=fun hu=>k161 hu p21
   let p23:=nn (fun hu=>k16 p12 p22 hu)
   let p24:=fun hu=>k168 p23 hu
   let p25:=nn (fun hu=>k90 p11 hu p24)
   let p26:=fun hu=>k318 hu p25
   let p27:=nn (fun hu=>k78 p9 p26 hu)
   let p28:=fun hu=>k313 hu p27
   let p29:=nn (fun hu=>k73 hu p19 p28)
   let p30:=fun hu=>k197 hu p29
   let p31:=nn (fun hu=>k22 p30 hu p18)
   let p32:=fun hu=>k212 hu p0
   let p33:=fun hu=>k400 p31 p32 hu
   let p34:=fun hu=>k195 p31 hu
   let p35:=nn (fun hu=>k572 p27 hu p33 p34 a1)
   let p36:=fun hu=>k192 p31 hu
   let p37:=nn (fun hu=>k29 p32 p36 hu)
   k95 p35 p37
  have k578:c 46 = 0 → c 28 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k299 a1 hu
   let p1:=fun hu=>k569 hu a1
   let p2:=fun hu=>k122 hu a0
   let p3:=fun hu=>k573 hu p2 a1
   let p4:=fun hu=>k169 hu a0
   let p5:=nn (fun hu=>k576 hu a0 a1)
   let p6:=fun hu=>k568 hu a1
   let p7:=fun hu=>k152 hu a1
   let p8:=nn (fun hu=>k11 p6 p7 hu)
   let p9:=fun hu=>k150 p8 hu
   let p10:=fun hu=>k147 p8 hu
   let p11:=fun hu=>k575 hu a0 a1
   let p12:=fun hu=>k547 hu p1 p9 p10 p0 p11
   let p13:=nn (fun hu=>k556 p5 hu p12)
   let p14:=fun hu=>k161 hu p13
   let p15:=nn (fun hu=>k16 p4 p14 hu)
   let p16:=fun hu=>k168 p15 hu
   let p17:=nn (fun hu=>k90 p3 hu p16)
   let p18:=fun hu=>k318 hu p17
   let p19:=nn (fun hu=>k577 hu a1)
   let p20:=nn (fun hu=>k558 hu p1 p18 p16 p19 a1)
   let p21:=fun hu=>k313 hu p20
   let p22:=nn (fun hu=>k73 hu p0 p21)
   let p23:=fun hu=>k197 hu p22
   let p24:=nn (fun hu=>k22 p23 hu p10)
   let p25:=fun hu=>k195 p24 hu
   let p26:=fun hu=>k247 hu p20
   let p27:=nn (fun hu=>k40 hu p25 p26)
   let p28:=fun hu=>k181 hu p27
   let p29:=fun hu=>k189 hu p17
   let p30:=nn (fun hu=>k20 p28 p29 hu)
   let p31:=nn (fun hu=>k400 p24 hu p30)
   let p32:=fun hu=>k96 hu p27
   let p33:=fun hu=>k464 hu p29 p26
   let p34:=nn (fun hu=>k2 p32 p33 hu)
   let p35:=fun hu=>k95 p34 hu
   let p36:=fun hu=>k461 hu p35 p33
   let p37:=fun hu=>k275 hu p19
   let p38:=nn (fun hu=>k48 hu p36 p37)
   k215 p31 p38
  have k579:c 28 = 1 → False :=fun a0=>
   let p0:=fun hu=>k569 hu a0
   let p1:=fun hu=>k578 hu a0
   let p2:=fun hu=>k460 hu
   let p3:=nn (fun hu=>k92 p1 hu p2)
   let p4:=fun hu=>k230 hu p3
   let p5:=nn (fun hu=>k577 hu a0)
   let p6:=nn (fun hu=>k554 p0 hu p4 p5 a0)
   let p7:=fun hu=>k299 a0 hu
   let p8:=nn (fun hu=>k32 hu p4 p0)
   let p9:=fun hu=>k223 p8 hu
   let p10:=nn (fun hu=>k376 p6 p7 p9 hu)
   let p11:=fun hu=>k568 hu a0
   let p12:=fun hu=>k152 hu a0
   let p13:=nn (fun hu=>k11 p11 p12 hu)
   let p14:=fun hu=>k144 hu p5
   let p15:=nn (fun hu=>k534 p10 p13 p7 p14 p3 hu)
   let p16:=fun hu=>k319 p10 hu
   k470 p15 p16 p3
  have k580:c 17 ≠ 1 → c 10 ≠ 2 → c 39 = 2 → c 9 ≠ 1 → c 39 ≠ 0 → c 14 ≠ 2 → c 30 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k579 hu
   let p1:=fun hu=>k230 hu a7
   let p2:=fun hu=>k316 a2 hu
   let p3:=fun hu=>k247 hu a2
   let p4:=nn (fun hu=>k40 hu a0 p3)
   let p5:=fun hu=>k194 hu p4
   let p6:=nn (fun hu=>k22 p5 hu a1)
   let p7:=fun hu=>k198 p6 hu
   let p8:=fun hu=>k541 hu a4 p2 p7
   let p9:=nn (fun hu=>k561 p1 hu p8 p2 a5)
   let p10:=fun hu=>k181 hu p4
   let p11:=nn (fun hu=>k20 p10 a3 hu)
   let p12:=nn (fun hu=>k400 p6 hu p11)
   let p13:=fun hu=>k215 p12 hu
   let p14:=nn (fun hu=>k478 a2 a0 hu a7)
   let p15:=fun hu=>k95 p14 hu
   let p16:=fun hu=>k464 hu a3 p3
   let p17:=fun hu=>k461 hu p15 p16
   let p18:=nn (fun hu=>k48 p13 p17 hu)
   let p19:=fun hu=>k275 p18 hu
   let p20:=fun hu=>k392 hu p19 p17
   let p21:=nn (fun hu=>k413 p9 p8 hu p20 p19 a5)
   let p22:=fun hu=>k27 hu p21
   let p23:=fun hu=>k313 hu a2
   let p24:=nn (fun hu=>k73 hu p7 p23)
   let p25:=fun hu=>k298 hu p24
   let p26:=nn (fun hu=>k57 p25 p0 hu)
   let p27:=fun hu=>k153 hu p26
   let p28:=nn (fun hu=>k32 hu p1 a5)
   let p29:=fun hu=>k226 p28 hu
   let p30:=fun hu=>k212 p12 hu
   let p31:=fun hu=>k518 hu a5 p29 p19 a7 p30 p27
   let p32:=fun hu=>k146 hu p6
   let p33:=nn (fun hu=>k11 hu p32 p27)
   let p34:=fun hu=>k154 p33 hu
   let p35:=nn (fun hu=>k490 hu p0 p22 p27 p31 p34)
   let p36:=nn (fun hu=>k64 p34 hu a6)
   k176 p35 p36
  have k581:c 19 ≠ 0 → c 42 ≠ 2 → c 12 ≠ 2 → c 10 = 0 → c 39 = 2 → c 14 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k230 hu a6
   let p1:=nn (fun hu=>k32 hu p0 a5)
   let p2:=fun hu=>k133 hu p1
   let p3:=nn (fun hu=>k497 a3 hu a2 a0)
   let p4:=fun hu=>k149 p3 hu
   let p5:=nn (fun hu=>k43 a0 p4 hu)
   let p6:=fun hu=>k256 p5 hu
   let p7:=fun hu=>k500 hu p2 a1 a0 p6
   let p8:=fun hu=>k226 p1 hu
   let p9:=fun hu=>k14 p3 hu
   let p10:=fun hu=>k518 hu a5 p8 a1 a6 a0 p9
   let p11:=fun hu=>k491 a4 a2 p8 p10 hu p0 a0
   k574 a6 p7 p11 a5
  have k582:c 42 ≠ 2 → c 12 ≠ 2 → c 46 = 1 → c 10 = 0 → c 39 = 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k581 hu a0 a1 a3 a4 a5 a2)
   let p1:=fun hu=>k254 p0 hu
   let p2:=nn (fun hu=>k574 a2 hu p1 a5)
   let p3:=fun hu=>k257 p0 hu
   let p4:=nn (fun hu=>k87 p3 hu a0)
   k143 p2 p4
  have k583:c 29 = 2 → c 5 ≠ 0 → c 2 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k208 hu a0
   let p1:=fun hu=>k63 hu a0
   let p2:=fun hu=>k403 hu p0 p1
   let p3:=fun hu=>k115 a2 hu
   let p4:=fun hu=>k508 hu p2 p3
   let p5:=fun hu=>k579 hu
   let p6:=nn (fun hu=>k510 hu p5 p1 p0 p4)
   let p7:=fun hu=>k174 hu p6
   let p8:=nn (fun hu=>k17 hu p4 p7)
   let p9:=fun hu=>k175 p8 hu
   let p10:=fun hu=>k153 hu p6
   let p11:=nn (fun hu=>k11 a1 hu p10)
   let p12:=fun hu=>k155 p11 hu
   let p13:=fun hu=>k121 a2 hu
   k64 p9 p12 p13
  have k584:c 5 = 1 → c 29 ≠ 2 → c 14 ≠ 2 → c 30 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k155 a0 hu
   let p1:=nn (fun hu=>k64 hu p0 a3)
   let p2:=fun hu=>k292 hu p1
   let p3:=nn (fun hu=>k574 a4 hu p2 a2)
   let p4:=fun hu=>k140 p3 hu
   let p5:=fun hu=>k149 a0 hu
   let p6:=fun hu=>k296 hu a4
   let p7:=nn (fun hu=>k55 p2 p6 hu)
   let p8:=fun hu=>k256 hu p7
   let p9:=nn (fun hu=>k43 hu p5 p8)
   let p10:=fun hu=>k257 p9 hu
   let p11:=fun hu=>k143 p3 hu
   let p12:=nn (fun hu=>k87 p10 p11 hu)
   let p13:=fun hu=>k112 hu p12
   let p14:=nn (fun hu=>k348 a1 p4 hu p13)
   let p15:=fun hu=>k230 hu a4
   let p16:=nn (fun hu=>k32 hu p15 a2)
   let p17:=fun hu=>k133 hu p16
   let p18:=nn (fun hu=>k374 hu p4 p13 p17 a2)
   k302 p14 p18
  have k585:c 1 ≠ 2 → c 32 ≠ 1 → c 29 ≠ 2 → c 4 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k348 a2 a1 hu a0)
   let p1:=nn (fun hu=>k374 hu a1 a0 a3 a4)
   k302 p0 p1
  have k586:c 4 = 1 → c 29 ≠ 2 → c 10 = 0 → c 39 = 2 → c 14 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k143 a0 hu
   let p1:=fun hu=>k140 a0 hu
   let p2:=fun hu=>k8 hu a0
   let p3:=nn (fun hu=>k585 hu p1 a1 p2 a4)
   let p4:=fun hu=>k112 p3 hu
   let p5:=nn (fun hu=>k87 hu p0 p4)
   let p6:=fun hu=>k273 hu p5
   let p7:=fun hu=>k325 hu
   let p8:=fun hu=>k106 p3 hu
   let p9:=nn (fun hu=>k67 p7 hu p8)
   let p10:=fun hu=>k269 hu p9
   let p11:=nn (fun hu=>k582 p4 hu a5 a2 a3 a4)
   let p12:=fun hu=>k217 p11 hu
   k48 p6 p10 p12
  have k587:c 10 = 0 → c 39 = 2 → c 14 ≠ 2 → c 2 = 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k145 hu a0
   let p2:=fun hu=>k583 hu p1 a3
   let p3:=fun hu=>k586 hu p2 a0 a1 a2 a4
   let p4:=nn (fun hu=>k574 a4 p3 hu a2)
   let p5:=fun hu=>k254 hu p4
   let p6:=fun hu=>k121 a3 hu
   let p7:=fun hu=>k584 hu p2 a2 p6 a4
   let p8:=nn (fun hu=>k11 p1 p7 hu)
   let p9:=fun hu=>k150 p8 hu
   let p10:=nn (fun hu=>k43 p5 hu p9)
   let p11:=fun hu=>k258 p10 hu
   let p12:=fun hu=>k230 hu a4
   let p13:=nn (fun hu=>k32 hu p12 a2)
   let p14:=fun hu=>k133 hu p13
   let p15:=nn (fun hu=>k7 p14 p3 hu)
   let p16:=fun hu=>k144 p15 hu
   let p17:=nn (fun hu=>k87 hu p11 p16)
   let p18:=fun hu=>k273 hu p17
   let p19:=fun hu=>k226 p13 hu
   let p20:=nn (fun hu=>k485 p8 a1 hu p19 p2 p12 p5)
   let p21:=fun hu=>k217 p20 hu
   let p22:=nn (fun hu=>k48 p18 hu p21)
   let p23:=fun hu=>k269 p22 hu
   let p24:=nn (fun hu=>k449 p16 p21 p11 hu a2)
   let p25:=fun hu=>k305 hu p24
   let p26:=fun hu=>k302 hu p24
   let p27:=nn (fun hu=>k348 p2 p25 p26 hu)
   let p28:=fun hu=>k106 p27 hu
   k67 p0 p23 p28
  have k588:c 10 ≠ 2 → c 10 ≠ 0 → c 39 = 2 → c 9 ≠ 1 → c 39 ≠ 0 → c 14 ≠ 2 → c 30 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k22 a1 hu a0)
   let p1:=fun hu=>k195 p0 hu
   k580 p1 a0 a2 a3 a4 a5 a6 a7
  have k589:c 29 ≠ 2 → c 12 ≠ 2 → c 5 ≠ 2 → c 39 = 2 → c 14 ≠ 2 → c 30 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k230 hu a6
   let p1:=fun hu=>k80 hu a3
   let p2:=fun hu=>k316 a3 hu
   let p3:=nn (fun hu=>k32 hu p0 a4)
   let p4:=fun hu=>k226 p3 hu
   let p5:=fun hu=>k584 hu a0 a4 a5 a6
   let p6:=nn (fun hu=>k11 hu p5 a2)
   let p7:=fun hu=>k148 p6 hu
   let p8:=fun hu=>k491 a3 a1 p4 a0 hu p0 p7
   let p9:=fun hu=>k296 hu a6
   let p10:=nn (fun hu=>k55 p8 p9 hu)
   let p11:=fun hu=>k256 hu p10
   let p12:=fun hu=>k133 hu p3
   let p13:=fun hu=>k517 p11 p5 p12 a2 hu a4
   let p14:=fun hu=>k541 hu p1 p2 p13
   let p15:=nn (fun hu=>k561 p0 hu p14 p2 a4)
   let p16:=nn (fun hu=>k574 a6 hu p8 a4)
   let p17:=fun hu=>k140 p16 hu
   let p18:=nn (fun hu=>k585 hu p17 a0 p12 a4)
   let p19:=fun hu=>k4 hu p18
   let p20:=fun hu=>k154 p6 hu
   let p21:=nn (fun hu=>k64 p20 hu a5)
   let p22:=fun hu=>k176 hu p21
   let p23:=fun hu=>k579 hu
   let p24:=nn (fun hu=>k490 p22 p23 hu a2 a0 p20)
   let p25:=fun hu=>k206 p24 hu
   let p26:=fun hu=>k319 a3 hu
   let p27:=fun hu=>k470 hu p26 a6
   let p28:=fun hu=>k145 p6 hu
   let p29:=nn (fun hu=>k588 hu p28 a3 p27 p1 a4 a5 a6)
   let p30:=fun hu=>k25 hu p29
   let p31:=nn (fun hu=>k511 p6 hu p11 p27 a2 p30)
   let p32:=fun hu=>k88 p31 hu
   k364 p15 p19 p25 p32 a4
  have k590:c 45 ≠ 2 → c 39 ≠ 0 → c 14 ≠ 2 → c 2 = 2 → c 45 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k90 a4 hu a0)
   let p1:=fun hu=>k318 hu p0
   let p2:=nn (fun hu=>k78 a1 p1 hu)
   let p3:=fun hu=>k587 hu p2 a2 a3 a5
   let p4:=fun hu=>k189 hu p0
   let p5:=fun hu=>k121 a3 hu
   let p6:=nn (fun hu=>k588 hu p3 p2 p4 a1 a2 p5 a5)
   let p7:=fun hu=>k193 p6 hu
   let p8:=fun hu=>k147 hu p6
   let p9:=nn (fun hu=>k589 hu p7 p8 p2 a2 p5 a5)
   let p10:=nn (fun hu=>k583 p9 hu a3)
   let p11:=fun hu=>k230 hu a5
   let p12:=nn (fun hu=>k32 hu p11 a2)
   let p13:=fun hu=>k226 p12 hu
   let p14:=fun hu=>k303 p9 hu
   let p15:=nn (fun hu=>k84 p13 hu p14)
   let p16:=fun hu=>k63 hu p9
   let p17:=fun hu=>k148 p10 hu
   let p18:=nn (fun hu=>k469 a2 p8 p15 p16 a5 p11 hu p17)
   let p19:=fun hu=>k88 hu p18
   let p20:=fun hu=>k259 hu p18
   let p21:=fun hu=>k25 hu p6
   k511 p10 p19 p20 p4 p8 p21
  have k591:c 10 = 2 → c 20 ≠ 2 → c 37 ≠ 1 → c 17 ≠ 1 → c 39 ≠ 2 → c 9 ≠ 2 → c 4 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k381 a3 a0 hu a5)
   let p1:=fun hu=>k24 hu a0
   let p2:=fun hu=>k199 a0 hu
   let p3:=nn (fun hu=>k73 hu a2 p2)
   let p4:=fun hu=>k298 hu p3
   let p5:=nn (fun hu=>k550 p0 hu a7 p1 a4 p4)
   let p6:=fun hu=>k144 hu p5
   let p7:=nn (fun hu=>k7 a6 hu p6)
   let p8:=fun hu=>k260 hu p3
   let p9:=nn (fun hu=>k46 p8 hu a1)
   let p10:=fun hu=>k267 p9 hu
   let p11:=fun hu=>k325 hu
   let p12:=fun hu=>k269 p0 hu
   let p13:=nn (fun hu=>k67 p11 p12 hu)
   let p14:=fun hu=>k106 hu p13
   let p15:=nn (fun hu=>k374 p10 hu p14 a6 a7)
   k140 p7 p15
  have k592:c 42 = 2 → c 10 ≠ 0 → c 20 ≠ 2 → c 37 ≠ 1 → c 4 ≠ 0 → c 14 ≠ 2 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k144 hu a0
   let p1:=nn (fun hu=>k7 a4 hu p0)
   let p2:=fun hu=>k140 p1 hu
   let p3:=fun hu=>k112 hu a0
   let p4:=nn (fun hu=>k374 hu p2 p3 a4 a5)
   let p5:=fun hu=>k267 hu p4
   let p6:=nn (fun hu=>k46 hu p5 a2)
   let p7:=fun hu=>k260 p6 hu
   let p8:=fun hu=>k549 a0 a2 a4 a5 hu
   let p9:=nn (fun hu=>k585 p3 p2 hu a4 a5)
   let p10:=fun hu=>k63 hu p9
   let p11:=fun hu=>k208 hu p9
   let p12:=fun hu=>k403 hu p11 p10
   let p13:=fun hu=>k115 a6 hu
   let p14:=fun hu=>k508 hu p12 p13
   let p15:=nn (fun hu=>k510 hu p8 p10 p11 p14)
   let p16:=fun hu=>k300 p15 hu
   k73 p7 a3 p16
  have k593:c 32 ≠ 1 → c 1 ≠ 2 → c 42 ≠ 2 → c 39 ≠ 2 → c 4 ≠ 0 → c 14 ≠ 2 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k585 a1 a0 hu a4 a5)
   let p1:=nn (fun hu=>k374 hu a0 a1 a4 a5)
   let p2:=fun hu=>k467 hu a3 a5 p0 p1 a2
   k583 p0 p2 a6
  have k594:c 32 = 1 → c 42 ≠ 2 → c 10 ≠ 0 → c 10 ≠ 2 → c 39 ≠ 2 → c 14 ≠ 2 → c 45 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k305 a0 hu
   let p1:=fun hu=>k385 hu p0 a1 a5
   let p2:=nn (fun hu=>k496 a2 a6 a3 a4 p1 a1 hu)
   let p3:=fun hu=>k140 hu a0
   let p4:=nn (fun hu=>k574 a7 p3 hu a5)
   k254 p2 p4
  have k595:c 10 ≠ 0 → c 39 ≠ 0 → c 14 ≠ 2 → c 2 = 2 → c 45 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k590 hu a1 a2 a3 a4 a5)
   let p1:=fun hu=>k319 hu p0
   let p2:=nn (fun hu=>k78 a1 hu p1)
   let p3:=fun hu=>k312 hu p2
   let p4:=fun hu=>k230 hu a5
   let p5:=nn (fun hu=>k32 hu p4 a2)
   let p6:=fun hu=>k223 p5 hu
   let p7:=fun hu=>k376 hu p3 p6 p1
   let p8:=fun hu=>k246 hu p2
   let p9:=fun hu=>k190 hu p0
   let p10:=fun hu=>k133 hu p5
   let p11:=fun hu=>k591 hu p7 p3 p8 p1 p9 p10 a2
   let p12:=fun hu=>k325 hu
   let p13:=fun hu=>k592 hu a0 p7 p3 p10 a2 a3
   let p14:=fun hu=>k594 hu p13 a0 p11 p1 a2 a4 a5
   let p15:=nn (fun hu=>k593 p14 hu p13 p1 p10 a2 a3)
   let p16:=fun hu=>k106 p15 hu
   let p17:=nn (fun hu=>k67 p12 hu p16)
   let p18:=fun hu=>k269 hu p17
   let p19:=nn (fun hu=>k379 p11 p18 hu a0 p13 p9)
   let p20:=fun hu=>k254 p19 hu
   let p21:=nn (fun hu=>k574 a5 hu p20 a2)
   let p22:=fun hu=>k257 p19 hu
   let p23:=nn (fun hu=>k87 p22 hu p13)
   k143 p21 p23
  have k596:c 42 = 0 → c 21 ≠ 1 → c 5 ≠ 1 → c 10 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 hu a0
   let p1:=nn (fun hu=>k497 a3 a2 hu p0)
   let p2:=fun hu=>k273 hu a0
   let p3:=nn (fun hu=>k48 p2 a1 hu)
   k217 p1 p3
  have k597:c 42 = 1 → c 19 ≠ 2 → c 14 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k258 hu a0
   let p1:=nn (fun hu=>k43 hu p0 a1)
   let p2:=fun hu=>k143 hu a0
   let p3:=nn (fun hu=>k574 a3 p2 hu a2)
   k254 p1 p3
  have k598:c 42 ≠ 2 → c 42 ≠ 1 → c 5 ≠ 1 → c 29 ≠ 2 → c 10 = 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k87 hu a1 a0)
   let p1:=nn (fun hu=>k596 p0 hu a2 a4)
   let p2:=nn (fun hu=>k385 p1 hu a0 a5)
   let p3:=fun hu=>k305 hu p2
   let p4:=fun hu=>k302 hu p2
   let p5:=fun hu=>k325 hu
   let p6:=fun hu=>k269 p1 hu
   let p7:=nn (fun hu=>k67 p5 p6 hu)
   let p8:=fun hu=>k106 hu p7
   k348 a3 p3 p4 p8
  have k599:c 10 = 0 → c 14 ≠ 2 → c 2 = 2 → c 46 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 hu a3
   let p1:=nn (fun hu=>k32 hu p0 a1)
   let p2:=fun hu=>k133 hu p1
   let p3:=fun hu=>k145 hu a0
   let p4:=fun hu=>k583 hu p3 a2
   let p5:=fun hu=>k121 a2 hu
   let p6:=fun hu=>k584 hu p4 a1 p5 a3
   let p7:=nn (fun hu=>k11 p3 p6 hu)
   let p8:=fun hu=>k150 p7 hu
   let p9:=fun hu=>k597 hu p8 a1 a3
   let p10:=nn (fun hu=>k598 hu p9 p6 p4 a0 a1)
   let p11:=fun hu=>k144 hu p10
   let p12:=nn (fun hu=>k7 p2 hu p11)
   let p13:=fun hu=>k112 hu p10
   let p14:=nn (fun hu=>k585 p13 hu p4 p2 a1)
   k140 p12 p14
  have k600:c 42 = 2 → c 37 ≠ 0 → c 10 ≠ 0 → c 4 ≠ 0 → c 14 ≠ 2 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k259 hu a0
   let p1:=fun hu=>k112 hu a0
   let p2:=fun hu=>k144 hu a0
   let p3:=nn (fun hu=>k7 a3 hu p2)
   let p4:=fun hu=>k140 p3 hu
   let p5:=nn (fun hu=>k585 p1 p4 hu a3 a4)
   let p6:=nn (fun hu=>k583 p5 hu a5)
   let p7:=fun hu=>k12 p6 hu
   let p8:=fun hu=>k13 p6 hu
   let p9:=fun hu=>k517 p0 p7 a3 p8 hu a4
   let p10:=fun hu=>k579 hu
   let p11:=fun hu=>k63 hu p5
   let p12:=fun hu=>k208 hu p5
   let p13:=fun hu=>k403 hu p12 p11
   let p14:=fun hu=>k115 a5 hu
   let p15:=fun hu=>k508 hu p13 p14
   let p16:=nn (fun hu=>k510 hu p10 p11 p12 p15)
   let p17:=fun hu=>k300 p16 hu
   k73 a1 p9 p17
  have k601:c 29 = 2 → c 42 ≠ 2 → c 39 ≠ 2 → c 41 ≠ 0 → c 14 ≠ 2 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=nn (fun hu=>k84 a3 hu p0)
   let p2:=nn (fun hu=>k583 a0 hu a5)
   let p3:=fun hu=>k151 p2 hu
   let p4:=fun hu=>k145 p2 hu
   k377 a0 p1 p3 p4 a1 a2 a4
  have k602:c 13 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k31 a0 hu a1)
   k321 p0
  have k603:c 24 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k51 hu a0 a1)
   k324 p0
  have k604:c 28 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k57 a0 hu a1)
   k579 p0
  have k605:c 31 ≠ 1 → c 31 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k67 hu a0 a1)
   k325 p0
  have k606:c 43 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k89 hu a0 a1)
   k329 p0
  have k607:c 46 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k92 a0 a1 hu)
   k460 p0
  have k608:c 2 ≠ 2 → c 29 = 0 → c 8 ≠ 2 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k340 a1 hu a2 a3 a0)
   k579 p0
  have k609:c 2 ≠ 2 → c 29 = 0 → c 15 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k378 hu a1 a3 a2 a0)
   k579 p0
  have k610:c 2 ≠ 2 → c 29 = 0 → c 15 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k393 hu a1 a2 a3 a0)
   k579 p0
  have k611:c 11 = 2 → c 20 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k402 a0 a1 hu a2)
   k579 p0
  have k612:c 20 ≠ 0 → c 11 ≠ 0 → c 37 ≠ 2 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k406 a0 a3 a1 hu a2)
   k579 p0
  have k613:c 30 ≠ 0 → c 5 = 2 → c 29 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k463 a1 hu a2 a0)
   k579 p0
  have k614:c 21 = 1 → c 5 = 0 → c 39 ≠ 2 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k473 a1 a3 a2 hu a0)
   k568 a1 p0
  have k615:c 21 = 1 → c 45 ≠ 2 → c 5 ≠ 2 → c 19 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k474 a1 a2 hu a0 a4 a3)
   k579 p0
  have k616:c 8 ≠ 1 → c 11 ≠ 0 → c 29 ≠ 2 → c 30 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k490 a0 hu a1 a4 a2 a3)
   k579 p0
  have k617:c 30 ≠ 1 → c 27 ≠ 2 → c 26 ≠ 1 → c 16 ≠ 2 → c 37 ≠ 1 → c 8 ≠ 1 → c 2 ≠ 0 → c 10 ≠ 0 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k503 a5 a2 a3 a0 a4 a6 a7 a1 hu a8)
   k579 p0
  have k618:c 37 = 2 → c 5 ≠ 2 → c 10 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k505 a0 a2 a1 hu)
   k579 p0
  have k619:c 30 ≠ 1 → c 4 ≠ 1 → c 15 = 2 → c 46 = 0 → c 41 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k509 a4 a0 a1 a2 hu a3)
   k578 a3 p0
  have k620:c 8 ≠ 1 → c 28 ≠ 2 → c 29 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k510 a1 hu a2 a3 a0)
   k579 p0
  have k621:c 29 ≠ 2 → c 41 = 1 → c 14 ≠ 0 → c 42 ≠ 2 → c 5 = 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k520 a0 a1 a2 a3 a4 a5 hu)
   k568 a4 p0
  have k622:c 5 ≠ 2 → c 5 ≠ 1 → c 19 ≠ 2 → c 37 ≠ 0 → c 10 ≠ 0 → c 4 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k517 a2 a1 a5 a0 hu a6
   let p1:=fun hu=>k618 hu a0 a4
   k73 a3 p0 p1
  have k623:c 19 ≠ 2 → c 14 ≠ 2 → c 2 = 2 → c 45 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k599 hu a1 a2 a4
   let p1:=nn (fun hu=>k595 p0 hu a1 a2 a3 a4)
   let p2:=fun hu=>k311 hu p1
   let p3:=fun hu=>k230 hu a4
   let p4:=nn (fun hu=>k32 hu p3 a1)
   let p5:=fun hu=>k133 hu p4
   let p6:=fun hu=>k600 hu p2 p0 p5 a1 a2
   let p7:=fun hu=>k80 p1 hu
   let p8:=fun hu=>k226 p4 hu
   let p9:=fun hu=>k601 hu p6 p7 p8 a1 a2
   let p10:=fun hu=>k121 a2 hu
   let p11:=fun hu=>k584 hu p9 a1 p10 a4
   let p12:=nn (fun hu=>k622 hu p11 a0 p2 p0 p5 a1)
   let p13:=fun hu=>k147 p12 hu
   let p14:=fun hu=>k594 hu p6 p0 p13 p7 a1 a3 a4
   let p15:=nn (fun hu=>k585 hu p14 p9 p5 a1)
   let p16:=fun hu=>k597 hu a0 a1 a4
   let p17:=nn (fun hu=>k87 hu p16 p6)
   let p18:=fun hu=>k257 hu p17
   let p19:=nn (fun hu=>k496 p0 a3 p13 p7 hu p6 p18)
   let p20:=fun hu=>k269 p19 hu
   let p21:=nn (fun hu=>k605 p20 hu)
   k106 p15 p21
  have k624:c 2 = 2 → c 15 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k115 a0 hu
   let p1:=fun hu=>k230 hu a2
   let p2:=fun hu=>k530 a0 hu
   let p3:=nn (fun hu=>k36 hu p2 a1)
   let p4:=fun hu=>k220 hu p3
   let p5:=nn (fun hu=>k602 p4 hu)
   let p6:=fun hu=>k219 p5 hu
   let p7:=nn (fun hu=>k32 hu p1 p6)
   let p8:=fun hu=>k133 hu p7
   let p9:=fun hu=>k466 hu a1 a2
   let p10:=nn (fun hu=>k623 hu p6 a0 p9 a2)
   let p11:=fun hu=>k259 p10 hu
   let p12:=fun hu=>k45 hu p10
   let p13:=fun hu=>k256 p10 hu
   let p14:=fun hu=>k500 hu p8 p11 p12 p13
   let p15:=nn (fun hu=>k574 a2 p14 hu p6)
   let p16:=fun hu=>k486 hu p0 p15
   let p17:=fun hu=>k226 p7 hu
   let p18:=fun hu=>k150 hu p10
   let p19:=fun hu=>k518 hu p6 p17 p11 a2 p12 p18
   let p20:=fun hu=>k121 a0 hu
   let p21:=fun hu=>k584 hu p19 p6 p20 a2
   let p22:=nn (fun hu=>k11 hu p21 p18)
   let p23:=fun hu=>k154 p22 hu
   let p24:=nn (fun hu=>k616 p16 hu p19 p23 p18)
   let p25:=fun hu=>k200 p24 hu
   let p26:=fun hu=>k599 hu p6 a0 a2
   let p27:=nn (fun hu=>k595 p26 hu p6 a0 p9 a2)
   let p28:=fun hu=>k618 hu p18 p26
   let p29:=nn (fun hu=>k382 p25 p27 p28 hu p6)
   let p30:=fun hu=>k27 p24 hu
   let p31:=fun hu=>k214 hu p10
   let p32:=fun hu=>k589 p19 p31 p18 hu p6 p20 a2
   let p33:=fun hu=>k151 p22 hu
   let p34:=fun hu=>k550 hu p11 p6 p26 p32 p33
   let p35:=fun hu=>k392 hu p11 p34
   k413 p29 p25 p30 p35 p11 p6
  have k625:c 19 = 2 → c 10 ≠ 0 → c 14 ≠ 2 → c 15 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k214 hu a0
   let p1:=fun hu=>k230 hu a4
   let p2:=nn (fun hu=>k32 hu p1 a2)
   let p3:=fun hu=>k226 p2 hu
   let p4:=fun hu=>k259 a0 hu
   let p5:=fun hu=>k45 hu a0
   let p6:=fun hu=>k150 hu a0
   let p7:=fun hu=>k518 hu a2 p3 p4 a4 p5 p6
   let p8:=fun hu=>k296 hu a4
   let p9:=fun hu=>k256 a0 hu
   let p10:=nn (fun hu=>k55 hu p8 p9)
   let p11:=fun hu=>k491 hu p0 p3 p7 p10 p1 p5
   let p12:=fun hu=>k624 hu a3 a4
   let p13:=fun hu=>k610 p12 hu a3 p6
   let p14:=nn (fun hu=>k61 p13 hu p7)
   let p15:=fun hu=>k302 p14 hu
   let p16:=fun hu=>k385 hu p15 p4 a2
   let p17:=fun hu=>k492 hu p11 p16 p3 p7 p10 p1 p4 p5
   let p18:=fun hu=>k123 hu a4
   let p19:=nn (fun hu=>k5 hu p18 p12)
   let p20:=fun hu=>k119 p19 hu
   let p21:=nn (fun hu=>k616 p17 hu p7 p20 p6)
   let p22:=fun hu=>k466 hu a3 a4
   let p23:=nn (fun hu=>k501 p22 p15 hu p16 a1 p11 a2 p4 p5)
   k200 p21 p23
  have k626:c 5 = 1 → c 19 ≠ 2 → c 30 ≠ 0 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k149 a0 hu
   let p1:=nn (fun hu=>k43 hu p0 a1)
   let p2:=fun hu=>k254 p1 hu
   let p3:=fun hu=>k155 a0 hu
   let p4:=nn (fun hu=>k64 a2 p3 hu)
   let p5:=fun hu=>k294 hu p4
   k55 p2 a3 p5
  have k627:c 19 = 0 → c 29 ≠ 2 → c 42 ≠ 1 → c 14 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k257 a0 hu
   let p1:=nn (fun hu=>k87 p0 a2 hu)
   let p2:=fun hu=>k112 hu p1
   let p3:=fun hu=>k254 a0 hu
   let p4:=nn (fun hu=>k574 a4 hu p3 a3)
   let p5:=fun hu=>k140 p4 hu
   let p6:=fun hu=>k8 hu p4
   k585 p2 p5 a1 p6 a3
  have k628:c 1 = 2 → c 19 ≠ 0 → c 39 ≠ 2 → c 10 ≠ 2 → c 10 ≠ 0 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k112 a0 hu
   let p1:=nn (fun hu=>k496 a4 a5 a3 a2 hu p0 a1)
   let p2:=fun hu=>k106 a0 hu
   let p3:=nn (fun hu=>k605 hu p2)
   k269 p1 p3
  have k629:c 37 ≠ 0 → c 10 ≠ 0 → c 14 ≠ 2 → c 15 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k230 hu a4
   let p1:=nn (fun hu=>k32 hu p0 a2)
   let p2:=fun hu=>k133 hu p1
   let p3:=fun hu=>k123 hu a4
   let p4:=fun hu=>k624 hu a3 a4
   let p5:=nn (fun hu=>k5 hu p3 p4)
   let p6:=fun hu=>k119 p5 hu
   let p7:=fun hu=>k625 hu a1 a2 a3 a4
   let p8:=fun hu=>k296 hu a4
   let p9:=fun hu=>k626 hu p7 p6 p8
   let p10:=nn (fun hu=>k622 hu p9 p7 a0 a1 p2 a2)
   let p11:=fun hu=>k613 p6 p10 hu
   let p12:=fun hu=>k597 hu p7 a2 a4
   let p13:=fun hu=>k627 hu p11 p12 a2 a4
   let p14:=fun hu=>k147 p10 hu
   let p15:=nn (fun hu=>k22 a1 hu p14)
   let p16:=fun hu=>k198 p15 hu
   let p17:=nn (fun hu=>k73 a0 p16 hu)
   let p18:=fun hu=>k313 p17 hu
   let p19:=fun hu=>k466 hu a3 a4
   let p20:=fun hu=>k628 hu p13 p18 p14 a1 p19
   let p21:=nn (fun hu=>k585 p20 hu p11 p2 a2)
   let p22:=fun hu=>k140 hu p21
   let p23:=nn (fun hu=>k594 p21 hu a1 p14 p18 a2 p19 a4)
   let p24:=fun hu=>k144 hu p23
   k7 p2 p22 p24
  have k630:c 42 = 2 → c 5 = 0 → c 5 ≠ 2 → c 20 ≠ 0 → c 37 ≠ 1 → c 19 ≠ 2 → c 14 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k230 hu a7
   let p1:=nn (fun hu=>k32 hu p0 a6)
   let p2:=fun hu=>k133 hu p1
   let p3:=fun hu=>k144 hu a0
   let p4:=nn (fun hu=>k7 p2 hu p3)
   let p5:=fun hu=>k140 p4 hu
   let p6:=fun hu=>k112 hu a0
   let p7:=nn (fun hu=>k374 hu p5 p6 p2 a6)
   let p8:=fun hu=>k267 hu p7
   let p9:=nn (fun hu=>k46 a3 p8 hu)
   let p10:=fun hu=>k223 p1 hu
   let p11:=nn (fun hu=>k376 p9 a4 p10 hu)
   let p12:=fun hu=>k88 hu a0
   let p13:=fun hu=>k319 p11 hu
   let p14:=fun hu=>k470 hu p13 a7
   let p15:=nn (fun hu=>k511 a1 p12 a5 p14 a2 hu)
   let p16:=fun hu=>k195 p15 hu
   let p17:=fun hu=>k148 a1 hu
   let p18:=fun hu=>k477 a2 p9 p17 a4 hu a7
   let p19:=fun hu=>k275 hu a0
   let p20:=nn (fun hu=>k48 hu p18 p19)
   let p21:=fun hu=>k215 hu p20
   let p22:=nn (fun hu=>k43 p17 hu a5)
   let p23:=fun hu=>k213 hu p22
   let p24:=nn (fun hu=>k29 p21 p23 hu)
   let p25:=fun hu=>k95 hu p24
   k478 p11 p16 p25 a7
  have k631:c 10 ≠ 0 → c 14 ≠ 2 → c 15 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k466 hu a2 a3
   let p1:=nn (fun hu=>k629 hu a0 a1 a2 a3)
   let p2:=fun hu=>k298 hu p1
   let p3:=nn (fun hu=>k604 p2 hu)
   let p4:=fun hu=>k153 hu p3
   let p5:=fun hu=>k624 hu a2 a3
   let p6:=fun hu=>k609 p5 hu a2 p2
   let p7:=fun hu=>k230 hu a3
   let p8:=fun hu=>k625 hu a0 a1 a2 a3
   let p9:=fun hu=>k123 hu a3
   let p10:=nn (fun hu=>k5 hu p9 p5)
   let p11:=fun hu=>k119 p10 hu
   let p12:=fun hu=>k296 hu a3
   let p13:=fun hu=>k626 hu p8 p11 p12
   let p14:=nn (fun hu=>k11 hu p13 p4)
   let p15:=fun hu=>k260 hu p1
   let p16:=fun hu=>k74 p1 hu
   let p17:=fun hu=>k630 hu p14 p4 p15 p16 p8 a1 a3
   let p18:=fun hu=>k148 p14 hu
   let p19:=fun hu=>k469 a1 p4 hu p6 a3 p7 p17 p18
   let p20:=fun hu=>k385 hu p19 p17 a1
   let p21:=nn (fun hu=>k561 p7 p19 p15 hu a1)
   let p22:=fun hu=>k316 hu p21
   k501 p0 p19 p15 p20 a0 p22 a1 p17 p18
  have k632:c 5 ≠ 2 → c 10 = 0 → c 14 ≠ 2 → c 30 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k145 hu a1
   let p1:=nn (fun hu=>k11 p0 hu a0)
   let p2:=fun hu=>k296 hu a4
   let p3:=nn (fun hu=>k626 p1 hu a3 p2)
   let p4:=fun hu=>k259 p3 hu
   let p5:=fun hu=>k214 hu p3
   let p6:=fun hu=>k582 p4 p5 a4 a1 hu a2
   let p7:=fun hu=>k191 a1 hu
   let p8:=nn (fun hu=>k29 p7 hu p5)
   let p9:=fun hu=>k216 p8 hu
   let p10:=fun hu=>k230 hu a4
   let p11:=nn (fun hu=>k32 hu p10 a2)
   let p12:=fun hu=>k226 p11 hu
   let p13:=fun hu=>k45 hu p3
   let p14:=fun hu=>k518 hu a2 p12 p4 a4 p13 a0
   let p15:=fun hu=>k133 hu p11
   let p16:=fun hu=>k256 p3 hu
   let p17:=fun hu=>k500 hu p15 p4 p13 p16
   let p18:=nn (fun hu=>k574 a4 p17 hu a2)
   let p19:=fun hu=>k492 hu p6 p9 p12 p14 p18 p10 p4 p13
   let p20:=fun hu=>k155 p1 hu
   let p21:=nn (fun hu=>k64 a3 p20 hu)
   let p22:=fun hu=>k177 hu p21
   let p23:=nn (fun hu=>k17 hu p19 p22)
   let p24:=fun hu=>k172 p23 hu
   let p25:=nn (fun hu=>k616 p19 hu p14 a3 a0)
   let p26:=fun hu=>k200 p25 hu
   let p27:=fun hu=>k493 hu p26 p6 p9 p12 p14 p18 p10 p4 p13
   k604 p24 p27
  have k633:c 14 ≠ 2 → c 15 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k230 hu a2
   let p1:=nn (fun hu=>k32 hu p0 a0)
   let p2:=fun hu=>k133 hu p1
   let p3:=nn (fun hu=>k631 hu a0 a1 a2)
   let p4:=fun hu=>k123 hu a2
   let p5:=fun hu=>k624 hu a1 a2
   let p6:=nn (fun hu=>k5 hu p4 p5)
   let p7:=fun hu=>k119 p6 hu
   let p8:=nn (fun hu=>k632 hu p3 a0 p7 a2)
   let p9:=fun hu=>k150 p8 hu
   let p10:=fun hu=>k597 hu p9 a0 a2
   let p11:=fun hu=>k14 hu p8
   let p12:=fun hu=>k613 p7 p8 hu
   let p13:=nn (fun hu=>k598 hu p10 p11 p12 p3 a0)
   let p14:=fun hu=>k144 hu p13
   let p15:=nn (fun hu=>k7 p2 hu p14)
   let p16:=fun hu=>k112 hu p13
   let p17:=nn (fun hu=>k585 p16 hu p12 p2 a0)
   k140 p15 p17
  have k634:c 41 = 0 → c 8 ≠ 1 → c 28 ≠ 2 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k301 hu a0
   let p1:=nn (fun hu=>k620 a1 a2 p0 hu)
   let p2:=fun hu=>k266 hu a0
   let p3:=nn (fun hu=>k46 p2 a3 hu)
   k202 p1 p3
  have k635:c 5 = 2 → c 20 ≠ 1 → c 39 ≠ 2 → c 41 ≠ 2 → c 14 ≠ 0 → c 30 ≠ 0 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=nn (fun hu=>k64 a5 hu p0)
   let p2:=fun hu=>k176 hu p1
   let p3:=fun hu=>k153 a0 hu
   let p4:=fun hu=>k634 hu p2 p3 a1
   let p5:=nn (fun hu=>k84 p4 hu a3)
   let p6:=fun hu=>k613 a5 a0 hu
   let p7:=fun hu=>k305 hu p5
   let p8:=fun hu=>k302 hu p5
   let p9:=nn (fun hu=>k348 p6 p7 p8 hu)
   let p10:=fun hu=>k109 p9 hu
   let p11:=nn (fun hu=>k506 p5 p10 hu a4)
   let p12:=fun hu=>k143 p11 hu
   let p13:=fun hu=>k112 p9 hu
   let p14:=nn (fun hu=>k87 hu p12 p13)
   let p15:=fun hu=>k106 p9 hu
   let p16:=nn (fun hu=>k605 hu p15)
   let p17:=fun hu=>k269 hu p16
   let p18:=fun hu=>k14 hu a0
   let p19:=fun hu=>k147 a0 hu
   let p20:=fun hu=>k257 hu p14
   let p21:=nn (fun hu=>k496 hu a6 p19 a2 p17 p13 p20)
   k596 p14 p17 p18 p21
  have k636:c 19 = 2 → c 4 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k256 a0 hu
   let p1:=nn (fun hu=>k55 hu a2 p0)
   let p2:=fun hu=>k136 hu p1
   let p3:=fun hu=>k259 a0 hu
   let p4:=fun hu=>k45 hu a0
   let p5:=fun hu=>k500 hu p2 p3 p4 p0
   k7 p2 p5 a1
  have k637:c 15 ≠ 2 → c 46 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k633 hu a0 a1)
   let p1:=fun hu=>k135 hu p0
   let p2:=fun hu=>k296 hu a1
   let p3:=fun hu=>k636 hu p1 p2
   let p4:=fun hu=>k123 hu a1
   let p5:=fun hu=>k624 hu a0 a1
   let p6:=nn (fun hu=>k5 hu p4 p5)
   let p7:=fun hu=>k119 p6 hu
   let p8:=fun hu=>k626 hu p3 p7 p2
   let p9:=fun hu=>k170 hu a1
   let p10:=fun hu=>k116 p6 hu
   let p11:=fun hu=>k219 hu p0
   let p12:=nn (fun hu=>k602 hu p11)
   let p13:=fun hu=>k220 p12 hu
   let p14:=nn (fun hu=>k36 p13 hu a0)
   let p15:=fun hu=>k233 p14 hu
   let p16:=nn (fun hu=>k38 p10 p15 hu)
   let p17:=fun hu=>k162 hu p16
   let p18:=nn (fun hu=>k16 hu p9 p17)
   let p19:=fun hu=>k163 p18 hu
   let p20:=fun hu=>k225 p0 hu
   let p21:=nn (fun hu=>k81 p19 hu p20)
   let p22:=fun hu=>k264 hu p21
   let p23:=fun hu=>k466 hu a0 a1
   let p24:=fun hu=>k240 p14 hu
   let p25:=nn (fun hu=>k90 p23 p24 hu)
   let p26:=fun hu=>k319 hu p25
   let p27:=fun hu=>k228 p0 hu
   let p28:=fun hu=>k34 hu p0
   let p29:=fun hu=>k635 hu p22 p26 p27 p28 p7 p23
   let p30:=nn (fun hu=>k11 hu p8 p29)
   let p31:=fun hu=>k315 hu p21
   let p32:=nn (fun hu=>k78 hu p31 p26)
   let p33:=fun hu=>k311 hu p32
   let p34:=fun hu=>k145 p30 hu
   let p35:=fun hu=>k618 hu p29 p34
   let p36:=nn (fun hu=>k73 p33 hu p35)
   let p37:=fun hu=>k198 hu p36
   let p38:=fun hu=>k151 p30 hu
   let p39:=fun hu=>k609 p5 hu a0 p38
   let p40:=nn (fun hu=>k512 hu p3 p1 p30 p29 p37 p28 p39)
   let p41:=fun hu=>k148 p30 hu
   let p42:=nn (fun hu=>k43 p41 hu p3)
   let p43:=fun hu=>k213 hu p42
   let p44:=nn (fun hu=>k350 p36 p34 p43 hu p26)
   let p45:=fun hu=>k551 hu a0 p24
   let p46:=nn (fun hu=>k371 p44 hu p43 p45)
   let p47:=fun hu=>k614 hu p30 p26 p33
   let p48:=nn (fun hu=>k381 hu p46 p47 p45)
   k182 p40 p48
  have k638:c 39 ≠ 2 → c 39 ≠ 1 → c 5 = 0 → c 5 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k637 hu a4)
   let p1:=fun hu=>k241 p0 hu
   let p2:=fun hu=>k470 hu p1 a4
   let p3:=fun hu=>k221 hu p0
   let p4:=nn (fun hu=>k602 hu p3)
   let p5:=fun hu=>k218 p4 hu
   let p6:=fun hu=>k230 hu a4
   let p7:=nn (fun hu=>k32 p5 p6 hu)
   let p8:=fun hu=>k135 hu p7
   let p9:=fun hu=>k296 hu a4
   let p10:=fun hu=>k636 hu p8 p9
   let p11:=nn (fun hu=>k78 hu a1 a0)
   let p12:=fun hu=>k311 hu p11
   let p13:=fun hu=>k145 a2 hu
   let p14:=fun hu=>k618 hu a3 p13
   let p15:=nn (fun hu=>k73 p12 hu p14)
   let p16:=fun hu=>k198 hu p15
   let p17:=nn (fun hu=>k512 p2 p10 p8 a2 a3 p16 p5 hu)
   let p18:=fun hu=>k301 p17 hu
   let p19:=nn (fun hu=>k511 a2 hu p10 p2 a3 p16)
   let p20:=fun hu=>k88 p19 hu
   let p21:=fun hu=>k614 hu a2 a0 p12
   let p22:=fun hu=>k151 a2 hu
   let p23:=nn (fun hu=>k604 p22 hu)
   k521 p18 p20 a4 p21 a2 p23 p15
  have k639:c 42 ≠ 2 → c 5 = 0 → c 5 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k148 a1 hu
   let p1:=nn (fun hu=>k637 hu a3)
   let p2:=fun hu=>k221 hu p1
   let p3:=nn (fun hu=>k602 hu p2)
   let p4:=fun hu=>k218 p3 hu
   let p5:=fun hu=>k230 hu a3
   let p6:=nn (fun hu=>k32 p4 p5 hu)
   let p7:=fun hu=>k135 hu p6
   let p8:=fun hu=>k296 hu a3
   let p9:=fun hu=>k636 hu p7 p8
   let p10:=nn (fun hu=>k43 p0 hu p9)
   let p11:=fun hu=>k258 p10 hu
   let p12:=nn (fun hu=>k87 hu p11 a0)
   let p13:=fun hu=>k142 hu p12
   let p14:=nn (fun hu=>k7 p13 hu p7)
   let p15:=fun hu=>k140 p14 hu
   let p16:=fun hu=>k241 p1 hu
   let p17:=fun hu=>k615 hu p16 a2 p0 a3
   let p18:=nn (fun hu=>k538 a0 hu p17 p11)
   let p19:=fun hu=>k109 p18 hu
   let p20:=nn (fun hu=>k68 hu p15 p19)
   let p21:=fun hu=>k304 p20 hu
   let p22:=nn (fun hu=>k471 p18 hu p15)
   let p23:=fun hu=>k287 p22 hu
   let p24:=fun hu=>k621 p23 hu p4 a0 a1 a2
   let p25:=fun hu=>k228 p6 hu
   k84 p21 p24 p25
  have k640:c 5 ≠ 2 → c 5 ≠ 1 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k11 hu a1 a0)
   let p1:=nn (fun hu=>k639 hu p0 a0 a2)
   let p2:=fun hu=>k259 hu p1
   let p3:=nn (fun hu=>k637 hu a2)
   let p4:=nn (fun hu=>k540 p1 hu p2 p0 p3)
   let p5:=fun hu=>k80 p4 hu
   let p6:=fun hu=>k79 p4 hu
   k638 p5 p6 p0 a0 a2
  have k641:c 39 = 0 → c 30 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k314 a0 hu
   let p1:=nn (fun hu=>k637 hu a2)
   let p2:=fun hu=>k221 hu p1
   let p3:=nn (fun hu=>k602 hu p2)
   let p4:=fun hu=>k218 p3 hu
   let p5:=fun hu=>k230 hu a2
   let p6:=nn (fun hu=>k32 p4 p5 hu)
   let p7:=fun hu=>k225 p6 hu
   let p8:=nn (fun hu=>k81 p0 hu p7)
   let p9:=fun hu=>k264 hu p8
   let p10:=fun hu=>k80 a0 hu
   let p11:=fun hu=>k228 p6 hu
   let p12:=fun hu=>k317 a0 hu
   let p13:=fun hu=>k635 hu p9 p10 p11 p4 a1 p12
   let p14:=fun hu=>k135 hu p6
   let p15:=fun hu=>k296 hu a2
   let p16:=fun hu=>k636 hu p14 p15
   let p17:=fun hu=>k626 hu p16 a1 p15
   k640 p13 p17 a2
  have k642:c 39 ≠ 2 → c 30 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k641 hu a1 a2
   let p1:=nn (fun hu=>k78 p0 hu a0)
   let p2:=fun hu=>k318 p1 hu
   let p3:=nn (fun hu=>k637 hu a2)
   let p4:=fun hu=>k241 p3 hu
   let p5:=nn (fun hu=>k90 hu p2 p4)
   let p6:=fun hu=>k166 hu p5
   let p7:=fun hu=>k170 hu a2
   let p8:=nn (fun hu=>k16 p6 p7 hu)
   let p9:=fun hu=>k165 p8 hu
   let p10:=fun hu=>k312 hu p1
   let p11:=fun hu=>k541 hu p0 p9 p10
   let p12:=fun hu=>k221 hu p3
   let p13:=nn (fun hu=>k602 hu p12)
   let p14:=fun hu=>k218 p13 hu
   let p15:=fun hu=>k230 hu a2
   let p16:=nn (fun hu=>k32 p14 p15 hu)
   let p17:=fun hu=>k135 hu p16
   let p18:=fun hu=>k296 hu a2
   let p19:=fun hu=>k636 hu p17 p18
   let p20:=fun hu=>k626 hu p19 a1 p18
   let p21:=nn (fun hu=>k640 hu p20 a2)
   let p22:=nn (fun hu=>k533 a0 p0 p21 hu p16 p3)
   let p23:=fun hu=>k201 p22 hu
   let p24:=nn (fun hu=>k46 p11 p23 hu)
   let p25:=fun hu=>k153 p21 hu
   let p26:=nn (fun hu=>k604 hu p25)
   let p27:=fun hu=>k298 p26 hu
   let p28:=nn (fun hu=>k73 p27 p10 hu)
   k262 p24 p28
  have k643:c 30 ≠ 0 → c 46 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k637 hu a1)
   let p1:=fun hu=>k221 hu p0
   let p2:=nn (fun hu=>k602 hu p1)
   let p3:=fun hu=>k218 p2 hu
   let p4:=fun hu=>k230 hu a1
   let p5:=nn (fun hu=>k32 p3 p4 hu)
   let p6:=fun hu=>k135 hu p5
   let p7:=fun hu=>k296 hu a1
   let p8:=fun hu=>k636 hu p6 p7
   let p9:=fun hu=>k626 hu p8 a0 p7
   let p10:=nn (fun hu=>k640 hu p9 a1)
   let p11:=fun hu=>k613 a0 p10 hu
   let p12:=fun hu=>k156 p10 hu
   let p13:=nn (fun hu=>k64 a0 hu p12)
   let p14:=fun hu=>k176 hu p13
   let p15:=fun hu=>k153 p10 hu
   let p16:=nn (fun hu=>k642 hu a0 a1)
   let p17:=fun hu=>k241 p0 hu
   let p18:=fun hu=>k470 hu p17 a1
   let p19:=nn (fun hu=>k534 p16 p10 hu p6 a1 p18)
   let p20:=fun hu=>k261 hu p19
   let p21:=fun hu=>k634 hu p14 p15 p20
   let p22:=fun hu=>k228 p5 hu
   let p23:=nn (fun hu=>k84 p21 hu p22)
   let p24:=fun hu=>k305 hu p23
   let p25:=fun hu=>k302 hu p23
   let p26:=nn (fun hu=>k348 p11 p24 p25 hu)
   let p27:=fun hu=>k106 p26 hu
   let p28:=nn (fun hu=>k605 hu p27)
   let p29:=fun hu=>k269 hu p28
   let p30:=fun hu=>k198 hu p19
   let p31:=fun hu=>k147 p10 hu
   let p32:=nn (fun hu=>k22 hu p30 p31)
   let p33:=fun hu=>k596 hu p29 p9 p32
   let p34:=fun hu=>k109 p26 hu
   let p35:=nn (fun hu=>k506 p23 p34 hu p3)
   let p36:=fun hu=>k143 p35 hu
   let p37:=fun hu=>k112 p26 hu
   k87 p33 p36 p37
  have k644:c 41 = 1 → c 4 ≠ 1 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k643 hu a2)
   let p1:=fun hu=>k154 hu p0
   let p2:=fun hu=>k119 hu p0
   let p3:=fun hu=>k123 hu a2
   let p4:=nn (fun hu=>k5 p2 p3 hu)
   let p5:=fun hu=>k583 hu p1 p4
   let p6:=fun hu=>k305 hu a0
   let p7:=fun hu=>k302 hu a0
   let p8:=fun hu=>k292 hu p0
   let p9:=nn (fun hu=>k574 a2 a1 p8 hu)
   let p10:=fun hu=>k34 hu p9
   let p11:=nn (fun hu=>k506 a0 hu a1 p10)
   let p12:=fun hu=>k109 hu p11
   k348 p5 p6 p7 p12
  have k645:c 41 = 0 → c 20 ≠ 1 → c 37 ≠ 2 → c 28 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k301 hu a0
   let p1:=fun hu=>k266 hu a0
   let p2:=fun hu=>k611 hu p1 a2
   let p3:=nn (fun hu=>k620 hu a3 p0 p2)
   let p4:=fun hu=>k403 hu p2 p0
   k508 p3 p4 a4
  have k646:c 39 = 2 → c 5 = 2 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k153 a1 hu
   let p1:=nn (fun hu=>k604 hu p0)
   let p2:=fun hu=>k298 p1 hu
   let p3:=fun hu=>k313 hu a0
   let p4:=nn (fun hu=>k73 p2 hu p3)
   let p5:=fun hu=>k261 hu p4
   let p6:=nn (fun hu=>k643 hu a2)
   let p7:=fun hu=>k119 hu p6
   let p8:=fun hu=>k123 hu a2
   let p9:=nn (fun hu=>k5 p7 p8 hu)
   let p10:=fun hu=>k115 p9 hu
   let p11:=fun hu=>k645 hu p5 p3 p0 p10
   let p12:=nn (fun hu=>k637 hu a2)
   let p13:=fun hu=>k221 hu p12
   let p14:=nn (fun hu=>k602 hu p13)
   let p15:=fun hu=>k218 p14 hu
   let p16:=fun hu=>k230 hu a2
   let p17:=nn (fun hu=>k32 p15 p16 hu)
   let p18:=fun hu=>k228 p17 hu
   let p19:=nn (fun hu=>k84 p11 hu p18)
   let p20:=nn (fun hu=>k644 p19 hu a2)
   let p21:=fun hu=>k143 p20 hu
   let p22:=fun hu=>k13 hu a1
   let p23:=fun hu=>k583 hu p22 p9
   let p24:=fun hu=>k305 hu p19
   let p25:=fun hu=>k302 hu p19
   let p26:=nn (fun hu=>k348 p23 p24 p25 hu)
   let p27:=fun hu=>k112 p26 hu
   let p28:=nn (fun hu=>k87 hu p21 p27)
   let p29:=fun hu=>k106 p26 hu
   let p30:=nn (fun hu=>k605 hu p29)
   let p31:=fun hu=>k269 hu p30
   let p32:=fun hu=>k14 hu a1
   let p33:=fun hu=>k198 hu p4
   let p34:=fun hu=>k147 a1 hu
   let p35:=nn (fun hu=>k22 hu p33 p34)
   k596 p28 p31 p32 p35
  have k647:c 41 = 1 → c 5 = 2 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k644 a0 hu a2)
   let p1:=fun hu=>k143 p0 hu
   let p2:=fun hu=>k13 hu a1
   let p3:=nn (fun hu=>k643 hu a2)
   let p4:=fun hu=>k119 hu p3
   let p5:=fun hu=>k123 hu a2
   let p6:=nn (fun hu=>k5 p4 p5 hu)
   let p7:=fun hu=>k583 hu p2 p6
   let p8:=fun hu=>k305 hu a0
   let p9:=fun hu=>k302 hu a0
   let p10:=nn (fun hu=>k348 p7 p8 p9 hu)
   let p11:=fun hu=>k112 p10 hu
   let p12:=nn (fun hu=>k87 hu p1 p11)
   let p13:=fun hu=>k106 p10 hu
   let p14:=nn (fun hu=>k605 hu p13)
   let p15:=fun hu=>k269 hu p14
   let p16:=fun hu=>k14 hu a1
   let p17:=fun hu=>k596 p12 p15 p16 hu
   let p18:=fun hu=>k147 a1 hu
   let p19:=nn (fun hu=>k22 p17 hu p18)
   let p20:=fun hu=>k198 p19 hu
   let p21:=fun hu=>k646 hu a1 a2
   let p22:=fun hu=>k170 hu a2
   let p23:=fun hu=>k257 hu p12
   let p24:=fun hu=>k498 hu p17 p20 p21 p15 p22 p11 p23
   let p25:=fun hu=>k267 hu a0
   let p26:=nn (fun hu=>k46 p24 p25 hu)
   let p27:=fun hu=>k153 a1 hu
   let p28:=nn (fun hu=>k604 hu p27)
   let p29:=fun hu=>k298 p28 hu
   let p30:=nn (fun hu=>k73 p29 p20 hu)
   k262 p26 p30
  have k648:c 5 = 2 → c 46 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k646 hu a0 a1
   let p1:=fun hu=>k647 hu a0 a1
   let p2:=nn (fun hu=>k637 hu a1)
   let p3:=fun hu=>k221 hu p2
   let p4:=nn (fun hu=>k602 hu p3)
   let p5:=fun hu=>k218 p4 hu
   let p6:=fun hu=>k230 hu a1
   let p7:=nn (fun hu=>k32 p5 p6 hu)
   let p8:=fun hu=>k228 p7 hu
   let p9:=nn (fun hu=>k84 hu p1 p8)
   let p10:=fun hu=>k301 hu p9
   let p11:=fun hu=>k13 hu a0
   let p12:=nn (fun hu=>k643 hu a1)
   let p13:=fun hu=>k119 hu p12
   let p14:=fun hu=>k123 hu a1
   let p15:=nn (fun hu=>k5 p13 p14 hu)
   let p16:=fun hu=>k583 hu p11 p15
   let p17:=nn (fun hu=>k61 p10 hu p16)
   let p18:=fun hu=>k207 hu p17
   let p19:=nn (fun hu=>k533 p0 hu a0 p18 p7 p2)
   let p20:=fun hu=>k266 hu p9
   let p21:=fun hu=>k225 p7 hu
   let p22:=nn (fun hu=>k528 p19 p20 hu p21)
   let p23:=fun hu=>k153 a0 hu
   let p24:=nn (fun hu=>k604 hu p23)
   let p25:=fun hu=>k203 hu p24
   let p26:=nn (fun hu=>k26 p25 p18 hu)
   let p27:=nn (fun hu=>k611 p26 p20 hu)
   k75 p22 p27
  have k649:c 37 = 1 → c 41 = 0 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k643 hu a2)
   let p1:=fun hu=>k175 hu p0
   let p2:=fun hu=>k266 hu a1
   let p3:=fun hu=>k75 a0 hu
   let p4:=fun hu=>k611 hu p2 p3
   let p5:=fun hu=>k301 hu a1
   let p6:=fun hu=>k403 hu p4 p5
   let p7:=fun hu=>k119 hu p0
   let p8:=fun hu=>k123 hu a2
   let p9:=nn (fun hu=>k5 p7 p8 hu)
   let p10:=fun hu=>k115 p9 hu
   let p11:=fun hu=>k508 hu p6 p10
   let p12:=nn (fun hu=>k17 p1 p11 hu)
   let p13:=nn (fun hu=>k620 p11 hu p5 p4)
   k174 p12 p13
  have k650:c 41 = 0 → c 46 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k643 hu a1)
   let p1:=fun hu=>k175 hu p0
   let p2:=fun hu=>k266 hu a0
   let p3:=fun hu=>k648 hu a1
   let p4:=nn (fun hu=>k637 hu a1)
   let p5:=fun hu=>k649 hu a0 a1
   let p6:=fun hu=>k226 hu a0
   let p7:=fun hu=>k230 hu a1
   let p8:=nn (fun hu=>k32 p6 p7 hu)
   let p9:=fun hu=>k225 p8 hu
   let p10:=fun hu=>k528 hu p2 p5 p9
   let p11:=fun hu=>k546 hu p4 p5 p10
   let p12:=fun hu=>k618 hu p3 p11
   let p13:=fun hu=>k611 hu p2 p12
   let p14:=fun hu=>k301 hu a0
   let p15:=fun hu=>k403 hu p13 p14
   let p16:=fun hu=>k119 hu p0
   let p17:=fun hu=>k123 hu a1
   let p18:=nn (fun hu=>k5 p16 p17 hu)
   let p19:=fun hu=>k115 p18 hu
   let p20:=fun hu=>k508 hu p15 p19
   let p21:=nn (fun hu=>k73 hu p5 p12)
   let p22:=fun hu=>k298 hu p21
   let p23:=nn (fun hu=>k604 p22 hu)
   let p24:=fun hu=>k174 hu p23
   k17 p1 p20 p24
  have k651:c 46 = 1 → False :=fun a0=>
   let p0:=fun hu=>k648 hu a0
   let p1:=nn (fun hu=>k640 p0 hu a0)
   let p2:=fun hu=>k149 p1 hu
   let p3:=nn (fun hu=>k643 hu a0)
   let p4:=fun hu=>k292 hu p3
   let p5:=fun hu=>k296 hu a0
   let p6:=nn (fun hu=>k55 p4 p5 hu)
   let p7:=fun hu=>k256 hu p6
   let p8:=nn (fun hu=>k43 hu p2 p7)
   let p9:=fun hu=>k257 p8 hu
   let p10:=fun hu=>k650 hu a0
   let p11:=fun hu=>k154 hu p3
   let p12:=fun hu=>k119 hu p3
   let p13:=fun hu=>k123 hu a0
   let p14:=nn (fun hu=>k5 p12 p13 hu)
   let p15:=fun hu=>k583 hu p11 p14
   let p16:=fun hu=>k66 p3 hu
   let p17:=nn (fun hu=>k584 p1 p15 hu p16 a0)
   let p18:=fun hu=>k228 p17 hu
   let p19:=nn (fun hu=>k84 p10 hu p18)
   let p20:=nn (fun hu=>k644 p19 hu a0)
   let p21:=fun hu=>k143 p20 hu
   let p22:=fun hu=>k305 hu p19
   let p23:=fun hu=>k302 hu p19
   let p24:=nn (fun hu=>k348 p15 p22 p23 hu)
   let p25:=fun hu=>k112 p24 hu
   k87 p9 p21 p25
  have k652:c 46 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k607 a0 hu)
   k651 p0
  have k653:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k119 a0 hu
   let p1:=fun hu=>k122 a0 hu
   let p2:=nn (fun hu=>k607 p1 hu)
   k643 p0 p2
  have k654:c 7 = 0 → False :=fun a0=>
   let p0:=fun hu=>k169 a0 hu
   let p1:=nn (fun hu=>k607 p0 hu)
   k651 p1
  have k655:c 14 = 0 → False :=fun a0=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=nn (fun hu=>k607 p0 hu)
   k651 p1
  have k656:c 27 = 0 → False :=fun a0=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=fun hu=>k295 a0 hu
   let p2:=nn (fun hu=>k607 p1 hu)
   k643 p0 p2
  have k657:c 29 = 0 → c 5 ≠ 2 → c 20 ≠ 0 → c 37 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k206 hu a0
   let p1:=nn (fun hu=>k612 a2 p0 a3 hu)
   let p2:=fun hu=>k268 p1 hu
   let p3:=nn (fun hu=>k84 a4 hu p2)
   let p4:=nn (fun hu=>k462 a0 hu)
   let p5:=fun hu=>k289 p4 hu
   let p6:=fun hu=>k655 hu
   let p7:=nn (fun hu=>k506 p3 p5 hu p6)
   let p8:=fun hu=>k143 p7 hu
   let p9:=fun hu=>k63 a0 hu
   let p10:=fun hu=>k305 hu p3
   let p11:=fun hu=>k62 a0 hu
   let p12:=nn (fun hu=>k348 p9 p10 p11 hu)
   let p13:=fun hu=>k112 p12 hu
   let p14:=nn (fun hu=>k87 hu p8 p13)
   let p15:=fun hu=>k257 hu p14
   let p16:=fun hu=>k621 p9 p3 p6 p13 hu a1
   let p17:=nn (fun hu=>k11 p16 hu a1)
   let p18:=fun hu=>k149 p17 hu
   let p19:=fun hu=>k10 p7 hu
   let p20:=fun hu=>k137 p7 hu
   let p21:=fun hu=>k636 hu p19 p20
   k43 p15 p18 p21
  have k658:c 15 = 2 → c 3 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=nn (fun hu=>k603 hu p0)
   let p2:=fun hu=>k283 p1 hu
   let p3:=fun hu=>k234 a0 hu
   let p4:=fun hu=>k653 hu
   k504 a1 p2 p3 p4
  have k659:c 5 = 1 → c 19 ≠ 2 → c 27 ≠ 1 → c 15 ≠ 0 → c 38 ≠ 0 → c 8 ≠ 2 → c 39 ≠ 0 → c 10 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k146 a0 hu
   let p1:=nn (fun hu=>k22 a7 p0 hu)
   let p2:=fun hu=>k149 a0 hu
   let p3:=nn (fun hu=>k43 hu p2 a1)
   let p4:=fun hu=>k212 hu p3
   let p5:=nn (fun hu=>k626 a0 a1 hu a2)
   let p6:=fun hu=>k175 hu p5
   let p7:=nn (fun hu=>k17 p6 hu a5)
   let p8:=nn (fun hu=>k508 p7 a4 hu)
   let p9:=fun hu=>k658 hu p8
   let p10:=nn (fun hu=>k36 a3 hu p9)
   let p11:=fun hu=>k240 p10 hu
   let p12:=fun hu=>k551 hu p9 p11
   let p13:=nn (fun hu=>k333 p1 p4 hu p12)
   let p14:=fun hu=>k246 p13 hu
   let p15:=nn (fun hu=>k78 a6 p14 hu)
   let p16:=fun hu=>k182 hu p13
   let p17:=fun hu=>k548 hu p16 p9
   let p18:=nn (fun hu=>k90 p17 p11 hu)
   k319 p15 p18
  have k660:c 4 = 1 → c 15 ≠ 0 → c 1 ≠ 2 → c 4 ≠ 2 → c 38 ≠ 0 → c 8 ≠ 2 → c 5 ≠ 2 → c 39 ≠ 0 → c 10 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k653 hu
   let p1:=fun hu=>k137 a0 hu
   let p2:=fun hu=>k636 hu a3 p1
   let p3:=fun hu=>k659 hu p2 p1 a1 a4 a5 a7 a8
   let p4:=nn (fun hu=>k11 hu p3 a6)
   let p5:=fun hu=>k154 p4 hu
   let p6:=fun hu=>k656 hu
   let p7:=nn (fun hu=>k55 p6 p1 hu)
   let p8:=fun hu=>k294 p7 hu
   let p9:=nn (fun hu=>k64 p5 hu p8)
   let p10:=fun hu=>k120 hu p9
   let p11:=nn (fun hu=>k5 p0 p10 hu)
   let p12:=fun hu=>k530 p11 hu
   let p13:=nn (fun hu=>k36 a1 p12 hu)
   let p14:=fun hu=>k148 p4 hu
   let p15:=fun hu=>k522 p13 hu a7 p14 a6
   let p16:=fun hu=>k143 a0 hu
   let p17:=nn (fun hu=>k538 hu a2 p15 p16)
   k540 p17 a7 p2 p4 p13
  have k661:c 15 = 2 → c 4 ≠ 1 → c 41 = 1 → c 37 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k652 hu)
   let p1:=nn (fun hu=>k619 hu a1 a0 p0 a2)
   let p2:=fun hu=>k155 hu p1
   let p3:=fun hu=>k298 hu a3
   let p4:=nn (fun hu=>k604 p3 hu)
   let p5:=fun hu=>k153 hu p4
   let p6:=nn (fun hu=>k11 hu p2 p5)
   let p7:=fun hu=>k148 p6 hu
   let p8:=fun hu=>k655 hu
   let p9:=fun hu=>k227 hu a2
   let p10:=nn (fun hu=>k32 p8 p9 hu)
   let p11:=fun hu=>k135 hu p10
   let p12:=fun hu=>k293 hu p1
   let p13:=fun hu=>k636 hu p11 p12
   let p14:=nn (fun hu=>k43 p7 hu p13)
   let p15:=nn (fun hu=>k7 hu a1 p11)
   let p16:=fun hu=>k142 p15 hu
   let p17:=fun hu=>k311 a3 hu
   let p18:=fun hu=>k540 hu p17 p13 p6 a0
   let p19:=nn (fun hu=>k87 p16 hu p18)
   k258 p14 p19
  have k662:c 5 ≠ 1 → c 15 ≠ 2 → c 14 = 2 → c 37 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k219 hu a2
   let p1:=nn (fun hu=>k602 hu p0)
   let p2:=fun hu=>k220 p1 hu
   let p3:=nn (fun hu=>k36 p2 hu a1)
   let p4:=fun hu=>k656 hu
   let p5:=fun hu=>k298 hu a3
   let p6:=nn (fun hu=>k604 p5 hu)
   let p7:=fun hu=>k153 hu p6
   let p8:=nn (fun hu=>k11 hu a0 p7)
   let p9:=fun hu=>k154 p8 hu
   let p10:=fun hu=>k653 hu
   let p11:=fun hu=>k530 hu p3
   let p12:=nn (fun hu=>k5 p10 hu p11)
   let p13:=fun hu=>k120 p12 hu
   let p14:=nn (fun hu=>k64 p9 p13 hu)
   let p15:=fun hu=>k294 hu p14
   let p16:=nn (fun hu=>k55 p4 hu p15)
   let p17:=nn (fun hu=>k331 p16 p9 a0 hu)
   let p18:=fun hu=>k259 p17 hu
   let p19:=fun hu=>k526 p3 hu p18 p8 p6
   let p20:=fun hu=>k148 p8 hu
   let p21:=fun hu=>k197 hu a3
   let p22:=fun hu=>k240 p3 hu
   let p23:=fun hu=>k551 hu a1 p22
   let p24:=nn (fun hu=>k379 hu p19 p20 p21 p18 p23)
   let p25:=nn (fun hu=>k381 hu p24 p19 p23)
   let p26:=fun hu=>k311 a3 hu
   let p27:=fun hu=>k135 hu a2
   let p28:=fun hu=>k567 hu p27 p23 p18 a1 p9 p20 p21
   let p29:=nn (fun hu=>k90 p28 p22 hu)
   let p30:=fun hu=>k319 hu p29
   let p31:=nn (fun hu=>k78 p26 hu p30)
   k246 p25 p31
  have k663:c 17 = 1 → c 45 ≠ 1 → c 15 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=nn (fun hu=>k78 a3 p0 hu)
   let p2:=fun hu=>k182 hu a0
   let p3:=fun hu=>k548 hu p2 a2
   let p4:=nn (fun hu=>k90 p3 a1 hu)
   k319 p1 p4
  have k664:c 41 = 1 → c 38 ≠ 0 → c 29 ≠ 0 → c 37 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 hu a3
   let p1:=fun hu=>k655 hu
   let p2:=fun hu=>k227 hu a0
   let p3:=nn (fun hu=>k32 p1 p2 hu)
   let p4:=fun hu=>k219 hu p3
   let p5:=nn (fun hu=>k602 hu p4)
   let p6:=fun hu=>k220 p5 hu
   let p7:=fun hu=>k302 hu a0
   let p8:=nn (fun hu=>k61 a2 p7 hu)
   let p9:=fun hu=>k287 hu p8
   let p10:=fun hu=>k305 hu a0
   let p11:=fun hu=>k471 hu p9 p10
   let p12:=fun hu=>k135 hu p3
   let p13:=fun hu=>k298 hu a3
   let p14:=nn (fun hu=>k604 p13 hu)
   let p15:=fun hu=>k174 hu p14
   let p16:=fun hu=>k153 hu p14
   let p17:=fun hu=>k311 a3 hu
   let p18:=fun hu=>k660 hu p6 p11 p12 a1 p15 p16 p17 p0
   let p19:=fun hu=>k661 hu p18 a0 a3
   let p20:=nn (fun hu=>k662 hu p19 p3 a3)
   let p21:=fun hu=>k146 p20 hu
   let p22:=nn (fun hu=>k22 p0 p21 hu)
   let p23:=nn (fun hu=>k36 p6 hu p19)
   let p24:=fun hu=>k240 p23 hu
   let p25:=fun hu=>k663 hu p24 p19 p17
   let p26:=fun hu=>k551 hu p19 p24
   let p27:=nn (fun hu=>k333 p22 hu p25 p26)
   let p28:=fun hu=>k212 p27 hu
   let p29:=fun hu=>k149 p20 hu
   let p30:=nn (fun hu=>k381 p25 p22 hu p26)
   let p31:=nn (fun hu=>k527 p14 p3 p30 hu)
   let p32:=fun hu=>k259 hu p31
   k43 p28 p29 p32
  have k665:c 42 = 2 → c 19 ≠ 0 → c 15 ≠ 2 → c 29 ≠ 0 → c 5 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k259 hu a0
   let p1:=nn (fun hu=>k43 a1 hu p0)
   let p2:=fun hu=>k149 hu p1
   let p3:=nn (fun hu=>k11 hu p2 a4)
   let p4:=fun hu=>k88 hu a0
   let p5:=fun hu=>k255 p1 hu
   let p6:=fun hu=>k154 p3 hu
   let p7:=fun hu=>k553 hu p5 a2 p6
   let p8:=fun hu=>k654 hu
   let p9:=fun hu=>k653 hu
   let p10:=fun hu=>k656 hu
   let p11:=nn (fun hu=>k55 p10 p5 hu)
   let p12:=fun hu=>k294 p11 hu
   let p13:=nn (fun hu=>k64 p6 hu p12)
   let p14:=fun hu=>k120 hu p13
   let p15:=nn (fun hu=>k5 p9 p14 hu)
   let p16:=nn (fun hu=>k556 p15 hu a2)
   let p17:=fun hu=>k161 hu p16
   let p18:=nn (fun hu=>k16 p8 p17 hu)
   let p19:=fun hu=>k168 p18 hu
   let p20:=nn (fun hu=>k90 p7 hu p19)
   let p21:=fun hu=>k189 hu p20
   let p22:=nn (fun hu=>k511 p3 p4 p0 p21 a4 hu)
   let p23:=fun hu=>k195 p22 hu
   let p24:=fun hu=>k318 hu p20
   let p25:=nn (fun hu=>k78 a5 p24 hu)
   let p26:=fun hu=>k247 hu p25
   let p27:=nn (fun hu=>k40 hu p23 p26)
   let p28:=fun hu=>k181 hu p27
   let p29:=fun hu=>k464 hu p21 p26
   let p30:=fun hu=>k465 p29 p26 hu a4 a1
   let p31:=fun hu=>k275 hu a0
   let p32:=nn (fun hu=>k48 hu p30 p31)
   let p33:=fun hu=>k215 hu p32
   let p34:=fun hu=>k400 p22 p33 hu
   k20 p28 p21 p34
  have k666:c 45 = 1 → c 30 ≠ 1 → c 27 ≠ 2 → c 19 ≠ 0 → c 15 ≠ 2 → c 38 ≠ 0 → c 10 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k240 hu a0
   let p1:=nn (fun hu=>k36 hu p0 a4)
   let p2:=fun hu=>k232 p1 hu
   let p3:=fun hu=>k654 hu
   let p4:=fun hu=>k167 hu a0
   let p5:=nn (fun hu=>k16 p3 p4 hu)
   let p6:=fun hu=>k162 p5 hu
   let p7:=nn (fun hu=>k38 p2 hu p6)
   let p8:=fun hu=>k243 p7 hu
   let p9:=fun hu=>k653 hu
   let p10:=fun hu=>k504 hu p8 p6 p9
   let p11:=fun hu=>k508 hu a5 p10
   k617 a1 a2 p8 p6 a7 p11 p9 a6 a3
  have k667:c 19 ≠ 0 → c 15 ≠ 2 → c 14 ≠ 2 → c 38 ≠ 0 → c 29 ≠ 0 → c 5 ≠ 2 → c 39 ≠ 0 → c 10 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k652 hu)
   let p1:=fun hu=>k665 hu a0 a1 a4 a5 a6
   let p2:=nn (fun hu=>k562 hu p0 a2 p1 a0)
   let p3:=fun hu=>k293 p2 hu
   let p4:=fun hu=>k56 p2 hu
   let p5:=fun hu=>k666 hu p3 p4 a0 a1 a3 a7 a8
   let p6:=fun hu=>k663 hu p5 a1 a6
   let p7:=fun hu=>k655 hu
   let p8:=nn (fun hu=>k32 p7 hu a2)
   let p9:=fun hu=>k227 p8 hu
   let p10:=fun hu=>k385 hu p9 p1 a2
   let p11:=fun hu=>k551 hu a1 p5
   let p12:=nn (fun hu=>k379 hu p10 a0 a7 p1 p11)
   k381 p6 p12 p10 p11
  have k668:c 45 = 1 → c 30 ≠ 1 → c 15 ≠ 2 → c 38 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k240 hu a0
   let p1:=nn (fun hu=>k36 hu p0 a2)
   let p2:=fun hu=>k232 p1 hu
   let p3:=fun hu=>k654 hu
   let p4:=fun hu=>k167 hu a0
   let p5:=nn (fun hu=>k16 p3 p4 hu)
   let p6:=fun hu=>k162 p5 hu
   let p7:=nn (fun hu=>k38 p2 hu p6)
   let p8:=fun hu=>k243 p7 hu
   let p9:=fun hu=>k653 hu
   let p10:=fun hu=>k504 hu p8 p6 p9
   let p11:=fun hu=>k508 hu a3 p10
   let p12:=nn (fun hu=>k17 hu p11 a4)
   let p13:=fun hu=>k175 p12 hu
   let p14:=fun hu=>k117 hu p7
   let p15:=nn (fun hu=>k5 p9 p14 hu)
   let p16:=fun hu=>k121 p15 hu
   k64 p13 a1 p16
  have k669:c 15 ≠ 2 → c 14 ≠ 2 → c 38 ≠ 0 → c 29 ≠ 0 → c 8 ≠ 2 → c 5 ≠ 2 → c 39 ≠ 0 → c 10 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k667 hu a0 a1 a2 a3 a5 a6 a7 a8)
   let p1:=fun hu=>k148 hu p0
   let p2:=nn (fun hu=>k11 p1 hu a5)
   let p3:=fun hu=>k146 p2 hu
   let p4:=nn (fun hu=>k22 a7 p3 hu)
   let p5:=fun hu=>k212 hu p0
   let p6:=fun hu=>k155 p2 hu
   let p7:=fun hu=>k668 hu p6 a0 a2 a4
   let p8:=fun hu=>k663 hu p7 a0 a6
   let p9:=fun hu=>k551 hu a0 p7
   k333 p4 p5 p8 p9
  have k670:c 14 ≠ 2 → c 38 ≠ 0 → c 37 ≠ 1 → c 29 ≠ 0 → c 8 ≠ 2 → c 5 ≠ 2 → c 39 ≠ 0 → c 10 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k669 hu a0 a1 a3 a4 a5 a6 a7 a2)
   let p1:=fun hu=>k658 p0 hu
   let p2:=fun hu=>k508 hu a1 p1
   let p3:=nn (fun hu=>k17 hu p2 a4)
   let p4:=fun hu=>k175 p3 hu
   let p5:=fun hu=>k236 p0 hu
   let p6:=nn (fun hu=>k603 hu p5)
   let p7:=fun hu=>k283 p6 hu
   let p8:=fun hu=>k234 p0 hu
   let p9:=fun hu=>k653 hu
   let p10:=fun hu=>k502 hu p2 p7 p8 p9
   let p11:=nn (fun hu=>k64 p4 hu p10)
   let p12:=fun hu=>k155 hu p11
   let p13:=nn (fun hu=>k11 hu p12 a5)
   let p14:=nn (fun hu=>k652 hu)
   let p15:=fun hu=>k537 hu p4 p2 p0
   let p16:=nn (fun hu=>k560 p14 hu p15 a0)
   let p17:=fun hu=>k142 p16 hu
   let p18:=fun hu=>k656 hu
   let p19:=nn (fun hu=>k55 p18 p15 hu)
   let p20:=fun hu=>k256 hu p19
   let p21:=fun hu=>k238 p0 hu
   let p22:=nn (fun hu=>k606 hu p21)
   let p23:=fun hu=>k186 hu p22
   let p24:=nn (fun hu=>k547 p0 a0 p20 hu a2 a6)
   let p25:=fun hu=>k25 hu p24
   k511 p13 p17 p20 p23 a5 p25
  have k671:c 37 ≠ 2 → c 37 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k73 hu a1 a0)
   let p1:=fun hu=>k260 hu p0
   let p2:=fun hu=>k611 hu p1 a0
   let p3:=fun hu=>k298 hu p0
   let p4:=nn (fun hu=>k604 p3 hu)
   let p5:=fun hu=>k153 hu p4
   let p6:=fun hu=>k657 hu p5 p1 a0 a2
   let p7:=fun hu=>k403 hu p2 p6
   let p8:=fun hu=>k174 hu p4
   let p9:=fun hu=>k311 p0 hu
   let p10:=fun hu=>k197 hu p0
   let p11:=nn (fun hu=>k670 hu p7 a1 p6 p8 p5 p9 p10)
   let p12:=fun hu=>k664 hu p7 p6 p0
   let p13:=nn (fun hu=>k84 a2 p12 hu)
   k228 p11 p13
  have k672:c 11 = 1 → c 39 ≠ 0 → c 29 ≠ 0 → c 37 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k655 hu
   let p1:=fun hu=>k207 a0 hu
   let p2:=nn (fun hu=>k61 a2 p1 hu)
   let p3:=fun hu=>k303 p2 hu
   let p4:=nn (fun hu=>k84 a4 hu p3)
   let p5:=fun hu=>k227 hu p4
   let p6:=nn (fun hu=>k32 p0 p5 hu)
   let p7:=fun hu=>k201 a0 hu
   let p8:=nn (fun hu=>k671 hu a3 a4)
   let p9:=fun hu=>k262 hu p8
   let p10:=nn (fun hu=>k46 hu p7 p9)
   let p11:=nn (fun hu=>k541 p10 a1 hu a3)
   k225 p6 p11
  have k673:c 15 ≠ 2 → c 16 ≠ 1 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k653 hu
   let p1:=fun hu=>k556 hu a1 a0
   let p2:=nn (fun hu=>k5 p0 hu p1)
   let p3:=fun hu=>k120 p2 hu
   k337 a2 p3 a0 p1
  have k674:c 15 = 2 → c 14 ≠ 2 → c 39 ≠ 0 → c 37 = 2 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k546 hu a0 a4 a2
   let p1:=nn (fun hu=>k618 a3 hu p0)
   let p2:=fun hu=>k199 hu a3
   let p3:=nn (fun hu=>k547 a0 a1 hu p2 a4 a2)
   k150 p1 p3
  have k675:c 39 ≠ 0 → c 38 ≠ 0 → c 29 ≠ 0 → c 37 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k671 hu a3 a4)
   let p1:=fun hu=>k300 hu p0
   let p2:=nn (fun hu=>k604 hu p1)
   let p3:=fun hu=>k203 hu p2
   let p4:=fun hu=>k672 hu a0 a2 a3 a4
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k208 p5 hu
   let p7:=nn (fun hu=>k61 a2 hu p6)
   let p8:=fun hu=>k302 p7 hu
   let p9:=nn (fun hu=>k84 a4 p8 hu)
   let p10:=fun hu=>k228 hu p9
   let p11:=fun hu=>k674 hu p10 a0 p0 a3
   let p12:=fun hu=>k172 hu p2
   let p13:=fun hu=>k211 p5 hu
   let p14:=nn (fun hu=>k76 a1 hu p13)
   let p15:=fun hu=>k179 hu p14
   let p16:=nn (fun hu=>k17 p12 p15 hu)
   let p17:=nn (fun hu=>k673 p11 hu p16)
   let p18:=fun hu=>k233 hu p17
   let p19:=nn (fun hu=>k36 hu p18 p11)
   let p20:=fun hu=>k239 p19 hu
   let p21:=fun hu=>k313 p0 hu
   let p22:=nn (fun hu=>k78 a0 hu p21)
   let p23:=fun hu=>k318 p22 hu
   let p24:=fun hu=>k654 hu
   let p25:=fun hu=>k161 hu p17
   let p26:=nn (fun hu=>k16 p24 p25 hu)
   let p27:=fun hu=>k168 p26 hu
   k90 p20 p23 p27
  have k676:c 14 = 1 → c 39 = 0 → c 29 ≠ 0 → c 28 = 0 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k172 hu a3
   let p1:=fun hu=>k314 a1 hu
   let p2:=fun hu=>k224 a0 hu
   let p3:=nn (fun hu=>k81 p1 p2 hu)
   let p4:=fun hu=>k79 a1 hu
   let p5:=fun hu=>k654 hu
   let p6:=nn (fun hu=>k507 p3 p4 hu p5)
   let p7:=fun hu=>k241 hu p6
   let p8:=fun hu=>k165 hu p3
   let p9:=nn (fun hu=>k16 p5 hu p8)
   let p10:=fun hu=>k161 p9 hu
   let p11:=fun hu=>k673 p7 p10 hu
   let p12:=nn (fun hu=>k17 p0 hu p11)
   let p13:=fun hu=>k203 hu a3
   let p14:=fun hu=>k227 a0 hu
   let p15:=nn (fun hu=>k84 a4 p14 hu)
   let p16:=fun hu=>k303 hu p15
   let p17:=nn (fun hu=>k61 a2 hu p16)
   let p18:=fun hu=>k207 hu p17
   let p19:=nn (fun hu=>k26 p13 p18 hu)
   let p20:=fun hu=>k211 p19 hu
   let p21:=fun hu=>k556 hu p10 p7
   k336 p12 p20 p7 p21
  have k677:c 38 ≠ 0 → c 29 ≠ 0 → c 37 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k655 hu
   let p1:=nn (fun hu=>k675 hu a0 a1 a2 a3)
   let p2:=nn (fun hu=>k671 hu a2 a3)
   let p3:=fun hu=>k300 hu p2
   let p4:=nn (fun hu=>k604 hu p3)
   let p5:=fun hu=>k676 hu p1 a1 p4 a3
   let p6:=nn (fun hu=>k32 p0 p5 hu)
   let p7:=fun hu=>k219 hu p6
   let p8:=nn (fun hu=>k602 hu p7)
   let p9:=fun hu=>k220 p8 hu
   let p10:=fun hu=>k228 p6 hu
   let p11:=nn (fun hu=>k84 a3 hu p10)
   let p12:=fun hu=>k302 hu p11
   let p13:=nn (fun hu=>k61 a1 p12 hu)
   let p14:=fun hu=>k203 hu p4
   let p15:=nn (fun hu=>k370 p13 p14 hu p3)
   let p16:=nn (fun hu=>k508 p15 a0 hu)
   let p17:=fun hu=>k658 hu p16
   let p18:=nn (fun hu=>k36 p9 hu p17)
   let p19:=fun hu=>k317 p1 hu
   let p20:=fun hu=>k654 hu
   let p21:=fun hu=>k314 p1 hu
   let p22:=fun hu=>k225 p6 hu
   let p23:=nn (fun hu=>k81 p21 hu p22)
   let p24:=fun hu=>k164 hu p23
   let p25:=nn (fun hu=>k16 p20 p24 hu)
   let p26:=fun hu=>k168 p25 hu
   let p27:=nn (fun hu=>k90 p19 hu p26)
   k240 p18 p27
  have k678:c 2 = 2 → c 45 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k654 hu
   let p1:=nn (fun hu=>k556 a0 hu a2)
   let p2:=fun hu=>k161 hu p1
   let p3:=nn (fun hu=>k16 p0 p2 hu)
   let p4:=fun hu=>k530 a0 hu
   let p5:=nn (fun hu=>k36 hu p4 a2)
   let p6:=fun hu=>k239 p5 hu
   let p7:=nn (fun hu=>k90 p6 a1 hu)
   k168 p3 p7
  have k679:c 29 ≠ 0 → c 37 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k677 hu a0 a1 a2)
   let p1:=fun hu=>k178 hu p0
   let p2:=fun hu=>k77 p0 hu
   let p3:=nn (fun hu=>k403 p0 hu a0)
   let p4:=fun hu=>k208 p3 hu
   let p5:=nn (fun hu=>k61 a0 hu p4)
   let p6:=fun hu=>k302 p5 hu
   let p7:=nn (fun hu=>k84 a2 p6 hu)
   let p8:=fun hu=>k228 hu p7
   let p9:=fun hu=>k655 hu
   let p10:=nn (fun hu=>k32 p9 hu p8)
   let p11:=nn (fun hu=>k671 hu a1 a2)
   let p12:=fun hu=>k300 hu p11
   let p13:=nn (fun hu=>k604 hu p12)
   let p14:=fun hu=>k676 p10 hu a0 p13 a2
   let p15:=fun hu=>k674 hu p8 p14 p11 a1
   let p16:=fun hu=>k313 p11 hu
   let p17:=nn (fun hu=>k78 p14 hu p16)
   let p18:=fun hu=>k318 p17 hu
   let p19:=fun hu=>k678 hu p18 p15
   let p20:=fun hu=>k336 hu p2 p15 p19
   let p21:=fun hu=>k653 hu
   let p22:=nn (fun hu=>k5 p21 hu p19)
   let p23:=fun hu=>k120 p22 hu
   let p24:=fun hu=>k337 hu p23 p15 p19
   k17 p1 p20 p24
  have k680:c 15 ≠ 2 → c 45 ≠ 1 → c 29 = 0 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k653 hu
   let p1:=fun hu=>k678 hu a1 a0
   let p2:=nn (fun hu=>k5 p0 hu p1)
   let p3:=fun hu=>k120 p2 hu
   k396 a0 a2 p3 a3 p1
  have k681:c 39 ≠ 0 → c 29 = 0 → c 37 = 2 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k313 a2 hu
   let p1:=nn (fun hu=>k78 a0 hu p0)
   let p2:=fun hu=>k318 p1 hu
   let p3:=fun hu=>k300 hu a2
   let p4:=nn (fun hu=>k604 hu p3)
   let p5:=fun hu=>k151 hu p4
   let p6:=nn (fun hu=>k680 hu p2 a1 p5)
   let p7:=fun hu=>k546 hu p6 a3 a0
   let p8:=nn (fun hu=>k618 a2 hu p7)
   let p9:=nn (fun hu=>k674 p6 hu a0 a2 a3)
   let p10:=nn (fun hu=>k533 p0 a0 p8 hu p9 p6)
   let p11:=fun hu=>k225 p9 hu
   let p12:=fun hu=>k541 hu a0 p11 a3
   let p13:=fun hu=>k262 hu a2
   let p14:=nn (fun hu=>k46 p12 hu p13)
   k201 p10 p14
  have k682:c 14 = 2 → c 37 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k228 a0 hu
   let p1:=nn (fun hu=>k84 a2 hu p0)
   let p2:=nn (fun hu=>k679 hu a1 a2)
   let p3:=fun hu=>k63 p2 hu
   let p4:=fun hu=>k305 hu p1
   let p5:=fun hu=>k62 p2 hu
   let p6:=nn (fun hu=>k348 p3 p4 p5 hu)
   let p7:=fun hu=>k109 p6 hu
   let p8:=fun hu=>k34 hu a0
   let p9:=nn (fun hu=>k506 p1 p7 hu p8)
   let p10:=fun hu=>k143 p9 hu
   let p11:=fun hu=>k112 p6 hu
   let p12:=nn (fun hu=>k87 hu p10 p11)
   let p13:=fun hu=>k106 p6 hu
   let p14:=nn (fun hu=>k605 hu p13)
   let p15:=fun hu=>k269 hu p14
   let p16:=nn (fun hu=>k671 hu a1 a2)
   let p17:=nn (fun hu=>k681 hu p2 p16 a1)
   let p18:=fun hu=>k317 p17 hu
   let p19:=fun hu=>k199 hu p16
   let p20:=fun hu=>k80 p17 hu
   let p21:=fun hu=>k257 hu p12
   let p22:=nn (fun hu=>k496 hu p18 p19 p20 p15 p11 p21)
   let p23:=nn (fun hu=>k596 p12 p15 hu p22)
   let p24:=fun hu=>k135 hu a0
   let p25:=fun hu=>k137 p9 hu
   let p26:=fun hu=>k636 hu p24 p25
   let p27:=nn (fun hu=>k43 p21 hu p26)
   k149 p23 p27
  have k683:c 37 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k679 hu a0 a1)
   let p1:=nn (fun hu=>k671 hu a0 a1)
   let p2:=nn (fun hu=>k681 hu p0 p1 a0)
   let p3:=fun hu=>k314 p2 hu
   let p4:=fun hu=>k655 hu
   let p5:=fun hu=>k682 hu a0 a1
   let p6:=nn (fun hu=>k32 p4 hu p5)
   let p7:=fun hu=>k224 p6 hu
   let p8:=nn (fun hu=>k81 p3 p7 hu)
   let p9:=fun hu=>k79 p2 hu
   let p10:=fun hu=>k654 hu
   let p11:=nn (fun hu=>k507 p8 p9 hu p10)
   let p12:=fun hu=>k241 hu p11
   let p13:=fun hu=>k165 hu p8
   let p14:=nn (fun hu=>k16 p10 hu p13)
   let p15:=fun hu=>k161 p14 hu
   let p16:=fun hu=>k556 hu p15 p12
   let p17:=nn (fun hu=>k608 p16 p0 hu p12)
   k673 p12 p15 p17
  have k684:c 14 = 1 → c 39 = 0 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k683 hu a2)
   let p1:=fun hu=>k75 p0 hu
   let p2:=fun hu=>k224 a0 hu
   let p3:=nn (fun hu=>k343 a1 p1 p2 hu)
   let p4:=fun hu=>k227 a0 hu
   let p5:=fun hu=>k314 a1 hu
   let p6:=nn (fun hu=>k81 p5 p2 hu)
   let p7:=fun hu=>k79 a1 hu
   let p8:=fun hu=>k654 hu
   let p9:=nn (fun hu=>k507 p6 p7 hu p8)
   let p10:=fun hu=>k241 hu p9
   let p11:=fun hu=>k165 hu p6
   let p12:=nn (fun hu=>k16 p8 hu p11)
   let p13:=fun hu=>k161 p12 hu
   let p14:=fun hu=>k673 p10 p13 hu
   let p15:=fun hu=>k556 hu p13 p10
   let p16:=nn (fun hu=>k366 p3 hu p4 p1 p14 p10 p15)
   let p17:=fun hu=>k608 p15 hu p14 p10
   let p18:=nn (fun hu=>k84 a2 p4 hu)
   let p19:=fun hu=>k303 hu p18
   let p20:=nn (fun hu=>k61 p17 hu p19)
   k207 p16 p20
  have k685:c 29 ≠ 0 → c 15 = 2 → c 9 ≠ 1 → c 16 ≠ 2 → c 29 ≠ 1 → c 4 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k653 hu
   let p1:=nn (fun hu=>k61 a0 a4 hu)
   let p2:=fun hu=>k208 hu p1
   let p3:=fun hu=>k403 hu p2 a0
   let p4:=fun hu=>k658 a1 hu
   let p5:=fun hu=>k508 hu p3 p4
   let p6:=nn (fun hu=>k620 p5 hu a0 p2)
   let p7:=fun hu=>k174 hu p6
   let p8:=nn (fun hu=>k17 hu p5 p7)
   let p9:=fun hu=>k125 hu p8
   let p10:=nn (fun hu=>k6 p9 hu p4)
   let p11:=fun hu=>k114 hu p10
   let p12:=fun hu=>k175 p8 hu
   let p13:=fun hu=>k537 hu p12 p5 a1
   let p14:=fun hu=>k636 hu a5 p13
   let p15:=fun hu=>k153 hu p6
   let p16:=fun hu=>k655 hu
   let p17:=fun hu=>k512 a2 p14 a5 hu p15 a6 p16 a0
   let p18:=fun hu=>k583 p1 p17 hu
   k5 p0 p11 p18
  have k686:c 39 = 0 → c 41 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k655 hu
   let p1:=fun hu=>k684 hu a0 a1
   let p2:=nn (fun hu=>k32 p0 p1 hu)
   let p3:=fun hu=>k219 hu p2
   let p4:=nn (fun hu=>k602 hu p3)
   let p5:=fun hu=>k220 p4 hu
   let p6:=fun hu=>k317 a0 hu
   let p7:=fun hu=>k654 hu
   let p8:=fun hu=>k314 a0 hu
   let p9:=fun hu=>k225 p2 hu
   let p10:=nn (fun hu=>k81 p8 hu p9)
   let p11:=fun hu=>k164 hu p10
   let p12:=nn (fun hu=>k16 p7 p11 hu)
   let p13:=fun hu=>k168 p12 hu
   let p14:=nn (fun hu=>k90 p6 hu p13)
   let p15:=fun hu=>k240 hu p14
   let p16:=nn (fun hu=>k36 p5 p15 hu)
   let p17:=fun hu=>k189 hu p14
   let p18:=fun hu=>k162 p12 hu
   let p19:=fun hu=>k228 p2 hu
   let p20:=nn (fun hu=>k84 a1 hu p19)
   let p21:=fun hu=>k302 hu p20
   let p22:=fun hu=>k135 hu p2
   let p23:=nn (fun hu=>k683 hu a1)
   let p24:=fun hu=>k198 hu p23
   let p25:=nn (fun hu=>k685 hu p16 p17 p18 p21 p22 p24)
   let p26:=fun hu=>k63 p25 hu
   let p27:=fun hu=>k305 hu p20
   let p28:=nn (fun hu=>k348 p26 p27 p21 hu)
   let p29:=fun hu=>k112 p28 hu
   let p30:=fun hu=>k109 p28 hu
   let p31:=nn (fun hu=>k506 p20 p30 hu p0)
   let p32:=fun hu=>k143 p31 hu
   let p33:=nn (fun hu=>k87 hu p32 p29)
   let p34:=fun hu=>k257 hu p33
   let p35:=fun hu=>k80 a0 hu
   let p36:=fun hu=>k137 p31 hu
   let p37:=fun hu=>k636 hu p22 p36
   let p38:=nn (fun hu=>k43 p34 hu p37)
   let p39:=fun hu=>k149 hu p38
   let p40:=fun hu=>k273 hu p33
   let p41:=fun hu=>k106 p28 hu
   let p42:=nn (fun hu=>k605 hu p41)
   let p43:=fun hu=>k269 hu p42
   let p44:=nn (fun hu=>k48 p40 p43 hu)
   let p45:=fun hu=>k217 hu p44
   let p46:=fun hu=>k497 hu p39 p45 p34
   let p47:=nn (fun hu=>k628 p28 p34 p35 hu p46 p6)
   let p48:=fun hu=>k147 hu p47
   let p49:=fun hu=>k621 p26 p20 p0 p29 hu p48
   k11 p49 p39 p48
  have k687:c 29 = 0 → c 14 = 2 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k63 a0 hu
   let p1:=fun hu=>k228 a1 hu
   let p2:=nn (fun hu=>k84 a2 hu p1)
   let p3:=fun hu=>k34 hu a1
   let p4:=fun hu=>k305 hu p2
   let p5:=fun hu=>k62 a0 hu
   let p6:=nn (fun hu=>k348 p0 p4 p5 hu)
   let p7:=fun hu=>k112 p6 hu
   let p8:=fun hu=>k686 hu a2
   let p9:=nn (fun hu=>k682 a1 hu a2)
   let p10:=fun hu=>k312 p9 hu
   let p11:=nn (fun hu=>k78 p8 p10 hu)
   let p12:=nn (fun hu=>k462 a0 hu)
   let p13:=fun hu=>k289 p12 hu
   let p14:=nn (fun hu=>k506 p2 p13 hu p3)
   let p15:=fun hu=>k143 p14 hu
   let p16:=nn (fun hu=>k87 hu p15 p7)
   let p17:=fun hu=>k273 hu p16
   let p18:=fun hu=>k106 p6 hu
   let p19:=nn (fun hu=>k605 hu p18)
   let p20:=fun hu=>k269 hu p19
   let p21:=nn (fun hu=>k48 p17 p20 hu)
   let p22:=fun hu=>k217 hu p21
   let p23:=fun hu=>k35 hu a1
   let p24:=fun hu=>k257 hu p16
   let p25:=fun hu=>k485 hu p11 p22 a2 p0 p23 p24
   let p26:=fun hu=>k621 p0 p2 p3 p7 hu p25
   let p27:=fun hu=>k135 hu a1
   let p28:=fun hu=>k137 p14 hu
   let p29:=fun hu=>k636 hu p27 p28
   let p30:=nn (fun hu=>k43 p24 hu p29)
   let p31:=fun hu=>k149 hu p30
   k11 p26 p31 p25
  have k688:c 15 = 2 → c 29 ≠ 0 → c 29 ≠ 1 → c 4 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k234 a0 hu
   let p1:=nn (fun hu=>k685 a1 a0 hu p0 a2 a3 a4)
   let p2:=fun hu=>k238 a0 hu
   let p3:=nn (fun hu=>k606 hu p2)
   k186 p1 p3
  have k689:c 14 = 2 → c 41 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k219 hu a0
   let p1:=nn (fun hu=>k602 hu p0)
   let p2:=fun hu=>k220 p1 hu
   let p3:=fun hu=>k687 hu a0 a1
   let p4:=fun hu=>k228 a0 hu
   let p5:=nn (fun hu=>k84 a1 hu p4)
   let p6:=fun hu=>k302 hu p5
   let p7:=nn (fun hu=>k61 p3 p6 hu)
   let p8:=fun hu=>k287 hu p7
   let p9:=fun hu=>k305 hu p5
   let p10:=fun hu=>k471 hu p8 p9
   let p11:=fun hu=>k135 hu a0
   let p12:=fun hu=>k208 hu p7
   let p13:=fun hu=>k403 hu p12 p3
   let p14:=nn (fun hu=>k682 a0 hu a1)
   let p15:=fun hu=>k198 hu p14
   let p16:=fun hu=>k688 hu p3 p6 p11 p15
   let p17:=nn (fun hu=>k36 p2 hu p16)
   let p18:=fun hu=>k233 p17 hu
   let p19:=fun hu=>k673 p16 p18 hu
   let p20:=fun hu=>k240 p17 hu
   let p21:=fun hu=>k686 hu a1
   let p22:=fun hu=>k663 hu p20 p16 p21
   let p23:=fun hu=>k312 p14 hu
   let p24:=nn (fun hu=>k78 p21 p23 hu)
   let p25:=fun hu=>k247 hu p24
   let p26:=nn (fun hu=>k40 hu p22 p25)
   let p27:=fun hu=>k194 hu p26
   let p28:=nn (fun hu=>k22 p27 p15 hu)
   let p29:=fun hu=>k147 hu p28
   let p30:=fun hu=>k660 hu p2 p10 p11 p13 p19 p29 p21 p27
   let p31:=nn (fun hu=>k7 hu p30 p11)
   let p32:=fun hu=>k142 p31 hu
   let p33:=fun hu=>k551 hu p16 p20
   let p34:=nn (fun hu=>k381 p22 p28 hu p33)
   let p35:=fun hu=>k274 p34 hu
   let p36:=nn (fun hu=>k333 p28 hu p22 p33)
   let p37:=fun hu=>k212 p36 hu
   let p38:=fun hu=>k665 hu p37 p16 p3 p29 p21
   k87 p32 p35 p38
  have k690:c 41 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k683 hu a0)
   let p1:=fun hu=>k261 hu p0
   let p2:=fun hu=>k655 hu
   let p3:=fun hu=>k689 hu a0
   let p4:=nn (fun hu=>k32 p2 hu p3)
   let p5:=fun hu=>k227 p4 hu
   let p6:=nn (fun hu=>k84 a0 p5 hu)
   let p7:=fun hu=>k268 hu p6
   let p8:=nn (fun hu=>k46 hu p1 p7)
   let p9:=fun hu=>k224 p4 hu
   let p10:=fun hu=>k686 hu a0
   let p11:=fun hu=>k312 p0 hu
   let p12:=nn (fun hu=>k78 p10 p11 hu)
   let p13:=fun hu=>k316 p12 hu
   let p14:=nn (fun hu=>k81 hu p9 p13)
   k263 p8 p14
  have k691:c 41 = 1 → False :=fun a0=>
   let p0:=fun hu=>k85 hu a0
   k690 p0
  have k692:c 20 = 0 → False :=fun a0=>
   let p0:=fun hu=>k266 a0 hu
   k690 p0
  have k693:c 29 = 0 → False :=fun a0=>
   let p0:=fun hu=>k301 a0 hu
   k690 p0
  have k694:c 32 = 0 → False :=fun a0=>
   let p0:=fun hu=>k304 a0 hu
   k690 p0
  have k695:c 21 = 1 → c 19 ≠ 0 → c 5 ≠ 2 → c 15 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k691 hu
   let p1:=nn (fun hu=>k385 a0 p0 hu a4)
   let p2:=fun hu=>k693 hu
   let p3:=nn (fun hu=>k665 p1 a1 a3 p2 a2 hu)
   let p4:=fun hu=>k80 p3 hu
   let p5:=fun hu=>k311 hu p3
   let p6:=fun hu=>k614 a0 hu p4 p5
   let p7:=nn (fun hu=>k11 p6 hu a2)
   let p8:=fun hu=>k259 hu p1
   let p9:=nn (fun hu=>k43 a1 hu p8)
   k149 p7 p9
  have k696:c 42 = 2 → c 19 ≠ 0 → c 5 ≠ 2 → c 15 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k693 hu
   let p1:=nn (fun hu=>k665 a0 a1 a3 p0 a2 hu)
   let p2:=fun hu=>k655 hu
   let p3:=nn (fun hu=>k32 p2 hu a4)
   let p4:=fun hu=>k224 p3 hu
   let p5:=fun hu=>k692 hu
   let p6:=nn (fun hu=>k343 p1 hu p4 p5)
   let p7:=fun hu=>k259 hu a0
   let p8:=nn (fun hu=>k43 a1 hu p7)
   let p9:=fun hu=>k149 hu p8
   let p10:=nn (fun hu=>k11 hu p9 a2)
   let p11:=fun hu=>k145 p10 hu
   k618 p6 a2 p11
  have k697:c 37 = 2 → c 11 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k300 hu a0
   let p1:=nn (fun hu=>k604 hu p0)
   let p2:=fun hu=>k203 hu p1
   let p3:=fun hu=>k692 hu
   let p4:=fun hu=>k262 hu a0
   let p5:=nn (fun hu=>k46 p3 hu p4)
   let p6:=fun hu=>k201 hu p5
   k26 p2 p6 a1
  have k698:c 28 ≠ 2 → c 30 ≠ 1 → c 42 ≠ 2 → c 21 ≠ 1 → c 19 ≠ 0 → c 39 ≠ 0 → c 11 ≠ 2 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k693 hu
   let p1:=fun hu=>k403 hu a6 p0
   let p2:=nn (fun hu=>k620 hu a0 p0 a6)
   let p3:=fun hu=>k19 p2 hu
   let p4:=fun hu=>k668 hu a1 a7 p1 p3
   let p5:=fun hu=>k663 hu p4 a7 a5
   let p6:=nn (fun hu=>k604 hu a0)
   let p7:=fun hu=>k298 p6 hu
   let p8:=fun hu=>k697 hu a6
   let p9:=nn (fun hu=>k73 p7 hu p8)
   let p10:=fun hu=>k312 p9 hu
   let p11:=nn (fun hu=>k78 a5 p10 hu)
   let p12:=fun hu=>k247 hu p11
   let p13:=nn (fun hu=>k40 hu p5 p12)
   let p14:=fun hu=>k194 hu p13
   let p15:=fun hu=>k551 hu a7 p4
   let p16:=nn (fun hu=>k379 hu a3 a4 p14 a2 p15)
   k381 p5 p16 a3 p15
  have k699:c 19 ≠ 0 → c 5 ≠ 2 → c 11 ≠ 2 → c 15 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k697 hu a2
   let p1:=fun hu=>k655 hu
   let p2:=nn (fun hu=>k32 p1 hu a4)
   let p3:=fun hu=>k224 p2 hu
   let p4:=fun hu=>k692 hu
   let p5:=fun hu=>k343 hu p0 p3 p4
   let p6:=fun hu=>k695 hu a0 a1 a3 a4
   let p7:=nn (fun hu=>k652 hu)
   let p8:=fun hu=>k696 hu a0 a1 a3 a4
   let p9:=nn (fun hu=>k562 hu p7 a4 p8 a0)
   let p10:=fun hu=>k293 p9 hu
   let p11:=fun hu=>k693 hu
   let p12:=fun hu=>k403 hu a2 p11
   let p13:=nn (fun hu=>k698 hu p10 p8 p6 a0 p5 a2 a3)
   let p14:=fun hu=>k174 hu p13
   let p15:=fun hu=>k668 hu p10 a3 p12 p14
   let p16:=fun hu=>k663 hu p15 a3 p5
   let p17:=fun hu=>k551 hu a3 p15
   let p18:=nn (fun hu=>k384 p6 p16 a0 hu p8 p17)
   let p19:=fun hu=>k197 p18 hu
   let p20:=nn (fun hu=>k73 p19 hu p0)
   let p21:=fun hu=>k312 p20 hu
   let p22:=fun hu=>k194 p18 hu
   let p23:=nn (fun hu=>k40 p22 p16 hu)
   let p24:=fun hu=>k247 p23 hu
   k78 p5 p21 p24
  have k700:c 5 ≠ 2 → c 10 ≠ 1 → c 29 = 2 → c 15 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k208 hu a2
   let p1:=fun hu=>k697 hu p0
   let p2:=fun hu=>k655 hu
   let p3:=nn (fun hu=>k32 p2 hu a4)
   let p4:=fun hu=>k224 p3 hu
   let p5:=fun hu=>k692 hu
   let p6:=fun hu=>k343 hu p1 p4 p5
   let p7:=nn (fun hu=>k699 hu a0 p0 a3 a4)
   let p8:=fun hu=>k212 hu p7
   let p9:=fun hu=>k653 hu
   let p10:=fun hu=>k148 hu p7
   let p11:=fun hu=>k583 a2 p10 hu
   let p12:=nn (fun hu=>k5 p9 hu p11)
   let p13:=fun hu=>k120 p12 hu
   let p14:=fun hu=>k63 hu a2
   let p15:=fun hu=>k403 hu p0 p14
   let p16:=fun hu=>k337 hu p13 a3 p11
   let p17:=fun hu=>k668 hu p13 a3 p15 p16
   let p18:=fun hu=>k663 hu p17 a3 p6
   let p19:=fun hu=>k551 hu a3 p17
   let p20:=fun hu=>k333 hu p8 p18 p19
   let p21:=nn (fun hu=>k22 hu a1 p20)
   let p22:=fun hu=>k197 p21 hu
   let p23:=nn (fun hu=>k73 p22 hu p1)
   let p24:=fun hu=>k312 p23 hu
   let p25:=fun hu=>k194 p21 hu
   let p26:=nn (fun hu=>k40 p25 p18 hu)
   let p27:=fun hu=>k247 p26 hu
   k78 p6 p24 p27
  have k701:c 10 ≠ 1 → c 29 = 2 → c 15 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k700 hu a0 a1 a2 a3)
   let p1:=fun hu=>k147 p0 hu
   let p2:=nn (fun hu=>k22 hu a0 p1)
   let p3:=fun hu=>k194 p2 hu
   let p4:=nn (fun hu=>k613 hu p0 a1)
   let p5:=fun hu=>k65 p4 hu
   let p6:=fun hu=>k208 hu a1
   let p7:=fun hu=>k63 hu a1
   let p8:=fun hu=>k403 hu p6 p7
   let p9:=fun hu=>k153 p0 hu
   let p10:=nn (fun hu=>k620 hu p9 p7 p6)
   let p11:=fun hu=>k19 p10 hu
   let p12:=fun hu=>k668 hu p5 a2 p8 p11
   let p13:=fun hu=>k697 hu p6
   let p14:=fun hu=>k655 hu
   let p15:=nn (fun hu=>k32 p14 hu a3)
   let p16:=fun hu=>k224 p15 hu
   let p17:=fun hu=>k692 hu
   let p18:=fun hu=>k343 hu p13 p16 p17
   let p19:=fun hu=>k663 hu p12 a2 p18
   let p20:=nn (fun hu=>k40 p3 p19 hu)
   let p21:=fun hu=>k197 p2 hu
   let p22:=nn (fun hu=>k73 p21 hu p13)
   let p23:=fun hu=>k312 p22 hu
   let p24:=nn (fun hu=>k78 p18 p23 hu)
   k247 p20 p24
  have k702:c 29 = 2 → c 15 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k208 hu a0
   let p1:=fun hu=>k63 hu a0
   let p2:=fun hu=>k403 hu p0 p1
   let p3:=nn (fun hu=>k701 hu a0 a1 a2)
   let p4:=fun hu=>k198 p3 hu
   let p5:=fun hu=>k697 hu p0
   let p6:=nn (fun hu=>k73 hu p4 p5)
   let p7:=fun hu=>k298 hu p6
   let p8:=nn (fun hu=>k604 p7 hu)
   let p9:=fun hu=>k174 hu p8
   let p10:=fun hu=>k153 hu p8
   let p11:=fun hu=>k655 hu
   let p12:=nn (fun hu=>k32 p11 hu a2)
   let p13:=fun hu=>k224 p12 hu
   let p14:=fun hu=>k692 hu
   let p15:=fun hu=>k343 hu p5 p13 p14
   let p16:=fun hu=>k23 hu p3
   k670 a2 p2 p4 p1 p9 p10 p15 p16
  have k703:c 37 ≠ 2 → c 39 ≠ 0 → c 15 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k693 hu
   let p1:=fun hu=>k702 hu a2 a3
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k207 hu p2
   let p4:=fun hu=>k692 hu
   let p5:=fun hu=>k611 hu p4 a0
   let p6:=nn (fun hu=>k26 hu p3 p5)
   let p7:=fun hu=>k203 p6 hu
   let p8:=nn (fun hu=>k604 p7 hu)
   let p9:=fun hu=>k153 hu p8
   let p10:=nn (fun hu=>k699 hu p9 p5 a2 a3)
   let p11:=fun hu=>k148 hu p10
   let p12:=nn (fun hu=>k11 p11 hu p9)
   let p13:=fun hu=>k146 p12 hu
   let p14:=fun hu=>k212 hu p10
   let p15:=fun hu=>k155 p12 hu
   let p16:=fun hu=>k209 p6 hu
   let p17:=fun hu=>k174 hu p8
   let p18:=fun hu=>k668 hu p15 a2 p16 p17
   let p19:=fun hu=>k663 hu p18 a2 a1
   let p20:=fun hu=>k551 hu a2 p18
   let p21:=fun hu=>k333 hu p14 p19 p20
   let p22:=nn (fun hu=>k22 hu p13 p21)
   let p23:=fun hu=>k197 p22 hu
   let p24:=nn (fun hu=>k73 p23 hu a0)
   let p25:=fun hu=>k312 p24 hu
   let p26:=fun hu=>k194 p22 hu
   let p27:=nn (fun hu=>k40 p26 p19 hu)
   let p28:=fun hu=>k247 p27 hu
   k78 a1 p25 p28
  have k704:c 39 ≠ 0 → c 15 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k703 hu a0 a1 a2)
   let p1:=fun hu=>k300 hu p0
   let p2:=nn (fun hu=>k604 hu p1)
   let p3:=fun hu=>k172 hu p2
   let p4:=nn (fun hu=>k697 p0 hu)
   let p5:=fun hu=>k211 p4 hu
   let p6:=fun hu=>k313 p0 hu
   let p7:=nn (fun hu=>k78 a0 hu p6)
   let p8:=fun hu=>k318 p7 hu
   let p9:=fun hu=>k678 hu p8 a1
   let p10:=fun hu=>k336 hu p5 a1 p9
   let p11:=fun hu=>k653 hu
   let p12:=nn (fun hu=>k5 p11 hu p9)
   let p13:=fun hu=>k120 p12 hu
   let p14:=fun hu=>k337 hu p13 a1 p9
   k17 p3 p10 p14
  have k705:c 15 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k704 hu a0 a1)
   let p1:=fun hu=>k655 hu
   let p2:=nn (fun hu=>k32 p1 hu a1)
   let p3:=fun hu=>k224 p2 hu
   let p4:=fun hu=>k692 hu
   let p5:=nn (fun hu=>k343 p0 hu p3 p4)
   let p6:=nn (fun hu=>k697 p5 hu)
   let p7:=fun hu=>k205 p6 hu
   let p8:=nn (fun hu=>k604 hu p7)
   let p9:=fun hu=>k172 hu p8
   let p10:=fun hu=>k654 hu
   let p11:=fun hu=>k314 p0 hu
   let p12:=nn (fun hu=>k81 p11 p3 hu)
   let p13:=fun hu=>k165 hu p12
   let p14:=nn (fun hu=>k16 p10 hu p13)
   let p15:=fun hu=>k161 p14 hu
   let p16:=fun hu=>k673 a0 p15 hu
   let p17:=nn (fun hu=>k17 p9 hu p16)
   let p18:=fun hu=>k211 p6 hu
   let p19:=fun hu=>k556 hu p15 a0
   k336 p17 p18 a0 p19
  have k706:c 39 = 0 → c 14 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k692 hu
   let p1:=fun hu=>k79 a0 hu
   let p2:=nn (fun hu=>k705 hu a1)
   let p3:=fun hu=>k241 p2 hu
   let p4:=fun hu=>k654 hu
   let p5:=fun hu=>k507 hu p1 p3 p4
   let p6:=nn (fun hu=>k528 a0 p0 hu p5)
   let p7:=fun hu=>k655 hu
   let p8:=nn (fun hu=>k32 p7 hu a1)
   let p9:=fun hu=>k224 p8 hu
   let p10:=nn (fun hu=>k343 a0 hu p9 p0)
   k75 p6 p10
  have k707:c 11 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k693 hu
   let p1:=fun hu=>k403 hu a0 p0
   let p2:=nn (fun hu=>k705 hu a1)
   let p3:=fun hu=>k658 p2 hu
   let p4:=fun hu=>k508 hu p1 p3
   let p5:=nn (fun hu=>k620 p4 hu p0 a0)
   let p6:=fun hu=>k174 hu p5
   let p7:=nn (fun hu=>k17 hu p4 p6)
   let p8:=fun hu=>k175 p7 hu
   let p9:=fun hu=>k537 hu p8 p4 p2
   let p10:=nn (fun hu=>k652 hu)
   let p11:=fun hu=>k706 hu a1
   let p12:=fun hu=>k656 hu
   let p13:=nn (fun hu=>k55 p12 p9 hu)
   let p14:=fun hu=>k256 hu p13
   let p15:=fun hu=>k236 p2 hu
   let p16:=nn (fun hu=>k603 hu p15)
   let p17:=fun hu=>k283 p16 hu
   let p18:=fun hu=>k234 p2 hu
   let p19:=fun hu=>k653 hu
   let p20:=fun hu=>k502 hu p4 p17 p18 p19
   let p21:=nn (fun hu=>k64 p8 hu p20)
   let p22:=fun hu=>k155 hu p21
   let p23:=fun hu=>k153 hu p5
   let p24:=nn (fun hu=>k11 hu p22 p23)
   let p25:=fun hu=>k540 hu p11 p14 p24 p2
   let p26:=fun hu=>k148 p24 hu
   k562 p9 p10 a1 p25 p26
  have k708:c 14 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k705 hu a0)
   let p1:=fun hu=>k706 hu a0
   let p2:=nn (fun hu=>k707 hu a0)
   let p3:=fun hu=>k692 hu
   let p4:=nn (fun hu=>k611 p2 p3 hu)
   let p5:=nn (fun hu=>k674 p0 a0 p1 p4 hu)
   k75 p5 p4
  have k709:c 4 = 2 → False :=fun a0=>
   let p0:=fun hu=>k135 a0 hu
   k708 p0
  have k710:c 13 = 2 → False :=fun a0=>
   let p0:=fun hu=>k221 a0 hu
   let p1:=fun hu=>k219 a0 hu
   k705 p0 p1
  have k711:c 40 = 2 → False :=fun a0=>
   let p0:=fun hu=>k225 hu a0
   k708 p0
  have k712:c 15 = 0 → False :=fun a0=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k602 p0 hu)
   k710 p1
  have k713:c 15 = 2 → c 37 = 2 → c 39 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k313 a1 hu
   let p1:=fun hu=>k75 hu a1
   let p2:=fun hu=>k546 hu a0 p1 a2
   let p3:=nn (fun hu=>k618 a1 hu p2)
   let p4:=nn (fun hu=>k697 a1 hu)
   let p5:=fun hu=>k28 hu p4
   let p6:=nn (fun hu=>k674 a0 hu a2 a1 p1)
   k533 p0 a2 p3 p5 p6 a0
  have k714:c 37 = 2 → c 39 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k300 hu a0
   let p1:=nn (fun hu=>k604 hu p0)
   let p2:=fun hu=>k172 hu p1
   let p3:=fun hu=>k713 hu a0 a1
   let p4:=fun hu=>k712 hu
   let p5:=nn (fun hu=>k36 p4 hu p3)
   let p6:=fun hu=>k233 p5 hu
   let p7:=fun hu=>k673 p3 p6 hu
   let p8:=nn (fun hu=>k17 p2 hu p7)
   let p9:=nn (fun hu=>k697 a0 hu)
   let p10:=fun hu=>k211 p9 hu
   let p11:=fun hu=>k530 hu p5
   k336 p8 p10 p3 p11
  have k715:c 37 = 0 → c 15 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k197 hu a0
   let p1:=nn (fun hu=>k705 a1 hu)
   let p2:=nn (fun hu=>k662 hu a1 p1 a0)
   let p3:=fun hu=>k146 p2 hu
   let p4:=nn (fun hu=>k22 p0 p3 hu)
   let p5:=fun hu=>k712 hu
   let p6:=nn (fun hu=>k36 p5 hu a1)
   let p7:=fun hu=>k240 p6 hu
   let p8:=fun hu=>k663 hu p7 a1 a2
   let p9:=fun hu=>k551 hu a1 p7
   let p10:=nn (fun hu=>k333 p4 hu p8 p9)
   let p11:=fun hu=>k298 hu a0
   let p12:=nn (fun hu=>k604 p11 hu)
   let p13:=nn (fun hu=>k381 p8 p4 hu p9)
   let p14:=nn (fun hu=>k527 p12 p1 p13 hu)
   let p15:=fun hu=>k693 hu
   let p16:=fun hu=>k153 hu p12
   let p17:=nn (fun hu=>k665 p14 hu a1 p15 p16 a2)
   k212 p10 p17
  have k716:c 15 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k712 hu
   let p1:=nn (fun hu=>k36 p0 hu a0)
   let p2:=fun hu=>k240 p1 hu
   let p3:=fun hu=>k663 hu p2 a0 a1
   let p4:=fun hu=>k715 hu a0 a1
   let p5:=fun hu=>k714 hu a1
   let p6:=nn (fun hu=>k73 p4 hu p5)
   let p7:=fun hu=>k312 p6 hu
   let p8:=nn (fun hu=>k78 a1 p7 hu)
   let p9:=fun hu=>k247 hu p8
   let p10:=nn (fun hu=>k40 hu p3 p9)
   let p11:=fun hu=>k194 hu p10
   let p12:=fun hu=>k198 hu p6
   let p13:=nn (fun hu=>k22 p11 p12 hu)
   let p14:=fun hu=>k551 hu a0 p2
   let p15:=nn (fun hu=>k381 p3 p13 hu p14)
   let p16:=fun hu=>k274 p15 hu
   let p17:=nn (fun hu=>k333 p13 hu p3 p14)
   let p18:=fun hu=>k212 p17 hu
   let p19:=fun hu=>k693 hu
   let p20:=fun hu=>k147 hu p13
   let p21:=fun hu=>k665 hu p18 a0 p19 p20 a1
   let p22:=nn (fun hu=>k87 hu p16 p21)
   let p23:=fun hu=>k142 hu p22
   let p24:=fun hu=>k269 p15 hu
   let p25:=nn (fun hu=>k605 p24 hu)
   let p26:=fun hu=>k106 hu p25
   let p27:=fun hu=>k709 hu
   let p28:=fun hu=>k692 hu
   let p29:=fun hu=>k611 hu p28 p5
   let p30:=fun hu=>k403 hu p29 p19
   let p31:=fun hu=>k233 p1 hu
   let p32:=fun hu=>k673 a0 p31 hu
   let p33:=fun hu=>k660 hu p0 p26 p27 p30 p32 p20 a1 p11
   k7 p23 p33 p27
  have k717:c 42 ≠ 1 → c 42 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k694 hu
   let p1:=nn (fun hu=>k87 hu a0 a1)
   let p2:=fun hu=>k142 hu p1
   let p3:=fun hu=>k709 hu
   let p4:=nn (fun hu=>k7 p2 hu p3)
   let p5:=fun hu=>k140 p4 hu
   let p6:=nn (fun hu=>k538 a1 hu a2 a0)
   let p7:=fun hu=>k109 p6 hu
   k68 p0 p5 p7
  have k718:c 39 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k692 hu
   let p1:=fun hu=>k714 hu a0
   let p2:=fun hu=>k611 hu p0 p1
   let p3:=fun hu=>k693 hu
   let p4:=fun hu=>k403 hu p2 p3
   let p5:=nn (fun hu=>k716 hu a0)
   let p6:=fun hu=>k658 p5 hu
   let p7:=fun hu=>k508 hu p4 p6
   let p8:=nn (fun hu=>k620 p7 hu p3 p2)
   let p9:=fun hu=>k174 hu p8
   let p10:=nn (fun hu=>k17 hu p7 p9)
   let p11:=fun hu=>k175 p10 hu
   let p12:=fun hu=>k236 p5 hu
   let p13:=nn (fun hu=>k603 hu p12)
   let p14:=fun hu=>k283 p13 hu
   let p15:=fun hu=>k234 p5 hu
   let p16:=fun hu=>k653 hu
   let p17:=fun hu=>k502 hu p7 p14 p15 p16
   let p18:=nn (fun hu=>k64 p11 hu p17)
   let p19:=fun hu=>k155 hu p18
   let p20:=fun hu=>k153 hu p8
   let p21:=nn (fun hu=>k11 hu p19 p20)
   let p22:=fun hu=>k148 p21 hu
   let p23:=fun hu=>k709 hu
   let p24:=fun hu=>k537 hu p11 p7 p5
   let p25:=fun hu=>k636 hu p23 p24
   let p26:=nn (fun hu=>k43 p22 hu p25)
   let p27:=fun hu=>k540 hu a0 p25 p21 p5
   let p28:=fun hu=>k522 p5 hu a0 p22 p20
   let p29:=nn (fun hu=>k717 hu p27 p28)
   k258 p26 p29
  have k719:c 40 = 0 → False :=fun a0=>
   let p0:=fun hu=>k314 hu a0
   k718 p0
  have k720:c 45 = 0 → False :=fun a0=>
   let p0:=fun hu=>k317 hu a0
   k718 p0
  have k721:c 37 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k718 hu)
   let p1:=fun hu=>k692 hu
   let p2:=fun hu=>k711 hu
   k528 p0 p1 a0 p2
  have k722:c 40 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k719 hu
   let p1:=fun hu=>k711 hu
   k81 p0 a0 p1
  have k723:c 10 = 1 → False :=fun a0=>
   let p0:=fun hu=>k198 a0 hu
   k721 p0
  have k724:c 20 = 1 → False :=fun a0=>
   let p0:=fun hu=>k261 a0 hu
   k721 p0
  have k725:c 7 = 1 → False :=fun a0=>
   let p0:=fun hu=>k164 a0 hu
   k722 p0
  have k726:c 11 = 2 → False :=fun a0=>
   let p0:=fun hu=>k692 hu
   let p1:=fun hu=>k724 hu
   let p2:=fun hu=>k202 a0 hu
   k46 p0 p1 p2
  have k727:c 7 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k654 hu
   let p1:=fun hu=>k725 hu
   k16 p0 p1 a0
  have k728:c 38 = 0 → False :=fun a0=>
   let p0:=fun hu=>k726 hu
   let p1:=fun hu=>k693 hu
   k403 a0 p0 p1
  have k729:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k162 hu a0
   k727 p0
  have k730:c 45 = 2 → False :=fun a0=>
   let p0:=fun hu=>k168 hu a0
   k727 p0
  have k731:c 45 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k720 hu
   let p1:=fun hu=>k730 hu
   k90 p0 a0 p1
  have k732:c 9 = 1 → False :=fun a0=>
   let p0:=fun hu=>k189 a0 hu
   k731 p0
  have k733:c 15 = 1 → False :=fun a0=>
   let p0:=fun hu=>k240 a0 hu
   k731 p0
  have k734:c 15 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k712 hu
   let p1:=fun hu=>k733 hu
   k36 p0 p1 a0
  have k735:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k236 hu a0
   k734 p0
  have k736:c 3 = 2 → False :=fun a0=>
   let p0:=fun hu=>k658 hu a0
   k734 p0
  have k737:c 8 = 1 → False :=fun a0=>
   let p0:=fun hu=>k728 hu
   let p1:=fun hu=>k736 hu
   k508 a0 p0 p1
  have k738:c 28 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k737 hu
   let p1:=fun hu=>k693 hu
   let p2:=fun hu=>k726 hu
   k620 p0 a0 p1 p2
  have k739:c 26 = 1 → False :=fun a0=>
   let p0:=fun hu=>k283 hu a0
   let p1:=nn (fun hu=>k603 p0 hu)
   k735 p1
  have k740:c 30 = 2 → False :=fun a0=>
   let p0:=fun hu=>k737 hu
   let p1:=fun hu=>k739 hu
   let p2:=fun hu=>k729 hu
   let p3:=fun hu=>k653 hu
   k502 a0 p0 p1 p2 p3
  have k741:c 5 = 2 → False :=fun a0=>
   let p0:=fun hu=>k153 a0 hu
   k738 p0
  have k742:c 8 = 2 → False :=fun a0=>
   let p0:=fun hu=>k174 a0 hu
   k738 p0
  have k743:c 8 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k737 hu
   let p1:=fun hu=>k742 hu
   k17 a0 p0 p1
  have k744:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k175 hu a0
   k743 p0
  have k745:c 27 = 1 → False :=fun a0=>
   let p0:=fun hu=>k744 hu
   let p1:=fun hu=>k293 a0 hu
   let p2:=fun hu=>k740 hu
   k64 p0 p1 p2
  have k746:c 30 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k744 hu
   let p1:=fun hu=>k740 hu
   k64 p0 a0 p1
  have k747:c 27 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k656 hu
   let p1:=fun hu=>k745 hu
   k55 p0 p1 a0
  have k748:c 19 = 2 → False :=fun a0=>
   let p0:=fun hu=>k256 a0 hu
   k747 p0
  have k749:c 5 = 1 → False :=fun a0=>
   let p0:=fun hu=>k155 a0 hu
   k746 p0
  have k750:c 5 = 0 → False :=fun a0=>
   let p0:=fun hu=>k732 hu
   let p1:=fun hu=>k748 hu
   let p2:=fun hu=>k709 hu
   let p3:=fun hu=>k13 a0 hu
   let p4:=fun hu=>k723 hu
   let p5:=fun hu=>k655 hu
   let p6:=fun hu=>k693 hu
   k512 p0 p1 p2 a0 p3 p4 p5 p6
  have k751:False :=
   let p0:=fun hu=>k750 hu
   let p1:=fun hu=>k749 hu
   let p2:=fun hu=>k741 hu
   k11 p0 p1 p2
  exact k751
