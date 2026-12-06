import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27550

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

end PEqualNP.Outside.L_lib_27550

open PEqualNP.Outside.L_lib_27550 in
theorem PEqualNP.Outside.L_lib_27550 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 5), (0, 16), (0, 28), (0, 34), (1, 7), (1, 12), (1, 30), (1, 32), (2, 6), (2, 25), (2, 33), (2, 40), (3, 4), (3, 15), (3, 40), (4, 22), (4, 25), (4, 33), (5, 14), (5, 18), (5, 41), (6, 15), (6, 22), (7, 27), (7, 29), (8, 36), (8, 37), (8, 41), (8, 44), (9, 27), (9, 28), (9, 34), (10, 13), (10, 23), (10, 26), (10, 45), (11, 14), (11, 38), (11, 39), (11, 40), (12, 24), (12, 29), (12, 36), (13, 29), (13, 36), (13, 44), (14, 16), (14, 19), (15, 24), (15, 33), (15, 43), (16, 26), (16, 38), (17, 18), (17, 31), (17, 35), (17, 42), (18, 20), (18, 28), (19, 24), (19, 36), (19, 41), (20, 37), (20, 41), (20, 42), (21, 30), (21, 31), (21, 32), (21, 42), (22, 40), (22, 43), (23, 27), (23, 29), (24, 25), (24, 30), (25, 43), (26, 34), (26, 44), (27, 31), (27, 32), (27, 35), (27, 45), (28, 35), (30, 39), (34, 45), (37, 38), (37, 39), (38, 44), (39, 42)] →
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
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 27) (col0 32) (col0 n)
  have h : ∀ e ∈ [(0, 5), (0, 16), (0, 28), (0, 34), (1, 7), (1, 12), (1, 30), (1, 32), (2, 6), (2, 25), (2, 33), (2, 40), (3, 4), (3, 15), (3, 40), (4, 22), (4, 25), (4, 33), (5, 14), (5, 18), (5, 41), (6, 15), (6, 22), (7, 27), (7, 29), (8, 36), (8, 37), (8, 41), (8, 44), (9, 27), (9, 28), (9, 34), (10, 13), (10, 23), (10, 26), (10, 45), (11, 14), (11, 38), (11, 39), (11, 40), (12, 24), (12, 29), (12, 36), (13, 29), (13, 36), (13, 44), (14, 16), (14, 19), (15, 24), (15, 33), (15, 43), (16, 26), (16, 38), (17, 18), (17, 31), (17, 35), (17, 42), (18, 20), (18, 28), (19, 24), (19, 36), (19, 41), (20, 37), (20, 41), (20, 42), (21, 30), (21, 31), (21, 32), (21, 42), (22, 40), (22, 43), (23, 27), (23, 29), (24, 25), (24, 30), (25, 43), (26, 34), (26, 44), (27, 31), (27, 32), (27, 35), (27, 45), (28, 35), (30, 39), (34, 45), (37, 38), (37, 39), (38, 44), (39, 42)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 27) (col0 32) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 27 = 0 := perm_left (col0 27) (col0 32)
  have cv0 : c 32 = 1 := perm_right (col0 27) (col0 32) h_uv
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
  have ⟨e76, h⟩ := peel h
  have ⟨e77, h⟩ := peel h
  have ⟨e78, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e80, h⟩ := peel h
  have ⟨e81, h⟩ := peel h
  have ⟨e82, h⟩ := peel h
  have ⟨e83, h⟩ := peel h
  have ⟨e84, h⟩ := peel h
  have ⟨e85, h⟩ := peel h
  have ⟨e86, h⟩ := peel h
  have ⟨e87, h⟩ := peel h
  have e88 := (peel h).1
  have k0 : c 27 ≠ 0 → False := fun h => h cu0
  have k1 : c 32 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 4 = 0 → c 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k13 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k14 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k15 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k16 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k17 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k18 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k19 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k20 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k21 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k22 : c 14 = 0 → c 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k23 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k24 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k25 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k26 : c 16 = 0 → c 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k27 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k28 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k29 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k30 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k31 : c 19 = 1 → c 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k32 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k33 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k34 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k35 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k36 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k37 : c 24 = 1 → c 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k38 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k39 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k40 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k41 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k42 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k43 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k44 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k45 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k46 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k47 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k48 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k49 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k50 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k51 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k52 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k53 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k54 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k56 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k57 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k58 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k59 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k60 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k61 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k62 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k63 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k64 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k65 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k66 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k67 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k68 : c 44 = 0 → c 44 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k69 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k70 : c 14 = 0 → c 19 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k71 : c 14 = 1 → c 19 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k72 : c 14 = 2 → c 19 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k73 : c 4 = 0 → c 22 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k74 : c 4 = 1 → c 22 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k75 : c 4 = 2 → c 22 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k76 : c 9 = 1 → c 28 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k77 : c 9 = 2 → c 28 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k78 : c 20 = 0 → c 41 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k79 : c 20 = 1 → c 41 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k80 : c 20 = 2 → c 41 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k81 : c 28 = 1 → c 35 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k82 : c 28 = 2 → c 35 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k83 : c 39 = 0 → c 42 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k84 : c 39 = 1 → c 42 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k85 : c 39 = 2 → c 42 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k86 : c 14 = 0 → c 16 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k87 : c 14 = 1 → c 16 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k88 : c 14 = 2 → c 16 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k89 : c 19 = 0 → c 41 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k90 : c 19 = 1 → c 41 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k91 : c 19 = 2 → c 41 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k92 : c 23 = 1 → c 29 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k93 : c 23 = 2 → c 29 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k94 : c 12 = 0 → c 29 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k95 : c 12 = 1 → c 29 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k96 : c 12 = 2 → c 29 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k97 : c 7 = 1 → c 29 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k98 : c 25 = 0 → c 43 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k99 : c 25 = 1 → c 43 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k100 : c 25 = 2 → c 43 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k101 : c 3 = 0 → c 4 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k102 : c 3 = 1 → c 4 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k103 : c 3 = 2 → c 4 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k104 : c 9 = 1 → c 34 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k105 : c 9 = 2 → c 34 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k106 : c 5 = 0 → c 14 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k107 : c 5 = 1 → c 14 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k108 : c 5 = 2 → c 14 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k109 : c 6 = 0 → c 22 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k110 : c 6 = 1 → c 22 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k111 : c 6 = 2 → c 22 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k112 : c 11 = 0 → c 40 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k113 : c 11 = 1 → c 40 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k114 : c 11 = 2 → c 40 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k115 : c 24 = 0 → c 30 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k116 : c 24 = 1 → c 30 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k117 : c 24 = 2 → c 30 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k118 : c 19 = 0 → c 36 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k119 : c 19 = 1 → c 36 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k120 : c 19 = 2 → c 36 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k121 : c 21 = 2 → c 31 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k122 : c 19 = 0 → c 24 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k123 : c 19 = 1 → c 24 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k124 : c 19 = 2 → c 24 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k125 : c 12 = 0 → c 36 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k126 : c 12 = 1 → c 36 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k127 : c 12 = 2 → c 36 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k128 : c 15 = 0 → c 24 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k129 : c 15 = 1 → c 24 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k130 : c 15 = 2 → c 24 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k131 : c 16 = 0 → c 26 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k132 : c 16 = 1 → c 26 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k133 : c 16 = 2 → c 26 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k134 : c 1 = 0 → c 30 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k135 : c 1 = 2 → c 30 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k136 : c 9 = 0 → c 27 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k137 : c 27 = 0 → c 45 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k138 : c 8 = 0 → c 36 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k139 : c 8 = 1 → c 36 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k140 : c 8 = 2 → c 36 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k141 : c 13 = 0 → c 44 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k142 : c 13 = 1 → c 44 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k143 : c 13 = 2 → c 44 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k144 : c 2 = 0 → c 40 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k145 : c 2 = 1 → c 40 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k146 : c 2 = 2 → c 40 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k147 : c 11 = 0 → c 38 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k148 : c 11 = 1 → c 38 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k149 : c 11 = 2 → c 38 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k150 : c 24 = 0 → c 25 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k151 : c 24 = 1 → c 25 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k152 : c 24 = 2 → c 25 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k153 : c 15 = 0 → c 43 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k154 : c 15 = 1 → c 43 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k155 : c 15 = 2 → c 43 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k156 : c 21 = 0 → c 42 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k157 : c 21 = 2 → c 42 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k158 : c 7 = 0 → c 27 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k159 : c 17 = 1 → c 35 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k160 : c 17 = 2 → c 35 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k161 : c 23 = 0 → c 27 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k162 : c 2 = 0 → c 25 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k163 : c 2 = 1 → c 25 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k164 : c 2 = 2 → c 25 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k165 : c 1 = 2 → c 7 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k166 : c 1 = 1 → c 32 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k167 : c 16 = 0 → c 38 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k168 : c 16 = 1 → c 38 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k169 : c 16 = 2 → c 38 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k170 : c 13 = 0 → c 36 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k171 : c 13 = 1 → c 36 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k172 : c 13 = 2 → c 36 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k173 : c 38 = 0 → c 44 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k174 : c 38 = 1 → c 44 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k175 : c 38 = 2 → c 44 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k176 : c 10 = 1 → c 45 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k177 : c 10 = 2 → c 45 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k178 : c 8 = 0 → c 44 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k179 : c 8 = 1 → c 44 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k180 : c 8 = 2 → c 44 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k181 : c 2 = 0 → c 33 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k182 : c 2 = 1 → c 33 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k183 : c 2 = 2 → c 33 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k184 : c 4 = 0 → c 25 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k185 : c 4 = 1 → c 25 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k186 : c 4 = 2 → c 25 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k187 : c 21 = 0 → c 30 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k188 : c 21 = 2 → c 30 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k189 : c 2 = 0 → c 6 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k190 : c 2 = 1 → c 6 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k191 : c 2 = 2 → c 6 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k192 : c 15 = 0 → c 33 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k193 : c 15 = 1 → c 33 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k194 : c 15 = 2 → c 33 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k195 : c 6 = 0 → c 15 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k196 : c 6 = 1 → c 15 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k197 : c 6 = 2 → c 15 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k198 : c 0 = 0 → c 5 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k199 : c 0 = 1 → c 5 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k200 : c 0 = 2 → c 5 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k201 : c 0 = 0 → c 28 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k202 : c 0 = 1 → c 28 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k203 : c 0 = 2 → c 28 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k204 : c 26 = 0 → c 44 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k205 : c 26 = 1 → c 44 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k206 : c 26 = 2 → c 44 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k207 : c 17 = 0 → c 18 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k208 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k209 : c 8 = 0 → c 41 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k210 : c 8 = 1 → c 41 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k211 : c 8 = 2 → c 41 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k212 : c 12 = 0 → c 24 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k213 : c 12 = 1 → c 24 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k214 : c 12 = 2 → c 24 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k215 : c 1 = 0 → c 12 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k216 : c 1 = 2 → c 12 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k217 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k218 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k219 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k220 : c 17 = 1 → c 31 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k221 : c 18 = 0 → c 28 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k222 : c 18 = 1 → c 28 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k223 : c 18 = 2 → c 28 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k224 : c 18 = 0 → c 20 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k225 : c 18 = 1 → c 20 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k226 : c 18 = 2 → c 20 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k227 : c 10 = 0 → c 13 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k228 : c 10 = 1 → c 13 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k229 : c 10 = 2 → c 13 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k230 : c 20 = 0 → c 37 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k231 : c 20 = 1 → c 37 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k232 : c 20 = 2 → c 37 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k233 : c 20 = 0 → c 42 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k234 : c 20 = 1 → c 42 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k235 : c 20 = 2 → c 42 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k236 : c 26 = 0 → c 34 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k237 : c 26 = 1 → c 34 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k238 : c 26 = 2 → c 34 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k239 : c 37 = 0 → c 39 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k240 : c 37 = 1 → c 39 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k241 : c 37 = 2 → c 39 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k242 : c 13 = 0 → c 29 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k243 : c 13 = 2 → c 29 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k244 : c 8 = 0 → c 37 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k245 : c 8 = 1 → c 37 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k246 : c 8 = 2 → c 37 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k247 : c 11 = 0 → c 14 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k248 : c 11 = 1 → c 14 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k249 : c 11 = 2 → c 14 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k250 : c 10 = 0 → c 26 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k251 : c 10 = 1 → c 26 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k252 : c 10 = 2 → c 26 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k253 : c 5 = 0 → c 18 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k254 : c 5 = 1 → c 18 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k255 : c 5 = 2 → c 18 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k256 : c 27 = 0 → c 35 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k257 : c 34 = 1 → c 45 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k258 : c 34 = 2 → c 45 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k259 : c 3 = 0 → c 40 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k260 : c 3 = 1 → c 40 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k261 : c 3 = 2 → c 40 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k262 : c 10 = 1 → c 23 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k263 : c 10 = 2 → c 23 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k264 : c 4 = 0 → c 33 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k265 : c 4 = 1 → c 33 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k266 : c 4 = 2 → c 33 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k267 : c 3 = 0 → c 15 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k268 : c 3 = 1 → c 15 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k269 : c 3 = 2 → c 15 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k270 : c 37 = 0 → c 38 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k271 : c 37 = 1 → c 38 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k272 : c 37 = 2 → c 38 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k273 : c 22 = 0 → c 43 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k274 : c 22 = 1 → c 43 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k275 : c 22 = 2 → c 43 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k276 : c 0 = 0 → c 16 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k277 : c 0 = 1 → c 16 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k278 : c 0 = 2 → c 16 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k279 : c 21 = 1 → c 32 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k280 : c 30 = 0 → c 39 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k281 : c 30 = 1 → c 39 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k282 : c 30 = 2 → c 39 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k283 : c 27 = 0 → c 31 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k284 : c 11 = 0 → c 39 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k285 : c 11 = 1 → c 39 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k286 : c 11 = 2 → c 39 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k287 : c 22 = 0 → c 40 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k288 : c 22 = 1 → c 40 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k289 : c 22 = 2 → c 40 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k290 : c 17 = 0 → c 42 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k291 : c 17 = 1 → c 42 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k292 : c 17 = 2 → c 42 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k293 : c 5 = 0 → c 41 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k294 : c 5 = 1 → c 41 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k295 : c 5 = 2 → c 41 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k296:c 9 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k136 a0 p0
  have k297:c 45 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k137 p0 a0
  have k298:c 7 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k158 a0 p0
  have k299:c 23 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k161 a0 p0
  have k300:c 1 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k166 a0 p0
  have k301:c 35 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k256 p0 a0
  have k302:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k279 a0 p0
  have k303:c 31 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k283 p0 a0
  have k304:c 24 = 0 → c 40 = 2 → c 43 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k128 hu a0
   let p1:=fun hu=>k155 hu a2
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k268 hu p2
   let p4:=fun hu=>k261 hu a1
   let p5:=nn (fun hu=>k6 hu p3 p4)
   let p6:=fun hu=>k101 p5 hu
   let p7:=fun hu=>k150 a0 hu
   let p8:=fun hu=>k100 hu a2
   let p9:=nn (fun hu=>k38 p7 hu p8)
   let p10:=fun hu=>k185 hu p9
   let p11:=nn (fun hu=>k7 p6 p10 hu)
   let p12:=fun hu=>k163 hu p9
   let p13:=fun hu=>k146 hu a1
   let p14:=nn (fun hu=>k5 hu p12 p13)
   let p15:=fun hu=>k181 p14 hu
   let p16:=fun hu=>k193 p2 hu
   let p17:=nn (fun hu=>k47 p15 p16 hu)
   k266 p11 p17
  have k305:c 24 = 1 → c 40 = 2 → c 43 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k151 a0 hu
   let p1:=fun hu=>k100 hu a2
   let p2:=nn (fun hu=>k38 hu p0 p1)
   let p3:=fun hu=>k184 hu p2
   let p4:=fun hu=>k129 hu a0
   let p5:=fun hu=>k155 hu a2
   let p6:=nn (fun hu=>k23 hu p4 p5)
   let p7:=fun hu=>k267 hu p6
   let p8:=fun hu=>k261 hu a1
   let p9:=nn (fun hu=>k6 p7 hu p8)
   let p10:=fun hu=>k102 p9 hu
   let p11:=nn (fun hu=>k7 p3 p10 hu)
   let p12:=fun hu=>k192 p6 hu
   let p13:=fun hu=>k162 hu p2
   let p14:=fun hu=>k146 hu a1
   let p15:=nn (fun hu=>k5 p13 hu p14)
   let p16:=fun hu=>k182 p15 hu
   let p17:=nn (fun hu=>k47 p12 p16 hu)
   k266 p11 p17
  have k306:c 36 = 1 → c 12 ≠ 2 → c 13 ≠ 2 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k126 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a1)
   let p2:=fun hu=>k94 p1 hu
   let p3:=fun hu=>k298 hu
   let p4:=fun hu=>k215 hu p1
   let p5:=fun hu=>k300 hu
   let p6:=nn (fun hu=>k4 p4 p5 hu)
   let p7:=fun hu=>k165 p6 hu
   let p8:=nn (fun hu=>k12 p3 hu p7)
   let p9:=fun hu=>k97 p8 hu
   let p10:=fun hu=>k299 hu
   let p11:=fun hu=>k171 hu a0
   let p12:=nn (fun hu=>k20 hu p11 a2)
   let p13:=fun hu=>k227 hu p12
   let p14:=nn (fun hu=>k16 p13 hu a3)
   let p15:=fun hu=>k262 p14 hu
   let p16:=nn (fun hu=>k35 p10 p15 hu)
   let p17:=fun hu=>k93 p16 hu
   k44 p2 p9 p17
  have k307:c 26 = 1 → c 16 ≠ 0 → c 14 ≠ 1 → c 5 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k132 hu a0
   let p1:=nn (fun hu=>k25 a1 p0 hu)
   let p2:=fun hu=>k88 hu p1
   let p3:=nn (fun hu=>k21 hu a2 p2)
   let p4:=fun hu=>k106 hu p3
   let p5:=fun hu=>k237 a0 hu
   let p6:=nn (fun hu=>k49 hu p5 a4)
   let p7:=fun hu=>k217 hu p6
   let p8:=fun hu=>k278 hu p1
   let p9:=nn (fun hu=>k2 p7 hu p8)
   let p10:=fun hu=>k199 p9 hu
   k9 p4 p10 a3
  have k308:c 40 = 2 → c 5 ≠ 2 → c 42 = 2 → c 43 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k302 hu
   let p1:=fun hu=>k157 hu a2
   let p2:=nn (fun hu=>k33 hu p0 p1)
   let p3:=fun hu=>k187 p2 hu
   let p4:=fun hu=>k304 hu a0 a3
   let p5:=fun hu=>k305 hu a0 a3
   let p6:=nn (fun hu=>k36 p4 p5 hu)
   let p7:=fun hu=>k117 p6 hu
   let p8:=nn (fun hu=>k45 p3 hu p7)
   let p9:=fun hu=>k281 p8 hu
   let p10:=fun hu=>k85 hu a2
   let p11:=nn (fun hu=>k60 hu p9 p10)
   let p12:=fun hu=>k284 hu p11
   let p13:=fun hu=>k114 hu a0
   let p14:=nn (fun hu=>k17 p12 hu p13)
   let p15:=fun hu=>k148 p14 hu
   let p16:=fun hu=>k175 hu a4
   let p17:=nn (fun hu=>k56 hu p15 p16)
   let p18:=fun hu=>k167 hu p17
   let p19:=fun hu=>k248 p14 hu
   let p20:=fun hu=>k258 hu a5
   let p21:=fun hu=>k307 hu p18 p19 a1 p20
   let p22:=fun hu=>k206 hu a4
   let p23:=nn (fun hu=>k39 hu p21 p22)
   let p24:=fun hu=>k250 hu p23
   let p25:=fun hu=>k177 hu a5
   let p26:=nn (fun hu=>k16 p24 hu p25)
   let p27:=fun hu=>k228 p26 hu
   let p28:=fun hu=>k143 hu a4
   let p29:=nn (fun hu=>k20 hu p27 p28)
   let p30:=fun hu=>k242 p29 hu
   let p31:=fun hu=>k299 hu
   let p32:=fun hu=>k262 p26 hu
   let p33:=nn (fun hu=>k35 p31 p32 hu)
   let p34:=fun hu=>k93 p33 hu
   let p35:=nn (fun hu=>k44 p30 hu p34)
   let p36:=fun hu=>k95 hu p35
   let p37:=fun hu=>k214 hu p6
   let p38:=nn (fun hu=>k19 hu p36 p37)
   let p39:=fun hu=>k215 hu p38
   let p40:=fun hu=>k300 hu
   let p41:=fun hu=>k298 hu
   let p42:=fun hu=>k97 hu p35
   let p43:=nn (fun hu=>k12 p41 p42 hu)
   let p44:=fun hu=>k165 hu p43
   k4 p39 p40 p44
  have k309:c 22 = 1 → c 4 ≠ 0 → c 2 ≠ 0 → c 6 ≠ 0 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k110 hu a0
   let p1:=nn (fun hu=>k11 a3 p0 hu)
   let p2:=fun hu=>k191 hu p1
   let p3:=nn (fun hu=>k5 a2 hu p2)
   let p4:=fun hu=>k74 hu a0
   let p5:=nn (fun hu=>k7 a1 p4 hu)
   let p6:=fun hu=>k266 p5 hu
   let p7:=nn (fun hu=>k47 a4 hu p6)
   k182 p3 p7
  have k310:c 4 = 2 → c 3 ≠ 0 → c 6 ≠ 0 → c 33 ≠ 0 → c 40 ≠ 2 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k103 hu a0
   let p1:=nn (fun hu=>k6 a1 hu p0)
   let p2:=fun hu=>k260 p1 hu
   let p3:=nn (fun hu=>k61 hu p2 a4)
   let p4:=fun hu=>k287 hu p3
   let p5:=fun hu=>k8 hu a0
   let p6:=fun hu=>k144 hu p3
   let p7:=fun hu=>k309 hu p5 p6 a2 a3
   k34 p4 p7 a5
  have k311:c 33 = 1 → c 40 ≠ 2 → c 43 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k265 hu a0
   let p1:=fun hu=>k193 hu a0
   let p2:=fun hu=>k155 hu a2
   let p3:=nn (fun hu=>k23 hu p1 p2)
   let p4:=fun hu=>k267 hu p3
   let p5:=fun hu=>k195 hu p3
   let p6:=fun hu=>k48 hu a0
   let p7:=fun hu=>k275 hu a2
   let p8:=fun hu=>k310 hu p4 p5 p6 a1 p7
   let p9:=nn (fun hu=>k7 hu p0 p8)
   let p10:=fun hu=>k73 p9 hu
   let p11:=nn (fun hu=>k34 p10 hu p7)
   let p12:=fun hu=>k288 p11 hu
   let p13:=nn (fun hu=>k61 hu p12 a1)
   let p14:=fun hu=>k144 hu p13
   let p15:=fun hu=>k182 hu a0
   let p16:=fun hu=>k110 hu p11
   let p17:=nn (fun hu=>k11 p5 p16 hu)
   let p18:=fun hu=>k191 hu p17
   k5 p14 p15 p18
  have k312:c 22 = 0 → c 6 ≠ 1 → c 2 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k287 a0 hu
   let p1:=nn (fun hu=>k61 p0 hu a3)
   let p2:=fun hu=>k145 hu p1
   let p3:=fun hu=>k109 hu a0
   let p4:=nn (fun hu=>k11 p3 a1 hu)
   let p5:=fun hu=>k191 hu p4
   k5 a2 p2 p5
  have k313:c 33 = 0 → c 40 ≠ 2 → c 43 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k192 hu a0
   let p1:=fun hu=>k155 hu a2
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k196 hu p2
   let p4:=fun hu=>k181 hu a0
   let p5:=fun hu=>k312 hu p3 p4 a1
   let p6:=fun hu=>k275 hu a2
   let p7:=nn (fun hu=>k34 p5 hu p6)
   let p8:=fun hu=>k288 p7 hu
   let p9:=nn (fun hu=>k61 hu p8 a1)
   let p10:=fun hu=>k259 hu p9
   let p11:=fun hu=>k268 hu p2
   let p12:=fun hu=>k264 hu a0
   let p13:=fun hu=>k74 hu p7
   let p14:=nn (fun hu=>k7 p12 p13 hu)
   let p15:=fun hu=>k103 hu p14
   k6 p10 p11 p15
  have k314:c 2 ≠ 0 → c 40 ≠ 2 → c 43 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k313 hu a1 a2
   let p1:=fun hu=>k311 hu a1 a2
   let p2:=nn (fun hu=>k47 p0 p1 hu)
   let p3:=fun hu=>k183 hu p2
   let p4:=nn (fun hu=>k5 a0 hu p3)
   let p5:=fun hu=>k163 p4 hu
   let p6:=fun hu=>k100 hu a2
   let p7:=nn (fun hu=>k38 hu p5 p6)
   let p8:=fun hu=>k184 hu p7
   let p9:=fun hu=>k190 p4 hu
   let p10:=fun hu=>k312 hu p9 a0 a1
   let p11:=fun hu=>k275 hu a2
   let p12:=nn (fun hu=>k34 p10 hu p11)
   let p13:=fun hu=>k74 hu p12
   let p14:=fun hu=>k266 hu p2
   k7 p8 p13 p14
  have k315:c 40 ≠ 2 → c 43 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k314 hu a0 a1)
   let p1:=fun hu=>k162 p0 hu
   let p2:=fun hu=>k100 hu a1
   let p3:=nn (fun hu=>k38 p1 hu p2)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k313 hu a0 a1
   let p6:=fun hu=>k311 hu a0 a1
   let p7:=nn (fun hu=>k47 p5 p6 hu)
   let p8:=fun hu=>k266 hu p7
   let p9:=nn (fun hu=>k7 hu p4 p8)
   let p10:=fun hu=>k144 p0 hu
   let p11:=nn (fun hu=>k61 p10 hu a0)
   let p12:=fun hu=>k288 hu p11
   let p13:=fun hu=>k275 hu a1
   let p14:=nn (fun hu=>k34 hu p12 p13)
   k73 p9 p14
  have k316:c 29 = 1 → c 12 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k95 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a1)
   let p2:=fun hu=>k215 hu p1
   let p3:=fun hu=>k300 hu
   let p4:=fun hu=>k298 hu
   let p5:=fun hu=>k97 hu a0
   let p6:=nn (fun hu=>k12 p4 p5 hu)
   let p7:=fun hu=>k165 hu p6
   k4 p2 p3 p7
  have k317:c 42 = 2 → c 28 ≠ 1 → c 41 ≠ 2 → c 18 ≠ 2 → c 14 ≠ 2 → c 39 ≠ 1 → c 43 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k301 hu
   let p1:=fun hu=>k85 hu a0
   let p2:=nn (fun hu=>k60 hu a5 p1)
   let p3:=fun hu=>k284 hu p2
   let p4:=nn (fun hu=>k315 hu a6)
   let p5:=fun hu=>k114 hu p4
   let p6:=nn (fun hu=>k17 p3 hu p5)
   let p7:=fun hu=>k248 p6 hu
   let p8:=nn (fun hu=>k21 hu p7 a4)
   let p9:=fun hu=>k70 p8 hu
   let p10:=fun hu=>k304 hu p4 a6
   let p11:=fun hu=>k305 hu p4 a6
   let p12:=nn (fun hu=>k36 p10 p11 hu)
   let p13:=fun hu=>k124 hu p12
   let p14:=nn (fun hu=>k30 p9 hu p13)
   let p15:=fun hu=>k90 p14 hu
   let p16:=nn (fun hu=>k63 hu p15 a2)
   let p17:=fun hu=>k78 hu p16
   let p18:=fun hu=>k235 hu a0
   let p19:=nn (fun hu=>k32 p17 hu p18)
   let p20:=fun hu=>k225 hu p19
   let p21:=nn (fun hu=>k28 hu p20 a3)
   let p22:=fun hu=>k207 hu p21
   let p23:=fun hu=>k292 hu a0
   let p24:=nn (fun hu=>k27 p22 hu p23)
   let p25:=fun hu=>k159 p24 hu
   let p26:=fun hu=>k221 p21 hu
   let p27:=nn (fun hu=>k42 p26 a1 hu)
   let p28:=fun hu=>k82 p27 hu
   k50 p0 p25 p28
  have k318:c 14 = 0 → c 42 ≠ 2 → c 41 ≠ 2 → c 39 ≠ 1 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k247 hu a0
   let p1:=nn (fun hu=>k315 hu a4)
   let p2:=fun hu=>k114 hu p1
   let p3:=nn (fun hu=>k17 p0 hu p2)
   let p4:=fun hu=>k148 p3 hu
   let p5:=fun hu=>k175 hu a5
   let p6:=nn (fun hu=>k56 hu p4 p5)
   let p7:=fun hu=>k270 hu p6
   let p8:=fun hu=>k70 a0 hu
   let p9:=fun hu=>k304 hu p1 a4
   let p10:=fun hu=>k305 hu p1 a4
   let p11:=nn (fun hu=>k36 p9 p10 hu)
   let p12:=fun hu=>k124 hu p11
   let p13:=nn (fun hu=>k30 p8 hu p12)
   let p14:=fun hu=>k90 p13 hu
   let p15:=nn (fun hu=>k63 hu p14 a2)
   let p16:=fun hu=>k209 hu p15
   let p17:=fun hu=>k180 hu a5
   let p18:=nn (fun hu=>k13 p16 hu p17)
   let p19:=fun hu=>k245 p18 hu
   let p20:=nn (fun hu=>k52 p7 p19 hu)
   let p21:=fun hu=>k241 p20 hu
   let p22:=nn (fun hu=>k60 hu a3 p21)
   let p23:=fun hu=>k83 p22 hu
   let p24:=fun hu=>k78 hu p15
   let p25:=fun hu=>k232 hu p20
   let p26:=nn (fun hu=>k32 p24 hu p25)
   let p27:=fun hu=>k234 p26 hu
   k65 p23 p27 a1
  have k319:c 5 = 2 → c 39 ≠ 1 → c 0 ≠ 0 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k2 a2 hu p0)
   let p2:=fun hu=>k202 p1 hu
   let p3:=fun hu=>k295 a0 hu
   let p4:=fun hu=>k255 a0 hu
   let p5:=fun hu=>k108 a0 hu
   let p6:=fun hu=>k317 hu p2 p3 p4 p5 a1 a3
   let p7:=fun hu=>k318 hu p6 p3 a1 a3 a4
   let p8:=nn (fun hu=>k21 p7 hu p5)
   let p9:=fun hu=>k71 p8 hu
   let p10:=nn (fun hu=>k315 hu a3)
   let p11:=fun hu=>k304 hu p10 a3
   let p12:=fun hu=>k305 hu p10 a3
   let p13:=nn (fun hu=>k36 p11 p12 hu)
   let p14:=fun hu=>k124 hu p13
   let p15:=nn (fun hu=>k30 hu p9 p14)
   let p16:=fun hu=>k89 p15 hu
   let p17:=nn (fun hu=>k63 p16 hu p3)
   let p18:=fun hu=>k210 hu p17
   let p19:=fun hu=>k180 hu a4
   let p20:=nn (fun hu=>k13 hu p18 p19)
   let p21:=fun hu=>k248 hu p8
   let p22:=fun hu=>k114 hu p10
   let p23:=nn (fun hu=>k17 hu p21 p22)
   let p24:=fun hu=>k147 p23 hu
   let p25:=fun hu=>k175 hu a4
   let p26:=nn (fun hu=>k56 p24 hu p25)
   let p27:=fun hu=>k271 hu p26
   let p28:=fun hu=>k284 p23 hu
   let p29:=nn (fun hu=>k60 p28 a1 hu)
   let p30:=fun hu=>k241 hu p29
   let p31:=nn (fun hu=>k52 hu p27 p30)
   k244 p20 p31
  have k320:c 14 = 1 → c 41 ≠ 2 → c 39 ≠ 1 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k248 hu a0
   let p1:=nn (fun hu=>k315 hu a3)
   let p2:=fun hu=>k114 hu p1
   let p3:=nn (fun hu=>k17 hu p0 p2)
   let p4:=fun hu=>k147 p3 hu
   let p5:=fun hu=>k175 hu a4
   let p6:=nn (fun hu=>k56 p4 hu p5)
   let p7:=fun hu=>k271 hu p6
   let p8:=fun hu=>k284 p3 hu
   let p9:=nn (fun hu=>k60 p8 a2 hu)
   let p10:=fun hu=>k241 hu p9
   let p11:=nn (fun hu=>k52 hu p7 p10)
   let p12:=fun hu=>k244 hu p11
   let p13:=fun hu=>k71 a0 hu
   let p14:=fun hu=>k304 hu p1 a3
   let p15:=fun hu=>k305 hu p1 a3
   let p16:=nn (fun hu=>k36 p14 p15 hu)
   let p17:=fun hu=>k124 hu p16
   let p18:=nn (fun hu=>k30 hu p13 p17)
   let p19:=fun hu=>k89 p18 hu
   let p20:=nn (fun hu=>k63 p19 hu a1)
   let p21:=fun hu=>k210 hu p20
   let p22:=fun hu=>k180 hu a4
   k13 p12 p21 p22
  have k321:c 18 = 2 → c 20 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k303 hu
   let p1:=fun hu=>k226 a0 hu
   let p2:=nn (fun hu=>k32 a1 hu p1)
   let p3:=fun hu=>k234 p2 hu
   let p4:=nn (fun hu=>k65 hu p3 a2)
   let p5:=fun hu=>k290 hu p4
   let p6:=fun hu=>k208 hu a0
   let p7:=nn (fun hu=>k27 p5 hu p6)
   let p8:=fun hu=>k220 p7 hu
   let p9:=fun hu=>k156 hu p4
   let p10:=fun hu=>k302 hu
   let p11:=nn (fun hu=>k33 p9 p10 hu)
   let p12:=fun hu=>k121 p11 hu
   k46 p0 p8 p12
  have k322:c 17 = 1 → c 42 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k291 a0 hu
   let p1:=nn (fun hu=>k65 hu p0 a1)
   let p2:=fun hu=>k156 hu p1
   let p3:=fun hu=>k302 hu
   let p4:=fun hu=>k303 hu
   let p5:=fun hu=>k220 a0 hu
   let p6:=nn (fun hu=>k46 p4 p5 hu)
   let p7:=fun hu=>k121 hu p6
   k33 p2 p3 p7
  have k323:c 18 = 0 → c 28 ≠ 1 → c 5 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k253 hu a0
   let p1:=nn (fun hu=>k9 p0 hu a2)
   let p2:=fun hu=>k199 hu p1
   let p3:=fun hu=>k221 a0 hu
   let p4:=nn (fun hu=>k42 p3 a1 hu)
   let p5:=fun hu=>k203 hu p4
   k2 a3 p2 p5
  have k324:c 42 = 0 → c 42 ≠ 2 → c 39 ≠ 1 → c 26 = 1 → c 43 = 2 → c 44 = 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k301 hu
   let p1:=fun hu=>k290 hu a0
   let p2:=fun hu=>k322 hu a1
   let p3:=nn (fun hu=>k27 p1 p2 hu)
   let p4:=fun hu=>k160 p3 hu
   let p5:=nn (fun hu=>k50 p0 hu p4)
   let p6:=fun hu=>k81 hu p5
   let p7:=fun hu=>k237 a3 hu
   let p8:=nn (fun hu=>k49 hu p7 a6)
   let p9:=fun hu=>k217 hu p8
   let p10:=fun hu=>k319 hu a2 p9 a4 a5
   let p11:=fun hu=>k323 hu p6 p10 p9
   let p12:=fun hu=>k233 hu a0
   let p13:=fun hu=>k321 hu p12 a1
   let p14:=nn (fun hu=>k28 p11 hu p13)
   let p15:=fun hu=>k254 hu p14
   let p16:=nn (fun hu=>k9 hu p15 p10)
   let p17:=fun hu=>k293 p16 hu
   let p18:=fun hu=>k225 p14 hu
   let p19:=nn (fun hu=>k32 p12 p18 hu)
   let p20:=fun hu=>k80 p19 hu
   let p21:=nn (fun hu=>k63 p17 hu p20)
   let p22:=fun hu=>k210 hu p21
   let p23:=fun hu=>k180 hu a5
   let p24:=nn (fun hu=>k13 hu p22 p23)
   let p25:=fun hu=>k244 p24 hu
   let p26:=fun hu=>k83 hu a0
   let p27:=nn (fun hu=>k60 p26 a2 hu)
   let p28:=fun hu=>k241 hu p27
   let p29:=nn (fun hu=>k52 p25 hu p28)
   let p30:=fun hu=>k320 hu p20 a2 a4 a5
   let p31:=nn (fun hu=>k307 a3 hu p30 p10 a6)
   let p32:=fun hu=>k167 p31 hu
   let p33:=fun hu=>k175 hu a5
   let p34:=nn (fun hu=>k56 p32 hu p33)
   k271 p29 p34
  have k325:c 38 = 1 → c 37 ≠ 0 → c 39 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k148 hu a0
   let p1:=nn (fun hu=>k17 hu p0 a3)
   let p2:=fun hu=>k284 p1 hu
   let p3:=fun hu=>k271 hu a0
   let p4:=nn (fun hu=>k52 a1 p3 hu)
   let p5:=fun hu=>k241 p4 hu
   k60 p2 a2 p5
  have k326:c 38 = 0 → c 5 ≠ 2 → c 26 = 1 → c 11 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k147 hu a0
   let p1:=nn (fun hu=>k17 p0 hu a3)
   let p2:=fun hu=>k167 hu a0
   let p3:=nn (fun hu=>k307 a2 p2 hu a1 a4)
   k248 p1 p3
  have k327:c 18 = 0 → c 17 ≠ 1 → c 5 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k301 hu
   let p1:=nn (fun hu=>k323 a0 hu a2 a3)
   let p2:=fun hu=>k81 p1 hu
   let p3:=fun hu=>k207 hu a0
   let p4:=nn (fun hu=>k27 p3 a1 hu)
   let p5:=fun hu=>k160 p4 hu
   k50 p0 p2 p5
  have k328:c 39 ≠ 1 → c 26 = 1 → c 43 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k315 hu a2)
   let p1:=fun hu=>k237 a1 hu
   let p2:=fun hu=>k258 hu a4
   let p3:=nn (fun hu=>k49 hu p1 p2)
   let p4:=fun hu=>k217 hu p3
   let p5:=fun hu=>k319 hu a0 p4 a2 a3
   let p6:=fun hu=>k308 p0 p5 hu a2 a3 a4
   let p7:=fun hu=>k322 hu p6
   let p8:=fun hu=>k327 hu p7 p5 p4
   let p9:=fun hu=>k114 hu p0
   let p10:=fun hu=>k326 hu p5 a1 p9 p2
   let p11:=fun hu=>k175 hu a3
   let p12:=nn (fun hu=>k56 p10 hu p11)
   let p13:=nn (fun hu=>k325 p12 hu a0 p9)
   let p14:=fun hu=>k230 hu p13
   let p15:=fun hu=>k321 hu p14 p6
   let p16:=nn (fun hu=>k28 p8 hu p15)
   let p17:=fun hu=>k254 hu p16
   let p18:=nn (fun hu=>k9 hu p17 p5)
   let p19:=fun hu=>k244 hu p13
   let p20:=fun hu=>k180 hu a3
   let p21:=nn (fun hu=>k13 p19 hu p20)
   let p22:=fun hu=>k210 p21 hu
   let p23:=fun hu=>k324 hu p6 a0 a1 a2 a3 p2
   let p24:=nn (fun hu=>k65 p23 hu p6)
   let p25:=fun hu=>k234 hu p24
   let p26:=nn (fun hu=>k32 p14 p25 hu)
   let p27:=fun hu=>k80 p26 hu
   let p28:=nn (fun hu=>k63 hu p22 p27)
   k293 p18 p28
  have k329:c 5 ≠ 2 → c 18 ≠ 2 → c 20 ≠ 0 → c 17 ≠ 1 → c 37 ≠ 1 → c 0 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k327 hu a3 a0 a5
   let p1:=nn (fun hu=>k28 p0 hu a1)
   let p2:=fun hu=>k225 p1 hu
   let p3:=nn (fun hu=>k32 a2 p2 hu)
   let p4:=fun hu=>k232 p3 hu
   let p5:=nn (fun hu=>k52 hu a4 p4)
   let p6:=fun hu=>k244 hu p5
   let p7:=fun hu=>k254 hu p1
   let p8:=nn (fun hu=>k9 hu p7 a0)
   let p9:=fun hu=>k293 p8 hu
   let p10:=fun hu=>k80 p3 hu
   let p11:=nn (fun hu=>k63 p9 hu p10)
   let p12:=fun hu=>k210 hu p11
   k13 p6 p12 a6
  have k330:c 26 = 1 → c 43 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k328 hu a0 a1 a2 a3)
   let p1:=fun hu=>k285 hu p0
   let p2:=nn (fun hu=>k315 hu a1)
   let p3:=fun hu=>k114 hu p2
   let p4:=nn (fun hu=>k17 hu p1 p3)
   let p5:=fun hu=>k247 p4 hu
   let p6:=fun hu=>k84 p0 hu
   let p7:=fun hu=>k281 hu p0
   let p8:=fun hu=>k304 hu p2 a1
   let p9:=fun hu=>k305 hu p2 a1
   let p10:=nn (fun hu=>k36 p8 p9 hu)
   let p11:=fun hu=>k117 p10 hu
   let p12:=nn (fun hu=>k45 hu p7 p11)
   let p13:=fun hu=>k187 hu p12
   let p14:=fun hu=>k302 hu
   let p15:=nn (fun hu=>k33 p13 p14 hu)
   let p16:=fun hu=>k157 p15 hu
   let p17:=nn (fun hu=>k65 hu p6 p16)
   let p18:=fun hu=>k233 hu p17
   let p19:=fun hu=>k321 hu p18 p16
   let p20:=fun hu=>k322 hu p16
   let p21:=fun hu=>k240 hu p0
   let p22:=fun hu=>k237 a0 hu
   let p23:=fun hu=>k258 hu a3
   let p24:=nn (fun hu=>k49 hu p22 p23)
   let p25:=fun hu=>k217 hu p24
   let p26:=fun hu=>k180 hu a2
   let p27:=nn (fun hu=>k329 hu p19 p18 p20 p21 p25 p26)
   let p28:=fun hu=>k108 p27 hu
   let p29:=nn (fun hu=>k21 p5 hu p28)
   let p30:=fun hu=>k71 p29 hu
   let p31:=fun hu=>k124 hu p10
   let p32:=nn (fun hu=>k30 hu p30 p31)
   let p33:=fun hu=>k89 p32 hu
   let p34:=fun hu=>k295 p27 hu
   let p35:=nn (fun hu=>k63 p33 hu p34)
   let p36:=fun hu=>k210 hu p35
   let p37:=nn (fun hu=>k13 hu p36 p26)
   let p38:=fun hu=>k244 p37 hu
   let p39:=fun hu=>k79 hu p35
   let p40:=nn (fun hu=>k32 p18 p39 hu)
   let p41:=fun hu=>k232 p40 hu
   k52 p38 p21 p41
  have k331:c 43 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k330 hu a0 a1 a2
   let p1:=fun hu=>k206 hu a1
   let p2:=nn (fun hu=>k39 hu p0 p1)
   let p3:=fun hu=>k250 hu p2
   let p4:=fun hu=>k177 hu a2
   let p5:=nn (fun hu=>k16 p3 hu p4)
   let p6:=fun hu=>k228 p5 hu
   let p7:=fun hu=>k143 hu a1
   let p8:=nn (fun hu=>k20 hu p6 p7)
   let p9:=fun hu=>k242 p8 hu
   let p10:=nn (fun hu=>k315 hu a0)
   let p11:=fun hu=>k304 hu p10 a0
   let p12:=fun hu=>k305 hu p10 a0
   let p13:=nn (fun hu=>k36 p11 p12 hu)
   let p14:=fun hu=>k214 hu p13
   let p15:=fun hu=>k316 hu p14
   let p16:=fun hu=>k299 hu
   let p17:=fun hu=>k262 p5 hu
   let p18:=nn (fun hu=>k35 p16 p17 hu)
   let p19:=fun hu=>k93 p18 hu
   k44 p9 p15 p19
  have k332:c 39 = 1 → c 41 = 1 → c 11 ≠ 2 → c 37 ≠ 0 → c 28 ≠ 2 → c 0 ≠ 1 → c 16 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k79 hu a1
   let p1:=fun hu=>k240 hu a0
   let p2:=nn (fun hu=>k52 a3 p1 hu)
   let p3:=fun hu=>k232 hu p2
   let p4:=nn (fun hu=>k32 hu p0 p3)
   let p5:=fun hu=>k224 hu p4
   let p6:=fun hu=>k285 hu a0
   let p7:=nn (fun hu=>k17 hu p6 a2)
   let p8:=fun hu=>k147 p7 hu
   let p9:=nn (fun hu=>k56 p8 hu a7)
   let p10:=fun hu=>k168 hu p9
   let p11:=nn (fun hu=>k25 a6 p10 hu)
   let p12:=fun hu=>k278 hu p11
   let p13:=nn (fun hu=>k2 hu a5 p12)
   let p14:=fun hu=>k201 p13 hu
   let p15:=nn (fun hu=>k42 p14 hu a4)
   let p16:=fun hu=>k222 hu p15
   let p17:=fun hu=>k198 p13 hu
   let p18:=fun hu=>k294 hu a1
   let p19:=nn (fun hu=>k9 p17 p18 hu)
   let p20:=fun hu=>k255 p19 hu
   k28 p5 p16 p20
  have k333:c 19 = 2 → c 11 ≠ 2 → c 37 ≠ 0 → c 41 ≠ 0 → c 28 ≠ 2 → c 0 ≠ 1 → c 16 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k91 a0 hu
   let p1:=nn (fun hu=>k63 a3 hu p0)
   let p2:=fun hu=>k332 hu p1 a1 a2 a4 a5 a6 a7
   let p3:=fun hu=>k325 hu a2 p2 a1
   let p4:=nn (fun hu=>k56 hu p3 a7)
   let p5:=fun hu=>k147 hu p4
   let p6:=nn (fun hu=>k17 p5 hu a1)
   let p7:=fun hu=>k248 p6 hu
   let p8:=fun hu=>k72 hu a0
   let p9:=nn (fun hu=>k21 hu p7 p8)
   let p10:=fun hu=>k106 hu p9
   let p11:=fun hu=>k294 hu p1
   let p12:=nn (fun hu=>k9 p10 p11 hu)
   let p13:=fun hu=>k200 hu p12
   let p14:=nn (fun hu=>k2 hu a5 p13)
   let p15:=fun hu=>k201 p14 hu
   let p16:=nn (fun hu=>k42 p15 hu a4)
   let p17:=fun hu=>k222 hu p16
   let p18:=fun hu=>k255 p12 hu
   let p19:=nn (fun hu=>k28 hu p17 p18)
   let p20:=fun hu=>k207 hu p19
   let p21:=fun hu=>k301 hu
   let p22:=fun hu=>k81 p16 hu
   let p23:=nn (fun hu=>k50 p21 p22 hu)
   let p24:=fun hu=>k160 hu p23
   let p25:=nn (fun hu=>k27 p20 hu p24)
   let p26:=fun hu=>k224 p19 hu
   let p27:=fun hu=>k79 hu p1
   let p28:=nn (fun hu=>k32 p26 p27 hu)
   let p29:=fun hu=>k235 p28 hu
   k322 p25 p29
  have k334:c 4 = 1 → c 33 ≠ 0 → c 15 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k102 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a3)
   let p2:=fun hu=>k267 p1 hu
   let p3:=fun hu=>k265 a0 hu
   let p4:=nn (fun hu=>k47 a1 p3 hu)
   let p5:=fun hu=>k194 hu p4
   k23 p2 a2 p5
  have k335:c 2 = 0 → c 25 ≠ 1 → c 15 ≠ 1 → c 22 ≠ 2 → c 3 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k181 a0 hu
   let p1:=fun hu=>k334 hu p0 a2 a4
   let p2:=fun hu=>k162 a0 hu
   let p3:=nn (fun hu=>k38 p2 a1 hu)
   let p4:=fun hu=>k186 hu p3
   let p5:=nn (fun hu=>k7 hu p1 p4)
   let p6:=fun hu=>k73 p5 hu
   let p7:=nn (fun hu=>k34 p6 hu a3)
   let p8:=fun hu=>k274 p7 hu
   let p9:=nn (fun hu=>k66 hu p8 a5)
   let p10:=fun hu=>k153 hu p9
   let p11:=fun hu=>k189 a0 hu
   let p12:=fun hu=>k110 hu p7
   let p13:=nn (fun hu=>k11 p11 p12 hu)
   let p14:=fun hu=>k197 p13 hu
   k23 p10 a2 p14
  have k336:c 4 = 0 → c 33 ≠ 1 → c 15 ≠ 1 → c 22 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k264 a0 hu
   let p1:=nn (fun hu=>k47 p0 a1 hu)
   let p2:=fun hu=>k194 hu p1
   let p3:=nn (fun hu=>k23 hu a2 p2)
   let p4:=fun hu=>k73 a0 hu
   let p5:=nn (fun hu=>k34 p4 hu a3)
   let p6:=fun hu=>k274 p5 hu
   let p7:=nn (fun hu=>k66 hu p6 a4)
   k153 p3 p7
  have k337:c 4 = 1 → c 6 ≠ 1 → c 15 ≠ 1 → c 22 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k74 a0 hu
   let p1:=nn (fun hu=>k34 hu p0 a3)
   let p2:=fun hu=>k109 hu p1
   let p3:=nn (fun hu=>k11 p2 a1 hu)
   let p4:=nn (fun hu=>k334 a0 hu a2 a4)
   let p5:=fun hu=>k192 hu p4
   let p6:=nn (fun hu=>k23 p5 a2 hu)
   k197 p3 p6
  have k338:c 40 = 2 → c 37 ≠ 0 → c 41 ≠ 0 → c 19 ≠ 1 → c 24 ≠ 2 → c 28 ≠ 2 → c 0 ≠ 1 → c 16 ≠ 0 → c 43 ≠ 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k114 hu a0
   let p1:=fun hu=>k333 hu p0 a1 a2 a5 a6 a7 a9
   let p2:=nn (fun hu=>k30 hu a3 p1)
   let p3:=fun hu=>k122 p2 hu
   let p4:=nn (fun hu=>k36 p3 hu a4)
   let p5:=fun hu=>k151 p4 hu
   let p6:=fun hu=>k129 hu p4
   let p7:=fun hu=>k289 hu a0
   let p8:=fun hu=>k261 hu a0
   let p9:=fun hu=>k335 hu p5 p6 p7 p8 a8
   let p10:=fun hu=>k146 hu a0
   let p11:=nn (fun hu=>k5 p9 hu p10)
   let p12:=fun hu=>k190 p11 hu
   let p13:=fun hu=>k182 p11 hu
   let p14:=fun hu=>k336 hu p13 p6 p7 a8
   let p15:=fun hu=>k337 hu p12 p6 p7 p8
   let p16:=nn (fun hu=>k7 p14 p15 hu)
   let p17:=fun hu=>k266 p16 hu
   let p18:=nn (fun hu=>k47 hu p13 p17)
   let p19:=fun hu=>k192 hu p18
   let p20:=nn (fun hu=>k23 p19 p6 hu)
   let p21:=fun hu=>k197 hu p20
   let p22:=nn (fun hu=>k11 hu p12 p21)
   let p23:=fun hu=>k186 p16 hu
   let p24:=nn (fun hu=>k38 hu p5 p23)
   let p25:=fun hu=>k98 p24 hu
   let p26:=nn (fun hu=>k66 p25 hu a8)
   let p27:=fun hu=>k274 hu p26
   let p28:=nn (fun hu=>k34 hu p27 p7)
   k109 p22 p28
  have k339:c 11 ≠ 2 → c 11 ≠ 1 → c 39 ≠ 2 → c 37 ≠ 0 → c 41 ≠ 0 → c 28 ≠ 2 → c 0 ≠ 1 → c 16 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k17 hu a1 a0)
   let p1:=fun hu=>k147 p0 hu
   let p2:=nn (fun hu=>k56 p1 hu a8)
   let p3:=fun hu=>k168 hu p2
   let p4:=nn (fun hu=>k25 a7 p3 hu)
   let p5:=fun hu=>k278 hu p4
   let p6:=nn (fun hu=>k2 hu a6 p5)
   let p7:=fun hu=>k198 p6 hu
   let p8:=fun hu=>k247 p0 hu
   let p9:=fun hu=>k88 hu p4
   let p10:=nn (fun hu=>k21 p8 hu p9)
   let p11:=fun hu=>k107 hu p10
   let p12:=fun hu=>k284 p0 hu
   let p13:=nn (fun hu=>k60 p12 hu a2)
   let p14:=fun hu=>k332 p13 hu a0 a3 a5 a6 a7 a8
   let p15:=nn (fun hu=>k63 a4 p14 hu)
   let p16:=fun hu=>k295 hu p15
   k9 p7 p11 p16
  have k340:c 5 = 1 → c 14 ≠ 2 → c 41 ≠ 0 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k107 a0 hu
   let p1:=nn (fun hu=>k21 hu p0 a1)
   let p2:=fun hu=>k70 p1 hu
   let p3:=fun hu=>k294 a0 hu
   let p4:=nn (fun hu=>k63 a2 p3 hu)
   let p5:=fun hu=>k91 hu p4
   k30 p2 a3 p5
  have k341:c 5 = 0 → c 14 ≠ 2 → c 0 ≠ 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k106 a0 hu
   let p1:=nn (fun hu=>k21 p0 hu a1)
   let p2:=fun hu=>k87 p1 hu
   let p3:=fun hu=>k198 hu a0
   let p4:=nn (fun hu=>k2 p3 a2 hu)
   let p5:=fun hu=>k278 p4 hu
   k25 a3 p2 p5
  have k342:c 5 = 2 → c 41 ≠ 0 → c 28 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k2 hu a3 p0)
   let p2:=fun hu=>k201 p1 hu
   let p3:=nn (fun hu=>k42 p2 hu a2)
   let p4:=fun hu=>k222 hu p3
   let p5:=fun hu=>k255 a0 hu
   let p6:=nn (fun hu=>k28 hu p4 p5)
   let p7:=fun hu=>k207 hu p6
   let p8:=fun hu=>k301 hu
   let p9:=fun hu=>k81 p3 hu
   let p10:=nn (fun hu=>k50 p8 p9 hu)
   let p11:=fun hu=>k160 hu p10
   let p12:=nn (fun hu=>k27 p7 hu p11)
   let p13:=fun hu=>k224 p6 hu
   let p14:=fun hu=>k295 a0 hu
   let p15:=nn (fun hu=>k63 a1 hu p14)
   let p16:=fun hu=>k79 hu p15
   let p17:=nn (fun hu=>k32 p13 p16 hu)
   let p18:=fun hu=>k235 p17 hu
   k322 p12 p18
  have k343:c 40 = 0 → c 22 ≠ 2 → c 3 ≠ 2 → c 4 ≠ 0 → c 25 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k287 hu a0
   let p1:=nn (fun hu=>k34 p0 hu a1)
   let p2:=fun hu=>k274 p1 hu
   let p3:=nn (fun hu=>k66 hu p2 a5)
   let p4:=fun hu=>k98 hu p3
   let p5:=fun hu=>k74 hu p1
   let p6:=nn (fun hu=>k7 a3 p5 hu)
   let p7:=fun hu=>k186 p6 hu
   k38 p4 a4 p7
  have k344:c 14 ≠ 2 → c 5 ≠ 2 → c 41 ≠ 0 → c 19 ≠ 1 → c 0 ≠ 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k341 hu a0 a4 a5
   let p1:=fun hu=>k340 hu a0 a2 a3
   k9 p0 p1 a1
  have k345:c 3 ≠ 2 → c 4 ≠ 0 → c 40 = 0 → c 25 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k259 hu a2
   let p1:=nn (fun hu=>k6 p0 hu a0)
   let p2:=fun hu=>k102 p1 hu
   let p3:=nn (fun hu=>k343 a2 hu a0 a1 a3 a4)
   let p4:=fun hu=>k75 hu p3
   k7 a1 p2 p4
  have k346:c 4 ≠ 0 → c 40 = 0 → c 25 ≠ 1 → c 15 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k144 hu a1
   let p1:=nn (fun hu=>k345 hu a0 a1 a2 a4)
   let p2:=fun hu=>k269 p1 hu
   let p3:=nn (fun hu=>k23 hu a3 p2)
   let p4:=fun hu=>k192 p3 hu
   let p5:=fun hu=>k103 p1 hu
   let p6:=nn (fun hu=>k7 a0 hu p5)
   let p7:=fun hu=>k265 p6 hu
   let p8:=nn (fun hu=>k47 p4 p7 hu)
   let p9:=fun hu=>k183 hu p8
   let p10:=nn (fun hu=>k5 p0 hu p9)
   let p11:=fun hu=>k195 hu p3
   let p12:=fun hu=>k287 hu a1
   let p13:=fun hu=>k74 p6 hu
   let p14:=nn (fun hu=>k34 p12 p13 hu)
   let p15:=fun hu=>k111 hu p14
   let p16:=nn (fun hu=>k11 p11 hu p15)
   k190 p10 p16
  have k347:c 24 = 1 → c 11 ≠ 2 → c 40 ≠ 2 → c 37 ≠ 0 → c 41 ≠ 0 → c 30 ≠ 0 → c 28 ≠ 2 → c 0 ≠ 1 → c 16 ≠ 0 → c 43 ≠ 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=nn (fun hu=>k45 a5 p0 hu)
   let p2:=fun hu=>k282 p1 hu
   let p3:=nn (fun hu=>k339 a1 hu p2 a3 a4 a6 a7 a8 a10)
   let p4:=fun hu=>k113 p3 hu
   let p5:=nn (fun hu=>k61 hu p4 a2)
   let p6:=fun hu=>k144 hu p5
   let p7:=fun hu=>k151 a0 hu
   let p8:=fun hu=>k129 hu a0
   let p9:=nn (fun hu=>k346 hu p5 p7 p8 a9)
   let p10:=fun hu=>k184 p9 hu
   let p11:=nn (fun hu=>k38 p10 p7 hu)
   let p12:=fun hu=>k164 hu p11
   let p13:=nn (fun hu=>k5 p6 hu p12)
   let p14:=fun hu=>k190 p13 hu
   let p15:=fun hu=>k182 p13 hu
   let p16:=nn (fun hu=>k336 p9 p15 p8 hu a9)
   let p17:=fun hu=>k111 hu p16
   let p18:=nn (fun hu=>k11 hu p14 p17)
   let p19:=fun hu=>k264 p9 hu
   let p20:=nn (fun hu=>k47 p19 p15 hu)
   let p21:=fun hu=>k194 hu p20
   let p22:=nn (fun hu=>k23 hu p8 p21)
   k195 p18 p22
  have k348:c 26 = 0 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k250 hu a0
   let p1:=fun hu=>k177 hu a2
   let p2:=nn (fun hu=>k16 p0 hu p1)
   let p3:=fun hu=>k228 p2 hu
   let p4:=fun hu=>k143 hu a1
   let p5:=nn (fun hu=>k20 hu p3 p4)
   let p6:=fun hu=>k170 p5 hu
   let p7:=fun hu=>k242 p5 hu
   let p8:=fun hu=>k299 hu
   let p9:=fun hu=>k262 p2 hu
   let p10:=nn (fun hu=>k35 p8 p9 hu)
   let p11:=fun hu=>k93 p10 hu
   let p12:=nn (fun hu=>k44 p7 hu p11)
   let p13:=nn (fun hu=>k316 p12 hu)
   let p14:=fun hu=>k127 p13 hu
   let p15:=nn (fun hu=>k51 p6 hu p14)
   let p16:=fun hu=>k119 hu p15
   let p17:=fun hu=>k139 hu p15
   let p18:=fun hu=>k180 hu a1
   let p19:=nn (fun hu=>k13 hu p17 p18)
   let p20:=fun hu=>k209 p19 hu
   let p21:=fun hu=>k296 hu
   let p22:=fun hu=>k236 a0 hu
   let p23:=fun hu=>k258 hu a2
   let p24:=nn (fun hu=>k49 p22 hu p23)
   let p25:=fun hu=>k104 hu p24
   let p26:=nn (fun hu=>k15 p21 p25 hu)
   let p27:=fun hu=>k77 p26 hu
   let p28:=fun hu=>k218 hu p24
   let p29:=fun hu=>k342 hu p20 p27 p28
   let p30:=fun hu=>k131 hu a0
   let p31:=nn (fun hu=>k344 hu p29 p20 p16 p28 p30)
   let p32:=fun hu=>k72 p31 hu
   let p33:=nn (fun hu=>k30 hu p16 p32)
   let p34:=fun hu=>k249 hu p31
   let p35:=fun hu=>k244 p19 hu
   let p36:=fun hu=>k214 p13 hu
   let p37:=fun hu=>k331 hu a1 a2
   let p38:=fun hu=>k175 hu a1
   let p39:=fun hu=>k338 hu p35 p20 p16 p36 p27 p28 p30 p37 p38
   let p40:=fun hu=>k300 hu
   let p41:=fun hu=>k298 hu
   let p42:=fun hu=>k97 hu p12
   let p43:=nn (fun hu=>k12 p41 p42 hu)
   let p44:=fun hu=>k165 hu p43
   let p45:=nn (fun hu=>k4 hu p40 p44)
   let p46:=fun hu=>k134 p45 hu
   let p47:=fun hu=>k347 hu p34 p39 p35 p20 p46 p27 p28 p30 p37 p38
   let p48:=nn (fun hu=>k36 hu p47 p36)
   k122 p33 p48
  have k349:c 42 ≠ 2 → c 42 ≠ 1 → c 37 ≠ 1 → c 5 ≠ 2 → c 0 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k65 hu a1 a0)
   let p1:=fun hu=>k233 hu p0
   let p2:=fun hu=>k321 hu p1 a0
   let p3:=fun hu=>k322 hu a0
   k329 a3 p2 p1 p3 a2 a4 a5
  have k350:c 4 = 0 → c 15 ≠ 0 → c 22 ≠ 1 → c 3 ≠ 1 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k101 hu a0
   let p1:=nn (fun hu=>k6 p0 a3 hu)
   let p2:=fun hu=>k269 p1 hu
   let p3:=nn (fun hu=>k23 a1 hu p2)
   let p4:=fun hu=>k196 hu p3
   let p5:=fun hu=>k73 a0 hu
   let p6:=nn (fun hu=>k34 p5 a2 hu)
   let p7:=fun hu=>k111 hu p6
   let p8:=nn (fun hu=>k11 hu p4 p7)
   let p9:=fun hu=>k189 hu p8
   let p10:=fun hu=>k264 a0 hu
   let p11:=fun hu=>k193 p3 hu
   let p12:=nn (fun hu=>k47 p10 p11 hu)
   let p13:=fun hu=>k183 hu p12
   k5 p9 a4 p13
  have k351:c 15 = 1 → c 4 ≠ 0 → c 25 ≠ 0 → c 22 ≠ 1 → c 2 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k196 hu a0
   let p1:=fun hu=>k154 a0 hu
   let p2:=nn (fun hu=>k66 hu p1 a5)
   let p3:=fun hu=>k273 hu p2
   let p4:=nn (fun hu=>k34 p3 a3 hu)
   let p5:=fun hu=>k111 hu p4
   let p6:=nn (fun hu=>k11 hu p0 p5)
   let p7:=fun hu=>k189 hu p6
   let p8:=nn (fun hu=>k5 p7 a4 hu)
   let p9:=fun hu=>k75 hu p4
   let p10:=nn (fun hu=>k7 a1 hu p9)
   let p11:=fun hu=>k185 p10 hu
   let p12:=nn (fun hu=>k38 a2 p11 hu)
   k164 p8 p12
  have k352:c 4 = 1 → c 3 ≠ 2 → c 15 ≠ 1 → c 25 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k334 a0 hu a2 a1)
   let p1:=fun hu=>k181 hu p0
   let p2:=fun hu=>k185 a0 hu
   let p3:=nn (fun hu=>k38 a3 p2 hu)
   let p4:=fun hu=>k164 hu p3
   k5 p1 a4 p4
  have k353:c 15 = 0 → c 4 ≠ 0 → c 40 = 1 → c 25 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=nn (fun hu=>k66 p0 hu a4)
   let p2:=fun hu=>k99 hu p1
   let p3:=nn (fun hu=>k38 hu p2 a3)
   let p4:=fun hu=>k162 hu p3
   let p5:=fun hu=>k145 hu a2
   let p6:=nn (fun hu=>k5 p4 p5 hu)
   let p7:=fun hu=>k192 a0 hu
   let p8:=fun hu=>k267 hu a0
   let p9:=fun hu=>k260 hu a2
   let p10:=nn (fun hu=>k6 p8 p9 hu)
   let p11:=fun hu=>k103 p10 hu
   let p12:=nn (fun hu=>k7 a1 hu p11)
   let p13:=fun hu=>k265 p12 hu
   let p14:=nn (fun hu=>k47 p7 p13 hu)
   k183 p6 p14
  have k354:c 4 ≠ 0 → c 40 = 1 → c 24 = 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k152 a2 hu
   let p1:=fun hu=>k353 hu a0 a1 p0 a3
   let p2:=fun hu=>k130 hu a2
   let p3:=nn (fun hu=>k23 p1 hu p2)
   let p4:=fun hu=>k288 hu a1
   let p5:=fun hu=>k145 hu a1
   let p6:=nn (fun hu=>k351 p3 a0 hu p4 p5 a3)
   let p7:=fun hu=>k154 p3 hu
   let p8:=nn (fun hu=>k66 hu p7 a3)
   k98 p6 p8
  have k355:c 40 = 1 → c 24 = 2 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k354 hu a0 a1 a2)
   let p1:=fun hu=>k288 hu a0
   let p2:=fun hu=>k260 hu a0
   let p3:=fun hu=>k145 hu a0
   let p4:=nn (fun hu=>k350 p0 hu p1 p2 p3)
   let p5:=fun hu=>k153 p4 hu
   let p6:=fun hu=>k184 p0 hu
   let p7:=fun hu=>k152 a1 hu
   let p8:=nn (fun hu=>k38 p6 hu p7)
   let p9:=fun hu=>k99 p8 hu
   k66 p5 p9 a2
  have k356:c 4 = 0 → c 2 ≠ 0 → c 25 ≠ 2 → c 15 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k184 a0 hu
   let p1:=nn (fun hu=>k38 p0 hu a2)
   let p2:=fun hu=>k99 p1 hu
   let p3:=nn (fun hu=>k66 hu p2 a4)
   let p4:=fun hu=>k153 hu p3
   let p5:=nn (fun hu=>k23 p4 hu a3)
   let p6:=fun hu=>k264 a0 hu
   let p7:=fun hu=>k163 hu p1
   let p8:=nn (fun hu=>k5 a1 p7 hu)
   let p9:=fun hu=>k183 p8 hu
   let p10:=nn (fun hu=>k47 p6 hu p9)
   k193 p5 p10
  have k357:c 25 = 1 → c 4 ≠ 0 → c 3 ≠ 0 → c 15 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k185 hu a0
   let p1:=nn (fun hu=>k7 a1 p0 hu)
   let p2:=fun hu=>k103 hu p1
   let p3:=nn (fun hu=>k6 a2 hu p2)
   let p4:=fun hu=>k99 a0 hu
   let p5:=nn (fun hu=>k66 hu p4 a4)
   let p6:=fun hu=>k153 hu p5
   let p7:=nn (fun hu=>k23 p6 hu a3)
   k268 p3 p7
  have k358:c 24 = 2 → c 40 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k355 hu a0 a2
   let p1:=nn (fun hu=>k61 hu p0 a1)
   let p2:=fun hu=>k144 hu p1
   let p3:=fun hu=>k152 a0 hu
   let p4:=fun hu=>k130 hu a0
   let p5:=fun hu=>k356 hu p2 p3 p4 a2
   let p6:=fun hu=>k259 hu p1
   let p7:=fun hu=>k357 hu p5 p6 p4 a2
   let p8:=nn (fun hu=>k346 p5 p1 p7 hu a2)
   let p9:=nn (fun hu=>k38 hu p7 p3)
   let p10:=fun hu=>k98 p9 hu
   let p11:=nn (fun hu=>k66 p10 hu a2)
   k154 p8 p11
  have k359:c 19 = 2 → c 41 ≠ 0 → c 36 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 a0 hu
   let p1:=nn (fun hu=>k51 hu a2 p0)
   let p2:=fun hu=>k138 hu p1
   let p3:=fun hu=>k91 a0 hu
   let p4:=nn (fun hu=>k63 a1 hu p3)
   let p5:=fun hu=>k210 hu p4
   k13 p2 p5 a3
  have k360:c 4 = 2 → c 22 ≠ 1 → c 25 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k75 a0 hu
   let p1:=nn (fun hu=>k34 hu a1 p0)
   let p2:=fun hu=>k273 p1 hu
   let p3:=fun hu=>k186 a0 hu
   let p4:=nn (fun hu=>k38 a2 hu p3)
   let p5:=fun hu=>k99 p4 hu
   k66 p2 p5 a3
  have k361:c 40 = 1 → c 24 = 0 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k128 hu a1
   let p1:=fun hu=>k288 hu a0
   let p2:=fun hu=>k260 hu a0
   let p3:=fun hu=>k145 hu a0
   let p4:=fun hu=>k350 hu p0 p1 p2 p3
   let p5:=fun hu=>k150 a1 hu
   let p6:=fun hu=>k360 hu p1 p5 a2
   let p7:=nn (fun hu=>k7 p4 hu p6)
   let p8:=fun hu=>k351 hu p4 p5 p1 p3 a2
   let p9:=nn (fun hu=>k23 p0 p8 hu)
   let p10:=fun hu=>k269 hu p9
   k352 p7 p10 p8 p5 p3
  have k362:c 0 = 2 → c 11 ≠ 0 → c 19 ≠ 0 → c 36 ≠ 1 → c 16 ≠ 1 → c 8 ≠ 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k278 a0 hu
   let p1:=nn (fun hu=>k25 hu a4 p0)
   let p2:=fun hu=>k86 hu p1
   let p3:=fun hu=>k167 p1 hu
   let p4:=nn (fun hu=>k56 p3 hu a6)
   let p5:=fun hu=>k148 hu p4
   let p6:=nn (fun hu=>k17 a1 p5 hu)
   let p7:=fun hu=>k249 p6 hu
   let p8:=nn (fun hu=>k21 p2 hu p7)
   let p9:=fun hu=>k71 p8 hu
   let p10:=nn (fun hu=>k30 a2 p9 hu)
   let p11:=fun hu=>k107 hu p8
   let p12:=fun hu=>k200 a0 hu
   let p13:=nn (fun hu=>k9 hu p11 p12)
   let p14:=fun hu=>k293 p13 hu
   k359 p10 p14 a3 a5
  have k363:c 42 = 2 → c 18 ≠ 2 → c 20 ≠ 0 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k301 hu
   let p1:=fun hu=>k235 hu a0
   let p2:=nn (fun hu=>k32 a2 hu p1)
   let p3:=fun hu=>k225 hu p2
   let p4:=nn (fun hu=>k28 hu p3 a1)
   let p5:=fun hu=>k207 hu p4
   let p6:=fun hu=>k292 hu a0
   let p7:=nn (fun hu=>k27 p5 hu p6)
   let p8:=fun hu=>k159 p7 hu
   let p9:=fun hu=>k221 p4 hu
   let p10:=nn (fun hu=>k42 p9 a3 hu)
   let p11:=fun hu=>k82 p10 hu
   k50 p0 p8 p11
  have k364:c 42 = 0 → c 39 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k83 hu a0
   let p1:=nn (fun hu=>k60 p0 hu a1)
   let p2:=fun hu=>k281 hu p1
   let p3:=fun hu=>k156 hu a0
   let p4:=fun hu=>k302 hu
   let p5:=nn (fun hu=>k33 p3 p4 hu)
   let p6:=fun hu=>k188 p5 hu
   k45 a2 p2 p6
  have k365:c 39 ≠ 2 → c 42 ≠ 2 → c 37 ≠ 1 → c 20 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k364 hu a0 a4
   let p1:=nn (fun hu=>k65 p0 hu a1)
   let p2:=fun hu=>k84 hu p1
   let p3:=nn (fun hu=>k60 hu p2 a0)
   let p4:=fun hu=>k239 hu p3
   let p5:=fun hu=>k234 hu p1
   let p6:=nn (fun hu=>k32 a3 p5 hu)
   let p7:=fun hu=>k232 p6 hu
   k52 p4 a2 p7
  have k366:c 41 = 0 → c 28 ≠ 1 → c 5 ≠ 1 → c 11 ≠ 0 → c 30 ≠ 0 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k209 hu a0
   let p1:=fun hu=>k180 hu a5
   let p2:=nn (fun hu=>k13 p0 hu p1)
   let p3:=fun hu=>k245 p2 hu
   let p4:=fun hu=>k293 hu a0
   let p5:=nn (fun hu=>k9 p4 a2 hu)
   let p6:=fun hu=>k255 p5 hu
   let p7:=fun hu=>k78 hu a0
   let p8:=fun hu=>k363 hu p6 p7 a1
   let p9:=nn (fun hu=>k365 hu p8 p3 p7 a4)
   let p10:=fun hu=>k241 hu p9
   let p11:=nn (fun hu=>k52 hu p3 p10)
   let p12:=fun hu=>k270 p11 hu
   let p13:=fun hu=>k286 hu p9
   let p14:=nn (fun hu=>k17 a3 hu p13)
   let p15:=fun hu=>k148 p14 hu
   let p16:=fun hu=>k175 hu a5
   k56 p12 p15 p16
  have k367:c 24 = 0 → c 40 ≠ 2 → c 36 ≠ 1 → c 26 = 1 → c 43 ≠ 2 → c 44 = 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k361 hu a0 a4
   let p1:=nn (fun hu=>k61 hu p0 a1)
   let p2:=fun hu=>k112 hu p1
   let p3:=fun hu=>k122 hu a0
   let p4:=fun hu=>k237 a3 hu
   let p5:=nn (fun hu=>k49 hu p4 a6)
   let p6:=fun hu=>k217 hu p5
   let p7:=fun hu=>k132 hu a3
   let p8:=fun hu=>k180 hu a5
   let p9:=fun hu=>k175 hu a5
   let p10:=fun hu=>k362 hu p2 p3 a2 p7 p8 p9
   let p11:=nn (fun hu=>k2 p6 hu p10)
   let p12:=fun hu=>k202 p11 hu
   let p13:=fun hu=>k199 p11 hu
   let p14:=fun hu=>k115 a0 hu
   let p15:=fun hu=>k366 hu p12 p13 p2 p14 a5
   let p16:=fun hu=>k359 hu p15 a2 p8
   let p17:=nn (fun hu=>k30 p3 hu p16)
   let p18:=fun hu=>k71 hu p17
   let p19:=fun hu=>k90 p17 hu
   let p20:=nn (fun hu=>k63 p15 p19 hu)
   let p21:=fun hu=>k295 hu p20
   let p22:=nn (fun hu=>k307 a3 hu p18 p21 a6)
   let p23:=fun hu=>k167 p22 hu
   let p24:=nn (fun hu=>k56 p23 hu p9)
   let p25:=fun hu=>k148 hu p24
   let p26:=fun hu=>k86 hu p22
   let p27:=nn (fun hu=>k21 p26 p18 hu)
   let p28:=fun hu=>k249 hu p27
   k17 p2 p25 p28
  have k368:c 5 ≠ 2 → c 5 ≠ 0 → c 14 ≠ 2 → c 26 = 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k9 a1 hu a0)
   let p1:=fun hu=>k107 p0 hu
   let p2:=nn (fun hu=>k21 hu p1 a2)
   let p3:=nn (fun hu=>k307 a3 hu p1 a0 a4)
   k86 p2 p3
  have k369:c 30 ≠ 0 → c 24 = 1 → c 36 ≠ 1 → c 26 = 1 → c 8 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k237 a3 hu
   let p1:=nn (fun hu=>k49 hu p0 a5)
   let p2:=fun hu=>k217 hu p1
   let p3:=fun hu=>k300 hu
   let p4:=fun hu=>k116 a1 hu
   let p5:=nn (fun hu=>k45 a0 p4 hu)
   let p6:=fun hu=>k135 hu p5
   let p7:=nn (fun hu=>k4 hu p3 p6)
   let p8:=fun hu=>k215 p7 hu
   let p9:=fun hu=>k213 hu a1
   let p10:=nn (fun hu=>k19 p8 p9 hu)
   let p11:=fun hu=>k127 p10 hu
   let p12:=nn (fun hu=>k51 hu a2 p11)
   let p13:=fun hu=>k118 hu p12
   let p14:=fun hu=>k123 hu a1
   let p15:=nn (fun hu=>k30 p13 p14 hu)
   let p16:=nn (fun hu=>k359 p15 hu a2 a4)
   let p17:=fun hu=>k293 hu p16
   let p18:=fun hu=>k72 hu p15
   let p19:=nn (fun hu=>k368 hu p17 p18 a3 a5)
   let p20:=fun hu=>k200 hu p19
   let p21:=nn (fun hu=>k2 p2 hu p20)
   let p22:=fun hu=>k282 p5 hu
   let p23:=fun hu=>k138 hu p12
   let p24:=nn (fun hu=>k13 p23 hu a4)
   let p25:=fun hu=>k245 p24 hu
   let p26:=fun hu=>k78 hu p16
   let p27:=nn (fun hu=>k365 p22 hu p25 p26 a0)
   let p28:=fun hu=>k255 p19 hu
   let p29:=nn (fun hu=>k363 p27 p28 p26 hu)
   k202 p21 p29
  have k370:c 5 = 2 → c 11 ≠ 2 → c 41 ≠ 0 → c 14 ≠ 0 → c 42 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k295 a0 hu
   let p1:=nn (fun hu=>k63 a2 hu p0)
   let p2:=fun hu=>k79 hu p1
   let p3:=fun hu=>k210 hu p1
   let p4:=fun hu=>k180 hu a5
   let p5:=nn (fun hu=>k13 hu p3 p4)
   let p6:=fun hu=>k244 p5 hu
   let p7:=fun hu=>k108 a0 hu
   let p8:=nn (fun hu=>k21 a3 hu p7)
   let p9:=fun hu=>k248 hu p8
   let p10:=nn (fun hu=>k17 hu p9 a1)
   let p11:=fun hu=>k147 p10 hu
   let p12:=fun hu=>k175 hu a5
   let p13:=nn (fun hu=>k56 p11 hu p12)
   let p14:=fun hu=>k271 hu p13
   let p15:=nn (fun hu=>k52 p6 p14 hu)
   let p16:=fun hu=>k232 hu p15
   let p17:=nn (fun hu=>k32 hu p2 p16)
   let p18:=nn (fun hu=>k325 p13 p6 hu a1)
   let p19:=fun hu=>k84 p18 hu
   let p20:=nn (fun hu=>k65 hu p19 a4)
   k233 p17 p20
  have k371:c 11 ≠ 2 → c 41 ≠ 0 → c 14 ≠ 0 → c 42 ≠ 2 → c 26 = 1 → c 44 = 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k370 hu a0 a1 a2 a3 a5
   let p1:=fun hu=>k326 hu p0 a4 a0 a6
   let p2:=fun hu=>k175 hu a5
   let p3:=nn (fun hu=>k56 p1 hu p2)
   let p4:=fun hu=>k271 hu p3
   let p5:=fun hu=>k237 a4 hu
   let p6:=nn (fun hu=>k49 hu p5 a6)
   let p7:=fun hu=>k217 hu p6
   let p8:=fun hu=>k180 hu a5
   let p9:=nn (fun hu=>k349 a3 hu p4 p0 p7 p8)
   let p10:=fun hu=>k84 hu p9
   let p11:=nn (fun hu=>k325 p3 hu p10 a0)
   let p12:=fun hu=>k230 hu p11
   let p13:=fun hu=>k321 hu p12 a3
   let p14:=fun hu=>k322 hu a3
   k329 p0 p13 p12 p14 p4 p7 p8
  have k372:c 24 = 1 → c 36 ≠ 1 → c 26 = 1 → c 44 = 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k123 hu a0
   let p1:=fun hu=>k213 hu a0
   let p2:=fun hu=>k180 hu a3
   let p3:=nn (fun hu=>k369 hu a0 a1 a2 p2 a4)
   let p4:=fun hu=>k134 hu p3
   let p5:=fun hu=>k300 hu
   let p6:=nn (fun hu=>k4 p4 p5 hu)
   let p7:=fun hu=>k216 p6 hu
   let p8:=nn (fun hu=>k19 hu p1 p7)
   let p9:=fun hu=>k125 p8 hu
   let p10:=nn (fun hu=>k51 p9 a1 hu)
   let p11:=fun hu=>k120 hu p10
   let p12:=nn (fun hu=>k30 hu p0 p11)
   let p13:=fun hu=>k89 p12 hu
   let p14:=fun hu=>k187 hu p3
   let p15:=fun hu=>k302 hu
   let p16:=nn (fun hu=>k33 p14 p15 hu)
   let p17:=fun hu=>k157 p16 hu
   let p18:=fun hu=>k280 p3 hu
   let p19:=fun hu=>k70 hu p12
   let p20:=nn (fun hu=>k371 hu p13 p19 p17 a2 a3 a4)
   let p21:=fun hu=>k286 p20 hu
   let p22:=nn (fun hu=>k60 p18 hu p21)
   let p23:=fun hu=>k84 p22 hu
   let p24:=fun hu=>k240 hu p22
   let p25:=fun hu=>k237 a2 hu
   let p26:=nn (fun hu=>k49 hu p25 a4)
   let p27:=fun hu=>k217 hu p26
   let p28:=nn (fun hu=>k349 p17 p23 p24 hu p27 p2)
   let p29:=fun hu=>k295 p28 hu
   let p30:=nn (fun hu=>k63 p13 hu p29)
   let p31:=fun hu=>k210 hu p30
   let p32:=nn (fun hu=>k13 hu p31 p2)
   let p33:=fun hu=>k244 p32 hu
   let p34:=nn (fun hu=>k65 hu p23 p17)
   let p35:=fun hu=>k233 hu p34
   let p36:=fun hu=>k79 hu p30
   let p37:=nn (fun hu=>k32 p35 p36 hu)
   let p38:=fun hu=>k232 p37 hu
   k52 p33 p24 p38
  have k373:c 4 = 1 → c 22 ≠ 2 → c 3 ≠ 2 → c 25 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k74 a0 hu
   let p1:=nn (fun hu=>k34 hu p0 a1)
   let p2:=fun hu=>k273 p1 hu
   let p3:=nn (fun hu=>k66 p2 hu a4)
   let p4:=fun hu=>k154 hu p3
   let p5:=nn (fun hu=>k352 a0 a2 p4 a3 hu)
   let p6:=nn (fun hu=>k337 a0 hu p4 a1 a2)
   k190 p5 p6
  have k374:c 4 = 2 → c 2 ≠ 2 → c 25 ≠ 0 → c 15 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k186 a0 hu
   let p1:=nn (fun hu=>k38 a2 hu p0)
   let p2:=fun hu=>k163 hu p1
   let p3:=nn (fun hu=>k5 hu p2 a1)
   let p4:=fun hu=>k181 p3 hu
   let p5:=fun hu=>k266 a0 hu
   let p6:=nn (fun hu=>k47 p4 hu p5)
   let p7:=fun hu=>k193 hu p6
   let p8:=fun hu=>k189 p3 hu
   let p9:=nn (fun hu=>k360 a0 hu a2 a4)
   let p10:=fun hu=>k110 hu p9
   let p11:=nn (fun hu=>k11 p8 p10 hu)
   let p12:=fun hu=>k197 p11 hu
   k23 a3 p7 p12
  have k375:c 24 = 0 → c 36 ≠ 1 → c 26 = 1 → c 43 ≠ 2 → c 44 = 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k367 a0 hu a1 a2 a3 a4 a5)
   let p1:=fun hu=>k289 hu p0
   let p2:=fun hu=>k261 hu p0
   let p3:=fun hu=>k150 a0 hu
   let p4:=fun hu=>k373 hu p1 p2 p3 a3
   let p5:=fun hu=>k146 hu p0
   let p6:=fun hu=>k128 hu a0
   let p7:=fun hu=>k374 hu p5 p3 p6 a3
   let p8:=nn (fun hu=>k7 hu p4 p7)
   let p9:=fun hu=>k101 hu p8
   let p10:=nn (fun hu=>k6 p9 hu p2)
   let p11:=fun hu=>k268 p10 hu
   let p12:=nn (fun hu=>k336 p8 hu p11 p1 a3)
   let p13:=fun hu=>k182 hu p12
   let p14:=nn (fun hu=>k5 hu p13 p5)
   let p15:=fun hu=>k73 p8 hu
   let p16:=nn (fun hu=>k34 p15 hu p1)
   let p17:=fun hu=>k110 hu p16
   let p18:=nn (fun hu=>k23 p6 p11 hu)
   let p19:=fun hu=>k197 hu p18
   let p20:=nn (fun hu=>k11 hu p17 p19)
   k189 p14 p20
  have k376:c 4 = 0 → c 22 ≠ 2 → c 3 ≠ 2 → c 15 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k101 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a2)
   let p2:=fun hu=>k268 p1 hu
   let p3:=nn (fun hu=>k23 hu p2 a3)
   let p4:=fun hu=>k73 a0 hu
   let p5:=nn (fun hu=>k34 p4 hu a1)
   let p6:=fun hu=>k274 p5 hu
   let p7:=nn (fun hu=>k66 hu p6 a4)
   k153 p3 p7
  have k377:c 22 = 1 → c 4 ≠ 0 → c 2 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k74 hu a0
   let p1:=nn (fun hu=>k7 a1 p0 hu)
   let p2:=fun hu=>k274 a0 hu
   let p3:=nn (fun hu=>k66 hu p2 a3)
   let p4:=fun hu=>k98 hu p3
   let p5:=fun hu=>k153 hu p3
   k374 p1 a2 p4 p5 a3
  have k378:c 44 = 2 → c 45 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k348 hu a0 a1
   let p1:=fun hu=>k206 hu a0
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k251 hu p2
   let p4:=fun hu=>k177 hu a1
   let p5:=nn (fun hu=>k16 hu p3 p4)
   let p6:=fun hu=>k227 p5 hu
   let p7:=fun hu=>k143 hu a0
   let p8:=nn (fun hu=>k20 p6 hu p7)
   let p9:=fun hu=>k171 p8 hu
   let p10:=fun hu=>k331 hu a0 a1
   let p11:=fun hu=>k258 hu a1
   let p12:=fun hu=>k375 hu p9 p2 p10 a0 p11
   let p13:=fun hu=>k372 hu p9 p2 a0 p11
   let p14:=nn (fun hu=>k36 p12 p13 hu)
   let p15:=nn (fun hu=>k358 p14 hu p10)
   let p16:=fun hu=>k289 hu p15
   let p17:=fun hu=>k261 hu p15
   let p18:=fun hu=>k130 hu p14
   let p19:=fun hu=>k376 hu p16 p17 p18 p10
   let p20:=fun hu=>k146 hu p15
   let p21:=fun hu=>k377 hu p19 p20 p10
   let p22:=nn (fun hu=>k34 hu p21 p16)
   let p23:=fun hu=>k273 p22 hu
   let p24:=nn (fun hu=>k66 p23 hu p10)
   let p25:=fun hu=>k154 hu p24
   let p26:=nn (fun hu=>k23 hu p25 p18)
   let p27:=fun hu=>k192 p26 hu
   let p28:=fun hu=>k334 hu p27 p25 p17
   let p29:=nn (fun hu=>k7 p19 p28 hu)
   let p30:=fun hu=>k99 hu p24
   let p31:=fun hu=>k335 hu p30 p25 p16 p17 p10
   let p32:=nn (fun hu=>k5 p31 hu p20)
   let p33:=fun hu=>k182 p32 hu
   let p34:=nn (fun hu=>k47 p27 p33 hu)
   k266 p29 p34
  have k379:c 4 ≠ 0 → c 40 = 2 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k146 hu a1
   let p1:=fun hu=>k377 hu a0 p0 a2
   let p2:=fun hu=>k289 hu a1
   let p3:=nn (fun hu=>k34 hu p1 p2)
   let p4:=fun hu=>k273 p3 hu
   let p5:=nn (fun hu=>k66 p4 hu a2)
   let p6:=fun hu=>k154 hu p5
   let p7:=fun hu=>k109 hu p3
   let p8:=fun hu=>k99 hu p5
   let p9:=fun hu=>k261 hu a1
   let p10:=fun hu=>k335 hu p8 p6 p2 p9 a2
   let p11:=nn (fun hu=>k5 p10 hu p0)
   let p12:=fun hu=>k190 p11 hu
   let p13:=nn (fun hu=>k11 p7 p12 hu)
   let p14:=fun hu=>k197 p13 hu
   let p15:=nn (fun hu=>k23 hu p6 p14)
   let p16:=fun hu=>k182 p11 hu
   let p17:=fun hu=>k337 hu p12 p6 p2 p9
   let p18:=nn (fun hu=>k7 a0 p17 hu)
   let p19:=fun hu=>k266 p18 hu
   let p20:=nn (fun hu=>k47 hu p16 p19)
   k192 p15 p20
  have k380:c 40 = 2 → c 43 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k379 hu a0 a1)
   let p1:=fun hu=>k73 p0 hu
   let p2:=fun hu=>k289 hu a0
   let p3:=nn (fun hu=>k34 p1 hu p2)
   let p4:=fun hu=>k110 hu p3
   let p5:=fun hu=>k261 hu a0
   let p6:=nn (fun hu=>k376 p0 p2 p5 hu a1)
   let p7:=fun hu=>k197 hu p6
   let p8:=nn (fun hu=>k11 hu p4 p7)
   let p9:=fun hu=>k189 hu p8
   let p10:=fun hu=>k24 hu p6
   let p11:=nn (fun hu=>k336 p0 hu p10 p2 a1)
   let p12:=fun hu=>k182 hu p11
   let p13:=fun hu=>k146 hu a0
   k5 p9 p12 p13
  have k381:c 14 = 0 → c 5 ≠ 2 → c 26 = 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k86 a0 hu
   let p1:=fun hu=>k22 a0 hu
   k307 a2 p0 p1 a1 a3
  have k382:c 11 = 2 → c 42 ≠ 2 → c 37 ≠ 2 → c 38 ≠ 0 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=fun hu=>k149 a0 hu
   let p2:=nn (fun hu=>k56 a3 hu p1)
   let p3:=fun hu=>k271 hu p2
   let p4:=nn (fun hu=>k365 p0 a1 p3 hu a4)
   let p5:=nn (fun hu=>k52 hu p3 a2)
   k230 p4 p5
  have k383:c 11 = 1 → c 14 ≠ 2 → c 38 ≠ 0 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k21 hu p0 a1)
   let p2:=fun hu=>k86 p1 hu
   let p3:=fun hu=>k148 a0 hu
   let p4:=nn (fun hu=>k56 a2 p3 hu)
   let p5:=fun hu=>k169 hu p4
   k25 p2 a3 p5
  have k384:c 11 = 2 → c 41 = 0 → c 38 ≠ 0 → c 26 = 1 → c 30 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=fun hu=>k149 a0 hu
   let p2:=nn (fun hu=>k56 a2 hu p1)
   let p3:=fun hu=>k271 hu p2
   let p4:=fun hu=>k78 hu a1
   let p5:=nn (fun hu=>k365 p0 hu p3 p4 a4)
   let p6:=fun hu=>k293 hu a1
   let p7:=fun hu=>k249 a0 hu
   let p8:=nn (fun hu=>k368 hu p6 p7 a3 a5)
   let p9:=fun hu=>k255 p8 hu
   let p10:=fun hu=>k237 a3 hu
   let p11:=nn (fun hu=>k49 hu p10 a5)
   let p12:=fun hu=>k217 hu p11
   let p13:=fun hu=>k200 hu p8
   let p14:=nn (fun hu=>k2 p12 hu p13)
   let p15:=fun hu=>k202 p14 hu
   k363 p5 p9 p4 p15
  have k385:c 42 = 2 → c 37 ≠ 2 → c 39 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k85 hu a0
   let p1:=nn (fun hu=>k60 hu a2 p0)
   let p2:=fun hu=>k239 hu p1
   let p3:=fun hu=>k235 hu a0
   let p4:=nn (fun hu=>k32 a3 hu p3)
   let p5:=fun hu=>k231 p4 hu
   k52 p2 p5 a1
  have k386:c 34 = 1 → c 19 ≠ 1 → c 16 ≠ 0 → c 14 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k218 hu a0
   let p1:=nn (fun hu=>k344 a3 hu a4 a1 p0 a2)
   let p2:=fun hu=>k296 hu
   let p3:=fun hu=>k104 hu a0
   let p4:=nn (fun hu=>k15 p2 p3 hu)
   let p5:=fun hu=>k77 p4 hu
   k342 p1 a4 p5 p0
  have k387:c 19 ≠ 1 → c 16 ≠ 0 → c 14 ≠ 2 → c 41 ≠ 0 → c 26 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k386 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k49 hu p0 a5)
   let p2:=fun hu=>k217 hu p1
   let p3:=fun hu=>k236 hu p1
   let p4:=nn (fun hu=>k39 p3 a4 hu)
   let p5:=fun hu=>k133 hu p4
   let p6:=nn (fun hu=>k25 a1 hu p5)
   let p7:=fun hu=>k277 hu p6
   let p8:=nn (fun hu=>k2 p2 p7 hu)
   let p9:=nn (fun hu=>k344 a2 hu a3 a0 p7 a1)
   k200 p8 p9
  have k388:c 37 = 1 → c 14 ≠ 2 → c 41 ≠ 0 → c 38 ≠ 2 → c 26 ≠ 1 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k299 hu
   let p1:=fun hu=>k271 a0 hu
   let p2:=nn (fun hu=>k56 hu p1 a3)
   let p3:=fun hu=>k173 p2 hu
   let p4:=fun hu=>k378 hu a5
   let p5:=nn (fun hu=>k67 p3 hu p4)
   let p6:=fun hu=>k142 hu p5
   let p7:=fun hu=>k245 hu a0
   let p8:=fun hu=>k167 hu p2
   let p9:=fun hu=>k258 hu a5
   let p10:=nn (fun hu=>k387 hu p8 a1 a2 a4 p9)
   let p11:=fun hu=>k90 p10 hu
   let p12:=nn (fun hu=>k63 a2 p11 hu)
   let p13:=fun hu=>k211 hu p12
   let p14:=nn (fun hu=>k13 hu p7 p13)
   let p15:=fun hu=>k138 p14 hu
   let p16:=fun hu=>k119 p10 hu
   let p17:=nn (fun hu=>k51 p15 p16 hu)
   let p18:=fun hu=>k172 hu p17
   let p19:=nn (fun hu=>k20 hu p6 p18)
   let p20:=fun hu=>k227 hu p19
   let p21:=fun hu=>k177 hu a5
   let p22:=nn (fun hu=>k16 p20 hu p21)
   let p23:=fun hu=>k262 p22 hu
   let p24:=fun hu=>k242 p19 hu
   let p25:=fun hu=>k127 hu p17
   let p26:=fun hu=>k316 hu p25
   let p27:=nn (fun hu=>k44 p24 p26 hu)
   let p28:=fun hu=>k93 hu p27
   k35 p0 p23 p28
  have k389:c 44 = 1 → c 10 ≠ 2 → c 8 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 hu
   let p1:=fun hu=>k142 hu a0
   let p2:=fun hu=>k179 hu a0
   let p3:=nn (fun hu=>k13 hu p2 a2)
   let p4:=fun hu=>k138 p3 hu
   let p5:=nn (fun hu=>k51 p4 a3 hu)
   let p6:=fun hu=>k172 hu p5
   let p7:=nn (fun hu=>k20 hu p1 p6)
   let p8:=fun hu=>k227 hu p7
   let p9:=nn (fun hu=>k16 p8 hu a1)
   let p10:=fun hu=>k262 p9 hu
   let p11:=fun hu=>k242 p7 hu
   let p12:=fun hu=>k127 hu p5
   let p13:=fun hu=>k316 hu p12
   let p14:=nn (fun hu=>k44 p11 p13 hu)
   let p15:=fun hu=>k93 hu p14
   k35 p0 p10 p15
  have k390:c 37 = 0 → c 8 ≠ 2 → c 38 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k244 hu a0
   let p1:=nn (fun hu=>k13 p0 hu a1)
   let p2:=fun hu=>k179 p1 hu
   let p3:=fun hu=>k270 a0 hu
   let p4:=nn (fun hu=>k56 p3 a2 hu)
   let p5:=fun hu=>k175 p4 hu
   k67 a3 p2 p5
  have k391:c 20 ≠ 0 → c 42 ≠ 2 → c 37 ≠ 0 → c 20 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k32 a0 hu a3)
   let p1:=fun hu=>k231 p0 hu
   let p2:=nn (fun hu=>k52 a2 p1 hu)
   let p3:=nn (fun hu=>k365 hu a1 p1 a0 a4)
   k241 p2 p3
  have k392:c 0 = 0 → c 28 ≠ 1 → c 18 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=nn (fun hu=>k9 p0 hu a3)
   let p2:=fun hu=>k254 p1 hu
   let p3:=fun hu=>k201 a0 hu
   let p4:=nn (fun hu=>k42 p3 a1 hu)
   let p5:=fun hu=>k223 hu p4
   k28 a2 p2 p5
  have k393:c 34 = 2 → c 18 ≠ 0 → c 38 ≠ 1 → c 14 = 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k296 hu
   let p1:=fun hu=>k105 hu a0
   let p2:=nn (fun hu=>k15 p0 hu p1)
   let p3:=fun hu=>k76 p2 hu
   let p4:=fun hu=>k108 hu a3
   let p5:=fun hu=>k392 hu p3 a1 p4
   let p6:=fun hu=>k219 hu a0
   let p7:=nn (fun hu=>k2 p5 hu p6)
   let p8:=fun hu=>k277 p7 hu
   let p9:=fun hu=>k88 a3 hu
   let p10:=nn (fun hu=>k25 hu p8 p9)
   let p11:=fun hu=>k131 p10 hu
   let p12:=fun hu=>k238 hu a0
   let p13:=nn (fun hu=>k39 p11 hu p12)
   let p14:=fun hu=>k205 p13 hu
   let p15:=fun hu=>k167 p10 hu
   let p16:=nn (fun hu=>k56 p15 a2 hu)
   let p17:=fun hu=>k175 p16 hu
   k67 a4 p14 p17
  have k394:c 12 ≠ 2 → c 29 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k19 hu a2 a0)
   let p1:=fun hu=>k94 p0 hu
   let p2:=fun hu=>k316 hu a0
   k44 p1 p2 a1
  have k395:c 40 = 0 → c 24 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k144 hu a0
   let p1:=fun hu=>k151 a1 hu
   let p2:=fun hu=>k129 hu a1
   let p3:=fun hu=>k62 a0 hu
   let p4:=fun hu=>k315 p3 hu
   let p5:=nn (fun hu=>k346 hu a0 p1 p2 p4)
   let p6:=fun hu=>k184 p5 hu
   let p7:=nn (fun hu=>k38 p6 p1 hu)
   let p8:=fun hu=>k164 hu p7
   let p9:=nn (fun hu=>k5 p0 hu p8)
   let p10:=fun hu=>k190 p9 hu
   let p11:=fun hu=>k182 p9 hu
   let p12:=nn (fun hu=>k336 p5 p11 p2 hu p4)
   let p13:=fun hu=>k111 hu p12
   let p14:=nn (fun hu=>k11 hu p10 p13)
   let p15:=fun hu=>k264 p5 hu
   let p16:=nn (fun hu=>k47 p15 p11 hu)
   let p17:=fun hu=>k194 hu p16
   let p18:=nn (fun hu=>k23 hu p2 p17)
   k195 p14 p18
  have k396:c 40 = 2 → c 24 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k305 a1 a0 hu
   k380 a0 p0
  have k397:c 24 = 1 → c 40 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k395 hu a0
   let p1:=fun hu=>k396 hu a0
   k61 p0 a1 p1
  have k398:c 36 = 1 → c 24 ≠ 1 → c 10 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k119 hu a0
   let p1:=nn (fun hu=>k30 hu p0 a3)
   let p2:=fun hu=>k122 p1 hu
   let p3:=nn (fun hu=>k36 p2 a1 hu)
   let p4:=fun hu=>k214 hu p3
   let p5:=nn (fun hu=>k306 a0 p4 hu a2)
   let p6:=fun hu=>k126 hu a0
   let p7:=nn (fun hu=>k394 p4 hu p6)
   k243 p5 p7
  have k399:c 44 = 2 → c 10 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k143 hu a0
   let p1:=nn (fun hu=>k20 hu a2 p0)
   let p2:=fun hu=>k227 hu p1
   let p3:=fun hu=>k297 hu
   let p4:=fun hu=>k378 a0 hu
   let p5:=nn (fun hu=>k69 p3 hu p4)
   let p6:=fun hu=>k176 hu p5
   k16 p2 p6 a1
  have k400:c 44 = 0 → c 14 = 2 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k397 a3 hu)
   let p1:=fun hu=>k113 hu p0
   let p2:=fun hu=>k249 hu a1
   let p3:=nn (fun hu=>k17 hu p1 p2)
   let p4:=fun hu=>k284 p3 hu
   let p5:=fun hu=>k300 hu
   let p6:=fun hu=>k141 hu a0
   let p7:=fun hu=>k171 hu a2
   let p8:=nn (fun hu=>k20 p6 p7 hu)
   let p9:=fun hu=>k243 p8 hu
   let p10:=fun hu=>k126 hu a2
   let p11:=nn (fun hu=>k394 hu p9 p10)
   let p12:=fun hu=>k216 hu p11
   let p13:=nn (fun hu=>k4 hu p5 p12)
   let p14:=fun hu=>k134 p13 hu
   let p15:=fun hu=>k116 a3 hu
   let p16:=nn (fun hu=>k45 p14 p15 hu)
   let p17:=fun hu=>k282 p16 hu
   let p18:=nn (fun hu=>k60 p4 hu p17)
   let p19:=fun hu=>k240 hu p18
   let p20:=fun hu=>k178 hu a0
   let p21:=fun hu=>k139 hu a2
   let p22:=nn (fun hu=>k13 p20 p21 hu)
   let p23:=fun hu=>k246 p22 hu
   let p24:=nn (fun hu=>k52 hu p19 p23)
   let p25:=fun hu=>k230 hu p24
   let p26:=fun hu=>k119 hu a2
   let p27:=fun hu=>k72 a1 hu
   let p28:=nn (fun hu=>k30 hu p26 p27)
   let p29:=fun hu=>k89 p28 hu
   let p30:=fun hu=>k211 p22 hu
   let p31:=nn (fun hu=>k63 p29 hu p30)
   let p32:=fun hu=>k79 hu p31
   let p33:=fun hu=>k364 hu p17 p14
   let p34:=fun hu=>k84 p18 hu
   let p35:=nn (fun hu=>k65 p33 p34 hu)
   let p36:=fun hu=>k235 hu p35
   k32 p25 p32 p36
  have k401:c 44 = 2 → c 14 = 2 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k302 hu
   let p1:=nn (fun hu=>k397 a3 hu)
   let p2:=fun hu=>k113 hu p1
   let p3:=fun hu=>k249 hu a1
   let p4:=nn (fun hu=>k17 hu p2 p3)
   let p5:=fun hu=>k147 p4 hu
   let p6:=fun hu=>k175 hu a0
   let p7:=nn (fun hu=>k56 p5 hu p6)
   let p8:=fun hu=>k139 hu a2
   let p9:=fun hu=>k180 hu a0
   let p10:=nn (fun hu=>k13 hu p8 p9)
   let p11:=fun hu=>k244 p10 hu
   let p12:=nn (fun hu=>k325 p7 p11 hu p3)
   let p13:=fun hu=>k84 p12 hu
   let p14:=fun hu=>k271 hu p7
   let p15:=fun hu=>k108 hu a1
   let p16:=fun hu=>k168 hu p7
   let p17:=fun hu=>k88 a1 hu
   let p18:=nn (fun hu=>k25 hu p16 p17)
   let p19:=fun hu=>k276 hu p18
   let p20:=nn (fun hu=>k349 hu p13 p14 p15 p19 p9)
   let p21:=fun hu=>k157 hu p20
   let p22:=nn (fun hu=>k33 hu p0 p21)
   let p23:=fun hu=>k116 a3 hu
   let p24:=fun hu=>k126 hu a2
   let p25:=fun hu=>k171 hu a2
   let p26:=fun hu=>k143 hu a0
   let p27:=nn (fun hu=>k20 hu p25 p26)
   let p28:=fun hu=>k242 p27 hu
   let p29:=fun hu=>k299 hu
   let p30:=nn (fun hu=>k399 a0 hu p25)
   let p31:=fun hu=>k263 p30 hu
   let p32:=nn (fun hu=>k35 p29 hu p31)
   let p33:=fun hu=>k92 p32 hu
   let p34:=nn (fun hu=>k44 p28 p33 hu)
   let p35:=fun hu=>k96 hu p34
   let p36:=nn (fun hu=>k19 hu p24 p35)
   let p37:=fun hu=>k215 hu p36
   let p38:=fun hu=>k300 hu
   let p39:=nn (fun hu=>k4 p37 p38 hu)
   let p40:=fun hu=>k135 p39 hu
   let p41:=nn (fun hu=>k45 hu p23 p40)
   k187 p22 p41
  have k402:c 18 = 0 → c 37 ≠ 2 → c 38 ≠ 1 → c 44 ≠ 0 → c 41 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=fun hu=>k253 hu a0
   let p2:=nn (fun hu=>k9 p1 hu a5)
   let p3:=fun hu=>k294 p2 hu
   let p4:=nn (fun hu=>k63 a4 p3 hu)
   let p5:=fun hu=>k80 hu p4
   let p6:=nn (fun hu=>k32 p0 hu p5)
   let p7:=fun hu=>k211 hu p4
   let p8:=fun hu=>k390 hu p7 a2 a3
   let p9:=nn (fun hu=>k52 p8 hu a1)
   k231 p6 p9
  have k403:c 10 = 2 → c 34 ≠ 2 → c 26 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k252 a0 hu
   let p1:=nn (fun hu=>k39 hu a2 p0)
   let p2:=fun hu=>k236 p1 hu
   let p3:=fun hu=>k297 hu
   let p4:=fun hu=>k177 a0 hu
   let p5:=nn (fun hu=>k69 p3 hu p4)
   let p6:=fun hu=>k257 hu p5
   k49 p2 p6 a1
  have k404:c 30 ≠ 0 → c 37 ≠ 2 → c 38 ≠ 1 → c 44 ≠ 0 → c 39 ≠ 0 → c 41 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k45 a0 a6 hu)
   let p1:=fun hu=>k282 p0 hu
   let p2:=nn (fun hu=>k60 a4 hu p1)
   let p3:=fun hu=>k240 hu p2
   let p4:=nn (fun hu=>k52 hu p3 a1)
   let p5:=fun hu=>k230 hu p4
   let p6:=fun hu=>k364 hu p1 a0
   let p7:=fun hu=>k84 p2 hu
   let p8:=nn (fun hu=>k65 p6 p7 hu)
   let p9:=fun hu=>k235 hu p8
   let p10:=nn (fun hu=>k32 p5 hu p9)
   let p11:=fun hu=>k79 p10 hu
   let p12:=nn (fun hu=>k390 p4 hu a2 a3)
   let p13:=fun hu=>k211 p12 hu
   k63 a5 p11 p13
  have k405:c 14 = 2 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k397 a2 hu)
   let p1:=fun hu=>k113 hu p0
   let p2:=fun hu=>k249 hu a0
   let p3:=nn (fun hu=>k17 hu p1 p2)
   let p4:=fun hu=>k147 p3 hu
   let p5:=fun hu=>k400 hu a0 a1 a2
   let p6:=fun hu=>k401 hu a0 a1 a2
   let p7:=nn (fun hu=>k67 p5 hu p6)
   let p8:=fun hu=>k174 hu p7
   let p9:=nn (fun hu=>k56 p4 p8 hu)
   let p10:=fun hu=>k272 hu p9
   let p11:=fun hu=>k284 p3 hu
   let p12:=fun hu=>k119 hu a1
   let p13:=fun hu=>k72 a0 hu
   let p14:=nn (fun hu=>k30 hu p12 p13)
   let p15:=fun hu=>k89 p14 hu
   let p16:=fun hu=>k116 a2 hu
   let p17:=nn (fun hu=>k404 hu p10 p8 p5 p11 p15 p16)
   let p18:=fun hu=>k134 hu p17
   let p19:=fun hu=>k300 hu
   let p20:=nn (fun hu=>k4 p18 p19 hu)
   let p21:=fun hu=>k216 p20 hu
   let p22:=fun hu=>k108 hu a0
   let p23:=fun hu=>k402 hu p10 p8 p5 p15 p22
   let p24:=fun hu=>k393 hu p23 p8 a0 p5
   let p25:=fun hu=>k205 hu p7
   let p26:=fun hu=>k403 hu p24 p25
   let p27:=nn (fun hu=>k306 a1 p21 hu p26)
   let p28:=fun hu=>k126 hu a1
   let p29:=nn (fun hu=>k394 p21 hu p28)
   k243 p27 p29
  have k406:c 12 ≠ 2 → c 10 ≠ 2 → c 36 = 1 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k306 a2 a0 hu a1)
   let p1:=nn (fun hu=>k394 a0 hu a3)
   k243 p0 p1
  have k407:c 38 = 2 → c 44 = 1 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 hu
   let p1:=nn (fun hu=>k397 a3 hu)
   let p2:=fun hu=>k113 hu p1
   let p3:=fun hu=>k149 hu a0
   let p4:=nn (fun hu=>k17 hu p2 p3)
   let p5:=fun hu=>k247 p4 hu
   let p6:=fun hu=>k405 hu a2 a3
   let p7:=nn (fun hu=>k21 p5 hu p6)
   let p8:=fun hu=>k87 p7 hu
   let p9:=fun hu=>k169 hu a0
   let p10:=nn (fun hu=>k25 hu p8 p9)
   let p11:=fun hu=>k131 p10 hu
   let p12:=fun hu=>k205 hu a1
   let p13:=nn (fun hu=>k39 p11 p12 hu)
   let p14:=fun hu=>k252 hu p13
   let p15:=fun hu=>k126 hu a2
   let p16:=nn (fun hu=>k406 hu p14 a2 p15)
   let p17:=fun hu=>k216 hu p16
   let p18:=nn (fun hu=>k4 hu p0 p17)
   let p19:=fun hu=>k134 p18 hu
   let p20:=fun hu=>k116 a3 hu
   let p21:=nn (fun hu=>k45 p19 p20 hu)
   let p22:=fun hu=>k282 p21 hu
   let p23:=fun hu=>k284 p4 hu
   let p24:=nn (fun hu=>k60 p23 hu p22)
   let p25:=fun hu=>k240 hu p24
   let p26:=fun hu=>k272 hu a0
   let p27:=fun hu=>k59 hu a0
   let p28:=fun hu=>k68 hu a1
   let p29:=nn (fun hu=>k404 p19 p26 p27 p28 p23 hu p20)
   let p30:=fun hu=>k78 hu p29
   let p31:=nn (fun hu=>k365 p22 hu p25 p30 p19)
   let p32:=fun hu=>k293 hu p29
   let p33:=fun hu=>k107 hu p7
   let p34:=nn (fun hu=>k9 p32 p33 hu)
   let p35:=fun hu=>k255 p34 hu
   let p36:=fun hu=>k276 hu p10
   let p37:=fun hu=>k200 hu p34
   let p38:=nn (fun hu=>k2 p36 hu p37)
   let p39:=fun hu=>k202 p38 hu
   k363 p31 p35 p30 p39
  have k408:c 28 = 1 → c 17 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k28 hu p0 a2)
   let p2:=fun hu=>k207 hu p1
   let p3:=fun hu=>k301 hu
   let p4:=fun hu=>k81 a0 hu
   let p5:=nn (fun hu=>k50 p3 p4 hu)
   let p6:=fun hu=>k160 hu p5
   k27 p2 a1 p6
  have k409:c 28 = 2 → c 0 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k203 hu a0
   let p1:=nn (fun hu=>k2 hu a1 p0)
   let p2:=fun hu=>k217 p1 hu
   let p3:=fun hu=>k296 hu
   let p4:=fun hu=>k77 hu a0
   let p5:=nn (fun hu=>k15 p3 hu p4)
   let p6:=fun hu=>k104 p5 hu
   k49 p2 p6 a2
  have k410:c 26 = 2 → c 37 ≠ 0 → c 16 ≠ 0 → c 26 ≠ 1 → c 14 ≠ 2 → c 8 ≠ 1 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=nn (fun hu=>k387 a6 a2 a4 hu a3 p0)
   let p2:=fun hu=>k293 hu p1
   let p3:=fun hu=>k209 hu p1
   let p4:=nn (fun hu=>k13 p3 a5 hu)
   let p5:=fun hu=>k246 p4 hu
   let p6:=nn (fun hu=>k52 a1 hu p5)
   let p7:=fun hu=>k240 p6 hu
   let p8:=fun hu=>k78 hu p1
   let p9:=fun hu=>k385 hu p5 p7 p8
   let p10:=fun hu=>k322 hu p9
   let p11:=fun hu=>k231 hu p6
   let p12:=nn (fun hu=>k32 p8 p11 hu)
   let p13:=fun hu=>k226 hu p12
   let p14:=fun hu=>k408 hu p10 p13
   let p15:=fun hu=>k133 hu a0
   let p16:=nn (fun hu=>k25 a2 hu p15)
   let p17:=fun hu=>k277 hu p16
   let p18:=fun hu=>k409 hu p17 p0
   let p19:=nn (fun hu=>k42 hu p14 p18)
   let p20:=fun hu=>k221 hu p19
   let p21:=nn (fun hu=>k28 p20 hu p13)
   let p22:=fun hu=>k254 hu p21
   let p23:=fun hu=>k201 hu p19
   let p24:=nn (fun hu=>k2 p23 p17 hu)
   let p25:=fun hu=>k200 p24 hu
   k9 p2 p22 p25
  have k411:c 34 ≠ 2 → c 37 ≠ 0 → c 16 ≠ 0 → c 26 ≠ 1 → c 14 ≠ 2 → c 8 ≠ 1 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k387 a6 a2 a4 hu a3 a0)
   let p1:=fun hu=>k293 hu p0
   let p2:=fun hu=>k209 hu p0
   let p3:=nn (fun hu=>k13 p2 a5 hu)
   let p4:=fun hu=>k246 p3 hu
   let p5:=nn (fun hu=>k52 a1 hu p4)
   let p6:=fun hu=>k240 p5 hu
   let p7:=fun hu=>k78 hu p0
   let p8:=fun hu=>k385 hu p4 p6 p7
   let p9:=fun hu=>k322 hu p8
   let p10:=fun hu=>k231 hu p5
   let p11:=nn (fun hu=>k32 p7 p10 hu)
   let p12:=fun hu=>k226 hu p11
   let p13:=fun hu=>k408 hu p9 p12
   let p14:=fun hu=>k410 hu a1 a2 a3 a4 a5 a6
   let p15:=nn (fun hu=>k39 hu a3 p14)
   let p16:=fun hu=>k236 p15 hu
   let p17:=nn (fun hu=>k49 p16 hu a0)
   let p18:=fun hu=>k218 hu p17
   let p19:=fun hu=>k409 hu p18 a0
   let p20:=nn (fun hu=>k42 hu p13 p19)
   let p21:=fun hu=>k221 hu p20
   let p22:=nn (fun hu=>k28 p21 hu p12)
   let p23:=fun hu=>k254 hu p22
   let p24:=fun hu=>k201 hu p20
   let p25:=nn (fun hu=>k2 p24 p18 hu)
   let p26:=fun hu=>k200 p25 hu
   k9 p1 p23 p26
  have k412:c 44 = 1 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k116 a2 hu
   let p1:=fun hu=>k126 hu a1
   let p2:=fun hu=>k142 hu a0
   let p3:=fun hu=>k205 hu a0
   let p4:=fun hu=>k174 hu a0
   let p5:=fun hu=>k407 hu a0 a1 a2
   let p6:=nn (fun hu=>k56 hu p4 p5)
   let p7:=fun hu=>k270 hu p6
   let p8:=fun hu=>k167 hu p6
   let p9:=fun hu=>k405 hu a1 a2
   let p10:=fun hu=>k139 hu a1
   let p11:=fun hu=>k119 hu a1
   let p12:=fun hu=>k410 hu p7 p8 p3 p9 p10 p11
   let p13:=nn (fun hu=>k39 hu p3 p12)
   let p14:=fun hu=>k250 hu p13
   let p15:=fun hu=>k297 hu
   let p16:=nn (fun hu=>k411 hu p7 p8 p3 p9 p10 p11)
   let p17:=fun hu=>k258 p16 hu
   let p18:=nn (fun hu=>k69 p15 hu p17)
   let p19:=fun hu=>k176 hu p18
   let p20:=nn (fun hu=>k16 p14 p19 hu)
   let p21:=fun hu=>k229 p20 hu
   let p22:=nn (fun hu=>k20 hu p2 p21)
   let p23:=fun hu=>k242 p22 hu
   let p24:=fun hu=>k299 hu
   let p25:=fun hu=>k263 p20 hu
   let p26:=nn (fun hu=>k35 p24 hu p25)
   let p27:=fun hu=>k92 p26 hu
   let p28:=nn (fun hu=>k44 p23 p27 hu)
   let p29:=fun hu=>k96 hu p28
   let p30:=nn (fun hu=>k19 hu p1 p29)
   let p31:=fun hu=>k215 hu p30
   let p32:=fun hu=>k300 hu
   let p33:=nn (fun hu=>k4 p31 p32 hu)
   let p34:=fun hu=>k135 p33 hu
   let p35:=nn (fun hu=>k45 hu p0 p34)
   let p36:=fun hu=>k280 p35 hu
   let p37:=fun hu=>k147 hu p6
   let p38:=nn (fun hu=>k397 a2 hu)
   let p39:=fun hu=>k113 hu p38
   let p40:=nn (fun hu=>k17 p37 p39 hu)
   let p41:=fun hu=>k286 p40 hu
   let p42:=nn (fun hu=>k60 p36 hu p41)
   let p43:=fun hu=>k84 p42 hu
   let p44:=fun hu=>k187 hu p35
   let p45:=fun hu=>k302 hu
   let p46:=nn (fun hu=>k33 p44 p45 hu)
   let p47:=fun hu=>k157 p46 hu
   let p48:=nn (fun hu=>k65 hu p43 p47)
   let p49:=fun hu=>k233 hu p48
   let p50:=fun hu=>k240 hu p42
   let p51:=nn (fun hu=>k52 p7 p50 hu)
   let p52:=fun hu=>k232 hu p51
   let p53:=nn (fun hu=>k32 p49 hu p52)
   let p54:=fun hu=>k225 hu p53
   let p55:=fun hu=>k321 hu p49 p47
   let p56:=nn (fun hu=>k28 hu p54 p55)
   let p57:=fun hu=>k296 hu
   let p58:=fun hu=>k105 hu p16
   let p59:=nn (fun hu=>k15 p57 hu p58)
   let p60:=fun hu=>k76 p59 hu
   let p61:=fun hu=>k246 hu p51
   let p62:=nn (fun hu=>k13 hu p10 p61)
   let p63:=fun hu=>k209 p62 hu
   let p64:=fun hu=>k79 p53 hu
   let p65:=nn (fun hu=>k63 p63 p64 hu)
   let p66:=fun hu=>k295 hu p65
   let p67:=nn (fun hu=>k323 p56 p60 p66 hu)
   let p68:=nn (fun hu=>k344 p9 p66 p63 p11 hu p8)
   k3 p67 p68
  have k413:c 20 = 1 → c 5 ≠ 0 → c 42 ≠ 2 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k405 hu a3 a4
   let p1:=fun hu=>k139 hu a3
   let p2:=fun hu=>k171 hu a3
   let p3:=fun hu=>k116 a4 hu
   let p4:=fun hu=>k234 a0 hu
   let p5:=nn (fun hu=>k65 hu p4 a2)
   let p6:=fun hu=>k156 hu p5
   let p7:=fun hu=>k302 hu
   let p8:=nn (fun hu=>k33 p6 p7 hu)
   let p9:=fun hu=>k188 p8 hu
   let p10:=nn (fun hu=>k45 hu p3 p9)
   let p11:=fun hu=>k134 hu p10
   let p12:=fun hu=>k300 hu
   let p13:=nn (fun hu=>k4 p11 p12 hu)
   let p14:=fun hu=>k216 p13 hu
   let p15:=fun hu=>k126 hu a3
   let p16:=nn (fun hu=>k406 p14 hu a3 p15)
   let p17:=fun hu=>k229 p16 hu
   let p18:=nn (fun hu=>k20 hu p2 p17)
   let p19:=fun hu=>k141 p18 hu
   let p20:=fun hu=>k412 hu a3 a4
   let p21:=nn (fun hu=>k67 p19 p20 hu)
   let p22:=fun hu=>k180 hu p21
   let p23:=nn (fun hu=>k13 hu p1 p22)
   let p24:=fun hu=>k209 p23 hu
   let p25:=fun hu=>k119 hu a3
   let p26:=fun hu=>k340 hu p0 p24 p25
   let p27:=nn (fun hu=>k9 a1 p26 hu)
   let p28:=fun hu=>k79 a0 hu
   let p29:=nn (fun hu=>k63 p24 p28 hu)
   k295 p27 p29
  have k414:c 8 = 0 → c 37 ≠ 2 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k126 hu a2
   let p1:=fun hu=>k171 hu a2
   let p2:=fun hu=>k178 a0 hu
   let p3:=fun hu=>k412 hu a2 a3
   let p4:=nn (fun hu=>k67 p2 p3 hu)
   let p5:=fun hu=>k143 hu p4
   let p6:=nn (fun hu=>k20 hu p1 p5)
   let p7:=fun hu=>k242 p6 hu
   let p8:=fun hu=>k299 hu
   let p9:=nn (fun hu=>k399 p4 hu p1)
   let p10:=fun hu=>k263 p9 hu
   let p11:=nn (fun hu=>k35 p8 hu p10)
   let p12:=fun hu=>k92 p11 hu
   let p13:=nn (fun hu=>k44 p7 p12 hu)
   let p14:=fun hu=>k96 hu p13
   let p15:=nn (fun hu=>k19 hu p0 p14)
   let p16:=fun hu=>k215 hu p15
   let p17:=fun hu=>k300 hu
   let p18:=fun hu=>k244 a0 hu
   let p19:=nn (fun hu=>k52 p18 hu a1)
   let p20:=fun hu=>k240 p19 hu
   let p21:=fun hu=>k271 p19 hu
   let p22:=fun hu=>k175 hu p4
   let p23:=nn (fun hu=>k56 hu p21 p22)
   let p24:=fun hu=>k147 hu p23
   let p25:=nn (fun hu=>k397 a3 hu)
   let p26:=fun hu=>k113 hu p25
   let p27:=nn (fun hu=>k17 p24 p26 hu)
   let p28:=fun hu=>k286 p27 hu
   let p29:=nn (fun hu=>k60 hu p20 p28)
   let p30:=fun hu=>k280 hu p29
   let p31:=fun hu=>k116 a3 hu
   let p32:=nn (fun hu=>k45 p30 p31 hu)
   let p33:=fun hu=>k135 hu p32
   k4 p16 p17 p33
  have k415:c 18 = 0 → c 42 ≠ 2 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k397 a3 hu)
   let p1:=fun hu=>k113 hu p0
   let p2:=fun hu=>k224 a0 hu
   let p3:=fun hu=>k253 hu a0
   let p4:=fun hu=>k413 hu p3 a1 a2 a3
   let p5:=nn (fun hu=>k32 p2 p4 hu)
   let p6:=fun hu=>k232 p5 hu
   let p7:=fun hu=>k412 hu a2 a3
   let p8:=fun hu=>k414 hu p6 a2 a3
   let p9:=fun hu=>k139 hu a2
   let p10:=nn (fun hu=>k13 p8 p9 hu)
   let p11:=fun hu=>k180 p10 hu
   let p12:=nn (fun hu=>k67 hu p7 p11)
   let p13:=fun hu=>k173 hu p12
   let p14:=fun hu=>k300 hu
   let p15:=fun hu=>k141 hu p12
   let p16:=fun hu=>k171 hu a2
   let p17:=nn (fun hu=>k20 p15 p16 hu)
   let p18:=fun hu=>k243 p17 hu
   let p19:=fun hu=>k126 hu a2
   let p20:=nn (fun hu=>k394 hu p18 p19)
   let p21:=fun hu=>k216 hu p20
   let p22:=nn (fun hu=>k4 hu p14 p21)
   let p23:=fun hu=>k134 p22 hu
   let p24:=fun hu=>k382 hu a1 p6 p13 p23
   let p25:=nn (fun hu=>k17 hu p1 p24)
   let p26:=fun hu=>k284 p25 hu
   let p27:=fun hu=>k116 a3 hu
   let p28:=nn (fun hu=>k45 p23 p27 hu)
   let p29:=fun hu=>k282 p28 hu
   let p30:=nn (fun hu=>k60 p26 hu p29)
   let p31:=fun hu=>k364 hu p29 p23
   let p32:=nn (fun hu=>k65 p31 hu a1)
   k84 p30 p32
  have k416:c 20 = 2 → c 42 ≠ 2 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k397 a3 hu)
   let p1:=fun hu=>k113 hu p0
   let p2:=fun hu=>k232 a0 hu
   let p3:=fun hu=>k412 hu a2 a3
   let p4:=fun hu=>k414 hu p2 a2 a3
   let p5:=fun hu=>k139 hu a2
   let p6:=nn (fun hu=>k13 p4 p5 hu)
   let p7:=fun hu=>k180 p6 hu
   let p8:=nn (fun hu=>k67 hu p3 p7)
   let p9:=fun hu=>k173 hu p8
   let p10:=fun hu=>k300 hu
   let p11:=fun hu=>k141 hu p8
   let p12:=fun hu=>k171 hu a2
   let p13:=nn (fun hu=>k20 p11 p12 hu)
   let p14:=fun hu=>k243 p13 hu
   let p15:=fun hu=>k126 hu a2
   let p16:=nn (fun hu=>k394 hu p14 p15)
   let p17:=fun hu=>k216 hu p16
   let p18:=nn (fun hu=>k4 hu p10 p17)
   let p19:=fun hu=>k134 p18 hu
   let p20:=fun hu=>k382 hu a1 p2 p9 p19
   let p21:=nn (fun hu=>k17 hu p1 p20)
   let p22:=fun hu=>k284 p21 hu
   let p23:=fun hu=>k116 a3 hu
   let p24:=nn (fun hu=>k45 p19 p23 hu)
   let p25:=fun hu=>k282 p24 hu
   let p26:=nn (fun hu=>k60 p22 hu p25)
   let p27:=fun hu=>k364 hu p25 p19
   let p28:=nn (fun hu=>k65 p27 hu a1)
   k84 p26 p28
  have k417:c 8 = 2 → c 39 ≠ 1 → c 37 ≠ 0 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k300 hu
   let p1:=fun hu=>k412 hu a3 a4
   let p2:=fun hu=>k180 a0 hu
   let p3:=nn (fun hu=>k67 hu p1 p2)
   let p4:=fun hu=>k141 hu p3
   let p5:=fun hu=>k171 hu a3
   let p6:=nn (fun hu=>k20 p4 p5 hu)
   let p7:=fun hu=>k243 p6 hu
   let p8:=fun hu=>k126 hu a3
   let p9:=nn (fun hu=>k394 hu p7 p8)
   let p10:=fun hu=>k216 hu p9
   let p11:=nn (fun hu=>k4 hu p0 p10)
   let p12:=fun hu=>k134 p11 hu
   let p13:=fun hu=>k116 a4 hu
   let p14:=nn (fun hu=>k397 a4 hu)
   let p15:=fun hu=>k113 hu p14
   let p16:=fun hu=>k173 hu p3
   let p17:=fun hu=>k246 a0 hu
   let p18:=nn (fun hu=>k52 a2 hu p17)
   let p19:=fun hu=>k271 p18 hu
   let p20:=nn (fun hu=>k56 p16 p19 hu)
   let p21:=fun hu=>k149 hu p20
   let p22:=nn (fun hu=>k17 hu p15 p21)
   let p23:=fun hu=>k284 p22 hu
   let p24:=nn (fun hu=>k60 p23 a1 hu)
   let p25:=fun hu=>k282 hu p24
   k45 p12 p13 p25
  have k418:c 20 = 0 → c 42 ≠ 2 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 hu
   let p1:=fun hu=>k233 a0 hu
   let p2:=nn (fun hu=>k65 p1 hu a1)
   let p3:=fun hu=>k84 hu p2
   let p4:=fun hu=>k139 hu a2
   let p5:=fun hu=>k230 a0 hu
   let p6:=fun hu=>k417 hu p3 p5 a2 a3
   let p7:=nn (fun hu=>k13 hu p4 p6)
   let p8:=nn (fun hu=>k414 p7 hu a2 a3)
   let p9:=fun hu=>k241 p8 hu
   let p10:=nn (fun hu=>k60 hu p3 p9)
   let p11:=fun hu=>k280 hu p10
   let p12:=fun hu=>k116 a3 hu
   let p13:=nn (fun hu=>k45 p11 p12 hu)
   let p14:=fun hu=>k135 hu p13
   let p15:=nn (fun hu=>k4 hu p0 p14)
   let p16:=fun hu=>k215 p15 hu
   let p17:=fun hu=>k126 hu a2
   let p18:=fun hu=>k171 hu a2
   let p19:=fun hu=>k178 p7 hu
   let p20:=fun hu=>k412 hu a2 a3
   let p21:=nn (fun hu=>k67 p19 p20 hu)
   let p22:=fun hu=>k143 hu p21
   let p23:=nn (fun hu=>k20 hu p18 p22)
   let p24:=fun hu=>k242 p23 hu
   let p25:=fun hu=>k299 hu
   let p26:=nn (fun hu=>k399 p21 hu p18)
   let p27:=fun hu=>k263 p26 hu
   let p28:=nn (fun hu=>k35 p25 hu p27)
   let p29:=fun hu=>k92 p28 hu
   let p30:=nn (fun hu=>k44 p24 p29 hu)
   let p31:=fun hu=>k96 hu p30
   k19 p16 p17 p31
  have k419:c 42 ≠ 2 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k415 hu a0 a1 a2
   let p1:=fun hu=>k418 hu a0 a1 a2
   let p2:=fun hu=>k416 hu a0 a1 a2
   let p3:=nn (fun hu=>k32 p1 hu p2)
   let p4:=fun hu=>k225 hu p3
   let p5:=fun hu=>k321 hu p1 a0
   k28 p0 p4 p5
  have k420:c 44 = 2 → c 29 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k299 hu
   let p1:=nn (fun hu=>k399 a0 hu a2)
   let p2:=fun hu=>k263 p1 hu
   let p3:=nn (fun hu=>k35 p0 hu p2)
   let p4:=fun hu=>k143 hu a0
   let p5:=nn (fun hu=>k20 hu a2 p4)
   let p6:=fun hu=>k242 p5 hu
   let p7:=nn (fun hu=>k44 p6 hu a1)
   k92 p3 p7
  have k421:c 20 ≠ 0 → c 34 = 2 → c 41 ≠ 2 → c 42 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k296 hu
   let p1:=fun hu=>k105 hu a1
   let p2:=nn (fun hu=>k15 p0 hu p1)
   let p3:=fun hu=>k76 p2 hu
   let p4:=nn (fun hu=>k363 a3 hu a0 p3)
   let p5:=fun hu=>k29 hu p4
   let p6:=fun hu=>k255 hu p4
   let p7:=fun hu=>k392 hu p3 p5 p6
   let p8:=fun hu=>k219 hu a1
   let p9:=nn (fun hu=>k2 p7 hu p8)
   let p10:=fun hu=>k235 hu a3
   let p11:=nn (fun hu=>k32 a0 hu p10)
   let p12:=fun hu=>k79 p11 hu
   let p13:=nn (fun hu=>k63 hu p12 a2)
   let p14:=fun hu=>k293 hu p13
   let p15:=nn (fun hu=>k9 p14 hu p6)
   k199 p9 p15
  have k422:c 37 ≠ 0 → c 36 = 1 → c 24 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k412 hu a1 a2
   let p1:=fun hu=>k300 hu
   let p2:=fun hu=>k302 hu
   let p3:=nn (fun hu=>k419 hu a1 a2)
   let p4:=fun hu=>k157 hu p3
   let p5:=nn (fun hu=>k33 hu p2 p4)
   let p6:=fun hu=>k187 p5 hu
   let p7:=fun hu=>k116 a2 hu
   let p8:=nn (fun hu=>k45 p6 p7 hu)
   let p9:=fun hu=>k135 hu p8
   let p10:=nn (fun hu=>k4 hu p1 p9)
   let p11:=fun hu=>k215 p10 hu
   let p12:=fun hu=>k126 hu a1
   let p13:=nn (fun hu=>k19 p11 p12 hu)
   let p14:=fun hu=>k96 p13 hu
   let p15:=fun hu=>k171 hu a1
   let p16:=fun hu=>k420 hu p14 p15
   let p17:=nn (fun hu=>k67 hu p0 p16)
   let p18:=fun hu=>k178 hu p17
   let p19:=fun hu=>k139 hu a1
   let p20:=nn (fun hu=>k13 p18 p19 hu)
   let p21:=fun hu=>k246 p20 hu
   let p22:=nn (fun hu=>k52 a0 hu p21)
   let p23:=nn (fun hu=>k417 p20 hu a0 a1 a2)
   k240 p22 p23
  have k423:c 5 ≠ 2 → c 5 ≠ 0 → c 34 ≠ 2 → c 26 ≠ 0 → c 38 ≠ 0 → c 14 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k9 a1 hu a0)
   let p1:=fun hu=>k107 p0 hu
   let p2:=nn (fun hu=>k21 hu p1 a5)
   let p3:=fun hu=>k86 p2 hu
   let p4:=fun hu=>k368 a0 a1 a5 hu a2
   let p5:=nn (fun hu=>k39 a3 p4 hu)
   let p6:=fun hu=>k133 hu p5
   let p7:=nn (fun hu=>k25 p3 hu p6)
   let p8:=fun hu=>k168 p7 hu
   let p9:=fun hu=>k247 hu p2
   let p10:=nn (fun hu=>k17 p9 a6 hu)
   let p11:=fun hu=>k149 p10 hu
   k56 a4 p8 p11
  have k424:c 36 = 1 → c 24 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k419 hu a0 a1)
   let p1:=nn (fun hu=>k422 hu a0 a1)
   let p2:=fun hu=>k230 hu p1
   let p3:=fun hu=>k235 hu p0
   let p4:=nn (fun hu=>k32 p2 hu p3)
   let p5:=fun hu=>k79 p4 hu
   let p6:=fun hu=>k244 hu p1
   let p7:=fun hu=>k139 hu a0
   let p8:=nn (fun hu=>k13 p6 p7 hu)
   let p9:=fun hu=>k211 p8 hu
   let p10:=nn (fun hu=>k63 hu p5 p9)
   let p11:=fun hu=>k293 hu p10
   let p12:=fun hu=>k421 p2 hu p9 p0
   let p13:=fun hu=>k412 hu a0 a1
   let p14:=fun hu=>k180 p8 hu
   let p15:=nn (fun hu=>k67 hu p13 p14)
   let p16:=fun hu=>k204 hu p15
   let p17:=fun hu=>k270 p1 hu
   let p18:=fun hu=>k405 hu a0 a1
   let p19:=nn (fun hu=>k397 a1 hu)
   let p20:=fun hu=>k113 hu p19
   let p21:=nn (fun hu=>k423 hu p11 p12 p16 p17 p18 p20)
   let p22:=fun hu=>k255 p21 hu
   let p23:=nn (fun hu=>k363 p0 p22 p2 hu)
   let p24:=fun hu=>k202 hu p23
   let p25:=fun hu=>k200 hu p21
   let p26:=nn (fun hu=>k2 hu p24 p25)
   let p27:=fun hu=>k276 p26 hu
   let p28:=fun hu=>k217 p26 hu
   let p29:=nn (fun hu=>k49 p28 hu p12)
   let p30:=fun hu=>k237 hu p29
   let p31:=nn (fun hu=>k39 p16 p30 hu)
   let p32:=fun hu=>k133 hu p31
   let p33:=nn (fun hu=>k25 p27 hu p32)
   let p34:=fun hu=>k87 hu p33
   let p35:=nn (fun hu=>k21 hu p34 p18)
   let p36:=fun hu=>k247 hu p35
   let p37:=fun hu=>k168 p33 hu
   let p38:=nn (fun hu=>k56 p17 p37 hu)
   let p39:=fun hu=>k149 hu p38
   k17 p36 p20 p39
  have k425:c 44 = 0 → c 26 ≠ 1 → c 16 ≠ 0 → c 14 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k204 hu a0
   let p1:=nn (fun hu=>k39 p0 a1 hu)
   let p2:=fun hu=>k133 hu p1
   let p3:=nn (fun hu=>k25 a2 hu p2)
   let p4:=fun hu=>k87 hu p3
   let p5:=nn (fun hu=>k21 hu p4 a3)
   let p6:=fun hu=>k247 hu p5
   let p7:=fun hu=>k173 hu a0
   let p8:=fun hu=>k168 p3 hu
   let p9:=nn (fun hu=>k56 p7 p8 hu)
   let p10:=fun hu=>k149 hu p9
   k17 p6 a4 p10
  have k426:c 0 = 0 → c 34 ≠ 2 → c 14 ≠ 2 → c 24 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k397 a3 hu)
   let p1:=fun hu=>k113 hu p0
   let p2:=fun hu=>k276 a0 hu
   let p3:=fun hu=>k217 a0 hu
   let p4:=nn (fun hu=>k49 p3 hu a1)
   let p5:=fun hu=>k237 hu p4
   let p6:=fun hu=>k425 hu p5 p2 a2 p1
   let p7:=fun hu=>k297 hu
   let p8:=fun hu=>k257 p4 hu
   let p9:=nn (fun hu=>k69 p7 p8 hu)
   let p10:=fun hu=>k378 hu p9
   let p11:=nn (fun hu=>k67 p6 hu p10)
   let p12:=fun hu=>k179 hu p11
   let p13:=fun hu=>k123 hu a3
   let p14:=nn (fun hu=>k411 a1 hu p2 p5 a2 p12 p13)
   let p15:=fun hu=>k270 p14 hu
   let p16:=fun hu=>k174 hu p11
   let p17:=nn (fun hu=>k56 p15 p16 hu)
   let p18:=fun hu=>k149 hu p17
   let p19:=nn (fun hu=>k17 hu p1 p18)
   let p20:=fun hu=>k247 p19 hu
   let p21:=fun hu=>k169 hu p17
   let p22:=nn (fun hu=>k25 p2 hu p21)
   let p23:=fun hu=>k87 hu p22
   k21 p20 p23 a2
  have k427:c 0 = 2 → c 5 ≠ 0 → c 34 ≠ 2 → c 14 ≠ 2 → c 24 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k200 a0 hu
   let p1:=fun hu=>k368 p0 a1 a3 hu a2
   let p2:=nn (fun hu=>k9 a1 hu p0)
   let p3:=fun hu=>k107 p2 hu
   let p4:=nn (fun hu=>k21 hu p3 a3)
   let p5:=fun hu=>k86 p4 hu
   let p6:=nn (fun hu=>k397 a4 hu)
   let p7:=fun hu=>k113 hu p6
   let p8:=fun hu=>k425 hu p1 p5 a3 p7
   let p9:=fun hu=>k278 a0 hu
   let p10:=nn (fun hu=>k25 p5 hu p9)
   let p11:=fun hu=>k168 p10 hu
   let p12:=fun hu=>k247 hu p4
   let p13:=nn (fun hu=>k17 p12 p7 hu)
   let p14:=fun hu=>k149 p13 hu
   let p15:=nn (fun hu=>k56 hu p11 p14)
   let p16:=fun hu=>k270 hu p15
   let p17:=fun hu=>k123 hu a4
   let p18:=nn (fun hu=>k411 a2 p16 p5 p1 a3 hu p17)
   let p19:=fun hu=>k179 p18 hu
   let p20:=nn (fun hu=>k67 p8 p19 hu)
   let p21:=fun hu=>k206 hu p20
   let p22:=nn (fun hu=>k39 hu p1 p21)
   let p23:=fun hu=>k250 hu p22
   let p24:=fun hu=>k297 hu
   let p25:=fun hu=>k378 p20 hu
   let p26:=nn (fun hu=>k69 p24 hu p25)
   let p27:=fun hu=>k176 hu p26
   let p28:=fun hu=>k403 hu a2 p1
   k16 p23 p27 p28
  have k428:c 42 = 2 → c 20 ≠ 0 → c 24 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k235 hu a0
   let p1:=nn (fun hu=>k32 a1 hu p0)
   let p2:=fun hu=>k79 p1 hu
   let p3:=fun hu=>k424 hu a2
   let p4:=fun hu=>k300 hu
   let p5:=fun hu=>k302 hu
   let p6:=fun hu=>k157 hu a0
   let p7:=nn (fun hu=>k33 hu p5 p6)
   let p8:=fun hu=>k187 p7 hu
   let p9:=fun hu=>k116 a2 hu
   let p10:=nn (fun hu=>k45 p8 p9 hu)
   let p11:=fun hu=>k135 hu p10
   let p12:=nn (fun hu=>k4 hu p4 p11)
   let p13:=fun hu=>k215 p12 hu
   let p14:=fun hu=>k213 hu a2
   let p15:=nn (fun hu=>k19 p13 p14 hu)
   let p16:=fun hu=>k127 p15 hu
   let p17:=nn (fun hu=>k51 hu p3 p16)
   let p18:=fun hu=>k118 hu p17
   let p19:=fun hu=>k123 hu a2
   let p20:=nn (fun hu=>k30 p18 p19 hu)
   let p21:=fun hu=>k91 p20 hu
   let p22:=nn (fun hu=>k63 hu p2 p21)
   let p23:=fun hu=>k293 hu p22
   let p24:=fun hu=>k421 a1 hu p21 a0
   let p25:=fun hu=>k72 hu p20
   let p26:=fun hu=>k426 hu p24 p25 a2
   let p27:=fun hu=>k427 hu p23 p24 p25 a2
   let p28:=nn (fun hu=>k2 p26 hu p27)
   let p29:=fun hu=>k199 p28 hu
   let p30:=nn (fun hu=>k9 p23 p29 hu)
   let p31:=fun hu=>k202 p28 hu
   let p32:=nn (fun hu=>k363 a0 hu a1 p31)
   k255 p30 p32
  have k429:c 36 = 0 → c 14 ≠ 2 → c 20 ≠ 0 → c 24 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 hu
   let p1:=fun hu=>k125 hu a0
   let p2:=fun hu=>k213 hu a3
   let p3:=nn (fun hu=>k19 p1 p2 hu)
   let p4:=fun hu=>k216 hu p3
   let p5:=nn (fun hu=>k4 hu p0 p4)
   let p6:=fun hu=>k134 p5 hu
   let p7:=fun hu=>k116 a3 hu
   let p8:=nn (fun hu=>k45 p6 p7 hu)
   let p9:=fun hu=>k282 p8 hu
   let p10:=fun hu=>k364 hu p9 p6
   let p11:=fun hu=>k428 hu a2 a3
   let p12:=nn (fun hu=>k65 p10 hu p11)
   let p13:=fun hu=>k84 hu p12
   let p14:=nn (fun hu=>k60 hu p13 p9)
   let p15:=fun hu=>k284 hu p14
   let p16:=nn (fun hu=>k397 a3 hu)
   let p17:=fun hu=>k113 hu p16
   let p18:=nn (fun hu=>k17 p15 p17 hu)
   let p19:=nn (fun hu=>k365 p9 p11 hu a2 p6)
   let p20:=fun hu=>k55 p19 hu
   let p21:=nn (fun hu=>k382 p18 p11 p20 hu p6)
   let p22:=fun hu=>k173 p21 hu
   let p23:=fun hu=>k138 hu a0
   let p24:=fun hu=>k245 hu p19
   let p25:=nn (fun hu=>k13 p23 p24 hu)
   let p26:=fun hu=>k180 p25 hu
   let p27:=nn (fun hu=>k67 p22 hu p26)
   let p28:=fun hu=>k205 hu p27
   let p29:=fun hu=>k53 hu p19
   let p30:=fun hu=>k167 hu p21
   let p31:=fun hu=>k123 hu a3
   let p32:=fun hu=>k410 hu p29 p30 p28 a1 p24 p31
   let p33:=nn (fun hu=>k39 hu p28 p32)
   let p34:=fun hu=>k250 hu p33
   let p35:=fun hu=>k170 hu a0
   let p36:=fun hu=>k142 hu p27
   let p37:=nn (fun hu=>k20 p35 p36 hu)
   let p38:=fun hu=>k229 hu p37
   let p39:=nn (fun hu=>k16 p34 hu p38)
   let p40:=fun hu=>k297 hu
   let p41:=nn (fun hu=>k411 hu p29 p30 p28 a1 p24 p31)
   let p42:=fun hu=>k258 p41 hu
   let p43:=nn (fun hu=>k69 p40 hu p42)
   k176 p39 p43
  have k430:c 38 = 0 → c 0 ≠ 0 → c 39 ≠ 0 → c 41 ≠ 0 → c 8 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 1 → c 20 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k270 hu a0
   let p1:=fun hu=>k147 hu a0
   let p2:=nn (fun hu=>k17 p1 a8 hu)
   let p3:=fun hu=>k286 p2 hu
   let p4:=nn (fun hu=>k60 a2 hu p3)
   let p5:=fun hu=>k240 hu p4
   let p6:=nn (fun hu=>k52 p0 p5 hu)
   let p7:=fun hu=>k232 hu p6
   let p8:=nn (fun hu=>k32 a7 hu p7)
   let p9:=nn (fun hu=>k329 hu a5 a7 a6 p5 a1 a4)
   let p10:=fun hu=>k295 p9 hu
   let p11:=nn (fun hu=>k63 a3 hu p10)
   k79 p8 p11
  have k431:c 37 ≠ 1 → c 0 ≠ 0 → c 41 ≠ 0 → c 8 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k329 hu a4 a6 a5 a0 a1 a3)
   let p1:=fun hu=>k295 p0 hu
   let p2:=nn (fun hu=>k63 a2 hu p1)
   let p3:=fun hu=>k210 hu p2
   let p4:=nn (fun hu=>k13 hu p3 a3)
   let p5:=fun hu=>k244 p4 hu
   let p6:=fun hu=>k79 hu p2
   let p7:=nn (fun hu=>k32 a6 p6 hu)
   let p8:=fun hu=>k232 p7 hu
   k52 p5 a0 p8
  have k432:c 0 ≠ 0 → c 14 ≠ 2 → c 20 ≠ 0 → c 24 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 hu a3
   let p1:=fun hu=>k429 hu a1 a2 a3
   let p2:=fun hu=>k424 hu a3
   let p3:=nn (fun hu=>k51 p1 p2 hu)
   let p4:=fun hu=>k120 hu p3
   let p5:=nn (fun hu=>k30 hu p0 p4)
   let p6:=fun hu=>k70 hu p5
   let p7:=nn (fun hu=>k21 p6 hu a1)
   let p8:=fun hu=>k87 p7 hu
   let p9:=fun hu=>k116 a3 hu
   let p10:=fun hu=>k213 hu a3
   let p11:=fun hu=>k127 hu p3
   let p12:=nn (fun hu=>k19 hu p10 p11)
   let p13:=fun hu=>k215 hu p12
   let p14:=fun hu=>k300 hu
   let p15:=nn (fun hu=>k4 p13 p14 hu)
   let p16:=fun hu=>k135 p15 hu
   let p17:=nn (fun hu=>k45 hu p9 p16)
   let p18:=fun hu=>k280 p17 hu
   let p19:=fun hu=>k89 p5 hu
   let p20:=fun hu=>k140 hu p3
   let p21:=fun hu=>k428 hu a2 a3
   let p22:=fun hu=>k321 hu a2 p21
   let p23:=fun hu=>k322 hu p21
   let p24:=nn (fun hu=>k397 a3 hu)
   let p25:=fun hu=>k113 hu p24
   let p26:=fun hu=>k430 hu a0 p18 p19 p20 p22 p23 a2 p25
   let p27:=nn (fun hu=>k431 hu a0 p19 p20 p22 p23 a2)
   let p28:=fun hu=>k271 p27 hu
   let p29:=nn (fun hu=>k56 p26 p28 hu)
   let p30:=fun hu=>k169 hu p29
   let p31:=nn (fun hu=>k25 hu p8 p30)
   let p32:=fun hu=>k131 p31 hu
   let p33:=fun hu=>k245 hu p27
   let p34:=nn (fun hu=>k13 hu p33 p20)
   let p35:=fun hu=>k178 p34 hu
   let p36:=fun hu=>k175 p29 hu
   let p37:=nn (fun hu=>k67 p35 hu p36)
   let p38:=fun hu=>k205 hu p37
   let p39:=nn (fun hu=>k39 p32 p38 hu)
   let p40:=nn (fun hu=>k389 p37 hu p20 p2)
   let p41:=nn (fun hu=>k403 p40 hu p38)
   k238 p39 p41
  have k433:c 14 ≠ 2 → c 20 ≠ 0 → c 24 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k123 hu a2
   let p1:=fun hu=>k429 hu a0 a1 a2
   let p2:=fun hu=>k424 hu a2
   let p3:=nn (fun hu=>k51 p1 p2 hu)
   let p4:=fun hu=>k120 hu p3
   let p5:=nn (fun hu=>k30 hu p0 p4)
   let p6:=fun hu=>k89 p5 hu
   let p7:=nn (fun hu=>k432 hu a0 a1 a2)
   let p8:=fun hu=>k3 p7 hu
   let p9:=fun hu=>k276 p7 hu
   let p10:=nn (fun hu=>k344 a0 hu p6 p0 p8 p9)
   let p11:=fun hu=>k295 p10 hu
   let p12:=nn (fun hu=>k63 p6 hu p11)
   let p13:=fun hu=>k210 hu p12
   let p14:=fun hu=>k140 hu p3
   let p15:=nn (fun hu=>k13 hu p13 p14)
   let p16:=fun hu=>k244 p15 hu
   let p17:=fun hu=>k79 hu p12
   let p18:=nn (fun hu=>k32 a1 p17 hu)
   let p19:=fun hu=>k232 p18 hu
   let p20:=nn (fun hu=>k52 p16 hu p19)
   let p21:=fun hu=>k271 p20 hu
   let p22:=fun hu=>k70 hu p5
   let p23:=nn (fun hu=>k21 p22 hu a0)
   let p24:=fun hu=>k87 p23 hu
   let p25:=nn (fun hu=>k25 p9 p24 hu)
   let p26:=fun hu=>k169 p25 hu
   let p27:=nn (fun hu=>k56 hu p21 p26)
   let p28:=fun hu=>k147 hu p27
   let p29:=nn (fun hu=>k397 a2 hu)
   let p30:=fun hu=>k113 hu p29
   let p31:=fun hu=>k116 a2 hu
   let p32:=fun hu=>k213 hu a2
   let p33:=fun hu=>k127 hu p3
   let p34:=nn (fun hu=>k19 hu p32 p33)
   let p35:=fun hu=>k215 hu p34
   let p36:=fun hu=>k300 hu
   let p37:=nn (fun hu=>k4 p35 p36 hu)
   let p38:=fun hu=>k135 p37 hu
   let p39:=nn (fun hu=>k45 hu p31 p38)
   let p40:=fun hu=>k280 p39 hu
   let p41:=fun hu=>k240 p20 hu
   let p42:=nn (fun hu=>k60 p40 p41 hu)
   let p43:=fun hu=>k286 hu p42
   k17 p28 p30 p43
  have k434:c 37 = 1 → c 8 ≠ 2 → c 38 ≠ 0 → c 41 ≠ 0 → c 14 = 2 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k245 hu a0
   let p1:=nn (fun hu=>k13 hu p0 a1)
   let p2:=fun hu=>k178 p1 hu
   let p3:=fun hu=>k271 a0 hu
   let p4:=nn (fun hu=>k56 a2 p3 hu)
   let p5:=fun hu=>k175 p4 hu
   let p6:=nn (fun hu=>k67 p2 hu p5)
   let p7:=nn (fun hu=>k389 p6 hu a1 a5)
   let p8:=fun hu=>k55 a0 hu
   let p9:=fun hu=>k108 hu a4
   let p10:=fun hu=>k402 hu p8 p3 p2 a3 p9
   let p11:=fun hu=>k393 hu p10 p3 a4 p2
   let p12:=fun hu=>k205 hu p6
   k403 p7 p11 p12
  have k435:c 20 ≠ 0 → c 24 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k433 hu a0 a1)
   let p1:=fun hu=>k108 hu p0
   let p2:=fun hu=>k428 hu a0 a1
   let p3:=fun hu=>k321 hu a0 p2
   let p4:=fun hu=>k322 hu p2
   let p5:=fun hu=>k123 hu a1
   let p6:=fun hu=>k72 p0 hu
   let p7:=nn (fun hu=>k30 hu p5 p6)
   let p8:=fun hu=>k118 p7 hu
   let p9:=fun hu=>k424 hu a1
   let p10:=nn (fun hu=>k51 p8 p9 hu)
   let p11:=fun hu=>k140 hu p10
   let p12:=nn (fun hu=>k397 a1 hu)
   let p13:=fun hu=>k113 hu p12
   let p14:=fun hu=>k249 hu p0
   let p15:=nn (fun hu=>k17 hu p13 p14)
   let p16:=fun hu=>k147 p15 hu
   let p17:=fun hu=>k89 p7 hu
   let p18:=fun hu=>k434 hu p11 p16 p17 p0 p9
   let p19:=nn (fun hu=>k329 p1 p3 a0 p4 p18 hu p11)
   let p20:=fun hu=>k276 p19 hu
   let p21:=fun hu=>k88 p0 hu
   let p22:=nn (fun hu=>k25 p20 hu p21)
   let p23:=fun hu=>k132 p22 hu
   let p24:=fun hu=>k201 p19 hu
   let p25:=fun hu=>k408 hu p4 p3
   let p26:=nn (fun hu=>k42 p24 p25 hu)
   let p27:=fun hu=>k3 p19 hu
   let p28:=nn (fun hu=>k409 p26 p27 hu)
   let p29:=fun hu=>k238 hu p28
   let p30:=nn (fun hu=>k39 hu p23 p29)
   let p31:=nn (fun hu=>k392 p19 p25 hu p1)
   let p32:=fun hu=>k168 p22 hu
   let p33:=nn (fun hu=>k56 p16 p32 hu)
   let p34:=fun hu=>k272 hu p33
   let p35:=nn (fun hu=>k402 p31 p34 p32 hu p17 p1)
   k204 p30 p35
  have k436:c 8 ≠ 2 → c 24 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k123 hu a1
   let p1:=nn (fun hu=>k435 hu a1)
   let p2:=fun hu=>k78 p1 hu
   let p3:=fun hu=>k424 hu a1
   let p4:=fun hu=>k359 hu p2 p3 a0
   let p5:=nn (fun hu=>k30 hu p0 p4)
   let p6:=fun hu=>k70 hu p5
   let p7:=fun hu=>k230 p1 hu
   let p8:=fun hu=>k116 a1 hu
   let p9:=fun hu=>k213 hu a1
   let p10:=fun hu=>k118 p5 hu
   let p11:=nn (fun hu=>k51 p10 p3 hu)
   let p12:=fun hu=>k127 hu p11
   let p13:=nn (fun hu=>k19 hu p9 p12)
   let p14:=fun hu=>k215 hu p13
   let p15:=fun hu=>k300 hu
   let p16:=nn (fun hu=>k4 p14 p15 hu)
   let p17:=fun hu=>k135 p16 hu
   let p18:=nn (fun hu=>k45 hu p8 p17)
   let p19:=fun hu=>k280 p18 hu
   let p20:=fun hu=>k233 p1 hu
   let p21:=fun hu=>k187 hu p18
   let p22:=fun hu=>k302 hu
   let p23:=nn (fun hu=>k33 p21 p22 hu)
   let p24:=fun hu=>k157 p23 hu
   let p25:=nn (fun hu=>k65 p20 hu p24)
   let p26:=fun hu=>k84 hu p25
   let p27:=nn (fun hu=>k60 p19 p26 hu)
   let p28:=fun hu=>k241 hu p27
   let p29:=nn (fun hu=>k52 p7 hu p28)
   let p30:=nn (fun hu=>k397 a1 hu)
   let p31:=fun hu=>k113 hu p30
   let p32:=fun hu=>k286 hu p27
   let p33:=nn (fun hu=>k17 hu p31 p32)
   let p34:=fun hu=>k147 p33 hu
   let p35:=fun hu=>k434 p29 a0 p34 p2 hu p3
   let p36:=nn (fun hu=>k21 p6 hu p35)
   let p37:=fun hu=>k87 p36 hu
   let p38:=fun hu=>k325 hu p7 p26 p32
   let p39:=nn (fun hu=>k56 p34 p38 hu)
   let p40:=fun hu=>k169 hu p39
   let p41:=nn (fun hu=>k25 hu p37 p40)
   let p42:=fun hu=>k131 p41 hu
   let p43:=fun hu=>k245 hu p29
   let p44:=nn (fun hu=>k13 hu p43 a0)
   let p45:=fun hu=>k178 p44 hu
   let p46:=fun hu=>k175 p39 hu
   let p47:=nn (fun hu=>k67 p45 hu p46)
   let p48:=fun hu=>k205 hu p47
   let p49:=nn (fun hu=>k39 p42 p48 hu)
   let p50:=nn (fun hu=>k389 p47 hu a0 p3)
   let p51:=nn (fun hu=>k403 p50 hu p48)
   k238 p49 p51
  have k437:c 24 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k435 hu a0)
   let p1:=fun hu=>k230 p0 hu
   let p2:=nn (fun hu=>k436 hu a0)
   let p3:=fun hu=>k246 p2 hu
   let p4:=nn (fun hu=>k52 p1 hu p3)
   let p5:=fun hu=>k271 p4 hu
   let p6:=fun hu=>k240 p4 hu
   let p7:=fun hu=>k300 hu
   let p8:=fun hu=>k424 hu a0
   let p9:=fun hu=>k140 p2 hu
   let p10:=nn (fun hu=>k51 hu p8 p9)
   let p11:=fun hu=>k125 hu p10
   let p12:=fun hu=>k213 hu a0
   let p13:=nn (fun hu=>k19 p11 p12 hu)
   let p14:=fun hu=>k216 hu p13
   let p15:=nn (fun hu=>k4 hu p7 p14)
   let p16:=fun hu=>k134 p15 hu
   let p17:=fun hu=>k116 a0 hu
   let p18:=nn (fun hu=>k45 p16 p17 hu)
   let p19:=fun hu=>k282 p18 hu
   let p20:=nn (fun hu=>k60 hu p6 p19)
   let p21:=fun hu=>k284 hu p20
   let p22:=nn (fun hu=>k397 a0 hu)
   let p23:=fun hu=>k113 hu p22
   let p24:=nn (fun hu=>k17 p21 p23 hu)
   let p25:=fun hu=>k149 p24 hu
   let p26:=nn (fun hu=>k56 hu p5 p25)
   let p27:=fun hu=>k173 p26 hu
   let p28:=fun hu=>k180 p2 hu
   let p29:=nn (fun hu=>k67 p27 hu p28)
   let p30:=fun hu=>k205 hu p29
   let p31:=fun hu=>k167 hu p26
   let p32:=fun hu=>k118 hu p10
   let p33:=fun hu=>k123 hu a0
   let p34:=nn (fun hu=>k30 p32 p33 hu)
   let p35:=fun hu=>k72 hu p34
   let p36:=fun hu=>k14 hu p2
   let p37:=fun hu=>k410 hu p1 p31 p30 p35 p36 p33
   let p38:=nn (fun hu=>k39 hu p30 p37)
   let p39:=fun hu=>k250 hu p38
   let p40:=fun hu=>k297 hu
   let p41:=fun hu=>k78 p0 hu
   let p42:=fun hu=>k388 p4 p35 p41 p25 p30 hu
   let p43:=nn (fun hu=>k69 p40 hu p42)
   let p44:=fun hu=>k176 hu p43
   let p45:=fun hu=>k170 hu p10
   let p46:=fun hu=>k142 hu p29
   let p47:=nn (fun hu=>k20 p45 p46 hu)
   let p48:=fun hu=>k229 hu p47
   k16 p39 p44 p48
  have k438:c 14 ≠ 2 → c 38 = 0 → c 41 ≠ 0 → c 37 = 1 → c 8 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k173 a1 hu
   let p1:=fun hu=>k180 a4 hu
   let p2:=nn (fun hu=>k67 p0 hu p1)
   let p3:=fun hu=>k142 hu p2
   let p4:=fun hu=>k205 hu p2
   let p5:=fun hu=>k53 hu a3
   let p6:=fun hu=>k167 hu a1
   let p7:=fun hu=>k14 hu a4
   let p8:=fun hu=>k211 a4 hu
   let p9:=nn (fun hu=>k63 a2 hu p8)
   let p10:=fun hu=>k90 hu p9
   let p11:=fun hu=>k410 hu p5 p6 p4 a0 p7 p10
   let p12:=nn (fun hu=>k39 hu p4 p11)
   let p13:=fun hu=>k250 hu p12
   let p14:=fun hu=>k297 hu
   let p15:=fun hu=>k58 a1 hu
   let p16:=fun hu=>k388 a3 a0 a2 p15 p4 hu
   let p17:=nn (fun hu=>k69 p14 hu p16)
   let p18:=fun hu=>k176 hu p17
   let p19:=nn (fun hu=>k16 p13 p18 hu)
   let p20:=fun hu=>k229 p19 hu
   let p21:=nn (fun hu=>k20 hu p3 p20)
   let p22:=fun hu=>k170 p21 hu
   let p23:=fun hu=>k140 a4 hu
   let p24:=nn (fun hu=>k51 p22 hu p23)
   let p25:=fun hu=>k126 hu p24
   let p26:=fun hu=>k242 p21 hu
   let p27:=fun hu=>k299 hu
   let p28:=fun hu=>k263 p19 hu
   let p29:=nn (fun hu=>k35 p27 hu p28)
   let p30:=fun hu=>k92 p29 hu
   let p31:=nn (fun hu=>k44 p26 p30 hu)
   let p32:=fun hu=>k96 hu p31
   let p33:=nn (fun hu=>k19 hu p25 p32)
   let p34:=fun hu=>k212 p33 hu
   let p35:=fun hu=>k437 hu
   let p36:=nn (fun hu=>k36 p34 p35 hu)
   let p37:=fun hu=>k147 hu a1
   let p38:=fun hu=>k124 hu p36
   let p39:=nn (fun hu=>k30 hu p10 p38)
   let p40:=fun hu=>k70 hu p39
   let p41:=nn (fun hu=>k21 p40 hu a0)
   let p42:=fun hu=>k248 hu p41
   let p43:=nn (fun hu=>k17 p37 p42 hu)
   let p44:=fun hu=>k114 p43 hu
   let p45:=fun hu=>k315 p44 hu
   k358 p36 p44 p45
  have k439:c 38 = 0 → c 41 ≠ 0 → c 37 = 1 → c 8 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k211 a3 hu
   let p1:=nn (fun hu=>k63 a1 hu p0)
   let p2:=fun hu=>k90 hu p1
   let p3:=nn (fun hu=>k438 hu a0 a1 a2 a3)
   let p4:=fun hu=>k72 p3 hu
   let p5:=nn (fun hu=>k30 hu p2 p4)
   let p6:=fun hu=>k118 p5 hu
   let p7:=fun hu=>k140 a3 hu
   let p8:=nn (fun hu=>k51 p6 hu p7)
   let p9:=fun hu=>k437 hu
   let p10:=fun hu=>k55 a2 hu
   let p11:=fun hu=>k57 a0 hu
   let p12:=fun hu=>k173 a0 hu
   let p13:=fun hu=>k108 hu p3
   let p14:=fun hu=>k402 hu p10 p11 p12 a1 p13
   let p15:=fun hu=>k393 hu p14 p11 p3 p12
   let p16:=fun hu=>k180 a3 hu
   let p17:=nn (fun hu=>k67 p12 hu p16)
   let p18:=fun hu=>k205 hu p17
   let p19:=fun hu=>k403 hu p15 p18
   k398 p8 p9 p19 p4
  have k440:c 14 = 2 → c 41 = 1 → c 38 ≠ 1 → c 8 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k90 hu a1
   let p1:=fun hu=>k72 a0 hu
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k118 p2 hu
   let p4:=fun hu=>k140 a3 hu
   let p5:=nn (fun hu=>k51 p3 hu p4)
   let p6:=fun hu=>k437 hu
   let p7:=nn (fun hu=>k398 p5 p6 hu p1)
   let p8:=fun hu=>k294 hu a1
   let p9:=fun hu=>k108 hu a0
   let p10:=nn (fun hu=>k9 hu p8 p9)
   let p11:=fun hu=>k253 p10 hu
   let p12:=fun hu=>k171 hu p5
   let p13:=fun hu=>k229 p7 hu
   let p14:=nn (fun hu=>k20 hu p12 p13)
   let p15:=fun hu=>k141 p14 hu
   let p16:=fun hu=>k393 hu p11 a2 a0 p15
   let p17:=nn (fun hu=>k403 p7 p16 hu)
   let p18:=fun hu=>k180 a3 hu
   let p19:=nn (fun hu=>k67 p15 hu p18)
   k205 p17 p19
  have k441:c 19 ≠ 2 → c 36 = 1 → c 14 ≠ 2 → c 16 ≠ 2 → c 19 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k171 hu a1
   let p1:=fun hu=>k424 a1 hu
   let p2:=nn (fun hu=>k398 a1 p1 hu a0)
   let p3:=fun hu=>k229 p2 hu
   let p4:=nn (fun hu=>k20 hu p0 p3)
   let p5:=fun hu=>k141 p4 hu
   let p6:=nn (fun hu=>k30 hu a4 a0)
   let p7:=fun hu=>k70 hu p6
   let p8:=nn (fun hu=>k21 p7 hu a2)
   let p9:=fun hu=>k87 p8 hu
   let p10:=nn (fun hu=>k25 hu p9 a3)
   let p11:=fun hu=>k131 p10 hu
   let p12:=fun hu=>k252 p2 hu
   let p13:=nn (fun hu=>k39 p11 hu p12)
   let p14:=fun hu=>k205 p13 hu
   k67 p5 p14 a5
  have k442:c 10 = 2 → c 29 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=nn (fun hu=>k20 hu a2 p0)
   let p2:=fun hu=>k242 p1 hu
   let p3:=fun hu=>k299 hu
   let p4:=fun hu=>k263 a0 hu
   let p5:=nn (fun hu=>k35 p3 hu p4)
   let p6:=fun hu=>k92 p5 hu
   k44 p2 p6 a1
  have k443:c 40 ≠ 2 → c 40 ≠ 0 → c 24 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k61 a1 hu a0)
   let p1:=fun hu=>k315 a0 hu
   k361 p0 a2 p1
  have k444:c 40 = 2 → c 24 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k304 a1 a0 hu
   k380 a0 p0
  have k445:c 26 ≠ 1 → c 16 ≠ 0 → c 10 ≠ 2 → c 14 ≠ 2 → c 19 ≠ 1 → c 37 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k410 hu a5 a1 a0 a3 a6 a4
   let p1:=nn (fun hu=>k39 hu a0 p0)
   let p2:=fun hu=>k250 hu p1
   let p3:=nn (fun hu=>k16 p2 hu a2)
   let p4:=fun hu=>k297 hu
   let p5:=nn (fun hu=>k411 hu a5 a1 a0 a3 a6 a4)
   let p6:=fun hu=>k258 p5 hu
   let p7:=nn (fun hu=>k69 p4 hu p6)
   k176 p3 p7
  have k446:c 36 = 1 → c 14 ≠ 2 → c 16 ≠ 2 → c 11 ≠ 2 → c 38 ≠ 0 → c 19 ≠ 1 → c 37 ≠ 0 → c 8 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k424 a0 hu
   let p1:=fun hu=>k180 a7 hu
   let p2:=nn (fun hu=>k441 hu a0 a1 a2 a5 p1)
   let p3:=fun hu=>k124 p2 hu
   let p4:=nn (fun hu=>k36 hu p0 p3)
   let p5:=fun hu=>k444 hu p4
   let p6:=nn (fun hu=>k443 p5 hu p4)
   let p7:=fun hu=>k112 hu p6
   let p8:=nn (fun hu=>k17 p7 hu a3)
   let p9:=nn (fun hu=>k383 p8 a1 a4 hu)
   let p10:=fun hu=>k132 p9 hu
   let p11:=fun hu=>k26 hu p9
   let p12:=fun hu=>k212 hu p4
   let p13:=fun hu=>k126 hu a0
   let p14:=nn (fun hu=>k19 p12 p13 hu)
   let p15:=fun hu=>k96 p14 hu
   let p16:=fun hu=>k171 hu a0
   let p17:=fun hu=>k442 hu p15 p16
   let p18:=fun hu=>k14 hu a7
   k445 p10 p11 p17 a1 a5 a6 p18
  have k447:c 41 ≠ 0 → c 37 = 1 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k211 a2 hu
   let p1:=nn (fun hu=>k63 a0 hu p0)
   let p2:=fun hu=>k271 a1 hu
   let p3:=fun hu=>k440 hu p1 p2 a2
   let p4:=fun hu=>k439 hu a0 a1 a2
   let p5:=nn (fun hu=>k56 p4 p2 hu)
   let p6:=fun hu=>k169 hu p5
   let p7:=fun hu=>k149 hu p5
   let p8:=fun hu=>k90 hu p1
   let p9:=fun hu=>k53 hu a1
   let p10:=fun hu=>k446 hu p3 p6 p7 p4 p8 p9 a2
   let p11:=fun hu=>k140 a2 hu
   let p12:=nn (fun hu=>k51 hu p10 p11)
   let p13:=fun hu=>k170 hu p12
   let p14:=fun hu=>k437 hu
   let p15:=fun hu=>k118 hu p12
   let p16:=nn (fun hu=>k30 p15 p8 hu)
   let p17:=fun hu=>k124 p16 hu
   let p18:=nn (fun hu=>k36 hu p14 p17)
   let p19:=fun hu=>k444 hu p18
   let p20:=nn (fun hu=>k443 p19 hu p18)
   let p21:=fun hu=>k112 hu p20
   let p22:=nn (fun hu=>k17 p21 hu p7)
   let p23:=nn (fun hu=>k383 p22 p3 p4 hu)
   let p24:=fun hu=>k132 p23 hu
   let p25:=fun hu=>k26 hu p23
   let p26:=fun hu=>k14 hu a2
   let p27:=nn (fun hu=>k445 p24 p25 hu p3 p8 p9 p26)
   let p28:=fun hu=>k229 p27 hu
   let p29:=nn (fun hu=>k20 p13 hu p28)
   let p30:=fun hu=>k410 hu p9 p25 p24 p3 p26 p8
   let p31:=nn (fun hu=>k39 hu p24 p30)
   let p32:=fun hu=>k204 p31 hu
   let p33:=fun hu=>k180 a2 hu
   let p34:=nn (fun hu=>k67 p32 hu p33)
   k142 p29 p34
  have k448:c 14 ≠ 2 → c 14 ≠ 0 → c 16 ≠ 1 → c 11 ≠ 2 → c 38 ≠ 0 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k21 a1 hu a0)
   let p1:=fun hu=>k248 hu p0
   let p2:=nn (fun hu=>k17 hu p1 a3)
   let p3:=fun hu=>k112 p2 hu
   let p4:=fun hu=>k437 hu
   let p5:=fun hu=>k71 p0 hu
   let p6:=nn (fun hu=>k30 a5 p5 hu)
   let p7:=fun hu=>k124 p6 hu
   let p8:=nn (fun hu=>k36 hu p4 p7)
   let p9:=nn (fun hu=>k443 hu p3 p8)
   k444 p9 p8
  have k449:c 44 = 0 → c 26 ≠ 2 → c 28 ≠ 1 → c 18 ≠ 2 → c 5 ≠ 0 → c 19 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k204 hu a0
   let p1:=nn (fun hu=>k39 p0 hu a1)
   let p2:=fun hu=>k132 hu p1
   let p3:=fun hu=>k173 hu a0
   let p4:=nn (fun hu=>k56 p3 a6 hu)
   let p5:=fun hu=>k169 hu p4
   let p6:=nn (fun hu=>k25 hu p2 p5)
   let p7:=fun hu=>k86 hu p6
   let p8:=fun hu=>k149 hu p4
   let p9:=nn (fun hu=>k448 hu p7 p2 p8 p3 a5)
   let p10:=fun hu=>k108 hu p9
   let p11:=nn (fun hu=>k9 a4 hu p10)
   let p12:=fun hu=>k276 hu p6
   let p13:=fun hu=>k323 hu a2 p10 p12
   let p14:=nn (fun hu=>k28 p13 hu a3)
   k254 p11 p14
  have k450:c 10 = 2 → c 37 = 1 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k252 a0 hu
   let p1:=fun hu=>k55 a1 hu
   let p2:=fun hu=>k240 a1 hu
   let p3:=nn (fun hu=>k447 hu a1 a2)
   let p4:=fun hu=>k78 hu p3
   let p5:=fun hu=>k385 hu p1 p2 p4
   let p6:=fun hu=>k322 hu p5
   let p7:=fun hu=>k231 hu a1
   let p8:=nn (fun hu=>k32 p4 p7 hu)
   let p9:=fun hu=>k226 hu p8
   let p10:=fun hu=>k408 hu p6 p9
   let p11:=fun hu=>k293 hu p3
   let p12:=fun hu=>k89 hu p3
   let p13:=fun hu=>k271 a1 hu
   let p14:=fun hu=>k449 hu p0 p10 p9 p11 p12 p13
   let p15:=fun hu=>k180 a2 hu
   let p16:=nn (fun hu=>k67 p14 hu p15)
   let p17:=fun hu=>k142 hu p16
   let p18:=fun hu=>k229 a0 hu
   let p19:=nn (fun hu=>k20 hu p17 p18)
   let p20:=fun hu=>k170 p19 hu
   let p21:=fun hu=>k140 a2 hu
   let p22:=nn (fun hu=>k51 p20 hu p21)
   let p23:=fun hu=>k126 hu p22
   let p24:=nn (fun hu=>k442 a0 hu p17)
   let p25:=fun hu=>k96 hu p24
   let p26:=nn (fun hu=>k19 hu p23 p25)
   let p27:=fun hu=>k212 p26 hu
   let p28:=fun hu=>k437 hu
   let p29:=fun hu=>k119 hu p22
   let p30:=nn (fun hu=>k30 p12 p29 hu)
   let p31:=fun hu=>k124 p30 hu
   k36 p27 p28 p31
  have k451:c 26 = 0 → c 10 ≠ 2 → c 28 ≠ 1 → c 18 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=fun hu=>k297 hu
   let p2:=fun hu=>k250 hu a0
   let p3:=nn (fun hu=>k16 p2 hu a1)
   let p4:=fun hu=>k176 p3 hu
   let p5:=nn (fun hu=>k69 p1 p4 hu)
   let p6:=fun hu=>k258 hu p5
   let p7:=nn (fun hu=>k49 p0 hu p6)
   let p8:=fun hu=>k218 hu p7
   let p9:=fun hu=>k409 hu p8 p6
   let p10:=nn (fun hu=>k42 hu a2 p9)
   let p11:=fun hu=>k221 hu p10
   let p12:=nn (fun hu=>k28 p11 hu a3)
   let p13:=fun hu=>k254 hu p12
   let p14:=fun hu=>k201 hu p10
   let p15:=nn (fun hu=>k2 p14 p8 hu)
   let p16:=fun hu=>k200 p15 hu
   k9 a4 p13 p16
  have k452:c 5 = 1 → c 34 ≠ 2 → c 28 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=nn (fun hu=>k28 hu p0 a3)
   let p2:=fun hu=>k199 hu a0
   let p3:=fun hu=>k409 hu p2 a1
   let p4:=nn (fun hu=>k42 hu a2 p3)
   k221 p1 p4
  have k453:c 16 ≠ 1 → c 14 ≠ 2 → c 16 ≠ 2 → c 19 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k25 hu a0 a2)
   let p1:=fun hu=>k86 hu p0
   let p2:=fun hu=>k167 p0 hu
   let p3:=nn (fun hu=>k448 a1 p1 a0 hu p2 a3)
   let p4:=nn (fun hu=>k56 p2 a4 hu)
   k149 p3 p4
  have k454:c 26 = 2 → c 28 ≠ 1 → c 18 ≠ 2 → c 5 ≠ 0 → c 19 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=fun hu=>k452 hu p0 a1 a2
   let p2:=nn (fun hu=>k9 a3 p1 hu)
   let p3:=fun hu=>k108 p2 hu
   let p4:=fun hu=>k133 hu a0
   let p5:=nn (fun hu=>k453 hu p3 p4 a4 a5)
   let p6:=fun hu=>k277 hu p5
   let p7:=fun hu=>k200 hu p2
   let p8:=nn (fun hu=>k2 hu p6 p7)
   let p9:=fun hu=>k409 hu p6 p0
   let p10:=nn (fun hu=>k42 hu a1 p9)
   k201 p8 p10
  have k455:c 37 = 1 → c 8 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k55 a0 hu
   let p1:=fun hu=>k240 a0 hu
   let p2:=nn (fun hu=>k447 hu a0 a1)
   let p3:=fun hu=>k78 hu p2
   let p4:=fun hu=>k385 hu p0 p1 p3
   let p5:=fun hu=>k322 hu p4
   let p6:=fun hu=>k231 hu a0
   let p7:=nn (fun hu=>k32 p3 p6 hu)
   let p8:=fun hu=>k226 hu p7
   let p9:=fun hu=>k408 hu p5 p8
   let p10:=fun hu=>k293 hu p2
   let p11:=fun hu=>k89 hu p2
   let p12:=fun hu=>k271 a0 hu
   let p13:=fun hu=>k454 hu p9 p8 p10 p11 p12
   let p14:=fun hu=>k449 hu p13 p9 p8 p10 p11 p12
   let p15:=fun hu=>k450 hu a0 a1
   let p16:=fun hu=>k451 hu p15 p9 p8 p10
   let p17:=nn (fun hu=>k39 p16 hu p13)
   let p18:=fun hu=>k205 p17 hu
   let p19:=fun hu=>k180 a1 hu
   k67 p14 p18 p19
  have k456:c 28 ≠ 1 → c 18 ≠ 2 → c 38 ≠ 1 → c 41 = 0 → c 26 ≠ 2 → c 8 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k293 hu a3
   let p1:=fun hu=>k89 hu a3
   let p2:=fun hu=>k449 hu a4 a0 a1 p0 p1 a2
   let p3:=fun hu=>k180 a5 hu
   let p4:=nn (fun hu=>k67 p2 hu p3)
   let p5:=fun hu=>k142 hu p4
   let p6:=fun hu=>k205 hu p4
   let p7:=nn (fun hu=>k39 hu p6 a4)
   let p8:=nn (fun hu=>k451 p7 hu a0 a1 p0)
   let p9:=fun hu=>k229 p8 hu
   let p10:=nn (fun hu=>k20 hu p5 p9)
   let p11:=fun hu=>k170 p10 hu
   let p12:=fun hu=>k140 a5 hu
   let p13:=nn (fun hu=>k51 p11 hu p12)
   let p14:=fun hu=>k126 hu p13
   let p15:=nn (fun hu=>k442 p8 hu p5)
   let p16:=fun hu=>k96 hu p15
   let p17:=nn (fun hu=>k19 hu p14 p16)
   let p18:=fun hu=>k212 p17 hu
   let p19:=fun hu=>k78 hu a3
   let p20:=fun hu=>k435 p19 hu
   let p21:=fun hu=>k119 hu p13
   let p22:=nn (fun hu=>k30 p1 p21 hu)
   let p23:=fun hu=>k124 p22 hu
   k36 p18 p20 p23
  have k457:c 42 = 2 → c 11 ≠ 2 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k246 a2 hu
   let p1:=fun hu=>k455 hu a2
   let p2:=nn (fun hu=>k52 hu p1 p0)
   let p3:=fun hu=>k230 hu p2
   let p4:=nn (fun hu=>k385 a0 p0 hu p3)
   let p5:=fun hu=>k285 hu p4
   let p6:=nn (fun hu=>k17 hu p5 a1)
   let p7:=fun hu=>k112 p6 hu
   let p8:=fun hu=>k437 hu
   let p9:=fun hu=>k302 hu
   let p10:=fun hu=>k157 hu a0
   let p11:=nn (fun hu=>k33 hu p9 p10)
   let p12:=fun hu=>k187 p11 hu
   let p13:=fun hu=>k281 hu p4
   let p14:=nn (fun hu=>k45 p12 p13 hu)
   let p15:=fun hu=>k117 hu p14
   let p16:=nn (fun hu=>k36 hu p8 p15)
   let p17:=nn (fun hu=>k443 hu p7 p16)
   k444 p17 p16
  have k458:c 38 ≠ 1 → c 41 = 0 → c 26 ≠ 2 → c 8 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k455 hu a3
   let p1:=fun hu=>k246 a3 hu
   let p2:=nn (fun hu=>k52 hu p0 p1)
   let p3:=fun hu=>k270 p2 hu
   let p4:=nn (fun hu=>k56 p3 a0 hu)
   let p5:=fun hu=>k149 hu p4
   let p6:=fun hu=>k457 hu p5 a3
   let p7:=fun hu=>k322 hu p6
   let p8:=fun hu=>k78 hu a1
   let p9:=fun hu=>k321 hu p8 p6
   let p10:=fun hu=>k408 hu p7 p9
   k456 p10 p9 a0 a1 a2 a3
  have k459:c 14 = 2 → c 28 ≠ 1 → c 18 ≠ 2 → c 16 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k108 hu a0
   let p1:=fun hu=>k88 a0 hu
   let p2:=nn (fun hu=>k25 hu a3 p1)
   let p3:=fun hu=>k276 hu p2
   let p4:=fun hu=>k323 hu a1 p0 p3
   let p5:=nn (fun hu=>k9 a4 hu p0)
   let p6:=fun hu=>k254 p5 hu
   k28 p4 p6 a2
  have k460:c 11 ≠ 2 → c 14 ≠ 2 → c 16 ≠ 1 → c 11 ≠ 1 → c 19 ≠ 0 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k17 hu a3 a0)
   let p1:=fun hu=>k247 p0 hu
   k448 a1 p1 a2 a0 a5 a4
  have k461:c 42 ≠ 2 → c 16 ≠ 1 → c 11 ≠ 1 → c 5 ≠ 0 → c 19 ≠ 0 → c 8 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k322 hu a0
   let p2:=fun hu=>k455 hu a5
   let p3:=fun hu=>k246 a5 hu
   let p4:=nn (fun hu=>k52 hu p2 p3)
   let p5:=fun hu=>k230 hu p4
   let p6:=fun hu=>k321 hu p5 a0
   let p7:=fun hu=>k408 hu p1 p6
   let p8:=fun hu=>k459 hu p7 p6 a1 a3
   let p9:=fun hu=>k270 p4 hu
   let p10:=nn (fun hu=>k460 hu p8 a1 a2 a4 p9)
   let p11:=fun hu=>k114 p10 hu
   let p12:=fun hu=>k315 p11 hu
   let p13:=fun hu=>k358 hu p11 p12
   let p14:=nn (fun hu=>k36 hu p0 p13)
   let p15:=fun hu=>k286 p10 hu
   let p16:=nn (fun hu=>k365 p15 a0 p2 p5 hu)
   k115 p14 p16
  have k462:c 41 = 0 → c 26 ≠ 2 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k458 hu a0 a1 a2)
   let p1:=fun hu=>k168 hu p0
   let p2:=fun hu=>k148 hu p0
   let p3:=fun hu=>k293 hu a0
   let p4:=fun hu=>k89 hu a0
   let p5:=nn (fun hu=>k461 hu p1 p2 p3 p4 a2)
   let p6:=nn (fun hu=>k457 p5 hu a2)
   let p7:=fun hu=>k57 hu p0
   let p8:=fun hu=>k174 p0 hu
   let p9:=fun hu=>k180 a2 hu
   let p10:=nn (fun hu=>k67 hu p8 p9)
   let p11:=fun hu=>k204 hu p10
   let p12:=nn (fun hu=>k39 p11 hu a1)
   let p13:=fun hu=>k302 hu
   let p14:=fun hu=>k157 hu p5
   let p15:=nn (fun hu=>k33 hu p13 p14)
   let p16:=fun hu=>k187 p15 hu
   let p17:=fun hu=>k78 hu a0
   let p18:=fun hu=>k64 a0 hu
   let p19:=fun hu=>k421 p17 hu p18 p5
   k384 p6 a0 p7 p12 p16 p19
  have k463:c 24 = 2 → c 41 = 1 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k124 hu a0
   let p1:=fun hu=>k90 hu a1
   let p2:=nn (fun hu=>k30 hu p1 p0)
   let p3:=fun hu=>k118 p2 hu
   let p4:=fun hu=>k140 a2 hu
   let p5:=nn (fun hu=>k51 p3 hu p4)
   let p6:=fun hu=>k171 hu p5
   let p7:=fun hu=>k37 hu a0
   let p8:=nn (fun hu=>k398 p5 p7 hu p0)
   let p9:=fun hu=>k229 p8 hu
   let p10:=nn (fun hu=>k20 hu p6 p9)
   let p11:=fun hu=>k141 p10 hu
   let p12:=fun hu=>k180 a2 hu
   let p13:=nn (fun hu=>k67 p11 hu p12)
   let p14:=fun hu=>k174 hu p13
   let p15:=fun hu=>k440 hu a1 p14 a2
   let p16:=nn (fun hu=>k441 p0 p5 p15 hu p1 p12)
   let p17:=fun hu=>k455 hu a2
   let p18:=fun hu=>k246 a2 hu
   let p19:=nn (fun hu=>k52 hu p17 p18)
   let p20:=fun hu=>k270 p19 hu
   let p21:=nn (fun hu=>k56 p20 p14 hu)
   k169 p16 p21
  have k464:c 26 ≠ 2 → c 8 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k462 hu a0 a1
   let p2:=fun hu=>k211 a1 hu
   let p3:=nn (fun hu=>k63 p1 hu p2)
   let p4:=fun hu=>k463 hu p3 a1
   let p5:=nn (fun hu=>k36 hu p0 p4)
   let p6:=fun hu=>k212 hu p5
   let p7:=fun hu=>k444 hu p5
   let p8:=nn (fun hu=>k443 p7 hu p5)
   let p9:=fun hu=>k112 hu p8
   let p10:=fun hu=>k455 hu a1
   let p11:=fun hu=>k246 a1 hu
   let p12:=nn (fun hu=>k52 hu p10 p11)
   let p13:=fun hu=>k230 hu p12
   let p14:=fun hu=>k79 hu p3
   let p15:=nn (fun hu=>k32 p13 p14 hu)
   let p16:=fun hu=>k235 p15 hu
   let p17:=fun hu=>k270 p12 hu
   let p18:=fun hu=>k115 p5 hu
   let p19:=fun hu=>k382 hu p16 p11 p17 p18
   let p20:=nn (fun hu=>k17 p9 hu p19)
   let p21:=fun hu=>k122 hu p5
   let p22:=fun hu=>k90 hu p3
   let p23:=nn (fun hu=>k30 p21 p22 hu)
   let p24:=fun hu=>k72 hu p23
   let p25:=nn (fun hu=>k383 p20 p24 p17 hu)
   let p26:=fun hu=>k132 p25 hu
   let p27:=nn (fun hu=>k39 hu p26 a0)
   let p28:=fun hu=>k322 hu p16
   let p29:=fun hu=>k226 hu p15
   let p30:=fun hu=>k408 hu p28 p29
   let p31:=fun hu=>k248 p20 hu
   let p32:=nn (fun hu=>k21 hu p31 p24)
   let p33:=fun hu=>k106 hu p32
   let p34:=nn (fun hu=>k451 p27 hu p30 p29 p33)
   let p35:=fun hu=>k148 p20 hu
   let p36:=fun hu=>k449 hu a0 p30 p29 p33 p21 p35
   let p37:=fun hu=>k180 a1 hu
   let p38:=nn (fun hu=>k67 p36 hu p37)
   let p39:=fun hu=>k142 hu p38
   let p40:=nn (fun hu=>k442 p34 hu p39)
   let p41:=fun hu=>k96 hu p40
   let p42:=nn (fun hu=>k19 p6 hu p41)
   let p43:=fun hu=>k229 p34 hu
   let p44:=nn (fun hu=>k20 hu p39 p43)
   let p45:=fun hu=>k170 p44 hu
   let p46:=fun hu=>k140 a1 hu
   let p47:=nn (fun hu=>k51 p45 hu p46)
   k126 p42 p47
  have k465:c 41 ≠ 0 → c 24 = 0 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k444 hu a1
   let p1:=nn (fun hu=>k443 p0 hu a1)
   let p2:=fun hu=>k112 hu p1
   let p3:=fun hu=>k455 hu a2
   let p4:=fun hu=>k246 a2 hu
   let p5:=nn (fun hu=>k52 hu p3 p4)
   let p6:=fun hu=>k230 hu p5
   let p7:=fun hu=>k211 a2 hu
   let p8:=nn (fun hu=>k63 a0 hu p7)
   let p9:=fun hu=>k79 hu p8
   let p10:=nn (fun hu=>k32 p6 p9 hu)
   let p11:=fun hu=>k235 p10 hu
   let p12:=fun hu=>k270 p5 hu
   let p13:=fun hu=>k115 a1 hu
   let p14:=fun hu=>k382 hu p11 p4 p12 p13
   let p15:=nn (fun hu=>k17 p2 hu p14)
   let p16:=fun hu=>k122 hu a1
   let p17:=fun hu=>k90 hu p8
   let p18:=nn (fun hu=>k30 p16 p17 hu)
   let p19:=fun hu=>k72 hu p18
   let p20:=nn (fun hu=>k464 hu a2)
   let p21:=fun hu=>k41 hu p20
   let p22:=fun hu=>k238 p20 hu
   let p23:=nn (fun hu=>k387 p17 hu p19 a0 p21 p22)
   let p24:=fun hu=>k26 p23 hu
   k383 p15 p19 p12 p24
  have k466:c 11 ≠ 2 → c 24 = 0 → c 8 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k465 hu a1 a2)
   let p1:=fun hu=>k293 hu p0
   let p2:=nn (fun hu=>k464 hu a2)
   let p3:=fun hu=>k238 p2 hu
   let p4:=fun hu=>k457 hu a0 a2
   let p5:=fun hu=>k322 hu p4
   let p6:=fun hu=>k78 hu p0
   let p7:=fun hu=>k321 hu p6 p4
   let p8:=fun hu=>k408 hu p5 p7
   let p9:=fun hu=>k452 hu p3 p8 p7
   let p10:=nn (fun hu=>k9 p1 p9 hu)
   let p11:=fun hu=>k108 p10 hu
   let p12:=fun hu=>k122 hu a1
   let p13:=nn (fun hu=>k454 p2 p8 p7 p1 p12 hu)
   let p14:=fun hu=>k168 hu p13
   let p15:=fun hu=>k148 hu p13
   let p16:=fun hu=>k455 hu a2
   let p17:=fun hu=>k246 a2 hu
   let p18:=nn (fun hu=>k52 hu p16 p17)
   let p19:=fun hu=>k270 p18 hu
   k460 a0 p11 p14 p15 p12 p19
  have k467:c 5 = 2 → c 0 ≠ 0 → c 42 = 2 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k2 a1 hu p0)
   let p2:=fun hu=>k255 a0 hu
   let p3:=nn (fun hu=>k363 a2 p2 a3 hu)
   k202 p1 p3
  have k468:c 24 = 0 → c 8 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k465 hu a0 a1)
   let p1:=fun hu=>k293 hu p0
   let p2:=nn (fun hu=>k464 hu a1)
   let p3:=fun hu=>k238 p2 hu
   let p4:=fun hu=>k40 hu p2
   let p5:=fun hu=>k455 hu a1
   let p6:=fun hu=>k246 a1 hu
   let p7:=nn (fun hu=>k52 hu p5 p6)
   let p8:=fun hu=>k270 p7 hu
   let p9:=nn (fun hu=>k466 hu a0 a1)
   let p10:=fun hu=>k249 p9 hu
   let p11:=fun hu=>k18 hu p9
   let p12:=nn (fun hu=>k423 hu p1 p3 p4 p8 p10 p11)
   let p13:=fun hu=>k286 p9 hu
   let p14:=fun hu=>k78 hu p0
   let p15:=fun hu=>k115 a0 hu
   let p16:=nn (fun hu=>k365 p13 hu p5 p14 p15)
   let p17:=nn (fun hu=>k467 p12 hu p16 p14)
   let p18:=fun hu=>k276 p17 hu
   let p19:=fun hu=>k149 p9 hu
   let p20:=nn (fun hu=>k56 p8 hu p19)
   let p21:=fun hu=>k168 hu p20
   let p22:=fun hu=>k133 hu p2
   k25 p18 p21 p22
  have k469:c 40 ≠ 2 → c 24 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k315 a0 hu
   k358 a1 a0 p0
  have k470:c 8 = 2 → False :=fun a0=>
   let p0:=fun hu=>k468 hu a0
   let p1:=fun hu=>k437 hu
   let p2:=nn (fun hu=>k36 p0 p1 hu)
   let p3:=nn (fun hu=>k469 hu p2)
   let p4:=fun hu=>k114 hu p3
   let p5:=fun hu=>k463 p2 hu a0
   let p6:=fun hu=>k211 a0 hu
   let p7:=nn (fun hu=>k63 hu p5 p6)
   let p8:=fun hu=>k293 hu p7
   let p9:=nn (fun hu=>k464 hu a0)
   let p10:=fun hu=>k238 p9 hu
   let p11:=fun hu=>k457 hu p4 a0
   let p12:=fun hu=>k322 hu p11
   let p13:=fun hu=>k455 hu a0
   let p14:=fun hu=>k246 a0 hu
   let p15:=nn (fun hu=>k52 hu p13 p14)
   let p16:=fun hu=>k230 hu p15
   let p17:=fun hu=>k321 hu p16 p11
   let p18:=fun hu=>k408 hu p12 p17
   let p19:=fun hu=>k452 hu p10 p18 p17
   let p20:=nn (fun hu=>k9 p8 p19 hu)
   let p21:=fun hu=>k108 p20 hu
   let p22:=fun hu=>k89 hu p7
   let p23:=nn (fun hu=>k454 p9 p18 p17 p8 p22 hu)
   let p24:=fun hu=>k168 hu p23
   let p25:=fun hu=>k148 hu p23
   let p26:=fun hu=>k270 p15 hu
   k460 p4 p21 p24 p25 p22 p26
  have k471:c 14 ≠ 2 → c 5 ≠ 0 → c 11 = 0 → c 42 ≠ 2 → c 19 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k247 a2 hu
   let p1:=nn (fun hu=>k21 p0 hu a0)
   let p2:=fun hu=>k87 p1 hu
   let p3:=fun hu=>k147 a2 hu
   let p4:=nn (fun hu=>k448 a0 p0 p2 a5 p3 hu)
   let p5:=fun hu=>k89 p4 hu
   let p6:=fun hu=>k107 hu p1
   let p7:=nn (fun hu=>k9 a1 p6 hu)
   let p8:=fun hu=>k295 p7 hu
   let p9:=nn (fun hu=>k63 p5 hu p8)
   let p10:=fun hu=>k210 hu p9
   let p11:=fun hu=>k470 hu
   let p12:=nn (fun hu=>k13 hu p10 p11)
   let p13:=fun hu=>k178 p12 hu
   let p14:=fun hu=>k370 p7 a5 p5 p0 a3 hu
   let p15:=nn (fun hu=>k67 p13 hu p14)
   let p16:=fun hu=>k174 hu p15
   let p17:=nn (fun hu=>k56 p3 p16 hu)
   let p18:=fun hu=>k169 hu p17
   let p19:=nn (fun hu=>k25 hu p2 p18)
   let p20:=fun hu=>k131 p19 hu
   let p21:=fun hu=>k205 hu p15
   let p22:=nn (fun hu=>k39 p20 p21 hu)
   let p23:=fun hu=>k71 p1 hu
   let p24:=fun hu=>k441 a4 hu a0 p18 p23 p14
   let p25:=nn (fun hu=>k389 p15 hu p11 p24)
   let p26:=nn (fun hu=>k403 p25 hu p21)
   k238 p22 p26
  have k472:c 5 ≠ 0 → c 18 ≠ 2 → c 11 = 0 → c 42 ≠ 2 → c 19 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k471 hu a0 a2 a3 a4 a5)
   let p1:=fun hu=>k108 hu p0
   let p2:=nn (fun hu=>k9 a0 hu p1)
   let p3:=fun hu=>k254 p2 hu
   let p4:=nn (fun hu=>k28 hu p3 a1)
   let p5:=fun hu=>k147 a2 hu
   let p6:=fun hu=>k322 hu a3
   let p7:=fun hu=>k408 hu p6 a1
   let p8:=nn (fun hu=>k459 p0 p7 a1 hu a0)
   let p9:=fun hu=>k168 p8 hu
   let p10:=nn (fun hu=>k56 p5 p9 hu)
   let p11:=fun hu=>k272 hu p10
   let p12:=fun hu=>k132 p8 hu
   let p13:=nn (fun hu=>k452 p2 hu p7 a1)
   let p14:=fun hu=>k238 hu p13
   let p15:=nn (fun hu=>k39 hu p12 p14)
   let p16:=fun hu=>k204 p15 hu
   let p17:=nn (fun hu=>k402 p4 p11 p9 p16 hu p1)
   let p18:=fun hu=>k209 hu p17
   let p19:=fun hu=>k175 p10 hu
   let p20:=nn (fun hu=>k67 p16 hu p19)
   let p21:=fun hu=>k179 hu p20
   let p22:=fun hu=>k470 hu
   k13 p18 p21 p22
  have k473:c 14 = 2 → c 37 = 1 → c 41 ≠ 0 → c 18 ≠ 0 → c 38 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k455 a1 hu
   let p1:=nn (fun hu=>k434 a1 p0 a4 a2 a0 hu)
   let p2:=fun hu=>k437 hu
   let p3:=fun hu=>k72 a0 hu
   let p4:=nn (fun hu=>k398 p1 p2 hu p3)
   let p5:=fun hu=>k271 a1 hu
   let p6:=fun hu=>k245 hu a1
   let p7:=nn (fun hu=>k13 hu p6 p0)
   let p8:=fun hu=>k178 p7 hu
   let p9:=fun hu=>k393 hu a3 p5 a0 p8
   let p10:=nn (fun hu=>k56 a4 p5 hu)
   let p11:=fun hu=>k175 p10 hu
   let p12:=nn (fun hu=>k67 p8 hu p11)
   let p13:=fun hu=>k205 hu p12
   k403 p4 p9 p13
  have k474:c 20 ≠ 0 → c 11 = 0 → c 42 ≠ 2 → c 24 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k247 a1 hu
   let p1:=fun hu=>k321 hu a0 a2
   let p2:=fun hu=>k124 hu a3
   let p3:=nn (fun hu=>k472 hu p1 a1 a2 p2 a4)
   let p4:=fun hu=>k10 p3 hu
   let p5:=fun hu=>k322 hu a2
   let p6:=fun hu=>k198 hu p3
   let p7:=fun hu=>k470 hu
   let p8:=nn (fun hu=>k329 p4 p1 a0 p5 hu p6 p7)
   let p9:=fun hu=>k293 p3 hu
   let p10:=fun hu=>k253 p3 hu
   let p11:=fun hu=>k147 a1 hu
   let p12:=fun hu=>k214 hu a3
   let p13:=fun hu=>k473 hu p8 p9 p10 p11 p12
   let p14:=nn (fun hu=>k21 p0 hu p13)
   let p15:=fun hu=>k87 p14 hu
   let p16:=fun hu=>k271 p8 hu
   let p17:=nn (fun hu=>k56 p11 p16 hu)
   let p18:=fun hu=>k169 hu p17
   let p19:=nn (fun hu=>k25 hu p15 p18)
   let p20:=fun hu=>k131 p19 hu
   let p21:=fun hu=>k245 hu p8
   let p22:=nn (fun hu=>k13 hu p21 p7)
   let p23:=fun hu=>k178 p22 hu
   let p24:=fun hu=>k175 p17 hu
   let p25:=nn (fun hu=>k67 p23 hu p24)
   let p26:=fun hu=>k205 hu p25
   let p27:=nn (fun hu=>k39 p20 p26 hu)
   let p28:=fun hu=>k71 p14 hu
   let p29:=fun hu=>k441 p2 hu p13 p18 p28 p24
   let p30:=nn (fun hu=>k389 p25 hu p7 p29)
   let p31:=nn (fun hu=>k403 p30 hu p26)
   k238 p27 p31
  have k475:c 11 = 0 → c 42 ≠ 2 → c 24 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 a0 hu
   let p1:=nn (fun hu=>k474 hu a0 a1 a2 a3)
   let p2:=fun hu=>k230 p1 hu
   let p3:=fun hu=>k284 a0 hu
   let p4:=fun hu=>k233 p1 hu
   let p5:=nn (fun hu=>k65 p4 hu a1)
   let p6:=fun hu=>k84 hu p5
   let p7:=nn (fun hu=>k60 p3 p6 hu)
   let p8:=fun hu=>k241 hu p7
   let p9:=nn (fun hu=>k52 p2 hu p8)
   let p10:=fun hu=>k78 p1 hu
   let p11:=fun hu=>k224 hu p1
   let p12:=fun hu=>k147 a0 hu
   let p13:=fun hu=>k214 hu a2
   let p14:=fun hu=>k473 hu p9 p10 p11 p12 p13
   let p15:=nn (fun hu=>k21 p0 hu p14)
   let p16:=fun hu=>k87 p15 hu
   let p17:=fun hu=>k325 hu p2 p6 a3
   let p18:=nn (fun hu=>k56 p12 p17 hu)
   let p19:=fun hu=>k169 hu p18
   let p20:=nn (fun hu=>k25 hu p16 p19)
   let p21:=fun hu=>k131 p20 hu
   let p22:=fun hu=>k245 hu p9
   let p23:=fun hu=>k470 hu
   let p24:=nn (fun hu=>k13 hu p22 p23)
   let p25:=fun hu=>k178 p24 hu
   let p26:=fun hu=>k175 p18 hu
   let p27:=nn (fun hu=>k67 p25 hu p26)
   let p28:=fun hu=>k205 hu p27
   let p29:=nn (fun hu=>k39 p21 p28 hu)
   let p30:=fun hu=>k124 hu a2
   let p31:=fun hu=>k71 p15 hu
   let p32:=fun hu=>k441 p30 hu p14 p19 p31 p26
   let p33:=nn (fun hu=>k389 p27 hu p23 p32)
   let p34:=nn (fun hu=>k403 p33 hu p28)
   k238 p29 p34
  have k476:c 44 ≠ 0 → c 5 ≠ 2 → c 41 ≠ 0 → c 36 ≠ 1 → c 0 ≠ 1 → c 26 ≠ 1 → c 38 = 2 → c 38 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k175 a6 hu
   let p1:=nn (fun hu=>k67 a0 hu p0)
   let p2:=fun hu=>k470 hu
   let p3:=nn (fun hu=>k389 p1 hu p2 a3)
   let p4:=nn (fun hu=>k403 p3 hu a5)
   let p5:=fun hu=>k219 hu p4
   let p6:=nn (fun hu=>k2 hu a4 p5)
   let p7:=fun hu=>k296 hu
   let p8:=fun hu=>k105 hu p4
   let p9:=nn (fun hu=>k15 p7 hu p8)
   let p10:=fun hu=>k76 p9 hu
   let p11:=fun hu=>k272 hu a6
   let p12:=fun hu=>k402 hu p11 a7 a0 a2 a1
   k392 p6 p10 p12 a1
  have k477:c 44 = 0 → c 26 ≠ 1 → c 5 ≠ 0 → c 19 ≠ 0 → c 37 ≠ 2 → c 38 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k204 hu a0
   let p1:=nn (fun hu=>k39 p0 a1 hu)
   let p2:=fun hu=>k322 hu a6
   let p3:=fun hu=>k178 hu a0
   let p4:=fun hu=>k470 hu
   let p5:=nn (fun hu=>k13 p3 hu p4)
   let p6:=fun hu=>k245 p5 hu
   let p7:=nn (fun hu=>k52 hu p6 a4)
   let p8:=fun hu=>k230 hu p7
   let p9:=fun hu=>k321 hu p8 a6
   let p10:=fun hu=>k408 hu p2 p9
   k454 p1 p10 p9 a2 a3 a5
  have k478:c 14 ≠ 2 → c 38 ≠ 0 → c 11 = 1 → c 42 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k383 a2 a0 a1 hu)
   let p1:=fun hu=>k132 p0 hu
   let p2:=fun hu=>k248 a2 hu
   let p3:=nn (fun hu=>k21 hu p2 a0)
   let p4:=fun hu=>k106 hu p3
   let p5:=fun hu=>k70 p3 hu
   let p6:=fun hu=>k148 a2 hu
   let p7:=nn (fun hu=>k56 a1 p6 hu)
   let p8:=fun hu=>k272 hu p7
   let p9:=fun hu=>k477 hu p1 p4 p5 p8 p6 a3
   let p10:=fun hu=>k175 p7 hu
   let p11:=nn (fun hu=>k67 p9 hu p10)
   let p12:=fun hu=>k179 hu p11
   let p13:=fun hu=>k470 hu
   let p14:=nn (fun hu=>k13 hu p12 p13)
   let p15:=fun hu=>k209 p14 hu
   let p16:=nn (fun hu=>k30 p5 hu a4)
   let p17:=fun hu=>k119 p16 hu
   let p18:=fun hu=>k277 hu p0
   let p19:=nn (fun hu=>k476 p9 hu p15 p17 p18 p1 p7 p6 a4)
   let p20:=fun hu=>k90 p16 hu
   let p21:=nn (fun hu=>k63 p15 p20 hu)
   k295 p19 p21
  have k479:c 44 ≠ 0 → c 41 ≠ 0 → c 14 = 2 → c 38 ≠ 0 → c 38 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k56 a3 a4 hu)
   let p1:=fun hu=>k272 hu p0
   let p2:=fun hu=>k108 hu a2
   let p3:=fun hu=>k402 hu p1 a4 a0 a1 p2
   let p4:=fun hu=>k473 a2 hu a1 p3 a3 a5
   let p5:=nn (fun hu=>k52 hu p4 p1)
   let p6:=fun hu=>k470 hu
   k390 p5 p6 a4 a0
  have k480:c 44 = 0 → c 14 = 2 → c 37 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k204 hu a0
   let p1:=fun hu=>k322 hu a3
   let p2:=fun hu=>k178 hu a0
   let p3:=fun hu=>k470 hu
   let p4:=nn (fun hu=>k13 p2 hu p3)
   let p5:=fun hu=>k245 p4 hu
   let p6:=nn (fun hu=>k52 hu p5 a2)
   let p7:=fun hu=>k230 hu p6
   let p8:=fun hu=>k321 hu p7 a3
   let p9:=fun hu=>k408 hu p1 p8
   let p10:=fun hu=>k108 hu a1
   let p11:=nn (fun hu=>k329 p10 p8 p7 p1 p5 hu p3)
   let p12:=fun hu=>k198 p11 hu
   let p13:=nn (fun hu=>k459 a1 p9 p8 hu p12)
   let p14:=fun hu=>k132 p13 hu
   let p15:=nn (fun hu=>k39 p0 p14 hu)
   let p16:=fun hu=>k201 p11 hu
   let p17:=nn (fun hu=>k42 p16 p9 hu)
   let p18:=fun hu=>k3 p11 hu
   let p19:=nn (fun hu=>k409 p17 p18 hu)
   k238 p15 p19
  have k481:c 38 ≠ 0 → c 11 = 1 → c 42 ≠ 2 → c 24 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k124 hu a3
   let p1:=nn (fun hu=>k478 hu a0 a1 a2 p0)
   let p2:=fun hu=>k148 a1 hu
   let p3:=nn (fun hu=>k56 a0 p2 hu)
   let p4:=fun hu=>k272 hu p3
   let p5:=fun hu=>k480 hu p1 p4 a2
   let p6:=fun hu=>k175 p3 hu
   let p7:=nn (fun hu=>k67 p5 hu p6)
   let p8:=fun hu=>k179 hu p7
   let p9:=fun hu=>k470 hu
   let p10:=nn (fun hu=>k13 hu p8 p9)
   let p11:=fun hu=>k214 hu a3
   let p12:=nn (fun hu=>k479 p5 hu p1 a0 p2 p11)
   k209 p10 p12
  have k482:c 41 = 0 → c 37 ≠ 0 → c 39 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k209 hu a0
   let p1:=fun hu=>k470 hu
   let p2:=nn (fun hu=>k13 p0 hu p1)
   let p3:=fun hu=>k245 p2 hu
   let p4:=nn (fun hu=>k52 a1 p3 hu)
   let p5:=fun hu=>k241 p4 hu
   let p6:=fun hu=>k78 hu a0
   let p7:=nn (fun hu=>k365 p5 a3 p3 p6 hu)
   let p8:=nn (fun hu=>k60 hu a2 p5)
   k280 p7 p8
  have k483:c 34 = 2 → c 0 ≠ 1 → c 5 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k219 hu a0
   let p1:=nn (fun hu=>k2 hu a1 p0)
   let p2:=fun hu=>k296 hu
   let p3:=fun hu=>k105 hu a0
   let p4:=nn (fun hu=>k15 p2 hu p3)
   let p5:=fun hu=>k76 p4 hu
   k392 p1 p5 a3 a2
  have k484:c 26 ≠ 1 → c 26 ≠ 0 → c 34 ≠ 2 → c 44 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k39 a1 a0 hu)
   let p1:=fun hu=>k206 p0 hu
   let p2:=nn (fun hu=>k67 a3 hu p1)
   let p3:=fun hu=>k252 hu p0
   let p4:=fun hu=>k470 hu
   let p5:=nn (fun hu=>k389 p2 p3 p4 hu)
   let p6:=fun hu=>k437 hu
   k398 p5 p6 p3 a4
  have k485:c 34 = 0 → c 34 ≠ 2 → c 42 ≠ 2 → c 24 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k475 hu a2 a3 a4
   let p1:=nn (fun hu=>k17 p0 hu a4)
   let p2:=nn (fun hu=>k481 hu p1 a2 a3)
   let p3:=fun hu=>k173 p2 hu
   let p4:=fun hu=>k236 hu a0
   let p5:=fun hu=>k124 hu a3
   let p6:=nn (fun hu=>k484 hu p4 a1 p3 p5)
   let p7:=fun hu=>k205 p6 hu
   let p8:=fun hu=>k167 hu p2
   let p9:=fun hu=>k248 p1 hu
   let p10:=nn (fun hu=>k307 p6 p8 p9 hu a1)
   let p11:=fun hu=>k285 p1 hu
   let p12:=fun hu=>k217 hu a0
   let p13:=nn (fun hu=>k469 hu a3)
   let p14:=nn (fun hu=>k380 p13 hu)
   let p15:=fun hu=>k319 p10 p11 p12 p14 hu
   k67 p3 p7 p15
  have k486:c 34 ≠ 2 → c 42 ≠ 2 → c 24 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k475 hu a1 a2 a3
   let p1:=nn (fun hu=>k17 p0 hu a3)
   let p2:=nn (fun hu=>k481 hu p1 a1 a2)
   let p3:=fun hu=>k173 p2 hu
   let p4:=nn (fun hu=>k469 hu a2)
   let p5:=nn (fun hu=>k380 p4 hu)
   let p6:=fun hu=>k297 hu
   let p7:=fun hu=>k485 hu a0 a1 a2 a3
   let p8:=nn (fun hu=>k49 p7 hu a0)
   let p9:=fun hu=>k257 p8 hu
   let p10:=nn (fun hu=>k69 p6 p9 hu)
   let p11:=fun hu=>k331 p5 hu p10
   let p12:=nn (fun hu=>k67 p3 hu p11)
   let p13:=fun hu=>k237 hu p8
   let p14:=fun hu=>k403 hu a0 p13
   let p15:=fun hu=>k470 hu
   let p16:=fun hu=>k37 hu a2
   let p17:=fun hu=>k124 hu a2
   let p18:=fun hu=>k398 hu p16 p14 p17
   k389 p12 p14 p15 p18
  have k487:c 18 ≠ 0 → c 34 = 2 → c 41 ≠ 0 → c 44 ≠ 0 → c 14 ≠ 1 → c 38 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k393 a1 a0 a5 hu a3
   let p1:=nn (fun hu=>k21 hu a4 p0)
   let p2:=fun hu=>k70 p1 hu
   let p3:=nn (fun hu=>k30 p2 hu a6)
   let p4:=fun hu=>k90 p3 hu
   let p5:=nn (fun hu=>k63 a2 p4 hu)
   let p6:=fun hu=>k295 hu p5
   let p7:=nn (fun hu=>k483 a1 hu p6 a0)
   let p8:=fun hu=>k106 hu p1
   let p9:=nn (fun hu=>k9 p8 hu p6)
   k199 p7 p9
  have k488:c 37 = 2 → c 20 ≠ 0 → c 37 ≠ 0 → c 39 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=fun hu=>k55 hu a0
   let p2:=nn (fun hu=>k365 p0 a4 p1 a1 hu)
   let p3:=nn (fun hu=>k60 hu a3 p0)
   k280 p2 p3
  have k489:c 42 ≠ 2 → c 24 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k475 hu a0 a1 a2
   let p1:=nn (fun hu=>k17 p0 hu a2)
   let p2:=fun hu=>k248 p1 hu
   let p3:=nn (fun hu=>k486 hu a0 a1 a2)
   let p4:=nn (fun hu=>k481 hu p1 a0 a1)
   let p5:=fun hu=>k270 hu p4
   let p6:=fun hu=>k285 p1 hu
   let p7:=fun hu=>k482 hu p5 p6 a0
   let p8:=fun hu=>k173 p4 hu
   let p9:=fun hu=>k148 p1 hu
   let p10:=fun hu=>k124 hu a1
   let p11:=nn (fun hu=>k487 hu p3 p7 p8 p2 p9 p10)
   let p12:=fun hu=>k224 p11 hu
   let p13:=fun hu=>k488 hu p12 p5 p6 a0
   let p14:=nn (fun hu=>k402 p11 p13 p9 p8 p7 hu)
   let p15:=fun hu=>k108 p14 hu
   let p16:=nn (fun hu=>k21 hu p2 p15)
   let p17:=fun hu=>k70 p16 hu
   let p18:=nn (fun hu=>k52 p5 hu p13)
   let p19:=fun hu=>k231 hu p18
   let p20:=nn (fun hu=>k32 p12 p19 hu)
   let p21:=fun hu=>k80 p20 hu
   let p22:=nn (fun hu=>k63 p7 hu p21)
   let p23:=fun hu=>k90 hu p22
   k30 p17 p23 p10
  have k490:c 5 = 2 → c 44 ≠ 0 → c 39 ≠ 1 → c 42 = 2 → c 43 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k295 a0 hu
   let p1:=fun hu=>k255 a0 hu
   let p2:=fun hu=>k108 a0 hu
   let p3:=nn (fun hu=>k317 a3 hu p0 p1 p2 a2 a4)
   let p4:=fun hu=>k43 p3 hu
   let p5:=fun hu=>k202 hu p3
   let p6:=nn (fun hu=>k342 a0 hu p4 p5)
   let p7:=fun hu=>k209 hu p6
   let p8:=fun hu=>k470 hu
   let p9:=nn (fun hu=>k13 p7 hu p8)
   let p10:=fun hu=>k179 p9 hu
   let p11:=nn (fun hu=>k67 a1 p10 hu)
   let p12:=fun hu=>k297 hu
   let p13:=fun hu=>k200 hu a0
   let p14:=nn (fun hu=>k2 hu p5 p13)
   let p15:=fun hu=>k217 p14 hu
   let p16:=fun hu=>k296 hu
   let p17:=fun hu=>k76 hu p3
   let p18:=nn (fun hu=>k15 p16 p17 hu)
   let p19:=fun hu=>k105 p18 hu
   let p20:=nn (fun hu=>k49 p15 hu p19)
   let p21:=fun hu=>k257 p20 hu
   let p22:=nn (fun hu=>k69 p12 p21 hu)
   k331 a4 p11 p22
  have k491:c 41 = 0 → c 44 ≠ 0 → c 24 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k297 hu
   let p1:=nn (fun hu=>k469 hu a2)
   let p2:=nn (fun hu=>k380 p1 hu)
   let p3:=fun hu=>k209 hu a0
   let p4:=fun hu=>k470 hu
   let p5:=nn (fun hu=>k13 p3 hu p4)
   let p6:=fun hu=>k179 p5 hu
   let p7:=nn (fun hu=>k67 a1 p6 hu)
   let p8:=fun hu=>k331 p2 p7 hu
   let p9:=nn (fun hu=>k69 p0 hu p8)
   let p10:=fun hu=>k257 hu p9
   let p11:=fun hu=>k78 hu a0
   let p12:=fun hu=>k64 a0 hu
   let p13:=nn (fun hu=>k489 hu a2 a3)
   let p14:=fun hu=>k421 p11 hu p12 p13
   let p15:=nn (fun hu=>k49 hu p10 p14)
   let p16:=fun hu=>k236 hu p15
   let p17:=fun hu=>k124 hu a2
   let p18:=nn (fun hu=>k484 hu p16 p14 a1 p17)
   let p19:=fun hu=>k302 hu
   let p20:=fun hu=>k157 hu p13
   let p21:=nn (fun hu=>k33 hu p19 p20)
   let p22:=fun hu=>k187 p21 hu
   let p23:=fun hu=>k117 a2 hu
   let p24:=nn (fun hu=>k45 p22 hu p23)
   let p25:=fun hu=>k281 p24 hu
   let p26:=nn (fun hu=>k385 p13 hu p25 p11)
   let p27:=fun hu=>k54 hu p26
   let p28:=fun hu=>k325 hu p27 p25 a3
   let p29:=fun hu=>k175 hu p7
   let p30:=nn (fun hu=>k56 hu p28 p29)
   let p31:=fun hu=>k167 hu p30
   let p32:=fun hu=>k89 hu a0
   let p33:=nn (fun hu=>k30 p32 hu p17)
   let p34:=fun hu=>k71 hu p33
   let p35:=fun hu=>k490 hu a1 p25 p13 p2
   k307 p18 p31 p34 p35 p14
  have k492:c 26 ≠ 1 → c 34 ≠ 2 → c 44 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k403 hu a1 a0
   let p1:=fun hu=>k470 hu
   let p2:=fun hu=>k437 hu
   let p3:=fun hu=>k398 hu p2 p0 a3
   let p4:=fun hu=>k389 hu p0 p1 p3
   let p5:=nn (fun hu=>k484 a0 hu a1 a2 a3)
   let p6:=fun hu=>k250 hu p5
   let p7:=nn (fun hu=>k16 p6 hu p0)
   let p8:=fun hu=>k228 p7 hu
   let p9:=fun hu=>k399 hu p0 p8
   k67 a2 p4 p9
  have k493:c 34 ≠ 2 → c 44 ≠ 0 → c 24 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k302 hu
   let p1:=nn (fun hu=>k489 hu a2 a3)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k33 hu p0 p2)
   let p4:=fun hu=>k187 p3 hu
   let p5:=fun hu=>k117 a2 hu
   let p6:=nn (fun hu=>k45 p4 hu p5)
   let p7:=fun hu=>k281 p6 hu
   let p8:=fun hu=>k124 hu a2
   let p9:=nn (fun hu=>k492 hu a0 a1 p8)
   let p10:=fun hu=>k237 p9 hu
   let p11:=nn (fun hu=>k49 hu p10 a0)
   let p12:=fun hu=>k217 hu p11
   let p13:=nn (fun hu=>k469 hu a2)
   let p14:=nn (fun hu=>k380 p13 hu)
   let p15:=fun hu=>k205 p9 hu
   let p16:=nn (fun hu=>k67 a1 p15 hu)
   let p17:=fun hu=>k319 hu p7 p12 p14 p16
   let p18:=fun hu=>k326 hu p17 p9 a3 a0
   let p19:=fun hu=>k175 hu p16
   let p20:=nn (fun hu=>k56 p18 hu p19)
   let p21:=fun hu=>k85 hu p1
   let p22:=nn (fun hu=>k60 hu p7 p21)
   let p23:=fun hu=>k239 hu p22
   k325 p20 p23 p7 a3
  have k494:c 44 ≠ 0 → c 24 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k489 hu a1 a2)
   let p1:=nn (fun hu=>k493 hu a0 a1 a2)
   let p2:=fun hu=>k491 hu a0 a1 a2
   let p3:=fun hu=>k302 hu
   let p4:=fun hu=>k157 hu p0
   let p5:=nn (fun hu=>k33 hu p3 p4)
   let p6:=fun hu=>k187 p5 hu
   let p7:=fun hu=>k117 a1 hu
   let p8:=nn (fun hu=>k45 p6 hu p7)
   let p9:=fun hu=>k281 p8 hu
   let p10:=fun hu=>k85 hu p0
   let p11:=nn (fun hu=>k60 hu p9 p10)
   let p12:=fun hu=>k284 hu p11
   let p13:=nn (fun hu=>k17 p12 hu a2)
   let p14:=fun hu=>k248 p13 hu
   let p15:=fun hu=>k239 hu p11
   let p16:=fun hu=>k325 hu p15 p9 a2
   let p17:=fun hu=>k124 hu a1
   let p18:=nn (fun hu=>k487 hu p1 p2 a0 p14 p16 p17)
   let p19:=fun hu=>k29 p18 hu
   let p20:=fun hu=>k224 p18 hu
   let p21:=fun hu=>k296 hu
   let p22:=fun hu=>k105 hu p1
   let p23:=nn (fun hu=>k15 p21 hu p22)
   let p24:=fun hu=>k76 p23 hu
   k363 p0 p19 p20 p24
  have k495:c 24 = 2 → c 11 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k302 hu
   let p1:=nn (fun hu=>k489 hu a0 a1)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k33 hu p0 p2)
   let p4:=fun hu=>k187 p3 hu
   let p5:=fun hu=>k117 a0 hu
   let p6:=nn (fun hu=>k45 p4 hu p5)
   let p7:=fun hu=>k281 p6 hu
   let p8:=fun hu=>k85 hu p1
   let p9:=nn (fun hu=>k60 hu p7 p8)
   let p10:=fun hu=>k239 hu p9
   let p11:=nn (fun hu=>k494 hu a0 a1)
   let p12:=fun hu=>k178 hu p11
   let p13:=fun hu=>k470 hu
   let p14:=nn (fun hu=>k13 p12 hu p13)
   let p15:=fun hu=>k245 p14 hu
   let p16:=nn (fun hu=>k52 p10 p15 hu)
   let p17:=fun hu=>k173 hu p11
   let p18:=fun hu=>k325 hu p10 p7 a1
   let p19:=nn (fun hu=>k56 p17 p18 hu)
   k272 p16 p19
  have k496:c 44 = 0 → c 11 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k173 hu a0
   let p1:=fun hu=>k437 hu
   let p2:=fun hu=>k495 hu a1
   let p3:=nn (fun hu=>k36 hu p1 p2)
   let p4:=fun hu=>k444 hu p3
   let p5:=nn (fun hu=>k443 p4 hu p3)
   let p6:=fun hu=>k112 hu p5
   let p7:=nn (fun hu=>k17 p6 hu a1)
   let p8:=fun hu=>k148 p7 hu
   let p9:=nn (fun hu=>k56 p0 p8 hu)
   let p10:=fun hu=>k272 hu p9
   let p11:=fun hu=>k285 p7 hu
   let p12:=fun hu=>k178 hu a0
   let p13:=fun hu=>k470 hu
   let p14:=nn (fun hu=>k13 p12 hu p13)
   let p15:=fun hu=>k245 p14 hu
   let p16:=nn (fun hu=>k52 hu p15 p10)
   let p17:=fun hu=>k230 hu p16
   let p18:=fun hu=>k385 hu p10 p11 p17
   let p19:=fun hu=>k322 hu p18
   let p20:=fun hu=>k321 hu p17 p18
   let p21:=fun hu=>k408 hu p19 p20
   let p22:=fun hu=>k248 p7 hu
   let p23:=fun hu=>k480 a0 hu p10 p18
   let p24:=nn (fun hu=>k21 hu p22 p23)
   let p25:=fun hu=>k106 hu p24
   let p26:=fun hu=>k122 hu p3
   let p27:=nn (fun hu=>k449 a0 hu p21 p20 p25 p26 p8)
   k454 p27 p21 p20 p25 p26 p8
  have k497:c 19 ≠ 1 → c 44 = 1 → c 41 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k495 hu a3
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k444 hu p2
   let p4:=nn (fun hu=>k443 p3 hu p2)
   let p5:=fun hu=>k112 hu p4
   let p6:=nn (fun hu=>k17 p5 hu a3)
   let p7:=fun hu=>k248 p6 hu
   let p8:=fun hu=>k122 hu p2
   let p9:=nn (fun hu=>k30 p8 a0 hu)
   let p10:=fun hu=>k72 hu p9
   let p11:=nn (fun hu=>k21 hu p7 p10)
   let p12:=fun hu=>k205 hu a1
   let p13:=fun hu=>k212 hu p2
   let p14:=fun hu=>k470 hu
   let p15:=nn (fun hu=>k359 p9 a2 hu p14)
   let p16:=fun hu=>k126 hu p15
   let p17:=nn (fun hu=>k19 p13 p16 hu)
   let p18:=fun hu=>k96 p17 hu
   let p19:=fun hu=>k142 hu a1
   let p20:=fun hu=>k442 hu p18 p19
   let p21:=fun hu=>k179 hu a1
   let p22:=nn (fun hu=>k13 hu p21 p14)
   let p23:=fun hu=>k244 p22 hu
   let p24:=nn (fun hu=>k445 p12 hu p20 p10 a0 p23 p21)
   k86 p11 p24
  have k498:c 38 ≠ 0 → c 42 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k470 hu
   let p1:=fun hu=>k437 hu
   let p2:=fun hu=>k495 hu a2
   let p3:=nn (fun hu=>k36 hu p1 p2)
   let p4:=fun hu=>k444 hu p3
   let p5:=nn (fun hu=>k443 p4 hu p3)
   let p6:=fun hu=>k112 hu p5
   let p7:=nn (fun hu=>k17 p6 hu a2)
   let p8:=fun hu=>k148 p7 hu
   let p9:=fun hu=>k496 hu a2
   let p10:=fun hu=>k390 hu p0 p8 p9
   let p11:=nn (fun hu=>k56 a0 p8 hu)
   let p12:=fun hu=>k272 hu p11
   let p13:=nn (fun hu=>k52 p10 hu p12)
   let p14:=fun hu=>k285 p7 hu
   let p15:=fun hu=>k482 hu p10 p14 a1
   let p16:=fun hu=>k175 p11 hu
   let p17:=nn (fun hu=>k67 p9 hu p16)
   let p18:=nn (fun hu=>k497 hu p17 p15 a2)
   let p19:=fun hu=>k119 p18 hu
   let p20:=fun hu=>k434 p13 p0 a0 p15 hu p19
   let p21:=fun hu=>k31 p18 hu
   k478 p20 a0 p7 a1 p21
  have k499:c 14 = 2 → c 42 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k498 hu a1 a2)
   let p1:=fun hu=>k167 hu p0
   let p2:=fun hu=>k88 a0 hu
   let p3:=nn (fun hu=>k25 p1 hu p2)
   let p4:=fun hu=>k132 p3 hu
   let p5:=fun hu=>k496 hu a2
   let p6:=fun hu=>k72 a0 hu
   let p7:=nn (fun hu=>k492 p4 hu p5 p6)
   let p8:=fun hu=>k57 p0 hu
   let p9:=nn (fun hu=>k393 p7 hu p8 a0 p5)
   let p10:=fun hu=>k270 hu p0
   let p11:=fun hu=>k147 hu p0
   let p12:=nn (fun hu=>k17 p11 hu a2)
   let p13:=fun hu=>k285 p12 hu
   let p14:=fun hu=>k482 hu p10 p13 a1
   let p15:=fun hu=>k437 hu
   let p16:=fun hu=>k495 hu a2
   let p17:=nn (fun hu=>k36 hu p15 p16)
   let p18:=fun hu=>k122 hu p17
   let p19:=nn (fun hu=>k30 p18 hu p6)
   let p20:=fun hu=>k90 p19 hu
   let p21:=nn (fun hu=>k63 p14 p20 hu)
   let p22:=fun hu=>k80 hu p21
   let p23:=fun hu=>k115 p17 hu
   let p24:=nn (fun hu=>k391 hu a1 p10 p22 p23)
   k224 p9 p24
  have k500:c 19 ≠ 2 → c 42 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k495 hu a2
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k122 hu p2
   let p4:=nn (fun hu=>k30 p3 hu a0)
   let p5:=fun hu=>k71 hu p4
   let p6:=fun hu=>k499 hu a1 a2
   let p7:=nn (fun hu=>k21 hu p5 p6)
   let p8:=fun hu=>k106 hu p7
   let p9:=nn (fun hu=>k498 hu a1 a2)
   let p10:=fun hu=>k270 hu p9
   let p11:=fun hu=>k147 hu p9
   let p12:=nn (fun hu=>k17 p11 hu a2)
   let p13:=fun hu=>k285 p12 hu
   let p14:=fun hu=>k482 hu p10 p13 a1
   let p15:=fun hu=>k90 p4 hu
   let p16:=nn (fun hu=>k63 p14 p15 hu)
   let p17:=fun hu=>k295 hu p16
   let p18:=nn (fun hu=>k9 p8 hu p17)
   let p19:=fun hu=>k199 hu p18
   let p20:=fun hu=>k80 hu p16
   let p21:=fun hu=>k115 p2 hu
   let p22:=nn (fun hu=>k391 hu a1 p10 p20 p21)
   let p23:=fun hu=>k224 hu p22
   let p24:=fun hu=>k483 hu p19 p17 p23
   let p25:=fun hu=>k496 hu a2
   let p26:=nn (fun hu=>k492 hu p24 p25 a0)
   let p27:=fun hu=>k167 hu p9
   k307 p26 p27 p5 p17 p24
  have k501:c 42 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k495 hu a1
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k212 hu p2
   let p4:=nn (fun hu=>k500 hu a0 a1)
   let p5:=nn (fun hu=>k498 hu a0 a1)
   let p6:=fun hu=>k270 hu p5
   let p7:=fun hu=>k147 hu p5
   let p8:=nn (fun hu=>k17 p7 hu a1)
   let p9:=fun hu=>k285 p8 hu
   let p10:=fun hu=>k482 hu p6 p9 a0
   let p11:=fun hu=>k470 hu
   let p12:=nn (fun hu=>k359 p4 p10 hu p11)
   let p13:=fun hu=>k126 hu p12
   let p14:=nn (fun hu=>k19 p3 p13 hu)
   let p15:=fun hu=>k496 hu a1
   let p16:=fun hu=>k31 hu p4
   let p17:=fun hu=>k497 p16 hu p10 a1
   let p18:=nn (fun hu=>k67 p15 p17 hu)
   let p19:=fun hu=>k171 hu p12
   let p20:=nn (fun hu=>k420 p18 hu p19)
   k96 p14 p20
  have k502:c 41 ≠ 0 → c 19 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k124 a1 hu
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k212 hu p2
   let p4:=fun hu=>k470 hu
   let p5:=nn (fun hu=>k359 a1 a0 hu p4)
   let p6:=fun hu=>k126 hu p5
   let p7:=nn (fun hu=>k19 p3 p6 hu)
   let p8:=fun hu=>k496 hu a2
   let p9:=fun hu=>k31 hu a1
   let p10:=fun hu=>k497 p9 hu a0 a2
   let p11:=nn (fun hu=>k67 p8 p10 hu)
   let p12:=fun hu=>k171 hu p5
   let p13:=nn (fun hu=>k420 p11 hu p12)
   k96 p7 p13
  have k503:c 19 = 2 → c 11 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k124 a0 hu
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=nn (fun hu=>k502 hu a0 a1)
   let p4:=fun hu=>k209 hu p3
   let p5:=fun hu=>k470 hu
   let p6:=nn (fun hu=>k13 p4 hu p5)
   let p7:=fun hu=>k139 p6 hu
   let p8:=fun hu=>k444 hu p2
   let p9:=fun hu=>k315 p8 hu
   let p10:=fun hu=>k496 hu a1
   let p11:=fun hu=>k179 p6 hu
   let p12:=nn (fun hu=>k67 p10 p11 hu)
   let p13:=fun hu=>k78 hu p3
   let p14:=fun hu=>k91 a0 hu
   let p15:=nn (fun hu=>k501 hu a1)
   let p16:=fun hu=>k421 p13 hu p14 p15
   let p17:=fun hu=>k375 p2 p7 hu p9 p12 p16
   let p18:=fun hu=>k206 hu p12
   let p19:=nn (fun hu=>k39 hu p17 p18)
   let p20:=fun hu=>k250 hu p19
   let p21:=fun hu=>k297 hu
   let p22:=fun hu=>k378 p12 hu
   let p23:=nn (fun hu=>k69 p21 hu p22)
   let p24:=fun hu=>k176 hu p23
   let p25:=fun hu=>k403 hu p16 p17
   k16 p20 p24 p25
  have k504:c 41 = 0 → c 11 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k78 hu a0
   let p1:=fun hu=>k435 p0 hu
   let p2:=fun hu=>k495 hu a1
   let p3:=nn (fun hu=>k36 hu p1 p2)
   let p4:=fun hu=>k89 hu a0
   let p5:=fun hu=>k503 hu a1
   let p6:=nn (fun hu=>k30 p4 hu p5)
   let p7:=fun hu=>k119 p6 hu
   let p8:=fun hu=>k64 a0 hu
   let p9:=nn (fun hu=>k501 hu a1)
   let p10:=fun hu=>k421 p0 hu p8 p9
   let p11:=fun hu=>k496 hu a1
   let p12:=nn (fun hu=>k492 hu p10 p11 p5)
   let p13:=fun hu=>k444 hu p3
   let p14:=fun hu=>k315 p13 hu
   let p15:=fun hu=>k209 hu a0
   let p16:=fun hu=>k470 hu
   let p17:=nn (fun hu=>k13 p15 hu p16)
   let p18:=fun hu=>k179 p17 hu
   let p19:=nn (fun hu=>k67 p11 p18 hu)
   k375 p3 p7 p12 p14 p19 p10
  have k505:c 34 = 2 → c 11 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k501 hu a1)
   let p1:=fun hu=>k504 hu a1
   let p2:=fun hu=>k496 hu a1
   let p3:=fun hu=>k437 hu
   let p4:=fun hu=>k495 hu a1
   let p5:=nn (fun hu=>k36 hu p3 p4)
   let p6:=fun hu=>k122 hu p5
   let p7:=fun hu=>k503 hu a1
   let p8:=nn (fun hu=>k30 p6 hu p7)
   let p9:=fun hu=>k71 hu p8
   let p10:=fun hu=>k444 hu p5
   let p11:=nn (fun hu=>k443 p10 hu p5)
   let p12:=fun hu=>k112 hu p11
   let p13:=nn (fun hu=>k17 p12 hu a1)
   let p14:=fun hu=>k148 p13 hu
   let p15:=nn (fun hu=>k487 hu a0 p1 p2 p9 p14 p7)
   let p16:=fun hu=>k29 p15 hu
   let p17:=fun hu=>k224 p15 hu
   let p18:=fun hu=>k296 hu
   let p19:=fun hu=>k105 hu a0
   let p20:=nn (fun hu=>k15 p18 hu p19)
   let p21:=fun hu=>k76 p20 hu
   k363 p0 p16 p17 p21
  have k506:c 11 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k496 hu a0
   let p1:=fun hu=>k505 hu a0
   let p2:=fun hu=>k503 hu a0
   let p3:=nn (fun hu=>k492 hu p1 p0 p2)
   let p4:=fun hu=>k205 p3 hu
   let p5:=fun hu=>k437 hu
   let p6:=fun hu=>k495 hu a0
   let p7:=nn (fun hu=>k36 hu p5 p6)
   let p8:=fun hu=>k122 hu p7
   let p9:=nn (fun hu=>k30 p8 hu p2)
   let p10:=fun hu=>k119 p9 hu
   let p11:=fun hu=>k444 hu p7
   let p12:=fun hu=>k315 p11 hu
   let p13:=fun hu=>k375 p7 p10 p3 p12 hu p1
   k67 p0 p4 p13
  have k507:c 11 = 1 → False :=fun a0=>
   let p0:=fun hu=>k18 a0 hu
   k506 p0
  have k508:c 40 = 2 → False :=fun a0=>
   let p0:=fun hu=>k114 hu a0
   k506 p0
  have k509:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k149 hu a0
   k506 p0
  have k510:c 14 = 2 → False :=fun a0=>
   let p0:=fun hu=>k249 hu a0
   k506 p0
  have k511:c 39 = 2 → False :=fun a0=>
   let p0:=fun hu=>k85 a0 hu
   let p1:=fun hu=>k286 hu a0
   k501 p0 p1
  have k512:c 43 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k315 hu a0)
   k508 p0
  have k513:c 24 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k469 hu a0)
   k508 p0
  have k514:c 24 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k437 hu
   let p1:=fun hu=>k513 hu
   k36 a0 p0 p1
  have k515:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k115 hu a0
   k514 p0
  have k516:c 19 = 0 → False :=fun a0=>
   let p0:=fun hu=>k122 a0 hu
   k514 p0
  have k517:c 12 = 0 → False :=fun a0=>
   let p0:=fun hu=>k212 a0 hu
   k514 p0
  have k518:c 42 = 0 → False :=fun a0=>
   let p0:=fun hu=>k511 hu
   let p1:=fun hu=>k515 hu
   k364 a0 p0 p1
  have k519:c 34 = 2 → c 42 = 2 → c 0 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k483 a0 a2 a3 hu)
   let p1:=fun hu=>k29 p0 hu
   let p2:=fun hu=>k224 p0 hu
   let p3:=fun hu=>k296 hu
   let p4:=fun hu=>k105 hu a0
   let p5:=nn (fun hu=>k15 p3 hu p4)
   let p6:=fun hu=>k76 p5 hu
   k363 a1 p1 p2 p6
  have k520:c 34 ≠ 2 → c 5 ≠ 2 → c 19 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k492 hu a0 a3 a2)
   let p1:=fun hu=>k381 hu a1 p0 a0
   let p2:=fun hu=>k516 hu
   let p3:=nn (fun hu=>k30 p2 hu a2)
   let p4:=fun hu=>k71 hu p3
   let p5:=fun hu=>k510 hu
   k21 p1 p4 p5
  have k521:c 41 = 2 → c 19 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k295 hu a0
   let p1:=nn (fun hu=>k520 hu p0 a1 a2)
   let p2:=fun hu=>k516 hu
   let p3:=nn (fun hu=>k30 p2 hu a1)
   let p4:=fun hu=>k71 hu p3
   let p5:=fun hu=>k510 hu
   let p6:=nn (fun hu=>k21 hu p4 p5)
   let p7:=fun hu=>k106 hu p6
   let p8:=nn (fun hu=>k9 p7 hu p0)
   let p9:=fun hu=>k199 hu p8
   let p10:=nn (fun hu=>k483 p1 p9 p0 hu)
   let p11:=fun hu=>k224 p10 hu
   let p12:=fun hu=>k518 hu
   let p13:=fun hu=>k519 p1 hu p9 p0
   let p14:=nn (fun hu=>k65 p12 hu p13)
   let p15:=fun hu=>k234 hu p14
   let p16:=fun hu=>k80 hu a0
   k32 p11 p15 p16
  have k522:c 19 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k514 hu)
   let p1:=fun hu=>k516 hu
   let p2:=nn (fun hu=>k30 p1 hu a0)
   let p3:=fun hu=>k119 p2 hu
   let p4:=fun hu=>k90 p2 hu
   let p5:=fun hu=>k521 hu a0 a1
   let p6:=nn (fun hu=>k63 hu p4 p5)
   let p7:=fun hu=>k78 hu p6
   let p8:=fun hu=>k511 hu
   let p9:=fun hu=>k209 hu p6
   let p10:=fun hu=>k470 hu
   let p11:=nn (fun hu=>k13 p9 hu p10)
   let p12:=fun hu=>k245 p11 hu
   let p13:=fun hu=>k515 hu
   let p14:=nn (fun hu=>k365 p8 hu p12 p7 p13)
   let p15:=fun hu=>k421 p7 hu p5 p14
   let p16:=nn (fun hu=>k492 hu p15 a1 a0)
   let p17:=fun hu=>k512 hu
   let p18:=fun hu=>k179 p11 hu
   let p19:=nn (fun hu=>k67 a1 p18 hu)
   k375 p0 p3 p16 p17 p19 p15
  have k523:c 8 = 1 → c 34 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k514 hu)
   let p1:=fun hu=>k139 a0 hu
   let p2:=fun hu=>k512 hu
   let p3:=fun hu=>k179 a0 hu
   let p4:=nn (fun hu=>k67 a2 p3 hu)
   let p5:=fun hu=>k375 p0 p1 hu p2 p4 a1
   let p6:=fun hu=>k206 hu p4
   let p7:=nn (fun hu=>k39 hu p5 p6)
   let p8:=fun hu=>k250 hu p7
   let p9:=fun hu=>k297 hu
   let p10:=fun hu=>k378 p4 hu
   let p11:=nn (fun hu=>k69 p9 hu p10)
   let p12:=fun hu=>k176 hu p11
   let p13:=fun hu=>k403 hu a1 p5
   k16 p8 p12 p13
  have k524:c 34 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k522 hu a1)
   let p1:=fun hu=>k31 hu p0
   let p2:=fun hu=>k510 hu
   let p3:=fun hu=>k523 hu a0 a1
   let p4:=fun hu=>k470 hu
   let p5:=nn (fun hu=>k13 hu p3 p4)
   let p6:=fun hu=>k209 p5 hu
   let p7:=fun hu=>k517 hu
   let p8:=nn (fun hu=>k359 p0 p6 hu p4)
   let p9:=fun hu=>k126 hu p8
   let p10:=nn (fun hu=>k19 p7 p9 hu)
   let p11:=fun hu=>k96 p10 hu
   let p12:=fun hu=>k171 hu p8
   let p13:=fun hu=>k420 hu p11 p12
   let p14:=nn (fun hu=>k67 a1 hu p13)
   let p15:=fun hu=>k205 hu p14
   let p16:=nn (fun hu=>k387 p1 hu p2 p6 p15 a0)
   let p17:=fun hu=>k174 hu p14
   let p18:=fun hu=>k509 hu
   let p19:=nn (fun hu=>k56 hu p17 p18)
   k167 p16 p19
  have k525:c 36 = 1 → c 44 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k517 hu
   let p1:=fun hu=>k126 hu a0
   let p2:=nn (fun hu=>k19 p0 p1 hu)
   let p3:=fun hu=>k96 p2 hu
   let p4:=fun hu=>k171 hu a0
   let p5:=fun hu=>k420 hu p3 p4
   let p6:=nn (fun hu=>k67 a1 hu p5)
   let p7:=fun hu=>k205 hu p6
   let p8:=fun hu=>k442 hu p3 p4
   let p9:=fun hu=>k510 hu
   let p10:=fun hu=>k119 hu a0
   let p11:=fun hu=>k139 hu a0
   let p12:=fun hu=>k470 hu
   let p13:=nn (fun hu=>k13 hu p11 p12)
   let p14:=fun hu=>k244 p13 hu
   let p15:=nn (fun hu=>k445 p7 hu p8 p9 p10 p14 p11)
   let p16:=nn (fun hu=>k524 hu a1)
   let p17:=fun hu=>k238 hu p16
   let p18:=nn (fun hu=>k39 hu p7 p17)
   k131 p15 p18
  have k526:c 44 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k511 hu
   let p1:=nn (fun hu=>k522 hu a0)
   let p2:=fun hu=>k525 hu a0
   let p3:=fun hu=>k470 hu
   let p4:=nn (fun hu=>k359 p1 hu p2 p3)
   let p5:=fun hu=>k78 hu p4
   let p6:=nn (fun hu=>k524 hu a0)
   let p7:=fun hu=>k91 p1 hu
   let p8:=fun hu=>k421 p5 p6 p7 hu
   let p9:=fun hu=>k120 p1 hu
   let p10:=nn (fun hu=>k51 hu p2 p9)
   let p11:=fun hu=>k138 hu p10
   let p12:=nn (fun hu=>k13 p11 hu p3)
   let p13:=fun hu=>k245 p12 hu
   let p14:=fun hu=>k515 hu
   k365 p0 p8 p13 p5 p14
  have k527:c 38 = 0 → False :=fun a0=>
   let p0:=fun hu=>k173 a0 hu
   k526 p0
  have k528:c 8 = 0 → False :=fun a0=>
   let p0:=fun hu=>k178 a0 hu
   k526 p0
  have k529:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k204 a0 hu
   k526 p0
  have k530:c 38 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k527 hu
   let p1:=fun hu=>k509 hu
   k56 p0 a0 p1
  have k531:c 8 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k528 hu
   let p1:=fun hu=>k470 hu
   k13 p0 a0 p1
  have k532:c 37 = 1 → False :=fun a0=>
   let p0:=fun hu=>k271 a0 hu
   k530 p0
  have k533:c 36 = 1 → False :=fun a0=>
   let p0:=fun hu=>k139 hu a0
   k531 p0
  have k534:c 41 = 1 → False :=fun a0=>
   let p0:=fun hu=>k210 hu a0
   k531 p0
  have k535:c 26 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k516 hu
   let p1:=nn (fun hu=>k526 hu)
   let p2:=fun hu=>k510 hu
   let p3:=fun hu=>k507 hu
   let p4:=nn (fun hu=>k425 p1 a0 hu p2 p3)
   let p5:=fun hu=>k86 hu p4
   let p6:=nn (fun hu=>k21 p5 hu p2)
   let p7:=fun hu=>k71 p6 hu
   let p8:=nn (fun hu=>k30 p0 p7 hu)
   let p9:=fun hu=>k533 hu
   let p10:=fun hu=>k470 hu
   let p11:=nn (fun hu=>k359 p8 hu p9 p10)
   let p12:=fun hu=>k293 hu p11
   let p13:=fun hu=>k529 hu
   let p14:=nn (fun hu=>k39 p13 a0 hu)
   let p15:=fun hu=>k238 p14 hu
   let p16:=fun hu=>k527 hu
   let p17:=nn (fun hu=>k423 hu p12 p15 p13 p16 p2 p3)
   let p18:=fun hu=>k276 hu p4
   let p19:=fun hu=>k511 hu
   let p20:=fun hu=>k532 hu
   let p21:=fun hu=>k78 hu p11
   let p22:=fun hu=>k515 hu
   let p23:=nn (fun hu=>k365 p19 hu p20 p21 p22)
   k467 p17 p18 p23 p21
  have k536:c 20 ≠ 0 → c 41 ≠ 2 → c 34 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k511 hu
   let p1:=fun hu=>k421 a0 a2 a1 hu
   let p2:=fun hu=>k532 hu
   let p3:=fun hu=>k515 hu
   k365 p0 p1 p2 a0 p3
  have k537:c 19 = 2 → False :=fun a0=>
   let p0:=fun hu=>k534 hu
   let p1:=fun hu=>k91 a0 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k78 hu p2
   let p4:=nn (fun hu=>k503 a0 hu)
   let p5:=fun hu=>k527 hu
   let p6:=nn (fun hu=>k535 hu)
   let p7:=fun hu=>k515 hu
   let p8:=nn (fun hu=>k384 p4 p2 p5 p6 p7 hu)
   k536 p3 p1 p8
  have k538:c 19 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k516 hu
   let p1:=fun hu=>k537 hu
   k30 p0 a0 p1
  have k539:c 14 = 1 → False :=fun a0=>
   let p0:=fun hu=>k71 a0 hu
   k538 p0
  have k540:c 14 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k539 hu
   let p1:=fun hu=>k510 hu
   k21 a0 p0 p1
  have k541:c 16 = 0 → False :=fun a0=>
   let p0:=fun hu=>k86 hu a0
   k540 p0
  have k542:c 5 = 0 → False :=fun a0=>
   let p0:=fun hu=>k106 a0 hu
   k540 p0
  have k543:c 20 = 0 → c 34 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k78 a0 hu
   let p1:=fun hu=>k534 hu
   let p2:=nn (fun hu=>k63 p0 p1 hu)
   let p3:=fun hu=>k295 hu p2
   let p4:=fun hu=>k224 hu a0
   let p5:=nn (fun hu=>k483 a1 hu p3 p4)
   let p6:=fun hu=>k542 hu
   let p7:=nn (fun hu=>k9 p6 hu p3)
   k199 p5 p7
  have k544:c 20 ≠ 0 → c 34 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k511 hu
   let p1:=fun hu=>k532 hu
   let p2:=fun hu=>k515 hu
   let p3:=nn (fun hu=>k365 p0 hu p1 a0 p2)
   let p4:=nn (fun hu=>k536 a0 hu a1)
   let p5:=fun hu=>k295 hu p4
   let p6:=nn (fun hu=>k519 a1 p3 hu p5)
   let p7:=fun hu=>k542 hu
   let p8:=nn (fun hu=>k9 p7 hu p5)
   k199 p6 p8
  have k545:c 34 = 2 → False :=fun a0=>
   let p0:=fun hu=>k543 hu a0
   k544 p0 a0
  have k546:c 41 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k535 hu)
   let p1:=fun hu=>k541 hu
   let p2:=fun hu=>k539 hu
   let p3:=fun hu=>k534 hu
   let p4:=nn (fun hu=>k63 a0 p3 hu)
   let p5:=fun hu=>k295 hu p4
   let p6:=fun hu=>k545 hu
   k307 p0 p1 p2 p5 p6
  have k547:False :=
   let p0:=nn (fun hu=>k506 hu)
   let p1:=nn (fun hu=>k546 hu)
   let p2:=fun hu=>k527 hu
   let p3:=nn (fun hu=>k535 hu)
   let p4:=fun hu=>k515 hu
   let p5:=fun hu=>k545 hu
   k384 p0 p1 p2 p3 p4 p5
  exact k547
