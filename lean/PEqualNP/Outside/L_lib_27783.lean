import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27783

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

end PEqualNP.Outside.L_lib_27783

open PEqualNP.Outside.L_lib_27783 in
theorem PEqualNP.Outside.L_lib_27783 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 6), (0, 12), (0, 17), (1, 9), (1, 13), (1, 20), (2, 9), (2, 13), (2, 25), (2, 27), (2, 41), (3, 14), (3, 19), (3, 36), (3, 44), (4, 24), (4, 32), (4, 43), (5, 8), (5, 35), (5, 40), (5, 44), (6, 9), (6, 32), (7, 25), (7, 27), (7, 32), (7, 43), (8, 15), (8, 39), (8, 46), (9, 29), (10, 28), (10, 32), (10, 42), (11, 18), (11, 24), (11, 32), (12, 31), (12, 32), (13, 42), (13, 45), (14, 18), (14, 32), (15, 33), (15, 34), (15, 35), (16, 19), (16, 31), (16, 40), (16, 44), (17, 19), (17, 20), (17, 31), (18, 35), (18, 44), (19, 21), (20, 21), (20, 45), (21, 36), (21, 37), (22, 32), (22, 42), (22, 45), (23, 31), (23, 32), (23, 40), (24, 33), (24, 35), (25, 26), (25, 29), (26, 30), (26, 41), (26, 43), (27, 44), (28, 30), (28, 38), (28, 41), (29, 32), (30, 33), (30, 34), (32, 36), (32, 37), (32, 38), (32, 39), (32, 46), (33, 43), (34, 38), (34, 39), (37, 45), (40, 46), (41, 42)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 7) (col0 32) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 6), (0, 12), (0, 17), (1, 9), (1, 13), (1, 20), (2, 9), (2, 13), (2, 25), (2, 27), (2, 41), (3, 14), (3, 19), (3, 36), (3, 44), (4, 24), (4, 32), (4, 43), (5, 8), (5, 35), (5, 40), (5, 44), (6, 9), (6, 32), (7, 25), (7, 27), (7, 32), (7, 43), (8, 15), (8, 39), (8, 46), (9, 29), (10, 28), (10, 32), (10, 42), (11, 18), (11, 24), (11, 32), (12, 31), (12, 32), (13, 42), (13, 45), (14, 18), (14, 32), (15, 33), (15, 34), (15, 35), (16, 19), (16, 31), (16, 40), (16, 44), (17, 19), (17, 20), (17, 31), (18, 35), (18, 44), (19, 21), (20, 21), (20, 45), (21, 36), (21, 37), (22, 32), (22, 42), (22, 45), (23, 31), (23, 32), (23, 40), (24, 33), (24, 35), (25, 26), (25, 29), (26, 30), (26, 41), (26, 43), (27, 44), (28, 30), (28, 38), (28, 41), (29, 32), (30, 33), (30, 34), (32, 36), (32, 37), (32, 38), (32, 39), (32, 46), (33, 43), (34, 38), (34, 39), (37, 45), (40, 46), (41, 42)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 7) (col0 32) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 7 = 0 := perm_left (col0 7) (col0 32)
  have cv0 : c 32 = 1 := perm_right (col0 7) (col0 32) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have k0 : c 7 ≠ 0 → False := fun h => h cu0
  have k1 : c 32 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k6 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k7 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k8 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k13 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k14 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k15 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k18 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k19 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k20 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k21 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k22 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k23 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k24 : c 16 = 1 → c 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k25 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k26 : c 17 = 0 → c 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k27 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k28 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k29 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k30 : c 19 = 1 → c 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k31 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k32 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k33 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k34 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k35 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k36 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k37 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k38 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k39 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k40 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k41 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k42 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k43 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k44 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k45 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k46 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k47 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k48 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k49 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k50 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k51 : c 35 = 0 → c 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k52 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k53 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k54 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k55 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k56 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k57 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k58 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k59 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k60 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k61 : c 44 = 0 → c 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k62 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k63 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k64 : c 0 = 0 → c 1 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k65 : c 0 = 1 → c 1 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k66 : c 0 = 2 → c 1 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k67 : c 0 = 0 → c 6 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k68 : c 0 = 2 → c 6 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k69 : c 0 = 0 → c 12 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k70 : c 0 = 2 → c 12 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k71 : c 0 = 0 → c 17 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k72 : c 0 = 1 → c 17 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k73 : c 0 = 2 → c 17 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k74 : c 1 = 1 → c 9 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k75 : c 1 = 2 → c 9 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k76 : c 1 = 0 → c 13 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k77 : c 1 = 1 → c 13 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k78 : c 1 = 2 → c 13 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k79 : c 1 = 0 → c 20 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k80 : c 1 = 1 → c 20 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k81 : c 1 = 2 → c 20 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k82 : c 2 = 0 → c 9 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k83 : c 2 = 1 → c 9 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k84 : c 2 = 2 → c 9 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k85 : c 2 = 0 → c 13 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k86 : c 2 = 1 → c 13 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k87 : c 2 = 2 → c 13 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k88 : c 2 = 1 → c 25 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k89 : c 2 = 2 → c 25 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k90 : c 2 = 1 → c 27 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k91 : c 2 = 2 → c 27 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k92 : c 2 = 0 → c 41 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k93 : c 2 = 1 → c 41 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k94 : c 2 = 2 → c 41 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k95 : c 3 = 0 → c 14 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k96 : c 3 = 2 → c 14 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k97 : c 3 = 0 → c 19 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k98 : c 3 = 1 → c 19 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k99 : c 3 = 2 → c 19 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k100 : c 3 = 0 → c 36 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k101 : c 3 = 2 → c 36 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k102 : c 3 = 0 → c 44 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k103 : c 3 = 1 → c 44 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k104 : c 3 = 2 → c 44 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k105 : c 4 = 0 → c 24 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k106 : c 4 = 1 → c 32 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k107 : c 4 = 2 → c 43 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k108 : c 5 = 0 → c 8 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k109 : c 5 = 1 → c 8 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k110 : c 5 = 2 → c 8 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k111 : c 5 = 0 → c 35 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k112 : c 5 = 1 → c 35 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k113 : c 5 = 2 → c 35 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k114 : c 5 = 0 → c 40 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k115 : c 5 = 1 → c 40 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k116 : c 5 = 2 → c 40 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k117 : c 5 = 0 → c 44 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k118 : c 5 = 1 → c 44 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k119 : c 5 = 2 → c 44 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k120 : c 6 = 0 → c 9 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k121 : c 6 = 2 → c 9 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k122 : c 6 = 1 → c 32 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k123 : c 7 = 0 → c 25 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k124 : c 7 = 0 → c 27 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k125 : c 7 = 0 → c 43 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k126 : c 8 = 0 → c 15 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k127 : c 8 = 1 → c 15 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k128 : c 8 = 2 → c 15 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k129 : c 8 = 0 → c 39 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k130 : c 8 = 2 → c 39 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k131 : c 8 = 0 → c 46 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k132 : c 8 = 2 → c 46 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k133 : c 9 = 0 → c 29 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k134 : c 10 = 0 → c 28 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k135 : c 10 = 2 → c 28 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k136 : c 10 = 1 → c 32 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k137 : c 10 = 0 → c 42 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k138 : c 10 = 2 → c 42 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k139 : c 11 = 0 → c 18 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k140 : c 11 = 2 → c 18 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k141 : c 11 = 0 → c 24 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k142 : c 11 = 2 → c 24 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k143 : c 11 = 1 → c 32 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k144 : c 12 = 0 → c 31 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k145 : c 12 = 2 → c 31 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k146 : c 12 = 1 → c 32 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k147 : c 13 = 0 → c 42 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k148 : c 13 = 1 → c 42 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k149 : c 13 = 2 → c 42 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k150 : c 13 = 0 → c 45 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k151 : c 13 = 1 → c 45 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k152 : c 13 = 2 → c 45 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k153 : c 14 = 0 → c 18 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k154 : c 14 = 2 → c 18 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k155 : c 14 = 1 → c 32 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k156 : c 15 = 0 → c 33 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k157 : c 15 = 1 → c 33 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k158 : c 15 = 2 → c 33 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k159 : c 15 = 0 → c 34 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k160 : c 15 = 1 → c 34 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k161 : c 15 = 2 → c 34 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k162 : c 15 = 0 → c 35 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k163 : c 15 = 1 → c 35 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k164 : c 15 = 2 → c 35 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k165 : c 16 = 0 → c 19 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k166 : c 16 = 1 → c 19 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k167 : c 16 = 2 → c 19 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k168 : c 16 = 0 → c 31 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k169 : c 16 = 1 → c 31 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k170 : c 16 = 2 → c 31 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k171 : c 16 = 0 → c 40 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k172 : c 16 = 1 → c 40 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k173 : c 16 = 2 → c 40 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k174 : c 16 = 0 → c 44 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k175 : c 16 = 1 → c 44 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k176 : c 16 = 2 → c 44 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k177 : c 17 = 0 → c 19 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k178 : c 17 = 1 → c 19 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k179 : c 17 = 2 → c 19 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k180 : c 17 = 0 → c 20 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k181 : c 17 = 1 → c 20 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k182 : c 17 = 2 → c 20 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k183 : c 17 = 0 → c 31 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k184 : c 17 = 1 → c 31 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k185 : c 17 = 2 → c 31 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k186 : c 18 = 0 → c 35 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k187 : c 18 = 1 → c 35 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k188 : c 18 = 2 → c 35 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k189 : c 18 = 0 → c 44 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k190 : c 18 = 1 → c 44 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k191 : c 18 = 2 → c 44 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k192 : c 19 = 0 → c 21 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k193 : c 19 = 1 → c 21 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k194 : c 19 = 2 → c 21 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k195 : c 20 = 0 → c 21 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k196 : c 20 = 1 → c 21 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k197 : c 20 = 2 → c 21 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k198 : c 20 = 0 → c 45 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k199 : c 20 = 1 → c 45 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k200 : c 20 = 2 → c 45 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k201 : c 21 = 0 → c 36 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k202 : c 21 = 2 → c 36 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k203 : c 21 = 0 → c 37 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k204 : c 21 = 2 → c 37 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k205 : c 22 = 1 → c 32 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k206 : c 22 = 0 → c 42 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k207 : c 22 = 2 → c 42 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k208 : c 22 = 0 → c 45 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k209 : c 22 = 2 → c 45 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k210 : c 23 = 0 → c 31 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k211 : c 23 = 2 → c 31 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k212 : c 23 = 1 → c 32 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k213 : c 23 = 0 → c 40 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k214 : c 23 = 2 → c 40 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k215 : c 24 = 0 → c 33 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k216 : c 24 = 1 → c 33 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k217 : c 24 = 2 → c 33 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k218 : c 24 = 0 → c 35 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k219 : c 24 = 1 → c 35 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k220 : c 24 = 2 → c 35 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k221 : c 25 = 1 → c 26 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k222 : c 25 = 2 → c 26 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k223 : c 25 = 2 → c 29 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k224 : c 26 = 0 → c 30 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k225 : c 26 = 1 → c 30 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k226 : c 26 = 2 → c 30 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k227 : c 26 = 0 → c 41 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k228 : c 26 = 1 → c 41 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k229 : c 26 = 2 → c 41 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k230 : c 26 = 1 → c 43 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k231 : c 26 = 2 → c 43 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k232 : c 27 = 1 → c 44 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k233 : c 27 = 2 → c 44 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k234 : c 28 = 0 → c 30 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k235 : c 28 = 1 → c 30 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k236 : c 28 = 2 → c 30 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k237 : c 28 = 0 → c 38 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k238 : c 28 = 2 → c 38 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k239 : c 28 = 0 → c 41 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k240 : c 28 = 1 → c 41 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k241 : c 28 = 2 → c 41 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k242 : c 29 = 1 → c 32 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k243 : c 30 = 0 → c 33 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k244 : c 30 = 1 → c 33 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k245 : c 30 = 2 → c 33 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k246 : c 30 = 0 → c 34 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k247 : c 30 = 1 → c 34 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k248 : c 30 = 2 → c 34 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k249 : c 32 = 1 → c 36 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k250 : c 32 = 1 → c 37 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k251 : c 32 = 1 → c 38 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k252 : c 32 = 1 → c 39 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k253 : c 32 = 1 → c 46 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k254 : c 33 = 1 → c 43 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k255 : c 33 = 2 → c 43 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k256 : c 34 = 0 → c 38 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k257 : c 34 = 2 → c 38 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k258 : c 34 = 0 → c 39 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k259 : c 34 = 2 → c 39 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k260 : c 37 = 0 → c 45 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k261 : c 37 = 2 → c 45 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k262 : c 40 = 0 → c 46 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k263 : c 40 = 2 → c 46 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k264 : c 41 = 0 → c 42 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k265 : c 41 = 1 → c 42 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k266 : c 41 = 2 → c 42 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k267:c 4 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k106 a0 p0
  have k268:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k122 a0 p0
  have k269:c 25 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k123 p0 a0
  have k270:c 27 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k124 p0 a0
  have k271:c 43 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k125 p0 a0
  have k272:c 10 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k136 a0 p0
  have k273:c 11 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k143 a0 p0
  have k274:c 12 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k146 a0 p0
  have k275:c 14 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k155 a0 p0
  have k276:c 22 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k205 a0 p0
  have k277:c 23 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k212 a0 p0
  have k278:c 29 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k242 a0 p0
  have k279:c 36 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k249 p0 a0
  have k280:c 37 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k250 p0 a0
  have k281:c 38 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k251 p0 a0
  have k282:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k252 p0 a0
  have k283:c 46 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k253 p0 a0
  have k284:c 41 = 1 → c 28 ≠ 0 → c 43 = 2 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k281 hu
   let p2:=fun hu=>k240 hu a0
   let p3:=nn (fun hu=>k42 a1 p2 hu)
   let p4:=fun hu=>k238 p3 hu
   let p5:=nn (fun hu=>k54 hu p1 p4)
   let p6:=fun hu=>k256 hu p5
   let p7:=fun hu=>k228 hu a0
   let p8:=fun hu=>k231 hu a2
   let p9:=nn (fun hu=>k40 hu p7 p8)
   let p10:=fun hu=>k224 p9 hu
   let p11:=fun hu=>k236 p3 hu
   let p12:=nn (fun hu=>k44 p10 hu p11)
   let p13:=fun hu=>k247 p12 hu
   let p14:=nn (fun hu=>k49 p6 p13 hu)
   let p15:=fun hu=>k259 p14 hu
   let p16:=nn (fun hu=>k55 hu p0 p15)
   let p17:=fun hu=>k129 hu p16
   let p18:=fun hu=>k244 p12 hu
   let p19:=fun hu=>k255 hu a2
   let p20:=nn (fun hu=>k47 hu p18 p19)
   let p21:=fun hu=>k156 hu p20
   let p22:=fun hu=>k161 hu p14
   let p23:=nn (fun hu=>k21 p21 hu p22)
   let p24:=fun hu=>k127 hu p23
   k12 p17 p24 a3
  have k285:c 41 = 0 → c 26 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k269 hu
   let p1:=fun hu=>k227 hu a0
   let p2:=nn (fun hu=>k40 p1 hu a1)
   let p3:=fun hu=>k221 hu p2
   let p4:=fun hu=>k92 hu a0
   let p5:=nn (fun hu=>k4 p4 a2 hu)
   let p6:=fun hu=>k89 p5 hu
   k39 p0 p3 p6
  have k286:c 41 = 2 → c 2 ≠ 1 → c 45 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k94 hu a0
   let p1:=nn (fun hu=>k4 hu a1 p0)
   let p2:=fun hu=>k85 p1 hu
   let p3:=fun hu=>k152 hu a2
   let p4:=nn (fun hu=>k18 p2 hu p3)
   let p5:=fun hu=>k276 hu
   let p6:=fun hu=>k209 hu a2
   let p7:=nn (fun hu=>k36 hu p5 p6)
   let p8:=fun hu=>k206 p7 hu
   let p9:=fun hu=>k266 a0 hu
   let p10:=nn (fun hu=>k58 p8 hu p9)
   k148 p4 p10
  have k287:c 43 = 2 → c 41 ≠ 2 → c 2 ≠ 1 → c 42 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k231 hu a0
   let p1:=fun hu=>k285 hu p0 a2
   let p2:=nn (fun hu=>k57 p1 hu a1)
   let p3:=nn (fun hu=>k284 p2 hu a0 a4)
   let p4:=fun hu=>k134 hu p3
   let p5:=fun hu=>k272 hu
   let p6:=fun hu=>k265 p2 hu
   let p7:=nn (fun hu=>k58 a3 p6 hu)
   let p8:=fun hu=>k138 hu p7
   k15 p4 p5 p8
  have k288:c 21 = 1 → c 1 ≠ 1 → c 16 = 0 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k196 hu a0
   let p1:=nn (fun hu=>k31 hu p0 a3)
   let p2:=fun hu=>k180 hu p1
   let p3:=fun hu=>k165 a2 hu
   let p4:=fun hu=>k193 hu a0
   let p5:=nn (fun hu=>k29 p3 p4 hu)
   let p6:=fun hu=>k179 hu p5
   let p7:=nn (fun hu=>k25 p2 hu p6)
   let p8:=fun hu=>k72 hu p7
   let p9:=fun hu=>k79 hu p1
   let p10:=nn (fun hu=>k3 p9 a1 hu)
   let p11:=fun hu=>k66 hu p10
   let p12:=nn (fun hu=>k2 hu p8 p11)
   let p13:=fun hu=>k69 p12 hu
   let p14:=fun hu=>k274 hu
   let p15:=fun hu=>k168 a2 hu
   let p16:=fun hu=>k184 p7 hu
   let p17:=nn (fun hu=>k46 p15 p16 hu)
   let p18:=fun hu=>k145 hu p17
   k17 p13 p14 p18
  have k289:c 21 = 2 → c 19 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k202 a0 hu
   let p2:=nn (fun hu=>k52 hu p0 p1)
   let p3:=fun hu=>k100 hu p2
   let p4:=fun hu=>k194 hu a0
   let p5:=nn (fun hu=>k29 a1 hu p4)
   let p6:=fun hu=>k98 hu p5
   k7 p3 p6 a2
  have k290:c 16 = 0 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k274 hu
   let p1:=fun hu=>k168 a0 hu
   let p2:=fun hu=>k280 hu
   let p3:=fun hu=>k261 hu a2
   let p4:=nn (fun hu=>k53 hu p2 p3)
   let p5:=fun hu=>k203 hu p4
   let p6:=fun hu=>k165 a0 hu
   let p7:=fun hu=>k104 hu a1
   let p8:=fun hu=>k289 hu p6 p7
   let p9:=nn (fun hu=>k34 p5 hu p8)
   let p10:=fun hu=>k196 hu p9
   let p11:=fun hu=>k200 hu a2
   let p12:=nn (fun hu=>k31 hu p10 p11)
   let p13:=fun hu=>k180 hu p12
   let p14:=fun hu=>k193 hu p9
   let p15:=nn (fun hu=>k29 p6 p14 hu)
   let p16:=fun hu=>k179 hu p15
   let p17:=nn (fun hu=>k25 p13 hu p16)
   let p18:=fun hu=>k184 p17 hu
   let p19:=nn (fun hu=>k46 p1 p18 hu)
   let p20:=fun hu=>k145 hu p19
   let p21:=nn (fun hu=>k17 hu p0 p20)
   let p22:=fun hu=>k69 hu p21
   let p23:=nn (fun hu=>k288 p9 hu a0 p11)
   let p24:=fun hu=>k65 hu p23
   let p25:=nn (fun hu=>k2 p22 p24 hu)
   let p26:=fun hu=>k74 p23 hu
   let p27:=fun hu=>k77 p23 hu
   let p28:=fun hu=>k152 hu a2
   let p29:=nn (fun hu=>k18 hu p27 p28)
   let p30:=fun hu=>k85 hu p29
   let p31:=fun hu=>k270 hu
   let p32:=fun hu=>k233 hu a1
   let p33:=nn (fun hu=>k41 p31 hu p32)
   let p34:=fun hu=>k90 hu p33
   let p35:=nn (fun hu=>k4 p30 p34 hu)
   let p36:=fun hu=>k84 p35 hu
   let p37:=nn (fun hu=>k13 hu p26 p36)
   let p38:=fun hu=>k120 hu p37
   let p39:=fun hu=>k268 hu
   let p40:=nn (fun hu=>k11 p38 p39 hu)
   k68 p25 p40
  have k291:c 28 = 2 → c 34 ≠ 2 → c 15 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k238 a0 hu
   let p2:=nn (fun hu=>k54 hu p0 p1)
   let p3:=fun hu=>k256 hu p2
   let p4:=nn (fun hu=>k49 p3 hu a1)
   let p5:=fun hu=>k247 hu p4
   let p6:=fun hu=>k236 a0 hu
   let p7:=nn (fun hu=>k44 hu p5 p6)
   let p8:=fun hu=>k243 p7 hu
   let p9:=fun hu=>k160 hu p4
   let p10:=nn (fun hu=>k21 a2 p9 hu)
   let p11:=fun hu=>k158 p10 hu
   k47 p8 a3 p11
  have k292:c 30 = 0 → c 34 ≠ 2 → c 15 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=nn (fun hu=>k49 p0 hu a1)
   let p2:=fun hu=>k160 hu p1
   let p3:=fun hu=>k243 a0 hu
   let p4:=nn (fun hu=>k47 p3 a3 hu)
   let p5:=fun hu=>k158 hu p4
   k21 a2 p2 p5
  have k293:c 41 = 1 → c 28 ≠ 2 → c 42 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k240 hu a0
   let p1:=nn (fun hu=>k42 hu p0 a1)
   let p2:=fun hu=>k134 hu p1
   let p3:=fun hu=>k272 hu
   let p4:=fun hu=>k265 a0 hu
   let p5:=nn (fun hu=>k58 a2 p4 hu)
   let p6:=fun hu=>k138 hu p5
   k15 p2 p3 p6
  have k294:c 44 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k290 hu a0 a1
   let p1:=fun hu=>k176 hu a0
   let p2:=nn (fun hu=>k22 p0 hu p1)
   let p3:=fun hu=>k172 p2 hu
   let p4:=fun hu=>k263 hu a2
   let p5:=nn (fun hu=>k56 hu p3 p4)
   let p6:=fun hu=>k114 hu p5
   let p7:=fun hu=>k119 hu a0
   let p8:=nn (fun hu=>k9 p6 hu p7)
   let p9:=fun hu=>k109 p8 hu
   let p10:=fun hu=>k132 hu a2
   let p11:=nn (fun hu=>k12 hu p9 p10)
   let p12:=fun hu=>k129 p11 hu
   let p13:=fun hu=>k282 hu
   let p14:=nn (fun hu=>k55 p12 p13 hu)
   let p15:=fun hu=>k259 hu p14
   let p16:=fun hu=>k126 p11 hu
   let p17:=fun hu=>k271 hu
   let p18:=fun hu=>k270 hu
   let p19:=fun hu=>k233 hu a0
   let p20:=nn (fun hu=>k41 p18 hu p19)
   let p21:=fun hu=>k90 hu p20
   let p22:=fun hu=>k286 hu p21 a1
   let p23:=fun hu=>k276 hu
   let p24:=fun hu=>k209 hu a1
   let p25:=nn (fun hu=>k36 hu p23 p24)
   let p26:=fun hu=>k206 p25 hu
   let p27:=fun hu=>k287 hu p22 p21 p26 p10
   let p28:=nn (fun hu=>k59 p17 hu p27)
   let p29:=fun hu=>k254 hu p28
   let p30:=fun hu=>k292 hu p15 p16 p29
   let p31:=fun hu=>k291 hu p15 p16 p29
   let p32:=fun hu=>k293 hu p31 p26
   let p33:=nn (fun hu=>k57 hu p32 p22)
   let p34:=fun hu=>k239 hu p33
   let p35:=nn (fun hu=>k42 p34 hu p31)
   let p36:=fun hu=>k235 p35 hu
   let p37:=nn (fun hu=>k285 p33 hu p21)
   let p38:=fun hu=>k226 p37 hu
   k44 p30 p36 p38
  have k295:c 2 = 1 → c 24 ≠ 0 → c 15 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k277 hu
   let p1:=fun hu=>k274 hu
   let p2:=fun hu=>k268 hu
   let p3:=fun hu=>k278 hu
   let p4:=fun hu=>k269 hu
   let p5:=fun hu=>k88 a0 hu
   let p6:=nn (fun hu=>k39 p4 p5 hu)
   let p7:=fun hu=>k223 p6 hu
   let p8:=nn (fun hu=>k43 hu p3 p7)
   let p9:=fun hu=>k133 hu p8
   let p10:=fun hu=>k83 a0 hu
   let p11:=nn (fun hu=>k13 p9 p10 hu)
   let p12:=fun hu=>k121 hu p11
   let p13:=nn (fun hu=>k11 hu p2 p12)
   let p14:=fun hu=>k67 hu p13
   let p15:=fun hu=>k86 a0 hu
   let p16:=fun hu=>k152 hu a3
   let p17:=nn (fun hu=>k18 hu p15 p16)
   let p18:=fun hu=>k76 hu p17
   let p19:=fun hu=>k75 hu p11
   let p20:=nn (fun hu=>k3 p18 hu p19)
   let p21:=fun hu=>k65 hu p20
   let p22:=nn (fun hu=>k2 p14 p21 hu)
   let p23:=fun hu=>k70 p22 hu
   let p24:=nn (fun hu=>k17 hu p1 p23)
   let p25:=fun hu=>k144 p24 hu
   let p26:=fun hu=>k80 p20 hu
   let p27:=fun hu=>k200 hu a3
   let p28:=nn (fun hu=>k31 hu p26 p27)
   let p29:=fun hu=>k180 hu p28
   let p30:=fun hu=>k73 p22 hu
   let p31:=nn (fun hu=>k25 p29 hu p30)
   let p32:=fun hu=>k184 p31 hu
   let p33:=nn (fun hu=>k46 p25 p32 hu)
   let p34:=fun hu=>k211 hu p33
   let p35:=nn (fun hu=>k37 hu p0 p34)
   let p36:=fun hu=>k213 p35 hu
   let p37:=fun hu=>k263 hu a4
   let p38:=nn (fun hu=>k56 p36 hu p37)
   let p39:=fun hu=>k115 hu p38
   let p40:=fun hu=>k172 hu p38
   let p41:=fun hu=>k170 hu p33
   let p42:=nn (fun hu=>k22 hu p40 p41)
   let p43:=fun hu=>k174 p42 hu
   let p44:=fun hu=>k294 hu a3 a4
   let p45:=nn (fun hu=>k60 p43 hu p44)
   let p46:=fun hu=>k190 hu p45
   let p47:=fun hu=>k103 hu p45
   let p48:=fun hu=>k165 p42 hu
   let p49:=fun hu=>k178 p31 hu
   let p50:=nn (fun hu=>k29 p48 p49 hu)
   let p51:=fun hu=>k99 hu p50
   let p52:=nn (fun hu=>k7 hu p47 p51)
   let p53:=fun hu=>k95 p52 hu
   let p54:=fun hu=>k275 hu
   let p55:=nn (fun hu=>k20 p53 p54 hu)
   let p56:=fun hu=>k154 p55 hu
   let p57:=nn (fun hu=>k27 hu p46 p56)
   let p58:=fun hu=>k186 p57 hu
   let p59:=fun hu=>k139 hu p57
   let p60:=fun hu=>k273 hu
   let p61:=nn (fun hu=>k16 p59 p60 hu)
   let p62:=fun hu=>k142 p61 hu
   let p63:=nn (fun hu=>k38 a1 hu p62)
   let p64:=fun hu=>k219 p63 hu
   let p65:=nn (fun hu=>k50 p58 p64 hu)
   let p66:=fun hu=>k113 hu p65
   let p67:=nn (fun hu=>k9 hu p39 p66)
   let p68:=fun hu=>k108 p67 hu
   let p69:=fun hu=>k164 hu p65
   let p70:=nn (fun hu=>k21 a2 hu p69)
   let p71:=fun hu=>k127 hu p70
   let p72:=fun hu=>k132 hu a4
   k12 p68 p71 p72
  have k296:c 30 = 2 → c 41 ≠ 1 → c 15 ≠ 0 → c 33 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k226 hu a0
   let p1:=fun hu=>k245 a0 hu
   let p2:=nn (fun hu=>k47 hu a3 p1)
   let p3:=fun hu=>k215 hu p2
   let p4:=fun hu=>k295 hu p3 a2 a4 a5
   let p5:=fun hu=>k285 hu p0 p4
   let p6:=fun hu=>k286 hu p4 a4
   k57 p5 a1 p6
  have k297:c 15 ≠ 0 → c 33 ≠ 1 → c 34 ≠ 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k274 hu
   let p1:=fun hu=>k268 hu
   let p2:=fun hu=>k278 hu
   let p3:=fun hu=>k269 hu
   let p4:=fun hu=>k292 hu a2 a0 a1
   let p5:=fun hu=>k291 hu a2 a0 a1
   let p6:=fun hu=>k276 hu
   let p7:=fun hu=>k209 hu a3
   let p8:=nn (fun hu=>k36 hu p6 p7)
   let p9:=fun hu=>k206 p8 hu
   let p10:=fun hu=>k293 hu p5 p9
   let p11:=fun hu=>k296 hu p10 a0 a1 a3 a4
   let p12:=nn (fun hu=>k44 p4 hu p11)
   let p13:=fun hu=>k235 hu p12
   let p14:=nn (fun hu=>k42 hu p13 p5)
   let p15:=fun hu=>k239 p14 hu
   let p16:=nn (fun hu=>k57 p15 p10 hu)
   let p17:=nn (fun hu=>k286 p16 hu a3)
   let p18:=fun hu=>k88 p17 hu
   let p19:=nn (fun hu=>k39 p3 p18 hu)
   let p20:=fun hu=>k223 p19 hu
   let p21:=nn (fun hu=>k43 hu p2 p20)
   let p22:=fun hu=>k133 hu p21
   let p23:=fun hu=>k83 p17 hu
   let p24:=nn (fun hu=>k13 p22 p23 hu)
   let p25:=fun hu=>k121 hu p24
   let p26:=nn (fun hu=>k11 hu p1 p25)
   let p27:=fun hu=>k67 hu p26
   let p28:=fun hu=>k86 p17 hu
   let p29:=fun hu=>k152 hu a3
   let p30:=nn (fun hu=>k18 hu p28 p29)
   let p31:=fun hu=>k76 hu p30
   let p32:=fun hu=>k75 hu p24
   let p33:=nn (fun hu=>k3 p31 hu p32)
   let p34:=fun hu=>k65 hu p33
   let p35:=nn (fun hu=>k2 p27 p34 hu)
   let p36:=fun hu=>k70 p35 hu
   let p37:=nn (fun hu=>k17 hu p0 p36)
   let p38:=fun hu=>k144 p37 hu
   let p39:=fun hu=>k80 p33 hu
   let p40:=fun hu=>k200 hu a3
   let p41:=nn (fun hu=>k31 hu p39 p40)
   let p42:=fun hu=>k180 hu p41
   let p43:=fun hu=>k73 p35 hu
   let p44:=nn (fun hu=>k25 p42 hu p43)
   let p45:=fun hu=>k184 p44 hu
   let p46:=nn (fun hu=>k295 p17 hu a0 a3 a4)
   let p47:=fun hu=>k215 p46 hu
   let p48:=nn (fun hu=>k47 p47 a1 hu)
   let p49:=fun hu=>k158 hu p48
   let p50:=nn (fun hu=>k21 a0 hu p49)
   let p51:=fun hu=>k127 hu p50
   let p52:=fun hu=>k132 hu a4
   let p53:=nn (fun hu=>k12 hu p51 p52)
   let p54:=fun hu=>k108 hu p53
   let p55:=fun hu=>k218 p46 hu
   let p56:=fun hu=>k163 p50 hu
   let p57:=nn (fun hu=>k50 p55 p56 hu)
   let p58:=fun hu=>k113 hu p57
   let p59:=nn (fun hu=>k9 p54 hu p58)
   let p60:=fun hu=>k115 p59 hu
   let p61:=fun hu=>k263 hu a4
   let p62:=nn (fun hu=>k56 hu p60 p61)
   let p63:=fun hu=>k213 hu p62
   let p64:=fun hu=>k277 hu
   let p65:=nn (fun hu=>k37 p63 p64 hu)
   let p66:=fun hu=>k211 p65 hu
   k46 p38 p45 p66
  have k298:c 18 = 0 → c 16 ≠ 1 → c 2 ≠ 1 → c 44 ≠ 2 → c 21 ≠ 0 → c 20 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=nn (fun hu=>k60 p0 hu a3)
   let p2:=fun hu=>k103 hu p1
   let p3:=fun hu=>k153 hu a0
   let p4:=fun hu=>k275 hu
   let p5:=nn (fun hu=>k20 p3 p4 hu)
   let p6:=fun hu=>k96 hu p5
   let p7:=nn (fun hu=>k7 hu p2 p6)
   let p8:=fun hu=>k97 p7 hu
   let p9:=fun hu=>k289 hu p8 p6
   let p10:=nn (fun hu=>k34 a4 hu p9)
   let p11:=fun hu=>k270 hu
   let p12:=fun hu=>k232 hu p1
   let p13:=nn (fun hu=>k41 p11 p12 hu)
   let p14:=fun hu=>k91 hu p13
   let p15:=nn (fun hu=>k4 hu a2 p14)
   let p16:=fun hu=>k85 p15 hu
   let p17:=nn (fun hu=>k18 p16 hu a6)
   let p18:=fun hu=>k77 hu p17
   let p19:=fun hu=>k288 p10 p18 hu a5
   let p20:=fun hu=>k193 hu p10
   let p21:=nn (fun hu=>k29 p8 p20 hu)
   let p22:=fun hu=>k167 hu p21
   k22 p19 a1 p22
  have k299:c 18 = 1 → c 5 ≠ 1 → c 35 ≠ 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=nn (fun hu=>k60 hu p0 a3)
   let p2:=fun hu=>k117 hu p1
   let p3:=fun hu=>k187 a0 hu
   let p4:=nn (fun hu=>k50 a2 p3 hu)
   let p5:=fun hu=>k113 hu p4
   k9 p2 a1 p5
  have k300:c 44 = 0 → c 18 ≠ 1 → c 24 ≠ 2 → c 5 ≠ 1 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k273 hu
   let p1:=fun hu=>k189 hu a0
   let p2:=nn (fun hu=>k27 p1 a1 hu)
   let p3:=fun hu=>k140 hu p2
   let p4:=nn (fun hu=>k16 hu p0 p3)
   let p5:=fun hu=>k141 p4 hu
   let p6:=fun hu=>k117 hu a0
   let p7:=nn (fun hu=>k9 p6 a3 hu)
   let p8:=fun hu=>k113 p7 hu
   let p9:=nn (fun hu=>k50 a4 hu p8)
   let p10:=fun hu=>k219 hu p9
   k38 p5 p10 a2
  have k301:c 33 ≠ 1 → c 34 ≠ 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 hu
   let p1:=nn (fun hu=>k297 hu a0 a1 a2 a3)
   let p2:=fun hu=>k126 hu p1
   let p3:=fun hu=>k132 hu a3
   let p4:=nn (fun hu=>k12 p2 hu p3)
   let p5:=fun hu=>k109 hu p4
   let p6:=fun hu=>k162 p1 hu
   let p7:=fun hu=>k294 hu a2 a3
   let p8:=fun hu=>k299 hu p5 p6 p7
   let p9:=fun hu=>k156 p1 hu
   let p10:=nn (fun hu=>k47 p9 a0 hu)
   let p11:=fun hu=>k217 hu p10
   let p12:=fun hu=>k300 hu p8 p11 p5 p6
   let p13:=nn (fun hu=>k60 p12 hu p7)
   let p14:=fun hu=>k175 hu p13
   let p15:=fun hu=>k269 hu
   let p16:=fun hu=>k159 p1 hu
   let p17:=nn (fun hu=>k49 p16 hu a1)
   let p18:=fun hu=>k247 hu p17
   let p19:=fun hu=>k245 hu p10
   let p20:=nn (fun hu=>k44 hu p18 p19)
   let p21:=fun hu=>k224 hu p20
   let p22:=fun hu=>k271 hu
   let p23:=fun hu=>k255 p10 hu
   let p24:=nn (fun hu=>k59 p22 hu p23)
   let p25:=fun hu=>k230 hu p24
   let p26:=nn (fun hu=>k40 p21 p25 hu)
   let p27:=fun hu=>k222 hu p26
   let p28:=nn (fun hu=>k39 p15 hu p27)
   let p29:=fun hu=>k88 hu p28
   let p30:=fun hu=>k280 hu
   let p31:=fun hu=>k261 hu a2
   let p32:=nn (fun hu=>k53 hu p30 p31)
   let p33:=fun hu=>k203 hu p32
   let p34:=fun hu=>k200 hu a2
   let p35:=fun hu=>k152 hu a2
   let p36:=fun hu=>k298 hu p14 p29 p7 p33 p34 p35
   let p37:=nn (fun hu=>k27 p36 p8 hu)
   let p38:=fun hu=>k140 hu p37
   let p39:=nn (fun hu=>k16 hu p0 p38)
   let p40:=fun hu=>k141 p39 hu
   let p41:=fun hu=>k188 p37 hu
   let p42:=nn (fun hu=>k50 p6 hu p41)
   let p43:=fun hu=>k219 hu p42
   k38 p40 p43 p11
  have k302:c 2 ≠ 1 → c 43 = 2 → c 45 = 2 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k276 hu
   let p1:=fun hu=>k209 hu a2
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k286 hu a0 a2
   let p4:=nn (fun hu=>k287 a1 p3 a0 hu a3)
   k206 p2 p4
  have k303:c 44 = 1 → c 16 ≠ 2 → c 19 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k275 hu
   let p1:=fun hu=>k190 hu a0
   let p2:=nn (fun hu=>k27 a3 p1 hu)
   let p3:=fun hu=>k154 hu p2
   let p4:=nn (fun hu=>k20 hu p0 p3)
   let p5:=fun hu=>k95 hu p4
   let p6:=fun hu=>k103 hu a0
   let p7:=fun hu=>k175 hu a0
   let p8:=nn (fun hu=>k22 hu p7 a1)
   let p9:=fun hu=>k165 p8 hu
   let p10:=nn (fun hu=>k29 p9 a2 hu)
   let p11:=fun hu=>k99 hu p10
   k7 p5 p6 p11
  have k304:c 33 = 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k274 hu
   let p1:=fun hu=>k268 hu
   let p2:=fun hu=>k278 hu
   let p3:=fun hu=>k269 hu
   let p4:=fun hu=>k271 hu
   let p5:=fun hu=>k254 a0 hu
   let p6:=nn (fun hu=>k59 p4 p5 hu)
   let p7:=fun hu=>k132 hu a2
   let p8:=nn (fun hu=>k302 hu p6 a1 p7)
   let p9:=fun hu=>k88 p8 hu
   let p10:=nn (fun hu=>k39 p3 p9 hu)
   let p11:=fun hu=>k223 p10 hu
   let p12:=nn (fun hu=>k43 hu p2 p11)
   let p13:=fun hu=>k133 hu p12
   let p14:=fun hu=>k83 p8 hu
   let p15:=nn (fun hu=>k13 p13 p14 hu)
   let p16:=fun hu=>k121 hu p15
   let p17:=nn (fun hu=>k11 hu p1 p16)
   let p18:=fun hu=>k67 hu p17
   let p19:=fun hu=>k86 p8 hu
   let p20:=fun hu=>k152 hu a1
   let p21:=nn (fun hu=>k18 hu p19 p20)
   let p22:=fun hu=>k76 hu p21
   let p23:=fun hu=>k75 hu p15
   let p24:=nn (fun hu=>k3 p22 hu p23)
   let p25:=fun hu=>k65 hu p24
   let p26:=nn (fun hu=>k2 p18 p25 hu)
   let p27:=fun hu=>k70 p26 hu
   let p28:=nn (fun hu=>k17 hu p0 p27)
   let p29:=fun hu=>k144 p28 hu
   let p30:=fun hu=>k80 p24 hu
   let p31:=fun hu=>k200 hu a1
   let p32:=nn (fun hu=>k31 hu p30 p31)
   let p33:=fun hu=>k180 hu p32
   let p34:=fun hu=>k73 p26 hu
   let p35:=nn (fun hu=>k25 p33 hu p34)
   let p36:=fun hu=>k184 p35 hu
   let p37:=nn (fun hu=>k46 p29 p36 hu)
   let p38:=fun hu=>k170 hu p37
   let p39:=fun hu=>k178 p35 hu
   let p40:=fun hu=>k273 hu
   let p41:=fun hu=>k267 hu
   let p42:=fun hu=>k107 hu p6
   let p43:=nn (fun hu=>k8 hu p41 p42)
   let p44:=fun hu=>k105 p43 hu
   let p45:=fun hu=>k216 hu a0
   let p46:=nn (fun hu=>k38 p44 p45 hu)
   let p47:=fun hu=>k142 hu p46
   let p48:=nn (fun hu=>k16 hu p40 p47)
   let p49:=fun hu=>k139 p48 hu
   let p50:=fun hu=>k303 hu p38 p39 p49
   let p51:=fun hu=>k294 hu a1 a2
   let p52:=nn (fun hu=>k60 hu p50 p51)
   let p53:=fun hu=>k174 hu p52
   let p54:=nn (fun hu=>k22 p53 hu p38)
   let p55:=fun hu=>k277 hu
   let p56:=fun hu=>k211 hu p37
   let p57:=nn (fun hu=>k37 hu p55 p56)
   let p58:=fun hu=>k213 p57 hu
   let p59:=fun hu=>k263 hu a2
   let p60:=nn (fun hu=>k56 p58 hu p59)
   k172 p54 p60
  have k305:c 18 = 2 → c 24 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k273 hu
   let p1:=fun hu=>k140 hu a0
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k141 p2 hu
   let p4:=fun hu=>k188 a0 hu
   let p5:=nn (fun hu=>k50 a2 hu p4)
   let p6:=fun hu=>k219 hu p5
   k38 p3 p6 a1
  have k306:c 45 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k304 hu a0 a1
   let p2:=nn (fun hu=>k301 p1 hu a0 a1)
   let p3:=fun hu=>k257 p2 hu
   let p4:=nn (fun hu=>k54 hu p0 p3)
   let p5:=fun hu=>k237 hu p4
   let p6:=fun hu=>k271 hu
   let p7:=fun hu=>k282 hu
   let p8:=fun hu=>k259 p2 hu
   let p9:=nn (fun hu=>k55 hu p7 p8)
   let p10:=fun hu=>k129 hu p9
   let p11:=fun hu=>k132 hu a1
   let p12:=nn (fun hu=>k12 p10 hu p11)
   let p13:=fun hu=>k127 p12 hu
   let p14:=fun hu=>k161 hu p2
   let p15:=nn (fun hu=>k21 hu p13 p14)
   let p16:=fun hu=>k156 p15 hu
   let p17:=nn (fun hu=>k47 p16 p1 hu)
   let p18:=fun hu=>k255 p17 hu
   let p19:=nn (fun hu=>k59 p6 hu p18)
   let p20:=fun hu=>k230 hu p19
   let p21:=fun hu=>k269 hu
   let p22:=fun hu=>k109 hu p12
   let p23:=fun hu=>k162 p15 hu
   let p24:=fun hu=>k294 hu a0 a1
   let p25:=fun hu=>k299 hu p22 p23 p24
   let p26:=fun hu=>k217 hu p17
   let p27:=fun hu=>k305 hu p26 p23
   let p28:=nn (fun hu=>k27 hu p25 p27)
   let p29:=fun hu=>k300 hu p25 p26 p22 p23
   let p30:=nn (fun hu=>k60 p29 hu p24)
   let p31:=fun hu=>k175 hu p30
   let p32:=fun hu=>k280 hu
   let p33:=fun hu=>k261 hu a0
   let p34:=nn (fun hu=>k53 hu p32 p33)
   let p35:=fun hu=>k203 hu p34
   let p36:=fun hu=>k200 hu a0
   let p37:=fun hu=>k152 hu a0
   let p38:=nn (fun hu=>k298 p28 p31 hu p24 p35 p36 p37)
   let p39:=fun hu=>k88 p38 hu
   let p40:=nn (fun hu=>k39 p21 p39 hu)
   let p41:=fun hu=>k222 p40 hu
   let p42:=nn (fun hu=>k40 hu p20 p41)
   let p43:=fun hu=>k224 p42 hu
   let p44:=fun hu=>k248 hu p2
   let p45:=nn (fun hu=>k44 p43 hu p44)
   let p46:=fun hu=>k235 hu p45
   let p47:=fun hu=>k227 p42 hu
   let p48:=fun hu=>k93 p38 hu
   let p49:=nn (fun hu=>k57 p47 p48 hu)
   let p50:=fun hu=>k241 hu p49
   k42 p5 p46 p50
  have k307:c 2 = 1 → c 33 = 2 → c 34 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k271 hu
   let p1:=fun hu=>k255 a1 hu
   let p2:=nn (fun hu=>k59 p0 hu p1)
   let p3:=fun hu=>k230 hu p2
   let p4:=fun hu=>k269 hu
   let p5:=fun hu=>k88 a0 hu
   let p6:=nn (fun hu=>k39 p4 p5 hu)
   let p7:=fun hu=>k222 p6 hu
   let p8:=nn (fun hu=>k40 hu p3 p7)
   let p9:=fun hu=>k224 p8 hu
   let p10:=fun hu=>k245 hu a1
   let p11:=nn (fun hu=>k44 p9 hu p10)
   let p12:=fun hu=>k235 hu p11
   let p13:=fun hu=>k227 p8 hu
   let p14:=fun hu=>k93 a0 hu
   let p15:=nn (fun hu=>k57 p13 p14 hu)
   let p16:=fun hu=>k241 hu p15
   let p17:=nn (fun hu=>k42 hu p12 p16)
   let p18:=fun hu=>k237 p17 hu
   let p19:=fun hu=>k281 hu
   let p20:=fun hu=>k247 p11 hu
   let p21:=nn (fun hu=>k49 a2 p20 hu)
   let p22:=fun hu=>k257 p21 hu
   k54 p18 p19 p22
  have k308:c 42 = 2 → c 13 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k276 hu
   let p1:=fun hu=>k207 hu a0
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k208 p2 hu
   let p4:=fun hu=>k149 hu a0
   let p5:=nn (fun hu=>k18 a1 hu p4)
   let p6:=fun hu=>k151 p5 hu
   k62 p3 p6 a2
  have k309:c 30 = 1 → c 28 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k235 hu a0
   let p1:=nn (fun hu=>k42 hu p0 a1)
   let p2:=fun hu=>k237 p1 hu
   let p3:=fun hu=>k281 hu
   let p4:=fun hu=>k247 a0 hu
   let p5:=nn (fun hu=>k49 a2 p4 hu)
   let p6:=fun hu=>k257 p5 hu
   k54 p2 p3 p6
  have k310:c 28 ≠ 2 → c 41 ≠ 0 → c 33 = 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k309 hu a0 a3
   let p1:=fun hu=>k245 hu a2
   let p2:=nn (fun hu=>k44 hu p0 p1)
   let p3:=fun hu=>k234 hu p2
   let p4:=nn (fun hu=>k42 p3 hu a0)
   let p5:=fun hu=>k240 p4 hu
   let p6:=fun hu=>k224 hu p2
   let p7:=fun hu=>k271 hu
   let p8:=fun hu=>k255 a2 hu
   let p9:=nn (fun hu=>k59 p7 hu p8)
   let p10:=fun hu=>k230 hu p9
   let p11:=nn (fun hu=>k40 p6 p10 hu)
   let p12:=fun hu=>k229 p11 hu
   k57 a1 p5 p12
  have k311:c 2 = 0 → c 33 = 2 → c 34 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k272 hu
   let p1:=fun hu=>k92 a0 hu
   let p2:=nn (fun hu=>k310 hu p1 a1 a2)
   let p3:=fun hu=>k135 hu p2
   let p4:=nn (fun hu=>k15 hu p0 p3)
   let p5:=fun hu=>k137 p4 hu
   let p6:=fun hu=>k241 p2 hu
   let p7:=nn (fun hu=>k57 p1 hu p6)
   let p8:=fun hu=>k265 p7 hu
   let p9:=fun hu=>k85 a0 hu
   let p10:=fun hu=>k308 hu p9 a3
   k58 p5 p8 p10
  have k312:c 20 ≠ 2 → c 20 ≠ 1 → c 21 ≠ 2 → c 16 = 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k31 hu a1 a0)
   let p1:=fun hu=>k195 p0 hu
   let p2:=nn (fun hu=>k34 p1 hu a2)
   let p3:=nn (fun hu=>k288 p2 hu a3 a0)
   let p4:=fun hu=>k65 hu p3
   let p5:=fun hu=>k74 p3 hu
   let p6:=nn (fun hu=>k13 hu p5 a4)
   let p7:=fun hu=>k120 hu p6
   let p8:=fun hu=>k268 hu
   let p9:=nn (fun hu=>k11 p7 p8 hu)
   let p10:=fun hu=>k68 hu p9
   let p11:=nn (fun hu=>k2 hu p4 p10)
   let p12:=fun hu=>k274 hu
   let p13:=fun hu=>k168 a3 hu
   let p14:=fun hu=>k180 hu p0
   let p15:=fun hu=>k165 a3 hu
   let p16:=fun hu=>k193 hu p2
   let p17:=nn (fun hu=>k29 p15 p16 hu)
   let p18:=fun hu=>k179 hu p17
   let p19:=nn (fun hu=>k25 p14 hu p18)
   let p20:=fun hu=>k184 p19 hu
   let p21:=nn (fun hu=>k46 p13 p20 hu)
   let p22:=fun hu=>k145 hu p21
   let p23:=nn (fun hu=>k17 hu p12 p22)
   k69 p11 p23
  have k313:c 13 = 0 → c 21 ≠ 2 → c 16 = 0 → c 9 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k168 a2 hu
   let p1:=fun hu=>k76 hu a0
   let p2:=fun hu=>k150 a0 hu
   let p3:=nn (fun hu=>k62 p2 hu a4)
   let p4:=fun hu=>k199 hu p3
   let p5:=nn (fun hu=>k312 hu p4 a1 a2 a3)
   let p6:=fun hu=>k81 hu p5
   let p7:=nn (fun hu=>k3 p1 hu p6)
   let p8:=fun hu=>k65 hu p7
   let p9:=fun hu=>k74 p7 hu
   let p10:=nn (fun hu=>k13 hu p9 a3)
   let p11:=fun hu=>k120 hu p10
   let p12:=fun hu=>k268 hu
   let p13:=nn (fun hu=>k11 p11 p12 hu)
   let p14:=fun hu=>k68 hu p13
   let p15:=nn (fun hu=>k2 hu p8 p14)
   let p16:=fun hu=>k71 p15 hu
   let p17:=fun hu=>k182 hu p5
   let p18:=nn (fun hu=>k25 p16 hu p17)
   let p19:=fun hu=>k184 p18 hu
   let p20:=fun hu=>k69 p15 hu
   let p21:=fun hu=>k274 hu
   let p22:=nn (fun hu=>k17 p20 p21 hu)
   let p23:=fun hu=>k145 p22 hu
   k46 p0 p19 p23
  have k314:c 33 = 2 → c 15 = 0 → c 18 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k126 hu a1
   let p1:=fun hu=>k132 hu a3
   let p2:=nn (fun hu=>k12 p0 hu p1)
   let p3:=fun hu=>k109 hu p2
   let p4:=fun hu=>k189 a2 hu
   let p5:=fun hu=>k270 hu
   let p6:=fun hu=>k159 a1 hu
   let p7:=fun hu=>k306 hu a3
   let p8:=fun hu=>k311 hu a0 p6 p7
   let p9:=fun hu=>k307 hu a0 p6
   let p10:=nn (fun hu=>k4 p8 p9 hu)
   let p11:=fun hu=>k91 p10 hu
   let p12:=nn (fun hu=>k41 p5 hu p11)
   let p13:=fun hu=>k232 p12 hu
   let p14:=nn (fun hu=>k60 p4 p13 hu)
   let p15:=fun hu=>k119 hu p14
   let p16:=nn (fun hu=>k9 hu p3 p15)
   let p17:=fun hu=>k114 p16 hu
   let p18:=fun hu=>k263 hu a3
   let p19:=nn (fun hu=>k56 p17 hu p18)
   let p20:=fun hu=>k172 hu p19
   let p21:=fun hu=>k176 hu p14
   let p22:=nn (fun hu=>k22 hu p20 p21)
   let p23:=fun hu=>k165 p22 hu
   let p24:=fun hu=>k153 hu a2
   let p25:=fun hu=>k275 hu
   let p26:=nn (fun hu=>k20 p24 p25 hu)
   let p27:=fun hu=>k96 hu p26
   let p28:=fun hu=>k289 hu p23 p27
   let p29:=fun hu=>k84 p10 hu
   let p30:=fun hu=>k313 hu p28 p22 p29 p7
   let p31:=fun hu=>k87 p10 hu
   let p32:=nn (fun hu=>k18 p30 hu p31)
   let p33:=fun hu=>k148 p32 hu
   let p34:=fun hu=>k308 hu p30 p7
   let p35:=nn (fun hu=>k58 hu p33 p34)
   let p36:=fun hu=>k137 hu p35
   let p37:=fun hu=>k272 hu
   let p38:=nn (fun hu=>k15 p36 p37 hu)
   let p39:=fun hu=>k264 hu p35
   let p40:=nn (fun hu=>k310 hu p39 a0 p6)
   k135 p38 p40
  have k315:c 33 = 1 → c 24 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k216 hu a0
   let p1:=nn (fun hu=>k38 hu p0 a1)
   let p2:=fun hu=>k105 hu p1
   let p3:=fun hu=>k267 hu
   let p4:=fun hu=>k271 hu
   let p5:=fun hu=>k254 a0 hu
   let p6:=nn (fun hu=>k59 p4 p5 hu)
   let p7:=fun hu=>k107 hu p6
   k8 p2 p3 p7
  have k316:c 17 = 1 → c 20 ≠ 0 → c 1 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k72 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a3)
   let p2:=fun hu=>k64 p1 hu
   let p3:=fun hu=>k181 a0 hu
   let p4:=nn (fun hu=>k31 a1 p3 hu)
   let p5:=fun hu=>k81 hu p4
   k3 p2 a2 p5
  have k317:c 13 = 1 → c 0 ≠ 2 → c 17 ≠ 0 → c 19 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k151 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a4)
   let p2:=fun hu=>k198 hu p1
   let p3:=fun hu=>k77 hu a0
   let p4:=fun hu=>k316 hu p2 p3 a1
   let p5:=nn (fun hu=>k25 a2 p4 hu)
   let p6:=fun hu=>k179 p5 hu
   let p7:=nn (fun hu=>k29 hu a3 p6)
   let p8:=fun hu=>k192 p7 hu
   let p9:=fun hu=>k182 p5 hu
   let p10:=nn (fun hu=>k31 p2 hu p9)
   let p11:=fun hu=>k196 p10 hu
   let p12:=fun hu=>k260 hu p1
   let p13:=fun hu=>k280 hu
   let p14:=nn (fun hu=>k53 p12 p13 hu)
   let p15:=fun hu=>k204 hu p14
   k34 p8 p11 p15
  have k318:c 20 = 1 → c 21 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a2)
   let p2:=fun hu=>k260 hu p1
   let p3:=fun hu=>k280 hu
   let p4:=fun hu=>k196 a0 hu
   let p5:=nn (fun hu=>k34 a1 p4 hu)
   let p6:=fun hu=>k204 p5 hu
   k53 p2 p3 p6
  have k319:c 1 = 1 → c 9 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k65 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a2)
   let p2:=fun hu=>k67 p1 hu
   let p3:=fun hu=>k268 hu
   let p4:=fun hu=>k74 a0 hu
   let p5:=nn (fun hu=>k13 a1 p4 hu)
   let p6:=fun hu=>k121 hu p5
   k11 p2 p3 p6
  have k320:c 13 = 2 → c 0 ≠ 2 → c 17 ≠ 0 → c 2 ≠ 1 → c 19 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k87 hu a0
   let p1:=nn (fun hu=>k4 hu a3 p0)
   let p2:=fun hu=>k82 p1 hu
   let p3:=fun hu=>k319 hu p2 a1
   let p4:=fun hu=>k78 hu a0
   let p5:=nn (fun hu=>k3 hu p3 p4)
   let p6:=fun hu=>k79 p5 hu
   let p7:=fun hu=>k316 hu p6 p3 a1
   let p8:=nn (fun hu=>k25 a2 p7 hu)
   let p9:=fun hu=>k182 p8 hu
   let p10:=nn (fun hu=>k31 p6 hu p9)
   let p11:=fun hu=>k179 p8 hu
   let p12:=nn (fun hu=>k29 hu a4 p11)
   let p13:=fun hu=>k192 p12 hu
   k318 p10 p13 a5
  have k321:c 33 = 0 → c 18 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k243 hu a0
   let p1:=fun hu=>k156 hu a0
   let p2:=fun hu=>k186 a1 hu
   let p3:=fun hu=>k215 hu a0
   let p4:=fun hu=>k139 hu a1
   let p5:=fun hu=>k273 hu
   let p6:=nn (fun hu=>k16 p4 p5 hu)
   let p7:=fun hu=>k142 p6 hu
   let p8:=nn (fun hu=>k38 p3 hu p7)
   let p9:=fun hu=>k219 p8 hu
   let p10:=nn (fun hu=>k50 p2 p9 hu)
   let p11:=fun hu=>k164 hu p10
   let p12:=nn (fun hu=>k21 p1 hu p11)
   let p13:=fun hu=>k127 hu p12
   let p14:=fun hu=>k132 hu a2
   let p15:=nn (fun hu=>k12 hu p13 p14)
   let p16:=fun hu=>k129 p15 hu
   let p17:=fun hu=>k282 hu
   let p18:=nn (fun hu=>k55 p16 p17 hu)
   let p19:=fun hu=>k259 hu p18
   let p20:=fun hu=>k48 a0 hu
   let p21:=fun hu=>k291 hu p19 p1 p20
   let p22:=fun hu=>k108 hu p15
   let p23:=fun hu=>k113 hu p10
   let p24:=nn (fun hu=>k9 p22 hu p23)
   let p25:=fun hu=>k115 p24 hu
   let p26:=fun hu=>k263 hu a2
   let p27:=nn (fun hu=>k56 hu p25 p26)
   let p28:=fun hu=>k171 hu p27
   let p29:=fun hu=>k189 a1 hu
   let p30:=fun hu=>k118 p24 hu
   let p31:=nn (fun hu=>k60 p29 p30 hu)
   let p32:=fun hu=>k176 hu p31
   let p33:=nn (fun hu=>k22 p28 hu p32)
   let p34:=fun hu=>k169 p33 hu
   let p35:=fun hu=>k213 hu p27
   let p36:=fun hu=>k277 hu
   let p37:=nn (fun hu=>k37 p35 p36 hu)
   let p38:=fun hu=>k211 p37 hu
   let p39:=nn (fun hu=>k46 hu p34 p38)
   let p40:=fun hu=>k144 hu p39
   let p41:=fun hu=>k274 hu
   let p42:=nn (fun hu=>k17 p40 p41 hu)
   let p43:=fun hu=>k70 hu p42
   let p44:=fun hu=>k183 hu p39
   let p45:=fun hu=>k166 p33 hu
   let p46:=fun hu=>k306 hu a2
   let p47:=fun hu=>k317 hu p43 p44 p45 p46
   let p48:=fun hu=>k270 hu
   let p49:=fun hu=>k233 hu p31
   let p50:=nn (fun hu=>k41 p48 hu p49)
   let p51:=fun hu=>k90 hu p50
   let p52:=fun hu=>k320 hu p43 p44 p51 p45 p46
   let p53:=nn (fun hu=>k18 hu p47 p52)
   let p54:=fun hu=>k147 p53 hu
   let p55:=fun hu=>k293 hu p21 p54
   let p56:=fun hu=>k85 hu p53
   let p57:=nn (fun hu=>k4 p56 p51 hu)
   let p58:=fun hu=>k94 p57 hu
   let p59:=nn (fun hu=>k57 hu p55 p58)
   let p60:=fun hu=>k239 hu p59
   let p61:=nn (fun hu=>k42 p60 hu p21)
   let p62:=fun hu=>k235 p61 hu
   let p63:=nn (fun hu=>k285 p59 hu p51)
   let p64:=fun hu=>k226 p63 hu
   k44 p0 p62 p64
  have k322:c 18 = 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k321 hu a0 a1
   let p1:=fun hu=>k139 hu a0
   let p2:=fun hu=>k273 hu
   let p3:=nn (fun hu=>k16 p1 p2 hu)
   let p4:=fun hu=>k142 p3 hu
   let p5:=fun hu=>k315 hu p4
   let p6:=nn (fun hu=>k47 p0 p5 hu)
   let p7:=fun hu=>k314 p6 hu a0 a1
   let p8:=fun hu=>k158 hu p6
   let p9:=nn (fun hu=>k21 p7 hu p8)
   let p10:=fun hu=>k127 hu p9
   let p11:=fun hu=>k132 hu a1
   let p12:=nn (fun hu=>k12 hu p10 p11)
   let p13:=fun hu=>k108 hu p12
   let p14:=fun hu=>k186 a0 hu
   let p15:=fun hu=>k163 p9 hu
   let p16:=nn (fun hu=>k50 p14 p15 hu)
   let p17:=fun hu=>k113 hu p16
   let p18:=nn (fun hu=>k9 p13 hu p17)
   let p19:=fun hu=>k115 p18 hu
   let p20:=fun hu=>k263 hu a1
   let p21:=nn (fun hu=>k56 hu p19 p20)
   let p22:=fun hu=>k171 hu p21
   let p23:=fun hu=>k189 a0 hu
   let p24:=fun hu=>k118 p18 hu
   let p25:=nn (fun hu=>k60 p23 p24 hu)
   let p26:=fun hu=>k176 hu p25
   let p27:=nn (fun hu=>k22 p22 hu p26)
   let p28:=fun hu=>k169 p27 hu
   let p29:=fun hu=>k213 hu p21
   let p30:=fun hu=>k277 hu
   let p31:=nn (fun hu=>k37 p29 p30 hu)
   let p32:=fun hu=>k211 p31 hu
   let p33:=nn (fun hu=>k46 hu p28 p32)
   let p34:=fun hu=>k144 hu p33
   let p35:=fun hu=>k274 hu
   let p36:=nn (fun hu=>k17 p34 p35 hu)
   let p37:=fun hu=>k70 hu p36
   let p38:=fun hu=>k183 hu p33
   let p39:=fun hu=>k166 p27 hu
   let p40:=fun hu=>k306 hu a1
   let p41:=fun hu=>k317 hu p37 p38 p39 p40
   let p42:=fun hu=>k270 hu
   let p43:=fun hu=>k233 hu p25
   let p44:=nn (fun hu=>k41 p42 hu p43)
   let p45:=fun hu=>k90 hu p44
   let p46:=fun hu=>k320 hu p37 p38 p45 p39 p40
   let p47:=nn (fun hu=>k18 hu p41 p46)
   let p48:=fun hu=>k85 hu p47
   let p49:=nn (fun hu=>k4 p48 p45 hu)
   let p50:=fun hu=>k129 p12 hu
   let p51:=fun hu=>k282 hu
   let p52:=nn (fun hu=>k55 p50 p51 hu)
   let p53:=fun hu=>k259 hu p52
   let p54:=fun hu=>k292 hu p53 p7 p5
   let p55:=fun hu=>k245 hu p6
   let p56:=nn (fun hu=>k44 p54 hu p55)
   let p57:=fun hu=>k235 hu p56
   let p58:=fun hu=>k291 hu p53 p7 p5
   let p59:=nn (fun hu=>k42 hu p57 p58)
   let p60:=fun hu=>k239 p59 hu
   let p61:=fun hu=>k147 p47 hu
   let p62:=fun hu=>k293 hu p58 p61
   let p63:=nn (fun hu=>k57 p60 p62 hu)
   k94 p49 p63
  have k323:c 15 ≠ 0 → c 33 = 2 → c 33 ≠ 1 → c 41 ≠ 2 → c 42 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k158 hu a1
   let p1:=nn (fun hu=>k21 a0 hu p0)
   let p2:=fun hu=>k127 hu p1
   let p3:=nn (fun hu=>k12 hu p2 a5)
   let p4:=fun hu=>k129 p3 hu
   let p5:=fun hu=>k282 hu
   let p6:=nn (fun hu=>k55 p4 p5 hu)
   let p7:=fun hu=>k259 hu p6
   let p8:=fun hu=>k291 hu p7 a0 a2
   let p9:=fun hu=>k293 hu p8 a4
   let p10:=nn (fun hu=>k57 hu p9 a3)
   let p11:=fun hu=>k239 hu p10
   let p12:=fun hu=>k292 hu p7 a0 a2
   let p13:=fun hu=>k245 hu a1
   let p14:=nn (fun hu=>k44 p12 hu p13)
   let p15:=fun hu=>k235 hu p14
   k42 p11 p15 p8
  have k324:c 33 = 2 → c 5 ≠ 0 → c 33 ≠ 1 → c 41 ≠ 2 → c 42 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k132 hu a5
   let p1:=nn (fun hu=>k323 hu a0 a2 a3 a4 p0)
   let p2:=fun hu=>k126 hu p1
   let p3:=nn (fun hu=>k12 p2 hu p0)
   let p4:=fun hu=>k109 hu p3
   let p5:=nn (fun hu=>k9 a1 p4 hu)
   let p6:=fun hu=>k162 p1 hu
   let p7:=fun hu=>k322 hu a5
   let p8:=fun hu=>k217 hu a0
   let p9:=fun hu=>k305 hu p8 p6
   let p10:=nn (fun hu=>k27 p7 hu p9)
   let p11:=fun hu=>k187 p10 hu
   let p12:=nn (fun hu=>k50 p6 p11 hu)
   k113 p5 p12
  have k325:c 28 ≠ 2 → c 30 ≠ 0 → c 2 = 2 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 hu a0 a3
   let p1:=fun hu=>k94 a2 hu
   let p2:=nn (fun hu=>k57 hu p0 p1)
   let p3:=fun hu=>k239 hu p2
   let p4:=nn (fun hu=>k42 p3 hu a0)
   let p5:=fun hu=>k235 p4 hu
   let p6:=fun hu=>k6 hu a2
   let p7:=nn (fun hu=>k285 p2 hu p6)
   let p8:=fun hu=>k226 p7 hu
   k44 a1 p5 p8
  have k326:c 33 = 0 → c 33 ≠ 1 → c 2 = 2 → c 42 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k243 hu a0
   let p2:=nn (fun hu=>k325 hu p1 a2 a3)
   let p3:=fun hu=>k156 hu a0
   let p4:=nn (fun hu=>k291 p2 hu p3 a1)
   let p5:=fun hu=>k259 p4 hu
   let p6:=nn (fun hu=>k55 hu p0 p5)
   let p7:=fun hu=>k129 hu p6
   let p8:=fun hu=>k161 hu p4
   let p9:=nn (fun hu=>k21 p3 hu p8)
   let p10:=fun hu=>k127 hu p9
   k12 p7 p10 a4
  have k327:c 2 = 2 → c 13 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k271 hu
   let p1:=fun hu=>k94 a0 hu
   let p2:=fun hu=>k6 hu a0
   let p3:=fun hu=>k147 a1 hu
   let p4:=fun hu=>k132 hu a2
   let p5:=fun hu=>k287 hu p1 p2 p3 p4
   let p6:=nn (fun hu=>k59 p0 hu p5)
   let p7:=fun hu=>k254 hu p6
   let p8:=fun hu=>k326 hu p7 a0 p3 p4
   let p9:=nn (fun hu=>k47 p8 p7 hu)
   let p10:=nn (fun hu=>k324 p9 hu p7 p1 p3 a2)
   let p11:=fun hu=>k114 p10 hu
   let p12:=fun hu=>k263 hu a2
   let p13:=nn (fun hu=>k56 p11 hu p12)
   let p14:=fun hu=>k172 hu p13
   let p15:=fun hu=>k117 p10 hu
   let p16:=fun hu=>k270 hu
   let p17:=fun hu=>k91 a0 hu
   let p18:=nn (fun hu=>k41 p16 hu p17)
   let p19:=fun hu=>k232 p18 hu
   let p20:=nn (fun hu=>k60 p15 p19 hu)
   let p21:=fun hu=>k176 hu p20
   let p22:=nn (fun hu=>k22 hu p14 p21)
   let p23:=fun hu=>k165 p22 hu
   let p24:=fun hu=>k104 hu p20
   let p25:=fun hu=>k289 hu p23 p24
   let p26:=fun hu=>k84 a0 hu
   let p27:=fun hu=>k306 hu a2
   k313 a1 p25 p22 p26 p27
  have k328:c 13 = 0 → c 0 ≠ 2 → c 2 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k76 hu a0
   let p1:=fun hu=>k278 hu
   let p2:=fun hu=>k269 hu
   let p3:=fun hu=>k327 hu a0 a3
   let p4:=nn (fun hu=>k4 a2 hu p3)
   let p5:=fun hu=>k88 p4 hu
   let p6:=nn (fun hu=>k39 p2 p5 hu)
   let p7:=fun hu=>k223 p6 hu
   let p8:=nn (fun hu=>k43 hu p1 p7)
   let p9:=fun hu=>k133 hu p8
   let p10:=fun hu=>k319 hu p9 a1
   let p11:=nn (fun hu=>k3 p0 p10 hu)
   let p12:=fun hu=>k83 p4 hu
   let p13:=nn (fun hu=>k13 p9 p12 hu)
   k75 p11 p13
  have k329:c 16 = 0 → c 20 ≠ 0 → c 44 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k275 hu
   let p2:=fun hu=>k322 hu a3
   let p3:=fun hu=>k174 a0 hu
   let p4:=nn (fun hu=>k60 p3 hu a2)
   let p5:=fun hu=>k190 hu p4
   let p6:=nn (fun hu=>k27 p2 p5 hu)
   let p7:=fun hu=>k154 hu p6
   let p8:=nn (fun hu=>k20 hu p1 p7)
   let p9:=fun hu=>k95 hu p8
   let p10:=fun hu=>k103 hu p4
   let p11:=nn (fun hu=>k7 p9 p10 hu)
   let p12:=fun hu=>k101 p11 hu
   let p13:=nn (fun hu=>k52 hu p0 p12)
   let p14:=fun hu=>k201 hu p13
   let p15:=fun hu=>k306 hu a3
   let p16:=fun hu=>k318 hu p14 p15
   let p17:=nn (fun hu=>k31 a1 p16 hu)
   let p18:=fun hu=>k23 a0 hu
   let p19:=nn (fun hu=>k303 p4 p18 hu p2)
   let p20:=fun hu=>k193 p19 hu
   let p21:=nn (fun hu=>k34 p14 p20 hu)
   k197 p17 p21
  have k330:c 21 ≠ 0 → c 19 ≠ 2 → c 17 ≠ 1 → c 20 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k318 hu a0 a4
   let p1:=nn (fun hu=>k31 a3 p0 hu)
   let p2:=fun hu=>k182 hu p1
   let p3:=nn (fun hu=>k25 hu a2 p2)
   let p4:=fun hu=>k177 p3 hu
   let p5:=fun hu=>k197 p1 hu
   let p6:=nn (fun hu=>k34 a0 hu p5)
   let p7:=fun hu=>k193 hu p6
   k29 p4 p7 a1
  have k331:c 3 = 0 → c 44 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k102 a0 hu
   let p1:=nn (fun hu=>k60 p0 hu a1)
   let p2:=fun hu=>k190 hu p1
   let p3:=fun hu=>k95 a0 hu
   let p4:=fun hu=>k275 hu
   let p5:=nn (fun hu=>k20 p3 p4 hu)
   let p6:=fun hu=>k154 p5 hu
   k27 a2 p2 p6
  have k332:c 3 = 2 → c 17 ≠ 1 → c 20 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k99 a0 hu
   let p1:=nn (fun hu=>k330 hu p0 a1 a2 a3)
   let p2:=fun hu=>k279 hu
   let p3:=fun hu=>k101 a0 hu
   let p4:=nn (fun hu=>k52 hu p2 p3)
   k201 p1 p4
  have k333:c 19 = 2 → c 16 ≠ 0 → c 17 ≠ 1 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k179 hu a0
   let p1:=nn (fun hu=>k25 hu a2 p0)
   let p2:=fun hu=>k183 p1 hu
   let p3:=fun hu=>k167 hu a0
   let p4:=nn (fun hu=>k22 a1 hu p3)
   let p5:=fun hu=>k169 p4 hu
   k46 p2 p5 a3
  have k334:c 13 = 2 → c 12 = 2 → c 2 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k270 hu
   let p1:=fun hu=>k87 hu a0
   let p2:=nn (fun hu=>k4 a2 hu p1)
   let p3:=fun hu=>k90 p2 hu
   let p4:=nn (fun hu=>k41 p0 p3 hu)
   let p5:=fun hu=>k233 p4 hu
   let p6:=fun hu=>k322 hu a3
   let p7:=fun hu=>k331 hu p5 p6
   let p8:=fun hu=>k278 hu
   let p9:=fun hu=>k269 hu
   let p10:=fun hu=>k88 p2 hu
   let p11:=nn (fun hu=>k39 p9 p10 hu)
   let p12:=fun hu=>k223 p11 hu
   let p13:=nn (fun hu=>k43 hu p8 p12)
   let p14:=fun hu=>k133 hu p13
   let p15:=fun hu=>k70 hu a1
   let p16:=fun hu=>k319 hu p14 p15
   let p17:=fun hu=>k78 hu a0
   let p18:=nn (fun hu=>k3 hu p16 p17)
   let p19:=fun hu=>k79 p18 hu
   let p20:=fun hu=>k316 hu p19 p16 p15
   let p21:=fun hu=>k152 a0 hu
   let p22:=fun hu=>k332 hu p20 p19 p21
   let p23:=nn (fun hu=>k7 p7 hu p22)
   let p24:=fun hu=>k98 p23 hu
   let p25:=fun hu=>k329 hu p19 p5 a3
   let p26:=fun hu=>k145 a1 hu
   let p27:=fun hu=>k333 hu p25 p20 p26
   let p28:=nn (fun hu=>k29 hu p24 p27)
   let p29:=nn (fun hu=>k330 hu p27 p20 p19 p21)
   k192 p28 p29
  have k335:c 19 = 1 → c 3 ≠ 2 → c 28 ≠ 2 → c 41 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k166 hu a0
   let p1:=fun hu=>k98 hu a0
   let p2:=nn (fun hu=>k7 hu p1 a1)
   let p3:=fun hu=>k322 hu a4
   let p4:=nn (fun hu=>k331 p2 hu p3)
   let p5:=fun hu=>k176 hu p4
   let p6:=nn (fun hu=>k22 hu p0 p5)
   let p7:=fun hu=>k171 p6 hu
   let p8:=fun hu=>k263 hu a4
   let p9:=nn (fun hu=>k56 p7 hu p8)
   let p10:=fun hu=>k115 hu p9
   let p11:=fun hu=>k119 hu p4
   let p12:=nn (fun hu=>k9 hu p10 p11)
   let p13:=fun hu=>k108 p12 hu
   let p14:=fun hu=>k132 hu a4
   let p15:=nn (fun hu=>k12 p13 hu p14)
   let p16:=fun hu=>k127 p15 hu
   let p17:=fun hu=>k111 p12 hu
   let p18:=fun hu=>k95 p2 hu
   let p19:=fun hu=>k275 hu
   let p20:=nn (fun hu=>k20 p18 p19 hu)
   let p21:=fun hu=>k154 p20 hu
   let p22:=nn (fun hu=>k27 p3 hu p21)
   let p23:=fun hu=>k187 p22 hu
   let p24:=nn (fun hu=>k50 p17 p23 hu)
   let p25:=fun hu=>k164 hu p24
   let p26:=nn (fun hu=>k21 hu p16 p25)
   let p27:=fun hu=>k156 p26 hu
   let p28:=fun hu=>k220 hu p24
   let p29:=fun hu=>k315 hu p28
   let p30:=fun hu=>k159 p26 hu
   let p31:=fun hu=>k310 a2 a3 hu p30
   k47 p27 p29 p31
  have k336:c 12 = 2 → c 2 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k70 hu a0
   let p1:=fun hu=>k328 hu p0 a1 a2
   let p2:=fun hu=>k334 hu a0 a1 a2
   let p3:=nn (fun hu=>k18 p1 hu p2)
   let p4:=fun hu=>k151 p3 hu
   let p5:=fun hu=>k306 hu a2
   let p6:=nn (fun hu=>k62 hu p4 p5)
   let p7:=fun hu=>k198 hu p6
   let p8:=fun hu=>k77 hu p3
   let p9:=fun hu=>k316 hu p7 p8 p0
   let p10:=fun hu=>k332 hu p9 p7 p5
   let p11:=fun hu=>k148 p3 hu
   let p12:=fun hu=>k308 hu p1 p5
   let p13:=nn (fun hu=>k58 hu p11 p12)
   let p14:=fun hu=>k137 hu p13
   let p15:=fun hu=>k272 hu
   let p16:=nn (fun hu=>k15 p14 p15 hu)
   let p17:=fun hu=>k135 p16 hu
   let p18:=fun hu=>k264 hu p13
   let p19:=fun hu=>k335 hu p10 p17 p18 a2
   let p20:=nn (fun hu=>k317 p3 p0 hu p19 p5)
   let p21:=fun hu=>k177 p20 hu
   let p22:=nn (fun hu=>k29 p21 p19 hu)
   let p23:=fun hu=>k145 a0 hu
   let p24:=nn (fun hu=>k333 p22 hu p9 p23)
   let p25:=fun hu=>k171 p24 hu
   let p26:=fun hu=>k263 hu a2
   let p27:=nn (fun hu=>k56 p25 hu p26)
   let p28:=fun hu=>k115 hu p27
   let p29:=nn (fun hu=>k329 p24 p7 hu a2)
   let p30:=fun hu=>k119 hu p29
   let p31:=nn (fun hu=>k9 hu p28 p30)
   let p32:=fun hu=>k108 p31 hu
   let p33:=fun hu=>k132 hu a2
   let p34:=nn (fun hu=>k12 p32 hu p33)
   let p35:=fun hu=>k127 p34 hu
   let p36:=fun hu=>k111 p31 hu
   let p37:=fun hu=>k322 hu a2
   let p38:=fun hu=>k191 hu p29
   let p39:=nn (fun hu=>k27 p37 hu p38)
   let p40:=fun hu=>k187 p39 hu
   let p41:=nn (fun hu=>k50 p36 p40 hu)
   let p42:=fun hu=>k164 hu p41
   let p43:=nn (fun hu=>k21 hu p35 p42)
   let p44:=fun hu=>k156 p43 hu
   let p45:=fun hu=>k220 hu p41
   let p46:=fun hu=>k315 hu p45
   let p47:=fun hu=>k159 p43 hu
   let p48:=fun hu=>k310 p17 p18 hu p47
   k47 p44 p46 p48
  have k337:c 5 = 0 → c 28 ≠ 2 → c 41 ≠ 0 → c 35 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k108 a0 hu
   let p1:=nn (fun hu=>k12 p0 hu a4)
   let p2:=fun hu=>k127 p1 hu
   let p3:=fun hu=>k111 a0 hu
   let p4:=nn (fun hu=>k50 p3 a3 hu)
   let p5:=fun hu=>k164 hu p4
   let p6:=nn (fun hu=>k21 hu p2 p5)
   let p7:=fun hu=>k156 p6 hu
   let p8:=fun hu=>k220 hu p4
   let p9:=fun hu=>k315 hu p8
   let p10:=fun hu=>k159 p6 hu
   let p11:=fun hu=>k310 a1 a2 hu p10
   k47 p7 p9 p11
  have k338:c 40 = 0 → c 19 = 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k213 hu a0
   let p1:=fun hu=>k277 hu
   let p2:=nn (fun hu=>k37 p0 p1 hu)
   let p3:=fun hu=>k171 hu a0
   let p4:=nn (fun hu=>k333 a1 p3 a2 hu)
   k211 p2 p4
  have k339:c 19 = 2 → c 17 ≠ 1 → c 20 ≠ 0 → c 2 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k194 a0 hu
   let p1:=fun hu=>k338 hu a0 a1
   let p2:=fun hu=>k263 hu a4
   let p3:=nn (fun hu=>k56 p1 hu p2)
   let p4:=fun hu=>k172 hu p3
   let p5:=fun hu=>k167 hu a0
   let p6:=nn (fun hu=>k22 hu p4 p5)
   let p7:=fun hu=>k270 hu
   let p8:=nn (fun hu=>k329 p6 a2 hu a4)
   let p9:=fun hu=>k233 hu p8
   let p10:=nn (fun hu=>k41 p7 hu p9)
   let p11:=fun hu=>k90 hu p10
   let p12:=nn (fun hu=>k4 a3 p11 hu)
   let p13:=fun hu=>k84 p12 hu
   let p14:=fun hu=>k306 hu a4
   let p15:=fun hu=>k313 hu p0 p6 p13 p14
   let p16:=fun hu=>k87 p12 hu
   let p17:=nn (fun hu=>k18 p15 hu p16)
   let p18:=fun hu=>k148 p17 hu
   let p19:=fun hu=>k308 hu p15 p14
   let p20:=nn (fun hu=>k58 hu p18 p19)
   let p21:=fun hu=>k137 hu p20
   let p22:=fun hu=>k272 hu
   let p23:=nn (fun hu=>k15 p21 p22 hu)
   let p24:=fun hu=>k264 hu p20
   let p25:=fun hu=>k115 hu p3
   let p26:=fun hu=>k119 hu p8
   let p27:=nn (fun hu=>k9 hu p25 p26)
   let p28:=fun hu=>k108 p27 hu
   let p29:=fun hu=>k132 hu a4
   let p30:=nn (fun hu=>k12 p28 hu p29)
   let p31:=fun hu=>k127 p30 hu
   let p32:=fun hu=>k111 p27 hu
   let p33:=fun hu=>k322 hu a4
   let p34:=fun hu=>k191 hu p8
   let p35:=nn (fun hu=>k27 p33 hu p34)
   let p36:=fun hu=>k187 p35 hu
   let p37:=nn (fun hu=>k50 p32 p36 hu)
   let p38:=fun hu=>k164 hu p37
   let p39:=nn (fun hu=>k21 hu p31 p38)
   let p40:=fun hu=>k156 p39 hu
   let p41:=fun hu=>k220 hu p37
   let p42:=fun hu=>k315 hu p41
   let p43:=nn (fun hu=>k47 p40 p42 hu)
   let p44:=fun hu=>k159 p39 hu
   let p45:=nn (fun hu=>k310 hu p24 p43 p44)
   k135 p23 p45
  have k340:c 17 ≠ 1 → c 20 ≠ 0 → c 2 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 hu a0 a1 a2 a3
   let p1:=fun hu=>k306 hu a3
   let p2:=nn (fun hu=>k330 hu p0 a0 a1 p1)
   let p3:=fun hu=>k35 p2 hu
   let p4:=fun hu=>k192 hu p2
   let p5:=nn (fun hu=>k29 p4 hu p0)
   let p6:=fun hu=>k166 hu p5
   let p7:=fun hu=>k98 hu p5
   let p8:=fun hu=>k332 hu a0 a1 p1
   let p9:=nn (fun hu=>k7 hu p7 p8)
   let p10:=fun hu=>k322 hu a3
   let p11:=nn (fun hu=>k331 p9 hu p10)
   let p12:=fun hu=>k176 hu p11
   let p13:=nn (fun hu=>k22 hu p6 p12)
   let p14:=fun hu=>k270 hu
   let p15:=fun hu=>k233 hu p11
   let p16:=nn (fun hu=>k41 p14 hu p15)
   let p17:=fun hu=>k90 hu p16
   let p18:=nn (fun hu=>k4 a2 p17 hu)
   let p19:=fun hu=>k84 p18 hu
   let p20:=fun hu=>k313 hu p3 p13 p19 p1
   let p21:=fun hu=>k87 p18 hu
   let p22:=nn (fun hu=>k18 p20 hu p21)
   let p23:=fun hu=>k148 p22 hu
   let p24:=fun hu=>k308 hu p20 p1
   let p25:=nn (fun hu=>k58 hu p23 p24)
   let p26:=fun hu=>k137 hu p25
   let p27:=fun hu=>k272 hu
   let p28:=nn (fun hu=>k15 p26 p27 hu)
   let p29:=fun hu=>k264 hu p25
   let p30:=nn (fun hu=>k335 p5 p8 hu p29 a3)
   k135 p28 p30
  have k341:c 20 ≠ 0 → c 2 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k340 hu a0 a1 a2)
   let p1:=fun hu=>k181 p0 hu
   let p2:=nn (fun hu=>k31 a0 p1 hu)
   let p3:=fun hu=>k197 p2 hu
   let p4:=fun hu=>k277 hu
   let p5:=fun hu=>k274 hu
   let p6:=fun hu=>k336 hu a1 a2
   let p7:=nn (fun hu=>k17 hu p5 p6)
   let p8:=fun hu=>k144 p7 hu
   let p9:=fun hu=>k184 p0 hu
   let p10:=nn (fun hu=>k46 p8 p9 hu)
   let p11:=fun hu=>k211 hu p10
   let p12:=nn (fun hu=>k37 hu p4 p11)
   let p13:=fun hu=>k213 p12 hu
   let p14:=fun hu=>k263 hu a2
   let p15:=nn (fun hu=>k56 p13 hu p14)
   let p16:=fun hu=>k172 hu p15
   let p17:=fun hu=>k170 hu p10
   let p18:=nn (fun hu=>k22 hu p16 p17)
   let p19:=fun hu=>k270 hu
   let p20:=nn (fun hu=>k329 p18 a0 hu a2)
   let p21:=fun hu=>k233 hu p20
   let p22:=nn (fun hu=>k41 p19 hu p21)
   let p23:=fun hu=>k90 hu p22
   let p24:=nn (fun hu=>k4 a1 p23 hu)
   let p25:=fun hu=>k84 p24 hu
   let p26:=fun hu=>k306 hu a2
   let p27:=fun hu=>k313 hu p3 p18 p25 p26
   let p28:=fun hu=>k87 p24 hu
   let p29:=nn (fun hu=>k18 p27 hu p28)
   let p30:=fun hu=>k148 p29 hu
   let p31:=fun hu=>k308 hu p27 p26
   let p32:=nn (fun hu=>k58 hu p30 p31)
   let p33:=fun hu=>k137 hu p32
   let p34:=fun hu=>k272 hu
   let p35:=nn (fun hu=>k15 p33 p34 hu)
   let p36:=fun hu=>k264 hu p32
   let p37:=fun hu=>k115 hu p15
   let p38:=fun hu=>k119 hu p20
   let p39:=nn (fun hu=>k9 hu p37 p38)
   let p40:=fun hu=>k108 p39 hu
   let p41:=fun hu=>k132 hu a2
   let p42:=nn (fun hu=>k12 p40 hu p41)
   let p43:=fun hu=>k127 p42 hu
   let p44:=fun hu=>k111 p39 hu
   let p45:=fun hu=>k322 hu a2
   let p46:=fun hu=>k191 hu p20
   let p47:=nn (fun hu=>k27 p45 hu p46)
   let p48:=fun hu=>k187 p47 hu
   let p49:=nn (fun hu=>k50 p44 p48 hu)
   let p50:=fun hu=>k164 hu p49
   let p51:=nn (fun hu=>k21 hu p43 p50)
   let p52:=fun hu=>k156 p51 hu
   let p53:=fun hu=>k220 hu p49
   let p54:=fun hu=>k315 hu p53
   let p55:=nn (fun hu=>k47 p52 p54 hu)
   let p56:=fun hu=>k159 p51 hu
   let p57:=nn (fun hu=>k310 hu p36 p55 p56)
   k135 p35 p57
  have k342:c 17 = 1 → c 2 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k270 hu
   let p1:=fun hu=>k268 hu
   let p2:=fun hu=>k274 hu
   let p3:=fun hu=>k336 hu a1 a2
   let p4:=nn (fun hu=>k17 hu p2 p3)
   let p5:=fun hu=>k69 hu p4
   let p6:=fun hu=>k72 hu a0
   let p7:=nn (fun hu=>k2 p5 p6 hu)
   let p8:=fun hu=>k68 p7 hu
   let p9:=nn (fun hu=>k11 hu p1 p8)
   let p10:=fun hu=>k120 p9 hu
   let p11:=nn (fun hu=>k341 hu a1 a2)
   let p12:=fun hu=>k79 hu p11
   let p13:=fun hu=>k66 p7 hu
   let p14:=nn (fun hu=>k3 p12 hu p13)
   let p15:=fun hu=>k74 p14 hu
   let p16:=nn (fun hu=>k13 p10 p15 hu)
   let p17:=fun hu=>k84 hu p16
   let p18:=nn (fun hu=>k4 a1 hu p17)
   let p19:=fun hu=>k90 p18 hu
   let p20:=nn (fun hu=>k41 p0 p19 hu)
   let p21:=fun hu=>k277 hu
   let p22:=fun hu=>k144 p4 hu
   let p23:=fun hu=>k184 a0 hu
   let p24:=nn (fun hu=>k46 p22 p23 hu)
   let p25:=fun hu=>k211 hu p24
   let p26:=nn (fun hu=>k37 hu p21 p25)
   let p27:=fun hu=>k213 p26 hu
   let p28:=fun hu=>k263 hu a2
   let p29:=nn (fun hu=>k56 p27 hu p28)
   let p30:=fun hu=>k172 hu p29
   let p31:=fun hu=>k170 hu p24
   let p32:=nn (fun hu=>k22 hu p30 p31)
   let p33:=fun hu=>k174 p32 hu
   let p34:=fun hu=>k178 a0 hu
   let p35:=fun hu=>k322 hu a2
   let p36:=fun hu=>k303 hu p31 p34 p35
   let p37:=nn (fun hu=>k60 p33 p36 hu)
   k233 p20 p37
  have k343:c 2 ≠ 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k341 hu a0 a1)
   let p1:=fun hu=>k79 hu p0
   let p2:=fun hu=>k274 hu
   let p3:=fun hu=>k336 hu a0 a1
   let p4:=nn (fun hu=>k17 hu p2 p3)
   let p5:=fun hu=>k69 hu p4
   let p6:=fun hu=>k180 hu p0
   let p7:=fun hu=>k342 hu a0 a1
   let p8:=nn (fun hu=>k25 p6 p7 hu)
   let p9:=fun hu=>k73 hu p8
   let p10:=nn (fun hu=>k2 p5 hu p9)
   let p11:=fun hu=>k65 p10 hu
   let p12:=fun hu=>k328 hu p9 a0 a1
   let p13:=fun hu=>k198 p0 hu
   let p14:=fun hu=>k306 hu a1
   let p15:=nn (fun hu=>k62 p13 hu p14)
   let p16:=fun hu=>k151 hu p15
   let p17:=nn (fun hu=>k18 p12 p16 hu)
   let p18:=fun hu=>k78 hu p17
   k3 p1 p11 p18
  have k344:c 1 = 2 → c 17 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k343 hu a2)
   let p1:=fun hu=>k85 p0 hu
   let p2:=fun hu=>k78 a0 hu
   let p3:=nn (fun hu=>k18 p1 hu p2)
   let p4:=fun hu=>k151 p3 hu
   let p5:=fun hu=>k306 hu a2
   let p6:=nn (fun hu=>k62 hu p4 p5)
   let p7:=fun hu=>k198 hu p6
   let p8:=fun hu=>k81 a0 hu
   let p9:=nn (fun hu=>k31 p7 hu p8)
   let p10:=nn (fun hu=>k318 p9 hu p5)
   let p11:=fun hu=>k192 hu p10
   let p12:=fun hu=>k332 hu a1 p7 p5
   let p13:=fun hu=>k148 p3 hu
   let p14:=fun hu=>k308 hu p1 p5
   let p15:=nn (fun hu=>k58 hu p13 p14)
   let p16:=fun hu=>k137 hu p15
   let p17:=fun hu=>k272 hu
   let p18:=nn (fun hu=>k15 p16 p17 hu)
   let p19:=fun hu=>k135 p18 hu
   let p20:=fun hu=>k92 p0 hu
   let p21:=fun hu=>k335 hu p12 p19 p20 a2
   let p22:=nn (fun hu=>k29 p11 p21 hu)
   let p23:=fun hu=>k338 hu p22 a1
   let p24:=fun hu=>k263 hu a2
   let p25:=nn (fun hu=>k56 p23 hu p24)
   let p26:=fun hu=>k115 hu p25
   let p27:=fun hu=>k172 hu p25
   let p28:=fun hu=>k167 hu p22
   let p29:=nn (fun hu=>k22 hu p27 p28)
   let p30:=nn (fun hu=>k329 p29 p7 hu a2)
   let p31:=fun hu=>k119 hu p30
   let p32:=nn (fun hu=>k9 hu p26 p31)
   let p33:=fun hu=>k322 hu a2
   let p34:=fun hu=>k191 hu p30
   let p35:=nn (fun hu=>k27 p33 hu p34)
   let p36:=fun hu=>k187 p35 hu
   let p37:=fun hu=>k132 hu a2
   k337 p32 p19 p20 p36 p37
  have k345:c 13 = 1 → c 0 ≠ 2 → c 17 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k77 hu a0
   let p1:=fun hu=>k344 hu a2 a3
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k79 p2 hu
   let p4:=fun hu=>k306 hu a3
   let p5:=fun hu=>k332 hu a2 p3 p4
   let p6:=fun hu=>k148 a0 hu
   let p7:=fun hu=>k19 hu a0
   let p8:=fun hu=>k308 hu p7 p4
   let p9:=nn (fun hu=>k58 hu p6 p8)
   let p10:=fun hu=>k137 hu p9
   let p11:=fun hu=>k272 hu
   let p12:=nn (fun hu=>k15 p10 p11 hu)
   let p13:=fun hu=>k135 p12 hu
   let p14:=nn (fun hu=>k343 hu a3)
   let p15:=fun hu=>k92 p14 hu
   let p16:=fun hu=>k335 hu p5 p13 p15 a3
   let p17:=nn (fun hu=>k317 a0 a1 hu p16 p4)
   let p18:=fun hu=>k177 p17 hu
   let p19:=nn (fun hu=>k29 p18 p16 hu)
   let p20:=fun hu=>k338 hu p19 a2
   let p21:=fun hu=>k263 hu a3
   let p22:=nn (fun hu=>k56 p20 hu p21)
   let p23:=fun hu=>k115 hu p22
   let p24:=fun hu=>k172 hu p22
   let p25:=fun hu=>k167 hu p19
   let p26:=nn (fun hu=>k22 hu p24 p25)
   let p27:=nn (fun hu=>k329 p26 p3 hu a3)
   let p28:=fun hu=>k119 hu p27
   let p29:=nn (fun hu=>k9 hu p23 p28)
   let p30:=fun hu=>k322 hu a3
   let p31:=fun hu=>k191 hu p27
   let p32:=nn (fun hu=>k27 p30 hu p31)
   let p33:=fun hu=>k187 p32 hu
   let p34:=fun hu=>k132 hu a3
   k337 p29 p13 p15 p33 p34
  have k346:c 16 = 0 → c 20 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k171 a0 hu
   let p1:=fun hu=>k263 hu a2
   let p2:=nn (fun hu=>k56 p0 hu p1)
   let p3:=fun hu=>k115 hu p2
   let p4:=nn (fun hu=>k329 a0 a1 hu a2)
   let p5:=fun hu=>k119 hu p4
   let p6:=nn (fun hu=>k9 hu p3 p5)
   let p7:=fun hu=>k108 p6 hu
   let p8:=fun hu=>k132 hu a2
   let p9:=nn (fun hu=>k12 p7 hu p8)
   let p10:=fun hu=>k127 p9 hu
   let p11:=fun hu=>k111 p6 hu
   let p12:=fun hu=>k322 hu a2
   let p13:=fun hu=>k191 hu p4
   let p14:=nn (fun hu=>k27 p12 hu p13)
   let p15:=fun hu=>k187 p14 hu
   let p16:=nn (fun hu=>k50 p11 p15 hu)
   let p17:=fun hu=>k164 hu p16
   let p18:=nn (fun hu=>k21 hu p10 p17)
   let p19:=fun hu=>k156 p18 hu
   let p20:=fun hu=>k220 hu p16
   let p21:=fun hu=>k315 hu p20
   let p22:=nn (fun hu=>k343 hu a2)
   let p23:=fun hu=>k159 p18 hu
   let p24:=fun hu=>k306 hu a2
   let p25:=fun hu=>k311 p22 hu p23 p24
   k47 p19 p21 p25
  have k347:c 16 = 2 → c 20 ≠ 0 → c 17 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k167 a0 hu
   let p1:=fun hu=>k306 hu a3
   let p2:=nn (fun hu=>k330 hu p0 a2 a1 p1)
   let p3:=fun hu=>k192 hu p2
   let p4:=fun hu=>k176 a0 hu
   let p5:=fun hu=>k322 hu a3
   let p6:=fun hu=>k331 hu p4 p5
   let p7:=fun hu=>k332 hu a2 a1 p1
   let p8:=nn (fun hu=>k7 p6 hu p7)
   let p9:=fun hu=>k98 p8 hu
   k29 p3 p9 p0
  have k348:c 0 ≠ 2 → c 17 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k343 hu a2)
   let p1:=fun hu=>k85 p0 hu
   let p2:=fun hu=>k345 hu a0 a1 a2
   let p3:=nn (fun hu=>k18 p1 p2 hu)
   let p4:=fun hu=>k5 p0 hu
   let p5:=fun hu=>k82 p0 hu
   let p6:=fun hu=>k319 hu p5 a0
   let p7:=fun hu=>k344 hu a1 a2
   let p8:=nn (fun hu=>k3 hu p6 p7)
   let p9:=fun hu=>k79 p8 hu
   let p10:=fun hu=>k346 hu p9 a2
   let p11:=fun hu=>k347 hu p9 a1 a2
   let p12:=nn (fun hu=>k22 p10 hu p11)
   let p13:=fun hu=>k166 p12 hu
   let p14:=fun hu=>k306 hu a2
   let p15:=nn (fun hu=>k320 p3 a0 hu p4 p13 p14)
   let p16:=fun hu=>k177 p15 hu
   let p17:=fun hu=>k172 p12 hu
   let p18:=fun hu=>k263 hu a2
   let p19:=nn (fun hu=>k56 hu p17 p18)
   let p20:=fun hu=>k338 p19 hu a1
   k29 p16 p13 p20
  have k349:c 17 ≠ 1 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k348 hu a0 a1)
   let p1:=fun hu=>k73 p0 hu
   let p2:=nn (fun hu=>k25 hu a0 p1)
   let p3:=fun hu=>k180 p2 hu
   let p4:=fun hu=>k346 hu p3 a1
   let p5:=fun hu=>k347 hu p3 a0 a1
   let p6:=nn (fun hu=>k22 p4 hu p5)
   let p7:=fun hu=>k172 p6 hu
   let p8:=fun hu=>k263 hu a1
   let p9:=nn (fun hu=>k56 hu p7 p8)
   let p10:=fun hu=>k177 p2 hu
   let p11:=fun hu=>k166 p6 hu
   let p12:=nn (fun hu=>k29 p10 p11 hu)
   k338 p9 p12 a0
  have k350:c 0 ≠ 2 → c 20 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k349 hu a2)
   let p1:=nn (fun hu=>k316 p0 a1 hu a0)
   let p2:=nn (fun hu=>k343 hu a2)
   let p3:=fun hu=>k82 p2 hu
   k319 p1 p3 a0
  have k351:c 20 ≠ 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k277 hu
   let p1:=fun hu=>k274 hu
   let p2:=nn (fun hu=>k350 hu a0 a1)
   let p3:=fun hu=>k70 p2 hu
   let p4:=nn (fun hu=>k17 hu p1 p3)
   let p5:=fun hu=>k144 p4 hu
   let p6:=nn (fun hu=>k349 hu a1)
   let p7:=fun hu=>k184 p6 hu
   let p8:=nn (fun hu=>k46 p5 p7 hu)
   let p9:=fun hu=>k211 hu p8
   let p10:=nn (fun hu=>k37 hu p0 p9)
   let p11:=fun hu=>k213 p10 hu
   let p12:=fun hu=>k346 hu a0 a1
   let p13:=fun hu=>k170 hu p8
   let p14:=nn (fun hu=>k22 p12 hu p13)
   let p15:=fun hu=>k172 p14 hu
   let p16:=fun hu=>k263 hu a1
   k56 p11 p15 p16
  have k352:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k277 hu
   let p1:=fun hu=>k274 hu
   let p2:=nn (fun hu=>k343 hu a0)
   let p3:=fun hu=>k85 p2 hu
   let p4:=nn (fun hu=>k351 hu a0)
   let p5:=fun hu=>k198 p4 hu
   let p6:=fun hu=>k306 hu a0
   let p7:=nn (fun hu=>k62 p5 hu p6)
   let p8:=fun hu=>k151 hu p7
   let p9:=nn (fun hu=>k18 p3 p8 hu)
   let p10:=nn (fun hu=>k349 hu a0)
   let p11:=fun hu=>k26 hu p10
   let p12:=fun hu=>k5 p2 hu
   let p13:=fun hu=>k178 p10 hu
   let p14:=nn (fun hu=>k320 p9 hu p11 p12 p13 p6)
   let p15:=fun hu=>k70 p14 hu
   let p16:=nn (fun hu=>k17 hu p1 p15)
   let p17:=fun hu=>k144 p16 hu
   let p18:=fun hu=>k184 p10 hu
   let p19:=nn (fun hu=>k46 p17 p18 hu)
   let p20:=fun hu=>k211 hu p19
   let p21:=nn (fun hu=>k37 hu p0 p20)
   let p22:=fun hu=>k213 p21 hu
   let p23:=fun hu=>k263 hu a0
   let p24:=nn (fun hu=>k56 p22 hu p23)
   let p25:=fun hu=>k115 hu p24
   let p26:=fun hu=>k172 hu p24
   let p27:=fun hu=>k170 hu p19
   let p28:=nn (fun hu=>k22 hu p26 p27)
   let p29:=fun hu=>k174 p28 hu
   let p30:=fun hu=>k322 hu a0
   let p31:=fun hu=>k303 hu p27 p13 p30
   let p32:=nn (fun hu=>k60 p29 p31 hu)
   let p33:=fun hu=>k119 hu p32
   let p34:=nn (fun hu=>k9 hu p25 p33)
   let p35:=fun hu=>k108 p34 hu
   let p36:=fun hu=>k132 hu a0
   let p37:=nn (fun hu=>k12 p35 hu p36)
   let p38:=fun hu=>k127 p37 hu
   let p39:=fun hu=>k111 p34 hu
   let p40:=fun hu=>k191 hu p32
   let p41:=nn (fun hu=>k27 p30 hu p40)
   let p42:=fun hu=>k187 p41 hu
   let p43:=nn (fun hu=>k50 p39 p42 hu)
   let p44:=fun hu=>k164 hu p43
   let p45:=nn (fun hu=>k21 hu p38 p44)
   let p46:=fun hu=>k156 p45 hu
   let p47:=fun hu=>k220 hu p43
   let p48:=fun hu=>k315 hu p47
   let p49:=fun hu=>k159 p45 hu
   let p50:=fun hu=>k311 p2 hu p49 p6
   k47 p46 p48 p50
  have k353:c 46 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k352 hu
   k63 a0 p0 p1
  have k354:c 8 = 0 → False :=fun a0=>
   let p0:=fun hu=>k131 a0 hu
   k353 p0
  have k355:c 40 = 0 → False :=fun a0=>
   let p0:=fun hu=>k262 a0 hu
   k353 p0
  have k356:c 15 = 0 → c 33 ≠ 1 → c 2 = 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=fun hu=>k159 a0 hu
   let p2:=fun hu=>k311 a2 hu p1 a3
   k47 p0 a1 p2
  have k357:c 28 = 2 → c 41 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k272 hu
   let p1:=fun hu=>k135 hu a0
   let p2:=nn (fun hu=>k15 hu p0 p1)
   let p3:=fun hu=>k137 p2 hu
   let p4:=fun hu=>k241 a0 hu
   let p5:=nn (fun hu=>k57 a1 hu p4)
   let p6:=fun hu=>k265 p5 hu
   k58 p3 p6 a2
  have k358:c 33 ≠ 1 → c 34 ≠ 0 → c 5 = 0 → c 18 ≠ 2 → c 28 ≠ 2 → c 2 = 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k92 a5 hu
   let p1:=fun hu=>k356 hu a0 a5 a6
   let p2:=fun hu=>k310 a4 p0 hu a1
   let p3:=nn (fun hu=>k47 hu a0 p2)
   let p4:=fun hu=>k243 hu p3
   let p5:=fun hu=>k309 hu a4 a1
   let p6:=nn (fun hu=>k44 p4 p5 hu)
   let p7:=fun hu=>k248 p6 hu
   let p8:=nn (fun hu=>k49 a1 hu p7)
   let p9:=fun hu=>k160 hu p8
   let p10:=nn (fun hu=>k21 p1 p9 hu)
   let p11:=fun hu=>k128 hu p10
   let p12:=nn (fun hu=>k337 a2 a4 p0 hu p11)
   let p13:=fun hu=>k187 hu p12
   let p14:=nn (fun hu=>k27 hu p13 a3)
   let p15:=fun hu=>k139 hu p14
   let p16:=fun hu=>k273 hu
   let p17:=fun hu=>k215 hu p3
   let p18:=fun hu=>k219 hu p12
   let p19:=nn (fun hu=>k38 p17 p18 hu)
   let p20:=fun hu=>k142 hu p19
   k16 p15 p16 p20
  have k359:c 24 = 2 → c 35 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k273 hu
   let p1:=fun hu=>k142 hu a0
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k139 p2 hu
   let p4:=fun hu=>k220 a0 hu
   let p5:=nn (fun hu=>k50 a1 hu p4)
   let p6:=fun hu=>k187 hu p5
   k27 p3 p6 a2
  have k360:c 44 = 2 → c 28 ≠ 2 → c 2 = 0 → c 45 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k119 hu a0
   let p1:=nn (fun hu=>k9 hu a4 p0)
   let p2:=fun hu=>k92 a2 hu
   let p3:=fun hu=>k111 p1 hu
   let p4:=fun hu=>k191 hu a0
   let p5:=fun hu=>k359 hu p3 p4
   let p6:=fun hu=>k315 hu p5
   let p7:=nn (fun hu=>k358 p6 hu p1 p4 a1 a2 a3)
   let p8:=fun hu=>k258 p7 hu
   let p9:=fun hu=>k282 hu
   let p10:=nn (fun hu=>k55 p8 p9 hu)
   let p11:=fun hu=>k130 hu p10
   let p12:=nn (fun hu=>k337 p1 a1 p2 hu p11)
   let p13:=fun hu=>k219 hu p12
   let p14:=nn (fun hu=>k38 hu p13 p5)
   let p15:=fun hu=>k215 p14 hu
   let p16:=fun hu=>k356 hu p6 a2 a3
   let p17:=fun hu=>k354 hu
   let p18:=nn (fun hu=>k12 p17 hu p11)
   let p19:=fun hu=>k127 p18 hu
   let p20:=nn (fun hu=>k21 p16 p19 hu)
   let p21:=fun hu=>k158 p20 hu
   k47 p15 p6 p21
  have k361:c 5 = 0 → c 24 ≠ 2 → c 18 ≠ 2 → c 28 ≠ 2 → c 2 = 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k92 a4 hu
   let p1:=fun hu=>k315 hu a1
   let p2:=nn (fun hu=>k358 p1 hu a0 a2 a3 a4 a5)
   let p3:=fun hu=>k258 p2 hu
   let p4:=fun hu=>k282 hu
   let p5:=nn (fun hu=>k55 p3 p4 hu)
   let p6:=fun hu=>k130 hu p5
   let p7:=nn (fun hu=>k337 a0 a3 p0 hu p6)
   let p8:=fun hu=>k219 hu p7
   let p9:=nn (fun hu=>k38 hu p8 a1)
   let p10:=fun hu=>k215 p9 hu
   let p11:=fun hu=>k356 hu p1 a4 a5
   let p12:=fun hu=>k108 a0 hu
   let p13:=nn (fun hu=>k12 p12 hu p6)
   let p14:=fun hu=>k127 p13 hu
   let p15:=nn (fun hu=>k21 p11 p14 hu)
   let p16:=fun hu=>k158 p15 hu
   k47 p10 p1 p16
  have k362:c 2 = 0 → c 42 ≠ 2 → c 45 ≠ 2 → c 5 ≠ 1 → c 44 ≠ 0 → c 16 ≠ 2 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k92 a0 hu
   let p1:=fun hu=>k357 hu p0 a1
   let p2:=fun hu=>k360 hu p1 a0 a2 a3
   let p3:=nn (fun hu=>k60 a4 hu p2)
   let p4:=nn (fun hu=>k303 p3 a5 a6 hu)
   let p5:=fun hu=>k186 p4 hu
   let p6:=fun hu=>k28 p4 hu
   let p7:=fun hu=>k359 hu p5 p6
   let p8:=fun hu=>k361 hu p7 p6 p1 a0 a2
   let p9:=nn (fun hu=>k9 p8 a3 hu)
   let p10:=fun hu=>k113 p9 hu
   let p11:=nn (fun hu=>k50 p5 hu p10)
   let p12:=fun hu=>k219 hu p11
   let p13:=nn (fun hu=>k38 hu p12 p7)
   let p14:=fun hu=>k215 p13 hu
   let p15:=fun hu=>k315 hu p7
   let p16:=fun hu=>k356 hu p15 a0 a2
   let p17:=fun hu=>k354 hu
   let p18:=fun hu=>k110 p9 hu
   let p19:=nn (fun hu=>k12 p17 hu p18)
   let p20:=fun hu=>k127 p19 hu
   let p21:=nn (fun hu=>k21 p16 p20 hu)
   let p22:=fun hu=>k158 p21 hu
   k47 p14 p15 p22
  have k363:c 35 = 1 → c 24 ≠ 2 → c 2 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k163 hu a0
   let p1:=fun hu=>k219 hu a0
   let p2:=nn (fun hu=>k38 hu p1 a1)
   let p3:=fun hu=>k215 p2 hu
   let p4:=fun hu=>k315 hu a1
   let p5:=nn (fun hu=>k47 p3 p4 hu)
   let p6:=fun hu=>k158 hu p5
   let p7:=nn (fun hu=>k21 hu p0 p6)
   let p8:=nn (fun hu=>k307 a2 p5 hu)
   k159 p7 p8
  have k364:c 34 = 0 → c 15 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k159 hu a0
   let p2:=nn (fun hu=>k21 p1 hu a1)
   let p3:=fun hu=>k127 hu p2
   let p4:=fun hu=>k258 a0 hu
   let p5:=fun hu=>k282 hu
   let p6:=nn (fun hu=>k55 p4 p5 hu)
   let p7:=fun hu=>k130 hu p6
   k12 p0 p3 p7
  have k365:c 42 ≠ 2 → c 45 ≠ 2 → c 5 ≠ 1 → c 44 ≠ 0 → c 16 ≠ 2 → c 2 ≠ 2 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k270 hu
   let p1:=fun hu=>k362 hu a0 a1 a2 a3 a4 a6
   let p2:=nn (fun hu=>k4 p1 hu a5)
   let p3:=fun hu=>k90 p2 hu
   let p4:=nn (fun hu=>k41 p0 p3 hu)
   let p5:=fun hu=>k233 p4 hu
   let p6:=nn (fun hu=>k60 a3 hu p5)
   let p7:=nn (fun hu=>k303 p6 a4 a6 hu)
   let p8:=fun hu=>k186 p7 hu
   let p9:=fun hu=>k28 p7 hu
   let p10:=fun hu=>k359 hu p8 p9
   let p11:=fun hu=>k315 hu p10
   let p12:=fun hu=>k363 hu p10 p2
   let p13:=nn (fun hu=>k50 p8 p12 hu)
   let p14:=fun hu=>k164 hu p13
   let p15:=fun hu=>k364 hu p14
   let p16:=fun hu=>k307 p2 hu p15
   let p17:=nn (fun hu=>k47 hu p11 p16)
   let p18:=fun hu=>k243 hu p17
   let p19:=fun hu=>k156 hu p17
   let p20:=nn (fun hu=>k21 p19 hu p14)
   let p21:=fun hu=>k160 p20 hu
   let p22:=nn (fun hu=>k49 p15 p21 hu)
   let p23:=fun hu=>k248 hu p22
   let p24:=nn (fun hu=>k44 p18 hu p23)
   let p25:=fun hu=>k225 hu p24
   let p26:=fun hu=>k269 hu
   let p27:=fun hu=>k88 p2 hu
   let p28:=nn (fun hu=>k39 p26 p27 hu)
   let p29:=fun hu=>k222 p28 hu
   let p30:=nn (fun hu=>k40 hu p25 p29)
   let p31:=nn (fun hu=>k309 p24 hu p15)
   let p32:=nn (fun hu=>k357 p31 hu a0)
   k227 p30 p32
  have k366:c 45 ≠ 2 → c 5 ≠ 1 → c 19 ≠ 1 → c 44 ≠ 0 → c 16 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k270 hu
   let p1:=nn (fun hu=>k365 hu a0 a1 a3 a4 a5 a2)
   let p2:=nn (fun hu=>k308 p1 hu a0)
   let p3:=fun hu=>k85 hu p2
   let p4:=nn (fun hu=>k4 p3 hu a5)
   let p5:=fun hu=>k90 p4 hu
   let p6:=nn (fun hu=>k41 p0 p5 hu)
   let p7:=fun hu=>k233 p6 hu
   let p8:=nn (fun hu=>k60 a3 hu p7)
   let p9:=nn (fun hu=>k303 p8 a4 a2 hu)
   let p10:=fun hu=>k186 p9 hu
   let p11:=fun hu=>k28 p9 hu
   let p12:=fun hu=>k359 hu p10 p11
   let p13:=fun hu=>k363 hu p12 p4
   let p14:=nn (fun hu=>k50 p10 p13 hu)
   let p15:=fun hu=>k164 hu p14
   let p16:=fun hu=>k364 hu p15
   let p17:=fun hu=>k315 hu p12
   let p18:=fun hu=>k271 hu
   let p19:=fun hu=>k93 p4 hu
   let p20:=fun hu=>k266 hu p1
   let p21:=nn (fun hu=>k57 hu p19 p20)
   let p22:=fun hu=>k227 hu p21
   let p23:=fun hu=>k269 hu
   let p24:=fun hu=>k88 p4 hu
   let p25:=nn (fun hu=>k39 p23 p24 hu)
   let p26:=fun hu=>k222 p25 hu
   let p27:=nn (fun hu=>k40 p22 hu p26)
   let p28:=fun hu=>k230 p27 hu
   let p29:=nn (fun hu=>k59 p18 p28 hu)
   let p30:=fun hu=>k255 hu p29
   let p31:=nn (fun hu=>k47 hu p17 p30)
   let p32:=fun hu=>k156 hu p31
   let p33:=nn (fun hu=>k21 p32 hu p15)
   let p34:=fun hu=>k160 p33 hu
   let p35:=fun hu=>k243 hu p31
   let p36:=fun hu=>k225 p27 hu
   let p37:=nn (fun hu=>k44 p35 p36 hu)
   let p38:=fun hu=>k248 p37 hu
   k49 p16 p34 p38
  have k367:c 45 = 2 → c 16 = 0 → c 16 ≠ 2 → c 2 ≠ 2 → c 19 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k174 a1 hu
   let p1:=fun hu=>k290 a1 hu a0
   let p2:=nn (fun hu=>k60 p0 hu p1)
   let p3:=nn (fun hu=>k303 p2 a2 a4 hu)
   let p4:=fun hu=>k186 p3 hu
   let p5:=fun hu=>k28 p3 hu
   let p6:=fun hu=>k359 hu p4 p5
   let p7:=fun hu=>k315 hu p6
   let p8:=fun hu=>k152 hu a0
   let p9:=nn (fun hu=>k18 hu a5 p8)
   let p10:=fun hu=>k85 hu p9
   let p11:=nn (fun hu=>k4 p10 hu a3)
   let p12:=fun hu=>k363 hu p6 p11
   let p13:=nn (fun hu=>k50 p4 p12 hu)
   let p14:=fun hu=>k164 hu p13
   let p15:=fun hu=>k364 hu p14
   let p16:=fun hu=>k307 p11 hu p15
   let p17:=nn (fun hu=>k47 hu p7 p16)
   let p18:=fun hu=>k243 hu p17
   let p19:=fun hu=>k156 hu p17
   let p20:=nn (fun hu=>k21 p19 hu p14)
   let p21:=fun hu=>k160 p20 hu
   let p22:=nn (fun hu=>k49 p15 p21 hu)
   let p23:=fun hu=>k248 hu p22
   let p24:=nn (fun hu=>k44 p18 hu p23)
   let p25:=fun hu=>k225 hu p24
   let p26:=fun hu=>k269 hu
   let p27:=fun hu=>k88 p11 hu
   let p28:=nn (fun hu=>k39 p26 p27 hu)
   let p29:=fun hu=>k222 p28 hu
   let p30:=nn (fun hu=>k40 hu p25 p29)
   let p31:=fun hu=>k227 p30 hu
   let p32:=fun hu=>k93 p11 hu
   let p33:=nn (fun hu=>k309 p24 hu p15)
   let p34:=fun hu=>k241 p33 hu
   k57 p31 p32 p34
  have k368:c 15 = 1 → c 30 ≠ 1 → c 33 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=nn (fun hu=>k47 hu p0 a2)
   let p2:=fun hu=>k243 hu p1
   let p3:=fun hu=>k160 a0 hu
   let p4:=nn (fun hu=>k49 a3 p3 hu)
   let p5:=fun hu=>k248 hu p4
   k44 p2 a1 p5
  have k369:c 45 ≠ 2 → c 44 ≠ 0 → c 19 ≠ 1 → c 2 ≠ 2 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k270 hu
   let p1:=nn (fun hu=>k366 a0 hu a2 a1 a4 a3)
   let p2:=fun hu=>k118 p1 hu
   let p3:=nn (fun hu=>k60 a1 p2 hu)
   let p4:=fun hu=>k233 hu p3
   let p5:=nn (fun hu=>k41 p0 hu p4)
   let p6:=fun hu=>k90 hu p5
   let p7:=nn (fun hu=>k4 hu p6 a3)
   let p8:=fun hu=>k92 p7 hu
   let p9:=fun hu=>k85 p7 hu
   let p10:=fun hu=>k308 hu p9 a0
   let p11:=fun hu=>k357 hu p8 p10
   let p12:=fun hu=>k354 hu
   let p13:=fun hu=>k109 p1 hu
   let p14:=nn (fun hu=>k12 p12 p13 hu)
   let p15:=fun hu=>k128 p14 hu
   let p16:=fun hu=>k364 hu p15
   let p17:=fun hu=>k309 hu p11 p16
   let p18:=fun hu=>k311 p7 hu p16 a0
   let p19:=fun hu=>k368 hu p17 p18 p16
   let p20:=nn (fun hu=>k21 hu p19 p15)
   let p21:=nn (fun hu=>k356 p20 hu p7 a0)
   let p22:=fun hu=>k162 p20 hu
   let p23:=fun hu=>k191 hu p3
   let p24:=fun hu=>k359 hu p22 p23
   k315 p21 p24
  have k370:c 16 = 0 → c 16 ≠ 2 → c 2 ≠ 2 → c 19 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k367 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k174 a0 hu
   k369 p0 p1 a3 a2 a1
  have k371:c 15 = 0 → c 33 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=nn (fun hu=>k47 p0 hu a1)
   let p2:=fun hu=>k162 a0 hu
   let p3:=nn (fun hu=>k50 p2 a2 hu)
   let p4:=fun hu=>k220 hu p3
   k315 p1 p4
  have k372:c 2 = 0 → c 28 = 2 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k92 a0 hu
   let p1:=fun hu=>k85 a0 hu
   let p2:=fun hu=>k308 hu p1 a2
   k357 a1 p0 p2
  have k373:c 30 = 1 → c 34 ≠ 0 → c 45 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k309 a0 hu a1)
   let p1:=fun hu=>k372 hu p0 a2
   let p2:=nn (fun hu=>k4 p1 hu a3)
   let p3:=fun hu=>k93 p2 hu
   let p4:=fun hu=>k241 p0 hu
   let p5:=nn (fun hu=>k57 hu p3 p4)
   let p6:=fun hu=>k227 hu p5
   let p7:=fun hu=>k225 hu a0
   let p8:=fun hu=>k269 hu
   let p9:=fun hu=>k88 p2 hu
   let p10:=nn (fun hu=>k39 p8 p9 hu)
   let p11:=fun hu=>k222 p10 hu
   k40 p6 p7 p11
  have k374:c 33 ≠ 2 → c 30 ≠ 1 → c 15 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k371 hu a0 a3
   let p1:=fun hu=>k364 hu a2
   let p2:=fun hu=>k368 hu a1 a0 p1
   k21 p0 p2 a2
  have k375:c 45 ≠ 2 → c 5 ≠ 2 → c 16 ≠ 2 → c 2 ≠ 2 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k354 hu
   let p1:=nn (fun hu=>k369 a0 hu a4 a3 a2)
   let p2:=fun hu=>k117 hu p1
   let p3:=nn (fun hu=>k9 p2 hu a1)
   let p4:=fun hu=>k109 p3 hu
   let p5:=nn (fun hu=>k12 p0 p4 hu)
   let p6:=fun hu=>k128 p5 hu
   let p7:=fun hu=>k364 hu p6
   let p8:=fun hu=>k373 hu p7 a0 a3
   let p9:=fun hu=>k112 p3 hu
   let p10:=nn (fun hu=>k374 hu p8 p6 p9)
   let p11:=fun hu=>k311 hu p10 p7 a0
   let p12:=fun hu=>k307 hu p10 p7
   k4 p11 p12 a3
  have k376:c 16 ≠ 2 → c 13 ≠ 1 → c 2 ≠ 2 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k370 hu a0 a2 a3 a1
   let p2:=nn (fun hu=>k22 p1 hu a0)
   let p3:=fun hu=>k172 p2 hu
   let p4:=nn (fun hu=>k56 p0 p3 hu)
   let p5:=fun hu=>k116 hu p4
   let p6:=nn (fun hu=>k375 hu p5 a0 a2 a3)
   let p7:=fun hu=>k152 hu p6
   let p8:=nn (fun hu=>k18 hu a1 p7)
   let p9:=fun hu=>k85 hu p8
   let p10:=nn (fun hu=>k4 p9 hu a2)
   let p11:=fun hu=>k354 hu
   let p12:=fun hu=>k175 p2 hu
   let p13:=fun hu=>k270 hu
   let p14:=fun hu=>k90 p10 hu
   let p15:=nn (fun hu=>k41 p13 p14 hu)
   let p16:=fun hu=>k233 p15 hu
   let p17:=nn (fun hu=>k60 hu p12 p16)
   let p18:=fun hu=>k117 hu p17
   let p19:=nn (fun hu=>k9 p18 hu p5)
   let p20:=fun hu=>k109 p19 hu
   let p21:=nn (fun hu=>k12 p11 p20 hu)
   let p22:=fun hu=>k128 p21 hu
   let p23:=fun hu=>k364 hu p22
   let p24:=fun hu=>k307 p10 hu p23
   let p25:=fun hu=>k112 p19 hu
   let p26:=nn (fun hu=>k374 p24 hu p22 p25)
   let p27:=fun hu=>k225 hu p26
   let p28:=fun hu=>k269 hu
   let p29:=fun hu=>k88 p10 hu
   let p30:=nn (fun hu=>k39 p28 p29 hu)
   let p31:=fun hu=>k222 p30 hu
   let p32:=nn (fun hu=>k40 hu p27 p31)
   let p33:=fun hu=>k227 p32 hu
   let p34:=fun hu=>k93 p10 hu
   let p35:=nn (fun hu=>k309 p26 hu p23)
   let p36:=fun hu=>k241 p35 hu
   k57 p33 p34 p36
  have k377:c 0 = 2 → c 20 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k274 hu
   let p1:=fun hu=>k70 a0 hu
   let p2:=nn (fun hu=>k17 hu p0 p1)
   let p3:=fun hu=>k144 p2 hu
   let p4:=fun hu=>k180 hu a1
   let p5:=fun hu=>k73 a0 hu
   let p6:=nn (fun hu=>k25 p4 hu p5)
   let p7:=fun hu=>k184 p6 hu
   let p8:=nn (fun hu=>k46 p3 p7 hu)
   let p9:=fun hu=>k170 hu p8
   let p10:=fun hu=>k79 hu a1
   let p11:=fun hu=>k66 a0 hu
   let p12:=nn (fun hu=>k3 p10 hu p11)
   let p13:=fun hu=>k77 p12 hu
   let p14:=fun hu=>k268 hu
   let p15:=fun hu=>k68 a0 hu
   let p16:=nn (fun hu=>k11 hu p14 p15)
   let p17:=fun hu=>k120 p16 hu
   let p18:=fun hu=>k74 p12 hu
   let p19:=nn (fun hu=>k13 p17 p18 hu)
   let p20:=fun hu=>k84 hu p19
   let p21:=fun hu=>k178 p6 hu
   k376 p9 p13 p20 p21
  have k378:c 31 = 2 → c 20 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k274 hu
   let p1:=fun hu=>k145 hu a0
   let p2:=nn (fun hu=>k17 hu p0 p1)
   let p3:=fun hu=>k69 hu p2
   let p4:=fun hu=>k180 hu a1
   let p5:=fun hu=>k185 hu a0
   let p6:=nn (fun hu=>k25 p4 hu p5)
   let p7:=fun hu=>k72 hu p6
   let p8:=fun hu=>k377 hu a1
   k2 p3 p7 p8
  have k379:c 31 = 0 → c 16 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k168 hu a0
   let p2:=nn (fun hu=>k22 p1 hu a1)
   let p3:=fun hu=>k172 p2 hu
   let p4:=fun hu=>k210 hu a0
   let p5:=fun hu=>k277 hu
   let p6:=nn (fun hu=>k37 p4 p5 hu)
   let p7:=fun hu=>k214 p6 hu
   k56 p0 p3 p7
  have k380:c 15 = 1 → c 35 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=nn (fun hu=>k50 hu p0 a1)
   let p2:=fun hu=>k111 hu p1
   let p3:=fun hu=>k354 hu
   let p4:=fun hu=>k127 hu a0
   let p5:=nn (fun hu=>k12 p3 p4 hu)
   let p6:=fun hu=>k110 hu p5
   k9 p2 a2 p6
  have k381:c 30 = 1 → c 34 ≠ 0 → c 15 ≠ 1 → c 18 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 a0 hu
   let p1:=nn (fun hu=>k49 a1 p0 hu)
   let p2:=fun hu=>k161 hu p1
   let p3:=nn (fun hu=>k21 hu a2 p2)
   let p4:=fun hu=>k162 p3 hu
   let p5:=nn (fun hu=>k305 a3 hu p4)
   let p6:=fun hu=>k156 p3 hu
   let p7:=fun hu=>k244 a0 hu
   let p8:=nn (fun hu=>k47 p6 p7 hu)
   k217 p5 p8
  have k382:c 33 = 2 → c 15 ≠ 1 → c 18 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k158 hu a0
   let p1:=nn (fun hu=>k21 hu a1 p0)
   let p2:=fun hu=>k217 hu a0
   let p3:=nn (fun hu=>k305 a2 p2 hu)
   k162 p1 p3
  have k383:c 13 = 1 → c 28 ≠ 2 → c 41 ≠ 0 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k86 hu a0
   let p1:=fun hu=>k151 a0 hu
   let p2:=nn (fun hu=>k62 a3 p1 hu)
   let p3:=fun hu=>k286 hu p0 p2
   let p4:=nn (fun hu=>k57 a2 hu p3)
   let p5:=fun hu=>k276 hu
   let p6:=fun hu=>k209 hu p2
   let p7:=nn (fun hu=>k36 hu p5 p6)
   let p8:=fun hu=>k206 p7 hu
   k293 p4 a1 p8
  have k384:c 2 = 1 → c 9 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k83 a0 hu
   let p1:=nn (fun hu=>k13 hu p0 a1)
   let p2:=fun hu=>k133 p1 hu
   let p3:=fun hu=>k278 hu
   let p4:=fun hu=>k269 hu
   let p5:=fun hu=>k88 a0 hu
   let p6:=nn (fun hu=>k39 p4 p5 hu)
   let p7:=fun hu=>k223 p6 hu
   k43 p2 p3 p7
  have k385:c 2 = 0 → c 16 ≠ 2 → c 20 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k271 hu
   let p1:=fun hu=>k281 hu
   let p2:=fun hu=>k85 a0 hu
   let p3:=fun hu=>k79 hu a2
   let p4:=fun hu=>k82 a0 hu
   let p5:=fun hu=>k377 hu a2
   let p6:=fun hu=>k319 hu p4 p5
   let p7:=nn (fun hu=>k3 p3 p6 hu)
   let p8:=fun hu=>k78 p7 hu
   let p9:=nn (fun hu=>k18 p2 hu p8)
   let p10:=fun hu=>k92 a0 hu
   let p11:=fun hu=>k198 a2 hu
   let p12:=nn (fun hu=>k383 p9 hu p10 p11)
   let p13:=fun hu=>k238 p12 hu
   let p14:=nn (fun hu=>k54 hu p1 p13)
   let p15:=fun hu=>k256 hu p14
   let p16:=fun hu=>k379 hu a1
   let p17:=fun hu=>k378 hu a2
   let p18:=nn (fun hu=>k46 p16 hu p17)
   let p19:=fun hu=>k169 hu p18
   let p20:=fun hu=>k5 a0 hu
   let p21:=fun hu=>k33 a2 hu
   let p22:=fun hu=>k32 a2 hu
   let p23:=nn (fun hu=>k22 hu p19 a1)
   let p24:=fun hu=>k75 p7 hu
   let p25:=nn (fun hu=>k312 p21 p22 hu p23 p24)
   let p26:=fun hu=>k165 p23 hu
   let p27:=nn (fun hu=>k289 p25 p26 hu)
   let p28:=fun hu=>k104 p27 hu
   let p29:=fun hu=>k195 a2 hu
   let p30:=fun hu=>k298 hu p19 p20 p28 p29 p21 p8
   let p31:=fun hu=>k174 p23 hu
   let p32:=nn (fun hu=>k60 p31 hu p28)
   let p33:=fun hu=>k190 hu p32
   let p34:=nn (fun hu=>k27 p30 p33 hu)
   let p35:=fun hu=>k188 p34 hu
   let p36:=fun hu=>k118 hu p32
   let p37:=fun hu=>k380 hu p35 p36
   let p38:=fun hu=>k381 hu p15 p37 p34
   let p39:=fun hu=>k236 p12 hu
   let p40:=nn (fun hu=>k44 hu p38 p39)
   let p41:=fun hu=>k243 p40 hu
   let p42:=fun hu=>k382 hu p37 p34
   let p43:=nn (fun hu=>k47 p41 hu p42)
   let p44:=fun hu=>k254 p43 hu
   let p45:=fun hu=>k224 hu p40
   let p46:=fun hu=>k241 p12 hu
   let p47:=nn (fun hu=>k57 p10 hu p46)
   let p48:=fun hu=>k228 hu p47
   let p49:=nn (fun hu=>k40 p45 p48 hu)
   let p50:=fun hu=>k231 p49 hu
   k59 p0 p44 p50
  have k386:c 9 = 2 → c 20 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k79 hu a1
   let p1:=fun hu=>k75 hu a0
   let p2:=nn (fun hu=>k3 p0 hu p1)
   let p3:=fun hu=>k14 hu a0
   let p4:=fun hu=>k377 hu a1
   k319 p2 p3 p4
  have k387:c 18 = 2 → c 15 ≠ 1 → c 33 ≠ 1 → c 28 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k382 hu a1 a0
   let p1:=nn (fun hu=>k47 hu a2 p0)
   let p2:=fun hu=>k243 hu p1
   let p3:=fun hu=>k281 hu
   let p4:=fun hu=>k238 a3 hu
   let p5:=nn (fun hu=>k54 hu p3 p4)
   let p6:=fun hu=>k256 hu p5
   let p7:=fun hu=>k381 hu p6 a1 a0
   let p8:=fun hu=>k236 a3 hu
   k44 p2 p7 p8
  have k388:c 15 ≠ 1 → c 33 ≠ 1 → c 28 = 2 → c 18 ≠ 0 → c 5 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k387 hu a0 a1 a2
   let p1:=nn (fun hu=>k27 a3 hu p0)
   let p2:=nn (fun hu=>k299 p1 a4 hu a5)
   let p3:=fun hu=>k162 hu p2
   let p4:=nn (fun hu=>k21 p3 a0 hu)
   let p5:=nn (fun hu=>k291 a2 hu p3 a1)
   k161 p4 p5
  have k389:c 35 = 2 → c 18 ≠ 0 → c 5 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k51 hu a0
   let p1:=fun hu=>k299 hu a2 p0 a3
   let p2:=fun hu=>k188 hu a0
   k27 a1 p1 p2
  have k390:c 2 = 0 → c 20 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k385 a0 hu a1)
   let p1:=fun hu=>k24 hu p0
   let p2:=fun hu=>k5 a0 hu
   let p3:=fun hu=>k176 p0 hu
   let p4:=fun hu=>k195 a1 hu
   let p5:=fun hu=>k33 a1 hu
   let p6:=fun hu=>k79 hu a1
   let p7:=fun hu=>k82 a0 hu
   let p8:=fun hu=>k386 hu a1
   let p9:=nn (fun hu=>k13 p7 hu p8)
   let p10:=fun hu=>k74 hu p9
   let p11:=nn (fun hu=>k3 p6 p10 hu)
   let p12:=fun hu=>k78 p11 hu
   let p13:=fun hu=>k298 hu p1 p2 p3 p4 p5 p12
   let p14:=fun hu=>k355 hu
   let p15:=fun hu=>k173 p0 hu
   let p16:=nn (fun hu=>k56 p14 hu p15)
   let p17:=fun hu=>k115 hu p16
   let p18:=fun hu=>k389 hu p13 p17 p3
   let p19:=fun hu=>k380 hu p18 p17
   let p20:=fun hu=>k85 a0 hu
   let p21:=nn (fun hu=>k18 p20 hu p12)
   let p22:=fun hu=>k92 a0 hu
   let p23:=fun hu=>k198 a1 hu
   let p24:=nn (fun hu=>k383 p21 hu p22 p23)
   let p25:=nn (fun hu=>k388 p19 hu p24 p13 p17 p3)
   let p26:=fun hu=>k244 hu p25
   let p27:=fun hu=>k236 p24 hu
   let p28:=nn (fun hu=>k44 hu p26 p27)
   let p29:=fun hu=>k224 hu p28
   let p30:=fun hu=>k241 p24 hu
   let p31:=nn (fun hu=>k57 p22 hu p30)
   let p32:=fun hu=>k228 hu p31
   let p33:=fun hu=>k271 hu
   let p34:=fun hu=>k254 p25 hu
   let p35:=nn (fun hu=>k59 p33 p34 hu)
   let p36:=fun hu=>k231 hu p35
   k40 p29 p32 p36
  have k391:c 45 = 2 → c 16 = 2 → c 15 ≠ 1 → c 20 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k24 hu a1
   let p1:=fun hu=>k386 hu a3
   let p2:=fun hu=>k384 hu p1
   let p3:=fun hu=>k176 a1 hu
   let p4:=fun hu=>k195 a3 hu
   let p5:=fun hu=>k33 a3 hu
   let p6:=fun hu=>k152 hu a0
   let p7:=fun hu=>k298 hu p0 p2 p3 p4 p5 p6
   let p8:=fun hu=>k271 hu
   let p9:=fun hu=>k390 hu a3
   let p10:=nn (fun hu=>k4 p9 p2 hu)
   let p11:=fun hu=>k94 p10 hu
   let p12:=fun hu=>k276 hu
   let p13:=fun hu=>k209 hu a0
   let p14:=nn (fun hu=>k36 hu p12 p13)
   let p15:=fun hu=>k206 p14 hu
   let p16:=fun hu=>k270 hu
   let p17:=fun hu=>k91 p10 hu
   let p18:=nn (fun hu=>k41 p16 hu p17)
   let p19:=fun hu=>k232 p18 hu
   let p20:=nn (fun hu=>k60 hu p19 p3)
   let p21:=fun hu=>k117 hu p20
   let p22:=fun hu=>k355 hu
   let p23:=fun hu=>k173 a1 hu
   let p24:=nn (fun hu=>k56 p22 hu p23)
   let p25:=fun hu=>k115 hu p24
   let p26:=nn (fun hu=>k9 p21 p25 hu)
   let p27:=fun hu=>k110 p26 hu
   let p28:=fun hu=>k287 hu p11 p2 p15 p27
   let p29:=nn (fun hu=>k59 p8 hu p28)
   let p30:=fun hu=>k254 hu p29
   let p31:=fun hu=>k326 hu p30 p10 p15 p27
   let p32:=nn (fun hu=>k47 p31 p30 hu)
   let p33:=fun hu=>k382 p32 a2 hu
   let p34:=nn (fun hu=>k27 p7 hu p33)
   let p35:=nn (fun hu=>k323 hu p32 p30 p11 p15 p27)
   let p36:=fun hu=>k162 p35 hu
   k299 p34 p25 p36 p3
  have k392:c 16 = 2 → c 15 ≠ 1 → c 20 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k24 hu a0
   let p1:=fun hu=>k386 hu a2
   let p2:=fun hu=>k384 hu p1
   let p3:=fun hu=>k176 a0 hu
   let p4:=fun hu=>k195 a2 hu
   let p5:=fun hu=>k33 a2 hu
   let p6:=fun hu=>k390 hu a2
   let p7:=nn (fun hu=>k4 p6 p2 hu)
   let p8:=fun hu=>k87 p7 hu
   let p9:=fun hu=>k298 hu p0 p2 p3 p4 p5 p8
   let p10:=fun hu=>k271 hu
   let p11:=fun hu=>k94 p7 hu
   let p12:=fun hu=>k198 a2 hu
   let p13:=fun hu=>k391 hu a0 a1 a2
   let p14:=nn (fun hu=>k62 p12 hu p13)
   let p15:=fun hu=>k151 hu p14
   let p16:=nn (fun hu=>k18 hu p15 p8)
   let p17:=fun hu=>k147 p16 hu
   let p18:=fun hu=>k270 hu
   let p19:=fun hu=>k91 p7 hu
   let p20:=nn (fun hu=>k41 p18 hu p19)
   let p21:=fun hu=>k232 p20 hu
   let p22:=nn (fun hu=>k60 hu p21 p3)
   let p23:=fun hu=>k117 hu p22
   let p24:=fun hu=>k355 hu
   let p25:=fun hu=>k173 a0 hu
   let p26:=nn (fun hu=>k56 p24 hu p25)
   let p27:=fun hu=>k115 hu p26
   let p28:=nn (fun hu=>k9 p23 p27 hu)
   let p29:=fun hu=>k110 p28 hu
   let p30:=fun hu=>k287 hu p11 p2 p17 p29
   let p31:=nn (fun hu=>k59 p10 hu p30)
   let p32:=fun hu=>k254 hu p31
   let p33:=fun hu=>k326 hu p32 p7 p17 p29
   let p34:=nn (fun hu=>k47 p33 p32 hu)
   let p35:=fun hu=>k382 p34 a1 hu
   let p36:=nn (fun hu=>k27 p9 hu p35)
   let p37:=nn (fun hu=>k323 hu p34 p32 p11 p17 p29)
   let p38:=fun hu=>k162 p37 hu
   k299 p36 p27 p38 p3
  have k393:c 16 = 0 → c 20 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=fun hu=>k270 hu
   let p2:=fun hu=>k390 hu a1
   let p3:=fun hu=>k386 hu a1
   let p4:=fun hu=>k384 hu p3
   let p5:=nn (fun hu=>k4 p2 p4 hu)
   let p6:=fun hu=>k91 p5 hu
   let p7:=nn (fun hu=>k41 p1 hu p6)
   let p8:=fun hu=>k232 p7 hu
   let p9:=fun hu=>k33 a1 hu
   let p10:=fun hu=>k32 a1 hu
   let p11:=nn (fun hu=>k312 p9 p10 hu a0 p3)
   let p12:=fun hu=>k165 a0 hu
   let p13:=nn (fun hu=>k289 p11 p12 hu)
   let p14:=fun hu=>k104 p13 hu
   k60 p0 p8 p14
  have k394:c 16 ≠ 2 → c 20 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k393 hu a1
   let p1:=nn (fun hu=>k22 p0 hu a0)
   let p2:=fun hu=>k379 hu a0
   let p3:=fun hu=>k378 hu a1
   let p4:=nn (fun hu=>k46 p2 hu p3)
   k169 p1 p4
  have k395:c 20 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k394 hu a0)
   let p1:=nn (fun hu=>k392 p0 hu a0)
   let p2:=fun hu=>k355 hu
   let p3:=fun hu=>k173 p0 hu
   let p4:=nn (fun hu=>k56 p2 hu p3)
   let p5:=fun hu=>k115 hu p4
   let p6:=nn (fun hu=>k380 p1 hu p5)
   let p7:=fun hu=>k24 hu p0
   let p8:=fun hu=>k386 hu a0
   let p9:=fun hu=>k384 hu p8
   let p10:=fun hu=>k176 p0 hu
   let p11:=fun hu=>k195 a0 hu
   let p12:=fun hu=>k33 a0 hu
   let p13:=fun hu=>k390 hu a0
   let p14:=nn (fun hu=>k4 p13 p9 hu)
   let p15:=fun hu=>k87 p14 hu
   let p16:=fun hu=>k298 hu p7 p9 p10 p11 p12 p15
   k389 p6 p16 p5 p10
  have k396:c 45 = 2 → c 2 ≠ 1 → c 44 = 0 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k189 hu a2
   let p1:=fun hu=>k271 hu
   let p2:=fun hu=>k286 hu a1 a0
   let p3:=fun hu=>k276 hu
   let p4:=fun hu=>k209 hu a0
   let p5:=nn (fun hu=>k36 hu p3 p4)
   let p6:=fun hu=>k206 p5 hu
   let p7:=fun hu=>k117 hu a2
   let p8:=fun hu=>k355 hu
   let p9:=fun hu=>k173 a3 hu
   let p10:=nn (fun hu=>k56 p8 hu p9)
   let p11:=fun hu=>k115 hu p10
   let p12:=nn (fun hu=>k9 p7 p11 hu)
   let p13:=fun hu=>k110 p12 hu
   let p14:=fun hu=>k287 hu p2 a1 p6 p13
   let p15:=nn (fun hu=>k59 p1 hu p14)
   let p16:=fun hu=>k254 hu p15
   let p17:=fun hu=>k61 a2 hu
   let p18:=fun hu=>k389 hu p0 p11 p17
   let p19:=fun hu=>k380 hu p18 p11
   let p20:=fun hu=>k388 p19 p16 hu p0 p11 p17
   let p21:=fun hu=>k293 hu p20 p6
   let p22:=nn (fun hu=>k57 hu p21 p2)
   let p23:=fun hu=>k92 hu p22
   let p24:=nn (fun hu=>k4 p23 a1 hu)
   let p25:=fun hu=>k326 hu p16 p24 p6 p13
   let p26:=nn (fun hu=>k47 p25 p16 hu)
   let p27:=fun hu=>k382 p26 p19 hu
   let p28:=nn (fun hu=>k27 p0 hu p27)
   let p29:=nn (fun hu=>k323 hu p26 p16 p2 p6 p13)
   let p30:=fun hu=>k162 p29 hu
   k299 p28 p11 p30 p17
  have k397:c 45 ≠ 2 → c 3 ≠ 0 → c 17 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k395 hu
   let p1:=nn (fun hu=>k330 hu a3 a2 p0 a0)
   let p2:=fun hu=>k192 hu p1
   let p3:=fun hu=>k332 hu a2 p0 a0
   let p4:=nn (fun hu=>k7 a1 hu p3)
   let p5:=fun hu=>k98 p4 hu
   k29 p2 p5 a3
  have k398:c 44 = 0 → c 1 ≠ 1 → c 17 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k102 hu a0
   let p1:=fun hu=>k167 a3 hu
   let p2:=nn (fun hu=>k397 hu p0 a2 p1)
   let p3:=nn (fun hu=>k396 p2 hu a0 a3)
   let p4:=fun hu=>k86 p3 hu
   let p5:=fun hu=>k152 hu p2
   let p6:=nn (fun hu=>k18 hu p4 p5)
   let p7:=fun hu=>k76 hu p6
   let p8:=nn (fun hu=>k384 p3 hu)
   let p9:=fun hu=>k75 hu p8
   k3 p7 a1 p9
  have k399:c 2 = 1 → c 1 ≠ 1 → c 17 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k384 a0 hu)
   let p1:=fun hu=>k75 hu p0
   let p2:=nn (fun hu=>k3 hu a1 p1)
   let p3:=fun hu=>k76 p2 hu
   let p4:=fun hu=>k86 a0 hu
   let p5:=nn (fun hu=>k18 p3 p4 hu)
   let p6:=fun hu=>k152 p5 hu
   let p7:=fun hu=>k167 a3 hu
   let p8:=nn (fun hu=>k397 p6 hu a2 p7)
   let p9:=fun hu=>k176 a3 hu
   let p10:=nn (fun hu=>k331 p8 p9 hu)
   let p11:=fun hu=>k186 p10 hu
   let p12:=fun hu=>k28 p10 hu
   let p13:=fun hu=>k359 hu p11 p12
   let p14:=fun hu=>k363 hu p13 a0
   let p15:=nn (fun hu=>k50 p11 p14 hu)
   let p16:=fun hu=>k164 hu p15
   let p17:=fun hu=>k364 hu p16
   let p18:=fun hu=>k6 a0 hu
   let p19:=fun hu=>k373 hu p17 p6 p18
   let p20:=nn (fun hu=>k374 hu p19 p16 p14)
   k307 a0 p20 p17
  have k400:c 45 ≠ 2 → c 2 = 0 → c 17 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k167 a3 hu
   let p1:=nn (fun hu=>k397 a0 hu a2 p0)
   let p2:=fun hu=>k176 a3 hu
   let p3:=nn (fun hu=>k331 p1 p2 hu)
   let p4:=fun hu=>k186 p3 hu
   let p5:=fun hu=>k28 p3 hu
   let p6:=fun hu=>k359 hu p4 p5
   let p7:=fun hu=>k92 a1 hu
   let p8:=fun hu=>k85 a1 hu
   let p9:=fun hu=>k308 hu p8 a0
   let p10:=fun hu=>k357 hu p7 p9
   let p11:=fun hu=>k361 hu p6 p5 p10 a1 a0
   let p12:=fun hu=>k355 hu
   let p13:=fun hu=>k173 a3 hu
   let p14:=nn (fun hu=>k56 p12 hu p13)
   let p15:=fun hu=>k115 hu p14
   let p16:=nn (fun hu=>k9 p11 p15 hu)
   let p17:=fun hu=>k113 p16 hu
   let p18:=nn (fun hu=>k50 p4 hu p17)
   let p19:=fun hu=>k219 hu p18
   let p20:=nn (fun hu=>k38 hu p19 p6)
   let p21:=fun hu=>k315 hu p6
   let p22:=fun hu=>k356 hu p21 a1 a0
   let p23:=fun hu=>k380 hu p17 p15
   let p24:=nn (fun hu=>k21 p22 p23 hu)
   let p25:=fun hu=>k158 p24 hu
   let p26:=nn (fun hu=>k47 hu p21 p25)
   k215 p20 p26
  have k401:c 20 ≠ 2 → c 17 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k24 hu a2
   let p1:=fun hu=>k395 hu
   let p2:=nn (fun hu=>k31 p1 hu a0)
   let p3:=fun hu=>k80 hu p2
   let p4:=fun hu=>k399 hu p3 a1 a2
   let p5:=fun hu=>k176 a2 hu
   let p6:=fun hu=>k280 hu
   let p7:=fun hu=>k270 hu
   let p8:=fun hu=>k398 hu p3 a1 a2
   let p9:=nn (fun hu=>k60 p8 hu p5)
   let p10:=fun hu=>k232 hu p9
   let p11:=nn (fun hu=>k41 p7 p10 hu)
   let p12:=fun hu=>k91 hu p11
   let p13:=nn (fun hu=>k4 hu p4 p12)
   let p14:=nn (fun hu=>k400 hu p13 a1 a2)
   let p15:=fun hu=>k261 hu p14
   let p16:=nn (fun hu=>k53 hu p6 p15)
   let p17:=fun hu=>k203 hu p16
   let p18:=fun hu=>k152 hu p14
   let p19:=fun hu=>k298 hu p0 p4 p5 p17 a0 p18
   let p20:=fun hu=>k190 hu p9
   let p21:=nn (fun hu=>k27 p19 p20 hu)
   let p22:=fun hu=>k355 hu
   let p23:=fun hu=>k173 a2 hu
   let p24:=nn (fun hu=>k56 p22 hu p23)
   let p25:=fun hu=>k115 hu p24
   let p26:=fun hu=>k389 hu p19 p25 p5
   let p27:=fun hu=>k380 hu p26 p25
   let p28:=fun hu=>k92 p13 hu
   let p29:=fun hu=>k286 hu p4 p14
   let p30:=nn (fun hu=>k57 p28 hu p29)
   let p31:=fun hu=>k276 hu
   let p32:=fun hu=>k209 hu p14
   let p33:=nn (fun hu=>k36 hu p31 p32)
   let p34:=fun hu=>k206 p33 hu
   let p35:=nn (fun hu=>k293 p30 hu p34)
   let p36:=nn (fun hu=>k387 p21 p27 hu p35)
   let p37:=fun hu=>k244 hu p36
   let p38:=fun hu=>k236 p35 hu
   let p39:=nn (fun hu=>k44 hu p37 p38)
   let p40:=fun hu=>k224 hu p39
   let p41:=fun hu=>k228 hu p30
   let p42:=fun hu=>k271 hu
   let p43:=fun hu=>k254 p36 hu
   let p44:=nn (fun hu=>k59 p42 p43 hu)
   let p45:=fun hu=>k231 hu p44
   k40 p40 p41 p45
  have k402:c 17 ≠ 1 → c 16 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k401 hu a0 a1)
   let p1:=fun hu=>k200 p0 hu
   let p2:=fun hu=>k400 p1 hu a0 a1
   let p3:=fun hu=>k270 hu
   let p4:=fun hu=>k167 a1 hu
   let p5:=nn (fun hu=>k397 p1 hu a0 p4)
   let p6:=fun hu=>k102 p5 hu
   let p7:=fun hu=>k176 a1 hu
   let p8:=nn (fun hu=>k60 p6 hu p7)
   let p9:=fun hu=>k232 hu p8
   let p10:=nn (fun hu=>k41 p3 p9 hu)
   let p11:=fun hu=>k91 hu p10
   let p12:=nn (fun hu=>k4 p2 hu p11)
   let p13:=nn (fun hu=>k331 p5 p7 hu)
   let p14:=fun hu=>k186 p13 hu
   let p15:=fun hu=>k28 p13 hu
   let p16:=fun hu=>k359 hu p14 p15
   let p17:=fun hu=>k363 hu p16 p12
   let p18:=nn (fun hu=>k50 p14 p17 hu)
   let p19:=fun hu=>k164 hu p18
   let p20:=fun hu=>k364 hu p19
   let p21:=fun hu=>k373 hu p20 p1 p11
   let p22:=nn (fun hu=>k374 hu p21 p19 p17)
   k307 p12 p22 p20
  have k403:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k270 hu
   let p1:=nn (fun hu=>k402 hu a0)
   let p2:=fun hu=>k395 hu
   let p3:=fun hu=>k184 p1 hu
   let p4:=fun hu=>k170 a0 hu
   let p5:=nn (fun hu=>k46 hu p3 p4)
   let p6:=fun hu=>k144 hu p5
   let p7:=fun hu=>k274 hu
   let p8:=nn (fun hu=>k17 p6 p7 hu)
   let p9:=fun hu=>k70 hu p8
   let p10:=nn (fun hu=>k316 p1 p2 hu p9)
   let p11:=nn (fun hu=>k319 p10 hu p9)
   let p12:=fun hu=>k82 hu p11
   let p13:=fun hu=>k14 p11 hu
   let p14:=fun hu=>k384 hu p13
   let p15:=nn (fun hu=>k4 p12 p14 hu)
   let p16:=fun hu=>k91 p15 hu
   let p17:=nn (fun hu=>k41 p0 hu p16)
   let p18:=fun hu=>k232 p17 hu
   let p19:=fun hu=>k176 a0 hu
   let p20:=nn (fun hu=>k60 hu p18 p19)
   let p21:=fun hu=>k189 hu p20
   let p22:=fun hu=>k271 hu
   let p23:=fun hu=>k94 p15 hu
   let p24:=fun hu=>k26 hu p1
   let p25:=fun hu=>k178 p1 hu
   let p26:=fun hu=>k181 p1 hu
   let p27:=nn (fun hu=>k31 p2 p26 hu)
   let p28:=fun hu=>k200 p27 hu
   let p29:=fun hu=>k317 hu p9 p24 p25 p28
   let p30:=fun hu=>k87 p15 hu
   let p31:=nn (fun hu=>k18 hu p29 p30)
   let p32:=fun hu=>k147 p31 hu
   let p33:=fun hu=>k117 hu p20
   let p34:=fun hu=>k355 hu
   let p35:=fun hu=>k173 a0 hu
   let p36:=nn (fun hu=>k56 p34 hu p35)
   let p37:=fun hu=>k115 hu p36
   let p38:=nn (fun hu=>k9 p33 p37 hu)
   let p39:=fun hu=>k110 p38 hu
   let p40:=fun hu=>k287 hu p23 p14 p32 p39
   let p41:=nn (fun hu=>k59 p22 hu p40)
   let p42:=fun hu=>k254 hu p41
   let p43:=fun hu=>k326 hu p42 p15 p32 p39
   let p44:=nn (fun hu=>k47 p43 p42 hu)
   let p45:=fun hu=>k389 hu p21 p37 p19
   let p46:=fun hu=>k380 hu p45 p37
   let p47:=fun hu=>k382 p44 p46 hu
   let p48:=nn (fun hu=>k27 p21 hu p47)
   let p49:=nn (fun hu=>k323 hu p44 p42 p23 p32 p39)
   let p50:=fun hu=>k162 p49 hu
   k299 p48 p37 p50 p19
  have k404:c 31 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k379 a0 hu)
   k403 p0
  have k405:c 44 = 0 → c 17 = 1 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k268 hu
   let p1:=fun hu=>k274 hu
   let p2:=fun hu=>k404 hu
   let p3:=fun hu=>k184 a1 hu
   let p4:=nn (fun hu=>k46 p2 p3 hu)
   let p5:=fun hu=>k145 hu p4
   let p6:=nn (fun hu=>k17 hu p1 p5)
   let p7:=fun hu=>k69 hu p6
   let p8:=fun hu=>k72 hu a1
   let p9:=nn (fun hu=>k2 p7 p8 hu)
   let p10:=fun hu=>k68 p9 hu
   let p11:=nn (fun hu=>k11 hu p0 p10)
   let p12:=fun hu=>k120 p11 hu
   let p13:=fun hu=>k355 hu
   let p14:=fun hu=>k174 hu a0
   let p15:=fun hu=>k403 hu
   let p16:=nn (fun hu=>k22 p14 hu p15)
   let p17:=fun hu=>k172 p16 hu
   let p18:=nn (fun hu=>k56 p13 p17 hu)
   let p19:=fun hu=>k116 hu p18
   let p20:=fun hu=>k178 a1 hu
   let p21:=nn (fun hu=>k375 a2 p19 p15 hu p20)
   let p22:=fun hu=>k84 p21 hu
   let p23:=nn (fun hu=>k13 p12 hu p22)
   let p24:=fun hu=>k74 hu p23
   let p25:=fun hu=>k395 hu
   let p26:=fun hu=>k181 a1 hu
   let p27:=nn (fun hu=>k31 p25 p26 hu)
   let p28:=fun hu=>k81 hu p27
   let p29:=nn (fun hu=>k3 hu p24 p28)
   let p30:=fun hu=>k76 p29 hu
   let p31:=fun hu=>k87 p21 hu
   let p32:=nn (fun hu=>k18 p30 hu p31)
   let p33:=fun hu=>k148 p32 hu
   let p34:=fun hu=>k308 hu p30 a2
   let p35:=nn (fun hu=>k58 hu p33 p34)
   let p36:=fun hu=>k264 hu p35
   let p37:=fun hu=>k357 hu p36 p34
   let p38:=fun hu=>k354 hu
   let p39:=fun hu=>k117 hu a0
   let p40:=nn (fun hu=>k9 p39 hu p19)
   let p41:=fun hu=>k109 p40 hu
   let p42:=nn (fun hu=>k12 p38 p41 hu)
   let p43:=fun hu=>k128 p42 hu
   let p44:=fun hu=>k364 hu p43
   let p45:=fun hu=>k310 p37 p36 hu p44
   let p46:=fun hu=>k309 hu p37 p44
   let p47:=fun hu=>k112 p40 hu
   k374 p45 p46 p43 p47
  have k406:c 15 ≠ 2 → c 15 ≠ 1 → c 33 ≠ 2 → c 30 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k21 hu a1 a0)
   let p1:=fun hu=>k156 p0 hu
   let p2:=nn (fun hu=>k47 p1 hu a2)
   let p3:=fun hu=>k162 p0 hu
   let p4:=fun hu=>k359 hu p3 a4
   k315 p2 p4
  have k407:c 8 ≠ 2 → c 33 ≠ 2 → c 28 ≠ 2 → c 41 ≠ 0 → c 18 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k354 hu
   let p1:=nn (fun hu=>k12 p0 hu a0)
   let p2:=fun hu=>k109 hu p1
   let p3:=nn (fun hu=>k9 hu p2 a5)
   let p4:=nn (fun hu=>k337 p3 a2 a3 hu a0)
   let p5:=fun hu=>k219 hu p4
   let p6:=fun hu=>k111 p3 hu
   let p7:=fun hu=>k359 hu p6 a4
   let p8:=nn (fun hu=>k38 hu p5 p7)
   let p9:=fun hu=>k315 hu p7
   let p10:=nn (fun hu=>k47 hu p9 a1)
   k215 p8 p10
  have k408:c 30 ≠ 1 → c 30 ≠ 0 → c 28 ≠ 2 → c 41 ≠ 0 → c 18 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k44 a1 a0 hu)
   let p1:=fun hu=>k245 p0 hu
   let p2:=nn (fun hu=>k407 hu p1 a2 a3 a4 a5)
   let p3:=fun hu=>k128 p2 hu
   let p4:=fun hu=>k364 hu p3
   let p5:=fun hu=>k368 hu a0 p1 p4
   k406 p3 p5 p1 a0 a4
  have k409:c 30 ≠ 0 → c 5 ≠ 2 → c 28 ≠ 2 → c 41 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k408 hu a0 a2 a3 a4 a1)
   let p1:=nn (fun hu=>k309 p0 a2 hu)
   let p2:=nn (fun hu=>k364 p1 hu)
   let p3:=fun hu=>k128 hu p2
   let p4:=fun hu=>k158 p2 hu
   k407 p3 p4 a2 a3 a4 a1
  have k410:c 17 = 1 → c 45 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k405 hu a0 a1
   let p1:=fun hu=>k270 hu
   let p2:=fun hu=>k178 a0 hu
   let p3:=fun hu=>k403 hu
   let p4:=nn (fun hu=>k369 a1 p0 p2 hu p3)
   let p5:=fun hu=>k91 p4 hu
   let p6:=nn (fun hu=>k41 p1 hu p5)
   let p7:=fun hu=>k232 p6 hu
   let p8:=nn (fun hu=>k60 p0 p7 hu)
   let p9:=fun hu=>k119 hu p8
   let p10:=fun hu=>k268 hu
   let p11:=fun hu=>k274 hu
   let p12:=fun hu=>k404 hu
   let p13:=fun hu=>k184 a0 hu
   let p14:=nn (fun hu=>k46 p12 p13 hu)
   let p15:=fun hu=>k145 hu p14
   let p16:=nn (fun hu=>k17 hu p11 p15)
   let p17:=fun hu=>k69 hu p16
   let p18:=fun hu=>k72 hu a0
   let p19:=nn (fun hu=>k2 p17 p18 hu)
   let p20:=fun hu=>k68 p19 hu
   let p21:=nn (fun hu=>k11 hu p10 p20)
   let p22:=fun hu=>k120 p21 hu
   let p23:=fun hu=>k84 p4 hu
   let p24:=nn (fun hu=>k13 p22 hu p23)
   let p25:=fun hu=>k74 hu p24
   let p26:=fun hu=>k395 hu
   let p27:=fun hu=>k181 a0 hu
   let p28:=nn (fun hu=>k31 p26 p27 hu)
   let p29:=fun hu=>k81 hu p28
   let p30:=nn (fun hu=>k3 hu p25 p29)
   let p31:=fun hu=>k76 p30 hu
   let p32:=fun hu=>k87 p4 hu
   let p33:=nn (fun hu=>k18 p31 hu p32)
   let p34:=fun hu=>k148 p33 hu
   let p35:=fun hu=>k308 hu p31 a1
   let p36:=nn (fun hu=>k58 hu p34 p35)
   let p37:=fun hu=>k264 hu p36
   let p38:=fun hu=>k357 hu p37 p35
   let p39:=fun hu=>k191 hu p8
   let p40:=nn (fun hu=>k409 hu p9 p38 p37 p39)
   let p41:=fun hu=>k234 hu p40
   let p42:=fun hu=>k94 p4 hu
   let p43:=nn (fun hu=>k57 p37 hu p42)
   let p44:=fun hu=>k240 hu p43
   k42 p41 p44 p38
  have k411:c 5 ≠ 2 → c 41 ≠ 0 → c 28 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k409 hu a0 a2 a1 a3)
   let p1:=fun hu=>k246 p0 hu
   let p2:=fun hu=>k310 a2 a1 hu p1
   let p3:=nn (fun hu=>k407 hu p2 a2 a1 a3 a0)
   let p4:=fun hu=>k45 p0 hu
   let p5:=fun hu=>k368 hu p4 p2 p1
   let p6:=nn (fun hu=>k406 hu p5 p2 p4 a3)
   k128 p3 p6
  have k412:c 5 = 2 → c 18 ≠ 2 → c 45 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k116 a0 hu
   let p2:=nn (fun hu=>k56 p0 hu p1)
   let p3:=fun hu=>k172 hu p2
   let p4:=fun hu=>k403 hu
   let p5:=nn (fun hu=>k22 hu p3 p4)
   let p6:=fun hu=>k174 p5 hu
   let p7:=fun hu=>k119 a0 hu
   let p8:=nn (fun hu=>k60 p6 hu p7)
   let p9:=fun hu=>k190 hu p8
   let p10:=nn (fun hu=>k27 hu p9 a1)
   let p11:=fun hu=>k186 p10 hu
   let p12:=fun hu=>k113 a0 hu
   let p13:=nn (fun hu=>k50 p11 hu p12)
   let p14:=fun hu=>k219 hu p13
   let p15:=fun hu=>k359 hu p11 a1
   let p16:=nn (fun hu=>k38 hu p14 p15)
   let p17:=fun hu=>k215 p16 hu
   let p18:=fun hu=>k315 hu p15
   let p19:=fun hu=>k270 hu
   let p20:=fun hu=>k232 hu p8
   let p21:=nn (fun hu=>k41 p19 p20 hu)
   let p22:=fun hu=>k91 hu p21
   let p23:=nn (fun hu=>k4 hu a3 p22)
   let p24:=fun hu=>k356 hu p18 p23 a2
   let p25:=fun hu=>k10 hu a0
   let p26:=fun hu=>k380 hu p12 p25
   let p27:=nn (fun hu=>k21 p24 p26 hu)
   let p28:=fun hu=>k158 p27 hu
   k47 p17 p18 p28
  have k413:c 1 = 1 → c 0 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k74 a0 hu
   let p1:=nn (fun hu=>k13 hu p0 a2)
   let p2:=fun hu=>k120 hu p1
   let p3:=fun hu=>k268 hu
   let p4:=fun hu=>k65 hu a0
   let p5:=nn (fun hu=>k2 a1 p4 hu)
   let p6:=fun hu=>k68 p5 hu
   k11 p2 p3 p6
  have k414:c 13 ≠ 0 → c 13 ≠ 2 → c 42 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k18 a0 hu a1)
   let p1:=fun hu=>k148 p0 hu
   let p2:=fun hu=>k308 hu a0 a3
   k58 a2 p1 p2
  have k415:c 41 = 0 → c 45 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k92 hu a0
   let p1:=nn (fun hu=>k4 p0 a2 hu)
   let p2:=fun hu=>k87 p1 hu
   let p3:=fun hu=>k264 a0 hu
   let p4:=nn (fun hu=>k414 hu p2 p3 a1)
   let p5:=fun hu=>k76 hu p4
   let p6:=fun hu=>k395 hu
   let p7:=fun hu=>k150 p4 hu
   let p8:=nn (fun hu=>k62 p7 hu a1)
   let p9:=fun hu=>k199 hu p8
   let p10:=nn (fun hu=>k31 p6 p9 hu)
   let p11:=fun hu=>k81 hu p10
   let p12:=nn (fun hu=>k3 p5 hu p11)
   let p13:=fun hu=>k410 hu a1
   let p14:=fun hu=>k182 hu p10
   let p15:=nn (fun hu=>k25 hu p13 p14)
   let p16:=fun hu=>k71 hu p15
   let p17:=fun hu=>k84 p1 hu
   k413 p12 p16 p17
  have k416:c 28 = 2 → c 45 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k372 hu a0 a1
   let p1:=nn (fun hu=>k4 p0 a2 hu)
   let p2:=fun hu=>k87 p1 hu
   let p3:=fun hu=>k272 hu
   let p4:=fun hu=>k135 hu a0
   let p5:=nn (fun hu=>k15 hu p3 p4)
   let p6:=fun hu=>k137 p5 hu
   let p7:=nn (fun hu=>k414 hu p2 p6 a1)
   let p8:=fun hu=>k76 hu p7
   let p9:=fun hu=>k395 hu
   let p10:=fun hu=>k150 p7 hu
   let p11:=nn (fun hu=>k62 p10 hu a1)
   let p12:=fun hu=>k199 hu p11
   let p13:=nn (fun hu=>k31 p9 p12 hu)
   let p14:=fun hu=>k81 hu p13
   let p15:=nn (fun hu=>k3 p8 hu p14)
   let p16:=fun hu=>k410 hu a1
   let p17:=fun hu=>k182 hu p13
   let p18:=nn (fun hu=>k25 hu p16 p17)
   let p19:=fun hu=>k71 hu p18
   let p20:=fun hu=>k84 p1 hu
   k413 p15 p19 p20
  have k417:c 18 ≠ 2 → c 45 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k412 hu a0 a1 a2
   let p1:=fun hu=>k415 hu a1 a2
   let p2:=fun hu=>k416 hu a1 a2
   k411 p0 p1 p2 a0
  have k418:c 2 = 2 → c 44 ≠ 2 → c 35 ≠ 2 → c 28 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k270 hu
   let p1:=fun hu=>k91 a0 hu
   let p2:=nn (fun hu=>k41 p0 hu p1)
   let p3:=fun hu=>k232 p2 hu
   let p4:=nn (fun hu=>k60 hu p3 a1)
   let p5:=fun hu=>k117 hu p4
   let p6:=fun hu=>k355 hu
   let p7:=fun hu=>k174 hu p4
   let p8:=fun hu=>k403 hu
   let p9:=nn (fun hu=>k22 p7 hu p8)
   let p10:=fun hu=>k172 p9 hu
   let p11:=nn (fun hu=>k56 p6 p10 hu)
   let p12:=fun hu=>k116 hu p11
   let p13:=nn (fun hu=>k9 p5 hu p12)
   let p14:=fun hu=>k112 p13 hu
   let p15:=nn (fun hu=>k50 hu p14 a2)
   let p16:=fun hu=>k162 hu p15
   let p17:=fun hu=>k354 hu
   let p18:=fun hu=>k109 p13 hu
   let p19:=nn (fun hu=>k12 p17 p18 hu)
   let p20:=fun hu=>k128 p19 hu
   let p21:=nn (fun hu=>k21 p16 hu p20)
   let p22:=fun hu=>k364 hu p20
   let p23:=fun hu=>k94 a0 hu
   let p24:=nn (fun hu=>k57 a4 hu p23)
   let p25:=fun hu=>k240 hu p24
   let p26:=nn (fun hu=>k42 hu p25 a3)
   let p27:=fun hu=>k237 p26 hu
   let p28:=fun hu=>k281 hu
   let p29:=nn (fun hu=>k54 p27 p28 hu)
   let p30:=fun hu=>k257 hu p29
   let p31:=nn (fun hu=>k49 p22 hu p30)
   k160 p21 p31
  have k419:c 19 ≠ 1 → c 2 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k403 hu
   let p1:=nn (fun hu=>k369 a2 hu a0 a1 p0)
   let p2:=fun hu=>k174 hu p1
   let p3:=nn (fun hu=>k22 p2 hu p0)
   let p4:=fun hu=>k355 hu
   let p5:=nn (fun hu=>k375 a2 hu p0 a1 a0)
   let p6:=fun hu=>k116 p5 hu
   let p7:=nn (fun hu=>k56 p4 hu p6)
   k172 p3 p7
  have k420:c 45 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k417 hu a0 a1)
   let p1:=fun hu=>k191 p0 hu
   let p2:=fun hu=>k188 p0 hu
   let p3:=fun hu=>k416 hu a0 a1
   let p4:=fun hu=>k415 hu a0 a1
   let p5:=fun hu=>k418 hu p1 p2 p3 p4
   let p6:=nn (fun hu=>k419 hu p5 a0)
   let p7:=fun hu=>k28 hu p0
   let p8:=fun hu=>k331 hu p1 p7
   let p9:=fun hu=>k410 hu a0
   let p10:=nn (fun hu=>k397 a0 p8 p9 hu)
   k30 p6 p10
  have k421:c 19 = 0 → c 17 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k165 hu a0
   let p2:=fun hu=>k402 a1 hu
   let p3:=nn (fun hu=>k22 p1 hu p2)
   let p4:=fun hu=>k169 p3 hu
   let p5:=fun hu=>k177 hu a0
   let p6:=nn (fun hu=>k25 p5 a1 hu)
   let p7:=fun hu=>k185 p6 hu
   k46 p0 p4 p7
  have k422:c 2 = 0 → c 2 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k92 a0 hu
   let p2:=nn (fun hu=>k420 hu a1)
   let p3:=fun hu=>k286 hu a1 p2
   let p4:=nn (fun hu=>k57 p1 hu p3)
   let p5:=fun hu=>k276 hu
   let p6:=fun hu=>k209 hu p2
   let p7:=nn (fun hu=>k36 hu p5 p6)
   let p8:=fun hu=>k206 p7 hu
   let p9:=nn (fun hu=>k293 p4 hu p8)
   let p10:=fun hu=>k238 p9 hu
   let p11:=nn (fun hu=>k54 hu p0 p10)
   let p12:=fun hu=>k256 hu p11
   let p13:=fun hu=>k390 a0 hu
   let p14:=fun hu=>k200 hu p2
   let p15:=nn (fun hu=>k31 p13 hu p14)
   let p16:=fun hu=>k181 hu p15
   let p17:=fun hu=>k421 hu p16
   let p18:=fun hu=>k280 hu
   let p19:=fun hu=>k261 hu p2
   let p20:=nn (fun hu=>k53 hu p18 p19)
   let p21:=fun hu=>k203 hu p20
   let p22:=fun hu=>k196 p15 hu
   let p23:=nn (fun hu=>k34 p21 p22 hu)
   let p24:=fun hu=>k194 hu p23
   let p25:=nn (fun hu=>k29 p17 hu p24)
   let p26:=fun hu=>k166 hu p25
   let p27:=nn (fun hu=>k289 p23 p17 hu)
   let p28:=fun hu=>k104 p27 hu
   let p29:=fun hu=>k152 hu p2
   let p30:=fun hu=>k298 hu p26 a1 p28 p21 p14 p29
   let p31:=fun hu=>k403 hu
   let p32:=nn (fun hu=>k22 hu p26 p31)
   let p33:=fun hu=>k174 p32 hu
   let p34:=nn (fun hu=>k60 p33 hu p28)
   let p35:=fun hu=>k118 hu p34
   let p36:=fun hu=>k389 hu p30 p35 p28
   let p37:=fun hu=>k380 hu p36 p35
   let p38:=fun hu=>k190 hu p34
   let p39:=nn (fun hu=>k27 p30 p38 hu)
   let p40:=fun hu=>k381 hu p12 p37 p39
   let p41:=fun hu=>k236 p9 hu
   let p42:=nn (fun hu=>k44 hu p40 p41)
   let p43:=fun hu=>k224 hu p42
   let p44:=fun hu=>k228 hu p4
   let p45:=nn (fun hu=>k40 p43 p44 hu)
   let p46:=fun hu=>k271 hu
   let p47:=nn (fun hu=>k387 p39 p37 hu p9)
   let p48:=fun hu=>k254 p47 hu
   let p49:=nn (fun hu=>k59 p46 p48 hu)
   k231 p45 p49
  have k423:c 2 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k395 hu
   let p1:=nn (fun hu=>k420 hu a0)
   let p2:=fun hu=>k200 hu p1
   let p3:=nn (fun hu=>k31 p0 hu p2)
   let p4:=fun hu=>k181 hu p3
   let p5:=fun hu=>k421 hu p4
   let p6:=fun hu=>k280 hu
   let p7:=fun hu=>k261 hu p1
   let p8:=nn (fun hu=>k53 hu p6 p7)
   let p9:=fun hu=>k203 hu p8
   let p10:=fun hu=>k196 p3 hu
   let p11:=nn (fun hu=>k34 p9 p10 hu)
   let p12:=fun hu=>k194 hu p11
   let p13:=nn (fun hu=>k29 p5 hu p12)
   let p14:=fun hu=>k166 hu p13
   let p15:=fun hu=>k403 hu
   let p16:=nn (fun hu=>k22 hu p14 p15)
   let p17:=fun hu=>k270 hu
   let p18:=fun hu=>k422 hu a0
   let p19:=nn (fun hu=>k4 p18 a0 hu)
   let p20:=fun hu=>k91 p19 hu
   let p21:=nn (fun hu=>k41 p17 hu p20)
   let p22:=fun hu=>k232 p21 hu
   let p23:=nn (fun hu=>k289 p11 p5 hu)
   let p24:=fun hu=>k104 p23 hu
   let p25:=nn (fun hu=>k60 hu p22 p24)
   k174 p16 p25
  have k424:c 2 = 2 → False :=fun a0=>
   let p0:=fun hu=>k6 hu a0
   k423 p0
  have k425:c 13 = 1 → False :=fun a0=>
   let p0:=fun hu=>k86 hu a0
   k423 p0
  have k426:c 27 = 1 → False :=fun a0=>
   let p0:=fun hu=>k90 hu a0
   k423 p0
  have k427:c 19 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k403 hu
   let p1:=fun hu=>k425 hu
   let p2:=fun hu=>k424 hu
   k376 p0 p1 p2 a0
  have k428:c 27 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k270 hu
   let p1:=fun hu=>k426 hu
   k41 p0 p1 a0
  have k429:c 1 = 2 → False :=fun a0=>
   let p0:=fun hu=>k75 a0 hu
   let p1:=fun hu=>k384 hu p0
   k423 p1
  have k430:c 3 = 1 → False :=fun a0=>
   let p0:=fun hu=>k98 a0 hu
   k427 p0
  have k431:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k166 a0 hu
   k427 p0
  have k432:c 17 = 1 → False :=fun a0=>
   let p0:=fun hu=>k178 a0 hu
   k427 p0
  have k433:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k233 hu a0
   k428 p0
  have k434:c 16 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k431 hu
   let p1:=fun hu=>k403 hu
   k22 a0 p0 p1
  have k435:c 44 = 0 → False :=fun a0=>
   let p0:=fun hu=>k174 hu a0
   k434 p0
  have k436:c 44 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k435 hu
   let p1:=fun hu=>k433 hu
   k60 p0 a0 p1
  have k437:c 18 = 1 → False :=fun a0=>
   let p0:=fun hu=>k190 a0 hu
   k436 p0
  have k438:c 45 = 2 → False :=fun a0=>
   let p0:=fun hu=>k425 hu
   let p1:=fun hu=>k152 hu a0
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k76 hu p2
   let p4:=fun hu=>k395 hu
   let p5:=fun hu=>k200 hu a0
   let p6:=nn (fun hu=>k31 p4 hu p5)
   let p7:=fun hu=>k80 hu p6
   let p8:=fun hu=>k429 hu
   k3 p3 p7 p8
  have k439:c 3 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k430 hu
   let p1:=nn (fun hu=>k7 a0 p0 hu)
   let p2:=fun hu=>k432 hu
   let p3:=fun hu=>k395 hu
   let p4:=fun hu=>k438 hu
   k332 p1 p2 p3 p4
  have k440:c 14 = 0 → False :=fun a0=>
   let p0:=fun hu=>k95 hu a0
   k439 p0
  have k441:c 18 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k440 hu
   let p1:=fun hu=>k275 hu
   let p2:=nn (fun hu=>k20 p0 p1 hu)
   let p3:=fun hu=>k437 hu
   let p4:=nn (fun hu=>k27 a0 p3 hu)
   k154 p2 p4
  have k442:c 11 = 0 → False :=fun a0=>
   let p0:=fun hu=>k139 a0 hu
   k441 p0
  have k443:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k186 hu a0
   k441 p0
  have k444:c 11 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k442 hu
   let p1:=fun hu=>k273 hu
   k16 p0 p1 a0
  have k445:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k142 hu a0
   k444 p0
  have k446:c 33 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k315 a0 hu)
   k445 p0
  have k447:c 35 = 1 → False :=fun a0=>
   let p0:=fun hu=>k445 hu
   let p1:=nn (fun hu=>k423 hu)
   k363 a0 p0 p1
  have k448:c 35 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k443 hu
   let p1:=fun hu=>k447 hu
   k50 p0 p1 a0
  have k449:c 15 = 2 → False :=fun a0=>
   let p0:=fun hu=>k164 a0 hu
   k448 p0
  have k450:c 34 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k364 a0 hu)
   k449 p0
  have k451:c 33 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k423 hu)
   let p1:=fun hu=>k158 hu a0
   let p2:=fun hu=>k364 hu p1
   k307 p0 a0 p2
  have k452:c 30 = 1 → False :=fun a0=>
   let p0:=fun hu=>k450 hu
   let p1:=fun hu=>k438 hu
   let p2:=fun hu=>k424 hu
   k373 a0 p0 p1 p2
  have k453:c 15 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k449 hu
   let p1:=nn (fun hu=>k21 hu a0 p0)
   let p2:=fun hu=>k446 hu
   let p3:=fun hu=>k451 hu
   let p4:=nn (fun hu=>k47 hu p2 p3)
   k156 p1 p4
  have k454:False :=
   let p0:=nn (fun hu=>k453 hu)
   let p1:=fun hu=>k452 hu
   let p2:=fun hu=>k451 hu
   let p3:=fun hu=>k450 hu
   k368 p0 p1 p2 p3
  exact k454
