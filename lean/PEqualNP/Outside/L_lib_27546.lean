import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27546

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

end PEqualNP.Outside.L_lib_27546

open PEqualNP.Outside.L_lib_27546 in
theorem PEqualNP.Outside.L_lib_27546 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 6), (0, 14), (0, 22), (0, 36), (1, 20), (1, 21), (1, 38), (1, 42), (2, 7), (2, 12), (2, 15), (3, 7), (3, 13), (3, 17), (3, 39), (3, 43), (4, 7), (4, 12), (4, 25), (5, 7), (5, 28), (5, 39), (6, 12), (6, 25), (6, 33), (7, 16), (7, 27), (7, 31), (7, 32), (8, 13), (8, 17), (8, 35), (8, 43), (9, 10), (9, 19), (9, 30), (9, 37), (9, 44), (10, 14), (10, 18), (10, 20), (10, 38), (11, 21), (11, 24), (11, 40), (11, 42), (12, 30), (12, 36), (13, 32), (13, 34), (13, 41), (14, 40), (14, 43), (15, 16), (15, 19), (15, 30), (16, 26), (16, 28), (17, 21), (17, 34), (17, 38), (18, 24), (18, 40), (18, 44), (19, 26), (19, 28), (19, 29), (20, 37), (20, 41), (20, 44), (21, 23), (22, 25), (22, 35), (22, 43), (23, 24), (23, 27), (23, 34), (24, 26), (25, 31), (26, 27), (26, 44), (27, 28), (27, 39), (28, 41), (29, 32), (29, 36), (30, 33), (31, 35), (32, 35), (33, 36), (33, 37), (34, 39), (36, 40), (36, 42), (37, 42), (38, 43)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 3) (col0 7) (col0 n)
  have h : ∀ e ∈ [(0, 6), (0, 14), (0, 22), (0, 36), (1, 20), (1, 21), (1, 38), (1, 42), (2, 7), (2, 12), (2, 15), (3, 7), (3, 13), (3, 17), (3, 39), (3, 43), (4, 7), (4, 12), (4, 25), (5, 7), (5, 28), (5, 39), (6, 12), (6, 25), (6, 33), (7, 16), (7, 27), (7, 31), (7, 32), (8, 13), (8, 17), (8, 35), (8, 43), (9, 10), (9, 19), (9, 30), (9, 37), (9, 44), (10, 14), (10, 18), (10, 20), (10, 38), (11, 21), (11, 24), (11, 40), (11, 42), (12, 30), (12, 36), (13, 32), (13, 34), (13, 41), (14, 40), (14, 43), (15, 16), (15, 19), (15, 30), (16, 26), (16, 28), (17, 21), (17, 34), (17, 38), (18, 24), (18, 40), (18, 44), (19, 26), (19, 28), (19, 29), (20, 37), (20, 41), (20, 44), (21, 23), (22, 25), (22, 35), (22, 43), (23, 24), (23, 27), (23, 34), (24, 26), (25, 31), (26, 27), (26, 44), (27, 28), (27, 39), (28, 41), (29, 32), (29, 36), (30, 33), (31, 35), (32, 35), (33, 36), (33, 37), (34, 39), (36, 40), (36, 42), (37, 42), (38, 43)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 3) (col0 7) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 3 = 0 := perm_left (col0 3) (col0 7)
  have cv0 : c 7 = 1 := perm_right (col0 3) (col0 7) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨e12, h⟩ := peel h
  have ⟨e13, h⟩ := peel h
  have ⟨e14, h⟩ := peel h
  have ⟨e15, h⟩ := peel h
  have ⟨e16, h⟩ := peel h
  have ⟨e17, h⟩ := peel h
  have ⟨e18, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have k0 : c 3 ≠ 0 → False := fun h => h cu0
  have k1 : c 7 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 0 = 0 → c 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k5 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k6 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k10 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k11 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k12 : c 9 = 0 → c 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k13 : c 9 = 1 → c 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k14 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k15 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k16 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k17 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k18 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k19 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k20 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k21 : c 14 = 0 → c 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k22 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k23 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k24 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k26 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k27 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k28 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k29 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k30 : c 19 = 1 → c 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k31 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k32 : c 20 = 1 → c 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k33 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k34 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k35 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k36 : c 22 = 1 → c 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k37 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k38 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k39 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k40 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k41 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k42 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k43 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k44 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k45 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k46 : c 30 = 0 → c 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k48 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k49 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k50 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k51 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k52 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k53 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k54 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k55 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k56 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k58 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k59 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k60 : c 40 = 0 → c 40 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k61 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k62 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k63 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k64 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k65 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k66 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k67 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k68 : c 0 = 0 → c 6 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k69 : c 0 = 1 → c 6 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k70 : c 0 = 2 → c 6 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k71 : c 0 = 0 → c 14 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k72 : c 0 = 1 → c 14 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k73 : c 0 = 2 → c 14 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k74 : c 0 = 0 → c 22 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k75 : c 0 = 1 → c 22 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k76 : c 0 = 2 → c 22 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k77 : c 0 = 0 → c 36 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k78 : c 0 = 1 → c 36 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k79 : c 0 = 2 → c 36 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k80 : c 1 = 0 → c 20 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k81 : c 1 = 1 → c 20 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k82 : c 1 = 2 → c 20 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k83 : c 1 = 0 → c 21 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k84 : c 1 = 1 → c 21 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k85 : c 1 = 2 → c 21 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k86 : c 1 = 0 → c 38 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k87 : c 1 = 1 → c 38 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k88 : c 1 = 2 → c 38 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k89 : c 1 = 0 → c 42 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k90 : c 1 = 1 → c 42 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k91 : c 1 = 2 → c 42 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k92 : c 2 = 1 → c 7 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k93 : c 2 = 0 → c 12 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k94 : c 2 = 2 → c 12 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k95 : c 2 = 0 → c 15 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k96 : c 2 = 2 → c 15 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k97 : c 3 = 0 → c 13 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k98 : c 3 = 0 → c 17 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k99 : c 3 = 0 → c 39 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k100 : c 3 = 0 → c 43 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k101 : c 4 = 1 → c 7 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k102 : c 4 = 0 → c 12 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k103 : c 4 = 2 → c 12 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k104 : c 4 = 0 → c 25 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k105 : c 4 = 2 → c 25 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k106 : c 6 = 0 → c 12 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k107 : c 6 = 1 → c 12 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k108 : c 6 = 2 → c 12 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k109 : c 6 = 1 → c 25 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k110 : c 6 = 2 → c 25 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k111 : c 6 = 0 → c 33 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k112 : c 6 = 1 → c 33 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k113 : c 6 = 2 → c 33 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k114 : c 7 = 1 → c 16 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k115 : c 7 = 1 → c 27 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k116 : c 7 = 1 → c 31 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k117 : c 7 = 1 → c 32 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k118 : c 8 = 1 → c 13 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k119 : c 8 = 2 → c 17 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k120 : c 8 = 0 → c 35 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k121 : c 8 = 2 → c 43 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k122 : c 9 = 0 → c 10 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k123 : c 9 = 1 → c 10 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k124 : c 9 = 2 → c 10 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k125 : c 9 = 0 → c 19 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k126 : c 9 = 2 → c 19 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k127 : c 9 = 0 → c 30 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k128 : c 9 = 1 → c 30 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k129 : c 9 = 2 → c 30 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k130 : c 9 = 0 → c 37 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k131 : c 9 = 1 → c 37 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k132 : c 9 = 2 → c 37 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k133 : c 9 = 0 → c 44 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k134 : c 9 = 1 → c 44 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k135 : c 9 = 2 → c 44 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k136 : c 10 = 0 → c 14 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k137 : c 10 = 1 → c 14 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k138 : c 10 = 2 → c 14 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k139 : c 10 = 0 → c 18 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k140 : c 10 = 1 → c 18 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k141 : c 10 = 2 → c 18 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k142 : c 10 = 0 → c 20 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k143 : c 10 = 1 → c 20 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k144 : c 10 = 2 → c 20 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k145 : c 10 = 0 → c 38 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k146 : c 10 = 1 → c 38 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k147 : c 10 = 2 → c 38 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k148 : c 11 = 0 → c 21 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k149 : c 11 = 1 → c 21 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k150 : c 11 = 2 → c 21 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k151 : c 11 = 0 → c 24 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k152 : c 11 = 1 → c 24 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k153 : c 11 = 2 → c 24 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k154 : c 11 = 0 → c 40 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k155 : c 11 = 1 → c 40 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k156 : c 11 = 2 → c 40 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k157 : c 11 = 0 → c 42 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k158 : c 11 = 1 → c 42 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k159 : c 11 = 2 → c 42 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k160 : c 12 = 0 → c 30 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k161 : c 12 = 1 → c 30 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k162 : c 12 = 2 → c 30 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k163 : c 12 = 0 → c 36 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k164 : c 12 = 1 → c 36 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k165 : c 12 = 2 → c 36 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k166 : c 13 = 2 → c 32 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k167 : c 13 = 1 → c 34 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k168 : c 13 = 2 → c 34 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k169 : c 13 = 1 → c 41 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k170 : c 14 = 0 → c 40 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k171 : c 14 = 1 → c 40 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k172 : c 14 = 2 → c 40 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k173 : c 14 = 1 → c 43 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k174 : c 14 = 2 → c 43 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k175 : c 15 = 0 → c 16 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k176 : c 15 = 2 → c 16 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k177 : c 15 = 0 → c 19 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k178 : c 15 = 1 → c 19 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k179 : c 15 = 2 → c 19 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k180 : c 15 = 0 → c 30 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k181 : c 15 = 1 → c 30 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k182 : c 15 = 2 → c 30 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k183 : c 16 = 0 → c 26 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k184 : c 16 = 2 → c 26 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k185 : c 16 = 0 → c 28 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k186 : c 17 = 1 → c 21 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k187 : c 17 = 2 → c 21 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k188 : c 17 = 1 → c 34 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k189 : c 17 = 2 → c 34 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k190 : c 17 = 1 → c 38 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k191 : c 17 = 2 → c 38 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k192 : c 18 = 0 → c 24 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k193 : c 18 = 1 → c 24 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k194 : c 18 = 2 → c 24 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k195 : c 18 = 0 → c 40 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k196 : c 18 = 1 → c 40 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k197 : c 18 = 2 → c 40 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k198 : c 18 = 0 → c 44 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k199 : c 18 = 1 → c 44 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k200 : c 18 = 2 → c 44 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k201 : c 19 = 0 → c 26 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k202 : c 19 = 1 → c 26 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k203 : c 19 = 2 → c 26 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k204 : c 19 = 1 → c 28 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k205 : c 19 = 2 → c 29 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k206 : c 20 = 0 → c 37 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k207 : c 20 = 1 → c 37 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k208 : c 20 = 2 → c 37 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k209 : c 20 = 2 → c 41 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k210 : c 20 = 0 → c 44 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k211 : c 20 = 1 → c 44 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k212 : c 20 = 2 → c 44 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k213 : c 21 = 0 → c 23 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k214 : c 21 = 1 → c 23 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k215 : c 21 = 2 → c 23 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k216 : c 22 = 0 → c 25 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k217 : c 22 = 1 → c 25 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k218 : c 22 = 2 → c 25 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k219 : c 22 = 0 → c 35 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k220 : c 22 = 1 → c 35 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k221 : c 22 = 1 → c 43 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k222 : c 22 = 2 → c 43 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k223 : c 23 = 0 → c 24 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k224 : c 23 = 1 → c 24 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k225 : c 23 = 2 → c 24 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k226 : c 23 = 0 → c 27 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k227 : c 23 = 2 → c 27 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k228 : c 23 = 0 → c 34 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k229 : c 24 = 0 → c 26 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k230 : c 24 = 1 → c 26 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k231 : c 24 = 2 → c 26 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k232 : c 25 = 0 → c 31 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k233 : c 26 = 0 → c 27 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k234 : c 26 = 2 → c 27 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k235 : c 26 = 0 → c 44 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k236 : c 26 = 1 → c 44 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k237 : c 26 = 2 → c 44 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k238 : c 27 = 2 → c 28 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k239 : c 27 = 2 → c 39 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k240 : c 28 = 0 → c 41 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k241 : c 28 = 2 → c 41 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k242 : c 29 = 0 → c 32 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k243 : c 29 = 1 → c 36 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k244 : c 30 = 0 → c 33 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k245 : c 30 = 1 → c 33 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k246 : c 30 = 2 → c 33 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k247 : c 31 = 2 → c 35 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k248 : c 32 = 0 → c 35 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k249 : c 32 = 2 → c 35 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k250 : c 33 = 0 → c 36 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k251 : c 33 = 1 → c 36 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k252 : c 33 = 2 → c 36 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k253 : c 33 = 0 → c 37 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k254 : c 33 = 1 → c 37 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k255 : c 33 = 2 → c 37 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k256 : c 34 = 1 → c 39 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k257 : c 36 = 0 → c 40 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k258 : c 36 = 1 → c 40 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k259 : c 36 = 2 → c 40 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k260 : c 36 = 0 → c 42 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k261 : c 36 = 1 → c 42 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k262 : c 36 = 2 → c 42 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k263 : c 37 = 0 → c 42 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k264 : c 37 = 1 → c 42 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k265 : c 37 = 2 → c 42 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k266 : c 38 = 1 → c 43 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k267 : c 38 = 2 → c 43 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k268 : c 2 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k92 a0 p0
  have k269 : c 13 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k97 p0 a0
  have k270 : c 17 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k98 p0 a0
  have k271 : c 39 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k99 p0 a0
  have k272 : c 43 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k100 p0 a0
  have k273 : c 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k101 a0 p0
  have k274 : c 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k114 p0 a0
  have k275 : c 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k115 p0 a0
  have k276 : c 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k116 p0 a0
  have k277 : c 32 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k117 p0 a0
  have k278 : c 21 = 1 → c 24 ≠ 1 → c 23 ≠ 0 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k149 hu a0
    let p1 := of_not_ne (fun hu => k15 hu p0 a3)
    let p2 := fun hu => k151 p1 hu
    let p3 := fun hu => k214 a0 hu
    let p4 := of_not_ne (fun hu => k37 a2 p3 hu)
    let p5 := fun hu => k225 p4 hu
    k38 p2 a1 p5
  have k279 : c 12 = 0 → c 6 ≠ 2 → c 25 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k106 hu a0
    let p1 := of_not_ne (fun hu => k8 p0 hu a1)
    let p2 := fun hu => k109 p1 hu
    let p3 := fun hu => k102 hu a0
    let p4 := fun hu => k273 hu
    let p5 := of_not_ne (fun hu => k7 p3 p4 hu)
    let p6 := fun hu => k105 p5 hu
    k39 a2 p2 p6
  have k280 : c 12 = 2 → c 15 ≠ 2 → c 30 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k268 hu
    let p1 := fun hu => k94 hu a0
    let p2 := of_not_ne (fun hu => k6 hu p0 p1)
    let p3 := fun hu => k95 p2 hu
    let p4 := fun hu => k162 a0 hu
    let p5 := of_not_ne (fun hu => k45 a2 hu p4)
    let p6 := fun hu => k181 hu p5
    k23 p3 p6 a1
  have k281 : c 12 = 0 → c 29 ≠ 2 → c 35 ≠ 0 → c 36 ≠ 2 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k163 a0 hu
    let p1 := of_not_ne (fun hu => k53 p0 hu a3)
    let p2 := fun hu => k243 hu p1
    let p3 := of_not_ne (fun hu => k44 hu p2 a1)
    let p4 := fun hu => k242 p3 hu
    let p5 := fun hu => k277 hu
    let p6 := of_not_ne (fun hu => k48 p4 p5 hu)
    let p7 := fun hu => k249 p6 hu
    let p8 := of_not_ne (fun hu => k52 a2 hu p7)
    let p9 := fun hu => k220 hu p8
    let p10 := of_not_ne (fun hu => k35 hu p9 a4)
    let p11 := fun hu => k74 hu p10
    let p12 := fun hu => k78 hu p1
    let p13 := of_not_ne (fun hu => k2 p11 p12 hu)
    let p14 := fun hu => k216 p10 hu
    let p15 := of_not_ne (fun hu => k279 a0 hu p14)
    k70 p13 p15
  have k282 : c 37 = 1 → c 19 ≠ 1 → c 35 ≠ 0 → c 36 ≠ 2 → c 22 ≠ 2 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k131 hu a0
    let p1 := of_not_ne (fun hu => k11 hu p0 a5)
    let p2 := fun hu => k125 p1 hu
    let p3 := of_not_ne (fun hu => k29 p2 a1 hu)
    let p4 := fun hu => k205 p3 hu
    let p5 := fun hu => k281 hu p4 a2 a3 a4
    let p6 := fun hu => k179 hu p3
    let p7 := fun hu => k127 p1 hu
    let p8 := fun hu => k280 hu p6 p7
    let p9 := of_not_ne (fun hu => k17 p5 hu p8)
    let p10 := fun hu => k164 p9 hu
    let p11 := of_not_ne (fun hu => k53 hu p10 a3)
    let p12 := fun hu => k250 hu p11
    let p13 := fun hu => k254 hu a0
    let p14 := fun hu => k161 p9 hu
    let p15 := of_not_ne (fun hu => k45 p7 p14 hu)
    let p16 := fun hu => k246 p15 hu
    k49 p12 p13 p16
  have k283 : c 1 = 0 → c 34 ≠ 1 → c 11 ≠ 2 → c 38 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k83 a0 hu
    let p1 := fun hu => k270 hu
    let p2 := fun hu => k86 a0 hu
    let p3 := of_not_ne (fun hu => k57 p2 hu a3)
    let p4 := fun hu => k190 hu p3
    let p5 := of_not_ne (fun hu => k26 p1 p4 hu)
    let p6 := fun hu => k187 p5 hu
    let p7 := of_not_ne (fun hu => k33 p0 hu p6)
    let p8 := fun hu => k189 p5 hu
    let p9 := of_not_ne (fun hu => k51 hu a1 p8)
    let p10 := fun hu => k228 hu p9
    let p11 := of_not_ne (fun hu => k278 p7 hu p10 a2)
    let p12 := fun hu => k230 p11 hu
    let p13 := of_not_ne (fun hu => k40 hu p12 a4)
    let p14 := fun hu => k275 hu
    let p15 := fun hu => k214 p7 hu
    let p16 := of_not_ne (fun hu => k37 p10 p15 hu)
    let p17 := fun hu => k227 p16 hu
    let p18 := of_not_ne (fun hu => k42 hu p14 p17)
    k233 p13 p18
  have k284 : c 12 = 1 → c 30 ≠ 0 → c 33 ≠ 1 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k164 a0 hu
    let p1 := of_not_ne (fun hu => k53 hu p0 a3)
    let p2 := fun hu => k250 hu p1
    let p3 := fun hu => k161 a0 hu
    let p4 := of_not_ne (fun hu => k45 a1 p3 hu)
    let p5 := fun hu => k246 p4 hu
    k49 p2 a2 p5
  have k285 : c 25 ≠ 0 → c 0 ≠ 1 → c 12 = 0 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k279 a2 hu a0)
    let p1 := fun hu => k70 hu p0
    let p2 := of_not_ne (fun hu => k2 hu a1 p1)
    let p3 := fun hu => k74 p2 hu
    let p4 := fun hu => k102 hu a2
    let p5 := fun hu => k273 hu
    let p6 := of_not_ne (fun hu => k7 p4 p5 hu)
    let p7 := fun hu => k105 p6 hu
    let p8 := of_not_ne (fun hu => k39 a0 hu p7)
    let p9 := fun hu => k217 hu p8
    k35 p3 p9 a3
  have k286 : c 13 = 1 → c 42 = 2 → c 43 = 2 → c 44 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k118 hu a0
    let p1 := fun hu => k121 hu a2
    let p2 := of_not_ne (fun hu => k10 hu p0 p1)
    let p3 := fun hu => k120 p2 hu
    let p4 := fun hu => k167 a0 hu
    let p5 := fun hu => k159 hu a1
    let p6 := fun hu => k267 hu a2
    let p7 := fun hu => k237 hu a3
    let p8 := fun hu => k283 hu p4 p5 p6 p7
    let p9 := fun hu => k91 hu a1
    let p10 := of_not_ne (fun hu => k5 p8 hu p9)
    let p11 := fun hu => k81 p10 hu
    let p12 := fun hu => k212 hu a3
    let p13 := of_not_ne (fun hu => k31 hu p11 p12)
    let p14 := fun hu => k206 p13 hu
    let p15 := fun hu => k265 hu a1
    let p16 := of_not_ne (fun hu => k55 p14 hu p15)
    let p17 := fun hu => k131 hu p16
    let p18 := fun hu => k135 hu a3
    let p19 := of_not_ne (fun hu => k11 hu p17 p18)
    let p20 := fun hu => k127 p19 hu
    let p21 := fun hu => k254 hu p16
    let p22 := fun hu => k262 hu a1
    let p23 := fun hu => k284 hu p20 p21 p22
    let p24 := fun hu => k222 hu a2
    let p25 := of_not_ne (fun hu => k282 p16 hu p3 p22 p24 p18)
    let p26 := fun hu => k202 p25 hu
    let p27 := of_not_ne (fun hu => k40 hu p26 p7)
    let p28 := fun hu => k183 hu p27
    let p29 := fun hu => k274 hu
    let p30 := of_not_ne (fun hu => k25 p28 p29 hu)
    let p31 := fun hu => k176 hu p30
    let p32 := fun hu => k280 hu p31 p20
    let p33 := of_not_ne (fun hu => k17 hu p23 p32)
    let p34 := fun hu => k163 p33 hu
    let p35 := of_not_ne (fun hu => k53 p34 hu p22)
    let p36 := fun hu => k78 hu p35
    let p37 := of_not_ne (fun hu => k285 hu p36 p33 p24)
    let p38 := fun hu => k216 hu p37
    let p39 := of_not_ne (fun hu => k35 p38 hu p24)
    let p40 := fun hu => k220 p39 hu
    let p41 := fun hu => k232 p37 hu
    let p42 := fun hu => k276 hu
    let p43 := of_not_ne (fun hu => k47 p41 p42 hu)
    let p44 := fun hu => k247 p43 hu
    k52 p3 p40 p44
  have k287 : c 25 = 0 → c 35 ≠ 0 → c 22 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k216 hu a0
    let p1 := of_not_ne (fun hu => k35 p0 hu a2)
    let p2 := fun hu => k220 p1 hu
    let p3 := fun hu => k232 a0 hu
    let p4 := fun hu => k276 hu
    let p5 := of_not_ne (fun hu => k47 p3 p4 hu)
    let p6 := fun hu => k247 p5 hu
    k52 a1 p2 p6
  have k288 : c 19 = 1 → c 15 ≠ 0 → c 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k202 a0 hu
    let p1 := of_not_ne (fun hu => k40 hu p0 a2)
    let p2 := fun hu => k183 hu p1
    let p3 := fun hu => k274 hu
    let p4 := fun hu => k178 hu a0
    let p5 := of_not_ne (fun hu => k23 a1 p4 hu)
    let p6 := fun hu => k176 p5 hu
    k25 p2 p3 p6
  have k289 : c 36 = 1 → c 12 ≠ 1 → c 42 = 2 → c 43 = 2 → c 44 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k268 hu
    let p1 := fun hu => k277 hu
    let p2 := fun hu => k269 hu
    let p3 := fun hu => k286 hu a2 a3 a4
    let p4 := of_not_ne (fun hu => k19 p2 p3 hu)
    let p5 := fun hu => k166 p4 hu
    let p6 := of_not_ne (fun hu => k48 hu p1 p5)
    let p7 := fun hu => k248 p6 hu
    let p8 := fun hu => k222 hu a3
    let p9 := fun hu => k287 hu p7 p8
    let p10 := fun hu => k78 hu a0
    let p11 := fun hu => k285 p9 p10 hu p8
    let p12 := of_not_ne (fun hu => k17 p11 a1 hu)
    let p13 := fun hu => k94 hu p12
    let p14 := of_not_ne (fun hu => k6 hu p0 p13)
    let p15 := fun hu => k95 p14 hu
    let p16 := fun hu => k237 hu a4
    let p17 := fun hu => k288 hu p15 p16
    let p18 := fun hu => k54 a0 hu
    let p19 := fun hu => k135 hu a4
    let p20 := fun hu => k282 hu p17 p7 p18 p8 p19
    let p21 := fun hu => k265 hu a2
    let p22 := of_not_ne (fun hu => k55 hu p20 p21)
    let p23 := fun hu => k206 hu p22
    let p24 := fun hu => k212 hu a4
    let p25 := of_not_ne (fun hu => k31 p23 hu p24)
    let p26 := fun hu => k81 hu p25
    let p27 := fun hu => k91 hu a2
    let p28 := of_not_ne (fun hu => k5 hu p26 p27)
    let p29 := fun hu => k83 p28 hu
    let p30 := fun hu => k270 hu
    let p31 := fun hu => k159 hu a2
    let p32 := fun hu => k267 hu a3
    let p33 := of_not_ne (fun hu => k283 p28 hu p31 p32 p16)
    let p34 := fun hu => k188 hu p33
    let p35 := of_not_ne (fun hu => k26 p30 p34 hu)
    let p36 := fun hu => k187 p35 hu
    let p37 := of_not_ne (fun hu => k33 p29 hu p36)
    let p38 := fun hu => k242 hu p6
    let p39 := fun hu => k243 hu a0
    let p40 := of_not_ne (fun hu => k44 p38 p39 hu)
    let p41 := fun hu => k205 hu p40
    let p42 := of_not_ne (fun hu => k29 hu p17 p41)
    let p43 := fun hu => k201 p42 hu
    let p44 := of_not_ne (fun hu => k40 p43 hu p16)
    let p45 := fun hu => k230 hu p44
    let p46 := fun hu => k275 hu
    let p47 := fun hu => k271 hu
    let p48 := fun hu => k256 p33 hu
    let p49 := of_not_ne (fun hu => k58 p47 p48 hu)
    let p50 := fun hu => k239 hu p49
    let p51 := of_not_ne (fun hu => k42 hu p46 p50)
    let p52 := fun hu => k226 hu p51
    k278 p37 p45 p52 p31
  have k290 : c 1 = 0 → c 11 ≠ 2 → c 38 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k83 a0 hu
    let p1 := fun hu => k270 hu
    let p2 := of_not_ne (fun hu => k283 a0 hu a1 a2 a3)
    let p3 := fun hu => k188 hu p2
    let p4 := of_not_ne (fun hu => k26 p1 p3 hu)
    let p5 := fun hu => k187 p4 hu
    let p6 := of_not_ne (fun hu => k33 p0 hu p5)
    let p7 := fun hu => k275 hu
    let p8 := fun hu => k271 hu
    let p9 := fun hu => k256 p2 hu
    let p10 := of_not_ne (fun hu => k58 p8 p9 hu)
    let p11 := fun hu => k239 hu p10
    let p12 := of_not_ne (fun hu => k42 hu p7 p11)
    let p13 := fun hu => k226 hu p12
    let p14 := of_not_ne (fun hu => k278 p6 hu p13 a1)
    let p15 := fun hu => k233 hu p12
    let p16 := of_not_ne (fun hu => k40 p15 hu a3)
    k230 p14 p16
  have k291 : c 42 = 2 → c 43 = 2 → c 44 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k159 hu a0
    let p1 := fun hu => k267 hu a1
    let p2 := fun hu => k237 hu a2
    let p3 := fun hu => k290 hu p0 p1 p2
    let p4 := fun hu => k91 hu a0
    let p5 := of_not_ne (fun hu => k5 p3 hu p4)
    let p6 := fun hu => k81 p5 hu
    let p7 := fun hu => k212 hu a2
    let p8 := of_not_ne (fun hu => k31 hu p6 p7)
    let p9 := fun hu => k206 p8 hu
    let p10 := fun hu => k265 hu a0
    let p11 := of_not_ne (fun hu => k55 p9 hu p10)
    let p12 := fun hu => k131 hu p11
    let p13 := fun hu => k135 hu a2
    let p14 := of_not_ne (fun hu => k11 hu p12 p13)
    let p15 := fun hu => k127 p14 hu
    let p16 := fun hu => k254 hu p11
    let p17 := fun hu => k262 hu a0
    let p18 := fun hu => k284 hu p15 p16 p17
    let p19 := fun hu => k277 hu
    let p20 := fun hu => k269 hu
    let p21 := fun hu => k286 hu a0 a1 a2
    let p22 := of_not_ne (fun hu => k19 p20 p21 hu)
    let p23 := fun hu => k166 p22 hu
    let p24 := of_not_ne (fun hu => k48 hu p19 p23)
    let p25 := fun hu => k248 p24 hu
    let p26 := fun hu => k222 hu a1
    let p27 := of_not_ne (fun hu => k282 p11 hu p25 p17 p26 p13)
    let p28 := of_not_ne (fun hu => k288 p27 hu p2)
    let p29 := fun hu => k24 p28 hu
    let p30 := fun hu => k280 hu p29 p15
    let p31 := of_not_ne (fun hu => k17 hu p18 p30)
    let p32 := fun hu => k289 hu p18 a0 a1 a2
    let p33 := of_not_ne (fun hu => k53 hu p32 p17)
    k163 p31 p33
  have k292 : c 36 ≠ 2 → c 35 ≠ 0 → c 36 ≠ 0 → c 37 ≠ 0 → c 22 ≠ 2 → c 44 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k53 a2 hu a0)
    let p1 := fun hu => k251 hu p0
    let p2 := fun hu => k268 hu
    let p3 := fun hu => k287 hu a1 a4
    let p4 := fun hu => k78 hu p0
    let p5 := fun hu => k285 p3 p4 hu a4
    let p6 := fun hu => k164 hu p0
    let p7 := of_not_ne (fun hu => k17 p5 p6 hu)
    let p8 := fun hu => k94 hu p7
    let p9 := of_not_ne (fun hu => k6 hu p2 p8)
    let p10 := fun hu => k95 p9 hu
    let p11 := fun hu => k237 hu a5
    let p12 := fun hu => k288 hu p10 p11
    let p13 := fun hu => k135 hu a5
    let p14 := fun hu => k282 hu p12 a1 a0 a4 p13
    let p15 := of_not_ne (fun hu => k55 a3 p14 hu)
    let p16 := fun hu => k255 hu p15
    let p17 := of_not_ne (fun hu => k49 hu p1 p16)
    let p18 := fun hu => k244 hu p17
    let p19 := fun hu => k162 p7 hu
    let p20 := of_not_ne (fun hu => k45 p18 hu p19)
    let p21 := fun hu => k128 hu p20
    let p22 := of_not_ne (fun hu => k11 hu p21 p13)
    let p23 := of_not_ne (fun hu => k280 p7 hu p18)
    let p24 := fun hu => k179 p23 hu
    let p25 := of_not_ne (fun hu => k29 hu p12 p24)
    k125 p22 p25
  have k293 : c 35 ≠ 0 → c 40 ≠ 1 → c 36 ≠ 0 → c 37 ≠ 0 → c 43 = 2 → c 44 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k222 hu a4
    let p1 := fun hu => k287 hu a0 p0
    let p2 := of_not_ne (fun hu => k292 hu a0 a2 a3 p0 a5)
    let p3 := fun hu => k259 p2 hu
    let p4 := of_not_ne (fun hu => k59 hu a1 p3)
    let p5 := fun hu => k170 hu p4
    let p6 := fun hu => k174 hu a4
    let p7 := of_not_ne (fun hu => k20 p5 hu p6)
    let p8 := fun hu => k72 hu p7
    let p9 := fun hu => k79 hu p2
    let p10 := of_not_ne (fun hu => k2 hu p8 p9)
    let p11 := fun hu => k74 p10 hu
    let p12 := of_not_ne (fun hu => k35 p11 hu p0)
    let p13 := fun hu => k217 p12 hu
    let p14 := fun hu => k68 p10 hu
    let p15 := fun hu => k285 p1 p8 hu p0
    let p16 := fun hu => k165 hu p2
    let p17 := of_not_ne (fun hu => k17 p15 hu p16)
    let p18 := fun hu => k107 hu p17
    let p19 := of_not_ne (fun hu => k8 p14 p18 hu)
    let p20 := fun hu => k110 p19 hu
    k39 p1 p13 p20
  have k294 : c 35 = 0 → c 8 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k269 hu
    let p1 := fun hu => k120 hu a0
    let p2 := of_not_ne (fun hu => k10 p1 hu a1)
    let p3 := fun hu => k118 p2 hu
    let p4 := fun hu => k248 hu a0
    let p5 := fun hu => k277 hu
    let p6 := of_not_ne (fun hu => k48 p4 p5 hu)
    let p7 := fun hu => k166 hu p6
    k19 p0 p3 p7
  have k295 : c 23 ≠ 0 → c 21 = 1 → c 11 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k278 a1 hu a0 a2)
    let p1 := fun hu => k230 p0 hu
    let p2 := of_not_ne (fun hu => k40 hu p1 a3)
    let p3 := fun hu => k275 hu
    let p4 := fun hu => k214 a1 hu
    let p5 := of_not_ne (fun hu => k37 a0 p4 hu)
    let p6 := fun hu => k227 p5 hu
    let p7 := of_not_ne (fun hu => k42 hu p3 p6)
    k233 p2 p7
  have k296 : c 21 = 1 → c 11 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k271 hu
    let p1 := of_not_ne (fun hu => k295 hu a0 a1 a2)
    let p2 := fun hu => k228 p1 hu
    let p3 := fun hu => k270 hu
    let p4 := fun hu => k186 hu a0
    let p5 := of_not_ne (fun hu => k26 p3 p4 hu)
    let p6 := fun hu => k189 p5 hu
    let p7 := of_not_ne (fun hu => k51 p2 hu p6)
    let p8 := fun hu => k256 p7 hu
    let p9 := fun hu => k226 p1 hu
    let p10 := fun hu => k275 hu
    let p11 := of_not_ne (fun hu => k42 p9 p10 hu)
    let p12 := fun hu => k239 p11 hu
    k58 p0 p8 p12
  have k297 : c 42 = 0 → c 37 ≠ 0 → c 11 ≠ 2 → c 43 = 2 → c 44 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k121 hu a3
    let p1 := fun hu => k294 hu p0
    let p2 := fun hu => k157 hu a0
    let p3 := of_not_ne (fun hu => k15 p2 hu a2)
    let p4 := fun hu => k155 p3 hu
    let p5 := fun hu => k260 hu a0
    k293 p1 p4 p5 a1 a3 a4
  have k298 : c 42 = 1 → c 21 ≠ 1 → c 1 ≠ 0 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k158 hu a0
    let p1 := of_not_ne (fun hu => k15 hu p0 a3)
    let p2 := fun hu => k148 p1 hu
    let p3 := fun hu => k90 hu a0
    let p4 := of_not_ne (fun hu => k5 a2 p3 hu)
    let p5 := fun hu => k85 p4 hu
    k33 p2 a1 p5
  have k299 : c 11 ≠ 2 → c 43 = 2 → c 44 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k237 hu a2
    let p1 := fun hu => k296 hu a0 p0
    let p2 := fun hu => k267 hu a1
    let p3 := fun hu => k290 hu a0 p2 p0
    let p4 := fun hu => k298 hu p1 p3 a0
    let p5 := fun hu => k291 hu a1 a2
    let p6 := of_not_ne (fun hu => k64 hu p4 p5)
    let p7 := fun hu => k263 hu p6
    k297 p6 p7 a0 a1 a2
  have k300 : c 24 = 1 → c 21 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k270 hu
    let p1 := fun hu => k224 hu a0
    let p2 := fun hu => k230 a0 hu
    let p3 := of_not_ne (fun hu => k40 hu p2 a2)
    let p4 := fun hu => k233 p3 hu
    let p5 := fun hu => k275 hu
    let p6 := of_not_ne (fun hu => k42 p4 p5 hu)
    let p7 := fun hu => k227 hu p6
    let p8 := of_not_ne (fun hu => k37 hu p1 p7)
    let p9 := fun hu => k213 hu p8
    let p10 := of_not_ne (fun hu => k33 p9 hu a1)
    let p11 := fun hu => k186 hu p10
    let p12 := fun hu => k228 p8 hu
    let p13 := fun hu => k271 hu
    let p14 := fun hu => k239 p6 hu
    let p15 := of_not_ne (fun hu => k58 p13 hu p14)
    let p16 := fun hu => k256 hu p15
    let p17 := of_not_ne (fun hu => k51 p12 p16 hu)
    let p18 := fun hu => k189 hu p17
    k26 p0 p11 p18
  have k301 : c 43 = 2 → c 44 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k121 hu a0
    let p1 := fun hu => k294 hu p0
    let p2 := fun hu => k222 hu a0
    let p3 := fun hu => k287 hu p1 p2
    let p4 := of_not_ne (fun hu => k299 hu a0 a1)
    let p5 := fun hu => k150 p4 hu
    let p6 := fun hu => k237 hu a1
    let p7 := fun hu => k300 hu p5 p6
    let p8 := fun hu => k153 p4 hu
    let p9 := of_not_ne (fun hu => k38 hu p7 p8)
    let p10 := fun hu => k192 hu p9
    let p11 := fun hu => k200 hu a1
    let p12 := of_not_ne (fun hu => k27 p10 hu p11)
    let p13 := fun hu => k196 p12 hu
    let p14 := fun hu => k156 p4 hu
    let p15 := of_not_ne (fun hu => k59 hu p13 p14)
    let p16 := fun hu => k170 hu p15
    let p17 := fun hu => k174 hu a0
    let p18 := of_not_ne (fun hu => k20 p16 hu p17)
    let p19 := fun hu => k72 hu p18
    let p20 := fun hu => k257 hu p15
    let p21 := of_not_ne (fun hu => k293 p1 p13 p20 hu a0 a1)
    let p22 := fun hu => k263 p21 hu
    let p23 := fun hu => k291 hu a0 a1
    let p24 := of_not_ne (fun hu => k64 p22 hu p23)
    let p25 := fun hu => k261 hu p24
    let p26 := of_not_ne (fun hu => k53 p20 p25 hu)
    let p27 := fun hu => k79 hu p26
    let p28 := of_not_ne (fun hu => k2 hu p19 p27)
    let p29 := fun hu => k74 p28 hu
    let p30 := of_not_ne (fun hu => k35 p29 hu p2)
    let p31 := fun hu => k217 p30 hu
    let p32 := fun hu => k68 p28 hu
    let p33 := fun hu => k285 p3 p19 hu p2
    let p34 := fun hu => k165 hu p26
    let p35 := of_not_ne (fun hu => k17 p33 hu p34)
    let p36 := fun hu => k107 hu p35
    let p37 := of_not_ne (fun hu => k8 p32 p36 hu)
    let p38 := fun hu => k110 p37 hu
    k39 p3 p31 p38
  have k302 : c 11 = 2 → c 44 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k150 a0 hu
    let p1 := fun hu => k237 hu a1
    let p2 := fun hu => k300 hu p0 p1
    let p3 := fun hu => k153 a0 hu
    let p4 := of_not_ne (fun hu => k38 hu p2 p3)
    let p5 := fun hu => k192 hu p4
    let p6 := fun hu => k200 hu a1
    let p7 := of_not_ne (fun hu => k27 p5 hu p6)
    let p8 := fun hu => k140 hu p7
    let p9 := fun hu => k196 p7 hu
    let p10 := fun hu => k156 a0 hu
    let p11 := of_not_ne (fun hu => k59 hu p9 p10)
    let p12 := fun hu => k170 hu p11
    let p13 := fun hu => k272 hu
    let p14 := fun hu => k301 hu a1
    let p15 := of_not_ne (fun hu => k66 p13 hu p14)
    let p16 := fun hu => k173 hu p15
    let p17 := of_not_ne (fun hu => k20 p12 p16 hu)
    let p18 := fun hu => k138 hu p17
    let p19 := of_not_ne (fun hu => k14 hu p8 p18)
    let p20 := fun hu => k142 p19 hu
    let p21 := fun hu => k212 hu a1
    let p22 := of_not_ne (fun hu => k31 p20 hu p21)
    let p23 := fun hu => k81 hu p22
    let p24 := fun hu => k145 p19 hu
    let p25 := fun hu => k266 hu p15
    let p26 := of_not_ne (fun hu => k57 p24 p25 hu)
    let p27 := fun hu => k88 hu p26
    let p28 := of_not_ne (fun hu => k5 hu p23 p27)
    let p29 := fun hu => k83 p28 hu
    let p30 := fun hu => k270 hu
    let p31 := fun hu => k191 hu p26
    let p32 := of_not_ne (fun hu => k26 p30 hu p31)
    let p33 := fun hu => k186 p32 hu
    k33 p29 p33 p0
  have k303 : c 10 = 0 → c 1 ≠ 0 → c 44 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k142 a0 hu
    let p1 := fun hu => k212 hu a2
    let p2 := of_not_ne (fun hu => k31 p0 hu p1)
    let p3 := fun hu => k81 hu p2
    let p4 := of_not_ne (fun hu => k5 a1 p3 hu)
    let p5 := fun hu => k145 a0 hu
    let p6 := fun hu => k272 hu
    let p7 := fun hu => k301 hu a2
    let p8 := of_not_ne (fun hu => k66 p6 hu p7)
    let p9 := fun hu => k266 hu p8
    let p10 := of_not_ne (fun hu => k57 p5 p9 hu)
    k88 p4 p10
  have k304 : c 12 = 0 → c 36 ≠ 2 → c 0 ≠ 0 → c 22 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k163 a0 hu
    let p1 := of_not_ne (fun hu => k53 p0 hu a1)
    let p2 := fun hu => k78 hu p1
    let p3 := of_not_ne (fun hu => k2 a2 p2 hu)
    let p4 := fun hu => k76 p3 hu
    let p5 := of_not_ne (fun hu => k35 hu a3 p4)
    let p6 := fun hu => k70 p3 hu
    let p7 := of_not_ne (fun hu => k279 a0 p6 hu)
    k216 p5 p7
  have k305 : c 36 ≠ 0 → c 37 ≠ 0 → c 36 ≠ 2 → c 0 ≠ 0 → c 44 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k301 hu a4
    let p2 := of_not_ne (fun hu => k66 p0 hu p1)
    let p3 := fun hu => k221 hu p2
    let p4 := of_not_ne (fun hu => k53 a0 hu a2)
    let p5 := fun hu => k78 hu p4
    let p6 := of_not_ne (fun hu => k2 a3 p5 hu)
    let p7 := fun hu => k76 p6 hu
    let p8 := of_not_ne (fun hu => k35 hu p3 p7)
    let p9 := of_not_ne (fun hu => k292 a2 hu a0 a1 p7 a4)
    k219 p8 p9
  have k306 : c 37 = 1 → c 12 ≠ 0 → c 36 ≠ 2 → c 19 ≠ 1 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k131 hu a0
    let p1 := of_not_ne (fun hu => k11 hu p0 a4)
    let p2 := fun hu => k127 p1 hu
    let p3 := fun hu => k254 hu a0
    let p4 := fun hu => k284 hu p2 p3 a2
    let p5 := of_not_ne (fun hu => k17 a1 p4 hu)
    let p6 := fun hu => k125 p1 hu
    let p7 := of_not_ne (fun hu => k29 p6 a3 hu)
    let p8 := fun hu => k179 hu p7
    k280 p5 p8 p2
  have k307 : c 37 ≠ 0 → c 37 ≠ 1 → c 36 ≠ 2 → c 0 ≠ 0 → c 42 ≠ 1 → c 44 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k305 hu a0 a2 a3 a5)
    let p1 := of_not_ne (fun hu => k55 a0 a1 hu)
    let p2 := fun hu => k265 p1 hu
    let p3 := of_not_ne (fun hu => k64 hu a4 p2)
    k260 p0 p3
  have k308 : c 37 = 0 → c 42 ≠ 1 → c 1 ≠ 0 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k206 hu a0
    let p1 := of_not_ne (fun hu => k31 p0 hu a3)
    let p2 := fun hu => k81 hu p1
    let p3 := fun hu => k263 a0 hu
    let p4 := of_not_ne (fun hu => k64 p3 a1 hu)
    let p5 := fun hu => k91 hu p4
    k5 a2 p2 p5
  have k309 : c 0 ≠ 0 → c 36 ≠ 2 → c 1 ≠ 0 → c 44 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k301 hu a3
    let p2 := of_not_ne (fun hu => k66 p0 hu p1)
    let p3 := fun hu => k221 hu p2
    let p4 := fun hu => k304 hu a1 a0 p3
    let p5 := fun hu => k302 hu a3
    let p6 := fun hu => k237 hu a3
    let p7 := fun hu => k296 hu p5 p6
    let p8 := fun hu => k298 hu p7 a2 p5
    let p9 := fun hu => k212 hu a3
    let p10 := fun hu => k308 hu p8 a2 p9
    let p11 := of_not_ne (fun hu => k307 p10 hu a1 a0 p8 a3)
    let p12 := fun hu => k131 hu p11
    let p13 := fun hu => k135 hu a3
    let p14 := of_not_ne (fun hu => k11 hu p12 p13)
    let p15 := fun hu => k127 p14 hu
    let p16 := fun hu => k254 hu p11
    let p17 := fun hu => k284 hu p15 p16 a1
    let p18 := of_not_ne (fun hu => k17 p4 p17 hu)
    let p19 := of_not_ne (fun hu => k306 p11 p4 a1 hu p13)
    let p20 := of_not_ne (fun hu => k288 p19 hu p6)
    let p21 := fun hu => k24 p20 hu
    k280 p18 p21 p15
  have k310 : c 14 = 2 → c 10 ≠ 0 → c 40 ≠ 1 → c 18 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k172 a0 hu
    let p1 := of_not_ne (fun hu => k59 hu a2 p0)
    let p2 := fun hu => k195 hu p1
    let p3 := fun hu => k138 hu a0
    let p4 := of_not_ne (fun hu => k14 a1 hu p3)
    let p5 := fun hu => k140 p4 hu
    k27 p2 p5 a3
  have k311 : c 40 = 2 → c 1 ≠ 0 → c 44 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k259 hu a0
    let p1 := of_not_ne (fun hu => k309 hu p0 a1 a2)
    let p2 := fun hu => k71 p1 hu
    let p3 := fun hu => k272 hu
    let p4 := fun hu => k301 hu a2
    let p5 := of_not_ne (fun hu => k66 p3 hu p4)
    let p6 := fun hu => k173 hu p5
    let p7 := fun hu => k172 hu a0
    k20 p2 p6 p7
  have k312 : c 14 = 0 → c 1 ≠ 0 → c 44 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k170 a0 hu
    let p1 := fun hu => k311 hu a1 a2
    let p2 := of_not_ne (fun hu => k59 p0 hu p1)
    let p3 := fun hu => k155 hu p2
    let p4 := fun hu => k302 hu a2
    let p5 := of_not_ne (fun hu => k15 hu p3 p4)
    let p6 := fun hu => k237 hu a2
    let p7 := fun hu => k296 hu p4 p6
    let p8 := fun hu => k298 hu p7 a1 p4
    let p9 := fun hu => k71 hu a0
    let p10 := of_not_ne (fun hu => k309 p9 hu a1 a2)
    let p11 := fun hu => k262 p10 hu
    let p12 := of_not_ne (fun hu => k64 hu p8 p11)
    k157 p5 p12
  have k313 : c 1 ≠ 0 → c 44 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k312 hu a0 a1
    let p1 := fun hu => k272 hu
    let p2 := fun hu => k301 hu a1
    let p3 := of_not_ne (fun hu => k66 p1 hu p2)
    let p4 := fun hu => k173 hu p3
    let p5 := of_not_ne (fun hu => k20 p0 p4 hu)
    let p6 := fun hu => k303 hu a0 a1
    let p7 := fun hu => k200 hu a1
    let p8 := of_not_ne (fun hu => k310 p5 p6 hu p7)
    let p9 := fun hu => k155 hu p8
    let p10 := fun hu => k302 hu a1
    let p11 := of_not_ne (fun hu => k15 hu p9 p10)
    let p12 := fun hu => k157 p11 hu
    let p13 := fun hu => k237 hu a1
    let p14 := fun hu => k296 hu p10 p13
    let p15 := fun hu => k298 hu p14 a0 p10
    let p16 := of_not_ne (fun hu => k64 p12 p15 hu)
    let p17 := fun hu => k262 hu p16
    let p18 := of_not_ne (fun hu => k309 hu p17 a0 a1)
    let p19 := fun hu => k258 hu p8
    let p20 := of_not_ne (fun hu => k53 hu p19 p17)
    k77 p18 p20
  have k314 : c 44 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k313 hu a0)
    let p1 := fun hu => k80 p0 hu
    let p2 := fun hu => k212 hu a0
    let p3 := of_not_ne (fun hu => k31 p1 hu p2)
    let p4 := fun hu => k143 hu p3
    let p5 := fun hu => k302 hu a0
    let p6 := fun hu => k237 hu a0
    let p7 := of_not_ne (fun hu => k290 p0 p5 hu p6)
    let p8 := fun hu => k147 hu p7
    let p9 := of_not_ne (fun hu => k14 hu p4 p8)
    let p10 := fun hu => k139 p9 hu
    let p11 := fun hu => k200 hu a0
    let p12 := of_not_ne (fun hu => k27 p10 hu p11)
    let p13 := fun hu => k196 p12 hu
    let p14 := fun hu => k136 p9 hu
    let p15 := fun hu => k272 hu
    let p16 := fun hu => k301 hu a0
    let p17 := of_not_ne (fun hu => k66 p15 hu p16)
    let p18 := fun hu => k173 hu p17
    let p19 := of_not_ne (fun hu => k20 p14 p18 hu)
    let p20 := fun hu => k172 p19 hu
    let p21 := of_not_ne (fun hu => k59 hu p13 p20)
    let p22 := fun hu => k257 hu p21
    let p23 := fun hu => k89 p0 hu
    let p24 := fun hu => k154 hu p21
    let p25 := of_not_ne (fun hu => k15 p24 hu p5)
    let p26 := fun hu => k158 p25 hu
    let p27 := of_not_ne (fun hu => k64 p23 p26 hu)
    let p28 := fun hu => k262 hu p27
    let p29 := of_not_ne (fun hu => k53 p22 hu p28)
    let p30 := fun hu => k78 hu p29
    let p31 := fun hu => k73 hu p19
    let p32 := of_not_ne (fun hu => k2 hu p30 p31)
    let p33 := fun hu => k68 p32 hu
    let p34 := fun hu => k207 p3 hu
    let p35 := fun hu => k265 hu p27
    let p36 := of_not_ne (fun hu => k55 hu p34 p35)
    let p37 := fun hu => k253 hu p36
    let p38 := fun hu => k251 hu p29
    let p39 := of_not_ne (fun hu => k49 p37 p38 hu)
    let p40 := fun hu => k113 hu p39
    let p41 := of_not_ne (fun hu => k8 p33 hu p40)
    let p42 := fun hu => k109 p41 hu
    let p43 := fun hu => k74 p32 hu
    let p44 := fun hu => k221 hu p17
    let p45 := of_not_ne (fun hu => k35 p43 p44 hu)
    let p46 := fun hu => k218 p45 hu
    let p47 := of_not_ne (fun hu => k39 hu p42 p46)
    let p48 := fun hu => k104 hu p47
    let p49 := fun hu => k273 hu
    let p50 := fun hu => k122 hu p9
    let p51 := fun hu => k135 hu a0
    let p52 := of_not_ne (fun hu => k11 p50 hu p51)
    let p53 := fun hu => k128 p52 hu
    let p54 := fun hu => k246 hu p39
    let p55 := of_not_ne (fun hu => k45 hu p53 p54)
    let p56 := fun hu => k160 hu p55
    let p57 := fun hu => k164 hu p29
    let p58 := of_not_ne (fun hu => k17 p56 p57 hu)
    let p59 := fun hu => k103 hu p58
    k7 p48 p49 p59
  have k315 : c 33 = 2 → c 26 ≠ 0 → c 9 ≠ 0 → c 25 ≠ 2 → c 12 ≠ 1 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k113 hu a0
    let p1 := of_not_ne (fun hu => k8 a5 hu p0)
    let p2 := fun hu => k109 p1 hu
    let p3 := of_not_ne (fun hu => k39 hu p2 a3)
    let p4 := fun hu => k104 hu p3
    let p5 := fun hu => k273 hu
    let p6 := of_not_ne (fun hu => k7 p4 p5 hu)
    let p7 := fun hu => k103 p6 hu
    let p8 := of_not_ne (fun hu => k17 hu a4 p7)
    let p9 := fun hu => k160 p8 hu
    let p10 := fun hu => k246 hu a0
    let p11 := of_not_ne (fun hu => k45 p9 hu p10)
    let p12 := fun hu => k181 hu p11
    let p13 := fun hu => k93 hu p8
    let p14 := fun hu => k268 hu
    let p15 := of_not_ne (fun hu => k6 p13 p14 hu)
    let p16 := fun hu => k96 p15 hu
    let p17 := of_not_ne (fun hu => k23 hu p12 p16)
    let p18 := fun hu => k177 p17 hu
    let p19 := fun hu => k128 hu p11
    let p20 := of_not_ne (fun hu => k11 a2 p19 hu)
    let p21 := fun hu => k126 p20 hu
    let p22 := of_not_ne (fun hu => k29 p18 hu p21)
    let p23 := fun hu => k202 p22 hu
    let p24 := fun hu => k175 p17 hu
    let p25 := fun hu => k274 hu
    let p26 := of_not_ne (fun hu => k25 p24 p25 hu)
    let p27 := fun hu => k184 p26 hu
    k40 a1 p23 p27
  have k316 : c 15 = 0 → c 19 ≠ 2 → c 26 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k177 a0 hu
    let p1 := of_not_ne (fun hu => k29 p0 hu a1)
    let p2 := fun hu => k202 p1 hu
    let p3 := fun hu => k175 a0 hu
    let p4 := fun hu => k274 hu
    let p5 := of_not_ne (fun hu => k25 p3 p4 hu)
    let p6 := fun hu => k184 p5 hu
    k40 a2 p2 p6
  have k317 : c 12 = 2 → c 25 ≠ 2 → c 6 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k273 hu
    let p1 := fun hu => k103 hu a0
    let p2 := of_not_ne (fun hu => k7 hu p0 p1)
    let p3 := fun hu => k104 p2 hu
    let p4 := fun hu => k108 hu a0
    let p5 := of_not_ne (fun hu => k8 a2 hu p4)
    let p6 := fun hu => k109 p5 hu
    k39 p3 p6 a1
  have k318 : c 26 = 0 → c 18 ≠ 0 → c 24 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k235 a0 hu
    let p1 := fun hu => k314 hu
    let p2 := of_not_ne (fun hu => k67 p0 hu p1)
    let p3 := fun hu => k199 hu p2
    let p4 := fun hu => k229 hu a0
    let p5 := of_not_ne (fun hu => k38 p4 a2 hu)
    let p6 := fun hu => k194 hu p5
    k27 a1 p3 p6
  have k319 : c 9 = 2 → c 26 ≠ 0 → c 15 ≠ 2 → c 30 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k126 a0 hu
    let p1 := fun hu => k316 hu p0 a1
    let p2 := of_not_ne (fun hu => k23 p1 hu a2)
    let p3 := fun hu => k129 a0 hu
    let p4 := of_not_ne (fun hu => k45 a3 hu p3)
    k181 p2 p4
  have k320 : c 15 = 1 → c 9 ≠ 2 → c 26 ≠ 0 → c 30 ≠ 0 → c 37 ≠ 2 → c 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k181 a0 hu
    let p1 := of_not_ne (fun hu => k45 a3 p0 hu)
    let p2 := fun hu => k246 p1 hu
    let p3 := of_not_ne (fun hu => k49 hu a5 p2)
    let p4 := fun hu => k253 p3 hu
    let p5 := of_not_ne (fun hu => k55 p4 hu a4)
    let p6 := fun hu => k131 hu p5
    let p7 := of_not_ne (fun hu => k11 hu p6 a1)
    let p8 := fun hu => k133 p7 hu
    let p9 := fun hu => k314 hu
    let p10 := of_not_ne (fun hu => k67 p8 hu p9)
    let p11 := fun hu => k236 hu p10
    let p12 := fun hu => k125 p7 hu
    let p13 := fun hu => k178 a0 hu
    let p14 := of_not_ne (fun hu => k29 p12 p13 hu)
    let p15 := fun hu => k203 p14 hu
    k40 a2 p11 p15
  have k321 : c 11 = 1 → c 37 ≠ 2 → c 40 ≠ 1 → c 33 ≠ 1 → c 12 ≠ 1 → c 22 ≠ 0 → c 6 ≠ 0 → c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k86 a8 hu
    let p2 := fun hu => k270 hu
    let p3 := fun hu => k83 a8 hu
    let p4 := fun hu => k149 a0 hu
    let p5 := of_not_ne (fun hu => k33 p3 p4 hu)
    let p6 := fun hu => k187 hu p5
    let p7 := of_not_ne (fun hu => k26 p2 hu p6)
    let p8 := fun hu => k190 p7 hu
    let p9 := of_not_ne (fun hu => k57 p1 p8 hu)
    let p10 := fun hu => k267 p9 hu
    let p11 := of_not_ne (fun hu => k66 p0 hu p10)
    let p12 := fun hu => k173 hu p11
    let p13 := of_not_ne (fun hu => k20 a7 p12 hu)
    let p14 := fun hu => k172 p13 hu
    let p15 := of_not_ne (fun hu => k59 hu a2 p14)
    let p16 := fun hu => k195 hu p15
    let p17 := fun hu => k152 a0 hu
    let p18 := fun hu => k318 hu p16 p17
    let p19 := fun hu => k221 hu p11
    let p20 := of_not_ne (fun hu => k35 a5 p19 hu)
    let p21 := fun hu => k218 p20 hu
    let p22 := fun hu => k317 hu p21 a6
    let p23 := of_not_ne (fun hu => k17 hu a4 p22)
    let p24 := fun hu => k93 hu p23
    let p25 := fun hu => k268 hu
    let p26 := of_not_ne (fun hu => k6 p24 p25 hu)
    let p27 := fun hu => k96 p26 hu
    let p28 := fun hu => k160 p23 hu
    let p29 := fun hu => k319 hu p18 p27 p28
    let p30 := fun hu => k320 hu p29 p18 p28 a1 a3
    let p31 := of_not_ne (fun hu => k23 hu p30 p27)
    let p32 := fun hu => k175 p31 hu
    let p33 := fun hu => k274 hu
    let p34 := of_not_ne (fun hu => k25 p32 p33 hu)
    let p35 := fun hu => k184 p34 hu
    let p36 := of_not_ne (fun hu => k40 p18 hu p35)
    let p37 := fun hu => k236 p36 hu
    let p38 := fun hu => k314 hu
    let p39 := of_not_ne (fun hu => k67 hu p37 p38)
    let p40 := fun hu => k133 hu p39
    let p41 := fun hu => k315 hu p18 p40 p21 a4 a6
    let p42 := of_not_ne (fun hu => k49 hu a3 p41)
    let p43 := fun hu => k253 p42 hu
    let p44 := of_not_ne (fun hu => k11 p40 hu p29)
    let p45 := fun hu => k131 p44 hu
    k55 p43 p45 a1
  have k322 : c 0 = 0 → c 36 ≠ 2 → c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k80 a3 hu
    let p1 := fun hu => k89 a3 hu
    let p2 := fun hu => k77 a0 hu
    let p3 := of_not_ne (fun hu => k53 p2 hu a1)
    let p4 := fun hu => k261 p3 hu
    let p5 := of_not_ne (fun hu => k64 p1 p4 hu)
    let p6 := fun hu => k265 hu p5
    let p7 := fun hu => k258 p3 hu
    let p8 := fun hu => k251 hu p3
    let p9 := fun hu => k164 hu p3
    let p10 := fun hu => k74 a0 hu
    let p11 := fun hu => k68 a0 hu
    let p12 := fun hu => k321 hu p6 p7 p8 p9 p10 p11 a2 a3
    let p13 := fun hu => k159 hu p5
    let p14 := of_not_ne (fun hu => k15 hu p12 p13)
    let p15 := fun hu => k151 p14 hu
    let p16 := fun hu => k272 hu
    let p17 := fun hu => k154 p14 hu
    let p18 := of_not_ne (fun hu => k59 p17 p7 hu)
    let p19 := fun hu => k172 hu p18
    let p20 := of_not_ne (fun hu => k20 a2 hu p19)
    let p21 := fun hu => k173 p20 hu
    let p22 := of_not_ne (fun hu => k66 p16 p21 hu)
    let p23 := fun hu => k267 hu p22
    let p24 := of_not_ne (fun hu => k290 a3 p13 p23 hu)
    let p25 := fun hu => k231 hu p24
    let p26 := of_not_ne (fun hu => k38 p15 hu p25)
    let p27 := fun hu => k193 hu p26
    let p28 := fun hu => k197 hu p18
    let p29 := of_not_ne (fun hu => k27 hu p27 p28)
    let p30 := fun hu => k198 p29 hu
    let p31 := fun hu => k314 hu
    let p32 := of_not_ne (fun hu => k67 p30 hu p31)
    let p33 := fun hu => k211 hu p32
    let p34 := fun hu => k139 hu p29
    let p35 := fun hu => k137 hu p20
    let p36 := of_not_ne (fun hu => k14 p34 p35 hu)
    let p37 := fun hu => k144 p36 hu
    k31 p0 p33 p37
  have k323 : c 23 = 0 → c 12 ≠ 0 → c 34 ≠ 1 → c 41 ≠ 2 → c 37 ≠ 2 → c 26 ≠ 1 → c 9 ≠ 1 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k226 a0 hu
    let p1 := fun hu => k275 hu
    let p2 := of_not_ne (fun hu => k42 p0 p1 hu)
    let p3 := fun hu => k234 hu p2
    let p4 := of_not_ne (fun hu => k40 hu a5 p3)
    let p5 := fun hu => k201 hu p4
    let p6 := fun hu => k269 hu
    let p7 := fun hu => k228 a0 hu
    let p8 := of_not_ne (fun hu => k51 p7 a2 hu)
    let p9 := fun hu => k168 hu p8
    let p10 := of_not_ne (fun hu => k19 p6 hu p9)
    let p11 := fun hu => k169 p10 hu
    let p12 := of_not_ne (fun hu => k63 hu p11 a3)
    let p13 := fun hu => k240 hu p12
    let p14 := fun hu => k238 p2 hu
    let p15 := of_not_ne (fun hu => k43 p13 hu p14)
    let p16 := fun hu => k204 hu p15
    let p17 := of_not_ne (fun hu => k29 p5 p16 hu)
    let p18 := fun hu => k126 hu p17
    let p19 := of_not_ne (fun hu => k11 hu a6 p18)
    let p20 := fun hu => k306 hu a1 a7 p16 p18
    let p21 := of_not_ne (fun hu => k55 hu p20 a4)
    k130 p19 p21
  have k324 : c 19 = 2 → c 12 ≠ 0 → c 37 ≠ 2 → c 9 ≠ 1 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k126 hu a0
    let p1 := of_not_ne (fun hu => k11 hu a3 p0)
    let p2 := fun hu => k30 hu a0
    let p3 := fun hu => k306 hu a1 a4 p2 p0
    let p4 := of_not_ne (fun hu => k55 hu p3 a2)
    k130 p1 p4
  have k325 : c 18 = 0 → c 36 ≠ 2 → c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k198 a0 hu
    let p1 := fun hu => k314 hu
    let p2 := of_not_ne (fun hu => k67 p0 hu p1)
    let p3 := fun hu => k134 hu p2
    let p4 := fun hu => k236 hu p2
    let p5 := fun hu => k192 a0 hu
    let p6 := fun hu => k322 hu a1 a2 a3
    let p7 := fun hu => k139 hu a0
    let p8 := fun hu => k80 a3 hu
    let p9 := fun hu => k211 hu p2
    let p10 := of_not_ne (fun hu => k31 p8 p9 hu)
    let p11 := fun hu => k144 hu p10
    let p12 := of_not_ne (fun hu => k14 p7 hu p11)
    let p13 := fun hu => k137 p12 hu
    let p14 := of_not_ne (fun hu => k20 a2 p13 hu)
    let p15 := fun hu => k73 hu p14
    let p16 := of_not_ne (fun hu => k2 p6 hu p15)
    let p17 := fun hu => k75 p16 hu
    let p18 := fun hu => k304 hu a1 p6 p17
    let p19 := fun hu => k270 hu
    let p20 := fun hu => k86 a3 hu
    let p21 := fun hu => k146 p12 hu
    let p22 := of_not_ne (fun hu => k57 p20 p21 hu)
    let p23 := fun hu => k191 hu p22
    let p24 := of_not_ne (fun hu => k26 p19 hu p23)
    let p25 := fun hu => k188 p24 hu
    let p26 := fun hu => k209 p10 hu
    let p27 := fun hu => k208 p10 hu
    let p28 := fun hu => k323 hu p18 p25 p26 p27 p4 p3 a1
    let p29 := fun hu => k83 a3 hu
    let p30 := fun hu => k186 p24 hu
    let p31 := of_not_ne (fun hu => k33 p29 p30 hu)
    let p32 := fun hu => k215 p31 hu
    let p33 := of_not_ne (fun hu => k37 p28 hu p32)
    let p34 := fun hu => k224 p33 hu
    let p35 := of_not_ne (fun hu => k38 p5 p34 hu)
    let p36 := fun hu => k231 p35 hu
    let p37 := of_not_ne (fun hu => k40 hu p4 p36)
    let p38 := fun hu => k201 hu p37
    let p39 := fun hu => k324 hu p18 p27 p3 a1
    let p40 := of_not_ne (fun hu => k29 p38 hu p39)
    let p41 := of_not_ne (fun hu => k288 p40 hu p36)
    let p42 := fun hu => k180 p41 hu
    let p43 := fun hu => k183 hu p37
    let p44 := fun hu => k274 hu
    let p45 := of_not_ne (fun hu => k25 p43 p44 hu)
    let p46 := fun hu => k176 hu p45
    let p47 := fun hu => k280 hu p46 p42
    let p48 := of_not_ne (fun hu => k17 p18 hu p47)
    let p49 := fun hu => k161 p48 hu
    let p50 := of_not_ne (fun hu => k45 p42 p49 hu)
    let p51 := fun hu => k129 hu p50
    let p52 := of_not_ne (fun hu => k11 hu p3 p51)
    let p53 := of_not_ne (fun hu => k284 p48 p42 hu a1)
    let p54 := fun hu => k254 p53 hu
    let p55 := of_not_ne (fun hu => k55 hu p54 p27)
    k130 p52 p55
  have k326 : c 9 = 0 → c 12 ≠ 0 → c 44 = 1 → c 36 ≠ 2 → c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k322 hu a3 a4 a5
    let p1 := fun hu => k122 a0 hu
    let p2 := fun hu => k325 hu a3 a4 a5
    let p3 := fun hu => k199 hu a2
    let p4 := of_not_ne (fun hu => k27 p2 p3 hu)
    let p5 := fun hu => k141 hu p4
    let p6 := of_not_ne (fun hu => k14 p1 hu p5)
    let p7 := fun hu => k137 p6 hu
    let p8 := of_not_ne (fun hu => k20 a4 p7 hu)
    let p9 := fun hu => k73 hu p8
    let p10 := of_not_ne (fun hu => k2 p0 hu p9)
    let p11 := fun hu => k78 p10 hu
    let p12 := of_not_ne (fun hu => k53 hu p11 a3)
    let p13 := fun hu => k257 p12 hu
    let p14 := fun hu => k197 p4 hu
    let p15 := of_not_ne (fun hu => k59 p13 hu p14)
    let p16 := fun hu => k155 hu p15
    let p17 := fun hu => k89 a5 hu
    let p18 := fun hu => k130 a0 hu
    let p19 := fun hu => k80 a5 hu
    let p20 := fun hu => k211 hu a2
    let p21 := of_not_ne (fun hu => k31 p19 p20 hu)
    let p22 := fun hu => k208 p21 hu
    let p23 := of_not_ne (fun hu => k55 p18 hu p22)
    let p24 := fun hu => k264 p23 hu
    let p25 := of_not_ne (fun hu => k64 p17 p24 hu)
    let p26 := fun hu => k159 hu p25
    let p27 := of_not_ne (fun hu => k15 hu p16 p26)
    let p28 := fun hu => k270 hu
    let p29 := fun hu => k86 a5 hu
    let p30 := fun hu => k146 p6 hu
    let p31 := of_not_ne (fun hu => k57 p29 p30 hu)
    let p32 := fun hu => k191 hu p31
    let p33 := of_not_ne (fun hu => k26 p28 hu p32)
    let p34 := fun hu => k188 p33 hu
    let p35 := fun hu => k209 p21 hu
    let p36 := fun hu => k236 hu a2
    let p37 := fun hu => k12 a0 hu
    let p38 := fun hu => k323 hu a1 p34 p35 p22 p36 p37 a3
    let p39 := fun hu => k83 a5 hu
    let p40 := fun hu => k186 p33 hu
    let p41 := of_not_ne (fun hu => k33 p39 p40 hu)
    let p42 := fun hu => k215 p41 hu
    let p43 := of_not_ne (fun hu => k37 p38 hu p42)
    let p44 := fun hu => k224 p43 hu
    let p45 := fun hu => k194 p4 hu
    let p46 := of_not_ne (fun hu => k38 hu p44 p45)
    k151 p27 p46
  have k327 : c 17 = 1 → c 11 ≠ 2 → c 12 ≠ 0 → c 44 = 1 → c 36 ≠ 2 → c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k322 hu a4 a5 a6
    let p1 := fun hu => k272 hu
    let p2 := fun hu => k86 a6 hu
    let p3 := fun hu => k190 a0 hu
    let p4 := of_not_ne (fun hu => k57 p2 p3 hu)
    let p5 := fun hu => k267 p4 hu
    let p6 := of_not_ne (fun hu => k66 p1 hu p5)
    let p7 := fun hu => k173 hu p6
    let p8 := of_not_ne (fun hu => k20 a5 p7 hu)
    let p9 := fun hu => k73 hu p8
    let p10 := of_not_ne (fun hu => k2 p0 hu p9)
    let p11 := fun hu => k78 p10 hu
    let p12 := of_not_ne (fun hu => k53 hu p11 a4)
    let p13 := fun hu => k188 a0 hu
    let p14 := fun hu => k80 a6 hu
    let p15 := fun hu => k211 hu a3
    let p16 := of_not_ne (fun hu => k31 p14 p15 hu)
    let p17 := fun hu => k209 p16 hu
    let p18 := fun hu => k326 hu a2 a3 a4 a5 a6
    let p19 := fun hu => k134 hu a3
    let p20 := of_not_ne (fun hu => k11 p18 p19 hu)
    let p21 := fun hu => k132 p20 hu
    let p22 := fun hu => k236 hu a3
    let p23 := fun hu => k323 hu a2 p13 p17 p21 p22 p19 a4
    let p24 := fun hu => k83 a6 hu
    let p25 := fun hu => k186 a0 hu
    let p26 := of_not_ne (fun hu => k33 p24 p25 hu)
    let p27 := fun hu => k215 p26 hu
    let p28 := of_not_ne (fun hu => k37 p23 hu p27)
    let p29 := fun hu => k224 p28 hu
    let p30 := fun hu => k325 hu a4 a5 a6
    let p31 := fun hu => k199 hu a3
    let p32 := of_not_ne (fun hu => k27 p30 p31 hu)
    let p33 := fun hu => k194 p32 hu
    let p34 := of_not_ne (fun hu => k38 hu p29 p33)
    let p35 := fun hu => k151 hu p34
    let p36 := of_not_ne (fun hu => k15 p35 hu a1)
    let p37 := fun hu => k155 p36 hu
    let p38 := fun hu => k197 p32 hu
    let p39 := of_not_ne (fun hu => k59 hu p37 p38)
    k257 p12 p39
  have k328 : c 11 ≠ 2 → c 12 ≠ 0 → c 44 = 1 → c 36 ≠ 2 → c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k86 a5 hu
    let p2 := fun hu => k270 hu
    let p3 := fun hu => k327 hu a0 a1 a2 a3 a4 a5
    let p4 := of_not_ne (fun hu => k26 p2 p3 hu)
    let p5 := fun hu => k191 p4 hu
    let p6 := of_not_ne (fun hu => k57 p1 hu p5)
    let p7 := fun hu => k266 p6 hu
    let p8 := of_not_ne (fun hu => k66 p0 p7 hu)
    let p9 := fun hu => k174 hu p8
    let p10 := of_not_ne (fun hu => k20 a4 hu p9)
    let p11 := fun hu => k83 a5 hu
    let p12 := fun hu => k187 p4 hu
    let p13 := of_not_ne (fun hu => k33 p11 hu p12)
    let p14 := fun hu => k149 hu p13
    let p15 := of_not_ne (fun hu => k15 hu p14 a0)
    let p16 := fun hu => k154 p15 hu
    let p17 := fun hu => k325 hu a3 a4 a5
    let p18 := fun hu => k199 hu a2
    let p19 := of_not_ne (fun hu => k27 p17 p18 hu)
    let p20 := fun hu => k197 p19 hu
    let p21 := of_not_ne (fun hu => k59 p16 hu p20)
    k171 p10 p21
  have k329 : c 11 = 2 → c 40 ≠ 2 → c 36 ≠ 2 → c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k89 a4 hu
    let p1 := fun hu => k159 a0 hu
    let p2 := of_not_ne (fun hu => k64 p0 hu p1)
    let p3 := fun hu => k261 hu p2
    let p4 := of_not_ne (fun hu => k53 hu p3 a2)
    let p5 := fun hu => k257 p4 hu
    let p6 := of_not_ne (fun hu => k59 p5 hu a1)
    let p7 := fun hu => k171 hu p6
    let p8 := of_not_ne (fun hu => k20 a3 p7 hu)
    let p9 := fun hu => k272 hu
    let p10 := fun hu => k86 a4 hu
    let p11 := fun hu => k270 hu
    let p12 := fun hu => k83 a4 hu
    let p13 := fun hu => k150 a0 hu
    let p14 := of_not_ne (fun hu => k33 p12 hu p13)
    let p15 := fun hu => k186 hu p14
    let p16 := of_not_ne (fun hu => k26 p11 p15 hu)
    let p17 := fun hu => k191 p16 hu
    let p18 := of_not_ne (fun hu => k57 p10 hu p17)
    let p19 := fun hu => k266 p18 hu
    let p20 := of_not_ne (fun hu => k66 p9 p19 hu)
    k174 p8 p20
  have k330 : c 44 = 1 → c 36 ≠ 2 → c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k325 hu a1 a2 a3
    let p1 := fun hu => k199 hu a0
    let p2 := of_not_ne (fun hu => k27 p0 p1 hu)
    let p3 := fun hu => k197 p2 hu
    let p4 := fun hu => k329 hu p3 a1 a2 a3
    let p5 := of_not_ne (fun hu => k328 p4 hu a0 a1 a2 a3)
    let p6 := fun hu => k322 hu a1 a2 a3
    let p7 := of_not_ne (fun hu => k304 p5 a1 p6 hu)
    let p8 := fun hu => k75 hu p7
    let p9 := fun hu => k36 p7 hu
    let p10 := of_not_ne (fun hu => k285 hu p8 p5 p9)
    let p11 := of_not_ne (fun hu => k287 p10 hu p9)
    let p12 := of_not_ne (fun hu => k294 p11 hu)
    let p13 := fun hu => k272 hu
    let p14 := fun hu => k221 p7 hu
    let p15 := of_not_ne (fun hu => k66 p13 p14 hu)
    k121 p12 p15
  have k331 : c 12 = 0 → c 0 ≠ 0 → c 36 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k304 a0 a2 a1 hu)
    let p1 := fun hu => k75 hu p0
    let p2 := fun hu => k36 p0 hu
    let p3 := of_not_ne (fun hu => k285 hu p1 a0 p2)
    let p4 := of_not_ne (fun hu => k287 p3 hu p2)
    let p5 := of_not_ne (fun hu => k294 p4 hu)
    let p6 := fun hu => k272 hu
    let p7 := fun hu => k221 p0 hu
    let p8 := of_not_ne (fun hu => k66 p6 p7 hu)
    k121 p5 p8
  have k332 : c 40 = 0 → c 11 ≠ 1 → c 36 ≠ 2 → c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k154 hu a0
    let p1 := fun hu => k61 a0 hu
    let p2 := fun hu => k329 hu p1 a2 a3 a4
    k15 p0 a1 p2
  have k333 : c 40 = 2 → c 18 ≠ 0 → c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k83 a3 hu
    let p1 := fun hu => k197 hu a0
    let p2 := of_not_ne (fun hu => k27 a1 hu p1)
    let p3 := fun hu => k193 p2 hu
    let p4 := fun hu => k156 hu a0
    let p5 := fun hu => k272 hu
    let p6 := fun hu => k172 hu a0
    let p7 := of_not_ne (fun hu => k20 a2 hu p6)
    let p8 := fun hu => k173 p7 hu
    let p9 := of_not_ne (fun hu => k66 p5 p8 hu)
    let p10 := fun hu => k267 hu p9
    let p11 := of_not_ne (fun hu => k290 a3 p4 p10 hu)
    let p12 := fun hu => k231 hu p11
    let p13 := of_not_ne (fun hu => k38 hu p3 p12)
    let p14 := fun hu => k223 hu p13
    let p15 := fun hu => k278 hu p3 p14 p4
    let p16 := fun hu => k270 hu
    let p17 := fun hu => k86 a3 hu
    let p18 := of_not_ne (fun hu => k57 p17 hu p10)
    let p19 := fun hu => k190 hu p18
    let p20 := of_not_ne (fun hu => k26 p16 p19 hu)
    let p21 := fun hu => k187 p20 hu
    k33 p0 p15 p21
  have k334 : c 40 = 1 → c 36 ≠ 2 → c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k83 a3 hu
    let p1 := fun hu => k270 hu
    let p2 := fun hu => k86 a3 hu
    let p3 := fun hu => k272 hu
    let p4 := fun hu => k171 hu a0
    let p5 := of_not_ne (fun hu => k20 a2 p4 hu)
    let p6 := fun hu => k174 p5 hu
    let p7 := of_not_ne (fun hu => k66 p3 hu p6)
    let p8 := fun hu => k266 hu p7
    let p9 := of_not_ne (fun hu => k57 p2 p8 hu)
    let p10 := fun hu => k191 hu p9
    let p11 := of_not_ne (fun hu => k26 p1 hu p10)
    let p12 := fun hu => k186 p11 hu
    let p13 := of_not_ne (fun hu => k33 p0 p12 hu)
    let p14 := fun hu => k275 hu
    let p15 := fun hu => k330 hu a1 a2 a3
    let p16 := fun hu => k314 hu
    let p17 := of_not_ne (fun hu => k67 hu p15 p16)
    let p18 := fun hu => k235 hu p17
    let p19 := fun hu => k155 hu a0
    let p20 := fun hu => k62 a0 hu
    let p21 := fun hu => k329 hu p20 a1 a2 a3
    let p22 := of_not_ne (fun hu => k15 hu p19 p21)
    let p23 := fun hu => k151 p22 hu
    let p24 := fun hu => k325 hu a1 a2 a3
    let p25 := fun hu => k196 hu a0
    let p26 := of_not_ne (fun hu => k27 p24 p25 hu)
    let p27 := fun hu => k194 p26 hu
    let p28 := of_not_ne (fun hu => k38 p23 hu p27)
    let p29 := fun hu => k230 p28 hu
    let p30 := of_not_ne (fun hu => k40 p18 p29 hu)
    let p31 := fun hu => k234 p30 hu
    let p32 := of_not_ne (fun hu => k42 hu p14 p31)
    let p33 := fun hu => k226 hu p32
    let p34 := fun hu => k224 hu p28
    let p35 := of_not_ne (fun hu => k37 p33 p34 hu)
    k215 p13 p35
  have k335 : c 36 ≠ 2 → c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k86 a2 hu
    let p1 := fun hu => k270 hu
    let p2 := fun hu => k83 a2 hu
    let p3 := fun hu => k334 hu a0 a1 a2
    let p4 := fun hu => k325 hu a0 a1 a2
    let p5 := fun hu => k333 hu p4 a1 a2
    let p6 := of_not_ne (fun hu => k59 hu p3 p5)
    let p7 := of_not_ne (fun hu => k332 p6 hu a0 a1 a2)
    let p8 := fun hu => k149 p7 hu
    let p9 := of_not_ne (fun hu => k33 p2 p8 hu)
    let p10 := fun hu => k187 hu p9
    let p11 := of_not_ne (fun hu => k26 p1 hu p10)
    let p12 := fun hu => k190 p11 hu
    let p13 := of_not_ne (fun hu => k57 p0 p12 hu)
    let p14 := fun hu => k272 hu
    let p15 := fun hu => k322 hu a0 a1 a2
    let p16 := fun hu => k257 hu p6
    let p17 := of_not_ne (fun hu => k53 p16 hu a0)
    let p18 := fun hu => k78 hu p17
    let p19 := of_not_ne (fun hu => k2 p15 p18 hu)
    let p20 := fun hu => k73 p19 hu
    let p21 := of_not_ne (fun hu => k20 a1 hu p20)
    let p22 := fun hu => k173 p21 hu
    let p23 := of_not_ne (fun hu => k66 p14 p22 hu)
    k267 p13 p23
  have k336 : c 24 = 1 → c 21 = 2 → c 37 ≠ 1 → c 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k230 a0 hu
    let p1 := fun hu => k224 hu a0
    let p2 := fun hu => k215 a1 hu
    let p3 := of_not_ne (fun hu => k37 hu p1 p2)
    let p4 := fun hu => k226 p3 hu
    let p5 := fun hu => k275 hu
    let p6 := of_not_ne (fun hu => k42 p4 p5 hu)
    let p7 := fun hu => k234 hu p6
    let p8 := of_not_ne (fun hu => k40 hu p0 p7)
    let p9 := fun hu => k201 hu p8
    let p10 := fun hu => k269 hu
    let p11 := fun hu => k228 p3 hu
    let p12 := fun hu => k270 hu
    let p13 := fun hu => k187 hu a1
    let p14 := of_not_ne (fun hu => k26 p12 hu p13)
    let p15 := fun hu => k188 p14 hu
    let p16 := of_not_ne (fun hu => k51 p11 p15 hu)
    let p17 := fun hu => k168 hu p16
    let p18 := of_not_ne (fun hu => k19 p10 hu p17)
    let p19 := fun hu => k169 p18 hu
    let p20 := fun hu => k235 p8 hu
    let p21 := fun hu => k314 hu
    let p22 := of_not_ne (fun hu => k67 p20 hu p21)
    let p23 := fun hu => k211 hu p22
    let p24 := of_not_ne (fun hu => k31 a3 p23 hu)
    let p25 := fun hu => k209 p24 hu
    let p26 := of_not_ne (fun hu => k63 hu p19 p25)
    let p27 := fun hu => k240 hu p26
    let p28 := fun hu => k238 p6 hu
    let p29 := of_not_ne (fun hu => k43 p27 hu p28)
    let p30 := fun hu => k204 hu p29
    let p31 := fun hu => k208 p24 hu
    let p32 := of_not_ne (fun hu => k55 hu a2 p31)
    let p33 := fun hu => k130 hu p32
    let p34 := fun hu => k134 hu p22
    let p35 := of_not_ne (fun hu => k11 p33 p34 hu)
    let p36 := fun hu => k126 p35 hu
    k29 p9 p30 p36
  have k337 : c 21 = 2 → c 36 = 2 → c 1 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k89 a2 hu
    let p1 := fun hu => k262 a1 hu
    let p2 := of_not_ne (fun hu => k64 p0 hu p1)
    let p3 := fun hu => k158 hu p2
    let p4 := fun hu => k150 hu a0
    let p5 := of_not_ne (fun hu => k15 hu p3 p4)
    let p6 := fun hu => k154 p5 hu
    let p7 := fun hu => k259 a1 hu
    let p8 := of_not_ne (fun hu => k59 p6 hu p7)
    let p9 := fun hu => k196 hu p8
    let p10 := fun hu => k151 p5 hu
    let p11 := fun hu => k264 hu p2
    let p12 := fun hu => k80 a2 hu
    let p13 := fun hu => k336 hu a0 p11 p12
    let p14 := of_not_ne (fun hu => k38 p10 p13 hu)
    let p15 := fun hu => k194 hu p14
    let p16 := of_not_ne (fun hu => k27 hu p9 p15)
    let p17 := fun hu => k198 p16 hu
    let p18 := fun hu => k314 hu
    let p19 := of_not_ne (fun hu => k67 p17 hu p18)
    let p20 := fun hu => k236 hu p19
    let p21 := fun hu => k231 p14 hu
    let p22 := of_not_ne (fun hu => k40 hu p20 p21)
    let p23 := fun hu => k201 hu p22
    let p24 := fun hu => k139 hu p16
    let p25 := fun hu => k86 a2 hu
    let p26 := fun hu => k270 hu
    let p27 := fun hu => k187 hu a0
    let p28 := of_not_ne (fun hu => k26 p26 hu p27)
    let p29 := fun hu => k190 p28 hu
    let p30 := of_not_ne (fun hu => k57 p25 p29 hu)
    let p31 := fun hu => k147 hu p30
    let p32 := of_not_ne (fun hu => k14 p24 hu p31)
    let p33 := fun hu => k143 p32 hu
    let p34 := of_not_ne (fun hu => k31 p12 p33 hu)
    let p35 := fun hu => k208 p34 hu
    let p36 := of_not_ne (fun hu => k55 hu p11 p35)
    let p37 := fun hu => k130 hu p36
    let p38 := fun hu => k123 hu p32
    let p39 := of_not_ne (fun hu => k11 p37 p38 hu)
    let p40 := fun hu => k126 p39 hu
    let p41 := of_not_ne (fun hu => k29 p23 hu p40)
    let p42 := fun hu => k253 hu p36
    let p43 := fun hu => k252 hu a1
    let p44 := of_not_ne (fun hu => k49 p42 hu p43)
    let p45 := fun hu => k245 hu p44
    let p46 := fun hu => k129 p39 hu
    let p47 := of_not_ne (fun hu => k45 hu p45 p46)
    let p48 := fun hu => k180 hu p47
    k288 p41 p48 p21
  have k338 : c 14 ≠ 0 → c 1 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k270 hu
    let p1 := fun hu => k83 a1 hu
    let p2 := of_not_ne (fun hu => k335 hu a0 a1)
    let p3 := fun hu => k337 hu p2 a1
    let p4 := of_not_ne (fun hu => k33 p1 hu p3)
    let p5 := fun hu => k186 hu p4
    let p6 := of_not_ne (fun hu => k26 p0 p5 hu)
    let p7 := fun hu => k119 hu p6
    let p8 := fun hu => k294 hu p7
    let p9 := fun hu => k272 hu
    let p10 := fun hu => k86 a1 hu
    let p11 := fun hu => k191 p6 hu
    let p12 := of_not_ne (fun hu => k57 p10 hu p11)
    let p13 := fun hu => k266 p12 hu
    let p14 := of_not_ne (fun hu => k66 p9 p13 hu)
    let p15 := fun hu => k222 hu p14
    let p16 := fun hu => k287 hu p8 p15
    let p17 := fun hu => k174 hu p14
    let p18 := of_not_ne (fun hu => k20 a0 hu p17)
    let p19 := fun hu => k72 hu p18
    let p20 := fun hu => k79 hu p2
    let p21 := of_not_ne (fun hu => k2 hu p19 p20)
    let p22 := fun hu => k74 p21 hu
    let p23 := of_not_ne (fun hu => k35 p22 hu p15)
    let p24 := fun hu => k217 p23 hu
    let p25 := fun hu => k68 p21 hu
    let p26 := fun hu => k285 p16 p19 hu p15
    let p27 := fun hu => k165 hu p2
    let p28 := of_not_ne (fun hu => k17 p26 hu p27)
    let p29 := fun hu => k107 hu p28
    let p30 := of_not_ne (fun hu => k8 p25 p29 hu)
    let p31 := fun hu => k110 p30 hu
    k39 p16 p24 p31
  have k339 : c 21 = 1 → c 1 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k149 hu a0
    let p1 := of_not_ne (fun hu => k338 hu a1)
    let p2 := fun hu => k170 p1 hu
    let p3 := fun hu => k80 a1 hu
    let p4 := fun hu => k136 hu p1
    let p5 := fun hu => k86 a1 hu
    let p6 := fun hu => k270 hu
    let p7 := fun hu => k186 hu a0
    let p8 := of_not_ne (fun hu => k26 p6 p7 hu)
    let p9 := fun hu => k191 p8 hu
    let p10 := of_not_ne (fun hu => k57 p5 hu p9)
    let p11 := fun hu => k146 hu p10
    let p12 := of_not_ne (fun hu => k14 p4 p11 hu)
    let p13 := fun hu => k144 p12 hu
    let p14 := of_not_ne (fun hu => k31 p3 hu p13)
    let p15 := fun hu => k211 p14 hu
    let p16 := fun hu => k314 hu
    let p17 := of_not_ne (fun hu => k67 hu p15 p16)
    let p18 := fun hu => k198 hu p17
    let p19 := fun hu => k141 p12 hu
    let p20 := of_not_ne (fun hu => k27 p18 hu p19)
    let p21 := fun hu => k196 p20 hu
    let p22 := of_not_ne (fun hu => k59 p2 p21 hu)
    let p23 := fun hu => k156 hu p22
    let p24 := of_not_ne (fun hu => k15 hu p0 p23)
    let p25 := fun hu => k151 p24 hu
    let p26 := fun hu => k193 p20 hu
    let p27 := of_not_ne (fun hu => k290 a1 p23 p9 hu)
    let p28 := fun hu => k231 hu p27
    k38 p25 p26 p28
  have k340 : c 24 = 0 → c 1 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k338 hu a1)
    let p1 := fun hu => k136 hu p0
    let p2 := fun hu => k86 a1 hu
    let p3 := fun hu => k270 hu
    let p4 := fun hu => k83 a1 hu
    let p5 := fun hu => k339 hu a1
    let p6 := of_not_ne (fun hu => k33 p4 p5 hu)
    let p7 := fun hu => k187 hu p6
    let p8 := of_not_ne (fun hu => k26 p3 hu p7)
    let p9 := fun hu => k190 p8 hu
    let p10 := of_not_ne (fun hu => k57 p2 p9 hu)
    let p11 := fun hu => k147 hu p10
    let p12 := of_not_ne (fun hu => k14 p1 hu p11)
    let p13 := fun hu => k192 hu a0
    let p14 := fun hu => k170 p0 hu
    let p15 := fun hu => k151 hu a0
    let p16 := fun hu => k150 hu p6
    let p17 := of_not_ne (fun hu => k15 p15 hu p16)
    let p18 := fun hu => k155 p17 hu
    let p19 := of_not_ne (fun hu => k59 p14 p18 hu)
    let p20 := fun hu => k197 hu p19
    let p21 := of_not_ne (fun hu => k27 p13 hu p20)
    k140 p12 p21
  have k341 : c 24 = 2 → c 1 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k338 hu a1)
    let p1 := fun hu => k136 hu p0
    let p2 := fun hu => k153 hu a0
    let p3 := fun hu => k231 a0 hu
    let p4 := of_not_ne (fun hu => k290 a1 p2 hu p3)
    let p5 := fun hu => k147 hu p4
    let p6 := of_not_ne (fun hu => k14 p1 hu p5)
    let p7 := fun hu => k123 hu p6
    let p8 := fun hu => k140 p6 hu
    let p9 := fun hu => k194 hu a0
    let p10 := of_not_ne (fun hu => k27 hu p8 p9)
    let p11 := fun hu => k198 p10 hu
    let p12 := fun hu => k314 hu
    let p13 := of_not_ne (fun hu => k67 p11 hu p12)
    let p14 := fun hu => k236 hu p13
    let p15 := of_not_ne (fun hu => k40 hu p14 p3)
    let p16 := fun hu => k201 hu p15
    let p17 := fun hu => k71 hu p0
    let p18 := fun hu => k83 a1 hu
    let p19 := fun hu => k296 hu p2 p3
    let p20 := of_not_ne (fun hu => k33 p18 p19 hu)
    let p21 := fun hu => k337 p20 hu a1
    let p22 := fun hu => k331 hu p17 p21
    let p23 := fun hu => k80 a1 hu
    let p24 := fun hu => k143 p6 hu
    let p25 := of_not_ne (fun hu => k31 p23 p24 hu)
    let p26 := fun hu => k208 p25 hu
    let p27 := fun hu => k324 hu p22 p26 p7 p21
    let p28 := of_not_ne (fun hu => k29 p16 hu p27)
    let p29 := of_not_ne (fun hu => k288 p28 hu p3)
    let p30 := fun hu => k180 p29 hu
    let p31 := fun hu => k183 hu p15
    let p32 := fun hu => k274 hu
    let p33 := of_not_ne (fun hu => k25 p31 p32 hu)
    let p34 := fun hu => k176 hu p33
    let p35 := fun hu => k280 hu p34 p30
    let p36 := of_not_ne (fun hu => k17 p22 hu p35)
    let p37 := fun hu => k161 p36 hu
    let p38 := of_not_ne (fun hu => k45 p30 p37 hu)
    let p39 := fun hu => k129 hu p38
    let p40 := of_not_ne (fun hu => k11 hu p7 p39)
    let p41 := of_not_ne (fun hu => k284 p36 p30 hu p21)
    let p42 := fun hu => k254 p41 hu
    let p43 := of_not_ne (fun hu => k55 hu p42 p26)
    k130 p40 p43
  have k342 : c 1 = 0 → False := fun a0 =>
    let p0 := fun hu => k340 hu a0
    let p1 := fun hu => k341 hu a0
    let p2 := of_not_ne (fun hu => k38 p0 hu p1)
    let p3 := fun hu => k224 hu p2
    let p4 := fun hu => k83 a0 hu
    let p5 := fun hu => k339 hu a0
    let p6 := of_not_ne (fun hu => k33 p4 p5 hu)
    let p7 := fun hu => k215 p6 hu
    let p8 := of_not_ne (fun hu => k37 hu p3 p7)
    let p9 := of_not_ne (fun hu => k338 hu a0)
    let p10 := fun hu => k71 hu p9
    let p11 := fun hu => k337 p6 hu a0
    let p12 := fun hu => k331 hu p10 p11
    let p13 := fun hu => k270 hu
    let p14 := fun hu => k187 hu p6
    let p15 := of_not_ne (fun hu => k26 p13 hu p14)
    let p16 := fun hu => k188 p15 hu
    let p17 := fun hu => k80 a0 hu
    let p18 := of_not_ne (fun hu => k336 p2 p6 hu p17)
    let p19 := fun hu => k207 hu p18
    let p20 := of_not_ne (fun hu => k31 p17 p19 hu)
    let p21 := fun hu => k209 p20 hu
    let p22 := fun hu => k56 p18 hu
    let p23 := fun hu => k230 p2 hu
    let p24 := fun hu => k131 hu p18
    k323 p8 p12 p16 p21 p22 p23 p24 p11
  have k343 : c 12 ≠ 0 → c 37 ≠ 2 → c 36 ≠ 2 → c 34 ≠ 1 → c 23 = 0 → c 42 ≠ 1 → c 26 ≠ 2 → c 9 ≠ 1 → c 26 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k40 hu a8 a6)
    let p1 := fun hu => k201 hu p0
    let p2 := fun hu => k324 hu a0 a1 a7 a2
    let p3 := of_not_ne (fun hu => k29 p1 hu p2)
    let p4 := of_not_ne (fun hu => k288 p3 hu a6)
    let p5 := fun hu => k180 p4 hu
    let p6 := fun hu => k342 hu
    let p7 := of_not_ne (fun hu => k323 a4 a0 a3 hu a1 a8 a7 a2)
    let p8 := fun hu => k209 hu p7
    let p9 := fun hu => k308 hu a5 p6 p8
    let p10 := of_not_ne (fun hu => k55 p9 hu a1)
    let p11 := fun hu => k254 hu p10
    let p12 := fun hu => k284 hu p5 p11 a2
    let p13 := fun hu => k183 hu p0
    let p14 := fun hu => k274 hu
    let p15 := of_not_ne (fun hu => k25 p13 p14 hu)
    let p16 := fun hu => k176 hu p15
    let p17 := fun hu => k280 hu p16 p5
    k17 a0 p12 p17
  have k344 : c 26 ≠ 2 → c 18 = 0 → c 24 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k152 hu a2
    let p1 := of_not_ne (fun hu => k300 a2 hu a0)
    let p2 := fun hu => k150 hu p1
    let p3 := of_not_ne (fun hu => k15 hu p0 p2)
    let p4 := fun hu => k157 p3 hu
    let p5 := fun hu => k34 hu p1
    let p6 := fun hu => k342 hu
    let p7 := fun hu => k298 hu p5 p6 p2
    let p8 := of_not_ne (fun hu => k64 p4 p7 hu)
    let p9 := fun hu => k265 hu p8
    let p10 := fun hu => k262 hu p8
    let p11 := fun hu => k270 hu
    let p12 := fun hu => k187 hu p1
    let p13 := of_not_ne (fun hu => k26 p11 hu p12)
    let p14 := fun hu => k188 p13 hu
    let p15 := fun hu => k224 hu a2
    let p16 := fun hu => k215 p1 hu
    let p17 := of_not_ne (fun hu => k37 hu p15 p16)
    let p18 := fun hu => k198 a1 hu
    let p19 := fun hu => k314 hu
    let p20 := of_not_ne (fun hu => k67 p18 hu p19)
    let p21 := fun hu => k134 hu p20
    let p22 := fun hu => k230 a2 hu
    let p23 := of_not_ne (fun hu => k343 hu p9 p10 p14 p17 p7 a0 p21 p22)
    let p24 := of_not_ne (fun hu => k331 p23 hu p10)
    let p25 := fun hu => k3 p24 hu
    let p26 := fun hu => k272 hu
    let p27 := fun hu => k71 p24 hu
    let p28 := fun hu => k139 hu a1
    let p29 := fun hu => k163 p23 hu
    let p30 := of_not_ne (fun hu => k53 p29 hu p10)
    let p31 := fun hu => k258 p30 hu
    let p32 := fun hu => k28 a1 hu
    let p33 := fun hu => k310 hu p28 p31 p32
    let p34 := of_not_ne (fun hu => k20 p27 hu p33)
    let p35 := fun hu => k173 p34 hu
    let p36 := of_not_ne (fun hu => k66 p26 p35 hu)
    let p37 := fun hu => k222 hu p36
    let p38 := of_not_ne (fun hu => k285 hu p25 p23 p37)
    let p39 := of_not_ne (fun hu => k287 p38 hu p37)
    let p40 := fun hu => k121 hu p36
    k294 p39 p40
  have k345 : c 12 = 0 → c 19 ≠ 2 → c 26 ≠ 0 → c 9 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k93 hu a0
    let p1 := fun hu => k268 hu
    let p2 := of_not_ne (fun hu => k6 p0 p1 hu)
    let p3 := fun hu => k96 p2 hu
    let p4 := fun hu => k160 a0 hu
    let p5 := fun hu => k319 hu a2 p3 p4
    let p6 := of_not_ne (fun hu => k11 hu a3 p5)
    let p7 := fun hu => k125 p6 hu
    let p8 := fun hu => k316 hu a1 a2
    let p9 := of_not_ne (fun hu => k23 p8 hu p3)
    let p10 := fun hu => k178 p9 hu
    k29 p7 p10 a1
  have k346 : c 11 = 0 → c 37 ≠ 2 → c 21 ≠ 2 → c 20 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k342 hu
    let p1 := fun hu => k148 a0 hu
    let p2 := of_not_ne (fun hu => k33 p1 hu a2)
    let p3 := fun hu => k84 hu p2
    let p4 := of_not_ne (fun hu => k5 p0 p3 hu)
    let p5 := fun hu => k82 p4 hu
    let p6 := of_not_ne (fun hu => k31 hu a3 p5)
    let p7 := fun hu => k206 p6 hu
    let p8 := fun hu => k157 a0 hu
    let p9 := fun hu => k91 p4 hu
    let p10 := of_not_ne (fun hu => k64 p8 hu p9)
    let p11 := fun hu => k264 hu p10
    k55 p7 p11 a1
  have k347 : c 37 ≠ 2 → c 36 ≠ 2 → c 21 ≠ 2 → c 20 ≠ 1 → c 40 ≠ 0 → c 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k346 hu a0 a2 a3
    let p1 := of_not_ne (fun hu => k15 p0 a5 hu)
    let p2 := fun hu => k156 p1 hu
    let p3 := of_not_ne (fun hu => k59 a4 hu p2)
    let p4 := fun hu => k258 hu p3
    let p5 := of_not_ne (fun hu => k53 hu p4 a1)
    let p6 := fun hu => k260 p5 hu
    let p7 := fun hu => k159 p1 hu
    let p8 := of_not_ne (fun hu => k64 p6 hu p7)
    let p9 := fun hu => k264 hu p8
    let p10 := of_not_ne (fun hu => k55 hu p9 a0)
    let p11 := fun hu => k206 hu p10
    let p12 := fun hu => k342 hu
    let p13 := fun hu => k90 hu p8
    let p14 := of_not_ne (fun hu => k5 p12 p13 hu)
    let p15 := fun hu => k82 p14 hu
    k31 p11 a3 p15
  have k348 : c 36 ≠ 2 → c 21 ≠ 2 → c 15 ≠ 0 → c 19 ≠ 2 → c 20 ≠ 1 → c 9 ≠ 1 → c 40 ≠ 0 → c 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k347 hu a0 a1 a4 a6 a7)
    let p1 := fun hu => k132 hu p0
    let p2 := of_not_ne (fun hu => k11 hu a5 p1)
    let p3 := fun hu => k127 p2 hu
    let p4 := fun hu => k125 p2 hu
    let p5 := of_not_ne (fun hu => k29 p4 hu a3)
    let p6 := fun hu => k178 hu p5
    let p7 := of_not_ne (fun hu => k23 a2 p6 hu)
    let p8 := fun hu => k182 p7 hu
    let p9 := of_not_ne (fun hu => k45 p3 hu p8)
    let p10 := fun hu => k245 p9 hu
    let p11 := fun hu => k255 hu p0
    let p12 := of_not_ne (fun hu => k49 hu p10 p11)
    let p13 := fun hu => k250 p12 hu
    let p14 := of_not_ne (fun hu => k53 p13 hu a0)
    let p15 := fun hu => k261 p14 hu
    let p16 := fun hu => k265 p0 hu
    let p17 := of_not_ne (fun hu => k64 hu p15 p16)
    let p18 := fun hu => k157 hu p17
    let p19 := fun hu => k258 p14 hu
    let p20 := of_not_ne (fun hu => k59 a6 p19 hu)
    let p21 := fun hu => k156 hu p20
    k15 p18 a7 p21
  have k349 : c 9 = 0 → c 30 ≠ 1 → c 15 ≠ 0 → c 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k125 a0 hu
    let p1 := of_not_ne (fun hu => k29 p0 hu a3)
    let p2 := fun hu => k178 hu p1
    let p3 := fun hu => k127 a0 hu
    let p4 := of_not_ne (fun hu => k45 p3 a1 hu)
    let p5 := fun hu => k182 hu p4
    k23 a2 p2 p5
  have k350 : c 18 = 0 → c 24 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k342 hu
    let p1 := of_not_ne (fun hu => k344 hu a0 a1)
    let p2 := fun hu => k203 hu p1
    let p3 := fun hu => k41 hu p1
    let p4 := fun hu => k198 a0 hu
    let p5 := fun hu => k314 hu
    let p6 := of_not_ne (fun hu => k67 p4 hu p5)
    let p7 := fun hu => k134 hu p6
    let p8 := fun hu => k345 hu p2 p3 p7
    let p9 := fun hu => k275 hu
    let p10 := fun hu => k234 p1 hu
    let p11 := of_not_ne (fun hu => k42 hu p9 p10)
    let p12 := fun hu => k226 hu p11
    let p13 := fun hu => k224 hu a1
    let p14 := of_not_ne (fun hu => k37 p12 p13 hu)
    let p15 := fun hu => k215 hu p14
    let p16 := fun hu => k316 hu p2 p3
    let p17 := fun hu => k211 hu p6
    let p18 := fun hu => k195 a0 hu
    let p19 := fun hu => k152 hu a1
    let p20 := of_not_ne (fun hu => k348 hu p15 p16 p2 p17 p7 p18 p19)
    let p21 := fun hu => k165 hu p20
    let p22 := of_not_ne (fun hu => k17 p8 hu p21)
    let p23 := fun hu => k161 p22 hu
    let p24 := fun hu => k349 hu p23 p16 p2
    let p25 := of_not_ne (fun hu => k11 p24 p7 hu)
    let p26 := fun hu => k129 p25 hu
    let p27 := of_not_ne (fun hu => k45 hu p23 p26)
    let p28 := fun hu => k244 p27 hu
    let p29 := fun hu => k252 hu p20
    let p30 := of_not_ne (fun hu => k49 p28 hu p29)
    let p31 := fun hu => k254 p30 hu
    let p32 := fun hu => k132 p25 hu
    let p33 := of_not_ne (fun hu => k55 hu p31 p32)
    let p34 := fun hu => k263 p33 hu
    let p35 := fun hu => k262 p20 hu
    let p36 := of_not_ne (fun hu => k64 p34 hu p35)
    let p37 := fun hu => k90 hu p36
    let p38 := fun hu => k206 hu p33
    let p39 := of_not_ne (fun hu => k31 p38 p17 hu)
    let p40 := fun hu => k82 hu p39
    k5 p0 p37 p40
  have k351 : c 42 = 1 → c 20 ≠ 1 → c 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k264 hu a0
    let p1 := of_not_ne (fun hu => k55 hu p0 a2)
    let p2 := fun hu => k206 hu p1
    let p3 := fun hu => k342 hu
    let p4 := fun hu => k90 hu a0
    let p5 := of_not_ne (fun hu => k5 p3 p4 hu)
    let p6 := fun hu => k82 p5 hu
    k31 p2 a1 p6
  have k352 : c 42 = 0 → c 36 ≠ 1 → c 33 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k263 hu a0
    let p1 := of_not_ne (fun hu => k55 p0 hu a3)
    let p2 := fun hu => k254 hu p1
    let p3 := fun hu => k260 hu a0
    let p4 := of_not_ne (fun hu => k53 p3 a1 hu)
    let p5 := fun hu => k252 hu p4
    k49 a2 p2 p5
  have k353 : c 42 = 2 → c 21 ≠ 2 → c 37 ≠ 2 → c 11 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k159 hu a0
    let p1 := of_not_ne (fun hu => k15 hu a3 p0)
    let p2 := fun hu => k342 hu
    let p3 := fun hu => k91 hu a0
    let p4 := of_not_ne (fun hu => k5 p2 hu p3)
    let p5 := fun hu => k81 p4 hu
    k346 p1 a2 a1 p5
  have k354 : c 12 = 1 → c 33 ≠ 0 → c 42 ≠ 2 → c 37 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k270 hu
    let p1 := fun hu => k164 a0 hu
    let p2 := fun hu => k352 hu p1 a1 a3
    let p3 := of_not_ne (fun hu => k64 p2 hu a2)
    let p4 := of_not_ne (fun hu => k351 p3 hu a3)
    let p5 := fun hu => k143 hu p4
    let p6 := fun hu => k141 hu a4
    let p7 := of_not_ne (fun hu => k14 hu p5 p6)
    let p8 := fun hu => k145 p7 hu
    let p9 := fun hu => k342 hu
    let p10 := fun hu => k90 hu p3
    let p11 := of_not_ne (fun hu => k5 p9 p10 hu)
    let p12 := fun hu => k88 p11 hu
    let p13 := of_not_ne (fun hu => k57 p8 hu p12)
    let p14 := fun hu => k190 hu p13
    let p15 := of_not_ne (fun hu => k26 p0 p14 hu)
    let p16 := fun hu => k119 hu p15
    let p17 := fun hu => k294 hu p16
    let p18 := fun hu => k272 hu
    let p19 := fun hu => k266 p13 hu
    let p20 := of_not_ne (fun hu => k66 p18 p19 hu)
    let p21 := fun hu => k222 hu p20
    let p22 := fun hu => k287 hu p17 p21
    let p23 := fun hu => k136 p7 hu
    let p24 := fun hu => k174 hu p20
    let p25 := of_not_ne (fun hu => k20 p23 hu p24)
    let p26 := fun hu => k72 hu p25
    let p27 := fun hu => k171 p25 hu
    let p28 := fun hu => k197 a4 hu
    let p29 := of_not_ne (fun hu => k59 hu p27 p28)
    let p30 := fun hu => k257 hu p29
    let p31 := of_not_ne (fun hu => k53 p30 p1 hu)
    let p32 := fun hu => k79 hu p31
    let p33 := of_not_ne (fun hu => k2 hu p26 p32)
    let p34 := fun hu => k74 p33 hu
    let p35 := of_not_ne (fun hu => k35 p34 hu p21)
    let p36 := fun hu => k217 p35 hu
    let p37 := fun hu => k68 p33 hu
    let p38 := fun hu => k107 hu a0
    let p39 := of_not_ne (fun hu => k8 p37 p38 hu)
    let p40 := fun hu => k110 p39 hu
    k39 p22 p36 p40
  have k355 : c 42 = 1 → c 36 ≠ 2 → c 37 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k272 hu
    let p1 := of_not_ne (fun hu => k351 a0 hu a2)
    let p2 := fun hu => k143 hu p1
    let p3 := fun hu => k141 hu a3
    let p4 := of_not_ne (fun hu => k14 hu p2 p3)
    let p5 := fun hu => k145 p4 hu
    let p6 := fun hu => k342 hu
    let p7 := fun hu => k90 hu a0
    let p8 := of_not_ne (fun hu => k5 p6 p7 hu)
    let p9 := fun hu => k88 p8 hu
    let p10 := of_not_ne (fun hu => k57 p5 hu p9)
    let p11 := fun hu => k266 p10 hu
    let p12 := fun hu => k136 p4 hu
    let p13 := fun hu => k261 hu a0
    let p14 := of_not_ne (fun hu => k53 hu p13 a1)
    let p15 := fun hu => k257 p14 hu
    let p16 := fun hu => k197 a3 hu
    let p17 := of_not_ne (fun hu => k59 p15 hu p16)
    let p18 := fun hu => k171 hu p17
    let p19 := of_not_ne (fun hu => k20 p12 p18 hu)
    let p20 := fun hu => k174 p19 hu
    k66 p0 p11 p20
  have k356 : c 14 = 2 → c 0 ≠ 1 → c 12 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k73 hu a0
    let p1 := of_not_ne (fun hu => k2 hu a1 p0)
    let p2 := fun hu => k74 p1 hu
    let p3 := fun hu => k272 hu
    let p4 := fun hu => k174 a0 hu
    let p5 := of_not_ne (fun hu => k66 p3 hu p4)
    let p6 := fun hu => k221 hu p5
    let p7 := of_not_ne (fun hu => k35 p2 p6 hu)
    let p8 := fun hu => k68 p1 hu
    let p9 := of_not_ne (fun hu => k317 a2 hu p8)
    k218 p7 p9
  have k357 : c 33 ≠ 0 → c 42 ≠ 2 → c 12 ≠ 0 → c 37 ≠ 2 → c 18 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k342 hu
    let p1 := fun hu => k354 hu a0 a1 a3 a4
    let p2 := of_not_ne (fun hu => k17 a2 p1 hu)
    let p3 := fun hu => k165 p2 hu
    let p4 := fun hu => k355 hu p3 a3 a4
    let p5 := of_not_ne (fun hu => k64 hu p4 a1)
    let p6 := of_not_ne (fun hu => k352 p5 hu a0 a3)
    let p7 := fun hu => k258 p6 hu
    let p8 := fun hu => k197 a4 hu
    let p9 := of_not_ne (fun hu => k59 hu p7 p8)
    let p10 := fun hu => k170 hu p9
    let p11 := fun hu => k78 hu p6
    let p12 := fun hu => k356 hu p11 p2
    let p13 := of_not_ne (fun hu => k20 p10 hu p12)
    let p14 := fun hu => k137 hu p13
    let p15 := fun hu => k141 hu a4
    let p16 := of_not_ne (fun hu => k14 hu p14 p15)
    let p17 := fun hu => k145 p16 hu
    let p18 := fun hu => k272 hu
    let p19 := fun hu => k173 p13 hu
    let p20 := of_not_ne (fun hu => k66 p18 p19 hu)
    let p21 := fun hu => k267 hu p20
    let p22 := of_not_ne (fun hu => k57 p17 hu p21)
    let p23 := fun hu => k87 hu p22
    let p24 := fun hu => k142 p16 hu
    let p25 := fun hu => k263 hu p5
    let p26 := of_not_ne (fun hu => k55 p25 hu a3)
    let p27 := fun hu => k207 hu p26
    let p28 := of_not_ne (fun hu => k31 p24 p27 hu)
    let p29 := fun hu => k82 hu p28
    k5 p0 p23 p29
  have k358 : c 26 = 2 → c 9 = 2 → c 24 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k342 hu
    let p1 := fun hu => k132 a1 hu
    let p2 := fun hu => k126 a1 hu
    let p3 := fun hu => k41 hu a0
    let p4 := fun hu => k13 hu a1
    let p5 := fun hu => k345 hu p2 p3 p4
    let p6 := fun hu => k275 hu
    let p7 := fun hu => k234 a0 hu
    let p8 := of_not_ne (fun hu => k42 hu p6 p7)
    let p9 := fun hu => k226 hu p8
    let p10 := fun hu => k224 hu a2
    let p11 := of_not_ne (fun hu => k37 p9 p10 hu)
    let p12 := fun hu => k215 hu p11
    let p13 := fun hu => k152 hu a2
    let p14 := fun hu => k353 hu p12 p1 p13
    let p15 := fun hu => k350 hu a2
    let p16 := fun hu => k193 hu a2
    let p17 := of_not_ne (fun hu => k27 p15 p16 hu)
    let p18 := of_not_ne (fun hu => k357 hu p14 p5 p1 p17)
    let p19 := fun hu => k244 hu p18
    let p20 := fun hu => k129 a1 hu
    let p21 := of_not_ne (fun hu => k45 p19 hu p20)
    let p22 := fun hu => k161 hu p21
    let p23 := of_not_ne (fun hu => k17 p5 p22 hu)
    let p24 := fun hu => k165 p23 hu
    let p25 := fun hu => k253 p18 hu
    let p26 := of_not_ne (fun hu => k55 p25 hu p1)
    let p27 := fun hu => k207 hu p26
    let p28 := of_not_ne (fun hu => k347 p1 p24 p12 p27 hu p13)
    let p29 := fun hu => k170 hu p28
    let p30 := fun hu => k111 hu p18
    let p31 := fun hu => k108 hu p23
    let p32 := of_not_ne (fun hu => k8 p30 hu p31)
    let p33 := fun hu => k69 hu p32
    let p34 := fun hu => k356 hu p33 p23
    let p35 := of_not_ne (fun hu => k20 p29 hu p34)
    let p36 := fun hu => k137 hu p35
    let p37 := fun hu => k124 a1 hu
    let p38 := of_not_ne (fun hu => k14 hu p36 p37)
    let p39 := fun hu => k145 p38 hu
    let p40 := fun hu => k272 hu
    let p41 := fun hu => k173 p35 hu
    let p42 := of_not_ne (fun hu => k66 p40 p41 hu)
    let p43 := fun hu => k267 hu p42
    let p44 := of_not_ne (fun hu => k57 p39 hu p43)
    let p45 := fun hu => k87 hu p44
    let p46 := fun hu => k142 p38 hu
    let p47 := of_not_ne (fun hu => k31 p46 p27 hu)
    let p48 := fun hu => k82 hu p47
    k5 p0 p45 p48
  have k359 : c 9 = 2 → c 24 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k132 a0 hu
    let p1 := fun hu => k152 hu a1
    let p2 := fun hu => k358 hu a0 a1
    let p3 := of_not_ne (fun hu => k300 a1 hu p2)
    let p4 := fun hu => k150 hu p3
    let p5 := of_not_ne (fun hu => k15 hu p1 p4)
    let p6 := fun hu => k157 p5 hu
    let p7 := fun hu => k34 hu p3
    let p8 := fun hu => k342 hu
    let p9 := fun hu => k298 hu p7 p8 p4
    let p10 := of_not_ne (fun hu => k64 p6 p9 hu)
    let p11 := fun hu => k262 hu p10
    let p12 := fun hu => k270 hu
    let p13 := fun hu => k187 hu p3
    let p14 := of_not_ne (fun hu => k26 p12 hu p13)
    let p15 := fun hu => k188 p14 hu
    let p16 := fun hu => k224 hu a1
    let p17 := fun hu => k215 p3 hu
    let p18 := of_not_ne (fun hu => k37 hu p16 p17)
    let p19 := fun hu => k13 hu a0
    let p20 := fun hu => k230 a1 hu
    let p21 := of_not_ne (fun hu => k343 hu p0 p11 p15 p18 p9 p2 p19 p20)
    let p22 := fun hu => k154 p5 hu
    let p23 := fun hu => k350 hu a1
    let p24 := fun hu => k193 hu a1
    let p25 := of_not_ne (fun hu => k27 p23 p24 hu)
    let p26 := fun hu => k197 p25 hu
    let p27 := of_not_ne (fun hu => k59 p22 hu p26)
    let p28 := fun hu => k258 hu p27
    let p29 := of_not_ne (fun hu => k53 hu p28 p11)
    k163 p21 p29
  have k360 : c 36 = 1 → c 37 ≠ 2 → c 12 = 0 → c 24 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k258 a0 hu
    let p1 := fun hu => k350 hu a3
    let p2 := fun hu => k193 hu a3
    let p3 := of_not_ne (fun hu => k27 p1 p2 hu)
    let p4 := fun hu => k197 p3 hu
    let p5 := of_not_ne (fun hu => k59 hu p0 p4)
    let p6 := fun hu => k154 hu p5
    let p7 := fun hu => k152 hu a3
    let p8 := of_not_ne (fun hu => k15 p6 p7 hu)
    let p9 := fun hu => k150 p8 hu
    let p10 := of_not_ne (fun hu => k300 a3 p9 hu)
    let p11 := fun hu => k203 hu p10
    let p12 := fun hu => k41 hu p10
    let p13 := fun hu => k316 hu p11 p12
    let p14 := fun hu => k359 hu a3
    let p15 := fun hu => k160 a2 hu
    let p16 := fun hu => k251 hu a0
    let p17 := fun hu => k320 hu p14 p12 p15 a1 p16
    let p18 := fun hu => k93 hu a2
    let p19 := fun hu => k268 hu
    let p20 := of_not_ne (fun hu => k6 p18 p19 hu)
    let p21 := fun hu => k96 p20 hu
    k23 p13 p17 p21
  have k361 : c 40 = 0 → c 37 ≠ 2 → c 12 = 0 → c 24 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k170 hu a0
    let p1 := fun hu => k272 hu
    let p2 := fun hu => k154 hu a0
    let p3 := fun hu => k152 hu a3
    let p4 := of_not_ne (fun hu => k15 p2 p3 hu)
    let p5 := fun hu => k150 p4 hu
    let p6 := of_not_ne (fun hu => k300 a3 p5 hu)
    let p7 := fun hu => k203 hu p6
    let p8 := fun hu => k41 hu p6
    let p9 := of_not_ne (fun hu => k345 a2 p7 p8 hu)
    let p10 := fun hu => k123 p9 hu
    let p11 := fun hu => k195 hu a0
    let p12 := fun hu => k193 hu a3
    let p13 := of_not_ne (fun hu => k27 p11 p12 hu)
    let p14 := fun hu => k141 hu p13
    let p15 := of_not_ne (fun hu => k14 hu p10 p14)
    let p16 := fun hu => k145 p15 hu
    let p17 := fun hu => k338 p0 hu
    let p18 := fun hu => k131 p9 hu
    let p19 := of_not_ne (fun hu => k55 hu p18 a1)
    let p20 := fun hu => k263 p19 hu
    let p21 := fun hu => k159 p4 hu
    let p22 := of_not_ne (fun hu => k64 p20 hu p21)
    let p23 := fun hu => k90 hu p22
    let p24 := of_not_ne (fun hu => k5 p17 p23 hu)
    let p25 := fun hu => k88 p24 hu
    let p26 := of_not_ne (fun hu => k57 p16 hu p25)
    let p27 := fun hu => k266 p26 hu
    let p28 := of_not_ne (fun hu => k66 p1 p27 hu)
    let p29 := fun hu => k174 hu p28
    let p30 := of_not_ne (fun hu => k20 p0 hu p29)
    let p31 := fun hu => k72 hu p30
    let p32 := fun hu => k222 hu p28
    let p33 := of_not_ne (fun hu => k285 hu p31 a2 p32)
    let p34 := fun hu => k270 hu
    let p35 := fun hu => k190 hu p26
    let p36 := of_not_ne (fun hu => k26 p34 p35 hu)
    let p37 := fun hu => k119 hu p36
    let p38 := fun hu => k294 hu p37
    k287 p33 p38 p32
  have k362 : c 9 = 1 → c 14 ≠ 1 → c 42 ≠ 2 → c 37 ≠ 2 → c 10 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k123 a0 hu
    let p1 := of_not_ne (fun hu => k14 hu p0 a4)
    let p2 := fun hu => k145 p1 hu
    let p3 := fun hu => k272 hu
    let p4 := fun hu => k136 p1 hu
    let p5 := of_not_ne (fun hu => k20 p4 a1 hu)
    let p6 := fun hu => k174 p5 hu
    let p7 := of_not_ne (fun hu => k66 p3 hu p6)
    let p8 := fun hu => k266 hu p7
    let p9 := fun hu => k342 hu
    let p10 := fun hu => k131 a0 hu
    let p11 := of_not_ne (fun hu => k55 hu p10 a3)
    let p12 := fun hu => k263 p11 hu
    let p13 := of_not_ne (fun hu => k64 p12 hu a2)
    let p14 := fun hu => k90 hu p13
    let p15 := of_not_ne (fun hu => k5 p9 p14 hu)
    let p16 := fun hu => k88 p15 hu
    k57 p2 p8 p16
  have k363 : c 37 ≠ 2 → c 12 = 0 → c 24 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k361 hu a0 a1 a2
    let p1 := fun hu => k350 hu a2
    let p2 := fun hu => k193 hu a2
    let p3 := of_not_ne (fun hu => k27 p1 p2 hu)
    let p4 := fun hu => k197 p3 hu
    let p5 := of_not_ne (fun hu => k59 p0 hu p4)
    let p6 := fun hu => k171 hu p5
    let p7 := fun hu => k163 a1 hu
    let p8 := fun hu => k360 hu a0 a1 a2
    let p9 := of_not_ne (fun hu => k53 p7 p8 hu)
    let p10 := fun hu => k262 p9 hu
    let p11 := fun hu => k141 hu p3
    let p12 := fun hu => k362 hu p6 p10 a0 p11
    let p13 := fun hu => k359 hu a2
    let p14 := of_not_ne (fun hu => k11 hu p12 p13)
    let p15 := fun hu => k130 p14 hu
    let p16 := of_not_ne (fun hu => k55 p15 hu a0)
    let p17 := fun hu => k264 p16 hu
    let p18 := of_not_ne (fun hu => k64 hu p17 p10)
    let p19 := fun hu => k157 hu p18
    let p20 := fun hu => k152 hu a2
    let p21 := of_not_ne (fun hu => k15 p19 p20 hu)
    let p22 := fun hu => k150 p21 hu
    let p23 := of_not_ne (fun hu => k300 a2 p22 hu)
    let p24 := fun hu => k203 hu p23
    let p25 := fun hu => k41 hu p23
    k345 a1 p24 p25 p12
  have k364 : c 10 = 0 → c 20 ≠ 2 → c 12 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k136 a0 hu
    let p1 := fun hu => k272 hu
    let p2 := fun hu => k145 a0 hu
    let p3 := fun hu => k338 p0 hu
    let p4 := fun hu => k142 a0 hu
    let p5 := of_not_ne (fun hu => k31 p4 hu a1)
    let p6 := fun hu => k81 hu p5
    let p7 := of_not_ne (fun hu => k5 p3 p6 hu)
    let p8 := fun hu => k88 p7 hu
    let p9 := of_not_ne (fun hu => k57 p2 hu p8)
    let p10 := fun hu => k266 p9 hu
    let p11 := of_not_ne (fun hu => k66 p1 p10 hu)
    let p12 := fun hu => k174 hu p11
    let p13 := of_not_ne (fun hu => k20 p0 hu p12)
    let p14 := fun hu => k72 hu p13
    let p15 := fun hu => k222 hu p11
    let p16 := of_not_ne (fun hu => k285 hu p14 a2 p15)
    let p17 := fun hu => k270 hu
    let p18 := fun hu => k190 hu p9
    let p19 := of_not_ne (fun hu => k26 p17 p18 hu)
    let p20 := fun hu => k119 hu p19
    let p21 := fun hu => k294 hu p20
    k287 p16 p21 p15
  have k365 : c 21 = 2 → c 42 ≠ 2 → c 11 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k150 hu a0
    let p1 := of_not_ne (fun hu => k15 hu a2 p0)
    let p2 := fun hu => k157 p1 hu
    let p3 := fun hu => k342 hu
    let p4 := fun hu => k85 hu a0
    let p5 := of_not_ne (fun hu => k5 p3 hu p4)
    let p6 := fun hu => k90 p5 hu
    k64 p2 p6 a1
  have k366 : c 12 = 0 → c 24 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k363 hu a0 a1)
    let p1 := fun hu => k265 p0 hu
    let p2 := fun hu => k152 hu a1
    let p3 := fun hu => k365 hu p1 p2
    let p4 := of_not_ne (fun hu => k300 a1 p3 hu)
    let p5 := fun hu => k203 hu p4
    let p6 := fun hu => k41 hu p4
    let p7 := fun hu => k208 hu p0
    let p8 := fun hu => k364 hu p7 a0
    let p9 := fun hu => k350 hu a1
    let p10 := fun hu => k193 hu a1
    let p11 := of_not_ne (fun hu => k27 p9 p10 hu)
    let p12 := fun hu => k141 hu p11
    let p13 := of_not_ne (fun hu => k14 p8 hu p12)
    let p14 := fun hu => k123 hu p13
    k345 a0 p5 p6 p14
  have k367 : c 10 = 1 → c 37 = 2 → c 24 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k366 hu a2
    let p1 := fun hu => k123 hu a0
    let p2 := fun hu => k132 hu a1
    let p3 := of_not_ne (fun hu => k11 hu p1 p2)
    let p4 := fun hu => k265 a1 hu
    let p5 := fun hu => k152 hu a2
    let p6 := fun hu => k365 hu p4 p5
    let p7 := of_not_ne (fun hu => k300 a2 p6 hu)
    let p8 := fun hu => k203 hu p7
    let p9 := fun hu => k41 hu p7
    let p10 := fun hu => k316 hu p8 p9
    let p11 := of_not_ne (fun hu => k349 p3 hu p10 p8)
    let p12 := fun hu => k161 hu p11
    let p13 := of_not_ne (fun hu => k17 p0 p12 hu)
    let p14 := fun hu => k165 p13 hu
    let p15 := fun hu => k143 a0 hu
    let p16 := of_not_ne (fun hu => k348 p14 p6 p10 p8 p15 p1 hu p5)
    let p17 := fun hu => k170 hu p16
    let p18 := fun hu => k137 a0 hu
    let p19 := fun hu => k245 p11 hu
    let p20 := fun hu => k255 hu a1
    let p21 := of_not_ne (fun hu => k49 hu p19 p20)
    let p22 := fun hu => k111 hu p21
    let p23 := fun hu => k108 hu p13
    let p24 := of_not_ne (fun hu => k8 p22 hu p23)
    let p25 := fun hu => k69 hu p24
    let p26 := fun hu => k356 hu p25 p13
    k20 p17 p18 p26
  have k368 : c 36 = 1 → c 30 ≠ 1 → c 33 ≠ 2 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k251 hu a0
    let p1 := of_not_ne (fun hu => k49 hu p0 a2)
    let p2 := fun hu => k244 hu p1
    let p3 := fun hu => k164 hu a0
    let p4 := of_not_ne (fun hu => k17 a3 p3 hu)
    let p5 := fun hu => k162 p4 hu
    k45 p2 a1 p5
  have k369 : c 37 = 2 → c 24 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k270 hu
    let p1 := fun hu => k367 hu a0 a1
    let p2 := fun hu => k350 hu a1
    let p3 := fun hu => k193 hu a1
    let p4 := of_not_ne (fun hu => k27 p2 p3 hu)
    let p5 := fun hu => k141 hu p4
    let p6 := of_not_ne (fun hu => k14 hu p1 p5)
    let p7 := fun hu => k145 p6 hu
    let p8 := fun hu => k342 hu
    let p9 := fun hu => k142 p6 hu
    let p10 := fun hu => k208 hu a0
    let p11 := of_not_ne (fun hu => k31 p9 hu p10)
    let p12 := fun hu => k81 hu p11
    let p13 := of_not_ne (fun hu => k5 p8 p12 hu)
    let p14 := fun hu => k88 p13 hu
    let p15 := of_not_ne (fun hu => k57 p7 hu p14)
    let p16 := fun hu => k190 hu p15
    let p17 := of_not_ne (fun hu => k26 p0 p16 hu)
    let p18 := fun hu => k119 hu p17
    let p19 := fun hu => k294 hu p18
    let p20 := fun hu => k272 hu
    let p21 := fun hu => k266 p15 hu
    let p22 := of_not_ne (fun hu => k66 p20 p21 hu)
    let p23 := fun hu => k222 hu p22
    let p24 := fun hu => k287 hu p19 p23
    let p25 := fun hu => k136 p6 hu
    let p26 := fun hu => k174 hu p22
    let p27 := of_not_ne (fun hu => k20 p25 hu p26)
    let p28 := fun hu => k72 hu p27
    let p29 := fun hu => k171 p27 hu
    let p30 := fun hu => k197 p4 hu
    let p31 := of_not_ne (fun hu => k59 hu p29 p30)
    let p32 := fun hu => k257 hu p31
    let p33 := fun hu => k122 hu p6
    let p34 := fun hu => k132 hu a0
    let p35 := of_not_ne (fun hu => k11 p33 hu p34)
    let p36 := fun hu => k128 p35 hu
    let p37 := fun hu => k255 hu a0
    let p38 := fun hu => k366 hu a1
    let p39 := fun hu => k368 hu p36 p37 p38
    let p40 := of_not_ne (fun hu => k53 p32 p39 hu)
    let p41 := fun hu => k79 hu p40
    let p42 := of_not_ne (fun hu => k2 hu p28 p41)
    let p43 := fun hu => k74 p42 hu
    let p44 := of_not_ne (fun hu => k35 p43 hu p23)
    let p45 := fun hu => k217 p44 hu
    let p46 := fun hu => k68 p42 hu
    let p47 := fun hu => k165 hu p40
    let p48 := of_not_ne (fun hu => k17 p38 hu p47)
    let p49 := fun hu => k107 hu p48
    let p50 := of_not_ne (fun hu => k8 p46 p49 hu)
    let p51 := fun hu => k110 p50 hu
    k39 p24 p45 p51
  have k370 : c 9 = 1 → c 24 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k131 a0 hu
    let p1 := fun hu => k369 hu a1
    let p2 := of_not_ne (fun hu => k55 hu p0 p1)
    let p3 := fun hu => k253 hu p2
    let p4 := fun hu => k206 hu p2
    let p5 := fun hu => k336 a1 hu p0 p4
    let p6 := fun hu => k152 hu a1
    let p7 := fun hu => k353 hu p5 p1 p6
    let p8 := fun hu => k366 hu a1
    let p9 := fun hu => k350 hu a1
    let p10 := fun hu => k193 hu a1
    let p11 := of_not_ne (fun hu => k27 p9 p10 hu)
    k357 p3 p7 p8 p1 p11
  have k371 : c 42 = 2 → c 41 ≠ 2 → c 24 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k224 hu a2
    let p1 := fun hu => k265 hu a0
    let p2 := fun hu => k152 hu a2
    let p3 := of_not_ne (fun hu => k353 a0 hu p1 p2)
    let p4 := fun hu => k215 p3 hu
    let p5 := of_not_ne (fun hu => k37 hu p0 p4)
    let p6 := fun hu => k366 hu a2
    let p7 := fun hu => k270 hu
    let p8 := fun hu => k187 hu p3
    let p9 := of_not_ne (fun hu => k26 p7 hu p8)
    let p10 := fun hu => k188 p9 hu
    let p11 := fun hu => k230 a2 hu
    let p12 := fun hu => k370 hu a2
    let p13 := fun hu => k262 hu a0
    k323 p5 p6 p10 a1 p1 p11 p12 p13
  have k372 : c 42 ≠ 2 → c 24 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k369 hu a1
    let p1 := fun hu => k366 hu a1
    let p2 := fun hu => k370 hu a1
    let p3 := fun hu => k359 hu a1
    let p4 := of_not_ne (fun hu => k11 hu p2 p3)
    let p5 := fun hu => k152 hu a1
    let p6 := fun hu => k365 hu a0 p5
    let p7 := of_not_ne (fun hu => k300 a1 p6 hu)
    let p8 := fun hu => k203 hu p7
    let p9 := fun hu => k41 hu p7
    let p10 := fun hu => k316 hu p8 p9
    let p11 := of_not_ne (fun hu => k349 p4 hu p10 p8)
    let p12 := fun hu => k161 hu p11
    let p13 := of_not_ne (fun hu => k17 p1 p12 hu)
    let p14 := fun hu => k165 p13 hu
    let p15 := fun hu => k122 p4 hu
    let p16 := fun hu => k350 hu a1
    let p17 := fun hu => k193 hu a1
    let p18 := of_not_ne (fun hu => k27 p16 p17 hu)
    let p19 := fun hu => k141 hu p18
    let p20 := of_not_ne (fun hu => k14 p15 hu p19)
    let p21 := fun hu => k143 p20 hu
    let p22 := of_not_ne (fun hu => k347 p0 p14 p6 p21 hu p5)
    let p23 := fun hu => k170 hu p22
    let p24 := fun hu => k137 p20 hu
    let p25 := of_not_ne (fun hu => k357 hu a0 p1 p0 p18)
    let p26 := fun hu => k111 hu p25
    let p27 := fun hu => k108 hu p13
    let p28 := of_not_ne (fun hu => k8 p26 hu p27)
    let p29 := fun hu => k69 hu p28
    let p30 := fun hu => k356 hu p29 p13
    k20 p23 p24 p30
  have k373 : c 24 = 1 → False := fun a0 =>
    let p0 := fun hu => k366 hu a0
    let p1 := fun hu => k370 hu a0
    let p2 := fun hu => k359 hu a0
    let p3 := of_not_ne (fun hu => k11 hu p1 p2)
    let p4 := fun hu => k127 p3 hu
    let p5 := fun hu => k130 p3 hu
    let p6 := fun hu => k369 hu a0
    let p7 := of_not_ne (fun hu => k55 p5 hu p6)
    let p8 := fun hu => k254 hu p7
    let p9 := of_not_ne (fun hu => k372 hu a0)
    let p10 := fun hu => k262 hu p9
    let p11 := fun hu => k284 hu p4 p8 p10
    let p12 := of_not_ne (fun hu => k17 p0 p11 hu)
    let p13 := of_not_ne (fun hu => k280 p12 hu p4)
    let p14 := fun hu => k125 p3 hu
    let p15 := fun hu => k324 hu p0 p6 p1 p10
    let p16 := of_not_ne (fun hu => k29 p14 hu p15)
    let p17 := fun hu => k204 p16 hu
    let p18 := of_not_ne (fun hu => k371 p9 hu a0)
    let p19 := fun hu => k241 hu p18
    let p20 := of_not_ne (fun hu => k43 hu p17 p19)
    let p21 := fun hu => k185 hu p20
    let p22 := fun hu => k274 hu
    let p23 := of_not_ne (fun hu => k25 p21 p22 hu)
    k176 p13 p23
  have k374 : c 21 = 2 → c 11 ≠ 1 → c 37 = 1 → c 36 ≠ 0 → c 30 ≠ 0 → c 33 ≠ 1 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k274 hu
    let p2 := of_not_ne (fun hu => k365 a0 hu a1)
    let p3 := fun hu => k262 hu p2
    let p4 := fun hu => k284 hu a4 a5 p3
    let p5 := of_not_ne (fun hu => k17 a6 p4 hu)
    let p6 := of_not_ne (fun hu => k280 p5 hu a4)
    let p7 := fun hu => k176 p6 hu
    let p8 := of_not_ne (fun hu => k25 hu p1 p7)
    let p9 := fun hu => k183 p8 hu
    let p10 := fun hu => k150 hu a0
    let p11 := of_not_ne (fun hu => k15 hu a1 p10)
    let p12 := fun hu => k151 p11 hu
    let p13 := fun hu => k373 hu
    let p14 := of_not_ne (fun hu => k38 p12 p13 hu)
    let p15 := fun hu => k231 p14 hu
    let p16 := of_not_ne (fun hu => k40 p9 hu p15)
    let p17 := fun hu => k236 p16 hu
    let p18 := fun hu => k314 hu
    let p19 := of_not_ne (fun hu => k67 hu p17 p18)
    let p20 := fun hu => k198 hu p19
    let p21 := fun hu => k194 hu p14
    let p22 := of_not_ne (fun hu => k27 p20 hu p21)
    let p23 := fun hu => k140 hu p22
    let p24 := fun hu => k24 hu p6
    let p25 := fun hu => k288 hu p24 p15
    let p26 := of_not_ne (fun hu => k306 a2 a6 p3 p25 hu)
    let p27 := fun hu => k124 p26 hu
    let p28 := of_not_ne (fun hu => k14 hu p23 p27)
    let p29 := fun hu => k136 p28 hu
    let p30 := of_not_ne (fun hu => k53 a3 hu p3)
    let p31 := fun hu => k78 hu p30
    let p32 := fun hu => k356 hu p31 p5
    let p33 := of_not_ne (fun hu => k20 p29 hu p32)
    let p34 := fun hu => k173 p33 hu
    let p35 := fun hu => k145 p28 hu
    let p36 := fun hu => k342 hu
    let p37 := fun hu => k85 hu a0
    let p38 := of_not_ne (fun hu => k5 p36 hu p37)
    let p39 := fun hu => k87 p38 hu
    let p40 := of_not_ne (fun hu => k57 p35 p39 hu)
    let p41 := fun hu => k267 p40 hu
    k66 p0 p34 p41
  have k375 : c 18 = 1 → c 40 ≠ 2 → c 20 ≠ 1 → c 9 ≠ 1 → c 30 ≠ 0 → c 6 ≠ 0 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k196 a0 hu
    let p1 := of_not_ne (fun hu => k59 hu p0 a1)
    let p2 := fun hu => k170 hu p1
    let p3 := fun hu => k272 hu
    let p4 := fun hu => k140 hu a0
    let p5 := fun hu => k199 a0 hu
    let p6 := fun hu => k314 hu
    let p7 := of_not_ne (fun hu => k67 hu p5 p6)
    let p8 := fun hu => k133 hu p7
    let p9 := of_not_ne (fun hu => k11 p8 a3 hu)
    let p10 := fun hu => k124 p9 hu
    let p11 := of_not_ne (fun hu => k14 hu p4 p10)
    let p12 := fun hu => k145 p11 hu
    let p13 := fun hu => k342 hu
    let p14 := fun hu => k210 hu p7
    let p15 := of_not_ne (fun hu => k31 p14 a2 hu)
    let p16 := fun hu => k82 hu p15
    let p17 := of_not_ne (fun hu => k5 p13 hu p16)
    let p18 := fun hu => k87 p17 hu
    let p19 := of_not_ne (fun hu => k57 p12 p18 hu)
    let p20 := fun hu => k267 p19 hu
    let p21 := of_not_ne (fun hu => k66 p3 hu p20)
    let p22 := fun hu => k173 hu p21
    let p23 := fun hu => k129 p9 hu
    let p24 := of_not_ne (fun hu => k45 a4 hu p23)
    let p25 := fun hu => k161 hu p24
    let p26 := of_not_ne (fun hu => k17 a6 p25 hu)
    let p27 := fun hu => k108 hu p26
    let p28 := of_not_ne (fun hu => k8 a5 hu p27)
    let p29 := fun hu => k69 hu p28
    let p30 := fun hu => k356 hu p29 p26
    k20 p2 p22 p30
  have k376 : c 14 = 1 → c 10 ≠ 2 → c 20 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k21 hu a0
    let p1 := fun hu => k338 p0 hu
    let p2 := fun hu => k137 hu a0
    let p3 := of_not_ne (fun hu => k14 hu p2 a1)
    let p4 := fun hu => k145 p3 hu
    let p5 := fun hu => k272 hu
    let p6 := fun hu => k173 a0 hu
    let p7 := of_not_ne (fun hu => k66 p5 p6 hu)
    let p8 := fun hu => k267 hu p7
    let p9 := of_not_ne (fun hu => k57 p4 hu p8)
    let p10 := fun hu => k87 hu p9
    let p11 := fun hu => k142 p3 hu
    let p12 := of_not_ne (fun hu => k31 p11 a2 hu)
    let p13 := fun hu => k82 hu p12
    k5 p1 p10 p13
  have k377 : c 12 = 2 → c 14 = 2 → c 36 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k356 a1 hu a0)
    let p1 := fun hu => k165 a0 hu
    let p2 := of_not_ne (fun hu => k53 a2 hu p1)
    k78 p0 p2
  have k378 : c 30 = 2 → c 26 ≠ 0 → c 33 = 0 → c 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k129 hu a0
    let p1 := fun hu => k46 hu a0
    let p2 := fun hu => k50 a2 hu
    let p3 := fun hu => k320 hu p0 a1 p1 a3 p2
    let p4 := fun hu => k182 hu a0
    let p5 := of_not_ne (fun hu => k23 hu p3 p4)
    let p6 := fun hu => k175 p5 hu
    let p7 := fun hu => k274 hu
    let p8 := of_not_ne (fun hu => k25 p6 p7 hu)
    let p9 := fun hu => k184 p8 hu
    let p10 := of_not_ne (fun hu => k40 a1 hu p9)
    let p11 := fun hu => k253 a2 hu
    let p12 := of_not_ne (fun hu => k55 p11 hu a3)
    let p13 := fun hu => k131 hu p12
    let p14 := of_not_ne (fun hu => k11 hu p13 p0)
    let p15 := fun hu => k133 p14 hu
    let p16 := fun hu => k314 hu
    let p17 := of_not_ne (fun hu => k67 p15 hu p16)
    k236 p10 p17
  have k379 : c 11 ≠ 1 → c 33 = 0 → c 12 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k373 hu
    let p1 := fun hu => k253 a1 hu
    let p2 := of_not_ne (fun hu => k55 p1 hu a3)
    let p3 := fun hu => k250 a1 hu
    let p4 := fun hu => k244 hu a1
    let p5 := fun hu => k50 a1 hu
    let p6 := fun hu => k374 hu a0 p2 p3 p4 p5 a2
    let p7 := fun hu => k207 hu p2
    let p8 := fun hu => k346 hu a3 p6 p7
    let p9 := of_not_ne (fun hu => k15 p8 a0 hu)
    let p10 := fun hu => k153 p9 hu
    let p11 := of_not_ne (fun hu => k38 hu p0 p10)
    let p12 := fun hu => k192 hu p11
    let p13 := fun hu => k156 p9 hu
    let p14 := fun hu => k131 hu p2
    let p15 := fun hu => k111 hu a1
    let p16 := fun hu => k375 hu p13 p7 p14 p4 p15 a2
    let p17 := of_not_ne (fun hu => k27 p12 p16 hu)
    let p18 := fun hu => k141 hu p17
    let p19 := fun hu => k376 hu p18 p7
    let p20 := fun hu => k229 p11 hu
    let p21 := fun hu => k378 hu p20 a1 a3
    let p22 := of_not_ne (fun hu => k45 p4 hu p21)
    let p23 := fun hu => k161 hu p22
    let p24 := of_not_ne (fun hu => k17 a2 p23 hu)
    let p25 := fun hu => k377 p24 hu p3
    let p26 := of_not_ne (fun hu => k20 hu p19 p25)
    let p27 := fun hu => k165 p24 hu
    let p28 := of_not_ne (fun hu => k347 a3 p27 p6 p7 hu a0)
    k170 p26 p28
  have k380 : c 14 = 0 → c 18 ≠ 0 → c 40 ≠ 1 → c 9 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k170 a0 hu
    let p1 := of_not_ne (fun hu => k59 p0 a2 hu)
    let p2 := fun hu => k197 hu p1
    let p3 := of_not_ne (fun hu => k27 a1 hu p2)
    let p4 := fun hu => k199 p3 hu
    let p5 := fun hu => k314 hu
    let p6 := of_not_ne (fun hu => k67 hu p4 p5)
    let p7 := fun hu => k133 hu p6
    let p8 := fun hu => k136 hu a0
    let p9 := fun hu => k140 hu p3
    let p10 := of_not_ne (fun hu => k14 p8 p9 hu)
    let p11 := fun hu => k124 hu p10
    k11 p7 a3 p11
  have k381 : c 18 ≠ 0 → c 14 ≠ 2 → c 40 ≠ 1 → c 20 ≠ 1 → c 9 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k380 hu a0 a2 a4
    let p1 := of_not_ne (fun hu => k20 p0 hu a1)
    let p2 := of_not_ne (fun hu => k376 p1 hu a3)
    let p3 := fun hu => k124 hu p2
    let p4 := of_not_ne (fun hu => k11 hu a4 p3)
    let p5 := fun hu => k133 p4 hu
    let p6 := fun hu => k141 p2 hu
    let p7 := of_not_ne (fun hu => k27 a0 hu p6)
    let p8 := fun hu => k199 p7 hu
    let p9 := fun hu => k314 hu
    k67 p5 p8 p9
  have k382 : c 12 = 2 → c 40 ≠ 1 → c 20 ≠ 1 → c 9 ≠ 1 → c 36 ≠ 0 → c 30 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k274 hu
    let p1 := of_not_ne (fun hu => k280 a0 hu a5)
    let p2 := fun hu => k176 p1 hu
    let p3 := of_not_ne (fun hu => k25 hu p0 p2)
    let p4 := fun hu => k183 p3 hu
    let p5 := fun hu => k377 a0 hu a4
    let p6 := of_not_ne (fun hu => k381 hu p5 a1 a2 a3)
    let p7 := fun hu => k198 p6 hu
    let p8 := fun hu => k314 hu
    let p9 := of_not_ne (fun hu => k67 p7 hu p8)
    let p10 := fun hu => k236 hu p9
    let p11 := fun hu => k192 p6 hu
    let p12 := fun hu => k373 hu
    let p13 := of_not_ne (fun hu => k38 p11 p12 hu)
    let p14 := fun hu => k231 p13 hu
    k40 p4 p10 p14
  have k383 : c 33 = 0 → c 12 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k244 hu a0
    let p1 := of_not_ne (fun hu => k379 hu a0 a1 a2)
    let p2 := fun hu => k155 p1 hu
    let p3 := fun hu => k253 a0 hu
    let p4 := of_not_ne (fun hu => k55 p3 hu a2)
    let p5 := fun hu => k207 hu p4
    let p6 := fun hu => k131 hu p4
    let p7 := fun hu => k250 a0 hu
    let p8 := fun hu => k382 hu p2 p5 p6 p7 p0
    let p9 := of_not_ne (fun hu => k17 a1 hu p8)
    let p10 := fun hu => k161 p9 hu
    let p11 := of_not_ne (fun hu => k45 p0 p10 hu)
    let p12 := of_not_ne (fun hu => k378 p11 hu a0 a2)
    let p13 := fun hu => k50 a0 hu
    let p14 := of_not_ne (fun hu => k284 p9 p0 p13 hu)
    let p15 := fun hu => k259 p14 hu
    let p16 := of_not_ne (fun hu => k59 hu p2 p15)
    let p17 := fun hu => k195 hu p16
    let p18 := fun hu => k373 hu
    k318 p12 p17 p18
  have k384 : c 18 = 0 → c 19 ≠ 2 → c 36 ≠ 2 → c 33 ≠ 1 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k198 a0 hu
    let p1 := fun hu => k314 hu
    let p2 := of_not_ne (fun hu => k67 p0 hu p1)
    let p3 := fun hu => k236 hu p2
    let p4 := fun hu => k192 a0 hu
    let p5 := fun hu => k350 a0 hu
    let p6 := of_not_ne (fun hu => k38 p4 p5 hu)
    let p7 := fun hu => k231 p6 hu
    let p8 := of_not_ne (fun hu => k40 hu p3 p7)
    let p9 := fun hu => k201 hu p8
    let p10 := of_not_ne (fun hu => k29 p9 hu a1)
    let p11 := of_not_ne (fun hu => k288 p10 hu p7)
    let p12 := fun hu => k180 p11 hu
    let p13 := fun hu => k284 hu p12 a3 a2
    let p14 := fun hu => k183 hu p8
    let p15 := fun hu => k274 hu
    let p16 := of_not_ne (fun hu => k25 p14 p15 hu)
    let p17 := fun hu => k176 hu p16
    let p18 := fun hu => k280 hu p17 p12
    k17 a4 p13 p18
  have k385 : c 40 ≠ 1 → c 40 ≠ 0 → c 18 ≠ 0 → c 20 ≠ 1 → c 9 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k59 a1 a0 hu)
    let p1 := fun hu => k172 hu p0
    k381 a2 p1 a0 a3 a4
  have k386 : c 36 ≠ 1 → c 18 ≠ 0 → c 36 ≠ 2 → c 42 ≠ 1 → c 20 ≠ 1 → c 9 ≠ 1 → c 33 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k53 hu a0 a2)
    let p1 := fun hu => k257 p0 hu
    let p2 := of_not_ne (fun hu => k385 hu p1 a1 a4 a5)
    let p3 := fun hu => k155 hu p2
    let p4 := fun hu => k260 p0 hu
    let p5 := of_not_ne (fun hu => k64 p4 a3 hu)
    let p6 := fun hu => k159 hu p5
    let p7 := of_not_ne (fun hu => k15 hu p3 p6)
    let p8 := fun hu => k151 p7 hu
    let p9 := fun hu => k373 hu
    let p10 := fun hu => k196 hu p2
    let p11 := of_not_ne (fun hu => k27 a1 p10 hu)
    let p12 := fun hu => k194 p11 hu
    k38 p8 p9 p12
  have k387 : c 37 = 1 → c 9 ≠ 1 → c 12 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k383 hu a2 a3
    let p1 := fun hu => k254 hu a0
    let p2 := of_not_ne (fun hu => k49 p0 p1 hu)
    let p3 := fun hu => k252 p2 hu
    let p4 := fun hu => k324 hu a2 a3 a1 p3
    let p5 := fun hu => k384 hu p4 p3 p1 a2
    let p6 := fun hu => k264 a0 hu
    let p7 := fun hu => k207 hu a0
    let p8 := of_not_ne (fun hu => k386 hu p5 p3 p6 p7 a1 p0 a3)
    let p9 := fun hu => k258 p8 hu
    let p10 := of_not_ne (fun hu => k381 p5 hu p9 p7 a1)
    let p11 := fun hu => k78 hu p8
    let p12 := fun hu => k164 hu p8
    let p13 := of_not_ne (fun hu => k17 a2 p12 hu)
    k356 p10 p11 p13
  have k388 : c 36 ≠ 0 → c 40 ≠ 1 → c 36 ≠ 2 → c 18 ≠ 0 → c 37 = 0 → c 9 ≠ 1 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k53 a0 hu a2)
    let p1 := fun hu => k78 hu p0
    let p2 := fun hu => k164 hu p0
    let p3 := of_not_ne (fun hu => k17 a6 p2 hu)
    let p4 := fun hu => k356 hu p1 p3
    let p5 := of_not_ne (fun hu => k381 a3 p4 a1 hu a5)
    let p6 := fun hu => k261 p0 hu
    let p7 := fun hu => k342 hu
    let p8 := of_not_ne (fun hu => k308 a4 p6 p7 hu)
    k32 p5 p8
  have k389 : c 40 ≠ 1 → c 36 ≠ 2 → c 12 ≠ 0 → c 18 ≠ 0 → c 37 = 0 → c 9 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k342 hu
    let p1 := of_not_ne (fun hu => k388 hu a0 a1 a3 a4 a5 a2)
    let p2 := fun hu => k257 p1 hu
    let p3 := of_not_ne (fun hu => k385 a0 p2 a3 hu a5)
    let p4 := fun hu => k32 p3 hu
    let p5 := of_not_ne (fun hu => k308 a4 hu p0 p4)
    let p6 := fun hu => k158 hu p5
    let p7 := of_not_ne (fun hu => k59 p2 a0 hu)
    let p8 := fun hu => k156 hu p7
    let p9 := of_not_ne (fun hu => k15 hu p6 p8)
    let p10 := fun hu => k151 p9 hu
    let p11 := fun hu => k373 hu
    let p12 := of_not_ne (fun hu => k38 p10 p11 hu)
    let p13 := of_not_ne (fun hu => k298 p5 hu p0 p8)
    let p14 := of_not_ne (fun hu => k296 p13 p8 hu)
    k231 p12 p14
  have k390 : c 40 = 1 → c 18 ≠ 0 → c 12 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k373 hu
    let p1 := fun hu => k196 hu a0
    let p2 := of_not_ne (fun hu => k27 a1 p1 hu)
    let p3 := fun hu => k194 p2 hu
    let p4 := of_not_ne (fun hu => k38 hu p0 p3)
    let p5 := fun hu => k151 hu p4
    let p6 := fun hu => k155 hu a0
    let p7 := fun hu => k383 hu a2 a3
    let p8 := of_not_ne (fun hu => k357 p7 hu a2 a3 p2)
    let p9 := fun hu => k159 hu p8
    k15 p5 p6 p9
  have k391 : c 18 ≠ 0 → c 9 ≠ 1 → c 12 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k270 hu
    let p1 := fun hu => k383 hu a2 a3
    let p2 := fun hu => k390 hu a0 a2 a3
    let p3 := fun hu => k387 hu a1 a2 a3
    let p4 := of_not_ne (fun hu => k55 hu p3 a3)
    let p5 := of_not_ne (fun hu => k389 p2 hu a2 a0 p4 a1)
    let p6 := fun hu => k262 p5 hu
    let p7 := fun hu => k357 p1 p6 a2 a3 hu
    let p8 := of_not_ne (fun hu => k27 a0 hu p7)
    let p9 := fun hu => k140 hu p8
    let p10 := fun hu => k130 hu p4
    let p11 := of_not_ne (fun hu => k11 p10 a1 hu)
    let p12 := fun hu => k124 p11 hu
    let p13 := of_not_ne (fun hu => k14 hu p9 p12)
    let p14 := fun hu => k145 p13 hu
    let p15 := fun hu => k342 hu
    let p16 := fun hu => k263 p4 hu
    let p17 := of_not_ne (fun hu => k64 p16 hu p6)
    let p18 := fun hu => k90 hu p17
    let p19 := of_not_ne (fun hu => k5 p15 p18 hu)
    let p20 := fun hu => k88 p19 hu
    let p21 := of_not_ne (fun hu => k57 p14 hu p20)
    let p22 := fun hu => k190 hu p21
    let p23 := of_not_ne (fun hu => k26 p0 p22 hu)
    let p24 := fun hu => k119 hu p23
    let p25 := fun hu => k294 hu p24
    let p26 := fun hu => k272 hu
    let p27 := fun hu => k266 p21 hu
    let p28 := of_not_ne (fun hu => k66 p26 p27 hu)
    let p29 := fun hu => k222 hu p28
    let p30 := fun hu => k287 hu p25 p29
    let p31 := fun hu => k380 hu a0 p2 a1
    let p32 := fun hu => k174 hu p28
    let p33 := of_not_ne (fun hu => k20 p31 hu p32)
    let p34 := fun hu => k72 hu p33
    let p35 := fun hu => k79 hu p5
    let p36 := of_not_ne (fun hu => k2 hu p34 p35)
    let p37 := fun hu => k74 p36 hu
    let p38 := of_not_ne (fun hu => k35 p37 hu p29)
    let p39 := fun hu => k217 p38 hu
    let p40 := fun hu => k68 p36 hu
    let p41 := fun hu => k165 hu p5
    let p42 := of_not_ne (fun hu => k17 a2 hu p41)
    let p43 := fun hu => k107 hu p42
    let p44 := of_not_ne (fun hu => k8 p40 p43 hu)
    let p45 := fun hu => k110 p44 hu
    k39 p30 p39 p45
  have k392 : c 9 ≠ 1 → c 12 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k391 hu a0 a1 a2)
    let p1 := fun hu => k198 p0 hu
    let p2 := fun hu => k314 hu
    let p3 := of_not_ne (fun hu => k67 p1 hu p2)
    let p4 := fun hu => k236 hu p3
    let p5 := fun hu => k192 p0 hu
    let p6 := fun hu => k373 hu
    let p7 := of_not_ne (fun hu => k38 p5 p6 hu)
    let p8 := fun hu => k231 p7 hu
    let p9 := of_not_ne (fun hu => k40 hu p4 p8)
    let p10 := fun hu => k201 hu p9
    let p11 := fun hu => k387 hu a0 a1 a2
    let p12 := of_not_ne (fun hu => k55 hu p11 a2)
    let p13 := fun hu => k130 hu p12
    let p14 := of_not_ne (fun hu => k11 p13 a0 hu)
    let p15 := fun hu => k126 p14 hu
    let p16 := of_not_ne (fun hu => k29 p10 hu p15)
    let p17 := of_not_ne (fun hu => k288 p16 hu p8)
    let p18 := fun hu => k263 p12 hu
    let p19 := fun hu => k153 hu p7
    let p20 := fun hu => k296 hu p19 p8
    let p21 := fun hu => k342 hu
    let p22 := fun hu => k298 hu p20 p21 p19
    let p23 := of_not_ne (fun hu => k64 p18 p22 hu)
    let p24 := fun hu => k262 hu p23
    let p25 := of_not_ne (fun hu => k384 p0 p15 p24 hu a1)
    let p26 := fun hu => k245 hu p25
    let p27 := fun hu => k129 p14 hu
    let p28 := of_not_ne (fun hu => k45 hu p26 p27)
    k180 p17 p28
  have k393 : c 14 = 2 → c 36 ≠ 2 → c 40 ≠ 1 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k172 a0 hu
    let p1 := of_not_ne (fun hu => k59 hu a2 p0)
    let p2 := fun hu => k257 hu p1
    let p3 := fun hu => k377 hu a0 p2
    let p4 := of_not_ne (fun hu => k17 a3 hu p3)
    let p5 := of_not_ne (fun hu => k53 p2 hu a1)
    k164 p4 p5
  have k394 : c 21 = 1 → c 11 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k149 hu a0
    let p1 := of_not_ne (fun hu => k15 hu p0 a1)
    let p2 := fun hu => k151 p1 hu
    let p3 := fun hu => k373 hu
    let p4 := of_not_ne (fun hu => k296 a0 a1 hu)
    let p5 := fun hu => k231 hu p4
    k38 p2 p3 p5
  have k395 : c 11 ≠ 2 → c 42 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k158 hu a1
    let p1 := of_not_ne (fun hu => k15 hu p0 a0)
    let p2 := fun hu => k394 hu a0
    let p3 := fun hu => k65 a1 hu
    let p4 := fun hu => k365 hu p3 p0
    let p5 := of_not_ne (fun hu => k33 hu p2 p4)
    k148 p1 p5
  have k396 : c 14 = 0 → c 40 ≠ 1 → c 37 = 0 → c 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k170 a0 hu
    let p1 := of_not_ne (fun hu => k59 p0 a1 hu)
    let p2 := fun hu => k156 hu p1
    let p3 := fun hu => k342 hu
    let p4 := fun hu => k136 hu a0
    let p5 := of_not_ne (fun hu => k14 p4 a3 hu)
    let p6 := fun hu => k144 p5 hu
    let p7 := of_not_ne (fun hu => k308 a2 hu p3 p6)
    k395 p2 p7
  have k397 : c 20 = 2 → c 14 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k144 hu a0
    let p1 := fun hu => k32 hu a0
    k376 a1 p0 p1
  have k398 : c 36 ≠ 2 → c 14 ≠ 0 → c 40 ≠ 1 → c 37 = 0 → c 12 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k338 a1 hu
    let p1 := fun hu => k393 hu a0 a2 a4
    let p2 := of_not_ne (fun hu => k20 a1 hu p1)
    let p3 := fun hu => k397 hu p2
    let p4 := of_not_ne (fun hu => k308 a3 hu p0 p3)
    let p5 := fun hu => k261 hu p4
    let p6 := of_not_ne (fun hu => k53 hu p5 a0)
    let p7 := of_not_ne (fun hu => k395 hu p4)
    let p8 := fun hu => k156 p7 hu
    let p9 := of_not_ne (fun hu => k59 hu a2 p8)
    k257 p6 p9
  have k399 : c 14 = 1 → c 6 ≠ 1 → c 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k173 a0 hu
    let p2 := of_not_ne (fun hu => k66 p0 p1 hu)
    let p3 := fun hu => k121 hu p2
    let p4 := fun hu => k294 hu p3
    let p5 := fun hu => k222 hu p2
    let p6 := fun hu => k287 hu p4 p5
    let p7 := fun hu => k72 hu a0
    let p8 := of_not_ne (fun hu => k2 hu p7 a2)
    let p9 := fun hu => k74 p8 hu
    let p10 := of_not_ne (fun hu => k35 p9 hu p5)
    let p11 := fun hu => k217 p10 hu
    let p12 := fun hu => k68 p8 hu
    let p13 := of_not_ne (fun hu => k8 p12 a1 hu)
    let p14 := fun hu => k110 p13 hu
    k39 p6 p11 p14
  have k400 : c 12 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k392 hu a0 a1)
    let p1 := fun hu => k134 p0 hu
    let p2 := fun hu => k314 hu
    let p3 := of_not_ne (fun hu => k67 hu p1 p2)
    let p4 := fun hu => k198 hu p3
    let p5 := fun hu => k390 hu p4 a0 a1
    let p6 := fun hu => k131 p0 hu
    let p7 := of_not_ne (fun hu => k55 hu p6 a1)
    let p8 := fun hu => k123 p0 hu
    let p9 := fun hu => k396 hu p5 p7 p8
    let p10 := of_not_ne (fun hu => k398 hu p9 p5 p7 a0)
    let p11 := fun hu => k165 hu p10
    let p12 := of_not_ne (fun hu => k17 a0 hu p11)
    let p13 := fun hu => k107 hu p12
    let p14 := fun hu => k79 hu p10
    let p15 := fun hu => k399 hu p13 p14
    let p16 := fun hu => k262 p10 hu
    let p17 := of_not_ne (fun hu => k20 p9 p15 hu)
    let p18 := fun hu => k138 hu p17
    k362 p0 p15 p16 a1 p18
  have k401 : c 37 = 0 → c 9 ≠ 1 → c 33 ≠ 2 → c 30 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k253 hu a0
    let p1 := of_not_ne (fun hu => k49 p0 hu a2)
    let p2 := fun hu => k245 hu p1
    let p3 := fun hu => k130 hu a0
    let p4 := of_not_ne (fun hu => k11 p3 a1 hu)
    let p5 := fun hu => k129 p4 hu
    k45 a3 p2 p5
  have k402 : c 30 = 2 → c 36 = 2 → c 14 = 2 → c 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k22 hu a2
    let p1 := fun hu => k262 a1 hu
    let p2 := fun hu => k138 hu a2
    let p3 := fun hu => k362 hu p0 p1 a3 p2
    let p4 := fun hu => k246 a0 hu
    let p5 := fun hu => k46 hu a0
    let p6 := fun hu => k401 hu p3 p4 p5
    let p7 := of_not_ne (fun hu => k55 p6 hu a3)
    let p8 := fun hu => k264 p7 hu
    let p9 := of_not_ne (fun hu => k64 hu p8 p1)
    let p10 := fun hu => k157 hu p9
    let p11 := fun hu => k254 hu p7
    let p12 := of_not_ne (fun hu => k49 hu p11 p4)
    let p13 := of_not_ne (fun hu => k378 a0 hu p12 a3)
    let p14 := fun hu => k229 hu p13
    let p15 := fun hu => k372 p1 hu
    let p16 := of_not_ne (fun hu => k38 p14 p15 hu)
    let p17 := fun hu => k153 hu p16
    let p18 := of_not_ne (fun hu => k15 p10 hu p17)
    let p19 := fun hu => k129 hu a0
    let p20 := of_not_ne (fun hu => k11 hu p3 p19)
    let p21 := fun hu => k122 p20 hu
    let p22 := of_not_ne (fun hu => k318 p13 hu p15)
    let p23 := fun hu => k28 p22 hu
    let p24 := of_not_ne (fun hu => k310 a2 p21 hu p23)
    k155 p18 p24
  have k403 : c 9 = 0 → c 26 ≠ 2 → c 11 ≠ 0 → c 14 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k133 a0 hu
    let p1 := fun hu => k314 hu
    let p2 := of_not_ne (fun hu => k67 p0 hu p1)
    let p3 := fun hu => k236 hu p2
    let p4 := of_not_ne (fun hu => k40 hu p3 a1)
    let p5 := fun hu => k229 hu p4
    let p6 := fun hu => k373 hu
    let p7 := of_not_ne (fun hu => k38 p5 p6 hu)
    let p8 := fun hu => k153 hu p7
    let p9 := of_not_ne (fun hu => k15 a2 hu p8)
    let p10 := fun hu => k122 a0 hu
    let p11 := of_not_ne (fun hu => k318 p4 hu p6)
    let p12 := fun hu => k28 p11 hu
    let p13 := of_not_ne (fun hu => k310 a3 p10 hu p12)
    k155 p9 p13
  have k404 : c 36 = 2 → c 14 = 2 → c 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k22 hu a1
    let p1 := fun hu => k262 a0 hu
    let p2 := fun hu => k138 hu a1
    let p3 := fun hu => k362 hu p0 p1 a2 p2
    let p4 := fun hu => k252 hu a0
    let p5 := of_not_ne (fun hu => k400 hu a2)
    let p6 := fun hu => k160 p5 hu
    let p7 := fun hu => k401 hu p3 p4 p6
    let p8 := of_not_ne (fun hu => k55 p7 hu a2)
    let p9 := fun hu => k264 p8 hu
    let p10 := of_not_ne (fun hu => k64 hu p9 p1)
    let p11 := fun hu => k157 hu p10
    let p12 := fun hu => k402 hu a0 a1 a2
    let p13 := of_not_ne (fun hu => k45 p6 hu p12)
    let p14 := fun hu => k181 hu p13
    let p15 := fun hu => k93 hu p5
    let p16 := fun hu => k268 hu
    let p17 := of_not_ne (fun hu => k6 p15 p16 hu)
    let p18 := fun hu => k96 p17 hu
    let p19 := of_not_ne (fun hu => k23 hu p14 p18)
    let p20 := fun hu => k175 p19 hu
    let p21 := fun hu => k274 hu
    let p22 := of_not_ne (fun hu => k25 p20 p21 hu)
    let p23 := fun hu => k184 p22 hu
    let p24 := fun hu => k403 hu p23 p11 a1
    let p25 := of_not_ne (fun hu => k11 p24 p3 hu)
    let p26 := fun hu => k126 p25 hu
    let p27 := of_not_ne (fun hu => k316 p19 p26 hu)
    let p28 := fun hu => k372 p1 hu
    let p29 := of_not_ne (fun hu => k318 p27 hu p28)
    let p30 := fun hu => k139 hu p29
    let p31 := fun hu => k28 p29 hu
    let p32 := of_not_ne (fun hu => k310 a1 p30 hu p31)
    let p33 := fun hu => k155 hu p32
    let p34 := fun hu => k192 p29 hu
    let p35 := of_not_ne (fun hu => k38 p34 p28 hu)
    let p36 := fun hu => k153 hu p35
    k15 p11 p33 p36
  have k405 : c 14 = 2 → c 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k400 hu a1)
    let p1 := fun hu => k163 p0 hu
    let p2 := fun hu => k404 hu a0 a1
    let p3 := of_not_ne (fun hu => k53 p1 hu p2)
    let p4 := fun hu => k251 hu p3
    let p5 := fun hu => k258 p3 hu
    let p6 := fun hu => k172 a0 hu
    let p7 := of_not_ne (fun hu => k59 hu p5 p6)
    let p8 := fun hu => k195 hu p7
    let p9 := fun hu => k373 hu
    let p10 := fun hu => k318 hu p8 p9
    let p11 := fun hu => k93 hu p0
    let p12 := fun hu => k268 hu
    let p13 := of_not_ne (fun hu => k6 p11 p12 hu)
    let p14 := fun hu => k96 p13 hu
    let p15 := fun hu => k160 p0 hu
    let p16 := fun hu => k319 hu p10 p14 p15
    let p17 := fun hu => k320 hu p16 p10 p15 a1 p4
    let p18 := of_not_ne (fun hu => k23 hu p17 p14)
    let p19 := fun hu => k175 p18 hu
    let p20 := fun hu => k274 hu
    let p21 := of_not_ne (fun hu => k25 p19 p20 hu)
    let p22 := fun hu => k184 p21 hu
    let p23 := fun hu => k154 hu p7
    let p24 := fun hu => k403 hu p22 p23 a0
    let p25 := fun hu => k102 hu p0
    let p26 := fun hu => k273 hu
    let p27 := of_not_ne (fun hu => k7 p25 p26 hu)
    let p28 := fun hu => k105 p27 hu
    let p29 := fun hu => k18 p0 hu
    let p30 := fun hu => k106 hu p0
    let p31 := fun hu => k315 hu p10 p24 p28 p29 p30
    let p32 := of_not_ne (fun hu => k49 hu p4 p31)
    let p33 := of_not_ne (fun hu => k11 p24 hu p16)
    let p34 := fun hu => k131 p33 hu
    let p35 := of_not_ne (fun hu => k55 hu p34 a1)
    k253 p32 p35
  have k406 : c 9 = 1 → c 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k134 a0 hu
    let p1 := fun hu => k314 hu
    let p2 := of_not_ne (fun hu => k67 hu p0 p1)
    let p3 := fun hu => k198 hu p2
    let p4 := fun hu => k131 a0 hu
    let p5 := of_not_ne (fun hu => k55 hu p4 a1)
    let p6 := fun hu => k253 hu p5
    let p7 := of_not_ne (fun hu => k400 hu a1)
    let p8 := fun hu => k160 p7 hu
    let p9 := fun hu => k128 a0 hu
    let p10 := of_not_ne (fun hu => k45 p8 p9 hu)
    let p11 := fun hu => k246 p10 hu
    let p12 := of_not_ne (fun hu => k49 p6 hu p11)
    let p13 := fun hu => k112 hu p12
    let p14 := fun hu => k106 hu p7
    let p15 := of_not_ne (fun hu => k8 p14 p13 hu)
    let p16 := fun hu => k70 hu p15
    let p17 := fun hu => k399 hu p13 p16
    let p18 := fun hu => k405 hu a1
    let p19 := of_not_ne (fun hu => k20 hu p17 p18)
    let p20 := fun hu => k123 a0 hu
    let p21 := of_not_ne (fun hu => k396 p19 hu p5 p20)
    let p22 := fun hu => k196 hu p21
    let p23 := fun hu => k163 p7 hu
    let p24 := fun hu => k251 p12 hu
    let p25 := of_not_ne (fun hu => k53 p23 p24 hu)
    let p26 := fun hu => k262 p25 hu
    let p27 := of_not_ne (fun hu => k362 a0 p17 p26 a1 hu)
    let p28 := fun hu => k141 p27 hu
    k27 p3 p22 p28
  have k407 : c 26 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k406 hu a1
    let p1 := of_not_ne (fun hu => k400 hu a1)
    let p2 := of_not_ne (fun hu => k345 p1 hu a0 p0)
    let p3 := fun hu => k126 hu p2
    let p4 := of_not_ne (fun hu => k11 hu p0 p3)
    let p5 := fun hu => k133 p4 hu
    let p6 := fun hu => k203 p2 hu
    let p7 := of_not_ne (fun hu => k40 a0 hu p6)
    let p8 := fun hu => k236 p7 hu
    let p9 := fun hu => k314 hu
    k67 p5 p8 p9
  have k408 : c 40 = 1 → c 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k155 hu a0
    let p1 := of_not_ne (fun hu => k407 hu a1)
    let p2 := fun hu => k229 hu p1
    let p3 := fun hu => k373 hu
    let p4 := of_not_ne (fun hu => k38 p2 p3 hu)
    let p5 := fun hu => k153 hu p4
    let p6 := of_not_ne (fun hu => k15 hu p0 p5)
    let p7 := fun hu => k394 hu p5
    let p8 := of_not_ne (fun hu => k400 hu a1)
    let p9 := fun hu => k171 hu a0
    let p10 := fun hu => k405 hu a1
    let p11 := of_not_ne (fun hu => k20 hu p9 p10)
    let p12 := fun hu => k71 hu p11
    let p13 := of_not_ne (fun hu => k331 p8 p12 hu)
    let p14 := fun hu => k262 p13 hu
    let p15 := fun hu => k365 hu p14 p0
    let p16 := of_not_ne (fun hu => k33 hu p7 p15)
    k148 p6 p16
  have k409 : c 37 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k400 hu a0)
    let p1 := of_not_ne (fun hu => k407 hu a0)
    let p2 := fun hu => k373 hu
    let p3 := of_not_ne (fun hu => k318 p1 hu p2)
    let p4 := fun hu => k195 p3 hu
    let p5 := fun hu => k408 hu a0
    let p6 := of_not_ne (fun hu => k59 p4 p5 hu)
    let p7 := fun hu => k259 hu p6
    let p8 := of_not_ne (fun hu => k331 p0 hu p7)
    let p9 := fun hu => k71 p8 hu
    let p10 := fun hu => k405 hu a0
    let p11 := of_not_ne (fun hu => k20 p9 hu p10)
    let p12 := fun hu => k4 p8 hu
    let p13 := of_not_ne (fun hu => k399 p11 hu p12)
    let p14 := fun hu => k9 p13 hu
    let p15 := of_not_ne (fun hu => k279 p0 p14 hu)
    let p16 := fun hu => k272 hu
    let p17 := fun hu => k173 p11 hu
    let p18 := of_not_ne (fun hu => k66 p16 p17 hu)
    let p19 := fun hu => k222 hu p18
    let p20 := of_not_ne (fun hu => k287 p15 hu p19)
    let p21 := fun hu => k121 hu p18
    k294 p20 p21
  have k410 : c 9 = 2 → False := fun a0 =>
    let p0 := fun hu => k132 a0 hu
    k409 p0
  have k411 : c 20 = 2 → False := fun a0 =>
    let p0 := fun hu => k208 a0 hu
    k409 p0
  have k412 : c 33 = 2 → False := fun a0 =>
    let p0 := fun hu => k255 a0 hu
    k409 p0
  have k413 : c 42 = 2 → False := fun a0 =>
    let p0 := fun hu => k265 hu a0
    k409 p0
  have k414 : c 14 = 1 → c 0 ≠ 2 → c 12 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k399 a0 hu a1)
    let p1 := fun hu => k9 p0 hu
    let p2 := of_not_ne (fun hu => k279 a2 p1 hu)
    let p3 := fun hu => k272 hu
    let p4 := fun hu => k173 a0 hu
    let p5 := of_not_ne (fun hu => k66 p3 p4 hu)
    let p6 := fun hu => k222 hu p5
    let p7 := of_not_ne (fun hu => k287 p2 hu p6)
    let p8 := fun hu => k121 hu p5
    k294 p7 p8
  have k415 : c 9 ≠ 1 → c 36 ≠ 0 → c 36 ≠ 2 → c 40 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k53 a1 hu a2)
    let p1 := fun hu => k164 hu p0
    let p2 := fun hu => k410 hu
    let p3 := of_not_ne (fun hu => k11 hu a0 p2)
    let p4 := fun hu => k133 p3 hu
    let p5 := fun hu => k314 hu
    let p6 := of_not_ne (fun hu => k67 p4 hu p5)
    let p7 := fun hu => k211 hu p6
    let p8 := fun hu => k127 p3 hu
    let p9 := fun hu => k382 hu a3 p7 a0 a1 p8
    let p10 := of_not_ne (fun hu => k17 hu p1 p9)
    let p11 := fun hu => k261 p0 hu
    let p12 := fun hu => k413 hu
    let p13 := of_not_ne (fun hu => k64 hu p11 p12)
    let p14 := fun hu => k157 hu p13
    let p15 := of_not_ne (fun hu => k331 p10 hu a2)
    let p16 := fun hu => k71 p15 hu
    let p17 := fun hu => k4 p15 hu
    let p18 := fun hu => k414 hu p17 p10
    let p19 := of_not_ne (fun hu => k20 p16 p18 hu)
    let p20 := of_not_ne (fun hu => k403 p3 hu p14 p19)
    let p21 := fun hu => k203 hu p20
    let p22 := fun hu => k41 hu p20
    k345 p10 p21 p22 a0
  have k416 : c 36 ≠ 0 → c 36 ≠ 2 → c 40 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k53 a0 hu a1)
    let p1 := of_not_ne (fun hu => k415 hu a0 a1 a2)
    let p2 := fun hu => k128 p1 hu
    let p3 := fun hu => k412 hu
    let p4 := of_not_ne (fun hu => k368 p0 p2 p3 hu)
    let p5 := of_not_ne (fun hu => k331 p4 hu a1)
    let p6 := fun hu => k71 p5 hu
    let p7 := fun hu => k4 p5 hu
    let p8 := fun hu => k414 hu p7 p4
    let p9 := fun hu => k411 hu
    let p10 := fun hu => k364 hu p9 p4
    let p11 := fun hu => k123 p1 hu
    let p12 := of_not_ne (fun hu => k14 p10 p11 hu)
    let p13 := fun hu => k138 p12 hu
    k20 p6 p8 p13
  have k417 : c 36 = 0 → c 40 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k257 a0 hu
    let p1 := of_not_ne (fun hu => k59 p0 a1 hu)
    let p2 := fun hu => k156 hu p1
    let p3 := fun hu => k260 a0 hu
    let p4 := fun hu => k413 hu
    let p5 := of_not_ne (fun hu => k64 p3 hu p4)
    k395 p2 p5
  have k418 : c 10 = 0 → c 38 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k136 a0 hu
    let p1 := fun hu => k338 p0 hu
    let p2 := fun hu => k142 a0 hu
    let p3 := fun hu => k411 hu
    let p4 := of_not_ne (fun hu => k31 p2 hu p3)
    let p5 := fun hu => k81 hu p4
    let p6 := fun hu => k145 a0 hu
    let p7 := of_not_ne (fun hu => k57 p6 a1 hu)
    let p8 := fun hu => k88 hu p7
    k5 p1 p5 p8
  have k419 : c 12 = 1 → c 40 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k417 hu a1
    let p2 := fun hu => k164 a0 hu
    let p3 := of_not_ne (fun hu => k53 p1 p2 hu)
    let p4 := fun hu => k259 p3 hu
    let p5 := of_not_ne (fun hu => k59 hu a1 p4)
    let p6 := fun hu => k170 hu p5
    let p7 := fun hu => k107 hu a0
    let p8 := fun hu => k79 hu p3
    let p9 := fun hu => k399 hu p7 p8
    let p10 := of_not_ne (fun hu => k20 p6 p9 hu)
    let p11 := fun hu => k174 p10 hu
    let p12 := of_not_ne (fun hu => k66 p0 hu p11)
    let p13 := fun hu => k266 hu p12
    let p14 := fun hu => k418 hu p13
    let p15 := fun hu => k138 hu p10
    let p16 := of_not_ne (fun hu => k14 p14 hu p15)
    let p17 := fun hu => k123 hu p16
    let p18 := fun hu => k410 hu
    let p19 := of_not_ne (fun hu => k11 hu p17 p18)
    let p20 := fun hu => k161 a0 hu
    let p21 := fun hu => k154 hu p5
    let p22 := of_not_ne (fun hu => k403 p19 hu p21 p10)
    let p23 := fun hu => k203 hu p22
    let p24 := fun hu => k195 hu p5
    let p25 := fun hu => k373 hu
    let p26 := fun hu => k318 hu p24 p25
    let p27 := fun hu => k316 hu p23 p26
    k349 p19 p20 p27 p23
  have k420 : c 36 ≠ 0 → c 40 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k411 hu
    let p1 := fun hu => k419 hu a1
    let p2 := of_not_ne (fun hu => k416 a0 hu a1)
    let p3 := fun hu => k165 hu p2
    let p4 := of_not_ne (fun hu => k17 hu p1 p3)
    let p5 := fun hu => k364 hu p0 p4
    let p6 := fun hu => k259 p2 hu
    let p7 := of_not_ne (fun hu => k59 hu a1 p6)
    let p8 := fun hu => k170 hu p7
    let p9 := fun hu => k79 hu p2
    let p10 := fun hu => k414 hu p9 p4
    let p11 := of_not_ne (fun hu => k20 p8 p10 hu)
    let p12 := fun hu => k138 hu p11
    let p13 := of_not_ne (fun hu => k14 p5 hu p12)
    let p14 := fun hu => k123 hu p13
    let p15 := fun hu => k410 hu
    let p16 := of_not_ne (fun hu => k11 hu p14 p15)
    let p17 := fun hu => k195 hu p7
    let p18 := fun hu => k373 hu
    let p19 := fun hu => k318 hu p17 p18
    let p20 := of_not_ne (fun hu => k345 p4 hu p19 p14)
    let p21 := fun hu => k203 p20 hu
    let p22 := fun hu => k154 hu p7
    k403 p16 p21 p22 p11
  have k421 : c 40 = 0 → False := fun a0 =>
    let p0 := fun hu => k257 hu a0
    let p1 := fun hu => k60 a0 hu
    k420 p0 p1
  have k422 : c 11 = 1 → False := fun a0 =>
    let p0 := fun hu => k155 a0 hu
    let p1 := fun hu => k417 hu p0
    k420 p1 p0
  have k423 : c 14 = 1 → False := fun a0 =>
    let p0 := fun hu => k171 a0 hu
    let p1 := fun hu => k417 hu p0
    k420 p1 p0
  have k424 : c 18 = 1 → False := fun a0 =>
    let p0 := fun hu => k196 a0 hu
    let p1 := fun hu => k417 hu p0
    k420 p1 p0
  have k425 : c 21 = 2 → False := fun a0 =>
    let p0 := fun hu => k422 hu
    let p1 := fun hu => k150 hu a0
    let p2 := of_not_ne (fun hu => k15 hu p0 p1)
    let p3 := fun hu => k395 p1 hu
    let p4 := fun hu => k413 hu
    let p5 := of_not_ne (fun hu => k64 hu p3 p4)
    k157 p2 p5
  have k426 : c 11 = 0 → False := fun a0 =>
    let p0 := fun hu => k148 a0 hu
    let p1 := fun hu => k16 a0 hu
    let p2 := fun hu => k394 hu p1
    let p3 := fun hu => k425 hu
    k33 p0 p2 p3
  have k427 : c 11 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k426 hu
    let p1 := fun hu => k422 hu
    k15 p0 p1 a0
  have k428 : c 24 = 2 → False := fun a0 =>
    let p0 := fun hu => k153 hu a0
    k427 p0
  have k429 : c 24 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k373 hu
    let p1 := fun hu => k428 hu
    k38 a0 p0 p1
  have k430 : c 18 = 0 → False := fun a0 =>
    let p0 := fun hu => k192 a0 hu
    k429 p0
  have k431 : c 26 = 0 → False := fun a0 =>
    let p0 := fun hu => k229 hu a0
    k429 p0
  have k432 : c 18 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k430 hu
    let p1 := fun hu => k424 hu
    k27 p0 p1 a0
  have k433 : c 10 = 1 → False := fun a0 =>
    let p0 := fun hu => k431 hu
    let p1 := fun hu => k123 hu a0
    let p2 := fun hu => k410 hu
    let p3 := of_not_ne (fun hu => k11 hu p1 p2)
    let p4 := fun hu => k133 p3 hu
    let p5 := fun hu => k314 hu
    let p6 := of_not_ne (fun hu => k67 p4 hu p5)
    let p7 := fun hu => k236 hu p6
    let p8 := of_not_ne (fun hu => k40 p0 p7 hu)
    let p9 := fun hu => k203 hu p8
    let p10 := fun hu => k345 hu p9 p0 p1
    let p11 := fun hu => k316 hu p9 p0
    let p12 := of_not_ne (fun hu => k349 p3 hu p11 p9)
    let p13 := fun hu => k161 hu p12
    let p14 := fun hu => k425 hu
    let p15 := fun hu => k143 a0 hu
    let p16 := fun hu => k421 hu
    let p17 := fun hu => k422 hu
    let p18 := of_not_ne (fun hu => k348 hu p14 p11 p9 p15 p1 p16 p17)
    let p19 := fun hu => k165 hu p18
    k17 p10 p13 p19
  have k434 : c 10 = 0 → False := fun a0 =>
    let p0 := fun hu => k272 hu
    let p1 := of_not_ne (fun hu => k418 a0 hu)
    let p2 := fun hu => k266 p1 hu
    let p3 := fun hu => k136 a0 hu
    let p4 := fun hu => k423 hu
    let p5 := of_not_ne (fun hu => k20 p3 p4 hu)
    let p6 := fun hu => k174 p5 hu
    k66 p0 p2 p6
  have k435 : c 10 = 2 → False := fun a0 =>
    let p0 := fun hu => k141 a0 hu
    k432 p0
  have k436 : False := 
    let p0 := fun hu => k434 hu
    let p1 := fun hu => k433 hu
    let p2 := fun hu => k435 hu
    k14 p0 p1 p2
  exact k436
