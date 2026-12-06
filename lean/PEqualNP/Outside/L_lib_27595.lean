import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27595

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

end PEqualNP.Outside.L_lib_27595

open PEqualNP.Outside.L_lib_27595 in
theorem PEqualNP.Outside.L_lib_27595 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 9), (0, 11), (0, 13), (0, 29), (0, 46), (1, 10), (1, 16), (1, 23), (1, 35), (1, 47), (2, 28), (2, 30), (2, 31), (2, 32), (2, 48), (3, 14), (3, 24), (3, 37), (3, 44), (4, 22), (4, 27), (4, 40), (4, 42), (5, 21), (5, 25), (5, 30), (5, 34), (6, 27), (6, 38), (6, 40), (6, 43), (7, 14), (7, 20), (7, 33), (8, 10), (8, 27), (8, 47), (9, 18), (9, 19), (9, 35), (10, 28), (10, 34), (11, 18), (11, 21), (11, 25), (12, 21), (12, 24), (12, 33), (12, 38), (12, 43), (13, 14), (13, 20), (13, 44), (14, 26), (15, 17), (15, 18), (15, 19), (15, 23), (16, 30), (16, 34), (16, 48), (17, 27), (17, 31), (17, 40), (18, 22), (19, 31), (19, 48), (20, 24), (20, 37), (21, 36), (22, 23), (22, 25), (23, 27), (24, 26), (25, 42), (26, 33), (27, 28), (27, 39), (27, 41), (27, 45), (28, 42), (29, 35), (29, 44), (30, 36), (31, 39), (32, 36), (32, 39), (32, 45), (33, 37), (33, 44), (34, 42), (35, 46), (35, 48), (36, 43), (38, 41), (38, 46), (41, 47), (43, 45), (46, 47)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 4) (col0 27) (col0 n)
  have h : ∀ e ∈ [(0, 9), (0, 11), (0, 13), (0, 29), (0, 46), (1, 10), (1, 16), (1, 23), (1, 35), (1, 47), (2, 28), (2, 30), (2, 31), (2, 32), (2, 48), (3, 14), (3, 24), (3, 37), (3, 44), (4, 22), (4, 27), (4, 40), (4, 42), (5, 21), (5, 25), (5, 30), (5, 34), (6, 27), (6, 38), (6, 40), (6, 43), (7, 14), (7, 20), (7, 33), (8, 10), (8, 27), (8, 47), (9, 18), (9, 19), (9, 35), (10, 28), (10, 34), (11, 18), (11, 21), (11, 25), (12, 21), (12, 24), (12, 33), (12, 38), (12, 43), (13, 14), (13, 20), (13, 44), (14, 26), (15, 17), (15, 18), (15, 19), (15, 23), (16, 30), (16, 34), (16, 48), (17, 27), (17, 31), (17, 40), (18, 22), (19, 31), (19, 48), (20, 24), (20, 37), (21, 36), (22, 23), (22, 25), (23, 27), (24, 26), (25, 42), (26, 33), (27, 28), (27, 39), (27, 41), (27, 45), (28, 42), (29, 35), (29, 44), (30, 36), (31, 39), (32, 36), (32, 39), (32, 45), (33, 37), (33, 44), (34, 42), (35, 46), (35, 48), (36, 43), (38, 41), (38, 46), (41, 47), (43, 45), (46, 47)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 4) (col0 27) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 4 = 0 := perm_left (col0 4) (col0 27)
  have cv0 : c 27 = 1 := perm_right (col0 4) (col0 27) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e22, h⟩ := peel h
  have ⟨e23, h⟩ := peel h
  have ⟨e24, h⟩ := peel h
  have ⟨e25, h⟩ := peel h
  have ⟨e26, h⟩ := peel h
  have ⟨e27, h⟩ := peel h
  have ⟨e28, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨e87, h⟩ := peel h
  have ⟨e88, h⟩ := peel h
  have ⟨e89, h⟩ := peel h
  have ⟨e90, h⟩ := peel h
  have ⟨e91, h⟩ := peel h
  have ⟨e92, h⟩ := peel h
  have ⟨e93, h⟩ := peel h
  have ⟨e94, h⟩ := peel h
  have ⟨e95, h⟩ := peel h
  have ⟨e96, h⟩ := peel h
  have ⟨e97, h⟩ := peel h
  have e98 := (peel h).1
  have k0 : c 4 ≠ 0 → False := fun h => h cu0
  have k1 : c 27 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 1 = 0 → c 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k7 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k8 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k9 : c 3 = 0 → c 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k10 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k11 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k12 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k13 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k14 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k15 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k16 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k17 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k18 : c 10 = 0 → c 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k20 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k21 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k22 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k23 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k24 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k25 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k26 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k27 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k28 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k29 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k30 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k31 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k32 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k33 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k34 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k35 : c 21 = 0 → c 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k36 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k38 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k39 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k40 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k41 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k42 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k43 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k44 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k45 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k46 : c 30 = 1 → c 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k47 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k48 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k49 : c 32 = 0 → c 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k50 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k51 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k52 : c 34 = 1 → c 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k54 : c 35 = 0 → c 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k55 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k56 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k57 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k58 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k59 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k60 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k61 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k62 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k63 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k64 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k65 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k66 : c 43 = 0 → c 43 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k67 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k68 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k69 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k70 : c 46 = 0 → c 46 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k71 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k72 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k73 : c 0 = 0 → c 9 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k74 : c 0 = 1 → c 9 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k75 : c 0 = 2 → c 9 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k76 : c 0 = 0 → c 11 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k77 : c 0 = 1 → c 11 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k78 : c 0 = 2 → c 11 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k79 : c 0 = 0 → c 13 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k80 : c 0 = 1 → c 13 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k81 : c 0 = 2 → c 13 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k82 : c 0 = 2 → c 29 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k83 : c 0 = 0 → c 46 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k84 : c 0 = 1 → c 46 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k85 : c 0 = 2 → c 46 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k86 : c 1 = 0 → c 10 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k87 : c 1 = 1 → c 10 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k88 : c 1 = 2 → c 10 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k89 : c 1 = 0 → c 16 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k90 : c 1 = 1 → c 16 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k91 : c 1 = 2 → c 16 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k92 : c 1 = 0 → c 23 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k93 : c 1 = 2 → c 23 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k94 : c 1 = 0 → c 35 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k95 : c 1 = 1 → c 35 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k96 : c 1 = 2 → c 35 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k97 : c 1 = 0 → c 47 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k98 : c 1 = 1 → c 47 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k99 : c 1 = 2 → c 47 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k100 : c 2 = 0 → c 28 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k101 : c 2 = 2 → c 28 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k102 : c 2 = 0 → c 30 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k103 : c 2 = 1 → c 30 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k104 : c 2 = 2 → c 30 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k105 : c 2 = 0 → c 31 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k106 : c 2 = 1 → c 31 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k107 : c 2 = 2 → c 31 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k108 : c 2 = 0 → c 32 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k109 : c 2 = 1 → c 32 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k110 : c 2 = 2 → c 32 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k111 : c 2 = 0 → c 48 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k112 : c 2 = 1 → c 48 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k113 : c 2 = 2 → c 48 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k114 : c 3 = 0 → c 14 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k115 : c 3 = 1 → c 14 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k116 : c 3 = 2 → c 14 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k117 : c 3 = 0 → c 24 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k118 : c 3 = 1 → c 24 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k119 : c 3 = 2 → c 24 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k120 : c 3 = 0 → c 37 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k121 : c 3 = 1 → c 37 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k122 : c 3 = 2 → c 37 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k123 : c 3 = 0 → c 44 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k124 : c 3 = 1 → c 44 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k125 : c 3 = 2 → c 44 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k126 : c 4 = 0 → c 22 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k127 : c 4 = 0 → c 42 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k128 : c 5 = 0 → c 21 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k129 : c 5 = 1 → c 21 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k130 : c 5 = 2 → c 21 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k131 : c 5 = 0 → c 25 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k132 : c 5 = 1 → c 25 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k133 : c 5 = 2 → c 25 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k134 : c 5 = 0 → c 30 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k135 : c 5 = 1 → c 30 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k136 : c 5 = 2 → c 30 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k137 : c 5 = 0 → c 34 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k138 : c 5 = 1 → c 34 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k139 : c 5 = 2 → c 34 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k140 : c 6 = 1 → c 27 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k141 : c 6 = 0 → c 38 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k142 : c 6 = 2 → c 38 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k143 : c 6 = 0 → c 43 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k144 : c 6 = 2 → c 43 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k145 : c 7 = 0 → c 14 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k146 : c 7 = 1 → c 14 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k147 : c 7 = 2 → c 14 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k148 : c 7 = 0 → c 20 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k149 : c 7 = 1 → c 20 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k150 : c 7 = 2 → c 20 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k151 : c 7 = 0 → c 33 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k152 : c 7 = 1 → c 33 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k153 : c 7 = 2 → c 33 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k154 : c 8 = 0 → c 10 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k155 : c 8 = 2 → c 10 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k156 : c 8 = 1 → c 27 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k157 : c 8 = 0 → c 47 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k158 : c 8 = 2 → c 47 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k159 : c 9 = 0 → c 18 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k160 : c 9 = 1 → c 18 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k161 : c 9 = 2 → c 18 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k162 : c 9 = 0 → c 19 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k163 : c 9 = 1 → c 19 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k164 : c 9 = 2 → c 19 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k165 : c 9 = 0 → c 35 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k166 : c 9 = 1 → c 35 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k167 : c 9 = 2 → c 35 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k168 : c 10 = 0 → c 28 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k169 : c 10 = 2 → c 28 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k170 : c 10 = 0 → c 34 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k171 : c 10 = 1 → c 34 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k172 : c 10 = 2 → c 34 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k173 : c 11 = 0 → c 18 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k174 : c 11 = 1 → c 18 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k175 : c 11 = 2 → c 18 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k176 : c 11 = 0 → c 21 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k177 : c 11 = 1 → c 21 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k178 : c 11 = 2 → c 21 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k179 : c 11 = 0 → c 25 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k180 : c 11 = 1 → c 25 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k181 : c 11 = 2 → c 25 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k182 : c 12 = 0 → c 21 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k183 : c 12 = 1 → c 21 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k184 : c 12 = 2 → c 21 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k185 : c 12 = 0 → c 24 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k186 : c 12 = 1 → c 24 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k187 : c 12 = 2 → c 24 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k188 : c 12 = 0 → c 33 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k189 : c 12 = 1 → c 33 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k190 : c 12 = 2 → c 33 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k191 : c 12 = 0 → c 38 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k192 : c 12 = 1 → c 38 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k193 : c 12 = 2 → c 38 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k194 : c 12 = 0 → c 43 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k195 : c 12 = 1 → c 43 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k196 : c 12 = 2 → c 43 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k197 : c 13 = 0 → c 14 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k198 : c 13 = 1 → c 14 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k199 : c 13 = 2 → c 14 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k200 : c 13 = 0 → c 20 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k201 : c 13 = 1 → c 20 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k202 : c 13 = 2 → c 20 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k203 : c 13 = 0 → c 44 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k204 : c 13 = 1 → c 44 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k205 : c 13 = 2 → c 44 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k206 : c 14 = 0 → c 26 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k207 : c 14 = 1 → c 26 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k208 : c 14 = 2 → c 26 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k209 : c 15 = 0 → c 17 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k210 : c 15 = 2 → c 17 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k211 : c 15 = 0 → c 18 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k212 : c 15 = 1 → c 18 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k213 : c 15 = 2 → c 18 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k214 : c 15 = 1 → c 19 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k215 : c 15 = 2 → c 19 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k216 : c 15 = 0 → c 23 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k217 : c 15 = 2 → c 23 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k218 : c 16 = 0 → c 30 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k219 : c 16 = 1 → c 30 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k220 : c 16 = 2 → c 30 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k221 : c 16 = 0 → c 34 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k222 : c 16 = 1 → c 34 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k223 : c 16 = 2 → c 34 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k224 : c 16 = 0 → c 48 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k225 : c 16 = 1 → c 48 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k226 : c 16 = 2 → c 48 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k227 : c 17 = 1 → c 27 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k228 : c 17 = 0 → c 31 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k229 : c 17 = 2 → c 31 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k230 : c 18 = 1 → c 22 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k231 : c 18 = 2 → c 22 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k232 : c 19 = 0 → c 31 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k233 : c 19 = 1 → c 31 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k234 : c 19 = 2 → c 31 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k235 : c 19 = 0 → c 48 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k236 : c 19 = 1 → c 48 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k237 : c 19 = 2 → c 48 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k238 : c 20 = 0 → c 24 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k239 : c 20 = 1 → c 24 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k240 : c 20 = 2 → c 24 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k241 : c 20 = 0 → c 37 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k242 : c 20 = 1 → c 37 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k243 : c 20 = 2 → c 37 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k244 : c 21 = 0 → c 36 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k245 : c 21 = 1 → c 36 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k246 : c 21 = 2 → c 36 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k247 : c 22 = 2 → c 23 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k248 : c 22 = 1 → c 25 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k249 : c 22 = 2 → c 25 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k250 : c 23 = 1 → c 27 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k251 : c 24 = 0 → c 26 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k252 : c 24 = 1 → c 26 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k253 : c 24 = 2 → c 26 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k254 : c 25 = 1 → c 42 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k255 : c 25 = 2 → c 42 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k256 : c 26 = 0 → c 33 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k257 : c 26 = 1 → c 33 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k258 : c 26 = 2 → c 33 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k259 : c 27 = 1 → c 28 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k260 : c 27 = 1 → c 39 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k261 : c 27 = 1 → c 41 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k262 : c 27 = 1 → c 45 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k263 : c 28 = 2 → c 42 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k264 : c 29 = 1 → c 35 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k265 : c 29 = 0 → c 44 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k266 : c 30 = 0 → c 36 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k267 : c 30 = 1 → c 36 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k268 : c 30 = 2 → c 36 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k269 : c 31 = 0 → c 39 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k270 : c 31 = 2 → c 39 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k271 : c 32 = 0 → c 36 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k272 : c 32 = 1 → c 36 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k273 : c 32 = 2 → c 36 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k274 : c 32 = 0 → c 39 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k275 : c 32 = 2 → c 39 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k276 : c 32 = 0 → c 45 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k277 : c 32 = 2 → c 45 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k278 : c 33 = 0 → c 37 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k279 : c 33 = 1 → c 37 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k280 : c 33 = 2 → c 37 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k281 : c 33 = 0 → c 44 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k282 : c 33 = 1 → c 44 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k283 : c 33 = 2 → c 44 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k284 : c 34 = 1 → c 42 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k285 : c 34 = 2 → c 42 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k286 : c 35 = 0 → c 46 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k287 : c 35 = 1 → c 46 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k288 : c 35 = 2 → c 46 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k289 : c 35 = 0 → c 48 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k290 : c 35 = 1 → c 48 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k291 : c 35 = 2 → c 48 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k292 : c 36 = 0 → c 43 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k293 : c 36 = 1 → c 43 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k294 : c 36 = 2 → c 43 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k295 : c 38 = 0 → c 41 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k296 : c 38 = 2 → c 41 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k297 : c 38 = 0 → c 46 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k298 : c 38 = 1 → c 46 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k299 : c 38 = 2 → c 46 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k300 : c 41 = 0 → c 47 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k301 : c 41 = 2 → c 47 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k302 : c 43 = 0 → c 45 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k303 : c 43 = 2 → c 45 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k304 : c 46 = 0 → c 47 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k305 : c 46 = 1 → c 47 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k306 : c 46 = 2 → c 47 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k307 : c 22 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k126 p0 a0
  have k308 : c 42 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k127 p0 a0
  have k309 : c 6 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k140 a0 p0
  have k310 : c 8 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k156 a0 p0
  have k311 : c 17 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k227 a0 p0
  have k312 : c 23 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k250 a0 p0
  have k313 : c 28 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k259 p0 a0
  have k314 : c 39 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k260 p0 a0
  have k315 : c 41 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k261 p0 a0
  have k316 : c 45 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k262 p0 a0
  have k317 : c 45 = 2 → c 36 ≠ 2 → c 32 ≠ 1 → c 43 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k277 hu a0
    let p1 := of_not_ne (fun hu => k48 hu a2 p0)
    let p2 := fun hu => k271 p1 hu
    let p3 := fun hu => k303 hu a0
    let p4 := of_not_ne (fun hu => k65 a3 hu p3)
    let p5 := fun hu => k293 hu p4
    k55 p2 p5 a1
  have k318 : c 26 = 2 → c 20 ≠ 2 → c 44 = 2 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k253 hu a0
    let p1 := of_not_ne (fun hu => k39 a3 hu p0)
    let p2 := fun hu => k239 hu p1
    let p3 := of_not_ne (fun hu => k33 hu p2 a1)
    let p4 := fun hu => k200 hu p3
    let p5 := fun hu => k205 hu a2
    let p6 := of_not_ne (fun hu => k24 p4 hu p5)
    let p7 := fun hu => k118 hu p1
    let p8 := fun hu => k125 hu a2
    let p9 := of_not_ne (fun hu => k8 hu p7 p8)
    let p10 := fun hu => k114 p9 hu
    let p11 := fun hu => k208 hu a0
    let p12 := of_not_ne (fun hu => k25 p10 hu p11)
    k198 p6 p12
  have k319 : c 20 = 0 → c 14 ≠ 0 → c 7 ≠ 1 → c 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k200 hu a0
    let p1 := of_not_ne (fun hu => k24 p0 hu a3)
    let p2 := fun hu => k198 p1 hu
    let p3 := fun hu => k148 hu a0
    let p4 := of_not_ne (fun hu => k13 p3 a2 hu)
    let p5 := fun hu => k147 p4 hu
    k25 a1 p2 p5
  have k320 : c 0 = 2 → c 18 ≠ 2 → c 11 ≠ 1 → c 9 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k78 a0 hu
    let p1 := of_not_ne (fun hu => k19 hu a2 p0)
    let p2 := fun hu => k173 p1 hu
    let p3 := fun hu => k75 a0 hu
    let p4 := of_not_ne (fun hu => k15 a3 hu p3)
    let p5 := fun hu => k160 p4 hu
    k31 p2 p5 a1
  have k321 : c 20 ≠ 2 → c 20 ≠ 1 → c 26 ≠ 1 → c 7 ≠ 1 → c 44 = 2 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k33 hu a1 a0)
    let p1 := fun hu => k205 hu a4
    let p2 := of_not_ne (fun hu => k319 p0 hu a3 p1)
    let p3 := fun hu => k318 hu a0 a4 a5
    let p4 := of_not_ne (fun hu => k42 hu a2 p3)
    k206 p2 p4
  have k322 : c 44 = 2 → c 12 = 0 → c 13 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k188 a1 hu
    let p1 := fun hu => k283 hu a0
    let p2 := of_not_ne (fun hu => k50 p0 hu p1)
    let p3 := fun hu => k279 p2 hu
    let p4 := fun hu => k205 hu a0
    let p5 := of_not_ne (fun hu => k24 a2 hu p4)
    let p6 := fun hu => k201 p5 hu
    let p7 := fun hu => k257 hu p2
    let p8 := fun hu => k152 hu p2
    let p9 := fun hu => k185 a1 hu
    let p10 := of_not_ne (fun hu => k321 hu p6 p7 p8 a0 p9)
    let p11 := fun hu => k243 p10 hu
    let p12 := of_not_ne (fun hu => k57 hu p3 p11)
    let p13 := fun hu => k120 hu p12
    let p14 := fun hu => k240 p10 hu
    let p15 := of_not_ne (fun hu => k39 p9 hu p14)
    let p16 := fun hu => k118 hu p15
    let p17 := fun hu => k125 hu a0
    k8 p13 p16 p17
  have k323 : c 20 = 2 → c 12 = 0 → c 13 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k188 a1 hu
    let p1 := fun hu => k202 hu a0
    let p2 := of_not_ne (fun hu => k24 a2 hu p1)
    let p3 := fun hu => k198 p2 hu
    let p4 := fun hu => k204 p2 hu
    let p5 := fun hu => k322 hu a1 a2
    let p6 := of_not_ne (fun hu => k67 hu p4 p5)
    let p7 := fun hu => k123 hu p6
    let p8 := fun hu => k185 a1 hu
    let p9 := fun hu => k240 a0 hu
    let p10 := of_not_ne (fun hu => k39 p8 hu p9)
    let p11 := fun hu => k118 hu p10
    let p12 := of_not_ne (fun hu => k8 p7 p11 hu)
    let p13 := fun hu => k116 p12 hu
    let p14 := of_not_ne (fun hu => k25 hu p3 p13)
    let p15 := fun hu => k145 hu p14
    let p16 := fun hu => k150 hu a0
    let p17 := of_not_ne (fun hu => k13 p15 hu p16)
    let p18 := fun hu => k152 p17 hu
    let p19 := fun hu => k206 p14 hu
    let p20 := fun hu => k252 p10 hu
    let p21 := of_not_ne (fun hu => k42 p19 p20 hu)
    let p22 := fun hu => k258 p21 hu
    k50 p0 p18 p22
  have k324 : c 33 = 2 → c 3 ≠ 0 → c 37 ≠ 0 → c 14 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k280 a0 hu
    let p1 := of_not_ne (fun hu => k57 a2 hu p0)
    let p2 := fun hu => k121 hu p1
    let p3 := of_not_ne (fun hu => k8 a1 p2 hu)
    let p4 := fun hu => k116 p3 hu
    let p5 := of_not_ne (fun hu => k25 hu a3 p4)
    let p6 := fun hu => k206 p5 hu
    let p7 := fun hu => k119 p3 hu
    let p8 := of_not_ne (fun hu => k39 a4 hu p7)
    let p9 := fun hu => k252 p8 hu
    let p10 := fun hu => k258 hu a0
    k42 p6 p9 p10
  have k325 : c 13 ≠ 2 → c 12 = 0 → c 13 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k185 a1 hu
    let p1 := of_not_ne (fun hu => k24 a2 hu a0)
    let p2 := fun hu => k204 p1 hu
    let p3 := fun hu => k322 hu a1 a2
    let p4 := of_not_ne (fun hu => k67 hu p2 p3)
    let p5 := fun hu => k123 hu p4
    let p6 := fun hu => k201 p1 hu
    let p7 := fun hu => k323 hu a1 a2
    let p8 := of_not_ne (fun hu => k33 hu p6 p7)
    let p9 := fun hu => k241 p8 hu
    let p10 := fun hu => k188 a1 hu
    let p11 := fun hu => k198 p1 hu
    let p12 := fun hu => k324 hu p5 p9 p11 p0
    let p13 := of_not_ne (fun hu => k50 p10 hu p12)
    let p14 := fun hu => k279 p13 hu
    let p15 := of_not_ne (fun hu => k57 p9 p14 hu)
    let p16 := fun hu => k122 hu p15
    let p17 := of_not_ne (fun hu => k8 p5 hu p16)
    let p18 := fun hu => k118 p17 hu
    let p19 := fun hu => k152 hu p13
    let p20 := of_not_ne (fun hu => k319 p8 hu p19 a0)
    let p21 := fun hu => k206 p20 hu
    let p22 := fun hu => k257 hu p13
    let p23 := of_not_ne (fun hu => k42 p21 p22 hu)
    let p24 := fun hu => k253 hu p23
    k39 p0 p18 p24
  have k326 : c 24 = 1 → c 3 ≠ 0 → c 37 ≠ 1 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k239 hu a0
    let p1 := of_not_ne (fun hu => k33 hu p0 a3)
    let p2 := fun hu => k241 p1 hu
    let p3 := fun hu => k118 hu a0
    let p4 := of_not_ne (fun hu => k8 a1 p3 hu)
    let p5 := fun hu => k122 p4 hu
    k57 p2 a2 p5
  have k327 : c 33 = 1 → c 14 ≠ 2 → c 20 ≠ 2 → c 44 ≠ 2 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k257 hu a0
    let p1 := fun hu => k282 a0 hu
    let p2 := of_not_ne (fun hu => k67 hu p1 a3)
    let p3 := fun hu => k123 hu p2
    let p4 := fun hu => k279 a0 hu
    let p5 := fun hu => k326 hu p3 p4 a2
    let p6 := of_not_ne (fun hu => k39 a4 p5 hu)
    let p7 := fun hu => k253 p6 hu
    let p8 := of_not_ne (fun hu => k42 hu p0 p7)
    let p9 := fun hu => k206 hu p8
    let p10 := fun hu => k119 hu p6
    let p11 := of_not_ne (fun hu => k8 p3 hu p10)
    let p12 := fun hu => k115 p11 hu
    k25 p9 p12 a1
  have k328 : c 3 = 1 → c 33 = 2 → c 14 ≠ 2 → c 20 ≠ 2 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k115 a0 hu
    let p1 := of_not_ne (fun hu => k25 hu p0 a2)
    let p2 := fun hu => k145 hu p1
    let p3 := fun hu => k153 hu a1
    let p4 := of_not_ne (fun hu => k13 p2 hu p3)
    let p5 := fun hu => k9 hu a0
    let p6 := of_not_ne (fun hu => k324 a1 p5 hu p0 a4)
    let p7 := fun hu => k241 hu p6
    let p8 := of_not_ne (fun hu => k33 p7 hu a3)
    k149 p4 p8
  have k329 : c 3 = 0 → c 37 ≠ 2 → c 7 ≠ 2 → c 14 ≠ 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k114 a0 hu
    let p1 := of_not_ne (fun hu => k25 p0 hu a3)
    let p2 := fun hu => k146 hu p1
    let p3 := of_not_ne (fun hu => k13 hu p2 a2)
    let p4 := fun hu => k120 a0 hu
    let p5 := of_not_ne (fun hu => k57 p4 hu a1)
    let p6 := fun hu => k242 hu p5
    let p7 := of_not_ne (fun hu => k33 hu p6 a4)
    k148 p3 p7
  have k330 : c 12 = 0 → c 13 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k185 a0 hu
    let p1 := fun hu => k188 a0 hu
    let p2 := of_not_ne (fun hu => k325 hu a0 a1)
    let p3 := fun hu => k199 p2 hu
    let p4 := fun hu => k323 hu a0 a1
    let p5 := fun hu => k322 hu a0 a1
    let p6 := fun hu => k327 hu p3 p4 p5 p0
    let p7 := of_not_ne (fun hu => k50 p1 p6 hu)
    let p8 := fun hu => k280 p7 hu
    let p9 := fun hu => k153 hu p7
    let p10 := fun hu => k329 hu p8 p9 p3 p4
    let p11 := fun hu => k328 hu p7 p3 p4 p0
    let p12 := of_not_ne (fun hu => k8 p10 p11 hu)
    let p13 := fun hu => k119 p12 hu
    let p14 := of_not_ne (fun hu => k39 p0 hu p13)
    let p15 := fun hu => k239 hu p14
    let p16 := of_not_ne (fun hu => k33 hu p15 p4)
    let p17 := fun hu => k148 hu p16
    let p18 := of_not_ne (fun hu => k13 p17 hu p9)
    let p19 := of_not_ne (fun hu => k326 p14 p10 hu p4)
    let p20 := fun hu => k58 hu p19
    let p21 := of_not_ne (fun hu => k324 p7 p10 p20 hu p0)
    k146 p18 p21
  have k331 : c 46 = 1 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k287 hu a0
    let p1 := fun hu => k291 hu a2
    let p2 := of_not_ne (fun hu => k53 hu p0 p1)
    let p3 := fun hu => k94 hu p2
    let p4 := fun hu => k99 hu a1
    let p5 := of_not_ne (fun hu => k3 p3 hu p4)
    let p6 := fun hu => k90 p5 hu
    let p7 := fun hu => k226 hu a2
    let p8 := of_not_ne (fun hu => k28 hu p6 p7)
    let p9 := fun hu => k221 p8 hu
    let p10 := fun hu => k310 hu
    let p11 := fun hu => k158 hu a1
    let p12 := of_not_ne (fun hu => k14 hu p10 p11)
    let p13 := fun hu => k154 p12 hu
    let p14 := fun hu => k87 p5 hu
    let p15 := of_not_ne (fun hu => k17 p13 p14 hu)
    let p16 := fun hu => k172 p15 hu
    let p17 := of_not_ne (fun hu => k51 p9 hu p16)
    let p18 := fun hu => k138 hu p17
    let p19 := fun hu => k218 p8 hu
    let p20 := fun hu => k313 hu
    let p21 := fun hu => k169 p15 hu
    let p22 := of_not_ne (fun hu => k43 hu p20 p21)
    let p23 := fun hu => k100 hu p22
    let p24 := fun hu => k113 hu a2
    let p25 := of_not_ne (fun hu => k5 p23 hu p24)
    let p26 := fun hu => k103 p25 hu
    let p27 := of_not_ne (fun hu => k45 p19 p26 hu)
    let p28 := fun hu => k136 hu p27
    let p29 := of_not_ne (fun hu => k10 hu p18 p28)
    let p30 := fun hu => k128 p29 hu
    let p31 := fun hu => k84 hu a0
    let p32 := fun hu => k307 hu
    let p33 := fun hu => k131 p29 hu
    let p34 := fun hu => k308 hu
    let p35 := fun hu => k284 p17 hu
    let p36 := of_not_ne (fun hu => k64 p34 p35 hu)
    let p37 := fun hu => k255 hu p36
    let p38 := of_not_ne (fun hu => k40 p33 hu p37)
    let p39 := fun hu => k248 hu p38
    let p40 := of_not_ne (fun hu => k37 p32 p39 hu)
    let p41 := fun hu => k231 hu p40
    let p42 := fun hu => k180 hu p38
    let p43 := fun hu => k165 hu p2
    let p44 := fun hu => k320 hu p41 p42 p43
    let p45 := of_not_ne (fun hu => k2 hu p31 p44)
    let p46 := fun hu => k79 p45 hu
    let p47 := fun hu => k330 hu p46
    let p48 := fun hu => k315 hu
    let p49 := fun hu => k301 hu a1
    let p50 := of_not_ne (fun hu => k63 hu p48 p49)
    let p51 := fun hu => k295 hu p50
    let p52 := fun hu => k298 hu a0
    let p53 := of_not_ne (fun hu => k59 p51 p52 hu)
    let p54 := fun hu => k193 hu p53
    let p55 := of_not_ne (fun hu => k21 p47 hu p54)
    let p56 := fun hu => k183 p55 hu
    let p57 := fun hu => k76 p45 hu
    let p58 := of_not_ne (fun hu => k19 p57 p42 hu)
    let p59 := fun hu => k178 p58 hu
    k34 p30 p56 p59
  have k332 : c 3 = 2 → c 13 = 2 → c 12 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k186 a2 hu
    let p1 := fun hu => k119 a0 hu
    let p2 := of_not_ne (fun hu => k39 hu p0 p1)
    let p3 := fun hu => k238 hu p2
    let p4 := fun hu => k202 a1 hu
    let p5 := of_not_ne (fun hu => k33 p3 hu p4)
    let p6 := fun hu => k149 hu p5
    let p7 := fun hu => k242 p5 hu
    let p8 := fun hu => k122 a0 hu
    let p9 := of_not_ne (fun hu => k57 hu p7 p8)
    let p10 := fun hu => k278 hu p9
    let p11 := fun hu => k189 a2 hu
    let p12 := of_not_ne (fun hu => k50 p10 p11 hu)
    let p13 := fun hu => k153 hu p12
    let p14 := of_not_ne (fun hu => k13 hu p6 p13)
    let p15 := fun hu => k145 p14 hu
    let p16 := fun hu => k251 p2 hu
    let p17 := fun hu => k258 hu p12
    let p18 := of_not_ne (fun hu => k42 p16 hu p17)
    let p19 := fun hu => k207 hu p18
    let p20 := fun hu => k116 a0 hu
    k25 p15 p19 p20
  have k333 : c 3 = 0 → c 13 = 2 → c 12 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k114 a0 hu
    let p1 := fun hu => k199 a1 hu
    let p2 := of_not_ne (fun hu => k25 p0 hu p1)
    let p3 := fun hu => k207 p2 hu
    let p4 := fun hu => k117 a0 hu
    let p5 := fun hu => k186 a2 hu
    let p6 := of_not_ne (fun hu => k39 p4 p5 hu)
    let p7 := fun hu => k253 p6 hu
    let p8 := of_not_ne (fun hu => k42 hu p3 p7)
    let p9 := fun hu => k256 p8 hu
    let p10 := fun hu => k189 a2 hu
    let p11 := of_not_ne (fun hu => k50 p9 p10 hu)
    let p12 := fun hu => k280 p11 hu
    let p13 := fun hu => k153 hu p11
    let p14 := fun hu => k202 a1 hu
    k329 a0 p12 p13 p1 p14
  have k334 : c 13 = 2 → c 12 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k333 hu a0 a1
    let p1 := fun hu => k332 hu a0 a1
    let p2 := of_not_ne (fun hu => k8 p0 hu p1)
    let p3 := fun hu => k124 p2 hu
    let p4 := fun hu => k205 a0 hu
    let p5 := of_not_ne (fun hu => k67 hu p3 p4)
    let p6 := fun hu => k281 hu p5
    let p7 := fun hu => k189 a1 hu
    let p8 := of_not_ne (fun hu => k50 p6 p7 hu)
    let p9 := fun hu => k199 a0 hu
    let p10 := fun hu => k202 a0 hu
    let p11 := of_not_ne (fun hu => k328 p2 p8 p9 p10 hu)
    let p12 := fun hu => k238 hu p11
    let p13 := fun hu => k115 p2 hu
    let p14 := of_not_ne (fun hu => k25 hu p13 p9)
    let p15 := fun hu => k145 hu p14
    let p16 := fun hu => k153 hu p8
    let p17 := of_not_ne (fun hu => k13 p15 hu p16)
    let p18 := fun hu => k149 p17 hu
    k33 p12 p18 p10
  have k335 : c 12 = 1 → c 13 ≠ 0 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k309 hu
    let p2 := fun hu => k315 hu
    let p3 := fun hu => k301 hu a2
    let p4 := of_not_ne (fun hu => k63 hu p2 p3)
    let p5 := fun hu => k295 hu p4
    let p6 := fun hu => k192 a0 hu
    let p7 := of_not_ne (fun hu => k59 p5 p6 hu)
    let p8 := fun hu => k142 hu p7
    let p9 := of_not_ne (fun hu => k12 hu p1 p8)
    let p10 := fun hu => k143 p9 hu
    let p11 := fun hu => k195 a0 hu
    let p12 := of_not_ne (fun hu => k65 p10 p11 hu)
    let p13 := fun hu => k303 p12 hu
    let p14 := of_not_ne (fun hu => k68 hu p0 p13)
    let p15 := fun hu => k276 hu p14
    let p16 := fun hu => k331 hu a2 a3
    let p17 := fun hu => k306 hu a2
    let p18 := of_not_ne (fun hu => k69 hu p16 p17)
    let p19 := fun hu => k286 hu p18
    let p20 := fun hu => k291 hu a3
    let p21 := of_not_ne (fun hu => k53 p19 hu p20)
    let p22 := fun hu => k166 hu p21
    let p23 := fun hu => k83 hu p18
    let p24 := fun hu => k334 hu a0
    let p25 := of_not_ne (fun hu => k24 a1 hu p24)
    let p26 := fun hu => k80 hu p25
    let p27 := of_not_ne (fun hu => k2 p23 p26 hu)
    let p28 := fun hu => k75 p27 hu
    let p29 := of_not_ne (fun hu => k15 hu p22 p28)
    let p30 := fun hu => k162 p29 hu
    let p31 := fun hu => k237 hu a3
    let p32 := of_not_ne (fun hu => k32 p30 hu p31)
    let p33 := fun hu => k233 p32 hu
    let p34 := fun hu => k214 hu p32
    let p35 := fun hu => k95 hu p21
    let p36 := fun hu => k99 hu a2
    let p37 := of_not_ne (fun hu => k3 hu p35 p36)
    let p38 := fun hu => k92 p37 hu
    let p39 := fun hu => k312 hu
    let p40 := of_not_ne (fun hu => k38 p38 p39 hu)
    let p41 := fun hu => k217 hu p40
    let p42 := of_not_ne (fun hu => k27 hu p34 p41)
    let p43 := fun hu => k209 p42 hu
    let p44 := fun hu => k311 hu
    let p45 := of_not_ne (fun hu => k30 p43 p44 hu)
    let p46 := fun hu => k229 p45 hu
    let p47 := of_not_ne (fun hu => k47 hu p33 p46)
    let p48 := fun hu => k105 hu p47
    let p49 := fun hu => k113 hu a3
    let p50 := of_not_ne (fun hu => k5 p48 hu p49)
    let p51 := fun hu => k109 p50 hu
    let p52 := fun hu => k269 p47 hu
    let p53 := fun hu => k314 hu
    let p54 := of_not_ne (fun hu => k62 p52 p53 hu)
    let p55 := fun hu => k275 hu p54
    k48 p15 p51 p55
  have k336 : c 3 = 1 → c 13 = 1 → c 12 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k121 a0 hu
    let p1 := fun hu => k118 a0 hu
    let p2 := fun hu => k187 a2 hu
    let p3 := of_not_ne (fun hu => k39 hu p1 p2)
    let p4 := fun hu => k238 hu p3
    let p5 := fun hu => k201 a1 hu
    let p6 := of_not_ne (fun hu => k33 p4 p5 hu)
    let p7 := fun hu => k243 p6 hu
    let p8 := of_not_ne (fun hu => k57 hu p0 p7)
    let p9 := fun hu => k278 hu p8
    let p10 := fun hu => k190 a2 hu
    let p11 := of_not_ne (fun hu => k50 p9 hu p10)
    let p12 := fun hu => k152 hu p11
    let p13 := fun hu => k150 hu p6
    let p14 := of_not_ne (fun hu => k13 hu p12 p13)
    let p15 := fun hu => k145 p14 hu
    let p16 := fun hu => k115 a0 hu
    let p17 := fun hu => k251 p3 hu
    let p18 := fun hu => k257 hu p11
    let p19 := of_not_ne (fun hu => k42 p17 p18 hu)
    let p20 := fun hu => k208 hu p19
    k25 p15 p16 p20
  have k337 : c 13 = 1 → c 12 = 2 → c 29 ≠ 1 → c 0 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k201 a0 hu
    let p1 := fun hu => k336 hu a0 a1
    let p2 := fun hu => k80 hu a0
    let p3 := of_not_ne (fun hu => k2 a3 p2 hu)
    let p4 := fun hu => k82 p3 hu
    let p5 := of_not_ne (fun hu => k44 hu a2 p4)
    let p6 := fun hu => k265 p5 hu
    let p7 := fun hu => k204 a0 hu
    let p8 := of_not_ne (fun hu => k67 p6 p7 hu)
    let p9 := fun hu => k125 hu p8
    let p10 := of_not_ne (fun hu => k8 hu p1 p9)
    let p11 := fun hu => k117 p10 hu
    let p12 := fun hu => k187 a1 hu
    let p13 := of_not_ne (fun hu => k39 p11 hu p12)
    let p14 := fun hu => k252 p13 hu
    let p15 := fun hu => k114 p10 hu
    let p16 := fun hu => k198 a0 hu
    let p17 := of_not_ne (fun hu => k25 p15 p16 hu)
    let p18 := fun hu => k208 p17 hu
    let p19 := of_not_ne (fun hu => k42 hu p14 p18)
    let p20 := fun hu => k256 p19 hu
    let p21 := fun hu => k190 a1 hu
    let p22 := of_not_ne (fun hu => k50 p20 hu p21)
    let p23 := fun hu => k152 hu p22
    let p24 := of_not_ne (fun hu => k321 hu p0 p14 p23 p8 p11)
    let p25 := fun hu => k120 p10 hu
    let p26 := fun hu => k279 p22 hu
    let p27 := of_not_ne (fun hu => k57 p25 p26 hu)
    k243 p24 p27
  have k338 : c 9 = 0 → c 11 ≠ 1 → c 21 ≠ 2 → c 1 = 0 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k159 a0 hu
    let p1 := fun hu => k307 hu
    let p2 := fun hu => k92 a3 hu
    let p3 := fun hu => k312 hu
    let p4 := of_not_ne (fun hu => k38 p2 p3 hu)
    let p5 := fun hu => k247 hu p4
    let p6 := of_not_ne (fun hu => k37 p1 hu p5)
    let p7 := fun hu => k230 hu p6
    let p8 := of_not_ne (fun hu => k31 p0 p7 hu)
    let p9 := fun hu => k175 hu p8
    let p10 := of_not_ne (fun hu => k19 hu a1 p9)
    let p11 := fun hu => k176 p10 hu
    let p12 := of_not_ne (fun hu => k34 p11 hu a2)
    let p13 := fun hu => k129 hu p12
    let p14 := fun hu => k179 p10 hu
    let p15 := fun hu => k248 p6 hu
    let p16 := of_not_ne (fun hu => k40 p14 p15 hu)
    let p17 := fun hu => k133 hu p16
    let p18 := of_not_ne (fun hu => k10 hu p13 p17)
    let p19 := fun hu => k134 p18 hu
    let p20 := fun hu => k89 a3 hu
    let p21 := fun hu => k226 hu a4
    let p22 := of_not_ne (fun hu => k28 p20 hu p21)
    let p23 := fun hu => k219 p22 hu
    let p24 := of_not_ne (fun hu => k45 p19 p23 hu)
    let p25 := fun hu => k162 a0 hu
    let p26 := fun hu => k237 hu a4
    let p27 := of_not_ne (fun hu => k32 p25 hu p26)
    let p28 := fun hu => k233 p27 hu
    let p29 := fun hu => k214 hu p27
    let p30 := fun hu => k217 hu p4
    let p31 := of_not_ne (fun hu => k27 hu p29 p30)
    let p32 := fun hu => k209 p31 hu
    let p33 := fun hu => k311 hu
    let p34 := of_not_ne (fun hu => k30 p32 p33 hu)
    let p35 := fun hu => k229 p34 hu
    let p36 := of_not_ne (fun hu => k47 hu p28 p35)
    let p37 := fun hu => k105 hu p36
    let p38 := fun hu => k113 hu a4
    let p39 := of_not_ne (fun hu => k5 p37 hu p38)
    let p40 := fun hu => k109 p39 hu
    let p41 := fun hu => k269 p36 hu
    let p42 := fun hu => k314 hu
    let p43 := of_not_ne (fun hu => k62 p41 p42 hu)
    let p44 := fun hu => k275 hu p43
    let p45 := of_not_ne (fun hu => k48 hu p40 p44)
    let p46 := fun hu => k271 p45 hu
    let p47 := fun hu => k245 p12 hu
    let p48 := of_not_ne (fun hu => k55 p46 p47 hu)
    k268 p24 p48
  have k339 : c 36 = 0 → c 5 ≠ 0 → c 21 ≠ 2 → c 30 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k244 hu a0
    let p1 := of_not_ne (fun hu => k34 p0 hu a2)
    let p2 := fun hu => k129 hu p1
    let p3 := fun hu => k266 hu a0
    let p4 := of_not_ne (fun hu => k45 p3 a3 hu)
    let p5 := fun hu => k136 hu p4
    k10 a1 p2 p5
  have k340 : c 32 = 0 → c 31 ≠ 0 → c 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k108 hu a0
    let p1 := of_not_ne (fun hu => k5 p0 hu a2)
    let p2 := fun hu => k106 p1 hu
    let p3 := fun hu => k274 a0 hu
    let p4 := fun hu => k314 hu
    let p5 := of_not_ne (fun hu => k62 p3 p4 hu)
    let p6 := fun hu => k270 hu p5
    k47 a1 p2 p6
  have k341 : c 32 = 2 → c 36 ≠ 0 → c 43 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k277 a0 hu
    let p2 := of_not_ne (fun hu => k68 hu p0 p1)
    let p3 := fun hu => k302 hu p2
    let p4 := fun hu => k273 a0 hu
    let p5 := of_not_ne (fun hu => k55 a1 hu p4)
    let p6 := fun hu => k293 p5 hu
    k65 p3 p6 a2
  have k342 : c 13 ≠ 0 → c 12 ≠ 0 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k307 hu
    let p1 := fun hu => k331 hu a2 a3
    let p2 := fun hu => k306 hu a2
    let p3 := of_not_ne (fun hu => k69 hu p1 p2)
    let p4 := fun hu => k286 hu p3
    let p5 := fun hu => k291 hu a3
    let p6 := of_not_ne (fun hu => k53 p4 hu p5)
    let p7 := fun hu => k95 hu p6
    let p8 := fun hu => k99 hu a2
    let p9 := of_not_ne (fun hu => k3 hu p7 p8)
    let p10 := fun hu => k92 p9 hu
    let p11 := fun hu => k312 hu
    let p12 := of_not_ne (fun hu => k38 p10 p11 hu)
    let p13 := fun hu => k247 hu p12
    let p14 := of_not_ne (fun hu => k37 p0 hu p13)
    let p15 := fun hu => k230 hu p14
    let p16 := fun hu => k83 hu p3
    let p17 := fun hu => k335 hu a0 a2 a3
    let p18 := of_not_ne (fun hu => k21 a1 p17 hu)
    let p19 := fun hu => k264 hu p6
    let p20 := fun hu => k337 hu p18 p19 p16
    let p21 := of_not_ne (fun hu => k24 a0 p20 hu)
    let p22 := fun hu => k81 hu p21
    let p23 := of_not_ne (fun hu => k2 p16 hu p22)
    let p24 := fun hu => k77 p23 hu
    let p25 := fun hu => k184 p18 hu
    let p26 := fun hu => k338 hu p24 p25 p9 a3
    let p27 := fun hu => k166 hu p6
    let p28 := of_not_ne (fun hu => k15 p26 p27 hu)
    let p29 := fun hu => k161 p28 hu
    let p30 := of_not_ne (fun hu => k31 hu p15 p29)
    let p31 := fun hu => k211 hu p30
    let p32 := fun hu => k217 hu p12
    let p33 := of_not_ne (fun hu => k27 p31 hu p32)
    let p34 := fun hu => k214 p33 hu
    let p35 := fun hu => k237 hu a3
    let p36 := of_not_ne (fun hu => k32 hu p34 p35)
    let p37 := fun hu => k232 p36 hu
    let p38 := fun hu => k113 hu a3
    let p39 := fun hu => k340 hu p37 p38
    let p40 := fun hu => k248 p14 hu
    let p41 := fun hu => k173 hu p30
    let p42 := of_not_ne (fun hu => k19 p41 p24 hu)
    let p43 := fun hu => k181 p42 hu
    let p44 := of_not_ne (fun hu => k40 hu p40 p43)
    let p45 := fun hu => k131 hu p44
    let p46 := fun hu => k89 p9 hu
    let p47 := fun hu => k226 hu a3
    let p48 := of_not_ne (fun hu => k28 p46 hu p47)
    let p49 := fun hu => k219 p48 hu
    let p50 := fun hu => k339 hu p45 p25 p49
    let p51 := fun hu => k196 p18 hu
    let p52 := fun hu => k341 hu p50 p51
    let p53 := of_not_ne (fun hu => k48 p39 hu p52)
    let p54 := fun hu => k109 hu p53
    let p55 := of_not_ne (fun hu => k5 hu p54 p38)
    let p56 := fun hu => k102 p55 hu
    let p57 := fun hu => k272 p53 hu
    let p58 := of_not_ne (fun hu => k55 p50 p57 hu)
    let p59 := fun hu => k268 hu p58
    k45 p56 p49 p59
  have k343 : c 21 ≠ 2 → c 36 = 0 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k307 hu
    let p1 := fun hu => k331 hu a2 a3
    let p2 := fun hu => k306 hu a2
    let p3 := of_not_ne (fun hu => k69 hu p1 p2)
    let p4 := fun hu => k286 hu p3
    let p5 := fun hu => k291 hu a3
    let p6 := of_not_ne (fun hu => k53 p4 hu p5)
    let p7 := fun hu => k95 hu p6
    let p8 := fun hu => k99 hu a2
    let p9 := of_not_ne (fun hu => k3 hu p7 p8)
    let p10 := fun hu => k92 p9 hu
    let p11 := fun hu => k312 hu
    let p12 := of_not_ne (fun hu => k38 p10 p11 hu)
    let p13 := fun hu => k247 hu p12
    let p14 := of_not_ne (fun hu => k37 p0 hu p13)
    let p15 := fun hu => k230 hu p14
    let p16 := fun hu => k244 hu a1
    let p17 := of_not_ne (fun hu => k34 p16 hu a0)
    let p18 := fun hu => k177 hu p17
    let p19 := fun hu => k338 hu p18 a0 p9 a3
    let p20 := fun hu => k166 hu p6
    let p21 := of_not_ne (fun hu => k15 p19 p20 hu)
    let p22 := fun hu => k161 p21 hu
    let p23 := of_not_ne (fun hu => k31 hu p15 p22)
    let p24 := fun hu => k173 hu p23
    let p25 := fun hu => k89 p9 hu
    let p26 := fun hu => k226 hu a3
    let p27 := of_not_ne (fun hu => k28 p25 hu p26)
    let p28 := fun hu => k219 p27 hu
    let p29 := of_not_ne (fun hu => k339 a1 hu a0 p28)
    let p30 := fun hu => k131 p29 hu
    let p31 := fun hu => k248 p14 hu
    let p32 := of_not_ne (fun hu => k40 p30 p31 hu)
    let p33 := fun hu => k181 hu p32
    k19 p24 p18 p33
  have k344 : c 9 = 2 → c 11 ≠ 2 → c 18 ≠ 1 → c 0 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k161 a0 hu
    let p1 := of_not_ne (fun hu => k31 hu a2 p0)
    let p2 := fun hu => k173 hu p1
    let p3 := fun hu => k75 hu a0
    let p4 := of_not_ne (fun hu => k2 a3 hu p3)
    let p5 := fun hu => k77 p4 hu
    k19 p2 p5 a1
  have k345 : c 32 = 1 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k331 hu a1 a2
    let p1 := fun hu => k306 hu a1
    let p2 := of_not_ne (fun hu => k69 hu p0 p1)
    let p3 := fun hu => k286 hu p2
    let p4 := fun hu => k291 hu a2
    let p5 := of_not_ne (fun hu => k53 p3 hu p4)
    let p6 := fun hu => k166 hu p5
    let p7 := fun hu => k272 a0 hu
    let p8 := fun hu => k109 hu a0
    let p9 := fun hu => k113 hu a2
    let p10 := of_not_ne (fun hu => k5 hu p8 p9)
    let p11 := fun hu => k102 p10 hu
    let p12 := fun hu => k95 hu p5
    let p13 := fun hu => k99 hu a1
    let p14 := of_not_ne (fun hu => k3 hu p12 p13)
    let p15 := fun hu => k89 p14 hu
    let p16 := fun hu => k226 hu a2
    let p17 := of_not_ne (fun hu => k28 p15 hu p16)
    let p18 := fun hu => k219 p17 hu
    let p19 := of_not_ne (fun hu => k45 p11 p18 hu)
    let p20 := fun hu => k268 p19 hu
    let p21 := of_not_ne (fun hu => k55 hu p7 p20)
    let p22 := of_not_ne (fun hu => k343 hu p21 a1 a2)
    let p23 := fun hu => k178 hu p22
    let p24 := fun hu => k307 hu
    let p25 := fun hu => k92 p14 hu
    let p26 := fun hu => k312 hu
    let p27 := of_not_ne (fun hu => k38 p25 p26 hu)
    let p28 := fun hu => k247 hu p27
    let p29 := of_not_ne (fun hu => k37 p24 hu p28)
    let p30 := fun hu => k230 hu p29
    let p31 := fun hu => k83 hu p2
    let p32 := fun hu => k344 hu p23 p30 p31
    let p33 := of_not_ne (fun hu => k15 hu p6 p32)
    let p34 := fun hu => k162 p33 hu
    let p35 := fun hu => k237 hu a2
    let p36 := of_not_ne (fun hu => k32 p34 hu p35)
    let p37 := fun hu => k214 hu p36
    let p38 := fun hu => k217 hu p27
    let p39 := of_not_ne (fun hu => k27 hu p37 p38)
    let p40 := fun hu => k209 p39 hu
    let p41 := fun hu => k311 hu
    let p42 := fun hu => k105 p10 hu
    let p43 := fun hu => k233 p36 hu
    let p44 := of_not_ne (fun hu => k47 p42 p43 hu)
    let p45 := fun hu => k229 hu p44
    k30 p40 p41 p45
  have k346 : c 21 = 2 → c 45 = 2 → c 12 ≠ 0 → c 32 ≠ 1 → c 38 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k246 a0 hu
    let p1 := of_not_ne (fun hu => k317 a1 p0 a3 hu)
    let p2 := fun hu => k143 hu p1
    let p3 := fun hu => k309 hu
    let p4 := of_not_ne (fun hu => k12 p2 p3 hu)
    let p5 := fun hu => k184 hu a0
    let p6 := of_not_ne (fun hu => k21 a2 hu p5)
    let p7 := fun hu => k192 p6 hu
    let p8 := of_not_ne (fun hu => k59 a4 p7 hu)
    k142 p4 p8
  have k347 : c 20 = 1 → c 3 ≠ 1 → c 12 = 2 → c 44 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k242 a0 hu
    let p1 := fun hu => k239 a0 hu
    let p2 := fun hu => k187 a2 hu
    let p3 := of_not_ne (fun hu => k39 hu p1 p2)
    let p4 := fun hu => k117 hu p3
    let p5 := of_not_ne (fun hu => k8 p4 a1 hu)
    let p6 := fun hu => k122 p5 hu
    let p7 := of_not_ne (fun hu => k57 hu p0 p6)
    let p8 := fun hu => k278 hu p7
    let p9 := fun hu => k125 p5 hu
    let p10 := of_not_ne (fun hu => k67 a3 hu p9)
    let p11 := fun hu => k282 hu p10
    let p12 := fun hu => k190 a2 hu
    k50 p8 p11 p12
  have k348 : c 33 = 0 → c 7 ≠ 2 → c 3 ≠ 1 → c 24 ≠ 2 → c 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k151 hu a0
    let p1 := of_not_ne (fun hu => k13 p0 hu a1)
    let p2 := fun hu => k146 p1 hu
    let p3 := of_not_ne (fun hu => k25 a4 p2 hu)
    let p4 := fun hu => k116 hu p3
    let p5 := of_not_ne (fun hu => k8 hu a2 p4)
    let p6 := fun hu => k117 p5 hu
    let p7 := fun hu => k256 hu a0
    let p8 := fun hu => k208 p3 hu
    let p9 := of_not_ne (fun hu => k42 p7 hu p8)
    let p10 := fun hu => k252 hu p9
    k39 p6 p10 a3
  have k349 : c 3 ≠ 1 → c 12 = 2 → c 13 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k200 a2 hu
    let p1 := fun hu => k203 a2 hu
    let p2 := fun hu => k347 hu a0 a1 p1
    let p3 := of_not_ne (fun hu => k33 p0 p2 hu)
    let p4 := fun hu => k150 hu p3
    let p5 := fun hu => k187 a1 hu
    let p6 := fun hu => k197 a2 hu
    let p7 := fun hu => k348 hu p4 a0 p5 p6
    let p8 := fun hu => k190 a1 hu
    let p9 := of_not_ne (fun hu => k50 p7 hu p8)
    let p10 := fun hu => k279 p9 hu
    let p11 := fun hu => k243 p3 hu
    let p12 := of_not_ne (fun hu => k57 hu p10 p11)
    let p13 := fun hu => k120 hu p12
    let p14 := fun hu => k282 p9 hu
    let p15 := of_not_ne (fun hu => k67 p1 p14 hu)
    let p16 := fun hu => k125 hu p15
    k8 p13 a0 p16
  have k350 : c 12 = 2 → c 13 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k200 a1 hu
    let p1 := of_not_ne (fun hu => k349 hu a0 a1)
    let p2 := fun hu => k118 p1 hu
    let p3 := fun hu => k187 a0 hu
    let p4 := of_not_ne (fun hu => k39 hu p2 p3)
    let p5 := fun hu => k251 p4 hu
    let p6 := fun hu => k197 a1 hu
    let p7 := fun hu => k115 p1 hu
    let p8 := of_not_ne (fun hu => k25 p6 p7 hu)
    let p9 := fun hu => k208 p8 hu
    let p10 := of_not_ne (fun hu => k42 p5 hu p9)
    let p11 := fun hu => k257 p10 hu
    let p12 := fun hu => k190 a0 hu
    let p13 := of_not_ne (fun hu => k50 hu p11 p12)
    let p14 := fun hu => k151 hu p13
    let p15 := fun hu => k147 hu p8
    let p16 := of_not_ne (fun hu => k13 p14 hu p15)
    let p17 := fun hu => k149 p16 hu
    let p18 := fun hu => k278 p13 hu
    let p19 := fun hu => k121 p1 hu
    let p20 := of_not_ne (fun hu => k57 p18 p19 hu)
    let p21 := fun hu => k243 hu p20
    k33 p0 p17 p21
  have k351 : c 3 = 1 → c 33 ≠ 1 → c 44 ≠ 0 → c 20 ≠ 0 → c 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k124 a0 hu
    let p1 := of_not_ne (fun hu => k67 a2 p0 hu)
    let p2 := fun hu => k283 hu p1
    let p3 := of_not_ne (fun hu => k50 hu a1 p2)
    let p4 := fun hu => k151 hu p3
    let p5 := fun hu => k115 a0 hu
    let p6 := of_not_ne (fun hu => k25 a4 p5 hu)
    let p7 := fun hu => k147 hu p6
    let p8 := of_not_ne (fun hu => k13 p4 hu p7)
    let p9 := fun hu => k149 p8 hu
    let p10 := fun hu => k278 p3 hu
    let p11 := fun hu => k121 a0 hu
    let p12 := of_not_ne (fun hu => k57 p10 p11 hu)
    let p13 := fun hu => k243 hu p12
    k33 a3 p9 p13
  have k352 : c 33 = 0 → c 20 = 1 → c 3 ≠ 1 → c 24 ≠ 1 → c 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k278 a0 hu
    let p1 := fun hu => k242 a1 hu
    let p2 := of_not_ne (fun hu => k57 p0 p1 hu)
    let p3 := fun hu => k122 hu p2
    let p4 := of_not_ne (fun hu => k8 hu a2 p3)
    let p5 := fun hu => k117 p4 hu
    let p6 := of_not_ne (fun hu => k39 p5 a3 hu)
    let p7 := fun hu => k256 hu a0
    let p8 := fun hu => k151 hu a0
    let p9 := fun hu => k149 hu a1
    let p10 := of_not_ne (fun hu => k13 p8 p9 hu)
    let p11 := fun hu => k147 p10 hu
    let p12 := of_not_ne (fun hu => k25 a4 hu p11)
    let p13 := fun hu => k207 p12 hu
    let p14 := of_not_ne (fun hu => k42 p7 p13 hu)
    k253 p6 p14
  have k353 : c 20 = 1 → c 3 ≠ 1 → c 33 ≠ 1 → c 24 ≠ 1 → c 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k242 a0 hu
    let p1 := fun hu => k352 hu a0 a1 a3 a4
    let p2 := of_not_ne (fun hu => k50 p1 a2 hu)
    let p3 := fun hu => k280 p2 hu
    let p4 := of_not_ne (fun hu => k57 hu p0 p3)
    let p5 := fun hu => k120 hu p4
    let p6 := of_not_ne (fun hu => k8 p5 a1 hu)
    let p7 := fun hu => k119 p6 hu
    let p8 := of_not_ne (fun hu => k39 hu a3 p7)
    let p9 := fun hu => k251 p8 hu
    let p10 := fun hu => k116 p6 hu
    let p11 := of_not_ne (fun hu => k25 a4 hu p10)
    let p12 := fun hu => k207 p11 hu
    let p13 := fun hu => k258 hu p2
    k42 p9 p12 p13
  have k354 : c 12 ≠ 0 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k342 hu a0 a1 a2)
    let p1 := fun hu => k197 p0 hu
    let p2 := fun hu => k350 hu p0
    let p3 := of_not_ne (fun hu => k21 a0 hu p2)
    let p4 := fun hu => k186 p3 hu
    let p5 := fun hu => k200 p0 hu
    let p6 := fun hu => k189 p3 hu
    let p7 := fun hu => k203 p0 hu
    let p8 := fun hu => k351 hu p6 p7 p5 p1
    let p9 := fun hu => k353 hu p8 p6 p4 p1
    let p10 := of_not_ne (fun hu => k33 p5 p9 hu)
    let p11 := fun hu => k240 p10 hu
    let p12 := of_not_ne (fun hu => k39 hu p4 p11)
    let p13 := fun hu => k251 p12 hu
    let p14 := fun hu => k150 hu p10
    let p15 := fun hu => k348 hu p14 p8 p11 p1
    let p16 := of_not_ne (fun hu => k50 p15 p6 hu)
    let p17 := fun hu => k258 hu p16
    let p18 := of_not_ne (fun hu => k42 p13 hu p17)
    let p19 := fun hu => k207 hu p18
    let p20 := fun hu => k117 hu p12
    let p21 := of_not_ne (fun hu => k8 p20 p8 hu)
    let p22 := fun hu => k116 p21 hu
    k25 p1 p19 p22
  have k355 : c 21 ≠ 2 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k307 hu
    let p1 := fun hu => k331 hu a1 a2
    let p2 := fun hu => k306 hu a1
    let p3 := of_not_ne (fun hu => k69 hu p1 p2)
    let p4 := fun hu => k286 hu p3
    let p5 := fun hu => k291 hu a2
    let p6 := of_not_ne (fun hu => k53 p4 hu p5)
    let p7 := fun hu => k95 hu p6
    let p8 := fun hu => k99 hu a1
    let p9 := of_not_ne (fun hu => k3 hu p7 p8)
    let p10 := fun hu => k92 p9 hu
    let p11 := fun hu => k312 hu
    let p12 := of_not_ne (fun hu => k38 p10 p11 hu)
    let p13 := fun hu => k247 hu p12
    let p14 := of_not_ne (fun hu => k37 p0 hu p13)
    let p15 := fun hu => k230 hu p14
    let p16 := of_not_ne (fun hu => k354 hu a1 a2)
    let p17 := fun hu => k182 p16 hu
    let p18 := of_not_ne (fun hu => k34 p17 hu a0)
    let p19 := fun hu => k177 hu p18
    let p20 := fun hu => k338 hu p19 a0 p9 a2
    let p21 := fun hu => k166 hu p6
    let p22 := of_not_ne (fun hu => k15 p20 p21 hu)
    let p23 := fun hu => k161 p22 hu
    let p24 := of_not_ne (fun hu => k31 hu p15 p23)
    let p25 := fun hu => k211 hu p24
    let p26 := fun hu => k345 hu a1 a2
    let p27 := fun hu => k343 a0 hu a1 a2
    let p28 := fun hu => k245 p18 hu
    let p29 := of_not_ne (fun hu => k55 p27 p28 hu)
    let p30 := fun hu => k273 hu p29
    let p31 := of_not_ne (fun hu => k48 hu p26 p30)
    let p32 := fun hu => k113 hu a2
    let p33 := of_not_ne (fun hu => k340 p31 hu p32)
    let p34 := fun hu => k232 hu p33
    let p35 := fun hu => k237 hu a2
    let p36 := of_not_ne (fun hu => k32 p34 hu p35)
    let p37 := fun hu => k214 hu p36
    let p38 := fun hu => k217 hu p12
    k27 p25 p37 p38
  have k356 : c 47 = 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k331 hu a0 a1
    let p1 := fun hu => k306 hu a0
    let p2 := of_not_ne (fun hu => k69 hu p0 p1)
    let p3 := fun hu => k286 hu p2
    let p4 := fun hu => k291 hu a1
    let p5 := of_not_ne (fun hu => k53 p3 hu p4)
    let p6 := fun hu => k166 hu p5
    let p7 := of_not_ne (fun hu => k355 hu a0 a1)
    let p8 := fun hu => k178 hu p7
    let p9 := fun hu => k307 hu
    let p10 := fun hu => k95 hu p5
    let p11 := fun hu => k99 hu a0
    let p12 := of_not_ne (fun hu => k3 hu p10 p11)
    let p13 := fun hu => k92 p12 hu
    let p14 := fun hu => k312 hu
    let p15 := of_not_ne (fun hu => k38 p13 p14 hu)
    let p16 := fun hu => k247 hu p15
    let p17 := of_not_ne (fun hu => k37 p9 hu p16)
    let p18 := fun hu => k230 hu p17
    let p19 := fun hu => k83 hu p2
    let p20 := fun hu => k344 hu p8 p18 p19
    let p21 := of_not_ne (fun hu => k15 hu p6 p20)
    let p22 := fun hu => k162 p21 hu
    let p23 := fun hu => k237 hu a1
    let p24 := of_not_ne (fun hu => k32 p22 hu p23)
    let p25 := fun hu => k214 hu p24
    let p26 := fun hu => k217 hu p15
    let p27 := of_not_ne (fun hu => k27 hu p25 p26)
    let p28 := fun hu => k209 p27 hu
    let p29 := fun hu => k311 hu
    let p30 := fun hu => k314 hu
    let p31 := fun hu => k316 hu
    let p32 := fun hu => k246 p7 hu
    let p33 := fun hu => k345 hu a0 a1
    let p34 := of_not_ne (fun hu => k354 hu a0 a1)
    let p35 := fun hu => k194 p34 hu
    let p36 := fun hu => k317 hu p32 p33 p35
    let p37 := of_not_ne (fun hu => k68 hu p31 p36)
    let p38 := fun hu => k276 hu p37
    let p39 := of_not_ne (fun hu => k48 p38 p33 hu)
    let p40 := fun hu => k275 p39 hu
    let p41 := of_not_ne (fun hu => k62 hu p30 p40)
    let p42 := fun hu => k269 hu p41
    let p43 := fun hu => k233 p24 hu
    let p44 := of_not_ne (fun hu => k47 p42 p43 hu)
    let p45 := fun hu => k229 hu p44
    k30 p28 p29 p45
  have k357 : c 45 = 2 → c 46 ≠ 1 → c 0 ≠ 0 → c 32 ≠ 1 → c 21 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k246 a4 hu
    let p1 := of_not_ne (fun hu => k317 a0 p0 a3 hu)
    let p2 := fun hu => k194 hu p1
    let p3 := of_not_ne (fun hu => k346 a4 a0 p2 a3 hu)
    let p4 := fun hu => k297 p3 hu
    let p5 := of_not_ne (fun hu => k69 p4 a1 hu)
    let p6 := fun hu => k85 hu p5
    let p7 := of_not_ne (fun hu => k2 a2 hu p6)
    let p8 := fun hu => k80 p7 hu
    let p9 := fun hu => k184 hu a4
    let p10 := of_not_ne (fun hu => k21 p2 hu p9)
    let p11 := fun hu => k334 hu p10
    let p12 := of_not_ne (fun hu => k24 hu p8 p11)
    let p13 := fun hu => k197 p12 hu
    let p14 := fun hu => k186 p10 hu
    let p15 := fun hu => k200 p12 hu
    let p16 := fun hu => k189 p10 hu
    let p17 := fun hu => k203 p12 hu
    let p18 := fun hu => k351 hu p16 p17 p15 p13
    let p19 := fun hu => k353 hu p18 p16 p14 p13
    let p20 := of_not_ne (fun hu => k33 p15 p19 hu)
    let p21 := fun hu => k240 p20 hu
    let p22 := of_not_ne (fun hu => k39 hu p14 p21)
    let p23 := fun hu => k251 p22 hu
    let p24 := fun hu => k150 hu p20
    let p25 := fun hu => k348 hu p24 p18 p21 p13
    let p26 := of_not_ne (fun hu => k50 p25 p16 hu)
    let p27 := fun hu => k258 hu p26
    let p28 := of_not_ne (fun hu => k42 p23 hu p27)
    let p29 := fun hu => k207 hu p28
    let p30 := fun hu => k117 hu p22
    let p31 := of_not_ne (fun hu => k8 p30 p18 hu)
    let p32 := fun hu => k116 p31 hu
    k25 p13 p29 p32
  have k358 : c 9 = 0 → c 32 ≠ 1 → c 21 = 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k313 hu
    let p1 := fun hu => k308 hu
    let p2 := fun hu => k159 a0 hu
    let p3 := fun hu => k311 hu
    let p4 := fun hu => k314 hu
    let p5 := fun hu => k316 hu
    let p6 := fun hu => k165 a0 hu
    let p7 := fun hu => k291 hu a3
    let p8 := of_not_ne (fun hu => k53 p6 hu p7)
    let p9 := fun hu => k287 p8 hu
    let p10 := fun hu => k73 hu a0
    let p11 := fun hu => k357 hu p9 p10 a1 a2
    let p12 := of_not_ne (fun hu => k68 hu p5 p11)
    let p13 := fun hu => k276 hu p12
    let p14 := of_not_ne (fun hu => k48 p13 a1 hu)
    let p15 := fun hu => k275 p14 hu
    let p16 := of_not_ne (fun hu => k62 hu p4 p15)
    let p17 := fun hu => k269 hu p16
    let p18 := fun hu => k162 a0 hu
    let p19 := fun hu => k237 hu a3
    let p20 := of_not_ne (fun hu => k32 p18 hu p19)
    let p21 := fun hu => k233 p20 hu
    let p22 := of_not_ne (fun hu => k47 p17 p21 hu)
    let p23 := fun hu => k229 hu p22
    let p24 := of_not_ne (fun hu => k30 hu p3 p23)
    let p25 := fun hu => k209 hu p24
    let p26 := fun hu => k214 hu p20
    let p27 := of_not_ne (fun hu => k27 p25 p26 hu)
    let p28 := fun hu => k213 p27 hu
    let p29 := of_not_ne (fun hu => k31 p2 hu p28)
    let p30 := fun hu => k174 hu p29
    let p31 := fun hu => k178 hu a2
    let p32 := of_not_ne (fun hu => k19 hu p30 p31)
    let p33 := fun hu => k179 p32 hu
    let p34 := fun hu => k307 hu
    let p35 := fun hu => k230 p29 hu
    let p36 := of_not_ne (fun hu => k37 p34 p35 hu)
    let p37 := fun hu => k249 p36 hu
    let p38 := of_not_ne (fun hu => k40 p33 hu p37)
    let p39 := fun hu => k254 p38 hu
    let p40 := of_not_ne (fun hu => k64 p1 p39 hu)
    let p41 := fun hu => k263 hu p40
    let p42 := of_not_ne (fun hu => k43 hu p0 p41)
    let p43 := fun hu => k168 hu p42
    let p44 := fun hu => k132 hu p38
    let p45 := fun hu => k130 hu a2
    let p46 := of_not_ne (fun hu => k10 hu p44 p45)
    let p47 := fun hu => k137 p46 hu
    let p48 := fun hu => k285 hu p40
    let p49 := of_not_ne (fun hu => k51 p47 hu p48)
    let p50 := fun hu => k171 hu p49
    let p51 := fun hu => k312 hu
    let p52 := fun hu => k217 p27 hu
    let p53 := of_not_ne (fun hu => k38 hu p51 p52)
    let p54 := fun hu => k92 hu p53
    let p55 := fun hu => k95 hu p8
    let p56 := of_not_ne (fun hu => k3 p54 p55 hu)
    let p57 := fun hu => k88 p56 hu
    k17 p43 p50 p57
  have k359 : c 35 = 1 → c 0 ≠ 0 → c 9 ≠ 0 → c 21 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k313 hu
    let p1 := fun hu => k308 hu
    let p2 := fun hu => k166 hu a0
    let p3 := of_not_ne (fun hu => k15 a2 p2 hu)
    let p4 := fun hu => k75 hu p3
    let p5 := of_not_ne (fun hu => k2 a1 hu p4)
    let p6 := fun hu => k77 p5 hu
    let p7 := fun hu => k178 hu a3
    let p8 := of_not_ne (fun hu => k19 hu p6 p7)
    let p9 := fun hu => k179 p8 hu
    let p10 := fun hu => k307 hu
    let p11 := of_not_ne (fun hu => k344 p3 p7 hu a1)
    let p12 := fun hu => k230 p11 hu
    let p13 := of_not_ne (fun hu => k37 p10 p12 hu)
    let p14 := fun hu => k249 p13 hu
    let p15 := of_not_ne (fun hu => k40 p9 hu p14)
    let p16 := fun hu => k254 p15 hu
    let p17 := of_not_ne (fun hu => k64 p1 p16 hu)
    let p18 := fun hu => k263 hu p17
    let p19 := of_not_ne (fun hu => k43 hu p0 p18)
    let p20 := fun hu => k168 hu p19
    let p21 := fun hu => k132 hu p15
    let p22 := fun hu => k130 hu a3
    let p23 := of_not_ne (fun hu => k10 hu p21 p22)
    let p24 := fun hu => k137 p23 hu
    let p25 := fun hu => k285 hu p17
    let p26 := of_not_ne (fun hu => k51 p24 hu p25)
    let p27 := fun hu => k171 hu p26
    let p28 := fun hu => k312 hu
    let p29 := fun hu => k247 p13 hu
    let p30 := of_not_ne (fun hu => k38 hu p28 p29)
    let p31 := fun hu => k92 hu p30
    let p32 := fun hu => k95 hu a0
    let p33 := of_not_ne (fun hu => k3 p31 p32 hu)
    let p34 := fun hu => k88 p33 hu
    k17 p20 p27 p34
  have k360 : c 10 = 2 → c 1 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k310 hu
    let p1 := fun hu => k155 hu a0
    let p2 := of_not_ne (fun hu => k14 hu p0 p1)
    let p3 := fun hu => k157 p2 hu
    let p4 := fun hu => k88 hu a0
    let p5 := of_not_ne (fun hu => k3 a1 hu p4)
    let p6 := fun hu => k98 p5 hu
    k71 p3 p6 a2
  have k361 : c 18 = 1 → c 25 ≠ 1 → c 11 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k174 hu a0
    let p1 := of_not_ne (fun hu => k19 hu p0 a2)
    let p2 := fun hu => k179 p1 hu
    let p3 := fun hu => k307 hu
    let p4 := fun hu => k230 a0 hu
    let p5 := of_not_ne (fun hu => k37 p3 p4 hu)
    let p6 := fun hu => k249 p5 hu
    k40 p2 a1 p6
  have k362 : c 38 = 0 → c 43 ≠ 0 → c 12 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k191 hu a0
    let p1 := of_not_ne (fun hu => k21 p0 hu a2)
    let p2 := fun hu => k195 p1 hu
    let p3 := fun hu => k141 hu a0
    let p4 := fun hu => k309 hu
    let p5 := of_not_ne (fun hu => k12 p3 p4 hu)
    let p6 := fun hu => k144 p5 hu
    k65 a1 p2 p6
  have k363 : c 38 = 2 → c 46 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k315 hu
    let p1 := fun hu => k296 a0 hu
    let p2 := of_not_ne (fun hu => k63 hu p0 p1)
    let p3 := fun hu => k300 p2 hu
    let p4 := fun hu => k299 a0 hu
    let p5 := of_not_ne (fun hu => k69 a1 hu p4)
    let p6 := fun hu => k305 p5 hu
    k71 p3 p6 a2
  have k364 : c 0 ≠ 0 → c 38 ≠ 0 → c 9 ≠ 0 → c 21 = 2 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k313 hu
    let p1 := fun hu => k308 hu
    let p2 := fun hu => k359 hu a0 a2 a3
    let p3 := fun hu => k291 hu a4
    let p4 := of_not_ne (fun hu => k53 hu p2 p3)
    let p5 := fun hu => k286 p4 hu
    let p6 := fun hu => k356 hu a4
    let p7 := fun hu => k363 hu p5 p6
    let p8 := of_not_ne (fun hu => k59 a1 hu p7)
    let p9 := fun hu => k298 p8 hu
    let p10 := of_not_ne (fun hu => k69 p5 p9 hu)
    let p11 := fun hu => k85 hu p10
    let p12 := of_not_ne (fun hu => k2 a0 hu p11)
    let p13 := fun hu => k74 p12 hu
    let p14 := of_not_ne (fun hu => k15 a2 p13 hu)
    let p15 := fun hu => k178 hu a3
    let p16 := of_not_ne (fun hu => k344 p14 p15 hu a0)
    let p17 := of_not_ne (fun hu => k361 p16 hu p15)
    let p18 := fun hu => k254 p17 hu
    let p19 := of_not_ne (fun hu => k64 p1 p18 hu)
    let p20 := fun hu => k263 hu p19
    let p21 := of_not_ne (fun hu => k43 hu p0 p20)
    let p22 := fun hu => k168 hu p21
    let p23 := fun hu => k132 hu p17
    let p24 := fun hu => k130 hu a3
    let p25 := of_not_ne (fun hu => k10 hu p23 p24)
    let p26 := fun hu => k137 p25 hu
    let p27 := fun hu => k285 hu p19
    let p28 := of_not_ne (fun hu => k51 p26 hu p27)
    let p29 := fun hu => k171 hu p28
    let p30 := fun hu => k94 hu p4
    let p31 := fun hu => k360 hu p30 p6
    k17 p22 p29 p31
  have k365 : c 38 ≠ 0 → c 9 ≠ 0 → c 21 = 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k364 hu a0 a1 a2 a3)
    let p1 := fun hu => k79 p0 hu
    let p2 := fun hu => k330 hu p1
    let p3 := fun hu => k184 hu a2
    let p4 := of_not_ne (fun hu => k21 p2 hu p3)
    let p5 := fun hu => k83 p0 hu
    let p6 := fun hu => k356 hu a3
    let p7 := fun hu => k363 hu p5 p6
    let p8 := of_not_ne (fun hu => k59 a0 hu p7)
    k192 p4 p8
  have k366 : c 32 ≠ 1 → c 21 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k307 hu
    let p1 := fun hu => k358 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => k365 hu p1 a1 a2)
    let p3 := fun hu => k184 hu a1
    let p4 := of_not_ne (fun hu => k362 p2 hu p3)
    let p5 := fun hu => k292 hu p4
    let p6 := fun hu => k66 p4 hu
    let p7 := fun hu => k341 hu p5 p6
    let p8 := of_not_ne (fun hu => k48 hu a0 p7)
    let p9 := fun hu => k113 hu a2
    let p10 := of_not_ne (fun hu => k340 p8 hu p9)
    let p11 := fun hu => k232 hu p10
    let p12 := fun hu => k237 hu a2
    let p13 := of_not_ne (fun hu => k32 p11 hu p12)
    let p14 := fun hu => k214 hu p13
    let p15 := fun hu => k228 hu p10
    let p16 := fun hu => k311 hu
    let p17 := of_not_ne (fun hu => k30 p15 p16 hu)
    let p18 := fun hu => k210 hu p17
    let p19 := of_not_ne (fun hu => k27 hu p14 p18)
    let p20 := fun hu => k211 p19 hu
    let p21 := fun hu => k163 hu p13
    let p22 := of_not_ne (fun hu => k15 p1 p21 hu)
    let p23 := fun hu => k161 p22 hu
    let p24 := of_not_ne (fun hu => k31 p20 hu p23)
    let p25 := fun hu => k230 p24 hu
    let p26 := fun hu => k216 p19 hu
    let p27 := fun hu => k312 hu
    let p28 := of_not_ne (fun hu => k38 p26 p27 hu)
    let p29 := fun hu => k247 hu p28
    k37 p0 p25 p29
  have k367 : c 21 = 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k366 hu a0 a1)
    let p1 := fun hu => k272 p0 hu
    let p2 := fun hu => k246 a0 hu
    let p3 := of_not_ne (fun hu => k55 hu p1 p2)
    let p4 := fun hu => k292 p3 hu
    let p5 := fun hu => k184 hu a0
    let p6 := fun hu => k362 hu p4 p5
    let p7 := of_not_ne (fun hu => k365 p6 hu a0 a1)
    let p8 := fun hu => k162 p7 hu
    let p9 := fun hu => k237 hu a1
    let p10 := of_not_ne (fun hu => k32 p8 hu p9)
    let p11 := fun hu => k214 hu p10
    let p12 := fun hu => k159 p7 hu
    let p13 := fun hu => k308 hu
    let p14 := fun hu => k109 hu p0
    let p15 := fun hu => k113 hu a1
    let p16 := of_not_ne (fun hu => k5 hu p14 p15)
    let p17 := fun hu => k100 p16 hu
    let p18 := fun hu => k313 hu
    let p19 := of_not_ne (fun hu => k43 p17 p18 hu)
    let p20 := fun hu => k263 p19 hu
    let p21 := of_not_ne (fun hu => k64 p13 hu p20)
    let p22 := fun hu => k254 hu p21
    let p23 := fun hu => k178 hu a0
    let p24 := fun hu => k361 hu p22 p23
    let p25 := of_not_ne (fun hu => k31 p12 p24 hu)
    let p26 := fun hu => k213 hu p25
    let p27 := of_not_ne (fun hu => k27 hu p11 p26)
    let p28 := fun hu => k311 hu
    let p29 := fun hu => k105 p16 hu
    let p30 := fun hu => k233 p10 hu
    let p31 := of_not_ne (fun hu => k47 p29 p30 hu)
    let p32 := fun hu => k229 hu p31
    let p33 := of_not_ne (fun hu => k30 hu p28 p32)
    k209 p27 p33
  have k368 : c 30 = 1 → c 5 ≠ 0 → c 34 ≠ 1 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k219 hu a0
    let p1 := of_not_ne (fun hu => k28 hu p0 a3)
    let p2 := fun hu => k221 p1 hu
    let p3 := fun hu => k135 hu a0
    let p4 := of_not_ne (fun hu => k10 a1 p3 hu)
    let p5 := fun hu => k139 p4 hu
    k51 p2 a2 p5
  have k369 : c 5 ≠ 0 → c 32 = 1 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k367 hu a2
    let p1 := fun hu => k308 hu
    let p2 := fun hu => k109 hu a1
    let p3 := fun hu => k113 hu a2
    let p4 := of_not_ne (fun hu => k5 hu p2 p3)
    let p5 := fun hu => k100 p4 hu
    let p6 := fun hu => k313 hu
    let p7 := of_not_ne (fun hu => k43 p5 p6 hu)
    let p8 := fun hu => k263 p7 hu
    let p9 := of_not_ne (fun hu => k64 p1 hu p8)
    let p10 := fun hu => k284 hu p9
    let p11 := fun hu => k226 hu a2
    let p12 := fun hu => k368 hu a0 p10 p11
    let p13 := fun hu => k339 hu a0 p0 p12
    let p14 := fun hu => k272 a1 hu
    let p15 := fun hu => k102 p4 hu
    let p16 := of_not_ne (fun hu => k45 p15 p12 hu)
    let p17 := fun hu => k268 p16 hu
    k55 p13 p14 p17
  have k370 : c 19 = 1 → c 15 ≠ 2 → c 31 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k214 hu a0
    let p1 := of_not_ne (fun hu => k27 hu p0 a1)
    let p2 := fun hu => k209 p1 hu
    let p3 := fun hu => k311 hu
    let p4 := fun hu => k233 a0 hu
    let p5 := of_not_ne (fun hu => k47 a2 p4 hu)
    let p6 := fun hu => k229 hu p5
    k30 p2 p3 p6
  have k371 : c 32 = 1 → c 38 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k369 hu a0 a2)
    let p1 := fun hu => k128 p0 hu
    let p2 := fun hu => k367 hu a2
    let p3 := of_not_ne (fun hu => k34 p1 hu p2)
    let p4 := fun hu => k177 hu p3
    let p5 := fun hu => k131 p0 hu
    let p6 := fun hu => k308 hu
    let p7 := fun hu => k109 hu a0
    let p8 := fun hu => k113 hu a2
    let p9 := of_not_ne (fun hu => k5 hu p7 p8)
    let p10 := fun hu => k100 p9 hu
    let p11 := fun hu => k313 hu
    let p12 := of_not_ne (fun hu => k43 p10 p11 hu)
    let p13 := fun hu => k263 p12 hu
    let p14 := of_not_ne (fun hu => k64 p6 hu p13)
    let p15 := fun hu => k254 hu p14
    let p16 := of_not_ne (fun hu => k40 p5 p15 hu)
    let p17 := fun hu => k181 hu p16
    let p18 := of_not_ne (fun hu => k19 hu p4 p17)
    let p19 := fun hu => k173 p18 hu
    let p20 := fun hu => k361 hu p15 p17
    let p21 := of_not_ne (fun hu => k31 p19 p20 hu)
    let p22 := fun hu => k213 hu p21
    let p23 := fun hu => k105 p9 hu
    let p24 := fun hu => k370 hu p22 p23
    let p25 := fun hu => k237 hu a2
    let p26 := of_not_ne (fun hu => k32 hu p24 p25)
    let p27 := fun hu => k162 hu p26
    let p28 := fun hu => k76 hu p18
    let p29 := fun hu => k344 hu p17 p20 p28
    let p30 := of_not_ne (fun hu => k15 p27 hu p29)
    let p31 := fun hu => k166 p30 hu
    let p32 := fun hu => k291 hu a2
    let p33 := of_not_ne (fun hu => k53 hu p31 p32)
    let p34 := fun hu => k286 p33 hu
    let p35 := fun hu => k356 hu a2
    let p36 := fun hu => k363 hu p34 p35
    let p37 := of_not_ne (fun hu => k59 a1 hu p36)
    let p38 := fun hu => k74 hu p30
    let p39 := of_not_ne (fun hu => k2 p28 p38 hu)
    let p40 := fun hu => k85 p39 hu
    let p41 := of_not_ne (fun hu => k69 p34 hu p40)
    k298 p37 p41
  have k372 : c 9 = 1 → c 12 ≠ 2 → c 38 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k74 hu a0
    let p1 := fun hu => k166 a0 hu
    let p2 := fun hu => k291 hu a3
    let p3 := of_not_ne (fun hu => k53 hu p1 p2)
    let p4 := fun hu => k286 p3 hu
    let p5 := fun hu => k356 hu a3
    let p6 := fun hu => k363 hu p4 p5
    let p7 := of_not_ne (fun hu => k59 a2 hu p6)
    let p8 := fun hu => k298 p7 hu
    let p9 := of_not_ne (fun hu => k69 p4 p8 hu)
    let p10 := fun hu => k85 hu p9
    let p11 := of_not_ne (fun hu => k2 hu p0 p10)
    let p12 := fun hu => k192 hu p7
    let p13 := of_not_ne (fun hu => k21 hu p12 a1)
    let p14 := of_not_ne (fun hu => k330 p13 hu)
    k79 p11 p14
  have k373 : c 42 = 1 → c 25 ≠ 2 → c 36 = 0 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k254 hu a0
    let p1 := of_not_ne (fun hu => k40 hu p0 a1)
    let p2 := fun hu => k131 hu p1
    let p3 := fun hu => k367 hu a3
    let p4 := of_not_ne (fun hu => k339 a2 p2 p3 hu)
    let p5 := fun hu => k284 hu a0
    let p6 := fun hu => k226 hu a3
    k368 p4 p2 p5 p6
  have k374 : c 42 = 2 → c 10 ≠ 2 → c 36 = 0 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k367 hu a3
    let p1 := fun hu => k313 hu
    let p2 := fun hu => k263 hu a0
    let p3 := of_not_ne (fun hu => k43 hu p1 p2)
    let p4 := fun hu => k100 hu p3
    let p5 := fun hu => k113 hu a3
    let p6 := of_not_ne (fun hu => k5 p4 hu p5)
    let p7 := fun hu => k103 p6 hu
    let p8 := of_not_ne (fun hu => k339 a2 hu p0 p7)
    let p9 := fun hu => k168 hu p3
    let p10 := of_not_ne (fun hu => k17 p9 hu a1)
    let p11 := fun hu => k171 p10 hu
    let p12 := fun hu => k285 hu a0
    let p13 := of_not_ne (fun hu => k51 hu p11 p12)
    k137 p8 p13
  have k375 : c 42 = 1 → c 36 = 0 → c 0 ≠ 0 → c 9 = 2 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k373 a0 hu a1 a4)
    let p1 := fun hu => k181 hu p0
    let p2 := of_not_ne (fun hu => k344 a3 p1 hu a2)
    let p3 := fun hu => k254 hu a0
    k361 p2 p3 p1
  have k376 : c 12 = 0 → c 9 = 2 → c 36 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k182 a0 hu
    let p1 := fun hu => k367 hu a3
    let p2 := of_not_ne (fun hu => k34 p0 hu p1)
    let p3 := fun hu => k245 p2 hu
    let p4 := of_not_ne (fun hu => k55 hu p3 a2)
    let p5 := fun hu => k313 hu
    let p6 := fun hu => k308 hu
    let p7 := of_not_ne (fun hu => k330 a0 hu)
    let p8 := fun hu => k79 hu p7
    let p9 := fun hu => k375 hu p4 p8 a1 a3
    let p10 := of_not_ne (fun hu => k64 p6 p9 hu)
    let p11 := fun hu => k263 hu p10
    let p12 := of_not_ne (fun hu => k43 hu p5 p11)
    let p13 := fun hu => k100 hu p12
    let p14 := fun hu => k113 hu a3
    let p15 := of_not_ne (fun hu => k5 p13 hu p14)
    let p16 := fun hu => k103 p15 hu
    let p17 := of_not_ne (fun hu => k339 p4 hu p1 p16)
    let p18 := fun hu => k137 p17 hu
    let p19 := of_not_ne (fun hu => k374 p10 hu p4 a3)
    let p20 := fun hu => k356 hu a3
    let p21 := of_not_ne (fun hu => k360 p19 hu p20)
    let p22 := fun hu => k89 p21 hu
    let p23 := fun hu => k226 hu a3
    let p24 := of_not_ne (fun hu => k28 p22 hu p23)
    let p25 := fun hu => k222 p24 hu
    let p26 := fun hu => k285 hu p10
    k51 p18 p25 p26
  have k377 : c 9 = 2 → c 36 ≠ 2 → c 12 ≠ 2 → c 38 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k376 hu a0 a1 a4
    let p1 := of_not_ne (fun hu => k21 p0 hu a2)
    let p2 := fun hu => k192 p1 hu
    let p3 := of_not_ne (fun hu => k59 a3 p2 hu)
    let p4 := fun hu => k356 hu a4
    let p5 := of_not_ne (fun hu => k363 p3 hu p4)
    let p6 := fun hu => k83 hu p5
    let p7 := fun hu => k75 hu a0
    let p8 := of_not_ne (fun hu => k2 p6 hu p7)
    let p9 := fun hu => k80 p8 hu
    let p10 := fun hu => k334 hu p1
    let p11 := of_not_ne (fun hu => k24 hu p9 p10)
    let p12 := fun hu => k197 p11 hu
    let p13 := fun hu => k186 p1 hu
    let p14 := fun hu => k200 p11 hu
    let p15 := fun hu => k189 p1 hu
    let p16 := fun hu => k203 p11 hu
    let p17 := fun hu => k351 hu p15 p16 p14 p12
    let p18 := fun hu => k353 hu p17 p15 p13 p12
    let p19 := of_not_ne (fun hu => k33 p14 p18 hu)
    let p20 := fun hu => k240 p19 hu
    let p21 := of_not_ne (fun hu => k39 hu p13 p20)
    let p22 := fun hu => k251 p21 hu
    let p23 := fun hu => k150 hu p19
    let p24 := fun hu => k348 hu p23 p17 p20 p12
    let p25 := of_not_ne (fun hu => k50 p24 p15 hu)
    let p26 := fun hu => k258 hu p25
    let p27 := of_not_ne (fun hu => k42 p22 hu p26)
    let p28 := fun hu => k207 hu p27
    let p29 := fun hu => k117 hu p21
    let p30 := of_not_ne (fun hu => k8 p29 p17 hu)
    let p31 := fun hu => k116 p30 hu
    k25 p12 p28 p31
  have k378 : c 12 = 1 → c 13 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k197 a1 hu
    let p1 := fun hu => k186 a0 hu
    let p2 := fun hu => k200 a1 hu
    let p3 := fun hu => k189 a0 hu
    let p4 := fun hu => k203 a1 hu
    let p5 := fun hu => k351 hu p3 p4 p2 p0
    let p6 := fun hu => k353 hu p5 p3 p1 p0
    let p7 := of_not_ne (fun hu => k33 p2 p6 hu)
    let p8 := fun hu => k240 p7 hu
    let p9 := of_not_ne (fun hu => k39 hu p1 p8)
    let p10 := fun hu => k251 p9 hu
    let p11 := fun hu => k150 hu p7
    let p12 := fun hu => k348 hu p11 p5 p8 p0
    let p13 := of_not_ne (fun hu => k50 p12 p3 hu)
    let p14 := fun hu => k258 hu p13
    let p15 := of_not_ne (fun hu => k42 p10 hu p14)
    let p16 := fun hu => k207 hu p15
    let p17 := fun hu => k117 hu p9
    let p18 := of_not_ne (fun hu => k8 p17 p5 hu)
    let p19 := fun hu => k116 p18 hu
    k25 p0 p16 p19
  have k379 : c 36 = 0 → c 25 ≠ 2 → c 10 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k308 hu
    let p1 := fun hu => k373 hu a1 a0 a3
    let p2 := fun hu => k374 hu a2 a0 a3
    k64 p0 p1 p2
  have k380 : c 31 ≠ 0 → c 12 ≠ 2 → c 38 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k372 hu a1 a2 a3
    let p1 := fun hu => k113 hu a3
    let p2 := fun hu => k340 hu a0 p1
    let p3 := fun hu => k371 hu a2 a3
    let p4 := of_not_ne (fun hu => k48 p2 p3 hu)
    let p5 := fun hu => k273 p4 hu
    let p6 := fun hu => k377 hu p5 a1 a2 a3
    let p7 := of_not_ne (fun hu => k15 hu p0 p6)
    let p8 := fun hu => k73 hu p7
    let p9 := fun hu => k307 hu
    let p10 := fun hu => k159 p7 hu
    let p11 := fun hu => k162 p7 hu
    let p12 := fun hu => k237 hu a3
    let p13 := of_not_ne (fun hu => k32 p11 hu p12)
    let p14 := of_not_ne (fun hu => k370 p13 hu a0)
    let p15 := fun hu => k213 p14 hu
    let p16 := of_not_ne (fun hu => k31 p10 hu p15)
    let p17 := fun hu => k230 p16 hu
    let p18 := of_not_ne (fun hu => k37 p9 p17 hu)
    let p19 := fun hu => k249 p18 hu
    let p20 := fun hu => k312 hu
    let p21 := fun hu => k217 p14 hu
    let p22 := of_not_ne (fun hu => k38 hu p20 p21)
    let p23 := fun hu => k92 hu p22
    let p24 := fun hu => k356 hu a3
    let p25 := fun hu => k360 hu p23 p24
    let p26 := fun hu => k379 hu p19 p25 a3
    let p27 := of_not_ne (fun hu => k55 p26 hu p5)
    let p28 := fun hu => k245 hu p27
    let p29 := fun hu => k367 hu a3
    let p30 := of_not_ne (fun hu => k34 hu p28 p29)
    let p31 := fun hu => k176 hu p30
    let p32 := fun hu => k174 hu p16
    let p33 := of_not_ne (fun hu => k19 p31 p32 hu)
    let p34 := fun hu => k78 hu p33
    let p35 := of_not_ne (fun hu => k2 p8 hu p34)
    let p36 := fun hu => k182 hu p30
    let p37 := of_not_ne (fun hu => k21 p36 hu a1)
    let p38 := fun hu => k378 p37 hu
    let p39 := fun hu => k334 hu p37
    let p40 := of_not_ne (fun hu => k24 p38 hu p39)
    k80 p35 p40
  have k381 : c 12 ≠ 2 → c 43 ≠ 0 → c 38 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k372 hu a0 a2 a3
    let p1 := of_not_ne (fun hu => k380 hu a0 a2 a3)
    let p2 := fun hu => k232 hu p1
    let p3 := fun hu => k237 hu a3
    let p4 := of_not_ne (fun hu => k32 p2 hu p3)
    let p5 := fun hu => k214 hu p4
    let p6 := fun hu => k228 hu p1
    let p7 := fun hu => k311 hu
    let p8 := of_not_ne (fun hu => k30 p6 p7 hu)
    let p9 := fun hu => k210 hu p8
    let p10 := of_not_ne (fun hu => k27 hu p5 p9)
    let p11 := fun hu => k211 p10 hu
    let p12 := fun hu => k307 hu
    let p13 := fun hu => k216 p10 hu
    let p14 := fun hu => k312 hu
    let p15 := of_not_ne (fun hu => k38 p13 p14 hu)
    let p16 := fun hu => k247 hu p15
    let p17 := of_not_ne (fun hu => k37 p12 hu p16)
    let p18 := fun hu => k230 hu p17
    let p19 := of_not_ne (fun hu => k31 p11 p18 hu)
    let p20 := fun hu => k161 hu p19
    let p21 := of_not_ne (fun hu => k15 hu p0 p20)
    let p22 := fun hu => k371 hu a2 a3
    let p23 := fun hu => k269 p1 hu
    let p24 := fun hu => k314 hu
    let p25 := of_not_ne (fun hu => k62 p23 p24 hu)
    let p26 := fun hu => k275 hu p25
    let p27 := of_not_ne (fun hu => k48 hu p22 p26)
    let p28 := fun hu => k276 p27 hu
    let p29 := fun hu => k316 hu
    let p30 := of_not_ne (fun hu => k68 p28 p29 hu)
    let p31 := fun hu => k303 hu p30
    let p32 := of_not_ne (fun hu => k65 a1 hu p31)
    let p33 := fun hu => k195 hu p32
    let p34 := of_not_ne (fun hu => k21 hu p33 a0)
    let p35 := fun hu => k182 p34 hu
    let p36 := fun hu => k367 hu a3
    let p37 := of_not_ne (fun hu => k34 p35 hu p36)
    let p38 := fun hu => k177 hu p37
    let p39 := fun hu => k338 p21 p38 p36 hu a3
    let p40 := fun hu => k105 hu p1
    let p41 := fun hu => k113 hu a3
    let p42 := of_not_ne (fun hu => k5 p40 hu p41)
    let p43 := fun hu => k103 p42 hu
    let p44 := of_not_ne (fun hu => k317 p30 hu p22 a1)
    let p45 := fun hu => k268 hu p44
    let p46 := of_not_ne (fun hu => k45 hu p43 p45)
    let p47 := fun hu => k218 hu p46
    let p48 := fun hu => k226 hu a3
    let p49 := of_not_ne (fun hu => k28 p47 hu p48)
    let p50 := fun hu => k90 hu p49
    let p51 := fun hu => k93 hu p15
    k3 p39 p50 p51
  have k382 : c 36 = 2 → c 12 = 2 → c 32 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k273 hu a0
    let p1 := of_not_ne (fun hu => k48 hu a2 p0)
    let p2 := fun hu => k113 hu a3
    let p3 := of_not_ne (fun hu => k340 p1 hu p2)
    let p4 := fun hu => k232 hu p3
    let p5 := fun hu => k237 hu a3
    let p6 := of_not_ne (fun hu => k32 p4 hu p5)
    let p7 := fun hu => k163 hu p6
    let p8 := fun hu => k214 hu p6
    let p9 := fun hu => k228 hu p3
    let p10 := fun hu => k311 hu
    let p11 := of_not_ne (fun hu => k30 p9 p10 hu)
    let p12 := fun hu => k210 hu p11
    let p13 := of_not_ne (fun hu => k27 hu p8 p12)
    let p14 := fun hu => k211 p13 hu
    let p15 := fun hu => k307 hu
    let p16 := fun hu => k216 p13 hu
    let p17 := fun hu => k312 hu
    let p18 := of_not_ne (fun hu => k38 p16 p17 hu)
    let p19 := fun hu => k247 hu p18
    let p20 := of_not_ne (fun hu => k37 p15 hu p19)
    let p21 := fun hu => k230 hu p20
    let p22 := of_not_ne (fun hu => k31 p14 p21 hu)
    let p23 := fun hu => k161 hu p22
    let p24 := of_not_ne (fun hu => k15 hu p7 p23)
    let p25 := fun hu => k73 hu p24
    let p26 := fun hu => k184 a1 hu
    let p27 := fun hu => k108 hu p1
    let p28 := of_not_ne (fun hu => k5 p27 hu p2)
    let p29 := fun hu => k103 p28 hu
    let p30 := fun hu => k268 hu a0
    let p31 := of_not_ne (fun hu => k45 hu p29 p30)
    let p32 := fun hu => k218 hu p31
    let p33 := fun hu => k226 hu a3
    let p34 := of_not_ne (fun hu => k28 p32 hu p33)
    let p35 := fun hu => k90 hu p34
    let p36 := fun hu => k93 hu p18
    let p37 := of_not_ne (fun hu => k3 hu p35 p36)
    let p38 := of_not_ne (fun hu => k338 p24 hu p26 p37 a3)
    let p39 := fun hu => k77 hu p38
    let p40 := fun hu => k350 a1 hu
    let p41 := fun hu => k94 p37 hu
    let p42 := fun hu => k291 hu a3
    let p43 := of_not_ne (fun hu => k53 p41 hu p42)
    let p44 := fun hu => k264 hu p43
    let p45 := fun hu => k337 hu a1 p44 p25
    let p46 := of_not_ne (fun hu => k24 p40 p45 hu)
    let p47 := fun hu => k81 hu p46
    k2 p25 p39 p47
  have k383 : c 1 = 0 → c 36 = 0 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k307 hu
    let p1 := fun hu => k92 a0 hu
    let p2 := fun hu => k312 hu
    let p3 := of_not_ne (fun hu => k38 p1 p2 hu)
    let p4 := fun hu => k247 hu p3
    let p5 := of_not_ne (fun hu => k37 p0 hu p4)
    let p6 := fun hu => k230 hu p5
    let p7 := fun hu => k244 hu a1
    let p8 := fun hu => k367 hu a2
    let p9 := of_not_ne (fun hu => k34 p7 hu p8)
    let p10 := fun hu => k177 hu p9
    let p11 := fun hu => k338 hu p10 p8 a0 a2
    let p12 := fun hu => k94 a0 hu
    let p13 := fun hu => k291 hu a2
    let p14 := of_not_ne (fun hu => k53 p12 hu p13)
    let p15 := fun hu => k166 hu p14
    let p16 := of_not_ne (fun hu => k15 p11 p15 hu)
    let p17 := fun hu => k161 p16 hu
    let p18 := of_not_ne (fun hu => k31 hu p6 p17)
    let p19 := fun hu => k173 hu p18
    let p20 := fun hu => k89 a0 hu
    let p21 := fun hu => k226 hu a2
    let p22 := of_not_ne (fun hu => k28 p20 hu p21)
    let p23 := fun hu => k219 p22 hu
    let p24 := of_not_ne (fun hu => k339 a1 hu p8 p23)
    let p25 := fun hu => k131 p24 hu
    let p26 := fun hu => k248 p5 hu
    let p27 := of_not_ne (fun hu => k40 p25 p26 hu)
    let p28 := fun hu => k181 hu p27
    k19 p19 p10 p28
  have k384 : c 43 ≠ 0 → c 38 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k381 hu a0 a1 a2)
    let p1 := fun hu => k196 p0 hu
    let p2 := of_not_ne (fun hu => k65 a0 hu p1)
    let p3 := fun hu => k293 hu p2
    let p4 := fun hu => k371 hu a1 a2
    let p5 := fun hu => k382 hu p0 p4 a2
    let p6 := of_not_ne (fun hu => k55 hu p3 p5)
    let p7 := fun hu => k244 hu p6
    let p8 := fun hu => k367 hu a2
    let p9 := of_not_ne (fun hu => k34 p7 hu p8)
    let p10 := fun hu => k177 hu p9
    let p11 := fun hu => k383 hu p6 a2
    let p12 := fun hu => k356 hu a2
    let p13 := fun hu => k360 hu p11 p12
    let p14 := of_not_ne (fun hu => k379 p6 hu p13 a2)
    let p15 := fun hu => k181 hu p14
    let p16 := of_not_ne (fun hu => k19 hu p10 p15)
    let p17 := fun hu => k173 p16 hu
    let p18 := fun hu => k41 hu p14
    let p19 := fun hu => k361 hu p18 p15
    let p20 := of_not_ne (fun hu => k31 p17 p19 hu)
    let p21 := fun hu => k213 hu p20
    let p22 := fun hu => k314 hu
    let p23 := fun hu => k316 hu
    let p24 := fun hu => k317 hu p5 p4 a0
    let p25 := of_not_ne (fun hu => k68 hu p23 p24)
    let p26 := fun hu => k276 hu p25
    let p27 := of_not_ne (fun hu => k48 p26 p4 hu)
    let p28 := fun hu => k275 p27 hu
    let p29 := of_not_ne (fun hu => k62 hu p22 p28)
    let p30 := fun hu => k269 hu p29
    let p31 := fun hu => k370 hu p21 p30
    let p32 := fun hu => k237 hu a2
    let p33 := of_not_ne (fun hu => k32 hu p31 p32)
    let p34 := fun hu => k162 hu p33
    let p35 := fun hu => k76 hu p16
    let p36 := fun hu => k344 hu p15 p19 p35
    let p37 := of_not_ne (fun hu => k15 p34 hu p36)
    let p38 := fun hu => k166 p37 hu
    let p39 := fun hu => k291 hu a2
    let p40 := of_not_ne (fun hu => k53 hu p38 p39)
    let p41 := fun hu => k286 p40 hu
    let p42 := fun hu => k193 p0 hu
    let p43 := of_not_ne (fun hu => k59 a1 hu p42)
    let p44 := fun hu => k298 p43 hu
    let p45 := fun hu => k74 hu p37
    let p46 := of_not_ne (fun hu => k2 p35 p45 hu)
    let p47 := fun hu => k85 p46 hu
    k69 p41 p44 p47
  have k385 : c 38 ≠ 0 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k384 hu a0 a1)
    let p1 := fun hu => k194 hu p0
    let p2 := fun hu => k143 hu p0
    let p3 := fun hu => k309 hu
    let p4 := of_not_ne (fun hu => k12 p2 p3 hu)
    let p5 := fun hu => k142 p4 hu
    let p6 := of_not_ne (fun hu => k59 a0 hu p5)
    let p7 := fun hu => k192 hu p6
    let p8 := of_not_ne (fun hu => k21 p1 p7 hu)
    let p9 := fun hu => k350 p8 hu
    let p10 := fun hu => k371 hu a0 a1
    let p11 := fun hu => k292 hu p0
    let p12 := fun hu => k66 p0 hu
    let p13 := fun hu => k341 hu p11 p12
    let p14 := of_not_ne (fun hu => k48 hu p10 p13)
    let p15 := fun hu => k113 hu a1
    let p16 := of_not_ne (fun hu => k340 p14 hu p15)
    let p17 := fun hu => k232 hu p16
    let p18 := fun hu => k237 hu a1
    let p19 := of_not_ne (fun hu => k32 p17 hu p18)
    let p20 := fun hu => k163 hu p19
    let p21 := fun hu => k214 hu p19
    let p22 := fun hu => k228 hu p16
    let p23 := fun hu => k311 hu
    let p24 := of_not_ne (fun hu => k30 p22 p23 hu)
    let p25 := fun hu => k210 hu p24
    let p26 := of_not_ne (fun hu => k27 hu p21 p25)
    let p27 := fun hu => k211 p26 hu
    let p28 := fun hu => k307 hu
    let p29 := fun hu => k216 p26 hu
    let p30 := fun hu => k312 hu
    let p31 := of_not_ne (fun hu => k38 p29 p30 hu)
    let p32 := fun hu => k247 hu p31
    let p33 := of_not_ne (fun hu => k37 p28 hu p32)
    let p34 := fun hu => k230 hu p33
    let p35 := of_not_ne (fun hu => k31 p27 p34 hu)
    let p36 := fun hu => k161 hu p35
    let p37 := of_not_ne (fun hu => k15 hu p20 p36)
    let p38 := fun hu => k165 p37 hu
    let p39 := fun hu => k291 hu a1
    let p40 := of_not_ne (fun hu => k53 p38 hu p39)
    let p41 := fun hu => k264 hu p40
    let p42 := fun hu => k73 hu p37
    let p43 := fun hu => k337 hu p8 p41 p42
    let p44 := fun hu => k382 hu p8 p10 a1
    let p45 := of_not_ne (fun hu => k55 p11 hu p44)
    let p46 := fun hu => k245 hu p45
    let p47 := fun hu => k367 hu a1
    let p48 := of_not_ne (fun hu => k34 hu p46 p47)
    let p49 := fun hu => k176 hu p48
    let p50 := fun hu => k175 hu p35
    let p51 := of_not_ne (fun hu => k19 p49 hu p50)
    let p52 := fun hu => k77 hu p51
    let p53 := of_not_ne (fun hu => k2 p42 p52 hu)
    let p54 := fun hu => k81 p53 hu
    k24 p9 p43 p54
  have k386 : c 9 = 0 → c 36 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k312 hu
    let p2 := fun hu => k73 hu a0
    let p3 := of_not_ne (fun hu => k385 hu a2)
    let p4 := fun hu => k297 p3 hu
    let p5 := fun hu => k165 a0 hu
    let p6 := fun hu => k291 hu a2
    let p7 := of_not_ne (fun hu => k53 p5 hu p6)
    let p8 := fun hu => k287 p7 hu
    let p9 := of_not_ne (fun hu => k69 p4 p8 hu)
    let p10 := fun hu => k85 hu p9
    let p11 := of_not_ne (fun hu => k2 p2 hu p10)
    let p12 := fun hu => k77 p11 hu
    let p13 := fun hu => k367 hu a2
    let p14 := fun hu => k338 a0 p12 p13 hu a2
    let p15 := fun hu => k95 hu p7
    let p16 := of_not_ne (fun hu => k3 p14 p15 hu)
    let p17 := fun hu => k93 p16 hu
    let p18 := of_not_ne (fun hu => k38 hu p1 p17)
    let p19 := fun hu => k216 hu p18
    let p20 := fun hu => k162 a0 hu
    let p21 := fun hu => k237 hu a2
    let p22 := of_not_ne (fun hu => k32 p20 hu p21)
    let p23 := fun hu => k214 hu p22
    let p24 := of_not_ne (fun hu => k27 p19 p23 hu)
    let p25 := fun hu => k210 p24 hu
    let p26 := of_not_ne (fun hu => k30 hu p0 p25)
    let p27 := fun hu => k228 p26 hu
    let p28 := fun hu => k113 hu a2
    let p29 := fun hu => k340 hu p27 p28
    let p30 := fun hu => k307 hu
    let p31 := fun hu => k159 a0 hu
    let p32 := fun hu => k213 p24 hu
    let p33 := of_not_ne (fun hu => k31 p31 hu p32)
    let p34 := fun hu => k230 p33 hu
    let p35 := of_not_ne (fun hu => k37 p30 p34 hu)
    let p36 := fun hu => k249 p35 hu
    let p37 := fun hu => k356 hu a2
    let p38 := fun hu => k360 hu p14 p37
    let p39 := fun hu => k379 hu p36 p38 a2
    let p40 := of_not_ne (fun hu => k55 p39 hu a1)
    let p41 := fun hu => k272 hu p40
    let p42 := fun hu => k141 hu p3
    let p43 := fun hu => k309 hu
    let p44 := of_not_ne (fun hu => k12 p42 p43 hu)
    let p45 := fun hu => k144 p44 hu
    let p46 := fun hu => k341 hu p39 p45
    k48 p29 p41 p46
  have k387 : c 18 = 1 → c 36 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k307 hu
    let p1 := fun hu => k230 a0 hu
    let p2 := of_not_ne (fun hu => k37 p0 p1 hu)
    let p3 := fun hu => k249 p2 hu
    let p4 := fun hu => k312 hu
    let p5 := fun hu => k247 p2 hu
    let p6 := of_not_ne (fun hu => k38 hu p4 p5)
    let p7 := fun hu => k92 hu p6
    let p8 := fun hu => k356 hu a2
    let p9 := fun hu => k360 hu p7 p8
    let p10 := fun hu => k379 hu p3 p9 a2
    let p11 := of_not_ne (fun hu => k55 p10 hu a1)
    let p12 := fun hu => k272 hu p11
    let p13 := of_not_ne (fun hu => k385 hu a2)
    let p14 := fun hu => k141 hu p13
    let p15 := fun hu => k309 hu
    let p16 := of_not_ne (fun hu => k12 p14 p15 hu)
    let p17 := fun hu => k144 p16 hu
    let p18 := fun hu => k341 hu p10 p17
    let p19 := of_not_ne (fun hu => k48 hu p12 p18)
    let p20 := fun hu => k311 hu
    let p21 := fun hu => k216 hu p6
    let p22 := fun hu => k212 hu a0
    let p23 := of_not_ne (fun hu => k27 p21 p22 hu)
    let p24 := fun hu => k210 p23 hu
    let p25 := of_not_ne (fun hu => k30 hu p20 p24)
    let p26 := fun hu => k228 p25 hu
    let p27 := fun hu => k113 hu a2
    k340 p19 p26 p27
  have k388 : c 31 = 0 → c 18 ≠ 1 → c 9 ≠ 0 → c 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k232 hu a0
    let p1 := of_not_ne (fun hu => k32 p0 hu a3)
    let p2 := fun hu => k214 hu p1
    let p3 := fun hu => k228 hu a0
    let p4 := fun hu => k311 hu
    let p5 := of_not_ne (fun hu => k30 p3 p4 hu)
    let p6 := fun hu => k210 hu p5
    let p7 := of_not_ne (fun hu => k27 hu p2 p6)
    let p8 := fun hu => k211 p7 hu
    let p9 := fun hu => k163 hu p1
    let p10 := of_not_ne (fun hu => k15 a2 p9 hu)
    let p11 := fun hu => k161 p10 hu
    k31 p8 a1 p11
  have k389 : c 36 ≠ 0 → c 32 ≠ 0 → c 36 ≠ 2 → c 43 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k55 a0 hu a2)
    let p1 := fun hu => k272 hu p0
    let p2 := fun hu => k341 hu a0 a3
    k48 a1 p1 p2
  have k390 : c 33 = 0 → c 26 ≠ 1 → c 24 ≠ 0 → c 20 ≠ 2 → c 44 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k256 hu a0
    let p1 := of_not_ne (fun hu => k42 p0 a1 hu)
    let p2 := fun hu => k281 a0 hu
    let p3 := of_not_ne (fun hu => k67 p2 a4 hu)
    k318 p1 a3 p3 a2
  have k391 : c 20 ≠ 2 → c 13 ≠ 2 → c 12 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k350 a2 hu
    let p1 := of_not_ne (fun hu => k24 p0 hu a1)
    let p2 := fun hu => k201 p1 hu
    let p3 := of_not_ne (fun hu => k33 hu p2 a0)
    let p4 := fun hu => k238 p3 hu
    let p5 := fun hu => k187 a2 hu
    let p6 := of_not_ne (fun hu => k39 p4 hu p5)
    let p7 := fun hu => k252 p6 hu
    let p8 := fun hu => k204 p1 hu
    let p9 := fun hu => k390 hu p7 p4 a0 p8
    let p10 := fun hu => k190 a2 hu
    let p11 := of_not_ne (fun hu => k50 p9 hu p10)
    let p12 := fun hu => k152 hu p11
    let p13 := of_not_ne (fun hu => k319 p3 hu p12 a1)
    let p14 := fun hu => k321 a0 p2 p7 p12 hu p4
    let p15 := of_not_ne (fun hu => k327 p11 hu a0 p14 p4)
    k26 p13 p15
  have k392 : c 33 = 1 → c 37 ≠ 2 → c 7 ≠ 2 → c 3 ≠ 1 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k279 a0 hu
    let p1 := of_not_ne (fun hu => k57 hu p0 a1)
    let p2 := fun hu => k120 hu p1
    let p3 := of_not_ne (fun hu => k8 p2 a3 hu)
    let p4 := fun hu => k152 hu a0
    let p5 := of_not_ne (fun hu => k13 hu p4 a2)
    let p6 := fun hu => k145 p5 hu
    let p7 := of_not_ne (fun hu => k25 p6 a4 hu)
    k116 p3 p7
  have k393 : c 13 ≠ 2 → c 12 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k391 hu a0 a1)
    let p1 := fun hu => k243 p0 hu
    let p2 := fun hu => k150 hu p0
    let p3 := fun hu => k350 a1 hu
    let p4 := of_not_ne (fun hu => k24 p3 hu a0)
    let p5 := fun hu => k336 hu p4 a1
    let p6 := fun hu => k198 p4 hu
    let p7 := fun hu => k392 hu p1 p2 p5 p6
    let p8 := fun hu => k190 a1 hu
    let p9 := of_not_ne (fun hu => k50 hu p7 p8)
    let p10 := fun hu => k187 a1 hu
    let p11 := of_not_ne (fun hu => k348 p9 p2 p5 p10 hu)
    let p12 := fun hu => k114 hu p11
    let p13 := fun hu => k281 p9 hu
    let p14 := fun hu => k204 p4 hu
    let p15 := of_not_ne (fun hu => k67 p13 p14 hu)
    let p16 := fun hu => k125 hu p15
    k8 p12 p5 p16
  have k394 : c 36 ≠ 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k387 hu a0 a1
    let p1 := fun hu => k386 hu a0 a1
    let p2 := fun hu => k237 hu a1
    let p3 := fun hu => k388 hu p0 p1 p2
    let p4 := fun hu => k113 hu a1
    let p5 := fun hu => k340 hu p3 p4
    let p6 := of_not_ne (fun hu => k385 hu a1)
    let p7 := fun hu => k141 hu p6
    let p8 := fun hu => k309 hu
    let p9 := of_not_ne (fun hu => k12 p7 p8 hu)
    let p10 := fun hu => k144 p9 hu
    let p11 := of_not_ne (fun hu => k389 hu p5 a0 p10)
    let p12 := fun hu => k244 hu p11
    let p13 := fun hu => k367 hu a1
    let p14 := of_not_ne (fun hu => k34 p12 hu p13)
    let p15 := fun hu => k177 hu p14
    let p16 := fun hu => k383 hu p11 a1
    let p17 := fun hu => k356 hu a1
    let p18 := fun hu => k360 hu p16 p17
    let p19 := of_not_ne (fun hu => k379 p11 hu p18 a1)
    let p20 := fun hu => k181 hu p19
    let p21 := of_not_ne (fun hu => k19 hu p15 p20)
    let p22 := fun hu => k76 hu p21
    let p23 := fun hu => k292 p11 hu
    let p24 := of_not_ne (fun hu => k362 p6 p23 hu)
    let p25 := of_not_ne (fun hu => k393 hu p24)
    let p26 := fun hu => k81 hu p25
    let p27 := of_not_ne (fun hu => k2 p22 hu p26)
    let p28 := fun hu => k344 hu p20 p0 p22
    let p29 := of_not_ne (fun hu => k15 p1 hu p28)
    k74 p27 p29
  have k395 : c 12 = 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k394 hu a1)
    let p1 := of_not_ne (fun hu => k382 p0 a0 hu a1)
    let p2 := of_not_ne (fun hu => k369 hu p1 a1)
    let p3 := fun hu => k128 p2 hu
    let p4 := fun hu => k184 a0 hu
    let p5 := of_not_ne (fun hu => k34 p3 hu p4)
    let p6 := fun hu => k177 hu p5
    let p7 := fun hu => k131 p2 hu
    let p8 := fun hu => k308 hu
    let p9 := fun hu => k109 hu p1
    let p10 := fun hu => k113 hu a1
    let p11 := of_not_ne (fun hu => k5 hu p9 p10)
    let p12 := fun hu => k100 p11 hu
    let p13 := fun hu => k313 hu
    let p14 := of_not_ne (fun hu => k43 p12 p13 hu)
    let p15 := fun hu => k263 p14 hu
    let p16 := of_not_ne (fun hu => k64 p8 hu p15)
    let p17 := fun hu => k254 hu p16
    let p18 := of_not_ne (fun hu => k40 p7 p17 hu)
    let p19 := fun hu => k181 hu p18
    let p20 := of_not_ne (fun hu => k19 hu p6 p19)
    let p21 := fun hu => k76 hu p20
    let p22 := of_not_ne (fun hu => k393 hu a0)
    let p23 := fun hu => k81 hu p22
    let p24 := of_not_ne (fun hu => k2 p21 hu p23)
    let p25 := fun hu => k74 p24 hu
    let p26 := fun hu => k361 hu p17 p19
    let p27 := fun hu => k344 hu p19 p26 p21
    let p28 := of_not_ne (fun hu => k15 hu p25 p27)
    let p29 := fun hu => k173 p20 hu
    let p30 := of_not_ne (fun hu => k31 p29 p26 hu)
    let p31 := fun hu => k213 hu p30
    let p32 := fun hu => k105 p11 hu
    let p33 := fun hu => k370 hu p31 p32
    let p34 := fun hu => k237 hu a1
    let p35 := of_not_ne (fun hu => k32 hu p33 p34)
    k162 p28 p35
  have k396 : c 48 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k385 hu a0)
    let p1 := fun hu => k191 hu p0
    let p2 := fun hu => k395 hu a0
    let p3 := of_not_ne (fun hu => k21 p1 hu p2)
    let p4 := fun hu => k183 p3 hu
    let p5 := fun hu => k367 hu a0
    let p6 := of_not_ne (fun hu => k34 hu p4 p5)
    let p7 := fun hu => k128 hu p6
    let p8 := fun hu => k369 p7 hu a0
    let p9 := of_not_ne (fun hu => k394 hu a0)
    let p10 := fun hu => k273 hu p9
    let p11 := of_not_ne (fun hu => k48 hu p8 p10)
    let p12 := fun hu => k113 hu a0
    let p13 := of_not_ne (fun hu => k340 p11 hu p12)
    let p14 := fun hu => k307 hu
    let p15 := fun hu => k232 hu p13
    let p16 := fun hu => k237 hu a0
    let p17 := of_not_ne (fun hu => k32 p15 hu p16)
    let p18 := fun hu => k214 hu p17
    let p19 := fun hu => k228 hu p13
    let p20 := fun hu => k311 hu
    let p21 := of_not_ne (fun hu => k30 p19 p20 hu)
    let p22 := fun hu => k210 hu p21
    let p23 := of_not_ne (fun hu => k27 hu p18 p22)
    let p24 := fun hu => k216 p23 hu
    let p25 := fun hu => k312 hu
    let p26 := of_not_ne (fun hu => k38 p24 p25 hu)
    let p27 := fun hu => k247 hu p26
    let p28 := of_not_ne (fun hu => k37 p14 hu p27)
    let p29 := fun hu => k230 hu p28
    let p30 := of_not_ne (fun hu => k388 p13 p29 hu p16)
    let p31 := fun hu => k73 hu p30
    let p32 := fun hu => k378 p3 hu
    let p33 := fun hu => k334 hu p3
    let p34 := of_not_ne (fun hu => k24 p32 hu p33)
    let p35 := fun hu => k80 hu p34
    let p36 := of_not_ne (fun hu => k2 p31 p35 hu)
    let p37 := fun hu => k297 p0 hu
    let p38 := fun hu => k108 hu p11
    let p39 := of_not_ne (fun hu => k5 p38 hu p12)
    let p40 := fun hu => k103 p39 hu
    let p41 := fun hu => k268 hu p9
    let p42 := of_not_ne (fun hu => k45 hu p40 p41)
    let p43 := fun hu => k218 hu p42
    let p44 := fun hu => k226 hu a0
    let p45 := of_not_ne (fun hu => k28 p43 hu p44)
    let p46 := fun hu => k90 hu p45
    let p47 := fun hu => k93 hu p26
    let p48 := of_not_ne (fun hu => k3 hu p46 p47)
    let p49 := fun hu => k94 p48 hu
    let p50 := fun hu => k291 hu a0
    let p51 := of_not_ne (fun hu => k53 p49 hu p50)
    let p52 := fun hu => k287 p51 hu
    let p53 := of_not_ne (fun hu => k69 p37 p52 hu)
    k85 p36 p53
  have k397 : c 5 = 1 → c 1 ≠ 2 → c 16 ≠ 0 → c 36 = 2 → c 46 ≠ 2 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k129 a0 hu
    let p1 := fun hu => k246 hu a3
    let p2 := of_not_ne (fun hu => k34 hu p0 p1)
    let p3 := fun hu => k182 hu p2
    let p4 := of_not_ne (fun hu => k21 p3 hu a5)
    let p5 := fun hu => k192 p4 hu
    let p6 := fun hu => k195 p4 hu
    let p7 := fun hu => k294 a3 hu
    let p8 := of_not_ne (fun hu => k65 hu p6 p7)
    let p9 := fun hu => k143 hu p8
    let p10 := fun hu => k309 hu
    let p11 := of_not_ne (fun hu => k12 p9 p10 hu)
    let p12 := fun hu => k142 p11 hu
    let p13 := of_not_ne (fun hu => k59 hu p5 p12)
    let p14 := fun hu => k297 p13 hu
    let p15 := of_not_ne (fun hu => k69 p14 hu a4)
    let p16 := fun hu => k305 p15 hu
    let p17 := fun hu => k295 p13 hu
    let p18 := fun hu => k315 hu
    let p19 := of_not_ne (fun hu => k63 p17 p18 hu)
    let p20 := fun hu => k301 p19 hu
    let p21 := of_not_ne (fun hu => k71 hu p16 p20)
    let p22 := fun hu => k97 hu p21
    let p23 := of_not_ne (fun hu => k3 p22 hu a1)
    let p24 := fun hu => k87 p23 hu
    let p25 := fun hu => k360 hu p22 p20
    let p26 := of_not_ne (fun hu => k17 hu p24 p25)
    let p27 := fun hu => k170 p26 hu
    let p28 := fun hu => k138 a0 hu
    let p29 := fun hu => k90 p23 hu
    let p30 := of_not_ne (fun hu => k28 a2 p29 hu)
    let p31 := fun hu => k223 p30 hu
    k51 p27 p28 p31
  have k398 : c 1 ≠ 2 → c 25 ≠ 1 → c 30 = 0 → c 36 = 2 → c 0 = 2 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k308 hu
    let p1 := fun hu => k134 hu a2
    let p2 := fun hu => k218 hu a2
    let p3 := fun hu => k85 a4 hu
    let p4 := fun hu => k397 hu a0 p2 a3 p3 a5
    let p5 := of_not_ne (fun hu => k10 p1 p4 hu)
    let p6 := fun hu => k133 p5 hu
    let p7 := of_not_ne (fun hu => k40 hu a1 p6)
    let p8 := fun hu => k179 hu p7
    let p9 := fun hu => k78 a4 hu
    let p10 := of_not_ne (fun hu => k19 p8 hu p9)
    let p11 := fun hu => k177 p10 hu
    let p12 := fun hu => k246 hu a3
    let p13 := of_not_ne (fun hu => k34 hu p11 p12)
    let p14 := fun hu => k182 hu p13
    let p15 := of_not_ne (fun hu => k21 p14 hu a5)
    let p16 := fun hu => k192 p15 hu
    let p17 := fun hu => k195 p15 hu
    let p18 := fun hu => k294 a3 hu
    let p19 := of_not_ne (fun hu => k65 hu p17 p18)
    let p20 := fun hu => k143 hu p19
    let p21 := fun hu => k309 hu
    let p22 := of_not_ne (fun hu => k12 p20 p21 hu)
    let p23 := fun hu => k142 p22 hu
    let p24 := of_not_ne (fun hu => k59 hu p16 p23)
    let p25 := fun hu => k297 p24 hu
    let p26 := of_not_ne (fun hu => k69 p25 hu p3)
    let p27 := fun hu => k305 p26 hu
    let p28 := fun hu => k295 p24 hu
    let p29 := fun hu => k315 hu
    let p30 := of_not_ne (fun hu => k63 p28 p29 hu)
    let p31 := fun hu => k301 p30 hu
    let p32 := of_not_ne (fun hu => k71 hu p27 p31)
    let p33 := fun hu => k97 hu p32
    let p34 := of_not_ne (fun hu => k3 p33 hu a0)
    let p35 := fun hu => k87 p34 hu
    let p36 := fun hu => k360 hu p33 p31
    let p37 := of_not_ne (fun hu => k17 hu p35 p36)
    let p38 := fun hu => k170 p37 hu
    let p39 := fun hu => k139 p5 hu
    let p40 := of_not_ne (fun hu => k51 p38 hu p39)
    let p41 := fun hu => k284 p40 hu
    let p42 := fun hu => k168 p37 hu
    let p43 := fun hu => k313 hu
    let p44 := of_not_ne (fun hu => k43 p42 p43 hu)
    let p45 := fun hu => k263 p44 hu
    k64 p0 p41 p45
  have k399 : c 12 = 1 → c 38 ≠ 0 → c 43 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k195 a0 hu
    let p1 := of_not_ne (fun hu => k65 hu p0 a2)
    let p2 := fun hu => k143 hu p1
    let p3 := fun hu => k309 hu
    let p4 := fun hu => k192 a0 hu
    let p5 := of_not_ne (fun hu => k59 a1 p4 hu)
    let p6 := fun hu => k142 hu p5
    k12 p2 p3 p6
  have k400 : c 25 ≠ 1 → c 2 = 1 → c 36 = 2 → c 0 = 2 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k112 a1 hu
    let p1 := fun hu => k396 hu
    let p2 := of_not_ne (fun hu => k72 hu p0 p1)
    let p3 := fun hu => k289 hu p2
    let p4 := fun hu => k103 a1 hu
    let p5 := fun hu => k268 hu a2
    let p6 := of_not_ne (fun hu => k45 hu p4 p5)
    let p7 := of_not_ne (fun hu => k398 hu a0 p6 a2 a3 a4)
    let p8 := fun hu => k96 p7 hu
    let p9 := of_not_ne (fun hu => k53 p3 hu p8)
    let p10 := fun hu => k287 p9 hu
    let p11 := fun hu => k85 a3 hu
    let p12 := of_not_ne (fun hu => k69 hu p10 p11)
    let p13 := fun hu => k297 hu p12
    let p14 := fun hu => k294 a2 hu
    let p15 := fun hu => k399 hu p13 p14
    let p16 := of_not_ne (fun hu => k21 hu p15 a4)
    let p17 := fun hu => k182 p16 hu
    let p18 := fun hu => k246 hu a2
    let p19 := of_not_ne (fun hu => k34 p17 hu p18)
    let p20 := fun hu => k177 hu p19
    let p21 := fun hu => k78 a3 hu
    let p22 := of_not_ne (fun hu => k19 hu p20 p21)
    let p23 := fun hu => k179 p22 hu
    let p24 := fun hu => k134 hu p6
    let p25 := fun hu => k129 hu p19
    let p26 := of_not_ne (fun hu => k10 p24 p25 hu)
    let p27 := fun hu => k133 p26 hu
    k40 p23 a0 p27
  have k401 : c 25 = 1 → c 15 ≠ 2 → c 11 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k312 hu
    let p1 := fun hu => k307 hu
    let p2 := fun hu => k248 hu a0
    let p3 := of_not_ne (fun hu => k37 p1 p2 hu)
    let p4 := fun hu => k247 p3 hu
    let p5 := of_not_ne (fun hu => k38 hu p0 p4)
    let p6 := fun hu => k216 hu p5
    let p7 := fun hu => k180 hu a0
    let p8 := of_not_ne (fun hu => k19 hu p7 a2)
    let p9 := fun hu => k173 p8 hu
    let p10 := fun hu => k231 hu p3
    let p11 := of_not_ne (fun hu => k31 p9 hu p10)
    let p12 := fun hu => k212 hu p11
    k27 p6 p12 a1
  have k402 : c 11 = 0 → c 10 ≠ 0 → c 25 ≠ 1 → c 36 = 2 → c 46 ≠ 2 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k176 a0 hu
    let p1 := fun hu => k246 hu a3
    let p2 := of_not_ne (fun hu => k34 p0 hu p1)
    let p3 := fun hu => k183 hu p2
    let p4 := of_not_ne (fun hu => k21 hu p3 a5)
    let p5 := fun hu => k191 p4 hu
    let p6 := fun hu => k129 hu p2
    let p7 := fun hu => k179 a0 hu
    let p8 := of_not_ne (fun hu => k40 p7 a2 hu)
    let p9 := fun hu => k133 hu p8
    let p10 := of_not_ne (fun hu => k10 hu p6 p9)
    let p11 := fun hu => k134 p10 hu
    let p12 := fun hu => k268 hu a3
    let p13 := of_not_ne (fun hu => k45 p11 hu p12)
    let p14 := fun hu => k219 hu p13
    let p15 := fun hu => k137 p10 hu
    let p16 := fun hu => k308 hu
    let p17 := fun hu => k255 p8 hu
    let p18 := of_not_ne (fun hu => k64 p16 hu p17)
    let p19 := fun hu => k284 hu p18
    let p20 := of_not_ne (fun hu => k51 p15 p19 hu)
    let p21 := fun hu => k223 hu p20
    let p22 := of_not_ne (fun hu => k28 hu p14 p21)
    let p23 := fun hu => k224 p22 hu
    let p24 := fun hu => k396 hu
    let p25 := of_not_ne (fun hu => k72 p23 hu p24)
    let p26 := fun hu => k290 hu p25
    let p27 := fun hu => k89 hu p22
    let p28 := fun hu => k172 hu p20
    let p29 := of_not_ne (fun hu => k17 a1 hu p28)
    let p30 := fun hu => k87 hu p29
    let p31 := of_not_ne (fun hu => k3 p27 p30 hu)
    let p32 := fun hu => k96 p31 hu
    let p33 := of_not_ne (fun hu => k53 hu p26 p32)
    let p34 := fun hu => k286 p33 hu
    let p35 := fun hu => k99 p31 hu
    let p36 := fun hu => k363 hu p34 p35
    let p37 := of_not_ne (fun hu => k59 p5 hu p36)
    let p38 := of_not_ne (fun hu => k69 p34 hu a4)
    k298 p37 p38
  have k403 : c 31 = 0 → c 36 = 2 → c 0 = 2 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k313 hu
    let p1 := fun hu => k105 hu a0
    let p2 := fun hu => k228 hu a0
    let p3 := fun hu => k311 hu
    let p4 := of_not_ne (fun hu => k30 p2 p3 hu)
    let p5 := fun hu => k210 hu p4
    let p6 := fun hu => k78 a2 hu
    let p7 := fun hu => k401 hu p5 p6
    let p8 := fun hu => k400 p7 hu a1 a2 a3
    let p9 := of_not_ne (fun hu => k5 p1 p8 hu)
    let p10 := fun hu => k101 p9 hu
    let p11 := of_not_ne (fun hu => k43 hu p0 p10)
    let p12 := fun hu => k168 hu p11
    let p13 := fun hu => k85 a2 hu
    let p14 := fun hu => k402 hu p12 p7 a1 p13 a3
    let p15 := of_not_ne (fun hu => k19 p14 hu p6)
    let p16 := fun hu => k177 p15 hu
    let p17 := fun hu => k246 hu a1
    let p18 := of_not_ne (fun hu => k34 hu p16 p17)
    let p19 := fun hu => k128 hu p18
    let p20 := fun hu => k182 hu p18
    let p21 := of_not_ne (fun hu => k21 p20 hu a3)
    let p22 := fun hu => k294 a1 hu
    let p23 := of_not_ne (fun hu => k399 p21 hu p22)
    let p24 := fun hu => k297 p23 hu
    let p25 := of_not_ne (fun hu => k69 p24 hu p13)
    let p26 := fun hu => k305 p25 hu
    let p27 := fun hu => k295 p23 hu
    let p28 := fun hu => k315 hu
    let p29 := of_not_ne (fun hu => k63 p27 p28 hu)
    let p30 := fun hu => k301 p29 hu
    let p31 := of_not_ne (fun hu => k71 hu p26 p30)
    let p32 := fun hu => k97 hu p31
    let p33 := fun hu => k360 hu p32 p30
    let p34 := of_not_ne (fun hu => k17 p12 hu p33)
    let p35 := fun hu => k171 p34 hu
    let p36 := fun hu => k87 hu p34
    let p37 := of_not_ne (fun hu => k3 p32 p36 hu)
    let p38 := fun hu => k91 p37 hu
    let p39 := fun hu => k368 hu p19 p35 p38
    let p40 := fun hu => k268 hu a1
    let p41 := of_not_ne (fun hu => k45 hu p39 p40)
    let p42 := fun hu => k218 hu p41
    let p43 := of_not_ne (fun hu => k28 p42 hu p38)
    let p44 := fun hu => k287 hu p25
    let p45 := fun hu => k96 p37 hu
    let p46 := of_not_ne (fun hu => k53 hu p44 p45)
    let p47 := fun hu => k289 p46 hu
    let p48 := fun hu => k396 hu
    let p49 := of_not_ne (fun hu => k72 p47 hu p48)
    k225 p43 p49
  have k404 : c 34 = 1 → c 10 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k171 hu a0
    let p1 := of_not_ne (fun hu => k17 hu p0 a1)
    let p2 := fun hu => k168 p1 hu
    let p3 := fun hu => k313 hu
    let p4 := fun hu => k308 hu
    let p5 := fun hu => k284 a0 hu
    let p6 := of_not_ne (fun hu => k64 p4 p5 hu)
    let p7 := fun hu => k263 hu p6
    k43 p2 p3 p7
  have k405 : c 10 = 0 → c 34 ≠ 1 → c 5 ≠ 0 → c 2 ≠ 1 → c 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k168 a0 hu
    let p1 := fun hu => k313 hu
    let p2 := of_not_ne (fun hu => k43 p0 p1 hu)
    let p3 := fun hu => k101 hu p2
    let p4 := of_not_ne (fun hu => k5 hu a3 p3)
    let p5 := fun hu => k170 a0 hu
    let p6 := of_not_ne (fun hu => k51 p5 a1 hu)
    let p7 := fun hu => k223 hu p6
    let p8 := fun hu => k368 hu a2 a1 p7
    let p9 := of_not_ne (fun hu => k45 hu p8 a4)
    k102 p4 p9
  have k406 : c 11 = 1 → c 36 = 2 → c 0 = 2 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k177 a0 hu
    let p1 := fun hu => k246 hu a1
    let p2 := of_not_ne (fun hu => k34 hu p0 p1)
    let p3 := fun hu => k128 hu p2
    let p4 := fun hu => k182 hu p2
    let p5 := of_not_ne (fun hu => k21 p4 hu a3)
    let p6 := fun hu => k294 a1 hu
    let p7 := of_not_ne (fun hu => k399 p5 hu p6)
    let p8 := fun hu => k297 p7 hu
    let p9 := fun hu => k85 a2 hu
    let p10 := of_not_ne (fun hu => k69 p8 hu p9)
    let p11 := fun hu => k305 p10 hu
    let p12 := fun hu => k295 p7 hu
    let p13 := fun hu => k315 hu
    let p14 := of_not_ne (fun hu => k63 p12 p13 hu)
    let p15 := fun hu => k301 p14 hu
    let p16 := of_not_ne (fun hu => k71 hu p11 p15)
    let p17 := fun hu => k97 hu p16
    let p18 := fun hu => k360 hu p17 p15
    let p19 := fun hu => k404 hu p18
    let p20 := fun hu => k180 a0 hu
    let p21 := fun hu => k400 p20 hu a1 a2 a3
    let p22 := fun hu => k268 hu a1
    let p23 := fun hu => k405 hu p19 p3 p21 p22
    let p24 := of_not_ne (fun hu => k17 p23 hu p18)
    let p25 := fun hu => k87 hu p24
    let p26 := of_not_ne (fun hu => k3 p17 p25 hu)
    let p27 := fun hu => k91 p26 hu
    let p28 := fun hu => k368 hu p3 p19 p27
    let p29 := of_not_ne (fun hu => k45 hu p28 p22)
    let p30 := fun hu => k218 hu p29
    let p31 := of_not_ne (fun hu => k28 p30 hu p27)
    let p32 := fun hu => k287 hu p10
    let p33 := fun hu => k96 p26 hu
    let p34 := of_not_ne (fun hu => k53 hu p32 p33)
    let p35 := fun hu => k289 p34 hu
    let p36 := fun hu => k396 hu
    let p37 := of_not_ne (fun hu => k72 p35 hu p36)
    k225 p31 p37
  have k407 : c 25 = 1 → c 11 ≠ 1 → c 31 ≠ 0 → c 32 ≠ 2 → c 0 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k313 hu
    let p1 := fun hu => k308 hu
    let p2 := fun hu => k254 a0 hu
    let p3 := of_not_ne (fun hu => k64 p1 p2 hu)
    let p4 := fun hu => k263 hu p3
    let p5 := of_not_ne (fun hu => k43 hu p0 p4)
    let p6 := fun hu => k100 hu p5
    let p7 := fun hu => k78 a4 hu
    let p8 := of_not_ne (fun hu => k401 a0 hu p7)
    let p9 := fun hu => k213 p8 hu
    let p10 := of_not_ne (fun hu => k320 a4 p9 a1 hu)
    let p11 := fun hu => k162 p10 hu
    let p12 := fun hu => k215 p8 hu
    let p13 := of_not_ne (fun hu => k32 p11 hu p12)
    let p14 := fun hu => k233 p13 hu
    let p15 := of_not_ne (fun hu => k47 a2 p14 hu)
    let p16 := fun hu => k107 hu p15
    let p17 := of_not_ne (fun hu => k5 p6 hu p16)
    let p18 := fun hu => k340 hu a2 p16
    let p19 := of_not_ne (fun hu => k48 p18 hu a3)
    k109 p17 p19
  have k408 : c 46 ≠ 0 → c 47 ≠ 2 → c 38 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k69 a0 hu a3)
    let p1 := fun hu => k298 hu p0
    let p2 := fun hu => k363 hu a0 a1
    k59 a2 p1 p2
  have k409 : c 36 = 2 → c 0 = 2 → c 12 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k406 hu a0 a1 a2
    let p1 := fun hu => k78 a1 hu
    let p2 := of_not_ne (fun hu => k19 hu p0 p1)
    let p3 := fun hu => k403 hu a0 a1 a2
    let p4 := fun hu => k273 hu a0
    let p5 := fun hu => k407 hu p0 p3 p4 a1
    let p6 := fun hu => k85 a1 hu
    let p7 := of_not_ne (fun hu => k402 p2 hu p5 a0 p6 a2)
    let p8 := fun hu => k86 hu p7
    let p9 := fun hu => k154 hu p7
    let p10 := fun hu => k310 hu
    let p11 := of_not_ne (fun hu => k14 p9 p10 hu)
    let p12 := fun hu => k158 p11 hu
    let p13 := fun hu => k176 p2 hu
    let p14 := fun hu => k246 hu a0
    let p15 := of_not_ne (fun hu => k34 p13 hu p14)
    let p16 := fun hu => k183 hu p15
    let p17 := of_not_ne (fun hu => k21 hu p16 a2)
    let p18 := fun hu => k191 p17 hu
    let p19 := of_not_ne (fun hu => k408 hu p12 p18 p6)
    let p20 := fun hu => k304 p19 hu
    let p21 := of_not_ne (fun hu => k71 p20 hu p12)
    let p22 := fun hu => k98 hu p21
    let p23 := of_not_ne (fun hu => k3 p8 p22 hu)
    let p24 := fun hu => k286 hu p19
    let p25 := fun hu => k400 p5 hu a0 a1 a2
    let p26 := fun hu => k168 p7 hu
    let p27 := fun hu => k313 hu
    let p28 := of_not_ne (fun hu => k43 p26 p27 hu)
    let p29 := fun hu => k101 hu p28
    let p30 := of_not_ne (fun hu => k5 hu p25 p29)
    let p31 := fun hu => k111 p30 hu
    let p32 := fun hu => k396 hu
    let p33 := of_not_ne (fun hu => k72 p31 hu p32)
    let p34 := fun hu => k290 hu p33
    let p35 := of_not_ne (fun hu => k53 p24 p34 hu)
    k96 p23 p35
  have k410 : c 2 = 0 → c 5 ≠ 2 → c 34 ≠ 1 → c 1 ≠ 1 → c 35 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k111 a0 hu
    let p1 := fun hu => k396 hu
    let p2 := of_not_ne (fun hu => k72 p0 hu p1)
    let p3 := fun hu => k290 hu p2
    let p4 := of_not_ne (fun hu => k53 a4 p3 hu)
    let p5 := fun hu => k96 hu p4
    let p6 := of_not_ne (fun hu => k3 hu a3 p5)
    let p7 := fun hu => k89 p6 hu
    let p8 := fun hu => k225 hu p2
    let p9 := of_not_ne (fun hu => k28 p7 p8 hu)
    let p10 := fun hu => k223 p9 hu
    let p11 := of_not_ne (fun hu => k51 hu a2 p10)
    let p12 := fun hu => k137 hu p11
    let p13 := fun hu => k102 a0 hu
    let p14 := fun hu => k220 p9 hu
    let p15 := of_not_ne (fun hu => k45 p13 hu p14)
    let p16 := fun hu => k135 hu p15
    k10 p12 p16 a1
  have k411 : c 32 ≠ 1 → c 32 ≠ 2 → c 43 ≠ 0 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k48 hu a0 a1)
    let p1 := fun hu => k276 p0 hu
    let p2 := fun hu => k316 hu
    let p3 := fun hu => k317 hu a3 a0 a2
    k68 p1 p2 p3
  have k412 : c 16 = 0 → c 1 ≠ 1 → c 35 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k224 a0 hu
    let p1 := fun hu => k396 hu
    let p2 := of_not_ne (fun hu => k72 p0 hu p1)
    let p3 := fun hu => k290 hu p2
    let p4 := fun hu => k89 hu a0
    let p5 := of_not_ne (fun hu => k3 p4 a1 hu)
    let p6 := fun hu => k96 p5 hu
    k53 a2 p3 p6
  have k413 : c 16 = 1 → c 2 ≠ 1 → c 43 ≠ 0 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k219 a0 hu
    let p1 := fun hu => k225 a0 hu
    let p2 := fun hu => k394 a3 hu
    let p3 := of_not_ne (fun hu => k72 hu p1 p2)
    let p4 := fun hu => k111 hu p3
    let p5 := of_not_ne (fun hu => k5 p4 a1 hu)
    let p6 := fun hu => k104 p5 hu
    let p7 := of_not_ne (fun hu => k45 hu p0 p6)
    let p8 := fun hu => k266 p7 hu
    let p9 := fun hu => k110 p5 hu
    let p10 := of_not_ne (fun hu => k411 hu p9 a2 a3)
    let p11 := fun hu => k272 p10 hu
    k55 p8 p11 a3
  have k414 : c 5 = 2 → c 25 ≠ 1 → c 21 ≠ 0 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k133 a0 hu
    let p1 := of_not_ne (fun hu => k40 hu a1 p0)
    let p2 := fun hu => k179 hu p1
    let p3 := fun hu => k130 a0 hu
    let p4 := of_not_ne (fun hu => k34 a2 hu p3)
    let p5 := fun hu => k177 hu p4
    k19 p2 p5 a3
  have k415 : c 2 ≠ 1 → c 2 ≠ 0 → c 5 ≠ 2 → c 34 ≠ 1 → c 43 ≠ 0 → c 16 ≠ 0 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k413 hu a0 a4 a6
    let p1 := of_not_ne (fun hu => k28 a5 p0 hu)
    let p2 := fun hu => k223 p1 hu
    let p3 := of_not_ne (fun hu => k51 hu a3 p2)
    let p4 := fun hu => k137 hu p3
    let p5 := of_not_ne (fun hu => k10 p4 hu a2)
    let p6 := of_not_ne (fun hu => k5 a1 a0 hu)
    let p7 := fun hu => k110 p6 hu
    let p8 := of_not_ne (fun hu => k411 hu p7 a4 a6)
    let p9 := fun hu => k272 p8 hu
    let p10 := of_not_ne (fun hu => k55 hu p9 a6)
    let p11 := fun hu => k266 hu p10
    let p12 := fun hu => k104 p6 hu
    let p13 := of_not_ne (fun hu => k45 p11 hu p12)
    k135 p5 p13
  have k416 : c 25 ≠ 1 → c 34 ≠ 1 → c 12 = 0 → c 1 ≠ 1 → c 35 ≠ 0 → c 36 ≠ 2 → c 11 ≠ 2 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k182 a2 hu
    let p1 := fun hu => k414 hu a0 p0 a6
    let p2 := fun hu => k410 hu p1 a1 a3 a4
    let p3 := fun hu => k194 a2 hu
    let p4 := fun hu => k412 hu a3 a4
    let p5 := of_not_ne (fun hu => k415 hu p2 p1 a1 p3 p4 a5)
    let p6 := fun hu => k112 p5 hu
    let p7 := fun hu => k191 a2 hu
    let p8 := fun hu => k385 p7 hu
    let p9 := of_not_ne (fun hu => k72 hu p6 p8)
    let p10 := fun hu => k235 hu p9
    let p11 := fun hu => k314 hu
    let p12 := fun hu => k109 p5 hu
    let p13 := of_not_ne (fun hu => k411 p12 hu p3 a5)
    let p14 := fun hu => k275 p13 hu
    let p15 := of_not_ne (fun hu => k62 hu p11 p14)
    let p16 := fun hu => k269 hu p15
    let p17 := fun hu => k106 p5 hu
    let p18 := of_not_ne (fun hu => k47 p16 p17 hu)
    let p19 := fun hu => k234 hu p18
    let p20 := of_not_ne (fun hu => k32 p10 hu p19)
    let p21 := fun hu => k163 hu p20
    let p22 := of_not_ne (fun hu => k15 hu p21 a7)
    let p23 := fun hu => k159 p22 hu
    let p24 := fun hu => k361 hu a0 a6
    let p25 := of_not_ne (fun hu => k370 p20 hu p16)
    let p26 := fun hu => k213 p25 hu
    k31 p23 p24 p26
  have k417 : c 34 ≠ 1 → c 12 = 0 → c 1 ≠ 1 → c 35 ≠ 0 → c 36 ≠ 2 → c 11 ≠ 2 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k308 hu
    let p1 := of_not_ne (fun hu => k416 hu a0 a1 a2 a3 a4 a5 a6)
    let p2 := fun hu => k254 p1 hu
    let p3 := of_not_ne (fun hu => k64 p0 p2 hu)
    let p4 := fun hu => k285 hu p3
    let p5 := of_not_ne (fun hu => k51 hu a0 p4)
    let p6 := fun hu => k137 hu p5
    let p7 := fun hu => k312 hu
    let p8 := of_not_ne (fun hu => k401 p1 hu a5)
    let p9 := fun hu => k217 p8 hu
    let p10 := of_not_ne (fun hu => k38 hu p7 p9)
    let p11 := fun hu => k92 hu p10
    let p12 := of_not_ne (fun hu => k3 p11 a2 hu)
    let p13 := fun hu => k91 p12 hu
    let p14 := fun hu => k368 hu p6 a0 p13
    let p15 := fun hu => k132 hu p1
    let p16 := of_not_ne (fun hu => k10 p6 p15 hu)
    let p17 := fun hu => k136 p16 hu
    let p18 := of_not_ne (fun hu => k45 hu p14 p17)
    let p19 := fun hu => k266 p18 hu
    let p20 := fun hu => k182 a1 hu
    let p21 := fun hu => k130 p16 hu
    let p22 := of_not_ne (fun hu => k34 p20 hu p21)
    let p23 := fun hu => k245 p22 hu
    k55 p19 p23 a4
  have k418 : c 12 = 0 → c 46 = 0 → c 47 ≠ 2 → c 36 ≠ 2 → c 11 ≠ 2 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k304 a1 hu
    let p1 := of_not_ne (fun hu => k71 p0 hu a2)
    let p2 := fun hu => k98 hu p1
    let p3 := fun hu => k286 hu a1
    let p4 := of_not_ne (fun hu => k417 hu a0 p2 p3 a3 a4 a5)
    let p5 := fun hu => k138 hu p4
    let p6 := of_not_ne (fun hu => k404 p4 hu)
    let p7 := of_not_ne (fun hu => k360 p6 hu a2)
    let p8 := fun hu => k92 p7 hu
    let p9 := fun hu => k312 hu
    let p10 := of_not_ne (fun hu => k38 p8 p9 hu)
    let p11 := fun hu => k217 hu p10
    let p12 := fun hu => k401 hu p11 a4
    let p13 := fun hu => k182 a0 hu
    let p14 := fun hu => k414 hu p12 p13 a4
    let p15 := of_not_ne (fun hu => k10 hu p5 p14)
    let p16 := fun hu => k308 hu
    let p17 := fun hu => k284 p4 hu
    let p18 := of_not_ne (fun hu => k64 p16 p17 hu)
    let p19 := fun hu => k255 hu p18
    let p20 := of_not_ne (fun hu => k40 hu p12 p19)
    k131 p15 p20
  have k419 : c 34 = 1 → c 25 ≠ 1 → c 5 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k138 hu a0
    let p1 := of_not_ne (fun hu => k10 hu p0 a2)
    let p2 := fun hu => k131 p1 hu
    let p3 := fun hu => k308 hu
    let p4 := fun hu => k284 a0 hu
    let p5 := of_not_ne (fun hu => k64 p3 p4 hu)
    let p6 := fun hu => k255 hu p5
    k40 p2 a1 p6
  have k420 : c 43 ≠ 0 → c 15 ≠ 2 → c 2 ≠ 0 → c 16 ≠ 0 → c 34 ≠ 1 → c 5 ≠ 2 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k415 hu a2 a5 a4 a0 a3 a6)
    let p1 := fun hu => k112 p0 hu
    let p2 := fun hu => k394 a6 hu
    let p3 := of_not_ne (fun hu => k72 hu p1 p2)
    let p4 := fun hu => k235 hu p3
    let p5 := fun hu => k314 hu
    let p6 := fun hu => k109 p0 hu
    let p7 := of_not_ne (fun hu => k411 p6 hu a0 a6)
    let p8 := fun hu => k275 p7 hu
    let p9 := of_not_ne (fun hu => k62 hu p5 p8)
    let p10 := fun hu => k269 hu p9
    let p11 := fun hu => k370 hu a1 p10
    let p12 := of_not_ne (fun hu => k32 p4 p11 hu)
    let p13 := fun hu => k106 p0 hu
    let p14 := of_not_ne (fun hu => k47 p10 p13 hu)
    k234 p12 p14
  have k421 : c 38 = 0 → c 1 ≠ 1 → c 35 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k297 a0 hu
    let p1 := of_not_ne (fun hu => k69 p0 hu a3)
    let p2 := fun hu => k305 p1 hu
    let p3 := fun hu => k295 a0 hu
    let p4 := fun hu => k315 hu
    let p5 := of_not_ne (fun hu => k63 p3 p4 hu)
    let p6 := fun hu => k301 p5 hu
    let p7 := of_not_ne (fun hu => k71 hu p2 p6)
    let p8 := fun hu => k97 hu p7
    let p9 := fun hu => k287 hu p1
    let p10 := of_not_ne (fun hu => k53 a2 p9 hu)
    let p11 := fun hu => k96 hu p10
    k3 p8 a1 p11
  have k422 : c 1 ≠ 1 → c 35 ≠ 0 → c 25 ≠ 1 → c 5 ≠ 2 → c 0 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k78 a4 hu
    let p1 := fun hu => k361 hu a2 p0
    let p2 := fun hu => k419 hu a2 a3
    let p3 := fun hu => k81 a4 hu
    let p4 := fun hu => k393 p3 hu
    let p5 := fun hu => k409 hu a4 p4
    let p6 := fun hu => k75 a4 hu
    let p7 := fun hu => k417 p2 hu a0 a1 p5 p0 p6
    let p8 := of_not_ne (fun hu => k21 p7 hu p4)
    let p9 := fun hu => k85 a4 hu
    let p10 := fun hu => k421 hu a0 a1 p9
    let p11 := of_not_ne (fun hu => k399 p8 p10 hu)
    let p12 := fun hu => k66 hu p11
    let p13 := fun hu => k410 hu a3 p2 a0 a1
    let p14 := fun hu => k412 hu a0 a1
    let p15 := of_not_ne (fun hu => k420 p12 hu p13 p14 p2 a3 p5)
    let p16 := fun hu => k213 p15 hu
    let p17 := of_not_ne (fun hu => k31 hu p1 p16)
    let p18 := fun hu => k159 hu p17
    let p19 := of_not_ne (fun hu => k15 p18 hu p6)
    let p20 := of_not_ne (fun hu => k415 hu p13 a3 p2 p12 p14 p5)
    let p21 := fun hu => k112 p20 hu
    let p22 := fun hu => k396 hu
    let p23 := of_not_ne (fun hu => k72 hu p21 p22)
    let p24 := fun hu => k235 hu p23
    let p25 := fun hu => k215 p15 hu
    let p26 := of_not_ne (fun hu => k32 p24 hu p25)
    k163 p19 p26
  have k423 : c 10 = 2 → c 43 ≠ 0 → c 25 ≠ 1 → c 5 ≠ 2 → c 0 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k78 a4 hu
    let p1 := fun hu => k361 hu a2 p0
    let p2 := fun hu => k313 hu
    let p3 := fun hu => k169 a0 hu
    let p4 := of_not_ne (fun hu => k43 hu p2 p3)
    let p5 := fun hu => k100 hu p4
    let p6 := fun hu => k419 hu a2 a3
    let p7 := fun hu => k172 a0 hu
    let p8 := of_not_ne (fun hu => k51 hu p6 p7)
    let p9 := fun hu => k221 hu p8
    let p10 := fun hu => k81 a4 hu
    let p11 := fun hu => k393 p10 hu
    let p12 := fun hu => k409 hu a4 p11
    let p13 := of_not_ne (fun hu => k420 a1 hu p5 p9 p6 a3 p12)
    let p14 := fun hu => k213 p13 hu
    let p15 := of_not_ne (fun hu => k31 hu p1 p14)
    let p16 := fun hu => k159 hu p15
    let p17 := fun hu => k75 a4 hu
    let p18 := of_not_ne (fun hu => k15 p16 hu p17)
    let p19 := of_not_ne (fun hu => k415 hu p5 a3 p6 a1 p9 p12)
    let p20 := fun hu => k112 p19 hu
    let p21 := fun hu => k396 hu
    let p22 := of_not_ne (fun hu => k72 hu p20 p21)
    let p23 := fun hu => k235 hu p22
    let p24 := fun hu => k215 p13 hu
    let p25 := of_not_ne (fun hu => k32 p23 hu p24)
    k163 p18 p25
  have k424 : c 43 ≠ 0 → c 1 = 1 → c 25 ≠ 1 → c 5 ≠ 2 → c 0 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k87 a1 hu
    let p1 := fun hu => k423 hu a0 a2 a3 a4
    let p2 := of_not_ne (fun hu => k17 hu p0 p1)
    let p3 := fun hu => k154 hu p2
    let p4 := fun hu => k310 hu
    let p5 := of_not_ne (fun hu => k14 p3 p4 hu)
    let p6 := fun hu => k158 p5 hu
    let p7 := fun hu => k81 a4 hu
    let p8 := fun hu => k393 p7 hu
    let p9 := fun hu => k362 hu a0 p8
    let p10 := fun hu => k85 a4 hu
    let p11 := of_not_ne (fun hu => k408 hu p6 p9 p10)
    let p12 := fun hu => k98 a1 hu
    let p13 := of_not_ne (fun hu => k71 hu p12 p6)
    k304 p11 p13
  have k425 : c 1 = 1 → c 25 ≠ 1 → c 5 ≠ 2 → c 0 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k90 a0 hu
    let p1 := fun hu => k87 a0 hu
    let p2 := fun hu => k4 hu a0
    let p3 := of_not_ne (fun hu => k424 hu a0 a1 a2 a3)
    let p4 := fun hu => k194 hu p3
    let p5 := fun hu => k81 a3 hu
    let p6 := fun hu => k393 p5 hu
    let p7 := of_not_ne (fun hu => k21 p4 hu p6)
    let p8 := fun hu => k66 p3 hu
    let p9 := of_not_ne (fun hu => k399 p7 hu p8)
    let p10 := fun hu => k295 p9 hu
    let p11 := fun hu => k315 hu
    let p12 := of_not_ne (fun hu => k63 p10 p11 hu)
    let p13 := fun hu => k301 p12 hu
    let p14 := fun hu => k360 hu p2 p13
    let p15 := of_not_ne (fun hu => k17 hu p1 p14)
    let p16 := fun hu => k170 p15 hu
    let p17 := fun hu => k419 hu a1 a2
    let p18 := of_not_ne (fun hu => k51 p16 p17 hu)
    let p19 := fun hu => k223 hu p18
    let p20 := of_not_ne (fun hu => k28 hu p0 p19)
    let p21 := fun hu => k224 p20 hu
    let p22 := fun hu => k292 hu p3
    let p23 := fun hu => k409 hu a3 p6
    let p24 := of_not_ne (fun hu => k389 p22 hu p23 p8)
    let p25 := fun hu => k108 hu p24
    let p26 := fun hu => k168 p15 hu
    let p27 := fun hu => k313 hu
    let p28 := of_not_ne (fun hu => k43 p26 p27 hu)
    let p29 := fun hu => k101 hu p28
    let p30 := of_not_ne (fun hu => k5 p25 hu p29)
    let p31 := fun hu => k112 p30 hu
    let p32 := fun hu => k396 hu
    k72 p21 p31 p32
  have k426 : c 25 ≠ 1 → c 5 ≠ 2 → c 0 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k425 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => k422 p0 hu a0 a1 a2)
    let p2 := fun hu => k286 p1 hu
    let p3 := fun hu => k94 hu p1
    let p4 := of_not_ne (fun hu => k3 p3 p0 hu)
    let p5 := fun hu => k99 p4 hu
    let p6 := fun hu => k85 a2 hu
    let p7 := of_not_ne (fun hu => k408 p2 p5 hu p6)
    let p8 := fun hu => k81 a2 hu
    let p9 := fun hu => k393 p8 hu
    let p10 := of_not_ne (fun hu => k362 p7 hu p9)
    let p11 := fun hu => k292 hu p10
    let p12 := fun hu => k409 hu a2 p9
    let p13 := fun hu => k66 p10 hu
    let p14 := of_not_ne (fun hu => k389 p11 hu p12 p13)
    let p15 := fun hu => k108 hu p14
    let p16 := fun hu => k289 p1 hu
    let p17 := fun hu => k396 hu
    let p18 := of_not_ne (fun hu => k72 p16 hu p17)
    let p19 := fun hu => k112 hu p18
    let p20 := of_not_ne (fun hu => k5 p15 p19 hu)
    let p21 := fun hu => k225 hu p18
    let p22 := fun hu => k91 p4 hu
    let p23 := of_not_ne (fun hu => k28 hu p21 p22)
    let p24 := fun hu => k218 p23 hu
    let p25 := of_not_ne (fun hu => k55 p11 hu p12)
    let p26 := fun hu => k267 hu p25
    let p27 := of_not_ne (fun hu => k45 p24 p26 hu)
    k104 p20 p27
  have k427 : c 5 ≠ 2 → c 0 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k426 hu a0 a1)
    let p1 := fun hu => k78 a1 hu
    let p2 := of_not_ne (fun hu => k401 p0 hu p1)
    let p3 := fun hu => k213 p2 hu
    let p4 := fun hu => k180 hu p0
    let p5 := of_not_ne (fun hu => k320 a1 p3 p4 hu)
    let p6 := fun hu => k162 p5 hu
    let p7 := fun hu => k215 p2 hu
    let p8 := of_not_ne (fun hu => k32 p6 hu p7)
    let p9 := fun hu => k236 p8 hu
    let p10 := fun hu => k396 hu
    let p11 := of_not_ne (fun hu => k72 hu p9 p10)
    let p12 := fun hu => k224 hu p11
    let p13 := fun hu => k132 hu p0
    let p14 := of_not_ne (fun hu => k10 hu p13 a0)
    let p15 := fun hu => k137 p14 hu
    let p16 := fun hu => k308 hu
    let p17 := fun hu => k254 p0 hu
    let p18 := of_not_ne (fun hu => k64 p16 p17 hu)
    let p19 := fun hu => k285 hu p18
    let p20 := of_not_ne (fun hu => k51 p15 hu p19)
    let p21 := fun hu => k222 hu p20
    let p22 := of_not_ne (fun hu => k28 p12 p21 hu)
    let p23 := fun hu => k134 p14 hu
    let p24 := fun hu => k313 hu
    let p25 := fun hu => k263 hu p18
    let p26 := of_not_ne (fun hu => k43 hu p24 p25)
    let p27 := fun hu => k100 hu p26
    let p28 := fun hu => k311 hu
    let p29 := fun hu => k210 p2 hu
    let p30 := of_not_ne (fun hu => k30 hu p28 p29)
    let p31 := fun hu => k228 p30 hu
    let p32 := of_not_ne (fun hu => k407 p0 p4 p31 hu a1)
    let p33 := fun hu => k110 hu p32
    let p34 := of_not_ne (fun hu => k5 p27 hu p33)
    let p35 := fun hu => k103 p34 hu
    let p36 := of_not_ne (fun hu => k45 p23 p35 hu)
    k220 p22 p36
  have k428 : c 25 = 1 → c 0 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k313 hu
    let p1 := fun hu => k308 hu
    let p2 := fun hu => k254 a0 hu
    let p3 := of_not_ne (fun hu => k64 p1 p2 hu)
    let p4 := fun hu => k263 hu p3
    let p5 := of_not_ne (fun hu => k43 hu p0 p4)
    let p6 := fun hu => k100 hu p5
    let p7 := fun hu => k180 hu a0
    let p8 := fun hu => k311 hu
    let p9 := fun hu => k78 a1 hu
    let p10 := of_not_ne (fun hu => k401 a0 hu p9)
    let p11 := fun hu => k210 p10 hu
    let p12 := of_not_ne (fun hu => k30 hu p8 p11)
    let p13 := fun hu => k228 p12 hu
    let p14 := of_not_ne (fun hu => k407 a0 p7 p13 hu a1)
    let p15 := fun hu => k110 hu p14
    let p16 := of_not_ne (fun hu => k5 p6 hu p15)
    let p17 := of_not_ne (fun hu => k19 hu p7 p9)
    let p18 := fun hu => k176 p17 hu
    let p19 := of_not_ne (fun hu => k427 hu a1)
    let p20 := fun hu => k130 p19 hu
    let p21 := of_not_ne (fun hu => k34 p18 hu p20)
    let p22 := fun hu => k245 p21 hu
    let p23 := fun hu => k81 a1 hu
    let p24 := fun hu => k393 p23 hu
    let p25 := fun hu => k409 hu a1 p24
    let p26 := of_not_ne (fun hu => k55 hu p22 p25)
    let p27 := fun hu => k11 hu p19
    let p28 := of_not_ne (fun hu => k339 p26 p27 p20 hu)
    k103 p16 p28
  have k429 : c 15 = 2 → c 19 ≠ 0 → c 0 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k215 a0 hu
    let p1 := of_not_ne (fun hu => k32 a1 hu p0)
    let p2 := fun hu => k163 hu p1
    let p3 := fun hu => k75 a2 hu
    let p4 := of_not_ne (fun hu => k15 hu p2 p3)
    let p5 := fun hu => k428 hu a2
    let p6 := fun hu => k78 a2 hu
    let p7 := fun hu => k361 hu p5 p6
    let p8 := fun hu => k213 a0 hu
    let p9 := of_not_ne (fun hu => k31 hu p7 p8)
    k159 p4 p9
  have k430 : c 38 = 0 → c 10 ≠ 0 → c 35 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k421 a0 hu a2 a3)
    let p1 := fun hu => k87 p0 hu
    let p2 := fun hu => k4 hu p0
    let p3 := fun hu => k295 a0 hu
    let p4 := fun hu => k315 hu
    let p5 := of_not_ne (fun hu => k63 p3 p4 hu)
    let p6 := fun hu => k301 p5 hu
    let p7 := fun hu => k360 hu p2 p6
    k17 a1 p1 p7
  have k431 : c 31 ≠ 0 → c 15 ≠ 2 → c 19 ≠ 0 → c 31 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k370 hu a1 a0
    let p1 := of_not_ne (fun hu => k47 a0 a3 hu)
    let p2 := fun hu => k234 hu p1
    k32 a2 p0 p2
  have k432 : c 10 = 0 → c 34 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k170 a0 hu
    let p1 := fun hu => k18 a0 hu
    let p2 := fun hu => k404 hu p1
    k51 p0 p2 a1
  have k433 : c 32 = 2 → c 0 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k314 hu
    let p1 := fun hu => k275 a0 hu
    let p2 := of_not_ne (fun hu => k62 hu p0 p1)
    let p3 := fun hu => k269 hu p2
    let p4 := of_not_ne (fun hu => k427 hu a1)
    let p5 := fun hu => k428 hu a1
    let p6 := fun hu => k78 a1 hu
    let p7 := of_not_ne (fun hu => k414 p4 p5 hu p6)
    let p8 := fun hu => k244 p7 hu
    let p9 := fun hu => k273 a0 hu
    let p10 := of_not_ne (fun hu => k55 p8 hu p9)
    let p11 := fun hu => k267 hu p10
    let p12 := fun hu => k136 p4 hu
    let p13 := of_not_ne (fun hu => k45 hu p11 p12)
    let p14 := fun hu => k102 hu p13
    let p15 := fun hu => k110 hu a0
    let p16 := of_not_ne (fun hu => k5 p14 hu p15)
    let p17 := fun hu => k112 p16 hu
    let p18 := fun hu => k394 p9 hu
    let p19 := of_not_ne (fun hu => k72 hu p17 p18)
    let p20 := fun hu => k235 hu p19
    let p21 := fun hu => k429 hu p20 a1
    let p22 := fun hu => k106 p16 hu
    k431 p3 p21 p20 p22
  have k434 : c 0 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k427 hu a0)
    let p1 := fun hu => k428 hu a0
    let p2 := fun hu => k78 a0 hu
    let p3 := of_not_ne (fun hu => k414 p0 p1 hu p2)
    let p4 := fun hu => k182 hu p3
    let p5 := fun hu => k81 a0 hu
    let p6 := fun hu => k393 p5 hu
    let p7 := of_not_ne (fun hu => k21 p4 hu p6)
    let p8 := fun hu => k244 p3 hu
    let p9 := fun hu => k409 hu a0 p6
    let p10 := of_not_ne (fun hu => k55 p8 hu p9)
    let p11 := fun hu => k272 hu p10
    let p12 := fun hu => k433 hu a0
    let p13 := of_not_ne (fun hu => k411 p11 p12 hu p9)
    let p14 := fun hu => k66 p13 hu
    let p15 := of_not_ne (fun hu => k399 p7 hu p14)
    let p16 := fun hu => k139 p0 hu
    let p17 := fun hu => k432 hu p16
    let p18 := fun hu => k85 a0 hu
    let p19 := of_not_ne (fun hu => k430 p15 p17 hu p18)
    let p20 := fun hu => k94 hu p19
    let p21 := fun hu => k295 p15 hu
    let p22 := fun hu => k315 hu
    let p23 := of_not_ne (fun hu => k63 p21 p22 hu)
    let p24 := fun hu => k301 p23 hu
    let p25 := fun hu => k360 hu p20 p24
    let p26 := of_not_ne (fun hu => k17 p17 hu p25)
    let p27 := fun hu => k87 hu p26
    let p28 := fun hu => k267 hu p10
    let p29 := fun hu => k136 p0 hu
    let p30 := of_not_ne (fun hu => k45 hu p28 p29)
    let p31 := fun hu => k218 hu p30
    let p32 := fun hu => k289 p19 hu
    let p33 := fun hu => k396 hu
    let p34 := of_not_ne (fun hu => k72 p32 hu p33)
    let p35 := fun hu => k225 hu p34
    let p36 := of_not_ne (fun hu => k28 p31 p35 hu)
    let p37 := fun hu => k91 hu p36
    k3 p20 p27 p37
  have k435 : c 35 = 0 → c 1 ≠ 2 → c 38 ≠ 2 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k315 hu
    let p1 := fun hu => k94 hu a0
    let p2 := of_not_ne (fun hu => k3 p1 hu a1)
    let p3 := fun hu => k87 p2 hu
    let p4 := of_not_ne (fun hu => k17 a3 p3 hu)
    let p5 := of_not_ne (fun hu => k360 p4 p1 hu)
    let p6 := fun hu => k301 hu p5
    let p7 := of_not_ne (fun hu => k63 hu p0 p6)
    let p8 := fun hu => k295 hu p7
    let p9 := fun hu => k286 a0 hu
    let p10 := fun hu => k306 hu p5
    let p11 := of_not_ne (fun hu => k69 p9 hu p10)
    let p12 := fun hu => k298 hu p11
    k59 p8 p12 a2
  have k436 : c 18 = 1 → c 15 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k212 hu a0
    let p1 := of_not_ne (fun hu => k27 hu p0 a1)
    let p2 := fun hu => k216 p1 hu
    let p3 := fun hu => k312 hu
    let p4 := fun hu => k307 hu
    let p5 := fun hu => k230 a0 hu
    let p6 := of_not_ne (fun hu => k37 p4 p5 hu)
    let p7 := fun hu => k247 p6 hu
    k38 p2 p3 p7
  have k437 : c 0 ≠ 0 → c 9 ≠ 0 → c 11 ≠ 2 → c 18 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k434 hu
    let p1 := of_not_ne (fun hu => k2 a0 hu p0)
    let p2 := fun hu => k344 hu a2 a3 a0
    let p3 := of_not_ne (fun hu => k15 a1 hu p2)
    k74 p1 p3
  have k438 : c 43 ≠ 0 → c 43 ≠ 1 → c 32 ≠ 1 → c 38 ≠ 0 → c 36 ≠ 2 → c 12 ≠ 0 → c 35 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k310 hu
    let p1 := of_not_ne (fun hu => k65 a0 a1 hu)
    let p2 := fun hu => k196 hu p1
    let p3 := of_not_ne (fun hu => k21 a5 hu p2)
    let p4 := fun hu => k192 p3 hu
    let p5 := of_not_ne (fun hu => k59 a3 p4 hu)
    let p6 := fun hu => k286 a6 hu
    let p7 := of_not_ne (fun hu => k363 p5 p6 hu)
    let p8 := fun hu => k158 hu p7
    let p9 := of_not_ne (fun hu => k14 hu p0 p8)
    let p10 := fun hu => k154 p9 hu
    let p11 := fun hu => k94 hu a6
    let p12 := fun hu => k99 hu p7
    let p13 := of_not_ne (fun hu => k3 p11 hu p12)
    let p14 := fun hu => k87 p13 hu
    let p15 := fun hu => k289 a6 hu
    let p16 := fun hu => k385 a3 hu
    let p17 := of_not_ne (fun hu => k72 p15 hu p16)
    let p18 := fun hu => k112 hu p17
    let p19 := of_not_ne (fun hu => k411 a2 hu a0 a4)
    let p20 := fun hu => k110 hu p19
    let p21 := of_not_ne (fun hu => k5 hu p18 p20)
    let p22 := fun hu => k100 p21 hu
    let p23 := fun hu => k313 hu
    let p24 := of_not_ne (fun hu => k43 p22 p23 hu)
    let p25 := fun hu => k169 hu p24
    k17 p10 p14 p25
  have k439 : c 5 ≠ 0 → c 36 = 0 → c 38 = 0 → c 35 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k61 a2 hu
    let p1 := fun hu => k94 hu a3
    let p2 := fun hu => k295 a2 hu
    let p3 := fun hu => k315 hu
    let p4 := of_not_ne (fun hu => k63 p2 p3 hu)
    let p5 := fun hu => k301 p4 hu
    let p6 := fun hu => k360 hu p1 p5
    let p7 := fun hu => k404 hu p6
    let p8 := fun hu => k289 a3 hu
    let p9 := fun hu => k56 a1 hu
    let p10 := fun hu => k394 p9 hu
    let p11 := of_not_ne (fun hu => k72 p8 hu p10)
    let p12 := fun hu => k112 hu p11
    let p13 := fun hu => k292 a1 hu
    let p14 := of_not_ne (fun hu => k362 a2 p13 hu)
    let p15 := fun hu => k184 p14 hu
    let p16 := of_not_ne (fun hu => k339 a1 a0 p15 hu)
    let p17 := fun hu => k46 p16 hu
    let p18 := fun hu => k405 hu p7 a0 p12 p17
    let p19 := of_not_ne (fun hu => k435 a3 hu p0 p18)
    let p20 := of_not_ne (fun hu => k368 p16 a0 p7 hu)
    k91 p19 p20
  have k440 : c 36 = 0 → c 25 ≠ 1 → c 38 = 0 → c 35 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k165 hu a3
    let p1 := of_not_ne (fun hu => k439 hu a0 a2 a3)
    let p2 := fun hu => k131 p1 hu
    let p3 := of_not_ne (fun hu => k40 p2 a1 hu)
    let p4 := fun hu => k181 hu p3
    let p5 := fun hu => k361 hu a1 p4
    let p6 := of_not_ne (fun hu => k437 hu p0 p4 p5)
    let p7 := fun hu => k244 hu a0
    let p8 := fun hu => k292 a0 hu
    let p9 := of_not_ne (fun hu => k362 a2 p8 hu)
    let p10 := fun hu => k184 p9 hu
    let p11 := of_not_ne (fun hu => k34 p7 hu p10)
    let p12 := fun hu => k177 hu p11
    let p13 := of_not_ne (fun hu => k19 hu p12 p4)
    k76 p6 p13
  have k441 : c 5 = 0 → c 21 ≠ 2 → c 25 ≠ 1 → c 9 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k131 a0 hu
    let p1 := of_not_ne (fun hu => k40 p0 a2 hu)
    let p2 := fun hu => k181 hu p1
    let p3 := fun hu => k361 hu a2 p2
    let p4 := of_not_ne (fun hu => k437 hu a3 p2 p3)
    let p5 := fun hu => k128 a0 hu
    let p6 := of_not_ne (fun hu => k34 p5 hu a1)
    let p7 := fun hu => k177 hu p6
    let p8 := of_not_ne (fun hu => k19 hu p7 p2)
    k76 p4 p8
  have k442 : c 2 = 0 → c 38 = 0 → c 35 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k61 a1 hu
    let p1 := fun hu => k100 a0 hu
    let p2 := fun hu => k313 hu
    let p3 := of_not_ne (fun hu => k43 p1 p2 hu)
    let p4 := fun hu => k169 hu p3
    let p5 := fun hu => k404 hu p4
    let p6 := fun hu => k308 hu
    let p7 := fun hu => k263 p3 hu
    let p8 := of_not_ne (fun hu => k64 p6 hu p7)
    let p9 := fun hu => k254 hu p8
    let p10 := fun hu => k440 hu p9 a1 a2
    let p11 := fun hu => k108 a0 hu
    let p12 := fun hu => k141 hu a1
    let p13 := fun hu => k309 hu
    let p14 := of_not_ne (fun hu => k12 p12 p13 hu)
    let p15 := fun hu => k144 p14 hu
    let p16 := of_not_ne (fun hu => k389 p10 p11 hu p15)
    let p17 := fun hu => k246 hu p16
    let p18 := fun hu => k165 hu a2
    let p19 := fun hu => k441 hu p17 p9 p18
    let p20 := fun hu => k6 a0 hu
    let p21 := fun hu => k268 hu p16
    let p22 := fun hu => k405 hu p5 p19 p20 p21
    let p23 := of_not_ne (fun hu => k435 a2 hu p0 p22)
    let p24 := fun hu => k102 a0 hu
    let p25 := of_not_ne (fun hu => k45 p24 hu p21)
    let p26 := of_not_ne (fun hu => k368 p25 p19 p5 hu)
    k91 p23 p26
  have k443 : c 38 = 0 → c 35 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k289 a1 hu
    let p1 := fun hu => k396 hu
    let p2 := of_not_ne (fun hu => k72 p0 hu p1)
    let p3 := fun hu => k225 hu p2
    let p4 := fun hu => k61 a0 hu
    let p5 := fun hu => k313 hu
    let p6 := fun hu => k442 hu a0 a1
    let p7 := fun hu => k112 hu p2
    let p8 := of_not_ne (fun hu => k5 p6 p7 hu)
    let p9 := fun hu => k101 p8 hu
    let p10 := of_not_ne (fun hu => k43 hu p5 p9)
    let p11 := fun hu => k168 hu p10
    let p12 := of_not_ne (fun hu => k435 a1 hu p4 p11)
    let p13 := fun hu => k91 p12 hu
    let p14 := of_not_ne (fun hu => k28 hu p3 p13)
    let p15 := fun hu => k218 p14 hu
    let p16 := fun hu => k104 p8 hu
    let p17 := of_not_ne (fun hu => k45 p15 hu p16)
    let p18 := fun hu => k94 hu a1
    let p19 := fun hu => k295 a0 hu
    let p20 := fun hu => k315 hu
    let p21 := of_not_ne (fun hu => k63 p19 p20 hu)
    let p22 := fun hu => k301 p21 hu
    let p23 := fun hu => k360 hu p18 p22
    let p24 := fun hu => k404 hu p23
    let p25 := of_not_ne (fun hu => k368 p17 hu p24 p13)
    let p26 := fun hu => k308 hu
    let p27 := fun hu => k221 p14 hu
    let p28 := of_not_ne (fun hu => k51 p27 p24 hu)
    let p29 := fun hu => k285 p28 hu
    let p30 := of_not_ne (fun hu => k64 p26 hu p29)
    let p31 := fun hu => k254 hu p30
    let p32 := fun hu => k165 hu a1
    let p33 := of_not_ne (fun hu => k441 p25 hu p31 p32)
    let p34 := fun hu => k440 hu p31 a0 a1
    let p35 := fun hu => k267 p17 hu
    let p36 := of_not_ne (fun hu => k55 p34 p35 hu)
    k246 p33 p36
  have k444 : c 5 = 0 → c 36 = 2 → c 35 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k286 a2 hu
    let p1 := fun hu => k137 a0 hu
    let p2 := fun hu => k308 hu
    let p3 := fun hu => k246 hu a1
    let p4 := fun hu => k165 hu a2
    let p5 := of_not_ne (fun hu => k441 a0 p3 hu p4)
    let p6 := fun hu => k254 p5 hu
    let p7 := of_not_ne (fun hu => k64 p2 p6 hu)
    let p8 := fun hu => k285 hu p7
    let p9 := of_not_ne (fun hu => k51 p1 hu p8)
    let p10 := of_not_ne (fun hu => k404 p9 hu)
    let p11 := fun hu => k88 hu p10
    let p12 := fun hu => k432 hu p8
    let p13 := of_not_ne (fun hu => k435 a2 p11 hu p12)
    let p14 := fun hu => k299 p13 hu
    let p15 := of_not_ne (fun hu => k69 p0 hu p14)
    let p16 := fun hu => k84 hu p15
    let p17 := fun hu => k11 a0 hu
    let p18 := fun hu => k427 p17 hu
    let p19 := of_not_ne (fun hu => k2 hu p16 p18)
    let p20 := fun hu => k128 a0 hu
    let p21 := of_not_ne (fun hu => k34 p20 hu p3)
    let p22 := fun hu => k183 hu p21
    let p23 := fun hu => k193 hu p13
    let p24 := of_not_ne (fun hu => k21 hu p22 p23)
    let p25 := of_not_ne (fun hu => k330 p24 hu)
    k79 p19 p25
  have k445 : c 38 = 2 → c 12 ≠ 1 → c 46 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k299 a0 hu
    let p1 := of_not_ne (fun hu => k69 a2 hu p0)
    let p2 := fun hu => k84 hu p1
    let p3 := fun hu => k434 hu
    let p4 := of_not_ne (fun hu => k2 hu p2 p3)
    let p5 := fun hu => k193 hu a0
    let p6 := of_not_ne (fun hu => k21 hu a1 p5)
    let p7 := of_not_ne (fun hu => k330 p6 hu)
    k79 p4 p7
  have k446 : c 36 = 2 → c 35 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k289 a1 hu
    let p1 := fun hu => k396 hu
    let p2 := of_not_ne (fun hu => k72 p0 hu p1)
    let p3 := fun hu => k225 hu p2
    let p4 := fun hu => k443 hu a1
    let p5 := fun hu => k294 a0 hu
    let p6 := fun hu => k399 hu p4 p5
    let p7 := fun hu => k286 a1 hu
    let p8 := fun hu => k445 hu p6 p7
    let p9 := fun hu => k94 hu a1
    let p10 := of_not_ne (fun hu => k59 p4 hu p8)
    let p11 := fun hu => k298 p10 hu
    let p12 := of_not_ne (fun hu => k69 p7 p11 hu)
    let p13 := fun hu => k306 p12 hu
    let p14 := fun hu => k360 hu p9 p13
    let p15 := fun hu => k404 hu p14
    let p16 := fun hu => k444 hu a0 a1
    let p17 := fun hu => k112 hu p2
    let p18 := fun hu => k268 hu a0
    let p19 := fun hu => k405 hu p15 p16 p17 p18
    let p20 := of_not_ne (fun hu => k435 a1 hu p8 p19)
    let p21 := fun hu => k91 p20 hu
    let p22 := of_not_ne (fun hu => k28 hu p3 p21)
    let p23 := fun hu => k368 hu p16 p15 p21
    let p24 := of_not_ne (fun hu => k45 hu p23 p18)
    k218 p22 p24
  have k447 : c 16 ≠ 2 → c 5 ≠ 0 → c 43 ≠ 2 → c 38 = 1 → c 35 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k192 hu a3
    let p1 := fun hu => k289 a4 hu
    let p2 := fun hu => k60 hu a3
    let p3 := fun hu => k385 p2 hu
    let p4 := of_not_ne (fun hu => k72 p1 hu p3)
    let p5 := fun hu => k112 hu p4
    let p6 := fun hu => k225 hu p4
    let p7 := of_not_ne (fun hu => k28 hu p6 a0)
    let p8 := fun hu => k218 p7 hu
    let p9 := fun hu => k94 hu a4
    let p10 := fun hu => k286 a4 hu
    let p11 := fun hu => k298 a3 hu
    let p12 := of_not_ne (fun hu => k69 p10 p11 hu)
    let p13 := fun hu => k306 p12 hu
    let p14 := fun hu => k360 hu p9 p13
    let p15 := fun hu => k404 hu p14
    let p16 := fun hu => k368 hu a1 p15 a0
    let p17 := of_not_ne (fun hu => k45 p8 p16 hu)
    let p18 := fun hu => k104 hu p17
    let p19 := of_not_ne (fun hu => k5 hu p5 p18)
    let p20 := fun hu => k108 p19 hu
    let p21 := fun hu => k446 hu a4
    let p22 := of_not_ne (fun hu => k389 hu p20 p21 a2)
    let p23 := of_not_ne (fun hu => k339 p22 a1 hu p16)
    let p24 := fun hu => k184 hu p23
    let p25 := of_not_ne (fun hu => k21 hu p0 p24)
    let p26 := fun hu => k165 hu a4
    let p27 := fun hu => k178 hu p23
    let p28 := fun hu => k136 hu p17
    let p29 := of_not_ne (fun hu => k10 a1 hu p28)
    let p30 := fun hu => k132 p29 hu
    let p31 := fun hu => k361 hu p30 p27
    let p32 := of_not_ne (fun hu => k437 hu p26 p27 p31)
    let p33 := fun hu => k79 p32 hu
    k330 p25 p33
  have k448 : c 5 ≠ 0 → c 43 ≠ 2 → c 38 ≠ 2 → c 35 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k443 hu a3
    let p1 := of_not_ne (fun hu => k59 p0 hu a2)
    let p2 := of_not_ne (fun hu => k447 hu a0 a1 p1 a3)
    let p3 := fun hu => k91 hu p2
    let p4 := fun hu => k94 hu a3
    let p5 := fun hu => k286 a3 hu
    let p6 := fun hu => k298 p1 hu
    let p7 := of_not_ne (fun hu => k69 p5 p6 hu)
    let p8 := fun hu => k306 p7 hu
    let p9 := fun hu => k360 hu p4 p8
    let p10 := fun hu => k404 hu p9
    let p11 := fun hu => k289 a3 hu
    let p12 := fun hu => k396 hu
    let p13 := of_not_ne (fun hu => k72 p11 hu p12)
    let p14 := fun hu => k112 hu p13
    let p15 := fun hu => k220 p2 hu
    let p16 := fun hu => k405 hu p10 a0 p14 p15
    k435 a3 p3 a2 p16
  have k449 : c 5 = 0 → c 34 ≠ 1 → c 12 ≠ 1 → c 9 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k308 hu
    let p1 := fun hu => k137 a0 hu
    let p2 := of_not_ne (fun hu => k51 p1 a1 hu)
    let p3 := fun hu => k285 p2 hu
    let p4 := of_not_ne (fun hu => k64 p0 hu p3)
    let p5 := fun hu => k254 hu p4
    let p6 := of_not_ne (fun hu => k441 a0 hu p5 a3)
    let p7 := fun hu => k184 hu p6
    let p8 := of_not_ne (fun hu => k21 hu a2 p7)
    let p9 := fun hu => k178 hu p6
    let p10 := fun hu => k361 hu p5 p9
    let p11 := of_not_ne (fun hu => k437 hu a3 p9 p10)
    let p12 := fun hu => k79 p11 hu
    k330 p8 p12
  have k450 : c 21 = 2 → c 9 = 2 → c 0 ≠ 0 → c 5 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k130 hu a0
    let p1 := of_not_ne (fun hu => k10 a3 hu p0)
    let p2 := fun hu => k178 hu a0
    let p3 := of_not_ne (fun hu => k344 a1 p2 hu a2)
    let p4 := of_not_ne (fun hu => k361 p3 hu p2)
    k132 p1 p4
  have k451 : c 38 ≠ 2 → c 35 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k94 hu a1
    let p1 := fun hu => k286 a1 hu
    let p2 := fun hu => k443 hu a1
    let p3 := of_not_ne (fun hu => k59 p2 hu a0)
    let p4 := fun hu => k298 p3 hu
    let p5 := of_not_ne (fun hu => k69 p1 p4 hu)
    let p6 := fun hu => k306 p5 hu
    let p7 := fun hu => k360 hu p0 p6
    let p8 := fun hu => k404 hu p7
    let p9 := fun hu => k192 hu p3
    let p10 := fun hu => k165 hu a1
    let p11 := fun hu => k449 hu p8 p9 p10
    let p12 := fun hu => k289 a1 hu
    let p13 := fun hu => k396 hu
    let p14 := of_not_ne (fun hu => k72 p12 hu p13)
    let p15 := fun hu => k112 hu p14
    let p16 := of_not_ne (fun hu => k448 p11 hu a0 a1)
    let p17 := fun hu => k196 hu p16
    let p18 := of_not_ne (fun hu => k21 hu p9 p17)
    let p19 := fun hu => k182 p18 hu
    let p20 := of_not_ne (fun hu => k330 p18 hu)
    let p21 := fun hu => k79 hu p20
    let p22 := fun hu => k434 hu
    let p23 := of_not_ne (fun hu => k2 p21 hu p22)
    let p24 := fun hu => k74 p23 hu
    let p25 := of_not_ne (fun hu => k15 p10 p24 hu)
    let p26 := fun hu => k450 hu p25 p21 p11
    let p27 := of_not_ne (fun hu => k34 p19 hu p26)
    let p28 := fun hu => k129 hu p27
    let p29 := of_not_ne (fun hu => k10 p11 p28 hu)
    let p30 := fun hu => k136 p29 hu
    let p31 := fun hu => k405 hu p8 p11 p15 p30
    let p32 := of_not_ne (fun hu => k435 a1 hu a0 p31)
    let p33 := fun hu => k245 p27 hu
    let p34 := fun hu => k446 hu a1
    let p35 := of_not_ne (fun hu => k55 hu p33 p34)
    let p36 := of_not_ne (fun hu => k339 p35 p11 p26 hu)
    let p37 := of_not_ne (fun hu => k368 p36 p11 p8 hu)
    k91 p32 p37
  have k452 : c 35 = 0 → False := fun a0 =>
    let p0 := fun hu => k289 a0 hu
    let p1 := fun hu => k396 hu
    let p2 := of_not_ne (fun hu => k72 p0 hu p1)
    let p3 := fun hu => k112 hu p2
    let p4 := fun hu => k313 hu
    let p5 := fun hu => k310 hu
    let p6 := of_not_ne (fun hu => k451 hu a0)
    let p7 := fun hu => k286 a0 hu
    let p8 := of_not_ne (fun hu => k363 p6 p7 hu)
    let p9 := fun hu => k158 hu p8
    let p10 := of_not_ne (fun hu => k14 hu p5 p9)
    let p11 := fun hu => k154 p10 hu
    let p12 := fun hu => k94 hu a0
    let p13 := fun hu => k99 hu p8
    let p14 := of_not_ne (fun hu => k3 p12 hu p13)
    let p15 := fun hu => k87 p14 hu
    let p16 := of_not_ne (fun hu => k17 p11 p15 hu)
    let p17 := fun hu => k169 p16 hu
    let p18 := of_not_ne (fun hu => k43 hu p4 p17)
    let p19 := fun hu => k100 hu p18
    let p20 := fun hu => k309 hu
    let p21 := fun hu => k142 hu p6
    let p22 := of_not_ne (fun hu => k12 hu p20 p21)
    let p23 := fun hu => k143 p22 hu
    let p24 := of_not_ne (fun hu => k445 p6 hu p7)
    let p25 := fun hu => k195 p24 hu
    let p26 := fun hu => k443 hu a0
    let p27 := fun hu => k446 hu a0
    let p28 := fun hu => k22 hu p24
    let p29 := of_not_ne (fun hu => k438 p23 p25 hu p26 p27 p28 a0)
    let p30 := fun hu => k272 p29 hu
    let p31 := of_not_ne (fun hu => k55 hu p30 p27)
    let p32 := fun hu => k244 hu p31
    let p33 := fun hu => k183 p24 hu
    let p34 := of_not_ne (fun hu => k34 p32 p33 hu)
    let p35 := fun hu => k130 hu p34
    let p36 := fun hu => k299 p6 hu
    let p37 := of_not_ne (fun hu => k69 p7 hu p36)
    let p38 := fun hu => k84 hu p37
    let p39 := fun hu => k434 hu
    let p40 := of_not_ne (fun hu => k2 hu p38 p39)
    let p41 := fun hu => k76 p40 hu
    let p42 := fun hu => k178 hu p34
    let p43 := of_not_ne (fun hu => k19 p41 hu p42)
    let p44 := fun hu => k180 p43 hu
    let p45 := fun hu => k419 hu p44 p35
    let p46 := fun hu => k172 p16 hu
    let p47 := of_not_ne (fun hu => k51 hu p45 p46)
    let p48 := fun hu => k221 hu p47
    k415 p3 p19 p35 p45 p23 p48 p27
  have k453 : c 9 = 2 → c 46 ≠ 0 → c 9 ≠ 0 → c 36 ≠ 2 → c 38 ≠ 1 → c 12 ≠ 2 → c 18 ≠ 1 → c 16 ≠ 2 → c 30 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k452 hu
    let p1 := fun hu => k167 a0 hu
    let p2 := of_not_ne (fun hu => k53 p0 hu p1)
    let p3 := fun hu => k287 p2 hu
    let p4 := of_not_ne (fun hu => k69 a1 p3 hu)
    let p5 := fun hu => k299 hu p4
    let p6 := of_not_ne (fun hu => k59 hu a4 p5)
    let p7 := of_not_ne (fun hu => k362 p6 hu a5)
    let p8 := fun hu => k292 hu p7
    let p9 := fun hu => k164 a0 hu
    let p10 := fun hu => k388 hu a6 a2 p9
    let p11 := fun hu => k95 hu p2
    let p12 := fun hu => k412 hu p11 p0
    let p13 := of_not_ne (fun hu => k28 p12 hu a7)
    let p14 := fun hu => k219 p13 hu
    let p15 := of_not_ne (fun hu => k45 a8 p14 hu)
    let p16 := fun hu => k104 hu p15
    let p17 := fun hu => k340 hu p10 p16
    let p18 := fun hu => k66 p7 hu
    k389 p8 p17 a3 p18
  have k454 : c 38 = 0 → c 46 ≠ 2 → c 36 ≠ 2 → c 12 ≠ 2 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k362 a0 hu a3)
    let p1 := fun hu => k292 hu p0
    let p2 := fun hu => k66 p0 hu
    let p3 := of_not_ne (fun hu => k389 p1 hu a2 p2)
    let p4 := fun hu => k108 hu p3
    let p5 := fun hu => k443 a0 hu
    let p6 := of_not_ne (fun hu => k430 a0 hu p5 a1)
    let p7 := fun hu => k168 p6 hu
    let p8 := fun hu => k313 hu
    let p9 := of_not_ne (fun hu => k43 p7 p8 hu)
    let p10 := fun hu => k101 hu p9
    let p11 := of_not_ne (fun hu => k5 p4 hu p10)
    let p12 := of_not_ne (fun hu => k421 a0 hu p5 a1)
    let p13 := fun hu => k90 p12 hu
    let p14 := of_not_ne (fun hu => k28 hu p13 a4)
    let p15 := fun hu => k224 p14 hu
    let p16 := fun hu => k394 a2 hu
    let p17 := of_not_ne (fun hu => k72 p15 hu p16)
    k112 p11 p17
  have k455 : c 12 = 1 → c 34 ≠ 1 → c 5 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k310 hu
    let p1 := fun hu => k452 hu
    let p2 := fun hu => k378 a0 hu
    let p3 := fun hu => k334 hu a0
    let p4 := of_not_ne (fun hu => k24 p2 hu p3)
    let p5 := fun hu => k80 hu p4
    let p6 := fun hu => k11 a2 hu
    let p7 := fun hu => k427 p6 hu
    let p8 := of_not_ne (fun hu => k2 hu p5 p7)
    let p9 := fun hu => k73 p8 hu
    let p10 := fun hu => k83 p8 hu
    let p11 := fun hu => k128 a2 hu
    let p12 := fun hu => k183 a0 hu
    let p13 := of_not_ne (fun hu => k34 p11 p12 hu)
    let p14 := fun hu => k246 p13 hu
    let p15 := fun hu => k192 a0 hu
    let p16 := fun hu => k23 a0 hu
    let p17 := fun hu => k308 hu
    let p18 := fun hu => k137 a2 hu
    let p19 := of_not_ne (fun hu => k51 p18 a1 hu)
    let p20 := fun hu => k285 p19 hu
    let p21 := of_not_ne (fun hu => k64 p17 hu p20)
    let p22 := fun hu => k254 hu p21
    let p23 := fun hu => k178 hu p13
    let p24 := fun hu => k361 hu p22 p23
    let p25 := fun hu => k223 hu p19
    let p26 := fun hu => k134 a2 hu
    let p27 := fun hu => k453 hu p10 p9 p14 p15 p16 p24 p25 p26
    let p28 := of_not_ne (fun hu => k15 p9 hu p27)
    let p29 := fun hu => k166 p28 hu
    let p30 := of_not_ne (fun hu => k53 p1 p29 hu)
    let p31 := fun hu => k288 p30 hu
    let p32 := fun hu => k454 hu p31 p14 p16 p25
    let p33 := of_not_ne (fun hu => k59 p32 p15 hu)
    let p34 := of_not_ne (fun hu => k363 p33 p10 hu)
    let p35 := fun hu => k158 hu p34
    let p36 := of_not_ne (fun hu => k14 hu p0 p35)
    let p37 := fun hu => k154 p36 hu
    let p38 := fun hu => k172 hu p19
    let p39 := of_not_ne (fun hu => k17 p37 hu p38)
    let p40 := fun hu => k87 hu p39
    let p41 := fun hu => k96 hu p30
    let p42 := of_not_ne (fun hu => k3 hu p40 p41)
    let p43 := fun hu => k92 p42 hu
    let p44 := fun hu => k312 hu
    let p45 := of_not_ne (fun hu => k399 a0 p32 hu)
    let p46 := fun hu => k66 hu p45
    let p47 := fun hu => k410 hu p6 a1 p40 p1
    let p48 := fun hu => k412 hu p40 p1
    let p49 := of_not_ne (fun hu => k420 p46 hu p47 p48 a1 p6 p14)
    let p50 := fun hu => k217 p49 hu
    k38 p43 p44 p50
  have k456 : c 21 = 2 → c 46 ≠ 1 → c 9 ≠ 2 → c 12 ≠ 1 → c 11 ≠ 2 → c 10 ≠ 2 → c 34 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k184 hu a0
    let p1 := of_not_ne (fun hu => k21 hu a3 p0)
    let p2 := fun hu => k452 hu
    let p3 := fun hu => k246 a0 hu
    let p4 := of_not_ne (fun hu => k417 a6 p1 hu p2 p3 a4 a2)
    let p5 := fun hu => k95 p4 hu
    let p6 := of_not_ne (fun hu => k53 p2 p5 hu)
    let p7 := fun hu => k288 p6 hu
    let p8 := of_not_ne (fun hu => k69 hu a1 p7)
    let p9 := fun hu => k87 p4 hu
    let p10 := of_not_ne (fun hu => k17 hu p9 a5)
    let p11 := fun hu => k154 hu p10
    let p12 := fun hu => k310 hu
    let p13 := of_not_ne (fun hu => k14 p11 p12 hu)
    let p14 := fun hu => k158 p13 hu
    k418 p1 p8 p14 p3 a4 a2
  have k457 : c 1 = 1 → c 46 ≠ 1 → c 10 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k452 hu
    let p1 := fun hu => k95 a0 hu
    let p2 := of_not_ne (fun hu => k53 p0 p1 hu)
    let p3 := fun hu => k288 p2 hu
    let p4 := of_not_ne (fun hu => k69 hu a1 p3)
    let p5 := fun hu => k304 p4 hu
    let p6 := fun hu => k98 a0 hu
    let p7 := fun hu => k87 a0 hu
    let p8 := of_not_ne (fun hu => k17 hu p7 a2)
    let p9 := fun hu => k154 hu p8
    let p10 := fun hu => k310 hu
    let p11 := of_not_ne (fun hu => k14 p9 p10 hu)
    let p12 := fun hu => k158 p11 hu
    k71 p5 p6 p12
  have k458 : c 34 ≠ 1 → c 5 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k128 a1 hu
    let p1 := fun hu => k455 hu a0 a1
    let p2 := of_not_ne (fun hu => k449 a1 a0 p1 hu)
    let p3 := fun hu => k73 hu p2
    let p4 := fun hu => k11 a1 hu
    let p5 := fun hu => k427 p4 hu
    let p6 := of_not_ne (fun hu => k2 p3 hu p5)
    let p7 := fun hu => k84 p6 hu
    let p8 := fun hu => k16 p2 hu
    let p9 := fun hu => k131 a1 hu
    let p10 := fun hu => k308 hu
    let p11 := fun hu => k137 a1 hu
    let p12 := of_not_ne (fun hu => k51 p11 a0 hu)
    let p13 := fun hu => k285 p12 hu
    let p14 := of_not_ne (fun hu => k64 p10 hu p13)
    let p15 := fun hu => k254 hu p14
    let p16 := of_not_ne (fun hu => k40 p9 p15 hu)
    let p17 := fun hu => k181 hu p16
    let p18 := fun hu => k172 hu p12
    let p19 := fun hu => k456 hu p7 p8 p1 p17 p18 a0
    let p20 := of_not_ne (fun hu => k34 p0 hu p19)
    let p21 := fun hu => k245 p20 hu
    let p22 := fun hu => k134 a1 hu
    let p23 := fun hu => k457 hu p7 p18
    let p24 := fun hu => k452 hu
    let p25 := fun hu => k412 hu p23 p24
    let p26 := fun hu => k223 hu p12
    let p27 := of_not_ne (fun hu => k28 p25 hu p26)
    let p28 := fun hu => k219 p27 hu
    let p29 := of_not_ne (fun hu => k45 p22 p28 hu)
    let p30 := fun hu => k268 p29 hu
    let p31 := of_not_ne (fun hu => k55 hu p21 p30)
    let p32 := fun hu => k159 p2 hu
    let p33 := fun hu => k361 hu p15 p17
    let p34 := of_not_ne (fun hu => k31 p32 p33 hu)
    let p35 := fun hu => k213 hu p34
    let p36 := fun hu => k410 hu p4 a0 p23 p24
    let p37 := of_not_ne (fun hu => k420 hu p35 p36 p25 a0 p4 p30)
    k292 p31 p37
  have k459 : c 9 = 0 → c 5 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k134 a1 hu
    let p1 := fun hu => k313 hu
    let p2 := of_not_ne (fun hu => k458 hu a1)
    let p3 := of_not_ne (fun hu => k404 p2 hu)
    let p4 := fun hu => k169 p3 hu
    let p5 := of_not_ne (fun hu => k43 hu p1 p4)
    let p6 := fun hu => k100 hu p5
    let p7 := fun hu => k311 hu
    let p8 := fun hu => k159 a0 hu
    let p9 := fun hu => k307 hu
    let p10 := fun hu => k11 a1 hu
    let p11 := of_not_ne (fun hu => k419 p2 hu p10)
    let p12 := fun hu => k248 hu p11
    let p13 := of_not_ne (fun hu => k37 p9 p12 hu)
    let p14 := fun hu => k231 hu p13
    let p15 := of_not_ne (fun hu => k31 p8 hu p14)
    let p16 := of_not_ne (fun hu => k436 p15 hu)
    let p17 := fun hu => k210 p16 hu
    let p18 := of_not_ne (fun hu => k30 hu p7 p17)
    let p19 := fun hu => k228 p18 hu
    let p20 := fun hu => k162 a0 hu
    let p21 := fun hu => k215 p16 hu
    let p22 := of_not_ne (fun hu => k32 p20 hu p21)
    let p23 := fun hu => k233 p22 hu
    let p24 := of_not_ne (fun hu => k47 p19 p23 hu)
    let p25 := fun hu => k107 hu p24
    let p26 := of_not_ne (fun hu => k5 p6 hu p25)
    let p27 := fun hu => k103 p26 hu
    let p28 := fun hu => k236 p22 hu
    let p29 := fun hu => k396 hu
    let p30 := of_not_ne (fun hu => k72 hu p28 p29)
    let p31 := fun hu => k224 hu p30
    let p32 := fun hu => k222 hu p2
    let p33 := of_not_ne (fun hu => k28 p31 p32 hu)
    let p34 := fun hu => k220 p33 hu
    k45 p0 p27 p34
  have k460 : c 5 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k458 hu a0)
    let p1 := fun hu => k52 p0 hu
    let p2 := fun hu => k432 hu p1
    let p3 := fun hu => k452 hu
    let p4 := of_not_ne (fun hu => k404 p0 hu)
    let p5 := fun hu => k312 hu
    let p6 := fun hu => k307 hu
    let p7 := fun hu => k11 a0 hu
    let p8 := of_not_ne (fun hu => k419 p0 hu p7)
    let p9 := fun hu => k248 hu p8
    let p10 := of_not_ne (fun hu => k37 p6 p9 hu)
    let p11 := fun hu => k247 p10 hu
    let p12 := of_not_ne (fun hu => k38 hu p5 p11)
    let p13 := fun hu => k92 hu p12
    let p14 := of_not_ne (fun hu => k360 p4 p13 hu)
    let p15 := fun hu => k306 hu p14
    let p16 := fun hu => k430 hu p2 p3 p15
    let p17 := fun hu => k459 hu a0
    let p18 := fun hu => k88 hu p4
    let p19 := of_not_ne (fun hu => k3 p13 hu p18)
    let p20 := fun hu => k95 p19 hu
    let p21 := of_not_ne (fun hu => k53 p3 p20 hu)
    let p22 := fun hu => k167 hu p21
    let p23 := of_not_ne (fun hu => k15 p17 hu p22)
    let p24 := fun hu => k74 hu p23
    let p25 := fun hu => k427 p7 hu
    let p26 := of_not_ne (fun hu => k2 hu p24 p25)
    let p27 := fun hu => k83 p26 hu
    let p28 := of_not_ne (fun hu => k69 p27 hu p15)
    let p29 := fun hu => k298 hu p28
    let p30 := of_not_ne (fun hu => k59 p16 p29 hu)
    let p31 := fun hu => k128 a0 hu
    let p32 := fun hu => k76 p26 hu
    let p33 := fun hu => k180 hu p8
    let p34 := of_not_ne (fun hu => k19 p32 p33 hu)
    let p35 := fun hu => k178 p34 hu
    let p36 := of_not_ne (fun hu => k34 p31 hu p35)
    let p37 := fun hu => k183 hu p36
    k445 p30 p37 p27
  have k461 : c 30 = 1 → c 36 ≠ 2 → c 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k267 a0 hu
    let p1 := of_not_ne (fun hu => k55 hu p0 a1)
    let p2 := fun hu => k244 hu p1
    let p3 := fun hu => k460 hu
    let p4 := fun hu => k135 hu a0
    let p5 := of_not_ne (fun hu => k10 p3 p4 hu)
    let p6 := fun hu => k130 p5 hu
    k34 p2 a2 p6
  have k462 : c 2 = 1 → c 31 ≠ 0 → c 19 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k112 a0 hu
    let p1 := fun hu => k396 hu
    let p2 := of_not_ne (fun hu => k72 hu p0 p1)
    let p3 := fun hu => k235 hu p2
    let p4 := fun hu => k106 a0 hu
    let p5 := of_not_ne (fun hu => k47 a1 p4 hu)
    let p6 := fun hu => k234 hu p5
    k32 p3 a2 p6
  have k463 : c 16 = 2 → c 9 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k223 a0 hu
    let p1 := fun hu => k432 hu p0
    let p2 := fun hu => k452 hu
    let p3 := fun hu => k166 a1 hu
    let p4 := of_not_ne (fun hu => k53 p2 p3 hu)
    let p5 := fun hu => k288 p4 hu
    let p6 := fun hu => k430 hu p1 p2 p5
    let p7 := fun hu => k74 hu a1
    let p8 := fun hu => k434 hu
    let p9 := of_not_ne (fun hu => k2 hu p7 p8)
    let p10 := fun hu => k83 p9 hu
    let p11 := of_not_ne (fun hu => k69 p10 hu p5)
    let p12 := fun hu => k298 hu p11
    let p13 := of_not_ne (fun hu => k59 p6 p12 hu)
    let p14 := of_not_ne (fun hu => k445 p13 hu p10)
    let p15 := of_not_ne (fun hu => k399 p14 p6 hu)
    let p16 := fun hu => k294 hu p15
    let p17 := fun hu => k183 p14 hu
    let p18 := fun hu => k461 hu p16 p17
    let p19 := fun hu => k220 a0 hu
    let p20 := of_not_ne (fun hu => k45 hu p18 p19)
    let p21 := fun hu => k102 hu p20
    let p22 := fun hu => k266 p20 hu
    let p23 := of_not_ne (fun hu => k55 p22 hu p16)
    let p24 := fun hu => k272 hu p23
    let p25 := fun hu => k309 hu
    let p26 := fun hu => k142 hu p13
    let p27 := of_not_ne (fun hu => k12 hu p25 p26)
    let p28 := fun hu => k143 p27 hu
    let p29 := of_not_ne (fun hu => k411 p24 hu p28 p16)
    let p30 := fun hu => k110 hu p29
    let p31 := of_not_ne (fun hu => k5 p21 hu p30)
    let p32 := fun hu => k314 hu
    let p33 := fun hu => k275 p29 hu
    let p34 := of_not_ne (fun hu => k62 hu p32 p33)
    let p35 := fun hu => k269 hu p34
    let p36 := fun hu => k163 a1 hu
    k462 p31 p35 p36
  have k464 : c 9 = 1 → c 16 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k463 hu a0
    let p1 := of_not_ne (fun hu => k28 a1 hu p0)
    let p2 := fun hu => k309 hu
    let p3 := fun hu => k90 hu p1
    let p4 := fun hu => k452 hu
    let p5 := fun hu => k166 a0 hu
    let p6 := of_not_ne (fun hu => k53 p4 p5 hu)
    let p7 := fun hu => k288 p6 hu
    let p8 := fun hu => k421 hu p3 p4 p7
    let p9 := fun hu => k74 hu a0
    let p10 := fun hu => k434 hu
    let p11 := of_not_ne (fun hu => k2 hu p9 p10)
    let p12 := fun hu => k83 p11 hu
    let p13 := of_not_ne (fun hu => k69 p12 hu p7)
    let p14 := fun hu => k298 hu p13
    let p15 := of_not_ne (fun hu => k59 p8 p14 hu)
    let p16 := fun hu => k142 hu p15
    let p17 := of_not_ne (fun hu => k12 hu p2 p16)
    let p18 := fun hu => k143 p17 hu
    let p19 := of_not_ne (fun hu => k445 p15 hu p12)
    let p20 := of_not_ne (fun hu => k399 p19 p8 hu)
    let p21 := fun hu => k294 hu p20
    let p22 := of_not_ne (fun hu => k413 p1 hu p18 p21)
    let p23 := fun hu => k109 p22 hu
    let p24 := of_not_ne (fun hu => k411 p23 hu p18 p21)
    let p25 := fun hu => k163 a0 hu
    let p26 := of_not_ne (fun hu => k462 p22 hu p25)
    let p27 := fun hu => k269 p26 hu
    let p28 := fun hu => k314 hu
    let p29 := of_not_ne (fun hu => k62 p27 p28 hu)
    k275 p24 p29
  have k465 : c 31 = 0 → c 19 ≠ 2 → c 9 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k388 a0 hu a2 a1)
    let p1 := of_not_ne (fun hu => k436 p0 hu)
    let p2 := fun hu => k228 hu a0
    let p3 := fun hu => k311 hu
    let p4 := of_not_ne (fun hu => k30 p2 p3 hu)
    k210 p1 p4
  have k466 : c 12 = 1 → c 43 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k378 a0 hu
    let p1 := fun hu => k334 hu a0
    let p2 := of_not_ne (fun hu => k24 p0 hu p1)
    let p3 := fun hu => k80 hu p2
    let p4 := fun hu => k434 hu
    let p5 := of_not_ne (fun hu => k2 hu p3 p4)
    let p6 := fun hu => k23 a0 hu
    let p7 := fun hu => k362 hu a1 p6
    let p8 := fun hu => k192 a0 hu
    let p9 := of_not_ne (fun hu => k59 p7 p8 hu)
    let p10 := of_not_ne (fun hu => k363 p9 hu a2)
    k83 p5 p10
  have k467 : c 21 ≠ 2 → c 12 ≠ 1 → c 32 = 2 → c 30 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k460 hu
    let p1 := fun hu => k339 hu p0 a0 a3
    let p2 := of_not_ne (fun hu => k341 a2 p1 hu)
    let p3 := fun hu => k196 hu p2
    let p4 := of_not_ne (fun hu => k21 hu a1 p3)
    let p5 := fun hu => k273 a2 hu
    let p6 := of_not_ne (fun hu => k55 p1 hu p5)
    let p7 := fun hu => k245 hu p6
    let p8 := of_not_ne (fun hu => k34 hu p7 a0)
    k182 p4 p8
  have k468 : c 2 = 1 → c 31 ≠ 0 → c 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k7 a0 hu
    let p2 := fun hu => k340 hu a1 p1
    let p3 := fun hu => k109 a0 hu
    let p4 := of_not_ne (fun hu => k48 p2 p3 hu)
    let p5 := fun hu => k277 p4 hu
    let p6 := of_not_ne (fun hu => k68 hu p0 p5)
    let p7 := fun hu => k302 hu p6
    let p8 := fun hu => k312 hu
    let p9 := of_not_ne (fun hu => k462 a0 a1 hu)
    let p10 := of_not_ne (fun hu => k370 p9 hu a1)
    let p11 := fun hu => k217 p10 hu
    let p12 := of_not_ne (fun hu => k38 hu p8 p11)
    let p13 := fun hu => k92 hu p12
    let p14 := fun hu => k452 hu
    let p15 := fun hu => k167 a2 hu
    let p16 := of_not_ne (fun hu => k53 p14 hu p15)
    let p17 := fun hu => k95 hu p16
    let p18 := of_not_ne (fun hu => k3 p13 p17 hu)
    let p19 := fun hu => k99 p18 hu
    let p20 := fun hu => k466 hu p7 p19
    let p21 := fun hu => k103 a0 hu
    let p22 := of_not_ne (fun hu => k467 hu p20 p4 p21)
    let p23 := fun hu => k184 hu p22
    let p24 := of_not_ne (fun hu => k21 hu p20 p23)
    let p25 := fun hu => k16 hu a2
    let p26 := of_not_ne (fun hu => k359 p16 hu p25 p22)
    let p27 := fun hu => k79 p26 hu
    k330 p24 p27
  have k469 : c 9 ≠ 1 → c 9 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k15 a1 a0 hu)
    let p1 := fun hu => k164 p0 hu
    let p2 := fun hu => k465 hu p1 a1
    let p3 := fun hu => k452 hu
    let p4 := fun hu => k167 p0 hu
    let p5 := of_not_ne (fun hu => k53 p3 hu p4)
    let p6 := fun hu => k290 p5 hu
    let p7 := fun hu => k396 hu
    let p8 := of_not_ne (fun hu => k72 hu p6 p7)
    let p9 := fun hu => k235 hu p8
    let p10 := of_not_ne (fun hu => k32 p9 hu p1)
    let p11 := fun hu => k233 p10 hu
    let p12 := fun hu => k111 hu p8
    let p13 := fun hu => k468 hu p2 p0
    let p14 := of_not_ne (fun hu => k5 p12 p13 hu)
    let p15 := fun hu => k107 p14 hu
    k47 p2 p11 p15
  have k470 : c 19 = 1 → c 31 ≠ 0 → c 2 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k236 a0 hu
    let p1 := fun hu => k396 hu
    let p2 := of_not_ne (fun hu => k72 hu p0 p1)
    let p3 := fun hu => k111 hu p2
    let p4 := fun hu => k233 a0 hu
    let p5 := of_not_ne (fun hu => k47 a1 p4 hu)
    let p6 := fun hu => k107 hu p5
    k5 p3 a2 p6
  have k471 : c 2 = 0 → c 34 ≠ 1 → c 5 ≠ 2 → c 46 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k452 hu
    let p1 := of_not_ne (fun hu => k410 a0 a2 a1 hu p0)
    let p2 := fun hu => k100 a0 hu
    let p3 := fun hu => k313 hu
    let p4 := of_not_ne (fun hu => k43 p2 p3 hu)
    let p5 := fun hu => k169 hu p4
    k457 p1 a3 p5
  have k472 : c 15 ≠ 2 → c 16 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k464 hu a1
    let p1 := of_not_ne (fun hu => k469 p0 hu)
    let p2 := fun hu => k159 p1 hu
    let p3 := fun hu => k436 hu a0
    let p4 := of_not_ne (fun hu => k31 p2 p3 hu)
    let p5 := fun hu => k175 hu p4
    let p6 := fun hu => k401 hu a0 p5
    let p7 := fun hu => k73 hu p1
    let p8 := fun hu => k434 hu
    let p9 := of_not_ne (fun hu => k2 p7 hu p8)
    let p10 := fun hu => k77 p9 hu
    let p11 := of_not_ne (fun hu => k19 hu p10 p5)
    let p12 := fun hu => k176 p11 hu
    let p13 := fun hu => k414 hu p6 p12 p5
    let p14 := fun hu => k419 hu p6 p13
    let p15 := fun hu => k84 p9 hu
    let p16 := fun hu => k471 hu p14 p13 p15
    let p17 := fun hu => k460 hu
    let p18 := of_not_ne (fun hu => k10 p17 hu p13)
    let p19 := fun hu => k129 p18 hu
    let p20 := of_not_ne (fun hu => k34 p12 p19 hu)
    let p21 := fun hu => k246 p20 hu
    let p22 := of_not_ne (fun hu => k420 hu a0 p16 a1 p14 p13 p21)
    let p23 := fun hu => k302 p22 hu
    let p24 := fun hu => k316 hu
    let p25 := of_not_ne (fun hu => k68 p23 p24 hu)
    let p26 := fun hu => k292 hu p22
    let p27 := fun hu => k66 p22 hu
    let p28 := of_not_ne (fun hu => k389 p26 hu p21 p27)
    let p29 := fun hu => k49 p28 hu
    k357 p25 p15 p7 p29 p20
  have k473 : c 5 = 1 → c 21 ≠ 0 → c 18 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k132 a0 hu
    let p1 := of_not_ne (fun hu => k361 a2 p0 hu)
    let p2 := fun hu => k129 a0 hu
    let p3 := of_not_ne (fun hu => k34 a1 p2 hu)
    k178 p1 p3
  have k474 : c 21 ≠ 0 → c 16 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k460 hu
    let p1 := fun hu => k464 hu a1
    let p2 := of_not_ne (fun hu => k469 p1 hu)
    let p3 := fun hu => k159 p2 hu
    let p4 := of_not_ne (fun hu => k472 hu a1)
    let p5 := fun hu => k213 p4 hu
    let p6 := of_not_ne (fun hu => k31 p3 hu p5)
    let p7 := fun hu => k473 hu a0 p6
    let p8 := of_not_ne (fun hu => k10 p0 p7 hu)
    let p9 := fun hu => k130 p8 hu
    let p10 := of_not_ne (fun hu => k34 a0 hu p9)
    let p11 := fun hu => k183 hu p10
    let p12 := fun hu => k311 hu
    let p13 := fun hu => k210 p4 hu
    let p14 := of_not_ne (fun hu => k30 hu p12 p13)
    let p15 := fun hu => k228 p14 hu
    let p16 := fun hu => k162 p2 hu
    let p17 := fun hu => k215 p4 hu
    let p18 := of_not_ne (fun hu => k32 p16 hu p17)
    let p19 := of_not_ne (fun hu => k470 p18 p15 hu)
    let p20 := fun hu => k7 p19 hu
    let p21 := fun hu => k340 hu p15 p20
    let p22 := fun hu => k109 p19 hu
    let p23 := of_not_ne (fun hu => k48 p21 p22 hu)
    let p24 := fun hu => k103 p19 hu
    k467 p9 p11 p23 p24
  have k475 : c 16 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k474 hu a0)
    let p1 := fun hu => k36 p0 hu
    let p2 := fun hu => k311 hu
    let p3 := of_not_ne (fun hu => k472 hu a0)
    let p4 := fun hu => k210 p3 hu
    let p5 := of_not_ne (fun hu => k30 hu p2 p4)
    let p6 := fun hu => k228 p5 hu
    let p7 := fun hu => k464 hu a0
    let p8 := of_not_ne (fun hu => k469 p7 hu)
    let p9 := fun hu => k162 p8 hu
    let p10 := fun hu => k215 p3 hu
    let p11 := of_not_ne (fun hu => k32 p9 hu p10)
    let p12 := of_not_ne (fun hu => k470 p11 p6 hu)
    let p13 := fun hu => k7 p12 hu
    let p14 := fun hu => k340 hu p6 p13
    let p15 := fun hu => k109 p12 hu
    let p16 := of_not_ne (fun hu => k48 p14 p15 hu)
    let p17 := fun hu => k103 p12 hu
    let p18 := of_not_ne (fun hu => k467 p1 hu p16 p17)
    let p19 := fun hu => k378 p18 hu
    let p20 := fun hu => k73 hu p8
    let p21 := fun hu => k434 hu
    let p22 := of_not_ne (fun hu => k2 p20 hu p21)
    let p23 := fun hu => k80 p22 hu
    let p24 := fun hu => k334 hu p18
    k24 p19 p23 p24
  have k476 : c 16 = 2 → False := fun a0 =>
    let p0 := fun hu => k29 hu a0
    k475 p0
  have k477 : c 1 = 0 → False := fun a0 =>
    let p0 := fun hu => k89 a0 hu
    k475 p0
  have k478 : c 30 = 0 → False := fun a0 =>
    let p0 := fun hu => k218 hu a0
    k475 p0
  have k479 : c 34 = 0 → False := fun a0 =>
    let p0 := fun hu => k221 hu a0
    k475 p0
  have k480 : c 48 = 0 → False := fun a0 =>
    let p0 := fun hu => k224 hu a0
    k475 p0
  have k481 : c 1 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k475 hu)
    let p1 := fun hu => k452 hu
    k412 p0 a0 p1
  have k482 : c 48 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k480 hu
    let p1 := fun hu => k396 hu
    k72 p0 a0 p1
  have k483 : c 10 = 1 → False := fun a0 =>
    let p0 := fun hu => k87 hu a0
    k481 p0
  have k484 : c 35 = 1 → False := fun a0 =>
    let p0 := fun hu => k95 hu a0
    let p1 := fun hu => k54 hu a0
    let p2 := fun hu => k412 hu p0 p1
    k475 p2
  have k485 : c 2 = 1 → False := fun a0 =>
    let p0 := fun hu => k112 a0 hu
    k482 p0
  have k486 : c 19 = 1 → False := fun a0 =>
    let p0 := fun hu => k236 a0 hu
    k482 p0
  have k487 : c 35 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k452 hu
    let p1 := fun hu => k484 hu
    k53 p0 p1 a0
  have k488 : c 46 = 2 → False := fun a0 =>
    let p0 := fun hu => k288 hu a0
    k487 p0
  have k489 : c 0 = 1 → c 11 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k74 a0 hu
    let p1 := of_not_ne (fun hu => k469 p0 hu)
    let p2 := fun hu => k159 p1 hu
    let p3 := fun hu => k77 a0 hu
    let p4 := of_not_ne (fun hu => k19 a1 p3 hu)
    let p5 := fun hu => k175 p4 hu
    let p6 := of_not_ne (fun hu => k31 p2 hu p5)
    let p7 := fun hu => k162 p1 hu
    let p8 := fun hu => k486 hu
    let p9 := of_not_ne (fun hu => k32 p7 p8 hu)
    let p10 := fun hu => k215 hu p9
    k436 p6 p10
  have k490 : c 5 = 2 → c 21 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k139 a0 hu
    let p1 := fun hu => k432 hu p0
    let p2 := fun hu => k452 hu
    let p3 := fun hu => k488 hu
    let p4 := fun hu => k430 hu p1 p2 p3
    let p5 := fun hu => k176 hu a1
    let p6 := fun hu => k489 hu p5
    let p7 := fun hu => k434 hu
    let p8 := of_not_ne (fun hu => k2 hu p6 p7)
    let p9 := fun hu => k83 p8 hu
    let p10 := of_not_ne (fun hu => k69 p9 hu p3)
    let p11 := fun hu => k298 hu p10
    let p12 := fun hu => k478 hu
    let p13 := fun hu => k136 a0 hu
    let p14 := of_not_ne (fun hu => k45 p12 hu p13)
    let p15 := fun hu => k35 a1 hu
    let p16 := of_not_ne (fun hu => k461 p14 hu p15)
    let p17 := fun hu => k294 p16 hu
    let p18 := fun hu => k399 hu p4 p17
    let p19 := fun hu => k445 hu p18 p9
    k59 p4 p11 p19
  have k491 : c 21 = 0 → False := fun a0 =>
    let p0 := fun hu => k176 hu a0
    let p1 := fun hu => k489 hu p0
    let p2 := fun hu => k434 hu
    let p3 := of_not_ne (fun hu => k2 hu p1 p2)
    let p4 := fun hu => k83 p3 hu
    let p5 := fun hu => k483 hu
    let p6 := fun hu => k479 hu
    let p7 := fun hu => k128 hu a0
    let p8 := fun hu => k490 hu a0
    let p9 := of_not_ne (fun hu => k10 p7 hu p8)
    let p10 := fun hu => k138 p9 hu
    let p11 := of_not_ne (fun hu => k51 p6 p10 hu)
    let p12 := fun hu => k172 hu p11
    let p13 := of_not_ne (fun hu => k17 hu p5 p12)
    let p14 := fun hu => k154 hu p13
    let p15 := fun hu => k310 hu
    let p16 := of_not_ne (fun hu => k14 p14 p15 hu)
    let p17 := fun hu => k158 p16 hu
    let p18 := fun hu => k244 a0 hu
    let p19 := fun hu => k485 hu
    let p20 := fun hu => k478 hu
    let p21 := fun hu => k135 p9 hu
    let p22 := of_not_ne (fun hu => k45 p20 p21 hu)
    let p23 := fun hu => k104 hu p22
    let p24 := of_not_ne (fun hu => k5 hu p19 p23)
    let p25 := fun hu => k108 p24 hu
    let p26 := fun hu => k268 p22 hu
    let p27 := of_not_ne (fun hu => k389 p18 p25 p26 hu)
    let p28 := fun hu => k66 hu p27
    let p29 := fun hu => k196 hu p27
    let p30 := fun hu => k362 hu p28 p29
    let p31 := fun hu => k488 hu
    k408 p4 p17 p30 p31
  have k492 : c 5 = 1 → False := fun a0 =>
    let p0 := fun hu => k483 hu
    let p1 := fun hu => k479 hu
    let p2 := fun hu => k138 a0 hu
    let p3 := of_not_ne (fun hu => k51 p1 p2 hu)
    let p4 := fun hu => k172 hu p3
    let p5 := of_not_ne (fun hu => k17 hu p0 p4)
    let p6 := fun hu => k154 hu p5
    let p7 := fun hu => k310 hu
    let p8 := of_not_ne (fun hu => k14 p6 p7 hu)
    let p9 := of_not_ne (fun hu => k481 hu)
    let p10 := of_not_ne (fun hu => k457 p9 hu p4)
    let p11 := fun hu => k70 hu p10
    let p12 := fun hu => k488 hu
    let p13 := fun hu => k491 hu
    let p14 := fun hu => k129 a0 hu
    let p15 := of_not_ne (fun hu => k34 p13 p14 hu)
    let p16 := fun hu => k246 p15 hu
    let p17 := fun hu => k184 hu p15
    let p18 := fun hu => k476 hu
    let p19 := fun hu => k454 hu p12 p16 p17 p18
    let p20 := of_not_ne (fun hu => k408 p11 hu p19 p12)
    k158 p8 p20
  have k493 : c 5 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k460 hu
    let p1 := fun hu => k492 hu
    k10 p0 p1 a0
  have k494 : c 21 = 2 → False := fun a0 =>
    let p0 := fun hu => k130 hu a0
    k493 p0
  have k495 : c 34 = 2 → False := fun a0 =>
    let p0 := fun hu => k139 hu a0
    k493 p0
  have k496 : c 21 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k491 hu
    let p1 := fun hu => k494 hu
    k34 p0 a0 p1
  have k497 : c 34 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k479 hu
    let p1 := fun hu => k495 hu
    k51 p0 a0 p1
  have k498 : c 12 = 1 → False := fun a0 =>
    let p0 := fun hu => k183 a0 hu
    k496 p0
  have k499 : c 10 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k404 hu a0
    k497 p0
  have k500 : c 38 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k499 hu)
    let p1 := fun hu => k477 hu
    let p2 := fun hu => k295 a0 hu
    let p3 := fun hu => k315 hu
    let p4 := of_not_ne (fun hu => k63 p2 p3 hu)
    let p5 := fun hu => k301 p4 hu
    k360 p0 p1 p5
  have k501 : c 0 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k493 hu)
    let p1 := fun hu => k491 hu
    let p2 := of_not_ne (fun hu => k489 a0 hu)
    let p3 := fun hu => k20 p2 hu
    let p4 := of_not_ne (fun hu => k414 p0 hu p1 p3)
    let p5 := fun hu => k74 a0 hu
    let p6 := of_not_ne (fun hu => k469 p5 hu)
    let p7 := fun hu => k162 p6 hu
    let p8 := fun hu => k486 hu
    let p9 := of_not_ne (fun hu => k32 p7 p8 hu)
    let p10 := fun hu => k215 hu p9
    k401 p4 p10 p3
  have k502 : c 0 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k501 hu
    let p1 := fun hu => k434 hu
    k2 a0 p0 p1
  have k503 : c 13 = 0 → False := fun a0 =>
    let p0 := fun hu => k79 hu a0
    k502 p0
  have k504 : c 46 = 0 → False := fun a0 =>
    let p0 := fun hu => k83 hu a0
    k502 p0
  have k505 : c 12 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k330 a0 hu)
    k503 p0
  have k506 : c 46 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k504 hu
    let p1 := fun hu => k488 hu
    k69 p0 a0 p1
  have k507 : c 38 = 2 → False := fun a0 =>
    let p0 := fun hu => k505 hu
    let p1 := fun hu => k498 hu
    let p2 := fun hu => k193 hu a0
    k21 p0 p1 p2
  have k508 : c 38 = 1 → False := fun a0 =>
    let p0 := fun hu => k298 a0 hu
    k506 p0
  have k509 : False := 
    let p0 := fun hu => k500 hu
    let p1 := fun hu => k508 hu
    let p2 := fun hu => k507 hu
    k59 p0 p1 p2
  exact k509
