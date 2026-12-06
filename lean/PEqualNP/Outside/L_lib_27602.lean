import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27602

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

end PEqualNP.Outside.L_lib_27602

open PEqualNP.Outside.L_lib_27602 in
theorem PEqualNP.Outside.L_lib_27602 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 6), (0, 17), (0, 33), (0, 42), (1, 22), (1, 23), (1, 27), (2, 3), (2, 22), (2, 34), (3, 26), (3, 27), (3, 35), (4, 8), (4, 9), (4, 31), (4, 33), (5, 22), (5, 26), (5, 32), (6, 10), (6, 13), (6, 15), (6, 18), (6, 28), (6, 37), (7, 11), (7, 14), (7, 20), (7, 30), (7, 31), (7, 37), (7, 49), (8, 13), (8, 23), (8, 28), (9, 12), (9, 22), (9, 23), (10, 21), (10, 24), (10, 30), (10, 39), (11, 19), (11, 44), (12, 40), (13, 22), (13, 29), (14, 41), (14, 44), (15, 21), (15, 36), (15, 43), (16, 17), (16, 25), (16, 32), (16, 42), (17, 18), (17, 38), (18, 22), (19, 21), (19, 30), (19, 39), (20, 40), (20, 43), (21, 44), (22, 25), (22, 28), (22, 33), (22, 35), (22, 38), (22, 42), (22, 46), (23, 29), (24, 37), (24, 48), (24, 49), (25, 34), (26, 34), (26, 46), (27, 29), (27, 46), (29, 35), (30, 40), (31, 43), (32, 34), (32, 38), (35, 47), (36, 41), (36, 44), (36, 45), (39, 40), (39, 48), (40, 45), (41, 48), (41, 49), (43, 45), (44, 47), (45, 48)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 9) (col0 22) (col0 n)
  have h : ∀ e ∈ [(0, 6), (0, 17), (0, 33), (0, 42), (1, 22), (1, 23), (1, 27), (2, 3), (2, 22), (2, 34), (3, 26), (3, 27), (3, 35), (4, 8), (4, 9), (4, 31), (4, 33), (5, 22), (5, 26), (5, 32), (6, 10), (6, 13), (6, 15), (6, 18), (6, 28), (6, 37), (7, 11), (7, 14), (7, 20), (7, 30), (7, 31), (7, 37), (7, 49), (8, 13), (8, 23), (8, 28), (9, 12), (9, 22), (9, 23), (10, 21), (10, 24), (10, 30), (10, 39), (11, 19), (11, 44), (12, 40), (13, 22), (13, 29), (14, 41), (14, 44), (15, 21), (15, 36), (15, 43), (16, 17), (16, 25), (16, 32), (16, 42), (17, 18), (17, 38), (18, 22), (19, 21), (19, 30), (19, 39), (20, 40), (20, 43), (21, 44), (22, 25), (22, 28), (22, 33), (22, 35), (22, 38), (22, 42), (22, 46), (23, 29), (24, 37), (24, 48), (24, 49), (25, 34), (26, 34), (26, 46), (27, 29), (27, 46), (29, 35), (30, 40), (31, 43), (32, 34), (32, 38), (35, 47), (36, 41), (36, 44), (36, 45), (39, 40), (39, 48), (40, 45), (41, 48), (41, 49), (43, 45), (44, 47), (45, 48)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 9) (col0 22) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 9 = 0 := perm_left (col0 9) (col0 22)
  have cv0 : c 22 = 1 := perm_right (col0 9) (col0 22) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e38, h⟩ := peel h
  have ⟨e39, h⟩ := peel h
  have ⟨e40, h⟩ := peel h
  have ⟨e41, h⟩ := peel h
  have ⟨e42, h⟩ := peel h
  have ⟨e43, h⟩ := peel h
  have ⟨e44, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e88, h⟩ := peel h
  have ⟨e89, h⟩ := peel h
  have ⟨e90, h⟩ := peel h
  have ⟨e91, h⟩ := peel h
  have ⟨e92, h⟩ := peel h
  have ⟨e93, h⟩ := peel h
  have ⟨e94, h⟩ := peel h
  have ⟨e95, h⟩ := peel h
  have ⟨e96, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have e98 := (peel h).1
  have k0 : c 9 ≠ 0 → False := fun h => h cu0
  have k1 : c 22 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 6 = 0 → c 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k10 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k11 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k12 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k13 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k14 : c 10 = 1 → c 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k15 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k16 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k17 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k18 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k19 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k20 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k21 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k22 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k23 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k24 : c 19 = 0 → c 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k25 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k26 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k27 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k28 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k29 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k30 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k31 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k32 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k33 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k34 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k35 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k36 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k37 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k38 : c 30 = 0 → c 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k39 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k40 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k41 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k42 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k43 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k44 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k45 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k46 : c 36 = 0 → c 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k47 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k48 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k49 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k50 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k51 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k52 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k54 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k55 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k56 : c 43 = 1 → c 43 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k58 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k59 : c 45 = 1 → c 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k60 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k61 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k62 : c 48 = 1 → c 48 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k63 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k64 : c 0 = 0 → c 6 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k65 : c 0 = 1 → c 6 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k66 : c 0 = 2 → c 6 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k67 : c 0 = 1 → c 17 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k68 : c 0 = 2 → c 17 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k69 : c 0 = 0 → c 33 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k70 : c 0 = 0 → c 42 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k71 : c 0 = 2 → c 42 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k72 : c 1 = 1 → c 22 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k73 : c 1 = 2 → c 23 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k74 : c 1 = 0 → c 27 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k75 : c 2 = 0 → c 3 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k76 : c 2 = 2 → c 3 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k77 : c 2 = 1 → c 22 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k78 : c 2 = 0 → c 34 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k79 : c 2 = 2 → c 34 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k80 : c 3 = 0 → c 26 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k81 : c 3 = 1 → c 26 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k82 : c 3 = 2 → c 26 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k83 : c 3 = 1 → c 27 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k84 : c 3 = 2 → c 27 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k85 : c 3 = 0 → c 35 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k86 : c 3 = 2 → c 35 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k87 : c 4 = 1 → c 8 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k88 : c 4 = 2 → c 8 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k89 : c 4 = 0 → c 9 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k90 : c 4 = 1 → c 31 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k91 : c 4 = 2 → c 31 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k92 : c 4 = 2 → c 33 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k93 : c 5 = 1 → c 22 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k94 : c 5 = 0 → c 26 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k95 : c 5 = 2 → c 26 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k96 : c 5 = 0 → c 32 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k97 : c 5 = 2 → c 32 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k98 : c 6 = 1 → c 10 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k99 : c 6 = 2 → c 10 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k100 : c 6 = 0 → c 13 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k101 : c 6 = 2 → c 13 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k102 : c 6 = 1 → c 15 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k103 : c 6 = 2 → c 15 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k104 : c 6 = 0 → c 18 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k105 : c 6 = 2 → c 18 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k106 : c 6 = 1 → c 37 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k107 : c 6 = 2 → c 37 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k108 : c 7 = 0 → c 11 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k109 : c 7 = 1 → c 11 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k110 : c 7 = 2 → c 11 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k111 : c 7 = 0 → c 14 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k112 : c 7 = 1 → c 14 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k113 : c 7 = 2 → c 14 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k114 : c 7 = 0 → c 20 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k115 : c 7 = 1 → c 20 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k116 : c 7 = 2 → c 20 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k117 : c 7 = 0 → c 30 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k118 : c 7 = 1 → c 30 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k119 : c 7 = 2 → c 30 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k120 : c 7 = 0 → c 31 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k121 : c 7 = 1 → c 31 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k122 : c 7 = 2 → c 31 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k123 : c 7 = 0 → c 37 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k124 : c 7 = 1 → c 37 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k125 : c 7 = 2 → c 37 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k126 : c 7 = 0 → c 49 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k127 : c 7 = 1 → c 49 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k128 : c 7 = 2 → c 49 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k129 : c 8 = 0 → c 13 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k130 : c 8 = 1 → c 23 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k131 : c 8 = 2 → c 23 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k132 : c 9 = 0 → c 23 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k133 : c 10 = 0 → c 21 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k134 : c 10 = 1 → c 21 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k135 : c 10 = 2 → c 21 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k136 : c 10 = 0 → c 24 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k137 : c 10 = 1 → c 24 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k138 : c 10 = 2 → c 24 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k139 : c 10 = 0 → c 30 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k140 : c 10 = 1 → c 30 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k141 : c 10 = 2 → c 30 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k142 : c 10 = 0 → c 39 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k143 : c 10 = 1 → c 39 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k144 : c 10 = 2 → c 39 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k145 : c 11 = 0 → c 19 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k146 : c 11 = 1 → c 19 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k147 : c 11 = 2 → c 19 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k148 : c 11 = 0 → c 44 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k149 : c 11 = 1 → c 44 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k150 : c 11 = 2 → c 44 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k151 : c 13 = 1 → c 22 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k152 : c 13 = 0 → c 29 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k153 : c 13 = 2 → c 29 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k154 : c 14 = 0 → c 41 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k155 : c 14 = 1 → c 41 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k156 : c 14 = 2 → c 41 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k157 : c 14 = 0 → c 44 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k158 : c 14 = 1 → c 44 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k159 : c 14 = 2 → c 44 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k160 : c 15 = 0 → c 21 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k161 : c 15 = 1 → c 21 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k162 : c 15 = 2 → c 21 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k163 : c 15 = 0 → c 36 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k164 : c 15 = 1 → c 36 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k165 : c 15 = 2 → c 36 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k166 : c 15 = 0 → c 43 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k167 : c 15 = 1 → c 43 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k168 : c 15 = 2 → c 43 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k169 : c 16 = 0 → c 17 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k170 : c 16 = 1 → c 17 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k171 : c 16 = 2 → c 17 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k172 : c 16 = 0 → c 25 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k173 : c 16 = 2 → c 25 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k174 : c 16 = 0 → c 32 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k175 : c 16 = 1 → c 32 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k176 : c 16 = 2 → c 32 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k177 : c 16 = 0 → c 42 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k178 : c 16 = 2 → c 42 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k179 : c 17 = 0 → c 18 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k180 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k181 : c 17 = 0 → c 38 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k182 : c 17 = 2 → c 38 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k183 : c 18 = 1 → c 22 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k184 : c 19 = 0 → c 21 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k185 : c 19 = 1 → c 21 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k186 : c 19 = 2 → c 21 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k187 : c 19 = 0 → c 30 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k188 : c 19 = 1 → c 30 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k189 : c 19 = 2 → c 30 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k190 : c 19 = 0 → c 39 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k191 : c 19 = 1 → c 39 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k192 : c 20 = 0 → c 40 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k193 : c 20 = 1 → c 40 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k194 : c 20 = 2 → c 40 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k195 : c 20 = 0 → c 43 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k196 : c 20 = 1 → c 43 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k197 : c 20 = 2 → c 43 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k198 : c 21 = 0 → c 44 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k199 : c 21 = 1 → c 44 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k200 : c 21 = 2 → c 44 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k201 : c 22 = 1 → c 25 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k202 : c 22 = 1 → c 33 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k203 : c 22 = 1 → c 35 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k204 : c 22 = 1 → c 38 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k205 : c 22 = 1 → c 42 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k206 : c 22 = 1 → c 46 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k207 : c 23 = 1 → c 29 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k208 : c 23 = 2 → c 29 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k209 : c 24 = 0 → c 37 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k210 : c 24 = 1 → c 37 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k211 : c 24 = 2 → c 37 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k212 : c 24 = 0 → c 48 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k213 : c 24 = 1 → c 48 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k214 : c 24 = 2 → c 48 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k215 : c 24 = 0 → c 49 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k216 : c 24 = 1 → c 49 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k217 : c 24 = 2 → c 49 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k218 : c 25 = 0 → c 34 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k219 : c 25 = 2 → c 34 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k220 : c 26 = 0 → c 34 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k221 : c 26 = 1 → c 34 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k222 : c 26 = 2 → c 34 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k223 : c 26 = 0 → c 46 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k224 : c 26 = 2 → c 46 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k225 : c 27 = 0 → c 29 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k226 : c 27 = 1 → c 29 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k227 : c 27 = 2 → c 29 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k228 : c 27 = 0 → c 46 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k229 : c 27 = 2 → c 46 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k230 : c 29 = 0 → c 35 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k231 : c 29 = 2 → c 35 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k232 : c 30 = 0 → c 40 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k233 : c 30 = 1 → c 40 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k234 : c 30 = 2 → c 40 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k235 : c 31 = 0 → c 43 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k236 : c 31 = 1 → c 43 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k237 : c 31 = 2 → c 43 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k238 : c 32 = 0 → c 34 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k239 : c 32 = 1 → c 34 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k240 : c 32 = 2 → c 34 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k241 : c 32 = 0 → c 38 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k242 : c 32 = 2 → c 38 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k243 : c 36 = 0 → c 41 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k244 : c 36 = 1 → c 41 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k245 : c 36 = 2 → c 41 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k246 : c 36 = 0 → c 44 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k247 : c 36 = 1 → c 44 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k248 : c 36 = 2 → c 44 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k249 : c 36 = 0 → c 45 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k250 : c 36 = 1 → c 45 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k251 : c 36 = 2 → c 45 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k252 : c 39 = 0 → c 40 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k253 : c 39 = 1 → c 40 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k254 : c 39 = 2 → c 40 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k255 : c 39 = 0 → c 48 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k256 : c 39 = 1 → c 48 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k257 : c 39 = 2 → c 48 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k258 : c 40 = 0 → c 45 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k259 : c 40 = 1 → c 45 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k260 : c 40 = 2 → c 45 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k261 : c 41 = 0 → c 48 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k262 : c 41 = 1 → c 48 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k263 : c 41 = 2 → c 48 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k264 : c 41 = 0 → c 49 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k265 : c 41 = 1 → c 49 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k266 : c 41 = 2 → c 49 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k267 : c 43 = 0 → c 45 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k268 : c 43 = 1 → c 45 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k269 : c 43 = 2 → c 45 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k270 : c 45 = 0 → c 48 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k271 : c 45 = 1 → c 48 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k272 : c 45 = 2 → c 48 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k273 : c 1 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k72 a0 p0
  have k274 : c 2 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k77 a0 p0
  have k275 : c 4 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k89 a0 p0
  have k276 : c 5 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k93 a0 p0
  have k277 : c 23 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k132 p0 a0
  have k278 : c 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k151 a0 p0
  have k279 : c 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k183 a0 p0
  have k280 : c 25 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k201 p0 a0
  have k281 : c 33 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k202 p0 a0
  have k282 : c 35 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k203 p0 a0
  have k283 : c 38 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k204 p0 a0
  have k284 : c 42 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k205 p0 a0
  have k285 : c 46 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k206 p0 a0
  have k286 : c 29 = 1 → c 27 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k226 hu a0
    let p1 := of_not_ne (fun hu => k34 hu p0 a1)
    let p2 := fun hu => k74 hu p1
    let p3 := fun hu => k273 hu
    let p4 := fun hu => k277 hu
    let p5 := fun hu => k207 hu a0
    let p6 := of_not_ne (fun hu => k28 p4 p5 hu)
    let p7 := fun hu => k73 hu p6
    k3 p2 p3 p7
  have k287 : c 10 = 2 → c 15 ≠ 2 → c 21 ≠ 1 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k135 a0 hu
    let p1 := of_not_ne (fun hu => k26 hu a2 p0)
    let p2 := fun hu => k160 hu p1
    let p3 := fun hu => k99 hu a0
    let p4 := of_not_ne (fun hu => k8 a3 hu p3)
    let p5 := fun hu => k102 p4 hu
    k18 p2 p5 a1
  have k288 : c 10 = 1 → c 37 ≠ 1 → c 6 ≠ 0 → c 24 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k137 a0 hu
    let p1 := of_not_ne (fun hu => k29 hu p0 a3)
    let p2 := fun hu => k209 p1 hu
    let p3 := fun hu => k98 hu a0
    let p4 := of_not_ne (fun hu => k8 a2 p3 hu)
    let p5 := fun hu => k107 p4 hu
    k47 p2 a1 p5
  have k289 : c 34 = 0 → c 26 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k220 hu a0
    let p1 := of_not_ne (fun hu => k32 p0 hu a1)
    let p2 := fun hu => k81 hu p1
    let p3 := fun hu => k78 hu a0
    let p4 := fun hu => k274 hu
    let p5 := of_not_ne (fun hu => k4 p3 p4 hu)
    let p6 := fun hu => k76 p5 hu
    k5 a2 p2 p6
  have k290 : c 32 = 0 → c 16 ≠ 2 → c 17 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k174 hu a0
    let p1 := of_not_ne (fun hu => k20 p0 hu a1)
    let p2 := fun hu => k170 p1 hu
    let p3 := fun hu => k241 a0 hu
    let p4 := fun hu => k283 hu
    let p5 := of_not_ne (fun hu => k48 p3 p4 hu)
    let p6 := fun hu => k182 hu p5
    k21 a2 p2 p6
  have k291 : c 32 = 1 → c 16 ≠ 2 → c 34 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k175 hu a0
    let p1 := of_not_ne (fun hu => k20 hu p0 a1)
    let p2 := fun hu => k172 p1 hu
    let p3 := fun hu => k280 hu
    let p4 := fun hu => k239 a0 hu
    let p5 := of_not_ne (fun hu => k43 a2 p4 hu)
    let p6 := fun hu => k219 hu p5
    k31 p2 p3 p6
  have k292 : c 32 = 2 → c 34 ≠ 0 → c 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k276 hu
    let p1 := fun hu => k97 hu a0
    let p2 := of_not_ne (fun hu => k7 hu p0 p1)
    let p3 := fun hu => k94 p2 hu
    let p4 := fun hu => k240 a0 hu
    let p5 := of_not_ne (fun hu => k43 a1 hu p4)
    let p6 := fun hu => k221 hu p5
    k32 p3 p6 a2
  have k293 : c 16 = 2 → c 6 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k284 hu
    let p1 := fun hu => k178 a0 hu
    let p2 := of_not_ne (fun hu => k54 hu p0 p1)
    let p3 := fun hu => k70 hu p2
    let p4 := fun hu => k66 hu a1
    let p5 := of_not_ne (fun hu => k2 p3 hu p4)
    let p6 := fun hu => k279 hu
    let p7 := fun hu => k105 a1 hu
    let p8 := of_not_ne (fun hu => k22 hu p6 p7)
    let p9 := fun hu => k179 hu p8
    let p10 := fun hu => k171 a0 hu
    let p11 := of_not_ne (fun hu => k21 p9 hu p10)
    k67 p5 p11
  have k294 : c 6 = 2 → c 32 ≠ 2 → c 34 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k293 hu a0
    let p1 := fun hu => k279 hu
    let p2 := fun hu => k105 a0 hu
    let p3 := of_not_ne (fun hu => k22 hu p1 p2)
    let p4 := fun hu => k179 hu p3
    let p5 := fun hu => k290 hu p0 p4
    let p6 := fun hu => k291 hu p0 a2
    k40 p5 p6 a1
  have k295 : c 7 = 1 → c 30 ≠ 2 → c 20 ≠ 0 → c 40 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k118 a0 hu
    let p1 := of_not_ne (fun hu => k36 hu p0 a1)
    let p2 := fun hu => k232 p1 hu
    let p3 := fun hu => k115 a0 hu
    let p4 := of_not_ne (fun hu => k25 a2 p3 hu)
    let p5 := fun hu => k194 p4 hu
    k51 p2 a3 p5
  have k296 : c 44 = 0 → c 21 ≠ 2 → c 19 ≠ 0 → c 11 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k198 hu a0
    let p1 := of_not_ne (fun hu => k26 p0 hu a1)
    let p2 := fun hu => k185 hu p1
    let p3 := fun hu => k148 hu a0
    let p4 := of_not_ne (fun hu => k15 p3 a3 hu)
    let p5 := fun hu => k147 p4 hu
    k23 a2 p2 p5
  have k297 : c 30 = 0 → c 11 ≠ 1 → c 36 ≠ 0 → c 10 ≠ 1 → c 6 ≠ 0 → c 44 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k139 hu a0
    let p1 := of_not_ne (fun hu => k13 p0 a3 hu)
    let p2 := fun hu => k135 p1 hu
    let p3 := fun hu => k187 hu a0
    let p4 := fun hu => k296 hu p2 p3 a1
    let p5 := of_not_ne (fun hu => k57 p4 hu a5)
    let p6 := fun hu => k199 hu p5
    let p7 := of_not_ne (fun hu => k287 p1 hu p6 a4)
    let p8 := fun hu => k247 hu p5
    let p9 := of_not_ne (fun hu => k45 a2 p8 hu)
    k165 p7 p9
  have k298 : c 30 = 2 → c 40 ≠ 0 → c 10 ≠ 1 → c 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k141 hu a0
    let p1 := of_not_ne (fun hu => k13 hu a2 p0)
    let p2 := fun hu => k142 p1 hu
    let p3 := fun hu => k234 a0 hu
    let p4 := of_not_ne (fun hu => k51 a1 hu p3)
    let p5 := fun hu => k253 hu p4
    k49 p2 p5 a3
  have k299 : c 30 = 1 → c 43 ≠ 0 → c 40 ≠ 0 → c 31 ≠ 1 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k118 hu a0
    let p1 := of_not_ne (fun hu => k10 hu p0 a4)
    let p2 := fun hu => k114 p1 hu
    let p3 := fun hu => k233 a0 hu
    let p4 := of_not_ne (fun hu => k51 a2 p3 hu)
    let p5 := fun hu => k194 hu p4
    let p6 := of_not_ne (fun hu => k25 p2 hu p5)
    let p7 := fun hu => k196 p6 hu
    let p8 := fun hu => k120 p1 hu
    let p9 := of_not_ne (fun hu => k39 p8 a3 hu)
    let p10 := fun hu => k237 p9 hu
    k55 a1 p7 p10
  have k300 : c 16 = 0 → c 6 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k64 hu a1
    let p1 := fun hu => k177 a0 hu
    let p2 := fun hu => k284 hu
    let p3 := of_not_ne (fun hu => k54 p1 p2 hu)
    let p4 := fun hu => k71 hu p3
    let p5 := of_not_ne (fun hu => k2 p0 hu p4)
    let p6 := fun hu => k169 a0 hu
    let p7 := fun hu => k104 a1 hu
    let p8 := fun hu => k279 hu
    let p9 := of_not_ne (fun hu => k22 p7 p8 hu)
    let p10 := fun hu => k180 hu p9
    let p11 := of_not_ne (fun hu => k21 p6 hu p10)
    k67 p5 p11
  have k301 : c 16 = 1 → c 32 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k170 a0 hu
    let p1 := of_not_ne (fun hu => k21 hu p0 a2)
    let p2 := fun hu => k181 p1 hu
    let p3 := fun hu => k283 hu
    let p4 := fun hu => k175 a0 hu
    let p5 := of_not_ne (fun hu => k40 a1 p4 hu)
    let p6 := fun hu => k242 p5 hu
    k48 p2 p3 p6
  have k302 : c 30 = 0 → c 6 ≠ 0 → c 44 ≠ 2 → c 45 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k117 hu a0
    let p1 := fun hu => k128 hu a4
    let p2 := of_not_ne (fun hu => k10 p0 hu p1)
    let p3 := fun hu => k38 a0 hu
    let p4 := fun hu => k109 p2 hu
    let p5 := fun hu => k124 p2 hu
    let p6 := fun hu => k217 hu a4
    let p7 := fun hu => k288 hu p5 a1 p6
    let p8 := of_not_ne (fun hu => k297 a0 p4 hu p7 a1 a2)
    let p9 := fun hu => k249 p8 hu
    let p10 := of_not_ne (fun hu => k58 p9 hu a3)
    let p11 := fun hu => k259 hu p10
    let p12 := of_not_ne (fun hu => k295 p2 p3 hu p11)
    let p13 := fun hu => k195 p12 hu
    let p14 := fun hu => k268 hu p10
    let p15 := fun hu => k139 hu a0
    let p16 := of_not_ne (fun hu => k13 p15 p7 hu)
    let p17 := fun hu => k246 p8 hu
    let p18 := of_not_ne (fun hu => k57 p17 hu a2)
    let p19 := fun hu => k199 hu p18
    let p20 := of_not_ne (fun hu => k287 p16 hu p19 a1)
    let p21 := fun hu => k168 p20 hu
    k55 p13 p14 p21
  have k303 : c 10 = 0 → c 37 ≠ 0 → c 21 ≠ 1 → c 15 ≠ 0 → c 6 ≠ 0 → c 24 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k133 a0 hu
    let p1 := of_not_ne (fun hu => k26 p0 a2 hu)
    let p2 := fun hu => k162 hu p1
    let p3 := of_not_ne (fun hu => k18 a3 hu p2)
    let p4 := fun hu => k102 hu p3
    let p5 := fun hu => k136 a0 hu
    let p6 := of_not_ne (fun hu => k29 p5 hu a5)
    let p7 := fun hu => k210 p6 hu
    let p8 := of_not_ne (fun hu => k47 a1 p7 hu)
    let p9 := fun hu => k107 hu p8
    k8 a4 p4 p9
  have k304 : c 15 = 2 → c 30 = 1 → c 36 ≠ 0 → c 45 ≠ 2 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k165 a0 hu
    let p1 := of_not_ne (fun hu => k45 a2 hu p0)
    let p2 := fun hu => k250 p1 hu
    let p3 := of_not_ne (fun hu => k58 hu p2 a3)
    let p4 := fun hu => k267 hu p3
    let p5 := fun hu => k258 hu p3
    let p6 := of_not_ne (fun hu => k299 a1 p4 p5 hu a4)
    let p7 := fun hu => k168 a0 hu
    let p8 := of_not_ne (fun hu => k55 p4 hu p7)
    k236 p6 p8
  have k305 : c 26 = 2 → c 32 ≠ 2 → c 0 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k280 hu
    let p1 := fun hu => k284 hu
    let p2 := fun hu => k71 a2 hu
    let p3 := of_not_ne (fun hu => k54 hu p1 p2)
    let p4 := fun hu => k177 hu p3
    let p5 := fun hu => k276 hu
    let p6 := fun hu => k95 hu a0
    let p7 := of_not_ne (fun hu => k7 hu p5 p6)
    let p8 := fun hu => k96 p7 hu
    let p9 := fun hu => k68 a2 hu
    let p10 := fun hu => k301 hu p8 p9
    let p11 := of_not_ne (fun hu => k20 p4 p10 hu)
    let p12 := fun hu => k173 p11 hu
    let p13 := of_not_ne (fun hu => k31 hu p0 p12)
    let p14 := of_not_ne (fun hu => k40 p8 hu a1)
    let p15 := fun hu => k239 p14 hu
    let p16 := fun hu => k222 a0 hu
    let p17 := of_not_ne (fun hu => k43 hu p15 p16)
    k218 p13 p17
  have k306 : c 29 = 2 → c 8 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k278 hu
    let p1 := fun hu => k153 hu a0
    let p2 := of_not_ne (fun hu => k16 hu p0 p1)
    let p3 := fun hu => k129 hu p2
    let p4 := fun hu => k277 hu
    let p5 := fun hu => k208 hu a0
    let p6 := of_not_ne (fun hu => k28 p4 hu p5)
    let p7 := fun hu => k130 hu p6
    k12 p3 p7 a1
  have k307 : c 4 = 2 → c 0 ≠ 1 → c 26 ≠ 0 → c 29 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k284 hu
    let p1 := fun hu => k281 hu
    let p2 := fun hu => k92 a0 hu
    let p3 := of_not_ne (fun hu => k42 hu p1 p2)
    let p4 := fun hu => k69 hu p3
    let p5 := of_not_ne (fun hu => k2 p4 a1 hu)
    let p6 := fun hu => k71 p5 hu
    let p7 := of_not_ne (fun hu => k54 hu p0 p6)
    let p8 := fun hu => k177 hu p7
    let p9 := fun hu => k88 a0 hu
    let p10 := fun hu => k306 hu p9
    let p11 := of_not_ne (fun hu => k35 a3 hu p10)
    let p12 := of_not_ne (fun hu => k286 p11 hu)
    let p13 := fun hu => k84 hu p12
    let p14 := of_not_ne (fun hu => k5 a4 hu p13)
    let p15 := fun hu => k81 p14 hu
    let p16 := of_not_ne (fun hu => k32 a2 p15 hu)
    let p17 := of_not_ne (fun hu => k305 p16 hu p5)
    let p18 := fun hu => k41 hu p17
    let p19 := fun hu => k68 p5 hu
    let p20 := fun hu => k301 hu p18 p19
    let p21 := fun hu => k176 hu p17
    k20 p8 p20 p21
  have k308 : c 30 = 1 → c 43 ≠ 0 → c 31 ≠ 1 → c 45 ≠ 2 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k299 a0 a1 hu a2 a4)
    let p1 := fun hu => k258 p0 hu
    let p2 := of_not_ne (fun hu => k58 p1 hu a3)
    let p3 := fun hu => k268 hu p2
    let p4 := fun hu => k118 hu a0
    let p5 := of_not_ne (fun hu => k10 hu p4 a4)
    let p6 := fun hu => k120 p5 hu
    let p7 := of_not_ne (fun hu => k39 p6 a2 hu)
    let p8 := fun hu => k237 p7 hu
    k55 a1 p3 p8
  have k309 : c 43 ≠ 0 → c 31 ≠ 1 → c 10 ≠ 1 → c 30 ≠ 0 → c 48 = 2 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k272 hu a4
    let p1 := fun hu => k308 hu a0 a1 p0 a5
    let p2 := of_not_ne (fun hu => k36 a3 p1 hu)
    let p3 := fun hu => k257 hu a4
    let p4 := of_not_ne (fun hu => k298 p2 hu a2 p3)
    let p5 := fun hu => k258 p4 hu
    let p6 := of_not_ne (fun hu => k58 p5 hu p0)
    let p7 := fun hu => k268 hu p6
    let p8 := of_not_ne (fun hu => k55 a0 p7 hu)
    let p9 := fun hu => k237 hu p8
    let p10 := of_not_ne (fun hu => k39 hu a1 p9)
    let p11 := fun hu => k120 hu p10
    let p12 := fun hu => k192 hu p4
    let p13 := fun hu => k197 hu p8
    let p14 := of_not_ne (fun hu => k25 p12 hu p13)
    let p15 := fun hu => k115 hu p14
    k10 p11 p15 a5
  have k310 : c 26 ≠ 2 → c 3 ≠ 0 → c 6 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k289 hu a0 a1
    let p1 := fun hu => k292 hu p0 a0
    k294 a2 p1 p0
  have k311 : c 6 = 2 → c 8 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k285 hu
    let p1 := fun hu => k282 hu
    let p2 := fun hu => k278 hu
    let p3 := fun hu => k101 a0 hu
    let p4 := of_not_ne (fun hu => k16 hu p2 p3)
    let p5 := fun hu => k152 p4 hu
    let p6 := fun hu => k277 hu
    let p7 := fun hu => k129 hu p4
    let p8 := of_not_ne (fun hu => k12 p7 a1 hu)
    let p9 := fun hu => k131 p8 hu
    let p10 := of_not_ne (fun hu => k28 p6 hu p9)
    let p11 := fun hu => k207 p10 hu
    let p12 := of_not_ne (fun hu => k35 p5 p11 hu)
    let p13 := fun hu => k231 p12 hu
    let p14 := of_not_ne (fun hu => k44 hu p1 p13)
    let p15 := fun hu => k85 hu p14
    let p16 := of_not_ne (fun hu => k310 hu p15 a0)
    let p17 := fun hu => k224 p16 hu
    let p18 := of_not_ne (fun hu => k60 hu p0 p17)
    let p19 := fun hu => k228 hu p18
    let p20 := fun hu => k82 hu p16
    let p21 := of_not_ne (fun hu => k5 p15 hu p20)
    let p22 := fun hu => k83 p21 hu
    let p23 := fun hu => k227 hu p12
    k34 p19 p22 p23
  have k312 : c 26 = 2 → c 6 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k280 hu
    let p1 := fun hu => k300 hu a1
    let p2 := fun hu => k276 hu
    let p3 := fun hu => k95 hu a0
    let p4 := of_not_ne (fun hu => k7 hu p2 p3)
    let p5 := fun hu => k96 p4 hu
    let p6 := fun hu => k104 a1 hu
    let p7 := fun hu => k279 hu
    let p8 := of_not_ne (fun hu => k22 p6 p7 hu)
    let p9 := fun hu => k180 hu p8
    let p10 := fun hu => k301 hu p5 p9
    let p11 := of_not_ne (fun hu => k20 p1 p10 hu)
    let p12 := fun hu => k173 p11 hu
    let p13 := of_not_ne (fun hu => k31 hu p0 p12)
    let p14 := fun hu => k218 p13 hu
    let p15 := fun hu => k176 p11 hu
    let p16 := of_not_ne (fun hu => k40 p5 hu p15)
    let p17 := fun hu => k239 p16 hu
    let p18 := fun hu => k222 a0 hu
    k43 p14 p17 p18
  have k313 : c 3 = 1 → c 26 ≠ 2 → c 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k83 a0 hu
    let p1 := fun hu => k81 a0 hu
    let p2 := of_not_ne (fun hu => k32 hu p1 a1)
    let p3 := fun hu => k223 p2 hu
    let p4 := fun hu => k285 hu
    let p5 := of_not_ne (fun hu => k60 p3 p4 hu)
    let p6 := fun hu => k229 hu p5
    let p7 := of_not_ne (fun hu => k34 hu p0 p6)
    let p8 := fun hu => k286 hu p6
    let p9 := of_not_ne (fun hu => k35 hu p8 a2)
    k225 p7 p9
  have k314 : c 6 = 0 → c 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k300 hu a0
    let p1 := fun hu => k312 hu a0
    let p2 := fun hu => k231 hu a1
    let p3 := fun hu => k313 hu p1 p2
    let p4 := fun hu => k86 hu a1
    let p5 := of_not_ne (fun hu => k5 hu p3 p4)
    let p6 := fun hu => k80 p5 hu
    let p7 := of_not_ne (fun hu => k32 p6 hu p1)
    let p8 := fun hu => k221 p7 hu
    let p9 := fun hu => k75 hu p5
    let p10 := fun hu => k274 hu
    let p11 := of_not_ne (fun hu => k4 p9 p10 hu)
    let p12 := fun hu => k79 p11 hu
    let p13 := of_not_ne (fun hu => k43 hu p8 p12)
    let p14 := fun hu => k238 hu p13
    let p15 := fun hu => k104 a0 hu
    let p16 := fun hu => k279 hu
    let p17 := of_not_ne (fun hu => k22 p15 p16 hu)
    let p18 := fun hu => k180 hu p17
    let p19 := fun hu => k301 hu p14 p18
    let p20 := of_not_ne (fun hu => k20 p0 p19 hu)
    let p21 := fun hu => k218 hu p13
    let p22 := fun hu => k280 hu
    let p23 := of_not_ne (fun hu => k31 p21 p22 hu)
    k173 p20 p23
  have k315 : c 6 ≠ 0 → c 31 ≠ 1 → c 10 = 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k275 hu
    let p1 := fun hu => k98 hu a2
    let p2 := of_not_ne (fun hu => k8 a0 p1 hu)
    let p3 := of_not_ne (fun hu => k311 p2 hu)
    let p4 := fun hu => k87 hu p3
    let p5 := of_not_ne (fun hu => k6 p0 p4 hu)
    let p6 := fun hu => k217 hu a3
    let p7 := of_not_ne (fun hu => k288 a2 hu a0 p6)
    let p8 := fun hu => k124 hu p7
    let p9 := fun hu => k128 hu a3
    let p10 := of_not_ne (fun hu => k10 hu p8 p9)
    let p11 := fun hu => k120 p10 hu
    let p12 := of_not_ne (fun hu => k39 p11 a1 hu)
    k91 p5 p12
  have k316 : c 6 = 0 → False := fun a0 =>
    let p0 := fun hu => k282 hu
    let p1 := fun hu => k314 a0 hu
    let p2 := of_not_ne (fun hu => k44 hu p0 p1)
    let p3 := fun hu => k230 hu p2
    let p4 := fun hu => k100 a0 hu
    let p5 := fun hu => k278 hu
    let p6 := of_not_ne (fun hu => k16 p4 p5 hu)
    let p7 := fun hu => k153 p6 hu
    let p8 := of_not_ne (fun hu => k35 p3 hu p7)
    let p9 := fun hu => k85 hu p2
    let p10 := fun hu => k312 hu a0
    let p11 := fun hu => k313 hu p10 p7
    let p12 := of_not_ne (fun hu => k5 p9 p11 hu)
    let p13 := fun hu => k84 p12 hu
    k286 p8 p13
  have k317 : c 40 = 1 → c 20 ≠ 0 → c 43 ≠ 1 → c 45 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k259 a0 hu
    let p1 := of_not_ne (fun hu => k58 hu p0 a3)
    let p2 := fun hu => k267 hu p1
    let p3 := fun hu => k193 hu a0
    let p4 := of_not_ne (fun hu => k25 a1 p3 hu)
    let p5 := fun hu => k197 p4 hu
    k55 p2 a2 p5
  have k318 : c 10 = 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k316 hu
    let p1 := of_not_ne (fun hu => k315 p0 hu a0 a2)
    let p2 := fun hu => k121 hu p1
    let p3 := fun hu => k128 hu a2
    let p4 := of_not_ne (fun hu => k10 hu p2 p3)
    let p5 := fun hu => k117 p4 hu
    let p6 := fun hu => k140 a0 hu
    let p7 := of_not_ne (fun hu => k36 p5 p6 hu)
    let p8 := fun hu => k143 a0 hu
    let p9 := fun hu => k257 hu a1
    let p10 := of_not_ne (fun hu => k49 hu p8 p9)
    let p11 := fun hu => k252 p10 hu
    let p12 := fun hu => k114 p4 hu
    let p13 := fun hu => k236 p1 hu
    let p14 := fun hu => k272 hu a1
    let p15 := fun hu => k317 hu p12 p13 p14
    let p16 := of_not_ne (fun hu => k51 p11 p15 hu)
    k234 p7 p16
  have k319 : c 37 = 1 → c 10 ≠ 1 → c 24 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k210 hu a0
    let p1 := of_not_ne (fun hu => k29 hu p0 a2)
    let p2 := fun hu => k136 hu p1
    let p3 := fun hu => k316 hu
    let p4 := fun hu => k106 hu a0
    let p5 := of_not_ne (fun hu => k8 p3 p4 hu)
    let p6 := fun hu => k99 p5 hu
    k13 p2 a1 p6
  have k320 : c 35 = 0 → c 0 ≠ 1 → c 4 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k85 hu a0
    let p1 := fun hu => k230 hu a0
    let p2 := of_not_ne (fun hu => k307 a2 a1 hu p1 p0)
    let p3 := fun hu => k33 p2 hu
    let p4 := fun hu => k88 a2 hu
    let p5 := fun hu => k306 hu p4
    let p6 := fun hu => k313 hu p3 p5
    let p7 := of_not_ne (fun hu => k5 p0 p6 hu)
    let p8 := of_not_ne (fun hu => k35 p1 hu p5)
    let p9 := of_not_ne (fun hu => k286 p8 hu)
    k84 p7 p9
  have k321 : c 32 = 2 → c 0 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k41 hu a0
    let p1 := fun hu => k68 a1 hu
    let p2 := fun hu => k301 hu p0 p1
    let p3 := fun hu => k176 hu a0
    let p4 := of_not_ne (fun hu => k20 hu p2 p3)
    let p5 := fun hu => k284 hu
    let p6 := fun hu => k71 a1 hu
    let p7 := of_not_ne (fun hu => k54 hu p5 p6)
    k177 p4 p7
  have k322 : c 31 = 1 → c 37 ≠ 1 → c 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k284 hu
    let p1 := fun hu => k281 hu
    let p2 := fun hu => k275 hu
    let p3 := fun hu => k90 hu a0
    let p4 := of_not_ne (fun hu => k6 p2 p3 hu)
    let p5 := fun hu => k92 p4 hu
    let p6 := of_not_ne (fun hu => k42 hu p1 p5)
    let p7 := fun hu => k69 hu p6
    let p8 := fun hu => k316 hu
    let p9 := fun hu => k121 hu a0
    let p10 := of_not_ne (fun hu => k10 hu p9 a2)
    let p11 := fun hu => k123 p10 hu
    let p12 := of_not_ne (fun hu => k47 p11 a1 hu)
    let p13 := fun hu => k107 hu p12
    let p14 := of_not_ne (fun hu => k8 p8 hu p13)
    let p15 := fun hu => k65 hu p14
    let p16 := of_not_ne (fun hu => k2 p7 p15 hu)
    let p17 := fun hu => k71 p16 hu
    let p18 := of_not_ne (fun hu => k54 hu p0 p17)
    let p19 := fun hu => k177 hu p18
    let p20 := fun hu => k321 hu p16
    let p21 := fun hu => k305 hu p20 p16
    let p22 := fun hu => k88 p4 hu
    let p23 := fun hu => k306 hu p22
    let p24 := fun hu => k313 hu p21 p23
    let p25 := fun hu => k320 hu p15 p4
    let p26 := fun hu => k282 hu
    let p27 := of_not_ne (fun hu => k44 p25 p26 hu)
    let p28 := fun hu => k86 hu p27
    let p29 := of_not_ne (fun hu => k5 hu p24 p28)
    let p30 := fun hu => k80 p29 hu
    let p31 := of_not_ne (fun hu => k32 p30 hu p21)
    let p32 := fun hu => k221 p31 hu
    let p33 := fun hu => k75 hu p29
    let p34 := fun hu => k274 hu
    let p35 := of_not_ne (fun hu => k4 p33 p34 hu)
    let p36 := fun hu => k79 p35 hu
    let p37 := of_not_ne (fun hu => k43 hu p32 p36)
    let p38 := fun hu => k238 hu p37
    let p39 := fun hu => k68 p16 hu
    let p40 := fun hu => k301 hu p38 p39
    let p41 := of_not_ne (fun hu => k20 p19 p40 hu)
    let p42 := fun hu => k218 hu p37
    let p43 := fun hu => k280 hu
    let p44 := of_not_ne (fun hu => k31 p42 p43 hu)
    k173 p41 p44
  have k323 : c 7 = 0 → c 15 ≠ 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k318 hu a2 a3
    let p1 := fun hu => k214 hu a2
    let p2 := fun hu => k319 hu p0 p1
    let p3 := fun hu => k11 a0 hu
    let p4 := fun hu => k322 hu p2 p3
    let p5 := fun hu => k117 a0 hu
    let p6 := of_not_ne (fun hu => k309 hu p4 p0 p5 a2 p3)
    let p7 := fun hu => k267 p6 hu
    let p8 := fun hu => k272 hu a2
    let p9 := of_not_ne (fun hu => k58 p7 hu p8)
    let p10 := fun hu => k250 hu p9
    let p11 := fun hu => k166 hu p6
    let p12 := of_not_ne (fun hu => k18 p11 a1 hu)
    let p13 := fun hu => k165 p12 hu
    let p14 := of_not_ne (fun hu => k45 hu p10 p13)
    let p15 := fun hu => k246 p14 hu
    let p16 := fun hu => k111 a0 hu
    let p17 := fun hu => k243 p14 hu
    let p18 := fun hu => k263 hu a2
    let p19 := of_not_ne (fun hu => k53 p17 hu p18)
    let p20 := fun hu => k155 hu p19
    let p21 := of_not_ne (fun hu => k17 p16 p20 hu)
    let p22 := fun hu => k159 p21 hu
    let p23 := of_not_ne (fun hu => k57 p15 hu p22)
    let p24 := fun hu => k199 hu p23
    let p25 := fun hu => k162 p12 hu
    let p26 := of_not_ne (fun hu => k26 hu p24 p25)
    let p27 := fun hu => k184 hu p26
    let p28 := fun hu => k108 a0 hu
    let p29 := fun hu => k149 hu p23
    let p30 := of_not_ne (fun hu => k15 p28 p29 hu)
    let p31 := fun hu => k147 p30 hu
    let p32 := of_not_ne (fun hu => k23 p27 hu p31)
    let p33 := fun hu => k123 a0 hu
    let p34 := fun hu => k316 hu
    let p35 := fun hu => k303 hu p33 p24 p11 p34 p1
    let p36 := of_not_ne (fun hu => k13 p35 p0 hu)
    let p37 := fun hu => k141 p36 hu
    let p38 := of_not_ne (fun hu => k36 p5 hu p37)
    k188 p32 p38
  have k324 : c 30 ≠ 2 → c 7 = 1 → c 15 ≠ 1 → c 45 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k112 a1 hu
    let p1 := fun hu => k118 a1 hu
    let p2 := of_not_ne (fun hu => k36 hu p1 a0)
    let p3 := fun hu => k316 hu
    let p4 := of_not_ne (fun hu => k302 p2 p3 hu a3 a4)
    let p5 := fun hu => k159 hu p4
    let p6 := of_not_ne (fun hu => k17 hu p0 p5)
    let p7 := fun hu => k154 p6 hu
    let p8 := fun hu => k266 hu a4
    let p9 := of_not_ne (fun hu => k53 p7 hu p8)
    let p10 := fun hu => k244 hu p9
    let p11 := fun hu => k248 hu p4
    let p12 := of_not_ne (fun hu => k45 hu p10 p11)
    let p13 := fun hu => k249 p12 hu
    let p14 := of_not_ne (fun hu => k58 p13 hu a3)
    let p15 := fun hu => k259 hu p14
    let p16 := of_not_ne (fun hu => k295 a1 a0 hu p15)
    let p17 := fun hu => k268 hu p14
    let p18 := fun hu => k163 hu p12
    let p19 := of_not_ne (fun hu => k18 p18 a2 hu)
    let p20 := fun hu => k168 p19 hu
    let p21 := of_not_ne (fun hu => k55 hu p17 p20)
    k195 p16 p21
  have k325 : c 15 ≠ 1 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k318 hu a1 a2
    let p1 := fun hu => k323 hu a0 a1 a2
    let p2 := fun hu => k128 hu a2
    let p3 := of_not_ne (fun hu => k10 p1 hu p2)
    let p4 := fun hu => k272 hu a1
    let p5 := of_not_ne (fun hu => k324 hu p3 a0 p4 a2)
    let p6 := fun hu => k141 hu p5
    let p7 := of_not_ne (fun hu => k13 hu p0 p6)
    let p8 := fun hu => k142 p7 hu
    let p9 := fun hu => k257 hu a1
    let p10 := of_not_ne (fun hu => k49 p8 hu p9)
    let p11 := fun hu => k191 hu p10
    let p12 := fun hu => k189 hu p5
    let p13 := of_not_ne (fun hu => k23 hu p11 p12)
    let p14 := fun hu => k145 hu p13
    let p15 := fun hu => k109 p3 hu
    let p16 := of_not_ne (fun hu => k15 p14 p15 hu)
    let p17 := of_not_ne (fun hu => k298 p5 hu p0 p9)
    let p18 := fun hu => k258 p17 hu
    let p19 := of_not_ne (fun hu => k58 p18 hu p4)
    let p20 := fun hu => k250 hu p19
    let p21 := fun hu => k214 hu a1
    let p22 := fun hu => k319 hu p0 p21
    let p23 := fun hu => k322 hu p22 p2
    let p24 := fun hu => k38 hu p5
    let p25 := of_not_ne (fun hu => k309 hu p23 p0 p24 a1 p2)
    let p26 := fun hu => k166 hu p25
    let p27 := of_not_ne (fun hu => k18 p26 a0 hu)
    let p28 := fun hu => k165 p27 hu
    let p29 := of_not_ne (fun hu => k45 hu p20 p28)
    let p30 := fun hu => k246 p29 hu
    let p31 := fun hu => k133 p7 hu
    let p32 := fun hu => k162 p27 hu
    let p33 := of_not_ne (fun hu => k26 p31 hu p32)
    let p34 := fun hu => k199 p33 hu
    let p35 := of_not_ne (fun hu => k57 p30 p34 hu)
    k150 p16 p35
  have k326 : c 48 = 2 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k275 hu
    let p1 := fun hu => k316 hu
    let p2 := of_not_ne (fun hu => k325 hu a0 a1)
    let p3 := fun hu => k102 hu p2
    let p4 := of_not_ne (fun hu => k8 p1 p3 hu)
    let p5 := of_not_ne (fun hu => k311 p4 hu)
    let p6 := fun hu => k87 hu p5
    let p7 := of_not_ne (fun hu => k6 p0 p6 hu)
    let p8 := fun hu => k318 hu a0 a1
    let p9 := fun hu => k214 hu a0
    let p10 := fun hu => k319 hu p8 p9
    let p11 := fun hu => k128 hu a1
    let p12 := fun hu => k322 hu p10 p11
    let p13 := fun hu => k19 p2 hu
    let p14 := fun hu => k161 p2 hu
    let p15 := fun hu => k287 hu p13 p14 p1
    let p16 := of_not_ne (fun hu => k13 hu p8 p15)
    let p17 := fun hu => k139 p16 hu
    let p18 := of_not_ne (fun hu => k309 hu p12 p8 p17 a0 p11)
    let p19 := fun hu => k235 hu p18
    let p20 := of_not_ne (fun hu => k39 p19 p12 hu)
    k91 p7 p20
  have k327 : c 43 = 0 → c 6 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k235 hu a0
    let p1 := fun hu => k275 hu
    let p2 := of_not_ne (fun hu => k311 a1 hu)
    let p3 := fun hu => k87 hu p2
    let p4 := of_not_ne (fun hu => k6 p1 p3 hu)
    let p5 := fun hu => k91 p4 hu
    let p6 := of_not_ne (fun hu => k39 p0 hu p5)
    let p7 := fun hu => k128 hu a2
    let p8 := of_not_ne (fun hu => k322 p6 hu p7)
    let p9 := fun hu => k210 hu p8
    let p10 := fun hu => k217 hu a2
    let p11 := of_not_ne (fun hu => k29 hu p9 p10)
    let p12 := fun hu => k212 p11 hu
    let p13 := fun hu => k326 hu a2
    let p14 := of_not_ne (fun hu => k61 p12 hu p13)
    let p15 := fun hu => k262 hu p14
    let p16 := fun hu => k266 hu a2
    let p17 := of_not_ne (fun hu => k53 hu p15 p16)
    let p18 := fun hu => k243 hu p17
    let p19 := fun hu => k166 hu a0
    let p20 := fun hu => k103 a1 hu
    let p21 := of_not_ne (fun hu => k18 p19 hu p20)
    let p22 := fun hu => k164 p21 hu
    let p23 := fun hu => k267 a0 hu
    let p24 := fun hu => k271 hu p14
    let p25 := of_not_ne (fun hu => k58 p23 p24 hu)
    let p26 := fun hu => k251 hu p25
    k45 p18 p22 p26
  have k328 : c 31 = 1 → c 45 ≠ 2 → c 43 ≠ 1 → c 30 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k121 hu a0
    let p1 := fun hu => k128 hu a4
    let p2 := of_not_ne (fun hu => k10 hu p0 p1)
    let p3 := fun hu => k114 p2 hu
    let p4 := fun hu => k317 hu p3 a2 a1
    let p5 := of_not_ne (fun hu => k322 a0 hu p1)
    let p6 := fun hu => k217 hu a4
    let p7 := of_not_ne (fun hu => k319 p5 hu p6)
    let p8 := fun hu => k140 p7 hu
    let p9 := of_not_ne (fun hu => k36 a3 p8 hu)
    let p10 := fun hu => k234 p9 hu
    let p11 := of_not_ne (fun hu => k51 hu p4 p10)
    let p12 := fun hu => k210 hu p5
    let p13 := of_not_ne (fun hu => k29 hu p12 p6)
    let p14 := fun hu => k212 p13 hu
    let p15 := fun hu => k326 hu a4
    let p16 := of_not_ne (fun hu => k61 p14 hu p15)
    let p17 := fun hu => k271 hu p16
    let p18 := of_not_ne (fun hu => k58 hu p17 a1)
    k258 p11 p18
  have k329 : c 43 ≠ 1 → c 30 ≠ 0 → c 6 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k9 hu a2
    let p1 := fun hu => k327 hu a2 a3
    let p2 := of_not_ne (fun hu => k55 p1 a0 hu)
    let p3 := fun hu => k269 p2 hu
    let p4 := fun hu => k328 hu p3 a0 a1 a3
    let p5 := fun hu => k315 p0 p4 hu a3
    let p6 := fun hu => k99 a2 hu
    let p7 := of_not_ne (fun hu => k13 hu p5 p6)
    let p8 := fun hu => k136 p7 hu
    let p9 := fun hu => k217 hu a3
    let p10 := of_not_ne (fun hu => k29 p8 hu p9)
    let p11 := fun hu => k213 p10 hu
    let p12 := fun hu => k326 hu a3
    let p13 := of_not_ne (fun hu => k61 hu p11 p12)
    let p14 := fun hu => k270 hu p13
    let p15 := fun hu => k237 hu p2
    let p16 := of_not_ne (fun hu => k39 hu p4 p15)
    let p17 := fun hu => k120 hu p16
    let p18 := fun hu => k128 hu a3
    let p19 := of_not_ne (fun hu => k10 p17 hu p18)
    let p20 := fun hu => k115 p19 hu
    let p21 := fun hu => k197 hu p2
    let p22 := of_not_ne (fun hu => k25 hu p20 p21)
    let p23 := fun hu => k192 p22 hu
    let p24 := fun hu => k308 hu p1 p4 p3 p18
    let p25 := of_not_ne (fun hu => k36 a1 p24 hu)
    let p26 := fun hu => k234 p25 hu
    let p27 := of_not_ne (fun hu => k51 p23 hu p26)
    let p28 := fun hu => k259 p27 hu
    k58 p14 p28 p3
  have k330 : c 43 = 1 → c 6 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k167 hu a0
    let p1 := fun hu => k103 a1 hu
    let p2 := of_not_ne (fun hu => k18 hu p0 p1)
    let p3 := fun hu => k163 p2 hu
    let p4 := fun hu => k9 hu a1
    let p5 := fun hu => k236 hu a0
    let p6 := fun hu => k315 p4 p5 hu a2
    let p7 := fun hu => k99 a1 hu
    let p8 := of_not_ne (fun hu => k13 hu p6 p7)
    let p9 := fun hu => k136 p8 hu
    let p10 := fun hu => k217 hu a2
    let p11 := of_not_ne (fun hu => k29 p9 hu p10)
    let p12 := fun hu => k213 p11 hu
    let p13 := fun hu => k326 hu a2
    let p14 := of_not_ne (fun hu => k61 hu p12 p13)
    let p15 := fun hu => k261 hu p14
    let p16 := fun hu => k266 hu a2
    let p17 := of_not_ne (fun hu => k53 p15 hu p16)
    let p18 := fun hu => k244 hu p17
    let p19 := fun hu => k270 hu p14
    let p20 := fun hu => k268 a0 hu
    let p21 := of_not_ne (fun hu => k58 p19 p20 hu)
    let p22 := fun hu => k251 hu p21
    k45 p3 p18 p22
  have k331 : c 6 = 2 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k330 hu a0 a1
    let p1 := of_not_ne (fun hu => k329 p0 hu a0 a1)
    let p2 := fun hu => k139 hu p1
    let p3 := fun hu => k99 a0 hu
    let p4 := of_not_ne (fun hu => k13 p2 hu p3)
    let p5 := fun hu => k117 hu p1
    let p6 := fun hu => k128 hu a1
    let p7 := of_not_ne (fun hu => k10 p5 hu p6)
    let p8 := fun hu => k124 p7 hu
    let p9 := fun hu => k9 hu a0
    let p10 := fun hu => k217 hu a1
    k288 p4 p8 p9 p10
  have k332 : c 30 = 0 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k232 a0 hu
    let p1 := fun hu => k38 a0 hu
    let p2 := fun hu => k117 hu a0
    let p3 := fun hu => k128 hu a1
    let p4 := of_not_ne (fun hu => k10 p2 hu p3)
    let p5 := fun hu => k316 hu
    let p6 := fun hu => k331 hu a1
    let p7 := of_not_ne (fun hu => k8 p5 hu p6)
    let p8 := fun hu => k102 p7 hu
    let p9 := of_not_ne (fun hu => k324 p1 p4 p8 hu a1)
    let p10 := fun hu => k260 hu p9
    let p11 := of_not_ne (fun hu => k51 p0 hu p10)
    let p12 := fun hu => k253 hu p11
    let p13 := fun hu => k139 hu a0
    let p14 := fun hu => k98 p7 hu
    let p15 := of_not_ne (fun hu => k13 p13 p14 hu)
    let p16 := fun hu => k144 p15 hu
    let p17 := of_not_ne (fun hu => k49 hu p12 p16)
    let p18 := fun hu => k255 p17 hu
    let p19 := fun hu => k326 hu a1
    let p20 := of_not_ne (fun hu => k61 p18 hu p19)
    let p21 := fun hu => k262 hu p20
    let p22 := fun hu => k266 hu a1
    let p23 := of_not_ne (fun hu => k53 hu p21 p22)
    let p24 := fun hu => k154 hu p23
    let p25 := fun hu => k112 p4 hu
    let p26 := of_not_ne (fun hu => k17 p24 p25 hu)
    let p27 := fun hu => k109 p4 hu
    let p28 := fun hu => k243 hu p23
    let p29 := of_not_ne (fun hu => k297 a0 p27 p28 p14 p5 hu)
    k159 p26 p29
  have k333 : c 44 = 1 → c 11 ≠ 0 → c 19 ≠ 1 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k199 hu a0
    let p1 := of_not_ne (fun hu => k26 hu p0 a3)
    let p2 := fun hu => k184 hu p1
    let p3 := fun hu => k149 hu a0
    let p4 := of_not_ne (fun hu => k15 a1 p3 hu)
    let p5 := fun hu => k147 p4 hu
    k23 p2 a2 p5
  have k334 : c 36 = 2 → c 30 = 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k331 hu a2
    let p2 := of_not_ne (fun hu => k8 p0 hu p1)
    let p3 := fun hu => k102 p2 hu
    let p4 := fun hu => k165 hu a0
    let p5 := of_not_ne (fun hu => k18 hu p3 p4)
    let p6 := fun hu => k140 hu a1
    let p7 := fun hu => k217 hu a2
    let p8 := fun hu => k319 hu p6 p7
    let p9 := fun hu => k128 hu a2
    let p10 := fun hu => k322 hu p8 p9
    let p11 := fun hu => k251 a0 hu
    let p12 := of_not_ne (fun hu => k308 a1 hu p10 p11 p9)
    k166 p5 p12
  have k335 : c 36 = 1 → c 10 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k332 hu a2
    let p1 := fun hu => k141 a1 hu
    let p2 := of_not_ne (fun hu => k36 p0 hu p1)
    let p3 := fun hu => k244 a0 hu
    let p4 := fun hu => k266 hu a2
    let p5 := of_not_ne (fun hu => k53 hu p3 p4)
    let p6 := fun hu => k261 p5 hu
    let p7 := fun hu => k326 hu a2
    let p8 := of_not_ne (fun hu => k61 p6 hu p7)
    let p9 := fun hu => k256 hu p8
    let p10 := fun hu => k144 a1 hu
    let p11 := of_not_ne (fun hu => k49 hu p9 p10)
    let p12 := fun hu => k252 p11 hu
    let p13 := fun hu => k14 hu a1
    let p14 := fun hu => k138 a1 hu
    let p15 := fun hu => k319 hu p13 p14
    let p16 := fun hu => k128 hu a2
    let p17 := fun hu => k322 hu p15 p16
    let p18 := of_not_ne (fun hu => k299 p2 hu p12 p17 p16)
    let p19 := fun hu => k166 hu p18
    let p20 := fun hu => k164 hu a0
    let p21 := fun hu => k46 hu a0
    let p22 := fun hu => k233 p2 hu
    let p23 := of_not_ne (fun hu => k51 p12 p22 hu)
    let p24 := fun hu => k260 p23 hu
    let p25 := fun hu => k304 hu p2 p21 p24 p16
    k18 p19 p20 p25
  have k336 : c 10 = 2 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k332 hu a1
    let p1 := fun hu => k141 a0 hu
    let p2 := of_not_ne (fun hu => k36 p0 hu p1)
    let p3 := fun hu => k118 hu p2
    let p4 := fun hu => k128 hu a1
    let p5 := of_not_ne (fun hu => k10 hu p3 p4)
    let p6 := fun hu => k111 p5 hu
    let p7 := fun hu => k335 hu a0 a1
    let p8 := fun hu => k334 hu p2 a1
    let p9 := of_not_ne (fun hu => k45 hu p7 p8)
    let p10 := fun hu => k243 p9 hu
    let p11 := fun hu => k266 hu a1
    let p12 := of_not_ne (fun hu => k53 p10 hu p11)
    let p13 := fun hu => k155 hu p12
    let p14 := fun hu => k246 p9 hu
    let p15 := fun hu => k108 p5 hu
    let p16 := fun hu => k188 hu p2
    let p17 := fun hu => k135 a0 hu
    let p18 := fun hu => k333 hu p15 p16 p17
    let p19 := of_not_ne (fun hu => k57 p14 p18 hu)
    let p20 := fun hu => k159 hu p19
    k17 p6 p13 p20
  have k337 : c 30 = 1 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k140 hu a0
    let p1 := fun hu => k336 hu a1
    let p2 := of_not_ne (fun hu => k13 hu p0 p1)
    let p3 := fun hu => k118 hu a0
    let p4 := fun hu => k128 hu a1
    let p5 := of_not_ne (fun hu => k10 hu p3 p4)
    let p6 := fun hu => k123 p5 hu
    let p7 := fun hu => k136 p2 hu
    let p8 := fun hu => k217 hu a1
    let p9 := of_not_ne (fun hu => k29 p7 hu p8)
    let p10 := fun hu => k213 p9 hu
    let p11 := fun hu => k326 hu a1
    let p12 := of_not_ne (fun hu => k61 hu p10 p11)
    let p13 := fun hu => k261 hu p12
    let p14 := fun hu => k266 hu a1
    let p15 := of_not_ne (fun hu => k53 p13 hu p14)
    let p16 := fun hu => k244 hu p15
    let p17 := fun hu => k334 hu a0 a1
    let p18 := of_not_ne (fun hu => k45 hu p16 p17)
    let p19 := fun hu => k163 hu p18
    let p20 := fun hu => k316 hu
    let p21 := of_not_ne (fun hu => k303 p2 p6 hu p19 p20 p8)
    let p22 := fun hu => k246 p18 hu
    let p23 := fun hu => k111 p5 hu
    let p24 := fun hu => k155 hu p15
    let p25 := of_not_ne (fun hu => k17 p23 p24 hu)
    let p26 := fun hu => k159 p25 hu
    let p27 := of_not_ne (fun hu => k57 p22 hu p26)
    k199 p21 p27
  have k338 : c 36 = 0 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k243 a0 hu
    let p1 := fun hu => k266 hu a1
    let p2 := of_not_ne (fun hu => k53 p0 hu p1)
    let p3 := fun hu => k155 hu p2
    let p4 := fun hu => k246 a0 hu
    let p5 := fun hu => k316 hu
    let p6 := fun hu => k331 hu a1
    let p7 := of_not_ne (fun hu => k8 p5 hu p6)
    let p8 := fun hu => k98 p7 hu
    let p9 := fun hu => k336 hu a1
    let p10 := of_not_ne (fun hu => k13 hu p8 p9)
    let p11 := fun hu => k133 p10 hu
    let p12 := fun hu => k163 hu a0
    let p13 := fun hu => k102 p7 hu
    let p14 := of_not_ne (fun hu => k18 p12 p13 hu)
    let p15 := fun hu => k162 p14 hu
    let p16 := of_not_ne (fun hu => k26 p11 hu p15)
    let p17 := fun hu => k199 p16 hu
    let p18 := of_not_ne (fun hu => k57 p4 p17 hu)
    let p19 := fun hu => k159 hu p18
    let p20 := of_not_ne (fun hu => k17 hu p3 p19)
    let p21 := fun hu => k111 hu p20
    let p22 := fun hu => k185 hu p16
    let p23 := fun hu => k332 hu a1
    let p24 := fun hu => k337 hu a1
    let p25 := of_not_ne (fun hu => k36 p23 p24 hu)
    let p26 := fun hu => k189 hu p25
    let p27 := of_not_ne (fun hu => k23 hu p22 p26)
    let p28 := fun hu => k145 hu p27
    let p29 := fun hu => k150 hu p18
    let p30 := of_not_ne (fun hu => k15 p28 hu p29)
    let p31 := fun hu => k109 hu p30
    let p32 := fun hu => k128 hu a1
    k10 p21 p31 p32
  have k339 : c 49 = 2 → False := fun a0 =>
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k331 hu a0
    let p2 := of_not_ne (fun hu => k8 p0 hu p1)
    let p3 := fun hu => k106 p2 hu
    let p4 := fun hu => k128 hu a0
    let p5 := fun hu => k322 hu p3 p4
    let p6 := fun hu => k102 p2 hu
    let p7 := fun hu => k338 hu a0
    let p8 := fun hu => k98 p2 hu
    let p9 := fun hu => k336 hu a0
    let p10 := of_not_ne (fun hu => k13 hu p8 p9)
    let p11 := fun hu => k136 p10 hu
    let p12 := fun hu => k217 hu a0
    let p13 := of_not_ne (fun hu => k29 p11 hu p12)
    let p14 := fun hu => k213 p13 hu
    let p15 := fun hu => k326 hu a0
    let p16 := of_not_ne (fun hu => k61 hu p14 p15)
    let p17 := fun hu => k261 hu p16
    let p18 := fun hu => k266 hu a0
    let p19 := of_not_ne (fun hu => k53 p17 hu p18)
    let p20 := fun hu => k244 hu p19
    let p21 := of_not_ne (fun hu => k45 p7 p20 hu)
    let p22 := fun hu => k165 hu p21
    let p23 := of_not_ne (fun hu => k18 hu p6 p22)
    let p24 := fun hu => k166 p23 hu
    let p25 := fun hu => k270 hu p16
    let p26 := fun hu => k251 p21 hu
    let p27 := of_not_ne (fun hu => k58 p25 hu p26)
    let p28 := fun hu => k268 hu p27
    let p29 := of_not_ne (fun hu => k55 p24 p28 hu)
    let p30 := fun hu => k237 hu p29
    let p31 := of_not_ne (fun hu => k39 hu p5 p30)
    let p32 := fun hu => k120 hu p31
    let p33 := fun hu => k259 hu p27
    let p34 := fun hu => k332 hu a0
    let p35 := fun hu => k337 hu a0
    let p36 := of_not_ne (fun hu => k36 p34 p35 hu)
    let p37 := fun hu => k234 p36 hu
    let p38 := of_not_ne (fun hu => k51 hu p33 p37)
    let p39 := fun hu => k192 hu p38
    let p40 := fun hu => k197 hu p29
    let p41 := of_not_ne (fun hu => k25 p39 hu p40)
    let p42 := fun hu => k115 hu p41
    k10 p32 p42 p4
  have k340 : c 10 ≠ 1 → c 43 ≠ 0 → c 41 = 1 → c 44 ≠ 2 → c 7 = 1 → c 36 ≠ 0 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k262 a2 hu
    let p1 := fun hu => k121 a4 hu
    let p2 := fun hu => k109 a4 hu
    let p3 := fun hu => k316 hu
    let p4 := fun hu => k297 hu p2 a5 a0 p3 a3
    let p5 := fun hu => k309 a1 p1 a0 p4 hu a6
    let p6 := of_not_ne (fun hu => k61 hu p0 p5)
    let p7 := fun hu => k270 hu p6
    let p8 := fun hu => k244 hu a2
    let p9 := of_not_ne (fun hu => k45 a5 p8 hu)
    let p10 := fun hu => k251 p9 hu
    let p11 := of_not_ne (fun hu => k58 p7 hu p10)
    let p12 := fun hu => k259 hu p11
    let p13 := fun hu => k118 a4 hu
    let p14 := of_not_ne (fun hu => k36 p4 p13 hu)
    let p15 := fun hu => k234 p14 hu
    let p16 := of_not_ne (fun hu => k51 hu p12 p15)
    let p17 := fun hu => k192 hu p16
    let p18 := fun hu => k115 a4 hu
    let p19 := fun hu => k268 hu p11
    let p20 := of_not_ne (fun hu => k55 a1 p19 hu)
    let p21 := fun hu => k197 hu p20
    k25 p17 p18 p21
  have k341 : c 43 ≠ 0 → c 41 = 1 → c 44 ≠ 2 → c 7 = 1 → c 36 ≠ 0 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k262 a1 hu
    let p1 := of_not_ne (fun hu => k340 hu a0 a1 a2 a3 a4 a5)
    let p2 := fun hu => k124 a3 hu
    let p3 := fun hu => k316 hu
    let p4 := of_not_ne (fun hu => k288 p1 p2 p3 hu)
    let p5 := fun hu => k214 p4 hu
    let p6 := of_not_ne (fun hu => k61 hu p0 p5)
    let p7 := fun hu => k270 hu p6
    let p8 := fun hu => k244 hu a1
    let p9 := of_not_ne (fun hu => k45 a4 p8 hu)
    let p10 := fun hu => k251 p9 hu
    let p11 := of_not_ne (fun hu => k58 p7 hu p10)
    let p12 := fun hu => k259 hu p11
    let p13 := fun hu => k255 hu p6
    let p14 := fun hu => k143 p1 hu
    let p15 := of_not_ne (fun hu => k49 p13 p14 hu)
    let p16 := fun hu => k254 p15 hu
    let p17 := of_not_ne (fun hu => k51 hu p12 p16)
    let p18 := fun hu => k192 hu p17
    let p19 := fun hu => k115 a3 hu
    let p20 := fun hu => k268 hu p11
    let p21 := of_not_ne (fun hu => k55 a0 p20 hu)
    let p22 := fun hu => k197 hu p21
    k25 p18 p19 p22
  have k342 : c 41 = 1 → c 44 ≠ 2 → c 7 = 1 → c 36 ≠ 0 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k316 hu
    let p1 := of_not_ne (fun hu => k341 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => k166 hu p1
    let p3 := fun hu => k244 hu a0
    let p4 := of_not_ne (fun hu => k45 a3 p3 hu)
    let p5 := fun hu => k165 hu p4
    let p6 := of_not_ne (fun hu => k18 p2 hu p5)
    let p7 := fun hu => k102 hu p6
    let p8 := of_not_ne (fun hu => k8 p0 p7 hu)
    let p9 := fun hu => k275 hu
    let p10 := fun hu => k235 hu p1
    let p11 := fun hu => k121 a2 hu
    let p12 := of_not_ne (fun hu => k39 p10 p11 hu)
    let p13 := fun hu => k91 hu p12
    let p14 := of_not_ne (fun hu => k6 p9 hu p13)
    let p15 := fun hu => k87 p14 hu
    k311 p8 p15
  have k343 : c 44 ≠ 2 → c 7 = 1 → c 36 ≠ 0 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k112 a1 hu
    let p1 := fun hu => k127 a1 hu
    let p2 := fun hu => k339 hu
    let p3 := of_not_ne (fun hu => k63 hu p1 p2)
    let p4 := fun hu => k264 hu p3
    let p5 := fun hu => k342 hu a0 a1 a2 a3
    let p6 := of_not_ne (fun hu => k53 p4 p5 hu)
    let p7 := fun hu => k156 hu p6
    let p8 := of_not_ne (fun hu => k17 hu p0 p7)
    let p9 := fun hu => k157 p8 hu
    let p10 := fun hu => k245 hu p6
    let p11 := of_not_ne (fun hu => k45 a2 hu p10)
    let p12 := fun hu => k247 p11 hu
    k57 p9 p12 a0
  have k344 : c 30 = 2 → c 10 ≠ 1 → c 19 ≠ 0 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k141 hu a0
    let p1 := of_not_ne (fun hu => k13 hu a1 p0)
    let p2 := fun hu => k133 p1 hu
    let p3 := fun hu => k189 hu a0
    let p4 := of_not_ne (fun hu => k23 a2 hu p3)
    let p5 := fun hu => k185 p4 hu
    k26 p2 p5 a3
  have k345 : c 10 ≠ 1 → c 48 ≠ 2 → c 45 ≠ 1 → c 19 ≠ 0 → c 21 ≠ 2 → c 24 ≠ 0 → c 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k344 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => k36 hu a6 p0)
    let p2 := fun hu => k232 p1 hu
    let p3 := fun hu => k139 hu p1
    let p4 := of_not_ne (fun hu => k13 p3 a0 hu)
    let p5 := fun hu => k138 p4 hu
    let p6 := of_not_ne (fun hu => k29 a5 hu p5)
    let p7 := fun hu => k213 p6 hu
    let p8 := of_not_ne (fun hu => k61 hu p7 a1)
    let p9 := fun hu => k255 hu p8
    let p10 := fun hu => k144 p4 hu
    let p11 := of_not_ne (fun hu => k49 p9 hu p10)
    let p12 := fun hu => k253 p11 hu
    let p13 := fun hu => k270 hu p8
    let p14 := of_not_ne (fun hu => k58 p13 a2 hu)
    let p15 := fun hu => k260 hu p14
    k51 p2 p12 p15
  have k346 : c 7 = 1 → c 36 ≠ 0 → c 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k127 a0 hu
    let p1 := fun hu => k339 hu
    let p2 := of_not_ne (fun hu => k63 hu p0 p1)
    let p3 := fun hu => k264 hu p2
    let p4 := of_not_ne (fun hu => k343 hu a0 a1 a2)
    let p5 := fun hu => k248 hu p4
    let p6 := of_not_ne (fun hu => k45 a1 hu p5)
    let p7 := fun hu => k244 p6 hu
    let p8 := of_not_ne (fun hu => k53 p3 p7 hu)
    let p9 := fun hu => k263 p8 hu
    let p10 := fun hu => k250 p6 hu
    let p11 := fun hu => k109 a0 hu
    let p12 := fun hu => k150 hu p4
    let p13 := of_not_ne (fun hu => k15 hu p11 p12)
    let p14 := fun hu => k145 p13 hu
    let p15 := fun hu => k200 hu p4
    let p16 := fun hu => k215 hu p2
    let p17 := fun hu => k118 a0 hu
    let p18 := of_not_ne (fun hu => k345 hu p9 p10 p14 p15 p16 p17)
    let p19 := fun hu => k134 p18 hu
    let p20 := of_not_ne (fun hu => k26 hu p19 p15)
    let p21 := fun hu => k160 hu p20
    let p22 := fun hu => k164 hu p6
    let p23 := fun hu => k316 hu
    let p24 := fun hu => k98 hu p18
    let p25 := of_not_ne (fun hu => k8 p23 p24 hu)
    let p26 := fun hu => k103 p25 hu
    k18 p21 p22 p26
  have k347 : c 40 ≠ 0 → c 30 = 1 → c 31 ≠ 1 → c 45 ≠ 1 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k299 a1 hu a0 a2 a4)
    let p1 := fun hu => k267 p0 hu
    let p2 := fun hu => k233 a1 hu
    let p3 := of_not_ne (fun hu => k51 a0 p2 hu)
    let p4 := fun hu => k260 p3 hu
    k58 p1 a3 p4
  have k348 : c 6 = 1 → c 39 ≠ 0 → c 48 ≠ 2 → c 7 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k126 a3 hu
    let p1 := fun hu => k339 hu
    let p2 := of_not_ne (fun hu => k63 p0 hu p1)
    let p3 := fun hu => k216 hu p2
    let p4 := fun hu => k123 a3 hu
    let p5 := fun hu => k106 a0 hu
    let p6 := of_not_ne (fun hu => k47 p4 p5 hu)
    let p7 := fun hu => k211 hu p6
    let p8 := of_not_ne (fun hu => k29 hu p3 p7)
    let p9 := fun hu => k212 p8 hu
    let p10 := of_not_ne (fun hu => k61 p9 hu a2)
    let p11 := fun hu => k256 hu p10
    let p12 := fun hu => k136 hu p8
    let p13 := fun hu => k98 a0 hu
    let p14 := of_not_ne (fun hu => k13 p12 p13 hu)
    let p15 := fun hu => k144 p14 hu
    k49 a1 p11 p15
  have k349 : c 6 = 2 → c 43 ≠ 2 → c 15 ≠ 1 → c 31 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k103 a0 hu
    let p1 := of_not_ne (fun hu => k18 hu a2 p0)
    let p2 := fun hu => k166 p1 hu
    let p3 := of_not_ne (fun hu => k55 p2 hu a1)
    let p4 := fun hu => k236 hu p3
    let p5 := fun hu => k275 hu
    let p6 := of_not_ne (fun hu => k311 a0 hu)
    let p7 := fun hu => k87 hu p6
    let p8 := of_not_ne (fun hu => k6 p5 p7 hu)
    let p9 := fun hu => k91 p8 hu
    k39 a3 p4 p9
  have k350 : c 45 = 2 → c 36 = 1 → c 7 = 0 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k117 a2 hu
    let p1 := fun hu => k316 hu
    let p2 := fun hu => k269 hu a0
    let p3 := fun hu => k164 hu a1
    let p4 := fun hu => k120 a2 hu
    let p5 := fun hu => k349 hu p2 p3 p4
    let p6 := of_not_ne (fun hu => k8 p1 hu p5)
    let p7 := fun hu => k272 a0 hu
    let p8 := of_not_ne (fun hu => k348 p6 hu p7 a2)
    let p9 := fun hu => k252 p8 hu
    let p10 := fun hu => k106 p6 hu
    let p11 := fun hu => k322 hu p10 a3
    let p12 := fun hu => k59 hu a0
    let p13 := fun hu => k347 p9 hu p11 p12 a3
    let p14 := fun hu => k98 p6 hu
    let p15 := fun hu => k50 p8 hu
    let p16 := fun hu => k298 hu p9 p14 p15
    k36 p0 p13 p16
  have k351 : c 6 = 1 → c 36 = 1 → c 7 = 0 → c 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k117 a2 hu
    let p1 := fun hu => k250 a1 hu
    let p2 := fun hu => k350 hu a1 a2 a3
    let p3 := of_not_ne (fun hu => k58 hu p1 p2)
    let p4 := fun hu => k267 hu p3
    let p5 := fun hu => k258 hu p3
    let p6 := fun hu => k106 a0 hu
    let p7 := fun hu => k322 hu p6 a3
    let p8 := fun hu => k299 hu p4 p5 p7 a3
    let p9 := of_not_ne (fun hu => k36 p0 p8 hu)
    let p10 := fun hu => k98 a0 hu
    let p11 := fun hu => k309 p4 p7 p10 p0 hu a3
    let p12 := of_not_ne (fun hu => k348 a0 hu p11 a2)
    let p13 := fun hu => k50 p12 hu
    k298 p9 p5 p10 p13
  have k352 : c 36 = 1 → c 7 = 0 → c 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k117 a1 hu
    let p1 := fun hu => k250 a0 hu
    let p2 := fun hu => k350 hu a0 a1 a2
    let p3 := of_not_ne (fun hu => k58 hu p1 p2)
    let p4 := fun hu => k258 hu p3
    let p5 := fun hu => k114 a1 hu
    let p6 := fun hu => k316 hu
    let p7 := fun hu => k351 hu a0 a1 a2
    let p8 := of_not_ne (fun hu => k8 p6 p7 hu)
    let p9 := fun hu => k164 hu a0
    let p10 := fun hu => k120 a1 hu
    let p11 := of_not_ne (fun hu => k349 p8 hu p9 p10)
    let p12 := fun hu => k56 hu p11
    let p13 := fun hu => k317 hu p5 p12 p2
    let p14 := of_not_ne (fun hu => k51 p4 p13 hu)
    let p15 := fun hu => k234 hu p14
    let p16 := of_not_ne (fun hu => k36 p0 hu p15)
    let p17 := fun hu => k140 hu p16
    let p18 := fun hu => k99 p8 hu
    let p19 := of_not_ne (fun hu => k13 hu p17 p18)
    let p20 := fun hu => k142 p19 hu
    let p21 := fun hu => k254 hu p14
    let p22 := of_not_ne (fun hu => k49 p20 hu p21)
    let p23 := fun hu => k270 p3 hu
    let p24 := fun hu => k123 a1 hu
    let p25 := fun hu => k107 p8 hu
    let p26 := of_not_ne (fun hu => k47 p24 hu p25)
    let p27 := of_not_ne (fun hu => k319 p26 p17 hu)
    let p28 := fun hu => k214 p27 hu
    let p29 := of_not_ne (fun hu => k61 p23 hu p28)
    k256 p22 p29
  have k353 : c 40 = 2 → c 37 = 1 → c 10 ≠ 2 → c 48 ≠ 0 → c 30 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k234 hu a0
    let p1 := of_not_ne (fun hu => k36 a4 hu p0)
    let p2 := fun hu => k140 hu p1
    let p3 := of_not_ne (fun hu => k13 hu p2 a2)
    let p4 := fun hu => k142 p3 hu
    let p5 := fun hu => k254 hu a0
    let p6 := of_not_ne (fun hu => k49 p4 hu p5)
    let p7 := of_not_ne (fun hu => k319 a1 p2 hu)
    let p8 := fun hu => k214 p7 hu
    let p9 := of_not_ne (fun hu => k61 a3 hu p8)
    k256 p6 p9
  have k354 : c 6 = 2 → c 48 ≠ 0 → c 45 ≠ 2 → c 37 ≠ 0 → c 31 ≠ 0 → c 30 ≠ 0 → c 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k107 a0 hu
    let p1 := of_not_ne (fun hu => k47 a3 hu p0)
    let p2 := fun hu => k275 hu
    let p3 := of_not_ne (fun hu => k311 a0 hu)
    let p4 := fun hu => k87 hu p3
    let p5 := of_not_ne (fun hu => k6 p2 p4 hu)
    let p6 := fun hu => k91 p5 hu
    let p7 := of_not_ne (fun hu => k39 a4 hu p6)
    let p8 := fun hu => k236 p7 hu
    let p9 := fun hu => k317 hu a6 p8 a2
    let p10 := fun hu => k99 a0 hu
    let p11 := fun hu => k353 hu p1 p10 a1 a5
    let p12 := of_not_ne (fun hu => k51 hu p9 p11)
    let p13 := fun hu => k258 p12 hu
    let p14 := of_not_ne (fun hu => k58 p13 hu a2)
    let p15 := fun hu => k271 p14 hu
    let p16 := of_not_ne (fun hu => k61 a1 p15 hu)
    let p17 := fun hu => k214 hu p16
    let p18 := of_not_ne (fun hu => k319 p1 hu p17)
    let p19 := fun hu => k252 hu p12
    let p20 := fun hu => k257 hu p16
    let p21 := of_not_ne (fun hu => k49 p19 hu p20)
    k143 p18 p21
  have k355 : c 36 ≠ 0 → c 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k346 hu a0 a1
    let p1 := of_not_ne (fun hu => k10 hu p0 a1)
    let p2 := fun hu => k117 p1 hu
    let p3 := fun hu => k316 hu
    let p4 := fun hu => k126 p1 hu
    let p5 := fun hu => k339 hu
    let p6 := of_not_ne (fun hu => k63 p4 hu p5)
    let p7 := fun hu => k265 hu p6
    let p8 := fun hu => k352 hu p1 a1
    let p9 := of_not_ne (fun hu => k45 a0 p8 hu)
    let p10 := fun hu => k245 p9 hu
    let p11 := of_not_ne (fun hu => k53 hu p7 p10)
    let p12 := fun hu => k261 p11 hu
    let p13 := fun hu => k251 p9 hu
    let p14 := fun hu => k123 p1 hu
    let p15 := fun hu => k120 p1 hu
    let p16 := fun hu => k114 p1 hu
    let p17 := fun hu => k354 hu p12 p13 p14 p15 p2 p16
    let p18 := of_not_ne (fun hu => k8 p3 hu p17)
    let p19 := fun hu => k102 p18 hu
    let p20 := fun hu => k165 hu p9
    let p21 := of_not_ne (fun hu => k18 hu p19 p20)
    let p22 := fun hu => k166 p21 hu
    let p23 := fun hu => k106 p18 hu
    let p24 := fun hu => k322 hu p23 a1
    let p25 := fun hu => k308 hu p22 p24 p13 a1
    let p26 := of_not_ne (fun hu => k36 p2 p25 hu)
    let p27 := fun hu => k98 p18 hu
    let p28 := fun hu => k309 p22 p24 p27 p2 hu a1
    let p29 := of_not_ne (fun hu => k348 p18 hu p28 p1)
    let p30 := fun hu => k252 p29 hu
    let p31 := fun hu => k50 p29 hu
    k298 p26 p30 p27 p31
  have k356 : c 39 = 0 → c 40 ≠ 0 → c 19 ≠ 1 → c 48 ≠ 2 → c 30 ≠ 0 → c 45 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k190 hu a0
    let p1 := of_not_ne (fun hu => k23 p0 a2 hu)
    let p2 := fun hu => k189 p1 hu
    let p3 := of_not_ne (fun hu => k36 a4 hu p2)
    let p4 := fun hu => k233 p3 hu
    let p5 := fun hu => k255 a0 hu
    let p6 := of_not_ne (fun hu => k61 p5 hu a3)
    let p7 := fun hu => k271 hu p6
    let p8 := of_not_ne (fun hu => k58 a5 p7 hu)
    let p9 := fun hu => k260 hu p8
    k51 a1 p4 p9
  have k357 : c 6 = 2 → c 19 ≠ 1 → c 21 ≠ 2 → c 30 ≠ 0 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k103 a0 hu
    let p1 := of_not_ne (fun hu => k18 a4 hu p0)
    let p2 := fun hu => k161 p1 hu
    let p3 := of_not_ne (fun hu => k26 hu p2 a2)
    let p4 := fun hu => k133 hu p3
    let p5 := fun hu => k99 a0 hu
    let p6 := of_not_ne (fun hu => k13 p4 hu p5)
    let p7 := fun hu => k140 p6 hu
    let p8 := fun hu => k184 hu p3
    let p9 := of_not_ne (fun hu => k23 p8 a1 hu)
    let p10 := fun hu => k189 p9 hu
    k36 a3 p7 p10
  have k358 : c 7 = 0 → c 36 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k108 a0 hu
    let p2 := fun hu => k246 a1 hu
    let p3 := fun hu => k111 a0 hu
    let p4 := fun hu => k243 a1 hu
    let p5 := fun hu => k126 a0 hu
    let p6 := fun hu => k338 a1 hu
    let p7 := of_not_ne (fun hu => k63 p5 hu p6)
    let p8 := fun hu => k265 hu p7
    let p9 := of_not_ne (fun hu => k53 p4 p8 hu)
    let p10 := fun hu => k156 hu p9
    let p11 := of_not_ne (fun hu => k17 p3 hu p10)
    let p12 := fun hu => k158 p11 hu
    let p13 := of_not_ne (fun hu => k57 p2 p12 hu)
    let p14 := fun hu => k150 hu p13
    let p15 := of_not_ne (fun hu => k15 p1 hu p14)
    let p16 := fun hu => k146 p15 hu
    let p17 := fun hu => k200 hu p13
    let p18 := fun hu => k117 a0 hu
    let p19 := fun hu => k163 hu a1
    let p20 := fun hu => k357 hu p16 p17 p18 p19
    let p21 := of_not_ne (fun hu => k8 p0 hu p20)
    let p22 := fun hu => k263 p9 hu
    let p23 := of_not_ne (fun hu => k348 p21 hu p22 a0)
    let p24 := fun hu => k249 a1 hu
    let p25 := of_not_ne (fun hu => k356 p23 hu p16 p22 p18 p24)
    k252 p23 p25
  have k359 : c 43 = 2 → c 40 ≠ 2 → c 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k355 hu a2)
    let p1 := fun hu => k358 hu p0
    let p2 := of_not_ne (fun hu => k10 p1 hu a2)
    let p3 := fun hu => k115 p2 hu
    let p4 := fun hu => k197 hu a0
    let p5 := of_not_ne (fun hu => k25 hu p3 p4)
    let p6 := fun hu => k192 p5 hu
    let p7 := fun hu => k249 p0 hu
    let p8 := fun hu => k269 a0 hu
    let p9 := of_not_ne (fun hu => k58 p7 hu p8)
    let p10 := fun hu => k259 hu p9
    k51 p6 p10 a1
  have k360 : c 15 = 2 → c 30 = 2 → c 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k103 hu a0
    let p2 := of_not_ne (fun hu => k8 p0 hu p1)
    let p3 := fun hu => k98 p2 hu
    let p4 := fun hu => k162 a0 hu
    let p5 := of_not_ne (fun hu => k344 a1 p3 hu p4)
    let p6 := fun hu => k145 hu p5
    let p7 := of_not_ne (fun hu => k355 hu a2)
    let p8 := fun hu => k358 hu p7
    let p9 := of_not_ne (fun hu => k10 p8 hu a2)
    let p10 := fun hu => k109 p9 hu
    let p11 := of_not_ne (fun hu => k15 p6 p10 hu)
    let p12 := fun hu => k246 p7 hu
    let p13 := fun hu => k24 p5 hu
    let p14 := fun hu => k333 hu p6 p13 p4
    let p15 := of_not_ne (fun hu => k57 p12 p14 hu)
    k150 p11 p15
  have k361 : c 30 = 2 → c 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k275 hu
    let p1 := fun hu => k316 hu
    let p2 := of_not_ne (fun hu => k355 hu a1)
    let p3 := fun hu => k163 hu p2
    let p4 := fun hu => k360 hu a0 a1
    let p5 := of_not_ne (fun hu => k18 p3 hu p4)
    let p6 := fun hu => k102 hu p5
    let p7 := of_not_ne (fun hu => k8 p1 p6 hu)
    let p8 := of_not_ne (fun hu => k311 p7 hu)
    let p9 := fun hu => k87 hu p8
    let p10 := fun hu => k167 p5 hu
    let p11 := fun hu => k234 a0 hu
    let p12 := fun hu => k359 hu p11 a1
    let p13 := of_not_ne (fun hu => k55 hu p10 p12)
    let p14 := fun hu => k235 hu p13
    let p15 := fun hu => k358 hu p2
    let p16 := of_not_ne (fun hu => k10 p15 hu a1)
    let p17 := fun hu => k121 p16 hu
    let p18 := of_not_ne (fun hu => k39 p14 p17 hu)
    let p19 := fun hu => k91 hu p18
    k6 p0 p9 p19
  have k362 : c 6 = 2 → c 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k355 hu a1)
    let p1 := fun hu => k358 hu p0
    let p2 := of_not_ne (fun hu => k10 p1 hu a1)
    let p3 := fun hu => k118 p2 hu
    let p4 := fun hu => k361 hu a1
    let p5 := of_not_ne (fun hu => k36 hu p3 p4)
    let p6 := fun hu => k139 hu p5
    let p7 := fun hu => k99 a0 hu
    let p8 := of_not_ne (fun hu => k13 p6 hu p7)
    let p9 := fun hu => k143 p8 hu
    let p10 := fun hu => k121 p2 hu
    let p11 := fun hu => k275 hu
    let p12 := of_not_ne (fun hu => k311 a0 hu)
    let p13 := fun hu => k87 hu p12
    let p14 := of_not_ne (fun hu => k6 p11 p13 hu)
    let p15 := fun hu => k91 p14 hu
    let p16 := of_not_ne (fun hu => k39 hu p10 p15)
    let p17 := fun hu => k235 p16 hu
    let p18 := fun hu => k163 hu p0
    let p19 := fun hu => k103 a0 hu
    let p20 := of_not_ne (fun hu => k18 p18 hu p19)
    let p21 := fun hu => k167 p20 hu
    let p22 := of_not_ne (fun hu => k55 p17 p21 hu)
    let p23 := of_not_ne (fun hu => k359 p22 hu a1)
    let p24 := fun hu => k254 hu p23
    let p25 := of_not_ne (fun hu => k49 hu p9 p24)
    let p26 := fun hu => k249 p0 hu
    let p27 := fun hu => k269 p22 hu
    let p28 := of_not_ne (fun hu => k58 p26 hu p27)
    let p29 := fun hu => k271 p28 hu
    let p30 := fun hu => k124 p2 hu
    let p31 := fun hu => k9 hu a0
    let p32 := of_not_ne (fun hu => k288 p8 p30 p31 hu)
    let p33 := fun hu => k214 p32 hu
    let p34 := of_not_ne (fun hu => k61 hu p29 p33)
    k255 p25 p34
  have k363 : c 40 = 2 → c 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k355 hu a1)
    let p1 := fun hu => k358 hu p0
    let p2 := of_not_ne (fun hu => k10 p1 hu a1)
    let p3 := fun hu => k234 hu a0
    let p4 := fun hu => k52 hu a0
    let p5 := of_not_ne (fun hu => k295 p2 p3 hu p4)
    let p6 := fun hu => k195 p5 hu
    let p7 := fun hu => k249 p0 hu
    let p8 := fun hu => k260 a0 hu
    let p9 := of_not_ne (fun hu => k58 p7 hu p8)
    let p10 := fun hu => k268 hu p9
    let p11 := fun hu => k163 hu p0
    let p12 := fun hu => k316 hu
    let p13 := fun hu => k362 hu a1
    let p14 := of_not_ne (fun hu => k8 p12 hu p13)
    let p15 := fun hu => k102 p14 hu
    let p16 := of_not_ne (fun hu => k18 p11 p15 hu)
    let p17 := fun hu => k168 p16 hu
    k55 p6 p10 p17
  have k364 : c 7 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k355 hu a0)
    let p1 := fun hu => k249 p0 hu
    let p2 := fun hu => k358 hu p0
    let p3 := of_not_ne (fun hu => k10 p2 hu a0)
    let p4 := fun hu => k118 p3 hu
    let p5 := fun hu => k361 hu a0
    let p6 := of_not_ne (fun hu => k36 hu p4 p5)
    let p7 := fun hu => k232 p6 hu
    let p8 := fun hu => k363 hu a0
    let p9 := of_not_ne (fun hu => k51 p7 hu p8)
    let p10 := fun hu => k259 p9 hu
    let p11 := of_not_ne (fun hu => k58 p1 p10 hu)
    let p12 := fun hu => k316 hu
    let p13 := fun hu => k362 hu a0
    let p14 := of_not_ne (fun hu => k8 p12 hu p13)
    let p15 := fun hu => k98 p14 hu
    let p16 := fun hu => k187 hu p6
    let p17 := fun hu => k163 hu p0
    let p18 := fun hu => k102 p14 hu
    let p19 := of_not_ne (fun hu => k18 p17 p18 hu)
    let p20 := fun hu => k162 p19 hu
    let p21 := fun hu => k127 p3 hu
    let p22 := fun hu => k339 hu
    let p23 := of_not_ne (fun hu => k63 hu p21 p22)
    let p24 := fun hu => k215 hu p23
    let p25 := of_not_ne (fun hu => k345 p15 hu p10 p16 p20 p24 p4)
    k272 p11 p25
  have k365 : c 11 = 2 → False := fun a0 =>
    let p0 := fun hu => k110 hu a0
    k364 p0
  have k366 : c 14 = 2 → False := fun a0 =>
    let p0 := fun hu => k113 hu a0
    k364 p0
  have k367 : c 20 = 2 → False := fun a0 =>
    let p0 := fun hu => k116 hu a0
    k364 p0
  have k368 : c 30 = 2 → False := fun a0 =>
    let p0 := fun hu => k119 hu a0
    k361 a0 p0
  have k369 : c 31 = 2 → False := fun a0 =>
    let p0 := fun hu => k122 hu a0
    k364 p0
  have k370 : c 37 = 2 → False := fun a0 =>
    let p0 := fun hu => k125 hu a0
    k364 p0
  have k371 : c 4 = 2 → c 0 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k284 hu
    let p1 := fun hu => k281 hu
    let p2 := fun hu => k92 a0 hu
    let p3 := of_not_ne (fun hu => k42 hu p1 p2)
    let p4 := fun hu => k69 hu p3
    let p5 := of_not_ne (fun hu => k2 p4 a1 hu)
    let p6 := fun hu => k71 p5 hu
    let p7 := of_not_ne (fun hu => k54 hu p0 p6)
    let p8 := fun hu => k177 hu p7
    let p9 := fun hu => k321 hu p5
    let p10 := fun hu => k305 hu p9 p5
    let p11 := fun hu => k88 a0 hu
    let p12 := fun hu => k306 hu p11
    let p13 := fun hu => k313 hu p10 p12
    let p14 := fun hu => k320 hu a1 a0
    let p15 := fun hu => k282 hu
    let p16 := of_not_ne (fun hu => k44 p14 p15 hu)
    let p17 := fun hu => k86 hu p16
    let p18 := of_not_ne (fun hu => k5 hu p13 p17)
    let p19 := fun hu => k80 p18 hu
    let p20 := of_not_ne (fun hu => k32 p19 hu p10)
    let p21 := fun hu => k221 p20 hu
    let p22 := fun hu => k75 hu p18
    let p23 := fun hu => k274 hu
    let p24 := of_not_ne (fun hu => k4 p22 p23 hu)
    let p25 := fun hu => k79 p24 hu
    let p26 := of_not_ne (fun hu => k43 hu p21 p25)
    let p27 := fun hu => k238 hu p26
    let p28 := fun hu => k68 p5 hu
    let p29 := fun hu => k301 hu p27 p28
    let p30 := of_not_ne (fun hu => k20 p8 p29 hu)
    let p31 := fun hu => k218 hu p26
    let p32 := fun hu => k280 hu
    let p33 := of_not_ne (fun hu => k31 p31 p32 hu)
    k173 p30 p33
  have k372 : c 44 = 1 → c 21 ≠ 0 → c 19 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k149 hu a0
    let p1 := fun hu => k365 hu
    let p2 := of_not_ne (fun hu => k15 hu p0 p1)
    let p3 := fun hu => k145 p2 hu
    let p4 := fun hu => k199 hu a0
    let p5 := of_not_ne (fun hu => k26 a1 p4 hu)
    let p6 := fun hu => k186 hu p5
    k23 p3 a2 p6
  have k373 : c 6 = 1 → c 19 ≠ 1 → c 48 ≠ 1 → c 36 ≠ 1 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k106 a0 hu
    let p1 := fun hu => k370 hu
    let p2 := of_not_ne (fun hu => k47 hu p0 p1)
    let p3 := fun hu => k209 hu p2
    let p4 := fun hu => k102 a0 hu
    let p5 := of_not_ne (fun hu => k18 hu p4 a4)
    let p6 := fun hu => k160 p5 hu
    let p7 := fun hu => k372 hu p6 a1
    let p8 := fun hu => k163 p5 hu
    let p9 := of_not_ne (fun hu => k45 p8 a3 hu)
    let p10 := fun hu => k248 p9 hu
    let p11 := of_not_ne (fun hu => k57 hu p7 p10)
    let p12 := fun hu => k157 hu p11
    let p13 := fun hu => k366 hu
    let p14 := of_not_ne (fun hu => k17 p12 hu p13)
    let p15 := fun hu => k155 p14 hu
    let p16 := fun hu => k245 p9 hu
    let p17 := of_not_ne (fun hu => k53 hu p15 p16)
    let p18 := fun hu => k264 p17 hu
    let p19 := fun hu => k339 hu
    let p20 := of_not_ne (fun hu => k63 p18 hu p19)
    let p21 := fun hu => k216 hu p20
    let p22 := fun hu => k261 p17 hu
    let p23 := of_not_ne (fun hu => k61 p22 a2 hu)
    let p24 := fun hu => k214 hu p23
    k29 p3 p21 p24
  have k374 : c 41 = 0 → c 24 ≠ 0 → c 48 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k264 a0 hu
    let p1 := fun hu => k339 hu
    let p2 := of_not_ne (fun hu => k63 p0 hu p1)
    let p3 := fun hu => k216 hu p2
    let p4 := fun hu => k261 a0 hu
    let p5 := of_not_ne (fun hu => k61 p4 a2 hu)
    let p6 := fun hu => k214 hu p5
    k29 a1 p3 p6
  have k375 : c 44 = 2 → c 6 = 2 → c 30 ≠ 0 → c 36 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k368 hu
    let p1 := of_not_ne (fun hu => k36 a2 hu p0)
    let p2 := fun hu => k188 hu p1
    let p3 := fun hu => k200 hu a0
    let p4 := fun hu => k248 hu a0
    let p5 := of_not_ne (fun hu => k45 hu a3 p4)
    let p6 := fun hu => k163 hu p5
    k357 a1 p2 p3 a2 p6
  have k376 : c 45 = 1 → c 15 ≠ 2 → c 40 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k259 hu a0
    let p1 := of_not_ne (fun hu => k51 hu p0 a2)
    let p2 := fun hu => k232 hu p1
    let p3 := fun hu => k368 hu
    let p4 := of_not_ne (fun hu => k36 p2 hu p3)
    let p5 := fun hu => k140 hu p4
    let p6 := fun hu => k316 hu
    let p7 := fun hu => k188 hu p4
    let p8 := fun hu => k271 a0 hu
    let p9 := fun hu => k250 hu a0
    let p10 := fun hu => k373 hu p7 p8 p9 a1
    let p11 := of_not_ne (fun hu => k8 p6 p10 hu)
    let p12 := fun hu => k99 p11 hu
    let p13 := of_not_ne (fun hu => k13 hu p5 p12)
    let p14 := fun hu => k136 p13 hu
    let p15 := fun hu => k374 hu p14 p8
    let p16 := fun hu => k133 p13 hu
    let p17 := fun hu => k372 hu p16 p7
    let p18 := fun hu => k375 hu p11 p2 p9
    let p19 := of_not_ne (fun hu => k57 hu p17 p18)
    let p20 := fun hu => k157 hu p19
    let p21 := fun hu => k366 hu
    let p22 := of_not_ne (fun hu => k17 p20 hu p21)
    let p23 := fun hu => k155 p22 hu
    let p24 := fun hu => k246 hu p19
    let p25 := of_not_ne (fun hu => k45 p24 p9 hu)
    let p26 := fun hu => k245 p25 hu
    k53 p15 p23 p26
  have k377 : c 44 = 0 → c 21 ≠ 2 → c 30 ≠ 1 → c 45 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k198 hu a0
    let p1 := of_not_ne (fun hu => k26 p0 hu a1)
    let p2 := fun hu => k134 hu p1
    let p3 := fun hu => k368 hu
    let p4 := of_not_ne (fun hu => k36 hu a2 p3)
    let p5 := fun hu => k139 hu p4
    let p6 := of_not_ne (fun hu => k13 p5 p2 hu)
    let p7 := fun hu => k138 p6 hu
    let p8 := fun hu => k319 hu p2 p7
    let p9 := fun hu => k370 hu
    let p10 := of_not_ne (fun hu => k47 hu p8 p9)
    let p11 := fun hu => k209 hu p10
    let p12 := fun hu => k187 hu p4
    let p13 := of_not_ne (fun hu => k345 p2 hu a3 p12 a1 p11 a2)
    let p14 := fun hu => k62 hu p13
    let p15 := fun hu => k374 hu p11 p14
    let p16 := fun hu => k157 hu a0
    let p17 := fun hu => k366 hu
    let p18 := of_not_ne (fun hu => k17 p16 hu p17)
    let p19 := fun hu => k155 p18 hu
    let p20 := fun hu => k263 hu p13
    k53 p15 p19 p20
  have k378 : c 44 ≠ 2 → c 44 ≠ 0 → c 30 = 0 → c 48 ≠ 0 → c 36 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k57 a1 hu a0)
    let p1 := fun hu => k158 hu p0
    let p2 := fun hu => k366 hu
    let p3 := of_not_ne (fun hu => k17 hu p1 p2)
    let p4 := fun hu => k154 p3 hu
    let p5 := fun hu => k247 hu p0
    let p6 := of_not_ne (fun hu => k45 a4 p5 hu)
    let p7 := fun hu => k245 p6 hu
    let p8 := of_not_ne (fun hu => k53 p4 hu p7)
    let p9 := fun hu => k265 p8 hu
    let p10 := fun hu => k332 a2 hu
    let p11 := of_not_ne (fun hu => k63 hu p9 p10)
    let p12 := fun hu => k215 hu p11
    let p13 := fun hu => k149 hu p0
    let p14 := fun hu => k316 hu
    let p15 := of_not_ne (fun hu => k297 a2 p13 a4 hu p14 a0)
    let p16 := fun hu => k137 p15 hu
    let p17 := fun hu => k262 p8 hu
    let p18 := of_not_ne (fun hu => k61 a3 p17 hu)
    let p19 := fun hu => k214 hu p18
    k29 p12 p16 p19
  have k379 : c 21 ≠ 2 → c 30 ≠ 1 → c 48 ≠ 0 → c 36 ≠ 0 → c 45 ≠ 1 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k377 hu a0 a1 a4
    let p1 := fun hu => k368 hu
    let p2 := of_not_ne (fun hu => k36 hu a1 p1)
    let p3 := of_not_ne (fun hu => k378 hu p0 p2 a2 a3)
    let p4 := fun hu => k248 hu p3
    let p5 := of_not_ne (fun hu => k45 a3 hu p4)
    let p6 := fun hu => k164 hu p5
    let p7 := of_not_ne (fun hu => k18 hu p6 a5)
    let p8 := fun hu => k160 p7 hu
    let p9 := of_not_ne (fun hu => k26 p8 hu a0)
    let p10 := fun hu => k134 hu p9
    let p11 := fun hu => k139 hu p2
    let p12 := of_not_ne (fun hu => k13 p11 p10 hu)
    let p13 := fun hu => k138 p12 hu
    let p14 := fun hu => k319 hu p10 p13
    let p15 := fun hu => k370 hu
    let p16 := of_not_ne (fun hu => k47 hu p14 p15)
    let p17 := fun hu => k209 hu p16
    let p18 := fun hu => k187 hu p2
    let p19 := of_not_ne (fun hu => k345 p10 hu a4 p18 a0 p17 a1)
    let p20 := fun hu => k62 hu p19
    let p21 := fun hu => k374 hu p17 p20
    let p22 := fun hu => k244 p5 hu
    let p23 := fun hu => k263 hu p19
    k53 p21 p22 p23
  have k380 : c 43 = 2 → c 40 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k168 hu a0
    let p1 := fun hu => k376 hu p0 a1
    let p2 := fun hu => k269 a0 hu
    let p3 := of_not_ne (fun hu => k58 hu p1 p2)
    let p4 := fun hu => k258 hu p3
    let p5 := of_not_ne (fun hu => k51 p4 hu a1)
    let p6 := fun hu => k233 hu p5
    let p7 := fun hu => k270 p3 hu
    let p8 := fun hu => k249 hu p3
    let p9 := of_not_ne (fun hu => k379 hu p6 p7 p8 p1 p0)
    let p10 := fun hu => k200 p9 hu
    let p11 := fun hu => k368 hu
    let p12 := of_not_ne (fun hu => k36 hu p6 p11)
    let p13 := of_not_ne (fun hu => k378 p10 hu p12 p7 p8)
    let p14 := fun hu => k148 hu p13
    let p15 := fun hu => k187 hu p12
    let p16 := fun hu => k186 hu p9
    let p17 := of_not_ne (fun hu => k23 p15 hu p16)
    let p18 := fun hu => k146 hu p17
    let p19 := fun hu => k365 hu
    k15 p14 p18 p19
  have k381 : c 44 = 0 → c 30 ≠ 1 → c 45 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k368 hu
    let p1 := of_not_ne (fun hu => k36 hu a1 p0)
    let p2 := fun hu => k187 hu p1
    let p3 := fun hu => k148 hu a0
    let p4 := fun hu => k365 hu
    let p5 := of_not_ne (fun hu => k15 p3 hu p4)
    let p6 := fun hu => k146 p5 hu
    let p7 := of_not_ne (fun hu => k377 a0 hu a1 a2)
    let p8 := fun hu => k186 hu p7
    k23 p2 p6 p8
  have k382 : c 36 ≠ 0 → c 44 ≠ 2 → c 44 ≠ 0 → c 30 = 0 → c 45 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k378 a1 a2 a3 hu a0)
    let p1 := fun hu => k270 hu p0
    let p2 := of_not_ne (fun hu => k57 a2 hu a1)
    let p3 := fun hu => k247 hu p2
    let p4 := of_not_ne (fun hu => k45 a0 p3 hu)
    let p5 := fun hu => k251 p4 hu
    k58 p1 a4 p5
  have k383 : c 36 = 0 → c 30 ≠ 1 → c 45 ≠ 1 → c 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k163 hu a0
    let p2 := of_not_ne (fun hu => k18 p1 a3 hu)
    let p3 := fun hu => k103 hu p2
    let p4 := of_not_ne (fun hu => k8 p0 hu p3)
    let p5 := fun hu => k98 p4 hu
    let p6 := fun hu => k249 a0 hu
    let p7 := of_not_ne (fun hu => k58 p6 a2 hu)
    let p8 := fun hu => k272 p7 hu
    let p9 := fun hu => k368 hu
    let p10 := of_not_ne (fun hu => k36 hu a1 p9)
    let p11 := fun hu => k187 hu p10
    let p12 := fun hu => k162 p2 hu
    let p13 := of_not_ne (fun hu => k345 p5 p8 a2 p11 p12 hu a1)
    let p14 := fun hu => k106 p4 hu
    let p15 := fun hu => k370 hu
    let p16 := of_not_ne (fun hu => k47 hu p14 p15)
    k209 p13 p16
  have k384 : c 6 = 1 → c 48 ≠ 2 → c 21 ≠ 2 → c 30 ≠ 1 → c 45 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k98 a0 hu
    let p1 := fun hu => k368 hu
    let p2 := of_not_ne (fun hu => k36 hu a3 p1)
    let p3 := fun hu => k187 hu p2
    let p4 := fun hu => k106 a0 hu
    let p5 := fun hu => k370 hu
    let p6 := of_not_ne (fun hu => k47 hu p4 p5)
    let p7 := fun hu => k209 hu p6
    k345 p0 a1 a4 p3 a2 p7 a3
  have k385 : c 6 = 2 → c 21 ≠ 2 → c 10 ≠ 0 → c 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k103 a0 hu
    let p1 := of_not_ne (fun hu => k18 hu a3 p0)
    let p2 := fun hu => k160 p1 hu
    let p3 := fun hu => k99 a0 hu
    let p4 := of_not_ne (fun hu => k13 a2 hu p3)
    let p5 := fun hu => k134 p4 hu
    k26 p2 p5 a1
  have k386 : c 43 = 1 → c 40 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k196 hu a0
    let p2 := fun hu => k367 hu
    let p3 := of_not_ne (fun hu => k25 hu p1 p2)
    let p4 := fun hu => k192 p3 hu
    let p5 := of_not_ne (fun hu => k51 p4 hu a1)
    let p6 := fun hu => k233 hu p5
    let p7 := fun hu => k268 a0 hu
    let p8 := fun hu => k167 hu a0
    let p9 := fun hu => k383 hu p6 p7 p8
    let p10 := fun hu => k381 hu p6 p7
    let p11 := fun hu => k368 hu
    let p12 := of_not_ne (fun hu => k36 hu p6 p11)
    let p13 := of_not_ne (fun hu => k382 p9 hu p10 p12 p7)
    let p14 := fun hu => k200 hu p13
    let p15 := fun hu => k139 hu p12
    let p16 := fun hu => k385 hu p14 p15 p8
    let p17 := of_not_ne (fun hu => k8 p0 hu p16)
    let p18 := fun hu => k106 p17 hu
    let p19 := fun hu => k370 hu
    let p20 := of_not_ne (fun hu => k47 hu p18 p19)
    let p21 := fun hu => k209 hu p20
    let p22 := of_not_ne (fun hu => k384 p17 hu p14 p6 p7)
    let p23 := fun hu => k62 hu p22
    let p24 := fun hu => k374 hu p21 p23
    let p25 := fun hu => k248 hu p13
    let p26 := of_not_ne (fun hu => k45 p9 hu p25)
    let p27 := fun hu => k244 p26 hu
    let p28 := fun hu => k263 hu p22
    k53 p24 p27 p28
  have k387 : c 40 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k275 hu
    let p2 := fun hu => k386 hu a0
    let p3 := fun hu => k380 hu a0
    let p4 := of_not_ne (fun hu => k55 hu p2 p3)
    let p5 := fun hu => k235 hu p4
    let p6 := fun hu => k369 hu
    let p7 := of_not_ne (fun hu => k39 p5 hu p6)
    let p8 := fun hu => k90 hu p7
    let p9 := of_not_ne (fun hu => k6 p1 p8 hu)
    let p10 := of_not_ne (fun hu => k371 p9 hu)
    let p11 := fun hu => k65 p10 hu
    let p12 := of_not_ne (fun hu => k8 p0 p11 hu)
    let p13 := of_not_ne (fun hu => k349 p12 p3 hu p5)
    let p14 := fun hu => k164 p13 hu
    let p15 := fun hu => k267 p4 hu
    let p16 := fun hu => k103 p12 hu
    let p17 := fun hu => k376 hu p16 a0
    let p18 := of_not_ne (fun hu => k58 p15 p17 hu)
    let p19 := fun hu => k251 hu p18
    let p20 := of_not_ne (fun hu => k45 hu p14 p19)
    let p21 := fun hu => k195 hu p4
    let p22 := fun hu => k367 hu
    let p23 := of_not_ne (fun hu => k25 p21 hu p22)
    let p24 := fun hu => k193 p23 hu
    let p25 := of_not_ne (fun hu => k51 hu p24 a0)
    let p26 := fun hu => k232 hu p25
    let p27 := fun hu => k368 hu
    let p28 := of_not_ne (fun hu => k36 p26 hu p27)
    let p29 := fun hu => k188 hu p28
    let p30 := fun hu => k166 hu p4
    let p31 := of_not_ne (fun hu => k357 p12 p29 hu p26 p30)
    let p32 := fun hu => k27 hu p31
    let p33 := fun hu => k372 hu p32 p29
    let p34 := fun hu => k200 p31 hu
    let p35 := of_not_ne (fun hu => k57 hu p33 p34)
    k246 p20 p35
  have k388 : c 39 = 2 → False := fun a0 =>
    let p0 := fun hu => k254 a0 hu
    k387 p0
  have k389 : c 45 = 2 → False := fun a0 =>
    let p0 := fun hu => k260 hu a0
    k387 p0
  have k390 : c 30 = 1 → c 21 = 2 → c 44 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k140 hu a0
    let p1 := fun hu => k135 hu a1
    let p2 := of_not_ne (fun hu => k13 hu p0 p1)
    let p3 := fun hu => k142 p2 hu
    let p4 := fun hu => k388 hu
    let p5 := of_not_ne (fun hu => k49 p3 hu p4)
    let p6 := fun hu => k256 p5 hu
    let p7 := fun hu => k136 p2 hu
    let p8 := fun hu => k374 hu p7 p6
    let p9 := fun hu => k27 hu a1
    let p10 := fun hu => k188 hu a0
    let p11 := fun hu => k372 hu p9 p10
    let p12 := of_not_ne (fun hu => k57 hu p11 a2)
    let p13 := fun hu => k157 hu p12
    let p14 := fun hu => k366 hu
    let p15 := of_not_ne (fun hu => k17 p13 hu p14)
    let p16 := fun hu => k155 p15 hu
    let p17 := of_not_ne (fun hu => k53 p8 p16 hu)
    let p18 := fun hu => k263 p17 hu
    let p19 := of_not_ne (fun hu => k61 hu p6 p18)
    let p20 := fun hu => k270 hu p19
    let p21 := fun hu => k246 hu p12
    let p22 := fun hu => k245 hu p17
    let p23 := of_not_ne (fun hu => k45 p21 hu p22)
    let p24 := fun hu => k250 p23 hu
    let p25 := fun hu => k389 hu
    k58 p20 p24 p25
  have k391 : c 21 = 2 → c 44 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k390 hu a0 a1
    let p1 := fun hu => k368 hu
    let p2 := of_not_ne (fun hu => k36 hu p0 p1)
    let p3 := fun hu => k139 hu p2
    let p4 := fun hu => k135 hu a0
    let p5 := of_not_ne (fun hu => k13 p3 hu p4)
    let p6 := fun hu => k137 p5 hu
    let p7 := fun hu => k143 p5 hu
    let p8 := fun hu => k388 hu
    let p9 := of_not_ne (fun hu => k49 hu p7 p8)
    let p10 := fun hu => k255 p9 hu
    let p11 := fun hu => k187 hu p2
    let p12 := fun hu => k186 hu a0
    let p13 := of_not_ne (fun hu => k23 p11 hu p12)
    let p14 := fun hu => k146 hu p13
    let p15 := fun hu => k365 hu
    let p16 := of_not_ne (fun hu => k15 hu p14 p15)
    let p17 := fun hu => k148 p16 hu
    let p18 := of_not_ne (fun hu => k378 a1 p17 p2 p10 hu)
    let p19 := fun hu => k249 p18 hu
    let p20 := fun hu => k389 hu
    let p21 := of_not_ne (fun hu => k58 p19 hu p20)
    let p22 := fun hu => k271 p21 hu
    let p23 := of_not_ne (fun hu => k61 p10 p22 hu)
    let p24 := fun hu => k214 hu p23
    let p25 := of_not_ne (fun hu => k29 hu p6 p24)
    let p26 := fun hu => k215 p25 hu
    let p27 := fun hu => k243 p18 hu
    let p28 := fun hu => k263 hu p23
    let p29 := of_not_ne (fun hu => k53 p27 hu p28)
    let p30 := fun hu => k265 p29 hu
    let p31 := fun hu => k339 hu
    k63 p26 p30 p31
  have k392 : c 24 = 0 → c 48 ≠ 1 → c 30 = 0 → c 44 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k209 a0 hu
    let p1 := fun hu => k370 hu
    let p2 := of_not_ne (fun hu => k47 p0 hu p1)
    let p3 := fun hu => k30 a0 hu
    let p4 := of_not_ne (fun hu => k319 p2 hu p3)
    let p5 := fun hu => k134 p4 hu
    let p6 := fun hu => k391 hu a3
    let p7 := of_not_ne (fun hu => k26 hu p5 p6)
    let p8 := fun hu => k212 a0 hu
    let p9 := fun hu => k215 a0 hu
    let p10 := fun hu => k332 a2 hu
    let p11 := of_not_ne (fun hu => k63 p9 hu p10)
    let p12 := fun hu => k265 hu p11
    let p13 := of_not_ne (fun hu => k61 p8 a1 hu)
    let p14 := fun hu => k263 hu p13
    let p15 := of_not_ne (fun hu => k53 hu p12 p14)
    let p16 := fun hu => k243 hu p15
    let p17 := of_not_ne (fun hu => k378 a3 hu a2 p8 p16)
    k198 p7 p17
  have k393 : c 48 = 2 → c 41 ≠ 0 → c 24 ≠ 0 → c 10 ≠ 0 → c 44 ≠ 2 → c 43 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k275 hu
    let p1 := fun hu => k316 hu
    let p2 := fun hu => k214 hu a0
    let p3 := of_not_ne (fun hu => k29 a2 hu p2)
    let p4 := fun hu => k137 hu p3
    let p5 := of_not_ne (fun hu => k13 a3 p4 hu)
    let p6 := fun hu => k99 hu p5
    let p7 := of_not_ne (fun hu => k8 p1 hu p6)
    let p8 := fun hu => k65 hu p7
    let p9 := fun hu => k371 hu p8
    let p10 := of_not_ne (fun hu => k6 p0 hu p9)
    let p11 := fun hu => k90 p10 hu
    let p12 := fun hu => k369 hu
    let p13 := of_not_ne (fun hu => k39 hu p11 p12)
    let p14 := fun hu => k263 hu a0
    let p15 := of_not_ne (fun hu => k53 a1 hu p14)
    let p16 := fun hu => k155 hu p15
    let p17 := fun hu => k366 hu
    let p18 := of_not_ne (fun hu => k17 hu p16 p17)
    let p19 := fun hu => k157 p18 hu
    let p20 := of_not_ne (fun hu => k57 p19 hu a4)
    let p21 := fun hu => k199 hu p20
    let p22 := of_not_ne (fun hu => k287 p5 hu p21 p1)
    let p23 := fun hu => k168 p22 hu
    let p24 := of_not_ne (fun hu => k55 hu a5 p23)
    k235 p13 p24
  have k394 : c 45 = 1 → c 30 = 0 → c 44 ≠ 2 → c 43 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k275 hu
    let p1 := fun hu => k316 hu
    let p2 := fun hu => k139 hu a1
    let p3 := fun hu => k271 a0 hu
    let p4 := fun hu => k392 hu p3 a1 a2
    let p5 := fun hu => k374 hu p4 p3
    let p6 := fun hu => k393 hu p5 p4 p2 a2 a3
    let p7 := of_not_ne (fun hu => k61 hu p3 p6)
    let p8 := fun hu => k255 hu p7
    let p9 := fun hu => k388 hu
    let p10 := of_not_ne (fun hu => k49 p8 hu p9)
    let p11 := fun hu => k143 hu p10
    let p12 := of_not_ne (fun hu => k13 p2 p11 hu)
    let p13 := fun hu => k99 hu p12
    let p14 := of_not_ne (fun hu => k8 p1 hu p13)
    let p15 := fun hu => k65 hu p14
    let p16 := fun hu => k371 hu p15
    let p17 := of_not_ne (fun hu => k6 p0 hu p16)
    let p18 := fun hu => k90 p17 hu
    let p19 := fun hu => k369 hu
    let p20 := of_not_ne (fun hu => k39 hu p18 p19)
    let p21 := fun hu => k191 hu p10
    let p22 := fun hu => k250 hu a0
    let p23 := of_not_ne (fun hu => k373 p14 p21 p3 p22 hu)
    let p24 := fun hu => k168 p23 hu
    let p25 := of_not_ne (fun hu => k55 hu a3 p24)
    k235 p20 p25
  have k395 : c 30 = 0 → c 44 ≠ 2 → c 43 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k394 hu a0 a1 a2
    let p1 := fun hu => k389 hu
    let p2 := of_not_ne (fun hu => k58 hu p0 p1)
    let p3 := fun hu => k270 p2 hu
    let p4 := fun hu => k249 hu p2
    let p5 := of_not_ne (fun hu => k378 a1 hu a0 p3 p4)
    let p6 := fun hu => k37 a0 hu
    k381 p5 p6 p0
  have k396 : c 10 ≠ 0 → c 48 ≠ 0 → c 44 ≠ 2 → c 43 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k395 hu a2 a3
    let p1 := fun hu => k368 hu
    let p2 := of_not_ne (fun hu => k36 p0 hu p1)
    let p3 := fun hu => k140 hu p2
    let p4 := of_not_ne (fun hu => k13 a0 p3 hu)
    let p5 := fun hu => k138 p4 hu
    let p6 := fun hu => k319 hu p3 p5
    let p7 := fun hu => k370 hu
    let p8 := of_not_ne (fun hu => k47 hu p6 p7)
    let p9 := fun hu => k209 hu p8
    let p10 := of_not_ne (fun hu => k29 p9 hu p5)
    let p11 := fun hu => k213 p10 hu
    let p12 := fun hu => k374 hu p9 p11
    let p13 := fun hu => k393 hu p12 p9 a0 a2 a3
    k61 a1 p11 p13
  have k397 : c 45 = 0 → c 44 ≠ 2 → c 43 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k270 a0 hu
    let p1 := of_not_ne (fun hu => k396 hu p0 a1 a2)
    let p2 := fun hu => k136 p1 hu
    let p3 := fun hu => k142 p1 hu
    let p4 := fun hu => k388 hu
    let p5 := of_not_ne (fun hu => k49 p3 hu p4)
    let p6 := fun hu => k256 p5 hu
    let p7 := fun hu => k374 hu p2 p6
    let p8 := fun hu => k133 p1 hu
    let p9 := fun hu => k395 hu a1 a2
    let p10 := fun hu => k368 hu
    let p11 := of_not_ne (fun hu => k36 p9 hu p10)
    let p12 := fun hu => k188 hu p11
    let p13 := fun hu => k372 hu p8 p12
    let p14 := of_not_ne (fun hu => k57 hu p13 a1)
    let p15 := fun hu => k157 hu p14
    let p16 := fun hu => k366 hu
    let p17 := of_not_ne (fun hu => k17 p15 hu p16)
    let p18 := fun hu => k155 p17 hu
    let p19 := of_not_ne (fun hu => k61 p0 p6 hu)
    let p20 := fun hu => k263 hu p19
    k53 p7 p18 p20
  have k398 : c 10 = 0 → c 48 ≠ 1 → c 36 ≠ 1 → c 19 ≠ 1 → c 44 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k136 a0 hu
    let p1 := fun hu => k374 hu p0 a1
    let p2 := fun hu => k133 a0 hu
    let p3 := fun hu => k372 hu p2 a3
    let p4 := of_not_ne (fun hu => k57 hu p3 a4)
    let p5 := fun hu => k157 hu p4
    let p6 := fun hu => k366 hu
    let p7 := of_not_ne (fun hu => k17 p5 hu p6)
    let p8 := fun hu => k155 p7 hu
    let p9 := fun hu => k246 hu p4
    let p10 := of_not_ne (fun hu => k45 p9 a2 hu)
    let p11 := fun hu => k245 p10 hu
    k53 p1 p8 p11
  have k399 : c 44 ≠ 2 → c 43 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k275 hu
    let p1 := fun hu => k316 hu
    let p2 := fun hu => k397 hu a0 a1
    let p3 := fun hu => k389 hu
    let p4 := of_not_ne (fun hu => k58 p2 hu p3)
    let p5 := fun hu => k271 p4 hu
    let p6 := fun hu => k250 hu p4
    let p7 := fun hu => k395 hu a0 a1
    let p8 := fun hu => k368 hu
    let p9 := of_not_ne (fun hu => k36 p7 hu p8)
    let p10 := fun hu => k188 hu p9
    let p11 := fun hu => k398 hu p5 p6 p10 a0
    let p12 := fun hu => k140 hu p9
    let p13 := of_not_ne (fun hu => k13 p11 p12 hu)
    let p14 := fun hu => k99 hu p13
    let p15 := of_not_ne (fun hu => k8 p1 hu p14)
    let p16 := fun hu => k65 hu p15
    let p17 := fun hu => k371 hu p16
    let p18 := of_not_ne (fun hu => k6 p0 hu p17)
    let p19 := fun hu => k90 p18 hu
    let p20 := fun hu => k369 hu
    let p21 := of_not_ne (fun hu => k39 hu p19 p20)
    let p22 := of_not_ne (fun hu => k373 p15 p10 p5 p6 hu)
    let p23 := fun hu => k168 p22 hu
    let p24 := of_not_ne (fun hu => k55 hu a1 p23)
    k235 p21 p24
  have k400 : c 30 = 1 → c 48 ≠ 1 → c 10 ≠ 0 → c 43 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k140 hu a0
    let p2 := of_not_ne (fun hu => k13 a2 p1 hu)
    let p3 := fun hu => k99 hu p2
    let p4 := of_not_ne (fun hu => k8 p0 hu p3)
    let p5 := fun hu => k188 hu a0
    let p6 := fun hu => k275 hu
    let p7 := fun hu => k65 hu p4
    let p8 := fun hu => k371 hu p7
    let p9 := of_not_ne (fun hu => k6 p6 hu p8)
    let p10 := fun hu => k90 p9 hu
    let p11 := fun hu => k369 hu
    let p12 := of_not_ne (fun hu => k39 hu p10 p11)
    let p13 := fun hu => k235 p12 hu
    let p14 := of_not_ne (fun hu => k55 p13 a3 hu)
    let p15 := fun hu => k168 hu p14
    let p16 := of_not_ne (fun hu => k373 p4 p5 a1 hu p15)
    let p17 := fun hu => k250 p16 hu
    let p18 := fun hu => k389 hu
    let p19 := of_not_ne (fun hu => k58 hu p17 p18)
    let p20 := fun hu => k270 p19 hu
    let p21 := fun hu => k138 p2 hu
    let p22 := fun hu => k319 hu p1 p21
    let p23 := fun hu => k370 hu
    let p24 := of_not_ne (fun hu => k47 hu p22 p23)
    let p25 := fun hu => k209 hu p24
    let p26 := fun hu => k374 hu p25 a1
    let p27 := fun hu => k244 p16 hu
    let p28 := of_not_ne (fun hu => k53 p26 p27 hu)
    let p29 := fun hu => k263 p28 hu
    k61 p20 a1 p29
  have k401 : c 45 ≠ 1 → c 30 ≠ 1 → c 43 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k399 hu a2)
    let p1 := fun hu => k200 hu p0
    let p2 := fun hu => k389 hu
    let p3 := of_not_ne (fun hu => k58 hu a0 p2)
    let p4 := fun hu => k270 p3 hu
    let p5 := fun hu => k249 hu p3
    let p6 := of_not_ne (fun hu => k379 p1 a1 p4 p5 a0 hu)
    let p7 := fun hu => k267 hu p3
    let p8 := of_not_ne (fun hu => k55 p7 a2 hu)
    k168 p6 p8
  have k402 : c 10 = 1 → c 41 ≠ 0 → c 48 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k137 a0 hu
    let p1 := fun hu => k143 a0 hu
    let p2 := fun hu => k388 hu
    let p3 := of_not_ne (fun hu => k49 hu p1 p2)
    let p4 := fun hu => k255 p3 hu
    let p5 := of_not_ne (fun hu => k61 p4 a2 hu)
    let p6 := fun hu => k214 hu p5
    let p7 := of_not_ne (fun hu => k29 hu p0 p6)
    let p8 := fun hu => k215 p7 hu
    let p9 := fun hu => k263 hu p5
    let p10 := of_not_ne (fun hu => k53 a1 hu p9)
    let p11 := fun hu => k265 p10 hu
    let p12 := fun hu => k339 hu
    k63 p8 p11 p12
  have k403 : c 48 ≠ 1 → c 10 ≠ 0 → c 43 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k275 hu
    let p1 := fun hu => k316 hu
    let p2 := fun hu => k400 hu a0 a1 a2
    let p3 := of_not_ne (fun hu => k401 hu p2 a2)
    let p4 := fun hu => k250 hu p3
    let p5 := of_not_ne (fun hu => k399 hu a2)
    let p6 := fun hu => k248 hu p5
    let p7 := of_not_ne (fun hu => k45 hu p4 p6)
    let p8 := fun hu => k243 p7 hu
    let p9 := fun hu => k402 hu p8 a0
    let p10 := of_not_ne (fun hu => k13 a1 p9 hu)
    let p11 := fun hu => k99 hu p10
    let p12 := of_not_ne (fun hu => k8 p1 hu p11)
    let p13 := fun hu => k65 hu p12
    let p14 := fun hu => k371 hu p13
    let p15 := of_not_ne (fun hu => k6 p0 hu p14)
    let p16 := fun hu => k90 p15 hu
    let p17 := fun hu => k369 hu
    let p18 := of_not_ne (fun hu => k39 hu p16 p17)
    let p19 := fun hu => k163 hu p7
    let p20 := fun hu => k102 p12 hu
    let p21 := of_not_ne (fun hu => k18 p19 p20 hu)
    let p22 := fun hu => k168 p21 hu
    let p23 := of_not_ne (fun hu => k55 hu a2 p22)
    k235 p18 p23
  have k404 : c 10 ≠ 0 → c 43 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k403 hu a0 a1)
    let p1 := fun hu => k213 hu p0
    let p2 := fun hu => k271 hu p0
    let p3 := of_not_ne (fun hu => k401 p2 hu a1)
    let p4 := fun hu => k140 hu p3
    let p5 := of_not_ne (fun hu => k13 a0 p4 hu)
    let p6 := fun hu => k138 p5 hu
    let p7 := of_not_ne (fun hu => k29 hu p1 p6)
    let p8 := fun hu => k319 hu p4 p6
    let p9 := fun hu => k370 hu
    let p10 := of_not_ne (fun hu => k47 hu p8 p9)
    k209 p7 p10
  have k405 : c 45 = 0 → c 43 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k404 hu a1)
    let p1 := fun hu => k136 p0 hu
    let p2 := fun hu => k142 p0 hu
    let p3 := fun hu => k388 hu
    let p4 := of_not_ne (fun hu => k49 p2 hu p3)
    let p5 := fun hu => k256 p4 hu
    let p6 := fun hu => k374 hu p1 p5
    let p7 := fun hu => k249 hu a0
    let p8 := of_not_ne (fun hu => k397 a0 hu a1)
    let p9 := fun hu => k248 hu p8
    let p10 := of_not_ne (fun hu => k45 p7 hu p9)
    let p11 := fun hu => k244 p10 hu
    let p12 := of_not_ne (fun hu => k53 p6 p11 hu)
    let p13 := fun hu => k270 a0 hu
    let p14 := of_not_ne (fun hu => k61 p13 p5 hu)
    k263 p12 p14
  have k406 : c 43 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k275 hu
    let p1 := fun hu => k316 hu
    let p2 := of_not_ne (fun hu => k399 hu a0)
    let p3 := of_not_ne (fun hu => k404 hu a0)
    let p4 := fun hu => k139 p3 hu
    let p5 := fun hu => k405 hu a0
    let p6 := fun hu => k389 hu
    let p7 := of_not_ne (fun hu => k58 p5 hu p6)
    let p8 := fun hu => k250 hu p7
    let p9 := fun hu => k375 p2 hu p4 p8
    let p10 := of_not_ne (fun hu => k8 p1 hu p9)
    let p11 := fun hu => k65 hu p10
    let p12 := fun hu => k371 hu p11
    let p13 := of_not_ne (fun hu => k6 p0 hu p12)
    let p14 := fun hu => k90 p13 hu
    let p15 := fun hu => k369 hu
    let p16 := of_not_ne (fun hu => k39 hu p14 p15)
    let p17 := fun hu => k133 p3 hu
    let p18 := fun hu => k200 hu p2
    let p19 := of_not_ne (fun hu => k26 p17 hu p18)
    let p20 := fun hu => k185 hu p19
    let p21 := fun hu => k271 p7 hu
    let p22 := of_not_ne (fun hu => k373 p10 p20 p21 p8 hu)
    let p23 := fun hu => k168 p22 hu
    let p24 := of_not_ne (fun hu => k55 hu a0 p23)
    k235 p16 p24
  have k407 : c 15 = 1 → False := fun a0 =>
    let p0 := fun hu => k167 a0 hu
    k406 p0
  have k408 : c 45 = 1 → False := fun a0 =>
    let p0 := fun hu => k268 hu a0
    k406 p0
  have k409 : c 45 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k408 hu
    let p1 := fun hu => k389 hu
    k58 a0 p0 p1
  have k410 : c 36 = 0 → False := fun a0 =>
    let p0 := fun hu => k249 a0 hu
    k409 p0
  have k411 : c 48 = 0 → False := fun a0 =>
    let p0 := fun hu => k270 hu a0
    k409 p0
  have k412 : c 41 = 1 → False := fun a0 =>
    let p0 := fun hu => k155 hu a0
    let p1 := fun hu => k366 hu
    let p2 := of_not_ne (fun hu => k17 hu p0 p1)
    let p3 := fun hu => k157 p2 hu
    let p4 := fun hu => k410 hu
    let p5 := fun hu => k244 hu a0
    let p6 := of_not_ne (fun hu => k45 p4 p5 hu)
    let p7 := fun hu => k248 p6 hu
    let p8 := of_not_ne (fun hu => k57 p3 hu p7)
    let p9 := fun hu => k407 hu
    let p10 := fun hu => k165 hu p6
    let p11 := of_not_ne (fun hu => k18 hu p9 p10)
    let p12 := fun hu => k160 p11 hu
    let p13 := fun hu => k411 hu
    let p14 := fun hu => k378 p7 p3 hu p13 p4
    let p15 := fun hu => k368 hu
    let p16 := of_not_ne (fun hu => k36 p14 hu p15)
    let p17 := fun hu => k188 hu p16
    k372 p8 p12 p17
  have k413 : c 21 = 2 → False := fun a0 =>
    let p0 := fun hu => k200 a0 hu
    k391 a0 p0
  have k414 : c 24 = 0 → False := fun a0 =>
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k209 a0 hu
    let p2 := fun hu => k370 hu
    let p3 := of_not_ne (fun hu => k47 p1 hu p2)
    let p4 := fun hu => k106 hu p3
    let p5 := fun hu => k413 hu
    let p6 := fun hu => k136 hu a0
    let p7 := fun hu => k407 hu
    let p8 := fun hu => k385 hu p5 p6 p7
    k8 p0 p4 p8
  have k415 : c 48 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k414 hu
    let p1 := fun hu => k374 hu p0 a0
    let p2 := fun hu => k412 hu
    let p3 := fun hu => k411 hu
    let p4 := of_not_ne (fun hu => k61 p3 a0 hu)
    let p5 := fun hu => k263 hu p4
    k53 p1 p2 p5
  have k416 : c 24 = 1 → False := fun a0 =>
    let p0 := fun hu => k213 a0 hu
    k415 p0
  have k417 : c 39 = 1 → False := fun a0 =>
    let p0 := fun hu => k256 a0 hu
    k415 p0
  have k418 : c 24 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k414 hu
    let p1 := fun hu => k416 hu
    k29 p0 p1 a0
  have k419 : c 39 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k417 hu
    let p1 := fun hu => k388 hu
    k49 a0 p0 p1
  have k420 : c 10 = 2 → False := fun a0 =>
    let p0 := fun hu => k138 a0 hu
    k418 p0
  have k421 : c 10 = 0 → False := fun a0 =>
    let p0 := fun hu => k142 a0 hu
    k419 p0
  have k422 : c 10 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k421 hu
    let p1 := fun hu => k420 hu
    k13 p0 a0 p1
  have k423 : c 6 = 2 → False := fun a0 =>
    let p0 := fun hu => k413 hu
    let p1 := of_not_ne (fun hu => k422 hu)
    let p2 := fun hu => k140 p1 hu
    let p3 := fun hu => k411 hu
    let p4 := fun hu => k410 hu
    let p5 := fun hu => k408 hu
    let p6 := fun hu => k103 a0 hu
    k379 p0 p2 p3 p4 p5 p6
  have k424 : c 6 = 1 → False := fun a0 =>
    let p0 := fun hu => k98 a0 hu
    k422 p0
  have k425 : False := 
    let p0 := fun hu => k316 hu
    let p1 := fun hu => k424 hu
    let p2 := fun hu => k423 hu
    k8 p0 p1 p2
  exact k425
