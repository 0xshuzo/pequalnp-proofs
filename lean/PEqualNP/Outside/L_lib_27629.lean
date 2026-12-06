import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27629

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

end PEqualNP.Outside.L_lib_27629

open PEqualNP.Outside.L_lib_27629 in
theorem PEqualNP.Outside.L_lib_27629 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 5), (0, 16), (0, 25), (0, 49), (1, 23), (1, 41), (1, 47), (2, 9), (2, 15), (2, 30), (2, 39), (3, 5), (3, 13), (3, 34), (3, 49), (4, 11), (4, 23), (4, 27), (4, 51), (5, 9), (5, 39), (6, 14), (6, 38), (6, 41), (7, 19), (7, 22), (7, 41), (7, 49), (8, 11), (8, 23), (8, 31), (8, 47), (9, 10), (9, 34), (10, 15), (10, 16), (10, 25), (11, 14), (11, 52), (12, 26), (12, 32), (12, 36), (12, 38), (13, 17), (13, 32), (13, 37), (13, 38), (14, 31), (14, 50), (15, 18), (15, 35), (16, 35), (16, 43), (17, 19), (17, 30), (17, 33), (18, 29), (18, 30), (18, 33), (19, 44), (20, 24), (20, 41), (20, 52), (21, 41), (21, 47), (21, 48), (22, 43), (22, 44), (23, 40), (24, 28), (24, 36), (24, 51), (25, 34), (25, 39), (26, 31), (26, 47), (26, 48), (27, 40), (27, 45), (27, 46), (28, 41), (28, 48), (29, 35), (29, 44), (30, 37), (31, 38), (32, 45), (32, 46), (33, 44), (34, 37), (35, 42), (36, 46), (36, 48), (37, 39), (40, 41), (41, 45), (41, 50), (42, 43), (42, 44), (43, 49), (46, 51), (50, 52), (51, 52)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 7) (col0 41) (col0 n)
  have h : ∀ e ∈ [(0, 5), (0, 16), (0, 25), (0, 49), (1, 23), (1, 41), (1, 47), (2, 9), (2, 15), (2, 30), (2, 39), (3, 5), (3, 13), (3, 34), (3, 49), (4, 11), (4, 23), (4, 27), (4, 51), (5, 9), (5, 39), (6, 14), (6, 38), (6, 41), (7, 19), (7, 22), (7, 41), (7, 49), (8, 11), (8, 23), (8, 31), (8, 47), (9, 10), (9, 34), (10, 15), (10, 16), (10, 25), (11, 14), (11, 52), (12, 26), (12, 32), (12, 36), (12, 38), (13, 17), (13, 32), (13, 37), (13, 38), (14, 31), (14, 50), (15, 18), (15, 35), (16, 35), (16, 43), (17, 19), (17, 30), (17, 33), (18, 29), (18, 30), (18, 33), (19, 44), (20, 24), (20, 41), (20, 52), (21, 41), (21, 47), (21, 48), (22, 43), (22, 44), (23, 40), (24, 28), (24, 36), (24, 51), (25, 34), (25, 39), (26, 31), (26, 47), (26, 48), (27, 40), (27, 45), (27, 46), (28, 41), (28, 48), (29, 35), (29, 44), (30, 37), (31, 38), (32, 45), (32, 46), (33, 44), (34, 37), (35, 42), (36, 46), (36, 48), (37, 39), (40, 41), (41, 45), (41, 50), (42, 43), (42, 44), (43, 49), (46, 51), (50, 52), (51, 52)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 7) (col0 41) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 7 = 0 := perm_left (col0 7) (col0 41)
  have cv0 : c 41 = 1 := perm_right (col0 7) (col0 41) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨e95, h⟩ := peel h
  have ⟨e96, h⟩ := peel h
  have ⟨e97, h⟩ := peel h
  have ⟨e98, h⟩ := peel h
  have ⟨e99, h⟩ := peel h
  have ⟨e100, h⟩ := peel h
  have ⟨e101, h⟩ := peel h
  have e102 := (peel h).1
  have k0 : c 7 ≠ 0 → False := fun h => h cu0
  have k1 : c 41 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k10 : c 8 = 0 → c 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k11 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k12 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k13 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k14 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k15 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k16 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k17 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k19 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k20 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k21 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k22 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k23 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k24 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k25 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k26 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k27 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k28 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k29 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k30 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k31 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k32 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k33 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k34 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k35 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k36 : c 30 = 0 → c 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k38 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k39 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k40 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k41 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k42 : c 35 = 0 → c 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k43 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k44 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k45 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k46 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k47 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k48 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k49 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k50 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k51 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k52 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k53 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k54 : c 46 = 0 → c 46 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k55 : c 46 = 1 → c 46 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k56 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k57 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k58 : c 48 = 1 → c 48 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k59 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k60 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k61 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k62 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k63 : c 0 = 0 → c 5 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k64 : c 0 = 1 → c 5 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k65 : c 0 = 2 → c 5 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k66 : c 0 = 0 → c 16 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k67 : c 0 = 1 → c 16 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k68 : c 0 = 2 → c 16 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k69 : c 0 = 0 → c 25 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k70 : c 0 = 1 → c 25 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k71 : c 0 = 2 → c 25 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k72 : c 0 = 1 → c 49 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k73 : c 0 = 2 → c 49 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k74 : c 1 = 0 → c 23 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k75 : c 1 = 2 → c 23 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k76 : c 1 = 1 → c 41 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k77 : c 1 = 0 → c 47 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k78 : c 1 = 2 → c 47 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k79 : c 2 = 0 → c 9 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k80 : c 2 = 1 → c 9 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k81 : c 2 = 2 → c 9 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k82 : c 2 = 0 → c 15 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k83 : c 2 = 1 → c 15 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k84 : c 2 = 2 → c 15 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k85 : c 2 = 0 → c 30 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k86 : c 2 = 1 → c 30 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k87 : c 2 = 2 → c 30 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k88 : c 2 = 0 → c 39 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k89 : c 2 = 1 → c 39 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k90 : c 2 = 2 → c 39 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k91 : c 3 = 0 → c 5 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k92 : c 3 = 1 → c 5 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k93 : c 3 = 2 → c 5 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k94 : c 3 = 1 → c 13 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k95 : c 3 = 0 → c 34 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k96 : c 3 = 2 → c 34 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k97 : c 3 = 2 → c 49 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k98 : c 4 = 0 → c 11 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k99 : c 4 = 1 → c 11 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k100 : c 4 = 2 → c 11 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k101 : c 4 = 0 → c 23 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k102 : c 4 = 1 → c 23 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k103 : c 4 = 2 → c 23 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k104 : c 4 = 0 → c 27 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k105 : c 4 = 1 → c 27 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k106 : c 4 = 2 → c 27 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k107 : c 4 = 0 → c 51 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k108 : c 4 = 1 → c 51 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k109 : c 4 = 2 → c 51 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k110 : c 5 = 0 → c 9 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k111 : c 5 = 1 → c 9 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k112 : c 5 = 2 → c 9 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k113 : c 5 = 0 → c 39 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k114 : c 5 = 1 → c 39 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k115 : c 5 = 2 → c 39 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k116 : c 6 = 0 → c 14 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k117 : c 6 = 2 → c 14 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k118 : c 6 = 0 → c 38 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k119 : c 6 = 2 → c 38 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k120 : c 6 = 1 → c 41 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k121 : c 7 = 0 → c 19 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k122 : c 7 = 0 → c 22 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k123 : c 7 = 0 → c 49 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k124 : c 8 = 0 → c 11 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k125 : c 8 = 1 → c 11 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k126 : c 8 = 2 → c 11 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k127 : c 8 = 0 → c 23 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k128 : c 8 = 1 → c 23 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k129 : c 8 = 2 → c 23 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k130 : c 8 = 0 → c 31 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k131 : c 8 = 1 → c 31 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k132 : c 8 = 2 → c 31 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k133 : c 8 = 0 → c 47 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k134 : c 8 = 1 → c 47 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k135 : c 8 = 2 → c 47 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k136 : c 9 = 0 → c 10 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k137 : c 9 = 1 → c 10 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k138 : c 9 = 2 → c 10 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k139 : c 9 = 0 → c 34 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k140 : c 9 = 1 → c 34 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k141 : c 9 = 2 → c 34 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k142 : c 10 = 0 → c 15 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k143 : c 10 = 1 → c 15 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k144 : c 10 = 2 → c 15 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k145 : c 10 = 0 → c 16 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k146 : c 10 = 1 → c 16 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k147 : c 10 = 2 → c 16 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k148 : c 10 = 0 → c 25 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k149 : c 10 = 1 → c 25 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k150 : c 10 = 2 → c 25 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k151 : c 11 = 0 → c 14 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k152 : c 11 = 1 → c 14 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k153 : c 11 = 2 → c 14 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k154 : c 11 = 0 → c 52 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k155 : c 11 = 1 → c 52 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k156 : c 11 = 2 → c 52 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k157 : c 12 = 0 → c 26 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k158 : c 12 = 1 → c 26 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k159 : c 12 = 2 → c 26 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k160 : c 12 = 0 → c 32 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k161 : c 12 = 1 → c 32 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k162 : c 12 = 2 → c 32 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k163 : c 12 = 0 → c 36 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k164 : c 12 = 1 → c 36 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k165 : c 12 = 2 → c 36 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k166 : c 12 = 0 → c 38 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k167 : c 12 = 1 → c 38 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k168 : c 12 = 2 → c 38 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k169 : c 13 = 1 → c 17 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k170 : c 13 = 0 → c 32 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k171 : c 13 = 2 → c 32 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k172 : c 13 = 1 → c 37 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k173 : c 13 = 0 → c 38 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k174 : c 13 = 2 → c 38 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k175 : c 14 = 0 → c 31 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k176 : c 14 = 1 → c 31 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k177 : c 14 = 2 → c 31 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k178 : c 14 = 0 → c 50 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k179 : c 14 = 2 → c 50 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k180 : c 15 = 0 → c 18 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k181 : c 15 = 1 → c 18 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k182 : c 15 = 2 → c 18 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k183 : c 15 = 0 → c 35 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k184 : c 15 = 1 → c 35 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k185 : c 15 = 2 → c 35 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k186 : c 16 = 0 → c 35 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k187 : c 16 = 1 → c 35 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k188 : c 16 = 2 → c 35 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k189 : c 16 = 0 → c 43 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k190 : c 16 = 1 → c 43 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k191 : c 16 = 2 → c 43 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k192 : c 17 = 1 → c 19 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k193 : c 17 = 2 → c 19 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k194 : c 17 = 0 → c 30 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k195 : c 17 = 2 → c 30 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k196 : c 17 = 0 → c 33 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k197 : c 17 = 2 → c 33 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k198 : c 18 = 0 → c 29 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k199 : c 18 = 1 → c 29 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k200 : c 18 = 2 → c 29 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k201 : c 18 = 0 → c 30 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k202 : c 18 = 1 → c 30 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k203 : c 18 = 2 → c 30 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k204 : c 18 = 1 → c 33 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k205 : c 18 = 2 → c 33 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k206 : c 19 = 1 → c 44 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k207 : c 19 = 2 → c 44 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k208 : c 20 = 0 → c 24 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k209 : c 20 = 2 → c 24 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k210 : c 20 = 1 → c 41 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k211 : c 20 = 0 → c 52 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k212 : c 20 = 2 → c 52 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k213 : c 21 = 1 → c 41 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k214 : c 21 = 0 → c 47 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k215 : c 21 = 2 → c 47 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k216 : c 21 = 0 → c 48 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k217 : c 21 = 2 → c 48 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k218 : c 22 = 1 → c 43 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k219 : c 22 = 2 → c 43 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k220 : c 22 = 1 → c 44 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k221 : c 22 = 2 → c 44 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k222 : c 23 = 0 → c 40 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k223 : c 23 = 2 → c 40 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k224 : c 24 = 0 → c 28 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k225 : c 24 = 2 → c 28 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k226 : c 24 = 0 → c 36 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k227 : c 24 = 1 → c 36 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k228 : c 24 = 2 → c 36 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k229 : c 24 = 0 → c 51 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k230 : c 24 = 1 → c 51 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k231 : c 24 = 2 → c 51 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k232 : c 25 = 0 → c 34 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k233 : c 25 = 1 → c 34 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k234 : c 25 = 2 → c 34 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k235 : c 25 = 0 → c 39 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k236 : c 25 = 1 → c 39 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k237 : c 25 = 2 → c 39 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k238 : c 26 = 0 → c 31 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k239 : c 26 = 1 → c 31 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k240 : c 26 = 2 → c 31 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k241 : c 26 = 0 → c 47 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k242 : c 26 = 1 → c 47 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k243 : c 26 = 2 → c 47 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k244 : c 26 = 0 → c 48 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k245 : c 26 = 1 → c 48 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k246 : c 26 = 2 → c 48 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k247 : c 27 = 0 → c 40 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k248 : c 27 = 2 → c 40 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k249 : c 27 = 0 → c 45 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k250 : c 27 = 2 → c 45 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k251 : c 27 = 0 → c 46 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k252 : c 27 = 1 → c 46 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k253 : c 27 = 2 → c 46 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k254 : c 28 = 1 → c 41 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k255 : c 28 = 0 → c 48 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k256 : c 28 = 2 → c 48 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k257 : c 29 = 0 → c 35 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k258 : c 29 = 1 → c 35 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k259 : c 29 = 2 → c 35 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k260 : c 29 = 0 → c 44 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k261 : c 29 = 1 → c 44 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k262 : c 29 = 2 → c 44 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k263 : c 30 = 0 → c 37 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k264 : c 30 = 2 → c 37 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k265 : c 31 = 0 → c 38 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k266 : c 31 = 1 → c 38 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k267 : c 31 = 2 → c 38 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k268 : c 32 = 0 → c 45 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k269 : c 32 = 2 → c 45 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k270 : c 32 = 0 → c 46 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k271 : c 32 = 1 → c 46 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k272 : c 32 = 2 → c 46 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k273 : c 33 = 0 → c 44 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k274 : c 33 = 1 → c 44 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k275 : c 33 = 2 → c 44 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k276 : c 34 = 0 → c 37 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k277 : c 34 = 1 → c 37 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k278 : c 34 = 2 → c 37 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k279 : c 35 = 1 → c 42 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k280 : c 35 = 2 → c 42 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k281 : c 36 = 0 → c 46 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k282 : c 36 = 1 → c 46 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k283 : c 36 = 2 → c 46 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k284 : c 36 = 0 → c 48 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k285 : c 36 = 1 → c 48 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k286 : c 36 = 2 → c 48 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k287 : c 37 = 0 → c 39 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k288 : c 37 = 2 → c 39 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k289 : c 40 = 1 → c 41 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k290 : c 41 = 1 → c 45 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k291 : c 41 = 1 → c 50 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k292 : c 42 = 0 → c 43 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k293 : c 42 = 1 → c 43 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k294 : c 42 = 2 → c 43 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k295 : c 42 = 0 → c 44 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k296 : c 42 = 1 → c 44 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k297 : c 42 = 2 → c 44 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k298 : c 43 = 1 → c 49 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k299 : c 43 = 2 → c 49 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k300 : c 46 = 0 → c 51 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k301 : c 46 = 1 → c 51 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k302 : c 46 = 2 → c 51 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k303 : c 50 = 0 → c 52 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k304 : c 50 = 2 → c 52 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k305 : c 51 = 0 → c 52 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k306 : c 51 = 1 → c 52 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k307 : c 51 = 2 → c 52 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k308:c 1 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k76 a0 p0
  have k309:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k120 a0 p0
  have k310:c 19 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k121 p0 a0
  have k311:c 22 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k122 p0 a0
  have k312:c 49 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k123 p0 a0
  have k313:c 20 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k210 a0 p0
  have k314:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k213 a0 p0
  have k315:c 28 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k254 a0 p0
  have k316:c 40 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k289 a0 p0
  have k317:c 45 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k290 p0 a0
  have k318:c 50 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k291 p0 a0
  have k319:c 39 = 2 → c 34 ≠ 0 → c 5 ≠ 0 → c 37 ≠ 1 → c 44 = 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k310 hu
   let p1:=fun hu=>k207 hu a4
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k192 hu p2
   let p4:=fun hu=>k288 hu a0
   let p5:=nn (fun hu=>k45 hu a3 p4)
   let p6:=fun hu=>k263 hu p5
   let p7:=fun hu=>k115 hu a0
   let p8:=nn (fun hu=>k7 a2 hu p7)
   let p9:=fun hu=>k111 p8 hu
   let p10:=fun hu=>k64 hu p8
   let p11:=nn (fun hu=>k2 hu p10 a5)
   let p12:=fun hu=>k69 p11 hu
   let p13:=fun hu=>k237 hu a0
   let p14:=nn (fun hu=>k29 p12 hu p13)
   let p15:=fun hu=>k233 p14 hu
   let p16:=nn (fun hu=>k40 a1 p15 hu)
   let p17:=fun hu=>k141 hu p16
   let p18:=nn (fun hu=>k11 hu p9 p17)
   let p19:=fun hu=>k79 hu p18
   let p20:=fun hu=>k90 hu a0
   let p21:=nn (fun hu=>k4 p19 hu p20)
   let p22:=fun hu=>k86 p21 hu
   let p23:=nn (fun hu=>k35 p6 p22 hu)
   let p24:=fun hu=>k195 hu p23
   let p25:=nn (fun hu=>k21 hu p3 p24)
   let p26:=fun hu=>k196 p25 hu
   let p27:=fun hu=>k83 p21 hu
   let p28:=fun hu=>k136 p18 hu
   let p29:=fun hu=>k149 hu p14
   let p30:=nn (fun hu=>k12 p28 p29 hu)
   let p31:=fun hu=>k144 p30 hu
   let p32:=nn (fun hu=>k19 hu p27 p31)
   let p33:=fun hu=>k180 p32 hu
   let p34:=fun hu=>k203 hu p23
   let p35:=nn (fun hu=>k22 p33 hu p34)
   let p36:=fun hu=>k204 p35 hu
   let p37:=fun hu=>k275 hu a4
   k39 p26 p36 p37
  have k320:c 25 = 0 → c 9 ≠ 2 → c 2 ≠ 1 → c 35 ≠ 1 → c 16 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k148 hu a0
   let p1:=fun hu=>k69 hu a0
   let p2:=nn (fun hu=>k2 p1 hu a5)
   let p3:=fun hu=>k67 p2 hu
   let p4:=nn (fun hu=>k20 a4 p3 hu)
   let p5:=fun hu=>k147 hu p4
   let p6:=nn (fun hu=>k12 p0 hu p5)
   let p7:=fun hu=>k137 hu p6
   let p8:=nn (fun hu=>k11 hu p7 a1)
   let p9:=fun hu=>k79 hu p8
   let p10:=fun hu=>k188 p4 hu
   let p11:=nn (fun hu=>k41 hu a3 p10)
   let p12:=fun hu=>k183 hu p11
   let p13:=fun hu=>k143 p6 hu
   let p14:=nn (fun hu=>k19 p12 p13 hu)
   let p15:=fun hu=>k84 hu p14
   k4 p9 a2 p15
  have k321:c 39 = 1 → c 3 = 0 → c 35 ≠ 1 → c 16 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k95 a1 hu
   let p1:=fun hu=>k91 a1 hu
   let p2:=fun hu=>k114 hu a0
   let p3:=nn (fun hu=>k7 p1 p2 hu)
   let p4:=fun hu=>k112 p3 hu
   let p5:=fun hu=>k89 hu a0
   let p6:=fun hu=>k320 hu p4 p5 a2 a3 a4
   let p7:=fun hu=>k236 hu a0
   let p8:=nn (fun hu=>k29 p6 p7 hu)
   let p9:=fun hu=>k234 p8 hu
   let p10:=nn (fun hu=>k40 p0 hu p9)
   let p11:=fun hu=>k140 hu p10
   let p12:=nn (fun hu=>k11 hu p11 p4)
   let p13:=fun hu=>k136 p12 hu
   let p14:=fun hu=>k150 hu p8
   let p15:=nn (fun hu=>k12 p13 hu p14)
   let p16:=fun hu=>k143 p15 hu
   let p17:=fun hu=>k79 hu p12
   let p18:=nn (fun hu=>k4 p17 p5 hu)
   let p19:=fun hu=>k84 p18 hu
   let p20:=nn (fun hu=>k19 hu p16 p19)
   let p21:=fun hu=>k183 p20 hu
   let p22:=fun hu=>k146 p15 hu
   let p23:=nn (fun hu=>k20 a3 p22 hu)
   let p24:=fun hu=>k188 p23 hu
   k41 p21 a2 p24
  have k322:c 15 = 0 → c 10 ≠ 2 → c 35 ≠ 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k142 hu a0
   let p1:=nn (fun hu=>k12 p0 hu a1)
   let p2:=fun hu=>k146 p1 hu
   let p3:=fun hu=>k183 a0 hu
   let p4:=nn (fun hu=>k41 p3 a2 hu)
   let p5:=fun hu=>k188 hu p4
   k20 a3 p2 p5
  have k323:c 15 = 1 → c 10 ≠ 2 → c 9 ≠ 1 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k143 hu a0
   let p1:=nn (fun hu=>k12 hu p0 a1)
   let p2:=fun hu=>k136 hu p1
   let p3:=fun hu=>k83 hu a0
   let p4:=nn (fun hu=>k4 a3 p3 hu)
   let p5:=fun hu=>k81 p4 hu
   k11 p2 a2 p5
  have k324:c 13 = 1 → c 44 = 2 → c 49 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k94 hu a0
   let p1:=fun hu=>k97 hu a2
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k311 hu
   let p4:=fun hu=>k221 hu a1
   let p5:=nn (fun hu=>k26 p3 hu p4)
   let p6:=fun hu=>k218 p5 hu
   let p7:=fun hu=>k299 hu a2
   let p8:=nn (fun hu=>k50 hu p6 p7)
   let p9:=fun hu=>k292 hu p8
   let p10:=fun hu=>k297 hu a1
   let p11:=nn (fun hu=>k49 p9 hu p10)
   let p12:=fun hu=>k279 hu p11
   let p13:=fun hu=>k189 hu p8
   let p14:=fun hu=>k73 hu a2
   let p15:=fun hu=>k321 hu p2 p12 p13 p14
   let p16:=fun hu=>k95 p2 hu
   let p17:=fun hu=>k91 p2 hu
   let p18:=fun hu=>k172 a0 hu
   let p19:=fun hu=>k319 hu p16 p17 p18 a1 p14
   let p20:=nn (fun hu=>k47 hu p15 p19)
   let p21:=fun hu=>k88 hu p20
   let p22:=fun hu=>k235 hu p20
   let p23:=fun hu=>k287 hu p20
   let p24:=nn (fun hu=>k45 p23 p18 hu)
   let p25:=fun hu=>k278 hu p24
   let p26:=nn (fun hu=>k40 p16 hu p25)
   let p27:=fun hu=>k233 hu p26
   let p28:=nn (fun hu=>k29 p22 p27 hu)
   let p29:=fun hu=>k150 hu p28
   let p30:=fun hu=>k322 hu p29 p12 p13
   let p31:=fun hu=>k140 hu p26
   let p32:=fun hu=>k323 hu p29 p31 p21
   let p33:=nn (fun hu=>k19 p30 p32 hu)
   let p34:=fun hu=>k84 hu p33
   let p35:=nn (fun hu=>k4 p21 hu p34)
   let p36:=fun hu=>k86 p35 hu
   let p37:=fun hu=>k264 hu p24
   let p38:=nn (fun hu=>k35 hu p36 p37)
   let p39:=fun hu=>k201 hu p38
   let p40:=fun hu=>k185 p33 hu
   let p41:=nn (fun hu=>k41 hu p12 p40)
   let p42:=fun hu=>k257 hu p41
   let p43:=fun hu=>k262 hu a1
   let p44:=nn (fun hu=>k34 p42 hu p43)
   let p45:=fun hu=>k199 hu p44
   let p46:=fun hu=>k182 p33 hu
   k22 p39 p45 p46
  have k325:c 2 = 1 → c 9 ≠ 1 → c 30 ≠ 0 → c 25 = 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k89 a0 hu
   let p1:=fun hu=>k237 a3 hu
   let p2:=nn (fun hu=>k47 hu p0 p1)
   let p3:=fun hu=>k113 hu p2
   let p4:=fun hu=>k287 hu p2
   let p5:=fun hu=>k86 a0 hu
   let p6:=nn (fun hu=>k35 a2 p5 hu)
   let p7:=fun hu=>k264 p6 hu
   let p8:=nn (fun hu=>k45 p4 hu p7)
   let p9:=fun hu=>k277 hu p8
   let p10:=fun hu=>k234 a3 hu
   let p11:=nn (fun hu=>k40 hu p9 p10)
   let p12:=fun hu=>k95 hu p11
   let p13:=nn (fun hu=>k5 p12 hu a4)
   let p14:=fun hu=>k92 p13 hu
   let p15:=fun hu=>k139 hu p11
   let p16:=nn (fun hu=>k11 p15 a1 hu)
   let p17:=fun hu=>k112 hu p16
   k7 p3 p14 p17
  have k326:c 31 = 1 → c 12 ≠ 1 → c 38 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k239 hu a0
   let p1:=nn (fun hu=>k30 hu p0 a3)
   let p2:=fun hu=>k157 hu p1
   let p3:=fun hu=>k266 a0 hu
   let p4:=nn (fun hu=>k46 a2 p3 hu)
   let p5:=fun hu=>k168 hu p4
   k14 p2 a1 p5
  have k327:c 8 = 1 → c 23 ≠ 0 → c 4 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k125 a0 hu
   let p1:=nn (fun hu=>k13 hu p0 a3)
   let p2:=fun hu=>k98 hu p1
   let p3:=fun hu=>k128 a0 hu
   let p4:=nn (fun hu=>k27 a1 p3 hu)
   let p5:=fun hu=>k103 hu p4
   k6 p2 a2 p5
  have k328:c 44 = 1 → c 33 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k274 hu a0
   let p1:=nn (fun hu=>k39 hu p0 a1)
   let p2:=fun hu=>k196 hu p1
   let p3:=fun hu=>k310 hu
   let p4:=fun hu=>k206 hu a0
   let p5:=nn (fun hu=>k23 p3 p4 hu)
   let p6:=fun hu=>k193 hu p5
   k21 p2 a2 p6
  have k329:c 18 = 2 → c 35 ≠ 0 → c 39 = 1 → c 13 = 1 → c 49 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=fun hu=>k169 a3 hu
   let p2:=fun hu=>k328 hu p0 p1
   let p3:=fun hu=>k324 a3 hu a4
   let p4:=nn (fun hu=>k51 hu p2 p3)
   let p5:=fun hu=>k295 hu p4
   let p6:=fun hu=>k260 hu p4
   let p7:=fun hu=>k200 a0 hu
   let p8:=nn (fun hu=>k34 p6 hu p7)
   let p9:=fun hu=>k258 p8 hu
   let p10:=nn (fun hu=>k41 a1 p9 hu)
   let p11:=fun hu=>k280 p10 hu
   let p12:=nn (fun hu=>k49 p5 hu p11)
   let p13:=fun hu=>k94 hu a3
   let p14:=fun hu=>k97 hu a4
   let p15:=nn (fun hu=>k5 hu p13 p14)
   let p16:=fun hu=>k73 hu a4
   let p17:=nn (fun hu=>k321 a2 p15 p9 hu p16)
   let p18:=fun hu=>k189 p17 hu
   let p19:=fun hu=>k299 hu a4
   let p20:=nn (fun hu=>k50 p18 hu p19)
   k293 p12 p20
  have k330:c 39 = 1 → c 2 ≠ 1 → c 25 = 2 → c 13 = 1 → c 49 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k150 hu a2
   let p1:=fun hu=>k94 hu a3
   let p2:=fun hu=>k97 hu a4
   let p3:=nn (fun hu=>k5 hu p1 p2)
   let p4:=fun hu=>k95 p3 hu
   let p5:=fun hu=>k234 a2 hu
   let p6:=nn (fun hu=>k40 p4 hu p5)
   let p7:=fun hu=>k140 hu p6
   let p8:=fun hu=>k91 p3 hu
   let p9:=fun hu=>k114 hu a0
   let p10:=nn (fun hu=>k7 p8 p9 hu)
   let p11:=fun hu=>k112 p10 hu
   let p12:=nn (fun hu=>k11 hu p7 p11)
   let p13:=fun hu=>k79 hu p12
   let p14:=fun hu=>k323 hu p0 p7 p13
   let p15:=nn (fun hu=>k4 p13 a1 hu)
   let p16:=fun hu=>k84 p15 hu
   let p17:=nn (fun hu=>k19 hu p14 p16)
   let p18:=fun hu=>k180 p17 hu
   let p19:=fun hu=>k183 p17 hu
   let p20:=fun hu=>k329 hu p19 a0 a3 a4
   let p21:=nn (fun hu=>k22 p18 hu p20)
   let p22:=fun hu=>k204 p21 hu
   let p23:=fun hu=>k202 p21 hu
   let p24:=fun hu=>k87 p15 hu
   let p25:=nn (fun hu=>k35 hu p23 p24)
   let p26:=fun hu=>k194 hu p25
   let p27:=fun hu=>k169 a3 hu
   let p28:=nn (fun hu=>k21 p26 p27 hu)
   let p29:=fun hu=>k197 p28 hu
   let p30:=nn (fun hu=>k39 hu p22 p29)
   let p31:=fun hu=>k328 hu p29 p27
   let p32:=fun hu=>k324 a3 hu a4
   let p33:=nn (fun hu=>k51 hu p31 p32)
   k273 p30 p33
  have k331:c 18 = 1 → c 30 ≠ 2 → c 44 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k204 a0 hu
   let p1:=fun hu=>k202 a0 hu
   let p2:=nn (fun hu=>k35 hu p1 a1)
   let p3:=fun hu=>k194 hu p2
   let p4:=nn (fun hu=>k21 p3 a3 hu)
   let p5:=fun hu=>k197 p4 hu
   let p6:=nn (fun hu=>k39 hu p0 p5)
   let p7:=fun hu=>k328 hu p5 a3
   let p8:=nn (fun hu=>k51 hu p7 a2)
   k273 p6 p8
  have k332:c 2 ≠ 1 → c 25 = 2 → c 13 = 1 → c 49 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k150 hu a1
   let p1:=fun hu=>k94 hu a2
   let p2:=fun hu=>k97 hu a3
   let p3:=nn (fun hu=>k5 hu p1 p2)
   let p4:=fun hu=>k95 p3 hu
   let p5:=fun hu=>k234 a1 hu
   let p6:=nn (fun hu=>k40 p4 hu p5)
   let p7:=fun hu=>k140 hu p6
   let p8:=fun hu=>k330 hu a0 a1 a2 a3
   let p9:=fun hu=>k237 a1 hu
   let p10:=nn (fun hu=>k47 hu p8 p9)
   let p11:=fun hu=>k88 hu p10
   let p12:=fun hu=>k323 hu p0 p7 p11
   let p13:=nn (fun hu=>k4 p11 a0 hu)
   let p14:=fun hu=>k84 p13 hu
   let p15:=nn (fun hu=>k19 hu p12 p14)
   let p16:=fun hu=>k180 p15 hu
   let p17:=fun hu=>k87 p13 hu
   let p18:=fun hu=>k324 a2 hu a3
   let p19:=fun hu=>k169 a2 hu
   let p20:=fun hu=>k331 hu p17 p18 p19
   let p21:=nn (fun hu=>k22 p16 p20 hu)
   let p22:=fun hu=>k205 p21 hu
   let p23:=fun hu=>k328 hu p22 p19
   let p24:=nn (fun hu=>k51 hu p23 p18)
   let p25:=fun hu=>k295 hu p24
   let p26:=fun hu=>k183 p15 hu
   let p27:=fun hu=>k260 hu p24
   let p28:=fun hu=>k200 p21 hu
   let p29:=nn (fun hu=>k34 p27 hu p28)
   let p30:=fun hu=>k258 p29 hu
   let p31:=nn (fun hu=>k41 p26 p30 hu)
   let p32:=fun hu=>k280 p31 hu
   let p33:=nn (fun hu=>k49 p25 hu p32)
   let p34:=nn (fun hu=>k322 p15 p0 p30 hu)
   let p35:=fun hu=>k189 p34 hu
   let p36:=fun hu=>k299 hu a3
   let p37:=nn (fun hu=>k50 p35 hu p36)
   k293 p33 p37
  have k333:c 25 = 2 → c 13 = 1 → c 49 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k332 hu a0 a1 a2)
   let p1:=fun hu=>k80 p0 hu
   let p2:=fun hu=>k97 hu a2
   let p3:=nn (fun hu=>k325 p0 p1 hu a0 p2)
   let p4:=fun hu=>k194 hu p3
   let p5:=fun hu=>k169 a1 hu
   let p6:=nn (fun hu=>k21 p4 p5 hu)
   let p7:=fun hu=>k197 p6 hu
   let p8:=fun hu=>k328 hu p7 p5
   let p9:=fun hu=>k324 a1 hu a2
   let p10:=nn (fun hu=>k51 hu p8 p9)
   let p11:=fun hu=>k295 hu p10
   let p12:=fun hu=>k83 p0 hu
   let p13:=fun hu=>k201 hu p3
   let p14:=fun hu=>k36 p3 hu
   let p15:=fun hu=>k331 hu p14 p9 p5
   let p16:=nn (fun hu=>k22 p13 p15 hu)
   let p17:=fun hu=>k182 hu p16
   let p18:=nn (fun hu=>k19 hu p12 p17)
   let p19:=fun hu=>k183 p18 hu
   let p20:=fun hu=>k260 hu p10
   let p21:=fun hu=>k200 p16 hu
   let p22:=nn (fun hu=>k34 p20 hu p21)
   let p23:=fun hu=>k258 p22 hu
   let p24:=nn (fun hu=>k41 p19 p23 hu)
   let p25:=fun hu=>k280 p24 hu
   let p26:=nn (fun hu=>k49 p11 hu p25)
   let p27:=fun hu=>k150 hu a0
   let p28:=nn (fun hu=>k322 p18 p27 p23 hu)
   let p29:=fun hu=>k189 p28 hu
   let p30:=fun hu=>k299 hu a2
   let p31:=nn (fun hu=>k50 p29 hu p30)
   k293 p26 p31
  have k334:c 15 = 0 → c 18 = 2 → c 13 = 1 → c 49 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k82 hu a0
   let p1:=fun hu=>k172 a2 hu
   let p2:=fun hu=>k94 hu a2
   let p3:=fun hu=>k97 hu a3
   let p4:=nn (fun hu=>k5 hu p2 p3)
   let p5:=fun hu=>k95 p4 hu
   let p6:=fun hu=>k205 a1 hu
   let p7:=fun hu=>k169 a2 hu
   let p8:=fun hu=>k328 hu p6 p7
   let p9:=fun hu=>k324 a2 hu a3
   let p10:=nn (fun hu=>k51 hu p8 p9)
   let p11:=fun hu=>k295 hu p10
   let p12:=fun hu=>k183 a0 hu
   let p13:=fun hu=>k260 hu p10
   let p14:=fun hu=>k200 a1 hu
   let p15:=nn (fun hu=>k34 p13 hu p14)
   let p16:=fun hu=>k258 p15 hu
   let p17:=nn (fun hu=>k41 p12 p16 hu)
   let p18:=fun hu=>k280 p17 hu
   let p19:=nn (fun hu=>k49 p11 hu p18)
   let p20:=fun hu=>k293 p19 hu
   let p21:=fun hu=>k299 hu a3
   let p22:=nn (fun hu=>k50 hu p20 p21)
   let p23:=fun hu=>k189 hu p22
   let p24:=fun hu=>k188 hu p17
   let p25:=nn (fun hu=>k20 p23 hu p24)
   let p26:=fun hu=>k67 hu p25
   let p27:=fun hu=>k73 hu a3
   let p28:=nn (fun hu=>k2 hu p26 p27)
   let p29:=fun hu=>k69 p28 hu
   let p30:=fun hu=>k333 hu a2 a3
   let p31:=nn (fun hu=>k29 p29 hu p30)
   let p32:=fun hu=>k233 p31 hu
   let p33:=nn (fun hu=>k40 p5 p32 hu)
   let p34:=fun hu=>k278 p33 hu
   let p35:=nn (fun hu=>k45 hu p1 p34)
   let p36:=fun hu=>k263 hu p35
   let p37:=fun hu=>k203 a1 hu
   let p38:=nn (fun hu=>k35 p36 hu p37)
   let p39:=fun hu=>k86 hu p38
   let p40:=fun hu=>k287 p35 hu
   let p41:=fun hu=>k329 a1 p12 hu a2 a3
   let p42:=nn (fun hu=>k47 p40 p41 hu)
   let p43:=fun hu=>k90 hu p42
   k4 p0 p39 p43
  have k335:c 35 ≠ 0 → c 18 = 2 → c 13 = 1 → c 49 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 hu a1 a2 a3
   let p1:=fun hu=>k182 hu a1
   let p2:=nn (fun hu=>k19 p0 hu p1)
   let p3:=fun hu=>k83 hu p2
   let p4:=fun hu=>k172 a2 hu
   let p5:=fun hu=>k94 hu a2
   let p6:=fun hu=>k97 hu a3
   let p7:=nn (fun hu=>k5 hu p5 p6)
   let p8:=fun hu=>k95 p7 hu
   let p9:=fun hu=>k205 a1 hu
   let p10:=fun hu=>k169 a2 hu
   let p11:=fun hu=>k328 hu p9 p10
   let p12:=fun hu=>k324 a2 hu a3
   let p13:=nn (fun hu=>k51 hu p11 p12)
   let p14:=fun hu=>k295 hu p13
   let p15:=fun hu=>k184 p2 hu
   let p16:=nn (fun hu=>k41 a0 p15 hu)
   let p17:=fun hu=>k280 p16 hu
   let p18:=nn (fun hu=>k49 p14 hu p17)
   let p19:=fun hu=>k293 p18 hu
   let p20:=fun hu=>k299 hu a3
   let p21:=nn (fun hu=>k50 hu p19 p20)
   let p22:=fun hu=>k189 hu p21
   let p23:=fun hu=>k188 hu p16
   let p24:=nn (fun hu=>k20 p22 hu p23)
   let p25:=fun hu=>k67 hu p24
   let p26:=fun hu=>k73 hu a3
   let p27:=nn (fun hu=>k2 hu p25 p26)
   let p28:=fun hu=>k69 p27 hu
   let p29:=fun hu=>k333 hu a2 a3
   let p30:=nn (fun hu=>k29 p28 hu p29)
   let p31:=fun hu=>k233 p30 hu
   let p32:=nn (fun hu=>k40 p8 p31 hu)
   let p33:=fun hu=>k278 p32 hu
   let p34:=nn (fun hu=>k45 hu p4 p33)
   let p35:=fun hu=>k287 p34 hu
   let p36:=fun hu=>k329 a1 a0 hu a2 a3
   let p37:=nn (fun hu=>k47 p35 p36 hu)
   let p38:=fun hu=>k90 hu p37
   let p39:=nn (fun hu=>k4 hu p3 p38)
   let p40:=fun hu=>k79 p39 hu
   let p41:=fun hu=>k91 p7 hu
   let p42:=fun hu=>k115 hu p37
   let p43:=nn (fun hu=>k7 p41 hu p42)
   let p44:=fun hu=>k111 p43 hu
   let p45:=fun hu=>k141 hu p32
   k11 p40 p44 p45
  have k336:c 34 = 2 → c 39 ≠ 1 → c 2 ≠ 1 → c 5 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k278 a0 hu
   let p1:=nn (fun hu=>k45 hu a4 p0)
   let p2:=fun hu=>k287 p1 hu
   let p3:=nn (fun hu=>k47 p2 a1 hu)
   let p4:=fun hu=>k90 hu p3
   let p5:=nn (fun hu=>k4 hu a2 p4)
   let p6:=fun hu=>k79 p5 hu
   let p7:=fun hu=>k115 hu p3
   let p8:=nn (fun hu=>k7 a3 hu p7)
   let p9:=fun hu=>k111 p8 hu
   let p10:=fun hu=>k141 hu a0
   k11 p6 p9 p10
  have k337:c 18 = 2 → c 13 = 1 → c 49 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k94 hu a1
   let p1:=fun hu=>k97 hu a2
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k95 p2 hu
   let p4:=nn (fun hu=>k335 hu a0 a1 a2)
   let p5:=fun hu=>k42 p4 hu
   let p6:=fun hu=>k186 hu p4
   let p7:=fun hu=>k73 hu a2
   let p8:=fun hu=>k321 hu p2 p5 p6 p7
   let p9:=fun hu=>k334 hu a0 a1 a2
   let p10:=fun hu=>k182 hu a0
   let p11:=nn (fun hu=>k19 p9 hu p10)
   let p12:=fun hu=>k83 hu p11
   let p13:=fun hu=>k91 p2 hu
   let p14:=fun hu=>k172 a1 hu
   let p15:=fun hu=>k336 hu p8 p12 p13 p14
   let p16:=nn (fun hu=>k40 p3 hu p15)
   let p17:=fun hu=>k233 hu p16
   let p18:=fun hu=>k333 hu a1 a2
   let p19:=nn (fun hu=>k29 hu p17 p18)
   let p20:=nn (fun hu=>k320 p19 hu p12 p5 p6 p7)
   let p21:=fun hu=>k148 hu p19
   let p22:=fun hu=>k143 hu p11
   let p23:=nn (fun hu=>k12 p21 p22 hu)
   k138 p20 p23
  have k338:c 16 ≠ 0 → c 35 ≠ 1 → c 2 ≠ 1 → c 25 ≠ 2 → c 3 = 0 → c 37 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k91 a4 hu
   let p1:=fun hu=>k95 a4 hu
   let p2:=fun hu=>k321 hu a4 a1 a0 a6
   let p3:=fun hu=>k336 hu p2 a2 p0 a5
   let p4:=nn (fun hu=>k40 p1 hu p3)
   let p5:=fun hu=>k233 hu p4
   let p6:=nn (fun hu=>k29 hu p5 a3)
   let p7:=fun hu=>k69 hu p6
   let p8:=nn (fun hu=>k2 p7 hu a6)
   let p9:=fun hu=>k64 p8 hu
   let p10:=nn (fun hu=>k320 p6 hu a2 a1 a0 a6)
   let p11:=fun hu=>k112 hu p10
   k7 p0 p9 p11
  have k339:c 35 ≠ 1 → c 2 ≠ 1 → c 13 = 1 → c 49 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k333 hu a2 a3
   let p1:=fun hu=>k94 hu a2
   let p2:=fun hu=>k97 hu a3
   let p3:=nn (fun hu=>k5 hu p1 p2)
   let p4:=fun hu=>k172 a2 hu
   let p5:=fun hu=>k73 hu a3
   let p6:=nn (fun hu=>k338 hu a0 a1 p0 p3 p4 p5)
   let p7:=fun hu=>k189 p6 hu
   let p8:=fun hu=>k299 hu a3
   let p9:=nn (fun hu=>k50 p7 hu p8)
   let p10:=fun hu=>k293 hu p9
   let p11:=fun hu=>k186 p6 hu
   let p12:=nn (fun hu=>k41 p11 a0 hu)
   let p13:=fun hu=>k280 p12 hu
   let p14:=nn (fun hu=>k49 hu p10 p13)
   let p15:=fun hu=>k295 p14 hu
   let p16:=fun hu=>k324 a2 hu a3
   let p17:=nn (fun hu=>k51 p15 hu p16)
   let p18:=fun hu=>k261 hu p17
   let p19:=fun hu=>k259 hu p12
   let p20:=nn (fun hu=>k34 hu p18 p19)
   let p21:=fun hu=>k198 hu p20
   let p22:=fun hu=>k337 hu a2 a3
   let p23:=nn (fun hu=>k22 p21 hu p22)
   let p24:=fun hu=>k181 hu p23
   let p25:=fun hu=>k185 hu p12
   let p26:=nn (fun hu=>k19 hu p24 p25)
   let p27:=fun hu=>k82 hu p26
   let p28:=fun hu=>k169 a2 hu
   let p29:=nn (fun hu=>k331 p23 hu p16 p28)
   let p30:=fun hu=>k87 hu p29
   k4 p27 a1 p30
  have k340:c 15 = 0 → c 2 ≠ 1 → c 18 ≠ 2 → c 44 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k180 a0 hu
   let p1:=nn (fun hu=>k22 p0 hu a2)
   let p2:=fun hu=>k82 hu a0
   let p3:=nn (fun hu=>k4 p2 a1 hu)
   let p4:=fun hu=>k87 p3 hu
   k331 p1 p4 a3 a4
  have k341:c 9 = 1 → c 10 ≠ 2 → c 2 ≠ 1 → c 25 ≠ 2 → c 34 ≠ 0 → c 5 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=nn (fun hu=>k12 hu p0 a1)
   let p2:=fun hu=>k148 p1 hu
   let p3:=nn (fun hu=>k29 p2 hu a3)
   let p4:=fun hu=>k140 a0 hu
   let p5:=nn (fun hu=>k40 a4 p4 hu)
   let p6:=nn (fun hu=>k336 p5 hu a2 a5 a6)
   k236 p3 p6
  have k342:c 9 = 2 → c 25 ≠ 2 → c 34 ≠ 0 → c 5 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k112 hu a0
   let p1:=nn (fun hu=>k7 a3 hu p0)
   let p2:=fun hu=>k64 hu p1
   let p3:=nn (fun hu=>k2 hu p2 a4)
   let p4:=fun hu=>k141 a0 hu
   let p5:=nn (fun hu=>k40 a2 hu p4)
   let p6:=fun hu=>k233 hu p5
   let p7:=nn (fun hu=>k29 hu p6 a1)
   k69 p3 p7
  have k343:c 2 ≠ 1 → c 2 ≠ 0 → c 13 = 1 → c 49 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k337 hu a2 a3
   let p1:=fun hu=>k324 a2 hu a3
   let p2:=fun hu=>k169 a2 hu
   let p3:=fun hu=>k340 hu a0 p0 p1 p2
   let p4:=nn (fun hu=>k4 a1 a0 hu)
   let p5:=fun hu=>k84 p4 hu
   let p6:=nn (fun hu=>k19 p3 hu p5)
   let p7:=nn (fun hu=>k339 hu a0 a2 a3)
   k184 p6 p7
  have k344:c 25 = 0 → c 39 ≠ 1 → c 5 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k69 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a3)
   let p2:=fun hu=>k64 p1 hu
   let p3:=fun hu=>k235 a0 hu
   let p4:=nn (fun hu=>k47 p3 a1 hu)
   let p5:=fun hu=>k115 hu p4
   k7 a2 p2 p5
  have k345:c 9 = 0 → c 13 = 1 → c 49 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k79 hu a0
   let p1:=nn (fun hu=>k343 hu p0 a1 a2)
   let p2:=fun hu=>k83 p1 hu
   let p3:=fun hu=>k136 a0 hu
   let p4:=fun hu=>k89 p1 hu
   let p5:=fun hu=>k110 hu a0
   let p6:=fun hu=>k73 hu a2
   let p7:=fun hu=>k344 hu p4 p5 p6
   let p8:=fun hu=>k333 hu a1 a2
   let p9:=nn (fun hu=>k29 p7 hu p8)
   let p10:=fun hu=>k149 hu p9
   let p11:=nn (fun hu=>k12 p3 p10 hu)
   let p12:=fun hu=>k144 p11 hu
   let p13:=nn (fun hu=>k19 hu p2 p12)
   let p14:=fun hu=>k180 p13 hu
   let p15:=fun hu=>k337 hu a1 a2
   let p16:=nn (fun hu=>k22 p14 hu p15)
   let p17:=fun hu=>k199 p16 hu
   let p18:=fun hu=>k183 p13 hu
   let p19:=fun hu=>k70 hu p9
   let p20:=nn (fun hu=>k2 hu p19 p6)
   let p21:=fun hu=>k66 p20 hu
   let p22:=fun hu=>k147 p11 hu
   let p23:=nn (fun hu=>k20 p21 hu p22)
   let p24:=fun hu=>k187 p23 hu
   let p25:=nn (fun hu=>k41 p18 p24 hu)
   let p26:=fun hu=>k259 hu p25
   let p27:=nn (fun hu=>k34 hu p17 p26)
   let p28:=fun hu=>k260 p27 hu
   let p29:=fun hu=>k190 p23 hu
   let p30:=fun hu=>k299 hu a2
   let p31:=nn (fun hu=>k50 hu p29 p30)
   let p32:=fun hu=>k292 hu p31
   let p33:=fun hu=>k280 p25 hu
   let p34:=nn (fun hu=>k49 p32 hu p33)
   let p35:=fun hu=>k296 p34 hu
   let p36:=fun hu=>k324 a1 hu a2
   k51 p28 p35 p36
  have k346:c 13 = 1 → c 49 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k345 hu a0 a1
   let p1:=fun hu=>k333 hu a0 a1
   let p2:=fun hu=>k94 hu a0
   let p3:=fun hu=>k97 hu a1
   let p4:=nn (fun hu=>k5 hu p2 p3)
   let p5:=fun hu=>k95 p4 hu
   let p6:=fun hu=>k91 p4 hu
   let p7:=fun hu=>k73 hu a1
   let p8:=fun hu=>k342 hu p1 p5 p6 p7
   let p9:=nn (fun hu=>k11 p0 hu p8)
   let p10:=fun hu=>k80 hu p9
   let p11:=fun hu=>k337 hu a0 a1
   let p12:=fun hu=>k324 a0 hu a1
   let p13:=fun hu=>k169 a0 hu
   let p14:=fun hu=>k340 hu p10 p11 p12 p13
   let p15:=nn (fun hu=>k339 hu p10 a0 a1)
   let p16:=fun hu=>k184 hu p15
   let p17:=fun hu=>k172 a0 hu
   let p18:=nn (fun hu=>k341 p9 hu p10 p1 p5 p6 p17)
   let p19:=fun hu=>k144 p18 hu
   k19 p14 p16 p19
  have k347:c 8 = 0 → c 26 ≠ 2 → c 13 ≠ 1 → c 51 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k318 hu
   let p2:=fun hu=>k304 hu a4
   let p3:=nn (fun hu=>k60 hu p1 p2)
   let p4:=fun hu=>k178 hu p3
   let p5:=fun hu=>k124 a0 hu
   let p6:=fun hu=>k156 hu a4
   let p7:=nn (fun hu=>k13 p5 hu p6)
   let p8:=fun hu=>k152 p7 hu
   let p9:=nn (fun hu=>k18 p4 p8 hu)
   let p10:=fun hu=>k117 hu p9
   let p11:=nn (fun hu=>k8 hu p0 p10)
   let p12:=fun hu=>k118 p11 hu
   let p13:=fun hu=>k130 a0 hu
   let p14:=fun hu=>k177 p9 hu
   let p15:=nn (fun hu=>k37 p13 hu p14)
   let p16:=fun hu=>k266 p15 hu
   let p17:=nn (fun hu=>k46 p12 p16 hu)
   let p18:=fun hu=>k174 hu p17
   let p19:=nn (fun hu=>k16 hu a2 p18)
   let p20:=fun hu=>k170 p19 hu
   let p21:=nn (fun hu=>k326 p15 hu p12 a1)
   let p22:=fun hu=>k161 p21 hu
   let p23:=nn (fun hu=>k38 p20 p22 hu)
   let p24:=fun hu=>k164 p21 hu
   let p25:=fun hu=>k313 hu
   let p26:=fun hu=>k212 hu a4
   let p27:=nn (fun hu=>k24 hu p25 p26)
   let p28:=fun hu=>k208 p27 hu
   let p29:=fun hu=>k230 hu a3
   let p30:=nn (fun hu=>k28 p28 p29 hu)
   let p31:=fun hu=>k228 p30 hu
   let p32:=nn (fun hu=>k43 hu p24 p31)
   let p33:=fun hu=>k281 p32 hu
   let p34:=fun hu=>k301 hu a3
   let p35:=nn (fun hu=>k53 p33 p34 hu)
   k272 p23 p35
  have k348:c 12 = 1 → c 32 ≠ 0 → c 36 ≠ 2 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k164 a0 hu
   let p1:=nn (fun hu=>k43 hu p0 a2)
   let p2:=fun hu=>k281 p1 hu
   let p3:=fun hu=>k161 a0 hu
   let p4:=nn (fun hu=>k38 a1 p3 hu)
   let p5:=fun hu=>k272 p4 hu
   k53 p2 a3 p5
  have k349:c 47 = 2 → c 8 ≠ 0 → c 4 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k135 hu a0
   let p1:=nn (fun hu=>k9 a1 hu p0)
   let p2:=fun hu=>k308 hu
   let p3:=fun hu=>k78 hu a0
   let p4:=nn (fun hu=>k3 hu p2 p3)
   let p5:=fun hu=>k74 p4 hu
   k327 p1 p5 a2 a3
  have k350:c 48 = 2 → c 13 ≠ 1 → c 51 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k314 hu
   let p1:=fun hu=>k217 hu a0
   let p2:=nn (fun hu=>k25 hu p0 p1)
   let p3:=fun hu=>k214 p2 hu
   let p4:=fun hu=>k246 hu a0
   let p5:=fun hu=>k347 hu p4 a1 a2 a3
   let p6:=fun hu=>k108 hu a2
   let p7:=fun hu=>k156 hu a3
   let p8:=fun hu=>k349 hu p5 p6 p7
   let p9:=nn (fun hu=>k56 p3 hu p8)
   let p10:=fun hu=>k242 hu p9
   let p11:=nn (fun hu=>k30 hu p10 p4)
   let p12:=fun hu=>k238 p11 hu
   let p13:=fun hu=>k134 hu p9
   let p14:=nn (fun hu=>k9 p5 p13 hu)
   let p15:=fun hu=>k132 p14 hu
   let p16:=nn (fun hu=>k37 p12 hu p15)
   let p17:=fun hu=>k309 hu
   let p18:=fun hu=>k318 hu
   let p19:=fun hu=>k304 hu a3
   let p20:=nn (fun hu=>k60 hu p18 p19)
   let p21:=fun hu=>k178 hu p20
   let p22:=fun hu=>k176 hu p16
   let p23:=nn (fun hu=>k18 p21 p22 hu)
   let p24:=fun hu=>k117 hu p23
   let p25:=nn (fun hu=>k8 hu p17 p24)
   let p26:=fun hu=>k118 p25 hu
   let p27:=nn (fun hu=>k326 p16 hu p26 p4)
   let p28:=fun hu=>k286 hu a0
   let p29:=fun hu=>k301 hu a2
   let p30:=nn (fun hu=>k348 p27 hu p28 p29)
   let p31:=fun hu=>k170 hu p30
   let p32:=fun hu=>k266 p16 hu
   let p33:=nn (fun hu=>k46 p26 p32 hu)
   let p34:=fun hu=>k174 hu p33
   k16 p31 a1 p34
  have k351:c 26 ≠ 2 → c 13 ≠ 1 → c 51 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k315 hu
   let p1:=fun hu=>k313 hu
   let p2:=fun hu=>k212 hu a3
   let p3:=nn (fun hu=>k24 hu p1 p2)
   let p4:=fun hu=>k208 p3 hu
   let p5:=fun hu=>k230 hu a2
   let p6:=nn (fun hu=>k28 p4 p5 hu)
   let p7:=fun hu=>k225 p6 hu
   let p8:=nn (fun hu=>k33 hu p0 p7)
   let p9:=fun hu=>k255 p8 hu
   let p10:=fun hu=>k350 hu a1 a2 a3
   let p11:=nn (fun hu=>k57 p9 hu p10)
   let p12:=fun hu=>k245 hu p11
   let p13:=nn (fun hu=>k30 hu p12 a0)
   let p14:=fun hu=>k238 p13 hu
   let p15:=fun hu=>k347 hu a0 a1 a2 a3
   let p16:=fun hu=>k241 p13 hu
   let p17:=fun hu=>k108 hu a2
   let p18:=fun hu=>k156 hu a3
   let p19:=fun hu=>k349 hu p15 p17 p18
   let p20:=nn (fun hu=>k56 p16 hu p19)
   let p21:=fun hu=>k134 hu p20
   let p22:=nn (fun hu=>k9 p15 p21 hu)
   let p23:=fun hu=>k132 p22 hu
   let p24:=nn (fun hu=>k37 p14 hu p23)
   let p25:=fun hu=>k309 hu
   let p26:=fun hu=>k318 hu
   let p27:=fun hu=>k304 hu a3
   let p28:=nn (fun hu=>k60 hu p26 p27)
   let p29:=fun hu=>k178 hu p28
   let p30:=fun hu=>k176 hu p24
   let p31:=nn (fun hu=>k18 p29 p30 hu)
   let p32:=fun hu=>k117 hu p31
   let p33:=nn (fun hu=>k8 hu p25 p32)
   let p34:=fun hu=>k118 p33 hu
   let p35:=nn (fun hu=>k326 p24 hu p34 a0)
   let p36:=fun hu=>k228 p6 hu
   let p37:=fun hu=>k301 hu a2
   let p38:=nn (fun hu=>k348 p35 hu p36 p37)
   let p39:=fun hu=>k170 hu p38
   let p40:=fun hu=>k266 p24 hu
   let p41:=nn (fun hu=>k46 p34 p40 hu)
   let p42:=fun hu=>k174 hu p41
   k16 p39 a1 p42
  have k352:c 13 ≠ 1 → c 51 = 1 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k318 hu
   let p1:=fun hu=>k304 hu a2
   let p2:=nn (fun hu=>k60 hu p0 p1)
   let p3:=fun hu=>k178 hu p2
   let p4:=fun hu=>k315 hu
   let p5:=fun hu=>k313 hu
   let p6:=fun hu=>k212 hu a2
   let p7:=nn (fun hu=>k24 hu p5 p6)
   let p8:=fun hu=>k208 p7 hu
   let p9:=fun hu=>k230 hu a1
   let p10:=nn (fun hu=>k28 p8 p9 hu)
   let p11:=fun hu=>k225 p10 hu
   let p12:=nn (fun hu=>k33 hu p4 p11)
   let p13:=fun hu=>k255 p12 hu
   let p14:=fun hu=>k350 hu a0 a1 a2
   let p15:=nn (fun hu=>k57 p13 hu p14)
   let p16:=fun hu=>k285 hu p15
   let p17:=fun hu=>k228 p10 hu
   let p18:=nn (fun hu=>k43 hu p16 p17)
   let p19:=fun hu=>k163 hu p18
   let p20:=nn (fun hu=>k351 hu a0 a1 a2)
   let p21:=fun hu=>k159 hu p20
   let p22:=nn (fun hu=>k14 p19 hu p21)
   let p23:=fun hu=>k167 p22 hu
   let p24:=fun hu=>k301 hu a1
   let p25:=nn (fun hu=>k348 p22 hu p17 p24)
   let p26:=fun hu=>k170 hu p25
   let p27:=nn (fun hu=>k16 p26 a0 hu)
   let p28:=fun hu=>k174 p27 hu
   let p29:=nn (fun hu=>k46 hu p23 p28)
   let p30:=fun hu=>k265 hu p29
   let p31:=fun hu=>k240 p20 hu
   let p32:=nn (fun hu=>k37 p30 hu p31)
   let p33:=fun hu=>k176 hu p32
   let p34:=fun hu=>k118 hu p29
   let p35:=fun hu=>k309 hu
   let p36:=nn (fun hu=>k8 p34 p35 hu)
   let p37:=fun hu=>k117 p36 hu
   k18 p3 p33 p37
  have k353:c 38 = 0 → c 31 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k265 hu a0
   let p1:=nn (fun hu=>k37 p0 hu a1)
   let p2:=fun hu=>k176 hu p1
   let p3:=fun hu=>k118 hu a0
   let p4:=fun hu=>k309 hu
   let p5:=nn (fun hu=>k8 p3 p4 hu)
   let p6:=fun hu=>k117 p5 hu
   k18 a2 p2 p6
  have k354:c 25 = 1 → c 5 ≠ 0 → c 2 ≠ 1 → c 13 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=fun hu=>k233 a0 hu
   let p2:=fun hu=>k172 a3 hu
   let p3:=fun hu=>k336 hu p0 a2 a1 p2
   let p4:=nn (fun hu=>k40 hu p1 p3)
   let p5:=fun hu=>k276 p4 hu
   let p6:=nn (fun hu=>k45 p5 p2 hu)
   let p7:=fun hu=>k288 p6 hu
   let p8:=nn (fun hu=>k47 hu p0 p7)
   let p9:=fun hu=>k88 hu p8
   let p10:=nn (fun hu=>k4 p9 a2 hu)
   let p11:=fun hu=>k139 hu p4
   let p12:=fun hu=>k95 hu p4
   let p13:=fun hu=>k94 hu a3
   let p14:=nn (fun hu=>k5 p12 p13 hu)
   let p15:=fun hu=>k93 p14 hu
   let p16:=nn (fun hu=>k7 a1 hu p15)
   let p17:=fun hu=>k111 p16 hu
   let p18:=nn (fun hu=>k11 p11 p17 hu)
   k81 p10 p18
  have k355:c 25 = 0 → c 5 ≠ 0 → c 2 ≠ 1 → c 13 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k148 hu a0
   let p1:=fun hu=>k235 a0 hu
   let p2:=fun hu=>k69 hu a0
   let p3:=fun hu=>k312 hu
   let p4:=fun hu=>k346 a3 hu
   let p5:=nn (fun hu=>k59 p3 hu p4)
   let p6:=fun hu=>k72 hu p5
   let p7:=nn (fun hu=>k2 p2 p6 hu)
   let p8:=fun hu=>k65 p7 hu
   let p9:=nn (fun hu=>k7 a1 hu p8)
   let p10:=fun hu=>k114 p9 hu
   let p11:=nn (fun hu=>k47 p1 p10 hu)
   let p12:=fun hu=>k90 hu p11
   let p13:=nn (fun hu=>k4 hu a2 p12)
   let p14:=fun hu=>k79 p13 hu
   let p15:=fun hu=>k111 p9 hu
   let p16:=nn (fun hu=>k11 p14 p15 hu)
   let p17:=fun hu=>k138 p16 hu
   let p18:=nn (fun hu=>k12 p0 hu p17)
   let p19:=fun hu=>k146 p18 hu
   let p20:=fun hu=>k68 p7 hu
   let p21:=nn (fun hu=>k20 hu p19 p20)
   let p22:=fun hu=>k186 p21 hu
   let p23:=fun hu=>k82 p13 hu
   let p24:=fun hu=>k143 p18 hu
   let p25:=nn (fun hu=>k19 p23 p24 hu)
   let p26:=fun hu=>k185 p25 hu
   let p27:=nn (fun hu=>k41 p22 hu p26)
   let p28:=fun hu=>k258 hu p27
   let p29:=fun hu=>k279 p27 hu
   let p30:=fun hu=>k189 p21 hu
   let p31:=fun hu=>k298 hu p5
   let p32:=nn (fun hu=>k50 p30 p31 hu)
   let p33:=fun hu=>k294 hu p32
   let p34:=nn (fun hu=>k49 hu p29 p33)
   let p35:=fun hu=>k295 p34 hu
   let p36:=fun hu=>k311 hu
   let p37:=fun hu=>k219 hu p32
   let p38:=nn (fun hu=>k26 p36 hu p37)
   let p39:=fun hu=>k220 p38 hu
   let p40:=nn (fun hu=>k51 p35 p39 hu)
   let p41:=fun hu=>k262 hu p40
   let p42:=nn (fun hu=>k34 hu p28 p41)
   let p43:=fun hu=>k198 hu p42
   let p44:=fun hu=>k182 p25 hu
   let p45:=nn (fun hu=>k22 p43 hu p44)
   let p46:=fun hu=>k204 p45 hu
   let p47:=fun hu=>k275 hu p40
   let p48:=nn (fun hu=>k39 hu p46 p47)
   let p49:=fun hu=>k196 hu p48
   let p50:=fun hu=>k169 a3 hu
   let p51:=fun hu=>k85 p13 hu
   let p52:=fun hu=>k202 p45 hu
   let p53:=nn (fun hu=>k35 p51 p52 hu)
   let p54:=fun hu=>k195 hu p53
   k21 p49 p50 p54
  have k356:c 9 = 2 → c 39 ≠ 2 → c 5 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k81 hu a0
   let p1:=nn (fun hu=>k4 hu a3 p0)
   let p2:=fun hu=>k88 p1 hu
   let p3:=fun hu=>k112 hu a0
   let p4:=nn (fun hu=>k7 a2 hu p3)
   let p5:=fun hu=>k114 p4 hu
   k47 p2 p5 a1
  have k357:c 9 = 1 → c 34 ≠ 2 → c 5 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k140 a0 hu
   let p1:=nn (fun hu=>k40 hu p0 a1)
   let p2:=fun hu=>k95 hu p1
   let p3:=fun hu=>k111 hu a0
   let p4:=nn (fun hu=>k7 a2 p3 hu)
   let p5:=fun hu=>k93 hu p4
   k5 p2 a3 p5
  have k358:c 5 ≠ 0 → c 2 ≠ 1 → c 13 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k355 hu a0 a1 a2
   let p1:=fun hu=>k354 hu a0 a1 a2
   let p2:=nn (fun hu=>k29 p0 p1 hu)
   let p3:=fun hu=>k150 hu p2
   let p4:=fun hu=>k234 p2 hu
   let p5:=fun hu=>k94 hu a2
   let p6:=fun hu=>k357 hu p4 a0 p5
   let p7:=fun hu=>k237 p2 hu
   let p8:=fun hu=>k356 hu p7 a0 a1
   let p9:=nn (fun hu=>k11 hu p6 p8)
   let p10:=fun hu=>k79 hu p9
   let p11:=fun hu=>k323 hu p3 p6 p10
   let p12:=nn (fun hu=>k4 p10 a1 hu)
   let p13:=fun hu=>k84 p12 hu
   let p14:=nn (fun hu=>k19 hu p11 p13)
   let p15:=fun hu=>k312 hu
   let p16:=fun hu=>k346 a2 hu
   let p17:=nn (fun hu=>k59 p15 hu p16)
   let p18:=fun hu=>k72 hu p17
   let p19:=fun hu=>k71 hu p2
   let p20:=nn (fun hu=>k2 hu p18 p19)
   let p21:=fun hu=>k66 p20 hu
   let p22:=nn (fun hu=>k322 p14 p3 hu p21)
   let p23:=fun hu=>k258 hu p22
   let p24:=fun hu=>k298 hu p17
   let p25:=fun hu=>k136 p9 hu
   let p26:=nn (fun hu=>k12 p25 hu p3)
   let p27:=fun hu=>k146 p26 hu
   let p28:=nn (fun hu=>k20 p21 p27 hu)
   let p29:=fun hu=>k191 p28 hu
   let p30:=nn (fun hu=>k50 hu p24 p29)
   let p31:=fun hu=>k292 hu p30
   let p32:=fun hu=>k279 p22 hu
   let p33:=nn (fun hu=>k49 p31 p32 hu)
   let p34:=fun hu=>k297 p33 hu
   let p35:=fun hu=>k169 a2 hu
   let p36:=nn (fun hu=>k340 p14 a1 hu p34 p35)
   let p37:=fun hu=>k200 p36 hu
   let p38:=nn (fun hu=>k34 hu p23 p37)
   let p39:=fun hu=>k205 p36 hu
   let p40:=fun hu=>k328 hu p39 p35
   let p41:=nn (fun hu=>k51 hu p40 p34)
   k260 p38 p41
  have k359:c 34 = 0 → c 25 ≠ 2 → c 39 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k232 hu a0
   let p1:=nn (fun hu=>k29 p0 hu a1)
   let p2:=fun hu=>k236 p1 hu
   let p3:=fun hu=>k276 a0 hu
   let p4:=nn (fun hu=>k45 p3 a3 hu)
   let p5:=fun hu=>k288 p4 hu
   k47 a2 p2 p5
  have k360:c 2 ≠ 1 → c 13 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k358 hu a0 a1)
   let p1:=fun hu=>k63 hu p0
   let p2:=fun hu=>k312 hu
   let p3:=fun hu=>k346 a1 hu
   let p4:=nn (fun hu=>k59 p2 hu p3)
   let p5:=fun hu=>k72 hu p4
   let p6:=nn (fun hu=>k2 p1 p5 hu)
   let p7:=fun hu=>k71 p6 hu
   let p8:=fun hu=>k113 p0 hu
   let p9:=fun hu=>k172 a1 hu
   let p10:=fun hu=>k359 hu p7 p8 p9
   let p11:=fun hu=>k91 hu p0
   let p12:=fun hu=>k94 hu a1
   let p13:=nn (fun hu=>k5 p11 p12 hu)
   let p14:=fun hu=>k96 p13 hu
   let p15:=nn (fun hu=>k40 p10 hu p14)
   let p16:=fun hu=>k233 hu p15
   let p17:=nn (fun hu=>k29 hu p16 p7)
   let p18:=fun hu=>k148 hu p17
   let p19:=fun hu=>k110 p0 hu
   let p20:=fun hu=>k140 hu p15
   let p21:=nn (fun hu=>k11 p19 p20 hu)
   let p22:=fun hu=>k138 p21 hu
   let p23:=nn (fun hu=>k12 p18 hu p22)
   let p24:=fun hu=>k146 p23 hu
   let p25:=fun hu=>k68 p6 hu
   let p26:=nn (fun hu=>k20 hu p24 p25)
   let p27:=fun hu=>k186 p26 hu
   let p28:=fun hu=>k81 hu p21
   let p29:=nn (fun hu=>k4 hu a0 p28)
   let p30:=fun hu=>k82 p29 hu
   let p31:=fun hu=>k143 p23 hu
   let p32:=nn (fun hu=>k19 p30 p31 hu)
   let p33:=fun hu=>k185 p32 hu
   let p34:=nn (fun hu=>k41 p27 hu p33)
   let p35:=fun hu=>k258 hu p34
   let p36:=fun hu=>k279 p34 hu
   let p37:=fun hu=>k189 p26 hu
   let p38:=fun hu=>k298 hu p4
   let p39:=nn (fun hu=>k50 p37 p38 hu)
   let p40:=fun hu=>k294 hu p39
   let p41:=nn (fun hu=>k49 hu p36 p40)
   let p42:=fun hu=>k295 p41 hu
   let p43:=fun hu=>k311 hu
   let p44:=fun hu=>k219 hu p39
   let p45:=nn (fun hu=>k26 p43 hu p44)
   let p46:=fun hu=>k220 p45 hu
   let p47:=nn (fun hu=>k51 p42 p46 hu)
   let p48:=fun hu=>k262 hu p47
   let p49:=nn (fun hu=>k34 hu p35 p48)
   let p50:=fun hu=>k198 hu p49
   let p51:=fun hu=>k182 p32 hu
   let p52:=nn (fun hu=>k22 p50 hu p51)
   let p53:=fun hu=>k204 p52 hu
   let p54:=fun hu=>k275 hu p47
   let p55:=nn (fun hu=>k39 hu p53 p54)
   let p56:=fun hu=>k196 hu p55
   let p57:=fun hu=>k169 a1 hu
   let p58:=fun hu=>k85 p29 hu
   let p59:=fun hu=>k202 p52 hu
   let p60:=nn (fun hu=>k35 p58 p59 hu)
   let p61:=fun hu=>k195 hu p60
   k21 p56 p57 p61
  have k361:c 35 = 1 → c 44 ≠ 1 → c 42 ≠ 2 → c 33 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k258 hu a0
   let p1:=fun hu=>k279 a0 hu
   let p2:=nn (fun hu=>k49 hu p1 a2)
   let p3:=fun hu=>k295 p2 hu
   let p4:=nn (fun hu=>k51 p3 a1 hu)
   let p5:=fun hu=>k262 hu p4
   let p6:=nn (fun hu=>k34 hu p0 p5)
   let p7:=fun hu=>k198 hu p6
   let p8:=fun hu=>k275 hu p4
   let p9:=nn (fun hu=>k39 a3 hu p8)
   let p10:=fun hu=>k204 hu p9
   k22 p7 p10 a4
  have k362:c 5 = 0 → c 13 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k360 hu a1)
   let p1:=fun hu=>k83 p0 hu
   let p2:=fun hu=>k63 hu a0
   let p3:=fun hu=>k312 hu
   let p4:=fun hu=>k346 a1 hu
   let p5:=nn (fun hu=>k59 p3 hu p4)
   let p6:=fun hu=>k72 hu p5
   let p7:=nn (fun hu=>k2 p2 p6 hu)
   let p8:=fun hu=>k71 p7 hu
   let p9:=fun hu=>k113 a0 hu
   let p10:=fun hu=>k172 a1 hu
   let p11:=fun hu=>k359 hu p8 p9 p10
   let p12:=fun hu=>k91 hu a0
   let p13:=fun hu=>k94 hu a1
   let p14:=nn (fun hu=>k5 p12 p13 hu)
   let p15:=fun hu=>k96 p14 hu
   let p16:=nn (fun hu=>k40 p11 hu p15)
   let p17:=fun hu=>k233 hu p16
   let p18:=nn (fun hu=>k29 hu p17 p8)
   let p19:=fun hu=>k148 hu p18
   let p20:=fun hu=>k110 a0 hu
   let p21:=fun hu=>k80 p0 hu
   let p22:=nn (fun hu=>k11 p20 p21 hu)
   let p23:=fun hu=>k138 p22 hu
   let p24:=nn (fun hu=>k12 p19 hu p23)
   let p25:=fun hu=>k146 p24 hu
   let p26:=fun hu=>k68 p7 hu
   let p27:=nn (fun hu=>k20 hu p25 p26)
   let p28:=fun hu=>k186 p27 hu
   let p29:=fun hu=>k311 hu
   let p30:=fun hu=>k189 p27 hu
   let p31:=fun hu=>k298 hu p5
   let p32:=nn (fun hu=>k50 p30 p31 hu)
   let p33:=fun hu=>k219 hu p32
   let p34:=nn (fun hu=>k26 p29 hu p33)
   let p35:=fun hu=>k220 p34 hu
   let p36:=fun hu=>k294 hu p32
   let p37:=fun hu=>k169 a1 hu
   let p38:=fun hu=>k89 p0 hu
   let p39:=nn (fun hu=>k47 p9 p38 hu)
   let p40:=fun hu=>k288 hu p39
   let p41:=nn (fun hu=>k45 hu p10 p40)
   let p42:=fun hu=>k263 hu p41
   let p43:=fun hu=>k86 p0 hu
   let p44:=nn (fun hu=>k35 p42 p43 hu)
   let p45:=fun hu=>k195 hu p44
   let p46:=nn (fun hu=>k21 hu p37 p45)
   let p47:=fun hu=>k196 p46 hu
   let p48:=fun hu=>k203 hu p44
   let p49:=fun hu=>k361 hu p35 p36 p47 p48
   let p50:=nn (fun hu=>k41 p28 p49 hu)
   let p51:=fun hu=>k185 hu p50
   let p52:=nn (fun hu=>k19 hu p1 p51)
   let p53:=fun hu=>k180 p52 hu
   let p54:=nn (fun hu=>k22 p53 hu p48)
   let p55:=fun hu=>k199 p54 hu
   let p56:=fun hu=>k259 hu p50
   let p57:=nn (fun hu=>k34 hu p55 p56)
   let p58:=fun hu=>k260 p57 hu
   let p59:=fun hu=>k204 p54 hu
   let p60:=nn (fun hu=>k39 p47 p59 hu)
   let p61:=fun hu=>k275 p60 hu
   k51 p58 p35 p61
  have k363:c 10 = 0 → c 25 ≠ 2 → c 34 ≠ 0 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k148 a0 hu
   let p1:=nn (fun hu=>k29 p0 hu a1)
   let p2:=fun hu=>k233 p1 hu
   let p3:=fun hu=>k136 hu a0
   let p4:=nn (fun hu=>k11 p3 a3 hu)
   let p5:=fun hu=>k141 p4 hu
   k40 a2 p2 p5
  have k364:c 18 = 0 → c 35 ≠ 1 → c 13 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k172 a2 hu
   let p1:=fun hu=>k201 a0 hu
   let p2:=nn (fun hu=>k360 hu a2)
   let p3:=fun hu=>k86 p2 hu
   let p4:=nn (fun hu=>k35 p1 p3 hu)
   let p5:=fun hu=>k264 p4 hu
   let p6:=nn (fun hu=>k45 hu p0 p5)
   let p7:=fun hu=>k287 p6 hu
   let p8:=fun hu=>k89 p2 hu
   let p9:=nn (fun hu=>k47 p7 p8 hu)
   let p10:=fun hu=>k237 hu p9
   let p11:=fun hu=>k276 hu p6
   let p12:=fun hu=>k80 p2 hu
   let p13:=fun hu=>k363 hu p10 p11 p12
   let p14:=fun hu=>k180 hu a0
   let p15:=fun hu=>k83 p2 hu
   let p16:=nn (fun hu=>k19 p14 p15 hu)
   let p17:=fun hu=>k144 hu p16
   let p18:=nn (fun hu=>k12 p13 hu p17)
   let p19:=fun hu=>k149 p18 hu
   let p20:=nn (fun hu=>k29 hu p19 p10)
   let p21:=fun hu=>k362 hu a2
   let p22:=fun hu=>k185 p16 hu
   let p23:=nn (fun hu=>k41 hu a1 p22)
   let p24:=fun hu=>k186 hu p23
   let p25:=fun hu=>k146 p18 hu
   let p26:=nn (fun hu=>k20 p24 p25 hu)
   let p27:=fun hu=>k68 hu p26
   k344 p20 p8 p21 p27
  have k365:c 35 = 0 → c 37 = 0 → c 13 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k287 a1 hu
   let p1:=nn (fun hu=>k360 hu a2)
   let p2:=fun hu=>k89 p1 hu
   let p3:=nn (fun hu=>k47 p0 p2 hu)
   let p4:=fun hu=>k237 hu p3
   let p5:=fun hu=>k276 hu a1
   let p6:=fun hu=>k80 p1 hu
   let p7:=fun hu=>k363 hu p4 p5 p6
   let p8:=fun hu=>k183 hu a0
   let p9:=fun hu=>k83 p1 hu
   let p10:=nn (fun hu=>k19 p8 p9 hu)
   let p11:=fun hu=>k144 hu p10
   let p12:=nn (fun hu=>k12 p7 hu p11)
   let p13:=fun hu=>k149 p12 hu
   let p14:=nn (fun hu=>k29 hu p13 p4)
   let p15:=fun hu=>k362 hu a2
   let p16:=fun hu=>k186 hu a0
   let p17:=fun hu=>k146 p12 hu
   let p18:=nn (fun hu=>k20 p16 p17 hu)
   let p19:=fun hu=>k68 hu p18
   k344 p14 p2 p15 p19
  have k366:c 35 ≠ 1 → c 44 ≠ 2 → c 18 ≠ 2 → c 13 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k364 hu a0 a3
   let p1:=nn (fun hu=>k22 p0 hu a2)
   let p2:=fun hu=>k199 p1 hu
   let p3:=fun hu=>k172 a3 hu
   let p4:=fun hu=>k169 a3 hu
   let p5:=nn (fun hu=>k331 p1 hu a1 p4)
   let p6:=fun hu=>k264 p5 hu
   let p7:=nn (fun hu=>k45 hu p3 p6)
   let p8:=fun hu=>k365 hu p7 a3
   let p9:=nn (fun hu=>k41 p8 a0 hu)
   let p10:=fun hu=>k259 hu p9
   let p11:=nn (fun hu=>k34 hu p2 p10)
   let p12:=fun hu=>k260 p11 hu
   let p13:=nn (fun hu=>k51 p12 hu a1)
   let p14:=fun hu=>k296 hu p13
   let p15:=fun hu=>k280 p9 hu
   let p16:=nn (fun hu=>k49 hu p14 p15)
   let p17:=fun hu=>k292 p16 hu
   let p18:=fun hu=>k312 hu
   let p19:=fun hu=>k346 a3 hu
   let p20:=nn (fun hu=>k59 p18 hu p19)
   let p21:=fun hu=>k298 hu p20
   let p22:=fun hu=>k311 hu
   let p23:=fun hu=>k220 hu p13
   let p24:=nn (fun hu=>k26 p22 p23 hu)
   let p25:=fun hu=>k219 p24 hu
   k50 p17 p21 p25
  have k367:c 16 = 2 → c 37 = 0 → c 13 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k287 a1 hu
   let p1:=nn (fun hu=>k360 hu a2)
   let p2:=fun hu=>k89 p1 hu
   let p3:=nn (fun hu=>k47 p0 p2 hu)
   let p4:=fun hu=>k237 hu p3
   let p5:=fun hu=>k276 hu a1
   let p6:=fun hu=>k80 p1 hu
   let p7:=fun hu=>k363 hu p4 p5 p6
   let p8:=fun hu=>k147 hu a0
   let p9:=nn (fun hu=>k12 p7 hu p8)
   let p10:=fun hu=>k362 hu a2
   let p11:=fun hu=>k68 hu a0
   let p12:=fun hu=>k344 hu p2 p10 p11
   let p13:=nn (fun hu=>k29 p12 hu p4)
   k149 p9 p13
  have k368:c 37 = 0 → c 35 = 1 → c 18 ≠ 2 → c 13 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu
   let p1:=fun hu=>k187 hu a1
   let p2:=fun hu=>k367 hu a0 a3
   let p3:=nn (fun hu=>k20 hu p1 p2)
   let p4:=fun hu=>k189 p3 hu
   let p5:=fun hu=>k312 hu
   let p6:=fun hu=>k346 a3 hu
   let p7:=nn (fun hu=>k59 p5 hu p6)
   let p8:=fun hu=>k298 hu p7
   let p9:=nn (fun hu=>k50 p4 p8 hu)
   let p10:=fun hu=>k219 hu p9
   let p11:=nn (fun hu=>k26 p0 hu p10)
   let p12:=fun hu=>k220 p11 hu
   let p13:=fun hu=>k294 hu p9
   let p14:=fun hu=>k169 a3 hu
   let p15:=fun hu=>k263 hu a0
   let p16:=nn (fun hu=>k360 hu a3)
   let p17:=fun hu=>k86 p16 hu
   let p18:=nn (fun hu=>k35 p15 p17 hu)
   let p19:=fun hu=>k195 hu p18
   let p20:=nn (fun hu=>k21 hu p14 p19)
   let p21:=fun hu=>k196 p20 hu
   k361 a1 p12 p13 p21 a2
  have k369:c 44 ≠ 2 → c 18 ≠ 2 → c 13 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k366 hu a0 a1 a2)
   let p1:=fun hu=>k368 hu p0 a1 a2
   let p2:=fun hu=>k172 a2 hu
   let p3:=nn (fun hu=>k45 p1 p2 hu)
   let p4:=fun hu=>k264 hu p3
   let p5:=fun hu=>k169 a2 hu
   let p6:=fun hu=>k331 hu p4 a0 p5
   let p7:=nn (fun hu=>k22 hu p6 a1)
   let p8:=nn (fun hu=>k360 hu a2)
   let p9:=fun hu=>k86 p8 hu
   let p10:=nn (fun hu=>k35 hu p9 p4)
   k201 p7 p10
  have k370:c 16 = 0 → c 37 = 2 → c 13 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k360 hu a2)
   let p1:=fun hu=>k89 p0 hu
   let p2:=fun hu=>k288 a1 hu
   let p3:=nn (fun hu=>k47 hu p1 p2)
   let p4:=fun hu=>k235 hu p3
   let p5:=fun hu=>k66 hu a0
   let p6:=fun hu=>k312 hu
   let p7:=fun hu=>k346 a2 hu
   let p8:=nn (fun hu=>k59 p6 hu p7)
   let p9:=fun hu=>k72 hu p8
   let p10:=nn (fun hu=>k2 p5 p9 hu)
   let p11:=fun hu=>k71 p10 hu
   let p12:=nn (fun hu=>k29 p4 hu p11)
   let p13:=fun hu=>k233 p12 hu
   let p14:=fun hu=>k278 hu a1
   let p15:=nn (fun hu=>k40 hu p13 p14)
   let p16:=fun hu=>k139 hu p15
   let p17:=fun hu=>k80 p0 hu
   let p18:=fun hu=>k145 hu a0
   let p19:=fun hu=>k149 hu p12
   let p20:=nn (fun hu=>k12 p18 p19 hu)
   let p21:=fun hu=>k138 hu p20
   k11 p16 p17 p21
  have k371:c 10 = 2 → c 25 ≠ 0 → c 34 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k138 hu a0
   let p1:=nn (fun hu=>k11 hu a3 p0)
   let p2:=fun hu=>k139 p1 hu
   let p3:=fun hu=>k150 a0 hu
   let p4:=nn (fun hu=>k29 a1 hu p3)
   let p5:=fun hu=>k233 p4 hu
   k40 p2 p5 a2
  have k372:c 35 = 1 → c 16 ≠ 0 → c 42 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k279 a0 hu
   let p1:=nn (fun hu=>k49 hu p0 a2)
   let p2:=fun hu=>k292 p1 hu
   let p3:=fun hu=>k187 hu a0
   let p4:=nn (fun hu=>k20 a1 p3 hu)
   let p5:=fun hu=>k191 p4 hu
   k50 p2 a3 p5
  have k373:c 37 = 2 → c 18 ≠ 2 → c 13 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k360 hu a2)
   let p1:=fun hu=>k86 p0 hu
   let p2:=fun hu=>k264 hu a0
   let p3:=nn (fun hu=>k35 hu p1 p2)
   let p4:=fun hu=>k201 hu p3
   let p5:=nn (fun hu=>k22 p4 hu a1)
   let p6:=fun hu=>k199 p5 hu
   let p7:=nn (fun hu=>k369 hu a1 a2)
   let p8:=fun hu=>k262 hu p7
   let p9:=nn (fun hu=>k34 hu p6 p8)
   let p10:=fun hu=>k257 p9 hu
   let p11:=fun hu=>k370 hu a0 a2
   let p12:=fun hu=>k297 hu p7
   let p13:=fun hu=>k312 hu
   let p14:=fun hu=>k346 a2 hu
   let p15:=nn (fun hu=>k59 p13 hu p14)
   let p16:=fun hu=>k298 hu p15
   let p17:=fun hu=>k372 hu p11 p12 p16
   let p18:=fun hu=>k89 p0 hu
   let p19:=fun hu=>k288 a0 hu
   let p20:=nn (fun hu=>k47 hu p18 p19)
   let p21:=fun hu=>k235 hu p20
   let p22:=fun hu=>k278 hu a0
   let p23:=fun hu=>k80 p0 hu
   let p24:=fun hu=>k371 hu p21 p22 p23
   let p25:=fun hu=>k322 hu p24 p17 p11
   let p26:=fun hu=>k83 p0 hu
   let p27:=nn (fun hu=>k19 p25 p26 hu)
   let p28:=fun hu=>k185 p27 hu
   k41 p10 p17 p28
  have k374:c 18 ≠ 2 → c 13 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k169 a1 hu
   let p1:=fun hu=>k172 a1 hu
   let p2:=fun hu=>k373 hu a0 a1
   let p3:=nn (fun hu=>k45 hu p1 p2)
   let p4:=fun hu=>k263 hu p3
   let p5:=nn (fun hu=>k360 hu a1)
   let p6:=fun hu=>k86 p5 hu
   let p7:=nn (fun hu=>k35 p4 p6 hu)
   let p8:=fun hu=>k195 hu p7
   let p9:=nn (fun hu=>k21 hu p0 p8)
   let p10:=fun hu=>k196 p9 hu
   let p11:=fun hu=>k368 p3 hu a0 a1
   let p12:=fun hu=>k364 hu p11 a1
   let p13:=nn (fun hu=>k22 p12 hu a0)
   let p14:=fun hu=>k204 p13 hu
   let p15:=nn (fun hu=>k369 hu a0 a1)
   let p16:=fun hu=>k275 hu p15
   k39 p10 p14 p16
  have k375:c 13 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k360 hu a0)
   let p1:=fun hu=>k83 p0 hu
   let p2:=nn (fun hu=>k374 hu a0)
   let p3:=fun hu=>k182 hu p2
   let p4:=nn (fun hu=>k19 hu p1 p3)
   let p5:=fun hu=>k89 p0 hu
   let p6:=fun hu=>k86 p0 hu
   let p7:=fun hu=>k203 p2 hu
   let p8:=nn (fun hu=>k35 hu p6 p7)
   let p9:=fun hu=>k263 p8 hu
   let p10:=fun hu=>k172 a0 hu
   let p11:=nn (fun hu=>k45 p9 p10 hu)
   let p12:=fun hu=>k288 p11 hu
   let p13:=nn (fun hu=>k47 hu p5 p12)
   let p14:=fun hu=>k235 hu p13
   let p15:=fun hu=>k278 hu p11
   let p16:=fun hu=>k80 p0 hu
   let p17:=fun hu=>k371 hu p14 p15 p16
   let p18:=fun hu=>k370 hu p11 a0
   let p19:=nn (fun hu=>k322 p4 p17 hu p18)
   let p20:=fun hu=>k258 hu p19
   let p21:=fun hu=>k200 p2 hu
   let p22:=nn (fun hu=>k34 hu p20 p21)
   let p23:=fun hu=>k205 p2 hu
   let p24:=fun hu=>k169 a0 hu
   let p25:=fun hu=>k328 hu p23 p24
   let p26:=fun hu=>k312 hu
   let p27:=fun hu=>k346 a0 hu
   let p28:=nn (fun hu=>k59 p26 hu p27)
   let p29:=fun hu=>k298 hu p28
   let p30:=nn (fun hu=>k372 p19 p18 hu p29)
   let p31:=fun hu=>k297 p30 hu
   let p32:=nn (fun hu=>k51 hu p25 p31)
   k260 p22 p32
  have k376:c 27 = 2 → c 8 ≠ 1 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k352 p0 hu a2
   let p2:=fun hu=>k307 hu a2
   let p3:=nn (fun hu=>k61 hu p1 p2)
   let p4:=fun hu=>k107 hu p3
   let p5:=fun hu=>k106 hu a0
   let p6:=nn (fun hu=>k6 p4 hu p5)
   let p7:=fun hu=>k99 p6 hu
   let p8:=fun hu=>k156 hu a2
   let p9:=nn (fun hu=>k13 hu p7 p8)
   let p10:=fun hu=>k124 hu p9
   let p11:=fun hu=>k316 hu
   let p12:=fun hu=>k248 a0 hu
   let p13:=nn (fun hu=>k48 hu p11 p12)
   let p14:=fun hu=>k222 hu p13
   let p15:=fun hu=>k102 p6 hu
   let p16:=nn (fun hu=>k27 p14 p15 hu)
   let p17:=fun hu=>k129 hu p16
   k9 p10 a1 p17
  have k377:c 36 = 1 → c 48 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k285 a0 hu
   let p1:=nn (fun hu=>k57 hu p0 a1)
   let p2:=fun hu=>k255 hu p1
   let p3:=fun hu=>k315 hu
   let p4:=fun hu=>k227 hu a0
   let p5:=nn (fun hu=>k28 a2 p4 hu)
   let p6:=fun hu=>k225 p5 hu
   k33 p2 p3 p6
  have k378:c 36 ≠ 2 → c 27 ≠ 2 → c 36 ≠ 1 → c 12 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k43 hu a2 a0)
   let p1:=fun hu=>k163 hu p0
   let p2:=nn (fun hu=>k14 p1 hu a3)
   let p3:=nn (fun hu=>k348 p2 a4 a0 hu)
   let p4:=fun hu=>k252 hu p3
   let p5:=nn (fun hu=>k32 hu p4 a1)
   let p6:=fun hu=>k317 hu
   let p7:=fun hu=>k161 p2 hu
   let p8:=nn (fun hu=>k38 a4 p7 hu)
   let p9:=fun hu=>k269 p8 hu
   let p10:=nn (fun hu=>k52 hu p6 p9)
   k249 p5 p10
  have k379:c 27 ≠ 2 → c 36 ≠ 1 → c 12 ≠ 2 → c 32 ≠ 0 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k378 hu a0 a1 a2 a3)
   let p1:=fun hu=>k283 p0 hu
   let p2:=nn (fun hu=>k53 a4 hu p1)
   let p3:=fun hu=>k252 hu p2
   let p4:=nn (fun hu=>k32 hu p3 a0)
   let p5:=fun hu=>k249 p4 hu
   let p6:=fun hu=>k317 hu
   let p7:=fun hu=>k271 hu p2
   let p8:=nn (fun hu=>k38 a3 p7 hu)
   let p9:=fun hu=>k269 p8 hu
   k52 p5 p6 p9
  have k380:c 26 = 2 → c 32 ≠ 0 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=fun hu=>k313 hu
   let p2:=fun hu=>k212 hu a2
   let p3:=nn (fun hu=>k24 hu p1 p2)
   let p4:=fun hu=>k208 p3 hu
   let p5:=fun hu=>k377 hu p0 p4
   let p6:=fun hu=>k159 hu a0
   let p7:=fun hu=>k375 hu
   let p8:=fun hu=>k352 p7 hu a2
   let p9:=fun hu=>k307 hu a2
   let p10:=nn (fun hu=>k61 hu p8 p9)
   let p11:=fun hu=>k300 hu p10
   let p12:=nn (fun hu=>k379 hu p5 p6 a1 p11)
   let p13:=nn (fun hu=>k376 p12 hu a2)
   let p14:=fun hu=>k134 p13 hu
   let p15:=fun hu=>k243 a0 hu
   let p16:=nn (fun hu=>k56 hu p14 p15)
   let p17:=fun hu=>k77 hu p16
   let p18:=fun hu=>k308 hu
   let p19:=fun hu=>k316 hu
   let p20:=fun hu=>k248 p12 hu
   let p21:=nn (fun hu=>k48 hu p19 p20)
   let p22:=fun hu=>k222 hu p21
   let p23:=fun hu=>k107 hu p10
   let p24:=fun hu=>k106 hu p12
   let p25:=nn (fun hu=>k6 p23 hu p24)
   let p26:=fun hu=>k102 p25 hu
   let p27:=nn (fun hu=>k27 p22 p26 hu)
   let p28:=fun hu=>k75 hu p27
   k3 p17 p18 p28
  have k381:c 27 = 2 → c 8 = 1 → c 48 ≠ 2 → c 26 ≠ 2 → c 38 ≠ 0 → c 32 ≠ 0 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k314 hu
   let p1:=fun hu=>k308 hu
   let p2:=fun hu=>k316 hu
   let p3:=fun hu=>k248 a0 hu
   let p4:=nn (fun hu=>k48 hu p2 p3)
   let p5:=fun hu=>k222 hu p4
   let p6:=fun hu=>k128 a1 hu
   let p7:=nn (fun hu=>k27 p5 p6 hu)
   let p8:=fun hu=>k75 hu p7
   let p9:=nn (fun hu=>k3 hu p1 p8)
   let p10:=fun hu=>k77 p9 hu
   let p11:=fun hu=>k134 a1 hu
   let p12:=nn (fun hu=>k56 p10 p11 hu)
   let p13:=fun hu=>k215 hu p12
   let p14:=nn (fun hu=>k25 hu p0 p13)
   let p15:=fun hu=>k216 p14 hu
   let p16:=nn (fun hu=>k57 p15 hu a2)
   let p17:=fun hu=>k245 hu p16
   let p18:=nn (fun hu=>k30 hu p17 a3)
   let p19:=fun hu=>k157 hu p18
   let p20:=fun hu=>k253 a0 hu
   let p21:=nn (fun hu=>k53 a6 hu p20)
   let p22:=fun hu=>k271 hu p21
   let p23:=nn (fun hu=>k38 a5 p22 hu)
   let p24:=fun hu=>k162 hu p23
   let p25:=nn (fun hu=>k14 p19 hu p24)
   let p26:=fun hu=>k167 p25 hu
   let p27:=fun hu=>k238 p18 hu
   let p28:=fun hu=>k131 a1 hu
   let p29:=nn (fun hu=>k37 p27 p28 hu)
   let p30:=fun hu=>k267 p29 hu
   k46 a4 p26 p30
  have k382:c 8 = 1 → c 48 ≠ 2 → c 13 = 0 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k313 hu
   let p1:=fun hu=>k212 hu a3
   let p2:=nn (fun hu=>k24 hu p0 p1)
   let p3:=fun hu=>k208 p2 hu
   let p4:=fun hu=>k377 hu a1 p3
   let p5:=fun hu=>k170 a2 hu
   let p6:=fun hu=>k380 hu p5 a3
   let p7:=fun hu=>k173 a2 hu
   let p8:=fun hu=>k17 a2 hu
   let p9:=fun hu=>k352 p8 hu a3
   let p10:=fun hu=>k307 hu a3
   let p11:=nn (fun hu=>k61 hu p9 p10)
   let p12:=fun hu=>k300 hu p11
   let p13:=fun hu=>k381 hu a0 a1 p6 p7 p5 p12
   let p14:=nn (fun hu=>k379 p13 p4 hu p5 p12)
   let p15:=fun hu=>k165 p14 hu
   let p16:=nn (fun hu=>k43 hu p4 p15)
   let p17:=fun hu=>k284 p16 hu
   let p18:=nn (fun hu=>k57 p17 hu a1)
   let p19:=fun hu=>k245 hu p18
   let p20:=nn (fun hu=>k30 hu p19 p6)
   let p21:=fun hu=>k241 p20 hu
   let p22:=fun hu=>k134 a0 hu
   let p23:=nn (fun hu=>k56 p21 p22 hu)
   let p24:=fun hu=>k10 hu a0
   let p25:=fun hu=>k156 hu a3
   let p26:=nn (fun hu=>k349 p23 p24 hu p25)
   let p27:=fun hu=>k105 p26 hu
   let p28:=nn (fun hu=>k32 hu p27 p13)
   let p29:=fun hu=>k247 p28 hu
   let p30:=fun hu=>k316 hu
   let p31:=fun hu=>k308 hu
   let p32:=fun hu=>k78 hu p23
   let p33:=nn (fun hu=>k3 hu p31 p32)
   let p34:=fun hu=>k74 p33 hu
   let p35:=fun hu=>k128 a0 hu
   let p36:=nn (fun hu=>k27 p34 p35 hu)
   let p37:=fun hu=>k223 p36 hu
   k48 p29 p30 p37
  have k383:c 48 ≠ 2 → c 13 = 0 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k382 hu a0 a1 a2
   let p1:=fun hu=>k313 hu
   let p2:=fun hu=>k212 hu a2
   let p3:=nn (fun hu=>k24 hu p1 p2)
   let p4:=fun hu=>k208 p3 hu
   let p5:=fun hu=>k377 hu a0 p4
   let p6:=fun hu=>k376 hu p0 a2
   let p7:=fun hu=>k170 a1 hu
   let p8:=fun hu=>k17 a1 hu
   let p9:=fun hu=>k352 p8 hu a2
   let p10:=fun hu=>k307 hu a2
   let p11:=nn (fun hu=>k61 hu p9 p10)
   let p12:=fun hu=>k300 hu p11
   let p13:=nn (fun hu=>k379 p6 p5 hu p7 p12)
   let p14:=fun hu=>k165 p13 hu
   let p15:=nn (fun hu=>k43 hu p5 p14)
   let p16:=fun hu=>k284 p15 hu
   let p17:=nn (fun hu=>k57 p16 hu a0)
   let p18:=fun hu=>k245 hu p17
   let p19:=fun hu=>k380 hu p7 a2
   let p20:=nn (fun hu=>k30 hu p18 p19)
   let p21:=fun hu=>k238 p20 hu
   let p22:=fun hu=>k15 hu p13
   let p23:=fun hu=>k173 a1 hu
   let p24:=fun hu=>k326 hu p22 p23 p19
   let p25:=nn (fun hu=>k37 p21 p24 hu)
   let p26:=fun hu=>k132 hu p25
   let p27:=nn (fun hu=>k9 hu p0 p26)
   let p28:=fun hu=>k124 p27 hu
   let p29:=fun hu=>k318 hu
   let p30:=fun hu=>k304 hu a2
   let p31:=nn (fun hu=>k60 hu p29 p30)
   let p32:=fun hu=>k178 hu p31
   let p33:=fun hu=>k177 hu p25
   let p34:=nn (fun hu=>k18 p32 hu p33)
   let p35:=fun hu=>k152 hu p34
   let p36:=fun hu=>k156 hu a2
   k13 p28 p35 p36
  have k384:c 31 = 2 → c 8 ≠ 1 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k132 hu a0
   let p1:=nn (fun hu=>k9 hu a1 p0)
   let p2:=fun hu=>k124 p1 hu
   let p3:=fun hu=>k156 hu a2
   let p4:=nn (fun hu=>k13 p2 hu p3)
   let p5:=fun hu=>k318 hu
   let p6:=fun hu=>k304 hu a2
   let p7:=nn (fun hu=>k60 hu p5 p6)
   let p8:=fun hu=>k178 hu p7
   let p9:=fun hu=>k177 hu a0
   let p10:=nn (fun hu=>k18 p8 hu p9)
   k152 p4 p10
  have k385:c 31 = 0 → c 8 ≠ 1 → c 47 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 hu a0
   let p1:=nn (fun hu=>k30 p0 hu a3)
   let p2:=fun hu=>k242 p1 hu
   let p3:=fun hu=>k130 hu a0
   let p4:=nn (fun hu=>k9 p3 a1 hu)
   let p5:=fun hu=>k135 p4 hu
   k56 a2 p2 p5
  have k386:c 8 ≠ 1 → c 13 = 0 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k383 hu a1 a2)
   let p1:=fun hu=>k286 hu p0
   let p2:=fun hu=>k376 hu a0 a2
   let p3:=fun hu=>k314 hu
   let p4:=fun hu=>k217 hu p0
   let p5:=nn (fun hu=>k25 hu p3 p4)
   let p6:=fun hu=>k214 p5 hu
   let p7:=fun hu=>k170 a1 hu
   let p8:=fun hu=>k380 hu p7 a2
   let p9:=fun hu=>k385 hu a0 p6 p8
   let p10:=fun hu=>k384 hu a0 a2
   let p11:=nn (fun hu=>k37 p9 hu p10)
   let p12:=fun hu=>k173 a1 hu
   let p13:=nn (fun hu=>k326 p11 hu p12 p8)
   let p14:=fun hu=>k164 p13 hu
   let p15:=fun hu=>k15 p13 hu
   k378 p1 p2 p14 p15 p7
  have k387:c 13 = 0 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k17 a0 hu
   let p1:=fun hu=>k352 p0 hu a1
   let p2:=fun hu=>k307 hu a1
   let p3:=nn (fun hu=>k61 hu p1 p2)
   let p4:=fun hu=>k300 hu p3
   let p5:=fun hu=>k316 hu
   let p6:=fun hu=>k308 hu
   let p7:=fun hu=>k314 hu
   let p8:=nn (fun hu=>k383 hu a0 a1)
   let p9:=fun hu=>k217 hu p8
   let p10:=nn (fun hu=>k25 hu p7 p9)
   let p11:=fun hu=>k214 p10 hu
   let p12:=nn (fun hu=>k386 hu a0 a1)
   let p13:=fun hu=>k134 p12 hu
   let p14:=nn (fun hu=>k56 p11 p13 hu)
   let p15:=fun hu=>k78 hu p14
   let p16:=nn (fun hu=>k3 hu p6 p15)
   let p17:=fun hu=>k74 p16 hu
   let p18:=fun hu=>k128 p12 hu
   let p19:=nn (fun hu=>k27 p17 p18 hu)
   let p20:=fun hu=>k223 p19 hu
   let p21:=nn (fun hu=>k48 hu p5 p20)
   let p22:=fun hu=>k247 hu p21
   let p23:=fun hu=>k10 hu p12
   let p24:=fun hu=>k156 hu a1
   let p25:=nn (fun hu=>k349 p14 p23 hu p24)
   let p26:=fun hu=>k105 p25 hu
   let p27:=nn (fun hu=>k32 p22 p26 hu)
   let p28:=fun hu=>k253 p27 hu
   let p29:=nn (fun hu=>k53 p4 hu p28)
   let p30:=fun hu=>k282 hu p29
   let p31:=fun hu=>k286 hu p8
   let p32:=nn (fun hu=>k43 hu p30 p31)
   let p33:=fun hu=>k163 hu p32
   let p34:=fun hu=>k170 a0 hu
   let p35:=fun hu=>k271 hu p29
   let p36:=nn (fun hu=>k38 p34 p35 hu)
   let p37:=fun hu=>k162 hu p36
   let p38:=nn (fun hu=>k14 p33 hu p37)
   let p39:=fun hu=>k158 p38 hu
   let p40:=fun hu=>k380 hu p34 a1
   let p41:=nn (fun hu=>k30 hu p39 p40)
   let p42:=fun hu=>k238 p41 hu
   let p43:=fun hu=>k131 p12 hu
   let p44:=fun hu=>k173 a0 hu
   let p45:=fun hu=>k167 p38 hu
   let p46:=nn (fun hu=>k46 p44 p45 hu)
   let p47:=fun hu=>k267 hu p46
   k37 p42 p43 p47
  have k388:c 47 = 2 → c 27 ≠ 2 → c 8 = 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k10 hu a2
   let p1:=nn (fun hu=>k349 a0 p0 hu a3)
   let p2:=fun hu=>k105 p1 hu
   let p3:=nn (fun hu=>k32 hu p2 a1)
   let p4:=fun hu=>k247 p3 hu
   let p5:=fun hu=>k316 hu
   let p6:=fun hu=>k308 hu
   let p7:=fun hu=>k78 hu a0
   let p8:=nn (fun hu=>k3 hu p6 p7)
   let p9:=fun hu=>k74 p8 hu
   let p10:=fun hu=>k128 a2 hu
   let p11:=nn (fun hu=>k27 p9 p10 hu)
   let p12:=fun hu=>k223 p11 hu
   k48 p4 p5 p12
  have k389:c 46 = 2 → c 48 ≠ 1 → c 8 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k134 a2 hu
   let p1:=fun hu=>k253 hu a0
   let p2:=fun hu=>k156 hu a3
   let p3:=fun hu=>k388 hu p1 a2 p2
   let p4:=nn (fun hu=>k56 hu p0 p3)
   let p5:=fun hu=>k214 hu p4
   let p6:=fun hu=>k314 hu
   let p7:=nn (fun hu=>k25 p5 p6 hu)
   let p8:=fun hu=>k217 p7 hu
   let p9:=fun hu=>k313 hu
   let p10:=fun hu=>k212 hu a3
   let p11:=nn (fun hu=>k24 hu p9 p10)
   let p12:=fun hu=>k208 p11 hu
   let p13:=fun hu=>k377 hu p8 p12
   let p14:=fun hu=>k283 hu a0
   let p15:=nn (fun hu=>k43 hu p13 p14)
   let p16:=nn (fun hu=>k57 hu a1 p8)
   k284 p15 p16
  have k390:c 48 ≠ 1 → c 12 ≠ 1 → c 8 = 1 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k134 a2 hu
   let p1:=fun hu=>k375 hu
   let p2:=fun hu=>k352 p1 hu a3
   let p3:=fun hu=>k307 hu a3
   let p4:=nn (fun hu=>k61 hu p2 p3)
   let p5:=fun hu=>k300 hu p4
   let p6:=fun hu=>k389 hu a0 a2 a3
   let p7:=nn (fun hu=>k53 p5 hu p6)
   let p8:=fun hu=>k271 hu p7
   let p9:=fun hu=>k387 hu a3
   let p10:=nn (fun hu=>k16 p9 p1 hu)
   let p11:=fun hu=>k171 p10 hu
   let p12:=nn (fun hu=>k38 hu p8 p11)
   let p13:=fun hu=>k268 p12 hu
   let p14:=fun hu=>k317 hu
   let p15:=nn (fun hu=>k52 p13 p14 hu)
   let p16:=fun hu=>k250 hu p15
   let p17:=fun hu=>k156 hu a3
   let p18:=fun hu=>k388 hu p16 a2 p17
   let p19:=nn (fun hu=>k56 hu p0 p18)
   let p20:=fun hu=>k214 hu p19
   let p21:=fun hu=>k314 hu
   let p22:=nn (fun hu=>k25 p20 p21 hu)
   let p23:=fun hu=>k282 hu p7
   let p24:=fun hu=>k160 hu p12
   let p25:=nn (fun hu=>k14 p24 a1 hu)
   let p26:=fun hu=>k165 p25 hu
   let p27:=nn (fun hu=>k43 hu p23 p26)
   let p28:=fun hu=>k284 p27 hu
   let p29:=nn (fun hu=>k57 p28 a0 hu)
   k217 p22 p29
  have k391:c 31 ≠ 2 → c 8 = 1 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k131 a1 hu
   let p1:=nn (fun hu=>k37 hu p0 a0)
   let p2:=fun hu=>k265 p1 hu
   let p3:=fun hu=>k387 hu a2
   let p4:=fun hu=>k375 hu
   let p5:=nn (fun hu=>k16 p3 p4 hu)
   let p6:=fun hu=>k174 p5 hu
   let p7:=nn (fun hu=>k46 p2 hu p6)
   let p8:=fun hu=>k167 hu p7
   let p9:=fun hu=>k238 hu p1
   let p10:=nn (fun hu=>k390 hu p8 a1 a2)
   let p11:=fun hu=>k245 hu p10
   let p12:=nn (fun hu=>k30 p9 p11 hu)
   let p13:=fun hu=>k159 hu p12
   let p14:=nn (fun hu=>k14 hu p8 p13)
   let p15:=nn (fun hu=>k380 p12 hu a2)
   k160 p14 p15
  have k392:c 27 = 2 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k352 p0 hu a1
   let p2:=fun hu=>k307 hu a1
   let p3:=nn (fun hu=>k61 hu p1 p2)
   let p4:=fun hu=>k300 hu p3
   let p5:=fun hu=>k317 hu
   let p6:=fun hu=>k250 a0 hu
   let p7:=nn (fun hu=>k52 hu p5 p6)
   let p8:=fun hu=>k268 hu p7
   let p9:=fun hu=>k387 hu a1
   let p10:=nn (fun hu=>k16 p9 p0 hu)
   let p11:=fun hu=>k171 p10 hu
   let p12:=nn (fun hu=>k38 p8 hu p11)
   let p13:=fun hu=>k271 p12 hu
   let p14:=fun hu=>k253 a0 hu
   k53 p4 p13 p14
  have k393:c 8 = 1 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k134 a0 hu
   let p1:=fun hu=>k392 hu a1
   let p2:=fun hu=>k156 hu a1
   let p3:=fun hu=>k388 hu p1 a0 p2
   let p4:=nn (fun hu=>k56 hu p0 p3)
   let p5:=fun hu=>k241 hu p4
   let p6:=nn (fun hu=>k391 hu a0 a1)
   let p7:=fun hu=>k240 hu p6
   let p8:=nn (fun hu=>k30 p5 hu p7)
   let p9:=fun hu=>k245 p8 hu
   let p10:=fun hu=>k158 hu p8
   k390 p9 p10 a0 a1
  have k394:c 26 = 1 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k158 hu a0
   let p1:=fun hu=>k245 a0 hu
   let p2:=fun hu=>k239 a0 hu
   let p3:=fun hu=>k393 hu a1
   let p4:=fun hu=>k384 hu p3 a1
   let p5:=nn (fun hu=>k37 hu p2 p4)
   let p6:=fun hu=>k31 a0 hu
   let p7:=nn (fun hu=>k385 p5 p3 hu p6)
   let p8:=fun hu=>k214 hu p7
   let p9:=fun hu=>k314 hu
   let p10:=nn (fun hu=>k25 p8 p9 hu)
   let p11:=fun hu=>k217 p10 hu
   let p12:=nn (fun hu=>k57 hu p1 p11)
   let p13:=fun hu=>k284 hu p12
   let p14:=fun hu=>k313 hu
   let p15:=fun hu=>k212 hu a1
   let p16:=nn (fun hu=>k24 hu p14 p15)
   let p17:=fun hu=>k208 p16 hu
   let p18:=fun hu=>k377 hu p11 p17
   let p19:=nn (fun hu=>k43 p13 p18 hu)
   let p20:=fun hu=>k165 hu p19
   let p21:=nn (fun hu=>k14 hu p0 p20)
   let p22:=fun hu=>k392 hu a1
   let p23:=fun hu=>k375 hu
   let p24:=fun hu=>k352 p23 hu a1
   let p25:=fun hu=>k307 hu a1
   let p26:=nn (fun hu=>k61 hu p24 p25)
   let p27:=fun hu=>k300 hu p26
   let p28:=nn (fun hu=>k379 p22 p18 p20 hu p27)
   k160 p21 p28
  have k395:c 52 = 2 → False :=fun a0=>
   let p0:=fun hu=>k393 hu a0
   let p1:=fun hu=>k384 hu p0 a0
   let p2:=fun hu=>k318 hu
   let p3:=fun hu=>k304 hu a0
   let p4:=nn (fun hu=>k60 hu p2 p3)
   let p5:=fun hu=>k178 hu p4
   let p6:=fun hu=>k353 hu p1 p5
   let p7:=fun hu=>k387 hu a0
   let p8:=fun hu=>k375 hu
   let p9:=nn (fun hu=>k16 p7 p8 hu)
   let p10:=fun hu=>k174 p9 hu
   let p11:=nn (fun hu=>k46 p6 hu p10)
   let p12:=fun hu=>k167 hu p11
   let p13:=fun hu=>k266 hu p11
   let p14:=nn (fun hu=>k37 hu p13 p1)
   let p15:=fun hu=>k238 hu p14
   let p16:=fun hu=>k394 hu a0
   let p17:=nn (fun hu=>k30 p15 p16 hu)
   let p18:=fun hu=>k159 hu p17
   let p19:=nn (fun hu=>k14 hu p12 p18)
   let p20:=fun hu=>k392 hu a0
   let p21:=fun hu=>k246 p17 hu
   let p22:=fun hu=>k313 hu
   let p23:=fun hu=>k212 hu a0
   let p24:=nn (fun hu=>k24 hu p22 p23)
   let p25:=fun hu=>k208 p24 hu
   let p26:=fun hu=>k377 hu p21 p25
   let p27:=fun hu=>k352 p8 hu a0
   let p28:=fun hu=>k307 hu a0
   let p29:=nn (fun hu=>k61 hu p27 p28)
   let p30:=fun hu=>k300 hu p29
   let p31:=nn (fun hu=>k379 p20 p26 p18 hu p30)
   k160 p19 p31
  have k396:c 14 = 0 → c 38 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k175 a0 hu
   let p1:=nn (fun hu=>k37 p0 hu a2)
   let p2:=fun hu=>k266 p1 hu
   let p3:=fun hu=>k116 hu a0
   let p4:=fun hu=>k309 hu
   let p5:=nn (fun hu=>k8 p3 p4 hu)
   let p6:=fun hu=>k119 p5 hu
   k46 a1 p2 p6
  have k397:c 46 ≠ 0 → c 51 ≠ 1 → c 32 ≠ 0 → c 48 ≠ 2 → c 12 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k379 a5 hu a4 a2 a0)
   let p1:=nn (fun hu=>k377 p0 a3 hu)
   let p2:=fun hu=>k229 p1 hu
   let p3:=fun hu=>k282 p0 hu
   let p4:=nn (fun hu=>k53 a0 p3 hu)
   let p5:=fun hu=>k302 p4 hu
   k61 p2 a1 p5
  have k398:c 52 = 1 → c 11 ≠ 2 → c 32 ≠ 0 → c 48 ≠ 2 → c 12 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k155 hu a0
   let p1:=nn (fun hu=>k13 hu p0 a1)
   let p2:=fun hu=>k98 hu p1
   let p3:=fun hu=>k306 hu a0
   let p4:=nn (fun hu=>k397 hu p3 a2 a3 a4 a5)
   let p5:=fun hu=>k251 hu p4
   let p6:=nn (fun hu=>k32 p5 hu a5)
   let p7:=fun hu=>k105 hu p6
   let p8:=fun hu=>k300 p4 hu
   let p9:=nn (fun hu=>k61 p8 p3 hu)
   let p10:=fun hu=>k109 hu p9
   k6 p2 p7 p10
  have k399:c 11 ≠ 2 → c 14 ≠ 0 → c 32 ≠ 0 → c 48 ≠ 2 → c 12 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k398 hu a0 a2 a3 a4 a5
   let p1:=fun hu=>k395 hu
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k154 hu p2
   let p4:=nn (fun hu=>k13 p3 hu a0)
   let p5:=fun hu=>k152 p4 hu
   let p6:=fun hu=>k303 hu p2
   let p7:=fun hu=>k318 hu
   let p8:=nn (fun hu=>k60 p6 p7 hu)
   let p9:=fun hu=>k179 hu p8
   k18 a1 p5 p9
  have k400:c 26 = 2 → c 12 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k159 hu a0
   let p1:=nn (fun hu=>k14 hu a1 p0)
   let p2:=fun hu=>k166 p1 hu
   let p3:=fun hu=>k240 a0 hu
   let p4:=fun hu=>k396 hu p2 p3
   let p5:=fun hu=>k160 p1 hu
   let p6:=fun hu=>k246 a0 hu
   let p7:=nn (fun hu=>k399 hu p4 p5 p6 p0 a2)
   let p8:=fun hu=>k126 hu p7
   let p9:=nn (fun hu=>k9 hu a3 p8)
   let p10:=fun hu=>k130 p9 hu
   let p11:=fun hu=>k153 p7 hu
   let p12:=nn (fun hu=>k18 p4 hu p11)
   let p13:=fun hu=>k176 p12 hu
   k37 p10 p13 p3
  have k401:c 52 = 0 → c 46 ≠ 1 → c 24 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k211 hu a0
   let p1:=fun hu=>k313 hu
   let p2:=nn (fun hu=>k24 p0 p1 hu)
   let p3:=fun hu=>k209 p2 hu
   let p4:=nn (fun hu=>k28 a2 hu p3)
   let p5:=fun hu=>k227 p4 hu
   let p6:=nn (fun hu=>k43 hu p5 a3)
   let p7:=fun hu=>k281 p6 hu
   let p8:=fun hu=>k305 hu a0
   let p9:=fun hu=>k230 p4 hu
   let p10:=nn (fun hu=>k61 p8 p9 hu)
   let p11:=fun hu=>k302 hu p10
   k53 p7 a1 p11
  have k402:c 4 = 1 → c 23 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k105 a0 hu
   let p1:=nn (fun hu=>k32 hu p0 a2)
   let p2:=fun hu=>k247 p1 hu
   let p3:=fun hu=>k316 hu
   let p4:=fun hu=>k102 a0 hu
   let p5:=nn (fun hu=>k27 a1 p4 hu)
   let p6:=fun hu=>k223 p5 hu
   k48 p2 p3 p6
  have k403:c 51 = 2 → c 46 ≠ 1 → c 24 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k302 hu a0
   let p1:=nn (fun hu=>k53 hu a1 p0)
   let p2:=fun hu=>k281 hu p1
   let p3:=fun hu=>k231 hu a0
   let p4:=nn (fun hu=>k28 a2 hu p3)
   let p5:=fun hu=>k227 p4 hu
   k43 p2 p5 a3
  have k404:c 8 = 0 → c 4 ≠ 0 → c 11 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k127 a0 hu
   let p1:=fun hu=>k402 hu p0 a3
   let p2:=nn (fun hu=>k6 a1 p1 hu)
   let p3:=fun hu=>k124 a0 hu
   let p4:=nn (fun hu=>k13 p3 a2 hu)
   k100 p2 p4
  have k405:c 46 ≠ 1 → c 24 ≠ 0 → c 36 ≠ 2 → c 31 ≠ 0 → c 12 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k401 hu a0 a1 a2
   let p1:=fun hu=>k395 hu
   let p2:=nn (fun hu=>k62 p0 hu p1)
   let p3:=fun hu=>k306 hu p2
   let p4:=fun hu=>k403 hu a0 a1 a2
   let p5:=nn (fun hu=>k61 hu p3 p4)
   let p6:=fun hu=>k107 hu p5
   let p7:=fun hu=>k155 hu p2
   let p8:=fun hu=>k404 hu p6 p7 a5
   let p9:=nn (fun hu=>k9 p8 a6 hu)
   let p10:=fun hu=>k132 p9 hu
   let p11:=nn (fun hu=>k37 a3 hu p10)
   let p12:=fun hu=>k400 hu a4 a5 a6
   let p13:=nn (fun hu=>k326 p11 a4 hu p12)
   let p14:=fun hu=>k126 p9 hu
   let p15:=nn (fun hu=>k13 hu p7 p14)
   let p16:=fun hu=>k151 p15 hu
   k353 p13 p10 p16
  have k406:c 11 ≠ 1 → c 4 ≠ 0 → c 31 ≠ 0 → c 12 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k404 hu a1 a0 a4
   let p1:=nn (fun hu=>k9 p0 a5 hu)
   let p2:=fun hu=>k132 p1 hu
   let p3:=nn (fun hu=>k37 a2 hu p2)
   let p4:=fun hu=>k400 hu a3 a4 a5
   let p5:=nn (fun hu=>k326 p3 a3 hu p4)
   let p6:=fun hu=>k126 p1 hu
   let p7:=nn (fun hu=>k13 hu a0 p6)
   let p8:=fun hu=>k151 p7 hu
   k353 p5 p2 p8
  have k407:c 24 ≠ 0 → c 36 ≠ 2 → c 8 ≠ 1 → c 31 ≠ 0 → c 12 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k405 hu a0 a1 a3 a4 a5 a2)
   let p1:=fun hu=>k252 hu p0
   let p2:=nn (fun hu=>k32 hu p1 a5)
   let p3:=fun hu=>k104 hu p2
   let p4:=nn (fun hu=>k406 hu p3 a3 a4 a5 a2)
   let p5:=fun hu=>k155 p4 hu
   let p6:=fun hu=>k395 hu
   let p7:=nn (fun hu=>k62 hu p5 p6)
   let p8:=fun hu=>k305 hu p7
   let p9:=fun hu=>k301 p0 hu
   let p10:=fun hu=>k99 hu p4
   let p11:=nn (fun hu=>k6 p3 p10 hu)
   let p12:=fun hu=>k109 p11 hu
   k61 p8 p9 p12
  have k408:c 12 ≠ 1 → c 48 ≠ 1 → c 26 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k400 hu a0 a3 a4
   let p1:=nn (fun hu=>k30 hu a2 p0)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k14 p2 a0 hu)
   let p4:=fun hu=>k165 p3 hu
   let p5:=fun hu=>k238 p1 hu
   let p6:=nn (fun hu=>k407 hu p4 a4 p5 a0 a3)
   let p7:=fun hu=>k315 hu
   let p8:=fun hu=>k244 p1 hu
   let p9:=nn (fun hu=>k57 p8 a1 hu)
   let p10:=fun hu=>k256 hu p9
   let p11:=nn (fun hu=>k33 hu p7 p10)
   k224 p6 p11
  have k409:c 52 = 0 → c 4 ≠ 0 → c 36 ≠ 2 → c 24 ≠ 0 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k305 hu a0
   let p1:=nn (fun hu=>k401 a0 hu a3 a2)
   let p2:=fun hu=>k301 p1 hu
   let p3:=nn (fun hu=>k61 p0 p2 hu)
   let p4:=fun hu=>k109 hu p3
   let p5:=nn (fun hu=>k6 a1 hu p4)
   let p6:=fun hu=>k99 p5 hu
   let p7:=fun hu=>k404 hu a1 p6 a4
   let p8:=nn (fun hu=>k9 p7 a5 hu)
   let p9:=fun hu=>k154 hu a0
   let p10:=nn (fun hu=>k13 p9 p6 hu)
   k126 p8 p10
  have k410:c 4 ≠ 0 → c 38 = 0 → c 36 ≠ 2 → c 24 ≠ 0 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k409 hu a0 a2 a3 a4 a5
   let p1:=fun hu=>k395 hu
   let p2:=nn (fun hu=>k62 p0 hu p1)
   let p3:=fun hu=>k155 hu p2
   let p4:=fun hu=>k404 hu a0 p3 a4
   let p5:=nn (fun hu=>k9 p4 a5 hu)
   let p6:=fun hu=>k126 p5 hu
   let p7:=nn (fun hu=>k13 hu p3 p6)
   let p8:=fun hu=>k132 p5 hu
   let p9:=nn (fun hu=>k353 a1 p8 hu)
   k151 p7 p9
  have k411:c 38 = 0 → c 36 ≠ 2 → c 8 ≠ 1 → c 24 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k410 hu a0 a1 a3 a4 a2)
   let p1:=fun hu=>k107 p0 hu
   let p2:=fun hu=>k104 p0 hu
   let p3:=nn (fun hu=>k32 p2 hu a4)
   let p4:=fun hu=>k252 p3 hu
   let p5:=fun hu=>k403 hu p4 a3 a1
   let p6:=nn (fun hu=>k61 p1 hu p5)
   let p7:=fun hu=>k401 hu p4 a3 a1
   let p8:=fun hu=>k395 hu
   let p9:=nn (fun hu=>k62 p7 hu p8)
   k306 p6 p9
  have k412:c 36 ≠ 2 → c 24 ≠ 0 → c 12 = 1 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k164 a2 hu
   let p1:=fun hu=>k15 a2 hu
   let p2:=nn (fun hu=>k378 a0 a3 p0 p1 hu)
   let p3:=fun hu=>k170 hu p2
   let p4:=fun hu=>k375 hu
   let p5:=fun hu=>k411 hu a0 a4 a1 a3
   let p6:=fun hu=>k167 a2 hu
   let p7:=nn (fun hu=>k46 p5 p6 hu)
   let p8:=fun hu=>k174 hu p7
   k16 p3 p4 p8
  have k413:c 11 ≠ 1 → c 4 ≠ 0 → c 11 ≠ 0 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k404 hu a1 a0 a3
   let p1:=nn (fun hu=>k13 a2 a0 hu)
   let p2:=fun hu=>k126 hu p1
   k9 p0 a4 p2
  have k414:c 38 = 0 → c 31 ≠ 2 → c 51 ≠ 1 → c 46 ≠ 2 → c 32 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k173 hu a0
   let p1:=fun hu=>k375 hu
   let p2:=nn (fun hu=>k16 p0 p1 hu)
   let p3:=fun hu=>k171 p2 hu
   let p4:=nn (fun hu=>k38 hu a4 p3)
   let p5:=fun hu=>k270 p4 hu
   let p6:=nn (fun hu=>k53 p5 hu a3)
   let p7:=fun hu=>k252 hu p6
   let p8:=nn (fun hu=>k32 hu p7 a5)
   let p9:=fun hu=>k104 hu p8
   let p10:=nn (fun hu=>k353 a0 a1 hu)
   let p11:=fun hu=>k151 hu p10
   let p12:=nn (fun hu=>k413 hu p9 p11 a5 a6)
   let p13:=fun hu=>k155 p12 hu
   let p14:=fun hu=>k395 hu
   let p15:=nn (fun hu=>k62 hu p13 p14)
   let p16:=fun hu=>k305 hu p15
   let p17:=fun hu=>k99 hu p12
   let p18:=nn (fun hu=>k6 p9 p17 hu)
   let p19:=fun hu=>k109 p18 hu
   k61 p16 a2 p19
  have k415:c 24 ≠ 0 → c 31 ≠ 0 → c 48 ≠ 1 → c 26 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k408 hu a2 a3 a4 a5)
   let p1:=nn (fun hu=>k412 hu a0 p0 a4 a5)
   let p2:=fun hu=>k286 p1 hu
   let p3:=nn (fun hu=>k57 hu a2 p2)
   let p4:=fun hu=>k244 hu p3
   let p5:=nn (fun hu=>k30 p4 a3 hu)
   let p6:=fun hu=>k240 p5 hu
   let p7:=fun hu=>k228 hu p1
   let p8:=nn (fun hu=>k28 a0 hu p7)
   let p9:=fun hu=>k230 p8 hu
   let p10:=fun hu=>k283 p1 hu
   let p11:=fun hu=>k161 p0 hu
   let p12:=fun hu=>k414 hu p6 p9 p10 p11 a4 a5
   let p13:=fun hu=>k396 hu p12 p6
   let p14:=nn (fun hu=>k37 a1 hu p6)
   let p15:=fun hu=>k176 hu p14
   let p16:=nn (fun hu=>k18 p13 p15 hu)
   let p17:=fun hu=>k153 hu p16
   let p18:=fun hu=>k375 hu
   let p19:=fun hu=>k167 p0 hu
   let p20:=nn (fun hu=>k46 p12 p19 hu)
   let p21:=fun hu=>k174 hu p20
   let p22:=nn (fun hu=>k16 hu p18 p21)
   let p23:=fun hu=>k170 p22 hu
   let p24:=fun hu=>k15 p0 hu
   k399 p17 p13 p23 p2 p24 a4
  have k416:c 14 ≠ 0 → c 14 ≠ 1 → c 31 ≠ 2 → c 48 ≠ 2 → c 12 = 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k18 a0 a1 hu)
   let p1:=fun hu=>k153 hu p0
   let p2:=fun hu=>k15 a4 hu
   let p3:=nn (fun hu=>k399 p1 a0 hu a3 p2 a5)
   let p4:=fun hu=>k170 hu p3
   let p5:=fun hu=>k375 hu
   let p6:=fun hu=>k353 hu a2 a0
   let p7:=fun hu=>k167 a4 hu
   let p8:=nn (fun hu=>k46 p6 p7 hu)
   let p9:=fun hu=>k174 hu p8
   k16 p4 p5 p9
  have k417:c 31 ≠ 0 → c 48 ≠ 1 → c 26 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k415 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k224 p0 hu
   let p2:=fun hu=>k315 hu
   let p3:=nn (fun hu=>k33 p1 p2 hu)
   let p4:=fun hu=>k256 p3 hu
   let p5:=nn (fun hu=>k57 hu a1 p4)
   let p6:=fun hu=>k244 hu p5
   let p7:=nn (fun hu=>k30 p6 a2 hu)
   let p8:=fun hu=>k240 p7 hu
   let p9:=nn (fun hu=>k37 a0 hu p8)
   let p10:=fun hu=>k176 hu p9
   let p11:=nn (fun hu=>k408 hu a1 a2 a3 a4)
   let p12:=nn (fun hu=>k416 hu p10 p8 p4 p11 a3)
   let p13:=nn (fun hu=>k396 p12 hu p8)
   let p14:=fun hu=>k226 p0 hu
   let p15:=fun hu=>k164 p11 hu
   let p16:=nn (fun hu=>k43 p14 p15 hu)
   let p17:=fun hu=>k283 p16 hu
   let p18:=fun hu=>k161 p11 hu
   let p19:=nn (fun hu=>k414 p13 p8 hu p17 p18 a3 a4)
   let p20:=fun hu=>k301 hu p19
   let p21:=nn (fun hu=>k53 hu p20 p17)
   let p22:=fun hu=>k270 hu p21
   let p23:=fun hu=>k173 hu p13
   let p24:=fun hu=>k375 hu
   let p25:=nn (fun hu=>k16 p23 p24 hu)
   let p26:=fun hu=>k171 p25 hu
   k38 p22 p18 p26
  have k418:c 48 ≠ 1 → c 26 ≠ 1 → c 8 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k375 hu
   let p1:=nn (fun hu=>k417 hu a0 a1 a3 a2)
   let p2:=fun hu=>k265 p1 hu
   let p3:=nn (fun hu=>k408 hu a0 a1 a3 a2)
   let p4:=fun hu=>k167 p3 hu
   let p5:=nn (fun hu=>k46 p2 p4 hu)
   let p6:=fun hu=>k174 hu p5
   let p7:=nn (fun hu=>k16 hu p0 p6)
   let p8:=fun hu=>k130 hu p1
   let p9:=nn (fun hu=>k9 p8 a2 hu)
   let p10:=fun hu=>k126 p9 hu
   let p11:=fun hu=>k175 hu p1
   let p12:=fun hu=>k238 hu p1
   let p13:=nn (fun hu=>k30 p12 a1 hu)
   let p14:=fun hu=>k246 p13 hu
   let p15:=fun hu=>k15 p3 hu
   let p16:=nn (fun hu=>k399 p10 p11 hu p14 p15 a3)
   k170 p7 p16
  have k419:c 12 = 1 → c 38 ≠ 0 → c 14 ≠ 0 → c 48 ≠ 2 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k167 a0 hu
   let p1:=nn (fun hu=>k46 a1 p0 hu)
   let p2:=fun hu=>k267 hu p1
   let p3:=nn (fun hu=>k416 a2 hu p2 a3 a0 a4)
   let p4:=fun hu=>k176 p3 hu
   let p5:=nn (fun hu=>k37 hu p4 p2)
   let p6:=fun hu=>k130 hu p5
   let p7:=fun hu=>k375 hu
   let p8:=fun hu=>k174 hu p1
   let p9:=nn (fun hu=>k16 hu p7 p8)
   let p10:=fun hu=>k170 p9 hu
   let p11:=fun hu=>k15 a0 hu
   let p12:=nn (fun hu=>k399 hu a2 p10 a3 p11 a4)
   let p13:=fun hu=>k126 hu p12
   k9 p6 a5 p13
  have k420:c 12 ≠ 1 → c 26 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k400 hu a0 a2 a3
   let p1:=nn (fun hu=>k30 hu a1 p0)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k14 p2 a0 hu)
   let p4:=fun hu=>k165 p3 hu
   let p5:=fun hu=>k238 p1 hu
   let p6:=nn (fun hu=>k407 hu p4 a3 p5 a0 a2)
   let p7:=nn (fun hu=>k418 hu a1 a3 a2)
   let p8:=fun hu=>k285 hu p7
   let p9:=nn (fun hu=>k43 hu p8 p4)
   k226 p6 p9
  have k421:c 14 ≠ 0 → c 26 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k420 hu a1 a2 a3)
   let p1:=nn (fun hu=>k418 hu a1 a3 a2)
   let p2:=fun hu=>k58 p1 hu
   let p3:=nn (fun hu=>k419 p0 hu a0 p2 a2 a3)
   let p4:=fun hu=>k161 p0 hu
   let p5:=fun hu=>k173 hu p3
   let p6:=fun hu=>k375 hu
   let p7:=nn (fun hu=>k16 p5 p6 hu)
   let p8:=fun hu=>k171 p7 hu
   let p9:=nn (fun hu=>k38 hu p4 p8)
   let p10:=fun hu=>k270 p9 hu
   let p11:=nn (fun hu=>k353 p3 hu a0)
   let p12:=fun hu=>k132 hu p11
   let p13:=nn (fun hu=>k9 hu a3 p12)
   let p14:=fun hu=>k118 hu p3
   let p15:=fun hu=>k309 hu
   let p16:=nn (fun hu=>k8 p14 p15 hu)
   let p17:=fun hu=>k117 p16 hu
   let p18:=nn (fun hu=>k18 a0 hu p17)
   let p19:=fun hu=>k152 hu p18
   let p20:=nn (fun hu=>k404 p13 hu p19 a2)
   let p21:=fun hu=>k104 p20 hu
   let p22:=nn (fun hu=>k32 p21 hu a2)
   let p23:=fun hu=>k252 p22 hu
   let p24:=nn (fun hu=>k53 p10 p23 hu)
   let p25:=fun hu=>k283 hu p24
   let p26:=nn (fun hu=>k411 p3 p25 a3 hu a2)
   let p27:=fun hu=>k164 p0 hu
   let p28:=nn (fun hu=>k43 hu p27 p25)
   k226 p26 p28
  have k422:c 36 ≠ 2 → c 26 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k420 hu a1 a2 a3)
   let p1:=nn (fun hu=>k412 a0 hu p0 a2 a3)
   let p2:=fun hu=>k164 p0 hu
   let p3:=nn (fun hu=>k43 hu p2 a0)
   k226 p1 p3
  have k423:c 26 ≠ 1 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k420 hu a0 a1 a2)
   let p1:=fun hu=>k161 p0 hu
   let p2:=fun hu=>k167 p0 hu
   let p3:=nn (fun hu=>k421 hu a0 a1 a2)
   let p4:=fun hu=>k116 hu p3
   let p5:=fun hu=>k309 hu
   let p6:=nn (fun hu=>k8 p4 p5 hu)
   let p7:=fun hu=>k119 p6 hu
   let p8:=nn (fun hu=>k46 hu p2 p7)
   let p9:=fun hu=>k173 hu p8
   let p10:=fun hu=>k375 hu
   let p11:=nn (fun hu=>k16 p9 p10 hu)
   let p12:=fun hu=>k171 p11 hu
   let p13:=nn (fun hu=>k38 hu p1 p12)
   let p14:=fun hu=>k270 p13 hu
   let p15:=nn (fun hu=>k422 hu a0 a1 a2)
   let p16:=fun hu=>k283 p15 hu
   let p17:=nn (fun hu=>k53 p14 hu p16)
   let p18:=fun hu=>k252 hu p17
   let p19:=nn (fun hu=>k32 hu p18 a1)
   let p20:=fun hu=>k104 hu p19
   let p21:=fun hu=>k151 hu p3
   let p22:=nn (fun hu=>k413 hu p20 p21 a1 a2)
   let p23:=fun hu=>k155 p22 hu
   let p24:=fun hu=>k395 hu
   let p25:=nn (fun hu=>k62 hu p23 p24)
   let p26:=fun hu=>k305 hu p25
   let p27:=fun hu=>k301 p17 hu
   let p28:=fun hu=>k99 hu p22
   let p29:=nn (fun hu=>k6 p20 p28 hu)
   let p30:=fun hu=>k109 p29 hu
   k61 p26 p27 p30
  have k424:c 38 = 0 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k314 hu
   let p1:=fun hu=>k265 hu a0
   let p2:=nn (fun hu=>k423 hu a1 a2)
   let p3:=fun hu=>k239 p2 hu
   let p4:=nn (fun hu=>k37 p1 p3 hu)
   let p5:=fun hu=>k132 hu p4
   let p6:=nn (fun hu=>k9 hu a2 p5)
   let p7:=fun hu=>k133 p6 hu
   let p8:=fun hu=>k242 p2 hu
   let p9:=nn (fun hu=>k56 p7 p8 hu)
   let p10:=fun hu=>k215 hu p9
   let p11:=nn (fun hu=>k25 hu p0 p10)
   let p12:=fun hu=>k245 p2 hu
   let p13:=fun hu=>k166 hu a0
   let p14:=fun hu=>k158 hu p2
   let p15:=nn (fun hu=>k14 p13 p14 hu)
   let p16:=fun hu=>k165 p15 hu
   let p17:=nn (fun hu=>k407 hu p16 a2 p1 p14 a1)
   let p18:=fun hu=>k224 p17 hu
   let p19:=fun hu=>k315 hu
   let p20:=nn (fun hu=>k33 p18 p19 hu)
   let p21:=fun hu=>k256 p20 hu
   let p22:=nn (fun hu=>k57 hu p12 p21)
   k216 p11 p22
  have k425:c 52 = 0 → c 14 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 hu a0
   let p1:=nn (fun hu=>k13 p0 hu a2)
   let p2:=fun hu=>k152 p1 hu
   let p3:=fun hu=>k303 hu a0
   let p4:=fun hu=>k318 hu
   let p5:=nn (fun hu=>k60 p3 p4 hu)
   let p6:=fun hu=>k179 hu p5
   k18 a1 p2 p6
  have k426:c 24 = 0 → c 36 ≠ 2 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k226 a0 hu
   let p1:=nn (fun hu=>k43 p0 hu a1)
   let p2:=fun hu=>k282 p1 hu
   let p3:=fun hu=>k229 a0 hu
   let p4:=fun hu=>k424 hu a2 a3
   let p5:=nn (fun hu=>k422 a1 hu a2 a3)
   let p6:=fun hu=>k242 p5 hu
   let p7:=fun hu=>k245 p5 hu
   let p8:=fun hu=>k224 a0 hu
   let p9:=fun hu=>k315 hu
   let p10:=nn (fun hu=>k33 p8 p9 hu)
   let p11:=fun hu=>k256 p10 hu
   let p12:=nn (fun hu=>k57 hu p7 p11)
   let p13:=fun hu=>k216 hu p12
   let p14:=fun hu=>k314 hu
   let p15:=nn (fun hu=>k25 p13 p14 hu)
   let p16:=fun hu=>k215 p15 hu
   let p17:=nn (fun hu=>k56 hu p6 p16)
   let p18:=fun hu=>k133 hu p17
   let p19:=nn (fun hu=>k9 p18 a3 hu)
   let p20:=fun hu=>k132 p19 hu
   let p21:=fun hu=>k396 hu p4 p20
   let p22:=fun hu=>k126 p19 hu
   let p23:=fun hu=>k425 hu p21 p22
   let p24:=fun hu=>k395 hu
   let p25:=nn (fun hu=>k62 p23 hu p24)
   let p26:=fun hu=>k306 hu p25
   let p27:=nn (fun hu=>k61 p3 p26 hu)
   let p28:=fun hu=>k302 hu p27
   let p29:=nn (fun hu=>k53 hu p2 p28)
   let p30:=fun hu=>k251 hu p29
   let p31:=fun hu=>k155 hu p25
   let p32:=nn (fun hu=>k13 hu p31 p22)
   let p33:=fun hu=>k98 hu p32
   let p34:=fun hu=>k109 hu p27
   let p35:=nn (fun hu=>k6 p33 hu p34)
   let p36:=fun hu=>k105 p35 hu
   k32 p30 p36 a2
  have k427:c 36 ≠ 2 → c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k426 hu a0 a1 a2
   let p1:=nn (fun hu=>k422 a0 hu a1 a2)
   let p2:=fun hu=>k158 hu p1
   let p3:=nn (fun hu=>k407 p0 a0 a2 hu p2 a1)
   let p4:=fun hu=>k31 p1 hu
   let p5:=nn (fun hu=>k385 p3 a2 hu p4)
   let p6:=fun hu=>k214 hu p5
   let p7:=fun hu=>k314 hu
   let p8:=nn (fun hu=>k25 p6 p7 hu)
   let p9:=fun hu=>k217 p8 hu
   let p10:=fun hu=>k377 hu p9 p0
   let p11:=nn (fun hu=>k43 hu p10 a0)
   let p12:=fun hu=>k245 p1 hu
   let p13:=nn (fun hu=>k57 hu p12 p9)
   k284 p11 p13
  have k428:c 27 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k423 hu a0 a1)
   let p1:=fun hu=>k242 p0 hu
   let p2:=fun hu=>k245 p0 hu
   let p3:=nn (fun hu=>k427 hu a0 a1)
   let p4:=fun hu=>k286 p3 hu
   let p5:=nn (fun hu=>k57 hu p2 p4)
   let p6:=fun hu=>k216 hu p5
   let p7:=fun hu=>k314 hu
   let p8:=nn (fun hu=>k25 p6 p7 hu)
   let p9:=fun hu=>k215 p8 hu
   let p10:=nn (fun hu=>k56 hu p1 p9)
   let p11:=fun hu=>k133 hu p10
   let p12:=nn (fun hu=>k9 p11 a1 hu)
   let p13:=fun hu=>k126 p12 hu
   let p14:=fun hu=>k424 hu a0 a1
   let p15:=fun hu=>k132 p12 hu
   let p16:=fun hu=>k396 hu p14 p15
   let p17:=fun hu=>k158 hu p0
   let p18:=fun hu=>k165 hu p3
   let p19:=nn (fun hu=>k14 hu p17 p18)
   let p20:=fun hu=>k160 p19 hu
   k399 p13 p16 p20 p4 p18 a0
  have k429:c 38 = 0 → c 12 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k166 hu a0
   let p1:=nn (fun hu=>k14 p0 hu a1)
   let p2:=fun hu=>k161 p1 hu
   let p3:=fun hu=>k173 hu a0
   let p4:=fun hu=>k375 hu
   let p5:=nn (fun hu=>k16 p3 p4 hu)
   let p6:=fun hu=>k171 p5 hu
   k38 a2 p2 p6
  have k430:c 8 = 2 → c 14 ≠ 0 → c 27 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k126 a0 hu
   let p1:=fun hu=>k425 hu a1 p0
   let p2:=fun hu=>k392 a2 hu
   let p3:=nn (fun hu=>k62 p1 hu p2)
   let p4:=fun hu=>k155 hu p3
   let p5:=nn (fun hu=>k13 hu p4 p0)
   let p6:=fun hu=>k98 hu p5
   let p7:=fun hu=>k316 hu
   let p8:=fun hu=>k248 a2 hu
   let p9:=nn (fun hu=>k48 hu p7 p8)
   let p10:=fun hu=>k222 hu p9
   let p11:=fun hu=>k129 a0 hu
   let p12:=nn (fun hu=>k27 p10 hu p11)
   let p13:=fun hu=>k102 hu p12
   let p14:=fun hu=>k106 hu a2
   k6 p6 p13 p14
  have k431:c 31 ≠ 2 → c 38 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k396 hu a1 a0
   let p1:=nn (fun hu=>k428 hu a2)
   let p2:=fun hu=>k430 hu p0 p1
   let p3:=nn (fun hu=>k9 hu a2 p2)
   let p4:=fun hu=>k124 p3 hu
   let p5:=fun hu=>k130 p3 hu
   let p6:=nn (fun hu=>k37 p5 hu a0)
   let p7:=fun hu=>k176 hu p6
   let p8:=nn (fun hu=>k18 p0 p7 hu)
   let p9:=fun hu=>k153 hu p8
   let p10:=nn (fun hu=>k13 p4 hu p9)
   let p11:=fun hu=>k425 hu p0 p9
   let p12:=fun hu=>k395 hu
   let p13:=nn (fun hu=>k62 p11 hu p12)
   k155 p10 p13
  have k432:c 48 = 0 → c 47 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k244 hu a0
   let p1:=nn (fun hu=>k30 p0 hu a2)
   let p2:=fun hu=>k242 p1 hu
   let p3:=fun hu=>k216 hu a0
   let p4:=fun hu=>k314 hu
   let p5:=nn (fun hu=>k25 p3 p4 hu)
   let p6:=fun hu=>k215 p5 hu
   k56 a1 p2 p6
  have k433:c 36 = 2 → c 8 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k165 hu a0
   let p1:=fun hu=>k317 hu
   let p2:=nn (fun hu=>k428 hu a1)
   let p3:=fun hu=>k250 p2 hu
   let p4:=nn (fun hu=>k52 hu p1 p3)
   let p5:=fun hu=>k268 hu p4
   let p6:=fun hu=>k429 hu p0 p5
   let p7:=nn (fun hu=>k431 hu p6 a1)
   let p8:=fun hu=>k267 p7 hu
   let p9:=nn (fun hu=>k46 p6 hu p8)
   let p10:=fun hu=>k167 hu p9
   let p11:=nn (fun hu=>k14 hu p10 p0)
   let p12:=fun hu=>k157 p11 hu
   let p13:=fun hu=>k132 hu p7
   let p14:=nn (fun hu=>k9 hu a1 p13)
   let p15:=fun hu=>k133 p14 hu
   let p16:=fun hu=>k240 hu p7
   let p17:=fun hu=>k432 hu p15 p16
   let p18:=fun hu=>k286 a0 hu
   let p19:=nn (fun hu=>k57 p17 hu p18)
   let p20:=fun hu=>k245 hu p19
   k30 p12 p20 p16
  have k434:c 48 = 1 → c 31 = 2 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k245 hu a0
   let p1:=fun hu=>k240 hu a1
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k157 hu p2
   let p4:=fun hu=>k317 hu
   let p5:=nn (fun hu=>k428 hu a2)
   let p6:=fun hu=>k250 p5 hu
   let p7:=nn (fun hu=>k52 hu p4 p6)
   let p8:=fun hu=>k268 hu p7
   let p9:=fun hu=>k285 hu a0
   let p10:=fun hu=>k433 hu a2
   let p11:=nn (fun hu=>k43 hu p9 p10)
   let p12:=fun hu=>k281 p11 hu
   let p13:=fun hu=>k253 p5 hu
   let p14:=nn (fun hu=>k53 p12 hu p13)
   let p15:=fun hu=>k271 hu p14
   let p16:=nn (fun hu=>k38 p8 p15 hu)
   let p17:=fun hu=>k162 hu p16
   let p18:=nn (fun hu=>k14 p3 hu p17)
   let p19:=fun hu=>k429 hu p17 p8
   let p20:=fun hu=>k267 a1 hu
   let p21:=nn (fun hu=>k46 p19 hu p20)
   k167 p18 p21
  have k435:c 46 ≠ 1 → c 24 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k428 hu a2)
   let p1:=fun hu=>k253 p0 hu
   let p2:=nn (fun hu=>k53 hu a0 p1)
   let p3:=fun hu=>k300 p2 hu
   let p4:=fun hu=>k433 hu a2
   let p5:=fun hu=>k401 hu a0 a1 p4
   let p6:=fun hu=>k395 hu
   let p7:=nn (fun hu=>k62 p5 hu p6)
   let p8:=fun hu=>k306 hu p7
   let p9:=fun hu=>k403 hu a0 a1 p4
   k61 p3 p8 p9
  have k436:c 31 = 2 → c 8 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k315 hu
   let p1:=fun hu=>k132 hu a0
   let p2:=nn (fun hu=>k9 hu a1 p1)
   let p3:=fun hu=>k133 p2 hu
   let p4:=fun hu=>k240 hu a0
   let p5:=fun hu=>k432 hu p3 p4
   let p6:=fun hu=>k434 hu a0 a1
   let p7:=nn (fun hu=>k57 p5 p6 hu)
   let p8:=fun hu=>k256 hu p7
   let p9:=nn (fun hu=>k33 hu p0 p8)
   let p10:=fun hu=>k224 hu p9
   let p11:=nn (fun hu=>k435 hu p10 a1)
   let p12:=fun hu=>k282 hu p11
   let p13:=fun hu=>k433 hu a1
   let p14:=nn (fun hu=>k43 hu p12 p13)
   let p15:=fun hu=>k163 hu p14
   let p16:=fun hu=>k317 hu
   let p17:=nn (fun hu=>k428 hu a1)
   let p18:=fun hu=>k250 p17 hu
   let p19:=nn (fun hu=>k52 hu p16 p18)
   let p20:=fun hu=>k268 hu p19
   let p21:=fun hu=>k271 hu p11
   let p22:=nn (fun hu=>k38 p20 p21 hu)
   let p23:=fun hu=>k162 hu p22
   let p24:=nn (fun hu=>k14 p15 hu p23)
   let p25:=fun hu=>k429 hu p23 p20
   let p26:=fun hu=>k267 a0 hu
   let p27:=nn (fun hu=>k46 p25 hu p26)
   k167 p24 p27
  have k437:c 8 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k436 hu a0
   let p1:=nn (fun hu=>k431 p0 hu a0)
   let p2:=fun hu=>k265 hu p1
   let p3:=nn (fun hu=>k37 p2 hu p0)
   let p4:=fun hu=>k239 hu p3
   let p5:=fun hu=>k317 hu
   let p6:=nn (fun hu=>k428 hu a0)
   let p7:=fun hu=>k250 p6 hu
   let p8:=nn (fun hu=>k52 hu p5 p7)
   let p9:=fun hu=>k268 hu p8
   let p10:=nn (fun hu=>k429 p1 hu p9)
   let p11:=fun hu=>k159 p10 hu
   let p12:=nn (fun hu=>k30 hu p4 p11)
   let p13:=fun hu=>k244 p12 hu
   let p14:=fun hu=>k162 p10 hu
   let p15:=nn (fun hu=>k38 p9 hu p14)
   let p16:=fun hu=>k271 p15 hu
   let p17:=nn (fun hu=>k435 p16 hu a0)
   let p18:=fun hu=>k226 p17 hu
   let p19:=fun hu=>k433 hu a0
   let p20:=nn (fun hu=>k43 p18 hu p19)
   let p21:=fun hu=>k285 p20 hu
   let p22:=fun hu=>k224 p17 hu
   let p23:=fun hu=>k315 hu
   let p24:=nn (fun hu=>k33 p22 p23 hu)
   let p25:=fun hu=>k256 p24 hu
   k57 p13 p21 p25
  have k438:c 11 = 1 → False :=fun a0=>
   let p0:=fun hu=>k125 hu a0
   k437 p0
  have k439:c 23 = 1 → False :=fun a0=>
   let p0:=fun hu=>k128 hu a0
   k437 p0
  have k440:c 31 = 1 → False :=fun a0=>
   let p0:=fun hu=>k131 hu a0
   k437 p0
  have k441:c 47 = 1 → False :=fun a0=>
   let p0:=fun hu=>k134 hu a0
   k437 p0
  have k442:c 4 = 2 → c 14 ≠ 0 → c 51 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k109 a0 hu
   let p1:=nn (fun hu=>k61 a2 hu p0)
   let p2:=fun hu=>k100 a0 hu
   let p3:=fun hu=>k425 hu a1 p2
   let p4:=fun hu=>k395 hu
   let p5:=nn (fun hu=>k62 p3 hu p4)
   k306 p1 p5
  have k443:c 4 = 1 → c 27 ≠ 2 → c 51 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k105 a0 hu
   let p1:=nn (fun hu=>k32 hu p0 a1)
   let p2:=fun hu=>k251 p1 hu
   let p3:=fun hu=>k108 a0 hu
   let p4:=nn (fun hu=>k61 a2 p3 hu)
   let p5:=fun hu=>k302 hu p4
   k53 p2 a3 p5
  have k444:c 24 = 0 → c 46 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k439 hu
   let p2:=fun hu=>k441 hu
   let p3:=fun hu=>k226 a0 hu
   let p4:=nn (fun hu=>k43 p3 hu a2)
   let p5:=fun hu=>k285 p4 hu
   let p6:=fun hu=>k224 a0 hu
   let p7:=fun hu=>k315 hu
   let p8:=nn (fun hu=>k33 p6 p7 hu)
   let p9:=fun hu=>k256 p8 hu
   let p10:=nn (fun hu=>k57 hu p5 p9)
   let p11:=fun hu=>k216 hu p10
   let p12:=fun hu=>k314 hu
   let p13:=nn (fun hu=>k25 p11 p12 hu)
   let p14:=fun hu=>k215 p13 hu
   let p15:=nn (fun hu=>k56 hu p2 p14)
   let p16:=fun hu=>k77 hu p15
   let p17:=fun hu=>k308 hu
   let p18:=nn (fun hu=>k3 p16 p17 hu)
   let p19:=fun hu=>k75 p18 hu
   let p20:=nn (fun hu=>k27 hu p1 p19)
   let p21:=fun hu=>k101 hu p20
   let p22:=fun hu=>k222 p20 hu
   let p23:=fun hu=>k316 hu
   let p24:=nn (fun hu=>k48 p22 p23 hu)
   let p25:=fun hu=>k248 hu p24
   let p26:=fun hu=>k229 a0 hu
   let p27:=fun hu=>k443 hu p25 p26 a1
   let p28:=nn (fun hu=>k6 p21 p27 hu)
   let p29:=fun hu=>k100 p28 hu
   let p30:=nn (fun hu=>k13 hu p0 p29)
   let p31:=nn (fun hu=>k442 p28 hu p26)
   k151 p30 p31
  have k445:c 47 = 0 → c 32 = 1 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k241 hu a0
   let p1:=fun hu=>k214 hu a0
   let p2:=fun hu=>k314 hu
   let p3:=nn (fun hu=>k25 p1 p2 hu)
   let p4:=fun hu=>k217 p3 hu
   let p5:=fun hu=>k271 a1 hu
   let p6:=fun hu=>k444 hu p5 a2
   let p7:=fun hu=>k377 hu p4 p6
   let p8:=nn (fun hu=>k43 hu p7 a2)
   let p9:=fun hu=>k284 p8 hu
   let p10:=nn (fun hu=>k57 p9 hu p4)
   let p11:=fun hu=>k245 hu p10
   let p12:=fun hu=>k163 hu p8
   let p13:=fun hu=>k161 hu a1
   let p14:=nn (fun hu=>k14 p12 p13 hu)
   let p15:=fun hu=>k159 p14 hu
   k30 p0 p11 p15
  have k446:c 32 = 1 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k271 a0 hu
   let p1:=fun hu=>k444 hu p0 a1
   let p2:=fun hu=>k401 hu p0 p1 a1
   let p3:=fun hu=>k395 hu
   let p4:=nn (fun hu=>k62 p2 hu p3)
   let p5:=fun hu=>k306 hu p4
   let p6:=fun hu=>k403 hu p0 p1 a1
   let p7:=nn (fun hu=>k61 hu p5 p6)
   let p8:=fun hu=>k107 hu p7
   let p9:=fun hu=>k308 hu
   let p10:=fun hu=>k445 hu a0 a1
   let p11:=fun hu=>k441 hu
   let p12:=nn (fun hu=>k56 p10 p11 hu)
   let p13:=fun hu=>k78 hu p12
   let p14:=nn (fun hu=>k3 hu p9 p13)
   let p15:=fun hu=>k74 p14 hu
   let p16:=fun hu=>k439 hu
   let p17:=nn (fun hu=>k27 p15 p16 hu)
   let p18:=fun hu=>k103 hu p17
   let p19:=nn (fun hu=>k6 p8 hu p18)
   let p20:=fun hu=>k300 hu p7
   let p21:=nn (fun hu=>k53 p20 p0 hu)
   let p22:=fun hu=>k253 hu p21
   k402 p19 p15 p22
  have k447:c 4 = 0 → c 27 ≠ 2 → c 24 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k107 a0 hu
   let p1:=fun hu=>k104 a0 hu
   let p2:=nn (fun hu=>k32 p1 hu a1)
   let p3:=fun hu=>k252 p2 hu
   let p4:=fun hu=>k403 hu p3 a2 a3
   let p5:=nn (fun hu=>k61 p0 hu p4)
   let p6:=fun hu=>k401 hu p3 a2 a3
   let p7:=fun hu=>k395 hu
   let p8:=nn (fun hu=>k62 p6 hu p7)
   k306 p5 p8
  have k448:c 51 = 1 → c 24 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k301 hu a0
   let p1:=fun hu=>k401 hu p0 a1 a2
   let p2:=fun hu=>k306 a0 hu
   let p3:=fun hu=>k395 hu
   k62 p1 p2 p3
  have k449:c 11 ≠ 2 → c 32 = 0 → c 27 ≠ 2 → c 24 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k160 hu a1
   let p1:=fun hu=>k441 hu
   let p2:=nn (fun hu=>k427 a4 a2 hu)
   let p3:=fun hu=>k388 hu a2 p2 a0
   let p4:=nn (fun hu=>k56 hu p1 p3)
   let p5:=fun hu=>k241 hu p4
   let p6:=fun hu=>k214 hu p4
   let p7:=fun hu=>k314 hu
   let p8:=nn (fun hu=>k25 p6 p7 hu)
   let p9:=fun hu=>k217 p8 hu
   let p10:=fun hu=>k377 hu p9 a3
   let p11:=nn (fun hu=>k43 hu p10 a4)
   let p12:=fun hu=>k284 p11 hu
   let p13:=nn (fun hu=>k57 p12 hu p9)
   let p14:=fun hu=>k245 hu p13
   let p15:=nn (fun hu=>k30 p5 p14 hu)
   let p16:=fun hu=>k159 hu p15
   let p17:=nn (fun hu=>k14 p0 hu p16)
   let p18:=fun hu=>k240 p15 hu
   let p19:=fun hu=>k438 hu
   let p20:=nn (fun hu=>k13 hu p19 a0)
   let p21:=fun hu=>k151 p20 hu
   let p22:=fun hu=>k353 hu p18 p21
   let p23:=fun hu=>k170 hu a1
   let p24:=fun hu=>k375 hu
   let p25:=nn (fun hu=>k16 p23 p24 hu)
   let p26:=fun hu=>k174 p25 hu
   let p27:=nn (fun hu=>k46 p22 hu p26)
   k167 p17 p27
  have k450:c 32 = 0 → c 27 ≠ 2 → c 24 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k440 hu
   let p1:=fun hu=>k441 hu
   let p2:=fun hu=>k447 hu a1 a2 a3
   let p3:=nn (fun hu=>k449 hu a0 a1 a2 a3)
   let p4:=fun hu=>k100 hu p3
   let p5:=nn (fun hu=>k6 p2 hu p4)
   let p6:=nn (fun hu=>k402 p5 hu a1)
   let p7:=fun hu=>k74 hu p6
   let p8:=fun hu=>k308 hu
   let p9:=nn (fun hu=>k3 p7 p8 hu)
   let p10:=fun hu=>k78 p9 hu
   let p11:=nn (fun hu=>k56 hu p1 p10)
   let p12:=fun hu=>k241 hu p11
   let p13:=fun hu=>k214 hu p11
   let p14:=fun hu=>k314 hu
   let p15:=nn (fun hu=>k25 p13 p14 hu)
   let p16:=fun hu=>k217 p15 hu
   let p17:=fun hu=>k377 hu p16 a2
   let p18:=nn (fun hu=>k43 hu p17 a3)
   let p19:=fun hu=>k284 p18 hu
   let p20:=nn (fun hu=>k57 p19 hu p16)
   let p21:=fun hu=>k245 hu p20
   let p22:=nn (fun hu=>k30 p12 p21 hu)
   let p23:=fun hu=>k240 p22 hu
   let p24:=nn (fun hu=>k37 hu p0 p23)
   let p25:=fun hu=>k265 p24 hu
   let p26:=fun hu=>k160 hu a0
   let p27:=fun hu=>k159 hu p22
   let p28:=nn (fun hu=>k14 p26 hu p27)
   let p29:=fun hu=>k167 p28 hu
   let p30:=fun hu=>k170 hu a0
   let p31:=fun hu=>k375 hu
   let p32:=nn (fun hu=>k16 p30 p31 hu)
   let p33:=fun hu=>k174 p32 hu
   k46 p25 p29 p33
  have k451:c 27 ≠ 2 → c 24 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k450 hu a0 a1 a2
   let p1:=fun hu=>k446 hu a2
   let p2:=nn (fun hu=>k38 p0 p1 hu)
   let p3:=fun hu=>k162 hu p2
   let p4:=nn (fun hu=>k378 a2 a0 hu p3 p0)
   let p5:=fun hu=>k282 p4 hu
   let p6:=fun hu=>k272 p2 hu
   let p7:=nn (fun hu=>k53 hu p5 p6)
   let p8:=fun hu=>k448 hu a1 a2
   let p9:=fun hu=>k403 hu p5 a1 a2
   let p10:=nn (fun hu=>k61 hu p8 p9)
   k300 p7 p10
  have k452:c 46 ≠ 1 → c 24 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k448 hu a1 a2
   let p1:=fun hu=>k403 hu a0 a1 a2
   let p2:=nn (fun hu=>k61 hu p0 p1)
   let p3:=fun hu=>k300 hu p2
   let p4:=nn (fun hu=>k451 hu a1 a2)
   let p5:=fun hu=>k253 p4 hu
   k53 p3 a0 p5
  have k453:c 24 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k452 hu a0 a1)
   let p1:=fun hu=>k282 hu p0
   let p2:=nn (fun hu=>k43 hu p1 a1)
   let p3:=fun hu=>k163 hu p2
   let p4:=fun hu=>k317 hu
   let p5:=nn (fun hu=>k451 hu a0 a1)
   let p6:=fun hu=>k250 p5 hu
   let p7:=nn (fun hu=>k52 hu p4 p6)
   let p8:=fun hu=>k268 hu p7
   let p9:=fun hu=>k446 hu a1
   let p10:=nn (fun hu=>k38 p8 p9 hu)
   let p11:=fun hu=>k162 hu p10
   let p12:=nn (fun hu=>k14 p3 hu p11)
   let p13:=fun hu=>k158 p12 hu
   let p14:=fun hu=>k308 hu
   let p15:=fun hu=>k316 hu
   let p16:=fun hu=>k248 p5 hu
   let p17:=nn (fun hu=>k48 hu p15 p16)
   let p18:=fun hu=>k222 hu p17
   let p19:=fun hu=>k439 hu
   let p20:=nn (fun hu=>k27 p18 p19 hu)
   let p21:=fun hu=>k75 hu p20
   let p22:=nn (fun hu=>k3 hu p14 p21)
   let p23:=fun hu=>k77 p22 hu
   let p24:=fun hu=>k441 hu
   let p25:=nn (fun hu=>k56 p23 p24 hu)
   let p26:=fun hu=>k243 hu p25
   let p27:=nn (fun hu=>k30 hu p13 p26)
   let p28:=fun hu=>k440 hu
   let p29:=fun hu=>k429 hu p11 p8
   let p30:=fun hu=>k167 p12 hu
   let p31:=nn (fun hu=>k46 p29 p30 hu)
   let p32:=fun hu=>k267 hu p31
   let p33:=nn (fun hu=>k37 hu p28 p32)
   k238 p27 p33
  have k454:c 36 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k453 hu a0)
   let p1:=fun hu=>k226 p0 hu
   let p2:=nn (fun hu=>k43 p1 hu a0)
   let p3:=nn (fun hu=>k444 p0 hu a0)
   k282 p2 p3
  have k455:c 36 = 1 → False :=fun a0=>
   let p0:=fun hu=>k282 a0 hu
   let p1:=fun hu=>k44 a0 hu
   let p2:=fun hu=>k444 hu p0 p1
   k453 p2 p1
  have k456:c 12 = 2 → False :=fun a0=>
   let p0:=fun hu=>k165 a0 hu
   k454 p0
  have k457:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k55 hu a0
   let p1:=fun hu=>k283 hu a0
   let p2:=fun hu=>k444 hu p0 p1
   k453 p2 p1
  have k458:c 48 = 2 → False :=fun a0=>
   let p0:=fun hu=>k286 hu a0
   k454 p0
  have k459:c 27 = 2 → c 46 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k316 hu
   let p2:=fun hu=>k248 a0 hu
   let p3:=nn (fun hu=>k48 hu p1 p2)
   let p4:=fun hu=>k222 hu p3
   let p5:=fun hu=>k439 hu
   let p6:=nn (fun hu=>k27 p4 p5 hu)
   let p7:=fun hu=>k75 hu p6
   let p8:=nn (fun hu=>k3 hu p0 p7)
   let p9:=fun hu=>k77 p8 hu
   let p10:=fun hu=>k441 hu
   let p11:=nn (fun hu=>k437 hu)
   let p12:=fun hu=>k458 hu
   let p13:=fun hu=>k456 hu
   let p14:=fun hu=>k317 hu
   let p15:=fun hu=>k250 a0 hu
   let p16:=nn (fun hu=>k52 hu p14 p15)
   let p17:=fun hu=>k268 hu p16
   let p18:=fun hu=>k429 hu p13 p17
   let p19:=nn (fun hu=>k381 a0 p11 p12 hu p18 p17 a1)
   let p20:=fun hu=>k243 p19 hu
   k56 p9 p10 p20
  have k460:c 46 = 1 → c 51 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k441 hu
   let p1:=fun hu=>k252 hu a0
   let p2:=fun hu=>k54 hu a0
   let p3:=fun hu=>k459 hu p2
   let p4:=nn (fun hu=>k32 hu p1 p3)
   let p5:=fun hu=>k104 hu p4
   let p6:=fun hu=>k301 a0 hu
   let p7:=nn (fun hu=>k61 a1 p6 hu)
   let p8:=fun hu=>k109 hu p7
   let p9:=nn (fun hu=>k6 p5 hu p8)
   let p10:=nn (fun hu=>k402 p9 hu p3)
   let p11:=fun hu=>k74 hu p10
   let p12:=fun hu=>k308 hu
   let p13:=nn (fun hu=>k3 p11 p12 hu)
   let p14:=fun hu=>k78 p13 hu
   let p15:=nn (fun hu=>k56 hu p0 p14)
   let p16:=fun hu=>k241 hu p15
   let p17:=fun hu=>k282 hu a0
   let p18:=fun hu=>k456 hu
   let p19:=nn (fun hu=>k379 p3 p17 p18 hu p2)
   let p20:=fun hu=>k160 hu p19
   let p21:=nn (fun hu=>k14 p20 hu p18)
   let p22:=fun hu=>k158 p21 hu
   let p23:=fun hu=>k167 p21 hu
   let p24:=fun hu=>k170 hu p19
   let p25:=fun hu=>k375 hu
   let p26:=nn (fun hu=>k16 p24 p25 hu)
   let p27:=fun hu=>k174 p26 hu
   let p28:=nn (fun hu=>k46 hu p23 p27)
   let p29:=fun hu=>k265 hu p28
   let p30:=fun hu=>k440 hu
   let p31:=nn (fun hu=>k37 p29 p30 hu)
   let p32:=fun hu=>k240 hu p31
   k30 p16 p22 p32
  have k461:c 4 = 2 → c 51 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k100 a0 hu
   let p2:=nn (fun hu=>k13 hu p0 p1)
   let p3:=nn (fun hu=>k442 a0 hu a1)
   k151 p2 p3
  have k462:c 26 = 0 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k157 hu a0
   let p1:=fun hu=>k456 hu
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k238 a0 hu
   let p5:=fun hu=>k440 hu
   let p6:=nn (fun hu=>k37 p4 p5 hu)
   let p7:=fun hu=>k267 p6 hu
   k46 a1 p3 p7
  have k463:c 23 = 0 → c 51 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k101 hu a0
   let p1:=fun hu=>k461 hu a1
   let p2:=nn (fun hu=>k6 p0 hu p1)
   let p3:=fun hu=>k222 a0 hu
   let p4:=fun hu=>k316 hu
   let p5:=nn (fun hu=>k48 p3 p4 hu)
   let p6:=fun hu=>k248 hu p5
   let p7:=fun hu=>k460 hu a1
   k443 p2 p6 a1 p7
  have k464:c 51 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k456 hu
   let p1:=fun hu=>k460 hu a0
   let p2:=fun hu=>k457 hu
   let p3:=nn (fun hu=>k53 hu p1 p2)
   let p4:=fun hu=>k270 hu p3
   let p5:=fun hu=>k429 hu p0 p4
   let p6:=fun hu=>k462 hu p5
   let p7:=fun hu=>k308 hu
   let p8:=fun hu=>k463 hu a0
   let p9:=fun hu=>k439 hu
   let p10:=nn (fun hu=>k27 p8 p9 hu)
   let p11:=fun hu=>k75 hu p10
   let p12:=nn (fun hu=>k3 hu p7 p11)
   let p13:=fun hu=>k77 p12 hu
   let p14:=fun hu=>k441 hu
   let p15:=nn (fun hu=>k56 p13 p14 hu)
   let p16:=fun hu=>k243 hu p15
   let p17:=nn (fun hu=>k30 p6 hu p16)
   let p18:=fun hu=>k432 hu p13 p16
   let p19:=fun hu=>k458 hu
   let p20:=nn (fun hu=>k57 p18 hu p19)
   k245 p17 p20
  have k465:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k300 a0 hu
   k464 p0
  have k466:c 46 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k465 hu
   let p1:=fun hu=>k457 hu
   k53 p0 a0 p1
  have k467:c 27 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k459 a0 hu)
   k465 p0
  have k468:c 27 = 1 → False :=fun a0=>
   let p0:=fun hu=>k252 a0 hu
   k466 p0
  have k469:c 32 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k455 hu
   let p2:=fun hu=>k456 hu
   let p3:=fun hu=>k465 hu
   k379 p0 p1 p2 a0 p3
  have k470:c 27 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k468 hu
   let p1:=fun hu=>k467 hu
   k32 a0 p0 p1
  have k471:c 12 = 0 → False :=fun a0=>
   let p0:=fun hu=>k160 a0 hu
   k469 p0
  have k472:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k170 a0 hu
   k469 p0
  have k473:c 40 = 0 → False :=fun a0=>
   let p0:=fun hu=>k247 hu a0
   k470 p0
  have k474:c 12 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k471 hu
   let p1:=fun hu=>k456 hu
   k14 p0 a0 p1
  have k475:c 13 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k472 hu
   let p1:=fun hu=>k375 hu
   k16 p0 p1 a0
  have k476:c 40 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k473 hu
   let p1:=fun hu=>k316 hu
   k48 p0 p1 a0
  have k477:c 26 = 1 → False :=fun a0=>
   let p0:=fun hu=>k158 hu a0
   k474 p0
  have k478:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k167 hu a0
   k474 p0
  have k479:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k174 hu a0
   k475 p0
  have k480:c 23 = 2 → False :=fun a0=>
   let p0:=fun hu=>k223 a0 hu
   k476 p0
  have k481:c 38 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k478 hu
   let p1:=fun hu=>k479 hu
   k46 a0 p0 p1
  have k482:c 23 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k439 hu
   let p1:=fun hu=>k480 hu
   k27 a0 p0 p1
  have k483:c 31 = 0 → False :=fun a0=>
   let p0:=fun hu=>k265 a0 hu
   k481 p0
  have k484:c 1 = 0 → False :=fun a0=>
   let p0:=fun hu=>k74 a0 hu
   k482 p0
  have k485:c 31 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k483 hu
   let p1:=fun hu=>k440 hu
   k37 p0 p1 a0
  have k486:c 1 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k484 hu
   let p1:=fun hu=>k308 hu
   k3 p0 p1 a0
  have k487:c 26 = 2 → False :=fun a0=>
   let p0:=fun hu=>k240 a0 hu
   k485 p0
  have k488:c 47 = 2 → False :=fun a0=>
   let p0:=fun hu=>k78 hu a0
   k486 p0
  have k489:c 26 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k477 hu
   let p1:=fun hu=>k487 hu
   k30 a0 p0 p1
  have k490:c 47 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k441 hu
   let p1:=fun hu=>k488 hu
   k56 a0 p0 p1
  have k491:False :=
   let p0:=nn (fun hu=>k489 hu)
   let p1:=nn (fun hu=>k490 hu)
   k241 p0 p1
  exact k491
