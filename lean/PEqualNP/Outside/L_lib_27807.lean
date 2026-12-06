import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27807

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

end PEqualNP.Outside.L_lib_27807

open PEqualNP.Outside.L_lib_27807 in
theorem PEqualNP.Outside.L_lib_27807 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 10), (0, 40), (0, 42), (1, 6), (1, 19), (1, 29), (1, 43), (2, 7), (2, 28), (2, 42), (3, 22), (3, 27), (3, 41), (3, 43), (4, 18), (4, 21), (4, 22), (4, 25), (4, 27), (4, 31), (4, 35), (4, 36), (4, 46), (5, 14), (5, 16), (5, 33), (5, 49), (6, 30), (6, 31), (6, 46), (7, 12), (7, 14), (7, 16), (8, 17), (8, 18), (8, 35), (8, 51), (9, 16), (9, 33), (9, 34), (9, 55), (10, 20), (10, 34), (10, 50), (11, 22), (11, 35), (11, 41), (11, 51), (12, 40), (12, 42), (13, 19), (13, 21), (13, 28), (13, 43), (13, 48), (13, 55), (14, 28), (14, 37), (15, 32), (15, 38), (15, 41), (15, 51), (16, 40), (17, 19), (17, 29), (17, 47), (18, 29), (19, 53), (20, 24), (20, 42), (21, 53), (23, 34), (23, 37), (23, 50), (23, 55), (24, 26), (24, 50), (24, 54), (25, 32), (25, 53), (26, 33), (26, 44), (26, 49), (27, 37), (28, 52), (29, 46), (30, 38), (30, 41), (30, 43), (31, 38), (32, 36), (32, 47), (33, 45), (34, 40), (36, 38), (37, 49), (39, 42), (39, 44), (39, 48), (42, 52), (42, 54), (44, 45), (44, 54), (45, 48), (45, 55), (47, 51), (47, 53), (48, 52), (49, 50)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 4) (col0 21) (col0 n)
  have h : ∀ e ∈ [(0, 10), (0, 40), (0, 42), (1, 6), (1, 19), (1, 29), (1, 43), (2, 7), (2, 28), (2, 42), (3, 22), (3, 27), (3, 41), (3, 43), (4, 18), (4, 21), (4, 22), (4, 25), (4, 27), (4, 31), (4, 35), (4, 36), (4, 46), (5, 14), (5, 16), (5, 33), (5, 49), (6, 30), (6, 31), (6, 46), (7, 12), (7, 14), (7, 16), (8, 17), (8, 18), (8, 35), (8, 51), (9, 16), (9, 33), (9, 34), (9, 55), (10, 20), (10, 34), (10, 50), (11, 22), (11, 35), (11, 41), (11, 51), (12, 40), (12, 42), (13, 19), (13, 21), (13, 28), (13, 43), (13, 48), (13, 55), (14, 28), (14, 37), (15, 32), (15, 38), (15, 41), (15, 51), (16, 40), (17, 19), (17, 29), (17, 47), (18, 29), (19, 53), (20, 24), (20, 42), (21, 53), (23, 34), (23, 37), (23, 50), (23, 55), (24, 26), (24, 50), (24, 54), (25, 32), (25, 53), (26, 33), (26, 44), (26, 49), (27, 37), (28, 52), (29, 46), (30, 38), (30, 41), (30, 43), (31, 38), (32, 36), (32, 47), (33, 45), (34, 40), (36, 38), (37, 49), (39, 42), (39, 44), (39, 48), (42, 52), (42, 54), (44, 45), (44, 54), (45, 48), (45, 55), (47, 51), (47, 53), (48, 52), (49, 50)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 4) (col0 21) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 4 = 0 := perm_left (col0 4) (col0 21)
  have cv0 : c 21 = 1 := perm_right (col0 4) (col0 21) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨e95, h⟩ := peel h
  have ⟨e96, h⟩ := peel h
  have ⟨e97, h⟩ := peel h
  have ⟨e98, h⟩ := peel h
  have ⟨e99, h⟩ := peel h
  have ⟨e100, h⟩ := peel h
  have ⟨e101, h⟩ := peel h
  have ⟨e102, h⟩ := peel h
  have ⟨e103, h⟩ := peel h
  have ⟨e104, h⟩ := peel h
  have ⟨e105, h⟩ := peel h
  have ⟨e106, h⟩ := peel h
  have ⟨e107, h⟩ := peel h
  have e108 := (peel h).1
  have k0 : c 4 ≠ 0 → False := fun h => h cu0
  have k1 : c 21 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k7 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k10 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k11 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k12 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k13 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k14 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k15 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k16 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k17 : c 14 = 0 → c 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k20 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k21 : c 16 = 0 → c 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k22 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k23 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k24 : c 17 = 1 → c 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k25 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k26 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k27 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k28 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k29 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k30 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k31 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k32 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k33 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k34 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k35 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k36 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k37 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k38 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k39 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k40 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k41 : c 32 = 1 → c 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k42 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k43 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k44 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k45 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k46 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k47 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k48 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k49 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k50 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k51 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k52 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k53 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k54 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k55 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k56 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k58 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k59 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k60 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k61 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k62 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k63 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k64 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k65 : c 49 = 0 → c 49 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k66 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k67 : c 50 = 1 → c 50 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k68 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k69 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k70 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k71 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k72 : c 54 = 1 → c 54 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k73 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k74 : c 15 = 0 → c 51 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k75 : c 15 = 1 → c 51 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k76 : c 15 = 2 → c 51 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k77 : c 2 = 0 → c 42 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k78 : c 2 = 1 → c 42 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k79 : c 2 = 2 → c 42 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k80 : c 0 = 0 → c 40 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k81 : c 0 = 1 → c 40 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k82 : c 0 = 2 → c 40 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k83 : c 13 = 0 → c 19 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k84 : c 13 = 2 → c 19 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k85 : c 45 = 0 → c 48 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k86 : c 45 = 1 → c 48 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k87 : c 14 = 0 → c 28 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k88 : c 14 = 1 → c 28 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k89 : c 20 = 0 → c 24 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k90 : c 20 = 1 → c 24 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k91 : c 20 = 2 → c 24 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k92 : c 24 = 0 → c 50 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k93 : c 24 = 1 → c 50 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k94 : c 24 = 2 → c 50 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k95 : c 5 = 0 → c 49 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k96 : c 5 = 1 → c 49 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k97 : c 5 = 2 → c 49 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k98 : c 29 = 1 → c 46 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k99 : c 29 = 2 → c 46 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k100 : c 21 = 1 → c 53 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k101 : c 7 = 0 → c 12 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k102 : c 7 = 1 → c 12 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k103 : c 7 = 2 → c 12 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k104 : c 7 = 0 → c 16 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k105 : c 7 = 1 → c 16 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k106 : c 7 = 2 → c 16 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k107 : c 17 = 0 → c 19 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k108 : c 17 = 1 → c 19 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k109 : c 17 = 2 → c 19 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k110 : c 15 = 0 → c 32 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k111 : c 15 = 1 → c 32 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k112 : c 15 = 2 → c 32 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k113 : c 16 = 0 → c 40 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k114 : c 16 = 1 → c 40 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k115 : c 16 = 2 → c 40 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k116 : c 27 = 2 → c 37 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k117 : c 13 = 2 → c 55 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k118 : c 13 = 2 → c 28 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k119 : c 12 = 0 → c 42 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k120 : c 12 = 1 → c 42 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k121 : c 12 = 2 → c 42 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k122 : c 11 = 0 → c 51 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k123 : c 11 = 1 → c 51 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k124 : c 11 = 2 → c 51 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k125 : c 28 = 0 → c 52 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k126 : c 28 = 1 → c 52 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k127 : c 26 = 0 → c 49 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k128 : c 26 = 1 → c 49 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k129 : c 26 = 2 → c 49 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k130 : c 25 = 1 → c 32 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k131 : c 26 = 0 → c 33 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k132 : c 26 = 1 → c 33 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k133 : c 26 = 2 → c 33 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k134 : c 4 = 0 → c 46 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k135 : c 2 = 0 → c 28 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k136 : c 2 = 1 → c 28 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k137 : c 4 = 0 → c 36 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k138 : c 9 = 0 → c 16 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k139 : c 9 = 1 → c 16 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k140 : c 9 = 2 → c 16 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k141 : c 19 = 0 → c 53 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k142 : c 19 = 2 → c 53 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k143 : c 8 = 0 → c 17 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k144 : c 8 = 1 → c 17 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k145 : c 8 = 2 → c 17 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k146 : c 3 = 1 → c 22 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k147 : c 3 = 2 → c 22 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k148 : c 18 = 1 → c 29 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k149 : c 18 = 2 → c 29 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k150 : c 25 = 2 → c 53 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k151 : c 44 = 0 → c 45 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k152 : c 44 = 1 → c 45 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k153 : c 44 = 2 → c 45 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k154 : c 23 = 0 → c 55 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k155 : c 23 = 1 → c 55 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k156 : c 1 = 0 → c 43 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k157 : c 1 = 1 → c 43 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k158 : c 1 = 2 → c 43 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k159 : c 10 = 0 → c 20 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k160 : c 10 = 1 → c 20 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k161 : c 10 = 2 → c 20 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k162 : c 49 = 0 → c 50 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k163 : c 49 = 1 → c 50 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k164 : c 49 = 2 → c 50 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k165 : c 15 = 0 → c 41 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k166 : c 15 = 1 → c 41 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k167 : c 15 = 2 → c 41 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k168 : c 48 = 0 → c 52 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k169 : c 48 = 1 → c 52 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k170 : c 10 = 0 → c 34 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k171 : c 10 = 1 → c 34 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k172 : c 10 = 2 → c 34 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k173 : c 15 = 0 → c 38 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k174 : c 15 = 1 → c 38 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k175 : c 15 = 2 → c 38 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k176 : c 33 = 0 → c 45 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k177 : c 33 = 1 → c 45 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k178 : c 33 = 2 → c 45 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k179 : c 30 = 0 → c 41 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k180 : c 30 = 1 → c 41 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k181 : c 30 = 2 → c 41 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k182 : c 17 = 0 → c 47 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k183 : c 17 = 1 → c 47 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k184 : c 17 = 2 → c 47 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k185 : c 8 = 0 → c 51 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k186 : c 8 = 1 → c 51 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k187 : c 8 = 2 → c 51 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k188 : c 5 = 0 → c 14 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k189 : c 5 = 1 → c 14 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k190 : c 5 = 2 → c 14 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k191 : c 9 = 0 → c 34 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k192 : c 9 = 1 → c 34 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k193 : c 9 = 2 → c 34 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k194 : c 9 = 0 → c 55 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k195 : c 9 = 1 → c 55 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k196 : c 4 = 0 → c 27 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k197 : c 23 = 0 → c 37 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k198 : c 23 = 1 → c 37 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k199 : c 1 = 0 → c 29 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k200 : c 1 = 1 → c 29 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k201 : c 1 = 2 → c 29 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k202 : c 5 = 0 → c 16 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k203 : c 5 = 1 → c 16 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k204 : c 5 = 2 → c 16 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k205 : c 2 = 0 → c 7 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k206 : c 2 = 1 → c 7 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k207 : c 2 = 2 → c 7 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k208 : c 8 = 1 → c 18 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k209 : c 8 = 2 → c 18 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k210 : c 30 = 0 → c 43 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k211 : c 30 = 1 → c 43 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k212 : c 30 = 2 → c 43 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k213 : c 11 = 0 → c 41 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k214 : c 11 = 1 → c 41 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k215 : c 11 = 2 → c 41 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k216 : c 0 = 0 → c 42 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k217 : c 0 = 1 → c 42 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k218 : c 0 = 2 → c 42 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k219 : c 13 = 1 → c 21 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k220 : c 4 = 0 → c 22 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k221 : c 9 = 0 → c 33 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k222 : c 9 = 1 → c 33 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k223 : c 9 = 2 → c 33 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k224 : c 11 = 1 → c 22 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k225 : c 11 = 2 → c 22 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k226 : c 11 = 1 → c 35 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k227 : c 11 = 2 → c 35 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k228 : c 3 = 0 → c 41 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k229 : c 3 = 2 → c 41 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k230 : c 12 = 0 → c 40 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k231 : c 12 = 1 → c 40 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k232 : c 12 = 2 → c 40 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k233 : c 32 = 1 → c 36 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k234 : c 32 = 2 → c 36 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k235 : c 42 = 1 → c 52 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k236 : c 42 = 2 → c 52 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k237 : c 23 = 0 → c 50 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k238 : c 23 = 1 → c 50 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k239 : c 23 = 2 → c 50 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k240 : c 31 = 1 → c 38 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k241 : c 31 = 2 → c 38 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k242 : c 4 = 0 → c 31 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k243 : c 39 = 0 → c 48 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k244 : c 39 = 1 → c 48 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k245 : c 10 = 0 → c 50 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k246 : c 10 = 1 → c 50 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k247 : c 10 = 2 → c 50 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k248 : c 34 = 0 → c 40 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k249 : c 34 = 1 → c 40 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k250 : c 34 = 2 → c 40 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k251 : c 4 = 0 → c 35 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k252 : c 0 = 0 → c 10 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k253 : c 0 = 1 → c 10 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k254 : c 0 = 2 → c 10 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k255 : c 45 = 0 → c 55 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k256 : c 45 = 1 → c 55 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k257 : c 39 = 0 → c 44 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k258 : c 39 = 1 → c 44 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k259 : c 39 = 2 → c 44 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k260 : c 14 = 0 → c 37 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k261 : c 14 = 1 → c 37 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k262 : c 44 = 0 → c 54 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k263 : c 44 = 1 → c 54 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k264 : c 44 = 2 → c 54 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k265 : c 13 = 0 → c 43 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k266 : c 13 = 2 → c 43 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k267 : c 39 = 0 → c 42 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k268 : c 39 = 1 → c 42 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k269 : c 39 = 2 → c 42 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k270 : c 5 = 0 → c 33 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k271 : c 5 = 1 → c 33 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k272 : c 5 = 2 → c 33 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k273 : c 23 = 0 → c 34 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k274 : c 23 = 1 → c 34 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k275 : c 23 = 2 → c 34 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k276 : c 32 = 0 → c 47 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k277 : c 32 = 1 → c 47 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k278 : c 32 = 2 → c 47 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k279 : c 24 = 0 → c 54 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k280 : c 24 = 1 → c 54 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k281 : c 24 = 2 → c 54 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k282 : c 17 = 0 → c 29 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k283 : c 17 = 1 → c 29 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k284 : c 17 = 2 → c 29 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k285 : c 6 = 1 → c 46 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k286 : c 6 = 2 → c 46 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k287 : c 6 = 0 → c 30 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k288 : c 6 = 1 → c 30 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k289 : c 6 = 2 → c 30 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k290 : c 37 = 0 → c 49 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k291 : c 37 = 1 → c 49 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k292 : c 47 = 0 → c 53 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k293 : c 47 = 2 → c 53 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k294 : c 1 = 0 → c 19 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k295 : c 1 = 1 → c 19 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k296 : c 1 = 2 → c 19 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k297 : c 13 = 2 → c 48 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k298 : c 24 = 0 → c 26 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k299 : c 24 = 1 → c 26 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k300 : c 24 = 2 → c 26 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k301 : c 3 = 1 → c 27 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k302 : c 20 = 0 → c 42 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k303 : c 20 = 1 → c 42 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k304 : c 20 = 2 → c 42 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k305 : c 42 = 0 → c 54 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k306 : c 42 = 1 → c 54 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k307 : c 42 = 2 → c 54 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k308 : c 30 = 0 → c 38 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k309 : c 30 = 1 → c 38 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k310 : c 30 = 2 → c 38 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k311 : c 3 = 0 → c 43 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k312 : c 3 = 1 → c 43 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k313 : c 3 = 2 → c 43 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k314 : c 47 = 0 → c 51 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k315 : c 47 = 1 → c 51 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k316 : c 47 = 2 → c 51 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k317 : c 4 = 0 → c 25 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k318 : c 6 = 1 → c 31 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k319 : c 6 = 2 → c 31 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k320 : c 7 = 0 → c 14 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k321 : c 7 = 1 → c 14 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k322 : c 7 = 2 → c 14 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k323 : c 8 = 1 → c 35 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k324 : c 8 = 2 → c 35 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k325 : c 36 = 1 → c 38 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k326 : c 36 = 2 → c 38 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k327 : c 1 = 0 → c 6 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k328 : c 1 = 1 → c 6 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k329 : c 1 = 2 → c 6 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k330 : c 4 = 0 → c 18 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k331 : c 26 = 0 → c 44 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k332 : c 26 = 1 → c 44 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k333 : c 26 = 2 → c 44 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k334:c 53 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k100 p0 a0
  have k335:c 46 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k134 p0 a0
  have k336:c 36 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k137 p0 a0
  have k337:c 27 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k196 p0 a0
  have k338:c 13 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k219 a0 p0
  have k339:c 22 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k220 p0 a0
  have k340:c 31 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k242 p0 a0
  have k341:c 35 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k251 p0 a0
  have k342:c 25 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k317 p0 a0
  have k343:c 18 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k330 p0 a0
  have k344:c 38 = 1 → c 15 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a1)
   let p2:=fun hu=>k110 p1 hu
   let p3:=fun hu=>k336 hu
   let p4:=fun hu=>k325 hu a0
   let p5:=nn (fun hu=>k48 p3 p4 hu)
   let p6:=fun hu=>k234 hu p5
   k40 p2 a2 p6
  have k345:c 43 = 2 → c 30 ≠ 0 → c 6 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k158 hu a0
   let p1:=nn (fun hu=>k3 hu a3 p0)
   let p2:=fun hu=>k327 p1 hu
   let p3:=fun hu=>k212 hu a0
   let p4:=nn (fun hu=>k38 a1 hu p3)
   let p5:=fun hu=>k288 hu p4
   k8 p2 p5 a2
  have k346:c 38 = 0 → c 6 ≠ 2 → c 51 = 2 → c 1 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k339 hu
   let p1:=fun hu=>k173 hu a0
   let p2:=fun hu=>k76 hu a2
   let p3:=nn (fun hu=>k19 p1 hu p2)
   let p4:=fun hu=>k166 p3 hu
   let p5:=fun hu=>k308 hu a0
   let p6:=fun hu=>k345 hu p5 a1 a3
   let p7:=nn (fun hu=>k57 a4 hu p6)
   let p8:=fun hu=>k211 hu p7
   let p9:=nn (fun hu=>k38 p5 p8 hu)
   let p10:=fun hu=>k181 p9 hu
   let p11:=nn (fun hu=>k53 hu p4 p10)
   let p12:=fun hu=>k213 hu p11
   let p13:=fun hu=>k124 hu a2
   let p14:=nn (fun hu=>k13 p12 hu p13)
   let p15:=fun hu=>k224 p14 hu
   let p16:=fun hu=>k228 hu p11
   let p17:=fun hu=>k312 hu p7
   let p18:=nn (fun hu=>k5 p16 p17 hu)
   let p19:=fun hu=>k147 p18 hu
   k28 p0 p15 p19
  have k347:c 6 ≠ 2 → c 38 ≠ 1 → c 51 = 2 → c 1 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k340 hu
   let p1:=fun hu=>k346 hu a0 a2 a3 a4
   let p2:=nn (fun hu=>k50 p1 a1 hu)
   let p3:=fun hu=>k241 hu p2
   let p4:=nn (fun hu=>k39 p0 hu p3)
   let p5:=fun hu=>k318 hu p4
   let p6:=nn (fun hu=>k8 hu p5 a0)
   let p7:=fun hu=>k287 p6 hu
   let p8:=fun hu=>k310 hu p2
   let p9:=nn (fun hu=>k38 p7 hu p8)
   let p10:=fun hu=>k345 hu p7 a0 a3
   let p11:=nn (fun hu=>k57 a4 hu p10)
   k211 p9 p11
  have k348:c 51 = 2 → c 32 ≠ 1 → c 1 ≠ 1 → c 17 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k76 hu a0
   let p1:=fun hu=>k344 hu p0 a1
   let p2:=nn (fun hu=>k347 hu p1 a0 a2 a4)
   let p3:=fun hu=>k329 hu p2
   let p4:=nn (fun hu=>k3 hu a2 p3)
   let p5:=fun hu=>k199 p4 hu
   let p6:=fun hu=>k335 hu
   let p7:=fun hu=>k286 p2 hu
   let p8:=nn (fun hu=>k61 p6 hu p7)
   let p9:=fun hu=>k98 hu p8
   let p10:=nn (fun hu=>k36 p5 p9 hu)
   let p11:=fun hu=>k284 hu p10
   let p12:=nn (fun hu=>k23 hu a3 p11)
   let p13:=fun hu=>k143 hu p12
   let p14:=fun hu=>k343 hu
   let p15:=fun hu=>k149 hu p10
   let p16:=nn (fun hu=>k25 p14 hu p15)
   let p17:=fun hu=>k208 hu p16
   let p18:=fun hu=>k187 hu a0
   k10 p13 p17 p18
  have k349:c 41 = 0 → c 3 ≠ 1 → c 30 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k179 hu a0
   let p1:=nn (fun hu=>k38 p0 hu a2)
   let p2:=fun hu=>k211 p1 hu
   let p3:=fun hu=>k228 hu a0
   let p4:=nn (fun hu=>k5 p3 a1 hu)
   let p5:=fun hu=>k313 p4 hu
   k57 a3 p2 p5
  have k350:c 6 = 2 → c 29 ≠ 1 → c 51 ≠ 2 → c 1 ≠ 1 → c 17 ≠ 1 → c 47 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k339 hu
   let p1:=fun hu=>k329 hu a0
   let p2:=nn (fun hu=>k3 hu a3 p1)
   let p3:=fun hu=>k199 p2 hu
   let p4:=nn (fun hu=>k36 p3 a1 hu)
   let p5:=fun hu=>k284 hu p4
   let p6:=nn (fun hu=>k23 hu a4 p5)
   let p7:=fun hu=>k182 p6 hu
   let p8:=nn (fun hu=>k62 p7 hu a5)
   let p9:=fun hu=>k315 p8 hu
   let p10:=nn (fun hu=>k68 hu p9 a2)
   let p11:=fun hu=>k122 hu p10
   let p12:=fun hu=>k341 hu
   let p13:=fun hu=>k143 hu p6
   let p14:=fun hu=>k343 hu
   let p15:=fun hu=>k149 hu p4
   let p16:=nn (fun hu=>k25 p14 hu p15)
   let p17:=fun hu=>k208 hu p16
   let p18:=nn (fun hu=>k10 p13 p17 hu)
   let p19:=fun hu=>k324 p18 hu
   let p20:=nn (fun hu=>k47 p12 hu p19)
   let p21:=fun hu=>k226 hu p20
   let p22:=nn (fun hu=>k13 p11 p21 hu)
   let p23:=fun hu=>k225 p22 hu
   let p24:=nn (fun hu=>k28 p0 hu p23)
   let p25:=fun hu=>k146 hu p24
   let p26:=fun hu=>k289 a0 hu
   let p27:=fun hu=>k349 hu p25 p26 a6
   let p28:=fun hu=>k215 p22 hu
   let p29:=nn (fun hu=>k53 p27 hu p28)
   let p30:=fun hu=>k180 hu p29
   let p31:=nn (fun hu=>k38 hu p30 p26)
   let p32:=fun hu=>k308 p31 hu
   let p33:=fun hu=>k340 hu
   let p34:=fun hu=>k319 a0 hu
   let p35:=nn (fun hu=>k39 p33 hu p34)
   let p36:=fun hu=>k240 p35 hu
   let p37:=fun hu=>k74 hu p10
   let p38:=fun hu=>k166 hu p29
   let p39:=nn (fun hu=>k19 p37 p38 hu)
   let p40:=fun hu=>k175 p39 hu
   k50 p32 p36 p40
  have k351:c 51 = 0 → c 11 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k341 hu
   let p1:=fun hu=>k185 hu a0
   let p2:=nn (fun hu=>k10 p1 hu a2)
   let p3:=fun hu=>k323 p2 hu
   let p4:=fun hu=>k122 hu a0
   let p5:=nn (fun hu=>k13 p4 a1 hu)
   let p6:=fun hu=>k227 p5 hu
   k47 p0 p3 p6
  have k352:c 41 = 1 → c 8 ≠ 2 → c 38 ≠ 2 → c 51 ≠ 2 → c 32 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k166 hu a0
   let p1:=fun hu=>k214 hu a0
   let p2:=fun hu=>k351 hu p1 a1
   let p3:=nn (fun hu=>k68 p2 hu a3)
   let p4:=fun hu=>k315 hu p3
   let p5:=nn (fun hu=>k62 hu p4 a5)
   let p6:=fun hu=>k276 hu p5
   let p7:=nn (fun hu=>k40 p6 a4 hu)
   let p8:=fun hu=>k112 hu p7
   let p9:=nn (fun hu=>k19 hu p0 p8)
   let p10:=fun hu=>k344 hu p8 a4
   let p11:=nn (fun hu=>k50 hu p10 a2)
   k173 p9 p11
  have k353:c 46 = 1 → c 32 ≠ 1 → c 1 ≠ 1 → c 17 ≠ 1 → c 47 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k339 hu
   let p1:=fun hu=>k98 hu a0
   let p2:=fun hu=>k285 hu a0
   let p3:=fun hu=>k348 hu a1 a2 a3 a5
   let p4:=fun hu=>k350 hu p1 p3 a2 a3 a4 a5
   let p5:=nn (fun hu=>k8 hu p2 p4)
   let p6:=fun hu=>k327 hu p5
   let p7:=nn (fun hu=>k3 p6 a2 hu)
   let p8:=fun hu=>k201 p7 hu
   let p9:=nn (fun hu=>k36 hu p1 p8)
   let p10:=fun hu=>k282 hu p9
   let p11:=nn (fun hu=>k23 p10 a3 hu)
   let p12:=fun hu=>k145 hu p11
   let p13:=fun hu=>k287 p5 hu
   let p14:=fun hu=>k345 hu p13 p4 a2
   let p15:=nn (fun hu=>k57 a5 hu p14)
   let p16:=fun hu=>k211 hu p15
   let p17:=nn (fun hu=>k38 p13 p16 hu)
   let p18:=fun hu=>k310 p17 hu
   let p19:=fun hu=>k352 hu p12 p18 p3 a1 a4
   let p20:=fun hu=>k181 p17 hu
   let p21:=nn (fun hu=>k53 hu p19 p20)
   let p22:=fun hu=>k228 hu p21
   let p23:=fun hu=>k312 hu p15
   let p24:=nn (fun hu=>k5 p22 p23 hu)
   let p25:=fun hu=>k147 p24 hu
   let p26:=nn (fun hu=>k28 p0 hu p25)
   let p27:=fun hu=>k224 hu p26
   let p28:=fun hu=>k351 hu p27 p12
   let p29:=nn (fun hu=>k68 p28 hu p3)
   let p30:=fun hu=>k315 hu p29
   let p31:=nn (fun hu=>k62 hu p30 a4)
   let p32:=fun hu=>k276 hu p31
   let p33:=fun hu=>k165 hu p21
   let p34:=fun hu=>k75 hu p29
   let p35:=nn (fun hu=>k19 p33 p34 hu)
   let p36:=fun hu=>k112 p35 hu
   k40 p32 a1 p36
  have k354:c 51 = 1 → c 41 ≠ 1 → c 6 ≠ 2 → c 32 ≠ 1 → c 1 ≠ 1 → c 47 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k340 hu
   let p1:=fun hu=>k75 hu a0
   let p2:=fun hu=>k315 hu a0
   let p3:=nn (fun hu=>k62 hu p2 a5)
   let p4:=fun hu=>k276 hu p3
   let p5:=nn (fun hu=>k40 p4 a3 hu)
   let p6:=fun hu=>k112 hu p5
   let p7:=nn (fun hu=>k19 hu p1 p6)
   let p8:=fun hu=>k173 p7 hu
   let p9:=fun hu=>k344 hu p6 a3
   let p10:=nn (fun hu=>k50 p8 p9 hu)
   let p11:=fun hu=>k241 hu p10
   let p12:=nn (fun hu=>k39 p0 hu p11)
   let p13:=fun hu=>k318 hu p12
   let p14:=nn (fun hu=>k8 hu p13 a2)
   let p15:=fun hu=>k287 p14 hu
   let p16:=fun hu=>k165 p7 hu
   let p17:=nn (fun hu=>k53 p16 a1 hu)
   let p18:=fun hu=>k181 hu p17
   let p19:=nn (fun hu=>k38 p15 hu p18)
   let p20:=fun hu=>k345 hu p15 a2 a4
   let p21:=nn (fun hu=>k57 a6 hu p20)
   k211 p19 p21
  have k355:c 30 ≠ 0 → c 30 ≠ 2 → c 6 ≠ 2 → c 1 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k38 a0 hu a1)
   let p1:=fun hu=>k211 p0 hu
   let p2:=fun hu=>k345 hu a0 a2 a3
   k57 a4 p1 p2
  have k356:c 30 = 0 → c 41 ≠ 1 → c 6 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k340 hu
   let p1:=fun hu=>k287 hu a0
   let p2:=nn (fun hu=>k8 p1 hu a2)
   let p3:=fun hu=>k318 p2 hu
   let p4:=nn (fun hu=>k39 p0 p3 hu)
   let p5:=fun hu=>k308 a0 hu
   let p6:=fun hu=>k179 a0 hu
   let p7:=nn (fun hu=>k53 p6 a1 hu)
   let p8:=fun hu=>k167 hu p7
   let p9:=fun hu=>k344 hu p8 a3
   let p10:=nn (fun hu=>k50 p5 p9 hu)
   k241 p4 p10
  have k357:c 8 = 2 → c 29 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k145 a0 hu
   let p1:=nn (fun hu=>k23 hu a2 p0)
   let p2:=fun hu=>k282 p1 hu
   let p3:=fun hu=>k343 hu
   let p4:=fun hu=>k209 a0 hu
   let p5:=nn (fun hu=>k25 p3 hu p4)
   let p6:=fun hu=>k148 p5 hu
   k36 p2 p6 a1
  have k358:c 11 = 1 → c 6 ≠ 2 → c 32 ≠ 1 → c 1 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k214 a0 hu
   let p1:=fun hu=>k356 hu p0 a1 a2
   let p2:=fun hu=>k345 hu p1 a1 a3
   let p3:=nn (fun hu=>k57 a4 hu p2)
   let p4:=fun hu=>k312 hu p3
   let p5:=fun hu=>k339 hu
   let p6:=fun hu=>k224 a0 hu
   let p7:=nn (fun hu=>k28 p5 p6 hu)
   let p8:=fun hu=>k147 hu p7
   let p9:=nn (fun hu=>k5 hu p4 p8)
   let p10:=nn (fun hu=>k355 p1 hu a1 a3 a4)
   let p11:=fun hu=>k181 p10 hu
   let p12:=nn (fun hu=>k53 hu p0 p11)
   k228 p9 p12
  have k359:c 53 = 2 → c 13 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k342 hu
   let p2:=fun hu=>k150 hu a0
   let p3:=nn (fun hu=>k32 p1 hu p2)
   let p4:=fun hu=>k130 p3 hu
   let p5:=fun hu=>k83 a1 hu
   let p6:=fun hu=>k142 hu a0
   let p7:=nn (fun hu=>k26 p5 hu p6)
   let p8:=fun hu=>k295 hu p7
   let p9:=fun hu=>k108 hu p7
   let p10:=fun hu=>k293 hu a0
   let p11:=fun hu=>k265 a1 hu
   let p12:=fun hu=>k353 hu p4 p8 p9 p10 p11
   let p13:=nn (fun hu=>k61 p0 p12 hu)
   let p14:=fun hu=>k286 hu p13
   let p15:=fun hu=>k358 hu p14 p4 p8 p11
   let p16:=fun hu=>k99 hu p13
   let p17:=fun hu=>k357 hu p16 p9
   let p18:=fun hu=>k351 hu p15 p17
   let p19:=fun hu=>k348 hu p4 p8 p9 p11
   let p20:=nn (fun hu=>k68 p18 hu p19)
   let p21:=nn (fun hu=>k354 p20 hu p14 p4 p8 p10 p11)
   let p22:=nn (fun hu=>k352 p21 p17 hu p19 p4 p10)
   let p23:=fun hu=>k310 hu p22
   let p24:=nn (fun hu=>k355 hu p23 p14 p8 p11)
   let p25:=fun hu=>k287 hu p24
   let p26:=fun hu=>k340 hu
   let p27:=fun hu=>k241 hu p22
   let p28:=nn (fun hu=>k39 p26 hu p27)
   let p29:=fun hu=>k318 hu p28
   k8 p25 p29 p14
  have k360:c 32 ≠ 1 → c 41 = 1 → c 38 ≠ 2 → c 51 ≠ 0 → c 8 ≠ 2 → c 1 ≠ 1 → c 17 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k348 hu a0 a5 a6 a7
   let p1:=nn (fun hu=>k68 a3 hu p0)
   let p2:=fun hu=>k186 hu p1
   let p3:=nn (fun hu=>k10 hu p2 a4)
   let p4:=nn (fun hu=>k352 a1 a4 a2 p0 a0 hu)
   let p5:=fun hu=>k184 hu p4
   let p6:=nn (fun hu=>k23 hu a6 p5)
   k143 p3 p6
  have k361:c 47 = 2 → c 51 ≠ 0 → c 8 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k184 hu a0
   let p1:=nn (fun hu=>k23 hu a3 p0)
   let p2:=fun hu=>k143 hu p1
   let p3:=fun hu=>k316 a0 hu
   let p4:=nn (fun hu=>k68 a1 hu p3)
   let p5:=fun hu=>k186 hu p4
   k10 p2 p5 a2
  have k362:c 51 ≠ 0 → c 8 ≠ 2 → c 1 ≠ 1 → c 17 ≠ 1 → c 13 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k334 hu
   let p1:=fun hu=>k359 hu a4
   let p2:=nn (fun hu=>k70 hu p0 p1)
   let p3:=fun hu=>k292 hu p2
   let p4:=fun hu=>k361 hu a0 a1 a3
   let p5:=nn (fun hu=>k62 p3 hu p4)
   let p6:=fun hu=>k315 p5 hu
   let p7:=fun hu=>k277 hu p5
   let p8:=fun hu=>k265 a4 hu
   let p9:=fun hu=>k348 hu p7 a2 a3 p8
   k68 a0 p6 p9
  have k363:c 19 = 1 → c 46 = 2 → c 13 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k99 hu a1
   let p1:=fun hu=>k108 hu a0
   let p2:=fun hu=>k357 hu p0 p1
   let p3:=fun hu=>k295 hu a0
   let p4:=nn (fun hu=>k362 hu p2 p3 p1 a2)
   let p5:=nn (fun hu=>k351 p4 hu p2)
   let p6:=fun hu=>k214 p5 hu
   let p7:=fun hu=>k74 hu p4
   let p8:=fun hu=>k286 hu a1
   let p9:=fun hu=>k265 a2 hu
   let p10:=nn (fun hu=>k358 p5 p8 hu p3 p9)
   let p11:=fun hu=>k111 hu p10
   let p12:=nn (fun hu=>k19 p7 p11 hu)
   let p13:=fun hu=>k167 p12 hu
   let p14:=nn (fun hu=>k53 hu p6 p13)
   let p15:=fun hu=>k228 hu p14
   let p16:=fun hu=>k339 hu
   let p17:=fun hu=>k224 p5 hu
   let p18:=nn (fun hu=>k28 p16 p17 hu)
   let p19:=fun hu=>k147 hu p18
   let p20:=nn (fun hu=>k5 p15 hu p19)
   let p21:=fun hu=>k179 hu p14
   let p22:=fun hu=>k345 hu p21 p8 p3
   let p23:=nn (fun hu=>k57 p9 hu p22)
   k312 p20 p23
  have k364:c 8 ≠ 2 → c 51 = 0 → c 17 ≠ 2 → c 6 ≠ 2 → c 29 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k351 a1 hu a0)
   let p1:=fun hu=>k214 p0 hu
   let p2:=fun hu=>k74 hu a1
   let p3:=fun hu=>k185 hu a1
   let p4:=nn (fun hu=>k10 p3 hu a0)
   let p5:=fun hu=>k144 p4 hu
   let p6:=nn (fun hu=>k23 hu p5 a2)
   let p7:=fun hu=>k282 p6 hu
   let p8:=nn (fun hu=>k36 p7 hu a4)
   let p9:=fun hu=>k200 hu p8
   let p10:=nn (fun hu=>k358 p0 a3 hu p9 a5)
   let p11:=fun hu=>k111 hu p10
   let p12:=nn (fun hu=>k19 p2 p11 hu)
   let p13:=fun hu=>k167 p12 hu
   let p14:=nn (fun hu=>k53 hu p1 p13)
   let p15:=fun hu=>k228 hu p14
   let p16:=fun hu=>k339 hu
   let p17:=fun hu=>k224 p0 hu
   let p18:=nn (fun hu=>k28 p16 p17 hu)
   let p19:=fun hu=>k147 hu p18
   let p20:=nn (fun hu=>k5 p15 hu p19)
   let p21:=fun hu=>k179 hu p14
   let p22:=fun hu=>k345 hu p21 a3 p9
   let p23:=nn (fun hu=>k57 a5 hu p22)
   k312 p20 p23
  have k365:c 51 = 0 → c 1 ≠ 2 → c 17 ≠ 2 → c 6 ≠ 2 → c 29 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k343 hu
   let p1:=nn (fun hu=>k364 hu a0 a2 a3 a4 a5)
   let p2:=fun hu=>k209 p1 hu
   let p3:=nn (fun hu=>k25 p0 hu p2)
   let p4:=fun hu=>k148 p3 hu
   let p5:=nn (fun hu=>k36 hu p4 a4)
   let p6:=fun hu=>k199 hu p5
   let p7:=nn (fun hu=>k3 p6 hu a1)
   let p8:=fun hu=>k328 p7 hu
   let p9:=nn (fun hu=>k8 hu p8 a3)
   let p10:=fun hu=>k287 p9 hu
   let p11:=fun hu=>k157 p7 hu
   let p12:=nn (fun hu=>k57 a5 p11 hu)
   let p13:=fun hu=>k212 hu p12
   let p14:=nn (fun hu=>k38 p10 hu p13)
   let p15:=fun hu=>k339 hu
   let p16:=fun hu=>k122 hu a0
   let p17:=fun hu=>k341 hu
   let p18:=fun hu=>k324 p1 hu
   let p19:=nn (fun hu=>k47 p17 hu p18)
   let p20:=fun hu=>k226 hu p19
   let p21:=nn (fun hu=>k13 p16 p20 hu)
   let p22:=fun hu=>k225 p21 hu
   let p23:=nn (fun hu=>k28 p15 hu p22)
   let p24:=fun hu=>k146 hu p23
   let p25:=fun hu=>k349 hu p24 p13 a5
   let p26:=fun hu=>k215 p21 hu
   let p27:=nn (fun hu=>k53 p25 hu p26)
   k180 p14 p27
  have k366:c 41 = 0 → c 30 ≠ 2 → c 11 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 hu
   let p1:=nn (fun hu=>k349 a0 hu a1 a3)
   let p2:=fun hu=>k146 p1 hu
   let p3:=fun hu=>k213 hu a0
   let p4:=nn (fun hu=>k13 p3 a2 hu)
   let p5:=fun hu=>k225 p4 hu
   k28 p0 p2 p5
  have k367:c 8 = 2 → c 46 = 2 → c 13 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k336 hu
   let p1:=fun hu=>k83 a2 hu
   let p2:=fun hu=>k363 hu a1 a2
   let p3:=nn (fun hu=>k26 p1 p2 hu)
   let p4:=fun hu=>k296 hu p3
   let p5:=fun hu=>k145 a0 hu
   let p6:=fun hu=>k286 hu a1
   let p7:=fun hu=>k99 hu a1
   let p8:=fun hu=>k265 a2 hu
   let p9:=fun hu=>k365 hu p4 p5 p6 p7 p8
   let p10:=fun hu=>k187 a0 hu
   let p11:=nn (fun hu=>k68 p9 hu p10)
   let p12:=fun hu=>k75 hu p11
   let p13:=fun hu=>k343 hu
   let p14:=fun hu=>k209 a0 hu
   let p15:=nn (fun hu=>k25 p13 hu p14)
   let p16:=fun hu=>k148 p15 hu
   let p17:=nn (fun hu=>k36 hu p16 p7)
   let p18:=fun hu=>k199 hu p17
   let p19:=nn (fun hu=>k3 p18 hu p4)
   let p20:=fun hu=>k157 p19 hu
   let p21:=nn (fun hu=>k57 p8 p20 hu)
   let p22:=fun hu=>k212 hu p21
   let p23:=fun hu=>k341 hu
   let p24:=fun hu=>k324 a0 hu
   let p25:=nn (fun hu=>k47 p23 hu p24)
   let p26:=fun hu=>k226 hu p25
   let p27:=fun hu=>k366 hu p22 p26 p8
   let p28:=fun hu=>k328 p19 hu
   let p29:=nn (fun hu=>k8 hu p28 p6)
   let p30:=fun hu=>k287 p29 hu
   let p31:=nn (fun hu=>k38 p30 hu p22)
   let p32:=fun hu=>k180 p31 hu
   let p33:=nn (fun hu=>k53 p27 p32 hu)
   let p34:=fun hu=>k167 hu p33
   let p35:=nn (fun hu=>k19 hu p12 p34)
   let p36:=fun hu=>k110 p35 hu
   let p37:=fun hu=>k334 hu
   let p38:=fun hu=>k359 hu a2
   let p39:=nn (fun hu=>k70 hu p37 p38)
   let p40:=fun hu=>k292 hu p39
   let p41:=nn (fun hu=>k357 a0 p7 hu)
   let p42:=fun hu=>k183 p41 hu
   let p43:=nn (fun hu=>k62 p40 p42 hu)
   let p44:=fun hu=>k278 hu p43
   let p45:=nn (fun hu=>k40 p36 hu p44)
   let p46:=fun hu=>k233 p45 hu
   let p47:=fun hu=>k173 p35 hu
   let p48:=fun hu=>k309 p31 hu
   let p49:=nn (fun hu=>k50 p47 p48 hu)
   let p50:=fun hu=>k326 hu p49
   k48 p0 p46 p50
  have k368:c 51 = 1 → c 41 = 2 → c 8 ≠ 2 → c 51 ≠ 0 → c 1 ≠ 2 → c 6 ≠ 2 → c 29 ≠ 2 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k315 hu a0
   let p1:=nn (fun hu=>k62 a7 p0 hu)
   let p2:=nn (fun hu=>k361 p1 a3 a2 hu)
   let p3:=fun hu=>k283 p2 hu
   let p4:=nn (fun hu=>k36 hu p3 a6)
   let p5:=fun hu=>k199 hu p4
   let p6:=nn (fun hu=>k3 p5 hu a4)
   let p7:=fun hu=>k328 p6 hu
   let p8:=nn (fun hu=>k8 hu p7 a5)
   let p9:=fun hu=>k75 hu a0
   let p10:=fun hu=>k167 hu a1
   let p11:=nn (fun hu=>k19 hu p9 p10)
   let p12:=fun hu=>k173 p11 hu
   let p13:=fun hu=>k336 hu
   let p14:=fun hu=>k110 p11 hu
   let p15:=fun hu=>k278 hu p1
   let p16:=nn (fun hu=>k40 p14 hu p15)
   let p17:=fun hu=>k233 p16 hu
   let p18:=nn (fun hu=>k48 p13 p17 hu)
   let p19:=fun hu=>k326 p18 hu
   let p20:=nn (fun hu=>k50 p12 hu p19)
   let p21:=fun hu=>k309 hu p20
   let p22:=fun hu=>k181 hu a1
   let p23:=nn (fun hu=>k38 hu p21 p22)
   k287 p8 p23
  have k369:c 17 ≠ 1 → c 46 = 2 → c 13 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k99 hu a1
   let p1:=fun hu=>k357 hu p0 a0
   let p2:=fun hu=>k83 a2 hu
   let p3:=fun hu=>k363 hu a1 a2
   let p4:=nn (fun hu=>k26 p2 p3 hu)
   let p5:=fun hu=>k109 hu p4
   let p6:=fun hu=>k286 hu a1
   let p7:=fun hu=>k265 a2 hu
   let p8:=fun hu=>k364 p1 hu p5 p6 p0 p7
   let p9:=nn (fun hu=>k362 p8 p1 hu a0 a2)
   let p10:=nn (fun hu=>k23 hu a0 p5)
   let p11:=fun hu=>k282 p10 hu
   let p12:=nn (fun hu=>k36 p11 hu p0)
   k200 p9 p12
  have k370:c 46 = 2 → c 13 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k369 hu a0 a1)
   let p1:=fun hu=>k283 p0 hu
   let p2:=fun hu=>k99 hu a0
   let p3:=nn (fun hu=>k36 hu p1 p2)
   let p4:=fun hu=>k199 hu p3
   let p5:=fun hu=>k83 a1 hu
   let p6:=fun hu=>k363 hu a0 a1
   let p7:=nn (fun hu=>k26 p5 p6 hu)
   let p8:=fun hu=>k296 hu p7
   let p9:=nn (fun hu=>k3 p4 hu p8)
   let p10:=fun hu=>k328 p9 hu
   let p11:=fun hu=>k286 hu a0
   let p12:=nn (fun hu=>k8 hu p10 p11)
   let p13:=fun hu=>k287 p12 hu
   let p14:=fun hu=>k265 a1 hu
   let p15:=fun hu=>k157 p9 hu
   let p16:=nn (fun hu=>k57 p14 p15 hu)
   let p17:=fun hu=>k212 hu p16
   let p18:=nn (fun hu=>k38 p13 hu p17)
   let p19:=fun hu=>k367 hu a0 a1
   let p20:=fun hu=>k24 p0 hu
   let p21:=fun hu=>k364 p19 hu p20 p11 p2 p14
   let p22:=fun hu=>k334 hu
   let p23:=fun hu=>k359 hu a1
   let p24:=nn (fun hu=>k70 hu p22 p23)
   let p25:=fun hu=>k292 hu p24
   let p26:=fun hu=>k183 p0 hu
   let p27:=nn (fun hu=>k62 p25 p26 hu)
   let p28:=fun hu=>k316 p27 hu
   let p29:=nn (fun hu=>k68 p21 hu p28)
   let p30:=fun hu=>k123 hu p29
   let p31:=fun hu=>k366 hu p17 p30 p14
   let p32:=fun hu=>k368 p29 hu p19 p21 p8 p11 p2 p25
   let p33:=nn (fun hu=>k53 p31 hu p32)
   k180 p18 p33
  have k371:c 38 = 2 → c 15 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k175 hu a0
   let p1:=nn (fun hu=>k19 hu a1 p0)
   let p2:=fun hu=>k110 p1 hu
   let p3:=fun hu=>k336 hu
   let p4:=fun hu=>k326 hu a0
   let p5:=nn (fun hu=>k48 p3 hu p4)
   let p6:=fun hu=>k233 hu p5
   k40 p2 p6 a2
  have k372:c 30 = 0 → c 38 ≠ 2 → c 6 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k340 hu
   let p1:=fun hu=>k308 a0 hu
   let p2:=nn (fun hu=>k50 p1 hu a1)
   let p3:=fun hu=>k240 hu p2
   let p4:=fun hu=>k287 hu a0
   let p5:=nn (fun hu=>k8 p4 a2 hu)
   let p6:=fun hu=>k319 p5 hu
   k39 p0 p3 p6
  have k373:c 30 ≠ 2 → c 30 ≠ 0 → c 38 ≠ 2 → c 11 ≠ 1 → c 15 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k38 a1 hu a0)
   let p1:=fun hu=>k309 p0 hu
   let p2:=nn (fun hu=>k50 hu p1 a2)
   let p3:=fun hu=>k173 hu p2
   let p4:=fun hu=>k366 hu a0 a3 a5
   let p5:=fun hu=>k180 p0 hu
   let p6:=nn (fun hu=>k53 p4 p5 hu)
   let p7:=fun hu=>k167 hu p6
   k19 p3 a4 p7
  have k374:c 17 = 1 → c 51 ≠ 0 → c 13 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k370 hu a2
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k285 hu p2
   let p4:=fun hu=>k334 hu
   let p5:=fun hu=>k359 hu a2
   let p6:=nn (fun hu=>k70 hu p4 p5)
   let p7:=fun hu=>k292 hu p6
   let p8:=fun hu=>k183 a0 hu
   let p9:=nn (fun hu=>k62 p7 p8 hu)
   let p10:=fun hu=>k316 p9 hu
   let p11:=nn (fun hu=>k68 a1 hu p10)
   let p12:=fun hu=>k75 hu p11
   let p13:=fun hu=>k278 hu p9
   let p14:=fun hu=>k371 hu p12 p13
   let p15:=fun hu=>k372 hu p14 p3
   let p16:=fun hu=>k123 hu p11
   let p17:=fun hu=>k265 a2 hu
   let p18:=nn (fun hu=>k373 hu p15 p14 p16 p12 p17)
   let p19:=fun hu=>k289 hu p18
   let p20:=nn (fun hu=>k8 hu p3 p19)
   let p21:=fun hu=>k327 hu p20
   let p22:=fun hu=>k212 p18 hu
   let p23:=nn (fun hu=>k57 p17 hu p22)
   let p24:=fun hu=>k157 hu p23
   let p25:=fun hu=>k83 a2 hu
   let p26:=fun hu=>k108 a0 hu
   let p27:=nn (fun hu=>k26 p25 p26 hu)
   let p28:=fun hu=>k296 hu p27
   k3 p21 p24 p28
  have k375:c 8 ≠ 2 → c 51 ≠ 0 → c 13 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k343 hu
   let p1:=fun hu=>k374 hu a1 a2
   let p2:=fun hu=>k83 a2 hu
   let p3:=nn (fun hu=>k362 a1 a0 hu p1 a2)
   let p4:=fun hu=>k295 p3 hu
   let p5:=nn (fun hu=>k26 p2 p4 hu)
   let p6:=fun hu=>k109 hu p5
   let p7:=nn (fun hu=>k23 hu p1 p6)
   let p8:=fun hu=>k143 hu p7
   let p9:=nn (fun hu=>k10 p8 hu a0)
   let p10:=fun hu=>k208 p9 hu
   let p11:=fun hu=>k282 p7 hu
   let p12:=fun hu=>k335 hu
   let p13:=fun hu=>k370 hu a2
   let p14:=nn (fun hu=>k61 p12 hu p13)
   let p15:=fun hu=>k98 hu p14
   let p16:=nn (fun hu=>k36 p11 p15 hu)
   let p17:=fun hu=>k149 hu p16
   k25 p0 p10 p17
  have k376:c 51 ≠ 0 → c 13 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k370 hu a1
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k285 hu p2
   let p4:=nn (fun hu=>k375 hu a0 a1)
   let p5:=fun hu=>k187 p4 hu
   let p6:=nn (fun hu=>k68 a0 hu p5)
   let p7:=fun hu=>k75 hu p6
   let p8:=fun hu=>k334 hu
   let p9:=fun hu=>k359 hu a1
   let p10:=nn (fun hu=>k70 hu p8 p9)
   let p11:=fun hu=>k292 hu p10
   let p12:=fun hu=>k315 hu p6
   let p13:=nn (fun hu=>k62 p11 p12 hu)
   let p14:=fun hu=>k278 hu p13
   let p15:=fun hu=>k371 hu p7 p14
   let p16:=fun hu=>k372 hu p15 p3
   let p17:=fun hu=>k123 hu p6
   let p18:=fun hu=>k265 a1 hu
   let p19:=nn (fun hu=>k373 hu p16 p15 p17 p7 p18)
   let p20:=fun hu=>k289 hu p19
   let p21:=nn (fun hu=>k8 hu p3 p20)
   let p22:=fun hu=>k327 hu p21
   let p23:=fun hu=>k212 p19 hu
   let p24:=nn (fun hu=>k57 p18 hu p23)
   let p25:=fun hu=>k157 hu p24
   let p26:=fun hu=>k374 hu a0 a1
   let p27:=nn (fun hu=>k357 p4 hu p26)
   let p28:=fun hu=>k201 hu p27
   k3 p22 p25 p28
  have k377:c 8 = 2 → c 1 ≠ 1 → c 17 ≠ 1 → c 13 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k357 a0 hu a2)
   let p1:=fun hu=>k201 hu p0
   let p2:=nn (fun hu=>k3 hu a1 p1)
   let p3:=fun hu=>k327 p2 hu
   let p4:=fun hu=>k335 hu
   let p5:=fun hu=>k370 hu a3
   let p6:=nn (fun hu=>k61 p4 hu p5)
   let p7:=fun hu=>k285 hu p6
   let p8:=nn (fun hu=>k8 p3 p7 hu)
   let p9:=fun hu=>k289 p8 hu
   let p10:=fun hu=>k339 hu
   let p11:=nn (fun hu=>k376 hu a3)
   let p12:=fun hu=>k122 hu p11
   let p13:=fun hu=>k341 hu
   let p14:=fun hu=>k324 a0 hu
   let p15:=nn (fun hu=>k47 p13 hu p14)
   let p16:=fun hu=>k226 hu p15
   let p17:=nn (fun hu=>k13 p12 p16 hu)
   let p18:=fun hu=>k225 p17 hu
   let p19:=nn (fun hu=>k28 p10 hu p18)
   let p20:=fun hu=>k146 hu p19
   let p21:=fun hu=>k265 a3 hu
   let p22:=fun hu=>k349 hu p20 p9 p21
   let p23:=fun hu=>k215 p17 hu
   let p24:=nn (fun hu=>k53 p22 hu p23)
   let p25:=fun hu=>k166 hu p24
   let p26:=fun hu=>k37 hu p0
   let p27:=fun hu=>k187 a0 hu
   let p28:=nn (fun hu=>k350 p8 p26 p27 a1 a2 hu p21)
   let p29:=fun hu=>k278 hu p28
   let p30:=fun hu=>k371 hu p25 p29
   let p31:=fun hu=>k372 hu p30 p7
   k373 p9 p31 p30 p16 p25 p21
  have k378:c 1 ≠ 1 → c 17 ≠ 1 → c 13 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k370 hu a2
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k98 hu p2
   let p4:=fun hu=>k343 hu
   let p5:=nn (fun hu=>k376 hu a2)
   let p6:=fun hu=>k185 hu p5
   let p7:=fun hu=>k377 hu a0 a1 a2
   let p8:=nn (fun hu=>k10 p6 hu p7)
   let p9:=fun hu=>k208 p8 hu
   let p10:=nn (fun hu=>k25 p4 p9 hu)
   let p11:=fun hu=>k149 p10 hu
   let p12:=nn (fun hu=>k36 hu p3 p11)
   let p13:=fun hu=>k282 hu p12
   let p14:=nn (fun hu=>k23 p13 a1 hu)
   let p15:=fun hu=>k184 p14 hu
   let p16:=fun hu=>k265 a2 hu
   let p17:=nn (fun hu=>k353 p2 hu a0 a1 p15 p16)
   let p18:=fun hu=>k334 hu
   let p19:=fun hu=>k359 hu a2
   let p20:=nn (fun hu=>k70 hu p18 p19)
   let p21:=fun hu=>k292 hu p20
   let p22:=nn (fun hu=>k62 p21 hu p15)
   k277 p17 p22
  have k379:c 17 ≠ 1 → c 13 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k265 a1 hu
   let p1:=nn (fun hu=>k378 hu a0 a1)
   let p2:=fun hu=>k157 p1 hu
   let p3:=nn (fun hu=>k57 p0 p2 hu)
   let p4:=fun hu=>k212 hu p3
   let p5:=fun hu=>k341 hu
   let p6:=nn (fun hu=>k376 hu a1)
   let p7:=fun hu=>k185 hu p6
   let p8:=fun hu=>k343 hu
   let p9:=fun hu=>k83 a1 hu
   let p10:=fun hu=>k295 p1 hu
   let p11:=nn (fun hu=>k26 p9 p10 hu)
   let p12:=fun hu=>k109 hu p11
   let p13:=nn (fun hu=>k23 hu a0 p12)
   let p14:=fun hu=>k282 p13 hu
   let p15:=fun hu=>k335 hu
   let p16:=fun hu=>k370 hu a1
   let p17:=nn (fun hu=>k61 p15 hu p16)
   let p18:=fun hu=>k98 hu p17
   let p19:=nn (fun hu=>k36 p14 p18 hu)
   let p20:=fun hu=>k149 hu p19
   let p21:=nn (fun hu=>k25 p8 hu p20)
   let p22:=fun hu=>k208 hu p21
   let p23:=nn (fun hu=>k10 p7 p22 hu)
   let p24:=fun hu=>k324 p23 hu
   let p25:=nn (fun hu=>k47 p5 hu p24)
   let p26:=fun hu=>k226 hu p25
   let p27:=fun hu=>k366 hu p4 p26 p0
   let p28:=fun hu=>k122 hu p6
   let p29:=nn (fun hu=>k13 p28 p26 hu)
   let p30:=fun hu=>k215 p29 hu
   let p31:=nn (fun hu=>k53 p27 hu p30)
   let p32:=fun hu=>k180 hu p31
   let p33:=nn (fun hu=>k38 hu p32 p4)
   let p34:=fun hu=>k74 hu p6
   let p35:=fun hu=>k166 hu p31
   let p36:=nn (fun hu=>k19 p34 p35 hu)
   let p37:=fun hu=>k175 p36 hu
   let p38:=fun hu=>k285 hu p17
   k372 p33 p37 p38
  have k380:c 30 ≠ 2 → c 13 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k341 hu
   let p1:=nn (fun hu=>k376 hu a1)
   let p2:=fun hu=>k185 hu p1
   let p3:=nn (fun hu=>k379 hu a1)
   let p4:=fun hu=>k144 hu p3
   let p5:=nn (fun hu=>k10 p2 p4 hu)
   let p6:=fun hu=>k324 p5 hu
   let p7:=nn (fun hu=>k47 p0 hu p6)
   let p8:=fun hu=>k226 hu p7
   let p9:=fun hu=>k265 a1 hu
   let p10:=fun hu=>k366 hu a0 p8 p9
   let p11:=fun hu=>k122 hu p1
   let p12:=nn (fun hu=>k13 p11 p8 hu)
   let p13:=fun hu=>k215 p12 hu
   let p14:=nn (fun hu=>k53 p10 hu p13)
   let p15:=fun hu=>k166 hu p14
   let p16:=fun hu=>k334 hu
   let p17:=fun hu=>k359 hu a1
   let p18:=nn (fun hu=>k70 hu p16 p17)
   let p19:=fun hu=>k292 hu p18
   let p20:=fun hu=>k183 p3 hu
   let p21:=nn (fun hu=>k62 p19 p20 hu)
   let p22:=fun hu=>k278 hu p21
   let p23:=fun hu=>k371 hu p15 p22
   let p24:=fun hu=>k335 hu
   let p25:=fun hu=>k370 hu a1
   let p26:=nn (fun hu=>k61 p24 hu p25)
   let p27:=fun hu=>k285 hu p26
   let p28:=fun hu=>k372 hu p23 p27
   k373 a0 p28 p23 p8 p15 p9
  have k381:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k370 hu a0
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k285 hu p2
   let p4:=nn (fun hu=>k380 hu a0)
   let p5:=fun hu=>k289 hu p4
   let p6:=nn (fun hu=>k8 hu p3 p5)
   let p7:=fun hu=>k327 hu p6
   let p8:=fun hu=>k265 a0 hu
   let p9:=fun hu=>k212 p4 hu
   let p10:=nn (fun hu=>k57 p8 hu p9)
   let p11:=fun hu=>k157 hu p10
   let p12:=fun hu=>k83 a0 hu
   let p13:=nn (fun hu=>k379 hu a0)
   let p14:=fun hu=>k108 p13 hu
   let p15:=nn (fun hu=>k26 p12 p14 hu)
   let p16:=fun hu=>k296 hu p15
   k3 p7 p11 p16
  have k382:c 13 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k381 hu
   let p1:=fun hu=>k338 hu
   k15 p0 p1 a0
  have k383:c 19 = 2 → False :=fun a0=>
   let p0:=fun hu=>k84 hu a0
   k382 p0
  have k384:c 55 = 2 → False :=fun a0=>
   let p0:=fun hu=>k117 hu a0
   k382 p0
  have k385:c 28 = 2 → False :=fun a0=>
   let p0:=fun hu=>k118 hu a0
   k382 p0
  have k386:c 43 = 2 → False :=fun a0=>
   let p0:=fun hu=>k266 hu a0
   k382 p0
  have k387:c 48 = 2 → False :=fun a0=>
   let p0:=fun hu=>k297 hu a0
   k382 p0
  have k388:c 17 = 1 → c 32 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k183 a0 hu
   let p1:=fun hu=>k108 a0 hu
   let p2:=fun hu=>k383 hu
   let p3:=nn (fun hu=>k26 hu p1 p2)
   let p4:=fun hu=>k141 p3 hu
   let p5:=fun hu=>k334 hu
   let p6:=nn (fun hu=>k70 p4 p5 hu)
   let p7:=fun hu=>k293 hu p6
   let p8:=nn (fun hu=>k62 hu p0 p7)
   let p9:=fun hu=>k276 hu p8
   let p10:=fun hu=>k342 hu
   let p11:=fun hu=>k150 hu p6
   let p12:=nn (fun hu=>k32 p10 hu p11)
   let p13:=fun hu=>k130 p12 hu
   k40 p9 p13 a1
  have k389:c 17 ≠ 1 → c 41 = 1 → c 29 ≠ 2 → c 38 ≠ 2 → c 11 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k357 hu a2 a0
   let p1:=fun hu=>k351 hu a4 p0
   let p2:=fun hu=>k386 hu
   let p3:=nn (fun hu=>k57 a5 hu p2)
   let p4:=fun hu=>k157 hu p3
   let p5:=nn (fun hu=>k360 hu a1 a3 p1 p0 p4 a0 a5)
   let p6:=fun hu=>k277 p5 hu
   let p7:=fun hu=>k361 hu p1 p0 a0
   let p8:=nn (fun hu=>k62 hu p6 p7)
   let p9:=fun hu=>k292 p8 hu
   let p10:=fun hu=>k334 hu
   let p11:=fun hu=>k342 hu
   let p12:=fun hu=>k130 hu p5
   let p13:=nn (fun hu=>k32 p11 p12 hu)
   let p14:=fun hu=>k150 p13 hu
   k70 p9 p10 p14
  have k390:c 32 = 2 → c 38 ≠ 2 → c 15 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k112 hu a0
   let p1:=nn (fun hu=>k19 hu a2 p0)
   let p2:=fun hu=>k41 hu a0
   let p3:=fun hu=>k344 hu p0 p2
   let p4:=nn (fun hu=>k50 hu p3 a1)
   k173 p1 p4
  have k391:c 29 ≠ 2 → c 30 = 2 → c 38 ≠ 2 → c 15 ≠ 1 → c 11 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k342 hu
   let p1:=fun hu=>k390 hu a2 a3
   let p2:=fun hu=>k388 hu p1
   let p3:=fun hu=>k357 hu a0 p2
   let p4:=fun hu=>k351 hu a4 p3
   let p5:=fun hu=>k389 p2 hu a0 a2 a4 a5
   let p6:=fun hu=>k181 a1 hu
   let p7:=nn (fun hu=>k53 hu p5 p6)
   let p8:=fun hu=>k165 hu p7
   let p9:=nn (fun hu=>k19 p8 a3 hu)
   let p10:=fun hu=>k76 p9 hu
   let p11:=nn (fun hu=>k68 p4 hu p10)
   let p12:=fun hu=>k289 hu a1
   let p13:=fun hu=>k212 a1 hu
   let p14:=nn (fun hu=>k57 a5 hu p13)
   let p15:=fun hu=>k157 hu p14
   let p16:=fun hu=>k361 hu p4 p3 p2
   let p17:=nn (fun hu=>k354 p11 p5 p12 hu p15 p16 a5)
   let p18:=fun hu=>k130 hu p17
   let p19:=nn (fun hu=>k32 p0 p18 hu)
   let p20:=fun hu=>k315 hu p11
   let p21:=nn (fun hu=>k62 hu p20 p16)
   let p22:=fun hu=>k292 p21 hu
   let p23:=fun hu=>k334 hu
   let p24:=nn (fun hu=>k70 p22 p23 hu)
   k150 p19 p24
  have k392:c 30 = 2 → c 38 ≠ 2 → c 15 ≠ 1 → c 11 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k212 a0 hu
   let p1:=nn (fun hu=>k57 a4 hu p0)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k391 hu a0 a1 a2 a3 a4)
   let p4:=fun hu=>k201 hu p3
   let p5:=nn (fun hu=>k3 hu p2 p4)
   let p6:=fun hu=>k327 p5 hu
   let p7:=fun hu=>k335 hu
   let p8:=fun hu=>k99 p3 hu
   let p9:=nn (fun hu=>k61 p7 hu p8)
   let p10:=fun hu=>k285 hu p9
   let p11:=fun hu=>k289 hu a0
   k8 p6 p10 p11
  have k393:c 38 ≠ 2 → c 15 ≠ 1 → c 11 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k392 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k373 p0 hu a0 a2 a1 a3)
   let p2:=fun hu=>k308 p1 hu
   let p3:=nn (fun hu=>k50 p2 hu a0)
   let p4:=fun hu=>k386 hu
   let p5:=nn (fun hu=>k57 a3 hu p4)
   let p6:=fun hu=>k312 hu p5
   let p7:=fun hu=>k349 hu p6 p0 a3
   let p8:=fun hu=>k390 hu a0 a1
   let p9:=fun hu=>k388 hu p8
   let p10:=fun hu=>k335 hu
   let p11:=nn (fun hu=>k372 p1 a0 hu)
   let p12:=fun hu=>k285 p11 hu
   let p13:=nn (fun hu=>k61 p10 p12 hu)
   let p14:=fun hu=>k99 hu p13
   let p15:=fun hu=>k389 p9 hu p14 a0 a2 a3
   let p16:=nn (fun hu=>k53 p7 p15 hu)
   let p17:=fun hu=>k167 hu p16
   let p18:=nn (fun hu=>k344 p3 p17 hu)
   let p19:=fun hu=>k277 p18 hu
   let p20:=fun hu=>k357 hu p14 p9
   let p21:=fun hu=>k351 hu a2 p20
   let p22:=fun hu=>k361 hu p21 p20 p9
   let p23:=nn (fun hu=>k62 hu p19 p22)
   let p24:=fun hu=>k292 p23 hu
   let p25:=fun hu=>k334 hu
   let p26:=fun hu=>k342 hu
   let p27:=fun hu=>k130 hu p18
   let p28:=nn (fun hu=>k32 p26 p27 hu)
   let p29:=fun hu=>k150 p28 hu
   k70 p24 p25 p29
  have k394:c 15 ≠ 1 → c 11 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k386 hu
   let p2:=nn (fun hu=>k57 a2 hu p1)
   let p3:=fun hu=>k211 hu p2
   let p4:=nn (fun hu=>k393 hu a0 a1 a2)
   let p5:=fun hu=>k310 hu p4
   let p6:=nn (fun hu=>k38 hu p3 p5)
   let p7:=fun hu=>k287 hu p6
   let p8:=fun hu=>k340 hu
   let p9:=fun hu=>k241 hu p4
   let p10:=nn (fun hu=>k39 p8 hu p9)
   let p11:=fun hu=>k318 hu p10
   let p12:=nn (fun hu=>k8 p7 p11 hu)
   let p13:=fun hu=>k286 p12 hu
   let p14:=nn (fun hu=>k61 p0 hu p13)
   let p15:=nn (fun hu=>k371 p4 a0 hu)
   let p16:=fun hu=>k41 hu p15
   let p17:=fun hu=>k157 hu p2
   let p18:=fun hu=>k278 p15 hu
   let p19:=nn (fun hu=>k353 p14 p16 p17 hu p18 a2)
   let p20:=fun hu=>k329 hu p12
   let p21:=nn (fun hu=>k3 hu p17 p20)
   let p22:=fun hu=>k294 p21 hu
   let p23:=fun hu=>k383 hu
   let p24:=nn (fun hu=>k26 p22 hu p23)
   k108 p19 p24
  have k395:c 30 ≠ 2 → c 11 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k366 hu a0 a1 a2
   let p1:=nn (fun hu=>k394 hu a1 a2)
   let p2:=fun hu=>k166 p1 hu
   let p3:=nn (fun hu=>k53 p0 p2 hu)
   let p4:=fun hu=>k215 hu p3
   let p5:=nn (fun hu=>k13 hu a1 p4)
   let p6:=fun hu=>k122 p5 hu
   let p7:=fun hu=>k75 p1 hu
   let p8:=nn (fun hu=>k68 p6 p7 hu)
   let p9:=fun hu=>k111 p1 hu
   let p10:=fun hu=>k386 hu
   let p11:=nn (fun hu=>k57 a2 hu p10)
   let p12:=fun hu=>k157 hu p11
   let p13:=nn (fun hu=>k348 p8 p9 p12 hu a2)
   let p14:=fun hu=>k211 hu p11
   let p15:=nn (fun hu=>k38 hu p14 a0)
   let p16:=nn (fun hu=>k356 p15 p2 hu p9)
   let p17:=fun hu=>k329 hu p16
   let p18:=nn (fun hu=>k3 hu p12 p17)
   let p19:=fun hu=>k294 p18 hu
   let p20:=fun hu=>k383 hu
   let p21:=nn (fun hu=>k26 p19 hu p20)
   k108 p13 p21
  have k396:c 17 = 1 → c 47 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k388 a0 hu)
   let p1:=fun hu=>k183 a0 hu
   let p2:=nn (fun hu=>k62 a1 p1 hu)
   k278 p0 p2
  have k397:c 11 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k386 hu
   let p1:=nn (fun hu=>k57 a1 hu p0)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k394 hu a0 a1)
   let p4:=fun hu=>k75 p3 hu
   let p5:=nn (fun hu=>k395 hu a0 a1)
   let p6:=fun hu=>k289 hu p5
   let p7:=fun hu=>k174 p3 hu
   let p8:=fun hu=>k347 p6 p7 hu p2 a1
   let p9:=nn (fun hu=>k68 hu p4 p8)
   let p10:=nn (fun hu=>k351 p9 a0 hu)
   let p11:=fun hu=>k314 hu p9
   let p12:=fun hu=>k396 hu p11
   let p13:=nn (fun hu=>k357 p10 hu p12)
   let p14:=fun hu=>k201 hu p13
   let p15:=nn (fun hu=>k3 hu p2 p14)
   let p16:=fun hu=>k327 p15 hu
   let p17:=fun hu=>k335 hu
   let p18:=fun hu=>k99 p13 hu
   let p19:=nn (fun hu=>k61 p17 hu p18)
   let p20:=fun hu=>k285 hu p19
   k8 p16 p20 p6
  have k398:c 51 = 0 → c 43 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k386 hu
   let p1:=nn (fun hu=>k57 a1 hu p0)
   let p2:=fun hu=>k157 hu p1
   let p3:=fun hu=>k211 hu p1
   let p4:=fun hu=>k312 hu p1
   let p5:=fun hu=>k339 hu
   let p6:=nn (fun hu=>k397 hu a1)
   let p7:=fun hu=>k224 p6 hu
   let p8:=nn (fun hu=>k28 p5 p7 hu)
   let p9:=fun hu=>k147 hu p8
   let p10:=nn (fun hu=>k5 hu p4 p9)
   let p11:=fun hu=>k228 p10 hu
   let p12:=fun hu=>k214 p6 hu
   let p13:=nn (fun hu=>k53 p11 p12 hu)
   let p14:=fun hu=>k181 hu p13
   let p15:=nn (fun hu=>k38 hu p3 p14)
   let p16:=fun hu=>k74 hu a0
   let p17:=fun hu=>k167 hu p13
   let p18:=nn (fun hu=>k19 p16 hu p17)
   let p19:=fun hu=>k111 p18 hu
   let p20:=nn (fun hu=>k356 p15 p12 hu p19)
   let p21:=fun hu=>k329 hu p20
   let p22:=nn (fun hu=>k3 hu p2 p21)
   let p23:=fun hu=>k199 p22 hu
   let p24:=fun hu=>k335 hu
   let p25:=fun hu=>k286 p20 hu
   let p26:=nn (fun hu=>k61 p24 hu p25)
   let p27:=fun hu=>k98 hu p26
   let p28:=fun hu=>k343 hu
   let p29:=fun hu=>k185 hu a0
   let p30:=fun hu=>k341 hu
   let p31:=fun hu=>k226 p6 hu
   let p32:=nn (fun hu=>k47 p30 p31 hu)
   let p33:=fun hu=>k324 hu p32
   let p34:=nn (fun hu=>k10 p29 hu p33)
   let p35:=fun hu=>k208 p34 hu
   let p36:=nn (fun hu=>k25 p28 p35 hu)
   let p37:=fun hu=>k149 p36 hu
   k36 p23 p27 p37
  have k399:c 17 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k398 hu a1
   let p1:=nn (fun hu=>k397 hu a1)
   let p2:=fun hu=>k123 p1 hu
   let p3:=nn (fun hu=>k68 p0 p2 hu)
   let p4:=fun hu=>k386 hu
   let p5:=nn (fun hu=>k57 a1 hu p4)
   let p6:=fun hu=>k157 hu p5
   let p7:=nn (fun hu=>k348 p3 hu p6 a0 a1)
   let p8:=fun hu=>k277 p7 hu
   let p9:=fun hu=>k316 hu p3
   let p10:=nn (fun hu=>k62 hu p8 p9)
   let p11:=fun hu=>k292 p10 hu
   let p12:=fun hu=>k334 hu
   let p13:=fun hu=>k342 hu
   let p14:=fun hu=>k130 hu p7
   let p15:=nn (fun hu=>k32 p13 p14 hu)
   let p16:=fun hu=>k150 p15 hu
   k70 p11 p12 p16
  have k400:c 43 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k399 hu a0)
   let p1:=fun hu=>k108 p0 hu
   let p2:=fun hu=>k383 hu
   let p3:=nn (fun hu=>k26 hu p1 p2)
   let p4:=fun hu=>k294 hu p3
   let p5:=fun hu=>k386 hu
   let p6:=nn (fun hu=>k57 a0 hu p5)
   let p7:=fun hu=>k157 hu p6
   let p8:=nn (fun hu=>k3 p4 p7 hu)
   let p9:=fun hu=>k398 hu a0
   let p10:=nn (fun hu=>k397 hu a0)
   let p11:=fun hu=>k123 p10 hu
   let p12:=nn (fun hu=>k68 p9 p11 hu)
   let p13:=fun hu=>k76 hu p12
   let p14:=nn (fun hu=>k388 p0 hu)
   let p15:=fun hu=>k41 hu p14
   let p16:=fun hu=>k344 hu p13 p15
   let p17:=nn (fun hu=>k347 hu p16 p12 p7 a0)
   k329 p8 p17
  have k401:c 1 = 0 → False :=fun a0=>
   let p0:=fun hu=>k156 a0 hu
   k400 p0
  have k402:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k210 a0 hu
   k400 p0
  have k403:c 3 = 0 → False :=fun a0=>
   let p0:=fun hu=>k311 a0 hu
   k400 p0
  have k404:c 14 = 2 → c 7 ≠ 0 → c 16 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k190 hu a0
   let p1:=nn (fun hu=>k6 hu a3 p0)
   let p2:=fun hu=>k202 p1 hu
   let p3:=fun hu=>k322 hu a0
   let p4:=nn (fun hu=>k9 a1 hu p3)
   let p5:=fun hu=>k105 p4 hu
   k20 p2 p5 a2
  have k405:c 40 = 2 → c 42 = 1 → c 5 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 hu a1
   let p1:=fun hu=>k232 hu a0
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k101 hu p2
   let p4:=fun hu=>k115 hu a0
   let p5:=fun hu=>k404 hu p3 p4 a2
   let p6:=nn (fun hu=>k16 a3 hu p5)
   let p7:=fun hu=>k88 p6 hu
   let p8:=fun hu=>k385 hu
   let p9:=nn (fun hu=>k35 hu p7 p8)
   let p10:=fun hu=>k135 hu p9
   let p11:=fun hu=>k78 hu a1
   let p12:=fun hu=>k321 hu p6
   let p13:=nn (fun hu=>k9 p3 p12 hu)
   let p14:=fun hu=>k207 hu p13
   k4 p10 p11 p14
  have k406:c 16 = 1 → c 40 ≠ 2 → c 34 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k114 a0 hu
   let p1:=nn (fun hu=>k52 hu p0 a1)
   let p2:=fun hu=>k248 hu p1
   let p3:=fun hu=>k139 hu a0
   let p4:=nn (fun hu=>k11 a3 p3 hu)
   let p5:=fun hu=>k193 p4 hu
   k45 p2 a2 p5
  have k407:c 16 ≠ 2 → c 16 ≠ 1 → c 2 ≠ 1 → c 5 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k20 hu a1 a0)
   let p1:=fun hu=>k104 hu p0
   let p2:=fun hu=>k404 hu p1 a0 a3
   let p3:=nn (fun hu=>k16 a4 hu p2)
   let p4:=fun hu=>k88 p3 hu
   let p5:=fun hu=>k385 hu
   let p6:=nn (fun hu=>k35 hu p4 p5)
   let p7:=fun hu=>k135 hu p6
   let p8:=fun hu=>k321 hu p3
   let p9:=nn (fun hu=>k9 p1 p8 hu)
   let p10:=fun hu=>k207 hu p9
   k4 p7 a2 p10
  have k408:c 16 = 2 → c 33 ≠ 2 → c 5 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k204 hu a0
   let p1:=nn (fun hu=>k6 hu a2 p0)
   let p2:=fun hu=>k270 p1 hu
   let p3:=fun hu=>k140 hu a0
   let p4:=nn (fun hu=>k11 a3 hu p3)
   let p5:=fun hu=>k222 p4 hu
   k42 p2 p5 a1
  have k409:c 16 ≠ 1 → c 16 ≠ 2 → c 5 ≠ 1 → c 14 ≠ 0 → c 34 ≠ 1 → c 10 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k20 hu a0 a1)
   let p1:=fun hu=>k113 p0 hu
   let p2:=nn (fun hu=>k407 a1 a0 hu a2 a3)
   let p3:=fun hu=>k78 p2 hu
   let p4:=nn (fun hu=>k54 hu p3 a6)
   let p5:=fun hu=>k119 hu p4
   let p6:=fun hu=>k104 hu p0
   let p7:=fun hu=>k206 p2 hu
   let p8:=nn (fun hu=>k9 p6 p7 hu)
   let p9:=fun hu=>k103 p8 hu
   let p10:=nn (fun hu=>k14 p5 hu p9)
   let p11:=fun hu=>k231 p10 hu
   let p12:=nn (fun hu=>k52 p1 p11 hu)
   let p13:=fun hu=>k250 hu p12
   let p14:=nn (fun hu=>k45 hu a4 p13)
   let p15:=fun hu=>k170 hu p14
   let p16:=fun hu=>k216 hu p4
   let p17:=fun hu=>k82 hu p12
   let p18:=nn (fun hu=>k2 p16 hu p17)
   let p19:=fun hu=>k253 p18 hu
   k12 p15 p19 a5
  have k410:c 40 = 2 → c 5 ≠ 1 → c 14 ≠ 0 → c 34 ≠ 1 → c 10 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k405 a0 hu a1 a2
   let p1:=nn (fun hu=>k54 hu p0 a5)
   let p2:=fun hu=>k216 hu p1
   let p3:=fun hu=>k82 hu a0
   let p4:=nn (fun hu=>k2 p2 hu p3)
   let p5:=fun hu=>k250 hu a0
   let p6:=nn (fun hu=>k45 hu a3 p5)
   let p7:=fun hu=>k170 hu p6
   let p8:=nn (fun hu=>k12 p7 hu a4)
   k253 p4 p8
  have k411:c 50 = 2 → c 54 = 2 → c 55 = 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k154 hu a2
   let p1:=fun hu=>k239 hu a0
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=fun hu=>k198 p2 hu
   let p4:=nn (fun hu=>k49 hu p3 a3)
   let p5:=fun hu=>k290 p4 hu
   let p6:=fun hu=>k164 hu a0
   let p7:=nn (fun hu=>k64 p5 hu p6)
   let p8:=fun hu=>k128 hu p7
   let p9:=fun hu=>k96 hu p7
   let p10:=fun hu=>k260 hu p4
   let p11:=fun hu=>k274 p2 hu
   let p12:=fun hu=>k247 hu a0
   let p13:=fun hu=>k307 hu a1
   let p14:=fun hu=>k410 hu p9 p10 p11 p12 p13
   let p15:=fun hu=>k194 hu a2
   let p16:=fun hu=>k406 hu p14 p11 p15
   let p17:=nn (fun hu=>k409 p16 hu p9 p10 p11 p12 p13)
   let p18:=nn (fun hu=>k408 p17 hu p9 p15)
   let p19:=fun hu=>k133 hu p18
   let p20:=nn (fun hu=>k33 hu p8 p19)
   let p21:=fun hu=>k331 p20 hu
   let p22:=fun hu=>k255 hu a2
   let p23:=fun hu=>k178 p18 hu
   let p24:=nn (fun hu=>k59 p22 hu p23)
   let p25:=fun hu=>k152 hu p24
   let p26:=fun hu=>k264 hu a1
   k58 p21 p25 p26
  have k412:c 33 = 2 → c 26 ≠ 1 → c 44 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k133 hu a0
   let p1:=nn (fun hu=>k33 hu a1 p0)
   let p2:=fun hu=>k331 p1 hu
   let p3:=fun hu=>k178 a0 hu
   let p4:=nn (fun hu=>k59 a3 hu p3)
   let p5:=fun hu=>k152 hu p4
   k58 p2 p5 a2
  have k413:c 49 = 1 → c 16 ≠ 1 → c 5 ≠ 1 → c 14 ≠ 0 → c 50 ≠ 2 → c 42 ≠ 2 → c 24 ≠ 2 → c 44 ≠ 2 → c 55 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=nn (fun hu=>k66 hu p0 a4)
   let p2:=fun hu=>k245 hu p1
   let p3:=fun hu=>k128 hu a0
   let p4:=fun hu=>k255 hu a8
   let p5:=fun hu=>k412 hu p3 a7 p4
   let p6:=fun hu=>k194 hu a8
   let p7:=fun hu=>k408 hu p5 a2 p6
   let p8:=nn (fun hu=>k407 p7 a1 hu a2 a3)
   let p9:=fun hu=>k78 p8 hu
   let p10:=nn (fun hu=>k54 hu p9 a5)
   let p11:=fun hu=>k302 hu p10
   let p12:=fun hu=>k92 hu p1
   let p13:=nn (fun hu=>k30 p12 hu a6)
   let p14:=fun hu=>k90 hu p13
   let p15:=nn (fun hu=>k27 p11 p14 hu)
   let p16:=fun hu=>k161 hu p15
   let p17:=nn (fun hu=>k12 p2 hu p16)
   let p18:=nn (fun hu=>k409 a1 p7 a2 a3 hu p16 a5)
   k171 p17 p18
  have k414:c 16 ≠ 2 → c 49 ≠ 1 → c 16 ≠ 1 → c 5 ≠ 1 → c 14 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k20 hu a2 a0)
   let p1:=fun hu=>k104 hu p0
   let p2:=fun hu=>k404 hu p1 a0 a3
   let p3:=nn (fun hu=>k16 a4 hu p2)
   let p4:=fun hu=>k261 p3 hu
   let p5:=nn (fun hu=>k49 hu p4 a5)
   let p6:=fun hu=>k202 hu p0
   let p7:=nn (fun hu=>k6 p6 a3 hu)
   let p8:=fun hu=>k97 p7 hu
   let p9:=nn (fun hu=>k64 hu a1 p8)
   k290 p5 p9
  have k415:c 16 = 2 → c 5 ≠ 1 → c 50 ≠ 2 → c 42 ≠ 2 → c 24 ≠ 2 → c 44 ≠ 2 → c 55 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k194 hu a6
   let p1:=fun hu=>k140 hu a0
   let p2:=nn (fun hu=>k11 p0 hu p1)
   let p3:=fun hu=>k192 p2 hu
   let p4:=fun hu=>k154 hu a6
   let p5:=nn (fun hu=>k408 a0 hu a1 p0)
   let p6:=fun hu=>k255 hu a6
   let p7:=nn (fun hu=>k412 p5 hu a5 p6)
   let p8:=fun hu=>k299 hu p7
   let p9:=nn (fun hu=>k30 hu p8 a4)
   let p10:=fun hu=>k92 p9 hu
   let p11:=nn (fun hu=>k66 p10 hu a2)
   let p12:=fun hu=>k238 hu p11
   let p13:=nn (fun hu=>k29 p4 p12 hu)
   let p14:=fun hu=>k275 p13 hu
   let p15:=nn (fun hu=>k45 hu p3 p14)
   let p16:=fun hu=>k248 p15 hu
   let p17:=fun hu=>k115 a0 hu
   let p18:=nn (fun hu=>k52 p16 hu p17)
   let p19:=fun hu=>k81 hu p18
   let p20:=fun hu=>k170 hu p15
   let p21:=fun hu=>k246 hu p11
   let p22:=nn (fun hu=>k12 p20 p21 hu)
   let p23:=fun hu=>k254 hu p22
   let p24:=nn (fun hu=>k2 hu p19 p23)
   let p25:=fun hu=>k216 p24 hu
   let p26:=fun hu=>k89 hu p9
   let p27:=fun hu=>k161 p22 hu
   let p28:=nn (fun hu=>k27 p26 hu p27)
   let p29:=fun hu=>k303 p28 hu
   k54 p25 p29 a3
  have k416:c 5 = 2 → c 49 ≠ 1 → c 14 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k97 a0 hu
   let p1:=nn (fun hu=>k64 hu a1 p0)
   let p2:=fun hu=>k290 hu p1
   let p3:=fun hu=>k190 a0 hu
   let p4:=nn (fun hu=>k16 a2 hu p3)
   let p5:=fun hu=>k261 p4 hu
   k49 p2 p5 a3
  have k417:c 34 ≠ 1 → c 20 ≠ 1 → c 16 = 1 → c 5 ≠ 1 → c 14 ≠ 0 → c 42 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k406 a2 hu a0 a6)
   let p1:=nn (fun hu=>k410 p0 a3 a4 a0 hu a5)
   let p2:=fun hu=>k161 p1 hu
   let p3:=nn (fun hu=>k27 hu a1 p2)
   let p4:=fun hu=>k405 p0 hu a3 a4
   let p5:=nn (fun hu=>k54 hu p4 a5)
   k302 p3 p5
  have k418:c 49 ≠ 1 → c 16 ≠ 2 → c 5 ≠ 1 → c 14 ≠ 0 → c 50 ≠ 2 → c 42 ≠ 2 → c 24 ≠ 2 → c 9 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k416 hu a0 a3 a8
   let p1:=nn (fun hu=>k6 hu a2 p0)
   let p2:=fun hu=>k270 p1 hu
   let p3:=nn (fun hu=>k414 a1 a0 hu a2 a3 a8)
   let p4:=fun hu=>k139 hu p3
   let p5:=nn (fun hu=>k11 a7 p4 hu)
   let p6:=fun hu=>k223 p5 hu
   let p7:=nn (fun hu=>k42 p2 hu p6)
   let p8:=fun hu=>k132 hu p7
   let p9:=fun hu=>k95 p1 hu
   let p10:=nn (fun hu=>k64 p9 a0 hu)
   let p11:=fun hu=>k129 hu p10
   let p12:=nn (fun hu=>k33 hu p8 p11)
   let p13:=fun hu=>k298 hu p12
   let p14:=nn (fun hu=>k30 p13 hu a6)
   let p15:=fun hu=>k90 hu p14
   let p16:=fun hu=>k93 p14 hu
   let p17:=nn (fun hu=>k66 hu p16 a4)
   let p18:=fun hu=>k245 hu p17
   let p19:=nn (fun hu=>k417 hu p15 p3 a2 a3 a5 a7)
   let p20:=fun hu=>k171 hu p19
   let p21:=nn (fun hu=>k12 p18 p20 hu)
   let p22:=fun hu=>k161 p21 hu
   let p23:=nn (fun hu=>k27 hu p15 p22)
   let p24:=fun hu=>k302 p23 hu
   let p25:=nn (fun hu=>k54 p24 hu a5)
   let p26:=fun hu=>k217 hu p25
   let p27:=fun hu=>k254 hu p21
   let p28:=nn (fun hu=>k2 hu p26 p27)
   let p29:=fun hu=>k114 p3 hu
   let p30:=fun hu=>k405 hu p25 a2 a3
   let p31:=nn (fun hu=>k52 hu p29 p30)
   k80 p28 p31
  have k419:c 5 ≠ 1 → c 14 ≠ 0 → c 54 = 2 → c 55 = 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k411 hu a2 a3 a4
   let p1:=fun hu=>k307 hu a2
   let p2:=fun hu=>k281 hu a2
   let p3:=fun hu=>k264 hu a2
   let p4:=fun hu=>k415 hu a0 p0 p1 p2 p3 a3
   let p5:=fun hu=>k194 hu a3
   let p6:=nn (fun hu=>k418 hu p4 a0 a1 p0 p1 p2 p5 a4)
   let p7:=fun hu=>k163 p6 hu
   let p8:=nn (fun hu=>k66 hu p7 p0)
   let p9:=fun hu=>k92 hu p8
   let p10:=nn (fun hu=>k30 p9 hu p2)
   let p11:=fun hu=>k90 hu p10
   let p12:=fun hu=>k245 hu p8
   let p13:=nn (fun hu=>k413 p6 hu a0 a1 p0 p1 p2 p3 a3)
   let p14:=nn (fun hu=>k417 hu p11 p13 a0 a1 p1 p5)
   let p15:=fun hu=>k171 hu p14
   let p16:=nn (fun hu=>k12 p12 p15 hu)
   let p17:=fun hu=>k161 p16 hu
   let p18:=nn (fun hu=>k27 hu p11 p17)
   let p19:=fun hu=>k302 p18 hu
   let p20:=nn (fun hu=>k54 p19 hu p1)
   let p21:=fun hu=>k217 hu p20
   let p22:=fun hu=>k254 hu p16
   let p23:=nn (fun hu=>k2 hu p21 p22)
   let p24:=fun hu=>k114 p13 hu
   let p25:=fun hu=>k405 hu p20 a0 a1
   let p26:=nn (fun hu=>k52 hu p24 p25)
   k80 p23 p26
  have k420:c 34 = 1 → c 12 ≠ 1 → c 40 ≠ 0 → c 5 = 1 → c 50 ≠ 2 → c 42 ≠ 2 → c 24 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k249 a0 hu
   let p1:=nn (fun hu=>k52 a2 p0 hu)
   let p2:=fun hu=>k232 hu p1
   let p3:=nn (fun hu=>k14 hu a1 p2)
   let p4:=fun hu=>k119 p3 hu
   let p5:=nn (fun hu=>k54 p4 hu a5)
   let p6:=fun hu=>k303 hu p5
   let p7:=fun hu=>k217 hu p5
   let p8:=fun hu=>k82 hu p1
   let p9:=nn (fun hu=>k2 hu p7 p8)
   let p10:=fun hu=>k252 p9 hu
   let p11:=fun hu=>k171 hu a0
   let p12:=nn (fun hu=>k12 p10 p11 hu)
   let p13:=fun hu=>k161 p12 hu
   let p14:=nn (fun hu=>k27 hu p6 p13)
   let p15:=fun hu=>k89 p14 hu
   let p16:=nn (fun hu=>k30 p15 hu a6)
   let p17:=fun hu=>k93 p16 hu
   let p18:=nn (fun hu=>k66 hu p17 a4)
   let p19:=fun hu=>k162 hu p18
   let p20:=fun hu=>k96 a3 hu
   let p21:=fun hu=>k271 a3 hu
   let p22:=fun hu=>k192 hu a0
   let p23:=nn (fun hu=>k11 a7 p22 hu)
   let p24:=fun hu=>k223 p23 hu
   let p25:=nn (fun hu=>k42 hu p21 p24)
   let p26:=fun hu=>k131 hu p25
   let p27:=fun hu=>k299 p16 hu
   let p28:=nn (fun hu=>k33 p26 p27 hu)
   let p29:=fun hu=>k129 p28 hu
   k64 p19 p20 p29
  have k421:c 24 = 1 → c 5 = 1 → c 50 ≠ 2 → c 44 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k271 a1 hu
   let p1:=fun hu=>k299 a0 hu
   let p2:=fun hu=>k412 hu p1 a3 a4
   let p3:=nn (fun hu=>k42 hu p0 p2)
   let p4:=fun hu=>k131 hu p3
   let p5:=nn (fun hu=>k33 p4 p1 hu)
   let p6:=fun hu=>k93 a0 hu
   let p7:=nn (fun hu=>k66 hu p6 a2)
   let p8:=fun hu=>k162 hu p7
   let p9:=fun hu=>k96 a1 hu
   let p10:=nn (fun hu=>k64 p8 p9 hu)
   k129 p5 p10
  have k422:c 10 = 2 → c 12 ≠ 1 → c 40 ≠ 0 → c 20 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k161 a0 hu
   let p1:=nn (fun hu=>k27 a3 hu p0)
   let p2:=fun hu=>k303 p1 hu
   let p3:=nn (fun hu=>k54 hu p2 a4)
   let p4:=fun hu=>k216 hu p3
   let p5:=fun hu=>k254 hu a0
   let p6:=nn (fun hu=>k2 p4 hu p5)
   let p7:=fun hu=>k81 p6 hu
   let p8:=fun hu=>k119 hu p3
   let p9:=nn (fun hu=>k14 p8 a1 hu)
   let p10:=fun hu=>k232 p9 hu
   k52 a2 p7 p10
  have k423:c 16 = 0 → c 34 ≠ 2 → c 10 ≠ 1 → c 20 ≠ 0 → c 7 ≠ 2 → c 5 = 1 → c 50 ≠ 2 → c 42 ≠ 2 → c 24 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k104 hu a0
   let p1:=nn (fun hu=>k9 p0 hu a4)
   let p2:=fun hu=>k102 p1 hu
   let p3:=fun hu=>k113 a0 hu
   let p4:=fun hu=>k422 hu p2 p3 a3 a7
   let p5:=nn (fun hu=>k12 hu a2 p4)
   let p6:=fun hu=>k420 hu p2 p3 a5 a6 a7 a8 a9
   let p7:=nn (fun hu=>k45 hu p6 a1)
   k170 p5 p7
  have k424:c 14 ≠ 0 → c 54 = 2 → c 55 = 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k194 hu a2
   let p1:=fun hu=>k154 hu a2
   let p2:=nn (fun hu=>k419 hu a0 a1 a2 a3)
   let p3:=fun hu=>k411 hu a1 a2 a3
   let p4:=fun hu=>k264 hu a1
   let p5:=fun hu=>k255 hu a2
   let p6:=fun hu=>k421 hu p2 p3 p4 p5
   let p7:=fun hu=>k281 hu a1
   let p8:=nn (fun hu=>k30 hu p6 p7)
   let p9:=fun hu=>k92 p8 hu
   let p10:=nn (fun hu=>k66 p9 hu p3)
   let p11:=fun hu=>k238 hu p10
   let p12:=nn (fun hu=>k29 p1 p11 hu)
   let p13:=fun hu=>k275 p12 hu
   let p14:=fun hu=>k246 hu p10
   let p15:=fun hu=>k89 hu p8
   let p16:=fun hu=>k189 p2 hu
   let p17:=nn (fun hu=>k16 a0 p16 hu)
   let p18:=fun hu=>k322 hu p17
   let p19:=fun hu=>k307 hu a1
   let p20:=fun hu=>k423 hu p13 p14 p15 p18 p2 p3 p19 p7 p0
   let p21:=fun hu=>k203 p2 hu
   let p22:=nn (fun hu=>k20 p20 p21 hu)
   let p23:=fun hu=>k140 hu p22
   let p24:=nn (fun hu=>k11 p0 hu p23)
   let p25:=fun hu=>k192 p24 hu
   let p26:=nn (fun hu=>k45 hu p25 p13)
   let p27:=fun hu=>k170 hu p26
   let p28:=nn (fun hu=>k12 p27 p14 hu)
   let p29:=fun hu=>k248 p26 hu
   let p30:=fun hu=>k115 p22 hu
   let p31:=nn (fun hu=>k52 p29 hu p30)
   let p32:=fun hu=>k231 hu p31
   k422 p28 p32 p29 p15 p19
  have k425:c 10 = 2 → c 20 ≠ 0 → c 34 ≠ 2 → c 2 ≠ 1 → c 7 ≠ 0 → c 42 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k161 a0 hu
   let p1:=nn (fun hu=>k27 a1 hu p0)
   let p2:=fun hu=>k303 p1 hu
   let p3:=nn (fun hu=>k54 hu p2 a5)
   let p4:=fun hu=>k77 hu p3
   let p5:=nn (fun hu=>k4 p4 a3 hu)
   let p6:=fun hu=>k207 p5 hu
   let p7:=nn (fun hu=>k9 a4 hu p6)
   let p8:=fun hu=>k102 p7 hu
   let p9:=nn (fun hu=>k422 a0 p8 hu a1 a5)
   let p10:=fun hu=>k248 hu p9
   let p11:=nn (fun hu=>k45 p10 hu a2)
   let p12:=fun hu=>k192 hu p11
   let p13:=fun hu=>k113 hu p9
   let p14:=fun hu=>k105 p7 hu
   let p15:=nn (fun hu=>k20 p13 p14 hu)
   let p16:=fun hu=>k140 hu p15
   k11 a6 p12 p16
  have k426:c 40 = 0 → c 16 ≠ 2 → c 2 ≠ 1 → c 7 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k113 hu a0
   let p1:=nn (fun hu=>k20 p0 hu a1)
   let p2:=fun hu=>k105 hu p1
   let p3:=nn (fun hu=>k9 a3 p2 hu)
   let p4:=fun hu=>k207 hu p3
   let p5:=nn (fun hu=>k4 hu a2 p4)
   let p6:=fun hu=>k77 p5 hu
   let p7:=fun hu=>k230 hu a0
   let p8:=fun hu=>k103 p3 hu
   let p9:=nn (fun hu=>k14 p7 hu p8)
   let p10:=fun hu=>k120 p9 hu
   k54 p6 p10 a4
  have k427:c 10 = 0 → c 34 ≠ 2 → c 2 ≠ 1 → c 7 ≠ 0 → c 42 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k252 hu a0
   let p1:=fun hu=>k170 a0 hu
   let p2:=nn (fun hu=>k45 p1 hu a1)
   let p3:=fun hu=>k192 hu p2
   let p4:=nn (fun hu=>k11 a5 p3 hu)
   let p5:=fun hu=>k140 p4 hu
   let p6:=fun hu=>k426 hu p5 a2 a3 a4
   let p7:=fun hu=>k249 p2 hu
   let p8:=nn (fun hu=>k52 p6 p7 hu)
   let p9:=fun hu=>k82 hu p8
   let p10:=nn (fun hu=>k2 p0 hu p9)
   let p11:=fun hu=>k217 p10 hu
   let p12:=nn (fun hu=>k54 hu p11 a4)
   let p13:=fun hu=>k119 hu p12
   let p14:=fun hu=>k232 hu p8
   let p15:=nn (fun hu=>k14 p13 hu p14)
   let p16:=fun hu=>k102 hu p15
   let p17:=fun hu=>k77 hu p12
   let p18:=nn (fun hu=>k4 p17 a2 hu)
   let p19:=fun hu=>k207 p18 hu
   k9 a3 p16 p19
  have k428:c 50 = 0 → c 49 ≠ 1 → c 5 ≠ 0 → c 50 ≠ 2 → c 24 ≠ 2 → c 44 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k92 hu a0
   let p1:=nn (fun hu=>k30 p0 hu a4)
   let p2:=fun hu=>k421 p1 hu a3 a5 a6
   let p3:=fun hu=>k162 hu a0
   let p4:=nn (fun hu=>k64 p3 a1 hu)
   let p5:=fun hu=>k97 hu p4
   k6 a2 p2 p5
  have k429:c 54 = 2 → c 55 = 0 → c 37 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 hu a1
   let p1:=nn (fun hu=>k424 hu a0 a1 a2)
   let p2:=fun hu=>k260 p1 hu
   let p3:=nn (fun hu=>k49 p2 hu a2)
   let p4:=fun hu=>k198 hu p3
   let p5:=nn (fun hu=>k29 p0 p4 hu)
   let p6:=fun hu=>k275 p5 hu
   let p7:=fun hu=>k87 p1 hu
   let p8:=fun hu=>k385 hu
   let p9:=nn (fun hu=>k35 p7 hu p8)
   let p10:=fun hu=>k136 hu p9
   let p11:=fun hu=>k320 hu p1
   let p12:=fun hu=>k307 hu a0
   let p13:=fun hu=>k194 hu a1
   let p14:=fun hu=>k427 hu p6 p10 p11 p12 p13
   let p15:=fun hu=>k291 p3 hu
   let p16:=fun hu=>k188 hu p1
   let p17:=fun hu=>k411 hu a0 a1 a2
   let p18:=fun hu=>k281 hu a0
   let p19:=fun hu=>k264 hu a0
   let p20:=fun hu=>k255 hu a1
   let p21:=fun hu=>k428 hu p15 p16 p17 p18 p19 p20
   let p22:=nn (fun hu=>k66 p21 hu p17)
   let p23:=fun hu=>k246 hu p22
   let p24:=nn (fun hu=>k12 p14 p23 hu)
   let p25:=fun hu=>k93 hu p22
   let p26:=nn (fun hu=>k30 hu p25 p18)
   let p27:=fun hu=>k89 hu p26
   k425 p24 p27 p6 p10 p11 p12 p13
  have k430:c 42 ≠ 2 → c 10 ≠ 1 → c 20 ≠ 0 → c 34 ≠ 2 → c 2 ≠ 1 → c 7 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k427 hu a3 a4 a5 a0 a6
   let p1:=fun hu=>k425 hu a2 a3 a4 a5 a0 a6
   k12 p0 a1 p1
  have k431:c 24 = 0 → c 34 ≠ 2 → c 50 ≠ 2 → c 2 ≠ 1 → c 52 ≠ 1 → c 7 ≠ 0 → c 54 ≠ 2 → c 45 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k92 a0 hu
   let p1:=nn (fun hu=>k66 p0 hu a2)
   let p2:=fun hu=>k246 hu p1
   let p3:=fun hu=>k89 hu a0
   let p4:=nn (fun hu=>k430 hu p2 p3 a1 a3 a5 a8)
   let p5:=fun hu=>k236 p4 hu
   let p6:=nn (fun hu=>k69 hu a4 p5)
   let p7:=fun hu=>k168 hu p6
   let p8:=fun hu=>k387 hu
   let p9:=nn (fun hu=>k63 p7 hu p8)
   let p10:=fun hu=>k244 hu p9
   let p11:=fun hu=>k269 hu p4
   let p12:=nn (fun hu=>k51 hu p10 p11)
   let p13:=fun hu=>k257 p12 hu
   let p14:=fun hu=>k279 a0 hu
   let p15:=nn (fun hu=>k71 p14 hu a6)
   let p16:=fun hu=>k263 hu p15
   let p17:=fun hu=>k86 hu p9
   let p18:=nn (fun hu=>k59 a7 p17 hu)
   let p19:=fun hu=>k153 hu p18
   k58 p13 p16 p19
  have k432:c 42 = 2 → c 26 ≠ 2 → c 49 ≠ 1 → c 52 ≠ 1 → c 5 ≠ 0 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=nn (fun hu=>k69 hu a3 p0)
   let p2:=fun hu=>k168 hu p1
   let p3:=fun hu=>k387 hu
   let p4:=nn (fun hu=>k63 p2 hu p3)
   let p5:=fun hu=>k244 hu p4
   let p6:=fun hu=>k269 hu a0
   let p7:=nn (fun hu=>k51 hu p5 p6)
   let p8:=fun hu=>k257 p7 hu
   let p9:=fun hu=>k86 hu p4
   let p10:=nn (fun hu=>k59 a5 p9 hu)
   let p11:=fun hu=>k153 hu p10
   let p12:=nn (fun hu=>k58 p8 hu p11)
   let p13:=fun hu=>k332 hu p12
   let p14:=nn (fun hu=>k33 hu p13 a1)
   let p15:=fun hu=>k131 p14 hu
   let p16:=fun hu=>k178 hu p10
   let p17:=nn (fun hu=>k42 p15 hu p16)
   let p18:=fun hu=>k271 hu p17
   let p19:=fun hu=>k127 p14 hu
   let p20:=nn (fun hu=>k64 p19 a2 hu)
   let p21:=fun hu=>k97 hu p20
   k6 a4 p18 p21
  have k433:c 44 ≠ 2 → c 44 ≠ 0 → c 26 ≠ 2 → c 49 ≠ 1 → c 5 ≠ 0 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k58 a1 hu a0)
   let p1:=fun hu=>k332 hu p0
   let p2:=nn (fun hu=>k33 hu p1 a2)
   let p3:=fun hu=>k131 p2 hu
   let p4:=fun hu=>k412 hu p1 a0 a5
   let p5:=nn (fun hu=>k42 p3 hu p4)
   let p6:=fun hu=>k271 hu p5
   let p7:=fun hu=>k127 p2 hu
   let p8:=nn (fun hu=>k64 p7 a3 hu)
   let p9:=fun hu=>k97 hu p8
   k6 a4 p6 p9
  have k434:c 50 = 1 → c 24 ≠ 0 → c 34 ≠ 2 → c 49 ≠ 1 → c 2 ≠ 1 → c 52 ≠ 1 → c 7 ≠ 0 → c 5 ≠ 0 → c 54 ≠ 2 → c 45 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k93 hu a0
   let p1:=nn (fun hu=>k30 a1 p0 hu)
   let p2:=fun hu=>k300 p1 hu
   let p3:=fun hu=>k432 hu p2 a3 a5 a7 a9
   let p4:=fun hu=>k246 hu a0
   let p5:=nn (fun hu=>k430 p3 p4 hu a2 a4 a6 a10)
   let p6:=fun hu=>k302 p5 hu
   let p7:=nn (fun hu=>k54 p6 hu p3)
   let p8:=fun hu=>k268 hu p7
   let p9:=fun hu=>k306 p7 hu
   let p10:=nn (fun hu=>k71 hu p9 a8)
   let p11:=fun hu=>k262 hu p10
   let p12:=nn (fun hu=>k433 hu p11 p2 a3 a7 a9)
   let p13:=fun hu=>k259 hu p12
   let p14:=nn (fun hu=>k51 hu p8 p13)
   let p15:=fun hu=>k243 p14 hu
   let p16:=fun hu=>k153 p12 hu
   let p17:=nn (fun hu=>k59 a9 hu p16)
   let p18:=fun hu=>k86 p17 hu
   let p19:=fun hu=>k387 hu
   k63 p15 p18 p19
  have k435:c 42 = 0 → c 42 ≠ 2 → c 24 ≠ 0 → c 34 ≠ 2 → c 2 ≠ 1 → c 7 ≠ 0 → c 54 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k302 hu a0
   let p1:=nn (fun hu=>k430 a1 hu p0 a3 a4 a5 a7)
   let p2:=fun hu=>k160 p1 hu
   let p3:=nn (fun hu=>k27 p0 p2 hu)
   let p4:=fun hu=>k305 a0 hu
   let p5:=nn (fun hu=>k71 p4 hu a6)
   let p6:=fun hu=>k280 hu p5
   let p7:=nn (fun hu=>k30 a2 p6 hu)
   k91 p3 p7
  have k436:c 14 = 0 → c 55 = 0 → c 37 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 hu a1
   let p1:=fun hu=>k260 a0 hu
   let p2:=nn (fun hu=>k49 p1 hu a2)
   let p3:=fun hu=>k198 hu p2
   let p4:=nn (fun hu=>k29 p0 p3 hu)
   let p5:=fun hu=>k275 p4 hu
   let p6:=fun hu=>k239 p4 hu
   let p7:=fun hu=>k87 a0 hu
   let p8:=fun hu=>k385 hu
   let p9:=nn (fun hu=>k35 p7 hu p8)
   let p10:=fun hu=>k136 hu p9
   let p11:=fun hu=>k126 p9 hu
   let p12:=fun hu=>k320 hu a0
   let p13:=fun hu=>k429 hu a1 a2
   let p14:=fun hu=>k255 hu a1
   let p15:=fun hu=>k194 hu a1
   let p16:=fun hu=>k431 hu p5 p6 p10 p11 p12 p13 p14 p15
   let p17:=fun hu=>k291 p2 hu
   let p18:=fun hu=>k188 hu a0
   let p19:=fun hu=>k434 hu p16 p5 p17 p10 p11 p12 p18 p13 p14 p15
   let p20:=nn (fun hu=>k66 hu p19 p6)
   let p21:=fun hu=>k162 hu p20
   let p22:=nn (fun hu=>k64 p21 p17 hu)
   let p23:=fun hu=>k129 hu p22
   let p24:=fun hu=>k432 hu p23 p17 p11 p18 p14
   let p25:=fun hu=>k435 hu p24 p16 p5 p10 p12 p13 p15
   let p26:=nn (fun hu=>k54 p25 hu p24)
   let p27:=fun hu=>k268 hu p26
   let p28:=fun hu=>k306 p26 hu
   let p29:=nn (fun hu=>k71 hu p28 p13)
   let p30:=fun hu=>k262 hu p29
   let p31:=nn (fun hu=>k433 hu p30 p23 p17 p18 p14)
   let p32:=fun hu=>k259 hu p31
   let p33:=nn (fun hu=>k51 hu p27 p32)
   let p34:=fun hu=>k243 p33 hu
   let p35:=fun hu=>k153 p31 hu
   let p36:=nn (fun hu=>k59 p14 hu p35)
   let p37:=fun hu=>k86 p36 hu
   let p38:=fun hu=>k387 hu
   k63 p34 p37 p38
  have k437:c 54 = 0 → c 26 ≠ 2 → c 7 ≠ 2 → c 16 ≠ 1 → c 5 ≠ 0 → c 49 ≠ 1 → c 55 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k279 hu a0
   let p1:=fun hu=>k305 hu a0
   let p2:=fun hu=>k255 hu a6
   let p3:=fun hu=>k262 hu a0
   let p4:=nn (fun hu=>k433 hu p3 a1 a5 a4 p2)
   let p5:=fun hu=>k153 p4 hu
   let p6:=nn (fun hu=>k59 p2 hu p5)
   let p7:=fun hu=>k86 p6 hu
   let p8:=fun hu=>k387 hu
   let p9:=nn (fun hu=>k63 hu p7 p8)
   let p10:=fun hu=>k243 hu p9
   let p11:=fun hu=>k259 hu p4
   let p12:=nn (fun hu=>k51 p10 hu p11)
   let p13:=fun hu=>k268 p12 hu
   let p14:=nn (fun hu=>k54 p1 p13 hu)
   let p15:=nn (fun hu=>k432 p14 a1 a5 hu a4 p2)
   let p16:=fun hu=>k126 hu p15
   let p17:=fun hu=>k385 hu
   let p18:=nn (fun hu=>k35 hu p16 p17)
   let p19:=fun hu=>k135 hu p18
   let p20:=fun hu=>k79 hu p14
   let p21:=nn (fun hu=>k4 p19 hu p20)
   let p22:=fun hu=>k206 p21 hu
   let p23:=nn (fun hu=>k9 hu p22 a2)
   let p24:=fun hu=>k101 p23 hu
   let p25:=fun hu=>k121 hu p14
   let p26:=nn (fun hu=>k14 p24 hu p25)
   let p27:=fun hu=>k231 p26 hu
   let p28:=fun hu=>k104 p23 hu
   let p29:=nn (fun hu=>k20 p28 a3 hu)
   let p30:=fun hu=>k115 p29 hu
   let p31:=nn (fun hu=>k52 hu p27 p30)
   let p32:=fun hu=>k80 hu p31
   let p33:=fun hu=>k218 hu p14
   let p34:=nn (fun hu=>k2 p32 hu p33)
   let p35:=fun hu=>k253 p34 hu
   let p36:=fun hu=>k248 hu p31
   let p37:=fun hu=>k194 hu a6
   let p38:=fun hu=>k140 hu p29
   let p39:=nn (fun hu=>k11 p37 hu p38)
   let p40:=fun hu=>k192 p39 hu
   let p41:=nn (fun hu=>k45 p36 p40 hu)
   let p42:=fun hu=>k172 hu p41
   let p43:=nn (fun hu=>k12 hu p35 p42)
   let p44:=fun hu=>k159 p43 hu
   let p45:=fun hu=>k304 hu p14
   let p46:=nn (fun hu=>k27 p44 hu p45)
   let p47:=fun hu=>k90 p46 hu
   let p48:=fun hu=>k245 p43 hu
   let p49:=fun hu=>k154 hu a6
   let p50:=fun hu=>k275 hu p41
   let p51:=nn (fun hu=>k29 p49 hu p50)
   let p52:=fun hu=>k238 p51 hu
   let p53:=nn (fun hu=>k66 p48 p52 hu)
   let p54:=fun hu=>k94 hu p53
   k30 p0 p47 p54
  have k438:c 42 = 2 → c 26 ≠ 2 → c 5 ≠ 0 → c 49 ≠ 1 → c 55 = 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k154 hu a4
   let p1:=fun hu=>k255 hu a4
   let p2:=nn (fun hu=>k432 a0 a1 a3 hu a2 p1)
   let p3:=fun hu=>k126 hu p2
   let p4:=fun hu=>k385 hu
   let p5:=nn (fun hu=>k35 hu p3 p4)
   let p6:=fun hu=>k135 hu p5
   let p7:=fun hu=>k79 hu a0
   let p8:=nn (fun hu=>k4 p6 hu p7)
   let p9:=fun hu=>k206 p8 hu
   let p10:=fun hu=>k436 hu a4 a5
   let p11:=fun hu=>k416 hu a3 p10 a5
   let p12:=nn (fun hu=>k6 a2 hu p11)
   let p13:=fun hu=>k189 p12 hu
   let p14:=nn (fun hu=>k16 p10 p13 hu)
   let p15:=fun hu=>k322 hu p14
   let p16:=nn (fun hu=>k9 hu p9 p15)
   let p17:=fun hu=>k101 p16 hu
   let p18:=fun hu=>k121 hu a0
   let p19:=nn (fun hu=>k14 p17 hu p18)
   let p20:=fun hu=>k231 p19 hu
   let p21:=fun hu=>k104 p16 hu
   let p22:=fun hu=>k203 p12 hu
   let p23:=nn (fun hu=>k20 p21 p22 hu)
   let p24:=fun hu=>k115 p23 hu
   let p25:=nn (fun hu=>k52 hu p20 p24)
   let p26:=fun hu=>k248 hu p25
   let p27:=fun hu=>k194 hu a4
   let p28:=fun hu=>k140 hu p23
   let p29:=nn (fun hu=>k11 p27 hu p28)
   let p30:=fun hu=>k192 p29 hu
   let p31:=nn (fun hu=>k45 p26 p30 hu)
   let p32:=fun hu=>k275 hu p31
   let p33:=nn (fun hu=>k29 p0 hu p32)
   let p34:=fun hu=>k198 p33 hu
   let p35:=nn (fun hu=>k49 hu p34 a5)
   let p36:=fun hu=>k290 p35 hu
   let p37:=fun hu=>k80 hu p25
   let p38:=fun hu=>k218 hu a0
   let p39:=nn (fun hu=>k2 p37 hu p38)
   let p40:=fun hu=>k253 p39 hu
   let p41:=fun hu=>k172 hu p31
   let p42:=nn (fun hu=>k12 hu p40 p41)
   let p43:=fun hu=>k245 p42 hu
   let p44:=fun hu=>k238 p33 hu
   let p45:=nn (fun hu=>k66 p43 p44 hu)
   let p46:=fun hu=>k164 hu p45
   k64 p36 a3 p46
  have k439:c 10 = 2 → c 34 ≠ 1 → c 40 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k172 a0 hu
   let p1:=nn (fun hu=>k45 hu a1 p0)
   let p2:=fun hu=>k248 p1 hu
   let p3:=fun hu=>k254 hu a0
   let p4:=nn (fun hu=>k2 a3 hu p3)
   let p5:=fun hu=>k81 p4 hu
   k52 p2 p5 a2
  have k440:c 50 = 2 → c 49 ≠ 1 → c 23 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k164 hu a0
   let p1:=nn (fun hu=>k64 hu a1 p0)
   let p2:=fun hu=>k290 hu p1
   let p3:=fun hu=>k239 hu a0
   let p4:=nn (fun hu=>k29 a2 hu p3)
   let p5:=fun hu=>k198 p4 hu
   k49 p2 p5 a3
  have k441:c 50 = 0 → c 10 ≠ 2 → c 20 ≠ 0 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k245 hu a0
   let p1:=nn (fun hu=>k12 p0 hu a1)
   let p2:=fun hu=>k160 p1 hu
   let p3:=fun hu=>k92 hu a0
   let p4:=nn (fun hu=>k30 p3 a3 hu)
   let p5:=fun hu=>k91 hu p4
   k27 a2 p2 p5
  have k442:c 16 = 2 → c 20 ≠ 0 → c 0 ≠ 0 → c 24 ≠ 1 → c 50 ≠ 2 → c 55 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k194 hu a5
   let p1:=fun hu=>k140 hu a0
   let p2:=nn (fun hu=>k11 p0 hu p1)
   let p3:=fun hu=>k192 p2 hu
   let p4:=fun hu=>k115 a0 hu
   let p5:=fun hu=>k439 hu p3 p4 a2
   let p6:=fun hu=>k441 hu p5 a1 a3
   let p7:=nn (fun hu=>k66 p6 hu a4)
   let p8:=fun hu=>k246 hu p7
   let p9:=nn (fun hu=>k12 hu p8 p5)
   let p10:=fun hu=>k170 p9 hu
   let p11:=fun hu=>k154 hu a5
   let p12:=fun hu=>k238 hu p7
   let p13:=nn (fun hu=>k29 p11 p12 hu)
   let p14:=fun hu=>k275 p13 hu
   k45 p10 p3 p14
  have k443:c 26 ≠ 2 → c 5 ≠ 0 → c 49 ≠ 1 → c 55 = 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k154 hu a3
   let p1:=fun hu=>k436 hu a3 a4
   let p2:=fun hu=>k416 hu a2 p1 a4
   let p3:=nn (fun hu=>k6 a1 hu p2)
   let p4:=fun hu=>k203 p3 hu
   let p5:=fun hu=>k189 p3 hu
   let p6:=nn (fun hu=>k16 p1 p5 hu)
   let p7:=fun hu=>k322 hu p6
   let p8:=fun hu=>k437 hu a0 p7 p4 a1 a2 a3
   let p9:=fun hu=>k429 hu a3 a4
   let p10:=nn (fun hu=>k71 p8 hu p9)
   let p11:=fun hu=>k306 hu p10
   let p12:=fun hu=>k438 hu a0 a1 a2 a3 a4
   let p13:=nn (fun hu=>k54 hu p11 p12)
   let p14:=fun hu=>k302 hu p13
   let p15:=fun hu=>k216 hu p13
   let p16:=fun hu=>k280 hu p10
   let p17:=fun hu=>k440 hu a2 p0 a4
   let p18:=fun hu=>k442 hu p14 p15 p16 p17 a3
   let p19:=nn (fun hu=>k20 hu p4 p18)
   let p20:=fun hu=>k104 hu p19
   let p21:=nn (fun hu=>k9 p20 hu p7)
   let p22:=fun hu=>k102 p21 hu
   let p23:=fun hu=>k113 p19 hu
   let p24:=fun hu=>k422 hu p22 p23 p14 p12
   let p25:=fun hu=>k441 hu p24 p14 p16
   let p26:=nn (fun hu=>k66 p25 hu p17)
   let p27:=fun hu=>k238 hu p26
   let p28:=nn (fun hu=>k29 p0 p27 hu)
   let p29:=fun hu=>k246 hu p26
   let p30:=fun hu=>k206 hu p21
   let p31:=fun hu=>k194 hu a3
   let p32:=nn (fun hu=>k430 p12 p29 p14 hu p30 p20 p31)
   k275 p28 p32
  have k444:c 16 = 0 → c 34 ≠ 2 → c 10 ≠ 1 → c 24 = 0 → c 24 ≠ 2 → c 7 ≠ 2 → c 5 = 1 → c 50 ≠ 2 → c 54 ≠ 2 → c 45 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k104 hu a0
   let p1:=nn (fun hu=>k9 p0 hu a5)
   let p2:=fun hu=>k206 hu p1
   let p3:=fun hu=>k89 hu a3
   let p4:=nn (fun hu=>k423 a0 a1 a2 p3 a5 a6 a7 hu a4 a10)
   let p5:=fun hu=>k79 hu p4
   let p6:=nn (fun hu=>k4 hu p2 p5)
   let p7:=fun hu=>k135 p6 hu
   let p8:=nn (fun hu=>k431 a3 a1 a7 p2 hu p0 a8 a9 a10)
   let p9:=fun hu=>k126 hu p8
   let p10:=fun hu=>k385 hu
   k35 p7 p9 p10
  have k445:c 5 ≠ 0 → c 49 ≠ 1 → c 55 = 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k154 hu a2
   let p1:=fun hu=>k440 hu a1 p0 a3
   let p2:=nn (fun hu=>k443 hu a0 a1 a2 a3)
   let p3:=fun hu=>k300 hu p2
   let p4:=fun hu=>k333 p2 hu
   let p5:=fun hu=>k255 hu a2
   let p6:=fun hu=>k428 hu a1 a0 p1 p3 p4 p5
   let p7:=nn (fun hu=>k66 p6 hu p1)
   let p8:=fun hu=>k238 hu p7
   let p9:=nn (fun hu=>k29 p0 p8 hu)
   let p10:=fun hu=>k275 p9 hu
   let p11:=fun hu=>k246 hu p7
   let p12:=fun hu=>k93 hu p7
   let p13:=nn (fun hu=>k30 hu p12 p3)
   let p14:=fun hu=>k436 hu a2 a3
   let p15:=fun hu=>k416 hu a1 p14 a3
   let p16:=nn (fun hu=>k6 a0 hu p15)
   let p17:=fun hu=>k189 p16 hu
   let p18:=nn (fun hu=>k16 p14 p17 hu)
   let p19:=fun hu=>k322 hu p18
   let p20:=fun hu=>k429 hu a2 a3
   let p21:=fun hu=>k194 hu a2
   let p22:=fun hu=>k444 hu p10 p11 p13 p3 p19 p16 p1 p20 p5 p21
   let p23:=fun hu=>k203 p16 hu
   let p24:=nn (fun hu=>k20 p22 p23 hu)
   let p25:=fun hu=>k89 hu p13
   let p26:=nn (fun hu=>k442 p24 p25 hu p12 p1 a2)
   let p27:=fun hu=>k80 p26 hu
   let p28:=fun hu=>k115 p24 hu
   let p29:=nn (fun hu=>k52 p27 hu p28)
   let p30:=fun hu=>k231 hu p29
   let p31:=fun hu=>k216 p26 hu
   let p32:=fun hu=>k279 p13 hu
   let p33:=nn (fun hu=>k71 p32 hu p20)
   let p34:=fun hu=>k306 hu p33
   let p35:=nn (fun hu=>k54 p31 p34 hu)
   let p36:=fun hu=>k121 hu p35
   let p37:=nn (fun hu=>k14 hu p30 p36)
   let p38:=fun hu=>k101 hu p37
   let p39:=nn (fun hu=>k9 p38 hu p19)
   let p40:=fun hu=>k206 hu p39
   let p41:=fun hu=>k79 hu p35
   let p42:=nn (fun hu=>k4 hu p40 p41)
   let p43:=fun hu=>k135 p42 hu
   let p44:=nn (fun hu=>k431 p13 p10 p1 p40 hu p38 p20 p5 p21)
   let p45:=fun hu=>k126 hu p44
   let p46:=fun hu=>k385 hu
   k35 p43 p45 p46
  have k446:c 16 = 2 → c 20 ≠ 0 → c 50 = 1 → c 5 ≠ 1 → c 50 ≠ 2 → c 55 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k255 hu a5
   let p1:=fun hu=>k194 hu a5
   let p2:=nn (fun hu=>k408 a0 hu a3 p1)
   let p3:=fun hu=>k178 p2 hu
   let p4:=nn (fun hu=>k59 p0 hu p3)
   let p5:=fun hu=>k86 p4 hu
   let p6:=fun hu=>k387 hu
   let p7:=nn (fun hu=>k63 hu p5 p6)
   let p8:=fun hu=>k168 p7 hu
   let p9:=fun hu=>k93 hu a2
   let p10:=nn (fun hu=>k442 a0 a1 hu p9 a4 a5)
   let p11:=fun hu=>k252 p10 hu
   let p12:=fun hu=>k246 hu a2
   let p13:=nn (fun hu=>k12 p11 p12 hu)
   let p14:=fun hu=>k80 p10 hu
   let p15:=fun hu=>k115 a0 hu
   let p16:=nn (fun hu=>k52 p14 hu p15)
   let p17:=fun hu=>k231 hu p16
   let p18:=nn (fun hu=>k422 p13 p17 p14 a1 hu)
   let p19:=fun hu=>k236 p18 hu
   let p20:=nn (fun hu=>k69 p8 hu p19)
   let p21:=fun hu=>k126 hu p20
   let p22:=fun hu=>k385 hu
   let p23:=nn (fun hu=>k35 hu p21 p22)
   let p24:=fun hu=>k135 hu p23
   let p25:=fun hu=>k121 hu p18
   let p26:=nn (fun hu=>k14 hu p17 p25)
   let p27:=fun hu=>k101 hu p26
   let p28:=fun hu=>k106 hu a0
   let p29:=nn (fun hu=>k9 p27 hu p28)
   let p30:=fun hu=>k206 hu p29
   let p31:=fun hu=>k79 hu p18
   k4 p24 p30 p31
  have k447:c 20 ≠ 0 → c 50 = 1 → c 26 ≠ 2 → c 33 ≠ 0 → c 16 ≠ 0 → c 5 ≠ 1 → c 50 ≠ 2 → c 14 ≠ 0 → c 54 ≠ 2 → c 55 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k194 hu a9
   let p1:=fun hu=>k446 hu a0 a1 a5 a6 a9
   let p2:=nn (fun hu=>k20 a4 hu p1)
   let p3:=fun hu=>k139 hu p2
   let p4:=nn (fun hu=>k11 p0 p3 hu)
   let p5:=fun hu=>k223 p4 hu
   let p6:=nn (fun hu=>k42 a3 hu p5)
   let p7:=fun hu=>k132 hu p6
   let p8:=nn (fun hu=>k33 hu p7 a2)
   let p9:=fun hu=>k331 p8 hu
   let p10:=fun hu=>k255 hu a9
   let p11:=fun hu=>k177 p6 hu
   let p12:=nn (fun hu=>k59 p10 p11 hu)
   let p13:=fun hu=>k153 hu p12
   let p14:=nn (fun hu=>k58 p9 hu p13)
   let p15:=fun hu=>k258 hu p14
   let p16:=fun hu=>k263 p14 hu
   let p17:=nn (fun hu=>k71 hu p16 a8)
   let p18:=fun hu=>k305 hu p17
   let p19:=fun hu=>k298 hu p8
   let p20:=fun hu=>k93 hu a1
   let p21:=nn (fun hu=>k30 p19 p20 hu)
   let p22:=fun hu=>k91 hu p21
   let p23:=nn (fun hu=>k27 a0 hu p22)
   let p24:=fun hu=>k303 p23 hu
   let p25:=nn (fun hu=>k54 p18 p24 hu)
   let p26:=fun hu=>k269 hu p25
   let p27:=nn (fun hu=>k51 hu p15 p26)
   let p28:=fun hu=>k243 p27 hu
   let p29:=fun hu=>k387 hu
   let p30:=nn (fun hu=>k63 p28 hu p29)
   let p31:=fun hu=>k169 p30 hu
   let p32:=fun hu=>k236 p25 hu
   let p33:=nn (fun hu=>k69 hu p31 p32)
   let p34:=fun hu=>k125 hu p33
   let p35:=fun hu=>k385 hu
   let p36:=nn (fun hu=>k35 p34 hu p35)
   let p37:=fun hu=>k88 hu p36
   let p38:=nn (fun hu=>k16 a7 p37 hu)
   let p39:=fun hu=>k136 hu p36
   let p40:=fun hu=>k79 hu p25
   let p41:=nn (fun hu=>k4 hu p39 p40)
   let p42:=fun hu=>k205 p41 hu
   k404 p38 p42 p1 a5
  have k448:c 42 = 2 → c 39 ≠ 1 → c 16 ≠ 2 → c 5 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k269 hu a0
   let p1:=nn (fun hu=>k51 hu a1 p0)
   let p2:=fun hu=>k243 p1 hu
   let p3:=fun hu=>k387 hu
   let p4:=nn (fun hu=>k63 p2 hu p3)
   let p5:=fun hu=>k169 p4 hu
   let p6:=fun hu=>k236 a0 hu
   let p7:=nn (fun hu=>k69 hu p5 p6)
   let p8:=fun hu=>k125 hu p7
   let p9:=fun hu=>k385 hu
   let p10:=nn (fun hu=>k35 p8 hu p9)
   let p11:=fun hu=>k88 hu p10
   let p12:=nn (fun hu=>k16 a4 p11 hu)
   let p13:=fun hu=>k136 hu p10
   let p14:=fun hu=>k79 hu a0
   let p15:=nn (fun hu=>k4 hu p13 p14)
   let p16:=fun hu=>k205 p15 hu
   k404 p12 p16 a2 a3
  have k449:c 16 ≠ 2 → c 0 ≠ 2 → c 42 ≠ 0 → c 26 ≠ 2 → c 33 ≠ 0 → c 16 ≠ 0 → c 5 ≠ 1 → c 14 ≠ 0 → c 45 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k20 a5 hu a0)
   let p1:=fun hu=>k139 hu p0
   let p2:=nn (fun hu=>k11 a9 p1 hu)
   let p3:=fun hu=>k223 p2 hu
   let p4:=nn (fun hu=>k42 a4 hu p3)
   let p5:=fun hu=>k132 hu p4
   let p6:=nn (fun hu=>k33 hu p5 a3)
   let p7:=fun hu=>k331 p6 hu
   let p8:=fun hu=>k177 p4 hu
   let p9:=nn (fun hu=>k59 a8 p8 hu)
   let p10:=fun hu=>k153 hu p9
   let p11:=nn (fun hu=>k58 p7 hu p10)
   let p12:=fun hu=>k258 hu p11
   let p13:=fun hu=>k448 hu p12 a0 a6 a7
   let p14:=nn (fun hu=>k54 a2 hu p13)
   let p15:=fun hu=>k217 hu p14
   let p16:=nn (fun hu=>k2 hu p15 a1)
   let p17:=fun hu=>k114 p0 hu
   let p18:=fun hu=>k405 hu p14 a6 a7
   let p19:=nn (fun hu=>k52 hu p17 p18)
   k80 p16 p19
  have k450:c 42 = 1 → c 45 = 1 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k86 a1 hu
   let p1:=fun hu=>k387 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k243 hu p2
   let p4:=fun hu=>k268 hu a0
   let p5:=nn (fun hu=>k51 p3 p4 hu)
   let p6:=fun hu=>k306 a0 hu
   let p7:=nn (fun hu=>k71 hu p6 a2)
   let p8:=fun hu=>k262 hu p7
   let p9:=fun hu=>k152 hu a1
   let p10:=nn (fun hu=>k58 p8 p9 hu)
   k259 p5 p10
  have k451:c 50 = 1 → c 26 ≠ 2 → c 33 ≠ 0 → c 16 ≠ 0 → c 5 ≠ 1 → c 50 ≠ 2 → c 14 ≠ 0 → c 54 ≠ 2 → c 55 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k255 hu a8
   let p1:=nn (fun hu=>k447 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p2:=fun hu=>k159 hu p1
   let p3:=fun hu=>k246 hu a0
   let p4:=nn (fun hu=>k12 p2 p3 hu)
   let p5:=fun hu=>k254 hu p4
   let p6:=fun hu=>k302 p1 hu
   let p7:=fun hu=>k194 hu a8
   let p8:=nn (fun hu=>k449 hu p5 p6 a1 a2 a3 a4 a6 p0 p7)
   let p9:=nn (fun hu=>k408 p8 hu a4 p7)
   let p10:=fun hu=>k178 p9 hu
   let p11:=nn (fun hu=>k59 p0 hu p10)
   let p12:=fun hu=>k86 p11 hu
   let p13:=fun hu=>k387 hu
   let p14:=nn (fun hu=>k63 hu p12 p13)
   let p15:=fun hu=>k168 p14 hu
   let p16:=fun hu=>k450 hu p11 a7
   let p17:=nn (fun hu=>k54 p6 p16 hu)
   let p18:=fun hu=>k236 p17 hu
   let p19:=nn (fun hu=>k69 p15 hu p18)
   let p20:=fun hu=>k126 hu p19
   let p21:=fun hu=>k385 hu
   let p22:=nn (fun hu=>k35 hu p20 p21)
   let p23:=fun hu=>k135 hu p22
   let p24:=fun hu=>k140 hu p8
   let p25:=nn (fun hu=>k11 p7 hu p24)
   let p26:=fun hu=>k192 p25 hu
   let p27:=fun hu=>k115 p8 hu
   let p28:=nn (fun hu=>k439 p4 p26 p27 hu)
   let p29:=fun hu=>k80 p28 hu
   let p30:=nn (fun hu=>k52 p29 hu p27)
   let p31:=fun hu=>k231 hu p30
   let p32:=fun hu=>k121 hu p17
   let p33:=nn (fun hu=>k14 hu p31 p32)
   let p34:=fun hu=>k101 hu p33
   let p35:=fun hu=>k106 hu p8
   let p36:=nn (fun hu=>k9 p34 hu p35)
   let p37:=fun hu=>k206 hu p36
   let p38:=fun hu=>k79 hu p17
   k4 p23 p37 p38
  have k452:c 42 = 2 → c 10 ≠ 0 → c 26 ≠ 2 → c 33 ≠ 0 → c 16 ≠ 0 → c 5 ≠ 1 → c 14 ≠ 0 → c 45 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k218 hu a0
   let p1:=fun hu=>k55 hu a0
   let p2:=nn (fun hu=>k449 hu p0 p1 a2 a3 a4 a5 a6 a7 a8)
   let p3:=nn (fun hu=>k408 p2 hu a5 a8)
   let p4:=fun hu=>k178 p3 hu
   let p5:=nn (fun hu=>k59 a7 hu p4)
   let p6:=fun hu=>k86 p5 hu
   let p7:=fun hu=>k387 hu
   let p8:=nn (fun hu=>k63 hu p6 p7)
   let p9:=fun hu=>k168 p8 hu
   let p10:=fun hu=>k236 a0 hu
   let p11:=nn (fun hu=>k69 p9 hu p10)
   let p12:=fun hu=>k126 hu p11
   let p13:=fun hu=>k385 hu
   let p14:=nn (fun hu=>k35 hu p12 p13)
   let p15:=fun hu=>k135 hu p14
   let p16:=fun hu=>k79 hu a0
   let p17:=nn (fun hu=>k4 p15 hu p16)
   let p18:=fun hu=>k206 p17 hu
   let p19:=fun hu=>k106 hu p2
   let p20:=nn (fun hu=>k9 hu p18 p19)
   let p21:=fun hu=>k101 p20 hu
   let p22:=fun hu=>k121 hu a0
   let p23:=nn (fun hu=>k14 p21 hu p22)
   let p24:=fun hu=>k231 p23 hu
   let p25:=fun hu=>k115 p2 hu
   let p26:=nn (fun hu=>k52 hu p24 p25)
   let p27:=fun hu=>k80 hu p26
   let p28:=nn (fun hu=>k2 p27 hu p0)
   let p29:=fun hu=>k140 hu p2
   let p30:=nn (fun hu=>k11 a8 hu p29)
   let p31:=fun hu=>k192 p30 hu
   let p32:=fun hu=>k439 hu p31 p25 p27
   let p33:=nn (fun hu=>k12 a1 hu p32)
   k253 p28 p33
  have k453:c 45 = 1 → c 49 ≠ 1 → c 55 = 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k445 hu a1 a2 a3)
   let p1:=fun hu=>k95 p0 hu
   let p2:=nn (fun hu=>k64 p1 a1 hu)
   let p3:=fun hu=>k129 hu p2
   let p4:=fun hu=>k270 p0 hu
   let p5:=fun hu=>k202 p0 hu
   let p6:=fun hu=>k7 p0 hu
   let p7:=fun hu=>k154 hu a2
   let p8:=fun hu=>k440 hu a1 p7 a3
   let p9:=fun hu=>k436 hu a2 a3
   let p10:=fun hu=>k429 hu a2 a3
   let p11:=fun hu=>k451 hu p3 p4 p5 p6 p8 p9 p10 a2
   let p12:=nn (fun hu=>k66 hu p11 p8)
   let p13:=fun hu=>k194 hu a2
   let p14:=fun hu=>k177 hu a0
   let p15:=nn (fun hu=>k42 p4 p14 hu)
   let p16:=fun hu=>k223 hu p15
   let p17:=nn (fun hu=>k11 p13 hu p16)
   let p18:=fun hu=>k192 p17 hu
   let p19:=fun hu=>k139 p17 hu
   let p20:=nn (fun hu=>k414 hu a1 p19 p6 p9 a3)
   let p21:=fun hu=>k115 p20 hu
   let p22:=fun hu=>k450 hu a0 p10
   let p23:=fun hu=>k245 hu p12
   let p24:=fun hu=>k60 hu a0
   let p25:=fun hu=>k452 hu p23 p3 p4 p5 p6 p9 p24 p13
   let p26:=nn (fun hu=>k54 hu p22 p25)
   let p27:=fun hu=>k216 hu p26
   let p28:=fun hu=>k439 hu p18 p21 p27
   let p29:=fun hu=>k302 hu p26
   let p30:=nn (fun hu=>k441 p12 p28 p29 hu)
   let p31:=fun hu=>k305 p26 hu
   let p32:=nn (fun hu=>k71 p31 hu p10)
   k280 p30 p32
  have k454:c 49 ≠ 1 → c 55 = 0 → c 37 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k445 hu a0 a1 a2)
   let p1:=fun hu=>k95 p0 hu
   let p2:=nn (fun hu=>k64 p1 a0 hu)
   let p3:=fun hu=>k129 hu p2
   let p4:=fun hu=>k270 p0 hu
   let p5:=fun hu=>k202 p0 hu
   let p6:=fun hu=>k7 p0 hu
   let p7:=fun hu=>k154 hu a1
   let p8:=fun hu=>k440 hu a0 p7 a2
   let p9:=fun hu=>k436 hu a1 a2
   let p10:=fun hu=>k429 hu a1 a2
   let p11:=fun hu=>k451 hu p3 p4 p5 p6 p8 p9 p10 a1
   let p12:=nn (fun hu=>k66 hu p11 p8)
   let p13:=fun hu=>k245 hu p12
   let p14:=fun hu=>k255 hu a1
   let p15:=fun hu=>k453 hu a0 a1 a2
   let p16:=nn (fun hu=>k59 p14 p15 hu)
   let p17:=fun hu=>k178 hu p16
   let p18:=fun hu=>k194 hu a1
   let p19:=fun hu=>k408 hu p17 p6 p18
   let p20:=nn (fun hu=>k42 p4 hu p17)
   let p21:=fun hu=>k132 hu p20
   let p22:=nn (fun hu=>k33 hu p21 p3)
   let p23:=fun hu=>k331 p22 hu
   let p24:=fun hu=>k153 hu p16
   let p25:=nn (fun hu=>k58 p23 hu p24)
   let p26:=fun hu=>k263 p25 hu
   let p27:=nn (fun hu=>k71 hu p26 p10)
   let p28:=fun hu=>k305 hu p27
   let p29:=nn (fun hu=>k449 p19 hu p28 p3 p4 p5 p6 p9 p14 p18)
   let p30:=fun hu=>k254 p29 hu
   let p31:=nn (fun hu=>k12 p13 hu p30)
   let p32:=nn (fun hu=>k414 p19 a0 hu p6 p9 a2)
   let p33:=fun hu=>k82 p29 hu
   let p34:=nn (fun hu=>k406 p32 p33 hu p18)
   k171 p31 p34
  have k455:c 42 = 1 → c 16 ≠ 2 → c 42 ≠ 2 → c 50 ≠ 1 → c 5 ≠ 1 → c 14 ≠ 0 → c 9 ≠ 0 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k303 hu a0
   let p1:=fun hu=>k78 hu a0
   let p2:=nn (fun hu=>k407 a1 hu p1 a4 a5)
   let p3:=nn (fun hu=>k417 hu p0 p2 a4 a5 a2 a6)
   let p4:=fun hu=>k274 hu p3
   let p5:=nn (fun hu=>k29 a7 p4 hu)
   let p6:=fun hu=>k239 p5 hu
   let p7:=nn (fun hu=>k66 hu a3 p6)
   let p8:=fun hu=>k245 hu p7
   let p9:=fun hu=>k171 hu p3
   let p10:=fun hu=>k114 p2 hu
   let p11:=fun hu=>k405 hu a0 a4 a5
   let p12:=nn (fun hu=>k52 hu p10 p11)
   let p13:=fun hu=>k80 hu p12
   let p14:=fun hu=>k217 hu a0
   let p15:=nn (fun hu=>k2 p13 p14 hu)
   let p16:=fun hu=>k254 p15 hu
   k12 p8 p9 p16
  have k456:c 45 = 2 → c 42 ≠ 2 → c 50 ≠ 1 → c 26 ≠ 1 → c 5 ≠ 1 → c 14 ≠ 0 → c 54 ≠ 2 → c 9 ≠ 0 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k178 hu a0
   let p1:=fun hu=>k408 hu p0 a4 a7
   let p2:=fun hu=>k455 hu p1 a1 a2 a4 a5 a7 a8
   let p3:=nn (fun hu=>k54 hu p2 a1)
   let p4:=fun hu=>k305 p3 hu
   let p5:=nn (fun hu=>k71 p4 hu a6)
   let p6:=fun hu=>k280 hu p5
   let p7:=fun hu=>k263 hu p5
   let p8:=fun hu=>k153 hu a0
   let p9:=nn (fun hu=>k58 hu p7 p8)
   let p10:=fun hu=>k331 hu p9
   let p11:=nn (fun hu=>k33 p10 a3 hu)
   let p12:=fun hu=>k300 hu p11
   let p13:=nn (fun hu=>k30 hu p6 p12)
   let p14:=fun hu=>k92 p13 hu
   let p15:=nn (fun hu=>k66 p14 a2 hu)
   let p16:=fun hu=>k239 hu p15
   let p17:=nn (fun hu=>k29 a8 hu p16)
   let p18:=fun hu=>k274 p17 hu
   let p19:=fun hu=>k247 hu p15
   let p20:=nn (fun hu=>k409 hu p1 a4 a5 p18 p19 a1)
   let p21:=fun hu=>k410 hu a4 a5 p18 p19 a1
   k406 p20 p21 p18 a7
  have k457:c 50 = 2 → c 16 ≠ 2 → c 42 ≠ 2 → c 5 ≠ 1 → c 14 ≠ 0 → c 9 ≠ 0 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k239 hu a0
   let p1:=nn (fun hu=>k29 a6 hu p0)
   let p2:=fun hu=>k274 p1 hu
   let p3:=fun hu=>k247 hu a0
   let p4:=nn (fun hu=>k409 hu a1 a3 a4 p2 p3 a2)
   let p5:=fun hu=>k410 hu a3 a4 p2 p3 a2
   k406 p4 p5 p2 a5
  have k458:c 16 ≠ 2 → c 24 ≠ 1 → c 33 ≠ 1 → c 42 ≠ 2 → c 50 ≠ 1 → c 26 ≠ 1 → c 5 ≠ 1 → c 14 ≠ 0 → c 9 ≠ 0 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k457 hu a0 a3 a6 a7 a8 a9
   let p1:=nn (fun hu=>k66 hu a4 p0)
   let p2:=fun hu=>k92 hu p1
   let p3:=nn (fun hu=>k30 p2 a1 hu)
   let p4:=fun hu=>k300 p3 hu
   let p5:=nn (fun hu=>k33 hu a5 p4)
   let p6:=fun hu=>k131 p5 hu
   let p7:=nn (fun hu=>k42 p6 a2 hu)
   let p8:=fun hu=>k272 hu p7
   let p9:=nn (fun hu=>k6 hu a6 p8)
   let p10:=fun hu=>k202 p9 hu
   let p11:=fun hu=>k223 hu p7
   let p12:=nn (fun hu=>k11 a8 hu p11)
   let p13:=fun hu=>k139 p12 hu
   k20 p10 p13 a0
  have k459:c 42 ≠ 2 → c 50 ≠ 1 → c 26 ≠ 1 → c 5 ≠ 1 → c 14 ≠ 0 → c 54 ≠ 2 → c 55 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k255 hu a6
   let p1:=fun hu=>k194 hu a6
   let p2:=fun hu=>k154 hu a6
   let p3:=fun hu=>k456 hu a0 a1 a2 a3 a4 a5 p1 p2
   let p4:=nn (fun hu=>k59 p0 hu p3)
   let p5:=fun hu=>k450 hu p4 a5
   let p6:=nn (fun hu=>k54 hu p5 a0)
   let p7:=fun hu=>k305 p6 hu
   let p8:=nn (fun hu=>k71 p7 hu a5)
   let p9:=fun hu=>k280 hu p8
   let p10:=fun hu=>k177 hu p4
   let p11:=nn (fun hu=>k458 hu p9 p10 a0 a1 a2 a3 a4 p1 p2)
   let p12:=fun hu=>k302 hu p6
   let p13:=fun hu=>k216 hu p6
   let p14:=nn (fun hu=>k442 p11 p12 p13 p9 hu a6)
   let p15:=fun hu=>k94 hu p14
   let p16:=nn (fun hu=>k30 hu p9 p15)
   let p17:=nn (fun hu=>k408 p11 hu a3 p1)
   let p18:=fun hu=>k133 hu p17
   let p19:=nn (fun hu=>k33 hu a2 p18)
   k298 p16 p19
  have k460:c 16 = 2 → c 42 = 2 → c 50 ≠ 1 → c 26 ≠ 1 → c 5 ≠ 1 → c 14 ≠ 0 → c 45 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k408 a0 hu a4 a7)
   let p1:=fun hu=>k133 hu p0
   let p2:=nn (fun hu=>k33 hu a3 p1)
   let p3:=fun hu=>k298 hu p2
   let p4:=fun hu=>k43 hu p0
   let p5:=fun hu=>k22 hu a0
   let p6:=nn (fun hu=>k452 a1 hu p1 p4 p5 a4 a5 a6 a7)
   let p7:=fun hu=>k159 p6 hu
   let p8:=fun hu=>k304 hu a1
   let p9:=nn (fun hu=>k27 p7 hu p8)
   let p10:=fun hu=>k90 p9 hu
   let p11:=fun hu=>k245 p6 hu
   let p12:=nn (fun hu=>k66 p11 a2 hu)
   let p13:=fun hu=>k94 hu p12
   k30 p3 p10 p13
  have k461:c 33 = 2 → c 16 ≠ 2 → c 0 ≠ 2 → c 42 ≠ 0 → c 5 ≠ 1 → c 14 ≠ 0 → c 45 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k272 hu a0
   let p1:=nn (fun hu=>k6 hu a4 p0)
   let p2:=fun hu=>k133 hu a0
   let p3:=fun hu=>k43 hu a0
   let p4:=nn (fun hu=>k449 a1 a2 a3 p2 p3 hu a4 a5 a6 a7)
   k202 p1 p4
  have k462:c 26 = 0 → c 33 ≠ 2 → c 44 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k131 a0 hu
   let p1:=nn (fun hu=>k42 p0 hu a1)
   let p2:=fun hu=>k177 p1 hu
   let p3:=fun hu=>k331 a0 hu
   let p4:=nn (fun hu=>k58 p3 a2 hu)
   let p5:=fun hu=>k153 p4 hu
   k59 a3 p2 p5
  have k463:c 50 = 2 → c 24 ≠ 1 → c 16 ≠ 2 → c 20 ≠ 2 → c 0 ≠ 2 → c 9 ≠ 0 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k94 hu a0
   let p1:=nn (fun hu=>k30 hu a1 p0)
   let p2:=fun hu=>k89 hu p1
   let p3:=nn (fun hu=>k27 p2 hu a3)
   let p4:=fun hu=>k160 hu p3
   let p5:=fun hu=>k247 hu a0
   let p6:=nn (fun hu=>k12 hu p4 p5)
   let p7:=fun hu=>k170 p6 hu
   let p8:=fun hu=>k239 hu a0
   let p9:=nn (fun hu=>k29 a6 hu p8)
   let p10:=fun hu=>k274 p9 hu
   let p11:=nn (fun hu=>k45 p7 p10 hu)
   let p12:=fun hu=>k250 p11 hu
   let p13:=fun hu=>k406 hu p12 p10 a5
   let p14:=nn (fun hu=>k20 hu p13 a2)
   let p15:=fun hu=>k252 hu p6
   let p16:=nn (fun hu=>k2 p15 hu a4)
   let p17:=fun hu=>k81 p16 hu
   let p18:=nn (fun hu=>k52 hu p17 p12)
   k113 p14 p18
  have k464:c 55 = 0 → c 37 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k454 hu a0 a1)
   let p1:=fun hu=>k163 p0 hu
   let p2:=fun hu=>k128 hu p0
   let p3:=fun hu=>k96 hu p0
   let p4:=fun hu=>k436 hu a0 a1
   let p5:=fun hu=>k429 hu a0 a1
   let p6:=nn (fun hu=>k459 hu p1 p2 p3 p4 p5 a0)
   let p7:=fun hu=>k255 hu a0
   let p8:=fun hu=>k194 hu a0
   let p9:=fun hu=>k460 hu p6 p1 p2 p3 p4 p7 p8
   let p10:=nn (fun hu=>k448 p6 hu p9 p3 p4)
   let p11:=fun hu=>k258 p10 hu
   let p12:=fun hu=>k218 hu p6
   let p13:=fun hu=>k55 hu p6
   let p14:=fun hu=>k461 hu p9 p12 p13 p3 p4 p7 p8
   let p15:=fun hu=>k462 hu p14 p11 p7
   let p16:=nn (fun hu=>k33 p15 p2 hu)
   let p17:=fun hu=>k333 p16 hu
   let p18:=nn (fun hu=>k58 hu p11 p17)
   let p19:=fun hu=>k262 p18 hu
   let p20:=nn (fun hu=>k71 p19 hu p5)
   let p21:=fun hu=>k280 hu p20
   let p22:=fun hu=>k300 hu p16
   let p23:=nn (fun hu=>k30 hu p21 p22)
   let p24:=fun hu=>k304 hu p6
   let p25:=fun hu=>k154 hu a0
   let p26:=fun hu=>k463 hu p21 p9 p24 p12 p8 p25
   let p27:=nn (fun hu=>k66 hu p1 p26)
   k92 p23 p27
  have k465:c 49 ≠ 1 → c 49 ≠ 2 → c 14 ≠ 0 → c 5 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k64 hu a0 a1)
   let p1:=fun hu=>k95 hu p0
   let p2:=fun hu=>k416 hu a0 a2 a4
   k6 p1 a3 p2
  have k466:c 42 = 2 → c 0 ≠ 2 → c 45 ≠ 0 → c 26 ≠ 1 → c 9 ≠ 0 → c 14 ≠ 0 → c 5 ≠ 1 → c 16 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k448 a0 hu a7 a6 a5)
   let p1:=fun hu=>k258 p0 hu
   let p2:=fun hu=>k464 hu a8
   let p3:=fun hu=>k384 hu
   let p4:=nn (fun hu=>k73 p2 hu p3)
   let p5:=fun hu=>k256 hu p4
   let p6:=nn (fun hu=>k59 a2 p5 hu)
   let p7:=fun hu=>k153 hu p6
   let p8:=nn (fun hu=>k58 hu p1 p7)
   let p9:=fun hu=>k262 p8 hu
   let p10:=fun hu=>k307 a0 hu
   let p11:=nn (fun hu=>k71 p9 hu p10)
   let p12:=fun hu=>k280 hu p11
   let p13:=fun hu=>k55 hu a0
   let p14:=fun hu=>k461 hu a7 a1 p13 a6 a5 a2 a4
   let p15:=fun hu=>k462 hu p14 p1 a2
   let p16:=nn (fun hu=>k33 p15 a3 hu)
   let p17:=fun hu=>k300 hu p16
   let p18:=nn (fun hu=>k30 hu p12 p17)
   let p19:=fun hu=>k129 p16 hu
   let p20:=nn (fun hu=>k465 hu p19 a5 a6 a8)
   let p21:=fun hu=>k163 p20 hu
   let p22:=fun hu=>k304 hu a0
   let p23:=fun hu=>k291 hu p20
   let p24:=nn (fun hu=>k49 hu p23 a8)
   let p25:=fun hu=>k197 hu p24
   let p26:=fun hu=>k463 hu p12 a7 p22 a1 a4 p25
   let p27:=nn (fun hu=>k66 hu p21 p26)
   k92 p18 p27
  have k467:c 26 = 2 → c 42 ≠ 2 → c 0 ≠ 2 → c 9 ≠ 0 → c 14 ≠ 0 → c 5 ≠ 1 → c 16 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k465 hu p0 a4 a5 a7)
   let p2:=fun hu=>k163 p1 hu
   let p3:=fun hu=>k291 hu p1
   let p4:=nn (fun hu=>k49 hu p3 a7)
   let p5:=fun hu=>k197 hu p4
   let p6:=fun hu=>k457 hu a6 a1 a5 a4 a3 p5
   let p7:=nn (fun hu=>k66 hu p2 p6)
   let p8:=fun hu=>k245 hu p7
   let p9:=fun hu=>k455 hu a6 a1 p2 a5 a4 a3 p5
   let p10:=nn (fun hu=>k54 hu p9 a1)
   let p11:=fun hu=>k216 hu p10
   let p12:=nn (fun hu=>k2 p11 hu a2)
   let p13:=fun hu=>k253 p12 hu
   let p14:=nn (fun hu=>k12 p8 p13 hu)
   let p15:=fun hu=>k302 hu p10
   let p16:=fun hu=>k92 hu p7
   let p17:=fun hu=>k300 hu a0
   let p18:=nn (fun hu=>k30 p16 hu p17)
   let p19:=fun hu=>k90 hu p18
   let p20:=nn (fun hu=>k27 p15 p19 hu)
   k161 p14 p20
  have k468:c 49 = 1 → c 42 ≠ 2 → c 0 ≠ 2 → c 45 = 2 → c 26 ≠ 1 → c 9 ≠ 0 → c 14 ≠ 0 → c 5 ≠ 1 → c 16 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=fun hu=>k291 hu a0
   let p2:=nn (fun hu=>k49 hu p1 a9)
   let p3:=fun hu=>k197 hu p2
   let p4:=fun hu=>k457 hu a8 a1 a7 a6 a5 p3
   let p5:=nn (fun hu=>k66 hu p0 p4)
   let p6:=fun hu=>k245 hu p5
   let p7:=fun hu=>k455 hu a8 a1 p0 a7 a6 a5 p3
   let p8:=nn (fun hu=>k54 hu p7 a1)
   let p9:=fun hu=>k216 hu p8
   let p10:=nn (fun hu=>k2 p9 hu a2)
   let p11:=fun hu=>k253 p10 hu
   let p12:=nn (fun hu=>k12 p6 p11 hu)
   let p13:=fun hu=>k302 hu p8
   let p14:=fun hu=>k467 hu a1 a2 a5 a6 a7 a8 a9
   let p15:=nn (fun hu=>k33 hu a4 p14)
   let p16:=fun hu=>k298 hu p15
   let p17:=nn (fun hu=>k456 a3 a1 p0 a4 a7 a6 hu a5 p3)
   let p18:=fun hu=>k281 hu p17
   let p19:=nn (fun hu=>k30 p16 hu p18)
   let p20:=fun hu=>k90 hu p19
   let p21:=nn (fun hu=>k27 p13 p20 hu)
   k161 p12 p21
  have k469:c 0 ≠ 2 → c 45 ≠ 0 → c 26 ≠ 1 → c 9 ≠ 0 → c 14 ≠ 0 → c 5 ≠ 1 → c 16 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k466 hu a0 a1 a2 a3 a4 a5 a6 a7
   let p1:=fun hu=>k467 hu p0 a0 a3 a4 a5 a6 a7
   let p2:=nn (fun hu=>k33 hu a2 p1)
   let p3:=fun hu=>k131 p2 hu
   let p4:=fun hu=>k464 hu a7
   let p5:=fun hu=>k384 hu
   let p6:=nn (fun hu=>k73 p4 hu p5)
   let p7:=fun hu=>k256 hu p6
   let p8:=nn (fun hu=>k59 a1 p7 hu)
   let p9:=fun hu=>k468 hu p0 a0 p8 a2 a3 a4 a5 a6 a7
   let p10:=nn (fun hu=>k414 a6 p9 hu a5 a4 a7)
   let p11:=fun hu=>k21 hu p10
   let p12:=nn (fun hu=>k449 a6 a0 hu p1 p3 p11 a5 a4 a1 a3)
   let p13:=fun hu=>k178 hu p8
   let p14:=nn (fun hu=>k462 p2 p13 hu a1)
   let p15:=fun hu=>k263 p14 hu
   let p16:=fun hu=>k127 p2 hu
   let p17:=nn (fun hu=>k64 p16 p9 hu)
   let p18:=fun hu=>k164 p17 hu
   let p19:=nn (fun hu=>k418 p9 a6 a5 a4 p18 p0 hu a3 a7)
   let p20:=fun hu=>k281 p19 hu
   let p21:=nn (fun hu=>k71 hu p15 p20)
   k305 p12 p21
  have k470:c 45 ≠ 0 → c 9 ≠ 0 → c 16 ≠ 2 → c 49 ≠ 1 → c 37 ≠ 2 → c 14 ≠ 0 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k414 a2 a3 hu a6 a5 a4)
   let p1:=fun hu=>k416 hu a3 a5 a4
   let p2:=nn (fun hu=>k6 hu a6 p1)
   let p3:=fun hu=>k270 p2 hu
   let p4:=fun hu=>k464 hu a4
   let p5:=fun hu=>k384 hu
   let p6:=nn (fun hu=>k73 p4 hu p5)
   let p7:=fun hu=>k256 hu p6
   let p8:=nn (fun hu=>k59 a0 p7 hu)
   let p9:=fun hu=>k178 hu p8
   let p10:=nn (fun hu=>k42 p3 hu p9)
   let p11:=fun hu=>k132 hu p10
   let p12:=nn (fun hu=>k469 hu a0 p11 a1 a5 a6 a2 a4)
   let p13:=fun hu=>k82 p12 hu
   let p14:=nn (fun hu=>k406 p0 p13 hu a1)
   let p15:=fun hu=>k171 hu p14
   let p16:=fun hu=>k254 p12 hu
   let p17:=nn (fun hu=>k12 hu p15 p16)
   let p18:=fun hu=>k159 p17 hu
   let p19:=nn (fun hu=>k465 a3 hu a5 a6 a4)
   let p20:=fun hu=>k164 p19 hu
   let p21:=fun hu=>k218 p12 hu
   let p22:=nn (fun hu=>k418 a3 a2 a6 a5 p20 p21 hu a1 a4)
   let p23:=fun hu=>k91 hu p22
   let p24:=nn (fun hu=>k27 p18 hu p23)
   let p25:=fun hu=>k129 hu p19
   let p26:=nn (fun hu=>k33 hu p11 p25)
   let p27:=nn (fun hu=>k462 p26 p9 hu a0)
   let p28:=fun hu=>k263 p27 hu
   let p29:=fun hu=>k281 p22 hu
   let p30:=nn (fun hu=>k71 hu p28 p29)
   let p31:=fun hu=>k305 hu p30
   let p32:=nn (fun hu=>k54 p31 hu p21)
   k303 p24 p32
  have k471:c 42 = 0 → c 54 ≠ 2 → c 39 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 a0 hu
   let p1:=nn (fun hu=>k71 p0 hu a1)
   let p2:=fun hu=>k263 hu p1
   let p3:=fun hu=>k267 hu a0
   let p4:=nn (fun hu=>k51 p3 a2 hu)
   let p5:=fun hu=>k259 p4 hu
   k58 a3 p2 p5
  have k472:c 9 ≠ 0 → c 16 ≠ 2 → c 49 ≠ 1 → c 37 ≠ 2 → c 14 ≠ 0 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k414 a1 a2 hu a5 a4 a3)
   let p1:=fun hu=>k114 p0 hu
   let p2:=nn (fun hu=>k465 a2 hu a4 a5 a3)
   let p3:=fun hu=>k164 p2 hu
   let p4:=nn (fun hu=>k470 hu a0 a1 a2 a3 a4 a5)
   let p5:=fun hu=>k85 p4 hu
   let p6:=fun hu=>k387 hu
   let p7:=nn (fun hu=>k63 p5 hu p6)
   let p8:=fun hu=>k244 hu p7
   let p9:=fun hu=>k448 hu p8 a1 a5 a4
   let p10:=nn (fun hu=>k418 a2 a1 a5 a4 p3 p9 hu a0 a3)
   let p11:=fun hu=>k281 p10 hu
   let p12:=fun hu=>k151 hu p4
   let p13:=fun hu=>k471 hu p11 p8 p12
   let p14:=nn (fun hu=>k54 p13 hu p9)
   let p15:=fun hu=>k405 hu p14 a5 a4
   let p16:=nn (fun hu=>k52 hu p1 p15)
   let p17:=fun hu=>k80 hu p16
   let p18:=fun hu=>k217 hu p14
   let p19:=nn (fun hu=>k2 p17 p18 hu)
   let p20:=fun hu=>k303 hu p14
   let p21:=fun hu=>k91 hu p10
   let p22:=nn (fun hu=>k27 hu p20 p21)
   let p23:=fun hu=>k159 hu p22
   let p24:=nn (fun hu=>k406 p0 p15 hu a0)
   let p25:=fun hu=>k171 hu p24
   let p26:=nn (fun hu=>k12 p23 p25 hu)
   k254 p19 p26
  have k473:c 10 = 1 → c 34 ≠ 0 → c 23 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=nn (fun hu=>k66 hu p0 a3)
   let p2:=fun hu=>k237 hu p1
   let p3:=fun hu=>k171 a0 hu
   let p4:=nn (fun hu=>k45 a1 p3 hu)
   let p5:=fun hu=>k275 hu p4
   k29 p2 a2 p5
  have k474:c 34 ≠ 0 → c 23 ≠ 1 → c 40 ≠ 2 → c 10 ≠ 0 → c 0 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k473 hu a0 a1 a5
   let p1:=nn (fun hu=>k12 a3 p0 hu)
   let p2:=fun hu=>k254 hu p1
   let p3:=nn (fun hu=>k2 hu a4 p2)
   let p4:=fun hu=>k80 p3 hu
   let p5:=fun hu=>k172 p1 hu
   let p6:=nn (fun hu=>k45 a0 hu p5)
   let p7:=fun hu=>k249 p6 hu
   k52 p4 p7 a2
  have k475:c 55 = 1 → c 40 ≠ 2 → c 14 ≠ 0 → c 5 ≠ 1 → c 10 ≠ 0 → c 20 ≠ 1 → c 0 ≠ 1 → c 2 ≠ 1 → c 50 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k155 hu a0
   let p1:=nn (fun hu=>k474 hu p0 a1 a4 a6 a8)
   let p2:=fun hu=>k191 hu p1
   let p3:=fun hu=>k195 hu a0
   let p4:=nn (fun hu=>k11 p2 p3 hu)
   let p5:=fun hu=>k46 p1 hu
   let p6:=fun hu=>k406 hu a1 p5 p2
   let p7:=nn (fun hu=>k407 hu p6 a7 a3 a2)
   k140 p4 p7
  have k476:c 41 = 1 → c 32 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k402 hu
   let p1:=fun hu=>k180 hu a0
   let p2:=nn (fun hu=>k38 p0 p1 hu)
   let p3:=fun hu=>k166 hu a0
   let p4:=nn (fun hu=>k390 a1 hu p3)
   k310 p2 p4
  have k477:c 32 = 2 → c 51 ≠ 0 → c 3 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k476 hu a0
   let p1:=fun hu=>k229 a2 hu
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k165 hu p2
   let p4:=fun hu=>k112 hu a0
   let p5:=nn (fun hu=>k19 p3 hu p4)
   let p6:=fun hu=>k75 p5 hu
   let p7:=fun hu=>k213 hu p2
   let p8:=fun hu=>k339 hu
   let p9:=fun hu=>k147 a2 hu
   let p10:=nn (fun hu=>k28 p8 hu p9)
   let p11:=fun hu=>k224 hu p10
   let p12:=nn (fun hu=>k13 p7 p11 hu)
   let p13:=fun hu=>k124 p12 hu
   k68 a1 p6 p13
  have k478:c 32 = 0 → c 47 ≠ 2 → c 51 ≠ 0 → c 3 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 hu
   let p1:=fun hu=>k147 a3 hu
   let p2:=nn (fun hu=>k28 p0 hu p1)
   let p3:=fun hu=>k224 hu p2
   let p4:=fun hu=>k276 a0 hu
   let p5:=nn (fun hu=>k62 p4 hu a1)
   let p6:=fun hu=>k315 p5 hu
   let p7:=nn (fun hu=>k68 a2 p6 hu)
   let p8:=fun hu=>k124 hu p7
   let p9:=nn (fun hu=>k13 hu p3 p8)
   let p10:=fun hu=>k213 p9 hu
   let p11:=fun hu=>k110 hu a0
   let p12:=fun hu=>k76 hu p7
   let p13:=nn (fun hu=>k19 p11 hu p12)
   let p14:=fun hu=>k166 p13 hu
   let p15:=fun hu=>k229 a3 hu
   k53 p10 p14 p15
  have k479:c 47 ≠ 2 → c 51 ≠ 0 → c 3 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k478 hu a0 a1 a2
   let p1:=fun hu=>k477 hu a1 a2
   let p2:=nn (fun hu=>k40 p0 hu p1)
   let p3:=fun hu=>k277 p2 hu
   let p4:=nn (fun hu=>k62 hu p3 a0)
   let p5:=fun hu=>k292 p4 hu
   let p6:=fun hu=>k334 hu
   let p7:=fun hu=>k342 hu
   let p8:=fun hu=>k130 hu p2
   let p9:=nn (fun hu=>k32 p7 p8 hu)
   let p10:=fun hu=>k150 p9 hu
   k70 p5 p6 p10
  have k480:c 17 ≠ 1 → c 51 ≠ 0 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k401 hu
   let p1:=fun hu=>k184 hu a2
   let p2:=nn (fun hu=>k23 hu a0 p1)
   let p3:=fun hu=>k107 p2 hu
   let p4:=fun hu=>k383 hu
   let p5:=nn (fun hu=>k26 p3 hu p4)
   let p6:=fun hu=>k295 hu p5
   let p7:=nn (fun hu=>k361 a2 a1 hu a0)
   let p8:=nn (fun hu=>k357 p7 hu a0)
   let p9:=fun hu=>k201 hu p8
   k3 p0 p6 p9
  have k481:c 51 ≠ 0 → c 3 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k479 hu a0 a1)
   let p1:=nn (fun hu=>k480 hu a0 p0)
   let p2:=fun hu=>k477 hu a0 a1
   k388 p1 p2
  have k482:c 3 = 2 → False :=fun a0=>
   let p0:=fun hu=>k401 hu
   let p1:=nn (fun hu=>k481 hu a0)
   let p2:=fun hu=>k339 hu
   let p3:=fun hu=>k147 a0 hu
   let p4:=nn (fun hu=>k28 p2 hu p3)
   let p5:=fun hu=>k224 hu p4
   let p6:=nn (fun hu=>k351 p1 p5 hu)
   let p7:=fun hu=>k314 hu p1
   let p8:=fun hu=>k396 hu p7
   let p9:=nn (fun hu=>k357 p6 hu p8)
   let p10:=fun hu=>k201 hu p9
   let p11:=nn (fun hu=>k3 p0 hu p10)
   let p12:=fun hu=>k145 p6 hu
   let p13:=nn (fun hu=>k23 hu p8 p12)
   let p14:=fun hu=>k107 p13 hu
   let p15:=fun hu=>k383 hu
   let p16:=nn (fun hu=>k26 p14 hu p15)
   k295 p11 p16
  have k483:c 3 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k403 hu
   let p1:=fun hu=>k482 hu
   k5 p0 a0 p1
  have k484:c 27 = 1 → False :=fun a0=>
   let p0:=fun hu=>k301 hu a0
   k483 p0
  have k485:c 27 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k337 hu
   let p1:=fun hu=>k484 hu
   k34 p0 p1 a0
  have k486:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k116 hu a0
   k485 p0
  have k487:c 55 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k464 a0 hu)
   k486 p0
  have k488:c 55 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k487 hu
   let p1:=fun hu=>k384 hu
   k73 p0 a0 p1
  have k489:c 23 = 1 → False :=fun a0=>
   let p0:=fun hu=>k155 a0 hu
   k488 p0
  have k490:c 9 = 1 → False :=fun a0=>
   let p0:=fun hu=>k195 a0 hu
   k488 p0
  have k491:c 45 = 1 → False :=fun a0=>
   let p0:=fun hu=>k256 a0 hu
   k488 p0
  have k492:c 14 = 0 → c 5 ≠ 1 → c 42 = 1 → c 10 ≠ 0 → c 24 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k260 a0 hu
   let p1:=fun hu=>k486 hu
   let p2:=nn (fun hu=>k49 p0 hu p1)
   let p3:=fun hu=>k291 p2 hu
   let p4:=fun hu=>k188 hu a0
   let p5:=nn (fun hu=>k6 p4 a1 hu)
   let p6:=fun hu=>k97 p5 hu
   let p7:=nn (fun hu=>k64 hu p3 p6)
   let p8:=fun hu=>k162 p7 hu
   let p9:=fun hu=>k94 a4 hu
   let p10:=nn (fun hu=>k66 p8 hu p9)
   let p11:=fun hu=>k31 hu a4
   let p12:=fun hu=>k246 hu p10
   let p13:=nn (fun hu=>k12 a3 p12 hu)
   let p14:=fun hu=>k172 p13 hu
   let p15:=fun hu=>k78 hu a2
   let p16:=fun hu=>k235 a2 hu
   let p17:=fun hu=>k320 hu a0
   let p18:=fun hu=>k281 a4 hu
   let p19:=fun hu=>k127 hu p7
   let p20:=fun hu=>k300 a4 hu
   let p21:=nn (fun hu=>k33 p19 hu p20)
   let p22:=fun hu=>k132 p21 hu
   let p23:=fun hu=>k272 p5 hu
   let p24:=nn (fun hu=>k42 hu p22 p23)
   let p25:=fun hu=>k176 p24 hu
   let p26:=fun hu=>k221 hu p24
   k434 p10 p11 p14 p3 p15 p16 p17 p4 p18 p25 p26
  have k493:c 5 ≠ 1 → c 42 = 1 → c 10 ≠ 0 → c 24 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k488 hu)
   let p1:=fun hu=>k492 hu a0 a1 a2 a3
   let p2:=fun hu=>k405 hu a1 a0 p1
   let p3:=fun hu=>k303 hu a1
   let p4:=fun hu=>k217 hu a1
   let p5:=fun hu=>k78 hu a1
   let p6:=fun hu=>k94 a3 hu
   let p7:=fun hu=>k56 a1 hu
   k475 p0 p2 p1 a0 a2 p3 p4 p5 p6 p7
  have k494:c 45 ≠ 0 → c 49 ≠ 1 → c 5 ≠ 0 → c 44 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k433 hu a3 a4 a1 a2 a0)
   let p1:=fun hu=>k491 hu
   let p2:=nn (fun hu=>k59 a0 p1 hu)
   k153 p0 p2
  have k495:c 42 = 1 → c 10 ≠ 0 → c 24 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k490 hu
   let p1:=nn (fun hu=>k493 hu a0 a1 a2)
   let p2:=fun hu=>k96 p1 hu
   let p3:=fun hu=>k7 hu p1
   let p4:=fun hu=>k306 a0 hu
   let p5:=fun hu=>k281 a2 hu
   let p6:=nn (fun hu=>k71 hu p4 p5)
   let p7:=fun hu=>k262 hu p6
   let p8:=fun hu=>k300 a2 hu
   let p9:=nn (fun hu=>k494 hu p2 p3 p7 p8)
   let p10:=fun hu=>k176 hu p9
   let p11:=fun hu=>k271 p1 hu
   let p12:=nn (fun hu=>k42 p10 p11 hu)
   let p13:=fun hu=>k223 hu p12
   let p14:=nn (fun hu=>k11 hu p0 p13)
   let p15:=fun hu=>k138 p14 hu
   let p16:=fun hu=>k203 p1 hu
   let p17:=nn (fun hu=>k20 p15 p16 hu)
   let p18:=fun hu=>k191 p14 hu
   let p19:=fun hu=>k489 hu
   let p20:=fun hu=>k217 hu a0
   let p21:=fun hu=>k94 a2 hu
   let p22:=nn (fun hu=>k474 p18 p19 hu a1 p20 p21)
   k115 p17 p22
  have k496:c 10 ≠ 0 → c 40 ≠ 2 → c 7 ≠ 2 → c 34 ≠ 0 → c 42 ≠ 0 → c 52 ≠ 1 → c 24 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k495 hu a0 a6
   let p1:=nn (fun hu=>k54 a4 p0 hu)
   let p2:=fun hu=>k236 p1 hu
   let p3:=nn (fun hu=>k69 hu a5 p2)
   let p4:=fun hu=>k125 hu p3
   let p5:=fun hu=>k385 hu
   let p6:=nn (fun hu=>k35 p4 hu p5)
   let p7:=fun hu=>k136 hu p6
   let p8:=fun hu=>k79 hu p1
   let p9:=nn (fun hu=>k4 hu p7 p8)
   let p10:=fun hu=>k205 p9 hu
   let p11:=fun hu=>k489 hu
   let p12:=fun hu=>k94 a6 hu
   let p13:=nn (fun hu=>k474 a3 p11 a1 a0 hu p12)
   let p14:=fun hu=>k81 p13 hu
   let p15:=nn (fun hu=>k52 hu p14 a1)
   let p16:=fun hu=>k230 hu p15
   let p17:=fun hu=>k121 hu p1
   let p18:=nn (fun hu=>k14 p16 hu p17)
   let p19:=fun hu=>k102 hu p18
   k9 p10 p19 a2
  have k497:c 45 = 0 → c 5 = 1 → c 24 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k85 a0 hu
   let p1:=fun hu=>k387 hu
   let p2:=nn (fun hu=>k63 p0 hu p1)
   let p3:=fun hu=>k169 p2 hu
   let p4:=fun hu=>k281 a2 hu
   let p5:=fun hu=>k244 hu p2
   let p6:=fun hu=>k151 hu a0
   let p7:=fun hu=>k471 hu p4 p5 p6
   let p8:=fun hu=>k490 hu
   let p9:=fun hu=>k176 hu a0
   let p10:=fun hu=>k271 a1 hu
   let p11:=nn (fun hu=>k42 p9 p10 hu)
   let p12:=fun hu=>k223 hu p11
   let p13:=nn (fun hu=>k11 hu p8 p12)
   let p14:=fun hu=>k138 p13 hu
   let p15:=fun hu=>k203 a1 hu
   let p16:=nn (fun hu=>k20 p14 p15 hu)
   let p17:=fun hu=>k115 p16 hu
   let p18:=fun hu=>k106 hu p16
   let p19:=fun hu=>k191 p13 hu
   let p20:=nn (fun hu=>k496 hu p17 p18 p19 p7 p3 a2)
   let p21:=fun hu=>k159 p20 hu
   let p22:=fun hu=>k91 hu a2
   let p23:=nn (fun hu=>k27 p21 hu p22)
   let p24:=fun hu=>k303 p23 hu
   let p25:=nn (fun hu=>k54 p7 p24 hu)
   let p26:=fun hu=>k236 p25 hu
   let p27:=nn (fun hu=>k69 hu p3 p26)
   let p28:=fun hu=>k125 hu p27
   let p29:=fun hu=>k385 hu
   let p30:=nn (fun hu=>k35 p28 hu p29)
   let p31:=fun hu=>k136 hu p30
   let p32:=fun hu=>k79 hu p25
   let p33:=nn (fun hu=>k4 hu p31 p32)
   let p34:=fun hu=>k205 p33 hu
   let p35:=fun hu=>k252 hu p20
   let p36:=fun hu=>k218 hu p25
   let p37:=nn (fun hu=>k2 p35 hu p36)
   let p38:=fun hu=>k81 p37 hu
   let p39:=nn (fun hu=>k52 hu p38 p17)
   let p40:=fun hu=>k230 hu p39
   let p41:=fun hu=>k121 hu p25
   let p42:=nn (fun hu=>k14 p40 hu p41)
   let p43:=fun hu=>k102 hu p42
   k9 p34 p43 p18
  have k498:c 2 = 1 → c 7 ≠ 0 → c 14 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k136 a0 hu
   let p1:=fun hu=>k385 hu
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k87 hu p2
   let p4:=fun hu=>k206 a0 hu
   let p5:=nn (fun hu=>k9 a1 p4 hu)
   let p6:=fun hu=>k322 p5 hu
   k16 p3 a2 p6
  have k499:c 42 ≠ 2 → c 5 = 1 → c 24 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k497 hu a1 a2
   let p1:=fun hu=>k491 hu
   let p2:=nn (fun hu=>k59 p0 p1 hu)
   let p3:=fun hu=>k153 hu p2
   let p4:=fun hu=>k300 a2 hu
   let p5:=fun hu=>k96 a1 hu
   let p6:=fun hu=>k7 hu a1
   let p7:=nn (fun hu=>k433 p3 hu p4 p5 p6 p0)
   let p8:=fun hu=>k262 p7 hu
   let p9:=fun hu=>k281 a2 hu
   let p10:=nn (fun hu=>k71 p8 hu p9)
   let p11:=fun hu=>k306 hu p10
   let p12:=nn (fun hu=>k54 hu p11 a0)
   let p13:=fun hu=>k31 hu a2
   let p14:=fun hu=>k271 a1 hu
   let p15:=fun hu=>k178 hu p2
   let p16:=nn (fun hu=>k42 hu p14 p15)
   let p17:=fun hu=>k221 hu p16
   let p18:=fun hu=>k490 hu
   let p19:=nn (fun hu=>k11 p17 p18 hu)
   let p20:=fun hu=>k193 p19 hu
   let p21:=fun hu=>k203 a1 hu
   let p22:=fun hu=>k140 p19 hu
   let p23:=nn (fun hu=>k20 hu p21 p22)
   let p24:=fun hu=>k104 hu p23
   let p25:=nn (fun hu=>k435 p12 a0 p13 p20 hu p24 p9 p17)
   let p26:=fun hu=>k189 a1 hu
   k498 p25 p24 p26
  have k500:c 5 = 1 → c 24 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k499 hu a0 a1)
   let p1:=fun hu=>k300 a1 hu
   let p2:=fun hu=>k96 a0 hu
   let p3:=fun hu=>k7 hu a0
   let p4:=fun hu=>k497 hu a0 a1
   let p5:=nn (fun hu=>k432 p0 p1 p2 hu p3 p4)
   let p6:=fun hu=>k126 hu p5
   let p7:=fun hu=>k385 hu
   let p8:=nn (fun hu=>k35 hu p6 p7)
   let p9:=fun hu=>k135 hu p8
   let p10:=fun hu=>k79 hu p0
   let p11:=nn (fun hu=>k4 p9 hu p10)
   let p12:=fun hu=>k203 a0 hu
   let p13:=fun hu=>k271 a0 hu
   let p14:=fun hu=>k491 hu
   let p15:=nn (fun hu=>k59 p4 p14 hu)
   let p16:=fun hu=>k178 hu p15
   let p17:=nn (fun hu=>k42 hu p13 p16)
   let p18:=fun hu=>k221 hu p17
   let p19:=fun hu=>k490 hu
   let p20:=nn (fun hu=>k11 p18 p19 hu)
   let p21:=fun hu=>k140 p20 hu
   let p22:=nn (fun hu=>k20 hu p12 p21)
   let p23:=fun hu=>k104 hu p22
   let p24:=fun hu=>k189 a0 hu
   k498 p11 p23 p24
  have k501:c 42 = 2 → c 14 ≠ 2 → c 33 ≠ 2 → c 2 ≠ 1 → c 24 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k79 hu a0
   let p1:=nn (fun hu=>k4 hu a3 p0)
   let p2:=fun hu=>k135 p1 hu
   let p3:=fun hu=>k385 hu
   let p4:=nn (fun hu=>k35 p2 hu p3)
   let p5:=fun hu=>k88 hu p4
   let p6:=nn (fun hu=>k16 hu p5 a1)
   let p7:=fun hu=>k260 p6 hu
   let p8:=fun hu=>k486 hu
   let p9:=nn (fun hu=>k49 p7 hu p8)
   let p10:=fun hu=>k291 p9 hu
   let p11:=fun hu=>k188 hu p6
   let p12:=fun hu=>k500 hu a4
   let p13:=nn (fun hu=>k6 p11 p12 hu)
   let p14:=fun hu=>k97 p13 hu
   let p15:=nn (fun hu=>k64 hu p10 p14)
   let p16:=fun hu=>k127 hu p15
   let p17:=fun hu=>k300 a4 hu
   let p18:=nn (fun hu=>k33 p16 hu p17)
   let p19:=fun hu=>k126 p4 hu
   let p20:=nn (fun hu=>k432 a0 p17 p10 p19 p11 hu)
   let p21:=fun hu=>k176 hu p20
   let p22:=nn (fun hu=>k42 p21 hu a2)
   k132 p18 p22
  have k502:c 9 ≠ 0 → c 7 ≠ 0 → c 2 ≠ 1 → c 24 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k490 hu
   let p1:=nn (fun hu=>k11 a0 p0 hu)
   let p2:=fun hu=>k140 p1 hu
   let p3:=fun hu=>k500 hu a3
   let p4:=fun hu=>k404 hu a1 p2 p3
   let p5:=fun hu=>k223 p1 hu
   let p6:=fun hu=>k501 hu p4 p5 a2 a3
   let p7:=fun hu=>k31 hu a3
   let p8:=fun hu=>k193 p1 hu
   let p9:=fun hu=>k281 a3 hu
   let p10:=fun hu=>k435 hu p6 p7 p8 a2 a1 p9 a0
   let p11:=fun hu=>k427 hu p8 a2 a1 p6 a0
   let p12:=fun hu=>k495 hu p11 a3
   k54 p10 p12 p6
  have k503:c 42 = 1 → c 24 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k495 a0 hu a1)
   let p1:=fun hu=>k303 hu a0
   let p2:=fun hu=>k91 hu a1
   let p3:=nn (fun hu=>k27 hu p1 p2)
   k159 p0 p3
  have k504:c 33 ≠ 2 → c 42 = 0 → c 33 ≠ 0 → c 24 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k42 a2 hu a0)
   let p1:=fun hu=>k132 hu p0
   let p2:=fun hu=>k300 a3 hu
   let p3:=nn (fun hu=>k33 hu p1 p2)
   let p4:=fun hu=>k305 a1 hu
   let p5:=fun hu=>k281 a3 hu
   let p6:=nn (fun hu=>k71 p4 hu p5)
   let p7:=fun hu=>k263 hu p6
   let p8:=nn (fun hu=>k462 p3 a0 p7 hu)
   let p9:=fun hu=>k85 p8 hu
   let p10:=fun hu=>k331 p3 hu
   let p11:=nn (fun hu=>k471 a1 p5 hu p10)
   let p12:=fun hu=>k244 p11 hu
   let p13:=fun hu=>k387 hu
   k63 p9 p12 p13
  have k505:c 42 = 0 → c 33 ≠ 0 → c 24 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k281 a2 hu
   let p1:=fun hu=>k491 hu
   let p2:=nn (fun hu=>k504 hu a0 a1 a2)
   let p3:=fun hu=>k178 p2 hu
   let p4:=nn (fun hu=>k59 hu p1 p3)
   let p5:=fun hu=>k151 hu p4
   let p6:=nn (fun hu=>k471 a0 p0 hu p5)
   let p7:=fun hu=>k85 p4 hu
   let p8:=fun hu=>k387 hu
   let p9:=nn (fun hu=>k63 p7 hu p8)
   k244 p6 p9
  have k506:c 14 ≠ 0 → c 52 ≠ 1 → c 14 ≠ 1 → c 42 ≠ 0 → c 34 ≠ 0 → c 7 ≠ 0 → c 24 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k16 a0 a2 hu)
   let p1:=fun hu=>k500 hu a6
   let p2:=nn (fun hu=>k404 p0 a5 hu p1)
   let p3:=fun hu=>k115 p2 hu
   let p4:=fun hu=>k322 hu p0
   let p5:=nn (fun hu=>k496 hu p3 p4 a4 a3 a1 a6)
   let p6:=fun hu=>k252 hu p5
   let p7:=nn (fun hu=>k9 a5 hu p4)
   let p8:=fun hu=>k102 p7 hu
   let p9:=fun hu=>k503 hu a6
   let p10:=nn (fun hu=>k54 a3 p9 hu)
   let p11:=fun hu=>k121 hu p10
   let p12:=nn (fun hu=>k14 hu p8 p11)
   let p13:=fun hu=>k230 p12 hu
   let p14:=nn (fun hu=>k52 p13 hu p3)
   let p15:=fun hu=>k81 hu p14
   let p16:=fun hu=>k218 hu p10
   k2 p6 p15 p16
  have k507:c 7 ≠ 0 → c 2 ≠ 1 → c 24 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k502 hu a0 a1 a2)
   let p1:=fun hu=>k221 p0 hu
   let p2:=fun hu=>k505 hu p1 a2
   let p3:=fun hu=>k503 hu a2
   let p4:=nn (fun hu=>k54 p2 p3 hu)
   let p5:=fun hu=>k79 hu p4
   let p6:=nn (fun hu=>k4 hu a1 p5)
   let p7:=fun hu=>k135 p6 hu
   let p8:=fun hu=>k385 hu
   let p9:=nn (fun hu=>k35 p7 hu p8)
   let p10:=fun hu=>k126 p9 hu
   let p11:=fun hu=>k88 hu p9
   let p12:=fun hu=>k191 p0 hu
   let p13:=nn (fun hu=>k506 hu p10 p11 p2 p12 a0 a2)
   let p14:=fun hu=>k188 hu p13
   let p15:=fun hu=>k500 hu a2
   let p16:=nn (fun hu=>k6 p14 p15 hu)
   let p17:=fun hu=>k18 p13 hu
   let p18:=nn (fun hu=>k501 p4 p17 hu a1 a2)
   k272 p16 p18
  have k508:c 2 ≠ 1 → c 24 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k503 hu a1
   let p1:=nn (fun hu=>k507 hu a0 a1)
   let p2:=fun hu=>k205 hu p1
   let p3:=nn (fun hu=>k4 p2 a0 hu)
   let p4:=fun hu=>k79 p3 hu
   let p5:=nn (fun hu=>k54 hu p0 p4)
   let p6:=nn (fun hu=>k505 p5 hu a1)
   let p7:=fun hu=>k131 hu p6
   let p8:=fun hu=>k300 a1 hu
   let p9:=nn (fun hu=>k33 p7 hu p8)
   let p10:=fun hu=>k221 hu p6
   let p11:=fun hu=>k43 p6 hu
   let p12:=fun hu=>k500 hu a1
   let p13:=fun hu=>k408 hu p11 p12 p10
   let p14:=fun hu=>k486 hu
   let p15:=fun hu=>k320 p1 hu
   let p16:=nn (fun hu=>k472 p10 p13 hu p14 p15 p12)
   k128 p9 p16
  have k509:c 33 = 0 → c 24 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k270 hu a0
   let p1:=fun hu=>k500 hu a1
   let p2:=nn (fun hu=>k6 p0 p1 hu)
   let p3:=fun hu=>k131 hu a0
   let p4:=fun hu=>k300 a1 hu
   let p5:=nn (fun hu=>k33 p3 hu p4)
   let p6:=fun hu=>k128 p5 hu
   let p7:=fun hu=>k486 hu
   let p8:=nn (fun hu=>k416 p2 p6 hu p7)
   let p9:=nn (fun hu=>k508 hu a1)
   let p10:=fun hu=>k136 p9 hu
   let p11:=fun hu=>k385 hu
   let p12:=nn (fun hu=>k35 hu p10 p11)
   k87 p8 p12
  have k510:c 24 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k508 hu a0)
   let p1:=fun hu=>k136 p0 hu
   let p2:=fun hu=>k385 hu
   let p3:=nn (fun hu=>k35 hu p1 p2)
   let p4:=fun hu=>k125 p3 hu
   let p5:=fun hu=>k509 hu a0
   let p6:=fun hu=>k505 hu p5 a0
   let p7:=fun hu=>k503 hu a0
   let p8:=nn (fun hu=>k54 p6 p7 hu)
   let p9:=fun hu=>k236 p8 hu
   let p10:=nn (fun hu=>k69 p4 hu p9)
   let p11:=fun hu=>k169 hu p10
   let p12:=fun hu=>k387 hu
   let p13:=nn (fun hu=>k63 hu p11 p12)
   let p14:=fun hu=>k85 hu p13
   let p15:=fun hu=>k491 hu
   let p16:=nn (fun hu=>k59 p14 p15 hu)
   let p17:=fun hu=>k178 hu p16
   let p18:=fun hu=>k243 hu p13
   let p19:=fun hu=>k269 hu p8
   let p20:=nn (fun hu=>k51 p18 hu p19)
   let p21:=fun hu=>k258 p20 hu
   let p22:=fun hu=>k462 hu p17 p21 p14
   let p23:=fun hu=>k300 a0 hu
   let p24:=nn (fun hu=>k33 p22 hu p23)
   let p25:=nn (fun hu=>k42 p5 hu p17)
   k132 p24 p25
  have k511:c 42 = 2 → c 14 ≠ 0 → c 33 = 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k218 hu a0
   let p1:=fun hu=>k132 hu a2
   let p2:=fun hu=>k271 hu a2
   let p3:=fun hu=>k44 a2 hu
   let p4:=fun hu=>k408 hu p3 p2 a3
   let p5:=fun hu=>k486 hu
   let p6:=nn (fun hu=>k469 p0 hu p1 a3 a1 p2 p4 p5)
   let p7:=nn (fun hu=>k448 a0 hu p4 p2 a1)
   let p8:=fun hu=>k244 p7 hu
   let p9:=fun hu=>k387 hu
   let p10:=nn (fun hu=>k63 hu p8 p9)
   k85 p6 p10
  have k512:c 14 ≠ 0 → c 33 = 1 → c 9 ≠ 0 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k511 hu a0 a1 a2
   let p1:=nn (fun hu=>k54 a3 hu p0)
   let p2:=fun hu=>k44 a1 hu
   let p3:=fun hu=>k271 hu a1
   let p4:=fun hu=>k408 hu p2 p3 a2
   let p5:=fun hu=>k486 hu
   let p6:=nn (fun hu=>k472 a2 p4 hu p5 a0 p3)
   let p7:=fun hu=>k163 p6 hu
   let p8:=nn (fun hu=>k455 p1 p4 p0 p7 p3 a0 a2 hu)
   let p9:=fun hu=>k291 hu p6
   let p10:=nn (fun hu=>k49 hu p9 p5)
   k197 p8 p10
  have k513:c 50 = 2 → c 10 ≠ 0 → c 49 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k489 hu
   let p1:=fun hu=>k239 hu a0
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k273 p2 hu
   let p4:=fun hu=>k247 hu a0
   let p5:=nn (fun hu=>k12 a1 hu p4)
   let p6:=fun hu=>k171 p5 hu
   k45 p3 p6 a3
  have k514:c 42 ≠ 2 → c 50 ≠ 0 → c 49 ≠ 1 → c 2 ≠ 1 → c 7 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k490 hu
   let p1:=nn (fun hu=>k11 a5 p0 hu)
   let p2:=fun hu=>k193 p1 hu
   let p3:=fun hu=>k427 hu p2 a3 a4 a0 a5
   let p4:=fun hu=>k513 hu p3 a2 p2
   let p5:=nn (fun hu=>k66 a1 hu p4)
   let p6:=fun hu=>k246 hu p5
   let p7:=nn (fun hu=>k430 a0 p6 hu p2 a3 a4 a5)
   let p8:=fun hu=>k93 hu p5
   let p9:=fun hu=>k508 a3 hu
   let p10:=nn (fun hu=>k30 hu p8 p9)
   k89 p7 p10
  have k515:c 33 = 1 → c 9 ≠ 0 → c 42 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k512 hu a0 a1 a2)
   let p1:=fun hu=>k260 p0 hu
   let p2:=fun hu=>k486 hu
   let p3:=nn (fun hu=>k49 p1 hu p2)
   let p4:=fun hu=>k291 p3 hu
   let p5:=fun hu=>k188 hu p0
   let p6:=fun hu=>k271 hu a0
   let p7:=nn (fun hu=>k6 p5 p6 hu)
   let p8:=fun hu=>k97 p7 hu
   let p9:=nn (fun hu=>k64 hu p4 p8)
   let p10:=fun hu=>k162 p9 hu
   let p11:=fun hu=>k87 p0 hu
   let p12:=fun hu=>k385 hu
   let p13:=nn (fun hu=>k35 p11 hu p12)
   let p14:=fun hu=>k126 p13 hu
   let p15:=fun hu=>k320 hu p0
   let p16:=fun hu=>k17 p0 hu
   let p17:=fun hu=>k498 hu p15 p16
   let p18:=nn (fun hu=>k514 hu p10 p4 p17 p15 a1)
   let p19:=fun hu=>k236 p18 hu
   let p20:=nn (fun hu=>k69 hu p14 p19)
   let p21:=fun hu=>k168 hu p20
   let p22:=fun hu=>k387 hu
   let p23:=nn (fun hu=>k63 p21 hu p22)
   let p24:=fun hu=>k244 hu p23
   let p25:=fun hu=>k269 hu p18
   let p26:=nn (fun hu=>k51 hu p24 p25)
   let p27:=fun hu=>k257 p26 hu
   let p28:=fun hu=>k127 hu p9
   let p29:=fun hu=>k132 hu a0
   let p30:=nn (fun hu=>k33 p28 p29 hu)
   let p31:=fun hu=>k333 p30 hu
   let p32:=nn (fun hu=>k58 p27 hu p31)
   let p33:=fun hu=>k263 p32 hu
   let p34:=fun hu=>k307 p18 hu
   let p35:=nn (fun hu=>k71 hu p33 p34)
   let p36:=fun hu=>k279 hu p35
   let p37:=fun hu=>k510 hu
   let p38:=nn (fun hu=>k30 p36 hu p37)
   let p39:=fun hu=>k93 p38 hu
   let p40:=nn (fun hu=>k66 p10 p39 hu)
   let p41:=fun hu=>k90 hu p38
   let p42:=fun hu=>k304 hu p18
   let p43:=nn (fun hu=>k27 hu p41 p42)
   let p44:=fun hu=>k159 hu p43
   let p45:=fun hu=>k222 hu a0
   let p46:=nn (fun hu=>k11 a1 p45 hu)
   let p47:=fun hu=>k193 p46 hu
   k513 p40 p44 p4 p47
  have k516:c 52 ≠ 1 → c 50 ≠ 1 → c 49 ≠ 1 → c 42 = 2 → c 5 ≠ 0 → c 45 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k236 a3 hu
   let p1:=nn (fun hu=>k69 hu a0 p0)
   let p2:=fun hu=>k168 hu p1
   let p3:=fun hu=>k387 hu
   let p4:=nn (fun hu=>k63 p2 hu p3)
   let p5:=fun hu=>k244 hu p4
   let p6:=fun hu=>k269 hu a3
   let p7:=nn (fun hu=>k51 hu p5 p6)
   let p8:=fun hu=>k257 p7 hu
   let p9:=fun hu=>k491 hu
   let p10:=nn (fun hu=>k59 a5 p9 hu)
   let p11:=fun hu=>k153 hu p10
   let p12:=nn (fun hu=>k58 p8 hu p11)
   let p13:=fun hu=>k263 p12 hu
   let p14:=fun hu=>k307 a3 hu
   let p15:=nn (fun hu=>k71 hu p13 p14)
   let p16:=fun hu=>k279 hu p15
   let p17:=nn (fun hu=>k432 a3 hu a2 a0 a4 a5)
   let p18:=fun hu=>k129 p17 hu
   let p19:=nn (fun hu=>k64 hu a2 p18)
   let p20:=fun hu=>k162 p19 hu
   let p21:=nn (fun hu=>k66 p20 a1 hu)
   let p22:=nn (fun hu=>k513 p21 hu a2 a6)
   let p23:=fun hu=>k159 p22 hu
   let p24:=fun hu=>k304 hu a3
   let p25:=nn (fun hu=>k27 p23 hu p24)
   let p26:=fun hu=>k90 p25 hu
   let p27:=fun hu=>k510 hu
   k30 p16 p26 p27
  have k517:c 28 = 0 → c 14 ≠ 1 → c 49 ≠ 1 → c 2 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k135 hu a0
   let p1:=nn (fun hu=>k4 p0 hu a3)
   let p2:=nn (fun hu=>k498 p1 hu a1)
   let p3:=fun hu=>k104 p2 hu
   let p4:=fun hu=>k490 hu
   let p5:=nn (fun hu=>k11 a4 p4 hu)
   let p6:=fun hu=>k140 p5 hu
   let p7:=fun hu=>k486 hu
   let p8:=fun hu=>k87 hu a0
   let p9:=nn (fun hu=>k472 a4 p6 a2 p7 p8 hu)
   let p10:=fun hu=>k203 p9 hu
   k20 p3 p10 p6
  have k518:c 28 = 1 → c 49 ≠ 1 → c 42 = 2 → c 5 ≠ 0 → c 45 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k126 a0 hu
   let p1:=fun hu=>k490 hu
   let p2:=nn (fun hu=>k11 a5 p1 hu)
   let p3:=fun hu=>k193 p2 hu
   let p4:=nn (fun hu=>k516 p0 hu a1 a2 a3 a4 p3)
   let p5:=fun hu=>k67 p4 hu
   let p6:=fun hu=>k136 hu a0
   let p7:=fun hu=>k79 hu a2
   let p8:=nn (fun hu=>k4 hu p6 p7)
   let p9:=fun hu=>k205 p8 hu
   let p10:=fun hu=>k307 a2 hu
   let p11:=fun hu=>k431 hu p3 p5 p6 p0 p9 p10 a4 a5
   k434 p4 p11 p3 a1 p6 p0 p9 a3 p10 a4 a5
  have k519:c 49 ≠ 1 → c 42 = 2 → c 5 ≠ 0 → c 45 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k490 hu
   let p1:=nn (fun hu=>k11 a4 p0 hu)
   let p2:=fun hu=>k140 p1 hu
   let p3:=fun hu=>k486 hu
   let p4:=fun hu=>k518 hu a0 a1 a2 a3 a4
   let p5:=fun hu=>k385 hu
   let p6:=nn (fun hu=>k35 hu p4 p5)
   let p7:=fun hu=>k87 hu p6
   let p8:=nn (fun hu=>k472 a4 p2 a0 p3 p7 hu)
   let p9:=fun hu=>k79 hu a1
   let p10:=nn (fun hu=>k517 p6 hu a0 p9 a4)
   k189 p8 p10
  have k520:c 42 = 2 → c 5 ≠ 0 → c 45 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k218 hu a0
   let p1:=nn (fun hu=>k519 hu a0 a1 a2 a3)
   let p2:=fun hu=>k128 hu p1
   let p3:=fun hu=>k96 hu p1
   let p4:=fun hu=>k490 hu
   let p5:=nn (fun hu=>k11 a3 p4 hu)
   let p6:=fun hu=>k140 p5 hu
   let p7:=fun hu=>k486 hu
   let p8:=nn (fun hu=>k469 p0 a2 p2 a3 hu p3 p6 p7)
   let p9:=fun hu=>k291 hu p1
   let p10:=nn (fun hu=>k49 hu p9 p7)
   k260 p8 p10
  have k521:c 49 = 1 → c 42 = 1 → c 42 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k490 hu
   let p1:=nn (fun hu=>k11 a3 p0 hu)
   let p2:=fun hu=>k140 p1 hu
   let p3:=fun hu=>k163 a0 hu
   let p4:=fun hu=>k96 hu a0
   let p5:=fun hu=>k291 hu a0
   let p6:=fun hu=>k486 hu
   let p7:=nn (fun hu=>k49 hu p5 p6)
   let p8:=fun hu=>k260 hu p7
   let p9:=fun hu=>k197 hu p7
   k455 a1 p2 a2 p3 p4 p8 a3 p9
  have k522:c 7 ≠ 0 → c 49 ≠ 1 → c 2 ≠ 1 → c 5 ≠ 0 → c 45 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k520 hu a3 a4 a5
   let p1:=nn (fun hu=>k514 p0 hu a1 a2 a0 a5)
   let p2:=fun hu=>k490 hu
   let p3:=nn (fun hu=>k11 a5 p2 hu)
   let p4:=fun hu=>k193 p3 hu
   let p5:=fun hu=>k427 hu p4 a2 a0 p0 a5
   let p6:=fun hu=>k513 hu p5 a1 p4
   let p7:=fun hu=>k508 a2 hu
   let p8:=fun hu=>k491 hu
   let p9:=nn (fun hu=>k59 a4 p8 hu)
   let p10:=fun hu=>k153 hu p9
   k428 p1 a1 a3 p6 p7 p10 a4
  have k523:c 9 ≠ 0 → c 42 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k490 hu
   let p1:=nn (fun hu=>k11 a0 p0 hu)
   let p2:=fun hu=>k140 p1 hu
   let p3:=fun hu=>k515 hu a0 a1
   let p4:=fun hu=>k223 p1 hu
   let p5:=nn (fun hu=>k42 hu p3 p4)
   let p6:=fun hu=>k270 hu p5
   let p7:=fun hu=>k176 p5 hu
   let p8:=fun hu=>k520 hu p6 p7 a0
   let p9:=nn (fun hu=>k54 a1 hu p8)
   let p10:=fun hu=>k521 hu p9 p8 a0
   let p11:=fun hu=>k486 hu
   let p12:=fun hu=>k78 hu p9
   let p13:=nn (fun hu=>k522 hu p10 p12 p6 p7 a0)
   let p14:=fun hu=>k320 p13 hu
   let p15:=nn (fun hu=>k472 a0 p2 p10 p11 p14 hu)
   let p16:=fun hu=>k104 p13 hu
   let p17:=nn (fun hu=>k20 p16 hu p2)
   k203 p15 p17
  have k524:c 5 = 2 → c 49 ≠ 1 → c 0 ≠ 1 → c 12 ≠ 1 → c 2 ≠ 1 → c 42 ≠ 2 → c 9 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k204 a0 hu
   let p1:=fun hu=>k486 hu
   let p2:=nn (fun hu=>k416 a0 a1 hu p1)
   let p3:=fun hu=>k320 hu p2
   let p4:=fun hu=>k426 hu p0 a4 p3 a5
   let p5:=fun hu=>k138 a6 hu
   let p6:=nn (fun hu=>k20 p5 hu p0)
   let p7:=fun hu=>k114 p6 hu
   let p8:=nn (fun hu=>k52 p4 p7 hu)
   let p9:=fun hu=>k82 hu p8
   let p10:=nn (fun hu=>k2 hu a2 p9)
   let p11:=fun hu=>k252 p10 hu
   let p12:=fun hu=>k191 a6 hu
   let p13:=fun hu=>k250 hu p8
   let p14:=nn (fun hu=>k45 p12 hu p13)
   let p15:=fun hu=>k171 hu p14
   let p16:=nn (fun hu=>k12 p11 p15 hu)
   let p17:=nn (fun hu=>k422 p16 a3 p4 hu a5)
   let p18:=fun hu=>k97 a0 hu
   let p19:=nn (fun hu=>k64 hu a1 p18)
   let p20:=fun hu=>k162 p19 hu
   let p21:=fun hu=>k513 hu p11 a1 p13
   let p22:=nn (fun hu=>k66 p20 hu p21)
   let p23:=fun hu=>k93 hu p22
   let p24:=fun hu=>k508 a4 hu
   let p25:=nn (fun hu=>k30 hu p23 p24)
   k89 p17 p25
  have k525:c 24 = 0 → c 33 = 2 → c 54 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k491 hu
   let p1:=fun hu=>k178 a1 hu
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k151 hu p2
   let p4:=fun hu=>k298 a0 hu
   let p5:=fun hu=>k133 hu a1
   let p6:=nn (fun hu=>k33 p4 hu p5)
   let p7:=fun hu=>k332 p6 hu
   let p8:=fun hu=>k279 a0 hu
   let p9:=nn (fun hu=>k71 p8 a2 hu)
   let p10:=fun hu=>k264 hu p9
   k58 p3 p7 p10
  have k526:c 5 = 1 → c 49 ≠ 1 → c 42 = 1 → c 9 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k191 a3 hu
   let p1:=fun hu=>k489 hu
   let p2:=fun hu=>k138 a3 hu
   let p3:=fun hu=>k203 a0 hu
   let p4:=nn (fun hu=>k20 p2 p3 hu)
   let p5:=fun hu=>k115 p4 hu
   let p6:=fun hu=>k217 hu a2
   let p7:=fun hu=>k221 a3 hu
   let p8:=fun hu=>k271 a0 hu
   let p9:=nn (fun hu=>k42 p7 p8 hu)
   let p10:=fun hu=>k306 a2 hu
   let p11:=fun hu=>k525 hu p9 p10
   let p12:=fun hu=>k500 a0 hu
   let p13:=nn (fun hu=>k30 p11 hu p12)
   let p14:=fun hu=>k299 p13 hu
   let p15:=fun hu=>k133 hu p9
   let p16:=nn (fun hu=>k33 hu p14 p15)
   let p17:=fun hu=>k127 p16 hu
   let p18:=nn (fun hu=>k64 p17 a1 hu)
   let p19:=fun hu=>k164 p18 hu
   let p20:=nn (fun hu=>k474 p0 p1 p5 hu p6 p19)
   let p21:=fun hu=>k93 p13 hu
   let p22:=nn (fun hu=>k66 hu p21 p19)
   k245 p20 p22
  have k527:c 49 ≠ 1 → c 42 = 1 → c 42 ≠ 2 → c 9 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k191 a3 hu
   let p1:=fun hu=>k489 hu
   let p2:=fun hu=>k526 hu a0 a1 a3
   let p3:=fun hu=>k217 hu a1
   let p4:=fun hu=>k120 hu a1
   let p5:=fun hu=>k78 hu a1
   let p6:=fun hu=>k524 hu a0 p3 p4 p5 a2 a3
   let p7:=nn (fun hu=>k6 hu p2 p6)
   let p8:=fun hu=>k188 p7 hu
   let p9:=fun hu=>k405 hu a1 p2 p8
   let p10:=fun hu=>k486 hu
   let p11:=nn (fun hu=>k465 a0 hu p8 p2 p10)
   let p12:=fun hu=>k164 p11 hu
   let p13:=nn (fun hu=>k474 p0 p1 p9 hu p3 p12)
   let p14:=fun hu=>k245 p13 hu
   let p15:=nn (fun hu=>k66 p14 hu p12)
   let p16:=fun hu=>k93 hu p15
   let p17:=fun hu=>k503 a1 hu
   let p18:=nn (fun hu=>k30 hu p16 p17)
   let p19:=fun hu=>k298 p18 hu
   let p20:=fun hu=>k129 hu p11
   let p21:=nn (fun hu=>k33 p19 hu p20)
   let p22:=fun hu=>k221 a3 hu
   let p23:=fun hu=>k306 a1 hu
   let p24:=fun hu=>k525 p18 hu p23
   let p25:=nn (fun hu=>k42 p22 hu p24)
   k132 p21 p25
  have k528:c 42 ≠ 2 → c 42 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k523 hu a1)
   let p1:=fun hu=>k191 p0 hu
   let p2:=fun hu=>k489 hu
   let p3:=nn (fun hu=>k54 a1 hu a0)
   let p4:=nn (fun hu=>k527 hu p3 a0 p0)
   let p5:=fun hu=>k96 hu p4
   let p6:=fun hu=>k291 hu p4
   let p7:=fun hu=>k486 hu
   let p8:=nn (fun hu=>k49 hu p6 p7)
   let p9:=fun hu=>k260 hu p8
   let p10:=fun hu=>k405 hu p3 p5 p9
   let p11:=fun hu=>k217 hu p3
   let p12:=fun hu=>k197 hu p8
   let p13:=nn (fun hu=>k29 p12 p2 hu)
   let p14:=fun hu=>k239 p13 hu
   let p15:=nn (fun hu=>k474 p1 p2 p10 hu p11 p14)
   let p16:=fun hu=>k163 p4 hu
   let p17:=nn (fun hu=>k66 hu p16 p14)
   k245 p15 p17
  have k529:c 2 = 0 → c 7 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k135 a0 hu
   let p1:=fun hu=>k385 hu
   let p2:=nn (fun hu=>k35 p0 hu p1)
   let p3:=fun hu=>k88 hu p2
   let p4:=fun hu=>k205 a0 hu
   let p5:=nn (fun hu=>k9 p4 a1 hu)
   let p6:=fun hu=>k322 p5 hu
   k16 a2 p3 p6
  have k530:c 48 = 0 → c 44 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k243 hu a0
   let p1:=nn (fun hu=>k51 p0 hu a2)
   let p2:=fun hu=>k258 p1 hu
   let p3:=fun hu=>k85 hu a0
   let p4:=fun hu=>k491 hu
   let p5:=nn (fun hu=>k59 p3 p4 hu)
   let p6:=fun hu=>k153 hu p5
   k58 a1 p2 p6
  have k531:c 49 = 1 → c 42 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=fun hu=>k291 hu a0
   let p2:=fun hu=>k486 hu
   let p3:=nn (fun hu=>k49 hu p1 p2)
   let p4:=fun hu=>k197 hu p3
   let p5:=fun hu=>k489 hu
   let p6:=nn (fun hu=>k29 p4 p5 hu)
   let p7:=fun hu=>k239 p6 hu
   let p8:=nn (fun hu=>k66 hu p0 p7)
   let p9:=fun hu=>k92 hu p8
   let p10:=fun hu=>k510 hu
   let p11:=nn (fun hu=>k30 p9 hu p10)
   let p12:=fun hu=>k280 p11 hu
   let p13:=nn (fun hu=>k528 hu a1)
   let p14:=fun hu=>k307 p13 hu
   let p15:=nn (fun hu=>k71 hu p12 p14)
   let p16:=fun hu=>k262 hu p15
   let p17:=fun hu=>k269 hu p13
   let p18:=fun hu=>k530 hu p16 p17
   let p19:=fun hu=>k387 hu
   let p20:=nn (fun hu=>k63 p18 hu p19)
   let p21:=fun hu=>k169 p20 hu
   let p22:=fun hu=>k236 p13 hu
   let p23:=nn (fun hu=>k69 hu p21 p22)
   let p24:=fun hu=>k125 hu p23
   let p25:=fun hu=>k385 hu
   let p26:=nn (fun hu=>k35 p24 hu p25)
   let p27:=fun hu=>k136 hu p26
   let p28:=fun hu=>k79 hu p13
   let p29:=nn (fun hu=>k4 hu p27 p28)
   let p30:=nn (fun hu=>k523 hu a1)
   let p31:=fun hu=>k191 p30 hu
   let p32:=fun hu=>k275 p6 hu
   let p33:=nn (fun hu=>k45 p31 hu p32)
   let p34:=fun hu=>k249 p33 hu
   let p35:=fun hu=>k244 hu p20
   let p36:=fun hu=>k96 hu a0
   let p37:=fun hu=>k260 hu p3
   let p38:=nn (fun hu=>k448 p13 p35 hu p36 p37)
   let p39:=fun hu=>k115 p38 hu
   let p40:=nn (fun hu=>k52 hu p34 p39)
   let p41:=fun hu=>k230 hu p40
   let p42:=fun hu=>k121 hu p13
   let p43:=nn (fun hu=>k14 p41 hu p42)
   let p44:=fun hu=>k102 hu p43
   k529 p29 p44 p37
  have k532:c 14 ≠ 0 → c 24 = 1 → c 2 = 0 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k531 hu a3
   let p1:=nn (fun hu=>k523 hu a3)
   let p2:=fun hu=>k191 p1 hu
   let p3:=fun hu=>k489 hu
   let p4:=fun hu=>k138 p1 hu
   let p5:=nn (fun hu=>k529 a2 hu a0)
   let p6:=fun hu=>k105 p5 hu
   let p7:=nn (fun hu=>k20 p4 p6 hu)
   let p8:=fun hu=>k115 p7 hu
   let p9:=fun hu=>k90 hu a1
   let p10:=nn (fun hu=>k528 hu a3)
   let p11:=fun hu=>k304 hu p10
   let p12:=nn (fun hu=>k27 hu p9 p11)
   let p13:=fun hu=>k159 hu p12
   let p14:=fun hu=>k102 p5 hu
   let p15:=fun hu=>k121 hu p10
   let p16:=nn (fun hu=>k14 hu p14 p15)
   let p17:=fun hu=>k230 p16 hu
   let p18:=nn (fun hu=>k52 p17 hu p8)
   let p19:=fun hu=>k81 hu p18
   let p20:=nn (fun hu=>k474 p2 p3 p8 p13 p19 hu)
   let p21:=fun hu=>k164 hu p20
   let p22:=nn (fun hu=>k64 hu p0 p21)
   let p23:=fun hu=>k127 hu p22
   let p24:=fun hu=>k299 a1 hu
   let p25:=nn (fun hu=>k33 p23 p24 hu)
   let p26:=fun hu=>k221 p1 hu
   let p27:=fun hu=>k486 hu
   let p28:=nn (fun hu=>k465 p0 p21 a0 hu p27)
   let p29:=fun hu=>k271 p28 hu
   let p30:=nn (fun hu=>k42 p26 p29 hu)
   k133 p25 p30
  have k533:c 16 = 2 → c 40 ≠ 0 → c 5 ≠ 0 → c 10 ≠ 0 → c 26 ≠ 1 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k523 hu a5)
   let p1:=fun hu=>k221 p0 hu
   let p2:=fun hu=>k204 hu a0
   let p3:=nn (fun hu=>k6 a2 hu p2)
   let p4:=fun hu=>k271 p3 hu
   let p5:=nn (fun hu=>k42 p1 p4 hu)
   let p6:=fun hu=>k133 hu p5
   let p7:=nn (fun hu=>k33 hu a4 p6)
   let p8:=fun hu=>k531 hu a5
   let p9:=fun hu=>k191 p0 hu
   let p10:=fun hu=>k489 hu
   let p11:=fun hu=>k115 a0 hu
   let p12:=nn (fun hu=>k52 a1 hu p11)
   let p13:=fun hu=>k81 hu p12
   let p14:=nn (fun hu=>k474 p9 p10 p11 a3 p13 hu)
   let p15:=fun hu=>k164 hu p14
   let p16:=nn (fun hu=>k64 hu p8 p15)
   k127 p7 p16
  have k534:c 40 ≠ 0 → c 5 ≠ 0 → c 10 ≠ 0 → c 26 ≠ 1 → c 50 ≠ 1 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k531 hu a5
   let p1:=nn (fun hu=>k523 hu a5)
   let p2:=fun hu=>k138 p1 hu
   let p3:=fun hu=>k533 hu a0 a1 a2 a3 a5
   let p4:=nn (fun hu=>k20 p2 hu p3)
   let p5:=fun hu=>k203 hu p4
   let p6:=nn (fun hu=>k6 a1 p5 hu)
   let p7:=fun hu=>k97 p6 hu
   let p8:=nn (fun hu=>k64 hu p0 p7)
   let p9:=fun hu=>k114 p4 hu
   let p10:=nn (fun hu=>k52 a0 p9 hu)
   let p11:=fun hu=>k250 hu p10
   let p12:=fun hu=>k513 hu a2 p0 p11
   let p13:=nn (fun hu=>k66 hu a4 p12)
   k162 p8 p13
  have k535:c 24 = 1 → c 2 = 0 → c 42 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k532 hu a0 a1 a2)
   let p1:=fun hu=>k188 hu p0
   let p2:=nn (fun hu=>k523 hu a2)
   let p3:=fun hu=>k138 p2 hu
   let p4:=fun hu=>k205 a1 hu
   let p5:=fun hu=>k90 hu a0
   let p6:=nn (fun hu=>k528 hu a2)
   let p7:=fun hu=>k304 hu p6
   let p8:=nn (fun hu=>k27 hu p5 p7)
   let p9:=fun hu=>k159 hu p8
   let p10:=fun hu=>k299 a0 hu
   let p11:=fun hu=>k93 a0 hu
   let p12:=nn (fun hu=>k534 hu p1 p9 p10 p11 a2)
   let p13:=fun hu=>k230 hu p12
   let p14:=fun hu=>k121 hu p6
   let p15:=nn (fun hu=>k14 p13 hu p14)
   let p16:=fun hu=>k102 hu p15
   let p17:=nn (fun hu=>k9 p4 p16 hu)
   let p18:=fun hu=>k106 p17 hu
   let p19:=nn (fun hu=>k20 p3 hu p18)
   let p20:=fun hu=>k203 hu p19
   let p21:=nn (fun hu=>k6 p1 p20 hu)
   let p22:=fun hu=>k80 hu p12
   let p23:=fun hu=>k218 hu p6
   let p24:=nn (fun hu=>k2 p22 hu p23)
   let p25:=fun hu=>k253 p24 hu
   let p26:=nn (fun hu=>k12 p9 p25 hu)
   let p27:=fun hu=>k247 p26 hu
   let p28:=nn (fun hu=>k66 hu p11 p27)
   let p29:=fun hu=>k162 hu p28
   let p30:=fun hu=>k531 hu a2
   let p31:=nn (fun hu=>k64 p29 p30 hu)
   k97 p21 p31
  have k536:c 40 = 1 → c 10 ≠ 1 → c 42 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k81 hu a0
   let p1:=nn (fun hu=>k528 hu a2)
   let p2:=fun hu=>k218 hu p1
   let p3:=nn (fun hu=>k2 hu p0 p2)
   let p4:=fun hu=>k252 p3 hu
   let p5:=nn (fun hu=>k523 hu a2)
   let p6:=fun hu=>k191 p5 hu
   let p7:=fun hu=>k249 hu a0
   let p8:=nn (fun hu=>k45 p6 p7 hu)
   let p9:=fun hu=>k172 hu p8
   k12 p4 a1 p9
  have k537:c 16 = 1 → c 5 ≠ 2 → c 2 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k203 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a1)
   let p2:=fun hu=>k105 hu a0
   let p3:=nn (fun hu=>k529 a2 p2 hu)
   k188 p1 p3
  have k538:c 44 ≠ 0 → c 42 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k528 hu a1)
   let p1:=fun hu=>k269 hu p0
   let p2:=fun hu=>k530 hu a0 p1
   let p3:=fun hu=>k387 hu
   let p4:=nn (fun hu=>k63 p2 hu p3)
   let p5:=fun hu=>k169 p4 hu
   let p6:=fun hu=>k236 p0 hu
   let p7:=nn (fun hu=>k69 hu p5 p6)
   let p8:=fun hu=>k125 hu p7
   let p9:=fun hu=>k385 hu
   let p10:=nn (fun hu=>k35 p8 hu p9)
   let p11:=fun hu=>k136 hu p10
   let p12:=fun hu=>k79 hu p0
   let p13:=nn (fun hu=>k4 hu p11 p12)
   let p14:=fun hu=>k535 hu p13 a1
   let p15:=fun hu=>k510 hu
   let p16:=nn (fun hu=>k30 hu p14 p15)
   let p17:=fun hu=>k89 hu p16
   let p18:=fun hu=>k304 hu p0
   let p19:=nn (fun hu=>k27 p17 hu p18)
   let p20:=fun hu=>k160 hu p19
   let p21:=fun hu=>k536 hu p20 a1
   let p22:=nn (fun hu=>k523 hu a1)
   let p23:=fun hu=>k138 p22 hu
   let p24:=fun hu=>k221 p22 hu
   let p25:=fun hu=>k298 p16 hu
   let p26:=fun hu=>k279 p16 hu
   let p27:=fun hu=>k307 p0 hu
   let p28:=nn (fun hu=>k71 p26 hu p27)
   let p29:=fun hu=>k263 hu p28
   let p30:=nn (fun hu=>k58 a0 p29 hu)
   let p31:=fun hu=>k333 hu p30
   let p32:=nn (fun hu=>k33 p25 hu p31)
   let p33:=fun hu=>k132 p32 hu
   let p34:=nn (fun hu=>k42 p24 p33 hu)
   let p35:=fun hu=>k272 hu p34
   let p36:=fun hu=>k537 hu p35 p13
   let p37:=nn (fun hu=>k20 p23 p36 hu)
   let p38:=fun hu=>k115 p37 hu
   let p39:=nn (fun hu=>k52 hu p21 p38)
   let p40:=fun hu=>k230 hu p39
   let p41:=fun hu=>k205 p13 hu
   let p42:=fun hu=>k106 hu p37
   let p43:=nn (fun hu=>k9 p41 hu p42)
   let p44:=fun hu=>k102 p43 hu
   let p45:=fun hu=>k121 hu p0
   k14 p40 p44 p45
  have k539:c 42 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k531 hu a0
   let p1:=nn (fun hu=>k538 hu a0)
   let p2:=fun hu=>k331 hu p1
   let p3:=nn (fun hu=>k523 hu a0)
   let p4:=fun hu=>k221 p3 hu
   let p5:=fun hu=>k151 p1 hu
   let p6:=fun hu=>k491 hu
   let p7:=nn (fun hu=>k59 p5 p6 hu)
   let p8:=fun hu=>k178 hu p7
   let p9:=nn (fun hu=>k42 p4 hu p8)
   let p10:=fun hu=>k132 hu p9
   let p11:=nn (fun hu=>k33 p2 p10 hu)
   let p12:=fun hu=>k129 p11 hu
   let p13:=fun hu=>k271 hu p9
   let p14:=fun hu=>k486 hu
   let p15:=nn (fun hu=>k465 p0 p12 hu p13 p14)
   let p16:=fun hu=>k257 hu p1
   let p17:=nn (fun hu=>k528 hu a0)
   let p18:=fun hu=>k269 hu p17
   let p19:=nn (fun hu=>k51 p16 hu p18)
   let p20:=fun hu=>k244 p19 hu
   let p21:=fun hu=>k387 hu
   let p22:=nn (fun hu=>k63 hu p20 p21)
   let p23:=fun hu=>k168 p22 hu
   let p24:=fun hu=>k236 p17 hu
   let p25:=nn (fun hu=>k69 p23 hu p24)
   let p26:=fun hu=>k126 hu p25
   let p27:=fun hu=>k385 hu
   let p28:=nn (fun hu=>k35 hu p26 p27)
   k87 p15 p28
  have k540:c 42 = 2 → False :=fun a0=>
   let p0:=fun hu=>k55 hu a0
   k539 p0
  have k541:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k77 a0 hu
   k539 p0
  have k542:c 0 = 0 → False :=fun a0=>
   let p0:=fun hu=>k216 a0 hu
   k539 p0
  have k543:c 20 = 0 → False :=fun a0=>
   let p0:=fun hu=>k302 a0 hu
   k539 p0
  have k544:c 24 = 0 → c 49 ≠ 0 → c 26 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k298 a0 hu
   let p1:=nn (fun hu=>k33 p0 a2 hu)
   let p2:=fun hu=>k129 p1 hu
   let p3:=nn (fun hu=>k64 a1 hu p2)
   let p4:=fun hu=>k291 hu p3
   let p5:=fun hu=>k486 hu
   let p6:=nn (fun hu=>k49 hu p4 p5)
   let p7:=fun hu=>k197 hu p6
   let p8:=fun hu=>k489 hu
   let p9:=fun hu=>k92 a0 hu
   let p10:=fun hu=>k163 p3 hu
   let p11:=nn (fun hu=>k66 p9 p10 hu)
   let p12:=fun hu=>k239 hu p11
   k29 p7 p8 p12
  have k545:c 50 ≠ 2 → c 24 = 1 → c 34 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k93 a1 hu
   let p1:=nn (fun hu=>k66 hu p0 a0)
   let p2:=fun hu=>k245 hu p1
   let p3:=fun hu=>k489 hu
   let p4:=fun hu=>k473 hu a2 p3 a0
   let p5:=fun hu=>k543 hu
   let p6:=fun hu=>k90 hu a1
   let p7:=nn (fun hu=>k27 p5 p6 hu)
   let p8:=fun hu=>k161 hu p7
   k12 p2 p4 p8
  have k546:c 33 = 1 → c 16 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k489 hu
   let p1:=fun hu=>k271 hu a0
   let p2:=fun hu=>k204 hu a1
   let p3:=nn (fun hu=>k6 hu p1 p2)
   let p4:=fun hu=>k95 p3 hu
   let p5:=fun hu=>k132 hu a0
   let p6:=fun hu=>k544 hu p4 p5
   let p7:=fun hu=>k510 hu
   let p8:=nn (fun hu=>k30 p6 hu p7)
   let p9:=fun hu=>k44 a0 hu
   let p10:=nn (fun hu=>k408 a1 p9 p1 hu)
   let p11:=fun hu=>k191 p10 hu
   let p12:=nn (fun hu=>k545 hu p8 p11)
   let p13:=fun hu=>k239 hu p12
   let p14:=nn (fun hu=>k29 hu p0 p13)
   let p15:=fun hu=>k197 p14 hu
   let p16:=fun hu=>k164 hu p12
   let p17:=fun hu=>k188 p3 hu
   let p18:=fun hu=>k486 hu
   let p19:=nn (fun hu=>k465 hu p16 p17 p1 p18)
   let p20:=fun hu=>k291 hu p19
   k49 p15 p20 p18
  have k547:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k489 hu
   let p1:=fun hu=>k490 hu
   let p2:=fun hu=>k140 hu a0
   let p3:=nn (fun hu=>k11 hu p1 p2)
   let p4:=fun hu=>k221 p3 hu
   let p5:=fun hu=>k546 hu a0
   let p6:=nn (fun hu=>k42 p4 p5 hu)
   let p7:=nn (fun hu=>k539 hu)
   let p8:=fun hu=>k491 hu
   let p9:=fun hu=>k178 p6 hu
   let p10:=nn (fun hu=>k59 hu p8 p9)
   let p11:=fun hu=>k85 p10 hu
   let p12:=fun hu=>k387 hu
   let p13:=nn (fun hu=>k63 p11 hu p12)
   let p14:=fun hu=>k244 hu p13
   let p15:=fun hu=>k151 hu p10
   let p16:=nn (fun hu=>k471 p7 hu p14 p15)
   let p17:=fun hu=>k72 hu p16
   let p18:=fun hu=>k525 hu p6 p17
   let p19:=fun hu=>k510 hu
   let p20:=nn (fun hu=>k30 p18 hu p19)
   let p21:=fun hu=>k191 p3 hu
   let p22:=nn (fun hu=>k545 hu p20 p21)
   let p23:=fun hu=>k239 hu p22
   let p24:=nn (fun hu=>k29 hu p0 p23)
   let p25:=fun hu=>k197 p24 hu
   let p26:=fun hu=>k299 p20 hu
   let p27:=fun hu=>k133 hu p6
   let p28:=nn (fun hu=>k33 hu p26 p27)
   let p29:=fun hu=>k127 p28 hu
   let p30:=fun hu=>k164 hu p22
   let p31:=nn (fun hu=>k64 p29 hu p30)
   let p32:=fun hu=>k291 hu p31
   let p33:=fun hu=>k486 hu
   k49 p25 p32 p33
  have k548:c 7 ≠ 0 → c 10 = 0 → c 9 ≠ 0 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k490 hu
   let p1:=nn (fun hu=>k11 a2 p0 hu)
   let p2:=fun hu=>k193 p1 hu
   let p3:=fun hu=>k498 hu a0 a3
   let p4:=fun hu=>k540 hu
   k427 a1 p2 p3 a0 p4 a2
  have k549:c 9 ≠ 0 → c 50 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k489 hu
   let p1:=fun hu=>k239 hu a1
   let p2:=nn (fun hu=>k29 hu p0 p1)
   let p3:=fun hu=>k197 p2 hu
   let p4:=fun hu=>k486 hu
   let p5:=nn (fun hu=>k49 p3 hu p4)
   let p6:=fun hu=>k291 p5 hu
   let p7:=fun hu=>k164 hu a1
   let p8:=fun hu=>k490 hu
   let p9:=nn (fun hu=>k11 a0 p8 hu)
   let p10:=fun hu=>k193 p9 hu
   let p11:=nn (fun hu=>k513 a1 hu p6 p10)
   let p12:=fun hu=>k261 hu p5
   let p13:=nn (fun hu=>k548 hu p11 a0 p12)
   let p14:=fun hu=>k320 p13 hu
   let p15:=nn (fun hu=>k465 p6 p7 p14 hu p4)
   let p16:=fun hu=>k104 p13 hu
   let p17:=fun hu=>k547 hu
   let p18:=nn (fun hu=>k20 p16 hu p17)
   k203 p15 p18
  have k550:c 50 = 2 → False :=fun a0=>
   let p0:=fun hu=>k541 hu
   let p1:=fun hu=>k489 hu
   let p2:=fun hu=>k239 hu a0
   let p3:=nn (fun hu=>k29 hu p1 p2)
   let p4:=fun hu=>k197 p3 hu
   let p5:=fun hu=>k486 hu
   let p6:=nn (fun hu=>k49 p4 hu p5)
   let p7:=fun hu=>k291 p6 hu
   let p8:=fun hu=>k164 hu a0
   let p9:=nn (fun hu=>k549 hu a0)
   let p10:=fun hu=>k138 p9 hu
   let p11:=fun hu=>k547 hu
   let p12:=nn (fun hu=>k20 p10 hu p11)
   let p13:=fun hu=>k203 hu p12
   let p14:=nn (fun hu=>k465 p7 p8 hu p13 p5)
   let p15:=fun hu=>k320 hu p14
   let p16:=fun hu=>k261 hu p6
   let p17:=fun hu=>k498 hu p15 p16
   let p18:=nn (fun hu=>k4 p0 p17 hu)
   let p19:=fun hu=>k105 hu p12
   let p20:=nn (fun hu=>k9 p15 p19 hu)
   k207 p18 p20
  have k551:c 49 ≠ 1 → c 24 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k542 hu
   let p1:=fun hu=>k93 a1 hu
   let p2:=fun hu=>k550 hu
   let p3:=nn (fun hu=>k66 hu p1 p2)
   let p4:=fun hu=>k245 hu p3
   let p5:=fun hu=>k543 hu
   let p6:=fun hu=>k90 hu a1
   let p7:=nn (fun hu=>k27 p5 p6 hu)
   let p8:=fun hu=>k161 hu p7
   let p9:=nn (fun hu=>k12 p4 hu p8)
   let p10:=fun hu=>k253 hu p9
   let p11:=nn (fun hu=>k2 p0 p10 hu)
   let p12:=fun hu=>k82 p11 hu
   let p13:=nn (fun hu=>k545 p2 a1 hu)
   let p14:=fun hu=>k46 p13 hu
   let p15:=fun hu=>k191 hu p13
   let p16:=fun hu=>k406 hu p12 p14 p15
   let p17:=fun hu=>k547 hu
   let p18:=nn (fun hu=>k20 hu p16 p17)
   let p19:=fun hu=>k202 hu p18
   let p20:=fun hu=>k299 a1 hu
   let p21:=fun hu=>k162 hu p3
   let p22:=nn (fun hu=>k64 p21 a0 hu)
   let p23:=fun hu=>k129 hu p22
   let p24:=nn (fun hu=>k33 hu p20 p23)
   let p25:=fun hu=>k131 p24 hu
   let p26:=fun hu=>k490 hu
   let p27:=nn (fun hu=>k11 p15 p26 hu)
   let p28:=fun hu=>k223 p27 hu
   let p29:=nn (fun hu=>k42 p25 hu p28)
   let p30:=fun hu=>k271 hu p29
   let p31:=fun hu=>k97 hu p22
   k6 p19 p30 p31
  have k552:c 24 = 1 → False :=fun a0=>
   let p0:=fun hu=>k550 hu
   let p1:=nn (fun hu=>k545 p0 a0 hu)
   let p2:=fun hu=>k46 p1 hu
   let p3:=fun hu=>k90 hu a0
   let p4:=fun hu=>k547 hu
   let p5:=nn (fun hu=>k551 hu a0)
   let p6:=fun hu=>k96 hu p5
   let p7:=fun hu=>k291 hu p5
   let p8:=fun hu=>k486 hu
   let p9:=nn (fun hu=>k49 hu p7 p8)
   let p10:=fun hu=>k260 hu p9
   let p11:=fun hu=>k543 hu
   let p12:=nn (fun hu=>k27 p11 p3 hu)
   let p13:=fun hu=>k161 hu p12
   let p14:=fun hu=>k540 hu
   let p15:=nn (fun hu=>k409 hu p4 p6 p10 p2 p13 p14)
   let p16:=fun hu=>k191 hu p1
   k417 p2 p3 p15 p6 p10 p14 p16
  have k553:c 24 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k552 hu
   let p1:=fun hu=>k510 hu
   k30 a0 p0 p1
  have k554:c 50 = 0 → False :=fun a0=>
   let p0:=fun hu=>k92 hu a0
   k553 p0
  have k555:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k298 hu a0
   k553 p0
  have k556:c 50 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k554 hu
   let p1:=fun hu=>k550 hu
   k66 p0 a0 p1
  have k557:c 49 = 1 → False :=fun a0=>
   let p0:=fun hu=>k65 hu a0
   let p1:=fun hu=>k128 hu a0
   let p2:=fun hu=>k544 hu p0 p1
   k553 p2
  have k558:c 10 = 1 → False :=fun a0=>
   let p0:=fun hu=>k246 a0 hu
   k556 p0
  have k559:c 49 = 0 → c 5 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k95 hu a0
   let p1:=nn (fun hu=>k6 p0 a1 hu)
   let p2:=fun hu=>k65 a0 hu
   let p3:=fun hu=>k486 hu
   let p4:=nn (fun hu=>k416 p1 p2 hu p3)
   let p5:=fun hu=>k320 hu p4
   let p6:=fun hu=>k541 hu
   let p7:=fun hu=>k290 hu a0
   let p8:=nn (fun hu=>k49 p7 hu p3)
   let p9:=fun hu=>k261 hu p8
   let p10:=fun hu=>k498 hu p5 p9
   let p11:=nn (fun hu=>k4 p6 p10 hu)
   let p12:=fun hu=>k207 p11 hu
   let p13:=nn (fun hu=>k9 p5 hu p12)
   let p14:=fun hu=>k540 hu
   let p15:=fun hu=>k162 a0 hu
   let p16:=nn (fun hu=>k514 p14 p15 p2 p10 p5 hu)
   let p17:=fun hu=>k138 p16 hu
   let p18:=fun hu=>k547 hu
   let p19:=nn (fun hu=>k20 p17 hu p18)
   k105 p13 p19
  have k560:c 33 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k539 hu)
   let p1:=nn (fun hu=>k553 hu)
   let p2:=nn (fun hu=>k525 p1 a0 hu)
   let p3:=fun hu=>k72 p2 hu
   let p4:=fun hu=>k491 hu
   let p5:=fun hu=>k178 a0 hu
   let p6:=nn (fun hu=>k59 hu p4 p5)
   let p7:=fun hu=>k85 p6 hu
   let p8:=fun hu=>k387 hu
   let p9:=nn (fun hu=>k63 p7 hu p8)
   let p10:=fun hu=>k244 hu p9
   let p11:=fun hu=>k151 hu p6
   k471 p0 p3 p10 p11
  have k561:c 33 = 1 → False :=fun a0=>
   let p0:=fun hu=>k555 hu
   let p1:=fun hu=>k132 hu a0
   let p2:=nn (fun hu=>k33 p0 p1 hu)
   let p3:=fun hu=>k271 hu a0
   let p4:=fun hu=>k559 hu p3
   let p5:=fun hu=>k557 hu
   let p6:=nn (fun hu=>k64 p4 p5 hu)
   k129 p2 p6
  have k562:c 33 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k561 hu
   let p1:=fun hu=>k560 hu
   k42 a0 p0 p1
  have k563:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k221 a0 hu
   k562 p0
  have k564:c 5 = 0 → False :=fun a0=>
   let p0:=fun hu=>k270 a0 hu
   k562 p0
  have k565:c 9 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k563 hu
   let p1:=fun hu=>k490 hu
   k11 p0 p1 a0
  have k566:c 34 = 2 → False :=fun a0=>
   let p0:=fun hu=>k193 hu a0
   k565 p0
  have k567:c 5 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k564 hu
   let p1:=nn (fun hu=>k6 p0 a0 hu)
   let p2:=fun hu=>k559 hu a0
   let p3:=fun hu=>k557 hu
   let p4:=nn (fun hu=>k64 p2 p3 hu)
   k97 p1 p4
  have k568:c 14 = 1 → False :=fun a0=>
   let p0:=fun hu=>k189 hu a0
   k567 p0
  have k569:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k203 hu a0
   k567 p0
  have k570:c 16 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k569 hu
   let p1:=fun hu=>k547 hu
   k20 a0 p0 p1
  have k571:c 7 = 0 → False :=fun a0=>
   let p0:=fun hu=>k104 a0 hu
   k570 p0
  have k572:c 7 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k570 hu)
   let p1:=fun hu=>k566 hu
   let p2:=fun hu=>k558 hu
   let p3:=fun hu=>k543 hu
   let p4:=nn (fun hu=>k567 hu)
   let p5:=fun hu=>k550 hu
   let p6:=fun hu=>k540 hu
   let p7:=fun hu=>k510 hu
   let p8:=fun hu=>k563 hu
   k423 p0 p1 p2 p3 a0 p4 p5 p6 p7 p8
  have k573:c 2 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k541 hu
   let p1:=nn (fun hu=>k4 p0 a0 hu)
   let p2:=nn (fun hu=>k572 hu)
   k207 p1 p2
  have k574:False :=
   let p0:=nn (fun hu=>k573 hu)
   let p1:=fun hu=>k571 hu
   let p2:=fun hu=>k568 hu
   k498 p0 p1 p2
  exact k574
