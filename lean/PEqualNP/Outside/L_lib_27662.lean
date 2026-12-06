import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27662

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

end PEqualNP.Outside.L_lib_27662

open PEqualNP.Outside.L_lib_27662 in
theorem PEqualNP.Outside.L_lib_27662 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 35), (0, 36), (0, 46), (1, 12), (1, 13), (1, 25), (1, 42), (2, 5), (2, 12), (2, 48), (3, 11), (3, 29), (3, 52), (3, 55), (4, 19), (4, 23), (4, 27), (4, 39), (5, 7), (5, 22), (5, 46), (6, 7), (6, 9), (6, 16), (6, 48), (7, 8), (7, 10), (8, 9), (8, 20), (8, 33), (8, 43), (8, 44), (9, 30), (9, 52), (10, 16), (10, 29), (10, 46), (11, 18), (11, 31), (11, 51), (12, 30), (12, 36), (13, 30), (13, 52), (13, 55), (14, 15), (14, 19), (14, 54), (15, 40), (15, 43), (15, 45), (15, 53), (16, 22), (16, 33), (17, 25), (17, 31), (17, 34), (17, 42), (17, 51), (18, 29), (18, 35), (18, 46), (19, 41), (19, 53), (20, 24), (20, 27), (20, 39), (21, 23), (21, 32), (21, 38), (21, 50), (22, 45), (22, 48), (23, 28), (23, 41), (24, 32), (24, 38), (24, 44), (25, 36), (26, 37), (26, 40), (26, 44), (26, 45), (27, 43), (27, 53), (28, 32), (28, 39), (28, 49), (29, 33), (30, 48), (31, 35), (32, 47), (33, 52), (34, 35), (34, 36), (37, 47), (37, 50), (37, 54), (38, 39), (38, 49), (40, 54), (41, 50), (41, 54), (42, 55), (44, 47), (47, 49), (49, 50), (51, 55)] →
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
  let c : ℕ → Fin 3 := fun n => perm (col0 7) (col0 8) (col0 n)
  have h : ∀ e ∈ [(0, 2), (0, 35), (0, 36), (0, 46), (1, 12), (1, 13), (1, 25), (1, 42), (2, 5), (2, 12), (2, 48), (3, 11), (3, 29), (3, 52), (3, 55), (4, 19), (4, 23), (4, 27), (4, 39), (5, 7), (5, 22), (5, 46), (6, 7), (6, 9), (6, 16), (6, 48), (7, 8), (7, 10), (8, 9), (8, 20), (8, 33), (8, 43), (8, 44), (9, 30), (9, 52), (10, 16), (10, 29), (10, 46), (11, 18), (11, 31), (11, 51), (12, 30), (12, 36), (13, 30), (13, 52), (13, 55), (14, 15), (14, 19), (14, 54), (15, 40), (15, 43), (15, 45), (15, 53), (16, 22), (16, 33), (17, 25), (17, 31), (17, 34), (17, 42), (17, 51), (18, 29), (18, 35), (18, 46), (19, 41), (19, 53), (20, 24), (20, 27), (20, 39), (21, 23), (21, 32), (21, 38), (21, 50), (22, 45), (22, 48), (23, 28), (23, 41), (24, 32), (24, 38), (24, 44), (25, 36), (26, 37), (26, 40), (26, 44), (26, 45), (27, 43), (27, 53), (28, 32), (28, 39), (28, 49), (29, 33), (30, 48), (31, 35), (32, 47), (33, 52), (34, 35), (34, 36), (37, 47), (37, 50), (37, 54), (38, 39), (38, 49), (40, 54), (41, 50), (41, 54), (42, 55), (44, 47), (47, 49), (49, 50), (51, 55)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 7) (col0 8) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 7 = 0 := perm_left (col0 7) (col0 8)
  have cv0 : c 8 = 1 := perm_right (col0 7) (col0 8) h_uv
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
  have ⟨e102, h⟩ := peel h
  have ⟨e103, h⟩ := peel h
  have ⟨e104, h⟩ := peel h
  have ⟨e105, h⟩ := peel h
  have ⟨e106, h⟩ := peel h
  have ⟨e107, h⟩ := peel h
  have e108 := (peel h).1
  have k0 : c 7 ≠ 0 → False := fun h => h cu0
  have k1 : c 8 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k7 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k8 : c 3 = 1 → c 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k9 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k10 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k13 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k14 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k15 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k16 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k17 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k18 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k19 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k20 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k21 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k22 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k23 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k24 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k25 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k26 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k27 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k28 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k30 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k31 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k32 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k33 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k34 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k35 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k36 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k37 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k38 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k39 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k40 : c 32 = 0 → c 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k41 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k42 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k43 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k44 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k45 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k46 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k47 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k48 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k49 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k50 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k51 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k52 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k53 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k54 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k56 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k57 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k58 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k59 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k60 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k61 : c 46 = 1 → c 46 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k62 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k63 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k64 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k65 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k66 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k67 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k68 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k69 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k70 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k71 : c 0 = 0 → c 2 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k72 : c 0 = 1 → c 2 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k73 : c 0 = 2 → c 2 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k74 : c 0 = 0 → c 35 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k75 : c 0 = 1 → c 35 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k76 : c 0 = 2 → c 35 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k77 : c 0 = 0 → c 36 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k78 : c 0 = 1 → c 36 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k79 : c 0 = 2 → c 36 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k80 : c 0 = 0 → c 46 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k81 : c 0 = 1 → c 46 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k82 : c 0 = 2 → c 46 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k83 : c 1 = 0 → c 12 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k84 : c 1 = 1 → c 12 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k85 : c 1 = 2 → c 12 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k86 : c 1 = 0 → c 13 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k87 : c 1 = 2 → c 13 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k88 : c 1 = 0 → c 25 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k89 : c 1 = 1 → c 25 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k90 : c 1 = 2 → c 25 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k91 : c 1 = 0 → c 42 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k92 : c 1 = 1 → c 42 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k93 : c 1 = 2 → c 42 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k94 : c 2 = 1 → c 5 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k95 : c 2 = 2 → c 5 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k96 : c 2 = 0 → c 12 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k97 : c 2 = 1 → c 12 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k98 : c 2 = 2 → c 12 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k99 : c 2 = 0 → c 48 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k100 : c 2 = 1 → c 48 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k101 : c 2 = 2 → c 48 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k102 : c 3 = 0 → c 11 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k103 : c 3 = 1 → c 11 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k104 : c 3 = 2 → c 11 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k105 : c 3 = 0 → c 29 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k106 : c 3 = 1 → c 29 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k107 : c 3 = 2 → c 29 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k108 : c 3 = 0 → c 52 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k109 : c 3 = 1 → c 52 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k110 : c 3 = 2 → c 52 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k111 : c 3 = 0 → c 55 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k112 : c 3 = 1 → c 55 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k113 : c 3 = 2 → c 55 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k114 : c 4 = 0 → c 19 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k115 : c 4 = 1 → c 19 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k116 : c 4 = 2 → c 19 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k117 : c 4 = 0 → c 23 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k118 : c 4 = 1 → c 23 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k119 : c 4 = 2 → c 23 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k120 : c 4 = 0 → c 27 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k121 : c 4 = 1 → c 27 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k122 : c 4 = 2 → c 27 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k123 : c 4 = 0 → c 39 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k124 : c 4 = 1 → c 39 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k125 : c 4 = 2 → c 39 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k126 : c 5 = 0 → c 7 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k127 : c 5 = 1 → c 22 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k128 : c 5 = 2 → c 22 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k129 : c 5 = 1 → c 46 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k130 : c 5 = 2 → c 46 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k131 : c 6 = 0 → c 7 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k132 : c 6 = 2 → c 9 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k133 : c 6 = 1 → c 16 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k134 : c 6 = 2 → c 16 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k135 : c 6 = 1 → c 48 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k136 : c 6 = 2 → c 48 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k137 : c 7 = 0 → c 10 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k138 : c 8 = 1 → c 9 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k139 : c 8 = 1 → c 20 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k140 : c 8 = 1 → c 33 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k141 : c 8 = 1 → c 43 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k142 : c 8 = 1 → c 44 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k143 : c 9 = 0 → c 30 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k144 : c 9 = 2 → c 30 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k145 : c 9 = 0 → c 52 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k146 : c 9 = 2 → c 52 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k147 : c 10 = 1 → c 16 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k148 : c 10 = 2 → c 16 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k149 : c 10 = 1 → c 29 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k150 : c 10 = 2 → c 29 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k151 : c 10 = 1 → c 46 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k152 : c 10 = 2 → c 46 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k153 : c 11 = 1 → c 18 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k154 : c 11 = 2 → c 18 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k155 : c 11 = 0 → c 31 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k156 : c 11 = 1 → c 31 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k157 : c 11 = 2 → c 31 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k158 : c 11 = 0 → c 51 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k159 : c 11 = 1 → c 51 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k160 : c 11 = 2 → c 51 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k161 : c 12 = 0 → c 30 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k162 : c 12 = 1 → c 30 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k163 : c 12 = 2 → c 30 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k164 : c 12 = 0 → c 36 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k165 : c 12 = 1 → c 36 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k166 : c 12 = 2 → c 36 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k167 : c 13 = 0 → c 30 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k168 : c 13 = 1 → c 30 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k169 : c 13 = 2 → c 30 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k170 : c 13 = 0 → c 52 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k171 : c 13 = 1 → c 52 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k172 : c 13 = 2 → c 52 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k173 : c 13 = 0 → c 55 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k174 : c 13 = 1 → c 55 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k175 : c 13 = 2 → c 55 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k176 : c 14 = 0 → c 15 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k177 : c 14 = 1 → c 15 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k178 : c 14 = 2 → c 15 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k179 : c 14 = 0 → c 19 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k180 : c 14 = 1 → c 19 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k181 : c 14 = 2 → c 19 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k182 : c 14 = 0 → c 54 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k183 : c 14 = 1 → c 54 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k184 : c 14 = 2 → c 54 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k185 : c 15 = 0 → c 40 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k186 : c 15 = 1 → c 40 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k187 : c 15 = 2 → c 40 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k188 : c 15 = 0 → c 43 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k189 : c 15 = 2 → c 43 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k190 : c 15 = 0 → c 45 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k191 : c 15 = 2 → c 45 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k192 : c 15 = 0 → c 53 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k193 : c 15 = 1 → c 53 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k194 : c 15 = 2 → c 53 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k195 : c 16 = 0 → c 22 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k196 : c 16 = 1 → c 22 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k197 : c 16 = 2 → c 22 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k198 : c 16 = 0 → c 33 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k199 : c 16 = 2 → c 33 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k200 : c 17 = 0 → c 25 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k201 : c 17 = 1 → c 25 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k202 : c 17 = 2 → c 25 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k203 : c 17 = 0 → c 31 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k204 : c 17 = 1 → c 31 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k205 : c 17 = 2 → c 31 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k206 : c 17 = 0 → c 34 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k207 : c 17 = 1 → c 34 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k208 : c 17 = 2 → c 34 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k209 : c 17 = 0 → c 42 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k210 : c 17 = 1 → c 42 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k211 : c 17 = 2 → c 42 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k212 : c 17 = 0 → c 51 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k213 : c 17 = 1 → c 51 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k214 : c 17 = 2 → c 51 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k215 : c 18 = 0 → c 29 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k216 : c 18 = 1 → c 29 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k217 : c 18 = 2 → c 29 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k218 : c 18 = 0 → c 35 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k219 : c 18 = 1 → c 35 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k220 : c 18 = 2 → c 35 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k221 : c 18 = 0 → c 46 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k222 : c 18 = 2 → c 46 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k223 : c 19 = 0 → c 41 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k224 : c 19 = 1 → c 41 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k225 : c 19 = 2 → c 41 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k226 : c 19 = 0 → c 53 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k227 : c 19 = 2 → c 53 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k228 : c 20 = 0 → c 24 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k229 : c 20 = 2 → c 24 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k230 : c 20 = 0 → c 27 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k231 : c 20 = 2 → c 27 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k232 : c 20 = 0 → c 39 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k233 : c 20 = 2 → c 39 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k234 : c 21 = 0 → c 23 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k235 : c 21 = 1 → c 23 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k236 : c 21 = 2 → c 23 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k237 : c 21 = 0 → c 32 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k238 : c 21 = 1 → c 32 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k239 : c 21 = 2 → c 32 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k240 : c 21 = 0 → c 38 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k241 : c 21 = 1 → c 38 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k242 : c 21 = 2 → c 38 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k243 : c 21 = 0 → c 50 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k244 : c 21 = 1 → c 50 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k245 : c 21 = 2 → c 50 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k246 : c 22 = 1 → c 45 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k247 : c 22 = 0 → c 48 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k248 : c 22 = 1 → c 48 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k249 : c 22 = 2 → c 48 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k250 : c 23 = 0 → c 28 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k251 : c 23 = 1 → c 28 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k252 : c 23 = 2 → c 28 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k253 : c 23 = 0 → c 41 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k254 : c 23 = 1 → c 41 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k255 : c 23 = 2 → c 41 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k256 : c 24 = 0 → c 32 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k257 : c 24 = 1 → c 32 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k258 : c 24 = 2 → c 32 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k259 : c 24 = 0 → c 38 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k260 : c 24 = 1 → c 38 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k261 : c 24 = 2 → c 38 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k262 : c 24 = 0 → c 44 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k263 : c 24 = 2 → c 44 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k264 : c 25 = 0 → c 36 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k265 : c 25 = 1 → c 36 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k266 : c 25 = 2 → c 36 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k267 : c 26 = 0 → c 37 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k268 : c 26 = 1 → c 37 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k269 : c 26 = 2 → c 37 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k270 : c 26 = 0 → c 40 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k271 : c 26 = 1 → c 40 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k272 : c 26 = 2 → c 40 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k273 : c 26 = 0 → c 44 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k274 : c 26 = 2 → c 44 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k275 : c 26 = 0 → c 45 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k276 : c 26 = 2 → c 45 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k277 : c 27 = 0 → c 43 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k278 : c 27 = 2 → c 43 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k279 : c 27 = 0 → c 53 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k280 : c 27 = 1 → c 53 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k281 : c 27 = 2 → c 53 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k282 : c 28 = 0 → c 32 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k283 : c 28 = 1 → c 32 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k284 : c 28 = 2 → c 32 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k285 : c 28 = 0 → c 39 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k286 : c 28 = 1 → c 39 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k287 : c 28 = 2 → c 39 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k288 : c 28 = 0 → c 49 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k289 : c 28 = 1 → c 49 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k290 : c 28 = 2 → c 49 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k291 : c 29 = 0 → c 33 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k292 : c 29 = 2 → c 33 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k293 : c 30 = 0 → c 48 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k294 : c 30 = 1 → c 48 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k295 : c 30 = 2 → c 48 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k296 : c 31 = 0 → c 35 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k297 : c 31 = 1 → c 35 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k298 : c 31 = 2 → c 35 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k299 : c 32 = 0 → c 47 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k300 : c 32 = 1 → c 47 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k301 : c 32 = 2 → c 47 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k302 : c 33 = 0 → c 52 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k303 : c 33 = 2 → c 52 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k304 : c 34 = 0 → c 35 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k305 : c 34 = 1 → c 35 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k306 : c 34 = 2 → c 35 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k307 : c 34 = 0 → c 36 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k308 : c 34 = 1 → c 36 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k309 : c 34 = 2 → c 36 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k310 : c 37 = 0 → c 47 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k311 : c 37 = 1 → c 47 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k312 : c 37 = 2 → c 47 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k313 : c 37 = 0 → c 50 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k314 : c 37 = 1 → c 50 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k315 : c 37 = 2 → c 50 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k316 : c 37 = 0 → c 54 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k317 : c 37 = 1 → c 54 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k318 : c 37 = 2 → c 54 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k319 : c 38 = 0 → c 39 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k320 : c 38 = 1 → c 39 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k321 : c 38 = 2 → c 39 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k322 : c 38 = 0 → c 49 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k323 : c 38 = 1 → c 49 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k324 : c 38 = 2 → c 49 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k325 : c 40 = 0 → c 54 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k326 : c 40 = 2 → c 54 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k327 : c 41 = 0 → c 50 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k328 : c 41 = 1 → c 50 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k329 : c 41 = 2 → c 50 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k330 : c 41 = 0 → c 54 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k331 : c 41 = 1 → c 54 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k332 : c 41 = 2 → c 54 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k333 : c 42 = 0 → c 55 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k334 : c 42 = 1 → c 55 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k335 : c 42 = 2 → c 55 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k336 : c 44 = 0 → c 47 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k337 : c 44 = 2 → c 47 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k338 : c 47 = 0 → c 49 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k339 : c 47 = 1 → c 49 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k340 : c 47 = 2 → c 49 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k341 : c 49 = 0 → c 50 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k342 : c 49 = 1 → c 50 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k343 : c 49 = 2 → c 50 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k344 : c 51 = 0 → c 55 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k345 : c 51 = 1 → c 55 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k346 : c 51 = 2 → c 55 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k347:c 5 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k126 a0 p0
  have k348:c 6 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k131 a0 p0
  have k349:c 10 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k137 p0 a0
  have k350:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k138 p0 a0
  have k351:c 20 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k139 p0 a0
  have k352:c 33 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k140 p0 a0
  have k353:c 43 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k141 p0 a0
  have k354:c 44 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k142 p0 a0
  have k355:c 46 = 2 → c 1 ≠ 0 → c 12 ≠ 1 → c 2 ≠ 2 → c 17 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k130 hu a0
   let p2:=nn (fun hu=>k10 p0 hu p1)
   let p3:=fun hu=>k94 hu p2
   let p4:=nn (fun hu=>k5 hu p3 a3)
   let p5:=fun hu=>k96 p4 hu
   let p6:=nn (fun hu=>k17 p5 a2 hu)
   let p7:=fun hu=>k85 hu p6
   let p8:=nn (fun hu=>k4 a1 hu p7)
   let p9:=fun hu=>k92 p8 hu
   let p10:=nn (fun hu=>k55 hu p9 a5)
   let p11:=fun hu=>k209 hu p10
   let p12:=fun hu=>k71 hu p4
   let p13:=fun hu=>k82 hu a0
   let p14:=nn (fun hu=>k2 p12 hu p13)
   let p15:=fun hu=>k78 p14 hu
   let p16:=fun hu=>k166 p6 hu
   let p17:=nn (fun hu=>k45 hu p15 p16)
   let p18:=fun hu=>k264 hu p17
   let p19:=fun hu=>k89 p8 hu
   let p20:=nn (fun hu=>k32 p18 p19 hu)
   let p21:=fun hu=>k202 hu p20
   k22 p11 a4 p21
  have k356:c 36 = 0 → c 25 ≠ 2 → c 1 ≠ 0 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k264 hu a0
   let p1:=nn (fun hu=>k32 p0 hu a1)
   let p2:=fun hu=>k89 hu p1
   let p3:=fun hu=>k164 hu a0
   let p4:=nn (fun hu=>k17 p3 a3 hu)
   let p5:=fun hu=>k85 hu p4
   k4 a2 p2 p5
  have k357:c 36 = 1 → c 34 ≠ 2 → c 35 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k308 hu a0
   let p1:=nn (fun hu=>k43 hu p0 a1)
   let p2:=fun hu=>k304 p1 hu
   let p3:=fun hu=>k78 hu a0
   let p4:=nn (fun hu=>k2 a3 p3 hu)
   let p5:=fun hu=>k76 p4 hu
   k44 p2 a2 p5
  have k358:c 36 = 2 → c 0 ≠ 0 → c 12 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k166 hu a0
   let p1:=nn (fun hu=>k17 hu a2 p0)
   let p2:=fun hu=>k96 hu p1
   let p3:=fun hu=>k79 hu a0
   let p4:=nn (fun hu=>k2 a1 hu p3)
   let p5:=fun hu=>k72 p4 hu
   k5 p2 p5 a3
  have k359:c 25 = 2 → c 1 ≠ 0 → c 17 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k202 hu a0
   let p1:=nn (fun hu=>k22 hu a2 p0)
   let p2:=fun hu=>k209 p1 hu
   let p3:=fun hu=>k90 hu a0
   let p4:=nn (fun hu=>k4 a1 hu p3)
   let p5:=fun hu=>k92 p4 hu
   k55 p2 p5 a3
  have k360:c 48 = 2 → c 17 ≠ 1 → c 52 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k146 hu a2
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k143 p2 hu
   let p4:=fun hu=>k295 hu a0
   let p5:=nn (fun hu=>k37 p3 hu p4)
   let p6:=fun hu=>k168 hu p5
   let p7:=fun hu=>k172 hu a2
   let p8:=nn (fun hu=>k18 hu p6 p7)
   let p9:=fun hu=>k86 hu p8
   let p10:=fun hu=>k335 hu a3
   let p11:=fun hu=>k359 hu p9 a1 p10
   let p12:=fun hu=>k162 hu p5
   let p13:=fun hu=>k356 hu p11 p9 p12
   let p14:=fun hu=>k349 hu
   let p15:=fun hu=>k352 hu
   let p16:=fun hu=>k303 hu a2
   let p17:=nn (fun hu=>k42 hu p15 p16)
   let p18:=fun hu=>k198 hu p17
   let p19:=fun hu=>k348 hu
   let p20:=fun hu=>k136 hu a0
   let p21:=nn (fun hu=>k11 p19 hu p20)
   let p22:=fun hu=>k133 p21 hu
   let p23:=nn (fun hu=>k21 p18 p22 hu)
   let p24:=fun hu=>k148 hu p23
   let p25:=nn (fun hu=>k13 p14 hu p24)
   let p26:=fun hu=>k151 p25 hu
   let p27:=fun hu=>k101 hu a0
   let p28:=fun hu=>k355 hu p9 p12 p27 a1 p10
   let p29:=nn (fun hu=>k60 hu p26 p28)
   let p30:=fun hu=>k80 hu p29
   let p31:=fun hu=>k358 hu p30 p12 p27
   let p32:=nn (fun hu=>k45 p13 hu p31)
   let p33:=fun hu=>k265 hu p32
   let p34:=nn (fun hu=>k32 hu p33 p11)
   let p35:=fun hu=>k200 hu p34
   let p36:=fun hu=>k221 hu p29
   let p37:=fun hu=>k291 hu p17
   let p38:=fun hu=>k149 p25 hu
   let p39:=nn (fun hu=>k36 p37 p38 hu)
   let p40:=fun hu=>k217 hu p39
   let p41:=nn (fun hu=>k24 p36 hu p40)
   let p42:=fun hu=>k219 p41 hu
   let p43:=nn (fun hu=>k357 p32 hu p42 p30)
   let p44:=fun hu=>k208 hu p43
   k22 p35 a1 p44
  have k361:c 29 = 1 → c 18 ≠ 0 → c 11 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k106 hu a0
   let p1:=nn (fun hu=>k7 hu p0 a3)
   let p2:=fun hu=>k102 p1 hu
   let p3:=fun hu=>k216 hu a0
   let p4:=nn (fun hu=>k24 a1 p3 hu)
   let p5:=fun hu=>k154 hu p4
   k14 p2 a2 p5
  have k362:c 16 = 2 → c 22 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=nn (fun hu=>k29 hu a1 p0)
   let p2:=fun hu=>k247 p1 hu
   let p3:=fun hu=>k348 hu
   let p4:=fun hu=>k134 hu a0
   let p5:=nn (fun hu=>k11 p3 hu p4)
   let p6:=fun hu=>k135 p5 hu
   k63 p2 p6 a2
  have k363:c 0 ≠ 0 → c 36 = 2 → c 12 ≠ 1 → c 48 ≠ 2 → c 11 ≠ 1 → c 33 = 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k291 hu a5
   let p1:=fun hu=>k349 hu
   let p2:=fun hu=>k198 hu a5
   let p3:=fun hu=>k347 hu
   let p4:=nn (fun hu=>k358 a1 a0 a2 hu)
   let p5:=fun hu=>k95 p4 hu
   let p6:=nn (fun hu=>k10 p3 hu p5)
   let p7:=fun hu=>k127 p6 hu
   let p8:=fun hu=>k362 hu p7 a3
   let p9:=nn (fun hu=>k21 p2 hu p8)
   let p10:=fun hu=>k147 hu p9
   let p11:=nn (fun hu=>k13 p1 p10 hu)
   let p12:=fun hu=>k150 p11 hu
   let p13:=nn (fun hu=>k36 p0 hu p12)
   let p14:=fun hu=>k79 hu a1
   let p15:=nn (fun hu=>k2 a0 hu p14)
   let p16:=fun hu=>k81 p15 hu
   let p17:=fun hu=>k152 p11 hu
   let p18:=nn (fun hu=>k60 hu p16 p17)
   let p19:=fun hu=>k221 hu p18
   k361 p13 p19 a4 a6
  have k364:c 16 = 1 → c 46 ≠ 0 → c 2 ≠ 0 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k196 a0 hu
   let p1:=fun hu=>k347 hu
   let p2:=fun hu=>k349 hu
   let p3:=fun hu=>k147 hu a0
   let p4:=nn (fun hu=>k13 p2 p3 hu)
   let p5:=fun hu=>k152 p4 hu
   let p6:=nn (fun hu=>k60 a1 hu p5)
   let p7:=fun hu=>k129 hu p6
   let p8:=nn (fun hu=>k10 p1 p7 hu)
   let p9:=fun hu=>k128 p8 hu
   let p10:=nn (fun hu=>k29 hu p0 p9)
   let p11:=fun hu=>k247 p10 hu
   let p12:=fun hu=>k95 hu p8
   let p13:=nn (fun hu=>k5 a2 hu p12)
   let p14:=fun hu=>k100 p13 hu
   k63 p11 p14 a3
  have k365:c 36 = 2 → c 12 ≠ 1 → c 48 ≠ 2 → c 11 ≠ 1 → c 33 = 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k198 hu a4
   let p2:=nn (fun hu=>k363 hu a0 a1 a2 a3 a4 a5)
   let p3:=fun hu=>k80 p2 hu
   let p4:=fun hu=>k71 p2 hu
   let p5:=fun hu=>k364 hu p3 p4 a2
   let p6:=nn (fun hu=>k21 p1 p5 hu)
   let p7:=nn (fun hu=>k362 p6 hu a2)
   let p8:=fun hu=>k127 hu p7
   let p9:=nn (fun hu=>k10 p0 p8 hu)
   let p10:=fun hu=>k349 hu
   let p11:=fun hu=>k148 hu p6
   let p12:=nn (fun hu=>k13 p10 hu p11)
   let p13:=fun hu=>k151 p12 hu
   let p14:=nn (fun hu=>k60 p3 p13 hu)
   k130 p9 p14
  have k366:c 1 = 0 → c 12 ≠ 1 → c 30 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k86 a0 hu
   let p1:=nn (fun hu=>k18 p0 hu a3)
   let p2:=fun hu=>k168 p1 hu
   let p3:=fun hu=>k83 a0 hu
   let p4:=nn (fun hu=>k17 p3 a1 hu)
   let p5:=fun hu=>k163 p4 hu
   k37 a2 p2 p5
  have k367:c 12 = 2 → c 1 ≠ 0 → c 36 = 1 → c 12 ≠ 1 → c 48 ≠ 2 → c 17 ≠ 1 → c 52 = 2 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k352 hu
   let p2:=fun hu=>k303 hu a6
   let p3:=nn (fun hu=>k42 hu p1 p2)
   let p4:=fun hu=>k198 hu p3
   let p5:=fun hu=>k350 hu
   let p6:=fun hu=>k146 hu a6
   let p7:=nn (fun hu=>k12 hu p5 p6)
   let p8:=fun hu=>k143 p7 hu
   let p9:=fun hu=>k163 a0 hu
   let p10:=nn (fun hu=>k37 p8 hu p9)
   let p11:=fun hu=>k294 p10 hu
   let p12:=nn (fun hu=>k63 hu p11 a4)
   let p13:=fun hu=>k247 hu p12
   let p14:=fun hu=>k347 hu
   let p15:=fun hu=>k99 hu p12
   let p16:=fun hu=>k98 hu a0
   let p17:=nn (fun hu=>k5 p15 hu p16)
   let p18:=fun hu=>k94 p17 hu
   let p19:=nn (fun hu=>k10 p14 p18 hu)
   let p20:=fun hu=>k128 p19 hu
   let p21:=nn (fun hu=>k29 p13 hu p20)
   let p22:=fun hu=>k196 hu p21
   let p23:=nn (fun hu=>k21 p4 p22 hu)
   let p24:=fun hu=>k148 hu p23
   let p25:=nn (fun hu=>k13 p0 hu p24)
   let p26:=fun hu=>k151 p25 hu
   let p27:=fun hu=>k355 hu a1 a3 p16 a5 a7
   let p28:=nn (fun hu=>k60 hu p26 p27)
   let p29:=fun hu=>k221 hu p28
   let p30:=fun hu=>k291 hu p3
   let p31:=fun hu=>k149 p25 hu
   let p32:=nn (fun hu=>k36 p30 p31 hu)
   let p33:=fun hu=>k217 hu p32
   let p34:=nn (fun hu=>k24 p29 hu p33)
   let p35:=fun hu=>k265 hu a2
   let p36:=fun hu=>k359 hu a1 a5 a7
   let p37:=nn (fun hu=>k32 hu p35 p36)
   let p38:=fun hu=>k200 hu p37
   let p39:=nn (fun hu=>k22 p38 a5 hu)
   let p40:=fun hu=>k208 p39 hu
   let p41:=fun hu=>k80 hu p28
   let p42:=nn (fun hu=>k357 a2 p40 hu p41)
   k219 p34 p42
  have k368:c 16 = 2 → c 34 ≠ 2 → c 36 = 1 → c 48 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k148 hu a0
   let p2:=nn (fun hu=>k13 p0 hu p1)
   let p3:=fun hu=>k151 p2 hu
   let p4:=fun hu=>k347 hu
   let p5:=nn (fun hu=>k362 a0 hu a3)
   let p6:=fun hu=>k127 hu p5
   let p7:=nn (fun hu=>k10 p4 p6 hu)
   let p8:=fun hu=>k130 p7 hu
   let p9:=nn (fun hu=>k60 hu p3 p8)
   let p10:=fun hu=>k221 hu p9
   let p11:=fun hu=>k149 p2 hu
   let p12:=nn (fun hu=>k36 a4 p11 hu)
   let p13:=fun hu=>k217 hu p12
   let p14:=nn (fun hu=>k24 p10 hu p13)
   let p15:=fun hu=>k80 hu p9
   let p16:=nn (fun hu=>k357 a2 a1 hu p15)
   k219 p14 p16
  have k369:c 12 ≠ 1 → c 36 ≠ 0 → c 51 = 1 → c 52 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k352 hu
   let p1:=fun hu=>k303 hu a3
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k291 hu p2
   let p4:=fun hu=>k198 hu p2
   let p5:=fun hu=>k213 hu a2
   let p6:=fun hu=>k360 hu p5 a3 a4
   let p7:=fun hu=>k159 hu a2
   let p8:=fun hu=>k110 hu a3
   let p9:=fun hu=>k365 hu a0 p6 p7 p2 p8
   let p10:=nn (fun hu=>k45 a1 hu p9)
   let p11:=fun hu=>k265 hu p10
   let p12:=fun hu=>k350 hu
   let p13:=fun hu=>k146 hu a3
   let p14:=nn (fun hu=>k12 hu p12 p13)
   let p15:=fun hu=>k143 p14 hu
   let p16:=fun hu=>k172 hu a3
   let p17:=fun hu=>k366 hu a0 p15 p16
   let p18:=fun hu=>k335 hu a4
   let p19:=fun hu=>k359 hu p17 p5 p18
   let p20:=nn (fun hu=>k32 hu p11 p19)
   let p21:=fun hu=>k200 hu p20
   let p22:=nn (fun hu=>k22 p21 p5 hu)
   let p23:=fun hu=>k208 p22 hu
   let p24:=fun hu=>k368 hu p23 p10 p6 p3
   let p25:=nn (fun hu=>k21 p4 hu p24)
   let p26:=fun hu=>k367 hu p17 p10 a0 p6 p5 a3 p18
   let p27:=nn (fun hu=>k17 hu a0 p26)
   let p28:=fun hu=>k96 hu p27
   let p29:=nn (fun hu=>k364 p25 hu p28 p6)
   let p30:=fun hu=>k221 hu p29
   let p31:=fun hu=>k361 hu p30 p7 p8
   let p32:=fun hu=>k349 hu
   let p33:=fun hu=>k147 hu p25
   let p34:=nn (fun hu=>k13 p32 p33 hu)
   let p35:=fun hu=>k150 p34 hu
   k36 p3 p31 p35
  have k370:c 16 = 1 → c 0 ≠ 2 → c 48 ≠ 2 → c 11 ≠ 1 → c 29 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k147 hu a0
   let p2:=nn (fun hu=>k13 p0 p1 hu)
   let p3:=fun hu=>k150 p2 hu
   let p4:=nn (fun hu=>k36 a4 hu p3)
   let p5:=nn (fun hu=>k361 p4 hu a3 a5)
   let p6:=fun hu=>k221 p5 hu
   let p7:=nn (fun hu=>k364 a0 p6 hu a2)
   let p8:=fun hu=>k71 hu p7
   let p9:=fun hu=>k152 p2 hu
   let p10:=nn (fun hu=>k60 p6 hu p9)
   let p11:=fun hu=>k81 hu p10
   k2 p8 p11 a1
  have k371:c 36 ≠ 0 → c 51 = 1 → c 52 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k348 hu
   let p1:=fun hu=>k352 hu
   let p2:=fun hu=>k303 hu a2
   let p3:=nn (fun hu=>k42 hu p1 p2)
   let p4:=fun hu=>k198 hu p3
   let p5:=nn (fun hu=>k369 hu a0 a1 a2 a3)
   let p6:=fun hu=>k165 p5 hu
   let p7:=nn (fun hu=>k45 a0 p6 hu)
   let p8:=fun hu=>k79 hu p7
   let p9:=fun hu=>k213 hu a1
   let p10:=fun hu=>k360 hu p9 a2 a3
   let p11:=fun hu=>k159 hu a1
   let p12:=fun hu=>k291 hu p3
   let p13:=fun hu=>k110 hu a2
   let p14:=fun hu=>k370 hu p8 p10 p11 p12 p13
   let p15:=nn (fun hu=>k21 p4 p14 hu)
   let p16:=fun hu=>k134 hu p15
   let p17:=nn (fun hu=>k11 p0 hu p16)
   let p18:=fun hu=>k135 p17 hu
   let p19:=nn (fun hu=>k63 hu p18 p10)
   let p20:=fun hu=>k99 hu p19
   let p21:=fun hu=>k97 hu p5
   let p22:=fun hu=>k347 hu
   let p23:=nn (fun hu=>k362 p15 hu p10)
   let p24:=fun hu=>k127 hu p23
   let p25:=nn (fun hu=>k10 p22 p24 hu)
   let p26:=fun hu=>k95 hu p25
   k5 p20 p21 p26
  have k372:c 12 ≠ 1 → c 36 = 0 → c 17 ≠ 1 → c 30 ≠ 0 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k175 hu a4
   let p1:=fun hu=>k366 hu a0 a3 p0
   let p2:=nn (fun hu=>k356 a1 hu p1 a0)
   let p3:=fun hu=>k335 hu a4
   k359 p2 p1 a2 p3
  have k373:c 22 = 1 → c 2 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k63 hu p0 a2)
   let p2:=fun hu=>k99 hu p1
   let p3:=fun hu=>k347 hu
   let p4:=fun hu=>k127 hu a0
   let p5:=nn (fun hu=>k10 p3 p4 hu)
   let p6:=fun hu=>k95 hu p5
   k5 p2 a1 p6
  have k374:c 51 = 1 → c 52 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k352 hu
   let p1:=fun hu=>k303 hu a1
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k291 hu p2
   let p4:=fun hu=>k349 hu
   let p5:=fun hu=>k198 hu p2
   let p6:=nn (fun hu=>k371 hu a0 a1 a2)
   let p7:=fun hu=>k213 hu a0
   let p8:=fun hu=>k350 hu
   let p9:=fun hu=>k146 hu a1
   let p10:=nn (fun hu=>k12 hu p8 p9)
   let p11:=fun hu=>k143 p10 hu
   let p12:=nn (fun hu=>k372 hu p6 p7 p11 a2)
   let p13:=fun hu=>k97 hu p12
   let p14:=fun hu=>k360 hu p7 a1 a2
   let p15:=fun hu=>k373 hu p13 p14
   let p16:=fun hu=>k362 hu p15 p14
   let p17:=nn (fun hu=>k21 p5 hu p16)
   let p18:=fun hu=>k147 hu p17
   let p19:=nn (fun hu=>k13 p4 p18 hu)
   let p20:=fun hu=>k150 p19 hu
   let p21:=nn (fun hu=>k36 p3 hu p20)
   let p22:=fun hu=>k159 hu a0
   let p23:=fun hu=>k110 hu a1
   let p24:=nn (fun hu=>k361 p21 hu p22 p23)
   let p25:=fun hu=>k218 p24 hu
   let p26:=nn (fun hu=>k370 p17 hu p14 p22 p3 p23)
   let p27:=fun hu=>k76 p26 hu
   let p28:=nn (fun hu=>k44 p25 hu p27)
   let p29:=fun hu=>k297 hu p28
   let p30:=fun hu=>k106 hu p21
   let p31:=nn (fun hu=>k7 hu p30 p23)
   let p32:=fun hu=>k102 p31 hu
   let p33:=nn (fun hu=>k14 p32 p22 hu)
   let p34:=fun hu=>k157 p33 hu
   let p35:=nn (fun hu=>k38 hu p29 p34)
   let p36:=fun hu=>k203 hu p35
   let p37:=fun hu=>k307 hu p6
   let p38:=fun hu=>k305 hu p28
   let p39:=nn (fun hu=>k43 p37 p38 hu)
   let p40:=fun hu=>k208 hu p39
   k22 p36 p7 p40
  have k375:c 11 ≠ 1 → c 35 ≠ 1 → c 16 = 1 → c 48 ≠ 2 → c 29 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k147 hu a2
   let p2:=nn (fun hu=>k13 p0 p1 hu)
   let p3:=fun hu=>k150 p2 hu
   let p4:=nn (fun hu=>k36 a4 hu p3)
   let p5:=nn (fun hu=>k370 a2 hu a3 a0 a4 a5)
   let p6:=fun hu=>k76 p5 hu
   let p7:=nn (fun hu=>k44 hu a1 p6)
   let p8:=fun hu=>k218 hu p7
   k361 p4 p8 a0 a5
  have k376:c 36 = 0 → c 17 = 2 → c 16 = 1 → c 48 ≠ 2 → c 29 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k307 hu a0
   let p1:=fun hu=>k208 a1 hu
   let p2:=nn (fun hu=>k43 p0 hu p1)
   let p3:=fun hu=>k305 p2 hu
   let p4:=nn (fun hu=>k375 hu p3 a2 a3 a4 a5)
   let p5:=fun hu=>k153 p4 hu
   let p6:=fun hu=>k156 p4 hu
   let p7:=fun hu=>k205 a1 hu
   let p8:=nn (fun hu=>k38 hu p6 p7)
   let p9:=fun hu=>k296 p8 hu
   let p10:=nn (fun hu=>k44 p9 p3 hu)
   let p11:=fun hu=>k220 hu p10
   let p12:=nn (fun hu=>k24 hu p5 p11)
   let p13:=fun hu=>k221 p12 hu
   let p14:=fun hu=>k77 hu a0
   let p15:=fun hu=>k76 hu p10
   let p16:=nn (fun hu=>k2 p14 hu p15)
   let p17:=fun hu=>k81 p16 hu
   let p18:=fun hu=>k349 hu
   let p19:=fun hu=>k147 hu a2
   let p20:=nn (fun hu=>k13 p18 p19 hu)
   let p21:=fun hu=>k152 p20 hu
   k60 p13 p17 p21
  have k377:c 46 ≠ 0 → c 0 ≠ 2 → c 16 = 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k364 a2 a0 hu a3)
   let p1:=fun hu=>k71 hu p0
   let p2:=nn (fun hu=>k2 p1 hu a1)
   let p3:=fun hu=>k349 hu
   let p4:=fun hu=>k147 hu a2
   let p5:=nn (fun hu=>k13 p3 p4 hu)
   let p6:=fun hu=>k152 p5 hu
   let p7:=nn (fun hu=>k60 a0 hu p6)
   k81 p2 p7
  have k378:c 17 = 2 → c 16 = 1 → c 48 ≠ 2 → c 36 ≠ 1 → c 29 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k376 hu a0 a1 a2 a4 a5
   let p1:=nn (fun hu=>k45 p0 a3 hu)
   let p2:=fun hu=>k79 hu p1
   let p3:=nn (fun hu=>k370 a1 p2 a2 hu a4 a5)
   let p4:=fun hu=>k156 p3 hu
   let p5:=fun hu=>k205 a0 hu
   let p6:=nn (fun hu=>k38 hu p4 p5)
   let p7:=fun hu=>k296 p6 hu
   let p8:=nn (fun hu=>k377 hu p2 a1 a2)
   let p9:=fun hu=>k80 hu p8
   let p10:=nn (fun hu=>k2 p9 hu p2)
   let p11:=fun hu=>k75 p10 hu
   let p12:=fun hu=>k221 hu p8
   let p13:=fun hu=>k153 p3 hu
   let p14:=nn (fun hu=>k24 p12 p13 hu)
   let p15:=fun hu=>k220 p14 hu
   k44 p7 p11 p15
  have k379:c 12 = 1 → c 52 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k374 hu a1 a2
   let p1:=fun hu=>k346 hu a2
   let p2:=nn (fun hu=>k66 hu p0 p1)
   let p3:=fun hu=>k212 hu p2
   let p4:=fun hu=>k352 hu
   let p5:=fun hu=>k303 hu a1
   let p6:=nn (fun hu=>k42 hu p4 p5)
   let p7:=fun hu=>k198 hu p6
   let p8:=fun hu=>k97 hu a0
   let p9:=fun hu=>k350 hu
   let p10:=fun hu=>k146 hu a1
   let p11:=nn (fun hu=>k12 hu p9 p10)
   let p12:=fun hu=>k143 p11 hu
   let p13:=fun hu=>k162 a0 hu
   let p14:=nn (fun hu=>k37 p12 p13 hu)
   let p15:=fun hu=>k295 p14 hu
   let p16:=fun hu=>k373 hu p8 p15
   let p17:=fun hu=>k362 hu p16 p15
   let p18:=nn (fun hu=>k21 p7 hu p17)
   let p19:=fun hu=>k165 a0 hu
   let p20:=fun hu=>k291 hu p6
   let p21:=fun hu=>k110 hu a1
   let p22:=fun hu=>k378 hu p18 p15 p19 p20 p21
   let p23:=nn (fun hu=>k22 p3 hu p22)
   let p24:=fun hu=>k207 p23 hu
   let p25:=fun hu=>k201 p23 hu
   let p26:=fun hu=>k210 p23 hu
   let p27:=fun hu=>k335 hu a2
   let p28:=nn (fun hu=>k55 hu p26 p27)
   let p29:=fun hu=>k91 hu p28
   let p30:=fun hu=>k84 hu a0
   let p31:=nn (fun hu=>k4 p29 p30 hu)
   let p32:=fun hu=>k90 p31 hu
   let p33:=nn (fun hu=>k32 hu p25 p32)
   let p34:=fun hu=>k264 p33 hu
   let p35:=nn (fun hu=>k45 p34 p19 hu)
   let p36:=fun hu=>k309 hu p35
   let p37:=nn (fun hu=>k43 hu p24 p36)
   let p38:=fun hu=>k304 p37 hu
   let p39:=fun hu=>k79 hu p35
   let p40:=nn (fun hu=>k377 hu p39 p18 p15)
   let p41:=fun hu=>k80 hu p40
   let p42:=nn (fun hu=>k2 p41 hu p39)
   let p43:=fun hu=>k75 p42 hu
   let p44:=fun hu=>k221 hu p40
   let p45:=fun hu=>k349 hu
   let p46:=fun hu=>k147 hu p18
   let p47:=nn (fun hu=>k13 p45 p46 hu)
   let p48:=fun hu=>k150 p47 hu
   let p49:=nn (fun hu=>k36 p20 hu p48)
   let p50:=fun hu=>k216 hu p49
   let p51:=nn (fun hu=>k24 p44 p50 hu)
   let p52:=fun hu=>k220 p51 hu
   k44 p38 p43 p52
  have k380:c 0 ≠ 2 → c 16 = 1 → c 48 ≠ 2 → c 12 ≠ 1 → c 17 ≠ 0 → c 29 ≠ 0 → c 30 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k377 hu a0 a1 a2)
   let p1:=fun hu=>k80 hu p0
   let p2:=nn (fun hu=>k2 p1 hu a0)
   let p3:=fun hu=>k72 p2 hu
   let p4:=fun hu=>k78 p2 hu
   let p5:=fun hu=>k75 p2 hu
   let p6:=fun hu=>k221 hu p0
   let p7:=nn (fun hu=>k370 a1 a0 a2 hu a5 a7)
   let p8:=fun hu=>k153 p7 hu
   let p9:=nn (fun hu=>k24 p6 p8 hu)
   let p10:=fun hu=>k220 p9 hu
   let p11:=nn (fun hu=>k44 hu p5 p10)
   let p12:=fun hu=>k304 hu p11
   let p13:=fun hu=>k378 hu a1 a2 p4 a5 a7
   let p14:=nn (fun hu=>k22 a4 hu p13)
   let p15:=fun hu=>k207 p14 hu
   let p16:=nn (fun hu=>k43 p12 p15 hu)
   let p17:=fun hu=>k309 p16 hu
   let p18:=nn (fun hu=>k45 hu p4 p17)
   let p19:=fun hu=>k164 hu p18
   let p20:=nn (fun hu=>k17 p19 a3 hu)
   let p21:=fun hu=>k98 hu p20
   let p22:=nn (fun hu=>k5 hu p3 p21)
   let p23:=fun hu=>k99 p22 hu
   let p24:=fun hu=>k163 p20 hu
   let p25:=nn (fun hu=>k37 a6 hu p24)
   let p26:=fun hu=>k294 p25 hu
   k63 p23 p26 a2
  have k381:c 48 = 0 → c 2 ≠ 2 → c 22 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k99 hu a0
   let p2:=nn (fun hu=>k5 p1 hu a1)
   let p3:=fun hu=>k94 p2 hu
   let p4:=fun hu=>k247 hu a0
   let p5:=nn (fun hu=>k29 p4 a2 hu)
   let p6:=fun hu=>k128 hu p5
   k10 p0 p3 p6
  have k382:c 16 = 1 → c 48 ≠ 2 → c 12 ≠ 1 → c 17 ≠ 0 → c 29 ≠ 0 → c 30 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k380 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k73 p0 hu
   let p2:=fun hu=>k196 a0 hu
   let p3:=fun hu=>k381 hu p1 p2
   let p4:=nn (fun hu=>k63 p3 hu a1)
   let p5:=fun hu=>k100 hu p4
   let p6:=nn (fun hu=>k5 hu p5 p1)
   let p7:=fun hu=>k96 p6 hu
   let p8:=fun hu=>k294 hu p4
   let p9:=nn (fun hu=>k37 a5 p8 hu)
   let p10:=fun hu=>k163 hu p9
   k17 p7 a2 p10
  have k383:c 48 ≠ 2 → c 52 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k379 hu a1 a2
   let p1:=fun hu=>k349 hu
   let p2:=fun hu=>k352 hu
   let p3:=fun hu=>k303 hu a1
   let p4:=nn (fun hu=>k42 hu p2 p3)
   let p5:=fun hu=>k198 hu p4
   let p6:=fun hu=>k374 hu a1 a2
   let p7:=fun hu=>k346 hu a2
   let p8:=nn (fun hu=>k66 hu p6 p7)
   let p9:=fun hu=>k212 hu p8
   let p10:=fun hu=>k291 hu p4
   let p11:=fun hu=>k350 hu
   let p12:=fun hu=>k146 hu a1
   let p13:=nn (fun hu=>k12 hu p11 p12)
   let p14:=fun hu=>k143 p13 hu
   let p15:=fun hu=>k110 hu a1
   let p16:=fun hu=>k382 hu a0 p0 p9 p10 p14 p15
   let p17:=nn (fun hu=>k21 p5 p16 hu)
   let p18:=fun hu=>k148 hu p17
   let p19:=nn (fun hu=>k13 p1 hu p18)
   let p20:=fun hu=>k151 p19 hu
   let p21:=fun hu=>k347 hu
   let p22:=nn (fun hu=>k362 p17 hu a0)
   let p23:=nn (fun hu=>k373 p22 hu a0)
   let p24:=fun hu=>k94 p23 hu
   let p25:=nn (fun hu=>k10 p21 p24 hu)
   let p26:=fun hu=>k130 p25 hu
   let p27:=nn (fun hu=>k60 hu p20 p26)
   let p28:=fun hu=>k221 hu p27
   let p29:=fun hu=>k149 p19 hu
   let p30:=nn (fun hu=>k36 p10 p29 hu)
   let p31:=fun hu=>k217 hu p30
   let p32:=nn (fun hu=>k24 p28 hu p31)
   let p33:=fun hu=>k219 p32 hu
   let p34:=fun hu=>k80 hu p27
   let p35:=fun hu=>k72 hu p23
   let p36:=nn (fun hu=>k2 p34 p35 hu)
   let p37:=fun hu=>k76 p36 hu
   let p38:=nn (fun hu=>k44 hu p33 p37)
   let p39:=fun hu=>k296 hu p38
   let p40:=fun hu=>k158 hu p8
   let p41:=fun hu=>k153 hu p32
   let p42:=nn (fun hu=>k14 p40 p41 hu)
   let p43:=fun hu=>k157 p42 hu
   let p44:=nn (fun hu=>k38 p39 hu p43)
   let p45:=fun hu=>k204 hu p44
   let p46:=fun hu=>k372 p0 hu p45 p14 a2
   let p47:=fun hu=>k6 p23 hu
   let p48:=fun hu=>k358 hu p34 p0 p47
   let p49:=nn (fun hu=>k45 p46 hu p48)
   let p50:=nn (fun hu=>k22 p9 p45 hu)
   let p51:=fun hu=>k208 p50 hu
   k357 p49 p51 p33 p34
  have k384:c 0 = 2 → c 18 ≠ 2 → c 46 ≠ 1 → c 31 ≠ 1 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k82 a0 hu
   let p1:=nn (fun hu=>k60 hu a2 p0)
   let p2:=fun hu=>k221 hu p1
   let p3:=nn (fun hu=>k24 p2 hu a1)
   let p4:=fun hu=>k219 p3 hu
   let p5:=fun hu=>k76 a0 hu
   let p6:=nn (fun hu=>k44 hu p4 p5)
   let p7:=fun hu=>k296 hu p6
   let p8:=fun hu=>k153 hu p3
   let p9:=nn (fun hu=>k14 a4 p8 hu)
   let p10:=fun hu=>k157 p9 hu
   k38 p7 a3 p10
  have k385:c 0 ≠ 0 → c 36 ≠ 0 → c 34 ≠ 2 → c 35 ≠ 1 → c 2 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k357 hu a2 a3 a0
   let p1:=fun hu=>k358 hu a0 a5 a4
   k45 a1 p0 p1
  have k386:c 0 = 0 → c 46 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k71 a0 hu
   let p2:=nn (fun hu=>k5 p1 hu a2)
   let p3:=fun hu=>k94 p2 hu
   let p4:=fun hu=>k80 a0 hu
   let p5:=nn (fun hu=>k60 p4 a1 hu)
   let p6:=fun hu=>k130 hu p5
   k10 p0 p3 p6
  have k387:c 52 = 2 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k374 hu a0 a1
   let p1:=fun hu=>k346 hu a1
   let p2:=nn (fun hu=>k66 hu p0 p1)
   let p3:=fun hu=>k158 hu p2
   let p4:=fun hu=>k349 hu
   let p5:=fun hu=>k352 hu
   let p6:=fun hu=>k303 hu a0
   let p7:=nn (fun hu=>k42 hu p5 p6)
   let p8:=fun hu=>k198 hu p7
   let p9:=fun hu=>k348 hu
   let p10:=nn (fun hu=>k383 hu a0 a1)
   let p11:=fun hu=>k136 hu p10
   let p12:=nn (fun hu=>k11 p9 hu p11)
   let p13:=fun hu=>k133 p12 hu
   let p14:=nn (fun hu=>k21 p8 p13 hu)
   let p15:=fun hu=>k148 hu p14
   let p16:=nn (fun hu=>k13 p4 hu p15)
   let p17:=fun hu=>k151 p16 hu
   let p18:=fun hu=>k101 hu p10
   let p19:=fun hu=>k386 hu p17 p18
   let p20:=fun hu=>k291 hu p7
   let p21:=fun hu=>k149 p16 hu
   let p22:=nn (fun hu=>k36 p20 p21 hu)
   let p23:=fun hu=>k217 hu p22
   let p24:=nn (fun hu=>k360 p10 hu a0 a1)
   let p25:=fun hu=>k204 p24 hu
   let p26:=fun hu=>k384 hu p23 p17 p25 p3
   let p27:=nn (fun hu=>k2 p19 hu p26)
   let p28:=fun hu=>k75 p27 hu
   let p29:=fun hu=>k78 p27 hu
   let p30:=fun hu=>k379 hu a0 a1
   let p31:=fun hu=>k358 hu p19 p30 p18
   let p32:=nn (fun hu=>k45 hu p29 p31)
   let p33:=fun hu=>k307 hu p32
   let p34:=fun hu=>k207 p24 hu
   let p35:=nn (fun hu=>k43 p33 p34 hu)
   let p36:=fun hu=>k306 p35 hu
   let p37:=nn (fun hu=>k44 hu p28 p36)
   let p38:=fun hu=>k218 hu p37
   let p39:=nn (fun hu=>k24 p38 hu p23)
   let p40:=fun hu=>k153 hu p39
   let p41:=fun hu=>k296 hu p37
   let p42:=nn (fun hu=>k38 p41 p25 hu)
   let p43:=fun hu=>k157 hu p42
   k14 p3 p40 p43
  have k388:c 17 = 1 → c 11 ≠ 1 → c 31 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k213 a0 hu
   let p1:=nn (fun hu=>k66 hu p0 a3)
   let p2:=fun hu=>k158 hu p1
   let p3:=fun hu=>k204 a0 hu
   let p4:=nn (fun hu=>k38 a2 p3 hu)
   let p5:=fun hu=>k157 hu p4
   k14 p2 a1 p5
  have k389:c 39 = 2 → c 32 ≠ 2 → c 49 = 1 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k323 hu a2
   let p1:=fun hu=>k321 hu a0
   let p2:=nn (fun hu=>k48 hu p0 p1)
   let p3:=fun hu=>k240 hu p2
   let p4:=nn (fun hu=>k27 p3 hu a3)
   let p5:=fun hu=>k289 hu a2
   let p6:=fun hu=>k287 hu a0
   let p7:=nn (fun hu=>k35 hu p5 p6)
   let p8:=fun hu=>k282 p7 hu
   let p9:=nn (fun hu=>k39 p8 hu a1)
   k238 p4 p9
  have k390:c 21 = 1 → c 23 ≠ 0 → c 32 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=nn (fun hu=>k39 hu p0 a2)
   let p2:=fun hu=>k282 hu p1
   let p3:=fun hu=>k235 a0 hu
   let p4:=nn (fun hu=>k30 a1 p3 hu)
   let p5:=fun hu=>k252 p4 hu
   k35 p2 a3 p5
  have k391:c 21 = 0 → c 47 = 2 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k337 hu a1
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k262 hu p2
   let p4:=fun hu=>k237 a0 hu
   let p5:=fun hu=>k301 hu a1
   let p6:=nn (fun hu=>k39 p4 hu p5)
   let p7:=fun hu=>k257 hu p6
   let p8:=fun hu=>k240 a0 hu
   let p9:=nn (fun hu=>k48 p8 a2 hu)
   let p10:=fun hu=>k261 hu p9
   k31 p3 p7 p10
  have k392:c 47 = 2 → c 49 = 1 → c 21 ≠ 2 → c 45 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k337 hu a0
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k323 hu a1
   let p5:=fun hu=>k391 hu a0 p4
   let p6:=nn (fun hu=>k27 p5 hu a2)
   let p7:=fun hu=>k301 hu a0
   let p8:=fun hu=>k289 hu a1
   let p9:=nn (fun hu=>k390 p6 hu p7 p8)
   let p10:=fun hu=>k253 p9 hu
   let p11:=fun hu=>k332 hu a5
   let p12:=nn (fun hu=>k53 p10 hu p11)
   let p13:=fun hu=>k224 hu p12
   let p14:=fun hu=>k227 hu a4
   let p15:=nn (fun hu=>k25 hu p13 p14)
   let p16:=fun hu=>k179 hu p15
   let p17:=fun hu=>k184 hu a5
   let p18:=nn (fun hu=>k19 p16 hu p17)
   let p19:=fun hu=>k177 p18 hu
   let p20:=fun hu=>k194 hu a4
   let p21:=nn (fun hu=>k20 hu p19 p20)
   let p22:=fun hu=>k185 p21 hu
   let p23:=fun hu=>k326 hu a5
   let p24:=nn (fun hu=>k52 p22 hu p23)
   let p25:=fun hu=>k271 hu p24
   let p26:=fun hu=>k190 p21 hu
   let p27:=nn (fun hu=>k59 p26 a3 hu)
   let p28:=fun hu=>k276 hu p27
   k33 p3 p25 p28
  have k393:c 32 ≠ 2 → c 23 ≠ 1 → c 4 ≠ 0 → c 32 ≠ 0 → c 49 = 1 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k39 a3 hu a0)
   let p1:=fun hu=>k283 hu p0
   let p2:=fun hu=>k238 hu p0
   let p3:=nn (fun hu=>k27 hu p2 a5)
   let p4:=fun hu=>k234 p3 hu
   let p5:=nn (fun hu=>k30 p4 a1 hu)
   let p6:=fun hu=>k252 p5 hu
   let p7:=nn (fun hu=>k35 hu p1 p6)
   let p8:=fun hu=>k285 p7 hu
   let p9:=fun hu=>k119 hu p5
   let p10:=nn (fun hu=>k9 a2 hu p9)
   let p11:=fun hu=>k124 p10 hu
   let p12:=fun hu=>k389 hu a0 a4 a5
   k50 p8 p11 p12
  have k394:c 49 = 1 → c 21 ≠ 2 → c 45 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k339 hu a0
   let p1:=fun hu=>k392 hu a0 a1 a2 a3 a4
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k310 hu p2
   let p4:=fun hu=>k318 hu a4
   let p5:=nn (fun hu=>k46 p3 hu p4)
   let p6:=fun hu=>k268 hu p5
   let p7:=fun hu=>k336 hu p2
   let p8:=fun hu=>k354 hu
   let p9:=nn (fun hu=>k58 p7 p8 hu)
   let p10:=fun hu=>k274 hu p9
   let p11:=nn (fun hu=>k33 hu p6 p10)
   let p12:=fun hu=>k270 p11 hu
   let p13:=fun hu=>k326 hu a4
   let p14:=nn (fun hu=>k52 p12 hu p13)
   let p15:=fun hu=>k186 hu p14
   let p16:=fun hu=>k194 hu a3
   let p17:=nn (fun hu=>k20 hu p15 p16)
   let p18:=fun hu=>k176 hu p17
   let p19:=fun hu=>k184 hu a4
   let p20:=nn (fun hu=>k19 p18 hu p19)
   let p21:=fun hu=>k180 p20 hu
   let p22:=fun hu=>k227 hu a3
   let p23:=nn (fun hu=>k25 hu p21 p22)
   let p24:=fun hu=>k114 hu p23
   let p25:=fun hu=>k289 hu a0
   let p26:=fun hu=>k223 p23 hu
   let p27:=fun hu=>k332 hu a4
   let p28:=nn (fun hu=>k53 p26 hu p27)
   let p29:=fun hu=>k254 hu p28
   let p30:=fun hu=>k299 hu p2
   let p31:=nn (fun hu=>k393 hu p29 p24 p30 a0 a1)
   let p32:=fun hu=>k284 hu p31
   let p33:=nn (fun hu=>k35 hu p25 p32)
   let p34:=fun hu=>k250 hu p33
   let p35:=nn (fun hu=>k30 p34 p29 hu)
   let p36:=fun hu=>k119 hu p35
   let p37:=nn (fun hu=>k9 p24 hu p36)
   let p38:=fun hu=>k121 p37 hu
   let p39:=fun hu=>k281 hu a3
   let p40:=nn (fun hu=>k34 hu p38 p39)
   let p41:=fun hu=>k230 hu p40
   let p42:=fun hu=>k351 hu
   let p43:=fun hu=>k285 p33 hu
   let p44:=fun hu=>k124 p37 hu
   let p45:=nn (fun hu=>k50 p43 p44 hu)
   let p46:=fun hu=>k233 hu p45
   k26 p41 p42 p46
  have k395:c 15 = 0 → c 26 ≠ 0 → c 45 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=nn (fun hu=>k52 p0 hu a3)
   let p2:=fun hu=>k271 hu p1
   let p3:=fun hu=>k190 a0 hu
   let p4:=nn (fun hu=>k59 p3 a2 hu)
   let p5:=fun hu=>k276 hu p4
   k33 a1 p2 p5
  have k396:c 39 = 2 → c 24 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k351 hu
   let p1:=fun hu=>k233 hu a0
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k228 p2 hu
   let p4:=fun hu=>k321 hu a0
   let p5:=nn (fun hu=>k48 a2 hu p4)
   let p6:=fun hu=>k260 hu p5
   k31 p3 p6 a1
  have k397:c 32 = 2 → c 49 = 0 → c 45 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k338 hu a1
   let p1:=fun hu=>k301 a0 hu
   let p2:=nn (fun hu=>k62 p0 hu p1)
   let p3:=fun hu=>k311 hu p2
   let p4:=fun hu=>k318 hu a4
   let p5:=nn (fun hu=>k46 hu p3 p4)
   let p6:=fun hu=>k267 hu p5
   let p7:=fun hu=>k326 hu a4
   let p8:=fun hu=>k395 hu p6 a2 p7
   let p9:=fun hu=>k194 hu a3
   let p10:=nn (fun hu=>k20 p8 hu p9)
   let p11:=fun hu=>k177 hu p10
   let p12:=fun hu=>k184 hu a4
   let p13:=nn (fun hu=>k19 hu p11 p12)
   let p14:=fun hu=>k179 p13 hu
   let p15:=fun hu=>k227 hu a3
   let p16:=nn (fun hu=>k25 p14 hu p15)
   let p17:=fun hu=>k224 p16 hu
   let p18:=fun hu=>k332 hu a4
   let p19:=nn (fun hu=>k53 hu p17 p18)
   let p20:=fun hu=>k253 hu p19
   let p21:=fun hu=>k288 hu a1
   let p22:=fun hu=>k284 hu a0
   let p23:=nn (fun hu=>k35 p21 hu p22)
   let p24:=fun hu=>k251 hu p23
   let p25:=fun hu=>k286 p23 hu
   let p26:=fun hu=>k258 hu a0
   let p27:=fun hu=>k322 hu a1
   let p28:=fun hu=>k396 hu p26 p27
   let p29:=nn (fun hu=>k50 hu p25 p28)
   let p30:=fun hu=>k123 hu p29
   let p31:=fun hu=>k115 hu p16
   let p32:=nn (fun hu=>k9 p30 p31 hu)
   let p33:=fun hu=>k119 p32 hu
   k30 p20 p24 p33
  have k398:c 32 = 1 → c 24 ≠ 2 → c 47 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k257 hu a0
   let p1:=nn (fun hu=>k31 hu p0 a1)
   let p2:=fun hu=>k262 p1 hu
   let p3:=fun hu=>k354 hu
   let p4:=fun hu=>k300 a0 hu
   let p5:=nn (fun hu=>k62 a2 p4 hu)
   let p6:=fun hu=>k337 hu p5
   k58 p2 p3 p6
  have k399:c 19 = 1 → c 23 ≠ 1 → c 4 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=nn (fun hu=>k53 hu p0 a3)
   let p2:=fun hu=>k253 hu p1
   let p3:=fun hu=>k115 hu a0
   let p4:=nn (fun hu=>k9 a2 p3 hu)
   let p5:=fun hu=>k119 p4 hu
   k30 p2 a1 p5
  have k400:c 26 = 0 → c 47 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=nn (fun hu=>k46 p0 hu a2)
   let p2:=fun hu=>k311 p1 hu
   let p3:=fun hu=>k273 a0 hu
   let p4:=fun hu=>k354 hu
   let p5:=nn (fun hu=>k58 p3 p4 hu)
   let p6:=fun hu=>k337 p5 hu
   k62 a1 p2 p6
  have k401:c 21 = 1 → c 39 ≠ 2 → c 19 = 1 → c 32 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k235 a0 hu
   let p1:=nn (fun hu=>k399 a2 p0 hu a4)
   let p2:=fun hu=>k117 p1 hu
   let p3:=nn (fun hu=>k390 a0 p2 a3 hu)
   let p4:=fun hu=>k123 p1 hu
   let p5:=nn (fun hu=>k50 p4 hu a1)
   k286 p3 p5
  have k402:c 39 ≠ 2 → c 19 = 1 → c 32 ≠ 2 → c 47 ≠ 0 → c 21 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k351 hu
   let p1:=fun hu=>k401 hu a0 a1 a2 a5
   let p2:=nn (fun hu=>k27 hu p1 a4)
   let p3:=fun hu=>k237 p2 hu
   let p4:=nn (fun hu=>k39 p3 hu a2)
   let p5:=nn (fun hu=>k398 p4 hu a3)
   let p6:=fun hu=>k229 hu p5
   let p7:=nn (fun hu=>k26 hu p0 p6)
   let p8:=fun hu=>k232 p7 hu
   let p9:=fun hu=>k300 p4 hu
   let p10:=nn (fun hu=>k62 a3 p9 hu)
   let p11:=nn (fun hu=>k391 p2 p10 hu)
   let p12:=fun hu=>k320 p11 hu
   k50 p8 p12 a0
  have k403:c 50 = 2 → c 45 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k245 hu a0
   let p1:=fun hu=>k394 hu p0 a1 a2 a3
   let p2:=fun hu=>k343 hu a0
   let p3:=nn (fun hu=>k64 hu p1 p2)
   let p4:=fun hu=>k322 hu p3
   let p5:=fun hu=>k338 hu p3
   let p6:=fun hu=>k315 hu a0
   let p7:=fun hu=>k400 hu p5 p6
   let p8:=fun hu=>k326 hu a3
   let p9:=fun hu=>k395 hu p7 a1 p8
   let p10:=fun hu=>k194 hu a2
   let p11:=nn (fun hu=>k20 p9 hu p10)
   let p12:=fun hu=>k177 hu p11
   let p13:=fun hu=>k184 hu a3
   let p14:=nn (fun hu=>k19 hu p12 p13)
   let p15:=fun hu=>k179 p14 hu
   let p16:=fun hu=>k227 hu a2
   let p17:=nn (fun hu=>k25 p15 hu p16)
   let p18:=fun hu=>k397 hu p3 a1 a2 a3
   let p19:=fun hu=>k329 hu a0
   let p20:=nn (fun hu=>k402 hu p17 p18 p5 p0 p19)
   let p21:=fun hu=>k321 hu p20
   let p22:=nn (fun hu=>k48 p4 hu p21)
   let p23:=fun hu=>k241 hu p22
   let p24:=nn (fun hu=>k27 hu p23 p0)
   let p25:=fun hu=>k288 hu p3
   let p26:=fun hu=>k287 hu p20
   let p27:=nn (fun hu=>k35 p25 hu p26)
   let p28:=fun hu=>k283 p27 hu
   let p29:=nn (fun hu=>k39 hu p28 p18)
   k237 p24 p29
  have k404:c 28 = 1 → c 23 ≠ 0 → c 21 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k283 a0 hu
   let p1:=nn (fun hu=>k39 hu p0 a3)
   let p2:=fun hu=>k237 hu p1
   let p3:=fun hu=>k251 hu a0
   let p4:=nn (fun hu=>k30 a1 p3 hu)
   let p5:=fun hu=>k236 hu p4
   k27 p2 a2 p5
  have k405:c 49 = 0 → c 45 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k322 hu a0
   let p1:=fun hu=>k288 hu a0
   let p2:=fun hu=>k341 a0 hu
   let p3:=fun hu=>k403 hu a1 a2 a3
   let p4:=nn (fun hu=>k65 p2 hu p3)
   let p5:=fun hu=>k328 hu p4
   let p6:=fun hu=>k332 hu a3
   let p7:=nn (fun hu=>k53 hu p5 p6)
   let p8:=fun hu=>k253 hu p7
   let p9:=fun hu=>k244 hu p4
   let p10:=fun hu=>k397 hu a0 a1 a2 a3
   let p11:=fun hu=>k404 hu p8 p9 p10
   let p12:=nn (fun hu=>k35 p1 p11 hu)
   let p13:=fun hu=>k287 p12 hu
   let p14:=fun hu=>k223 hu p7
   let p15:=fun hu=>k227 hu a2
   let p16:=nn (fun hu=>k25 p14 hu p15)
   let p17:=fun hu=>k338 hu a0
   let p18:=nn (fun hu=>k402 p13 p16 p10 p17 hu p6)
   let p19:=fun hu=>k242 p18 hu
   let p20:=nn (fun hu=>k48 p0 hu p19)
   let p21:=fun hu=>k260 hu p20
   let p22:=fun hu=>k320 p20 hu
   let p23:=nn (fun hu=>k50 hu p22 p13)
   let p24:=fun hu=>k232 hu p23
   let p25:=fun hu=>k351 hu
   let p26:=nn (fun hu=>k26 p24 p25 hu)
   let p27:=fun hu=>k229 p26 hu
   let p28:=nn (fun hu=>k31 hu p21 p27)
   let p29:=fun hu=>k398 hu p27 p17
   let p30:=nn (fun hu=>k39 hu p29 p10)
   k256 p28 p30
  have k406:c 32 = 0 → c 32 ≠ 2 → c 21 ≠ 1 → c 45 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k405 hu a3 a4 a5
   let p1:=fun hu=>k299 a0 hu
   let p2:=fun hu=>k318 hu a5
   let p3:=fun hu=>k400 hu p1 p2
   let p4:=fun hu=>k326 hu a5
   let p5:=fun hu=>k395 hu p3 a3 p4
   let p6:=fun hu=>k194 hu a4
   let p7:=nn (fun hu=>k20 p5 hu p6)
   let p8:=fun hu=>k177 hu p7
   let p9:=fun hu=>k184 hu a5
   let p10:=nn (fun hu=>k19 hu p8 p9)
   let p11:=fun hu=>k179 p10 hu
   let p12:=fun hu=>k227 hu a4
   let p13:=nn (fun hu=>k25 p11 hu p12)
   let p14:=fun hu=>k224 p13 hu
   let p15:=fun hu=>k332 hu a5
   let p16:=nn (fun hu=>k53 hu p14 p15)
   let p17:=fun hu=>k327 p16 hu
   let p18:=fun hu=>k403 hu a3 a4 a5
   let p19:=nn (fun hu=>k65 p17 hu p18)
   let p20:=fun hu=>k342 hu p19
   let p21:=fun hu=>k282 hu a0
   let p22:=fun hu=>k253 hu p16
   let p23:=fun hu=>k404 hu p22 a2 a1
   let p24:=nn (fun hu=>k35 p21 p23 hu)
   let p25:=fun hu=>k290 p24 hu
   k64 p0 p20 p25
  have k407:c 49 = 1 → c 38 ≠ 2 → c 24 ≠ 1 → c 45 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k342 a0 hu
   let p1:=fun hu=>k403 hu a3 a4 a5
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k327 hu p2
   let p4:=fun hu=>k332 hu a5
   let p5:=nn (fun hu=>k53 p3 hu p4)
   let p6:=fun hu=>k224 hu p5
   let p7:=fun hu=>k227 hu a4
   let p8:=nn (fun hu=>k25 hu p6 p7)
   let p9:=fun hu=>k179 hu p8
   let p10:=fun hu=>k184 hu a5
   let p11:=nn (fun hu=>k19 p9 hu p10)
   let p12:=fun hu=>k354 hu
   let p13:=fun hu=>k323 hu a0
   let p14:=nn (fun hu=>k48 hu p13 a1)
   let p15:=fun hu=>k259 hu p14
   let p16:=nn (fun hu=>k31 p15 a2 hu)
   let p17:=fun hu=>k263 p16 hu
   let p18:=nn (fun hu=>k58 hu p12 p17)
   let p19:=fun hu=>k273 hu p18
   let p20:=fun hu=>k326 hu a5
   let p21:=fun hu=>k395 hu p19 a3 p20
   let p22:=fun hu=>k194 hu a4
   let p23:=nn (fun hu=>k20 p21 hu p22)
   k177 p11 p23
  have k408:c 21 = 2 → c 32 = 1 → c 45 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k283 hu a1
   let p1:=fun hu=>k405 hu a2 a3 a4
   let p2:=fun hu=>k242 a0 hu
   let p3:=fun hu=>k257 hu a1
   let p4:=fun hu=>k407 hu p2 p3 a2 a3 a4
   let p5:=nn (fun hu=>k64 p1 p4 hu)
   let p6:=fun hu=>k290 hu p5
   let p7:=nn (fun hu=>k35 hu p0 p6)
   let p8:=fun hu=>k250 hu p7
   let p9:=fun hu=>k236 a0 hu
   let p10:=nn (fun hu=>k30 p8 hu p9)
   let p11:=fun hu=>k254 p10 hu
   let p12:=fun hu=>k332 hu a4
   let p13:=nn (fun hu=>k53 hu p11 p12)
   let p14:=fun hu=>k300 a1 hu
   let p15:=fun hu=>k340 hu p5
   let p16:=nn (fun hu=>k62 hu p14 p15)
   let p17:=fun hu=>k310 hu p16
   let p18:=fun hu=>k318 hu a4
   let p19:=nn (fun hu=>k46 p17 hu p18)
   let p20:=fun hu=>k314 p19 hu
   let p21:=fun hu=>k245 a0 hu
   let p22:=nn (fun hu=>k65 hu p20 p21)
   k327 p13 p22
  have k409:c 32 = 1 → c 21 ≠ 1 → c 45 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k408 hu a0 a2 a3 a4
   let p1:=nn (fun hu=>k27 hu a1 p0)
   let p2:=fun hu=>k243 p1 hu
   let p3:=fun hu=>k403 hu a2 a3 a4
   let p4:=nn (fun hu=>k65 p2 hu p3)
   let p5:=fun hu=>k314 hu p4
   let p6:=fun hu=>k318 hu a4
   let p7:=nn (fun hu=>k46 hu p5 p6)
   let p8:=fun hu=>k300 a0 hu
   let p9:=fun hu=>k405 hu a2 a3 a4
   let p10:=fun hu=>k394 hu p0 a2 a3 a4
   let p11:=nn (fun hu=>k64 p9 p10 hu)
   let p12:=fun hu=>k340 hu p11
   let p13:=nn (fun hu=>k62 hu p8 p12)
   k310 p7 p13
  have k410:c 39 = 0 → c 19 = 1 → c 28 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 hu a0
   let p1:=nn (fun hu=>k399 a1 hu p0 a3)
   let p2:=fun hu=>k285 hu a0
   let p3:=nn (fun hu=>k35 p2 hu a2)
   k251 p1 p3
  have k411:c 28 = 1 → c 39 ≠ 0 → c 23 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k251 hu a0
   let p1:=nn (fun hu=>k30 a2 p0 hu)
   let p2:=fun hu=>k236 hu p1
   let p3:=nn (fun hu=>k27 hu a3 p2)
   let p4:=fun hu=>k286 a0 hu
   let p5:=nn (fun hu=>k50 a1 p4 hu)
   let p6:=nn (fun hu=>k404 a0 a2 a3 hu)
   let p7:=fun hu=>k258 hu p6
   let p8:=nn (fun hu=>k396 p5 p7 hu)
   k240 p3 p8
  have k412:c 50 = 1 → c 32 ≠ 1 → c 21 ≠ 1 → c 49 ≠ 0 → c 19 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k328 hu a0
   let p1:=nn (fun hu=>k53 hu p0 a5)
   let p2:=fun hu=>k223 hu p1
   let p3:=nn (fun hu=>k25 p2 hu a4)
   let p4:=fun hu=>k342 hu a0
   let p5:=nn (fun hu=>k64 a3 p4 hu)
   let p6:=fun hu=>k290 hu p5
   let p7:=fun hu=>k410 hu p3 p6 a5
   let p8:=fun hu=>k253 hu p1
   let p9:=fun hu=>k411 hu p7 p8 a2
   let p10:=nn (fun hu=>k35 hu p9 p6)
   let p11:=fun hu=>k282 p10 hu
   let p12:=nn (fun hu=>k39 p11 a1 hu)
   let p13:=fun hu=>k239 hu p12
   let p14:=nn (fun hu=>k27 hu a2 p13)
   let p15:=fun hu=>k240 p14 hu
   let p16:=fun hu=>k324 hu p5
   let p17:=nn (fun hu=>k48 p15 hu p16)
   let p18:=fun hu=>k258 hu p12
   let p19:=fun hu=>k396 hu p18 p15
   let p20:=nn (fun hu=>k50 p7 hu p19)
   k320 p17 p20
  have k413:c 21 ≠ 1 → c 45 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k409 hu a0 a1 a2 a3
   let p1:=fun hu=>k405 hu a1 a2 a3
   let p2:=fun hu=>k227 hu a2
   let p3:=fun hu=>k332 hu a3
   let p4:=fun hu=>k412 hu p0 a0 p1 p2 p3
   let p5:=fun hu=>k403 hu a1 a2 a3
   let p6:=nn (fun hu=>k65 hu p4 p5)
   let p7:=fun hu=>k243 hu p6
   let p8:=nn (fun hu=>k27 p7 a0 hu)
   let p9:=fun hu=>k239 p8 hu
   let p10:=fun hu=>k406 hu p9 a0 a1 a2 a3
   k39 p10 p0 p9
  have k414:c 4 = 1 → c 39 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k121 a0 hu
   let p1:=nn (fun hu=>k34 hu p0 a2)
   let p2:=fun hu=>k230 hu p1
   let p3:=fun hu=>k351 hu
   let p4:=fun hu=>k124 a0 hu
   let p5:=nn (fun hu=>k50 a1 p4 hu)
   let p6:=fun hu=>k233 hu p5
   k26 p2 p3 p6
  have k415:c 45 ≠ 1 → c 53 = 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k413 hu a0 a1 a2)
   let p1:=fun hu=>k235 p0 hu
   let p2:=fun hu=>k244 p0 hu
   let p3:=fun hu=>k403 hu a0 a1 a2
   let p4:=nn (fun hu=>k65 hu p2 p3)
   let p5:=fun hu=>k327 hu p4
   let p6:=fun hu=>k332 hu a2
   let p7:=nn (fun hu=>k53 p5 hu p6)
   let p8:=fun hu=>k224 hu p7
   let p9:=fun hu=>k227 hu a1
   let p10:=nn (fun hu=>k25 hu p8 p9)
   let p11:=fun hu=>k114 hu p10
   let p12:=fun hu=>k241 p0 hu
   let p13:=fun hu=>k405 hu a0 a1 a2
   let p14:=fun hu=>k28 p0 hu
   let p15:=fun hu=>k394 hu p14 a0 a1 a2
   let p16:=nn (fun hu=>k64 p13 p15 hu)
   let p17:=fun hu=>k324 hu p16
   let p18:=nn (fun hu=>k48 hu p12 p17)
   let p19:=fun hu=>k319 p18 hu
   let p20:=fun hu=>k281 hu a1
   let p21:=fun hu=>k414 hu p19 p20
   let p22:=nn (fun hu=>k9 p11 p21 hu)
   let p23:=fun hu=>k119 p22 hu
   let p24:=nn (fun hu=>k30 hu p1 p23)
   let p25:=fun hu=>k250 p24 hu
   let p26:=fun hu=>k125 p22 hu
   let p27:=nn (fun hu=>k50 p19 hu p26)
   let p28:=fun hu=>k286 hu p27
   let p29:=fun hu=>k290 hu p16
   k35 p25 p28 p29
  have k416:c 36 = 0 → c 12 ≠ 1 → c 16 = 2 → c 35 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k352 hu
   let p1:=fun hu=>k199 a2 hu
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k302 p2 hu
   let p4:=fun hu=>k387 hu a4
   let p5:=nn (fun hu=>k67 p3 hu p4)
   let p6:=fun hu=>k171 hu p5
   let p7:=fun hu=>k175 hu a4
   let p8:=nn (fun hu=>k18 hu p6 p7)
   let p9:=fun hu=>k86 hu p8
   let p10:=nn (fun hu=>k356 a0 hu p9 a1)
   let p11:=fun hu=>k335 hu a4
   let p12:=nn (fun hu=>k359 p10 p9 hu p11)
   let p13:=fun hu=>k307 hu a0
   let p14:=fun hu=>k207 p12 hu
   let p15:=nn (fun hu=>k43 p13 p14 hu)
   let p16:=fun hu=>k306 p15 hu
   let p17:=nn (fun hu=>k44 hu a3 p16)
   let p18:=fun hu=>k296 hu p17
   let p19:=fun hu=>k346 hu a4
   let p20:=nn (fun hu=>k388 p12 hu p18 p19)
   let p21:=fun hu=>k218 hu p17
   let p22:=fun hu=>k291 hu p2
   let p23:=fun hu=>k349 hu
   let p24:=fun hu=>k148 hu a2
   let p25:=nn (fun hu=>k13 p23 hu p24)
   let p26:=fun hu=>k149 p25 hu
   let p27:=nn (fun hu=>k36 p22 p26 hu)
   let p28:=fun hu=>k217 hu p27
   let p29:=nn (fun hu=>k24 p21 hu p28)
   k153 p20 p29
  have k417:c 0 ≠ 0 → c 36 ≠ 0 → c 12 ≠ 1 → c 18 ≠ 2 → c 46 ≠ 1 → c 1 ≠ 0 → c 11 ≠ 0 → c 2 ≠ 2 → c 35 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k358 hu a0 a2 a7
   let p1:=nn (fun hu=>k45 a1 hu p0)
   let p2:=fun hu=>k78 hu p1
   let p3:=nn (fun hu=>k2 a0 p2 hu)
   let p4:=nn (fun hu=>k384 p3 a3 a4 hu a6)
   let p5:=fun hu=>k204 hu p4
   let p6:=nn (fun hu=>k385 a0 a1 hu a8 a7 a2)
   let p7:=fun hu=>k208 hu p6
   let p8:=nn (fun hu=>k22 hu p5 p7)
   let p9:=fun hu=>k265 hu p1
   let p10:=fun hu=>k359 hu a5 p5 a9
   let p11:=nn (fun hu=>k32 hu p9 p10)
   k200 p8 p11
  have k418:c 48 = 2 → c 35 ≠ 1 → c 22 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k249 hu a0
   let p2:=nn (fun hu=>k29 hu a2 p1)
   let p3:=fun hu=>k195 hu p2
   let p4:=fun hu=>k348 hu
   let p5:=fun hu=>k136 hu a0
   let p6:=nn (fun hu=>k11 p4 hu p5)
   let p7:=fun hu=>k133 p6 hu
   let p8:=nn (fun hu=>k21 p3 p7 hu)
   let p9:=fun hu=>k148 hu p8
   let p10:=nn (fun hu=>k13 p0 hu p9)
   let p11:=fun hu=>k151 p10 hu
   let p12:=fun hu=>k101 hu a0
   let p13:=fun hu=>k386 hu p11 p12
   let p14:=fun hu=>k352 hu
   let p15:=fun hu=>k199 p8 hu
   let p16:=nn (fun hu=>k42 hu p14 p15)
   let p17:=fun hu=>k302 p16 hu
   let p18:=fun hu=>k387 hu a3
   let p19:=nn (fun hu=>k67 p17 hu p18)
   let p20:=fun hu=>k171 hu p19
   let p21:=fun hu=>k175 hu a3
   let p22:=nn (fun hu=>k18 hu p20 p21)
   let p23:=fun hu=>k167 p22 hu
   let p24:=fun hu=>k295 hu a0
   let p25:=nn (fun hu=>k37 p23 hu p24)
   let p26:=fun hu=>k162 hu p25
   let p27:=fun hu=>k416 hu p26 p8 a1 a3
   let p28:=fun hu=>k291 hu p16
   let p29:=fun hu=>k149 p10 hu
   let p30:=nn (fun hu=>k36 p28 p29 hu)
   let p31:=fun hu=>k217 hu p30
   let p32:=fun hu=>k86 hu p22
   let p33:=fun hu=>k109 hu p19
   let p34:=fun hu=>k113 hu a3
   let p35:=nn (fun hu=>k7 hu p33 p34)
   let p36:=fun hu=>k102 p35 hu
   let p37:=fun hu=>k335 hu a3
   k417 p13 p27 p26 p31 p11 p32 p36 p12 a1 p37
  have k419:c 12 = 2 → c 48 ≠ 2 → c 22 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k98 hu a0
   let p1:=fun hu=>k381 hu p0 a2
   let p2:=nn (fun hu=>k63 p1 hu a1)
   let p3:=fun hu=>k294 hu p2
   let p4:=fun hu=>k163 a0 hu
   let p5:=nn (fun hu=>k37 hu p3 p4)
   let p6:=fun hu=>k143 hu p5
   let p7:=fun hu=>k350 hu
   let p8:=fun hu=>k348 hu
   let p9:=fun hu=>k135 hu p2
   let p10:=nn (fun hu=>k11 p8 p9 hu)
   let p11:=fun hu=>k132 p10 hu
   k12 p6 p7 p11
  have k420:c 2 ≠ 2 → c 2 ≠ 0 → c 48 ≠ 2 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k381 hu a0 a3
   let p1:=nn (fun hu=>k5 a1 hu a0)
   let p2:=fun hu=>k100 p1 hu
   k63 p0 p2 a2
  have k421:c 10 = 1 → c 29 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k21 hu p0 a2)
   let p2:=fun hu=>k198 p1 hu
   let p3:=fun hu=>k352 hu
   let p4:=fun hu=>k149 a0 hu
   let p5:=nn (fun hu=>k36 a1 p4 hu)
   let p6:=fun hu=>k292 p5 hu
   k42 p2 p3 p6
  have k422:c 29 ≠ 0 → c 46 ≠ 1 → c 0 ≠ 2 → c 36 ≠ 0 → c 16 ≠ 2 → c 35 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k421 hu a0 a4
   let p2:=nn (fun hu=>k13 p0 p1 hu)
   let p3:=fun hu=>k150 p2 hu
   let p4:=nn (fun hu=>k36 a0 hu p3)
   let p5:=fun hu=>k152 p2 hu
   let p6:=nn (fun hu=>k60 hu a1 p5)
   let p7:=fun hu=>k221 hu p6
   let p8:=fun hu=>k113 hu a6
   let p9:=nn (fun hu=>k361 p4 p7 hu p8)
   let p10:=fun hu=>k159 p9 hu
   let p11:=fun hu=>k346 hu a6
   let p12:=nn (fun hu=>k66 hu p10 p11)
   let p13:=fun hu=>k212 hu p12
   let p14:=fun hu=>k216 hu p4
   let p15:=nn (fun hu=>k24 p7 p14 hu)
   let p16:=fun hu=>k220 p15 hu
   let p17:=nn (fun hu=>k44 hu a5 p16)
   let p18:=fun hu=>k304 hu p17
   let p19:=fun hu=>k80 hu p6
   let p20:=nn (fun hu=>k2 p19 hu a2)
   let p21:=fun hu=>k78 p20 hu
   let p22:=nn (fun hu=>k45 a3 p21 hu)
   let p23:=fun hu=>k309 hu p22
   let p24:=nn (fun hu=>k43 p18 hu p23)
   let p25:=fun hu=>k207 hu p24
   let p26:=fun hu=>k296 hu p17
   let p27:=fun hu=>k156 p9 hu
   let p28:=nn (fun hu=>k38 p26 p27 hu)
   let p29:=fun hu=>k205 hu p28
   k22 p13 p25 p29
  have k423:c 12 = 0 → c 35 ≠ 1 → c 22 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k161 a0 hu
   let p1:=fun hu=>k347 hu
   let p2:=fun hu=>k96 hu a0
   let p3:=fun hu=>k418 hu a1 a2 a3
   let p4:=nn (fun hu=>k420 hu p2 p3 a2)
   let p5:=fun hu=>k95 p4 hu
   let p6:=nn (fun hu=>k10 p1 hu p5)
   let p7:=fun hu=>k129 p6 hu
   let p8:=fun hu=>k73 hu p4
   let p9:=fun hu=>k164 a0 hu
   let p10:=fun hu=>k362 hu a2 p3
   let p11:=nn (fun hu=>k422 hu p7 p8 p9 p10 a1 a3)
   let p12:=fun hu=>k105 hu p11
   let p13:=fun hu=>k113 hu a3
   let p14:=nn (fun hu=>k7 p12 hu p13)
   let p15:=fun hu=>k109 p14 hu
   let p16:=fun hu=>k387 hu a3
   let p17:=nn (fun hu=>k67 hu p15 p16)
   let p18:=fun hu=>k170 hu p17
   let p19:=fun hu=>k175 hu a3
   let p20:=nn (fun hu=>k18 p18 hu p19)
   let p21:=fun hu=>k168 p20 hu
   let p22:=fun hu=>k145 hu p17
   let p23:=fun hu=>k350 hu
   let p24:=nn (fun hu=>k12 p22 p23 hu)
   let p25:=fun hu=>k144 p24 hu
   k37 p0 p21 p25
  have k424:c 9 = 2 → c 30 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k144 a0 hu
   let p1:=nn (fun hu=>k37 hu a1 p0)
   let p2:=fun hu=>k293 p1 hu
   let p3:=fun hu=>k348 hu
   let p4:=fun hu=>k132 hu a0
   let p5:=nn (fun hu=>k11 p3 hu p4)
   let p6:=fun hu=>k135 p5 hu
   k63 p2 p6 a2
  have k425:c 2 = 2 → c 25 ≠ 2 → c 29 ≠ 0 → c 16 ≠ 2 → c 35 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k421 hu a2 a3
   let p2:=nn (fun hu=>k13 p0 p1 hu)
   let p3:=fun hu=>k150 p2 hu
   let p4:=nn (fun hu=>k36 a2 hu p3)
   let p5:=fun hu=>k347 hu
   let p6:=fun hu=>k95 a0 hu
   let p7:=nn (fun hu=>k10 p5 hu p6)
   let p8:=fun hu=>k129 p7 hu
   let p9:=fun hu=>k152 p2 hu
   let p10:=nn (fun hu=>k60 hu p8 p9)
   let p11:=fun hu=>k221 hu p10
   let p12:=fun hu=>k113 hu a5
   let p13:=nn (fun hu=>k361 p4 p11 hu p12)
   let p14:=fun hu=>k159 p13 hu
   let p15:=fun hu=>k346 hu a5
   let p16:=nn (fun hu=>k66 hu p14 p15)
   let p17:=fun hu=>k212 hu p16
   let p18:=fun hu=>k73 hu a0
   let p19:=nn (fun hu=>k422 a2 p8 p18 hu a3 a4 a5)
   let p20:=fun hu=>k264 hu p19
   let p21:=nn (fun hu=>k32 p20 hu a1)
   let p22:=fun hu=>k201 hu p21
   let p23:=nn (fun hu=>k22 p17 p22 hu)
   let p24:=fun hu=>k216 hu p4
   let p25:=nn (fun hu=>k24 p11 p24 hu)
   let p26:=fun hu=>k220 p25 hu
   let p27:=nn (fun hu=>k44 hu a4 p26)
   let p28:=fun hu=>k296 hu p27
   let p29:=fun hu=>k156 p13 hu
   let p30:=nn (fun hu=>k38 p28 p29 hu)
   k205 p23 p30
  have k426:c 18 ≠ 0 → c 17 ≠ 1 → c 29 = 1 → c 35 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k113 hu a4
   let p1:=nn (fun hu=>k361 a2 a0 hu p0)
   let p2:=fun hu=>k159 p1 hu
   let p3:=fun hu=>k346 hu a4
   let p4:=nn (fun hu=>k66 hu p2 p3)
   let p5:=fun hu=>k212 hu p4
   let p6:=nn (fun hu=>k22 p5 a1 hu)
   let p7:=fun hu=>k216 hu a2
   let p8:=nn (fun hu=>k24 a0 p7 hu)
   let p9:=fun hu=>k220 p8 hu
   let p10:=nn (fun hu=>k44 hu a3 p9)
   let p11:=fun hu=>k296 hu p10
   let p12:=fun hu=>k156 p1 hu
   let p13:=nn (fun hu=>k38 p11 p12 hu)
   k205 p6 p13
  have k427:c 18 = 0 → c 0 ≠ 0 → c 46 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k221 a0 hu
   let p1:=nn (fun hu=>k60 p0 hu a2)
   let p2:=fun hu=>k81 hu p1
   let p3:=fun hu=>k218 a0 hu
   let p4:=nn (fun hu=>k44 p3 a3 hu)
   let p5:=fun hu=>k76 hu p4
   k2 a1 p2 p5
  have k428:c 35 ≠ 1 → c 22 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k423 hu a0 a1 a2
   let p1:=fun hu=>k418 hu a0 a1 a2
   let p2:=fun hu=>k419 hu p1 a1
   let p3:=nn (fun hu=>k17 p0 hu p2)
   let p4:=fun hu=>k97 hu p3
   let p5:=fun hu=>k350 hu
   let p6:=fun hu=>k162 p3 hu
   let p7:=fun hu=>k424 hu p6 p1
   let p8:=nn (fun hu=>k12 hu p5 p7)
   let p9:=fun hu=>k145 p8 hu
   let p10:=fun hu=>k387 hu a2
   let p11:=nn (fun hu=>k67 p9 hu p10)
   let p12:=fun hu=>k171 hu p11
   let p13:=fun hu=>k175 hu a2
   let p14:=nn (fun hu=>k18 hu p12 p13)
   let p15:=fun hu=>k86 hu p14
   let p16:=fun hu=>k84 hu p3
   let p17:=nn (fun hu=>k4 p15 p16 hu)
   let p18:=fun hu=>k90 p17 hu
   let p19:=fun hu=>k109 hu p11
   let p20:=fun hu=>k113 hu a2
   let p21:=nn (fun hu=>k7 hu p19 p20)
   let p22:=fun hu=>k105 p21 hu
   let p23:=fun hu=>k362 hu a1 p1
   let p24:=fun hu=>k425 hu p18 p22 p23 a0 a2
   let p25:=nn (fun hu=>k5 hu p4 p24)
   let p26:=fun hu=>k71 hu p25
   let p27:=fun hu=>k349 hu
   let p28:=fun hu=>k421 hu p22 p23
   let p29:=nn (fun hu=>k13 p27 p28 hu)
   let p30:=fun hu=>k152 p29 hu
   let p31:=fun hu=>k427 hu p26 p30 a0
   let p32:=fun hu=>k150 p29 hu
   let p33:=nn (fun hu=>k36 p22 hu p32)
   let p34:=nn (fun hu=>k426 p31 hu p33 a0 a2)
   let p35:=fun hu=>k201 p34 hu
   let p36:=nn (fun hu=>k32 hu p35 p18)
   let p37:=fun hu=>k264 p36 hu
   let p38:=fun hu=>k165 p3 hu
   let p39:=fun hu=>k216 hu p33
   let p40:=nn (fun hu=>k24 p31 p39 hu)
   let p41:=fun hu=>k220 p40 hu
   let p42:=nn (fun hu=>k44 hu a0 p41)
   let p43:=fun hu=>k304 hu p42
   let p44:=fun hu=>k207 p34 hu
   let p45:=nn (fun hu=>k43 p43 p44 hu)
   let p46:=fun hu=>k309 p45 hu
   k45 p37 p38 p46
  have k429:c 12 = 1 → c 36 ≠ 2 → c 25 ≠ 1 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=nn (fun hu=>k45 hu p0 a1)
   let p2:=fun hu=>k264 hu p1
   let p3:=fun hu=>k84 hu a0
   let p4:=nn (fun hu=>k4 a3 p3 hu)
   let p5:=fun hu=>k90 p4 hu
   k32 p2 a2 p5
  have k430:c 48 = 2 → c 16 ≠ 2 → c 22 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k249 hu a0
   let p1:=nn (fun hu=>k29 hu a2 p0)
   let p2:=fun hu=>k195 hu p1
   let p3:=fun hu=>k348 hu
   let p4:=fun hu=>k136 hu a0
   let p5:=nn (fun hu=>k11 p3 hu p4)
   let p6:=fun hu=>k133 p5 hu
   k21 p2 p6 a1
  have k431:c 2 = 2 → c 46 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k73 hu a0
   let p1:=nn (fun hu=>k2 hu a2 p0)
   let p2:=fun hu=>k80 p1 hu
   let p3:=fun hu=>k347 hu
   let p4:=fun hu=>k95 a0 hu
   let p5:=nn (fun hu=>k10 p3 hu p4)
   let p6:=fun hu=>k129 p5 hu
   k60 p2 p6 a1
  have k432:c 29 = 1 → c 22 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k106 hu a0
   let p1:=fun hu=>k113 hu a2
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k102 p2 hu
   let p4:=fun hu=>k349 hu
   let p5:=fun hu=>k149 hu a0
   let p6:=nn (fun hu=>k13 p4 p5 hu)
   let p7:=fun hu=>k152 p6 hu
   let p8:=nn (fun hu=>k428 hu a1 a2)
   let p9:=fun hu=>k75 hu p8
   let p10:=fun hu=>k431 hu p7 p9
   let p11:=fun hu=>k148 p6 hu
   let p12:=fun hu=>k430 hu p11 a1
   let p13:=nn (fun hu=>k420 p10 hu p12 a1)
   let p14:=fun hu=>k96 p13 hu
   let p15:=fun hu=>k419 hu p12 a1
   let p16:=nn (fun hu=>k17 p14 hu p15)
   let p17:=fun hu=>k71 hu p13
   let p18:=nn (fun hu=>k2 p17 p9 hu)
   let p19:=fun hu=>k79 p18 hu
   let p20:=fun hu=>k108 p2 hu
   let p21:=fun hu=>k387 hu a2
   let p22:=nn (fun hu=>k67 p20 hu p21)
   let p23:=fun hu=>k171 hu p22
   let p24:=fun hu=>k175 hu a2
   let p25:=nn (fun hu=>k18 hu p23 p24)
   let p26:=fun hu=>k86 hu p25
   let p27:=nn (fun hu=>k429 p16 p19 hu p26)
   let p28:=fun hu=>k201 hu p27
   let p29:=fun hu=>k165 p16 hu
   let p30:=nn (fun hu=>k45 hu p29 p19)
   let p31:=fun hu=>k307 hu p30
   let p32:=fun hu=>k305 hu p8
   let p33:=nn (fun hu=>k43 p31 p32 hu)
   let p34:=fun hu=>k208 hu p33
   let p35:=nn (fun hu=>k22 hu p28 p34)
   let p36:=fun hu=>k212 p35 hu
   let p37:=fun hu=>k346 hu a2
   let p38:=nn (fun hu=>k66 p36 hu p37)
   let p39:=fun hu=>k159 hu p38
   let p40:=fun hu=>k203 p35 hu
   let p41:=fun hu=>k297 hu p8
   let p42:=nn (fun hu=>k38 p40 p41 hu)
   let p43:=fun hu=>k157 hu p42
   k14 p3 p39 p43
  have k433:c 10 = 2 → c 22 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k432 hu a1 a2
   let p1:=fun hu=>k150 a0 hu
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k105 hu p2
   let p4:=fun hu=>k113 hu a2
   let p5:=nn (fun hu=>k7 p3 hu p4)
   let p6:=fun hu=>k109 p5 hu
   let p7:=fun hu=>k387 hu a2
   let p8:=nn (fun hu=>k67 hu p6 p7)
   let p9:=fun hu=>k145 hu p8
   let p10:=fun hu=>k350 hu
   let p11:=fun hu=>k152 a0 hu
   let p12:=nn (fun hu=>k428 hu a1 a2)
   let p13:=fun hu=>k75 hu p12
   let p14:=fun hu=>k431 hu p11 p13
   let p15:=fun hu=>k381 hu p14 a1
   let p16:=fun hu=>k148 a0 hu
   let p17:=fun hu=>k430 hu p16 a1
   let p18:=nn (fun hu=>k63 p15 hu p17)
   let p19:=fun hu=>k294 hu p18
   let p20:=fun hu=>k424 hu p19 p17
   k12 p9 p10 p20
  have k434:c 46 ≠ 2 → c 22 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k432 hu a1 a2
   let p1:=fun hu=>k349 hu
   let p2:=fun hu=>k433 hu a1 a2
   let p3:=nn (fun hu=>k13 p1 hu p2)
   let p4:=fun hu=>k151 p3 hu
   let p5:=nn (fun hu=>k60 hu p4 a0)
   let p6:=fun hu=>k221 hu p5
   let p7:=nn (fun hu=>k428 hu a1 a2)
   let p8:=fun hu=>k219 hu p7
   let p9:=nn (fun hu=>k24 p6 p8 hu)
   let p10:=fun hu=>k217 p9 hu
   let p11:=nn (fun hu=>k36 hu p0 p10)
   let p12:=fun hu=>k105 hu p11
   let p13:=fun hu=>k113 hu a2
   let p14:=nn (fun hu=>k7 p12 hu p13)
   let p15:=fun hu=>k109 p14 hu
   let p16:=fun hu=>k387 hu a2
   let p17:=nn (fun hu=>k67 hu p15 p16)
   let p18:=fun hu=>k145 hu p17
   let p19:=fun hu=>k350 hu
   let p20:=fun hu=>k75 hu p7
   let p21:=fun hu=>k431 hu a0 p20
   let p22:=fun hu=>k381 hu p21 a1
   let p23:=fun hu=>k291 p11 hu
   let p24:=fun hu=>k352 hu
   let p25:=nn (fun hu=>k42 p23 p24 hu)
   let p26:=fun hu=>k199 hu p25
   let p27:=fun hu=>k430 hu p26 a1
   let p28:=nn (fun hu=>k63 p22 hu p27)
   let p29:=fun hu=>k294 hu p28
   let p30:=fun hu=>k424 hu p29 p27
   k12 p18 p19 p30
  have k435:c 22 ≠ 1 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k433 hu a0 a1
   let p2:=nn (fun hu=>k13 p0 hu p1)
   let p3:=nn (fun hu=>k428 hu a0 a1)
   let p4:=fun hu=>k219 hu p3
   let p5:=nn (fun hu=>k434 hu a0 a1)
   let p6:=fun hu=>k222 hu p5
   let p7:=nn (fun hu=>k24 hu p4 p6)
   let p8:=fun hu=>k215 p7 hu
   let p9:=nn (fun hu=>k421 p2 p8 hu)
   let p10:=fun hu=>k75 hu p3
   let p11:=fun hu=>k82 hu p5
   let p12:=nn (fun hu=>k2 hu p10 p11)
   let p13:=fun hu=>k61 hu p5
   let p14:=nn (fun hu=>k386 p12 p13 hu)
   let p15:=fun hu=>k101 p14 hu
   k362 p9 a0 p15
  have k436:c 21 = 1 → c 27 ≠ 2 → c 23 ≠ 2 → c 19 ≠ 2 → c 4 ≠ 0 → c 28 ≠ 1 → c 54 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=fun hu=>k235 a0 hu
   let p2:=nn (fun hu=>k30 hu p1 a2)
   let p3:=fun hu=>k250 p2 hu
   let p4:=nn (fun hu=>k35 p3 a5 hu)
   let p5:=fun hu=>k284 p4 hu
   let p6:=nn (fun hu=>k39 hu p0 p5)
   let p7:=fun hu=>k299 p6 hu
   let p8:=fun hu=>k318 hu a6
   let p9:=fun hu=>k400 hu p7 p8
   let p10:=fun hu=>k326 hu a6
   let p11:=fun hu=>k395 hu p9 a7 p10
   let p12:=fun hu=>k332 hu a6
   let p13:=fun hu=>k399 hu p1 a4 p12
   let p14:=nn (fun hu=>k25 hu p13 a3)
   let p15:=fun hu=>k179 hu p14
   let p16:=fun hu=>k184 hu a6
   let p17:=nn (fun hu=>k19 p15 hu p16)
   let p18:=fun hu=>k177 p17 hu
   let p19:=fun hu=>k226 p14 hu
   let p20:=fun hu=>k415 a7 hu a6
   let p21:=nn (fun hu=>k68 p19 hu p20)
   let p22:=fun hu=>k280 hu p21
   let p23:=nn (fun hu=>k34 hu p22 a1)
   let p24:=fun hu=>k277 p23 hu
   let p25:=fun hu=>k353 hu
   let p26:=nn (fun hu=>k57 p24 p25 hu)
   let p27:=fun hu=>k189 hu p26
   k20 p11 p18 p27
  have k437:c 19 = 0 → c 32 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 0 → c 54 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k226 a0 hu
   let p1:=fun hu=>k415 a5 hu a4
   let p2:=nn (fun hu=>k68 p0 hu p1)
   let p3:=fun hu=>k280 hu p2
   let p4:=nn (fun hu=>k34 hu p3 a2)
   let p5:=fun hu=>k230 hu p4
   let p6:=fun hu=>k351 hu
   let p7:=nn (fun hu=>k26 p5 p6 hu)
   let p8:=fun hu=>k229 p7 hu
   let p9:=nn (fun hu=>k31 a3 hu p8)
   let p10:=fun hu=>k257 p9 hu
   let p11:=nn (fun hu=>k39 hu p10 a1)
   let p12:=fun hu=>k179 hu a0
   let p13:=fun hu=>k184 hu a4
   let p14:=nn (fun hu=>k19 p12 hu p13)
   let p15:=fun hu=>k177 p14 hu
   let p16:=fun hu=>k277 p4 hu
   let p17:=fun hu=>k353 hu
   let p18:=nn (fun hu=>k57 p16 p17 hu)
   let p19:=fun hu=>k189 hu p18
   let p20:=nn (fun hu=>k20 hu p15 p19)
   let p21:=fun hu=>k326 hu a4
   let p22:=nn (fun hu=>k395 p20 hu a5 p21)
   let p23:=fun hu=>k318 hu a4
   let p24:=nn (fun hu=>k400 p22 hu p23)
   k299 p11 p24
  have k438:c 4 ≠ 0 → c 38 = 0 → c 39 = 1 → c 54 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k240 hu a1
   let p1:=fun hu=>k124 hu a2
   let p2:=nn (fun hu=>k9 a0 p1 hu)
   let p3:=fun hu=>k122 p2 hu
   let p4:=fun hu=>k119 p2 hu
   let p5:=fun hu=>k116 p2 hu
   let p6:=fun hu=>k286 hu a2
   let p7:=fun hu=>k436 hu p3 p4 p5 a0 p6 a3 a4
   let p8:=nn (fun hu=>k27 p0 p7 hu)
   let p9:=fun hu=>k239 p8 hu
   let p10:=fun hu=>k259 hu a1
   let p11:=fun hu=>k437 hu p9 p3 p10 a3 a4
   let p12:=nn (fun hu=>k25 p11 hu p5)
   let p13:=fun hu=>k224 p12 hu
   let p14:=fun hu=>k332 hu a3
   let p15:=nn (fun hu=>k53 hu p13 p14)
   let p16:=fun hu=>k327 p15 hu
   let p17:=fun hu=>k245 p8 hu
   let p18:=nn (fun hu=>k65 p16 hu p17)
   let p19:=fun hu=>k314 hu p18
   let p20:=fun hu=>k318 hu a3
   let p21:=nn (fun hu=>k46 hu p19 p20)
   let p22:=fun hu=>k310 p21 hu
   let p23:=fun hu=>k322 a1 hu
   let p24:=nn (fun hu=>k412 p18 hu p7 p23 p5 p14)
   let p25:=fun hu=>k300 p24 hu
   let p26:=fun hu=>k342 hu p18
   let p27:=nn (fun hu=>k64 p23 p26 hu)
   let p28:=fun hu=>k340 hu p27
   k62 p22 p25 p28
  have k439:c 21 = 2 → c 23 ≠ 0 → c 49 ≠ 0 → c 28 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=nn (fun hu=>k30 a1 hu p0)
   let p2:=fun hu=>k254 p1 hu
   let p3:=fun hu=>k332 hu a4
   let p4:=nn (fun hu=>k53 hu p2 p3)
   let p5:=fun hu=>k327 p4 hu
   let p6:=fun hu=>k245 a0 hu
   let p7:=nn (fun hu=>k65 p5 hu p6)
   let p8:=fun hu=>k342 hu p7
   let p9:=nn (fun hu=>k64 a2 p8 hu)
   let p10:=fun hu=>k290 hu p9
   let p11:=nn (fun hu=>k35 hu a3 p10)
   let p12:=fun hu=>k282 p11 hu
   let p13:=fun hu=>k314 hu p7
   let p14:=fun hu=>k318 hu a4
   let p15:=nn (fun hu=>k46 hu p13 p14)
   let p16:=fun hu=>k310 p15 hu
   let p17:=fun hu=>k340 hu p9
   let p18:=nn (fun hu=>k62 p16 hu p17)
   let p19:=fun hu=>k300 hu p18
   let p20:=fun hu=>k239 a0 hu
   k39 p12 p19 p20
  have k440:c 47 = 1 → c 50 ≠ 1 → c 49 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a0
   let p1:=nn (fun hu=>k46 hu p0 a3)
   let p2:=fun hu=>k313 p1 hu
   let p3:=fun hu=>k339 a0 hu
   let p4:=nn (fun hu=>k64 a2 p3 hu)
   let p5:=fun hu=>k343 p4 hu
   k65 p2 a1 p5
  have k441:c 38 = 0 → c 39 = 1 → c 54 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k438 hu a0 a1 a2 a3)
   let p1:=fun hu=>k120 p0 hu
   let p2:=fun hu=>k240 hu a0
   let p3:=fun hu=>k117 p0 hu
   let p4:=fun hu=>k322 a0 hu
   let p5:=fun hu=>k286 hu a1
   let p6:=fun hu=>k439 hu p3 p4 p5 a2
   let p7:=nn (fun hu=>k27 p2 hu p6)
   let p8:=fun hu=>k244 p7 hu
   let p9:=fun hu=>k318 hu a2
   let p10:=fun hu=>k440 hu p8 p4 p9
   let p11:=nn (fun hu=>k390 p7 p3 hu p5)
   let p12:=fun hu=>k301 p11 hu
   let p13:=nn (fun hu=>k62 hu p10 p12)
   let p14:=fun hu=>k310 hu p13
   let p15:=nn (fun hu=>k46 p14 hu p9)
   let p16:=fun hu=>k268 hu p15
   let p17:=fun hu=>k336 hu p13
   let p18:=fun hu=>k354 hu
   let p19:=nn (fun hu=>k58 p17 p18 hu)
   let p20:=fun hu=>k274 hu p19
   let p21:=nn (fun hu=>k33 hu p16 p20)
   let p22:=fun hu=>k270 p21 hu
   let p23:=fun hu=>k326 hu a2
   let p24:=nn (fun hu=>k52 p22 hu p23)
   let p25:=fun hu=>k186 hu p24
   let p26:=fun hu=>k275 p21 hu
   let p27:=nn (fun hu=>k59 p26 a3 hu)
   let p28:=fun hu=>k191 hu p27
   let p29:=nn (fun hu=>k20 hu p25 p28)
   let p30:=fun hu=>k192 p29 hu
   let p31:=fun hu=>k415 a3 hu a2
   let p32:=nn (fun hu=>k68 p30 hu p31)
   let p33:=fun hu=>k280 hu p32
   let p34:=fun hu=>k188 p29 hu
   let p35:=fun hu=>k353 hu
   let p36:=nn (fun hu=>k57 p34 p35 hu)
   let p37:=fun hu=>k278 hu p36
   k34 p1 p33 p37
  have k442:c 15 = 0 → c 39 = 1 → c 54 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k188 a0 hu
   let p1:=fun hu=>k353 hu
   let p2:=nn (fun hu=>k57 p0 p1 hu)
   let p3:=fun hu=>k278 hu p2
   let p4:=fun hu=>k192 a0 hu
   let p5:=fun hu=>k415 a3 hu a2
   let p6:=nn (fun hu=>k68 p4 hu p5)
   let p7:=fun hu=>k280 hu p6
   let p8:=nn (fun hu=>k34 hu p7 p3)
   let p9:=fun hu=>k120 hu p8
   let p10:=fun hu=>k124 hu a1
   let p11:=nn (fun hu=>k9 p9 p10 hu)
   let p12:=fun hu=>k119 p11 hu
   let p13:=fun hu=>k116 p11 hu
   let p14:=fun hu=>k286 hu a1
   let p15:=fun hu=>k436 hu p3 p12 p13 p9 p14 a2 a3
   let p16:=fun hu=>k441 hu a1 a2 a3
   let p17:=fun hu=>k320 hu a1
   let p18:=nn (fun hu=>k48 p16 p17 hu)
   let p19:=fun hu=>k242 hu p18
   let p20:=nn (fun hu=>k27 hu p15 p19)
   let p21:=fun hu=>k234 p20 hu
   let p22:=nn (fun hu=>k30 p21 hu p12)
   let p23:=fun hu=>k176 hu a0
   let p24:=fun hu=>k184 hu a2
   let p25:=nn (fun hu=>k19 p23 hu p24)
   let p26:=fun hu=>k180 p25 hu
   let p27:=nn (fun hu=>k25 hu p26 p13)
   let p28:=fun hu=>k223 p27 hu
   let p29:=fun hu=>k332 hu a2
   let p30:=nn (fun hu=>k53 p28 hu p29)
   k254 p22 p30
  have k443:c 47 = 0 → c 26 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k310 hu a0
   let p1:=nn (fun hu=>k46 p0 hu a2)
   let p2:=fun hu=>k268 hu p1
   let p3:=fun hu=>k336 hu a0
   let p4:=fun hu=>k354 hu
   let p5:=nn (fun hu=>k58 p3 p4 hu)
   let p6:=fun hu=>k274 hu p5
   k33 a1 p2 p6
  have k444:c 26 = 0 → c 15 ≠ 0 → c 40 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k270 a0 hu
   let p1:=nn (fun hu=>k52 p0 hu a2)
   let p2:=fun hu=>k186 hu p1
   let p3:=fun hu=>k275 a0 hu
   let p4:=nn (fun hu=>k59 p3 a3 hu)
   let p5:=fun hu=>k191 hu p4
   k20 a1 p2 p5
  have k445:c 21 = 0 → c 32 ≠ 1 → c 47 ≠ 0 → c 49 ≠ 2 → c 38 ≠ 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k237 a0 hu
   let p1:=nn (fun hu=>k39 p0 a1 hu)
   let p2:=fun hu=>k284 hu p1
   let p3:=nn (fun hu=>k35 hu a5 p2)
   let p4:=fun hu=>k391 a0 hu a4
   let p5:=nn (fun hu=>k62 a2 hu p4)
   let p6:=fun hu=>k339 p5 hu
   let p7:=nn (fun hu=>k64 hu p6 a3)
   k288 p3 p7
  have k446:c 23 ≠ 2 → c 39 = 1 → c 54 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k441 hu a1 a2 a3
   let p1:=fun hu=>k320 hu a1
   let p2:=nn (fun hu=>k48 p0 p1 hu)
   let p3:=fun hu=>k261 hu p2
   let p4:=fun hu=>k442 hu a1 a2 a3
   let p5:=fun hu=>k326 hu a2
   let p6:=fun hu=>k444 hu p4 p5 a3
   let p7:=fun hu=>k318 hu a2
   let p8:=fun hu=>k443 hu p6 p7
   let p9:=fun hu=>k398 hu p3 p8
   let p10:=fun hu=>k324 p2 hu
   let p11:=fun hu=>k286 hu a1
   let p12:=fun hu=>k445 hu p9 p8 p10 p1 p11
   let p13:=fun hu=>k242 hu p2
   let p14:=nn (fun hu=>k27 p12 hu p13)
   let p15:=fun hu=>k235 p14 hu
   let p16:=nn (fun hu=>k30 hu p15 a0)
   let p17:=fun hu=>k117 hu p16
   let p18:=fun hu=>k124 hu a1
   let p19:=nn (fun hu=>k9 p17 p18 hu)
   let p20:=fun hu=>k122 p19 hu
   let p21:=fun hu=>k116 p19 hu
   k436 p14 p20 a0 p21 p17 p11 a2 a3
  have k447:c 39 = 1 → c 54 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k442 hu a0 a1 a2
   let p1:=fun hu=>k326 hu a1
   let p2:=fun hu=>k444 hu p0 p1 a2
   let p3:=fun hu=>k318 hu a1
   let p4:=fun hu=>k443 hu p2 p3
   let p5:=fun hu=>k286 hu a0
   let p6:=nn (fun hu=>k446 hu a0 a1 a2)
   let p7:=fun hu=>k252 p6 hu
   let p8:=nn (fun hu=>k35 hu p5 p7)
   let p9:=fun hu=>k288 p8 hu
   let p10:=fun hu=>k441 hu a0 a1 a2
   let p11:=fun hu=>k320 hu a0
   let p12:=nn (fun hu=>k48 p10 p11 hu)
   let p13:=fun hu=>k324 p12 hu
   let p14:=nn (fun hu=>k64 p9 hu p13)
   let p15:=fun hu=>k339 hu p14
   let p16:=fun hu=>k282 p8 hu
   let p17:=fun hu=>k261 hu p12
   let p18:=fun hu=>k398 hu p17 p4
   let p19:=nn (fun hu=>k39 p16 p18 hu)
   let p20:=fun hu=>k301 p19 hu
   k62 p4 p15 p20
  have k448:c 21 = 1 → c 28 ≠ 1 → c 39 = 0 → c 54 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=fun hu=>k285 hu a2
   let p2:=nn (fun hu=>k35 p1 a1 hu)
   let p3:=fun hu=>k284 p2 hu
   let p4:=nn (fun hu=>k39 hu p0 p3)
   let p5:=fun hu=>k299 p4 hu
   let p6:=fun hu=>k318 hu a3
   let p7:=fun hu=>k400 hu p5 p6
   let p8:=fun hu=>k326 hu a3
   let p9:=fun hu=>k395 hu p7 a4 p8
   let p10:=fun hu=>k123 hu a2
   let p11:=fun hu=>k232 hu a2
   let p12:=fun hu=>k351 hu
   let p13:=nn (fun hu=>k26 p11 p12 hu)
   let p14:=fun hu=>k231 p13 hu
   let p15:=fun hu=>k252 hu p2
   let p16:=nn (fun hu=>k436 a0 p14 p15 hu p10 a1 a3 a4)
   let p17:=fun hu=>k116 hu p16
   let p18:=nn (fun hu=>k9 p10 hu p17)
   let p19:=fun hu=>k121 p18 hu
   let p20:=nn (fun hu=>k34 hu p19 p14)
   let p21:=fun hu=>k279 p20 hu
   let p22:=fun hu=>k415 a4 hu a3
   let p23:=nn (fun hu=>k68 p21 hu p22)
   let p24:=fun hu=>k193 hu p23
   let p25:=fun hu=>k277 p20 hu
   let p26:=fun hu=>k353 hu
   let p27:=nn (fun hu=>k57 p25 p26 hu)
   let p28:=fun hu=>k189 hu p27
   k20 p9 p24 p28
  have k449:c 32 = 0 → c 21 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k256 hu a0
   let p1:=fun hu=>k232 hu a2
   let p2:=fun hu=>k351 hu
   let p3:=nn (fun hu=>k26 p1 p2 hu)
   let p4:=fun hu=>k229 p3 hu
   let p5:=nn (fun hu=>k31 p0 hu p4)
   let p6:=fun hu=>k319 hu a2
   let p7:=fun hu=>k237 hu a0
   let p8:=nn (fun hu=>k27 p7 a1 hu)
   let p9:=fun hu=>k242 p8 hu
   let p10:=nn (fun hu=>k48 p6 hu p9)
   k260 p5 p10
  have k450:c 28 ≠ 1 → c 39 = 0 → c 54 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k285 hu a1
   let p1:=nn (fun hu=>k35 p0 a0 hu)
   let p2:=fun hu=>k284 p1 hu
   let p3:=fun hu=>k123 hu a1
   let p4:=fun hu=>k448 hu a0 a1 a2 a3
   let p5:=fun hu=>k449 hu p4 a1
   let p6:=nn (fun hu=>k39 p5 hu p2)
   let p7:=fun hu=>k232 hu a1
   let p8:=fun hu=>k351 hu
   let p9:=nn (fun hu=>k26 p7 p8 hu)
   let p10:=fun hu=>k229 p9 hu
   let p11:=nn (fun hu=>k398 p6 p10 hu)
   let p12:=fun hu=>k338 p11 hu
   let p13:=fun hu=>k290 p1 hu
   let p14:=nn (fun hu=>k64 p12 hu p13)
   let p15:=fun hu=>k319 hu a1
   let p16:=fun hu=>k323 hu p14
   let p17:=nn (fun hu=>k48 p15 p16 hu)
   let p18:=fun hu=>k242 hu p17
   let p19:=nn (fun hu=>k393 p2 hu p3 p5 p14 p18)
   let p20:=fun hu=>k254 p19 hu
   let p21:=fun hu=>k332 hu a2
   let p22:=nn (fun hu=>k53 hu p20 p21)
   let p23:=fun hu=>k223 hu p22
   let p24:=fun hu=>k318 hu a2
   let p25:=nn (fun hu=>k443 p11 hu p24)
   let p26:=fun hu=>k326 hu a2
   let p27:=nn (fun hu=>k444 p25 hu p26 a3)
   let p28:=fun hu=>k176 hu p27
   let p29:=fun hu=>k184 hu a2
   let p30:=nn (fun hu=>k19 p28 hu p29)
   let p31:=fun hu=>k180 p30 hu
   let p32:=fun hu=>k118 hu p19
   let p33:=nn (fun hu=>k9 p3 p32 hu)
   let p34:=fun hu=>k116 p33 hu
   k25 p23 p31 p34
  have k451:c 21 = 0 → c 39 = 0 → c 54 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=fun hu=>k123 hu a1
   let p2:=fun hu=>k234 a0 hu
   let p3:=nn (fun hu=>k450 hu a1 a2 a3)
   let p4:=fun hu=>k251 hu p3
   let p5:=nn (fun hu=>k30 p2 p4 hu)
   let p6:=fun hu=>k119 hu p5
   let p7:=nn (fun hu=>k9 p1 hu p6)
   let p8:=fun hu=>k121 p7 hu
   let p9:=fun hu=>k232 hu a1
   let p10:=fun hu=>k351 hu
   let p11:=nn (fun hu=>k26 p9 p10 hu)
   let p12:=fun hu=>k231 p11 hu
   let p13:=nn (fun hu=>k34 hu p8 p12)
   let p14:=fun hu=>k279 p13 hu
   let p15:=fun hu=>k415 a3 hu a2
   let p16:=nn (fun hu=>k68 p14 hu p15)
   let p17:=fun hu=>k193 hu p16
   let p18:=fun hu=>k277 p13 hu
   let p19:=fun hu=>k353 hu
   let p20:=nn (fun hu=>k57 p18 p19 hu)
   let p21:=fun hu=>k189 hu p20
   let p22:=nn (fun hu=>k20 hu p17 p21)
   let p23:=fun hu=>k326 hu a2
   let p24:=nn (fun hu=>k395 p22 hu a3 p23)
   let p25:=fun hu=>k267 p24 hu
   let p26:=fun hu=>k318 hu a2
   let p27:=nn (fun hu=>k46 p25 hu p26)
   let p28:=fun hu=>k314 p27 hu
   let p29:=nn (fun hu=>k400 p24 hu p26)
   let p30:=fun hu=>k338 p29 hu
   let p31:=fun hu=>k289 p3 hu
   let p32:=nn (fun hu=>k64 p30 p31 hu)
   let p33:=fun hu=>k343 p32 hu
   k65 p0 p28 p33
  have k452:c 21 ≠ 1 → c 21 ≠ 0 → c 32 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k449 hu a0 a3
   let p1:=nn (fun hu=>k27 a1 a0 hu)
   let p2:=fun hu=>k239 p1 hu
   k39 p0 a2 p2
  have k453:c 27 = 0 → c 15 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k279 a0 hu
   let p1:=nn (fun hu=>k68 p0 hu a2)
   let p2:=fun hu=>k193 hu p1
   let p3:=fun hu=>k277 a0 hu
   let p4:=fun hu=>k353 hu
   let p5:=nn (fun hu=>k57 p3 p4 hu)
   let p6:=fun hu=>k189 hu p5
   k20 a1 p2 p6
  have k454:c 39 = 0 → c 54 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k450 hu a0 a1 a2)
   let p1:=fun hu=>k289 p0 hu
   let p2:=fun hu=>k319 hu a0
   let p3:=fun hu=>k451 hu a0 a1 a2
   let p4:=fun hu=>k283 p0 hu
   let p5:=nn (fun hu=>k452 hu p3 p4 a0)
   let p6:=fun hu=>k241 p5 hu
   let p7:=nn (fun hu=>k48 p2 p6 hu)
   let p8:=fun hu=>k324 p7 hu
   let p9:=nn (fun hu=>k64 hu p1 p8)
   let p10:=fun hu=>k338 hu p9
   let p11:=fun hu=>k318 hu a1
   let p12:=fun hu=>k400 hu p10 p11
   let p13:=fun hu=>k326 hu a1
   let p14:=fun hu=>k395 hu p12 a2 p13
   let p15:=fun hu=>k415 a2 hu a1
   let p16:=fun hu=>k453 hu p14 p15
   let p17:=fun hu=>k232 hu a0
   let p18:=fun hu=>k351 hu
   let p19:=nn (fun hu=>k26 p17 p18 hu)
   let p20:=fun hu=>k231 p19 hu
   let p21:=nn (fun hu=>k34 p16 hu p20)
   let p22:=fun hu=>k280 p21 hu
   let p23:=nn (fun hu=>k68 hu p22 p15)
   let p24:=fun hu=>k226 hu p23
   let p25:=fun hu=>k251 hu p0
   let p26:=fun hu=>k123 hu a0
   let p27:=fun hu=>k332 hu a1
   let p28:=fun hu=>k399 hu p25 p26 p27
   let p29:=fun hu=>k121 hu p21
   let p30:=nn (fun hu=>k9 p26 p29 hu)
   let p31:=fun hu=>k116 p30 hu
   k25 p24 p28 p31
  have k455:c 21 = 1 → c 47 ≠ 0 → c 39 = 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=fun hu=>k321 hu a2
   let p2:=nn (fun hu=>k48 hu p0 p1)
   let p3:=fun hu=>k322 p2 hu
   let p4:=fun hu=>k244 a0 hu
   let p5:=fun hu=>k440 hu p4 p3 a3
   let p6:=nn (fun hu=>k62 a1 p5 hu)
   let p7:=fun hu=>k301 hu p6
   let p8:=fun hu=>k28 a0 hu
   let p9:=fun hu=>k389 a2 p7 hu p8
   let p10:=fun hu=>k340 p6 hu
   k64 p3 p9 p10
  have k456:c 23 ≠ 0 → c 47 ≠ 0 → c 39 = 2 → c 39 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k318 hu a4
   let p1:=fun hu=>k455 hu a1 a2 p0
   let p2:=fun hu=>k411 hu a3 a0 p1
   let p3:=fun hu=>k287 hu a2
   let p4:=nn (fun hu=>k35 hu p2 p3)
   let p5:=fun hu=>k282 p4 hu
   let p6:=fun hu=>k288 p4 hu
   let p7:=fun hu=>k439 hu a0 p6 p2 a4
   let p8:=nn (fun hu=>k27 hu p1 p7)
   let p9:=fun hu=>k240 p8 hu
   let p10:=nn (fun hu=>k396 a2 hu p9)
   let p11:=fun hu=>k258 p10 hu
   let p12:=nn (fun hu=>k39 p5 hu p11)
   let p13:=fun hu=>k300 p12 hu
   let p14:=fun hu=>k321 hu a2
   let p15:=nn (fun hu=>k48 p9 hu p14)
   let p16:=fun hu=>k323 p15 hu
   let p17:=nn (fun hu=>k64 p6 p16 hu)
   let p18:=fun hu=>k340 hu p17
   k62 a1 p13 p18
  have k457:c 47 ≠ 0 → c 39 = 2 → c 39 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k456 hu a0 a1 a2 a3)
   let p1:=fun hu=>k253 p0 hu
   let p2:=fun hu=>k332 hu a3
   let p3:=nn (fun hu=>k53 p1 hu p2)
   let p4:=fun hu=>k328 p3 hu
   let p5:=fun hu=>k234 hu p0
   let p6:=fun hu=>k318 hu a3
   let p7:=fun hu=>k455 hu a0 a1 p6
   let p8:=nn (fun hu=>k27 p5 p7 hu)
   let p9:=fun hu=>k245 p8 hu
   let p10:=nn (fun hu=>k65 hu p4 p9)
   let p11:=fun hu=>k341 hu p10
   let p12:=fun hu=>k440 hu p4 p11 p6
   let p13:=nn (fun hu=>k62 a0 p12 hu)
   let p14:=fun hu=>k250 p0 hu
   let p15:=fun hu=>k287 hu a1
   let p16:=nn (fun hu=>k35 p14 hu p15)
   let p17:=fun hu=>k289 p16 hu
   let p18:=nn (fun hu=>k64 p11 p17 hu)
   k340 p13 p18
  have k458:c 54 = 2 → c 45 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k351 hu
   let p1:=fun hu=>k454 hu a0 a1
   let p2:=fun hu=>k447 hu a0 a1
   let p3:=nn (fun hu=>k50 p1 p2 hu)
   let p4:=fun hu=>k233 hu p3
   let p5:=nn (fun hu=>k26 hu p0 p4)
   let p6:=fun hu=>k230 p5 hu
   let p7:=nn (fun hu=>k457 hu p3 p1 a0)
   let p8:=fun hu=>k318 hu a0
   let p9:=nn (fun hu=>k443 p7 hu p8)
   let p10:=fun hu=>k326 hu a0
   let p11:=nn (fun hu=>k444 p9 hu p10 a1)
   let p12:=fun hu=>k192 p11 hu
   let p13:=fun hu=>k415 a1 hu a0
   let p14:=nn (fun hu=>k68 p12 hu p13)
   let p15:=fun hu=>k280 hu p14
   let p16:=fun hu=>k188 p11 hu
   let p17:=fun hu=>k353 hu
   let p18:=nn (fun hu=>k57 p16 p17 hu)
   let p19:=fun hu=>k278 hu p18
   k34 p6 p15 p19
  have k459:c 15 = 0 → c 41 ≠ 0 → c 23 ≠ 1 → c 39 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k51 hu a3
   let p1:=fun hu=>k188 a0 hu
   let p2:=fun hu=>k353 hu
   let p3:=nn (fun hu=>k57 p1 p2 hu)
   let p4:=fun hu=>k278 hu p3
   let p5:=fun hu=>k414 hu p0 p4
   let p6:=fun hu=>k125 hu a3
   let p7:=nn (fun hu=>k9 hu p5 p6)
   let p8:=fun hu=>k114 p7 hu
   let p9:=fun hu=>k192 a0 hu
   let p10:=fun hu=>k351 hu
   let p11:=fun hu=>k233 hu a3
   let p12:=nn (fun hu=>k26 hu p10 p11)
   let p13:=fun hu=>k230 p12 hu
   let p14:=nn (fun hu=>k34 p13 hu p4)
   let p15:=fun hu=>k280 p14 hu
   let p16:=nn (fun hu=>k68 p9 p15 hu)
   let p17:=fun hu=>k227 hu p16
   let p18:=nn (fun hu=>k25 p8 hu p17)
   let p19:=fun hu=>k117 p7 hu
   let p20:=nn (fun hu=>k30 p19 a2 hu)
   let p21:=fun hu=>k255 p20 hu
   let p22:=nn (fun hu=>k53 a1 hu p21)
   k224 p18 p22
  have k460:c 4 = 0 → c 19 ≠ 2 → c 41 ≠ 0 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k114 a0 hu
   let p1:=nn (fun hu=>k25 p0 hu a1)
   let p2:=fun hu=>k224 p1 hu
   let p3:=fun hu=>k117 a0 hu
   let p4:=nn (fun hu=>k30 p3 a3 hu)
   let p5:=fun hu=>k255 p4 hu
   k53 a2 p2 p5
  have k461:c 54 = 0 → c 23 ≠ 1 → c 39 = 2 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k182 hu a0
   let p1:=fun hu=>k330 hu a0
   let p2:=fun hu=>k459 hu p1 a1 a2
   let p3:=nn (fun hu=>k20 p2 hu a3)
   let p4:=fun hu=>k177 hu p3
   let p5:=nn (fun hu=>k19 p0 p4 hu)
   let p6:=fun hu=>k181 p5 hu
   let p7:=fun hu=>k460 hu p6 p1 a1
   let p8:=fun hu=>k125 hu a2
   let p9:=nn (fun hu=>k9 p7 hu p8)
   let p10:=fun hu=>k115 p9 hu
   let p11:=nn (fun hu=>k25 hu p10 p6)
   let p12:=fun hu=>k226 p11 hu
   let p13:=fun hu=>k193 p3 hu
   let p14:=fun hu=>k51 hu a2
   let p15:=nn (fun hu=>k414 p9 p14 hu)
   let p16:=fun hu=>k281 p15 hu
   k68 p12 p13 p16
  have k462:c 21 = 1 → c 39 = 2 → c 15 ≠ 2 → c 37 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k244 a0 hu
   let p1:=fun hu=>k235 a0 hu
   let p2:=fun hu=>k461 hu p1 a1 a2
   let p3:=nn (fun hu=>k69 p2 hu a4)
   let p4:=fun hu=>k317 hu p3
   let p5:=nn (fun hu=>k46 a3 p4 hu)
   let p6:=fun hu=>k315 p5 hu
   let p7:=nn (fun hu=>k65 hu p0 p6)
   let p8:=fun hu=>k327 hu p7
   let p9:=fun hu=>k331 hu p3
   let p10:=nn (fun hu=>k53 p8 p9 hu)
   let p11:=fun hu=>k225 hu p10
   let p12:=fun hu=>k460 hu p11 p8 p1
   let p13:=fun hu=>k125 hu a1
   let p14:=nn (fun hu=>k9 p12 hu p13)
   let p15:=fun hu=>k115 p14 hu
   let p16:=nn (fun hu=>k25 hu p15 p11)
   let p17:=fun hu=>k226 p16 hu
   let p18:=fun hu=>k459 hu p8 p1 a1
   let p19:=nn (fun hu=>k20 p18 hu a2)
   let p20:=fun hu=>k193 p19 hu
   let p21:=fun hu=>k51 hu a1
   let p22:=nn (fun hu=>k414 p14 p21 hu)
   let p23:=fun hu=>k281 p22 hu
   k68 p17 p20 p23
  have k463:c 39 = 2 → c 15 ≠ 2 → c 24 ≠ 2 → c 37 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k351 hu
   let p1:=fun hu=>k233 hu a0
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k228 p2 hu
   let p4:=nn (fun hu=>k31 p3 hu a2)
   let p5:=fun hu=>k257 p4 hu
   let p6:=nn (fun hu=>k396 a0 a2 hu)
   let p7:=fun hu=>k240 hu p6
   let p8:=fun hu=>k462 hu a0 a1 a3 a4
   let p9:=nn (fun hu=>k27 p7 p8 hu)
   let p10:=fun hu=>k239 p9 hu
   let p11:=nn (fun hu=>k39 hu p5 p10)
   let p12:=fun hu=>k282 hu p11
   let p13:=fun hu=>k287 hu a0
   let p14:=nn (fun hu=>k35 p12 hu p13)
   let p15:=nn (fun hu=>k404 p14 hu p8 p10)
   let p16:=fun hu=>k117 hu p15
   let p17:=fun hu=>k125 hu a0
   let p18:=nn (fun hu=>k9 p16 hu p17)
   let p19:=fun hu=>k115 p18 hu
   let p20:=fun hu=>k253 p15 hu
   let p21:=fun hu=>k251 hu p14
   let p22:=fun hu=>k461 hu p21 a0 a1
   let p23:=nn (fun hu=>k69 p22 hu a4)
   let p24:=fun hu=>k331 hu p23
   let p25:=nn (fun hu=>k53 p20 p24 hu)
   let p26:=fun hu=>k225 hu p25
   let p27:=nn (fun hu=>k25 hu p19 p26)
   let p28:=fun hu=>k226 p27 hu
   let p29:=fun hu=>k459 hu p20 p21 a0
   let p30:=nn (fun hu=>k20 p29 hu a1)
   let p31:=fun hu=>k193 p30 hu
   let p32:=fun hu=>k51 hu a0
   let p33:=nn (fun hu=>k414 p18 p32 hu)
   let p34:=fun hu=>k281 p33 hu
   k68 p28 p31 p34
  have k464:c 21 ≠ 0 → c 21 ≠ 1 → c 39 = 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k452 a1 a0 hu a2)
   let p1:=nn (fun hu=>k398 p0 a3 hu)
   let p2:=fun hu=>k338 p1 hu
   let p3:=fun hu=>k319 hu a2
   let p4:=nn (fun hu=>k27 a0 a1 hu)
   let p5:=fun hu=>k242 p4 hu
   let p6:=nn (fun hu=>k48 p3 hu p5)
   let p7:=fun hu=>k323 p6 hu
   let p8:=fun hu=>k285 hu a2
   let p9:=fun hu=>k283 hu p0
   let p10:=nn (fun hu=>k35 p8 p9 hu)
   let p11:=fun hu=>k290 p10 hu
   k64 p2 p7 p11
  have k465:c 23 = 2 → c 41 ≠ 0 → c 50 ≠ 0 → c 28 ≠ 0 → c 26 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k255 a0 hu
   let p1:=nn (fun hu=>k53 a1 hu p0)
   let p2:=fun hu=>k328 p1 hu
   let p3:=nn (fun hu=>k65 a2 p2 hu)
   let p4:=fun hu=>k315 hu p3
   let p5:=nn (fun hu=>k400 a4 hu p4)
   let p6:=fun hu=>k252 a0 hu
   let p7:=nn (fun hu=>k35 a3 hu p6)
   let p8:=fun hu=>k289 p7 hu
   let p9:=fun hu=>k343 hu p3
   let p10:=nn (fun hu=>k64 hu p8 p9)
   k338 p5 p10
  have k466:c 41 ≠ 0 → c 50 ≠ 0 → c 23 ≠ 0 → c 32 ≠ 0 → c 28 ≠ 0 → c 26 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k465 hu a0 a1 a4 a5
   let p1:=nn (fun hu=>k30 a2 hu p0)
   let p2:=fun hu=>k251 p1 hu
   let p3:=nn (fun hu=>k35 a4 p2 hu)
   let p4:=fun hu=>k284 p3 hu
   let p5:=nn (fun hu=>k39 a3 hu p4)
   let p6:=fun hu=>k273 a5 hu
   let p7:=fun hu=>k354 hu
   let p8:=nn (fun hu=>k58 p6 p7 hu)
   let p9:=fun hu=>k263 hu p8
   let p10:=nn (fun hu=>k398 p5 p9 hu)
   let p11:=fun hu=>k254 p1 hu
   let p12:=nn (fun hu=>k53 a0 p11 hu)
   let p13:=fun hu=>k329 p12 hu
   let p14:=nn (fun hu=>k65 a1 hu p13)
   let p15:=fun hu=>k342 hu p14
   let p16:=fun hu=>k290 p3 hu
   let p17:=nn (fun hu=>k64 hu p15 p16)
   k338 p10 p17
  have k467:c 28 = 2 → c 49 ≠ 1 → c 32 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k284 a0 hu
   let p1:=nn (fun hu=>k39 a2 hu p0)
   let p2:=fun hu=>k290 a0 hu
   let p3:=nn (fun hu=>k64 hu a1 p2)
   let p4:=fun hu=>k338 hu p3
   k398 p1 a3 p4
  have k468:c 21 ≠ 1 → c 39 = 0 → c 26 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k232 hu a1
   let p1:=fun hu=>k351 hu
   let p2:=nn (fun hu=>k26 p0 p1 hu)
   let p3:=fun hu=>k229 p2 hu
   let p4:=nn (fun hu=>k464 hu a0 a1 p3)
   let p5:=fun hu=>k243 p4 hu
   let p6:=fun hu=>k234 p4 hu
   let p7:=fun hu=>k449 hu a0 a1
   let p8:=fun hu=>k285 hu a1
   let p9:=nn (fun hu=>k466 hu p5 p6 p7 p8 a2)
   let p10:=fun hu=>k330 p9 hu
   let p11:=nn (fun hu=>k69 p10 hu a3)
   let p12:=fun hu=>k183 hu p11
   let p13:=fun hu=>k223 hu p9
   let p14:=fun hu=>k267 a2 hu
   let p15:=fun hu=>k317 hu p11
   let p16:=nn (fun hu=>k46 p14 p15 hu)
   let p17:=fun hu=>k315 p16 hu
   let p18:=nn (fun hu=>k65 p5 hu p17)
   let p19:=fun hu=>k342 hu p18
   let p20:=fun hu=>k467 hu p19 p7 p3
   let p21:=nn (fun hu=>k35 p8 hu p20)
   let p22:=fun hu=>k251 hu p21
   let p23:=fun hu=>k123 hu a1
   let p24:=fun hu=>k54 p9 hu
   let p25:=fun hu=>k399 hu p22 p23 p24
   let p26:=nn (fun hu=>k25 p13 p25 hu)
   let p27:=fun hu=>k181 hu p26
   let p28:=nn (fun hu=>k19 hu p12 p27)
   let p29:=fun hu=>k176 p28 hu
   let p30:=fun hu=>k227 p26 hu
   let p31:=fun hu=>k453 hu p29 p30
   let p32:=fun hu=>k116 hu p26
   let p33:=nn (fun hu=>k9 p23 hu p32)
   let p34:=fun hu=>k121 p33 hu
   let p35:=fun hu=>k231 p2 hu
   k34 p31 p34 p35
  have k469:c 49 = 0 → c 50 ≠ 1 → c 26 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k338 hu a0
   let p1:=nn (fun hu=>k400 a2 p0 hu)
   let p2:=fun hu=>k341 a0 hu
   let p3:=nn (fun hu=>k65 p2 a1 hu)
   k315 p1 p3
  have k470:c 39 = 0 → c 26 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k285 hu a0
   let p1:=nn (fun hu=>k468 hu a0 a1 a2)
   let p2:=fun hu=>k244 p1 hu
   let p3:=fun hu=>k469 hu p2 a1
   let p4:=fun hu=>k319 hu a0
   let p5:=fun hu=>k241 p1 hu
   let p6:=nn (fun hu=>k48 p4 p5 hu)
   let p7:=fun hu=>k324 p6 hu
   let p8:=nn (fun hu=>k64 p3 hu p7)
   let p9:=fun hu=>k289 hu p8
   let p10:=nn (fun hu=>k35 p0 p9 hu)
   let p11:=fun hu=>k284 p10 hu
   let p12:=fun hu=>k235 p1 hu
   let p13:=fun hu=>k123 hu a0
   let p14:=fun hu=>k339 hu p8
   let p15:=fun hu=>k273 a1 hu
   let p16:=fun hu=>k354 hu
   let p17:=nn (fun hu=>k58 p15 p16 hu)
   let p18:=fun hu=>k337 p17 hu
   let p19:=nn (fun hu=>k62 hu p14 p18)
   let p20:=fun hu=>k299 hu p19
   let p21:=fun hu=>k28 p1 hu
   k393 p11 p12 p13 p20 p8 p21
  have k471:c 54 = 0 → c 4 = 0 → c 23 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 a1 hu
   let p1:=fun hu=>k182 hu a0
   let p2:=fun hu=>k330 hu a0
   let p3:=nn (fun hu=>k460 a1 hu p2 a2)
   let p4:=fun hu=>k181 hu p3
   let p5:=nn (fun hu=>k19 p1 hu p4)
   let p6:=fun hu=>k177 p5 hu
   let p7:=nn (fun hu=>k20 hu p6 a3)
   let p8:=fun hu=>k192 p7 hu
   let p9:=fun hu=>k227 p3 hu
   let p10:=nn (fun hu=>k68 p8 hu p9)
   let p11:=fun hu=>k280 hu p10
   let p12:=fun hu=>k188 p7 hu
   let p13:=fun hu=>k353 hu
   let p14:=nn (fun hu=>k57 p12 p13 hu)
   let p15:=fun hu=>k278 hu p14
   k34 p0 p11 p15
  have k472:c 21 = 1 → c 32 ≠ 0 → c 50 ≠ 1 → c 28 ≠ 1 → c 4 ≠ 1 → c 15 ≠ 2 → c 37 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=nn (fun hu=>k39 a1 p0 hu)
   let p2:=fun hu=>k284 hu p1
   let p3:=nn (fun hu=>k35 hu a3 p2)
   let p4:=fun hu=>k250 hu p3
   let p5:=fun hu=>k235 a0 hu
   let p6:=nn (fun hu=>k30 p4 p5 hu)
   let p7:=fun hu=>k119 hu p6
   let p8:=nn (fun hu=>k9 hu a4 p7)
   let p9:=fun hu=>k471 hu p8 p5 a5
   let p10:=nn (fun hu=>k69 p9 hu a7)
   let p11:=fun hu=>k331 hu p10
   let p12:=fun hu=>k255 p6 hu
   let p13:=nn (fun hu=>k53 hu p11 p12)
   let p14:=fun hu=>k327 p13 hu
   let p15:=fun hu=>k317 hu p10
   let p16:=nn (fun hu=>k46 a6 p15 hu)
   let p17:=fun hu=>k315 p16 hu
   k65 p14 a2 p17
  have k473:c 41 = 0 → c 50 ≠ 1 → c 37 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k330 a0 hu
   let p1:=nn (fun hu=>k69 p0 hu a3)
   let p2:=fun hu=>k317 hu p1
   let p3:=fun hu=>k327 a0 hu
   let p4:=nn (fun hu=>k65 p3 a1 hu)
   let p5:=fun hu=>k315 hu p4
   k46 a2 p2 p5
  have k474:c 21 = 2 → c 32 ≠ 0 → c 38 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=nn (fun hu=>k48 hu a2 p0)
   let p2:=fun hu=>k259 hu p1
   let p3:=fun hu=>k239 a0 hu
   let p4:=nn (fun hu=>k39 a1 hu p3)
   let p5:=fun hu=>k257 hu p4
   k31 p2 p5 a3
  have k475:c 49 = 1 → c 38 ≠ 1 → c 28 ≠ 1 → c 4 ≠ 1 → c 15 ≠ 2 → c 47 ≠ 2 → c 24 ≠ 2 → c 37 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k339 hu a0
   let p1:=nn (fun hu=>k62 hu p0 a5)
   let p2:=fun hu=>k299 hu p1
   let p3:=fun hu=>k342 a0 hu
   let p4:=fun hu=>k472 hu p2 p3 a2 a3 a4 a7 a8
   let p5:=fun hu=>k474 hu p2 a1 a6
   let p6:=nn (fun hu=>k27 hu p4 p5)
   let p7:=fun hu=>k243 p6 hu
   let p8:=nn (fun hu=>k65 p7 p3 hu)
   let p9:=fun hu=>k315 hu p8
   let p10:=nn (fun hu=>k46 a7 hu p9)
   let p11:=fun hu=>k317 p10 hu
   let p12:=nn (fun hu=>k69 hu p11 a8)
   let p13:=fun hu=>k473 hu p3 a7 a8
   let p14:=fun hu=>k329 hu p8
   let p15:=nn (fun hu=>k53 p13 hu p14)
   let p16:=fun hu=>k254 hu p15
   let p17:=fun hu=>k471 p12 hu p16 a4
   let p18:=fun hu=>k234 p6 hu
   let p19:=nn (fun hu=>k30 p18 p16 hu)
   let p20:=fun hu=>k119 hu p19
   k9 p17 a3 p20
  have k476:c 47 = 0 → c 21 ≠ 1 → c 49 ≠ 1 → c 38 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k299 hu a0
   let p1:=fun hu=>k474 hu p0 a3 a4
   let p2:=nn (fun hu=>k27 hu a1 p1)
   let p3:=fun hu=>k240 p2 hu
   let p4:=fun hu=>k338 a0 hu
   let p5:=nn (fun hu=>k64 p4 a2 hu)
   let p6:=fun hu=>k324 hu p5
   k48 p3 a3 p6
  have k477:c 21 = 0 → c 32 ≠ 1 → c 47 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=fun hu=>k320 hu a3
   let p2:=nn (fun hu=>k48 p0 p1 hu)
   let p3:=fun hu=>k286 hu a3
   let p4:=nn (fun hu=>k445 a0 a1 a2 hu p1 p3)
   k324 p2 p4
  have k478:c 21 = 2 → c 49 ≠ 1 → c 38 ≠ 1 → c 28 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k474 a0 hu a2 a4)
   let p1:=fun hu=>k282 hu p0
   let p2:=nn (fun hu=>k35 p1 a3 hu)
   let p3:=fun hu=>k242 a0 hu
   let p4:=nn (fun hu=>k48 hu a2 p3)
   let p5:=fun hu=>k322 p4 hu
   let p6:=nn (fun hu=>k64 p5 a1 hu)
   k290 p2 p6
  have k479:c 21 ≠ 1 → c 49 ≠ 1 → c 39 = 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k320 hu a2
   let p1:=fun hu=>k286 hu a2
   let p2:=fun hu=>k478 hu a1 p0 p1 a3
   let p3:=nn (fun hu=>k27 hu a0 p2)
   let p4:=fun hu=>k476 hu a0 a1 p0 a3
   let p5:=fun hu=>k398 hu a3 p4
   k477 p3 p5 p4 a2
  have k480:c 26 = 0 → c 45 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k458 hu a1
   let p1:=fun hu=>k470 hu a0 p0
   let p2:=fun hu=>k275 a0 hu
   let p3:=nn (fun hu=>k59 p2 a1 hu)
   let p4:=fun hu=>k191 hu p3
   let p5:=fun hu=>k273 a0 hu
   let p6:=fun hu=>k354 hu
   let p7:=nn (fun hu=>k58 p5 p6 hu)
   let p8:=fun hu=>k263 hu p7
   let p9:=fun hu=>k267 a0 hu
   let p10:=fun hu=>k463 hu p4 p8 p9 p0
   let p11:=nn (fun hu=>k50 p1 hu p10)
   let p12:=fun hu=>k320 hu p11
   let p13:=fun hu=>k286 hu p11
   let p14:=fun hu=>k124 hu p11
   let p15:=fun hu=>k337 p7 hu
   let p16:=fun hu=>k475 hu p12 p13 p14 p4 p15 p8 p9 p0
   let p17:=nn (fun hu=>k479 hu p16 p11 p8)
   let p18:=fun hu=>k244 p17 hu
   let p19:=nn (fun hu=>k472 p17 hu p18 p13 p14 p4 p9 p0)
   let p20:=fun hu=>k282 hu p19
   let p21:=fun hu=>k469 hu p18 a0
   let p22:=nn (fun hu=>k64 p21 p16 hu)
   let p23:=fun hu=>k290 hu p22
   k35 p20 p13 p23
  have k481:c 37 ≠ 0 → c 26 = 1 → c 49 ≠ 1 → c 39 = 1 → c 21 = 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k271 a1 hu
   let p1:=fun hu=>k286 hu a3
   let p2:=fun hu=>k244 a4 hu
   let p3:=fun hu=>k268 a1 hu
   let p4:=nn (fun hu=>k46 a0 p3 hu)
   let p5:=fun hu=>k315 p4 hu
   let p6:=nn (fun hu=>k65 hu p2 p5)
   let p7:=fun hu=>k341 hu p6
   let p8:=nn (fun hu=>k64 p7 a2 hu)
   let p9:=fun hu=>k290 hu p8
   let p10:=nn (fun hu=>k35 hu p1 p9)
   let p11:=fun hu=>k282 p10 hu
   let p12:=fun hu=>k124 hu a3
   let p13:=nn (fun hu=>k472 a4 p11 p2 p1 p12 hu a0 a5)
   let p14:=fun hu=>k187 p13 hu
   let p15:=nn (fun hu=>k52 hu p0 p14)
   let p16:=fun hu=>k325 p15 hu
   let p17:=fun hu=>k473 hu p2 a0 a5
   let p18:=fun hu=>k250 hu p10
   let p19:=fun hu=>k235 a4 hu
   let p20:=nn (fun hu=>k30 p18 p19 hu)
   let p21:=fun hu=>k255 p20 hu
   let p22:=nn (fun hu=>k53 p17 hu p21)
   let p23:=fun hu=>k331 p22 hu
   k69 p16 p23 a5
  have k482:c 44 = 2 → c 49 ≠ 1 → c 39 = 1 → c 21 = 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k480 hu a4
   let p1:=fun hu=>k274 hu a0
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k458 hu a4
   let p4:=nn (fun hu=>k481 hu p2 a1 a2 a3 p3)
   let p5:=fun hu=>k316 p4 hu
   let p6:=nn (fun hu=>k69 p5 hu p3)
   let p7:=fun hu=>k331 hu p6
   let p8:=fun hu=>k313 p4 hu
   let p9:=fun hu=>k244 a3 hu
   let p10:=nn (fun hu=>k65 p8 p9 hu)
   let p11:=fun hu=>k329 hu p10
   let p12:=nn (fun hu=>k53 hu p7 p11)
   let p13:=fun hu=>k253 hu p12
   let p14:=fun hu=>k235 a3 hu
   let p15:=nn (fun hu=>k30 p13 p14 hu)
   let p16:=fun hu=>k310 p4 hu
   let p17:=fun hu=>k337 a0 hu
   let p18:=nn (fun hu=>k62 p16 hu p17)
   let p19:=fun hu=>k47 p4 hu
   let p20:=nn (fun hu=>k440 p18 p9 hu p19)
   let p21:=fun hu=>k288 hu p20
   let p22:=fun hu=>k286 hu a2
   let p23:=nn (fun hu=>k35 p21 p22 hu)
   k252 p15 p23
  have k483:c 37 = 0 → c 49 ≠ 1 → c 28 ≠ 1 → c 21 = 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k316 a0 hu
   let p1:=nn (fun hu=>k69 p0 hu a4)
   let p2:=fun hu=>k331 hu p1
   let p3:=fun hu=>k313 a0 hu
   let p4:=fun hu=>k244 a3 hu
   let p5:=nn (fun hu=>k65 p3 p4 hu)
   let p6:=fun hu=>k329 hu p5
   let p7:=nn (fun hu=>k53 hu p2 p6)
   let p8:=fun hu=>k253 hu p7
   let p9:=fun hu=>k235 a3 hu
   let p10:=nn (fun hu=>k30 p8 p9 hu)
   let p11:=fun hu=>k343 hu p5
   let p12:=nn (fun hu=>k64 hu a1 p11)
   let p13:=fun hu=>k288 hu p12
   let p14:=nn (fun hu=>k35 p13 a2 hu)
   k252 p10 p14
  have k484:c 49 ≠ 1 → c 39 = 1 → c 21 = 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k235 a2 hu
   let p1:=fun hu=>k354 hu
   let p2:=fun hu=>k482 hu a0 a1 a2 a3
   let p3:=nn (fun hu=>k58 hu p1 p2)
   let p4:=fun hu=>k336 p3 hu
   let p5:=fun hu=>k286 hu a1
   let p6:=fun hu=>k458 hu a3
   let p7:=fun hu=>k483 hu a0 p5 a2 p6
   let p8:=fun hu=>k480 hu a3
   let p9:=fun hu=>k481 p7 hu a0 a1 a2 p6
   let p10:=nn (fun hu=>k33 p8 p9 hu)
   let p11:=fun hu=>k269 p10 hu
   let p12:=nn (fun hu=>k46 p7 hu p11)
   let p13:=fun hu=>k311 p12 hu
   let p14:=nn (fun hu=>k62 p4 p13 hu)
   let p15:=fun hu=>k301 hu p14
   let p16:=nn (fun hu=>k390 a2 hu p15 p5)
   let p17:=fun hu=>k117 hu p16
   let p18:=fun hu=>k340 p14 hu
   let p19:=nn (fun hu=>k64 hu a0 p18)
   let p20:=fun hu=>k341 p19 hu
   let p21:=fun hu=>k244 a2 hu
   let p22:=nn (fun hu=>k65 p20 p21 hu)
   let p23:=fun hu=>k329 hu p22
   let p24:=fun hu=>k399 hu p0 p17 p23
   let p25:=fun hu=>k124 hu a1
   let p26:=nn (fun hu=>k9 p17 p25 hu)
   let p27:=fun hu=>k116 p26 hu
   let p28:=nn (fun hu=>k25 hu p24 p27)
   let p29:=fun hu=>k226 p28 hu
   let p30:=fun hu=>k272 p10 hu
   let p31:=fun hu=>k395 hu p8 a3 p30
   let p32:=fun hu=>k317 p12 hu
   let p33:=nn (fun hu=>k69 hu p32 p6)
   let p34:=fun hu=>k325 hu p33
   let p35:=nn (fun hu=>k52 p34 hu p30)
   let p36:=fun hu=>k186 hu p35
   let p37:=nn (fun hu=>k20 p31 p36 hu)
   let p38:=fun hu=>k194 p37 hu
   let p39:=fun hu=>k453 hu p31 p38
   let p40:=fun hu=>k122 p26 hu
   let p41:=nn (fun hu=>k34 p39 hu p40)
   let p42:=fun hu=>k280 p41 hu
   k68 p29 p42 p38
  have k485:c 23 = 0 → c 54 = 0 → c 37 ≠ 0 → c 47 ≠ 1 → c 28 ≠ 1 → c 4 ≠ 1 → c 32 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k182 hu a1
   let p1:=fun hu=>k480 hu a7
   let p2:=fun hu=>k250 a0 hu
   let p3:=nn (fun hu=>k35 p2 a4 hu)
   let p4:=fun hu=>k284 p3 hu
   let p5:=nn (fun hu=>k39 hu a6 p4)
   let p6:=fun hu=>k299 p5 hu
   let p7:=nn (fun hu=>k62 p6 a3 hu)
   let p8:=fun hu=>k312 hu p7
   let p9:=nn (fun hu=>k46 a2 hu p8)
   let p10:=fun hu=>k268 hu p9
   let p11:=nn (fun hu=>k33 p1 p10 hu)
   let p12:=fun hu=>k272 p11 hu
   let p13:=fun hu=>k395 hu p1 a7 p12
   let p14:=fun hu=>k325 hu a1
   let p15:=nn (fun hu=>k52 p14 hu p12)
   let p16:=fun hu=>k186 hu p15
   let p17:=nn (fun hu=>k20 p13 p16 hu)
   let p18:=fun hu=>k178 hu p17
   let p19:=nn (fun hu=>k19 p0 hu p18)
   let p20:=fun hu=>k180 p19 hu
   let p21:=fun hu=>k117 hu a0
   let p22:=nn (fun hu=>k9 p21 a5 hu)
   let p23:=fun hu=>k116 p22 hu
   let p24:=nn (fun hu=>k25 hu p20 p23)
   let p25:=fun hu=>k194 p17 hu
   let p26:=fun hu=>k453 hu p13 p25
   let p27:=fun hu=>k122 p22 hu
   let p28:=nn (fun hu=>k34 p26 hu p27)
   let p29:=fun hu=>k280 p28 hu
   let p30:=nn (fun hu=>k68 hu p29 p25)
   k226 p24 p30
  have k486:c 54 = 0 → c 37 ≠ 0 → c 39 = 1 → c 21 = 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k480 hu a4
   let p1:=fun hu=>k325 hu a0
   let p2:=fun hu=>k124 hu a2
   let p3:=nn (fun hu=>k484 hu a2 a3 a4)
   let p4:=fun hu=>k339 hu p3
   let p5:=fun hu=>k286 hu a2
   let p6:=fun hu=>k238 a3 hu
   let p7:=fun hu=>k485 hu a0 a1 p4 p5 p2 p6 a4
   let p8:=fun hu=>k235 a3 hu
   let p9:=nn (fun hu=>k30 p7 p8 hu)
   let p10:=fun hu=>k119 hu p9
   let p11:=nn (fun hu=>k9 hu p2 p10)
   let p12:=nn (fun hu=>k471 a0 p11 p8 hu)
   let p13:=fun hu=>k187 p12 hu
   let p14:=nn (fun hu=>k52 p1 hu p13)
   let p15:=fun hu=>k271 hu p14
   let p16:=nn (fun hu=>k390 a3 p7 hu p5)
   let p17:=fun hu=>k301 p16 hu
   let p18:=nn (fun hu=>k62 hu p4 p17)
   let p19:=nn (fun hu=>k443 p18 p0 hu)
   let p20:=fun hu=>k269 hu p19
   k33 p0 p15 p20
  have k487:c 37 ≠ 0 → c 39 = 1 → c 21 = 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k235 a2 hu
   let p1:=fun hu=>k244 a2 hu
   let p2:=fun hu=>k458 hu a3
   let p3:=fun hu=>k473 hu p1 a0 p2
   let p4:=fun hu=>k486 hu a0 a1 a2 a3
   let p5:=nn (fun hu=>k69 p4 hu p2)
   let p6:=fun hu=>k331 hu p5
   let p7:=nn (fun hu=>k53 p3 p6 hu)
   let p8:=fun hu=>k255 hu p7
   let p9:=nn (fun hu=>k30 hu p0 p8)
   let p10:=fun hu=>k250 p9 hu
   let p11:=fun hu=>k286 hu a1
   let p12:=nn (fun hu=>k35 p10 p11 hu)
   let p13:=fun hu=>k225 hu p7
   let p14:=fun hu=>k460 hu p13 p3 p0
   let p15:=nn (fun hu=>k484 hu a1 a2 a3)
   let p16:=fun hu=>k339 hu p15
   let p17:=fun hu=>k317 hu p5
   let p18:=nn (fun hu=>k46 a0 p17 hu)
   let p19:=fun hu=>k312 p18 hu
   let p20:=nn (fun hu=>k62 hu p16 p19)
   let p21:=fun hu=>k299 hu p20
   let p22:=fun hu=>k28 a2 hu
   let p23:=nn (fun hu=>k393 hu p0 p14 p21 p15 p22)
   k284 p12 p23
  have k488:c 39 = 1 → c 21 = 1 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k487 hu a0 a1 a2)
   let p1:=fun hu=>k310 p0 hu
   let p2:=nn (fun hu=>k484 hu a0 a1 a2)
   let p3:=fun hu=>k339 hu p2
   let p4:=nn (fun hu=>k62 p1 p3 hu)
   let p5:=fun hu=>k301 hu p4
   let p6:=fun hu=>k286 hu a0
   let p7:=nn (fun hu=>k390 a1 hu p5 p6)
   let p8:=fun hu=>k316 p0 hu
   let p9:=fun hu=>k458 hu a2
   let p10:=nn (fun hu=>k69 p8 hu p9)
   let p11:=fun hu=>k331 hu p10
   let p12:=fun hu=>k313 p0 hu
   let p13:=fun hu=>k244 a1 hu
   let p14:=nn (fun hu=>k65 p12 p13 hu)
   let p15:=fun hu=>k329 hu p14
   let p16:=nn (fun hu=>k53 hu p11 p15)
   k253 p7 p16
  have k489:c 37 = 0 → c 28 ≠ 1 → c 21 = 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k316 a0 hu
   let p1:=nn (fun hu=>k69 p0 hu a3)
   let p2:=fun hu=>k331 hu p1
   let p3:=fun hu=>k313 a0 hu
   let p4:=fun hu=>k244 a2 hu
   let p5:=nn (fun hu=>k65 p3 p4 hu)
   let p6:=fun hu=>k329 hu p5
   let p7:=nn (fun hu=>k53 hu p2 p6)
   let p8:=fun hu=>k253 hu p7
   let p9:=fun hu=>k310 a0 hu
   let p10:=nn (fun hu=>k483 a0 hu a1 a2 a3)
   let p11:=fun hu=>k339 hu p10
   let p12:=nn (fun hu=>k62 p9 p11 hu)
   let p13:=fun hu=>k301 hu p12
   k390 a2 p8 p13 a1
  have k490:c 54 = 1 → c 41 ≠ 0 → c 37 ≠ 0 → c 28 ≠ 1 → c 21 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k238 a4 hu
   let p1:=fun hu=>k235 a4 hu
   let p2:=fun hu=>k331 hu a0
   let p3:=nn (fun hu=>k53 a1 p2 hu)
   let p4:=fun hu=>k255 hu p3
   let p5:=nn (fun hu=>k30 hu p1 p4)
   let p6:=fun hu=>k250 p5 hu
   let p7:=nn (fun hu=>k35 p6 a3 hu)
   let p8:=fun hu=>k284 p7 hu
   let p9:=nn (fun hu=>k39 hu p0 p8)
   let p10:=fun hu=>k299 p9 hu
   let p11:=fun hu=>k244 a4 hu
   let p12:=fun hu=>k317 hu a0
   let p13:=nn (fun hu=>k46 a2 p12 hu)
   let p14:=fun hu=>k315 p13 hu
   let p15:=nn (fun hu=>k65 hu p11 p14)
   let p16:=fun hu=>k341 hu p15
   let p17:=fun hu=>k290 p7 hu
   let p18:=nn (fun hu=>k64 p16 hu p17)
   let p19:=fun hu=>k339 hu p18
   let p20:=fun hu=>k312 p13 hu
   k62 p10 p19 p20
  have k491:c 47 = 1 → c 49 ≠ 2 → c 37 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 a0 hu
   let p1:=nn (fun hu=>k64 hu p0 a1)
   let p2:=fun hu=>k341 p1 hu
   let p3:=fun hu=>k311 hu a0
   let p4:=nn (fun hu=>k46 a2 p3 hu)
   let p5:=fun hu=>k315 p4 hu
   k65 p2 a3 p5
  have k492:c 23 = 0 → c 28 ≠ 1 → c 21 = 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k480 hu a3
   let p1:=fun hu=>k458 hu a3
   let p2:=fun hu=>k489 hu a1 a2 p1
   let p3:=fun hu=>k238 a2 hu
   let p4:=fun hu=>k250 a0 hu
   let p5:=nn (fun hu=>k35 p4 a1 hu)
   let p6:=fun hu=>k284 p5 hu
   let p7:=nn (fun hu=>k39 hu p3 p6)
   let p8:=fun hu=>k299 p7 hu
   let p9:=fun hu=>k290 p5 hu
   let p10:=fun hu=>k244 a2 hu
   let p11:=fun hu=>k491 hu p9 p2 p10
   let p12:=nn (fun hu=>k62 p8 p11 hu)
   let p13:=fun hu=>k312 hu p12
   let p14:=nn (fun hu=>k46 p2 hu p13)
   let p15:=fun hu=>k268 hu p14
   let p16:=nn (fun hu=>k33 p0 p15 hu)
   let p17:=fun hu=>k272 p16 hu
   let p18:=fun hu=>k395 hu p0 a3 p17
   let p19:=fun hu=>k253 a0 hu
   let p20:=fun hu=>k490 hu p19 p2 a1 a2
   let p21:=nn (fun hu=>k69 hu p20 p1)
   let p22:=nn (fun hu=>k485 a0 p21 p2 p11 a1 hu p3 a3)
   let p23:=fun hu=>k121 p22 hu
   let p24:=fun hu=>k488 hu a2 a3
   let p25:=fun hu=>k287 p5 hu
   let p26:=nn (fun hu=>k50 hu p24 p25)
   let p27:=fun hu=>k232 hu p26
   let p28:=fun hu=>k351 hu
   let p29:=nn (fun hu=>k26 p27 p28 hu)
   let p30:=fun hu=>k231 p29 hu
   let p31:=nn (fun hu=>k34 hu p23 p30)
   let p32:=fun hu=>k277 p31 hu
   let p33:=fun hu=>k353 hu
   let p34:=nn (fun hu=>k57 p32 p33 hu)
   let p35:=fun hu=>k189 hu p34
   let p36:=nn (fun hu=>k20 p18 hu p35)
   let p37:=fun hu=>k325 hu p21
   let p38:=nn (fun hu=>k52 p37 hu p17)
   k186 p36 p38
  have k493:c 28 ≠ 1 → c 21 = 1 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k480 hu a2
   let p1:=fun hu=>k244 a1 hu
   let p2:=fun hu=>k458 hu a2
   let p3:=fun hu=>k489 hu a0 a1 p2
   let p4:=fun hu=>k473 hu p1 p3 p2
   let p5:=fun hu=>k490 hu p4 p3 a0 a1
   let p6:=nn (fun hu=>k69 hu p5 p2)
   let p7:=fun hu=>k325 hu p6
   let p8:=fun hu=>k235 a1 hu
   let p9:=fun hu=>k492 hu a0 a1 a2
   let p10:=nn (fun hu=>k30 p9 p8 hu)
   let p11:=fun hu=>k252 p10 hu
   let p12:=nn (fun hu=>k35 hu a0 p11)
   let p13:=fun hu=>k285 p12 hu
   let p14:=fun hu=>k488 hu a1 a2
   let p15:=nn (fun hu=>k50 p13 p14 hu)
   let p16:=nn (fun hu=>k461 p6 p8 p15 hu)
   let p17:=fun hu=>k187 p16 hu
   let p18:=nn (fun hu=>k52 p7 hu p17)
   let p19:=fun hu=>k271 hu p18
   let p20:=nn (fun hu=>k33 p0 p19 hu)
   let p21:=fun hu=>k269 p20 hu
   let p22:=fun hu=>k443 hu p0 p21
   k455 a1 p22 p15 p21
  have k494:c 37 ≠ 2 → c 47 ≠ 0 → c 37 ≠ 0 → c 21 = 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k400 hu a1 a0
   let p1:=nn (fun hu=>k46 a2 hu a0)
   let p2:=fun hu=>k268 hu p1
   let p3:=nn (fun hu=>k33 p0 p2 hu)
   let p4:=fun hu=>k272 p3 hu
   let p5:=fun hu=>k395 hu p0 a4 p4
   let p6:=fun hu=>k317 p1 hu
   let p7:=fun hu=>k458 hu a4
   let p8:=nn (fun hu=>k69 hu p6 p7)
   let p9:=fun hu=>k325 hu p8
   let p10:=nn (fun hu=>k52 p9 hu p4)
   let p11:=fun hu=>k186 hu p10
   let p12:=nn (fun hu=>k20 p5 p11 hu)
   let p13:=fun hu=>k194 p12 hu
   let p14:=fun hu=>k453 hu p5 p13
   let p15:=fun hu=>k488 hu a3 a4
   let p16:=fun hu=>k455 a3 a1 hu a0
   let p17:=nn (fun hu=>k50 hu p15 p16)
   let p18:=fun hu=>k232 hu p17
   let p19:=fun hu=>k351 hu
   let p20:=nn (fun hu=>k26 p18 p19 hu)
   let p21:=fun hu=>k231 p20 hu
   let p22:=nn (fun hu=>k34 p14 hu p21)
   let p23:=fun hu=>k280 p22 hu
   let p24:=nn (fun hu=>k68 hu p23 p13)
   let p25:=fun hu=>k226 hu p24
   let p26:=fun hu=>k235 a3 hu
   let p27:=fun hu=>k123 hu p17
   let p28:=nn (fun hu=>k493 hu a3 a4)
   let p29:=fun hu=>k289 p28 hu
   let p30:=fun hu=>k311 p1 hu
   let p31:=nn (fun hu=>k62 a1 p30 hu)
   let p32:=fun hu=>k340 p31 hu
   let p33:=nn (fun hu=>k64 hu p29 p32)
   let p34:=fun hu=>k341 p33 hu
   let p35:=fun hu=>k244 a3 hu
   let p36:=nn (fun hu=>k65 p34 p35 hu)
   let p37:=fun hu=>k329 hu p36
   let p38:=fun hu=>k399 hu p26 p27 p37
   let p39:=fun hu=>k121 hu p22
   let p40:=nn (fun hu=>k9 p27 p39 hu)
   let p41:=fun hu=>k116 p40 hu
   k25 p25 p38 p41
  have k495:c 47 ≠ 0 → c 37 ≠ 0 → c 21 = 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k244 a2 hu
   let p1:=fun hu=>k458 hu a3
   let p2:=fun hu=>k473 hu p0 a1 p1
   let p3:=fun hu=>k480 hu a3
   let p4:=nn (fun hu=>k494 hu a0 a1 a2 a3)
   let p5:=fun hu=>k269 hu p4
   let p6:=nn (fun hu=>k33 p3 hu p5)
   let p7:=fun hu=>k271 p6 hu
   let p8:=fun hu=>k241 a2 hu
   let p9:=fun hu=>k312 p4 hu
   let p10:=nn (fun hu=>k62 a0 hu p9)
   let p11:=nn (fun hu=>k491 p10 hu a1 p0)
   let p12:=fun hu=>k324 hu p11
   let p13:=nn (fun hu=>k48 hu p8 p12)
   let p14:=fun hu=>k319 p13 hu
   let p15:=fun hu=>k488 hu a2 a3
   let p16:=nn (fun hu=>k50 p14 p15 hu)
   let p17:=nn (fun hu=>k462 a2 p16 hu a1 p1)
   let p18:=fun hu=>k187 p17 hu
   let p19:=nn (fun hu=>k52 hu p7 p18)
   let p20:=fun hu=>k325 p19 hu
   let p21:=nn (fun hu=>k69 p20 hu p1)
   let p22:=fun hu=>k331 hu p21
   let p23:=nn (fun hu=>k53 p2 p22 hu)
   let p24:=fun hu=>k225 hu p23
   let p25:=fun hu=>k235 a2 hu
   let p26:=fun hu=>k460 hu p24 p2 p25
   let p27:=fun hu=>k125 hu p16
   let p28:=nn (fun hu=>k9 p26 hu p27)
   let p29:=fun hu=>k183 hu p21
   let p30:=fun hu=>k178 hu p17
   let p31:=nn (fun hu=>k19 hu p29 p30)
   let p32:=fun hu=>k179 p31 hu
   let p33:=nn (fun hu=>k25 p32 hu p24)
   k115 p28 p33
  have k496:c 37 ≠ 0 → c 21 = 1 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k244 a1 hu
   let p1:=fun hu=>k458 hu a2
   let p2:=fun hu=>k473 hu p0 a0 p1
   let p3:=fun hu=>k480 hu a2
   let p4:=nn (fun hu=>k495 hu a0 a1 a2)
   let p5:=nn (fun hu=>k443 p4 p3 hu)
   let p6:=fun hu=>k269 hu p5
   let p7:=nn (fun hu=>k33 p3 hu p6)
   let p8:=fun hu=>k271 p7 hu
   let p9:=fun hu=>k241 a1 hu
   let p10:=fun hu=>k338 p4 hu
   let p11:=nn (fun hu=>k493 hu a1 a2)
   let p12:=fun hu=>k289 p11 hu
   let p13:=nn (fun hu=>k64 p10 p12 hu)
   let p14:=fun hu=>k324 hu p13
   let p15:=nn (fun hu=>k48 hu p9 p14)
   let p16:=fun hu=>k319 p15 hu
   let p17:=fun hu=>k488 hu a1 a2
   let p18:=nn (fun hu=>k50 p16 p17 hu)
   let p19:=nn (fun hu=>k462 a1 p18 hu a0 p1)
   let p20:=fun hu=>k187 p19 hu
   let p21:=nn (fun hu=>k52 hu p8 p20)
   let p22:=fun hu=>k325 p21 hu
   let p23:=nn (fun hu=>k69 p22 hu p1)
   let p24:=fun hu=>k331 hu p23
   let p25:=nn (fun hu=>k53 p2 p24 hu)
   let p26:=fun hu=>k225 hu p25
   let p27:=fun hu=>k235 a1 hu
   let p28:=fun hu=>k460 hu p26 p2 p27
   let p29:=fun hu=>k125 hu p18
   let p30:=nn (fun hu=>k9 p28 hu p29)
   let p31:=fun hu=>k183 hu p23
   let p32:=fun hu=>k178 hu p19
   let p33:=nn (fun hu=>k19 hu p31 p32)
   let p34:=fun hu=>k179 p33 hu
   let p35:=nn (fun hu=>k25 p34 hu p26)
   k115 p30 p35
  have k497:c 21 = 1 → c 45 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k496 hu a0 a1)
   let p1:=fun hu=>k316 p0 hu
   let p2:=fun hu=>k458 hu a1
   let p3:=nn (fun hu=>k69 p1 hu p2)
   let p4:=fun hu=>k183 hu p3
   let p5:=fun hu=>k331 hu p3
   let p6:=fun hu=>k313 p0 hu
   let p7:=fun hu=>k244 a0 hu
   let p8:=nn (fun hu=>k65 p6 p7 hu)
   let p9:=fun hu=>k329 hu p8
   let p10:=nn (fun hu=>k53 hu p5 p9)
   let p11:=fun hu=>k223 hu p10
   let p12:=fun hu=>k235 a0 hu
   let p13:=fun hu=>k488 hu a0 a1
   let p14:=fun hu=>k310 p0 hu
   let p15:=fun hu=>k47 p0 hu
   let p16:=fun hu=>k455 a0 p14 hu p15
   let p17:=nn (fun hu=>k50 hu p13 p16)
   let p18:=fun hu=>k123 hu p17
   let p19:=fun hu=>k399 hu p12 p18 p9
   let p20:=nn (fun hu=>k25 p11 p19 hu)
   let p21:=fun hu=>k181 hu p20
   let p22:=nn (fun hu=>k19 hu p4 p21)
   let p23:=fun hu=>k176 p22 hu
   let p24:=fun hu=>k227 p20 hu
   let p25:=fun hu=>k453 hu p23 p24
   let p26:=fun hu=>k116 hu p20
   let p27:=nn (fun hu=>k9 p18 hu p26)
   let p28:=fun hu=>k121 p27 hu
   let p29:=fun hu=>k232 hu p17
   let p30:=fun hu=>k351 hu
   let p31:=nn (fun hu=>k26 p29 p30 hu)
   let p32:=fun hu=>k231 p31 hu
   k34 p25 p28 p32
  have k498:c 39 = 0 → c 19 ≠ 0 → c 32 ≠ 0 → c 41 ≠ 2 → c 14 ≠ 1 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k232 hu a0
   let p1:=fun hu=>k351 hu
   let p2:=nn (fun hu=>k26 p0 p1 hu)
   let p3:=fun hu=>k229 p2 hu
   let p4:=fun hu=>k398 hu p3 a5
   let p5:=nn (fun hu=>k39 a2 p4 hu)
   let p6:=fun hu=>k284 hu p5
   let p7:=fun hu=>k410 a0 hu p6 a3
   let p8:=nn (fun hu=>k25 a1 p7 hu)
   let p9:=fun hu=>k181 hu p8
   let p10:=nn (fun hu=>k19 hu a4 p9)
   let p11:=fun hu=>k176 p10 hu
   let p12:=fun hu=>k227 p8 hu
   let p13:=fun hu=>k453 hu p11 p12
   let p14:=fun hu=>k123 hu a0
   let p15:=fun hu=>k116 hu p8
   let p16:=nn (fun hu=>k9 p14 hu p15)
   let p17:=fun hu=>k121 p16 hu
   let p18:=fun hu=>k231 p2 hu
   k34 p13 p17 p18
  have k499:c 39 = 2 → c 28 ≠ 1 → c 38 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k287 hu a0
   let p1:=nn (fun hu=>k35 hu a1 p0)
   let p2:=fun hu=>k288 p1 hu
   let p3:=fun hu=>k321 hu a0
   let p4:=nn (fun hu=>k48 a2 hu p3)
   let p5:=fun hu=>k323 p4 hu
   k64 p2 p5 a3
  have k500:c 50 = 2 → c 41 ≠ 1 → c 14 ≠ 1 → c 47 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k245 hu a0
   let p1:=nn (fun hu=>k27 hu a4 p0)
   let p2:=fun hu=>k343 hu a0
   let p3:=fun hu=>k329 hu a0
   let p4:=nn (fun hu=>k53 hu a1 p3)
   let p5:=fun hu=>k223 hu p4
   let p6:=fun hu=>k237 p1 hu
   let p7:=fun hu=>k498 hu p5 p6 p3 a2 a3
   let p8:=fun hu=>k234 p1 hu
   let p9:=fun hu=>k411 hu p7 p8 a4
   let p10:=fun hu=>k240 p1 hu
   let p11:=fun hu=>k499 hu p9 p10 p2
   let p12:=nn (fun hu=>k50 p7 hu p11)
   let p13:=fun hu=>k320 hu p12
   let p14:=nn (fun hu=>k445 p1 hu a3 p2 p13 p9)
   let p15:=fun hu=>k391 p1 hu p13
   let p16:=nn (fun hu=>k62 a3 hu p15)
   k300 p14 p16
  have k501:c 39 = 1 → c 49 ≠ 1 → c 47 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k286 hu a0
   let p1:=fun hu=>k320 hu a0
   let p2:=nn (fun hu=>k479 a3 a1 a0 hu)
   let p3:=fun hu=>k261 p2 hu
   let p4:=nn (fun hu=>k48 hu p1 p3)
   let p5:=fun hu=>k322 p4 hu
   let p6:=nn (fun hu=>k64 p5 a1 hu)
   let p7:=fun hu=>k290 hu p6
   let p8:=nn (fun hu=>k35 hu p0 p7)
   let p9:=fun hu=>k282 p8 hu
   let p10:=fun hu=>k340 hu p6
   let p11:=nn (fun hu=>k62 a2 hu p10)
   let p12:=fun hu=>k300 hu p11
   let p13:=fun hu=>k258 p2 hu
   k39 p9 p12 p13
  have k502:c 49 = 2 → c 28 ≠ 1 → c 39 ≠ 1 → c 47 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k290 hu a0
   let p1:=nn (fun hu=>k35 hu a1 p0)
   let p2:=fun hu=>k282 p1 hu
   let p3:=fun hu=>k340 hu a0
   let p4:=nn (fun hu=>k62 a3 hu p3)
   let p5:=fun hu=>k300 hu p4
   let p6:=nn (fun hu=>k39 p2 p5 hu)
   let p7:=fun hu=>k239 hu p6
   let p8:=nn (fun hu=>k27 hu a4 p7)
   let p9:=fun hu=>k285 p1 hu
   let p10:=nn (fun hu=>k50 p9 a2 hu)
   let p11:=fun hu=>k258 hu p6
   let p12:=nn (fun hu=>k396 p10 p11 hu)
   k240 p8 p12
  have k503:c 28 ≠ 1 → c 49 ≠ 1 → c 47 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k501 hu a1 a2 a3
   let p1:=fun hu=>k502 hu a0 p0 a2 a3
   let p2:=nn (fun hu=>k64 hu a1 p1)
   let p3:=fun hu=>k322 hu p2
   let p4:=fun hu=>k499 hu a0 p3 p1
   let p5:=nn (fun hu=>k50 hu p0 p4)
   let p6:=fun hu=>k232 hu p5
   let p7:=fun hu=>k351 hu
   let p8:=nn (fun hu=>k26 p6 p7 hu)
   let p9:=fun hu=>k288 hu p2
   let p10:=nn (fun hu=>k35 p9 a0 hu)
   let p11:=fun hu=>k449 hu a3 p5
   let p12:=nn (fun hu=>k467 p10 a1 p11 hu)
   k229 p8 p12
  have k504:c 32 ≠ 0 → c 38 ≠ 0 → c 32 ≠ 1 → c 23 ≠ 1 → c 39 ≠ 1 → c 41 ≠ 1 → c 14 ≠ 1 → c 47 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k39 a0 a2 hu)
   let p1:=fun hu=>k258 hu p0
   let p2:=fun hu=>k396 hu p1 a1
   let p3:=nn (fun hu=>k50 hu a4 p2)
   let p4:=fun hu=>k239 hu p0
   let p5:=nn (fun hu=>k27 hu a8 p4)
   let p6:=fun hu=>k234 p5 hu
   let p7:=nn (fun hu=>k30 p6 a3 hu)
   let p8:=fun hu=>k255 p7 hu
   let p9:=nn (fun hu=>k498 p3 hu a0 p8 a6 a7)
   let p10:=nn (fun hu=>k53 hu a5 p8)
   k223 p9 p10
  have k505:c 32 = 0 → c 28 = 1 → c 39 ≠ 1 → c 41 ≠ 1 → c 14 ≠ 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k41 a0 hu
   let p1:=nn (fun hu=>k404 a1 hu a5 p0)
   let p2:=fun hu=>k253 p1 hu
   let p3:=fun hu=>k251 hu a1
   let p4:=fun hu=>k449 a0 a5 hu
   let p5:=nn (fun hu=>k50 p4 a2 hu)
   let p6:=fun hu=>k459 hu p2 p3 p5
   let p7:=fun hu=>k117 hu p1
   let p8:=fun hu=>k125 hu p5
   let p9:=nn (fun hu=>k9 p7 hu p8)
   let p10:=fun hu=>k115 p9 hu
   let p11:=nn (fun hu=>k53 p2 a3 hu)
   let p12:=fun hu=>k225 hu p11
   let p13:=nn (fun hu=>k25 hu p10 p12)
   let p14:=fun hu=>k226 p13 hu
   let p15:=nn (fun hu=>k414 p9 p4 hu)
   let p16:=fun hu=>k281 p15 hu
   let p17:=nn (fun hu=>k68 p14 hu p16)
   let p18:=fun hu=>k193 hu p17
   let p19:=fun hu=>k179 hu p13
   let p20:=nn (fun hu=>k19 p19 a4 hu)
   let p21:=fun hu=>k178 p20 hu
   k20 p6 p18 p21
  have k506:c 37 = 0 → c 45 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k313 a0 hu
   let p1:=fun hu=>k316 a0 hu
   let p2:=fun hu=>k458 hu a1
   let p3:=nn (fun hu=>k69 p1 hu p2)
   let p4:=fun hu=>k331 hu p3
   let p5:=fun hu=>k183 hu p3
   let p6:=fun hu=>k310 a0 hu
   let p7:=fun hu=>k497 hu a1
   let p8:=fun hu=>k500 hu p4 p5 p6 p7
   let p9:=nn (fun hu=>k65 p0 hu p8)
   let p10:=fun hu=>k342 hu p9
   let p11:=nn (fun hu=>k503 hu p10 p6 p7)
   let p12:=fun hu=>k501 hu p10 p6 p7
   let p13:=fun hu=>k505 hu p11 p12 p4 p5 p7
   let p14:=fun hu=>k283 p11 hu
   let p15:=fun hu=>k251 hu p11
   let p16:=nn (fun hu=>k504 p13 hu p14 p15 p12 p4 p5 p6 p7)
   let p17:=fun hu=>k240 hu p16
   let p18:=nn (fun hu=>k39 p13 p14 hu)
   let p19:=fun hu=>k239 hu p18
   k27 p17 p7 p19
  have k507:c 54 = 1 → c 32 = 0 → c 28 = 1 → c 39 ≠ 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k331 hu a0
   let p1:=fun hu=>k183 hu a0
   k505 a1 a2 a3 p0 p1 a4
  have k508:c 38 = 0 → c 28 = 1 → c 39 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k480 hu a3
   let p1:=fun hu=>k506 hu a3
   let p2:=fun hu=>k283 a1 hu
   let p3:=fun hu=>k240 hu a0
   let p4:=fun hu=>k497 hu a3
   let p5:=nn (fun hu=>k27 p3 p4 hu)
   let p6:=fun hu=>k239 p5 hu
   let p7:=nn (fun hu=>k39 hu p2 p6)
   let p8:=fun hu=>k299 p7 hu
   let p9:=fun hu=>k322 a0 hu
   let p10:=fun hu=>k289 a1 hu
   let p11:=nn (fun hu=>k64 p9 p10 hu)
   let p12:=fun hu=>k340 hu p11
   let p13:=nn (fun hu=>k62 p8 hu p12)
   let p14:=fun hu=>k311 hu p13
   let p15:=nn (fun hu=>k46 p1 p14 hu)
   let p16:=fun hu=>k269 hu p15
   let p17:=nn (fun hu=>k33 p0 hu p16)
   let p18:=fun hu=>k507 hu p7 a1 a2 p4
   let p19:=fun hu=>k458 hu a3
   let p20:=nn (fun hu=>k69 hu p18 p19)
   let p21:=fun hu=>k325 hu p20
   let p22:=fun hu=>k251 hu a1
   let p23:=fun hu=>k319 a0 hu
   let p24:=nn (fun hu=>k50 p23 a2 hu)
   let p25:=nn (fun hu=>k461 p20 p22 p24 hu)
   let p26:=fun hu=>k187 p25 hu
   let p27:=nn (fun hu=>k52 p21 hu p26)
   k271 p17 p27
  have k509:c 32 = 0 → c 28 = 1 → c 39 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k506 hu a3
   let p1:=fun hu=>k480 hu a3
   let p2:=fun hu=>k497 hu a3
   let p3:=fun hu=>k507 hu a0 a1 a2 p2
   let p4:=fun hu=>k458 hu a3
   let p5:=nn (fun hu=>k69 hu p3 p4)
   let p6:=fun hu=>k325 hu p5
   let p7:=fun hu=>k251 hu a1
   let p8:=fun hu=>k449 a0 p2 hu
   let p9:=nn (fun hu=>k50 p8 a2 hu)
   let p10:=nn (fun hu=>k461 p5 p7 p9 hu)
   let p11:=fun hu=>k187 p10 hu
   let p12:=nn (fun hu=>k52 p6 hu p11)
   let p13:=fun hu=>k271 hu p12
   let p14:=nn (fun hu=>k33 p1 p13 hu)
   let p15:=fun hu=>k269 p14 hu
   let p16:=nn (fun hu=>k46 p0 hu p15)
   let p17:=fun hu=>k314 p16 hu
   let p18:=fun hu=>k237 hu a0
   let p19:=nn (fun hu=>k27 p18 p2 hu)
   let p20:=fun hu=>k245 p19 hu
   let p21:=nn (fun hu=>k65 hu p17 p20)
   let p22:=fun hu=>k341 hu p21
   let p23:=fun hu=>k289 a1 hu
   let p24:=fun hu=>k299 a0 hu
   let p25:=fun hu=>k311 p16 hu
   let p26:=nn (fun hu=>k62 p24 p25 hu)
   let p27:=fun hu=>k340 p26 hu
   k64 p22 p23 p27
  have k510:c 50 ≠ 1 → c 32 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k480 hu a2
   let p1:=fun hu=>k497 hu a2
   let p2:=fun hu=>k239 hu a1
   let p3:=nn (fun hu=>k27 hu p1 p2)
   let p4:=fun hu=>k243 p3 hu
   let p5:=nn (fun hu=>k65 p4 a0 hu)
   let p6:=fun hu=>k315 hu p5
   let p7:=fun hu=>k443 hu p0 p6
   let p8:=fun hu=>k343 hu p5
   let p9:=fun hu=>k506 hu a2
   let p10:=fun hu=>k491 hu p8 p9 a0
   let p11:=fun hu=>k301 a1 hu
   k62 p7 p10 p11
  have k511:c 28 = 1 → c 39 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k509 hu a0 a1 a2
   let p1:=fun hu=>k283 a0 hu
   let p2:=nn (fun hu=>k39 p0 p1 hu)
   let p3:=nn (fun hu=>k510 hu p2 a2)
   let p4:=fun hu=>k328 hu p3
   let p5:=fun hu=>k497 hu a2
   let p6:=fun hu=>k239 hu p2
   let p7:=nn (fun hu=>k27 hu p5 p6)
   let p8:=fun hu=>k234 p7 hu
   let p9:=fun hu=>k251 hu a0
   let p10:=nn (fun hu=>k30 p8 p9 hu)
   let p11:=fun hu=>k255 p10 hu
   let p12:=nn (fun hu=>k53 hu p4 p11)
   let p13:=fun hu=>k330 p12 hu
   let p14:=fun hu=>k458 hu a2
   let p15:=nn (fun hu=>k69 p13 hu p14)
   let p16:=fun hu=>k183 hu p15
   let p17:=fun hu=>k223 hu p12
   let p18:=fun hu=>k258 hu p2
   let p19:=fun hu=>k508 hu a0 a1 a2
   let p20:=fun hu=>k396 hu p18 p19
   let p21:=nn (fun hu=>k50 hu a1 p20)
   let p22:=fun hu=>k123 hu p21
   let p23:=fun hu=>k399 hu p9 p22 p11
   let p24:=nn (fun hu=>k25 p17 p23 hu)
   let p25:=fun hu=>k181 hu p24
   let p26:=nn (fun hu=>k19 hu p16 p25)
   let p27:=fun hu=>k119 hu p10
   let p28:=nn (fun hu=>k9 p22 hu p27)
   let p29:=fun hu=>k121 p28 hu
   let p30:=fun hu=>k232 hu p21
   let p31:=fun hu=>k351 hu
   let p32:=nn (fun hu=>k26 p30 p31 hu)
   let p33:=fun hu=>k231 p32 hu
   let p34:=nn (fun hu=>k34 hu p29 p33)
   let p35:=fun hu=>k227 p24 hu
   let p36:=nn (fun hu=>k453 p34 hu p35)
   k176 p26 p36
  have k512:c 49 ≠ 1 → c 28 ≠ 1 → c 39 ≠ 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k503 a1 a0 hu a3)
   let p1:=fun hu=>k338 p0 hu
   let p2:=nn (fun hu=>k64 p1 a0 hu)
   let p3:=fun hu=>k290 hu p2
   let p4:=nn (fun hu=>k35 hu a1 p3)
   let p5:=fun hu=>k285 p4 hu
   let p6:=fun hu=>k336 hu p0
   let p7:=fun hu=>k354 hu
   let p8:=nn (fun hu=>k58 p6 p7 hu)
   let p9:=fun hu=>k263 hu p8
   let p10:=nn (fun hu=>k476 p0 a3 a0 hu p9)
   let p11:=fun hu=>k49 hu p10
   let p12:=fun hu=>k396 hu p9 p11
   k50 p5 a2 p12
  have k513:c 39 = 0 → c 32 = 1 → c 50 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 hu a1
   let p1:=fun hu=>k232 hu a0
   let p2:=fun hu=>k351 hu
   let p3:=nn (fun hu=>k26 p1 p2 hu)
   let p4:=fun hu=>k229 p3 hu
   let p5:=nn (fun hu=>k464 hu p0 a0 p4)
   let p6:=fun hu=>k243 p5 hu
   let p7:=nn (fun hu=>k398 a1 p4 hu)
   let p8:=fun hu=>k458 hu a3
   let p9:=fun hu=>k470 a0 hu p8
   let p10:=nn (fun hu=>k443 p7 p9 hu)
   let p11:=fun hu=>k315 p10 hu
   k65 p6 a2 p11
  have k514:c 32 ≠ 0 → c 39 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k480 hu a2
   let p1:=fun hu=>k506 hu a2
   let p2:=fun hu=>k354 hu
   let p3:=fun hu=>k511 hu a1 a2
   let p4:=fun hu=>k497 hu a2
   let p5:=nn (fun hu=>k512 hu p3 a1 p4)
   let p6:=fun hu=>k342 p5 hu
   let p7:=fun hu=>k510 p6 hu a2
   let p8:=nn (fun hu=>k39 a0 hu p7)
   let p9:=fun hu=>k513 hu p8 p6 a2
   let p10:=nn (fun hu=>k50 p9 a1 hu)
   let p11:=nn (fun hu=>k389 p10 p7 p5 hu)
   let p12:=fun hu=>k323 hu p5
   let p13:=nn (fun hu=>k474 p11 a0 p12 hu)
   let p14:=fun hu=>k263 p13 hu
   let p15:=nn (fun hu=>k58 hu p2 p14)
   let p16:=fun hu=>k336 p15 hu
   let p17:=fun hu=>k339 hu p5
   let p18:=nn (fun hu=>k62 p16 p17 hu)
   let p19:=fun hu=>k312 hu p18
   let p20:=nn (fun hu=>k46 p1 hu p19)
   let p21:=fun hu=>k268 hu p20
   let p22:=nn (fun hu=>k33 p0 p21 hu)
   let p23:=fun hu=>k272 p22 hu
   let p24:=fun hu=>k395 hu p0 a2 p23
   let p25:=fun hu=>k317 p20 hu
   let p26:=fun hu=>k458 hu a2
   let p27:=nn (fun hu=>k69 hu p25 p26)
   let p28:=fun hu=>k325 hu p27
   let p29:=nn (fun hu=>k52 p28 hu p23)
   let p30:=fun hu=>k186 hu p29
   let p31:=fun hu=>k182 hu p27
   let p32:=fun hu=>k287 hu p10
   let p33:=nn (fun hu=>k35 hu p3 p32)
   let p34:=fun hu=>k250 hu p33
   let p35:=fun hu=>k236 p11 hu
   let p36:=nn (fun hu=>k30 p34 hu p35)
   let p37:=fun hu=>k118 hu p36
   let p38:=fun hu=>k125 hu p10
   let p39:=nn (fun hu=>k9 hu p37 p38)
   let p40:=fun hu=>k114 p39 hu
   let p41:=fun hu=>k473 hu p6 p1 p26
   let p42:=fun hu=>k254 p36 hu
   let p43:=nn (fun hu=>k53 p41 p42 hu)
   let p44:=fun hu=>k225 hu p43
   let p45:=nn (fun hu=>k25 p40 hu p44)
   let p46:=fun hu=>k180 hu p45
   let p47:=nn (fun hu=>k19 p31 p46 hu)
   let p48:=fun hu=>k178 p47 hu
   k20 p24 p30 p48
  have k515:c 39 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k514 hu a0 a1)
   let p1:=fun hu=>k282 hu p0
   let p2:=fun hu=>k511 hu a0 a1
   let p3:=nn (fun hu=>k35 p1 p2 hu)
   let p4:=fun hu=>k497 hu a1
   let p5:=fun hu=>k449 p0 p4 hu
   let p6:=nn (fun hu=>k50 p5 a0 hu)
   k287 p3 p6
  have k516:c 32 = 0 → c 45 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k480 hu a1
   let p1:=fun hu=>k506 hu a1
   let p2:=fun hu=>k299 a0 hu
   let p3:=nn (fun hu=>k515 hu a1)
   let p4:=fun hu=>k497 hu a1
   let p5:=nn (fun hu=>k501 p3 hu p2 p4)
   let p6:=fun hu=>k339 hu p5
   let p7:=nn (fun hu=>k62 p2 p6 hu)
   let p8:=fun hu=>k312 hu p7
   let p9:=nn (fun hu=>k46 p1 hu p8)
   let p10:=fun hu=>k268 hu p9
   let p11:=nn (fun hu=>k33 p0 p10 hu)
   let p12:=fun hu=>k272 p11 hu
   let p13:=fun hu=>k395 hu p0 a1 p12
   let p14:=fun hu=>k317 p9 hu
   let p15:=fun hu=>k458 hu a1
   let p16:=nn (fun hu=>k69 hu p14 p15)
   let p17:=fun hu=>k325 hu p16
   let p18:=nn (fun hu=>k52 p17 hu p12)
   let p19:=fun hu=>k186 hu p18
   let p20:=nn (fun hu=>k20 p13 p19 hu)
   let p21:=fun hu=>k194 p20 hu
   let p22:=fun hu=>k453 hu p13 p21
   let p23:=fun hu=>k182 hu p16
   let p24:=fun hu=>k178 hu p20
   let p25:=nn (fun hu=>k19 p23 hu p24)
   let p26:=fun hu=>k180 p25 hu
   let p27:=fun hu=>k342 p5 hu
   let p28:=fun hu=>k473 hu p27 p1 p15
   let p29:=fun hu=>k286 hu p3
   let p30:=fun hu=>k124 hu p3
   let p31:=fun hu=>k40 a0 hu
   let p32:=fun hu=>k485 hu p16 p1 p6 p29 p30 p31 a1
   let p33:=fun hu=>k237 hu a0
   let p34:=nn (fun hu=>k27 p33 p4 hu)
   let p35:=fun hu=>k236 p34 hu
   let p36:=nn (fun hu=>k30 p32 hu p35)
   let p37:=fun hu=>k254 p36 hu
   let p38:=nn (fun hu=>k53 p28 p37 hu)
   let p39:=fun hu=>k225 hu p38
   let p40:=nn (fun hu=>k25 hu p26 p39)
   let p41:=fun hu=>k226 p40 hu
   let p42:=nn (fun hu=>k68 p41 hu p21)
   let p43:=fun hu=>k280 hu p42
   let p44:=fun hu=>k114 hu p40
   let p45:=nn (fun hu=>k9 p44 p30 hu)
   let p46:=fun hu=>k122 p45 hu
   k34 p22 p43 p46
  have k517:c 19 = 0 → c 53 ≠ 2 → c 27 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k226 a0 hu
   let p1:=nn (fun hu=>k68 p0 hu a1)
   let p2:=fun hu=>k280 hu p1
   let p3:=fun hu=>k114 hu a0
   let p4:=nn (fun hu=>k9 p3 a3 hu)
   let p5:=fun hu=>k122 p4 hu
   k34 a2 p2 p5
  have k518:c 47 ≠ 0 → c 50 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k515 hu a2)
   let p1:=fun hu=>k124 hu p0
   let p2:=fun hu=>k480 hu a2
   let p3:=fun hu=>k506 hu a2
   let p4:=fun hu=>k516 hu a2
   let p5:=fun hu=>k510 a1 hu a2
   let p6:=nn (fun hu=>k39 p4 hu p5)
   let p7:=fun hu=>k300 p6 hu
   let p8:=nn (fun hu=>k62 a0 p7 hu)
   let p9:=fun hu=>k312 hu p8
   let p10:=nn (fun hu=>k46 p3 hu p9)
   let p11:=fun hu=>k268 hu p10
   let p12:=nn (fun hu=>k33 p2 p11 hu)
   let p13:=fun hu=>k272 p12 hu
   let p14:=fun hu=>k395 hu p2 a2 p13
   let p15:=fun hu=>k317 p10 hu
   let p16:=fun hu=>k458 hu a2
   let p17:=nn (fun hu=>k69 hu p15 p16)
   let p18:=fun hu=>k325 hu p17
   let p19:=nn (fun hu=>k52 p18 hu p13)
   let p20:=fun hu=>k186 hu p19
   let p21:=nn (fun hu=>k20 p14 p20 hu)
   let p22:=fun hu=>k194 p21 hu
   let p23:=fun hu=>k351 hu
   let p24:=nn (fun hu=>k398 p6 hu a0)
   let p25:=fun hu=>k229 hu p24
   let p26:=nn (fun hu=>k26 hu p23 p25)
   let p27:=fun hu=>k230 p26 hu
   let p28:=fun hu=>k517 hu p22 p27 p1
   let p29:=fun hu=>k182 hu p17
   let p30:=fun hu=>k178 hu p21
   let p31:=nn (fun hu=>k19 p29 hu p30)
   let p32:=fun hu=>k180 p31 hu
   let p33:=nn (fun hu=>k25 p28 p32 hu)
   let p34:=fun hu=>k116 hu p33
   let p35:=nn (fun hu=>k9 hu p1 p34)
   let p36:=fun hu=>k117 p35 hu
   let p37:=fun hu=>k473 hu a1 p3 p16
   let p38:=fun hu=>k225 p33 hu
   let p39:=nn (fun hu=>k53 p37 hu p38)
   let p40:=fun hu=>k254 hu p39
   let p41:=fun hu=>k320 hu p0
   let p42:=fun hu=>k391 hu p8 p41
   let p43:=fun hu=>k497 hu a2
   let p44:=nn (fun hu=>k27 p42 p43 hu)
   let p45:=fun hu=>k236 p44 hu
   k30 p36 p40 p45
  have k519:c 50 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k497 hu a1
   let p1:=fun hu=>k516 hu a1
   let p2:=nn (fun hu=>k515 hu a1)
   let p3:=fun hu=>k320 hu p2
   let p4:=nn (fun hu=>k518 hu a0 a1)
   let p5:=fun hu=>k336 hu p4
   let p6:=fun hu=>k354 hu
   let p7:=nn (fun hu=>k58 p5 p6 hu)
   let p8:=fun hu=>k263 hu p7
   let p9:=fun hu=>k474 hu p1 p3 p8
   let p10:=nn (fun hu=>k27 hu p0 p9)
   let p11:=fun hu=>k480 hu a1
   let p12:=nn (fun hu=>k443 p4 p11 hu)
   let p13:=fun hu=>k315 p12 hu
   let p14:=nn (fun hu=>k65 hu a0 p13)
   k243 p10 p14
  have k520:c 49 ≠ 1 → c 21 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k501 a2 a0 hu a1)
   let p1:=fun hu=>k336 hu p0
   let p2:=fun hu=>k354 hu
   let p3:=nn (fun hu=>k479 a1 a0 a2 hu)
   let p4:=fun hu=>k263 p3 hu
   k58 p1 p2 p4
  have k521:c 45 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k497 hu a0
   let p1:=nn (fun hu=>k515 hu a0)
   let p2:=nn (fun hu=>k520 hu p0 p1)
   let p3:=nn (fun hu=>k519 hu a0)
   k342 p2 p3
  have k522:c 22 = 1 → False :=fun a0=>
   let p0:=fun hu=>k246 a0 hu
   k521 p0
  have k523:c 55 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k435 hu a0)
   k522 p0
  have k524:c 17 = 1 → c 1 ≠ 0 → c 34 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=nn (fun hu=>k43 a2 p0 hu)
   let p2:=fun hu=>k201 a0 hu
   let p3:=nn (fun hu=>k429 a3 hu p2 a1)
   k309 p1 p3
  have k525:c 55 = 0 → c 3 ≠ 1 → c 13 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k173 hu a0
   let p1:=nn (fun hu=>k18 p0 hu a2)
   let p2:=fun hu=>k171 p1 hu
   let p3:=fun hu=>k111 hu a0
   let p4:=nn (fun hu=>k7 p3 a1 hu)
   let p5:=fun hu=>k110 p4 hu
   k67 a3 p2 p5
  have k526:c 35 ≠ 1 → c 35 ≠ 0 → c 18 ≠ 1 → c 0 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k427 hu a3 a4 a0
   let p1:=nn (fun hu=>k44 a1 a0 hu)
   let p2:=fun hu=>k220 hu p1
   k24 p0 a2 p2
  have k527:c 17 = 2 → c 11 ≠ 2 → c 51 ≠ 1 → c 18 ≠ 1 → c 36 ≠ 1 → c 0 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k214 a0 hu
   let p1:=nn (fun hu=>k66 hu a2 p0)
   let p2:=fun hu=>k158 hu p1
   let p3:=nn (fun hu=>k14 p2 hu a1)
   let p4:=fun hu=>k156 p3 hu
   let p5:=fun hu=>k205 a0 hu
   let p6:=nn (fun hu=>k38 hu p4 p5)
   let p7:=fun hu=>k296 p6 hu
   let p8:=nn (fun hu=>k526 hu p7 a3 a5 a6)
   let p9:=fun hu=>k305 hu p8
   let p10:=fun hu=>k208 a0 hu
   let p11:=nn (fun hu=>k43 hu p9 p10)
   let p12:=fun hu=>k307 p11 hu
   let p13:=fun hu=>k75 hu p8
   let p14:=nn (fun hu=>k2 a5 p13 hu)
   let p15:=fun hu=>k79 p14 hu
   k45 p12 a4 p15
  have k528:c 17 = 1 → c 1 ≠ 0 → c 18 ≠ 1 → c 12 = 1 → c 0 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k201 a0 hu
   let p1:=nn (fun hu=>k429 a3 hu p0 a1)
   let p2:=fun hu=>k79 hu p1
   let p3:=nn (fun hu=>k2 a4 hu p2)
   let p4:=nn (fun hu=>k524 a0 a1 hu a3)
   let p5:=fun hu=>k304 p4 hu
   let p6:=nn (fun hu=>k526 hu p5 a2 a4 a5)
   k75 p3 p6
  have k529:c 29 ≠ 0 → c 13 ≠ 2 → c 52 ≠ 0 → c 12 = 1 → c 0 ≠ 0 → c 48 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k349 hu
   let p2:=fun hu=>k97 hu a3
   let p3:=fun hu=>k373 hu p2 a5
   let p4:=fun hu=>k362 hu p3 a5
   let p5:=fun hu=>k421 hu a0 p4
   let p6:=nn (fun hu=>k13 p1 p5 hu)
   let p7:=fun hu=>k150 p6 hu
   let p8:=nn (fun hu=>k36 a0 hu p7)
   let p9:=fun hu=>k106 hu p8
   let p10:=fun hu=>k525 hu p9 a1 a2
   let p11:=fun hu=>k434 a6 p3 hu
   let p12:=nn (fun hu=>k70 p10 hu p11)
   let p13:=fun hu=>k334 hu p12
   let p14:=fun hu=>k174 hu p12
   let p15:=nn (fun hu=>k18 hu p14 a1)
   let p16:=fun hu=>k86 hu p15
   let p17:=fun hu=>k84 hu a3
   let p18:=nn (fun hu=>k4 p16 p17 hu)
   let p19:=fun hu=>k93 p18 hu
   let p20:=nn (fun hu=>k55 hu p13 p19)
   let p21:=fun hu=>k209 hu p20
   let p22:=fun hu=>k216 hu p8
   let p23:=fun hu=>k528 hu p16 p22 a3 a4 a6
   let p24:=nn (fun hu=>k22 p21 p23 hu)
   let p25:=fun hu=>k345 hu p12
   let p26:=fun hu=>k165 a3 hu
   let p27:=nn (fun hu=>k527 p24 hu p25 p22 p26 a4 a6)
   let p28:=fun hu=>k16 hu p27
   let p29:=fun hu=>k104 hu p27
   let p30:=nn (fun hu=>k361 p8 hu p28 p29)
   let p31:=fun hu=>k221 p30 hu
   let p32:=nn (fun hu=>k60 p31 hu a6)
   let p33:=fun hu=>k129 hu p32
   let p34:=fun hu=>k378 p24 hu a5 p26 a0 p29
   let p35:=nn (fun hu=>k21 hu p34 p4)
   let p36:=fun hu=>k195 p35 hu
   let p37:=nn (fun hu=>k29 p36 p3 hu)
   let p38:=fun hu=>k128 hu p37
   k10 p0 p33 p38
  have k530:c 18 ≠ 1 → c 17 ≠ 0 → c 51 ≠ 1 → c 1 ≠ 0 → c 11 ≠ 2 → c 12 = 1 → c 0 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k528 hu a3 a0 a5 a6 a7
   let p1:=fun hu=>k165 a5 hu
   let p2:=fun hu=>k527 hu a4 a2 a0 p1 a6 a7
   k22 a1 p0 p2
  have k531:c 17 ≠ 0 → c 51 ≠ 1 → c 46 ≠ 2 → c 1 ≠ 0 → c 11 ≠ 2 → c 12 = 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k530 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k153 hu p0
   let p2:=nn (fun hu=>k14 hu p1 a4)
   let p3:=fun hu=>k158 p2 hu
   let p4:=nn (fun hu=>k66 p3 a1 hu)
   let p5:=fun hu=>k214 hu p4
   let p6:=nn (fun hu=>k22 a0 hu p5)
   let p7:=nn (fun hu=>k524 p6 a3 hu a5)
   let p8:=fun hu=>k304 p7 hu
   let p9:=fun hu=>k219 p0 hu
   let p10:=fun hu=>k155 p2 hu
   let p11:=fun hu=>k204 p6 hu
   let p12:=nn (fun hu=>k38 p10 p11 hu)
   let p13:=fun hu=>k298 p12 hu
   k44 p8 p9 p13
  have k532:c 48 ≠ 2 → c 2 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k522 hu
   let p2:=fun hu=>k381 hu a1 p1
   let p3:=nn (fun hu=>k63 p2 hu a0)
   let p4:=fun hu=>k294 hu p3
   let p5:=fun hu=>k424 hu p4 a0
   let p6:=nn (fun hu=>k12 hu p0 p5)
   let p7:=fun hu=>k145 p6 hu
   let p8:=fun hu=>k143 p6 hu
   let p9:=nn (fun hu=>k37 p8 p4 hu)
   let p10:=fun hu=>k169 hu p9
   let p11:=nn (fun hu=>k420 a1 hu a0 p1)
   let p12:=fun hu=>k96 p11 hu
   let p13:=fun hu=>k419 hu a0 p1
   let p14:=nn (fun hu=>k17 p12 hu p13)
   let p15:=fun hu=>k71 hu p11
   let p16:=nn (fun hu=>k529 hu p10 p7 p14 p15 a0 a2)
   let p17:=fun hu=>k291 p16 hu
   let p18:=fun hu=>k352 hu
   let p19:=nn (fun hu=>k42 p17 p18 hu)
   let p20:=fun hu=>k303 p19 hu
   let p21:=nn (fun hu=>k67 p7 hu p20)
   let p22:=fun hu=>k109 hu p21
   let p23:=fun hu=>k525 hu p22 p10 p7
   let p24:=fun hu=>k523 hu
   let p25:=nn (fun hu=>k70 p23 hu p24)
   let p26:=fun hu=>k345 hu p25
   let p27:=fun hu=>k171 hu p21
   let p28:=nn (fun hu=>k18 hu p27 p10)
   let p29:=fun hu=>k86 hu p28
   let p30:=fun hu=>k105 hu p16
   let p31:=nn (fun hu=>k7 p30 p22 hu)
   let p32:=fun hu=>k104 p31 hu
   let p33:=nn (fun hu=>k531 hu p26 a2 p29 p32 p14 p15)
   let p34:=fun hu=>k209 p33 hu
   let p35:=fun hu=>k334 hu p25
   let p36:=fun hu=>k84 hu p14
   let p37:=nn (fun hu=>k4 p29 p36 hu)
   let p38:=fun hu=>k93 p37 hu
   k55 p34 p35 p38
  have k533:c 12 = 1 → c 35 ≠ 1 → c 11 ≠ 1 → c 3 ≠ 2 → c 52 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=fun hu=>k84 hu a0
   let p2:=fun hu=>k162 a0 hu
   let p3:=nn (fun hu=>k37 hu p2 a5)
   let p4:=fun hu=>k167 hu p3
   let p5:=fun hu=>k143 hu p3
   let p6:=fun hu=>k350 hu
   let p7:=nn (fun hu=>k12 p5 p6 hu)
   let p8:=fun hu=>k146 p7 hu
   let p9:=nn (fun hu=>k67 a4 hu p8)
   let p10:=fun hu=>k171 hu p9
   let p11:=nn (fun hu=>k18 p4 p10 hu)
   let p12:=fun hu=>k87 hu p11
   let p13:=nn (fun hu=>k4 hu p1 p12)
   let p14:=fun hu=>k88 p13 hu
   let p15:=fun hu=>k109 hu p9
   let p16:=nn (fun hu=>k7 hu p15 a3)
   let p17:=fun hu=>k111 p16 hu
   let p18:=fun hu=>k523 hu
   let p19:=nn (fun hu=>k70 p17 hu p18)
   let p20:=fun hu=>k345 hu p19
   let p21:=fun hu=>k102 p16 hu
   let p22:=nn (fun hu=>k14 p21 a2 hu)
   let p23:=fun hu=>k160 p22 hu
   let p24:=nn (fun hu=>k66 hu p20 p23)
   let p25:=fun hu=>k212 hu p24
   let p26:=fun hu=>k91 p13 hu
   let p27:=fun hu=>k334 hu p19
   let p28:=nn (fun hu=>k55 p26 p27 hu)
   let p29:=fun hu=>k211 hu p28
   let p30:=nn (fun hu=>k22 p25 hu p29)
   let p31:=fun hu=>k201 p30 hu
   let p32:=nn (fun hu=>k32 p14 p31 hu)
   let p33:=fun hu=>k266 p32 hu
   let p34:=nn (fun hu=>k45 hu p0 p33)
   let p35:=fun hu=>k307 hu p34
   let p36:=fun hu=>k207 p30 hu
   let p37:=nn (fun hu=>k388 p30 a2 hu p23)
   let p38:=fun hu=>k296 p37 hu
   let p39:=nn (fun hu=>k44 p38 a1 hu)
   let p40:=fun hu=>k306 hu p39
   k43 p35 p36 p40
  have k534:c 11 = 2 → c 51 ≠ 1 → c 42 ≠ 0 → c 17 ≠ 0 → c 36 ≠ 2 → c 35 ≠ 1 → c 11 ≠ 1 → c 18 ≠ 2 → c 0 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k160 a0 hu
   let p1:=nn (fun hu=>k66 hu a1 p0)
   let p2:=fun hu=>k344 p1 hu
   let p3:=fun hu=>k523 hu
   let p4:=nn (fun hu=>k70 p2 hu p3)
   let p5:=fun hu=>k334 hu p4
   let p6:=nn (fun hu=>k55 a2 p5 hu)
   let p7:=fun hu=>k211 hu p6
   let p8:=nn (fun hu=>k22 a3 hu p7)
   let p9:=fun hu=>k204 p8 hu
   let p10:=fun hu=>k15 hu a0
   let p11:=fun hu=>k384 hu a7 a9 p9 p10
   let p12:=nn (fun hu=>k2 a8 hu p11)
   let p13:=fun hu=>k78 p12 hu
   let p14:=nn (fun hu=>k45 hu p13 a4)
   let p15:=fun hu=>k307 hu p14
   let p16:=fun hu=>k207 p8 hu
   let p17:=nn (fun hu=>k388 p8 a6 hu p0)
   let p18:=fun hu=>k296 p17 hu
   let p19:=nn (fun hu=>k44 p18 a5 hu)
   let p20:=fun hu=>k306 hu p19
   k43 p15 p16 p20
  have k535:c 52 = 2 → c 1 = 0 → c 12 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k146 hu a0
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k172 hu a0
   let p4:=nn (fun hu=>k366 a1 a2 hu p3)
   k143 p2 p4
  have k536:c 1 = 0 → c 17 ≠ 0 → c 36 ≠ 2 → c 12 ≠ 1 → c 35 ≠ 1 → c 11 ≠ 1 → c 18 ≠ 2 → c 3 ≠ 2 → c 0 ≠ 0 → c 52 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k535 hu a0 a3
   let p1:=nn (fun hu=>k67 a9 hu p0)
   let p2:=fun hu=>k109 hu p1
   let p3:=nn (fun hu=>k7 hu p2 a7)
   let p4:=fun hu=>k102 p3 hu
   let p5:=nn (fun hu=>k14 p4 a5 hu)
   let p6:=fun hu=>k111 p3 hu
   let p7:=fun hu=>k523 hu
   let p8:=nn (fun hu=>k70 p6 hu p7)
   let p9:=fun hu=>k345 hu p8
   let p10:=fun hu=>k91 a0 hu
   k534 p5 p9 p10 a1 a2 a4 a5 a6 a8 a10
  have k537:c 3 = 0 → c 1 ≠ 0 → c 17 ≠ 0 → c 12 ≠ 1 → c 35 ≠ 1 → c 11 ≠ 1 → c 18 ≠ 2 → c 46 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k386 hu a7 a8
   let p1:=fun hu=>k102 a0 hu
   let p2:=nn (fun hu=>k14 p1 a5 hu)
   let p3:=fun hu=>k111 a0 hu
   let p4:=fun hu=>k523 hu
   let p5:=nn (fun hu=>k70 p3 hu p4)
   let p6:=fun hu=>k345 hu p5
   let p7:=fun hu=>k358 hu p0 a3 a8
   let p8:=nn (fun hu=>k534 p2 p6 hu a2 p7 a4 a5 a6 p0 a7)
   let p9:=fun hu=>k56 p8 hu
   let p10:=nn (fun hu=>k417 p0 hu a3 a6 a7 a1 p1 a8 a4 p9)
   let p11:=fun hu=>k307 hu p10
   let p12:=nn (fun hu=>k356 p10 hu a1 a3)
   let p13:=nn (fun hu=>k359 p12 a1 hu p9)
   let p14:=fun hu=>k207 p13 hu
   let p15:=nn (fun hu=>k43 p11 p14 hu)
   let p16:=fun hu=>k160 p2 hu
   let p17:=nn (fun hu=>k388 p13 a5 hu p16)
   let p18:=fun hu=>k296 p17 hu
   let p19:=nn (fun hu=>k44 p18 a4 hu)
   k306 p15 p19
  have k538:c 3 = 1 → c 48 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k352 hu
   let p2:=fun hu=>k522 hu
   let p3:=nn (fun hu=>k430 a1 hu p2)
   let p4:=fun hu=>k199 p3 hu
   let p5:=nn (fun hu=>k42 hu p1 p4)
   let p6:=fun hu=>k302 p5 hu
   let p7:=fun hu=>k109 a0 hu
   let p8:=nn (fun hu=>k67 p6 p7 hu)
   let p9:=fun hu=>k146 hu p8
   let p10:=nn (fun hu=>k12 hu p0 p9)
   let p11:=fun hu=>k143 p10 hu
   let p12:=fun hu=>k112 a0 hu
   let p13:=fun hu=>k523 hu
   let p14:=nn (fun hu=>k70 hu p12 p13)
   let p15:=fun hu=>k173 hu p14
   let p16:=fun hu=>k172 hu p8
   let p17:=nn (fun hu=>k18 p15 hu p16)
   let p18:=fun hu=>k168 p17 hu
   let p19:=fun hu=>k295 hu a1
   k37 p11 p18 p19
  have k539:c 2 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k532 hu a0 a1)
   let p1:=fun hu=>k538 hu p0
   let p2:=fun hu=>k352 hu
   let p3:=fun hu=>k522 hu
   let p4:=nn (fun hu=>k430 p0 hu p3)
   let p5:=fun hu=>k199 p4 hu
   let p6:=nn (fun hu=>k42 hu p2 p5)
   let p7:=fun hu=>k291 hu p6
   let p8:=fun hu=>k349 hu
   let p9:=fun hu=>k148 hu p4
   let p10:=nn (fun hu=>k13 p8 hu p9)
   let p11:=fun hu=>k149 p10 hu
   let p12:=nn (fun hu=>k36 p7 p11 hu)
   let p13:=fun hu=>k107 hu p12
   let p14:=nn (fun hu=>k7 hu p1 p13)
   let p15:=fun hu=>k111 p14 hu
   let p16:=fun hu=>k523 hu
   let p17:=nn (fun hu=>k70 p15 hu p16)
   let p18:=fun hu=>k345 hu p17
   let p19:=fun hu=>k102 p14 hu
   let p20:=fun hu=>k151 p10 hu
   let p21:=nn (fun hu=>k60 hu p20 a1)
   let p22:=fun hu=>k221 hu p21
   let p23:=fun hu=>k217 hu p12
   let p24:=nn (fun hu=>k24 p22 hu p23)
   let p25:=fun hu=>k153 hu p24
   let p26:=nn (fun hu=>k14 p19 p25 hu)
   let p27:=fun hu=>k160 p26 hu
   let p28:=nn (fun hu=>k66 hu p18 p27)
   let p29:=fun hu=>k212 hu p28
   let p30:=fun hu=>k386 hu p20 a0
   let p31:=fun hu=>k219 p24 hu
   let p32:=fun hu=>k302 p6 hu
   let p33:=fun hu=>k295 hu p0
   let p34:=fun hu=>k533 hu p31 p25 p13 p32 p33
   let p35:=fun hu=>k358 hu p30 p34 a0
   let p36:=fun hu=>k536 hu p29 p35 p34 p31 p25 p23 p13 p30 p32 p20
   k537 p14 p36 p29 p34 p31 p25 p23 p20 a0
  have k540:c 12 = 0 → c 17 ≠ 2 → c 34 ≠ 0 → c 42 ≠ 1 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k83 hu a0
   let p1:=fun hu=>k164 a0 hu
   let p2:=nn (fun hu=>k45 p1 a4 hu)
   let p3:=fun hu=>k309 hu p2
   let p4:=nn (fun hu=>k43 a2 hu p3)
   let p5:=fun hu=>k207 hu p4
   let p6:=nn (fun hu=>k22 hu p5 a1)
   let p7:=fun hu=>k200 p6 hu
   let p8:=fun hu=>k266 hu p2
   let p9:=nn (fun hu=>k32 p7 hu p8)
   let p10:=fun hu=>k89 hu p9
   let p11:=fun hu=>k209 p6 hu
   let p12:=nn (fun hu=>k55 p11 a3 hu)
   let p13:=fun hu=>k93 hu p12
   k4 p0 p10 p13
  have k541:c 30 ≠ 1 → c 30 ≠ 2 → c 48 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k37 hu a0 a1)
   let p1:=fun hu=>k143 hu p0
   let p2:=fun hu=>k350 hu
   let p3:=fun hu=>k424 hu a0 a2
   k12 p1 p2 p3
  have k542:c 55 = 1 → c 12 = 0 → c 3 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k112 hu a0
   let p1:=nn (fun hu=>k7 hu p0 a2)
   let p2:=fun hu=>k105 p1 hu
   let p3:=fun hu=>k349 hu
   let p4:=fun hu=>k522 hu
   let p5:=nn (fun hu=>k539 hu a3)
   let p6:=fun hu=>k101 p5 hu
   let p7:=fun hu=>k362 hu p4 p6
   let p8:=fun hu=>k421 hu p2 p7
   let p9:=nn (fun hu=>k13 p3 p8 hu)
   let p10:=fun hu=>k150 p9 hu
   let p11:=nn (fun hu=>k36 p2 hu p10)
   let p12:=nn (fun hu=>k431 p5 a3 hu)
   let p13:=fun hu=>k3 hu p12
   let p14:=fun hu=>k75 p12 hu
   let p15:=fun hu=>k427 hu p13 a3 p14
   let p16:=nn (fun hu=>k361 p11 p15 hu a2)
   let p17:=fun hu=>k16 p16 hu
   let p18:=fun hu=>k345 hu a0
   let p19:=fun hu=>k216 hu p11
   let p20:=fun hu=>k78 p12 hu
   let p21:=fun hu=>k527 hu p17 p18 p19 p20 p13 a3
   let p22:=nn (fun hu=>k526 p14 hu p19 p13 a3)
   let p23:=fun hu=>k304 hu p22
   let p24:=fun hu=>k334 hu a0
   k540 a1 p21 p23 p24 p20
  have k543:c 30 = 1 → c 3 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k162 hu a0
   let p1:=nn (fun hu=>k539 hu a2)
   let p2:=fun hu=>k98 p1 hu
   let p3:=nn (fun hu=>k17 hu p0 p2)
   let p4:=fun hu=>k542 hu p3 a1 a2
   let p5:=fun hu=>k523 hu
   let p6:=nn (fun hu=>k70 hu p4 p5)
   let p7:=fun hu=>k111 hu p6
   let p8:=nn (fun hu=>k7 p7 hu a1)
   let p9:=fun hu=>k103 p8 hu
   let p10:=fun hu=>k344 hu p6
   let p11:=fun hu=>k83 hu p3
   let p12:=fun hu=>k173 hu p6
   let p13:=fun hu=>k168 hu a0
   let p14:=nn (fun hu=>k18 p12 p13 hu)
   let p15:=fun hu=>k87 hu p14
   let p16:=nn (fun hu=>k4 p11 hu p15)
   let p17:=fun hu=>k89 p16 hu
   let p18:=fun hu=>k164 p3 hu
   let p19:=nn (fun hu=>k431 p1 a2 hu)
   let p20:=fun hu=>k78 p19 hu
   let p21:=nn (fun hu=>k45 p18 p20 hu)
   let p22:=fun hu=>k266 hu p21
   let p23:=nn (fun hu=>k32 hu p17 p22)
   let p24:=fun hu=>k200 hu p23
   let p25:=fun hu=>k333 hu p6
   let p26:=fun hu=>k92 p16 hu
   let p27:=nn (fun hu=>k55 p25 p26 hu)
   let p28:=fun hu=>k211 hu p27
   let p29:=nn (fun hu=>k22 p24 hu p28)
   let p30:=fun hu=>k213 p29 hu
   let p31:=nn (fun hu=>k66 p10 p30 hu)
   let p32:=fun hu=>k160 hu p31
   let p33:=nn (fun hu=>k14 hu p9 p32)
   let p34:=fun hu=>k204 p29 hu
   let p35:=nn (fun hu=>k540 p3 p28 hu p26 p20)
   let p36:=fun hu=>k304 p35 hu
   let p37:=fun hu=>k75 p19 hu
   let p38:=nn (fun hu=>k44 p36 p37 hu)
   let p39:=fun hu=>k298 hu p38
   let p40:=nn (fun hu=>k38 hu p34 p39)
   k155 p33 p40
  have k544:c 12 ≠ 1 → c 3 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k539 hu a2)
   let p1:=fun hu=>k98 p0 hu
   let p2:=nn (fun hu=>k17 hu a0 p1)
   let p3:=fun hu=>k164 p2 hu
   let p4:=nn (fun hu=>k431 p0 a2 hu)
   let p5:=fun hu=>k78 p4 hu
   let p6:=nn (fun hu=>k45 p3 p5 hu)
   let p7:=fun hu=>k101 p0 hu
   let p8:=fun hu=>k542 hu p2 a1 a2
   let p9:=fun hu=>k523 hu
   let p10:=nn (fun hu=>k70 hu p8 p9)
   let p11:=fun hu=>k543 hu a1 a2
   let p12:=nn (fun hu=>k541 p11 hu p7)
   let p13:=fun hu=>k169 hu p12
   let p14:=fun hu=>k350 hu
   let p15:=fun hu=>k424 hu p11 p7
   let p16:=nn (fun hu=>k12 hu p14 p15)
   let p17:=fun hu=>k145 p16 hu
   let p18:=nn (fun hu=>k525 p10 hu p13 p17)
   let p19:=fun hu=>k103 p18 hu
   let p20:=fun hu=>k365 p6 a0 p7 p19 hu a1
   let p21:=fun hu=>k352 hu
   let p22:=nn (fun hu=>k42 p20 p21 hu)
   let p23:=fun hu=>k109 p18 hu
   let p24:=nn (fun hu=>k67 p17 p23 hu)
   k303 p22 p24
  have k545:c 3 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k543 hu a0 a1
   let p2:=nn (fun hu=>k539 hu a1)
   let p3:=fun hu=>k101 p2 hu
   let p4:=fun hu=>k424 hu p1 p3
   let p5:=nn (fun hu=>k12 hu p0 p4)
   let p6:=fun hu=>k145 p5 hu
   let p7:=nn (fun hu=>k541 p1 hu p3)
   let p8:=fun hu=>k169 hu p7
   let p9:=nn (fun hu=>k544 hu a0 a1)
   let p10:=nn (fun hu=>k431 p2 a1 hu)
   let p11:=fun hu=>k3 hu p10
   let p12:=nn (fun hu=>k529 hu p8 p6 p9 p11 p3 a1)
   let p13:=fun hu=>k105 hu p12
   let p14:=nn (fun hu=>k7 p13 hu a0)
   let p15:=fun hu=>k109 p14 hu
   let p16:=fun hu=>k291 p12 hu
   let p17:=fun hu=>k352 hu
   let p18:=nn (fun hu=>k42 p16 p17 hu)
   let p19:=fun hu=>k303 p18 hu
   k67 p6 p15 p19
  have k546:c 12 = 1 → c 46 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k545 hu a1)
   let p1:=fun hu=>k8 hu p0
   let p2:=fun hu=>k162 a0 hu
   let p3:=nn (fun hu=>k539 hu a1)
   let p4:=fun hu=>k101 p3 hu
   let p5:=nn (fun hu=>k541 p2 hu p4)
   let p6:=fun hu=>k169 hu p5
   let p7:=fun hu=>k350 hu
   let p8:=fun hu=>k424 hu p2 p4
   let p9:=nn (fun hu=>k12 hu p7 p8)
   let p10:=fun hu=>k145 p9 hu
   let p11:=fun hu=>k525 hu p1 p6 p10
   let p12:=fun hu=>k523 hu
   let p13:=nn (fun hu=>k70 p11 hu p12)
   let p14:=fun hu=>k345 hu p13
   let p15:=fun hu=>k110 p0 hu
   let p16:=nn (fun hu=>k67 p10 hu p15)
   let p17:=fun hu=>k171 hu p16
   let p18:=nn (fun hu=>k18 hu p17 p6)
   let p19:=fun hu=>k86 hu p18
   let p20:=fun hu=>k104 p0 hu
   let p21:=nn (fun hu=>k431 p3 a1 hu)
   let p22:=fun hu=>k3 hu p21
   let p23:=nn (fun hu=>k531 hu p14 a1 p19 p20 a0 p22)
   let p24:=fun hu=>k209 p23 hu
   let p25:=fun hu=>k334 hu p13
   let p26:=fun hu=>k84 hu a0
   let p27:=nn (fun hu=>k4 p19 p26 hu)
   let p28:=fun hu=>k93 p27 hu
   k55 p24 p25 p28
  have k547:c 17 = 0 → c 42 ≠ 1 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k546 hu a2
   let p1:=nn (fun hu=>k539 hu a2)
   let p2:=fun hu=>k98 p1 hu
   let p3:=nn (fun hu=>k17 hu p0 p2)
   let p4:=fun hu=>k23 a0 hu
   let p5:=fun hu=>k206 a0 hu
   let p6:=nn (fun hu=>k431 p1 a2 hu)
   let p7:=fun hu=>k78 p6 hu
   k540 p3 p4 p5 a1 p7
  have k548:c 17 = 2 → c 51 ≠ 1 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k545 hu a2)
   let p1:=fun hu=>k104 p0 hu
   let p2:=fun hu=>k214 a0 hu
   let p3:=nn (fun hu=>k66 hu a1 p2)
   let p4:=fun hu=>k158 hu p3
   let p5:=nn (fun hu=>k14 p4 hu p1)
   let p6:=fun hu=>k153 p5 hu
   let p7:=nn (fun hu=>k539 hu a2)
   let p8:=nn (fun hu=>k431 p7 a2 hu)
   let p9:=fun hu=>k78 p8 hu
   let p10:=fun hu=>k3 hu p8
   k527 a0 p1 a1 p6 p9 p10 a2
  have k549:c 55 = 1 → c 46 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k539 hu a1)
   let p1:=nn (fun hu=>k431 p0 a1 hu)
   let p2:=fun hu=>k75 p1 hu
   let p3:=fun hu=>k546 hu a1
   let p4:=fun hu=>k98 p0 hu
   let p5:=nn (fun hu=>k17 hu p3 p4)
   let p6:=fun hu=>k345 hu a0
   let p7:=fun hu=>k548 hu p6 a1
   let p8:=fun hu=>k334 hu a0
   let p9:=fun hu=>k78 p1 hu
   let p10:=nn (fun hu=>k540 p5 p7 hu p8 p9)
   let p11:=fun hu=>k304 p10 hu
   let p12:=fun hu=>k3 hu p1
   let p13:=nn (fun hu=>k526 p2 p11 hu p12 a1)
   let p14:=fun hu=>k153 hu p13
   let p15:=nn (fun hu=>k545 hu a1)
   let p16:=fun hu=>k104 p15 hu
   let p17:=nn (fun hu=>k14 hu p14 p16)
   let p18:=fun hu=>k547 hu p8 a1
   let p19:=nn (fun hu=>k22 p18 hu p7)
   let p20:=fun hu=>k204 p19 hu
   let p21:=nn (fun hu=>k44 p11 p2 hu)
   let p22:=fun hu=>k298 hu p21
   let p23:=nn (fun hu=>k38 hu p20 p22)
   k155 p17 p23
  have k550:c 13 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k549 hu a1
   let p1:=fun hu=>k523 hu
   let p2:=nn (fun hu=>k70 hu p0 p1)
   let p3:=nn (fun hu=>k545 hu a1)
   let p4:=fun hu=>k8 hu p3
   let p5:=nn (fun hu=>k525 p2 p4 a0 hu)
   let p6:=fun hu=>k145 hu p5
   let p7:=fun hu=>k350 hu
   let p8:=fun hu=>k173 hu p2
   let p9:=nn (fun hu=>k18 p8 hu a0)
   let p10:=fun hu=>k168 p9 hu
   let p11:=nn (fun hu=>k539 hu a1)
   let p12:=fun hu=>k101 p11 hu
   let p13:=fun hu=>k424 hu p10 p12
   k12 p6 p7 p13
  have k551:c 46 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k539 hu a0)
   let p1:=nn (fun hu=>k431 p0 a0 hu)
   let p2:=fun hu=>k75 p1 hu
   let p3:=fun hu=>k546 hu a0
   let p4:=fun hu=>k98 p0 hu
   let p5:=nn (fun hu=>k17 hu p3 p4)
   let p6:=fun hu=>k549 hu a0
   let p7:=fun hu=>k523 hu
   let p8:=nn (fun hu=>k70 hu p6 p7)
   let p9:=fun hu=>k333 hu p8
   let p10:=fun hu=>k83 hu p5
   let p11:=nn (fun hu=>k550 hu a0)
   let p12:=fun hu=>k87 hu p11
   let p13:=nn (fun hu=>k4 p10 hu p12)
   let p14:=fun hu=>k92 p13 hu
   let p15:=nn (fun hu=>k55 p9 p14 hu)
   let p16:=fun hu=>k211 hu p15
   let p17:=fun hu=>k78 p1 hu
   let p18:=nn (fun hu=>k540 p5 p16 hu p14 p17)
   let p19:=fun hu=>k304 p18 hu
   let p20:=fun hu=>k3 hu p1
   let p21:=nn (fun hu=>k526 p2 p19 hu p20 a0)
   let p22:=fun hu=>k153 hu p21
   let p23:=nn (fun hu=>k545 hu a0)
   let p24:=fun hu=>k104 p23 hu
   let p25:=nn (fun hu=>k14 hu p22 p24)
   let p26:=fun hu=>k547 hu p14 a0
   let p27:=nn (fun hu=>k22 p26 hu p16)
   let p28:=fun hu=>k204 p27 hu
   let p29:=nn (fun hu=>k44 p19 p2 hu)
   let p30:=fun hu=>k298 hu p29
   let p31:=nn (fun hu=>k38 hu p28 p30)
   k155 p25 p31
  have k552:c 46 = 1 → False :=fun a0=>
   let p0:=fun hu=>k61 a0 hu
   let p1:=fun hu=>k81 hu a0
   let p2:=fun hu=>k431 hu p0 p1
   k539 p2 p0
  have k553:c 0 = 2 → False :=fun a0=>
   let p0:=fun hu=>k73 a0 hu
   let p1:=fun hu=>k82 a0 hu
   k539 p0 p1
  have k554:c 5 = 2 → False :=fun a0=>
   let p0:=fun hu=>k95 hu a0
   let p1:=fun hu=>k130 a0 hu
   k539 p0 p1
  have k555:c 10 = 2 → False :=fun a0=>
   let p0:=fun hu=>k152 a0 hu
   k551 p0
  have k556:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k222 a0 hu
   k551 p0
  have k557:c 5 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k554 hu
   k10 p0 a0 p1
  have k558:c 10 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k349 hu
   let p1:=fun hu=>k555 hu
   k13 p0 a0 p1
  have k559:c 2 = 1 → False :=fun a0=>
   let p0:=fun hu=>k94 a0 hu
   k557 p0
  have k560:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k147 hu a0
   k558 p0
  have k561:c 29 = 1 → False :=fun a0=>
   let p0:=fun hu=>k149 hu a0
   k558 p0
  have k562:c 34 = 0 → c 17 ≠ 2 → c 3 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k561 hu
   let p1:=fun hu=>k107 a2 hu
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k215 hu p2
   let p4:=fun hu=>k556 hu
   let p5:=nn (fun hu=>k24 p3 hu p4)
   let p6:=fun hu=>k153 hu p5
   let p7:=fun hu=>k104 a2 hu
   let p8:=nn (fun hu=>k14 hu p6 p7)
   let p9:=fun hu=>k155 p8 hu
   let p10:=fun hu=>k206 hu a0
   let p11:=nn (fun hu=>k22 p10 hu a1)
   let p12:=fun hu=>k204 p11 hu
   let p13:=fun hu=>k304 a0 hu
   let p14:=fun hu=>k219 p5 hu
   let p15:=nn (fun hu=>k44 p13 p14 hu)
   let p16:=fun hu=>k298 hu p15
   k38 p9 p12 p16
  have k563:c 13 = 2 → c 3 = 2 → c 42 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k169 a0 hu
   let p1:=fun hu=>k561 hu
   let p2:=fun hu=>k107 a1 hu
   let p3:=nn (fun hu=>k36 hu p1 p2)
   let p4:=fun hu=>k291 p3 hu
   let p5:=fun hu=>k352 hu
   let p6:=nn (fun hu=>k42 p4 p5 hu)
   let p7:=fun hu=>k199 hu p6
   let p8:=fun hu=>k522 hu
   let p9:=fun hu=>k430 hu p7 p8
   let p10:=nn (fun hu=>k541 hu p0 p9)
   let p11:=fun hu=>k162 hu p10
   let p12:=fun hu=>k419 hu p9 p8
   let p13:=nn (fun hu=>k17 hu p11 p12)
   let p14:=fun hu=>k83 hu p13
   let p15:=fun hu=>k87 hu a0
   let p16:=nn (fun hu=>k4 p14 hu p15)
   let p17:=fun hu=>k92 p16 hu
   let p18:=nn (fun hu=>k55 a2 p17 hu)
   let p19:=fun hu=>k211 hu p18
   let p20:=fun hu=>k562 hu p19 a1
   let p21:=nn (fun hu=>k540 p13 p19 p20 p17 hu)
   let p22:=fun hu=>k78 hu p21
   let p23:=fun hu=>k553 hu
   let p24:=nn (fun hu=>k2 hu p22 p23)
   let p25:=fun hu=>k74 p24 hu
   let p26:=fun hu=>k215 hu p3
   let p27:=fun hu=>k556 hu
   let p28:=nn (fun hu=>k24 p26 hu p27)
   let p29:=fun hu=>k219 p28 hu
   let p30:=fun hu=>k308 hu p21
   let p31:=nn (fun hu=>k43 p20 p30 hu)
   let p32:=fun hu=>k306 p31 hu
   k44 p25 p29 p32
  have k564:c 3 ≠ 1 → c 55 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k111 hu a1
   let p1:=nn (fun hu=>k7 p0 a0 hu)
   let p2:=fun hu=>k333 hu a1
   let p3:=fun hu=>k563 hu p1 p2
   let p4:=nn (fun hu=>k525 a1 a0 p3 hu)
   let p5:=fun hu=>k145 hu p4
   let p6:=fun hu=>k350 hu
   let p7:=nn (fun hu=>k12 p5 p6 hu)
   let p8:=fun hu=>k173 hu a1
   let p9:=nn (fun hu=>k18 p8 hu p3)
   let p10:=fun hu=>k168 p9 hu
   let p11:=fun hu=>k561 hu
   let p12:=fun hu=>k107 p1 hu
   let p13:=nn (fun hu=>k36 hu p11 p12)
   let p14:=fun hu=>k291 p13 hu
   let p15:=fun hu=>k352 hu
   let p16:=nn (fun hu=>k42 p14 p15 hu)
   let p17:=fun hu=>k199 hu p16
   let p18:=fun hu=>k522 hu
   let p19:=fun hu=>k430 hu p17 p18
   let p20:=nn (fun hu=>k541 p10 hu p19)
   k144 p7 p20
  have k565:c 36 = 1 → c 55 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k308 hu a0
   let p1:=fun hu=>k78 hu a0
   let p2:=fun hu=>k553 hu
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k74 p3 hu
   let p5:=nn (fun hu=>k558 hu)
   let p6:=fun hu=>k522 hu
   let p7:=nn (fun hu=>k564 hu a1)
   let p8:=fun hu=>k538 p7 hu
   let p9:=fun hu=>k362 hu p6 p8
   let p10:=nn (fun hu=>k421 p5 hu p9)
   let p11:=fun hu=>k215 hu p10
   let p12:=fun hu=>k556 hu
   let p13:=nn (fun hu=>k24 p11 hu p12)
   let p14:=fun hu=>k219 p13 hu
   let p15:=nn (fun hu=>k44 p4 p14 hu)
   let p16:=fun hu=>k306 hu p15
   let p17:=nn (fun hu=>k43 hu p0 p16)
   let p18:=fun hu=>k206 hu p17
   let p19:=fun hu=>k333 hu a1
   let p20:=fun hu=>k165 hu a0
   let p21:=fun hu=>k552 hu
   let p22:=nn (fun hu=>k386 p3 p21 hu)
   let p23:=fun hu=>k98 p22 hu
   let p24:=nn (fun hu=>k17 hu p20 p23)
   let p25:=fun hu=>k83 hu p24
   let p26:=fun hu=>k173 hu a1
   let p27:=fun hu=>k109 p7 hu
   let p28:=fun hu=>k560 hu
   let p29:=nn (fun hu=>k21 hu p28 p9)
   let p30:=fun hu=>k198 p29 hu
   let p31:=fun hu=>k352 hu
   let p32:=nn (fun hu=>k42 p30 p31 hu)
   let p33:=fun hu=>k303 p32 hu
   let p34:=nn (fun hu=>k67 hu p27 p33)
   let p35:=fun hu=>k145 hu p34
   let p36:=fun hu=>k350 hu
   let p37:=nn (fun hu=>k12 p35 p36 hu)
   let p38:=nn (fun hu=>k424 p37 hu p8)
   let p39:=fun hu=>k168 hu p38
   let p40:=nn (fun hu=>k18 p26 p39 hu)
   let p41:=fun hu=>k87 hu p40
   let p42:=nn (fun hu=>k4 p25 hu p41)
   let p43:=fun hu=>k92 p42 hu
   let p44:=nn (fun hu=>k55 p19 p43 hu)
   let p45:=fun hu=>k211 hu p44
   let p46:=nn (fun hu=>k22 p18 hu p45)
   let p47:=fun hu=>k204 p46 hu
   let p48:=fun hu=>k298 hu p15
   let p49:=nn (fun hu=>k38 hu p47 p48)
   let p50:=fun hu=>k155 hu p49
   let p51:=fun hu=>k103 p7 hu
   let p52:=fun hu=>k344 hu a1
   let p53:=fun hu=>k213 p46 hu
   let p54:=nn (fun hu=>k66 p52 p53 hu)
   let p55:=fun hu=>k160 hu p54
   k14 p50 p51 p55
  have k566:c 55 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k564 hu a0)
   let p1:=fun hu=>k103 p0 hu
   let p2:=fun hu=>k344 hu a0
   let p3:=fun hu=>k109 p0 hu
   let p4:=fun hu=>k560 hu
   let p5:=fun hu=>k522 hu
   let p6:=fun hu=>k538 p0 hu
   let p7:=fun hu=>k362 hu p5 p6
   let p8:=nn (fun hu=>k21 hu p4 p7)
   let p9:=fun hu=>k198 p8 hu
   let p10:=fun hu=>k352 hu
   let p11:=nn (fun hu=>k42 p9 p10 hu)
   let p12:=fun hu=>k303 p11 hu
   let p13:=nn (fun hu=>k67 hu p3 p12)
   let p14:=fun hu=>k145 hu p13
   let p15:=fun hu=>k350 hu
   let p16:=nn (fun hu=>k12 p14 p15 hu)
   let p17:=nn (fun hu=>k424 p16 hu p6)
   let p18:=fun hu=>k162 hu p17
   let p19:=fun hu=>k419 hu p6 p5
   let p20:=nn (fun hu=>k17 hu p18 p19)
   let p21:=fun hu=>k83 hu p20
   let p22:=fun hu=>k173 hu a0
   let p23:=fun hu=>k168 hu p17
   let p24:=nn (fun hu=>k18 p22 p23 hu)
   let p25:=fun hu=>k87 hu p24
   let p26:=nn (fun hu=>k4 p21 hu p25)
   let p27:=fun hu=>k89 p26 hu
   let p28:=fun hu=>k164 p20 hu
   let p29:=fun hu=>k565 hu a0
   let p30:=nn (fun hu=>k45 p28 p29 hu)
   let p31:=fun hu=>k266 hu p30
   let p32:=nn (fun hu=>k32 hu p27 p31)
   let p33:=fun hu=>k200 hu p32
   let p34:=fun hu=>k333 hu a0
   let p35:=fun hu=>k92 p26 hu
   let p36:=nn (fun hu=>k55 p34 p35 hu)
   let p37:=fun hu=>k211 hu p36
   let p38:=nn (fun hu=>k22 p33 hu p37)
   let p39:=fun hu=>k213 p38 hu
   let p40:=nn (fun hu=>k66 p2 p39 hu)
   let p41:=fun hu=>k160 hu p40
   let p42:=nn (fun hu=>k14 hu p1 p41)
   let p43:=fun hu=>k204 p38 hu
   let p44:=nn (fun hu=>k540 p20 p37 hu p35 p29)
   let p45:=fun hu=>k304 p44 hu
   let p46:=nn (fun hu=>k558 hu)
   let p47:=nn (fun hu=>k421 p46 hu p7)
   let p48:=fun hu=>k215 hu p47
   let p49:=fun hu=>k556 hu
   let p50:=nn (fun hu=>k24 p48 hu p49)
   let p51:=fun hu=>k219 p50 hu
   let p52:=nn (fun hu=>k44 p45 p51 hu)
   let p53:=fun hu=>k298 hu p52
   let p54:=nn (fun hu=>k38 hu p43 p53)
   k155 p42 p54
  have k567:c 55 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k566 hu
   let p1:=fun hu=>k523 hu
   k70 p0 a0 p1
  have k568:c 3 = 1 → False :=fun a0=>
   let p0:=fun hu=>k112 a0 hu
   k567 p0
  have k569:c 13 = 1 → False :=fun a0=>
   let p0:=fun hu=>k174 a0 hu
   k567 p0
  have k570:c 42 = 1 → False :=fun a0=>
   let p0:=fun hu=>k334 a0 hu
   k567 p0
  have k571:c 51 = 1 → False :=fun a0=>
   let p0:=fun hu=>k345 a0 hu
   k567 p0
  have k572:c 17 ≠ 2 → c 36 = 2 → c 34 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k552 hu
   let p1:=nn (fun hu=>k558 hu)
   let p2:=fun hu=>k568 hu
   let p3:=fun hu=>k562 a2 a0 hu
   let p4:=nn (fun hu=>k7 hu p2 p3)
   let p5:=fun hu=>k105 p4 hu
   let p6:=nn (fun hu=>k421 p1 p5 hu)
   let p7:=fun hu=>k522 hu
   let p8:=nn (fun hu=>k362 p6 p7 hu)
   let p9:=fun hu=>k101 hu p8
   let p10:=fun hu=>k386 hu p0 p9
   let p11:=nn (fun hu=>k358 a1 p10 hu p9)
   let p12:=fun hu=>k162 p11 hu
   let p13:=fun hu=>k295 hu p8
   let p14:=nn (fun hu=>k37 hu p12 p13)
   let p15:=fun hu=>k167 hu p14
   let p16:=fun hu=>k569 hu
   let p17:=fun hu=>k206 hu a2
   let p18:=nn (fun hu=>k22 p17 hu a0)
   let p19:=fun hu=>k201 p18 hu
   let p20:=fun hu=>k266 hu a1
   let p21:=nn (fun hu=>k32 hu p19 p20)
   let p22:=fun hu=>k88 hu p21
   let p23:=fun hu=>k84 hu p11
   let p24:=nn (fun hu=>k4 p22 p23 hu)
   let p25:=fun hu=>k87 p24 hu
   k18 p15 p16 p25
  have k573:c 48 = 2 → c 0 ≠ 0 → c 1 ≠ 0 → c 36 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k101 hu a0
   let p1:=nn (fun hu=>k358 a3 a1 hu p0)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k295 hu a0
   let p4:=nn (fun hu=>k37 hu p2 p3)
   let p5:=fun hu=>k167 hu p4
   let p6:=fun hu=>k569 hu
   let p7:=fun hu=>k84 hu p1
   let p8:=nn (fun hu=>k4 a2 p7 hu)
   let p9:=fun hu=>k87 p8 hu
   k18 p5 p6 p9
  have k574:c 29 = 0 → c 11 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k215 hu a0
   let p1:=fun hu=>k556 hu
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k153 hu p2
   let p4:=fun hu=>k105 hu a0
   let p5:=fun hu=>k568 hu
   let p6:=nn (fun hu=>k7 p4 p5 hu)
   let p7:=fun hu=>k104 p6 hu
   k14 a1 p3 p7
  have k575:c 36 = 2 → c 34 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k558 hu)
   let p1:=fun hu=>k571 hu
   let p2:=nn (fun hu=>k572 hu a0 a1)
   let p3:=fun hu=>k214 p2 hu
   let p4:=nn (fun hu=>k66 hu p1 p3)
   let p5:=fun hu=>k158 hu p4
   let p6:=fun hu=>k574 hu p5
   let p7:=nn (fun hu=>k421 p0 p6 hu)
   let p8:=fun hu=>k522 hu
   let p9:=nn (fun hu=>k362 p7 p8 hu)
   let p10:=fun hu=>k570 hu
   let p11:=fun hu=>k211 p2 hu
   let p12:=nn (fun hu=>k55 hu p10 p11)
   let p13:=fun hu=>k91 hu p12
   let p14:=nn (fun hu=>k573 p9 hu p13 a0)
   let p15:=fun hu=>k552 hu
   let p16:=fun hu=>k101 hu p9
   k386 p14 p15 p16
  have k576:c 34 = 0 → c 36 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k307 a0 hu
   let p1:=fun hu=>k575 hu a0
   k45 p0 a1 p1
  have k577:c 16 = 2 → c 35 ≠ 1 → c 17 ≠ 1 → c 36 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k522 hu
   let p1:=nn (fun hu=>k362 a0 p0 hu)
   let p2:=fun hu=>k552 hu
   let p3:=fun hu=>k101 hu p1
   let p4:=fun hu=>k386 hu p2 p3
   let p5:=nn (fun hu=>k573 p1 p4 hu a3)
   let p6:=fun hu=>k91 p5 hu
   let p7:=fun hu=>k570 hu
   let p8:=nn (fun hu=>k55 p6 p7 hu)
   let p9:=fun hu=>k211 hu p8
   let p10:=nn (fun hu=>k22 hu a2 p9)
   let p11:=fun hu=>k203 p10 hu
   let p12:=nn (fun hu=>k358 a3 p4 hu p3)
   let p13:=fun hu=>k352 hu
   let p14:=fun hu=>k199 a0 hu
   let p15:=nn (fun hu=>k42 hu p13 p14)
   let p16:=fun hu=>k291 hu p15
   let p17:=fun hu=>k561 hu
   let p18:=nn (fun hu=>k36 p16 p17 hu)
   let p19:=fun hu=>k107 hu p18
   let p20:=fun hu=>k302 p15 hu
   let p21:=fun hu=>k295 hu p1
   let p22:=nn (fun hu=>k533 p12 a1 hu p19 p20 p21)
   let p23:=fun hu=>k156 p22 hu
   let p24:=nn (fun hu=>k38 p11 p23 hu)
   let p25:=fun hu=>k153 p22 hu
   let p26:=fun hu=>k556 hu
   let p27:=nn (fun hu=>k24 hu p25 p26)
   let p28:=fun hu=>k218 p27 hu
   let p29:=nn (fun hu=>k44 p28 a1 hu)
   k298 p24 p29
  have k578:c 36 = 2 → c 36 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k569 hu
   let p1:=nn (fun hu=>k558 hu)
   let p2:=fun hu=>k575 a0 hu
   let p3:=fun hu=>k309 hu a0
   let p4:=nn (fun hu=>k43 p2 hu p3)
   let p5:=fun hu=>k305 p4 hu
   let p6:=fun hu=>k207 hu p4
   let p7:=fun hu=>k577 hu p5 p6 a0
   let p8:=nn (fun hu=>k421 p1 hu p7)
   let p9:=nn (fun hu=>k574 p8 hu)
   let p10:=fun hu=>k102 hu p9
   let p11:=fun hu=>k568 hu
   let p12:=nn (fun hu=>k7 p10 p11 hu)
   let p13:=fun hu=>k158 p9 hu
   let p14:=fun hu=>k571 hu
   let p15:=nn (fun hu=>k66 p13 p14 hu)
   let p16:=fun hu=>k214 hu p15
   let p17:=nn (fun hu=>k22 hu p6 p16)
   let p18:=fun hu=>k209 p17 hu
   let p19:=fun hu=>k563 hu p12 p18
   let p20:=nn (fun hu=>k18 hu p0 p19)
   let p21:=fun hu=>k86 hu p20
   let p22:=fun hu=>k570 hu
   let p23:=fun hu=>k540 hu p16 p2 p22 a1
   let p24:=fun hu=>k166 hu a0
   let p25:=nn (fun hu=>k17 p23 hu p24)
   let p26:=fun hu=>k84 hu p25
   let p27:=nn (fun hu=>k55 p18 p22 hu)
   let p28:=fun hu=>k93 hu p27
   k4 p21 p26 p28
  have k579:c 16 ≠ 2 → c 36 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k569 hu
   let p1:=fun hu=>k578 hu a1
   let p2:=nn (fun hu=>k45 hu a1 p1)
   let p3:=fun hu=>k164 hu p2
   let p4:=fun hu=>k522 hu
   let p5:=fun hu=>k430 hu a0 p4
   let p6:=fun hu=>k419 hu p5 p4
   let p7:=nn (fun hu=>k17 p3 hu p6)
   let p8:=fun hu=>k162 p7 hu
   let p9:=nn (fun hu=>k541 p8 hu p5)
   let p10:=fun hu=>k169 hu p9
   let p11:=nn (fun hu=>k18 hu p0 p10)
   let p12:=fun hu=>k86 hu p11
   let p13:=fun hu=>k576 hu a1
   let p14:=fun hu=>k524 hu p12 p13 p7
   let p15:=nn (fun hu=>k558 hu)
   let p16:=nn (fun hu=>k421 p15 hu a0)
   let p17:=nn (fun hu=>k574 p16 hu)
   let p18:=fun hu=>k158 p17 hu
   let p19:=fun hu=>k571 hu
   let p20:=nn (fun hu=>k66 p18 p19 hu)
   let p21:=fun hu=>k214 hu p20
   let p22:=nn (fun hu=>k22 hu p14 p21)
   let p23:=fun hu=>k209 p22 hu
   let p24:=fun hu=>k570 hu
   let p25:=fun hu=>k84 hu p7
   let p26:=nn (fun hu=>k4 p12 p25 hu)
   let p27:=fun hu=>k93 p26 hu
   k55 p23 p24 p27
  have k580:c 17 = 1 → c 17 ≠ 0 → c 1 ≠ 0 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k568 hu
   let p1:=fun hu=>k352 hu
   let p2:=nn (fun hu=>k579 hu a3)
   let p3:=fun hu=>k199 p2 hu
   let p4:=nn (fun hu=>k42 hu p1 p3)
   let p5:=fun hu=>k291 hu p4
   let p6:=fun hu=>k561 hu
   let p7:=nn (fun hu=>k36 p5 p6 hu)
   let p8:=fun hu=>k107 hu p7
   let p9:=nn (fun hu=>k7 hu p0 p8)
   let p10:=fun hu=>k578 hu a3
   let p11:=fun hu=>k201 a0 hu
   let p12:=fun hu=>k429 hu p10 p11 a2
   let p13:=nn (fun hu=>k45 hu a3 p10)
   let p14:=fun hu=>k77 hu p13
   let p15:=fun hu=>k553 hu
   let p16:=nn (fun hu=>k2 p14 hu p15)
   let p17:=fun hu=>k75 p16 hu
   let p18:=fun hu=>k576 hu a3
   let p19:=fun hu=>k207 a0 hu
   let p20:=nn (fun hu=>k43 p18 p19 hu)
   let p21:=fun hu=>k306 p20 hu
   let p22:=nn (fun hu=>k44 hu p17 p21)
   let p23:=fun hu=>k218 hu p22
   let p24:=fun hu=>k556 hu
   let p25:=nn (fun hu=>k24 p23 hu p24)
   let p26:=fun hu=>k153 hu p25
   let p27:=fun hu=>k552 hu
   let p28:=fun hu=>k164 hu p13
   let p29:=nn (fun hu=>k17 p28 p12 hu)
   let p30:=fun hu=>k98 hu p29
   k537 p9 a2 a1 p12 p17 p26 p24 p27 p30
  have k581:c 12 = 1 → c 1 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=nn (fun hu=>k37 hu p0 a2)
   let p2:=fun hu=>k167 hu p1
   let p3:=fun hu=>k569 hu
   let p4:=fun hu=>k84 hu a0
   let p5:=nn (fun hu=>k4 a1 p4 hu)
   let p6:=fun hu=>k87 p5 hu
   k18 p2 p3 p6
  have k582:c 17 = 0 → c 36 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k568 hu
   let p1:=fun hu=>k352 hu
   let p2:=nn (fun hu=>k579 hu a1)
   let p3:=fun hu=>k199 p2 hu
   let p4:=nn (fun hu=>k42 hu p1 p3)
   let p5:=fun hu=>k291 hu p4
   let p6:=fun hu=>k561 hu
   let p7:=nn (fun hu=>k36 p5 p6 hu)
   let p8:=fun hu=>k107 hu p7
   let p9:=nn (fun hu=>k7 hu p0 p8)
   let p10:=fun hu=>k102 p9 hu
   let p11:=fun hu=>k212 a0 hu
   let p12:=fun hu=>k571 hu
   let p13:=nn (fun hu=>k66 p11 p12 hu)
   let p14:=fun hu=>k160 hu p13
   let p15:=nn (fun hu=>k14 p10 hu p14)
   let p16:=fun hu=>k153 p15 hu
   let p17:=fun hu=>k556 hu
   let p18:=nn (fun hu=>k24 hu p16 p17)
   let p19:=fun hu=>k218 p18 hu
   let p20:=fun hu=>k578 hu a1
   let p21:=nn (fun hu=>k45 hu a1 p20)
   let p22:=fun hu=>k77 hu p21
   let p23:=fun hu=>k553 hu
   let p24:=nn (fun hu=>k2 p22 hu p23)
   let p25:=fun hu=>k75 p24 hu
   let p26:=fun hu=>k203 a0 hu
   let p27:=fun hu=>k156 p15 hu
   let p28:=nn (fun hu=>k38 p26 p27 hu)
   let p29:=fun hu=>k298 p28 hu
   k44 p19 p25 p29
  have k583:c 1 ≠ 0 → c 36 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k551 hu)
   let p1:=nn (fun hu=>k579 hu a1)
   let p2:=fun hu=>k522 hu
   let p3:=nn (fun hu=>k362 p1 p2 hu)
   let p4:=fun hu=>k101 hu p3
   let p5:=fun hu=>k582 hu a1
   let p6:=fun hu=>k580 hu p5 a0 a1
   let p7:=nn (fun hu=>k22 p5 p6 hu)
   let p8:=fun hu=>k211 p7 hu
   let p9:=nn (fun hu=>k355 p0 a0 hu p4 p6 p8)
   let p10:=fun hu=>k295 hu p3
   k581 p9 a0 p10
  have k584:c 36 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k583 hu a0)
   let p1:=fun hu=>k582 hu a0
   let p2:=fun hu=>k578 hu a0
   let p3:=nn (fun hu=>k45 hu a0 p2)
   let p4:=fun hu=>k77 hu p3
   let p5:=fun hu=>k553 hu
   let p6:=nn (fun hu=>k2 p4 hu p5)
   let p7:=fun hu=>k75 p6 hu
   let p8:=fun hu=>k576 hu a0
   let p9:=fun hu=>k91 p0 hu
   let p10:=fun hu=>k570 hu
   let p11:=nn (fun hu=>k55 p9 p10 hu)
   let p12:=fun hu=>k211 hu p11
   let p13:=nn (fun hu=>k22 p1 hu p12)
   let p14:=fun hu=>k207 p13 hu
   let p15:=nn (fun hu=>k43 p8 p14 hu)
   let p16:=fun hu=>k306 p15 hu
   let p17:=nn (fun hu=>k44 hu p7 p16)
   let p18:=fun hu=>k218 hu p17
   let p19:=fun hu=>k556 hu
   let p20:=nn (fun hu=>k24 p18 hu p19)
   let p21:=fun hu=>k153 hu p20
   let p22:=fun hu=>k86 p0 hu
   let p23:=fun hu=>k569 hu
   let p24:=nn (fun hu=>k18 p22 p23 hu)
   let p25:=fun hu=>k563 p24 hu p9
   let p26:=fun hu=>k352 hu
   let p27:=nn (fun hu=>k579 hu a0)
   let p28:=fun hu=>k199 p27 hu
   let p29:=nn (fun hu=>k42 hu p26 p28)
   let p30:=fun hu=>k302 p29 hu
   let p31:=fun hu=>k169 p24 hu
   let p32:=fun hu=>k533 hu p7 p21 p25 p30 p31
   let p33:=fun hu=>k552 hu
   k536 p0 p1 p2 p32 p7 p21 p19 p25 p4 p30 p33
  have k585:c 0 = 1 → False :=fun a0=>
   let p0:=fun hu=>k78 a0 hu
   k584 p0
  have k586:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k308 a0 hu
   k584 p0
  have k587:c 0 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k585 hu
   let p1:=fun hu=>k553 hu
   k2 a0 p0 p1
  have k588:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k71 hu a0
   k587 p0
  have k589:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k74 hu a0
   k587 p0
  have k590:c 2 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k588 hu
   let p1:=fun hu=>k559 hu
   k5 p0 p1 a0
  have k591:c 48 = 2 → False :=fun a0=>
   let p0:=fun hu=>k101 hu a0
   k590 p0
  have k592:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k522 hu
   let p1:=fun hu=>k591 hu
   k362 a0 p0 p1
  have k593:c 29 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k558 hu)
   let p1:=fun hu=>k592 hu
   k421 p0 a0 p1
  have k594:c 18 = 0 → False :=fun a0=>
   let p0:=fun hu=>k215 a0 hu
   k593 p0
  have k595:c 18 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k594 hu
   let p1:=fun hu=>k556 hu
   k24 p0 a0 p1
  have k596:c 31 = 0 → False :=fun a0=>
   let p0:=fun hu=>k155 hu a0
   let p1:=fun hu=>k574 hu p0
   k593 p1
  have k597:c 51 = 0 → False :=fun a0=>
   let p0:=fun hu=>k158 hu a0
   let p1:=fun hu=>k574 hu p0
   k593 p1
  have k598:c 35 = 1 → False :=fun a0=>
   let p0:=fun hu=>k219 hu a0
   k595 p0
  have k599:c 51 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k597 hu
   let p1:=fun hu=>k571 hu
   k66 p0 p1 a0
  have k600:c 35 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k589 hu
   let p1:=fun hu=>k598 hu
   k44 p0 p1 a0
  have k601:c 17 = 2 → False :=fun a0=>
   let p0:=fun hu=>k214 a0 hu
   k599 p0
  have k602:c 31 = 2 → False :=fun a0=>
   let p0:=fun hu=>k298 a0 hu
   k600 p0
  have k603:c 34 = 2 → False :=fun a0=>
   let p0:=fun hu=>k306 a0 hu
   k600 p0
  have k604:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k206 hu a0
   let p1:=fun hu=>k601 hu
   let p2:=nn (fun hu=>k22 p0 hu p1)
   let p3:=fun hu=>k596 hu
   let p4:=fun hu=>k602 hu
   let p5:=nn (fun hu=>k38 p3 hu p4)
   k204 p2 p5
  have k605:False :=
   let p0:=fun hu=>k604 hu
   let p1:=fun hu=>k586 hu
   let p2:=fun hu=>k603 hu
   k43 p0 p1 p2
  exact k605
