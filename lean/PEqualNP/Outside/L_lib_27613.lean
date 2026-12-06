import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27613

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

end PEqualNP.Outside.L_lib_27613

open PEqualNP.Outside.L_lib_27613 in
theorem PEqualNP.Outside.L_lib_27613 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 11), (0, 13), (0, 23), (0, 49), (1, 2), (1, 14), (1, 31), (1, 36), (2, 20), (2, 38), (2, 41), (3, 11), (3, 13), (3, 15), (3, 32), (4, 26), (4, 39), (4, 42), (5, 21), (5, 46), (5, 50), (6, 10), (6, 14), (6, 25), (6, 35), (7, 12), (7, 14), (7, 31), (7, 35), (8, 9), (8, 16), (8, 22), (8, 27), (9, 28), (9, 30), (9, 48), (10, 26), (10, 29), (10, 34), (10, 39), (11, 12), (11, 31), (11, 50), (12, 23), (12, 34), (12, 42), (13, 25), (13, 50), (14, 20), (15, 17), (15, 47), (15, 50), (16, 48), (16, 50), (17, 22), (17, 27), (17, 32), (18, 21), (18, 37), (18, 44), (18, 46), (19, 25), (19, 35), (19, 38), (19, 41), (20, 33), (20, 45), (21, 24), (21, 43), (22, 28), (22, 36), (22, 50), (23, 41), (23, 44), (23, 46), (24, 48), (24, 50), (25, 28), (25, 30), (26, 29), (26, 42), (26, 45), (27, 50), (28, 38), (29, 39), (29, 42), (29, 47), (30, 43), (30, 45), (30, 47), (31, 32), (31, 33), (32, 36), (33, 37), (33, 41), (33, 44), (34, 35), (34, 41), (34, 44), (36, 38), (37, 43), (37, 45), (39, 40), (40, 42), (40, 45), (42, 48), (43, 48), (46, 49), (49, 50)] →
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
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 26) (col0 42) (col0 n)
  have h : ∀ e ∈ [(0, 11), (0, 13), (0, 23), (0, 49), (1, 2), (1, 14), (1, 31), (1, 36), (2, 20), (2, 38), (2, 41), (3, 11), (3, 13), (3, 15), (3, 32), (4, 26), (4, 39), (4, 42), (5, 21), (5, 46), (5, 50), (6, 10), (6, 14), (6, 25), (6, 35), (7, 12), (7, 14), (7, 31), (7, 35), (8, 9), (8, 16), (8, 22), (8, 27), (9, 28), (9, 30), (9, 48), (10, 26), (10, 29), (10, 34), (10, 39), (11, 12), (11, 31), (11, 50), (12, 23), (12, 34), (12, 42), (13, 25), (13, 50), (14, 20), (15, 17), (15, 47), (15, 50), (16, 48), (16, 50), (17, 22), (17, 27), (17, 32), (18, 21), (18, 37), (18, 44), (18, 46), (19, 25), (19, 35), (19, 38), (19, 41), (20, 33), (20, 45), (21, 24), (21, 43), (22, 28), (22, 36), (22, 50), (23, 41), (23, 44), (23, 46), (24, 48), (24, 50), (25, 28), (25, 30), (26, 29), (26, 42), (26, 45), (27, 50), (28, 38), (29, 39), (29, 42), (29, 47), (30, 43), (30, 45), (30, 47), (31, 32), (31, 33), (32, 36), (33, 37), (33, 41), (33, 44), (34, 35), (34, 41), (34, 44), (36, 38), (37, 43), (37, 45), (39, 40), (40, 42), (40, 45), (42, 48), (43, 48), (46, 49), (49, 50)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 26) (col0 42) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 26 = 0 := perm_left (col0 26) (col0 42)
  have cv0 : c 42 = 1 := perm_right (col0 26) (col0 42) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e81, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e83, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have k0 : c 26 ≠ 0 → False := fun h => h cu0
  have k1 : c 42 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k9 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k10 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k11 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k12 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k13 : c 9 = 0 → c 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k14 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k15 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 11 = 0 → c 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k19 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k20 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k21 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k22 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k23 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k24 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k25 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k26 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k27 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k28 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k29 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k30 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k31 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k32 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k33 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k34 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k35 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k36 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k37 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k38 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k39 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k40 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k41 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k42 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k43 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k44 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k45 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k46 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k48 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k49 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k50 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k51 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k52 : c 44 = 1 → c 44 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k54 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k55 : c 46 = 0 → c 46 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k56 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k57 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k58 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k59 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k60 : c 0 = 0 → c 11 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k61 : c 0 = 1 → c 11 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k62 : c 0 = 2 → c 11 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k63 : c 0 = 2 → c 13 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k64 : c 0 = 0 → c 23 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k65 : c 0 = 1 → c 23 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k66 : c 0 = 2 → c 23 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k67 : c 0 = 0 → c 49 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k68 : c 0 = 2 → c 49 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k69 : c 1 = 0 → c 2 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k70 : c 1 = 1 → c 2 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k71 : c 1 = 2 → c 2 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k72 : c 1 = 0 → c 14 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k73 : c 1 = 1 → c 14 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k74 : c 1 = 2 → c 14 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k75 : c 1 = 0 → c 31 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k76 : c 1 = 1 → c 31 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k77 : c 1 = 2 → c 31 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k78 : c 1 = 0 → c 36 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k79 : c 1 = 2 → c 36 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k80 : c 2 = 0 → c 20 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k81 : c 2 = 2 → c 20 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k82 : c 2 = 0 → c 38 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k83 : c 2 = 1 → c 38 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k84 : c 2 = 2 → c 38 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k85 : c 2 = 0 → c 41 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k86 : c 2 = 1 → c 41 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k87 : c 2 = 2 → c 41 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k88 : c 3 = 0 → c 11 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k89 : c 3 = 1 → c 11 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k90 : c 3 = 2 → c 11 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k91 : c 3 = 0 → c 13 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k92 : c 3 = 0 → c 15 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k93 : c 3 = 1 → c 15 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k94 : c 3 = 2 → c 15 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k95 : c 3 = 0 → c 32 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k96 : c 3 = 2 → c 32 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k97 : c 4 = 0 → c 26 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k98 : c 4 = 2 → c 39 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k99 : c 4 = 1 → c 42 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k100 : c 5 = 0 → c 21 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k101 : c 5 = 2 → c 21 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k102 : c 5 = 0 → c 46 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k103 : c 5 = 1 → c 46 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k104 : c 5 = 2 → c 46 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k105 : c 5 = 0 → c 50 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k106 : c 5 = 1 → c 50 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k107 : c 5 = 2 → c 50 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k108 : c 6 = 1 → c 10 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k109 : c 6 = 0 → c 14 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k110 : c 6 = 2 → c 14 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k111 : c 6 = 0 → c 25 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k112 : c 6 = 2 → c 25 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k113 : c 6 = 0 → c 35 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k114 : c 6 = 2 → c 35 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k115 : c 7 = 0 → c 12 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k116 : c 7 = 2 → c 12 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k117 : c 7 = 0 → c 14 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k118 : c 7 = 1 → c 14 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k119 : c 7 = 2 → c 14 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k120 : c 7 = 0 → c 31 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k121 : c 7 = 1 → c 31 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k122 : c 7 = 2 → c 31 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k123 : c 7 = 1 → c 35 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k124 : c 7 = 2 → c 35 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k125 : c 8 = 0 → c 9 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k126 : c 8 = 1 → c 9 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k127 : c 8 = 2 → c 9 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k128 : c 8 = 0 → c 16 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k129 : c 8 = 1 → c 16 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k130 : c 8 = 2 → c 16 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k131 : c 8 = 0 → c 22 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k132 : c 8 = 2 → c 22 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k133 : c 9 = 0 → c 28 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k134 : c 9 = 1 → c 28 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k135 : c 9 = 2 → c 28 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k136 : c 9 = 0 → c 30 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k137 : c 9 = 2 → c 30 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k138 : c 9 = 0 → c 48 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k139 : c 9 = 1 → c 48 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k140 : c 9 = 2 → c 48 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k141 : c 10 = 0 → c 26 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k142 : c 10 = 2 → c 29 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k143 : c 10 = 1 → c 34 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k144 : c 10 = 1 → c 39 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k145 : c 11 = 0 → c 12 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k146 : c 11 = 2 → c 12 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k147 : c 11 = 0 → c 31 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k148 : c 11 = 1 → c 31 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k149 : c 11 = 2 → c 31 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k150 : c 11 = 0 → c 50 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k151 : c 11 = 1 → c 50 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k152 : c 11 = 2 → c 50 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k153 : c 12 = 0 → c 23 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k154 : c 12 = 2 → c 23 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k155 : c 12 = 0 → c 34 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k156 : c 12 = 2 → c 34 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k157 : c 12 = 1 → c 42 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k158 : c 13 = 0 → c 25 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k159 : c 13 = 1 → c 25 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k160 : c 13 = 1 → c 50 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k161 : c 13 = 2 → c 50 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k162 : c 14 = 0 → c 20 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k163 : c 14 = 2 → c 20 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k164 : c 15 = 0 → c 17 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k165 : c 15 = 1 → c 17 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k166 : c 15 = 2 → c 17 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k167 : c 15 = 1 → c 47 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k168 : c 15 = 0 → c 50 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k169 : c 15 = 2 → c 50 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k170 : c 16 = 0 → c 48 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k171 : c 16 = 2 → c 48 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k172 : c 16 = 0 → c 50 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k173 : c 16 = 1 → c 50 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k174 : c 16 = 2 → c 50 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k175 : c 17 = 0 → c 22 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k176 : c 17 = 1 → c 22 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k177 : c 17 = 2 → c 22 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k178 : c 17 = 0 → c 32 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k179 : c 17 = 2 → c 32 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k180 : c 18 = 0 → c 21 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k181 : c 18 = 1 → c 21 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k182 : c 18 = 2 → c 21 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k183 : c 18 = 0 → c 37 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k184 : c 18 = 2 → c 37 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k185 : c 18 = 0 → c 44 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k186 : c 18 = 1 → c 44 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k187 : c 18 = 2 → c 44 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k188 : c 18 = 0 → c 46 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k189 : c 18 = 1 → c 46 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k190 : c 18 = 2 → c 46 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k191 : c 19 = 0 → c 25 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k192 : c 19 = 1 → c 25 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k193 : c 19 = 2 → c 25 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k194 : c 19 = 1 → c 35 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k195 : c 19 = 2 → c 35 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k196 : c 19 = 0 → c 38 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k197 : c 19 = 2 → c 38 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k198 : c 19 = 0 → c 41 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k199 : c 19 = 1 → c 41 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k200 : c 19 = 2 → c 41 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k201 : c 20 = 0 → c 33 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k202 : c 20 = 2 → c 33 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k203 : c 20 = 1 → c 45 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k204 : c 21 = 0 → c 24 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k205 : c 21 = 1 → c 24 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k206 : c 21 = 2 → c 24 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k207 : c 21 = 1 → c 43 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k208 : c 22 = 0 → c 28 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k209 : c 22 = 1 → c 28 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k210 : c 22 = 2 → c 28 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k211 : c 22 = 0 → c 36 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k212 : c 22 = 1 → c 36 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k213 : c 22 = 2 → c 36 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k214 : c 22 = 0 → c 50 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k215 : c 22 = 1 → c 50 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k216 : c 22 = 2 → c 50 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k217 : c 23 = 0 → c 41 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k218 : c 23 = 1 → c 41 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k219 : c 23 = 1 → c 44 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k220 : c 23 = 0 → c 46 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k221 : c 23 = 1 → c 46 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k222 : c 23 = 2 → c 46 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k223 : c 24 = 0 → c 48 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k224 : c 24 = 2 → c 48 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k225 : c 24 = 0 → c 50 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k226 : c 24 = 1 → c 50 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k227 : c 24 = 2 → c 50 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k228 : c 25 = 0 → c 28 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k229 : c 25 = 1 → c 28 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k230 : c 25 = 2 → c 28 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k231 : c 25 = 0 → c 30 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k232 : c 25 = 2 → c 30 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k233 : c 26 = 0 → c 29 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k234 : c 26 = 0 → c 45 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k235 : c 28 = 0 → c 38 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k236 : c 28 = 1 → c 38 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k237 : c 28 = 2 → c 38 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k238 : c 29 = 1 → c 42 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k239 : c 29 = 2 → c 47 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k240 : c 30 = 0 → c 43 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k241 : c 30 = 1 → c 45 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k242 : c 30 = 0 → c 47 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k243 : c 31 = 0 → c 32 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k244 : c 31 = 1 → c 32 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k245 : c 31 = 2 → c 32 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k246 : c 31 = 0 → c 33 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k247 : c 31 = 1 → c 33 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k248 : c 31 = 2 → c 33 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k249 : c 32 = 0 → c 36 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k250 : c 32 = 1 → c 36 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k251 : c 32 = 2 → c 36 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k252 : c 33 = 0 → c 37 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k253 : c 33 = 2 → c 37 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k254 : c 33 = 0 → c 41 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k255 : c 33 = 1 → c 41 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k256 : c 33 = 2 → c 41 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k257 : c 33 = 0 → c 44 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k258 : c 33 = 1 → c 44 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k259 : c 33 = 2 → c 44 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k260 : c 34 = 0 → c 35 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k261 : c 34 = 2 → c 35 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k262 : c 34 = 0 → c 41 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k263 : c 34 = 2 → c 41 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k264 : c 34 = 0 → c 44 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k265 : c 34 = 2 → c 44 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k266 : c 36 = 0 → c 38 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k267 : c 36 = 1 → c 38 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k268 : c 36 = 2 → c 38 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k269 : c 37 = 0 → c 43 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k270 : c 37 = 2 → c 43 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k271 : c 37 = 1 → c 45 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k272 : c 39 = 0 → c 40 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k273 : c 40 = 1 → c 42 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k274 : c 40 = 2 → c 45 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k275 : c 42 = 1 → c 48 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k276 : c 43 = 0 → c 48 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k277 : c 43 = 2 → c 48 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k278 : c 46 = 0 → c 49 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k279 : c 46 = 1 → c 49 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k280 : c 46 = 2 → c 49 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k281 : c 49 = 0 → c 50 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k282 : c 49 = 1 → c 50 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k283 : c 49 = 2 → c 50 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k284 : c 4 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k97 a0 p0
  have k285 : c 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k99 a0 p0
  have k286 : c 4 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k284 hu
    let p1 := fun hu => k285 hu
    k7 p0 p1 a0
  have k287 : c 39 = 2 → False := fun a0 =>
    let p0 := fun hu => k98 hu a0
    k286 p0
  have k288 : c 10 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k141 a0 p0
  have k289 : c 12 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k157 a0 p0
  have k290 : c 29 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k233 p0 a0
  have k291 : c 45 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k234 p0 a0
  have k292 : c 29 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k238 a0 p0
  have k293 : c 29 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k290 hu
    let p1 := fun hu => k292 hu
    k36 p0 p1 a0
  have k294 : c 10 = 2 → False := fun a0 =>
    let p0 := fun hu => k142 a0 hu
    k293 p0
  have k295 : c 10 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k288 hu
    let p1 := fun hu => k294 hu
    k15 p0 a0 p1
  have k296 : c 6 = 1 → False := fun a0 =>
    let p0 := fun hu => k108 a0 hu
    k295 p0
  have k297 : c 34 = 1 → False := fun a0 =>
    let p0 := fun hu => k143 hu a0
    k295 p0
  have k298 : c 39 = 1 → False := fun a0 =>
    let p0 := fun hu => k144 hu a0
    k295 p0
  have k299 : c 39 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k298 hu
    let p1 := fun hu => k287 hu
    k47 a0 p0 p1
  have k300 : c 47 = 2 → False := fun a0 =>
    let p0 := fun hu => k239 hu a0
    k293 p0
  have k301 : c 40 = 0 → False := fun a0 =>
    let p0 := fun hu => k272 hu a0
    k299 p0
  have k302 : c 40 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k273 a0 p0
  have k303 : c 40 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k301 hu
    let p1 := fun hu => k302 hu
    k48 p0 p1 a0
  have k304 : c 45 = 2 → False := fun a0 =>
    let p0 := fun hu => k274 hu a0
    k303 p0
  have k305 : c 45 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k291 hu
    let p1 := fun hu => k304 hu
    k53 p0 a0 p1
  have k306 : c 20 = 1 → False := fun a0 =>
    let p0 := fun hu => k203 a0 hu
    k305 p0
  have k307 : c 30 = 1 → False := fun a0 =>
    let p0 := fun hu => k241 a0 hu
    k305 p0
  have k308 : c 37 = 1 → False := fun a0 =>
    let p0 := fun hu => k271 a0 hu
    k305 p0
  have k309 : c 48 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k275 p0 a0
  have k310 : c 25 = 0 → c 19 ≠ 2 → c 35 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k191 hu a0
    let p1 := of_not_ne (fun hu => k27 p0 hu a1)
    let p2 := fun hu => k194 p1 hu
    let p3 := fun hu => k111 hu a0
    let p4 := fun hu => k296 hu
    let p5 := of_not_ne (fun hu => k9 p3 p4 hu)
    let p6 := fun hu => k114 p5 hu
    k42 a2 p2 p6
  have k311 : c 1 = 1 → c 14 ≠ 0 → c 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k70 a0 hu
    let p1 := of_not_ne (fun hu => k4 hu p0 a2)
    let p2 := fun hu => k80 p1 hu
    let p3 := fun hu => k306 hu
    let p4 := fun hu => k73 a0 hu
    let p5 := of_not_ne (fun hu => k21 a1 p4 hu)
    let p6 := fun hu => k163 p5 hu
    k28 p2 p3 p6
  have k312 : c 28 = 1 → c 25 ≠ 0 → c 9 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k134 hu a0
    let p1 := of_not_ne (fun hu => k12 hu p0 a2)
    let p2 := fun hu => k136 p1 hu
    let p3 := fun hu => k307 hu
    let p4 := fun hu => k229 hu a0
    let p5 := of_not_ne (fun hu => k34 a1 p4 hu)
    let p6 := fun hu => k232 p5 hu
    k37 p2 p3 p6
  have k313 : c 7 = 0 → c 31 ≠ 1 → c 1 ≠ 0 → c 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k117 a0 hu
    let p1 := fun hu => k311 hu p0 a3
    let p2 := of_not_ne (fun hu => k3 a2 p1 hu)
    let p3 := fun hu => k120 a0 hu
    let p4 := of_not_ne (fun hu => k38 p3 a1 hu)
    k77 p2 p4
  have k314 : c 38 = 2 → c 28 ≠ 1 → c 2 ≠ 2 → c 34 = 0 → c 17 ≠ 0 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k237 hu a0
    let p1 := of_not_ne (fun hu => k35 hu a1 p0)
    let p2 := fun hu => k208 hu p1
    let p3 := of_not_ne (fun hu => k30 p2 hu a5)
    let p4 := fun hu => k212 p3 hu
    let p5 := fun hu => k268 hu a0
    let p6 := of_not_ne (fun hu => k43 hu p4 p5)
    let p7 := fun hu => k78 hu p6
    let p8 := fun hu => k296 hu
    let p9 := fun hu => k260 a3 hu
    let p10 := fun hu => k249 hu p6
    let p11 := fun hu => k176 hu p3
    let p12 := of_not_ne (fun hu => k24 a4 p11 hu)
    let p13 := fun hu => k179 p12 hu
    let p14 := of_not_ne (fun hu => k39 p10 hu p13)
    let p15 := fun hu => k244 hu p14
    let p16 := fun hu => k313 hu p15 p7 a2
    let p17 := fun hu => k155 hu a3
    let p18 := fun hu => k289 hu
    let p19 := of_not_ne (fun hu => k19 p17 p18 hu)
    let p20 := fun hu => k116 hu p19
    let p21 := of_not_ne (fun hu => k10 p16 hu p20)
    let p22 := fun hu => k123 p21 hu
    let p23 := of_not_ne (fun hu => k42 p9 p22 hu)
    let p24 := fun hu => k114 hu p23
    let p25 := of_not_ne (fun hu => k9 hu p8 p24)
    let p26 := fun hu => k109 p25 hu
    let p27 := fun hu => k311 hu p26 a2
    let p28 := of_not_ne (fun hu => k3 p7 p27 hu)
    let p29 := fun hu => k118 p21 hu
    let p30 := of_not_ne (fun hu => k21 p26 p29 hu)
    k74 p28 p30
  have k315 : c 38 = 0 → c 28 ≠ 1 → c 25 ≠ 0 → c 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k196 hu a0
    let p1 := of_not_ne (fun hu => k27 p0 hu a3)
    let p2 := fun hu => k192 p1 hu
    let p3 := fun hu => k235 hu a0
    let p4 := of_not_ne (fun hu => k35 p3 a1 hu)
    let p5 := fun hu => k230 hu p4
    k34 a2 p2 p5
  have k316 : c 14 ≠ 0 → c 1 ≠ 0 → c 36 ≠ 1 → c 2 ≠ 2 → c 7 ≠ 2 → c 17 ≠ 0 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k311 hu a0 a3
    let p1 := of_not_ne (fun hu => k3 a1 p0 hu)
    let p2 := fun hu => k79 p1 hu
    let p3 := of_not_ne (fun hu => k43 hu a2 p2)
    let p4 := fun hu => k249 hu p3
    let p5 := fun hu => k74 p1 hu
    let p6 := of_not_ne (fun hu => k21 a0 hu p5)
    let p7 := fun hu => k118 hu p6
    let p8 := of_not_ne (fun hu => k10 hu p7 a4)
    let p9 := of_not_ne (fun hu => k313 p8 hu a1 a3)
    let p10 := fun hu => k244 p9 hu
    let p11 := fun hu => k211 hu p3
    let p12 := of_not_ne (fun hu => k30 p11 hu a6)
    let p13 := fun hu => k176 hu p12
    let p14 := of_not_ne (fun hu => k24 a5 p13 hu)
    let p15 := fun hu => k179 p14 hu
    k39 p4 p10 p15
  have k317 : c 14 = 0 → c 34 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k117 hu a0
    let p1 := fun hu => k155 hu a1
    let p2 := fun hu => k289 hu
    let p3 := of_not_ne (fun hu => k19 p1 p2 hu)
    let p4 := fun hu => k116 hu p3
    let p5 := of_not_ne (fun hu => k10 p0 hu p4)
    let p6 := fun hu => k260 a1 hu
    let p7 := fun hu => k109 hu a0
    let p8 := fun hu => k296 hu
    let p9 := of_not_ne (fun hu => k9 p7 p8 hu)
    let p10 := fun hu => k114 p9 hu
    let p11 := of_not_ne (fun hu => k42 p6 hu p10)
    k123 p5 p11
  have k318 : c 38 = 1 → c 2 ≠ 2 → c 34 = 0 → c 17 ≠ 0 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k317 hu a2
    let p1 := fun hu => k83 hu a0
    let p2 := of_not_ne (fun hu => k4 hu p1 a1)
    let p3 := fun hu => k69 hu p2
    let p4 := fun hu => k267 hu a0
    let p5 := fun hu => k155 hu a2
    let p6 := fun hu => k289 hu
    let p7 := of_not_ne (fun hu => k19 p5 p6 hu)
    let p8 := fun hu => k116 hu p7
    k316 p0 p3 p4 a1 p8 a3 a4
  have k319 : c 38 = 2 → c 2 ≠ 2 → c 34 = 0 → c 17 ≠ 0 → c 9 ≠ 2 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k197 hu a0
    let p1 := fun hu => k260 a2 hu
    let p2 := fun hu => k310 hu p0 p1
    let p3 := fun hu => k312 hu p2 a4
    k314 a0 p3 a1 a2 a3 a5
  have k320 : c 2 ≠ 2 → c 34 = 0 → c 17 ≠ 0 → c 9 ≠ 2 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k318 hu a0 a1 a2 a4
    let p1 := fun hu => k319 hu a0 a1 a2 a3 a4
    let p2 := of_not_ne (fun hu => k45 hu p0 p1)
    let p3 := fun hu => k262 a1 hu
    let p4 := fun hu => k82 hu p2
    let p5 := of_not_ne (fun hu => k4 p4 hu a0)
    let p6 := fun hu => k86 p5 hu
    let p7 := of_not_ne (fun hu => k49 p3 p6 hu)
    let p8 := fun hu => k200 hu p7
    let p9 := fun hu => k260 a1 hu
    let p10 := fun hu => k310 hu p8 p9
    let p11 := fun hu => k312 hu p10 a3
    k315 p2 p11 p10 p8
  have k321 : c 44 = 2 → c 17 ≠ 0 → c 9 ≠ 2 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k306 hu
    let p1 := fun hu => k297 hu
    let p2 := fun hu => k265 hu a0
    let p3 := of_not_ne (fun hu => k41 hu p1 p2)
    let p4 := of_not_ne (fun hu => k320 hu p3 a1 a2 a3)
    let p5 := fun hu => k81 p4 hu
    let p6 := of_not_ne (fun hu => k28 hu p0 p5)
    let p7 := fun hu => k201 p6 hu
    let p8 := fun hu => k262 p3 hu
    let p9 := fun hu => k87 p4 hu
    let p10 := of_not_ne (fun hu => k49 p8 hu p9)
    let p11 := fun hu => k255 hu p10
    let p12 := fun hu => k259 hu a0
    k40 p7 p11 p12
  have k322 : c 34 = 0 → c 2 = 2 → c 18 ≠ 2 → c 44 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k264 a0 hu
    let p1 := of_not_ne (fun hu => k51 p0 hu a3)
    let p2 := fun hu => k186 hu p1
    let p3 := of_not_ne (fun hu => k25 hu p2 a2)
    let p4 := fun hu => k183 p3 hu
    let p5 := fun hu => k308 hu
    let p6 := fun hu => k306 hu
    let p7 := fun hu => k81 a1 hu
    let p8 := of_not_ne (fun hu => k28 hu p6 p7)
    let p9 := fun hu => k201 p8 hu
    let p10 := fun hu => k262 a0 hu
    let p11 := fun hu => k87 a1 hu
    let p12 := of_not_ne (fun hu => k49 p10 hu p11)
    let p13 := fun hu => k255 hu p12
    let p14 := of_not_ne (fun hu => k40 p9 p13 hu)
    let p15 := fun hu => k253 p14 hu
    k44 p4 p5 p15
  have k323 : c 14 = 2 → c 34 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k289 hu
    let p1 := fun hu => k156 hu a1
    let p2 := of_not_ne (fun hu => k19 hu p0 p1)
    let p3 := fun hu => k115 hu p2
    let p4 := fun hu => k119 hu a0
    let p5 := of_not_ne (fun hu => k10 p3 hu p4)
    let p6 := fun hu => k296 hu
    let p7 := fun hu => k110 hu a0
    let p8 := of_not_ne (fun hu => k9 hu p6 p7)
    let p9 := fun hu => k113 p8 hu
    let p10 := fun hu => k261 a1 hu
    let p11 := of_not_ne (fun hu => k42 p9 hu p10)
    k123 p5 p11
  have k324 : c 2 = 2 → c 18 ≠ 2 → c 44 ≠ 2 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k306 hu
    let p1 := fun hu => k81 a0 hu
    let p2 := of_not_ne (fun hu => k28 hu p0 p1)
    let p3 := fun hu => k162 hu p2
    let p4 := fun hu => k322 hu a0 a1 a2
    let p5 := fun hu => k297 hu
    let p6 := of_not_ne (fun hu => k41 p4 p5 hu)
    let p7 := fun hu => k323 hu p6
    let p8 := of_not_ne (fun hu => k21 p3 hu p7)
    let p9 := fun hu => k73 hu p8
    let p10 := fun hu => k71 hu a0
    let p11 := of_not_ne (fun hu => k3 hu p9 p10)
    let p12 := fun hu => k75 p11 hu
    let p13 := fun hu => k289 hu
    let p14 := fun hu => k156 hu p6
    let p15 := of_not_ne (fun hu => k19 hu p13 p14)
    let p16 := fun hu => k145 hu p15
    let p17 := of_not_ne (fun hu => k16 p16 hu a3)
    let p18 := fun hu => k148 p17 hu
    let p19 := fun hu => k115 hu p15
    let p20 := fun hu => k118 hu p8
    let p21 := of_not_ne (fun hu => k10 p19 p20 hu)
    let p22 := fun hu => k122 p21 hu
    k38 p12 p18 p22
  have k325 : c 36 = 0 → c 38 ≠ 1 → c 19 ≠ 0 → c 35 ≠ 2 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k266 a0 hu
    let p1 := of_not_ne (fun hu => k45 p0 a1 hu)
    let p2 := fun hu => k197 hu p1
    let p3 := of_not_ne (fun hu => k27 a2 hu p2)
    let p4 := fun hu => k194 p3 hu
    let p5 := of_not_ne (fun hu => k42 hu p4 a3)
    let p6 := fun hu => k113 hu p5
    let p7 := fun hu => k296 hu
    let p8 := fun hu => k211 hu a0
    let p9 := of_not_ne (fun hu => k30 p8 hu a4)
    let p10 := fun hu => k209 p9 hu
    let p11 := fun hu => k237 hu p1
    let p12 := of_not_ne (fun hu => k35 hu p10 p11)
    let p13 := fun hu => k228 hu p12
    let p14 := fun hu => k192 p3 hu
    let p15 := of_not_ne (fun hu => k34 p13 p14 hu)
    let p16 := fun hu => k112 hu p15
    k9 p6 p7 p16
  have k326 : c 31 = 2 → c 1 ≠ 1 → c 7 ≠ 0 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k77 hu a0
    let p1 := of_not_ne (fun hu => k3 hu a1 p0)
    let p2 := fun hu => k72 p1 hu
    let p3 := fun hu => k122 hu a0
    let p4 := of_not_ne (fun hu => k10 a2 hu p3)
    let p5 := fun hu => k118 p4 hu
    k21 p2 p5 a3
  have k327 : c 46 = 2 → c 15 = 0 → c 9 ≠ 2 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k289 hu
    let p1 := fun hu => k190 hu a0
    let p2 := fun hu => k164 a1 hu
    let p3 := fun hu => k216 hu a3
    let p4 := fun hu => k321 hu p2 a2 p3
    let p5 := fun hu => k152 hu a3
    let p6 := fun hu => k324 hu p1 p4 p5
    let p7 := fun hu => k320 p6 hu p2 a2 p3
    let p8 := fun hu => k297 hu
    let p9 := of_not_ne (fun hu => k41 p7 p8 hu)
    let p10 := fun hu => k156 hu p9
    let p11 := of_not_ne (fun hu => k19 hu p0 p10)
    let p12 := fun hu => k153 p11 hu
    let p13 := fun hu => k222 hu a0
    let p14 := of_not_ne (fun hu => k32 p12 hu p13)
    let p15 := fun hu => k218 p14 hu
    let p16 := fun hu => k263 p9 hu
    let p17 := of_not_ne (fun hu => k49 hu p15 p16)
    let p18 := fun hu => k85 hu p17
    let p19 := of_not_ne (fun hu => k4 p18 hu p6)
    let p20 := fun hu => k83 p19 hu
    let p21 := fun hu => k198 hu p17
    let p22 := fun hu => k261 p9 hu
    let p23 := fun hu => k325 hu p20 p21 p22 p3
    let p24 := fun hu => k145 hu p11
    let p25 := of_not_ne (fun hu => k16 p24 hu p5)
    let p26 := fun hu => k148 p25 hu
    let p27 := fun hu => k70 hu p19
    let p28 := fun hu => k115 hu p11
    let p29 := fun hu => k323 hu p9
    let p30 := fun hu => k326 hu p27 p28 p29
    let p31 := of_not_ne (fun hu => k38 hu p26 p30)
    let p32 := fun hu => k243 p31 hu
    let p33 := fun hu => k92 hu a1
    let p34 := fun hu => k89 hu p25
    let p35 := of_not_ne (fun hu => k6 p33 p34 hu)
    let p36 := fun hu => k96 p35 hu
    let p37 := of_not_ne (fun hu => k39 p32 hu p36)
    let p38 := fun hu => k250 p37 hu
    let p39 := fun hu => k75 hu p31
    let p40 := of_not_ne (fun hu => k3 p39 p27 hu)
    let p41 := fun hu => k79 p40 hu
    k43 p23 p38 p41
  have k328 : c 2 = 1 → c 32 ≠ 2 → c 31 ≠ 1 → c 7 ≠ 0 → c 14 ≠ 2 → c 41 ≠ 2 → c 35 ≠ 2 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k83 a0 hu
    let p1 := fun hu => k86 a0 hu
    let p2 := of_not_ne (fun hu => k49 hu p1 a5)
    let p3 := fun hu => k198 hu p2
    let p4 := fun hu => k325 hu p0 p3 a6 a7
    let p5 := fun hu => k70 hu a0
    let p6 := fun hu => k326 hu p5 a3 a4
    let p7 := of_not_ne (fun hu => k38 hu a2 p6)
    let p8 := fun hu => k243 p7 hu
    let p9 := of_not_ne (fun hu => k39 p8 hu a1)
    let p10 := fun hu => k250 p9 hu
    let p11 := fun hu => k75 hu p7
    let p12 := of_not_ne (fun hu => k3 p11 p5 hu)
    let p13 := fun hu => k79 p12 hu
    k43 p4 p10 p13
  have k329 : c 1 = 2 → c 2 ≠ 1 → c 31 ≠ 1 → c 41 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k77 a0 hu
    let p1 := of_not_ne (fun hu => k38 hu a2 p0)
    let p2 := fun hu => k246 p1 hu
    let p3 := fun hu => k71 a0 hu
    let p4 := of_not_ne (fun hu => k4 hu a1 p3)
    let p5 := fun hu => k85 p4 hu
    let p6 := of_not_ne (fun hu => k49 p5 hu a3)
    let p7 := fun hu => k255 hu p6
    let p8 := fun hu => k80 p4 hu
    let p9 := fun hu => k306 hu
    let p10 := of_not_ne (fun hu => k28 p8 p9 hu)
    let p11 := fun hu => k202 p10 hu
    k40 p2 p7 p11
  have k330 : c 33 = 0 → c 18 ≠ 0 → c 44 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k257 a0 hu
    let p1 := of_not_ne (fun hu => k51 p0 hu a2)
    let p2 := fun hu => k186 hu p1
    let p3 := fun hu => k252 a0 hu
    let p4 := fun hu => k308 hu
    let p5 := of_not_ne (fun hu => k44 p3 p4 hu)
    let p6 := fun hu => k184 hu p5
    k25 a1 p2 p6
  have k331 : c 1 ≠ 1 → c 1 ≠ 2 → c 31 ≠ 1 → c 7 ≠ 0 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k3 hu a0 a1)
    let p1 := fun hu => k75 p0 hu
    let p2 := fun hu => k326 hu a0 a3 a4
    k38 p1 a2 p2
  have k332 : c 34 = 2 → c 33 ≠ 0 → c 3 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k289 hu
    let p1 := fun hu => k156 hu a0
    let p2 := of_not_ne (fun hu => k19 hu p0 p1)
    let p3 := fun hu => k145 hu p2
    let p4 := fun hu => k152 hu a3
    let p5 := of_not_ne (fun hu => k16 p3 hu p4)
    let p6 := fun hu => k89 hu p5
    let p7 := of_not_ne (fun hu => k6 a2 p6 hu)
    let p8 := fun hu => k96 p7 hu
    let p9 := fun hu => k148 p5 hu
    let p10 := fun hu => k115 hu p2
    let p11 := fun hu => k323 hu a0
    let p12 := fun hu => k263 a0 hu
    let p13 := fun hu => k261 a0 hu
    let p14 := fun hu => k216 hu a3
    let p15 := fun hu => k328 hu p8 p9 p10 p11 p12 p13 p14
    let p16 := fun hu => k329 hu p15 p9 p12
    let p17 := of_not_ne (fun hu => k331 hu p16 p9 p10 p11)
    let p18 := fun hu => k73 p17 hu
    let p19 := of_not_ne (fun hu => k21 hu p18 p11)
    let p20 := fun hu => k162 p19 hu
    let p21 := fun hu => k306 hu
    let p22 := of_not_ne (fun hu => k28 p20 p21 hu)
    let p23 := fun hu => k81 hu p22
    let p24 := of_not_ne (fun hu => k4 hu p15 p23)
    let p25 := fun hu => k85 p24 hu
    let p26 := fun hu => k202 p22 hu
    let p27 := of_not_ne (fun hu => k40 a1 hu p26)
    let p28 := fun hu => k255 p27 hu
    k49 p25 p28 p12
  have k333 : c 15 = 0 → c 9 ≠ 2 → c 46 ≠ 1 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k327 hu a0 a1 a3
    let p1 := of_not_ne (fun hu => k54 hu a2 p0)
    let p2 := fun hu => k220 hu p1
    let p3 := fun hu => k297 hu
    let p4 := fun hu => k188 hu p1
    let p5 := fun hu => k164 a0 hu
    let p6 := fun hu => k216 hu a3
    let p7 := fun hu => k321 hu p5 a1 p6
    let p8 := fun hu => k330 hu p4 p7
    let p9 := fun hu => k92 hu a0
    let p10 := fun hu => k332 hu p8 p9 a3
    let p11 := of_not_ne (fun hu => k41 hu p3 p10)
    let p12 := fun hu => k264 p11 hu
    let p13 := of_not_ne (fun hu => k51 p12 hu p7)
    let p14 := fun hu => k219 hu p13
    let p15 := fun hu => k155 hu p11
    let p16 := fun hu => k289 hu
    let p17 := of_not_ne (fun hu => k19 p15 p16 hu)
    let p18 := fun hu => k154 p17 hu
    k32 p2 p14 p18
  have k334 : c 44 = 1 → c 33 ≠ 0 → c 23 ≠ 2 → c 46 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k306 hu
    let p1 := fun hu => k258 hu a0
    let p2 := of_not_ne (fun hu => k40 a1 p1 hu)
    let p3 := fun hu => k202 hu p2
    let p4 := of_not_ne (fun hu => k28 hu p0 p3)
    let p5 := fun hu => k80 hu p4
    let p6 := fun hu => k219 hu a0
    let p7 := of_not_ne (fun hu => k32 hu p6 a2)
    let p8 := fun hu => k217 p7 hu
    let p9 := fun hu => k256 p2 hu
    let p10 := of_not_ne (fun hu => k49 p8 hu p9)
    let p11 := fun hu => k86 hu p10
    let p12 := fun hu => k220 p7 hu
    let p13 := of_not_ne (fun hu => k54 p12 a3 hu)
    let p14 := fun hu => k190 hu p13
    let p15 := fun hu => k52 a0 hu
    let p16 := fun hu => k153 hu p7
    let p17 := fun hu => k289 hu
    let p18 := of_not_ne (fun hu => k19 p16 p17 hu)
    let p19 := fun hu => k146 hu p18
    let p20 := fun hu => k324 hu p14 p15 p19
    k4 p5 p11 p20
  have k335 : c 1 ≠ 0 → c 33 = 1 → c 34 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k317 hu a2
    let p1 := fun hu => k247 hu a1
    let p2 := fun hu => k262 a2 hu
    let p3 := fun hu => k255 a1 hu
    let p4 := of_not_ne (fun hu => k49 p2 p3 hu)
    let p5 := fun hu => k87 hu p4
    let p6 := fun hu => k313 hu p1 a0 p5
    let p7 := fun hu => k155 hu a2
    let p8 := fun hu => k289 hu
    let p9 := of_not_ne (fun hu => k19 p7 p8 hu)
    let p10 := fun hu => k116 hu p9
    let p11 := of_not_ne (fun hu => k10 p6 hu p10)
    let p12 := fun hu => k118 p11 hu
    let p13 := fun hu => k311 hu p0 p5
    let p14 := of_not_ne (fun hu => k3 a0 p13 hu)
    let p15 := fun hu => k74 p14 hu
    k21 p0 p12 p15
  have k336 : c 33 ≠ 0 → c 34 = 0 → c 9 ≠ 2 → c 46 ≠ 1 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k264 a1 hu
    let p1 := fun hu => k155 hu a1
    let p2 := fun hu => k289 hu
    let p3 := of_not_ne (fun hu => k19 p1 p2 hu)
    let p4 := fun hu => k154 p3 hu
    let p5 := fun hu => k334 hu a0 p4 a3
    let p6 := of_not_ne (fun hu => k51 p0 p5 hu)
    let p7 := of_not_ne (fun hu => k321 p6 hu a2 a4)
    let p8 := fun hu => k175 p7 hu
    let p9 := of_not_ne (fun hu => k30 p8 hu a4)
    let p10 := fun hu => k209 p9 hu
    let p11 := fun hu => k262 a1 hu
    let p12 := fun hu => k259 hu p6
    let p13 := of_not_ne (fun hu => k40 a0 hu p12)
    let p14 := fun hu => k255 p13 hu
    let p15 := of_not_ne (fun hu => k49 p11 p14 hu)
    let p16 := fun hu => k200 hu p15
    let p17 := fun hu => k260 a1 hu
    let p18 := fun hu => k310 hu p16 p17
    let p19 := fun hu => k315 hu p10 p18 p16
    let p20 := of_not_ne (fun hu => k335 hu p13 a1)
    let p21 := fun hu => k69 p20 hu
    let p22 := fun hu => k87 hu p15
    let p23 := of_not_ne (fun hu => k4 p21 hu p22)
    let p24 := fun hu => k83 p23 hu
    let p25 := fun hu => k78 p20 hu
    let p26 := fun hu => k212 p9 hu
    let p27 := of_not_ne (fun hu => k43 p25 p26 hu)
    let p28 := fun hu => k268 p27 hu
    k45 p19 p24 p28
  have k337 : c 2 = 1 → c 36 ≠ 1 → c 28 ≠ 1 → c 7 = 0 → c 32 ≠ 0 → c 2 ≠ 2 → c 41 ≠ 0 → c 35 ≠ 0 → c 15 = 1 → c 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k86 a0 hu
    let p1 := of_not_ne (fun hu => k49 a6 p0 hu)
    let p2 := fun hu => k200 hu p1
    let p3 := fun hu => k310 hu p2 a7
    let p4 := fun hu => k167 a8 hu
    let p5 := fun hu => k300 hu
    let p6 := of_not_ne (fun hu => k56 hu p4 p5)
    let p7 := fun hu => k242 hu p6
    let p8 := fun hu => k307 hu
    let p9 := of_not_ne (fun hu => k37 p7 p8 hu)
    let p10 := fun hu => k232 hu p9
    let p11 := of_not_ne (fun hu => k34 p3 hu p10)
    let p12 := fun hu => k159 hu p11
    let p13 := of_not_ne (fun hu => k20 hu p12 a9)
    let p14 := fun hu => k91 hu p13
    let p15 := fun hu => k93 hu a8
    let p16 := of_not_ne (fun hu => k6 p14 p15 hu)
    let p17 := fun hu => k315 hu a2 p3 p2
    let p18 := fun hu => k83 a0 hu
    let p19 := of_not_ne (fun hu => k45 p17 p18 hu)
    let p20 := fun hu => k268 hu p19
    let p21 := of_not_ne (fun hu => k43 hu a1 p20)
    let p22 := fun hu => k78 hu p21
    let p23 := of_not_ne (fun hu => k313 a3 hu p22 a5)
    let p24 := fun hu => k244 p23 hu
    let p25 := of_not_ne (fun hu => k39 a4 p24 hu)
    k96 p16 p25
  have k338 : c 34 = 0 → c 9 ≠ 2 → c 46 ≠ 1 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k317 hu a0
    let p1 := fun hu => k216 hu a3
    let p2 := of_not_ne (fun hu => k336 hu a0 a1 a2 p1)
    let p3 := fun hu => k201 hu p2
    let p4 := fun hu => k306 hu
    let p5 := of_not_ne (fun hu => k28 p3 p4 hu)
    let p6 := fun hu => k163 hu p5
    let p7 := of_not_ne (fun hu => k21 p0 hu p6)
    let p8 := fun hu => k118 hu p7
    let p9 := fun hu => k155 hu a0
    let p10 := fun hu => k289 hu
    let p11 := of_not_ne (fun hu => k19 p9 p10 hu)
    let p12 := fun hu => k116 hu p11
    let p13 := of_not_ne (fun hu => k10 hu p8 p12)
    let p14 := fun hu => k81 hu p5
    let p15 := of_not_ne (fun hu => k320 p14 a0 hu a1 p1)
    let p16 := fun hu => k175 p15 hu
    let p17 := of_not_ne (fun hu => k30 p16 hu p1)
    let p18 := fun hu => k212 p17 hu
    let p19 := fun hu => k209 p17 hu
    let p20 := fun hu => k178 p15 hu
    let p21 := fun hu => k262 a0 hu
    let p22 := fun hu => k260 a0 hu
    let p23 := fun hu => k333 hu a1 a2 a3
    let p24 := fun hu => k169 hu a3
    let p25 := of_not_ne (fun hu => k22 p23 hu p24)
    let p26 := fun hu => k161 hu a3
    let p27 := fun hu => k337 hu p18 p19 p13 p20 p14 p21 p22 p25 p26
    let p28 := of_not_ne (fun hu => k4 hu p27 p14)
    let p29 := fun hu => k69 hu p28
    let p30 := of_not_ne (fun hu => k313 p13 hu p29 p14)
    let p31 := fun hu => k148 hu p30
    let p32 := fun hu => k152 hu a3
    let p33 := of_not_ne (fun hu => k16 hu p31 p32)
    let p34 := fun hu => k88 hu p33
    let p35 := fun hu => k93 hu p25
    let p36 := fun hu => k244 p30 hu
    let p37 := of_not_ne (fun hu => k39 p20 p36 hu)
    let p38 := fun hu => k96 hu p37
    k6 p34 p35 p38
  have k339 : c 2 = 0 → c 34 = 2 → c 46 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k85 a0 hu
    let p1 := fun hu => k263 a1 hu
    let p2 := of_not_ne (fun hu => k49 p0 hu p1)
    let p3 := fun hu => k255 hu p2
    let p4 := fun hu => k80 a0 hu
    let p5 := fun hu => k306 hu
    let p6 := of_not_ne (fun hu => k28 p4 p5 hu)
    let p7 := fun hu => k202 p6 hu
    let p8 := of_not_ne (fun hu => k40 hu p3 p7)
    let p9 := fun hu => k265 a1 hu
    let p10 := of_not_ne (fun hu => k330 p8 hu p9)
    let p11 := fun hu => k289 hu
    let p12 := fun hu => k156 hu a1
    let p13 := of_not_ne (fun hu => k19 hu p11 p12)
    let p14 := fun hu => k153 p13 hu
    let p15 := fun hu => k218 hu p2
    let p16 := of_not_ne (fun hu => k32 p14 p15 hu)
    let p17 := fun hu => k222 p16 hu
    let p18 := of_not_ne (fun hu => k54 hu a2 p17)
    k188 p10 p18
  have k340 : c 2 = 1 → c 31 ≠ 1 → c 7 ≠ 0 → c 14 ≠ 2 → c 41 ≠ 2 → c 35 ≠ 2 → c 17 ≠ 1 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k328 a0 hu a1 a2 a3 a4 a5 a7)
    let p1 := fun hu => k179 hu p0
    let p2 := of_not_ne (fun hu => k24 hu a6 p1)
    let p3 := fun hu => k175 p2 hu
    let p4 := fun hu => k83 a0 hu
    let p5 := fun hu => k86 a0 hu
    let p6 := of_not_ne (fun hu => k49 hu p5 a4)
    let p7 := fun hu => k198 hu p6
    let p8 := fun hu => k325 hu p4 p7 a5 a7
    let p9 := fun hu => k70 hu a0
    let p10 := of_not_ne (fun hu => k331 p9 hu a1 a2 a3)
    let p11 := fun hu => k79 p10 hu
    let p12 := of_not_ne (fun hu => k43 p8 hu p11)
    let p13 := fun hu => k212 hu p12
    k30 p3 p13 a7
  have k341 : c 9 ≠ 2 → c 46 ≠ 1 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k306 hu
    let p1 := fun hu => k338 hu a0 a1 a2
    let p2 := fun hu => k297 hu
    let p3 := of_not_ne (fun hu => k41 p1 p2 hu)
    let p4 := fun hu => k339 hu p3 a1
    let p5 := fun hu => k289 hu
    let p6 := fun hu => k156 hu p3
    let p7 := of_not_ne (fun hu => k19 hu p5 p6)
    let p8 := fun hu => k145 hu p7
    let p9 := fun hu => k152 hu a2
    let p10 := of_not_ne (fun hu => k16 p8 hu p9)
    let p11 := fun hu => k148 p10 hu
    let p12 := fun hu => k115 hu p7
    let p13 := fun hu => k323 hu p3
    let p14 := fun hu => k263 p3 hu
    let p15 := fun hu => k261 p3 hu
    let p16 := fun hu => k333 hu a0 a1 a2
    let p17 := fun hu => k169 hu a2
    let p18 := of_not_ne (fun hu => k22 p16 hu p17)
    let p19 := fun hu => k165 p18 hu
    let p20 := fun hu => k216 hu a2
    let p21 := fun hu => k340 hu p11 p12 p13 p14 p15 p19 p20
    let p22 := of_not_ne (fun hu => k4 p4 p21 hu)
    let p23 := fun hu => k81 p22 hu
    let p24 := of_not_ne (fun hu => k28 hu p0 p23)
    let p25 := fun hu => k162 hu p24
    let p26 := fun hu => k71 hu p22
    let p27 := of_not_ne (fun hu => k331 hu p26 p11 p12 p13)
    let p28 := fun hu => k73 p27 hu
    k21 p25 p28 p13
  have k342 : c 34 = 2 → c 2 ≠ 0 → c 3 ≠ 0 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k332 a0 hu a2 a3)
    let p1 := fun hu => k254 p0 hu
    let p2 := fun hu => k263 a0 hu
    let p3 := of_not_ne (fun hu => k49 p1 hu p2)
    let p4 := fun hu => k86 hu p3
    let p5 := fun hu => k201 hu p0
    let p6 := fun hu => k306 hu
    let p7 := of_not_ne (fun hu => k28 p5 p6 hu)
    let p8 := fun hu => k81 hu p7
    k4 a1 p4 p8
  have k343 : c 41 = 1 → c 23 ≠ 2 → c 2 ≠ 0 → c 46 ≠ 1 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k306 hu
    let p1 := fun hu => k86 hu a0
    let p2 := of_not_ne (fun hu => k4 a2 p1 hu)
    let p3 := fun hu => k81 p2 hu
    let p4 := of_not_ne (fun hu => k28 hu p0 p3)
    let p5 := fun hu => k201 p4 hu
    let p6 := fun hu => k255 hu a0
    let p7 := of_not_ne (fun hu => k40 p5 p6 hu)
    let p8 := fun hu => k218 hu a0
    let p9 := of_not_ne (fun hu => k32 hu p8 a1)
    let p10 := fun hu => k220 p9 hu
    let p11 := of_not_ne (fun hu => k54 p10 a3 hu)
    let p12 := fun hu => k190 hu p11
    let p13 := of_not_ne (fun hu => k324 p2 p12 hu a4)
    k259 p7 p13
  have k344 : c 2 ≠ 0 → c 46 ≠ 1 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k309 hu
    let p1 := of_not_ne (fun hu => k341 hu a1 a2)
    let p2 := fun hu => k140 p1 hu
    let p3 := of_not_ne (fun hu => k57 hu p0 p2)
    let p4 := fun hu => k170 hu p3
    let p5 := fun hu => k174 hu a2
    let p6 := of_not_ne (fun hu => k23 p4 hu p5)
    let p7 := fun hu => k129 hu p6
    let p8 := fun hu => k127 hu p1
    let p9 := of_not_ne (fun hu => k11 hu p7 p8)
    let p10 := fun hu => k131 p9 hu
    let p11 := fun hu => k216 hu a2
    let p12 := of_not_ne (fun hu => k30 p10 hu p11)
    let p13 := fun hu => k209 p12 hu
    let p14 := fun hu => k135 p1 hu
    let p15 := of_not_ne (fun hu => k35 hu p13 p14)
    let p16 := fun hu => k235 p15 hu
    let p17 := fun hu => k297 hu
    let p18 := fun hu => k307 hu
    let p19 := fun hu => k137 p1 hu
    let p20 := of_not_ne (fun hu => k37 hu p18 p19)
    let p21 := fun hu => k242 p20 hu
    let p22 := fun hu => k300 hu
    let p23 := of_not_ne (fun hu => k56 p21 hu p22)
    let p24 := fun hu => k167 hu p23
    let p25 := fun hu => k169 hu a2
    let p26 := of_not_ne (fun hu => k22 hu p24 p25)
    let p27 := fun hu => k92 hu p26
    let p28 := fun hu => k342 hu a0 p27 a2
    let p29 := of_not_ne (fun hu => k41 hu p17 p28)
    let p30 := fun hu => k262 p29 hu
    let p31 := fun hu => k155 hu p29
    let p32 := fun hu => k289 hu
    let p33 := of_not_ne (fun hu => k19 p31 p32 hu)
    let p34 := fun hu => k154 p33 hu
    let p35 := fun hu => k152 hu a2
    let p36 := fun hu => k343 hu p34 a0 a1 p35
    let p37 := of_not_ne (fun hu => k49 p30 p36 hu)
    let p38 := fun hu => k87 hu p37
    let p39 := fun hu => k164 p26 hu
    let p40 := fun hu => k318 hu p38 p29 p39 p11
    let p41 := fun hu => k314 hu p13 p38 p29 p39 p11
    k45 p16 p40 p41
  have k345 : c 46 ≠ 1 → c 50 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k309 hu
    let p1 := of_not_ne (fun hu => k341 hu a0 a1)
    let p2 := fun hu => k140 p1 hu
    let p3 := of_not_ne (fun hu => k57 hu p0 p2)
    let p4 := fun hu => k170 hu p3
    let p5 := fun hu => k174 hu a1
    let p6 := of_not_ne (fun hu => k23 p4 hu p5)
    let p7 := fun hu => k129 hu p6
    let p8 := fun hu => k127 hu p1
    let p9 := of_not_ne (fun hu => k11 hu p7 p8)
    let p10 := fun hu => k131 p9 hu
    let p11 := fun hu => k216 hu a1
    let p12 := of_not_ne (fun hu => k30 p10 hu p11)
    let p13 := fun hu => k297 hu
    let p14 := of_not_ne (fun hu => k344 hu a0 a1)
    let p15 := fun hu => k339 p14 hu a0
    let p16 := of_not_ne (fun hu => k41 hu p13 p15)
    let p17 := fun hu => k317 hu p16
    let p18 := fun hu => k69 hu p14
    let p19 := fun hu => k5 p14 hu
    let p20 := fun hu => k155 hu p16
    let p21 := fun hu => k289 hu
    let p22 := of_not_ne (fun hu => k19 p20 p21 hu)
    let p23 := fun hu => k116 hu p22
    let p24 := fun hu => k307 hu
    let p25 := fun hu => k137 p1 hu
    let p26 := of_not_ne (fun hu => k37 hu p24 p25)
    let p27 := fun hu => k242 p26 hu
    let p28 := fun hu => k300 hu
    let p29 := of_not_ne (fun hu => k56 p27 hu p28)
    let p30 := fun hu => k167 hu p29
    let p31 := fun hu => k169 hu a1
    let p32 := of_not_ne (fun hu => k22 hu p30 p31)
    let p33 := fun hu => k164 p32 hu
    let p34 := of_not_ne (fun hu => k316 p17 p18 hu p19 p23 p33 p11)
    k212 p12 p34
  have k346 : c 17 ≠ 0 → c 34 = 0 → c 2 = 0 → c 50 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k82 a2 hu
    let p1 := fun hu => k5 a2 hu
    let p2 := fun hu => k216 hu a3
    let p3 := fun hu => k318 hu p1 a1 a0 p2
    let p4 := of_not_ne (fun hu => k45 p0 p3 hu)
    let p5 := of_not_ne (fun hu => k314 p4 hu p1 a1 a0 p2)
    let p6 := fun hu => k209 hu p5
    let p7 := of_not_ne (fun hu => k30 hu p6 p2)
    let p8 := fun hu => k131 hu p7
    let p9 := fun hu => k309 hu
    let p10 := of_not_ne (fun hu => k320 p1 a1 a0 hu p2)
    let p11 := fun hu => k140 p10 hu
    let p12 := of_not_ne (fun hu => k57 hu p9 p11)
    let p13 := fun hu => k170 hu p12
    let p14 := fun hu => k174 hu a3
    let p15 := of_not_ne (fun hu => k23 p13 hu p14)
    let p16 := fun hu => k129 hu p15
    let p17 := fun hu => k127 hu p10
    k11 p8 p16 p17
  have k347 : c 34 = 0 → c 2 = 0 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k69 hu a1
    let p1 := fun hu => k335 p0 hu a0
    let p2 := fun hu => k80 a1 hu
    let p3 := fun hu => k306 hu
    let p4 := of_not_ne (fun hu => k28 p2 p3 hu)
    let p5 := fun hu => k202 p4 hu
    let p6 := of_not_ne (fun hu => k40 hu p1 p5)
    let p7 := fun hu => k246 hu p6
    let p8 := fun hu => k317 hu a0
    let p9 := fun hu => k5 a1 hu
    let p10 := fun hu => k311 hu p8 p9
    let p11 := of_not_ne (fun hu => k3 p0 p10 hu)
    let p12 := fun hu => k77 p11 hu
    let p13 := of_not_ne (fun hu => k38 p7 hu p12)
    let p14 := fun hu => k148 hu p13
    let p15 := fun hu => k152 hu a2
    let p16 := of_not_ne (fun hu => k16 hu p14 p15)
    let p17 := fun hu => k88 hu p16
    let p18 := of_not_ne (fun hu => k346 hu a0 a1 a2)
    let p19 := fun hu => k164 hu p18
    let p20 := fun hu => k169 hu a2
    let p21 := of_not_ne (fun hu => k22 p19 hu p20)
    let p22 := fun hu => k93 hu p21
    let p23 := fun hu => k178 p18 hu
    let p24 := fun hu => k244 p13 hu
    let p25 := of_not_ne (fun hu => k39 p23 p24 hu)
    let p26 := fun hu => k96 hu p25
    k6 p17 p22 p26
  have k348 : c 12 = 0 → c 50 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k345 hu a1)
    let p1 := fun hu => k279 p0 hu
    let p2 := fun hu => k283 hu a1
    let p3 := of_not_ne (fun hu => k58 hu p1 p2)
    let p4 := fun hu => k67 hu p3
    let p5 := fun hu => k145 hu a0
    let p6 := fun hu => k152 hu a1
    let p7 := of_not_ne (fun hu => k16 p5 hu p6)
    let p8 := fun hu => k61 hu p7
    let p9 := fun hu => k153 a0 hu
    let p10 := fun hu => k221 hu p0
    let p11 := of_not_ne (fun hu => k32 p9 p10 hu)
    let p12 := fun hu => k66 hu p11
    k2 p4 p8 p12
  have k349 : c 17 = 0 → c 2 ≠ 2 → c 50 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k297 hu
    let p1 := fun hu => k348 hu a2
    let p2 := fun hu => k289 hu
    let p3 := of_not_ne (fun hu => k19 p1 p2 hu)
    let p4 := fun hu => k156 p3 hu
    let p5 := of_not_ne (fun hu => k41 hu p0 p4)
    let p6 := fun hu => k347 p5 hu a2
    let p7 := of_not_ne (fun hu => k4 p6 hu a1)
    let p8 := fun hu => k70 hu p7
    let p9 := fun hu => k317 hu p5
    let p10 := fun hu => k175 a0 hu
    let p11 := fun hu => k216 hu a2
    let p12 := of_not_ne (fun hu => k30 p10 hu p11)
    let p13 := fun hu => k212 p12 hu
    let p14 := fun hu => k209 p12 hu
    let p15 := fun hu => k178 a0 hu
    let p16 := of_not_ne (fun hu => k345 hu a2)
    let p17 := fun hu => k221 hu p16
    let p18 := fun hu => k154 p3 hu
    let p19 := of_not_ne (fun hu => k32 hu p17 p18)
    let p20 := fun hu => k217 p19 hu
    let p21 := fun hu => k260 p5 hu
    let p22 := fun hu => k164 hu a0
    let p23 := fun hu => k169 hu a2
    let p24 := of_not_ne (fun hu => k22 p22 hu p23)
    let p25 := fun hu => k161 hu a2
    let p26 := fun hu => k337 p7 p13 p14 hu p15 a1 p20 p21 p24 p25
    let p27 := fun hu => k116 hu p3
    let p28 := of_not_ne (fun hu => k10 p26 hu p27)
    let p29 := fun hu => k118 p28 hu
    let p30 := of_not_ne (fun hu => k21 p9 p29 hu)
    let p31 := fun hu => k74 hu p30
    let p32 := of_not_ne (fun hu => k3 hu p8 p31)
    let p33 := fun hu => k86 p7 hu
    let p34 := of_not_ne (fun hu => k49 p20 p33 hu)
    let p35 := fun hu => k200 hu p34
    let p36 := fun hu => k310 hu p35 p21
    let p37 := fun hu => k315 hu p14 p36 p35
    let p38 := fun hu => k83 p7 hu
    let p39 := of_not_ne (fun hu => k45 p37 p38 hu)
    let p40 := fun hu => k268 hu p39
    let p41 := of_not_ne (fun hu => k43 hu p13 p40)
    k78 p32 p41
  have k350 : c 2 ≠ 2 → c 50 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k309 hu
    let p1 := fun hu => k297 hu
    let p2 := fun hu => k348 hu a1
    let p3 := fun hu => k289 hu
    let p4 := of_not_ne (fun hu => k19 p2 p3 hu)
    let p5 := fun hu => k156 p4 hu
    let p6 := of_not_ne (fun hu => k41 hu p1 p5)
    let p7 := fun hu => k349 hu a0 a1
    let p8 := fun hu => k216 hu a1
    let p9 := of_not_ne (fun hu => k320 a0 p6 p7 hu p8)
    let p10 := fun hu => k140 p9 hu
    let p11 := of_not_ne (fun hu => k57 hu p0 p10)
    let p12 := fun hu => k170 hu p11
    let p13 := fun hu => k174 hu a1
    let p14 := of_not_ne (fun hu => k23 p12 hu p13)
    let p15 := fun hu => k129 hu p14
    let p16 := fun hu => k127 hu p9
    let p17 := of_not_ne (fun hu => k11 hu p15 p16)
    let p18 := fun hu => k131 p17 hu
    let p19 := of_not_ne (fun hu => k30 p18 hu p8)
    let p20 := fun hu => k209 p19 hu
    let p21 := fun hu => k307 hu
    let p22 := fun hu => k137 p9 hu
    let p23 := of_not_ne (fun hu => k37 hu p21 p22)
    let p24 := fun hu => k231 hu p23
    let p25 := of_not_ne (fun hu => k345 hu a1)
    let p26 := fun hu => k221 hu p25
    let p27 := fun hu => k154 p4 hu
    let p28 := of_not_ne (fun hu => k32 hu p26 p27)
    let p29 := fun hu => k217 p28 hu
    let p30 := fun hu => k347 p6 hu a1
    let p31 := of_not_ne (fun hu => k4 p30 hu a0)
    let p32 := fun hu => k86 p31 hu
    let p33 := of_not_ne (fun hu => k49 p29 p32 hu)
    let p34 := fun hu => k200 hu p33
    let p35 := fun hu => k315 hu p20 p24 p34
    let p36 := fun hu => k318 hu a0 p6 p7 p8
    let p37 := fun hu => k314 hu p20 a0 p6 p7 p8
    k45 p35 p36 p37
  have k351 : c 50 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k345 hu a0)
    let p1 := fun hu => k103 hu p0
    let p2 := fun hu => k107 hu a0
    let p3 := of_not_ne (fun hu => k8 hu p1 p2)
    let p4 := fun hu => k100 p3 hu
    let p5 := fun hu => k297 hu
    let p6 := fun hu => k348 hu a0
    let p7 := fun hu => k289 hu
    let p8 := of_not_ne (fun hu => k19 p6 p7 hu)
    let p9 := fun hu => k156 p8 hu
    let p10 := of_not_ne (fun hu => k41 hu p5 p9)
    let p11 := of_not_ne (fun hu => k350 hu a0)
    let p12 := fun hu => k306 hu
    let p13 := fun hu => k81 p11 hu
    let p14 := of_not_ne (fun hu => k28 hu p12 p13)
    let p15 := fun hu => k201 p14 hu
    let p16 := fun hu => k221 hu p0
    let p17 := fun hu => k154 p8 hu
    let p18 := of_not_ne (fun hu => k32 hu p16 p17)
    let p19 := fun hu => k217 p18 hu
    let p20 := fun hu => k87 p11 hu
    let p21 := of_not_ne (fun hu => k49 p19 hu p20)
    let p22 := fun hu => k255 hu p21
    let p23 := of_not_ne (fun hu => k40 p15 p22 hu)
    let p24 := fun hu => k259 p23 hu
    let p25 := of_not_ne (fun hu => k322 p10 p11 hu p24)
    let p26 := fun hu => k182 p25 hu
    let p27 := of_not_ne (fun hu => k29 p4 hu p26)
    let p28 := fun hu => k205 p27 hu
    let p29 := fun hu => k227 hu a0
    let p30 := of_not_ne (fun hu => k33 hu p28 p29)
    let p31 := fun hu => k223 p30 hu
    let p32 := fun hu => k309 hu
    let p33 := fun hu => k308 hu
    let p34 := fun hu => k253 p23 hu
    let p35 := of_not_ne (fun hu => k44 hu p33 p34)
    let p36 := fun hu => k269 p35 hu
    let p37 := fun hu => k207 p27 hu
    let p38 := of_not_ne (fun hu => k50 p36 p37 hu)
    let p39 := fun hu => k277 p38 hu
    k57 p31 p32 p39
  have k352 : c 31 = 1 → c 3 ≠ 1 → c 11 ≠ 0 → c 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k244 a0 hu
    let p1 := of_not_ne (fun hu => k39 hu p0 a3)
    let p2 := fun hu => k95 hu p1
    let p3 := fun hu => k148 hu a0
    let p4 := of_not_ne (fun hu => k16 a2 p3 hu)
    let p5 := fun hu => k90 hu p4
    k6 p2 a1 p5
  have k353 : c 34 = 2 → c 31 ≠ 1 → c 2 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k71 hu a2
    let p1 := fun hu => k289 hu
    let p2 := fun hu => k156 hu a0
    let p3 := of_not_ne (fun hu => k19 hu p1 p2)
    let p4 := fun hu => k115 hu p3
    let p5 := fun hu => k323 hu a0
    let p6 := of_not_ne (fun hu => k331 hu p0 a1 p4 p5)
    let p7 := fun hu => k306 hu
    let p8 := fun hu => k81 a2 hu
    let p9 := of_not_ne (fun hu => k28 hu p7 p8)
    let p10 := fun hu => k162 hu p9
    let p11 := of_not_ne (fun hu => k21 p10 hu p5)
    k73 p6 p11
  have k354 : c 22 = 1 → c 22 ≠ 2 → c 17 ≠ 0 → c 2 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k297 hu
    let p1 := fun hu => k215 a0 hu
    let p2 := fun hu => k351 hu
    let p3 := of_not_ne (fun hu => k59 hu p1 p2)
    let p4 := fun hu => k168 hu p3
    let p5 := fun hu => k176 hu a0
    let p6 := of_not_ne (fun hu => k24 a2 p5 hu)
    let p7 := fun hu => k166 hu p6
    let p8 := of_not_ne (fun hu => k22 p4 hu p7)
    let p9 := fun hu => k93 hu p8
    let p10 := fun hu => k150 hu p3
    let p11 := fun hu => k179 p6 hu
    let p12 := fun hu => k352 hu p9 p10 p11
    let p13 := fun hu => k353 hu p12 a3
    let p14 := of_not_ne (fun hu => k41 hu p0 p13)
    let p15 := fun hu => k262 p14 hu
    let p16 := fun hu => k87 a3 hu
    let p17 := of_not_ne (fun hu => k49 p15 hu p16)
    let p18 := fun hu => k218 hu p17
    let p19 := fun hu => k155 hu p14
    let p20 := fun hu => k289 hu
    let p21 := of_not_ne (fun hu => k19 p19 p20 hu)
    let p22 := fun hu => k154 p21 hu
    let p23 := of_not_ne (fun hu => k32 hu p18 p22)
    let p24 := fun hu => k64 hu p23
    let p25 := fun hu => k146 hu p21
    let p26 := of_not_ne (fun hu => k16 p10 hu p25)
    let p27 := fun hu => k61 hu p26
    let p28 := of_not_ne (fun hu => k2 p24 p27 hu)
    let p29 := fun hu => k281 hu p3
    let p30 := fun hu => k306 hu
    let p31 := fun hu => k81 a3 hu
    let p32 := of_not_ne (fun hu => k28 hu p30 p31)
    let p33 := fun hu => k201 p32 hu
    let p34 := fun hu => k167 p8 hu
    let p35 := fun hu => k300 hu
    let p36 := of_not_ne (fun hu => k56 hu p34 p35)
    let p37 := fun hu => k242 hu p36
    let p38 := fun hu => k307 hu
    let p39 := of_not_ne (fun hu => k37 p37 p38 hu)
    let p40 := fun hu => k137 hu p39
    let p41 := of_not_ne (fun hu => k336 p33 p14 p40 hu a1)
    let p42 := fun hu => k279 p41 hu
    let p43 := of_not_ne (fun hu => k58 p29 p42 hu)
    k68 p28 p43
  have k355 : c 31 ≠ 1 → c 11 ≠ 1 → c 2 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k297 hu
    let p1 := fun hu => k353 hu a0 a2
    let p2 := of_not_ne (fun hu => k41 hu p0 p1)
    let p3 := fun hu => k155 hu p2
    let p4 := fun hu => k289 hu
    let p5 := of_not_ne (fun hu => k19 p3 p4 hu)
    let p6 := fun hu => k146 hu p5
    let p7 := of_not_ne (fun hu => k16 hu a1 p6)
    let p8 := fun hu => k147 p7 hu
    let p9 := fun hu => k306 hu
    let p10 := fun hu => k81 a2 hu
    let p11 := of_not_ne (fun hu => k28 hu p9 p10)
    let p12 := fun hu => k201 p11 hu
    let p13 := fun hu => k262 p2 hu
    let p14 := fun hu => k87 a2 hu
    let p15 := of_not_ne (fun hu => k49 p13 hu p14)
    let p16 := fun hu => k255 hu p15
    let p17 := of_not_ne (fun hu => k40 p12 p16 hu)
    let p18 := fun hu => k248 hu p17
    k38 p8 a0 p18
  have k356 : c 48 = 0 → c 9 ≠ 2 → c 22 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k131 hu a2
    let p1 := fun hu => k138 hu a0
    let p2 := of_not_ne (fun hu => k12 p1 hu a1)
    let p3 := fun hu => k126 hu p2
    let p4 := of_not_ne (fun hu => k11 p0 p3 hu)
    let p5 := fun hu => k170 hu a0
    let p6 := fun hu => k214 a2 hu
    let p7 := fun hu => k351 hu
    let p8 := of_not_ne (fun hu => k59 p6 hu p7)
    let p9 := fun hu => k173 hu p8
    let p10 := of_not_ne (fun hu => k23 p5 p9 hu)
    k130 p4 p10
  have k357 : c 48 = 2 → c 21 ≠ 2 → c 43 ≠ 0 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k224 hu a0
    let p1 := of_not_ne (fun hu => k33 hu a3 p0)
    let p2 := fun hu => k204 hu p1
    let p3 := fun hu => k277 hu a0
    let p4 := of_not_ne (fun hu => k50 a2 hu p3)
    let p5 := fun hu => k207 hu p4
    k29 p2 p5 a1
  have k358 : c 11 = 0 → c 22 = 0 → c 2 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k208 a1 hu
    let p1 := fun hu => k309 hu
    let p2 := fun hu => k297 hu
    let p3 := fun hu => k145 a0 hu
    let p4 := fun hu => k289 hu
    let p5 := of_not_ne (fun hu => k19 p3 p4 hu)
    let p6 := fun hu => k156 p5 hu
    let p7 := of_not_ne (fun hu => k41 hu p2 p6)
    let p8 := fun hu => k306 hu
    let p9 := fun hu => k81 a2 hu
    let p10 := of_not_ne (fun hu => k28 hu p8 p9)
    let p11 := fun hu => k201 p10 hu
    let p12 := fun hu => k17 a0 hu
    let p13 := of_not_ne (fun hu => k355 hu p12 a2)
    let p14 := fun hu => k247 p13 hu
    let p15 := of_not_ne (fun hu => k40 p11 p14 hu)
    let p16 := fun hu => k259 p15 hu
    let p17 := of_not_ne (fun hu => k322 p7 a2 hu p16)
    let p18 := fun hu => k182 p17 hu
    let p19 := fun hu => k308 hu
    let p20 := fun hu => k253 p15 hu
    let p21 := of_not_ne (fun hu => k44 hu p19 p20)
    let p22 := fun hu => k269 p21 hu
    let p23 := fun hu => k150 a0 hu
    let p24 := fun hu => k351 hu
    let p25 := of_not_ne (fun hu => k59 p23 hu p24)
    let p26 := fun hu => k226 hu p25
    let p27 := fun hu => k357 hu p18 p22 p26
    let p28 := of_not_ne (fun hu => k57 hu p1 p27)
    let p29 := of_not_ne (fun hu => k356 p28 hu a1)
    let p30 := fun hu => k135 p29 hu
    let p31 := of_not_ne (fun hu => k35 p0 hu p30)
    let p32 := fun hu => k236 p31 hu
    let p33 := fun hu => k84 a2 hu
    let p34 := of_not_ne (fun hu => k45 hu p32 p33)
    let p35 := fun hu => k196 hu p34
    let p36 := fun hu => k262 p7 hu
    let p37 := fun hu => k87 a2 hu
    let p38 := of_not_ne (fun hu => k49 p36 hu p37)
    let p39 := fun hu => k199 hu p38
    let p40 := fun hu => k307 hu
    let p41 := fun hu => k137 p29 hu
    let p42 := of_not_ne (fun hu => k37 hu p40 p41)
    let p43 := fun hu => k231 hu p42
    let p44 := fun hu => k229 hu p31
    let p45 := of_not_ne (fun hu => k34 p43 p44 hu)
    let p46 := fun hu => k193 hu p45
    k27 p35 p39 p46
  have k359 : c 9 = 2 → c 35 ≠ 2 → c 28 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k296 hu
    let p1 := fun hu => k307 hu
    let p2 := fun hu => k137 a0 hu
    let p3 := of_not_ne (fun hu => k37 hu p1 p2)
    let p4 := fun hu => k231 hu p3
    let p5 := fun hu => k135 a0 hu
    let p6 := of_not_ne (fun hu => k35 a2 hu p5)
    let p7 := fun hu => k229 hu p6
    let p8 := of_not_ne (fun hu => k34 p4 p7 hu)
    let p9 := fun hu => k112 hu p8
    let p10 := of_not_ne (fun hu => k9 hu p0 p9)
    let p11 := fun hu => k113 p10 hu
    let p12 := fun hu => k236 p6 hu
    let p13 := of_not_ne (fun hu => k45 hu p12 a3)
    let p14 := fun hu => k196 hu p13
    let p15 := fun hu => k193 hu p8
    let p16 := of_not_ne (fun hu => k27 p14 hu p15)
    let p17 := fun hu => k194 p16 hu
    k42 p11 p17 a1
  have k360 : c 22 = 0 → c 2 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k214 a0 hu
    let p1 := fun hu => k351 hu
    let p2 := of_not_ne (fun hu => k59 p0 hu p1)
    let p3 := fun hu => k282 hu p2
    let p4 := fun hu => k106 hu p2
    let p5 := fun hu => k289 hu
    let p6 := fun hu => k358 hu a0 a1
    let p7 := fun hu => k151 hu p2
    let p8 := of_not_ne (fun hu => k16 p6 p7 hu)
    let p9 := fun hu => k146 p8 hu
    let p10 := of_not_ne (fun hu => k19 hu p5 p9)
    let p11 := fun hu => k115 hu p10
    let p12 := of_not_ne (fun hu => k355 hu p7 a1)
    let p13 := fun hu => k121 hu p12
    let p14 := of_not_ne (fun hu => k10 p11 p13 hu)
    let p15 := fun hu => k124 p14 hu
    let p16 := fun hu => k208 a0 hu
    let p17 := fun hu => k84 a1 hu
    let p18 := fun hu => k359 hu p15 p16 p17
    let p19 := fun hu => k356 hu p18 a0
    let p20 := fun hu => k309 hu
    let p21 := of_not_ne (fun hu => k57 p19 p20 hu)
    let p22 := fun hu => k308 hu
    let p23 := fun hu => k306 hu
    let p24 := fun hu => k81 a1 hu
    let p25 := of_not_ne (fun hu => k28 hu p23 p24)
    let p26 := fun hu => k201 p25 hu
    let p27 := fun hu => k247 p12 hu
    let p28 := of_not_ne (fun hu => k40 p26 p27 hu)
    let p29 := fun hu => k253 p28 hu
    let p30 := of_not_ne (fun hu => k44 hu p22 p29)
    let p31 := fun hu => k269 p30 hu
    let p32 := fun hu => k226 hu p2
    let p33 := of_not_ne (fun hu => k357 p21 hu p31 p32)
    let p34 := fun hu => k101 hu p33
    let p35 := of_not_ne (fun hu => k8 hu p4 p34)
    let p36 := fun hu => k102 p35 hu
    let p37 := fun hu => k183 hu p30
    let p38 := fun hu => k182 hu p33
    let p39 := of_not_ne (fun hu => k25 p37 hu p38)
    let p40 := fun hu => k189 p39 hu
    let p41 := of_not_ne (fun hu => k54 p36 p40 hu)
    let p42 := fun hu => k280 p41 hu
    let p43 := of_not_ne (fun hu => k58 hu p3 p42)
    let p44 := fun hu => k67 hu p43
    let p45 := fun hu => k153 p10 hu
    let p46 := fun hu => k222 hu p41
    let p47 := of_not_ne (fun hu => k32 p45 hu p46)
    let p48 := fun hu => k65 hu p47
    let p49 := fun hu => k62 hu p8
    k2 p44 p48 p49
  have k361 : c 24 ≠ 1 → c 46 ≠ 1 → c 43 ≠ 0 → c 0 ≠ 2 → c 23 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k224 hu a5
    let p1 := of_not_ne (fun hu => k33 hu a0 p0)
    let p2 := fun hu => k225 p1 hu
    let p3 := fun hu => k345 a1 hu
    let p4 := of_not_ne (fun hu => k59 p2 hu p3)
    let p5 := fun hu => k282 hu p4
    let p6 := fun hu => k106 hu p4
    let p7 := of_not_ne (fun hu => k357 a5 hu a2 a0)
    let p8 := fun hu => k101 hu p7
    let p9 := of_not_ne (fun hu => k8 hu p6 p8)
    let p10 := fun hu => k102 p9 hu
    let p11 := of_not_ne (fun hu => k54 p10 a1 hu)
    let p12 := fun hu => k280 p11 hu
    let p13 := of_not_ne (fun hu => k58 hu p5 p12)
    let p14 := fun hu => k67 hu p13
    let p15 := fun hu => k222 hu p11
    let p16 := of_not_ne (fun hu => k32 a4 hu p15)
    let p17 := fun hu => k65 hu p16
    k2 p14 p17 a3
  have k362 : c 22 = 2 → c 8 ≠ 1 → c 28 ≠ 0 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k132 hu a0
    let p1 := of_not_ne (fun hu => k11 hu a1 p0)
    let p2 := fun hu => k125 p1 hu
    let p3 := fun hu => k210 a0 hu
    let p4 := of_not_ne (fun hu => k35 a2 hu p3)
    let p5 := fun hu => k134 hu p4
    k12 p2 p5 a3
  have k363 : c 22 ≠ 2 → c 17 ≠ 0 → c 2 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k360 hu a2
    let p1 := fun hu => k354 hu a0 a1 a2
    k30 p0 p1 a0
  have k364 : c 28 ≠ 0 → c 48 = 2 → c 22 = 2 → c 2 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k289 hu
    let p1 := fun hu => k308 hu
    let p2 := fun hu => k306 hu
    let p3 := fun hu => k81 a3 hu
    let p4 := of_not_ne (fun hu => k28 hu p2 p3)
    let p5 := fun hu => k201 p4 hu
    let p6 := fun hu => k140 hu a1
    let p7 := of_not_ne (fun hu => k362 a2 hu a0 p6)
    let p8 := fun hu => k129 p7 hu
    let p9 := fun hu => k171 hu a1
    let p10 := of_not_ne (fun hu => k23 hu p8 p9)
    let p11 := fun hu => k172 p10 hu
    let p12 := fun hu => k216 a2 hu
    let p13 := of_not_ne (fun hu => k59 p11 hu p12)
    let p14 := fun hu => k151 hu p13
    let p15 := of_not_ne (fun hu => k355 hu p14 a3)
    let p16 := fun hu => k247 p15 hu
    let p17 := of_not_ne (fun hu => k40 p5 p16 hu)
    let p18 := fun hu => k253 p17 hu
    let p19 := of_not_ne (fun hu => k44 hu p1 p18)
    let p20 := fun hu => k269 p19 hu
    let p21 := fun hu => k226 hu p13
    let p22 := of_not_ne (fun hu => k357 a1 hu p20 p21)
    let p23 := fun hu => k182 hu p22
    let p24 := fun hu => k259 p17 hu
    let p25 := of_not_ne (fun hu => k324 a3 p23 p24 hu)
    let p26 := fun hu => k146 p25 hu
    let p27 := of_not_ne (fun hu => k19 hu p0 p26)
    let p28 := fun hu => k183 hu p19
    let p29 := of_not_ne (fun hu => k25 p28 hu p23)
    let p30 := fun hu => k189 p29 hu
    let p31 := fun hu => k210 a2 hu
    let p32 := of_not_ne (fun hu => k35 a0 hu p31)
    let p33 := of_not_ne (fun hu => k312 p32 hu p6)
    let p34 := fun hu => k158 hu p33
    let p35 := fun hu => k160 hu p13
    let p36 := of_not_ne (fun hu => k20 p34 p35 hu)
    let p37 := fun hu => k63 hu p36
    let p38 := of_not_ne (fun hu => k361 p21 p30 p20 p37 hu a1)
    k153 p27 p38
  have k365 : c 48 = 2 → c 22 = 2 → c 2 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k297 hu
    let p1 := of_not_ne (fun hu => k364 hu a0 a1 a2)
    let p2 := fun hu => k235 p1 hu
    let p3 := fun hu => k84 a2 hu
    let p4 := of_not_ne (fun hu => k45 p2 hu p3)
    let p5 := fun hu => k267 hu p4
    let p6 := fun hu => k213 a1 hu
    let p7 := of_not_ne (fun hu => k43 hu p5 p6)
    let p8 := fun hu => k78 hu p7
    let p9 := fun hu => k71 hu a2
    let p10 := of_not_ne (fun hu => k3 p8 hu p9)
    let p11 := fun hu => k76 p10 hu
    let p12 := fun hu => k353 hu p11 a2
    let p13 := of_not_ne (fun hu => k41 hu p0 p12)
    let p14 := fun hu => k262 p13 hu
    let p15 := fun hu => k87 a2 hu
    let p16 := of_not_ne (fun hu => k49 p14 hu p15)
    let p17 := fun hu => k218 hu p16
    let p18 := fun hu => k155 hu p13
    let p19 := fun hu => k289 hu
    let p20 := of_not_ne (fun hu => k19 p18 p19 hu)
    let p21 := fun hu => k154 p20 hu
    let p22 := of_not_ne (fun hu => k32 hu p17 p21)
    let p23 := fun hu => k64 hu p22
    let p24 := of_not_ne (fun hu => k355 p11 hu a2)
    let p25 := fun hu => k61 hu p24
    let p26 := of_not_ne (fun hu => k2 p23 p25 hu)
    let p27 := fun hu => k133 hu p1
    let p28 := fun hu => k140 hu a0
    let p29 := of_not_ne (fun hu => k12 p27 hu p28)
    let p30 := fun hu => k126 hu p29
    let p31 := fun hu => k132 hu a1
    let p32 := of_not_ne (fun hu => k11 hu p30 p31)
    let p33 := fun hu => k128 p32 hu
    let p34 := fun hu => k171 hu a0
    let p35 := of_not_ne (fun hu => k23 p33 hu p34)
    let p36 := fun hu => k173 p35 hu
    let p37 := fun hu => k216 a1 hu
    let p38 := of_not_ne (fun hu => k59 hu p36 p37)
    let p39 := fun hu => k281 hu p38
    let p40 := fun hu => k5 hu a2
    let p41 := fun hu => k18 p24 hu
    let p42 := of_not_ne (fun hu => k343 p16 p21 p40 hu p41)
    let p43 := fun hu => k279 p42 hu
    let p44 := of_not_ne (fun hu => k58 p39 p43 hu)
    k68 p26 p44
  have k366 : c 31 ≠ 1 → c 2 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k297 hu
    let p1 := fun hu => k353 hu a0 a1
    let p2 := of_not_ne (fun hu => k41 hu p0 p1)
    let p3 := fun hu => k262 p2 hu
    let p4 := fun hu => k87 a1 hu
    let p5 := of_not_ne (fun hu => k49 p3 hu p4)
    let p6 := fun hu => k218 hu p5
    let p7 := fun hu => k155 hu p2
    let p8 := fun hu => k289 hu
    let p9 := of_not_ne (fun hu => k19 p7 p8 hu)
    let p10 := fun hu => k154 p9 hu
    let p11 := of_not_ne (fun hu => k32 hu p6 p10)
    let p12 := fun hu => k64 hu p11
    let p13 := of_not_ne (fun hu => k355 a0 hu a1)
    let p14 := fun hu => k61 hu p13
    let p15 := of_not_ne (fun hu => k2 p12 p14 hu)
    let p16 := fun hu => k151 p13 hu
    let p17 := fun hu => k351 hu
    let p18 := of_not_ne (fun hu => k59 hu p16 p17)
    let p19 := fun hu => k281 hu p18
    let p20 := fun hu => k5 hu a1
    let p21 := fun hu => k18 p13 hu
    let p22 := of_not_ne (fun hu => k343 p5 p10 p20 hu p21)
    let p23 := fun hu => k279 p22 hu
    let p24 := of_not_ne (fun hu => k58 p19 p23 hu)
    k68 p15 p24
  have k367 : c 22 = 2 → c 2 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k297 hu
    let p1 := fun hu => k309 hu
    let p2 := fun hu => k365 hu a0 a1
    let p3 := of_not_ne (fun hu => k57 hu p1 p2)
    let p4 := fun hu => k138 hu p3
    let p5 := of_not_ne (fun hu => k366 hu a1)
    let p6 := fun hu => k76 hu p5
    let p7 := fun hu => k71 hu a1
    let p8 := of_not_ne (fun hu => k3 hu p6 p7)
    let p9 := fun hu => k78 p8 hu
    let p10 := fun hu => k213 a0 hu
    let p11 := of_not_ne (fun hu => k43 p9 hu p10)
    let p12 := fun hu => k267 p11 hu
    let p13 := fun hu => k84 a1 hu
    let p14 := of_not_ne (fun hu => k45 hu p12 p13)
    let p15 := fun hu => k235 hu p14
    let p16 := fun hu => k210 a0 hu
    let p17 := of_not_ne (fun hu => k35 p15 hu p16)
    let p18 := fun hu => k134 hu p17
    let p19 := of_not_ne (fun hu => k12 p4 p18 hu)
    let p20 := of_not_ne (fun hu => k359 p19 hu p15 p13)
    let p21 := fun hu => k261 hu p20
    let p22 := of_not_ne (fun hu => k41 hu p0 p21)
    let p23 := fun hu => k262 p22 hu
    let p24 := fun hu => k196 hu p14
    let p25 := fun hu => k195 hu p20
    let p26 := of_not_ne (fun hu => k27 p24 hu p25)
    let p27 := fun hu => k199 p26 hu
    let p28 := fun hu => k87 a1 hu
    k49 p23 p27 p28
  have k368 : c 2 = 2 → False := fun a0 =>
    let p0 := fun hu => k367 hu a0
    let p1 := of_not_ne (fun hu => k363 p0 hu a0)
    let p2 := fun hu => k178 p1 hu
    let p3 := of_not_ne (fun hu => k366 hu a0)
    let p4 := fun hu => k244 p3 hu
    let p5 := of_not_ne (fun hu => k39 p2 p4 hu)
    let p6 := fun hu => k76 hu p3
    let p7 := fun hu => k71 hu a0
    let p8 := of_not_ne (fun hu => k3 hu p6 p7)
    let p9 := fun hu => k78 p8 hu
    let p10 := fun hu => k360 hu a0
    let p11 := of_not_ne (fun hu => k30 p10 hu p0)
    let p12 := fun hu => k212 p11 hu
    let p13 := of_not_ne (fun hu => k43 p9 p12 hu)
    k251 p5 p13
  have k369 : c 21 = 0 → c 5 ≠ 1 → c 18 ≠ 2 → c 46 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k180 hu a0
    let p1 := of_not_ne (fun hu => k25 p0 hu a2)
    let p2 := fun hu => k189 p1 hu
    let p3 := fun hu => k100 hu a0
    let p4 := of_not_ne (fun hu => k8 p3 a1 hu)
    let p5 := fun hu => k104 p4 hu
    k54 a3 p2 p5
  have k370 : c 22 ≠ 2 → c 9 ≠ 2 → c 22 ≠ 1 → c 34 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k30 hu a2 a0)
    let p1 := fun hu => k175 hu p0
    let p2 := of_not_ne (fun hu => k320 hu a3 p1 a1 a0)
    k360 p0 p2
  have k371 : c 28 = 1 → c 9 ≠ 2 → c 38 ≠ 0 → c 35 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k312 a0 hu a1)
    let p1 := fun hu => k236 a0 hu
    let p2 := of_not_ne (fun hu => k45 a2 p1 hu)
    let p3 := fun hu => k197 hu p2
    k310 p0 p3 a3
  have k372 : c 43 = 0 → c 41 ≠ 2 → c 34 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k240 hu a0
    let p1 := fun hu => k307 hu
    let p2 := of_not_ne (fun hu => k37 p0 p1 hu)
    let p3 := fun hu => k137 hu p2
    let p4 := fun hu => k262 a2 hu
    let p5 := of_not_ne (fun hu => k49 p4 hu a1)
    let p6 := fun hu => k86 hu p5
    let p7 := fun hu => k368 hu
    let p8 := of_not_ne (fun hu => k4 hu p6 p7)
    let p9 := fun hu => k82 p8 hu
    let p10 := fun hu => k260 a2 hu
    let p11 := fun hu => k371 hu p3 p9 p10
    let p12 := fun hu => k69 hu p8
    let p13 := fun hu => k317 hu a2
    let p14 := fun hu => k311 hu p13 p7
    let p15 := of_not_ne (fun hu => k3 p12 p14 hu)
    let p16 := of_not_ne (fun hu => k329 p15 p6 hu a1)
    let p17 := fun hu => k148 hu p16
    let p18 := fun hu => k155 hu a2
    let p19 := fun hu => k289 hu
    let p20 := of_not_ne (fun hu => k19 p18 p19 hu)
    let p21 := fun hu => k146 hu p20
    let p22 := of_not_ne (fun hu => k16 hu p17 p21)
    let p23 := fun hu => k150 p22 hu
    let p24 := fun hu => k351 hu
    let p25 := of_not_ne (fun hu => k59 p23 hu p24)
    let p26 := fun hu => k215 hu p25
    let p27 := of_not_ne (fun hu => k370 hu p3 p26 a2)
    let p28 := fun hu => k210 p27 hu
    let p29 := of_not_ne (fun hu => k35 hu p11 p28)
    let p30 := fun hu => k133 hu p29
    let p31 := fun hu => k173 hu p25
    let p32 := fun hu => k276 a0 hu
    let p33 := fun hu => k309 hu
    let p34 := of_not_ne (fun hu => k57 p32 p33 hu)
    let p35 := fun hu => k171 hu p34
    let p36 := of_not_ne (fun hu => k23 hu p31 p35)
    let p37 := fun hu => k128 hu p36
    let p38 := fun hu => k132 hu p27
    let p39 := of_not_ne (fun hu => k11 p37 hu p38)
    let p40 := fun hu => k126 p39 hu
    k12 p30 p40 p3
  have k373 : c 41 ≠ 2 → c 34 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k262 a1 hu
    let p1 := of_not_ne (fun hu => k49 p0 hu a0)
    let p2 := fun hu => k86 hu p1
    let p3 := fun hu => k368 hu
    let p4 := of_not_ne (fun hu => k4 hu p2 p3)
    let p5 := fun hu => k69 hu p4
    let p6 := fun hu => k317 hu a1
    let p7 := fun hu => k311 hu p6 p3
    let p8 := of_not_ne (fun hu => k3 p5 p7 hu)
    let p9 := of_not_ne (fun hu => k329 p8 p2 hu a0)
    let p10 := fun hu => k148 hu p9
    let p11 := fun hu => k155 hu a1
    let p12 := fun hu => k289 hu
    let p13 := of_not_ne (fun hu => k19 p11 p12 hu)
    let p14 := fun hu => k146 hu p13
    let p15 := of_not_ne (fun hu => k16 hu p10 p14)
    let p16 := fun hu => k150 p15 hu
    let p17 := fun hu => k351 hu
    let p18 := of_not_ne (fun hu => k59 p16 hu p17)
    let p19 := fun hu => k226 hu p18
    let p20 := fun hu => k106 hu p18
    let p21 := fun hu => k255 hu p1
    let p22 := fun hu => k80 p4 hu
    let p23 := fun hu => k306 hu
    let p24 := of_not_ne (fun hu => k28 p22 p23 hu)
    let p25 := fun hu => k202 p24 hu
    let p26 := of_not_ne (fun hu => k40 hu p21 p25)
    let p27 := fun hu => k252 p26 hu
    let p28 := fun hu => k308 hu
    let p29 := of_not_ne (fun hu => k44 p27 p28 hu)
    let p30 := fun hu => k184 hu p29
    let p31 := fun hu => k218 hu p1
    let p32 := fun hu => k154 p13 hu
    let p33 := of_not_ne (fun hu => k32 hu p31 p32)
    let p34 := fun hu => k220 p33 hu
    let p35 := fun hu => k369 hu p20 p30 p34
    let p36 := fun hu => k372 hu a0 a1
    let p37 := fun hu => k270 p29 hu
    let p38 := of_not_ne (fun hu => k50 p36 hu p37)
    let p39 := fun hu => k207 hu p38
    let p40 := of_not_ne (fun hu => k29 p35 p39 hu)
    let p41 := fun hu => k206 p40 hu
    let p42 := of_not_ne (fun hu => k33 hu p19 p41)
    let p43 := fun hu => k223 p42 hu
    let p44 := fun hu => k309 hu
    let p45 := of_not_ne (fun hu => k57 p43 p44 hu)
    let p46 := fun hu => k140 hu p45
    let p47 := fun hu => k82 p4 hu
    let p48 := fun hu => k260 a1 hu
    let p49 := fun hu => k371 hu p46 p47 p48
    let p50 := fun hu => k215 hu p18
    let p51 := of_not_ne (fun hu => k370 hu p46 p50 a1)
    let p52 := fun hu => k210 p51 hu
    let p53 := of_not_ne (fun hu => k35 hu p49 p52)
    let p54 := fun hu => k133 hu p53
    let p55 := fun hu => k173 hu p18
    let p56 := fun hu => k171 hu p45
    let p57 := of_not_ne (fun hu => k23 hu p55 p56)
    let p58 := fun hu => k128 hu p57
    let p59 := fun hu => k132 hu p51
    let p60 := of_not_ne (fun hu => k11 p58 hu p59)
    let p61 := fun hu => k126 p60 hu
    k12 p54 p61 p46
  have k374 : c 1 ≠ 0 → c 31 ≠ 1 → c 34 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k317 hu a2
    let p1 := fun hu => k366 a1 hu
    let p2 := fun hu => k313 hu a1 a0 p1
    let p3 := fun hu => k155 hu a2
    let p4 := fun hu => k289 hu
    let p5 := of_not_ne (fun hu => k19 p3 p4 hu)
    let p6 := fun hu => k116 hu p5
    let p7 := of_not_ne (fun hu => k10 p2 hu p6)
    let p8 := fun hu => k118 p7 hu
    let p9 := fun hu => k311 hu p0 p1
    let p10 := of_not_ne (fun hu => k3 a0 p9 hu)
    let p11 := fun hu => k74 p10 hu
    k21 p0 p8 p11
  have k375 : c 50 = 0 → c 22 = 2 → c 34 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k168 hu a0
    let p1 := fun hu => k150 hu a0
    let p2 := fun hu => k155 hu a2
    let p3 := fun hu => k289 hu
    let p4 := of_not_ne (fun hu => k19 p2 p3 hu)
    let p5 := fun hu => k146 hu p4
    let p6 := of_not_ne (fun hu => k16 p1 hu p5)
    let p7 := fun hu => k148 p6 hu
    let p8 := of_not_ne (fun hu => k374 hu p7 a2)
    let p9 := fun hu => k78 p8 hu
    let p10 := fun hu => k213 a1 hu
    let p11 := of_not_ne (fun hu => k43 p9 hu p10)
    let p12 := fun hu => k250 hu p11
    let p13 := fun hu => k75 p8 hu
    let p14 := of_not_ne (fun hu => k38 p13 p7 hu)
    let p15 := fun hu => k245 p14 hu
    let p16 := of_not_ne (fun hu => k39 hu p12 p15)
    let p17 := fun hu => k178 hu p16
    let p18 := fun hu => k177 hu a1
    let p19 := of_not_ne (fun hu => k24 p17 hu p18)
    let p20 := fun hu => k165 hu p19
    let p21 := fun hu => k95 hu p16
    let p22 := fun hu => k89 hu p6
    let p23 := of_not_ne (fun hu => k6 p21 p22 hu)
    let p24 := fun hu => k94 p23 hu
    k22 p0 p20 p24
  have k376 : c 46 = 0 → c 0 ≠ 0 → c 49 ≠ 1 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k220 hu a0
    let p1 := of_not_ne (fun hu => k32 p0 hu a3)
    let p2 := fun hu => k65 hu p1
    let p3 := fun hu => k278 a0 hu
    let p4 := of_not_ne (fun hu => k58 p3 a2 hu)
    let p5 := fun hu => k68 hu p4
    k2 a1 p2 p5
  have k377 : c 18 ≠ 2 → c 46 ≠ 0 → c 21 ≠ 2 → c 43 ≠ 0 → c 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k369 hu a4 a0 a1
    let p1 := of_not_ne (fun hu => k29 p0 hu a2)
    let p2 := fun hu => k181 hu p1
    let p3 := of_not_ne (fun hu => k25 hu p2 a0)
    let p4 := fun hu => k183 p3 hu
    let p5 := fun hu => k308 hu
    let p6 := fun hu => k207 p1 hu
    let p7 := of_not_ne (fun hu => k50 a3 p6 hu)
    let p8 := fun hu => k270 hu p7
    k44 p4 p5 p8
  have k378 : c 18 = 2 → c 34 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k26 hu a0
    let p1 := fun hu => k187 a0 hu
    let p2 := fun hu => k330 hu p0 p1
    let p3 := fun hu => k264 a1 hu
    let p4 := of_not_ne (fun hu => k51 p3 hu p1)
    let p5 := fun hu => k258 hu p4
    let p6 := of_not_ne (fun hu => k373 hu a1)
    let p7 := fun hu => k256 hu p6
    k40 p2 p5 p7
  have k379 : c 21 = 2 → c 5 ≠ 1 → c 8 ≠ 1 → c 9 ≠ 2 → c 34 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k101 hu a0
    let p1 := of_not_ne (fun hu => k8 hu a1 p0)
    let p2 := fun hu => k105 p1 hu
    let p3 := fun hu => k351 hu
    let p4 := of_not_ne (fun hu => k59 p2 hu p3)
    let p5 := fun hu => k215 hu p4
    let p6 := of_not_ne (fun hu => k370 hu a3 p5 a4)
    let p7 := fun hu => k132 hu p6
    let p8 := of_not_ne (fun hu => k11 hu a2 p7)
    let p9 := fun hu => k128 p8 hu
    let p10 := fun hu => k173 hu p4
    let p11 := fun hu => k226 hu p4
    let p12 := fun hu => k206 a0 hu
    let p13 := of_not_ne (fun hu => k33 hu p11 p12)
    let p14 := fun hu => k223 p13 hu
    let p15 := fun hu => k309 hu
    let p16 := of_not_ne (fun hu => k57 p14 p15 hu)
    let p17 := fun hu => k171 hu p16
    k23 p9 p10 p17
  have k380 : c 5 ≠ 1 → c 46 ≠ 0 → c 8 ≠ 1 → c 9 ≠ 2 → c 34 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k378 hu a4
    let p1 := fun hu => k369 hu a0 p0 a1
    let p2 := fun hu => k379 hu a0 a2 a3 a4
    let p3 := of_not_ne (fun hu => k29 p1 hu p2)
    let p4 := fun hu => k205 p3 hu
    let p5 := of_not_ne (fun hu => k377 p0 a1 p2 hu a0)
    let p6 := fun hu => k276 p5 hu
    let p7 := fun hu => k309 hu
    let p8 := of_not_ne (fun hu => k57 p6 p7 hu)
    let p9 := fun hu => k224 hu p8
    let p10 := of_not_ne (fun hu => k33 hu p4 p9)
    let p11 := fun hu => k225 p10 hu
    let p12 := fun hu => k351 hu
    let p13 := of_not_ne (fun hu => k59 p11 hu p12)
    let p14 := fun hu => k173 hu p13
    let p15 := fun hu => k171 hu p8
    let p16 := of_not_ne (fun hu => k23 hu p14 p15)
    let p17 := fun hu => k128 hu p16
    let p18 := fun hu => k215 hu p13
    let p19 := of_not_ne (fun hu => k370 hu a3 p18 a4)
    let p20 := fun hu => k132 hu p19
    k11 p17 a2 p20
  have k381 : c 50 = 0 → c 22 ≠ 0 → c 38 ≠ 0 → c 34 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k150 hu a0
    let p1 := fun hu => k155 hu a3
    let p2 := fun hu => k289 hu
    let p3 := of_not_ne (fun hu => k19 p1 p2 hu)
    let p4 := fun hu => k146 hu p3
    let p5 := of_not_ne (fun hu => k16 p0 hu p4)
    let p6 := fun hu => k148 p5 hu
    let p7 := of_not_ne (fun hu => k374 hu p6 a3)
    let p8 := fun hu => k69 p7 hu
    let p9 := fun hu => k368 hu
    let p10 := of_not_ne (fun hu => k4 p8 hu p9)
    let p11 := fun hu => k83 p10 hu
    let p12 := fun hu => k78 p7 hu
    let p13 := fun hu => k375 a0 hu a3
    let p14 := of_not_ne (fun hu => k30 a1 hu p13)
    let p15 := fun hu => k212 p14 hu
    let p16 := of_not_ne (fun hu => k43 p12 p15 hu)
    let p17 := fun hu => k268 p16 hu
    k45 a2 p11 p17
  have k382 : c 28 = 0 → c 9 ≠ 2 → c 34 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k208 hu a0
    let p1 := fun hu => k235 a0 hu
    let p2 := fun hu => k381 hu p0 p1 a2
    let p3 := fun hu => k351 hu
    let p4 := of_not_ne (fun hu => k59 p2 hu p3)
    let p5 := fun hu => k106 hu p4
    let p6 := fun hu => k133 hu a0
    let p7 := of_not_ne (fun hu => k12 p6 hu a1)
    let p8 := fun hu => k126 hu p7
    let p9 := of_not_ne (fun hu => k380 p5 hu p8 a1 a2)
    let p10 := fun hu => k151 hu p4
    let p11 := fun hu => k155 hu a2
    let p12 := fun hu => k289 hu
    let p13 := of_not_ne (fun hu => k19 p11 p12 hu)
    let p14 := fun hu => k146 hu p13
    let p15 := of_not_ne (fun hu => k16 hu p10 p14)
    let p16 := fun hu => k60 hu p15
    let p17 := fun hu => k282 hu p4
    let p18 := fun hu => k154 p13 hu
    k376 p9 p16 p17 p18
  have k383 : c 9 ≠ 2 → c 34 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k382 hu a0 a1
    let p1 := of_not_ne (fun hu => k373 hu a1)
    let p2 := fun hu => k200 hu p1
    let p3 := fun hu => k260 a1 hu
    let p4 := fun hu => k310 hu p2 p3
    let p5 := fun hu => k312 hu p4 a0
    let p6 := of_not_ne (fun hu => k35 p0 p5 hu)
    let p7 := fun hu => k210 hu p6
    let p8 := of_not_ne (fun hu => k370 p7 a0 hu a1)
    let p9 := fun hu => k31 hu p8
    let p10 := fun hu => k315 hu p5 p4 p2
    let p11 := fun hu => k381 hu p9 p10 a1
    let p12 := fun hu => k215 p8 hu
    let p13 := fun hu => k351 hu
    k59 p11 p12 p13
  have k384 : c 50 = 0 → c 34 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k214 hu a0
    let p1 := of_not_ne (fun hu => k381 a0 p0 hu a1)
    let p2 := fun hu => k375 a0 hu a1
    let p3 := of_not_ne (fun hu => k30 p0 hu p2)
    let p4 := fun hu => k209 p3 hu
    let p5 := of_not_ne (fun hu => k373 hu a1)
    let p6 := fun hu => k200 hu p5
    let p7 := fun hu => k260 a1 hu
    let p8 := fun hu => k310 hu p6 p7
    k315 p1 p4 p8 p6
  have k385 : c 34 = 0 → False := fun a0 =>
    let p0 := fun hu => k378 hu a0
    let p1 := fun hu => k384 hu a0
    let p2 := fun hu => k351 hu
    let p3 := of_not_ne (fun hu => k59 p1 hu p2)
    let p4 := fun hu => k151 hu p3
    let p5 := fun hu => k155 hu a0
    let p6 := fun hu => k289 hu
    let p7 := of_not_ne (fun hu => k19 p5 p6 hu)
    let p8 := fun hu => k146 hu p7
    let p9 := of_not_ne (fun hu => k16 hu p4 p8)
    let p10 := fun hu => k60 hu p9
    let p11 := fun hu => k282 hu p3
    let p12 := fun hu => k154 p7 hu
    let p13 := fun hu => k376 hu p10 p11 p12
    let p14 := fun hu => k307 hu
    let p15 := of_not_ne (fun hu => k383 hu a0)
    let p16 := fun hu => k137 p15 hu
    let p17 := of_not_ne (fun hu => k37 hu p14 p16)
    let p18 := fun hu => k240 p17 hu
    let p19 := fun hu => k106 hu p3
    let p20 := of_not_ne (fun hu => k377 p0 p13 hu p18 p19)
    let p21 := fun hu => k309 hu
    let p22 := fun hu => k140 p15 hu
    let p23 := of_not_ne (fun hu => k57 hu p21 p22)
    let p24 := fun hu => k223 hu p23
    let p25 := fun hu => k226 hu p3
    let p26 := of_not_ne (fun hu => k33 p24 p25 hu)
    k206 p20 p26
  have k386 : c 34 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k385 hu
    let p1 := fun hu => k297 hu
    k41 p0 p1 a0
  have k387 : c 12 = 2 → False := fun a0 =>
    let p0 := fun hu => k156 a0 hu
    k386 p0
  have k388 : c 35 = 2 → False := fun a0 =>
    let p0 := fun hu => k261 hu a0
    k386 p0
  have k389 : c 41 = 2 → False := fun a0 =>
    let p0 := fun hu => k263 hu a0
    k386 p0
  have k390 : c 44 = 2 → False := fun a0 =>
    let p0 := fun hu => k265 hu a0
    k386 p0
  have k391 : c 14 = 2 → False := fun a0 =>
    let p0 := fun hu => k323 a0 hu
    k386 p0
  have k392 : c 12 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k289 hu
    let p1 := fun hu => k387 hu
    k19 a0 p0 p1
  have k393 : c 7 = 0 → False := fun a0 =>
    let p0 := fun hu => k115 a0 hu
    k392 p0
  have k394 : c 11 = 0 → False := fun a0 =>
    let p0 := fun hu => k145 a0 hu
    k392 p0
  have k395 : c 23 = 0 → False := fun a0 =>
    let p0 := fun hu => k153 hu a0
    k392 p0
  have k396 : c 23 = 1 → c 46 ≠ 0 → c 50 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k65 hu a0
    let p1 := fun hu => k394 hu
    let p2 := fun hu => k151 hu a2
    let p3 := of_not_ne (fun hu => k16 p1 p2 hu)
    let p4 := fun hu => k62 hu p3
    let p5 := of_not_ne (fun hu => k2 hu p0 p4)
    let p6 := fun hu => k282 hu a2
    let p7 := fun hu => k221 a0 hu
    let p8 := of_not_ne (fun hu => k54 a1 p7 hu)
    let p9 := fun hu => k280 p8 hu
    let p10 := of_not_ne (fun hu => k58 hu p6 p9)
    k67 p5 p10
  have k397 : c 18 = 0 → c 33 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k185 a0 hu
    let p1 := fun hu => k390 hu
    let p2 := of_not_ne (fun hu => k51 p0 hu p1)
    let p3 := fun hu => k258 hu p2
    let p4 := fun hu => k183 a0 hu
    let p5 := fun hu => k308 hu
    let p6 := of_not_ne (fun hu => k44 p4 p5 hu)
    let p7 := fun hu => k253 hu p6
    k40 a1 p3 p7
  have k398 : c 18 = 2 → c 48 = 2 → c 24 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k308 hu
    let p1 := fun hu => k184 a0 hu
    let p2 := of_not_ne (fun hu => k44 hu p0 p1)
    let p3 := fun hu => k182 a0 hu
    let p4 := of_not_ne (fun hu => k357 a1 p3 hu a2)
    k269 p2 p4
  have k399 : c 48 = 2 → c 18 ≠ 0 → c 50 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k395 hu
    let p1 := fun hu => k106 hu a2
    let p2 := fun hu => k226 hu a2
    let p3 := fun hu => k224 hu a0
    let p4 := of_not_ne (fun hu => k33 hu p2 p3)
    let p5 := fun hu => k204 hu p4
    let p6 := fun hu => k398 hu a0 p2
    let p7 := of_not_ne (fun hu => k25 a1 hu p6)
    let p8 := fun hu => k181 p7 hu
    let p9 := of_not_ne (fun hu => k29 p5 p8 hu)
    let p10 := fun hu => k101 hu p9
    let p11 := of_not_ne (fun hu => k8 hu p1 p10)
    let p12 := fun hu => k102 p11 hu
    let p13 := fun hu => k396 hu p12 a2
    let p14 := of_not_ne (fun hu => k32 p0 p13 hu)
    let p15 := fun hu => k189 p7 hu
    let p16 := of_not_ne (fun hu => k54 p12 p15 hu)
    k222 p14 p16
  have k400 : c 38 = 0 → c 50 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k309 hu
    let p1 := fun hu => k82 hu a0
    let p2 := fun hu => k368 hu
    let p3 := of_not_ne (fun hu => k4 p1 hu p2)
    let p4 := fun hu => k86 p3 hu
    let p5 := fun hu => k389 hu
    let p6 := of_not_ne (fun hu => k49 hu p4 p5)
    let p7 := fun hu => k254 hu p6
    let p8 := fun hu => k397 hu p7
    let p9 := fun hu => k399 hu p8 a1
    let p10 := of_not_ne (fun hu => k57 hu p0 p9)
    let p11 := fun hu => k388 hu
    let p12 := fun hu => k235 hu a0
    let p13 := fun hu => k46 a0 hu
    let p14 := fun hu => k359 hu p11 p12 p13
    let p15 := fun hu => k356 p10 p14 hu
    let p16 := fun hu => k215 hu a1
    let p17 := of_not_ne (fun hu => k30 p15 p16 hu)
    let p18 := fun hu => k138 hu p10
    let p19 := of_not_ne (fun hu => k12 p18 hu p14)
    let p20 := fun hu => k126 hu p19
    k362 p17 p20 p12 p14
  have k401 : c 41 = 0 → c 9 ≠ 0 → c 38 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k198 hu a0
    let p1 := fun hu => k85 hu a0
    let p2 := fun hu => k368 hu
    let p3 := of_not_ne (fun hu => k4 p1 hu p2)
    let p4 := fun hu => k83 p3 hu
    let p5 := of_not_ne (fun hu => k45 a2 p4 hu)
    let p6 := fun hu => k197 hu p5
    let p7 := of_not_ne (fun hu => k27 p0 hu p6)
    let p8 := fun hu => k192 p7 hu
    let p9 := fun hu => k194 p7 hu
    let p10 := fun hu => k388 hu
    let p11 := of_not_ne (fun hu => k42 hu p9 p10)
    let p12 := fun hu => k113 hu p11
    let p13 := fun hu => k296 hu
    let p14 := of_not_ne (fun hu => k9 p12 p13 hu)
    let p15 := fun hu => k112 p14 hu
    let p16 := of_not_ne (fun hu => k34 hu p8 p15)
    let p17 := fun hu => k228 p16 hu
    let p18 := fun hu => k237 hu p5
    let p19 := of_not_ne (fun hu => k35 p17 hu p18)
    let p20 := fun hu => k134 hu p19
    let p21 := fun hu => k231 p16 hu
    let p22 := fun hu => k307 hu
    let p23 := of_not_ne (fun hu => k37 p21 p22 hu)
    let p24 := fun hu => k137 hu p23
    k12 a1 p20 p24
  have k402 : c 18 ≠ 0 → c 50 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k309 hu
    let p1 := fun hu => k399 hu a0 a1
    let p2 := of_not_ne (fun hu => k57 hu p0 p1)
    let p3 := fun hu => k138 hu p2
    let p4 := fun hu => k400 hu a1
    let p5 := fun hu => k401 hu p3 p4
    let p6 := fun hu => k389 hu
    let p7 := of_not_ne (fun hu => k49 p5 hu p6)
    let p8 := fun hu => k86 hu p7
    let p9 := fun hu => k368 hu
    let p10 := of_not_ne (fun hu => k4 hu p8 p9)
    let p11 := fun hu => k80 p10 hu
    let p12 := fun hu => k306 hu
    let p13 := fun hu => k390 hu
    let p14 := fun hu => k330 hu a0 p13
    let p15 := fun hu => k255 hu p7
    let p16 := of_not_ne (fun hu => k40 p14 p15 hu)
    let p17 := fun hu => k202 hu p16
    k28 p11 p12 p17
  have k403 : c 48 = 0 → c 50 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k402 hu a1)
    let p1 := fun hu => k26 p0 hu
    let p2 := fun hu => k188 p0 hu
    let p3 := fun hu => k223 hu a0
    let p4 := fun hu => k226 hu a1
    let p5 := of_not_ne (fun hu => k33 p3 p4 hu)
    let p6 := fun hu => k206 hu p5
    let p7 := fun hu => k276 hu a0
    let p8 := fun hu => k106 hu a1
    k377 p1 p2 p6 p7 p8
  have k404 : c 9 = 1 → c 50 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k400 hu a1
    let p1 := fun hu => k215 hu a1
    let p2 := fun hu => k173 hu a1
    let p3 := fun hu => k403 hu a1
    let p4 := fun hu => k139 a0 hu
    let p5 := of_not_ne (fun hu => k57 p3 p4 hu)
    let p6 := fun hu => k171 hu p5
    let p7 := of_not_ne (fun hu => k23 hu p2 p6)
    let p8 := fun hu => k128 hu p7
    let p9 := fun hu => k126 hu a0
    let p10 := of_not_ne (fun hu => k11 p8 p9 hu)
    let p11 := fun hu => k132 p10 hu
    let p12 := of_not_ne (fun hu => k30 hu p1 p11)
    let p13 := fun hu => k211 p12 hu
    let p14 := fun hu => k13 hu a0
    let p15 := fun hu => k401 hu p14 p0
    let p16 := fun hu => k389 hu
    let p17 := of_not_ne (fun hu => k49 p15 hu p16)
    let p18 := fun hu => k86 hu p17
    let p19 := fun hu => k368 hu
    let p20 := of_not_ne (fun hu => k4 hu p18 p19)
    let p21 := fun hu => k69 hu p20
    let p22 := of_not_ne (fun hu => k402 hu a1)
    let p23 := of_not_ne (fun hu => k397 p22 hu)
    let p24 := fun hu => k246 hu p23
    let p25 := fun hu => k394 hu
    let p26 := fun hu => k151 hu a1
    let p27 := of_not_ne (fun hu => k16 p25 p26 hu)
    let p28 := fun hu => k149 p27 hu
    let p29 := of_not_ne (fun hu => k38 p24 hu p28)
    let p30 := fun hu => k76 hu p29
    let p31 := of_not_ne (fun hu => k3 p21 p30 hu)
    let p32 := fun hu => k79 p31 hu
    let p33 := of_not_ne (fun hu => k43 p13 hu p32)
    let p34 := fun hu => k267 p33 hu
    let p35 := fun hu => k208 p12 hu
    let p36 := fun hu => k134 a0 hu
    let p37 := of_not_ne (fun hu => k35 p35 p36 hu)
    let p38 := fun hu => k237 p37 hu
    k45 p0 p34 p38
  have k405 : c 38 = 1 → c 50 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k215 hu a1
    let p1 := fun hu => k404 hu a1
    let p2 := fun hu => k403 hu a1
    let p3 := fun hu => k309 hu
    let p4 := of_not_ne (fun hu => k57 p2 p3 hu)
    let p5 := fun hu => k140 hu p4
    let p6 := of_not_ne (fun hu => k12 hu p1 p5)
    let p7 := fun hu => k133 p6 hu
    let p8 := fun hu => k236 hu a0
    let p9 := of_not_ne (fun hu => k35 p7 p8 hu)
    let p10 := fun hu => k210 hu p9
    let p11 := of_not_ne (fun hu => k30 hu p0 p10)
    let p12 := fun hu => k211 p11 hu
    let p13 := fun hu => k267 hu a0
    let p14 := fun hu => k83 hu a0
    let p15 := fun hu => k368 hu
    let p16 := of_not_ne (fun hu => k4 hu p14 p15)
    let p17 := fun hu => k69 hu p16
    let p18 := of_not_ne (fun hu => k402 hu a1)
    let p19 := of_not_ne (fun hu => k397 p18 hu)
    let p20 := fun hu => k246 hu p19
    let p21 := fun hu => k394 hu
    let p22 := fun hu => k151 hu a1
    let p23 := of_not_ne (fun hu => k16 p21 p22 hu)
    let p24 := fun hu => k149 p23 hu
    let p25 := of_not_ne (fun hu => k38 p20 hu p24)
    let p26 := fun hu => k76 hu p25
    let p27 := of_not_ne (fun hu => k3 p17 p26 hu)
    let p28 := fun hu => k79 p27 hu
    k43 p12 p13 p28
  have k406 : c 50 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k402 hu a0)
    let p1 := of_not_ne (fun hu => k397 p0 hu)
    let p2 := fun hu => k254 p1 hu
    let p3 := fun hu => k389 hu
    let p4 := of_not_ne (fun hu => k49 p2 hu p3)
    let p5 := fun hu => k199 hu p4
    let p6 := fun hu => k400 hu a0
    let p7 := fun hu => k405 hu a0
    let p8 := of_not_ne (fun hu => k45 p6 p7 hu)
    let p9 := fun hu => k197 hu p8
    let p10 := of_not_ne (fun hu => k27 hu p5 p9)
    let p11 := fun hu => k404 hu a0
    let p12 := fun hu => k403 hu a0
    let p13 := fun hu => k309 hu
    let p14 := of_not_ne (fun hu => k57 p12 p13 hu)
    let p15 := fun hu => k140 hu p14
    let p16 := of_not_ne (fun hu => k12 hu p11 p15)
    let p17 := fun hu => k133 p16 hu
    let p18 := fun hu => k237 hu p8
    let p19 := of_not_ne (fun hu => k35 p17 hu p18)
    let p20 := of_not_ne (fun hu => k312 p19 hu p15)
    k191 p10 p20
  have k407 : c 50 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k406 hu
    let p1 := fun hu => k351 hu
    k59 a0 p0 p1
  have k408 : c 5 = 0 → False := fun a0 =>
    let p0 := fun hu => k105 a0 hu
    k407 p0
  have k409 : c 15 = 0 → False := fun a0 =>
    let p0 := fun hu => k168 a0 hu
    k407 p0
  have k410 : c 16 = 0 → False := fun a0 =>
    let p0 := fun hu => k172 a0 hu
    k407 p0
  have k411 : c 22 = 0 → False := fun a0 =>
    let p0 := fun hu => k214 a0 hu
    k407 p0
  have k412 : c 24 = 0 → False := fun a0 =>
    let p0 := fun hu => k225 a0 hu
    k407 p0
  have k413 : c 9 = 0 → c 22 = 2 → c 28 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k410 hu
    let p1 := fun hu => k14 a0 hu
    let p2 := of_not_ne (fun hu => k362 a1 hu a2 p1)
    let p3 := fun hu => k129 p2 hu
    let p4 := fun hu => k138 a0 hu
    let p5 := fun hu => k309 hu
    let p6 := of_not_ne (fun hu => k57 p4 p5 hu)
    let p7 := fun hu => k171 hu p6
    k23 p0 p3 p7
  have k414 : c 28 = 1 → c 28 ≠ 0 → c 38 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k411 hu
    let p1 := fun hu => k209 hu a0
    let p2 := of_not_ne (fun hu => k30 p0 p1 hu)
    let p3 := fun hu => k413 hu p2 a1
    let p4 := fun hu => k401 hu p3 a2
    let p5 := fun hu => k389 hu
    let p6 := of_not_ne (fun hu => k49 p4 hu p5)
    let p7 := fun hu => k255 hu p6
    let p8 := fun hu => k86 hu p6
    let p9 := fun hu => k368 hu
    let p10 := of_not_ne (fun hu => k4 hu p8 p9)
    let p11 := fun hu => k80 p10 hu
    let p12 := fun hu => k306 hu
    let p13 := of_not_ne (fun hu => k28 p11 p12 hu)
    let p14 := fun hu => k202 p13 hu
    let p15 := of_not_ne (fun hu => k40 hu p7 p14)
    let p16 := fun hu => k390 hu
    let p17 := of_not_ne (fun hu => k330 p15 hu p16)
    let p18 := of_not_ne (fun hu => k386 hu)
    let p19 := of_not_ne (fun hu => k339 p10 p18 hu)
    let p20 := fun hu => k55 hu p19
    let p21 := fun hu => k408 hu
    let p22 := fun hu => k103 hu p19
    let p23 := of_not_ne (fun hu => k8 p21 p22 hu)
    let p24 := fun hu => k101 p23 hu
    let p25 := fun hu => k307 hu
    let p26 := fun hu => k134 hu a0
    let p27 := of_not_ne (fun hu => k12 p3 p26 hu)
    let p28 := fun hu => k137 p27 hu
    let p29 := of_not_ne (fun hu => k37 hu p25 p28)
    let p30 := fun hu => k240 p29 hu
    let p31 := of_not_ne (fun hu => k377 hu p20 p24 p30 p22)
    k26 p17 p31
  have k415 : c 2 = 0 → False := fun a0 =>
    let p0 := fun hu => k412 hu
    let p1 := fun hu => k85 a0 hu
    let p2 := fun hu => k389 hu
    let p3 := of_not_ne (fun hu => k49 p1 hu p2)
    let p4 := fun hu => k255 hu p3
    let p5 := fun hu => k80 a0 hu
    let p6 := fun hu => k306 hu
    let p7 := of_not_ne (fun hu => k28 p5 p6 hu)
    let p8 := fun hu => k202 p7 hu
    let p9 := of_not_ne (fun hu => k40 hu p4 p8)
    let p10 := fun hu => k390 hu
    let p11 := of_not_ne (fun hu => k330 p9 hu p10)
    let p12 := fun hu => k180 p11 hu
    let p13 := fun hu => k408 hu
    let p14 := of_not_ne (fun hu => k386 hu)
    let p15 := of_not_ne (fun hu => k339 a0 p14 hu)
    let p16 := fun hu => k103 hu p15
    let p17 := of_not_ne (fun hu => k8 p13 p16 hu)
    let p18 := fun hu => k101 p17 hu
    let p19 := of_not_ne (fun hu => k29 p12 hu p18)
    let p20 := fun hu => k205 p19 hu
    let p21 := of_not_ne (fun hu => k33 p0 p20 hu)
    let p22 := fun hu => k26 p11 hu
    let p23 := fun hu => k55 hu p15
    let p24 := of_not_ne (fun hu => k377 p22 p23 p18 hu p16)
    let p25 := fun hu => k276 p24 hu
    let p26 := fun hu => k309 hu
    let p27 := of_not_ne (fun hu => k57 p25 p26 hu)
    k224 p21 p27
  have k416 : c 2 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k415 hu
    let p1 := fun hu => k368 hu
    k4 p0 a0 p1
  have k417 : c 38 = 1 → False := fun a0 =>
    let p0 := fun hu => k83 hu a0
    k416 p0
  have k418 : c 41 = 1 → False := fun a0 =>
    let p0 := fun hu => k86 hu a0
    k416 p0
  have k419 : c 41 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k418 hu
    let p1 := fun hu => k389 hu
    k49 a0 p0 p1
  have k420 : c 38 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k419 hu)
    let p1 := of_not_ne (fun hu => k401 p0 hu a0)
    let p2 := fun hu => k133 p1 hu
    let p3 := fun hu => k414 hu p2 a0
    let p4 := fun hu => k417 hu
    let p5 := of_not_ne (fun hu => k45 a0 p4 hu)
    let p6 := fun hu => k237 hu p5
    k35 p2 p3 p6
  have k421 : c 38 = 2 → False := fun a0 =>
    let p0 := fun hu => k46 hu a0
    k420 p0
  have k422 : c 28 = 0 → False := fun a0 =>
    let p0 := fun hu => k133 hu a0
    let p1 := fun hu => k235 a0 hu
    let p2 := fun hu => k401 hu p0 p1
    k419 p2
  have k423 : c 36 = 0 → False := fun a0 =>
    let p0 := fun hu => k266 a0 hu
    k420 p0
  have k424 : c 9 = 2 → False := fun a0 =>
    let p0 := fun hu => k388 hu
    let p1 := fun hu => k422 hu
    let p2 := fun hu => k421 hu
    k359 a0 p0 p1 p2
  have k425 : c 22 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k409 hu
    let p1 := of_not_ne (fun hu => k416 hu)
    let p2 := fun hu => k393 hu
    let p3 := fun hu => k391 hu
    let p4 := fun hu => k389 hu
    let p5 := fun hu => k388 hu
    let p6 := fun hu => k411 hu
    let p7 := of_not_ne (fun hu => k30 p6 hu a0)
    let p8 := fun hu => k176 hu p7
    let p9 := of_not_ne (fun hu => k340 p1 hu p2 p3 p4 p5 p8 a0)
    let p10 := fun hu => k394 hu
    let p11 := fun hu => k423 hu
    let p12 := fun hu => k212 p7 hu
    let p13 := of_not_ne (fun hu => k43 p11 p12 hu)
    let p14 := fun hu => k251 hu p13
    let p15 := of_not_ne (fun hu => k352 p9 hu p10 p14)
    let p16 := fun hu => k93 p15 hu
    let p17 := of_not_ne (fun hu => k22 p0 p16 hu)
    let p18 := fun hu => k244 p9 hu
    let p19 := of_not_ne (fun hu => k39 hu p18 p14)
    let p20 := fun hu => k178 hu p19
    let p21 := of_not_ne (fun hu => k24 p20 p8 hu)
    k166 p17 p21
  have k426 : c 28 = 2 → False := fun a0 =>
    let p0 := fun hu => k210 hu a0
    k425 p0
  have k427 : c 9 = 0 → False := fun a0 =>
    let p0 := fun hu => k133 a0 hu
    let p1 := fun hu => k413 a0 hu p0
    k425 p1
  have k428 : c 8 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k427 hu
    let p1 := fun hu => k424 hu
    let p2 := of_not_ne (fun hu => k12 p0 hu p1)
    let p3 := fun hu => k422 hu
    let p4 := fun hu => k426 hu
    let p5 := of_not_ne (fun hu => k35 p3 hu p4)
    k134 p2 p5
  have k429 : c 9 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k427 hu
    let p1 := fun hu => k424 hu
    k12 p0 a0 p1
  have k430 : False := 
    let p0 := of_not_ne (fun hu => k428 hu)
    let p1 := of_not_ne (fun hu => k429 hu)
    k126 p0 p1
  exact k430
