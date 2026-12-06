import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27801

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

end PEqualNP.Outside.L_lib_27801

open PEqualNP.Outside.L_lib_27801 in
theorem PEqualNP.Outside.L_lib_27801 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 19), (0, 34), (0, 38), (0, 43), (1, 5), (1, 33), (1, 36), (2, 20), (2, 21), (2, 41), (2, 44), (3, 5), (3, 9), (3, 14), (3, 37), (4, 20), (4, 29), (4, 43), (5, 12), (5, 30), (6, 31), (6, 33), (6, 47), (7, 8), (7, 13), (7, 23), (7, 24), (8, 18), (8, 27), (8, 28), (9, 22), (9, 42), (9, 49), (10, 15), (10, 33), (10, 46), (11, 21), (11, 28), (11, 29), (11, 53), (12, 14), (12, 33), (13, 19), (13, 34), (13, 48), (14, 35), (14, 49), (15, 21), (15, 29), (15, 44), (16, 26), (16, 27), (16, 33), (17, 22), (17, 26), (17, 31), (17, 48), (18, 32), (18, 45), (18, 51), (19, 25), (19, 52), (20, 33), (20, 47), (21, 50), (22, 40), (22, 52), (23, 28), (23, 29), (23, 34), (24, 26), (24, 27), (24, 48), (25, 35), (25, 43), (25, 49), (26, 39), (27, 32), (28, 51), (29, 46), (30, 36), (30, 37), (30, 53), (31, 39), (31, 40), (32, 33), (33, 35), (33, 38), (33, 39), (33, 43), (33, 44), (33, 45), (34, 46), (36, 45), (36, 51), (37, 42), (37, 50), (38, 46), (40, 42), (40, 47), (41, 42), (41, 47), (41, 50), (48, 52), (49, 52), (50, 53), (51, 53)] →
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
  let c : ℕ → Fin 3 := fun n => perm (col0 33) (col0 43) (col0 n)
  have h : ∀ e ∈ [(0, 19), (0, 34), (0, 38), (0, 43), (1, 5), (1, 33), (1, 36), (2, 20), (2, 21), (2, 41), (2, 44), (3, 5), (3, 9), (3, 14), (3, 37), (4, 20), (4, 29), (4, 43), (5, 12), (5, 30), (6, 31), (6, 33), (6, 47), (7, 8), (7, 13), (7, 23), (7, 24), (8, 18), (8, 27), (8, 28), (9, 22), (9, 42), (9, 49), (10, 15), (10, 33), (10, 46), (11, 21), (11, 28), (11, 29), (11, 53), (12, 14), (12, 33), (13, 19), (13, 34), (13, 48), (14, 35), (14, 49), (15, 21), (15, 29), (15, 44), (16, 26), (16, 27), (16, 33), (17, 22), (17, 26), (17, 31), (17, 48), (18, 32), (18, 45), (18, 51), (19, 25), (19, 52), (20, 33), (20, 47), (21, 50), (22, 40), (22, 52), (23, 28), (23, 29), (23, 34), (24, 26), (24, 27), (24, 48), (25, 35), (25, 43), (25, 49), (26, 39), (27, 32), (28, 51), (29, 46), (30, 36), (30, 37), (30, 53), (31, 39), (31, 40), (32, 33), (33, 35), (33, 38), (33, 39), (33, 43), (33, 44), (33, 45), (34, 46), (36, 45), (36, 51), (37, 42), (37, 50), (38, 46), (40, 42), (40, 47), (41, 42), (41, 47), (41, 50), (48, 52), (49, 52), (50, 53), (51, 53)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 33) (col0 43) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 33 = 0 := perm_left (col0 33) (col0 43)
  have cv0 : c 43 = 1 := perm_right (col0 33) (col0 43) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e106 := (peel h).1
  have k0 : c 33 ≠ 0 → False := fun h => h cu0
  have k1 : c 43 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 3 = 1 → c 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k9 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k10 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k11 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k12 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k13 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k14 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k15 : c 7 = 1 → c 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k16 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k17 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k18 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k19 : c 9 = 1 → c 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k20 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k21 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k22 : c 11 = 0 → c 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k23 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k24 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k25 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k26 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k27 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k28 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k30 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k31 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k32 : c 17 = 0 → c 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k33 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k34 : c 17 = 1 → c 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k35 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k36 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k37 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k38 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k39 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k40 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k41 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k42 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k43 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k44 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k45 : c 22 = 1 → c 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k46 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k47 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k48 : c 24 = 0 → c 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k49 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k50 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k51 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k52 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k54 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k55 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k56 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k58 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k59 : c 30 = 1 → c 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k60 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k61 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k62 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k63 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k64 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k65 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k66 : c 36 = 0 → c 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k67 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k68 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k69 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k70 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k71 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k72 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k73 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k74 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k75 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k76 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k77 : c 41 = 0 → c 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k78 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k79 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k80 : c 42 = 0 → c 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k81 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k82 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k83 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k84 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k85 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k86 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k87 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k88 : c 48 = 0 → c 48 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k89 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k90 : c 49 = 0 → c 49 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k91 : c 49 = 0 → c 49 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k92 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k93 : c 50 = 0 → c 50 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k94 : c 50 = 0 → c 50 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k95 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k96 : c 51 = 0 → c 51 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k97 : c 51 = 1 → c 51 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k98 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k99 : c 52 = 1 → c 52 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k100 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k101 : c 53 = 1 → c 53 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k102 : c 22 = 0 → c 52 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k103 : c 22 = 1 → c 52 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k104 : c 22 = 2 → c 52 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k105 : c 23 = 0 → c 28 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k106 : c 23 = 1 → c 28 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k107 : c 23 = 2 → c 28 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k108 : c 4 = 2 → c 20 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k109 : c 2 = 0 → c 41 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k110 : c 2 = 1 → c 41 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k111 : c 2 = 2 → c 41 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k112 : c 51 = 0 → c 53 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k113 : c 51 = 1 → c 53 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k114 : c 51 = 2 → c 53 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k115 : c 17 = 0 → c 31 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k116 : c 17 = 1 → c 31 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k117 : c 17 = 2 → c 31 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k118 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k119 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k120 : c 25 = 1 → c 43 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k121 : c 18 = 1 → c 45 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k122 : c 18 = 2 → c 45 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k123 : c 31 = 1 → c 39 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k124 : c 31 = 2 → c 39 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k125 : c 7 = 0 → c 24 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k126 : c 7 = 1 → c 24 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k127 : c 7 = 2 → c 24 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k128 : c 10 = 1 → c 15 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k129 : c 10 = 2 → c 15 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k130 : c 41 = 0 → c 47 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k131 : c 41 = 1 → c 47 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k132 : c 41 = 2 → c 47 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k133 : c 13 = 0 → c 19 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k134 : c 13 = 1 → c 19 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k135 : c 13 = 2 → c 19 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k136 : c 28 = 0 → c 51 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k137 : c 28 = 1 → c 51 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k138 : c 28 = 2 → c 51 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k139 : c 11 = 0 → c 28 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k140 : c 11 = 1 → c 28 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k141 : c 11 = 2 → c 28 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k142 : c 15 = 1 → c 44 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k143 : c 15 = 2 → c 44 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k144 : c 16 = 0 → c 33 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k145 : c 29 = 0 → c 46 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k146 : c 29 = 2 → c 46 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k147 : c 18 = 0 → c 51 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k148 : c 18 = 1 → c 51 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k149 : c 18 = 2 → c 51 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k150 : c 9 = 0 → c 49 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k151 : c 9 = 1 → c 49 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k152 : c 9 = 2 → c 49 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k153 : c 30 = 0 → c 36 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k154 : c 30 = 1 → c 36 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k155 : c 30 = 2 → c 36 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k156 : c 12 = 0 → c 33 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k157 : c 25 = 2 → c 35 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k158 : c 23 = 0 → c 29 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k159 : c 23 = 1 → c 29 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k160 : c 23 = 2 → c 29 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k161 : c 19 = 0 → c 25 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k162 : c 19 = 2 → c 25 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k163 : c 2 = 0 → c 21 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k164 : c 2 = 1 → c 21 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k165 : c 2 = 2 → c 21 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k166 : c 6 = 0 → c 33 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k167 : c 13 = 0 → c 48 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k168 : c 13 = 1 → c 48 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k169 : c 13 = 2 → c 48 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k170 : c 9 = 0 → c 22 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k171 : c 9 = 1 → c 22 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k172 : c 9 = 2 → c 22 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k173 : c 22 = 0 → c 40 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k174 : c 22 = 1 → c 40 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k175 : c 22 = 2 → c 40 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k176 : c 2 = 1 → c 44 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k177 : c 2 = 2 → c 44 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k178 : c 14 = 1 → c 35 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k179 : c 19 = 0 → c 52 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k180 : c 19 = 1 → c 52 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k181 : c 19 = 2 → c 52 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k182 : c 40 = 0 → c 47 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k183 : c 40 = 1 → c 47 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k184 : c 40 = 2 → c 47 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k185 : c 31 = 0 → c 40 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k186 : c 31 = 1 → c 40 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k187 : c 31 = 2 → c 40 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k188 : c 1 = 1 → c 36 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k189 : c 1 = 2 → c 36 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k190 : c 15 = 0 → c 21 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k191 : c 15 = 1 → c 21 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k192 : c 15 = 2 → c 21 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k193 : c 16 = 1 → c 26 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k194 : c 16 = 2 → c 26 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k195 : c 32 = 0 → c 33 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k196 : c 50 = 0 → c 53 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k197 : c 50 = 1 → c 53 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k198 : c 50 = 2 → c 53 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k199 : c 17 = 0 → c 48 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k200 : c 17 = 1 → c 48 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k201 : c 17 = 2 → c 48 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k202 : c 33 = 0 → c 44 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k203 : c 20 = 1 → c 47 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k204 : c 20 = 2 → c 47 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k205 : c 11 = 0 → c 21 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k206 : c 11 = 1 → c 21 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k207 : c 11 = 2 → c 21 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k208 : c 7 = 0 → c 8 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k209 : c 7 = 1 → c 8 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k210 : c 7 = 2 → c 8 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k211 : c 11 = 0 → c 53 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k212 : c 11 = 1 → c 53 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k213 : c 11 = 2 → c 53 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k214 : c 12 = 1 → c 14 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k215 : c 12 = 2 → c 14 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k216 : c 5 = 1 → c 12 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k217 : c 5 = 2 → c 12 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k218 : c 24 = 0 → c 26 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k219 : c 24 = 1 → c 26 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k220 : c 24 = 2 → c 26 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k221 : c 1 = 0 → c 33 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k222 : c 7 = 0 → c 13 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k223 : c 7 = 1 → c 13 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k224 : c 7 = 2 → c 13 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k225 : c 2 = 1 → c 20 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k226 : c 2 = 2 → c 20 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k227 : c 10 = 0 → c 33 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k228 : c 37 = 0 → c 50 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k229 : c 37 = 1 → c 50 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k230 : c 37 = 2 → c 50 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k231 : c 14 = 0 → c 49 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k232 : c 14 = 1 → c 49 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k233 : c 14 = 2 → c 49 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k234 : c 0 = 2 → c 38 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k235 : c 16 = 1 → c 27 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k236 : c 16 = 2 → c 27 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k237 : c 4 = 0 → c 29 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k238 : c 11 = 0 → c 29 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k239 : c 11 = 1 → c 29 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k240 : c 11 = 2 → c 29 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k241 : c 20 = 0 → c 33 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k242 : c 24 = 0 → c 48 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k243 : c 24 = 1 → c 48 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k244 : c 24 = 2 → c 48 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k245 : c 6 = 1 → c 47 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k246 : c 6 = 2 → c 47 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k247 : c 3 = 0 → c 9 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k248 : c 3 = 1 → c 9 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k249 : c 3 = 2 → c 9 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k250 : c 15 = 0 → c 29 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k251 : c 15 = 1 → c 29 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k252 : c 15 = 2 → c 29 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k253 : c 33 = 0 → c 39 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k254 : c 38 = 1 → c 46 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k255 : c 30 = 0 → c 53 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k256 : c 30 = 1 → c 53 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k257 : c 30 = 2 → c 53 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k258 : c 33 = 0 → c 38 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k259 : c 5 = 0 → c 30 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k260 : c 5 = 1 → c 30 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k261 : c 5 = 2 → c 30 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k262 : c 26 = 1 → c 39 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k263 : c 26 = 2 → c 39 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k264 : c 13 = 0 → c 34 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k265 : c 13 = 1 → c 34 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k266 : c 13 = 2 → c 34 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k267 : c 33 = 0 → c 45 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k268 : c 6 = 1 → c 31 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k269 : c 6 = 2 → c 31 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k270 : c 0 = 0 → c 19 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k271 : c 0 = 2 → c 19 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k272 : c 41 = 0 → c 50 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k273 : c 41 = 1 → c 50 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k274 : c 41 = 2 → c 50 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k275 : c 34 = 0 → c 46 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k276 : c 34 = 1 → c 46 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k277 : c 34 = 2 → c 46 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k278 : c 18 = 1 → c 32 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k279 : c 18 = 2 → c 32 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k280 : c 41 = 0 → c 42 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k281 : c 41 = 1 → c 42 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k282 : c 41 = 2 → c 42 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k283 : c 17 = 0 → c 22 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k284 : c 17 = 1 → c 22 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k285 : c 17 = 2 → c 22 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k286 : c 37 = 0 → c 42 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k287 : c 37 = 1 → c 42 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k288 : c 37 = 2 → c 42 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k289 : c 7 = 0 → c 23 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k290 : c 7 = 1 → c 23 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k291 : c 7 = 2 → c 23 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k292 : c 24 = 0 → c 27 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k293 : c 24 = 1 → c 27 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k294 : c 24 = 2 → c 27 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k295 : c 27 = 1 → c 32 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k296 : c 27 = 2 → c 32 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k297 : c 21 = 0 → c 50 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k298 : c 21 = 1 → c 50 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k299 : c 21 = 2 → c 50 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k300 : c 8 = 0 → c 28 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k301 : c 8 = 1 → c 28 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k302 : c 8 = 2 → c 28 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k303 : c 8 = 0 → c 18 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k304 : c 8 = 1 → c 18 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k305 : c 8 = 2 → c 18 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k306 : c 36 = 1 → c 45 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k307 : c 36 = 2 → c 45 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k308 : c 49 = 0 → c 52 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k309 : c 49 = 1 → c 52 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k310 : c 49 = 2 → c 52 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k311 : c 1 = 1 → c 5 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k312 : c 1 = 2 → c 5 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k313 : c 17 = 0 → c 26 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k314 : c 17 = 1 → c 26 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k315 : c 17 = 2 → c 26 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k316 : c 25 = 0 → c 49 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k317 : c 25 = 2 → c 49 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k318 : c 3 = 0 → c 5 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k319 : c 3 = 1 → c 5 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k320 : c 3 = 2 → c 5 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k321 : c 23 = 0 → c 34 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k322 : c 23 = 1 → c 34 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k323 : c 23 = 2 → c 34 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k324 : c 40 = 0 → c 42 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k325 : c 40 = 1 → c 42 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k326 : c 40 = 2 → c 42 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k327 : c 33 = 0 → c 35 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k328 : c 3 = 0 → c 14 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k329 : c 3 = 1 → c 14 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k330 : c 3 = 2 → c 14 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k331 : c 48 = 0 → c 52 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k332 : c 48 = 1 → c 52 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k333 : c 48 = 2 → c 52 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k334 : c 4 = 1 → c 43 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k335 : c 8 = 0 → c 27 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k336 : c 8 = 1 → c 27 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k337 : c 8 = 2 → c 27 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k338 : c 9 = 0 → c 42 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k339 : c 9 = 1 → c 42 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k340 : c 9 = 2 → c 42 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k341 : c 10 = 1 → c 46 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k342 : c 10 = 2 → c 46 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k343 : c 36 = 0 → c 51 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k344 : c 36 = 1 → c 51 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k345 : c 36 = 2 → c 51 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k346 : c 0 = 1 → c 43 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k347 : c 3 = 0 → c 37 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k348 : c 3 = 1 → c 37 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k349 : c 3 = 2 → c 37 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k350 : c 30 = 0 → c 37 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k351 : c 30 = 1 → c 37 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k352 : c 30 = 2 → c 37 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k353:c 25 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k120 a0 p0
  have k354:c 16 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k144 a0 p0
  have k355:c 12 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k156 a0 p0
  have k356:c 6 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k166 a0 p0
  have k357:c 32 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k195 a0 p0
  have k358:c 44 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k202 p0 a0
  have k359:c 1 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k221 a0 p0
  have k360:c 10 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k227 a0 p0
  have k361:c 20 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k241 a0 p0
  have k362:c 39 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k253 p0 a0
  have k363:c 38 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k258 p0 a0
  have k364:c 45 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k267 p0 a0
  have k365:c 35 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k327 p0 a0
  have k366:c 4 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k334 a0 p0
  have k367:c 0 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k346 a0 p0
  have k368:c 7 = 2 → c 34 ≠ 2 → c 23 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=nn (fun hu=>k25 hu a3 p0)
   let p2:=fun hu=>k264 p1 hu
   let p3:=fun hu=>k291 a0 hu
   let p4:=nn (fun hu=>k46 a2 hu p3)
   let p5:=fun hu=>k322 p4 hu
   k63 p2 p5 a1
  have k369:c 31 = 2 → c 26 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k117 hu a0
   let p1:=nn (fun hu=>k31 hu a2 p0)
   let p2:=fun hu=>k313 p1 hu
   let p3:=fun hu=>k362 hu
   let p4:=fun hu=>k124 a0 hu
   let p5:=nn (fun hu=>k73 p3 hu p4)
   let p6:=fun hu=>k262 hu p5
   k50 p2 p6 a1
  have k370:c 40 = 1 → c 42 ≠ 0 → c 9 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k44 hu p0 a3)
   let p2:=fun hu=>k170 hu p1
   let p3:=fun hu=>k325 a0 hu
   let p4:=nn (fun hu=>k79 a1 p3 hu)
   let p5:=fun hu=>k340 hu p4
   k18 p2 a2 p5
  have k371:c 47 = 2 → c 48 = 1 → c 9 ≠ 1 → c 50 = 1 → c 28 ≠ 1 → c 22 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k243 hu a1
   let p1:=fun hu=>k273 hu a3
   let p2:=fun hu=>k132 hu a0
   let p3:=nn (fun hu=>k76 hu p1 p2)
   let p4:=fun hu=>k280 p3 hu
   let p5:=fun hu=>k370 hu p4 a2 a5
   let p6:=fun hu=>k184 hu a0
   let p7:=nn (fun hu=>k74 hu p5 p6)
   let p8:=fun hu=>k185 hu p7
   let p9:=fun hu=>k356 hu
   let p10:=fun hu=>k246 hu a0
   let p11:=nn (fun hu=>k12 p9 hu p10)
   let p12:=fun hu=>k268 p11 hu
   let p13:=nn (fun hu=>k60 p8 p12 hu)
   let p14:=fun hu=>k200 hu a1
   let p15:=nn (fun hu=>k369 p13 hu p14)
   let p16:=fun hu=>k220 hu p15
   let p17:=nn (fun hu=>k47 hu p0 p16)
   let p18:=fun hu=>k125 hu p17
   let p19:=fun hu=>k298 hu a3
   let p20:=fun hu=>k109 hu p3
   let p21:=fun hu=>k361 hu
   let p22:=fun hu=>k204 hu a0
   let p23:=nn (fun hu=>k40 p21 hu p22)
   let p24:=fun hu=>k225 hu p23
   let p25:=nn (fun hu=>k4 p20 p24 hu)
   let p26:=fun hu=>k165 p25 hu
   let p27:=nn (fun hu=>k41 hu p19 p26)
   let p28:=fun hu=>k205 hu p27
   let p29:=nn (fun hu=>k21 p28 hu a6)
   let p30:=fun hu=>k239 p29 hu
   let p31:=fun hu=>k190 hu p27
   let p32:=fun hu=>k358 hu
   let p33:=fun hu=>k177 p25 hu
   let p34:=nn (fun hu=>k83 p32 hu p33)
   let p35:=fun hu=>k142 hu p34
   let p36:=nn (fun hu=>k29 p31 p35 hu)
   let p37:=fun hu=>k252 p36 hu
   let p38:=nn (fun hu=>k57 hu p30 p37)
   let p39:=fun hu=>k145 p38 hu
   let p40:=fun hu=>k360 hu
   let p41:=fun hu=>k129 hu p36
   let p42:=nn (fun hu=>k20 p40 hu p41)
   let p43:=fun hu=>k341 p42 hu
   let p44:=nn (fun hu=>k85 p39 p43 hu)
   let p45:=fun hu=>k277 hu p44
   let p46:=fun hu=>k158 hu p38
   let p47:=fun hu=>k168 hu a1
   let p48:=fun hu=>k368 hu p45 p46 p47
   let p49:=nn (fun hu=>k13 p18 hu p48)
   let p50:=fun hu=>k209 p49 hu
   let p51:=fun hu=>k292 p17 hu
   let p52:=fun hu=>k354 hu
   let p53:=fun hu=>k194 hu p15
   let p54:=nn (fun hu=>k30 p52 hu p53)
   let p55:=fun hu=>k235 p54 hu
   let p56:=nn (fun hu=>k53 p51 p55 hu)
   let p57:=fun hu=>k337 hu p56
   let p58:=nn (fun hu=>k16 hu p50 p57)
   let p59:=fun hu=>k300 p58 hu
   let p60:=fun hu=>k290 p49 hu
   let p61:=nn (fun hu=>k46 p46 p60 hu)
   let p62:=fun hu=>k107 p61 hu
   k54 p59 a4 p62
  have k372:c 24 = 0 → c 26 ≠ 2 → c 29 ≠ 0 → c 51 = 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k137 hu a3
   let p1:=fun hu=>k148 hu a3
   let p2:=fun hu=>k357 hu
   let p3:=fun hu=>k292 a0 hu
   let p4:=fun hu=>k354 hu
   let p5:=fun hu=>k218 a0 hu
   let p6:=nn (fun hu=>k50 p5 hu a1)
   let p7:=fun hu=>k193 hu p6
   let p8:=nn (fun hu=>k30 p4 p7 hu)
   let p9:=fun hu=>k236 p8 hu
   let p10:=nn (fun hu=>k53 p3 hu p9)
   let p11:=fun hu=>k295 p10 hu
   let p12:=nn (fun hu=>k62 p2 p11 hu)
   let p13:=fun hu=>k279 hu p12
   let p14:=nn (fun hu=>k35 hu p1 p13)
   let p15:=fun hu=>k303 hu p14
   let p16:=fun hu=>k336 hu p10
   let p17:=nn (fun hu=>k16 p15 p16 hu)
   let p18:=fun hu=>k302 p17 hu
   let p19:=nn (fun hu=>k54 hu p0 p18)
   let p20:=fun hu=>k139 hu p19
   let p21:=nn (fun hu=>k21 p20 hu a4)
   let p22:=fun hu=>k239 p21 hu
   let p23:=fun hu=>k105 hu p19
   let p24:=fun hu=>k125 hu a0
   let p25:=fun hu=>k210 hu p17
   let p26:=nn (fun hu=>k13 p24 hu p25)
   let p27:=fun hu=>k290 p26 hu
   let p28:=nn (fun hu=>k46 p23 p27 hu)
   let p29:=fun hu=>k160 p28 hu
   k57 a2 p22 p29
  have k373:c 23 = 2 → c 29 ≠ 0 → c 28 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k107 a0 hu
   let p1:=nn (fun hu=>k54 hu a2 p0)
   let p2:=fun hu=>k139 hu p1
   let p3:=fun hu=>k160 a0 hu
   let p4:=nn (fun hu=>k57 a1 hu p3)
   let p5:=fun hu=>k239 hu p4
   k21 p2 p5 a3
  have k374:c 8 = 0 → c 27 ≠ 2 → c 18 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k335 a0 hu
   let p2:=nn (fun hu=>k53 p1 hu a1)
   let p3:=fun hu=>k295 p2 hu
   let p4:=fun hu=>k303 a0 hu
   let p5:=nn (fun hu=>k35 p4 a2 hu)
   let p6:=fun hu=>k279 p5 hu
   k62 p0 p3 p6
  have k375:c 23 = 1 → c 7 ≠ 2 → c 29 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k322 a0 hu
   let p2:=fun hu=>k290 hu a0
   let p3:=nn (fun hu=>k13 hu p2 a1)
   let p4:=fun hu=>k222 p3 hu
   let p5:=nn (fun hu=>k25 p4 a3 hu)
   let p6:=fun hu=>k266 p5 hu
   let p7:=nn (fun hu=>k63 hu p1 p6)
   let p8:=fun hu=>k275 p7 hu
   let p9:=fun hu=>k159 a0 hu
   let p10:=nn (fun hu=>k57 a2 p9 hu)
   let p11:=fun hu=>k146 p10 hu
   let p12:=nn (fun hu=>k85 p8 hu p11)
   let p13:=fun hu=>k254 hu p12
   let p14:=fun hu=>k118 hu p7
   let p15:=fun hu=>k367 hu
   let p16:=nn (fun hu=>k2 p14 p15 hu)
   let p17:=fun hu=>k234 p16 hu
   k72 p0 p13 p17
  have k376:c 24 = 2 → c 23 ≠ 2 → c 29 ≠ 0 → c 13 ≠ 1 → c 51 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k294 a0 hu
   let p1:=fun hu=>k148 hu a4
   let p2:=fun hu=>k374 hu p0 p1
   let p3:=fun hu=>k127 hu a0
   let p4:=fun hu=>k375 hu p3 a2 a3
   let p5:=nn (fun hu=>k46 hu p4 a1)
   let p6:=fun hu=>k289 hu p5
   let p7:=nn (fun hu=>k13 p6 hu p3)
   let p8:=fun hu=>k209 p7 hu
   let p9:=fun hu=>k105 p5 hu
   let p10:=fun hu=>k137 hu a4
   let p11:=nn (fun hu=>k54 p9 p10 hu)
   let p12:=fun hu=>k302 hu p11
   k16 p2 p8 p12
  have k377:c 47 = 1 → c 48 = 1 → c 51 = 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 hu a1
   let p1:=fun hu=>k243 hu a1
   let p2:=fun hu=>k366 hu
   let p3:=fun hu=>k361 hu
   let p4:=fun hu=>k203 hu a0
   let p5:=nn (fun hu=>k40 p3 p4 hu)
   let p6:=fun hu=>k108 hu p5
   let p7:=nn (fun hu=>k7 hu p2 p6)
   let p8:=fun hu=>k237 p7 hu
   let p9:=fun hu=>k137 hu a2
   let p10:=fun hu=>k373 hu p8 p9 a3
   let p11:=fun hu=>k168 hu a1
   let p12:=fun hu=>k376 hu p10 p8 p11 a2
   let p13:=nn (fun hu=>k47 hu p1 p12)
   let p14:=nn (fun hu=>k372 p13 hu p8 a2 a3)
   let p15:=fun hu=>k315 hu p14
   let p16:=nn (fun hu=>k31 hu p0 p15)
   let p17:=fun hu=>k115 p16 hu
   let p18:=fun hu=>k362 hu
   let p19:=fun hu=>k263 p14 hu
   let p20:=nn (fun hu=>k73 p18 hu p19)
   let p21:=fun hu=>k123 hu p20
   let p22:=fun hu=>k356 hu
   let p23:=fun hu=>k245 hu a0
   let p24:=nn (fun hu=>k12 p22 p23 hu)
   let p25:=fun hu=>k269 p24 hu
   k60 p17 p21 p25
  have k378:c 26 = 2 → c 31 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k315 hu a0
   let p1:=nn (fun hu=>k31 hu a2 p0)
   let p2:=fun hu=>k115 p1 hu
   let p3:=fun hu=>k362 hu
   let p4:=fun hu=>k263 a0 hu
   let p5:=nn (fun hu=>k73 p3 hu p4)
   let p6:=fun hu=>k123 hu p5
   k60 p2 p6 a1
  have k379:c 24 = 0 → c 26 ≠ 2 → c 2 ≠ 2 → c 21 ≠ 1 → c 51 = 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k372 a0 a1 hu a4 a5)
   let p1:=fun hu=>k145 p0 hu
   let p2:=fun hu=>k360 hu
   let p3:=fun hu=>k250 hu p0
   let p4:=fun hu=>k361 hu
   let p5:=fun hu=>k237 hu p0
   let p6:=fun hu=>k366 hu
   let p7:=nn (fun hu=>k7 p5 p6 hu)
   let p8:=fun hu=>k108 p7 hu
   let p9:=nn (fun hu=>k40 p4 hu p8)
   let p10:=fun hu=>k225 hu p9
   let p11:=nn (fun hu=>k4 hu p10 a2)
   let p12:=fun hu=>k163 p11 hu
   let p13:=nn (fun hu=>k41 p12 a3 hu)
   let p14:=fun hu=>k192 hu p13
   let p15:=nn (fun hu=>k29 p3 hu p14)
   let p16:=fun hu=>k128 hu p15
   let p17:=nn (fun hu=>k20 p2 p16 hu)
   let p18:=fun hu=>k342 p17 hu
   let p19:=nn (fun hu=>k85 p1 hu p18)
   let p20:=fun hu=>k276 hu p19
   let p21:=fun hu=>k158 hu p0
   let p22:=fun hu=>k125 hu a0
   let p23:=fun hu=>k354 hu
   let p24:=fun hu=>k218 a0 hu
   let p25:=nn (fun hu=>k50 p24 hu a1)
   let p26:=fun hu=>k193 hu p25
   let p27:=nn (fun hu=>k30 p23 p26 hu)
   let p28:=fun hu=>k236 p27 hu
   let p29:=fun hu=>k148 hu a4
   let p30:=fun hu=>k374 hu p28 p29
   let p31:=fun hu=>k292 a0 hu
   let p32:=nn (fun hu=>k53 p31 hu p28)
   let p33:=fun hu=>k336 hu p32
   let p34:=nn (fun hu=>k16 p30 p33 hu)
   let p35:=fun hu=>k210 hu p34
   let p36:=nn (fun hu=>k13 p22 hu p35)
   let p37:=fun hu=>k290 p36 hu
   let p38:=nn (fun hu=>k46 p21 p37 hu)
   let p39:=fun hu=>k323 p38 hu
   let p40:=nn (fun hu=>k63 hu p20 p39)
   let p41:=fun hu=>k118 hu p40
   let p42:=fun hu=>k367 hu
   let p43:=fun hu=>k363 hu
   let p44:=fun hu=>k254 hu p19
   let p45:=nn (fun hu=>k72 p43 p44 hu)
   let p46:=fun hu=>k234 hu p45
   k2 p41 p42 p46
  have k380:c 29 = 0 → c 7 ≠ 2 → c 2 ≠ 2 → c 13 ≠ 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k367 hu
   let p1:=fun hu=>k363 hu
   let p2:=fun hu=>k145 a0 hu
   let p3:=fun hu=>k360 hu
   let p4:=fun hu=>k250 hu a0
   let p5:=fun hu=>k361 hu
   let p6:=fun hu=>k237 hu a0
   let p7:=fun hu=>k366 hu
   let p8:=nn (fun hu=>k7 p6 p7 hu)
   let p9:=fun hu=>k108 p8 hu
   let p10:=nn (fun hu=>k40 p5 hu p9)
   let p11:=fun hu=>k225 hu p10
   let p12:=nn (fun hu=>k4 hu p11 a2)
   let p13:=fun hu=>k163 p12 hu
   let p14:=nn (fun hu=>k41 p13 a4 hu)
   let p15:=fun hu=>k192 hu p14
   let p16:=nn (fun hu=>k29 p4 hu p15)
   let p17:=fun hu=>k128 hu p16
   let p18:=nn (fun hu=>k20 p3 p17 hu)
   let p19:=fun hu=>k342 p18 hu
   let p20:=nn (fun hu=>k85 p2 hu p19)
   let p21:=fun hu=>k254 hu p20
   let p22:=nn (fun hu=>k72 p1 p21 hu)
   let p23:=fun hu=>k234 hu p22
   let p24:=nn (fun hu=>k2 hu p0 p23)
   let p25:=fun hu=>k118 p24 hu
   let p26:=fun hu=>k276 hu p20
   let p27:=nn (fun hu=>k63 p25 p26 hu)
   let p28:=fun hu=>k266 hu p27
   let p29:=nn (fun hu=>k25 hu a3 p28)
   let p30:=fun hu=>k222 hu p29
   let p31:=fun hu=>k158 hu a0
   let p32:=fun hu=>k323 hu p27
   let p33:=nn (fun hu=>k46 p31 hu p32)
   let p34:=fun hu=>k290 hu p33
   k13 p30 p34 a1
  have k381:c 24 = 2 → c 2 ≠ 2 → c 13 ≠ 1 → c 21 ≠ 1 → c 51 = 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k127 hu a0
   let p1:=fun hu=>k380 hu p0 a1 a2 a3
   let p2:=fun hu=>k137 hu a4
   let p3:=fun hu=>k373 hu p1 p2 a5
   k376 a0 p3 p1 a2 a4
  have k382:c 48 = 1 → c 9 ≠ 1 → c 50 = 1 → c 51 = 1 → c 22 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k200 hu a0
   let p1:=fun hu=>k243 hu a0
   let p2:=fun hu=>k377 hu a0 a3 a5
   let p3:=fun hu=>k137 hu a3
   let p4:=fun hu=>k371 hu a0 a1 a2 p3 a4 a5
   let p5:=nn (fun hu=>k86 hu p2 p4)
   let p6:=fun hu=>k130 hu p5
   let p7:=fun hu=>k273 hu a2
   let p8:=nn (fun hu=>k76 p6 p7 hu)
   let p9:=fun hu=>k111 hu p8
   let p10:=fun hu=>k168 hu a0
   let p11:=fun hu=>k298 hu a2
   let p12:=fun hu=>k381 hu p9 p10 p11 a3 a5
   let p13:=nn (fun hu=>k47 hu p1 p12)
   let p14:=nn (fun hu=>k379 p13 hu p9 p11 a3 a5)
   let p15:=fun hu=>k315 hu p14
   let p16:=nn (fun hu=>k31 hu p0 p15)
   let p17:=fun hu=>k283 p16 hu
   let p18:=nn (fun hu=>k44 p17 hu a4)
   let p19:=fun hu=>k182 hu p5
   let p20:=nn (fun hu=>k378 p14 hu p0)
   let p21:=fun hu=>k187 p20 hu
   let p22:=nn (fun hu=>k74 p19 hu p21)
   k174 p18 p22
  have k383:c 13 ≠ 1 → c 2 ≠ 2 → c 7 ≠ 1 → c 13 ≠ 0 → c 21 ≠ 1 → c 28 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k25 a3 a0 hu)
   let p1:=fun hu=>k224 hu p0
   let p2:=nn (fun hu=>k13 hu a2 p1)
   let p3:=fun hu=>k289 p2 hu
   let p4:=fun hu=>k380 hu p1 a1 a0 a4
   let p5:=fun hu=>k375 hu p1 p4 a0
   let p6:=fun hu=>k373 hu p4 a5 a6
   k46 p3 p5 p6
  have k384:c 29 ≠ 0 → c 29 ≠ 2 → c 23 ≠ 0 → c 28 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k57 a0 hu a1)
   let p1:=fun hu=>k159 hu p0
   let p2:=fun hu=>k373 hu a0 a3 a4
   k46 a2 p1 p2
  have k385:c 2 ≠ 2 → c 7 ≠ 1 → c 13 ≠ 0 → c 21 ≠ 1 → c 28 ≠ 1 → c 19 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k383 hu a0 a1 a2 a3 a4 a6)
   let p1:=fun hu=>k265 p0 hu
   let p2:=fun hu=>k134 p0 hu
   let p3:=nn (fun hu=>k39 hu p2 a5)
   let p4:=fun hu=>k270 hu p3
   let p5:=fun hu=>k367 hu
   let p6:=nn (fun hu=>k2 p4 p5 hu)
   let p7:=fun hu=>k119 p6 hu
   let p8:=nn (fun hu=>k63 hu p1 p7)
   let p9:=fun hu=>k275 p8 hu
   let p10:=fun hu=>k363 hu
   let p11:=fun hu=>k234 p6 hu
   let p12:=nn (fun hu=>k72 p10 hu p11)
   let p13:=fun hu=>k254 p12 hu
   let p14:=nn (fun hu=>k85 p9 p13 hu)
   let p15:=fun hu=>k146 hu p14
   let p16:=fun hu=>k321 hu p8
   let p17:=nn (fun hu=>k384 hu p15 p16 a4 a6)
   let p18:=fun hu=>k250 hu p17
   let p19:=fun hu=>k360 hu
   let p20:=fun hu=>k342 hu p14
   let p21:=nn (fun hu=>k20 p19 hu p20)
   let p22:=fun hu=>k128 p21 hu
   let p23:=nn (fun hu=>k29 p18 p22 hu)
   let p24:=fun hu=>k192 p23 hu
   let p25:=nn (fun hu=>k41 hu a3 p24)
   let p26:=fun hu=>k163 hu p25
   let p27:=fun hu=>k358 hu
   let p28:=fun hu=>k143 p23 hu
   let p29:=nn (fun hu=>k83 p27 hu p28)
   let p30:=fun hu=>k176 hu p29
   k4 p26 p30 a0
  have k386:c 2 = 2 → c 17 ≠ 0 → c 9 ≠ 1 → c 41 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=nn (fun hu=>k76 hu a3 p0)
   let p2:=fun hu=>k280 p1 hu
   let p3:=fun hu=>k370 hu p2 a2 a4
   let p4:=fun hu=>k130 p1 hu
   let p5:=fun hu=>k361 hu
   let p6:=fun hu=>k226 a0 hu
   let p7:=nn (fun hu=>k40 p5 hu p6)
   let p8:=fun hu=>k203 p7 hu
   let p9:=nn (fun hu=>k86 p4 p8 hu)
   let p10:=fun hu=>k184 hu p9
   let p11:=nn (fun hu=>k74 hu p3 p10)
   let p12:=fun hu=>k173 hu p11
   let p13:=nn (fun hu=>k44 p12 hu a4)
   let p14:=fun hu=>k284 hu p13
   let p15:=fun hu=>k185 hu p11
   let p16:=fun hu=>k356 hu
   let p17:=fun hu=>k246 hu p9
   let p18:=nn (fun hu=>k12 p16 hu p17)
   let p19:=fun hu=>k268 p18 hu
   let p20:=nn (fun hu=>k60 p15 p19 hu)
   let p21:=fun hu=>k117 hu p20
   k31 a1 p14 p21
  have k387:c 9 ≠ 1 → c 50 = 1 → c 51 = 1 → c 52 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k104 hu a3
   let p1:=fun hu=>k382 hu a0 a1 a2 p0 a4
   let p2:=fun hu=>k333 hu a3
   let p3:=nn (fun hu=>k87 hu p1 p2)
   let p4:=fun hu=>k242 hu p3
   let p5:=fun hu=>k199 hu p3
   let p6:=fun hu=>k273 hu a1
   let p7:=fun hu=>k386 hu p5 a0 p6 p0
   let p8:=fun hu=>k167 hu p3
   let p9:=fun hu=>k298 hu a1
   let p10:=fun hu=>k137 hu a2
   let p11:=fun hu=>k181 hu a3
   let p12:=nn (fun hu=>k385 p7 hu p8 p9 p10 p11 a4)
   let p13:=fun hu=>k126 p12 hu
   let p14:=fun hu=>k223 p12 hu
   let p15:=fun hu=>k381 hu p7 p14 p9 a2 a4
   k47 p4 p13 p15
  have k388:c 24 = 0 → c 2 ≠ 2 → c 17 ≠ 0 → c 21 ≠ 1 → c 51 = 1 → c 48 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=nn (fun hu=>k87 p0 hu a5)
   let p2:=fun hu=>k200 hu p1
   let p3:=nn (fun hu=>k379 a0 hu a1 a3 a4 a6)
   let p4:=fun hu=>k315 hu p3
   k31 a2 p2 p4
  have k389:c 48 = 1 → c 24 ≠ 0 → c 2 ≠ 2 → c 21 ≠ 1 → c 51 = 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k243 hu a0
   let p1:=fun hu=>k168 hu a0
   let p2:=fun hu=>k381 hu a2 p1 a3 a4 a5
   k47 a1 p0 p2
  have k390:c 50 = 1 → c 51 = 1 → c 52 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k387 hu a0 a1 a2 a3)
   let p1:=fun hu=>k339 p0 hu
   let p2:=fun hu=>k248 hu p0
   let p3:=fun hu=>k151 p0 hu
   let p4:=fun hu=>k310 hu a2
   let p5:=nn (fun hu=>k89 hu p3 p4)
   let p6:=fun hu=>k231 hu p5
   let p7:=fun hu=>k365 hu
   let p8:=fun hu=>k316 hu p5
   let p9:=fun hu=>k353 hu
   let p10:=nn (fun hu=>k49 p8 p9 hu)
   let p11:=fun hu=>k157 p10 hu
   let p12:=nn (fun hu=>k64 p7 hu p11)
   let p13:=fun hu=>k178 hu p12
   let p14:=nn (fun hu=>k27 p6 p13 hu)
   let p15:=fun hu=>k330 hu p14
   let p16:=nn (fun hu=>k5 hu p2 p15)
   let p17:=fun hu=>k347 p16 hu
   let p18:=fun hu=>k229 hu a0
   let p19:=nn (fun hu=>k69 p17 p18 hu)
   let p20:=fun hu=>k288 p19 hu
   let p21:=nn (fun hu=>k79 hu p1 p20)
   let p22:=fun hu=>k280 hu p21
   let p23:=fun hu=>k273 hu a0
   let p24:=nn (fun hu=>k76 p22 p23 hu)
   let p25:=fun hu=>k111 hu p24
   let p26:=fun hu=>k171 p0 hu
   let p27:=fun hu=>k104 hu a2
   let p28:=nn (fun hu=>k44 hu p26 p27)
   let p29:=fun hu=>k283 hu p28
   let p30:=fun hu=>k298 hu a0
   let p31:=fun hu=>k333 hu a2
   let p32:=fun hu=>k388 hu p25 p29 p30 a1 p31 a3
   let p33:=fun hu=>k389 hu p32 p25 p30 a1 a3
   let p34:=nn (fun hu=>k87 hu p33 p31)
   let p35:=fun hu=>k167 hu p34
   let p36:=fun hu=>k137 hu a1
   let p37:=fun hu=>k181 hu a2
   let p38:=nn (fun hu=>k385 p25 hu p35 p30 p36 p37 a3)
   let p39:=fun hu=>k126 p38 hu
   let p40:=fun hu=>k223 p38 hu
   let p41:=fun hu=>k381 hu p25 p40 p30 a1 a3
   k47 p32 p39 p41
  have k391:c 48 = 0 → c 2 ≠ 2 → c 21 ≠ 1 → c 51 = 1 → c 19 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k242 hu a0
   let p1:=fun hu=>k167 hu a0
   let p2:=fun hu=>k137 hu a3
   let p3:=nn (fun hu=>k385 a1 hu p1 a2 p2 a4 a5)
   let p4:=fun hu=>k126 p3 hu
   let p5:=fun hu=>k223 p3 hu
   let p6:=fun hu=>k381 hu a1 p5 a2 a3 a5
   k47 p0 p4 p6
  have k392:c 21 ≠ 1 → c 51 = 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k213 hu a3
   let p2:=fun hu=>k390 hu a1 a2 p1
   let p3:=fun hu=>k198 hu a3
   let p4:=nn (fun hu=>k92 hu p2 p3)
   let p5:=fun hu=>k228 hu p4
   let p6:=fun hu=>k297 hu p4
   let p7:=nn (fun hu=>k41 p6 a0 hu)
   let p8:=fun hu=>k165 hu p7
   let p9:=fun hu=>k181 hu a2
   let p10:=fun hu=>k391 hu p8 a0 a1 p9 p1
   let p11:=fun hu=>k333 hu a2
   let p12:=nn (fun hu=>k87 p10 hu p11)
   let p13:=nn (fun hu=>k389 p12 hu p8 a0 a1 p1)
   let p14:=nn (fun hu=>k388 p13 p8 hu a0 a1 p11 p1)
   let p15:=fun hu=>k283 p14 hu
   let p16:=fun hu=>k104 hu a2
   let p17:=nn (fun hu=>k44 p15 hu p16)
   let p18:=fun hu=>k174 p17 hu
   let p19:=nn (fun hu=>k379 p13 hu p8 a0 a1 p1)
   let p20:=fun hu=>k200 hu p12
   let p21:=nn (fun hu=>k378 p19 hu p20)
   let p22:=fun hu=>k187 p21 hu
   let p23:=nn (fun hu=>k74 hu p18 p22)
   let p24:=fun hu=>k324 p23 hu
   let p25:=fun hu=>k272 hu p4
   let p26:=fun hu=>k182 p23 hu
   let p27:=fun hu=>k377 hu p12 a1 p1
   let p28:=nn (fun hu=>k86 p26 p27 hu)
   let p29:=fun hu=>k132 hu p28
   let p30:=nn (fun hu=>k76 p25 hu p29)
   let p31:=fun hu=>k281 p30 hu
   let p32:=nn (fun hu=>k79 p24 p31 hu)
   let p33:=fun hu=>k288 hu p32
   let p34:=nn (fun hu=>k69 p5 hu p33)
   let p35:=fun hu=>k351 hu p34
   let p36:=fun hu=>k257 hu a3
   let p37:=nn (fun hu=>k58 hu p35 p36)
   let p38:=fun hu=>k259 hu p37
   let p39:=fun hu=>k171 hu p17
   let p40:=fun hu=>k340 hu p32
   let p41:=nn (fun hu=>k18 hu p39 p40)
   let p42:=fun hu=>k247 hu p41
   let p43:=fun hu=>k348 hu p34
   let p44:=nn (fun hu=>k5 p42 p43 hu)
   let p45:=fun hu=>k320 p44 hu
   let p46:=nn (fun hu=>k8 p38 hu p45)
   let p47:=fun hu=>k311 hu p46
   let p48:=fun hu=>k153 p37 hu
   let p49:=fun hu=>k344 hu a1
   let p50:=nn (fun hu=>k65 p48 p49 hu)
   let p51:=fun hu=>k189 hu p50
   k3 p0 p47 p51
  have k393:c 48 = 1 → c 29 ≠ 0 → c 41 ≠ 0 → c 37 ≠ 0 → c 51 = 1 → c 22 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k359 hu
   let p1:=fun hu=>k200 hu a0
   let p2:=fun hu=>k243 hu a0
   let p3:=fun hu=>k137 hu a4
   let p4:=fun hu=>k213 hu a6
   let p5:=fun hu=>k373 hu a1 p3 p4
   let p6:=fun hu=>k168 hu a0
   let p7:=fun hu=>k376 hu p5 a1 p6 a4
   let p8:=nn (fun hu=>k47 hu p2 p7)
   let p9:=nn (fun hu=>k372 p8 hu a1 a4 p4)
   let p10:=nn (fun hu=>k378 p9 hu p1)
   let p11:=fun hu=>k117 hu p10
   let p12:=nn (fun hu=>k31 hu p1 p11)
   let p13:=fun hu=>k283 p12 hu
   let p14:=nn (fun hu=>k44 p13 hu a5)
   let p15:=fun hu=>k174 p14 hu
   let p16:=fun hu=>k187 p10 hu
   let p17:=nn (fun hu=>k74 hu p15 p16)
   let p18:=fun hu=>k324 p17 hu
   let p19:=fun hu=>k182 p17 hu
   let p20:=fun hu=>k377 hu a0 a4 p4
   let p21:=nn (fun hu=>k86 p19 p20 hu)
   let p22:=fun hu=>k132 hu p21
   let p23:=nn (fun hu=>k76 a2 hu p22)
   let p24:=fun hu=>k281 p23 hu
   let p25:=nn (fun hu=>k79 p18 p24 hu)
   let p26:=fun hu=>k288 hu p25
   let p27:=nn (fun hu=>k69 a3 hu p26)
   let p28:=fun hu=>k351 hu p27
   let p29:=fun hu=>k257 hu a6
   let p30:=nn (fun hu=>k58 hu p28 p29)
   let p31:=fun hu=>k259 hu p30
   let p32:=fun hu=>k171 hu p14
   let p33:=fun hu=>k340 hu p25
   let p34:=nn (fun hu=>k18 hu p32 p33)
   let p35:=fun hu=>k247 hu p34
   let p36:=fun hu=>k348 hu p27
   let p37:=nn (fun hu=>k5 p35 p36 hu)
   let p38:=fun hu=>k320 p37 hu
   let p39:=nn (fun hu=>k8 p31 hu p38)
   let p40:=fun hu=>k311 hu p39
   let p41:=fun hu=>k153 p30 hu
   let p42:=fun hu=>k344 hu a4
   let p43:=nn (fun hu=>k65 p41 p42 hu)
   let p44:=fun hu=>k189 hu p43
   k3 p0 p40 p44
  have k394:c 40 = 0 → c 31 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k185 hu a0
   let p2:=nn (fun hu=>k60 p1 hu a1)
   let p3:=fun hu=>k268 hu p2
   let p4:=fun hu=>k182 a0 hu
   let p5:=nn (fun hu=>k86 p4 a2 hu)
   let p6:=fun hu=>k246 hu p5
   k12 p0 p3 p6
  have k395:c 24 = 2 → c 29 ≠ 0 → c 51 = 1 → c 19 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k137 hu a2
   let p1:=fun hu=>k373 hu a1 p0 a4
   let p2:=nn (fun hu=>k376 a0 p1 a1 hu a2)
   let p3:=fun hu=>k265 p2 hu
   let p4:=fun hu=>k134 p2 hu
   let p5:=nn (fun hu=>k39 hu p4 a3)
   let p6:=fun hu=>k270 hu p5
   let p7:=fun hu=>k367 hu
   let p8:=nn (fun hu=>k2 p6 p7 hu)
   let p9:=fun hu=>k119 p8 hu
   let p10:=nn (fun hu=>k63 hu p3 p9)
   let p11:=fun hu=>k275 p10 hu
   let p12:=fun hu=>k363 hu
   let p13:=fun hu=>k234 p8 hu
   let p14:=nn (fun hu=>k72 p12 hu p13)
   let p15:=fun hu=>k254 p14 hu
   let p16:=fun hu=>k223 hu p2
   let p17:=fun hu=>k127 hu a0
   let p18:=nn (fun hu=>k13 hu p16 p17)
   let p19:=fun hu=>k289 p18 hu
   let p20:=nn (fun hu=>k384 a1 hu p19 p0 a4)
   let p21:=fun hu=>k146 p20 hu
   k85 p11 p15 p21
  have k396:c 13 = 1 → c 29 ≠ 0 → c 28 ≠ 1 → c 19 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=fun hu=>k134 a0 hu
   let p2:=nn (fun hu=>k39 hu p1 a3)
   let p3:=fun hu=>k270 hu p2
   let p4:=fun hu=>k367 hu
   let p5:=nn (fun hu=>k2 p3 p4 hu)
   let p6:=fun hu=>k119 p5 hu
   let p7:=nn (fun hu=>k63 hu p0 p6)
   let p8:=fun hu=>k321 hu p7
   let p9:=nn (fun hu=>k384 a1 hu p8 a2 a4)
   let p10:=fun hu=>k275 p7 hu
   let p11:=fun hu=>k363 hu
   let p12:=fun hu=>k234 p5 hu
   let p13:=nn (fun hu=>k72 p11 hu p12)
   let p14:=fun hu=>k254 p13 hu
   let p15:=nn (fun hu=>k85 p10 p14 hu)
   k146 p9 p15
  have k397:c 51 = 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k392 hu a0 a1 a2)
   let p1:=fun hu=>k206 hu p0
   let p2:=fun hu=>k213 hu a2
   let p3:=nn (fun hu=>k21 hu p1 p2)
   let p4:=fun hu=>k238 p3 hu
   let p5:=fun hu=>k390 hu a0 a1 p2
   let p6:=fun hu=>k198 hu a2
   let p7:=nn (fun hu=>k92 hu p5 p6)
   let p8:=fun hu=>k272 hu p7
   let p9:=fun hu=>k228 hu p7
   let p10:=fun hu=>k104 hu a1
   let p11:=fun hu=>k393 hu p4 p8 p9 a0 p10 a2
   let p12:=fun hu=>k333 hu a1
   let p13:=nn (fun hu=>k87 hu p11 p12)
   let p14:=fun hu=>k242 hu p13
   let p15:=fun hu=>k181 hu a1
   let p16:=fun hu=>k395 hu p4 a0 p15 p2
   let p17:=nn (fun hu=>k47 p14 hu p16)
   let p18:=fun hu=>k126 hu p17
   let p19:=fun hu=>k167 hu p13
   let p20:=fun hu=>k137 hu a0
   let p21:=fun hu=>k396 hu p4 p20 p15 p2
   let p22:=nn (fun hu=>k25 p19 p21 hu)
   let p23:=fun hu=>k224 hu p22
   let p24:=nn (fun hu=>k13 hu p18 p23)
   let p25:=fun hu=>k375 hu p23 p4 p21
   let p26:=fun hu=>k373 hu p4 p20 p2
   let p27:=nn (fun hu=>k46 hu p25 p26)
   k289 p24 p27
  have k398:c 24 = 1 → c 7 ≠ 0 → c 13 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=nn (fun hu=>k87 hu p0 a3)
   let p2:=fun hu=>k167 hu p1
   let p3:=fun hu=>k126 hu a0
   let p4:=nn (fun hu=>k13 a1 p3 hu)
   let p5:=fun hu=>k224 p4 hu
   k25 p2 a2 p5
  have k399:c 14 = 0 → c 41 ≠ 0 → c 3 ≠ 1 → c 37 ≠ 0 → c 26 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=fun hu=>k310 hu a5
   let p2:=nn (fun hu=>k89 p0 hu p1)
   let p3:=fun hu=>k151 hu p2
   let p4:=fun hu=>k328 hu a0
   let p5:=nn (fun hu=>k5 p4 a2 hu)
   let p6:=fun hu=>k249 p5 hu
   let p7:=nn (fun hu=>k18 hu p3 p6)
   let p8:=fun hu=>k338 p7 hu
   let p9:=fun hu=>k104 hu a5
   let p10:=fun hu=>k370 hu p8 p3 p9
   let p11:=fun hu=>k349 p5 hu
   let p12:=nn (fun hu=>k69 a3 hu p11)
   let p13:=fun hu=>k287 p12 hu
   let p14:=nn (fun hu=>k79 p8 p13 hu)
   let p15:=fun hu=>k326 hu p14
   let p16:=nn (fun hu=>k74 hu p10 p15)
   let p17:=fun hu=>k170 p7 hu
   let p18:=nn (fun hu=>k44 p17 hu p9)
   let p19:=fun hu=>k284 hu p18
   let p20:=fun hu=>k369 hu a4 p19
   let p21:=fun hu=>k282 hu p14
   let p22:=nn (fun hu=>k76 a1 hu p21)
   let p23:=fun hu=>k131 p22 hu
   k394 p16 p20 p23
  have k400:c 14 = 1 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k232 a0 hu
   let p1:=nn (fun hu=>k89 hu p0 a1)
   let p2:=fun hu=>k316 hu p1
   let p3:=fun hu=>k353 hu
   let p4:=fun hu=>k365 hu
   let p5:=fun hu=>k178 a0 hu
   let p6:=nn (fun hu=>k64 p4 p5 hu)
   let p7:=fun hu=>k157 hu p6
   k49 p2 p3 p7
  have k401:c 24 = 2 → c 7 ≠ 0 → c 8 ≠ 2 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k397 hu a3 a4
   let p1:=fun hu=>k114 hu a4
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k343 hu p2
   let p4:=fun hu=>k364 hu
   let p5:=fun hu=>k127 hu a0
   let p6:=nn (fun hu=>k13 a1 hu p5)
   let p7:=fun hu=>k209 p6 hu
   let p8:=nn (fun hu=>k16 hu p7 a2)
   let p9:=fun hu=>k294 a0 hu
   let p10:=nn (fun hu=>k374 p8 p9 hu)
   let p11:=fun hu=>k121 p10 hu
   let p12:=nn (fun hu=>k84 p4 p11 hu)
   let p13:=fun hu=>k307 hu p12
   let p14:=nn (fun hu=>k65 p3 hu p13)
   let p15:=fun hu=>k154 hu p14
   let p16:=fun hu=>k257 hu a4
   let p17:=nn (fun hu=>k58 hu p15 p16)
   let p18:=fun hu=>k350 p17 hu
   let p19:=fun hu=>k310 hu a3
   let p20:=fun hu=>k400 hu p19
   let p21:=fun hu=>k355 hu
   let p22:=fun hu=>k259 hu p17
   let p23:=fun hu=>k359 hu
   let p24:=fun hu=>k188 hu p14
   let p25:=nn (fun hu=>k3 p23 p24 hu)
   let p26:=fun hu=>k312 p25 hu
   let p27:=nn (fun hu=>k8 p22 hu p26)
   let p28:=fun hu=>k216 p27 hu
   let p29:=nn (fun hu=>k24 p21 p28 hu)
   let p30:=fun hu=>k215 p29 hu
   let p31:=nn (fun hu=>k27 hu p20 p30)
   let p32:=fun hu=>k328 hu p31
   let p33:=fun hu=>k319 hu p27
   let p34:=nn (fun hu=>k5 p32 p33 hu)
   let p35:=fun hu=>k349 p34 hu
   let p36:=nn (fun hu=>k69 p18 hu p35)
   let p37:=fun hu=>k220 a0 hu
   let p38:=nn (fun hu=>k399 p31 hu p33 p18 p37 a3)
   let p39:=fun hu=>k272 p38 hu
   let p40:=fun hu=>k198 hu a4
   let p41:=nn (fun hu=>k92 p39 hu p40)
   k229 p36 p41
  have k402:c 41 = 0 → c 14 = 0 → c 24 = 0 → c 28 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k328 hu a1
   let p1:=fun hu=>k397 hu a4 a5
   let p2:=fun hu=>k114 hu a5
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k343 hu p3
   let p5:=fun hu=>k364 hu
   let p6:=fun hu=>k292 a2 hu
   let p7:=fun hu=>k354 hu
   let p8:=fun hu=>k218 a2 hu
   let p9:=fun hu=>k356 hu
   let p10:=fun hu=>k130 a0 hu
   let p11:=fun hu=>k242 a2 hu
   let p12:=fun hu=>k333 hu a4
   let p13:=nn (fun hu=>k87 p11 hu p12)
   let p14:=fun hu=>k231 a1 hu
   let p15:=fun hu=>k310 hu a4
   let p16:=nn (fun hu=>k89 p14 hu p15)
   let p17:=fun hu=>k151 hu p16
   let p18:=fun hu=>k272 a0 hu
   let p19:=fun hu=>k198 hu a5
   let p20:=nn (fun hu=>k92 p18 hu p19)
   let p21:=fun hu=>k104 hu a4
   let p22:=fun hu=>k213 hu a5
   let p23:=fun hu=>k371 hu p13 p17 p20 a3 p21 p22
   let p24:=nn (fun hu=>k86 p10 hu p23)
   let p25:=fun hu=>k245 hu p24
   let p26:=nn (fun hu=>k12 p9 p25 hu)
   let p27:=fun hu=>k269 p26 hu
   let p28:=fun hu=>k200 hu p13
   let p29:=fun hu=>k378 hu p27 p28
   let p30:=nn (fun hu=>k50 p8 hu p29)
   let p31:=fun hu=>k193 hu p30
   let p32:=nn (fun hu=>k30 p7 p31 hu)
   let p33:=fun hu=>k236 p32 hu
   let p34:=nn (fun hu=>k53 p6 hu p33)
   let p35:=fun hu=>k336 hu p34
   let p36:=fun hu=>k136 hu p3
   let p37:=nn (fun hu=>k54 p36 a3 hu)
   let p38:=fun hu=>k302 hu p37
   let p39:=nn (fun hu=>k16 hu p35 p38)
   let p40:=nn (fun hu=>k374 p39 p33 hu)
   let p41:=fun hu=>k121 p40 hu
   let p42:=nn (fun hu=>k84 p5 p41 hu)
   let p43:=fun hu=>k307 hu p42
   let p44:=nn (fun hu=>k65 p4 hu p43)
   let p45:=fun hu=>k154 hu p44
   let p46:=fun hu=>k257 hu a5
   let p47:=nn (fun hu=>k58 hu p45 p46)
   let p48:=fun hu=>k259 hu p47
   let p49:=fun hu=>k359 hu
   let p50:=fun hu=>k188 hu p44
   let p51:=nn (fun hu=>k3 p49 p50 hu)
   let p52:=fun hu=>k312 p51 hu
   let p53:=nn (fun hu=>k8 p48 hu p52)
   let p54:=fun hu=>k319 hu p53
   let p55:=fun hu=>k350 p47 hu
   let p56:=fun hu=>k229 hu p20
   let p57:=nn (fun hu=>k69 p55 p56 hu)
   let p58:=fun hu=>k349 hu p57
   k5 p0 p54 p58
  have k403:c 36 = 1 → c 5 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 hu a0
   let p1:=nn (fun hu=>k58 hu p0 a2)
   let p2:=fun hu=>k259 hu p1
   let p3:=fun hu=>k359 hu
   let p4:=fun hu=>k188 hu a0
   let p5:=nn (fun hu=>k3 p3 p4 hu)
   let p6:=fun hu=>k312 p5 hu
   k8 p2 a1 p6
  have k404:c 37 = 2 → c 41 ≠ 0 → c 3 ≠ 0 → c 17 ≠ 1 → c 27 ≠ 0 → c 26 ≠ 0 → c 36 ≠ 0 → c 18 ≠ 0 → c 22 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k357 hu
   let p2:=fun hu=>k364 hu
   let p3:=fun hu=>k349 hu a0
   let p4:=nn (fun hu=>k5 a2 hu p3)
   let p5:=fun hu=>k319 p4 hu
   let p6:=fun hu=>k403 hu p5 a9
   let p7:=nn (fun hu=>k65 a6 p6 hu)
   let p8:=fun hu=>k307 p7 hu
   let p9:=nn (fun hu=>k84 p2 hu p8)
   let p10:=fun hu=>k121 hu p9
   let p11:=nn (fun hu=>k35 a7 p10 hu)
   let p12:=fun hu=>k279 p11 hu
   let p13:=nn (fun hu=>k62 p1 hu p12)
   let p14:=fun hu=>k295 hu p13
   let p15:=nn (fun hu=>k53 a4 p14 hu)
   let p16:=fun hu=>k236 hu p15
   let p17:=nn (fun hu=>k30 p0 hu p16)
   let p18:=fun hu=>k193 p17 hu
   let p19:=nn (fun hu=>k50 a5 p18 hu)
   let p20:=fun hu=>k315 hu p19
   let p21:=nn (fun hu=>k31 hu a3 p20)
   let p22:=fun hu=>k283 p21 hu
   let p23:=nn (fun hu=>k44 p22 hu a8)
   let p24:=fun hu=>k174 p23 hu
   let p25:=nn (fun hu=>k378 p19 hu a3)
   let p26:=fun hu=>k187 p25 hu
   let p27:=nn (fun hu=>k74 hu p24 p26)
   let p28:=fun hu=>k324 p27 hu
   let p29:=fun hu=>k288 a0 hu
   let p30:=nn (fun hu=>k79 p28 hu p29)
   let p31:=fun hu=>k281 hu p30
   let p32:=fun hu=>k182 p27 hu
   let p33:=fun hu=>k356 hu
   let p34:=fun hu=>k269 hu p25
   let p35:=nn (fun hu=>k12 p33 hu p34)
   let p36:=fun hu=>k245 p35 hu
   let p37:=nn (fun hu=>k86 p32 p36 hu)
   let p38:=fun hu=>k132 hu p37
   k76 a1 p31 p38
  have k405:c 37 ≠ 0 → c 37 ≠ 2 → c 41 ≠ 0 → c 14 = 0 → c 27 ≠ 0 → c 36 ≠ 0 → c 18 ≠ 0 → c 52 = 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k354 hu
   let p2:=nn (fun hu=>k69 a0 hu a1)
   let p3:=fun hu=>k348 hu p2
   let p4:=nn (fun hu=>k399 a3 a2 p3 a0 hu a7)
   let p5:=fun hu=>k194 hu p4
   let p6:=nn (fun hu=>k30 p1 hu p5)
   let p7:=fun hu=>k235 p6 hu
   let p8:=nn (fun hu=>k53 a4 p7 hu)
   let p9:=fun hu=>k296 p8 hu
   let p10:=nn (fun hu=>k62 p0 hu p9)
   let p11:=fun hu=>k278 hu p10
   let p12:=nn (fun hu=>k35 a6 p11 hu)
   let p13:=fun hu=>k364 hu
   let p14:=fun hu=>k359 hu
   let p15:=fun hu=>k351 hu p2
   let p16:=nn (fun hu=>k58 hu p15 a8)
   let p17:=fun hu=>k259 hu p16
   let p18:=fun hu=>k328 hu a3
   let p19:=nn (fun hu=>k5 p18 p3 hu)
   let p20:=fun hu=>k320 p19 hu
   let p21:=nn (fun hu=>k8 p17 hu p20)
   let p22:=fun hu=>k311 hu p21
   let p23:=nn (fun hu=>k3 p14 p22 hu)
   let p24:=fun hu=>k189 p23 hu
   let p25:=nn (fun hu=>k65 a5 hu p24)
   let p26:=fun hu=>k306 p25 hu
   let p27:=nn (fun hu=>k84 p13 p26 hu)
   k122 p12 p27
  have k406:c 14 = 0 → c 24 = 0 → c 28 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k402 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k328 hu a0
   let p2:=fun hu=>k242 a1 hu
   let p3:=fun hu=>k333 hu a3
   let p4:=nn (fun hu=>k87 p2 hu p3)
   let p5:=fun hu=>k200 hu p4
   let p6:=fun hu=>k292 a1 hu
   let p7:=fun hu=>k218 a1 hu
   let p8:=fun hu=>k397 hu a3 a4
   let p9:=fun hu=>k114 hu a4
   let p10:=nn (fun hu=>k95 hu p8 p9)
   let p11:=fun hu=>k343 hu p10
   let p12:=fun hu=>k147 hu p10
   let p13:=fun hu=>k104 hu a3
   let p14:=fun hu=>k257 hu a4
   let p15:=fun hu=>k404 hu p0 p1 p5 p6 p7 p11 p12 p13 p14
   let p16:=nn (fun hu=>k405 hu p15 p0 a0 p6 p11 p12 a3 p14)
   let p17:=fun hu=>k286 p16 hu
   let p18:=fun hu=>k231 a0 hu
   let p19:=fun hu=>k310 hu a3
   let p20:=nn (fun hu=>k89 p18 hu p19)
   let p21:=fun hu=>k151 hu p20
   let p22:=fun hu=>k370 hu p17 p21 p13
   let p23:=fun hu=>k354 hu
   let p24:=fun hu=>k357 hu
   let p25:=fun hu=>k364 hu
   let p26:=fun hu=>k350 hu p16
   let p27:=nn (fun hu=>k58 p26 hu p14)
   let p28:=fun hu=>k154 p27 hu
   let p29:=nn (fun hu=>k65 p11 p28 hu)
   let p30:=fun hu=>k307 p29 hu
   let p31:=nn (fun hu=>k84 p25 hu p30)
   let p32:=fun hu=>k121 hu p31
   let p33:=nn (fun hu=>k35 p12 p32 hu)
   let p34:=fun hu=>k279 p33 hu
   let p35:=nn (fun hu=>k62 p24 hu p34)
   let p36:=fun hu=>k295 hu p35
   let p37:=nn (fun hu=>k53 p6 p36 hu)
   let p38:=fun hu=>k236 hu p37
   let p39:=nn (fun hu=>k30 p23 hu p38)
   let p40:=fun hu=>k193 p39 hu
   let p41:=nn (fun hu=>k50 p7 p40 hu)
   let p42:=nn (fun hu=>k378 p41 hu p5)
   let p43:=fun hu=>k187 p42 hu
   let p44:=nn (fun hu=>k74 hu p22 p43)
   let p45:=fun hu=>k182 p44 hu
   let p46:=fun hu=>k356 hu
   let p47:=fun hu=>k269 hu p42
   let p48:=nn (fun hu=>k12 p46 hu p47)
   let p49:=fun hu=>k245 p48 hu
   let p50:=fun hu=>k228 p16 hu
   let p51:=fun hu=>k198 hu a4
   let p52:=nn (fun hu=>k92 p50 hu p51)
   let p53:=fun hu=>k213 hu a4
   let p54:=fun hu=>k371 hu p4 p21 p52 a2 p13 p53
   k86 p45 p49 p54
  have k407:c 24 = 0 → c 28 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=fun hu=>k333 hu a2
   let p2:=nn (fun hu=>k87 p0 hu p1)
   let p3:=fun hu=>k200 hu p2
   let p4:=fun hu=>k218 a0 hu
   let p5:=fun hu=>k354 hu
   let p6:=fun hu=>k292 a0 hu
   let p7:=fun hu=>k357 hu
   let p8:=fun hu=>k397 hu a2 a3
   let p9:=fun hu=>k114 hu a3
   let p10:=nn (fun hu=>k95 hu p8 p9)
   let p11:=fun hu=>k147 hu p10
   let p12:=fun hu=>k364 hu
   let p13:=fun hu=>k343 hu p10
   let p14:=fun hu=>k355 hu
   let p15:=fun hu=>k406 hu a0 a1 a2 a3
   let p16:=fun hu=>k310 hu a2
   let p17:=fun hu=>k400 hu p16
   let p18:=nn (fun hu=>k27 p15 p17 hu)
   let p19:=fun hu=>k215 hu p18
   let p20:=nn (fun hu=>k24 p14 hu p19)
   let p21:=fun hu=>k216 hu p20
   let p22:=fun hu=>k257 hu a3
   let p23:=fun hu=>k403 hu p21 p22
   let p24:=nn (fun hu=>k65 p13 p23 hu)
   let p25:=fun hu=>k307 p24 hu
   let p26:=nn (fun hu=>k84 p12 hu p25)
   let p27:=fun hu=>k121 hu p26
   let p28:=nn (fun hu=>k35 p11 p27 hu)
   let p29:=fun hu=>k279 p28 hu
   let p30:=nn (fun hu=>k62 p7 hu p29)
   let p31:=fun hu=>k295 hu p30
   let p32:=nn (fun hu=>k53 p6 p31 hu)
   let p33:=fun hu=>k236 hu p32
   let p34:=nn (fun hu=>k30 p5 hu p33)
   let p35:=fun hu=>k193 p34 hu
   let p36:=nn (fun hu=>k50 p4 p35 hu)
   let p37:=fun hu=>k315 hu p36
   let p38:=nn (fun hu=>k31 hu p3 p37)
   let p39:=fun hu=>k283 p38 hu
   let p40:=fun hu=>k104 hu a2
   let p41:=nn (fun hu=>k44 p39 hu p40)
   let p42:=fun hu=>k171 hu p41
   let p43:=fun hu=>k174 p41 hu
   let p44:=nn (fun hu=>k378 p36 hu p3)
   let p45:=fun hu=>k187 p44 hu
   let p46:=nn (fun hu=>k74 hu p43 p45)
   let p47:=fun hu=>k324 p46 hu
   let p48:=fun hu=>k182 p46 hu
   let p49:=fun hu=>k356 hu
   let p50:=fun hu=>k269 hu p44
   let p51:=nn (fun hu=>k12 p49 hu p50)
   let p52:=fun hu=>k245 p51 hu
   let p53:=nn (fun hu=>k86 p48 p52 hu)
   let p54:=fun hu=>k213 hu a3
   let p55:=fun hu=>k371 p53 p2 p42 hu a1 p40 p54
   let p56:=fun hu=>k198 hu a3
   let p57:=nn (fun hu=>k92 hu p55 p56)
   let p58:=fun hu=>k272 hu p57
   let p59:=fun hu=>k132 hu p53
   let p60:=nn (fun hu=>k76 p58 hu p59)
   let p61:=fun hu=>k281 p60 hu
   let p62:=nn (fun hu=>k79 p47 p61 hu)
   let p63:=fun hu=>k340 hu p62
   let p64:=nn (fun hu=>k18 hu p42 p63)
   let p65:=fun hu=>k247 hu p64
   let p66:=fun hu=>k228 hu p57
   let p67:=fun hu=>k288 hu p62
   let p68:=nn (fun hu=>k69 p66 hu p67)
   let p69:=fun hu=>k348 hu p68
   let p70:=fun hu=>k330 hu p18
   k5 p65 p69 p70
  have k408:c 24 = 1 → c 2 ≠ 2 → c 21 ≠ 1 → c 28 ≠ 1 → c 13 ≠ 1 → c 48 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k126 hu a0
   let p1:=nn (fun hu=>k383 a4 a1 p0 hu a2 a3 a6)
   let p2:=fun hu=>k243 a0 hu
   let p3:=nn (fun hu=>k87 hu p2 a5)
   k167 p1 p3
  have k409:c 24 = 2 → c 28 ≠ 1 → c 29 ≠ 0 → c 13 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k127 hu a0
   let p1:=fun hu=>k375 hu p0 a2 a3
   let p2:=fun hu=>k213 hu a5
   let p3:=fun hu=>k373 hu a2 a1 p2
   let p4:=nn (fun hu=>k46 hu p1 p3)
   let p5:=fun hu=>k289 hu p4
   let p6:=nn (fun hu=>k401 a0 p5 hu a4 a5)
   let p7:=fun hu=>k105 p4 hu
   let p8:=nn (fun hu=>k54 p7 a1 hu)
   k302 p6 p8
  have k410:c 28 ≠ 1 → c 29 ≠ 0 → c 13 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k407 hu a0 a3 a4
   let p1:=fun hu=>k409 hu a0 a1 a2 a3 a4
   let p2:=nn (fun hu=>k47 p0 hu p1)
   let p3:=fun hu=>k333 hu a3
   let p4:=nn (fun hu=>k398 p2 hu a2 p3)
   let p5:=fun hu=>k289 p4 hu
   let p6:=fun hu=>k14 p4 hu
   let p7:=fun hu=>k375 hu p6 a1 a2
   let p8:=fun hu=>k213 hu a4
   let p9:=fun hu=>k373 hu a1 a0 p8
   k46 p5 p7 p9
  have k411:c 24 = 1 → c 8 ≠ 1 → c 13 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=fun hu=>k333 hu a3
   let p2:=nn (fun hu=>k87 hu p0 p1)
   let p3:=fun hu=>k199 hu p2
   let p4:=fun hu=>k310 hu a3
   let p5:=fun hu=>k400 hu p4
   let p6:=fun hu=>k355 hu
   let p7:=fun hu=>k397 hu a3 a4
   let p8:=fun hu=>k114 hu a4
   let p9:=nn (fun hu=>k95 hu p7 p8)
   let p10:=fun hu=>k343 hu p9
   let p11:=fun hu=>k364 hu
   let p12:=fun hu=>k147 hu p9
   let p13:=nn (fun hu=>k398 a0 hu a2 p1)
   let p14:=fun hu=>k208 p13 hu
   let p15:=nn (fun hu=>k16 p14 a1 hu)
   let p16:=fun hu=>k305 p15 hu
   let p17:=nn (fun hu=>k35 p12 hu p16)
   let p18:=fun hu=>k121 p17 hu
   let p19:=nn (fun hu=>k84 p11 p18 hu)
   let p20:=fun hu=>k307 hu p19
   let p21:=nn (fun hu=>k65 p10 hu p20)
   let p22:=fun hu=>k257 hu a4
   let p23:=nn (fun hu=>k403 p21 hu p22)
   let p24:=fun hu=>k216 p23 hu
   let p25:=nn (fun hu=>k24 p6 p24 hu)
   let p26:=fun hu=>k215 p25 hu
   let p27:=nn (fun hu=>k27 hu p5 p26)
   let p28:=fun hu=>k231 p27 hu
   let p29:=nn (fun hu=>k89 p28 hu p4)
   let p30:=fun hu=>k151 hu p29
   let p31:=fun hu=>k328 hu p27
   let p32:=fun hu=>k319 hu p23
   let p33:=nn (fun hu=>k5 p31 p32 hu)
   let p34:=fun hu=>k249 p33 hu
   let p35:=nn (fun hu=>k18 hu p30 p34)
   let p36:=fun hu=>k170 p35 hu
   let p37:=fun hu=>k104 hu a3
   let p38:=nn (fun hu=>k44 p36 hu p37)
   let p39:=fun hu=>k284 hu p38
   let p40:=nn (fun hu=>k31 p3 p39 hu)
   let p41:=fun hu=>k154 hu p21
   let p42:=nn (fun hu=>k58 hu p41 p22)
   let p43:=fun hu=>k350 p42 hu
   let p44:=fun hu=>k349 p33 hu
   let p45:=nn (fun hu=>k69 p43 hu p44)
   let p46:=fun hu=>k229 p45 hu
   let p47:=fun hu=>k198 hu a4
   let p48:=nn (fun hu=>k92 hu p46 p47)
   let p49:=fun hu=>k272 hu p48
   let p50:=nn (fun hu=>k399 p27 p49 p32 p43 hu a3)
   k315 p40 p50
  have k412:c 36 = 1 → c 26 ≠ 2 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k154 hu a0
   let p1:=fun hu=>k257 hu a3
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k350 p2 hu
   let p4:=fun hu=>k310 hu a2
   let p5:=fun hu=>k400 hu p4
   let p6:=fun hu=>k355 hu
   let p7:=nn (fun hu=>k403 a0 hu p1)
   let p8:=fun hu=>k216 p7 hu
   let p9:=nn (fun hu=>k24 p6 p8 hu)
   let p10:=fun hu=>k215 p9 hu
   let p11:=nn (fun hu=>k27 hu p5 p10)
   let p12:=fun hu=>k328 hu p11
   let p13:=fun hu=>k319 hu p7
   let p14:=nn (fun hu=>k5 p12 p13 hu)
   let p15:=fun hu=>k349 p14 hu
   let p16:=nn (fun hu=>k69 p3 hu p15)
   let p17:=nn (fun hu=>k399 p11 hu p13 p3 a1 a2)
   let p18:=fun hu=>k272 p17 hu
   let p19:=fun hu=>k198 hu a3
   let p20:=nn (fun hu=>k92 p18 hu p19)
   k229 p16 p20
  have k413:c 24 = 2 → c 8 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k294 a0 hu
   let p1:=fun hu=>k364 hu
   let p2:=fun hu=>k397 hu a2 a3
   let p3:=fun hu=>k114 hu a3
   let p4:=nn (fun hu=>k95 hu p2 p3)
   let p5:=fun hu=>k343 hu p4
   let p6:=fun hu=>k220 a0 hu
   let p7:=fun hu=>k412 hu p6 a2 a3
   let p8:=nn (fun hu=>k65 p5 p7 hu)
   let p9:=fun hu=>k307 p8 hu
   let p10:=nn (fun hu=>k84 p1 hu p9)
   let p11:=fun hu=>k121 hu p10
   let p12:=fun hu=>k374 hu p0 p11
   let p13:=nn (fun hu=>k16 p12 a1 hu)
   let p14:=fun hu=>k147 hu p4
   let p15:=nn (fun hu=>k35 p14 p11 hu)
   k305 p13 p15
  have k414:c 50 = 1 → c 47 = 2 → c 21 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k273 hu a0
   let p1:=fun hu=>k132 hu a1
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k109 hu p2
   let p4:=fun hu=>k361 hu
   let p5:=fun hu=>k204 hu a1
   let p6:=nn (fun hu=>k40 p4 hu p5)
   let p7:=fun hu=>k225 hu p6
   let p8:=fun hu=>k298 hu a0
   let p9:=nn (fun hu=>k41 a2 p8 hu)
   let p10:=fun hu=>k165 hu p9
   k4 p3 p7 p10
  have k415:c 26 = 2 → c 21 ≠ 0 → c 24 = 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k242 a2 hu
   let p1:=fun hu=>k333 hu a3
   let p2:=nn (fun hu=>k87 p0 hu p1)
   let p3:=fun hu=>k200 hu p2
   let p4:=fun hu=>k315 hu a0
   let p5:=nn (fun hu=>k31 hu p3 p4)
   let p6:=fun hu=>k283 p5 hu
   let p7:=fun hu=>k104 hu a3
   let p8:=nn (fun hu=>k44 p6 hu p7)
   let p9:=fun hu=>k171 hu p8
   let p10:=fun hu=>k174 p8 hu
   let p11:=nn (fun hu=>k378 a0 hu p3)
   let p12:=fun hu=>k187 p11 hu
   let p13:=nn (fun hu=>k74 hu p10 p12)
   let p14:=fun hu=>k324 p13 hu
   let p15:=fun hu=>k182 p13 hu
   let p16:=fun hu=>k356 hu
   let p17:=fun hu=>k269 hu p11
   let p18:=nn (fun hu=>k12 p16 hu p17)
   let p19:=fun hu=>k245 p18 hu
   let p20:=nn (fun hu=>k86 p15 p19 hu)
   let p21:=fun hu=>k414 hu p20 a1
   let p22:=fun hu=>k198 hu a4
   let p23:=nn (fun hu=>k92 hu p21 p22)
   let p24:=fun hu=>k272 hu p23
   let p25:=fun hu=>k132 hu p20
   let p26:=nn (fun hu=>k76 p24 hu p25)
   let p27:=fun hu=>k281 p26 hu
   let p28:=nn (fun hu=>k79 p14 p27 hu)
   let p29:=fun hu=>k340 hu p28
   let p30:=nn (fun hu=>k18 hu p9 p29)
   let p31:=fun hu=>k247 hu p30
   let p32:=fun hu=>k228 hu p23
   let p33:=fun hu=>k288 hu p28
   let p34:=nn (fun hu=>k69 p32 hu p33)
   let p35:=fun hu=>k348 hu p34
   let p36:=fun hu=>k292 a2 hu
   let p37:=fun hu=>k397 hu a3 a4
   let p38:=fun hu=>k114 hu a4
   let p39:=nn (fun hu=>k95 hu p37 p38)
   let p40:=fun hu=>k343 hu p39
   let p41:=fun hu=>k147 hu p39
   let p42:=fun hu=>k257 hu a4
   let p43:=fun hu=>k405 p32 p33 p24 hu p36 p40 p41 a3 p42
   let p44:=fun hu=>k310 hu a3
   let p45:=fun hu=>k400 hu p44
   let p46:=nn (fun hu=>k27 p43 p45 hu)
   let p47:=fun hu=>k330 hu p46
   k5 p31 p35 p47
  have k416:c 26 ≠ 2 → c 26 ≠ 0 → c 8 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k397 hu a3 a4
   let p1:=fun hu=>k114 hu a4
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k147 hu p2
   let p4:=fun hu=>k364 hu
   let p5:=fun hu=>k343 hu p2
   let p6:=fun hu=>k412 hu a0 a3 a4
   let p7:=nn (fun hu=>k65 p5 p6 hu)
   let p8:=fun hu=>k307 p7 hu
   let p9:=nn (fun hu=>k84 p4 hu p8)
   let p10:=fun hu=>k121 hu p9
   let p11:=fun hu=>k357 hu
   let p12:=nn (fun hu=>k50 a1 hu a0)
   let p13:=fun hu=>k219 hu p12
   let p14:=fun hu=>k413 hu a2 a3 a4
   let p15:=nn (fun hu=>k47 hu p13 p14)
   let p16:=fun hu=>k292 p15 hu
   let p17:=fun hu=>k354 hu
   let p18:=fun hu=>k193 hu p12
   let p19:=nn (fun hu=>k30 p17 p18 hu)
   let p20:=fun hu=>k236 p19 hu
   let p21:=nn (fun hu=>k53 p16 hu p20)
   let p22:=fun hu=>k295 p21 hu
   let p23:=nn (fun hu=>k62 p11 p22 hu)
   let p24:=fun hu=>k279 hu p23
   k35 p3 p10 p24
  have k417:c 28 = 1 → c 13 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k140 hu a0
   let p1:=fun hu=>k213 hu a3
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k205 p2 hu
   let p4:=fun hu=>k301 hu a0
   let p5:=fun hu=>k411 hu p4 a1 a2 a3
   let p6:=fun hu=>k413 hu p4 a2 a3
   let p7:=nn (fun hu=>k47 hu p5 p6)
   let p8:=fun hu=>k415 hu p3 p7 a2 a3
   let p9:=fun hu=>k218 p7 hu
   k416 p8 p9 p4 a2 a3
  have k418:c 9 = 1 → c 42 ≠ 0 → c 37 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 a0 hu
   let p1:=nn (fun hu=>k79 a1 p0 hu)
   let p2:=fun hu=>k288 hu p1
   let p3:=nn (fun hu=>k69 hu a2 p2)
   let p4:=fun hu=>k347 hu p3
   let p5:=fun hu=>k248 hu a0
   let p6:=fun hu=>k151 a0 hu
   let p7:=nn (fun hu=>k89 hu p6 a3)
   let p8:=fun hu=>k231 hu p7
   let p9:=fun hu=>k400 hu a3
   let p10:=nn (fun hu=>k27 p8 p9 hu)
   let p11:=fun hu=>k330 hu p10
   k5 p4 p5 p11
  have k419:c 21 = 0 → c 13 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 hu a0
   let p1:=fun hu=>k361 hu
   let p2:=fun hu=>k417 hu a1 a2 a3
   let p3:=nn (fun hu=>k410 p2 hu a1 a2 a3)
   let p4:=fun hu=>k237 hu p3
   let p5:=fun hu=>k366 hu
   let p6:=nn (fun hu=>k7 p4 p5 hu)
   let p7:=fun hu=>k108 p6 hu
   let p8:=nn (fun hu=>k40 p1 hu p7)
   let p9:=fun hu=>k225 hu p8
   let p10:=nn (fun hu=>k4 p0 p9 hu)
   let p11:=fun hu=>k297 a0 hu
   let p12:=fun hu=>k198 hu a3
   let p13:=nn (fun hu=>k92 p11 hu p12)
   let p14:=fun hu=>k273 hu p13
   let p15:=fun hu=>k111 p10 hu
   let p16:=nn (fun hu=>k76 hu p14 p15)
   let p17:=fun hu=>k280 p16 hu
   let p18:=fun hu=>k229 hu p13
   let p19:=fun hu=>k310 hu a2
   let p20:=fun hu=>k418 hu p17 p18 p19
   let p21:=fun hu=>k104 hu a2
   let p22:=nn (fun hu=>k386 p10 hu p20 p14 p21)
   let p23:=fun hu=>k130 p16 hu
   let p24:=fun hu=>k203 p8 hu
   let p25:=nn (fun hu=>k86 p23 p24 hu)
   let p26:=fun hu=>k213 hu a3
   let p27:=fun hu=>k371 p25 hu p20 p13 p2 p21 p26
   let p28:=fun hu=>k333 hu a2
   let p29:=nn (fun hu=>k87 hu p27 p28)
   k199 p22 p29
  have k420:c 13 ≠ 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k417 hu a0 a1 a2
   let p1:=nn (fun hu=>k410 p0 hu a0 a1 a2)
   let p2:=fun hu=>k419 hu a0 a1 a2
   let p3:=fun hu=>k238 hu p1
   let p4:=fun hu=>k213 hu a2
   let p5:=nn (fun hu=>k21 p3 hu p4)
   let p6:=fun hu=>k206 p5 hu
   let p7:=nn (fun hu=>k41 p2 p6 hu)
   let p8:=fun hu=>k165 hu p7
   let p9:=nn (fun hu=>k380 p1 hu p8 a0 p6)
   let p10:=fun hu=>k407 hu p0 a1 a2
   let p11:=fun hu=>k333 hu a1
   let p12:=fun hu=>k408 hu p8 p6 p0 a0 p11 p4
   let p13:=nn (fun hu=>k47 p10 p12 hu)
   k127 p9 p13
  have k421:c 28 ≠ 1 → c 2 ≠ 2 → c 13 = 1 → c 19 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k396 a2 hu a0 a3 a4)
   let p1:=fun hu=>k238 hu p0
   let p2:=fun hu=>k223 hu a2
   let p3:=fun hu=>k26 hu a2
   let p4:=nn (fun hu=>k385 a1 p2 p3 hu a0 a3 a4)
   let p5:=fun hu=>k206 hu p4
   k21 p1 p5 a4
  have k422:c 36 = 1 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k420 hu a1 a2)
   let p1:=fun hu=>k168 p0 hu
   let p2:=fun hu=>k333 hu a1
   let p3:=nn (fun hu=>k87 hu p1 p2)
   let p4:=fun hu=>k199 hu p3
   let p5:=nn (fun hu=>k412 a0 hu a1 a2)
   let p6:=fun hu=>k315 hu p5
   let p7:=nn (fun hu=>k31 p4 hu p6)
   let p8:=fun hu=>k284 p7 hu
   let p9:=fun hu=>k104 hu a1
   let p10:=nn (fun hu=>k44 hu p8 p9)
   let p11:=fun hu=>k170 hu p10
   let p12:=fun hu=>k310 hu a1
   let p13:=fun hu=>k400 hu p12
   let p14:=fun hu=>k355 hu
   let p15:=fun hu=>k257 hu a2
   let p16:=nn (fun hu=>k403 a0 hu p15)
   let p17:=fun hu=>k216 p16 hu
   let p18:=nn (fun hu=>k24 p14 p17 hu)
   let p19:=fun hu=>k215 p18 hu
   let p20:=nn (fun hu=>k27 hu p13 p19)
   let p21:=fun hu=>k231 p20 hu
   let p22:=nn (fun hu=>k89 p21 hu p12)
   let p23:=fun hu=>k151 hu p22
   let p24:=fun hu=>k328 hu p20
   let p25:=fun hu=>k319 hu p16
   let p26:=nn (fun hu=>k5 p24 p25 hu)
   let p27:=fun hu=>k249 p26 hu
   k18 p11 p23 p27
  have k423:c 28 = 1 → c 8 ≠ 2 → c 23 ≠ 0 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k301 hu a0
   let p1:=nn (fun hu=>k16 hu p0 a1)
   let p2:=fun hu=>k208 hu p1
   let p3:=fun hu=>k106 hu a0
   let p4:=nn (fun hu=>k46 a2 p3 hu)
   let p5:=fun hu=>k291 hu p4
   k13 p2 a3 p5
  have k424:c 52 = 2 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k420 hu a0 a1)
   let p1:=fun hu=>k265 p0 hu
   let p2:=fun hu=>k134 p0 hu
   let p3:=fun hu=>k181 hu a0
   let p4:=nn (fun hu=>k39 hu p2 p3)
   let p5:=fun hu=>k270 hu p4
   let p6:=fun hu=>k367 hu
   let p7:=nn (fun hu=>k2 p5 p6 hu)
   let p8:=fun hu=>k119 p7 hu
   let p9:=nn (fun hu=>k63 hu p1 p8)
   let p10:=fun hu=>k275 p9 hu
   let p11:=fun hu=>k363 hu
   let p12:=fun hu=>k234 p7 hu
   let p13:=nn (fun hu=>k72 p11 hu p12)
   let p14:=fun hu=>k254 p13 hu
   let p15:=nn (fun hu=>k85 p10 p14 hu)
   let p16:=fun hu=>k146 hu p15
   let p17:=fun hu=>k321 hu p9
   let p18:=fun hu=>k397 hu a0 a1
   let p19:=fun hu=>k114 hu a1
   let p20:=nn (fun hu=>k95 hu p18 p19)
   let p21:=fun hu=>k147 hu p20
   let p22:=fun hu=>k364 hu
   let p23:=fun hu=>k343 hu p20
   let p24:=fun hu=>k422 hu a0 a1
   let p25:=nn (fun hu=>k65 p23 p24 hu)
   let p26:=fun hu=>k307 p25 hu
   let p27:=nn (fun hu=>k84 p22 hu p26)
   let p28:=fun hu=>k121 hu p27
   let p29:=nn (fun hu=>k35 p21 p28 hu)
   let p30:=fun hu=>k305 hu p29
   let p31:=fun hu=>k223 hu p0
   let p32:=fun hu=>k423 hu p30 p17 p31
   let p33:=fun hu=>k213 hu a1
   let p34:=nn (fun hu=>k384 hu p16 p17 p32 p33)
   let p35:=fun hu=>k238 hu p34
   let p36:=nn (fun hu=>k21 p35 hu p33)
   let p37:=fun hu=>k206 p36 hu
   let p38:=nn (fun hu=>k421 p32 hu p0 p3 p33)
   let p39:=fun hu=>k165 p38 hu
   let p40:=nn (fun hu=>k41 hu p37 p39)
   let p41:=fun hu=>k297 p40 hu
   let p42:=fun hu=>k198 hu a1
   let p43:=nn (fun hu=>k92 p41 hu p42)
   let p44:=fun hu=>k273 hu p43
   let p45:=fun hu=>k111 p38 hu
   let p46:=nn (fun hu=>k76 hu p44 p45)
   let p47:=fun hu=>k168 p0 hu
   let p48:=fun hu=>k333 hu a0
   let p49:=nn (fun hu=>k87 hu p47 p48)
   let p50:=fun hu=>k199 hu p49
   let p51:=fun hu=>k104 hu a0
   let p52:=nn (fun hu=>k386 p38 p50 hu p44 p51)
   let p53:=fun hu=>k229 hu p43
   let p54:=fun hu=>k310 hu a0
   let p55:=nn (fun hu=>k418 p52 hu p53 p54)
   k280 p46 p55
  have k425:c 21 = 0 → c 13 = 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k134 a1 hu
   let p1:=fun hu=>k265 a1 hu
   let p2:=fun hu=>k205 hu a0
   let p3:=fun hu=>k213 hu a3
   let p4:=nn (fun hu=>k21 p2 hu p3)
   let p5:=fun hu=>k239 p4 hu
   let p6:=fun hu=>k190 hu a0
   let p7:=fun hu=>k358 hu
   let p8:=fun hu=>k177 a2 hu
   let p9:=nn (fun hu=>k83 p7 hu p8)
   let p10:=fun hu=>k142 hu p9
   let p11:=nn (fun hu=>k29 p6 p10 hu)
   let p12:=fun hu=>k252 p11 hu
   let p13:=nn (fun hu=>k57 hu p5 p12)
   let p14:=fun hu=>k145 p13 hu
   let p15:=fun hu=>k360 hu
   let p16:=fun hu=>k129 hu p11
   let p17:=nn (fun hu=>k20 p15 hu p16)
   let p18:=fun hu=>k341 p17 hu
   let p19:=nn (fun hu=>k85 p14 p18 hu)
   let p20:=fun hu=>k277 hu p19
   let p21:=nn (fun hu=>k63 hu p1 p20)
   let p22:=fun hu=>k118 hu p21
   let p23:=fun hu=>k367 hu
   let p24:=nn (fun hu=>k2 p22 p23 hu)
   let p25:=fun hu=>k271 p24 hu
   let p26:=nn (fun hu=>k39 hu p0 p25)
   let p27:=fun hu=>k179 p26 hu
   let p28:=fun hu=>k424 hu a3
   let p29:=nn (fun hu=>k98 p27 hu p28)
   let p30:=fun hu=>k103 hu p29
   let p31:=fun hu=>k309 hu p29
   let p32:=fun hu=>k161 p26 hu
   let p33:=fun hu=>k353 hu
   let p34:=nn (fun hu=>k49 p32 p33 hu)
   let p35:=fun hu=>k317 p34 hu
   let p36:=nn (fun hu=>k89 hu p31 p35)
   let p37:=fun hu=>k150 hu p36
   let p38:=fun hu=>k297 a0 hu
   let p39:=fun hu=>k198 hu a3
   let p40:=nn (fun hu=>k92 p38 hu p39)
   let p41:=fun hu=>k273 hu p40
   let p42:=fun hu=>k111 a2 hu
   let p43:=nn (fun hu=>k76 hu p41 p42)
   let p44:=fun hu=>k280 p43 hu
   let p45:=fun hu=>k229 hu p40
   let p46:=fun hu=>k418 hu p44 p45 p35
   let p47:=nn (fun hu=>k18 p37 p46 hu)
   let p48:=fun hu=>k172 p47 hu
   let p49:=nn (fun hu=>k44 hu p30 p48)
   let p50:=fun hu=>k370 hu p44 p46 p48
   let p51:=fun hu=>k130 p43 hu
   let p52:=fun hu=>k361 hu
   let p53:=fun hu=>k226 a2 hu
   let p54:=nn (fun hu=>k40 p52 hu p53)
   let p55:=fun hu=>k203 p54 hu
   let p56:=nn (fun hu=>k86 p51 p55 hu)
   let p57:=fun hu=>k184 hu p56
   let p58:=nn (fun hu=>k74 hu p50 p57)
   k173 p49 p58
  have k426:c 37 = 2 → c 14 ≠ 1 → c 40 ≠ 1 → c 24 ≠ 2 → c 26 ≠ 0 → c 17 ≠ 1 → c 22 ≠ 2 → c 42 ≠ 1 → c 8 ≠ 2 → c 41 ≠ 0 → c 29 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k288 a0 hu
   let p1:=nn (fun hu=>k79 hu a7 p0)
   let p2:=fun hu=>k324 hu p1
   let p3:=nn (fun hu=>k74 p2 a2 hu)
   let p4:=fun hu=>k187 hu p3
   let p5:=fun hu=>k378 hu p4 a5
   let p6:=nn (fun hu=>k50 a4 hu p5)
   let p7:=fun hu=>k219 hu p6
   let p8:=nn (fun hu=>k47 hu p7 a3)
   let p9:=fun hu=>k213 hu a11
   let p10:=fun hu=>k372 p8 p5 a10 hu p9
   let p11:=fun hu=>k114 hu a11
   let p12:=nn (fun hu=>k95 hu p10 p11)
   let p13:=fun hu=>k343 hu p12
   let p14:=fun hu=>k355 hu
   let p15:=fun hu=>k292 p8 hu
   let p16:=fun hu=>k147 hu p12
   let p17:=fun hu=>k257 hu a11
   let p18:=nn (fun hu=>k404 a0 a9 hu a5 p15 a4 p13 p16 a6 p17)
   let p19:=fun hu=>k328 p18 hu
   let p20:=nn (fun hu=>k27 p19 a1 hu)
   let p21:=fun hu=>k215 hu p20
   let p22:=nn (fun hu=>k24 p14 hu p21)
   let p23:=fun hu=>k216 hu p22
   let p24:=fun hu=>k403 hu p23 p17
   let p25:=fun hu=>k364 hu
   let p26:=fun hu=>k354 hu
   let p27:=fun hu=>k193 hu p6
   let p28:=nn (fun hu=>k30 p26 p27 hu)
   let p29:=fun hu=>k236 p28 hu
   let p30:=nn (fun hu=>k53 p15 hu p29)
   let p31:=fun hu=>k336 hu p30
   let p32:=nn (fun hu=>k16 hu p31 a8)
   let p33:=nn (fun hu=>k374 p32 p29 hu)
   let p34:=fun hu=>k121 p33 hu
   let p35:=nn (fun hu=>k84 p25 p34 hu)
   let p36:=fun hu=>k307 hu p35
   k65 p13 p24 p36
  have k427:c 42 = 0 → c 36 ≠ 0 → c 3 ≠ 1 → c 14 ≠ 1 → c 40 ≠ 1 → c 24 ≠ 2 → c 26 ≠ 0 → c 17 ≠ 1 → c 9 ≠ 1 → c 8 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k324 hu a0
   let p1:=nn (fun hu=>k74 p0 a4 hu)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k378 hu p2 a7
   let p4:=nn (fun hu=>k50 a6 hu p3)
   let p5:=fun hu=>k219 hu p4
   let p6:=nn (fun hu=>k47 hu p5 a5)
   let p7:=fun hu=>k292 p6 hu
   let p8:=fun hu=>k354 hu
   let p9:=fun hu=>k193 hu p4
   let p10:=nn (fun hu=>k30 p8 p9 hu)
   let p11:=fun hu=>k236 p10 hu
   let p12:=nn (fun hu=>k53 p7 hu p11)
   let p13:=fun hu=>k336 hu p12
   let p14:=nn (fun hu=>k16 hu p13 a9)
   let p15:=nn (fun hu=>k374 p14 p11 hu)
   let p16:=fun hu=>k364 hu
   let p17:=fun hu=>k355 hu
   let p18:=fun hu=>k338 hu a0
   let p19:=nn (fun hu=>k18 p18 a8 hu)
   let p20:=fun hu=>k249 hu p19
   let p21:=nn (fun hu=>k5 hu a2 p20)
   let p22:=fun hu=>k328 p21 hu
   let p23:=nn (fun hu=>k27 p22 a3 hu)
   let p24:=fun hu=>k215 hu p23
   let p25:=nn (fun hu=>k24 p17 hu p24)
   let p26:=fun hu=>k216 hu p25
   let p27:=fun hu=>k403 hu p26 a10
   let p28:=nn (fun hu=>k65 a1 p27 hu)
   let p29:=fun hu=>k307 p28 hu
   let p30:=nn (fun hu=>k84 p16 hu p29)
   k121 p15 p30
  have k428:c 14 ≠ 1 → c 40 ≠ 1 → c 24 ≠ 2 → c 26 ≠ 0 → c 17 ≠ 1 → c 9 ≠ 1 → c 22 ≠ 2 → c 42 ≠ 1 → c 8 ≠ 2 → c 41 ≠ 0 → c 37 ≠ 0 → c 29 ≠ 0 → c 47 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
   let p0:=fun hu=>k426 hu a0 a1 a2 a3 a4 a6 a7 a8 a9 a11 a13
   let p1:=nn (fun hu=>k69 a10 hu p0)
   let p2:=fun hu=>k351 hu p1
   let p3:=fun hu=>k257 hu a13
   let p4:=nn (fun hu=>k58 hu p2 p3)
   let p5:=fun hu=>k153 p4 hu
   let p6:=fun hu=>k359 hu
   let p7:=fun hu=>k259 hu p4
   let p8:=fun hu=>k348 hu p1
   let p9:=fun hu=>k427 hu p5 p8 a0 a1 a2 a3 a4 a5 a8 p3
   let p10:=nn (fun hu=>k79 p9 a7 hu)
   let p11:=fun hu=>k340 hu p10
   let p12:=nn (fun hu=>k18 hu a5 p11)
   let p13:=fun hu=>k247 hu p12
   let p14:=nn (fun hu=>k5 p13 p8 hu)
   let p15:=fun hu=>k320 p14 hu
   let p16:=nn (fun hu=>k8 p7 hu p15)
   let p17:=fun hu=>k311 hu p16
   let p18:=nn (fun hu=>k3 p6 p17 hu)
   let p19:=fun hu=>k189 p18 hu
   let p20:=nn (fun hu=>k65 p5 hu p19)
   let p21:=fun hu=>k344 p20 hu
   let p22:=fun hu=>k114 hu a13
   let p23:=nn (fun hu=>k95 hu p21 p22)
   let p24:=fun hu=>k147 hu p23
   let p25:=fun hu=>k364 hu
   let p26:=fun hu=>k306 p20 hu
   let p27:=nn (fun hu=>k84 p25 p26 hu)
   let p28:=fun hu=>k122 hu p27
   let p29:=nn (fun hu=>k35 p24 hu p28)
   let p30:=fun hu=>k304 hu p29
   let p31:=nn (fun hu=>k16 hu p30 a8)
   let p32:=fun hu=>k335 p31 hu
   let p33:=fun hu=>k354 hu
   let p34:=fun hu=>k326 hu p10
   let p35:=nn (fun hu=>k74 hu a1 p34)
   let p36:=nn (fun hu=>k394 p35 hu a12)
   let p37:=nn (fun hu=>k369 p36 hu a4)
   let p38:=fun hu=>k194 hu p37
   let p39:=nn (fun hu=>k30 p33 hu p38)
   let p40:=fun hu=>k235 p39 hu
   let p41:=fun hu=>k357 hu
   let p42:=fun hu=>k278 p29 hu
   let p43:=nn (fun hu=>k62 p41 p42 hu)
   let p44:=fun hu=>k296 hu p43
   k53 p32 p40 p44
  have k429:c 17 = 0 → c 9 ≠ 1 → c 22 ≠ 2 → c 42 ≠ 1 → c 8 ≠ 2 → c 41 ≠ 0 → c 37 ≠ 0 → c 29 ≠ 0 → c 48 ≠ 1 → c 47 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k283 a0 hu
   let p1:=nn (fun hu=>k44 p0 hu a2)
   let p2:=fun hu=>k174 p1 hu
   let p3:=fun hu=>k199 a0 hu
   let p4:=nn (fun hu=>k87 p3 a8 hu)
   let p5:=fun hu=>k244 hu p4
   let p6:=fun hu=>k313 a0 hu
   let p7:=fun hu=>k32 a0 hu
   let p8:=nn (fun hu=>k428 hu p2 p5 p6 p7 a1 a2 a3 a4 a5 a6 a7 a9 a10)
   let p9:=nn (fun hu=>k400 p8 hu)
   let p10:=fun hu=>k152 hu p9
   let p11:=nn (fun hu=>k18 hu a1 p10)
   let p12:=fun hu=>k338 p11 hu
   let p13:=nn (fun hu=>k79 p12 a3 hu)
   let p14:=fun hu=>k288 hu p13
   let p15:=nn (fun hu=>k69 a6 hu p14)
   let p16:=fun hu=>k351 hu p15
   let p17:=fun hu=>k257 hu a10
   let p18:=nn (fun hu=>k58 hu p16 p17)
   let p19:=fun hu=>k153 p18 hu
   let p20:=fun hu=>k359 hu
   let p21:=fun hu=>k259 hu p18
   let p22:=fun hu=>k355 hu
   let p23:=fun hu=>k214 hu p8
   let p24:=nn (fun hu=>k24 p22 p23 hu)
   let p25:=fun hu=>k217 hu p24
   let p26:=nn (fun hu=>k8 p21 hu p25)
   let p27:=fun hu=>k311 hu p26
   let p28:=nn (fun hu=>k3 p20 p27 hu)
   let p29:=fun hu=>k189 p28 hu
   let p30:=nn (fun hu=>k65 p19 hu p29)
   let p31:=fun hu=>k344 p30 hu
   let p32:=fun hu=>k114 hu a10
   let p33:=nn (fun hu=>k95 hu p31 p32)
   let p34:=fun hu=>k147 hu p33
   let p35:=fun hu=>k364 hu
   let p36:=fun hu=>k306 p30 hu
   let p37:=nn (fun hu=>k84 p35 p36 hu)
   let p38:=fun hu=>k122 hu p37
   let p39:=nn (fun hu=>k35 p34 hu p38)
   let p40:=fun hu=>k304 hu p39
   let p41:=nn (fun hu=>k16 hu p40 a4)
   let p42:=fun hu=>k335 p41 hu
   let p43:=fun hu=>k354 hu
   let p44:=fun hu=>k326 hu p13
   let p45:=nn (fun hu=>k74 hu p2 p44)
   let p46:=nn (fun hu=>k394 p45 hu a9)
   let p47:=nn (fun hu=>k369 p46 hu p7)
   let p48:=fun hu=>k194 hu p47
   let p49:=nn (fun hu=>k30 p43 hu p48)
   let p50:=fun hu=>k235 p49 hu
   let p51:=fun hu=>k357 hu
   let p52:=fun hu=>k278 p39 hu
   let p53:=nn (fun hu=>k62 p51 p52 hu)
   let p54:=fun hu=>k296 hu p53
   k53 p42 p50 p54
  have k430:c 9 = 0 → c 17 ≠ 0 → c 9 ≠ 1 → c 22 ≠ 2 → c 42 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k338 a0 hu
   let p1:=fun hu=>k370 hu p0 a2 a3
   let p2:=nn (fun hu=>k79 p0 a4 hu)
   let p3:=fun hu=>k326 hu p2
   let p4:=nn (fun hu=>k74 hu p1 p3)
   let p5:=fun hu=>k170 a0 hu
   let p6:=nn (fun hu=>k44 p5 hu a3)
   let p7:=fun hu=>k284 hu p6
   let p8:=nn (fun hu=>k31 a1 p7 hu)
   let p9:=fun hu=>k117 p8 hu
   k394 p4 p9 a5
  have k431:c 9 ≠ 1 → c 22 ≠ 2 → c 49 ≠ 0 → c 42 ≠ 1 → c 8 ≠ 2 → c 41 ≠ 0 → c 37 ≠ 0 → c 29 ≠ 0 → c 48 ≠ 1 → c 47 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k429 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a10
   let p1:=fun hu=>k430 hu p0 a0 a1 a3 a9
   let p2:=nn (fun hu=>k18 p1 a0 hu)
   let p3:=fun hu=>k152 p2 hu
   let p4:=nn (fun hu=>k89 a2 hu p3)
   let p5:=fun hu=>k309 p4 hu
   let p6:=fun hu=>k424 hu a10
   let p7:=nn (fun hu=>k98 hu p5 p6)
   let p8:=fun hu=>k102 hu p7
   let p9:=nn (fun hu=>k44 p8 hu a1)
   let p10:=fun hu=>k284 hu p9
   let p11:=fun hu=>k331 hu p7
   let p12:=nn (fun hu=>k87 p11 a8 hu)
   let p13:=fun hu=>k201 hu p12
   k31 p0 p10 p13
  have k432:c 18 = 1 → c 24 ≠ 0 → c 8 ≠ 2 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k304 hu a0
   let p1:=nn (fun hu=>k16 hu p0 a2)
   let p2:=fun hu=>k335 p1 hu
   let p3:=fun hu=>k357 hu
   let p4:=fun hu=>k278 a0 hu
   let p5:=nn (fun hu=>k62 p3 p4 hu)
   let p6:=fun hu=>k296 hu p5
   let p7:=nn (fun hu=>k53 p2 hu p6)
   let p8:=fun hu=>k293 hu p7
   let p9:=fun hu=>k208 hu p1
   let p10:=nn (fun hu=>k13 p9 a3 hu)
   let p11:=fun hu=>k127 p10 hu
   k47 a1 p8 p11
  have k433:c 5 = 2 → c 14 ≠ 2 → c 3 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k320 hu a0
   let p1:=nn (fun hu=>k5 hu a2 p0)
   let p2:=fun hu=>k328 p1 hu
   let p3:=fun hu=>k355 hu
   let p4:=fun hu=>k217 a0 hu
   let p5:=nn (fun hu=>k24 p3 hu p4)
   let p6:=fun hu=>k214 p5 hu
   k27 p2 p6 a1
  have k434:c 36 = 1 → c 18 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k344 a0 hu
   let p1:=nn (fun hu=>k95 hu p0 a2)
   let p2:=fun hu=>k147 hu p1
   let p3:=fun hu=>k364 hu
   let p4:=fun hu=>k306 a0 hu
   let p5:=nn (fun hu=>k84 p3 p4 hu)
   let p6:=fun hu=>k122 hu p5
   k35 p2 a1 p6
  have k435:c 5 = 0 → c 3 ≠ 1 → c 37 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k259 a0 hu
   let p1:=nn (fun hu=>k58 p0 hu a3)
   let p2:=fun hu=>k351 p1 hu
   let p3:=fun hu=>k318 hu a0
   let p4:=nn (fun hu=>k5 p3 a1 hu)
   let p5:=fun hu=>k349 p4 hu
   k69 a2 p2 p5
  have k436:c 22 ≠ 2 → c 49 ≠ 0 → c 42 ≠ 1 → c 8 ≠ 2 → c 41 ≠ 0 → c 37 ≠ 0 → c 29 ≠ 0 → c 7 ≠ 1 → c 48 ≠ 1 → c 47 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k431 hu a0 a1 a2 a3 a4 a5 a6 a8 a9 a10)
   let p1:=fun hu=>k248 hu p0
   let p2:=fun hu=>k257 hu a10
   let p3:=fun hu=>k435 hu p1 a5 p2
   let p4:=fun hu=>k151 p0 hu
   let p5:=nn (fun hu=>k89 a1 p4 hu)
   let p6:=fun hu=>k233 hu p5
   let p7:=fun hu=>k433 hu p6 p1
   let p8:=nn (fun hu=>k8 p3 hu p7)
   let p9:=fun hu=>k260 p8 hu
   let p10:=nn (fun hu=>k58 hu p9 p2)
   let p11:=fun hu=>k153 p10 hu
   let p12:=fun hu=>k359 hu
   let p13:=fun hu=>k311 hu p8
   let p14:=nn (fun hu=>k3 p12 p13 hu)
   let p15:=fun hu=>k189 p14 hu
   let p16:=nn (fun hu=>k65 p11 hu p15)
   let p17:=fun hu=>k114 hu a10
   let p18:=nn (fun hu=>k434 p16 hu p17)
   let p19:=nn (fun hu=>k432 p18 hu a3 a7)
   let p20:=fun hu=>k218 p19 hu
   let p21:=fun hu=>k171 p0 hu
   let p22:=nn (fun hu=>k44 hu p21 a0)
   let p23:=fun hu=>k283 hu p22
   let p24:=fun hu=>k242 p19 hu
   let p25:=nn (fun hu=>k87 p24 a8 hu)
   let p26:=fun hu=>k201 hu p25
   let p27:=nn (fun hu=>k31 p23 hu p26)
   let p28:=fun hu=>k314 p27 hu
   let p29:=fun hu=>k354 hu
   let p30:=fun hu=>k292 p19 hu
   let p31:=fun hu=>k357 hu
   let p32:=fun hu=>k278 p18 hu
   let p33:=nn (fun hu=>k62 p31 p32 hu)
   let p34:=fun hu=>k296 hu p33
   let p35:=nn (fun hu=>k53 p30 hu p34)
   let p36:=fun hu=>k235 hu p35
   let p37:=nn (fun hu=>k30 p29 p36 hu)
   let p38:=fun hu=>k194 p37 hu
   k50 p20 p28 p38
  have k437:c 18 = 1 → c 17 ≠ 2 → c 40 ≠ 2 → c 8 ≠ 2 → c 7 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k432 a0 hu a3 a4)
   let p1:=fun hu=>k218 p0 hu
   let p2:=fun hu=>k354 hu
   let p3:=fun hu=>k292 p0 hu
   let p4:=fun hu=>k357 hu
   let p5:=fun hu=>k278 a0 hu
   let p6:=nn (fun hu=>k62 p4 p5 hu)
   let p7:=fun hu=>k296 hu p6
   let p8:=nn (fun hu=>k53 p3 hu p7)
   let p9:=fun hu=>k235 hu p8
   let p10:=nn (fun hu=>k30 p2 p9 hu)
   let p11:=fun hu=>k194 p10 hu
   let p12:=nn (fun hu=>k50 p1 hu p11)
   let p13:=fun hu=>k314 hu p12
   let p14:=nn (fun hu=>k31 hu p13 a1)
   let p15:=fun hu=>k115 p14 hu
   let p16:=fun hu=>k369 hu p11 p13
   let p17:=fun hu=>k394 hu p16 a5
   let p18:=nn (fun hu=>k74 p17 hu a2)
   let p19:=fun hu=>k186 hu p18
   k60 p15 p19 p16
  have k438:c 27 ≠ 2 → c 27 ≠ 0 → c 18 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k374 hu a0 a2
   let p1:=nn (fun hu=>k53 a1 hu a0)
   let p2:=fun hu=>k336 hu p1
   k16 p0 p2 a3
  have k439:c 5 = 1 → c 36 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k260 a0 hu
   let p1:=nn (fun hu=>k58 hu p0 a2)
   let p2:=fun hu=>k153 p1 hu
   let p3:=fun hu=>k359 hu
   let p4:=fun hu=>k311 hu a0
   let p5:=nn (fun hu=>k3 p3 p4 hu)
   let p6:=fun hu=>k189 p5 hu
   k65 p2 a1 p6
  have k440:c 3 = 1 → c 9 ≠ 2 → c 42 ≠ 1 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k18 hu p0 a1)
   let p2:=fun hu=>k338 p1 hu
   let p3:=fun hu=>k348 a0 hu
   let p4:=nn (fun hu=>k69 a3 p3 hu)
   let p5:=fun hu=>k288 p4 hu
   k79 p2 a2 p5
  have k441:c 13 = 1 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k353 hu
   let p1:=fun hu=>k425 hu a0 a2 a3
   let p2:=fun hu=>k165 a2 hu
   let p3:=nn (fun hu=>k41 p1 hu p2)
   let p4:=fun hu=>k206 hu p3
   let p5:=fun hu=>k213 hu a3
   let p6:=nn (fun hu=>k21 hu p4 p5)
   let p7:=fun hu=>k238 p6 hu
   let p8:=nn (fun hu=>k396 a0 p7 a1 hu p5)
   let p9:=fun hu=>k162 p8 hu
   let p10:=nn (fun hu=>k49 hu p0 p9)
   let p11:=fun hu=>k316 p10 hu
   let p12:=fun hu=>k298 p3 hu
   let p13:=fun hu=>k198 hu a3
   let p14:=nn (fun hu=>k92 hu p12 p13)
   let p15:=fun hu=>k272 hu p14
   let p16:=fun hu=>k111 a2 hu
   let p17:=nn (fun hu=>k76 p15 hu p16)
   let p18:=fun hu=>k281 p17 hu
   let p19:=fun hu=>k139 p6 hu
   let p20:=nn (fun hu=>k54 p19 a1 hu)
   let p21:=fun hu=>k302 hu p20
   let p22:=fun hu=>k228 hu p14
   let p23:=fun hu=>k223 hu a0
   let p24:=fun hu=>k168 a0 hu
   let p25:=fun hu=>k361 hu
   let p26:=fun hu=>k226 a2 hu
   let p27:=nn (fun hu=>k40 p25 hu p26)
   let p28:=fun hu=>k203 p27 hu
   let p29:=nn (fun hu=>k436 hu p11 p18 p21 p15 p22 p7 p23 p24 p28 a3)
   let p30:=fun hu=>k172 hu p29
   let p31:=fun hu=>k440 hu p30 p18 p22
   let p32:=fun hu=>k257 hu a3
   let p33:=fun hu=>k435 hu p31 p22 p32
   let p34:=fun hu=>k285 hu p29
   let p35:=fun hu=>k175 p29 hu
   let p36:=fun hu=>k437 hu p34 p35 p21 p23 p28
   let p37:=fun hu=>k114 hu a3
   let p38:=fun hu=>k434 hu p36 p37
   let p39:=fun hu=>k439 hu p38 p32
   let p40:=nn (fun hu=>k8 p33 p39 hu)
   let p41:=fun hu=>k320 hu p40
   let p42:=nn (fun hu=>k5 hu p31 p41)
   let p43:=fun hu=>k247 p42 hu
   let p44:=nn (fun hu=>k18 p43 hu p30)
   let p45:=nn (fun hu=>k433 p40 hu p31)
   let p46:=fun hu=>k233 p45 hu
   let p47:=nn (fun hu=>k89 p11 hu p46)
   k151 p44 p47
  have k442:c 18 ≠ 1 → c 8 ≠ 2 → c 23 ≠ 2 → c 29 ≠ 0 → c 9 = 1 → c 5 ≠ 0 → c 13 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k151 a4 hu
   let p1:=fun hu=>k114 hu a7
   let p2:=fun hu=>k434 hu a0 p1
   let p3:=fun hu=>k257 hu a7
   let p4:=fun hu=>k439 hu p2 p3
   let p5:=nn (fun hu=>k8 a5 p4 hu)
   let p6:=fun hu=>k248 hu a4
   let p7:=nn (fun hu=>k433 p5 hu p6)
   let p8:=fun hu=>k233 p7 hu
   let p9:=nn (fun hu=>k89 hu p0 p8)
   let p10:=fun hu=>k308 p9 hu
   let p11:=fun hu=>k424 hu a7
   let p12:=nn (fun hu=>k98 p10 hu p11)
   let p13:=fun hu=>k332 hu p12
   let p14:=fun hu=>k180 hu p12
   let p15:=fun hu=>k316 hu p9
   let p16:=fun hu=>k353 hu
   let p17:=nn (fun hu=>k49 p15 p16 hu)
   let p18:=fun hu=>k162 hu p17
   let p19:=nn (fun hu=>k39 hu p14 p18)
   let p20:=fun hu=>k133 hu p19
   let p21:=nn (fun hu=>k25 p20 a6 hu)
   let p22:=fun hu=>k169 p21 hu
   let p23:=nn (fun hu=>k87 hu p13 p22)
   let p24:=fun hu=>k242 hu p23
   let p25:=fun hu=>k224 hu p21
   let p26:=fun hu=>k375 hu p25 a3 a6
   let p27:=nn (fun hu=>k46 hu p26 a2)
   let p28:=fun hu=>k289 hu p27
   let p29:=fun hu=>k398 hu p28 a6 p22
   let p30:=nn (fun hu=>k47 p24 p29 hu)
   let p31:=fun hu=>k294 p30 hu
   let p32:=fun hu=>k374 hu p31 a0
   let p33:=nn (fun hu=>k13 p28 hu p25)
   let p34:=fun hu=>k209 p33 hu
   k16 p32 p34 a1
  have k443:c 49 ≠ 2 → c 14 ≠ 2 → c 49 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k89 hu a2 a0)
   let p1:=fun hu=>k231 hu p0
   let p2:=fun hu=>k400 hu a0
   k27 p1 p2 a1
  have k444:c 17 ≠ 1 → c 26 ≠ 2 → c 22 = 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k285 hu a2
   let p1:=nn (fun hu=>k31 hu a0 p0)
   let p2:=fun hu=>k115 p1 hu
   let p3:=fun hu=>k369 hu a1 a0
   let p4:=fun hu=>k394 hu p3 a3
   let p5:=fun hu=>k175 a2 hu
   let p6:=nn (fun hu=>k74 p4 hu p5)
   let p7:=fun hu=>k186 hu p6
   k60 p2 p7 p3
  have k445:c 48 = 0 → c 19 ≠ 0 → c 13 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k331 a0 hu
   let p1:=nn (fun hu=>k98 p0 hu a3)
   let p2:=fun hu=>k180 hu p1
   let p3:=fun hu=>k167 hu a0
   let p4:=nn (fun hu=>k25 p3 a2 hu)
   let p5:=fun hu=>k135 p4 hu
   k39 a1 p2 p5
  have k446:c 11 = 0 → c 9 = 1 → c 22 = 2 → c 5 ≠ 0 → c 13 ≠ 1 → c 28 ≠ 1 → c 47 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k353 hu
   let p1:=fun hu=>k355 hu
   let p2:=fun hu=>k139 a0 hu
   let p3:=nn (fun hu=>k54 p2 a5 hu)
   let p4:=fun hu=>k302 hu p3
   let p5:=fun hu=>k238 a0 hu
   let p6:=fun hu=>k23 a0 hu
   let p7:=fun hu=>k373 hu p5 a5 p6
   let p8:=nn (fun hu=>k442 hu p4 p7 p5 a1 a3 a4 a7)
   let p9:=fun hu=>k148 p8 hu
   let p10:=fun hu=>k114 hu a7
   let p11:=nn (fun hu=>k95 hu p9 p10)
   let p12:=fun hu=>k343 hu p11
   let p13:=fun hu=>k364 hu
   let p14:=fun hu=>k121 p8 hu
   let p15:=nn (fun hu=>k84 p13 p14 hu)
   let p16:=fun hu=>k307 hu p15
   let p17:=nn (fun hu=>k65 p12 hu p16)
   let p18:=fun hu=>k257 hu a7
   let p19:=nn (fun hu=>k403 p17 hu p18)
   let p20:=fun hu=>k216 p19 hu
   let p21:=nn (fun hu=>k24 p1 p20 hu)
   let p22:=fun hu=>k215 p21 hu
   let p23:=fun hu=>k151 a1 hu
   let p24:=nn (fun hu=>k443 hu p22 p23)
   let p25:=fun hu=>k317 hu p24
   let p26:=nn (fun hu=>k49 hu p0 p25)
   let p27:=fun hu=>k161 hu p26
   let p28:=fun hu=>k104 a2 hu
   let p29:=fun hu=>k445 hu p27 a4 p28
   let p30:=fun hu=>k354 hu
   let p31:=fun hu=>k304 hu p8
   let p32:=nn (fun hu=>k16 hu p31 p4)
   let p33:=fun hu=>k335 p32 hu
   let p34:=fun hu=>k357 hu
   let p35:=fun hu=>k278 p8 hu
   let p36:=nn (fun hu=>k62 p34 p35 hu)
   let p37:=fun hu=>k296 hu p36
   let p38:=nn (fun hu=>k53 p33 hu p37)
   let p39:=fun hu=>k235 hu p38
   let p40:=nn (fun hu=>k30 p30 p39 hu)
   let p41:=fun hu=>k194 p40 hu
   let p42:=nn (fun hu=>k444 hu p41 a2 a6)
   let p43:=fun hu=>k200 p42 hu
   let p44:=fun hu=>k314 p42 hu
   let p45:=nn (fun hu=>k50 hu p44 p41)
   let p46:=fun hu=>k218 hu p45
   let p47:=fun hu=>k285 hu a2
   let p48:=fun hu=>k175 a2 hu
   let p49:=nn (fun hu=>k437 p8 p47 p48 p4 hu a6)
   let p50:=fun hu=>k126 p49 hu
   let p51:=nn (fun hu=>k47 p46 p50 hu)
   let p52:=fun hu=>k244 p51 hu
   k87 p29 p43 p52
  have k447:c 9 = 1 → c 22 = 2 → c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k441 hu a3 a4 a5
   let p1:=fun hu=>k361 hu
   let p2:=fun hu=>k226 a4 hu
   let p3:=nn (fun hu=>k40 p1 hu p2)
   let p4:=fun hu=>k203 p3 hu
   let p5:=fun hu=>k446 hu a0 a1 a2 p0 a3 p4 a5
   let p6:=fun hu=>k213 hu a5
   let p7:=nn (fun hu=>k21 p5 hu p6)
   let p8:=fun hu=>k206 p7 hu
   let p9:=fun hu=>k165 a4 hu
   let p10:=nn (fun hu=>k41 hu p8 p9)
   let p11:=fun hu=>k297 p10 hu
   let p12:=fun hu=>k198 hu a5
   let p13:=nn (fun hu=>k92 p11 hu p12)
   let p14:=fun hu=>k229 hu p13
   let p15:=fun hu=>k273 hu p13
   let p16:=fun hu=>k111 a4 hu
   let p17:=nn (fun hu=>k76 hu p15 p16)
   let p18:=fun hu=>k280 p17 hu
   let p19:=fun hu=>k339 a0 hu
   let p20:=nn (fun hu=>k79 p18 p19 hu)
   let p21:=fun hu=>k288 hu p20
   let p22:=nn (fun hu=>k69 hu p14 p21)
   let p23:=fun hu=>k350 hu p22
   let p24:=nn (fun hu=>k418 a0 p18 p14 hu)
   let p25:=fun hu=>k233 hu p24
   let p26:=fun hu=>k248 hu a0
   let p27:=fun hu=>k433 hu p25 p26
   let p28:=nn (fun hu=>k8 a2 hu p27)
   let p29:=fun hu=>k260 p28 hu
   let p30:=fun hu=>k257 hu a5
   k58 p23 p29 p30
  have k448:c 36 = 1 → c 48 ≠ 0 → c 22 = 2 → c 28 ≠ 1 → c 47 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k354 hu
   let p1:=nn (fun hu=>k434 a0 hu a5)
   let p2:=fun hu=>k304 hu p1
   let p3:=fun hu=>k344 a0 hu
   let p4:=nn (fun hu=>k95 hu p3 a5)
   let p5:=fun hu=>k136 hu p4
   let p6:=nn (fun hu=>k54 p5 a3 hu)
   let p7:=fun hu=>k302 hu p6
   let p8:=nn (fun hu=>k16 hu p2 p7)
   let p9:=fun hu=>k335 p8 hu
   let p10:=fun hu=>k357 hu
   let p11:=fun hu=>k278 p1 hu
   let p12:=nn (fun hu=>k62 p10 p11 hu)
   let p13:=fun hu=>k296 hu p12
   let p14:=nn (fun hu=>k53 p9 hu p13)
   let p15:=fun hu=>k235 hu p14
   let p16:=nn (fun hu=>k30 p0 p15 hu)
   let p17:=fun hu=>k194 p16 hu
   let p18:=nn (fun hu=>k444 hu p17 a2 a4)
   let p19:=fun hu=>k314 p18 hu
   let p20:=nn (fun hu=>k50 hu p19 p17)
   let p21:=fun hu=>k218 hu p20
   let p22:=fun hu=>k285 hu a2
   let p23:=fun hu=>k175 a2 hu
   let p24:=nn (fun hu=>k437 p1 p22 p23 p7 hu a4)
   let p25:=fun hu=>k126 p24 hu
   let p26:=fun hu=>k200 p18 hu
   let p27:=nn (fun hu=>k87 a1 p26 hu)
   let p28:=fun hu=>k244 hu p27
   k47 p21 p25 p28
  have k449:c 50 = 0 → c 3 = 1 → c 9 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k272 hu a0
   let p1:=nn (fun hu=>k76 p0 hu a3)
   let p2:=fun hu=>k228 hu a0
   let p3:=nn (fun hu=>k440 a1 a2 hu p2)
   k281 p1 p3
  have k450:c 48 = 2 → c 34 ≠ 2 → c 23 ≠ 0 → c 22 = 2 → c 13 ≠ 1 → c 28 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k169 hu a0
   let p2:=nn (fun hu=>k25 hu a4 p1)
   let p3:=fun hu=>k222 hu p2
   let p4:=fun hu=>k368 hu a1 a2 a4
   let p5:=nn (fun hu=>k13 p3 hu p4)
   let p6:=fun hu=>k126 p5 hu
   let p7:=fun hu=>k244 hu a0
   let p8:=nn (fun hu=>k47 hu p6 p7)
   let p9:=fun hu=>k292 p8 hu
   let p10:=fun hu=>k290 p5 hu
   let p11:=nn (fun hu=>k46 a2 p10 hu)
   let p12:=fun hu=>k107 p11 hu
   let p13:=nn (fun hu=>k54 hu a5 p12)
   let p14:=fun hu=>k300 hu p13
   let p15:=fun hu=>k209 p5 hu
   let p16:=nn (fun hu=>k16 p14 p15 hu)
   let p17:=fun hu=>k337 p16 hu
   let p18:=nn (fun hu=>k53 p9 hu p17)
   let p19:=fun hu=>k235 hu p18
   let p20:=nn (fun hu=>k30 p0 p19 hu)
   let p21:=fun hu=>k194 p20 hu
   let p22:=nn (fun hu=>k444 hu p21 a3 a6)
   let p23:=fun hu=>k218 p8 hu
   let p24:=nn (fun hu=>k50 p23 hu p21)
   k314 p22 p24
  have k451:c 49 = 2 → c 22 = 2 → c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k353 hu
   let p1:=fun hu=>k317 hu a0
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k161 hu p2
   let p4:=fun hu=>k441 hu a3 a4 a5
   let p5:=fun hu=>k104 a1 hu
   let p6:=fun hu=>k445 hu p3 p4 p5
   let p7:=fun hu=>k361 hu
   let p8:=fun hu=>k226 a4 hu
   let p9:=nn (fun hu=>k40 p7 hu p8)
   let p10:=fun hu=>k203 p9 hu
   let p11:=fun hu=>k114 hu a5
   let p12:=fun hu=>k448 hu p6 a1 a3 p10 p11
   let p13:=fun hu=>k257 hu a5
   let p14:=fun hu=>k439 hu p12 p13
   let p15:=nn (fun hu=>k8 a2 p14 hu)
   let p16:=fun hu=>k233 hu a0
   let p17:=nn (fun hu=>k433 p15 p16 hu)
   let p18:=fun hu=>k152 hu a0
   let p19:=fun hu=>k111 a4 hu
   let p20:=fun hu=>k449 hu p17 p18 p19
   let p21:=fun hu=>k198 hu a5
   let p22:=nn (fun hu=>k92 p20 hu p21)
   let p23:=fun hu=>k298 hu p22
   let p24:=fun hu=>k165 a4 hu
   let p25:=nn (fun hu=>k41 hu p23 p24)
   let p26:=fun hu=>k205 hu p25
   let p27:=fun hu=>k213 hu a5
   let p28:=nn (fun hu=>k21 p26 hu p27)
   let p29:=fun hu=>k239 p28 hu
   let p30:=fun hu=>k190 hu p25
   let p31:=fun hu=>k358 hu
   let p32:=fun hu=>k177 a4 hu
   let p33:=nn (fun hu=>k83 p31 hu p32)
   let p34:=fun hu=>k142 hu p33
   let p35:=nn (fun hu=>k29 p30 p34 hu)
   let p36:=fun hu=>k252 p35 hu
   let p37:=nn (fun hu=>k57 hu p29 p36)
   let p38:=fun hu=>k145 p37 hu
   let p39:=fun hu=>k360 hu
   let p40:=fun hu=>k129 hu p35
   let p41:=nn (fun hu=>k20 p39 hu p40)
   let p42:=fun hu=>k341 p41 hu
   let p43:=nn (fun hu=>k85 p38 p42 hu)
   let p44:=fun hu=>k277 hu p43
   let p45:=fun hu=>k158 hu p37
   let p46:=fun hu=>k450 hu p44 p45 a1 p4 a3 p10
   let p47:=nn (fun hu=>k87 p6 hu p46)
   let p48:=fun hu=>k243 hu p47
   let p49:=fun hu=>k200 hu p47
   let p50:=nn (fun hu=>k444 p49 hu a1 p10)
   let p51:=fun hu=>k220 hu p50
   let p52:=nn (fun hu=>k47 hu p48 p51)
   let p53:=fun hu=>k125 hu p52
   let p54:=fun hu=>k368 hu p44 p45 p4
   let p55:=nn (fun hu=>k13 p53 hu p54)
   let p56:=fun hu=>k209 p55 hu
   let p57:=fun hu=>k292 p52 hu
   let p58:=fun hu=>k354 hu
   let p59:=fun hu=>k194 hu p50
   let p60:=nn (fun hu=>k30 p58 hu p59)
   let p61:=fun hu=>k235 p60 hu
   let p62:=nn (fun hu=>k53 p57 p61 hu)
   let p63:=fun hu=>k337 hu p62
   let p64:=nn (fun hu=>k16 hu p56 p63)
   let p65:=fun hu=>k300 p64 hu
   let p66:=fun hu=>k290 p55 hu
   let p67:=nn (fun hu=>k46 p45 p66 hu)
   let p68:=fun hu=>k107 p67 hu
   k54 p65 a3 p68
  have k452:c 22 = 2 → c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k447 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k172 hu a0
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k150 p2 hu
   let p4:=fun hu=>k451 hu a0 a1 a2 a3 a4
   let p5:=nn (fun hu=>k89 p3 hu p4)
   let p6:=fun hu=>k309 p5 hu
   let p7:=fun hu=>k104 a0 hu
   let p8:=nn (fun hu=>k98 hu p6 p7)
   let p9:=fun hu=>k331 hu p8
   let p10:=fun hu=>k247 hu p2
   let p11:=fun hu=>k361 hu
   let p12:=fun hu=>k226 a3 hu
   let p13:=nn (fun hu=>k40 p11 hu p12)
   let p14:=fun hu=>k203 p13 hu
   let p15:=fun hu=>k114 hu a4
   let p16:=fun hu=>k448 hu p9 a0 a2 p14 p15
   let p17:=fun hu=>k257 hu a4
   let p18:=fun hu=>k439 hu p16 p17
   let p19:=nn (fun hu=>k8 a1 p18 hu)
   let p20:=fun hu=>k320 hu p19
   let p21:=nn (fun hu=>k5 p10 hu p20)
   let p22:=fun hu=>k111 a3 hu
   let p23:=fun hu=>k449 hu p21 p1 p22
   let p24:=fun hu=>k198 hu a4
   let p25:=nn (fun hu=>k92 p23 hu p24)
   let p26:=fun hu=>k298 hu p25
   let p27:=fun hu=>k165 a3 hu
   let p28:=nn (fun hu=>k41 hu p26 p27)
   let p29:=fun hu=>k205 hu p28
   let p30:=fun hu=>k213 hu a4
   let p31:=nn (fun hu=>k21 p29 hu p30)
   let p32:=fun hu=>k239 p31 hu
   let p33:=fun hu=>k190 hu p28
   let p34:=fun hu=>k358 hu
   let p35:=fun hu=>k177 a3 hu
   let p36:=nn (fun hu=>k83 p34 hu p35)
   let p37:=fun hu=>k142 hu p36
   let p38:=nn (fun hu=>k29 p33 p37 hu)
   let p39:=fun hu=>k252 p38 hu
   let p40:=nn (fun hu=>k57 hu p32 p39)
   let p41:=fun hu=>k145 p40 hu
   let p42:=fun hu=>k360 hu
   let p43:=fun hu=>k129 hu p38
   let p44:=nn (fun hu=>k20 p42 hu p43)
   let p45:=fun hu=>k341 p44 hu
   let p46:=nn (fun hu=>k85 p41 p45 hu)
   let p47:=fun hu=>k277 hu p46
   let p48:=fun hu=>k158 hu p40
   let p49:=fun hu=>k441 hu a2 a3 a4
   let p50:=fun hu=>k450 hu p47 p48 a0 p49 a2 p14
   let p51:=nn (fun hu=>k87 p9 hu p50)
   let p52:=fun hu=>k243 hu p51
   let p53:=fun hu=>k200 hu p51
   let p54:=nn (fun hu=>k444 p53 hu a0 p14)
   let p55:=fun hu=>k220 hu p54
   let p56:=nn (fun hu=>k47 hu p52 p55)
   let p57:=fun hu=>k125 hu p56
   let p58:=fun hu=>k368 hu p47 p48 p49
   let p59:=nn (fun hu=>k13 p57 hu p58)
   let p60:=fun hu=>k209 p59 hu
   let p61:=fun hu=>k292 p56 hu
   let p62:=fun hu=>k354 hu
   let p63:=fun hu=>k194 hu p54
   let p64:=nn (fun hu=>k30 p62 hu p63)
   let p65:=fun hu=>k235 p64 hu
   let p66:=nn (fun hu=>k53 p61 p65 hu)
   let p67:=fun hu=>k337 hu p66
   let p68:=nn (fun hu=>k16 hu p60 p67)
   let p69:=fun hu=>k300 p68 hu
   let p70:=fun hu=>k290 p59 hu
   let p71:=nn (fun hu=>k46 p48 p70 hu)
   let p72:=fun hu=>k107 p71 hu
   k54 p69 a2 p72
  have k453:c 26 = 2 → c 48 = 1 → c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k332 a1 hu
   let p1:=fun hu=>k424 hu a5
   let p2:=nn (fun hu=>k98 hu p0 p1)
   let p3:=fun hu=>k102 hu p2
   let p4:=fun hu=>k452 hu a2 a3 a4 a5
   let p5:=nn (fun hu=>k44 p3 hu p4)
   let p6:=fun hu=>k174 p5 hu
   let p7:=fun hu=>k200 hu a1
   let p8:=nn (fun hu=>k378 a0 hu p7)
   let p9:=fun hu=>k187 p8 hu
   let p10:=nn (fun hu=>k74 hu p6 p9)
   let p11:=fun hu=>k182 p10 hu
   let p12:=fun hu=>k361 hu
   let p13:=fun hu=>k226 a4 hu
   let p14:=nn (fun hu=>k40 p12 hu p13)
   let p15:=fun hu=>k203 p14 hu
   let p16:=nn (fun hu=>k86 p11 p15 hu)
   let p17:=fun hu=>k171 hu p5
   let p18:=fun hu=>k213 hu a5
   let p19:=fun hu=>k371 p16 a1 p17 hu a3 p4 p18
   let p20:=fun hu=>k198 hu a5
   let p21:=nn (fun hu=>k92 hu p19 p20)
   let p22:=fun hu=>k297 hu p21
   let p23:=fun hu=>k165 a4 hu
   let p24:=nn (fun hu=>k41 p22 hu p23)
   let p25:=fun hu=>k206 hu p24
   let p26:=nn (fun hu=>k21 hu p25 p18)
   let p27:=fun hu=>k355 hu
   let p28:=fun hu=>k357 hu
   let p29:=fun hu=>k243 hu a1
   let p30:=fun hu=>k220 hu a0
   let p31:=nn (fun hu=>k47 hu p29 p30)
   let p32:=fun hu=>k292 p31 hu
   let p33:=fun hu=>k354 hu
   let p34:=fun hu=>k194 hu a0
   let p35:=nn (fun hu=>k30 p33 hu p34)
   let p36:=fun hu=>k235 p35 hu
   let p37:=nn (fun hu=>k53 p32 p36 hu)
   let p38:=fun hu=>k296 p37 hu
   let p39:=nn (fun hu=>k62 p28 hu p38)
   let p40:=fun hu=>k278 hu p39
   let p41:=fun hu=>k114 hu a5
   let p42:=fun hu=>k434 hu p40 p41
   let p43:=fun hu=>k257 hu a5
   let p44:=fun hu=>k439 hu p42 p43
   let p45:=nn (fun hu=>k8 a2 p44 hu)
   let p46:=fun hu=>k217 p45 hu
   let p47:=nn (fun hu=>k24 p27 hu p46)
   let p48:=fun hu=>k214 p47 hu
   let p49:=fun hu=>k51 hu a0
   let p50:=fun hu=>k272 hu p21
   let p51:=fun hu=>k111 a4 hu
   let p52:=nn (fun hu=>k76 p50 hu p51)
   let p53:=fun hu=>k281 p52 hu
   let p54:=fun hu=>k337 hu p37
   let p55:=fun hu=>k228 hu p21
   let p56:=nn (fun hu=>k428 p48 p6 p30 p49 p7 p17 p4 p53 p54 p50 p55 hu p15 a5)
   k238 p26 p56
  have k454:c 16 = 1 → c 8 ≠ 2 → c 23 ≠ 2 → c 29 ≠ 0 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=nn (fun hu=>k50 hu p0 a4)
   let p2:=fun hu=>k218 hu p1
   let p3:=nn (fun hu=>k47 p2 a5 hu)
   let p4:=fun hu=>k127 hu p3
   let p5:=fun hu=>k375 hu p4 a3 a6
   let p6:=nn (fun hu=>k46 hu p5 a2)
   let p7:=fun hu=>k289 hu p6
   let p8:=nn (fun hu=>k13 p7 hu p4)
   let p9:=fun hu=>k235 a0 hu
   let p10:=fun hu=>k294 p3 hu
   let p11:=nn (fun hu=>k53 hu p9 p10)
   let p12:=fun hu=>k335 hu p11
   let p13:=nn (fun hu=>k16 p12 hu a1)
   k209 p8 p13
  have k455:c 5 = 1 → c 9 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k319 hu a0
   let p1:=fun hu=>k249 hu a1
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k328 p2 hu
   let p4:=fun hu=>k152 a1 hu
   let p5:=fun hu=>k400 hu p4
   let p6:=fun hu=>k355 hu
   let p7:=fun hu=>k216 a0 hu
   let p8:=nn (fun hu=>k24 p6 p7 hu)
   let p9:=fun hu=>k215 p8 hu
   k27 p3 p5 p9
  have k456:c 48 = 1 → c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k361 hu
   let p2:=fun hu=>k226 a3 hu
   let p3:=nn (fun hu=>k40 p1 hu p2)
   let p4:=fun hu=>k203 p3 hu
   let p5:=fun hu=>k453 hu a0 a1 a2 a3 a4
   let p6:=fun hu=>k200 hu a0
   let p7:=fun hu=>k369 hu p5 p6
   let p8:=fun hu=>k394 hu p7 p4
   let p9:=fun hu=>k332 a0 hu
   let p10:=fun hu=>k424 hu a4
   let p11:=nn (fun hu=>k98 hu p9 p10)
   let p12:=fun hu=>k102 hu p11
   let p13:=fun hu=>k452 hu a1 a2 a3 a4
   let p14:=nn (fun hu=>k44 p12 hu p13)
   let p15:=fun hu=>k174 p14 hu
   let p16:=nn (fun hu=>k74 p8 p15 hu)
   let p17:=fun hu=>k184 p16 hu
   let p18:=nn (fun hu=>k86 hu p4 p17)
   let p19:=fun hu=>k130 hu p18
   let p20:=fun hu=>k111 a3 hu
   let p21:=nn (fun hu=>k76 p19 hu p20)
   let p22:=fun hu=>k273 p21 hu
   let p23:=fun hu=>k198 hu a4
   let p24:=nn (fun hu=>k92 hu p22 p23)
   let p25:=fun hu=>k297 hu p24
   let p26:=fun hu=>k165 a3 hu
   let p27:=nn (fun hu=>k41 p25 hu p26)
   let p28:=fun hu=>k206 hu p27
   let p29:=fun hu=>k213 hu a4
   let p30:=nn (fun hu=>k21 hu p28 p29)
   let p31:=fun hu=>k139 p30 hu
   let p32:=nn (fun hu=>k54 p31 a2 hu)
   let p33:=fun hu=>k302 hu p32
   let p34:=fun hu=>k238 p30 hu
   let p35:=fun hu=>k373 hu p34 a2 p29
   let p36:=fun hu=>k243 hu a0
   let p37:=fun hu=>k168 hu a0
   let p38:=fun hu=>k454 hu p33 p35 p34 p5 p36 p37
   let p39:=nn (fun hu=>k30 p0 p38 hu)
   let p40:=fun hu=>k236 p39 hu
   let p41:=fun hu=>k364 hu
   let p42:=fun hu=>k228 hu p24
   let p43:=fun hu=>k393 a0 p34 p19 p42 hu p13 a4
   let p44:=fun hu=>k114 hu a4
   let p45:=nn (fun hu=>k95 hu p43 p44)
   let p46:=fun hu=>k343 hu p45
   let p47:=fun hu=>k281 p21 hu
   let p48:=fun hu=>k326 p16 hu
   let p49:=nn (fun hu=>k79 hu p47 p48)
   let p50:=fun hu=>k338 hu p49
   let p51:=fun hu=>k171 hu p14
   let p52:=nn (fun hu=>k18 p50 p51 hu)
   let p53:=fun hu=>k455 hu p52
   let p54:=fun hu=>k257 hu a4
   let p55:=fun hu=>k403 hu p53 p54
   let p56:=nn (fun hu=>k65 p46 p55 hu)
   let p57:=fun hu=>k307 p56 hu
   let p58:=nn (fun hu=>k84 p41 hu p57)
   let p59:=fun hu=>k121 hu p58
   let p60:=fun hu=>k374 hu p40 p59
   let p61:=nn (fun hu=>k16 p60 hu p33)
   let p62:=fun hu=>k209 hu p61
   let p63:=nn (fun hu=>k438 p40 hu p59 p33)
   let p64:=fun hu=>k292 hu p63
   let p65:=nn (fun hu=>k47 p64 p36 hu)
   let p66:=fun hu=>k127 hu p65
   let p67:=nn (fun hu=>k13 hu p62 p66)
   let p68:=fun hu=>k375 hu p66 p34 p37
   let p69:=nn (fun hu=>k46 hu p68 p35)
   k289 p67 p69
  have k457:c 24 = 2 → c 8 ≠ 2 → c 27 ≠ 2 → c 9 ≠ 1 → c 36 ≠ 1 → c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k127 hu a0
   let p1:=fun hu=>k456 hu a5 a6 a7 a8
   let p2:=fun hu=>k244 a0 hu
   let p3:=nn (fun hu=>k87 hu p1 p2)
   let p4:=fun hu=>k199 hu p3
   let p5:=fun hu=>k452 hu a5 a6 a7 a8
   let p6:=nn (fun hu=>k386 a7 p4 a3 hu p5)
   let p7:=fun hu=>k273 p6 hu
   let p8:=fun hu=>k198 hu a8
   let p9:=nn (fun hu=>k92 hu p7 p8)
   let p10:=fun hu=>k297 hu p9
   let p11:=fun hu=>k165 a7 hu
   let p12:=nn (fun hu=>k41 p10 hu p11)
   let p13:=fun hu=>k206 hu p12
   let p14:=fun hu=>k213 hu a8
   let p15:=nn (fun hu=>k21 hu p13 p14)
   let p16:=fun hu=>k238 p15 hu
   let p17:=fun hu=>k441 hu a6 a7 a8
   let p18:=fun hu=>k375 hu p0 p16 p17
   let p19:=fun hu=>k373 hu p16 a6 p14
   let p20:=nn (fun hu=>k46 hu p18 p19)
   let p21:=fun hu=>k289 hu p20
   let p22:=nn (fun hu=>k13 p21 hu p0)
   let p23:=fun hu=>k209 p22 hu
   let p24:=nn (fun hu=>k16 hu p23 a1)
   let p25:=fun hu=>k364 hu
   let p26:=fun hu=>k376 a0 p19 p16 p17 hu
   let p27:=fun hu=>k114 hu a8
   let p28:=nn (fun hu=>k95 hu p26 p27)
   let p29:=fun hu=>k343 hu p28
   let p30:=nn (fun hu=>k65 p29 a4 hu)
   let p31:=fun hu=>k307 p30 hu
   let p32:=nn (fun hu=>k84 p25 hu p31)
   let p33:=fun hu=>k121 hu p32
   k374 p24 a2 p33
  have k458:c 24 = 1 → c 8 ≠ 2 → c 26 ≠ 2 → c 9 ≠ 1 → c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k441 hu a5 a6 a7
   let p1:=fun hu=>k452 hu a4 a5 a6 a7
   let p2:=fun hu=>k219 a0 hu
   let p3:=nn (fun hu=>k50 hu p2 a2)
   let p4:=fun hu=>k313 hu p3
   let p5:=nn (fun hu=>k386 a6 p4 a3 hu p1)
   let p6:=fun hu=>k281 p5 hu
   let p7:=fun hu=>k77 hu p5
   let p8:=fun hu=>k273 p5 hu
   let p9:=fun hu=>k198 hu a7
   let p10:=nn (fun hu=>k92 hu p8 p9)
   let p11:=fun hu=>k228 hu p10
   let p12:=fun hu=>k297 hu p10
   let p13:=fun hu=>k165 a6 hu
   let p14:=nn (fun hu=>k41 p12 hu p13)
   let p15:=fun hu=>k206 hu p14
   let p16:=fun hu=>k213 hu a7
   let p17:=nn (fun hu=>k21 hu p15 p16)
   let p18:=fun hu=>k238 p17 hu
   let p19:=fun hu=>k243 a0 hu
   let p20:=fun hu=>k361 hu
   let p21:=fun hu=>k226 a6 hu
   let p22:=nn (fun hu=>k40 p20 hu p21)
   let p23:=fun hu=>k203 p22 hu
   let p24:=nn (fun hu=>k431 a3 p1 hu p6 a1 p7 p11 p18 p19 p23 a7)
   let p25:=fun hu=>k308 p24 hu
   let p26:=fun hu=>k424 hu a7
   let p27:=nn (fun hu=>k98 p25 hu p26)
   let p28:=fun hu=>k180 hu p27
   let p29:=fun hu=>k316 hu p24
   let p30:=fun hu=>k353 hu
   let p31:=nn (fun hu=>k49 p29 p30 hu)
   let p32:=fun hu=>k162 hu p31
   let p33:=nn (fun hu=>k39 hu p28 p32)
   let p34:=fun hu=>k133 hu p33
   let p35:=nn (fun hu=>k25 p34 p0 hu)
   let p36:=fun hu=>k169 p35 hu
   let p37:=nn (fun hu=>k398 a0 hu p0 p36)
   let p38:=fun hu=>k224 hu p35
   let p39:=fun hu=>k375 hu p38 p18 p0
   let p40:=fun hu=>k373 hu p18 a5 p16
   let p41:=nn (fun hu=>k46 hu p39 p40)
   k289 p37 p41
  have k459:c 18 = 1 → c 36 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k148 a0 hu
   let p1:=nn (fun hu=>k95 hu p0 a2)
   let p2:=fun hu=>k343 hu p1
   let p3:=fun hu=>k364 hu
   let p4:=fun hu=>k121 a0 hu
   let p5:=nn (fun hu=>k84 p3 p4 hu)
   let p6:=fun hu=>k307 hu p5
   k65 p2 a1 p6
  have k460:c 8 ≠ 2 → c 27 ≠ 2 → c 26 ≠ 2 → c 9 ≠ 1 → c 36 ≠ 1 → c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k458 hu a0 a2 a3 a5 a6 a7 a8
   let p1:=fun hu=>k457 hu a0 a1 a3 a4 a5 a6 a7 a8
   let p2:=nn (fun hu=>k47 hu p0 p1)
   let p3:=fun hu=>k292 p2 hu
   let p4:=fun hu=>k114 hu a8
   let p5:=fun hu=>k459 hu a4 p4
   k438 a1 p3 p5 a0
  have k461:c 41 ≠ 1 → c 26 ≠ 2 → c 9 ≠ 1 → c 22 ≠ 2 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k386 a4 hu a2 a0 a3)
   let p1:=fun hu=>k32 p0 hu
   let p2:=fun hu=>k369 hu a1 p1
   let p3:=fun hu=>k361 hu
   let p4:=fun hu=>k226 a4 hu
   let p5:=nn (fun hu=>k40 p3 hu p4)
   let p6:=fun hu=>k203 p5 hu
   let p7:=fun hu=>k394 hu p2 p6
   let p8:=fun hu=>k111 a4 hu
   let p9:=nn (fun hu=>k76 hu a0 p8)
   let p10:=fun hu=>k280 p9 hu
   let p11:=fun hu=>k370 hu p10 a2 a3
   let p12:=nn (fun hu=>k74 p7 p11 hu)
   let p13:=fun hu=>k130 p9 hu
   let p14:=nn (fun hu=>k86 p13 p6 hu)
   k184 p12 p14
  have k462:c 26 ≠ 2 → c 9 ≠ 1 → c 36 ≠ 1 → c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k452 hu a3 a4 a5 a6
   let p2:=nn (fun hu=>k461 hu a0 a1 p1 a5)
   let p3:=fun hu=>k273 p2 hu
   let p4:=fun hu=>k198 hu a6
   let p5:=nn (fun hu=>k92 hu p3 p4)
   let p6:=fun hu=>k297 hu p5
   let p7:=fun hu=>k165 a5 hu
   let p8:=nn (fun hu=>k41 p6 hu p7)
   let p9:=fun hu=>k206 hu p8
   let p10:=fun hu=>k213 hu a6
   let p11:=nn (fun hu=>k21 hu p9 p10)
   let p12:=fun hu=>k139 p11 hu
   let p13:=nn (fun hu=>k54 p12 a4 hu)
   let p14:=fun hu=>k302 hu p13
   let p15:=fun hu=>k238 p11 hu
   let p16:=fun hu=>k373 hu p15 a4 p10
   let p17:=fun hu=>k458 hu p14 a0 a1 a3 a4 a5 a6
   let p18:=fun hu=>k441 hu a4 a5 a6
   let p19:=fun hu=>k454 hu p14 p16 p15 a0 p17 p18
   let p20:=nn (fun hu=>k460 p14 hu a0 a1 a2 a3 a4 a5 a6)
   let p21:=fun hu=>k236 hu p20
   k30 p0 p19 p21
  have k463:c 50 = 0 → c 24 ≠ 2 → c 9 ≠ 1 → c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k456 hu a3 a4 a5 a6
   let p1:=fun hu=>k452 hu a3 a4 a5 a6
   let p2:=fun hu=>k272 hu a0
   let p3:=fun hu=>k111 a5 hu
   let p4:=nn (fun hu=>k76 p2 hu p3)
   let p5:=fun hu=>k281 p4 hu
   let p6:=fun hu=>k297 hu a0
   let p7:=fun hu=>k165 a5 hu
   let p8:=nn (fun hu=>k41 p6 hu p7)
   let p9:=fun hu=>k206 hu p8
   let p10:=fun hu=>k213 hu a6
   let p11:=nn (fun hu=>k21 hu p9 p10)
   let p12:=fun hu=>k139 p11 hu
   let p13:=nn (fun hu=>k54 p12 a4 hu)
   let p14:=fun hu=>k302 hu p13
   let p15:=fun hu=>k228 hu a0
   let p16:=fun hu=>k238 p11 hu
   let p17:=fun hu=>k131 p4 hu
   let p18:=nn (fun hu=>k431 a2 p1 hu p5 p14 p2 p15 p16 p0 p17 a6)
   let p19:=fun hu=>k308 p18 hu
   let p20:=fun hu=>k424 hu a6
   let p21:=nn (fun hu=>k98 p19 hu p20)
   let p22:=fun hu=>k180 hu p21
   let p23:=fun hu=>k316 hu p18
   let p24:=fun hu=>k353 hu
   let p25:=nn (fun hu=>k49 p23 p24 hu)
   let p26:=fun hu=>k162 hu p25
   let p27:=nn (fun hu=>k39 hu p22 p26)
   let p28:=fun hu=>k133 hu p27
   let p29:=fun hu=>k441 hu a4 a5 a6
   let p30:=nn (fun hu=>k25 p28 p29 hu)
   let p31:=fun hu=>k169 p30 hu
   let p32:=nn (fun hu=>k87 hu p0 p31)
   let p33:=fun hu=>k242 hu p32
   let p34:=fun hu=>k224 hu p30
   let p35:=fun hu=>k375 hu p34 p16 p29
   let p36:=fun hu=>k373 hu p16 a4 p10
   let p37:=nn (fun hu=>k46 hu p35 p36)
   let p38:=fun hu=>k289 hu p37
   let p39:=fun hu=>k398 hu p38 p29 p31
   k47 p33 p39 a1
  have k464:c 9 ≠ 1 → c 36 ≠ 1 → c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k462 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k220 hu p0
   let p2:=fun hu=>k463 hu p1 a0 a2 a3 a4 a5
   let p3:=fun hu=>k198 hu a5
   let p4:=nn (fun hu=>k92 p2 hu p3)
   let p5:=fun hu=>k298 hu p4
   let p6:=fun hu=>k165 a4 hu
   let p7:=nn (fun hu=>k41 hu p5 p6)
   let p8:=fun hu=>k205 hu p7
   let p9:=fun hu=>k213 hu a5
   let p10:=nn (fun hu=>k21 p8 hu p9)
   let p11:=fun hu=>k239 p10 hu
   let p12:=fun hu=>k190 hu p7
   let p13:=fun hu=>k358 hu
   let p14:=fun hu=>k177 a4 hu
   let p15:=nn (fun hu=>k83 p13 hu p14)
   let p16:=fun hu=>k142 hu p15
   let p17:=nn (fun hu=>k29 p12 p16 hu)
   let p18:=fun hu=>k252 p17 hu
   let p19:=nn (fun hu=>k57 hu p11 p18)
   let p20:=fun hu=>k158 hu p19
   let p21:=fun hu=>k441 hu a3 a4 a5
   let p22:=fun hu=>k273 hu p4
   let p23:=fun hu=>k452 hu a2 a3 a4 a5
   let p24:=nn (fun hu=>k386 a4 hu a0 p22 p23)
   let p25:=fun hu=>k199 p24 hu
   let p26:=fun hu=>k456 hu a2 a3 a4 a5
   let p27:=nn (fun hu=>k87 p25 p26 hu)
   let p28:=fun hu=>k169 hu p27
   let p29:=nn (fun hu=>k25 hu p21 p28)
   let p30:=fun hu=>k222 hu p29
   let p31:=fun hu=>k145 p19 hu
   let p32:=fun hu=>k360 hu
   let p33:=fun hu=>k129 hu p17
   let p34:=nn (fun hu=>k20 p32 hu p33)
   let p35:=fun hu=>k341 p34 hu
   let p36:=nn (fun hu=>k85 p31 p35 hu)
   let p37:=fun hu=>k277 hu p36
   let p38:=fun hu=>k368 hu p37 p20 p21
   let p39:=nn (fun hu=>k13 p30 hu p38)
   let p40:=fun hu=>k290 p39 hu
   let p41:=nn (fun hu=>k46 p20 p40 hu)
   let p42:=fun hu=>k107 p41 hu
   let p43:=nn (fun hu=>k54 hu a3 p42)
   let p44:=fun hu=>k300 hu p43
   let p45:=fun hu=>k209 p39 hu
   let p46:=fun hu=>k126 p39 hu
   let p47:=nn (fun hu=>k47 hu p46 p1)
   let p48:=fun hu=>k292 p47 hu
   let p49:=fun hu=>k354 hu
   let p50:=fun hu=>k194 hu p0
   let p51:=nn (fun hu=>k30 p49 hu p50)
   let p52:=fun hu=>k235 p51 hu
   let p53:=nn (fun hu=>k53 p48 p52 hu)
   let p54:=fun hu=>k337 hu p53
   k16 p44 p45 p54
  have k465:c 50 = 1 → c 49 ≠ 2 → c 9 = 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 hu a0
   let p1:=nn (fun hu=>k76 hu p0 a3)
   let p2:=fun hu=>k229 hu a0
   let p3:=nn (fun hu=>k418 a2 hu p2 a1)
   k280 p1 p3
  have k466:c 5 ≠ 1 → c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k257 hu a4
   let p1:=fun hu=>k403 hu a0 p0
   let p2:=fun hu=>k114 hu a4
   let p3:=fun hu=>k459 hu p1 p2
   let p4:=nn (fun hu=>k8 a1 a0 hu)
   let p5:=nn (fun hu=>k464 hu p1 a1 a2 a3 a4)
   let p6:=fun hu=>k248 hu p5
   let p7:=nn (fun hu=>k433 p4 hu p6)
   let p8:=fun hu=>k233 p7 hu
   let p9:=fun hu=>k111 a3 hu
   let p10:=fun hu=>k465 hu p8 p5 p9
   let p11:=fun hu=>k198 hu a4
   let p12:=nn (fun hu=>k92 hu p10 p11)
   let p13:=fun hu=>k297 hu p12
   let p14:=fun hu=>k165 a3 hu
   let p15:=nn (fun hu=>k41 p13 hu p14)
   let p16:=fun hu=>k206 hu p15
   let p17:=fun hu=>k213 hu a4
   let p18:=nn (fun hu=>k21 hu p16 p17)
   let p19:=fun hu=>k238 p18 hu
   let p20:=fun hu=>k373 hu p19 a2 p17
   let p21:=fun hu=>k441 hu a2 a3 a4
   let p22:=nn (fun hu=>k442 p3 hu p20 p19 p5 a1 p21 a4)
   let p23:=fun hu=>k139 p18 hu
   let p24:=nn (fun hu=>k54 p23 a2 hu)
   k302 p22 p24
  have k467:c 9 = 1 → c 26 ≠ 2 → c 24 ≠ 1 → c 14 ≠ 2 → c 48 ≠ 1 → c 22 ≠ 2 → c 13 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k353 hu
   let p1:=fun hu=>k151 a0 hu
   let p2:=nn (fun hu=>k443 hu a3 p1)
   let p3:=fun hu=>k317 hu p2
   let p4:=nn (fun hu=>k49 hu p0 p3)
   let p5:=fun hu=>k161 hu p4
   let p6:=fun hu=>k445 hu p5 a6 a7
   let p7:=nn (fun hu=>k87 p6 a4 hu)
   let p8:=fun hu=>k244 hu p7
   let p9:=nn (fun hu=>k47 hu a2 p8)
   let p10:=fun hu=>k218 p9 hu
   let p11:=fun hu=>k171 a0 hu
   let p12:=nn (fun hu=>k44 hu p11 a5)
   let p13:=fun hu=>k283 hu p12
   let p14:=fun hu=>k201 hu p7
   let p15:=nn (fun hu=>k31 p13 hu p14)
   let p16:=fun hu=>k314 p15 hu
   k50 p10 p16 a1
  have k468:c 5 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k354 hu
   let p1:=nn (fun hu=>k466 hu a0 a1 a2 a3)
   let p2:=fun hu=>k257 hu a3
   let p3:=nn (fun hu=>k439 p1 hu p2)
   let p4:=fun hu=>k114 hu a3
   let p5:=nn (fun hu=>k434 p3 hu p4)
   let p6:=fun hu=>k304 hu p5
   let p7:=fun hu=>k344 p3 hu
   let p8:=nn (fun hu=>k95 hu p7 p4)
   let p9:=fun hu=>k136 hu p8
   let p10:=nn (fun hu=>k54 p9 a1 hu)
   let p11:=fun hu=>k302 hu p10
   let p12:=nn (fun hu=>k16 hu p6 p11)
   let p13:=fun hu=>k335 p12 hu
   let p14:=fun hu=>k357 hu
   let p15:=fun hu=>k278 p5 hu
   let p16:=nn (fun hu=>k62 p14 p15 hu)
   let p17:=fun hu=>k296 hu p16
   let p18:=nn (fun hu=>k53 p13 hu p17)
   let p19:=fun hu=>k235 hu p18
   let p20:=nn (fun hu=>k30 p0 p19 hu)
   let p21:=fun hu=>k194 p20 hu
   let p22:=fun hu=>k293 hu p18
   let p23:=fun hu=>k355 hu
   let p24:=fun hu=>k216 p1 hu
   let p25:=nn (fun hu=>k24 p23 p24 hu)
   let p26:=fun hu=>k215 p25 hu
   let p27:=fun hu=>k456 hu a0 a1 a2 a3
   let p28:=fun hu=>k452 hu a0 a1 a2 a3
   let p29:=fun hu=>k441 hu a1 a2 a3
   let p30:=fun hu=>k424 hu a3
   let p31:=fun hu=>k467 hu p21 p22 p26 p27 p28 p29 p30
   let p32:=fun hu=>k455 p1 hu
   let p33:=nn (fun hu=>k18 hu p31 p32)
   let p34:=fun hu=>k170 p33 hu
   let p35:=nn (fun hu=>k44 p34 hu p28)
   let p36:=fun hu=>k284 hu p35
   let p37:=fun hu=>k369 hu p21 p36
   let p38:=fun hu=>k361 hu
   let p39:=fun hu=>k226 a2 hu
   let p40:=nn (fun hu=>k40 p38 hu p39)
   let p41:=fun hu=>k203 p40 hu
   let p42:=fun hu=>k394 hu p37 p41
   let p43:=fun hu=>k338 p33 hu
   let p44:=fun hu=>k370 hu p43 p31 p28
   let p45:=nn (fun hu=>k74 p42 p44 hu)
   let p46:=nn (fun hu=>k461 hu p21 p31 p28 a2)
   let p47:=fun hu=>k281 p46 hu
   let p48:=nn (fun hu=>k79 p43 p47 hu)
   k326 p45 p48
  have k469:c 22 ≠ 2 → c 26 ≠ 2 → c 14 ≠ 2 → c 9 ≠ 1 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k354 hu
   let p1:=nn (fun hu=>k461 hu a1 a3 a0 a5)
   let p2:=fun hu=>k273 p1 hu
   let p3:=fun hu=>k198 hu a6
   let p4:=nn (fun hu=>k92 hu p2 p3)
   let p5:=fun hu=>k297 hu p4
   let p6:=fun hu=>k165 a5 hu
   let p7:=nn (fun hu=>k41 p5 hu p6)
   let p8:=fun hu=>k206 hu p7
   let p9:=fun hu=>k213 hu a6
   let p10:=nn (fun hu=>k21 hu p8 p9)
   let p11:=fun hu=>k139 p10 hu
   let p12:=nn (fun hu=>k54 p11 a4 hu)
   let p13:=fun hu=>k302 hu p12
   let p14:=fun hu=>k238 p10 hu
   let p15:=fun hu=>k373 hu p14 a4 p9
   let p16:=nn (fun hu=>k468 hu a4 a5 a6)
   let p17:=fun hu=>k228 hu p4
   let p18:=fun hu=>k257 hu a6
   let p19:=nn (fun hu=>k435 p16 hu p17 p18)
   let p20:=fun hu=>k281 p1 hu
   let p21:=nn (fun hu=>k440 p19 hu p20 p17)
   let p22:=fun hu=>k152 p21 hu
   let p23:=nn (fun hu=>k443 p22 a2 hu)
   let p24:=fun hu=>k90 hu p23
   let p25:=fun hu=>k77 hu p1
   let p26:=fun hu=>k131 p1 hu
   let p27:=nn (fun hu=>k431 a3 a0 p24 p20 p13 p25 p17 p14 hu p26 a6)
   let p28:=fun hu=>k243 hu p27
   let p29:=fun hu=>k441 hu a4 a5 a6
   let p30:=fun hu=>k454 hu p13 p15 p14 a1 p28 p29
   let p31:=nn (fun hu=>k30 p0 p30 hu)
   let p32:=fun hu=>k236 p31 hu
   let p33:=fun hu=>k9 p16 hu
   let p34:=fun hu=>k403 hu p33 p18
   let p35:=fun hu=>k114 hu a6
   let p36:=fun hu=>k459 hu p34 p35
   let p37:=fun hu=>k374 hu p32 p36
   let p38:=nn (fun hu=>k16 p37 hu p13)
   let p39:=fun hu=>k209 hu p38
   let p40:=nn (fun hu=>k438 p32 hu p36 p13)
   let p41:=fun hu=>k292 hu p40
   let p42:=nn (fun hu=>k47 p41 p28 hu)
   let p43:=fun hu=>k127 hu p42
   let p44:=nn (fun hu=>k13 hu p39 p43)
   let p45:=fun hu=>k375 hu p43 p14 p29
   let p46:=nn (fun hu=>k46 hu p45 p15)
   k289 p44 p46
  have k470:c 48 = 0 → c 14 ≠ 2 → c 13 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k445 a0 hu a2 a3)
   let p1:=fun hu=>k161 p0 hu
   let p2:=fun hu=>k353 hu
   let p3:=nn (fun hu=>k49 p1 p2 hu)
   let p4:=fun hu=>k331 a0 hu
   let p5:=nn (fun hu=>k98 p4 hu a3)
   let p6:=fun hu=>k309 hu p5
   let p7:=nn (fun hu=>k443 hu a1 p6)
   k317 p3 p7
  have k471:c 50 = 0 → c 9 ≠ 2 → c 5 = 0 → c 41 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k228 hu a0
   let p1:=nn (fun hu=>k435 a2 hu p0 a4)
   k449 a0 p1 a1 a3
  have k472:c 26 ≠ 2 → c 14 ≠ 2 → c 9 ≠ 1 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k441 hu a3 a4 a5
   let p1:=fun hu=>k424 hu a5
   let p2:=fun hu=>k470 hu a1 p0 p1
   let p3:=nn (fun hu=>k469 hu a0 a1 a2 a3 a4 a5)
   let p4:=fun hu=>k361 hu
   let p5:=fun hu=>k226 a4 hu
   let p6:=nn (fun hu=>k40 p4 hu p5)
   let p7:=fun hu=>k203 p6 hu
   let p8:=nn (fun hu=>k444 hu a0 p3 p7)
   let p9:=fun hu=>k200 p8 hu
   let p10:=nn (fun hu=>k87 p2 p9 hu)
   let p11:=fun hu=>k169 hu p10
   let p12:=nn (fun hu=>k25 hu p0 p11)
   let p13:=fun hu=>k222 hu p12
   let p14:=fun hu=>k314 p8 hu
   let p15:=nn (fun hu=>k50 hu p14 a0)
   let p16:=fun hu=>k218 hu p15
   let p17:=fun hu=>k244 hu p10
   let p18:=nn (fun hu=>k47 p16 hu p17)
   let p19:=fun hu=>k126 hu p18
   let p20:=nn (fun hu=>k13 p13 p19 hu)
   let p21:=fun hu=>k172 hu p3
   let p22:=nn (fun hu=>k468 hu a3 a4 a5)
   let p23:=fun hu=>k111 a4 hu
   let p24:=fun hu=>k257 hu a5
   let p25:=fun hu=>k471 hu p21 p22 p23 p24
   let p26:=fun hu=>k198 hu a5
   let p27:=nn (fun hu=>k92 p25 hu p26)
   let p28:=fun hu=>k298 hu p27
   let p29:=fun hu=>k165 a4 hu
   let p30:=nn (fun hu=>k41 hu p28 p29)
   let p31:=fun hu=>k205 hu p30
   let p32:=fun hu=>k213 hu a5
   let p33:=nn (fun hu=>k21 p31 hu p32)
   let p34:=fun hu=>k239 p33 hu
   let p35:=fun hu=>k190 hu p30
   let p36:=fun hu=>k358 hu
   let p37:=fun hu=>k177 a4 hu
   let p38:=nn (fun hu=>k83 p36 hu p37)
   let p39:=fun hu=>k142 hu p38
   let p40:=nn (fun hu=>k29 p35 p39 hu)
   let p41:=fun hu=>k252 p40 hu
   let p42:=nn (fun hu=>k57 hu p34 p41)
   let p43:=fun hu=>k158 hu p42
   let p44:=nn (fun hu=>k368 p20 hu p43 p0)
   let p45:=fun hu=>k145 p42 hu
   let p46:=fun hu=>k360 hu
   let p47:=fun hu=>k129 hu p40
   let p48:=nn (fun hu=>k20 p46 hu p47)
   let p49:=fun hu=>k341 p48 hu
   let p50:=nn (fun hu=>k85 p45 p49 hu)
   k277 p44 p50
  have k473:c 22 = 2 → c 27 ≠ 1 → c 24 ≠ 2 → c 48 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k172 hu a0
   let p1:=nn (fun hu=>k468 hu a4 a5 a6)
   let p2:=fun hu=>k111 a5 hu
   let p3:=fun hu=>k257 hu a6
   let p4:=fun hu=>k471 hu p0 p1 p2 p3
   let p5:=fun hu=>k198 hu a6
   let p6:=nn (fun hu=>k92 p4 hu p5)
   let p7:=fun hu=>k298 hu p6
   let p8:=fun hu=>k165 a5 hu
   let p9:=nn (fun hu=>k41 hu p7 p8)
   let p10:=fun hu=>k205 hu p9
   let p11:=fun hu=>k213 hu a6
   let p12:=nn (fun hu=>k21 p10 hu p11)
   let p13:=fun hu=>k239 p12 hu
   let p14:=fun hu=>k190 hu p9
   let p15:=fun hu=>k358 hu
   let p16:=fun hu=>k177 a5 hu
   let p17:=nn (fun hu=>k83 p15 hu p16)
   let p18:=fun hu=>k142 hu p17
   let p19:=nn (fun hu=>k29 p14 p18 hu)
   let p20:=fun hu=>k252 p19 hu
   let p21:=nn (fun hu=>k57 hu p13 p20)
   let p22:=fun hu=>k145 p21 hu
   let p23:=fun hu=>k360 hu
   let p24:=fun hu=>k129 hu p19
   let p25:=nn (fun hu=>k20 p23 hu p24)
   let p26:=fun hu=>k341 p25 hu
   let p27:=nn (fun hu=>k85 p22 p26 hu)
   let p28:=fun hu=>k277 hu p27
   let p29:=fun hu=>k158 hu p21
   let p30:=fun hu=>k441 hu a4 a5 a6
   let p31:=fun hu=>k361 hu
   let p32:=fun hu=>k226 a5 hu
   let p33:=nn (fun hu=>k40 p31 hu p32)
   let p34:=fun hu=>k203 p33 hu
   let p35:=fun hu=>k450 hu p28 p29 a0 p30 a4 p34
   let p36:=nn (fun hu=>k87 a3 hu p35)
   let p37:=fun hu=>k243 hu p36
   let p38:=nn (fun hu=>k47 hu p37 a2)
   let p39:=fun hu=>k125 hu p38
   let p40:=fun hu=>k368 hu p28 p29 p30
   let p41:=nn (fun hu=>k13 p39 hu p40)
   let p42:=fun hu=>k209 p41 hu
   let p43:=fun hu=>k292 p38 hu
   let p44:=nn (fun hu=>k53 p43 a1 hu)
   let p45:=fun hu=>k337 hu p44
   let p46:=nn (fun hu=>k16 hu p42 p45)
   let p47:=fun hu=>k300 p46 hu
   let p48:=fun hu=>k290 p41 hu
   let p49:=nn (fun hu=>k46 p29 p48 hu)
   let p50:=fun hu=>k107 p49 hu
   k54 p47 a4 p50
  have k474:c 50 = 1 → c 22 ≠ 2 → c 27 ≠ 1 → c 24 ≠ 2 → c 48 ≠ 0 → c 9 ≠ 1 → c 13 ≠ 1 → c 28 ≠ 1 → c 2 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k298 hu a0
   let p1:=fun hu=>k165 a8 hu
   let p2:=nn (fun hu=>k41 hu p0 p1)
   let p3:=fun hu=>k205 hu p2
   let p4:=nn (fun hu=>k21 p3 hu a9)
   let p5:=fun hu=>k239 p4 hu
   let p6:=fun hu=>k190 hu p2
   let p7:=fun hu=>k358 hu
   let p8:=fun hu=>k177 a8 hu
   let p9:=nn (fun hu=>k83 p7 hu p8)
   let p10:=fun hu=>k142 hu p9
   let p11:=nn (fun hu=>k29 p6 p10 hu)
   let p12:=fun hu=>k252 p11 hu
   let p13:=nn (fun hu=>k57 hu p5 p12)
   let p14:=fun hu=>k158 hu p13
   let p15:=fun hu=>k273 hu a0
   let p16:=fun hu=>k111 a8 hu
   let p17:=nn (fun hu=>k76 hu p15 p16)
   let p18:=fun hu=>k130 p17 hu
   let p19:=fun hu=>k361 hu
   let p20:=fun hu=>k226 a8 hu
   let p21:=nn (fun hu=>k40 p19 hu p20)
   let p22:=fun hu=>k203 p21 hu
   let p23:=nn (fun hu=>k86 p18 p22 hu)
   let p24:=fun hu=>k371 p23 hu a5 a0 a7 a1 a9
   let p25:=nn (fun hu=>k87 a4 p24 hu)
   let p26:=fun hu=>k169 hu p25
   let p27:=nn (fun hu=>k25 hu a6 p26)
   let p28:=fun hu=>k222 hu p27
   let p29:=fun hu=>k145 p13 hu
   let p30:=fun hu=>k360 hu
   let p31:=fun hu=>k129 hu p11
   let p32:=nn (fun hu=>k20 p30 hu p31)
   let p33:=fun hu=>k341 p32 hu
   let p34:=nn (fun hu=>k85 p29 p33 hu)
   let p35:=fun hu=>k277 hu p34
   let p36:=fun hu=>k368 hu p35 p14 a6
   let p37:=nn (fun hu=>k13 p28 hu p36)
   let p38:=fun hu=>k290 p37 hu
   let p39:=nn (fun hu=>k46 p14 p38 hu)
   let p40:=fun hu=>k107 p39 hu
   let p41:=nn (fun hu=>k54 hu a7 p40)
   let p42:=fun hu=>k300 hu p41
   let p43:=fun hu=>k209 p37 hu
   let p44:=fun hu=>k126 p37 hu
   let p45:=nn (fun hu=>k47 hu p44 a3)
   let p46:=fun hu=>k292 p45 hu
   let p47:=nn (fun hu=>k53 p46 a2 hu)
   let p48:=fun hu=>k337 hu p47
   k16 p42 p43 p48
  have k475:c 14 ≠ 2 → c 9 ≠ 1 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k354 hu
   let p1:=nn (fun hu=>k472 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k194 hu p1
   let p3:=nn (fun hu=>k30 p0 hu p2)
   let p4:=fun hu=>k235 p3 hu
   let p5:=fun hu=>k220 hu p1
   let p6:=fun hu=>k441 hu a2 a3 a4
   let p7:=fun hu=>k424 hu a4
   let p8:=fun hu=>k470 hu a0 p6 p7
   let p9:=fun hu=>k473 hu p4 p5 p8 a2 a3 a4
   let p10:=fun hu=>k213 hu a4
   let p11:=fun hu=>k474 hu p9 p4 p5 p8 a1 p6 a2 a3 p10
   let p12:=fun hu=>k198 hu a4
   let p13:=nn (fun hu=>k92 hu p11 p12)
   let p14:=fun hu=>k228 hu p13
   let p15:=nn (fun hu=>k468 hu a2 a3 a4)
   let p16:=fun hu=>k259 p15 hu
   let p17:=fun hu=>k257 hu a4
   let p18:=nn (fun hu=>k58 p16 hu p17)
   let p19:=fun hu=>k351 p18 hu
   let p20:=nn (fun hu=>k69 p14 p19 hu)
   let p21:=nn (fun hu=>k435 p15 hu p14 p17)
   let p22:=fun hu=>k329 p21 hu
   let p23:=fun hu=>k111 a3 hu
   let p24:=nn (fun hu=>k449 p13 p21 hu p23)
   let p25:=fun hu=>k152 p24 hu
   let p26:=nn (fun hu=>k443 p25 a0 hu)
   let p27:=fun hu=>k309 p26 hu
   let p28:=nn (fun hu=>k98 hu p27 p7)
   let p29:=fun hu=>k102 hu p28
   let p30:=nn (fun hu=>k44 p29 hu p9)
   let p31:=fun hu=>k174 p30 hu
   let p32:=fun hu=>k51 hu p1
   let p33:=fun hu=>k90 hu p26
   let p34:=fun hu=>k272 hu p13
   let p35:=nn (fun hu=>k76 p34 hu p23)
   let p36:=fun hu=>k281 p35 hu
   let p37:=fun hu=>k297 hu p13
   let p38:=fun hu=>k165 a3 hu
   let p39:=nn (fun hu=>k41 p37 hu p38)
   let p40:=fun hu=>k206 hu p39
   let p41:=nn (fun hu=>k21 hu p40 p10)
   let p42:=fun hu=>k139 p41 hu
   let p43:=nn (fun hu=>k54 p42 a2 hu)
   let p44:=fun hu=>k302 hu p43
   let p45:=fun hu=>k238 p41 hu
   let p46:=fun hu=>k361 hu
   let p47:=fun hu=>k226 a3 hu
   let p48:=nn (fun hu=>k40 p46 hu p47)
   let p49:=fun hu=>k203 p48 hu
   let p50:=nn (fun hu=>k431 a1 p9 p33 p36 p44 p34 p14 p45 hu p49 a4)
   let p51:=fun hu=>k200 hu p50
   k426 p20 p22 p31 p5 p32 p51 p9 p36 p44 p34 p45 a4
  have k476:c 17 ≠ 1 → c 26 = 2 → c 8 ≠ 2 → c 29 ≠ 0 → c 42 ≠ 1 → c 37 = 2 → c 41 ≠ 0 → c 22 ≠ 2 → c 14 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k315 hu a1
   let p1:=nn (fun hu=>k31 hu a0 p0)
   let p2:=fun hu=>k283 p1 hu
   let p3:=fun hu=>k220 hu a1
   let p4:=fun hu=>k51 hu a1
   let p5:=nn (fun hu=>k426 a5 a8 hu p3 p4 a0 a7 a4 a2 a6 a3 a9)
   let p6:=fun hu=>k174 hu p5
   k44 p2 p6 a7
  have k477:c 48 ≠ 1 → c 48 ≠ 0 → c 8 ≠ 2 → c 29 ≠ 0 → c 42 ≠ 1 → c 41 ≠ 0 → c 37 ≠ 0 → c 22 ≠ 2 → c 9 ≠ 1 → c 13 ≠ 1 → c 47 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k87 a1 a0 hu)
   let p1:=fun hu=>k169 hu p0
   let p2:=nn (fun hu=>k25 hu a9 p1)
   let p3:=fun hu=>k133 p2 hu
   let p4:=nn (fun hu=>k431 a8 a7 hu a4 a2 a5 a6 a3 a0 a10 a11)
   let p5:=fun hu=>k308 p4 hu
   let p6:=fun hu=>k333 p0 hu
   let p7:=nn (fun hu=>k98 p5 hu p6)
   let p8:=fun hu=>k180 hu p7
   let p9:=fun hu=>k316 hu p4
   let p10:=fun hu=>k353 hu
   let p11:=nn (fun hu=>k49 p9 p10 hu)
   let p12:=fun hu=>k162 hu p11
   k39 p3 p8 p12
  have k478:c 48 = 1 → c 8 ≠ 2 → c 23 ≠ 2 → c 29 ≠ 0 → c 42 ≠ 1 → c 37 = 2 → c 41 ≠ 0 → c 22 ≠ 2 → c 14 ≠ 1 → c 18 ≠ 1 → c 13 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k200 hu a0
   let p2:=fun hu=>k476 p1 hu a1 a3 a4 a5 a6 a7 a8 a11
   let p3:=fun hu=>k243 hu a0
   let p4:=fun hu=>k454 hu a1 a2 a3 p2 p3 a10
   let p5:=nn (fun hu=>k30 p0 p4 hu)
   let p6:=fun hu=>k236 p5 hu
   let p7:=fun hu=>k374 hu p6 a9
   let p8:=nn (fun hu=>k16 p7 hu a1)
   let p9:=fun hu=>k209 hu p8
   let p10:=nn (fun hu=>k438 p6 hu a9 a1)
   let p11:=fun hu=>k292 hu p10
   let p12:=nn (fun hu=>k47 p11 p3 hu)
   let p13:=fun hu=>k127 hu p12
   let p14:=nn (fun hu=>k13 hu p9 p13)
   let p15:=fun hu=>k375 hu p13 a3 a10
   let p16:=nn (fun hu=>k46 hu p15 a2)
   k289 p14 p16
  have k479:c 50 = 0 → c 22 ≠ 2 → c 9 ≠ 1 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k297 hu a0
   let p1:=fun hu=>k165 a4 hu
   let p2:=nn (fun hu=>k41 p0 hu p1)
   let p3:=fun hu=>k206 hu p2
   let p4:=fun hu=>k213 hu a5
   let p5:=nn (fun hu=>k21 hu p3 p4)
   let p6:=fun hu=>k139 p5 hu
   let p7:=nn (fun hu=>k54 p6 a3 hu)
   let p8:=fun hu=>k302 hu p7
   let p9:=fun hu=>k238 p5 hu
   let p10:=fun hu=>k373 hu p9 a3 p4
   let p11:=fun hu=>k272 hu a0
   let p12:=fun hu=>k111 a4 hu
   let p13:=nn (fun hu=>k76 p11 hu p12)
   let p14:=fun hu=>k281 p13 hu
   let p15:=fun hu=>k228 hu a0
   let p16:=nn (fun hu=>k468 hu a3 a4 a5)
   let p17:=fun hu=>k257 hu a5
   let p18:=nn (fun hu=>k435 p16 hu p15 p17)
   let p19:=fun hu=>k348 p18 hu
   let p20:=nn (fun hu=>k69 p15 p19 hu)
   let p21:=nn (fun hu=>k475 hu a2 a3 a4 a5)
   let p22:=fun hu=>k28 hu p21
   let p23:=fun hu=>k9 p16 hu
   let p24:=fun hu=>k403 hu p23 p17
   let p25:=fun hu=>k114 hu a5
   let p26:=fun hu=>k459 hu p24 p25
   let p27:=fun hu=>k441 hu a3 a4 a5
   let p28:=fun hu=>k478 hu p8 p10 p9 p14 p20 p11 a1 p22 p26 p27 a5
   let p29:=fun hu=>k131 p13 hu
   let p30:=nn (fun hu=>k477 p28 hu p8 p9 p14 p11 p15 a1 a2 p27 p29 a5)
   let p31:=fun hu=>k242 hu p30
   let p32:=fun hu=>k167 hu p30
   let p33:=nn (fun hu=>k25 p32 p27 hu)
   let p34:=fun hu=>k224 hu p33
   let p35:=fun hu=>k375 hu p34 p9 p27
   let p36:=nn (fun hu=>k46 hu p35 p10)
   let p37:=fun hu=>k289 hu p36
   let p38:=fun hu=>k88 p30 hu
   let p39:=fun hu=>k398 hu p37 p27 p38
   let p40:=nn (fun hu=>k47 p31 p39 hu)
   let p41:=fun hu=>k294 p40 hu
   let p42:=fun hu=>k374 hu p41 p26
   let p43:=nn (fun hu=>k13 p37 hu p34)
   let p44:=fun hu=>k209 p43 hu
   k16 p42 p44 p8
  have k480:c 22 ≠ 2 → c 9 ≠ 1 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k479 hu a0 a1 a2 a3 a4
   let p2:=fun hu=>k198 hu a4
   let p3:=nn (fun hu=>k92 p1 hu p2)
   let p4:=fun hu=>k273 hu p3
   let p5:=nn (fun hu=>k461 p4 hu a1 a0 a3)
   let p6:=fun hu=>k194 hu p5
   let p7:=nn (fun hu=>k30 p0 hu p6)
   let p8:=fun hu=>k220 hu p5
   let p9:=nn (fun hu=>k386 a3 hu a1 p4 a0)
   let p10:=fun hu=>k199 p9 hu
   let p11:=fun hu=>k441 hu a2 a3 a4
   let p12:=fun hu=>k213 hu a4
   let p13:=nn (fun hu=>k474 p3 a0 hu p8 p10 a1 p11 a2 a3 p12)
   k235 p7 p13
  have k481:c 9 ≠ 1 → c 28 ≠ 1 → c 2 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k354 hu
   let p1:=nn (fun hu=>k480 hu a0 a1 a2 a3)
   let p2:=fun hu=>k172 hu p1
   let p3:=nn (fun hu=>k18 hu a0 p2)
   let p4:=fun hu=>k150 p3 hu
   let p5:=nn (fun hu=>k475 hu a0 a1 a2 a3)
   let p6:=fun hu=>k233 p5 hu
   let p7:=nn (fun hu=>k89 p4 hu p6)
   let p8:=fun hu=>k309 p7 hu
   let p9:=fun hu=>k424 hu a3
   let p10:=nn (fun hu=>k98 hu p8 p9)
   let p11:=fun hu=>k331 hu p10
   let p12:=nn (fun hu=>k468 hu a1 a2 a3)
   let p13:=fun hu=>k111 a2 hu
   let p14:=fun hu=>k257 hu a3
   let p15:=fun hu=>k471 hu p2 p12 p13 p14
   let p16:=fun hu=>k198 hu a3
   let p17:=nn (fun hu=>k92 p15 hu p16)
   let p18:=fun hu=>k298 hu p17
   let p19:=fun hu=>k165 a2 hu
   let p20:=nn (fun hu=>k41 hu p18 p19)
   let p21:=fun hu=>k205 hu p20
   let p22:=fun hu=>k213 hu a3
   let p23:=nn (fun hu=>k21 p21 hu p22)
   let p24:=fun hu=>k239 p23 hu
   let p25:=fun hu=>k190 hu p20
   let p26:=fun hu=>k358 hu
   let p27:=fun hu=>k177 a2 hu
   let p28:=nn (fun hu=>k83 p26 hu p27)
   let p29:=fun hu=>k142 hu p28
   let p30:=nn (fun hu=>k29 p25 p29 hu)
   let p31:=fun hu=>k252 p30 hu
   let p32:=nn (fun hu=>k57 hu p24 p31)
   let p33:=fun hu=>k145 p32 hu
   let p34:=fun hu=>k360 hu
   let p35:=fun hu=>k129 hu p30
   let p36:=nn (fun hu=>k20 p34 hu p35)
   let p37:=fun hu=>k341 p36 hu
   let p38:=nn (fun hu=>k85 p33 p37 hu)
   let p39:=fun hu=>k277 hu p38
   let p40:=fun hu=>k158 hu p32
   let p41:=fun hu=>k441 hu a1 a2 a3
   let p42:=fun hu=>k361 hu
   let p43:=fun hu=>k226 a2 hu
   let p44:=nn (fun hu=>k40 p42 hu p43)
   let p45:=fun hu=>k203 p44 hu
   let p46:=fun hu=>k450 hu p39 p40 p1 p41 a1 p45
   let p47:=nn (fun hu=>k87 p11 hu p46)
   let p48:=fun hu=>k200 hu p47
   let p49:=nn (fun hu=>k444 p48 hu p1 p45)
   let p50:=fun hu=>k194 hu p49
   let p51:=nn (fun hu=>k30 p0 hu p50)
   let p52:=fun hu=>k220 hu p49
   let p53:=nn (fun hu=>k473 p1 hu p52 p11 a1 a2 a3)
   k235 p51 p53
  have k482:c 2 = 2 → c 50 = 1 → c 22 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k298 hu a1
   let p2:=fun hu=>k165 a0 hu
   let p3:=nn (fun hu=>k41 hu p1 p2)
   let p4:=fun hu=>k205 hu p3
   let p5:=fun hu=>k213 hu a3
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k140 p6 hu
   let p8:=nn (fun hu=>k481 hu p7 a0 a3)
   let p9:=fun hu=>k273 hu a1
   let p10:=fun hu=>k111 a0 hu
   let p11:=nn (fun hu=>k76 hu p9 p10)
   let p12:=fun hu=>k280 p11 hu
   let p13:=fun hu=>k229 hu a1
   let p14:=nn (fun hu=>k418 p8 p12 p13 hu)
   let p15:=fun hu=>k233 hu p14
   let p16:=fun hu=>k425 p3 hu a0 a3
   let p17:=fun hu=>k104 a2 hu
   let p18:=fun hu=>k470 hu p15 p16 p17
   let p19:=fun hu=>k239 p6 hu
   let p20:=fun hu=>k190 hu p3
   let p21:=fun hu=>k358 hu
   let p22:=fun hu=>k177 a0 hu
   let p23:=nn (fun hu=>k83 p21 hu p22)
   let p24:=fun hu=>k142 hu p23
   let p25:=nn (fun hu=>k29 p20 p24 hu)
   let p26:=fun hu=>k252 p25 hu
   let p27:=nn (fun hu=>k57 hu p19 p26)
   let p28:=fun hu=>k145 p27 hu
   let p29:=fun hu=>k360 hu
   let p30:=fun hu=>k129 hu p25
   let p31:=nn (fun hu=>k20 p29 hu p30)
   let p32:=fun hu=>k341 p31 hu
   let p33:=nn (fun hu=>k85 p28 p32 hu)
   let p34:=fun hu=>k277 hu p33
   let p35:=fun hu=>k158 hu p27
   let p36:=fun hu=>k361 hu
   let p37:=fun hu=>k226 a0 hu
   let p38:=nn (fun hu=>k40 p36 hu p37)
   let p39:=fun hu=>k203 p38 hu
   let p40:=fun hu=>k450 hu p34 p35 a2 p16 p7 p39
   let p41:=nn (fun hu=>k87 p18 hu p40)
   let p42:=fun hu=>k200 hu p41
   let p43:=nn (fun hu=>k444 p42 hu a2 p39)
   let p44:=fun hu=>k194 hu p43
   let p45:=nn (fun hu=>k30 p0 hu p44)
   let p46:=fun hu=>k220 hu p43
   let p47:=nn (fun hu=>k473 a2 hu p46 p18 p7 a0 a3)
   k235 p45 p47
  have k483:c 29 = 0 → c 9 = 1 → c 48 ≠ 0 → c 13 ≠ 1 → c 28 ≠ 1 → c 50 = 1 → c 22 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k482 hu a5 a6 a7
   let p1:=fun hu=>k298 hu a5
   let p2:=nn (fun hu=>k380 a0 hu p0 a3 p1)
   let p3:=fun hu=>k15 hu p2
   let p4:=fun hu=>k213 hu a7
   let p5:=nn (fun hu=>k383 a3 p0 p3 hu p1 a4 p4)
   let p6:=fun hu=>k133 p5 hu
   let p7:=fun hu=>k151 a1 hu
   let p8:=fun hu=>k248 hu a1
   let p9:=fun hu=>k339 a1 hu
   let p10:=fun hu=>k361 hu
   let p11:=fun hu=>k237 hu a0
   let p12:=fun hu=>k366 hu
   let p13:=nn (fun hu=>k7 p11 p12 hu)
   let p14:=fun hu=>k108 p13 hu
   let p15:=nn (fun hu=>k40 p10 hu p14)
   let p16:=fun hu=>k225 hu p15
   let p17:=nn (fun hu=>k4 hu p16 p0)
   let p18:=fun hu=>k109 p17 hu
   let p19:=fun hu=>k273 hu a5
   let p20:=nn (fun hu=>k76 p18 p19 hu)
   let p21:=fun hu=>k282 p20 hu
   let p22:=nn (fun hu=>k79 hu p9 p21)
   let p23:=fun hu=>k286 hu p22
   let p24:=fun hu=>k257 hu a7
   let p25:=fun hu=>k435 hu p8 p23 p24
   let p26:=fun hu=>k203 p15 hu
   let p27:=fun hu=>k114 hu a7
   let p28:=fun hu=>k448 hu a2 a6 a4 p26 p27
   let p29:=fun hu=>k439 hu p28 p24
   let p30:=nn (fun hu=>k8 p25 p29 hu)
   let p31:=nn (fun hu=>k433 p30 hu p8)
   let p32:=fun hu=>k233 p31 hu
   let p33:=nn (fun hu=>k89 hu p7 p32)
   let p34:=fun hu=>k308 p33 hu
   let p35:=fun hu=>k104 a6 hu
   let p36:=nn (fun hu=>k98 p34 hu p35)
   let p37:=fun hu=>k180 hu p36
   let p38:=fun hu=>k316 hu p33
   let p39:=fun hu=>k353 hu
   let p40:=nn (fun hu=>k49 p38 p39 hu)
   let p41:=fun hu=>k162 hu p40
   k39 p6 p37 p41
  have k484:c 8 = 2 → c 23 ≠ 2 → c 29 ≠ 0 → c 13 ≠ 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k210 hu a0
   let p1:=fun hu=>k375 hu p0 a2 a3
   let p2:=nn (fun hu=>k46 hu p1 a1)
   let p3:=fun hu=>k302 a0 hu
   let p4:=nn (fun hu=>k54 hu a4 p3)
   k105 p2 p4
  have k485:c 36 = 1 → c 37 ≠ 1 → c 42 ≠ 1 → c 48 ≠ 0 → c 28 ≠ 1 → c 22 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k114 hu a6
   let p1:=nn (fun hu=>k448 a0 a3 a5 a4 hu p0)
   let p2:=fun hu=>k183 hu p1
   let p3:=fun hu=>k175 a5 hu
   let p4:=nn (fun hu=>k74 hu p2 p3)
   let p5:=fun hu=>k324 p4 hu
   let p6:=fun hu=>k154 hu a0
   let p7:=fun hu=>k257 hu a6
   let p8:=nn (fun hu=>k58 hu p6 p7)
   let p9:=fun hu=>k350 p8 hu
   let p10:=nn (fun hu=>k69 p9 a1 hu)
   let p11:=fun hu=>k288 p10 hu
   k79 p5 a2 p11
  have k486:c 50 = 1 → c 9 = 1 → c 48 ≠ 0 → c 13 ≠ 1 → c 28 ≠ 1 → c 22 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k482 hu a0 a5 a6
   let p1:=fun hu=>k354 hu
   let p2:=fun hu=>k273 hu a0
   let p3:=fun hu=>k229 hu a0
   let p4:=fun hu=>k339 a1 hu
   let p5:=fun hu=>k485 hu p3 p4 a2 a4 a5 a6
   let p6:=fun hu=>k114 hu a6
   let p7:=fun hu=>k459 hu p5 p6
   let p8:=fun hu=>k483 hu a1 a2 a3 a4 a0 a5 a6
   let p9:=fun hu=>k213 hu a6
   let p10:=fun hu=>k373 hu p8 a4 p9
   let p11:=fun hu=>k484 hu p10 p8 a3 a4
   let p12:=nn (fun hu=>k442 p7 p11 p10 p8 a1 hu a3 a6)
   let p13:=fun hu=>k248 hu a1
   let p14:=fun hu=>k257 hu a6
   let p15:=nn (fun hu=>k435 p12 p13 hu p14)
   let p16:=fun hu=>k286 p15 hu
   let p17:=nn (fun hu=>k79 p16 p4 hu)
   let p18:=fun hu=>k282 hu p17
   let p19:=nn (fun hu=>k76 hu p2 p18)
   let p20:=fun hu=>k130 p19 hu
   let p21:=fun hu=>k361 hu
   let p22:=fun hu=>k109 hu p19
   let p23:=nn (fun hu=>k4 p22 hu p0)
   let p24:=fun hu=>k225 p23 hu
   let p25:=nn (fun hu=>k40 p21 p24 hu)
   let p26:=fun hu=>k204 p25 hu
   let p27:=nn (fun hu=>k86 p20 hu p26)
   let p28:=fun hu=>k183 hu p27
   let p29:=fun hu=>k175 a5 hu
   let p30:=nn (fun hu=>k74 hu p28 p29)
   let p31:=fun hu=>k185 hu p30
   let p32:=fun hu=>k356 hu
   let p33:=fun hu=>k245 hu p27
   let p34:=nn (fun hu=>k12 p32 p33 hu)
   let p35:=fun hu=>k269 p34 hu
   let p36:=nn (fun hu=>k60 p31 hu p35)
   let p37:=fun hu=>k116 hu p36
   let p38:=fun hu=>k285 hu a5
   let p39:=nn (fun hu=>k31 hu p37 p38)
   let p40:=fun hu=>k313 p39 hu
   let p41:=fun hu=>k378 hu p35 p37
   let p42:=nn (fun hu=>k50 p40 hu p41)
   let p43:=fun hu=>k193 hu p42
   let p44:=nn (fun hu=>k30 p1 p43 hu)
   let p45:=fun hu=>k236 p44 hu
   let p46:=fun hu=>k374 hu p45 p7
   let p47:=nn (fun hu=>k16 p46 hu p11)
   let p48:=fun hu=>k209 hu p47
   let p49:=fun hu=>k298 hu a0
   let p50:=nn (fun hu=>k383 a3 p0 p48 hu p49 a4 p9)
   let p51:=fun hu=>k222 hu p50
   let p52:=nn (fun hu=>k438 p45 hu p7 p11)
   let p53:=fun hu=>k292 hu p52
   let p54:=fun hu=>k219 hu p42
   let p55:=nn (fun hu=>k47 p53 p54 hu)
   let p56:=fun hu=>k127 hu p55
   k13 p51 p48 p56
  have k487:c 49 = 0 → c 48 ≠ 0 → c 13 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k308 a0 hu
   let p1:=nn (fun hu=>k98 p0 hu a3)
   let p2:=fun hu=>k180 hu p1
   let p3:=fun hu=>k316 hu a0
   let p4:=fun hu=>k353 hu
   let p5:=nn (fun hu=>k49 p3 p4 hu)
   let p6:=fun hu=>k162 hu p5
   let p7:=nn (fun hu=>k39 hu p2 p6)
   let p8:=fun hu=>k133 hu p7
   let p9:=fun hu=>k332 hu p1
   let p10:=nn (fun hu=>k87 a1 p9 hu)
   let p11:=fun hu=>k169 hu p10
   k25 p8 a2 p11
  have k488:c 9 = 1 → c 48 ≠ 0 → c 13 ≠ 1 → c 28 ≠ 1 → c 22 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k248 hu a0
   let p1:=fun hu=>k486 hu a0 a1 a2 a3 a4 a5
   let p2:=fun hu=>k198 hu a5
   let p3:=nn (fun hu=>k92 hu p1 p2)
   let p4:=fun hu=>k228 hu p3
   let p5:=fun hu=>k257 hu a5
   let p6:=fun hu=>k435 hu p0 p4 p5
   let p7:=fun hu=>k104 a4 hu
   let p8:=fun hu=>k487 hu a1 a2 p7
   let p9:=fun hu=>k151 a0 hu
   let p10:=nn (fun hu=>k89 p8 p9 hu)
   let p11:=fun hu=>k233 hu p10
   let p12:=fun hu=>k433 hu p11 p0
   let p13:=nn (fun hu=>k8 p6 hu p12)
   let p14:=nn (fun hu=>k439 p13 hu p5)
   let p15:=fun hu=>k114 hu a5
   let p16:=nn (fun hu=>k448 p14 a1 a4 a3 hu p15)
   let p17:=fun hu=>k183 hu p16
   let p18:=fun hu=>k175 a4 hu
   let p19:=nn (fun hu=>k74 hu p17 p18)
   let p20:=fun hu=>k324 p19 hu
   let p21:=fun hu=>k339 a0 hu
   let p22:=fun hu=>k272 hu p3
   let p23:=fun hu=>k131 hu p16
   let p24:=nn (fun hu=>k76 p22 p23 hu)
   let p25:=fun hu=>k282 p24 hu
   k79 p20 p21 p25
  have k489:c 47 = 1 → c 50 = 0 → c 42 ≠ 0 → c 3 ≠ 0 → c 28 ≠ 1 → c 22 = 2 → c 13 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k354 hu
   let p1:=fun hu=>k183 hu a0
   let p2:=fun hu=>k175 a5 hu
   let p3:=nn (fun hu=>k74 hu p1 p2)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k356 hu
   let p6:=fun hu=>k245 hu a0
   let p7:=nn (fun hu=>k12 p5 p6 hu)
   let p8:=fun hu=>k269 p7 hu
   let p9:=nn (fun hu=>k60 p4 hu p8)
   let p10:=fun hu=>k116 hu p9
   let p11:=fun hu=>k285 hu a5
   let p12:=nn (fun hu=>k31 hu p10 p11)
   let p13:=fun hu=>k313 p12 hu
   let p14:=fun hu=>k378 hu p8 p10
   let p15:=nn (fun hu=>k50 p13 hu p14)
   let p16:=fun hu=>k193 hu p15
   let p17:=nn (fun hu=>k30 p0 p16 hu)
   let p18:=fun hu=>k236 p17 hu
   let p19:=fun hu=>k228 hu a1
   let p20:=fun hu=>k272 hu a1
   let p21:=fun hu=>k131 hu a0
   let p22:=nn (fun hu=>k76 p20 p21 hu)
   let p23:=fun hu=>k282 p22 hu
   let p24:=nn (fun hu=>k79 a2 hu p23)
   let p25:=fun hu=>k287 hu p24
   let p26:=nn (fun hu=>k69 p19 p25 hu)
   let p27:=fun hu=>k349 hu p26
   let p28:=nn (fun hu=>k5 a3 hu p27)
   let p29:=fun hu=>k319 p28 hu
   let p30:=fun hu=>k257 hu a7
   let p31:=fun hu=>k403 hu p29 p30
   let p32:=fun hu=>k114 hu a7
   let p33:=fun hu=>k459 hu p31 p32
   let p34:=fun hu=>k374 hu p18 p33
   let p35:=fun hu=>k366 hu
   let p36:=fun hu=>k361 hu
   let p37:=fun hu=>k203 hu a0
   let p38:=nn (fun hu=>k40 p36 p37 hu)
   let p39:=fun hu=>k108 hu p38
   let p40:=nn (fun hu=>k7 hu p35 p39)
   let p41:=fun hu=>k237 p40 hu
   let p42:=fun hu=>k213 hu a7
   let p43:=fun hu=>k373 hu p41 a4 p42
   let p44:=fun hu=>k484 hu p43 p41 a6 a4
   let p45:=nn (fun hu=>k16 p34 hu p44)
   let p46:=fun hu=>k209 hu p45
   let p47:=nn (fun hu=>k438 p18 hu p33 p44)
   let p48:=fun hu=>k292 hu p47
   let p49:=fun hu=>k219 hu p15
   let p50:=nn (fun hu=>k47 p48 p49 hu)
   let p51:=fun hu=>k127 hu p50
   let p52:=nn (fun hu=>k13 hu p46 p51)
   let p53:=fun hu=>k375 hu p51 p41 a6
   let p54:=nn (fun hu=>k46 hu p53 p43)
   k289 p52 p54
  have k490:c 42 = 1 → c 47 ≠ 1 → c 41 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k325 hu a0
   let p1:=nn (fun hu=>k74 hu p0 a3)
   let p2:=fun hu=>k182 p1 hu
   let p3:=fun hu=>k281 hu a0
   let p4:=nn (fun hu=>k76 a2 p3 hu)
   let p5:=fun hu=>k132 p4 hu
   k86 p2 a1 p5
  have k491:c 3 = 2 → c 5 ≠ 0 → c 47 ≠ 1 → c 28 ≠ 1 → c 22 = 2 → c 13 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k320 a0 hu
   let p1:=nn (fun hu=>k8 a1 hu p0)
   let p2:=fun hu=>k257 hu a6
   let p3:=nn (fun hu=>k439 p1 hu p2)
   let p4:=fun hu=>k330 a0 hu
   let p5:=fun hu=>k104 a4 hu
   let p6:=fun hu=>k470 hu p4 a5 p5
   let p7:=fun hu=>k114 hu a6
   k448 p3 p6 a4 a3 a2 p7
  have k492:c 50 = 0 → c 41 ≠ 2 → c 47 ≠ 1 → c 28 ≠ 1 → c 22 = 2 → c 13 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k172 hu a4
   let p1:=fun hu=>k257 hu a6
   let p2:=fun hu=>k471 a0 p0 hu a1 p1
   let p3:=fun hu=>k468 p2 a3 hu a6
   let p4:=fun hu=>k449 a0 hu p0 a1
   let p5:=fun hu=>k491 hu p2 a2 a3 a4 a5 a6
   let p6:=nn (fun hu=>k5 hu p4 p5)
   let p7:=fun hu=>k247 p6 hu
   let p8:=nn (fun hu=>k18 p7 hu p0)
   let p9:=nn (fun hu=>k488 p8 hu a5 a3 a4 a6)
   let p10:=fun hu=>k167 hu p9
   let p11:=fun hu=>k446 hu p8 a4 p2 a5 a3 a2 a6
   let p12:=fun hu=>k213 hu a6
   let p13:=nn (fun hu=>k21 p11 hu p12)
   let p14:=fun hu=>k206 p13 hu
   let p15:=nn (fun hu=>k383 a5 p3 hu p10 p14 a3 p12)
   let p16:=fun hu=>k209 p15 hu
   let p17:=fun hu=>k15 p15 hu
   let p18:=fun hu=>k380 hu p17 p3 a5 p14
   let p19:=fun hu=>k239 p13 hu
   let p20:=nn (fun hu=>k57 p18 p19 hu)
   let p21:=fun hu=>k160 hu p20
   let p22:=fun hu=>k484 hu p21 p18 a5 a3
   let p23:=nn (fun hu=>k16 hu p16 p22)
   let p24:=fun hu=>k242 hu p9
   let p25:=fun hu=>k88 p9 hu
   let p26:=fun hu=>k408 hu p3 p14 a3 a5 p25 p12
   let p27:=nn (fun hu=>k47 p24 p26 hu)
   let p28:=fun hu=>k294 p27 hu
   let p29:=fun hu=>k355 hu
   let p30:=fun hu=>k104 a4 hu
   let p31:=nn (fun hu=>k470 p9 hu a5 p30)
   let p32:=fun hu=>k215 hu p31
   let p33:=nn (fun hu=>k24 p29 hu p32)
   let p34:=fun hu=>k216 hu p33
   let p35:=fun hu=>k403 hu p34 p1
   let p36:=fun hu=>k114 hu a6
   let p37:=fun hu=>k459 hu p35 p36
   k374 p23 p28 p37
  have k493:c 41 ≠ 2 → c 47 ≠ 1 → c 28 ≠ 1 → c 22 = 2 → c 13 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k492 hu a0 a1 a2 a3 a4 a5
   let p2:=fun hu=>k198 hu a5
   let p3:=nn (fun hu=>k92 p1 hu p2)
   let p4:=fun hu=>k273 hu p3
   let p5:=nn (fun hu=>k76 hu p4 a0)
   let p6:=fun hu=>k109 hu p5
   let p7:=fun hu=>k482 hu p3 a3 a5
   let p8:=nn (fun hu=>k4 p6 hu p7)
   let p9:=fun hu=>k225 p8 hu
   let p10:=fun hu=>k130 p5 hu
   let p11:=nn (fun hu=>k86 p10 a1 hu)
   let p12:=fun hu=>k204 hu p11
   k40 p0 p9 p12
  have k494:c 42 ≠ 1 → c 47 ≠ 1 → c 28 ≠ 1 → c 22 = 2 → c 13 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k493 hu a1 a2 a3 a4 a5)
   let p1:=fun hu=>k111 hu p0
   let p2:=fun hu=>k282 p0 hu
   let p3:=nn (fun hu=>k79 hu a0 p2)
   let p4:=fun hu=>k338 hu p3
   let p5:=fun hu=>k172 hu a3
   let p6:=nn (fun hu=>k18 p4 hu p5)
   let p7:=nn (fun hu=>k488 p6 hu a4 a2 a3 a5)
   let p8:=fun hu=>k167 hu p7
   let p9:=fun hu=>k286 hu p3
   let p10:=fun hu=>k440 hu p5 a0 p9
   let p11:=fun hu=>k257 hu a5
   let p12:=fun hu=>k435 hu p10 p9 p11
   let p13:=fun hu=>k446 hu p6 a3 p12 a4 a2 a1 a5
   let p14:=fun hu=>k213 hu a5
   let p15:=nn (fun hu=>k21 p13 hu p14)
   let p16:=fun hu=>k206 p15 hu
   let p17:=nn (fun hu=>k383 a4 p1 hu p8 p16 a2 p14)
   let p18:=fun hu=>k209 p17 hu
   let p19:=fun hu=>k15 p17 hu
   let p20:=fun hu=>k380 hu p19 p1 a4 p16
   let p21:=fun hu=>k239 p15 hu
   let p22:=nn (fun hu=>k57 p20 p21 hu)
   let p23:=fun hu=>k160 hu p22
   let p24:=fun hu=>k484 hu p23 p20 a4 a2
   let p25:=nn (fun hu=>k16 hu p18 p24)
   let p26:=fun hu=>k242 hu p7
   let p27:=fun hu=>k88 p7 hu
   let p28:=fun hu=>k408 hu p1 p16 a2 a4 p27 p14
   let p29:=nn (fun hu=>k47 p26 p28 hu)
   let p30:=fun hu=>k294 p29 hu
   let p31:=fun hu=>k355 hu
   let p32:=fun hu=>k104 a3 hu
   let p33:=nn (fun hu=>k470 p7 hu a4 p32)
   let p34:=fun hu=>k215 hu p33
   let p35:=nn (fun hu=>k24 p31 hu p34)
   let p36:=fun hu=>k216 hu p35
   let p37:=fun hu=>k403 hu p36 p11
   let p38:=fun hu=>k114 hu a5
   let p39:=fun hu=>k459 hu p37 p38
   k374 p25 p30 p39
  have k495:c 47 ≠ 1 → c 28 ≠ 1 → c 22 = 2 → c 13 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k494 hu a0 a1 a2 a3 a4)
   let p1:=nn (fun hu=>k493 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k78 hu p1
   let p3:=fun hu=>k175 a2 hu
   k490 p0 a0 p2 p3
  have k496:c 18 ≠ 1 → c 21 ≠ 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 8 ≠ 2 → c 2 ≠ 2 → c 28 ≠ 1 → c 13 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k374 hu a2 a0
   let p1:=nn (fun hu=>k16 p0 hu a4)
   let p2:=fun hu=>k209 hu p1
   let p3:=nn (fun hu=>k383 a7 a5 p2 hu a1 a6 a8)
   let p4:=fun hu=>k222 hu p3
   let p5:=nn (fun hu=>k438 a2 hu a0 a4)
   let p6:=fun hu=>k292 hu p5
   let p7:=nn (fun hu=>k47 p6 a3 hu)
   let p8:=fun hu=>k127 hu p7
   k13 p4 p2 p8
  have k497:c 28 ≠ 1 → c 22 = 2 → c 13 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k495 hu a0 a1 a2 a3)
   let p1:=fun hu=>k183 hu p0
   let p2:=fun hu=>k175 a1 hu
   let p3:=nn (fun hu=>k74 hu p1 p2)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k356 hu
   let p6:=fun hu=>k245 hu p0
   let p7:=nn (fun hu=>k12 p5 p6 hu)
   let p8:=fun hu=>k269 p7 hu
   let p9:=nn (fun hu=>k60 p4 hu p8)
   let p10:=fun hu=>k116 hu p9
   let p11:=fun hu=>k285 hu a1
   let p12:=nn (fun hu=>k31 hu p10 p11)
   let p13:=fun hu=>k199 p12 hu
   let p14:=fun hu=>k488 hu p13 a2 a0 a1 a3
   let p15:=fun hu=>k172 hu a1
   let p16:=nn (fun hu=>k18 hu p14 p15)
   let p17:=fun hu=>k247 hu p16
   let p18:=fun hu=>k324 p3 hu
   let p19:=fun hu=>k489 p0 hu p18 p17 a0 a1 a2 a3
   let p20:=fun hu=>k198 hu a3
   let p21:=nn (fun hu=>k92 p19 hu p20)
   let p22:=fun hu=>k298 hu p21
   let p23:=fun hu=>k354 hu
   let p24:=fun hu=>k313 p12 hu
   let p25:=fun hu=>k378 hu p8 p10
   let p26:=nn (fun hu=>k50 p24 hu p25)
   let p27:=fun hu=>k193 hu p26
   let p28:=nn (fun hu=>k30 p23 p27 hu)
   let p29:=fun hu=>k236 p28 hu
   let p30:=fun hu=>k219 hu p26
   let p31:=fun hu=>k366 hu
   let p32:=fun hu=>k361 hu
   let p33:=fun hu=>k203 hu p0
   let p34:=nn (fun hu=>k40 p32 p33 hu)
   let p35:=fun hu=>k108 hu p34
   let p36:=nn (fun hu=>k7 hu p31 p35)
   let p37:=fun hu=>k237 p36 hu
   let p38:=fun hu=>k213 hu a3
   let p39:=fun hu=>k373 hu p37 a0 p38
   let p40:=fun hu=>k484 hu p39 p37 a2 a0
   let p41:=fun hu=>k226 hu p34
   let p42:=nn (fun hu=>k496 hu p22 p29 p30 p40 p41 a0 a2 p38)
   let p43:=fun hu=>k114 hu a3
   let p44:=nn (fun hu=>k459 p42 hu p43)
   let p45:=fun hu=>k257 hu a3
   let p46:=nn (fun hu=>k403 p44 hu p45)
   let p47:=fun hu=>k319 hu p46
   let p48:=nn (fun hu=>k5 p17 p47 hu)
   let p49:=fun hu=>k154 hu p44
   let p50:=nn (fun hu=>k58 hu p49 p45)
   let p51:=fun hu=>k350 p50 hu
   let p52:=fun hu=>k229 hu p21
   let p53:=nn (fun hu=>k69 p51 p52 hu)
   k349 p48 p53
  have k498:c 17 = 1 → c 27 = 1 → c 48 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k293 hu a1
   let p1:=fun hu=>k200 a0 hu
   let p2:=nn (fun hu=>k87 a2 p1 hu)
   let p3:=fun hu=>k244 hu p2
   let p4:=nn (fun hu=>k47 hu p0 p3)
   let p5:=fun hu=>k314 a0 hu
   let p6:=fun hu=>k354 hu
   let p7:=fun hu=>k235 hu a1
   let p8:=nn (fun hu=>k30 p6 p7 hu)
   let p9:=fun hu=>k194 p8 hu
   let p10:=nn (fun hu=>k50 hu p5 p9)
   k218 p4 p10
  have k499:c 37 = 2 → c 3 ≠ 1 → c 42 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k349 hu a0
   let p1:=nn (fun hu=>k5 hu a1 p0)
   let p2:=fun hu=>k247 p1 hu
   let p3:=fun hu=>k288 a0 hu
   let p4:=nn (fun hu=>k79 a2 hu p3)
   let p5:=fun hu=>k339 hu p4
   k18 p2 p5 a3
  have k500:c 53 = 2 → c 18 ≠ 2 → c 24 = 0 → c 29 ≠ 0 → c 42 ≠ 0 → c 41 ≠ 1 → c 9 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k213 hu a0
   let p1:=fun hu=>k372 a2 a7 a3 hu p0
   let p2:=fun hu=>k114 hu a0
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k147 hu p3
   let p5:=nn (fun hu=>k35 p4 hu a1)
   let p6:=nn (fun hu=>k459 p5 hu p2)
   let p7:=fun hu=>k154 hu p6
   let p8:=fun hu=>k257 hu a0
   let p9:=nn (fun hu=>k58 hu p7 p8)
   let p10:=fun hu=>k350 p9 hu
   let p11:=nn (fun hu=>k403 p6 hu p8)
   let p12:=fun hu=>k319 hu p11
   let p13:=fun hu=>k499 hu p12 a4 a6
   let p14:=nn (fun hu=>k69 p10 hu p13)
   let p15:=fun hu=>k229 p14 hu
   let p16:=fun hu=>k198 hu a0
   let p17:=nn (fun hu=>k92 hu p15 p16)
   let p18:=fun hu=>k272 hu p17
   let p19:=fun hu=>k287 p14 hu
   let p20:=nn (fun hu=>k79 a4 p19 hu)
   let p21:=fun hu=>k282 hu p20
   k76 p18 a5 p21
  have k501:c 37 = 1 → c 53 ≠ 2 → c 8 ≠ 1 → c 24 = 0 → c 29 ≠ 0 → c 2 ≠ 2 → c 42 ≠ 0 → c 41 ≠ 1 → c 26 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k287 a0 hu
   let p1:=nn (fun hu=>k79 a6 p0 hu)
   let p2:=fun hu=>k282 hu p1
   let p3:=nn (fun hu=>k76 hu a7 p2)
   let p4:=fun hu=>k109 hu p3
   let p5:=nn (fun hu=>k4 p4 hu a5)
   let p6:=fun hu=>k164 p5 hu
   let p7:=fun hu=>k272 p3 hu
   let p8:=fun hu=>k229 a0 hu
   let p9:=nn (fun hu=>k92 p7 p8 hu)
   let p10:=fun hu=>k299 hu p9
   let p11:=nn (fun hu=>k41 hu p6 p10)
   let p12:=fun hu=>k190 hu p11
   let p13:=fun hu=>k358 hu
   let p14:=fun hu=>k176 p5 hu
   let p15:=nn (fun hu=>k83 p13 p14 hu)
   let p16:=fun hu=>k143 hu p15
   let p17:=nn (fun hu=>k29 p12 hu p16)
   let p18:=fun hu=>k251 p17 hu
   let p19:=nn (fun hu=>k57 a4 p18 hu)
   let p20:=fun hu=>k160 hu p19
   let p21:=fun hu=>k205 hu p11
   let p22:=fun hu=>k240 hu p19
   let p23:=nn (fun hu=>k21 p21 hu p22)
   let p24:=fun hu=>k140 p23 hu
   let p25:=fun hu=>k484 hu p20 a4 a9 p24
   let p26:=nn (fun hu=>k16 hu a2 p25)
   let p27:=fun hu=>k300 p26 hu
   let p28:=nn (fun hu=>k54 p27 p24 hu)
   let p29:=fun hu=>k212 p23 hu
   let p30:=nn (fun hu=>k100 hu p29 a1)
   let p31:=fun hu=>k112 hu p30
   let p32:=fun hu=>k372 a3 a8 a4 hu p22
   let p33:=nn (fun hu=>k95 p31 p32 hu)
   k138 p28 p33
  have k502:c 28 ≠ 1 → c 11 ≠ 2 → c 28 ≠ 2 → c 8 ≠ 1 → c 29 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k54 hu a0 a2)
   let p1:=fun hu=>k300 hu p0
   let p2:=fun hu=>k373 hu a4 a0 a1
   let p3:=fun hu=>k484 hu p2 a4 a5 a0
   k16 p1 a3 p3
  have k503:c 11 = 0 → c 21 ≠ 1 → c 50 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k211 a0 hu
   let p1:=nn (fun hu=>k100 p0 hu a3)
   let p2:=fun hu=>k197 hu p1
   let p3:=fun hu=>k205 a0 hu
   let p4:=nn (fun hu=>k41 p3 a1 hu)
   let p5:=fun hu=>k299 p4 hu
   k92 a2 p2 p5
  have k504:c 11 ≠ 2 → c 28 ≠ 2 → c 11 ≠ 0 → c 8 ≠ 1 → c 29 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k21 a2 hu a0)
   let p1:=fun hu=>k140 p0 hu
   k502 p1 a0 a1 a3 a4 a5
  have k505:c 11 = 2 → c 2 = 1 → c 29 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k164 a1 hu
   let p1:=fun hu=>k207 a0 hu
   let p2:=nn (fun hu=>k41 hu p0 p1)
   let p3:=fun hu=>k190 hu p2
   let p4:=fun hu=>k240 a0 hu
   let p5:=nn (fun hu=>k57 a2 hu p4)
   let p6:=fun hu=>k251 hu p5
   let p7:=fun hu=>k358 hu
   let p8:=fun hu=>k176 a1 hu
   let p9:=nn (fun hu=>k83 p7 p8 hu)
   let p10:=fun hu=>k143 hu p9
   k29 p3 p6 p10
  have k506:c 2 = 1 → c 50 ≠ 0 → c 53 ≠ 2 → c 8 ≠ 1 → c 24 = 0 → c 29 ≠ 0 → c 26 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k164 a0 hu
   let p1:=fun hu=>k503 hu p0 a1 a2
   let p2:=fun hu=>k505 hu a0 a5
   let p3:=nn (fun hu=>k21 p1 hu p2)
   let p4:=fun hu=>k212 p3 hu
   let p5:=nn (fun hu=>k100 hu p4 a2)
   let p6:=fun hu=>k112 hu p5
   let p7:=fun hu=>k372 a4 a6 a5 hu p2
   let p8:=fun hu=>k140 p3 hu
   let p9:=nn (fun hu=>k502 p8 p2 hu a3 a5 a7)
   let p10:=fun hu=>k138 p9 hu
   k95 p6 p7 p10
  have k507:c 50 ≠ 0 → c 53 ≠ 2 → c 8 ≠ 1 → c 24 = 0 → c 47 = 1 → c 26 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k361 hu
   let p2:=fun hu=>k203 hu a4
   let p3:=nn (fun hu=>k40 p1 p2 hu)
   let p4:=fun hu=>k108 hu p3
   let p5:=nn (fun hu=>k7 hu p0 p4)
   let p6:=fun hu=>k237 p5 hu
   let p7:=fun hu=>k506 hu a0 a1 a2 a3 p6 a5 a6
   let p8:=fun hu=>k226 hu p3
   let p9:=nn (fun hu=>k4 hu p7 p8)
   let p10:=fun hu=>k163 p9 hu
   let p11:=fun hu=>k109 p9 hu
   let p12:=fun hu=>k131 hu a4
   let p13:=nn (fun hu=>k76 p11 p12 hu)
   let p14:=fun hu=>k274 p13 hu
   let p15:=nn (fun hu=>k92 a0 hu p14)
   let p16:=fun hu=>k298 hu p15
   let p17:=nn (fun hu=>k41 p10 p16 hu)
   let p18:=fun hu=>k207 hu p17
   let p19:=fun hu=>k503 hu p16 a0 a1
   let p20:=nn (fun hu=>k504 p18 hu p19 a2 p6 a6)
   let p21:=fun hu=>k197 p15 hu
   let p22:=nn (fun hu=>k100 hu p21 a1)
   let p23:=fun hu=>k112 hu p22
   let p24:=fun hu=>k372 a3 a5 p6 hu p18
   let p25:=nn (fun hu=>k95 p23 p24 hu)
   k138 p20 p25
  have k508:c 24 = 0 → c 42 ≠ 0 → c 47 = 1 → c 9 ≠ 2 → c 26 ≠ 2 → c 27 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k292 a0 hu
   let p2:=nn (fun hu=>k53 p1 hu a5)
   let p3:=fun hu=>k295 p2 hu
   let p4:=nn (fun hu=>k62 p0 p3 hu)
   let p5:=fun hu=>k279 hu p4
   let p6:=fun hu=>k366 hu
   let p7:=fun hu=>k361 hu
   let p8:=fun hu=>k203 hu a2
   let p9:=nn (fun hu=>k40 p7 p8 hu)
   let p10:=fun hu=>k108 hu p9
   let p11:=nn (fun hu=>k7 hu p6 p10)
   let p12:=fun hu=>k237 p11 hu
   let p13:=fun hu=>k131 hu a2
   let p14:=fun hu=>k500 hu p5 a0 p12 a1 p13 a3 a4
   let p15:=fun hu=>k336 hu p2
   let p16:=nn (fun hu=>k507 hu p14 p15 a0 a2 a4 a6)
   let p17:=fun hu=>k228 hu p16
   let p18:=fun hu=>k226 hu p9
   let p19:=fun hu=>k501 hu p14 p15 a0 p12 p18 a1 p13 a4 a6
   let p20:=nn (fun hu=>k69 p17 p19 hu)
   let p21:=nn (fun hu=>k499 p20 hu a1 a3)
   let p22:=fun hu=>k319 p21 hu
   let p23:=fun hu=>k352 hu p20
   let p24:=fun hu=>k403 hu p22 p23
   let p25:=fun hu=>k196 p16 hu
   let p26:=nn (fun hu=>k100 p25 hu p14)
   let p27:=fun hu=>k256 hu p26
   let p28:=nn (fun hu=>k58 hu p27 p23)
   let p29:=fun hu=>k153 p28 hu
   let p30:=nn (fun hu=>k65 p29 p24 hu)
   let p31:=fun hu=>k345 p30 hu
   let p32:=fun hu=>k459 hu p24 p31
   let p33:=nn (fun hu=>k35 hu p32 p5)
   let p34:=fun hu=>k113 hu p26
   let p35:=nn (fun hu=>k95 hu p34 p31)
   k147 p33 p35
  have k509:c 50 = 0 → c 53 ≠ 2 → c 8 ≠ 1 → c 42 ≠ 0 → c 41 ≠ 1 → c 9 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k228 hu a0
   let p1:=fun hu=>k272 hu a0
   let p2:=nn (fun hu=>k76 p1 a4 hu)
   let p3:=fun hu=>k282 p2 hu
   let p4:=nn (fun hu=>k79 a3 hu p3)
   let p5:=fun hu=>k287 hu p4
   let p6:=nn (fun hu=>k69 p0 p5 hu)
   let p7:=nn (fun hu=>k499 p6 hu a3 a5)
   let p8:=fun hu=>k319 p7 hu
   let p9:=fun hu=>k352 hu p6
   let p10:=fun hu=>k403 hu p8 p9
   let p11:=fun hu=>k196 a0 hu
   let p12:=nn (fun hu=>k100 p11 hu a1)
   let p13:=fun hu=>k256 hu p12
   let p14:=nn (fun hu=>k58 hu p13 p9)
   let p15:=fun hu=>k153 p14 hu
   let p16:=nn (fun hu=>k65 p15 p10 hu)
   let p17:=fun hu=>k345 p16 hu
   let p18:=fun hu=>k459 hu p10 p17
   let p19:=fun hu=>k374 hu a6 p18
   let p20:=nn (fun hu=>k16 p19 a2 hu)
   let p21:=fun hu=>k113 hu p12
   let p22:=nn (fun hu=>k95 hu p21 p17)
   let p23:=fun hu=>k147 hu p22
   let p24:=nn (fun hu=>k35 p23 p18 hu)
   k305 p20 p24
  have k510:c 18 = 2 → c 8 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k38 hu a0
   let p1:=fun hu=>k374 hu a2 p0
   let p2:=fun hu=>k305 hu a0
   k16 p1 a1 p2
  have k511:c 11 = 2 → c 50 ≠ 0 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k361 hu
   let p2:=fun hu=>k203 hu a2
   let p3:=nn (fun hu=>k40 p1 p2 hu)
   let p4:=fun hu=>k108 hu p3
   let p5:=nn (fun hu=>k7 hu p0 p4)
   let p6:=fun hu=>k237 p5 hu
   let p7:=fun hu=>k505 a0 hu p6
   let p8:=fun hu=>k226 hu p3
   let p9:=nn (fun hu=>k4 hu p7 p8)
   let p10:=fun hu=>k163 p9 hu
   let p11:=fun hu=>k207 a0 hu
   let p12:=nn (fun hu=>k41 p10 hu p11)
   let p13:=fun hu=>k298 p12 hu
   let p14:=fun hu=>k109 p9 hu
   let p15:=fun hu=>k131 hu a2
   let p16:=nn (fun hu=>k76 p14 p15 hu)
   let p17:=fun hu=>k274 p16 hu
   k92 a1 p13 p17
  have k512:c 53 = 1 → c 50 ≠ 0 → c 53 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k131 hu a3
   let p1:=fun hu=>k197 hu a0
   let p2:=nn (fun hu=>k92 a1 p1 hu)
   let p3:=fun hu=>k274 hu p2
   let p4:=nn (fun hu=>k76 hu p0 p3)
   let p5:=fun hu=>k109 hu p4
   let p6:=fun hu=>k212 hu a0
   let p7:=fun hu=>k511 hu a1 a3
   let p8:=nn (fun hu=>k21 hu p6 p7)
   let p9:=nn (fun hu=>k503 p8 hu a1 a2)
   let p10:=fun hu=>k164 hu p9
   let p11:=fun hu=>k361 hu
   let p12:=fun hu=>k203 hu a3
   let p13:=nn (fun hu=>k40 p11 p12 hu)
   let p14:=fun hu=>k226 hu p13
   k4 p5 p10 p14
  have k513:c 53 ≠ 2 → c 8 ≠ 1 → c 48 = 1 → c 42 ≠ 0 → c 47 = 1 → c 9 ≠ 2 → c 27 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k131 hu a4
   let p1:=fun hu=>k509 hu a0 a1 a3 p0 a5 a6
   let p2:=fun hu=>k512 hu p1 a0 a4
   let p3:=nn (fun hu=>k100 hu p2 a0)
   let p4:=fun hu=>k211 hu p3
   let p5:=fun hu=>k511 hu p1 a4
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k140 p6 hu
   let p8:=fun hu=>k112 hu p3
   let p9:=fun hu=>k377 a4 a2 hu p5
   let p10:=nn (fun hu=>k95 p8 p9 hu)
   let p11:=fun hu=>k138 hu p10
   let p12:=fun hu=>k366 hu
   let p13:=fun hu=>k361 hu
   let p14:=fun hu=>k203 hu a4
   let p15:=nn (fun hu=>k40 p13 p14 hu)
   let p16:=fun hu=>k108 hu p15
   let p17:=nn (fun hu=>k7 hu p12 p16)
   let p18:=fun hu=>k237 p17 hu
   k502 p7 p5 p11 a1 p18 a7
  have k514:c 8 ≠ 1 → c 48 = 1 → c 42 ≠ 0 → c 47 = 1 → c 9 ≠ 2 → c 27 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k513 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k213 hu p0
   let p2:=fun hu=>k377 a3 a1 hu p1
   let p3:=fun hu=>k114 hu p0
   let p4:=nn (fun hu=>k95 hu p2 p3)
   let p5:=fun hu=>k147 hu p4
   let p6:=fun hu=>k510 hu a0 a5
   let p7:=nn (fun hu=>k35 p5 hu p6)
   let p8:=nn (fun hu=>k459 p7 hu p3)
   let p9:=fun hu=>k154 hu p8
   let p10:=fun hu=>k257 hu p0
   let p11:=nn (fun hu=>k58 hu p9 p10)
   let p12:=fun hu=>k350 p11 hu
   let p13:=nn (fun hu=>k403 p8 hu p10)
   let p14:=fun hu=>k319 hu p13
   let p15:=fun hu=>k499 hu p14 a2 a4
   let p16:=nn (fun hu=>k69 p12 hu p15)
   let p17:=fun hu=>k229 p16 hu
   let p18:=fun hu=>k198 hu p0
   let p19:=nn (fun hu=>k92 hu p17 p18)
   let p20:=fun hu=>k272 hu p19
   let p21:=fun hu=>k131 hu a3
   let p22:=fun hu=>k287 p16 hu
   let p23:=nn (fun hu=>k79 a2 p22 hu)
   let p24:=fun hu=>k282 hu p23
   k76 p20 p21 p24
  have k515:c 22 = 2 → c 26 = 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k314 hu a1
   let p1:=fun hu=>k285 hu a0
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k199 p2 hu
   let p4:=fun hu=>k52 a1 hu
   let p5:=nn (fun hu=>k444 p0 p4 a0 hu)
   let p6:=fun hu=>k183 hu p5
   let p7:=fun hu=>k175 a0 hu
   let p8:=nn (fun hu=>k74 hu p6 p7)
   let p9:=fun hu=>k324 p8 hu
   let p10:=fun hu=>k172 hu a0
   let p11:=fun hu=>k508 hu p9 p5 p10 p4 a2 a4
   let p12:=nn (fun hu=>k47 p11 a3 hu)
   let p13:=fun hu=>k244 p12 hu
   let p14:=nn (fun hu=>k87 p3 hu p13)
   let p15:=nn (fun hu=>k514 hu p14 p9 p5 p10 a2 a4)
   let p16:=fun hu=>k209 hu p15
   let p17:=fun hu=>k127 hu p12
   let p18:=nn (fun hu=>k13 hu p16 p17)
   let p19:=fun hu=>k289 p18 hu
   let p20:=fun hu=>k366 hu
   let p21:=fun hu=>k361 hu
   let p22:=fun hu=>k203 hu p5
   let p23:=nn (fun hu=>k40 p21 p22 hu)
   let p24:=fun hu=>k108 hu p23
   let p25:=nn (fun hu=>k7 hu p20 p24)
   let p26:=fun hu=>k237 p25 hu
   let p27:=fun hu=>k375 hu p17 p26 a4
   let p28:=nn (fun hu=>k46 p19 p27 hu)
   let p29:=fun hu=>k301 p15 hu
   let p30:=nn (fun hu=>k373 p28 p26 p29 hu)
   let p31:=nn (fun hu=>k511 p30 hu p5)
   let p32:=fun hu=>k196 p31 hu
   let p33:=fun hu=>k497 p29 a0 a4 hu
   let p34:=nn (fun hu=>k100 p32 hu p33)
   let p35:=fun hu=>k256 hu p34
   let p36:=fun hu=>k228 hu p31
   let p37:=fun hu=>k505 p30 hu p26
   let p38:=fun hu=>k226 hu p23
   let p39:=nn (fun hu=>k4 hu p37 p38)
   let p40:=fun hu=>k109 p39 hu
   let p41:=fun hu=>k131 hu p5
   let p42:=nn (fun hu=>k76 p40 p41 hu)
   let p43:=fun hu=>k282 p42 hu
   let p44:=nn (fun hu=>k79 p9 hu p43)
   let p45:=fun hu=>k287 hu p44
   let p46:=nn (fun hu=>k69 p36 p45 hu)
   let p47:=fun hu=>k352 hu p46
   let p48:=nn (fun hu=>k58 hu p35 p47)
   let p49:=fun hu=>k153 p48 hu
   let p50:=nn (fun hu=>k499 p46 hu p9 p10)
   let p51:=fun hu=>k319 p50 hu
   let p52:=fun hu=>k403 hu p51 p47
   let p53:=fun hu=>k107 p28 hu
   let p54:=nn (fun hu=>k54 hu p29 p53)
   let p55:=fun hu=>k136 p54 hu
   let p56:=fun hu=>k113 hu p34
   let p57:=nn (fun hu=>k95 p55 p56 hu)
   let p58:=fun hu=>k345 hu p57
   k65 p49 p52 p58
  have k516:c 28 = 2 → c 11 ≠ 1 → c 23 ≠ 0 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k107 hu a0
   let p1:=nn (fun hu=>k46 a2 hu p0)
   let p2:=fun hu=>k141 hu a0
   let p3:=nn (fun hu=>k21 hu a1 p2)
   let p4:=fun hu=>k238 p3 hu
   k375 p1 a3 p4 a4
  have k517:c 37 = 2 → c 42 ≠ 0 → c 9 ≠ 2 → c 36 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k352 hu a0
   let p1:=nn (fun hu=>k58 hu a4 p0)
   let p2:=fun hu=>k153 p1 hu
   let p3:=nn (fun hu=>k499 a0 hu a1 a2)
   let p4:=fun hu=>k319 p3 hu
   let p5:=fun hu=>k403 hu p4 p0
   k65 p2 p5 a3
  have k518:c 14 ≠ 2 → c 52 ≠ 0 → c 9 = 1 → c 22 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k151 a2 hu
   let p1:=nn (fun hu=>k443 hu a0 p0)
   let p2:=fun hu=>k310 p1 hu
   let p3:=nn (fun hu=>k467 a2 a4 a5 a0 hu a3 a6 p2)
   let p4:=nn (fun hu=>k98 a1 hu p2)
   k332 p3 p4
  have k519:c 5 ≠ 1 → c 5 ≠ 0 → c 36 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k8 a1 a0 hu)
   let p1:=fun hu=>k261 p0 hu
   let p2:=nn (fun hu=>k58 hu a3 p1)
   let p3:=fun hu=>k403 hu a0 p1
   let p4:=nn (fun hu=>k65 hu p3 a2)
   k153 p2 p4
  have k520:c 14 = 2 → c 3 ≠ 1 → c 36 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k215 hu a0
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k216 hu p2
   let p4:=fun hu=>k330 hu a0
   let p5:=nn (fun hu=>k5 hu a1 p4)
   let p6:=fun hu=>k318 p5 hu
   k519 p3 p6 a2 a3
  have k521:c 42 ≠ 0 → c 9 ≠ 2 → c 36 ≠ 2 → c 30 ≠ 1 → c 41 ≠ 0 → c 37 ≠ 0 → c 22 ≠ 2 → c 31 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k517 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k69 a5 hu p0)
   let p2:=fun hu=>k287 p1 hu
   let p3:=nn (fun hu=>k79 a0 p2 hu)
   let p4:=fun hu=>k282 hu p3
   let p5:=nn (fun hu=>k76 a4 hu p4)
   let p6:=fun hu=>k131 p5 hu
   let p7:=fun hu=>k394 hu a7 p6
   let p8:=fun hu=>k326 hu p3
   let p9:=nn (fun hu=>k74 p7 hu p8)
   let p10:=fun hu=>k174 hu p9
   let p11:=nn (fun hu=>k44 hu p10 a6)
   let p12:=fun hu=>k348 hu p1
   let p13:=fun hu=>k520 hu p12 a2 a3
   let p14:=nn (fun hu=>k370 p9 a0 hu a6)
   let p15:=nn (fun hu=>k518 p13 hu p14 a6 a8 a9 a10)
   k102 p11 p15
  have k522:c 9 ≠ 2 → c 36 ≠ 2 → c 13 ≠ 1 → c 30 ≠ 1 → c 41 ≠ 0 → c 37 ≠ 0 → c 22 ≠ 2 → c 31 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k521 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a2)
   let p1:=fun hu=>k338 hu p0
   let p2:=nn (fun hu=>k18 p1 hu a0)
   let p3:=fun hu=>k171 p2 hu
   let p4:=nn (fun hu=>k44 hu p3 a6)
   let p5:=fun hu=>k80 p0 hu
   let p6:=fun hu=>k440 hu a0 p5 a5
   let p7:=fun hu=>k520 hu p6 a1 a3
   let p8:=nn (fun hu=>k518 p7 hu p2 a6 a8 a9 a2)
   k102 p4 p8
  have k523:c 36 ≠ 2 → c 30 ≠ 1 → c 13 ≠ 1 → c 24 ≠ 1 → c 41 ≠ 0 → c 37 ≠ 0 → c 22 ≠ 2 → c 31 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k522 hu a0 a2 a1 a4 a5 a6 a7 a8 a3)
   let p1:=fun hu=>k455 hu p0
   let p2:=nn (fun hu=>k519 p1 hu a0 a1)
   let p3:=fun hu=>k318 hu p2
   let p4:=fun hu=>k249 hu p0
   let p5:=nn (fun hu=>k5 p3 hu p4)
   let p6:=fun hu=>k348 p5 hu
   let p7:=fun hu=>k259 p2 hu
   let p8:=nn (fun hu=>k58 p7 a1 hu)
   let p9:=fun hu=>k352 p8 hu
   k69 a5 p6 p9
  have k524:c 50 = 0 → c 53 ≠ 2 → c 23 ≠ 0 → c 7 ≠ 2 → c 28 ≠ 1 → c 22 ≠ 2 → c 31 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k196 a0 hu
   let p1:=nn (fun hu=>k100 p0 hu a1)
   let p2:=fun hu=>k212 hu p1
   let p3:=fun hu=>k516 hu p2 a2 a3 a9
   let p4:=nn (fun hu=>k54 hu a4 p3)
   let p5:=fun hu=>k136 p4 hu
   let p6:=fun hu=>k113 hu p1
   let p7:=fun hu=>k256 hu p1
   let p8:=fun hu=>k272 hu a0
   let p9:=fun hu=>k228 hu a0
   let p10:=nn (fun hu=>k523 hu p7 a9 a8 p8 p9 a5 a6 a7)
   let p11:=fun hu=>k345 p10 hu
   k95 p5 p6 p11
  have k525:c 53 = 1 → c 37 ≠ 0 → c 36 ≠ 2 → c 30 ≠ 1 → c 50 ≠ 0 → c 53 ≠ 2 → c 22 ≠ 2 → c 31 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k512 a0 a4 a5 hu
   let p1:=fun hu=>k394 hu a7 p0
   let p2:=nn (fun hu=>k523 a2 a3 a10 a9 hu a1 a6 a7 a8)
   let p3:=fun hu=>k130 p2 hu
   let p4:=nn (fun hu=>k86 p3 p0 hu)
   let p5:=fun hu=>k184 hu p4
   let p6:=nn (fun hu=>k74 p1 hu p5)
   let p7:=fun hu=>k174 hu p6
   let p8:=nn (fun hu=>k44 hu p7 a6)
   let p9:=fun hu=>k197 hu a0
   let p10:=nn (fun hu=>k92 a4 p9 hu)
   let p11:=fun hu=>k230 hu p10
   let p12:=nn (fun hu=>k69 a1 hu p11)
   let p13:=fun hu=>k348 hu p12
   let p14:=fun hu=>k520 hu p13 a2 a3
   let p15:=fun hu=>k280 p2 hu
   let p16:=nn (fun hu=>k370 p6 p15 hu a6)
   let p17:=nn (fun hu=>k518 p14 hu p16 a6 a8 a9 a10)
   k102 p8 p17
  have k526:c 9 = 1 → c 14 ≠ 2 → c 22 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k171 a0 hu
   let p1:=nn (fun hu=>k44 hu p0 a2)
   let p2:=nn (fun hu=>k518 a1 hu a0 a2 a3 a4 a5)
   k102 p1 p2
  have k527:c 37 ≠ 0 → c 36 ≠ 2 → c 30 ≠ 1 → c 53 ≠ 2 → c 8 = 1 → c 26 = 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k515 hu a5 a6 a7 a8
   let p1:=fun hu=>k52 a5 hu
   let p2:=fun hu=>k314 hu a5
   let p3:=fun hu=>k369 hu p1 p2
   let p4:=nn (fun hu=>k523 a1 a2 a8 a7 hu a0 p0 p3 p1)
   let p5:=fun hu=>k77 p4 hu
   let p6:=fun hu=>k272 p4 hu
   let p7:=fun hu=>k525 hu a0 a1 a2 p6 a3 p0 p3 p1 a7 a8
   let p8:=nn (fun hu=>k100 hu p7 a3)
   let p9:=fun hu=>k255 hu p8
   let p10:=nn (fun hu=>k58 p9 a2 hu)
   let p11:=fun hu=>k352 p10 hu
   let p12:=nn (fun hu=>k69 a0 hu p11)
   let p13:=fun hu=>k348 hu p12
   let p14:=fun hu=>k520 hu p13 a1 a2
   let p15:=fun hu=>k526 hu p14 p0 p1 a7 a8
   let p16:=fun hu=>k461 p5 p1 p15 p0 hu
   let p17:=fun hu=>k209 hu a4
   let p18:=fun hu=>k304 a4 hu
   let p19:=fun hu=>k17 a4 hu
   let p20:=nn (fun hu=>k438 a6 hu p18 p19)
   let p21:=fun hu=>k292 hu p20
   let p22:=nn (fun hu=>k47 p21 a7 hu)
   let p23:=fun hu=>k127 hu p22
   let p24:=nn (fun hu=>k13 hu p17 p23)
   let p25:=fun hu=>k222 p24 hu
   let p26:=fun hu=>k109 hu p4
   let p27:=nn (fun hu=>k4 p26 hu p16)
   let p28:=fun hu=>k164 p27 hu
   let p29:=fun hu=>k301 a4 hu
   let p30:=nn (fun hu=>k383 a8 p16 p17 p25 p28 p29 hu)
   let p31:=fun hu=>k380 hu p23 p16 a8 p28
   k505 p30 p27 p31
  have k528:c 47 = 1 → c 11 ≠ 0 → c 9 ≠ 1 → c 50 ≠ 0 → c 8 = 1 → c 26 = 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k304 a4 hu
   let p1:=fun hu=>k511 hu a3 a0
   let p2:=nn (fun hu=>k21 a1 hu p1)
   let p3:=fun hu=>k206 p2 hu
   let p4:=fun hu=>k17 a4 hu
   let p5:=fun hu=>k361 hu
   let p6:=fun hu=>k203 hu a0
   let p7:=nn (fun hu=>k40 p5 p6 hu)
   let p8:=fun hu=>k226 hu p7
   let p9:=fun hu=>k301 a4 hu
   k496 p0 p3 a6 a7 p4 p8 p9 a8 p1
  have k529:c 47 ≠ 1 → c 9 ≠ 1 → c 42 ≠ 0 → c 50 ≠ 0 → c 8 = 1 → c 26 = 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k52 a5 hu
   let p1:=fun hu=>k314 hu a5
   let p2:=fun hu=>k369 hu p0 p1
   let p3:=fun hu=>k394 hu p2 a0
   let p4:=fun hu=>k444 p1 p0 hu a0
   let p5:=fun hu=>k370 hu a2 a1 p4
   let p6:=nn (fun hu=>k74 p3 p5 hu)
   let p7:=fun hu=>k326 p6 hu
   let p8:=nn (fun hu=>k79 a2 hu p7)
   let p9:=fun hu=>k281 hu p8
   let p10:=fun hu=>k461 p9 p0 a1 p4 hu
   let p11:=fun hu=>k209 hu a4
   let p12:=fun hu=>k304 a4 hu
   let p13:=fun hu=>k17 a4 hu
   let p14:=nn (fun hu=>k438 a6 hu p12 p13)
   let p15:=fun hu=>k292 hu p14
   let p16:=nn (fun hu=>k47 p15 a7 hu)
   let p17:=fun hu=>k127 hu p16
   let p18:=nn (fun hu=>k13 hu p11 p17)
   let p19:=fun hu=>k222 p18 hu
   let p20:=fun hu=>k184 p6 hu
   let p21:=nn (fun hu=>k86 hu a0 p20)
   let p22:=fun hu=>k130 hu p21
   let p23:=nn (fun hu=>k76 p22 p9 hu)
   let p24:=fun hu=>k274 p23 hu
   let p25:=nn (fun hu=>k92 a3 hu p24)
   let p26:=fun hu=>k298 hu p25
   let p27:=fun hu=>k301 a4 hu
   let p28:=nn (fun hu=>k383 a8 p10 p11 p19 p26 p27 hu)
   let p29:=fun hu=>k380 hu p17 p10 a8 p26
   let p30:=fun hu=>k505 p28 hu p29
   let p31:=nn (fun hu=>k4 hu p30 p10)
   let p32:=fun hu=>k163 p31 hu
   let p33:=fun hu=>k207 p28 hu
   k41 p32 p26 p33
  have k530:c 9 ≠ 1 → c 42 ≠ 0 → c 53 ≠ 2 → c 8 = 1 → c 26 = 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k209 hu a3
   let p1:=fun hu=>k304 a3 hu
   let p2:=fun hu=>k17 a3 hu
   let p3:=nn (fun hu=>k438 a5 hu p1 p2)
   let p4:=fun hu=>k292 hu p3
   let p5:=nn (fun hu=>k47 p4 a6 hu)
   let p6:=fun hu=>k127 hu p5
   let p7:=nn (fun hu=>k13 hu p0 p6)
   let p8:=fun hu=>k289 p7 hu
   let p9:=fun hu=>k301 a3 hu
   let p10:=fun hu=>k515 hu a4 a5 a6 a7
   let p11:=fun hu=>k52 a4 hu
   let p12:=fun hu=>k314 hu a4
   let p13:=fun hu=>k369 hu p11 p12
   let p14:=fun hu=>k524 hu a2 p8 p6 p9 p10 p13 p11 a6 a7
   let p15:=nn (fun hu=>k529 hu a0 a1 p14 a3 a4 a5 a6 a7)
   let p16:=nn (fun hu=>k528 p15 hu a0 p14 a3 a4 a5 a6 a7)
   let p17:=fun hu=>k512 hu p14 a2 p15
   let p18:=nn (fun hu=>k100 hu p17 a2)
   k211 p16 p18
  have k531:c 36 ≠ 2 → c 30 ≠ 1 → c 53 ≠ 2 → c 8 = 1 → c 26 = 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k527 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k286 p0 hu
   let p2:=nn (fun hu=>k530 hu p1 a2 a3 a4 a5 a6 a7)
   let p3:=fun hu=>k248 hu p2
   let p4:=fun hu=>k520 hu p3 a0 a1
   let p5:=fun hu=>k515 hu a4 a5 a6 a7
   let p6:=fun hu=>k52 a4 hu
   k526 p2 p4 p5 p6 a6 a7
  have k532:c 30 ≠ 1 → c 53 ≠ 2 → c 8 = 1 → c 26 = 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k301 a2 hu
   let p1:=nn (fun hu=>k531 hu a0 a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k155 hu p1
   let p3:=nn (fun hu=>k58 hu a0 p2)
   let p4:=fun hu=>k255 p3 hu
   let p5:=nn (fun hu=>k100 p4 hu a1)
   let p6:=fun hu=>k212 hu p5
   let p7:=fun hu=>k209 hu a2
   let p8:=fun hu=>k304 a2 hu
   let p9:=fun hu=>k17 a2 hu
   let p10:=nn (fun hu=>k438 a4 hu p8 p9)
   let p11:=fun hu=>k292 hu p10
   let p12:=nn (fun hu=>k47 p11 a5 hu)
   let p13:=fun hu=>k127 hu p12
   let p14:=nn (fun hu=>k13 hu p7 p13)
   let p15:=fun hu=>k289 p14 hu
   let p16:=fun hu=>k516 hu p6 p15 p13 a6
   let p17:=nn (fun hu=>k54 hu p0 p16)
   let p18:=fun hu=>k113 hu p5
   let p19:=fun hu=>k345 p1 hu
   let p20:=nn (fun hu=>k95 hu p18 p19)
   k136 p17 p20
  have k533:c 9 = 1 → c 11 = 2 → c 37 ≠ 1 → c 50 ≠ 0 → c 7 ≠ 2 → c 22 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k526 a0 hu a5 a6 a7 a8)
   let p1:=fun hu=>k233 p0 hu
   let p2:=nn (fun hu=>k418 a0 hu a2 p1)
   let p3:=fun hu=>k286 hu p2
   let p4:=nn (fun hu=>k69 p3 a2 hu)
   let p5:=fun hu=>k230 p4 hu
   let p6:=nn (fun hu=>k92 a3 hu p5)
   let p7:=fun hu=>k298 hu p6
   let p8:=fun hu=>k207 a1 hu
   let p9:=nn (fun hu=>k41 hu p7 p8)
   let p10:=fun hu=>k163 hu p9
   let p11:=nn (fun hu=>k465 p6 p1 a0 hu)
   let p12:=fun hu=>k111 hu p11
   let p13:=fun hu=>k380 hu a4 p12 a8 p7
   let p14:=fun hu=>k505 a1 hu p13
   k4 p10 p14 p12
  have k534:c 11 = 2 → c 53 ≠ 2 → c 8 = 1 → c 26 = 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k532 hu a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k256 p0 hu
   let p2:=nn (fun hu=>k100 hu p1 a1)
   let p3:=fun hu=>k196 hu p2
   let p4:=fun hu=>k511 a0 p3 hu
   let p5:=fun hu=>k351 p0 hu
   let p6:=fun hu=>k304 a2 hu
   let p7:=fun hu=>k17 a2 hu
   let p8:=nn (fun hu=>k438 a4 hu p6 p7)
   let p9:=fun hu=>k292 hu p8
   let p10:=nn (fun hu=>k47 p9 a5 hu)
   let p11:=fun hu=>k127 hu p10
   let p12:=fun hu=>k515 hu a3 a4 a5 a6
   let p13:=fun hu=>k52 a3 hu
   let p14:=fun hu=>k533 hu a0 p5 p3 p11 p12 p13 a5 a6
   let p15:=nn (fun hu=>k529 p4 p14 hu p3 a2 a3 a4 a5 a6)
   let p16:=fun hu=>k286 hu p15
   let p17:=nn (fun hu=>k69 p16 p5 hu)
   let p18:=fun hu=>k230 p17 hu
   let p19:=nn (fun hu=>k92 p3 hu p18)
   let p20:=fun hu=>k298 hu p19
   let p21:=fun hu=>k207 a0 hu
   let p22:=nn (fun hu=>k41 hu p20 p21)
   let p23:=fun hu=>k163 hu p22
   let p24:=fun hu=>k273 hu p19
   let p25:=fun hu=>k461 p24 p13 p14 p12 hu
   let p26:=fun hu=>k380 hu p11 p25 a6 p20
   let p27:=fun hu=>k505 a0 hu p26
   k4 p23 p27 p25
  have k535:c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 2 → c 8 = 1 → c 26 = 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k532 hu a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k256 p0 hu
   let p2:=nn (fun hu=>k100 hu p1 a2)
   let p3:=fun hu=>k196 hu p2
   let p4:=fun hu=>k52 a4 hu
   let p5:=fun hu=>k515 hu a4 a5 a6 a7
   let p6:=nn (fun hu=>k461 hu p4 a0 p5 a1)
   let p7:=fun hu=>k273 p6 hu
   let p8:=nn (fun hu=>k530 a0 hu a2 a3 a4 a5 a6 a7)
   let p9:=fun hu=>k286 hu p8
   let p10:=fun hu=>k351 p0 hu
   let p11:=nn (fun hu=>k69 p9 p10 hu)
   let p12:=fun hu=>k230 p11 hu
   k92 p3 p7 p12
  have k536:c 2 = 2 → c 53 ≠ 2 → c 8 = 1 → c 26 = 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k535 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=nn (fun hu=>k532 hu a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k351 p1 hu
   let p3:=fun hu=>k515 hu a3 a4 a5 a6
   let p4:=fun hu=>k52 a3 hu
   let p5:=nn (fun hu=>k526 p0 hu p3 p4 a5 a6)
   let p6:=fun hu=>k233 p5 hu
   let p7:=nn (fun hu=>k418 p0 hu p2 p6)
   let p8:=fun hu=>k286 hu p7
   let p9:=fun hu=>k256 p1 hu
   let p10:=nn (fun hu=>k100 hu p9 a1)
   let p11:=fun hu=>k196 hu p10
   let p12:=fun hu=>k111 a0 hu
   let p13:=fun hu=>k465 hu p6 p0 p12
   let p14:=nn (fun hu=>k92 p11 p13 hu)
   let p15:=fun hu=>k230 hu p14
   k69 p8 p2 p15
  have k537:c 53 ≠ 2 → c 8 = 1 → c 26 = 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k532 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k256 p0 hu
   let p2:=nn (fun hu=>k100 hu p1 a0)
   let p3:=fun hu=>k211 hu p2
   let p4:=fun hu=>k304 a1 hu
   let p5:=fun hu=>k17 a1 hu
   let p6:=fun hu=>k536 hu a0 a1 a2 a3 a4 a5
   let p7:=fun hu=>k301 a1 hu
   let p8:=fun hu=>k534 hu a0 a1 a2 a3 a4 a5
   let p9:=nn (fun hu=>k496 p4 hu a3 a4 p5 p6 p7 a5 p8)
   let p10:=fun hu=>k206 hu p9
   k21 p3 p10 p8
  have k538:c 8 = 1 → c 21 ≠ 1 → c 2 ≠ 2 → c 11 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k304 a0 hu
   let p1:=fun hu=>k17 a0 hu
   let p2:=fun hu=>k301 a0 hu
   k496 p0 a1 a4 a5 p1 a2 p2 a6 a3
  have k539:c 8 = 2 → c 28 ≠ 1 → c 8 ≠ 1 → c 21 ≠ 1 → c 2 ≠ 2 → c 11 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k302 a0 hu
   let p1:=fun hu=>k210 hu a0
   let p2:=fun hu=>k380 hu p1 a4 a6 a3
   k502 a1 a5 p0 a2 p2 a6
  have k540:c 36 = 1 → c 53 = 2 → c 22 ≠ 2 → c 31 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k154 hu a0
   let p1:=fun hu=>k257 hu a1
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k350 p2 hu
   let p4:=nn (fun hu=>k403 a0 hu p1)
   let p5:=fun hu=>k319 hu p4
   let p6:=fun hu=>k68 a0 hu
   let p7:=nn (fun hu=>k523 p6 p0 a6 a5 hu p3 a2 a3 a4)
   let p8:=fun hu=>k280 p7 hu
   let p9:=fun hu=>k455 p4 hu
   let p10:=fun hu=>k499 hu p5 p8 p9
   let p11:=nn (fun hu=>k69 p3 hu p10)
   let p12:=fun hu=>k272 p7 hu
   let p13:=fun hu=>k198 hu a1
   let p14:=nn (fun hu=>k92 p12 hu p13)
   k229 p11 p14
  have k541:c 8 ≠ 1 → c 29 ≠ 0 → c 18 ≠ 1 → c 53 = 2 → c 27 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k213 hu a3
   let p1:=fun hu=>k374 hu a4 a2
   let p2:=nn (fun hu=>k16 p1 a0 hu)
   let p3:=fun hu=>k302 p2 hu
   let p4:=nn (fun hu=>k502 hu p0 p3 a0 a1 a5)
   let p5:=fun hu=>k510 hu a0 a4
   let p6:=nn (fun hu=>k35 hu a2 p5)
   let p7:=fun hu=>k147 p6 hu
   let p8:=fun hu=>k114 hu a3
   let p9:=nn (fun hu=>k95 p7 hu p8)
   k137 p4 p9
  have k542:c 11 ≠ 1 → c 18 ≠ 1 → c 53 = 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k213 hu a2
   let p1:=nn (fun hu=>k21 hu a0 p0)
   let p2:=fun hu=>k238 p1 hu
   let p3:=nn (fun hu=>k541 hu p2 a1 a2 a3 a5)
   let p4:=fun hu=>k209 hu p3
   let p5:=fun hu=>k17 p3 hu
   let p6:=nn (fun hu=>k438 a3 hu a1 p5)
   let p7:=fun hu=>k292 hu p6
   let p8:=nn (fun hu=>k47 p7 a4 hu)
   let p9:=fun hu=>k127 hu p8
   let p10:=nn (fun hu=>k13 hu p4 p9)
   let p11:=fun hu=>k139 p1 hu
   let p12:=fun hu=>k301 p3 hu
   let p13:=nn (fun hu=>k54 p11 p12 hu)
   let p14:=nn (fun hu=>k516 p13 a0 hu p9 a5)
   k289 p10 p14
  have k543:c 26 = 2 → c 27 ≠ 2 → c 24 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k47 hu a2 p0)
   let p2:=fun hu=>k292 p1 hu
   let p3:=fun hu=>k354 hu
   let p4:=fun hu=>k194 hu a0
   let p5:=nn (fun hu=>k30 p3 hu p4)
   let p6:=fun hu=>k235 p5 hu
   k53 p2 p6 a1
  have k544:c 28 ≠ 1 → c 11 ≠ 2 → c 8 = 2 → c 53 ≠ 2 → c 9 = 1 → c 31 ≠ 2 → c 8 ≠ 1 → c 22 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k248 hu a4
   let p1:=nn (fun hu=>k526 a4 hu a7 a8 a9 a10)
   let p2:=fun hu=>k330 hu p1
   let p3:=nn (fun hu=>k5 hu p0 p2)
   let p4:=fun hu=>k347 p3 hu
   let p5:=fun hu=>k302 a2 hu
   let p6:=nn (fun hu=>k54 hu a0 p5)
   let p7:=fun hu=>k139 hu p6
   let p8:=nn (fun hu=>k21 p7 hu a1)
   let p9:=fun hu=>k212 p8 hu
   let p10:=nn (fun hu=>k100 hu p9 a3)
   let p11:=fun hu=>k255 hu p10
   let p12:=fun hu=>k318 p3 hu
   let p13:=fun hu=>k355 hu
   let p14:=fun hu=>k215 hu p1
   let p15:=nn (fun hu=>k24 p13 hu p14)
   let p16:=fun hu=>k216 hu p15
   let p17:=nn (fun hu=>k8 p12 p16 hu)
   let p18:=fun hu=>k261 p17 hu
   let p19:=nn (fun hu=>k58 p11 hu p18)
   let p20:=fun hu=>k351 p19 hu
   let p21:=fun hu=>k105 hu p6
   let p22:=fun hu=>k210 hu a2
   let p23:=fun hu=>k524 hu a3 p21 p22 a0 a7 a5 a8 a9 a10
   let p24:=fun hu=>k233 p1 hu
   let p25:=nn (fun hu=>k502 a0 a1 p5 a6 hu a10)
   let p26:=fun hu=>k206 p8 hu
   let p27:=nn (fun hu=>k380 p25 p22 hu a10 p26)
   let p28:=fun hu=>k111 p27 hu
   let p29:=fun hu=>k465 hu p24 a4 p28
   let p30:=nn (fun hu=>k92 p23 p29 hu)
   let p31:=fun hu=>k230 hu p30
   k69 p4 p20 p31
  have k545:c 11 ≠ 2 → c 51 ≠ 0 → c 8 = 2 → c 53 ≠ 2 → c 9 = 1 → c 31 ≠ 2 → c 8 ≠ 1 → c 22 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k355 hu
   let p1:=nn (fun hu=>k526 a4 hu a7 a8 a9 a10)
   let p2:=fun hu=>k215 hu p1
   let p3:=nn (fun hu=>k24 p0 hu p2)
   let p4:=fun hu=>k216 hu p3
   let p5:=fun hu=>k248 hu a4
   let p6:=fun hu=>k330 hu p1
   let p7:=nn (fun hu=>k5 hu p5 p6)
   let p8:=fun hu=>k318 p7 hu
   let p9:=nn (fun hu=>k544 hu a0 a2 a3 a4 a5 a6 a7 a8 a9 a10)
   let p10:=fun hu=>k137 p9 hu
   let p11:=nn (fun hu=>k95 a1 p10 hu)
   let p12:=fun hu=>k345 hu p11
   let p13:=nn (fun hu=>k519 p4 p8 p12 hu)
   let p14:=fun hu=>k140 hu p9
   let p15:=nn (fun hu=>k21 hu p14 a0)
   let p16:=fun hu=>k211 p15 hu
   let p17:=nn (fun hu=>k100 p16 hu a3)
   k256 p13 p17
  have k546:c 30 = 1 → c 11 = 2 → c 7 ≠ 2 → c 53 ≠ 2 → c 9 = 1 → c 22 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k351 a0 hu
   let p1:=nn (fun hu=>k533 a4 a1 p0 hu a2 a5 a6 a7 a8)
   let p2:=fun hu=>k256 a0 hu
   let p3:=nn (fun hu=>k100 hu p2 a3)
   k196 p1 p3
  have k547:c 18 ≠ 1 → c 9 = 1 → c 24 = 0 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k292 a2 hu
   let p1:=nn (fun hu=>k438 a3 p0 a0 hu)
   let p2:=fun hu=>k305 p1 hu
   let p3:=nn (fun hu=>k35 hu a0 p2)
   let p4:=fun hu=>k147 p3 hu
   let p5:=fun hu=>k151 a1 hu
   let p6:=fun hu=>k218 a2 hu
   let p7:=fun hu=>k543 hu a3 a4
   let p8:=nn (fun hu=>k50 p6 hu p7)
   let p9:=fun hu=>k515 hu p8 a3 a4 a5
   let p10:=nn (fun hu=>k526 a1 hu p9 p7 a4 a5)
   let p11:=fun hu=>k233 p10 hu
   let p12:=nn (fun hu=>k89 hu p5 p11)
   let p13:=fun hu=>k242 a2 hu
   let p14:=nn (fun hu=>k487 p12 p13 a5 hu)
   let p15:=fun hu=>k424 p14 hu
   let p16:=fun hu=>k314 hu p8
   let p17:=fun hu=>k369 hu p7 p16
   let p18:=fun hu=>k17 hu p1
   let p19:=nn (fun hu=>k545 hu p4 p1 p15 a1 p17 p18 p9 p7 a4 a5)
   let p20:=fun hu=>k210 hu p1
   let p21:=fun hu=>k546 hu p19 p20 p15 a1 p9 p7 a4 a5
   let p22:=fun hu=>k248 hu a1
   let p23:=fun hu=>k330 hu p10
   let p24:=nn (fun hu=>k5 hu p22 p23)
   let p25:=fun hu=>k318 p24 hu
   let p26:=fun hu=>k355 hu
   let p27:=fun hu=>k215 hu p10
   let p28:=nn (fun hu=>k24 p26 hu p27)
   let p29:=fun hu=>k216 hu p28
   let p30:=nn (fun hu=>k8 p25 p29 hu)
   let p31:=fun hu=>k261 p30 hu
   let p32:=nn (fun hu=>k58 hu p21 p31)
   let p33:=fun hu=>k255 p32 hu
   let p34:=nn (fun hu=>k100 p33 hu p15)
   let p35:=fun hu=>k113 hu p34
   let p36:=nn (fun hu=>k519 p29 p25 hu p21)
   let p37:=fun hu=>k345 p36 hu
   k95 p4 p35 p37
  have k548:c 30 ≠ 1 → c 18 ≠ 2 → c 53 ≠ 2 → c 14 = 2 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k520 a3 a4 hu a0)
   let p1:=fun hu=>k68 hu p0
   let p2:=fun hu=>k345 p0 hu
   let p3:=fun hu=>k459 hu p1 p2
   let p4:=nn (fun hu=>k35 hu p3 a1)
   let p5:=fun hu=>k147 p4 hu
   let p6:=nn (fun hu=>k95 p5 hu p2)
   let p7:=fun hu=>k155 hu p0
   let p8:=nn (fun hu=>k58 hu a0 p7)
   let p9:=fun hu=>k255 p8 hu
   let p10:=nn (fun hu=>k100 p9 hu a2)
   k113 p6 p10
  have k549:c 11 = 2 → c 30 = 1 → c 8 ≠ 1 → c 53 ≠ 2 → c 9 = 1 → c 22 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k256 a1 hu
   let p1:=nn (fun hu=>k100 hu p0 a3)
   let p2:=fun hu=>k196 hu p1
   let p3:=fun hu=>k351 a1 hu
   let p4:=nn (fun hu=>k526 a4 hu a5 a6 a7 a8)
   let p5:=fun hu=>k233 p4 hu
   let p6:=nn (fun hu=>k418 a4 hu p3 p5)
   let p7:=fun hu=>k286 hu p6
   let p8:=nn (fun hu=>k69 p7 p3 hu)
   let p9:=fun hu=>k230 p8 hu
   let p10:=nn (fun hu=>k92 p2 hu p9)
   let p11:=fun hu=>k298 hu p10
   let p12:=fun hu=>k207 a0 hu
   let p13:=nn (fun hu=>k41 hu p11 p12)
   let p14:=fun hu=>k163 hu p13
   let p15:=nn (fun hu=>k546 a1 a0 hu a3 a4 a5 a6 a7 a8)
   let p16:=fun hu=>k210 p15 hu
   let p17:=nn (fun hu=>k16 hu a2 p16)
   let p18:=fun hu=>k300 p17 hu
   let p19:=fun hu=>k141 a0 hu
   let p20:=nn (fun hu=>k54 p18 hu p19)
   let p21:=fun hu=>k15 hu p15
   let p22:=nn (fun hu=>k423 p20 p16 hu p21)
   let p23:=fun hu=>k158 p22 hu
   let p24:=fun hu=>k505 a0 hu p23
   let p25:=nn (fun hu=>k465 p10 p5 a4 hu)
   let p26:=fun hu=>k111 hu p25
   k4 p14 p24 p26
  have k550:c 8 ≠ 1 → c 53 ≠ 2 → c 9 = 1 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k510 hu a0 a4
   let p1:=fun hu=>k543 hu a4 a5
   let p2:=nn (fun hu=>k526 a2 hu a3 p1 a5 a6)
   let p3:=fun hu=>k248 hu a2
   let p4:=nn (fun hu=>k548 hu p0 a1 p2 p3)
   let p5:=fun hu=>k256 p4 hu
   let p6:=nn (fun hu=>k100 hu p5 a1)
   let p7:=fun hu=>k211 hu p6
   let p8:=fun hu=>k549 hu p4 a0 a1 a2 a3 p1 a5 a6
   let p9:=nn (fun hu=>k21 p7 hu p8)
   let p10:=fun hu=>k140 p9 hu
   let p11:=fun hu=>k206 p9 hu
   let p12:=fun hu=>k196 hu p6
   let p13:=fun hu=>k351 p4 hu
   let p14:=fun hu=>k233 p2 hu
   let p15:=nn (fun hu=>k418 a2 hu p13 p14)
   let p16:=fun hu=>k286 hu p15
   let p17:=nn (fun hu=>k69 p16 p13 hu)
   let p18:=fun hu=>k230 p17 hu
   let p19:=nn (fun hu=>k92 p12 hu p18)
   let p20:=nn (fun hu=>k465 p19 p14 a2 hu)
   let p21:=fun hu=>k111 hu p20
   let p22:=fun hu=>k539 hu p10 a0 p11 p21 p8 a6
   let p23:=nn (fun hu=>k16 hu a0 p22)
   let p24:=fun hu=>k300 p23 hu
   let p25:=nn (fun hu=>k54 p24 p10 hu)
   let p26:=nn (fun hu=>k374 p23 a4 hu)
   let p27:=fun hu=>k154 p4 hu
   let p28:=nn (fun hu=>k459 p26 p27 hu)
   k138 p25 p28
  have k551:c 30 = 1 → c 11 ≠ 2 → c 8 = 1 → c 53 ≠ 2 → c 37 ≠ 0 → c 49 ≠ 2 → c 9 = 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k209 hu a2
   let p1:=fun hu=>k304 a2 hu
   let p2:=fun hu=>k547 p1 a6 hu a7 a8 a9
   let p3:=nn (fun hu=>k47 p2 a8 hu)
   let p4:=fun hu=>k127 hu p3
   let p5:=nn (fun hu=>k13 hu p0 p4)
   let p6:=fun hu=>k222 p5 hu
   let p7:=fun hu=>k256 a0 hu
   let p8:=nn (fun hu=>k100 hu p7 a3)
   let p9:=fun hu=>k211 hu p8
   let p10:=nn (fun hu=>k21 p9 hu a1)
   let p11:=fun hu=>k206 p10 hu
   let p12:=fun hu=>k301 a2 hu
   let p13:=nn (fun hu=>k383 a9 hu p0 p6 p11 p12 a1)
   let p14:=fun hu=>k196 hu p8
   let p15:=fun hu=>k351 a0 hu
   let p16:=nn (fun hu=>k69 a4 p15 hu)
   let p17:=fun hu=>k230 p16 hu
   let p18:=nn (fun hu=>k92 p14 hu p17)
   let p19:=nn (fun hu=>k465 p18 a5 a6 hu)
   k111 p13 p19
  have k552:c 30 ≠ 1 → c 23 ≠ 0 → c 7 ≠ 2 → c 28 ≠ 1 → c 53 ≠ 2 → c 14 = 2 → c 3 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k520 a5 a6 hu a0)
   let p1:=fun hu=>k155 hu p0
   let p2:=nn (fun hu=>k58 hu a0 p1)
   let p3:=fun hu=>k255 p2 hu
   let p4:=nn (fun hu=>k100 p3 hu a4)
   let p5:=fun hu=>k212 hu p4
   let p6:=fun hu=>k516 hu p5 a1 a2 a7
   let p7:=nn (fun hu=>k54 hu a3 p6)
   let p8:=fun hu=>k113 hu p4
   let p9:=nn (fun hu=>k548 a0 hu a4 a5 a6)
   let p10:=fun hu=>k149 p9 hu
   let p11:=nn (fun hu=>k95 hu p8 p10)
   k136 p7 p11
  have k553:c 53 ≠ 2 → c 9 = 1 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k550 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k209 hu p0
   let p2:=fun hu=>k304 p0 hu
   let p3:=fun hu=>k547 p2 a1 hu a3 a4 a5
   let p4:=nn (fun hu=>k47 p3 a4 hu)
   let p5:=fun hu=>k127 hu p4
   let p6:=nn (fun hu=>k13 hu p1 p5)
   let p7:=fun hu=>k289 p6 hu
   let p8:=fun hu=>k301 p0 hu
   let p9:=fun hu=>k543 hu a3 a4
   let p10:=nn (fun hu=>k526 a1 hu a2 p9 a4 a5)
   let p11:=fun hu=>k248 hu a1
   let p12:=nn (fun hu=>k552 hu p7 p5 p8 a0 p10 p11 a5)
   let p13:=fun hu=>k546 p12 hu p5 a0 a1 a2 p9 a4 a5
   let p14:=fun hu=>k330 hu p10
   let p15:=nn (fun hu=>k5 hu p11 p14)
   let p16:=fun hu=>k347 p15 hu
   let p17:=fun hu=>k233 p10 hu
   k551 p12 p13 p0 a0 p16 p17 a1 a3 a4 a5
  have k554:c 9 = 1 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k355 hu
   let p1:=fun hu=>k543 hu a2 a3
   let p2:=nn (fun hu=>k526 a0 hu a1 p1 a3 a4)
   let p3:=fun hu=>k215 hu p2
   let p4:=nn (fun hu=>k24 p0 hu p3)
   let p5:=fun hu=>k216 hu p4
   let p6:=nn (fun hu=>k553 hu a0 a1 a2 a3 a4)
   let p7:=fun hu=>k257 hu p6
   let p8:=fun hu=>k403 hu p5 p7
   let p9:=fun hu=>k114 hu p6
   let p10:=fun hu=>k459 hu p8 p9
   let p11:=nn (fun hu=>k542 hu p10 p6 a2 a3 a4)
   let p12:=fun hu=>k206 p11 hu
   let p13:=fun hu=>k248 hu a0
   let p14:=fun hu=>k330 hu p2
   let p15:=nn (fun hu=>k5 hu p13 p14)
   let p16:=fun hu=>k318 p15 hu
   let p17:=fun hu=>k140 p11 hu
   let p18:=fun hu=>k468 p16 p17 hu p6
   let p19:=fun hu=>k213 hu p6
   let p20:=nn (fun hu=>k496 p10 p12 a2 a3 hu p18 p17 a4 p19)
   let p21:=fun hu=>k538 hu p12 p18 p19 a2 a3 a4
   k539 p20 p17 p21 p12 p18 p19 a4
  have k555:c 18 ≠ 1 → c 53 = 2 → c 9 ≠ 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k542 hu a0 a1 a3 a4 a5)
   let p1:=fun hu=>k206 p0 hu
   let p2:=fun hu=>k140 p0 hu
   let p3:=fun hu=>k481 a2 p2 hu a1
   let p4:=fun hu=>k213 hu a1
   let p5:=nn (fun hu=>k496 a0 p1 a3 a4 hu p3 p2 a5 p4)
   let p6:=fun hu=>k538 hu p1 p3 p4 a3 a4 a5
   k539 p5 p2 p6 p1 p3 p4 a5
  have k556:c 53 = 2 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k554 hu a1 a2 a3 a4
   let p1:=nn (fun hu=>k555 hu a0 p0 a2 a3 a4)
   let p2:=fun hu=>k114 hu a0
   let p3:=nn (fun hu=>k459 p1 hu p2)
   let p4:=fun hu=>k257 hu a0
   let p5:=nn (fun hu=>k403 p3 hu p4)
   let p6:=fun hu=>k455 p5 hu
   let p7:=nn (fun hu=>k18 hu p0 p6)
   let p8:=fun hu=>k170 p7 hu
   let p9:=fun hu=>k543 hu a2 a3
   let p10:=nn (fun hu=>k540 p3 a0 a1 hu p9 a3 a4)
   let p11:=nn (fun hu=>k369 p10 p9 hu)
   let p12:=fun hu=>k284 p11 hu
   k44 p8 p12 a1
  have k557:c 30 ≠ 2 → c 53 = 1 → c 36 = 1 → c 36 ≠ 2 → c 53 ≠ 2 → c 9 ≠ 1 → c 22 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k154 hu a2
   let p1:=nn (fun hu=>k58 hu p0 a0)
   let p2:=fun hu=>k350 p1 hu
   let p3:=nn (fun hu=>k403 a2 hu a0)
   let p4:=fun hu=>k455 p3 hu
   let p5:=nn (fun hu=>k18 hu a5 p4)
   let p6:=fun hu=>k170 p5 hu
   let p7:=nn (fun hu=>k44 p6 hu a6)
   let p8:=fun hu=>k284 hu p7
   let p9:=fun hu=>k369 hu a7 p8
   let p10:=nn (fun hu=>k523 a3 p0 a9 a8 hu p2 a6 p9 a7)
   let p11:=nn (fun hu=>k525 a1 p2 a3 p0 hu a4 a6 p9 a7 a8 a9)
   k272 p10 p11
  have k558:c 37 ≠ 0 → c 31 ≠ 2 → c 53 = 1 → c 30 ≠ 1 → c 36 ≠ 2 → c 53 ≠ 2 → c 22 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k523 a4 a3 a9 a8 hu a0 a6 a1 a7)
   let p1:=nn (fun hu=>k525 a2 a0 a4 a3 hu a5 a6 a1 a7 a8 a9)
   k272 p0 p1
  have k559:c 9 = 0 → c 53 = 1 → c 30 ≠ 1 → c 36 ≠ 2 → c 53 ≠ 2 → c 9 ≠ 1 → c 22 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k170 a0 hu
   let p1:=nn (fun hu=>k44 p0 hu a6)
   let p2:=fun hu=>k284 hu p1
   let p3:=fun hu=>k369 hu a7 p2
   let p4:=nn (fun hu=>k558 hu p3 a1 a2 a3 a4 a6 a7 a8 a9)
   let p5:=fun hu=>k228 p4 hu
   let p6:=fun hu=>k512 a1 p5 a4 hu
   let p7:=fun hu=>k394 hu p3 p6
   let p8:=fun hu=>k338 a0 hu
   let p9:=fun hu=>k370 hu p8 a5 a6
   let p10:=nn (fun hu=>k74 p7 p9 hu)
   let p11:=fun hu=>k184 p10 hu
   let p12:=nn (fun hu=>k86 hu p6 p11)
   let p13:=fun hu=>k130 hu p12
   let p14:=fun hu=>k326 p10 hu
   let p15:=nn (fun hu=>k79 p8 hu p14)
   let p16:=fun hu=>k281 hu p15
   let p17:=fun hu=>k197 hu a1
   let p18:=nn (fun hu=>k92 p5 p17 hu)
   let p19:=fun hu=>k274 hu p18
   k76 p13 p16 p19
  have k560:c 51 ≠ 2 → c 18 = 1 → c 53 ≠ 2 → c 9 ≠ 1 → c 22 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k148 a1 hu
   let p2:=nn (fun hu=>k95 hu p1 a0)
   let p3:=fun hu=>k112 p2 hu
   let p4:=nn (fun hu=>k100 p3 hu a2)
   let p5:=nn (fun hu=>k459 a1 hu a0)
   let p6:=fun hu=>k154 hu p5
   let p7:=fun hu=>k68 p5 hu
   let p8:=fun hu=>k559 hu p4 p6 p7 a2 a3 a4 a5 a6 a7
   let p9:=nn (fun hu=>k18 p8 a3 hu)
   let p10:=fun hu=>k455 hu p9
   let p11:=nn (fun hu=>k519 p10 hu p7 p6)
   let p12:=fun hu=>k318 hu p11
   let p13:=fun hu=>k249 hu p9
   let p14:=nn (fun hu=>k5 p12 hu p13)
   let p15:=fun hu=>k348 p14 hu
   let p16:=nn (fun hu=>k557 hu p4 p5 p7 a2 a3 a4 a5 a6 a7)
   let p17:=fun hu=>k352 p16 hu
   let p18:=nn (fun hu=>k69 hu p15 p17)
   let p19:=fun hu=>k286 p18 hu
   let p20:=fun hu=>k340 p9 hu
   let p21:=nn (fun hu=>k79 p19 hu p20)
   let p22:=fun hu=>k281 hu p21
   let p23:=fun hu=>k228 p18 hu
   let p24:=fun hu=>k197 hu p4
   let p25:=nn (fun hu=>k92 p23 p24 hu)
   let p26:=fun hu=>k274 hu p25
   let p27:=nn (fun hu=>k76 hu p22 p26)
   let p28:=fun hu=>k109 hu p27
   let p29:=fun hu=>k461 p22 a5 a3 a4 hu
   let p30:=nn (fun hu=>k4 p28 hu p29)
   let p31:=fun hu=>k225 p30 hu
   let p32:=fun hu=>k130 p27 hu
   let p33:=fun hu=>k512 p4 p23 a2 hu
   let p34:=nn (fun hu=>k86 p32 p33 hu)
   let p35:=fun hu=>k204 hu p34
   k40 p0 p31 p35
  have k561:c 41 = 0 → c 28 ≠ 2 → c 11 ≠ 0 → c 50 ≠ 0 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k109 hu a0
   let p1:=fun hu=>k77 a0 hu
   let p2:=fun hu=>k543 hu a5 a6
   let p3:=fun hu=>k554 hu a4 a5 a6 a7
   let p4:=fun hu=>k461 p1 p2 p3 a4 hu
   let p5:=nn (fun hu=>k4 p0 hu p4)
   let p6:=fun hu=>k366 hu
   let p7:=fun hu=>k361 hu
   let p8:=fun hu=>k225 p5 hu
   let p9:=nn (fun hu=>k40 p7 p8 hu)
   let p10:=fun hu=>k108 hu p9
   let p11:=nn (fun hu=>k7 hu p6 p10)
   let p12:=fun hu=>k237 p11 hu
   let p13:=fun hu=>k505 hu p5 p12
   let p14:=nn (fun hu=>k21 a2 hu p13)
   let p15:=fun hu=>k140 p14 hu
   let p16:=fun hu=>k164 p5 hu
   let p17:=fun hu=>k538 hu p16 p4 p13 a5 a6 a7
   k502 p15 p13 a1 p17 p12 a7
  have k562:c 47 = 1 → c 28 ≠ 2 → c 11 ≠ 0 → c 50 ≠ 0 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k511 hu a3 a0
   let p1:=nn (fun hu=>k21 a2 hu p0)
   let p2:=fun hu=>k206 p1 hu
   let p3:=fun hu=>k561 hu a1 a2 a3 a4 a5 a6 a7
   let p4:=fun hu=>k131 hu a0
   let p5:=nn (fun hu=>k76 p3 p4 hu)
   let p6:=fun hu=>k111 hu p5
   let p7:=fun hu=>k538 hu p2 p6 p0 a5 a6 a7
   let p8:=fun hu=>k140 p1 hu
   let p9:=fun hu=>k539 hu p8 p7 p2 p6 p0 a7
   let p10:=nn (fun hu=>k16 hu p7 p9)
   let p11:=nn (fun hu=>k54 hu p8 a1)
   k300 p10 p11
  have k563:c 11 ≠ 2 → c 28 ≠ 2 → c 21 ≠ 1 → c 29 ≠ 0 → c 2 ≠ 2 → c 11 ≠ 0 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k21 a5 hu a0)
   let p1:=fun hu=>k140 p0 hu
   let p2:=nn (fun hu=>k502 p1 a0 a1 hu a3 a8)
   k538 p2 a2 a4 a0 a6 a7 a8
  have k564:c 11 = 2 → c 21 ≠ 1 → c 29 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k505 a0 hu a2
   let p1:=nn (fun hu=>k4 hu p0 a3)
   let p2:=fun hu=>k207 a0 hu
   let p3:=nn (fun hu=>k41 hu a1 p2)
   k163 p1 p3
  have k565:c 20 = 2 → c 41 ≠ 1 → c 47 ≠ 1 → c 11 ≠ 0 → c 50 ≠ 0 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k204 a0 hu
   let p1:=nn (fun hu=>k86 hu a2 p0)
   let p2:=fun hu=>k130 hu p1
   let p3:=nn (fun hu=>k76 p2 a1 hu)
   let p4:=fun hu=>k274 p3 hu
   let p5:=nn (fun hu=>k92 a4 hu p4)
   let p6:=fun hu=>k298 hu p5
   let p7:=fun hu=>k366 hu
   let p8:=fun hu=>k108 hu a0
   let p9:=nn (fun hu=>k7 hu p7 p8)
   let p10:=fun hu=>k237 p9 hu
   let p11:=fun hu=>k226 hu a0
   let p12:=fun hu=>k564 hu p6 p10 p11
   let p13:=nn (fun hu=>k563 p12 hu p6 p10 p11 a3 a6 a7 a8)
   let p14:=nn (fun hu=>k21 a3 hu p12)
   let p15:=fun hu=>k140 p14 hu
   let p16:=fun hu=>k373 hu p10 p15 p12
   let p17:=fun hu=>k484 hu p16 p10 a8 p15
   let p18:=nn (fun hu=>k496 hu p6 a6 a7 p17 p11 p15 a8 p12)
   let p19:=fun hu=>k556 hu a5 a6 a7 a8
   let p20:=fun hu=>k554 hu a5 a6 a7 a8
   let p21:=fun hu=>k543 hu a6 a7
   let p22:=nn (fun hu=>k560 hu p18 p19 p20 a5 p21 a7 a8)
   k138 p13 p22
  have k566:c 41 ≠ 1 → c 47 ≠ 1 → c 11 ≠ 0 → c 50 ≠ 0 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k565 hu a0 a1 a2 a3 a4 a5 a6 a7
   let p2:=nn (fun hu=>k40 p0 hu p1)
   let p3:=fun hu=>k225 hu p2
   let p4:=fun hu=>k543 hu a5 a6
   let p5:=fun hu=>k554 hu a4 a5 a6 a7
   let p6:=fun hu=>k461 a0 p4 p5 a4 hu
   let p7:=nn (fun hu=>k4 hu p3 p6)
   let p8:=fun hu=>k109 p7 hu
   let p9:=nn (fun hu=>k76 p8 a0 hu)
   let p10:=fun hu=>k274 p9 hu
   let p11:=nn (fun hu=>k92 a3 hu p10)
   let p12:=fun hu=>k298 hu p11
   let p13:=fun hu=>k163 p7 hu
   let p14:=nn (fun hu=>k41 p13 p12 hu)
   let p15:=fun hu=>k207 hu p14
   let p16:=fun hu=>k538 hu p12 p6 p15 a5 a6 a7
   let p17:=nn (fun hu=>k21 a2 hu p15)
   let p18:=fun hu=>k140 p17 hu
   let p19:=fun hu=>k539 hu p18 p16 p12 p6 p15 a7
   let p20:=nn (fun hu=>k16 hu p16 p19)
   let p21:=fun hu=>k300 p20 hu
   let p22:=nn (fun hu=>k54 p21 p18 hu)
   let p23:=nn (fun hu=>k374 p20 a5 hu)
   let p24:=fun hu=>k556 hu a4 a5 a6 a7
   let p25:=nn (fun hu=>k560 hu p23 p24 p5 a4 p4 a6 a7)
   k138 p22 p25
  have k567:c 47 ≠ 1 → c 11 ≠ 0 → c 37 = 0 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k286 a2 hu
   let p1:=fun hu=>k554 hu a3 a4 a5 a6
   let p2:=fun hu=>k370 hu p0 p1 a3
   let p3:=fun hu=>k228 a2 hu
   let p4:=nn (fun hu=>k566 hu a0 a1 p3 a3 a4 a5 a6)
   let p5:=fun hu=>k281 p4 hu
   let p6:=nn (fun hu=>k79 p0 p5 hu)
   let p7:=fun hu=>k326 hu p6
   let p8:=nn (fun hu=>k74 hu p2 p7)
   let p9:=nn (fun hu=>k394 p8 hu a0)
   let p10:=fun hu=>k543 hu a4 a5
   let p11:=fun hu=>k340 hu p6
   let p12:=nn (fun hu=>k18 hu p1 p11)
   let p13:=nn (fun hu=>k430 p12 hu p1 a3 p5 a0)
   let p14:=fun hu=>k32 p13 hu
   k369 p9 p10 p14
  have k568:c 11 ≠ 0 → c 37 = 0 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k567 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k228 a1 hu
   let p2:=nn (fun hu=>k562 p0 hu a0 p1 a2 a3 a4 a5)
   let p3:=fun hu=>k138 p2 hu
   let p4:=fun hu=>k511 hu p1 p0
   let p5:=nn (fun hu=>k21 a0 hu p4)
   let p6:=fun hu=>k206 p5 hu
   let p7:=fun hu=>k302 hu p2
   let p8:=fun hu=>k131 hu p0
   let p9:=fun hu=>k543 hu a3 a4
   let p10:=fun hu=>k554 hu a2 a3 a4 a5
   let p11:=fun hu=>k461 p8 p9 p10 a2 hu
   let p12:=fun hu=>k56 hu p2
   let p13:=nn (fun hu=>k496 hu p6 a3 a4 p7 p11 p12 a5 p4)
   let p14:=fun hu=>k556 hu a2 a3 a4 a5
   k560 p3 p13 p14 p10 a2 p9 a4 a5
  have k569:c 37 = 0 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k568 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k228 a0 hu
   let p2:=fun hu=>k556 hu a1 a2 a3 a4
   let p3:=nn (fun hu=>k503 p0 hu p1 p2)
   let p4:=fun hu=>k164 hu p3
   let p5:=fun hu=>k286 a0 hu
   let p6:=fun hu=>k211 p0 hu
   let p7:=nn (fun hu=>k100 p6 hu p2)
   let p8:=fun hu=>k256 hu p7
   let p9:=fun hu=>k350 hu a0
   let p10:=nn (fun hu=>k58 p9 p8 hu)
   let p11:=fun hu=>k155 p10 hu
   let p12:=fun hu=>k554 hu a1 a2 a3 a4
   let p13:=fun hu=>k543 hu a2 a3
   let p14:=fun hu=>k559 hu p7 p8 p11 p2 p12 a1 p13 a3 a4
   let p15:=nn (fun hu=>k18 p14 p12 hu)
   let p16:=fun hu=>k340 p15 hu
   let p17:=nn (fun hu=>k79 p5 hu p16)
   let p18:=fun hu=>k281 hu p17
   let p19:=fun hu=>k461 p18 p13 p12 a1 hu
   let p20:=nn (fun hu=>k4 hu p4 p19)
   let p21:=fun hu=>k197 hu p7
   let p22:=nn (fun hu=>k92 p1 p21 hu)
   let p23:=fun hu=>k274 hu p22
   let p24:=nn (fun hu=>k76 hu p18 p23)
   k109 p20 p24
  have k570:c 50 ≠ 0 → c 11 = 0 → c 2 ≠ 2 → c 41 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k503 a1 hu a0 a4)
   let p1:=fun hu=>k164 hu p0
   let p2:=nn (fun hu=>k4 hu p1 a2)
   let p3:=fun hu=>k109 p2 hu
   let p4:=fun hu=>k211 a1 hu
   let p5:=nn (fun hu=>k100 p4 hu a4)
   let p6:=fun hu=>k197 hu p5
   let p7:=nn (fun hu=>k92 a0 p6 hu)
   let p8:=fun hu=>k274 hu p7
   k76 p3 a3 p8
  have k571:c 51 ≠ 2 → c 11 = 0 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k211 a1 hu
   let p1:=fun hu=>k556 hu a2 a3 a4 a5
   let p2:=nn (fun hu=>k100 p0 hu p1)
   let p3:=fun hu=>k113 hu p2
   let p4:=nn (fun hu=>k95 hu p3 a0)
   let p5:=fun hu=>k147 hu p4
   let p6:=fun hu=>k554 hu a2 a3 a4 a5
   let p7:=fun hu=>k543 hu a3 a4
   let p8:=fun hu=>k560 a0 hu p1 p6 a2 p7 a4 a5
   let p9:=nn (fun hu=>k35 p5 p8 hu)
   let p10:=nn (fun hu=>k510 p9 hu a3)
   let p11:=fun hu=>k209 hu p10
   let p12:=fun hu=>k537 p1 p10 hu a3 a4 a5
   let p13:=nn (fun hu=>k50 hu p12 p7)
   let p14:=fun hu=>k218 hu p13
   let p15:=nn (fun hu=>k47 p14 a4 hu)
   let p16:=fun hu=>k127 hu p15
   let p17:=nn (fun hu=>k13 hu p11 p16)
   let p18:=fun hu=>k139 a1 hu
   let p19:=fun hu=>k301 p10 hu
   let p20:=nn (fun hu=>k54 p18 p19 hu)
   let p21:=fun hu=>k22 a1 hu
   let p22:=nn (fun hu=>k516 p20 p21 hu p16 a5)
   k289 p17 p22
  have k572:c 9 = 2 → c 36 ≠ 2 → c 30 ≠ 1 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k455 hu a0
   let p1:=nn (fun hu=>k519 p0 hu a1 a2)
   let p2:=fun hu=>k318 hu p1
   let p3:=fun hu=>k249 hu a0
   let p4:=nn (fun hu=>k5 p2 hu p3)
   let p5:=fun hu=>k348 p4 hu
   let p6:=fun hu=>k259 p1 hu
   let p7:=nn (fun hu=>k58 p6 a2 hu)
   let p8:=fun hu=>k352 p7 hu
   k69 a3 p5 p8
  have k573:c 11 = 0 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k211 a0 hu
   let p1:=fun hu=>k556 hu a1 a2 a3 a4
   let p2:=nn (fun hu=>k100 p0 hu p1)
   let p3:=fun hu=>k256 hu p2
   let p4:=nn (fun hu=>k571 hu a0 a1 a2 a3 a4)
   let p5:=fun hu=>k345 hu p4
   let p6:=fun hu=>k554 hu a1 a2 a3 a4
   let p7:=fun hu=>k543 hu a2 a3
   let p8:=fun hu=>k559 hu p2 p3 p5 p1 p6 a1 p7 a3 a4
   let p9:=fun hu=>k569 hu a1 a2 a3 a4
   let p10:=fun hu=>k572 hu p5 p3 p9
   k18 p8 p6 p10
  have k574:c 41 = 0 → c 28 ≠ 2 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k272 a0 hu
   let p1:=nn (fun hu=>k561 a0 a1 hu p0 a2 a3 a4 a5)
   k573 p1 a2 a3 a4 a5
  have k575:c 30 = 1 → c 28 ≠ 2 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k573 hu a2 a3 a4 a5
   let p1:=fun hu=>k256 a0 hu
   let p2:=fun hu=>k556 hu a2 a3 a4 a5
   let p3:=nn (fun hu=>k100 hu p1 p2)
   let p4:=fun hu=>k196 hu p3
   let p5:=fun hu=>k562 hu a1 p0 p4 a2 a3 a4 a5
   let p6:=nn (fun hu=>k566 hu p5 p0 p4 a2 a3 a4 a5)
   let p7:=fun hu=>k569 hu a2 a3 a4 a5
   let p8:=fun hu=>k351 a0 hu
   let p9:=nn (fun hu=>k69 p7 p8 hu)
   let p10:=fun hu=>k230 p9 hu
   let p11:=nn (fun hu=>k92 p4 hu p10)
   k273 p6 p11
  have k576:c 28 ≠ 2 → c 36 ≠ 2 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k575 hu a0 a2 a3 a4 a5
   let p1:=fun hu=>k574 hu a0 a2 a3 a4 a5
   let p2:=fun hu=>k569 hu a2 a3 a4 a5
   let p3:=fun hu=>k543 hu a3 a4
   let p4:=nn (fun hu=>k523 a1 p0 a5 a4 p1 p2 a2 hu p3)
   let p5:=nn (fun hu=>k369 p4 p3 hu)
   let p6:=fun hu=>k554 hu a2 a3 a4 a5
   let p7:=fun hu=>k572 hu a1 p0 p2
   let p8:=nn (fun hu=>k18 hu p6 p7)
   let p9:=fun hu=>k170 p8 hu
   let p10:=nn (fun hu=>k44 p9 hu a2)
   k284 p5 p10
  have k577:c 36 ≠ 2 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k556 hu a1 a2 a3 a4
   let p1:=nn (fun hu=>k576 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k138 p1 hu
   let p3:=fun hu=>k554 hu a1 a2 a3 a4
   let p4:=fun hu=>k543 hu a2 a3
   let p5:=fun hu=>k560 p2 hu p0 p3 a1 p4 a3 a4
   let p6:=fun hu=>k374 hu a2 p5
   let p7:=fun hu=>k302 hu p1
   let p8:=nn (fun hu=>k16 p6 hu p7)
   let p9:=fun hu=>k537 p0 p8 hu a2 a3 a4
   let p10:=nn (fun hu=>k50 hu p9 p4)
   let p11:=fun hu=>k313 hu p10
   let p12:=fun hu=>k573 hu a1 a2 a3 a4
   let p13:=fun hu=>k141 hu p1
   let p14:=nn (fun hu=>k21 p12 hu p13)
   let p15:=fun hu=>k206 p14 hu
   let p16:=fun hu=>k56 hu p1
   let p17:=nn (fun hu=>k496 p5 p15 a2 a3 p7 hu p16 a4 p13)
   let p18:=nn (fun hu=>k461 hu p4 p3 a1 p17)
   let p19:=fun hu=>k281 p18 hu
   let p20:=fun hu=>k131 p18 hu
   let p21:=fun hu=>k430 hu p11 p3 a1 p19 p20
   let p22:=nn (fun hu=>k18 p21 p3 hu)
   let p23:=fun hu=>k569 hu a1 a2 a3 a4
   let p24:=nn (fun hu=>k572 p22 a0 hu p23)
   let p25:=fun hu=>k212 p14 hu
   let p26:=nn (fun hu=>k100 hu p25 p0)
   let p27:=fun hu=>k196 hu p26
   let p28:=fun hu=>k273 p18 hu
   let p29:=nn (fun hu=>k92 p27 p28 hu)
   let p30:=fun hu=>k230 hu p29
   let p31:=nn (fun hu=>k69 p23 hu p30)
   k351 p24 p31
  have k578:c 30 = 1 → c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=nn (fun hu=>k575 a0 hu a1 a2 a3 a4)
   let p2:=fun hu=>k138 p1 hu
   let p3:=fun hu=>k459 hu p0 p2
   let p4:=fun hu=>k573 hu a1 a2 a3 a4
   let p5:=fun hu=>k141 hu p1
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k206 p6 hu
   let p8:=fun hu=>k302 hu p1
   let p9:=fun hu=>k256 a0 hu
   let p10:=fun hu=>k556 hu a1 a2 a3 a4
   let p11:=nn (fun hu=>k100 hu p9 p10)
   let p12:=fun hu=>k196 hu p11
   let p13:=fun hu=>k569 hu a1 a2 a3 a4
   let p14:=fun hu=>k351 a0 hu
   let p15:=nn (fun hu=>k69 p13 p14 hu)
   let p16:=fun hu=>k230 p15 hu
   let p17:=nn (fun hu=>k92 p12 hu p16)
   let p18:=fun hu=>k273 hu p17
   let p19:=fun hu=>k543 hu a2 a3
   let p20:=fun hu=>k554 hu a1 a2 a3 a4
   let p21:=fun hu=>k461 p18 p19 p20 a1 hu
   let p22:=fun hu=>k56 hu p1
   k496 p3 p7 a2 a3 p8 p21 p22 a4 p5
  have k579:c 22 ≠ 2 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k578 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k577 hu a0 a1 a2 a3)
   let p2:=fun hu=>k155 hu p1
   let p3:=nn (fun hu=>k58 hu p0 p2)
   let p4:=fun hu=>k255 p3 hu
   let p5:=fun hu=>k556 hu a0 a1 a2 a3
   let p6:=nn (fun hu=>k100 p4 hu p5)
   let p7:=fun hu=>k113 hu p6
   let p8:=fun hu=>k345 p1 hu
   let p9:=nn (fun hu=>k95 hu p7 p8)
   let p10:=fun hu=>k147 hu p9
   let p11:=fun hu=>k68 hu p1
   let p12:=fun hu=>k459 hu p11 p8
   let p13:=nn (fun hu=>k35 p10 p12 hu)
   let p14:=fun hu=>k136 hu p9
   let p15:=fun hu=>k573 hu a0 a1 a2 a3
   let p16:=fun hu=>k212 hu p6
   let p17:=nn (fun hu=>k21 p15 p16 hu)
   let p18:=fun hu=>k141 p17 hu
   let p19:=nn (fun hu=>k54 p14 hu p18)
   let p20:=fun hu=>k301 hu p19
   k510 p13 p20 a1
  have k580:c 53 = 1 → c 28 ≠ 2 → c 30 ≠ 1 → c 3 ≠ 1 → c 14 = 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k113 hu a0
   let p1:=fun hu=>k101 a0 hu
   let p2:=nn (fun hu=>k548 a2 hu p1 a4 a3)
   let p3:=fun hu=>k149 p2 hu
   let p4:=nn (fun hu=>k95 hu p0 p3)
   let p5:=fun hu=>k136 hu p4
   let p6:=nn (fun hu=>k510 p2 hu a5)
   let p7:=fun hu=>k301 p6 hu
   k54 p5 p7 a1
  have k581:c 53 = 2 → c 18 ≠ 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k542 hu a1 a0 a2 a3 a4)
   let p1:=fun hu=>k140 p0 hu
   let p2:=nn (fun hu=>k556 a0 hu a2 a3 a4)
   k497 p1 p2 a4 a0
  have k582:c 30 ≠ 1 → c 27 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k579 hu a1 a2 a3)
   let p1:=fun hu=>k515 p0 hu a1 a2 a3
   let p2:=fun hu=>k543 hu a1 a2
   let p3:=nn (fun hu=>k50 hu p1 p2)
   let p4:=fun hu=>k313 hu p3
   let p5:=fun hu=>k285 hu p0
   let p6:=nn (fun hu=>k31 p4 hu p5)
   let p7:=fun hu=>k200 p6 hu
   let p8:=fun hu=>k218 hu p3
   let p9:=nn (fun hu=>k47 p8 a2 hu)
   let p10:=fun hu=>k244 p9 hu
   let p11:=nn (fun hu=>k87 hu p7 p10)
   let p12:=fun hu=>k104 p0 hu
   let p13:=nn (fun hu=>k470 p11 hu a3 p12)
   let p14:=fun hu=>k331 p11 hu
   let p15:=nn (fun hu=>k98 p14 hu p12)
   let p16:=fun hu=>k309 hu p15
   let p17:=fun hu=>k233 p13 hu
   let p18:=nn (fun hu=>k89 hu p16 p17)
   let p19:=fun hu=>k150 hu p18
   let p20:=fun hu=>k172 hu p0
   let p21:=nn (fun hu=>k18 p19 hu p20)
   let p22:=fun hu=>k248 hu p21
   let p23:=nn (fun hu=>k520 p13 p22 hu a0)
   let p24:=fun hu=>k68 hu p23
   let p25:=fun hu=>k345 p23 hu
   let p26:=fun hu=>k459 hu p24 p25
   let p27:=fun hu=>k581 hu p26 a1 a2 a3
   let p28:=nn (fun hu=>k548 a0 hu p27 p13 p22)
   let p29:=nn (fun hu=>k510 p28 hu a1)
   let p30:=fun hu=>k209 hu p29
   let p31:=fun hu=>k127 hu p9
   let p32:=nn (fun hu=>k13 hu p30 p31)
   let p33:=fun hu=>k155 hu p23
   let p34:=nn (fun hu=>k58 hu a0 p33)
   let p35:=fun hu=>k255 p34 hu
   let p36:=nn (fun hu=>k100 p35 hu p27)
   let p37:=nn (fun hu=>k580 p36 hu a0 p22 p13 a1)
   let p38:=fun hu=>k212 hu p36
   let p39:=nn (fun hu=>k516 p37 p38 hu p31 a3)
   k289 p32 p39
  have k583:c 24 ≠ 1 → c 18 ≠ 1 → c 51 ≠ 2 → c 50 ≠ 0 → c 27 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k579 hu a4 a0 a5)
   let p1:=fun hu=>k515 p0 hu a4 a0 a5
   let p2:=fun hu=>k543 hu a4 a0
   let p3:=nn (fun hu=>k50 hu p1 p2)
   let p4:=fun hu=>k218 hu p3
   let p5:=nn (fun hu=>k47 p4 a0 hu)
   let p6:=fun hu=>k313 hu p3
   let p7:=fun hu=>k285 hu p0
   let p8:=nn (fun hu=>k31 p6 hu p7)
   let p9:=fun hu=>k200 p8 hu
   let p10:=fun hu=>k244 p5 hu
   let p11:=nn (fun hu=>k87 hu p9 p10)
   let p12:=fun hu=>k331 p11 hu
   let p13:=fun hu=>k104 p0 hu
   let p14:=nn (fun hu=>k98 p12 hu p13)
   let p15:=fun hu=>k309 hu p14
   let p16:=nn (fun hu=>k470 p11 hu a5 p13)
   let p17:=fun hu=>k233 p16 hu
   let p18:=nn (fun hu=>k89 hu p15 p17)
   let p19:=fun hu=>k150 hu p18
   let p20:=fun hu=>k172 hu p0
   let p21:=nn (fun hu=>k18 p19 hu p20)
   let p22:=nn (fun hu=>k582 hu a4 a0 a5)
   let p23:=fun hu=>k351 p22 hu
   let p24:=nn (fun hu=>k418 p21 hu p23 p17)
   let p25:=fun hu=>k286 hu p24
   let p26:=nn (fun hu=>k69 p25 p23 hu)
   let p27:=fun hu=>k230 p26 hu
   let p28:=nn (fun hu=>k92 a3 hu p27)
   let p29:=nn (fun hu=>k465 p28 p17 p21 hu)
   let p30:=fun hu=>k111 hu p29
   let p31:=fun hu=>k298 hu p28
   let p32:=fun hu=>k256 p22 hu
   let p33:=fun hu=>k581 hu a1 a4 a0 a5
   let p34:=nn (fun hu=>k100 hu p32 p33)
   let p35:=fun hu=>k112 hu p34
   let p36:=nn (fun hu=>k95 p35 hu a2)
   let p37:=nn (fun hu=>k381 p5 p30 a5 p31 p36 hu)
   let p38:=fun hu=>k127 hu p5
   let p39:=fun hu=>k380 hu p38 p30 a5 p31
   k564 p37 p31 p39 p30
  have k584:c 2 ≠ 2 → c 21 ≠ 1 → c 11 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k380 hu a3 a0 a4 a1
   k564 a2 a1 p0 a0
  have k585:c 22 = 2 → c 9 ≠ 1 → c 52 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k172 hu a0
   let p1:=nn (fun hu=>k18 hu a1 p0)
   let p2:=fun hu=>k150 p1 hu
   let p3:=fun hu=>k104 a0 hu
   let p4:=nn (fun hu=>k98 a2 hu p3)
   let p5:=fun hu=>k309 hu p4
   k89 p2 p5 a3
  have k586:c 48 = 0 → c 53 = 0 → c 9 ≠ 1 → c 49 ≠ 2 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k255 hu a1
   let p1:=fun hu=>k199 hu a0
   let p2:=fun hu=>k331 a0 hu
   let p3:=fun hu=>k585 hu a2 p2 a3
   let p4:=nn (fun hu=>k386 a4 p1 a2 hu p3)
   let p5:=fun hu=>k281 p4 hu
   let p6:=fun hu=>k361 hu
   let p7:=fun hu=>k226 a4 hu
   let p8:=nn (fun hu=>k40 p6 hu p7)
   let p9:=fun hu=>k203 p8 hu
   let p10:=fun hu=>k430 hu p1 a2 p3 p5 p9
   let p11:=nn (fun hu=>k18 p10 a2 hu)
   let p12:=fun hu=>k340 p11 hu
   let p13:=nn (fun hu=>k79 hu p5 p12)
   let p14:=fun hu=>k286 hu p13
   let p15:=fun hu=>k196 hu a1
   let p16:=fun hu=>k273 p4 hu
   let p17:=nn (fun hu=>k92 p15 p16 hu)
   let p18:=fun hu=>k230 hu p17
   let p19:=nn (fun hu=>k69 p14 hu p18)
   let p20:=fun hu=>k351 hu p19
   let p21:=nn (fun hu=>k58 p0 p20 hu)
   let p22:=nn (fun hu=>k572 p11 hu p20 p14)
   k155 p21 p22
  have k587:c 37 = 1 → c 30 ≠ 0 → c 14 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k351 hu a0
   let p1:=nn (fun hu=>k58 a1 p0 hu)
   let p2:=fun hu=>k348 hu a0
   let p3:=nn (fun hu=>k520 a2 p2 hu p0)
   k155 p1 p3
  have k588:c 24 ≠ 1 → c 26 = 2 → c 11 ≠ 0 → c 28 ≠ 1 → c 2 = 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k220 hu a1
   let p1:=nn (fun hu=>k47 hu a0 p0)
   let p2:=fun hu=>k125 hu p1
   let p3:=nn (fun hu=>k13 p2 hu a5)
   let p4:=fun hu=>k209 p3 hu
   let p5:=nn (fun hu=>k543 a1 hu a0)
   let p6:=fun hu=>k337 hu p5
   let p7:=nn (fun hu=>k16 hu p4 p6)
   let p8:=fun hu=>k300 p7 hu
   let p9:=nn (fun hu=>k54 p8 a3 hu)
   let p10:=fun hu=>k141 hu p9
   let p11:=nn (fun hu=>k21 a2 hu p10)
   let p12:=fun hu=>k206 p11 hu
   let p13:=fun hu=>k165 a4 hu
   let p14:=nn (fun hu=>k41 hu p12 p13)
   let p15:=fun hu=>k190 hu p14
   let p16:=fun hu=>k358 hu
   let p17:=fun hu=>k177 a4 hu
   let p18:=nn (fun hu=>k83 p16 hu p17)
   let p19:=fun hu=>k142 hu p18
   let p20:=fun hu=>k290 p3 hu
   let p21:=fun hu=>k107 hu p9
   let p22:=nn (fun hu=>k46 hu p20 p21)
   let p23:=fun hu=>k158 p22 hu
   let p24:=fun hu=>k239 p11 hu
   let p25:=nn (fun hu=>k57 p23 p24 hu)
   let p26:=fun hu=>k252 hu p25
   k29 p15 p19 p26
  have k589:c 24 = 1 → c 48 ≠ 0 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k126 hu a0
   let p1:=nn (fun hu=>k13 hu p0 a2)
   let p2:=fun hu=>k222 p1 hu
   let p3:=fun hu=>k243 a0 hu
   let p4:=nn (fun hu=>k87 a1 p3 hu)
   let p5:=fun hu=>k169 hu p4
   k25 p2 a3 p5
  have k590:c 27 = 2 → c 26 ≠ 2 → c 24 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k294 hu a0
   let p1:=nn (fun hu=>k47 hu a2 p0)
   let p2:=fun hu=>k218 p1 hu
   let p3:=fun hu=>k354 hu
   let p4:=fun hu=>k236 hu a0
   let p5:=nn (fun hu=>k30 p3 hu p4)
   let p6:=fun hu=>k193 p5 hu
   k50 p2 p6 a1
  have k591:c 51 = 1 → c 9 ≠ 1 → c 49 ≠ 2 → c 2 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=fun hu=>k137 hu a0
   let p2:=fun hu=>k481 a1 p1 a3 hu
   let p3:=nn (fun hu=>k100 hu p0 p2)
   let p4:=fun hu=>k586 hu p3 a1 a2 a3
   let p5:=fun hu=>k589 hu p4 a4 a5
   let p6:=fun hu=>k148 hu a0
   let p7:=fun hu=>k97 a0 hu
   let p8:=fun hu=>k196 hu p3
   let p9:=nn (fun hu=>k583 p5 p6 p7 p8 hu a5)
   let p10:=fun hu=>k211 hu p3
   let p11:=fun hu=>k588 p5 hu p10 p1 a3 a4
   k590 p9 p11 p5
  have k592:c 26 ≠ 2 → c 24 ≠ 1 → c 9 ≠ 1 → c 49 ≠ 2 → c 47 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k590 hu a0 a1
   let p1:=nn (fun hu=>k579 hu p0 a1 a5)
   let p2:=fun hu=>k515 p1 hu p0 a1 a5
   let p3:=nn (fun hu=>k50 hu p2 a0)
   let p4:=fun hu=>k218 hu p3
   let p5:=nn (fun hu=>k47 p4 a1 hu)
   let p6:=nn (fun hu=>k585 p1 a2 hu a3)
   let p7:=fun hu=>k331 hu p6
   let p8:=nn (fun hu=>k444 hu a0 p1 a4)
   let p9:=fun hu=>k200 p8 hu
   let p10:=nn (fun hu=>k87 p7 p9 hu)
   k244 p5 p10
  have k593:c 53 = 1 → c 50 ≠ 0 → c 37 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k256 hu a0
   let p1:=nn (fun hu=>k58 hu p0 a3)
   let p2:=fun hu=>k350 p1 hu
   let p3:=fun hu=>k197 hu a0
   let p4:=nn (fun hu=>k92 a1 p3 hu)
   let p5:=fun hu=>k230 hu p4
   k69 p2 a2 p5
  have k594:c 22 = 2 → c 30 ≠ 2 → c 53 ≠ 0 → c 9 ≠ 1 → c 3 ≠ 2 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k172 hu a0
   let p1:=nn (fun hu=>k18 hu a3 p0)
   let p2:=fun hu=>k247 hu p1
   let p3:=nn (fun hu=>k5 p2 hu a4)
   let p4:=fun hu=>k111 a5 hu
   let p5:=fun hu=>k449 hu p3 p0 p4
   let p6:=fun hu=>k348 p3 hu
   let p7:=fun hu=>k593 hu p5 p6 a1
   let p8:=nn (fun hu=>k100 a2 p7 hu)
   let p9:=fun hu=>k482 a5 hu a0 p8
   let p10:=fun hu=>k198 hu p8
   k92 p5 p9 p10
  have k595:c 53 = 2 → c 50 ≠ 0 → c 47 = 2 → c 9 ≠ 1 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k481 a3 hu a4 a0)
   let p1:=fun hu=>k140 hu p0
   let p2:=fun hu=>k213 hu a0
   let p3:=nn (fun hu=>k21 hu p1 p2)
   let p4:=fun hu=>k198 hu a0
   let p5:=nn (fun hu=>k92 a1 hu p4)
   let p6:=nn (fun hu=>k414 p5 a2 hu)
   k205 p3 p6
  have k596:c 37 = 1 → c 42 ≠ 0 → c 9 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k348 hu a0
   let p1:=nn (fun hu=>k5 hu p0 a3)
   let p2:=fun hu=>k247 p1 hu
   let p3:=fun hu=>k287 a0 hu
   let p4:=nn (fun hu=>k79 a1 p3 hu)
   let p5:=fun hu=>k340 hu p4
   k18 p2 a2 p5
  have k597:c 50 ≠ 0 → c 37 ≠ 1 → c 47 = 2 → c 30 ≠ 2 → c 53 ≠ 0 → c 9 ≠ 1 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k593 hu a0 a1 a3
   let p1:=fun hu=>k595 hu a0 a2 a5 a6
   k100 a4 p0 p1
  have k598:c 22 = 1 → c 30 ≠ 2 → c 53 ≠ 0 → c 26 = 2 → c 9 ≠ 1 → c 3 ≠ 2 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=fun hu=>k284 hu a0
   let p2:=nn (fun hu=>k378 a3 hu p1)
   let p3:=fun hu=>k187 p2 hu
   let p4:=nn (fun hu=>k74 hu p0 p3)
   let p5:=fun hu=>k324 p4 hu
   let p6:=fun hu=>k596 hu p5 a4 a5
   let p7:=fun hu=>k182 p4 hu
   let p8:=fun hu=>k361 hu
   let p9:=fun hu=>k226 a6 hu
   let p10:=nn (fun hu=>k40 p8 hu p9)
   let p11:=fun hu=>k203 p10 hu
   let p12:=nn (fun hu=>k86 p7 p11 hu)
   let p13:=nn (fun hu=>k597 hu p6 p12 a1 a2 a4 a6)
   let p14:=fun hu=>k228 hu p13
   let p15:=nn (fun hu=>k69 p14 p6 hu)
   let p16:=fun hu=>k272 hu p13
   let p17:=fun hu=>k490 hu p11 p16 p3
   let p18:=nn (fun hu=>k79 p5 p17 hu)
   k288 p15 p18
  have k599:c 24 ≠ 1 → c 9 ≠ 1 → c 14 = 2 → c 2 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k233 a2 hu
   let p1:=fun hu=>k361 hu
   let p2:=fun hu=>k226 a3 hu
   let p3:=nn (fun hu=>k40 p1 hu p2)
   let p4:=fun hu=>k203 p3 hu
   let p5:=nn (fun hu=>k592 hu a0 a1 p0 p4 a5)
   let p6:=fun hu=>k220 hu p5
   let p7:=nn (fun hu=>k47 hu a0 p6)
   let p8:=fun hu=>k242 p7 hu
   let p9:=fun hu=>k591 hu a1 p0 a3 a4 a5
   let p10:=fun hu=>k125 hu p7
   let p11:=nn (fun hu=>k13 p10 hu a4)
   let p12:=fun hu=>k209 p11 hu
   let p13:=nn (fun hu=>k543 p5 hu a0)
   let p14:=fun hu=>k337 hu p13
   let p15:=nn (fun hu=>k16 hu p12 p14)
   let p16:=fun hu=>k303 p15 hu
   let p17:=fun hu=>k357 hu
   let p18:=fun hu=>k296 p13 hu
   let p19:=nn (fun hu=>k62 p17 hu p18)
   let p20:=fun hu=>k278 hu p19
   let p21:=nn (fun hu=>k35 p16 p20 hu)
   let p22:=fun hu=>k149 p21 hu
   let p23:=nn (fun hu=>k95 hu p9 p22)
   let p24:=fun hu=>k343 hu p23
   let p25:=fun hu=>k434 hu p20 p22
   let p26:=nn (fun hu=>k65 p24 p25 hu)
   let p27:=fun hu=>k155 hu p26
   let p28:=fun hu=>k112 p23 hu
   let p29:=fun hu=>k330 hu a2
   let p30:=fun hu=>k598 hu p27 p28 p5 a1 p29 a3
   let p31:=fun hu=>k594 hu p27 p28 a1 p29 a3
   let p32:=nn (fun hu=>k44 hu p30 p31)
   let p33:=fun hu=>k283 hu p32
   let p34:=fun hu=>k315 hu p5
   let p35:=nn (fun hu=>k31 p33 hu p34)
   let p36:=fun hu=>k200 p35 hu
   let p37:=nn (fun hu=>k87 p8 p36 hu)
   let p38:=fun hu=>k333 p37 hu
   let p39:=fun hu=>k487 hu p8 a5 p38
   let p40:=nn (fun hu=>k89 p39 hu p0)
   let p41:=fun hu=>k102 p32 hu
   let p42:=nn (fun hu=>k98 p41 hu p38)
   k309 p40 p42
  have k600:c 51 ≠ 2 → c 36 ≠ 1 → c 53 ≠ 0 → c 7 ≠ 1 → c 51 ≠ 1 → c 9 ≠ 1 → c 2 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k95 hu a4 a0)
   let p1:=fun hu=>k136 hu p0
   let p2:=fun hu=>k147 hu p0
   let p3:=fun hu=>k459 hu a1 a0
   let p4:=nn (fun hu=>k35 p2 p3 hu)
   let p5:=fun hu=>k305 hu p4
   let p6:=nn (fun hu=>k13 hu a3 a7)
   let p7:=fun hu=>k289 p6 hu
   let p8:=fun hu=>k423 hu p5 p7 a3
   let p9:=nn (fun hu=>k54 p1 p8 hu)
   let p10:=fun hu=>k481 a5 p8 a6 hu
   let p11:=nn (fun hu=>k100 a2 hu p10)
   let p12:=fun hu=>k212 hu p11
   k516 p9 p12 p7 a7 a8
  have k601:c 51 = 2 → c 37 ≠ 0 → c 9 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k345 hu a0
   let p1:=nn (fun hu=>k572 a2 p0 hu a1)
   let p2:=fun hu=>k114 a0 hu
   let p3:=nn (fun hu=>k100 a3 hu p2)
   k256 p1 p3
  have k602:c 9 ≠ 1 → c 14 = 2 → c 2 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k599 hu a0 a1 a2 a3 a4)
   let p1:=nn (fun hu=>k589 p0 hu a3 a4)
   let p2:=fun hu=>k199 hu p1
   let p3:=fun hu=>k331 p1 hu
   let p4:=fun hu=>k233 a1 hu
   let p5:=fun hu=>k585 hu a0 p3 p4
   let p6:=nn (fun hu=>k386 a2 p2 a0 hu p5)
   let p7:=fun hu=>k281 p6 hu
   let p8:=fun hu=>k361 hu
   let p9:=fun hu=>k226 a2 hu
   let p10:=nn (fun hu=>k40 p8 hu p9)
   let p11:=fun hu=>k203 p10 hu
   let p12:=fun hu=>k430 hu p2 a0 p5 p7 p11
   let p13:=nn (fun hu=>k18 p12 a0 hu)
   let p14:=fun hu=>k340 p13 hu
   let p15:=nn (fun hu=>k79 hu p7 p14)
   let p16:=fun hu=>k286 hu p15
   let p17:=fun hu=>k586 p1 hu a0 p4 a2
   let p18:=fun hu=>k601 hu p16 p13 p17
   let p19:=fun hu=>k126 hu p0
   let p20:=fun hu=>k591 hu a0 p4 a2 a3 a4
   let p21:=nn (fun hu=>k600 p18 hu p17 p19 p20 a0 a2 a3 a4)
   let p22:=fun hu=>k68 p21 hu
   let p23:=fun hu=>k154 hu p21
   k572 p13 p22 p23 p16
  have k603:c 36 ≠ 2 → c 53 ≠ 0 → c 3 ≠ 1 → c 14 = 2 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k330 hu a3
   let p1:=nn (fun hu=>k5 hu a2 p0)
   let p2:=fun hu=>k318 p1 hu
   let p3:=nn (fun hu=>k520 a3 a2 a0 hu)
   let p4:=fun hu=>k256 p3 hu
   let p5:=nn (fun hu=>k100 a1 p4 hu)
   let p6:=nn (fun hu=>k468 p2 hu a4 p5)
   let p7:=fun hu=>k154 p3 hu
   let p8:=nn (fun hu=>k65 hu p7 a0)
   let p9:=fun hu=>k343 p8 hu
   let p10:=fun hu=>k114 hu p5
   let p11:=nn (fun hu=>k95 p9 hu p10)
   k137 p6 p11
  have k604:c 51 = 1 → c 53 ≠ 0 → c 5 ≠ 0 → c 2 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=fun hu=>k137 hu a0
   let p2:=fun hu=>k468 a2 p1 a3 hu
   k100 a1 p0 p2
  have k605:c 53 = 2 → c 18 = 2 → c 5 ≠ 0 → c 49 = 0 → c 2 = 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k424 hu a0
   let p1:=nn (fun hu=>k487 a3 hu a5 p0)
   let p2:=fun hu=>k242 hu p1
   let p3:=nn (fun hu=>k468 a2 hu a4 a0)
   let p4:=fun hu=>k301 hu p3
   let p5:=fun hu=>k305 hu a1
   let p6:=nn (fun hu=>k16 hu p4 p5)
   let p7:=fun hu=>k208 hu p6
   let p8:=fun hu=>k88 p1 hu
   let p9:=fun hu=>k398 hu p7 a5 p8
   let p10:=nn (fun hu=>k510 a1 p4 hu)
   let p11:=fun hu=>k294 hu p10
   k47 p2 p9 p11
  have k606:c 28 = 1 → c 53 = 1 → c 8 ≠ 2 → c 49 = 0 → c 3 ≠ 1 → c 22 ≠ 1 → c 14 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k301 hu a0
   let p1:=nn (fun hu=>k16 hu p0 a2)
   let p2:=fun hu=>k208 hu p1
   let p3:=nn (fun hu=>k13 p2 hu a7)
   let p4:=fun hu=>k126 p3 hu
   let p5:=fun hu=>k56 a0 hu
   let p6:=fun hu=>k256 hu a1
   let p7:=nn (fun hu=>k580 a1 p5 p6 a4 a6 hu)
   let p8:=fun hu=>k294 hu p7
   let p9:=nn (fun hu=>k47 hu p4 p8)
   let p10:=fun hu=>k242 p9 hu
   let p11:=nn (fun hu=>k487 a3 p10 a8 hu)
   let p12:=fun hu=>k104 hu p11
   let p13:=nn (fun hu=>k44 hu a5 p12)
   let p14:=fun hu=>k283 hu p13
   let p15:=fun hu=>k333 hu p11
   let p16:=nn (fun hu=>k87 p10 hu p15)
   let p17:=fun hu=>k200 hu p16
   let p18:=nn (fun hu=>k590 p7 hu p4)
   let p19:=fun hu=>k315 hu p18
   k31 p14 p17 p19
  have k607:c 53 ≠ 0 → c 14 = 2 → c 2 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k602 hu a1 a2 a3 a4)
   let p1:=fun hu=>k171 p0 hu
   let p2:=fun hu=>k151 p0 hu
   let p3:=fun hu=>k233 a1 hu
   let p4:=nn (fun hu=>k89 hu p2 p3)
   let p5:=fun hu=>k248 hu p0
   let p6:=fun hu=>k330 hu a1
   let p7:=nn (fun hu=>k5 hu p5 p6)
   let p8:=fun hu=>k318 p7 hu
   let p9:=fun hu=>k604 hu a0 p8 a2
   let p10:=nn (fun hu=>k603 hu a0 p5 a1 a2)
   let p11:=fun hu=>k345 p10 hu
   let p12:=nn (fun hu=>k95 hu p9 p11)
   let p13:=fun hu=>k136 hu p12
   let p14:=fun hu=>k147 hu p12
   let p15:=fun hu=>k68 hu p10
   let p16:=fun hu=>k459 hu p15 p11
   let p17:=nn (fun hu=>k35 p14 p16 hu)
   let p18:=fun hu=>k605 hu p17 p8 p4 a2 a4
   let p19:=nn (fun hu=>k100 a0 hu p18)
   let p20:=fun hu=>k305 hu p17
   let p21:=fun hu=>k606 hu p19 p20 p4 p5 p1 a1 a3 a4
   let p22:=nn (fun hu=>k54 p13 p21 hu)
   let p23:=fun hu=>k212 hu p19
   let p24:=nn (fun hu=>k516 p22 p23 hu a3 a4)
   let p25:=fun hu=>k289 hu p24
   let p26:=nn (fun hu=>k13 p25 hu a3)
   let p27:=fun hu=>k126 p26 hu
   let p28:=fun hu=>k209 p26 hu
   let p29:=nn (fun hu=>k510 p17 p28 hu)
   let p30:=nn (fun hu=>k590 p29 hu p27)
   let p31:=fun hu=>k220 hu p30
   let p32:=nn (fun hu=>k47 hu p27 p31)
   let p33:=fun hu=>k242 p32 hu
   let p34:=nn (fun hu=>k487 p4 p33 a4 hu)
   let p35:=fun hu=>k104 hu p34
   let p36:=nn (fun hu=>k44 hu p1 p35)
   let p37:=fun hu=>k283 hu p36
   let p38:=fun hu=>k333 hu p34
   let p39:=nn (fun hu=>k87 p33 hu p38)
   let p40:=fun hu=>k200 hu p39
   let p41:=fun hu=>k315 hu p30
   k31 p37 p40 p41
  have k608:c 14 = 2 → c 2 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k602 hu a0 a1 a2 a3)
   let p1:=fun hu=>k248 hu p0
   let p2:=fun hu=>k330 hu a0
   let p3:=nn (fun hu=>k5 hu p1 p2)
   let p4:=fun hu=>k347 p3 hu
   let p5:=nn (fun hu=>k607 hu a0 a1 a2 a3)
   let p6:=fun hu=>k255 hu p5
   let p7:=fun hu=>k587 hu p6 a0
   let p8:=fun hu=>k196 hu p5
   let p9:=fun hu=>k233 a0 hu
   let p10:=fun hu=>k111 a1 hu
   let p11:=fun hu=>k465 hu p9 p0 p10
   let p12:=nn (fun hu=>k92 p8 p11 hu)
   let p13:=fun hu=>k230 hu p12
   k69 p4 p7 p13
  have k609:c 49 ≠ 2 → c 53 = 0 → c 2 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k608 hu a2 a3 a4
   let p1:=nn (fun hu=>k443 a0 p0 hu)
   let p2:=fun hu=>k151 hu p1
   let p3:=fun hu=>k586 hu a1 p2 a0 a2
   let p4:=fun hu=>k589 hu p3 a3 a4
   let p5:=fun hu=>k361 hu
   let p6:=fun hu=>k226 a2 hu
   let p7:=nn (fun hu=>k40 p5 hu p6)
   let p8:=fun hu=>k203 p7 hu
   let p9:=nn (fun hu=>k592 hu p4 p2 a0 p8 a4)
   let p10:=fun hu=>k211 hu a1
   let p11:=nn (fun hu=>k588 p4 p9 p10 hu a2 a3)
   let p12:=fun hu=>k301 hu p11
   let p13:=nn (fun hu=>k543 p9 hu p4)
   let p14:=fun hu=>k337 hu p13
   let p15:=nn (fun hu=>k16 hu p12 p14)
   let p16:=fun hu=>k303 p15 hu
   let p17:=fun hu=>k357 hu
   let p18:=fun hu=>k296 p13 hu
   let p19:=nn (fun hu=>k62 p17 hu p18)
   let p20:=fun hu=>k278 hu p19
   let p21:=fun hu=>k112 hu a1
   let p22:=fun hu=>k591 hu p2 a0 a2 a3 a4
   let p23:=nn (fun hu=>k95 p21 p22 hu)
   let p24:=fun hu=>k149 hu p23
   k35 p16 p20 p24
  have k610:c 8 = 0 → c 18 ≠ 2 → c 24 ≠ 1 → c 48 ≠ 0 → c 47 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k303 a0 hu
   let p2:=nn (fun hu=>k35 p1 hu a1)
   let p3:=fun hu=>k278 p2 hu
   let p4:=nn (fun hu=>k62 p0 p3 hu)
   let p5:=fun hu=>k296 hu p4
   let p6:=fun hu=>k543 hu p5 a2
   let p7:=nn (fun hu=>k579 hu p5 a2 a5)
   let p8:=nn (fun hu=>k444 hu p6 p7 a4)
   let p9:=fun hu=>k335 a0 hu
   let p10:=nn (fun hu=>k53 p9 hu p5)
   k498 p8 p10 a3
  have k611:c 27 ≠ 2 → c 24 ≠ 1 → c 48 ≠ 0 → c 47 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k579 hu a0 a1 a4)
   let p1:=fun hu=>k515 p0 hu a0 a1 a4
   let p2:=fun hu=>k543 hu a0 a1
   let p3:=nn (fun hu=>k50 hu p1 p2)
   let p4:=fun hu=>k218 hu p3
   let p5:=nn (fun hu=>k47 p4 a1 hu)
   let p6:=nn (fun hu=>k444 hu p2 p0 a3)
   let p7:=fun hu=>k200 p6 hu
   let p8:=nn (fun hu=>k87 a2 p7 hu)
   k244 p5 p8
  have k612:c 53 = 0 → c 2 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k608 hu a1 a2 a3
   let p1:=nn (fun hu=>k609 hu a0 a1 a2 a3)
   let p2:=fun hu=>k310 p1 hu
   let p3:=fun hu=>k470 hu p0 a3 p2
   let p4:=fun hu=>k589 hu p3 a2 a3
   let p5:=fun hu=>k361 hu
   let p6:=fun hu=>k226 a1 hu
   let p7:=nn (fun hu=>k40 p5 hu p6)
   let p8:=fun hu=>k203 p7 hu
   let p9:=nn (fun hu=>k611 hu p4 p3 p8 a3)
   let p10:=fun hu=>k294 hu p9
   let p11:=nn (fun hu=>k47 hu p4 p10)
   let p12:=fun hu=>k125 hu p11
   let p13:=nn (fun hu=>k13 p12 hu a2)
   let p14:=fun hu=>k209 p13 hu
   let p15:=fun hu=>k337 hu p9
   let p16:=nn (fun hu=>k16 hu p14 p15)
   let p17:=fun hu=>k112 hu a0
   let p18:=nn (fun hu=>k590 p9 hu p4)
   let p19:=fun hu=>k211 hu a0
   let p20:=nn (fun hu=>k588 p4 p18 p19 hu a1 a2)
   let p21:=fun hu=>k137 p20 hu
   let p22:=nn (fun hu=>k95 p17 p21 hu)
   let p23:=fun hu=>k149 hu p22
   k610 p16 p23 p4 p3 p8 a3
  have k613:c 53 = 1 → c 5 ≠ 1 → c 30 ≠ 2 → c 9 ≠ 2 → c 14 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k256 hu a0
   let p1:=nn (fun hu=>k58 hu p0 a2)
   let p2:=fun hu=>k259 hu p1
   let p3:=nn (fun hu=>k8 p2 a1 hu)
   let p4:=nn (fun hu=>k433 p3 a4 hu)
   let p5:=fun hu=>k449 hu p4 a3 a5
   let p6:=nn (fun hu=>k593 a0 p5 hu a2)
   let p7:=fun hu=>k350 p1 hu
   let p8:=nn (fun hu=>k440 p4 a3 hu p7)
   k287 p6 p8
  have k614:c 28 = 1 → c 9 ≠ 2 → c 36 ≠ 1 → c 51 ≠ 2 → c 53 ≠ 0 → c 14 ≠ 2 → c 21 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k140 hu a0
   let p1:=fun hu=>k137 a0 hu
   let p2:=nn (fun hu=>k95 hu p1 a3)
   let p3:=fun hu=>k343 hu p2
   let p4:=nn (fun hu=>k65 p3 a2 hu)
   let p5:=fun hu=>k155 hu p4
   let p6:=fun hu=>k439 hu a2 p5
   let p7:=fun hu=>k613 hu p6 p5 a1 a5 a7
   let p8:=nn (fun hu=>k100 a4 p7 hu)
   let p9:=fun hu=>k213 hu p8
   let p10:=nn (fun hu=>k21 hu p0 p9)
   let p11:=fun hu=>k205 p10 hu
   let p12:=nn (fun hu=>k41 p11 hu a6)
   let p13:=fun hu=>k298 p12 hu
   let p14:=fun hu=>k198 hu p8
   let p15:=nn (fun hu=>k92 hu p13 p14)
   let p16:=fun hu=>k471 p15 a1 hu a7 p5
   let p17:=nn (fun hu=>k8 p16 p6 hu)
   let p18:=fun hu=>k449 p15 hu a1 a7
   k433 p17 a5 p18
  have k615:c 53 = 1 → c 9 ≠ 2 → c 36 ≠ 1 → c 51 ≠ 2 → c 14 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k113 hu a0
   let p1:=nn (fun hu=>k95 hu p0 a3)
   let p2:=fun hu=>k343 hu p1
   let p3:=nn (fun hu=>k65 p2 a2 hu)
   let p4:=fun hu=>k155 hu p3
   let p5:=fun hu=>k439 hu a2 p4
   k613 a0 p5 p4 a1 a4 a5
  have k616:c 9 ≠ 2 → c 36 ≠ 1 → c 51 ≠ 2 → c 26 = 2 → c 24 ≠ 1 → c 53 ≠ 0 → c 14 ≠ 2 → c 2 = 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k165 a7 hu
   let p1:=fun hu=>k111 a7 hu
   let p2:=fun hu=>k614 hu a0 a1 a2 a5 a6 p0 p1
   let p3:=nn (fun hu=>k588 a4 a3 hu p2 a7 a8)
   let p4:=fun hu=>k205 p3 hu
   let p5:=fun hu=>k615 hu a0 a1 a2 a6 p1
   let p6:=nn (fun hu=>k100 a5 p5 hu)
   let p7:=nn (fun hu=>k468 hu p2 a7 p6)
   let p8:=fun hu=>k257 hu p6
   let p9:=fun hu=>k471 hu a0 p7 p1 p8
   let p10:=fun hu=>k198 hu p6
   let p11:=nn (fun hu=>k92 p9 hu p10)
   let p12:=fun hu=>k298 hu p11
   k41 p4 p12 p0
  have k617:c 48 ≠ 0 → c 2 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k589 hu a0 a2 a3
   let p2:=fun hu=>k361 hu
   let p3:=fun hu=>k226 a1 hu
   let p4:=nn (fun hu=>k40 p2 hu p3)
   let p5:=fun hu=>k203 p4 hu
   let p6:=nn (fun hu=>k611 hu p1 a0 p5 a3)
   let p7:=fun hu=>k296 p6 hu
   let p8:=nn (fun hu=>k62 p0 hu p7)
   let p9:=fun hu=>k278 hu p8
   let p10:=fun hu=>k294 hu p6
   let p11:=nn (fun hu=>k47 hu p1 p10)
   let p12:=fun hu=>k125 hu p11
   let p13:=nn (fun hu=>k13 p12 hu a2)
   let p14:=fun hu=>k209 p13 hu
   let p15:=fun hu=>k337 hu p6
   let p16:=nn (fun hu=>k16 hu p14 p15)
   let p17:=nn (fun hu=>k610 p16 hu p1 a0 p5 a3)
   let p18:=fun hu=>k149 p17 hu
   let p19:=fun hu=>k434 hu p9 p18
   let p20:=nn (fun hu=>k590 p6 hu p1)
   let p21:=fun hu=>k612 hu a1 a2 a3
   let p22:=fun hu=>k608 hu a1 a2 a3
   let p23:=nn (fun hu=>k616 hu p19 p18 p20 p1 p21 p22 a1 a2)
   let p24:=fun hu=>k19 hu p23
   let p25:=fun hu=>k152 p23 hu
   let p26:=fun hu=>k591 hu p24 p25 a1 a2 a3
   let p27:=nn (fun hu=>k95 hu p26 p18)
   let p28:=fun hu=>k343 hu p27
   let p29:=nn (fun hu=>k65 p28 p19 hu)
   let p30:=fun hu=>k155 hu p29
   let p31:=fun hu=>k249 hu p23
   let p32:=fun hu=>k598 hu p30 p21 p20 p24 p31 a1
   let p33:=fun hu=>k172 p23 hu
   let p34:=nn (fun hu=>k44 hu p32 p33)
   let p35:=fun hu=>k283 hu p34
   let p36:=fun hu=>k315 hu p20
   let p37:=nn (fun hu=>k31 p35 hu p36)
   let p38:=fun hu=>k200 p37 hu
   let p39:=fun hu=>k102 p34 hu
   let p40:=nn (fun hu=>k443 p25 p22 hu)
   let p41:=fun hu=>k309 p40 hu
   let p42:=nn (fun hu=>k98 p39 p41 hu)
   let p43:=fun hu=>k333 hu p42
   k87 a0 p38 p43
  have k618:c 2 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k617 hu a0 a1 a2)
   let p1:=fun hu=>k242 hu p0
   let p2:=fun hu=>k199 hu p0
   let p3:=fun hu=>k608 hu a0 a1 a2
   let p4:=nn (fun hu=>k470 p0 p3 a2 hu)
   let p5:=fun hu=>k310 hu p4
   let p6:=nn (fun hu=>k443 p5 p3 hu)
   let p7:=fun hu=>k151 hu p6
   let p8:=fun hu=>k104 hu p4
   let p9:=nn (fun hu=>k386 a0 p2 p7 hu p8)
   let p10:=fun hu=>k281 p9 hu
   let p11:=fun hu=>k361 hu
   let p12:=fun hu=>k226 a0 hu
   let p13:=nn (fun hu=>k40 p11 hu p12)
   let p14:=fun hu=>k203 p13 hu
   let p15:=fun hu=>k430 hu p2 p7 p8 p10 p14
   let p16:=nn (fun hu=>k18 p15 p7 hu)
   let p17:=fun hu=>k340 p16 hu
   let p18:=nn (fun hu=>k79 hu p10 p17)
   let p19:=fun hu=>k286 hu p18
   let p20:=fun hu=>k612 hu a0 a1 a2
   let p21:=fun hu=>k601 hu p19 p16 p20
   let p22:=fun hu=>k424 p4 hu
   let p23:=nn (fun hu=>k100 p20 hu p22)
   let p24:=fun hu=>k256 hu p23
   let p25:=nn (fun hu=>k572 p16 hu p24 p19)
   let p26:=fun hu=>k68 hu p25
   let p27:=fun hu=>k113 hu p23
   let p28:=nn (fun hu=>k600 p21 p26 p20 hu p27 p7 a0 a1 a2)
   let p29:=fun hu=>k126 p28 hu
   let p30:=nn (fun hu=>k47 p1 p29 hu)
   let p31:=nn (fun hu=>k95 hu p27 p21)
   let p32:=fun hu=>k147 hu p31
   let p33:=fun hu=>k459 hu p26 p21
   let p34:=nn (fun hu=>k35 p32 p33 hu)
   let p35:=fun hu=>k209 p28 hu
   let p36:=nn (fun hu=>k510 p34 p35 hu)
   let p37:=nn (fun hu=>k590 p36 hu p29)
   k220 p30 p37
  have k619:c 24 ≠ 1 → c 24 ≠ 0 → c 22 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k47 a1 a0 hu)
   let p1:=fun hu=>k294 p0 hu
   k579 a2 p1 a0 a3
  have k620:c 48 = 0 → c 8 ≠ 2 → c 51 ≠ 2 → c 22 ≠ 2 → c 53 ≠ 0 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k242 hu a0
   let p1:=nn (fun hu=>k619 hu p0 a3 a7)
   let p2:=fun hu=>k88 a0 hu
   let p3:=nn (fun hu=>k398 p1 hu a7 p2)
   let p4:=fun hu=>k289 p3 hu
   let p5:=fun hu=>k126 hu p1
   let p6:=fun hu=>k423 hu a1 p4 p5
   let p7:=nn (fun hu=>k470 a0 a5 a7 hu)
   let p8:=fun hu=>k424 p7 hu
   let p9:=nn (fun hu=>k100 a4 hu p8)
   let p10:=fun hu=>k212 hu p9
   let p11:=fun hu=>k516 hu p10 p4 a6 a7
   let p12:=nn (fun hu=>k54 hu p6 p11)
   let p13:=fun hu=>k113 hu p9
   let p14:=nn (fun hu=>k95 hu p13 a2)
   k136 p12 p14
  have k621:c 22 = 1 → c 26 = 2 → c 42 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=fun hu=>k284 hu a0
   let p2:=nn (fun hu=>k378 a1 hu p1)
   let p3:=fun hu=>k187 p2 hu
   let p4:=nn (fun hu=>k74 hu p0 p3)
   let p5:=fun hu=>k324 p4 hu
   let p6:=nn (fun hu=>k79 p5 hu a2)
   let p7:=fun hu=>k356 hu
   let p8:=fun hu=>k269 hu p2
   let p9:=nn (fun hu=>k12 p7 hu p8)
   let p10:=fun hu=>k245 p9 hu
   let p11:=nn (fun hu=>k490 p6 p10 hu p3)
   let p12:=fun hu=>k109 hu p11
   let p13:=fun hu=>k361 hu
   let p14:=fun hu=>k182 p4 hu
   let p15:=nn (fun hu=>k86 p14 p10 hu)
   let p16:=fun hu=>k204 hu p15
   let p17:=nn (fun hu=>k40 p13 hu p16)
   let p18:=fun hu=>k225 hu p17
   k4 p12 p18 a3
  have k622:c 48 ≠ 0 → c 9 = 2 → c 52 ≠ 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k172 a1 hu
   let p1:=fun hu=>k589 hu a0 a3 a4
   let p2:=nn (fun hu=>k579 p0 hu p1 a4)
   let p3:=nn (fun hu=>k590 p2 hu p1)
   let p4:=fun hu=>k340 a1 hu
   let p5:=fun hu=>k618 hu a3 a4
   let p6:=fun hu=>k621 hu p3 p4 p5
   let p7:=nn (fun hu=>k44 hu p6 p0)
   let p8:=fun hu=>k283 hu p7
   let p9:=fun hu=>k315 hu p3
   let p10:=nn (fun hu=>k31 p8 hu p9)
   let p11:=fun hu=>k200 p10 hu
   let p12:=fun hu=>k102 p7 hu
   let p13:=nn (fun hu=>k98 p12 a2 hu)
   let p14:=fun hu=>k333 hu p13
   k87 a0 p11 p14
  have k623:c 51 ≠ 2 → c 48 = 0 → c 22 ≠ 2 → c 36 ≠ 1 → c 53 ≠ 0 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k459 hu a3 a0
   let p1:=nn (fun hu=>k620 a1 hu a0 a2 a4 a5 a6 a7)
   let p2:=fun hu=>k305 p1 hu
   let p3:=nn (fun hu=>k35 hu p0 p2)
   let p4:=fun hu=>k147 p3 hu
   let p5:=nn (fun hu=>k470 a1 a5 a7 hu)
   let p6:=fun hu=>k424 p5 hu
   let p7:=nn (fun hu=>k100 a4 hu p6)
   let p8:=fun hu=>k113 hu p7
   k95 p4 p8 a0
  have k624:c 9 = 2 → c 36 ≠ 1 → c 52 ≠ 1 → c 53 ≠ 0 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k622 hu a0 a2 a5 a6)
   let p1:=fun hu=>k172 a0 hu
   let p2:=nn (fun hu=>k623 hu p0 p1 a1 a3 a4 a5 a6)
   let p3:=nn (fun hu=>k601 p2 hu a0 a3)
   let p4:=fun hu=>k286 p3 hu
   let p5:=fun hu=>k340 a0 hu
   let p6:=nn (fun hu=>k79 p4 hu p5)
   let p7:=fun hu=>k281 hu p6
   let p8:=fun hu=>k228 p3 hu
   let p9:=fun hu=>k114 p2 hu
   let p10:=nn (fun hu=>k100 a3 hu p9)
   let p11:=fun hu=>k197 hu p10
   let p12:=nn (fun hu=>k92 p8 p11 hu)
   let p13:=fun hu=>k274 hu p12
   let p14:=nn (fun hu=>k76 hu p7 p13)
   let p15:=fun hu=>k109 hu p14
   let p16:=fun hu=>k618 hu a5 a6
   let p17:=nn (fun hu=>k4 p15 hu p16)
   let p18:=fun hu=>k570 p8 hu p16 p7 p9
   let p19:=fun hu=>k212 hu p10
   let p20:=nn (fun hu=>k21 p18 p19 hu)
   let p21:=nn (fun hu=>k584 p16 hu p20 a5 a6)
   k164 p17 p21
  have k625:c 42 = 1 → c 37 ≠ 2 → c 53 = 1 → c 31 ≠ 2 → c 53 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k281 hu a0
   let p1:=fun hu=>k287 hu a0
   let p2:=nn (fun hu=>k69 hu p1 a1)
   let p3:=fun hu=>k228 p2 hu
   let p4:=fun hu=>k197 hu a2
   let p5:=nn (fun hu=>k92 p3 p4 hu)
   let p6:=fun hu=>k274 hu p5
   let p7:=nn (fun hu=>k76 hu p0 p6)
   let p8:=fun hu=>k130 p7 hu
   let p9:=fun hu=>k512 a2 p3 a4 hu
   let p10:=fun hu=>k394 hu a3 p9
   let p11:=nn (fun hu=>k74 p10 a5 hu)
   let p12:=fun hu=>k184 p11 hu
   k86 p8 p9 p12
  have k626:c 48 = 0 → c 22 ≠ 2 → c 9 ≠ 2 → c 36 ≠ 1 → c 9 ≠ 1 → c 53 ≠ 0 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k470 a0 a6 a8 hu)
   let p1:=fun hu=>k310 hu p0
   let p2:=fun hu=>k400 hu p1
   let p3:=nn (fun hu=>k27 hu p2 a6)
   let p4:=nn (fun hu=>k623 hu a0 a1 a3 a5 a6 a7 a8)
   let p5:=fun hu=>k114 p4 hu
   let p6:=nn (fun hu=>k100 a5 hu p5)
   let p7:=nn (fun hu=>k18 hu a4 a2)
   let p8:=fun hu=>k199 hu a0
   let p9:=fun hu=>k338 p7 hu
   let p10:=fun hu=>k345 hu p4
   let p11:=fun hu=>k256 hu p6
   let p12:=fun hu=>k517 hu p9 a2 p10 p11
   let p13:=fun hu=>k170 p7 hu
   let p14:=nn (fun hu=>k44 p13 hu a1)
   let p15:=fun hu=>k284 hu p14
   let p16:=nn (fun hu=>k31 p8 p15 hu)
   let p17:=fun hu=>k117 p16 hu
   let p18:=fun hu=>k370 hu p9 a4 a1
   let p19:=fun hu=>k625 hu p12 p6 p17 p5 p18
   let p20:=nn (fun hu=>k430 p7 p8 a4 a1 p19 hu)
   let p21:=nn (fun hu=>k512 p6 hu p5 p20)
   let p22:=fun hu=>k272 hu p21
   let p23:=fun hu=>k228 hu p21
   let p24:=fun hu=>k315 p16 hu
   let p25:=nn (fun hu=>k399 p3 p22 hu p23 p24 p0)
   k440 p25 a2 p19 p23
  have k627:c 22 ≠ 2 → c 9 ≠ 2 → c 36 ≠ 1 → c 9 ≠ 1 → c 53 ≠ 0 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k18 hu a3 a1)
   let p1:=fun hu=>k247 hu p0
   let p2:=fun hu=>k170 p0 hu
   let p3:=nn (fun hu=>k44 p2 hu a0)
   let p4:=fun hu=>k626 hu a0 a1 a2 a3 a4 a5 a6 a7
   let p5:=fun hu=>k589 hu p4 a6 a7
   let p6:=nn (fun hu=>k579 a0 hu p5 a7)
   let p7:=nn (fun hu=>k590 p6 hu p5)
   let p8:=fun hu=>k618 hu a6 a7
   let p9:=nn (fun hu=>k621 p3 p7 hu p8)
   let p10:=fun hu=>k82 hu p9
   let p11:=fun hu=>k338 p0 hu
   let p12:=fun hu=>k370 hu p11 a3 a0
   let p13:=fun hu=>k326 hu p9
   let p14:=nn (fun hu=>k74 hu p12 p13)
   let p15:=fun hu=>k182 p14 hu
   let p16:=fun hu=>k356 hu
   let p17:=fun hu=>k284 hu p3
   let p18:=nn (fun hu=>k378 p7 hu p17)
   let p19:=fun hu=>k269 hu p18
   let p20:=nn (fun hu=>k12 p16 hu p19)
   let p21:=fun hu=>k245 p20 hu
   let p22:=nn (fun hu=>k86 p15 p21 hu)
   let p23:=fun hu=>k361 hu
   let p24:=fun hu=>k204 hu p22
   let p25:=nn (fun hu=>k40 p23 hu p24)
   let p26:=fun hu=>k225 hu p25
   let p27:=nn (fun hu=>k4 hu p26 p8)
   let p28:=fun hu=>k163 p27 hu
   let p29:=fun hu=>k414 hu p22 p28
   let p30:=nn (fun hu=>k619 p5 hu a0 a7)
   let p31:=fun hu=>k125 hu p30
   let p32:=nn (fun hu=>k13 p31 hu a6)
   let p33:=fun hu=>k209 p32 hu
   let p34:=fun hu=>k337 hu p6
   let p35:=nn (fun hu=>k16 hu p33 p34)
   let p36:=fun hu=>k303 p35 hu
   let p37:=fun hu=>k357 hu
   let p38:=fun hu=>k296 p6 hu
   let p39:=nn (fun hu=>k62 p37 hu p38)
   let p40:=fun hu=>k278 hu p39
   let p41:=nn (fun hu=>k35 p36 p40 hu)
   let p42:=fun hu=>k149 p41 hu
   let p43:=fun hu=>k282 hu p9
   let p44:=fun hu=>k615 hu a1 a2 p42 a5 p43
   let p45:=nn (fun hu=>k100 a4 p44 hu)
   let p46:=fun hu=>k198 hu p45
   let p47:=nn (fun hu=>k92 hu p29 p46)
   let p48:=fun hu=>k228 hu p47
   let p49:=fun hu=>k440 hu a1 p10 p48
   let p50:=nn (fun hu=>k5 p1 p49 hu)
   let p51:=fun hu=>k257 hu p45
   let p52:=fun hu=>k471 p47 a1 hu p43 p51
   let p53:=fun hu=>k439 hu a2 p51
   let p54:=nn (fun hu=>k8 p52 p53 hu)
   k320 p50 p54
  have k628:c 50 = 0 → c 5 ≠ 1 → c 30 ≠ 2 → c 41 ≠ 2 → c 9 ≠ 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k471 a0 a4 hu a3 a2
   let p1:=nn (fun hu=>k8 p0 a1 hu)
   let p2:=fun hu=>k449 a0 hu a4 a3
   k433 p1 a5 p2
  have k629:c 53 = 2 → c 41 ≠ 2 → c 24 ≠ 1 → c 22 = 2 → c 9 ≠ 2 → c 36 ≠ 1 → c 9 ≠ 1 → c 53 ≠ 0 → c 14 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k257 hu a0
   let p1:=fun hu=>k439 hu a5 p0
   let p2:=fun hu=>k628 hu p1 p0 a1 a4 a8
   let p3:=fun hu=>k198 hu a0
   let p4:=nn (fun hu=>k92 p2 hu p3)
   let p5:=fun hu=>k273 hu p4
   let p6:=nn (fun hu=>k76 hu p5 a1)
   let p7:=fun hu=>k130 p6 hu
   let p8:=nn (fun hu=>k497 hu a3 a9 a0)
   let p9:=fun hu=>k114 hu a0
   let p10:=nn (fun hu=>k614 p8 a4 a5 p9 a7 a8 hu a1)
   let p11:=fun hu=>k42 hu p10
   let p12:=fun hu=>k414 p4 hu p11
   let p13:=nn (fun hu=>k86 p7 hu p12)
   let p14:=fun hu=>k183 hu p13
   let p15:=fun hu=>k175 a3 hu
   let p16:=nn (fun hu=>k74 hu p14 p15)
   let p17:=fun hu=>k185 hu p16
   let p18:=fun hu=>k362 hu
   let p19:=fun hu=>k459 hu a5 p9
   let p20:=nn (fun hu=>k555 p19 a0 a6 hu a2 a9)
   let p21:=nn (fun hu=>k590 p20 hu a2)
   let p22:=fun hu=>k263 p21 hu
   let p23:=nn (fun hu=>k73 p18 hu p22)
   let p24:=fun hu=>k123 hu p23
   let p25:=fun hu=>k356 hu
   let p26:=fun hu=>k245 hu p13
   let p27:=nn (fun hu=>k12 p25 p26 hu)
   let p28:=fun hu=>k269 p27 hu
   k60 p17 p24 p28
  have k630:c 41 ≠ 2 → c 9 ≠ 2 → c 36 ≠ 1 → c 9 ≠ 1 → c 53 ≠ 0 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k357 hu
   let p1:=nn (fun hu=>k627 hu a1 a2 a3 a4 a5 a6 a7)
   let p2:=fun hu=>k104 p1 hu
   let p3:=fun hu=>k470 hu a5 a7 p2
   let p4:=fun hu=>k589 hu p3 a6 a7
   let p5:=fun hu=>k629 hu a0 p4 p1 a1 a2 a3 a4 a5 a7
   let p6:=nn (fun hu=>k100 a4 hu p5)
   let p7:=fun hu=>k256 hu p6
   let p8:=nn (fun hu=>k582 p7 hu p4 a7)
   let p9:=fun hu=>k296 p8 hu
   let p10:=nn (fun hu=>k62 p0 hu p9)
   let p11:=fun hu=>k278 hu p10
   let p12:=nn (fun hu=>k615 p6 a1 a2 hu a5 a0)
   let p13:=fun hu=>k149 hu p12
   let p14:=nn (fun hu=>k35 hu p11 p13)
   let p15:=fun hu=>k303 hu p14
   let p16:=nn (fun hu=>k590 p8 hu p4)
   let p17:=fun hu=>k220 hu p16
   let p18:=nn (fun hu=>k47 hu p4 p17)
   let p19:=fun hu=>k125 hu p18
   let p20:=nn (fun hu=>k13 p19 hu a6)
   let p21:=fun hu=>k209 p20 hu
   let p22:=fun hu=>k337 hu p8
   k16 p15 p21 p22
  have k631:c 36 ≠ 1 → c 49 = 1 → c 53 ≠ 0 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k151 hu a1
   let p1:=fun hu=>k309 a1 hu
   let p2:=fun hu=>k624 hu a0 p1 a2 a3 a4 a5
   let p3:=nn (fun hu=>k18 hu p0 p2)
   let p4:=fun hu=>k338 p3 hu
   let p5:=nn (fun hu=>k630 hu p2 a0 p0 a2 a3 a4 a5)
   let p6:=fun hu=>k282 p5 hu
   let p7:=nn (fun hu=>k79 p4 hu p6)
   let p8:=fun hu=>k325 hu p7
   let p9:=nn (fun hu=>k627 hu p2 a0 p0 a2 a3 a4 a5)
   let p10:=fun hu=>k175 p9 hu
   let p11:=nn (fun hu=>k74 hu p8 p10)
   let p12:=fun hu=>k185 hu p11
   let p13:=fun hu=>k356 hu
   let p14:=fun hu=>k78 hu p5
   let p15:=nn (fun hu=>k490 p7 hu p14 p10)
   let p16:=fun hu=>k245 hu p15
   let p17:=nn (fun hu=>k12 p13 p16 hu)
   let p18:=fun hu=>k269 p17 hu
   let p19:=nn (fun hu=>k60 p12 hu p18)
   let p20:=fun hu=>k116 hu p19
   let p21:=fun hu=>k285 hu p9
   let p22:=nn (fun hu=>k31 hu p20 p21)
   let p23:=fun hu=>k313 p22 hu
   let p24:=fun hu=>k378 hu p18 p20
   let p25:=fun hu=>k104 p9 hu
   let p26:=fun hu=>k470 hu a3 a5 p25
   let p27:=fun hu=>k589 hu p26 a4 a5
   let p28:=fun hu=>k590 hu p24 p27
   let p29:=fun hu=>k515 p9 hu p28 p27 a5
   k50 p23 p29 p24
  have k632:c 42 = 1 → c 37 ≠ 2 → c 30 ≠ 1 → c 53 ≠ 0 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k287 hu a0
   let p1:=nn (fun hu=>k69 hu p0 a1)
   let p2:=fun hu=>k350 hu p1
   let p3:=nn (fun hu=>k58 p2 a2 hu)
   let p4:=fun hu=>k257 p3 hu
   let p5:=nn (fun hu=>k100 a3 hu p4)
   let p6:=fun hu=>k228 p1 hu
   let p7:=fun hu=>k512 p5 p6 p4 hu
   let p8:=fun hu=>k325 hu a0
   let p9:=nn (fun hu=>k625 a0 a1 p5 hu p4 p8)
   let p10:=fun hu=>k187 p9 hu
   let p11:=nn (fun hu=>k490 a0 p7 hu p10)
   let p12:=fun hu=>k109 hu p11
   let p13:=fun hu=>k618 hu a4 a5
   let p14:=fun hu=>k281 hu a0
   let p15:=fun hu=>k570 p6 hu p13 p14 p4
   let p16:=fun hu=>k212 hu p5
   let p17:=nn (fun hu=>k21 p15 p16 hu)
   let p18:=nn (fun hu=>k584 p13 hu p17 a4 a5)
   let p19:=fun hu=>k164 hu p18
   k4 p12 p19 p13
  have k633:c 48 ≠ 0 → c 47 ≠ 1 → c 36 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k589 hu a0 a3 a4
   let p1:=nn (fun hu=>k611 hu p0 a0 a1 a4)
   let p2:=fun hu=>k294 hu p1
   let p3:=nn (fun hu=>k47 hu p0 p2)
   let p4:=fun hu=>k125 hu p3
   let p5:=fun hu=>k364 hu
   let p6:=fun hu=>k306 a2 hu
   let p7:=nn (fun hu=>k84 p5 p6 hu)
   let p8:=fun hu=>k122 hu p7
   let p9:=fun hu=>k610 hu p8 p0 a0 a1 a4
   let p10:=fun hu=>k337 hu p1
   let p11:=nn (fun hu=>k16 p9 hu p10)
   let p12:=fun hu=>k209 hu p11
   k13 p4 p12 a3
  have k634:c 47 ≠ 1 → c 42 ≠ 1 → c 9 = 0 → c 36 = 1 → c 9 ≠ 1 → c 49 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k633 hu a0 a3 a6 a7)
   let p1:=fun hu=>k199 hu p0
   let p2:=nn (fun hu=>k430 a2 p1 a4 hu a1 a0)
   let p3:=fun hu=>k331 p0 hu
   k585 p2 a4 p3 a5
  have k635:c 53 ≠ 2 → c 50 ≠ 0 → c 47 = 1 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k100 a3 hu a0)
   k512 p0 a1 a0 a2
  have k636:c 9 ≠ 2 → c 36 = 1 → c 9 ≠ 1 → c 49 ≠ 2 → c 53 ≠ 0 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k154 hu a1
   let p1:=nn (fun hu=>k18 hu a2 a0)
   let p2:=fun hu=>k338 p1 hu
   let p3:=fun hu=>k68 a1 hu
   let p4:=fun hu=>k517 hu p2 a0 p3 p0
   let p5:=fun hu=>k632 hu p4 p0 a4 a5 a6
   let p6:=nn (fun hu=>k634 hu p5 p1 a1 a2 a3 a5 a6)
   let p7:=fun hu=>k131 hu p6
   let p8:=nn (fun hu=>k79 p2 p5 hu)
   let p9:=fun hu=>k282 hu p8
   let p10:=nn (fun hu=>k76 hu p7 p9)
   let p11:=fun hu=>k272 p10 hu
   let p12:=nn (fun hu=>k635 hu p11 p6 a4)
   let p13:=fun hu=>k257 hu p12
   let p14:=nn (fun hu=>k58 hu p0 p13)
   let p15:=fun hu=>k350 p14 hu
   let p16:=fun hu=>k198 hu p12
   let p17:=nn (fun hu=>k92 p11 hu p16)
   let p18:=fun hu=>k229 hu p17
   k69 p15 p18 p4
  have k637:c 49 ≠ 2 → c 53 ≠ 0 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k443 a0 a2 hu)
   let p1:=nn (fun hu=>k631 hu p0 a1 a2 a3 a4)
   let p2:=fun hu=>k151 hu p0
   let p3:=nn (fun hu=>k636 hu p1 p2 a0 a1 a3 a4)
   let p4:=fun hu=>k68 p1 hu
   let p5:=fun hu=>k154 hu p1
   let p6:=nn (fun hu=>k572 p3 p4 p5 hu)
   let p7:=fun hu=>k286 p6 hu
   let p8:=fun hu=>k71 p6 hu
   let p9:=fun hu=>k632 hu p8 p5 a1 a3 a4
   let p10:=fun hu=>k340 p3 hu
   k79 p7 p9 p10
  have k638:c 36 = 1 → c 24 ≠ 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k154 hu a0
   let p2:=nn (fun hu=>k582 p1 hu a1 a3)
   let p3:=fun hu=>k296 p2 hu
   let p4:=nn (fun hu=>k62 p0 hu p3)
   let p5:=fun hu=>k278 hu p4
   let p6:=fun hu=>k364 hu
   let p7:=fun hu=>k306 a0 hu
   let p8:=nn (fun hu=>k84 p6 p7 hu)
   let p9:=fun hu=>k122 hu p8
   let p10:=nn (fun hu=>k35 hu p5 p9)
   let p11:=fun hu=>k303 hu p10
   let p12:=nn (fun hu=>k590 p2 hu a1)
   let p13:=fun hu=>k220 hu p12
   let p14:=nn (fun hu=>k47 hu a1 p13)
   let p15:=fun hu=>k125 hu p14
   let p16:=nn (fun hu=>k13 p15 hu a2)
   let p17:=fun hu=>k209 p16 hu
   let p18:=fun hu=>k337 hu p2
   k16 p11 p17 p18
  have k639:c 9 ≠ 1 → c 42 ≠ 1 → c 53 ≠ 0 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k637 hu a2 a3 a4 a5)
   let p1:=fun hu=>k152 hu p0
   let p2:=fun hu=>k310 p0 hu
   let p3:=fun hu=>k470 hu a3 a5 p2
   let p4:=fun hu=>k589 hu p3 a4 a5
   let p5:=fun hu=>k638 hu p4 a4 a5
   let p6:=nn (fun hu=>k630 hu p1 p5 a0 a2 a3 a4 a5)
   let p7:=nn (fun hu=>k18 hu a0 p1)
   let p8:=fun hu=>k338 p7 hu
   let p9:=nn (fun hu=>k79 p8 a1 hu)
   k282 p6 p9
  have k640:c 36 = 0 → c 51 ≠ 2 → c 30 ≠ 1 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k343 a0 hu
   let p1:=nn (fun hu=>k95 p0 hu a1)
   let p2:=fun hu=>k113 p1 hu
   let p3:=fun hu=>k153 hu a0
   let p4:=nn (fun hu=>k58 p3 a2 hu)
   let p5:=fun hu=>k257 p4 hu
   k100 a3 p2 p5
  have k641:c 30 ≠ 1 → c 53 ≠ 0 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k356 hu
   let p1:=nn (fun hu=>k637 hu a1 a2 a3 a4)
   let p2:=fun hu=>k310 p1 hu
   let p3:=fun hu=>k470 hu a2 a4 p2
   let p4:=fun hu=>k589 hu p3 a3 a4
   let p5:=nn (fun hu=>k582 a0 hu p4 a4)
   let p6:=nn (fun hu=>k590 p5 hu p4)
   let p7:=fun hu=>k220 hu p6
   let p8:=nn (fun hu=>k47 hu p4 p7)
   let p9:=fun hu=>k125 hu p8
   let p10:=nn (fun hu=>k13 p9 hu a3)
   let p11:=fun hu=>k209 p10 hu
   let p12:=fun hu=>k337 hu p5
   let p13:=nn (fun hu=>k16 hu p11 p12)
   let p14:=fun hu=>k303 p13 hu
   let p15:=fun hu=>k357 hu
   let p16:=fun hu=>k296 p5 hu
   let p17:=nn (fun hu=>k62 p15 hu p16)
   let p18:=fun hu=>k278 hu p17
   let p19:=nn (fun hu=>k35 p14 p18 hu)
   let p20:=fun hu=>k149 p19 hu
   let p21:=fun hu=>k640 hu p20 a0 a1
   let p22:=fun hu=>k638 hu p4 a3 a4
   let p23:=nn (fun hu=>k65 p21 p22 hu)
   let p24:=fun hu=>k155 hu p23
   let p25:=nn (fun hu=>k58 hu a0 p24)
   let p26:=fun hu=>k259 hu p25
   let p27:=fun hu=>k439 hu p22 p24
   let p28:=nn (fun hu=>k8 p26 p27 hu)
   let p29:=nn (fun hu=>k433 p28 a2 hu)
   let p30:=fun hu=>k152 hu p1
   let p31:=fun hu=>k350 p25 hu
   let p32:=nn (fun hu=>k440 p29 p30 hu p31)
   let p33:=fun hu=>k248 p29 hu
   let p34:=nn (fun hu=>k630 hu p30 p22 p33 a1 a2 a3 a4)
   let p35:=fun hu=>k78 hu p34
   let p36:=nn (fun hu=>k627 hu p30 p22 p33 a1 a2 a3 a4)
   let p37:=fun hu=>k175 p36 hu
   let p38:=nn (fun hu=>k490 p32 hu p35 p37)
   let p39:=fun hu=>k245 hu p38
   let p40:=nn (fun hu=>k12 p0 p39 hu)
   let p41:=fun hu=>k325 hu p32
   let p42:=nn (fun hu=>k74 hu p41 p37)
   let p43:=fun hu=>k185 hu p42
   let p44:=fun hu=>k362 hu
   let p45:=fun hu=>k263 p6 hu
   let p46:=nn (fun hu=>k73 p44 hu p45)
   let p47:=fun hu=>k123 hu p46
   let p48:=nn (fun hu=>k60 p43 p47 hu)
   k269 p40 p48
  have k642:c 42 = 1 → c 53 ≠ 0 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k325 hu a0
   let p1:=nn (fun hu=>k637 hu a1 a2 a3 a4)
   let p2:=fun hu=>k152 hu p1
   let p3:=nn (fun hu=>k641 hu a1 a2 a3 a4)
   let p4:=fun hu=>k154 p3 hu
   let p5:=fun hu=>k339 hu a0
   let p6:=nn (fun hu=>k627 hu p2 p4 p5 a1 a2 a3 a4)
   let p7:=fun hu=>k175 p6 hu
   let p8:=nn (fun hu=>k74 hu p0 p7)
   let p9:=fun hu=>k185 hu p8
   let p10:=fun hu=>k362 hu
   let p11:=fun hu=>k256 p3 hu
   let p12:=nn (fun hu=>k100 a1 p11 hu)
   let p13:=fun hu=>k114 hu p12
   let p14:=fun hu=>k459 hu p4 p13
   let p15:=fun hu=>k310 p1 hu
   let p16:=fun hu=>k470 hu a2 a4 p15
   let p17:=fun hu=>k589 hu p16 a3 a4
   let p18:=nn (fun hu=>k555 p14 p12 p5 hu p17 a4)
   let p19:=nn (fun hu=>k590 p18 hu p17)
   let p20:=fun hu=>k263 p19 hu
   let p21:=nn (fun hu=>k73 p10 hu p20)
   let p22:=fun hu=>k123 hu p21
   let p23:=fun hu=>k356 hu
   let p24:=nn (fun hu=>k630 hu p2 p4 p5 a1 a2 a3 a4)
   let p25:=fun hu=>k78 hu p24
   let p26:=nn (fun hu=>k490 a0 hu p25 p7)
   let p27:=fun hu=>k245 hu p26
   let p28:=nn (fun hu=>k12 p23 p27 hu)
   let p29:=fun hu=>k269 p28 hu
   k60 p9 p22 p29
  have k643:c 53 ≠ 0 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k641 hu a0 a1 a2 a3)
   let p1:=fun hu=>k260 hu p0
   let p2:=fun hu=>k642 hu a0 a1 a2 a3
   let p3:=nn (fun hu=>k639 hu p2 a0 a1 a2 a3)
   let p4:=fun hu=>k248 hu p3
   let p5:=fun hu=>k433 hu a1 p4
   let p6:=nn (fun hu=>k8 hu p1 p5)
   let p7:=fun hu=>k59 p0 hu
   let p8:=nn (fun hu=>k435 p6 p4 hu p7)
   let p9:=fun hu=>k228 p8 hu
   let p10:=fun hu=>k256 p0 hu
   let p11:=nn (fun hu=>k100 a0 p10 hu)
   let p12:=fun hu=>k198 hu p11
   let p13:=nn (fun hu=>k92 p9 hu p12)
   let p14:=fun hu=>k273 hu p13
   let p15:=fun hu=>k286 p8 hu
   let p16:=nn (fun hu=>k79 p15 p2 hu)
   let p17:=fun hu=>k282 hu p16
   let p18:=nn (fun hu=>k76 hu p14 p17)
   let p19:=fun hu=>k130 p18 hu
   let p20:=fun hu=>k361 hu
   let p21:=fun hu=>k109 hu p18
   let p22:=fun hu=>k618 hu a2 a3
   let p23:=nn (fun hu=>k4 p21 hu p22)
   let p24:=fun hu=>k225 p23 hu
   let p25:=nn (fun hu=>k40 p20 p24 hu)
   let p26:=fun hu=>k204 p25 hu
   let p27:=nn (fun hu=>k86 p19 hu p26)
   let p28:=fun hu=>k183 hu p27
   let p29:=fun hu=>k326 hu p16
   let p30:=nn (fun hu=>k74 hu p28 p29)
   let p31:=fun hu=>k185 hu p30
   let p32:=fun hu=>k362 hu
   let p33:=fun hu=>k154 p0 hu
   let p34:=fun hu=>k114 hu p11
   let p35:=fun hu=>k459 hu p33 p34
   let p36:=nn (fun hu=>k637 hu a0 a1 a2 a3)
   let p37:=fun hu=>k310 p36 hu
   let p38:=fun hu=>k470 hu a1 a3 p37
   let p39:=fun hu=>k589 hu p38 a2 a3
   let p40:=nn (fun hu=>k581 p11 p35 hu p39 a3)
   let p41:=nn (fun hu=>k590 p40 hu p39)
   let p42:=fun hu=>k263 p41 hu
   let p43:=nn (fun hu=>k73 p32 hu p42)
   let p44:=fun hu=>k123 hu p43
   let p45:=fun hu=>k356 hu
   let p46:=fun hu=>k245 hu p27
   let p47:=nn (fun hu=>k12 p45 p46 hu)
   let p48:=fun hu=>k269 p47 hu
   k60 p31 p44 p48
  have k644:c 47 = 1 → c 41 ≠ 2 → c 24 ≠ 1 → c 42 ≠ 1 → c 36 ≠ 1 → c 53 = 0 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k618 hu a6 a7
   let p1:=fun hu=>k211 hu a5
   let p2:=fun hu=>k196 hu a5
   let p3:=fun hu=>k511 hu p2 a0
   let p4:=nn (fun hu=>k21 p1 hu p3)
   let p5:=fun hu=>k206 p4 hu
   let p6:=fun hu=>k380 hu a6 p0 a7 p5
   let p7:=fun hu=>k375 hu a6 p6 a7
   let p8:=fun hu=>k239 p4 hu
   let p9:=nn (fun hu=>k57 p6 p8 hu)
   let p10:=fun hu=>k160 hu p9
   let p11:=nn (fun hu=>k46 hu p7 p10)
   let p12:=fun hu=>k105 p11 hu
   let p13:=fun hu=>k140 p4 hu
   let p14:=nn (fun hu=>k54 p12 p13 hu)
   let p15:=fun hu=>k138 p14 hu
   let p16:=fun hu=>k459 hu a4 p15
   let p17:=fun hu=>k484 hu p10 p6 a7 p13
   let p18:=nn (fun hu=>k496 p16 p5 hu a2 p17 p0 p13 a7 p3)
   let p19:=fun hu=>k356 hu
   let p20:=fun hu=>k245 hu a0
   let p21:=nn (fun hu=>k12 p19 p20 hu)
   let p22:=fun hu=>k269 p21 hu
   let p23:=fun hu=>k183 hu a0
   let p24:=fun hu=>k131 hu a0
   let p25:=nn (fun hu=>k76 hu p24 a1)
   let p26:=fun hu=>k280 p25 hu
   let p27:=nn (fun hu=>k79 p26 a3 hu)
   let p28:=fun hu=>k326 hu p27
   let p29:=nn (fun hu=>k74 hu p23 p28)
   let p30:=fun hu=>k185 hu p29
   let p31:=nn (fun hu=>k60 p30 hu p22)
   let p32:=fun hu=>k116 hu p31
   let p33:=fun hu=>k378 hu p22 p32
   k590 p18 p33 a2
  have k645:c 41 = 0 → c 47 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k109 hu a0
   let p2:=nn (fun hu=>k4 p1 hu a2)
   let p3:=fun hu=>k225 p2 hu
   let p4:=fun hu=>k130 a0 hu
   let p5:=nn (fun hu=>k86 p4 a1 hu)
   let p6:=fun hu=>k204 hu p5
   k40 p0 p3 p6
  have k646:c 41 ≠ 2 → c 48 ≠ 0 → c 42 ≠ 1 → c 36 ≠ 1 → c 53 = 0 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k112 hu a4
   let p1:=fun hu=>k589 hu a1 a5 a6
   let p2:=fun hu=>k644 hu a0 p1 a2 a3 a4 a5 a6
   let p3:=nn (fun hu=>k611 hu p1 a1 p2 a6)
   let p4:=fun hu=>k294 hu p3
   let p5:=nn (fun hu=>k47 hu p1 p4)
   let p6:=fun hu=>k125 hu p5
   let p7:=nn (fun hu=>k13 p6 hu a5)
   let p8:=fun hu=>k209 p7 hu
   let p9:=fun hu=>k337 hu p3
   let p10:=nn (fun hu=>k16 hu p8 p9)
   let p11:=fun hu=>k300 p10 hu
   let p12:=fun hu=>k211 hu a4
   let p13:=fun hu=>k618 hu a5 a6
   let p14:=fun hu=>k645 hu p2 p13
   let p15:=nn (fun hu=>k76 p14 hu a0)
   let p16:=fun hu=>k110 hu p15
   let p17:=nn (fun hu=>k4 hu p16 p13)
   let p18:=fun hu=>k163 p17 hu
   let p19:=fun hu=>k196 hu a4
   let p20:=fun hu=>k273 p15 hu
   let p21:=nn (fun hu=>k92 p19 p20 hu)
   let p22:=fun hu=>k299 hu p21
   let p23:=nn (fun hu=>k41 p18 hu p22)
   let p24:=fun hu=>k206 hu p23
   let p25:=nn (fun hu=>k21 p12 p24 hu)
   let p26:=fun hu=>k141 p25 hu
   let p27:=nn (fun hu=>k54 p11 hu p26)
   let p28:=fun hu=>k137 p27 hu
   let p29:=nn (fun hu=>k610 p10 hu p1 a1 p2 a6)
   let p30:=fun hu=>k149 p29 hu
   k95 p0 p28 p30
  have k647:c 9 = 1 → c 42 ≠ 1 → c 36 ≠ 1 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k248 hu a0
   let p1:=fun hu=>k151 a0 hu
   let p2:=nn (fun hu=>k443 hu a3 p1)
   let p3:=fun hu=>k310 p2 hu
   let p4:=fun hu=>k470 hu a3 a5 p3
   let p5:=nn (fun hu=>k643 hu a3 a4 a5)
   let p6:=nn (fun hu=>k646 hu p4 a1 a2 p5 a4 a5)
   let p7:=fun hu=>k282 p6 hu
   let p8:=nn (fun hu=>k79 hu a1 p7)
   let p9:=fun hu=>k286 hu p8
   let p10:=fun hu=>k196 hu p5
   let p11:=fun hu=>k274 p6 hu
   let p12:=nn (fun hu=>k92 p10 hu p11)
   let p13:=fun hu=>k229 hu p12
   let p14:=nn (fun hu=>k69 p9 p13 hu)
   let p15:=fun hu=>k352 hu p14
   let p16:=fun hu=>k435 hu p0 p9 p15
   let p17:=fun hu=>k439 hu a2 p15
   let p18:=fun hu=>k433 hu a3 p0
   k8 p16 p17 p18
  have k648:c 41 = 2 → c 9 ≠ 1 → c 42 ≠ 1 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k111 hu a0
   let p1:=nn (fun hu=>k643 hu a3 a4 a5)
   let p2:=fun hu=>k196 hu p1
   let p3:=fun hu=>k274 a0 hu
   let p4:=nn (fun hu=>k92 p2 hu p3)
   let p5:=fun hu=>k298 hu p4
   let p6:=fun hu=>k380 hu a4 p0 a5 p5
   let p7:=fun hu=>k375 hu a4 p6 a5
   let p8:=fun hu=>k211 hu p1
   let p9:=fun hu=>k564 hu p5 p6 p0
   let p10:=nn (fun hu=>k21 p8 hu p9)
   let p11:=fun hu=>k140 p10 hu
   let p12:=fun hu=>k373 hu p6 p11 p9
   let p13:=nn (fun hu=>k46 hu p7 p12)
   let p14:=fun hu=>k289 hu p13
   let p15:=fun hu=>k282 a0 hu
   let p16:=nn (fun hu=>k79 hu a2 p15)
   let p17:=fun hu=>k338 hu p16
   let p18:=nn (fun hu=>k18 p17 a1 hu)
   let p19:=fun hu=>k152 p18 hu
   let p20:=nn (fun hu=>k443 p19 a3 hu)
   let p21:=fun hu=>k309 p20 hu
   let p22:=nn (fun hu=>k622 hu p18 p21 a4 a5)
   let p23:=fun hu=>k88 p22 hu
   let p24:=fun hu=>k398 hu p14 a5 p23
   let p25:=fun hu=>k242 hu p22
   let p26:=fun hu=>k172 p18 hu
   k619 p24 p25 p26 a5
  have k649:c 21 ≠ 1 → c 24 = 1 → c 48 ≠ 2 → c 11 ≠ 0 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k618 hu a4 a5
   let p1:=fun hu=>k126 hu a1
   let p2:=nn (fun hu=>k589 a1 hu a4 a5)
   let p3:=fun hu=>k167 hu p2
   let p4:=fun hu=>k380 hu a4 p0 a5 a0
   let p5:=fun hu=>k564 hu a0 p4 p0
   let p6:=nn (fun hu=>k21 a3 hu p5)
   let p7:=fun hu=>k140 p6 hu
   k383 a5 p0 p1 p3 a0 p7 p5
  have k650:c 42 ≠ 1 → c 36 ≠ 1 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k647 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k648 hu p0 a0 a2 a3 a4
   let p2:=nn (fun hu=>k643 hu a2 a3 a4)
   let p3:=nn (fun hu=>k646 p1 hu a0 a1 p2 a3 a4)
   let p4:=fun hu=>k199 hu p3
   let p5:=nn (fun hu=>k470 p3 a2 a4 hu)
   let p6:=fun hu=>k104 hu p5
   let p7:=fun hu=>k211 hu p2
   let p8:=fun hu=>k242 hu p3
   let p9:=nn (fun hu=>k619 hu p8 p6 a4)
   let p10:=fun hu=>k88 p3 hu
   let p11:=nn (fun hu=>k649 hu p9 p10 p7 a3 a4)
   let p12:=fun hu=>k206 hu p11
   let p13:=nn (fun hu=>k21 p7 p12 hu)
   let p14:=fun hu=>k196 hu p2
   let p15:=fun hu=>k511 p13 p14 hu
   let p16:=fun hu=>k430 hu p4 p0 p6 a0 p15
   let p17:=nn (fun hu=>k18 p16 p0 hu)
   let p18:=fun hu=>k340 p17 hu
   let p19:=nn (fun hu=>k79 hu a0 p18)
   let p20:=fun hu=>k286 hu p19
   let p21:=fun hu=>k310 hu p5
   let p22:=fun hu=>k400 hu p21
   let p23:=nn (fun hu=>k27 hu p22 a2)
   let p24:=fun hu=>k328 hu p23
   let p25:=fun hu=>k249 hu p17
   let p26:=nn (fun hu=>k5 p24 hu p25)
   let p27:=fun hu=>k348 p26 hu
   let p28:=fun hu=>k298 p11 hu
   let p29:=nn (fun hu=>k92 p14 p28 hu)
   let p30:=fun hu=>k230 hu p29
   k69 p20 p27 p30
  have k651:c 21 = 1 → c 41 ≠ 1 → c 50 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k164 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a3)
   let p2:=fun hu=>k109 p1 hu
   let p3:=fun hu=>k298 a0 hu
   let p4:=nn (fun hu=>k92 a2 p3 hu)
   let p5:=fun hu=>k274 hu p4
   k76 p2 a1 p5
  have k652:c 47 = 1 → c 31 ≠ 1 → c 48 ≠ 0 → c 22 ≠ 1 → c 51 = 1 → c 11 ≠ 2 → c 9 ≠ 1 → c 40 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k245 hu a0
   let p2:=nn (fun hu=>k12 p0 p1 hu)
   let p3:=fun hu=>k269 p2 hu
   let p4:=nn (fun hu=>k60 hu a1 p3)
   let p5:=fun hu=>k185 p4 hu
   let p6:=nn (fun hu=>k74 p5 a7 hu)
   let p7:=fun hu=>k175 hu p6
   let p8:=nn (fun hu=>k44 hu a3 p7)
   let p9:=fun hu=>k170 hu p8
   let p10:=nn (fun hu=>k18 p9 a6 hu)
   let p11:=fun hu=>k152 p10 hu
   let p12:=fun hu=>k102 p8 hu
   let p13:=fun hu=>k377 a0 hu a4 a5
   let p14:=nn (fun hu=>k87 a2 p13 hu)
   let p15:=fun hu=>k333 p14 hu
   let p16:=nn (fun hu=>k98 p12 hu p15)
   let p17:=fun hu=>k309 hu p16
   k443 p11 a8 p17
  have k653:c 36 ≠ 1 → c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k618 hu a2 a3
   let p1:=nn (fun hu=>k650 hu a0 a1 a2 a3)
   let p2:=fun hu=>k281 hu p1
   let p3:=nn (fun hu=>k643 hu a1 a2 a3)
   let p4:=fun hu=>k196 hu p3
   let p5:=fun hu=>k651 hu p2 p4 p0
   let p6:=fun hu=>k380 hu a2 p0 a3 p5
   let p7:=fun hu=>k375 hu a2 p6 a3
   let p8:=fun hu=>k211 hu p3
   let p9:=fun hu=>k564 hu p5 p6 p0
   let p10:=nn (fun hu=>k21 p8 hu p9)
   let p11:=fun hu=>k140 p10 hu
   let p12:=fun hu=>k373 hu p6 p11 p9
   let p13:=nn (fun hu=>k46 hu p7 p12)
   let p14:=fun hu=>k105 p13 hu
   let p15:=nn (fun hu=>k54 p14 p11 hu)
   let p16:=fun hu=>k138 p15 hu
   let p17:=fun hu=>k459 hu a0 p16
   let p18:=fun hu=>k289 hu p13
   let p19:=nn (fun hu=>k13 p18 hu a2)
   let p20:=fun hu=>k126 p19 hu
   let p21:=fun hu=>k484 hu p12 p6 a3 p11
   let p22:=nn (fun hu=>k496 p17 p5 hu p20 p21 p0 p11 a3 p9)
   let p23:=nn (fun hu=>k590 p22 hu p20)
   let p24:=fun hu=>k82 p1 hu
   let p25:=fun hu=>k621 hu p23 p24 p0
   let p26:=fun hu=>k362 hu
   let p27:=fun hu=>k263 p23 hu
   let p28:=nn (fun hu=>k73 p26 hu p27)
   let p29:=fun hu=>k123 hu p28
   let p30:=fun hu=>k220 hu p23
   let p31:=nn (fun hu=>k47 hu p20 p30)
   let p32:=fun hu=>k242 p31 hu
   let p33:=fun hu=>k112 hu p3
   let p34:=nn (fun hu=>k95 p33 hu p16)
   let p35:=fun hu=>k339 hu p1
   let p36:=fun hu=>k325 hu p1
   let p37:=fun hu=>k652 hu p29 p32 p25 p34 p9 p35 p36 a1
   let p38:=fun hu=>k645 hu p37 p0
   let p39:=nn (fun hu=>k490 p1 p37 p38 hu)
   let p40:=fun hu=>k175 hu p39
   let p41:=nn (fun hu=>k44 hu p25 p40)
   let p42:=fun hu=>k170 hu p41
   let p43:=nn (fun hu=>k18 p42 p35 hu)
   let p44:=fun hu=>k152 p43 hu
   let p45:=fun hu=>k102 p41 hu
   let p46:=nn (fun hu=>k76 p38 p2 hu)
   let p47:=fun hu=>k274 p46 hu
   let p48:=nn (fun hu=>k92 p4 hu p47)
   let p49:=fun hu=>k390 p48 p34 hu p9
   let p50:=nn (fun hu=>k98 p45 hu p49)
   let p51:=fun hu=>k309 hu p50
   k443 p44 a1 p51
  have k654:c 14 ≠ 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k653 hu a0 a1 a2)
   let p1:=nn (fun hu=>k638 p0 hu a1 a2)
   let p2:=nn (fun hu=>k589 p1 hu a1 a2)
   let p3:=fun hu=>k199 hu p2
   let p4:=nn (fun hu=>k470 p2 a0 a2 hu)
   let p5:=fun hu=>k310 hu p4
   let p6:=nn (fun hu=>k443 p5 a0 hu)
   let p7:=fun hu=>k151 hu p6
   let p8:=fun hu=>k104 hu p4
   let p9:=fun hu=>k88 p2 hu
   let p10:=nn (fun hu=>k643 hu a0 a1 a2)
   let p11:=fun hu=>k211 hu p10
   let p12:=nn (fun hu=>k649 hu p1 p9 p11 a1 a2)
   let p13:=fun hu=>k196 hu p10
   let p14:=fun hu=>k618 hu a1 a2
   let p15:=nn (fun hu=>k651 p12 hu p13 p14)
   let p16:=fun hu=>k281 p15 hu
   let p17:=fun hu=>k131 p15 hu
   let p18:=fun hu=>k430 hu p3 p7 p8 p16 p17
   let p19:=nn (fun hu=>k18 p18 p7 hu)
   let p20:=fun hu=>k68 p0 hu
   let p21:=fun hu=>k154 hu p0
   let p22:=nn (fun hu=>k572 p19 p20 p21 hu)
   let p23:=fun hu=>k340 p19 hu
   let p24:=nn (fun hu=>k79 hu p16 p23)
   k286 p22 p24
  have k655:c 0 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k2 a0 hu a1)
   k367 p0
  have k656:c 1 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k3 hu a0 a1)
   k359 p0
  have k657:c 4 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k7 a0 hu a1)
   k366 p0
  have k658:c 6 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k12 hu a0 a1)
   k356 p0
  have k659:c 10 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k20 hu a0 a1)
   k360 p0
  have k660:c 12 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k24 hu a0 a1)
   k355 p0
  have k661:c 20 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k40 hu a0 a1)
   k361 p0
  have k662:c 25 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k49 a0 hu a1)
   k353 p0
  have k663:c 32 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k62 hu a0 a1)
   k357 p0
  have k664:c 38 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k72 hu a0 a1)
   k363 p0
  have k665:c 39 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k73 hu a0 a1)
   k362 p0
  have k666:c 44 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k83 hu a0 a1)
   k358 p0
  have k667:c 37 = 1 → c 53 ≠ 2 → c 23 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k351 hu a0
   let p1:=nn (fun hu=>k654 hu a4 a5)
   let p2:=fun hu=>k348 hu a0
   let p3:=nn (fun hu=>k552 p0 a2 a4 hu a1 p1 p2 a5)
   let p4:=nn (fun hu=>k548 p0 hu a1 p1 p2)
   let p5:=fun hu=>k305 hu p4
   k423 p3 p5 a2 a3
  have k668:c 53 ≠ 2 → c 28 ≠ 2 → c 23 ≠ 0 → c 7 ≠ 1 → c 9 = 2 → c 37 ≠ 0 → c 50 ≠ 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k667 hu a0 a2 a3 a7 a8
   let p1:=nn (fun hu=>k69 a5 p0 hu)
   let p2:=fun hu=>k230 p1 hu
   let p3:=nn (fun hu=>k92 hu a6 p2)
   let p4:=fun hu=>k196 p3 hu
   let p5:=nn (fun hu=>k100 p4 hu a0)
   let p6:=fun hu=>k113 hu p5
   let p7:=fun hu=>k601 hu a5 a4 p4
   let p8:=nn (fun hu=>k95 hu p6 p7)
   let p9:=fun hu=>k136 hu p8
   let p10:=nn (fun hu=>k54 p9 hu a1)
   let p11:=fun hu=>k147 hu p8
   let p12:=fun hu=>k455 hu a4
   let p13:=fun hu=>k352 hu p1
   let p14:=fun hu=>k403 hu p12 p13
   let p15:=fun hu=>k459 hu p14 p7
   let p16:=nn (fun hu=>k35 p11 p15 hu)
   let p17:=fun hu=>k305 hu p16
   k423 p10 p17 a2 a3
  have k669:c 9 ≠ 1 → c 42 = 0 → c 48 = 0 → c 21 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k206 hu a3
   let p1:=fun hu=>k242 hu a2
   let p2:=fun hu=>k338 hu a1
   let p3:=nn (fun hu=>k18 p2 a0 hu)
   let p4:=fun hu=>k172 p3 hu
   let p5:=nn (fun hu=>k619 hu p1 p4 a5)
   let p6:=fun hu=>k88 a2 hu
   let p7:=nn (fun hu=>k398 p5 hu a5 p6)
   let p8:=fun hu=>k289 p7 hu
   let p9:=fun hu=>k516 hu p0 p8 a4 a5
   let p10:=fun hu=>k126 hu p5
   let p11:=fun hu=>k286 hu a1
   let p12:=fun hu=>k298 a3 hu
   let p13:=nn (fun hu=>k668 hu p9 p8 p10 p3 p11 p12 a4 a5)
   let p14:=fun hu=>k213 hu p13
   let p15:=nn (fun hu=>k21 hu p0 p14)
   let p16:=fun hu=>k139 p15 hu
   let p17:=nn (fun hu=>k54 p16 hu p9)
   let p18:=nn (fun hu=>k423 p17 hu p8 p10)
   let p19:=fun hu=>k301 hu p17
   let p20:=fun hu=>k238 p15 hu
   let p21:=fun hu=>k455 hu p3
   let p22:=fun hu=>k257 hu p13
   let p23:=fun hu=>k403 hu p21 p22
   let p24:=fun hu=>k114 hu p13
   let p25:=fun hu=>k459 hu p23 p24
   let p26:=nn (fun hu=>k541 p19 p20 p25 p13 hu a5)
   k337 p18 p26
  have k670:c 51 ≠ 2 → c 18 ≠ 2 → c 51 ≠ 1 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k95 hu a2 a0)
   let p1:=fun hu=>k147 hu p0
   let p2:=fun hu=>k459 hu a3 a0
   k35 p1 p2 a1
  have k671:c 28 = 1 → c 23 ≠ 0 → c 7 ≠ 1 → c 3 ≠ 1 → c 37 ≠ 0 → c 50 ≠ 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k423 a0 hu a1 a2)
   let p1:=fun hu=>k305 p0 hu
   let p2:=fun hu=>k137 a0 hu
   let p3:=nn (fun hu=>k654 hu a6 a7)
   let p4:=fun hu=>k215 hu p3
   let p5:=nn (fun hu=>k660 hu p4)
   let p6:=fun hu=>k216 hu p5
   let p7:=fun hu=>k330 hu p3
   let p8:=nn (fun hu=>k5 hu a3 p7)
   let p9:=fun hu=>k318 p8 hu
   let p10:=nn (fun hu=>k8 p9 p6 hu)
   let p11:=fun hu=>k261 p10 hu
   let p12:=fun hu=>k403 hu p6 p11
   let p13:=nn (fun hu=>k670 hu p1 p2 p12)
   let p14:=fun hu=>k114 p13 hu
   let p15:=fun hu=>k667 hu p14 a1 a2 a6 a7
   let p16:=nn (fun hu=>k69 a4 p15 hu)
   let p17:=fun hu=>k230 p16 hu
   let p18:=nn (fun hu=>k92 hu a5 p17)
   let p19:=fun hu=>k345 hu p13
   let p20:=nn (fun hu=>k519 p6 p9 p19 hu)
   let p21:=fun hu=>k256 p20 hu
   let p22:=nn (fun hu=>k100 hu p21 p14)
   k196 p18 p22
  have k672:c 24 = 1 → c 3 ≠ 1 → c 37 ≠ 0 → c 48 ≠ 2 → c 21 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k298 a4 hu
   let p1:=nn (fun hu=>k398 a0 hu a6 a3)
   let p2:=fun hu=>k289 p1 hu
   let p3:=fun hu=>k126 hu a0
   let p4:=fun hu=>k671 hu p2 p3 a1 a2 p0 a5 a6
   let p5:=fun hu=>k206 hu a4
   let p6:=fun hu=>k516 hu p5 p2 a5 a6
   let p7:=nn (fun hu=>k54 hu p4 p6)
   let p8:=fun hu=>k139 hu p7
   let p9:=nn (fun hu=>k21 p8 p5 hu)
   let p10:=fun hu=>k213 p9 hu
   let p11:=fun hu=>k667 hu p10 p2 p3 a5 a6
   let p12:=nn (fun hu=>k69 a2 p11 hu)
   let p13:=fun hu=>k230 p12 hu
   let p14:=nn (fun hu=>k92 hu p0 p13)
   let p15:=nn (fun hu=>k654 hu a5 a6)
   let p16:=nn (fun hu=>k552 hu p2 a5 p4 p10 p15 a1 a6)
   let p17:=fun hu=>k256 p16 hu
   let p18:=nn (fun hu=>k100 hu p17 p10)
   k196 p14 p18
  have k673:c 42 = 0 → c 48 = 0 → c 21 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k206 hu a2
   let p1:=nn (fun hu=>k669 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k248 hu p1
   let p3:=fun hu=>k286 hu a0
   let p4:=fun hu=>k88 a1 hu
   let p5:=fun hu=>k672 hu p2 p3 p4 a2 a3 a4
   let p6:=fun hu=>k638 hu p5 a3 a4
   let p7:=fun hu=>k298 a2 hu
   let p8:=fun hu=>k242 hu a1
   let p9:=nn (fun hu=>k47 p8 p5 hu)
   let p10:=fun hu=>k294 p9 hu
   let p11:=nn (fun hu=>k582 hu p10 p5 a4)
   let p12:=fun hu=>k351 p11 hu
   let p13:=nn (fun hu=>k69 p3 p12 hu)
   let p14:=fun hu=>k230 p13 hu
   let p15:=nn (fun hu=>k92 hu p7 p14)
   let p16:=fun hu=>k196 p15 hu
   let p17:=fun hu=>k256 p11 hu
   let p18:=nn (fun hu=>k100 p16 p17 hu)
   let p19:=fun hu=>k114 hu p18
   let p20:=fun hu=>k459 hu p6 p19
   k542 p0 p20 p18 p10 p5 a4
  have k674:c 53 = 2 → c 9 ≠ 2 → c 41 ≠ 2 → c 24 ≠ 0 → c 48 ≠ 2 → c 21 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k206 hu a5
   let p1:=nn (fun hu=>k654 hu a6 a7)
   let p2:=fun hu=>k215 hu p1
   let p3:=nn (fun hu=>k660 hu p2)
   let p4:=fun hu=>k216 hu p3
   let p5:=fun hu=>k257 hu a0
   let p6:=fun hu=>k403 hu p4 p5
   let p7:=fun hu=>k114 hu a0
   let p8:=fun hu=>k459 hu p6 p7
   let p9:=fun hu=>k298 a5 hu
   let p10:=fun hu=>k198 hu a0
   let p11:=nn (fun hu=>k92 hu p9 p10)
   let p12:=fun hu=>k449 p11 hu a1 a2
   let p13:=fun hu=>k228 hu p11
   let p14:=fun hu=>k672 hu p12 p13 a4 a5 a6 a7
   let p15:=nn (fun hu=>k47 a3 p14 hu)
   let p16:=fun hu=>k294 p15 hu
   k542 p0 p8 a0 p16 p14 a7
  have k675:c 24 ≠ 1 → c 42 ≠ 0 → c 52 ≠ 0 → c 24 ≠ 0 → c 49 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k47 a3 a0 hu)
   let p1:=fun hu=>k294 p0 hu
   let p2:=nn (fun hu=>k579 hu p1 a0 a5)
   let p3:=nn (fun hu=>k585 p2 hu a2 a4)
   let p4:=nn (fun hu=>k582 hu p1 a0 a5)
   let p5:=fun hu=>k351 p4 hu
   k418 p3 a1 p5 a4
  have k676:c 48 = 0 → c 42 ≠ 1 → c 21 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k673 hu a0 a2 a3 a4
   let p1:=nn (fun hu=>k79 p0 a1 hu)
   let p2:=fun hu=>k340 hu p1
   let p3:=fun hu=>k282 hu p1
   let p4:=fun hu=>k242 hu a0
   let p5:=fun hu=>k88 a0 hu
   let p6:=fun hu=>k674 hu p2 p3 p4 p5 a2 a3 a4
   let p7:=fun hu=>k331 a0 hu
   let p8:=nn (fun hu=>k654 hu a3 a4)
   let p9:=fun hu=>k233 p8 hu
   let p10:=nn (fun hu=>k675 hu p0 p7 p4 p9 a4)
   let p11:=nn (fun hu=>k398 p10 hu a4 p5)
   let p12:=fun hu=>k289 p11 hu
   let p13:=fun hu=>k126 hu p10
   let p14:=fun hu=>k667 hu p6 p12 p13 a3 a4
   let p15:=fun hu=>k418 hu p0 p14 p9
   let p16:=nn (fun hu=>k18 hu p15 p2)
   let p17:=fun hu=>k199 hu a0
   let p18:=fun hu=>k585 hu p15 p7 p9
   let p19:=fun hu=>k164 hu a2
   let p20:=fun hu=>k618 hu a3 a4
   let p21:=nn (fun hu=>k4 hu p19 p20)
   let p22:=fun hu=>k109 p21 hu
   let p23:=nn (fun hu=>k76 p22 hu p3)
   let p24:=fun hu=>k131 p23 hu
   k430 p16 p17 p15 p18 a1 p24
  have k677:c 24 ≠ 0 → c 24 ≠ 1 → c 48 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k47 a0 a1 hu)
   let p1:=fun hu=>k244 p0 hu
   let p2:=nn (fun hu=>k87 a2 hu p1)
   let p3:=fun hu=>k200 hu p2
   let p4:=fun hu=>k294 p0 hu
   let p5:=nn (fun hu=>k579 hu p4 a1 a3)
   let p6:=fun hu=>k285 hu p5
   let p7:=nn (fun hu=>k31 hu p3 p6)
   let p8:=fun hu=>k515 p5 hu p4 a1 a3
   let p9:=fun hu=>k220 p0 hu
   let p10:=nn (fun hu=>k50 hu p8 p9)
   k313 p7 p10
  have k678:c 22 = 2 → c 42 ≠ 1 → c 21 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k676 hu a1 a2 a3 a4
   let p1:=fun hu=>k589 hu p0 a3 a4
   let p2:=fun hu=>k638 hu p1 a3 a4
   let p3:=fun hu=>k104 a0 hu
   let p4:=fun hu=>k487 hu p0 a4 p3
   let p5:=nn (fun hu=>k654 hu a3 a4)
   let p6:=fun hu=>k233 p5 hu
   let p7:=nn (fun hu=>k89 p4 hu p6)
   let p8:=fun hu=>k151 hu p7
   let p9:=fun hu=>k172 hu a0
   let p10:=nn (fun hu=>k18 hu p8 p9)
   let p11:=fun hu=>k338 p10 hu
   let p12:=nn (fun hu=>k79 p11 a1 hu)
   let p13:=fun hu=>k282 hu p12
   let p14:=fun hu=>k646 p13 p0 a1 p2 hu a3 a4
   let p15:=fun hu=>k247 hu p10
   let p16:=fun hu=>k330 hu p5
   let p17:=nn (fun hu=>k5 p15 hu p16)
   let p18:=fun hu=>k449 hu p17 p9 p13
   let p19:=fun hu=>k298 a2 hu
   let p20:=nn (fun hu=>k92 p18 p19 hu)
   let p21:=fun hu=>k198 p20 hu
   let p22:=nn (fun hu=>k100 p14 hu p21)
   let p23:=fun hu=>k596 hu p11 p8 p16
   let p24:=nn (fun hu=>k593 p22 p18 p23 hu)
   let p25:=fun hu=>k155 p24 hu
   let p26:=nn (fun hu=>k65 hu p2 p25)
   let p27:=nn (fun hu=>k677 hu p1 p0 a4)
   let p28:=fun hu=>k125 hu p27
   let p29:=nn (fun hu=>k13 p28 hu a3)
   let p30:=fun hu=>k209 p29 hu
   let p31:=fun hu=>k618 hu a3 a4
   let p32:=nn (fun hu=>k651 a2 hu p18 p31)
   let p33:=fun hu=>k131 p32 hu
   let p34:=nn (fun hu=>k611 hu p1 p0 p33 a4)
   let p35:=fun hu=>k337 hu p34
   let p36:=nn (fun hu=>k16 hu p30 p35)
   let p37:=nn (fun hu=>k610 p36 hu p1 p0 p33 a4)
   let p38:=fun hu=>k149 p37 hu
   let p39:=fun hu=>k256 hu p22
   k640 p26 p38 p39 p14
  have k679:c 42 ≠ 0 → c 9 ≠ 1 → c 51 ≠ 2 → c 48 ≠ 0 → c 42 ≠ 1 → c 50 ≠ 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k79 a0 a4 hu)
   let p1:=fun hu=>k282 hu p0
   let p2:=fun hu=>k589 hu a3 a6 a7
   let p3:=fun hu=>k638 hu p2 a6 a7
   let p4:=fun hu=>k646 p1 a3 a4 p3 hu a6 a7
   let p5:=nn (fun hu=>k654 hu a6 a7)
   let p6:=fun hu=>k330 hu p5
   let p7:=fun hu=>k596 hu a0 a1 p6
   let p8:=fun hu=>k288 hu p0
   let p9:=nn (fun hu=>k69 hu p7 p8)
   let p10:=fun hu=>k228 p9 hu
   let p11:=nn (fun hu=>k92 p10 a5 hu)
   let p12:=fun hu=>k198 p11 hu
   let p13:=nn (fun hu=>k100 p4 hu p12)
   let p14:=nn (fun hu=>k593 p13 p10 p7 hu)
   let p15:=fun hu=>k256 hu p13
   let p16:=fun hu=>k640 hu a2 p15 p4
   let p17:=nn (fun hu=>k65 p16 p3 hu)
   k155 p14 p17
  have k680:c 52 = 1 → c 48 ≠ 0 → c 49 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k99 a0 hu
   let p1:=fun hu=>k487 hu a1 a3 p0
   let p2:=fun hu=>k309 hu a0
   k89 p1 p2 a2
  have k681:c 9 ≠ 1 → c 51 ≠ 2 → c 48 ≠ 0 → c 42 ≠ 1 → c 50 ≠ 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k679 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k338 hu p0
   let p2:=nn (fun hu=>k18 p1 a0 hu)
   let p3:=nn (fun hu=>k654 hu a5 a6)
   let p4:=fun hu=>k233 p3 hu
   let p5:=fun hu=>k680 hu a2 p4 a6
   k622 a2 p2 p5 a5 a6
  have k682:c 42 ≠ 1 → c 21 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k676 hu a0 a1 a2 a3
   let p1:=fun hu=>k589 hu p0 a2 a3
   let p2:=fun hu=>k678 hu a0 a1 a2 a3
   let p3:=nn (fun hu=>k619 p1 hu p2 a3)
   let p4:=fun hu=>k125 hu p3
   let p5:=nn (fun hu=>k13 p4 hu a2)
   let p6:=fun hu=>k209 p5 hu
   let p7:=nn (fun hu=>k579 p2 hu p1 a3)
   let p8:=fun hu=>k337 hu p7
   let p9:=nn (fun hu=>k16 hu p6 p8)
   let p10:=fun hu=>k303 p9 hu
   let p11:=fun hu=>k296 p7 hu
   let p12:=nn (fun hu=>k663 hu p11)
   let p13:=fun hu=>k278 hu p12
   let p14:=nn (fun hu=>k35 p10 p13 hu)
   let p15:=fun hu=>k149 p14 hu
   let p16:=fun hu=>k298 a1 hu
   let p17:=nn (fun hu=>k681 hu p15 p0 a0 p16 a2 a3)
   let p18:=fun hu=>k171 p17 hu
   let p19:=nn (fun hu=>k44 hu p18 p2)
   let p20:=fun hu=>k283 hu p19
   let p21:=nn (fun hu=>k590 p7 hu p1)
   let p22:=fun hu=>k315 hu p21
   let p23:=nn (fun hu=>k31 p20 hu p22)
   let p24:=fun hu=>k200 p23 hu
   let p25:=fun hu=>k151 p17 hu
   let p26:=nn (fun hu=>k654 hu a2 a3)
   let p27:=fun hu=>k233 p26 hu
   let p28:=nn (fun hu=>k89 hu p25 p27)
   let p29:=nn (fun hu=>k487 p28 p0 a3 hu)
   let p30:=fun hu=>k333 hu p29
   k87 p0 p24 p30
  have k683:c 26 = 2 → c 22 ≠ 0 → c 42 = 1 → c 41 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k82 a2 hu
   let p1:=fun hu=>k621 hu a0 p0 a4
   let p2:=nn (fun hu=>k44 a1 p1 hu)
   let p3:=fun hu=>k175 p2 hu
   let p4:=nn (fun hu=>k490 a2 hu a3 p3)
   let p5:=fun hu=>k245 hu p4
   let p6:=nn (fun hu=>k658 p5 hu)
   let p7:=fun hu=>k325 hu a2
   let p8:=nn (fun hu=>k74 hu p7 p3)
   let p9:=fun hu=>k185 hu p8
   let p10:=fun hu=>k263 a0 hu
   let p11:=nn (fun hu=>k665 hu p10)
   let p12:=fun hu=>k123 hu p11
   let p13:=nn (fun hu=>k60 p9 p12 hu)
   k269 p6 p13
  have k684:c 48 ≠ 0 → c 21 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k589 hu a0 a2 a3
   let p1:=nn (fun hu=>k677 hu p0 a0 a3)
   let p2:=nn (fun hu=>k682 hu a1 a2 a3)
   let p3:=fun hu=>k80 hu p2
   let p4:=fun hu=>k339 hu p2
   let p5:=nn (fun hu=>k654 hu a2 a3)
   let p6:=fun hu=>k233 p5 hu
   let p7:=fun hu=>k680 hu a0 p6 a3
   let p8:=fun hu=>k622 a0 hu p7 a2 a3
   let p9:=nn (fun hu=>k18 hu p4 p8)
   let p10:=fun hu=>k170 p9 hu
   let p11:=fun hu=>k164 hu a1
   let p12:=fun hu=>k618 hu a2 a3
   let p13:=nn (fun hu=>k4 hu p11 p12)
   let p14:=fun hu=>k109 p13 hu
   let p15:=fun hu=>k683 hu p10 p2 p14 p12
   let p16:=nn (fun hu=>k592 p15 p0 p4 p6 hu a3)
   let p17:=fun hu=>k590 hu p15 p0
   k508 p1 p3 p16 p8 p15 p17 a3
  have k685:c 53 ≠ 2 → c 27 ≠ 2 → c 21 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k682 hu a2 a3 a4)
   let p1:=fun hu=>k281 hu p0
   let p2:=fun hu=>k618 hu a3 a4
   let p3:=nn (fun hu=>k651 a2 p1 hu p2)
   let p4:=fun hu=>k80 hu p0
   let p5:=fun hu=>k206 hu a2
   let p6:=nn (fun hu=>k684 hu a2 a3 a4)
   let p7:=fun hu=>k242 hu p6
   let p8:=fun hu=>k339 hu p0
   let p9:=fun hu=>k331 p6 hu
   let p10:=nn (fun hu=>k654 hu a3 a4)
   let p11:=fun hu=>k233 p10 hu
   let p12:=fun hu=>k585 hu p8 p9 p11
   let p13:=nn (fun hu=>k619 hu p7 p12 a4)
   let p14:=fun hu=>k88 p6 hu
   let p15:=nn (fun hu=>k398 p13 hu a4 p14)
   let p16:=fun hu=>k289 p15 hu
   let p17:=fun hu=>k516 hu p5 p16 a3 a4
   let p18:=fun hu=>k126 hu p13
   let p19:=fun hu=>k228 hu p3
   let p20:=fun hu=>k298 a2 hu
   let p21:=fun hu=>k668 a0 p17 p16 p18 hu p19 p20 a3 a4
   let p22:=nn (fun hu=>k509 p3 a0 hu p4 p1 p21 a1)
   let p23:=fun hu=>k301 p22 hu
   let p24:=nn (fun hu=>k54 hu p23 p17)
   let p25:=fun hu=>k196 p3 hu
   let p26:=nn (fun hu=>k100 p25 hu a0)
   let p27:=fun hu=>k113 hu p26
   let p28:=fun hu=>k287 hu p0
   let p29:=nn (fun hu=>k69 p19 p28 hu)
   let p30:=fun hu=>k256 hu p26
   let p31:=nn (fun hu=>k517 p29 p4 p21 hu p30)
   let p32:=fun hu=>k345 p31 hu
   let p33:=nn (fun hu=>k95 hu p27 p32)
   k136 p24 p33
  have k686:c 27 ≠ 2 → c 21 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k684 hu a1 a2 a3)
   let p1:=fun hu=>k242 hu p0
   let p2:=nn (fun hu=>k682 hu a1 a2 a3)
   let p3:=fun hu=>k339 hu p2
   let p4:=fun hu=>k331 p0 hu
   let p5:=nn (fun hu=>k654 hu a2 a3)
   let p6:=fun hu=>k233 p5 hu
   let p7:=fun hu=>k585 hu p3 p4 p6
   let p8:=nn (fun hu=>k619 hu p1 p7 a3)
   let p9:=fun hu=>k88 p0 hu
   let p10:=nn (fun hu=>k398 p8 hu a3 p9)
   let p11:=fun hu=>k289 p10 hu
   let p12:=fun hu=>k206 hu a1
   let p13:=nn (fun hu=>k685 hu a0 a1 a2 a3)
   let p14:=fun hu=>k213 hu p13
   let p15:=nn (fun hu=>k21 hu p12 p14)
   let p16:=fun hu=>k238 p15 hu
   let p17:=fun hu=>k375 hu a2 p16 a3
   let p18:=fun hu=>k215 hu p5
   let p19:=nn (fun hu=>k660 hu p18)
   let p20:=fun hu=>k216 hu p19
   let p21:=fun hu=>k257 hu p13
   let p22:=fun hu=>k403 hu p20 p21
   let p23:=fun hu=>k114 hu p13
   let p24:=fun hu=>k459 hu p22 p23
   let p25:=nn (fun hu=>k541 hu p16 p24 p13 a0 a3)
   let p26:=fun hu=>k301 p25 hu
   let p27:=fun hu=>k373 hu p16 p26 p14
   k46 p11 p17 p27
  have k687:c 21 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k682 hu a0 a1 a2)
   let p1:=fun hu=>k281 hu p0
   let p2:=fun hu=>k618 hu a1 a2
   let p3:=nn (fun hu=>k651 a0 p1 hu p2)
   let p4:=fun hu=>k228 hu p3
   let p5:=fun hu=>k287 hu p0
   let p6:=nn (fun hu=>k69 p4 p5 hu)
   let p7:=fun hu=>k80 hu p0
   let p8:=nn (fun hu=>k686 hu a0 a1 a2)
   let p9:=fun hu=>k337 hu p8
   let p10:=nn (fun hu=>k684 hu a0 a1 a2)
   let p11:=fun hu=>k242 hu p10
   let p12:=fun hu=>k339 hu p0
   let p13:=fun hu=>k331 p10 hu
   let p14:=nn (fun hu=>k654 hu a1 a2)
   let p15:=fun hu=>k233 p14 hu
   let p16:=fun hu=>k585 hu p12 p13 p15
   let p17:=nn (fun hu=>k619 hu p11 p16 a2)
   let p18:=fun hu=>k88 p10 hu
   let p19:=nn (fun hu=>k398 p17 hu a2 p18)
   let p20:=fun hu=>k289 p19 hu
   let p21:=fun hu=>k126 hu p17
   let p22:=fun hu=>k423 hu p9 p20 p21
   let p23:=fun hu=>k206 hu a0
   let p24:=fun hu=>k516 hu p23 p20 a1 a2
   let p25:=nn (fun hu=>k54 hu p22 p24)
   let p26:=fun hu=>k139 hu p25
   let p27:=nn (fun hu=>k21 p26 p23 hu)
   let p28:=fun hu=>k213 p27 hu
   let p29:=fun hu=>k298 a0 hu
   let p30:=fun hu=>k668 p28 p24 p20 p21 hu p4 p29 a1 a2
   let p31:=fun hu=>k196 p3 hu
   let p32:=nn (fun hu=>k100 p31 hu p28)
   let p33:=fun hu=>k256 hu p32
   let p34:=nn (fun hu=>k517 p6 p7 p30 hu p33)
   let p35:=fun hu=>k136 p25 hu
   let p36:=fun hu=>k113 hu p32
   let p37:=nn (fun hu=>k95 p35 p36 hu)
   k345 p34 p37
  have k688:c 8 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k618 hu a1 a2
   let p1:=fun hu=>k209 hu a0
   let p2:=nn (fun hu=>k13 hu p1 a1)
   let p3:=fun hu=>k222 p2 hu
   let p4:=fun hu=>k687 hu a1 a2
   let p5:=fun hu=>k301 a0 hu
   let p6:=nn (fun hu=>k383 a2 p0 p1 p3 p4 p5 hu)
   let p7:=fun hu=>k380 hu a1 p0 a2 p4
   k564 p6 p4 p7 p0
  have k689:c 9 = 1 → c 17 ≠ 2 → c 48 ≠ 0 → c 49 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k171 a0 hu
   let p1:=fun hu=>k151 a0 hu
   let p2:=nn (fun hu=>k89 hu p1 a3)
   let p3:=nn (fun hu=>k487 p2 a2 a4 hu)
   let p4:=fun hu=>k104 hu p3
   let p5:=nn (fun hu=>k44 hu p0 p4)
   let p6:=fun hu=>k283 hu p5
   let p7:=fun hu=>k333 hu p3
   let p8:=nn (fun hu=>k87 a2 hu p7)
   let p9:=fun hu=>k200 hu p8
   k31 p6 p9 a1
  have k690:c 42 = 1 → c 22 ≠ 0 → c 26 = 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k683 a2 a1 a0 hu a3)
   let p1:=nn (fun hu=>k645 p0 hu a3)
   let p2:=fun hu=>k245 hu p1
   let p3:=nn (fun hu=>k658 p2 hu)
   let p4:=fun hu=>k325 hu a0
   let p5:=fun hu=>k82 a0 hu
   let p6:=fun hu=>k621 hu a2 p5 a3
   let p7:=nn (fun hu=>k44 a1 p6 hu)
   let p8:=fun hu=>k175 p7 hu
   let p9:=nn (fun hu=>k74 hu p4 p8)
   let p10:=fun hu=>k185 hu p9
   let p11:=fun hu=>k263 a2 hu
   let p12:=nn (fun hu=>k665 hu p11)
   let p13:=fun hu=>k123 hu p12
   let p14:=nn (fun hu=>k60 p10 p13 hu)
   k269 p3 p14
  have k691:c 27 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k688 hu a1 a2
   let p1:=fun hu=>k337 hu a0
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k208 hu p2
   let p4:=nn (fun hu=>k13 p3 hu a1)
   let p5:=fun hu=>k126 p4 hu
   let p6:=nn (fun hu=>k590 a0 hu p5)
   let p7:=fun hu=>k315 hu p6
   let p8:=fun hu=>k294 hu a0
   let p9:=nn (fun hu=>k47 hu p5 p8)
   let p10:=fun hu=>k242 p9 hu
   let p11:=nn (fun hu=>k654 hu a1 a2)
   let p12:=fun hu=>k233 p11 hu
   let p13:=fun hu=>k689 hu p7 p10 p12 a2
   let p14:=fun hu=>k303 p2 hu
   let p15:=fun hu=>k296 a0 hu
   let p16:=nn (fun hu=>k663 hu p15)
   let p17:=fun hu=>k278 hu p16
   let p18:=nn (fun hu=>k35 p14 p17 hu)
   let p19:=fun hu=>k149 p18 hu
   let p20:=fun hu=>k680 hu p10 p12 a2
   let p21:=fun hu=>k622 p10 hu p20 a1 a2
   let p22:=nn (fun hu=>k18 hu p13 p21)
   let p23:=fun hu=>k170 p22 hu
   let p24:=fun hu=>k618 hu a1 a2
   let p25:=fun hu=>k690 hu p23 p6 p24
   let p26:=nn (fun hu=>k681 p13 p19 p10 p25 hu a1 a2)
   let p27:=fun hu=>k273 hu p26
   let p28:=fun hu=>k338 p22 hu
   let p29:=nn (fun hu=>k79 p28 p25 hu)
   let p30:=fun hu=>k282 hu p29
   let p31:=nn (fun hu=>k76 hu p27 p30)
   let p32:=nn (fun hu=>k645 p31 hu p24)
   let p33:=fun hu=>k183 hu p32
   let p34:=fun hu=>k326 hu p29
   let p35:=nn (fun hu=>k74 hu p33 p34)
   let p36:=fun hu=>k185 hu p35
   let p37:=fun hu=>k263 p6 hu
   let p38:=nn (fun hu=>k665 hu p37)
   let p39:=fun hu=>k123 hu p38
   let p40:=fun hu=>k245 hu p32
   let p41:=nn (fun hu=>k658 p40 hu)
   let p42:=fun hu=>k269 p41 hu
   k60 p36 p39 p42
  have k692:c 3 ≠ 1 → c 24 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k688 hu a2 a3
   let p1:=fun hu=>k691 hu a2 a3
   let p2:=fun hu=>k510 hu p0 p1
   let p3:=nn (fun hu=>k589 a1 hu a2 a3)
   let p4:=fun hu=>k618 hu a2 a3
   let p5:=fun hu=>k687 hu a2 a3
   let p6:=fun hu=>k167 hu p3
   let p7:=nn (fun hu=>k25 p6 a3 hu)
   let p8:=fun hu=>k135 p7 hu
   let p9:=fun hu=>k380 hu a2 p4 a3 p5
   let p10:=fun hu=>k564 hu p5 p9 p4
   let p11:=fun hu=>k391 p3 p4 p5 hu p8 p10
   let p12:=nn (fun hu=>k654 hu a2 a3)
   let p13:=fun hu=>k215 hu p12
   let p14:=nn (fun hu=>k660 hu p13)
   let p15:=fun hu=>k216 hu p14
   let p16:=fun hu=>k330 hu p12
   let p17:=nn (fun hu=>k5 hu a0 p16)
   let p18:=fun hu=>k318 p17 hu
   let p19:=nn (fun hu=>k8 p18 p15 hu)
   let p20:=fun hu=>k261 p19 hu
   let p21:=fun hu=>k403 hu p15 p20
   let p22:=nn (fun hu=>k670 hu p2 p11 p21)
   let p23:=fun hu=>k88 p3 hu
   let p24:=nn (fun hu=>k649 p5 a1 p23 hu a2 a3)
   let p25:=fun hu=>k126 hu a1
   let p26:=nn (fun hu=>k383 a3 p4 p25 p6 p5 hu p10)
   let p27:=nn (fun hu=>k13 hu p25 a2)
   let p28:=fun hu=>k289 p27 hu
   let p29:=fun hu=>k347 p17 hu
   let p30:=nn (fun hu=>k671 p26 p28 p25 a0 p29 hu a2 a3)
   let p31:=fun hu=>k93 hu p30
   let p32:=nn (fun hu=>k503 p24 p5 p31 hu)
   k114 p22 p32
  have k693:c 51 = 2 → c 9 = 2 → c 11 = 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k211 a2 hu
   let p1:=nn (fun hu=>k601 a0 hu a1 p0)
   let p2:=fun hu=>k114 a0 hu
   let p3:=nn (fun hu=>k503 a2 a3 hu p2)
   k228 p1 p3
  have k694:c 26 = 2 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k687 hu a1 a2
   let p1:=fun hu=>k691 hu a1 a2
   let p2:=nn (fun hu=>k543 a0 p1 hu)
   let p3:=nn (fun hu=>k589 p2 hu a1 a2)
   let p4:=fun hu=>k88 p3 hu
   let p5:=nn (fun hu=>k649 p0 p2 p4 hu a1 a2)
   let p6:=fun hu=>k199 hu p3
   let p7:=fun hu=>k315 hu a0
   let p8:=nn (fun hu=>k31 p6 hu p7)
   let p9:=fun hu=>k284 p8 hu
   let p10:=nn (fun hu=>k692 hu p2 a1 a2)
   let p11:=fun hu=>k248 p10 hu
   let p12:=fun hu=>k331 p3 hu
   let p13:=nn (fun hu=>k654 hu a1 a2)
   let p14:=fun hu=>k233 p13 hu
   let p15:=fun hu=>k585 hu p11 p12 p14
   let p16:=nn (fun hu=>k44 hu p9 p15)
   let p17:=fun hu=>k170 hu p16
   let p18:=nn (fun hu=>k18 p17 p11 hu)
   let p19:=fun hu=>k693 hu p18 p5 p0
   let p20:=fun hu=>k688 hu a1 a2
   let p21:=fun hu=>k510 hu p20 p1
   let p22:=fun hu=>k618 hu a1 a2
   let p23:=fun hu=>k126 hu p2
   let p24:=fun hu=>k167 hu p3
   let p25:=fun hu=>k380 hu a1 p22 a2 p0
   let p26:=fun hu=>k564 hu p0 p25 p22
   let p27:=nn (fun hu=>k383 a2 p22 p23 p24 p0 hu p26)
   let p28:=fun hu=>k137 p27 hu
   let p29:=nn (fun hu=>k670 p19 p21 p28 hu)
   let p30:=fun hu=>k68 p29 hu
   let p31:=fun hu=>k154 hu p29
   let p32:=nn (fun hu=>k572 p18 p30 p31 hu)
   let p33:=fun hu=>k228 p32 hu
   let p34:=fun hu=>k215 hu p13
   let p35:=nn (fun hu=>k660 hu p34)
   let p36:=fun hu=>k216 hu p35
   let p37:=nn (fun hu=>k403 p29 p36 hu)
   let p38:=fun hu=>k257 p37 hu
   k503 p5 p0 p33 p38
  have k695:c 36 = 1 → c 24 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k692 hu a1 a2 a3)
   let p1:=fun hu=>k348 p0 hu
   let p2:=fun hu=>k319 p0 hu
   let p3:=nn (fun hu=>k403 a0 p2 hu)
   let p4:=fun hu=>k352 p3 hu
   let p5:=nn (fun hu=>k69 hu p1 p4)
   let p6:=fun hu=>k687 hu a2 a3
   let p7:=nn (fun hu=>k589 a1 hu a2 a3)
   let p8:=fun hu=>k88 p7 hu
   let p9:=nn (fun hu=>k649 p6 a1 p8 hu a2 a3)
   let p10:=fun hu=>k257 p3 hu
   let p11:=nn (fun hu=>k503 p9 p6 hu p10)
   k228 p5 p11
  have k696:c 24 = 1 → c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k692 hu a0 a1 a2)
   let p1:=fun hu=>k248 p0 hu
   let p2:=fun hu=>k688 hu a1 a2
   let p3:=fun hu=>k691 hu a1 a2
   let p4:=fun hu=>k510 hu p2 p3
   let p5:=nn (fun hu=>k589 a0 hu a1 a2)
   let p6:=fun hu=>k618 hu a1 a2
   let p7:=fun hu=>k687 hu a1 a2
   let p8:=fun hu=>k167 hu p5
   let p9:=nn (fun hu=>k25 p8 a2 hu)
   let p10:=fun hu=>k135 p9 hu
   let p11:=fun hu=>k380 hu a1 p6 a2 p7
   let p12:=fun hu=>k564 hu p7 p11 p6
   let p13:=fun hu=>k391 p5 p6 p7 hu p10 p12
   let p14:=fun hu=>k695 hu a0 a1 a2
   let p15:=nn (fun hu=>k670 hu p4 p13 p14)
   let p16:=fun hu=>k88 p5 hu
   let p17:=nn (fun hu=>k649 p7 a0 p16 hu a1 a2)
   let p18:=fun hu=>k693 p15 hu p17 p7
   let p19:=nn (fun hu=>k18 hu p1 p18)
   let p20:=fun hu=>k199 hu p5
   let p21:=fun hu=>k331 p5 hu
   let p22:=nn (fun hu=>k654 hu a1 a2)
   let p23:=fun hu=>k233 p22 hu
   let p24:=fun hu=>k585 hu p1 p21 p23
   let p25:=fun hu=>k114 p15 hu
   let p26:=nn (fun hu=>k503 p17 p7 hu p25)
   let p27:=fun hu=>k338 p19 hu
   let p28:=nn (fun hu=>k509 p26 p25 p2 p27 hu p18 p3)
   let p29:=fun hu=>k281 p28 hu
   let p30:=fun hu=>k131 p28 hu
   k430 p19 p20 p1 p24 p29 p30
  have k697:c 21 ≠ 1 → c 2 ≠ 2 → c 13 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k380 hu a3 a1 a2 a0
   let p1:=fun hu=>k564 hu a0 p0 a1
   let p2:=fun hu=>k688 hu a3 a2
   let p3:=fun hu=>k691 hu a3 a2
   let p4:=fun hu=>k510 hu p2 p3
   let p5:=fun hu=>k696 hu a3 a2
   let p6:=nn (fun hu=>k579 hu p3 p5 a2)
   let p7:=fun hu=>k515 p6 hu p3 p5 a2
   let p8:=fun hu=>k694 hu a3 a2
   let p9:=nn (fun hu=>k50 hu p7 p8)
   let p10:=fun hu=>k218 hu p9
   let p11:=nn (fun hu=>k47 p10 p5 hu)
   let p12:=fun hu=>k381 p11 a1 a2 a0 hu p1
   let p13:=fun hu=>k638 hu p5 a3 a2
   let p14:=nn (fun hu=>k670 hu p4 p12 p13)
   let p15:=fun hu=>k138 hu p14
   let p16:=nn (fun hu=>k504 p1 p15 hu p2 p0 a2)
   let p17:=nn (fun hu=>k582 hu p3 p5 a2)
   let p18:=fun hu=>k256 p17 hu
   let p19:=fun hu=>k114 p14 hu
   let p20:=nn (fun hu=>k100 hu p18 p19)
   k211 p16 p20
  have k698:c 7 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k687 hu a0 a1
   let p1:=fun hu=>k618 hu a0 a1
   k697 p0 p1 a1 a0
  have k699:c 11 = 0 → c 51 = 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=fun hu=>k138 hu a1
   let p2:=nn (fun hu=>k54 p0 hu p1)
   let p3:=fun hu=>k301 hu p2
   let p4:=nn (fun hu=>k698 hu a3)
   let p5:=fun hu=>k210 p4 hu
   let p6:=nn (fun hu=>k16 hu p3 p5)
   let p7:=fun hu=>k303 p6 hu
   let p8:=fun hu=>k149 hu a1
   let p9:=nn (fun hu=>k35 p7 hu p8)
   let p10:=fun hu=>k211 a0 hu
   let p11:=fun hu=>k114 a1 hu
   let p12:=nn (fun hu=>k100 p10 hu p11)
   let p13:=fun hu=>k256 hu p12
   let p14:=nn (fun hu=>k582 p13 hu a2 a3)
   let p15:=fun hu=>k296 p14 hu
   let p16:=nn (fun hu=>k663 hu p15)
   k278 p9 p16
  have k700:c 11 = 2 → c 2 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=nn (fun hu=>k41 hu a2 p0)
   let p2:=fun hu=>k163 hu p1
   let p3:=nn (fun hu=>k4 p2 hu a1)
   let p4:=fun hu=>k225 p3 hu
   let p5:=nn (fun hu=>k564 a0 a2 hu a1)
   let p6:=fun hu=>k237 hu p5
   let p7:=nn (fun hu=>k657 p6 hu)
   let p8:=fun hu=>k108 p7 hu
   k661 p4 p8
  have k701:c 42 = 1 → c 26 = 2 → c 2 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k694 a1 hu a3)
   let p1:=fun hu=>k224 p0 hu
   let p2:=nn (fun hu=>k25 hu a3 p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=nn (fun hu=>k690 a0 hu a1 a2)
   let p5:=fun hu=>k283 hu p4
   let p6:=fun hu=>k315 hu a1
   let p7:=nn (fun hu=>k31 p5 hu p6)
   let p8:=fun hu=>k200 p7 hu
   let p9:=nn (fun hu=>k87 p3 p8 hu)
   let p10:=fun hu=>k102 p4 hu
   let p11:=fun hu=>k170 hu p4
   let p12:=fun hu=>k339 hu a0
   let p13:=nn (fun hu=>k18 p11 p12 hu)
   let p14:=fun hu=>k152 p13 hu
   let p15:=fun hu=>k680 hu p3 p14 a3
   let p16:=nn (fun hu=>k98 p10 p15 hu)
   k333 p9 p16
  have k702:c 9 = 2 → c 22 ≠ 1 → c 17 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k698 hu a3)
   let p1:=fun hu=>k224 p0 hu
   let p2:=nn (fun hu=>k25 hu a3 p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k172 a0 hu
   let p5:=nn (fun hu=>k44 hu a1 p4)
   let p6:=fun hu=>k283 hu p5
   let p7:=nn (fun hu=>k31 p6 hu a2)
   let p8:=fun hu=>k200 p7 hu
   let p9:=nn (fun hu=>k87 p3 p8 hu)
   let p10:=fun hu=>k102 p5 hu
   let p11:=fun hu=>k152 a0 hu
   let p12:=fun hu=>k680 hu p3 p11 a3
   let p13:=nn (fun hu=>k98 p10 p12 hu)
   k333 p9 p13
  have k703:c 30 ≠ 2 → c 37 ≠ 0 → c 5 ≠ 2 → c 3 ≠ 1 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k435 hu a3 a1 a0
   let p1:=nn (fun hu=>k58 a4 hu a0)
   let p2:=fun hu=>k260 hu p1
   k8 p0 p2 a2
  have k704:c 42 = 0 → c 5 ≠ 2 → c 3 ≠ 1 → c 53 = 0 → c 2 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k196 hu a3
   let p1:=fun hu=>k286 hu a0
   let p2:=fun hu=>k255 hu a3
   let p3:=nn (fun hu=>k703 hu p1 a1 a2 p2)
   let p4:=fun hu=>k352 p3 hu
   let p5:=nn (fun hu=>k69 p1 hu p4)
   let p6:=fun hu=>k229 p5 hu
   let p7:=nn (fun hu=>k92 p0 p6 hu)
   let p8:=fun hu=>k299 hu p7
   let p9:=nn (fun hu=>k41 hu a5 p8)
   let p10:=fun hu=>k163 hu p9
   let p11:=fun hu=>k280 hu a0
   let p12:=fun hu=>k274 hu p7
   let p13:=nn (fun hu=>k76 p11 hu p12)
   let p14:=fun hu=>k110 hu p13
   k4 p10 p14 a4
  have k705:c 47 = 1 → c 40 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k183 hu a0
   let p1:=nn (fun hu=>k74 hu p0 a1)
   let p2:=fun hu=>k185 hu p1
   let p3:=fun hu=>k245 hu a0
   let p4:=nn (fun hu=>k658 p3 hu)
   let p5:=fun hu=>k269 p4 hu
   k60 p2 a2 p5
  have k706:c 41 = 1 → c 50 ≠ 0 → c 2 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a2)
   let p2:=fun hu=>k163 p1 hu
   let p3:=fun hu=>k273 a0 hu
   let p4:=nn (fun hu=>k92 a1 p3 hu)
   let p5:=fun hu=>k299 hu p4
   k41 p2 a3 p5
  have k707:c 42 ≠ 2 → c 26 = 2 → c 53 = 0 → c 2 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k701 hu a1 a3 a5
   let p1:=nn (fun hu=>k79 hu p0 a0)
   let p2:=fun hu=>k621 hu a1 a0 a3
   let p3:=fun hu=>k315 hu a1
   let p4:=fun hu=>k702 hu p2 p3 a5
   let p5:=fun hu=>k286 hu p1
   let p6:=fun hu=>k440 hu p4 p0 p5
   let p7:=nn (fun hu=>k704 p1 hu p6 a2 a3 a4)
   let p8:=nn (fun hu=>k433 p7 hu p6)
   let p9:=fun hu=>k338 hu p1
   let p10:=nn (fun hu=>k18 p9 hu p4)
   let p11:=nn (fun hu=>k694 a1 hu a5)
   let p12:=fun hu=>k15 hu p11
   let p13:=fun hu=>k211 hu a2
   let p14:=fun hu=>k700 hu a3 a4
   let p15:=nn (fun hu=>k21 p13 hu p14)
   let p16:=fun hu=>k140 p15 hu
   let p17:=nn (fun hu=>k383 a5 a3 p12 hu a4 p16 p14)
   let p18:=fun hu=>k167 p17 hu
   let p19:=nn (fun hu=>k689 p10 p3 p18 hu a5)
   k233 p8 p19
  have k708:c 51 = 2 → c 24 ≠ 1 → c 2 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k699 hu a0 a1 a4
   let p1:=fun hu=>k700 hu a2 a3
   let p2:=nn (fun hu=>k21 p0 hu p1)
   let p3:=fun hu=>k212 p2 hu
   let p4:=fun hu=>k114 a0 hu
   let p5:=nn (fun hu=>k100 hu p3 p4)
   let p6:=fun hu=>k196 hu p5
   let p7:=fun hu=>k706 hu p6 a2 a3
   let p8:=nn (fun hu=>k697 a3 a2 a4 hu)
   let p9:=fun hu=>k127 p8 hu
   let p10:=nn (fun hu=>k47 hu a1 p9)
   let p11:=fun hu=>k292 p10 hu
   let p12:=fun hu=>k140 p2 hu
   let p13:=fun hu=>k138 hu a0
   let p14:=nn (fun hu=>k54 hu p12 p13)
   let p15:=fun hu=>k300 hu p14
   let p16:=fun hu=>k210 p8 hu
   let p17:=nn (fun hu=>k16 p15 hu p16)
   let p18:=fun hu=>k304 p17 hu
   let p19:=nn (fun hu=>k438 hu p11 p18 p16)
   let p20:=nn (fun hu=>k590 p19 hu a1)
   let p21:=nn (fun hu=>k707 hu p20 p5 a2 a3 a4)
   let p22:=fun hu=>k282 hu p21
   let p23:=nn (fun hu=>k76 hu p7 p22)
   let p24:=nn (fun hu=>k645 p23 hu a2)
   let p25:=fun hu=>k326 hu p21
   let p26:=fun hu=>k263 p20 hu
   let p27:=nn (fun hu=>k665 hu p26)
   let p28:=fun hu=>k123 hu p27
   k705 p24 p25 p28
  have k709:c 53 = 0 → c 24 ≠ 1 → c 2 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k196 hu a0
   let p1:=fun hu=>k706 hu p0 a2 a3
   let p2:=fun hu=>k112 hu a0
   let p3:=fun hu=>k708 hu a1 a2 a3 a4
   let p4:=nn (fun hu=>k95 p2 hu p3)
   let p5:=fun hu=>k148 hu p4
   let p6:=nn (fun hu=>k697 a3 a2 a4 hu)
   let p7:=fun hu=>k210 p6 hu
   let p8:=fun hu=>k137 hu p4
   let p9:=fun hu=>k700 hu a2 a3
   let p10:=nn (fun hu=>k496 p5 a3 hu a1 p7 a2 p8 a4 p9)
   let p11:=nn (fun hu=>k590 p10 hu a1)
   let p12:=nn (fun hu=>k707 hu p11 a0 a2 a3 a4)
   let p13:=fun hu=>k282 hu p12
   let p14:=nn (fun hu=>k76 hu p1 p13)
   let p15:=nn (fun hu=>k645 p14 hu a2)
   let p16:=fun hu=>k326 hu p12
   let p17:=fun hu=>k263 p11 hu
   let p18:=nn (fun hu=>k665 hu p17)
   let p19:=fun hu=>k123 hu p18
   k705 p15 p16 p19
  have k710:c 26 = 2 → c 42 = 2 → c 41 ≠ 2 → c 24 ≠ 1 → c 2 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k326 hu a1
   let p1:=fun hu=>k263 a0 hu
   let p2:=nn (fun hu=>k665 hu p1)
   let p3:=fun hu=>k123 hu p2
   let p4:=fun hu=>k705 hu p0 p3
   let p5:=fun hu=>k645 hu p4 a4
   let p6:=nn (fun hu=>k76 p5 hu a2)
   let p7:=nn (fun hu=>k706 p6 hu a4 a5)
   let p8:=fun hu=>k228 hu p7
   let p9:=fun hu=>k288 hu a1
   let p10:=nn (fun hu=>k69 p8 hu p9)
   let p11:=fun hu=>k81 hu a1
   let p12:=fun hu=>k340 hu a1
   let p13:=fun hu=>k82 hu a1
   let p14:=fun hu=>k440 hu p12 p13 p8
   let p15:=fun hu=>k708 hu a3 a4 a5 a6
   let p16:=fun hu=>k351 hu p10
   let p17:=fun hu=>k709 hu a3 a4 a5 a6
   let p18:=fun hu=>k640 hu p15 p16 p17
   let p19:=nn (fun hu=>k543 a0 hu a3)
   let p20:=fun hu=>k296 p19 hu
   let p21:=nn (fun hu=>k663 hu p20)
   let p22:=fun hu=>k278 hu p21
   let p23:=fun hu=>k434 hu p22 p15
   let p24:=nn (fun hu=>k65 p18 p23 hu)
   let p25:=fun hu=>k155 hu p24
   let p26:=fun hu=>k435 hu p14 p8 p25
   let p27:=fun hu=>k439 hu p23 p25
   let p28:=nn (fun hu=>k8 p26 p27 hu)
   let p29:=fun hu=>k320 hu p28
   let p30:=nn (fun hu=>k596 p10 p11 hu p29)
   let p31:=fun hu=>k315 hu a0
   let p32:=fun hu=>k220 hu a0
   let p33:=nn (fun hu=>k47 hu a3 p32)
   let p34:=fun hu=>k242 p33 hu
   let p35:=nn (fun hu=>k628 p7 p27 p25 a2 p12 hu)
   let p36:=fun hu=>k233 p35 hu
   k689 p30 p31 p34 p36 a6
  have k711:c 42 = 2 → c 41 ≠ 2 → c 24 ≠ 1 → c 2 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k710 hu a0 a1 a2 a3 a4 a5
   let p1:=fun hu=>k590 hu p0 a2
   let p2:=nn (fun hu=>k697 a4 a3 a5 hu)
   let p3:=fun hu=>k224 p2 hu
   let p4:=nn (fun hu=>k25 hu a5 p3)
   let p5:=fun hu=>k167 p4 hu
   let p6:=fun hu=>k127 p2 hu
   let p7:=nn (fun hu=>k47 hu a2 p6)
   let p8:=fun hu=>k81 hu a0
   let p9:=fun hu=>k340 hu a0
   let p10:=fun hu=>k508 p7 p8 hu p9 p0 p1 a5
   k611 p1 a2 p5 p10 a5
  have k712:c 26 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k698 hu a2)
   let p1:=fun hu=>k127 p0 hu
   let p2:=nn (fun hu=>k47 hu a1 p1)
   let p3:=fun hu=>k218 p2 hu
   let p4:=fun hu=>k590 hu a0 a1
   let p5:=nn (fun hu=>k579 hu p4 a1 a2)
   let p6:=fun hu=>k515 p5 hu p4 a1 a2
   k50 p3 p6 a0
  have k713:c 41 ≠ 2 → c 24 ≠ 1 → c 2 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k712 hu a1 a4)
   let p1:=fun hu=>k701 hu p0 a2 a4
   let p2:=fun hu=>k711 hu a0 a1 a2 a3 a4
   let p3:=nn (fun hu=>k79 hu p1 p2)
   let p4:=fun hu=>k280 hu p3
   let p5:=nn (fun hu=>k76 p4 hu a0)
   let p6:=nn (fun hu=>k706 p5 hu a2 a3)
   let p7:=nn (fun hu=>k543 p0 hu a1)
   let p8:=fun hu=>k296 p7 hu
   let p9:=nn (fun hu=>k663 hu p8)
   let p10:=fun hu=>k278 hu p9
   let p11:=fun hu=>k708 hu a1 a2 a3 a4
   let p12:=fun hu=>k434 hu p10 p11
   let p13:=fun hu=>k709 hu a1 a2 a3 a4
   let p14:=fun hu=>k621 hu p0 p2 a2
   let p15:=fun hu=>k315 hu p0
   let p16:=fun hu=>k702 hu p14 p15 a4
   let p17:=fun hu=>k338 hu p3
   let p18:=nn (fun hu=>k18 p17 hu p16)
   let p19:=nn (fun hu=>k697 a3 a2 a4 hu)
   let p20:=fun hu=>k224 p19 hu
   let p21:=nn (fun hu=>k25 hu a4 p20)
   let p22:=fun hu=>k167 p21 hu
   let p23:=nn (fun hu=>k689 p18 p15 p22 hu a4)
   let p24:=fun hu=>k233 hu p23
   let p25:=fun hu=>k615 hu p16 p12 p11 p24 a0
   let p26:=nn (fun hu=>k100 p13 p25 hu)
   let p27:=fun hu=>k257 hu p26
   let p28:=fun hu=>k439 hu p12 p27
   k628 p6 p28 p27 a0 p16 p24
  have k714:c 30 ≠ 2 → c 5 ≠ 2 → c 3 ≠ 1 → c 37 ≠ 0 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k435 hu a2 a3 a0
   let p1:=fun hu=>k439 hu a4 a0
   k8 p0 p1 a1
  have k715:c 24 ≠ 1 → c 2 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k708 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k712 hu a0 a3)
   let p2:=fun hu=>k701 hu p1 a1 a3
   let p3:=nn (fun hu=>k713 hu a0 a1 a2 a3)
   let p4:=fun hu=>k282 p3 hu
   let p5:=nn (fun hu=>k79 hu p2 p4)
   let p6:=fun hu=>k338 hu p5
   let p7:=fun hu=>k621 hu p1 p4 a1
   let p8:=fun hu=>k315 hu p1
   let p9:=fun hu=>k702 hu p7 p8 a3
   let p10:=nn (fun hu=>k18 p6 hu p9)
   let p11:=nn (fun hu=>k697 a2 a1 a3 hu)
   let p12:=fun hu=>k224 p11 hu
   let p13:=nn (fun hu=>k25 hu a3 p12)
   let p14:=fun hu=>k167 p13 hu
   let p15:=nn (fun hu=>k689 p10 p8 p14 hu a3)
   let p16:=fun hu=>k233 hu p15
   let p17:=fun hu=>k286 hu p5
   let p18:=fun hu=>k440 hu p9 p2 p17
   let p19:=fun hu=>k433 hu p16 p18
   let p20:=nn (fun hu=>k543 p1 hu a0)
   let p21:=fun hu=>k296 p20 hu
   let p22:=nn (fun hu=>k663 hu p21)
   let p23:=fun hu=>k278 hu p22
   let p24:=fun hu=>k434 hu p23 p0
   let p25:=nn (fun hu=>k714 hu p19 p18 p17 p24)
   let p26:=fun hu=>k59 hu p25
   let p27:=fun hu=>k709 hu a0 a1 a2 a3
   let p28:=fun hu=>k640 hu p0 p26 p27
   let p29:=fun hu=>k155 p25 hu
   k65 p28 p24 p29
  have k716:c 51 ≠ 2 → c 53 ≠ 0 → c 5 ≠ 2 → c 3 ≠ 1 → c 37 ≠ 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k434 hu a5 a0
   let p1:=nn (fun hu=>k714 hu a2 a3 a4 p0)
   let p2:=fun hu=>k59 hu p1
   let p3:=fun hu=>k640 hu a0 p2 a1
   let p4:=fun hu=>k155 p1 hu
   k65 p3 p0 p4
  have k717:c 9 ≠ 2 → c 42 = 0 → c 2 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k338 hu a1
   let p1:=nn (fun hu=>k18 p0 hu a0)
   let p2:=nn (fun hu=>k715 hu a2 a3 a4)
   let p3:=nn (fun hu=>k697 a3 a2 a4 hu)
   let p4:=fun hu=>k14 hu p3
   let p5:=nn (fun hu=>k398 p2 p4 a4 hu)
   let p6:=fun hu=>k201 hu p5
   let p7:=fun hu=>k88 hu p5
   let p8:=nn (fun hu=>k689 p1 p6 p7 hu a4)
   let p9:=fun hu=>k233 hu p8
   let p10:=fun hu=>k80 a1 hu
   let p11:=fun hu=>k286 hu a1
   let p12:=fun hu=>k440 hu a0 p10 p11
   let p13:=fun hu=>k433 hu p9 p12
   let p14:=fun hu=>k704 a1 p13 p12 hu a2 a3
   let p15:=fun hu=>k48 hu p2
   let p16:=fun hu=>k210 p3 hu
   let p17:=fun hu=>k15 hu p3
   let p18:=fun hu=>k432 hu p15 p16 p17
   let p19:=nn (fun hu=>k716 hu p14 p13 p12 p11 p18)
   let p20:=fun hu=>k114 p19 hu
   let p21:=nn (fun hu=>k100 p14 hu p20)
   let p22:=fun hu=>k212 hu p21
   let p23:=fun hu=>k700 hu a2 a3
   let p24:=nn (fun hu=>k21 hu p22 p23)
   let p25:=fun hu=>k139 p24 hu
   let p26:=fun hu=>k149 hu p19
   let p27:=nn (fun hu=>k35 hu p18 p26)
   let p28:=fun hu=>k303 hu p27
   let p29:=nn (fun hu=>k16 p28 hu p16)
   let p30:=fun hu=>k301 p29 hu
   let p31:=fun hu=>k138 hu p19
   k54 p25 p30 p31
  have k718:c 42 = 0 → c 2 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k717 hu a0 a1 a2 a3)
   let p1:=nn (fun hu=>k715 hu a1 a2 a3)
   let p2:=nn (fun hu=>k697 a2 a1 a3 hu)
   let p3:=fun hu=>k14 hu p2
   let p4:=nn (fun hu=>k398 p1 p3 a3 hu)
   let p5:=fun hu=>k201 hu p4
   let p6:=nn (fun hu=>k702 p0 hu p5 a3)
   let p7:=fun hu=>k284 hu p6
   let p8:=nn (fun hu=>k31 hu p7 p5)
   let p9:=fun hu=>k219 p1 hu
   let p10:=fun hu=>k81 a0 hu
   let p11:=fun hu=>k621 p6 hu p10 a1
   let p12:=nn (fun hu=>k50 hu p9 p11)
   k313 p8 p12
  have k719:c 9 = 2 → c 17 ≠ 2 → c 26 ≠ 1 → c 2 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k702 a0 hu a1 a4)
   let p1:=fun hu=>k284 hu p0
   let p2:=nn (fun hu=>k31 hu p1 a1)
   let p3:=fun hu=>k340 a0 hu
   let p4:=fun hu=>k621 p0 hu p3 a3
   let p5:=nn (fun hu=>k50 hu a2 p4)
   k313 p2 p5
  have k720:c 42 = 1 → c 17 = 1 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 hu a0
   let p1:=nn (fun hu=>k18 hu p0 a2)
   let p2:=fun hu=>k170 p1 hu
   let p3:=fun hu=>k284 a1 hu
   let p4:=nn (fun hu=>k44 p2 p3 hu)
   let p5:=fun hu=>k175 p4 hu
   let p6:=fun hu=>k116 a1 hu
   let p7:=fun hu=>k705 hu p5 p6
   let p8:=nn (fun hu=>k490 a0 p7 hu p5)
   k645 p8 p7 a3
  have k721:c 51 = 2 → c 53 ≠ 0 → c 18 ≠ 1 → c 11 ≠ 2 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k114 a0 hu
   let p1:=nn (fun hu=>k100 a1 hu p0)
   let p2:=fun hu=>k212 hu p1
   let p3:=nn (fun hu=>k21 hu p2 a3)
   let p4:=fun hu=>k139 p3 hu
   let p5:=fun hu=>k149 hu a0
   let p6:=nn (fun hu=>k35 hu a2 p5)
   let p7:=fun hu=>k303 hu p6
   let p8:=nn (fun hu=>k16 p7 hu a4)
   let p9:=fun hu=>k301 p8 hu
   let p10:=fun hu=>k138 hu a0
   k54 p4 p9 p10
  have k722:c 17 = 1 → c 2 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k718 hu a1 a2 a3
   let p1:=fun hu=>k284 a0 hu
   let p2:=fun hu=>k34 a0 hu
   let p3:=fun hu=>k702 hu p1 p2 a3
   let p4:=fun hu=>k720 hu a0 p3 a1
   let p5:=nn (fun hu=>k79 p0 p4 hu)
   let p6:=fun hu=>k326 hu p5
   let p7:=fun hu=>k116 a0 hu
   let p8:=fun hu=>k705 hu p6 p7
   let p9:=fun hu=>k645 hu p8 a1
   let p10:=fun hu=>k282 hu p5
   let p11:=nn (fun hu=>k76 p9 hu p10)
   let p12:=nn (fun hu=>k706 p11 hu a1 a2)
   let p13:=fun hu=>k196 p12 hu
   let p14:=nn (fun hu=>k715 hu a1 a2 a3)
   let p15:=fun hu=>k48 hu p14
   let p16:=nn (fun hu=>k697 a2 a1 a3 hu)
   let p17:=fun hu=>k210 p16 hu
   let p18:=fun hu=>k15 hu p16
   let p19:=fun hu=>k432 hu p15 p17 p18
   let p20:=fun hu=>k700 hu a1 a2
   let p21:=fun hu=>k721 hu p13 p19 p20 p17
   let p22:=fun hu=>k228 hu p12
   let p23:=fun hu=>k440 hu p3 p4 p22
   let p24:=nn (fun hu=>k716 p21 p13 hu p23 p22 p19)
   let p25:=nn (fun hu=>k433 p24 hu p23)
   let p26:=fun hu=>k288 hu p5
   let p27:=nn (fun hu=>k69 p22 hu p26)
   let p28:=fun hu=>k320 hu p24
   let p29:=nn (fun hu=>k596 p27 p0 hu p28)
   let p30:=fun hu=>k14 hu p16
   let p31:=nn (fun hu=>k398 p14 p30 a3 hu)
   let p32:=fun hu=>k88 hu p31
   let p33:=nn (fun hu=>k689 p29 p2 p32 hu a3)
   k233 p25 p33
  have k723:c 2 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k722 hu a0 a1 a2
   let p1:=nn (fun hu=>k715 hu a0 a1 a2)
   let p2:=nn (fun hu=>k697 a1 a0 a2 hu)
   let p3:=fun hu=>k14 hu p2
   let p4:=nn (fun hu=>k398 p1 p3 a2 hu)
   let p5:=fun hu=>k201 hu p4
   let p6:=nn (fun hu=>k31 hu p0 p5)
   let p7:=fun hu=>k313 p6 hu
   let p8:=fun hu=>k219 p1 hu
   let p9:=nn (fun hu=>k50 p7 p8 hu)
   let p10:=nn (fun hu=>k378 p9 hu p0)
   let p11:=fun hu=>k187 p10 hu
   let p12:=fun hu=>k61 hu p10
   let p13:=fun hu=>k705 hu p11 p12
   let p14:=fun hu=>k645 hu p13 a0
   let p15:=fun hu=>k718 hu a0 a1 a2
   let p16:=fun hu=>k283 p6 hu
   let p17:=fun hu=>k690 hu p16 p9 a0
   let p18:=nn (fun hu=>k79 p15 p17 hu)
   let p19:=fun hu=>k282 hu p18
   let p20:=nn (fun hu=>k76 p14 hu p19)
   let p21:=nn (fun hu=>k706 p20 hu a0 a1)
   let p22:=fun hu=>k196 p21 hu
   let p23:=fun hu=>k48 hu p1
   let p24:=fun hu=>k210 p2 hu
   let p25:=fun hu=>k15 hu p2
   let p26:=fun hu=>k432 hu p23 p24 p25
   let p27:=fun hu=>k700 hu a0 a1
   let p28:=fun hu=>k721 hu p22 p26 p27 p24
   let p29:=fun hu=>k719 hu p5 p8 a0 a2
   let p30:=fun hu=>k228 hu p21
   let p31:=fun hu=>k440 hu p29 p17 p30
   let p32:=nn (fun hu=>k716 p28 p22 hu p31 p30 p26)
   let p33:=nn (fun hu=>k433 p32 hu p31)
   let p34:=fun hu=>k288 hu p18
   let p35:=nn (fun hu=>k69 p30 hu p34)
   let p36:=fun hu=>k320 hu p32
   let p37:=nn (fun hu=>k596 p35 p15 hu p36)
   let p38:=fun hu=>k88 hu p4
   let p39:=nn (fun hu=>k689 p37 p5 p38 hu a2)
   k233 p33 p39
  have k724:c 11 = 1 → c 53 ≠ 0 → c 5 ≠ 0 → c 2 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k212 a0 hu
   let p1:=fun hu=>k140 a0 hu
   let p2:=fun hu=>k468 a2 p1 a3 hu
   k100 a1 p0 p2
  have k725:c 17 = 2 → c 27 = 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k315 a0 hu
   let p1:=nn (fun hu=>k590 a1 p0 hu)
   let p2:=nn (fun hu=>k691 a1 hu a2)
   let p3:=fun hu=>k14 hu p2
   let p4:=fun hu=>k201 a0 hu
   k398 p1 p3 a2 p4
  have k726:c 53 ≠ 0 → c 5 = 2 → c 3 ≠ 1 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k320 hu a1
   let p1:=nn (fun hu=>k5 hu a2 p0)
   let p2:=fun hu=>k247 p1 hu
   let p3:=nn (fun hu=>k433 a1 hu a2)
   let p4:=nn (fun hu=>k723 hu a3 a4)
   let p5:=nn (fun hu=>k603 hu a0 a2 p3 p4)
   let p6:=fun hu=>k345 p5 hu
   let p7:=fun hu=>k10 hu a1
   let p8:=fun hu=>k604 hu a0 p7 p4
   let p9:=fun hu=>k11 hu a1
   let p10:=fun hu=>k261 a1 hu
   let p11:=fun hu=>k403 hu p9 p10
   let p12:=nn (fun hu=>k670 p6 hu p8 p11)
   let p13:=nn (fun hu=>k95 hu p8 p6)
   let p14:=fun hu=>k136 hu p13
   let p15:=fun hu=>k165 p4 hu
   let p16:=nn (fun hu=>k41 hu a3 p15)
   let p17:=fun hu=>k205 hu p16
   let p18:=fun hu=>k724 hu a0 p7 p4
   let p19:=nn (fun hu=>k21 p17 p18 hu)
   let p20:=fun hu=>k141 p19 hu
   let p21:=nn (fun hu=>k54 p14 hu p20)
   let p22:=fun hu=>k301 hu p21
   let p23:=nn (fun hu=>k510 p12 p22 hu)
   let p24:=fun hu=>k725 hu p23 a4
   let p25:=nn (fun hu=>k698 hu a4)
   let p26:=fun hu=>k224 p25 hu
   let p27:=nn (fun hu=>k25 hu a4 p26)
   let p28:=fun hu=>k167 p27 hu
   let p29:=fun hu=>k233 p3 hu
   let p30:=fun hu=>k689 hu p24 p28 p29 a4
   let p31:=nn (fun hu=>k18 p2 p30 hu)
   let p32:=nn (fun hu=>k702 p31 hu p24 a4)
   let p33:=fun hu=>k284 hu p32
   let p34:=nn (fun hu=>k31 hu p33 p24)
   let p35:=fun hu=>k213 p19 hu
   let p36:=nn (fun hu=>k100 a0 hu p35)
   let p37:=fun hu=>k297 p16 hu
   let p38:=nn (fun hu=>k593 p36 p37 hu p10)
   let p39:=nn (fun hu=>k596 p38 hu p30 p0)
   let p40:=fun hu=>k67 hu p5
   let p41:=fun hu=>k28 hu p3
   let p42:=fun hu=>k174 p32 hu
   let p43:=fun hu=>k127 p25 hu
   let p44:=fun hu=>k210 p25 hu
   let p45:=nn (fun hu=>k427 p39 p40 a2 p41 p42 p43 hu p33 p30 p44 p10)
   k313 p34 p45
  have k727:c 23 ≠ 0 → c 15 = 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k698 hu a2)
   let p1:=fun hu=>k291 p0 hu
   let p2:=nn (fun hu=>k46 a0 hu p1)
   let p3:=fun hu=>k159 p2 hu
   let p4:=fun hu=>k252 a1 hu
   let p5:=nn (fun hu=>k57 hu p3 p4)
   let p6:=fun hu=>k129 hu a1
   let p7:=nn (fun hu=>k659 hu p6)
   let p8:=fun hu=>k341 p7 hu
   let p9:=nn (fun hu=>k368 p0 hu a0 a2)
   let p10:=fun hu=>k277 p9 hu
   let p11:=nn (fun hu=>k85 hu p8 p10)
   k145 p5 p11
  have k728:c 18 = 1 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k304 hu a0
   let p1:=nn (fun hu=>k698 hu a2)
   let p2:=fun hu=>k210 p1 hu
   let p3:=nn (fun hu=>k16 hu p0 p2)
   let p4:=fun hu=>k38 a0 hu
   let p5:=fun hu=>k15 hu p1
   let p6:=nn (fun hu=>k432 a0 hu p2 p5)
   let p7:=fun hu=>k48 p6 hu
   let p8:=fun hu=>k224 p1 hu
   let p9:=nn (fun hu=>k25 hu a2 p8)
   let p10:=fun hu=>k167 p9 hu
   let p11:=nn (fun hu=>k723 hu a1 a2)
   let p12:=fun hu=>k226 p11 hu
   let p13:=nn (fun hu=>k661 hu p12)
   let p14:=fun hu=>k203 p13 hu
   k610 p3 p4 p7 p10 p14 a2
  have k729:c 37 ≠ 0 → c 51 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k723 hu a2 a3)
   let p1:=fun hu=>k165 p0 hu
   let p2:=nn (fun hu=>k41 hu a2 p1)
   let p3:=fun hu=>k190 hu p2
   let p4:=fun hu=>k177 p0 hu
   let p5:=nn (fun hu=>k666 hu p4)
   let p6:=fun hu=>k142 hu p5
   let p7:=nn (fun hu=>k29 p3 p6 hu)
   let p8:=nn (fun hu=>k727 hu p7 a3)
   let p9:=fun hu=>k105 p8 hu
   let p10:=fun hu=>k205 hu p2
   let p11:=fun hu=>k158 p8 hu
   let p12:=fun hu=>k252 p7 hu
   let p13:=nn (fun hu=>k57 p11 hu p12)
   let p14:=fun hu=>k239 hu p13
   let p15:=nn (fun hu=>k21 p10 p14 hu)
   let p16:=fun hu=>k141 p15 hu
   let p17:=nn (fun hu=>k54 p9 hu p16)
   let p18:=fun hu=>k137 p17 hu
   let p19:=nn (fun hu=>k95 hu p18 a1)
   let p20:=fun hu=>k112 p19 hu
   let p21:=fun hu=>k343 hu p19
   let p22:=fun hu=>k728 hu a2 a3
   let p23:=fun hu=>k434 hu p22 a1
   let p24:=nn (fun hu=>k65 p21 p23 hu)
   let p25:=fun hu=>k155 hu p24
   let p26:=fun hu=>k213 p15 hu
   let p27:=nn (fun hu=>k100 p20 hu p26)
   let p28:=fun hu=>k297 p2 hu
   let p29:=nn (fun hu=>k593 p27 p28 hu p25)
   let p30:=fun hu=>k348 hu p29
   let p31:=nn (fun hu=>k714 p25 hu p30 a0 p23)
   k726 p20 p31 p30 a2 a3
  have k730:c 51 ≠ 2 → c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k723 hu a1 a2)
   let p1:=fun hu=>k165 p0 hu
   let p2:=nn (fun hu=>k41 hu a1 p1)
   let p3:=fun hu=>k190 hu p2
   let p4:=fun hu=>k177 p0 hu
   let p5:=nn (fun hu=>k666 hu p4)
   let p6:=fun hu=>k142 hu p5
   let p7:=nn (fun hu=>k29 p3 p6 hu)
   let p8:=nn (fun hu=>k727 hu p7 a2)
   let p9:=fun hu=>k105 p8 hu
   let p10:=fun hu=>k205 hu p2
   let p11:=fun hu=>k158 p8 hu
   let p12:=fun hu=>k252 p7 hu
   let p13:=nn (fun hu=>k57 p11 hu p12)
   let p14:=fun hu=>k239 hu p13
   let p15:=nn (fun hu=>k21 p10 p14 hu)
   let p16:=fun hu=>k141 p15 hu
   let p17:=nn (fun hu=>k54 p9 hu p16)
   let p18:=fun hu=>k137 p17 hu
   let p19:=nn (fun hu=>k95 hu p18 a0)
   let p20:=fun hu=>k112 p19 hu
   let p21:=fun hu=>k213 p15 hu
   let p22:=nn (fun hu=>k100 p20 hu p21)
   let p23:=nn (fun hu=>k729 hu a0 a1 a2)
   let p24:=fun hu=>k228 p23 hu
   let p25:=fun hu=>k70 p23 hu
   let p26:=fun hu=>k343 hu p19
   let p27:=fun hu=>k728 hu a1 a2
   let p28:=fun hu=>k434 hu p27 a0
   let p29:=nn (fun hu=>k65 p26 p28 hu)
   let p30:=fun hu=>k155 hu p29
   k593 p22 p24 p25 p30
  have k731:c 21 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k723 hu a0 a1)
   let p1:=fun hu=>k165 p0 hu
   let p2:=nn (fun hu=>k41 hu a0 p1)
   let p3:=fun hu=>k190 hu p2
   let p4:=fun hu=>k177 p0 hu
   let p5:=nn (fun hu=>k666 hu p4)
   let p6:=fun hu=>k142 hu p5
   let p7:=nn (fun hu=>k29 p3 p6 hu)
   let p8:=nn (fun hu=>k727 hu p7 a1)
   let p9:=fun hu=>k728 hu a0 a1
   let p10:=nn (fun hu=>k730 hu a0 a1)
   let p11:=fun hu=>k149 hu p10
   let p12:=nn (fun hu=>k35 hu p9 p11)
   let p13:=fun hu=>k303 hu p12
   let p14:=nn (fun hu=>k698 hu a1)
   let p15:=fun hu=>k210 p14 hu
   let p16:=nn (fun hu=>k16 p13 hu p15)
   let p17:=fun hu=>k301 p16 hu
   let p18:=fun hu=>k138 hu p10
   let p19:=nn (fun hu=>k54 hu p17 p18)
   k105 p8 p19
  have k732:c 28 = 0 → c 13 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k731 hu a1)
   let p1:=fun hu=>k191 hu p0
   let p2:=fun hu=>k105 hu a0
   let p3:=fun hu=>k727 p2 hu a1
   let p4:=nn (fun hu=>k29 hu p1 p3)
   let p5:=fun hu=>k250 p4 hu
   let p6:=nn (fun hu=>k698 hu a1)
   let p7:=fun hu=>k291 p6 hu
   let p8:=nn (fun hu=>k46 p2 hu p7)
   let p9:=fun hu=>k159 p8 hu
   let p10:=fun hu=>k139 hu a0
   let p11:=fun hu=>k206 hu p0
   let p12:=nn (fun hu=>k21 p10 p11 hu)
   let p13:=fun hu=>k240 p12 hu
   k57 p5 p9 p13
  have k733:c 18 = 1 → c 13 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k278 a0 hu
   let p1:=nn (fun hu=>k663 p0 hu)
   let p2:=fun hu=>k296 hu p1
   let p3:=nn (fun hu=>k698 hu a1)
   let p4:=fun hu=>k210 p3 hu
   let p5:=fun hu=>k15 hu p3
   let p6:=nn (fun hu=>k432 a0 hu p4 p5)
   let p7:=fun hu=>k48 p6 hu
   let p8:=fun hu=>k543 hu p2 p7
   k712 p8 p7 a1
  have k734:c 2 = 2 → c 28 ≠ 1 → c 53 = 2 → c 50 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k481 hu a1 a0 a2)
   let p1:=nn (fun hu=>k468 hu a1 a0 a2)
   let p2:=fun hu=>k111 a0 hu
   let p3:=fun hu=>k257 hu a2
   let p4:=nn (fun hu=>k471 a3 hu p1 p2 p3)
   k19 p0 p4
  have k735:c 26 = 2 → c 18 = 0 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k36 a1 hu
   let p1:=nn (fun hu=>k694 a0 hu a2)
   let p2:=fun hu=>k210 p1 hu
   let p3:=fun hu=>k291 p1 hu
   let p4:=nn (fun hu=>k731 hu a2)
   let p5:=fun hu=>k206 hu p4
   let p6:=fun hu=>k732 hu a2
   let p7:=fun hu=>k303 hu a1
   let p8:=nn (fun hu=>k16 p7 hu p2)
   let p9:=fun hu=>k301 p8 hu
   let p10:=nn (fun hu=>k54 p6 p9 hu)
   let p11:=fun hu=>k141 hu p10
   let p12:=nn (fun hu=>k21 hu p5 p11)
   let p13:=fun hu=>k238 p12 hu
   let p14:=fun hu=>k211 p12 hu
   let p15:=fun hu=>k138 p10 hu
   let p16:=fun hu=>k37 a1 hu
   let p17:=fun hu=>k434 hu p0 p15
   let p18:=nn (fun hu=>k670 p15 p16 hu p17)
   let p19:=fun hu=>k113 p18 hu
   let p20:=nn (fun hu=>k100 p14 p19 hu)
   let p21:=fun hu=>k257 hu p20
   let p22:=fun hu=>k315 hu a0
   let p23:=fun hu=>k52 hu a0
   let p24:=fun hu=>k298 p4 hu
   let p25:=fun hu=>k198 hu p20
   let p26:=nn (fun hu=>k92 hu p24 p25)
   let p27:=fun hu=>k734 hu p9 p20 p26
   let p28:=fun hu=>k719 hu p22 p23 p27 a2
   let p29:=fun hu=>k701 hu a0 p27 a2
   let p30:=fun hu=>k228 hu p26
   let p31:=fun hu=>k440 hu p28 p29 p30
   let p32:=nn (fun hu=>k714 p21 hu p31 p30 p17)
   let p33:=fun hu=>k10 hu p32
   let p34:=fun hu=>k442 p0 p2 p3 p13 hu p33 a2 p20
   let p35:=nn (fun hu=>k18 hu p34 p28)
   let p36:=fun hu=>k497 p9 hu a2 p20
   let p37:=fun hu=>k224 p1 hu
   let p38:=nn (fun hu=>k25 hu a2 p37)
   let p39:=fun hu=>k167 p38 hu
   let p40:=fun hu=>k397 p18 hu p20
   let p41:=fun hu=>k487 hu p39 a2 p40
   let p42:=fun hu=>k272 hu p26
   let p43:=fun hu=>k15 hu p1
   let p44:=fun hu=>k393 hu p13 p42 p30 p18 p36 p20
   let p45:=nn (fun hu=>k436 p36 p41 p29 p2 p42 p30 p13 p43 p44 hu p20)
   let p46:=fun hu=>k263 a0 hu
   let p47:=nn (fun hu=>k665 hu p46)
   let p48:=fun hu=>k123 hu p47
   let p49:=nn (fun hu=>k705 p45 hu p48)
   let p50:=fun hu=>k326 p49 hu
   let p51:=fun hu=>k621 hu a0 p50 p27
   let p52:=nn (fun hu=>k44 hu p51 p36)
   k170 p35 p52
  have k736:c 18 = 0 → c 13 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k36 a0 hu
   let p1:=nn (fun hu=>k698 hu a1)
   let p2:=fun hu=>k210 p1 hu
   let p3:=fun hu=>k291 p1 hu
   let p4:=nn (fun hu=>k731 hu a1)
   let p5:=fun hu=>k206 hu p4
   let p6:=fun hu=>k732 hu a1
   let p7:=fun hu=>k303 hu a0
   let p8:=nn (fun hu=>k16 p7 hu p2)
   let p9:=fun hu=>k301 p8 hu
   let p10:=nn (fun hu=>k54 p6 p9 hu)
   let p11:=fun hu=>k141 hu p10
   let p12:=nn (fun hu=>k21 hu p5 p11)
   let p13:=fun hu=>k238 p12 hu
   let p14:=fun hu=>k735 hu a0 a1
   let p15:=nn (fun hu=>k712 p14 hu a1)
   let p16:=fun hu=>k219 p15 hu
   let p17:=nn (fun hu=>k50 hu p16 p14)
   let p18:=fun hu=>k313 hu p17
   let p19:=fun hu=>k14 hu p1
   let p20:=nn (fun hu=>k398 p15 p19 a1 hu)
   let p21:=fun hu=>k201 hu p20
   let p22:=nn (fun hu=>k31 p18 hu p21)
   let p23:=fun hu=>k284 p22 hu
   let p24:=fun hu=>k211 p12 hu
   let p25:=fun hu=>k138 p10 hu
   let p26:=fun hu=>k37 a0 hu
   let p27:=fun hu=>k434 hu p0 p25
   let p28:=nn (fun hu=>k670 p25 p26 hu p27)
   let p29:=fun hu=>k113 p28 hu
   let p30:=nn (fun hu=>k100 p24 p29 hu)
   let p31:=fun hu=>k497 p9 hu a1 p30
   let p32:=nn (fun hu=>k44 hu p23 p31)
   let p33:=fun hu=>k170 hu p32
   let p34:=fun hu=>k702 hu p23 p21 a1
   let p35:=nn (fun hu=>k18 p33 hu p34)
   let p36:=fun hu=>k248 hu p35
   let p37:=fun hu=>k298 p4 hu
   let p38:=fun hu=>k198 hu p30
   let p39:=nn (fun hu=>k92 hu p37 p38)
   let p40:=fun hu=>k228 hu p39
   let p41:=fun hu=>k257 hu p30
   let p42:=fun hu=>k435 hu p36 p40 p41
   k442 p0 p2 p3 p13 p35 p42 a1 p30
  have k737:c 9 = 1 → c 53 = 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k733 hu a2
   let p1:=nn (fun hu=>k698 hu a2)
   let p2:=fun hu=>k210 p1 hu
   let p3:=fun hu=>k291 p1 hu
   let p4:=nn (fun hu=>k731 hu a2)
   let p5:=fun hu=>k206 hu p4
   let p6:=fun hu=>k213 hu a1
   let p7:=nn (fun hu=>k21 hu p5 p6)
   let p8:=fun hu=>k238 p7 hu
   let p9:=fun hu=>k248 hu a0
   let p10:=fun hu=>k298 p4 hu
   let p11:=fun hu=>k198 hu a1
   let p12:=nn (fun hu=>k92 hu p10 p11)
   let p13:=fun hu=>k228 hu p12
   let p14:=fun hu=>k257 hu a1
   let p15:=fun hu=>k435 hu p9 p13 p14
   k442 p0 p2 p3 p8 a0 p15 a2 a1
  have k738:c 3 ≠ 1 → c 53 = 2 → c 53 ≠ 0 → c 2 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k257 hu a1
   let p1:=nn (fun hu=>k731 hu a4)
   let p2:=fun hu=>k298 p1 hu
   let p3:=fun hu=>k198 hu a1
   let p4:=nn (fun hu=>k92 hu p2 p3)
   let p5:=fun hu=>k228 hu p4
   let p6:=fun hu=>k733 hu a4
   let p7:=fun hu=>k114 hu a1
   let p8:=fun hu=>k434 hu p6 p7
   let p9:=nn (fun hu=>k714 p0 hu a0 p5 p8)
   let p10:=fun hu=>k320 hu p9
   let p11:=nn (fun hu=>k5 hu a0 p10)
   let p12:=fun hu=>k247 p11 hu
   let p13:=fun hu=>k737 hu a1 a4
   let p14:=nn (fun hu=>k18 p12 p13 hu)
   let p15:=nn (fun hu=>k698 hu a4)
   let p16:=fun hu=>k224 p15 hu
   let p17:=nn (fun hu=>k25 hu a4 p16)
   let p18:=fun hu=>k167 p17 hu
   let p19:=nn (fun hu=>k433 p9 hu a0)
   let p20:=fun hu=>k233 p19 hu
   let p21:=fun hu=>k680 hu p18 p20 a4
   let p22:=fun hu=>k424 hu a1
   let p23:=nn (fun hu=>k98 hu p21 p22)
   let p24:=fun hu=>k102 hu p23
   let p25:=fun hu=>k172 p14 hu
   let p26:=nn (fun hu=>k44 p24 hu p25)
   let p27:=fun hu=>k340 p14 hu
   let p28:=fun hu=>k621 p26 hu p27 a3
   let p29:=nn (fun hu=>k712 p28 hu a4)
   let p30:=fun hu=>k219 p29 hu
   let p31:=nn (fun hu=>k719 p14 hu p30 a3 a4)
   let p32:=fun hu=>k14 hu p15
   let p33:=nn (fun hu=>k398 p29 p32 a4 hu)
   k201 p31 p33
  have k739:c 9 = 2 → c 42 ≠ 2 → c 52 ≠ 2 → c 2 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k698 hu a4)
   let p1:=fun hu=>k224 p0 hu
   let p2:=nn (fun hu=>k25 hu a4 p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k152 a0 hu
   let p5:=fun hu=>k680 hu p3 p4 a4
   let p6:=nn (fun hu=>k98 hu p5 a2)
   let p7:=fun hu=>k102 hu p6
   let p8:=fun hu=>k172 a0 hu
   let p9:=nn (fun hu=>k44 p7 hu p8)
   let p10:=fun hu=>k621 p9 hu a1 a3
   let p11:=nn (fun hu=>k712 p10 hu a4)
   let p12:=fun hu=>k219 p11 hu
   let p13:=nn (fun hu=>k719 a0 hu p12 a3 a4)
   let p14:=fun hu=>k14 hu p0
   let p15:=nn (fun hu=>k398 p11 p14 a4 hu)
   k201 p13 p15
  have k740:c 53 = 2 → c 53 ≠ 0 → c 2 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k738 hu a0 a1 a2 a3)
   let p1:=nn (fun hu=>k731 hu a3)
   let p2:=fun hu=>k298 p1 hu
   let p3:=fun hu=>k198 hu a0
   let p4:=nn (fun hu=>k92 hu p2 p3)
   let p5:=fun hu=>k228 hu p4
   let p6:=fun hu=>k348 p0 hu
   let p7:=nn (fun hu=>k69 p5 p6 hu)
   let p8:=fun hu=>k288 p7 hu
   let p9:=fun hu=>k424 hu a0
   let p10:=fun hu=>k739 hu p8 p9 a2 a3
   let p11:=nn (fun hu=>k440 p0 p10 hu p5)
   let p12:=fun hu=>k737 hu a0 a3
   let p13:=nn (fun hu=>k18 hu p12 p10)
   let p14:=fun hu=>k170 p13 hu
   let p15:=fun hu=>k690 p11 p14 hu a2
   let p16:=nn (fun hu=>k712 p15 hu a3)
   let p17:=fun hu=>k219 p16 hu
   let p18:=nn (fun hu=>k50 hu p17 p15)
   let p19:=fun hu=>k313 hu p18
   let p20:=fun hu=>k720 p11 hu p10 a2
   let p21:=nn (fun hu=>k698 hu a3)
   let p22:=fun hu=>k14 hu p21
   let p23:=nn (fun hu=>k398 p16 p22 a3 hu)
   let p24:=fun hu=>k201 hu p23
   k31 p19 p20 p24
  have k741:c 3 ≠ 1 → c 17 ≠ 2 → c 9 ≠ 2 → c 5 = 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k320 hu a3
   let p1:=nn (fun hu=>k5 hu a0 p0)
   let p2:=fun hu=>k247 p1 hu
   let p3:=nn (fun hu=>k18 p2 hu a2)
   let p4:=nn (fun hu=>k698 hu a4)
   let p5:=fun hu=>k224 p4 hu
   let p6:=nn (fun hu=>k25 hu a4 p5)
   let p7:=fun hu=>k167 p6 hu
   let p8:=nn (fun hu=>k433 a3 hu a0)
   let p9:=fun hu=>k233 p8 hu
   k689 p3 a1 p7 p9 a4
  have k742:c 24 = 1 → c 9 ≠ 2 → c 53 ≠ 0 → c 2 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k696 a0 hu a4)
   let p1:=fun hu=>k14 hu p0
   let p2:=nn (fun hu=>k398 a0 p1 a4 hu)
   let p3:=fun hu=>k201 hu p2
   let p4:=fun hu=>k740 hu a2 a3 a4
   let p5:=nn (fun hu=>k100 a2 hu p4)
   let p6:=fun hu=>k256 hu p5
   let p7:=fun hu=>k736 hu a4
   let p8:=fun hu=>k733 hu a4
   let p9:=nn (fun hu=>k35 p7 p8 hu)
   let p10:=fun hu=>k149 p9 hu
   let p11:=fun hu=>k640 hu p10 p6 a2
   let p12:=fun hu=>k434 hu p8 p10
   let p13:=nn (fun hu=>k65 p11 p12 hu)
   let p14:=fun hu=>k155 hu p13
   let p15:=nn (fun hu=>k58 hu p6 p14)
   let p16:=fun hu=>k259 hu p15
   let p17:=fun hu=>k439 hu p12 p14
   let p18:=nn (fun hu=>k8 p16 p17 hu)
   let p19:=nn (fun hu=>k741 hu p3 a1 p18 a4)
   let p20:=fun hu=>k350 p15 hu
   let p21:=nn (fun hu=>k440 p19 a1 hu p20)
   let p22:=fun hu=>k720 p21 hu a1 a3
   let p23:=nn (fun hu=>k31 hu p22 p3)
   let p24:=fun hu=>k219 a0 hu
   let p25:=fun hu=>k701 p21 hu a3 a4
   let p26:=nn (fun hu=>k50 hu p24 p25)
   k313 p23 p26
  have k743:c 9 ≠ 2 → c 53 ≠ 0 → c 2 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k740 hu a1 a2 a3
   let p1:=nn (fun hu=>k100 a1 hu p0)
   let p2:=fun hu=>k256 hu p1
   let p3:=fun hu=>k742 hu a0 a1 a2 a3
   let p4:=nn (fun hu=>k582 p2 hu p3 a3)
   let p5:=nn (fun hu=>k590 p4 hu p3)
   let p6:=fun hu=>k701 hu p5 a2 a3
   let p7:=fun hu=>k736 hu a3
   let p8:=fun hu=>k733 hu a3
   let p9:=nn (fun hu=>k35 p7 p8 hu)
   let p10:=fun hu=>k149 p9 hu
   let p11:=fun hu=>k640 hu p10 p2 a1
   let p12:=fun hu=>k434 hu p8 p10
   let p13:=nn (fun hu=>k65 p11 p12 hu)
   let p14:=fun hu=>k155 hu p13
   let p15:=nn (fun hu=>k58 hu p2 p14)
   let p16:=fun hu=>k350 p15 hu
   let p17:=fun hu=>k440 hu a0 p6 p16
   let p18:=fun hu=>k725 hu p4 a3
   let p19:=nn (fun hu=>k714 p14 hu p17 p16 p12)
   k741 p17 p18 a0 p19 a3
  have k744:c 53 = 0 → c 13 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k732 hu a1
   let p1:=fun hu=>k112 hu a0
   let p2:=fun hu=>k736 hu a1
   let p3:=fun hu=>k733 hu a1
   let p4:=nn (fun hu=>k35 p2 p3 hu)
   let p5:=fun hu=>k149 p4 hu
   let p6:=nn (fun hu=>k95 p1 hu p5)
   let p7:=fun hu=>k137 hu p6
   let p8:=fun hu=>k211 hu a0
   let p9:=nn (fun hu=>k731 hu a1)
   let p10:=fun hu=>k206 hu p9
   let p11:=nn (fun hu=>k21 p8 p10 hu)
   let p12:=fun hu=>k141 p11 hu
   k54 p0 p7 p12
  have k745:c 53 = 2 → c 28 ≠ 1 → c 2 = 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k481 hu a1 a2 a0)
   k737 p0 a0 a3
  have k746:c 9 ≠ 1 → c 30 ≠ 2 → c 3 ≠ 2 → c 53 = 1 → c 41 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k18 hu a0 a5)
   let p1:=fun hu=>k247 hu p0
   let p2:=nn (fun hu=>k5 p1 hu a2)
   let p3:=fun hu=>k449 hu p2 a5 a4
   let p4:=fun hu=>k338 p0 hu
   let p5:=fun hu=>k596 hu p4 a0 a2
   k593 a3 p3 p5 a1
  have k747:c 17 = 2 → c 13 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k315 a0 hu
   let p1:=nn (fun hu=>k712 p0 hu a1)
   let p2:=nn (fun hu=>k698 hu a1)
   let p3:=fun hu=>k14 hu p2
   let p4:=fun hu=>k201 a0 hu
   k398 p1 p3 a1 p4
  have k748:c 9 = 1 → c 9 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k744 hu a2
   let p1:=fun hu=>k737 a0 hu a2
   let p2:=nn (fun hu=>k100 p0 hu p1)
   let p3:=fun hu=>k733 hu a2
   let p4:=fun hu=>k736 hu a2
   let p5:=nn (fun hu=>k35 p4 p3 hu)
   let p6:=fun hu=>k149 p5 hu
   let p7:=fun hu=>k434 hu p3 p6
   let p8:=fun hu=>k256 hu p2
   let p9:=fun hu=>k640 hu p6 p8 p0
   let p10:=nn (fun hu=>k65 p9 p7 hu)
   let p11:=fun hu=>k155 hu p10
   let p12:=fun hu=>k439 hu p7 p11
   let p13:=nn (fun hu=>k743 a1 p0 hu a2)
   let p14:=fun hu=>k111 p13 hu
   let p15:=nn (fun hu=>k613 p2 p12 p11 a1 hu p14)
   let p16:=fun hu=>k747 hu a2
   let p17:=nn (fun hu=>k698 hu a2)
   let p18:=fun hu=>k224 p17 hu
   let p19:=nn (fun hu=>k25 hu a2 p18)
   let p20:=fun hu=>k167 p19 hu
   let p21:=nn (fun hu=>k689 a0 p16 p20 hu a2)
   k233 p15 p21
  have k749:c 14 ≠ 2 → c 9 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k744 hu a2
   let p1:=fun hu=>k733 hu a2
   let p2:=fun hu=>k736 hu a2
   let p3:=nn (fun hu=>k35 p2 p1 hu)
   let p4:=fun hu=>k149 p3 hu
   let p5:=fun hu=>k434 hu p1 p4
   let p6:=nn (fun hu=>k743 a1 p0 hu a2)
   let p7:=fun hu=>k111 p6 hu
   let p8:=fun hu=>k615 hu a1 p5 p4 a0 p7
   let p9:=nn (fun hu=>k731 hu a2)
   let p10:=fun hu=>k43 p9 hu
   let p11:=fun hu=>k614 hu a1 p5 p4 p0 a0 p10 p7
   let p12:=fun hu=>k745 hu p11 p6 a2
   k100 p0 p8 p12
  have k750:c 9 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k744 hu a1
   let p1:=fun hu=>k748 hu a0 a1
   let p2:=nn (fun hu=>k18 hu p1 a0)
   let p3:=fun hu=>k247 hu p2
   let p4:=nn (fun hu=>k749 hu a0 a1)
   let p5:=fun hu=>k330 hu p4
   let p6:=nn (fun hu=>k5 p3 hu p5)
   let p7:=nn (fun hu=>k743 a0 p0 hu a1)
   let p8:=fun hu=>k111 p7 hu
   let p9:=fun hu=>k449 hu p6 a0 p8
   let p10:=nn (fun hu=>k731 hu a1)
   let p11:=fun hu=>k298 p10 hu
   let p12:=nn (fun hu=>k92 p9 p11 hu)
   let p13:=fun hu=>k198 p12 hu
   let p14:=nn (fun hu=>k100 p0 hu p13)
   let p15:=fun hu=>k338 p2 hu
   let p16:=fun hu=>k596 hu p15 p1 p5
   let p17:=nn (fun hu=>k593 p14 p9 p16 hu)
   let p18:=fun hu=>k736 hu a1
   let p19:=fun hu=>k733 hu a1
   let p20:=nn (fun hu=>k35 p18 p19 hu)
   let p21:=fun hu=>k149 p20 hu
   let p22:=fun hu=>k256 hu p14
   let p23:=fun hu=>k640 hu p21 p22 p0
   let p24:=fun hu=>k434 hu p19 p21
   let p25:=nn (fun hu=>k65 p23 p24 hu)
   k155 p17 p25
  have k751:c 26 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k712 a0 hu a1)
   let p1:=fun hu=>k219 p0 hu
   let p2:=nn (fun hu=>k50 hu p1 a0)
   let p3:=fun hu=>k313 hu p2
   let p4:=nn (fun hu=>k750 hu a1)
   let p5:=fun hu=>k747 hu a1
   let p6:=nn (fun hu=>k702 p4 hu p5 a1)
   let p7:=fun hu=>k284 hu p6
   k31 p3 p7 p5
  have k752:c 13 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k736 hu a0
   let p1:=fun hu=>k733 hu a0
   let p2:=nn (fun hu=>k35 p0 p1 hu)
   let p3:=fun hu=>k149 p2 hu
   let p4:=nn (fun hu=>k750 hu a0)
   let p5:=fun hu=>k747 hu a0
   let p6:=nn (fun hu=>k702 p4 hu p5 a0)
   let p7:=fun hu=>k744 hu a0
   let p8:=nn (fun hu=>k751 hu a0)
   let p9:=fun hu=>k19 hu p4
   let p10:=fun hu=>k249 hu p4
   let p11:=fun hu=>k52 hu p8
   let p12:=nn (fun hu=>k719 p4 p5 p11 hu a0)
   let p13:=nn (fun hu=>k598 p6 hu p7 p8 p9 p10 p12)
   let p14:=fun hu=>k59 hu p13
   let p15:=fun hu=>k640 hu p3 p14 p7
   let p16:=fun hu=>k434 hu p1 p3
   let p17:=fun hu=>k155 p13 hu
   k65 p15 p16 p17
  have k753:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k26 a0 hu
   k752 p0
  have k754:c 19 = 1 → False :=fun a0=>
   let p0:=fun hu=>k134 hu a0
   k752 p0
  have k755:c 48 = 1 → False :=fun a0=>
   let p0:=fun hu=>k168 hu a0
   k752 p0
  have k756:c 7 = 1 → False :=fun a0=>
   let p0:=fun hu=>k15 a0 hu
   let p1:=fun hu=>k223 a0 hu
   k698 p0 p1
  have k757:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k265 hu a0
   k752 p0
  have k758:c 51 ≠ 2 → c 23 ≠ 2 → c 24 ≠ 0 → c 30 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k756 hu
   let p1:=fun hu=>k59 hu a3
   let p2:=fun hu=>k640 hu a0 p1 a4
   let p3:=fun hu=>k155 a3 hu
   let p4:=nn (fun hu=>k65 p2 hu p3)
   let p5:=nn (fun hu=>k434 p4 hu a0)
   let p6:=nn (fun hu=>k432 p5 a2 hu p0)
   let p7:=fun hu=>k210 hu p6
   let p8:=nn (fun hu=>k13 hu p0 p7)
   let p9:=fun hu=>k289 p8 hu
   let p10:=fun hu=>k257 a3 hu
   let p11:=nn (fun hu=>k100 a4 hu p10)
   let p12:=fun hu=>k113 hu p11
   let p13:=nn (fun hu=>k95 hu p12 a0)
   let p14:=fun hu=>k136 hu p13
   let p15:=fun hu=>k302 p6 hu
   let p16:=nn (fun hu=>k54 p14 hu p15)
   let p17:=fun hu=>k106 hu p16
   k46 p9 p17 a1
  have k759:c 28 = 1 → c 18 ≠ 2 → c 23 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k301 hu a0
   let p1:=fun hu=>k106 hu a0
   let p2:=nn (fun hu=>k46 hu p1 a2)
   let p3:=fun hu=>k289 hu p2
   let p4:=fun hu=>k756 hu
   let p5:=nn (fun hu=>k13 p3 p4 hu)
   let p6:=fun hu=>k210 p5 hu
   let p7:=nn (fun hu=>k16 hu p0 p6)
   let p8:=fun hu=>k432 hu a3 p6 p4
   let p9:=nn (fun hu=>k35 hu p8 a1)
   k303 p7 p9
  have k760:c 34 = 2 → c 24 ≠ 0 → c 30 = 2 → c 15 ≠ 1 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k323 hu a0
   let p1:=nn (fun hu=>k758 hu p0 a1 a2 a4)
   let p2:=fun hu=>k149 hu p1
   let p3:=fun hu=>k759 hu p2 p0 a1
   let p4:=fun hu=>k138 hu p1
   let p5:=nn (fun hu=>k54 hu p3 p4)
   let p6:=fun hu=>k105 hu p5
   let p7:=nn (fun hu=>k46 p6 hu p0)
   let p8:=fun hu=>k159 p7 hu
   let p9:=fun hu=>k139 hu p5
   let p10:=fun hu=>k257 a2 hu
   let p11:=nn (fun hu=>k100 a4 hu p10)
   let p12:=fun hu=>k212 hu p11
   let p13:=nn (fun hu=>k21 p9 p12 hu)
   let p14:=fun hu=>k240 p13 hu
   let p15:=nn (fun hu=>k57 hu p8 p14)
   let p16:=fun hu=>k145 p15 hu
   let p17:=fun hu=>k277 a0 hu
   let p18:=nn (fun hu=>k85 p16 hu p17)
   let p19:=fun hu=>k341 hu p18
   let p20:=fun hu=>k250 hu p15
   let p21:=nn (fun hu=>k29 p20 a3 hu)
   let p22:=fun hu=>k129 hu p21
   k659 p19 p22
  have k761:c 22 = 1 → c 17 ≠ 2 → c 52 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k284 hu a0
   let p1:=nn (fun hu=>k31 hu p0 a1)
   let p2:=fun hu=>k199 p1 hu
   let p3:=fun hu=>k755 hu
   let p4:=fun hu=>k103 a0 hu
   let p5:=nn (fun hu=>k98 a2 p4 hu)
   let p6:=fun hu=>k333 hu p5
   k87 p2 p3 p6
  have k762:c 22 = 0 → c 22 ≠ 2 → c 30 = 2 → c 9 ≠ 1 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k170 hu a0
   let p1:=nn (fun hu=>k18 p0 a3 hu)
   let p2:=fun hu=>k155 a2 hu
   let p3:=fun hu=>k59 hu a2
   let p4:=nn (fun hu=>k572 p1 p2 p3 hu)
   let p5:=fun hu=>k283 hu a0
   let p6:=nn (fun hu=>k386 a4 p5 a3 hu a1)
   let p7:=fun hu=>k281 p6 hu
   let p8:=fun hu=>k340 p1 hu
   let p9:=nn (fun hu=>k79 hu p7 p8)
   k286 p4 p9
  have k763:c 19 = 0 → c 53 = 1 → c 30 = 2 → c 9 ≠ 1 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k179 a0 hu
   let p1:=fun hu=>k161 a0 hu
   let p2:=nn (fun hu=>k662 p1 hu)
   let p3:=fun hu=>k317 p2 hu
   let p4:=fun hu=>k585 hu a3 p0 p3
   let p5:=fun hu=>k762 hu p4 a2 a3 a4
   let p6:=nn (fun hu=>k44 p5 hu p4)
   let p7:=nn (fun hu=>k761 p6 hu p0)
   let p8:=fun hu=>k33 hu p7
   let p9:=fun hu=>k352 a2 hu
   let p10:=fun hu=>k117 p7 hu
   let p11:=fun hu=>k101 a1 hu
   let p12:=fun hu=>k174 p6 hu
   let p13:=fun hu=>k625 hu p9 a1 p10 p11 p12
   let p14:=fun hu=>k226 a4 hu
   let p15:=nn (fun hu=>k661 hu p14)
   let p16:=fun hu=>k203 p15 hu
   let p17:=fun hu=>k430 hu p8 a3 p4 p13 p16
   let p18:=nn (fun hu=>k18 p17 a3 hu)
   let p19:=fun hu=>k155 a2 hu
   let p20:=fun hu=>k59 hu a2
   let p21:=fun hu=>k394 hu p10 p16
   let p22:=nn (fun hu=>k74 p21 p12 hu)
   let p23:=fun hu=>k326 p22 hu
   let p24:=nn (fun hu=>k79 hu p13 p23)
   let p25:=fun hu=>k286 hu p24
   k572 p18 p19 p20 p25
  have k764:c 29 = 0 → c 46 ≠ 2 → c 15 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k145 a0 hu
   let p1:=nn (fun hu=>k85 p0 hu a1)
   let p2:=fun hu=>k341 hu p1
   let p3:=fun hu=>k250 hu a0
   let p4:=nn (fun hu=>k29 p3 a2 hu)
   let p5:=fun hu=>k129 hu p4
   k659 p2 p5
  have k765:c 51 = 2 → c 28 ≠ 0 → c 18 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k149 hu a0
   let p1:=nn (fun hu=>k35 hu a2 p0)
   let p2:=fun hu=>k303 hu p1
   let p3:=fun hu=>k138 hu a0
   let p4:=nn (fun hu=>k54 a1 hu p3)
   let p5:=fun hu=>k301 hu p4
   k16 p2 p5 a3
  have k766:c 51 ≠ 2 → c 18 ≠ 1 → c 30 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k59 hu a2
   let p1:=fun hu=>k640 hu a0 p0 a3
   let p2:=fun hu=>k434 hu a1 a0
   let p3:=fun hu=>k155 a2 hu
   k65 p1 p2 p3
  have k767:c 18 ≠ 1 → c 29 ≠ 0 → c 8 ≠ 2 → c 23 ≠ 2 → c 30 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k766 hu a0 a4 a5)
   let p1:=nn (fun hu=>k765 p0 hu a0 a2)
   let p2:=fun hu=>k105 hu p1
   let p3:=nn (fun hu=>k46 p2 hu a3)
   let p4:=nn (fun hu=>k721 p0 a5 a0 hu a2)
   let p5:=fun hu=>k240 p4 hu
   let p6:=nn (fun hu=>k57 a1 hu p5)
   k159 p3 p6
  have k768:c 42 = 0 → c 30 = 2 → c 9 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k338 hu a0
   let p1:=fun hu=>k155 a1 hu
   let p2:=fun hu=>k59 hu a1
   let p3:=fun hu=>k286 hu a0
   let p4:=fun hu=>k572 hu p1 p2 p3
   k18 p0 a2 p4
  have k769:c 30 = 2 → c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k768 hu a0 a1
   let p1:=fun hu=>k352 a0 hu
   let p2:=fun hu=>k257 a0 hu
   let p3:=nn (fun hu=>k100 a3 hu p2)
   let p4:=fun hu=>k763 hu p3 a0 a1 a2
   let p5:=fun hu=>k754 hu
   let p6:=nn (fun hu=>k39 p4 p5 hu)
   let p7:=fun hu=>k271 hu p6
   let p8:=nn (fun hu=>k655 hu p7)
   let p9:=fun hu=>k118 p8 hu
   let p10:=fun hu=>k757 hu
   let p11:=nn (fun hu=>k63 p9 p10 hu)
   let p12:=fun hu=>k277 p11 hu
   let p13:=fun hu=>k177 a2 hu
   let p14:=nn (fun hu=>k666 hu p13)
   let p15:=fun hu=>k142 hu p14
   let p16:=fun hu=>k764 hu p12 p15
   let p17:=nn (fun hu=>k760 p11 hu a0 p15 a3)
   let p18:=fun hu=>k125 hu p17
   let p19:=fun hu=>k756 hu
   let p20:=nn (fun hu=>k13 p18 p19 hu)
   let p21:=fun hu=>k210 p20 hu
   let p22:=fun hu=>k323 hu p11
   let p23:=nn (fun hu=>k767 hu p16 p21 p22 a0 a3)
   let p24:=fun hu=>k242 p17 hu
   let p25:=fun hu=>k755 hu
   let p26:=nn (fun hu=>k87 p24 p25 hu)
   let p27:=fun hu=>k201 hu p26
   let p28:=fun hu=>k226 a2 hu
   let p29:=nn (fun hu=>k661 hu p28)
   let p30:=fun hu=>k203 p29 hu
   let p31:=nn (fun hu=>k437 p23 p27 hu p21 p19 p30)
   let p32:=fun hu=>k187 hu p31
   let p33:=fun hu=>k75 hu p31
   let p34:=fun hu=>k625 hu p1 p3 p32 p2 p33
   let p35:=fun hu=>k326 p31 hu
   k79 p0 p34 p35
  have k770:c 41 = 0 → c 37 ≠ 1 → c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=fun hu=>k226 a3 hu
   let p2:=nn (fun hu=>k661 hu p1)
   let p3:=fun hu=>k203 p2 hu
   let p4:=fun hu=>k272 a0 hu
   let p5:=fun hu=>k769 hu a2 a3 a4
   let p6:=fun hu=>k597 p4 a1 hu p5 a4 a2 a3
   k86 p0 p3 p6
  have k771:c 42 ≠ 0 → c 3 ≠ 2 → c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k769 hu a2 a3 a4
   let p1:=fun hu=>k594 hu p0 a4 a2 a1 a3
   let p2:=fun hu=>k370 hu a0 a2 p1
   let p3:=fun hu=>k596 hu a0 a2 a1
   let p4:=fun hu=>k770 hu p3 a2 a3 a4
   let p5:=fun hu=>k111 a3 hu
   let p6:=nn (fun hu=>k76 p4 hu p5)
   let p7:=fun hu=>k281 p6 hu
   let p8:=nn (fun hu=>k79 a0 p7 hu)
   let p9:=fun hu=>k326 hu p8
   let p10:=nn (fun hu=>k74 hu p2 p9)
   let p11:=fun hu=>k182 p10 hu
   let p12:=fun hu=>k131 p6 hu
   let p13:=fun hu=>k340 hu p8
   let p14:=fun hu=>k746 a2 p0 a1 hu p5 p13
   let p15:=nn (fun hu=>k100 a4 p14 hu)
   let p16:=fun hu=>k288 hu p8
   let p17:=nn (fun hu=>k69 hu p3 p16)
   let p18:=fun hu=>k228 p17 hu
   let p19:=fun hu=>k595 p15 p18 hu a2 a3
   k86 p11 p12 p19
  have k772:c 19 = 2 → c 52 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=nn (fun hu=>k662 hu p0)
   let p2:=fun hu=>k316 p1 hu
   let p3:=fun hu=>k181 a0 hu
   let p4:=nn (fun hu=>k98 a1 hu p3)
   let p5:=fun hu=>k309 hu p4
   k89 p2 p5 a2
  have k773:c 0 = 2 → c 8 ≠ 2 → c 28 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k757 hu
   let p1:=fun hu=>k119 a0 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k321 hu p2
   let p4:=fun hu=>k756 hu
   let p5:=fun hu=>k423 hu a1 p3 p4
   let p6:=nn (fun hu=>k54 a2 p5 hu)
   let p7:=fun hu=>k141 hu p6
   let p8:=nn (fun hu=>k21 hu a3 p7)
   let p9:=fun hu=>k275 p2 hu
   let p10:=fun hu=>k234 a0 hu
   let p11:=nn (fun hu=>k664 hu p10)
   let p12:=fun hu=>k254 p11 hu
   let p13:=nn (fun hu=>k85 p9 p12 hu)
   let p14:=fun hu=>k146 hu p13
   let p15:=nn (fun hu=>k384 hu p14 p3 p5 p7)
   k238 p8 p15
  have k774:c 53 = 1 → c 8 ≠ 2 → c 3 ≠ 2 → c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k113 hu a0
   let p1:=nn (fun hu=>k771 hu a2 a3 a4 a5)
   let p2:=fun hu=>k286 hu p1
   let p3:=fun hu=>k769 hu a3 a4 a5
   let p4:=fun hu=>k111 a4 hu
   let p5:=nn (fun hu=>k746 a3 p3 a2 a0 p4 hu)
   let p6:=fun hu=>k601 hu p2 p5 a5
   let p7:=nn (fun hu=>k95 hu p0 p6)
   let p8:=fun hu=>k136 hu p7
   let p9:=fun hu=>k212 hu a0
   let p10:=fun hu=>k773 hu a1 p8 p9
   let p11:=nn (fun hu=>k655 hu p10)
   let p12:=fun hu=>k270 p11 hu
   let p13:=fun hu=>k754 hu
   let p14:=nn (fun hu=>k39 p12 p13 hu)
   let p15:=fun hu=>k152 p5 hu
   let p16:=nn (fun hu=>k772 p14 hu p15)
   let p17:=fun hu=>k102 hu p16
   let p18:=fun hu=>k594 hu p3 a5 a3 a2 a4
   let p19:=nn (fun hu=>k44 p17 hu p18)
   let p20:=fun hu=>k284 hu p19
   let p21:=fun hu=>k331 hu p16
   let p22:=fun hu=>k755 hu
   let p23:=nn (fun hu=>k87 p21 p22 hu)
   let p24:=fun hu=>k201 hu p23
   let p25:=nn (fun hu=>k31 hu p20 p24)
   let p26:=fun hu=>k313 p25 hu
   let p27:=fun hu=>k598 p19 p3 a5 hu a3 a2 a4
   let p28:=nn (fun hu=>k50 p26 hu p27)
   let p29:=fun hu=>k219 hu p28
   let p30:=fun hu=>k244 hu p23
   let p31:=nn (fun hu=>k47 hu p29 p30)
   let p32:=fun hu=>k455 hu p5
   let p33:=fun hu=>k256 hu a0
   let p34:=nn (fun hu=>k58 hu p33 p3)
   let p35:=fun hu=>k259 hu p34
   let p36:=nn (fun hu=>k519 p32 p35 hu p33)
   let p37:=fun hu=>k68 hu p36
   let p38:=nn (fun hu=>k670 p6 hu p0 p37)
   let p39:=fun hu=>k279 p38 hu
   let p40:=nn (fun hu=>k663 hu p39)
   let p41:=fun hu=>k295 hu p40
   let p42:=fun hu=>k590 hu p27 p29
   let p43:=nn (fun hu=>k53 hu p41 p42)
   k292 p31 p43
  have k775:c 8 ≠ 2 → c 3 ≠ 2 → c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k752 hu)
   let p1:=fun hu=>k774 hu a0 a1 a2 a3 a4
   let p2:=nn (fun hu=>k100 a4 p1 hu)
   let p3:=nn (fun hu=>k441 p0 hu a3 p2)
   let p4:=fun hu=>k55 hu p3
   let p5:=fun hu=>k140 hu p3
   let p6:=fun hu=>k773 hu a0 p4 p5
   let p7:=nn (fun hu=>k655 hu p6)
   let p8:=fun hu=>k270 p7 hu
   let p9:=fun hu=>k754 hu
   let p10:=fun hu=>k769 hu a2 a3 a4
   let p11:=fun hu=>k594 hu p10 a4 a2 a1 a3
   let p12:=nn (fun hu=>k771 hu a1 a2 a3 a4)
   let p13:=fun hu=>k80 p12 hu
   let p14:=fun hu=>k280 hu p12
   let p15:=fun hu=>k286 hu p12
   let p16:=fun hu=>k756 hu
   let p17:=nn (fun hu=>k423 p3 a0 hu p16)
   let p18:=fun hu=>k158 p17 hu
   let p19:=fun hu=>k755 hu
   let p20:=fun hu=>k226 a3 hu
   let p21:=nn (fun hu=>k661 hu p20)
   let p22:=fun hu=>k203 p21 hu
   let p23:=nn (fun hu=>k431 a2 p11 hu p13 a0 p14 p15 p18 p19 p22 p2)
   let p24:=fun hu=>k308 p23 hu
   let p25:=fun hu=>k338 hu p12
   let p26:=nn (fun hu=>k18 p25 a2 hu)
   let p27:=fun hu=>k152 p26 hu
   let p28:=fun hu=>k772 hu p24 p27
   k39 p8 p9 p28
  have k776:c 51 = 1 → c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=fun hu=>k137 hu a0
   let p2:=fun hu=>k481 a1 p1 a2 hu
   k100 a3 p0 p2
  have k777:c 19 = 0 → c 14 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k161 a0 hu
   let p1:=nn (fun hu=>k662 p0 hu)
   let p2:=fun hu=>k317 p1 hu
   let p3:=fun hu=>k179 a0 hu
   let p4:=nn (fun hu=>k98 p3 hu a2)
   let p5:=fun hu=>k309 hu p4
   k443 p2 a1 p5
  have k778:c 18 ≠ 2 → c 53 = 2 → c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k776 hu a2 a3 a4
   let p1:=fun hu=>k114 hu a1
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k147 hu p2
   let p4:=nn (fun hu=>k35 p3 hu a0)
   let p5:=nn (fun hu=>k481 a2 hu a3 a1)
   let p6:=nn (fun hu=>k670 p1 a0 p0 hu)
   let p7:=fun hu=>k257 hu a1
   let p8:=nn (fun hu=>k403 p6 hu p7)
   let p9:=fun hu=>k319 hu p8
   let p10:=fun hu=>k68 p6 hu
   let p11:=fun hu=>k154 hu p6
   let p12:=fun hu=>k520 hu p9 p10 p11
   let p13:=fun hu=>k424 hu a1
   let p14:=fun hu=>k777 hu p12 p13
   let p15:=fun hu=>k754 hu
   let p16:=nn (fun hu=>k39 p14 p15 hu)
   let p17:=fun hu=>k271 hu p16
   let p18:=nn (fun hu=>k655 hu p17)
   let p19:=fun hu=>k118 p18 hu
   let p20:=fun hu=>k757 hu
   let p21:=nn (fun hu=>k63 p19 p20 hu)
   let p22:=fun hu=>k323 hu p21
   let p23:=nn (fun hu=>k759 p5 a0 p22 hu)
   let p24:=fun hu=>k242 p23 hu
   let p25:=fun hu=>k755 hu
   let p26:=nn (fun hu=>k87 p24 p25 hu)
   let p27:=fun hu=>k201 hu p26
   let p28:=fun hu=>k455 p8 hu
   let p29:=nn (fun hu=>k18 hu a2 p28)
   let p30:=fun hu=>k338 p29 hu
   let p31:=nn (fun hu=>k752 hu)
   let p32:=fun hu=>k425 hu p31 a3 a1
   let p33:=fun hu=>k165 a3 hu
   let p34:=nn (fun hu=>k41 p32 hu p33)
   let p35:=fun hu=>k298 p34 hu
   let p36:=fun hu=>k198 hu a1
   let p37:=nn (fun hu=>k92 hu p35 p36)
   let p38:=fun hu=>k272 hu p37
   let p39:=fun hu=>k111 a3 hu
   let p40:=nn (fun hu=>k76 p38 hu p39)
   let p41:=fun hu=>k281 p40 hu
   let p42:=nn (fun hu=>k79 p30 p41 hu)
   let p43:=fun hu=>k326 hu p42
   let p44:=fun hu=>k125 hu p23
   let p45:=fun hu=>k756 hu
   let p46:=nn (fun hu=>k13 p44 p45 hu)
   let p47:=fun hu=>k210 p46 hu
   let p48:=fun hu=>k226 a3 hu
   let p49:=nn (fun hu=>k661 hu p48)
   let p50:=fun hu=>k203 p49 hu
   k437 p4 p27 p43 p47 p45 p50
  have k779:c 53 = 2 → c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k481 a1 hu a2 a0)
   let p1:=nn (fun hu=>k778 hu a0 a1 a2 a3)
   let p2:=fun hu=>k305 hu p1
   let p3:=nn (fun hu=>k775 p2 hu a1 a2 a3)
   let p4:=fun hu=>k249 p3 hu
   let p5:=fun hu=>k38 hu p1
   let p6:=fun hu=>k114 hu a0
   let p7:=fun hu=>k434 hu p5 p6
   let p8:=fun hu=>k330 p3 hu
   let p9:=fun hu=>k165 a2 hu
   let p10:=fun hu=>k111 a2 hu
   k614 p0 p4 p7 p6 a3 p8 p9 p10
  have k780:c 18 = 2 → c 51 ≠ 2 → c 3 ≠ 1 → c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k779 hu a3 a4 a5
   let p1:=nn (fun hu=>k100 a5 hu p0)
   let p2:=fun hu=>k38 hu a0
   let p3:=fun hu=>k434 hu p2 a1
   let p4:=fun hu=>k766 a1 p2 hu a5
   let p5:=fun hu=>k439 hu p3 p4
   let p6:=fun hu=>k305 hu a0
   let p7:=nn (fun hu=>k775 p6 hu a3 a4 a5)
   let p8:=fun hu=>k249 p7 hu
   let p9:=fun hu=>k330 p7 hu
   let p10:=fun hu=>k111 a4 hu
   k613 p1 p5 p4 p8 p9 p10
  have k781:c 8 ≠ 2 → c 40 ≠ 2 → c 18 = 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k756 hu
   let p1:=nn (fun hu=>k432 a2 hu a0 p0)
   let p2:=fun hu=>k242 p1 hu
   let p3:=fun hu=>k755 hu
   let p4:=nn (fun hu=>k437 a2 hu a1 a0 p0 a3)
   let p5:=fun hu=>k201 p4 hu
   k87 p2 p3 p5
  have k782:c 51 ≠ 2 → c 3 ≠ 1 → c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k780 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k776 hu a2 a3 a4
   let p2:=nn (fun hu=>k670 a0 p0 p1 hu)
   let p3:=fun hu=>k769 hu a2 a3 a4
   let p4:=nn (fun hu=>k403 p2 hu p3)
   let p5:=fun hu=>k455 p4 hu
   let p6:=nn (fun hu=>k18 hu a2 p5)
   let p7:=fun hu=>k754 hu
   let p8:=fun hu=>k757 hu
   let p9:=nn (fun hu=>k95 hu p1 a0)
   let p10:=fun hu=>k136 hu p9
   let p11:=fun hu=>k338 p6 hu
   let p12:=fun hu=>k779 hu a2 a3 a4
   let p13:=nn (fun hu=>k100 a4 hu p12)
   let p14:=fun hu=>k256 hu p13
   let p15:=nn (fun hu=>k58 hu p14 p3)
   let p16:=fun hu=>k350 p15 hu
   let p17:=fun hu=>k111 a3 hu
   let p18:=nn (fun hu=>k746 a2 p3 hu p13 p17 p5)
   let p19:=fun hu=>k349 p18 hu
   let p20:=nn (fun hu=>k69 p16 hu p19)
   let p21:=fun hu=>k287 p20 hu
   let p22:=nn (fun hu=>k79 p11 p21 hu)
   let p23:=fun hu=>k326 hu p22
   let p24:=fun hu=>k147 hu p9
   let p25:=nn (fun hu=>k35 p24 hu p0)
   let p26:=fun hu=>k226 a3 hu
   let p27:=nn (fun hu=>k661 hu p26)
   let p28:=fun hu=>k203 p27 hu
   let p29:=nn (fun hu=>k781 hu p23 p25 p28)
   let p30:=fun hu=>k302 p29 hu
   let p31:=nn (fun hu=>k54 p10 hu p30)
   let p32:=fun hu=>k756 hu
   let p33:=fun hu=>k210 hu p29
   let p34:=nn (fun hu=>k13 hu p32 p33)
   let p35:=fun hu=>k125 p34 hu
   let p36:=nn (fun hu=>k759 p31 p0 hu p35)
   let p37:=fun hu=>k323 p36 hu
   let p38:=nn (fun hu=>k63 hu p8 p37)
   let p39:=fun hu=>k118 hu p38
   let p40:=nn (fun hu=>k655 p39 hu)
   let p41:=fun hu=>k271 p40 hu
   let p42:=nn (fun hu=>k39 hu p7 p41)
   let p43:=fun hu=>k548 p14 p0 p12 hu a1
   let p44:=nn (fun hu=>k777 p42 p43 hu)
   let p45:=fun hu=>k104 hu p44
   let p46:=nn (fun hu=>k430 p6 hu a2 p45 p21 p28)
   let p47:=fun hu=>k755 hu
   let p48:=fun hu=>k333 hu p44
   let p49:=nn (fun hu=>k87 hu p47 p48)
   k199 p46 p49
  have k783:c 34 = 2 → c 7 = 0 → c 51 = 2 → c 11 ≠ 1 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k149 hu a2
   let p1:=fun hu=>k323 hu a0
   let p2:=fun hu=>k125 a1 hu
   let p3:=fun hu=>k759 hu p0 p1 p2
   let p4:=fun hu=>k138 hu a2
   let p5:=nn (fun hu=>k54 hu p3 p4)
   let p6:=fun hu=>k139 hu p5
   let p7:=nn (fun hu=>k21 p6 a3 hu)
   let p8:=fun hu=>k277 a0 hu
   let p9:=fun hu=>k764 hu p8 a4
   let p10:=fun hu=>k289 a1 hu
   let p11:=nn (fun hu=>k46 p10 hu p1)
   let p12:=fun hu=>k159 p11 hu
   let p13:=nn (fun hu=>k57 p9 p12 hu)
   k240 p7 p13
  have k784:c 52 = 2 → c 42 ≠ 1 → c 9 = 0 → c 9 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k104 hu a0
   let p1:=nn (fun hu=>k430 a2 hu a3 p0 a1 a4)
   let p2:=fun hu=>k755 hu
   let p3:=fun hu=>k333 hu a0
   let p4:=nn (fun hu=>k87 hu p2 p3)
   k199 p1 p4
  have k785:c 3 ≠ 1 → c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k782 hu a0 a1 a2 a3)
   let p1:=fun hu=>k345 hu p0
   let p2:=fun hu=>k779 hu a1 a2 a3
   let p3:=nn (fun hu=>k100 a3 hu p2)
   let p4:=fun hu=>k256 hu p3
   let p5:=fun hu=>k520 hu a0 p1 p4
   let p6:=fun hu=>k769 hu a1 a2 a3
   let p7:=nn (fun hu=>k58 hu p4 p6)
   let p8:=fun hu=>k350 p7 hu
   let p9:=fun hu=>k111 a2 hu
   let p10:=fun hu=>k572 hu p1 p4 p8
   let p11:=nn (fun hu=>k746 a1 p6 hu p3 p9 p10)
   let p12:=fun hu=>k349 p11 hu
   let p13:=nn (fun hu=>k69 p8 hu p12)
   let p14:=fun hu=>k287 p13 hu
   let p15:=nn (fun hu=>k18 hu a1 p10)
   let p16:=fun hu=>k226 a2 hu
   let p17:=nn (fun hu=>k661 hu p16)
   let p18:=fun hu=>k203 p17 hu
   let p19:=fun hu=>k784 hu p14 p15 a1 p18
   let p20:=fun hu=>k777 hu p5 p19
   let p21:=fun hu=>k754 hu
   let p22:=nn (fun hu=>k39 p20 p21 hu)
   let p23:=fun hu=>k271 hu p22
   let p24:=nn (fun hu=>k655 hu p23)
   let p25:=fun hu=>k118 p24 hu
   let p26:=fun hu=>k757 hu
   let p27:=nn (fun hu=>k63 p25 p26 hu)
   let p28:=fun hu=>k212 hu p3
   let p29:=fun hu=>k177 a2 hu
   let p30:=nn (fun hu=>k666 hu p29)
   let p31:=fun hu=>k142 hu p30
   let p32:=fun hu=>k783 p27 hu p0 p28 p31
   let p33:=fun hu=>k756 hu
   let p34:=nn (fun hu=>k13 p32 p33 hu)
   let p35:=fun hu=>k210 p34 hu
   let p36:=fun hu=>k338 p15 hu
   let p37:=nn (fun hu=>k79 p36 p14 hu)
   let p38:=fun hu=>k326 hu p37
   let p39:=fun hu=>k781 p35 p38 hu p18
   let p40:=nn (fun hu=>k765 p0 hu p39 p35)
   let p41:=fun hu=>k105 hu p40
   let p42:=fun hu=>k323 hu p27
   let p43:=nn (fun hu=>k46 p41 hu p42)
   let p44:=fun hu=>k277 p27 hu
   let p45:=fun hu=>k764 hu p44 p31
   let p46:=nn (fun hu=>k721 p0 a3 p39 hu p35)
   let p47:=fun hu=>k240 p46 hu
   let p48:=nn (fun hu=>k57 p45 hu p47)
   k159 p43 p48
  have k786:c 9 ≠ 1 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k779 hu a0 a1 a2
   let p1:=nn (fun hu=>k100 a2 hu p0)
   let p2:=nn (fun hu=>k785 hu a0 a1 a2)
   let p3:=fun hu=>k348 p2 hu
   let p4:=fun hu=>k769 hu a0 a1 a2
   let p5:=nn (fun hu=>k593 p1 hu p3 p4)
   let p6:=fun hu=>k228 hu p5
   let p7:=fun hu=>k6 p2 hu
   let p8:=fun hu=>k111 a1 hu
   let p9:=nn (fun hu=>k746 a0 p4 p7 p1 p8 hu)
   let p10:=fun hu=>k601 hu p6 p9 a2
   let p11:=nn (fun hu=>k775 hu p7 a0 a1 a2)
   let p12:=fun hu=>k305 p11 hu
   let p13:=fun hu=>k776 hu a0 a1 a2
   let p14:=fun hu=>k319 p2 hu
   let p15:=fun hu=>k403 hu p14 p4
   k670 p10 p12 p13 p15
  have k787:c 8 = 2 → c 23 ≠ 2 → c 28 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k302 a0 hu
   let p1:=nn (fun hu=>k54 a2 hu p0)
   let p2:=fun hu=>k756 hu
   let p3:=fun hu=>k210 hu a0
   let p4:=nn (fun hu=>k13 hu p2 p3)
   let p5:=fun hu=>k125 p4 hu
   k759 p1 a3 a1 p5
  have k788:c 53 = 1 → c 51 ≠ 2 → c 18 ≠ 2 → c 3 ≠ 1 → c 22 ≠ 1 → c 49 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k256 hu a0
   let p1:=fun hu=>k101 a0 hu
   let p2:=fun hu=>k548 p0 a2 p1 hu a3
   let p3:=nn (fun hu=>k443 hu p2 a5)
   let p4:=fun hu=>k310 p3 hu
   let p5:=fun hu=>k777 hu p2 p4
   let p6:=fun hu=>k754 hu
   let p7:=nn (fun hu=>k39 p5 p6 hu)
   let p8:=fun hu=>k271 hu p7
   let p9:=nn (fun hu=>k655 hu p8)
   let p10:=fun hu=>k118 p9 hu
   let p11:=fun hu=>k757 hu
   let p12:=nn (fun hu=>k63 p10 p11 hu)
   let p13:=fun hu=>k323 hu p12
   let p14:=fun hu=>k113 hu a0
   let p15:=nn (fun hu=>k95 hu p14 a1)
   let p16:=fun hu=>k136 hu p15
   let p17:=fun hu=>k787 hu p13 p16 a2
   let p18:=nn (fun hu=>k670 a1 a2 p14 hu)
   let p19:=nn (fun hu=>k434 p18 hu a1)
   let p20:=nn (fun hu=>k781 p17 hu p19 a6)
   let p21:=fun hu=>k175 hu p20
   let p22:=nn (fun hu=>k44 hu a4 p21)
   let p23:=fun hu=>k283 hu p22
   let p24:=fun hu=>k304 hu p19
   let p25:=nn (fun hu=>k16 hu p24 p17)
   let p26:=fun hu=>k335 p25 hu
   let p27:=fun hu=>k278 p19 hu
   let p28:=nn (fun hu=>k663 p27 hu)
   let p29:=fun hu=>k296 hu p28
   let p30:=nn (fun hu=>k53 p26 hu p29)
   let p31:=fun hu=>k756 hu
   let p32:=nn (fun hu=>k432 p19 hu p17 p31)
   let p33:=fun hu=>k242 p32 hu
   let p34:=fun hu=>k498 hu p30 p33
   let p35:=fun hu=>k755 hu
   let p36:=nn (fun hu=>k87 p33 p35 hu)
   let p37:=fun hu=>k201 hu p36
   k31 p23 p34 p37
  have k789:c 51 ≠ 2 → c 18 ≠ 2 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k786 hu a2 a3)
   let p1:=fun hu=>k248 hu p0
   let p2:=nn (fun hu=>k752 hu)
   let p3:=fun hu=>k171 p0 hu
   let p4:=fun hu=>k151 p0 hu
   let p5:=fun hu=>k226 a2 hu
   let p6:=nn (fun hu=>k661 hu p5)
   let p7:=fun hu=>k203 p6 hu
   let p8:=fun hu=>k788 hu a0 a1 p1 p3 p4 p7
   let p9:=nn (fun hu=>k100 a3 p8 hu)
   let p10:=nn (fun hu=>k441 p2 hu a2 p9)
   let p11:=fun hu=>k137 p10 hu
   let p12:=nn (fun hu=>k670 a0 a1 p11 hu)
   let p13:=fun hu=>k68 p12 hu
   let p14:=fun hu=>k154 hu p12
   let p15:=fun hu=>k520 hu p1 p13 p14
   let p16:=nn (fun hu=>k443 hu p15 p4)
   let p17:=fun hu=>k91 hu p16
   let p18:=fun hu=>k339 p0 hu
   let p19:=fun hu=>k424 hu p9
   let p20:=fun hu=>k777 hu p15 p19
   let p21:=fun hu=>k754 hu
   let p22:=nn (fun hu=>k39 p20 p21 hu)
   let p23:=fun hu=>k271 hu p22
   let p24:=nn (fun hu=>k655 hu p23)
   let p25:=fun hu=>k118 p24 hu
   let p26:=fun hu=>k757 hu
   let p27:=nn (fun hu=>k63 p25 p26 hu)
   let p28:=fun hu=>k323 hu p27
   let p29:=fun hu=>k55 hu p10
   let p30:=fun hu=>k787 hu p28 p29 a1
   let p31:=fun hu=>k425 hu p2 a2 p9
   let p32:=fun hu=>k165 a2 hu
   let p33:=nn (fun hu=>k41 p31 hu p32)
   let p34:=fun hu=>k298 p33 hu
   let p35:=fun hu=>k198 hu p9
   let p36:=nn (fun hu=>k92 hu p34 p35)
   let p37:=fun hu=>k272 hu p36
   let p38:=fun hu=>k228 hu p36
   let p39:=fun hu=>k140 hu p10
   let p40:=fun hu=>k213 hu p9
   let p41:=nn (fun hu=>k21 hu p39 p40)
   let p42:=fun hu=>k238 p41 hu
   let p43:=fun hu=>k756 hu
   let p44:=fun hu=>k755 hu
   let p45:=nn (fun hu=>k436 hu p17 p18 p30 p37 p38 p42 p43 p44 p7 p9)
   let p46:=nn (fun hu=>k434 p12 hu a0)
   let p47:=nn (fun hu=>k781 p30 hu p46 p7)
   k175 p45 p47
  have k790:c 18 = 1 → c 8 ≠ 2 → c 22 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k781 a1 hu a0 a3)
   let p1:=fun hu=>k175 hu p0
   let p2:=nn (fun hu=>k44 hu a2 p1)
   let p3:=fun hu=>k283 hu p2
   let p4:=fun hu=>k304 hu a0
   let p5:=nn (fun hu=>k16 hu p4 a1)
   let p6:=fun hu=>k335 p5 hu
   let p7:=fun hu=>k278 a0 hu
   let p8:=nn (fun hu=>k663 p7 hu)
   let p9:=fun hu=>k296 hu p8
   let p10:=nn (fun hu=>k53 p6 hu p9)
   let p11:=fun hu=>k756 hu
   let p12:=nn (fun hu=>k432 a0 hu a1 p11)
   let p13:=fun hu=>k242 p12 hu
   let p14:=fun hu=>k498 hu p10 p13
   let p15:=nn (fun hu=>k31 p3 p14 hu)
   let p16:=fun hu=>k755 hu
   let p17:=nn (fun hu=>k87 p13 p16 hu)
   k201 p15 p17
  have k791:c 51 = 2 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k786 hu a1 a2)
   let p1:=fun hu=>k248 hu p0
   let p2:=fun hu=>k345 hu a0
   let p3:=fun hu=>k114 a0 hu
   let p4:=nn (fun hu=>k100 a2 hu p3)
   let p5:=fun hu=>k256 hu p4
   let p6:=fun hu=>k520 hu p1 p2 p5
   let p7:=fun hu=>k151 p0 hu
   let p8:=nn (fun hu=>k443 hu p6 p7)
   let p9:=fun hu=>k310 p8 hu
   let p10:=fun hu=>k777 hu p6 p9
   let p11:=fun hu=>k754 hu
   let p12:=nn (fun hu=>k39 p10 p11 hu)
   let p13:=fun hu=>k271 hu p12
   let p14:=nn (fun hu=>k655 hu p13)
   let p15:=fun hu=>k118 p14 hu
   let p16:=fun hu=>k757 hu
   let p17:=nn (fun hu=>k63 p15 p16 hu)
   let p18:=fun hu=>k212 hu p4
   let p19:=fun hu=>k177 a1 hu
   let p20:=nn (fun hu=>k666 hu p19)
   let p21:=fun hu=>k142 hu p20
   let p22:=fun hu=>k783 p17 hu a0 p18 p21
   let p23:=fun hu=>k756 hu
   let p24:=nn (fun hu=>k13 p22 p23 hu)
   let p25:=fun hu=>k210 p24 hu
   let p26:=fun hu=>k171 p0 hu
   let p27:=fun hu=>k226 a1 hu
   let p28:=nn (fun hu=>k661 hu p27)
   let p29:=fun hu=>k203 p28 hu
   let p30:=fun hu=>k790 hu p25 p26 p29
   let p31:=nn (fun hu=>k765 a0 hu p30 p25)
   let p32:=fun hu=>k105 hu p31
   let p33:=fun hu=>k323 hu p17
   let p34:=nn (fun hu=>k46 p32 hu p33)
   let p35:=fun hu=>k277 p17 hu
   let p36:=fun hu=>k764 hu p35 p21
   let p37:=nn (fun hu=>k721 a0 a2 p30 hu p25)
   let p38:=fun hu=>k240 p37 hu
   let p39:=nn (fun hu=>k57 p36 hu p38)
   k159 p34 p39
  have k792:c 28 = 0 → c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k136 a0 hu
   let p1:=fun hu=>k791 hu a1 a2
   let p2:=nn (fun hu=>k95 p0 hu p1)
   let p3:=fun hu=>k113 p2 hu
   let p4:=nn (fun hu=>k732 a0 hu)
   let p5:=fun hu=>k55 a0 hu
   let p6:=fun hu=>k441 p4 p5 a1 hu
   k100 a2 p3 p6
  have k793:c 53 = 1 → c 28 ≠ 0 → c 36 ≠ 1 → c 8 ≠ 2 → c 51 ≠ 2 → c 49 ≠ 1 → c 9 ≠ 2 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k212 hu a0
   let p1:=fun hu=>k773 hu a3 a1 p0
   let p2:=nn (fun hu=>k655 hu p1)
   let p3:=fun hu=>k270 p2 hu
   let p4:=fun hu=>k754 hu
   let p5:=nn (fun hu=>k615 a0 a6 a2 a4 hu a7)
   let p6:=fun hu=>k233 p5 hu
   let p7:=nn (fun hu=>k89 hu a5 p6)
   let p8:=fun hu=>k308 p7 hu
   let p9:=fun hu=>k772 hu p8 p6
   k39 p3 p4 p9
  have k794:c 2 = 2 → c 53 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k791 hu a0 a1
   let p1:=nn (fun hu=>k789 p0 hu a0 a1)
   let p2:=fun hu=>k305 hu p1
   let p3:=fun hu=>k792 hu a0 a1
   let p4:=nn (fun hu=>k752 hu)
   let p5:=fun hu=>k38 hu p1
   let p6:=fun hu=>k434 hu p5 p0
   let p7:=nn (fun hu=>k786 hu a0 a1)
   let p8:=fun hu=>k151 p7 hu
   let p9:=fun hu=>k19 p7 hu
   let p10:=fun hu=>k111 a0 hu
   let p11:=fun hu=>k793 hu p3 p6 p2 p0 p8 p9 p10
   let p12:=nn (fun hu=>k100 a1 p11 hu)
   let p13:=nn (fun hu=>k441 p4 hu a0 p12)
   let p14:=fun hu=>k140 hu p13
   let p15:=fun hu=>k773 hu p2 p3 p14
   let p16:=nn (fun hu=>k655 hu p15)
   let p17:=fun hu=>k754 hu
   let p18:=fun hu=>k165 a0 hu
   let p19:=nn (fun hu=>k614 p13 p9 p6 p0 a1 hu p18 p10)
   let p20:=fun hu=>k233 p19 hu
   let p21:=nn (fun hu=>k89 hu p8 p20)
   let p22:=fun hu=>k308 p21 hu
   let p23:=fun hu=>k772 hu p22 p20
   let p24:=nn (fun hu=>k39 hu p17 p23)
   k270 p16 p24
  have k795:c 17 ≠ 1 → c 26 ≠ 1 → c 31 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k31 hu a0 a3)
   let p1:=fun hu=>k313 p0 hu
   let p2:=fun hu=>k378 hu a2 a0
   k50 p1 a1 p2
  have k796:c 17 = 1 → c 47 = 1 → c 42 ≠ 0 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=nn (fun hu=>k705 a1 hu p0)
   let p2:=fun hu=>k720 hu a0 a3 a4
   let p3:=nn (fun hu=>k79 a2 p2 hu)
   k326 p1 p3
  have k797:c 47 = 1 → c 42 ≠ 0 → c 9 ≠ 2 → c 48 = 2 → c 18 ≠ 1 → c 8 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k245 hu a0
   let p1:=nn (fun hu=>k658 p0 hu)
   let p2:=fun hu=>k269 p1 hu
   let p3:=fun hu=>k796 hu a0 a1 a2 a6
   let p4:=fun hu=>k378 hu p2 p3
   let p5:=fun hu=>k201 hu a3
   let p6:=nn (fun hu=>k795 p3 hu p2 p5)
   let p7:=fun hu=>k219 hu p6
   let p8:=fun hu=>k590 hu p4 p7
   let p9:=fun hu=>k244 hu a3
   let p10:=nn (fun hu=>k47 hu p7 p9)
   let p11:=fun hu=>k292 p10 hu
   k438 p8 p11 a4 a5
  have k798:c 26 = 1 → c 24 ≠ 2 → c 18 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k52 a0 hu
   let p1:=fun hu=>k219 hu a0
   let p2:=fun hu=>k590 hu p0 p1
   let p3:=nn (fun hu=>k47 hu p1 a1)
   let p4:=fun hu=>k292 p3 hu
   k438 p2 p4 a2 a3
  have k799:c 42 ≠ 1 → c 41 ≠ 0 → c 3 = 1 → c 42 ≠ 0 → c 9 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k79 a3 a0 hu)
   let p1:=fun hu=>k282 hu p0
   let p2:=nn (fun hu=>k76 a1 hu p1)
   let p3:=fun hu=>k449 hu a2 a4 p1
   let p4:=nn (fun hu=>k92 p3 hu a5)
   k273 p2 p4
  have k800:c 9 ≠ 2 → c 48 = 2 → c 22 ≠ 0 → c 9 ≠ 1 → c 3 ≠ 2 → c 18 ≠ 1 → c 8 ≠ 2 → c 50 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k18 hu a3 a0)
   let p1:=fun hu=>k338 p0 hu
   let p2:=fun hu=>k797 hu p1 a0 a1 a5 a6 a8
   let p3:=fun hu=>k645 hu p2 a8
   let p4:=fun hu=>k247 hu p0
   let p5:=nn (fun hu=>k5 p4 hu a4)
   let p6:=nn (fun hu=>k799 hu p3 p5 p1 a0 a7)
   let p7:=fun hu=>k720 p6 hu a0 a8
   let p8:=fun hu=>k244 hu a1
   let p9:=fun hu=>k798 hu p8 a5 a6
   let p10:=fun hu=>k201 hu a1
   let p11:=nn (fun hu=>k795 p7 p9 hu p10)
   let p12:=nn (fun hu=>k490 p6 p2 p3 hu)
   k187 p11 p12
  have k801:c 14 = 2 → c 19 = 2 → c 18 ≠ 1 → c 8 ≠ 2 → c 50 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k233 a0 hu
   let p1:=nn (fun hu=>k772 a1 hu p0)
   let p2:=fun hu=>k102 hu p1
   let p3:=fun hu=>k331 hu p1
   let p4:=fun hu=>k755 hu
   let p5:=nn (fun hu=>k87 p3 p4 hu)
   let p6:=fun hu=>k308 hu p1
   let p7:=nn (fun hu=>k89 p6 hu p0)
   let p8:=fun hu=>k151 hu p7
   let p9:=fun hu=>k330 hu a0
   let p10:=nn (fun hu=>k800 hu p5 p2 p8 p9 a2 a3 a4 a5)
   let p11:=fun hu=>k172 p10 hu
   let p12:=nn (fun hu=>k44 p2 hu p11)
   let p13:=fun hu=>k284 hu p12
   let p14:=fun hu=>k201 hu p5
   let p15:=nn (fun hu=>k31 hu p13 p14)
   let p16:=fun hu=>k244 hu p5
   let p17:=fun hu=>k798 hu p16 a2 a3
   let p18:=fun hu=>k340 p10 hu
   let p19:=fun hu=>k621 p12 hu p18 a5
   let p20:=nn (fun hu=>k50 hu p17 p19)
   k313 p15 p20
  have k802:c 9 = 2 → c 26 ≠ 2 → c 19 = 2 → c 18 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k152 a0 hu
   let p1:=nn (fun hu=>k772 a2 hu p0)
   let p2:=fun hu=>k102 hu p1
   let p3:=fun hu=>k172 a0 hu
   let p4:=nn (fun hu=>k44 p2 hu p3)
   let p5:=fun hu=>k284 hu p4
   let p6:=fun hu=>k369 hu a1 p5
   let p7:=fun hu=>k331 hu p1
   let p8:=fun hu=>k755 hu
   let p9:=nn (fun hu=>k87 p7 p8 hu)
   let p10:=fun hu=>k201 hu p9
   let p11:=nn (fun hu=>k795 p5 hu p6 p10)
   let p12:=fun hu=>k244 hu p9
   k798 p11 p12 a3 a4
  have k803:c 9 ≠ 1 → c 41 ≠ 0 → c 42 ≠ 1 → c 48 = 2 → c 22 ≠ 0 → c 9 ≠ 2 → c 18 ≠ 1 → c 8 ≠ 2 → c 50 ≠ 2 → c 51 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k18 hu a0 a5)
   let p1:=fun hu=>k338 p0 hu
   let p2:=nn (fun hu=>k79 p1 a2 hu)
   let p3:=fun hu=>k282 hu p2
   let p4:=nn (fun hu=>k76 a1 hu p3)
   let p5:=fun hu=>k434 hu a6 a9
   let p6:=fun hu=>k766 a9 a6 hu a10
   let p7:=fun hu=>k439 hu p5 p6
   let p8:=fun hu=>k794 hu a10
   let p9:=nn (fun hu=>k800 a5 a3 a4 a0 hu a6 a7 a8 p8)
   let p10:=fun hu=>k330 p9 hu
   let p11:=fun hu=>k628 hu p7 p6 p3 a5 p10
   let p12:=nn (fun hu=>k92 p11 hu a8)
   k273 p4 p12
  have k804:c 48 = 2 → c 17 ≠ 0 → c 22 ≠ 0 → c 9 ≠ 2 → c 14 ≠ 2 → c 18 ≠ 1 → c 8 ≠ 2 → c 50 ≠ 2 → c 51 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k201 hu a0
   let p1:=nn (fun hu=>k31 a1 hu p0)
   let p2:=fun hu=>k284 p1 hu
   let p3:=nn (fun hu=>k44 a2 p2 hu)
   let p4:=fun hu=>k175 p3 hu
   let p5:=fun hu=>k116 p1 hu
   let p6:=fun hu=>k705 hu p4 p5
   let p7:=fun hu=>k794 hu a9
   let p8:=fun hu=>k645 hu p6 p7
   let p9:=fun hu=>k766 a8 a5 hu a9
   let p10:=fun hu=>k720 hu p1 a3 p7
   let p11:=nn (fun hu=>k803 hu p8 p10 a0 a2 a3 a5 a6 a7 a8 a9)
   let p12:=fun hu=>k248 hu p11
   let p13:=fun hu=>k433 hu a4 p12
   let p14:=fun hu=>k434 hu a5 a8
   let p15:=nn (fun hu=>k714 p9 p13 p12 hu p14)
   let p16:=fun hu=>k228 p15 hu
   let p17:=nn (fun hu=>k92 p16 hu a7)
   let p18:=fun hu=>k273 hu p17
   let p19:=fun hu=>k286 p15 hu
   let p20:=nn (fun hu=>k79 p19 p10 hu)
   let p21:=fun hu=>k282 hu p20
   k76 p8 p18 p21
  have k805:c 37 = 0 → c 41 ≠ 0 → c 42 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k228 a0 hu
   let p1:=nn (fun hu=>k92 p0 hu a3)
   let p2:=fun hu=>k273 hu p1
   let p3:=fun hu=>k286 a0 hu
   let p4:=nn (fun hu=>k79 p3 a2 hu)
   let p5:=fun hu=>k282 hu p4
   k76 a1 p2 p5
  have k806:c 17 ≠ 0 → c 22 ≠ 0 → c 9 ≠ 2 → c 14 ≠ 2 → c 18 ≠ 1 → c 8 ≠ 2 → c 53 = 2 → c 51 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k257 hu a6
   let p1:=fun hu=>k755 hu
   let p2:=fun hu=>k198 hu a6
   let p3:=fun hu=>k804 hu a0 a1 a2 a3 a4 a5 p2 a7 a8
   let p4:=nn (fun hu=>k87 hu p1 p3)
   let p5:=fun hu=>k331 p4 hu
   let p6:=fun hu=>k424 hu a6
   let p7:=nn (fun hu=>k98 p5 hu p6)
   let p8:=fun hu=>k103 hu p7
   let p9:=nn (fun hu=>k44 a1 p8 hu)
   let p10:=fun hu=>k285 hu p9
   let p11:=nn (fun hu=>k31 a0 hu p10)
   let p12:=fun hu=>k794 hu a8
   let p13:=fun hu=>k720 hu p11 a2 p12
   let p14:=fun hu=>k175 p9 hu
   let p15:=fun hu=>k116 p11 hu
   let p16:=fun hu=>k705 hu p14 p15
   let p17:=fun hu=>k645 hu p16 p12
   let p18:=fun hu=>k805 hu p17 p13 p2
   let p19:=fun hu=>k440 hu a2 p13 p18
   let p20:=fun hu=>k434 hu a4 a7
   let p21:=nn (fun hu=>k714 p0 hu p19 p18 p20)
   k433 p21 a3 p19
  have k807:c 17 = 0 → c 26 ≠ 2 → c 18 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k32 a0 hu
   let p1:=fun hu=>k369 hu a1 p0
   let p2:=fun hu=>k33 a0 hu
   let p3:=nn (fun hu=>k795 p0 hu p1 p2)
   let p4:=nn (fun hu=>k798 p3 hu a2 a3)
   let p5:=fun hu=>k199 a0 hu
   let p6:=fun hu=>k755 hu
   let p7:=nn (fun hu=>k87 p5 p6 hu)
   k244 p4 p7
  have k808:c 26 ≠ 2 → c 19 = 2 → c 18 ≠ 1 → c 8 ≠ 2 → c 53 = 2 → c 51 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k807 hu a0 a2 a3
   let p1:=fun hu=>k802 hu a0 a1 a2 a3
   let p2:=fun hu=>k198 hu a4
   let p3:=fun hu=>k794 hu a6
   let p4:=fun hu=>k801 hu a1 a2 a3 p2 p3
   let p5:=nn (fun hu=>k806 p0 hu p1 p4 a2 a3 a4 a5 a6)
   let p6:=fun hu=>k173 p5 hu
   let p7:=fun hu=>k257 hu a4
   let p8:=fun hu=>k170 hu p5
   let p9:=nn (fun hu=>k18 p8 hu p1)
   let p10:=fun hu=>k248 hu p9
   let p11:=fun hu=>k433 hu p4 p10
   let p12:=fun hu=>k434 hu a2 a5
   let p13:=nn (fun hu=>k714 p7 p11 p10 hu p12)
   let p14:=fun hu=>k339 p9 hu
   let p15:=nn (fun hu=>k805 p13 hu p14 p2)
   let p16:=nn (fun hu=>k645 p15 hu p3)
   let p17:=fun hu=>k183 hu p16
   let p18:=fun hu=>k280 p15 hu
   let p19:=nn (fun hu=>k79 p18 p14 hu)
   let p20:=fun hu=>k326 hu p19
   k74 p6 p17 p20
  have k809:c 22 = 0 → c 9 ≠ 2 → c 17 ≠ 2 → c 14 ≠ 2 → c 18 ≠ 1 → c 50 ≠ 2 → c 51 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k283 hu a0
   let p1:=nn (fun hu=>k31 p0 hu a2)
   let p2:=fun hu=>k766 a6 a4 hu a7
   let p3:=fun hu=>k170 hu a0
   let p4:=nn (fun hu=>k18 p3 hu a1)
   let p5:=fun hu=>k248 hu p4
   let p6:=fun hu=>k433 hu a3 p5
   let p7:=fun hu=>k434 hu a4 a6
   let p8:=nn (fun hu=>k714 p2 p6 p5 hu p7)
   let p9:=fun hu=>k339 p4 hu
   let p10:=nn (fun hu=>k805 p8 hu p9 a5)
   let p11:=fun hu=>k794 hu a7
   let p12:=nn (fun hu=>k645 p10 hu p11)
   let p13:=fun hu=>k280 p10 hu
   k796 p1 p12 p13 a1 p11
  have k810:c 9 ≠ 2 → c 19 = 2 → c 18 ≠ 1 → c 8 ≠ 2 → c 53 = 2 → c 51 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k257 hu a4
   let p1:=fun hu=>k198 hu a4
   let p2:=fun hu=>k794 hu a6
   let p3:=fun hu=>k801 hu a1 a2 a3 p1 p2
   let p4:=nn (fun hu=>k808 hu a1 a2 a3 a4 a5 a6)
   let p5:=fun hu=>k315 hu p4
   let p6:=fun hu=>k809 hu a0 p5 p3 a2 p1 a5 a6
   let p7:=nn (fun hu=>k806 hu p6 a0 p3 a2 a3 a4 a5 a6)
   let p8:=fun hu=>k32 p7 hu
   let p9:=nn (fun hu=>k378 p4 hu p8)
   let p10:=fun hu=>k187 p9 hu
   let p11:=fun hu=>k263 p4 hu
   let p12:=nn (fun hu=>k665 hu p11)
   let p13:=fun hu=>k123 hu p12
   let p14:=fun hu=>k705 hu p10 p13
   let p15:=fun hu=>k645 hu p14 p2
   let p16:=fun hu=>k690 hu p6 p4 p2
   let p17:=fun hu=>k199 p7 hu
   let p18:=fun hu=>k755 hu
   let p19:=nn (fun hu=>k87 p17 p18 hu)
   let p20:=nn (fun hu=>k803 hu p15 p16 p19 p6 a0 a2 a3 p1 a5 a6)
   let p21:=fun hu=>k248 hu p20
   let p22:=fun hu=>k433 hu p3 p21
   let p23:=fun hu=>k805 hu p15 p16 p1
   let p24:=fun hu=>k434 hu a2 a5
   k714 p0 p22 p21 p23 p24
  have k811:c 19 = 2 → c 18 ≠ 1 → c 8 ≠ 2 → c 53 = 2 → c 51 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k808 hu a0 a1 a2 a3 a4 a5)
   let p1:=nn (fun hu=>k810 hu a0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k340 p1 hu
   let p3:=fun hu=>k794 hu a5
   let p4:=fun hu=>k621 hu p0 p2 p3
   let p5:=fun hu=>k172 p1 hu
   let p6:=nn (fun hu=>k44 hu p4 p5)
   let p7:=fun hu=>k152 p1 hu
   let p8:=nn (fun hu=>k772 a0 hu p7)
   k102 p6 p8
  have k812:c 19 ≠ 2 → c 8 ≠ 2 → c 11 ≠ 2 → c 28 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k754 hu
   let p1:=nn (fun hu=>k39 hu p0 a0)
   let p2:=fun hu=>k270 hu p1
   let p3:=nn (fun hu=>k655 p2 hu)
   let p4:=nn (fun hu=>k773 p3 a1 a3 hu)
   let p5:=nn (fun hu=>k752 hu)
   let p6:=nn (fun hu=>k421 hu a4 p5 a0 a2)
   k140 p4 p6
  have k813:c 22 ≠ 1 → c 29 ≠ 0 → c 9 ≠ 2 → c 18 = 1 → c 8 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k304 hu a3
   let p1:=nn (fun hu=>k16 hu p0 a4)
   let p2:=fun hu=>k335 p1 hu
   let p3:=fun hu=>k278 a3 hu
   let p4:=nn (fun hu=>k663 p3 hu)
   let p5:=fun hu=>k296 hu p4
   let p6:=nn (fun hu=>k53 p2 hu p5)
   let p7:=fun hu=>k756 hu
   let p8:=nn (fun hu=>k432 a3 hu a4 p7)
   let p9:=fun hu=>k242 p8 hu
   let p10:=fun hu=>k498 hu p6 p9
   let p11:=fun hu=>k755 hu
   let p12:=nn (fun hu=>k87 p9 p11 hu)
   let p13:=fun hu=>k201 hu p12
   let p14:=nn (fun hu=>k31 hu p10 p13)
   let p15:=fun hu=>k283 p14 hu
   let p16:=nn (fun hu=>k44 p15 a0 hu)
   let p17:=fun hu=>k38 a3 hu
   let p18:=nn (fun hu=>k790 a3 a4 a0 hu)
   let p19:=fun hu=>k131 hu p18
   let p20:=fun hu=>k48 p8 hu
   let p21:=fun hu=>k543 hu p5 p20
   let p22:=nn (fun hu=>k500 a5 p17 p8 a1 hu p19 a2 p21)
   let p23:=fun hu=>k324 hu p22
   let p24:=fun hu=>k183 hu p18
   let p25:=nn (fun hu=>k74 p23 p24 hu)
   k175 p16 p25
  have k814:c 29 ≠ 0 → c 37 ≠ 0 → c 9 ≠ 2 → c 3 ≠ 1 → c 49 ≠ 0 → c 18 = 1 → c 8 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k813 hu a0 a2 a5 a6 a7)
   let p1:=fun hu=>k284 hu p0
   let p2:=fun hu=>k756 hu
   let p3:=nn (fun hu=>k432 a5 hu a6 p2)
   let p4:=fun hu=>k242 p3 hu
   let p5:=fun hu=>k755 hu
   let p6:=nn (fun hu=>k87 p4 p5 hu)
   let p7:=fun hu=>k201 hu p6
   let p8:=nn (fun hu=>k31 hu p1 p7)
   let p9:=fun hu=>k171 hu p0
   let p10:=fun hu=>k45 p0 hu
   let p11:=nn (fun hu=>k18 hu p9 a2)
   let p12:=fun hu=>k338 p11 hu
   let p13:=fun hu=>k499 hu a3 p12 a2
   let p14:=nn (fun hu=>k69 a1 hu p13)
   let p15:=fun hu=>k287 p14 hu
   let p16:=fun hu=>k38 a5 hu
   let p17:=fun hu=>k278 a5 hu
   let p18:=nn (fun hu=>k663 p17 hu)
   let p19:=fun hu=>k296 hu p18
   let p20:=fun hu=>k48 p3 hu
   let p21:=fun hu=>k543 hu p19 p20
   let p22:=nn (fun hu=>k500 a7 p16 p3 a0 p12 hu a2 p21)
   let p23:=fun hu=>k77 hu p22
   let p24:=fun hu=>k131 p22 hu
   k429 p8 p9 p10 p15 a6 p23 a1 a0 p5 p24 a7
  have k815:c 8 ≠ 2 → c 53 = 2 → c 51 ≠ 2 → c 28 ≠ 0 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k213 hu a1
   let p1:=fun hu=>k794 hu a4
   let p2:=nn (fun hu=>k812 hu a0 p0 a3 p1)
   let p3:=nn (fun hu=>k811 p2 hu a0 a1 a2 a4)
   let p4:=nn (fun hu=>k459 p3 hu a2)
   let p5:=fun hu=>k154 hu p4
   let p6:=fun hu=>k257 hu a1
   let p7:=nn (fun hu=>k58 hu p5 p6)
   let p8:=fun hu=>k350 p7 hu
   let p9:=nn (fun hu=>k403 p4 hu p6)
   let p10:=fun hu=>k455 p9 hu
   let p11:=fun hu=>k319 hu p9
   let p12:=fun hu=>k162 p2 hu
   let p13:=nn (fun hu=>k662 hu p12)
   let p14:=fun hu=>k316 p13 hu
   let p15:=nn (fun hu=>k814 hu p8 p10 p11 p14 p3 a0 a1)
   let p16:=fun hu=>k237 hu p15
   let p17:=nn (fun hu=>k657 p16 hu)
   let p18:=fun hu=>k108 p17 hu
   let p19:=nn (fun hu=>k661 hu p18)
   let p20:=fun hu=>k203 p19 hu
   let p21:=fun hu=>k645 hu p20 p1
   let p22:=nn (fun hu=>k790 p3 a0 hu p20)
   let p23:=fun hu=>k171 hu p22
   let p24:=nn (fun hu=>k18 hu p23 p10)
   let p25:=fun hu=>k247 hu p24
   let p26:=fun hu=>k756 hu
   let p27:=nn (fun hu=>k432 p3 hu a0 p26)
   let p28:=fun hu=>k218 p27 hu
   let p29:=fun hu=>k278 p3 hu
   let p30:=nn (fun hu=>k663 p29 hu)
   let p31:=fun hu=>k296 hu p30
   let p32:=fun hu=>k48 p27 hu
   let p33:=fun hu=>k543 hu p31 p32
   let p34:=nn (fun hu=>k50 p28 hu p33)
   let p35:=fun hu=>k314 hu p34
   let p36:=fun hu=>k292 p27 hu
   let p37:=fun hu=>k66 hu p4
   let p38:=fun hu=>k36 hu p3
   let p39:=fun hu=>k444 p35 p33 hu p20
   let p40:=fun hu=>k404 hu p21 p25 p35 p36 p28 p37 p38 p39 p6
   let p41:=nn (fun hu=>k69 p8 hu p40)
   let p42:=fun hu=>k338 p24 hu
   let p43:=fun hu=>k242 p27 hu
   let p44:=fun hu=>k755 hu
   let p45:=nn (fun hu=>k87 p43 p44 hu)
   let p46:=fun hu=>k201 hu p45
   let p47:=nn (fun hu=>k437 p3 p46 hu a0 p26 p20)
   let p48:=fun hu=>k326 p47 hu
   let p49:=nn (fun hu=>k79 p42 hu p48)
   k287 p41 p49
  have k816:c 53 = 2 → c 51 ≠ 2 → c 28 ≠ 0 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k815 hu a0 a1 a2 a3)
   let p1:=fun hu=>k305 p0 hu
   let p2:=fun hu=>k302 p0 hu
   let p3:=nn (fun hu=>k54 a2 hu p2)
   let p4:=fun hu=>k137 p3 hu
   let p5:=nn (fun hu=>k670 a1 p1 p4 hu)
   let p6:=fun hu=>k257 hu a0
   let p7:=nn (fun hu=>k403 p5 hu p6)
   let p8:=fun hu=>k319 hu p7
   let p9:=fun hu=>k68 p5 hu
   let p10:=fun hu=>k154 hu p5
   let p11:=fun hu=>k520 hu p8 p9 p10
   let p12:=fun hu=>k424 hu a0
   let p13:=fun hu=>k777 hu p11 p12
   let p14:=fun hu=>k754 hu
   let p15:=fun hu=>k757 hu
   let p16:=nn (fun hu=>k787 p0 hu a2 p1)
   let p17:=fun hu=>k323 p16 hu
   let p18:=nn (fun hu=>k63 hu p15 p17)
   let p19:=fun hu=>k118 hu p18
   let p20:=nn (fun hu=>k655 p19 hu)
   let p21:=fun hu=>k271 p20 hu
   k39 p13 p14 p21
  have k817:c 5 = 1 → c 19 = 0 → c 36 ≠ 2 → c 27 ≠ 2 → c 8 ≠ 1 → c 53 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k100 a6 hu a5)
   let p1:=fun hu=>k319 hu a0
   let p2:=fun hu=>k256 hu p0
   let p3:=fun hu=>k520 hu p1 a2 p2
   let p4:=nn (fun hu=>k777 a1 p3 hu)
   let p5:=fun hu=>k310 hu p4
   let p6:=nn (fun hu=>k443 p5 p3 hu)
   let p7:=fun hu=>k151 hu p6
   let p8:=fun hu=>k455 a0 hu
   let p9:=nn (fun hu=>k18 hu p7 p8)
   let p10:=fun hu=>k338 p9 hu
   let p11:=fun hu=>k400 hu p5
   let p12:=nn (fun hu=>k27 hu p11 p3)
   let p13:=fun hu=>k328 hu p12
   let p14:=nn (fun hu=>k5 p13 p1 hu)
   let p15:=fun hu=>k349 p14 hu
   let p16:=fun hu=>k170 p9 hu
   let p17:=fun hu=>k104 hu p4
   let p18:=nn (fun hu=>k44 p16 hu p17)
   let p19:=fun hu=>k179 a1 hu
   let p20:=nn (fun hu=>k761 p18 hu p19)
   let p21:=fun hu=>k117 p20 hu
   let p22:=fun hu=>k370 hu p10 p7 p17
   let p23:=fun hu=>k625 hu p15 p0 p21 a5 p22
   let p24:=nn (fun hu=>k784 p4 p23 p9 p7 hu)
   let p25:=fun hu=>k131 hu p24
   let p26:=fun hu=>k509 hu a5 a4 p10 p25 p8 a3
   k512 p0 p26 a5 p24
  have k818:c 3 ≠ 1 → c 30 = 2 → c 19 = 0 → c 36 ≠ 2 → c 27 ≠ 2 → c 8 ≠ 1 → c 53 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k100 a7 hu a6)
   let p1:=fun hu=>k59 hu a1
   let p2:=fun hu=>k520 hu a0 a3 p1
   let p3:=nn (fun hu=>k777 a2 p2 hu)
   let p4:=fun hu=>k310 hu p3
   let p5:=nn (fun hu=>k443 p4 p2 hu)
   let p6:=fun hu=>k151 hu p5
   let p7:=fun hu=>k768 hu a1 p6
   let p8:=fun hu=>k352 a1 hu
   let p9:=fun hu=>k817 hu a2 a3 a4 a5 a6 a7
   let p10:=fun hu=>k261 hu a1
   let p11:=nn (fun hu=>k8 hu p9 p10)
   let p12:=fun hu=>k318 hu p11
   let p13:=nn (fun hu=>k5 p12 a0 hu)
   let p14:=fun hu=>k249 p13 hu
   let p15:=nn (fun hu=>k18 hu p6 p14)
   let p16:=fun hu=>k170 p15 hu
   let p17:=fun hu=>k104 hu p3
   let p18:=nn (fun hu=>k44 p16 hu p17)
   let p19:=fun hu=>k179 a2 hu
   let p20:=nn (fun hu=>k761 p18 hu p19)
   let p21:=fun hu=>k117 p20 hu
   let p22:=fun hu=>k370 hu p7 p6 p17
   let p23:=fun hu=>k625 hu p8 p0 p21 a6 p22
   let p24:=nn (fun hu=>k784 p3 p23 p15 p6 hu)
   let p25:=fun hu=>k131 hu p24
   let p26:=fun hu=>k509 hu a6 a5 p7 p25 p14 a4
   k512 p0 p26 a6 p24
  have k819:c 8 = 2 → c 51 ≠ 2 → c 28 ≠ 0 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 a0 hu
   let p1:=fun hu=>k816 hu a1 a2 a3
   let p2:=nn (fun hu=>k100 a3 hu p1)
   let p3:=fun hu=>k113 hu p2
   let p4:=nn (fun hu=>k670 a1 p0 p3 hu)
   let p5:=fun hu=>k754 hu
   let p6:=fun hu=>k757 hu
   let p7:=nn (fun hu=>k787 a0 hu a2 p0)
   let p8:=fun hu=>k323 p7 hu
   let p9:=nn (fun hu=>k63 hu p6 p8)
   let p10:=fun hu=>k118 hu p9
   let p11:=nn (fun hu=>k655 p10 hu)
   let p12:=fun hu=>k271 p11 hu
   let p13:=nn (fun hu=>k39 hu p5 p12)
   let p14:=fun hu=>k68 p4 hu
   let p15:=fun hu=>k337 a0 hu
   let p16:=fun hu=>k17 hu a0
   let p17:=fun hu=>k817 hu p13 p14 p15 p16 p1 a3
   let p18:=nn (fun hu=>k403 p4 p17 hu)
   let p19:=nn (fun hu=>k818 hu p18 p13 p14 p15 p16 p1 a3)
   let p20:=fun hu=>k248 p19 hu
   let p21:=fun hu=>k768 hu p18 p20
   let p22:=fun hu=>k348 p19 hu
   let p23:=fun hu=>k352 p18 hu
   let p24:=nn (fun hu=>k69 hu p22 p23)
   let p25:=fun hu=>k228 p24 hu
   let p26:=fun hu=>k512 p2 p25 p1 hu
   let p27:=fun hu=>k794 hu a3
   let p28:=fun hu=>k645 hu p26 p27
   let p29:=fun hu=>k197 hu p2
   let p30:=nn (fun hu=>k92 p25 p29 hu)
   let p31:=fun hu=>k274 hu p30
   let p32:=nn (fun hu=>k76 p28 hu p31)
   let p33:=fun hu=>k281 p32 hu
   let p34:=nn (fun hu=>k79 p21 p33 hu)
   let p35:=fun hu=>k340 hu p34
   let p36:=nn (fun hu=>k18 hu p20 p35)
   let p37:=fun hu=>k170 p36 hu
   let p38:=fun hu=>k179 p13 hu
   let p39:=fun hu=>k161 p13 hu
   let p40:=nn (fun hu=>k662 p39 hu)
   let p41:=fun hu=>k317 p40 hu
   let p42:=fun hu=>k585 hu p20 p38 p41
   let p43:=nn (fun hu=>k44 p37 hu p42)
   let p44:=fun hu=>k784 hu p33 p36 p20 p26
   let p45:=nn (fun hu=>k98 p38 hu p44)
   k103 p43 p45
  have k820:c 36 = 1 → c 3 = 1 → c 5 ≠ 1 → c 8 ≠ 2 → c 53 ≠ 2 → c 51 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k403 a0 a2 hu)
   let p1:=fun hu=>k248 a1 hu
   let p2:=fun hu=>k768 hu p0 p1
   let p3:=fun hu=>k352 p0 hu
   let p4:=nn (fun hu=>k100 a6 hu a4)
   let p5:=nn (fun hu=>k434 a0 hu a5)
   let p6:=fun hu=>k348 a1 hu
   let p7:=nn (fun hu=>k69 hu p6 p3)
   let p8:=fun hu=>k228 p7 hu
   let p9:=fun hu=>k512 p4 p8 a4 hu
   let p10:=nn (fun hu=>k781 a3 hu p5 p9)
   let p11:=fun hu=>k187 hu p10
   let p12:=fun hu=>k75 hu p10
   let p13:=fun hu=>k625 hu p3 p4 p11 a4 p12
   let p14:=fun hu=>k326 p10 hu
   k79 p2 p13 p14
  have k821:c 26 ≠ 2 → c 17 ≠ 2 → c 42 = 1 → c 18 ≠ 1 → c 19 = 2 → c 8 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k807 hu a0 a3 a5
   let p1:=nn (fun hu=>k31 p0 hu a1)
   let p2:=fun hu=>k802 hu a0 a4 a3 a5
   k720 a2 p1 p2 a6
  have k822:c 9 = 2 → c 42 ≠ 2 → c 18 ≠ 1 → c 19 = 2 → c 8 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k152 a0 hu
   let p1:=nn (fun hu=>k772 a3 hu p0)
   let p2:=fun hu=>k102 hu p1
   let p3:=nn (fun hu=>k802 a0 hu a3 a2 a4)
   let p4:=fun hu=>k621 hu p3 a1 a5
   let p5:=fun hu=>k172 a0 hu
   k44 p2 p4 p5
  have k823:c 3 = 1 → c 5 ≠ 1 → c 19 = 2 → c 8 ≠ 2 → c 53 ≠ 2 → c 51 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k100 a6 hu a4)
   let p2:=fun hu=>k348 a0 hu
   let p3:=fun hu=>k256 hu p1
   let p4:=fun hu=>k640 hu a5 p3 a6
   let p5:=fun hu=>k820 hu a0 a1 a3 a4 a5 a6
   let p6:=nn (fun hu=>k65 p4 p5 hu)
   let p7:=fun hu=>k155 hu p6
   let p8:=nn (fun hu=>k593 p1 hu p2 p7)
   let p9:=fun hu=>k228 hu p8
   let p10:=nn (fun hu=>k69 p9 p2 hu)
   let p11:=fun hu=>k288 p10 hu
   let p12:=fun hu=>k459 hu p5 a5
   let p13:=fun hu=>k794 hu a6
   let p14:=fun hu=>k822 hu p11 p12 a2 a3 p13
   let p15:=nn (fun hu=>k18 hu p0 p14)
   let p16:=fun hu=>k170 p15 hu
   let p17:=nn (fun hu=>k440 a0 p14 hu p9)
   let p18:=fun hu=>k690 p17 p16 hu p13
   let p19:=nn (fun hu=>k821 p18 hu p17 p12 a2 a3 p13)
   let p20:=fun hu=>k285 p19 hu
   let p21:=nn (fun hu=>k44 p16 hu p20)
   let p22:=fun hu=>k755 hu
   let p23:=fun hu=>k6 a0 hu
   let p24:=fun hu=>k94 p8 hu
   let p25:=fun hu=>k800 p14 hu p16 p0 p23 p12 a3 p24 p13
   let p26:=nn (fun hu=>k87 hu p22 p25)
   let p27:=fun hu=>k331 p26 hu
   let p28:=fun hu=>k181 a2 hu
   let p29:=nn (fun hu=>k98 p27 hu p28)
   k103 p21 p29
  have k824:c 18 ≠ 1 → c 3 ≠ 1 → c 5 ≠ 1 → c 19 = 2 → c 8 ≠ 2 → c 53 = 1 → c 51 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k766 a6 a0 hu a7
   let p1:=fun hu=>k256 hu a5
   let p2:=nn (fun hu=>k58 hu p1 p0)
   let p3:=fun hu=>k350 p2 hu
   let p4:=fun hu=>k434 hu a0 a6
   let p5:=nn (fun hu=>k714 p0 hu a1 p3 p4)
   let p6:=nn (fun hu=>k433 p5 hu a1)
   let p7:=fun hu=>k794 hu a7
   let p8:=nn (fun hu=>k801 p6 a3 a0 a4 hu p7)
   let p9:=fun hu=>k94 hu p8
   let p10:=nn (fun hu=>k593 a5 p9 hu p0)
   let p11:=fun hu=>k162 a3 hu
   let p12:=nn (fun hu=>k662 hu p11)
   let p13:=fun hu=>k316 p12 hu
   let p14:=fun hu=>k233 p6 hu
   let p15:=nn (fun hu=>k89 p13 hu p14)
   let p16:=fun hu=>k151 hu p15
   let p17:=fun hu=>k320 hu p5
   let p18:=nn (fun hu=>k596 p10 hu p16 p17)
   let p19:=fun hu=>k274 hu p8
   let p20:=nn (fun hu=>k746 p16 p0 p17 a5 p19 hu)
   let p21:=nn (fun hu=>k822 p20 hu a0 a3 a4 p7)
   k81 p18 p21
  have k825:c 42 = 0 → c 40 ≠ 1 → c 22 ≠ 0 → c 30 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k768 a0 a3 hu)
   let p1:=fun hu=>k171 p0 hu
   let p2:=fun hu=>k324 hu a0
   let p3:=nn (fun hu=>k74 p2 a1 hu)
   let p4:=fun hu=>k175 hu p3
   k44 a2 p1 p4
  have k826:c 5 ≠ 1 → c 19 = 2 → c 8 ≠ 2 → c 53 ≠ 2 → c 51 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k100 a5 hu a3)
   let p1:=fun hu=>k823 hu a0 a1 a2 a3 a4 a5
   let p2:=nn (fun hu=>k824 hu p1 a0 a1 a2 p0 a4 a5)
   let p3:=fun hu=>k756 hu
   let p4:=nn (fun hu=>k432 p2 hu a2 p3)
   let p5:=fun hu=>k242 p4 hu
   let p6:=fun hu=>k755 hu
   let p7:=nn (fun hu=>k87 p5 p6 hu)
   let p8:=fun hu=>k201 hu p7
   let p9:=fun hu=>k218 p4 hu
   let p10:=fun hu=>k278 p2 hu
   let p11:=nn (fun hu=>k663 p10 hu)
   let p12:=fun hu=>k296 hu p11
   let p13:=fun hu=>k48 p4 hu
   let p14:=fun hu=>k543 hu p12 p13
   let p15:=nn (fun hu=>k50 p9 hu p14)
   let p16:=fun hu=>k314 hu p15
   let p17:=nn (fun hu=>k31 hu p16 p8)
   let p18:=fun hu=>k115 p17 hu
   let p19:=fun hu=>k369 hu p14 p16
   let p20:=nn (fun hu=>k60 p18 hu p19)
   let p21:=fun hu=>k186 p20 hu
   let p22:=fun hu=>k283 p17 hu
   let p23:=nn (fun hu=>k459 p2 hu a4)
   let p24:=nn (fun hu=>k403 p23 a0 hu)
   let p25:=fun hu=>k825 hu p21 p22 p24
   let p26:=fun hu=>k352 p24 hu
   let p27:=fun hu=>k625 hu p26 p0 p19 a3 p21
   let p28:=nn (fun hu=>k79 p25 p27 hu)
   let p29:=fun hu=>k326 hu p28
   let p30:=nn (fun hu=>k437 p2 p8 p29 a2 p3 hu)
   let p31:=nn (fun hu=>k512 p0 hu a3 p30)
   let p32:=fun hu=>k304 hu p2
   let p33:=fun hu=>k131 hu p30
   let p34:=fun hu=>k68 p23 hu
   let p35:=fun hu=>k256 hu p0
   let p36:=nn (fun hu=>k519 a0 hu p34 p35)
   let p37:=fun hu=>k318 hu p36
   let p38:=nn (fun hu=>k5 p37 p1 hu)
   let p39:=fun hu=>k249 p38 hu
   k509 p31 a3 p32 p25 p33 p39 p12
  have k827:c 42 = 2 → c 18 = 1 → c 9 ≠ 2 → c 8 ≠ 2 → c 53 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k100 a5 hu a4)
   let p1:=fun hu=>k304 hu a1
   let p2:=fun hu=>k81 hu a0
   let p3:=fun hu=>k326 hu a0
   let p4:=nn (fun hu=>k781 a3 p3 a1 hu)
   let p5:=fun hu=>k131 hu p4
   let p6:=fun hu=>k278 a1 hu
   let p7:=nn (fun hu=>k663 p6 hu)
   let p8:=fun hu=>k296 hu p7
   let p9:=fun hu=>k509 hu a4 p1 p2 p5 a2 p8
   k512 p0 p9 a4 p4
  have k828:c 42 ≠ 0 → c 42 ≠ 2 → c 40 ≠ 1 → c 31 ≠ 2 → c 9 ≠ 2 → c 3 ≠ 1 → c 53 = 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k79 a0 hu a1)
   let p1:=fun hu=>k499 hu a5 a0 a4
   k625 p0 p1 a6 a3 a7 a2
  have k829:c 51 ≠ 2 → c 28 ≠ 0 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k816 hu a0 a1 a2
   let p1:=nn (fun hu=>k100 a2 hu p0)
   let p2:=fun hu=>k256 hu p1
   let p3:=fun hu=>k640 hu a0 p2 a2
   let p4:=fun hu=>k819 hu a0 a1 a2
   let p5:=fun hu=>k212 hu p1
   let p6:=fun hu=>k773 hu p4 a1 p5
   let p7:=nn (fun hu=>k655 hu p6)
   let p8:=fun hu=>k270 p7 hu
   let p9:=fun hu=>k754 hu
   let p10:=nn (fun hu=>k39 p8 p9 hu)
   let p11:=nn (fun hu=>k826 hu p10 p4 p0 a0 a2)
   let p12:=fun hu=>k311 hu p11
   let p13:=nn (fun hu=>k656 p12 hu)
   let p14:=fun hu=>k189 p13 hu
   let p15:=nn (fun hu=>k65 p3 hu p14)
   let p16:=nn (fun hu=>k434 p15 hu a0)
   let p17:=fun hu=>k756 hu
   let p18:=nn (fun hu=>k432 p16 hu p4 p17)
   let p19:=fun hu=>k218 p18 hu
   let p20:=fun hu=>k278 p16 hu
   let p21:=nn (fun hu=>k663 p20 hu)
   let p22:=fun hu=>k296 hu p21
   let p23:=fun hu=>k48 p18 hu
   let p24:=fun hu=>k543 hu p22 p23
   let p25:=nn (fun hu=>k50 p19 hu p24)
   let p26:=fun hu=>k314 hu p25
   let p27:=fun hu=>k242 p18 hu
   let p28:=fun hu=>k755 hu
   let p29:=nn (fun hu=>k87 p27 p28 hu)
   let p30:=fun hu=>k201 hu p29
   let p31:=nn (fun hu=>k31 hu p26 p30)
   let p32:=fun hu=>k283 p31 hu
   let p33:=fun hu=>k455 p11 hu
   let p34:=fun hu=>k827 hu p16 p33 p4 p0 a2
   let p35:=fun hu=>k115 p31 hu
   let p36:=fun hu=>k369 hu p24 p26
   let p37:=nn (fun hu=>k60 p35 hu p36)
   let p38:=fun hu=>k186 p37 hu
   let p39:=fun hu=>k319 hu p11
   let p40:=nn (fun hu=>k828 hu p34 p38 p36 p33 p39 p1 p0)
   let p41:=fun hu=>k338 hu p40
   let p42:=nn (fun hu=>k18 p41 hu p33)
   let p43:=fun hu=>k171 p42 hu
   let p44:=fun hu=>k324 hu p40
   let p45:=nn (fun hu=>k74 p44 p38 hu)
   let p46:=fun hu=>k175 hu p45
   k44 p32 p43 p46
  have k830:c 42 = 0 → c 14 ≠ 2 → c 9 ≠ 2 → c 51 = 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k338 hu a0
   let p1:=nn (fun hu=>k18 p0 hu a2)
   let p2:=fun hu=>k171 p1 hu
   let p3:=fun hu=>k324 hu a0
   let p4:=fun hu=>k151 p1 hu
   let p5:=nn (fun hu=>k443 hu a1 p4)
   let p6:=fun hu=>k310 p5 hu
   let p7:=fun hu=>k777 hu a1 p6
   let p8:=fun hu=>k754 hu
   let p9:=nn (fun hu=>k39 p7 p8 hu)
   let p10:=fun hu=>k271 hu p9
   let p11:=nn (fun hu=>k655 hu p10)
   let p12:=fun hu=>k118 p11 hu
   let p13:=fun hu=>k757 hu
   let p14:=nn (fun hu=>k63 p12 p13 hu)
   let p15:=fun hu=>k323 hu p14
   let p16:=fun hu=>k149 hu a3
   let p17:=fun hu=>k787 hu p15 a4 p16
   let p18:=nn (fun hu=>k765 a3 a4 hu p17)
   let p19:=nn (fun hu=>k790 p18 p17 p2 hu)
   let p20:=fun hu=>k183 hu p19
   let p21:=nn (fun hu=>k74 p3 p20 hu)
   let p22:=fun hu=>k175 hu p21
   let p23:=nn (fun hu=>k44 hu p2 p22)
   let p24:=fun hu=>k283 hu p23
   let p25:=fun hu=>k138 hu a3
   let p26:=nn (fun hu=>k54 a4 hu p25)
   let p27:=nn (fun hu=>k759 p26 p16 p15 hu)
   let p28:=fun hu=>k218 p27 hu
   let p29:=fun hu=>k278 p18 hu
   let p30:=nn (fun hu=>k663 p29 hu)
   let p31:=fun hu=>k296 hu p30
   let p32:=fun hu=>k48 p27 hu
   let p33:=fun hu=>k543 hu p31 p32
   let p34:=nn (fun hu=>k50 p28 hu p33)
   let p35:=fun hu=>k314 hu p34
   let p36:=fun hu=>k242 p27 hu
   let p37:=fun hu=>k755 hu
   let p38:=nn (fun hu=>k87 p36 p37 hu)
   let p39:=fun hu=>k201 hu p38
   k31 p24 p35 p39
  have k831:c 5 = 1 → c 42 ≠ 2 → c 53 = 1 → c 51 = 2 → c 28 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k319 hu a0
   let p1:=fun hu=>k345 hu a3
   let p2:=fun hu=>k256 hu a2
   let p3:=fun hu=>k520 hu p0 p1 p2
   let p4:=fun hu=>k455 a0 hu
   let p5:=fun hu=>k830 hu p3 p4 a3 a4
   let p6:=nn (fun hu=>k79 p5 hu a1)
   let p7:=fun hu=>k339 hu p6
   let p8:=nn (fun hu=>k18 hu p7 p4)
   let p9:=fun hu=>k170 p8 hu
   let p10:=fun hu=>k499 hu p0 p5 p4
   let p11:=fun hu=>k101 a2 hu
   let p12:=fun hu=>k325 hu p6
   let p13:=nn (fun hu=>k625 p6 p10 a2 hu p11 p12)
   let p14:=fun hu=>k720 p6 hu p4 a5
   let p15:=nn (fun hu=>k369 p13 hu p14)
   k690 p6 p9 p15 a5
  have k832:c 42 = 1 → c 37 ≠ 2 → c 53 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k287 hu a0
   let p1:=nn (fun hu=>k69 hu p0 a1)
   let p2:=fun hu=>k228 p1 hu
   let p3:=fun hu=>k794 hu a3
   let p4:=fun hu=>k281 hu a0
   let p5:=fun hu=>k570 p2 hu p3 p4 a2
   let p6:=nn (fun hu=>k100 a3 hu a2)
   let p7:=fun hu=>k212 hu p6
   let p8:=fun hu=>k651 hu p4 p2 p3
   let p9:=fun hu=>k700 hu p3 p8
   k21 p5 p7 p9
  have k833:c 42 ≠ 2 → c 28 ≠ 0 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k829 hu a1 a2)
   let p1:=fun hu=>k114 p0 hu
   let p2:=nn (fun hu=>k100 a2 hu p1)
   let p3:=fun hu=>k794 hu a2
   let p4:=fun hu=>k831 hu a0 p2 p0 a1 p3
   let p5:=fun hu=>k345 hu p0
   let p6:=fun hu=>k256 hu p2
   let p7:=nn (fun hu=>k519 p4 hu p5 p6)
   let p8:=fun hu=>k259 p7 hu
   let p9:=nn (fun hu=>k58 p8 p6 hu)
   let p10:=fun hu=>k352 p9 hu
   let p11:=fun hu=>k832 hu p10 p1 a2
   let p12:=nn (fun hu=>k79 hu p11 a0)
   let p13:=fun hu=>k286 hu p12
   let p14:=fun hu=>k572 hu p5 p6 p13
   let p15:=nn (fun hu=>k830 p12 hu p14 p0 a1)
   let p16:=nn (fun hu=>k768 p12 p9 hu)
   let p17:=fun hu=>k248 hu p16
   k520 p15 p17 p5 p6
  have k834:c 34 = 0 → c 3 ≠ 1 → c 30 = 2 → c 28 ≠ 0 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k754 hu
   let p1:=fun hu=>k118 hu a0
   let p2:=nn (fun hu=>k655 p1 hu)
   let p3:=fun hu=>k271 p2 hu
   let p4:=nn (fun hu=>k39 hu p0 p3)
   let p5:=fun hu=>k155 a2 hu
   let p6:=fun hu=>k257 a2 hu
   let p7:=nn (fun hu=>k100 a4 hu p6)
   let p8:=fun hu=>k212 hu p7
   let p9:=nn (fun hu=>k773 p2 hu a3 p8)
   let p10:=fun hu=>k337 p9 hu
   let p11:=fun hu=>k17 hu p9
   k818 a1 a2 p4 p5 p10 p11 p6 a4
  have k835:c 8 ≠ 2 → c 28 ≠ 0 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k833 hu a1 a2)
   let p1:=nn (fun hu=>k829 hu a1 a2)
   let p2:=nn (fun hu=>k765 p1 a1 hu a0)
   let p3:=fun hu=>k340 hu p0
   let p4:=fun hu=>k114 p1 hu
   k827 p0 p2 p3 a0 p4 a2
  have k836:c 3 = 1 → c 28 ≠ 0 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k833 hu a1 a2)
   let p2:=fun hu=>k340 hu p1
   let p3:=nn (fun hu=>k18 hu p0 p2)
   let p4:=fun hu=>k170 p3 hu
   let p5:=fun hu=>k754 hu
   let p6:=fun hu=>k757 hu
   let p7:=nn (fun hu=>k835 hu a1 a2)
   let p8:=nn (fun hu=>k829 hu a1 a2)
   let p9:=fun hu=>k149 hu p8
   let p10:=nn (fun hu=>k787 p7 hu a1 p9)
   let p11:=fun hu=>k323 p10 hu
   let p12:=nn (fun hu=>k63 hu p6 p11)
   let p13:=fun hu=>k118 hu p12
   let p14:=nn (fun hu=>k655 p13 hu)
   let p15:=fun hu=>k271 p14 hu
   let p16:=nn (fun hu=>k39 hu p5 p15)
   let p17:=fun hu=>k179 p16 hu
   let p18:=fun hu=>k82 hu p1
   let p19:=fun hu=>k114 p8 hu
   let p20:=fun hu=>k282 hu p1
   let p21:=fun hu=>k449 hu a0 p2 p20
   let p22:=fun hu=>k635 p19 p21 hu a2
   let p23:=fun hu=>k784 hu p18 p3 p0 p22
   let p24:=nn (fun hu=>k98 p17 hu p23)
   let p25:=fun hu=>k103 hu p24
   let p26:=nn (fun hu=>k777 p16 hu p23)
   let p27:=fun hu=>k233 p26 hu
   let p28:=fun hu=>k585 hu p0 p17 p27
   k44 p4 p25 p28
  have k837:c 28 ≠ 0 → c 53 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k829 hu a0 a1)
   let p1:=fun hu=>k114 p0 hu
   let p2:=nn (fun hu=>k100 a1 hu p1)
   let p3:=fun hu=>k256 hu p2
   let p4:=fun hu=>k757 hu
   let p5:=nn (fun hu=>k835 hu a0 a1)
   let p6:=fun hu=>k149 hu p0
   let p7:=nn (fun hu=>k787 p5 hu a0 p6)
   let p8:=fun hu=>k323 p7 hu
   let p9:=nn (fun hu=>k63 hu p4 p8)
   let p10:=fun hu=>k836 hu a0 a1
   let p11:=fun hu=>k834 p9 p10 hu a0 a1
   let p12:=nn (fun hu=>k58 hu p3 p11)
   let p13:=fun hu=>k259 hu p12
   let p14:=fun hu=>k345 hu p0
   let p15:=nn (fun hu=>k519 hu p13 p14 p3)
   let p16:=fun hu=>k337 p5 hu
   let p17:=fun hu=>k17 hu p5
   let p18:=fun hu=>k817 p15 hu p14 p16 p17 p1 a1
   let p19:=fun hu=>k754 hu
   let p20:=fun hu=>k118 hu p9
   let p21:=nn (fun hu=>k655 p20 hu)
   let p22:=fun hu=>k271 p21 hu
   k39 p18 p19 p22
  have k838:c 19 = 0 → c 14 ≠ 2 → c 3 ≠ 1 → c 37 ≠ 0 → c 9 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k777 a0 a1 hu)
   let p1:=fun hu=>k310 hu p0
   let p2:=nn (fun hu=>k443 p1 a1 hu)
   let p3:=fun hu=>k151 hu p2
   let p4:=nn (fun hu=>k18 hu p3 a4)
   let p5:=fun hu=>k170 p4 hu
   let p6:=fun hu=>k400 hu p1
   let p7:=nn (fun hu=>k27 hu p6 a1)
   let p8:=nn (fun hu=>k399 p7 a5 a2 a3 hu p0)
   let p9:=fun hu=>k315 hu p8
   let p10:=fun hu=>k179 a0 hu
   let p11:=fun hu=>k761 hu p9 p10
   let p12:=fun hu=>k104 hu p0
   k44 p5 p11 p12
  have k839:c 34 = 2 → c 15 ≠ 1 → c 29 ≠ 2 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k323 hu a0
   let p1:=nn (fun hu=>k46 a3 hu p0)
   let p2:=fun hu=>k277 a0 hu
   let p3:=fun hu=>k764 hu p2 a1
   let p4:=nn (fun hu=>k57 p3 hu a2)
   k159 p1 p4
  have k840:c 3 ≠ 1 → c 47 ≠ 1 → c 9 ≠ 2 → c 53 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k754 hu
   let p1:=fun hu=>k757 hu
   let p2:=nn (fun hu=>k837 hu a4)
   let p3:=fun hu=>k139 hu p2
   let p4:=nn (fun hu=>k100 a4 hu a3)
   let p5:=fun hu=>k212 hu p4
   let p6:=nn (fun hu=>k21 p3 p5 hu)
   let p7:=fun hu=>k794 hu a4
   let p8:=nn (fun hu=>k700 p6 p7 hu)
   let p9:=fun hu=>k191 hu p8
   let p10:=fun hu=>k240 p6 hu
   let p11:=fun hu=>k105 hu p2
   let p12:=fun hu=>k839 hu p9 p10 p11
   let p13:=nn (fun hu=>k63 hu p1 p12)
   let p14:=fun hu=>k118 hu p13
   let p15:=nn (fun hu=>k655 p14 hu)
   let p16:=fun hu=>k271 p15 hu
   let p17:=nn (fun hu=>k39 hu p0 p16)
   let p18:=fun hu=>k136 p2 hu
   let p19:=fun hu=>k113 hu p4
   let p20:=nn (fun hu=>k95 p18 p19 hu)
   let p21:=fun hu=>k345 hu p20
   let p22:=fun hu=>k256 hu p4
   let p23:=fun hu=>k520 hu a0 p21 p22
   let p24:=fun hu=>k645 hu a1 p7
   let p25:=nn (fun hu=>k838 p17 p23 a0 hu a2 p24)
   let p26:=fun hu=>k286 p25 hu
   let p27:=fun hu=>k70 p25 hu
   let p28:=nn (fun hu=>k777 p17 p23 hu)
   let p29:=fun hu=>k310 hu p28
   let p30:=fun hu=>k418 hu p26 p27 p29
   let p31:=nn (fun hu=>k18 hu p30 a2)
   let p32:=fun hu=>k755 hu
   let p33:=fun hu=>k333 hu p28
   let p34:=nn (fun hu=>k87 hu p32 p33)
   let p35:=fun hu=>k199 hu p34
   let p36:=fun hu=>k104 hu p28
   let p37:=fun hu=>k71 p25 hu
   let p38:=fun hu=>k832 hu p37 a3 a4
   k430 p31 p35 p30 p36 p38 a1
  have k841:c 47 ≠ 1 → c 9 ≠ 2 → c 53 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k840 hu a0 a1 a2 a3)
   let p1:=fun hu=>k248 p0 hu
   let p2:=nn (fun hu=>k18 hu p1 a1)
   let p3:=fun hu=>k170 p2 hu
   let p4:=fun hu=>k754 hu
   let p5:=fun hu=>k757 hu
   let p6:=nn (fun hu=>k837 hu a3)
   let p7:=fun hu=>k139 hu p6
   let p8:=nn (fun hu=>k100 a3 hu a2)
   let p9:=fun hu=>k212 hu p8
   let p10:=nn (fun hu=>k21 p7 p9 hu)
   let p11:=fun hu=>k794 hu a3
   let p12:=nn (fun hu=>k700 p10 p11 hu)
   let p13:=fun hu=>k191 hu p12
   let p14:=fun hu=>k240 p10 hu
   let p15:=fun hu=>k105 hu p6
   let p16:=fun hu=>k839 hu p13 p14 p15
   let p17:=nn (fun hu=>k63 hu p5 p16)
   let p18:=fun hu=>k118 hu p17
   let p19:=nn (fun hu=>k655 p18 hu)
   let p20:=fun hu=>k271 p19 hu
   let p21:=nn (fun hu=>k39 hu p4 p20)
   let p22:=fun hu=>k179 p21 hu
   let p23:=fun hu=>k338 p2 hu
   let p24:=fun hu=>k136 p6 hu
   let p25:=fun hu=>k113 hu p8
   let p26:=nn (fun hu=>k95 p24 p25 hu)
   let p27:=fun hu=>k345 hu p26
   let p28:=fun hu=>k256 hu p8
   let p29:=fun hu=>k517 hu p23 a1 p27 p28
   let p30:=fun hu=>k832 hu p29 a2 a3
   let p31:=fun hu=>k784 hu p30 p2 p1 a0
   let p32:=nn (fun hu=>k98 p22 hu p31)
   let p33:=fun hu=>k103 hu p32
   let p34:=nn (fun hu=>k777 p21 hu p31)
   let p35:=fun hu=>k233 p34 hu
   let p36:=fun hu=>k585 hu p1 p22 p35
   k44 p3 p33 p36
  have k842:c 3 = 1 → c 37 ≠ 0 → c 9 ≠ 2 → c 36 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k348 a0 hu
   let p1:=nn (fun hu=>k69 a1 p0 hu)
   let p2:=nn (fun hu=>k440 a0 a2 hu a1)
   let p3:=fun hu=>k80 hu p2
   k517 p1 p3 a2 a3 a4
  have k843:c 9 ≠ 2 → c 53 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k757 hu
   let p1:=nn (fun hu=>k837 hu a2)
   let p2:=fun hu=>k139 hu p1
   let p3:=nn (fun hu=>k100 a2 hu a1)
   let p4:=fun hu=>k212 hu p3
   let p5:=nn (fun hu=>k21 p2 p4 hu)
   let p6:=fun hu=>k794 hu a2
   let p7:=nn (fun hu=>k700 p5 p6 hu)
   let p8:=fun hu=>k191 hu p7
   let p9:=fun hu=>k240 p5 hu
   let p10:=fun hu=>k105 hu p1
   let p11:=fun hu=>k839 hu p8 p9 p10
   let p12:=nn (fun hu=>k63 hu p0 p11)
   let p13:=fun hu=>k118 hu p12
   let p14:=nn (fun hu=>k841 hu a0 a1 a2)
   let p15:=nn (fun hu=>k512 p3 hu a1 p14)
   let p16:=fun hu=>k228 hu p15
   let p17:=fun hu=>k136 p1 hu
   let p18:=fun hu=>k113 hu p3
   let p19:=nn (fun hu=>k95 p17 p18 hu)
   let p20:=fun hu=>k345 hu p19
   let p21:=fun hu=>k256 hu p3
   let p22:=fun hu=>k842 hu p16 a0 p20 p21
   let p23:=fun hu=>k520 hu p22 p20 p21
   let p24:=fun hu=>k272 hu p15
   let p25:=fun hu=>k838 hu p23 p22 p16 a0 p24
   let p26:=fun hu=>k754 hu
   let p27:=nn (fun hu=>k39 p25 p26 hu)
   let p28:=fun hu=>k271 hu p27
   k655 p13 p28
  have k844:c 53 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k843 hu a0 a1)
   let p1:=nn (fun hu=>k837 hu a1)
   let p2:=fun hu=>k136 p1 hu
   let p3:=nn (fun hu=>k100 a1 hu a0)
   let p4:=fun hu=>k113 hu p3
   let p5:=nn (fun hu=>k95 p2 p4 hu)
   let p6:=fun hu=>k345 hu p5
   let p7:=fun hu=>k256 hu p3
   let p8:=nn (fun hu=>k572 p0 p6 p7 hu)
   let p9:=fun hu=>k286 p8 hu
   let p10:=fun hu=>k71 p8 hu
   let p11:=fun hu=>k832 hu p10 a0 a1
   let p12:=fun hu=>k340 p0 hu
   k79 p9 p11 p12
  have k845:c 9 = 2 → c 53 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k340 a0 hu
   let p1:=nn (fun hu=>k833 p0 hu a1)
   let p2:=fun hu=>k55 p1 hu
   let p3:=fun hu=>k794 hu a1
   let p4:=nn (fun hu=>k752 hu)
   let p5:=nn (fun hu=>k844 hu a1)
   let p6:=fun hu=>k213 hu p5
   let p7:=nn (fun hu=>k421 p2 p3 p4 hu p6)
   let p8:=fun hu=>k152 a0 hu
   let p9:=nn (fun hu=>k772 p7 hu p8)
   let p10:=fun hu=>k102 hu p9
   let p11:=fun hu=>k172 a0 hu
   let p12:=nn (fun hu=>k44 p10 hu p11)
   let p13:=fun hu=>k284 hu p12
   let p14:=fun hu=>k756 hu
   let p15:=fun hu=>k455 hu a0
   let p16:=fun hu=>k257 hu p5
   let p17:=fun hu=>k403 hu p15 p16
   let p18:=fun hu=>k114 hu p5
   let p19:=fun hu=>k459 hu p17 p18
   let p20:=nn (fun hu=>k811 p7 p19 hu p5 p18 a1)
   let p21:=fun hu=>k210 hu p20
   let p22:=nn (fun hu=>k13 hu p14 p21)
   let p23:=fun hu=>k125 p22 hu
   let p24:=fun hu=>k331 hu p9
   let p25:=fun hu=>k755 hu
   let p26:=nn (fun hu=>k87 p24 p25 hu)
   let p27:=fun hu=>k244 hu p26
   let p28:=nn (fun hu=>k47 p23 hu p27)
   let p29:=fun hu=>k219 p28 hu
   let p30:=fun hu=>k621 p12 hu p0 p3
   let p31:=fun hu=>k369 hu p30 p13
   let p32:=fun hu=>k201 hu p26
   k795 p13 p29 p31 p32
  have k846:c 49 ≠ 2 → c 42 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k833 a1 hu a2)
   let p1:=fun hu=>k55 p0 hu
   let p2:=fun hu=>k794 hu a2
   let p3:=nn (fun hu=>k752 hu)
   let p4:=nn (fun hu=>k844 hu a2)
   let p5:=fun hu=>k213 hu p4
   let p6:=nn (fun hu=>k421 p1 p2 p3 hu p5)
   let p7:=nn (fun hu=>k772 p6 hu a0)
   let p8:=fun hu=>k308 hu p7
   let p9:=nn (fun hu=>k89 p8 hu a0)
   let p10:=fun hu=>k151 hu p9
   let p11:=fun hu=>k845 hu a2
   let p12:=nn (fun hu=>k18 hu p10 p11)
   let p13:=fun hu=>k338 p12 hu
   let p14:=nn (fun hu=>k79 p13 hu a1)
   let p15:=fun hu=>k720 p14 hu p11 p2
   let p16:=fun hu=>k331 hu p7
   let p17:=fun hu=>k755 hu
   let p18:=nn (fun hu=>k87 p16 p17 hu)
   let p19:=fun hu=>k201 hu p18
   let p20:=nn (fun hu=>k31 hu p15 p19)
   let p21:=fun hu=>k756 hu
   let p22:=fun hu=>k136 p0 hu
   let p23:=fun hu=>k114 hu p4
   let p24:=nn (fun hu=>k95 p22 hu p23)
   let p25:=fun hu=>k148 hu p24
   let p26:=nn (fun hu=>k811 p6 p25 hu p4 p23 a2)
   let p27:=fun hu=>k210 hu p26
   let p28:=nn (fun hu=>k13 hu p21 p27)
   let p29:=fun hu=>k125 p28 hu
   let p30:=fun hu=>k244 hu p18
   let p31:=nn (fun hu=>k47 p29 hu p30)
   let p32:=fun hu=>k219 p31 hu
   let p33:=fun hu=>k102 hu p7
   let p34:=fun hu=>k690 p14 p33 hu p2
   let p35:=nn (fun hu=>k50 hu p32 p34)
   k313 p20 p35
  have k847:c 42 ≠ 1 → c 42 ≠ 2 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k844 hu a2)
   let p1:=fun hu=>k114 hu p0
   let p2:=nn (fun hu=>k846 hu a1 a2)
   let p3:=fun hu=>k233 hu p2
   let p4:=nn (fun hu=>k79 hu a0 a1)
   let p5:=fun hu=>k338 hu p4
   let p6:=fun hu=>k845 hu a2
   let p7:=nn (fun hu=>k18 p5 hu p6)
   let p8:=fun hu=>k248 hu p7
   let p9:=fun hu=>k433 hu p3 p8
   let p10:=fun hu=>k286 hu p4
   let p11:=nn (fun hu=>k716 p1 a2 p9 p8 p10 hu)
   let p12:=nn (fun hu=>k833 a1 hu a2)
   let p13:=fun hu=>k136 p12 hu
   let p14:=nn (fun hu=>k95 p13 hu p1)
   k148 p11 p14
  have k848:c 52 = 0 → c 42 = 1 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k102 hu a0
   let p1:=fun hu=>k794 hu a2
   let p2:=fun hu=>k690 a1 p0 hu p1
   let p3:=fun hu=>k82 a1 hu
   let p4:=nn (fun hu=>k833 p3 hu a2)
   let p5:=fun hu=>k139 hu p4
   let p6:=nn (fun hu=>k844 hu a2)
   let p7:=fun hu=>k213 hu p6
   let p8:=nn (fun hu=>k21 p5 hu p7)
   let p9:=fun hu=>k206 p8 hu
   let p10:=fun hu=>k136 p4 hu
   let p11:=fun hu=>k114 hu p6
   let p12:=nn (fun hu=>k95 p10 hu p11)
   let p13:=fun hu=>k379 hu p2 p1 p9 p12 p7
   let p14:=fun hu=>k331 hu a0
   let p15:=fun hu=>k755 hu
   let p16:=nn (fun hu=>k87 p14 p15 hu)
   let p17:=fun hu=>k244 hu p16
   let p18:=nn (fun hu=>k47 p13 hu p17)
   let p19:=fun hu=>k845 hu a2
   let p20:=fun hu=>k720 a1 hu p19 p1
   let p21:=fun hu=>k369 hu p2 p20
   let p22:=fun hu=>k201 hu p16
   let p23:=nn (fun hu=>k795 p20 hu p21 p22)
   k219 p18 p23
  have k849:c 42 = 1 → c 53 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k339 hu a0
   let p1:=fun hu=>k845 hu a1
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k170 p2 hu
   let p4:=fun hu=>k794 hu a1
   let p5:=fun hu=>k690 a0 p3 hu p4
   let p6:=fun hu=>k82 a0 hu
   let p7:=nn (fun hu=>k833 p6 hu a1)
   let p8:=fun hu=>k139 hu p7
   let p9:=nn (fun hu=>k844 hu a1)
   let p10:=fun hu=>k213 hu p9
   let p11:=nn (fun hu=>k21 p8 hu p10)
   let p12:=fun hu=>k206 p11 hu
   let p13:=fun hu=>k136 p7 hu
   let p14:=fun hu=>k114 hu p9
   let p15:=nn (fun hu=>k95 p13 hu p14)
   let p16:=fun hu=>k379 hu p5 p4 p12 p15 p10
   let p17:=fun hu=>k720 a0 hu p1 p4
   let p18:=fun hu=>k369 hu p5 p17
   let p19:=fun hu=>k848 hu a0 a1
   let p20:=nn (fun hu=>k846 hu p6 a1)
   let p21:=fun hu=>k310 p20 hu
   let p22:=nn (fun hu=>k98 p19 hu p21)
   let p23:=fun hu=>k103 hu p22
   let p24:=nn (fun hu=>k44 p3 p23 hu)
   let p25:=fun hu=>k285 hu p24
   let p26:=nn (fun hu=>k795 p17 hu p18 p25)
   let p27:=fun hu=>k219 hu p26
   let p28:=nn (fun hu=>k47 p16 p27 hu)
   let p29:=nn (fun hu=>k31 hu p17 p25)
   let p30:=fun hu=>k199 p29 hu
   let p31:=fun hu=>k755 hu
   let p32:=nn (fun hu=>k87 p30 p31 hu)
   k244 p28 p32
  have k850:c 52 ≠ 0 → c 17 ≠ 1 → c 53 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k756 hu
   let p1:=nn (fun hu=>k837 hu a2)
   let p2:=fun hu=>k55 p1 hu
   let p3:=fun hu=>k794 hu a2
   let p4:=nn (fun hu=>k752 hu)
   let p5:=nn (fun hu=>k844 hu a2)
   let p6:=fun hu=>k213 hu p5
   let p7:=nn (fun hu=>k421 p2 p3 p4 hu p6)
   let p8:=fun hu=>k136 p1 hu
   let p9:=fun hu=>k114 hu p5
   let p10:=nn (fun hu=>k95 p8 hu p9)
   let p11:=fun hu=>k148 hu p10
   let p12:=nn (fun hu=>k811 p7 p11 hu p5 p9 a2)
   let p13:=fun hu=>k210 hu p12
   let p14:=nn (fun hu=>k13 hu p0 p13)
   let p15:=fun hu=>k125 p14 hu
   let p16:=fun hu=>k344 hu p10
   let p17:=fun hu=>k257 hu p5
   let p18:=fun hu=>k439 hu p16 p17
   let p19:=fun hu=>k849 hu a2
   let p20:=nn (fun hu=>k847 p19 hu a2)
   let p21:=fun hu=>k282 hu p20
   let p22:=fun hu=>k845 hu a2
   let p23:=nn (fun hu=>k772 p7 a0 hu)
   let p24:=fun hu=>k233 hu p23
   let p25:=fun hu=>k628 hu p18 p17 p21 p22 p24
   let p26:=fun hu=>k139 hu p1
   let p27:=nn (fun hu=>k21 p26 hu p6)
   let p28:=fun hu=>k206 p27 hu
   let p29:=fun hu=>k706 hu p25 p3 p28
   let p30:=nn (fun hu=>k76 hu p29 p21)
   let p31:=nn (fun hu=>k645 p30 hu p3)
   let p32:=fun hu=>k326 hu p20
   let p33:=nn (fun hu=>k705 p31 p32 hu)
   let p34:=fun hu=>k61 p33 hu
   let p35:=fun hu=>k183 hu p31
   let p36:=nn (fun hu=>k74 hu p35 p32)
   let p37:=fun hu=>k173 hu p36
   let p38:=fun hu=>k424 hu p5
   let p39:=nn (fun hu=>k98 a0 hu p38)
   let p40:=fun hu=>k103 hu p39
   let p41:=nn (fun hu=>k44 p37 p40 hu)
   let p42:=fun hu=>k285 hu p41
   let p43:=nn (fun hu=>k795 a1 hu p34 p42)
   let p44:=fun hu=>k219 hu p43
   let p45:=nn (fun hu=>k47 p15 p44 hu)
   let p46:=nn (fun hu=>k31 hu a1 p42)
   let p47:=fun hu=>k199 p46 hu
   let p48:=fun hu=>k755 hu
   let p49:=nn (fun hu=>k87 p47 p48 hu)
   k244 p45 p49
  have k851:c 41 ≠ 0 → c 53 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k837 hu a1)
   let p1:=fun hu=>k55 p0 hu
   let p2:=fun hu=>k794 hu a1
   let p3:=nn (fun hu=>k752 hu)
   let p4:=nn (fun hu=>k844 hu a1)
   let p5:=fun hu=>k213 hu p4
   let p6:=nn (fun hu=>k421 p1 p2 p3 hu p5)
   let p7:=fun hu=>k162 p6 hu
   let p8:=nn (fun hu=>k662 hu p7)
   let p9:=fun hu=>k316 p8 hu
   let p10:=fun hu=>k849 hu a1
   let p11:=fun hu=>k198 hu p4
   let p12:=fun hu=>k805 hu a0 p10 p11
   let p13:=nn (fun hu=>k847 p10 hu a1)
   let p14:=fun hu=>k288 hu p13
   let p15:=nn (fun hu=>k69 p12 hu p14)
   let p16:=fun hu=>k81 hu p13
   let p17:=fun hu=>k257 hu p4
   let p18:=fun hu=>k845 hu a1
   let p19:=fun hu=>k440 hu p18 p10 p12
   let p20:=fun hu=>k136 p0 hu
   let p21:=fun hu=>k114 hu p4
   let p22:=nn (fun hu=>k95 p20 hu p21)
   let p23:=fun hu=>k344 hu p22
   let p24:=nn (fun hu=>k714 p17 hu p19 p12 p23)
   let p25:=fun hu=>k320 hu p24
   let p26:=nn (fun hu=>k596 p15 p16 hu p25)
   let p27:=fun hu=>k151 p26 hu
   let p28:=nn (fun hu=>k433 p24 hu p19)
   let p29:=fun hu=>k233 p28 hu
   k89 p9 p27 p29
  have k852:c 53 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k851 hu a0)
   let p1:=fun hu=>k794 hu a0
   let p2:=nn (fun hu=>k645 p0 hu p1)
   let p3:=fun hu=>k849 hu a0
   let p4:=nn (fun hu=>k847 p3 hu a0)
   let p5:=fun hu=>k326 hu p4
   let p6:=nn (fun hu=>k705 p2 p5 hu)
   let p7:=fun hu=>k61 p6 hu
   let p8:=fun hu=>k280 p0 hu
   let p9:=fun hu=>k845 hu a0
   let p10:=fun hu=>k796 hu p2 p8 p9 p1
   let p11:=fun hu=>k378 hu p7 p10
   let p12:=fun hu=>k77 p0 hu
   let p13:=fun hu=>k272 p0 hu
   let p14:=fun hu=>k651 hu p12 p13 p1
   let p15:=nn (fun hu=>k837 hu a0)
   let p16:=fun hu=>k136 p15 hu
   let p17:=nn (fun hu=>k844 hu a0)
   let p18:=fun hu=>k114 hu p17
   let p19:=nn (fun hu=>k95 p16 hu p18)
   let p20:=fun hu=>k213 hu p17
   let p21:=fun hu=>k379 hu p11 p1 p14 p19 p20
   let p22:=nn (fun hu=>k850 hu p10 a0)
   let p23:=fun hu=>k331 hu p22
   let p24:=fun hu=>k755 hu
   let p25:=nn (fun hu=>k87 p23 p24 hu)
   let p26:=fun hu=>k244 hu p25
   let p27:=nn (fun hu=>k47 p21 hu p26)
   let p28:=fun hu=>k201 hu p25
   let p29:=nn (fun hu=>k795 p10 hu p7 p28)
   k219 p27 p29
  have k853:c 51 = 0 → False :=fun a0=>
   let p0:=fun hu=>k96 a0 hu
   let p1:=fun hu=>k136 hu a0
   let p2:=fun hu=>k112 a0 hu
   let p3:=fun hu=>k819 hu p0 p1 p2
   k835 p3 p1 p2
  have k854:c 50 = 0 → False :=fun a0=>
   let p0:=fun hu=>k272 hu a0
   let p1:=fun hu=>k196 a0 hu
   k851 p0 p1
  have k855:c 11 = 0 → False :=fun a0=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=fun hu=>k211 a0 hu
   k837 p0 p1
  have k856:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k255 a0 hu
   k852 p0
  have k857:c 47 = 1 → c 49 ≠ 2 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k756 hu
   let p1:=fun hu=>k753 hu
   let p2:=fun hu=>k131 hu a0
   let p3:=fun hu=>k854 hu
   let p4:=fun hu=>k651 hu p2 p3 a3
   let p5:=fun hu=>k855 hu
   let p6:=fun hu=>k511 hu p3 a0
   let p7:=nn (fun hu=>k21 p5 hu p6)
   let p8:=fun hu=>k140 p7 hu
   let p9:=nn (fun hu=>k385 a3 p0 p1 p4 p8 hu p6)
   let p10:=nn (fun hu=>k772 p9 hu a1)
   let p11:=fun hu=>k308 hu p10
   let p12:=nn (fun hu=>k89 p11 hu a1)
   let p13:=fun hu=>k151 hu p12
   let p14:=nn (fun hu=>k18 hu p13 a2)
   let p15:=fun hu=>k338 p14 hu
   let p16:=fun hu=>k796 hu a0 p15 a2 a3
   let p17:=fun hu=>k245 hu a0
   let p18:=nn (fun hu=>k658 p17 hu)
   let p19:=fun hu=>k269 p18 hu
   let p20:=fun hu=>k331 hu p10
   let p21:=fun hu=>k755 hu
   let p22:=nn (fun hu=>k87 p20 p21 hu)
   let p23:=fun hu=>k201 hu p22
   let p24:=nn (fun hu=>k795 p16 hu p19 p23)
   let p25:=fun hu=>k219 hu p24
   let p26:=fun hu=>k244 hu p22
   let p27:=nn (fun hu=>k47 hu p25 p26)
   let p28:=fun hu=>k292 p27 hu
   let p29:=fun hu=>k378 hu p19 p16
   let p30:=fun hu=>k590 hu p29 p25
   let p31:=nn (fun hu=>k53 p28 hu p30)
   let p32:=fun hu=>k336 hu p31
   let p33:=fun hu=>k125 hu p27
   let p34:=nn (fun hu=>k13 p33 p0 hu)
   let p35:=fun hu=>k210 p34 hu
   let p36:=nn (fun hu=>k16 hu p32 p35)
   let p37:=fun hu=>k853 hu
   let p38:=fun hu=>k203 hu a0
   let p39:=nn (fun hu=>k661 p38 hu)
   let p40:=fun hu=>k108 hu p39
   let p41:=nn (fun hu=>k657 hu p40)
   let p42:=fun hu=>k237 p41 hu
   let p43:=fun hu=>k372 p27 p29 p42 hu p6
   let p44:=nn (fun hu=>k95 p37 p43 hu)
   let p45:=fun hu=>k138 hu p44
   let p46:=nn (fun hu=>k54 hu p8 p45)
   k300 p36 p46
  have k858:c 31 ≠ 2 → c 48 = 2 → c 17 ≠ 1 → c 28 ≠ 2 → c 42 ≠ 0 → c 47 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k855 hu
   let p1:=fun hu=>k394 hu a0 a5
   let p2:=fun hu=>k201 hu a1
   let p3:=nn (fun hu=>k31 hu a2 p2)
   let p4:=fun hu=>k283 p3 hu
   let p5:=fun hu=>k378 hu a0 a2
   let p6:=fun hu=>k444 a2 p5 hu a5
   let p7:=nn (fun hu=>k44 p4 hu p6)
   let p8:=fun hu=>k174 p7 hu
   let p9:=nn (fun hu=>k74 p1 p8 hu)
   let p10:=fun hu=>k326 p9 hu
   let p11:=nn (fun hu=>k79 a4 hu p10)
   let p12:=fun hu=>k281 hu p11
   let p13:=fun hu=>k854 hu
   let p14:=fun hu=>k651 hu p12 p13 a6
   let p15:=fun hu=>k700 hu a6 p14
   let p16:=nn (fun hu=>k21 p0 hu p15)
   let p17:=nn (fun hu=>k795 a2 hu a0 p2)
   let p18:=fun hu=>k219 hu p17
   let p19:=fun hu=>k244 hu a1
   let p20:=nn (fun hu=>k47 hu p18 p19)
   let p21:=fun hu=>k292 p20 hu
   let p22:=fun hu=>k590 hu p5 p18
   let p23:=nn (fun hu=>k53 p21 hu p22)
   let p24:=fun hu=>k336 hu p23
   let p25:=fun hu=>k125 hu p20
   let p26:=fun hu=>k756 hu
   let p27:=nn (fun hu=>k13 p25 p26 hu)
   let p28:=fun hu=>k210 p27 hu
   let p29:=nn (fun hu=>k16 hu p24 p28)
   let p30:=fun hu=>k300 p29 hu
   let p31:=nn (fun hu=>k54 p30 hu a3)
   k140 p16 p31
  have k859:c 52 = 0 → c 17 ≠ 1 → c 51 = 2 → c 42 ≠ 0 → c 47 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k179 hu a0
   let p1:=fun hu=>k754 hu
   let p2:=nn (fun hu=>k39 p0 p1 hu)
   let p3:=fun hu=>k271 hu p2
   let p4:=nn (fun hu=>k655 hu p3)
   let p5:=fun hu=>k118 p4 hu
   let p6:=fun hu=>k757 hu
   let p7:=nn (fun hu=>k63 p5 p6 hu)
   let p8:=fun hu=>k645 hu a4 a5
   let p9:=fun hu=>k331 hu a0
   let p10:=fun hu=>k755 hu
   let p11:=nn (fun hu=>k87 p9 p10 hu)
   let p12:=fun hu=>k138 hu a2
   let p13:=nn (fun hu=>k858 hu p11 a1 p12 a3 a4 a5)
   let p14:=fun hu=>k187 p13 hu
   let p15:=fun hu=>k490 hu a4 p8 p14
   let p16:=nn (fun hu=>k79 a3 p15 hu)
   let p17:=fun hu=>k282 hu p16
   let p18:=nn (fun hu=>k76 p8 hu p17)
   let p19:=fun hu=>k854 hu
   let p20:=nn (fun hu=>k706 p18 p19 a5 hu)
   let p21:=fun hu=>k191 hu p20
   let p22:=fun hu=>k855 hu
   let p23:=fun hu=>k206 hu p20
   let p24:=nn (fun hu=>k21 p22 p23 hu)
   let p25:=fun hu=>k240 p24 hu
   let p26:=nn (fun hu=>k839 p7 p21 p25 hu)
   let p27:=fun hu=>k201 hu p11
   let p28:=fun hu=>k783 p7 hu a2 p23 p21
   let p29:=fun hu=>k756 hu
   let p30:=nn (fun hu=>k13 p28 p29 hu)
   let p31:=fun hu=>k210 p30 hu
   let p32:=fun hu=>k437 hu p27 p14 p31 p29 a4
   let p33:=nn (fun hu=>k765 a2 hu p32 p31)
   k105 p26 p33
  have k860:c 21 ≠ 1 → c 11 ≠ 2 → c 2 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k756 hu
   let p1:=fun hu=>k753 hu
   let p2:=fun hu=>k855 hu
   let p3:=nn (fun hu=>k21 p2 hu a1)
   let p4:=fun hu=>k140 p3 hu
   k385 a2 p0 p1 a0 p4 a3 a1
  have k861:c 52 ≠ 0 → c 9 = 0 → c 9 ≠ 1 → c 47 ≠ 1 → c 49 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k170 a1 hu
   let p1:=fun hu=>k585 hu a2 a0 a4
   let p2:=nn (fun hu=>k44 p0 hu p1)
   let p3:=nn (fun hu=>k761 p2 hu a0)
   let p4:=fun hu=>k33 hu p3
   let p5:=nn (fun hu=>k430 a1 p4 a2 p1 hu a3)
   let p6:=fun hu=>k281 hu p5
   let p7:=fun hu=>k854 hu
   let p8:=fun hu=>k651 hu p6 p7 a5
   let p9:=fun hu=>k700 hu a5 p8
   let p10:=fun hu=>k772 hu a0 a4
   k860 p8 p9 a5 p10
  have k862:c 51 = 2 → c 52 = 0 → c 9 ≠ 1 → c 47 ≠ 1 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k179 hu a1
   let p1:=fun hu=>k754 hu
   let p2:=nn (fun hu=>k39 p0 p1 hu)
   let p3:=fun hu=>k271 hu p2
   let p4:=nn (fun hu=>k655 hu p3)
   let p5:=fun hu=>k118 p4 hu
   let p6:=fun hu=>k757 hu
   let p7:=nn (fun hu=>k63 p5 p6 hu)
   let p8:=fun hu=>k645 hu a3 a5
   let p9:=nn (fun hu=>k18 hu a2 a4)
   let p10:=fun hu=>k338 p9 hu
   let p11:=nn (fun hu=>k859 a1 hu a0 p10 a3 a5)
   let p12:=fun hu=>k720 hu p11 a4 a5
   let p13:=nn (fun hu=>k79 p10 p12 hu)
   let p14:=fun hu=>k282 hu p13
   let p15:=nn (fun hu=>k76 p8 hu p14)
   let p16:=fun hu=>k854 hu
   let p17:=nn (fun hu=>k706 p15 p16 a5 hu)
   let p18:=fun hu=>k191 hu p17
   let p19:=fun hu=>k855 hu
   let p20:=fun hu=>k206 hu p17
   let p21:=nn (fun hu=>k21 p19 p20 hu)
   let p22:=fun hu=>k240 p21 hu
   let p23:=nn (fun hu=>k839 p7 p18 p22 hu)
   let p24:=fun hu=>k34 p11 hu
   let p25:=fun hu=>k102 hu a1
   let p26:=fun hu=>k284 p11 hu
   let p27:=nn (fun hu=>k44 p25 p26 hu)
   let p28:=fun hu=>k175 p27 hu
   let p29:=fun hu=>k783 p7 hu a0 p20 p18
   let p30:=fun hu=>k756 hu
   let p31:=nn (fun hu=>k13 p29 p30 hu)
   let p32:=fun hu=>k210 p31 hu
   let p33:=fun hu=>k437 hu p24 p28 p32 p30 a3
   let p34:=nn (fun hu=>k765 a0 hu p33 p32)
   k105 p23 p34
  have k863:c 11 = 2 → c 28 ≠ 1 → c 34 = 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k700 a0 a3 hu)
   let p1:=fun hu=>k191 hu p0
   let p2:=fun hu=>k240 a0 hu
   let p3:=fun hu=>k141 a0 hu
   let p4:=nn (fun hu=>k54 hu a1 p3)
   let p5:=fun hu=>k105 hu p4
   k839 a2 p1 p2 p5
  have k864:c 9 ≠ 1 → c 14 = 2 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k18 hu a0 a2)
   let p1:=fun hu=>k233 a1 hu
   let p2:=fun hu=>k857 hu p1 a2 a3
   let p3:=nn (fun hu=>k861 hu p0 a0 p2 p1 a3)
   let p4:=fun hu=>k331 hu p3
   let p5:=fun hu=>k755 hu
   let p6:=nn (fun hu=>k87 p4 p5 hu)
   let p7:=fun hu=>k645 hu p2 a3
   let p8:=fun hu=>k247 hu p0
   let p9:=fun hu=>k330 hu a1
   let p10:=nn (fun hu=>k5 p8 hu p9)
   let p11:=fun hu=>k338 p0 hu
   let p12:=fun hu=>k854 hu
   let p13:=fun hu=>k855 hu
   let p14:=fun hu=>k853 hu
   let p15:=fun hu=>k862 hu p3 a0 p2 a2 a3
   let p16:=nn (fun hu=>k95 p14 hu p15)
   let p17:=fun hu=>k137 hu p16
   let p18:=fun hu=>k179 hu p3
   let p19:=fun hu=>k754 hu
   let p20:=nn (fun hu=>k39 p18 p19 hu)
   let p21:=fun hu=>k271 hu p20
   let p22:=nn (fun hu=>k655 hu p21)
   let p23:=fun hu=>k118 p22 hu
   let p24:=fun hu=>k757 hu
   let p25:=nn (fun hu=>k63 p23 p24 hu)
   let p26:=fun hu=>k863 hu p17 p25 a3
   let p27:=nn (fun hu=>k21 p13 hu p26)
   let p28:=fun hu=>k206 p27 hu
   let p29:=fun hu=>k706 hu p12 a3 p28
   let p30:=nn (fun hu=>k76 p7 p29 hu)
   let p31:=fun hu=>k274 p30 hu
   let p32:=nn (fun hu=>k799 hu p7 p10 p11 a2 p31)
   let p33:=fun hu=>k720 p32 hu a2 a3
   let p34:=fun hu=>k170 p0 hu
   let p35:=fun hu=>k148 hu p16
   let p36:=nn (fun hu=>k800 a2 p6 p34 a0 p9 p35 hu p31 a3)
   let p37:=fun hu=>k302 p36 hu
   let p38:=nn (fun hu=>k858 hu p6 p33 p37 p11 p2 a3)
   let p39:=nn (fun hu=>k490 p32 p2 p7 hu)
   k187 p38 p39
  have k865:c 14 = 2 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k854 hu
   let p1:=nn (fun hu=>k864 hu a0 a1 a2)
   let p2:=fun hu=>k248 hu p1
   let p3:=fun hu=>k330 hu a0
   let p4:=nn (fun hu=>k5 hu p2 p3)
   let p5:=fun hu=>k347 p4 hu
   let p6:=fun hu=>k856 hu
   let p7:=fun hu=>k587 hu p6 a0
   let p8:=nn (fun hu=>k69 p5 p7 hu)
   let p9:=fun hu=>k230 p8 hu
   let p10:=nn (fun hu=>k92 p0 hu p9)
   let p11:=fun hu=>k298 hu p10
   let p12:=fun hu=>k700 hu a2 p11
   let p13:=fun hu=>k151 p1 hu
   let p14:=fun hu=>k233 a0 hu
   let p15:=nn (fun hu=>k89 hu p13 p14)
   let p16:=fun hu=>k308 p15 hu
   let p17:=fun hu=>k772 hu p16 p14
   k860 p11 p12 a2 p17
  have k866:c 49 ≠ 2 → c 11 ≠ 2 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k865 hu a2 a3
   let p1:=nn (fun hu=>k443 a0 p0 hu)
   let p2:=fun hu=>k151 hu p1
   let p3:=nn (fun hu=>k18 hu p2 a2)
   let p4:=fun hu=>k338 p3 hu
   let p5:=fun hu=>k857 hu a0 a2 a3
   let p6:=fun hu=>k645 hu p5 a3
   let p7:=fun hu=>k854 hu
   let p8:=fun hu=>k855 hu
   let p9:=nn (fun hu=>k21 p8 hu a1)
   let p10:=fun hu=>k206 p9 hu
   let p11:=fun hu=>k706 hu p7 a3 p10
   let p12:=nn (fun hu=>k76 p6 p11 hu)
   let p13:=fun hu=>k282 p12 hu
   let p14:=nn (fun hu=>k79 p4 hu p13)
   let p15:=nn (fun hu=>k490 p14 p5 p6 hu)
   let p16:=fun hu=>k187 hu p15
   let p17:=fun hu=>k140 p9 hu
   let p18:=nn (fun hu=>k750 a2 hu)
   let p19:=nn (fun hu=>k421 p17 a3 p18 hu a1)
   let p20:=nn (fun hu=>k772 p19 hu a0)
   let p21:=fun hu=>k331 hu p20
   let p22:=fun hu=>k755 hu
   let p23:=nn (fun hu=>k87 p21 p22 hu)
   let p24:=fun hu=>k720 p14 hu a2 a3
   let p25:=fun hu=>k102 hu p20
   let p26:=fun hu=>k690 p14 p25 hu a3
   let p27:=fun hu=>k201 hu p23
   let p28:=fun hu=>k853 hu
   let p29:=fun hu=>k862 hu p20 p2 p5 a2 a3
   let p30:=nn (fun hu=>k95 p28 hu p29)
   let p31:=fun hu=>k148 hu p30
   let p32:=nn (fun hu=>k821 p26 p27 p14 p31 p19 hu a3)
   let p33:=fun hu=>k302 p32 hu
   k858 p16 p23 p24 p33 p4 p5 a3
  have k867:c 47 ≠ 1 → c 28 ≠ 2 → c 52 = 0 → c 42 ≠ 0 → c 41 ≠ 1 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k331 hu a2
   let p1:=fun hu=>k755 hu
   let p2:=nn (fun hu=>k87 p0 p1 hu)
   let p3:=fun hu=>k645 hu a0 a6
   let p4:=nn (fun hu=>k76 p3 a4 hu)
   let p5:=fun hu=>k282 p4 hu
   let p6:=nn (fun hu=>k79 a3 hu p5)
   let p7:=fun hu=>k720 p6 hu a5 a6
   let p8:=nn (fun hu=>k858 hu p2 p7 a1 a3 a0 a6)
   let p9:=nn (fun hu=>k490 p6 a0 p3 hu)
   k187 p8 p9
  have k868:c 28 ≠ 2 → c 52 = 0 → c 42 ≠ 0 → c 11 = 1 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k140 a3 hu
   let p1:=nn (fun hu=>k54 hu p0 a0)
   let p2:=fun hu=>k300 hu p1
   let p3:=fun hu=>k854 hu
   let p4:=fun hu=>k206 a3 hu
   let p5:=fun hu=>k706 hu p3 a5 p4
   let p6:=nn (fun hu=>k867 hu a0 a1 a2 p5 a4 a5)
   let p7:=fun hu=>k796 hu p6 a2 a4 a5
   let p8:=fun hu=>k245 hu p6
   let p9:=nn (fun hu=>k658 p8 hu)
   let p10:=fun hu=>k269 p9 hu
   let p11:=fun hu=>k331 hu a1
   let p12:=fun hu=>k755 hu
   let p13:=nn (fun hu=>k87 p11 p12 hu)
   let p14:=fun hu=>k201 hu p13
   let p15:=nn (fun hu=>k795 p7 hu p10 p14)
   let p16:=fun hu=>k219 hu p15
   let p17:=fun hu=>k244 hu p13
   let p18:=nn (fun hu=>k47 hu p16 p17)
   let p19:=fun hu=>k292 p18 hu
   let p20:=fun hu=>k378 hu p10 p7
   let p21:=fun hu=>k590 hu p20 p16
   let p22:=nn (fun hu=>k53 p19 hu p21)
   let p23:=fun hu=>k336 hu p22
   let p24:=fun hu=>k125 hu p18
   let p25:=fun hu=>k756 hu
   let p26:=nn (fun hu=>k13 p24 p25 hu)
   let p27:=fun hu=>k210 p26 hu
   k16 p2 p23 p27
  have k869:c 52 = 0 → c 42 ≠ 0 → c 11 ≠ 2 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k331 hu a0
   let p1:=fun hu=>k755 hu
   let p2:=nn (fun hu=>k87 p0 p1 hu)
   let p3:=fun hu=>k853 hu
   let p4:=fun hu=>k855 hu
   let p5:=nn (fun hu=>k21 p4 hu a2)
   let p6:=nn (fun hu=>k868 hu a0 a1 p5 a3 a4)
   let p7:=fun hu=>k138 p6 hu
   let p8:=nn (fun hu=>k95 p3 hu p7)
   let p9:=fun hu=>k148 hu p8
   let p10:=fun hu=>k302 hu p6
   let p11:=fun hu=>k797 hu a1 a3 p2 p9 p10 a4
   let p12:=fun hu=>k645 hu p11 a4
   let p13:=fun hu=>k854 hu
   let p14:=fun hu=>k206 p5 hu
   let p15:=fun hu=>k706 hu p13 a4 p14
   let p16:=nn (fun hu=>k76 p12 p15 hu)
   let p17:=fun hu=>k282 p16 hu
   let p18:=nn (fun hu=>k79 a1 hu p17)
   let p19:=fun hu=>k102 hu a0
   let p20:=fun hu=>k690 p18 p19 hu a4
   let p21:=fun hu=>k201 hu p2
   let p22:=fun hu=>k179 hu a0
   let p23:=fun hu=>k754 hu
   let p24:=nn (fun hu=>k39 p22 p23 hu)
   k821 p20 p21 p18 p9 p24 p10 a4
  have k870:c 47 ≠ 1 → c 22 ≠ 1 → c 42 ≠ 0 → c 41 ≠ 1 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k645 hu a0 a5
   let p1:=nn (fun hu=>k76 p0 a3 hu)
   let p2:=fun hu=>k282 p1 hu
   let p3:=nn (fun hu=>k79 a2 hu p2)
   let p4:=fun hu=>k339 hu p3
   let p5:=nn (fun hu=>k18 hu p4 a4)
   let p6:=fun hu=>k170 p5 hu
   let p7:=nn (fun hu=>k490 p3 a0 p0 hu)
   let p8:=fun hu=>k175 hu p7
   k44 p6 a1 p8
  have k871:c 22 = 0 → c 40 ≠ 1 → c 42 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k170 hu a0
   let p1:=nn (fun hu=>k18 p0 hu a3)
   let p2:=fun hu=>k339 p1 hu
   let p3:=fun hu=>k173 a0 hu
   let p4:=nn (fun hu=>k74 p3 a1 hu)
   let p5:=fun hu=>k326 p4 hu
   k79 a2 p2 p5
  have k872:c 42 ≠ 0 → c 11 ≠ 2 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k869 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k866 hu a1 a2 a3)
   let p2:=fun hu=>k310 p1 hu
   let p3:=nn (fun hu=>k98 p0 hu p2)
   let p4:=fun hu=>k103 hu p3
   let p5:=fun hu=>k854 hu
   let p6:=fun hu=>k855 hu
   let p7:=nn (fun hu=>k21 p6 hu a1)
   let p8:=fun hu=>k206 p7 hu
   let p9:=fun hu=>k706 hu p5 a3 p8
   let p10:=nn (fun hu=>k870 hu p4 a0 p9 a2 a3)
   let p11:=fun hu=>k796 hu p10 a0 a2 a3
   let p12:=fun hu=>k245 hu p10
   let p13:=nn (fun hu=>k658 p12 hu)
   let p14:=fun hu=>k269 p13 hu
   let p15:=fun hu=>k183 hu p10
   let p16:=fun hu=>k871 hu p15 a0 a2
   let p17:=nn (fun hu=>k44 p16 p4 hu)
   let p18:=fun hu=>k285 hu p17
   let p19:=nn (fun hu=>k795 p11 hu p14 p18)
   let p20:=fun hu=>k219 hu p19
   let p21:=nn (fun hu=>k31 hu p11 p18)
   let p22:=fun hu=>k199 p21 hu
   let p23:=fun hu=>k755 hu
   let p24:=nn (fun hu=>k87 p22 p23 hu)
   let p25:=fun hu=>k244 hu p24
   let p26:=nn (fun hu=>k47 hu p20 p25)
   let p27:=fun hu=>k292 p26 hu
   let p28:=fun hu=>k378 hu p14 p11
   let p29:=fun hu=>k590 hu p28 p20
   let p30:=nn (fun hu=>k53 p27 hu p29)
   let p31:=fun hu=>k336 hu p30
   let p32:=fun hu=>k125 hu p26
   let p33:=fun hu=>k756 hu
   let p34:=nn (fun hu=>k13 p32 p33 hu)
   let p35:=fun hu=>k210 p34 hu
   let p36:=nn (fun hu=>k16 hu p31 p35)
   let p37:=fun hu=>k140 p7 hu
   let p38:=fun hu=>k853 hu
   let p39:=fun hu=>k203 hu p10
   let p40:=nn (fun hu=>k661 p39 hu)
   let p41:=fun hu=>k108 hu p40
   let p42:=nn (fun hu=>k657 hu p41)
   let p43:=fun hu=>k237 p42 hu
   let p44:=fun hu=>k372 p26 p28 p43 hu a1
   let p45:=nn (fun hu=>k95 p38 p44 hu)
   let p46:=fun hu=>k138 hu p45
   let p47:=nn (fun hu=>k54 hu p37 p46)
   k300 p36 p47
  have k873:c 11 ≠ 2 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k872 hu a0 a1 a2)
   let p1:=fun hu=>k80 p0 hu
   let p2:=fun hu=>k286 hu p0
   let p3:=fun hu=>k440 hu a1 p1 p2
   let p4:=nn (fun hu=>k852 hu)
   let p5:=fun hu=>k855 hu
   let p6:=nn (fun hu=>k21 p5 hu a0)
   let p7:=fun hu=>k206 p6 hu
   let p8:=nn (fun hu=>k704 p0 hu p3 p4 a2 p7)
   let p9:=fun hu=>k865 hu a1 a2
   k433 p8 p9 p3
  have k874:c 42 = 0 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k853 hu
   let p1:=nn (fun hu=>k873 hu a1 a2)
   let p2:=fun hu=>k865 hu a1 a2
   let p3:=fun hu=>k80 a0 hu
   let p4:=fun hu=>k286 hu a0
   let p5:=fun hu=>k440 hu a1 p3 p4
   let p6:=fun hu=>k280 hu a0
   let p7:=fun hu=>k838 hu p2 p5 p4 a1 p6
   let p8:=fun hu=>k754 hu
   let p9:=nn (fun hu=>k39 p7 p8 hu)
   let p10:=fun hu=>k271 hu p9
   let p11:=nn (fun hu=>k655 hu p10)
   let p12:=fun hu=>k118 p11 hu
   let p13:=fun hu=>k757 hu
   let p14:=nn (fun hu=>k63 p12 p13 hu)
   let p15:=nn (fun hu=>k863 p1 hu p14 a2)
   let p16:=fun hu=>k137 p15 hu
   let p17:=fun hu=>k55 hu p15
   let p18:=fun hu=>k830 a0 p2 a1 hu p17
   k95 p0 p16 p18
  have k875:c 34 = 2 → c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k323 hu a0
   let p1:=nn (fun hu=>k873 hu a1 a2)
   let p2:=nn (fun hu=>k863 p1 hu a0 a2)
   let p3:=fun hu=>k55 hu p2
   let p4:=fun hu=>k853 hu
   let p5:=fun hu=>k137 p2 hu
   let p6:=nn (fun hu=>k95 p4 p5 hu)
   let p7:=fun hu=>k149 hu p6
   let p8:=fun hu=>k787 hu p0 p3 p7
   let p9:=fun hu=>k874 hu a1 a2
   let p10:=nn (fun hu=>k700 p1 a2 hu)
   let p11:=fun hu=>k854 hu
   let p12:=nn (fun hu=>k651 p10 hu p11 a2)
   let p13:=fun hu=>k281 p12 hu
   let p14:=nn (fun hu=>k79 p9 p13 hu)
   let p15:=fun hu=>k326 hu p14
   let p16:=nn (fun hu=>k765 p6 p3 hu p8)
   let p17:=fun hu=>k511 p1 p11 hu
   k781 p8 p15 p16 p17
  have k876:c 9 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k755 hu
   let p1:=fun hu=>k754 hu
   let p2:=fun hu=>k757 hu
   let p3:=fun hu=>k875 hu a0 a1
   let p4:=nn (fun hu=>k63 hu p2 p3)
   let p5:=fun hu=>k118 hu p4
   let p6:=nn (fun hu=>k655 p5 hu)
   let p7:=fun hu=>k271 p6 hu
   let p8:=nn (fun hu=>k39 hu p1 p7)
   let p9:=fun hu=>k865 hu a0 a1
   let p10:=nn (fun hu=>k777 p8 p9 hu)
   let p11:=fun hu=>k333 hu p10
   let p12:=nn (fun hu=>k87 hu p0 p11)
   let p13:=fun hu=>k199 hu p12
   let p14:=fun hu=>k310 hu p10
   let p15:=nn (fun hu=>k443 p14 p9 hu)
   let p16:=fun hu=>k151 hu p15
   let p17:=fun hu=>k104 hu p10
   let p18:=nn (fun hu=>k873 hu a0 a1)
   let p19:=nn (fun hu=>k700 p18 a1 hu)
   let p20:=fun hu=>k854 hu
   let p21:=nn (fun hu=>k651 p19 hu p20 a1)
   let p22:=fun hu=>k281 p21 hu
   let p23:=fun hu=>k511 p18 p20 hu
   let p24:=fun hu=>k430 hu p13 p16 p17 p22 p23
   k18 p24 p16 a0
  have k877:c 21 = 1 → c 2 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k856 hu
   let p1:=fun hu=>k854 hu
   let p2:=nn (fun hu=>k651 a0 hu p1 a1)
   let p3:=fun hu=>k281 p2 hu
   let p4:=nn (fun hu=>k876 hu a1)
   let p5:=fun hu=>k340 p4 hu
   let p6:=nn (fun hu=>k79 hu p3 p5)
   let p7:=fun hu=>k19 hu p4
   let p8:=fun hu=>k768 p6 hu p7
   let p9:=nn (fun hu=>k58 p0 hu p8)
   let p10:=fun hu=>k286 hu p6
   let p11:=fun hu=>k298 a0 hu
   let p12:=nn (fun hu=>k92 p1 p11 hu)
   let p13:=fun hu=>k230 hu p12
   let p14:=nn (fun hu=>k69 p10 hu p13)
   k351 p9 p14
  have k878:c 2 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k877 hu a0
   let p1:=fun hu=>k700 hu a0 p0
   let p2:=nn (fun hu=>k860 p0 p1 a0 hu)
   let p3:=nn (fun hu=>k876 hu a0)
   let p4:=fun hu=>k152 p3 hu
   let p5:=nn (fun hu=>k772 p2 hu p4)
   let p6:=fun hu=>k102 hu p5
   let p7:=fun hu=>k172 p3 hu
   let p8:=nn (fun hu=>k44 p6 hu p7)
   let p9:=fun hu=>k284 hu p8
   let p10:=fun hu=>k340 p3 hu
   let p11:=fun hu=>k621 p8 hu p10 a0
   let p12:=fun hu=>k369 hu p11 p9
   let p13:=fun hu=>k331 hu p5
   let p14:=fun hu=>k755 hu
   let p15:=nn (fun hu=>k87 p13 p14 hu)
   let p16:=fun hu=>k201 hu p15
   let p17:=nn (fun hu=>k795 p9 hu p12 p16)
   let p18:=fun hu=>k219 hu p17
   let p19:=fun hu=>k244 hu p15
   let p20:=nn (fun hu=>k47 hu p18 p19)
   let p21:=fun hu=>k292 p20 hu
   let p22:=fun hu=>k590 hu p11 p18
   let p23:=nn (fun hu=>k53 p21 hu p22)
   let p24:=fun hu=>k336 hu p23
   let p25:=fun hu=>k125 hu p20
   let p26:=fun hu=>k756 hu
   let p27:=nn (fun hu=>k13 p25 p26 hu)
   let p28:=fun hu=>k210 p27 hu
   let p29:=nn (fun hu=>k16 hu p24 p28)
   let p30:=fun hu=>k855 hu
   let p31:=nn (fun hu=>k21 p30 hu p1)
   let p32:=fun hu=>k140 p31 hu
   let p33:=fun hu=>k853 hu
   let p34:=fun hu=>k379 p20 p11 a0 p0 hu p1
   let p35:=nn (fun hu=>k95 p33 p34 hu)
   let p36:=fun hu=>k138 hu p35
   let p37:=nn (fun hu=>k54 hu p32 p36)
   k300 p29 p37
  have k879:c 41 = 2 → False :=fun a0=>
   let p0:=fun hu=>k111 hu a0
   k878 p0
  have k880:c 21 = 2 → False :=fun a0=>
   let p0:=fun hu=>k165 hu a0
   k878 p0
  have k881:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k177 hu a0
   k878 p0
  have k882:c 20 = 2 → False :=fun a0=>
   let p0:=fun hu=>k226 hu a0
   k878 p0
  have k883:c 15 = 1 → False :=fun a0=>
   let p0:=fun hu=>k142 a0 hu
   let p1:=nn (fun hu=>k666 p0 hu)
   k881 p1
  have k884:c 47 = 1 → False :=fun a0=>
   let p0:=fun hu=>k203 hu a0
   let p1:=nn (fun hu=>k661 p0 hu)
   k882 p1
  have k885:c 9 ≠ 1 → c 19 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k878 hu)
   let p1:=nn (fun hu=>k852 hu)
   let p2:=fun hu=>k161 a1 hu
   let p3:=nn (fun hu=>k662 p2 hu)
   let p4:=fun hu=>k317 p3 hu
   let p5:=fun hu=>k586 hu p1 a0 p4 p0
   let p6:=fun hu=>k755 hu
   let p7:=nn (fun hu=>k87 p5 p6 hu)
   let p8:=fun hu=>k201 hu p7
   let p9:=fun hu=>k179 a1 hu
   let p10:=fun hu=>k761 hu p8 p9
   let p11:=fun hu=>k585 hu a0 p9 p4
   let p12:=nn (fun hu=>k44 hu p10 p11)
   let p13:=fun hu=>k283 hu p12
   let p14:=nn (fun hu=>k386 p0 p13 a0 hu p11)
   let p15:=fun hu=>k281 p14 hu
   let p16:=fun hu=>k170 hu p12
   let p17:=nn (fun hu=>k18 p16 a0 hu)
   let p18:=fun hu=>k340 p17 hu
   let p19:=nn (fun hu=>k79 hu p15 p18)
   let p20:=fun hu=>k286 hu p19
   let p21:=fun hu=>k856 hu
   let p22:=fun hu=>k333 p7 hu
   let p23:=nn (fun hu=>k777 a1 hu p22)
   let p24:=fun hu=>k587 hu p21 p23
   let p25:=fun hu=>k854 hu
   let p26:=fun hu=>k273 p14 hu
   let p27:=nn (fun hu=>k92 p25 p26 hu)
   let p28:=fun hu=>k230 hu p27
   k69 p20 p24 p28
  have k886:c 19 = 0 → False :=fun a0=>
   let p0:=fun hu=>k856 hu
   let p1:=fun hu=>k161 a0 hu
   let p2:=nn (fun hu=>k662 p1 hu)
   let p3:=fun hu=>k317 p2 hu
   let p4:=nn (fun hu=>k885 hu a0)
   let p5:=fun hu=>k151 p4 hu
   let p6:=nn (fun hu=>k443 p3 hu p5)
   let p7:=fun hu=>k587 hu p0 p6
   let p8:=fun hu=>k854 hu
   let p9:=fun hu=>k879 hu
   let p10:=fun hu=>k465 hu p3 p4 p9
   let p11:=nn (fun hu=>k92 p8 p10 hu)
   let p12:=fun hu=>k230 hu p11
   let p13:=nn (fun hu=>k69 hu p7 p12)
   let p14:=nn (fun hu=>k418 p4 hu p7 p3)
   k286 p13 p14
  have k887:c 19 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k886 hu
   let p1:=fun hu=>k754 hu
   k39 p0 p1 a0
  have k888:c 0 = 2 → False :=fun a0=>
   let p0:=fun hu=>k271 a0 hu
   k887 p0
  have k889:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k118 hu a0
   let p1:=nn (fun hu=>k655 p0 hu)
   k888 p1
  have k890:c 34 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k889 hu
   let p1:=fun hu=>k757 hu
   k63 p0 p1 a0
  have k891:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k277 hu a0
   k890 p0
  have k892:c 23 = 2 → False :=fun a0=>
   let p0:=fun hu=>k323 a0 hu
   k890 p0
  have k893:c 29 = 0 → False :=fun a0=>
   let p0:=fun hu=>k145 a0 hu
   let p1:=fun hu=>k891 hu
   let p2:=nn (fun hu=>k85 p0 hu p1)
   let p3:=fun hu=>k341 hu p2
   let p4:=fun hu=>k250 hu a0
   let p5:=fun hu=>k883 hu
   let p6:=nn (fun hu=>k29 p4 p5 hu)
   let p7:=fun hu=>k129 hu p6
   k659 p3 p7
  have k894:c 11 = 1 → False :=fun a0=>
   let p0:=fun hu=>k206 a0 hu
   let p1:=fun hu=>k880 hu
   let p2:=nn (fun hu=>k41 hu p0 p1)
   let p3:=fun hu=>k190 hu p2
   let p4:=fun hu=>k883 hu
   let p5:=fun hu=>k893 hu
   let p6:=fun hu=>k239 a0 hu
   let p7:=nn (fun hu=>k57 p5 p6 hu)
   let p8:=fun hu=>k252 hu p7
   k29 p3 p4 p8
  have k895:c 11 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k855 hu
   let p1:=fun hu=>k894 hu
   k21 p0 p1 a0
  have k896:c 28 = 2 → False :=fun a0=>
   let p0:=fun hu=>k141 hu a0
   k895 p0
  have k897:c 29 = 2 → False :=fun a0=>
   let p0:=fun hu=>k240 hu a0
   k895 p0
  have k898:c 29 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k893 hu
   let p1:=fun hu=>k897 hu
   k57 p0 a0 p1
  have k899:c 23 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k892 hu
   let p1:=nn (fun hu=>k46 a0 hu p0)
   let p2:=nn (fun hu=>k898 hu)
   k159 p1 p2
  have k900:c 28 = 0 → False :=fun a0=>
   let p0:=fun hu=>k105 hu a0
   k899 p0
  have k901:c 7 = 0 → False :=fun a0=>
   let p0:=fun hu=>k289 a0 hu
   k899 p0
  have k902:c 28 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k900 hu
   let p1:=fun hu=>k896 hu
   k54 p0 a0 p1
  have k903:c 7 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k901 hu
   let p1:=fun hu=>k756 hu
   k13 p0 p1 a0
  have k904:c 51 = 1 → False :=fun a0=>
   let p0:=fun hu=>k137 hu a0
   k902 p0
  have k905:c 8 = 2 → False :=fun a0=>
   let p0:=fun hu=>k210 hu a0
   k903 p0
  have k906:c 51 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k853 hu
   let p1:=fun hu=>k904 hu
   k95 p0 p1 a0
  have k907:c 18 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k906 hu)
   let p1:=fun hu=>k900 hu
   let p2:=fun hu=>k905 hu
   k765 p0 p1 a0 p2
  have k908:c 22 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k907 hu)
   let p1:=fun hu=>k905 hu
   let p2:=fun hu=>k884 hu
   k790 p0 p1 a0 p2
  have k909:c 40 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k905 hu
   let p1:=nn (fun hu=>k907 hu)
   let p2:=fun hu=>k884 hu
   k781 p0 a0 p1 p2
  have k910:c 9 = 1 → False :=fun a0=>
   let p0:=fun hu=>k171 a0 hu
   k908 p0
  have k911:c 47 = 2 → False :=fun a0=>
   let p0:=fun hu=>k184 hu a0
   k909 p0
  have k912:c 42 = 2 → False :=fun a0=>
   let p0:=fun hu=>k326 hu a0
   k909 p0
  have k913:c 47 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k884 hu
   let p1:=fun hu=>k911 hu
   k86 a0 p0 p1
  have k914:c 41 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k879 hu
   let p1:=nn (fun hu=>k76 hu a0 p0)
   let p2:=nn (fun hu=>k913 hu)
   k130 p1 p2
  have k915:c 50 = 1 → False :=fun a0=>
   let p0:=fun hu=>k273 hu a0
   k914 p0
  have k916:c 42 = 1 → False :=fun a0=>
   let p0:=fun hu=>k281 hu a0
   k914 p0
  have k917:c 50 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k854 hu
   let p1:=fun hu=>k915 hu
   k92 p0 p1 a0
  have k918:c 42 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k916 hu
   let p1:=fun hu=>k912 hu
   k79 a0 p0 p1
  have k919:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k230 a0 hu
   k917 p0
  have k920:c 37 = 0 → False :=fun a0=>
   let p0:=fun hu=>k286 a0 hu
   k918 p0
  have k921:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k338 a0 hu
   k918 p0
  have k922:c 30 = 2 → False :=fun a0=>
   let p0:=fun hu=>k921 hu
   let p1:=fun hu=>k910 hu
   let p2:=nn (fun hu=>k18 p0 p1 hu)
   let p3:=fun hu=>k155 a0 hu
   let p4:=fun hu=>k59 hu a0
   let p5:=fun hu=>k920 hu
   k572 p2 p3 p4 p5
  have k923:c 37 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k920 hu
   let p1:=fun hu=>k919 hu
   k69 p0 a0 p1
  have k924:c 30 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k856 hu
   let p1:=fun hu=>k922 hu
   k58 p0 a0 p1
  have k925:False :=
   let p0:=nn (fun hu=>k924 hu)
   let p1:=nn (fun hu=>k923 hu)
   k351 p0 p1
  exact k925
