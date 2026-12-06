import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27604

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

end PEqualNP.Outside.L_lib_27604

open PEqualNP.Outside.L_lib_27604 in
theorem PEqualNP.Outside.L_lib_27604 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 6), (0, 8), (0, 18), (0, 45), (1, 12), (1, 24), (1, 47), (1, 48), (2, 21), (2, 25), (2, 29), (2, 41), (3, 11), (3, 12), (3, 26), (3, 47), (4, 22), (4, 24), (4, 47), (5, 9), (5, 11), (5, 12), (5, 35), (6, 23), (6, 37), (7, 8), (7, 13), (7, 20), (7, 30), (7, 45), (8, 10), (8, 19), (9, 16), (9, 17), (9, 21), (9, 28), (9, 41), (10, 18), (10, 23), (10, 48), (11, 24), (11, 49), (12, 28), (13, 14), (13, 23), (13, 44), (14, 22), (14, 26), (14, 43), (14, 47), (15, 17), (15, 22), (15, 26), (15, 27), (15, 43), (16, 23), (16, 40), (17, 34), (17, 35), (18, 37), (18, 46), (19, 20), (19, 23), (20, 22), (20, 42), (20, 44), (21, 33), (21, 49), (22, 34), (23, 25), (23, 31), (23, 32), (23, 33), (23, 39), (23, 41), (23, 42), (23, 45), (23, 46), (23, 49), (24, 26), (24, 27), (24, 28), (24, 34), (24, 35), (24, 43), (25, 30), (27, 38), (29, 30), (29, 31), (29, 49), (30, 36), (30, 39), (31, 36), (32, 38), (32, 44), (33, 38), (35, 46), (36, 37), (36, 46), (37, 39), (38, 40), (38, 49), (40, 42), (40, 44), (40, 48), (41, 48), (48, 49)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 23) (col0 49) (col0 n)
  have h : ∀ e ∈ [(0, 6), (0, 8), (0, 18), (0, 45), (1, 12), (1, 24), (1, 47), (1, 48), (2, 21), (2, 25), (2, 29), (2, 41), (3, 11), (3, 12), (3, 26), (3, 47), (4, 22), (4, 24), (4, 47), (5, 9), (5, 11), (5, 12), (5, 35), (6, 23), (6, 37), (7, 8), (7, 13), (7, 20), (7, 30), (7, 45), (8, 10), (8, 19), (9, 16), (9, 17), (9, 21), (9, 28), (9, 41), (10, 18), (10, 23), (10, 48), (11, 24), (11, 49), (12, 28), (13, 14), (13, 23), (13, 44), (14, 22), (14, 26), (14, 43), (14, 47), (15, 17), (15, 22), (15, 26), (15, 27), (15, 43), (16, 23), (16, 40), (17, 34), (17, 35), (18, 37), (18, 46), (19, 20), (19, 23), (20, 22), (20, 42), (20, 44), (21, 33), (21, 49), (22, 34), (23, 25), (23, 31), (23, 32), (23, 33), (23, 39), (23, 41), (23, 42), (23, 45), (23, 46), (23, 49), (24, 26), (24, 27), (24, 28), (24, 34), (24, 35), (24, 43), (25, 30), (27, 38), (29, 30), (29, 31), (29, 49), (30, 36), (30, 39), (31, 36), (32, 38), (32, 44), (33, 38), (35, 46), (36, 37), (36, 46), (37, 39), (38, 40), (38, 49), (40, 42), (40, 44), (40, 48), (41, 48), (48, 49)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 23) (col0 49) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 23 = 0 := perm_left (col0 23) (col0 49)
  have cv0 : c 49 = 1 := perm_right (col0 23) (col0 49) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨e49, h⟩ := peel h
  have ⟨e50, h⟩ := peel h
  have ⟨e51, h⟩ := peel h
  have ⟨e52, h⟩ := peel h
  have ⟨e53, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e67, h⟩ := peel h
  have ⟨e68, h⟩ := peel h
  have ⟨e69, h⟩ := peel h
  have ⟨e70, h⟩ := peel h
  have ⟨e71, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e73, h⟩ := peel h
  have ⟨e74, h⟩ := peel h
  have ⟨e75, h⟩ := peel h
  have ⟨e76, h⟩ := peel h
  have ⟨e77, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e79, h⟩ := peel h
  have ⟨e80, h⟩ := peel h
  have ⟨e81, h⟩ := peel h
  have ⟨e82, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have k0 : c 23 ≠ 0 → False := fun h => h cu0
  have k1 : c 49 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k10 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k11 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k12 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k13 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k14 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k15 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k16 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k17 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k18 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k19 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k20 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k21 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k22 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k23 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k24 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k25 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k26 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k27 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k28 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k29 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k30 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k31 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k32 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k33 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k34 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k35 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k36 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k37 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k38 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k39 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k40 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k41 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k42 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k43 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k44 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k45 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k46 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k47 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k48 : c 0 = 1 → c 6 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k49 : c 0 = 2 → c 6 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k50 : c 0 = 0 → c 8 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k51 : c 0 = 1 → c 8 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k52 : c 0 = 2 → c 8 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k53 : c 0 = 0 → c 18 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k54 : c 0 = 1 → c 18 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k55 : c 0 = 2 → c 18 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k56 : c 0 = 1 → c 45 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k57 : c 0 = 2 → c 45 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k58 : c 1 = 1 → c 12 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k59 : c 1 = 2 → c 12 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k60 : c 1 = 1 → c 24 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k61 : c 1 = 2 → c 24 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k62 : c 1 = 1 → c 47 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k63 : c 1 = 2 → c 47 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k64 : c 1 = 0 → c 48 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k65 : c 2 = 0 → c 21 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k66 : c 2 = 2 → c 21 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k67 : c 2 = 1 → c 25 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k68 : c 2 = 2 → c 25 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k69 : c 2 = 0 → c 29 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k70 : c 2 = 2 → c 29 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k71 : c 2 = 1 → c 41 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k72 : c 2 = 2 → c 41 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k73 : c 3 = 0 → c 11 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k74 : c 3 = 2 → c 11 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k75 : c 3 = 0 → c 12 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k76 : c 3 = 1 → c 12 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k77 : c 3 = 1 → c 26 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k78 : c 3 = 2 → c 26 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k79 : c 3 = 0 → c 47 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k80 : c 3 = 1 → c 47 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k81 : c 3 = 2 → c 47 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k82 : c 4 = 1 → c 22 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k83 : c 4 = 2 → c 22 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k84 : c 4 = 0 → c 24 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k85 : c 4 = 1 → c 24 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k86 : c 4 = 2 → c 24 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k87 : c 4 = 0 → c 47 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k88 : c 4 = 1 → c 47 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k89 : c 4 = 2 → c 47 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k90 : c 5 = 0 → c 9 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k91 : c 5 = 0 → c 11 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k92 : c 5 = 2 → c 11 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k93 : c 5 = 0 → c 12 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k94 : c 5 = 1 → c 12 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k95 : c 5 = 2 → c 12 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k96 : c 5 = 0 → c 35 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k97 : c 5 = 1 → c 35 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k98 : c 6 = 0 → c 23 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k99 : c 6 = 1 → c 37 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k100 : c 6 = 2 → c 37 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k101 : c 7 = 0 → c 8 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k102 : c 7 = 1 → c 8 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k103 : c 7 = 2 → c 8 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k104 : c 7 = 1 → c 13 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k105 : c 7 = 0 → c 20 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k106 : c 7 = 1 → c 20 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k107 : c 7 = 0 → c 30 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k108 : c 7 = 2 → c 30 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k109 : c 7 = 1 → c 45 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k110 : c 7 = 2 → c 45 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k111 : c 8 = 1 → c 10 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k112 : c 8 = 2 → c 10 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k113 : c 8 = 1 → c 19 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k114 : c 8 = 2 → c 19 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k115 : c 9 = 1 → c 16 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k116 : c 9 = 2 → c 16 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k117 : c 9 = 0 → c 17 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k118 : c 9 = 1 → c 17 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k119 : c 9 = 2 → c 17 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k120 : c 9 = 0 → c 21 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k121 : c 9 = 2 → c 21 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k122 : c 9 = 1 → c 28 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k123 : c 9 = 1 → c 41 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k124 : c 9 = 2 → c 41 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k125 : c 10 = 1 → c 18 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k126 : c 10 = 2 → c 18 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k127 : c 10 = 0 → c 23 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k128 : c 10 = 2 → c 48 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k129 : c 11 = 0 → c 24 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k130 : c 11 = 2 → c 24 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k131 : c 11 = 1 → c 49 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k132 : c 12 = 2 → c 28 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k133 : c 13 = 2 → c 14 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k134 : c 13 = 0 → c 23 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k135 : c 13 = 2 → c 44 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k136 : c 14 = 0 → c 22 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k137 : c 14 = 1 → c 22 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k138 : c 14 = 2 → c 22 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k139 : c 14 = 0 → c 26 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k140 : c 14 = 1 → c 26 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k141 : c 14 = 2 → c 26 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k142 : c 14 = 0 → c 47 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k143 : c 14 = 1 → c 47 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k144 : c 14 = 2 → c 47 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k145 : c 15 = 1 → c 17 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k146 : c 15 = 2 → c 17 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k147 : c 15 = 0 → c 22 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k148 : c 15 = 1 → c 22 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k149 : c 15 = 2 → c 22 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k150 : c 15 = 0 → c 26 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k151 : c 15 = 1 → c 26 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k152 : c 15 = 2 → c 26 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k153 : c 15 = 1 → c 27 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k154 : c 15 = 2 → c 27 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k155 : c 16 = 0 → c 23 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k156 : c 16 = 1 → c 40 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k157 : c 16 = 2 → c 40 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k158 : c 17 = 1 → c 34 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k159 : c 17 = 2 → c 34 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k160 : c 17 = 1 → c 35 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k161 : c 17 = 2 → c 35 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k162 : c 18 = 0 → c 37 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k163 : c 18 = 1 → c 37 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k164 : c 18 = 2 → c 37 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k165 : c 18 = 1 → c 46 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k166 : c 18 = 2 → c 46 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k167 : c 19 = 1 → c 20 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k168 : c 19 = 2 → c 20 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k169 : c 19 = 0 → c 23 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k170 : c 20 = 0 → c 22 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k171 : c 20 = 1 → c 42 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k172 : c 20 = 2 → c 42 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k173 : c 20 = 0 → c 44 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k174 : c 20 = 2 → c 44 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k175 : c 21 = 1 → c 49 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k176 : c 22 = 0 → c 34 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k177 : c 22 = 1 → c 34 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k178 : c 22 = 2 → c 34 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k179 : c 23 = 0 → c 25 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k180 : c 23 = 0 → c 31 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k181 : c 23 = 0 → c 32 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k182 : c 23 = 0 → c 39 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k183 : c 23 = 0 → c 41 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k184 : c 23 = 0 → c 42 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k185 : c 23 = 0 → c 45 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k186 : c 23 = 0 → c 46 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k187 : c 24 = 0 → c 26 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k188 : c 24 = 1 → c 26 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k189 : c 24 = 2 → c 26 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k190 : c 24 = 1 → c 27 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k191 : c 24 = 2 → c 27 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k192 : c 24 = 0 → c 28 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k193 : c 24 = 0 → c 34 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k194 : c 24 = 1 → c 34 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k195 : c 24 = 2 → c 34 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k196 : c 24 = 0 → c 35 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k197 : c 24 = 1 → c 35 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k198 : c 25 = 1 → c 30 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k199 : c 25 = 2 → c 30 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k200 : c 27 = 0 → c 38 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k201 : c 29 = 0 → c 30 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k202 : c 29 = 2 → c 30 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k203 : c 29 = 2 → c 31 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k204 : c 29 = 1 → c 49 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k205 : c 30 = 0 → c 36 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k206 : c 30 = 1 → c 36 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k207 : c 30 = 2 → c 36 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k208 : c 30 = 1 → c 39 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k209 : c 30 = 2 → c 39 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k210 : c 31 = 1 → c 36 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k211 : c 32 = 2 → c 38 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k212 : c 32 = 1 → c 44 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k213 : c 35 = 1 → c 46 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k214 : c 36 = 0 → c 37 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k215 : c 36 = 2 → c 37 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k216 : c 36 = 1 → c 46 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k217 : c 36 = 2 → c 46 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k218 : c 37 = 1 → c 39 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k219 : c 37 = 2 → c 39 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k220 : c 38 = 0 → c 40 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k221 : c 38 = 2 → c 40 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k222 : c 38 = 1 → c 49 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k223 : c 40 = 1 → c 42 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k224 : c 40 = 2 → c 42 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k225 : c 40 = 0 → c 44 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k226 : c 40 = 1 → c 44 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k227 : c 40 = 0 → c 48 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k228 : c 40 = 2 → c 48 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k229 : c 41 = 2 → c 48 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k230 : c 48 = 1 → c 49 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k231 : c 6 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k98 a0 p0
  have k232 : c 10 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k127 a0 p0
  have k233 : c 11 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k131 a0 p0
  have k234 : c 13 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k134 a0 p0
  have k235 : c 16 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k155 a0 p0
  have k236 : c 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k169 a0 p0
  have k237 : c 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k175 a0 p0
  have k238 : c 25 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k179 p0 a0
  have k239 : c 31 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k180 p0 a0
  have k240 : c 32 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k181 p0 a0
  have k241 : c 39 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k182 p0 a0
  have k242 : c 41 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k183 p0 a0
  have k243 : c 42 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k184 p0 a0
  have k244 : c 45 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k185 p0 a0
  have k245 : c 46 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k186 p0 a0
  have k246 : c 29 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k204 a0 p0
  have k247 : c 38 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k222 a0 p0
  have k248 : c 48 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k230 a0 p0
  have k249 : c 20 = 2 → c 40 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k240 hu
    let p1 := fun hu => k243 hu
    let p2 := fun hu => k172 a0 hu
    let p3 := of_not_ne (fun hu => k42 p1 hu p2)
    let p4 := fun hu => k223 hu p3
    let p5 := of_not_ne (fun hu => k40 hu p4 a1)
    let p6 := fun hu => k225 p5 hu
    let p7 := fun hu => k174 a0 hu
    let p8 := of_not_ne (fun hu => k43 p6 hu p7)
    let p9 := fun hu => k212 hu p8
    let p10 := fun hu => k220 hu p5
    let p11 := fun hu => k247 hu
    let p12 := of_not_ne (fun hu => k38 p10 p11 hu)
    let p13 := fun hu => k211 hu p12
    k33 p0 p9 p13
  have k250 : c 44 = 1 → c 40 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k226 hu a0
    let p1 := of_not_ne (fun hu => k40 hu p0 a1)
    let p2 := fun hu => k220 hu p1
    let p3 := fun hu => k247 hu
    let p4 := fun hu => k240 hu
    let p5 := fun hu => k212 hu a0
    let p6 := of_not_ne (fun hu => k33 p4 p5 hu)
    let p7 := fun hu => k211 p6 hu
    k38 p2 p3 p7
  have k251 : c 44 = 0 → c 46 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k239 hu
    let p1 := fun hu => k242 hu
    let p2 := fun hu => k229 hu a2
    let p3 := of_not_ne (fun hu => k41 p1 hu p2)
    let p4 := fun hu => k71 hu p3
    let p5 := fun hu => k123 hu p3
    let p6 := fun hu => k235 hu
    let p7 := fun hu => k225 hu a0
    let p8 := fun hu => k228 hu a2
    let p9 := of_not_ne (fun hu => k40 p7 hu p8)
    let p10 := fun hu => k156 hu p9
    let p11 := of_not_ne (fun hu => k18 p6 p10 hu)
    let p12 := fun hu => k116 hu p11
    let p13 := of_not_ne (fun hu => k11 hu p5 p12)
    let p14 := fun hu => k120 p13 hu
    let p15 := fun hu => k237 hu
    let p16 := of_not_ne (fun hu => k23 p14 p15 hu)
    let p17 := fun hu => k66 hu p16
    let p18 := of_not_ne (fun hu => k4 hu p4 p17)
    let p19 := fun hu => k69 p18 hu
    let p20 := fun hu => k246 hu
    let p21 := of_not_ne (fun hu => k30 p19 p20 hu)
    let p22 := fun hu => k203 p21 hu
    let p23 := of_not_ne (fun hu => k32 p0 hu p22)
    let p24 := fun hu => k210 p23 hu
    let p25 := fun hu => k217 hu a1
    let p26 := of_not_ne (fun hu => k36 hu p24 p25)
    let p27 := fun hu => k205 hu p26
    let p28 := fun hu => k232 hu
    let p29 := fun hu => k128 hu a2
    let p30 := of_not_ne (fun hu => k12 p28 hu p29)
    let p31 := fun hu => k111 hu p30
    let p32 := fun hu => k236 hu
    let p33 := fun hu => k173 hu a0
    let p34 := fun hu => k249 hu p8
    let p35 := of_not_ne (fun hu => k22 p33 hu p34)
    let p36 := fun hu => k167 hu p35
    let p37 := of_not_ne (fun hu => k21 p32 p36 hu)
    let p38 := fun hu => k114 hu p37
    let p39 := of_not_ne (fun hu => k10 hu p31 p38)
    let p40 := fun hu => k101 hu p39
    let p41 := fun hu => k106 hu p35
    let p42 := of_not_ne (fun hu => k9 p40 p41 hu)
    let p43 := fun hu => k108 p42 hu
    let p44 := of_not_ne (fun hu => k31 p27 hu p43)
    let p45 := fun hu => k241 hu
    let p46 := fun hu => k125 p30 hu
    let p47 := fun hu => k166 hu a1
    let p48 := of_not_ne (fun hu => k20 hu p46 p47)
    let p49 := fun hu => k162 p48 hu
    let p50 := fun hu => k231 hu
    let p51 := fun hu => k53 hu p48
    let p52 := fun hu => k244 hu
    let p53 := fun hu => k110 p42 hu
    let p54 := of_not_ne (fun hu => k44 p52 hu p53)
    let p55 := fun hu => k56 hu p54
    let p56 := of_not_ne (fun hu => k2 p51 p55 hu)
    let p57 := fun hu => k49 p56 hu
    let p58 := of_not_ne (fun hu => k8 p50 hu p57)
    let p59 := fun hu => k99 p58 hu
    let p60 := of_not_ne (fun hu => k37 p49 p59 hu)
    let p61 := fun hu => k219 p60 hu
    let p62 := of_not_ne (fun hu => k39 p45 hu p61)
    k208 p44 p62
  have k252 : c 7 = 0 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k101 a0 hu
    let p1 := fun hu => k232 hu
    let p2 := fun hu => k128 hu a1
    let p3 := of_not_ne (fun hu => k12 p1 hu p2)
    let p4 := fun hu => k111 hu p3
    let p5 := of_not_ne (fun hu => k10 p0 p4 hu)
    let p6 := fun hu => k236 hu
    let p7 := fun hu => k105 a0 hu
    let p8 := fun hu => k228 hu a1
    let p9 := fun hu => k249 hu p8
    let p10 := of_not_ne (fun hu => k22 p7 hu p9)
    let p11 := fun hu => k167 hu p10
    let p12 := of_not_ne (fun hu => k21 p6 p11 hu)
    k114 p5 p12
  have k253 : c 46 = 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k239 hu
    let p1 := fun hu => k241 hu
    let p2 := fun hu => k232 hu
    let p3 := fun hu => k128 hu a1
    let p4 := of_not_ne (fun hu => k12 p2 hu p3)
    let p5 := fun hu => k125 p4 hu
    let p6 := fun hu => k166 hu a0
    let p7 := of_not_ne (fun hu => k20 hu p5 p6)
    let p8 := fun hu => k162 p7 hu
    let p9 := fun hu => k231 hu
    let p10 := fun hu => k53 hu p7
    let p11 := fun hu => k244 hu
    let p12 := fun hu => k252 hu a1
    let p13 := fun hu => k234 hu
    let p14 := fun hu => k251 hu a0 a1
    let p15 := fun hu => k228 hu a1
    let p16 := fun hu => k250 hu p15
    let p17 := of_not_ne (fun hu => k43 p14 p16 hu)
    let p18 := fun hu => k135 hu p17
    let p19 := of_not_ne (fun hu => k15 p13 hu p18)
    let p20 := fun hu => k104 hu p19
    let p21 := of_not_ne (fun hu => k9 p12 p20 hu)
    let p22 := fun hu => k110 p21 hu
    let p23 := of_not_ne (fun hu => k44 p11 hu p22)
    let p24 := fun hu => k56 hu p23
    let p25 := of_not_ne (fun hu => k2 p10 p24 hu)
    let p26 := fun hu => k49 p25 hu
    let p27 := of_not_ne (fun hu => k8 p9 hu p26)
    let p28 := fun hu => k99 p27 hu
    let p29 := of_not_ne (fun hu => k37 p8 p28 hu)
    let p30 := fun hu => k219 p29 hu
    let p31 := of_not_ne (fun hu => k39 p1 hu p30)
    let p32 := fun hu => k208 hu p31
    let p33 := fun hu => k108 p21 hu
    let p34 := of_not_ne (fun hu => k31 hu p32 p33)
    let p35 := fun hu => k205 p34 hu
    let p36 := fun hu => k217 hu a0
    let p37 := of_not_ne (fun hu => k36 p35 hu p36)
    let p38 := fun hu => k210 hu p37
    let p39 := fun hu => k201 hu p34
    let p40 := fun hu => k246 hu
    let p41 := of_not_ne (fun hu => k30 p39 p40 hu)
    let p42 := fun hu => k203 p41 hu
    k32 p0 p38 p42
  have k254 : c 7 = 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k245 hu
    let p1 := fun hu => k253 hu a1
    let p2 := of_not_ne (fun hu => k45 p0 hu p1)
    let p3 := fun hu => k216 hu p2
    let p4 := fun hu => k232 hu
    let p5 := fun hu => k128 hu a1
    let p6 := of_not_ne (fun hu => k12 p4 hu p5)
    let p7 := fun hu => k125 p6 hu
    let p8 := fun hu => k111 hu p6
    let p9 := fun hu => k103 a0 hu
    let p10 := of_not_ne (fun hu => k10 hu p8 p9)
    let p11 := fun hu => k50 hu p10
    let p12 := fun hu => k244 hu
    let p13 := fun hu => k110 a0 hu
    let p14 := of_not_ne (fun hu => k44 p12 hu p13)
    let p15 := fun hu => k56 hu p14
    let p16 := of_not_ne (fun hu => k2 p11 p15 hu)
    let p17 := fun hu => k55 p16 hu
    let p18 := of_not_ne (fun hu => k20 hu p7 p17)
    let p19 := fun hu => k162 p18 hu
    let p20 := fun hu => k231 hu
    let p21 := fun hu => k49 p16 hu
    let p22 := of_not_ne (fun hu => k8 p20 hu p21)
    let p23 := fun hu => k99 p22 hu
    let p24 := of_not_ne (fun hu => k37 p19 p23 hu)
    let p25 := fun hu => k215 hu p24
    let p26 := of_not_ne (fun hu => k36 hu p3 p25)
    let p27 := fun hu => k205 hu p26
    let p28 := fun hu => k241 hu
    let p29 := fun hu => k219 p24 hu
    let p30 := of_not_ne (fun hu => k39 p28 hu p29)
    let p31 := fun hu => k208 hu p30
    let p32 := fun hu => k108 a0 hu
    k31 p27 p31 p32
  have k255 : c 48 = 2 → False := fun a0 =>
    let p0 := fun hu => k252 hu a0
    let p1 := fun hu => k254 hu a0
    let p2 := of_not_ne (fun hu => k9 p0 hu p1)
    let p3 := fun hu => k106 p2 hu
    let p4 := fun hu => k228 hu a0
    let p5 := fun hu => k249 hu p4
    let p6 := of_not_ne (fun hu => k22 hu p3 p5)
    let p7 := fun hu => k173 p6 hu
    let p8 := fun hu => k250 hu p4
    let p9 := fun hu => k234 hu
    let p10 := fun hu => k104 p2 hu
    let p11 := of_not_ne (fun hu => k15 p9 p10 hu)
    let p12 := fun hu => k135 p11 hu
    k43 p7 p8 p12
  have k256 : c 48 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k248 hu
    let p1 := fun hu => k255 hu
    k47 a0 p0 p1
  have k257 : c 1 = 0 → False := fun a0 =>
    let p0 := fun hu => k64 a0 hu
    k256 p0
  have k258 : c 40 = 0 → False := fun a0 =>
    let p0 := fun hu => k227 a0 hu
    k256 p0
  have k259 : c 8 = 1 → c 30 ≠ 1 → c 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k237 hu
    let p1 := fun hu => k246 hu
    let p2 := fun hu => k102 hu a0
    let p3 := of_not_ne (fun hu => k9 hu p2 a2)
    let p4 := fun hu => k107 p3 hu
    let p5 := of_not_ne (fun hu => k31 p4 a1 hu)
    let p6 := fun hu => k202 hu p5
    let p7 := of_not_ne (fun hu => k30 hu p1 p6)
    let p8 := fun hu => k69 hu p7
    let p9 := fun hu => k238 hu
    let p10 := fun hu => k199 hu p5
    let p11 := of_not_ne (fun hu => k26 p9 hu p10)
    let p12 := fun hu => k67 hu p11
    let p13 := of_not_ne (fun hu => k4 p8 p12 hu)
    let p14 := fun hu => k66 p13 hu
    let p15 := of_not_ne (fun hu => k23 hu p0 p14)
    let p16 := fun hu => k120 hu p15
    let p17 := fun hu => k242 hu
    let p18 := fun hu => k72 p13 hu
    let p19 := of_not_ne (fun hu => k41 p17 hu p18)
    let p20 := fun hu => k123 hu p19
    let p21 := fun hu => k235 hu
    let p22 := fun hu => k258 hu
    let p23 := fun hu => k243 hu
    let p24 := fun hu => k105 p3 hu
    let p25 := fun hu => k236 hu
    let p26 := fun hu => k113 a0 hu
    let p27 := of_not_ne (fun hu => k21 p25 p26 hu)
    let p28 := fun hu => k168 p27 hu
    let p29 := of_not_ne (fun hu => k22 p24 hu p28)
    let p30 := fun hu => k171 p29 hu
    let p31 := of_not_ne (fun hu => k42 p23 p30 hu)
    let p32 := fun hu => k224 hu p31
    let p33 := of_not_ne (fun hu => k40 p22 hu p32)
    let p34 := fun hu => k156 hu p33
    let p35 := of_not_ne (fun hu => k18 p21 p34 hu)
    let p36 := fun hu => k116 hu p35
    k11 p16 p20 p36
  have k260 : c 0 = 1 → c 36 ≠ 2 → c 37 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k245 hu
    let p1 := fun hu => k231 hu
    let p2 := fun hu => k48 a0 hu
    let p3 := of_not_ne (fun hu => k8 p1 p2 hu)
    let p4 := fun hu => k100 p3 hu
    let p5 := of_not_ne (fun hu => k37 hu a2 p4)
    let p6 := fun hu => k214 hu p5
    let p7 := of_not_ne (fun hu => k36 p6 hu a1)
    let p8 := fun hu => k216 p7 hu
    let p9 := fun hu => k162 hu p5
    let p10 := fun hu => k54 a0 hu
    let p11 := of_not_ne (fun hu => k20 p9 p10 hu)
    let p12 := fun hu => k166 p11 hu
    k45 p0 p8 p12
  have k261 : c 36 ≠ 2 → c 8 ≠ 1 → c 37 ≠ 1 → c 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k260 hu a0 a2
    let p1 := of_not_ne (fun hu => k2 hu p0 a3)
    let p2 := fun hu => k53 p1 hu
    let p3 := fun hu => k232 hu
    let p4 := fun hu => k50 p1 hu
    let p5 := of_not_ne (fun hu => k10 p4 a1 hu)
    let p6 := fun hu => k112 p5 hu
    let p7 := of_not_ne (fun hu => k12 p3 hu p6)
    let p8 := fun hu => k125 p7 hu
    let p9 := of_not_ne (fun hu => k20 p2 p8 hu)
    let p10 := fun hu => k164 p9 hu
    let p11 := of_not_ne (fun hu => k37 hu a2 p10)
    let p12 := fun hu => k214 hu p11
    let p13 := fun hu => k245 hu
    let p14 := fun hu => k166 p9 hu
    let p15 := of_not_ne (fun hu => k45 p13 hu p14)
    let p16 := fun hu => k216 hu p15
    k36 p12 p16 a0
  have k262 : c 21 = 0 → c 9 ≠ 1 → c 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k242 hu
    let p1 := fun hu => k65 hu a0
    let p2 := of_not_ne (fun hu => k4 p1 hu a2)
    let p3 := fun hu => k71 p2 hu
    let p4 := fun hu => k120 hu a0
    let p5 := of_not_ne (fun hu => k11 p4 a1 hu)
    let p6 := fun hu => k124 p5 hu
    k41 p0 p3 p6
  have k263 : c 24 = 0 → c 4 ≠ 2 → c 17 ≠ 0 → c 22 ≠ 0 → c 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k193 a0 hu
    let p1 := fun hu => k196 a0 hu
    let p2 := of_not_ne (fun hu => k35 p1 a4 hu)
    let p3 := fun hu => k161 hu p2
    let p4 := of_not_ne (fun hu => k19 a2 hu p3)
    let p5 := fun hu => k158 p4 hu
    let p6 := fun hu => k84 hu a0
    let p7 := of_not_ne (fun hu => k6 p6 hu a1)
    let p8 := fun hu => k82 p7 hu
    let p9 := of_not_ne (fun hu => k24 a3 p8 hu)
    let p10 := fun hu => k178 p9 hu
    k34 p0 p5 p10
  have k264 : c 47 = 2 → c 17 ≠ 0 → c 27 ≠ 0 → c 22 ≠ 0 → c 14 ≠ 2 → c 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k233 hu
    let p1 := fun hu => k89 hu a0
    let p2 := fun hu => k263 hu p1 a1 a3 a5
    let p3 := fun hu => k257 hu
    let p4 := fun hu => k63 hu a0
    let p5 := of_not_ne (fun hu => k3 p3 hu p4)
    let p6 := fun hu => k60 p5 hu
    let p7 := of_not_ne (fun hu => k25 p2 p6 hu)
    let p8 := fun hu => k130 hu p7
    let p9 := of_not_ne (fun hu => k13 hu p0 p8)
    let p10 := fun hu => k73 hu p9
    let p11 := fun hu => k81 hu a0
    let p12 := of_not_ne (fun hu => k5 p10 hu p11)
    let p13 := fun hu => k77 p12 hu
    let p14 := fun hu => k189 p7 hu
    let p15 := of_not_ne (fun hu => k27 hu p13 p14)
    let p16 := fun hu => k139 hu p15
    let p17 := of_not_ne (fun hu => k16 p16 hu a4)
    let p18 := fun hu => k137 p17 hu
    let p19 := fun hu => k150 hu p15
    let p20 := fun hu => k191 p7 hu
    let p21 := of_not_ne (fun hu => k28 a2 hu p20)
    let p22 := fun hu => k153 hu p21
    let p23 := of_not_ne (fun hu => k17 p19 p22 hu)
    let p24 := fun hu => k149 p23 hu
    k24 a3 p18 p24
  have k265 : c 24 = 2 → c 47 ≠ 2 → c 27 ≠ 0 → c 22 ≠ 0 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k257 hu
    let p1 := fun hu => k61 hu a0
    let p2 := of_not_ne (fun hu => k3 p0 hu p1)
    let p3 := fun hu => k62 p2 hu
    let p4 := of_not_ne (fun hu => k46 hu p3 a1)
    let p5 := fun hu => k142 hu p4
    let p6 := of_not_ne (fun hu => k16 p5 hu a4)
    let p7 := fun hu => k140 p6 hu
    let p8 := fun hu => k189 a0 hu
    let p9 := of_not_ne (fun hu => k27 hu p7 p8)
    let p10 := fun hu => k150 hu p9
    let p11 := fun hu => k191 a0 hu
    let p12 := of_not_ne (fun hu => k28 a2 hu p11)
    let p13 := fun hu => k153 hu p12
    let p14 := fun hu => k87 hu p4
    let p15 := fun hu => k86 hu a0
    let p16 := of_not_ne (fun hu => k6 p14 hu p15)
    let p17 := fun hu => k82 p16 hu
    let p18 := of_not_ne (fun hu => k24 a3 p17 hu)
    let p19 := fun hu => k149 hu p18
    k17 p10 p13 p19
  have k266 : c 4 ≠ 2 → c 24 ≠ 2 → c 47 ≠ 2 → c 17 ≠ 0 → c 5 ≠ 0 → c 22 ≠ 0 → c 14 ≠ 2 → c 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k263 hu a0 a3 a5 a7
    let p1 := of_not_ne (fun hu => k25 p0 hu a1)
    let p2 := fun hu => k85 hu p1
    let p3 := of_not_ne (fun hu => k6 hu p2 a0)
    let p4 := fun hu => k87 p3 hu
    let p5 := of_not_ne (fun hu => k46 p4 hu a2)
    let p6 := fun hu => k80 hu p5
    let p7 := fun hu => k143 hu p5
    let p8 := of_not_ne (fun hu => k16 hu p7 a6)
    let p9 := fun hu => k139 p8 hu
    let p10 := fun hu => k188 p1 hu
    let p11 := of_not_ne (fun hu => k27 p9 p10 hu)
    let p12 := fun hu => k78 hu p11
    let p13 := of_not_ne (fun hu => k5 hu p6 p12)
    let p14 := fun hu => k75 p13 hu
    let p15 := fun hu => k257 hu
    let p16 := fun hu => k60 hu p1
    let p17 := of_not_ne (fun hu => k3 p15 p16 hu)
    let p18 := fun hu => k59 p17 hu
    let p19 := of_not_ne (fun hu => k14 p14 hu p18)
    let p20 := fun hu => k94 hu p19
    let p21 := fun hu => k73 p13 hu
    let p22 := fun hu => k233 hu
    let p23 := of_not_ne (fun hu => k13 p21 p22 hu)
    let p24 := fun hu => k92 hu p23
    k7 a4 p20 p24
  have k267 : c 3 = 0 → c 12 ≠ 2 → c 5 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k75 a0 hu
    let p1 := of_not_ne (fun hu => k14 p0 hu a1)
    let p2 := fun hu => k94 hu p1
    let p3 := fun hu => k73 a0 hu
    let p4 := fun hu => k233 hu
    let p5 := of_not_ne (fun hu => k13 p3 p4 hu)
    let p6 := fun hu => k92 hu p5
    k7 a2 p2 p6
  have k268 : c 24 ≠ 2 → c 47 ≠ 2 → c 35 ≠ 1 → c 17 ≠ 0 → c 5 ≠ 0 → c 22 ≠ 0 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k233 hu
    let p1 := fun hu => k257 hu
    let p2 := of_not_ne (fun hu => k266 hu a0 a1 a3 a4 a5 a6 a2)
    let p3 := fun hu => k83 p2 hu
    let p4 := of_not_ne (fun hu => k24 a5 hu p3)
    let p5 := fun hu => k137 hu p4
    let p6 := of_not_ne (fun hu => k16 hu p5 a6)
    let p7 := fun hu => k142 p6 hu
    let p8 := of_not_ne (fun hu => k46 p7 hu a1)
    let p9 := fun hu => k62 hu p8
    let p10 := of_not_ne (fun hu => k3 p1 p9 hu)
    let p11 := fun hu => k59 p10 hu
    let p12 := fun hu => k267 hu p11 a4
    let p13 := fun hu => k80 hu p8
    let p14 := of_not_ne (fun hu => k5 p12 p13 hu)
    let p15 := fun hu => k74 p14 hu
    let p16 := of_not_ne (fun hu => k13 hu p0 p15)
    let p17 := fun hu => k129 p16 hu
    let p18 := fun hu => k139 p6 hu
    let p19 := fun hu => k78 p14 hu
    let p20 := of_not_ne (fun hu => k27 p18 hu p19)
    let p21 := fun hu => k188 hu p20
    k25 p17 p21 a0
  have k269 : c 20 = 0 → c 44 ≠ 2 → c 14 ≠ 2 → c 2 ≠ 2 → c 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k235 hu
    let p1 := fun hu => k173 a0 hu
    let p2 := of_not_ne (fun hu => k43 p1 hu a1)
    let p3 := of_not_ne (fun hu => k250 p2 hu)
    let p4 := fun hu => k157 hu p3
    let p5 := of_not_ne (fun hu => k18 p0 hu p4)
    let p6 := fun hu => k115 hu p5
    let p7 := fun hu => k262 hu p6 a3
    let p8 := fun hu => k237 hu
    let p9 := of_not_ne (fun hu => k23 p7 p8 hu)
    let p10 := fun hu => k121 hu p9
    let p11 := of_not_ne (fun hu => k11 hu p6 p10)
    let p12 := fun hu => k117 p11 hu
    let p13 := fun hu => k247 hu
    let p14 := fun hu => k240 hu
    let p15 := fun hu => k212 hu p2
    let p16 := of_not_ne (fun hu => k33 p14 p15 hu)
    let p17 := fun hu => k211 p16 hu
    let p18 := of_not_ne (fun hu => k38 hu p13 p17)
    let p19 := fun hu => k200 hu p18
    let p20 := fun hu => k170 a0 hu
    let p21 := fun hu => k264 hu p12 p19 p20 a2 a4
    let p22 := fun hu => k265 hu p21 p19 p20 a2
    let p23 := fun hu => k90 hu p11
    k268 p22 p21 a4 p12 p23 p20 a2
  have k270 : c 24 = 1 → c 22 = 0 → c 17 ≠ 0 → c 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k147 hu a1
    let p1 := fun hu => k190 a0 hu
    let p2 := of_not_ne (fun hu => k28 a3 p1 hu)
    let p3 := fun hu => k154 hu p2
    let p4 := of_not_ne (fun hu => k17 p0 hu p3)
    let p5 := fun hu => k176 a1 hu
    let p6 := fun hu => k194 a0 hu
    let p7 := of_not_ne (fun hu => k34 p5 p6 hu)
    let p8 := fun hu => k159 hu p7
    let p9 := of_not_ne (fun hu => k19 a2 hu p8)
    k145 p4 p9
  have k271 : c 24 ≠ 2 → c 47 ≠ 2 → c 17 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 0 → c 14 ≠ 2 → c 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k268 a0 a1 a6 a2 a3 hu a5)
    let p1 := fun hu => k147 hu p0
    let p2 := fun hu => k270 hu p0 a2 a4
    let p3 := of_not_ne (fun hu => k25 hu p2 a0)
    let p4 := fun hu => k196 p3 hu
    let p5 := of_not_ne (fun hu => k35 p4 a6 hu)
    let p6 := fun hu => k161 hu p5
    let p7 := of_not_ne (fun hu => k19 a2 hu p6)
    let p8 := fun hu => k145 hu p7
    let p9 := fun hu => k187 p3 hu
    let p10 := fun hu => k136 hu p0
    let p11 := of_not_ne (fun hu => k16 p10 hu a5)
    let p12 := fun hu => k140 p11 hu
    let p13 := of_not_ne (fun hu => k27 p9 p12 hu)
    let p14 := fun hu => k152 hu p13
    k17 p1 p8 p14
  have k272 : c 47 ≠ 2 → c 35 ≠ 1 → c 17 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 0 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k271 hu a0 a2 a3 a4 a5 a1)
    let p1 := of_not_ne (fun hu => k265 p0 a0 a4 hu a5)
    let p2 := fun hu => k176 p1 hu
    let p3 := fun hu => k195 p0 hu
    let p4 := of_not_ne (fun hu => k34 p2 hu p3)
    let p5 := fun hu => k158 hu p4
    let p6 := fun hu => k147 hu p1
    let p7 := fun hu => k191 p0 hu
    let p8 := of_not_ne (fun hu => k28 a4 hu p7)
    let p9 := fun hu => k153 hu p8
    let p10 := of_not_ne (fun hu => k17 p6 p9 hu)
    let p11 := fun hu => k146 p10 hu
    k19 a2 p5 p11
  have k273 : c 24 = 2 → c 34 ≠ 0 → c 15 ≠ 0 → c 17 ≠ 0 → c 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k191 a0 hu
    let p1 := of_not_ne (fun hu => k28 a4 hu p0)
    let p2 := fun hu => k153 hu p1
    let p3 := of_not_ne (fun hu => k17 a2 p2 hu)
    let p4 := fun hu => k195 a0 hu
    let p5 := of_not_ne (fun hu => k34 a1 hu p4)
    let p6 := fun hu => k158 hu p5
    let p7 := of_not_ne (fun hu => k19 a3 p6 hu)
    k146 p3 p7
  have k274 : c 47 = 2 → c 35 ≠ 1 → c 27 ≠ 0 → c 17 ≠ 0 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k264 a0 a3 a2 hu a4 a1)
    let p1 := fun hu => k147 hu p0
    let p2 := fun hu => k270 hu p0 a3 a2
    let p3 := fun hu => k176 p0 hu
    let p4 := fun hu => k273 hu p3 p1 a3 a2
    let p5 := of_not_ne (fun hu => k25 hu p2 p4)
    let p6 := fun hu => k187 p5 hu
    let p7 := fun hu => k136 hu p0
    let p8 := of_not_ne (fun hu => k16 p7 hu a4)
    let p9 := fun hu => k140 p8 hu
    let p10 := of_not_ne (fun hu => k27 p6 p9 hu)
    let p11 := fun hu => k152 hu p10
    let p12 := of_not_ne (fun hu => k17 p1 hu p11)
    let p13 := fun hu => k196 p5 hu
    let p14 := of_not_ne (fun hu => k35 p13 a1 hu)
    let p15 := fun hu => k161 hu p14
    let p16 := of_not_ne (fun hu => k19 a3 hu p15)
    k145 p12 p16
  have k275 : c 35 ≠ 1 → c 14 ≠ 2 → c 17 ≠ 0 → c 5 ≠ 0 → c 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k272 hu a0 a2 a3 a4 a1)
    k274 p0 a0 a4 a2 a1
  have k276 : c 39 = 1 → c 0 ≠ 2 → c 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k245 hu
    let p1 := fun hu => k208 hu a0
    let p2 := fun hu => k259 hu p1 a2
    let p3 := fun hu => k218 hu a0
    let p4 := of_not_ne (fun hu => k261 hu p2 p3 a1)
    let p5 := fun hu => k217 p4 hu
    let p6 := of_not_ne (fun hu => k45 p0 hu p5)
    let p7 := fun hu => k213 hu p6
    let p8 := fun hu => k234 hu
    let p9 := fun hu => k207 hu p4
    let p10 := of_not_ne (fun hu => k31 hu p1 p9)
    let p11 := fun hu => k107 hu p10
    let p12 := of_not_ne (fun hu => k9 p11 hu a2)
    let p13 := fun hu => k104 p12 hu
    let p14 := of_not_ne (fun hu => k15 p8 p13 hu)
    let p15 := fun hu => k133 p14 hu
    let p16 := fun hu => k235 hu
    let p17 := fun hu => k135 p14 hu
    let p18 := fun hu => k201 hu p10
    let p19 := fun hu => k246 hu
    let p20 := of_not_ne (fun hu => k30 p18 p19 hu)
    let p21 := fun hu => k70 hu p20
    let p22 := fun hu => k269 hu p17 p15 p21 p7
    let p23 := fun hu => k106 p12 hu
    let p24 := of_not_ne (fun hu => k22 p22 p23 hu)
    let p25 := of_not_ne (fun hu => k249 p24 hu)
    let p26 := fun hu => k157 hu p25
    let p27 := of_not_ne (fun hu => k18 p16 hu p26)
    let p28 := fun hu => k115 hu p27
    let p29 := fun hu => k262 hu p28 p21
    let p30 := fun hu => k237 hu
    let p31 := of_not_ne (fun hu => k23 p29 p30 hu)
    let p32 := fun hu => k121 hu p31
    let p33 := of_not_ne (fun hu => k11 hu p28 p32)
    let p34 := fun hu => k117 p33 hu
    let p35 := fun hu => k90 hu p33
    let p36 := fun hu => k247 hu
    let p37 := fun hu => k221 hu p25
    let p38 := of_not_ne (fun hu => k38 hu p36 p37)
    let p39 := fun hu => k200 hu p38
    k275 p7 p15 p34 p35 p39
  have k277 : c 2 = 2 → c 30 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k246 hu
    let p1 := fun hu => k70 a0 hu
    let p2 := of_not_ne (fun hu => k30 hu p0 p1)
    let p3 := fun hu => k201 p2 hu
    let p4 := fun hu => k238 hu
    let p5 := fun hu => k68 a0 hu
    let p6 := of_not_ne (fun hu => k26 p4 hu p5)
    let p7 := fun hu => k198 p6 hu
    k31 p3 p7 a1
  have k278 : c 3 = 0 → c 47 ≠ 2 → c 5 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k257 hu
    let p1 := fun hu => k79 a0 hu
    let p2 := of_not_ne (fun hu => k46 p1 hu a1)
    let p3 := fun hu => k62 hu p2
    let p4 := of_not_ne (fun hu => k267 a0 hu a2)
    let p5 := fun hu => k59 hu p4
    k3 p0 p3 p5
  have k279 : c 24 = 0 → c 3 ≠ 0 → c 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k187 a0 hu
    let p1 := of_not_ne (fun hu => k27 p0 hu a2)
    let p2 := fun hu => k77 hu p1
    let p3 := fun hu => k129 hu a0
    let p4 := fun hu => k233 hu
    let p5 := of_not_ne (fun hu => k13 p3 p4 hu)
    let p6 := fun hu => k74 hu p5
    k5 a1 p2 p6
  have k280 : c 24 = 1 → c 14 = 2 → c 27 ≠ 0 → c 17 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k188 a0 hu
    let p1 := fun hu => k141 a1 hu
    let p2 := of_not_ne (fun hu => k27 hu p0 p1)
    let p3 := fun hu => k150 hu p2
    let p4 := fun hu => k270 a0 hu a3 a2
    let p5 := fun hu => k138 a1 hu
    let p6 := of_not_ne (fun hu => k24 p4 hu p5)
    let p7 := fun hu => k148 hu p6
    let p8 := fun hu => k190 a0 hu
    let p9 := of_not_ne (fun hu => k28 a2 p8 hu)
    let p10 := fun hu => k154 hu p9
    k17 p3 p7 p10
  have k281 : c 5 ≠ 0 → c 35 ≠ 1 → c 17 ≠ 0 → c 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k275 a1 hu a2 a0 a3)
    let p1 := fun hu => k144 p0 hu
    let p2 := fun hu => k278 hu p1 a0
    let p3 := fun hu => k141 p0 hu
    let p4 := fun hu => k279 hu p2 p3
    let p5 := fun hu => k280 hu p0 a3 a2
    let p6 := of_not_ne (fun hu => k25 p4 p5 hu)
    let p7 := fun hu => k257 hu
    let p8 := fun hu => k61 hu p6
    let p9 := of_not_ne (fun hu => k3 p7 hu p8)
    let p10 := fun hu => k62 p9 hu
    let p11 := of_not_ne (fun hu => k46 hu p10 p1)
    let p12 := fun hu => k87 hu p11
    let p13 := fun hu => k86 hu p6
    let p14 := of_not_ne (fun hu => k6 p12 hu p13)
    let p15 := fun hu => k82 p14 hu
    let p16 := fun hu => k138 p0 hu
    let p17 := of_not_ne (fun hu => k24 hu p15 p16)
    let p18 := fun hu => k176 p17 hu
    let p19 := fun hu => k147 hu p17
    k273 p6 p18 p19 a2 a3
  have k282 : c 35 ≠ 1 → c 27 ≠ 0 → c 17 ≠ 0 → c 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k281 hu a0 a2 a1)
    let p1 := fun hu => k90 p0 hu
    let p2 := fun hu => k96 p0 hu
    let p3 := of_not_ne (fun hu => k35 p2 a0 hu)
    let p4 := fun hu => k161 hu p3
    let p5 := of_not_ne (fun hu => k19 a2 hu p4)
    let p6 := fun hu => k118 hu p5
    let p7 := of_not_ne (fun hu => k11 p1 p6 hu)
    let p8 := fun hu => k262 hu p6 a3
    let p9 := fun hu => k237 hu
    let p10 := of_not_ne (fun hu => k23 p8 p9 hu)
    k121 p7 p10
  have k283 : c 5 = 0 → c 34 ≠ 2 → c 15 ≠ 2 → c 9 ≠ 2 → c 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k91 a0 hu
    let p1 := fun hu => k233 hu
    let p2 := of_not_ne (fun hu => k13 p0 p1 hu)
    let p3 := fun hu => k130 p2 hu
    let p4 := of_not_ne (fun hu => k25 hu a4 p3)
    let p5 := fun hu => k187 p4 hu
    let p6 := fun hu => k193 p4 hu
    let p7 := of_not_ne (fun hu => k34 p6 hu a1)
    let p8 := fun hu => k177 hu p7
    let p9 := fun hu => k84 hu p4
    let p10 := fun hu => k93 a0 hu
    let p11 := fun hu => k192 p4 hu
    let p12 := fun hu => k90 a0 hu
    let p13 := of_not_ne (fun hu => k11 p12 hu a3)
    let p14 := fun hu => k122 p13 hu
    let p15 := of_not_ne (fun hu => k29 p11 p14 hu)
    let p16 := fun hu => k132 hu p15
    let p17 := of_not_ne (fun hu => k14 p10 hu p16)
    let p18 := fun hu => k76 hu p17
    let p19 := fun hu => k74 hu p2
    let p20 := of_not_ne (fun hu => k5 hu p18 p19)
    let p21 := fun hu => k79 p20 hu
    let p22 := fun hu => k257 hu
    let p23 := fun hu => k58 hu p17
    let p24 := of_not_ne (fun hu => k3 p22 p23 hu)
    let p25 := fun hu => k63 p24 hu
    let p26 := of_not_ne (fun hu => k46 p21 hu p25)
    let p27 := fun hu => k88 hu p26
    let p28 := of_not_ne (fun hu => k6 p9 p27 hu)
    let p29 := fun hu => k83 p28 hu
    let p30 := of_not_ne (fun hu => k24 hu p8 p29)
    let p31 := fun hu => k147 hu p30
    let p32 := of_not_ne (fun hu => k17 p31 hu a2)
    let p33 := fun hu => k151 p32 hu
    let p34 := fun hu => k136 hu p30
    let p35 := fun hu => k143 hu p26
    let p36 := of_not_ne (fun hu => k16 p34 p35 hu)
    let p37 := fun hu => k141 p36 hu
    k27 p5 p33 p37
  have k284 : c 27 ≠ 0 → c 17 ≠ 0 → c 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k257 hu
    let p1 := fun hu => k233 hu
    let p2 := of_not_ne (fun hu => k282 hu a0 a1 a2)
    let p3 := fun hu => k160 hu p2
    let p4 := of_not_ne (fun hu => k19 a1 p3 hu)
    let p5 := fun hu => k159 p4 hu
    let p6 := fun hu => k146 hu p4
    let p7 := fun hu => k119 hu p4
    let p8 := fun hu => k197 hu p2
    let p9 := fun hu => k283 hu p5 p6 p7 p8
    let p10 := fun hu => k97 hu p2
    let p11 := of_not_ne (fun hu => k7 p9 p10 hu)
    let p12 := fun hu => k92 p11 hu
    let p13 := of_not_ne (fun hu => k13 hu p1 p12)
    let p14 := fun hu => k129 p13 hu
    let p15 := of_not_ne (fun hu => k25 p14 p8 hu)
    let p16 := fun hu => k61 hu p15
    let p17 := of_not_ne (fun hu => k3 p0 hu p16)
    let p18 := fun hu => k62 p17 hu
    let p19 := fun hu => k95 p11 hu
    let p20 := fun hu => k267 hu p19 p9
    let p21 := fun hu => k191 p15 hu
    let p22 := of_not_ne (fun hu => k28 a0 hu p21)
    let p23 := fun hu => k153 hu p22
    let p24 := of_not_ne (fun hu => k17 hu p23 p6)
    let p25 := fun hu => k150 p24 hu
    let p26 := fun hu => k189 p15 hu
    let p27 := of_not_ne (fun hu => k27 p25 hu p26)
    let p28 := fun hu => k77 hu p27
    let p29 := of_not_ne (fun hu => k5 p20 p28 hu)
    let p30 := fun hu => k81 p29 hu
    let p31 := of_not_ne (fun hu => k46 hu p18 p30)
    let p32 := fun hu => k87 hu p31
    let p33 := fun hu => k86 hu p15
    let p34 := of_not_ne (fun hu => k6 p32 hu p33)
    let p35 := fun hu => k147 p24 hu
    let p36 := of_not_ne (fun hu => k265 p15 p30 a0 p35 hu)
    let p37 := fun hu => k138 p36 hu
    let p38 := of_not_ne (fun hu => k24 p35 hu p37)
    k82 p34 p38
  have k285 : c 20 = 1 → c 0 ≠ 2 → c 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k106 hu a0
    let p1 := of_not_ne (fun hu => k9 hu p0 a2)
    let p2 := fun hu => k101 p1 hu
    let p3 := fun hu => k236 hu
    let p4 := fun hu => k167 hu a0
    let p5 := of_not_ne (fun hu => k21 p3 p4 hu)
    let p6 := fun hu => k114 hu p5
    let p7 := of_not_ne (fun hu => k10 p2 hu p6)
    let p8 := fun hu => k51 hu p7
    let p9 := of_not_ne (fun hu => k2 hu p8 a1)
    let p10 := fun hu => k53 p9 hu
    let p11 := fun hu => k232 hu
    let p12 := fun hu => k111 p7 hu
    let p13 := of_not_ne (fun hu => k12 p11 p12 hu)
    let p14 := fun hu => k126 p13 hu
    let p15 := of_not_ne (fun hu => k20 p10 hu p14)
    let p16 := fun hu => k163 p15 hu
    let p17 := fun hu => k241 hu
    let p18 := fun hu => k276 hu a1 a2
    let p19 := of_not_ne (fun hu => k39 p17 p18 hu)
    let p20 := fun hu => k219 hu p19
    let p21 := of_not_ne (fun hu => k37 hu p16 p20)
    let p22 := fun hu => k214 hu p21
    let p23 := fun hu => k107 p1 hu
    let p24 := fun hu => k209 hu p19
    let p25 := of_not_ne (fun hu => k31 p23 hu p24)
    let p26 := fun hu => k206 p25 hu
    let p27 := fun hu => k245 hu
    let p28 := fun hu => k165 p15 hu
    let p29 := of_not_ne (fun hu => k45 p27 p28 hu)
    let p30 := fun hu => k217 hu p29
    k36 p22 p26 p30
  have k286 : c 40 ≠ 2 → c 20 ≠ 1 → c 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k234 hu
    let p1 := fun hu => k249 hu a0
    let p2 := of_not_ne (fun hu => k22 hu a1 p1)
    let p3 := fun hu => k105 hu p2
    let p4 := of_not_ne (fun hu => k9 p3 hu a2)
    let p5 := fun hu => k104 p4 hu
    let p6 := fun hu => k173 p2 hu
    let p7 := fun hu => k250 hu a0
    let p8 := of_not_ne (fun hu => k43 p6 p7 hu)
    let p9 := fun hu => k135 hu p8
    k15 p0 p5 p9
  have k287 : c 0 ≠ 2 → c 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k247 hu
    let p1 := fun hu => k285 hu a0 a1
    let p2 := of_not_ne (fun hu => k286 hu p1 a1)
    let p3 := fun hu => k221 hu p2
    let p4 := of_not_ne (fun hu => k38 hu p0 p3)
    let p5 := fun hu => k200 hu p4
    let p6 := fun hu => k241 hu
    let p7 := fun hu => k276 hu a0 a1
    let p8 := of_not_ne (fun hu => k39 p6 p7 hu)
    let p9 := fun hu => k209 hu p8
    let p10 := fun hu => k277 hu p9
    let p11 := of_not_ne (fun hu => k284 p5 hu p10)
    let p12 := fun hu => k117 hu p11
    let p13 := fun hu => k235 hu
    let p14 := fun hu => k157 hu p2
    let p15 := of_not_ne (fun hu => k18 p13 hu p14)
    let p16 := fun hu => k115 hu p15
    let p17 := fun hu => k262 hu p16 p10
    let p18 := fun hu => k237 hu
    let p19 := of_not_ne (fun hu => k23 p17 p18 hu)
    let p20 := fun hu => k121 hu p19
    k11 p12 p16 p20
  have k288 : c 7 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k245 hu
    let p1 := fun hu => k231 hu
    let p2 := of_not_ne (fun hu => k287 hu a0)
    let p3 := fun hu => k49 p2 hu
    let p4 := of_not_ne (fun hu => k8 p1 hu p3)
    let p5 := fun hu => k99 p4 hu
    let p6 := fun hu => k241 hu
    let p7 := fun hu => k244 hu
    let p8 := fun hu => k57 p2 hu
    let p9 := of_not_ne (fun hu => k44 p7 hu p8)
    let p10 := fun hu => k109 hu p9
    let p11 := of_not_ne (fun hu => k9 hu p10 a0)
    let p12 := fun hu => k101 p11 hu
    let p13 := fun hu => k52 p2 hu
    let p14 := of_not_ne (fun hu => k10 p12 hu p13)
    let p15 := of_not_ne (fun hu => k259 p14 hu a0)
    let p16 := fun hu => k208 p15 hu
    let p17 := of_not_ne (fun hu => k39 p6 p16 hu)
    let p18 := fun hu => k219 hu p17
    let p19 := of_not_ne (fun hu => k37 hu p5 p18)
    let p20 := fun hu => k162 hu p19
    let p21 := fun hu => k55 p2 hu
    let p22 := of_not_ne (fun hu => k20 p20 hu p21)
    let p23 := fun hu => k165 p22 hu
    let p24 := fun hu => k214 hu p19
    let p25 := fun hu => k206 p15 hu
    let p26 := of_not_ne (fun hu => k36 p24 p25 hu)
    let p27 := fun hu => k217 p26 hu
    k45 p0 p23 p27
  have k289 : c 8 = 2 → False := fun a0 =>
    let p0 := fun hu => k52 hu a0
    let p1 := fun hu => k103 hu a0
    k287 p0 p1
  have k290 : c 30 = 2 → False := fun a0 =>
    let p0 := fun hu => k108 hu a0
    k288 p0
  have k291 : c 45 = 2 → False := fun a0 =>
    let p0 := fun hu => k57 hu a0
    let p1 := fun hu => k110 hu a0
    k287 p0 p1
  have k292 : c 45 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k244 hu
    let p1 := fun hu => k291 hu
    k44 p0 a0 p1
  have k293 : c 0 = 1 → False := fun a0 =>
    let p0 := fun hu => k56 a0 hu
    k292 p0
  have k294 : c 36 = 1 → False := fun a0 =>
    let p0 := fun hu => k206 hu a0
    let p1 := fun hu => k290 hu
    let p2 := of_not_ne (fun hu => k31 hu p0 p1)
    let p3 := fun hu => k201 hu p2
    let p4 := fun hu => k246 hu
    let p5 := fun hu => k239 hu
    let p6 := fun hu => k210 hu a0
    let p7 := of_not_ne (fun hu => k32 p5 p6 hu)
    let p8 := fun hu => k203 hu p7
    k30 p3 p4 p8
  have k295 : c 37 = 0 → c 18 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k245 hu
    let p1 := fun hu => k162 hu a0
    let p2 := of_not_ne (fun hu => k20 p1 hu a1)
    let p3 := fun hu => k165 p2 hu
    let p4 := fun hu => k214 hu a0
    let p5 := fun hu => k294 hu
    let p6 := of_not_ne (fun hu => k36 p4 p5 hu)
    let p7 := fun hu => k217 p6 hu
    k45 p0 p3 p7
  have k296 : c 37 = 2 → False := fun a0 =>
    let p0 := fun hu => k294 hu
    let p1 := fun hu => k215 hu a0
    let p2 := of_not_ne (fun hu => k36 hu p0 p1)
    let p3 := fun hu => k205 hu p2
    let p4 := fun hu => k241 hu
    let p5 := fun hu => k219 a0 hu
    let p6 := of_not_ne (fun hu => k39 p4 hu p5)
    let p7 := fun hu => k208 hu p6
    let p8 := fun hu => k290 hu
    k31 p3 p7 p8
  have k297 : c 0 = 2 → False := fun a0 =>
    let p0 := fun hu => k231 hu
    let p1 := fun hu => k49 a0 hu
    let p2 := of_not_ne (fun hu => k8 p0 hu p1)
    let p3 := fun hu => k55 a0 hu
    let p4 := fun hu => k295 hu p3
    let p5 := fun hu => k296 hu
    let p6 := of_not_ne (fun hu => k37 p4 hu p5)
    k99 p2 p6
  have k298 : c 0 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k293 hu
    let p1 := fun hu => k297 hu
    k2 a0 p0 p1
  have k299 : c 8 = 0 → False := fun a0 =>
    let p0 := fun hu => k50 hu a0
    k298 p0
  have k300 : c 18 = 0 → False := fun a0 =>
    let p0 := fun hu => k53 hu a0
    k298 p0
  have k301 : c 8 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k299 hu
    let p1 := fun hu => k289 hu
    k10 p0 a0 p1
  have k302 : c 10 = 1 → False := fun a0 =>
    let p0 := fun hu => k111 hu a0
    k301 p0
  have k303 : c 10 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k232 hu
    let p1 := fun hu => k302 hu
    k12 p0 p1 a0
  have k304 : c 18 = 2 → False := fun a0 =>
    let p0 := fun hu => k126 hu a0
    k303 p0
  have k305 : c 37 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k295 a0 hu)
    k304 p0
  have k306 : c 18 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k300 hu
    let p1 := fun hu => k304 hu
    k20 p0 a0 p1
  have k307 : c 37 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k305 hu
    let p1 := fun hu => k296 hu
    k37 p0 a0 p1
  have k308 : False := 
    let p0 := of_not_ne (fun hu => k306 hu)
    let p1 := of_not_ne (fun hu => k307 hu)
    k163 p0 p1
  exact k308
