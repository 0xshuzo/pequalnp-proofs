import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27596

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

end PEqualNP.Outside.L_lib_27596

open PEqualNP.Outside.L_lib_27596 in
theorem PEqualNP.Outside.L_lib_27596 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 24), (0, 34), (0, 46), (1, 24), (1, 44), (1, 45), (1, 46), (2, 15), (2, 21), (2, 35), (3, 7), (3, 12), (3, 26), (3, 34), (3, 36), (4, 26), (4, 28), (4, 34), (4, 46), (5, 6), (5, 10), (5, 12), (5, 41), (6, 20), (6, 25), (6, 47), (7, 13), (7, 17), (7, 33), (8, 14), (8, 28), (8, 31), (8, 39), (9, 12), (9, 27), (9, 39), (9, 44), (10, 24), (10, 47), (11, 13), (11, 15), (11, 24), (12, 25), (12, 48), (13, 19), (13, 20), (14, 24), (14, 34), (14, 48), (15, 25), (15, 35), (15, 37), (15, 45), (16, 24), (16, 36), (16, 47), (17, 19), (17, 26), (17, 38), (18, 23), (18, 35), (18, 46), (19, 24), (20, 23), (20, 33), (20, 40), (21, 29), (21, 40), (22, 28), (22, 39), (22, 44), (22, 46), (23, 27), (23, 34), (23, 46), (24, 30), (24, 31), (24, 32), (24, 37), (24, 38), (24, 41), (25, 27), (26, 42), (27, 32), (27, 37), (28, 42), (29, 35), (29, 42), (29, 43), (29, 45), (30, 34), (30, 36), (31, 42), (32, 44), (33, 36), (33, 47), (35, 36), (35, 43), (35, 45), (38, 42), (39, 48), (40, 43), (41, 48)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 15) (col0 35) (col0 n)
  have h : ∀ e ∈ [(0, 24), (0, 34), (0, 46), (1, 24), (1, 44), (1, 45), (1, 46), (2, 15), (2, 21), (2, 35), (3, 7), (3, 12), (3, 26), (3, 34), (3, 36), (4, 26), (4, 28), (4, 34), (4, 46), (5, 6), (5, 10), (5, 12), (5, 41), (6, 20), (6, 25), (6, 47), (7, 13), (7, 17), (7, 33), (8, 14), (8, 28), (8, 31), (8, 39), (9, 12), (9, 27), (9, 39), (9, 44), (10, 24), (10, 47), (11, 13), (11, 15), (11, 24), (12, 25), (12, 48), (13, 19), (13, 20), (14, 24), (14, 34), (14, 48), (15, 25), (15, 35), (15, 37), (15, 45), (16, 24), (16, 36), (16, 47), (17, 19), (17, 26), (17, 38), (18, 23), (18, 35), (18, 46), (19, 24), (20, 23), (20, 33), (20, 40), (21, 29), (21, 40), (22, 28), (22, 39), (22, 44), (22, 46), (23, 27), (23, 34), (23, 46), (24, 30), (24, 31), (24, 32), (24, 37), (24, 38), (24, 41), (25, 27), (26, 42), (27, 32), (27, 37), (28, 42), (29, 35), (29, 42), (29, 43), (29, 45), (30, 34), (30, 36), (31, 42), (32, 44), (33, 36), (33, 47), (35, 36), (35, 43), (35, 45), (38, 42), (39, 48), (40, 43), (41, 48)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 15) (col0 35) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 15 = 0 := perm_left (col0 15) (col0 35)
  have cv0 : c 35 = 1 := perm_right (col0 15) (col0 35) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have k0 : c 15 ≠ 0 → False := fun h => h cu0
  have k1 : c 35 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k10 : c 7 = 0 → c 7 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k11 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k12 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k13 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k14 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k15 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k16 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k17 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k18 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k19 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k20 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k21 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k22 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k23 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k24 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k25 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k26 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k27 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k28 : c 24 = 0 → c 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k29 : c 24 = 1 → c 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k30 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k31 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k32 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k33 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k34 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k35 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k36 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k37 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k38 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k39 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k40 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k41 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k42 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k43 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k44 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k45 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k46 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k47 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k48 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k49 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k50 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k51 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k52 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k53 : c 0 = 0 → c 24 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k54 : c 0 = 1 → c 24 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k55 : c 0 = 2 → c 24 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k56 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k57 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k58 : c 0 = 0 → c 46 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k59 : c 0 = 1 → c 46 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k60 : c 0 = 2 → c 46 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k61 : c 1 = 0 → c 24 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k62 : c 1 = 1 → c 24 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k63 : c 1 = 0 → c 44 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k64 : c 1 = 1 → c 44 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k65 : c 1 = 2 → c 45 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k66 : c 1 = 0 → c 46 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k67 : c 1 = 1 → c 46 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k68 : c 1 = 2 → c 46 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k69 : c 2 = 0 → c 15 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k70 : c 2 = 2 → c 21 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k71 : c 2 = 1 → c 35 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k72 : c 3 = 0 → c 7 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k73 : c 3 = 1 → c 7 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k74 : c 3 = 2 → c 7 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k75 : c 3 = 0 → c 12 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k76 : c 3 = 1 → c 12 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k77 : c 3 = 0 → c 26 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k78 : c 3 = 1 → c 26 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k79 : c 3 = 2 → c 26 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k80 : c 3 = 0 → c 34 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k81 : c 3 = 1 → c 34 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k82 : c 3 = 2 → c 34 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k83 : c 3 = 0 → c 36 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k84 : c 3 = 2 → c 36 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k85 : c 4 = 0 → c 26 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k86 : c 4 = 1 → c 26 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k87 : c 4 = 2 → c 26 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k88 : c 4 = 0 → c 28 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k89 : c 4 = 1 → c 28 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k90 : c 4 = 2 → c 28 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k91 : c 4 = 1 → c 34 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k92 : c 4 = 2 → c 34 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k93 : c 4 = 0 → c 46 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k94 : c 4 = 1 → c 46 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k95 : c 4 = 2 → c 46 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k96 : c 5 = 0 → c 6 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k97 : c 5 = 1 → c 6 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k98 : c 5 = 2 → c 6 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k99 : c 5 = 0 → c 10 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k100 : c 5 = 1 → c 10 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k101 : c 5 = 2 → c 10 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k102 : c 5 = 0 → c 12 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k103 : c 5 = 1 → c 12 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k104 : c 5 = 2 → c 12 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k105 : c 5 = 0 → c 41 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k106 : c 5 = 1 → c 41 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k107 : c 5 = 2 → c 41 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k108 : c 6 = 1 → c 20 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k109 : c 6 = 2 → c 20 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k110 : c 6 = 1 → c 25 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k111 : c 6 = 2 → c 25 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k112 : c 6 = 0 → c 47 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k113 : c 6 = 1 → c 47 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k114 : c 6 = 2 → c 47 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k115 : c 7 = 0 → c 13 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k116 : c 7 = 1 → c 13 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k117 : c 7 = 2 → c 13 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k118 : c 7 = 0 → c 17 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k119 : c 7 = 1 → c 17 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k120 : c 7 = 2 → c 17 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k121 : c 7 = 0 → c 33 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k122 : c 7 = 1 → c 33 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k123 : c 7 = 2 → c 33 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k124 : c 8 = 0 → c 14 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k125 : c 8 = 1 → c 14 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k126 : c 8 = 2 → c 14 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k127 : c 8 = 0 → c 28 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k128 : c 8 = 1 → c 28 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k129 : c 8 = 2 → c 28 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k130 : c 8 = 0 → c 31 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k131 : c 8 = 2 → c 31 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k132 : c 8 = 0 → c 39 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k133 : c 8 = 1 → c 39 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k134 : c 8 = 2 → c 39 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k135 : c 9 = 0 → c 12 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k136 : c 9 = 1 → c 12 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k137 : c 9 = 2 → c 12 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k138 : c 9 = 0 → c 27 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k139 : c 9 = 1 → c 27 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k140 : c 9 = 2 → c 27 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k141 : c 9 = 0 → c 39 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k142 : c 9 = 1 → c 39 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k143 : c 9 = 2 → c 39 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k144 : c 9 = 1 → c 44 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k145 : c 9 = 2 → c 44 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k146 : c 10 = 0 → c 24 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k147 : c 10 = 1 → c 24 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k148 : c 10 = 2 → c 24 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k149 : c 10 = 0 → c 47 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k150 : c 10 = 1 → c 47 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k151 : c 10 = 2 → c 47 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k152 : c 11 = 1 → c 13 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k153 : c 11 = 2 → c 13 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k154 : c 11 = 0 → c 15 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k155 : c 11 = 1 → c 24 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k156 : c 11 = 2 → c 24 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k157 : c 12 = 1 → c 25 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k158 : c 12 = 2 → c 25 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k159 : c 12 = 0 → c 48 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k160 : c 12 = 1 → c 48 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k161 : c 12 = 2 → c 48 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k162 : c 13 = 0 → c 19 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k163 : c 13 = 1 → c 19 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k164 : c 13 = 1 → c 20 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k165 : c 13 = 2 → c 20 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k166 : c 14 = 0 → c 24 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k167 : c 14 = 1 → c 24 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k168 : c 14 = 2 → c 24 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k169 : c 14 = 0 → c 34 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k170 : c 14 = 1 → c 34 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k171 : c 14 = 2 → c 34 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k172 : c 14 = 0 → c 48 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k173 : c 14 = 1 → c 48 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k174 : c 14 = 2 → c 48 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k175 : c 15 = 0 → c 25 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k176 : c 15 = 0 → c 37 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k177 : c 15 = 0 → c 45 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k178 : c 16 = 0 → c 24 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k179 : c 16 = 1 → c 24 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k180 : c 16 = 2 → c 24 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k181 : c 16 = 0 → c 36 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k182 : c 16 = 2 → c 36 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k183 : c 16 = 0 → c 47 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k184 : c 16 = 1 → c 47 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k185 : c 16 = 2 → c 47 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k186 : c 17 = 1 → c 19 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k187 : c 17 = 2 → c 19 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k188 : c 17 = 0 → c 26 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k189 : c 17 = 1 → c 26 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k190 : c 17 = 2 → c 26 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k191 : c 17 = 0 → c 38 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k192 : c 17 = 1 → c 38 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k193 : c 18 = 0 → c 23 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k194 : c 18 = 2 → c 23 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k195 : c 18 = 1 → c 35 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k196 : c 18 = 0 → c 46 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k197 : c 18 = 2 → c 46 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k198 : c 19 = 0 → c 24 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k199 : c 19 = 1 → c 24 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k200 : c 19 = 2 → c 24 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k201 : c 20 = 1 → c 23 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k202 : c 20 = 2 → c 23 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k203 : c 20 = 1 → c 33 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k204 : c 20 = 2 → c 33 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k205 : c 20 = 0 → c 40 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k206 : c 21 = 0 → c 29 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k207 : c 21 = 1 → c 40 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k208 : c 22 = 0 → c 28 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k209 : c 22 = 1 → c 28 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k210 : c 22 = 2 → c 28 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k211 : c 22 = 0 → c 39 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k212 : c 22 = 1 → c 39 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k213 : c 22 = 2 → c 39 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k214 : c 22 = 0 → c 44 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k215 : c 22 = 1 → c 44 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k216 : c 22 = 2 → c 44 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k217 : c 22 = 0 → c 46 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k218 : c 22 = 1 → c 46 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k219 : c 22 = 2 → c 46 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k220 : c 23 = 0 → c 27 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k221 : c 23 = 1 → c 27 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k222 : c 23 = 2 → c 27 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k223 : c 23 = 0 → c 34 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k224 : c 23 = 1 → c 34 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k225 : c 23 = 2 → c 34 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k226 : c 23 = 0 → c 46 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k227 : c 23 = 1 → c 46 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k228 : c 23 = 2 → c 46 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k229 : c 24 = 0 → c 30 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k230 : c 24 = 1 → c 30 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k231 : c 24 = 2 → c 30 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k232 : c 24 = 0 → c 31 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k233 : c 24 = 1 → c 31 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k234 : c 24 = 2 → c 31 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k235 : c 24 = 1 → c 32 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k236 : c 24 = 2 → c 32 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k237 : c 24 = 1 → c 37 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k238 : c 24 = 2 → c 37 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k239 : c 24 = 0 → c 38 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k240 : c 24 = 1 → c 38 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k241 : c 24 = 2 → c 38 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k242 : c 24 = 0 → c 41 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k243 : c 24 = 1 → c 41 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k244 : c 24 = 2 → c 41 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k245 : c 25 = 1 → c 27 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k246 : c 25 = 2 → c 27 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k247 : c 26 = 1 → c 42 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k248 : c 26 = 2 → c 42 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k249 : c 27 = 0 → c 32 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k250 : c 27 = 2 → c 32 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k251 : c 27 = 1 → c 37 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k252 : c 27 = 2 → c 37 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k253 : c 28 = 1 → c 42 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k254 : c 28 = 2 → c 42 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k255 : c 29 = 1 → c 35 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k256 : c 29 = 0 → c 42 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k257 : c 29 = 0 → c 43 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k258 : c 29 = 2 → c 45 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k259 : c 30 = 0 → c 34 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k260 : c 30 = 1 → c 34 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k261 : c 30 = 2 → c 34 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k262 : c 30 = 0 → c 36 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k263 : c 30 = 2 → c 36 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k264 : c 31 = 1 → c 42 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k265 : c 31 = 2 → c 42 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k266 : c 32 = 1 → c 44 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k267 : c 32 = 2 → c 44 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k268 : c 33 = 0 → c 36 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k269 : c 33 = 2 → c 36 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k270 : c 33 = 0 → c 47 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k271 : c 33 = 1 → c 47 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k272 : c 33 = 2 → c 47 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k273 : c 35 = 1 → c 36 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k274 : c 35 = 1 → c 43 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k275 : c 35 = 1 → c 45 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k276 : c 38 = 1 → c 42 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k277 : c 38 = 2 → c 42 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k278 : c 39 = 0 → c 48 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k279 : c 39 = 1 → c 48 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k280 : c 39 = 2 → c 48 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k281 : c 40 = 2 → c 43 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k282 : c 41 = 0 → c 48 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k283 : c 41 = 1 → c 48 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k284 : c 41 = 2 → c 48 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k285 : c 2 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k69 a0 p0
  have k286 : c 2 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k71 a0 p0
  have k287 : c 2 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k285 hu
    let p1 := fun hu => k286 hu
    k4 p0 p1 a0
  have k288 : c 21 = 2 → False := fun a0 =>
    let p0 := fun hu => k70 hu a0
    k287 p0
  have k289 : c 11 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k154 a0 p0
  have k290 : c 25 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k175 p0 a0
  have k291 : c 37 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k176 p0 a0
  have k292 : c 45 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k177 p0 a0
  have k293 : c 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k195 a0 p0
  have k294 : c 29 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k255 a0 p0
  have k295 : c 36 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k273 p0 a0
  have k296 : c 43 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k274 p0 a0
  have k297 : c 45 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k275 p0 a0
  have k298 : c 45 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k292 hu
    let p1 := fun hu => k297 hu
    k49 p0 p1 a0
  have k299 : c 1 = 2 → False := fun a0 =>
    let p0 := fun hu => k65 a0 hu
    k298 p0
  have k300 : c 29 = 2 → False := fun a0 =>
    let p0 := fun hu => k258 a0 hu
    k298 p0
  have k301 : c 29 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k294 hu
    let p1 := fun hu => k300 hu
    k34 a0 p0 p1
  have k302 : c 21 = 0 → False := fun a0 =>
    let p0 := fun hu => k206 a0 hu
    k301 p0
  have k303 : c 42 = 0 → False := fun a0 =>
    let p0 := fun hu => k256 hu a0
    k301 p0
  have k304 : c 43 = 0 → False := fun a0 =>
    let p0 := fun hu => k257 hu a0
    k301 p0
  have k305 : c 21 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k302 hu
    let p1 := fun hu => k288 hu
    k24 p0 a0 p1
  have k306 : c 43 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k304 hu
    let p1 := fun hu => k296 hu
    k47 p0 p1 a0
  have k307 : c 40 = 1 → False := fun a0 =>
    let p0 := fun hu => k207 hu a0
    k305 p0
  have k308 : c 40 = 2 → False := fun a0 =>
    let p0 := fun hu => k281 a0 hu
    k306 p0
  have k309 : c 40 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k307 hu
    let p1 := fun hu => k308 hu
    k44 a0 p0 p1
  have k310 : c 20 = 0 → False := fun a0 =>
    let p0 := fun hu => k205 a0 hu
    k309 p0
  have k311 : c 9 = 0 → c 27 ≠ 1 → c 12 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k290 hu
    let p1 := fun hu => k135 a0 hu
    let p2 := of_not_ne (fun hu => k15 p1 hu a2)
    let p3 := fun hu => k157 p2 hu
    let p4 := fun hu => k138 a0 hu
    let p5 := of_not_ne (fun hu => k32 p4 a1 hu)
    let p6 := fun hu => k246 hu p5
    k30 p0 p3 p6
  have k312 : c 13 = 1 → c 19 ≠ 2 → c 24 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k163 a0 hu
    let p1 := of_not_ne (fun hu => k22 hu p0 a1)
    let p2 := fun hu => k198 p1 hu
    let p3 := fun hu => k289 hu
    let p4 := fun hu => k152 hu a0
    let p5 := of_not_ne (fun hu => k14 p3 p4 hu)
    let p6 := fun hu => k156 p5 hu
    k27 p2 a2 p6
  have k313 : c 7 = 1 → c 3 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k122 a0 hu
    let p1 := of_not_ne (fun hu => k38 hu p0 a2)
    let p2 := fun hu => k268 p1 hu
    let p3 := fun hu => k295 hu
    let p4 := fun hu => k73 hu a0
    let p5 := of_not_ne (fun hu => k5 a1 p4 hu)
    let p6 := fun hu => k84 p5 hu
    k40 p2 p3 p6
  have k314 : c 19 = 2 → c 24 ≠ 1 → c 17 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k200 a0 hu
    let p1 := of_not_ne (fun hu => k27 hu a1 p0)
    let p2 := fun hu => k239 p1 hu
    let p3 := fun hu => k187 hu a0
    let p4 := of_not_ne (fun hu => k20 a2 hu p3)
    let p5 := fun hu => k192 p4 hu
    k42 p2 p5 a3
  have k315 : c 24 ≠ 1 → c 17 ≠ 0 → c 38 ≠ 2 → c 7 ≠ 1 → c 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k314 hu a0 a1 a2
    let p1 := fun hu => k312 hu p0 a0
    let p2 := of_not_ne (fun hu => k17 hu p1 a4)
    let p3 := fun hu => k162 p2 hu
    let p4 := of_not_ne (fun hu => k22 p3 hu p0)
    let p5 := fun hu => k186 hu p4
    let p6 := fun hu => k115 hu p2
    let p7 := of_not_ne (fun hu => k9 p6 a3 hu)
    let p8 := fun hu => k120 p7 hu
    k20 a1 p5 p8
  have k316 : c 24 = 1 → c 32 ≠ 2 → c 27 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k235 a0 hu
    let p1 := of_not_ne (fun hu => k37 hu p0 a1)
    let p2 := fun hu => k249 hu p1
    let p3 := fun hu => k291 hu
    let p4 := fun hu => k237 a0 hu
    let p5 := of_not_ne (fun hu => k41 p3 p4 hu)
    let p6 := fun hu => k252 hu p5
    k32 p2 a2 p6
  have k317 : c 38 ≠ 2 → c 24 ≠ 1 → c 7 ≠ 1 → c 3 ≠ 0 → c 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k315 a1 hu a0 a2 a4)
    let p1 := fun hu => k188 p0 hu
    let p2 := fun hu => k118 hu p0
    let p3 := of_not_ne (fun hu => k9 p2 a2 hu)
    let p4 := fun hu => k74 hu p3
    let p5 := of_not_ne (fun hu => k5 a3 hu p4)
    let p6 := fun hu => k78 p5 hu
    let p7 := fun hu => k303 hu
    let p8 := fun hu => k191 p0 hu
    let p9 := of_not_ne (fun hu => k42 p8 hu a0)
    let p10 := fun hu => k276 p9 hu
    let p11 := of_not_ne (fun hu => k46 p7 p10 hu)
    let p12 := fun hu => k248 hu p11
    k31 p1 p6 p12
  have k318 : c 44 = 2 → c 23 = 1 → c 33 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k221 a1 hu
    let p1 := fun hu => k161 hu a3
    let p2 := fun hu => k311 hu p0 p1
    let p3 := fun hu => k145 hu a0
    let p4 := of_not_ne (fun hu => k12 p2 hu p3)
    let p5 := fun hu => k142 p4 hu
    let p6 := fun hu => k280 hu a3
    let p7 := of_not_ne (fun hu => k43 hu p5 p6)
    let p8 := fun hu => k132 hu p7
    let p9 := fun hu => k267 hu a0
    let p10 := fun hu => k316 hu p9 p0
    let p11 := fun hu => k136 p4 hu
    let p12 := of_not_ne (fun hu => k15 hu p11 p1)
    let p13 := fun hu => k75 hu p12
    let p14 := fun hu => k313 hu p13 a2
    let p15 := fun hu => k310 hu
    let p16 := fun hu => k201 hu a1
    let p17 := of_not_ne (fun hu => k23 p15 p16 hu)
    let p18 := fun hu => k165 hu p17
    let p19 := of_not_ne (fun hu => k317 hu p10 p14 p13 p18)
    let p20 := fun hu => k241 hu p19
    let p21 := of_not_ne (fun hu => k27 hu p10 p20)
    let p22 := fun hu => k166 hu p21
    let p23 := fun hu => k174 hu a3
    let p24 := of_not_ne (fun hu => k18 p22 hu p23)
    let p25 := fun hu => k125 hu p24
    let p26 := fun hu => k232 p21 hu
    let p27 := fun hu => k303 hu
    let p28 := fun hu => k277 p19 hu
    let p29 := of_not_ne (fun hu => k46 p27 hu p28)
    let p30 := fun hu => k264 hu p29
    let p31 := of_not_ne (fun hu => k36 p26 p30 hu)
    let p32 := fun hu => k131 hu p31
    k11 p8 p25 p32
  have k319 : c 38 = 2 → c 24 ≠ 1 → c 44 ≠ 2 → c 22 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k241 hu a0
    let p1 := of_not_ne (fun hu => k27 hu a1 p0)
    let p2 := fun hu => k61 hu p1
    let p3 := fun hu => k299 hu
    let p4 := of_not_ne (fun hu => k3 p2 hu p3)
    let p5 := fun hu => k64 p4 hu
    let p6 := of_not_ne (fun hu => k48 hu p5 a2)
    let p7 := fun hu => k214 hu p6
    let p8 := of_not_ne (fun hu => k25 p7 hu a3)
    let p9 := fun hu => k166 hu p1
    let p10 := fun hu => k174 hu a4
    let p11 := of_not_ne (fun hu => k18 p9 hu p10)
    let p12 := fun hu => k125 hu p11
    let p13 := fun hu => k232 p1 hu
    let p14 := fun hu => k303 hu
    let p15 := fun hu => k277 a0 hu
    let p16 := of_not_ne (fun hu => k46 p14 hu p15)
    let p17 := fun hu => k264 hu p16
    let p18 := of_not_ne (fun hu => k36 p13 p17 hu)
    let p19 := fun hu => k131 hu p18
    let p20 := of_not_ne (fun hu => k11 hu p12 p19)
    let p21 := fun hu => k132 p20 hu
    let p22 := fun hu => k280 hu a4
    let p23 := of_not_ne (fun hu => k43 p21 hu p22)
    k212 p8 p23
  have k320 : c 42 = 1 → c 38 ≠ 2 → c 24 ≠ 1 → c 13 ≠ 2 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k276 hu a0
    let p1 := of_not_ne (fun hu => k42 hu p0 a1)
    let p2 := fun hu => k191 hu p1
    let p3 := of_not_ne (fun hu => k315 a2 p2 a1 hu a3)
    let p4 := of_not_ne (fun hu => k313 p3 hu a4)
    let p5 := fun hu => k77 p4 hu
    let p6 := fun hu => k247 hu a0
    let p7 := fun hu => k119 p3 hu
    let p8 := of_not_ne (fun hu => k20 p2 p7 hu)
    let p9 := fun hu => k190 p8 hu
    k31 p5 p6 p9
  have k321 : c 3 = 0 → c 28 ≠ 2 → c 26 ≠ 2 → c 24 ≠ 1 → c 44 ≠ 2 → c 27 ≠ 1 → c 22 ≠ 2 → c 4 ≠ 2 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k77 a0 hu
    let p1 := of_not_ne (fun hu => k31 p0 hu a2)
    let p2 := fun hu => k86 hu p1
    let p3 := of_not_ne (fun hu => k6 hu p2 a7)
    let p4 := fun hu => k88 p3 hu
    let p5 := of_not_ne (fun hu => k33 p4 hu a1)
    let p6 := fun hu => k209 hu p5
    let p7 := of_not_ne (fun hu => k25 hu p6 a6)
    let p8 := fun hu => k214 p7 hu
    let p9 := of_not_ne (fun hu => k48 p8 hu a4)
    let p10 := fun hu => k64 hu p9
    let p11 := fun hu => k299 hu
    let p12 := of_not_ne (fun hu => k3 hu p10 p11)
    let p13 := fun hu => k61 p12 hu
    let p14 := fun hu => k311 hu a5 a8
    let p15 := fun hu => k75 a0 hu
    let p16 := of_not_ne (fun hu => k15 p15 hu a8)
    let p17 := fun hu => k136 hu p16
    let p18 := of_not_ne (fun hu => k12 p14 p17 hu)
    let p19 := fun hu => k140 p18 hu
    let p20 := of_not_ne (fun hu => k32 hu a5 p19)
    let p21 := fun hu => k249 p20 hu
    let p22 := fun hu => k266 hu p9
    let p23 := of_not_ne (fun hu => k37 p21 p22 hu)
    let p24 := fun hu => k236 hu p23
    k27 p13 a3 p24
  have k322 : c 24 ≠ 1 → c 46 = 2 → c 33 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k293 hu
    let p1 := fun hu => k197 hu a1
    let p2 := of_not_ne (fun hu => k21 hu p0 p1)
    let p3 := fun hu => k193 p2 hu
    let p4 := fun hu => k228 hu a1
    let p5 := of_not_ne (fun hu => k26 p3 hu p4)
    let p6 := fun hu => k318 hu p5 a2 a3
    let p7 := fun hu => k219 hu a1
    let p8 := fun hu => k319 hu a0 p6 p7 a3
    let p9 := fun hu => k303 hu
    let p10 := fun hu => k310 hu
    let p11 := fun hu => k201 hu p5
    let p12 := of_not_ne (fun hu => k23 p10 p11 hu)
    let p13 := fun hu => k165 hu p12
    let p14 := fun hu => k320 hu p8 a0 p13 a2
    let p15 := of_not_ne (fun hu => k46 p9 p14 hu)
    let p16 := fun hu => k254 hu p15
    let p17 := fun hu => k248 hu p15
    let p18 := fun hu => k221 p5 hu
    let p19 := fun hu => k95 hu a1
    let p20 := fun hu => k161 hu a3
    let p21 := fun hu => k321 hu p16 p17 a0 p6 p18 p7 p19 p20
    let p22 := fun hu => k313 hu p21 a2
    k317 p8 a0 p22 p21 p13
  have k323 : c 46 = 2 → c 33 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k322 hu a0 a1 a2)
    let p1 := fun hu => k199 hu p0
    let p2 := fun hu => k240 p0 hu
    let p3 := fun hu => k303 hu
    let p4 := fun hu => k62 hu p0
    let p5 := fun hu => k68 hu a0
    let p6 := of_not_ne (fun hu => k3 hu p4 p5)
    let p7 := fun hu => k63 p6 hu
    let p8 := fun hu => k293 hu
    let p9 := fun hu => k197 hu a0
    let p10 := of_not_ne (fun hu => k21 hu p8 p9)
    let p11 := fun hu => k193 p10 hu
    let p12 := fun hu => k228 hu a0
    let p13 := of_not_ne (fun hu => k26 p11 hu p12)
    let p14 := fun hu => k318 hu p13 a1 a2
    let p15 := of_not_ne (fun hu => k48 p7 hu p14)
    let p16 := fun hu => k215 hu p15
    let p17 := fun hu => k219 hu a0
    let p18 := of_not_ne (fun hu => k25 hu p16 p17)
    let p19 := fun hu => k208 p18 hu
    let p20 := fun hu => k167 hu p0
    let p21 := fun hu => k174 hu a2
    let p22 := of_not_ne (fun hu => k18 hu p20 p21)
    let p23 := fun hu => k124 hu p22
    let p24 := fun hu => k211 p18 hu
    let p25 := fun hu => k280 hu a2
    let p26 := of_not_ne (fun hu => k43 p24 hu p25)
    let p27 := fun hu => k133 hu p26
    let p28 := of_not_ne (fun hu => k11 p23 p27 hu)
    let p29 := fun hu => k129 p28 hu
    let p30 := of_not_ne (fun hu => k33 p19 hu p29)
    let p31 := fun hu => k253 p30 hu
    let p32 := of_not_ne (fun hu => k46 p3 p31 hu)
    let p33 := fun hu => k277 hu p32
    let p34 := of_not_ne (fun hu => k42 hu p2 p33)
    let p35 := fun hu => k191 hu p34
    let p36 := fun hu => k89 hu p30
    let p37 := fun hu => k95 hu a0
    let p38 := of_not_ne (fun hu => k6 hu p36 p37)
    let p39 := fun hu => k85 p38 hu
    let p40 := fun hu => k248 hu p32
    let p41 := of_not_ne (fun hu => k31 p39 hu p40)
    let p42 := fun hu => k189 hu p41
    let p43 := of_not_ne (fun hu => k20 p35 p42 hu)
    let p44 := fun hu => k187 p43 hu
    let p45 := of_not_ne (fun hu => k22 hu p1 p44)
    let p46 := fun hu => k162 hu p45
    let p47 := fun hu => k78 hu p41
    let p48 := fun hu => k54 hu p0
    let p49 := fun hu => k60 hu a0
    let p50 := of_not_ne (fun hu => k2 hu p48 p49)
    let p51 := fun hu => k56 p50 hu
    let p52 := fun hu => k224 p13 hu
    let p53 := of_not_ne (fun hu => k39 p51 p52 hu)
    let p54 := fun hu => k82 hu p53
    let p55 := of_not_ne (fun hu => k5 hu p47 p54)
    let p56 := fun hu => k72 p55 hu
    let p57 := fun hu => k120 hu p43
    let p58 := of_not_ne (fun hu => k9 p56 hu p57)
    let p59 := fun hu => k116 p58 hu
    let p60 := fun hu => k289 hu
    let p61 := fun hu => k155 hu p0
    let p62 := of_not_ne (fun hu => k14 p60 p61 hu)
    let p63 := fun hu => k153 p62 hu
    k17 p46 p59 p63
  have k324 : c 7 = 1 → c 17 ≠ 0 → c 24 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k116 a0 hu
    let p1 := fun hu => k289 hu
    let p2 := fun hu => k155 hu a2
    let p3 := of_not_ne (fun hu => k14 p1 p2 hu)
    let p4 := fun hu => k153 p3 hu
    let p5 := of_not_ne (fun hu => k17 hu p0 p4)
    let p6 := fun hu => k199 hu a2
    let p7 := fun hu => k119 a0 hu
    let p8 := of_not_ne (fun hu => k20 a1 p7 hu)
    let p9 := fun hu => k187 p8 hu
    let p10 := of_not_ne (fun hu => k22 hu p6 p9)
    k162 p5 p10
  have k325 : c 3 = 1 → c 26 ≠ 2 → c 4 ≠ 1 → c 34 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k78 a0 hu
    let p1 := of_not_ne (fun hu => k31 hu p0 a1)
    let p2 := fun hu => k85 hu p1
    let p3 := fun hu => k81 a0 hu
    let p4 := of_not_ne (fun hu => k39 a3 p3 hu)
    let p5 := fun hu => k92 hu p4
    k6 p2 a2 p5
  have k326 : c 42 = 2 → c 3 ≠ 2 → c 4 ≠ 1 → c 34 ≠ 0 → c 24 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k240 a4 hu
    let p1 := fun hu => k277 hu a0
    let p2 := of_not_ne (fun hu => k42 hu p0 p1)
    let p3 := fun hu => k191 hu p2
    let p4 := fun hu => k248 hu a0
    let p5 := fun hu => k325 hu p4 a2 a3
    let p6 := of_not_ne (fun hu => k5 hu p5 a1)
    let p7 := fun hu => k77 p6 hu
    let p8 := of_not_ne (fun hu => k31 p7 hu p4)
    let p9 := fun hu => k189 hu p8
    let p10 := fun hu => k72 p6 hu
    let p11 := fun hu => k324 hu p3 a4
    let p12 := of_not_ne (fun hu => k9 p10 p11 hu)
    let p13 := fun hu => k120 p12 hu
    k20 p3 p9 p13
  have k327 : c 28 = 2 → c 22 ≠ 1 → c 8 ≠ 0 → c 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k210 hu a0
    let p1 := of_not_ne (fun hu => k25 hu a1 p0)
    let p2 := fun hu => k211 p1 hu
    let p3 := fun hu => k129 hu a0
    let p4 := of_not_ne (fun hu => k11 a2 hu p3)
    let p5 := fun hu => k133 p4 hu
    k43 p2 p5 a3
  have k328 : c 24 = 1 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k179 hu a0
    let p2 := fun hu => k185 hu a1
    let p3 := of_not_ne (fun hu => k19 hu p1 p2)
    let p4 := fun hu => k181 p3 hu
    let p5 := fun hu => k295 hu
    let p6 := of_not_ne (fun hu => k40 p4 p5 hu)
    let p7 := fun hu => k84 hu p6
    let p8 := fun hu => k62 hu a0
    let p9 := fun hu => k299 hu
    let p10 := of_not_ne (fun hu => k3 hu p8 p9)
    let p11 := fun hu => k66 p10 hu
    let p12 := fun hu => k272 hu a1
    let p13 := fun hu => k323 hu p12 a2
    let p14 := of_not_ne (fun hu => k50 p11 hu p13)
    let p15 := fun hu => k94 hu p14
    let p16 := fun hu => k167 hu a0
    let p17 := fun hu => k174 hu a2
    let p18 := of_not_ne (fun hu => k18 hu p16 p17)
    let p19 := fun hu => k169 p18 hu
    let p20 := fun hu => k326 hu p7 p15 p19 a0
    let p21 := of_not_ne (fun hu => k46 p0 hu p20)
    let p22 := fun hu => k253 hu p21
    let p23 := fun hu => k218 hu p14
    let p24 := fun hu => k124 hu p18
    let p25 := fun hu => k280 hu a2
    let p26 := fun hu => k327 hu p23 p24 p25
    let p27 := of_not_ne (fun hu => k33 hu p22 p26)
    let p28 := fun hu => k88 hu p27
    let p29 := of_not_ne (fun hu => k6 p28 p15 hu)
    let p30 := fun hu => k87 p29 hu
    let p31 := fun hu => k325 hu p30 p15 p19
    let p32 := of_not_ne (fun hu => k5 hu p31 p7)
    let p33 := fun hu => k247 hu p21
    let p34 := of_not_ne (fun hu => k31 hu p33 p30)
    k77 p32 p34
  have k329 : c 44 = 1 → c 9 ≠ 0 → c 27 ≠ 1 → c 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k266 hu a0
    let p1 := of_not_ne (fun hu => k37 hu p0 a3)
    let p2 := fun hu => k249 hu p1
    let p3 := fun hu => k144 hu a0
    let p4 := of_not_ne (fun hu => k12 a1 p3 hu)
    let p5 := fun hu => k140 p4 hu
    k32 p2 a2 p5
  have k330 : c 46 = 1 → c 44 ≠ 1 → c 9 ≠ 0 → c 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k218 hu a0
    let p1 := fun hu => k67 hu a0
    let p2 := fun hu => k299 hu
    let p3 := of_not_ne (fun hu => k3 hu p1 p2)
    let p4 := fun hu => k63 p3 hu
    let p5 := of_not_ne (fun hu => k48 p4 a1 hu)
    let p6 := fun hu => k216 hu p5
    let p7 := of_not_ne (fun hu => k25 hu p0 p6)
    let p8 := fun hu => k211 p7 hu
    let p9 := fun hu => k145 hu p5
    let p10 := of_not_ne (fun hu => k12 a2 hu p9)
    let p11 := fun hu => k142 p10 hu
    k43 p8 p11 a3
  have k331 : c 14 = 0 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k328 hu a1 a2
    let p1 := fun hu => k291 hu
    let p2 := fun hu => k166 a0 hu
    let p3 := of_not_ne (fun hu => k27 p2 p0 hu)
    let p4 := fun hu => k238 p3 hu
    let p5 := of_not_ne (fun hu => k41 p1 hu p4)
    let p6 := fun hu => k251 hu p5
    let p7 := fun hu => k161 hu a2
    let p8 := fun hu => k311 hu p6 p7
    let p9 := fun hu => k236 p3 hu
    let p10 := fun hu => k329 hu p8 p6 p9
    let p11 := fun hu => k280 hu a2
    let p12 := fun hu => k330 hu p10 p8 p11
    let p13 := fun hu => k272 hu a1
    let p14 := fun hu => k323 hu p13 a2
    let p15 := of_not_ne (fun hu => k50 hu p12 p14)
    let p16 := fun hu => k93 hu p15
    let p17 := fun hu => k169 a0 hu
    let p18 := fun hu => k58 hu p15
    let p19 := fun hu => k55 hu p3
    let p20 := of_not_ne (fun hu => k2 p18 hu p19)
    let p21 := fun hu => k57 p20 hu
    let p22 := of_not_ne (fun hu => k39 p17 p21 hu)
    let p23 := fun hu => k92 hu p22
    let p24 := of_not_ne (fun hu => k6 p16 hu p23)
    let p25 := fun hu => k86 p24 hu
    let p26 := fun hu => k303 hu
    let p27 := fun hu => k241 p3 hu
    let p28 := fun hu => k310 hu
    let p29 := fun hu => k226 hu p15
    let p30 := fun hu => k196 hu p15
    let p31 := fun hu => k293 hu
    let p32 := of_not_ne (fun hu => k21 p30 p31 hu)
    let p33 := fun hu => k194 p32 hu
    let p34 := of_not_ne (fun hu => k26 p29 hu p33)
    let p35 := fun hu => k201 hu p34
    let p36 := of_not_ne (fun hu => k23 p28 p35 hu)
    let p37 := fun hu => k165 hu p36
    let p38 := fun hu => k320 hu p27 p0 p37 p13
    let p39 := of_not_ne (fun hu => k46 p26 p38 hu)
    let p40 := fun hu => k248 hu p39
    let p41 := of_not_ne (fun hu => k31 hu p25 p40)
    let p42 := fun hu => k188 hu p41
    let p43 := fun hu => k77 hu p41
    let p44 := fun hu => k313 hu p43 p13
    k315 p0 p42 p27 p44 p37
  have k332 : c 3 ≠ 0 → c 38 ≠ 2 → c 13 ≠ 2 → c 24 ≠ 1 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k313 hu a0 a4
    k317 a1 a3 p0 a0 a2
  have k333 : c 38 ≠ 2 → c 46 = 0 → c 34 ≠ 1 → c 24 ≠ 1 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k93 hu a1
    let p1 := fun hu => k310 hu
    let p2 := fun hu => k226 hu a1
    let p3 := fun hu => k196 hu a1
    let p4 := fun hu => k293 hu
    let p5 := of_not_ne (fun hu => k21 p3 p4 hu)
    let p6 := fun hu => k194 p5 hu
    let p7 := of_not_ne (fun hu => k26 p2 hu p6)
    let p8 := fun hu => k201 hu p7
    let p9 := of_not_ne (fun hu => k23 p1 p8 hu)
    let p10 := fun hu => k165 hu p9
    let p11 := of_not_ne (fun hu => k332 hu a0 p10 a3 a4)
    let p12 := fun hu => k77 p11 hu
    let p13 := fun hu => k303 hu
    let p14 := fun hu => k320 hu a0 a3 p10 a4
    let p15 := of_not_ne (fun hu => k46 p13 p14 hu)
    let p16 := fun hu => k248 hu p15
    let p17 := of_not_ne (fun hu => k31 p12 hu p16)
    let p18 := fun hu => k86 hu p17
    let p19 := fun hu => k80 p11 hu
    let p20 := of_not_ne (fun hu => k39 p19 a2 hu)
    let p21 := fun hu => k92 hu p20
    k6 p0 p18 p21
  have k334 : c 46 = 0 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k331 hu a1 a2
    let p2 := fun hu => k174 hu a2
    let p3 := of_not_ne (fun hu => k18 p1 hu p2)
    let p4 := fun hu => k170 p3 hu
    let p5 := fun hu => k328 hu a1 a2
    let p6 := fun hu => k272 hu a1
    let p7 := of_not_ne (fun hu => k333 hu a0 p4 p5 p6)
    let p8 := fun hu => k277 p7 hu
    let p9 := of_not_ne (fun hu => k46 p0 hu p8)
    let p10 := fun hu => k253 hu p9
    let p11 := fun hu => k226 hu a0
    let p12 := fun hu => k196 hu a0
    let p13 := fun hu => k293 hu
    let p14 := of_not_ne (fun hu => k21 p12 p13 hu)
    let p15 := fun hu => k194 p14 hu
    let p16 := of_not_ne (fun hu => k26 p11 hu p15)
    let p17 := fun hu => k318 hu p16 p6 a2
    let p18 := of_not_ne (fun hu => k319 p7 p5 p17 hu a2)
    let p19 := fun hu => k210 p18 hu
    let p20 := of_not_ne (fun hu => k33 hu p10 p19)
    let p21 := fun hu => k127 hu p20
    let p22 := fun hu => k125 hu p3
    let p23 := fun hu => k241 hu p7
    let p24 := of_not_ne (fun hu => k27 hu p5 p23)
    let p25 := fun hu => k232 p24 hu
    let p26 := fun hu => k264 hu p9
    let p27 := of_not_ne (fun hu => k36 p25 p26 hu)
    let p28 := fun hu => k131 hu p27
    k11 p21 p22 p28
  have k335 : c 47 = 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k334 hu a0 a1
    let p1 := fun hu => k272 hu a0
    let p2 := fun hu => k323 hu p1 a1
    let p3 := of_not_ne (fun hu => k50 p0 hu p2)
    let p4 := fun hu => k291 hu
    let p5 := fun hu => k67 hu p3
    let p6 := fun hu => k299 hu
    let p7 := of_not_ne (fun hu => k3 hu p5 p6)
    let p8 := fun hu => k61 p7 hu
    let p9 := fun hu => k328 hu a0 a1
    let p10 := of_not_ne (fun hu => k27 p8 p9 hu)
    let p11 := fun hu => k238 p10 hu
    let p12 := of_not_ne (fun hu => k41 p4 hu p11)
    let p13 := fun hu => k251 hu p12
    let p14 := fun hu => k161 hu a1
    let p15 := fun hu => k311 hu p13 p14
    let p16 := fun hu => k236 p10 hu
    let p17 := fun hu => k329 hu p15 p13 p16
    let p18 := fun hu => k280 hu a1
    k330 p3 p17 p15 p18
  have k336 : c 33 ≠ 2 → c 24 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k291 hu
    let p1 := fun hu => k238 a1 hu
    let p2 := of_not_ne (fun hu => k41 p0 hu p1)
    let p3 := fun hu => k251 hu p2
    let p4 := fun hu => k161 hu a2
    let p5 := fun hu => k311 hu p3 p4
    let p6 := fun hu => k236 a1 hu
    let p7 := fun hu => k329 hu p5 p3 p6
    let p8 := fun hu => k280 hu a2
    let p9 := fun hu => k330 hu p7 p5 p8
    let p10 := fun hu => k323 hu a0 a2
    let p11 := of_not_ne (fun hu => k50 hu p9 p10)
    let p12 := fun hu => k58 hu p11
    let p13 := fun hu => k55 hu a1
    let p14 := of_not_ne (fun hu => k2 p12 hu p13)
    let p15 := fun hu => k241 a1 hu
    let p16 := fun hu => k29 hu a1
    let p17 := of_not_ne (fun hu => k333 p15 p11 hu p16 a0)
    k57 p14 p17
  have k337 : c 24 = 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k295 hu
    let p1 := of_not_ne (fun hu => k336 hu a0 a1)
    let p2 := fun hu => k269 p1 hu
    let p3 := of_not_ne (fun hu => k40 hu p0 p2)
    let p4 := fun hu => k181 hu p3
    let p5 := fun hu => k180 hu a0
    let p6 := of_not_ne (fun hu => k19 p4 hu p5)
    let p7 := fun hu => k184 p6 hu
    let p8 := fun hu => k335 hu a1
    let p9 := of_not_ne (fun hu => k51 hu p7 p8)
    let p10 := fun hu => k149 hu p9
    let p11 := fun hu => k148 hu a0
    let p12 := of_not_ne (fun hu => k13 p10 hu p11)
    let p13 := fun hu => k100 hu p12
    let p14 := fun hu => k112 hu p9
    let p15 := fun hu => k310 hu
    let p16 := fun hu => k204 hu p1
    let p17 := of_not_ne (fun hu => k23 p15 hu p16)
    let p18 := fun hu => k108 hu p17
    let p19 := of_not_ne (fun hu => k8 p14 p18 hu)
    let p20 := fun hu => k98 hu p19
    let p21 := of_not_ne (fun hu => k7 hu p13 p20)
    let p22 := fun hu => k102 p21 hu
    let p23 := fun hu => k290 hu
    let p24 := fun hu => k111 p19 hu
    let p25 := of_not_ne (fun hu => k30 p23 hu p24)
    let p26 := fun hu => k157 hu p25
    let p27 := fun hu => k161 hu a1
    k15 p22 p26 p27
  have k338 : c 12 = 1 → c 33 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k310 hu
    let p2 := fun hu => k204 hu a1
    let p3 := of_not_ne (fun hu => k23 p1 hu p2)
    let p4 := fun hu => k164 hu p3
    let p5 := fun hu => k289 hu
    let p6 := fun hu => k108 hu p3
    let p7 := fun hu => k290 hu
    let p8 := fun hu => k157 a0 hu
    let p9 := of_not_ne (fun hu => k30 p7 p8 hu)
    let p10 := fun hu => k111 hu p9
    let p11 := of_not_ne (fun hu => k8 hu p6 p10)
    let p12 := fun hu => k112 p11 hu
    let p13 := fun hu => k272 a1 hu
    let p14 := of_not_ne (fun hu => k51 p12 hu p13)
    let p15 := fun hu => k150 hu p14
    let p16 := fun hu => k96 hu p11
    let p17 := fun hu => k103 hu a0
    let p18 := of_not_ne (fun hu => k7 p16 p17 hu)
    let p19 := fun hu => k101 p18 hu
    let p20 := of_not_ne (fun hu => k13 hu p15 p19)
    let p21 := fun hu => k146 p20 hu
    let p22 := fun hu => k337 hu a2
    let p23 := of_not_ne (fun hu => k27 p21 hu p22)
    let p24 := fun hu => k155 hu p23
    let p25 := of_not_ne (fun hu => k14 p5 p24 hu)
    let p26 := fun hu => k153 p25 hu
    let p27 := of_not_ne (fun hu => k17 hu p4 p26)
    let p28 := fun hu => k115 hu p27
    let p29 := fun hu => k123 hu a1
    let p30 := of_not_ne (fun hu => k9 p28 hu p29)
    let p31 := of_not_ne (fun hu => k324 p30 hu p23)
    let p32 := fun hu => k188 p31 hu
    let p33 := fun hu => k295 hu
    let p34 := fun hu => k269 a1 hu
    let p35 := of_not_ne (fun hu => k40 hu p33 p34)
    let p36 := fun hu => k83 hu p35
    let p37 := fun hu => k76 hu a0
    let p38 := of_not_ne (fun hu => k5 p36 p37 hu)
    let p39 := fun hu => k79 p38 hu
    let p40 := of_not_ne (fun hu => k31 p32 hu p39)
    let p41 := fun hu => k247 p40 hu
    let p42 := fun hu => k191 p31 hu
    let p43 := fun hu => k240 p23 hu
    let p44 := of_not_ne (fun hu => k42 p42 p43 hu)
    let p45 := fun hu => k277 p44 hu
    k46 p0 p41 p45
  have k339 : c 24 = 1 → c 33 = 2 → c 14 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k310 hu
    let p2 := fun hu => k204 hu a1
    let p3 := of_not_ne (fun hu => k23 p1 hu p2)
    let p4 := fun hu => k164 hu p3
    let p5 := fun hu => k289 hu
    let p6 := fun hu => k155 hu a0
    let p7 := of_not_ne (fun hu => k14 p5 p6 hu)
    let p8 := fun hu => k153 p7 hu
    let p9 := of_not_ne (fun hu => k17 hu p4 p8)
    let p10 := fun hu => k115 hu p9
    let p11 := fun hu => k123 hu a1
    let p12 := of_not_ne (fun hu => k9 p10 hu p11)
    let p13 := of_not_ne (fun hu => k324 p12 hu a0)
    let p14 := fun hu => k188 p13 hu
    let p15 := fun hu => k295 hu
    let p16 := fun hu => k269 a1 hu
    let p17 := of_not_ne (fun hu => k40 hu p15 p16)
    let p18 := fun hu => k83 hu p17
    let p19 := fun hu => k73 hu p12
    let p20 := of_not_ne (fun hu => k5 p18 p19 hu)
    let p21 := fun hu => k79 p20 hu
    let p22 := of_not_ne (fun hu => k31 p14 hu p21)
    let p23 := fun hu => k247 p22 hu
    let p24 := fun hu => k191 p13 hu
    let p25 := fun hu => k240 a0 hu
    let p26 := of_not_ne (fun hu => k42 p24 p25 hu)
    let p27 := fun hu => k277 p26 hu
    k46 p0 p23 p27
  have k340 : c 33 = 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k310 hu
    let p1 := fun hu => k204 hu a0
    let p2 := of_not_ne (fun hu => k23 p0 hu p1)
    let p3 := fun hu => k108 hu p2
    let p4 := fun hu => k338 hu a0 a1
    let p5 := fun hu => k161 hu a1
    let p6 := of_not_ne (fun hu => k15 hu p4 p5)
    let p7 := fun hu => k102 hu p6
    let p8 := fun hu => k174 hu a1
    let p9 := fun hu => k339 hu a0 p8
    let p10 := fun hu => k337 hu a1
    let p11 := of_not_ne (fun hu => k27 hu p9 p10)
    let p12 := fun hu => k242 p11 hu
    let p13 := fun hu => k284 hu a1
    let p14 := of_not_ne (fun hu => k45 p12 hu p13)
    let p15 := fun hu => k106 hu p14
    let p16 := of_not_ne (fun hu => k7 p7 p15 hu)
    let p17 := fun hu => k98 p16 hu
    let p18 := of_not_ne (fun hu => k8 hu p3 p17)
    let p19 := fun hu => k112 p18 hu
    let p20 := fun hu => k146 hu p11
    let p21 := fun hu => k101 p16 hu
    let p22 := of_not_ne (fun hu => k13 p20 hu p21)
    let p23 := fun hu => k150 p22 hu
    let p24 := fun hu => k272 a0 hu
    k51 p19 p23 p24
  have k341 : c 24 ≠ 1 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k337 hu a1
    let p1 := of_not_ne (fun hu => k27 hu a0 p0)
    let p2 := fun hu => k166 hu p1
    let p3 := fun hu => k174 hu a1
    let p4 := of_not_ne (fun hu => k18 p2 hu p3)
    let p5 := fun hu => k125 hu p4
    let p6 := fun hu => k232 p1 hu
    let p7 := fun hu => k303 hu
    let p8 := fun hu => k61 hu p1
    let p9 := fun hu => k299 hu
    let p10 := of_not_ne (fun hu => k3 p8 hu p9)
    let p11 := fun hu => k67 p10 hu
    let p12 := fun hu => k340 hu a1
    let p13 := fun hu => k323 hu p12 a1
    let p14 := of_not_ne (fun hu => k50 hu p11 p13)
    let p15 := fun hu => k170 p4 hu
    let p16 := of_not_ne (fun hu => k333 hu p14 p15 a0 p12)
    let p17 := fun hu => k277 p16 hu
    let p18 := of_not_ne (fun hu => k46 p7 hu p17)
    let p19 := fun hu => k264 hu p18
    let p20 := of_not_ne (fun hu => k36 p6 p19 hu)
    let p21 := fun hu => k131 hu p20
    let p22 := of_not_ne (fun hu => k11 hu p5 p21)
    let p23 := fun hu => k253 hu p18
    let p24 := fun hu => k226 hu p14
    let p25 := fun hu => k196 hu p14
    let p26 := fun hu => k293 hu
    let p27 := of_not_ne (fun hu => k21 p25 p26 hu)
    let p28 := fun hu => k194 p27 hu
    let p29 := of_not_ne (fun hu => k26 p24 hu p28)
    let p30 := fun hu => k318 hu p29 p12 a1
    let p31 := of_not_ne (fun hu => k319 p16 a0 p30 hu a1)
    let p32 := fun hu => k210 p31 hu
    let p33 := of_not_ne (fun hu => k33 hu p23 p32)
    k127 p22 p33
  have k342 : c 47 = 0 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k341 hu a1)
    let p1 := fun hu => k243 p0 hu
    let p2 := fun hu => k284 hu a1
    let p3 := of_not_ne (fun hu => k45 hu p1 p2)
    let p4 := fun hu => k105 hu p3
    let p5 := fun hu => k149 hu a0
    let p6 := fun hu => k147 hu p0
    let p7 := of_not_ne (fun hu => k13 p5 p6 hu)
    let p8 := fun hu => k101 hu p7
    let p9 := of_not_ne (fun hu => k7 p4 hu p8)
    let p10 := fun hu => k112 hu a0
    let p11 := fun hu => k310 hu
    let p12 := fun hu => k270 hu a0
    let p13 := fun hu => k340 hu a1
    let p14 := of_not_ne (fun hu => k38 p12 hu p13)
    let p15 := fun hu => k203 hu p14
    let p16 := of_not_ne (fun hu => k23 p11 p15 hu)
    let p17 := fun hu => k109 hu p16
    let p18 := of_not_ne (fun hu => k8 p10 hu p17)
    k97 p9 p18
  have k343 : c 48 = 2 → False := fun a0 =>
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k342 hu a0
    let p2 := fun hu => k335 hu a0
    let p3 := of_not_ne (fun hu => k51 p1 hu p2)
    let p4 := fun hu => k271 hu p3
    let p5 := fun hu => k340 hu a0
    let p6 := of_not_ne (fun hu => k38 hu p4 p5)
    let p7 := fun hu => k268 p6 hu
    let p8 := fun hu => k295 hu
    let p9 := of_not_ne (fun hu => k40 p7 p8 hu)
    let p10 := fun hu => k84 hu p9
    let p11 := of_not_ne (fun hu => k341 hu a0)
    let p12 := fun hu => k62 hu p11
    let p13 := fun hu => k299 hu
    let p14 := of_not_ne (fun hu => k3 hu p12 p13)
    let p15 := fun hu => k66 p14 hu
    let p16 := fun hu => k323 hu p5 a0
    let p17 := of_not_ne (fun hu => k50 p15 hu p16)
    let p18 := fun hu => k94 hu p17
    let p19 := fun hu => k167 hu p11
    let p20 := fun hu => k174 hu a0
    let p21 := of_not_ne (fun hu => k18 hu p19 p20)
    let p22 := fun hu => k169 p21 hu
    let p23 := fun hu => k326 hu p10 p18 p22 p11
    let p24 := of_not_ne (fun hu => k46 p0 hu p23)
    let p25 := fun hu => k253 hu p24
    let p26 := fun hu => k218 hu p17
    let p27 := fun hu => k124 hu p21
    let p28 := fun hu => k280 hu a0
    let p29 := fun hu => k327 hu p26 p27 p28
    let p30 := of_not_ne (fun hu => k33 hu p25 p29)
    let p31 := fun hu => k88 hu p30
    let p32 := of_not_ne (fun hu => k6 p31 p18 hu)
    let p33 := fun hu => k87 p32 hu
    let p34 := fun hu => k325 hu p33 p18 p22
    let p35 := of_not_ne (fun hu => k5 hu p34 p10)
    let p36 := fun hu => k247 hu p24
    let p37 := of_not_ne (fun hu => k31 hu p36 p33)
    k77 p35 p37
  have k344 : c 34 = 1 → c 23 ≠ 2 → c 27 ≠ 2 → c 12 ≠ 1 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k290 hu
    let p1 := fun hu => k224 hu a0
    let p2 := of_not_ne (fun hu => k26 hu p1 a1)
    let p3 := fun hu => k220 p2 hu
    let p4 := of_not_ne (fun hu => k32 p3 hu a2)
    let p5 := fun hu => k245 hu p4
    let p6 := fun hu => k81 hu a0
    let p7 := of_not_ne (fun hu => k5 hu p6 a4)
    let p8 := fun hu => k75 p7 hu
    let p9 := of_not_ne (fun hu => k15 p8 a3 hu)
    let p10 := fun hu => k158 p9 hu
    k30 p0 p5 p10
  have k345 : c 23 = 0 → c 28 ≠ 1 → c 8 ≠ 0 → c 4 ≠ 2 → c 24 = 1 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k290 hu
    let p1 := fun hu => k220 a0 hu
    let p2 := fun hu => k291 hu
    let p3 := fun hu => k237 a4 hu
    let p4 := of_not_ne (fun hu => k41 p2 p3 hu)
    let p5 := fun hu => k252 hu p4
    let p6 := of_not_ne (fun hu => k32 p1 hu p5)
    let p7 := fun hu => k245 hu p6
    let p8 := of_not_ne (fun hu => k30 p0 p7 hu)
    let p9 := fun hu => k158 hu p8
    let p10 := of_not_ne (fun hu => k15 hu a5 p9)
    let p11 := fun hu => k135 hu p10
    let p12 := fun hu => k139 hu p6
    let p13 := of_not_ne (fun hu => k12 p11 p12 hu)
    let p14 := fun hu => k226 a0 hu
    let p15 := fun hu => k193 hu a0
    let p16 := fun hu => k293 hu
    let p17 := of_not_ne (fun hu => k21 p15 p16 hu)
    let p18 := fun hu => k197 p17 hu
    let p19 := of_not_ne (fun hu => k50 p14 hu p18)
    let p20 := fun hu => k94 hu p19
    let p21 := of_not_ne (fun hu => k6 hu p20 a3)
    let p22 := fun hu => k88 p21 hu
    let p23 := of_not_ne (fun hu => k33 p22 a1 hu)
    let p24 := fun hu => k218 hu p19
    let p25 := of_not_ne (fun hu => k327 p23 p24 a2 hu)
    k143 p13 p25
  have k346 : c 23 = 1 → c 39 ≠ 1 → c 24 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k62 hu a2
    let p1 := fun hu => k299 hu
    let p2 := of_not_ne (fun hu => k3 hu p0 p1)
    let p3 := fun hu => k63 p2 hu
    let p4 := fun hu => k221 a0 hu
    let p5 := of_not_ne (fun hu => k316 a2 hu p4)
    let p6 := fun hu => k267 p5 hu
    let p7 := of_not_ne (fun hu => k48 p3 hu p6)
    let p8 := fun hu => k215 hu p7
    let p9 := fun hu => k66 p2 hu
    let p10 := fun hu => k227 a0 hu
    let p11 := of_not_ne (fun hu => k50 p9 p10 hu)
    let p12 := fun hu => k219 hu p11
    let p13 := of_not_ne (fun hu => k25 hu p8 p12)
    let p14 := fun hu => k211 p13 hu
    let p15 := fun hu => k250 hu p5
    let p16 := of_not_ne (fun hu => k32 hu p4 p15)
    let p17 := fun hu => k138 hu p16
    let p18 := fun hu => k144 hu p7
    let p19 := of_not_ne (fun hu => k12 p17 p18 hu)
    let p20 := fun hu => k143 p19 hu
    k43 p14 a1 p20
  have k347 : c 28 = 1 → c 34 ≠ 0 → c 24 = 1 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k253 a0 hu
    let p2 := fun hu => k89 hu a0
    let p3 := fun hu => k326 hu a3 p2 a1 a2
    k46 p0 p1 p3
  have k348 : c 23 ≠ 2 → c 34 ≠ 0 → c 24 = 1 → c 12 ≠ 1 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k347 hu a1 a2 a4
    let p1 := fun hu => k167 hu a2
    let p2 := fun hu => k291 hu
    let p3 := fun hu => k237 a2 hu
    let p4 := of_not_ne (fun hu => k41 p2 p3 hu)
    let p5 := fun hu => k252 hu p4
    let p6 := fun hu => k344 hu a0 p5 a3 a4
    let p7 := of_not_ne (fun hu => k39 a1 p6 hu)
    let p8 := fun hu => k171 hu p7
    let p9 := of_not_ne (fun hu => k18 hu p1 p8)
    let p10 := fun hu => k124 hu p9
    let p11 := fun hu => k92 hu p7
    let p12 := fun hu => k345 hu p0 p10 p11 a2 a3
    let p13 := of_not_ne (fun hu => k26 p12 hu a0)
    let p14 := fun hu => k172 p9 hu
    let p15 := fun hu => k343 hu
    let p16 := of_not_ne (fun hu => k52 p14 hu p15)
    let p17 := fun hu => k279 hu p16
    k346 p13 p17 a2
  have k349 : c 24 = 1 → c 12 ≠ 1 → c 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k290 hu
    let p1 := fun hu => k230 a0 hu
    let p2 := fun hu => k263 hu a2
    let p3 := of_not_ne (fun hu => k35 hu p1 p2)
    let p4 := fun hu => k259 p3 hu
    let p5 := fun hu => k84 hu a2
    let p6 := of_not_ne (fun hu => k348 hu p4 a0 a1 p5)
    let p7 := fun hu => k225 p6 hu
    let p8 := of_not_ne (fun hu => k39 p4 hu p7)
    let p9 := fun hu => k81 hu p8
    let p10 := of_not_ne (fun hu => k5 hu p9 p5)
    let p11 := fun hu => k75 p10 hu
    let p12 := of_not_ne (fun hu => k15 p11 a1 hu)
    let p13 := fun hu => k158 p12 hu
    let p14 := of_not_ne (fun hu => k30 p0 hu p13)
    let p15 := fun hu => k245 p14 hu
    let p16 := fun hu => k291 hu
    let p17 := fun hu => k237 a0 hu
    let p18 := of_not_ne (fun hu => k41 p16 p17 hu)
    let p19 := fun hu => k252 hu p18
    let p20 := of_not_ne (fun hu => k32 hu p15 p19)
    let p21 := fun hu => k138 hu p20
    let p22 := fun hu => k137 hu p12
    let p23 := of_not_ne (fun hu => k12 p21 hu p22)
    let p24 := fun hu => k62 hu a0
    let p25 := fun hu => k299 hu
    let p26 := of_not_ne (fun hu => k3 hu p24 p25)
    let p27 := fun hu => k63 p26 hu
    let p28 := of_not_ne (fun hu => k316 a0 hu p15)
    let p29 := fun hu => k267 p28 hu
    let p30 := of_not_ne (fun hu => k48 p27 hu p29)
    k144 p23 p30
  have k350 : c 23 = 2 → c 34 ≠ 0 → c 8 ≠ 0 → c 27 ≠ 1 → c 38 ≠ 2 → c 32 ≠ 2 → c 24 ≠ 1 → c 33 = 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k121 hu a7
    let p1 := fun hu => k303 hu
    let p2 := fun hu => k293 hu
    let p3 := fun hu => k194 hu a0
    let p4 := of_not_ne (fun hu => k21 hu p2 p3)
    let p5 := fun hu => k196 p4 hu
    let p6 := fun hu => k228 a0 hu
    let p7 := of_not_ne (fun hu => k50 p5 hu p6)
    let p8 := fun hu => k218 hu p7
    let p9 := fun hu => k222 a0 hu
    let p10 := of_not_ne (fun hu => k32 hu a3 p9)
    let p11 := fun hu => k138 hu p10
    let p12 := fun hu => k329 hu p11 a3 a5
    let p13 := of_not_ne (fun hu => k330 p7 p12 p11 hu)
    let p14 := fun hu => k213 hu p13
    let p15 := of_not_ne (fun hu => k25 hu p8 p14)
    let p16 := fun hu => k208 p15 hu
    let p17 := fun hu => k134 hu p13
    let p18 := of_not_ne (fun hu => k11 a2 hu p17)
    let p19 := fun hu => k128 p18 hu
    let p20 := of_not_ne (fun hu => k33 p16 p19 hu)
    let p21 := fun hu => k254 p20 hu
    let p22 := of_not_ne (fun hu => k46 p1 hu p21)
    let p23 := of_not_ne (fun hu => k320 p22 a4 a6 hu a8)
    let p24 := fun hu => k117 hu p23
    let p25 := of_not_ne (fun hu => k9 p0 hu p24)
    let p26 := fun hu => k276 hu p22
    let p27 := of_not_ne (fun hu => k42 hu p26 a4)
    let p28 := fun hu => k191 hu p27
    let p29 := fun hu => k225 a0 hu
    let p30 := of_not_ne (fun hu => k39 a1 hu p29)
    let p31 := fun hu => k81 hu p30
    let p32 := fun hu => k268 a7 hu
    let p33 := fun hu => k295 hu
    let p34 := of_not_ne (fun hu => k40 p32 p33 hu)
    let p35 := fun hu => k84 hu p34
    let p36 := of_not_ne (fun hu => k5 hu p31 p35)
    let p37 := fun hu => k77 p36 hu
    let p38 := fun hu => k247 hu p22
    let p39 := of_not_ne (fun hu => k31 p37 p38 hu)
    let p40 := fun hu => k190 hu p39
    let p41 := of_not_ne (fun hu => k20 p28 hu p40)
    k119 p25 p41
  have k351 : c 28 = 1 → c 46 ≠ 0 → c 8 ≠ 0 → c 39 ≠ 1 → c 27 ≠ 1 → c 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k128 hu a0
    let p1 := of_not_ne (fun hu => k11 a2 p0 hu)
    let p2 := fun hu => k134 p1 hu
    let p3 := of_not_ne (fun hu => k43 hu a3 p2)
    let p4 := fun hu => k211 hu p3
    let p5 := fun hu => k209 hu a0
    let p6 := of_not_ne (fun hu => k25 p4 p5 hu)
    let p7 := fun hu => k141 hu p3
    let p8 := fun hu => k329 hu p7 a4 a5
    let p9 := fun hu => k330 hu p8 p7 p2
    let p10 := of_not_ne (fun hu => k50 a1 p9 hu)
    k219 p6 p10
  have k352 : c 42 = 2 → c 26 ≠ 0 → c 28 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k254 hu a0
    let p1 := of_not_ne (fun hu => k33 hu a2 p0)
    let p2 := fun hu => k88 hu p1
    let p3 := fun hu => k248 hu a0
    let p4 := of_not_ne (fun hu => k31 a1 hu p3)
    let p5 := fun hu => k86 hu p4
    k6 p2 p5 a3
  have k353 : c 26 ≠ 0 → c 28 ≠ 1 → c 4 ≠ 2 → c 38 ≠ 2 → c 24 ≠ 1 → c 7 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k352 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => k46 p0 hu p1)
    let p3 := of_not_ne (fun hu => k320 p2 a3 a4 hu a6)
    let p4 := fun hu => k117 hu p3
    let p5 := of_not_ne (fun hu => k9 a5 hu p4)
    let p6 := fun hu => k276 hu p2
    let p7 := of_not_ne (fun hu => k42 hu p6 a3)
    let p8 := fun hu => k191 hu p7
    let p9 := fun hu => k247 hu p2
    let p10 := of_not_ne (fun hu => k31 a0 p9 hu)
    let p11 := fun hu => k190 hu p10
    let p12 := of_not_ne (fun hu => k20 p8 hu p11)
    k119 p5 p12
  have k354 : c 3 ≠ 0 → c 38 ≠ 2 → c 24 ≠ 1 → c 7 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k313 hu a0 a4
    let p1 := of_not_ne (fun hu => k9 a3 p0 hu)
    let p2 := of_not_ne (fun hu => k317 a1 a2 p0 a0 hu)
    k117 p1 p2
  have k355 : c 23 = 0 → c 8 ≠ 0 → c 39 ≠ 1 → c 27 ≠ 1 → c 38 ≠ 2 → c 32 ≠ 2 → c 24 ≠ 1 → c 7 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k226 a0 hu
    let p1 := fun hu => k193 hu a0
    let p2 := fun hu => k293 hu
    let p3 := of_not_ne (fun hu => k21 p1 p2 hu)
    let p4 := fun hu => k197 p3 hu
    let p5 := of_not_ne (fun hu => k50 p0 hu p4)
    let p6 := fun hu => k67 hu p5
    let p7 := fun hu => k299 hu
    let p8 := of_not_ne (fun hu => k3 hu p6 p7)
    let p9 := fun hu => k63 p8 hu
    let p10 := fun hu => k351 hu p0 a1 a2 a3 a5
    let p11 := of_not_ne (fun hu => k354 hu a4 a6 a7 a8)
    let p12 := fun hu => k77 p11 hu
    let p13 := of_not_ne (fun hu => k353 p12 p10 hu a4 a6 a7 a8)
    let p14 := fun hu => k90 p13 hu
    let p15 := of_not_ne (fun hu => k33 hu p10 p14)
    let p16 := fun hu => k208 hu p15
    let p17 := fun hu => k218 hu p5
    let p18 := of_not_ne (fun hu => k25 p16 p17 hu)
    let p19 := fun hu => k216 p18 hu
    let p20 := of_not_ne (fun hu => k48 p9 hu p19)
    let p21 := fun hu => k213 p18 hu
    let p22 := of_not_ne (fun hu => k43 hu a2 p21)
    let p23 := fun hu => k141 hu p22
    k329 p20 p23 a3 a5
  have k356 : c 5 = 1 → c 47 = 1 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k184 hu a1
    let p1 := fun hu => k271 hu a1
    let p2 := of_not_ne (fun hu => k38 hu p1 a2)
    let p3 := fun hu => k268 p2 hu
    let p4 := fun hu => k295 hu
    let p5 := of_not_ne (fun hu => k40 p3 p4 hu)
    let p6 := fun hu => k182 hu p5
    let p7 := of_not_ne (fun hu => k19 hu p0 p6)
    let p8 := fun hu => k178 p7 hu
    let p9 := fun hu => k103 a0 hu
    let p10 := fun hu => k349 hu p9 p5
    let p11 := of_not_ne (fun hu => k27 p8 p10 hu)
    let p12 := fun hu => k241 p11 hu
    let p13 := fun hu => k121 hu p2
    let p14 := of_not_ne (fun hu => k354 hu p12 p10 p13 a2)
    let p15 := fun hu => k77 p14 hu
    let p16 := fun hu => k106 a0 hu
    let p17 := fun hu => k244 p11 hu
    let p18 := of_not_ne (fun hu => k45 hu p16 p17)
    let p19 := fun hu => k282 p18 hu
    let p20 := fun hu => k343 hu
    let p21 := of_not_ne (fun hu => k52 p19 hu p20)
    let p22 := fun hu => k173 hu p21
    let p23 := fun hu => k168 hu p11
    let p24 := of_not_ne (fun hu => k18 hu p22 p23)
    let p25 := fun hu => k124 hu p24
    let p26 := fun hu => k279 hu p21
    let p27 := fun hu => k291 hu
    let p28 := fun hu => k238 p11 hu
    let p29 := of_not_ne (fun hu => k41 p27 hu p28)
    let p30 := fun hu => k251 hu p29
    let p31 := fun hu => k236 p11 hu
    let p32 := fun hu => k355 hu p25 p26 p30 p12 p31 p10 p13 a2
    let p33 := fun hu => k80 p14 hu
    let p34 := fun hu => k350 hu p33 p25 p30 p12 p31 p10 p2 a2
    let p35 := of_not_ne (fun hu => k26 p32 hu p34)
    let p36 := fun hu => k224 p35 hu
    let p37 := fun hu => k333 p12 hu p36 p10 a2
    let p38 := fun hu => k351 hu p37 p25 p26 p30 p31
    let p39 := of_not_ne (fun hu => k353 p15 p38 hu p12 p10 p13 a2)
    let p40 := of_not_ne (fun hu => k39 p33 p36 hu)
    k92 p39 p40
  have k357 : c 24 = 2 → c 12 ≠ 2 → c 7 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k291 hu
    let p1 := fun hu => k238 a0 hu
    let p2 := of_not_ne (fun hu => k41 p0 hu p1)
    let p3 := fun hu => k251 hu p2
    let p4 := fun hu => k311 hu p3 a1
    let p5 := fun hu => k236 a0 hu
    let p6 := fun hu => k329 hu p4 p3 p5
    let p7 := fun hu => k241 a0 hu
    let p8 := fun hu => k29 hu a0
    let p9 := of_not_ne (fun hu => k354 hu p7 p8 a2 a3)
    let p10 := fun hu => k75 p9 hu
    let p11 := of_not_ne (fun hu => k15 p10 hu a1)
    let p12 := fun hu => k136 hu p11
    let p13 := of_not_ne (fun hu => k12 p4 p12 hu)
    let p14 := fun hu => k145 p13 hu
    let p15 := of_not_ne (fun hu => k48 hu p6 p14)
    let p16 := fun hu => k214 hu p15
    let p17 := fun hu => k160 p11 hu
    let p18 := fun hu => k337 a0 hu
    let p19 := of_not_ne (fun hu => k52 hu p17 p18)
    let p20 := fun hu => k278 hu p19
    let p21 := fun hu => k143 p13 hu
    let p22 := of_not_ne (fun hu => k43 p20 hu p21)
    let p23 := fun hu => k212 hu p22
    let p24 := of_not_ne (fun hu => k25 p16 p23 hu)
    let p25 := fun hu => k172 hu p19
    let p26 := fun hu => k168 hu a0
    let p27 := of_not_ne (fun hu => k18 p25 hu p26)
    let p28 := fun hu => k170 p27 hu
    let p29 := fun hu => k333 p7 hu p28 p8 a3
    let p30 := fun hu => k330 hu p6 p4 p21
    let p31 := of_not_ne (fun hu => k50 p29 p30 hu)
    k219 p24 p31
  have k358 : c 5 = 2 → c 47 = 1 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k150 hu a1
    let p1 := fun hu => k101 a0 hu
    let p2 := of_not_ne (fun hu => k13 hu p0 p1)
    let p3 := fun hu => k146 p2 hu
    let p4 := fun hu => k104 a0 hu
    let p5 := fun hu => k271 hu a1
    let p6 := of_not_ne (fun hu => k38 hu p5 a2)
    let p7 := fun hu => k121 hu p6
    let p8 := fun hu => k357 hu p4 p7 a2
    let p9 := of_not_ne (fun hu => k27 p3 hu p8)
    let p10 := fun hu => k243 p9 hu
    let p11 := fun hu => k107 a0 hu
    let p12 := of_not_ne (fun hu => k45 hu p10 p11)
    let p13 := fun hu => k282 p12 hu
    let p14 := fun hu => k268 p6 hu
    let p15 := fun hu => k295 hu
    let p16 := of_not_ne (fun hu => k40 p14 p15 hu)
    let p17 := of_not_ne (fun hu => k349 p9 hu p16)
    let p18 := fun hu => k160 p17 hu
    let p19 := fun hu => k343 hu
    k52 p13 p18 p19
  have k359 : c 47 = 1 → c 33 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k184 hu a0
    let p1 := fun hu => k271 hu a0
    let p2 := of_not_ne (fun hu => k38 hu p1 a1)
    let p3 := fun hu => k268 p2 hu
    let p4 := fun hu => k295 hu
    let p5 := of_not_ne (fun hu => k40 p3 p4 hu)
    let p6 := fun hu => k182 hu p5
    let p7 := of_not_ne (fun hu => k19 hu p0 p6)
    let p8 := fun hu => k178 p7 hu
    let p9 := fun hu => k290 hu
    let p10 := fun hu => k356 hu a0 a1
    let p11 := fun hu => k358 hu a0 a1
    let p12 := of_not_ne (fun hu => k7 hu p10 p11)
    let p13 := fun hu => k96 p12 hu
    let p14 := fun hu => k113 hu a0
    let p15 := of_not_ne (fun hu => k8 p13 p14 hu)
    let p16 := fun hu => k111 p15 hu
    let p17 := of_not_ne (fun hu => k30 p9 hu p16)
    let p18 := fun hu => k157 hu p17
    let p19 := fun hu => k349 hu p18 p5
    let p20 := fun hu => k99 p12 hu
    let p21 := fun hu => k150 hu a0
    let p22 := of_not_ne (fun hu => k13 p20 p21 hu)
    let p23 := fun hu => k148 p22 hu
    k27 p8 p19 p23
  have k360 : c 23 = 1 → c 34 ≠ 2 → c 46 ≠ 0 → c 0 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k224 a0 hu
    let p1 := of_not_ne (fun hu => k39 hu p0 a1)
    let p2 := fun hu => k56 hu p1
    let p3 := fun hu => k227 a0 hu
    let p4 := of_not_ne (fun hu => k50 a2 p3 hu)
    let p5 := fun hu => k60 hu p4
    k2 p2 a3 p5
  have k361 : c 8 = 0 → c 4 ≠ 1 → c 26 ≠ 2 → c 31 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k130 a0 hu
    let p2 := of_not_ne (fun hu => k36 p1 a3 hu)
    let p3 := fun hu => k265 p2 hu
    let p4 := of_not_ne (fun hu => k46 p0 hu p3)
    let p5 := fun hu => k247 hu p4
    let p6 := of_not_ne (fun hu => k31 hu p5 a2)
    let p7 := fun hu => k85 hu p6
    let p8 := fun hu => k127 a0 hu
    let p9 := fun hu => k253 hu p4
    let p10 := of_not_ne (fun hu => k33 p8 p9 hu)
    let p11 := fun hu => k90 hu p10
    k6 p7 a1 p11
  have k362 : c 24 = 1 → c 12 ≠ 2 → c 5 ≠ 1 → c 23 ≠ 2 → c 16 ≠ 0 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k295 hu
    let p1 := fun hu => k179 hu a0
    let p2 := of_not_ne (fun hu => k19 a4 p1 hu)
    let p3 := fun hu => k182 p2 hu
    let p4 := of_not_ne (fun hu => k40 hu p0 p3)
    let p5 := fun hu => k262 hu p4
    let p6 := fun hu => k230 a0 hu
    let p7 := of_not_ne (fun hu => k35 p5 p6 hu)
    let p8 := fun hu => k261 p7 hu
    let p9 := fun hu => k62 hu a0
    let p10 := fun hu => k299 hu
    let p11 := of_not_ne (fun hu => k3 hu p9 p10)
    let p12 := fun hu => k66 p11 hu
    let p13 := fun hu => k54 hu a0
    let p14 := fun hu => k360 hu p8 p12 p13
    let p15 := of_not_ne (fun hu => k26 hu p14 a3)
    let p16 := fun hu => k223 p15 hu
    let p17 := of_not_ne (fun hu => k39 p16 hu p8)
    let p18 := fun hu => k91 hu p17
    let p19 := fun hu => k193 hu p15
    let p20 := fun hu => k293 hu
    let p21 := of_not_ne (fun hu => k21 p19 p20 hu)
    let p22 := fun hu => k197 p21 hu
    let p23 := of_not_ne (fun hu => k50 p12 hu p22)
    let p24 := fun hu => k218 hu p23
    let p25 := fun hu => k147 hu a0
    let p26 := of_not_ne (fun hu => k13 a5 p25 hu)
    let p27 := fun hu => k101 hu p26
    let p28 := of_not_ne (fun hu => k7 hu a2 p27)
    let p29 := fun hu => k102 p28 hu
    let p30 := of_not_ne (fun hu => k15 p29 hu a1)
    let p31 := fun hu => k160 p30 hu
    let p32 := fun hu => k343 hu
    let p33 := of_not_ne (fun hu => k52 hu p31 p32)
    let p34 := fun hu => k278 hu p33
    let p35 := fun hu => k83 hu p4
    let p36 := fun hu => k76 hu p30
    let p37 := of_not_ne (fun hu => k5 p35 p36 hu)
    let p38 := fun hu => k79 p37 hu
    let p39 := fun hu => k233 a0 hu
    let p40 := fun hu => k361 hu p18 p38 p39
    let p41 := fun hu => k172 hu p33
    let p42 := fun hu => k167 hu a0
    let p43 := of_not_ne (fun hu => k18 p41 p42 hu)
    let p44 := fun hu => k126 hu p43
    let p45 := of_not_ne (fun hu => k11 p40 hu p44)
    let p46 := fun hu => k133 p45 hu
    let p47 := of_not_ne (fun hu => k43 p34 p46 hu)
    let p48 := fun hu => k213 hu p47
    let p49 := of_not_ne (fun hu => k25 hu p24 p48)
    let p50 := fun hu => k208 p49 hu
    let p51 := fun hu => k128 p45 hu
    let p52 := of_not_ne (fun hu => k33 p50 p51 hu)
    let p53 := fun hu => k90 hu p52
    let p54 := of_not_ne (fun hu => k6 hu p18 p53)
    let p55 := fun hu => k85 p54 hu
    let p56 := fun hu => k303 hu
    let p57 := fun hu => k254 p52 hu
    let p58 := of_not_ne (fun hu => k46 p56 hu p57)
    let p59 := fun hu => k247 hu p58
    k31 p55 p59 p38
  have k363 : c 34 = 1 → c 24 = 0 → c 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k224 hu a0
    let p1 := of_not_ne (fun hu => k26 hu p0 a2)
    let p2 := fun hu => k226 p1 hu
    let p3 := fun hu => k61 hu a1
    let p4 := fun hu => k299 hu
    let p5 := of_not_ne (fun hu => k3 p3 hu p4)
    let p6 := fun hu => k67 p5 hu
    let p7 := fun hu => k53 hu a1
    let p8 := fun hu => k57 hu a0
    let p9 := of_not_ne (fun hu => k2 p7 p8 hu)
    let p10 := fun hu => k60 p9 hu
    k50 p2 p6 p10
  have k364 : c 12 = 0 → c 41 ≠ 0 → c 5 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k159 a0 hu
    let p1 := fun hu => k343 hu
    let p2 := of_not_ne (fun hu => k52 p0 hu p1)
    let p3 := fun hu => k283 hu p2
    let p4 := fun hu => k102 hu a0
    let p5 := of_not_ne (fun hu => k7 p4 a2 hu)
    let p6 := fun hu => k107 p5 hu
    k45 a1 p3 p6
  have k365 : c 46 = 2 → c 39 ≠ 0 → c 9 ≠ 1 → c 44 ≠ 1 → c 12 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k293 hu
    let p1 := fun hu => k197 hu a0
    let p2 := of_not_ne (fun hu => k21 hu p0 p1)
    let p3 := fun hu => k193 p2 hu
    let p4 := of_not_ne (fun hu => k26 p3 hu a5)
    let p5 := fun hu => k221 p4 hu
    let p6 := fun hu => k311 hu p5 a4
    let p7 := of_not_ne (fun hu => k12 p6 a2 hu)
    let p8 := fun hu => k145 p7 hu
    let p9 := of_not_ne (fun hu => k48 hu a3 p8)
    let p10 := fun hu => k214 hu p9
    let p11 := fun hu => k143 p7 hu
    let p12 := of_not_ne (fun hu => k43 a1 hu p11)
    let p13 := fun hu => k212 hu p12
    let p14 := fun hu => k219 hu a0
    k25 p10 p13 p14
  have k366 : c 24 = 0 → c 47 = 0 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k242 a0 hu
    let p1 := fun hu => k112 hu a1
    let p2 := fun hu => k310 hu
    let p3 := fun hu => k270 hu a1
    let p4 := of_not_ne (fun hu => k38 p3 hu a2)
    let p5 := fun hu => k203 hu p4
    let p6 := of_not_ne (fun hu => k23 p2 p5 hu)
    let p7 := fun hu => k109 hu p6
    let p8 := of_not_ne (fun hu => k8 p1 hu p7)
    let p9 := fun hu => k97 hu p8
    let p10 := fun hu => k364 hu p0 p9
    let p11 := fun hu => k290 hu
    let p12 := fun hu => k110 p8 hu
    let p13 := of_not_ne (fun hu => k30 p11 p12 hu)
    let p14 := fun hu => k158 hu p13
    let p15 := of_not_ne (fun hu => k15 p10 hu p14)
    let p16 := fun hu => k160 p15 hu
    let p17 := fun hu => k28 a0 hu
    let p18 := fun hu => k341 p17 hu
    let p19 := of_not_ne (fun hu => k52 hu p16 p18)
    let p20 := fun hu => k278 hu p19
    let p21 := fun hu => k61 hu a0
    let p22 := fun hu => k299 hu
    let p23 := of_not_ne (fun hu => k3 p21 hu p22)
    let p24 := fun hu => k67 p23 hu
    let p25 := fun hu => k136 hu p15
    let p26 := fun hu => k64 p23 hu
    let p27 := fun hu => k202 p6 hu
    let p28 := fun hu => k365 hu p20 p25 p26 p14 p27
    let p29 := of_not_ne (fun hu => k50 hu p24 p28)
    let p30 := fun hu => k226 hu p29
    let p31 := of_not_ne (fun hu => k26 p30 hu p27)
    let p32 := fun hu => k221 p31 hu
    let p33 := fun hu => k311 hu p32 p14
    let p34 := of_not_ne (fun hu => k12 p33 p25 hu)
    let p35 := fun hu => k143 p34 hu
    let p36 := of_not_ne (fun hu => k43 p20 hu p35)
    let p37 := fun hu => k133 hu p36
    let p38 := fun hu => k232 a0 hu
    let p39 := fun hu => k303 hu
    let p40 := fun hu => k363 hu a0 p27
    let p41 := of_not_ne (fun hu => k333 hu p29 p40 p17 a2)
    let p42 := fun hu => k277 p41 hu
    let p43 := of_not_ne (fun hu => k46 p39 hu p42)
    let p44 := fun hu => k264 hu p43
    let p45 := of_not_ne (fun hu => k36 p38 p44 hu)
    let p46 := fun hu => k131 hu p45
    let p47 := of_not_ne (fun hu => k11 hu p37 p46)
    let p48 := fun hu => k127 p47 hu
    let p49 := fun hu => k253 hu p43
    let p50 := fun hu => k217 hu p29
    let p51 := fun hu => k212 hu p36
    let p52 := of_not_ne (fun hu => k25 p50 p51 hu)
    let p53 := fun hu => k210 p52 hu
    k33 p48 p49 p53
  have k367 : c 47 = 0 → c 33 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k366 hu a0 a1
    let p1 := fun hu => k290 hu
    let p2 := fun hu => k112 hu a0
    let p3 := fun hu => k310 hu
    let p4 := fun hu => k270 hu a0
    let p5 := of_not_ne (fun hu => k38 p4 hu a1)
    let p6 := fun hu => k203 hu p5
    let p7 := of_not_ne (fun hu => k23 p3 p6 hu)
    let p8 := fun hu => k109 hu p7
    let p9 := of_not_ne (fun hu => k8 p2 hu p8)
    let p10 := fun hu => k110 p9 hu
    let p11 := of_not_ne (fun hu => k30 p1 p10 hu)
    let p12 := fun hu => k158 hu p11
    let p13 := fun hu => k97 hu p9
    let p14 := fun hu => k202 p7 hu
    let p15 := fun hu => k183 hu a0
    let p16 := fun hu => k149 hu a0
    let p17 := fun hu => k362 hu p12 p13 p14 p15 p16
    let p18 := of_not_ne (fun hu => k27 p0 p17 hu)
    let p19 := fun hu => k241 p18 hu
    let p20 := fun hu => k122 hu p5
    let p21 := fun hu => k165 hu p7
    let p22 := of_not_ne (fun hu => k317 p19 p17 p20 hu p21)
    let p23 := of_not_ne (fun hu => k357 p18 p12 hu a1)
    k72 p22 p23
  have k368 : c 24 ≠ 1 → c 24 ≠ 0 → c 12 ≠ 2 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k310 hu
    let p1 := of_not_ne (fun hu => k27 a1 a0 hu)
    let p2 := of_not_ne (fun hu => k357 p1 a2 hu a3)
    let p3 := fun hu => k121 p2 hu
    let p4 := of_not_ne (fun hu => k38 p3 hu a3)
    let p5 := fun hu => k203 hu p4
    let p6 := fun hu => k118 p2 hu
    let p7 := fun hu => k241 p1 hu
    let p8 := fun hu => k10 p2 hu
    let p9 := of_not_ne (fun hu => k315 a0 p6 p7 p8 hu)
    let p10 := fun hu => k165 p9 hu
    k23 p0 p5 p10
  have k369 : c 24 = 1 → c 47 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k179 hu a0
    let p1 := fun hu => k185 hu a1
    let p2 := of_not_ne (fun hu => k19 hu p0 p1)
    let p3 := fun hu => k181 p2 hu
    let p4 := fun hu => k295 hu
    let p5 := of_not_ne (fun hu => k40 p3 p4 hu)
    let p6 := of_not_ne (fun hu => k349 a0 hu p5)
    let p7 := fun hu => k160 p6 hu
    let p8 := fun hu => k335 a1 hu
    let p9 := of_not_ne (fun hu => k52 hu p7 p8)
    let p10 := fun hu => k282 hu p9
    let p11 := fun hu => k243 a0 hu
    let p12 := fun hu => k147 hu a0
    let p13 := fun hu => k151 hu a1
    let p14 := of_not_ne (fun hu => k13 hu p12 p13)
    let p15 := fun hu => k99 hu p14
    let p16 := fun hu => k103 hu p6
    let p17 := of_not_ne (fun hu => k7 p15 p16 hu)
    let p18 := fun hu => k107 p17 hu
    k45 p10 p11 p18
  have k370 : c 36 = 2 → c 12 ≠ 2 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k367 hu a2
    let p1 := fun hu => k359 hu a2
    let p2 := of_not_ne (fun hu => k51 p0 p1 hu)
    let p3 := fun hu => k369 hu p2
    let p4 := of_not_ne (fun hu => k368 p3 hu a1 a2)
    let p5 := fun hu => k166 hu p4
    let p6 := fun hu => k242 p4 hu
    let p7 := fun hu => k146 hu p4
    let p8 := fun hu => k151 hu p2
    let p9 := of_not_ne (fun hu => k13 p7 hu p8)
    let p10 := fun hu => k100 hu p9
    let p11 := fun hu => k364 hu p6 p10
    let p12 := of_not_ne (fun hu => k15 p11 hu a1)
    let p13 := fun hu => k76 hu p12
    let p14 := fun hu => k84 hu a0
    let p15 := of_not_ne (fun hu => k5 hu p13 p14)
    let p16 := fun hu => k80 p15 hu
    let p17 := fun hu => k229 p4 hu
    let p18 := fun hu => k263 hu a0
    let p19 := of_not_ne (fun hu => k35 p17 hu p18)
    let p20 := fun hu => k260 p19 hu
    let p21 := of_not_ne (fun hu => k39 p16 p20 hu)
    let p22 := fun hu => k171 hu p21
    let p23 := of_not_ne (fun hu => k18 p5 hu p22)
    let p24 := fun hu => k125 hu p23
    let p25 := fun hu => k232 p4 hu
    let p26 := fun hu => k303 hu
    let p27 := fun hu => k61 hu p4
    let p28 := fun hu => k299 hu
    let p29 := of_not_ne (fun hu => k3 p27 hu p28)
    let p30 := fun hu => k67 p29 hu
    let p31 := fun hu => k160 p12 hu
    let p32 := fun hu => k343 hu
    let p33 := of_not_ne (fun hu => k52 hu p31 p32)
    let p34 := fun hu => k278 hu p33
    let p35 := fun hu => k136 hu p12
    let p36 := fun hu => k64 p29 hu
    let p37 := fun hu => k225 hu p21
    let p38 := fun hu => k365 hu p34 p35 p36 a1 p37
    let p39 := of_not_ne (fun hu => k50 hu p30 p38)
    let p40 := of_not_ne (fun hu => k333 hu p39 p20 p3 a2)
    let p41 := fun hu => k277 p40 hu
    let p42 := of_not_ne (fun hu => k46 p26 hu p41)
    let p43 := fun hu => k264 hu p42
    let p44 := of_not_ne (fun hu => k36 p25 p43 hu)
    let p45 := fun hu => k131 hu p44
    let p46 := of_not_ne (fun hu => k11 hu p24 p45)
    let p47 := fun hu => k127 p46 hu
    let p48 := fun hu => k93 hu p39
    let p49 := fun hu => k92 hu p21
    let p50 := of_not_ne (fun hu => k6 p48 hu p49)
    let p51 := fun hu => k89 p50 hu
    let p52 := fun hu => k217 hu p39
    let p53 := fun hu => k226 hu p39
    let p54 := of_not_ne (fun hu => k26 p53 hu p37)
    let p55 := fun hu => k221 p54 hu
    let p56 := fun hu => k311 hu p55 a1
    let p57 := of_not_ne (fun hu => k12 p56 p35 hu)
    let p58 := fun hu => k143 p57 hu
    let p59 := of_not_ne (fun hu => k43 p34 hu p58)
    let p60 := fun hu => k212 hu p59
    let p61 := of_not_ne (fun hu => k25 p52 p60 hu)
    let p62 := fun hu => k210 p61 hu
    k33 p47 p51 p62
  have k371 : c 12 ≠ 2 → c 33 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k367 hu a1
    let p1 := fun hu => k359 hu a1
    let p2 := of_not_ne (fun hu => k51 p0 p1 hu)
    let p3 := fun hu => k369 hu p2
    let p4 := of_not_ne (fun hu => k368 p3 hu a0 a1)
    let p5 := fun hu => k242 p4 hu
    let p6 := fun hu => k146 hu p4
    let p7 := fun hu => k151 hu p2
    let p8 := of_not_ne (fun hu => k13 p6 hu p7)
    let p9 := fun hu => k100 hu p8
    let p10 := fun hu => k364 hu p5 p9
    let p11 := of_not_ne (fun hu => k15 p10 hu a0)
    let p12 := fun hu => k160 p11 hu
    let p13 := fun hu => k343 hu
    let p14 := of_not_ne (fun hu => k52 hu p12 p13)
    let p15 := fun hu => k278 hu p14
    let p16 := fun hu => k310 hu
    let p17 := fun hu => k295 hu
    let p18 := fun hu => k370 hu a0 a1
    let p19 := of_not_ne (fun hu => k40 hu p17 p18)
    let p20 := fun hu => k268 hu p19
    let p21 := of_not_ne (fun hu => k38 p20 hu a1)
    let p22 := fun hu => k203 hu p21
    let p23 := of_not_ne (fun hu => k23 p16 p22 hu)
    let p24 := fun hu => k202 p23 hu
    let p25 := fun hu => k363 hu p4 p24
    let p26 := fun hu => k83 hu p19
    let p27 := fun hu => k76 hu p11
    let p28 := of_not_ne (fun hu => k5 p26 p27 hu)
    let p29 := fun hu => k82 p28 hu
    let p30 := of_not_ne (fun hu => k39 hu p25 p29)
    let p31 := fun hu => k223 hu p30
    let p32 := of_not_ne (fun hu => k26 p31 hu p24)
    let p33 := fun hu => k221 p32 hu
    let p34 := fun hu => k311 hu p33 a0
    let p35 := fun hu => k136 hu p11
    let p36 := of_not_ne (fun hu => k12 p34 p35 hu)
    let p37 := fun hu => k143 p36 hu
    let p38 := of_not_ne (fun hu => k43 p15 hu p37)
    let p39 := fun hu => k133 hu p38
    let p40 := fun hu => k232 p4 hu
    let p41 := fun hu => k303 hu
    let p42 := fun hu => k313 hu p26 a1
    let p43 := fun hu => k165 hu p23
    let p44 := of_not_ne (fun hu => k317 hu p3 p42 p26 p43)
    let p45 := fun hu => k277 p44 hu
    let p46 := of_not_ne (fun hu => k46 p41 hu p45)
    let p47 := fun hu => k264 hu p46
    let p48 := of_not_ne (fun hu => k36 p40 p47 hu)
    let p49 := fun hu => k131 hu p48
    let p50 := of_not_ne (fun hu => k11 hu p39 p49)
    let p51 := fun hu => k127 p50 hu
    let p52 := fun hu => k253 hu p46
    let p53 := fun hu => k61 hu p4
    let p54 := fun hu => k299 hu
    let p55 := of_not_ne (fun hu => k3 p53 hu p54)
    let p56 := fun hu => k67 p55 hu
    let p57 := fun hu => k64 p55 hu
    let p58 := fun hu => k365 hu p15 p35 p57 a0 p24
    let p59 := of_not_ne (fun hu => k50 hu p56 p58)
    let p60 := fun hu => k217 hu p59
    let p61 := fun hu => k212 hu p38
    let p62 := of_not_ne (fun hu => k25 p60 p61 hu)
    let p63 := fun hu => k210 p62 hu
    k33 p51 p52 p63
  have k372 : c 36 = 0 → c 33 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k367 hu a1
    let p1 := fun hu => k359 hu a1
    let p2 := of_not_ne (fun hu => k51 p0 p1 hu)
    let p3 := fun hu => k369 hu p2
    let p4 := fun hu => k83 hu a0
    let p5 := fun hu => k313 hu p4 a1
    let p6 := fun hu => k310 hu
    let p7 := fun hu => k268 hu a0
    let p8 := of_not_ne (fun hu => k38 p7 hu a1)
    let p9 := fun hu => k203 hu p8
    let p10 := of_not_ne (fun hu => k23 p6 p9 hu)
    let p11 := fun hu => k165 hu p10
    let p12 := of_not_ne (fun hu => k317 hu p3 p5 p4 p11)
    let p13 := fun hu => k241 hu p12
    let p14 := of_not_ne (fun hu => k27 hu p3 p13)
    let p15 := fun hu => k146 hu p14
    let p16 := fun hu => k290 hu
    let p17 := of_not_ne (fun hu => k371 hu a1)
    let p18 := fun hu => k158 p17 hu
    let p19 := of_not_ne (fun hu => k30 p16 hu p18)
    let p20 := fun hu => k110 hu p19
    let p21 := fun hu => k114 hu p2
    let p22 := of_not_ne (fun hu => k8 hu p20 p21)
    let p23 := fun hu => k96 hu p22
    let p24 := fun hu => k104 hu p17
    let p25 := of_not_ne (fun hu => k7 p23 hu p24)
    let p26 := fun hu => k100 p25 hu
    let p27 := fun hu => k151 hu p2
    k13 p15 p26 p27
  have k373 : c 3 ≠ 0 → c 33 ≠ 2 → c 24 ≠ 1 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k310 hu
    let p1 := fun hu => k313 hu a0 a1
    let p2 := of_not_ne (fun hu => k317 a3 a2 p1 a0 hu)
    let p3 := fun hu => k165 p2 hu
    let p4 := of_not_ne (fun hu => k23 p0 hu p3)
    let p5 := of_not_ne (fun hu => k354 a0 a3 a2 hu a1)
    let p6 := fun hu => k121 p5 hu
    let p7 := of_not_ne (fun hu => k38 p6 hu a1)
    k203 p4 p7
  have k374 : c 20 = 1 → c 33 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k108 hu a0
    let p1 := fun hu => k367 hu a1
    let p2 := fun hu => k359 hu a1
    let p3 := of_not_ne (fun hu => k51 p1 p2 hu)
    let p4 := fun hu => k114 hu p3
    let p5 := of_not_ne (fun hu => k8 hu p0 p4)
    let p6 := fun hu => k96 hu p5
    let p7 := of_not_ne (fun hu => k371 hu a1)
    let p8 := fun hu => k104 hu p7
    let p9 := of_not_ne (fun hu => k7 p6 hu p8)
    let p10 := fun hu => k106 p9 hu
    let p11 := fun hu => k100 p9 hu
    let p12 := fun hu => k151 hu p3
    let p13 := of_not_ne (fun hu => k13 hu p11 p12)
    let p14 := fun hu => k146 p13 hu
    let p15 := fun hu => k16 hu p7
    let p16 := fun hu => k372 hu a1
    let p17 := fun hu => k295 hu
    let p18 := of_not_ne (fun hu => k40 p16 p17 hu)
    let p19 := fun hu => k349 hu p15 p18
    let p20 := of_not_ne (fun hu => k27 p14 p19 hu)
    let p21 := fun hu => k244 p20 hu
    let p22 := of_not_ne (fun hu => k45 hu p10 p21)
    let p23 := fun hu => k282 p22 hu
    let p24 := fun hu => k343 hu
    let p25 := of_not_ne (fun hu => k52 p23 hu p24)
    let p26 := fun hu => k173 hu p25
    let p27 := fun hu => k168 hu p20
    let p28 := of_not_ne (fun hu => k18 hu p26 p27)
    let p29 := fun hu => k124 hu p28
    let p30 := fun hu => k279 hu p25
    let p31 := fun hu => k290 hu
    let p32 := fun hu => k158 p7 hu
    let p33 := of_not_ne (fun hu => k30 p31 hu p32)
    let p34 := fun hu => k245 p33 hu
    let p35 := fun hu => k241 p20 hu
    let p36 := fun hu => k236 p20 hu
    let p37 := fun hu => k203 a0 hu
    let p38 := of_not_ne (fun hu => k38 hu p37 a1)
    let p39 := fun hu => k121 hu p38
    let p40 := fun hu => k355 hu p29 p30 p34 p35 p36 p19 p39 a1
    let p41 := fun hu => k201 a0 hu
    let p42 := of_not_ne (fun hu => k373 hu a1 p19 p35)
    let p43 := fun hu => k80 p42 hu
    let p44 := fun hu => k350 hu p43 p29 p34 p35 p36 p19 p38 a1
    k26 p40 p41 p44
  have k375 : c 33 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k290 hu
    let p2 := of_not_ne (fun hu => k371 hu a0)
    let p3 := fun hu => k158 p2 hu
    let p4 := of_not_ne (fun hu => k30 p1 hu p3)
    let p5 := fun hu => k110 hu p4
    let p6 := fun hu => k310 hu
    let p7 := fun hu => k374 hu a0
    let p8 := of_not_ne (fun hu => k23 p6 p7 hu)
    let p9 := fun hu => k109 hu p8
    let p10 := of_not_ne (fun hu => k8 hu p5 p9)
    let p11 := fun hu => k96 hu p10
    let p12 := fun hu => k104 hu p2
    let p13 := of_not_ne (fun hu => k7 p11 hu p12)
    let p14 := fun hu => k100 p13 hu
    let p15 := fun hu => k367 hu a0
    let p16 := fun hu => k359 hu a0
    let p17 := of_not_ne (fun hu => k51 p15 p16 hu)
    let p18 := fun hu => k151 hu p17
    let p19 := of_not_ne (fun hu => k13 hu p14 p18)
    let p20 := fun hu => k146 p19 hu
    let p21 := fun hu => k16 hu p2
    let p22 := fun hu => k372 hu a0
    let p23 := fun hu => k295 hu
    let p24 := of_not_ne (fun hu => k40 p22 p23 hu)
    let p25 := fun hu => k349 hu p21 p24
    let p26 := of_not_ne (fun hu => k27 p20 p25 hu)
    let p27 := fun hu => k241 p26 hu
    let p28 := fun hu => k165 hu p8
    let p29 := fun hu => k320 hu p27 p25 p28 a0
    let p30 := of_not_ne (fun hu => k46 p0 p29 hu)
    let p31 := of_not_ne (fun hu => k332 hu p27 p28 p25 a0)
    let p32 := fun hu => k77 p31 hu
    let p33 := fun hu => k106 p13 hu
    let p34 := fun hu => k244 p26 hu
    let p35 := of_not_ne (fun hu => k45 hu p33 p34)
    let p36 := fun hu => k282 p35 hu
    let p37 := fun hu => k343 hu
    let p38 := of_not_ne (fun hu => k52 p36 hu p37)
    let p39 := fun hu => k173 hu p38
    let p40 := fun hu => k168 hu p26
    let p41 := of_not_ne (fun hu => k18 hu p39 p40)
    let p42 := fun hu => k124 hu p41
    let p43 := fun hu => k279 hu p38
    let p44 := fun hu => k245 p4 hu
    let p45 := fun hu => k236 p26 hu
    let p46 := fun hu => k72 p31 hu
    let p47 := fun hu => k355 hu p42 p43 p44 p27 p45 p25 p46 a0
    let p48 := fun hu => k202 p8 hu
    let p49 := of_not_ne (fun hu => k26 p47 hu p48)
    let p50 := fun hu => k224 p49 hu
    let p51 := fun hu => k333 p27 hu p50 p25 a0
    let p52 := fun hu => k351 hu p51 p42 p43 p44 p45
    let p53 := of_not_ne (fun hu => k352 p30 p32 p52 hu)
    let p54 := fun hu => k80 p31 hu
    let p55 := of_not_ne (fun hu => k39 p54 p50 hu)
    k92 p53 p55
  have k376 : c 7 = 2 → False := fun a0 =>
    let p0 := fun hu => k123 a0 hu
    k375 p0
  have k377 : c 20 = 2 → False := fun a0 =>
    let p0 := fun hu => k204 a0 hu
    k375 p0
  have k378 : c 36 = 2 → False := fun a0 =>
    let p0 := fun hu => k269 hu a0
    k375 p0
  have k379 : c 47 = 2 → False := fun a0 =>
    let p0 := fun hu => k272 hu a0
    k375 p0
  have k380 : c 20 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k310 hu
    let p1 := fun hu => k377 hu
    k23 p0 a0 p1
  have k381 : c 36 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k295 hu
    let p1 := fun hu => k378 hu
    k40 a0 p0 p1
  have k382 : c 6 = 1 → False := fun a0 =>
    let p0 := fun hu => k108 a0 hu
    k380 p0
  have k383 : c 13 = 1 → False := fun a0 =>
    let p0 := fun hu => k164 a0 hu
    k380 p0
  have k384 : c 23 = 1 → False := fun a0 =>
    let p0 := fun hu => k201 hu a0
    k380 p0
  have k385 : c 3 = 0 → False := fun a0 =>
    let p0 := fun hu => k83 a0 hu
    k381 p0
  have k386 : c 16 = 0 → False := fun a0 =>
    let p0 := fun hu => k181 a0 hu
    k381 p0
  have k387 : c 30 = 0 → False := fun a0 =>
    let p0 := fun hu => k262 a0 hu
    k381 p0
  have k388 : c 23 = 0 → c 24 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k385 hu
    let p2 := fun hu => k223 a0 hu
    let p3 := fun hu => k387 hu
    let p4 := fun hu => k226 a0 hu
    let p5 := fun hu => k193 hu a0
    let p6 := fun hu => k293 hu
    let p7 := of_not_ne (fun hu => k21 p5 p6 hu)
    let p8 := fun hu => k197 p7 hu
    let p9 := of_not_ne (fun hu => k50 p4 hu p8)
    let p10 := fun hu => k67 hu p9
    let p11 := fun hu => k299 hu
    let p12 := of_not_ne (fun hu => k3 hu p10 p11)
    let p13 := fun hu => k61 p12 hu
    let p14 := of_not_ne (fun hu => k27 p13 a1 hu)
    let p15 := fun hu => k231 p14 hu
    let p16 := of_not_ne (fun hu => k35 p3 hu p15)
    let p17 := fun hu => k260 p16 hu
    let p18 := of_not_ne (fun hu => k39 p2 p17 hu)
    let p19 := fun hu => k82 hu p18
    let p20 := of_not_ne (fun hu => k5 p1 hu p19)
    let p21 := fun hu => k94 hu p9
    let p22 := of_not_ne (fun hu => k325 p20 hu p21 p2)
    let p23 := fun hu => k248 p22 hu
    let p24 := of_not_ne (fun hu => k46 p0 hu p23)
    let p25 := fun hu => k264 hu p24
    let p26 := fun hu => k234 p14 hu
    let p27 := of_not_ne (fun hu => k36 hu p25 p26)
    let p28 := fun hu => k130 hu p27
    let p29 := fun hu => k92 hu p18
    let p30 := of_not_ne (fun hu => k6 hu p21 p29)
    let p31 := fun hu => k88 p30 hu
    let p32 := fun hu => k253 hu p24
    let p33 := of_not_ne (fun hu => k33 p31 p32 hu)
    let p34 := fun hu => k129 hu p33
    let p35 := of_not_ne (fun hu => k11 p28 hu p34)
    let p36 := fun hu => k386 hu
    let p37 := fun hu => k180 hu p14
    let p38 := of_not_ne (fun hu => k19 p36 hu p37)
    let p39 := fun hu => k184 p38 hu
    let p40 := fun hu => k379 hu
    let p41 := of_not_ne (fun hu => k51 hu p39 p40)
    let p42 := fun hu => k149 hu p41
    let p43 := fun hu => k148 hu p14
    let p44 := of_not_ne (fun hu => k13 p42 hu p43)
    let p45 := fun hu => k100 hu p44
    let p46 := fun hu => k112 hu p41
    let p47 := fun hu => k382 hu
    let p48 := of_not_ne (fun hu => k8 p46 p47 hu)
    let p49 := fun hu => k98 hu p48
    let p50 := of_not_ne (fun hu => k7 hu p45 p49)
    let p51 := fun hu => k105 p50 hu
    let p52 := fun hu => k244 p14 hu
    let p53 := of_not_ne (fun hu => k45 p51 hu p52)
    let p54 := fun hu => k283 p53 hu
    let p55 := fun hu => k341 a1 hu
    let p56 := of_not_ne (fun hu => k52 hu p54 p55)
    let p57 := fun hu => k172 hu p56
    let p58 := fun hu => k168 hu p14
    let p59 := of_not_ne (fun hu => k18 p57 hu p58)
    k125 p35 p59
  have k389 : c 24 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k293 hu
    let p1 := fun hu => k388 hu a0
    let p2 := fun hu => k384 hu
    let p3 := of_not_ne (fun hu => k26 p1 p2 hu)
    let p4 := fun hu => k194 hu p3
    let p5 := of_not_ne (fun hu => k21 hu p0 p4)
    let p6 := fun hu => k196 p5 hu
    let p7 := fun hu => k228 p3 hu
    let p8 := of_not_ne (fun hu => k50 p6 hu p7)
    let p9 := fun hu => k59 hu p8
    let p10 := fun hu => k67 hu p8
    let p11 := fun hu => k299 hu
    let p12 := of_not_ne (fun hu => k3 hu p10 p11)
    let p13 := fun hu => k61 p12 hu
    let p14 := of_not_ne (fun hu => k27 p13 a0 hu)
    let p15 := fun hu => k55 hu p14
    let p16 := of_not_ne (fun hu => k2 hu p9 p15)
    let p17 := fun hu => k56 p16 hu
    let p18 := fun hu => k387 hu
    let p19 := fun hu => k231 p14 hu
    let p20 := of_not_ne (fun hu => k35 p18 hu p19)
    let p21 := fun hu => k260 p20 hu
    let p22 := fun hu => k225 p3 hu
    k39 p17 p21 p22
  have k390 : c 11 = 1 → False := fun a0 =>
    let p0 := fun hu => k155 a0 hu
    k389 p0
  have k391 : c 19 = 1 → False := fun a0 =>
    let p0 := fun hu => k199 a0 hu
    k389 p0
  have k392 : c 38 = 1 → False := fun a0 =>
    let p0 := fun hu => k240 hu a0
    k389 p0
  have k393 : c 11 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k289 hu
    let p1 := fun hu => k390 hu
    k14 p0 p1 a0
  have k394 : c 13 = 2 → False := fun a0 =>
    let p0 := fun hu => k153 hu a0
    k393 p0
  have k395 : c 13 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k383 hu
    let p1 := fun hu => k394 hu
    k17 a0 p0 p1
  have k396 : c 7 = 0 → False := fun a0 =>
    let p0 := fun hu => k115 a0 hu
    k395 p0
  have k397 : c 19 = 0 → False := fun a0 =>
    let p0 := fun hu => k162 hu a0
    k395 p0
  have k398 : c 7 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k396 hu
    let p1 := fun hu => k376 hu
    k9 p0 a0 p1
  have k399 : c 19 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k397 hu
    let p1 := fun hu => k391 hu
    k22 p0 p1 a0
  have k400 : c 3 = 1 → False := fun a0 =>
    let p0 := fun hu => k73 a0 hu
    k398 p0
  have k401 : c 17 = 1 → False := fun a0 =>
    let p0 := fun hu => k119 hu a0
    k398 p0
  have k402 : c 17 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k401 hu
    let p1 := of_not_ne (fun hu => k20 a0 p0 hu)
    let p2 := of_not_ne (fun hu => k399 hu)
    k187 p1 p2
  have k403 : c 3 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k385 hu
    let p1 := fun hu => k400 hu
    k5 p0 p1 a0
  have k404 : c 26 = 0 → False := fun a0 =>
    let p0 := fun hu => k188 hu a0
    k402 p0
  have k405 : c 38 = 0 → False := fun a0 =>
    let p0 := fun hu => k191 hu a0
    k402 p0
  have k406 : c 26 = 2 → False := fun a0 =>
    let p0 := fun hu => k79 hu a0
    k403 p0
  have k407 : c 38 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k405 hu
    let p1 := fun hu => k392 hu
    k42 p0 p1 a0
  have k408 : c 26 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k404 hu
    let p1 := fun hu => k406 hu
    k31 p0 a0 p1
  have k409 : c 42 = 2 → False := fun a0 =>
    let p0 := fun hu => k277 hu a0
    k407 p0
  have k410 : c 42 = 1 → False := fun a0 =>
    let p0 := fun hu => k247 hu a0
    k408 p0
  have k411 : False := 
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k410 hu
    let p2 := fun hu => k409 hu
    k46 p0 p1 p2
  exact k411
