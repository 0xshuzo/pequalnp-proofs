import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27594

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

end PEqualNP.Outside.L_lib_27594

open PEqualNP.Outside.L_lib_27594 in
theorem PEqualNP.Outside.L_lib_27594 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 20), (0, 45), (0, 46), (1, 13), (1, 15), (1, 34), (1, 38), (2, 18), (2, 25), (2, 28), (2, 43), (3, 5), (3, 7), (3, 10), (3, 22), (3, 35), (4, 12), (4, 18), (4, 37), (4, 41), (5, 8), (5, 23), (5, 30), (6, 14), (6, 36), (6, 48), (7, 30), (7, 46), (8, 20), (8, 46), (9, 17), (9, 30), (9, 46), (10, 35), (10, 36), (11, 19), (11, 21), (11, 48), (12, 25), (12, 28), (12, 42), (13, 36), (13, 48), (14, 16), (14, 35), (14, 37), (15, 28), (15, 36), (15, 43), (16, 21), (16, 48), (17, 20), (17, 26), (17, 45), (18, 24), (18, 42), (19, 34), (19, 38), (19, 44), (20, 30), (20, 48), (21, 37), (21, 44), (22, 23), (22, 31), (22, 41), (23, 46), (24, 25), (24, 37), (24, 44), (25, 27), (26, 32), (26, 46), (27, 34), (27, 42), (27, 44), (28, 35), (29, 31), (29, 40), (29, 41), (29, 47), (31, 46), (32, 40), (32, 45), (32, 47), (33, 45), (33, 46), (33, 47), (34, 43), (35, 36), (35, 46), (38, 48), (39, 41), (39, 46), (39, 47), (40, 46), (42, 43)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 10) (col0 35) (col0 n)
  have h : ∀ e ∈ [(0, 20), (0, 45), (0, 46), (1, 13), (1, 15), (1, 34), (1, 38), (2, 18), (2, 25), (2, 28), (2, 43), (3, 5), (3, 7), (3, 10), (3, 22), (3, 35), (4, 12), (4, 18), (4, 37), (4, 41), (5, 8), (5, 23), (5, 30), (6, 14), (6, 36), (6, 48), (7, 30), (7, 46), (8, 20), (8, 46), (9, 17), (9, 30), (9, 46), (10, 35), (10, 36), (11, 19), (11, 21), (11, 48), (12, 25), (12, 28), (12, 42), (13, 36), (13, 48), (14, 16), (14, 35), (14, 37), (15, 28), (15, 36), (15, 43), (16, 21), (16, 48), (17, 20), (17, 26), (17, 45), (18, 24), (18, 42), (19, 34), (19, 38), (19, 44), (20, 30), (20, 48), (21, 37), (21, 44), (22, 23), (22, 31), (22, 41), (23, 46), (24, 25), (24, 37), (24, 44), (25, 27), (26, 32), (26, 46), (27, 34), (27, 42), (27, 44), (28, 35), (29, 31), (29, 40), (29, 41), (29, 47), (31, 46), (32, 40), (32, 45), (32, 47), (33, 45), (33, 46), (33, 47), (34, 43), (35, 36), (35, 46), (38, 48), (39, 41), (39, 46), (39, 47), (40, 46), (42, 43)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 10) (col0 35) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 10 = 0 := perm_left (col0 10) (col0 35)
  have cv0 : c 35 = 1 := perm_right (col0 10) (col0 35) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e96 := (peel h).1
  have k0 : c 10 ≠ 0 → False := fun h => h cu0
  have k1 : c 35 ≠ 1 → False := fun h => h cv0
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
  have k25 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k26 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k27 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k28 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k29 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k30 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k31 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k32 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k33 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k34 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k35 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k36 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k37 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k38 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k39 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k40 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k41 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k42 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k43 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k44 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k45 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k46 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k47 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k48 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k49 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k50 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k51 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k52 : c 0 = 0 → c 20 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k53 : c 0 = 1 → c 20 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k54 : c 0 = 0 → c 45 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k55 : c 0 = 1 → c 45 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k56 : c 0 = 2 → c 45 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k57 : c 0 = 0 → c 46 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k58 : c 0 = 2 → c 46 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k59 : c 1 = 0 → c 13 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k60 : c 1 = 1 → c 13 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k61 : c 1 = 0 → c 15 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k62 : c 1 = 1 → c 15 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k63 : c 1 = 0 → c 34 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k64 : c 1 = 1 → c 34 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k65 : c 1 = 2 → c 34 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k66 : c 1 = 0 → c 38 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k67 : c 1 = 1 → c 38 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k68 : c 1 = 2 → c 38 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k69 : c 2 = 0 → c 18 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k70 : c 2 = 1 → c 18 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k71 : c 2 = 2 → c 18 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k72 : c 2 = 0 → c 25 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k73 : c 2 = 1 → c 25 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k74 : c 2 = 2 → c 25 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k75 : c 2 = 0 → c 28 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k76 : c 2 = 2 → c 28 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k77 : c 2 = 0 → c 43 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k78 : c 2 = 1 → c 43 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k79 : c 2 = 2 → c 43 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k80 : c 3 = 2 → c 5 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k81 : c 3 = 2 → c 7 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k82 : c 3 = 0 → c 10 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k83 : c 3 = 2 → c 22 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k84 : c 3 = 1 → c 35 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k85 : c 4 = 0 → c 12 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k86 : c 4 = 2 → c 12 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k87 : c 4 = 0 → c 18 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k88 : c 4 = 2 → c 18 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k89 : c 4 = 0 → c 37 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k90 : c 4 = 2 → c 37 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k91 : c 4 = 1 → c 41 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k92 : c 5 = 0 → c 8 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k93 : c 5 = 1 → c 8 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k94 : c 5 = 0 → c 23 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k95 : c 5 = 1 → c 23 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k96 : c 5 = 0 → c 30 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k97 : c 5 = 1 → c 30 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k98 : c 6 = 0 → c 14 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k99 : c 6 = 2 → c 36 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k100 : c 6 = 1 → c 48 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k101 : c 7 = 1 → c 30 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k102 : c 7 = 0 → c 46 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k103 : c 8 = 0 → c 20 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k104 : c 8 = 1 → c 20 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k105 : c 8 = 2 → c 20 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k106 : c 8 = 0 → c 46 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k107 : c 8 = 2 → c 46 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k108 : c 9 = 0 → c 17 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k109 : c 9 = 1 → c 17 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k110 : c 9 = 0 → c 30 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k111 : c 9 = 1 → c 30 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k112 : c 9 = 2 → c 30 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k113 : c 9 = 0 → c 46 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k114 : c 9 = 2 → c 46 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k115 : c 10 = 0 → c 36 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k116 : c 11 = 0 → c 19 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k117 : c 11 = 1 → c 19 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k118 : c 11 = 2 → c 19 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k119 : c 11 = 0 → c 21 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k120 : c 11 = 1 → c 21 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k121 : c 11 = 2 → c 21 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k122 : c 11 = 0 → c 48 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k123 : c 11 = 1 → c 48 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k124 : c 11 = 2 → c 48 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k125 : c 12 = 0 → c 25 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k126 : c 12 = 1 → c 25 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k127 : c 12 = 2 → c 25 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k128 : c 12 = 0 → c 28 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k129 : c 12 = 2 → c 28 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k130 : c 12 = 0 → c 42 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k131 : c 12 = 1 → c 42 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k132 : c 12 = 2 → c 42 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k133 : c 13 = 2 → c 36 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k134 : c 13 = 0 → c 48 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k135 : c 13 = 1 → c 48 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k136 : c 14 = 0 → c 16 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k137 : c 14 = 2 → c 16 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k138 : c 14 = 1 → c 35 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k139 : c 14 = 0 → c 37 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k140 : c 14 = 2 → c 37 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k141 : c 15 = 0 → c 28 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k142 : c 15 = 2 → c 36 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k143 : c 15 = 0 → c 43 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k144 : c 15 = 1 → c 43 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k145 : c 16 = 0 → c 21 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k146 : c 16 = 1 → c 21 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k147 : c 16 = 0 → c 48 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k148 : c 16 = 1 → c 48 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k149 : c 16 = 2 → c 48 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k150 : c 17 = 0 → c 20 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k151 : c 17 = 1 → c 20 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k152 : c 17 = 2 → c 20 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k153 : c 17 = 0 → c 26 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k154 : c 17 = 1 → c 26 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k155 : c 17 = 2 → c 26 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k156 : c 17 = 0 → c 45 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k157 : c 17 = 1 → c 45 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k158 : c 17 = 2 → c 45 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k159 : c 18 = 0 → c 24 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k160 : c 18 = 1 → c 24 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k161 : c 18 = 2 → c 24 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k162 : c 18 = 0 → c 42 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k163 : c 18 = 1 → c 42 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k164 : c 18 = 2 → c 42 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k165 : c 19 = 0 → c 34 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k166 : c 19 = 1 → c 34 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k167 : c 19 = 2 → c 34 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k168 : c 19 = 0 → c 38 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k169 : c 19 = 1 → c 38 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k170 : c 19 = 0 → c 44 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k171 : c 19 = 1 → c 44 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k172 : c 19 = 2 → c 44 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k173 : c 20 = 0 → c 30 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k174 : c 20 = 2 → c 30 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k175 : c 20 = 1 → c 48 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k176 : c 20 = 2 → c 48 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k177 : c 21 = 0 → c 37 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k178 : c 21 = 1 → c 37 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k179 : c 21 = 2 → c 37 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k180 : c 21 = 0 → c 44 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k181 : c 21 = 1 → c 44 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k182 : c 21 = 2 → c 44 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k183 : c 22 = 0 → c 23 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k184 : c 22 = 1 → c 23 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k185 : c 22 = 0 → c 31 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k186 : c 22 = 1 → c 31 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k187 : c 22 = 0 → c 41 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k188 : c 22 = 1 → c 41 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k189 : c 23 = 2 → c 46 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k190 : c 24 = 0 → c 25 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k191 : c 24 = 1 → c 25 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k192 : c 24 = 2 → c 25 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k193 : c 24 = 0 → c 37 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k194 : c 24 = 1 → c 37 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k195 : c 24 = 2 → c 37 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k196 : c 24 = 0 → c 44 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k197 : c 24 = 1 → c 44 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k198 : c 24 = 2 → c 44 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k199 : c 25 = 0 → c 27 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k200 : c 25 = 1 → c 27 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k201 : c 25 = 2 → c 27 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k202 : c 26 = 0 → c 32 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k203 : c 26 = 1 → c 32 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k204 : c 26 = 0 → c 46 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k205 : c 26 = 2 → c 46 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k206 : c 27 = 0 → c 34 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k207 : c 27 = 1 → c 34 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k208 : c 27 = 2 → c 34 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k209 : c 27 = 0 → c 42 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k210 : c 27 = 1 → c 42 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k211 : c 27 = 2 → c 42 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k212 : c 27 = 0 → c 44 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k213 : c 27 = 1 → c 44 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k214 : c 27 = 2 → c 44 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k215 : c 28 = 1 → c 35 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k216 : c 29 = 0 → c 31 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k217 : c 29 = 1 → c 31 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k218 : c 29 = 2 → c 31 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k219 : c 29 = 0 → c 40 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k220 : c 29 = 1 → c 40 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k221 : c 29 = 0 → c 41 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k222 : c 29 = 1 → c 41 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k223 : c 29 = 2 → c 41 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k224 : c 29 = 0 → c 47 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k225 : c 29 = 1 → c 47 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k226 : c 29 = 2 → c 47 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k227 : c 31 = 0 → c 46 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k228 : c 31 = 2 → c 46 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k229 : c 32 = 0 → c 40 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k230 : c 32 = 1 → c 40 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k231 : c 32 = 2 → c 40 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k232 : c 32 = 0 → c 45 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k233 : c 32 = 1 → c 45 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k234 : c 32 = 2 → c 45 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k235 : c 32 = 0 → c 47 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k236 : c 32 = 1 → c 47 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k237 : c 32 = 2 → c 47 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k238 : c 33 = 0 → c 45 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k239 : c 33 = 1 → c 45 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k240 : c 33 = 0 → c 46 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k241 : c 33 = 2 → c 46 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k242 : c 33 = 0 → c 47 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k243 : c 33 = 1 → c 47 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k244 : c 33 = 2 → c 47 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k245 : c 34 = 0 → c 43 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k246 : c 34 = 1 → c 43 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k247 : c 34 = 2 → c 43 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k248 : c 35 = 1 → c 36 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k249 : c 35 = 1 → c 46 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k250 : c 38 = 0 → c 48 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k251 : c 38 = 1 → c 48 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k252 : c 38 = 2 → c 48 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k253 : c 39 = 0 → c 41 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k254 : c 39 = 1 → c 41 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k255 : c 39 = 2 → c 41 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k256 : c 39 = 0 → c 46 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k257 : c 39 = 2 → c 46 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k258 : c 39 = 0 → c 47 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k259 : c 39 = 1 → c 47 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k260 : c 40 = 0 → c 46 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k261 : c 40 = 2 → c 46 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k262 : c 42 = 0 → c 43 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k263 : c 42 = 1 → c 43 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k264 : c 42 = 2 → c 43 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k265 : c 3 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k82 a0 p0
  have k266 : c 3 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k84 a0 p0
  have k267 : c 3 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k265 hu
    let p1 := fun hu => k266 hu
    k6 p0 p1 a0
  have k268 : c 5 = 2 → False := fun a0 =>
    let p0 := fun hu => k80 hu a0
    k267 p0
  have k269 : c 7 = 2 → False := fun a0 =>
    let p0 := fun hu => k81 hu a0
    k267 p0
  have k270 : c 22 = 2 → False := fun a0 =>
    let p0 := fun hu => k83 hu a0
    k267 p0
  have k271 : c 36 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k115 p0 a0
  have k272 : c 14 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k138 a0 p0
  have k273 : c 28 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k215 a0 p0
  have k274 : c 36 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k248 p0 a0
  have k275 : c 36 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k271 hu
    let p1 := fun hu => k274 hu
    k38 p0 p1 a0
  have k276 : c 6 = 2 → False := fun a0 =>
    let p0 := fun hu => k99 a0 hu
    k275 p0
  have k277 : c 13 = 2 → False := fun a0 =>
    let p0 := fun hu => k133 a0 hu
    k275 p0
  have k278 : c 15 = 2 → False := fun a0 =>
    let p0 := fun hu => k142 a0 hu
    k275 p0
  have k279 : c 46 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k249 p0 a0
  have k280 : c 40 = 1 → c 17 ≠ 2 → c 46 = 2 → c 47 = 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k220 hu a0
    let p1 := fun hu => k226 hu a3
    let p2 := of_not_ne (fun hu => k32 hu p0 p1)
    let p3 := fun hu => k216 p2 hu
    let p4 := fun hu => k228 hu a2
    let p5 := of_not_ne (fun hu => k34 p3 hu p4)
    let p6 := fun hu => k186 hu p5
    let p7 := fun hu => k270 hu
    let p8 := of_not_ne (fun hu => k24 hu p6 p7)
    let p9 := fun hu => k183 p8 hu
    let p10 := fun hu => k189 hu a2
    let p11 := of_not_ne (fun hu => k25 p9 hu p10)
    let p12 := fun hu => k95 hu p11
    let p13 := fun hu => k268 hu
    let p14 := of_not_ne (fun hu => k8 hu p12 p13)
    let p15 := fun hu => k230 hu a0
    let p16 := fun hu => k237 hu a3
    let p17 := of_not_ne (fun hu => k35 hu p15 p16)
    let p18 := fun hu => k202 hu p17
    let p19 := fun hu => k205 hu a2
    let p20 := of_not_ne (fun hu => k28 p18 hu p19)
    let p21 := fun hu => k154 hu p20
    let p22 := of_not_ne (fun hu => k19 hu p21 a1)
    let p23 := fun hu => k150 p22 hu
    let p24 := of_not_ne (fun hu => k22 p23 hu a4)
    let p25 := fun hu => k104 hu p24
    let p26 := fun hu => k107 hu a2
    let p27 := of_not_ne (fun hu => k11 hu p25 p26)
    k92 p14 p27
  have k281 : c 17 ≠ 2 → c 46 = 2 → c 47 = 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k280 hu a0 a1 a2 a3
    let p1 := fun hu => k261 hu a1
    let p2 := of_not_ne (fun hu => k42 hu p0 p1)
    let p3 := fun hu => k219 hu p2
    let p4 := fun hu => k226 hu a2
    let p5 := of_not_ne (fun hu => k32 p3 hu p4)
    let p6 := fun hu => k217 p5 hu
    let p7 := fun hu => k228 hu a1
    let p8 := of_not_ne (fun hu => k34 hu p6 p7)
    let p9 := fun hu => k185 hu p8
    let p10 := fun hu => k270 hu
    let p11 := of_not_ne (fun hu => k24 p9 hu p10)
    let p12 := fun hu => k184 p11 hu
    let p13 := fun hu => k189 hu a1
    let p14 := of_not_ne (fun hu => k25 hu p12 p13)
    let p15 := fun hu => k94 hu p14
    let p16 := fun hu => k268 hu
    let p17 := of_not_ne (fun hu => k8 p15 hu p16)
    let p18 := fun hu => k229 hu p2
    let p19 := fun hu => k237 hu a2
    let p20 := of_not_ne (fun hu => k35 p18 hu p19)
    let p21 := fun hu => k203 hu p20
    let p22 := fun hu => k205 hu a1
    let p23 := of_not_ne (fun hu => k28 hu p21 p22)
    let p24 := fun hu => k153 hu p23
    let p25 := of_not_ne (fun hu => k19 p24 hu a0)
    let p26 := fun hu => k151 p25 hu
    let p27 := of_not_ne (fun hu => k22 hu p26 a3)
    let p28 := fun hu => k103 hu p27
    let p29 := fun hu => k107 hu a1
    let p30 := of_not_ne (fun hu => k11 p28 hu p29)
    k93 p17 p30
  have k282 : c 40 = 0 → c 46 = 2 → c 47 = 2 → c 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k219 hu a0
    let p1 := fun hu => k226 hu a2
    let p2 := of_not_ne (fun hu => k32 p0 hu p1)
    let p3 := fun hu => k217 p2 hu
    let p4 := fun hu => k228 hu a1
    let p5 := of_not_ne (fun hu => k34 hu p3 p4)
    let p6 := fun hu => k185 hu p5
    let p7 := fun hu => k270 hu
    let p8 := of_not_ne (fun hu => k24 p6 hu p7)
    let p9 := fun hu => k184 p8 hu
    let p10 := fun hu => k189 hu a1
    let p11 := of_not_ne (fun hu => k25 hu p9 p10)
    let p12 := fun hu => k94 hu p11
    let p13 := fun hu => k268 hu
    let p14 := of_not_ne (fun hu => k8 p12 hu p13)
    let p15 := fun hu => k229 hu a0
    let p16 := fun hu => k237 hu a2
    let p17 := of_not_ne (fun hu => k35 p15 hu p16)
    let p18 := fun hu => k233 p17 hu
    let p19 := of_not_ne (fun hu => k281 hu a1 a2 a3)
    let p20 := fun hu => k158 p19 hu
    let p21 := of_not_ne (fun hu => k47 hu p18 p20)
    let p22 := fun hu => k54 hu p21
    let p23 := fun hu => k58 hu a1
    let p24 := of_not_ne (fun hu => k2 p22 hu p23)
    let p25 := fun hu => k53 p24 hu
    let p26 := of_not_ne (fun hu => k22 hu p25 a3)
    let p27 := fun hu => k103 hu p26
    let p28 := fun hu => k107 hu a1
    let p29 := of_not_ne (fun hu => k11 p27 hu p28)
    k93 p14 p29
  have k283 : c 46 = 2 → c 47 = 2 → c 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k282 hu a0 a1 a2
    let p1 := fun hu => k261 hu a0
    let p2 := of_not_ne (fun hu => k42 p0 hu p1)
    let p3 := fun hu => k220 hu p2
    let p4 := fun hu => k226 hu a1
    let p5 := of_not_ne (fun hu => k32 hu p3 p4)
    let p6 := fun hu => k216 p5 hu
    let p7 := fun hu => k228 hu a0
    let p8 := of_not_ne (fun hu => k34 p6 hu p7)
    let p9 := fun hu => k186 hu p8
    let p10 := fun hu => k270 hu
    let p11 := of_not_ne (fun hu => k24 hu p9 p10)
    let p12 := fun hu => k183 p11 hu
    let p13 := fun hu => k189 hu a0
    let p14 := of_not_ne (fun hu => k25 p12 hu p13)
    let p15 := fun hu => k95 hu p14
    let p16 := fun hu => k268 hu
    let p17 := of_not_ne (fun hu => k8 hu p15 p16)
    let p18 := fun hu => k230 hu p2
    let p19 := fun hu => k237 hu a1
    let p20 := of_not_ne (fun hu => k35 hu p18 p19)
    let p21 := fun hu => k232 p20 hu
    let p22 := of_not_ne (fun hu => k281 hu a0 a1 a2)
    let p23 := fun hu => k158 p22 hu
    let p24 := of_not_ne (fun hu => k47 p21 hu p23)
    let p25 := fun hu => k55 hu p24
    let p26 := fun hu => k58 hu a0
    let p27 := of_not_ne (fun hu => k2 hu p25 p26)
    let p28 := fun hu => k52 p27 hu
    let p29 := of_not_ne (fun hu => k22 p28 hu a2)
    let p30 := fun hu => k104 hu p29
    let p31 := fun hu => k107 hu a0
    let p32 := of_not_ne (fun hu => k11 hu p30 p31)
    k92 p17 p32
  have k284 : c 17 = 1 → c 46 = 0 → c 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k151 a0 hu
    let p1 := of_not_ne (fun hu => k22 hu p0 a2)
    let p2 := fun hu => k173 p1 hu
    let p3 := fun hu => k102 hu a1
    let p4 := fun hu => k269 hu
    let p5 := of_not_ne (fun hu => k10 p3 hu p4)
    let p6 := fun hu => k101 p5 hu
    let p7 := fun hu => k113 hu a1
    let p8 := fun hu => k109 hu a0
    let p9 := of_not_ne (fun hu => k12 p7 p8 hu)
    let p10 := fun hu => k112 p9 hu
    k33 p2 p6 p10
  have k285 : c 17 = 2 → c 45 ≠ 1 → c 26 ≠ 0 → c 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k158 a0 hu
    let p1 := of_not_ne (fun hu => k47 hu a1 p0)
    let p2 := fun hu => k232 hu p1
    let p3 := fun hu => k155 a0 hu
    let p4 := of_not_ne (fun hu => k28 a2 hu p3)
    let p5 := fun hu => k203 p4 hu
    k35 p2 p5 a3
  have k286 : c 47 = 2 → c 20 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k279 hu
    let p1 := fun hu => k283 hu a0 a1
    let p2 := of_not_ne (fun hu => k49 hu p0 p1)
    let p3 := fun hu => k57 hu p2
    let p4 := fun hu => k284 hu p2 a1
    let p5 := fun hu => k240 hu p2
    let p6 := fun hu => k244 hu a0
    let p7 := of_not_ne (fun hu => k36 p5 hu p6)
    let p8 := fun hu => k239 p7 hu
    let p9 := fun hu => k204 hu p2
    let p10 := fun hu => k237 hu a0
    let p11 := fun hu => k285 hu p8 p9 p10
    let p12 := of_not_ne (fun hu => k19 hu p4 p11)
    let p13 := fun hu => k150 p12 hu
    let p14 := of_not_ne (fun hu => k22 p13 hu a1)
    let p15 := fun hu => k53 hu p14
    let p16 := fun hu => k156 p12 hu
    let p17 := of_not_ne (fun hu => k47 p16 p8 hu)
    let p18 := fun hu => k56 hu p17
    k2 p3 p15 p18
  have k287 : c 12 = 2 → c 25 ≠ 0 → c 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k273 hu
    let p1 := fun hu => k129 a0 hu
    let p2 := of_not_ne (fun hu => k31 hu p0 p1)
    let p3 := fun hu => k75 hu p2
    let p4 := fun hu => k127 a0 hu
    let p5 := of_not_ne (fun hu => k27 a1 hu p4)
    let p6 := fun hu => k73 hu p5
    k4 p3 p6 a2
  have k288 : c 42 = 1 → c 43 = 2 → c 44 = 2 → c 4 ≠ 1 → c 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k210 hu a0
    let p1 := fun hu => k214 hu a2
    let p2 := of_not_ne (fun hu => k29 hu p0 p1)
    let p3 := fun hu => k206 p2 hu
    let p4 := fun hu => k247 hu a1
    let p5 := of_not_ne (fun hu => k37 p3 hu p4)
    let p6 := fun hu => k166 hu p5
    let p7 := fun hu => k172 hu a2
    let p8 := of_not_ne (fun hu => k21 hu p6 p7)
    let p9 := fun hu => k116 hu p8
    let p10 := of_not_ne (fun hu => k13 p9 hu a4)
    let p11 := fun hu => k120 p10 hu
    let p12 := fun hu => k182 hu a2
    let p13 := of_not_ne (fun hu => k23 hu p11 p12)
    let p14 := fun hu => k177 p13 hu
    let p15 := fun hu => k163 hu a0
    let p16 := fun hu => k131 hu a0
    let p17 := fun hu => k199 hu p2
    let p18 := fun hu => k79 hu a1
    let p19 := fun hu => k287 hu p17 p18
    let p20 := of_not_ne (fun hu => k14 hu p16 p19)
    let p21 := fun hu => k85 hu p20
    let p22 := of_not_ne (fun hu => k7 p21 a3 hu)
    let p23 := fun hu => k88 p22 hu
    let p24 := of_not_ne (fun hu => k20 hu p15 p23)
    let p25 := fun hu => k159 p24 hu
    let p26 := fun hu => k198 hu a2
    let p27 := of_not_ne (fun hu => k26 p25 hu p26)
    let p28 := fun hu => k194 p27 hu
    let p29 := fun hu => k90 p22 hu
    k39 p14 p28 p29
  have k289 : c 43 = 2 → c 44 = 2 → c 4 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k124 hu a3
    let p1 := fun hu => k288 hu a0 a1 a2 p0
    let p2 := fun hu => k264 hu a0
    let p3 := of_not_ne (fun hu => k44 hu p1 p2)
    let p4 := fun hu => k162 hu p3
    let p5 := fun hu => k209 hu p3
    let p6 := fun hu => k214 hu a1
    let p7 := of_not_ne (fun hu => k29 p5 hu p6)
    let p8 := fun hu => k207 p7 hu
    let p9 := fun hu => k247 hu a0
    let p10 := of_not_ne (fun hu => k37 hu p8 p9)
    let p11 := fun hu => k165 hu p10
    let p12 := fun hu => k172 hu a1
    let p13 := of_not_ne (fun hu => k21 p11 hu p12)
    let p14 := fun hu => k117 hu p13
    let p15 := of_not_ne (fun hu => k13 hu p14 p0)
    let p16 := fun hu => k119 p15 hu
    let p17 := fun hu => k182 hu a1
    let p18 := of_not_ne (fun hu => k23 p16 hu p17)
    let p19 := fun hu => k178 p18 hu
    let p20 := fun hu => k146 hu p18
    let p21 := fun hu => k149 hu a3
    let p22 := of_not_ne (fun hu => k18 hu p20 p21)
    let p23 := fun hu => k136 hu p22
    let p24 := fun hu => k272 hu
    let p25 := of_not_ne (fun hu => k16 p23 p24 hu)
    let p26 := fun hu => k140 p25 hu
    let p27 := of_not_ne (fun hu => k39 hu p19 p26)
    let p28 := fun hu => k193 hu p27
    let p29 := fun hu => k198 hu a1
    let p30 := of_not_ne (fun hu => k26 p28 hu p29)
    let p31 := fun hu => k160 hu p30
    let p32 := fun hu => k89 hu p27
    let p33 := of_not_ne (fun hu => k7 p32 a2 hu)
    let p34 := fun hu => k88 p33 hu
    k20 p4 p31 p34
  have k290 : c 43 = 1 → c 2 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k144 hu a0
    let p1 := fun hu => k278 hu
    let p2 := of_not_ne (fun hu => k17 hu p0 p1)
    let p3 := fun hu => k141 p2 hu
    let p4 := fun hu => k273 hu
    let p5 := fun hu => k78 hu a0
    let p6 := of_not_ne (fun hu => k4 a1 p5 hu)
    let p7 := fun hu => k76 p6 hu
    k31 p3 p4 p7
  have k291 : c 37 = 0 → c 34 ≠ 1 → c 44 = 2 → c 4 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k177 hu a0
    let p1 := fun hu => k182 hu a2
    let p2 := of_not_ne (fun hu => k23 p0 hu p1)
    let p3 := fun hu => k120 hu p2
    let p4 := fun hu => k124 hu a4
    let p5 := of_not_ne (fun hu => k13 hu p3 p4)
    let p6 := fun hu => k116 p5 hu
    let p7 := fun hu => k172 hu a2
    let p8 := of_not_ne (fun hu => k21 p6 hu p7)
    let p9 := fun hu => k169 p8 hu
    let p10 := fun hu => k252 hu a4
    let p11 := of_not_ne (fun hu => k40 hu p9 p10)
    let p12 := fun hu => k66 hu p11
    let p13 := fun hu => k193 hu a0
    let p14 := fun hu => k198 hu a2
    let p15 := of_not_ne (fun hu => k26 p13 hu p14)
    let p16 := fun hu => k160 hu p15
    let p17 := fun hu => k89 hu a0
    let p18 := of_not_ne (fun hu => k7 p17 a3 hu)
    let p19 := fun hu => k88 p18 hu
    let p20 := of_not_ne (fun hu => k20 hu p16 p19)
    let p21 := fun hu => k69 hu p20
    let p22 := fun hu => k290 hu p21
    let p23 := fun hu => k289 hu a2 a3 a4
    let p24 := of_not_ne (fun hu => k45 hu p22 p23)
    let p25 := fun hu => k143 hu p24
    let p26 := fun hu => k278 hu
    let p27 := of_not_ne (fun hu => k17 p25 hu p26)
    let p28 := fun hu => k62 hu p27
    let p29 := fun hu => k245 hu p24
    let p30 := of_not_ne (fun hu => k37 p29 a1 hu)
    let p31 := fun hu => k65 hu p30
    k3 p12 p28 p31
  have k292 : c 37 = 1 → c 27 = 1 → c 43 ≠ 2 → c 24 ≠ 2 → c 21 ≠ 2 → c 19 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k194 hu a0
    let p1 := of_not_ne (fun hu => k26 hu p0 a3)
    let p2 := fun hu => k159 hu p1
    let p3 := fun hu => k178 hu a0
    let p4 := of_not_ne (fun hu => k23 hu p3 a4)
    let p5 := fun hu => k119 hu p4
    let p6 := fun hu => k124 hu a6
    let p7 := of_not_ne (fun hu => k13 p5 hu p6)
    let p8 := fun hu => k117 p7 hu
    let p9 := of_not_ne (fun hu => k21 hu p8 a5)
    let p10 := fun hu => k168 p9 hu
    let p11 := fun hu => k252 hu a6
    let p12 := of_not_ne (fun hu => k40 p10 hu p11)
    let p13 := fun hu => k67 hu p12
    let p14 := fun hu => k165 p9 hu
    let p15 := fun hu => k207 a1 hu
    let p16 := of_not_ne (fun hu => k37 p14 p15 hu)
    let p17 := fun hu => k65 hu p16
    let p18 := of_not_ne (fun hu => k3 hu p13 p17)
    let p19 := fun hu => k61 p18 hu
    let p20 := fun hu => k278 hu
    let p21 := of_not_ne (fun hu => k17 p19 hu p20)
    let p22 := fun hu => k144 p21 hu
    let p23 := of_not_ne (fun hu => k45 hu p22 a2)
    let p24 := fun hu => k77 hu p23
    let p25 := fun hu => k190 p1 hu
    let p26 := fun hu => k200 hu a1
    let p27 := of_not_ne (fun hu => k27 p25 p26 hu)
    let p28 := fun hu => k74 hu p27
    let p29 := of_not_ne (fun hu => k4 p24 hu p28)
    let p30 := fun hu => k70 p29 hu
    let p31 := fun hu => k262 hu p23
    let p32 := fun hu => k210 a1 hu
    let p33 := of_not_ne (fun hu => k44 p31 p32 hu)
    let p34 := fun hu => k164 hu p33
    k20 p2 p30 p34
  have k293 : c 27 = 1 → c 44 = 2 → c 4 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k207 a0 hu
    let p1 := fun hu => k291 hu p0 a1 a2 a3
    let p2 := fun hu => k289 hu a1 a2 a3
    let p3 := fun hu => k198 hu a1
    let p4 := fun hu => k182 hu a1
    let p5 := fun hu => k172 hu a1
    let p6 := fun hu => k292 hu a0 p2 p3 p4 p5 a3
    let p7 := of_not_ne (fun hu => k39 p1 p6 hu)
    let p8 := fun hu => k90 hu p7
    let p9 := of_not_ne (fun hu => k7 hu a2 p8)
    let p10 := fun hu => k87 p9 hu
    let p11 := fun hu => k272 hu
    let p12 := fun hu => k140 hu p7
    let p13 := of_not_ne (fun hu => k16 hu p11 p12)
    let p14 := fun hu => k136 p13 hu
    let p15 := fun hu => k149 hu a3
    let p16 := of_not_ne (fun hu => k18 p14 hu p15)
    let p17 := fun hu => k146 p16 hu
    let p18 := of_not_ne (fun hu => k23 hu p17 p4)
    let p19 := fun hu => k119 hu p18
    let p20 := fun hu => k124 hu a3
    let p21 := of_not_ne (fun hu => k13 p19 hu p20)
    let p22 := fun hu => k117 p21 hu
    let p23 := of_not_ne (fun hu => k21 hu p22 p5)
    let p24 := fun hu => k168 p23 hu
    let p25 := fun hu => k252 hu a3
    let p26 := of_not_ne (fun hu => k40 p24 hu p25)
    let p27 := fun hu => k67 hu p26
    let p28 := fun hu => k165 p23 hu
    let p29 := of_not_ne (fun hu => k37 p28 p0 hu)
    let p30 := fun hu => k65 hu p29
    let p31 := of_not_ne (fun hu => k3 hu p27 p30)
    let p32 := fun hu => k61 p31 hu
    let p33 := fun hu => k278 hu
    let p34 := of_not_ne (fun hu => k17 p32 hu p33)
    let p35 := fun hu => k144 p34 hu
    let p36 := of_not_ne (fun hu => k45 hu p35 p2)
    let p37 := fun hu => k262 hu p36
    let p38 := fun hu => k210 a0 hu
    let p39 := of_not_ne (fun hu => k44 p37 p38 hu)
    let p40 := fun hu => k164 hu p39
    let p41 := of_not_ne (fun hu => k20 p10 hu p40)
    let p42 := fun hu => k160 p41 hu
    let p43 := of_not_ne (fun hu => k26 hu p42 p3)
    let p44 := fun hu => k190 p43 hu
    let p45 := fun hu => k200 hu a0
    let p46 := fun hu => k77 hu p36
    let p47 := fun hu => k70 hu p41
    let p48 := of_not_ne (fun hu => k4 p46 p47 hu)
    let p49 := fun hu => k74 p48 hu
    k27 p44 p45 p49
  have k294 : c 18 = 1 → c 12 ≠ 0 → c 2 ≠ 0 → c 27 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k209 a3 hu
    let p1 := fun hu => k163 a0 hu
    let p2 := of_not_ne (fun hu => k44 p0 p1 hu)
    let p3 := fun hu => k132 hu p2
    let p4 := of_not_ne (fun hu => k14 a1 hu p3)
    let p5 := fun hu => k199 hu a3
    let p6 := fun hu => k70 hu a0
    let p7 := of_not_ne (fun hu => k4 a2 p6 hu)
    let p8 := fun hu => k74 p7 hu
    let p9 := of_not_ne (fun hu => k27 p5 hu p8)
    k126 p4 p9
  have k295 : c 12 ≠ 0 → c 2 ≠ 0 → c 18 ≠ 0 → c 27 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k199 hu a3
    let p1 := fun hu => k294 hu a0 a1 a3
    let p2 := of_not_ne (fun hu => k20 a2 p1 hu)
    let p3 := fun hu => k71 hu p2
    let p4 := fun hu => k287 hu p0 p3
    let p5 := of_not_ne (fun hu => k14 a0 hu p4)
    let p6 := fun hu => k209 a3 hu
    let p7 := fun hu => k164 p2 hu
    let p8 := of_not_ne (fun hu => k44 p6 hu p7)
    k131 p5 p8
  have k296 : c 2 ≠ 0 → c 18 ≠ 0 → c 27 = 0 → c 4 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k295 hu a0 a1 a2)
    let p1 := fun hu => k128 p0 hu
    let p2 := fun hu => k273 hu
    let p3 := of_not_ne (fun hu => k31 p1 p2 hu)
    let p4 := fun hu => k76 hu p3
    let p5 := of_not_ne (fun hu => k4 a0 hu p4)
    let p6 := fun hu => k85 hu p0
    let p7 := of_not_ne (fun hu => k7 p6 a3 hu)
    let p8 := fun hu => k88 p7 hu
    let p9 := of_not_ne (fun hu => k20 a1 hu p8)
    k70 p5 p9
  have k297 : c 43 = 1 → c 44 = 2 → c 4 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k144 hu a0
    let p1 := fun hu => k278 hu
    let p2 := of_not_ne (fun hu => k17 hu p0 p1)
    let p3 := fun hu => k61 hu p2
    let p4 := fun hu => k293 hu a1 a2 a3
    let p5 := fun hu => k214 hu a1
    let p6 := of_not_ne (fun hu => k29 hu p4 p5)
    let p7 := fun hu => k206 p6 hu
    let p8 := fun hu => k246 hu a0
    let p9 := of_not_ne (fun hu => k37 p7 p8 hu)
    let p10 := fun hu => k65 hu p9
    let p11 := of_not_ne (fun hu => k3 p3 hu p10)
    let p12 := fun hu => k67 p11 hu
    let p13 := fun hu => k252 hu a3
    let p14 := of_not_ne (fun hu => k40 hu p12 p13)
    let p15 := fun hu => k168 hu p14
    let p16 := fun hu => k172 hu a1
    let p17 := of_not_ne (fun hu => k21 p15 hu p16)
    let p18 := fun hu => k117 hu p17
    let p19 := fun hu => k124 hu a3
    let p20 := of_not_ne (fun hu => k13 hu p18 p19)
    let p21 := fun hu => k119 p20 hu
    let p22 := fun hu => k182 hu a1
    let p23 := of_not_ne (fun hu => k23 p21 hu p22)
    let p24 := fun hu => k146 hu p23
    let p25 := fun hu => k149 hu a3
    let p26 := of_not_ne (fun hu => k18 hu p24 p25)
    let p27 := fun hu => k136 hu p26
    let p28 := fun hu => k272 hu
    let p29 := fun hu => k291 hu p8 a1 a2 a3
    let p30 := fun hu => k178 p23 hu
    let p31 := of_not_ne (fun hu => k39 p29 p30 hu)
    let p32 := fun hu => k140 hu p31
    k16 p27 p28 p32
  have k298 : c 44 = 2 → c 4 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k297 hu a0 a1 a2
    let p1 := fun hu => k289 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => k45 hu p0 p1)
    let p3 := fun hu => k77 hu p2
    let p4 := fun hu => k293 hu a0 a1 a2
    let p5 := fun hu => k214 hu a0
    let p6 := of_not_ne (fun hu => k29 hu p4 p5)
    let p7 := of_not_ne (fun hu => k296 p3 hu p6 a1)
    let p8 := fun hu => k159 p7 hu
    let p9 := fun hu => k198 hu a0
    let p10 := of_not_ne (fun hu => k26 p8 hu p9)
    let p11 := fun hu => k194 p10 hu
    let p12 := fun hu => k87 hu p7
    let p13 := of_not_ne (fun hu => k7 p12 a1 hu)
    let p14 := fun hu => k90 p13 hu
    let p15 := of_not_ne (fun hu => k39 hu p11 p14)
    let p16 := fun hu => k177 hu p15
    let p17 := fun hu => k182 hu a0
    let p18 := of_not_ne (fun hu => k23 p16 hu p17)
    let p19 := fun hu => k120 hu p18
    let p20 := fun hu => k124 hu a2
    let p21 := of_not_ne (fun hu => k13 hu p19 p20)
    let p22 := of_not_ne (fun hu => k291 p15 hu a0 a1 a2)
    let p23 := fun hu => k166 hu p22
    let p24 := fun hu => k172 hu a0
    let p25 := of_not_ne (fun hu => k21 hu p23 p24)
    k116 p21 p25
  have k299 : c 27 = 2 → c 12 ≠ 2 → c 43 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k77 hu a2
    let p1 := fun hu => k262 hu a2
    let p2 := fun hu => k211 a0 hu
    let p3 := of_not_ne (fun hu => k44 p1 hu p2)
    let p4 := fun hu => k131 hu p3
    let p5 := of_not_ne (fun hu => k14 hu p4 a1)
    let p6 := fun hu => k125 p5 hu
    let p7 := fun hu => k201 hu a0
    let p8 := of_not_ne (fun hu => k27 p6 hu p7)
    let p9 := fun hu => k73 hu p8
    let p10 := fun hu => k128 p5 hu
    let p11 := fun hu => k273 hu
    let p12 := of_not_ne (fun hu => k31 p10 p11 hu)
    let p13 := fun hu => k76 hu p12
    k4 p0 p9 p13
  have k300 : c 25 = 1 → c 12 ≠ 2 → c 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k126 hu a0
    let p1 := of_not_ne (fun hu => k14 hu p0 a1)
    let p2 := fun hu => k128 p1 hu
    let p3 := fun hu => k273 hu
    let p4 := fun hu => k73 hu a0
    let p5 := of_not_ne (fun hu => k4 a2 p4 hu)
    let p6 := fun hu => k76 p5 hu
    k31 p2 p3 p6
  have k301 : c 27 = 1 → c 43 = 0 → c 44 ≠ 2 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k143 hu a1
    let p1 := fun hu => k278 hu
    let p2 := of_not_ne (fun hu => k17 p0 hu p1)
    let p3 := fun hu => k62 hu p2
    let p4 := fun hu => k245 hu a1
    let p5 := fun hu => k207 a0 hu
    let p6 := of_not_ne (fun hu => k37 p4 p5 hu)
    let p7 := fun hu => k65 hu p6
    let p8 := of_not_ne (fun hu => k3 hu p3 p7)
    let p9 := fun hu => k66 p8 hu
    let p10 := fun hu => k213 a0 hu
    let p11 := of_not_ne (fun hu => k46 hu p10 a2)
    let p12 := fun hu => k170 hu p11
    let p13 := fun hu => k167 hu p6
    let p14 := of_not_ne (fun hu => k21 p12 hu p13)
    let p15 := fun hu => k169 p14 hu
    k40 p9 p15 a3
  have k302 : c 37 = 0 → c 27 ≠ 1 → c 43 = 0 → c 44 ≠ 2 → c 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k193 hu a0
    let p1 := fun hu => k89 hu a0
    let p2 := of_not_ne (fun hu => k7 p1 a4 hu)
    let p3 := fun hu => k86 p2 hu
    let p4 := fun hu => k299 hu p3 a2
    let p5 := of_not_ne (fun hu => k29 hu a1 p4)
    let p6 := fun hu => k212 p5 hu
    let p7 := of_not_ne (fun hu => k46 p6 hu a3)
    let p8 := fun hu => k197 hu p7
    let p9 := fun hu => k199 hu p5
    let p10 := fun hu => k77 hu a2
    let p11 := fun hu => k300 hu p3 p10
    let p12 := of_not_ne (fun hu => k27 p9 p11 hu)
    let p13 := fun hu => k192 hu p12
    k26 p0 p8 p13
  have k303 : c 27 = 0 → c 24 ≠ 1 → c 2 ≠ 0 → c 4 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k199 hu a0
    let p1 := of_not_ne (fun hu => k296 a2 hu a0 a3)
    let p2 := fun hu => k87 hu p1
    let p3 := of_not_ne (fun hu => k7 p2 a3 hu)
    let p4 := fun hu => k86 p3 hu
    let p5 := fun hu => k300 hu p4 a2
    let p6 := fun hu => k159 p1 hu
    let p7 := of_not_ne (fun hu => k26 p6 a1 hu)
    let p8 := fun hu => k192 p7 hu
    k27 p0 p5 p8
  have k304 : c 24 ≠ 1 → c 27 ≠ 1 → c 43 = 0 → c 4 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k77 hu a2
    let p1 := fun hu => k303 hu a0 p0 a3
    let p2 := of_not_ne (fun hu => k29 p1 a1 hu)
    let p3 := of_not_ne (fun hu => k299 p2 hu a2)
    let p4 := fun hu => k86 hu p3
    let p5 := of_not_ne (fun hu => k7 hu a3 p4)
    let p6 := fun hu => k87 p5 hu
    let p7 := fun hu => k262 hu a2
    let p8 := fun hu => k211 p2 hu
    let p9 := of_not_ne (fun hu => k44 p7 hu p8)
    let p10 := fun hu => k163 hu p9
    let p11 := of_not_ne (fun hu => k20 p6 p10 hu)
    let p12 := fun hu => k161 p11 hu
    let p13 := of_not_ne (fun hu => k26 hu a0 p12)
    let p14 := fun hu => k71 hu p11
    let p15 := of_not_ne (fun hu => k287 p3 hu p14)
    k190 p13 p15
  have k305 : c 43 = 0 → c 4 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k298 hu a1 a2
    let p2 := fun hu => k252 hu a2
    let p3 := fun hu => k301 hu a0 p1 p2
    let p4 := fun hu => k302 hu p3 a0 p1 a1
    let p5 := of_not_ne (fun hu => k304 hu p3 a0 a1)
    let p6 := fun hu => k194 p5 hu
    let p7 := of_not_ne (fun hu => k39 p4 p6 hu)
    let p8 := fun hu => k140 hu p7
    let p9 := of_not_ne (fun hu => k16 hu p0 p8)
    let p10 := fun hu => k136 p9 hu
    let p11 := fun hu => k197 p5 hu
    let p12 := of_not_ne (fun hu => k46 hu p11 p1)
    let p13 := fun hu => k180 hu p12
    let p14 := fun hu => k179 hu p7
    let p15 := of_not_ne (fun hu => k23 p13 hu p14)
    let p16 := fun hu => k146 hu p15
    let p17 := fun hu => k149 hu a2
    k18 p10 p16 p17
  have k306 : c 24 = 1 → c 37 ≠ 1 → c 18 ≠ 0 → c 44 ≠ 2 → c 4 ≠ 1 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k160 hu a0
    let p2 := of_not_ne (fun hu => k20 a2 p1 hu)
    let p3 := fun hu => k88 hu p2
    let p4 := of_not_ne (fun hu => k7 hu a4 p3)
    let p5 := fun hu => k89 p4 hu
    let p6 := of_not_ne (fun hu => k39 p5 a1 hu)
    let p7 := fun hu => k140 hu p6
    let p8 := of_not_ne (fun hu => k16 hu p0 p7)
    let p9 := fun hu => k136 p8 hu
    let p10 := fun hu => k197 a0 hu
    let p11 := of_not_ne (fun hu => k46 hu p10 a3)
    let p12 := fun hu => k180 hu p11
    let p13 := fun hu => k179 hu p6
    let p14 := of_not_ne (fun hu => k23 p12 hu p13)
    let p15 := fun hu => k146 hu p14
    k18 p9 p15 a5
  have k307 : c 44 = 0 → c 24 ≠ 1 → c 43 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k290 a2 hu)
    let p1 := fun hu => k72 p0 hu
    let p2 := fun hu => k196 hu a0
    let p3 := of_not_ne (fun hu => k26 p2 a1 hu)
    let p4 := fun hu => k192 p3 hu
    let p5 := of_not_ne (fun hu => k27 p1 hu p4)
    let p6 := fun hu => k126 hu p5
    let p7 := fun hu => k5 p0 hu
    let p8 := fun hu => k287 hu p1 p7
    let p9 := of_not_ne (fun hu => k14 hu p6 p8)
    let p10 := fun hu => k130 p9 hu
    let p11 := fun hu => k263 hu a2
    let p12 := fun hu => k212 hu a0
    let p13 := fun hu => k200 p5 hu
    let p14 := of_not_ne (fun hu => k29 p12 p13 hu)
    let p15 := fun hu => k211 p14 hu
    k44 p10 p11 p15
  have k308 : c 27 = 2 → c 43 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k263 hu a1
    let p1 := fun hu => k211 a0 hu
    let p2 := of_not_ne (fun hu => k44 hu p0 p1)
    let p3 := fun hu => k130 hu p2
    let p4 := of_not_ne (fun hu => k290 a1 hu)
    let p5 := fun hu => k72 p4 hu
    let p6 := fun hu => k5 p4 hu
    let p7 := fun hu => k287 hu p5 p6
    let p8 := of_not_ne (fun hu => k14 p3 hu p7)
    let p9 := fun hu => k201 hu a0
    let p10 := of_not_ne (fun hu => k27 p5 hu p9)
    k126 p8 p10
  have k309 : c 44 = 1 → c 43 = 1 → c 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k171 hu a0
    let p1 := fun hu => k213 hu a0
    let p2 := fun hu => k308 hu a1
    let p3 := of_not_ne (fun hu => k29 hu p1 p2)
    let p4 := fun hu => k206 p3 hu
    let p5 := fun hu => k246 hu a1
    let p6 := of_not_ne (fun hu => k37 p4 p5 hu)
    let p7 := fun hu => k167 hu p6
    let p8 := of_not_ne (fun hu => k21 hu p0 p7)
    let p9 := fun hu => k168 p8 hu
    let p10 := fun hu => k144 hu a1
    let p11 := fun hu => k278 hu
    let p12 := of_not_ne (fun hu => k17 hu p10 p11)
    let p13 := fun hu => k61 hu p12
    let p14 := fun hu => k65 hu p6
    let p15 := of_not_ne (fun hu => k3 p13 hu p14)
    let p16 := fun hu => k67 p15 hu
    k40 p9 p16 a2
  have k310 : c 43 = 1 → c 4 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k252 hu a2
    let p1 := fun hu => k309 hu a0 p0
    let p2 := fun hu => k298 hu a1 a2
    let p3 := of_not_ne (fun hu => k46 hu p1 p2)
    let p4 := of_not_ne (fun hu => k307 p3 hu a0)
    let p5 := fun hu => k194 p4 hu
    let p6 := of_not_ne (fun hu => k290 a0 hu)
    let p7 := fun hu => k69 p6 hu
    let p8 := fun hu => k149 hu a2
    k306 p4 p5 p7 p2 a1 p8
  have k311 : c 24 = 1 → c 37 ≠ 1 → c 27 ≠ 0 → c 42 ≠ 2 → c 44 ≠ 2 → c 4 ≠ 1 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k306 a0 a1 hu a4 a5 a6)
    let p1 := fun hu => k162 p0 hu
    let p2 := of_not_ne (fun hu => k44 p1 hu a3)
    let p3 := fun hu => k131 hu p2
    let p4 := fun hu => k87 hu p0
    let p5 := of_not_ne (fun hu => k7 p4 a5 hu)
    let p6 := fun hu => k86 p5 hu
    let p7 := of_not_ne (fun hu => k14 hu p3 p6)
    let p8 := fun hu => k125 p7 hu
    let p9 := fun hu => k191 a0 hu
    let p10 := fun hu => k210 hu p2
    let p11 := of_not_ne (fun hu => k29 a2 p10 hu)
    let p12 := fun hu => k201 hu p11
    k27 p8 p9 p12
  have k312 : c 18 = 0 → c 12 ≠ 2 → c 25 ≠ 2 → c 42 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k69 hu a0
    let p1 := fun hu => k300 hu a1 p0
    let p2 := of_not_ne (fun hu => k27 hu p1 a2)
    let p3 := fun hu => k125 hu p2
    let p4 := fun hu => k162 a0 hu
    let p5 := of_not_ne (fun hu => k44 p4 hu a3)
    let p6 := fun hu => k131 hu p5
    k14 p3 p6 a1
  have k313 : c 37 ≠ 1 → c 44 = 0 → c 42 ≠ 2 → c 2 ≠ 2 → c 44 ≠ 2 → c 4 ≠ 1 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k196 hu a1
    let p1 := fun hu => k212 hu a1
    let p2 := fun hu => k311 hu a0 p1 a2 a4 a5 a6
    let p3 := of_not_ne (fun hu => k26 p0 p2 hu)
    let p4 := fun hu => k195 p3 hu
    let p5 := of_not_ne (fun hu => k39 hu a0 p4)
    let p6 := fun hu => k89 hu p5
    let p7 := of_not_ne (fun hu => k7 p6 a5 hu)
    let p8 := fun hu => k86 p7 hu
    let p9 := fun hu => k192 p3 hu
    let p10 := fun hu => k312 hu p8 p9 a2
    let p11 := fun hu => k161 hu p3
    let p12 := of_not_ne (fun hu => k20 p10 hu p11)
    let p13 := fun hu => k163 p12 hu
    let p14 := of_not_ne (fun hu => k44 hu p13 a2)
    let p15 := fun hu => k130 hu p14
    let p16 := of_not_ne (fun hu => k14 p15 hu p8)
    let p17 := fun hu => k70 hu p12
    let p18 := of_not_ne (fun hu => k4 hu p17 a3)
    let p19 := fun hu => k72 p18 hu
    let p20 := of_not_ne (fun hu => k27 p19 hu p9)
    k126 p16 p20
  have k314 : c 18 = 1 → c 25 ≠ 2 → c 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k163 a0 hu
    let p1 := fun hu => k264 hu a2
    let p2 := of_not_ne (fun hu => k44 hu p0 p1)
    let p3 := fun hu => k130 hu p2
    let p4 := fun hu => k70 hu a0
    let p5 := fun hu => k79 hu a2
    let p6 := of_not_ne (fun hu => k4 hu p4 p5)
    let p7 := fun hu => k72 p6 hu
    let p8 := fun hu => k287 hu p7 p5
    let p9 := of_not_ne (fun hu => k14 p3 hu p8)
    let p10 := of_not_ne (fun hu => k27 p7 hu a1)
    k126 p9 p10
  have k315 : c 24 = 2 → c 43 = 2 → c 4 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k192 a0 hu
    let p1 := fun hu => k314 hu p0 a1
    let p2 := fun hu => k161 hu a0
    let p3 := of_not_ne (fun hu => k20 hu p1 p2)
    let p4 := fun hu => k87 hu p3
    let p5 := of_not_ne (fun hu => k7 p4 a2 hu)
    let p6 := fun hu => k264 hu a1
    let p7 := of_not_ne (fun hu => k312 p3 hu p0 p6)
    k86 p5 p7
  have k316 : c 24 = 1 → c 42 ≠ 2 → c 2 ≠ 2 → c 44 ≠ 2 → c 4 ≠ 1 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k194 a0 hu
    let p1 := fun hu => k313 p0 hu a1 a2 a3 a4 a5
    let p2 := fun hu => k197 a0 hu
    k46 p1 p2 a3
  have k317 : c 12 = 1 → c 27 ≠ 1 → c 25 ≠ 0 → c 42 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k131 a0 hu
    let p1 := of_not_ne (fun hu => k44 hu p0 a3)
    let p2 := fun hu => k209 hu p1
    let p3 := fun hu => k126 a0 hu
    let p4 := of_not_ne (fun hu => k27 a2 p3 hu)
    let p5 := fun hu => k201 p4 hu
    k29 p2 a1 p5
  have k318 : c 4 ≠ 1 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k305 hu a0 a1
    let p1 := fun hu => k310 hu a0 a1
    let p2 := of_not_ne (fun hu => k45 p0 p1 hu)
    let p3 := fun hu => k264 hu p2
    let p4 := fun hu => k79 hu p2
    let p5 := fun hu => k298 hu a0 a1
    let p6 := fun hu => k149 hu a1
    let p7 := fun hu => k316 hu p3 p4 p5 a0 p6
    let p8 := fun hu => k315 hu p2 a0
    let p9 := of_not_ne (fun hu => k26 hu p7 p8)
    let p10 := fun hu => k159 hu p9
    let p11 := fun hu => k196 p9 hu
    let p12 := of_not_ne (fun hu => k46 p11 hu p5)
    let p13 := fun hu => k213 hu p12
    let p14 := fun hu => k190 p9 hu
    let p15 := fun hu => k317 hu p13 p14 p3
    let p16 := fun hu => k287 hu p14 p4
    let p17 := of_not_ne (fun hu => k14 hu p15 p16)
    let p18 := fun hu => k130 p17 hu
    let p19 := of_not_ne (fun hu => k44 p18 hu p3)
    let p20 := fun hu => k163 hu p19
    let p21 := fun hu => k85 hu p17
    let p22 := of_not_ne (fun hu => k7 p21 a0 hu)
    let p23 := fun hu => k88 p22 hu
    k20 p10 p20 p23
  have k319 : c 47 = 1 → c 46 = 0 → c 41 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k227 hu a1
    let p1 := fun hu => k256 hu a1
    let p2 := fun hu => k259 hu a0
    let p3 := of_not_ne (fun hu => k41 p1 p2 hu)
    let p4 := fun hu => k255 p3 hu
    let p5 := of_not_ne (fun hu => k43 hu a2 p4)
    let p6 := fun hu => k187 hu p5
    let p7 := fun hu => k270 hu
    let p8 := of_not_ne (fun hu => k24 p6 hu p7)
    let p9 := fun hu => k186 p8 hu
    let p10 := fun hu => k221 hu p5
    let p11 := fun hu => k225 hu a0
    let p12 := of_not_ne (fun hu => k32 p10 p11 hu)
    let p13 := fun hu => k218 p12 hu
    k34 p0 p9 p13
  have k320 : c 46 = 0 → c 17 = 0 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k318 hu a2)
    let p1 := fun hu => k91 p0 hu
    let p2 := fun hu => k319 hu a0 p1
    let p3 := fun hu => k176 hu a2
    let p4 := fun hu => k286 hu p3
    let p5 := of_not_ne (fun hu => k50 hu p2 p4)
    let p6 := fun hu => k224 hu p5
    let p7 := fun hu => k260 hu a0
    let p8 := fun hu => k235 hu p5
    let p9 := fun hu => k156 a1 hu
    let p10 := fun hu => k57 hu a0
    let p11 := fun hu => k150 a1 hu
    let p12 := of_not_ne (fun hu => k22 p11 hu p3)
    let p13 := fun hu => k53 hu p12
    let p14 := of_not_ne (fun hu => k2 p10 p13 hu)
    let p15 := fun hu => k56 p14 hu
    let p16 := of_not_ne (fun hu => k47 p9 hu p15)
    let p17 := fun hu => k233 hu p16
    let p18 := of_not_ne (fun hu => k35 p8 p17 hu)
    let p19 := fun hu => k231 p18 hu
    let p20 := of_not_ne (fun hu => k42 p7 hu p19)
    let p21 := fun hu => k220 hu p20
    let p22 := of_not_ne (fun hu => k32 p6 p21 hu)
    let p23 := fun hu => k223 p22 hu
    let p24 := of_not_ne (fun hu => k43 hu p1 p23)
    let p25 := fun hu => k187 hu p24
    let p26 := fun hu => k227 hu a0
    let p27 := fun hu => k218 p22 hu
    let p28 := of_not_ne (fun hu => k34 p26 hu p27)
    let p29 := fun hu => k186 hu p28
    let p30 := fun hu => k270 hu
    k24 p25 p29 p30
  have k321 : c 47 = 0 → c 32 ≠ 1 → c 33 ≠ 2 → c 45 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k242 hu a0
    let p1 := of_not_ne (fun hu => k36 p0 hu a2)
    let p2 := fun hu => k239 p1 hu
    let p3 := fun hu => k235 hu a0
    let p4 := of_not_ne (fun hu => k35 p3 a1 hu)
    let p5 := fun hu => k234 p4 hu
    k47 a3 p2 p5
  have k322 : c 17 = 0 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k153 a0 hu
    let p1 := fun hu => k320 hu a0 a1
    let p2 := fun hu => k279 hu
    let p3 := of_not_ne (fun hu => k49 p1 p2 hu)
    let p4 := fun hu => k205 hu p3
    let p5 := of_not_ne (fun hu => k28 p0 hu p4)
    let p6 := fun hu => k203 p5 hu
    let p7 := fun hu => k241 hu p3
    let p8 := fun hu => k156 a0 hu
    let p9 := fun hu => k321 hu p6 p7 p8
    let p10 := fun hu => k176 hu a1
    let p11 := fun hu => k286 hu p10
    let p12 := of_not_ne (fun hu => k50 p9 hu p11)
    let p13 := fun hu => k225 hu p12
    let p14 := fun hu => k259 hu p12
    let p15 := fun hu => k257 hu p3
    let p16 := of_not_ne (fun hu => k41 hu p14 p15)
    let p17 := fun hu => k253 p16 hu
    let p18 := of_not_ne (fun hu => k318 hu a1)
    let p19 := fun hu => k91 p18 hu
    let p20 := of_not_ne (fun hu => k43 p17 p19 hu)
    let p21 := fun hu => k223 hu p20
    let p22 := of_not_ne (fun hu => k32 hu p13 p21)
    let p23 := fun hu => k150 a0 hu
    let p24 := of_not_ne (fun hu => k22 p23 hu p10)
    let p25 := fun hu => k104 hu p24
    let p26 := fun hu => k107 hu p3
    let p27 := of_not_ne (fun hu => k11 hu p25 p26)
    let p28 := fun hu => k92 hu p27
    let p29 := fun hu => k268 hu
    let p30 := of_not_ne (fun hu => k8 p28 hu p29)
    let p31 := fun hu => k95 p30 hu
    let p32 := fun hu => k189 hu p3
    let p33 := of_not_ne (fun hu => k25 hu p31 p32)
    let p34 := fun hu => k183 hu p33
    let p35 := fun hu => k270 hu
    let p36 := of_not_ne (fun hu => k24 p34 hu p35)
    let p37 := fun hu => k186 p36 hu
    let p38 := fun hu => k228 hu p3
    let p39 := of_not_ne (fun hu => k34 hu p37 p38)
    k216 p22 p39
  have k323 : c 17 = 1 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k151 a0 hu
    let p1 := fun hu => k176 hu a1
    let p2 := of_not_ne (fun hu => k22 hu p0 p1)
    let p3 := fun hu => k103 hu p2
    let p4 := fun hu => k284 a0 hu p1
    let p5 := fun hu => k279 hu
    let p6 := of_not_ne (fun hu => k49 p4 p5 hu)
    let p7 := fun hu => k107 hu p6
    let p8 := of_not_ne (fun hu => k11 p3 hu p7)
    let p9 := fun hu => k93 hu p8
    let p10 := fun hu => k268 hu
    let p11 := of_not_ne (fun hu => k8 hu p9 p10)
    let p12 := fun hu => k94 p11 hu
    let p13 := fun hu => k189 hu p6
    let p14 := of_not_ne (fun hu => k25 p12 hu p13)
    let p15 := fun hu => k184 hu p14
    let p16 := fun hu => k270 hu
    let p17 := of_not_ne (fun hu => k24 hu p15 p16)
    let p18 := fun hu => k185 p17 hu
    let p19 := fun hu => k228 hu p6
    let p20 := of_not_ne (fun hu => k34 p18 hu p19)
    let p21 := fun hu => k217 hu p20
    let p22 := fun hu => k187 p17 hu
    let p23 := of_not_ne (fun hu => k318 hu a1)
    let p24 := fun hu => k91 p23 hu
    let p25 := of_not_ne (fun hu => k43 p22 p24 hu)
    let p26 := fun hu => k223 hu p25
    let p27 := of_not_ne (fun hu => k32 hu p21 p26)
    let p28 := fun hu => k224 p27 hu
    let p29 := fun hu => k286 hu p1
    let p30 := of_not_ne (fun hu => k50 p28 hu p29)
    let p31 := fun hu => k243 hu p30
    let p32 := fun hu => k241 hu p6
    let p33 := of_not_ne (fun hu => k36 hu p31 p32)
    let p34 := fun hu => k238 p33 hu
    let p35 := fun hu => k157 a0 hu
    let p36 := fun hu => k154 a0 hu
    let p37 := fun hu => k205 hu p6
    let p38 := of_not_ne (fun hu => k28 hu p36 p37)
    let p39 := fun hu => k202 p38 hu
    let p40 := fun hu => k219 p27 hu
    let p41 := fun hu => k261 hu p6
    let p42 := of_not_ne (fun hu => k42 p40 hu p41)
    let p43 := fun hu => k230 hu p42
    let p44 := of_not_ne (fun hu => k35 p39 p43 hu)
    let p45 := fun hu => k234 p44 hu
    k47 p34 p35 p45
  have k324 : c 47 = 1 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k243 hu a0
    let p1 := of_not_ne (fun hu => k318 hu a1)
    let p2 := fun hu => k91 p1 hu
    let p3 := fun hu => k319 a0 hu p2
    let p4 := fun hu => k279 hu
    let p5 := of_not_ne (fun hu => k49 p3 p4 hu)
    let p6 := fun hu => k241 hu p5
    let p7 := of_not_ne (fun hu => k36 hu p0 p6)
    let p8 := fun hu => k238 p7 hu
    let p9 := fun hu => k322 hu a1
    let p10 := fun hu => k323 hu a1
    let p11 := of_not_ne (fun hu => k19 p9 p10 hu)
    let p12 := fun hu => k158 p11 hu
    let p13 := of_not_ne (fun hu => k47 p8 hu p12)
    let p14 := fun hu => k55 hu p13
    let p15 := fun hu => k58 hu p5
    let p16 := of_not_ne (fun hu => k2 hu p14 p15)
    let p17 := fun hu => k52 p16 hu
    let p18 := fun hu => k176 hu a1
    let p19 := of_not_ne (fun hu => k22 p17 hu p18)
    let p20 := fun hu => k104 hu p19
    let p21 := fun hu => k107 hu p5
    let p22 := of_not_ne (fun hu => k11 hu p20 p21)
    let p23 := fun hu => k92 hu p22
    let p24 := fun hu => k268 hu
    let p25 := of_not_ne (fun hu => k8 p23 hu p24)
    let p26 := fun hu => k225 hu a0
    let p27 := fun hu => k259 hu a0
    let p28 := fun hu => k257 hu p5
    let p29 := of_not_ne (fun hu => k41 hu p27 p28)
    let p30 := fun hu => k253 p29 hu
    let p31 := of_not_ne (fun hu => k43 p30 p2 hu)
    let p32 := fun hu => k223 hu p31
    let p33 := of_not_ne (fun hu => k32 hu p26 p32)
    let p34 := fun hu => k216 p33 hu
    let p35 := fun hu => k228 hu p5
    let p36 := of_not_ne (fun hu => k34 p34 hu p35)
    let p37 := fun hu => k186 hu p36
    let p38 := fun hu => k270 hu
    let p39 := of_not_ne (fun hu => k24 hu p37 p38)
    let p40 := fun hu => k183 p39 hu
    let p41 := fun hu => k189 hu p5
    let p42 := of_not_ne (fun hu => k25 p40 hu p41)
    k95 p25 p42
  have k325 : c 45 ≠ 0 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k318 hu a1)
    let p1 := fun hu => k91 p0 hu
    let p2 := fun hu => k324 hu a1
    let p3 := fun hu => k176 hu a1
    let p4 := fun hu => k286 hu p3
    let p5 := of_not_ne (fun hu => k50 hu p2 p4)
    let p6 := fun hu => k224 hu p5
    let p7 := fun hu => k279 hu
    let p8 := fun hu => k322 hu a1
    let p9 := fun hu => k323 hu a1
    let p10 := of_not_ne (fun hu => k19 p8 p9 hu)
    let p11 := fun hu => k158 p10 hu
    let p12 := of_not_ne (fun hu => k47 a0 hu p11)
    let p13 := fun hu => k233 hu p12
    let p14 := of_not_ne (fun hu => k321 p5 p13 hu a0)
    let p15 := fun hu => k241 p14 hu
    let p16 := of_not_ne (fun hu => k49 hu p7 p15)
    let p17 := fun hu => k260 hu p16
    let p18 := fun hu => k235 hu p5
    let p19 := of_not_ne (fun hu => k35 p18 p13 hu)
    let p20 := fun hu => k231 p19 hu
    let p21 := of_not_ne (fun hu => k42 p17 hu p20)
    let p22 := fun hu => k220 hu p21
    let p23 := of_not_ne (fun hu => k32 p6 p22 hu)
    let p24 := fun hu => k223 p23 hu
    let p25 := of_not_ne (fun hu => k43 hu p1 p24)
    let p26 := fun hu => k187 hu p25
    let p27 := fun hu => k227 hu p16
    let p28 := fun hu => k218 p23 hu
    let p29 := of_not_ne (fun hu => k34 p27 hu p28)
    let p30 := fun hu => k186 hu p29
    let p31 := fun hu => k270 hu
    k24 p26 p30 p31
  have k326 : c 46 = 0 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k318 hu a1)
    let p1 := fun hu => k91 p0 hu
    let p2 := fun hu => k324 hu a1
    let p3 := fun hu => k176 hu a1
    let p4 := fun hu => k286 hu p3
    let p5 := of_not_ne (fun hu => k50 hu p2 p4)
    let p6 := fun hu => k224 hu p5
    let p7 := fun hu => k260 hu a0
    let p8 := fun hu => k322 hu a1
    let p9 := fun hu => k284 hu a0 p3
    let p10 := of_not_ne (fun hu => k19 p8 p9 hu)
    let p11 := of_not_ne (fun hu => k325 hu a1)
    let p12 := fun hu => k48 p11 hu
    let p13 := fun hu => k204 hu a0
    let p14 := of_not_ne (fun hu => k285 p10 p12 p13 hu)
    let p15 := fun hu => k231 p14 hu
    let p16 := of_not_ne (fun hu => k42 p7 hu p15)
    let p17 := fun hu => k220 hu p16
    let p18 := of_not_ne (fun hu => k32 p6 p17 hu)
    let p19 := fun hu => k223 p18 hu
    let p20 := of_not_ne (fun hu => k43 hu p1 p19)
    let p21 := fun hu => k187 hu p20
    let p22 := fun hu => k227 hu a0
    let p23 := fun hu => k218 p18 hu
    let p24 := of_not_ne (fun hu => k34 p22 hu p23)
    let p25 := fun hu => k186 hu p24
    let p26 := fun hu => k270 hu
    k24 p21 p25 p26
  have k327 : c 48 = 2 → False := fun a0 =>
    let p0 := fun hu => k324 hu a0
    let p1 := fun hu => k176 hu a0
    let p2 := fun hu => k286 hu p1
    let p3 := of_not_ne (fun hu => k50 hu p0 p2)
    let p4 := fun hu => k224 hu p3
    let p5 := of_not_ne (fun hu => k325 hu a0)
    let p6 := fun hu => k54 hu p5
    let p7 := fun hu => k326 hu a0
    let p8 := fun hu => k279 hu
    let p9 := of_not_ne (fun hu => k49 p7 p8 hu)
    let p10 := fun hu => k58 hu p9
    let p11 := of_not_ne (fun hu => k2 p6 hu p10)
    let p12 := fun hu => k53 p11 hu
    let p13 := of_not_ne (fun hu => k22 hu p12 p1)
    let p14 := fun hu => k103 hu p13
    let p15 := fun hu => k107 hu p9
    let p16 := of_not_ne (fun hu => k11 p14 hu p15)
    let p17 := fun hu => k93 hu p16
    let p18 := fun hu => k268 hu
    let p19 := of_not_ne (fun hu => k8 hu p17 p18)
    let p20 := fun hu => k94 p19 hu
    let p21 := fun hu => k189 hu p9
    let p22 := of_not_ne (fun hu => k25 p20 hu p21)
    let p23 := fun hu => k184 hu p22
    let p24 := fun hu => k270 hu
    let p25 := of_not_ne (fun hu => k24 hu p23 p24)
    let p26 := fun hu => k185 p25 hu
    let p27 := fun hu => k228 hu p9
    let p28 := of_not_ne (fun hu => k34 p26 hu p27)
    let p29 := fun hu => k217 hu p28
    let p30 := fun hu => k187 p25 hu
    let p31 := of_not_ne (fun hu => k318 hu a0)
    let p32 := fun hu => k91 p31 hu
    let p33 := of_not_ne (fun hu => k43 p30 p32 hu)
    let p34 := fun hu => k223 hu p33
    k32 p4 p29 p34
  have k328 : c 32 = 2 → c 45 ≠ 1 → c 47 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k234 a0 hu
    let p1 := of_not_ne (fun hu => k47 hu a1 p0)
    let p2 := fun hu => k238 hu p1
    let p3 := fun hu => k237 a0 hu
    let p4 := of_not_ne (fun hu => k50 a2 hu p3)
    let p5 := fun hu => k243 hu p4
    k36 p2 p5 a3
  have k329 : c 17 = 0 → c 20 ≠ 1 → c 30 ≠ 0 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k108 hu a0
    let p1 := of_not_ne (fun hu => k12 p0 hu a3)
    let p2 := fun hu => k111 p1 hu
    let p3 := fun hu => k150 a0 hu
    let p4 := of_not_ne (fun hu => k22 p3 a1 hu)
    let p5 := fun hu => k174 p4 hu
    k33 a2 p2 p5
  have k330 : c 17 = 1 → c 29 = 0 → c 46 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k154 a0 hu
    let p1 := fun hu => k205 hu a2
    let p2 := of_not_ne (fun hu => k28 hu p0 p1)
    let p3 := fun hu => k202 p2 hu
    let p4 := fun hu => k219 a1 hu
    let p5 := fun hu => k261 hu a2
    let p6 := of_not_ne (fun hu => k42 p4 hu p5)
    let p7 := fun hu => k230 hu p6
    let p8 := fun hu => k157 a0 hu
    let p9 := fun hu => k224 a1 hu
    let p10 := fun hu => k241 hu a2
    let p11 := fun hu => k328 hu p8 p9 p10
    k35 p3 p7 p11
  have k331 : c 31 = 1 → c 41 ≠ 1 → c 46 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k217 hu a0
    let p1 := fun hu => k186 hu a0
    let p2 := fun hu => k270 hu
    let p3 := of_not_ne (fun hu => k24 hu p1 p2)
    let p4 := fun hu => k187 p3 hu
    let p5 := of_not_ne (fun hu => k43 p4 a1 hu)
    let p6 := fun hu => k223 hu p5
    let p7 := of_not_ne (fun hu => k32 hu p0 p6)
    let p8 := fun hu => k224 p7 hu
    let p9 := fun hu => k183 p3 hu
    let p10 := fun hu => k189 hu a2
    let p11 := of_not_ne (fun hu => k25 p9 hu p10)
    let p12 := fun hu => k95 hu p11
    let p13 := fun hu => k268 hu
    let p14 := of_not_ne (fun hu => k8 hu p12 p13)
    let p15 := fun hu => k92 p14 hu
    let p16 := fun hu => k107 hu a2
    let p17 := of_not_ne (fun hu => k11 p15 hu p16)
    let p18 := fun hu => k104 p17 hu
    let p19 := fun hu => k96 p14 hu
    let p20 := fun hu => k114 hu a2
    let p21 := fun hu => k329 hu p18 p19 p20
    let p22 := fun hu => k330 hu p7 a2
    let p23 := of_not_ne (fun hu => k19 p21 p22 hu)
    let p24 := fun hu => k152 p23 hu
    let p25 := fun hu => k286 hu p24
    let p26 := of_not_ne (fun hu => k50 p8 hu p25)
    let p27 := fun hu => k243 hu p26
    let p28 := fun hu => k241 hu a2
    let p29 := of_not_ne (fun hu => k36 hu p27 p28)
    let p30 := fun hu => k238 p29 hu
    let p31 := of_not_ne (fun hu => k22 hu p18 p24)
    let p32 := fun hu => k52 hu p31
    let p33 := fun hu => k58 hu a2
    let p34 := of_not_ne (fun hu => k2 p32 hu p33)
    let p35 := fun hu => k55 p34 hu
    let p36 := fun hu => k158 p23 hu
    k47 p30 p35 p36
  have k332 : c 47 = 1 → c 29 ≠ 0 → c 41 ≠ 1 → c 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k259 hu a0
    let p1 := of_not_ne (fun hu => k41 hu p0 a3)
    let p2 := fun hu => k253 p1 hu
    let p3 := fun hu => k225 hu a0
    let p4 := of_not_ne (fun hu => k32 a1 p3 hu)
    let p5 := fun hu => k223 p4 hu
    k43 p2 a2 p5
  have k333 : c 47 = 2 → c 31 = 0 → c 46 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k185 hu a1
    let p1 := fun hu => k270 hu
    let p2 := of_not_ne (fun hu => k24 p0 hu p1)
    let p3 := fun hu => k184 p2 hu
    let p4 := fun hu => k189 hu a2
    let p5 := of_not_ne (fun hu => k25 hu p3 p4)
    let p6 := fun hu => k94 hu p5
    let p7 := fun hu => k268 hu
    let p8 := of_not_ne (fun hu => k8 p6 hu p7)
    let p9 := fun hu => k97 p8 hu
    let p10 := of_not_ne (fun hu => k286 a0 hu)
    let p11 := fun hu => k174 p10 hu
    let p12 := of_not_ne (fun hu => k33 hu p9 p11)
    let p13 := fun hu => k110 hu p12
    let p14 := fun hu => k114 hu a2
    let p15 := of_not_ne (fun hu => k12 p13 hu p14)
    let p16 := fun hu => k216 hu a1
    let p17 := fun hu => k226 hu a0
    let p18 := of_not_ne (fun hu => k32 p16 hu p17)
    let p19 := fun hu => k220 p18 hu
    let p20 := fun hu => k261 hu a2
    let p21 := of_not_ne (fun hu => k42 hu p19 p20)
    let p22 := fun hu => k229 hu p21
    let p23 := fun hu => k237 hu a0
    let p24 := of_not_ne (fun hu => k35 p22 hu p23)
    let p25 := fun hu => k203 hu p24
    let p26 := fun hu => k205 hu a2
    let p27 := of_not_ne (fun hu => k28 hu p25 p26)
    let p28 := fun hu => k153 hu p27
    let p29 := fun hu => k152 hu p10
    let p30 := of_not_ne (fun hu => k19 p28 hu p29)
    k109 p15 p30
  have k334 : c 17 = 0 → c 47 = 0 → c 46 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k153 a0 hu
    let p1 := fun hu => k205 hu a2
    let p2 := of_not_ne (fun hu => k28 p0 hu p1)
    let p3 := fun hu => k241 hu a2
    let p4 := fun hu => k156 a0 hu
    let p5 := of_not_ne (fun hu => k321 a1 hu p3 p4)
    k203 p2 p5
  have k335 : c 17 = 1 → c 20 ≠ 0 → c 30 ≠ 1 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k109 hu a0
    let p1 := of_not_ne (fun hu => k12 hu p0 a3)
    let p2 := fun hu => k110 p1 hu
    let p3 := fun hu => k151 a0 hu
    let p4 := of_not_ne (fun hu => k22 a1 p3 hu)
    let p5 := fun hu => k174 p4 hu
    k33 p2 a2 p5
  have k336 : c 41 ≠ 1 → c 46 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k331 hu a0 a1
    let p1 := fun hu => k228 hu a1
    let p2 := of_not_ne (fun hu => k34 hu p0 p1)
    let p3 := fun hu => k216 hu p2
    let p4 := fun hu => k257 hu a1
    let p5 := fun hu => k332 hu p3 a0 p4
    let p6 := fun hu => k333 hu p2 a1
    let p7 := of_not_ne (fun hu => k50 hu p5 p6)
    let p8 := fun hu => k242 hu p7
    let p9 := fun hu => k241 hu a1
    let p10 := of_not_ne (fun hu => k36 p8 hu p9)
    let p11 := fun hu => k239 p10 hu
    let p12 := fun hu => k334 hu p7 a1
    let p13 := fun hu => k185 hu p2
    let p14 := fun hu => k270 hu
    let p15 := of_not_ne (fun hu => k24 p13 hu p14)
    let p16 := fun hu => k184 p15 hu
    let p17 := fun hu => k189 hu a1
    let p18 := of_not_ne (fun hu => k25 hu p16 p17)
    let p19 := fun hu => k94 hu p18
    let p20 := fun hu => k268 hu
    let p21 := of_not_ne (fun hu => k8 p19 hu p20)
    let p22 := fun hu => k93 p21 hu
    let p23 := fun hu => k107 hu a1
    let p24 := of_not_ne (fun hu => k11 hu p22 p23)
    let p25 := fun hu => k103 p24 hu
    let p26 := fun hu => k97 p21 hu
    let p27 := fun hu => k114 hu a1
    let p28 := fun hu => k335 hu p25 p26 p27
    let p29 := of_not_ne (fun hu => k19 p12 p28 hu)
    let p30 := fun hu => k158 p29 hu
    let p31 := of_not_ne (fun hu => k47 hu p11 p30)
    let p32 := fun hu => k54 hu p31
    let p33 := fun hu => k152 p29 hu
    let p34 := of_not_ne (fun hu => k22 p25 hu p33)
    let p35 := fun hu => k53 hu p34
    let p36 := fun hu => k58 hu a1
    k2 p32 p35 p36
  have k337 : c 17 = 2 → c 46 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k336 hu a1)
    let p1 := fun hu => k254 hu p0
    let p2 := fun hu => k257 hu a1
    let p3 := of_not_ne (fun hu => k41 hu p1 p2)
    let p4 := fun hu => k258 p3 hu
    let p5 := fun hu => k152 a0 hu
    let p6 := fun hu => k286 hu p5
    let p7 := of_not_ne (fun hu => k50 p4 hu p6)
    let p8 := fun hu => k243 hu p7
    let p9 := fun hu => k241 hu a1
    let p10 := of_not_ne (fun hu => k36 hu p8 p9)
    let p11 := fun hu => k238 p10 hu
    let p12 := fun hu => k158 a0 hu
    let p13 := of_not_ne (fun hu => k47 p11 hu p12)
    let p14 := fun hu => k55 hu p13
    let p15 := fun hu => k58 hu a1
    let p16 := of_not_ne (fun hu => k2 hu p14 p15)
    let p17 := fun hu => k188 hu p0
    let p18 := fun hu => k270 hu
    let p19 := of_not_ne (fun hu => k24 hu p17 p18)
    let p20 := fun hu => k183 p19 hu
    let p21 := fun hu => k189 hu a1
    let p22 := of_not_ne (fun hu => k25 p20 hu p21)
    let p23 := fun hu => k95 hu p22
    let p24 := fun hu => k268 hu
    let p25 := of_not_ne (fun hu => k8 hu p23 p24)
    let p26 := fun hu => k92 p25 hu
    let p27 := fun hu => k107 hu a1
    let p28 := of_not_ne (fun hu => k11 p26 hu p27)
    let p29 := fun hu => k104 p28 hu
    let p30 := of_not_ne (fun hu => k22 hu p29 p5)
    k52 p16 p30
  have k338 : c 46 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k336 hu a0)
    let p1 := fun hu => k188 hu p0
    let p2 := fun hu => k270 hu
    let p3 := of_not_ne (fun hu => k24 hu p1 p2)
    let p4 := fun hu => k183 p3 hu
    let p5 := fun hu => k189 hu a0
    let p6 := of_not_ne (fun hu => k25 p4 hu p5)
    let p7 := fun hu => k95 hu p6
    let p8 := fun hu => k268 hu
    let p9 := of_not_ne (fun hu => k8 hu p7 p8)
    let p10 := fun hu => k92 p9 hu
    let p11 := fun hu => k107 hu a0
    let p12 := of_not_ne (fun hu => k11 p10 hu p11)
    let p13 := fun hu => k104 p12 hu
    let p14 := fun hu => k96 p9 hu
    let p15 := fun hu => k114 hu a0
    let p16 := fun hu => k329 hu p13 p14 p15
    let p17 := fun hu => k337 hu a0
    let p18 := of_not_ne (fun hu => k19 p16 hu p17)
    let p19 := fun hu => k154 p18 hu
    let p20 := fun hu => k205 hu a0
    let p21 := of_not_ne (fun hu => k28 hu p19 p20)
    let p22 := fun hu => k202 p21 hu
    let p23 := fun hu => k157 p18 hu
    let p24 := fun hu => k254 hu p0
    let p25 := fun hu => k257 hu a0
    let p26 := of_not_ne (fun hu => k41 hu p24 p25)
    let p27 := fun hu => k258 p26 hu
    let p28 := fun hu => k241 hu a0
    let p29 := fun hu => k328 hu p23 p27 p28
    let p30 := of_not_ne (fun hu => k35 p22 hu p29)
    let p31 := fun hu => k330 p18 hu a0
    let p32 := fun hu => k222 hu p0
    let p33 := of_not_ne (fun hu => k32 p31 p32 hu)
    let p34 := fun hu => k226 p33 hu
    let p35 := of_not_ne (fun hu => k50 p27 hu p34)
    k236 p30 p35
  have k339 : c 46 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k279 hu
    let p1 := fun hu => k338 hu
    k49 a0 p0 p1
  have k340 : c 0 = 0 → False := fun a0 =>
    let p0 := fun hu => k57 a0 hu
    k339 p0
  have k341 : c 7 = 0 → False := fun a0 =>
    let p0 := fun hu => k102 a0 hu
    k339 p0
  have k342 : c 8 = 0 → False := fun a0 =>
    let p0 := fun hu => k106 a0 hu
    k339 p0
  have k343 : c 26 = 0 → False := fun a0 =>
    let p0 := fun hu => k204 a0 hu
    k339 p0
  have k344 : c 31 = 0 → False := fun a0 =>
    let p0 := fun hu => k227 a0 hu
    k339 p0
  have k345 : c 40 = 0 → False := fun a0 =>
    let p0 := fun hu => k260 a0 hu
    k339 p0
  have k346 : c 7 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k341 hu
    let p1 := fun hu => k269 hu
    k10 p0 a0 p1
  have k347 : c 30 = 1 → False := fun a0 =>
    let p0 := fun hu => k101 hu a0
    k346 p0
  have k348 : c 12 = 0 → c 18 ≠ 0 → c 42 ≠ 2 → c 4 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k130 a0 hu
    let p1 := of_not_ne (fun hu => k44 p0 hu a2)
    let p2 := fun hu => k163 hu p1
    let p3 := fun hu => k85 hu a0
    let p4 := of_not_ne (fun hu => k7 p3 a3 hu)
    let p5 := fun hu => k88 p4 hu
    k20 a1 p2 p5
  have k349 : c 24 = 0 → c 43 = 2 → c 4 ≠ 1 → c 48 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k250 hu a3
    let p1 := fun hu => k159 hu a0
    let p2 := fun hu => k264 hu a1
    let p3 := fun hu => k348 hu p1 p2 a2
    let p4 := fun hu => k190 a0 hu
    let p5 := fun hu => k79 hu a1
    let p6 := fun hu => k287 hu p4 p5
    let p7 := of_not_ne (fun hu => k14 p3 hu p6)
    let p8 := of_not_ne (fun hu => k317 p7 hu p4 p2)
    let p9 := fun hu => k207 p8 hu
    let p10 := fun hu => k247 hu a1
    let p11 := of_not_ne (fun hu => k37 hu p9 p10)
    let p12 := fun hu => k165 hu p11
    let p13 := fun hu => k196 a0 hu
    let p14 := fun hu => k213 p8 hu
    let p15 := of_not_ne (fun hu => k46 p13 p14 hu)
    let p16 := fun hu => k172 hu p15
    let p17 := of_not_ne (fun hu => k21 p12 hu p16)
    let p18 := fun hu => k169 p17 hu
    let p19 := fun hu => k63 hu p11
    let p20 := fun hu => k134 hu a3
    let p21 := fun hu => k277 hu
    let p22 := of_not_ne (fun hu => k15 p20 hu p21)
    let p23 := fun hu => k60 hu p22
    let p24 := of_not_ne (fun hu => k3 p19 p23 hu)
    let p25 := fun hu => k68 p24 hu
    k40 p0 p18 p25
  have k350 : c 19 = 2 → c 21 ≠ 2 → c 44 ≠ 1 → c 11 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k172 a0 hu
    let p1 := of_not_ne (fun hu => k46 hu a2 p0)
    let p2 := fun hu => k180 hu p1
    let p3 := fun hu => k118 hu a0
    let p4 := of_not_ne (fun hu => k13 a3 hu p3)
    let p5 := fun hu => k120 p4 hu
    k23 p2 p5 a1
  have k351 : c 19 = 1 → c 34 ≠ 2 → c 48 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k166 a0 hu
    let p1 := of_not_ne (fun hu => k37 hu p0 a1)
    let p2 := fun hu => k63 hu p1
    let p3 := fun hu => k134 hu a2
    let p4 := fun hu => k277 hu
    let p5 := of_not_ne (fun hu => k15 p3 hu p4)
    let p6 := fun hu => k60 hu p5
    let p7 := fun hu => k250 hu a2
    let p8 := fun hu => k169 a0 hu
    let p9 := of_not_ne (fun hu => k40 p7 p8 hu)
    let p10 := fun hu => k68 hu p9
    k3 p2 p6 p10
  have k352 : c 42 = 0 → c 19 ≠ 1 → c 44 ≠ 1 → c 37 ≠ 1 → c 18 ≠ 1 → c 34 ≠ 2 → c 4 ≠ 1 → c 11 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k209 hu a0
    let p1 := fun hu => k162 hu a0
    let p2 := of_not_ne (fun hu => k20 p1 a4 hu)
    let p3 := fun hu => k88 hu p2
    let p4 := of_not_ne (fun hu => k7 hu a6 p3)
    let p5 := fun hu => k89 p4 hu
    let p6 := of_not_ne (fun hu => k39 p5 a3 hu)
    let p7 := fun hu => k179 hu p6
    let p8 := fun hu => k350 hu p7 a2 a7
    let p9 := of_not_ne (fun hu => k21 hu a1 p8)
    let p10 := fun hu => k165 p9 hu
    let p11 := of_not_ne (fun hu => k37 p10 hu a5)
    let p12 := fun hu => k207 hu p11
    let p13 := fun hu => k170 p9 hu
    let p14 := of_not_ne (fun hu => k46 p13 a2 hu)
    let p15 := fun hu => k214 hu p14
    k29 p0 p12 p15
  have k353 : c 12 = 0 → c 27 ≠ 1 → c 44 ≠ 1 → c 37 ≠ 1 → c 25 ≠ 1 → c 4 ≠ 1 → c 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k85 hu a0
    let p1 := of_not_ne (fun hu => k7 p0 a5 hu)
    let p2 := fun hu => k90 p1 hu
    let p3 := of_not_ne (fun hu => k39 hu a3 p2)
    let p4 := fun hu => k139 hu p3
    let p5 := fun hu => k272 hu
    let p6 := of_not_ne (fun hu => k16 p4 p5 hu)
    let p7 := fun hu => k137 p6 hu
    let p8 := of_not_ne (fun hu => k18 a6 hu p7)
    let p9 := fun hu => k177 hu p3
    let p10 := fun hu => k125 a0 hu
    let p11 := of_not_ne (fun hu => k27 p10 a4 hu)
    let p12 := fun hu => k201 p11 hu
    let p13 := of_not_ne (fun hu => k29 hu a1 p12)
    let p14 := fun hu => k212 p13 hu
    let p15 := of_not_ne (fun hu => k46 p14 a2 hu)
    let p16 := fun hu => k182 hu p15
    let p17 := of_not_ne (fun hu => k23 p9 hu p16)
    k146 p8 p17
  have k354 : c 43 = 2 → c 4 ≠ 1 → c 48 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k247 hu a0
    let p1 := fun hu => k351 hu p0 a2
    let p2 := fun hu => k349 hu a0 a1 a2
    let p3 := fun hu => k315 hu a0 a1
    let p4 := of_not_ne (fun hu => k26 p2 hu p3)
    let p5 := fun hu => k197 p4 hu
    let p6 := fun hu => k194 p4 hu
    let p7 := fun hu => k160 hu p4
    let p8 := fun hu => k122 hu a2
    let p9 := fun hu => k352 hu p1 p5 p6 p7 p0 a1 p8
    let p10 := fun hu => k264 hu a0
    let p11 := of_not_ne (fun hu => k44 p9 hu p10)
    let p12 := fun hu => k210 hu p11
    let p13 := fun hu => k191 p4 hu
    let p14 := fun hu => k147 hu a2
    let p15 := fun hu => k353 hu p12 p5 p6 p13 a1 p14
    let p16 := fun hu => k131 hu p11
    let p17 := of_not_ne (fun hu => k14 p15 p16 hu)
    let p18 := fun hu => k86 hu p17
    let p19 := of_not_ne (fun hu => k7 hu a1 p18)
    let p20 := fun hu => k89 p19 hu
    let p21 := of_not_ne (fun hu => k39 p20 p6 hu)
    let p22 := fun hu => k179 hu p21
    let p23 := fun hu => k350 hu p22 p5 p8
    let p24 := of_not_ne (fun hu => k21 hu p1 p23)
    let p25 := fun hu => k79 hu a0
    let p26 := of_not_ne (fun hu => k287 p17 hu p25)
    let p27 := fun hu => k199 p26 hu
    let p28 := of_not_ne (fun hu => k29 p27 p12 hu)
    let p29 := fun hu => k214 p28 hu
    let p30 := of_not_ne (fun hu => k46 hu p5 p29)
    k170 p24 p30
  have k355 : c 37 = 2 → c 18 ≠ 1 → c 44 = 0 → c 44 ≠ 1 → c 4 ≠ 1 → c 48 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k212 hu a2
    let p1 := fun hu => k170 hu a2
    let p2 := fun hu => k179 hu a0
    let p3 := fun hu => k122 hu a5
    let p4 := fun hu => k350 hu p2 a3 p3
    let p5 := of_not_ne (fun hu => k21 p1 hu p4)
    let p6 := of_not_ne (fun hu => k351 p5 hu a5)
    let p7 := fun hu => k208 hu p6
    let p8 := of_not_ne (fun hu => k29 p0 hu p7)
    let p9 := fun hu => k210 p8 hu
    let p10 := fun hu => k90 hu a0
    let p11 := of_not_ne (fun hu => k7 hu a4 p10)
    let p12 := fun hu => k87 p11 hu
    let p13 := of_not_ne (fun hu => k20 p12 a1 hu)
    let p14 := fun hu => k164 p13 hu
    let p15 := of_not_ne (fun hu => k44 hu p9 p14)
    let p16 := fun hu => k262 p15 hu
    let p17 := fun hu => k134 hu a5
    let p18 := fun hu => k277 hu
    let p19 := of_not_ne (fun hu => k15 p17 hu p18)
    let p20 := fun hu => k60 hu p19
    let p21 := fun hu => k65 hu p6
    let p22 := of_not_ne (fun hu => k3 hu p20 p21)
    let p23 := fun hu => k61 p22 hu
    let p24 := fun hu => k278 hu
    let p25 := of_not_ne (fun hu => k17 p23 hu p24)
    let p26 := fun hu => k144 p25 hu
    let p27 := fun hu => k354 hu a4 a5
    k45 p16 p26 p27
  have k356 : c 24 = 1 → c 44 ≠ 2 → c 44 ≠ 1 → c 4 ≠ 1 → c 48 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k46 hu a2 a1)
    let p1 := fun hu => k170 hu p0
    let p2 := fun hu => k122 hu a4
    let p3 := fun hu => k180 hu p0
    let p4 := fun hu => k147 hu a4
    let p5 := fun hu => k194 a0 hu
    let p6 := fun hu => k160 hu a0
    let p7 := fun hu => k355 hu p6 p0 a2 a3 a4
    let p8 := of_not_ne (fun hu => k39 hu p5 p7)
    let p9 := fun hu => k139 hu p8
    let p10 := fun hu => k272 hu
    let p11 := of_not_ne (fun hu => k16 p9 p10 hu)
    let p12 := fun hu => k137 p11 hu
    let p13 := of_not_ne (fun hu => k18 p4 hu p12)
    let p14 := fun hu => k146 p13 hu
    let p15 := of_not_ne (fun hu => k23 p3 p14 hu)
    let p16 := fun hu => k121 hu p15
    let p17 := of_not_ne (fun hu => k13 p2 hu p16)
    let p18 := fun hu => k117 p17 hu
    let p19 := of_not_ne (fun hu => k306 a0 p5 hu a1 a3 p12)
    let p20 := fun hu => k69 hu p19
    let p21 := fun hu => k290 hu p20
    let p22 := fun hu => k354 hu a3 a4
    let p23 := of_not_ne (fun hu => k45 hu p21 p22)
    let p24 := fun hu => k245 hu p23
    let p25 := fun hu => k212 hu p0
    let p26 := of_not_ne (fun hu => k311 a0 p5 p25 hu a1 a3 p12)
    let p27 := fun hu => k211 hu p26
    let p28 := of_not_ne (fun hu => k29 p25 hu p27)
    let p29 := fun hu => k207 p28 hu
    let p30 := of_not_ne (fun hu => k37 p24 p29 hu)
    let p31 := fun hu => k167 hu p30
    k21 p1 p18 p31
  have k357 : c 44 ≠ 2 → c 44 ≠ 1 → c 4 ≠ 1 → c 48 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k46 hu a1 a0)
    let p1 := fun hu => k180 hu p0
    let p2 := fun hu => k122 hu a3
    let p3 := fun hu => k170 hu p0
    let p4 := fun hu => k356 hu a0 a1 a2 a3
    let p5 := fun hu => k307 p0 p4 hu
    let p6 := fun hu => k354 hu a2 a3
    let p7 := of_not_ne (fun hu => k45 hu p5 p6)
    let p8 := fun hu => k245 hu p7
    let p9 := of_not_ne (fun hu => k304 p4 hu p7 a2)
    let p10 := fun hu => k207 p9 hu
    let p11 := of_not_ne (fun hu => k37 p8 p10 hu)
    let p12 := fun hu => k167 hu p11
    let p13 := of_not_ne (fun hu => k21 p3 hu p12)
    let p14 := fun hu => k117 hu p13
    let p15 := of_not_ne (fun hu => k13 p2 p14 hu)
    let p16 := fun hu => k121 p15 hu
    let p17 := of_not_ne (fun hu => k23 p1 hu p16)
    let p18 := fun hu => k178 p17 hu
    let p19 := fun hu => k196 hu p0
    let p20 := of_not_ne (fun hu => k26 p19 p4 hu)
    let p21 := fun hu => k195 p20 hu
    let p22 := of_not_ne (fun hu => k39 hu p18 p21)
    let p23 := fun hu => k139 hu p22
    let p24 := fun hu => k272 hu
    let p25 := fun hu => k147 hu a3
    let p26 := fun hu => k146 hu p17
    let p27 := of_not_ne (fun hu => k18 p25 p26 hu)
    let p28 := fun hu => k137 hu p27
    k16 p23 p24 p28
  have k358 : c 43 = 0 → c 2 ≠ 2 → c 42 ≠ 1 → c 18 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k77 hu a0
    let p1 := of_not_ne (fun hu => k4 p0 hu a1)
    let p2 := fun hu => k70 p1 hu
    let p3 := fun hu => k262 hu a0
    let p4 := of_not_ne (fun hu => k44 p3 a2 hu)
    let p5 := fun hu => k164 hu p4
    k20 a3 p2 p5
  have k359 : c 27 = 1 → c 24 = 0 → c 19 ≠ 2 → c 43 ≠ 2 → c 48 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k190 a1 hu
    let p1 := fun hu => k200 hu a0
    let p2 := of_not_ne (fun hu => k27 p0 p1 hu)
    let p3 := fun hu => k74 hu p2
    let p4 := fun hu => k210 a0 hu
    let p5 := fun hu => k159 hu a1
    let p6 := fun hu => k358 hu p3 p4 p5
    let p7 := of_not_ne (fun hu => k45 p6 hu a3)
    let p8 := fun hu => k144 hu p7
    let p9 := fun hu => k278 hu
    let p10 := of_not_ne (fun hu => k17 hu p8 p9)
    let p11 := fun hu => k61 hu p10
    let p12 := fun hu => k134 hu a4
    let p13 := fun hu => k277 hu
    let p14 := of_not_ne (fun hu => k15 p12 hu p13)
    let p15 := fun hu => k60 hu p14
    let p16 := of_not_ne (fun hu => k3 p11 p15 hu)
    let p17 := fun hu => k65 p16 hu
    let p18 := fun hu => k351 hu p17 a4
    let p19 := of_not_ne (fun hu => k21 hu p18 a2)
    let p20 := fun hu => k207 a0 hu
    let p21 := of_not_ne (fun hu => k37 hu p20 p17)
    k165 p19 p21
  have k360 : c 24 ≠ 1 → c 44 = 2 → c 4 ≠ 1 → c 48 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k198 hu a1
    let p1 := of_not_ne (fun hu => k26 hu a0 p0)
    let p2 := fun hu => k172 hu a1
    let p3 := fun hu => k354 hu a2 a3
    let p4 := fun hu => k359 hu p1 p2 p3 a3
    let p5 := fun hu => k304 a0 p4 hu a2
    let p6 := of_not_ne (fun hu => k45 p5 hu p3)
    let p7 := fun hu => k144 hu p6
    let p8 := fun hu => k278 hu
    let p9 := of_not_ne (fun hu => k17 hu p7 p8)
    let p10 := fun hu => k61 hu p9
    let p11 := fun hu => k134 hu a3
    let p12 := fun hu => k277 hu
    let p13 := of_not_ne (fun hu => k15 p11 hu p12)
    let p14 := fun hu => k60 hu p13
    let p15 := fun hu => k214 hu a1
    let p16 := of_not_ne (fun hu => k29 hu p4 p15)
    let p17 := fun hu => k206 p16 hu
    let p18 := fun hu => k246 hu p6
    let p19 := of_not_ne (fun hu => k37 p17 p18 hu)
    let p20 := fun hu => k65 hu p19
    k3 p10 p14 p20
  have k361 : c 37 = 0 → c 21 ≠ 2 → c 16 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k177 hu a0
    let p1 := of_not_ne (fun hu => k23 p0 hu a1)
    let p2 := fun hu => k146 hu p1
    let p3 := fun hu => k139 hu a0
    let p4 := fun hu => k272 hu
    let p5 := of_not_ne (fun hu => k16 p3 p4 hu)
    let p6 := fun hu => k137 p5 hu
    k18 a2 p2 p6
  have k362 : c 27 ≠ 1 → c 42 ≠ 2 → c 2 ≠ 2 → c 12 ≠ 0 → c 27 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k29 hu a0 a4)
    let p1 := fun hu => k199 hu p0
    let p2 := fun hu => k317 hu a0 p1 a1
    let p3 := fun hu => k287 hu p1 a2
    k14 a3 p2 p3
  have k363 : c 44 ≠ 1 → c 4 ≠ 1 → c 48 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k357 hu a0 a1 a2)
    let p1 := fun hu => k182 hu p0
    let p2 := fun hu => k147 hu a2
    let p3 := fun hu => k361 hu p1 p2
    let p4 := of_not_ne (fun hu => k360 hu p0 a1 a2)
    let p5 := fun hu => k194 p4 hu
    let p6 := of_not_ne (fun hu => k39 p3 p5 hu)
    let p7 := fun hu => k90 hu p6
    let p8 := of_not_ne (fun hu => k7 hu a1 p7)
    let p9 := fun hu => k87 p8 hu
    let p10 := fun hu => k160 hu p4
    let p11 := of_not_ne (fun hu => k20 p9 p10 hu)
    let p12 := fun hu => k164 p11 hu
    let p13 := fun hu => k71 hu p11
    let p14 := fun hu => k85 p8 hu
    let p15 := fun hu => k214 hu p0
    let p16 := of_not_ne (fun hu => k362 hu p12 p13 p14 p15)
    let p17 := fun hu => k210 p16 hu
    let p18 := of_not_ne (fun hu => k44 hu p17 p12)
    let p19 := fun hu => k358 hu p13 p17 p9
    let p20 := fun hu => k354 hu a1 a2
    let p21 := of_not_ne (fun hu => k45 p19 hu p20)
    let p22 := fun hu => k144 hu p21
    let p23 := fun hu => k278 hu
    let p24 := of_not_ne (fun hu => k17 hu p22 p23)
    let p25 := fun hu => k61 hu p24
    let p26 := fun hu => k134 hu a2
    let p27 := fun hu => k277 hu
    let p28 := of_not_ne (fun hu => k15 p26 hu p27)
    let p29 := fun hu => k60 hu p28
    let p30 := of_not_ne (fun hu => k3 p25 p29 hu)
    let p31 := fun hu => k65 p30 hu
    let p32 := fun hu => k351 hu p31 a2
    let p33 := fun hu => k122 hu a2
    k352 p18 p32 a0 p5 p10 p31 a1 p33
  have k364 : c 4 ≠ 1 → c 48 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k363 hu a0 a1)
    let p1 := fun hu => k197 hu p0
    let p2 := fun hu => k213 hu p0
    let p3 := fun hu => k304 p1 p2 hu a0
    let p4 := fun hu => k354 hu a0 a1
    let p5 := of_not_ne (fun hu => k45 p3 hu p4)
    let p6 := fun hu => k144 hu p5
    let p7 := fun hu => k278 hu
    let p8 := of_not_ne (fun hu => k17 hu p6 p7)
    let p9 := fun hu => k61 hu p8
    let p10 := fun hu => k134 hu a1
    let p11 := fun hu => k277 hu
    let p12 := of_not_ne (fun hu => k15 p10 hu p11)
    let p13 := fun hu => k60 hu p12
    let p14 := of_not_ne (fun hu => k309 p0 p5 hu)
    let p15 := fun hu => k68 hu p14
    k3 p9 p13 p15
  have k365 : c 20 ≠ 2 → c 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k339 hu)
    let p1 := fun hu => k284 hu p0 a0
    let p2 := of_not_ne (fun hu => k19 hu p1 a1)
    let p3 := fun hu => k150 p2 hu
    let p4 := of_not_ne (fun hu => k22 p3 hu a0)
    let p5 := fun hu => k175 p4 hu
    let p6 := fun hu => k327 hu
    let p7 := of_not_ne (fun hu => k51 hu p5 p6)
    let p8 := of_not_ne (fun hu => k364 hu p7)
    let p9 := fun hu => k91 p8 hu
    let p10 := fun hu => k319 hu p0 p9
    let p11 := fun hu => k286 hu a0
    let p12 := of_not_ne (fun hu => k50 hu p10 p11)
    let p13 := fun hu => k224 hu p12
    let p14 := fun hu => k345 hu
    let p15 := fun hu => k235 hu p12
    let p16 := fun hu => k156 p2 hu
    let p17 := fun hu => k340 hu
    let p18 := fun hu => k53 hu p4
    let p19 := of_not_ne (fun hu => k2 p17 p18 hu)
    let p20 := fun hu => k56 p19 hu
    let p21 := of_not_ne (fun hu => k47 p16 hu p20)
    let p22 := fun hu => k233 hu p21
    let p23 := of_not_ne (fun hu => k35 p15 p22 hu)
    let p24 := fun hu => k231 p23 hu
    let p25 := of_not_ne (fun hu => k42 p14 hu p24)
    let p26 := fun hu => k220 hu p25
    let p27 := of_not_ne (fun hu => k32 p13 p26 hu)
    let p28 := fun hu => k223 p27 hu
    let p29 := of_not_ne (fun hu => k43 hu p9 p28)
    let p30 := fun hu => k187 hu p29
    let p31 := fun hu => k344 hu
    let p32 := fun hu => k218 p27 hu
    let p33 := of_not_ne (fun hu => k34 p31 hu p32)
    let p34 := fun hu => k186 hu p33
    let p35 := fun hu => k270 hu
    k24 p30 p34 p35
  have k366 : c 20 = 2 → False := fun a0 =>
    let p0 := fun hu => k347 hu
    let p1 := fun hu => k174 a0 hu
    let p2 := of_not_ne (fun hu => k33 hu p0 p1)
    let p3 := fun hu => k96 hu p2
    let p4 := fun hu => k342 hu
    let p5 := fun hu => k105 hu a0
    let p6 := of_not_ne (fun hu => k11 p4 hu p5)
    let p7 := fun hu => k93 hu p6
    let p8 := fun hu => k268 hu
    k8 p3 p7 p8
  have k367 : c 47 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k286 a0 hu)
    k366 p0
  have k368 : c 26 = 2 → False := fun a0 =>
    let p0 := fun hu => k155 hu a0
    let p1 := of_not_ne (fun hu => k365 hu p0)
    k366 p1
  have k369 : c 26 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k343 hu
    let p1 := fun hu => k368 hu
    k28 p0 a0 p1
  have k370 : c 32 = 1 → False := fun a0 =>
    let p0 := fun hu => k203 hu a0
    k369 p0
  have k371 : c 41 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k339 hu)
    let p1 := fun hu => k319 hu p0 a0
    let p2 := fun hu => k367 hu
    let p3 := of_not_ne (fun hu => k50 hu p1 p2)
    let p4 := fun hu => k224 hu p3
    let p5 := fun hu => k345 hu
    let p6 := fun hu => k235 hu p3
    let p7 := fun hu => k370 hu
    let p8 := of_not_ne (fun hu => k35 p6 p7 hu)
    let p9 := fun hu => k231 p8 hu
    let p10 := of_not_ne (fun hu => k42 p5 hu p9)
    let p11 := fun hu => k220 hu p10
    let p12 := of_not_ne (fun hu => k32 p4 p11 hu)
    let p13 := fun hu => k223 p12 hu
    let p14 := of_not_ne (fun hu => k43 hu a0 p13)
    let p15 := fun hu => k187 hu p14
    let p16 := fun hu => k344 hu
    let p17 := fun hu => k218 p12 hu
    let p18 := of_not_ne (fun hu => k34 p16 hu p17)
    let p19 := fun hu => k186 hu p18
    let p20 := fun hu => k270 hu
    k24 p15 p19 p20
  have k372 : c 4 = 1 → False := fun a0 =>
    let p0 := fun hu => k91 a0 hu
    k371 p0
  have k373 : c 48 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k364 hu a0)
    k372 p0
  have k374 : c 48 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k373 hu
    let p1 := fun hu => k327 hu
    k51 p0 a0 p1
  have k375 : c 6 = 1 → False := fun a0 =>
    let p0 := fun hu => k100 a0 hu
    k374 p0
  have k376 : c 11 = 1 → False := fun a0 =>
    let p0 := fun hu => k123 a0 hu
    k374 p0
  have k377 : c 13 = 1 → False := fun a0 =>
    let p0 := fun hu => k135 a0 hu
    k374 p0
  have k378 : c 16 = 1 → False := fun a0 =>
    let p0 := fun hu => k148 a0 hu
    k374 p0
  have k379 : c 38 = 1 → False := fun a0 =>
    let p0 := fun hu => k251 a0 hu
    k374 p0
  have k380 : c 6 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k375 hu
    let p1 := fun hu => k276 hu
    k9 a0 p0 p1
  have k381 : c 13 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k377 hu
    let p1 := fun hu => k277 hu
    k15 a0 p0 p1
  have k382 : c 14 = 0 → False := fun a0 =>
    let p0 := fun hu => k98 hu a0
    k380 p0
  have k383 : c 1 = 0 → False := fun a0 =>
    let p0 := fun hu => k59 a0 hu
    k381 p0
  have k384 : c 14 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k382 hu
    let p1 := fun hu => k272 hu
    k16 p0 p1 a0
  have k385 : c 16 = 2 → False := fun a0 =>
    let p0 := fun hu => k137 hu a0
    k384 p0
  have k386 : c 37 = 2 → False := fun a0 =>
    let p0 := fun hu => k140 hu a0
    k384 p0
  have k387 : c 16 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k378 hu
    let p1 := fun hu => k385 hu
    k18 a0 p0 p1
  have k388 : c 21 = 0 → False := fun a0 =>
    let p0 := fun hu => k145 hu a0
    k387 p0
  have k389 : c 44 = 1 → c 19 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k171 hu a0
    let p1 := of_not_ne (fun hu => k21 hu p0 a1)
    let p2 := fun hu => k116 hu p1
    let p3 := fun hu => k376 hu
    let p4 := fun hu => k388 hu
    let p5 := fun hu => k181 hu a0
    let p6 := of_not_ne (fun hu => k23 p4 p5 hu)
    let p7 := fun hu => k121 hu p6
    k13 p2 p3 p7
  have k390 : c 43 = 1 → c 27 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k290 a0 hu)
    let p1 := fun hu => k69 p0 hu
    let p2 := fun hu => k308 hu a0
    let p3 := of_not_ne (fun hu => k29 hu a1 p2)
    let p4 := fun hu => k209 p3 hu
    let p5 := fun hu => k263 hu a0
    let p6 := of_not_ne (fun hu => k44 p4 p5 hu)
    let p7 := fun hu => k164 hu p6
    let p8 := of_not_ne (fun hu => k20 p1 hu p7)
    let p9 := fun hu => k160 p8 hu
    let p10 := fun hu => k212 p3 hu
    let p11 := fun hu => k206 p3 hu
    let p12 := fun hu => k246 hu a0
    let p13 := of_not_ne (fun hu => k37 p11 p12 hu)
    let p14 := fun hu => k167 hu p13
    let p15 := fun hu => k389 hu p14
    let p16 := of_not_ne (fun hu => k46 p10 p15 hu)
    let p17 := fun hu => k198 hu p16
    let p18 := of_not_ne (fun hu => k26 hu p9 p17)
    let p19 := fun hu => k193 p18 hu
    let p20 := fun hu => k388 hu
    let p21 := fun hu => k182 hu p16
    let p22 := of_not_ne (fun hu => k23 p20 hu p21)
    let p23 := fun hu => k178 p22 hu
    let p24 := fun hu => k386 hu
    k39 p19 p23 p24
  have k391 : c 43 = 0 → c 27 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k379 hu
    let p1 := fun hu => k383 hu
    let p2 := fun hu => k143 hu a0
    let p3 := fun hu => k278 hu
    let p4 := of_not_ne (fun hu => k17 p2 hu p3)
    let p5 := fun hu => k62 hu p4
    let p6 := of_not_ne (fun hu => k3 p1 p5 hu)
    let p7 := fun hu => k68 p6 hu
    let p8 := of_not_ne (fun hu => k40 hu p0 p7)
    let p9 := fun hu => k168 hu p8
    let p10 := fun hu => k245 hu a0
    let p11 := fun hu => k65 p6 hu
    let p12 := of_not_ne (fun hu => k37 p10 hu p11)
    let p13 := fun hu => k166 hu p12
    let p14 := of_not_ne (fun hu => k21 p9 p13 hu)
    let p15 := fun hu => k372 hu
    let p16 := of_not_ne (fun hu => k304 hu a1 a0 p15)
    let p17 := fun hu => k194 p16 hu
    let p18 := fun hu => k386 hu
    let p19 := of_not_ne (fun hu => k39 hu p17 p18)
    let p20 := of_not_ne (fun hu => k302 p19 a1 a0 hu p15)
    k172 p14 p20
  have k392 : c 34 = 1 → c 19 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k166 hu a0
    let p1 := of_not_ne (fun hu => k21 hu p0 a1)
    let p2 := fun hu => k168 p1 hu
    let p3 := fun hu => k379 hu
    let p4 := fun hu => k383 hu
    let p5 := fun hu => k64 hu a0
    let p6 := of_not_ne (fun hu => k3 p4 p5 hu)
    let p7 := fun hu => k68 p6 hu
    k40 p2 p3 p7
  have k393 : c 19 ≠ 2 → c 27 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k391 hu a1
    let p1 := fun hu => k390 hu a1
    let p2 := of_not_ne (fun hu => k45 p0 p1 hu)
    let p3 := fun hu => k264 hu p2
    let p4 := fun hu => k79 hu p2
    let p5 := fun hu => k392 hu a0
    let p6 := fun hu => k247 hu p2
    let p7 := of_not_ne (fun hu => k37 hu p5 p6)
    let p8 := fun hu => k206 hu p7
    let p9 := of_not_ne (fun hu => k29 p8 a1 hu)
    let p10 := fun hu => k214 p9 hu
    let p11 := fun hu => k372 hu
    let p12 := fun hu => k385 hu
    let p13 := fun hu => k316 hu p3 p4 p10 p11 p12
    let p14 := fun hu => k315 hu p2 p11
    let p15 := of_not_ne (fun hu => k26 hu p13 p14)
    let p16 := fun hu => k389 hu a0
    let p17 := of_not_ne (fun hu => k46 hu p16 p10)
    k196 p15 p17
  have k394 : c 27 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k391 hu a0
    let p1 := fun hu => k390 hu a0
    let p2 := of_not_ne (fun hu => k45 p0 p1 hu)
    let p3 := fun hu => k264 hu p2
    let p4 := fun hu => k79 hu p2
    let p5 := of_not_ne (fun hu => k393 hu a0)
    let p6 := fun hu => k172 p5 hu
    let p7 := fun hu => k372 hu
    let p8 := fun hu => k385 hu
    let p9 := fun hu => k316 hu p3 p4 p6 p7 p8
    let p10 := fun hu => k315 hu p2 p7
    let p11 := of_not_ne (fun hu => k26 hu p9 p10)
    let p12 := fun hu => k159 hu p11
    let p13 := fun hu => k348 hu p12 p3 p7
    let p14 := fun hu => k190 p11 hu
    let p15 := fun hu => k317 hu a0 p14 p3
    let p16 := fun hu => k287 hu p14 p4
    k14 p13 p15 p16
  have k395 : c 27 = 0 → False := fun a0 =>
    let p0 := fun hu => k30 a0 hu
    k394 p0
  have k396 : c 34 = 1 → False := fun a0 =>
    let p0 := fun hu => k207 hu a0
    k394 p0
  have k397 : c 42 = 1 → False := fun a0 =>
    let p0 := fun hu => k210 hu a0
    k394 p0
  have k398 : c 44 = 1 → False := fun a0 =>
    let p0 := fun hu => k213 hu a0
    k394 p0
  have k399 : c 24 ≠ 1 → c 44 = 0 → c 43 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k196 hu a1
    let p1 := of_not_ne (fun hu => k26 p0 a0 hu)
    let p2 := fun hu => k307 a1 a0 hu
    let p3 := of_not_ne (fun hu => k45 a2 p2 hu)
    let p4 := fun hu => k372 hu
    k315 p1 p3 p4
  have k400 : c 44 ≠ 2 → c 43 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k398 hu
    let p1 := of_not_ne (fun hu => k46 hu p0 a0)
    let p2 := of_not_ne (fun hu => k399 hu p1 a1)
    let p3 := fun hu => k194 p2 hu
    let p4 := fun hu => k372 hu
    let p5 := fun hu => k385 hu
    let p6 := of_not_ne (fun hu => k306 p2 p3 hu a0 p4 p5)
    let p7 := fun hu => k69 hu p6
    let p8 := fun hu => k290 hu p7
    let p9 := fun hu => k395 hu
    let p10 := of_not_ne (fun hu => k311 p2 p3 p9 hu a0 p4 p5)
    let p11 := fun hu => k264 p10 hu
    k45 a1 p8 p11
  have k401 : c 43 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k388 hu
    let p1 := of_not_ne (fun hu => k400 hu a0)
    let p2 := fun hu => k182 hu p1
    let p3 := of_not_ne (fun hu => k23 p0 hu p2)
    let p4 := fun hu => k178 p3 hu
    let p5 := fun hu => k386 hu
    let p6 := of_not_ne (fun hu => k39 hu p4 p5)
    let p7 := fun hu => k193 hu p6
    let p8 := fun hu => k198 hu p1
    let p9 := of_not_ne (fun hu => k26 p7 hu p8)
    let p10 := fun hu => k160 hu p9
    let p11 := fun hu => k89 hu p6
    let p12 := fun hu => k372 hu
    let p13 := of_not_ne (fun hu => k7 p11 p12 hu)
    let p14 := fun hu => k88 p13 hu
    let p15 := of_not_ne (fun hu => k20 hu p10 p14)
    let p16 := fun hu => k162 p15 hu
    let p17 := fun hu => k397 hu
    let p18 := of_not_ne (fun hu => k44 p16 p17 hu)
    let p19 := fun hu => k69 hu p15
    let p20 := fun hu => k290 hu p19
    let p21 := of_not_ne (fun hu => k45 a0 p20 hu)
    k264 p18 p21
  have k402 : c 15 = 0 → False := fun a0 =>
    let p0 := fun hu => k143 a0 hu
    k401 p0
  have k403 : c 34 = 0 → False := fun a0 =>
    let p0 := fun hu => k245 a0 hu
    k401 p0
  have k404 : c 15 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k402 hu
    let p1 := fun hu => k278 hu
    k17 p0 a0 p1
  have k405 : c 34 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k403 hu
    let p1 := fun hu => k396 hu
    k37 p0 p1 a0
  have k406 : c 1 = 1 → False := fun a0 =>
    let p0 := fun hu => k62 a0 hu
    k404 p0
  have k407 : c 1 = 2 → False := fun a0 =>
    let p0 := fun hu => k65 a0 hu
    k405 p0
  have k408 : False := 
    let p0 := fun hu => k383 hu
    let p1 := fun hu => k406 hu
    let p2 := fun hu => k407 hu
    k3 p0 p1 p2
  exact k408
