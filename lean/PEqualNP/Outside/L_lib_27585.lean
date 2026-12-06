import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27585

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

end PEqualNP.Outside.L_lib_27585

open PEqualNP.Outside.L_lib_27585 in
theorem PEqualNP.Outside.L_lib_27585 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 19), (0, 28), (0, 30), (1, 21), (1, 30), (1, 35), (2, 12), (2, 26), (2, 30), (3, 13), (3, 30), (3, 35), (4, 18), (4, 23), (4, 25), (4, 31), (5, 13), (5, 30), (5, 42), (6, 7), (6, 12), (6, 30), (7, 14), (7, 34), (7, 44), (8, 11), (8, 18), (8, 23), (8, 28), (8, 32), (9, 18), (9, 19), (9, 28), (9, 33), (10, 28), (10, 30), (10, 32), (10, 36), (10, 38), (11, 26), (11, 47), (12, 27), (12, 34), (13, 17), (13, 33), (14, 19), (14, 30), (15, 26), (15, 30), (15, 36), (16, 20), (16, 21), (16, 27), (16, 47), (17, 28), (17, 34), (17, 35), (17, 44), (18, 42), (19, 44), (20, 24), (20, 26), (20, 36), (21, 29), (21, 43), (22, 37), (22, 44), (23, 41), (23, 46), (24, 39), (24, 45), (24, 47), (25, 30), (25, 42), (26, 27), (27, 29), (29, 34), (29, 35), (30, 31), (30, 37), (30, 38), (30, 40), (30, 43), (31, 46), (32, 40), (32, 41), (33, 42), (33, 44), (36, 37), (36, 45), (37, 46), (38, 39), (38, 47), (39, 40), (39, 41), (41, 45), (43, 47), (45, 46)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 10) (col0 30) (col0 n)
  have h : ∀ e ∈ [(0, 19), (0, 28), (0, 30), (1, 21), (1, 30), (1, 35), (2, 12), (2, 26), (2, 30), (3, 13), (3, 30), (3, 35), (4, 18), (4, 23), (4, 25), (4, 31), (5, 13), (5, 30), (5, 42), (6, 7), (6, 12), (6, 30), (7, 14), (7, 34), (7, 44), (8, 11), (8, 18), (8, 23), (8, 28), (8, 32), (9, 18), (9, 19), (9, 28), (9, 33), (10, 28), (10, 30), (10, 32), (10, 36), (10, 38), (11, 26), (11, 47), (12, 27), (12, 34), (13, 17), (13, 33), (14, 19), (14, 30), (15, 26), (15, 30), (15, 36), (16, 20), (16, 21), (16, 27), (16, 47), (17, 28), (17, 34), (17, 35), (17, 44), (18, 42), (19, 44), (20, 24), (20, 26), (20, 36), (21, 29), (21, 43), (22, 37), (22, 44), (23, 41), (23, 46), (24, 39), (24, 45), (24, 47), (25, 30), (25, 42), (26, 27), (27, 29), (29, 34), (29, 35), (30, 31), (30, 37), (30, 38), (30, 40), (30, 43), (31, 46), (32, 40), (32, 41), (33, 42), (33, 44), (36, 37), (36, 45), (37, 46), (38, 39), (38, 47), (39, 40), (39, 41), (41, 45), (43, 47), (45, 46)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 10) (col0 30) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 10 = 0 := perm_left (col0 10) (col0 30)
  have cv0 : c 30 = 1 := perm_right (col0 10) (col0 30) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e97 := (peel h).1
  have k0 : c 10 ≠ 0 → False := fun h => h cu0
  have k1 : c 30 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k10 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k11 : c 8 = 0 → c 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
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
  have k24 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k25 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k26 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k27 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k28 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k29 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k30 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k31 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k32 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k33 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k34 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k35 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k36 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k37 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k38 : c 34 = 0 → c 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k39 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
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
  have k52 : c 0 = 0 → c 19 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k53 : c 0 = 2 → c 28 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k54 : c 0 = 1 → c 30 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k55 : c 1 = 0 → c 21 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k56 : c 1 = 2 → c 21 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k57 : c 1 = 1 → c 30 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k58 : c 1 = 0 → c 35 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k59 : c 1 = 2 → c 35 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k60 : c 2 = 0 → c 12 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k61 : c 2 = 2 → c 12 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k62 : c 2 = 0 → c 26 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k63 : c 2 = 2 → c 26 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k64 : c 2 = 1 → c 30 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k65 : c 3 = 0 → c 13 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k66 : c 3 = 2 → c 13 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k67 : c 3 = 1 → c 30 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k68 : c 3 = 0 → c 35 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k69 : c 3 = 2 → c 35 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k70 : c 4 = 0 → c 18 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k71 : c 4 = 1 → c 18 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k72 : c 4 = 2 → c 18 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k73 : c 4 = 0 → c 23 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k74 : c 4 = 1 → c 23 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k75 : c 4 = 2 → c 23 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k76 : c 4 = 0 → c 25 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k77 : c 4 = 2 → c 25 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k78 : c 4 = 0 → c 31 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k79 : c 4 = 2 → c 31 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k80 : c 5 = 0 → c 13 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k81 : c 5 = 2 → c 13 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k82 : c 5 = 1 → c 30 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k83 : c 5 = 0 → c 42 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k84 : c 5 = 2 → c 42 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k85 : c 6 = 0 → c 7 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k86 : c 6 = 2 → c 7 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k87 : c 6 = 0 → c 12 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k88 : c 6 = 2 → c 12 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k89 : c 6 = 1 → c 30 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k90 : c 7 = 0 → c 14 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k91 : c 7 = 2 → c 14 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k92 : c 7 = 0 → c 34 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k93 : c 7 = 1 → c 34 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k94 : c 7 = 2 → c 34 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k95 : c 7 = 0 → c 44 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k96 : c 7 = 1 → c 44 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k97 : c 7 = 2 → c 44 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k98 : c 8 = 0 → c 11 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k99 : c 8 = 2 → c 11 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k100 : c 8 = 0 → c 18 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k101 : c 8 = 2 → c 18 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k102 : c 8 = 0 → c 23 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k103 : c 8 = 1 → c 23 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k104 : c 8 = 2 → c 23 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k105 : c 8 = 1 → c 28 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k106 : c 8 = 2 → c 28 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k107 : c 8 = 1 → c 32 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k108 : c 8 = 2 → c 32 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k109 : c 9 = 0 → c 18 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k110 : c 9 = 1 → c 18 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k111 : c 9 = 2 → c 18 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k112 : c 9 = 0 → c 19 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k113 : c 9 = 1 → c 19 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k114 : c 9 = 2 → c 19 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k115 : c 9 = 1 → c 28 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k116 : c 9 = 2 → c 28 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k117 : c 9 = 0 → c 33 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k118 : c 9 = 1 → c 33 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k119 : c 9 = 2 → c 33 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k120 : c 10 = 0 → c 28 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k121 : c 10 = 0 → c 32 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k122 : c 10 = 0 → c 36 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k123 : c 10 = 0 → c 38 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k124 : c 11 = 0 → c 26 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k125 : c 11 = 2 → c 26 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k126 : c 11 = 1 → c 47 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k127 : c 12 = 0 → c 27 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k128 : c 12 = 1 → c 27 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k129 : c 12 = 2 → c 27 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k130 : c 12 = 0 → c 34 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k131 : c 12 = 1 → c 34 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k132 : c 12 = 2 → c 34 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k133 : c 13 = 0 → c 17 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k134 : c 13 = 1 → c 17 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k135 : c 13 = 2 → c 17 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k136 : c 13 = 0 → c 33 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k137 : c 13 = 1 → c 33 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k138 : c 13 = 2 → c 33 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k139 : c 14 = 0 → c 19 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k140 : c 14 = 2 → c 19 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k141 : c 14 = 1 → c 30 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k142 : c 15 = 0 → c 26 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k143 : c 15 = 1 → c 30 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k144 : c 15 = 2 → c 36 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k145 : c 16 = 0 → c 20 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k146 : c 16 = 2 → c 20 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k147 : c 16 = 0 → c 21 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k148 : c 16 = 1 → c 21 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k149 : c 16 = 2 → c 21 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k150 : c 16 = 0 → c 27 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k151 : c 16 = 1 → c 27 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k152 : c 16 = 2 → c 27 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k153 : c 16 = 0 → c 47 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k154 : c 16 = 1 → c 47 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k155 : c 17 = 1 → c 28 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k156 : c 17 = 2 → c 28 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k157 : c 17 = 0 → c 34 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k158 : c 17 = 1 → c 34 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k159 : c 17 = 2 → c 34 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k160 : c 17 = 0 → c 35 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k161 : c 17 = 1 → c 35 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k162 : c 17 = 2 → c 35 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k163 : c 17 = 0 → c 44 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k164 : c 17 = 1 → c 44 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k165 : c 17 = 2 → c 44 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k166 : c 18 = 0 → c 42 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k167 : c 18 = 1 → c 42 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k168 : c 18 = 2 → c 42 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k169 : c 19 = 1 → c 44 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k170 : c 19 = 2 → c 44 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k171 : c 20 = 0 → c 24 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k172 : c 20 = 2 → c 24 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k173 : c 20 = 0 → c 26 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k174 : c 20 = 1 → c 26 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k175 : c 20 = 2 → c 26 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k176 : c 20 = 1 → c 36 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k177 : c 20 = 2 → c 36 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k178 : c 21 = 0 → c 29 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k179 : c 21 = 1 → c 29 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k180 : c 21 = 2 → c 43 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k181 : c 23 = 0 → c 41 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k182 : c 23 = 1 → c 41 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k183 : c 23 = 2 → c 41 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k184 : c 23 = 1 → c 46 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k185 : c 23 = 2 → c 46 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k186 : c 24 = 1 → c 39 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k187 : c 24 = 0 → c 45 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k188 : c 24 = 2 → c 45 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k189 : c 24 = 0 → c 47 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k190 : c 24 = 1 → c 47 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k191 : c 25 = 1 → c 30 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k192 : c 25 = 0 → c 42 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k193 : c 25 = 2 → c 42 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k194 : c 26 = 1 → c 27 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k195 : c 26 = 2 → c 27 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k196 : c 27 = 0 → c 29 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k197 : c 27 = 1 → c 29 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k198 : c 27 = 2 → c 29 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k199 : c 29 = 0 → c 34 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k200 : c 29 = 1 → c 34 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k201 : c 29 = 2 → c 34 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k202 : c 29 = 0 → c 35 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k203 : c 29 = 1 → c 35 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k204 : c 29 = 2 → c 35 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k205 : c 30 = 1 → c 31 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k206 : c 30 = 1 → c 37 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k207 : c 30 = 1 → c 38 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k208 : c 30 = 1 → c 40 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k209 : c 30 = 1 → c 43 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k210 : c 31 = 0 → c 46 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k211 : c 31 = 2 → c 46 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k212 : c 32 = 2 → c 40 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k213 : c 32 = 1 → c 41 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k214 : c 32 = 2 → c 41 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k215 : c 33 = 0 → c 42 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k216 : c 33 = 1 → c 42 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k217 : c 33 = 2 → c 42 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k218 : c 33 = 0 → c 44 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k219 : c 33 = 1 → c 44 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k220 : c 33 = 2 → c 44 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k221 : c 36 = 2 → c 37 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k222 : c 36 = 1 → c 45 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k223 : c 36 = 2 → c 45 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k224 : c 37 = 0 → c 46 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k225 : c 38 = 2 → c 39 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k226 : c 38 = 2 → c 47 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k227 : c 39 = 0 → c 40 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k228 : c 39 = 0 → c 41 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k229 : c 39 = 1 → c 41 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k230 : c 41 = 0 → c 45 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k231 : c 41 = 1 → c 45 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k232 : c 41 = 2 → c 45 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k233 : c 43 = 0 → c 47 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k234 : c 45 = 0 → c 46 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k235 : c 45 = 1 → c 46 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k236 : c 45 = 2 → c 46 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k237:c 0 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k54 a0 p0
  have k238:c 1 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k57 a0 p0
  have k239:c 2 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k64 a0 p0
  have k240:c 3 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k67 a0 p0
  have k241:c 5 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k82 a0 p0
  have k242:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k89 a0 p0
  have k243:c 28 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k120 p0 a0
  have k244:c 32 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k121 p0 a0
  have k245:c 36 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k122 p0 a0
  have k246:c 38 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k123 p0 a0
  have k247:c 14 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k141 a0 p0
  have k248:c 15 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k143 a0 p0
  have k249:c 25 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k191 a0 p0
  have k250:c 31 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k205 p0 a0
  have k251:c 37 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k206 p0 a0
  have k252:c 38 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k207 p0 a0
  have k253:c 38 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k246 hu
   let p1:=fun hu=>k252 hu
   k42 p0 p1 a0
  have k254:c 40 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k208 p0 a0
  have k255:c 43 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k209 p0 a0
  have k256:c 39 = 2 → False :=fun a0=>
   let p0:=fun hu=>k225 hu a0
   k253 p0
  have k257:c 47 = 2 → False :=fun a0=>
   let p0:=fun hu=>k226 hu a0
   k253 p0
  have k258:c 26 = 1 → c 27 ≠ 0 → c 20 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k22 hu p0 a2)
   let p2:=fun hu=>k145 hu p1
   let p3:=fun hu=>k194 a0 hu
   let p4:=nn (fun hu=>k29 a1 p3 hu)
   let p5:=fun hu=>k152 hu p4
   k18 p2 a3 p5
  have k259:c 29 = 0 → c 7 ≠ 2 → c 36 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 hu
   let p1:=fun hu=>k239 hu
   let p2:=fun hu=>k248 hu
   let p3:=fun hu=>k144 hu a2
   let p4:=nn (fun hu=>k17 hu p2 p3)
   let p5:=fun hu=>k142 p4 hu
   let p6:=fun hu=>k196 hu a0
   let p7:=fun hu=>k177 hu a2
   let p8:=fun hu=>k258 hu p6 p7 a3
   let p9:=nn (fun hu=>k28 p5 p8 hu)
   let p10:=fun hu=>k63 hu p9
   let p11:=nn (fun hu=>k4 hu p1 p10)
   let p12:=fun hu=>k60 p11 hu
   let p13:=fun hu=>k195 p9 hu
   let p14:=nn (fun hu=>k29 p6 hu p13)
   let p15:=fun hu=>k128 hu p14
   let p16:=nn (fun hu=>k14 p12 p15 hu)
   let p17:=fun hu=>k88 hu p16
   let p18:=nn (fun hu=>k8 hu p0 p17)
   let p19:=fun hu=>k85 p18 hu
   let p20:=fun hu=>k199 a0 hu
   let p21:=fun hu=>k132 p16 hu
   let p22:=nn (fun hu=>k36 p20 hu p21)
   let p23:=fun hu=>k93 hu p22
   k9 p19 p23 a1
  have k260:c 34 = 1 → c 12 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k93 hu a0
   let p1:=nn (fun hu=>k9 hu p0 a2)
   let p2:=fun hu=>k85 hu p1
   let p3:=fun hu=>k242 hu
   let p4:=fun hu=>k131 hu a0
   let p5:=nn (fun hu=>k14 a1 p4 hu)
   let p6:=fun hu=>k88 hu p5
   k8 p2 p3 p6
  have k261:c 26 = 2 → c 8 ≠ 1 → c 21 ≠ 2 → c 29 ≠ 0 → c 17 ≠ 2 → c 7 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k243 hu
   let p1:=fun hu=>k125 hu a0
   let p2:=nn (fun hu=>k13 hu a6 p1)
   let p3:=fun hu=>k98 hu p2
   let p4:=nn (fun hu=>k10 p3 a1 hu)
   let p5:=fun hu=>k106 p4 hu
   let p6:=nn (fun hu=>k30 p0 hu p5)
   let p7:=fun hu=>k155 hu p6
   let p8:=nn (fun hu=>k19 hu p7 a4)
   let p9:=fun hu=>k157 p8 hu
   let p10:=fun hu=>k239 hu
   let p11:=fun hu=>k63 hu a0
   let p12:=nn (fun hu=>k4 hu p10 p11)
   let p13:=fun hu=>k60 p12 hu
   let p14:=fun hu=>k260 hu p13 a5
   let p15:=nn (fun hu=>k36 p9 p14 hu)
   let p16:=fun hu=>k201 hu p15
   let p17:=nn (fun hu=>k31 a3 hu p16)
   let p18:=fun hu=>k179 hu p17
   let p19:=nn (fun hu=>k23 hu p18 a2)
   let p20:=fun hu=>k55 hu p19
   let p21:=fun hu=>k238 hu
   let p22:=fun hu=>k160 p8 hu
   let p23:=fun hu=>k203 p17 hu
   let p24:=nn (fun hu=>k39 p22 p23 hu)
   let p25:=fun hu=>k59 hu p24
   k3 p20 p21 p25
  have k262:c 35 = 0 → c 13 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k160 hu a0
   let p1:=nn (fun hu=>k19 p0 hu a2)
   let p2:=fun hu=>k134 hu p1
   let p3:=fun hu=>k68 hu a0
   let p4:=fun hu=>k240 hu
   let p5:=nn (fun hu=>k5 p3 p4 hu)
   let p6:=fun hu=>k66 p5 hu
   k15 a1 p2 p6
  have k263:c 35 = 2 → c 21 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k238 hu
   let p1:=fun hu=>k59 hu a0
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k55 p2 hu
   let p4:=fun hu=>k204 hu a0
   let p5:=nn (fun hu=>k31 a2 hu p4)
   let p6:=fun hu=>k179 hu p5
   k23 p3 p6 a1
  have k264:c 12 = 0 → c 36 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k248 hu
   let p1:=fun hu=>k144 hu a1
   let p2:=nn (fun hu=>k17 hu p0 p1)
   let p3:=fun hu=>k142 p2 hu
   let p4:=fun hu=>k127 a0 hu
   let p5:=fun hu=>k177 hu a1
   let p6:=fun hu=>k258 hu p4 p5 a2
   let p7:=fun hu=>k60 hu a0
   let p8:=fun hu=>k239 hu
   let p9:=nn (fun hu=>k4 p7 p8 hu)
   let p10:=fun hu=>k63 p9 hu
   k28 p3 p6 p10
  have k265:c 35 = 1 → c 34 ≠ 1 → c 29 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k161 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a3)
   let p2:=fun hu=>k157 p1 hu
   let p3:=fun hu=>k203 hu a0
   let p4:=nn (fun hu=>k31 a2 p3 hu)
   let p5:=fun hu=>k201 p4 hu
   k36 p2 a1 p5
  have k266:c 35 = 0 → c 44 = 2 → c 41 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k244 hu
   let p1:=fun hu=>k250 hu
   let p2:=fun hu=>k211 hu a3
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k78 hu p3
   let p5:=fun hu=>k165 hu a1
   let p6:=nn (fun hu=>k262 a0 hu p5)
   let p7:=fun hu=>k136 p6 hu
   let p8:=fun hu=>k220 hu a1
   let p9:=nn (fun hu=>k34 p7 hu p8)
   let p10:=fun hu=>k216 p9 hu
   let p11:=fun hu=>k80 hu p6
   let p12:=fun hu=>k241 hu
   let p13:=nn (fun hu=>k7 p11 p12 hu)
   let p14:=fun hu=>k84 p13 hu
   let p15:=nn (fun hu=>k46 hu p10 p14)
   let p16:=fun hu=>k192 hu p15
   let p17:=fun hu=>k249 hu
   let p18:=nn (fun hu=>k27 p16 p17 hu)
   let p19:=fun hu=>k77 hu p18
   let p20:=nn (fun hu=>k6 p4 hu p19)
   let p21:=fun hu=>k74 p20 hu
   let p22:=fun hu=>k185 hu a3
   let p23:=nn (fun hu=>k24 hu p21 p22)
   let p24:=fun hu=>k102 hu p23
   let p25:=fun hu=>k243 hu
   let p26:=fun hu=>k160 hu a0
   let p27:=nn (fun hu=>k19 p26 hu p5)
   let p28:=fun hu=>k155 p27 hu
   let p29:=nn (fun hu=>k30 p25 p28 hu)
   let p30:=fun hu=>k106 hu p29
   let p31:=nn (fun hu=>k10 p24 hu p30)
   let p32:=fun hu=>k107 p31 hu
   let p33:=fun hu=>k181 p23 hu
   let p34:=nn (fun hu=>k45 p33 a2 hu)
   let p35:=fun hu=>k214 hu p34
   k33 p0 p32 p35
  have k267:c 44 = 2 → c 45 = 1 → c 46 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k248 hu
   let p1:=fun hu=>k245 hu
   let p2:=fun hu=>k222 hu a1
   let p3:=nn (fun hu=>k40 p1 p2 hu)
   let p4:=fun hu=>k144 hu p3
   let p5:=nn (fun hu=>k17 hu p0 p4)
   let p6:=fun hu=>k142 p5 hu
   let p7:=fun hu=>k231 hu a1
   let p8:=fun hu=>k266 hu a0 p7 a2
   let p9:=fun hu=>k264 hu p3 a3
   let p10:=fun hu=>k97 hu a0
   let p11:=fun hu=>k260 hu p9 p10
   let p12:=fun hu=>k259 hu p10 p3 a3
   let p13:=fun hu=>k165 hu a0
   let p14:=fun hu=>k265 hu p11 p12 p13
   let p15:=nn (fun hu=>k39 p8 p14 hu)
   let p16:=nn (fun hu=>k263 p15 hu p12)
   let p17:=fun hu=>k149 hu p16
   let p18:=nn (fun hu=>k18 hu a3 p17)
   let p19:=fun hu=>k150 p18 hu
   let p20:=fun hu=>k177 hu p3
   let p21:=fun hu=>k258 hu p19 p20 a3
   let p22:=nn (fun hu=>k28 p6 p21 hu)
   let p23:=fun hu=>k204 hu p15
   let p24:=nn (fun hu=>k31 p12 hu p23)
   let p25:=fun hu=>k197 hu p24
   let p26:=nn (fun hu=>k29 p19 p25 hu)
   k195 p22 p26
  have k268:c 29 ≠ 0 → c 35 = 2 → c 36 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k248 hu
   let p1:=fun hu=>k144 hu a2
   let p2:=nn (fun hu=>k17 hu p0 p1)
   let p3:=fun hu=>k142 p2 hu
   let p4:=nn (fun hu=>k263 a1 hu a0)
   let p5:=fun hu=>k149 hu p4
   let p6:=nn (fun hu=>k18 hu a3 p5)
   let p7:=fun hu=>k150 p6 hu
   let p8:=fun hu=>k177 hu a2
   let p9:=fun hu=>k258 hu p7 p8 a3
   let p10:=nn (fun hu=>k28 p3 p9 hu)
   let p11:=fun hu=>k204 hu a1
   let p12:=nn (fun hu=>k31 a0 hu p11)
   let p13:=fun hu=>k197 hu p12
   let p14:=nn (fun hu=>k29 p7 p13 hu)
   k195 p10 p14
  have k269:c 32 = 2 → c 8 ≠ 0 → c 41 ≠ 1 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k214 a0 hu
   let p1:=nn (fun hu=>k45 hu a2 p0)
   let p2:=fun hu=>k181 hu p1
   let p3:=fun hu=>k108 hu a0
   let p4:=nn (fun hu=>k10 a1 hu p3)
   let p5:=fun hu=>k103 p4 hu
   k24 p2 p5 a3
  have k270:c 29 = 0 → c 17 ≠ 2 → c 45 = 1 → c 46 = 2 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k243 hu
   let p1:=fun hu=>k126 hu a4
   let p2:=fun hu=>k248 hu
   let p3:=fun hu=>k245 hu
   let p4:=fun hu=>k222 hu a2
   let p5:=nn (fun hu=>k40 p3 p4 hu)
   let p6:=fun hu=>k144 hu p5
   let p7:=nn (fun hu=>k17 hu p2 p6)
   let p8:=fun hu=>k142 p7 hu
   let p9:=fun hu=>k196 hu a0
   let p10:=fun hu=>k177 hu p5
   let p11:=fun hu=>k154 hu a4
   let p12:=fun hu=>k258 hu p9 p10 p11
   let p13:=nn (fun hu=>k28 p8 p12 hu)
   let p14:=fun hu=>k125 hu p13
   let p15:=nn (fun hu=>k13 hu p1 p14)
   let p16:=fun hu=>k98 hu p15
   let p17:=fun hu=>k244 hu
   let p18:=fun hu=>k231 hu a2
   let p19:=fun hu=>k185 hu a3
   let p20:=fun hu=>k269 hu p16 p18 p19
   let p21:=nn (fun hu=>k33 p17 hu p20)
   let p22:=fun hu=>k107 hu p21
   let p23:=nn (fun hu=>k10 p16 p22 hu)
   let p24:=fun hu=>k106 p23 hu
   let p25:=nn (fun hu=>k30 p0 hu p24)
   let p26:=fun hu=>k115 hu p25
   let p27:=fun hu=>k247 hu
   let p28:=nn (fun hu=>k259 a0 hu p5 p11)
   let p29:=fun hu=>k91 p28 hu
   let p30:=nn (fun hu=>k16 hu p27 p29)
   let p31:=fun hu=>k139 p30 hu
   let p32:=fun hu=>k199 a0 hu
   let p33:=fun hu=>k94 p28 hu
   let p34:=nn (fun hu=>k36 p32 hu p33)
   let p35:=fun hu=>k158 hu p34
   let p36:=nn (fun hu=>k19 hu p35 a1)
   let p37:=fun hu=>k163 p36 hu
   let p38:=fun hu=>k267 hu a2 a3 p11
   let p39:=nn (fun hu=>k48 p37 hu p38)
   let p40:=fun hu=>k169 hu p39
   let p41:=nn (fun hu=>k21 p31 p40 hu)
   let p42:=fun hu=>k114 hu p41
   let p43:=nn (fun hu=>k12 hu p26 p42)
   let p44:=fun hu=>k109 p43 hu
   let p45:=fun hu=>k101 p23 hu
   let p46:=nn (fun hu=>k20 p44 hu p45)
   let p47:=fun hu=>k167 p46 hu
   let p48:=fun hu=>k117 p43 hu
   let p49:=fun hu=>k219 hu p39
   let p50:=nn (fun hu=>k34 p48 p49 hu)
   let p51:=fun hu=>k217 p50 hu
   let p52:=nn (fun hu=>k46 hu p47 p51)
   let p53:=fun hu=>k192 hu p52
   let p54:=fun hu=>k249 hu
   let p55:=fun hu=>k250 hu
   let p56:=fun hu=>k211 hu a3
   let p57:=nn (fun hu=>k32 hu p55 p56)
   let p58:=fun hu=>k78 hu p57
   let p59:=fun hu=>k71 hu p46
   let p60:=nn (fun hu=>k6 p58 p59 hu)
   let p61:=fun hu=>k77 p60 hu
   k27 p53 p54 p61
  have k271:c 8 = 0 → c 42 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k249 hu
   let p1:=fun hu=>k250 hu
   let p2:=fun hu=>k211 hu a2
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k78 hu p3
   let p5:=fun hu=>k102 a0 hu
   let p6:=fun hu=>k185 hu a2
   let p7:=nn (fun hu=>k24 p5 hu p6)
   let p8:=fun hu=>k74 hu p7
   let p9:=nn (fun hu=>k6 p4 p8 hu)
   let p10:=fun hu=>k77 p9 hu
   let p11:=nn (fun hu=>k27 hu p0 p10)
   let p12:=fun hu=>k192 p11 hu
   let p13:=fun hu=>k100 a0 hu
   let p14:=fun hu=>k72 p9 hu
   let p15:=nn (fun hu=>k20 p13 hu p14)
   let p16:=fun hu=>k167 p15 hu
   k46 p12 p16 a1
  have k272:c 17 ≠ 2 → c 35 ≠ 1 → c 45 = 1 → c 46 = 2 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k244 hu
   let p1:=fun hu=>k270 hu a0 a2 a3 a4
   let p2:=fun hu=>k245 hu
   let p3:=fun hu=>k222 hu a2
   let p4:=nn (fun hu=>k40 p2 p3 hu)
   let p5:=fun hu=>k154 hu a4
   let p6:=fun hu=>k268 p1 hu p4 p5
   let p7:=nn (fun hu=>k39 hu a1 p6)
   let p8:=nn (fun hu=>k262 p7 hu a0)
   let p9:=fun hu=>k80 hu p8
   let p10:=fun hu=>k241 hu
   let p11:=nn (fun hu=>k7 p9 p10 hu)
   let p12:=fun hu=>k84 p11 hu
   let p13:=fun hu=>k271 hu p12 a3
   let p14:=fun hu=>k243 hu
   let p15:=fun hu=>k160 hu p7
   let p16:=nn (fun hu=>k19 p15 hu a0)
   let p17:=fun hu=>k155 p16 hu
   let p18:=nn (fun hu=>k30 p14 p17 hu)
   let p19:=fun hu=>k106 hu p18
   let p20:=nn (fun hu=>k10 p13 hu p19)
   let p21:=fun hu=>k107 p20 hu
   let p22:=fun hu=>k231 hu a2
   let p23:=fun hu=>k185 hu a3
   let p24:=fun hu=>k269 hu p13 p22 p23
   k33 p0 p21 p24
  have k273:c 33 = 0 → c 17 = 2 → c 44 ≠ 2 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k218 a0 hu
   let p1:=nn (fun hu=>k48 p0 hu a2)
   let p2:=fun hu=>k96 hu p1
   let p3:=fun hu=>k169 hu p1
   let p4:=fun hu=>k117 hu a0
   let p5:=fun hu=>k243 hu
   let p6:=fun hu=>k156 a1 hu
   let p7:=nn (fun hu=>k30 p5 hu p6)
   let p8:=fun hu=>k115 hu p7
   let p9:=nn (fun hu=>k12 p4 p8 hu)
   let p10:=fun hu=>k114 p9 hu
   let p11:=nn (fun hu=>k21 hu p3 p10)
   let p12:=fun hu=>k139 hu p11
   let p13:=fun hu=>k247 hu
   let p14:=nn (fun hu=>k16 p12 p13 hu)
   let p15:=fun hu=>k91 hu p14
   let p16:=nn (fun hu=>k9 hu p2 p15)
   let p17:=fun hu=>k260 hu a3 p15
   let p18:=fun hu=>k159 a1 hu
   let p19:=nn (fun hu=>k36 hu p17 p18)
   k92 p16 p19
  have k274:c 33 = 1 → c 17 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k250 hu
   let p1:=fun hu=>k211 hu a2
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k78 hu p2
   let p4:=fun hu=>k216 a0 hu
   let p5:=fun hu=>k137 hu a0
   let p6:=fun hu=>k135 hu a1
   let p7:=nn (fun hu=>k15 hu p5 p6)
   let p8:=fun hu=>k80 hu p7
   let p9:=fun hu=>k241 hu
   let p10:=nn (fun hu=>k7 p8 p9 hu)
   let p11:=fun hu=>k84 p10 hu
   let p12:=nn (fun hu=>k46 hu p4 p11)
   let p13:=fun hu=>k166 hu p12
   let p14:=fun hu=>k271 hu p11 a2
   let p15:=fun hu=>k243 hu
   let p16:=fun hu=>k156 a1 hu
   let p17:=nn (fun hu=>k30 p15 hu p16)
   let p18:=fun hu=>k105 hu p17
   let p19:=nn (fun hu=>k10 p14 p18 hu)
   let p20:=fun hu=>k101 p19 hu
   let p21:=nn (fun hu=>k20 p13 hu p20)
   let p22:=fun hu=>k71 hu p21
   let p23:=fun hu=>k192 hu p12
   let p24:=fun hu=>k249 hu
   let p25:=nn (fun hu=>k27 p23 p24 hu)
   let p26:=fun hu=>k77 hu p25
   k6 p3 p22 p26
  have k275:c 17 = 2 → c 44 ≠ 2 → c 12 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k243 hu
   let p1:=fun hu=>k156 a0 hu
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k115 hu p2
   let p4:=fun hu=>k273 hu a0 a1 a2
   let p5:=fun hu=>k274 hu a0 a3
   let p6:=nn (fun hu=>k34 p4 p5 hu)
   let p7:=fun hu=>k119 hu p6
   let p8:=nn (fun hu=>k12 hu p3 p7)
   let p9:=fun hu=>k109 p8 hu
   let p10:=fun hu=>k217 p6 hu
   let p11:=fun hu=>k271 hu p10 a3
   let p12:=fun hu=>k105 hu p2
   let p13:=nn (fun hu=>k10 p11 p12 hu)
   let p14:=fun hu=>k101 p13 hu
   let p15:=nn (fun hu=>k20 p9 hu p14)
   let p16:=fun hu=>k167 p15 hu
   let p17:=nn (fun hu=>k46 hu p16 p10)
   let p18:=fun hu=>k192 hu p17
   let p19:=fun hu=>k249 hu
   let p20:=fun hu=>k250 hu
   let p21:=fun hu=>k211 hu a3
   let p22:=nn (fun hu=>k32 hu p20 p21)
   let p23:=fun hu=>k78 hu p22
   let p24:=fun hu=>k71 hu p15
   let p25:=nn (fun hu=>k6 p23 p24 hu)
   let p26:=fun hu=>k77 p25 hu
   k27 p18 p19 p26
  have k276:c 42 ≠ 2 → c 9 ≠ 2 → c 41 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k243 hu
   let p1:=fun hu=>k271 hu a0 a3
   let p2:=fun hu=>k244 hu
   let p3:=fun hu=>k185 hu a3
   let p4:=fun hu=>k269 hu p1 a2 p3
   let p5:=nn (fun hu=>k33 p2 hu p4)
   let p6:=fun hu=>k107 hu p5
   let p7:=nn (fun hu=>k10 p1 p6 hu)
   let p8:=fun hu=>k106 p7 hu
   let p9:=nn (fun hu=>k30 p0 hu p8)
   let p10:=fun hu=>k115 hu p9
   let p11:=nn (fun hu=>k12 hu p10 a1)
   let p12:=fun hu=>k109 p11 hu
   let p13:=fun hu=>k101 p7 hu
   let p14:=nn (fun hu=>k20 p12 hu p13)
   let p15:=fun hu=>k167 p14 hu
   let p16:=nn (fun hu=>k46 hu p15 a0)
   let p17:=fun hu=>k192 hu p16
   let p18:=fun hu=>k249 hu
   let p19:=fun hu=>k250 hu
   let p20:=fun hu=>k211 hu a3
   let p21:=nn (fun hu=>k32 hu p19 p20)
   let p22:=fun hu=>k78 hu p21
   let p23:=fun hu=>k71 hu p14
   let p24:=nn (fun hu=>k6 p22 p23 hu)
   let p25:=fun hu=>k77 p24 hu
   k27 p17 p18 p25
  have k277:c 45 = 1 → c 46 = 2 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 hu a2
   let p1:=fun hu=>k267 hu a0 a1 p0
   let p2:=fun hu=>k245 hu
   let p3:=fun hu=>k222 hu a0
   let p4:=nn (fun hu=>k40 p2 p3 hu)
   let p5:=fun hu=>k264 hu p4 p0
   let p6:=fun hu=>k275 hu p1 p5 a1
   let p7:=nn (fun hu=>k272 p6 hu a0 a1 a2)
   let p8:=fun hu=>k161 hu p7
   let p9:=nn (fun hu=>k19 hu p8 p6)
   let p10:=fun hu=>k163 p9 hu
   let p11:=nn (fun hu=>k48 p10 hu p1)
   let p12:=fun hu=>k219 hu p11
   let p13:=fun hu=>k247 hu
   let p14:=fun hu=>k270 hu p6 a0 a1 a2
   let p15:=nn (fun hu=>k265 p7 hu p14 p6)
   let p16:=nn (fun hu=>k260 p15 p5 hu)
   let p17:=fun hu=>k91 p16 hu
   let p18:=nn (fun hu=>k16 hu p13 p17)
   let p19:=fun hu=>k139 p18 hu
   let p20:=fun hu=>k169 hu p11
   let p21:=nn (fun hu=>k21 p19 p20 hu)
   let p22:=fun hu=>k114 hu p21
   let p23:=fun hu=>k231 hu a0
   let p24:=nn (fun hu=>k276 hu p22 p23 a1)
   let p25:=fun hu=>k217 hu p24
   let p26:=nn (fun hu=>k34 hu p12 p25)
   let p27:=fun hu=>k117 hu p26
   let p28:=nn (fun hu=>k12 p27 hu p22)
   let p29:=fun hu=>k110 p28 hu
   let p30:=fun hu=>k168 hu p24
   let p31:=nn (fun hu=>k20 hu p29 p30)
   let p32:=fun hu=>k100 hu p31
   let p33:=fun hu=>k243 hu
   let p34:=fun hu=>k115 p28 hu
   let p35:=nn (fun hu=>k30 p33 p34 hu)
   let p36:=fun hu=>k106 hu p35
   let p37:=nn (fun hu=>k10 p32 hu p36)
   let p38:=fun hu=>k244 hu
   let p39:=fun hu=>k185 hu a1
   let p40:=fun hu=>k269 hu p32 p23 p39
   let p41:=nn (fun hu=>k33 p38 hu p40)
   k107 p37 p41
  have k278:c 8 = 1 → c 23 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k254 hu
   let p1:=fun hu=>k244 hu
   let p2:=fun hu=>k107 a0 hu
   let p3:=nn (fun hu=>k33 p1 p2 hu)
   let p4:=fun hu=>k212 p3 hu
   let p5:=nn (fun hu=>k44 hu p0 p4)
   let p6:=fun hu=>k227 hu p5
   let p7:=fun hu=>k11 hu a0
   let p8:=nn (fun hu=>k269 p3 p7 hu a1)
   let p9:=fun hu=>k229 hu p8
   let p10:=fun hu=>k256 hu
   k43 p6 p9 p10
  have k279:c 36 = 2 → c 35 = 2 → c 34 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k268 hu a1 a0 a3)
   let p1:=nn (fun hu=>k259 p0 hu a0 a3)
   let p2:=fun hu=>k199 p0 hu
   let p3:=nn (fun hu=>k36 p2 a2 hu)
   k94 p1 p3
  have k280:c 17 = 1 → c 35 ≠ 0 → c 26 ≠ 2 → c 20 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k245 hu
   let p1:=fun hu=>k161 a0 hu
   let p2:=nn (fun hu=>k39 a1 p1 hu)
   let p3:=fun hu=>k158 a0 hu
   let p4:=fun hu=>k279 hu p2 p3 a4
   let p5:=nn (fun hu=>k40 p0 hu p4)
   let p6:=fun hu=>k176 hu p5
   let p7:=nn (fun hu=>k22 hu p6 a3)
   let p8:=fun hu=>k173 p7 hu
   let p9:=nn (fun hu=>k28 p8 hu a2)
   let p10:=nn (fun hu=>k258 p9 hu a3 a4)
   let p11:=fun hu=>k145 hu p7
   let p12:=nn (fun hu=>k18 p11 a4 hu)
   let p13:=fun hu=>k149 p12 hu
   let p14:=nn (fun hu=>k263 p2 p13 hu)
   k196 p10 p14
  have k281:c 20 = 0 → c 35 = 2 → c 26 ≠ 2 → c 20 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=nn (fun hu=>k28 p0 hu a2)
   let p2:=nn (fun hu=>k258 p1 hu a3 a4)
   let p3:=fun hu=>k145 hu a0
   let p4:=nn (fun hu=>k18 p3 a4 hu)
   let p5:=fun hu=>k149 p4 hu
   let p6:=nn (fun hu=>k263 a1 p5 hu)
   k196 p2 p6
  have k282:c 35 = 2 → c 7 ≠ 2 → c 26 ≠ 2 → c 20 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k245 hu
   let p1:=fun hu=>k281 hu a0 a2 a3 a4
   let p2:=nn (fun hu=>k22 p1 hu a3)
   let p3:=fun hu=>k176 p2 hu
   let p4:=nn (fun hu=>k40 p0 p3 hu)
   let p5:=fun hu=>k259 hu a1 p4 a4
   k268 p5 a0 p4 a4
  have k283:c 29 = 0 → c 7 ≠ 2 → c 26 ≠ 2 → c 20 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k196 hu a0
   let p1:=fun hu=>k258 hu p0 a3 a4
   let p2:=nn (fun hu=>k28 hu p1 a2)
   let p3:=fun hu=>k173 hu p2
   let p4:=fun hu=>k245 hu
   let p5:=fun hu=>k259 a0 a1 hu a4
   let p6:=nn (fun hu=>k40 p4 hu p5)
   let p7:=fun hu=>k176 hu p6
   k22 p3 p7 a3
  have k284:c 12 = 0 → c 26 ≠ 2 → c 20 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k127 a0 hu
   let p1:=fun hu=>k258 hu p0 a2 a3
   let p2:=nn (fun hu=>k28 hu p1 a1)
   let p3:=fun hu=>k173 hu p2
   let p4:=fun hu=>k245 hu
   let p5:=fun hu=>k264 a0 hu a3
   let p6:=nn (fun hu=>k40 p4 hu p5)
   let p7:=fun hu=>k176 hu p6
   k22 p3 p7 a2
  have k285:c 44 = 2 → c 34 ≠ 1 → c 29 ≠ 0 → c 35 ≠ 2 → c 41 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k266 hu a0 a4 a5
   let p1:=fun hu=>k165 hu a0
   let p2:=fun hu=>k265 hu a1 a2 p1
   k39 p0 p2 a3
  have k286:c 34 ≠ 1 → c 29 ≠ 0 → c 35 ≠ 2 → c 12 ≠ 0 → c 13 ≠ 0 → c 41 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k285 hu a0 a1 a2 a5 a6
   let p1:=fun hu=>k275 hu p0 a3 a6
   let p2:=fun hu=>k262 hu a4 p1
   let p3:=fun hu=>k265 hu a0 a1 p1
   k39 p2 p3 a2
  have k287:c 34 = 1 → c 12 ≠ 0 → c 9 ≠ 1 → c 33 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k158 hu a0
   let p1:=nn (fun hu=>k260 a0 a1 hu)
   let p2:=fun hu=>k97 p1 hu
   let p3:=fun hu=>k275 hu p2 a1 a4
   let p4:=nn (fun hu=>k19 hu p0 p3)
   let p5:=fun hu=>k163 p4 hu
   let p6:=nn (fun hu=>k48 p5 hu p2)
   let p7:=fun hu=>k219 hu p6
   let p8:=nn (fun hu=>k34 hu p7 a3)
   let p9:=fun hu=>k117 hu p8
   let p10:=fun hu=>k247 hu
   let p11:=fun hu=>k91 p1 hu
   let p12:=nn (fun hu=>k16 hu p10 p11)
   let p13:=fun hu=>k139 p12 hu
   let p14:=fun hu=>k169 hu p6
   let p15:=nn (fun hu=>k21 p13 p14 hu)
   let p16:=fun hu=>k114 hu p15
   k12 p9 a2 p16
  have k288:c 7 = 2 → c 34 ≠ 1 → c 13 ≠ 0 → c 26 ≠ 2 → c 20 ≠ 2 → c 46 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k94 a0 hu
   let p1:=nn (fun hu=>k36 hu a1 p0)
   let p2:=fun hu=>k157 hu p1
   let p3:=fun hu=>k97 a0 hu
   let p4:=fun hu=>k284 hu a3 a4 a6
   let p5:=fun hu=>k275 hu p3 p4 a5
   let p6:=nn (fun hu=>k19 p2 hu p5)
   let p7:=fun hu=>k262 hu a2 p5
   k280 p6 p7 a3 a4 a6
  have k289:c 8 = 0 → c 33 ≠ 2 → c 46 = 2 → c 47 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k98 a0 hu
   let p1:=fun hu=>k126 hu a3
   let p2:=nn (fun hu=>k13 p0 p1 hu)
   let p3:=fun hu=>k125 p2 hu
   let p4:=fun hu=>k277 hu a2 a3
   let p5:=fun hu=>k236 hu a2
   let p6:=nn (fun hu=>k49 hu p4 p5)
   let p7:=fun hu=>k187 hu p6
   let p8:=fun hu=>k190 hu a3
   let p9:=nn (fun hu=>k26 p7 p8 hu)
   let p10:=fun hu=>k172 hu p9
   let p11:=fun hu=>k154 hu a3
   let p12:=fun hu=>k284 hu p3 p10 p11
   let p13:=fun hu=>k100 a0 hu
   let p14:=nn (fun hu=>k271 a0 hu a2)
   let p15:=fun hu=>k168 hu p14
   let p16:=nn (fun hu=>k20 p13 hu p15)
   let p17:=fun hu=>k110 hu p16
   let p18:=fun hu=>k287 hu p12 p17 a1 a2
   let p19:=fun hu=>k241 hu
   let p20:=fun hu=>k84 hu p14
   let p21:=nn (fun hu=>k7 hu p19 p20)
   let p22:=fun hu=>k80 p21 hu
   let p23:=fun hu=>k288 hu p18 p22 p3 p10 a2 p11
   let p24:=fun hu=>k283 hu p23 p3 p10 p11
   let p25:=fun hu=>k282 hu p23 p3 p10 p11
   let p26:=fun hu=>k102 a0 hu
   let p27:=fun hu=>k185 hu a2
   let p28:=nn (fun hu=>k24 p26 hu p27)
   let p29:=fun hu=>k182 p28 hu
   k286 p18 p24 p25 p12 p22 p29 a2
  have k290:c 26 ≠ 2 → c 41 ≠ 1 → c 17 ≠ 1 → c 9 ≠ 1 → c 26 ≠ 0 → c 33 ≠ 2 → c 20 ≠ 2 → c 46 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k284 hu a0 a6 a8
   let p1:=fun hu=>k287 hu p0 a3 a5 a7
   let p2:=nn (fun hu=>k28 a4 hu a0)
   let p3:=nn (fun hu=>k258 p2 hu a6 a8)
   let p4:=fun hu=>k196 p3 hu
   let p5:=fun hu=>k174 hu p2
   let p6:=nn (fun hu=>k22 hu p5 a6)
   let p7:=fun hu=>k281 p6 hu a0 a6 a8
   let p8:=nn (fun hu=>k286 p1 p4 p7 p0 hu a1 a7)
   let p9:=fun hu=>k133 p8 hu
   let p10:=fun hu=>k285 hu p1 p4 p7 a1 a7
   let p11:=fun hu=>k275 hu p10 p0 a7
   k19 p9 a2 p11
  have k291:c 13 = 0 → c 17 ≠ 1 → c 33 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k136 a0 hu
   let p1:=nn (fun hu=>k34 p0 hu a2)
   let p2:=fun hu=>k133 a0 hu
   let p3:=nn (fun hu=>k19 p2 a1 hu)
   k274 p1 p3 a3
  have k292:c 17 = 2 → c 12 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k165 a0 hu
   k275 a0 p0 a1 a2
  have k293:c 33 ≠ 2 → c 46 = 2 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k239 hu
   let p1:=fun hu=>k244 hu
   let p2:=fun hu=>k289 hu a0 a1 a2
   let p3:=fun hu=>k185 hu a1
   let p4:=fun hu=>k278 hu p3
   let p5:=nn (fun hu=>k10 p2 p4 hu)
   let p6:=fun hu=>k108 p5 hu
   let p7:=nn (fun hu=>k33 p1 hu p6)
   let p8:=fun hu=>k213 p7 hu
   let p9:=fun hu=>k243 hu
   let p10:=fun hu=>k106 p5 hu
   let p11:=nn (fun hu=>k30 p9 hu p10)
   let p12:=fun hu=>k155 hu p11
   let p13:=fun hu=>k115 hu p11
   let p14:=fun hu=>k126 hu a2
   let p15:=fun hu=>k99 p5 hu
   let p16:=nn (fun hu=>k13 hu p14 p15)
   let p17:=fun hu=>k124 p16 hu
   let p18:=fun hu=>k277 hu a1 a2
   let p19:=fun hu=>k236 hu a1
   let p20:=nn (fun hu=>k49 hu p18 p19)
   let p21:=fun hu=>k187 hu p20
   let p22:=fun hu=>k190 hu a2
   let p23:=nn (fun hu=>k26 p21 p22 hu)
   let p24:=fun hu=>k172 hu p23
   let p25:=fun hu=>k154 hu a2
   let p26:=nn (fun hu=>k290 hu p8 p12 p13 p17 a0 p24 a1 p25)
   let p27:=fun hu=>k63 hu p26
   let p28:=nn (fun hu=>k4 hu p0 p27)
   let p29:=fun hu=>k60 p28 hu
   let p30:=fun hu=>k292 hu p29 a1
   let p31:=nn (fun hu=>k19 hu p12 p30)
   let p32:=fun hu=>k157 p31 hu
   let p33:=fun hu=>k287 hu p29 p13 a0 a1
   let p34:=nn (fun hu=>k36 p32 p33 hu)
   let p35:=fun hu=>k132 hu p34
   let p36:=nn (fun hu=>k14 p29 hu p35)
   let p37:=fun hu=>k128 p36 hu
   let p38:=fun hu=>k195 p26 hu
   let p39:=nn (fun hu=>k29 hu p37 p38)
   let p40:=fun hu=>k150 hu p39
   let p41:=nn (fun hu=>k18 p40 p25 hu)
   let p42:=fun hu=>k196 p39 hu
   let p43:=fun hu=>k94 hu p34
   let p44:=nn (fun hu=>k261 p26 p4 hu p42 p30 p43 p14)
   k149 p41 p44
  have k294:c 46 = 2 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k244 hu
   let p1:=nn (fun hu=>k293 hu a0 a1)
   let p2:=fun hu=>k217 p1 hu
   let p3:=fun hu=>k119 hu p1
   let p4:=nn (fun hu=>k276 p2 p3 hu a0)
   let p5:=fun hu=>k213 hu p4
   let p6:=fun hu=>k271 hu p2 a0
   let p7:=fun hu=>k185 hu a0
   let p8:=fun hu=>k278 hu p7
   let p9:=nn (fun hu=>k10 p6 p8 hu)
   let p10:=fun hu=>k108 p9 hu
   k33 p0 p5 p10
  have k295:c 41 = 1 → False :=fun a0=>
   let p0:=fun hu=>k229 hu a0
   let p1:=fun hu=>k256 hu
   let p2:=nn (fun hu=>k43 hu p0 p1)
   let p3:=fun hu=>k227 p2 hu
   let p4:=fun hu=>k254 hu
   let p5:=fun hu=>k244 hu
   let p6:=fun hu=>k213 hu a0
   let p7:=nn (fun hu=>k33 p5 p6 hu)
   let p8:=fun hu=>k212 p7 hu
   k44 p3 p4 p8
  have k296:c 19 = 0 → c 9 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k243 hu
   let p1:=fun hu=>k112 hu a0
   let p2:=nn (fun hu=>k12 p1 hu a1)
   let p3:=fun hu=>k115 p2 hu
   let p4:=fun hu=>k52 hu a0
   let p5:=fun hu=>k237 hu
   let p6:=nn (fun hu=>k2 p4 p5 hu)
   let p7:=fun hu=>k53 p6 hu
   k30 p0 p3 p7
  have k297:c 17 = 0 → c 7 ≠ 0 → c 34 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=nn (fun hu=>k48 p0 hu a3)
   let p2:=fun hu=>k96 hu p1
   let p3:=fun hu=>k157 a0 hu
   let p4:=nn (fun hu=>k36 p3 a2 hu)
   let p5:=fun hu=>k94 hu p4
   k9 a1 p2 p5
  have k298:c 35 = 0 → c 29 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k202 hu a0
   let p1:=nn (fun hu=>k31 p0 hu a1)
   let p2:=fun hu=>k179 hu p1
   let p3:=fun hu=>k58 hu a0
   let p4:=fun hu=>k238 hu
   let p5:=nn (fun hu=>k3 p3 p4 hu)
   let p6:=fun hu=>k56 p5 hu
   k23 a2 p2 p6
  have k299:c 17 = 0 → c 34 ≠ 1 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k220 a2 hu
   let p1:=nn (fun hu=>k297 a0 hu a1 p0)
   let p2:=fun hu=>k90 p1 hu
   let p3:=fun hu=>k247 hu
   let p4:=nn (fun hu=>k16 p2 p3 hu)
   let p5:=fun hu=>k119 hu a2
   let p6:=fun hu=>k296 hu p5
   let p7:=fun hu=>k163 a0 hu
   let p8:=nn (fun hu=>k48 p7 hu p0)
   let p9:=fun hu=>k169 hu p8
   let p10:=nn (fun hu=>k21 p6 p9 hu)
   k140 p4 p10
  have k300:c 27 = 2 → c 12 ≠ 0 → c 17 ≠ 2 → c 21 ≠ 0 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k129 hu a0
   let p1:=nn (fun hu=>k14 a1 hu p0)
   let p2:=fun hu=>k131 p1 hu
   let p3:=fun hu=>k299 hu p2 a4
   let p4:=nn (fun hu=>k19 p3 hu a2)
   let p5:=fun hu=>k134 hu p4
   let p6:=fun hu=>k138 hu a4
   let p7:=nn (fun hu=>k15 hu p5 p6)
   let p8:=fun hu=>k65 hu p7
   let p9:=fun hu=>k240 hu
   let p10:=fun hu=>k198 a0 hu
   let p11:=fun hu=>k298 hu p10 a3
   let p12:=fun hu=>k161 p4 hu
   let p13:=nn (fun hu=>k39 p11 p12 hu)
   let p14:=fun hu=>k69 hu p13
   k5 p8 p9 p14
  have k301:c 12 ≠ 0 → c 17 ≠ 2 → c 16 = 0 → c 26 ≠ 2 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k150 a2 hu
   let p1:=fun hu=>k147 a2 hu
   let p2:=fun hu=>k300 hu a0 a1 p1 a4
   let p3:=nn (fun hu=>k29 p0 hu p2)
   let p4:=fun hu=>k194 hu p3
   let p5:=nn (fun hu=>k28 hu p4 a3)
   let p6:=fun hu=>k62 hu p5
   let p7:=fun hu=>k239 hu
   let p8:=fun hu=>k128 hu p3
   let p9:=nn (fun hu=>k14 a0 p8 hu)
   let p10:=fun hu=>k61 hu p9
   k4 p6 p7 p10
  have k302:c 17 = 1 → c 34 ≠ 0 → c 21 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k134 hu a0
   let p1:=nn (fun hu=>k15 hu p0 a3)
   let p2:=fun hu=>k65 hu p1
   let p3:=fun hu=>k240 hu
   let p4:=nn (fun hu=>k5 p2 p3 hu)
   let p5:=fun hu=>k158 a0 hu
   let p6:=nn (fun hu=>k36 a1 p5 hu)
   let p7:=fun hu=>k201 hu p6
   let p8:=fun hu=>k298 hu p7 a2
   let p9:=fun hu=>k161 a0 hu
   let p10:=nn (fun hu=>k39 p8 p9 hu)
   k69 p4 p10
  have k303:c 17 ≠ 2 → c 16 = 0 → c 26 ≠ 2 → c 33 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k301 hu a0 a1 a2 a3)
   let p1:=fun hu=>k130 p0 hu
   let p2:=fun hu=>k147 a1 hu
   let p3:=fun hu=>k138 hu a3
   let p4:=fun hu=>k302 hu p1 p2 p3
   let p5:=nn (fun hu=>k19 hu p4 a0)
   let p6:=nn (fun hu=>k299 p5 hu a3)
   let p7:=fun hu=>k93 hu p6
   let p8:=fun hu=>k87 hu p0
   let p9:=fun hu=>k242 hu
   let p10:=nn (fun hu=>k8 p8 p9 hu)
   let p11:=fun hu=>k86 p10 hu
   let p12:=nn (fun hu=>k9 hu p7 p11)
   let p13:=fun hu=>k90 p12 hu
   let p14:=fun hu=>k247 hu
   let p15:=fun hu=>k119 hu a3
   let p16:=fun hu=>k296 hu p15
   let p17:=fun hu=>k163 p5 hu
   let p18:=fun hu=>k220 a3 hu
   let p19:=nn (fun hu=>k48 p17 hu p18)
   let p20:=fun hu=>k169 hu p19
   let p21:=nn (fun hu=>k21 p16 p20 hu)
   let p22:=fun hu=>k140 hu p21
   k16 p13 p14 p22
  have k304:c 7 = 0 → c 33 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k119 hu a1
   let p1:=fun hu=>k296 hu p0
   let p2:=fun hu=>k95 a0 hu
   let p3:=fun hu=>k220 a1 hu
   let p4:=nn (fun hu=>k48 p2 hu p3)
   let p5:=fun hu=>k169 hu p4
   let p6:=fun hu=>k90 a0 hu
   let p7:=fun hu=>k247 hu
   let p8:=nn (fun hu=>k16 p6 p7 hu)
   let p9:=fun hu=>k140 p8 hu
   k21 p1 p5 p9
  have k305:c 12 = 2 → c 27 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k239 hu
   let p1:=fun hu=>k61 hu a0
   let p2:=nn (fun hu=>k4 hu p0 p1)
   let p3:=fun hu=>k62 p2 hu
   let p4:=fun hu=>k129 a0 hu
   let p5:=nn (fun hu=>k29 a1 hu p4)
   let p6:=fun hu=>k194 hu p5
   k28 p3 p6 a2
  have k306:c 12 = 1 → c 35 ≠ 2 → c 34 ≠ 2 → c 27 ≠ 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k131 a0 hu
   let p1:=nn (fun hu=>k36 hu p0 a2)
   let p2:=fun hu=>k199 hu p1
   let p3:=fun hu=>k128 a0 hu
   let p4:=nn (fun hu=>k29 a3 p3 hu)
   let p5:=fun hu=>k198 p4 hu
   let p6:=nn (fun hu=>k31 p2 hu p5)
   let p7:=fun hu=>k298 hu p5 a4
   let p8:=nn (fun hu=>k39 p7 hu a1)
   k203 p6 p8
  have k307:c 16 = 0 → c 26 ≠ 2 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k304 hu a2
   let p1:=nn (fun hu=>k303 hu a0 a1 a2)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k159 p1 hu
   let p4:=fun hu=>k150 a0 hu
   let p5:=fun hu=>k147 a0 hu
   let p6:=fun hu=>k306 hu p2 p3 p4 p5
   let p7:=fun hu=>k305 hu p4 a1
   let p8:=nn (fun hu=>k14 hu p6 p7)
   let p9:=fun hu=>k130 p8 hu
   let p10:=nn (fun hu=>k36 p9 hu p3)
   let p11:=fun hu=>k93 hu p10
   let p12:=fun hu=>k87 hu p8
   let p13:=fun hu=>k242 hu
   let p14:=nn (fun hu=>k8 p12 p13 hu)
   let p15:=fun hu=>k86 p14 hu
   k9 p0 p11 p15
  have k308:c 45 = 1 → c 46 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k235 a0 hu
   let p1:=nn (fun hu=>k50 hu p0 a1)
   let p2:=fun hu=>k224 hu p1
   let p3:=fun hu=>k251 hu
   let p4:=fun hu=>k245 hu
   let p5:=fun hu=>k222 hu a0
   let p6:=nn (fun hu=>k40 p4 p5 hu)
   let p7:=fun hu=>k221 p6 hu
   k41 p2 p3 p7
  have k309:c 20 = 2 → c 33 = 2 → c 16 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k175 a0 hu
   let p1:=fun hu=>k307 hu p0 a1
   let p2:=fun hu=>k146 hu a0
   k18 p1 a2 p2
  have k310:c 36 = 2 → c 8 ≠ 0 → c 33 = 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k243 hu
   let p1:=fun hu=>k308 hu a3
   let p2:=fun hu=>k223 a0 hu
   let p3:=nn (fun hu=>k49 hu p1 p2)
   let p4:=fun hu=>k230 hu p3
   let p5:=fun hu=>k295 hu
   let p6:=nn (fun hu=>k45 p4 p5 hu)
   let p7:=fun hu=>k183 hu p6
   let p8:=fun hu=>k278 hu p7
   let p9:=nn (fun hu=>k10 a1 p8 hu)
   let p10:=fun hu=>k106 p9 hu
   let p11:=nn (fun hu=>k30 p0 hu p10)
   let p12:=fun hu=>k115 hu p11
   let p13:=fun hu=>k119 hu a2
   let p14:=nn (fun hu=>k12 hu p12 p13)
   let p15:=fun hu=>k109 p14 hu
   let p16:=fun hu=>k101 p9 hu
   let p17:=nn (fun hu=>k20 p15 hu p16)
   let p18:=fun hu=>k167 p17 hu
   let p19:=fun hu=>k217 a2 hu
   let p20:=nn (fun hu=>k46 hu p18 p19)
   let p21:=fun hu=>k192 hu p20
   let p22:=fun hu=>k249 hu
   let p23:=fun hu=>k251 hu
   let p24:=fun hu=>k221 a0 hu
   let p25:=nn (fun hu=>k41 hu p23 p24)
   let p26:=fun hu=>k224 p25 hu
   let p27:=nn (fun hu=>k50 p26 hu a3)
   let p28:=fun hu=>k184 hu p27
   let p29:=nn (fun hu=>k24 hu p28 p7)
   let p30:=fun hu=>k73 hu p29
   let p31:=fun hu=>k71 hu p17
   let p32:=nn (fun hu=>k6 p30 p31 hu)
   let p33:=fun hu=>k77 p32 hu
   k27 p21 p22 p33
  have k311:c 8 ≠ 0 → c 33 = 2 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k243 hu
   let p1:=fun hu=>k294 hu a2
   let p2:=fun hu=>k308 hu p1
   let p3:=fun hu=>k245 hu
   let p4:=fun hu=>k310 hu a0 a1 p1
   let p5:=nn (fun hu=>k40 p3 hu p4)
   let p6:=fun hu=>k176 hu p5
   let p7:=fun hu=>k154 hu a2
   let p8:=fun hu=>k309 hu a1 p7
   let p9:=nn (fun hu=>k22 hu p6 p8)
   let p10:=fun hu=>k171 p9 hu
   let p11:=fun hu=>k190 hu a2
   let p12:=nn (fun hu=>k26 p10 p11 hu)
   let p13:=fun hu=>k188 p12 hu
   let p14:=nn (fun hu=>k49 hu p2 p13)
   let p15:=fun hu=>k230 hu p14
   let p16:=fun hu=>k295 hu
   let p17:=nn (fun hu=>k45 p15 p16 hu)
   let p18:=fun hu=>k183 hu p17
   let p19:=fun hu=>k278 hu p18
   let p20:=nn (fun hu=>k10 a0 p19 hu)
   let p21:=fun hu=>k106 p20 hu
   let p22:=nn (fun hu=>k30 p0 hu p21)
   let p23:=fun hu=>k115 hu p22
   let p24:=fun hu=>k119 hu a1
   let p25:=nn (fun hu=>k12 hu p23 p24)
   let p26:=fun hu=>k109 p25 hu
   let p27:=fun hu=>k101 p20 hu
   let p28:=nn (fun hu=>k20 p26 hu p27)
   let p29:=fun hu=>k167 p28 hu
   let p30:=fun hu=>k217 a1 hu
   let p31:=nn (fun hu=>k46 hu p29 p30)
   let p32:=fun hu=>k192 hu p31
   let p33:=fun hu=>k249 hu
   let p34:=fun hu=>k234 p14 hu
   let p35:=nn (fun hu=>k50 p34 hu p1)
   let p36:=fun hu=>k184 hu p35
   let p37:=nn (fun hu=>k24 hu p36 p18)
   let p38:=fun hu=>k73 hu p37
   let p39:=fun hu=>k71 hu p28
   let p40:=nn (fun hu=>k6 p38 p39 hu)
   let p41:=fun hu=>k77 p40 hu
   k27 p32 p33 p41
  have k312:c 45 = 0 → c 23 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k234 a0 hu
   let p1:=nn (fun hu=>k50 p0 hu a2)
   let p2:=fun hu=>k184 hu p1
   let p3:=fun hu=>k230 hu a0
   let p4:=fun hu=>k295 hu
   let p5:=nn (fun hu=>k45 p3 p4 hu)
   let p6:=fun hu=>k183 hu p5
   k24 a1 p2 p6
  have k313:c 33 = 2 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k190 hu a1
   let p1:=nn (fun hu=>k311 hu a0 a1)
   let p2:=fun hu=>k102 p1 hu
   let p3:=fun hu=>k294 hu a1
   let p4:=fun hu=>k312 hu p2 p3
   let p5:=fun hu=>k308 hu p3
   let p6:=nn (fun hu=>k49 p4 p5 hu)
   let p7:=fun hu=>k188 hu p6
   let p8:=nn (fun hu=>k26 hu p0 p7)
   let p9:=fun hu=>k171 hu p8
   let p10:=fun hu=>k245 hu
   let p11:=fun hu=>k223 hu p6
   let p12:=nn (fun hu=>k40 p10 hu p11)
   let p13:=fun hu=>k176 hu p12
   let p14:=fun hu=>k154 hu a1
   let p15:=fun hu=>k309 hu a0 p14
   k22 p9 p13 p15
  have k314:c 13 = 0 → c 44 ≠ 1 → c 17 ≠ 1 → c 12 ≠ 2 → c 27 ≠ 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=nn (fun hu=>k19 p0 a2 hu)
   let p2:=fun hu=>k165 p1 hu
   let p3:=nn (fun hu=>k48 hu a1 p2)
   let p4:=fun hu=>k95 hu p3
   let p5:=fun hu=>k65 hu a0
   let p6:=fun hu=>k240 hu
   let p7:=nn (fun hu=>k5 p5 p6 hu)
   let p8:=fun hu=>k69 p7 hu
   let p9:=fun hu=>k159 p1 hu
   let p10:=fun hu=>k306 hu p8 p9 a4 a5
   let p11:=nn (fun hu=>k14 hu p10 a3)
   let p12:=fun hu=>k130 p11 hu
   let p13:=nn (fun hu=>k36 p12 hu p9)
   let p14:=fun hu=>k93 hu p13
   let p15:=fun hu=>k87 hu p11
   let p16:=fun hu=>k242 hu
   let p17:=nn (fun hu=>k8 p15 p16 hu)
   let p18:=fun hu=>k86 p17 hu
   k9 p4 p14 p18
  have k315:c 42 = 2 → c 4 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k249 hu
   let p1:=fun hu=>k193 hu a0
   let p2:=nn (fun hu=>k27 hu p0 p1)
   let p3:=fun hu=>k76 hu p2
   let p4:=fun hu=>k168 hu a0
   let p5:=nn (fun hu=>k20 a2 hu p4)
   let p6:=fun hu=>k71 hu p5
   k6 p3 p6 a1
  have k316:c 42 = 0 → c 12 ≠ 2 → c 27 ≠ 0 → c 21 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k215 hu a0
   let p1:=nn (fun hu=>k34 p0 hu a4)
   let p2:=fun hu=>k137 hu p1
   let p3:=fun hu=>k83 hu a0
   let p4:=fun hu=>k241 hu
   let p5:=nn (fun hu=>k7 p3 p4 hu)
   let p6:=fun hu=>k81 p5 hu
   let p7:=nn (fun hu=>k15 hu p2 p6)
   let p8:=fun hu=>k219 p1 hu
   let p9:=nn (fun hu=>k314 p7 p8 hu a1 a2 a3)
   let p10:=nn (fun hu=>k302 p9 hu a3 p6)
   let p11:=fun hu=>k130 hu p10
   let p12:=fun hu=>k65 hu p7
   let p13:=fun hu=>k240 hu
   let p14:=nn (fun hu=>k5 p12 p13 hu)
   let p15:=fun hu=>k69 p14 hu
   let p16:=fun hu=>k38 p10 hu
   let p17:=fun hu=>k306 hu p15 p16 a2 a3
   k14 p11 p17 a1
  have k317:c 9 ≠ 2 → c 33 = 0 → c 12 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k242 hu
   let p1:=fun hu=>k247 hu
   let p2:=fun hu=>k296 hu a0
   let p3:=fun hu=>k117 hu a1
   let p4:=nn (fun hu=>k12 p3 hu a0)
   let p5:=fun hu=>k113 p4 hu
   let p6:=nn (fun hu=>k21 p2 p5 hu)
   let p7:=fun hu=>k140 hu p6
   let p8:=nn (fun hu=>k16 hu p1 p7)
   let p9:=fun hu=>k90 hu p8
   let p10:=fun hu=>k218 a1 hu
   let p11:=fun hu=>k170 p6 hu
   let p12:=nn (fun hu=>k48 p10 hu p11)
   let p13:=fun hu=>k96 hu p12
   let p14:=nn (fun hu=>k9 p9 p13 hu)
   let p15:=fun hu=>k86 hu p14
   let p16:=nn (fun hu=>k8 hu p0 p15)
   let p17:=fun hu=>k87 p16 hu
   let p18:=fun hu=>k164 hu p12
   let p19:=fun hu=>k243 hu
   let p20:=fun hu=>k115 p4 hu
   let p21:=nn (fun hu=>k30 p19 p20 hu)
   let p22:=fun hu=>k156 hu p21
   let p23:=nn (fun hu=>k19 hu p18 p22)
   let p24:=nn (fun hu=>k297 p23 p9 hu p11)
   let p25:=fun hu=>k131 hu p24
   k14 p17 p25 a2
  have k318:c 42 = 1 → c 18 ≠ 0 → c 12 ≠ 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k167 hu a0
   let p1:=nn (fun hu=>k20 a1 p0 hu)
   let p2:=fun hu=>k111 hu p1
   let p3:=fun hu=>k216 hu a0
   let p4:=nn (fun hu=>k34 hu p3 a3)
   k317 p2 p4 a2
  have k319:c 4 = 2 → c 23 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k250 hu
   let p1:=fun hu=>k79 a0 hu
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k210 p2 hu
   let p4:=fun hu=>k75 a0 hu
   let p5:=nn (fun hu=>k24 a1 hu p4)
   let p6:=fun hu=>k184 p5 hu
   k50 p3 p6 a2
  have k320:c 18 = 0 → c 4 ≠ 2 → c 12 ≠ 2 → c 23 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k109 hu a0
   let p1:=fun hu=>k243 hu
   let p2:=fun hu=>k100 hu a0
   let p3:=fun hu=>k70 hu a0
   let p4:=nn (fun hu=>k6 p3 hu a1)
   let p5:=fun hu=>k74 p4 hu
   let p6:=nn (fun hu=>k24 a3 p5 hu)
   let p7:=fun hu=>k104 hu p6
   let p8:=nn (fun hu=>k10 p2 hu p7)
   let p9:=fun hu=>k105 p8 hu
   let p10:=nn (fun hu=>k30 p1 p9 hu)
   let p11:=fun hu=>k116 hu p10
   let p12:=nn (fun hu=>k12 p0 hu p11)
   let p13:=fun hu=>k317 p11 hu a2
   let p14:=nn (fun hu=>k34 p13 hu a4)
   k118 p12 p14
  have k321:c 45 = 2 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k154 hu a1
   let p1:=fun hu=>k190 hu a1
   let p2:=fun hu=>k188 hu a0
   let p3:=nn (fun hu=>k26 hu p1 p2)
   let p4:=fun hu=>k171 hu p3
   let p5:=fun hu=>k245 hu
   let p6:=fun hu=>k223 hu a0
   let p7:=nn (fun hu=>k40 p5 hu p6)
   let p8:=fun hu=>k176 hu p7
   let p9:=nn (fun hu=>k22 p4 p8 hu)
   let p10:=fun hu=>k146 hu p9
   let p11:=nn (fun hu=>k18 hu p0 p10)
   let p12:=fun hu=>k150 p11 hu
   let p13:=fun hu=>k175 p9 hu
   let p14:=fun hu=>k305 hu p12 p13
   let p15:=fun hu=>k147 p11 hu
   let p16:=fun hu=>k313 hu a1
   let p17:=fun hu=>k316 hu p14 p12 p15 p16
   let p18:=fun hu=>k295 hu
   let p19:=fun hu=>k232 hu a0
   let p20:=nn (fun hu=>k45 hu p18 p19)
   let p21:=fun hu=>k181 hu p20
   let p22:=fun hu=>k236 a0 hu
   let p23:=fun hu=>k319 hu p21 p22
   let p24:=fun hu=>k320 hu p23 p14 p21 p16
   let p25:=fun hu=>k318 hu p24 p14 p16
   let p26:=fun hu=>k315 hu p23 p24
   k46 p17 p25 p26
  have k322:c 18 = 1 → c 42 ≠ 2 → c 4 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k167 a0 hu
   let p1:=nn (fun hu=>k46 hu p0 a1)
   let p2:=fun hu=>k192 hu p1
   let p3:=fun hu=>k249 hu
   let p4:=fun hu=>k71 hu a0
   let p5:=nn (fun hu=>k6 a2 p4 hu)
   let p6:=fun hu=>k77 p5 hu
   k27 p2 p3 p6
  have k323:c 17 = 2 → c 12 ≠ 0 → c 33 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k165 a0 hu
   k273 a2 a0 p0 a1
  have k324:c 7 = 2 → c 44 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k247 hu
   let p1:=fun hu=>k91 a0 hu
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k139 p2 hu
   let p4:=fun hu=>k97 a0 hu
   let p5:=nn (fun hu=>k48 a1 hu p4)
   let p6:=fun hu=>k169 hu p5
   k21 p3 p6 a2
  have k325:c 26 ≠ 2 → c 35 ≠ 0 → c 34 ≠ 1 → c 17 ≠ 2 → c 7 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k294 hu a5
   let p1:=fun hu=>k308 hu p0
   let p2:=fun hu=>k321 hu a5
   let p3:=nn (fun hu=>k49 hu p1 p2)
   let p4:=fun hu=>k187 hu p3
   let p5:=fun hu=>k190 hu a5
   let p6:=nn (fun hu=>k26 p4 p5 hu)
   let p7:=fun hu=>k172 hu p6
   let p8:=fun hu=>k154 hu a5
   let p9:=fun hu=>k282 hu a4 a0 p7 p8
   let p10:=nn (fun hu=>k39 a1 hu p9)
   let p11:=fun hu=>k283 hu a4 a0 p7 p8
   k265 p10 a2 p11 a3
  have k326:c 12 ≠ 0 → c 42 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k243 hu
   let p1:=fun hu=>k294 hu a2
   let p2:=fun hu=>k308 hu p1
   let p3:=fun hu=>k321 hu a2
   let p4:=nn (fun hu=>k49 hu p2 p3)
   let p5:=nn (fun hu=>k312 p4 hu p1)
   let p6:=fun hu=>k102 hu p5
   let p7:=fun hu=>k25 p5 hu
   let p8:=fun hu=>k278 hu p7
   let p9:=nn (fun hu=>k10 p6 p8 hu)
   let p10:=fun hu=>k106 p9 hu
   let p11:=nn (fun hu=>k30 p0 hu p10)
   let p12:=fun hu=>k155 hu p11
   let p13:=fun hu=>k73 hu p5
   let p14:=fun hu=>k322 hu a1 p13
   let p15:=fun hu=>k101 p9 hu
   let p16:=nn (fun hu=>k20 hu p14 p15)
   let p17:=fun hu=>k166 p16 hu
   let p18:=nn (fun hu=>k46 p17 hu a1)
   let p19:=fun hu=>k216 hu p18
   let p20:=fun hu=>k313 hu a2
   let p21:=nn (fun hu=>k34 hu p19 p20)
   let p22:=fun hu=>k323 hu a0 p21
   let p23:=nn (fun hu=>k19 hu p12 p22)
   let p24:=fun hu=>k157 p23 hu
   let p25:=fun hu=>k218 p21 hu
   let p26:=fun hu=>k109 hu p16
   let p27:=fun hu=>k115 hu p11
   let p28:=nn (fun hu=>k12 p26 p27 hu)
   let p29:=fun hu=>k114 p28 hu
   let p30:=fun hu=>k324 hu p25 p29
   let p31:=fun hu=>k260 hu a0 p30
   let p32:=nn (fun hu=>k36 p24 p31 hu)
   let p33:=fun hu=>k132 hu p32
   let p34:=nn (fun hu=>k14 a0 hu p33)
   let p35:=fun hu=>k128 p34 hu
   let p36:=fun hu=>k160 p23 hu
   let p37:=nn (fun hu=>k325 hu p36 p31 p22 p30 a2)
   let p38:=fun hu=>k195 p37 hu
   let p39:=nn (fun hu=>k29 hu p35 p38)
   let p40:=fun hu=>k150 hu p39
   let p41:=fun hu=>k154 hu a2
   let p42:=nn (fun hu=>k18 p40 p41 hu)
   let p43:=fun hu=>k196 p39 hu
   let p44:=fun hu=>k126 hu a2
   let p45:=nn (fun hu=>k261 p37 p8 hu p43 p22 p30 p44)
   k149 p42 p45
  have k327:c 12 = 0 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k60 hu a0
   let p1:=fun hu=>k239 hu
   let p2:=nn (fun hu=>k4 p0 p1 hu)
   let p3:=fun hu=>k63 p2 hu
   let p4:=fun hu=>k154 hu a1
   let p5:=nn (fun hu=>k284 a0 p3 hu p4)
   let p6:=fun hu=>k294 hu a1
   let p7:=fun hu=>k308 hu p6
   let p8:=fun hu=>k321 hu a1
   let p9:=nn (fun hu=>k49 hu p7 p8)
   let p10:=fun hu=>k187 hu p9
   let p11:=fun hu=>k190 hu a1
   let p12:=nn (fun hu=>k26 p10 p11 hu)
   k172 p5 p12
  have k328:c 33 = 0 → c 26 = 2 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k327 hu a2
   let p1:=fun hu=>k243 hu
   let p2:=fun hu=>k126 hu a2
   let p3:=fun hu=>k125 hu a1
   let p4:=nn (fun hu=>k13 hu p2 p3)
   let p5:=fun hu=>k98 hu p4
   let p6:=fun hu=>k294 hu a2
   let p7:=fun hu=>k308 hu p6
   let p8:=fun hu=>k321 hu a2
   let p9:=nn (fun hu=>k49 hu p7 p8)
   let p10:=nn (fun hu=>k312 p9 hu p6)
   let p11:=fun hu=>k25 p10 hu
   let p12:=fun hu=>k278 hu p11
   let p13:=nn (fun hu=>k10 p5 p12 hu)
   let p14:=fun hu=>k106 p13 hu
   let p15:=nn (fun hu=>k30 p1 hu p14)
   let p16:=fun hu=>k155 hu p15
   let p17:=fun hu=>k323 hu p0 a0
   let p18:=nn (fun hu=>k19 hu p16 p17)
   let p19:=fun hu=>k157 p18 hu
   let p20:=fun hu=>k218 a0 hu
   let p21:=fun hu=>k117 hu a0
   let p22:=fun hu=>k115 hu p15
   let p23:=nn (fun hu=>k12 p21 p22 hu)
   let p24:=fun hu=>k114 p23 hu
   let p25:=fun hu=>k324 hu p20 p24
   let p26:=fun hu=>k260 hu p0 p25
   let p27:=nn (fun hu=>k36 p19 p26 hu)
   let p28:=fun hu=>k132 hu p27
   let p29:=nn (fun hu=>k14 p0 hu p28)
   let p30:=fun hu=>k128 p29 hu
   let p31:=fun hu=>k195 a1 hu
   let p32:=nn (fun hu=>k29 hu p30 p31)
   let p33:=fun hu=>k150 hu p32
   let p34:=fun hu=>k154 hu a2
   let p35:=nn (fun hu=>k18 p33 p34 hu)
   let p36:=fun hu=>k196 p32 hu
   let p37:=nn (fun hu=>k261 a1 p12 hu p36 p17 p25 p2)
   k149 p35 p37
  have k329:c 26 = 2 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k327 hu a1
   let p1:=fun hu=>k243 hu
   let p2:=fun hu=>k126 hu a1
   let p3:=fun hu=>k125 hu a0
   let p4:=nn (fun hu=>k13 hu p2 p3)
   let p5:=fun hu=>k98 hu p4
   let p6:=fun hu=>k294 hu a1
   let p7:=fun hu=>k308 hu p6
   let p8:=fun hu=>k321 hu a1
   let p9:=nn (fun hu=>k49 hu p7 p8)
   let p10:=nn (fun hu=>k312 p9 hu p6)
   let p11:=fun hu=>k25 p10 hu
   let p12:=fun hu=>k278 hu p11
   let p13:=nn (fun hu=>k10 p5 p12 hu)
   let p14:=fun hu=>k106 p13 hu
   let p15:=nn (fun hu=>k30 p1 hu p14)
   let p16:=fun hu=>k155 hu p15
   let p17:=fun hu=>k241 hu
   let p18:=nn (fun hu=>k326 p0 hu a1)
   let p19:=fun hu=>k84 hu p18
   let p20:=nn (fun hu=>k7 hu p17 p19)
   let p21:=fun hu=>k80 p20 hu
   let p22:=fun hu=>k328 hu a0 a1
   let p23:=fun hu=>k313 hu a1
   let p24:=nn (fun hu=>k34 p22 hu p23)
   let p25:=fun hu=>k137 hu p24
   let p26:=nn (fun hu=>k15 p21 p25 hu)
   let p27:=fun hu=>k135 p26 hu
   let p28:=nn (fun hu=>k19 hu p16 p27)
   let p29:=fun hu=>k157 p28 hu
   let p30:=fun hu=>k163 p28 hu
   let p31:=fun hu=>k219 p24 hu
   let p32:=nn (fun hu=>k48 p30 p31 hu)
   let p33:=fun hu=>k97 hu p32
   let p34:=fun hu=>k260 hu p0 p33
   let p35:=nn (fun hu=>k36 p29 p34 hu)
   let p36:=fun hu=>k132 hu p35
   let p37:=nn (fun hu=>k14 p0 hu p36)
   let p38:=fun hu=>k128 p37 hu
   let p39:=fun hu=>k195 a0 hu
   let p40:=nn (fun hu=>k29 hu p38 p39)
   let p41:=fun hu=>k150 hu p40
   let p42:=fun hu=>k154 hu a1
   let p43:=nn (fun hu=>k18 p41 p42 hu)
   let p44:=fun hu=>k196 p40 hu
   let p45:=nn (fun hu=>k261 a0 p12 hu p44 p27 p33 p2)
   k149 p43 p45
  have k330:c 33 = 1 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k329 hu a1
   let p1:=fun hu=>k241 hu
   let p2:=fun hu=>k327 hu a1
   let p3:=nn (fun hu=>k326 p2 hu a1)
   let p4:=fun hu=>k84 hu p3
   let p5:=nn (fun hu=>k7 hu p1 p4)
   let p6:=fun hu=>k80 p5 hu
   let p7:=fun hu=>k137 hu a0
   let p8:=nn (fun hu=>k15 p6 p7 hu)
   let p9:=fun hu=>k135 p8 hu
   let p10:=fun hu=>k262 hu p6 p9
   let p11:=fun hu=>k243 hu
   let p12:=fun hu=>k294 hu a1
   let p13:=fun hu=>k308 hu p12
   let p14:=fun hu=>k321 hu a1
   let p15:=nn (fun hu=>k49 hu p13 p14)
   let p16:=nn (fun hu=>k312 p15 hu p12)
   let p17:=fun hu=>k102 hu p16
   let p18:=fun hu=>k25 p16 hu
   let p19:=fun hu=>k278 hu p18
   let p20:=nn (fun hu=>k10 p17 p19 hu)
   let p21:=fun hu=>k106 p20 hu
   let p22:=nn (fun hu=>k30 p11 hu p21)
   let p23:=fun hu=>k155 hu p22
   let p24:=nn (fun hu=>k19 hu p23 p9)
   let p25:=fun hu=>k163 p24 hu
   let p26:=fun hu=>k219 a0 hu
   let p27:=nn (fun hu=>k48 p25 p26 hu)
   let p28:=fun hu=>k97 hu p27
   let p29:=fun hu=>k260 hu p2 p28
   k325 p0 p10 p29 p9 p28 a1
  have k331:c 47 = 1 → False :=fun a0=>
   let p0:=fun hu=>k329 hu a0
   let p1:=fun hu=>k330 hu a0
   let p2:=fun hu=>k313 hu a0
   let p3:=nn (fun hu=>k34 hu p1 p2)
   let p4:=fun hu=>k136 hu p3
   let p5:=fun hu=>k327 hu a0
   let p6:=fun hu=>k323 hu p5 p3
   let p7:=fun hu=>k262 hu p4 p6
   let p8:=fun hu=>k218 p3 hu
   let p9:=fun hu=>k117 hu p3
   let p10:=fun hu=>k243 hu
   let p11:=fun hu=>k294 hu a0
   let p12:=fun hu=>k308 hu p11
   let p13:=fun hu=>k321 hu a0
   let p14:=nn (fun hu=>k49 hu p12 p13)
   let p15:=nn (fun hu=>k312 p14 hu p11)
   let p16:=fun hu=>k102 hu p15
   let p17:=fun hu=>k25 p15 hu
   let p18:=fun hu=>k278 hu p17
   let p19:=nn (fun hu=>k10 p16 p18 hu)
   let p20:=fun hu=>k106 p19 hu
   let p21:=nn (fun hu=>k30 p10 hu p20)
   let p22:=fun hu=>k115 hu p21
   let p23:=nn (fun hu=>k12 p9 p22 hu)
   let p24:=fun hu=>k114 p23 hu
   let p25:=fun hu=>k324 hu p8 p24
   let p26:=nn (fun hu=>k325 p0 p7 hu p6 p25 a0)
   k260 p26 p5 p25
  have k332:c 47 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k331 hu
   let p1:=fun hu=>k257 hu
   k51 a0 p0 p1
  have k333:c 16 = 0 → False :=fun a0=>
   let p0:=fun hu=>k153 a0 hu
   k332 p0
  have k334:c 24 = 0 → False :=fun a0=>
   let p0:=fun hu=>k189 a0 hu
   k332 p0
  have k335:c 43 = 0 → False :=fun a0=>
   let p0:=fun hu=>k233 a0 hu
   k332 p0
  have k336:c 43 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k255 hu
   k47 p0 p1 a0
  have k337:c 21 = 2 → False :=fun a0=>
   let p0:=fun hu=>k180 a0 hu
   k336 p0
  have k338:c 45 = 2 → False :=fun a0=>
   let p0:=fun hu=>k295 hu
   let p1:=fun hu=>k232 hu a0
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=fun hu=>k334 hu
   let p5:=fun hu=>k188 hu a0
   let p6:=nn (fun hu=>k26 p4 hu p5)
   let p7:=fun hu=>k186 p6 hu
   let p8:=fun hu=>k256 hu
   k43 p3 p7 p8
  have k339:c 8 = 0 → c 18 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k102 a0 hu
   let p1:=fun hu=>k100 a0 hu
   let p2:=nn (fun hu=>k20 p1 a1 hu)
   let p3:=fun hu=>k168 p2 hu
   let p4:=fun hu=>k271 a0 p3 hu
   let p5:=fun hu=>k312 hu p0 p4
   let p6:=fun hu=>k308 hu p4
   let p7:=fun hu=>k338 hu
   k49 p5 p6 p7
  have k340:c 23 = 2 → False :=fun a0=>
   let p0:=fun hu=>k25 hu a0
   let p1:=fun hu=>k185 a0 hu
   let p2:=fun hu=>k312 hu p0 p1
   let p3:=fun hu=>k308 hu p1
   let p4:=fun hu=>k338 hu
   k49 p2 p3 p4
  have k341:c 8 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k278 a0 hu)
   k340 p0
  have k342:c 9 = 1 → False :=fun a0=>
   let p0:=fun hu=>k110 a0 hu
   let p1:=fun hu=>k339 hu p0
   let p2:=fun hu=>k341 hu
   let p3:=nn (fun hu=>k10 p1 p2 hu)
   let p4:=fun hu=>k243 hu
   let p5:=fun hu=>k115 a0 hu
   let p6:=nn (fun hu=>k30 p4 p5 hu)
   k106 p3 p6
  have k343:c 29 ≠ 0 → c 46 = 2 → c 34 ≠ 1 → c 12 ≠ 0 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k337 hu
   let p1:=fun hu=>k263 hu p0 a0
   let p2:=fun hu=>k295 hu
   k286 a2 a0 p1 a3 a4 p2 a1
  have k344:c 29 = 0 → c 27 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k178 hu a0
   let p2:=fun hu=>k337 hu
   let p3:=nn (fun hu=>k23 p1 hu p2)
   let p4:=fun hu=>k148 hu p3
   let p5:=fun hu=>k196 hu a0
   let p6:=nn (fun hu=>k29 p5 a1 hu)
   let p7:=fun hu=>k152 hu p6
   k18 p0 p4 p7
  have k345:c 33 = 0 → c 12 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k136 hu a0
   let p1:=fun hu=>k323 hu a1 a0
   let p2:=fun hu=>k262 hu p0 p1
   let p3:=fun hu=>k243 hu
   let p4:=fun hu=>k117 hu a0
   let p5:=fun hu=>k342 hu
   let p6:=nn (fun hu=>k12 p4 p5 hu)
   let p7:=fun hu=>k116 p6 hu
   let p8:=nn (fun hu=>k30 p3 hu p7)
   let p9:=fun hu=>k155 hu p8
   let p10:=nn (fun hu=>k19 hu p9 p1)
   let p11:=fun hu=>k157 p10 hu
   let p12:=fun hu=>k218 a0 hu
   let p13:=fun hu=>k114 p6 hu
   let p14:=fun hu=>k324 hu p12 p13
   let p15:=fun hu=>k260 hu a1 p14
   let p16:=nn (fun hu=>k36 p11 p15 hu)
   let p17:=fun hu=>k132 hu p16
   let p18:=nn (fun hu=>k14 a1 hu p17)
   let p19:=fun hu=>k128 p18 hu
   let p20:=fun hu=>k344 hu p19
   let p21:=fun hu=>k201 hu p16
   let p22:=nn (fun hu=>k31 p20 hu p21)
   let p23:=fun hu=>k203 p22 hu
   let p24:=fun hu=>k337 hu
   let p25:=fun hu=>k263 hu p24 p20
   k39 p2 p23 p25
  have k346:c 17 ≠ 2 → c 13 ≠ 0 → c 29 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 hu a1 a0
   let p1:=fun hu=>k265 hu a3 a2 a0
   let p2:=nn (fun hu=>k39 p0 p1 hu)
   let p3:=fun hu=>k337 hu
   k263 p2 p3 a2
  have k347:c 13 ≠ 0 → c 29 ≠ 0 → c 34 ≠ 1 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k342 hu
   let p1:=fun hu=>k345 hu a3
   let p2:=nn (fun hu=>k346 hu a0 a1 a2)
   let p3:=fun hu=>k135 hu p2
   let p4:=nn (fun hu=>k15 a0 hu p3)
   let p5:=fun hu=>k137 p4 hu
   let p6:=nn (fun hu=>k34 p1 p5 hu)
   let p7:=fun hu=>k119 hu p6
   let p8:=nn (fun hu=>k12 hu p0 p7)
   let p9:=fun hu=>k109 p8 hu
   let p10:=fun hu=>k217 p6 hu
   let p11:=fun hu=>k343 a1 hu a2 a3 a0
   let p12:=fun hu=>k308 hu p11
   let p13:=fun hu=>k338 hu
   let p14:=nn (fun hu=>k49 hu p12 p13)
   let p15:=nn (fun hu=>k312 p14 hu p11)
   let p16:=fun hu=>k73 hu p15
   let p17:=fun hu=>k322 hu p10 p16
   let p18:=fun hu=>k102 hu p15
   let p19:=fun hu=>k341 hu
   let p20:=nn (fun hu=>k10 p18 p19 hu)
   let p21:=fun hu=>k101 p20 hu
   k20 p9 p17 p21
  have k348:c 18 = 0 → c 42 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k166 a0 hu
   let p1:=nn (fun hu=>k46 p0 hu a1)
   let p2:=fun hu=>k216 hu p1
   let p3:=fun hu=>k109 hu a0
   let p4:=fun hu=>k342 hu
   let p5:=nn (fun hu=>k12 p3 p4 hu)
   let p6:=fun hu=>k119 p5 hu
   k34 a2 p2 p6
  have k349:c 23 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k312 hu a0 a1
   let p1:=fun hu=>k308 hu a1
   let p2:=fun hu=>k338 hu
   k49 p0 p1 p2
  have k350:c 9 = 2 → c 18 ≠ 0 → c 13 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=nn (fun hu=>k20 a1 hu p0)
   let p2:=fun hu=>k80 hu a2
   let p3:=fun hu=>k241 hu
   let p4:=nn (fun hu=>k7 p2 p3 hu)
   let p5:=fun hu=>k84 p4 hu
   let p6:=nn (fun hu=>k322 p1 p5 hu)
   let p7:=fun hu=>k243 hu
   let p8:=fun hu=>k116 a0 hu
   let p9:=nn (fun hu=>k30 p7 hu p8)
   let p10:=fun hu=>k155 hu p9
   let p11:=fun hu=>k119 a0 hu
   let p12:=fun hu=>k291 a2 p10 p11 hu
   let p13:=nn (fun hu=>k349 hu p12)
   k73 p6 p13
  have k351:c 13 = 0 → c 33 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k80 hu a0
   let p1:=fun hu=>k241 hu
   let p2:=nn (fun hu=>k7 p0 p1 hu)
   let p3:=fun hu=>k84 p2 hu
   let p4:=fun hu=>k348 hu p3 a1
   let p5:=fun hu=>k350 hu p4 a0
   let p6:=fun hu=>k295 hu
   let p7:=fun hu=>k276 p3 p5 p6 hu
   let p8:=nn (fun hu=>k349 hu p7)
   let p9:=fun hu=>k102 hu p8
   let p10:=fun hu=>k341 hu
   let p11:=nn (fun hu=>k10 p9 p10 hu)
   let p12:=fun hu=>k73 hu p8
   let p13:=fun hu=>k322 hu p3 p12
   let p14:=nn (fun hu=>k20 p4 p13 hu)
   k101 p11 p14
  have k352:c 13 ≠ 0 → c 34 ≠ 1 → c 12 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k347 a0 hu a1 a2)
   let p1:=nn (fun hu=>k344 p0 hu)
   let p2:=fun hu=>k128 hu p1
   let p3:=fun hu=>k199 p0 hu
   let p4:=nn (fun hu=>k36 p3 a1 hu)
   let p5:=fun hu=>k132 hu p4
   k14 a2 p2 p5
  have k353:c 33 = 1 → c 12 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k35 hu a0
   let p1:=fun hu=>k351 hu p0
   let p2:=nn (fun hu=>k352 p1 hu a1)
   let p3:=fun hu=>k158 hu p2
   let p4:=fun hu=>k137 hu a0
   let p5:=nn (fun hu=>k15 p1 p4 hu)
   let p6:=fun hu=>k135 p5 hu
   let p7:=nn (fun hu=>k19 hu p3 p6)
   let p8:=fun hu=>k163 p7 hu
   let p9:=fun hu=>k219 a0 hu
   let p10:=nn (fun hu=>k260 p2 a1 hu)
   let p11:=fun hu=>k97 p10 hu
   k48 p8 p9 p11
  have k354:c 23 = 0 → c 12 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k345 hu a1
   let p1:=fun hu=>k353 hu a1
   let p2:=nn (fun hu=>k34 p0 p1 hu)
   let p3:=fun hu=>k217 p2 hu
   let p4:=fun hu=>k348 hu p3 p0
   let p5:=fun hu=>k73 hu a0
   let p6:=fun hu=>k322 hu p3 p5
   let p7:=fun hu=>k102 hu a0
   let p8:=fun hu=>k25 a0 hu
   let p9:=fun hu=>k278 hu p8
   let p10:=nn (fun hu=>k10 p7 p9 hu)
   let p11:=fun hu=>k101 p10 hu
   k20 p4 p6 p11
  have k355:c 12 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k354 hu a0
   let p1:=fun hu=>k345 hu a0
   let p2:=fun hu=>k353 hu a0
   let p3:=nn (fun hu=>k34 p1 p2 hu)
   let p4:=fun hu=>k217 p3 hu
   let p5:=fun hu=>k119 hu p3
   let p6:=fun hu=>k295 hu
   let p7:=fun hu=>k276 p4 p5 p6 hu
   k349 p0 p7
  have k356:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k60 a0 hu
   k355 p0
  have k357:c 27 = 0 → False :=fun a0=>
   let p0:=fun hu=>k127 hu a0
   k355 p0
  have k358:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k130 hu a0
   let p1:=fun hu=>k345 hu p0
   let p2:=fun hu=>k351 hu p1
   let p3:=fun hu=>k37 a0 hu
   k352 p2 p3 p0
  have k359:c 2 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k356 hu
   let p1:=fun hu=>k239 hu
   k4 p0 p1 a0
  have k360:c 26 = 2 → False :=fun a0=>
   let p0:=fun hu=>k63 hu a0
   k359 p0
  have k361:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k136 a0 hu
   k351 a0 p0
  have k362:c 16 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k355 hu)
   let p1:=fun hu=>k360 hu
   let p2:=fun hu=>k333 hu
   let p3:=nn (fun hu=>k18 p2 a0 hu)
   let p4:=fun hu=>k146 p3 hu
   k284 p0 p1 p4 a0
  have k363:c 21 = 1 → False :=fun a0=>
   let p0:=fun hu=>k148 hu a0
   k362 p0
  have k364:c 27 = 1 → False :=fun a0=>
   let p0:=fun hu=>k151 hu a0
   k362 p0
  have k365:c 21 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k337 hu
   k23 a0 p0 p1
  have k366:c 29 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k344 a0 hu)
   k364 p0
  have k367:c 27 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k357 hu
   let p1:=fun hu=>k364 hu
   k29 p0 p1 a0
  have k368:c 1 = 0 → False :=fun a0=>
   let p0:=fun hu=>k55 a0 hu
   k365 p0
  have k369:c 35 = 2 → False :=fun a0=>
   let p0:=fun hu=>k368 hu
   let p1:=fun hu=>k238 hu
   let p2:=fun hu=>k59 hu a0
   k3 p0 p1 p2
  have k370:c 29 = 2 → False :=fun a0=>
   let p0:=fun hu=>k198 hu a0
   k367 p0
  have k371:c 29 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k370 hu
   k31 p0 a0 p1
  have k372:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k200 hu a0
   k371 p0
  have k373:c 35 = 1 → False :=fun a0=>
   let p0:=fun hu=>k203 hu a0
   k371 p0
  have k374:c 34 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k358 hu
   let p1:=fun hu=>k372 hu
   k36 p0 p1 a0
  have k375:c 17 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k369 hu
   let p2:=nn (fun hu=>k39 hu p0 p1)
   let p3:=fun hu=>k361 hu
   k262 p2 p3 a0
  have k376:False :=
   let p0:=nn (fun hu=>k375 hu)
   let p1:=nn (fun hu=>k374 hu)
   k159 p0 p1
  exact k376
