import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27592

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

end PEqualNP.Outside.L_lib_27592

open PEqualNP.Outside.L_lib_27592 in
theorem PEqualNP.Outside.L_lib_27592 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 8), (0, 19), (0, 27), (1, 12), (1, 17), (1, 26), (1, 33), (2, 3), (2, 14), (2, 27), (2, 46), (3, 10), (3, 23), (3, 48), (4, 16), (4, 18), (4, 20), (4, 22), (5, 11), (5, 12), (5, 13), (5, 37), (6, 20), (6, 21), (6, 22), (6, 25), (7, 19), (7, 32), (7, 36), (8, 34), (8, 38), (8, 39), (9, 15), (9, 19), (9, 47), (10, 14), (10, 16), (10, 18), (11, 22), (11, 25), (11, 40), (12, 17), (13, 25), (13, 38), (13, 39), (14, 24), (14, 47), (15, 18), (15, 22), (15, 40), (16, 28), (16, 48), (17, 37), (17, 44), (18, 47), (19, 23), (19, 28), (19, 29), (19, 30), (19, 31), (19, 35), (19, 39), (19, 40), (19, 45), (19, 48), (20, 28), (20, 35), (21, 35), (21, 42), (21, 45), (23, 27), (24, 29), (24, 31), (24, 46), (25, 42), (26, 33), (26, 43), (26, 44), (27, 34), (29, 47), (30, 33), (30, 43), (31, 32), (32, 41), (32, 46), (33, 43), (34, 41), (34, 46), (36, 41), (36, 42), (36, 45), (37, 44), (38, 41), (38, 42), (43, 44)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 26) (col0 33) (col0 n)
  have h : ∀ e ∈ [(0, 8), (0, 19), (0, 27), (1, 12), (1, 17), (1, 26), (1, 33), (2, 3), (2, 14), (2, 27), (2, 46), (3, 10), (3, 23), (3, 48), (4, 16), (4, 18), (4, 20), (4, 22), (5, 11), (5, 12), (5, 13), (5, 37), (6, 20), (6, 21), (6, 22), (6, 25), (7, 19), (7, 32), (7, 36), (8, 34), (8, 38), (8, 39), (9, 15), (9, 19), (9, 47), (10, 14), (10, 16), (10, 18), (11, 22), (11, 25), (11, 40), (12, 17), (13, 25), (13, 38), (13, 39), (14, 24), (14, 47), (15, 18), (15, 22), (15, 40), (16, 28), (16, 48), (17, 37), (17, 44), (18, 47), (19, 23), (19, 28), (19, 29), (19, 30), (19, 31), (19, 35), (19, 39), (19, 40), (19, 45), (19, 48), (20, 28), (20, 35), (21, 35), (21, 42), (21, 45), (23, 27), (24, 29), (24, 31), (24, 46), (25, 42), (26, 33), (26, 43), (26, 44), (27, 34), (29, 47), (30, 33), (30, 43), (31, 32), (32, 41), (32, 46), (33, 43), (34, 41), (34, 46), (36, 41), (36, 42), (36, 45), (37, 44), (38, 41), (38, 42), (43, 44)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 26) (col0 33) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 26 = 0 := perm_left (col0 26) (col0 33)
  have cv0 : c 33 = 1 := perm_right (col0 26) (col0 33) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e94 := (peel h).1
  have k0 : c 26 ≠ 0 → False := fun h => h cu0
  have k1 : c 33 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 3 = 0 → c 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k8 : c 3 = 1 → c 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k9 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k10 : c 4 = 0 → c 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k11 : c 4 = 0 → c 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k12 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k13 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k14 : c 6 = 0 → c 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k15 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k16 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k17 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k18 : c 8 = 0 → c 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k20 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k21 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k22 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k23 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k24 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k25 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k26 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k27 : c 15 = 0 → c 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k28 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k29 : c 16 = 0 → c 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k30 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k31 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k32 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k33 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k34 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k35 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k36 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k38 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k39 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k40 : c 22 = 0 → c 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k41 : c 22 = 1 → c 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k42 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k43 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k44 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k45 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k46 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k47 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k48 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k49 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k50 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k51 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k52 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k53 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k54 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k55 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k56 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k57 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k58 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k59 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k60 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k61 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k62 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k63 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k64 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k65 : c 42 = 0 → c 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k66 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k67 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k68 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k69 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k70 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k71 : c 46 = 0 → c 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k72 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k73 : c 47 = 0 → c 47 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k74 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k75 : c 0 = 0 → c 8 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k76 : c 0 = 1 → c 8 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k77 : c 0 = 2 → c 8 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k78 : c 0 = 1 → c 19 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k79 : c 0 = 2 → c 19 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k80 : c 0 = 0 → c 27 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k81 : c 0 = 1 → c 27 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k82 : c 0 = 2 → c 27 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k83 : c 1 = 2 → c 12 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k84 : c 1 = 2 → c 17 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k85 : c 1 = 0 → c 26 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k86 : c 1 = 1 → c 33 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k87 : c 2 = 0 → c 3 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k88 : c 2 = 1 → c 3 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k89 : c 2 = 2 → c 3 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k90 : c 2 = 0 → c 14 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k91 : c 2 = 1 → c 14 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k92 : c 2 = 2 → c 14 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k93 : c 2 = 0 → c 27 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k94 : c 2 = 1 → c 27 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k95 : c 2 = 2 → c 27 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k96 : c 2 = 0 → c 46 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k97 : c 2 = 1 → c 46 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k98 : c 2 = 2 → c 46 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k99 : c 3 = 0 → c 10 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k100 : c 3 = 1 → c 10 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k101 : c 3 = 2 → c 10 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k102 : c 3 = 0 → c 23 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k103 : c 3 = 1 → c 23 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k104 : c 3 = 2 → c 23 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k105 : c 3 = 0 → c 48 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k106 : c 3 = 1 → c 48 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k107 : c 3 = 2 → c 48 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k108 : c 4 = 0 → c 16 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k109 : c 4 = 1 → c 16 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k110 : c 4 = 2 → c 16 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k111 : c 4 = 0 → c 18 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k112 : c 4 = 1 → c 18 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k113 : c 4 = 2 → c 18 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k114 : c 4 = 0 → c 20 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k115 : c 4 = 1 → c 20 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k116 : c 4 = 2 → c 20 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k117 : c 4 = 0 → c 22 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k118 : c 4 = 1 → c 22 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k119 : c 4 = 2 → c 22 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k120 : c 5 = 0 → c 11 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k121 : c 5 = 1 → c 12 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k122 : c 5 = 0 → c 13 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k123 : c 5 = 2 → c 37 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k124 : c 6 = 0 → c 20 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k125 : c 6 = 1 → c 20 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k126 : c 6 = 2 → c 20 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k127 : c 6 = 0 → c 21 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k128 : c 6 = 1 → c 21 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k129 : c 6 = 2 → c 21 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k130 : c 6 = 0 → c 22 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k131 : c 6 = 1 → c 22 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k132 : c 6 = 2 → c 22 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k133 : c 6 = 0 → c 25 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k134 : c 6 = 1 → c 25 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k135 : c 6 = 2 → c 25 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k136 : c 7 = 1 → c 19 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k137 : c 7 = 2 → c 19 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k138 : c 7 = 0 → c 32 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k139 : c 7 = 1 → c 32 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k140 : c 7 = 2 → c 32 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k141 : c 7 = 0 → c 36 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k142 : c 7 = 1 → c 36 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k143 : c 7 = 2 → c 36 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k144 : c 8 = 0 → c 34 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k145 : c 8 = 1 → c 34 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k146 : c 8 = 2 → c 34 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k147 : c 8 = 0 → c 38 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k148 : c 8 = 1 → c 38 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k149 : c 8 = 2 → c 38 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k150 : c 8 = 0 → c 39 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k151 : c 8 = 1 → c 39 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k152 : c 9 = 0 → c 15 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k153 : c 9 = 1 → c 15 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k154 : c 9 = 2 → c 15 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k155 : c 9 = 1 → c 19 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k156 : c 9 = 2 → c 19 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k157 : c 9 = 0 → c 47 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k158 : c 9 = 1 → c 47 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k159 : c 9 = 2 → c 47 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k160 : c 10 = 0 → c 14 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k161 : c 10 = 1 → c 14 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k162 : c 10 = 2 → c 14 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k163 : c 10 = 0 → c 16 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k164 : c 10 = 1 → c 16 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k165 : c 10 = 2 → c 16 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k166 : c 10 = 0 → c 18 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k167 : c 10 = 1 → c 18 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k168 : c 10 = 2 → c 18 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k169 : c 11 = 1 → c 22 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k170 : c 11 = 2 → c 22 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k171 : c 11 = 1 → c 25 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k172 : c 11 = 2 → c 25 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k173 : c 11 = 1 → c 40 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k174 : c 11 = 2 → c 40 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k175 : c 12 = 0 → c 17 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k176 : c 13 = 1 → c 25 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k177 : c 13 = 2 → c 25 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k178 : c 13 = 1 → c 38 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k179 : c 13 = 2 → c 38 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k180 : c 13 = 1 → c 39 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k181 : c 13 = 2 → c 39 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k182 : c 14 = 0 → c 24 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k183 : c 14 = 1 → c 24 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k184 : c 14 = 2 → c 24 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k185 : c 14 = 0 → c 47 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k186 : c 14 = 1 → c 47 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k187 : c 14 = 2 → c 47 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k188 : c 15 = 0 → c 18 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k189 : c 15 = 1 → c 18 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k190 : c 15 = 2 → c 18 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k191 : c 15 = 0 → c 22 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k192 : c 15 = 1 → c 22 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k193 : c 15 = 2 → c 22 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k194 : c 15 = 0 → c 40 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k195 : c 16 = 0 → c 28 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k196 : c 16 = 1 → c 28 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k197 : c 16 = 2 → c 28 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k198 : c 16 = 0 → c 48 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k199 : c 16 = 1 → c 48 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k200 : c 16 = 2 → c 48 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k201 : c 17 = 0 → c 37 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k202 : c 17 = 1 → c 44 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k203 : c 18 = 0 → c 47 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k204 : c 18 = 1 → c 47 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k205 : c 18 = 2 → c 47 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k206 : c 19 = 1 → c 23 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k207 : c 19 = 2 → c 23 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k208 : c 19 = 0 → c 28 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k209 : c 19 = 1 → c 28 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k210 : c 19 = 2 → c 28 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k211 : c 19 = 1 → c 29 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k212 : c 19 = 2 → c 29 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k213 : c 19 = 0 → c 30 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k214 : c 19 = 1 → c 31 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k215 : c 19 = 2 → c 31 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k216 : c 19 = 1 → c 35 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k217 : c 19 = 2 → c 35 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k218 : c 19 = 1 → c 39 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k219 : c 19 = 2 → c 39 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k220 : c 19 = 1 → c 40 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k221 : c 19 = 2 → c 40 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k222 : c 19 = 1 → c 45 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k223 : c 19 = 2 → c 45 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k224 : c 19 = 1 → c 48 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k225 : c 19 = 2 → c 48 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k226 : c 20 = 0 → c 28 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k227 : c 20 = 1 → c 28 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k228 : c 20 = 2 → c 28 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k229 : c 20 = 0 → c 35 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k230 : c 20 = 1 → c 35 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k231 : c 20 = 2 → c 35 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k232 : c 21 = 0 → c 35 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k233 : c 21 = 1 → c 35 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k234 : c 21 = 2 → c 35 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k235 : c 21 = 0 → c 42 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k236 : c 21 = 1 → c 42 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k237 : c 21 = 2 → c 42 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k238 : c 21 = 0 → c 45 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k239 : c 21 = 1 → c 45 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k240 : c 21 = 2 → c 45 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k241 : c 23 = 0 → c 27 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k242 : c 23 = 1 → c 27 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k243 : c 23 = 2 → c 27 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k244 : c 24 = 0 → c 29 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k245 : c 24 = 1 → c 29 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k246 : c 24 = 2 → c 29 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k247 : c 24 = 0 → c 31 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k248 : c 24 = 1 → c 31 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k249 : c 24 = 2 → c 31 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k250 : c 24 = 0 → c 46 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k251 : c 24 = 1 → c 46 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k252 : c 24 = 2 → c 46 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k253 : c 25 = 0 → c 42 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k254 : c 25 = 1 → c 42 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k255 : c 25 = 2 → c 42 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k256 : c 26 = 0 → c 43 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k257 : c 26 = 0 → c 44 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k258 : c 27 = 0 → c 34 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k259 : c 27 = 1 → c 34 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k260 : c 27 = 2 → c 34 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k261 : c 29 = 0 → c 47 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k262 : c 29 = 1 → c 47 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k263 : c 29 = 2 → c 47 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k264 : c 30 = 1 → c 33 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k265 : c 30 = 2 → c 43 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k266 : c 31 = 0 → c 32 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k267 : c 31 = 1 → c 32 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k268 : c 31 = 2 → c 32 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k269 : c 32 = 0 → c 41 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k270 : c 32 = 1 → c 41 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k271 : c 32 = 2 → c 41 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k272 : c 32 = 0 → c 46 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k273 : c 32 = 1 → c 46 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k274 : c 32 = 2 → c 46 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k275 : c 33 = 1 → c 43 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k276 : c 34 = 0 → c 41 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k277 : c 34 = 1 → c 41 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k278 : c 34 = 2 → c 41 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k279 : c 34 = 0 → c 46 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k280 : c 34 = 1 → c 46 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k281 : c 34 = 2 → c 46 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k282 : c 36 = 0 → c 41 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k283 : c 36 = 1 → c 41 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k284 : c 36 = 2 → c 41 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k285 : c 36 = 0 → c 42 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k286 : c 36 = 1 → c 42 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k287 : c 36 = 2 → c 42 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k288 : c 36 = 0 → c 45 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k289 : c 36 = 1 → c 45 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k290 : c 36 = 2 → c 45 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k291 : c 37 = 1 → c 44 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k292 : c 38 = 0 → c 41 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k293 : c 38 = 1 → c 41 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k294 : c 38 = 2 → c 41 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k295 : c 38 = 0 → c 42 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k296 : c 38 = 1 → c 42 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k297 : c 38 = 2 → c 42 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k298 : c 43 = 2 → c 44 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k299 : c 1 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k85 a0 p0
  have k300 : c 1 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k86 a0 p0
  have k301 : c 1 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k299 hu
    let p1 := fun hu => k300 hu
    k3 p0 p1 a0
  have k302 : c 12 = 2 → False := fun a0 =>
    let p0 := fun hu => k83 hu a0
    k301 p0
  have k303 : c 17 = 2 → False := fun a0 =>
    let p0 := fun hu => k84 hu a0
    k301 p0
  have k304 : c 43 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k256 p0 a0
  have k305 : c 44 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k257 p0 a0
  have k306 : c 30 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k264 a0 p0
  have k307 : c 43 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k275 p0 a0
  have k308 : c 43 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k304 hu
    let p1 := fun hu => k307 hu
    k67 p0 p1 a0
  have k309 : c 30 = 2 → False := fun a0 =>
    let p0 := fun hu => k265 a0 hu
    k308 p0
  have k310 : c 30 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k306 hu
    let p1 := fun hu => k309 hu
    k49 a0 p0 p1
  have k311 : c 19 = 0 → False := fun a0 =>
    let p0 := fun hu => k213 a0 hu
    k310 p0
  have k312 : c 44 = 2 → False := fun a0 =>
    let p0 := fun hu => k298 hu a0
    k308 p0
  have k313 : c 44 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k305 hu
    let p1 := fun hu => k312 hu
    k68 p0 a0 p1
  have k314 : c 17 = 1 → False := fun a0 =>
    let p0 := fun hu => k202 a0 hu
    k313 p0
  have k315 : c 37 = 1 → False := fun a0 =>
    let p0 := fun hu => k291 a0 hu
    k313 p0
  have k316 : c 17 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k314 hu
    let p1 := fun hu => k303 hu
    k30 a0 p0 p1
  have k317 : c 12 = 0 → False := fun a0 =>
    let p0 := fun hu => k175 a0 hu
    k316 p0
  have k318 : c 37 = 0 → False := fun a0 =>
    let p0 := fun hu => k201 hu a0
    k316 p0
  have k319 : c 12 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k317 hu
    let p1 := fun hu => k302 hu
    k22 p0 a0 p1
  have k320 : c 37 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k318 hu
    let p1 := fun hu => k315 hu
    k56 p0 p1 a0
  have k321 : c 5 = 1 → False := fun a0 =>
    let p0 := fun hu => k121 a0 hu
    k319 p0
  have k322 : c 5 = 2 → False := fun a0 =>
    let p0 := fun hu => k123 a0 hu
    k320 p0
  have k323 : c 5 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k321 hu
    let p1 := fun hu => k322 hu
    k12 a0 p0 p1
  have k324 : c 11 = 0 → False := fun a0 =>
    let p0 := fun hu => k120 hu a0
    k323 p0
  have k325 : c 13 = 0 → False := fun a0 =>
    let p0 := fun hu => k122 hu a0
    k323 p0
  have k326 : c 45 = 2 → c 46 = 2 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k223 hu a0
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k155 hu p2
    let p4 := fun hu => k159 hu a2
    let p5 := of_not_ne (fun hu => k19 hu p3 p4)
    let p6 := fun hu => k152 p5 hu
    let p7 := fun hu => k211 p2 hu
    let p8 := fun hu => k263 hu a2
    let p9 := of_not_ne (fun hu => k48 hu p7 p8)
    let p10 := fun hu => k244 hu p9
    let p11 := fun hu => k252 hu a1
    let p12 := of_not_ne (fun hu => k43 p10 hu p11)
    let p13 := fun hu => k183 hu p12
    let p14 := fun hu => k187 hu a2
    let p15 := of_not_ne (fun hu => k24 hu p13 p14)
    let p16 := fun hu => k90 hu p15
    let p17 := fun hu => k98 hu a1
    let p18 := of_not_ne (fun hu => k4 p16 hu p17)
    let p19 := fun hu => k94 p18 hu
    let p20 := fun hu => k88 p18 hu
    let p21 := fun hu => k107 hu a3
    let p22 := of_not_ne (fun hu => k6 hu p20 p21)
    let p23 := fun hu => k102 p22 hu
    let p24 := fun hu => k206 p2 hu
    let p25 := of_not_ne (fun hu => k42 p23 p24 hu)
    let p26 := fun hu => k243 p25 hu
    let p27 := of_not_ne (fun hu => k45 hu p19 p26)
    let p28 := fun hu => k258 p27 hu
    let p29 := fun hu => k281 hu a1
    let p30 := of_not_ne (fun hu => k52 p28 hu p29)
    let p31 := fun hu => k277 p30 hu
    let p32 := fun hu => k145 hu p30
    let p33 := fun hu => k80 hu p27
    let p34 := fun hu => k78 hu p2
    let p35 := of_not_ne (fun hu => k2 p33 p34 hu)
    let p36 := fun hu => k77 p35 hu
    let p37 := of_not_ne (fun hu => k17 hu p32 p36)
    let p38 := fun hu => k147 p37 hu
    let p39 := fun hu => k325 hu
    let p40 := fun hu => k150 p37 hu
    let p41 := fun hu => k218 p2 hu
    let p42 := of_not_ne (fun hu => k60 p40 p41 hu)
    let p43 := fun hu => k181 hu p42
    let p44 := of_not_ne (fun hu => k23 p39 hu p43)
    let p45 := fun hu => k178 p44 hu
    let p46 := of_not_ne (fun hu => k57 p38 p45 hu)
    let p47 := fun hu => k294 p46 hu
    let p48 := of_not_ne (fun hu => k62 hu p31 p47)
    let p49 := fun hu => k282 hu p48
    let p50 := fun hu => k290 hu a0
    let p51 := of_not_ne (fun hu => k55 p49 hu p50)
    let p52 := fun hu => k286 p51 hu
    let p53 := fun hu => k297 p46 hu
    let p54 := of_not_ne (fun hu => k64 hu p52 p53)
    let p55 := fun hu => k235 hu p54
    let p56 := fun hu => k240 hu a0
    let p57 := of_not_ne (fun hu => k37 p55 hu p56)
    let p58 := fun hu => k128 hu p57
    let p59 := fun hu => k253 hu p54
    let p60 := fun hu => k176 p44 hu
    let p61 := of_not_ne (fun hu => k44 p59 p60 hu)
    let p62 := fun hu => k135 hu p61
    let p63 := of_not_ne (fun hu => k13 hu p58 p62)
    let p64 := fun hu => k130 p63 hu
    let p65 := fun hu => k324 hu
    let p66 := fun hu => k172 hu p61
    let p67 := of_not_ne (fun hu => k21 p65 hu p66)
    let p68 := fun hu => k169 p67 hu
    let p69 := of_not_ne (fun hu => k38 p64 p68 hu)
    let p70 := fun hu => k193 hu p69
    let p71 := of_not_ne (fun hu => k26 p6 hu p70)
    let p72 := fun hu => k189 p71 hu
    let p73 := fun hu => k205 hu a2
    let p74 := of_not_ne (fun hu => k31 hu p72 p73)
    let p75 := fun hu => k111 hu p74
    let p76 := fun hu => k119 hu p69
    let p77 := of_not_ne (fun hu => k9 p75 hu p76)
    let p78 := fun hu => k109 p77 hu
    let p79 := fun hu => k200 hu a3
    let p80 := of_not_ne (fun hu => k28 hu p78 p79)
    let p81 := fun hu => k195 p80 hu
    let p82 := fun hu => k209 p2 hu
    let p83 := fun hu => k124 p63 hu
    let p84 := fun hu => k115 p77 hu
    let p85 := of_not_ne (fun hu => k34 p83 p84 hu)
    let p86 := fun hu => k228 p85 hu
    k47 p81 p82 p86
  have k327 : c 22 = 2 → c 4 ≠ 1 → c 15 ≠ 0 → c 18 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k119 hu a0
    let p1 := of_not_ne (fun hu => k9 hu a1 p0)
    let p2 := fun hu => k111 p1 hu
    let p3 := fun hu => k193 hu a0
    let p4 := of_not_ne (fun hu => k26 a2 hu p3)
    let p5 := fun hu => k189 p4 hu
    k31 p2 p5 a3
  have k328 : c 28 = 0 → c 25 = 2 → c 15 ≠ 0 → c 18 ≠ 2 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k226 hu a0
    let p1 := fun hu => k324 hu
    let p2 := fun hu => k172 hu a1
    let p3 := of_not_ne (fun hu => k21 p1 hu p2)
    let p4 := fun hu => k169 p3 hu
    let p5 := fun hu => k195 hu a0
    let p6 := of_not_ne (fun hu => k28 p5 hu a4)
    let p7 := fun hu => k109 hu p6
    let p8 := fun hu => k327 hu p7 a2 a3
    let p9 := of_not_ne (fun hu => k38 hu p4 p8)
    let p10 := fun hu => k130 hu p9
    let p11 := fun hu => k135 hu a1
    let p12 := of_not_ne (fun hu => k13 p10 hu p11)
    let p13 := fun hu => k125 p12 hu
    let p14 := fun hu => k117 hu p9
    let p15 := of_not_ne (fun hu => k9 p14 p7 hu)
    let p16 := fun hu => k116 p15 hu
    k34 p0 p13 p16
  have k329 : c 6 = 1 → c 20 ≠ 2 → c 21 ≠ 0 → c 35 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k125 a0 hu
    let p1 := of_not_ne (fun hu => k34 hu p0 a1)
    let p2 := fun hu => k229 p1 hu
    let p3 := fun hu => k128 a0 hu
    let p4 := of_not_ne (fun hu => k37 a2 p3 hu)
    let p5 := fun hu => k234 p4 hu
    k54 p2 a3 p5
  have k330 : c 25 = 2 → c 21 ≠ 0 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a3
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k155 hu p2
    let p4 := fun hu => k159 hu a2
    let p5 := of_not_ne (fun hu => k19 hu p3 p4)
    let p6 := fun hu => k152 p5 hu
    let p7 := fun hu => k205 hu a2
    let p8 := fun hu => k200 hu a3
    let p9 := fun hu => k328 hu a0 p6 p7 p8
    let p10 := fun hu => k209 p2 hu
    let p11 := of_not_ne (fun hu => k47 p9 p10 hu)
    let p12 := fun hu => k228 hu p11
    let p13 := fun hu => k216 p2 hu
    let p14 := fun hu => k329 hu p12 a1 p13
    let p15 := fun hu => k135 hu a0
    let p16 := of_not_ne (fun hu => k13 hu p14 p15)
    let p17 := fun hu => k130 p16 hu
    let p18 := fun hu => k324 hu
    let p19 := fun hu => k172 hu a0
    let p20 := of_not_ne (fun hu => k21 p18 hu p19)
    let p21 := fun hu => k169 p20 hu
    let p22 := of_not_ne (fun hu => k38 p17 p21 hu)
    let p23 := fun hu => k124 p16 hu
    let p24 := of_not_ne (fun hu => k34 p23 hu p12)
    let p25 := fun hu => k115 hu p24
    k327 p22 p25 p6 p7
  have k331 : c 46 = 2 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a2
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k209 p2 hu
    let p4 := fun hu => k325 hu
    let p5 := fun hu => k211 p2 hu
    let p6 := fun hu => k263 hu a1
    let p7 := of_not_ne (fun hu => k48 hu p5 p6)
    let p8 := fun hu => k244 hu p7
    let p9 := fun hu => k252 hu a0
    let p10 := of_not_ne (fun hu => k43 p8 hu p9)
    let p11 := fun hu => k183 hu p10
    let p12 := fun hu => k187 hu a1
    let p13 := of_not_ne (fun hu => k24 hu p11 p12)
    let p14 := fun hu => k90 hu p13
    let p15 := fun hu => k98 hu a0
    let p16 := of_not_ne (fun hu => k4 p14 hu p15)
    let p17 := fun hu => k94 p16 hu
    let p18 := fun hu => k88 p16 hu
    let p19 := fun hu => k107 hu a2
    let p20 := of_not_ne (fun hu => k6 hu p18 p19)
    let p21 := fun hu => k102 p20 hu
    let p22 := fun hu => k206 p2 hu
    let p23 := of_not_ne (fun hu => k42 p21 p22 hu)
    let p24 := fun hu => k243 p23 hu
    let p25 := of_not_ne (fun hu => k45 hu p17 p24)
    let p26 := fun hu => k258 p25 hu
    let p27 := fun hu => k281 hu a0
    let p28 := of_not_ne (fun hu => k52 p26 hu p27)
    let p29 := fun hu => k145 hu p28
    let p30 := fun hu => k80 hu p25
    let p31 := fun hu => k78 hu p2
    let p32 := of_not_ne (fun hu => k2 p30 p31 hu)
    let p33 := fun hu => k77 p32 hu
    let p34 := of_not_ne (fun hu => k17 hu p29 p33)
    let p35 := fun hu => k150 p34 hu
    let p36 := fun hu => k218 p2 hu
    let p37 := of_not_ne (fun hu => k60 p35 p36 hu)
    let p38 := fun hu => k181 hu p37
    let p39 := of_not_ne (fun hu => k23 p4 hu p38)
    let p40 := fun hu => k176 p39 hu
    let p41 := fun hu => k222 p2 hu
    let p42 := fun hu => k326 hu a0 a1 a2
    let p43 := of_not_ne (fun hu => k69 hu p41 p42)
    let p44 := fun hu => k238 hu p43
    let p45 := fun hu => k330 hu p44 a1 a2
    let p46 := of_not_ne (fun hu => k44 hu p40 p45)
    let p47 := fun hu => k133 hu p46
    let p48 := fun hu => k253 p46 hu
    let p49 := fun hu => k147 p34 hu
    let p50 := fun hu => k178 p39 hu
    let p51 := of_not_ne (fun hu => k57 p49 p50 hu)
    let p52 := fun hu => k297 p51 hu
    let p53 := of_not_ne (fun hu => k64 p48 hu p52)
    let p54 := fun hu => k236 hu p53
    let p55 := of_not_ne (fun hu => k37 p44 p54 hu)
    let p56 := fun hu => k129 hu p55
    let p57 := of_not_ne (fun hu => k13 p47 hu p56)
    let p58 := fun hu => k216 p2 hu
    let p59 := of_not_ne (fun hu => k329 p57 hu p44 p58)
    let p60 := fun hu => k228 p59 hu
    let p61 := of_not_ne (fun hu => k47 hu p3 p60)
    let p62 := fun hu => k195 hu p61
    let p63 := fun hu => k200 hu a2
    let p64 := of_not_ne (fun hu => k28 p62 hu p63)
    let p65 := fun hu => k109 hu p64
    let p66 := fun hu => k116 hu p59
    let p67 := of_not_ne (fun hu => k9 hu p65 p66)
    let p68 := fun hu => k131 p57 hu
    let p69 := fun hu => k155 hu p2
    let p70 := fun hu => k159 hu a1
    let p71 := of_not_ne (fun hu => k19 hu p69 p70)
    let p72 := fun hu => k152 p71 hu
    let p73 := fun hu => k205 hu a1
    let p74 := fun hu => k327 hu p65 p72 p73
    let p75 := of_not_ne (fun hu => k38 hu p68 p74)
    k117 p67 p75
  have k332 : c 34 = 1 → c 27 ≠ 0 → c 46 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a3
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k206 p2 hu
    let p4 := fun hu => k259 hu a0
    let p5 := of_not_ne (fun hu => k45 a1 p4 hu)
    let p6 := fun hu => k243 hu p5
    let p7 := of_not_ne (fun hu => k42 hu p3 p6)
    let p8 := fun hu => k102 hu p7
    let p9 := fun hu => k280 a0 hu
    let p10 := of_not_ne (fun hu => k70 hu p9 a2)
    let p11 := fun hu => k96 hu p10
    let p12 := fun hu => k95 hu p5
    let p13 := of_not_ne (fun hu => k4 p11 hu p12)
    let p14 := fun hu => k88 p13 hu
    let p15 := fun hu => k107 hu a3
    k6 p8 p14 p15
  have k333 : c 38 = 1 → c 8 ≠ 0 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a3
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k78 hu p2
    let p4 := fun hu => k148 hu a0
    let p5 := of_not_ne (fun hu => k17 a1 p4 hu)
    let p6 := fun hu => k77 hu p5
    let p7 := of_not_ne (fun hu => k2 hu p3 p6)
    let p8 := fun hu => k80 p7 hu
    let p9 := fun hu => k331 hu a2 a3
    let p10 := fun hu => k332 hu p8 p9 a3
    let p11 := fun hu => k146 p5 hu
    let p12 := of_not_ne (fun hu => k52 hu p10 p11)
    let p13 := fun hu => k279 p12 hu
    let p14 := of_not_ne (fun hu => k70 p13 hu p9)
    let p15 := fun hu => k273 hu p14
    let p16 := fun hu => k276 p12 hu
    let p17 := fun hu => k293 a0 hu
    let p18 := of_not_ne (fun hu => k62 p16 p17 hu)
    let p19 := fun hu => k271 hu p18
    let p20 := of_not_ne (fun hu => k51 hu p15 p19)
    let p21 := fun hu => k266 hu p20
    let p22 := fun hu => k214 p2 hu
    let p23 := fun hu => k211 p2 hu
    let p24 := fun hu => k263 hu a2
    let p25 := of_not_ne (fun hu => k48 hu p23 p24)
    let p26 := fun hu => k244 hu p25
    let p27 := fun hu => k251 hu p14
    let p28 := of_not_ne (fun hu => k43 p26 p27 hu)
    let p29 := fun hu => k249 p28 hu
    k50 p21 p22 p29
  have k334 : c 46 = 1 → c 32 ≠ 2 → c 24 ≠ 0 → c 31 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k273 hu a0
    let p1 := of_not_ne (fun hu => k51 hu p0 a1)
    let p2 := fun hu => k266 hu p1
    let p3 := fun hu => k251 hu a0
    let p4 := of_not_ne (fun hu => k43 a2 p3 hu)
    let p5 := fun hu => k249 p4 hu
    k50 p2 a3 p5
  have k335 : c 34 = 1 → c 8 ≠ 0 → c 46 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k332 a0 hu a2 a3)
    let p1 := fun hu => k80 hu p0
    let p2 := fun hu => k311 hu
    let p3 := fun hu => k225 hu a3
    let p4 := of_not_ne (fun hu => k33 p2 hu p3)
    let p5 := fun hu => k78 hu p4
    let p6 := fun hu => k145 hu a0
    let p7 := of_not_ne (fun hu => k17 a1 p6 hu)
    let p8 := fun hu => k77 hu p7
    k2 p1 p5 p8
  have k336 : c 41 = 1 → c 36 ≠ 2 → c 46 ≠ 2 → c 24 ≠ 0 → c 19 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k270 hu a0
    let p1 := fun hu => k283 hu a0
    let p2 := of_not_ne (fun hu => k55 hu p1 a1)
    let p3 := fun hu => k141 hu p2
    let p4 := fun hu => k136 hu a4
    let p5 := of_not_ne (fun hu => k16 p3 p4 hu)
    let p6 := fun hu => k140 p5 hu
    let p7 := of_not_ne (fun hu => k51 hu p0 p6)
    let p8 := fun hu => k214 a4 hu
    let p9 := fun hu => k334 hu p6 a3 p8
    let p10 := of_not_ne (fun hu => k70 hu p9 a2)
    k272 p7 p10
  have k337 : c 25 = 1 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a2
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k218 p2 hu
    let p4 := fun hu => k325 hu
    let p5 := fun hu => k176 hu a0
    let p6 := of_not_ne (fun hu => k23 p4 p5 hu)
    let p7 := fun hu => k181 p6 hu
    let p8 := of_not_ne (fun hu => k60 hu p3 p7)
    let p9 := fun hu => k150 hu p8
    let p10 := fun hu => k331 hu a1 a2
    let p11 := fun hu => k335 hu p9 p10 a2
    let p12 := fun hu => k333 hu p9 a1 a2
    let p13 := fun hu => k179 p6 hu
    let p14 := of_not_ne (fun hu => k57 hu p12 p13)
    let p15 := fun hu => k292 p14 hu
    let p16 := fun hu => k295 p14 hu
    let p17 := fun hu => k254 a0 hu
    let p18 := of_not_ne (fun hu => k64 p16 p17 hu)
    let p19 := fun hu => k287 hu p18
    let p20 := fun hu => k211 p2 hu
    let p21 := fun hu => k263 hu a1
    let p22 := of_not_ne (fun hu => k48 hu p20 p21)
    let p23 := fun hu => k244 hu p22
    let p24 := fun hu => k336 hu p19 p10 p23 p2
    let p25 := of_not_ne (fun hu => k62 p15 p24 hu)
    let p26 := fun hu => k278 hu p25
    let p27 := of_not_ne (fun hu => k52 hu p11 p26)
    let p28 := fun hu => k271 hu p25
    let p29 := fun hu => k214 p2 hu
    let p30 := fun hu => k334 hu p28 p23 p29
    let p31 := of_not_ne (fun hu => k70 hu p30 p10)
    k279 p27 p31
  have k338 : c 41 = 2 → c 34 ≠ 0 → c 46 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k325 hu
    let p1 := fun hu => k278 hu a0
    let p2 := of_not_ne (fun hu => k52 a1 hu p1)
    let p3 := of_not_ne (fun hu => k335 p2 hu a2 a3)
    let p4 := fun hu => k147 p3 hu
    let p5 := fun hu => k294 hu a0
    let p6 := of_not_ne (fun hu => k57 p4 hu p5)
    let p7 := fun hu => k178 hu p6
    let p8 := fun hu => k150 p3 hu
    let p9 := fun hu => k311 hu
    let p10 := fun hu => k225 hu a3
    let p11 := of_not_ne (fun hu => k33 p9 hu p10)
    let p12 := fun hu => k218 p11 hu
    let p13 := of_not_ne (fun hu => k60 p8 p12 hu)
    let p14 := fun hu => k181 hu p13
    k23 p0 p7 p14
  have k339 : c 21 ≠ 0 → c 21 ≠ 1 → c 6 ≠ 0 → c 22 ≠ 2 → c 4 ≠ 1 → c 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k37 a0 a1 hu)
    let p1 := fun hu => k129 hu p0
    let p2 := of_not_ne (fun hu => k13 a2 hu p1)
    let p3 := fun hu => k131 p2 hu
    let p4 := of_not_ne (fun hu => k38 hu p3 a3)
    let p5 := fun hu => k117 hu p4
    let p6 := of_not_ne (fun hu => k329 p2 hu a0 a5)
    let p7 := fun hu => k116 hu p6
    k9 p5 a4 p7
  have k340 : c 42 = 1 → c 41 ≠ 2 → c 6 ≠ 0 → c 22 ≠ 2 → c 4 ≠ 1 → c 46 ≠ 2 → c 24 ≠ 0 → c 19 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k286 hu a0
    let p1 := fun hu => k236 hu a0
    let p2 := fun hu => k216 a7 hu
    let p3 := of_not_ne (fun hu => k339 hu p1 a2 a3 a4 p2)
    let p4 := fun hu => k238 p3 hu
    let p5 := fun hu => k222 a7 hu
    let p6 := of_not_ne (fun hu => k69 p4 p5 hu)
    let p7 := fun hu => k290 hu p6
    let p8 := of_not_ne (fun hu => k55 hu p0 p7)
    let p9 := fun hu => k336 hu p7 a5 a6 a7
    let p10 := of_not_ne (fun hu => k62 hu p9 a1)
    k282 p8 p10
  have k341 : c 38 = 1 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k333 a0 hu a1 a2)
    let p1 := fun hu => k150 p0 hu
    let p2 := fun hu => k311 hu
    let p3 := fun hu => k225 hu a2
    let p4 := of_not_ne (fun hu => k33 p2 hu p3)
    let p5 := fun hu => k218 p4 hu
    let p6 := fun hu => k325 hu
    let p7 := fun hu => k178 hu a0
    let p8 := of_not_ne (fun hu => k23 p6 p7 hu)
    let p9 := fun hu => k181 p8 hu
    k60 p1 p5 p9
  have k342 : c 38 = 2 → c 42 ≠ 0 → c 6 ≠ 0 → c 22 ≠ 2 → c 4 ≠ 1 → c 46 ≠ 2 → c 24 ≠ 0 → c 19 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k294 a0 hu
    let p1 := fun hu => k340 hu p0 a2 a3 a4 a5 a6 a7
    let p2 := fun hu => k297 a0 hu
    k64 a1 p1 p2
  have k343 : c 41 = 2 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k331 hu a1 a2
    let p1 := of_not_ne (fun hu => k338 a0 hu p0 a2)
    let p2 := fun hu => k279 p1 hu
    let p3 := of_not_ne (fun hu => k70 p2 hu p0)
    let p4 := fun hu => k271 hu a0
    let p5 := fun hu => k311 hu
    let p6 := fun hu => k225 hu a2
    let p7 := of_not_ne (fun hu => k33 p5 hu p6)
    let p8 := fun hu => k211 p7 hu
    let p9 := fun hu => k263 hu a1
    let p10 := of_not_ne (fun hu => k48 hu p8 p9)
    let p11 := fun hu => k244 hu p10
    let p12 := fun hu => k214 p7 hu
    k334 p3 p4 p11 p12
  have k344 : c 28 = 0 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k341 hu a1 a2
    let p1 := fun hu => k337 hu a1 a2
    let p2 := fun hu => k208 hu a0
    let p3 := fun hu => k225 hu a2
    let p4 := of_not_ne (fun hu => k33 p2 hu p3)
    let p5 := fun hu => k155 hu p4
    let p6 := fun hu => k159 hu a1
    let p7 := of_not_ne (fun hu => k19 hu p5 p6)
    let p8 := fun hu => k152 p7 hu
    let p9 := fun hu => k205 hu a1
    let p10 := fun hu => k200 hu a2
    let p11 := fun hu => k328 a0 hu p8 p9 p10
    let p12 := of_not_ne (fun hu => k44 hu p1 p11)
    let p13 := fun hu => k253 p12 hu
    let p14 := fun hu => k133 hu p12
    let p15 := fun hu => k195 hu a0
    let p16 := of_not_ne (fun hu => k28 p15 hu p10)
    let p17 := fun hu => k109 hu p16
    let p18 := fun hu => k327 hu p17 p8 p9
    let p19 := fun hu => k331 hu a1 a2
    let p20 := fun hu => k211 p4 hu
    let p21 := fun hu => k263 hu a1
    let p22 := of_not_ne (fun hu => k48 hu p20 p21)
    let p23 := fun hu => k244 hu p22
    let p24 := fun hu => k342 hu p13 p14 p18 p17 p19 p23 p4
    let p25 := of_not_ne (fun hu => k57 hu p0 p24)
    let p26 := fun hu => k292 p25 hu
    let p27 := fun hu => k343 hu a1 a2
    let p28 := fun hu => k340 hu p27 p14 p18 p17 p19 p23 p4
    let p29 := of_not_ne (fun hu => k64 p13 p28 hu)
    let p30 := fun hu => k287 hu p29
    let p31 := fun hu => k336 hu p30 p19 p23 p4
    k62 p26 p31 p27
  have k345 : c 36 = 2 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a2
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k222 p2 hu
    let p4 := fun hu => k290 a0 hu
    let p5 := of_not_ne (fun hu => k69 hu p3 p4)
    let p6 := fun hu => k238 hu p5
    let p7 := fun hu => k337 hu a1 a2
    let p8 := fun hu => k330 hu p6 a1 a2
    let p9 := of_not_ne (fun hu => k44 hu p7 p8)
    let p10 := fun hu => k253 p9 hu
    let p11 := fun hu => k287 a0 hu
    let p12 := of_not_ne (fun hu => k64 p10 hu p11)
    let p13 := fun hu => k236 hu p12
    let p14 := fun hu => k133 hu p9
    let p15 := fun hu => k344 hu a1 a2
    let p16 := fun hu => k209 p2 hu
    let p17 := of_not_ne (fun hu => k47 p15 p16 hu)
    let p18 := fun hu => k228 hu p17
    let p19 := fun hu => k216 p2 hu
    let p20 := fun hu => k329 hu p18 p6 p19
    let p21 := of_not_ne (fun hu => k13 p14 p20 hu)
    let p22 := fun hu => k129 p21 hu
    k37 p6 p13 p22
  have k346 : c 47 = 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k345 hu a0 a1
    let p1 := fun hu => k331 hu a0 a1
    let p2 := fun hu => k311 hu
    let p3 := fun hu => k225 hu a1
    let p4 := of_not_ne (fun hu => k33 p2 hu p3)
    let p5 := fun hu => k211 p4 hu
    let p6 := fun hu => k263 hu a0
    let p7 := of_not_ne (fun hu => k48 hu p5 p6)
    let p8 := fun hu => k244 hu p7
    let p9 := fun hu => k336 hu p0 p1 p8 p4
    let p10 := fun hu => k343 hu a0 a1
    let p11 := of_not_ne (fun hu => k62 hu p9 p10)
    let p12 := fun hu => k282 hu p11
    let p13 := of_not_ne (fun hu => k55 p12 hu p0)
    let p14 := fun hu => k286 p13 hu
    let p15 := fun hu => k292 hu p11
    let p16 := fun hu => k341 hu a0 a1
    let p17 := of_not_ne (fun hu => k57 p15 p16 hu)
    let p18 := fun hu => k297 p17 hu
    let p19 := of_not_ne (fun hu => k64 hu p14 p18)
    let p20 := fun hu => k253 hu p19
    let p21 := fun hu => k337 hu a0 a1
    let p22 := fun hu => k235 hu p19
    let p23 := fun hu => k330 hu p22 a0 a1
    k44 p20 p21 p23
  have k347 : c 34 = 0 → c 41 ≠ 1 → c 24 ≠ 0 → c 46 ≠ 2 → c 31 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k279 a0 hu
    let p1 := of_not_ne (fun hu => k70 p0 hu a3)
    let p2 := fun hu => k276 a0 hu
    let p3 := of_not_ne (fun hu => k62 p2 a1 hu)
    let p4 := fun hu => k271 hu p3
    k334 p1 p4 a2 a4
  have k348 : c 13 = 2 → c 8 ≠ 2 → c 38 ≠ 0 → c 39 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k181 a0 hu
    let p1 := of_not_ne (fun hu => k60 hu a3 p0)
    let p2 := fun hu => k150 hu p1
    let p3 := fun hu => k179 a0 hu
    let p4 := of_not_ne (fun hu => k57 a2 hu p3)
    let p5 := fun hu => k148 hu p4
    k17 p2 p5 a1
  have k349 : c 20 = 2 → c 24 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a2
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k211 p2 hu
    let p4 := fun hu => k246 a1 hu
    let p5 := of_not_ne (fun hu => k48 hu p3 p4)
    let p6 := fun hu => k261 p5 hu
    let p7 := fun hu => k346 hu a2
    let p8 := of_not_ne (fun hu => k72 p6 hu p7)
    let p9 := fun hu => k186 hu p8
    let p10 := fun hu => k184 hu a1
    let p11 := of_not_ne (fun hu => k24 hu p9 p10)
    let p12 := fun hu => k160 hu p11
    let p13 := fun hu => k209 p2 hu
    let p14 := fun hu => k228 a0 hu
    let p15 := of_not_ne (fun hu => k47 hu p13 p14)
    let p16 := fun hu => k195 hu p15
    let p17 := fun hu => k200 hu a2
    let p18 := of_not_ne (fun hu => k28 p16 hu p17)
    let p19 := fun hu => k164 hu p18
    let p20 := of_not_ne (fun hu => k20 p12 p19 hu)
    let p21 := fun hu => k109 hu p18
    let p22 := fun hu => k116 hu a0
    let p23 := of_not_ne (fun hu => k9 hu p21 p22)
    let p24 := fun hu => k111 p23 hu
    let p25 := fun hu => k204 hu p8
    let p26 := of_not_ne (fun hu => k31 p24 p25 hu)
    k168 p20 p26
  have k350 : c 46 = 1 → c 42 = 0 → c 34 ≠ 0 → c 24 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a4
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k211 p2 hu
    let p4 := fun hu => k251 hu a0
    let p5 := of_not_ne (fun hu => k43 a3 p4 hu)
    let p6 := fun hu => k246 p5 hu
    let p7 := of_not_ne (fun hu => k48 hu p3 p6)
    let p8 := fun hu => k261 p7 hu
    let p9 := fun hu => k346 hu a4
    let p10 := of_not_ne (fun hu => k72 p8 hu p9)
    let p11 := fun hu => k186 hu p10
    let p12 := fun hu => k184 hu p5
    let p13 := of_not_ne (fun hu => k24 hu p11 p12)
    let p14 := fun hu => k160 hu p13
    let p15 := fun hu => k349 hu p5 a4
    let p16 := fun hu => k235 hu a1
    let p17 := fun hu => k216 p2 hu
    let p18 := fun hu => k329 hu p15 p16 p17
    let p19 := fun hu => k253 hu a1
    let p20 := fun hu => k325 hu
    let p21 := fun hu => k280 hu a0
    let p22 := of_not_ne (fun hu => k52 a2 p21 hu)
    let p23 := fun hu => k146 hu p22
    let p24 := fun hu => k295 hu a1
    let p25 := fun hu => k218 p2 hu
    let p26 := fun hu => k348 hu p23 p24 p25
    let p27 := of_not_ne (fun hu => k23 p20 hu p26)
    let p28 := fun hu => k176 p27 hu
    let p29 := of_not_ne (fun hu => k44 p19 p28 hu)
    let p30 := fun hu => k135 hu p29
    let p31 := of_not_ne (fun hu => k13 hu p18 p30)
    let p32 := fun hu => k124 p31 hu
    let p33 := of_not_ne (fun hu => k34 p32 hu p15)
    let p34 := fun hu => k115 hu p33
    let p35 := fun hu => k130 p31 hu
    let p36 := fun hu => k324 hu
    let p37 := fun hu => k172 hu p29
    let p38 := of_not_ne (fun hu => k21 p36 hu p37)
    let p39 := fun hu => k169 p38 hu
    let p40 := of_not_ne (fun hu => k38 p35 p39 hu)
    let p41 := fun hu => k119 hu p40
    let p42 := of_not_ne (fun hu => k9 hu p34 p41)
    let p43 := fun hu => k108 p42 hu
    let p44 := fun hu => k200 hu a4
    let p45 := of_not_ne (fun hu => k28 p43 hu p44)
    let p46 := fun hu => k164 hu p45
    let p47 := fun hu => k111 p42 hu
    let p48 := fun hu => k204 hu p10
    let p49 := of_not_ne (fun hu => k31 p47 p48 hu)
    let p50 := fun hu => k168 hu p49
    k20 p14 p46 p50
  have k351 : c 14 = 1 → c 24 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k186 a0 hu
    let p1 := fun hu => k346 hu a2
    let p2 := of_not_ne (fun hu => k72 hu p0 p1)
    let p3 := fun hu => k261 hu p2
    let p4 := fun hu => k311 hu
    let p5 := fun hu => k225 hu a2
    let p6 := of_not_ne (fun hu => k33 p4 hu p5)
    let p7 := fun hu => k211 p6 hu
    let p8 := fun hu => k183 a0 hu
    let p9 := of_not_ne (fun hu => k43 a1 p8 hu)
    let p10 := fun hu => k246 p9 hu
    k48 p3 p7 p10
  have k352 : c 18 = 2 → c 10 ≠ 0 → c 4 ≠ 1 → c 16 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k113 hu a0
    let p1 := of_not_ne (fun hu => k9 hu a2 p0)
    let p2 := fun hu => k108 p1 hu
    let p3 := fun hu => k168 hu a0
    let p4 := of_not_ne (fun hu => k20 a1 hu p3)
    let p5 := fun hu => k164 p4 hu
    k28 p2 p5 a3
  have k353 : c 25 = 2 → c 22 ≠ 2 → c 6 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k135 hu a0
    let p1 := of_not_ne (fun hu => k13 hu a2 p0)
    let p2 := fun hu => k130 p1 hu
    let p3 := fun hu => k324 hu
    let p4 := fun hu => k172 hu a0
    let p5 := of_not_ne (fun hu => k21 p3 hu p4)
    let p6 := fun hu => k169 p5 hu
    k38 p2 p6 a1
  have k354 : c 8 = 2 → c 34 ≠ 0 → c 46 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k18 hu a0
    let p1 := fun hu => k335 hu p0 a2 a3
    let p2 := fun hu => k146 a0 hu
    k52 a1 p1 p2
  have k355 : c 14 = 2 → c 10 ≠ 1 → c 2 ≠ 0 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k162 hu a0
    let p1 := of_not_ne (fun hu => k20 hu a1 p0)
    let p2 := fun hu => k99 hu p1
    let p3 := fun hu => k92 hu a0
    let p4 := of_not_ne (fun hu => k4 a2 hu p3)
    let p5 := fun hu => k88 p4 hu
    k6 p2 p5 a3
  have k356 : c 4 ≠ 1 → c 4 ≠ 2 → c 2 ≠ 0 → c 14 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k9 hu a0 a1)
    let p1 := fun hu => k111 p0 hu
    let p2 := fun hu => k108 p0 hu
    let p3 := fun hu => k200 hu a4
    let p4 := of_not_ne (fun hu => k28 p2 hu p3)
    let p5 := fun hu => k164 hu p4
    let p6 := fun hu => k107 hu a4
    let p7 := fun hu => k355 hu p5 a2 p6
    let p8 := of_not_ne (fun hu => k24 hu a3 p7)
    let p9 := fun hu => k160 hu p8
    let p10 := fun hu => k352 hu p9 a0 p3
    let p11 := of_not_ne (fun hu => k31 p1 hu p10)
    let p12 := fun hu => k185 p8 hu
    let p13 := fun hu => k346 hu a4
    let p14 := of_not_ne (fun hu => k72 p12 hu p13)
    k204 p11 p14
  have k357 : c 20 ≠ 2 → c 25 = 2 → c 2 ≠ 0 → c 21 ≠ 0 → c 14 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a5
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k216 p2 hu
    let p4 := fun hu => k329 hu a0 a3 p3
    let p5 := of_not_ne (fun hu => k353 a1 hu p4)
    let p6 := fun hu => k119 hu p5
    let p7 := of_not_ne (fun hu => k356 hu p6 a2 a4 a5)
    let p8 := fun hu => k135 hu a1
    let p9 := of_not_ne (fun hu => k13 hu p4 p8)
    let p10 := fun hu => k124 p9 hu
    let p11 := of_not_ne (fun hu => k34 p10 hu a0)
    k115 p7 p11
  have k358 : c 42 = 0 → c 34 ≠ 0 → c 24 ≠ 0 → c 46 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a4
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k209 p2 hu
    let p4 := fun hu => k253 hu a0
    let p5 := fun hu => k325 hu
    let p6 := fun hu => k354 hu a1 a3 a4
    let p7 := fun hu => k295 hu a0
    let p8 := fun hu => k218 p2 hu
    let p9 := fun hu => k348 hu p6 p7 p8
    let p10 := of_not_ne (fun hu => k23 p5 hu p9)
    let p11 := fun hu => k176 p10 hu
    let p12 := of_not_ne (fun hu => k44 p4 p11 hu)
    let p13 := fun hu => k350 hu a0 a1 a2 a4
    let p14 := of_not_ne (fun hu => k70 hu p13 a3)
    let p15 := fun hu => k96 hu p14
    let p16 := fun hu => k235 hu a0
    let p17 := fun hu => k351 hu a2 a4
    let p18 := of_not_ne (fun hu => k357 hu p12 p15 p16 p17 a4)
    let p19 := fun hu => k228 p18 hu
    let p20 := of_not_ne (fun hu => k47 hu p3 p19)
    let p21 := fun hu => k195 hu p20
    let p22 := fun hu => k116 hu p18
    let p23 := of_not_ne (fun hu => k356 hu p22 p15 p17 a4)
    let p24 := fun hu => k109 p23 hu
    let p25 := fun hu => k200 hu a4
    k28 p21 p24 p25
  have k359 : c 4 = 1 → c 20 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k109 a0 hu
    let p1 := fun hu => k200 hu a2
    let p2 := of_not_ne (fun hu => k28 hu p0 p1)
    let p3 := fun hu => k195 p2 hu
    let p4 := fun hu => k311 hu
    let p5 := fun hu => k225 hu a2
    let p6 := of_not_ne (fun hu => k33 p4 hu p5)
    let p7 := fun hu => k209 p6 hu
    let p8 := fun hu => k115 a0 hu
    let p9 := of_not_ne (fun hu => k34 a1 p8 hu)
    let p10 := fun hu => k228 p9 hu
    k47 p3 p7 p10
  have k360 : c 2 ≠ 0 → c 41 ≠ 1 → c 24 ≠ 0 → c 46 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a4
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k222 p2 hu
    let p4 := fun hu => k214 p2 hu
    let p5 := fun hu => k347 hu a1 a2 a3 p4
    let p6 := fun hu => k338 hu p5 a3 a4
    let p7 := of_not_ne (fun hu => k62 hu a1 p6)
    let p8 := fun hu => k282 hu p7
    let p9 := fun hu => k358 hu p5 a2 a3 a4
    let p10 := fun hu => k292 hu p7
    let p11 := fun hu => k325 hu
    let p12 := fun hu => k354 hu p5 a3 a4
    let p13 := fun hu => k218 p2 hu
    let p14 := fun hu => k348 hu p12 p10 p13
    let p15 := of_not_ne (fun hu => k23 p11 hu p14)
    let p16 := fun hu => k178 p15 hu
    let p17 := of_not_ne (fun hu => k57 p10 p16 hu)
    let p18 := fun hu => k297 p17 hu
    let p19 := of_not_ne (fun hu => k64 p9 hu p18)
    let p20 := fun hu => k286 hu p19
    let p21 := of_not_ne (fun hu => k55 p8 p20 hu)
    let p22 := fun hu => k290 p21 hu
    let p23 := of_not_ne (fun hu => k69 hu p3 p22)
    let p24 := fun hu => k238 hu p23
    let p25 := fun hu => k236 hu p19
    let p26 := fun hu => k216 p2 hu
    let p27 := of_not_ne (fun hu => k37 p24 p25 hu)
    let p28 := fun hu => k234 p27 hu
    let p29 := of_not_ne (fun hu => k54 hu p26 p28)
    let p30 := fun hu => k229 hu p29
    let p31 := fun hu => k359 hu p30 a4
    let p32 := fun hu => k351 hu a2 a4
    let p33 := of_not_ne (fun hu => k356 p31 hu a0 p32 a4)
    let p34 := fun hu => k119 p33 hu
    let p35 := of_not_ne (fun hu => k339 p24 p25 hu p34 p31 p26)
    let p36 := fun hu => k176 p15 hu
    let p37 := fun hu => k116 p33 hu
    let p38 := fun hu => k329 hu p37 p24 p26
    let p39 := fun hu => k353 hu p34 p38
    let p40 := of_not_ne (fun hu => k44 hu p36 p39)
    k133 p35 p40
  have k361 : c 2 = 0 → c 14 ≠ 1 → c 24 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k96 a0 hu
    let p1 := of_not_ne (fun hu => k70 p0 hu a3)
    let p2 := fun hu => k251 hu p1
    let p3 := fun hu => k90 a0 hu
    let p4 := of_not_ne (fun hu => k24 p3 a1 hu)
    let p5 := fun hu => k184 p4 hu
    k43 a2 p2 p5
  have k362 : c 25 = 1 → c 42 ≠ 2 → c 38 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k254 a0 hu
    let p1 := of_not_ne (fun hu => k64 hu p0 a1)
    let p2 := fun hu => k295 hu p1
    let p3 := fun hu => k325 hu
    let p4 := fun hu => k176 hu a0
    let p5 := of_not_ne (fun hu => k23 p3 p4 hu)
    let p6 := fun hu => k179 p5 hu
    k57 p2 a2 p6
  have k363 : c 20 ≠ 2 → c 25 ≠ 1 → c 21 ≠ 0 → c 42 ≠ 2 → c 2 ≠ 0 → c 14 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k357 a0 hu a4 a2 a5 a6
    let p1 := of_not_ne (fun hu => k44 hu a1 p0)
    let p2 := fun hu => k253 p1 hu
    let p3 := of_not_ne (fun hu => k64 p2 hu a3)
    let p4 := fun hu => k236 hu p3
    let p5 := fun hu => k133 hu p1
    let p6 := fun hu => k311 hu
    let p7 := fun hu => k225 hu a6
    let p8 := of_not_ne (fun hu => k33 p6 hu p7)
    let p9 := fun hu => k216 p8 hu
    let p10 := fun hu => k329 hu a0 a2 p9
    let p11 := of_not_ne (fun hu => k13 p5 p10 hu)
    let p12 := fun hu => k129 p11 hu
    k37 a2 p4 p12
  have k364 : c 25 ≠ 1 → c 21 ≠ 0 → c 48 = 2 → c 42 ≠ 2 → c 2 ≠ 0 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k363 hu a0 a1 a3 a4 a5 a2)
    let p1 := fun hu => k116 hu p0
    let p2 := of_not_ne (fun hu => k356 hu p1 a4 a5 a2)
    let p3 := fun hu => k36 hu p0
    k359 p2 p3 a2
  have k365 : c 24 ≠ 0 → c 46 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k351 hu a0 a2
    let p1 := fun hu => k361 hu p0 a0 a1
    let p2 := of_not_ne (fun hu => k360 p1 hu a0 a1 a2)
    let p3 := fun hu => k311 hu
    let p4 := fun hu => k225 hu a2
    let p5 := of_not_ne (fun hu => k33 p3 hu p4)
    let p6 := of_not_ne (fun hu => k336 p2 hu a1 a0 p5)
    let p7 := fun hu => k287 p6 hu
    let p8 := fun hu => k293 hu p2
    let p9 := fun hu => k362 hu p7 p8
    let p10 := of_not_ne (fun hu => k364 p9 hu a2 p7 p1 p0)
    let p11 := fun hu => k222 p5 hu
    let p12 := fun hu => k290 p6 hu
    let p13 := of_not_ne (fun hu => k69 hu p11 p12)
    k238 p10 p13
  have k366 : c 36 = 1 → c 38 ≠ 1 → c 42 ≠ 2 → c 41 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k286 a0 hu
    let p1 := of_not_ne (fun hu => k64 hu p0 a2)
    let p2 := fun hu => k295 hu p1
    let p3 := fun hu => k283 a0 hu
    let p4 := of_not_ne (fun hu => k62 a3 p3 hu)
    let p5 := fun hu => k294 hu p4
    k57 p2 a1 p5
  have k367 : c 36 = 0 → c 21 ≠ 0 → c 42 ≠ 2 → c 45 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k285 a0 hu
    let p1 := of_not_ne (fun hu => k64 p0 hu a2)
    let p2 := fun hu => k236 hu p1
    let p3 := fun hu => k288 a0 hu
    let p4 := of_not_ne (fun hu => k69 p3 a3 hu)
    let p5 := fun hu => k240 hu p4
    k37 a1 p2 p5
  have k368 : c 36 = 1 → c 25 ≠ 1 → c 42 ≠ 2 → c 41 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k325 hu
    let p1 := of_not_ne (fun hu => k366 a0 hu a2 a3)
    let p2 := fun hu => k178 hu p1
    let p3 := of_not_ne (fun hu => k23 p0 p2 hu)
    let p4 := fun hu => k286 a0 hu
    let p5 := of_not_ne (fun hu => k64 hu p4 a2)
    let p6 := fun hu => k253 hu p5
    let p7 := of_not_ne (fun hu => k44 p6 a1 hu)
    k177 p3 p7
  have k369 : c 6 = 1 → c 10 = 0 → c 20 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k166 a1 hu
    let p1 := fun hu => k125 a0 hu
    let p2 := of_not_ne (fun hu => k34 hu p1 a2)
    let p3 := fun hu => k114 hu p2
    let p4 := fun hu => k163 a1 hu
    let p5 := fun hu => k200 hu a3
    let p6 := of_not_ne (fun hu => k28 p4 hu p5)
    let p7 := fun hu => k109 hu p6
    let p8 := of_not_ne (fun hu => k9 p3 p7 hu)
    let p9 := fun hu => k113 p8 hu
    let p10 := of_not_ne (fun hu => k31 p0 hu p9)
    let p11 := fun hu => k204 p10 hu
    let p12 := fun hu => k346 hu a3
    let p13 := of_not_ne (fun hu => k72 hu p11 p12)
    let p14 := fun hu => k157 hu p13
    let p15 := fun hu => k311 hu
    let p16 := fun hu => k225 hu a3
    let p17 := of_not_ne (fun hu => k33 p15 hu p16)
    let p18 := fun hu => k155 hu p17
    let p19 := fun hu => k131 a0 hu
    let p20 := fun hu => k119 p8 hu
    let p21 := of_not_ne (fun hu => k38 hu p19 p20)
    let p22 := fun hu => k191 hu p21
    let p23 := fun hu => k189 hu p10
    let p24 := of_not_ne (fun hu => k26 p22 p23 hu)
    let p25 := fun hu => k154 hu p24
    k19 p14 p18 p25
  have k370 : c 15 = 0 → c 22 ≠ 2 → c 40 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k324 hu
    let p1 := fun hu => k191 a0 hu
    let p2 := of_not_ne (fun hu => k38 p1 hu a1)
    let p3 := fun hu => k169 hu p2
    let p4 := fun hu => k194 a0 hu
    let p5 := of_not_ne (fun hu => k61 p4 a2 hu)
    let p6 := fun hu => k174 hu p5
    k21 p0 p3 p6
  have k371 : c 15 = 2 → c 18 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a2
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k155 hu p2
    let p4 := fun hu => k154 hu a0
    let p5 := of_not_ne (fun hu => k19 hu p3 p4)
    let p6 := fun hu => k190 a0 hu
    let p7 := of_not_ne (fun hu => k31 a1 hu p6)
    let p8 := fun hu => k204 p7 hu
    let p9 := fun hu => k346 hu a2
    let p10 := of_not_ne (fun hu => k72 hu p8 p9)
    k157 p5 p10
  have k372 : c 10 = 0 → c 21 = 0 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k127 hu a1
    let p1 := fun hu => k232 a1 hu
    let p2 := fun hu => k311 hu
    let p3 := fun hu => k225 hu a2
    let p4 := of_not_ne (fun hu => k33 p2 hu p3)
    let p5 := fun hu => k216 p4 hu
    let p6 := of_not_ne (fun hu => k54 p1 p5 hu)
    let p7 := fun hu => k231 hu p6
    let p8 := fun hu => k369 hu a0 p7 a2
    let p9 := of_not_ne (fun hu => k13 p0 p8 hu)
    let p10 := fun hu => k132 p9 hu
    let p11 := fun hu => k220 p4 hu
    let p12 := fun hu => k370 hu p10 p11
    let p13 := fun hu => k166 a0 hu
    let p14 := fun hu => k371 hu p13 a2
    let p15 := of_not_ne (fun hu => k26 p12 hu p14)
    let p16 := fun hu => k192 p15 hu
    let p17 := of_not_ne (fun hu => k38 hu p16 p10)
    let p18 := fun hu => k117 hu p17
    let p19 := fun hu => k163 a0 hu
    let p20 := fun hu => k200 hu a2
    let p21 := of_not_ne (fun hu => k28 p19 hu p20)
    let p22 := fun hu => k109 hu p21
    let p23 := fun hu => k189 p15 hu
    let p24 := of_not_ne (fun hu => k31 p13 p23 hu)
    let p25 := fun hu => k113 hu p24
    k9 p18 p22 p25
  have k373 : c 10 = 1 → c 2 ≠ 1 → c 14 ≠ 0 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k100 hu a0
    let p1 := of_not_ne (fun hu => k6 hu p0 a3)
    let p2 := fun hu => k87 hu p1
    let p3 := fun hu => k161 a0 hu
    let p4 := of_not_ne (fun hu => k24 a2 p3 hu)
    let p5 := fun hu => k92 hu p4
    k4 p2 a1 p5
  have k374 : c 21 = 0 → c 46 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k365 hu a1 a2)
    let p1 := fun hu => k182 hu p0
    let p2 := fun hu => k372 hu a0 a2
    let p3 := fun hu => k250 p0 hu
    let p4 := of_not_ne (fun hu => k70 p3 hu a1)
    let p5 := fun hu => k97 hu p4
    let p6 := fun hu => k107 hu a2
    let p7 := fun hu => k373 hu p5 p1 p6
    let p8 := of_not_ne (fun hu => k20 p2 p7 hu)
    let p9 := fun hu => k162 p8 hu
    let p10 := of_not_ne (fun hu => k24 p1 hu p9)
    let p11 := fun hu => k186 p10 hu
    let p12 := fun hu => k346 hu a2
    let p13 := of_not_ne (fun hu => k72 hu p11 p12)
    let p14 := fun hu => k203 hu p13
    let p15 := fun hu => k168 p8 hu
    let p16 := of_not_ne (fun hu => k31 p14 hu p15)
    let p17 := fun hu => k112 hu p16
    let p18 := fun hu => k189 hu p16
    let p19 := fun hu => k371 hu p14 a2
    let p20 := of_not_ne (fun hu => k26 hu p18 p19)
    let p21 := fun hu => k311 hu
    let p22 := fun hu => k225 hu a2
    let p23 := of_not_ne (fun hu => k33 p21 hu p22)
    let p24 := fun hu => k220 p23 hu
    let p25 := of_not_ne (fun hu => k370 p20 hu p24)
    let p26 := fun hu => k119 hu p25
    let p27 := of_not_ne (fun hu => k9 hu p17 p26)
    let p28 := fun hu => k114 p27 hu
    let p29 := fun hu => k127 hu a0
    let p30 := fun hu => k132 hu p25
    let p31 := of_not_ne (fun hu => k13 p29 hu p30)
    let p32 := fun hu => k125 p31 hu
    let p33 := fun hu => k232 a0 hu
    let p34 := fun hu => k216 p23 hu
    let p35 := of_not_ne (fun hu => k54 p33 p34 hu)
    let p36 := fun hu => k231 hu p35
    k34 p28 p32 p36
  have k375 : c 10 = 2 → c 15 ≠ 0 → c 14 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k162 a0 hu
    let p1 := of_not_ne (fun hu => k24 a2 hu p0)
    let p2 := fun hu => k186 p1 hu
    let p3 := fun hu => k346 hu a3
    let p4 := of_not_ne (fun hu => k72 hu p2 p3)
    let p5 := fun hu => k203 hu p4
    let p6 := fun hu => k371 hu p5 a3
    let p7 := of_not_ne (fun hu => k26 a1 hu p6)
    let p8 := fun hu => k168 a0 hu
    let p9 := of_not_ne (fun hu => k31 p5 hu p8)
    k189 p7 p9
  have k376 : c 22 ≠ 2 → c 46 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a2
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k220 p2 hu
    let p4 := fun hu => k370 hu a0 p3
    let p5 := of_not_ne (fun hu => k365 hu a1 a2)
    let p6 := fun hu => k250 p5 hu
    let p7 := of_not_ne (fun hu => k70 p6 hu a1)
    let p8 := fun hu => k97 hu p7
    let p9 := fun hu => k182 hu p5
    let p10 := fun hu => k107 hu a2
    let p11 := fun hu => k373 hu p8 p9 p10
    let p12 := fun hu => k375 hu p4 p9 a2
    let p13 := of_not_ne (fun hu => k20 hu p11 p12)
    let p14 := fun hu => k166 p13 hu
    let p15 := fun hu => k371 hu p14 a2
    let p16 := of_not_ne (fun hu => k26 p4 hu p15)
    let p17 := fun hu => k192 p16 hu
    let p18 := of_not_ne (fun hu => k38 hu p17 a0)
    let p19 := fun hu => k117 hu p18
    let p20 := fun hu => k163 p13 hu
    let p21 := fun hu => k200 hu a2
    let p22 := of_not_ne (fun hu => k28 p20 hu p21)
    let p23 := fun hu => k109 hu p22
    let p24 := fun hu => k189 p16 hu
    let p25 := of_not_ne (fun hu => k31 p14 p24 hu)
    let p26 := fun hu => k113 hu p25
    k9 p19 p23 p26
  have k377 : c 42 ≠ 2 → c 25 ≠ 1 → c 21 ≠ 0 → c 36 ≠ 2 → c 41 ≠ 0 → c 45 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k367 hu a2 a0 a5
    let p1 := fun hu => k368 hu a1 a0 a4
    k55 p0 p1 a3
  have k378 : c 46 ≠ 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k324 hu
    let p1 := of_not_ne (fun hu => k376 hu a0 a1)
    let p2 := fun hu => k170 hu p1
    let p3 := of_not_ne (fun hu => k21 p0 hu p2)
    let p4 := fun hu => k171 p3 hu
    let p5 := fun hu => k374 hu a0 a1
    let p6 := of_not_ne (fun hu => k365 hu a0 a1)
    let p7 := fun hu => k250 p6 hu
    let p8 := of_not_ne (fun hu => k70 p7 hu a0)
    let p9 := fun hu => k273 hu p8
    let p10 := fun hu => k247 p6 hu
    let p11 := fun hu => k311 hu
    let p12 := fun hu => k225 hu a1
    let p13 := of_not_ne (fun hu => k33 p11 hu p12)
    let p14 := fun hu => k214 p13 hu
    let p15 := of_not_ne (fun hu => k50 p10 p14 hu)
    let p16 := fun hu => k268 p15 hu
    let p17 := of_not_ne (fun hu => k51 hu p9 p16)
    let p18 := fun hu => k138 hu p17
    let p19 := fun hu => k136 hu p13
    let p20 := of_not_ne (fun hu => k16 p18 p19 hu)
    let p21 := fun hu => k143 p20 hu
    let p22 := fun hu => k269 p17 hu
    let p23 := fun hu => k222 p13 hu
    let p24 := of_not_ne (fun hu => k377 hu p4 p5 p21 p22 p23)
    let p25 := fun hu => k255 hu p24
    let p26 := of_not_ne (fun hu => k44 hu p4 p25)
    let p27 := fun hu => k133 hu p26
    let p28 := fun hu => k237 hu p24
    let p29 := of_not_ne (fun hu => k37 p5 hu p28)
    let p30 := fun hu => k128 hu p29
    let p31 := fun hu => k132 hu p1
    k13 p27 p30 p31
  have k379 : c 10 = 0 → c 4 ≠ 0 → c 15 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k163 a0 hu
    let p1 := fun hu => k200 hu a3
    let p2 := of_not_ne (fun hu => k28 p0 hu p1)
    let p3 := fun hu => k109 hu p2
    let p4 := of_not_ne (fun hu => k9 a1 p3 hu)
    let p5 := fun hu => k166 a0 hu
    let p6 := fun hu => k371 hu p5 a3
    let p7 := of_not_ne (fun hu => k26 a2 hu p6)
    let p8 := fun hu => k189 p7 hu
    let p9 := of_not_ne (fun hu => k31 p5 p8 hu)
    k113 p4 p9
  have k380 : c 27 = 0 → c 38 ≠ 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k325 hu
    let p1 := fun hu => k80 hu a0
    let p2 := fun hu => k311 hu
    let p3 := fun hu => k225 hu a2
    let p4 := of_not_ne (fun hu => k33 p2 hu p3)
    let p5 := fun hu => k78 hu p4
    let p6 := of_not_ne (fun hu => k2 p1 p5 hu)
    let p7 := fun hu => k77 p6 hu
    let p8 := fun hu => k258 a0 hu
    let p9 := of_not_ne (fun hu => k378 hu a2)
    let p10 := fun hu => k281 hu p9
    let p11 := of_not_ne (fun hu => k52 p8 hu p10)
    let p12 := fun hu => k145 hu p11
    let p13 := of_not_ne (fun hu => k17 hu p12 p7)
    let p14 := fun hu => k147 p13 hu
    let p15 := fun hu => k218 p4 hu
    let p16 := fun hu => k348 hu p7 p14 p15
    let p17 := of_not_ne (fun hu => k23 p0 hu p16)
    let p18 := of_not_ne (fun hu => k57 p14 hu a1)
    k178 p17 p18
  have k381 : c 3 = 1 → c 10 ≠ 0 → c 15 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k88 hu a0
    let p1 := of_not_ne (fun hu => k378 hu a3)
    let p2 := fun hu => k98 hu p1
    let p3 := of_not_ne (fun hu => k4 hu p0 p2)
    let p4 := fun hu => k100 a0 hu
    let p5 := of_not_ne (fun hu => k20 a1 p4 hu)
    let p6 := of_not_ne (fun hu => k375 p5 a2 hu a3)
    k90 p3 p6
  have k382 : c 3 = 0 → c 27 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k87 hu a0
    let p1 := of_not_ne (fun hu => k378 hu a2)
    let p2 := fun hu => k98 hu p1
    let p3 := of_not_ne (fun hu => k4 p0 hu p2)
    let p4 := fun hu => k94 p3 hu
    let p5 := fun hu => k102 a0 hu
    let p6 := fun hu => k311 hu
    let p7 := fun hu => k225 hu a2
    let p8 := of_not_ne (fun hu => k33 p6 hu p7)
    let p9 := fun hu => k206 p8 hu
    let p10 := of_not_ne (fun hu => k42 p5 p9 hu)
    let p11 := fun hu => k243 p10 hu
    k45 a1 p4 p11
  have k383 : c 22 ≠ 2 → c 3 = 1 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a2
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k220 p2 hu
    let p4 := fun hu => k370 hu a0 p3
    let p5 := of_not_ne (fun hu => k381 a1 hu p4 a2)
    let p6 := of_not_ne (fun hu => k379 p5 hu p4 a2)
    let p7 := fun hu => k117 p6 hu
    let p8 := fun hu => k166 p5 hu
    let p9 := fun hu => k371 hu p8 a2
    let p10 := of_not_ne (fun hu => k26 p4 hu p9)
    let p11 := fun hu => k192 p10 hu
    k38 p7 p11 a0
  have k384 : c 42 = 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k324 hu
    let p1 := fun hu => k297 hu a0
    let p2 := fun hu => k380 hu p1 a1
    let p3 := fun hu => k382 hu p2 a1
    let p4 := fun hu => k107 hu a1
    let p5 := of_not_ne (fun hu => k6 p3 hu p4)
    let p6 := of_not_ne (fun hu => k383 hu p5 a1)
    let p7 := fun hu => k170 hu p6
    let p8 := of_not_ne (fun hu => k21 p0 hu p7)
    let p9 := fun hu => k171 p8 hu
    let p10 := fun hu => k255 hu a0
    let p11 := of_not_ne (fun hu => k44 hu p9 p10)
    let p12 := fun hu => k133 hu p11
    let p13 := fun hu => k132 hu p6
    let p14 := of_not_ne (fun hu => k13 p12 hu p13)
    let p15 := fun hu => k125 p14 hu
    let p16 := fun hu => k128 p14 hu
    let p17 := fun hu => k237 hu a0
    let p18 := of_not_ne (fun hu => k37 hu p16 p17)
    let p19 := fun hu => k232 p18 hu
    let p20 := fun hu => k311 hu
    let p21 := fun hu => k225 hu a1
    let p22 := of_not_ne (fun hu => k33 p20 hu p21)
    let p23 := fun hu => k216 p22 hu
    let p24 := of_not_ne (fun hu => k54 p19 p23 hu)
    let p25 := fun hu => k231 hu p24
    let p26 := of_not_ne (fun hu => k34 hu p15 p25)
    let p27 := fun hu => k114 hu p26
    let p28 := fun hu => k372 hu p18 a1
    let p29 := of_not_ne (fun hu => k381 p5 p28 hu a1)
    let p30 := fun hu => k188 p29 hu
    let p31 := fun hu => k100 p5 hu
    let p32 := of_not_ne (fun hu => k20 p28 p31 hu)
    let p33 := fun hu => k168 p32 hu
    let p34 := of_not_ne (fun hu => k31 p30 hu p33)
    let p35 := fun hu => k112 hu p34
    let p36 := fun hu => k119 hu p6
    k9 p27 p35 p36
  have k385 : c 21 = 0 → c 20 ≠ 0 → c 6 ≠ 2 → c 35 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k127 hu a0
    let p1 := of_not_ne (fun hu => k13 p0 hu a2)
    let p2 := fun hu => k125 p1 hu
    let p3 := fun hu => k232 a0 hu
    let p4 := of_not_ne (fun hu => k54 p3 a3 hu)
    let p5 := fun hu => k231 hu p4
    k34 a1 p2 p5
  have k386 : c 42 = 1 → c 38 ≠ 2 → c 36 ≠ 0 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a3
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k136 hu p2
    let p4 := fun hu => k286 hu a0
    let p5 := of_not_ne (fun hu => k55 a2 p4 hu)
    let p6 := fun hu => k143 hu p5
    let p7 := of_not_ne (fun hu => k16 hu p3 p6)
    let p8 := fun hu => k138 p7 hu
    let p9 := fun hu => k296 hu a0
    let p10 := of_not_ne (fun hu => k57 hu p9 a1)
    let p11 := fun hu => k292 p10 hu
    let p12 := fun hu => k284 p5 hu
    let p13 := of_not_ne (fun hu => k62 p11 hu p12)
    let p14 := fun hu => k270 hu p13
    let p15 := of_not_ne (fun hu => k378 hu a3)
    let p16 := fun hu => k274 hu p15
    k51 p8 p14 p16
  have k387 : c 38 ≠ 2 → c 36 ≠ 0 → c 25 ≠ 1 → c 48 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k325 hu
    let p1 := fun hu => k386 hu a0 a1 a3
    let p2 := fun hu => k384 hu a3
    let p3 := of_not_ne (fun hu => k64 hu p1 p2)
    let p4 := fun hu => k295 hu p3
    let p5 := of_not_ne (fun hu => k57 p4 hu a0)
    let p6 := fun hu => k178 hu p5
    let p7 := fun hu => k253 hu p3
    let p8 := of_not_ne (fun hu => k44 p7 a2 hu)
    let p9 := fun hu => k177 hu p8
    k23 p0 p6 p9
  have k388 : c 34 = 1 → c 8 ≠ 2 → c 27 ≠ 0 → c 0 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k145 hu a0
    let p1 := of_not_ne (fun hu => k17 hu p0 a1)
    let p2 := fun hu => k75 hu p1
    let p3 := fun hu => k259 hu a0
    let p4 := of_not_ne (fun hu => k45 a2 p3 hu)
    let p5 := fun hu => k82 hu p4
    k2 p2 a3 p5
  have k389 : c 21 ≠ 0 → c 3 = 1 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k225 hu a2
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k136 hu p2
    let p4 := fun hu => k384 hu a2
    let p5 := fun hu => k324 hu
    let p6 := of_not_ne (fun hu => k383 hu a1 a2)
    let p7 := fun hu => k170 hu p6
    let p8 := of_not_ne (fun hu => k21 p5 hu p7)
    let p9 := fun hu => k171 p8 hu
    let p10 := fun hu => k222 p2 hu
    let p11 := fun hu => k367 hu a0 p4 p10
    let p12 := of_not_ne (fun hu => k387 hu p11 p9 a2)
    let p13 := fun hu => k149 hu p12
    let p14 := fun hu => k88 hu a1
    let p15 := of_not_ne (fun hu => k378 hu a2)
    let p16 := fun hu => k98 hu p15
    let p17 := of_not_ne (fun hu => k4 hu p14 p16)
    let p18 := fun hu => k93 p17 hu
    let p19 := fun hu => k78 hu p2
    let p20 := fun hu => k388 hu p13 p18 p19
    let p21 := fun hu => k281 hu p15
    let p22 := of_not_ne (fun hu => k52 hu p20 p21)
    let p23 := fun hu => k276 p22 hu
    let p24 := of_not_ne (fun hu => k377 p4 p9 a0 hu p23 p10)
    let p25 := fun hu => k143 hu p24
    let p26 := of_not_ne (fun hu => k16 hu p3 p25)
    let p27 := fun hu => k294 p12 hu
    let p28 := of_not_ne (fun hu => k62 p23 hu p27)
    let p29 := fun hu => k270 hu p28
    let p30 := fun hu => k274 hu p15
    let p31 := of_not_ne (fun hu => k51 hu p29 p30)
    k138 p26 p31
  have k390 : c 3 = 1 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k389 hu a0 a1)
    let p1 := of_not_ne (fun hu => k383 hu a0 a1)
    let p2 := fun hu => k132 hu p1
    let p3 := fun hu => k311 hu
    let p4 := fun hu => k225 hu a1
    let p5 := of_not_ne (fun hu => k33 p3 hu p4)
    let p6 := fun hu => k216 p5 hu
    let p7 := of_not_ne (fun hu => k385 p0 hu p2 p6)
    let p8 := fun hu => k114 hu p7
    let p9 := fun hu => k119 hu p1
    let p10 := of_not_ne (fun hu => k9 p8 hu p9)
    let p11 := fun hu => k372 hu p0 a1
    let p12 := of_not_ne (fun hu => k381 a0 p11 hu a1)
    let p13 := fun hu => k188 p12 hu
    let p14 := fun hu => k100 a0 hu
    let p15 := of_not_ne (fun hu => k20 p11 p14 hu)
    let p16 := fun hu => k168 p15 hu
    let p17 := of_not_ne (fun hu => k31 p13 hu p16)
    k112 p10 p17
  have k391 : c 48 = 2 → False := fun a0 =>
    let p0 := fun hu => k390 hu a0
    let p1 := fun hu => k107 hu a0
    let p2 := of_not_ne (fun hu => k6 hu p0 p1)
    let p3 := of_not_ne (fun hu => k382 p2 hu a0)
    let p4 := fun hu => k258 p3 hu
    let p5 := of_not_ne (fun hu => k378 hu a0)
    let p6 := fun hu => k281 hu p5
    let p7 := of_not_ne (fun hu => k52 p4 hu p6)
    let p8 := fun hu => k277 p7 hu
    let p9 := of_not_ne (fun hu => k380 p3 hu a0)
    let p10 := fun hu => k294 p9 hu
    let p11 := of_not_ne (fun hu => k62 hu p8 p10)
    let p12 := fun hu => k282 hu p11
    let p13 := fun hu => k384 hu a0
    let p14 := fun hu => k59 hu p9
    let p15 := fun hu => k362 hu p13 p14
    let p16 := fun hu => k87 hu p2
    let p17 := fun hu => k98 hu p5
    let p18 := of_not_ne (fun hu => k4 p16 hu p17)
    let p19 := fun hu => k91 p18 hu
    let p20 := of_not_ne (fun hu => k364 p15 hu a0 p13 p16 p19)
    let p21 := fun hu => k235 p20 hu
    let p22 := of_not_ne (fun hu => k64 p21 hu p13)
    let p23 := fun hu => k286 hu p22
    let p24 := fun hu => k238 p20 hu
    let p25 := fun hu => k311 hu
    let p26 := fun hu => k225 hu a0
    let p27 := of_not_ne (fun hu => k33 p25 hu p26)
    let p28 := fun hu => k222 p27 hu
    let p29 := of_not_ne (fun hu => k69 p24 p28 hu)
    let p30 := fun hu => k290 hu p29
    k55 p12 p23 p30
  have k392 : c 3 = 2 → c 22 ≠ 2 → c 18 ≠ 2 → c 10 ≠ 1 → c 4 ≠ 1 → c 19 = 1 → c 21 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k325 hu
    let p1 := fun hu => k238 a6 hu
    let p2 := fun hu => k222 a5 hu
    let p3 := of_not_ne (fun hu => k69 p1 p2 hu)
    let p4 := fun hu => k290 hu p3
    let p5 := fun hu => k211 a5 hu
    let p6 := fun hu => k155 hu a5
    let p7 := fun hu => k220 a5 hu
    let p8 := fun hu => k370 hu a1 p7
    let p9 := fun hu => k101 a0 hu
    let p10 := of_not_ne (fun hu => k20 hu a3 p9)
    let p11 := fun hu => k166 p10 hu
    let p12 := of_not_ne (fun hu => k31 p11 hu a2)
    let p13 := fun hu => k189 hu p12
    let p14 := of_not_ne (fun hu => k26 p8 p13 hu)
    let p15 := fun hu => k154 hu p14
    let p16 := of_not_ne (fun hu => k19 hu p6 p15)
    let p17 := fun hu => k157 p16 hu
    let p18 := fun hu => k204 p12 hu
    let p19 := of_not_ne (fun hu => k72 p17 p18 hu)
    let p20 := fun hu => k263 hu p19
    let p21 := of_not_ne (fun hu => k48 hu p5 p20)
    let p22 := fun hu => k244 hu p21
    let p23 := fun hu => k160 p10 hu
    let p24 := fun hu => k187 hu p19
    let p25 := of_not_ne (fun hu => k24 p23 hu p24)
    let p26 := fun hu => k183 p25 hu
    let p27 := of_not_ne (fun hu => k43 p22 p26 hu)
    let p28 := fun hu => k252 p27 hu
    let p29 := fun hu => k336 hu p4 p28 p22 a5
    let p30 := fun hu => k214 a5 hu
    let p31 := fun hu => k347 hu p29 p22 p28 p30
    let p32 := fun hu => k91 hu p25
    let p33 := fun hu => k89 hu a0
    let p34 := of_not_ne (fun hu => k4 hu p32 p33)
    let p35 := fun hu => k96 p34 hu
    let p36 := of_not_ne (fun hu => k70 p35 hu p28)
    let p37 := fun hu => k280 hu p36
    let p38 := of_not_ne (fun hu => k52 p31 p37 hu)
    let p39 := fun hu => k146 hu p38
    let p40 := of_not_ne (fun hu => k334 p36 hu p22 p30)
    let p41 := fun hu => k271 p40 hu
    let p42 := of_not_ne (fun hu => k62 hu p29 p41)
    let p43 := fun hu => k292 hu p42
    let p44 := fun hu => k218 a5 hu
    let p45 := fun hu => k348 hu p39 p43 p44
    let p46 := of_not_ne (fun hu => k23 p0 hu p45)
    let p47 := fun hu => k235 a6 hu
    let p48 := fun hu => k127 hu a6
    let p49 := fun hu => k342 hu p47 p48 a1 a4 p28 p22 a5
    let p50 := of_not_ne (fun hu => k57 p43 hu p49)
    k178 p46 p50
  have k393 : c 38 ≠ 0 → c 8 ≠ 2 → c 38 ≠ 2 → c 39 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k325 hu
    let p1 := of_not_ne (fun hu => k57 a0 hu a2)
    let p2 := fun hu => k178 hu p1
    let p3 := fun hu => k348 hu a1 a0 a3
    k23 p0 p2 p3
  have k394 : c 8 ≠ 2 → c 34 ≠ 0 → c 38 ≠ 2 → c 41 ≠ 1 → c 39 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k393 hu a0 a2 a4)
    let p1 := fun hu => k147 hu p0
    let p2 := of_not_ne (fun hu => k17 p1 hu a0)
    let p3 := fun hu => k145 p2 hu
    let p4 := fun hu => k292 p0 hu
    let p5 := of_not_ne (fun hu => k62 p4 a3 hu)
    let p6 := fun hu => k278 hu p5
    k52 a1 p3 p6
  have k395 : c 10 = 0 → c 2 ≠ 1 → c 22 ≠ 2 → c 18 ≠ 2 → c 4 ≠ 1 → c 19 = 1 → c 21 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k238 a6 hu
    let p1 := fun hu => k222 a5 hu
    let p2 := of_not_ne (fun hu => k69 p0 p1 hu)
    let p3 := fun hu => k290 hu p2
    let p4 := fun hu => k211 a5 hu
    let p5 := fun hu => k155 hu a5
    let p6 := fun hu => k220 a5 hu
    let p7 := fun hu => k370 hu a2 p6
    let p8 := fun hu => k166 a0 hu
    let p9 := of_not_ne (fun hu => k31 p8 hu a3)
    let p10 := fun hu => k189 hu p9
    let p11 := of_not_ne (fun hu => k26 p7 p10 hu)
    let p12 := fun hu => k154 hu p11
    let p13 := of_not_ne (fun hu => k19 hu p5 p12)
    let p14 := fun hu => k157 p13 hu
    let p15 := fun hu => k204 p9 hu
    let p16 := of_not_ne (fun hu => k72 p14 p15 hu)
    let p17 := fun hu => k263 hu p16
    let p18 := of_not_ne (fun hu => k48 hu p4 p17)
    let p19 := fun hu => k244 hu p18
    let p20 := fun hu => k160 a0 hu
    let p21 := fun hu => k187 hu p16
    let p22 := of_not_ne (fun hu => k24 p20 hu p21)
    let p23 := fun hu => k183 p22 hu
    let p24 := of_not_ne (fun hu => k43 p19 p23 hu)
    let p25 := fun hu => k252 p24 hu
    let p26 := fun hu => k336 hu p3 p25 p19 a5
    let p27 := fun hu => k214 a5 hu
    let p28 := fun hu => k347 hu p26 p19 p25 p27
    let p29 := fun hu => k235 a6 hu
    let p30 := fun hu => k127 hu a6
    let p31 := fun hu => k342 hu p29 p30 a2 a4 p25 p19 a5
    let p32 := fun hu => k218 a5 hu
    let p33 := of_not_ne (fun hu => k394 hu p28 p31 p26 p32)
    let p34 := fun hu => k146 p33 hu
    let p35 := of_not_ne (fun hu => k52 p28 hu p34)
    let p36 := fun hu => k280 p35 hu
    let p37 := of_not_ne (fun hu => k70 hu p36 p25)
    let p38 := fun hu => k96 hu p37
    let p39 := fun hu => k78 hu a5
    let p40 := fun hu => k77 hu p33
    let p41 := of_not_ne (fun hu => k2 hu p39 p40)
    let p42 := fun hu => k80 p41 hu
    let p43 := fun hu => k259 hu p35
    let p44 := of_not_ne (fun hu => k45 p42 p43 hu)
    let p45 := fun hu => k95 hu p44
    k4 p38 a1 p45
  have k396 : c 34 = 1 → c 46 ≠ 2 → c 27 ≠ 0 → c 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k280 a0 hu
    let p1 := of_not_ne (fun hu => k70 hu p0 a1)
    let p2 := fun hu => k96 hu p1
    let p3 := fun hu => k259 hu a0
    let p4 := of_not_ne (fun hu => k45 a2 p3 hu)
    let p5 := fun hu => k95 hu p4
    k4 p2 a3 p5
  have k397 : c 24 ≠ 0 → c 34 = 0 → c 46 ≠ 2 → c 36 ≠ 2 → c 19 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k336 hu a3 a2 a0 a4
    let p1 := fun hu => k214 a4 hu
    k347 a1 p0 a0 a2 p1
  have k398 : c 47 = 0 → c 15 ≠ 0 → c 18 ≠ 2 → c 9 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k203 hu a0
    let p1 := of_not_ne (fun hu => k31 p0 hu a2)
    let p2 := fun hu => k189 hu p1
    let p3 := fun hu => k157 hu a0
    let p4 := of_not_ne (fun hu => k19 p3 a3 hu)
    let p5 := fun hu => k154 p4 hu
    k26 a1 p2 p5
  have k399 : c 46 ≠ 2 → c 24 ≠ 0 → c 8 = 2 → c 2 ≠ 1 → c 36 ≠ 2 → c 19 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k336 hu a4 a0 a1 a5
    let p1 := fun hu => k214 a5 hu
    let p2 := fun hu => k347 hu p0 a1 a0 p1
    let p3 := fun hu => k146 a2 hu
    let p4 := of_not_ne (fun hu => k52 p2 hu p3)
    let p5 := fun hu => k78 hu a5
    let p6 := fun hu => k77 hu a2
    let p7 := of_not_ne (fun hu => k2 hu p5 p6)
    let p8 := fun hu => k80 p7 hu
    k396 p4 a0 p8 a3
  have k400 : c 24 ≠ 0 → c 8 = 2 → c 14 ≠ 2 → c 2 ≠ 1 → c 36 ≠ 2 → c 19 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k399 hu a0 a1 a3 a4 a5)
    let p1 := fun hu => k98 hu p0
    let p2 := of_not_ne (fun hu => k4 hu a3 p1)
    let p3 := fun hu => k90 p2 hu
    let p4 := fun hu => k252 hu p0
    let p5 := of_not_ne (fun hu => k43 a0 hu p4)
    let p6 := fun hu => k183 hu p5
    k24 p3 p6 a2
  have k401 : c 24 = 0 → c 47 ≠ 0 → c 14 ≠ 2 → c 29 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k182 hu a0
    let p1 := of_not_ne (fun hu => k24 p0 hu a2)
    let p2 := fun hu => k186 p1 hu
    let p3 := fun hu => k244 a0 hu
    let p4 := of_not_ne (fun hu => k48 p3 a3 hu)
    let p5 := fun hu => k263 p4 hu
    k72 a1 p2 p5
  have k402 : c 46 ≠ 2 → c 38 ≠ 2 → c 8 ≠ 2 → c 24 ≠ 0 → c 36 ≠ 2 → c 19 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k336 hu a4 a0 a3 a5
    let p1 := fun hu => k214 a5 hu
    let p2 := fun hu => k347 hu p0 a3 a0 p1
    let p3 := fun hu => k218 a5 hu
    k394 a2 p2 a1 p0 p3
  have k403 : c 46 = 2 → c 24 ≠ 0 → c 14 ≠ 2 → c 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k98 hu a0
    let p1 := of_not_ne (fun hu => k4 hu a3 p0)
    let p2 := fun hu => k90 p1 hu
    let p3 := fun hu => k252 hu a0
    let p4 := of_not_ne (fun hu => k43 a1 hu p3)
    let p5 := fun hu => k183 hu p4
    k24 p2 p5 a2
  have k404 : c 19 = 1 → c 20 = 0 → c 21 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k114 hu a1
    let p1 := fun hu => k224 a0 hu
    let p2 := fun hu => k391 hu
    let p3 := of_not_ne (fun hu => k74 hu p1 p2)
    let p4 := fun hu => k198 hu p3
    let p5 := fun hu => k226 a1 hu
    let p6 := fun hu => k209 a0 hu
    let p7 := of_not_ne (fun hu => k47 p5 p6 hu)
    let p8 := fun hu => k197 hu p7
    let p9 := of_not_ne (fun hu => k28 p4 hu p8)
    let p10 := fun hu => k109 hu p9
    let p11 := of_not_ne (fun hu => k9 p0 p10 hu)
    let p12 := fun hu => k119 p11 hu
    let p13 := fun hu => k220 a0 hu
    let p14 := fun hu => k370 hu p12 p13
    let p15 := fun hu => k113 p11 hu
    let p16 := fun hu => k155 hu a0
    let p17 := fun hu => k398 hu p14 p15 p16
    let p18 := fun hu => k105 hu p3
    let p19 := fun hu => k164 hu p9
    let p20 := fun hu => k392 hu p12 p15 p19 p10 a0 a2
    let p21 := of_not_ne (fun hu => k6 p18 hu p20)
    let p22 := fun hu => k88 hu p21
    let p23 := fun hu => k395 hu p22 p12 p15 p10 a0 a2
    let p24 := of_not_ne (fun hu => k20 p23 p19 hu)
    let p25 := fun hu => k162 p24 hu
    let p26 := fun hu => k211 a0 hu
    let p27 := fun hu => k401 hu p17 p25 p26
    let p28 := fun hu => k403 hu p27 p25 p22
    let p29 := fun hu => k238 a2 hu
    let p30 := fun hu => k222 a0 hu
    let p31 := of_not_ne (fun hu => k69 p29 p30 hu)
    let p32 := fun hu => k290 hu p31
    let p33 := fun hu => k336 hu p32 p28 p27 a0
    let p34 := fun hu => k214 a0 hu
    let p35 := fun hu => k347 hu p33 p27 p28 p34
    let p36 := fun hu => k235 a2 hu
    let p37 := fun hu => k124 hu a1
    let p38 := fun hu => k342 hu p36 p37 p12 p10 p28 p27 a0
    let p39 := fun hu => k218 a0 hu
    let p40 := of_not_ne (fun hu => k394 hu p35 p38 p33 p39)
    k399 p28 p27 p40 p22 p32 a0
  have k405 : c 27 = 0 → c 38 ≠ 2 → c 46 ≠ 2 → c 8 ≠ 2 → c 32 ≠ 1 → c 41 ≠ 0 → c 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k80 hu a0
    let p1 := of_not_ne (fun hu => k2 p0 hu a6)
    let p2 := fun hu => k76 p1 hu
    let p3 := of_not_ne (fun hu => k17 hu p2 a3)
    let p4 := fun hu => k147 p3 hu
    let p5 := of_not_ne (fun hu => k57 p4 hu a1)
    let p6 := fun hu => k293 p5 hu
    let p7 := of_not_ne (fun hu => k62 a5 p6 hu)
    let p8 := fun hu => k271 hu p7
    let p9 := of_not_ne (fun hu => k51 hu a4 p8)
    let p10 := fun hu => k272 p9 hu
    let p11 := fun hu => k258 a0 hu
    let p12 := fun hu => k278 hu p7
    let p13 := of_not_ne (fun hu => k52 p11 hu p12)
    let p14 := fun hu => k280 p13 hu
    k70 p10 p14 a2
  have k406 : c 3 = 1 → c 47 ≠ 0 → c 14 ≠ 2 → c 16 ≠ 1 → c 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k100 a0 hu
    let p1 := fun hu => k106 a0 hu
    let p2 := fun hu => k390 a0 hu
    let p3 := of_not_ne (fun hu => k74 hu p1 p2)
    let p4 := fun hu => k198 hu p3
    let p5 := of_not_ne (fun hu => k28 p4 a3 hu)
    let p6 := fun hu => k165 hu p5
    let p7 := of_not_ne (fun hu => k20 hu p0 p6)
    let p8 := fun hu => k160 p7 hu
    let p9 := of_not_ne (fun hu => k24 p8 hu a2)
    let p10 := fun hu => k186 p9 hu
    let p11 := fun hu => k166 p7 hu
    let p12 := fun hu => k110 hu p5
    let p13 := of_not_ne (fun hu => k9 a4 hu p12)
    let p14 := fun hu => k112 p13 hu
    let p15 := of_not_ne (fun hu => k31 p11 p14 hu)
    let p16 := fun hu => k205 p15 hu
    k72 a1 p10 p16
  have k407 : c 3 = 2 → c 47 ≠ 0 → c 46 ≠ 2 → c 2 ≠ 1 → c 24 ≠ 0 → c 16 ≠ 1 → c 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k89 hu a0
    let p1 := of_not_ne (fun hu => k4 hu a3 p0)
    let p2 := of_not_ne (fun hu => k361 p1 hu a4 a2)
    let p3 := fun hu => k161 hu p2
    let p4 := fun hu => k101 a0 hu
    let p5 := of_not_ne (fun hu => k20 hu p3 p4)
    let p6 := fun hu => k166 p5 hu
    let p7 := fun hu => k186 p2 hu
    let p8 := of_not_ne (fun hu => k72 a1 p7 hu)
    let p9 := fun hu => k205 hu p8
    let p10 := of_not_ne (fun hu => k31 p6 hu p9)
    let p11 := fun hu => k112 hu p10
    let p12 := fun hu => k163 p5 hu
    let p13 := of_not_ne (fun hu => k28 p12 a5 hu)
    let p14 := fun hu => k110 hu p13
    k9 a6 p11 p14
  have k408 : c 27 = 0 → c 46 ≠ 2 → c 8 ≠ 2 → c 36 = 0 → c 19 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k325 hu
    let p1 := fun hu => k141 hu a3
    let p2 := fun hu => k137 hu a4
    let p3 := of_not_ne (fun hu => k16 p1 hu p2)
    let p4 := fun hu => k139 p3 hu
    let p5 := fun hu => k282 a3 hu
    let p6 := fun hu => k79 hu a4
    let p7 := of_not_ne (fun hu => k405 a0 hu a1 a2 p4 p5 p6)
    let p8 := fun hu => k179 hu p7
    let p9 := of_not_ne (fun hu => k23 p0 hu p8)
    let p10 := fun hu => k80 hu a0
    let p11 := of_not_ne (fun hu => k2 p10 hu p6)
    let p12 := fun hu => k76 p11 hu
    let p13 := of_not_ne (fun hu => k17 hu p12 a2)
    let p14 := fun hu => k150 p13 hu
    let p15 := fun hu => k219 a4 hu
    let p16 := of_not_ne (fun hu => k60 p14 hu p15)
    k180 p9 p16
  have k409 : c 47 ≠ 0 → c 3 ≠ 0 → c 14 ≠ 2 → c 2 ≠ 1 → c 24 ≠ 0 → c 16 ≠ 1 → c 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k406 hu a0 a2 a5 a6
    let p1 := fun hu => k403 hu a4 a2 a3
    let p2 := fun hu => k407 hu a0 p1 a3 a4 a5 a6
    k6 a1 p0 p2
  have k410 : c 15 = 0 → c 40 ≠ 2 → c 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k324 hu
    let p1 := fun hu => k194 a0 hu
    let p2 := of_not_ne (fun hu => k61 p1 hu a1)
    let p3 := fun hu => k173 hu p2
    let p4 := fun hu => k191 a0 hu
    let p5 := of_not_ne (fun hu => k38 p4 a2 hu)
    let p6 := fun hu => k170 hu p5
    k21 p0 p3 p6
  have k411 : c 3 ≠ 0 → c 14 ≠ 2 → c 2 ≠ 1 → c 24 ≠ 0 → c 15 ≠ 0 → c 16 ≠ 1 → c 9 ≠ 2 → c 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k409 hu a0 a1 a2 a3 a5 a7)
    let p1 := fun hu => k203 hu p0
    let p2 := fun hu => k157 hu p0
    let p3 := of_not_ne (fun hu => k19 p2 hu a6)
    let p4 := fun hu => k153 p3 hu
    let p5 := of_not_ne (fun hu => k26 a4 p4 hu)
    let p6 := fun hu => k190 p5 hu
    let p7 := of_not_ne (fun hu => k31 p1 hu p6)
    let p8 := fun hu => k112 hu p7
    let p9 := of_not_ne (fun hu => k9 a7 p8 hu)
    let p10 := fun hu => k110 p9 hu
    let p11 := of_not_ne (fun hu => k28 hu a5 p10)
    let p12 := fun hu => k198 p11 hu
    let p13 := fun hu => k391 hu
    let p14 := of_not_ne (fun hu => k74 p12 hu p13)
    let p15 := fun hu => k106 hu p14
    let p16 := fun hu => k163 hu p11
    let p17 := fun hu => k185 hu p0
    let p18 := of_not_ne (fun hu => k24 p17 hu a1)
    let p19 := fun hu => k161 hu p18
    let p20 := of_not_ne (fun hu => k20 p16 p19 hu)
    let p21 := fun hu => k101 hu p20
    k6 a0 p15 p21
  have k412 : c 14 ≠ 2 → c 8 ≠ 2 → c 2 ≠ 1 → c 36 = 0 → c 24 ≠ 0 → c 15 ≠ 0 → c 16 ≠ 1 → c 19 = 2 → c 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k403 hu a4 a0 a2
    let p1 := fun hu => k408 hu p0 a1 a3 a7
    let p2 := fun hu => k156 hu a7
    let p3 := of_not_ne (fun hu => k411 hu a0 a2 a4 a5 a6 p2 a8)
    let p4 := fun hu => k102 p3 hu
    let p5 := fun hu => k207 a7 hu
    let p6 := of_not_ne (fun hu => k42 p4 hu p5)
    let p7 := fun hu => k242 p6 hu
    let p8 := fun hu => k87 hu p3
    let p9 := of_not_ne (fun hu => k4 p8 a2 hu)
    let p10 := fun hu => k95 p9 hu
    k45 p1 p7 p10
  have k413 : c 14 = 2 → c 2 ≠ 1 → c 32 ≠ 1 → c 24 ≠ 0 → c 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k184 a0 hu
    let p1 := of_not_ne (fun hu => k43 a3 hu p0)
    let p2 := fun hu => k248 p1 hu
    let p3 := of_not_ne (fun hu => k50 hu p2 a4)
    let p4 := fun hu => k266 p3 hu
    let p5 := fun hu => k92 hu a0
    let p6 := of_not_ne (fun hu => k4 hu a1 p5)
    let p7 := fun hu => k25 hu a0
    let p8 := of_not_ne (fun hu => k361 p6 p7 a3 hu)
    let p9 := fun hu => k274 hu p8
    k51 p4 a2 p9
  have k414 : c 2 ≠ 1 → c 36 = 0 → c 24 ≠ 0 → c 15 ≠ 0 → c 16 ≠ 1 → c 19 = 2 → c 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k141 hu a1
    let p1 := fun hu => k137 hu a5
    let p2 := of_not_ne (fun hu => k16 p0 hu p1)
    let p3 := fun hu => k139 p2 hu
    let p4 := fun hu => k215 a5 hu
    let p5 := fun hu => k413 hu a0 p3 a2 p4
    let p6 := fun hu => k156 hu a5
    let p7 := of_not_ne (fun hu => k411 hu p5 a0 a2 a3 a4 p6 a6)
    let p8 := fun hu => k102 p7 hu
    let p9 := fun hu => k207 a5 hu
    let p10 := of_not_ne (fun hu => k42 p8 hu p9)
    let p11 := fun hu => k242 p10 hu
    let p12 := fun hu => k87 hu p7
    let p13 := of_not_ne (fun hu => k4 p12 a0 hu)
    let p14 := fun hu => k95 p13 hu
    let p15 := of_not_ne (fun hu => k45 hu p11 p14)
    let p16 := fun hu => k258 p15 hu
    let p17 := of_not_ne (fun hu => k412 p5 hu a0 a1 a2 a3 a4 a5 a6)
    let p18 := fun hu => k146 p17 hu
    let p19 := of_not_ne (fun hu => k52 p16 hu p18)
    let p20 := fun hu => k280 p19 hu
    let p21 := fun hu => k403 hu a2 p5 a0
    let p22 := of_not_ne (fun hu => k70 hu p20 p21)
    let p23 := fun hu => k272 hu p22
    let p24 := fun hu => k282 a1 hu
    let p25 := fun hu => k277 p19 hu
    let p26 := of_not_ne (fun hu => k62 p24 p25 hu)
    let p27 := fun hu => k271 hu p26
    k51 p23 p3 p27
  have k415 : c 46 ≠ 2 → c 46 ≠ 1 → c 27 ≠ 1 → c 36 = 0 → c 19 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k70 hu a1 a0)
    let p1 := fun hu => k279 hu p0
    let p2 := fun hu => k282 a3 hu
    let p3 := fun hu => k272 hu p0
    let p4 := fun hu => k141 hu a3
    let p5 := fun hu => k137 hu a4
    let p6 := of_not_ne (fun hu => k16 p4 hu p5)
    let p7 := fun hu => k139 p6 hu
    let p8 := of_not_ne (fun hu => k51 p3 p7 hu)
    let p9 := fun hu => k271 p8 hu
    let p10 := of_not_ne (fun hu => k62 p2 hu p9)
    let p11 := fun hu => k277 hu p10
    let p12 := of_not_ne (fun hu => k52 p1 p11 hu)
    let p13 := fun hu => k146 hu p12
    let p14 := fun hu => k408 hu a0 p13 a3 a4
    let p15 := fun hu => k260 hu p12
    k45 p14 a2 p15
  have k416 : c 36 = 0 → c 24 ≠ 0 → c 15 ≠ 0 → c 16 ≠ 1 → c 19 = 2 → c 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k141 hu a0
    let p1 := fun hu => k137 hu a4
    let p2 := of_not_ne (fun hu => k16 p0 hu p1)
    let p3 := fun hu => k139 p2 hu
    let p4 := of_not_ne (fun hu => k414 hu a0 a1 a2 a3 a4 a5)
    let p5 := fun hu => k97 p4 hu
    let p6 := fun hu => k94 p4 hu
    let p7 := of_not_ne (fun hu => k415 hu p5 p6 a0 a4)
    let p8 := fun hu => k274 hu p7
    let p9 := of_not_ne (fun hu => k51 hu p3 p8)
    let p10 := fun hu => k266 hu p9
    let p11 := fun hu => k252 hu p7
    let p12 := of_not_ne (fun hu => k43 a1 hu p11)
    let p13 := fun hu => k248 p12 hu
    let p14 := fun hu => k215 a4 hu
    k50 p10 p13 p14
  have k417 : c 46 = 2 → c 38 ≠ 1 → c 41 ≠ 2 → c 24 ≠ 0 → c 19 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k252 hu a0
    let p1 := of_not_ne (fun hu => k43 a3 hu p0)
    let p2 := fun hu => k248 p1 hu
    let p3 := fun hu => k215 a4 hu
    let p4 := of_not_ne (fun hu => k50 hu p2 p3)
    let p5 := fun hu => k266 p4 hu
    let p6 := fun hu => k274 hu a0
    let p7 := of_not_ne (fun hu => k51 p5 hu p6)
    let p8 := fun hu => k270 p7 hu
    let p9 := of_not_ne (fun hu => k62 hu p8 a2)
    let p10 := fun hu => k276 hu p9
    let p11 := fun hu => k281 hu a0
    let p12 := of_not_ne (fun hu => k52 p10 hu p11)
    let p13 := fun hu => k145 hu p12
    let p14 := fun hu => k292 hu p9
    let p15 := of_not_ne (fun hu => k57 p14 a1 hu)
    let p16 := fun hu => k149 hu p15
    let p17 := of_not_ne (fun hu => k17 hu p13 p16)
    let p18 := fun hu => k150 p17 hu
    let p19 := fun hu => k325 hu
    let p20 := fun hu => k179 hu p15
    let p21 := of_not_ne (fun hu => k23 p19 hu p20)
    let p22 := fun hu => k180 p21 hu
    let p23 := fun hu => k219 a4 hu
    k60 p18 p22 p23
  have k418 : c 8 = 1 → c 34 ≠ 0 → c 27 ≠ 1 → c 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k76 hu a0
    let p1 := of_not_ne (fun hu => k2 hu p0 a3)
    let p2 := fun hu => k80 p1 hu
    let p3 := fun hu => k145 a0 hu
    let p4 := of_not_ne (fun hu => k52 a1 p3 hu)
    let p5 := fun hu => k260 hu p4
    k45 p2 a2 p5
  have k419 : c 8 = 0 → c 38 ≠ 1 → c 39 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k325 hu
    let p1 := fun hu => k150 a0 hu
    let p2 := of_not_ne (fun hu => k60 p1 hu a2)
    let p3 := fun hu => k180 hu p2
    let p4 := fun hu => k147 a0 hu
    let p5 := of_not_ne (fun hu => k57 p4 a1 hu)
    let p6 := fun hu => k179 hu p5
    k23 p0 p3 p6
  have k420 : c 2 = 1 → c 8 ≠ 0 → c 46 ≠ 2 → c 38 ≠ 1 → c 41 ≠ 2 → c 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k97 a0 hu
    let p1 := of_not_ne (fun hu => k70 hu p0 a2)
    let p2 := fun hu => k279 hu p1
    let p3 := fun hu => k94 a0 hu
    let p4 := fun hu => k418 hu p2 p3 a5
    let p5 := of_not_ne (fun hu => k17 a1 p4 hu)
    let p6 := fun hu => k149 p5 hu
    let p7 := of_not_ne (fun hu => k57 hu a3 p6)
    let p8 := fun hu => k292 p7 hu
    let p9 := fun hu => k146 p5 hu
    let p10 := of_not_ne (fun hu => k52 p2 hu p9)
    let p11 := fun hu => k277 p10 hu
    k62 p8 p11 a4
  have k421 : c 8 = 2 → c 2 ≠ 1 → c 38 ≠ 1 → c 41 ≠ 2 → c 24 ≠ 0 → c 15 ≠ 0 → c 16 ≠ 1 → c 31 ≠ 2 → c 23 ≠ 2 → c 9 ≠ 2 → c 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k149 a0 hu
    let p1 := of_not_ne (fun hu => k57 hu a2 p0)
    let p2 := fun hu => k292 p1 hu
    let p3 := of_not_ne (fun hu => k62 p2 hu a3)
    let p4 := fun hu => k277 hu p3
    let p5 := fun hu => k146 a0 hu
    let p6 := of_not_ne (fun hu => k52 hu p4 p5)
    let p7 := fun hu => k258 hu p6
    let p8 := fun hu => k270 hu p3
    let p9 := fun hu => k413 hu a1 p8 a4 a7
    let p10 := of_not_ne (fun hu => k411 hu p9 a1 a4 a5 a6 a9 a10)
    let p11 := fun hu => k102 p10 hu
    let p12 := of_not_ne (fun hu => k42 p11 hu a8)
    let p13 := fun hu => k242 p12 hu
    let p14 := fun hu => k87 hu p10
    let p15 := of_not_ne (fun hu => k4 p14 a1 hu)
    let p16 := fun hu => k95 p15 hu
    k45 p7 p13 p16
  have k422 : c 3 = 0 → c 27 ≠ 0 → c 2 ≠ 1 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k102 a0 hu
    let p1 := of_not_ne (fun hu => k42 p0 hu a3)
    let p2 := fun hu => k242 p1 hu
    let p3 := fun hu => k87 hu a0
    let p4 := of_not_ne (fun hu => k4 p3 a2 hu)
    let p5 := fun hu => k95 p4 hu
    k45 a1 p2 p5
  have k423 : c 24 ≠ 0 → c 15 ≠ 0 → c 36 ≠ 1 → c 16 ≠ 1 → c 19 = 2 → c 4 ≠ 0 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k416 hu a0 a1 a3 a4 a5
    let p1 := of_not_ne (fun hu => k55 p0 a2 hu)
    let p2 := fun hu => k287 p1 hu
    let p3 := of_not_ne (fun hu => k64 a6 hu p2)
    let p4 := fun hu => k296 hu p3
    let p5 := fun hu => k219 a4 hu
    let p6 := fun hu => k419 hu p4 p5
    let p7 := fun hu => k284 p1 hu
    let p8 := fun hu => k417 hu p4 p7 a0 a4
    let p9 := fun hu => k79 hu a4
    let p10 := fun hu => k420 hu p6 p8 p4 p7 p9
    let p11 := fun hu => k215 a4 hu
    let p12 := fun hu => k207 a4 hu
    let p13 := fun hu => k156 hu a4
    let p14 := fun hu => k421 hu p10 p4 p7 a0 a1 a3 p11 p12 p13 a5
    let p15 := of_not_ne (fun hu => k17 p6 hu p14)
    let p16 := fun hu => k76 hu p15
    let p17 := of_not_ne (fun hu => k2 hu p16 p9)
    let p18 := fun hu => k80 p17 hu
    let p19 := fun hu => k422 hu p18 p10 p12
    let p20 := of_not_ne (fun hu => k411 p19 hu p10 a0 a1 a3 p13 a5)
    let p21 := fun hu => k25 hu p20
    let p22 := fun hu => k361 hu p21 a0 p8
    let p23 := fun hu => k92 hu p20
    k4 p22 p10 p23
  have k424 : c 14 = 2 → c 47 ≠ 1 → c 15 ≠ 0 → c 16 ≠ 1 → c 9 ≠ 2 → c 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k187 a0 hu
    let p1 := of_not_ne (fun hu => k72 hu a1 p0)
    let p2 := fun hu => k203 hu p1
    let p3 := fun hu => k157 hu p1
    let p4 := of_not_ne (fun hu => k19 p3 hu a4)
    let p5 := fun hu => k153 p4 hu
    let p6 := of_not_ne (fun hu => k26 a2 p5 hu)
    let p7 := fun hu => k190 p6 hu
    let p8 := of_not_ne (fun hu => k31 p2 hu p7)
    let p9 := fun hu => k167 hu p8
    let p10 := fun hu => k162 hu a0
    let p11 := of_not_ne (fun hu => k20 hu p9 p10)
    let p12 := fun hu => k163 p11 hu
    let p13 := fun hu => k112 hu p8
    let p14 := of_not_ne (fun hu => k9 a5 p13 hu)
    let p15 := fun hu => k110 p14 hu
    k28 p12 a3 p15
  have k425 : c 16 = 0 → c 3 ≠ 0 → c 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k198 a0 hu
    let p1 := fun hu => k391 hu
    let p2 := of_not_ne (fun hu => k74 p0 hu p1)
    let p3 := fun hu => k106 hu p2
    let p4 := fun hu => k163 hu a0
    let p5 := of_not_ne (fun hu => k20 p4 a2 hu)
    let p6 := fun hu => k101 hu p5
    k6 a1 p3 p6
  have k426 : c 18 = 2 → c 47 ≠ 1 → c 15 ≠ 0 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k205 a0 hu
    let p1 := of_not_ne (fun hu => k72 hu a1 p0)
    let p2 := fun hu => k157 hu p1
    let p3 := fun hu => k190 hu a0
    let p4 := of_not_ne (fun hu => k26 a2 hu p3)
    let p5 := fun hu => k153 hu p4
    k19 p2 p5 a3
  have k427 : c 27 = 0 → c 34 ≠ 1 → c 8 ≠ 0 → c 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k258 a0 hu
    let p1 := fun hu => k46 a0 hu
    let p2 := fun hu => k418 hu p0 p1 a3
    let p3 := of_not_ne (fun hu => k17 a2 p2 hu)
    let p4 := of_not_ne (fun hu => k52 p0 a1 hu)
    k146 p3 p4
  have k428 : c 16 = 2 → c 18 ≠ 2 → c 10 ≠ 1 → c 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k165 hu a0
    let p1 := of_not_ne (fun hu => k20 hu a2 p0)
    let p2 := fun hu => k166 p1 hu
    let p3 := fun hu => k110 hu a0
    let p4 := of_not_ne (fun hu => k9 a3 hu p3)
    let p5 := fun hu => k112 p4 hu
    k31 p2 p5 a1
  have k429 : c 2 ≠ 1 → c 8 ≠ 0 → c 3 = 0 → c 46 ≠ 0 → c 23 ≠ 2 → c 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k422 a2 hu a0 a4)
    let p1 := of_not_ne (fun hu => k427 p0 hu a1 a5)
    let p2 := fun hu => k280 p1 hu
    let p3 := fun hu => k87 hu a2
    let p4 := of_not_ne (fun hu => k4 p3 a0 hu)
    let p5 := fun hu => k98 p4 hu
    k70 a3 p2 p5
  have k430 : c 20 = 0 → c 22 ≠ 1 → c 21 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k226 a0 hu
    let p1 := fun hu => k311 hu
    let p2 := fun hu => k404 hu a0 a2
    let p3 := of_not_ne (fun hu => k33 p1 p2 hu)
    let p4 := fun hu => k210 p3 hu
    let p5 := of_not_ne (fun hu => k47 p0 hu p4)
    let p6 := fun hu => k196 hu p5
    let p7 := fun hu => k221 p3 hu
    let p8 := fun hu => k410 hu p7 a1
    let p9 := fun hu => k238 a2 hu
    let p10 := fun hu => k223 p3 hu
    let p11 := of_not_ne (fun hu => k69 p9 hu p10)
    let p12 := fun hu => k289 hu p11
    let p13 := fun hu => k114 hu a0
    let p14 := fun hu => k235 a2 hu
    let p15 := of_not_ne (fun hu => k423 hu p8 p12 p6 p3 p13 p14)
    let p16 := fun hu => k244 p15 hu
    let p17 := fun hu => k212 p3 hu
    let p18 := of_not_ne (fun hu => k48 p16 hu p17)
    let p19 := fun hu => k262 p18 hu
    let p20 := fun hu => k156 hu p3
    let p21 := fun hu => k426 hu p19 p8 p20
    let p22 := fun hu => k182 hu p15
    let p23 := fun hu => k424 hu p19 p8 p6 p20 p13
    let p24 := of_not_ne (fun hu => k24 p22 hu p23)
    let p25 := fun hu => k161 hu p24
    let p26 := fun hu => k428 hu p21 p25 p13
    let p27 := of_not_ne (fun hu => k28 hu p6 p26)
    let p28 := of_not_ne (fun hu => k425 p27 hu p25)
    let p29 := fun hu => k91 hu p24
    let p30 := fun hu => k207 p3 hu
    let p31 := of_not_ne (fun hu => k422 p28 hu p29 p30)
    let p32 := fun hu => k87 hu p28
    let p33 := of_not_ne (fun hu => k4 p32 p29 hu)
    let p34 := fun hu => k98 p33 hu
    let p35 := fun hu => k250 p15 hu
    let p36 := fun hu => k79 hu p3
    let p37 := of_not_ne (fun hu => k429 p29 hu p28 p35 p30 p36)
    let p38 := fun hu => k18 p37 hu
    let p39 := fun hu => k408 p31 p34 p38 hu p3
    let p40 := of_not_ne (fun hu => k55 p39 p12 hu)
    let p41 := fun hu => k219 p3 hu
    let p42 := of_not_ne (fun hu => k419 p37 hu p41)
    let p43 := fun hu => k296 p42 hu
    let p44 := of_not_ne (fun hu => k64 p14 p43 hu)
    k287 p40 p44
  have k431 : c 16 = 0 → c 10 ≠ 1 → c 36 ≠ 1 → c 15 ≠ 0 → c 19 = 2 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k29 a0 hu
    let p1 := fun hu => k108 hu a0
    let p2 := of_not_ne (fun hu => k423 hu a3 a2 p0 a4 p1 a5)
    let p3 := fun hu => k182 hu p2
    let p4 := fun hu => k163 hu a0
    let p5 := of_not_ne (fun hu => k20 p4 a1 hu)
    let p6 := fun hu => k162 p5 hu
    let p7 := of_not_ne (fun hu => k24 p3 hu p6)
    let p8 := fun hu => k91 hu p7
    let p9 := of_not_ne (fun hu => k425 a0 hu a1)
    let p10 := fun hu => k250 p2 hu
    let p11 := fun hu => k207 a4 hu
    let p12 := fun hu => k79 hu a4
    let p13 := of_not_ne (fun hu => k429 p8 hu p9 p10 p11 p12)
    let p14 := fun hu => k219 a4 hu
    let p15 := of_not_ne (fun hu => k419 p13 hu p14)
    let p16 := fun hu => k296 p15 hu
    let p17 := of_not_ne (fun hu => k422 p9 hu p8 p11)
    let p18 := fun hu => k87 hu p9
    let p19 := of_not_ne (fun hu => k4 p18 p8 hu)
    let p20 := fun hu => k98 p19 hu
    let p21 := fun hu => k18 p13 hu
    let p22 := fun hu => k408 p17 p20 p21 hu a4
    let p23 := of_not_ne (fun hu => k55 p22 a2 hu)
    let p24 := fun hu => k287 p23 hu
    k64 a5 p16 p24
  have k432 : c 3 = 0 → c 16 ≠ 0 → c 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k105 a0 hu
    let p1 := fun hu => k391 hu
    let p2 := of_not_ne (fun hu => k74 p0 hu p1)
    let p3 := fun hu => k199 hu p2
    let p4 := fun hu => k99 a0 hu
    let p5 := of_not_ne (fun hu => k20 p4 a2 hu)
    let p6 := fun hu => k165 p5 hu
    k28 a1 p3 p6
  have k433 : c 18 ≠ 2 → c 16 = 2 → c 10 ≠ 1 → c 15 ≠ 0 → c 22 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k428 a1 a0 a2 hu)
    let p1 := fun hu => k117 p0 hu
    let p2 := fun hu => k10 p0 hu
    let p3 := fun hu => k327 hu p2 a3 a0
    k38 p1 a4 p3
  have k434 : c 16 = 2 → c 2 ≠ 1 → c 10 ≠ 1 → c 36 ≠ 1 → c 19 = 2 → c 22 ≠ 1 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k165 hu a0
    let p1 := of_not_ne (fun hu => k20 hu a2 p0)
    let p2 := fun hu => k160 p1 hu
    let p3 := fun hu => k221 a4 hu
    let p4 := fun hu => k410 hu p3 a5
    let p5 := of_not_ne (fun hu => k433 hu a0 a2 p4 a5)
    let p6 := fun hu => k156 hu a4
    let p7 := of_not_ne (fun hu => k426 p5 hu p4 p6)
    let p8 := fun hu => k186 hu p7
    let p9 := of_not_ne (fun hu => k24 p2 p8 hu)
    let p10 := fun hu => k92 hu p9
    let p11 := of_not_ne (fun hu => k4 hu a1 p10)
    let p12 := fun hu => k262 hu p7
    let p13 := fun hu => k212 a4 hu
    let p14 := of_not_ne (fun hu => k48 hu p12 p13)
    let p15 := fun hu => k244 hu p14
    let p16 := of_not_ne (fun hu => k361 p11 p8 p15 hu)
    let p17 := fun hu => k215 a4 hu
    let p18 := of_not_ne (fun hu => k413 p9 a1 hu p15 p17)
    let p19 := fun hu => k139 hu p18
    let p20 := fun hu => k137 hu a4
    let p21 := of_not_ne (fun hu => k16 hu p19 p20)
    let p22 := fun hu => k141 p21 hu
    let p23 := of_not_ne (fun hu => k55 p22 a3 hu)
    let p24 := fun hu => k284 p23 hu
    let p25 := of_not_ne (fun hu => k417 p16 hu p24 p15 a4)
    let p26 := fun hu => k287 p23 hu
    let p27 := of_not_ne (fun hu => k64 a6 hu p26)
    k296 p25 p27
  have k435 : c 2 ≠ 1 → c 10 ≠ 1 → c 36 ≠ 1 → c 19 = 2 → c 4 ≠ 2 → c 22 ≠ 1 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k221 a3 hu
    let p1 := fun hu => k410 hu p0 a5
    let p2 := fun hu => k431 hu a1 a2 p1 a3 a6
    let p3 := fun hu => k434 hu a0 a1 a2 a3 a5 a6
    let p4 := of_not_ne (fun hu => k28 p2 hu p3)
    let p5 := fun hu => k109 hu p4
    let p6 := of_not_ne (fun hu => k9 hu p5 a4)
    let p7 := fun hu => k117 p6 hu
    let p8 := of_not_ne (fun hu => k38 p7 a5 hu)
    let p9 := of_not_ne (fun hu => k327 p8 p5 p1 hu)
    let p10 := of_not_ne (fun hu => k352 p9 hu p5 p3)
    let p11 := fun hu => k160 p10 hu
    let p12 := fun hu => k156 hu a3
    let p13 := of_not_ne (fun hu => k426 p9 hu p1 p12)
    let p14 := fun hu => k186 hu p13
    let p15 := of_not_ne (fun hu => k24 p11 p14 hu)
    let p16 := fun hu => k92 hu p15
    let p17 := of_not_ne (fun hu => k4 hu a0 p16)
    let p18 := fun hu => k262 hu p13
    let p19 := fun hu => k212 a3 hu
    let p20 := of_not_ne (fun hu => k48 hu p18 p19)
    let p21 := fun hu => k244 hu p20
    let p22 := of_not_ne (fun hu => k361 p17 p14 p21 hu)
    let p23 := fun hu => k215 a3 hu
    let p24 := of_not_ne (fun hu => k413 p15 a0 hu p21 p23)
    let p25 := fun hu => k139 hu p24
    let p26 := fun hu => k137 hu a3
    let p27 := of_not_ne (fun hu => k16 hu p25 p26)
    let p28 := fun hu => k141 p27 hu
    let p29 := of_not_ne (fun hu => k55 p28 a2 hu)
    let p30 := fun hu => k284 p29 hu
    let p31 := of_not_ne (fun hu => k417 p22 hu p30 p21 a3)
    let p32 := fun hu => k287 p29 hu
    let p33 := of_not_ne (fun hu => k64 a6 hu p32)
    k296 p31 p33
  have k436 : c 46 = 2 → c 32 ≠ 0 → c 24 ≠ 0 → c 36 ≠ 1 → c 19 = 2 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k274 hu a0
    let p1 := of_not_ne (fun hu => k51 a1 hu p0)
    let p2 := fun hu => k139 hu p1
    let p3 := fun hu => k137 hu a4
    let p4 := of_not_ne (fun hu => k16 hu p2 p3)
    let p5 := fun hu => k141 p4 hu
    let p6 := of_not_ne (fun hu => k55 p5 a3 hu)
    let p7 := fun hu => k284 p6 hu
    let p8 := of_not_ne (fun hu => k417 a0 hu p7 a2 a4)
    let p9 := fun hu => k287 p6 hu
    let p10 := of_not_ne (fun hu => k64 a5 hu p9)
    k296 p8 p10
  have k437 : c 46 ≠ 2 → c 2 = 1 → c 36 ≠ 1 → c 19 = 2 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k97 a1 hu
    let p1 := fun hu => k94 a1 hu
    let p2 := fun hu => k415 a0 p0 p1 hu a3
    let p3 := of_not_ne (fun hu => k55 p2 a2 hu)
    let p4 := fun hu => k287 p3 hu
    let p5 := of_not_ne (fun hu => k64 a4 hu p4)
    let p6 := fun hu => k296 hu p5
    let p7 := fun hu => k219 a3 hu
    let p8 := fun hu => k419 hu p6 p7
    let p9 := fun hu => k284 p3 hu
    let p10 := fun hu => k79 hu a3
    k420 a1 p8 a0 p6 p9 p10
  have k438 : c 24 ≠ 0 → c 46 = 2 → c 24 ≠ 2 → c 36 ≠ 1 → c 19 = 2 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k43 a0 hu a2)
    let p1 := fun hu => k248 p0 hu
    let p2 := fun hu => k215 a4 hu
    let p3 := of_not_ne (fun hu => k50 hu p1 p2)
    let p4 := of_not_ne (fun hu => k436 a1 hu a0 a3 a4 a5)
    k266 p3 p4
  have k439 : c 10 ≠ 1 → c 36 ≠ 1 → c 19 = 2 → c 4 ≠ 2 → c 22 ≠ 1 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k221 a2 hu
    let p1 := fun hu => k410 hu p0 a4
    let p2 := fun hu => k431 hu a0 a1 p1 a2 a5
    let p3 := of_not_ne (fun hu => k435 hu a0 a1 a2 a3 a4 a5)
    let p4 := of_not_ne (fun hu => k437 hu p3 a1 a2 a5)
    let p5 := fun hu => k252 hu p4
    let p6 := of_not_ne (fun hu => k438 hu p4 p5 a1 a2 a5)
    let p7 := fun hu => k244 p6 hu
    let p8 := fun hu => k212 a2 hu
    let p9 := of_not_ne (fun hu => k48 p7 hu p8)
    let p10 := fun hu => k262 p9 hu
    let p11 := fun hu => k156 hu a2
    let p12 := fun hu => k426 hu p10 p1 p11
    let p13 := fun hu => k433 p12 hu a0 p1 a4
    let p14 := of_not_ne (fun hu => k28 p2 hu p13)
    let p15 := fun hu => k109 hu p14
    let p16 := of_not_ne (fun hu => k9 hu p15 a3)
    let p17 := fun hu => k327 hu p15 p1 p12
    let p18 := of_not_ne (fun hu => k38 hu a4 p17)
    k117 p16 p18
  have k440 : c 24 = 0 → c 18 ≠ 1 → c 14 ≠ 1 → c 15 ≠ 0 → c 29 ≠ 2 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k244 a0 hu
    let p1 := of_not_ne (fun hu => k48 p0 hu a4)
    let p2 := fun hu => k262 p1 hu
    let p3 := fun hu => k426 hu p2 a3 a5
    let p4 := of_not_ne (fun hu => k31 hu a1 p3)
    let p5 := fun hu => k182 hu a0
    let p6 := of_not_ne (fun hu => k24 p5 a2 hu)
    let p7 := fun hu => k187 p6 hu
    let p8 := of_not_ne (fun hu => k72 hu p2 p7)
    k203 p4 p8
  have k441 : c 46 = 2 → c 24 ≠ 0 → c 36 ≠ 1 → c 19 = 2 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k252 hu a0
    k438 a1 a0 p0 a2 a3 a4
  have k442 : c 36 = 2 → c 27 = 0 → c 39 ≠ 2 → c 0 ≠ 2 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k287 a0 hu
    let p1 := of_not_ne (fun hu => k64 a4 hu p0)
    let p2 := fun hu => k296 hu p1
    let p3 := fun hu => k419 hu p2 a2
    let p4 := fun hu => k258 a1 hu
    let p5 := fun hu => k46 a1 hu
    let p6 := fun hu => k418 hu p4 p5 a3
    let p7 := of_not_ne (fun hu => k17 p3 p6 hu)
    let p8 := fun hu => k149 p7 hu
    let p9 := of_not_ne (fun hu => k57 hu p2 p8)
    let p10 := of_not_ne (fun hu => k427 a1 hu p3 a3)
    let p11 := fun hu => k277 p10 hu
    let p12 := fun hu => k284 a0 hu
    let p13 := of_not_ne (fun hu => k62 hu p11 p12)
    k292 p9 p13
  have k443 : c 6 ≠ 2 → c 21 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k238 a1 hu
    let p1 := fun hu => k311 hu
    let p2 := fun hu => k127 hu a1
    let p3 := of_not_ne (fun hu => k13 p2 hu a0)
    let p4 := fun hu => k131 p3 hu
    let p5 := fun hu => k430 hu p4 a1
    let p6 := of_not_ne (fun hu => k385 a1 p5 a0 hu)
    let p7 := fun hu => k216 hu p6
    let p8 := of_not_ne (fun hu => k33 p1 p7 hu)
    let p9 := fun hu => k223 p8 hu
    let p10 := of_not_ne (fun hu => k69 p0 hu p9)
    let p11 := fun hu => k289 hu p10
    let p12 := fun hu => k125 p3 hu
    let p13 := of_not_ne (fun hu => k34 p5 p12 hu)
    let p14 := fun hu => k116 hu p13
    let p15 := fun hu => k235 a1 hu
    let p16 := of_not_ne (fun hu => k439 hu p11 p8 p14 p4 p15)
    let p17 := fun hu => k100 hu p16
    let p18 := fun hu => k161 p16 hu
    let p19 := fun hu => k167 p16 hu
    let p20 := fun hu => k221 p8 hu
    let p21 := fun hu => k410 hu p20 p4
    let p22 := fun hu => k212 p8 hu
    let p23 := fun hu => k156 hu p8
    let p24 := fun hu => k440 hu p19 p18 p21 p22 p23
    let p25 := fun hu => k441 hu p24 p11 p8 p15
    let p26 := fun hu => k361 hu p18 p24 p25
    let p27 := fun hu => k437 p25 hu p11 p8 p15
    let p28 := of_not_ne (fun hu => k4 p26 p27 hu)
    let p29 := fun hu => k89 p28 hu
    let p30 := of_not_ne (fun hu => k6 hu p17 p29)
    let p31 := fun hu => k207 p8 hu
    let p32 := of_not_ne (fun hu => k422 p30 hu p27 p31)
    let p33 := fun hu => k46 p32 hu
    let p34 := fun hu => k219 p8 hu
    let p35 := fun hu => k79 hu p8
    let p36 := fun hu => k442 hu p32 p34 p35 p15
    let p37 := of_not_ne (fun hu => k55 hu p11 p36)
    let p38 := of_not_ne (fun hu => k415 p25 hu p33 p37 p8)
    let p39 := fun hu => k280 hu p38
    let p40 := of_not_ne (fun hu => k408 p32 p25 hu p37 p8)
    let p41 := fun hu => k18 hu p40
    k427 p32 p39 p41 p35
  have k444 : c 3 = 0 → c 2 ≠ 1 → c 36 ≠ 1 → c 19 = 2 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k207 a3 hu
    let p1 := of_not_ne (fun hu => k422 a0 hu a1 p0)
    let p2 := fun hu => k87 hu a0
    let p3 := of_not_ne (fun hu => k4 p2 a1 hu)
    let p4 := fun hu => k98 p3 hu
    let p5 := fun hu => k46 p1 hu
    let p6 := fun hu => k219 a3 hu
    let p7 := fun hu => k79 hu a3
    let p8 := fun hu => k442 hu p1 p6 p7 a4
    let p9 := of_not_ne (fun hu => k55 hu a2 p8)
    let p10 := of_not_ne (fun hu => k415 p4 hu p5 p9 a3)
    let p11 := fun hu => k280 hu p10
    let p12 := of_not_ne (fun hu => k408 p1 p4 hu p9 a3)
    let p13 := fun hu => k18 hu p12
    k427 p1 p11 p13 p7
  have k445 : c 10 = 1 → c 18 ≠ 2 → c 16 ≠ 1 → c 4 ≠ 0 → c 36 ≠ 1 → c 19 = 2 → c 42 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k167 a0 hu
    let p1 := of_not_ne (fun hu => k31 hu p0 a1)
    let p2 := fun hu => k188 hu p1
    let p3 := of_not_ne (fun hu => k423 hu p2 a4 a2 a5 a3 a6)
    let p4 := fun hu => k161 a0 hu
    let p5 := fun hu => k212 a5 hu
    let p6 := fun hu => k156 hu a5
    k440 p3 p0 p4 p2 p5 p6
  have k446 : c 19 = 2 → c 21 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k232 a1 hu
    let p1 := fun hu => k217 a0 hu
    let p2 := of_not_ne (fun hu => k54 p0 hu p1)
    let p3 := fun hu => k230 hu p2
    let p4 := of_not_ne (fun hu => k443 hu a1)
    let p5 := fun hu => k126 p4 hu
    let p6 := of_not_ne (fun hu => k34 hu p3 p5)
    let p7 := fun hu => k226 p6 hu
    let p8 := fun hu => k210 a0 hu
    let p9 := of_not_ne (fun hu => k47 p7 hu p8)
    let p10 := fun hu => k196 hu p9
    let p11 := fun hu => k114 hu p6
    let p12 := of_not_ne (fun hu => k430 p6 hu a1)
    let p13 := fun hu => k118 hu p12
    let p14 := of_not_ne (fun hu => k9 p11 p13 hu)
    let p15 := fun hu => k110 p14 hu
    let p16 := of_not_ne (fun hu => k28 hu p10 p15)
    let p17 := fun hu => k113 p14 hu
    let p18 := fun hu => k238 a1 hu
    let p19 := fun hu => k223 a0 hu
    let p20 := of_not_ne (fun hu => k69 p18 hu p19)
    let p21 := fun hu => k289 hu p20
    let p22 := fun hu => k235 a1 hu
    let p23 := fun hu => k445 hu p17 p10 p11 p21 a0 p22
    let p24 := of_not_ne (fun hu => k425 p16 hu p23)
    let p25 := of_not_ne (fun hu => k444 p24 hu p21 a0 p22)
    let p26 := fun hu => k91 p25 hu
    let p27 := fun hu => k163 hu p16
    let p28 := of_not_ne (fun hu => k20 p27 p23 hu)
    let p29 := fun hu => k162 p28 hu
    let p30 := of_not_ne (fun hu => k24 hu p26 p29)
    let p31 := of_not_ne (fun hu => k437 hu p25 p21 a0 p22)
    let p32 := of_not_ne (fun hu => k441 p31 hu p21 a0 p22)
    k182 p30 p32
  have k447 : c 18 ≠ 2 → c 10 = 0 → c 10 ≠ 1 → c 21 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k443 hu a3)
    let p1 := fun hu => k132 p0 hu
    let p2 := fun hu => k166 a1 hu
    let p3 := of_not_ne (fun hu => k31 p2 hu a0)
    let p4 := fun hu => k112 hu p3
    let p5 := fun hu => k311 hu
    let p6 := fun hu => k446 hu a3
    let p7 := of_not_ne (fun hu => k33 p5 hu p6)
    let p8 := of_not_ne (fun hu => k395 a1 hu p1 a0 p4 p7 a3)
    let p9 := fun hu => k99 hu a1
    let p10 := fun hu => k392 hu p1 a0 a2 p4 p7 a3
    let p11 := of_not_ne (fun hu => k6 p9 hu p10)
    k88 p8 p11
  have k448 : c 18 = 2 → c 21 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k446 hu a1
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k404 p2 hu a1
    let p4 := of_not_ne (fun hu => k443 hu a1)
    let p5 := fun hu => k126 p4 hu
    let p6 := of_not_ne (fun hu => k34 p3 hu p5)
    let p7 := fun hu => k115 hu p6
    let p8 := fun hu => k113 hu a0
    let p9 := of_not_ne (fun hu => k9 hu p7 p8)
    let p10 := fun hu => k132 p4 hu
    let p11 := fun hu => k220 p2 hu
    let p12 := fun hu => k370 hu p10 p11
    let p13 := fun hu => k190 hu a0
    let p14 := of_not_ne (fun hu => k26 p12 hu p13)
    let p15 := fun hu => k192 p14 hu
    let p16 := of_not_ne (fun hu => k38 hu p15 p10)
    k117 p9 p16
  have k449 : c 24 = 0 → c 21 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k446 hu a1
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k224 p2 hu
    let p4 := fun hu => k391 hu
    let p5 := of_not_ne (fun hu => k74 hu p3 p4)
    let p6 := fun hu => k198 hu p5
    let p7 := of_not_ne (fun hu => k443 hu a1)
    let p8 := fun hu => k132 p7 hu
    let p9 := fun hu => k220 p2 hu
    let p10 := fun hu => k370 hu p8 p9
    let p11 := fun hu => k448 hu a1
    let p12 := fun hu => k155 hu p2
    let p13 := fun hu => k398 hu p10 p11 p12
    let p14 := fun hu => k211 p2 hu
    let p15 := of_not_ne (fun hu => k401 a0 p13 hu p14)
    let p16 := fun hu => k187 p15 hu
    let p17 := of_not_ne (fun hu => k72 p13 hu p16)
    let p18 := fun hu => k204 hu p17
    let p19 := of_not_ne (fun hu => k31 hu p18 p11)
    let p20 := fun hu => k166 hu p19
    let p21 := fun hu => k162 hu p15
    let p22 := of_not_ne (fun hu => k20 p20 hu p21)
    let p23 := fun hu => k164 p22 hu
    let p24 := fun hu => k111 hu p19
    let p25 := fun hu => k404 p2 hu a1
    let p26 := fun hu => k126 p7 hu
    let p27 := of_not_ne (fun hu => k34 p25 hu p26)
    let p28 := fun hu => k115 hu p27
    let p29 := of_not_ne (fun hu => k9 p24 p28 hu)
    let p30 := fun hu => k110 p29 hu
    k28 p6 p23 p30
  have k450 : c 10 ≠ 1 → c 21 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k449 hu a1
    let p1 := fun hu => k448 hu a1
    let p2 := fun hu => k447 p1 hu a0 a1
    let p3 := of_not_ne (fun hu => k20 p2 a0 hu)
    let p4 := fun hu => k162 p3 hu
    let p5 := fun hu => k311 hu
    let p6 := fun hu => k446 hu a1
    let p7 := of_not_ne (fun hu => k33 p5 hu p6)
    let p8 := fun hu => k224 p7 hu
    let p9 := fun hu => k391 hu
    let p10 := of_not_ne (fun hu => k74 hu p8 p9)
    let p11 := fun hu => k105 hu p10
    let p12 := fun hu => k101 hu p3
    let p13 := of_not_ne (fun hu => k6 p11 hu p12)
    let p14 := fun hu => k88 hu p13
    let p15 := fun hu => k238 a1 hu
    let p16 := fun hu => k222 p7 hu
    let p17 := of_not_ne (fun hu => k69 p15 p16 hu)
    let p18 := fun hu => k290 hu p17
    let p19 := fun hu => k400 p0 hu p4 p14 p18 p7
    let p20 := fun hu => k403 hu p0 p4 p14
    let p21 := fun hu => k336 hu p18 p20 p0 p7
    let p22 := fun hu => k214 p7 hu
    let p23 := fun hu => k347 hu p21 p0 p20 p22
    let p24 := fun hu => k235 a1 hu
    let p25 := fun hu => k127 hu a1
    let p26 := of_not_ne (fun hu => k443 hu a1)
    let p27 := fun hu => k132 p26 hu
    let p28 := fun hu => k404 p7 hu a1
    let p29 := fun hu => k126 p26 hu
    let p30 := of_not_ne (fun hu => k34 p28 hu p29)
    let p31 := fun hu => k115 hu p30
    let p32 := fun hu => k342 hu p24 p25 p27 p31 p20 p0 p7
    let p33 := fun hu => k218 p7 hu
    k394 p19 p23 p32 p21 p33
  have k451 : c 21 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k450 hu a0)
    let p1 := fun hu => k167 p0 hu
    let p2 := fun hu => k448 hu a0
    let p3 := of_not_ne (fun hu => k31 hu p1 p2)
    let p4 := fun hu => k111 hu p3
    let p5 := fun hu => k311 hu
    let p6 := fun hu => k446 hu a0
    let p7 := of_not_ne (fun hu => k33 p5 hu p6)
    let p8 := fun hu => k404 p7 hu a0
    let p9 := of_not_ne (fun hu => k443 hu a0)
    let p10 := fun hu => k126 p9 hu
    let p11 := of_not_ne (fun hu => k34 p8 hu p10)
    let p12 := fun hu => k115 hu p11
    let p13 := of_not_ne (fun hu => k9 p4 p12 hu)
    let p14 := fun hu => k224 p7 hu
    let p15 := fun hu => k391 hu
    let p16 := of_not_ne (fun hu => k74 hu p14 p15)
    let p17 := fun hu => k198 hu p16
    let p18 := fun hu => k164 p0 hu
    let p19 := of_not_ne (fun hu => k28 p17 p18 hu)
    k110 p13 p19
  have k452 : c 42 ≠ 0 → c 4 = 2 → c 18 ≠ 2 → c 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k451 hu
    let p1 := fun hu => k164 a3 hu
    let p2 := fun hu => k11 hu a1
    let p3 := fun hu => k311 hu
    let p4 := fun hu => k110 a1 hu
    let p5 := of_not_ne (fun hu => k28 hu p1 p4)
    let p6 := fun hu => k198 p5 hu
    let p7 := fun hu => k391 hu
    let p8 := of_not_ne (fun hu => k74 p6 hu p7)
    let p9 := fun hu => k224 hu p8
    let p10 := of_not_ne (fun hu => k33 p3 p9 hu)
    let p11 := of_not_ne (fun hu => k445 a3 a2 p1 p2 hu p10 a0)
    let p12 := fun hu => k286 p11 hu
    let p13 := of_not_ne (fun hu => k64 a0 p12 hu)
    let p14 := fun hu => k237 hu p13
    let p15 := of_not_ne (fun hu => k37 p0 hu p14)
    let p16 := fun hu => k195 p5 hu
    let p17 := fun hu => k210 p10 hu
    let p18 := of_not_ne (fun hu => k47 p16 hu p17)
    let p19 := fun hu => k227 hu p18
    let p20 := fun hu => k116 a1 hu
    let p21 := of_not_ne (fun hu => k34 hu p19 p20)
    let p22 := fun hu => k229 p21 hu
    let p23 := fun hu => k217 p10 hu
    let p24 := of_not_ne (fun hu => k54 p22 hu p23)
    k233 p15 p24
  have k453 : c 4 = 2 → c 18 ≠ 2 → c 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k100 hu a2
    let p1 := fun hu => k167 a2 hu
    let p2 := of_not_ne (fun hu => k31 hu p1 a1)
    let p3 := fun hu => k203 p2 hu
    let p4 := fun hu => k325 hu
    let p5 := of_not_ne (fun hu => k452 hu a0 a1 a2)
    let p6 := fun hu => k253 hu p5
    let p7 := fun hu => k164 a2 hu
    let p8 := fun hu => k110 a0 hu
    let p9 := of_not_ne (fun hu => k28 hu p7 p8)
    let p10 := fun hu => k195 p9 hu
    let p11 := fun hu => k311 hu
    let p12 := fun hu => k198 p9 hu
    let p13 := fun hu => k391 hu
    let p14 := of_not_ne (fun hu => k74 p12 hu p13)
    let p15 := fun hu => k224 hu p14
    let p16 := of_not_ne (fun hu => k33 p11 p15 hu)
    let p17 := fun hu => k210 p16 hu
    let p18 := of_not_ne (fun hu => k47 p10 hu p17)
    let p19 := fun hu => k227 hu p18
    let p20 := fun hu => k116 a0 hu
    let p21 := of_not_ne (fun hu => k34 hu p19 p20)
    let p22 := fun hu => k124 hu p21
    let p23 := fun hu => k451 hu
    let p24 := fun hu => k229 p21 hu
    let p25 := fun hu => k217 p16 hu
    let p26 := of_not_ne (fun hu => k54 p24 hu p25)
    let p27 := fun hu => k233 hu p26
    let p28 := of_not_ne (fun hu => k37 p23 p27 hu)
    let p29 := fun hu => k129 hu p28
    let p30 := of_not_ne (fun hu => k13 p22 hu p29)
    let p31 := fun hu => k134 p30 hu
    let p32 := of_not_ne (fun hu => k44 p6 p31 hu)
    let p33 := fun hu => k177 hu p32
    let p34 := of_not_ne (fun hu => k23 p4 hu p33)
    let p35 := fun hu => k178 p34 hu
    let p36 := fun hu => k295 hu p5
    let p37 := of_not_ne (fun hu => k57 p36 p35 hu)
    let p38 := fun hu => k294 p37 hu
    let p39 := fun hu => k161 a2 hu
    let p40 := fun hu => k188 hu p2
    let p41 := fun hu => k212 p16 hu
    let p42 := fun hu => k156 hu p16
    let p43 := fun hu => k440 hu p1 p39 p40 p41 p42
    let p44 := fun hu => k417 hu p35 p38 p43 p16
    let p45 := fun hu => k219 p16 hu
    let p46 := fun hu => k419 hu p35 p45
    let p47 := fun hu => k79 hu p16
    let p48 := fun hu => k420 hu p46 p44 p35 p38 p47
    let p49 := fun hu => k11 hu a0
    let p50 := fun hu => k407 hu p3 p44 p48 p43 p7 p49
    let p51 := of_not_ne (fun hu => k6 hu p0 p50)
    let p52 := fun hu => k149 hu p37
    let p53 := of_not_ne (fun hu => k17 p46 hu p52)
    let p54 := fun hu => k145 p53 hu
    let p55 := fun hu => k427 hu p54 p46 p47
    let p56 := fun hu => k207 p16 hu
    k422 p51 p55 p48 p56
  have k454 : c 6 = 2 → c 35 ≠ 2 → c 20 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k126 a0 hu
    let p1 := of_not_ne (fun hu => k34 hu a2 p0)
    let p2 := fun hu => k229 p1 hu
    let p3 := fun hu => k451 hu
    let p4 := fun hu => k129 a0 hu
    let p5 := of_not_ne (fun hu => k37 p3 hu p4)
    let p6 := fun hu => k233 p5 hu
    k54 p2 p6 a1
  have k455 : c 25 = 1 → c 6 ≠ 2 → c 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k134 hu a0
    let p1 := of_not_ne (fun hu => k13 hu p0 a1)
    let p2 := fun hu => k130 p1 hu
    let p3 := fun hu => k324 hu
    let p4 := fun hu => k171 hu a0
    let p5 := of_not_ne (fun hu => k21 p3 p4 hu)
    let p6 := fun hu => k170 p5 hu
    k38 p2 a2 p6
  have k456 : c 19 = 2 → c 42 = 0 → c 18 ≠ 2 → c 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k100 hu a3
    let p1 := fun hu => k167 a3 hu
    let p2 := of_not_ne (fun hu => k31 hu p1 a2)
    let p3 := fun hu => k203 p2 hu
    let p4 := fun hu => k325 hu
    let p5 := fun hu => k253 hu a1
    let p6 := fun hu => k217 a0 hu
    let p7 := fun hu => k111 hu p2
    let p8 := fun hu => k453 hu a2 a3
    let p9 := of_not_ne (fun hu => k9 p7 hu p8)
    let p10 := fun hu => k115 p9 hu
    let p11 := fun hu => k454 hu p6 p10
    let p12 := fun hu => k118 p9 hu
    let p13 := fun hu => k455 hu p11 p12
    let p14 := of_not_ne (fun hu => k44 p5 p13 hu)
    let p15 := fun hu => k177 hu p14
    let p16 := of_not_ne (fun hu => k23 p4 hu p15)
    let p17 := fun hu => k178 p16 hu
    let p18 := fun hu => k295 hu a1
    let p19 := of_not_ne (fun hu => k57 p18 p17 hu)
    let p20 := fun hu => k294 p19 hu
    let p21 := fun hu => k161 a3 hu
    let p22 := fun hu => k188 hu p2
    let p23 := fun hu => k212 a0 hu
    let p24 := fun hu => k156 hu a0
    let p25 := fun hu => k440 hu p1 p21 p22 p23 p24
    let p26 := fun hu => k417 hu p17 p20 p25 a0
    let p27 := fun hu => k219 a0 hu
    let p28 := fun hu => k419 hu p17 p27
    let p29 := fun hu => k79 hu a0
    let p30 := fun hu => k420 hu p28 p26 p17 p20 p29
    let p31 := fun hu => k164 a3 hu
    let p32 := fun hu => k407 hu p3 p26 p30 p25 p31 p7
    let p33 := of_not_ne (fun hu => k6 hu p0 p32)
    let p34 := fun hu => k149 hu p19
    let p35 := of_not_ne (fun hu => k17 p28 hu p34)
    let p36 := fun hu => k145 p35 hu
    let p37 := fun hu => k427 hu p36 p28 p29
    let p38 := fun hu => k207 a0 hu
    k422 p33 p37 p30 p38
  have k457 : c 46 = 2 → c 34 ≠ 1 → c 41 ≠ 2 → c 25 ≠ 1 → c 45 ≠ 1 → c 7 ≠ 1 → c 42 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k451 hu
    let p1 := fun hu => k281 hu a0
    let p2 := of_not_ne (fun hu => k52 hu a1 p1)
    let p3 := fun hu => k276 p2 hu
    let p4 := of_not_ne (fun hu => k377 a6 a3 p0 hu p3 a4)
    let p5 := fun hu => k143 hu p4
    let p6 := of_not_ne (fun hu => k16 hu a5 p5)
    let p7 := of_not_ne (fun hu => k62 p3 hu a2)
    let p8 := fun hu => k270 hu p7
    let p9 := fun hu => k274 hu a0
    let p10 := of_not_ne (fun hu => k51 hu p8 p9)
    k138 p6 p10
  have k458 : c 2 = 1 → c 46 ≠ 2 → c 34 ≠ 1 → c 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k97 a0 hu
    let p1 := of_not_ne (fun hu => k70 hu p0 a1)
    let p2 := fun hu => k279 hu p1
    let p3 := fun hu => k94 a0 hu
    let p4 := of_not_ne (fun hu => k45 a3 p3 hu)
    let p5 := fun hu => k260 p4 hu
    k52 p2 a2 p5
  have k459 : c 42 = 0 → c 18 ≠ 2 → c 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k295 hu a0
    let p1 := fun hu => k325 hu
    let p2 := fun hu => k253 hu a0
    let p3 := fun hu => k311 hu
    let p4 := fun hu => k456 hu a0 a1 a2
    let p5 := of_not_ne (fun hu => k33 p3 hu p4)
    let p6 := fun hu => k209 p5 hu
    let p7 := fun hu => k224 p5 hu
    let p8 := fun hu => k391 hu
    let p9 := of_not_ne (fun hu => k74 hu p7 p8)
    let p10 := fun hu => k198 hu p9
    let p11 := fun hu => k164 a2 hu
    let p12 := of_not_ne (fun hu => k28 p10 p11 hu)
    let p13 := fun hu => k197 p12 hu
    let p14 := of_not_ne (fun hu => k47 hu p6 p13)
    let p15 := fun hu => k226 hu p14
    let p16 := fun hu => k167 a2 hu
    let p17 := of_not_ne (fun hu => k31 hu p16 a1)
    let p18 := fun hu => k111 hu p17
    let p19 := fun hu => k453 hu a1 a2
    let p20 := of_not_ne (fun hu => k9 p18 hu p19)
    let p21 := fun hu => k115 p20 hu
    let p22 := of_not_ne (fun hu => k34 p15 p21 hu)
    let p23 := fun hu => k126 hu p22
    let p24 := fun hu => k118 p20 hu
    let p25 := fun hu => k455 hu p23 p24
    let p26 := of_not_ne (fun hu => k44 p2 p25 hu)
    let p27 := fun hu => k177 hu p26
    let p28 := of_not_ne (fun hu => k23 p1 hu p27)
    let p29 := fun hu => k178 p28 hu
    let p30 := of_not_ne (fun hu => k57 p0 p29 hu)
    let p31 := fun hu => k149 hu p30
    let p32 := fun hu => k206 p5 hu
    let p33 := fun hu => k105 hu p9
    let p34 := fun hu => k100 hu a2
    let p35 := of_not_ne (fun hu => k6 p33 p34 hu)
    let p36 := fun hu => k104 p35 hu
    let p37 := of_not_ne (fun hu => k42 hu p32 p36)
    let p38 := fun hu => k241 p37 hu
    let p39 := fun hu => k78 hu p5
    let p40 := fun hu => k388 hu p31 p38 p39
    let p41 := fun hu => k294 p30 hu
    let p42 := fun hu => k222 p5 hu
    let p43 := fun hu => k136 hu p5
    let p44 := fun hu => k66 a0 hu
    let p45 := fun hu => k457 hu p40 p41 p25 p42 p43 p44
    let p46 := fun hu => k458 hu p45 p40 p38
    let p47 := fun hu => k89 hu p35
    let p48 := of_not_ne (fun hu => k4 hu p46 p47)
    let p49 := fun hu => k96 p48 hu
    let p50 := of_not_ne (fun hu => k70 p49 hu p45)
    let p51 := fun hu => k273 hu p50
    let p52 := fun hu => k161 a2 hu
    let p53 := of_not_ne (fun hu => k361 p48 p52 hu p45)
    let p54 := fun hu => k247 p53 hu
    let p55 := fun hu => k214 p5 hu
    let p56 := of_not_ne (fun hu => k50 p54 p55 hu)
    let p57 := fun hu => k268 p56 hu
    let p58 := of_not_ne (fun hu => k51 hu p51 p57)
    let p59 := fun hu => k138 hu p58
    let p60 := of_not_ne (fun hu => k16 p59 p43 hu)
    let p61 := fun hu => k235 hu a0
    let p62 := fun hu => k269 p58 hu
    let p63 := of_not_ne (fun hu => k377 p44 p25 p61 hu p62 p42)
    k143 p60 p63
  have k460 : c 42 = 2 → c 6 ≠ 2 → c 25 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k255 hu a0
    let p1 := of_not_ne (fun hu => k44 hu a2 p0)
    let p2 := fun hu => k133 hu p1
    let p3 := fun hu => k443 a1 hu
    let p4 := fun hu => k237 hu a0
    let p5 := of_not_ne (fun hu => k37 p3 hu p4)
    let p6 := fun hu => k128 hu p5
    k13 p2 p6 a1
  have k461 : c 24 = 0 → c 25 ≠ 1 → c 18 ≠ 2 → c 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k250 a0 hu
    let p1 := fun hu => k311 hu
    let p2 := fun hu => k244 a0 hu
    let p3 := fun hu => k167 a3 hu
    let p4 := of_not_ne (fun hu => k31 hu p3 a2)
    let p5 := fun hu => k203 p4 hu
    let p6 := fun hu => k182 hu a0
    let p7 := fun hu => k161 a3 hu
    let p8 := of_not_ne (fun hu => k24 p6 p7 hu)
    let p9 := fun hu => k187 p8 hu
    let p10 := of_not_ne (fun hu => k72 p5 hu p9)
    let p11 := fun hu => k262 hu p10
    let p12 := of_not_ne (fun hu => k48 p2 p11 hu)
    let p13 := fun hu => k212 hu p12
    let p14 := of_not_ne (fun hu => k33 p1 hu p13)
    let p15 := fun hu => k136 hu p14
    let p16 := fun hu => k449 a0 hu
    let p17 := fun hu => k209 p14 hu
    let p18 := fun hu => k224 p14 hu
    let p19 := fun hu => k391 hu
    let p20 := of_not_ne (fun hu => k74 hu p18 p19)
    let p21 := fun hu => k198 hu p20
    let p22 := fun hu => k164 a3 hu
    let p23 := of_not_ne (fun hu => k28 p21 p22 hu)
    let p24 := fun hu => k197 p23 hu
    let p25 := of_not_ne (fun hu => k47 hu p17 p24)
    let p26 := fun hu => k226 hu p25
    let p27 := fun hu => k111 hu p4
    let p28 := fun hu => k453 hu a2 a3
    let p29 := of_not_ne (fun hu => k9 p27 hu p28)
    let p30 := fun hu => k115 p29 hu
    let p31 := of_not_ne (fun hu => k34 p26 p30 hu)
    let p32 := fun hu => k126 hu p31
    let p33 := fun hu => k460 hu p32 a1
    let p34 := fun hu => k222 p14 hu
    let p35 := fun hu => k367 hu p16 p33 p34
    let p36 := fun hu => k459 hu a2 a3
    let p37 := of_not_ne (fun hu => k64 p36 hu p33)
    let p38 := fun hu => k286 hu p37
    let p39 := of_not_ne (fun hu => k55 p35 p38 hu)
    let p40 := fun hu => k143 hu p39
    let p41 := of_not_ne (fun hu => k16 hu p15 p40)
    let p42 := fun hu => k138 p41 hu
    let p43 := fun hu => k247 a0 hu
    let p44 := fun hu => k214 p14 hu
    let p45 := of_not_ne (fun hu => k50 p43 p44 hu)
    let p46 := fun hu => k268 p45 hu
    let p47 := of_not_ne (fun hu => k51 p42 hu p46)
    let p48 := fun hu => k273 p47 hu
    let p49 := of_not_ne (fun hu => k70 p0 p48 hu)
    let p50 := fun hu => k284 p39 hu
    let p51 := of_not_ne (fun hu => k457 p49 hu p50 a1 p34 p15 p33)
    let p52 := fun hu => k270 p47 hu
    let p53 := of_not_ne (fun hu => k62 hu p52 p50)
    let p54 := fun hu => k292 hu p53
    let p55 := fun hu => k296 hu p37
    let p56 := of_not_ne (fun hu => k57 p54 p55 hu)
    let p57 := fun hu => k149 hu p56
    let p58 := fun hu => k206 p14 hu
    let p59 := fun hu => k105 hu p20
    let p60 := fun hu => k100 hu a3
    let p61 := of_not_ne (fun hu => k6 p59 p60 hu)
    let p62 := fun hu => k104 p61 hu
    let p63 := of_not_ne (fun hu => k42 hu p58 p62)
    let p64 := fun hu => k241 p63 hu
    let p65 := fun hu => k78 hu p14
    k388 p51 p57 p64 p65
  have k462 : c 34 ≠ 1 → c 27 ≠ 0 → c 3 = 2 → c 41 ≠ 2 → c 45 ≠ 1 → c 7 ≠ 1 → c 42 ≠ 2 → c 24 ≠ 0 → c 25 ≠ 1 → c 18 = 0 → c 16 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k457 hu a0 a3 a8 a4 a5 a6
    let p1 := fun hu => k458 hu p0 a0 a1
    let p2 := fun hu => k89 hu a2
    let p3 := of_not_ne (fun hu => k4 hu p1 p2)
    let p4 := fun hu => k166 hu a9
    let p5 := fun hu => k101 a2 hu
    let p6 := of_not_ne (fun hu => k20 p4 hu p5)
    let p7 := fun hu => k161 p6 hu
    k361 p3 p7 a7 p0
  have k463 : c 42 ≠ 2 → c 25 ≠ 1 → c 18 ≠ 2 → c 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k461 hu a1 a2 a3
    let p2 := fun hu => k167 a3 hu
    let p3 := of_not_ne (fun hu => k31 hu p2 a2)
    let p4 := fun hu => k188 hu p3
    let p5 := fun hu => k459 hu a2 a3
    let p6 := of_not_ne (fun hu => k64 p5 hu a0)
    let p7 := fun hu => k286 hu p6
    let p8 := fun hu => k164 a3 hu
    let p9 := fun hu => k111 hu p3
    let p10 := fun hu => k423 p1 p4 p7 p8 hu p9 p5
    let p11 := of_not_ne (fun hu => k33 p0 hu p10)
    let p12 := fun hu => k206 p11 hu
    let p13 := fun hu => k224 p11 hu
    let p14 := fun hu => k391 hu
    let p15 := of_not_ne (fun hu => k74 hu p13 p14)
    let p16 := fun hu => k105 hu p15
    let p17 := fun hu => k100 hu a3
    let p18 := of_not_ne (fun hu => k6 p16 p17 hu)
    let p19 := fun hu => k104 p18 hu
    let p20 := of_not_ne (fun hu => k42 hu p12 p19)
    let p21 := fun hu => k241 p20 hu
    let p22 := fun hu => k451 hu
    let p23 := fun hu => k222 p11 hu
    let p24 := fun hu => k367 hu p22 a0 p23
    let p25 := of_not_ne (fun hu => k55 p24 p7 hu)
    let p26 := fun hu => k284 p25 hu
    let p27 := fun hu => k136 hu p11
    let p28 := of_not_ne (fun hu => k462 hu p21 p18 p26 p23 p27 a0 p1 a1 p3 p8)
    let p29 := fun hu => k277 p28 hu
    let p30 := of_not_ne (fun hu => k62 hu p29 p26)
    let p31 := fun hu => k292 hu p30
    let p32 := fun hu => k296 hu p6
    let p33 := fun hu => k78 hu p11
    let p34 := of_not_ne (fun hu => k388 p28 hu p21 p33)
    let p35 := fun hu => k149 p34 hu
    k57 p31 p32 p35
  have k464 : c 6 = 2 → c 20 ≠ 1 → c 16 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := of_not_ne (fun hu => k454 a0 hu a1)
    let p2 := fun hu => k217 hu p1
    let p3 := of_not_ne (fun hu => k33 p0 hu p2)
    let p4 := fun hu => k224 p3 hu
    let p5 := fun hu => k391 hu
    let p6 := of_not_ne (fun hu => k74 hu p4 p5)
    let p7 := fun hu => k198 hu p6
    let p8 := fun hu => k126 a0 hu
    let p9 := of_not_ne (fun hu => k34 hu a1 p8)
    let p10 := fun hu => k226 p9 hu
    let p11 := fun hu => k209 p3 hu
    let p12 := of_not_ne (fun hu => k47 p10 p11 hu)
    let p13 := fun hu => k197 hu p12
    k28 p7 a2 p13
  have k465 : c 18 ≠ 2 → c 10 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k167 a1 hu
    let p1 := of_not_ne (fun hu => k31 hu p0 a0)
    let p2 := fun hu => k111 hu p1
    let p3 := fun hu => k453 hu a0 a1
    let p4 := of_not_ne (fun hu => k9 p2 hu p3)
    let p5 := fun hu => k115 p4 hu
    let p6 := fun hu => k164 a1 hu
    let p7 := fun hu => k464 hu p5 p6
    let p8 := fun hu => k118 p4 hu
    let p9 := fun hu => k455 hu p7 p8
    let p10 := fun hu => k460 hu p7 p9
    k463 p10 p9 a0 a1
  have k466 : c 36 ≠ 2 → c 27 ≠ 0 → c 2 ≠ 2 → c 45 ≠ 1 → c 31 ≠ 1 → c 7 ≠ 1 → c 0 ≠ 1 → c 42 ≠ 2 → c 25 ≠ 1 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k451 hu
    let p1 := of_not_ne (fun hu => k377 a7 a8 p0 a0 hu a3)
    let p2 := fun hu => k292 hu p1
    let p3 := fun hu => k325 hu
    let p4 := fun hu => k367 hu p0 a7 a3
    let p5 := of_not_ne (fun hu => k55 p4 hu a0)
    let p6 := fun hu => k286 p5 hu
    let p7 := of_not_ne (fun hu => k64 hu p6 a7)
    let p8 := fun hu => k253 hu p7
    let p9 := of_not_ne (fun hu => k44 p8 a8 hu)
    let p10 := fun hu => k177 hu p9
    let p11 := of_not_ne (fun hu => k23 p3 hu p10)
    let p12 := fun hu => k178 p11 hu
    let p13 := of_not_ne (fun hu => k57 p2 p12 hu)
    let p14 := fun hu => k149 hu p13
    let p15 := fun hu => k388 hu p14 a1 a6
    let p16 := fun hu => k63 p1 hu
    let p17 := fun hu => k457 hu p15 p16 a8 a3 a5 a7
    let p18 := fun hu => k458 hu p17 p15 a1
    let p19 := of_not_ne (fun hu => k4 hu p18 a2)
    let p20 := of_not_ne (fun hu => k361 p19 a9 hu p17)
    let p21 := fun hu => k247 p20 hu
    let p22 := of_not_ne (fun hu => k50 p21 a4 hu)
    let p23 := fun hu => k269 hu p1
    let p24 := fun hu => k96 p19 hu
    let p25 := of_not_ne (fun hu => k70 p24 hu p17)
    let p26 := fun hu => k273 hu p25
    let p27 := of_not_ne (fun hu => k51 p23 p26 hu)
    k268 p22 p27
  have k467 : c 38 = 1 → c 42 ≠ 2 → c 25 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k296 a0 hu
    let p1 := of_not_ne (fun hu => k64 hu p0 a1)
    let p2 := fun hu => k253 hu p1
    let p3 := fun hu => k325 hu
    let p4 := fun hu => k178 hu a0
    let p5 := of_not_ne (fun hu => k23 p3 p4 hu)
    let p6 := fun hu => k177 p5 hu
    k44 p2 a2 p6
  have k468 : c 41 = 1 → c 32 ≠ 0 → c 41 ≠ 2 → c 27 ≠ 0 → c 2 ≠ 2 → c 45 ≠ 1 → c 31 ≠ 1 → c 7 ≠ 1 → c 42 ≠ 2 → c 25 ≠ 1 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k277 hu a0
    let p1 := fun hu => k457 hu p0 a2 a9 a5 a7 a8
    let p2 := fun hu => k458 hu p1 p0 a3
    let p3 := of_not_ne (fun hu => k4 hu p2 a4)
    let p4 := of_not_ne (fun hu => k361 p3 a10 hu p1)
    let p5 := fun hu => k270 hu a0
    let p6 := of_not_ne (fun hu => k51 a1 p5 hu)
    let p7 := fun hu => k268 hu p6
    let p8 := of_not_ne (fun hu => k50 hu a6 p7)
    k247 p4 p8
  have k469 : c 19 = 1 → c 42 ≠ 2 → c 25 ≠ 1 → c 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k136 hu a0
    let p1 := fun hu => k206 a0 hu
    let p2 := fun hu => k224 a0 hu
    let p3 := fun hu => k391 hu
    let p4 := of_not_ne (fun hu => k74 hu p2 p3)
    let p5 := fun hu => k105 hu p4
    let p6 := fun hu => k100 hu a3
    let p7 := of_not_ne (fun hu => k6 p5 p6 hu)
    let p8 := fun hu => k104 p7 hu
    let p9 := of_not_ne (fun hu => k42 hu p1 p8)
    let p10 := fun hu => k241 p9 hu
    let p11 := fun hu => k89 hu p7
    let p12 := fun hu => k222 a0 hu
    let p13 := fun hu => k214 a0 hu
    let p14 := fun hu => k78 hu a0
    let p15 := fun hu => k161 a3 hu
    let p16 := of_not_ne (fun hu => k466 hu p10 p11 p12 p13 p0 p14 a1 a2 p15)
    let p17 := fun hu => k143 hu p16
    let p18 := of_not_ne (fun hu => k16 hu p0 p17)
    let p19 := fun hu => k138 p18 hu
    let p20 := fun hu => k284 p16 hu
    let p21 := fun hu => k468 hu p19 p20 p10 p11 p12 p13 p0 a1 a2 p15
    let p22 := of_not_ne (fun hu => k62 hu p21 p20)
    let p23 := fun hu => k292 hu p22
    let p24 := fun hu => k467 hu a1 a2
    let p25 := of_not_ne (fun hu => k57 p23 p24 hu)
    let p26 := fun hu => k149 hu p25
    let p27 := fun hu => k388 hu p26 p10 p14
    let p28 := fun hu => k457 hu p27 p20 a2 p12 p0 a1
    let p29 := fun hu => k458 hu p28 p27 p10
    let p30 := of_not_ne (fun hu => k4 hu p29 p11)
    let p31 := of_not_ne (fun hu => k361 p30 p15 hu p28)
    let p32 := fun hu => k247 p31 hu
    let p33 := of_not_ne (fun hu => k50 p32 p13 hu)
    let p34 := fun hu => k96 p30 hu
    let p35 := of_not_ne (fun hu => k70 p34 hu p28)
    let p36 := fun hu => k273 hu p35
    let p37 := of_not_ne (fun hu => k51 p19 p36 hu)
    k268 p33 p37
  have k470 : c 41 = 2 → c 24 ≠ 0 → c 42 ≠ 2 → c 25 ≠ 1 → c 10 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k161 a4 hu
    let p1 := fun hu => k63 hu a0
    let p2 := fun hu => k368 hu a3 a2 p1
    let p3 := fun hu => k311 hu
    let p4 := fun hu => k469 hu a2 a3 a4
    let p5 := of_not_ne (fun hu => k33 p3 p4 hu)
    let p6 := fun hu => k284 hu a0
    let p7 := of_not_ne (fun hu => k55 hu p2 p6)
    let p8 := fun hu => k285 p7 hu
    let p9 := fun hu => k441 hu a1 p2 p5 p8
    let p10 := fun hu => k361 hu p0 a1 p9
    let p11 := fun hu => k437 p9 hu p2 p5 p8
    let p12 := of_not_ne (fun hu => k4 p10 p11 hu)
    let p13 := fun hu => k444 hu p11 p2 p5 p8
    let p14 := fun hu => k100 hu a4
    let p15 := of_not_ne (fun hu => k6 p13 p14 hu)
    k89 p12 p15
  have k471 : c 24 ≠ 0 → c 42 ≠ 2 → c 25 ≠ 1 → c 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k100 hu a3
    let p1 := fun hu => k161 a3 hu
    let p2 := fun hu => k467 hu a1 a2
    let p3 := fun hu => k470 hu a0 a1 a2 a3
    let p4 := fun hu => k311 hu
    let p5 := fun hu => k469 hu a1 a2 a3
    let p6 := of_not_ne (fun hu => k33 p4 p5 hu)
    let p7 := fun hu => k417 hu p2 p3 a0 p6
    let p8 := fun hu => k361 hu p1 a0 p7
    let p9 := fun hu => k219 p6 hu
    let p10 := fun hu => k419 hu p2 p9
    let p11 := fun hu => k79 hu p6
    let p12 := fun hu => k420 hu p10 p7 p2 p3 p11
    let p13 := of_not_ne (fun hu => k4 p8 p12 hu)
    let p14 := fun hu => k89 p13 hu
    let p15 := of_not_ne (fun hu => k6 hu p0 p14)
    let p16 := fun hu => k207 p6 hu
    let p17 := of_not_ne (fun hu => k422 p15 hu p12 p16)
    let p18 := of_not_ne (fun hu => k427 p17 hu p10 p11)
    let p19 := fun hu => k277 p18 hu
    let p20 := of_not_ne (fun hu => k62 hu p19 p3)
    let p21 := fun hu => k292 hu p20
    let p22 := fun hu => k145 hu p18
    let p23 := of_not_ne (fun hu => k17 p10 p22 hu)
    let p24 := fun hu => k149 p23 hu
    k57 p21 p2 p24
  have k472 : c 42 ≠ 2 → c 25 ≠ 1 → c 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k451 hu
    let p1 := of_not_ne (fun hu => k471 hu a0 a1 a2)
    let p2 := fun hu => k167 a2 hu
    let p3 := fun hu => k161 a2 hu
    let p4 := fun hu => k311 hu
    let p5 := fun hu => k469 hu a0 a1 a2
    let p6 := of_not_ne (fun hu => k33 p4 p5 hu)
    let p7 := fun hu => k212 p6 hu
    let p8 := fun hu => k156 hu p6
    let p9 := of_not_ne (fun hu => k440 p1 p2 p3 hu p7 p8)
    let p10 := fun hu => k221 p6 hu
    let p11 := of_not_ne (fun hu => k410 p9 p10 hu)
    let p12 := fun hu => k41 p11 hu
    let p13 := fun hu => k131 hu p11
    let p14 := fun hu => k353 hu p12 p13
    let p15 := of_not_ne (fun hu => k44 hu a1 p14)
    let p16 := fun hu => k253 p15 hu
    let p17 := of_not_ne (fun hu => k64 p16 hu a0)
    let p18 := fun hu => k236 hu p17
    let p19 := fun hu => k133 hu p15
    let p20 := of_not_ne (fun hu => k13 p19 p13 hu)
    let p21 := fun hu => k129 p20 hu
    k37 p0 p18 p21
  have k473 : c 25 ≠ 1 → c 10 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k451 hu
    let p1 := of_not_ne (fun hu => k472 hu a0 a1)
    let p2 := fun hu => k237 hu p1
    let p3 := of_not_ne (fun hu => k37 p0 hu p2)
    let p4 := fun hu => k239 p3 hu
    let p5 := fun hu => k311 hu
    let p6 := of_not_ne (fun hu => k460 p1 hu a0)
    let p7 := fun hu => k164 a1 hu
    let p8 := of_not_ne (fun hu => k464 p6 hu p7)
    let p9 := fun hu => k115 hu p8
    let p10 := of_not_ne (fun hu => k465 hu a1)
    let p11 := fun hu => k113 hu p10
    let p12 := of_not_ne (fun hu => k9 hu p9 p11)
    let p13 := fun hu => k117 p12 hu
    let p14 := fun hu => k132 p6 hu
    let p15 := of_not_ne (fun hu => k38 p13 hu p14)
    let p16 := fun hu => k192 hu p15
    let p17 := fun hu => k190 hu p10
    let p18 := of_not_ne (fun hu => k26 hu p16 p17)
    let p19 := of_not_ne (fun hu => k370 p18 p14 hu)
    let p20 := fun hu => k220 hu p19
    let p21 := of_not_ne (fun hu => k33 p5 p20 hu)
    let p22 := fun hu => k223 p21 hu
    let p23 := of_not_ne (fun hu => k69 hu p4 p22)
    let p24 := fun hu => k288 hu p23
    let p25 := fun hu => k287 hu p1
    let p26 := of_not_ne (fun hu => k55 p24 hu p25)
    let p27 := fun hu => k283 p26 hu
    let p28 := fun hu => k142 hu p26
    let p29 := fun hu => k137 hu p21
    let p30 := of_not_ne (fun hu => k16 hu p28 p29)
    let p31 := fun hu => k138 p30 hu
    let p32 := fun hu => k152 hu p18
    let p33 := fun hu => k156 hu p21
    let p34 := of_not_ne (fun hu => k19 p32 hu p33)
    let p35 := fun hu => k158 p34 hu
    let p36 := fun hu => k205 p10 hu
    let p37 := of_not_ne (fun hu => k72 hu p35 p36)
    let p38 := fun hu => k261 hu p37
    let p39 := fun hu => k212 p21 hu
    let p40 := of_not_ne (fun hu => k48 p38 hu p39)
    let p41 := fun hu => k245 hu p40
    let p42 := fun hu => k185 hu p37
    let p43 := fun hu => k161 a1 hu
    let p44 := of_not_ne (fun hu => k24 p42 p43 hu)
    let p45 := fun hu => k184 p44 hu
    let p46 := of_not_ne (fun hu => k43 hu p41 p45)
    let p47 := fun hu => k247 p46 hu
    let p48 := fun hu => k215 p21 hu
    let p49 := of_not_ne (fun hu => k50 p47 hu p48)
    let p50 := fun hu => k267 p49 hu
    let p51 := of_not_ne (fun hu => k51 p31 p50 hu)
    let p52 := fun hu => k271 p51 hu
    let p53 := of_not_ne (fun hu => k62 hu p27 p52)
    let p54 := fun hu => k292 hu p53
    let p55 := fun hu => k297 hu p1
    let p56 := of_not_ne (fun hu => k57 p54 hu p55)
    let p57 := fun hu => k148 hu p56
    let p58 := fun hu => k276 hu p53
    let p59 := fun hu => k250 p46 hu
    let p60 := fun hu => k274 p51 hu
    let p61 := of_not_ne (fun hu => k70 p59 hu p60)
    let p62 := fun hu => k280 hu p61
    let p63 := of_not_ne (fun hu => k52 p58 p62 hu)
    let p64 := fun hu => k146 hu p63
    let p65 := of_not_ne (fun hu => k17 hu p57 p64)
    let p66 := fun hu => k75 hu p65
    let p67 := fun hu => k97 hu p61
    let p68 := fun hu => k92 hu p44
    let p69 := of_not_ne (fun hu => k4 hu p67 p68)
    let p70 := fun hu => k93 p69 hu
    let p71 := fun hu => k260 hu p63
    let p72 := of_not_ne (fun hu => k45 p70 hu p71)
    let p73 := fun hu => k81 hu p72
    let p74 := fun hu => k79 hu p21
    k2 p66 p73 p74
  have k474 : c 19 = 2 → c 2 ≠ 2 → c 46 ≠ 0 → c 31 ≠ 0 → c 42 = 2 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k446 a0 hu
    let p1 := fun hu => k237 hu a4
    let p2 := of_not_ne (fun hu => k37 p0 hu p1)
    let p3 := fun hu => k239 p2 hu
    let p4 := fun hu => k223 a0 hu
    let p5 := of_not_ne (fun hu => k69 hu p3 p4)
    let p6 := fun hu => k288 hu p5
    let p7 := fun hu => k287 hu a4
    let p8 := of_not_ne (fun hu => k55 p6 hu p7)
    let p9 := fun hu => k283 p8 hu
    let p10 := fun hu => k142 hu p8
    let p11 := fun hu => k137 hu a0
    let p12 := of_not_ne (fun hu => k16 hu p10 p11)
    let p13 := fun hu => k138 p12 hu
    let p14 := fun hu => k215 a0 hu
    let p15 := of_not_ne (fun hu => k50 a3 hu p14)
    let p16 := fun hu => k267 p15 hu
    let p17 := of_not_ne (fun hu => k51 p13 p16 hu)
    let p18 := fun hu => k271 p17 hu
    let p19 := of_not_ne (fun hu => k62 hu p9 p18)
    let p20 := fun hu => k292 hu p19
    let p21 := of_not_ne (fun hu => k57 p20 hu a5)
    let p22 := fun hu => k148 hu p21
    let p23 := fun hu => k276 hu p19
    let p24 := fun hu => k274 p17 hu
    let p25 := of_not_ne (fun hu => k70 a2 hu p24)
    let p26 := fun hu => k280 hu p25
    let p27 := of_not_ne (fun hu => k52 p23 p26 hu)
    let p28 := fun hu => k146 hu p27
    let p29 := of_not_ne (fun hu => k17 hu p22 p28)
    let p30 := fun hu => k75 hu p29
    let p31 := fun hu => k97 hu p25
    let p32 := of_not_ne (fun hu => k4 hu p31 a1)
    let p33 := fun hu => k93 p32 hu
    let p34 := fun hu => k260 hu p27
    let p35 := of_not_ne (fun hu => k45 p33 hu p34)
    let p36 := fun hu => k81 hu p35
    let p37 := fun hu => k79 hu a0
    k2 p30 p36 p37
  have k475 : c 22 ≠ 1 → c 10 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k473 hu a1)
    let p1 := of_not_ne (fun hu => k455 p0 hu a0)
    let p2 := fun hu => k164 a1 hu
    let p3 := of_not_ne (fun hu => k464 p1 hu p2)
    let p4 := fun hu => k115 hu p3
    let p5 := of_not_ne (fun hu => k465 hu a1)
    let p6 := fun hu => k113 hu p5
    let p7 := of_not_ne (fun hu => k9 hu p4 p6)
    let p8 := fun hu => k132 p1 hu
    let p9 := of_not_ne (fun hu => k38 hu a0 p8)
    k117 p7 p9
  have k476 : c 41 = 0 → c 10 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k292 hu a0
    let p1 := fun hu => k325 hu
    let p2 := of_not_ne (fun hu => k473 hu a1)
    let p3 := fun hu => k176 hu p2
    let p4 := of_not_ne (fun hu => k23 p1 p3 hu)
    let p5 := fun hu => k179 p4 hu
    let p6 := of_not_ne (fun hu => k57 p0 hu p5)
    let p7 := fun hu => k148 hu p6
    let p8 := fun hu => k276 hu a0
    let p9 := of_not_ne (fun hu => k475 hu a1)
    let p10 := fun hu => k192 hu p9
    let p11 := of_not_ne (fun hu => k465 hu a1)
    let p12 := fun hu => k190 hu p11
    let p13 := of_not_ne (fun hu => k26 hu p10 p12)
    let p14 := fun hu => k152 hu p13
    let p15 := fun hu => k311 hu
    let p16 := fun hu => k41 p9 hu
    let p17 := of_not_ne (fun hu => k370 p13 p16 hu)
    let p18 := fun hu => k220 hu p17
    let p19 := of_not_ne (fun hu => k33 p15 p18 hu)
    let p20 := fun hu => k156 hu p19
    let p21 := of_not_ne (fun hu => k19 p14 hu p20)
    let p22 := fun hu => k158 p21 hu
    let p23 := fun hu => k205 p11 hu
    let p24 := of_not_ne (fun hu => k72 hu p22 p23)
    let p25 := fun hu => k261 hu p24
    let p26 := fun hu => k212 p19 hu
    let p27 := of_not_ne (fun hu => k48 p25 hu p26)
    let p28 := fun hu => k245 hu p27
    let p29 := fun hu => k185 hu p24
    let p30 := fun hu => k161 a1 hu
    let p31 := of_not_ne (fun hu => k24 p29 p30 hu)
    let p32 := fun hu => k184 p31 hu
    let p33 := of_not_ne (fun hu => k43 hu p28 p32)
    let p34 := fun hu => k250 p33 hu
    let p35 := fun hu => k269 hu a0
    let p36 := fun hu => k247 p33 hu
    let p37 := fun hu => k215 p19 hu
    let p38 := of_not_ne (fun hu => k50 p36 hu p37)
    let p39 := fun hu => k267 p38 hu
    let p40 := of_not_ne (fun hu => k51 p35 p39 hu)
    let p41 := fun hu => k274 p40 hu
    let p42 := of_not_ne (fun hu => k70 p34 hu p41)
    let p43 := fun hu => k280 hu p42
    let p44 := of_not_ne (fun hu => k52 p8 p43 hu)
    let p45 := fun hu => k146 hu p44
    let p46 := of_not_ne (fun hu => k17 hu p7 p45)
    let p47 := fun hu => k75 hu p46
    let p48 := fun hu => k97 hu p42
    let p49 := fun hu => k92 hu p31
    let p50 := of_not_ne (fun hu => k4 hu p48 p49)
    let p51 := fun hu => k93 p50 hu
    let p52 := fun hu => k260 hu p44
    let p53 := of_not_ne (fun hu => k45 p51 hu p52)
    let p54 := fun hu => k81 hu p53
    let p55 := fun hu => k79 hu p19
    k2 p47 p54 p55
  have k477 : c 10 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k475 hu a0)
    let p1 := fun hu => k192 hu p0
    let p2 := of_not_ne (fun hu => k465 hu a0)
    let p3 := fun hu => k190 hu p2
    let p4 := of_not_ne (fun hu => k26 hu p1 p3)
    let p5 := fun hu => k152 hu p4
    let p6 := fun hu => k311 hu
    let p7 := fun hu => k41 p0 hu
    let p8 := of_not_ne (fun hu => k370 p4 p7 hu)
    let p9 := fun hu => k220 hu p8
    let p10 := of_not_ne (fun hu => k33 p6 p9 hu)
    let p11 := fun hu => k156 hu p10
    let p12 := of_not_ne (fun hu => k19 p5 hu p11)
    let p13 := fun hu => k158 p12 hu
    let p14 := fun hu => k205 p2 hu
    let p15 := of_not_ne (fun hu => k72 hu p13 p14)
    let p16 := fun hu => k261 hu p15
    let p17 := fun hu => k212 p10 hu
    let p18 := of_not_ne (fun hu => k48 p16 hu p17)
    let p19 := fun hu => k245 hu p18
    let p20 := fun hu => k185 hu p15
    let p21 := fun hu => k161 a0 hu
    let p22 := of_not_ne (fun hu => k24 p20 p21 hu)
    let p23 := fun hu => k184 p22 hu
    let p24 := of_not_ne (fun hu => k43 hu p19 p23)
    let p25 := fun hu => k247 p24 hu
    let p26 := fun hu => k215 p10 hu
    let p27 := of_not_ne (fun hu => k50 p25 hu p26)
    let p28 := fun hu => k267 p27 hu
    let p29 := fun hu => k476 hu a0
    let p30 := of_not_ne (fun hu => k473 hu a0)
    let p31 := fun hu => k92 hu p22
    let p32 := fun hu => k250 p24 hu
    let p33 := fun hu => k325 hu
    let p34 := fun hu => k176 hu p30
    let p35 := of_not_ne (fun hu => k23 p33 p34 hu)
    let p36 := fun hu => k179 p35 hu
    let p37 := fun hu => k474 p10 p31 p32 p25 hu p36
    let p38 := of_not_ne (fun hu => k362 p30 p37 hu)
    let p39 := fun hu => k293 p38 hu
    let p40 := of_not_ne (fun hu => k62 p29 p39 hu)
    let p41 := fun hu => k271 hu p40
    let p42 := of_not_ne (fun hu => k51 hu p28 p41)
    let p43 := fun hu => k138 hu p42
    let p44 := fun hu => k254 p30 hu
    let p45 := of_not_ne (fun hu => k64 hu p44 p37)
    let p46 := fun hu => k285 hu p45
    let p47 := fun hu => k284 hu p40
    let p48 := of_not_ne (fun hu => k55 p46 hu p47)
    let p49 := fun hu => k142 hu p48
    let p50 := fun hu => k137 hu p10
    k16 p43 p49 p50
  have k478 : c 18 ≠ 2 → c 15 ≠ 0 → c 24 = 0 → c 29 ≠ 1 → c 9 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k465 a0 hu
    let p1 := fun hu => k398 hu a1 a0 a4
    let p2 := of_not_ne (fun hu => k401 a2 p1 hu a3)
    let p3 := fun hu => k162 hu p2
    let p4 := of_not_ne (fun hu => k20 hu p0 p3)
    let p5 := fun hu => k166 p4 hu
    let p6 := fun hu => k187 p2 hu
    let p7 := of_not_ne (fun hu => k72 p1 hu p6)
    let p8 := fun hu => k204 hu p7
    k31 p5 p8 a0
  have k479 : c 25 = 1 → c 38 ≠ 1 → c 34 = 0 → c 46 ≠ 0 → c 2 ≠ 2 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k324 hu
    let p1 := fun hu => k171 hu a0
    let p2 := of_not_ne (fun hu => k21 p0 p1 hu)
    let p3 := fun hu => k170 p2 hu
    let p4 := fun hu => k311 hu
    let p5 := of_not_ne (fun hu => k70 a3 hu a5)
    let p6 := fun hu => k273 hu p5
    let p7 := fun hu => k271 hu a6
    let p8 := of_not_ne (fun hu => k51 hu p6 p7)
    let p9 := fun hu => k266 hu p8
    let p10 := of_not_ne (fun hu => k362 a0 hu a1)
    let p11 := fun hu => k294 hu a6
    let p12 := fun hu => k474 hu a4 a3 p9 p10 p11
    let p13 := of_not_ne (fun hu => k33 p4 hu p12)
    let p14 := fun hu => k220 p13 hu
    let p15 := fun hu => k370 hu p3 p14
    let p16 := fun hu => k214 p13 hu
    let p17 := of_not_ne (fun hu => k334 p5 p7 hu p16)
    let p18 := fun hu => k211 p13 hu
    let p19 := fun hu => k155 hu p13
    let p20 := of_not_ne (fun hu => k478 hu p15 p17 p18 p19)
    let p21 := fun hu => k190 hu p20
    let p22 := of_not_ne (fun hu => k26 p15 hu p21)
    let p23 := fun hu => k192 p22 hu
    let p24 := of_not_ne (fun hu => k455 a0 hu p23)
    let p25 := of_not_ne (fun hu => k38 hu p23 p3)
    let p26 := fun hu => k117 hu p25
    let p27 := fun hu => k113 hu p20
    let p28 := of_not_ne (fun hu => k9 p26 hu p27)
    let p29 := fun hu => k115 p28 hu
    let p30 := fun hu => k109 p28 hu
    k464 p24 p29 p30
  have k480 : c 19 = 1 → c 15 ≠ 0 → c 24 = 0 → c 22 ≠ 2 → c 25 ≠ 1 → c 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k449 a2 hu
    let p1 := fun hu => k284 hu a5
    let p2 := fun hu => k63 hu a5
    let p3 := fun hu => k222 a0 hu
    let p4 := of_not_ne (fun hu => k377 hu a4 p0 p1 p2 p3)
    let p5 := of_not_ne (fun hu => k460 p4 hu a4)
    let p6 := fun hu => k211 a0 hu
    let p7 := fun hu => k155 hu a0
    let p8 := of_not_ne (fun hu => k478 hu a1 a2 p6 p7)
    let p9 := fun hu => k190 hu p8
    let p10 := of_not_ne (fun hu => k26 a1 hu p9)
    let p11 := fun hu => k192 p10 hu
    let p12 := of_not_ne (fun hu => k38 hu p11 a3)
    let p13 := fun hu => k117 hu p12
    let p14 := fun hu => k113 hu p8
    let p15 := of_not_ne (fun hu => k9 p13 hu p14)
    let p16 := fun hu => k115 p15 hu
    let p17 := fun hu => k109 p15 hu
    k464 p5 p16 p17
  have k481 : c 22 ≠ 1 → c 6 ≠ 2 → c 18 ≠ 2 → c 36 ≠ 1 → c 19 = 2 → c 15 ≠ 0 → c 22 ≠ 2 → c 42 ≠ 0 → c 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k38 hu a0 a6)
    let p1 := fun hu => k130 hu p0
    let p2 := of_not_ne (fun hu => k13 p1 hu a1)
    let p3 := fun hu => k125 p2 hu
    let p4 := fun hu => k465 a2 hu
    let p5 := of_not_ne (fun hu => k439 p4 a3 a4 hu a0 a7)
    let p6 := fun hu => k116 p5 hu
    let p7 := of_not_ne (fun hu => k34 hu p3 p6)
    let p8 := fun hu => k117 hu p0
    let p9 := fun hu => k428 hu a2 p4 p8
    let p10 := of_not_ne (fun hu => k28 a8 hu p9)
    let p11 := fun hu => k196 p10 hu
    let p12 := fun hu => k210 a4 hu
    let p13 := of_not_ne (fun hu => k47 hu p11 p12)
    k226 p7 p13
  have k482 : c 15 ≠ 0 → c 24 = 0 → c 22 ≠ 2 → c 25 ≠ 1 → c 38 ≠ 1 → c 31 ≠ 0 → c 16 ≠ 0 → c 46 ≠ 0 → c 2 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k449 a1 hu
    let p1 := fun hu => k294 hu a9
    let p2 := of_not_ne (fun hu => k57 hu a4 p1)
    let p3 := fun hu => k295 p2 hu
    let p4 := fun hu => k311 hu
    let p5 := fun hu => k480 hu a0 a1 a2 a3 a9
    let p6 := of_not_ne (fun hu => k33 p4 p5 hu)
    let p7 := fun hu => k474 p6 a8 a7 a5 hu p1
    let p8 := of_not_ne (fun hu => k64 p3 hu p7)
    let p9 := fun hu => k236 hu p8
    let p10 := of_not_ne (fun hu => k37 p0 p9 hu)
    let p11 := fun hu => k129 hu p10
    let p12 := fun hu => k244 a1 hu
    let p13 := fun hu => k212 p6 hu
    let p14 := of_not_ne (fun hu => k48 p12 hu p13)
    let p15 := fun hu => k262 p14 hu
    let p16 := fun hu => k156 hu p6
    let p17 := fun hu => k426 hu p15 a0 p16
    let p18 := fun hu => k286 hu p8
    let p19 := of_not_ne (fun hu => k481 hu p11 p17 p18 p6 a0 a2 p3 a6)
    let p20 := fun hu => k131 hu p19
    let p21 := of_not_ne (fun hu => k13 hu p20 p11)
    let p22 := fun hu => k353 hu a2 p20
    let p23 := of_not_ne (fun hu => k44 hu a3 p22)
    k133 p21 p23
  have k483 : c 15 = 0 → c 22 ≠ 2 → c 25 ≠ 1 → c 42 ≠ 0 → c 31 ≠ 0 → c 46 ≠ 0 → c 2 ≠ 2 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k451 hu
    let p1 := fun hu => k311 hu
    let p2 := of_not_ne (fun hu => k370 a0 a1 hu)
    let p3 := fun hu => k220 hu p2
    let p4 := of_not_ne (fun hu => k33 p1 p3 hu)
    let p5 := fun hu => k474 p4 a6 a5 a4 hu a7
    let p6 := of_not_ne (fun hu => k64 a3 hu p5)
    let p7 := fun hu => k236 hu p6
    let p8 := fun hu => k191 a0 hu
    let p9 := of_not_ne (fun hu => k38 p8 hu a1)
    let p10 := fun hu => k131 hu p9
    let p11 := fun hu => k353 hu a1 p10
    let p12 := of_not_ne (fun hu => k44 hu a2 p11)
    let p13 := fun hu => k133 hu p12
    let p14 := of_not_ne (fun hu => k13 p13 p10 hu)
    let p15 := fun hu => k129 p14 hu
    k37 p0 p7 p15
  have k484 : c 22 ≠ 2 → c 38 ≠ 1 → c 34 = 0 → c 2 = 0 → c 2 ≠ 2 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k451 hu
    let p1 := fun hu => k294 hu a6
    let p2 := of_not_ne (fun hu => k57 hu a1 p1)
    let p3 := fun hu => k295 p2 hu
    let p4 := fun hu => k311 hu
    let p5 := fun hu => k96 a3 hu
    let p6 := fun hu => k479 hu a1 a2 p5 a4 a5 a6
    let p7 := of_not_ne (fun hu => k70 p5 hu a5)
    let p8 := fun hu => k273 hu p7
    let p9 := fun hu => k271 hu a6
    let p10 := of_not_ne (fun hu => k51 hu p8 p9)
    let p11 := fun hu => k266 hu p10
    let p12 := fun hu => k483 hu a0 p6 p3 p11 p5 a4 p1
    let p13 := fun hu => k87 a3 hu
    let p14 := fun hu => k477 hu
    let p15 := fun hu => k425 hu p13 p14
    let p16 := fun hu => k482 p12 hu a0 p6 a1 p11 p15 p5 a4 a6
    let p17 := fun hu => k284 hu a6
    let p18 := fun hu => k397 p16 a2 a5 p17 hu
    let p19 := of_not_ne (fun hu => k33 p4 p18 hu)
    let p20 := fun hu => k474 p19 a4 p5 p11 hu p1
    let p21 := of_not_ne (fun hu => k64 p3 hu p20)
    let p22 := fun hu => k236 hu p21
    let p23 := of_not_ne (fun hu => k37 p0 p22 hu)
    let p24 := fun hu => k129 hu p23
    let p25 := of_not_ne (fun hu => k361 a3 hu p16 a5)
    let p26 := fun hu => k186 p25 hu
    let p27 := fun hu => k156 hu p19
    let p28 := fun hu => k426 hu p26 p12 p27
    let p29 := fun hu => k138 hu p10
    let p30 := fun hu => k137 hu p19
    let p31 := of_not_ne (fun hu => k16 p29 hu p30)
    let p32 := fun hu => k142 p31 hu
    let p33 := of_not_ne (fun hu => k481 hu p24 p28 p32 p19 p12 a0 p3 p15)
    let p34 := fun hu => k131 hu p33
    let p35 := of_not_ne (fun hu => k13 hu p34 p24)
    let p36 := fun hu => k353 hu a0 p34
    let p37 := of_not_ne (fun hu => k44 hu p6 p36)
    k133 p35 p37
  have k485 : c 38 ≠ 1 → c 34 = 0 → c 2 = 0 → c 2 ≠ 2 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k477 hu
    let p2 := fun hu => k294 hu a5
    let p3 := of_not_ne (fun hu => k57 hu a0 p2)
    let p4 := fun hu => k295 p3 hu
    let p5 := of_not_ne (fun hu => k484 hu a0 a1 a2 a3 a4 a5)
    let p6 := fun hu => k132 hu p5
    let p7 := fun hu => k96 a2 hu
    let p8 := fun hu => k479 hu a0 a1 p7 a3 a4 a5
    let p9 := fun hu => k460 hu p6 p8
    let p10 := of_not_ne (fun hu => k64 p4 hu p9)
    let p11 := fun hu => k286 hu p10
    let p12 := fun hu => k119 hu p5
    let p13 := fun hu => k41 hu p5
    let p14 := fun hu => k439 p1 p11 hu p12 p13 p4
    let p15 := of_not_ne (fun hu => k33 p0 hu p14)
    let p16 := fun hu => k451 hu
    let p17 := fun hu => k284 hu a5
    let p18 := fun hu => k63 hu a5
    let p19 := of_not_ne (fun hu => k377 p9 p8 p16 p17 p18 hu)
    k222 p15 p19
  have k486 : c 22 = 2 → c 38 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k132 hu a0
    let p1 := fun hu => k41 hu a0
    let p2 := fun hu => k455 hu p0 p1
    let p3 := fun hu => k460 hu p0 p2
    k467 a1 p3 p2
  have k487 : c 6 ≠ 2 → c 22 ≠ 1 → c 38 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k455 hu a0 a1
    let p1 := fun hu => k460 hu a0 p0
    k467 a2 p1 p0
  have k488 : c 4 = 1 → c 6 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k115 a0 hu
    let p1 := fun hu => k109 a0 hu
    k464 a1 p0 p1
  have k489 : c 19 = 1 → c 18 ≠ 2 → c 15 ≠ 0 → c 34 = 0 → c 46 ≠ 2 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k397 hu a3 a4 a5 a0)
    let p1 := fun hu => k211 a0 hu
    let p2 := fun hu => k155 hu a0
    k478 a1 a2 p0 p1 p2
  have k490 : c 22 ≠ 1 → c 38 = 1 → c 34 = 0 → c 46 ≠ 0 → c 2 ≠ 2 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k296 a1 hu
    let p1 := fun hu => k311 hu
    let p2 := fun hu => k486 hu a1
    let p3 := of_not_ne (fun hu => k38 hu a0 p2)
    let p4 := fun hu => k117 hu p3
    let p5 := of_not_ne (fun hu => k487 hu a0 a1)
    let p6 := fun hu => k488 hu p5
    let p7 := of_not_ne (fun hu => k9 p4 p6 hu)
    let p8 := fun hu => k113 p7 hu
    let p9 := fun hu => k191 hu p3
    let p10 := fun hu => k284 hu a6
    let p11 := fun hu => k489 hu p8 p9 a2 a5 p10
    let p12 := of_not_ne (fun hu => k33 p1 p11 hu)
    let p13 := of_not_ne (fun hu => k70 a3 hu a5)
    let p14 := fun hu => k273 hu p13
    let p15 := fun hu => k271 hu a6
    let p16 := of_not_ne (fun hu => k51 hu p14 p15)
    let p17 := fun hu => k266 hu p16
    let p18 := fun hu => k59 a1 hu
    let p19 := fun hu => k474 p12 a4 a3 p17 hu p18
    let p20 := of_not_ne (fun hu => k64 hu p0 p19)
    let p21 := fun hu => k285 hu p20
    let p22 := fun hu => k138 hu p16
    let p23 := fun hu => k137 hu p12
    let p24 := of_not_ne (fun hu => k16 p22 hu p23)
    let p25 := fun hu => k142 p24 hu
    k55 p21 p25 p10
  have k491 : c 19 = 2 → c 42 ≠ 1 → c 31 ≠ 0 → c 7 ≠ 0 → c 46 ≠ 0 → c 2 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k294 hu a6
    let p1 := fun hu => k474 a0 a5 a4 a2 hu p0
    let p2 := of_not_ne (fun hu => k64 hu a1 p1)
    let p3 := fun hu => k285 hu p2
    let p4 := fun hu => k137 hu a0
    let p5 := of_not_ne (fun hu => k16 a3 hu p4)
    let p6 := fun hu => k142 p5 hu
    let p7 := fun hu => k284 hu a6
    k55 p3 p6 p7
  have k492 : c 2 ≠ 2 → c 2 ≠ 1 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k4 hu a1 a0)
    let p1 := fun hu => k93 p0 hu
    let p2 := fun hu => k396 hu a2 p1 a1
    let p3 := fun hu => k278 hu a3
    let p4 := of_not_ne (fun hu => k52 hu p2 p3)
    let p5 := of_not_ne (fun hu => k485 hu p4 p0 a0 a2 a3)
    let p6 := fun hu => k486 hu p5
    let p7 := fun hu => k311 hu
    let p8 := fun hu => k296 p5 hu
    let p9 := fun hu => k96 p0 hu
    let p10 := of_not_ne (fun hu => k70 p9 hu a2)
    let p11 := fun hu => k273 hu p10
    let p12 := fun hu => k271 hu a3
    let p13 := of_not_ne (fun hu => k51 hu p11 p12)
    let p14 := fun hu => k266 hu p13
    let p15 := fun hu => k138 hu p13
    let p16 := fun hu => k491 hu p8 p14 p15 p9 a0 a3
    let p17 := of_not_ne (fun hu => k33 p7 hu p16)
    let p18 := fun hu => k220 p17 hu
    let p19 := fun hu => k370 hu p6 p18
    let p20 := of_not_ne (fun hu => k490 hu p5 p4 p9 a0 a2 a3)
    let p21 := fun hu => k192 hu p20
    let p22 := of_not_ne (fun hu => k26 p19 p21 hu)
    let p23 := fun hu => k214 p17 hu
    let p24 := of_not_ne (fun hu => k334 p10 p12 hu p23)
    let p25 := fun hu => k211 p17 hu
    let p26 := fun hu => k155 hu p17
    let p27 := of_not_ne (fun hu => k478 hu p19 p24 p25 p26)
    k190 p22 p27
  have k493 : c 22 ≠ 2 → c 24 = 0 → c 22 ≠ 1 → c 4 ≠ 2 → c 15 ≠ 0 → c 19 = 1 → c 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k480 a5 a4 a1 a0 hu a6)
    let p1 := of_not_ne (fun hu => k455 p0 hu a2)
    let p2 := of_not_ne (fun hu => k38 hu a2 a0)
    let p3 := fun hu => k117 hu p2
    let p4 := of_not_ne (fun hu => k9 p3 hu a3)
    let p5 := fun hu => k115 p4 hu
    let p6 := fun hu => k109 p4 hu
    k464 p1 p5 p6
  have k494 : c 18 = 2 → c 15 ≠ 0 → c 19 = 1 → c 14 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k477 hu
    let p1 := fun hu => k168 hu a0
    let p2 := of_not_ne (fun hu => k20 hu p0 p1)
    let p3 := fun hu => k160 p2 hu
    let p4 := of_not_ne (fun hu => k24 p3 hu a3)
    let p5 := fun hu => k183 p4 hu
    let p6 := fun hu => k186 p4 hu
    let p7 := fun hu => k205 a0 hu
    let p8 := of_not_ne (fun hu => k72 hu p6 p7)
    let p9 := fun hu => k261 hu p8
    let p10 := fun hu => k211 a2 hu
    let p11 := of_not_ne (fun hu => k48 p9 p10 hu)
    let p12 := fun hu => k246 hu p11
    let p13 := of_not_ne (fun hu => k43 hu p5 p12)
    let p14 := fun hu => k190 hu a0
    let p15 := of_not_ne (fun hu => k26 a1 hu p14)
    let p16 := fun hu => k192 p15 hu
    let p17 := fun hu => k113 hu a0
    let p18 := of_not_ne (fun hu => k493 hu p13 p16 p17 a1 a2 a4)
    let p19 := fun hu => k132 hu p18
    let p20 := fun hu => k455 hu p19 p16
    let p21 := fun hu => k460 hu p19 p20
    let p22 := fun hu => k448 a0 hu
    let p23 := fun hu => k284 hu a4
    let p24 := fun hu => k63 hu a4
    let p25 := fun hu => k222 a2 hu
    k377 p21 p20 p22 p23 p24 p25
  have k495 : c 15 ≠ 0 → c 19 = 1 → c 2 ≠ 1 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k492 hu a2 a3 a4)
    let p1 := fun hu => k92 p0 hu
    let p2 := fun hu => k494 hu a0 a1 p1 a4
    let p3 := fun hu => k155 hu a1
    let p4 := fun hu => k398 hu a0 p2 p3
    let p5 := fun hu => k211 a1 hu
    let p6 := fun hu => k401 hu p4 p1 p5
    let p7 := fun hu => k294 hu a4
    let p8 := fun hu => k284 hu a4
    let p9 := of_not_ne (fun hu => k402 a3 p7 hu p6 p8 a1)
    k399 a3 p6 p9 a2 p8 a1
  have k496 : c 19 = 1 → c 2 ≠ 1 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k495 hu a0 a1 a2 a3)
    let p1 := fun hu => k220 a0 hu
    let p2 := of_not_ne (fun hu => k370 p0 hu p1)
    let p3 := fun hu => k132 hu p2
    let p4 := fun hu => k41 hu p2
    let p5 := fun hu => k455 hu p3 p4
    let p6 := fun hu => k460 hu p3 p5
    let p7 := fun hu => k451 hu
    let p8 := fun hu => k284 hu a3
    let p9 := fun hu => k63 hu a3
    let p10 := fun hu => k222 a0 hu
    k377 p6 p5 p7 p8 p9 p10
  have k497 : c 16 = 0 → c 20 ≠ 0 → c 4 ≠ 1 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k195 a0 hu
    let p1 := of_not_ne (fun hu => k47 p0 hu a3)
    let p2 := fun hu => k227 hu p1
    let p3 := fun hu => k108 hu a0
    let p4 := of_not_ne (fun hu => k9 p3 a2 hu)
    let p5 := fun hu => k116 p4 hu
    k34 a1 p2 p5
  have k498 : c 6 = 0 → c 22 = 1 → c 2 ≠ 1 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k127 a0 hu
    let p1 := fun hu => k124 a0 hu
    let p2 := fun hu => k118 hu a1
    let p3 := fun hu => k311 hu
    let p4 := fun hu => k496 hu a2 a3 a4
    let p5 := of_not_ne (fun hu => k33 p3 p4 hu)
    let p6 := fun hu => k210 p5 hu
    let p7 := fun hu => k497 hu p1 p2 p6
    let p8 := fun hu => k477 hu
    let p9 := fun hu => k432 hu p7 p8
    let p10 := of_not_ne (fun hu => k492 hu a2 a3 a4)
    let p11 := fun hu => k89 p10 hu
    let p12 := of_not_ne (fun hu => k6 p9 hu p11)
    let p13 := fun hu => k103 p12 hu
    let p14 := fun hu => k207 p5 hu
    let p15 := of_not_ne (fun hu => k42 hu p13 p14)
    let p16 := fun hu => k241 p15 hu
    let p17 := fun hu => k396 hu a3 p16 a2
    let p18 := fun hu => k278 hu a4
    let p19 := of_not_ne (fun hu => k52 hu p17 p18)
    let p20 := fun hu => k279 p19 hu
    let p21 := of_not_ne (fun hu => k70 p20 hu a3)
    let p22 := fun hu => k273 hu p21
    let p23 := fun hu => k271 hu a4
    let p24 := of_not_ne (fun hu => k51 hu p22 p23)
    let p25 := fun hu => k138 hu p24
    let p26 := fun hu => k137 hu p5
    let p27 := of_not_ne (fun hu => k16 p25 hu p26)
    let p28 := fun hu => k142 p27 hu
    let p29 := fun hu => k284 hu a4
    let p30 := of_not_ne (fun hu => k55 hu p28 p29)
    let p31 := fun hu => k288 p30 hu
    let p32 := fun hu => k223 p5 hu
    let p33 := of_not_ne (fun hu => k69 p31 hu p32)
    let p34 := fun hu => k239 hu p33
    let p35 := fun hu => k285 p30 hu
    let p36 := fun hu => k133 a0 hu
    let p37 := fun hu => k41 a1 hu
    let p38 := fun hu => k14 a0 hu
    let p39 := fun hu => k353 hu p37 p38
    let p40 := of_not_ne (fun hu => k44 p36 hu p39)
    let p41 := fun hu => k254 p40 hu
    let p42 := of_not_ne (fun hu => k64 p35 p41 hu)
    let p43 := fun hu => k237 hu p42
    k37 p0 p34 p43
  have k499 : c 22 = 1 → c 2 ≠ 1 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k498 hu a0 a1 a2 a3
    let p1 := fun hu => k131 hu a0
    let p2 := of_not_ne (fun hu => k13 p0 p1 hu)
    let p3 := fun hu => k311 hu
    let p4 := fun hu => k496 hu a1 a2 a3
    let p5 := of_not_ne (fun hu => k33 p3 p4 hu)
    let p6 := fun hu => k217 p5 hu
    let p7 := of_not_ne (fun hu => k454 p2 p6 hu)
    let p8 := fun hu => k35 hu p7
    let p9 := fun hu => k118 hu a0
    let p10 := fun hu => k210 p5 hu
    let p11 := fun hu => k497 hu p8 p9 p10
    let p12 := fun hu => k477 hu
    let p13 := fun hu => k432 hu p11 p12
    let p14 := of_not_ne (fun hu => k492 hu a1 a2 a3)
    let p15 := fun hu => k89 p14 hu
    let p16 := of_not_ne (fun hu => k6 p13 hu p15)
    let p17 := fun hu => k103 p16 hu
    let p18 := fun hu => k207 p5 hu
    let p19 := of_not_ne (fun hu => k42 hu p17 p18)
    let p20 := fun hu => k241 p19 hu
    let p21 := fun hu => k396 hu a2 p20 a1
    let p22 := fun hu => k278 hu a3
    let p23 := of_not_ne (fun hu => k52 hu p21 p22)
    let p24 := fun hu => k279 p23 hu
    let p25 := fun hu => k451 hu
    let p26 := fun hu => k129 p2 hu
    let p27 := of_not_ne (fun hu => k37 p25 hu p26)
    let p28 := fun hu => k239 p27 hu
    let p29 := fun hu => k223 p5 hu
    let p30 := of_not_ne (fun hu => k69 hu p28 p29)
    let p31 := fun hu => k288 hu p30
    let p32 := fun hu => k284 hu a3
    let p33 := of_not_ne (fun hu => k55 p31 hu p32)
    let p34 := fun hu => k142 hu p33
    let p35 := fun hu => k137 hu p5
    let p36 := of_not_ne (fun hu => k16 hu p34 p35)
    let p37 := fun hu => k138 p36 hu
    let p38 := fun hu => k271 hu a3
    let p39 := of_not_ne (fun hu => k51 p37 hu p38)
    let p40 := fun hu => k273 p39 hu
    k70 p24 p40 a2
  have k500 : c 16 ≠ 0 → c 2 ≠ 1 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k499 hu a1 a2 a3
    let p1 := fun hu => k477 hu
    let p2 := fun hu => k432 hu a0 p1
    let p3 := of_not_ne (fun hu => k492 hu a1 a2 a3)
    let p4 := fun hu => k89 p3 hu
    let p5 := of_not_ne (fun hu => k6 p2 hu p4)
    let p6 := fun hu => k103 p5 hu
    let p7 := fun hu => k311 hu
    let p8 := fun hu => k496 hu a1 a2 a3
    let p9 := of_not_ne (fun hu => k33 p7 p8 hu)
    let p10 := fun hu => k207 p9 hu
    let p11 := of_not_ne (fun hu => k42 hu p6 p10)
    let p12 := fun hu => k241 p11 hu
    let p13 := fun hu => k396 hu a2 p12 a1
    let p14 := fun hu => k278 hu a3
    let p15 := of_not_ne (fun hu => k52 hu p13 p14)
    let p16 := fun hu => k279 p15 hu
    let p17 := of_not_ne (fun hu => k70 p16 hu a2)
    let p18 := fun hu => k273 hu p17
    let p19 := fun hu => k271 hu a3
    let p20 := of_not_ne (fun hu => k51 hu p18 p19)
    let p21 := fun hu => k138 hu p20
    let p22 := fun hu => k137 hu p9
    let p23 := of_not_ne (fun hu => k16 p21 hu p22)
    let p24 := fun hu => k142 p23 hu
    let p25 := fun hu => k284 hu a3
    let p26 := of_not_ne (fun hu => k55 hu p24 p25)
    let p27 := fun hu => k285 p26 hu
    let p28 := of_not_ne (fun hu => k439 p1 p24 p9 hu p0 p27)
    let p29 := fun hu => k113 p28 hu
    let p30 := fun hu => k221 p9 hu
    let p31 := fun hu => k410 hu p30 p0
    let p32 := fun hu => k119 p28 hu
    let p33 := of_not_ne (fun hu => k481 p0 hu p29 p24 p9 p31 p32 p27 a0)
    let p34 := fun hu => k451 hu
    let p35 := fun hu => k288 p26 hu
    let p36 := fun hu => k223 p9 hu
    let p37 := of_not_ne (fun hu => k69 p35 hu p36)
    let p38 := fun hu => k239 hu p37
    let p39 := of_not_ne (fun hu => k37 p34 p38 hu)
    k129 p33 p39
  have k501 : c 2 ≠ 1 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k500 hu a0 a1 a2)
    let p1 := fun hu => k477 hu
    let p2 := fun hu => k311 hu
    let p3 := fun hu => k496 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => k33 p2 p3 hu)
    let p5 := fun hu => k217 p4 hu
    let p6 := fun hu => k195 p0 hu
    let p7 := fun hu => k210 p4 hu
    let p8 := of_not_ne (fun hu => k47 p6 hu p7)
    let p9 := fun hu => k227 hu p8
    let p10 := fun hu => k454 hu p5 p9
    let p11 := fun hu => k499 hu a0 a1 a2
    let p12 := fun hu => k455 hu p10 p11
    let p13 := fun hu => k460 hu p10 p12
    let p14 := fun hu => k467 hu p13 p12
    let p15 := fun hu => k63 hu a2
    let p16 := fun hu => k366 hu p14 p13 p15
    let p17 := fun hu => k221 p4 hu
    let p18 := fun hu => k410 hu p17 p11
    let p19 := fun hu => k294 hu a2
    let p20 := of_not_ne (fun hu => k57 hu p14 p19)
    let p21 := fun hu => k295 p20 hu
    k431 p0 p1 p16 p18 p4 p21
  have k502 : c 16 = 0 → c 22 ≠ 1 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k198 a0 hu
    let p2 := fun hu => k378 a2 hu
    let p3 := of_not_ne (fun hu => k74 p1 hu p2)
    let p4 := fun hu => k224 hu p3
    let p5 := of_not_ne (fun hu => k33 p0 p4 hu)
    let p6 := fun hu => k217 p5 hu
    let p7 := fun hu => k195 a0 hu
    let p8 := fun hu => k210 p5 hu
    let p9 := of_not_ne (fun hu => k47 p7 hu p8)
    let p10 := fun hu => k227 hu p9
    let p11 := fun hu => k454 hu p6 p10
    let p12 := fun hu => k455 hu p11 a1
    let p13 := fun hu => k460 hu p11 p12
    let p14 := fun hu => k467 hu p13 p12
    let p15 := fun hu => k294 hu a3
    let p16 := of_not_ne (fun hu => k57 hu p14 p15)
    let p17 := of_not_ne (fun hu => k501 hu a2 a3)
    let p18 := fun hu => k97 p17 hu
    let p19 := fun hu => k94 p17 hu
    let p20 := fun hu => k415 a2 p18 p19 hu p5
    let p21 := fun hu => k284 hu a3
    let p22 := of_not_ne (fun hu => k55 p20 hu p21)
    let p23 := fun hu => k286 p22 hu
    let p24 := of_not_ne (fun hu => k64 hu p23 p13)
    k295 p16 p24
  have k503 : c 6 ≠ 2 → c 22 ≠ 1 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k311 hu
    let p1 := of_not_ne (fun hu => k501 hu a2 a3)
    let p2 := fun hu => k455 hu a0 a1
    let p3 := fun hu => k460 hu a0 p2
    let p4 := fun hu => k467 hu p3 p2
    let p5 := fun hu => k63 hu a3
    let p6 := fun hu => k366 hu p4 p3 p5
    let p7 := fun hu => k294 hu a3
    let p8 := of_not_ne (fun hu => k57 hu p4 p7)
    let p9 := fun hu => k295 p8 hu
    let p10 := fun hu => k437 a2 p1 p6 hu p9
    let p11 := of_not_ne (fun hu => k33 p0 hu p10)
    let p12 := fun hu => k443 a0 hu
    let p13 := fun hu => k284 hu a3
    let p14 := of_not_ne (fun hu => k377 p3 p2 p12 p13 p5 hu)
    k222 p11 p14
  have k504 : c 22 ≠ 1 → c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k475 a0 hu
    let p2 := fun hu => k502 hu a0 a1 a2
    let p3 := fun hu => k432 hu p2 p1
    let p4 := of_not_ne (fun hu => k501 hu a1 a2)
    let p5 := fun hu => k88 p4 hu
    let p6 := of_not_ne (fun hu => k6 p3 p5 hu)
    let p7 := fun hu => k101 p6 hu
    let p8 := of_not_ne (fun hu => k20 hu p1 p7)
    let p9 := fun hu => k166 p8 hu
    let p10 := of_not_ne (fun hu => k503 hu a0 a1 a2)
    let p11 := fun hu => k132 p10 hu
    let p12 := of_not_ne (fun hu => k38 hu a0 p11)
    let p13 := fun hu => k117 hu p12
    let p14 := fun hu => k488 hu p10
    let p15 := of_not_ne (fun hu => k9 p13 p14 hu)
    let p16 := fun hu => k113 p15 hu
    let p17 := of_not_ne (fun hu => k31 p9 hu p16)
    let p18 := fun hu => k204 p17 hu
    let p19 := fun hu => k160 p8 hu
    let p20 := fun hu => k91 p4 hu
    let p21 := of_not_ne (fun hu => k24 p19 p20 hu)
    let p22 := fun hu => k187 p21 hu
    let p23 := of_not_ne (fun hu => k72 hu p18 p22)
    let p24 := fun hu => k191 hu p12
    let p25 := of_not_ne (fun hu => k398 p23 p24 p16 hu)
    let p26 := fun hu => k155 p25 hu
    let p27 := fun hu => k261 hu p23
    let p28 := fun hu => k97 p4 hu
    let p29 := of_not_ne (fun hu => k70 hu p28 a1)
    let p30 := fun hu => k250 hu p29
    let p31 := fun hu => k184 p21 hu
    let p32 := of_not_ne (fun hu => k43 p30 hu p31)
    let p33 := fun hu => k245 p32 hu
    let p34 := of_not_ne (fun hu => k48 p27 p33 hu)
    let p35 := fun hu => k212 hu p34
    k33 p0 p26 p35
  have k505 : c 19 = 1 → c 15 ≠ 1 → c 22 ≠ 2 → c 14 ≠ 1 → c 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k220 a0 hu
    let p1 := fun hu => k370 hu a2 p0
    let p2 := of_not_ne (fun hu => k26 p1 a1 hu)
    let p3 := fun hu => k190 p2 hu
    let p4 := fun hu => k155 hu a0
    let p5 := fun hu => k398 hu p1 p3 p4
    let p6 := fun hu => k477 hu
    let p7 := fun hu => k224 a0 hu
    let p8 := fun hu => k391 hu
    let p9 := of_not_ne (fun hu => k74 hu p7 p8)
    let p10 := fun hu => k105 hu p9
    let p11 := of_not_ne (fun hu => k6 p10 a4 hu)
    let p12 := fun hu => k101 p11 hu
    let p13 := of_not_ne (fun hu => k20 hu p6 p12)
    let p14 := fun hu => k166 p13 hu
    let p15 := of_not_ne (fun hu => k31 p14 hu p3)
    let p16 := fun hu => k204 p15 hu
    let p17 := fun hu => k160 p13 hu
    let p18 := of_not_ne (fun hu => k24 p17 a3 hu)
    let p19 := fun hu => k187 p18 hu
    k72 p5 p16 p19
  have k506 : c 10 = 0 → c 29 ≠ 2 → c 9 ≠ 2 → c 15 ≠ 1 → c 24 ≠ 0 → c 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k160 a0 hu
    let p1 := of_not_ne (fun hu => k24 p0 a5 hu)
    let p2 := fun hu => k184 p1 hu
    let p3 := of_not_ne (fun hu => k43 a4 hu p2)
    let p4 := fun hu => k245 p3 hu
    let p5 := of_not_ne (fun hu => k48 hu p4 a1)
    let p6 := fun hu => k261 p5 hu
    let p7 := fun hu => k187 p1 hu
    let p8 := of_not_ne (fun hu => k72 p6 hu p7)
    let p9 := fun hu => k158 hu p8
    let p10 := of_not_ne (fun hu => k19 hu p9 a2)
    let p11 := fun hu => k152 p10 hu
    let p12 := fun hu => k166 a0 hu
    let p13 := fun hu => k204 hu p8
    let p14 := of_not_ne (fun hu => k31 p12 p13 hu)
    let p15 := fun hu => k190 hu p14
    k26 p11 a3 p15
  have k507 : c 46 ≠ 2 → c 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k501 hu a0 a1)
    let p1 := fun hu => k88 p0 hu
    let p2 := fun hu => k311 hu
    let p3 := of_not_ne (fun hu => k504 hu a0 a1)
    let p4 := fun hu => k192 hu p3
    let p5 := fun hu => k41 p3 hu
    let p6 := fun hu => k91 p0 hu
    let p7 := fun hu => k505 hu p4 p5 p6 p1
    let p8 := of_not_ne (fun hu => k33 p2 p7 hu)
    let p9 := fun hu => k212 p8 hu
    let p10 := fun hu => k156 hu p8
    let p11 := fun hu => k97 p0 hu
    let p12 := of_not_ne (fun hu => k70 hu p11 a0)
    let p13 := fun hu => k250 hu p12
    let p14 := fun hu => k506 hu p9 p10 p4 p13 p6
    let p15 := fun hu => k477 hu
    let p16 := of_not_ne (fun hu => k20 p14 p15 hu)
    let p17 := fun hu => k101 hu p16
    let p18 := of_not_ne (fun hu => k6 hu p1 p17)
    let p19 := of_not_ne (fun hu => k432 p18 hu p15)
    let p20 := fun hu => k118 hu p3
    let p21 := fun hu => k210 p8 hu
    let p22 := of_not_ne (fun hu => k497 p19 hu p20 p21)
    let p23 := fun hu => k124 hu p22
    let p24 := fun hu => k131 hu p3
    let p25 := fun hu => k217 p8 hu
    let p26 := fun hu => k35 p22 hu
    let p27 := fun hu => k454 hu p25 p26
    k13 p23 p24 p27
  have k508 : c 16 = 0 → c 28 ≠ 2 → c 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k118 hu a2
    let p1 := of_not_ne (fun hu => k497 a0 hu p0 a1)
    let p2 := fun hu => k124 hu p1
    let p3 := fun hu => k131 hu a2
    let p4 := fun hu => k35 p1 hu
    let p5 := fun hu => k29 a0 hu
    let p6 := fun hu => k464 hu p4 p5
    k13 p2 p3 p6
  have k509 : c 31 ≠ 0 → c 42 ≠ 1 → c 19 = 2 → c 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k507 hu a3)
    let p1 := fun hu => k71 hu p0
    let p2 := fun hu => k98 hu p0
    let p3 := of_not_ne (fun hu => k491 a2 a1 a0 hu p1 p2 a3)
    let p4 := fun hu => k215 a2 hu
    let p5 := of_not_ne (fun hu => k50 a0 hu p4)
    let p6 := fun hu => k267 p5 hu
    let p7 := fun hu => k271 hu a3
    let p8 := of_not_ne (fun hu => k51 hu p6 p7)
    k138 p3 p8
  have k510 : c 24 ≠ 0 → c 14 ≠ 1 → c 3 ≠ 0 → c 29 ≠ 2 → c 9 ≠ 2 → c 15 ≠ 1 → c 46 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k506 hu a3 a4 a5 a0 a1
    let p1 := fun hu => k477 hu
    let p2 := of_not_ne (fun hu => k20 p0 p1 hu)
    let p3 := fun hu => k162 p2 hu
    let p4 := of_not_ne (fun hu => k403 a6 a0 p3 hu)
    let p5 := fun hu => k101 hu p2
    let p6 := of_not_ne (fun hu => k6 a2 hu p5)
    k88 p4 p6
  have k511 : c 24 = 0 → c 16 ≠ 0 → c 19 = 2 → c 22 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k247 a0 hu
    let p1 := of_not_ne (fun hu => k509 p0 hu a2 a4)
    let p2 := fun hu => k254 hu p1
    let p3 := fun hu => k296 hu p1
    let p4 := fun hu => k250 a0 hu
    let p5 := of_not_ne (fun hu => k507 hu a4)
    let p6 := fun hu => k98 hu p5
    let p7 := of_not_ne (fun hu => k482 hu a0 a3 p2 p3 p0 a1 p4 p6 a4)
    let p8 := fun hu => k65 hu p1
    let p9 := fun hu => k294 hu a4
    k483 p7 a3 p2 p8 p0 p4 p6 p9
  have k512 : c 19 = 2 → c 22 = 1 → c 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k210 a0 hu
    let p1 := fun hu => k508 hu p0 a1
    let p2 := fun hu => k41 a1 hu
    let p3 := fun hu => k511 hu p1 a0 p2 a2
    let p4 := fun hu => k477 hu
    let p5 := fun hu => k432 hu p1 p4
    let p6 := fun hu => k212 a0 hu
    let p7 := fun hu => k156 hu a0
    let p8 := fun hu => k192 hu a1
    let p9 := of_not_ne (fun hu => k507 hu a2)
    let p10 := of_not_ne (fun hu => k510 p3 hu p5 p6 p7 p8 p9)
    let p11 := fun hu => k252 hu p9
    let p12 := of_not_ne (fun hu => k43 p3 hu p11)
    k183 p10 p12
  have k513 : c 22 = 1 → c 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k477 hu
    let p1 := of_not_ne (fun hu => k507 hu a1)
    let p2 := fun hu => k41 a0 hu
    let p3 := fun hu => k311 hu
    let p4 := fun hu => k512 hu a0 a1
    let p5 := of_not_ne (fun hu => k33 p3 hu p4)
    let p6 := fun hu => k220 p5 hu
    let p7 := fun hu => k370 hu p2 p6
    let p8 := fun hu => k192 hu a0
    let p9 := of_not_ne (fun hu => k26 p7 p8 hu)
    let p10 := fun hu => k190 p9 hu
    let p11 := fun hu => k211 p5 hu
    let p12 := fun hu => k155 hu p5
    let p13 := fun hu => k478 p10 p7 hu p11 p12
    let p14 := fun hu => k252 hu p1
    let p15 := of_not_ne (fun hu => k43 p13 hu p14)
    let p16 := fun hu => k183 hu p15
    let p17 := of_not_ne (fun hu => k505 p5 p8 p2 p16 hu)
    let p18 := fun hu => k88 hu p17
    let p19 := of_not_ne (fun hu => k403 p1 p13 hu p18)
    let p20 := fun hu => k162 hu p19
    let p21 := of_not_ne (fun hu => k20 hu p0 p20)
    let p22 := fun hu => k398 hu p7 p10 p12
    let p23 := fun hu => k224 p5 hu
    let p24 := fun hu => k391 hu
    let p25 := of_not_ne (fun hu => k74 hu p23 p24)
    let p26 := fun hu => k105 hu p25
    let p27 := fun hu => k154 hu p9
    let p28 := of_not_ne (fun hu => k510 p13 p16 p26 hu p27 p8 p1)
    let p29 := fun hu => k263 p28 hu
    let p30 := of_not_ne (fun hu => k72 p22 hu p29)
    let p31 := fun hu => k204 hu p30
    let p32 := of_not_ne (fun hu => k31 hu p31 p10)
    k166 p21 p32
  have k514 : c 9 = 0 → c 47 ≠ 2 → c 15 ≠ 1 → c 24 ≠ 0 → c 19 = 1 → c 46 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k157 a0 hu
    let p1 := of_not_ne (fun hu => k72 p0 hu a1)
    let p2 := fun hu => k204 hu p1
    let p3 := fun hu => k152 a0 hu
    let p4 := of_not_ne (fun hu => k26 p3 a2 hu)
    let p5 := fun hu => k190 p4 hu
    let p6 := of_not_ne (fun hu => k31 hu p2 p5)
    let p7 := fun hu => k166 hu p6
    let p8 := fun hu => k477 hu
    let p9 := of_not_ne (fun hu => k20 p7 p8 hu)
    let p10 := fun hu => k193 p4 hu
    let p11 := fun hu => k252 hu a5
    let p12 := of_not_ne (fun hu => k43 a3 hu p11)
    let p13 := fun hu => k183 hu p12
    let p14 := of_not_ne (fun hu => k505 a4 a2 p10 p13 hu)
    let p15 := fun hu => k88 hu p14
    let p16 := of_not_ne (fun hu => k403 a5 a3 hu p15)
    k162 p9 p16
  have k515 : c 6 ≠ 2 → c 45 ≠ 1 → c 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k513 hu a2
    let p1 := fun hu => k455 hu a0 p0
    let p2 := fun hu => k460 hu a0 p1
    let p3 := fun hu => k443 a0 hu
    let p4 := fun hu => k284 hu a2
    let p5 := fun hu => k63 hu a2
    k377 p2 p1 p3 p4 p5 a1
  have k516 : c 15 ≠ 1 → c 24 ≠ 0 → c 22 ≠ 2 → c 19 = 1 → c 46 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k155 hu a3
    let p1 := fun hu => k220 a3 hu
    let p2 := fun hu => k370 hu a2 p1
    let p3 := of_not_ne (fun hu => k26 p2 a0 hu)
    let p4 := fun hu => k154 hu p3
    let p5 := of_not_ne (fun hu => k19 hu p0 p4)
    let p6 := fun hu => k252 hu a4
    let p7 := of_not_ne (fun hu => k43 a1 hu p6)
    let p8 := fun hu => k183 hu p7
    let p9 := fun hu => k224 a3 hu
    let p10 := fun hu => k391 hu
    let p11 := of_not_ne (fun hu => k74 hu p9 p10)
    let p12 := fun hu => k105 hu p11
    let p13 := of_not_ne (fun hu => k510 a1 p8 p12 hu p4 a0 a4)
    let p14 := fun hu => k263 p13 hu
    k514 p5 p14 a0 a1 a3 a4
  have k517 : c 24 ≠ 0 → c 18 ≠ 2 → c 22 ≠ 2 → c 19 = 1 → c 46 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k516 hu a0 a2 a3 a4)
    let p1 := fun hu => k189 p0 hu
    let p2 := of_not_ne (fun hu => k31 hu p1 a1)
    let p3 := fun hu => k166 hu p2
    let p4 := fun hu => k465 a1 hu
    let p5 := of_not_ne (fun hu => k20 p3 p4 hu)
    let p6 := fun hu => k162 p5 hu
    let p7 := of_not_ne (fun hu => k403 a4 a0 p6 hu)
    let p8 := fun hu => k224 a3 hu
    let p9 := fun hu => k391 hu
    let p10 := of_not_ne (fun hu => k74 hu p8 p9)
    let p11 := fun hu => k105 hu p10
    let p12 := fun hu => k101 hu p5
    let p13 := of_not_ne (fun hu => k6 p11 hu p12)
    k88 p7 p13
  have k518 : c 19 = 1 → c 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k513 hu a1
    let p1 := fun hu => k222 a0 hu
    let p2 := of_not_ne (fun hu => k515 hu p1 a1)
    let p3 := fun hu => k132 p2 hu
    let p4 := of_not_ne (fun hu => k38 hu p0 p3)
    let p5 := fun hu => k117 hu p4
    let p6 := fun hu => k488 hu p2
    let p7 := of_not_ne (fun hu => k9 p5 p6 hu)
    let p8 := fun hu => k113 p7 hu
    let p9 := fun hu => k220 a0 hu
    let p10 := fun hu => k370 hu p3 p9
    let p11 := fun hu => k211 a0 hu
    let p12 := fun hu => k155 hu a0
    let p13 := fun hu => k478 p8 p10 hu p11 p12
    let p14 := of_not_ne (fun hu => k507 hu a1)
    k517 p13 p8 p3 a0 p14
  have k519 : c 6 = 2 → c 22 ≠ 2 → c 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k507 hu a2)
    let p1 := fun hu => k451 hu
    let p2 := fun hu => k129 a0 hu
    let p3 := of_not_ne (fun hu => k37 p1 hu p2)
    let p4 := fun hu => k236 p3 hu
    let p5 := fun hu => k311 hu
    let p6 := fun hu => k518 hu a2
    let p7 := of_not_ne (fun hu => k33 p5 p6 hu)
    let p8 := of_not_ne (fun hu => k509 hu p4 p7 a2)
    let p9 := fun hu => k247 hu p8
    let p10 := fun hu => k252 hu p0
    let p11 := of_not_ne (fun hu => k43 p9 hu p10)
    let p12 := fun hu => k183 hu p11
    let p13 := fun hu => k217 p7 hu
    let p14 := of_not_ne (fun hu => k454 a0 p13 hu)
    let p15 := fun hu => k35 hu p14
    let p16 := fun hu => k488 hu a0
    let p17 := fun hu => k210 p7 hu
    let p18 := fun hu => k497 hu p15 p16 p17
    let p19 := fun hu => k477 hu
    let p20 := fun hu => k432 hu p18 p19
    let p21 := fun hu => k212 p7 hu
    let p22 := fun hu => k156 hu p7
    let p23 := of_not_ne (fun hu => k510 p9 p12 p20 p21 p22 hu p0)
    let p24 := fun hu => k189 p23 hu
    let p25 := fun hu => k513 hu a2
    let p26 := of_not_ne (fun hu => k38 hu p25 a1)
    let p27 := fun hu => k117 hu p26
    let p28 := of_not_ne (fun hu => k9 p27 p16 hu)
    let p29 := fun hu => k113 p28 hu
    let p30 := of_not_ne (fun hu => k31 hu p24 p29)
    let p31 := fun hu => k166 hu p30
    let p32 := of_not_ne (fun hu => k20 p31 p19 hu)
    let p33 := fun hu => k162 p32 hu
    let p34 := of_not_ne (fun hu => k403 p0 p9 p33 hu)
    let p35 := fun hu => k101 hu p32
    let p36 := of_not_ne (fun hu => k6 p20 hu p35)
    k88 p34 p36
  have k520 : c 22 ≠ 2 → c 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k507 hu a1)
    let p1 := fun hu => k519 hu a0 a1
    let p2 := of_not_ne (fun hu => k515 p1 hu a1)
    let p3 := fun hu => k289 hu p2
    let p4 := fun hu => k311 hu
    let p5 := fun hu => k518 hu a1
    let p6 := of_not_ne (fun hu => k33 p4 p5 hu)
    let p7 := fun hu => k513 hu a1
    let p8 := fun hu => k455 hu p1 p7
    let p9 := fun hu => k460 hu p1 p8
    let p10 := fun hu => k467 hu p9 p8
    let p11 := fun hu => k294 hu a1
    let p12 := of_not_ne (fun hu => k57 hu p10 p11)
    let p13 := fun hu => k295 p12 hu
    let p14 := of_not_ne (fun hu => k441 p0 hu p3 p6 p13)
    let p15 := fun hu => k477 hu
    let p16 := of_not_ne (fun hu => k38 hu p7 a0)
    let p17 := fun hu => k191 hu p16
    let p18 := fun hu => k431 hu p15 p3 p17 p6 p13
    k511 p14 p18 p6 a0 a1
  have k521 : c 41 = 2 → False := fun a0 =>
    let p0 := fun hu => k477 hu
    let p1 := of_not_ne (fun hu => k520 hu a0)
    let p2 := fun hu => k132 hu p1
    let p3 := of_not_ne (fun hu => k515 p2 hu a0)
    let p4 := fun hu => k289 hu p3
    let p5 := fun hu => k311 hu
    let p6 := fun hu => k518 hu a0
    let p7 := of_not_ne (fun hu => k33 p5 p6 hu)
    let p8 := fun hu => k119 hu p1
    let p9 := fun hu => k513 hu a0
    let p10 := fun hu => k455 hu p2 p9
    let p11 := fun hu => k460 hu p2 p10
    let p12 := fun hu => k467 hu p11 p10
    let p13 := fun hu => k294 hu a0
    let p14 := of_not_ne (fun hu => k57 hu p12 p13)
    let p15 := fun hu => k295 p14 hu
    k439 p0 p4 p7 p8 p9 p15
  have k522 : c 24 = 0 → c 19 = 2 → c 22 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k221 a1 hu
    let p1 := fun hu => k41 hu a2
    let p2 := fun hu => k410 hu p0 p1
    let p3 := fun hu => k193 hu a2
    let p4 := of_not_ne (fun hu => k26 p2 hu p3)
    let p5 := fun hu => k189 p4 hu
    let p6 := fun hu => k212 a1 hu
    let p7 := fun hu => k156 hu a1
    let p8 := of_not_ne (fun hu => k440 a0 p5 hu p2 p6 p7)
    let p9 := fun hu => k91 hu p8
    let p10 := fun hu => k132 hu a2
    let p11 := fun hu => k455 hu p10 p1
    let p12 := fun hu => k460 hu p10 p11
    let p13 := fun hu => k467 hu p12 p11
    let p14 := fun hu => k219 a1 hu
    let p15 := fun hu => k419 hu p13 p14
    let p16 := fun hu => k250 a0 hu
    let p17 := fun hu => k207 a1 hu
    let p18 := fun hu => k79 hu a1
    let p19 := fun hu => k429 p9 p15 hu p16 p17 p18
    let p20 := fun hu => k153 hu p4
    let p21 := of_not_ne (fun hu => k19 hu p20 p7)
    let p22 := fun hu => k157 p21 hu
    let p23 := fun hu => k25 p8 hu
    let p24 := fun hu => k244 a0 hu
    let p25 := of_not_ne (fun hu => k48 p24 hu p6)
    let p26 := fun hu => k262 p25 hu
    let p27 := fun hu => k426 hu p26 p2 p7
    let p28 := of_not_ne (fun hu => k327 a2 hu p2 p27)
    let p29 := fun hu => k109 p28 hu
    let p30 := of_not_ne (fun hu => k31 hu p5 p27)
    let p31 := fun hu => k111 hu p30
    let p32 := fun hu => k406 hu p22 p23 p29 p31
    let p33 := fun hu => k166 hu p30
    let p34 := fun hu => k473 p11 hu
    let p35 := of_not_ne (fun hu => k20 p33 p34 hu)
    let p36 := fun hu => k101 hu p35
    k6 p19 p32 p36
  have k523 : c 18 ≠ 2 → c 16 ≠ 0 → c 15 ≠ 0 → c 22 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k327 a3 hu a2 a0)
    let p1 := fun hu => k109 p0 hu
    let p2 := fun hu => k465 a0 hu
    let p3 := fun hu => k10 hu p0
    let p4 := fun hu => k428 hu a0 p2 p3
    k28 a1 p1 p4
  have k524 : c 18 = 2 → c 2 ≠ 1 → c 46 ≠ 2 → c 24 ≠ 0 → c 15 ≠ 0 → c 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k426 a0 hu a4 a5)
    let p1 := fun hu => k186 hu p0
    let p2 := fun hu => k361 hu p1 a3 a2
    let p3 := of_not_ne (fun hu => k4 p2 a1 hu)
    let p4 := fun hu => k477 hu
    let p5 := fun hu => k168 hu a0
    let p6 := of_not_ne (fun hu => k20 hu p4 p5)
    let p7 := fun hu => k160 p6 hu
    let p8 := of_not_ne (fun hu => k24 p7 p1 hu)
    k92 p3 p8
  have k525 : c 19 = 2 → c 22 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k132 hu a1
    let p1 := fun hu => k41 hu a1
    let p2 := fun hu => k455 hu p0 p1
    let p3 := fun hu => k460 hu p0 p2
    let p4 := fun hu => k467 hu p3 p2
    let p5 := fun hu => k219 a0 hu
    let p6 := fun hu => k419 hu p4 p5
    let p7 := fun hu => k521 hu
    let p8 := fun hu => k522 hu a0 a1
    let p9 := fun hu => k417 hu p4 p7 p8 a0
    let p10 := fun hu => k79 hu a0
    let p11 := fun hu => k420 hu p6 p9 p4 p7 p10
    let p12 := fun hu => k221 a0 hu
    let p13 := fun hu => k410 hu p12 p1
    let p14 := fun hu => k156 hu a0
    let p15 := fun hu => k524 hu p11 p9 p8 p13 p14
    let p16 := of_not_ne (fun hu => k523 p15 hu p13 a1)
    let p17 := fun hu => k29 p16 hu
    let p18 := fun hu => k215 a0 hu
    let p19 := fun hu => k207 a0 hu
    let p20 := fun hu => k193 hu a1
    let p21 := of_not_ne (fun hu => k26 p13 hu p20)
    let p22 := fun hu => k189 p21 hu
    let p23 := of_not_ne (fun hu => k31 hu p22 p15)
    let p24 := fun hu => k111 hu p23
    let p25 := fun hu => k421 hu p11 p4 p7 p8 p13 p17 p18 p19 p14 p24
    let p26 := of_not_ne (fun hu => k17 p6 hu p25)
    let p27 := fun hu => k153 hu p21
    let p28 := of_not_ne (fun hu => k19 hu p27 p14)
    let p29 := fun hu => k157 p28 hu
    let p30 := fun hu => k166 hu p23
    let p31 := fun hu => k473 p2 hu
    let p32 := of_not_ne (fun hu => k20 p30 p31 hu)
    let p33 := fun hu => k162 p32 hu
    let p34 := of_not_ne (fun hu => k409 p29 hu p33 p11 p8 p17 p24)
    let p35 := of_not_ne (fun hu => k422 p34 hu p11 p19)
    let p36 := of_not_ne (fun hu => k427 p35 hu p6 p10)
    k145 p26 p36
  have k526 : c 46 = 2 → c 2 ≠ 1 → c 22 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k521 hu
    let p1 := fun hu => k132 hu a2
    let p2 := fun hu => k41 hu a2
    let p3 := fun hu => k455 hu p1 p2
    let p4 := fun hu => k311 hu
    let p5 := fun hu => k525 hu a2
    let p6 := of_not_ne (fun hu => k33 p4 hu p5)
    let p7 := fun hu => k222 p6 hu
    let p8 := fun hu => k136 hu p6
    let p9 := fun hu => k460 hu p1 p3
    let p10 := of_not_ne (fun hu => k457 a0 hu p0 p3 p7 p8 p9)
    let p11 := fun hu => k277 p10 hu
    let p12 := of_not_ne (fun hu => k62 hu p11 p0)
    let p13 := fun hu => k292 hu p12
    let p14 := fun hu => k467 hu p9 p3
    let p15 := fun hu => k98 hu a0
    let p16 := of_not_ne (fun hu => k4 hu a1 p15)
    let p17 := fun hu => k93 p16 hu
    let p18 := fun hu => k78 hu p6
    let p19 := of_not_ne (fun hu => k388 p10 hu p17 p18)
    let p20 := fun hu => k149 p19 hu
    k57 p13 p14 p20
  have k527 : c 14 = 1 → c 24 ≠ 0 → c 47 ≠ 2 → c 29 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k186 a0 hu
    let p1 := of_not_ne (fun hu => k72 hu p0 a2)
    let p2 := fun hu => k261 hu p1
    let p3 := fun hu => k183 a0 hu
    let p4 := of_not_ne (fun hu => k43 a1 p3 hu)
    let p5 := fun hu => k246 p4 hu
    k48 p2 a3 p5
  have k528 : c 2 ≠ 1 → c 2 ≠ 2 → c 14 ≠ 1 → c 24 ≠ 0 → c 22 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k4 hu a0 a1)
    let p1 := of_not_ne (fun hu => k361 p0 a2 a3 hu)
    k526 p1 a0 a4
  have k529 : c 24 ≠ 0 → c 18 = 2 → c 22 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k132 hu a2
    let p1 := fun hu => k41 hu a2
    let p2 := fun hu => k455 hu p0 p1
    let p3 := fun hu => k473 p2 hu
    let p4 := fun hu => k168 hu a1
    let p5 := of_not_ne (fun hu => k20 hu p3 p4)
    let p6 := fun hu => k160 p5 hu
    let p7 := fun hu => k205 a1 hu
    let p8 := fun hu => k311 hu
    let p9 := fun hu => k525 hu a2
    let p10 := of_not_ne (fun hu => k33 p8 hu p9)
    let p11 := fun hu => k211 p10 hu
    let p12 := fun hu => k527 hu a0 p7 p11
    let p13 := of_not_ne (fun hu => k24 p6 p12 hu)
    let p14 := fun hu => k92 hu p13
    let p15 := of_not_ne (fun hu => k528 hu p14 p12 a0 a2)
    let p16 := fun hu => k78 hu p10
    let p17 := fun hu => k206 p10 hu
    let p18 := fun hu => k5 hu p15
    let p19 := of_not_ne (fun hu => k355 p13 p3 p18 hu)
    let p20 := fun hu => k104 p19 hu
    let p21 := of_not_ne (fun hu => k42 hu p17 p20)
    let p22 := fun hu => k241 p21 hu
    let p23 := fun hu => k94 p15 hu
    let p24 := of_not_ne (fun hu => k45 p22 p23 hu)
    let p25 := fun hu => k82 hu p24
    let p26 := of_not_ne (fun hu => k2 hu p16 p25)
    let p27 := fun hu => k75 p26 hu
    let p28 := fun hu => k460 hu p0 p2
    let p29 := fun hu => k467 hu p28 p2
    let p30 := fun hu => k521 hu
    let p31 := of_not_ne (fun hu => k420 p15 p27 hu p29 p30 p25)
    let p32 := fun hu => k222 p10 hu
    let p33 := fun hu => k136 hu p10
    let p34 := of_not_ne (fun hu => k457 p31 hu p30 p2 p32 p33 p28)
    let p35 := of_not_ne (fun hu => k388 p34 hu p22 p16)
    let p36 := fun hu => k214 p10 hu
    let p37 := of_not_ne (fun hu => k466 hu p22 p14 p32 p36 p33 p16 p28 p2 p12)
    let p38 := fun hu => k143 hu p37
    let p39 := of_not_ne (fun hu => k16 hu p33 p38)
    let p40 := fun hu => k138 p39 hu
    let p41 := fun hu => k468 hu p40 p30 p22 p14 p32 p36 p33 p28 p2 p12
    let p42 := of_not_ne (fun hu => k62 hu p41 p30)
    let p43 := fun hu => k292 hu p42
    let p44 := of_not_ne (fun hu => k57 p43 p29 hu)
    k149 p35 p44
  have k530 : c 2 = 1 → c 14 = 2 → c 46 ≠ 0 → c 22 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k97 a0 hu
    let p1 := of_not_ne (fun hu => k70 a2 p0 hu)
    let p2 := fun hu => k521 hu
    let p3 := fun hu => k132 hu a3
    let p4 := fun hu => k41 hu a3
    let p5 := fun hu => k455 hu p3 p4
    let p6 := fun hu => k311 hu
    let p7 := fun hu => k525 hu a3
    let p8 := of_not_ne (fun hu => k33 p6 hu p7)
    let p9 := fun hu => k222 p8 hu
    let p10 := fun hu => k136 hu p8
    let p11 := fun hu => k460 hu p3 p5
    let p12 := of_not_ne (fun hu => k457 p1 hu p2 p5 p9 p10 p11)
    let p13 := fun hu => k206 p8 hu
    let p14 := fun hu => k473 p5 hu
    let p15 := fun hu => k5 hu a0
    let p16 := of_not_ne (fun hu => k355 a1 p14 p15 hu)
    let p17 := fun hu => k104 p16 hu
    let p18 := of_not_ne (fun hu => k42 hu p13 p17)
    let p19 := fun hu => k241 p18 hu
    let p20 := fun hu => k78 hu p8
    let p21 := of_not_ne (fun hu => k388 p12 hu p19 p20)
    let p22 := fun hu => k277 p12 hu
    let p23 := of_not_ne (fun hu => k62 hu p22 p2)
    let p24 := fun hu => k292 hu p23
    let p25 := fun hu => k467 hu p11 p5
    let p26 := of_not_ne (fun hu => k57 p24 p25 hu)
    k149 p21 p26
  have k531 : c 14 ≠ 1 → c 18 = 2 → c 22 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k525 hu a2
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k136 hu p2
    let p4 := fun hu => k132 hu a2
    let p5 := fun hu => k41 hu a2
    let p6 := fun hu => k455 hu p4 p5
    let p7 := fun hu => k473 p6 hu
    let p8 := fun hu => k168 hu a1
    let p9 := of_not_ne (fun hu => k20 hu p7 p8)
    let p10 := fun hu => k160 p9 hu
    let p11 := of_not_ne (fun hu => k24 p10 a0 hu)
    let p12 := of_not_ne (fun hu => k529 hu a1 a2)
    let p13 := fun hu => k250 p12 hu
    let p14 := fun hu => k530 hu p11 p13 a2
    let p15 := fun hu => k92 hu p11
    let p16 := of_not_ne (fun hu => k4 hu p14 p15)
    let p17 := fun hu => k93 p16 hu
    let p18 := fun hu => k222 p2 hu
    let p19 := fun hu => k214 p2 hu
    let p20 := fun hu => k78 hu p2
    let p21 := fun hu => k460 hu p4 p6
    let p22 := of_not_ne (fun hu => k466 hu p17 p15 p18 p19 p3 p20 p21 p6 a0)
    let p23 := fun hu => k143 hu p22
    let p24 := of_not_ne (fun hu => k16 hu p3 p23)
    let p25 := fun hu => k526 hu p14 a2
    let p26 := of_not_ne (fun hu => k70 p13 hu p25)
    let p27 := fun hu => k273 hu p26
    let p28 := fun hu => k247 p12 hu
    let p29 := of_not_ne (fun hu => k50 p28 p19 hu)
    let p30 := fun hu => k268 p29 hu
    let p31 := of_not_ne (fun hu => k51 hu p27 p30)
    k138 p24 p31
  have k532 : c 32 = 0 → c 22 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k138 hu a0
    let p1 := fun hu => k311 hu
    let p2 := fun hu => k525 hu a1
    let p3 := of_not_ne (fun hu => k33 p1 hu p2)
    let p4 := fun hu => k136 hu p3
    let p5 := of_not_ne (fun hu => k16 p0 p4 hu)
    let p6 := fun hu => k132 hu a1
    let p7 := fun hu => k41 hu a1
    let p8 := fun hu => k455 hu p6 p7
    let p9 := fun hu => k460 hu p6 p8
    let p10 := fun hu => k443 p6 hu
    let p11 := fun hu => k269 a0 hu
    let p12 := fun hu => k222 p3 hu
    let p13 := of_not_ne (fun hu => k377 p9 p8 p10 hu p11 p12)
    k143 p5 p13
  have k533 : c 32 ≠ 1 → c 22 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k525 hu a1
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k214 p2 hu
    let p4 := fun hu => k532 hu a1
    let p5 := of_not_ne (fun hu => k51 p4 a0 hu)
    let p6 := fun hu => k268 hu p5
    let p7 := of_not_ne (fun hu => k50 hu p3 p6)
    let p8 := fun hu => k247 hu p7
    let p9 := fun hu => k529 p8 hu a1
    let p10 := fun hu => k224 p2 hu
    let p11 := fun hu => k391 hu
    let p12 := of_not_ne (fun hu => k74 hu p10 p11)
    let p13 := fun hu => k198 hu p12
    let p14 := of_not_ne (fun hu => k523 p9 p13 hu a1)
    let p15 := fun hu => k188 p14 hu
    let p16 := of_not_ne (fun hu => k31 p15 hu p9)
    let p17 := fun hu => k204 p16 hu
    let p18 := fun hu => k152 hu p14
    let p19 := fun hu => k155 hu p2
    let p20 := of_not_ne (fun hu => k19 p18 p19 hu)
    let p21 := fun hu => k159 p20 hu
    let p22 := of_not_ne (fun hu => k72 hu p17 p21)
    let p23 := fun hu => k185 hu p22
    let p24 := fun hu => k211 p2 hu
    let p25 := fun hu => k527 hu p8 p21 p24
    let p26 := of_not_ne (fun hu => k24 p23 p25 hu)
    let p27 := of_not_ne (fun hu => k413 p26 hu a0 p8 p6)
    let p28 := fun hu => k274 p5 hu
    let p29 := fun hu => k132 hu a1
    let p30 := fun hu => k41 hu a1
    let p31 := fun hu => k455 hu p29 p30
    let p32 := fun hu => k460 hu p29 p31
    let p33 := fun hu => k467 hu p32 p31
    let p34 := fun hu => k521 hu
    let p35 := fun hu => k206 p2 hu
    let p36 := fun hu => k473 p31 hu
    let p37 := fun hu => k361 hu p25 p8 p28
    let p38 := of_not_ne (fun hu => k355 p26 p36 p37 hu)
    let p39 := fun hu => k104 p38 hu
    let p40 := of_not_ne (fun hu => k42 hu p35 p39)
    let p41 := fun hu => k241 p40 hu
    let p42 := fun hu => k94 p27 hu
    let p43 := of_not_ne (fun hu => k45 p41 p42 hu)
    let p44 := fun hu => k82 hu p43
    let p45 := of_not_ne (fun hu => k420 p27 hu p28 p33 p34 p44)
    let p46 := of_not_ne (fun hu => k458 p27 p28 hu p41)
    let p47 := fun hu => k78 hu p2
    let p48 := of_not_ne (fun hu => k388 p46 hu p41 p47)
    k18 p45 p48
  have k534 : c 2 = 1 → c 14 = 2 → c 22 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k530 a0 a1 hu a2)
    let p1 := fun hu => k71 p0 hu
    let p2 := of_not_ne (fun hu => k533 hu a2)
    let p3 := fun hu => k270 p2 hu
    let p4 := fun hu => k521 hu
    let p5 := of_not_ne (fun hu => k62 hu p3 p4)
    let p6 := fun hu => k292 hu p5
    let p7 := fun hu => k132 hu a2
    let p8 := fun hu => k41 hu a2
    let p9 := fun hu => k455 hu p7 p8
    let p10 := fun hu => k460 hu p7 p9
    let p11 := fun hu => k467 hu p10 p9
    let p12 := of_not_ne (fun hu => k57 p6 p11 hu)
    let p13 := fun hu => k149 hu p12
    let p14 := fun hu => k311 hu
    let p15 := fun hu => k525 hu a2
    let p16 := of_not_ne (fun hu => k33 p14 hu p15)
    let p17 := fun hu => k206 p16 hu
    let p18 := fun hu => k473 p9 hu
    let p19 := fun hu => k5 hu a0
    let p20 := of_not_ne (fun hu => k355 a1 p18 p19 hu)
    let p21 := fun hu => k104 p20 hu
    let p22 := of_not_ne (fun hu => k42 hu p17 p21)
    let p23 := fun hu => k241 p22 hu
    let p24 := fun hu => k78 hu p16
    let p25 := fun hu => k388 hu p13 p23 p24
    k458 a0 p1 p25 p23
  have k535 : c 14 ≠ 1 → c 22 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k531 a0 hu a1
    let p1 := fun hu => k311 hu
    let p2 := fun hu => k525 hu a1
    let p3 := of_not_ne (fun hu => k33 p1 hu p2)
    let p4 := fun hu => k224 p3 hu
    let p5 := fun hu => k391 hu
    let p6 := of_not_ne (fun hu => k74 hu p4 p5)
    let p7 := fun hu => k198 hu p6
    let p8 := of_not_ne (fun hu => k523 p0 p7 hu a1)
    let p9 := fun hu => k188 p8 hu
    let p10 := of_not_ne (fun hu => k31 p9 hu p0)
    let p11 := fun hu => k204 p10 hu
    let p12 := fun hu => k152 hu p8
    let p13 := fun hu => k155 hu p3
    let p14 := of_not_ne (fun hu => k19 p12 p13 hu)
    let p15 := fun hu => k159 p14 hu
    let p16 := of_not_ne (fun hu => k72 hu p11 p15)
    let p17 := fun hu => k185 hu p16
    let p18 := of_not_ne (fun hu => k24 p17 a0 hu)
    let p19 := fun hu => k534 hu p18 a1
    let p20 := fun hu => k92 hu p18
    let p21 := of_not_ne (fun hu => k4 hu p19 p20)
    let p22 := fun hu => k96 p21 hu
    let p23 := of_not_ne (fun hu => k533 hu a1)
    let p24 := fun hu => k273 p23 hu
    let p25 := fun hu => k270 p23 hu
    let p26 := fun hu => k521 hu
    let p27 := of_not_ne (fun hu => k62 hu p25 p26)
    let p28 := fun hu => k292 hu p27
    let p29 := fun hu => k132 hu a1
    let p30 := fun hu => k41 hu a1
    let p31 := fun hu => k455 hu p29 p30
    let p32 := fun hu => k460 hu p29 p31
    let p33 := fun hu => k467 hu p32 p31
    let p34 := of_not_ne (fun hu => k57 p28 p33 hu)
    let p35 := fun hu => k149 hu p34
    let p36 := fun hu => k93 p21 hu
    let p37 := fun hu => k78 hu p3
    let p38 := fun hu => k388 hu p35 p36 p37
    let p39 := fun hu => k222 p3 hu
    let p40 := fun hu => k136 hu p3
    let p41 := fun hu => k457 hu p38 p26 p31 p39 p40 p32
    k70 p22 p24 p41
  have k536 : c 22 = 2 → False := fun a0 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k525 hu a0
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k155 hu p2
    let p4 := of_not_ne (fun hu => k535 hu a0)
    let p5 := of_not_ne (fun hu => k533 hu a0)
    let p6 := fun hu => k273 p5 hu
    let p7 := fun hu => k91 hu p4
    let p8 := fun hu => k526 hu p7 a0
    let p9 := of_not_ne (fun hu => k70 hu p6 p8)
    let p10 := fun hu => k250 hu p9
    let p11 := fun hu => k211 p2 hu
    let p12 := of_not_ne (fun hu => k527 p4 p10 hu p11)
    let p13 := fun hu => k159 hu p12
    let p14 := of_not_ne (fun hu => k19 hu p3 p13)
    let p15 := fun hu => k529 p10 hu a0
    let p16 := fun hu => k224 p2 hu
    let p17 := fun hu => k391 hu
    let p18 := of_not_ne (fun hu => k74 hu p16 p17)
    let p19 := fun hu => k198 hu p18
    let p20 := of_not_ne (fun hu => k523 p15 p19 hu a0)
    k152 p14 p20
  have k537 : c 42 ≠ 2 → c 38 ≠ 1 → c 6 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k451 hu
    let p1 := fun hu => k362 hu a0 a1
    let p2 := fun hu => k536 hu
    let p3 := fun hu => k353 hu p2 a2
    let p4 := of_not_ne (fun hu => k44 hu p1 p3)
    let p5 := fun hu => k253 p4 hu
    let p6 := of_not_ne (fun hu => k64 p5 hu a0)
    let p7 := fun hu => k236 hu p6
    let p8 := fun hu => k133 hu p4
    let p9 := of_not_ne (fun hu => k13 p8 a2 hu)
    let p10 := fun hu => k129 p9 hu
    k37 p0 p7 p10
  have k538 : c 15 = 0 → c 46 = 0 → c 46 ≠ 2 → c 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k279 hu a1
    let p1 := fun hu => k311 hu
    let p2 := fun hu => k536 hu
    let p3 := of_not_ne (fun hu => k370 a0 p2 hu)
    let p4 := fun hu => k220 hu p3
    let p5 := of_not_ne (fun hu => k33 p1 p4 hu)
    let p6 := fun hu => k210 p5 hu
    let p7 := fun hu => k191 a0 hu
    let p8 := of_not_ne (fun hu => k38 p7 hu p2)
    let p9 := fun hu => k508 hu p6 p8
    let p10 := fun hu => k477 hu
    let p11 := fun hu => k432 hu p9 p10
    let p12 := fun hu => k96 hu a1
    let p13 := of_not_ne (fun hu => k4 p12 a3 hu)
    let p14 := fun hu => k89 p13 hu
    let p15 := of_not_ne (fun hu => k6 p11 hu p14)
    let p16 := fun hu => k103 p15 hu
    let p17 := fun hu => k207 p5 hu
    let p18 := of_not_ne (fun hu => k42 hu p16 p17)
    let p19 := fun hu => k241 p18 hu
    let p20 := fun hu => k396 hu a2 p19 a3
    let p21 := of_not_ne (fun hu => k52 p0 p20 hu)
    let p22 := fun hu => k146 hu p21
    let p23 := fun hu => k95 p13 hu
    let p24 := of_not_ne (fun hu => k45 p19 hu p23)
    let p25 := fun hu => k81 hu p24
    let p26 := fun hu => k79 hu p5
    let p27 := of_not_ne (fun hu => k2 hu p25 p26)
    let p28 := fun hu => k75 p27 hu
    let p29 := of_not_ne (fun hu => k17 p28 hu p22)
    let p30 := fun hu => k148 p29 hu
    let p31 := fun hu => k131 hu p8
    let p32 := of_not_ne (fun hu => k537 hu p30 p31)
    let p33 := fun hu => k297 hu p32
    let p34 := fun hu => k151 p29 hu
    let p35 := of_not_ne (fun hu => k394 p22 p0 p33 hu p34)
    let p36 := fun hu => k283 hu p35
    let p37 := fun hu => k287 hu p32
    let p38 := of_not_ne (fun hu => k55 hu p36 p37)
    let p39 := fun hu => k451 hu
    let p40 := fun hu => k237 hu p32
    let p41 := of_not_ne (fun hu => k37 p39 hu p40)
    let p42 := fun hu => k239 p41 hu
    let p43 := fun hu => k223 p5 hu
    let p44 := of_not_ne (fun hu => k69 hu p42 p43)
    k288 p38 p44
  have k539 : c 42 = 2 → c 38 ≠ 1 → c 24 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k297 hu a0
    let p1 := of_not_ne (fun hu => k57 hu a1 p0)
    let p2 := fun hu => k292 p1 hu
    let p3 := fun hu => k507 a3 hu
    let p4 := of_not_ne (fun hu => k62 p2 hu p3)
    let p5 := fun hu => k283 hu p4
    let p6 := fun hu => k287 hu a0
    let p7 := of_not_ne (fun hu => k55 hu p5 p6)
    let p8 := fun hu => k288 p7 hu
    let p9 := fun hu => k451 hu
    let p10 := fun hu => k237 hu a0
    let p11 := of_not_ne (fun hu => k37 p9 hu p10)
    let p12 := fun hu => k239 p11 hu
    let p13 := fun hu => k311 hu
    let p14 := fun hu => k336 p4 p6 a3 a2 hu
    let p15 := of_not_ne (fun hu => k33 p13 p14 hu)
    let p16 := fun hu => k223 p15 hu
    k69 p8 p12 p16
  have k540 : c 19 = 2 → c 36 ≠ 1 → c 42 ≠ 0 → c 6 = 1 → c 18 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k131 a3 hu
    let p1 := fun hu => k15 a3 hu
    let p2 := fun hu => k525 a0 hu
    let p3 := fun hu => k465 a4 hu
    let p4 := fun hu => k431 hu p3 a1 a5 a0 a2
    k481 p0 p1 a4 a1 a0 a5 p2 a2 p4
  have k541 : c 38 = 0 → c 38 ≠ 1 → c 18 ≠ 2 → c 15 ≠ 0 → c 24 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k292 a0 hu
    let p2 := fun hu => k507 a5 hu
    let p3 := of_not_ne (fun hu => k62 p1 hu p2)
    let p4 := fun hu => k283 hu p3
    let p5 := fun hu => k295 a0 hu
    let p6 := fun hu => k539 hu a1 a4 a5
    let p7 := of_not_ne (fun hu => k537 p6 a1 hu)
    let p8 := fun hu => k540 hu p4 p5 p7 a2 a3
    let p9 := of_not_ne (fun hu => k33 p0 hu p8)
    let p10 := fun hu => k224 p9 hu
    let p11 := fun hu => k378 a5 hu
    let p12 := of_not_ne (fun hu => k74 hu p10 p11)
    let p13 := fun hu => k198 hu p12
    let p14 := fun hu => k451 hu
    let p15 := of_not_ne (fun hu => k64 p5 hu p6)
    let p16 := fun hu => k236 hu p15
    let p17 := fun hu => k14 hu p7
    let p18 := fun hu => k536 hu
    let p19 := fun hu => k216 p9 hu
    let p20 := of_not_ne (fun hu => k339 p14 p16 p17 p18 hu p19)
    let p21 := fun hu => k109 p20 hu
    let p22 := fun hu => k465 a2 hu
    let p23 := fun hu => k131 p7 hu
    let p24 := fun hu => k433 a2 hu p22 a3 p23
    k28 p13 p21 p24
  have k542 : c 19 = 1 → c 6 = 1 → c 15 ≠ 0 → c 24 ≠ 0 → c 14 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k15 a1 hu
    let p1 := fun hu => k443 p0 hu
    let p2 := fun hu => k128 a1 hu
    let p3 := fun hu => k14 hu a1
    let p4 := fun hu => k536 hu
    let p5 := fun hu => k216 a0 hu
    let p6 := of_not_ne (fun hu => k339 p1 p2 p3 p4 hu p5)
    let p7 := fun hu => k211 a0 hu
    let p8 := of_not_ne (fun hu => k527 a4 a3 hu p7)
    let p9 := fun hu => k73 hu p8
    let p10 := fun hu => k224 a0 hu
    let p11 := fun hu => k351 a4 a3 hu
    let p12 := of_not_ne (fun hu => k74 hu p10 p11)
    let p13 := fun hu => k105 hu p12
    let p14 := fun hu => k25 a4 hu
    let p15 := fun hu => k91 hu a4
    let p16 := fun hu => k131 a1 hu
    let p17 := of_not_ne (fun hu => k38 hu p16 p4)
    let p18 := fun hu => k117 hu p17
    let p19 := of_not_ne (fun hu => k409 p9 p13 p14 p15 a3 hu p18)
    k109 p6 p19
  have k543 : c 38 ≠ 1 → c 18 ≠ 2 → c 46 = 0 → c 46 ≠ 2 → c 14 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k250 hu a2
    let p2 := fun hu => k539 hu a0 p1 a3
    let p3 := of_not_ne (fun hu => k537 p2 a0 hu)
    let p4 := fun hu => k91 hu a4
    let p5 := fun hu => k538 hu a2 a3 p4
    let p6 := fun hu => k542 hu p3 p5 p1 a4
    let p7 := of_not_ne (fun hu => k33 p0 p6 hu)
    let p8 := fun hu => k219 p7 hu
    let p9 := fun hu => k419 hu a0 p8
    let p10 := fun hu => k541 hu a0 a1 p5 p1 a3
    let p11 := of_not_ne (fun hu => k57 p10 a0 hu)
    let p12 := fun hu => k149 hu p11
    let p13 := of_not_ne (fun hu => k17 p9 hu p12)
    let p14 := fun hu => k145 p13 hu
    let p15 := fun hu => k79 hu p7
    let p16 := fun hu => k427 hu p14 p9 p15
    let p17 := fun hu => k207 p7 hu
    let p18 := fun hu => k422 hu p16 p4 p17
    let p19 := fun hu => k161 hu a4
    let p20 := fun hu => k425 hu p18 p19
    let p21 := fun hu => k131 p3 hu
    let p22 := fun hu => k433 a1 hu p19 p5 p21
    let p23 := of_not_ne (fun hu => k28 p20 hu p22)
    let p24 := fun hu => k196 p23 hu
    let p25 := fun hu => k210 p7 hu
    let p26 := of_not_ne (fun hu => k47 hu p24 p25)
    let p27 := fun hu => k226 hu p26
    let p28 := fun hu => k125 p3 hu
    let p29 := fun hu => k536 hu
    let p30 := of_not_ne (fun hu => k38 hu p21 p29)
    let p31 := fun hu => k117 hu p30
    let p32 := fun hu => k109 hu p23
    let p33 := of_not_ne (fun hu => k9 p31 p32 hu)
    let p34 := fun hu => k116 p33 hu
    k34 p27 p28 p34
  have k544 : c 27 ≠ 0 → c 0 ≠ 2 → c 8 ≠ 1 → c 46 = 0 → c 46 ≠ 2 → c 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k279 hu a3
    let p1 := fun hu => k396 hu a4 a0 a5
    let p2 := of_not_ne (fun hu => k52 p0 p1 hu)
    let p3 := fun hu => k146 hu p2
    let p4 := of_not_ne (fun hu => k17 hu a2 p3)
    let p5 := fun hu => k75 hu p4
    let p6 := fun hu => k96 hu a3
    let p7 := of_not_ne (fun hu => k4 p6 a5 hu)
    let p8 := fun hu => k95 p7 hu
    let p9 := of_not_ne (fun hu => k45 a0 hu p8)
    let p10 := fun hu => k81 hu p9
    k2 p5 p10 a1
  have k545 : c 19 = 2 → c 38 = 1 → c 46 = 0 → c 46 ≠ 2 → c 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k79 hu a0
    let p1 := fun hu => k148 hu a1
    let p2 := of_not_ne (fun hu => k544 hu p0 p1 a2 a3 a4)
    let p3 := fun hu => k241 hu p2
    let p4 := fun hu => k207 a0 hu
    let p5 := of_not_ne (fun hu => k42 p3 hu p4)
    let p6 := fun hu => k103 hu p5
    let p7 := fun hu => k96 hu a2
    let p8 := of_not_ne (fun hu => k4 p7 a4 hu)
    let p9 := fun hu => k89 p8 hu
    let p10 := of_not_ne (fun hu => k6 hu p6 p9)
    let p11 := fun hu => k477 hu
    let p12 := of_not_ne (fun hu => k432 p10 hu p11)
    let p13 := fun hu => k210 a0 hu
    let p14 := fun hu => k508 p12 p13 hu
    let p15 := of_not_ne (fun hu => k487 hu p14 a1)
    let p16 := fun hu => k217 a0 hu
    let p17 := fun hu => k488 hu p15
    let p18 := of_not_ne (fun hu => k497 p12 hu p17 p13)
    let p19 := fun hu => k35 p18 hu
    k454 p15 p16 p19
  have k546 : c 38 = 1 → c 46 = 0 → c 46 ≠ 2 → c 2 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k545 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => k33 p0 hu p1)
    let p3 := fun hu => k78 hu p2
    let p4 := fun hu => k325 hu
    let p5 := fun hu => k178 hu a0
    let p6 := of_not_ne (fun hu => k23 p4 p5 hu)
    let p7 := fun hu => k58 hu a0
    let p8 := fun hu => k218 p2 hu
    let p9 := of_not_ne (fun hu => k348 p6 hu p7 p8)
    let p10 := fun hu => k77 hu p9
    let p11 := of_not_ne (fun hu => k2 hu p3 p10)
    let p12 := fun hu => k148 hu a0
    let p13 := of_not_ne (fun hu => k544 hu p10 p12 a1 a2 a3)
    k80 p11 p13
  have k547 : c 46 = 0 → c 46 ≠ 2 → c 14 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k91 hu a2
    let p1 := fun hu => k546 hu a0 a1 p0
    let p2 := of_not_ne (fun hu => k543 p1 hu a0 a1 a2)
    let p3 := fun hu => k186 a2 hu
    let p4 := fun hu => k538 hu a0 a1 p0
    let p5 := of_not_ne (fun hu => k426 p2 p3 p4 hu)
    let p6 := fun hu => k311 hu
    let p7 := fun hu => k250 hu a0
    let p8 := fun hu => k539 hu p1 p7 a1
    let p9 := of_not_ne (fun hu => k537 p8 p1 hu)
    let p10 := fun hu => k542 hu p9 p4 p7 a2
    let p11 := of_not_ne (fun hu => k33 p6 p10 hu)
    k156 p5 p11
  have k548 : c 18 = 2 → c 19 = 1 → c 32 ≠ 1 → c 14 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k205 a0 hu
    let p1 := fun hu => k211 a1 hu
    let p2 := of_not_ne (fun hu => k527 a3 hu p0 p1)
    let p3 := fun hu => k247 p2 hu
    let p4 := fun hu => k214 a1 hu
    let p5 := of_not_ne (fun hu => k50 p3 p4 hu)
    let p6 := fun hu => k268 p5 hu
    let p7 := of_not_ne (fun hu => k51 hu a2 p6)
    let p8 := fun hu => k269 p7 hu
    let p9 := fun hu => k518 a1 hu
    let p10 := of_not_ne (fun hu => k62 p8 hu p9)
    let p11 := fun hu => k283 hu p10
    let p12 := fun hu => k138 hu p7
    let p13 := fun hu => k136 hu a1
    let p14 := of_not_ne (fun hu => k16 p12 p13 hu)
    let p15 := fun hu => k143 p14 hu
    let p16 := of_not_ne (fun hu => k55 hu p11 p15)
    let p17 := fun hu => k448 a0 hu
    let p18 := fun hu => k222 a1 hu
    let p19 := of_not_ne (fun hu => k367 p16 p17 hu p18)
    let p20 := fun hu => k533 a2 hu
    let p21 := fun hu => k220 a1 hu
    let p22 := fun hu => k370 hu p20 p21
    let p23 := fun hu => k190 hu a0
    let p24 := of_not_ne (fun hu => k26 p22 hu p23)
    let p25 := fun hu => k192 p24 hu
    let p26 := of_not_ne (fun hu => k38 hu p25 p20)
    let p27 := fun hu => k117 hu p26
    let p28 := fun hu => k113 hu a0
    let p29 := of_not_ne (fun hu => k9 p27 hu p28)
    let p30 := fun hu => k115 p29 hu
    let p31 := fun hu => k109 p29 hu
    let p32 := fun hu => k464 hu p30 p31
    let p33 := fun hu => k130 hu p26
    let p34 := of_not_ne (fun hu => k13 p33 hu p32)
    let p35 := fun hu => k134 p34 hu
    k460 p19 p32 p35
  have k549 : c 19 = 1 → c 38 ≠ 1 → c 46 ≠ 2 → c 14 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k536 hu
    let p1 := fun hu => k220 a0 hu
    let p2 := fun hu => k370 hu p0 p1
    let p3 := fun hu => k547 hu a2 a3
    let p4 := of_not_ne (fun hu => k70 p3 hu a2)
    let p5 := fun hu => k273 hu p4
    let p6 := fun hu => k548 hu a0 p5 a3
    let p7 := fun hu => k155 hu a0
    let p8 := fun hu => k398 hu p2 p6 p7
    let p9 := fun hu => k25 a3 hu
    let p10 := fun hu => k211 a0 hu
    let p11 := fun hu => k401 hu p8 p9 p10
    let p12 := fun hu => k539 hu a1 p11 a2
    let p13 := fun hu => k542 a0 hu p2 p11 a3
    k537 p12 a1 p13
  have k550 : c 6 = 1 → c 18 ≠ 2 → c 16 ≠ 0 → c 40 ≠ 2 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k465 a1 hu
    let p1 := fun hu => k131 a0 hu
    let p2 := fun hu => k410 hu a3 p1
    let p3 := fun hu => k523 a1 a2 p2 hu
    let p4 := of_not_ne (fun hu => k38 hu p1 p3)
    let p5 := fun hu => k117 hu p4
    let p6 := fun hu => k428 hu a1 p0 p5
    let p7 := of_not_ne (fun hu => k28 a2 hu p6)
    let p8 := fun hu => k196 p7 hu
    let p9 := of_not_ne (fun hu => k47 hu p8 a4)
    let p10 := fun hu => k226 hu p9
    let p11 := fun hu => k125 a0 hu
    let p12 := fun hu => k109 hu p7
    let p13 := of_not_ne (fun hu => k9 p5 p12 hu)
    let p14 := fun hu => k116 p13 hu
    k34 p10 p11 p14
  have k551 : c 42 = 2 → c 45 ≠ 2 → c 38 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k451 hu
    let p1 := fun hu => k237 hu a0
    let p2 := of_not_ne (fun hu => k37 p0 hu p1)
    let p3 := fun hu => k239 p2 hu
    let p4 := of_not_ne (fun hu => k69 hu p3 a1)
    let p5 := fun hu => k288 hu p4
    let p6 := fun hu => k297 hu a0
    let p7 := of_not_ne (fun hu => k57 hu a2 p6)
    let p8 := fun hu => k292 p7 hu
    let p9 := fun hu => k521 hu
    let p10 := of_not_ne (fun hu => k62 p8 hu p9)
    let p11 := fun hu => k283 hu p10
    let p12 := fun hu => k287 hu a0
    k55 p5 p11 p12
  have k552 : c 38 ≠ 1 → c 46 ≠ 2 → c 14 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k549 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => k33 p0 p1 hu)
    let p3 := fun hu => k223 p2 hu
    let p4 := fun hu => k551 hu p3 a0
    let p5 := of_not_ne (fun hu => k537 p4 a0 hu)
    let p6 := fun hu => k91 hu a2
    let p7 := fun hu => k219 p2 hu
    let p8 := fun hu => k419 hu a0 p7
    let p9 := fun hu => k547 hu a1 a2
    let p10 := fun hu => k207 p2 hu
    let p11 := fun hu => k79 hu p2
    let p12 := fun hu => k429 p6 p8 hu p9 p10 p11
    let p13 := fun hu => k161 hu a2
    let p14 := fun hu => k425 hu p12 p13
    let p15 := fun hu => k221 p2 hu
    let p16 := fun hu => k210 p2 hu
    let p17 := of_not_ne (fun hu => k550 p5 hu p14 p15 p16)
    let p18 := fun hu => k186 a2 hu
    let p19 := fun hu => k131 p5 hu
    let p20 := fun hu => k410 hu p15 p19
    let p21 := fun hu => k156 hu p2
    k426 p17 p18 p20 p21
  have k553 : c 46 ≠ 2 → c 14 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k552 hu a0 a1)
    let p1 := fun hu => k148 hu p0
    let p2 := fun hu => k293 p0 hu
    let p3 := fun hu => k507 a0 hu
    let p4 := of_not_ne (fun hu => k62 hu p2 p3)
    let p5 := fun hu => k276 hu p4
    let p6 := fun hu => k547 hu a0 a1
    let p7 := of_not_ne (fun hu => k70 p6 hu a0)
    let p8 := fun hu => k280 hu p7
    let p9 := of_not_ne (fun hu => k52 p5 p8 hu)
    let p10 := fun hu => k146 hu p9
    let p11 := of_not_ne (fun hu => k17 hu p1 p10)
    let p12 := fun hu => k75 hu p11
    let p13 := fun hu => k311 hu
    let p14 := fun hu => k325 hu
    let p15 := fun hu => k178 hu p0
    let p16 := of_not_ne (fun hu => k23 p14 p15 hu)
    let p17 := fun hu => k58 hu p0
    let p18 := of_not_ne (fun hu => k348 p16 p10 p17 hu)
    let p19 := fun hu => k218 hu p18
    let p20 := of_not_ne (fun hu => k33 p13 p19 hu)
    let p21 := fun hu => k79 hu p20
    let p22 := of_not_ne (fun hu => k2 p12 hu p21)
    let p23 := fun hu => k81 p22 hu
    let p24 := fun hu => k260 hu p9
    let p25 := of_not_ne (fun hu => k45 hu p23 p24)
    let p26 := fun hu => k241 hu p25
    let p27 := fun hu => k207 p20 hu
    let p28 := of_not_ne (fun hu => k42 p26 hu p27)
    let p29 := fun hu => k103 hu p28
    let p30 := fun hu => k93 hu p25
    let p31 := fun hu => k91 hu a1
    let p32 := of_not_ne (fun hu => k4 p30 p31 hu)
    let p33 := fun hu => k89 p32 hu
    let p34 := of_not_ne (fun hu => k6 hu p29 p33)
    let p35 := fun hu => k161 hu a1
    let p36 := of_not_ne (fun hu => k432 p34 hu p35)
    let p37 := fun hu => k210 p20 hu
    let p38 := fun hu => k508 p36 p37 hu
    let p39 := of_not_ne (fun hu => k487 hu p38 p0)
    let p40 := fun hu => k217 p20 hu
    let p41 := fun hu => k488 hu p39
    let p42 := of_not_ne (fun hu => k497 p36 hu p41 p37)
    let p43 := fun hu => k35 p42 hu
    k454 p39 p40 p43
  have k554 : c 19 = 2 → c 14 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k223 a0 hu
    let p1 := of_not_ne (fun hu => k553 hu a1)
    let p2 := fun hu => k25 a1 hu
    let p3 := fun hu => k91 hu a1
    let p4 := of_not_ne (fun hu => k403 p1 hu p2 p3)
    let p5 := fun hu => k247 p4 hu
    let p6 := fun hu => k215 a0 hu
    let p7 := of_not_ne (fun hu => k50 p5 hu p6)
    let p8 := fun hu => k267 p7 hu
    let p9 := fun hu => k274 hu p1
    let p10 := of_not_ne (fun hu => k51 hu p8 p9)
    let p11 := fun hu => k269 p10 hu
    let p12 := fun hu => k521 hu
    let p13 := of_not_ne (fun hu => k62 p11 hu p12)
    let p14 := fun hu => k293 hu p13
    let p15 := fun hu => k551 hu p0 p14
    let p16 := of_not_ne (fun hu => k537 p15 p14 hu)
    let p17 := fun hu => k98 hu p1
    let p18 := of_not_ne (fun hu => k4 hu p3 p17)
    let p19 := fun hu => k87 p18 hu
    let p20 := fun hu => k161 hu a1
    let p21 := fun hu => k425 hu p19 p20
    let p22 := fun hu => k221 a0 hu
    let p23 := fun hu => k210 a0 hu
    let p24 := of_not_ne (fun hu => k550 p16 hu p21 p22 p23)
    let p25 := fun hu => k186 a1 hu
    let p26 := fun hu => k131 p16 hu
    let p27 := fun hu => k410 hu p22 p26
    let p28 := fun hu => k156 hu a0
    k426 p24 p25 p27 p28
  have k555 : c 14 = 1 → False := fun a0 =>
    let p0 := fun hu => k536 hu
    let p1 := fun hu => k311 hu
    let p2 := fun hu => k554 hu a0
    let p3 := of_not_ne (fun hu => k33 p1 hu p2)
    let p4 := fun hu => k220 p3 hu
    let p5 := fun hu => k370 hu p0 p4
    let p6 := of_not_ne (fun hu => k553 hu a0)
    let p7 := fun hu => k25 a0 hu
    let p8 := fun hu => k91 hu a0
    let p9 := of_not_ne (fun hu => k403 p6 hu p7 p8)
    let p10 := fun hu => k211 p3 hu
    let p11 := fun hu => k155 hu p3
    let p12 := of_not_ne (fun hu => k478 hu p5 p9 p10 p11)
    let p13 := of_not_ne (fun hu => k548 p12 p3 hu a0)
    let p14 := fun hu => k270 p13 hu
    let p15 := fun hu => k521 hu
    let p16 := of_not_ne (fun hu => k62 hu p14 p15)
    let p17 := fun hu => k292 hu p16
    let p18 := fun hu => k190 hu p12
    let p19 := of_not_ne (fun hu => k26 p5 hu p18)
    let p20 := fun hu => k192 p19 hu
    let p21 := of_not_ne (fun hu => k38 hu p20 p0)
    let p22 := fun hu => k117 hu p21
    let p23 := fun hu => k113 hu p12
    let p24 := of_not_ne (fun hu => k9 p22 hu p23)
    let p25 := fun hu => k115 p24 hu
    let p26 := fun hu => k109 p24 hu
    let p27 := fun hu => k464 hu p25 p26
    let p28 := fun hu => k487 p27 p20 hu
    let p29 := fun hu => k276 hu p16
    let p30 := fun hu => k281 hu p6
    let p31 := of_not_ne (fun hu => k52 p29 hu p30)
    let p32 := fun hu => k98 hu p6
    let p33 := of_not_ne (fun hu => k4 hu p8 p32)
    let p34 := fun hu => k93 p33 hu
    let p35 := fun hu => k78 hu p3
    let p36 := of_not_ne (fun hu => k388 p31 hu p34 p35)
    let p37 := fun hu => k149 p36 hu
    k57 p17 p28 p37
  have k556 : c 27 = 0 → c 14 = 2 → c 23 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k477 hu
    let p1 := fun hu => k93 hu a0
    let p2 := fun hu => k241 hu a0
    let p3 := of_not_ne (fun hu => k42 p2 a2 hu)
    let p4 := fun hu => k104 hu p3
    k355 a1 p0 p1 p4
  have k557 : c 41 = 0 → c 6 ≠ 0 → c 38 ≠ 1 → c 19 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k292 hu a0
    let p1 := of_not_ne (fun hu => k57 p0 a2 hu)
    let p2 := fun hu => k149 hu p1
    let p3 := fun hu => k476 a0 hu
    let p4 := fun hu => k224 a3 hu
    let p5 := fun hu => k391 hu
    let p6 := of_not_ne (fun hu => k74 hu p4 p5)
    let p7 := fun hu => k198 hu p6
    let p8 := fun hu => k451 hu
    let p9 := fun hu => k297 p1 hu
    let p10 := of_not_ne (fun hu => k537 p9 a2 hu)
    let p11 := fun hu => k128 p10 hu
    let p12 := fun hu => k536 hu
    let p13 := fun hu => k216 a3 hu
    let p14 := of_not_ne (fun hu => k339 p8 p11 a1 p12 hu p13)
    let p15 := fun hu => k109 p14 hu
    let p16 := of_not_ne (fun hu => k28 p7 p15 hu)
    let p17 := fun hu => k165 hu p16
    let p18 := of_not_ne (fun hu => k20 hu p3 p17)
    let p19 := fun hu => k160 p18 hu
    let p20 := fun hu => k555 hu
    let p21 := of_not_ne (fun hu => k24 p19 p20 hu)
    let p22 := fun hu => k206 a3 hu
    let p23 := fun hu => k556 hu p21 p22
    let p24 := fun hu => k78 hu a3
    let p25 := fun hu => k388 hu p2 p23 p24
    let p26 := fun hu => k63 a0 hu
    let p27 := fun hu => k362 hu p9 a2
    let p28 := fun hu => k222 a3 hu
    let p29 := fun hu => k136 hu a3
    let p30 := fun hu => k457 hu p25 p26 p27 p28 p29 p9
    let p31 := fun hu => k458 hu p30 p25 p23
    let p32 := fun hu => k92 hu p21
    let p33 := of_not_ne (fun hu => k4 hu p31 p32)
    let p34 := of_not_ne (fun hu => k361 p33 p20 hu p30)
    let p35 := fun hu => k247 p34 hu
    let p36 := fun hu => k214 a3 hu
    let p37 := of_not_ne (fun hu => k50 p35 p36 hu)
    let p38 := fun hu => k269 hu a0
    let p39 := fun hu => k96 p33 hu
    let p40 := of_not_ne (fun hu => k70 p39 hu p30)
    let p41 := fun hu => k273 hu p40
    let p42 := of_not_ne (fun hu => k51 p38 p41 hu)
    k268 p37 p42
  have k558 : c 42 = 2 → c 22 = 0 → c 38 ≠ 1 → c 19 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k117 hu a1
    let p1 := fun hu => k130 hu a1
    let p2 := fun hu => k451 hu
    let p3 := fun hu => k237 hu a0
    let p4 := of_not_ne (fun hu => k37 p2 hu p3)
    let p5 := fun hu => k128 hu p4
    let p6 := of_not_ne (fun hu => k13 p1 p5 hu)
    let p7 := fun hu => k488 hu p6
    let p8 := of_not_ne (fun hu => k9 p0 p7 hu)
    let p9 := fun hu => k113 p8 hu
    let p10 := fun hu => k191 hu a1
    let p11 := fun hu => k211 a3 hu
    let p12 := fun hu => k155 hu a3
    let p13 := fun hu => k478 p9 p10 hu p11 p12
    let p14 := fun hu => k40 a1 hu
    let p15 := fun hu => k517 p13 p9 p14 a3 hu
    k539 a0 a2 p13 p15
  have k559 : c 2 = 2 → c 16 ≠ 1 → c 4 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k89 a0 hu
    let p1 := of_not_ne (fun hu => k6 a3 hu p0)
    let p2 := fun hu => k98 a0 hu
    let p3 := fun hu => k553 p2 hu
    let p4 := fun hu => k92 a0 hu
    let p5 := of_not_ne (fun hu => k24 hu p3 p4)
    let p6 := fun hu => k185 p5 hu
    k406 p1 p6 p4 a1 a2
  have k560 : c 22 = 0 → c 38 ≠ 1 → c 19 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k39 a0 hu
    let p1 := fun hu => k475 p0 hu
    let p2 := fun hu => k224 a2 hu
    let p3 := fun hu => k391 hu
    let p4 := of_not_ne (fun hu => k74 hu p2 p3)
    let p5 := fun hu => k198 hu p4
    let p6 := fun hu => k451 hu
    let p7 := fun hu => k558 hu a0 a1 a2
    let p8 := of_not_ne (fun hu => k537 p7 a1 hu)
    let p9 := fun hu => k128 p8 hu
    let p10 := fun hu => k130 hu a0
    let p11 := fun hu => k40 a0 hu
    let p12 := fun hu => k216 a2 hu
    let p13 := of_not_ne (fun hu => k339 p6 p9 p10 p11 hu p12)
    let p14 := fun hu => k109 p13 hu
    let p15 := of_not_ne (fun hu => k28 p5 p14 hu)
    let p16 := fun hu => k165 hu p15
    let p17 := of_not_ne (fun hu => k20 hu p1 p16)
    let p18 := fun hu => k555 hu
    let p19 := fun hu => k557 hu p10 a1 a2
    let p20 := fun hu => k518 a2 hu
    let p21 := of_not_ne (fun hu => k62 p19 hu p20)
    let p22 := fun hu => k136 hu a2
    let p23 := fun hu => k362 hu p7 a1
    let p24 := fun hu => k222 a2 hu
    let p25 := of_not_ne (fun hu => k377 p7 p23 p6 hu p19 p24)
    let p26 := fun hu => k143 hu p25
    let p27 := of_not_ne (fun hu => k16 hu p22 p26)
    let p28 := fun hu => k138 p27 hu
    let p29 := fun hu => k117 hu a0
    let p30 := fun hu => k105 hu p4
    let p31 := fun hu => k559 hu p14 p29 p30
    let p32 := fun hu => k214 a2 hu
    let p33 := of_not_ne (fun hu => k468 p21 p28 p20 hu p31 p24 p32 p22 p7 p23 p18)
    let p34 := fun hu => k206 a2 hu
    let p35 := fun hu => k556 p33 hu p34
    let p36 := of_not_ne (fun hu => k24 hu p18 p35)
    k160 p17 p36
  have k561 : c 38 ≠ 1 → c 19 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k560 hu a0 a1
    let p1 := fun hu => k536 hu
    let p2 := of_not_ne (fun hu => k38 p0 hu p1)
    let p3 := fun hu => k131 hu p2
    let p4 := of_not_ne (fun hu => k537 hu a0 p3)
    let p5 := fun hu => k220 a1 hu
    let p6 := fun hu => k370 hu p1 p5
    let p7 := fun hu => k192 hu p2
    let p8 := of_not_ne (fun hu => k26 p6 p7 hu)
    let p9 := fun hu => k190 p8 hu
    let p10 := fun hu => k211 a1 hu
    let p11 := fun hu => k155 hu a1
    let p12 := fun hu => k478 p9 p6 hu p10 p11
    let p13 := fun hu => k516 p7 p12 p1 a1 hu
    k539 p4 a0 p12 p13
  have k562 : c 15 ≠ 1 → c 19 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k561 hu a1)
    let p1 := fun hu => k293 p0 hu
    let p2 := fun hu => k518 a1 hu
    let p3 := of_not_ne (fun hu => k62 hu p1 p2)
    let p4 := fun hu => k276 hu p3
    let p5 := fun hu => k58 hu p0
    let p6 := fun hu => k59 p0 hu
    let p7 := fun hu => k218 a1 hu
    let p8 := of_not_ne (fun hu => k393 p5 hu p6 p7)
    let p9 := fun hu => k146 p8 hu
    let p10 := of_not_ne (fun hu => k52 p4 hu p9)
    let p11 := fun hu => k536 hu
    let p12 := fun hu => k220 a1 hu
    let p13 := fun hu => k370 hu p11 p12
    let p14 := of_not_ne (fun hu => k26 p13 a0 hu)
    let p15 := fun hu => k190 p14 hu
    let p16 := fun hu => k211 a1 hu
    let p17 := fun hu => k155 hu a1
    let p18 := fun hu => k478 p15 p13 hu p16 p17
    let p19 := fun hu => k516 a0 p18 p11 a1 hu
    let p20 := fun hu => k555 hu
    let p21 := of_not_ne (fun hu => k505 a1 a0 p11 p20 hu)
    let p22 := fun hu => k88 hu p21
    let p23 := fun hu => k546 p0 hu p19 p22
    let p24 := of_not_ne (fun hu => k70 p23 hu p19)
    k280 p10 p24
  have k563 : c 19 = 1 → False := fun a0 =>
    let p0 := fun hu => k224 a0 hu
    let p1 := fun hu => k391 hu
    let p2 := of_not_ne (fun hu => k74 hu p0 p1)
    let p3 := fun hu => k105 hu p2
    let p4 := of_not_ne (fun hu => k561 hu a0)
    let p5 := fun hu => k293 p4 hu
    let p6 := fun hu => k518 a0 hu
    let p7 := of_not_ne (fun hu => k62 hu p5 p6)
    let p8 := fun hu => k276 hu p7
    let p9 := fun hu => k58 hu p4
    let p10 := fun hu => k59 p4 hu
    let p11 := fun hu => k218 a0 hu
    let p12 := of_not_ne (fun hu => k393 p9 hu p10 p11)
    let p13 := fun hu => k146 p12 hu
    let p14 := of_not_ne (fun hu => k52 p8 hu p13)
    let p15 := of_not_ne (fun hu => k562 hu a0)
    let p16 := fun hu => k192 p15 hu
    let p17 := fun hu => k536 hu
    let p18 := of_not_ne (fun hu => k38 hu p16 p17)
    let p19 := fun hu => k117 hu p18
    let p20 := of_not_ne (fun hu => k487 hu p16 p4)
    let p21 := fun hu => k488 hu p20
    let p22 := of_not_ne (fun hu => k9 p19 p21 hu)
    let p23 := fun hu => k113 p22 hu
    let p24 := fun hu => k27 hu p15
    let p25 := fun hu => k211 a0 hu
    let p26 := fun hu => k155 hu a0
    let p27 := fun hu => k478 p23 p24 hu p25 p26
    let p28 := fun hu => k517 p27 p23 p17 a0 hu
    let p29 := fun hu => k78 hu a0
    let p30 := fun hu => k77 hu p12
    let p31 := of_not_ne (fun hu => k2 hu p29 p30)
    let p32 := fun hu => k80 p31 hu
    let p33 := of_not_ne (fun hu => k396 p14 p28 p32 hu)
    let p34 := fun hu => k88 p33 hu
    let p35 := fun hu => k189 p15 hu
    let p36 := of_not_ne (fun hu => k31 hu p35 p23)
    let p37 := fun hu => k166 hu p36
    let p38 := fun hu => k477 hu
    let p39 := of_not_ne (fun hu => k20 p37 p38 hu)
    let p40 := fun hu => k101 hu p39
    k6 p3 p34 p40
  have k564 : c 19 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k563 hu
    k33 p0 p1 a0
  have k565 : c 0 = 2 → False := fun a0 =>
    let p0 := fun hu => k79 a0 hu
    k564 p0
  have k566 : c 9 = 2 → False := fun a0 =>
    let p0 := fun hu => k156 a0 hu
    k564 p0
  have k567 : c 23 = 2 → False := fun a0 =>
    let p0 := fun hu => k207 hu a0
    k564 p0
  have k568 : c 28 = 2 → False := fun a0 =>
    let p0 := fun hu => k210 hu a0
    k564 p0
  have k569 : c 29 = 2 → False := fun a0 =>
    let p0 := fun hu => k212 hu a0
    k564 p0
  have k570 : c 31 = 2 → False := fun a0 =>
    let p0 := fun hu => k215 hu a0
    k564 p0
  have k571 : c 35 = 2 → False := fun a0 =>
    let p0 := fun hu => k217 hu a0
    k564 p0
  have k572 : c 39 = 2 → False := fun a0 =>
    let p0 := fun hu => k219 hu a0
    k564 p0
  have k573 : c 40 = 2 → False := fun a0 =>
    let p0 := fun hu => k221 hu a0
    k564 p0
  have k574 : c 45 = 2 → False := fun a0 =>
    let p0 := fun hu => k223 hu a0
    k564 p0
  have k575 : c 38 = 1 → c 8 ≠ 0 → c 34 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k293 a0 hu
    let p1 := fun hu => k486 hu a0
    let p2 := fun hu => k520 p1 hu
    let p3 := of_not_ne (fun hu => k62 hu p0 p2)
    let p4 := fun hu => k276 hu p3
    let p5 := fun hu => k148 hu a0
    let p6 := of_not_ne (fun hu => k17 a1 p5 hu)
    let p7 := fun hu => k146 p6 hu
    k52 p4 a2 p7
  have k576 : c 3 = 1 → c 27 ≠ 0 → c 18 ≠ 2 → c 2 ≠ 0 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k88 hu a0
    let p1 := of_not_ne (fun hu => k4 a3 p0 hu)
    let p2 := fun hu => k95 p1 hu
    let p3 := of_not_ne (fun hu => k45 a1 hu p2)
    let p4 := fun hu => k81 hu p3
    let p5 := fun hu => k565 hu
    let p6 := of_not_ne (fun hu => k2 hu p4 p5)
    let p7 := fun hu => k75 p6 hu
    let p8 := fun hu => k396 hu a4 a1 p0
    let p9 := fun hu => k575 hu p7 p8
    let p10 := fun hu => k7 hu a0
    let p11 := fun hu => k100 a0 hu
    let p12 := fun hu => k425 hu p10 p11
    let p13 := fun hu => k573 hu
    let p14 := fun hu => k568 hu
    let p15 := fun hu => k550 hu a2 p12 p13 p14
    let p16 := of_not_ne (fun hu => k537 hu p9 p15)
    let p17 := fun hu => k553 a4 hu
    let p18 := fun hu => k8 a0 hu
    let p19 := fun hu => k355 hu p11 a3 p18
    let p20 := of_not_ne (fun hu => k24 hu p17 p19)
    let p21 := fun hu => k182 p20 hu
    k539 p16 p9 p21 a4
  have k577 : c 27 ≠ 0 → c 3 ≠ 2 → c 18 ≠ 2 → c 2 ≠ 0 → c 46 ≠ 2 → c 22 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k576 hu a0 a2 a3 a4
    let p1 := of_not_ne (fun hu => k6 hu p0 a1)
    let p2 := fun hu => k567 hu
    let p3 := of_not_ne (fun hu => k422 p1 a0 hu p2)
    let p4 := fun hu => k571 hu
    let p5 := fun hu => k465 a2 hu
    let p6 := of_not_ne (fun hu => k432 p1 hu p5)
    let p7 := fun hu => k195 p6 hu
    let p8 := fun hu => k568 hu
    let p9 := of_not_ne (fun hu => k47 p7 hu p8)
    let p10 := fun hu => k227 hu p9
    let p11 := fun hu => k454 hu p4 p10
    let p12 := fun hu => k455 hu p11 a5
    let p13 := fun hu => k460 hu p11 p12
    let p14 := fun hu => k467 hu p13 p12
    let p15 := fun hu => k572 hu
    let p16 := fun hu => k419 hu p14 p15
    let p17 := fun hu => k504 a5 a4 hu
    let p18 := fun hu => k565 hu
    k420 p3 p16 a4 p14 p17 p18
  have k578 : c 3 ≠ 2 → c 18 ≠ 2 → c 24 ≠ 0 → c 46 ≠ 2 → c 22 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k571 hu
    let p1 := fun hu => k553 a3 hu
    let p2 := fun hu => k361 hu p1 a2 a3
    let p3 := of_not_ne (fun hu => k577 hu a0 a1 p2 a3 a4)
    let p4 := fun hu => k241 hu p3
    let p5 := fun hu => k567 hu
    let p6 := of_not_ne (fun hu => k42 p4 hu p5)
    let p7 := fun hu => k103 hu p6
    let p8 := of_not_ne (fun hu => k6 hu p7 a0)
    let p9 := fun hu => k465 a1 hu
    let p10 := of_not_ne (fun hu => k432 p8 hu p9)
    let p11 := fun hu => k195 p10 hu
    let p12 := fun hu => k568 hu
    let p13 := of_not_ne (fun hu => k47 p11 hu p12)
    let p14 := fun hu => k227 hu p13
    let p15 := fun hu => k454 hu p0 p14
    let p16 := fun hu => k455 hu p15 a4
    let p17 := fun hu => k460 hu p15 p16
    let p18 := fun hu => k467 hu p17 p16
    let p19 := fun hu => k572 hu
    let p20 := fun hu => k419 hu p18 p19
    let p21 := fun hu => k258 p3 hu
    let p22 := fun hu => k46 p3 hu
    let p23 := fun hu => k565 hu
    let p24 := fun hu => k418 hu p21 p22 p23
    let p25 := fun hu => k536 hu
    let p26 := of_not_ne (fun hu => k38 hu a4 p25)
    let p27 := fun hu => k191 hu p26
    let p28 := fun hu => k541 hu p18 a1 p27 a2 a3
    let p29 := of_not_ne (fun hu => k57 p28 p18 hu)
    let p30 := fun hu => k149 hu p29
    k17 p20 p24 p30
  have k579 : c 18 ≠ 2 → c 24 ≠ 0 → c 22 ≠ 1 → c 46 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k465 a0 hu
    let p1 := of_not_ne (fun hu => k578 hu a0 a1 a3 a2)
    let p2 := fun hu => k101 p1 hu
    let p3 := of_not_ne (fun hu => k20 hu p0 p2)
    let p4 := fun hu => k569 hu
    let p5 := fun hu => k566 hu
    let p6 := fun hu => k553 a3 hu
    let p7 := of_not_ne (fun hu => k506 p3 p4 p5 hu a1 p6)
    let p8 := fun hu => k166 p3 hu
    let p9 := of_not_ne (fun hu => k31 p8 hu a0)
    k189 p7 p9
  have k580 : c 24 ≠ 0 → c 46 ≠ 2 → c 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k579 hu a0 a2 a1)
    let p1 := fun hu => k536 hu
    let p2 := of_not_ne (fun hu => k38 hu a2 p1)
    let p3 := fun hu => k191 hu p2
    let p4 := fun hu => k566 hu
    let p5 := of_not_ne (fun hu => k524 p0 hu a1 a0 p3 p4)
    let p6 := fun hu => k571 hu
    let p7 := fun hu => k117 hu p2
    let p8 := fun hu => k113 hu p0
    let p9 := of_not_ne (fun hu => k9 p7 hu p8)
    let p10 := fun hu => k115 p9 hu
    let p11 := fun hu => k454 hu p6 p10
    let p12 := fun hu => k455 hu p11 a2
    let p13 := fun hu => k460 hu p11 p12
    let p14 := fun hu => k467 hu p13 p12
    let p15 := fun hu => k572 hu
    let p16 := fun hu => k419 hu p14 p15
    let p17 := fun hu => k504 a2 a1 hu
    let p18 := fun hu => k565 hu
    k420 p5 p16 a1 p14 p17 p18
  have k581 : c 38 ≠ 1 → c 6 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k537 hu a0 a1)
    let p1 := of_not_ne (fun hu => k551 p0 hu a0)
    k574 p1
  have k582 : c 46 ≠ 2 → c 22 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k580 hu a0 a1)
    let p1 := fun hu => k250 p0 hu
    let p2 := of_not_ne (fun hu => k70 p1 hu a0)
    let p3 := fun hu => k97 hu p2
    let p4 := fun hu => k182 hu p0
    let p5 := fun hu => k553 a0 hu
    let p6 := of_not_ne (fun hu => k24 p4 p5 hu)
    let p7 := fun hu => k92 hu p6
    let p8 := of_not_ne (fun hu => k4 hu p3 p7)
    let p9 := fun hu => k93 p8 hu
    let p10 := fun hu => k536 hu
    let p11 := of_not_ne (fun hu => k38 hu a1 p10)
    let p12 := fun hu => k191 hu p11
    let p13 := fun hu => k569 hu
    let p14 := fun hu => k566 hu
    let p15 := of_not_ne (fun hu => k440 p0 hu p5 p12 p13 p14)
    let p16 := fun hu => k32 p15 hu
    let p17 := fun hu => k204 p15 hu
    let p18 := fun hu => k117 hu p11
    let p19 := of_not_ne (fun hu => k424 p6 p17 p12 hu p14 p18)
    let p20 := fun hu => k29 hu p19
    let p21 := fun hu => k573 hu
    let p22 := fun hu => k568 hu
    let p23 := fun hu => k550 hu p16 p20 p21 p22
    let p24 := of_not_ne (fun hu => k581 hu p23)
    let p25 := fun hu => k280 hu p2
    let p26 := of_not_ne (fun hu => k575 p24 hu p25)
    let p27 := fun hu => k75 hu p26
    let p28 := fun hu => k565 hu
    let p29 := of_not_ne (fun hu => k2 p27 hu p28)
    let p30 := fun hu => k81 p29 hu
    let p31 := fun hu => k144 p26 hu
    let p32 := of_not_ne (fun hu => k52 p31 p25 hu)
    let p33 := fun hu => k260 hu p32
    k45 p9 p30 p33
  have k583 : c 38 = 1 → c 18 ≠ 2 → c 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k582 hu a2)
    let p1 := fun hu => k293 a0 hu
    let p2 := fun hu => k486 hu a0
    let p3 := fun hu => k520 p2 hu
    let p4 := of_not_ne (fun hu => k62 hu p1 p3)
    let p5 := fun hu => k269 hu p4
    let p6 := fun hu => k274 hu p0
    let p7 := of_not_ne (fun hu => k51 p5 hu p6)
    let p8 := fun hu => k267 hu p7
    let p9 := fun hu => k570 hu
    let p10 := of_not_ne (fun hu => k50 hu p8 p9)
    let p11 := fun hu => k247 hu p10
    let p12 := fun hu => k555 hu
    let p13 := of_not_ne (fun hu => k487 hu a2 a0)
    let p14 := fun hu => k571 hu
    let p15 := of_not_ne (fun hu => k454 p13 p14 hu)
    let p16 := fun hu => k35 hu p15
    let p17 := fun hu => k488 hu p13
    let p18 := fun hu => k568 hu
    let p19 := fun hu => k497 hu p16 p17 p18
    let p20 := fun hu => k465 a1 hu
    let p21 := fun hu => k432 hu p19 p20
    let p22 := fun hu => k569 hu
    let p23 := fun hu => k566 hu
    let p24 := of_not_ne (fun hu => k510 p11 p12 p21 p22 p23 hu p0)
    let p25 := fun hu => k189 p24 hu
    let p26 := of_not_ne (fun hu => k31 hu p25 a1)
    let p27 := fun hu => k166 hu p26
    let p28 := of_not_ne (fun hu => k20 p27 p20 hu)
    let p29 := fun hu => k162 p28 hu
    let p30 := of_not_ne (fun hu => k403 p0 p11 p29 hu)
    let p31 := fun hu => k101 hu p28
    let p32 := of_not_ne (fun hu => k6 p21 hu p31)
    k88 p30 p32
  have k584 : c 18 ≠ 2 → c 22 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k582 hu a1)
    let p1 := fun hu => k583 hu a0 a1
    let p2 := fun hu => k521 hu
    let p3 := of_not_ne (fun hu => k564 hu)
    let p4 := of_not_ne (fun hu => k417 p0 p1 p2 hu p3)
    let p5 := fun hu => k182 hu p4
    let p6 := fun hu => k555 hu
    let p7 := of_not_ne (fun hu => k24 p5 p6 hu)
    let p8 := fun hu => k536 hu
    let p9 := of_not_ne (fun hu => k38 hu a1 p8)
    let p10 := fun hu => k191 hu p9
    let p11 := fun hu => k569 hu
    let p12 := fun hu => k566 hu
    let p13 := of_not_ne (fun hu => k440 p4 hu p6 p10 p11 p12)
    let p14 := fun hu => k204 p13 hu
    let p15 := of_not_ne (fun hu => k581 p1 hu)
    let p16 := fun hu => k573 hu
    let p17 := fun hu => k568 hu
    let p18 := of_not_ne (fun hu => k550 p15 a0 hu p16 p17)
    let p19 := fun hu => k29 p18 hu
    let p20 := fun hu => k117 hu p9
    k424 p7 p14 p10 p19 p12 p20
  have k585 : c 22 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k582 hu a0)
    let p1 := fun hu => k521 hu
    let p2 := of_not_ne (fun hu => k584 hu a0)
    let p3 := fun hu => k32 hu p2
    let p4 := fun hu => k555 hu
    let p5 := fun hu => k536 hu
    let p6 := of_not_ne (fun hu => k38 hu a0 p5)
    let p7 := fun hu => k191 hu p6
    let p8 := fun hu => k569 hu
    let p9 := fun hu => k566 hu
    let p10 := fun hu => k440 hu p3 p4 p7 p8 p9
    let p11 := of_not_ne (fun hu => k564 hu)
    let p12 := of_not_ne (fun hu => k417 p0 hu p1 p10 p11)
    let p13 := fun hu => k571 hu
    let p14 := fun hu => k117 hu p6
    let p15 := fun hu => k113 hu p2
    let p16 := of_not_ne (fun hu => k9 p14 hu p15)
    let p17 := fun hu => k115 p16 hu
    let p18 := fun hu => k454 hu p13 p17
    let p19 := fun hu => k455 hu p18 a0
    let p20 := fun hu => k460 hu p18 p19
    k467 p12 p20 p19
  have k586 : c 6 = 1 → False := fun a0 =>
    let p0 := fun hu => k131 a0 hu
    k585 p0
  have k587 : c 15 = 1 → False := fun a0 =>
    let p0 := fun hu => k192 a0 hu
    k585 p0
  have k588 : c 16 = 0 → False := fun a0 =>
    let p0 := fun hu => k568 hu
    let p1 := of_not_ne (fun hu => k585 hu)
    k508 a0 p0 p1
  have k589 : c 38 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k581 a0 hu)
    k586 p0
  have k590 : c 3 = 0 → False := fun a0 =>
    let p0 := fun hu => k588 hu
    let p1 := fun hu => k477 hu
    k432 a0 p0 p1
  have k591 : c 41 = 1 → False := fun a0 =>
    let p0 := fun hu => k293 hu a0
    let p1 := of_not_ne (fun hu => k581 p0 hu)
    k586 p1
  have k592 : c 41 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k591 hu
    let p1 := fun hu => k521 hu
    k62 a0 p0 p1
  have k593 : c 32 = 0 → False := fun a0 =>
    let p0 := fun hu => k269 a0 hu
    k592 p0
  have k594 : c 34 = 0 → False := fun a0 =>
    let p0 := fun hu => k144 hu a0
    let p1 := fun hu => k53 a0 hu
    let p2 := fun hu => k575 hu p0 p1
    let p3 := of_not_ne (fun hu => k581 p2 hu)
    k586 p3
  have k595 : c 10 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k589 hu)
    let p1 := fun hu => k569 hu
    let p2 := fun hu => k566 hu
    let p3 := fun hu => k587 hu
    let p4 := fun hu => k555 hu
    let p5 := of_not_ne (fun hu => k506 a0 p1 p2 p3 hu p4)
    let p6 := fun hu => k250 p5 hu
    let p7 := fun hu => k593 hu
    let p8 := fun hu => k247 p5 hu
    let p9 := fun hu => k570 hu
    let p10 := of_not_ne (fun hu => k50 p8 hu p9)
    let p11 := fun hu => k267 p10 hu
    let p12 := of_not_ne (fun hu => k51 p7 p11 hu)
    let p13 := fun hu => k274 p12 hu
    let p14 := of_not_ne (fun hu => k70 p6 hu p13)
    let p15 := fun hu => k280 hu p14
    let p16 := of_not_ne (fun hu => k575 p0 hu p15)
    let p17 := fun hu => k75 hu p16
    let p18 := fun hu => k565 hu
    let p19 := of_not_ne (fun hu => k2 p17 hu p18)
    let p20 := fun hu => k97 hu p14
    let p21 := fun hu => k160 a0 hu
    let p22 := of_not_ne (fun hu => k24 p21 p4 hu)
    let p23 := fun hu => k92 hu p22
    let p24 := of_not_ne (fun hu => k4 hu p20 p23)
    let p25 := fun hu => k93 p24 hu
    let p26 := fun hu => k594 hu
    let p27 := of_not_ne (fun hu => k52 p26 p15 hu)
    let p28 := fun hu => k260 hu p27
    let p29 := of_not_ne (fun hu => k45 p25 hu p28)
    k81 p19 p29
  have k596 : c 10 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k595 hu
    let p1 := fun hu => k477 hu
    k20 p0 p1 a0
  have k597 : c 3 = 2 → False := fun a0 =>
    let p0 := fun hu => k101 a0 hu
    k596 p0
  have k598 : c 14 = 2 → False := fun a0 =>
    let p0 := fun hu => k162 hu a0
    k596 p0
  have k599 : c 18 = 2 → False := fun a0 =>
    let p0 := fun hu => k168 hu a0
    k596 p0
  have k600 : c 3 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k590 hu
    let p1 := fun hu => k597 hu
    k6 p0 a0 p1
  have k601 : c 14 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k555 hu
    let p1 := fun hu => k598 hu
    k24 a0 p0 p1
  have k602 : c 2 = 1 → False := fun a0 =>
    let p0 := fun hu => k88 a0 hu
    k600 p0
  have k603 : c 23 = 1 → False := fun a0 =>
    let p0 := fun hu => k103 hu a0
    k600 p0
  have k604 : c 2 = 0 → False := fun a0 =>
    let p0 := fun hu => k90 a0 hu
    k601 p0
  have k605 : c 23 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k603 hu
    let p1 := fun hu => k567 hu
    k42 a0 p0 p1
  have k606 : c 2 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k604 hu
    let p1 := fun hu => k602 hu
    k4 p0 p1 a0
  have k607 : c 46 = 2 → False := fun a0 =>
    let p0 := fun hu => k98 hu a0
    k606 p0
  have k608 : c 27 = 0 → False := fun a0 =>
    let p0 := fun hu => k241 hu a0
    k605 p0
  have k609 : False := 
    let p0 := of_not_ne (fun hu => k600 hu)
    let p1 := fun hu => k608 hu
    let p2 := fun hu => k599 hu
    let p3 := fun hu => k604 hu
    let p4 := fun hu => k607 hu
    k576 p0 p1 p2 p3 p4
  exact k609
