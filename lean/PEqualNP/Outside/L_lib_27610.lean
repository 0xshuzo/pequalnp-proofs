import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27610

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

end PEqualNP.Outside.L_lib_27610

open PEqualNP.Outside.L_lib_27610 in
theorem PEqualNP.Outside.L_lib_27610 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 6), (0, 19), (0, 24), (1, 19), (1, 21), (1, 28), (2, 5), (2, 19), (2, 48), (3, 14), (3, 17), (3, 27), (3, 37), (4, 19), (4, 31), (4, 45), (5, 21), (5, 24), (5, 35), (6, 15), (6, 26), (6, 42), (7, 15), (7, 19), (7, 26), (8, 18), (8, 22), (8, 29), (8, 31), (9, 22), (9, 26), (9, 29), (9, 42), (10, 14), (10, 20), (10, 27), (10, 33), (11, 20), (11, 27), (11, 44), (11, 46), (12, 16), (12, 18), (12, 31), (12, 45), (13, 20), (13, 32), (13, 38), (13, 44), (14, 47), (15, 24), (15, 35), (16, 19), (16, 23), (17, 30), (17, 47), (18, 19), (19, 20), (19, 22), (19, 35), (19, 36), (19, 40), (19, 42), (19, 43), (19, 49), (20, 29), (21, 48), (21, 49), (23, 28), (23, 36), (23, 45), (24, 49), (25, 31), (25, 33), (25, 38), (25, 50), (26, 40), (27, 32), (28, 43), (28, 48), (29, 40), (30, 34), (30, 37), (30, 41), (32, 37), (32, 46), (33, 47), (34, 39), (34, 47), (36, 48), (37, 44), (38, 39), (38, 46), (39, 41), (39, 50), (41, 44), (41, 46), (43, 45), (47, 50)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 19) (col0 20) (col0 n)
  have h : ∀ e ∈ [(0, 6), (0, 19), (0, 24), (1, 19), (1, 21), (1, 28), (2, 5), (2, 19), (2, 48), (3, 14), (3, 17), (3, 27), (3, 37), (4, 19), (4, 31), (4, 45), (5, 21), (5, 24), (5, 35), (6, 15), (6, 26), (6, 42), (7, 15), (7, 19), (7, 26), (8, 18), (8, 22), (8, 29), (8, 31), (9, 22), (9, 26), (9, 29), (9, 42), (10, 14), (10, 20), (10, 27), (10, 33), (11, 20), (11, 27), (11, 44), (11, 46), (12, 16), (12, 18), (12, 31), (12, 45), (13, 20), (13, 32), (13, 38), (13, 44), (14, 47), (15, 24), (15, 35), (16, 19), (16, 23), (17, 30), (17, 47), (18, 19), (19, 20), (19, 22), (19, 35), (19, 36), (19, 40), (19, 42), (19, 43), (19, 49), (20, 29), (21, 48), (21, 49), (23, 28), (23, 36), (23, 45), (24, 49), (25, 31), (25, 33), (25, 38), (25, 50), (26, 40), (27, 32), (28, 43), (28, 48), (29, 40), (30, 34), (30, 37), (30, 41), (32, 37), (32, 46), (33, 47), (34, 39), (34, 47), (36, 48), (37, 44), (38, 39), (38, 46), (39, 41), (39, 50), (41, 44), (41, 46), (43, 45), (47, 50)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 19) (col0 20) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 19 = 0 := perm_left (col0 19) (col0 20)
  have cv0 : c 20 = 1 := perm_right (col0 19) (col0 20) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e98 := (peel h).1
  have k0 : c 19 ≠ 0 → False := fun h => h cu0
  have k1 : c 20 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k9 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k10 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k11 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k12 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k13 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k14 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k15 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k16 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k17 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k18 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k19 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k20 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k21 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k22 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k23 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k24 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k25 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k26 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k27 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k28 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k29 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k30 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k31 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k32 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k33 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k34 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k35 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k36 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k37 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k38 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k39 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k40 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k41 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k42 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k43 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k44 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k45 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k46 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k47 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k48 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k49 : c 45 = 1 → c 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k50 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k51 : c 46 = 1 → c 46 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k52 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k53 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k54 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k55 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k56 : c 0 = 1 → c 6 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k57 : c 0 = 2 → c 6 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k58 : c 0 = 0 → c 19 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k59 : c 0 = 1 → c 24 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k60 : c 0 = 2 → c 24 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k61 : c 1 = 0 → c 19 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k62 : c 1 = 1 → c 21 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k63 : c 1 = 2 → c 21 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k64 : c 1 = 1 → c 28 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k65 : c 1 = 2 → c 28 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k66 : c 2 = 1 → c 5 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k67 : c 2 = 2 → c 5 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k68 : c 2 = 0 → c 19 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k69 : c 2 = 1 → c 48 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k70 : c 2 = 2 → c 48 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k71 : c 3 = 0 → c 14 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k72 : c 3 = 1 → c 14 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k73 : c 3 = 2 → c 14 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k74 : c 3 = 0 → c 17 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k75 : c 3 = 1 → c 17 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k76 : c 3 = 2 → c 17 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k77 : c 3 = 0 → c 27 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k78 : c 3 = 1 → c 27 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k79 : c 3 = 2 → c 27 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k80 : c 3 = 0 → c 37 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k81 : c 3 = 1 → c 37 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k82 : c 3 = 2 → c 37 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k83 : c 4 = 0 → c 19 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k84 : c 4 = 2 → c 31 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k85 : c 4 = 1 → c 45 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k86 : c 5 = 0 → c 21 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k87 : c 5 = 1 → c 21 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k88 : c 5 = 2 → c 21 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k89 : c 5 = 0 → c 24 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k90 : c 5 = 1 → c 24 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k91 : c 5 = 2 → c 24 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k92 : c 5 = 1 → c 35 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k93 : c 5 = 2 → c 35 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k94 : c 6 = 0 → c 15 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k95 : c 6 = 1 → c 15 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k96 : c 6 = 2 → c 15 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k97 : c 6 = 0 → c 26 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k98 : c 6 = 2 → c 26 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k99 : c 6 = 1 → c 42 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k100 : c 6 = 2 → c 42 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k101 : c 7 = 1 → c 15 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k102 : c 7 = 2 → c 15 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k103 : c 7 = 0 → c 19 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k104 : c 7 = 1 → c 26 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k105 : c 7 = 2 → c 26 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k106 : c 8 = 1 → c 18 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k107 : c 8 = 2 → c 18 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k108 : c 8 = 1 → c 22 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k109 : c 8 = 2 → c 22 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k110 : c 8 = 0 → c 29 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k111 : c 8 = 2 → c 29 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k112 : c 8 = 0 → c 31 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k113 : c 8 = 2 → c 31 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k114 : c 9 = 1 → c 22 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k115 : c 9 = 2 → c 22 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k116 : c 9 = 0 → c 26 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k117 : c 9 = 1 → c 26 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k118 : c 9 = 2 → c 26 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k119 : c 9 = 0 → c 29 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k120 : c 9 = 2 → c 29 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k121 : c 9 = 1 → c 42 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k122 : c 9 = 2 → c 42 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k123 : c 10 = 0 → c 14 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k124 : c 10 = 2 → c 14 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k125 : c 10 = 1 → c 20 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k126 : c 10 = 0 → c 27 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k127 : c 10 = 2 → c 27 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k128 : c 10 = 0 → c 33 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k129 : c 10 = 2 → c 33 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k130 : c 11 = 1 → c 20 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k131 : c 11 = 0 → c 27 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k132 : c 11 = 2 → c 27 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k133 : c 11 = 0 → c 44 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k134 : c 11 = 2 → c 44 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k135 : c 11 = 0 → c 46 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k136 : c 11 = 2 → c 46 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k137 : c 12 = 1 → c 16 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k138 : c 12 = 2 → c 16 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k139 : c 12 = 1 → c 18 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k140 : c 12 = 2 → c 18 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k141 : c 12 = 0 → c 31 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k142 : c 12 = 2 → c 31 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k143 : c 12 = 0 → c 45 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k144 : c 12 = 1 → c 45 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k145 : c 12 = 2 → c 45 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k146 : c 13 = 1 → c 20 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k147 : c 13 = 0 → c 32 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k148 : c 13 = 2 → c 32 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k149 : c 13 = 0 → c 38 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k150 : c 13 = 2 → c 38 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k151 : c 13 = 0 → c 44 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k152 : c 13 = 2 → c 44 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k153 : c 14 = 0 → c 47 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k154 : c 14 = 1 → c 47 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k155 : c 14 = 2 → c 47 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k156 : c 15 = 0 → c 24 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k157 : c 15 = 1 → c 24 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k158 : c 15 = 2 → c 24 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k159 : c 15 = 1 → c 35 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k160 : c 15 = 2 → c 35 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k161 : c 16 = 0 → c 19 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k162 : c 16 = 1 → c 23 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k163 : c 16 = 2 → c 23 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k164 : c 17 = 0 → c 30 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k165 : c 17 = 1 → c 30 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k166 : c 17 = 2 → c 30 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k167 : c 17 = 0 → c 47 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k168 : c 17 = 1 → c 47 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k169 : c 17 = 2 → c 47 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k170 : c 18 = 0 → c 19 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k171 : c 19 = 0 → c 22 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k172 : c 19 = 0 → c 35 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k173 : c 19 = 0 → c 36 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k174 : c 19 = 0 → c 40 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k175 : c 19 = 0 → c 42 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k176 : c 19 = 0 → c 43 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k177 : c 19 = 0 → c 49 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k178 : c 20 = 1 → c 29 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k179 : c 21 = 0 → c 48 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k180 : c 21 = 1 → c 48 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k181 : c 21 = 2 → c 48 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k182 : c 21 = 1 → c 49 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k183 : c 21 = 2 → c 49 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k184 : c 23 = 0 → c 28 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k185 : c 23 = 1 → c 28 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k186 : c 23 = 2 → c 28 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k187 : c 23 = 1 → c 36 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k188 : c 23 = 2 → c 36 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k189 : c 23 = 0 → c 45 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k190 : c 23 = 2 → c 45 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k191 : c 24 = 1 → c 49 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k192 : c 24 = 2 → c 49 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k193 : c 25 = 1 → c 31 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k194 : c 25 = 0 → c 33 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k195 : c 25 = 2 → c 33 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k196 : c 25 = 0 → c 38 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k197 : c 25 = 2 → c 38 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k198 : c 25 = 0 → c 50 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k199 : c 25 = 2 → c 50 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k200 : c 26 = 1 → c 40 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k201 : c 27 = 0 → c 32 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k202 : c 27 = 1 → c 32 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k203 : c 27 = 2 → c 32 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k204 : c 28 = 1 → c 43 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k205 : c 28 = 2 → c 43 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k206 : c 28 = 0 → c 48 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k207 : c 28 = 1 → c 48 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k208 : c 28 = 2 → c 48 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k209 : c 29 = 2 → c 40 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k210 : c 30 = 0 → c 34 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k211 : c 30 = 1 → c 34 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k212 : c 30 = 2 → c 34 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k213 : c 30 = 0 → c 37 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k214 : c 30 = 1 → c 37 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k215 : c 30 = 2 → c 37 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k216 : c 30 = 0 → c 41 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k217 : c 30 = 1 → c 41 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k218 : c 30 = 2 → c 41 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k219 : c 32 = 0 → c 37 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k220 : c 32 = 1 → c 37 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k221 : c 32 = 2 → c 37 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k222 : c 32 = 0 → c 46 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k223 : c 32 = 1 → c 46 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k224 : c 32 = 2 → c 46 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k225 : c 33 = 1 → c 47 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k226 : c 34 = 0 → c 39 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k227 : c 34 = 1 → c 39 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k228 : c 34 = 2 → c 39 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k229 : c 34 = 0 → c 47 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k230 : c 34 = 1 → c 47 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k231 : c 34 = 2 → c 47 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k232 : c 36 = 1 → c 48 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k233 : c 36 = 2 → c 48 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k234 : c 37 = 0 → c 44 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k235 : c 37 = 1 → c 44 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k236 : c 37 = 2 → c 44 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k237 : c 38 = 0 → c 39 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k238 : c 38 = 1 → c 39 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k239 : c 38 = 2 → c 39 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k240 : c 38 = 0 → c 46 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k241 : c 38 = 1 → c 46 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k242 : c 38 = 2 → c 46 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k243 : c 39 = 0 → c 41 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k244 : c 39 = 2 → c 41 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k245 : c 39 = 0 → c 50 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k246 : c 39 = 1 → c 50 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k247 : c 39 = 2 → c 50 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k248 : c 41 = 0 → c 44 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k249 : c 41 = 1 → c 44 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k250 : c 41 = 2 → c 44 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k251 : c 41 = 0 → c 46 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k252 : c 41 = 1 → c 46 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k253 : c 41 = 2 → c 46 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k254 : c 43 = 1 → c 45 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k255 : c 43 = 2 → c 45 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k256 : c 47 = 0 → c 50 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k257 : c 47 = 1 → c 50 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k258 : c 47 = 2 → c 50 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k259 : c 0 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k58 a0 p0
  have k260 : c 1 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k61 a0 p0
  have k261 : c 2 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k68 a0 p0
  have k262 : c 4 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k83 a0 p0
  have k263 : c 7 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k103 a0 p0
  have k264 : c 10 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k125 a0 p0
  have k265 : c 11 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k130 a0 p0
  have k266 : c 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k146 a0 p0
  have k267 : c 16 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k161 a0 p0
  have k268 : c 18 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k170 a0 p0
  have k269 : c 22 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k171 p0 a0
  have k270 : c 35 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k172 p0 a0
  have k271 : c 36 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k173 p0 a0
  have k272 : c 40 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k174 p0 a0
  have k273 : c 42 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k175 p0 a0
  have k274 : c 43 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k176 p0 a0
  have k275 : c 49 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k177 p0 a0
  have k276 : c 29 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k178 p0 a0
  have k277 : c 45 = 2 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k271 hu
    let p1 := fun hu => k233 hu a1
    let p2 := of_not_ne (fun hu => k39 p0 hu p1)
    let p3 := fun hu => k187 hu p2
    let p4 := fun hu => k190 hu a0
    let p5 := of_not_ne (fun hu => k24 hu p3 p4)
    let p6 := fun hu => k274 hu
    let p7 := fun hu => k255 hu a0
    let p8 := of_not_ne (fun hu => k46 p6 hu p7)
    let p9 := fun hu => k204 hu p8
    let p10 := fun hu => k208 hu a1
    let p11 := of_not_ne (fun hu => k30 hu p9 p10)
    k184 p5 p11
  have k278 : c 44 = 2 → c 46 = 2 → c 34 ≠ 1 → c 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k266 hu
    let p1 := fun hu => k152 hu a0
    let p2 := of_not_ne (fun hu => k16 hu p0 p1)
    let p3 := fun hu => k147 p2 hu
    let p4 := fun hu => k224 hu a1
    let p5 := of_not_ne (fun hu => k34 p3 hu p4)
    let p6 := fun hu => k220 p5 hu
    let p7 := fun hu => k236 hu a0
    let p8 := of_not_ne (fun hu => k40 hu p6 p7)
    let p9 := fun hu => k213 hu p8
    let p10 := fun hu => k149 p2 hu
    let p11 := fun hu => k242 hu a1
    let p12 := of_not_ne (fun hu => k41 p10 hu p11)
    let p13 := fun hu => k238 p12 hu
    let p14 := of_not_ne (fun hu => k42 hu p13 a3)
    let p15 := fun hu => k243 p14 hu
    let p16 := fun hu => k250 hu a0
    let p17 := of_not_ne (fun hu => k44 p15 hu p16)
    let p18 := fun hu => k217 hu p17
    let p19 := fun hu => k226 hu p14
    let p20 := of_not_ne (fun hu => k37 p19 a2 hu)
    let p21 := fun hu => k212 hu p20
    k32 p9 p18 p21
  have k279 : c 35 = 2 → c 6 ≠ 1 → c 5 ≠ 1 → c 24 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k93 hu a0
    let p1 := of_not_ne (fun hu => k7 hu a2 p0)
    let p2 := fun hu => k89 p1 hu
    let p3 := of_not_ne (fun hu => k25 p2 hu a3)
    let p4 := fun hu => k157 hu p3
    let p5 := fun hu => k160 hu a0
    let p6 := of_not_ne (fun hu => k18 hu p4 p5)
    let p7 := fun hu => k94 hu p6
    let p8 := fun hu => k259 hu
    let p9 := fun hu => k59 hu p3
    let p10 := of_not_ne (fun hu => k2 p8 p9 hu)
    let p11 := fun hu => k57 p10 hu
    k9 p7 a1 p11
  have k280 : c 6 = 0 → c 15 ≠ 1 → c 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k263 hu
    let p1 := fun hu => k97 a0 hu
    let p2 := of_not_ne (fun hu => k27 p1 hu a2)
    let p3 := fun hu => k104 hu p2
    let p4 := fun hu => k94 a0 hu
    let p5 := of_not_ne (fun hu => k18 p4 a1 hu)
    let p6 := fun hu => k102 hu p5
    k10 p0 p3 p6
  have k281 : c 9 = 2 → c 5 ≠ 1 → c 24 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k270 hu
    let p1 := fun hu => k273 hu
    let p2 := fun hu => k122 a0 hu
    let p3 := of_not_ne (fun hu => k45 p1 hu p2)
    let p4 := fun hu => k99 hu p3
    let p5 := fun hu => k279 hu p4 a1 a2
    let p6 := of_not_ne (fun hu => k38 p0 hu p5)
    let p7 := fun hu => k159 hu p6
    let p8 := fun hu => k118 a0 hu
    let p9 := fun hu => k280 hu p7 p8
    let p10 := of_not_ne (fun hu => k9 p9 p4 hu)
    let p11 := fun hu => k96 p10 hu
    let p12 := of_not_ne (fun hu => k18 hu p7 p11)
    let p13 := fun hu => k156 p12 hu
    let p14 := fun hu => k259 hu
    let p15 := fun hu => k57 hu p10
    let p16 := of_not_ne (fun hu => k2 p14 hu p15)
    let p17 := fun hu => k59 p16 hu
    k25 p13 p17 a2
  have k282 : c 12 = 2 → c 8 ≠ 2 → c 31 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k142 a0 hu
    let p1 := of_not_ne (fun hu => k33 hu a2 p0)
    let p2 := fun hu => k112 hu p1
    let p3 := fun hu => k268 hu
    let p4 := fun hu => k140 a0 hu
    let p5 := of_not_ne (fun hu => k21 p3 hu p4)
    let p6 := fun hu => k106 hu p5
    k11 p2 p6 a1
  have k283 : c 12 = 1 → c 48 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k144 a0 hu
    let p1 := fun hu => k277 hu a1
    let p2 := of_not_ne (fun hu => k48 hu p0 p1)
    let p3 := fun hu => k189 hu p2
    let p4 := fun hu => k271 hu
    let p5 := fun hu => k233 hu a1
    let p6 := of_not_ne (fun hu => k39 p4 hu p5)
    let p7 := fun hu => k187 hu p6
    let p8 := fun hu => k267 hu
    let p9 := fun hu => k137 a0 hu
    let p10 := of_not_ne (fun hu => k19 p8 p9 hu)
    let p11 := fun hu => k163 p10 hu
    k24 p3 p7 p11
  have k284 : c 12 = 0 → c 31 ≠ 1 → c 45 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k262 hu
    let p1 := fun hu => k143 a0 hu
    let p2 := of_not_ne (fun hu => k48 p1 hu a2)
    let p3 := fun hu => k85 hu p2
    let p4 := fun hu => k141 a0 hu
    let p5 := of_not_ne (fun hu => k33 p4 a1 hu)
    let p6 := fun hu => k84 hu p5
    k6 p0 p3 p6
  have k285 : c 8 = 2 → c 9 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k276 hu
    let p1 := fun hu => k111 a0 hu
    let p2 := of_not_ne (fun hu => k31 hu p0 p1)
    let p3 := fun hu => k119 hu p2
    let p4 := fun hu => k269 hu
    let p5 := fun hu => k109 a0 hu
    let p6 := of_not_ne (fun hu => k23 p4 hu p5)
    let p7 := fun hu => k114 hu p6
    k12 p3 p7 a1
  have k286 : c 46 = 2 → c 38 ≠ 0 → c 34 ≠ 1 → c 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k242 hu a0
    let p1 := of_not_ne (fun hu => k41 a1 hu p0)
    let p2 := fun hu => k238 p1 hu
    let p3 := of_not_ne (fun hu => k42 hu p2 a3)
    let p4 := fun hu => k243 p3 hu
    let p5 := fun hu => k265 hu
    let p6 := fun hu => k136 hu a0
    let p7 := of_not_ne (fun hu => k14 hu p5 p6)
    let p8 := fun hu => k133 p7 hu
    let p9 := fun hu => k278 hu a0 a2 a3
    let p10 := of_not_ne (fun hu => k47 p8 hu p9)
    let p11 := fun hu => k249 hu p10
    let p12 := fun hu => k253 hu a0
    k44 p4 p11 p12
  have k287 : c 41 = 1 → c 44 ≠ 2 → c 46 ≠ 2 → c 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k249 a0 hu
    let p1 := of_not_ne (fun hu => k47 hu p0 a1)
    let p2 := fun hu => k133 hu p1
    let p3 := fun hu => k265 hu
    let p4 := of_not_ne (fun hu => k14 p2 p3 hu)
    let p5 := fun hu => k132 p4 hu
    let p6 := of_not_ne (fun hu => k28 a3 hu p5)
    let p7 := fun hu => k252 a0 hu
    let p8 := of_not_ne (fun hu => k50 hu p7 a2)
    let p9 := fun hu => k222 hu p8
    let p10 := fun hu => k151 hu p1
    let p11 := fun hu => k266 hu
    let p12 := of_not_ne (fun hu => k16 p10 p11 hu)
    let p13 := fun hu => k148 p12 hu
    let p14 := of_not_ne (fun hu => k34 p9 hu p13)
    k202 p6 p14
  have k288 : c 44 = 0 → c 46 ≠ 2 → c 27 ≠ 0 → c 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k133 hu a0
    let p1 := fun hu => k265 hu
    let p2 := of_not_ne (fun hu => k14 p0 p1 hu)
    let p3 := fun hu => k132 p2 hu
    let p4 := of_not_ne (fun hu => k28 a2 hu p3)
    let p5 := fun hu => k202 p4 hu
    let p6 := fun hu => k151 hu a0
    let p7 := fun hu => k266 hu
    let p8 := of_not_ne (fun hu => k16 p6 p7 hu)
    let p9 := fun hu => k148 p8 hu
    let p10 := of_not_ne (fun hu => k34 hu p5 p9)
    let p11 := fun hu => k150 p8 hu
    let p12 := of_not_ne (fun hu => k41 a3 hu p11)
    let p13 := fun hu => k241 p12 hu
    let p14 := of_not_ne (fun hu => k50 hu p13 a1)
    k222 p10 p14
  have k289 : c 32 = 0 → c 46 ≠ 2 → c 38 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k222 a0 hu
    let p1 := of_not_ne (fun hu => k50 p0 hu a1)
    let p2 := fun hu => k241 hu p1
    let p3 := fun hu => k147 hu a0
    let p4 := fun hu => k266 hu
    let p5 := of_not_ne (fun hu => k16 p3 p4 hu)
    let p6 := fun hu => k150 p5 hu
    k41 a2 p2 p6
  have k290 : c 32 = 1 → c 46 ≠ 2 → c 27 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k223 a0 hu
    let p1 := of_not_ne (fun hu => k50 hu p0 a1)
    let p2 := fun hu => k135 hu p1
    let p3 := fun hu => k265 hu
    let p4 := fun hu => k202 hu a0
    let p5 := of_not_ne (fun hu => k28 a2 p4 hu)
    let p6 := fun hu => k132 hu p5
    k14 p2 p3 p6
  have k291 : c 25 = 0 → c 47 = 1 → c 39 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k265 hu
    let p1 := fun hu => k196 a0 hu
    let p2 := fun hu => k230 hu a1
    let p3 := fun hu => k286 hu p1 p2 a2
    let p4 := fun hu => k264 hu
    let p5 := fun hu => k194 a0 hu
    let p6 := fun hu => k225 hu a1
    let p7 := of_not_ne (fun hu => k36 p5 p6 hu)
    let p8 := fun hu => k129 hu p7
    let p9 := of_not_ne (fun hu => k13 hu p4 p8)
    let p10 := fun hu => k126 p9 hu
    let p11 := fun hu => k288 hu p3 p10 p1
    let p12 := fun hu => k289 hu p3 p1
    let p13 := fun hu => k290 hu p3 p10
    let p14 := of_not_ne (fun hu => k34 p12 p13 hu)
    let p15 := fun hu => k203 hu p14
    let p16 := of_not_ne (fun hu => k28 p10 hu p15)
    let p17 := fun hu => k78 hu p16
    let p18 := fun hu => k123 p9 hu
    let p19 := fun hu => k154 hu a1
    let p20 := of_not_ne (fun hu => k17 p18 p19 hu)
    let p21 := fun hu => k73 hu p20
    let p22 := of_not_ne (fun hu => k5 hu p17 p21)
    let p23 := fun hu => k80 p22 hu
    let p24 := fun hu => k221 p14 hu
    let p25 := of_not_ne (fun hu => k40 p23 hu p24)
    let p26 := fun hu => k235 p25 hu
    let p27 := of_not_ne (fun hu => k47 p11 p26 hu)
    let p28 := fun hu => k134 hu p27
    let p29 := of_not_ne (fun hu => k14 hu p0 p28)
    let p30 := fun hu => k135 p29 hu
    let p31 := fun hu => k214 hu p25
    let p32 := fun hu => k74 p22 hu
    let p33 := fun hu => k168 hu a1
    let p34 := of_not_ne (fun hu => k20 p32 p33 hu)
    let p35 := fun hu => k166 p34 hu
    let p36 := of_not_ne (fun hu => k32 hu p31 p35)
    let p37 := fun hu => k216 p36 hu
    let p38 := fun hu => k250 hu p27
    let p39 := of_not_ne (fun hu => k44 p37 hu p38)
    let p40 := fun hu => k252 p39 hu
    k50 p30 p40 p3
  have k292 : c 31 ≠ 1 → c 8 ≠ 2 → c 12 ≠ 1 → c 45 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k284 hu a0 a3
    let p1 := fun hu => k282 hu a1 a0
    k15 p0 a2 p1
  have k293 : c 3 = 1 → c 27 ≠ 2 → c 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k78 a0 hu
    let p1 := of_not_ne (fun hu => k28 hu p0 a1)
    let p2 := fun hu => k126 hu p1
    let p3 := fun hu => k264 hu
    let p4 := fun hu => k72 a0 hu
    let p5 := of_not_ne (fun hu => k17 a2 p4 hu)
    let p6 := fun hu => k124 hu p5
    k13 p2 p3 p6
  have k294 : c 27 = 0 → c 3 ≠ 1 → c 44 ≠ 0 → c 37 ≠ 2 → c 30 ≠ 2 → c 17 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k77 hu a0
    let p1 := of_not_ne (fun hu => k5 p0 a1 hu)
    let p2 := fun hu => k76 p1 hu
    let p3 := of_not_ne (fun hu => k20 a5 hu p2)
    let p4 := fun hu => k165 p3 hu
    let p5 := of_not_ne (fun hu => k32 hu p4 a4)
    let p6 := fun hu => k131 hu a0
    let p7 := fun hu => k265 hu
    let p8 := of_not_ne (fun hu => k14 p6 p7 hu)
    let p9 := fun hu => k134 p8 hu
    let p10 := of_not_ne (fun hu => k47 a2 hu p9)
    let p11 := fun hu => k235 hu p10
    let p12 := of_not_ne (fun hu => k40 hu p11 a3)
    k213 p5 p12
  have k295 : c 30 = 0 → c 32 = 2 → c 46 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k265 hu
    let p1 := fun hu => k266 hu
    let p2 := fun hu => k148 hu a1
    let p3 := of_not_ne (fun hu => k16 hu p1 p2)
    let p4 := fun hu => k151 p3 hu
    let p5 := fun hu => k213 a0 hu
    let p6 := fun hu => k221 a1 hu
    let p7 := of_not_ne (fun hu => k40 p5 hu p6)
    let p8 := fun hu => k235 p7 hu
    let p9 := of_not_ne (fun hu => k47 p4 p8 hu)
    let p10 := fun hu => k134 hu p9
    let p11 := of_not_ne (fun hu => k14 hu p0 p10)
    let p12 := fun hu => k135 p11 hu
    let p13 := fun hu => k216 a0 hu
    let p14 := fun hu => k250 hu p9
    let p15 := of_not_ne (fun hu => k44 p13 hu p14)
    let p16 := fun hu => k252 p15 hu
    k50 p12 p16 a2
  have k296 : c 32 = 2 → c 30 ≠ 2 → c 46 ≠ 2 → c 47 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k295 hu a0 a2
    let p1 := of_not_ne (fun hu => k32 p0 hu a1)
    let p2 := fun hu => k214 p1 hu
    let p3 := fun hu => k221 a0 hu
    let p4 := of_not_ne (fun hu => k40 hu p2 p3)
    let p5 := fun hu => k80 hu p4
    let p6 := fun hu => k203 hu a0
    let p7 := fun hu => k153 hu a3
    let p8 := fun hu => k293 hu p6 p7
    let p9 := fun hu => k167 hu a3
    let p10 := fun hu => k165 hu p1
    let p11 := of_not_ne (fun hu => k20 p9 p10 hu)
    let p12 := fun hu => k76 hu p11
    k5 p5 p8 p12
  have k297 : c 30 ≠ 2 → c 32 ≠ 0 → c 46 ≠ 2 → c 47 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k296 hu a0 a2 a3
    let p1 := of_not_ne (fun hu => k34 a1 hu p0)
    let p2 := fun hu => k220 p1 hu
    let p3 := of_not_ne (fun hu => k290 p1 a2 hu)
    let p4 := fun hu => k77 hu p3
    let p5 := fun hu => k29 p3 hu
    let p6 := fun hu => k153 hu a3
    let p7 := fun hu => k293 hu p5 p6
    let p8 := of_not_ne (fun hu => k5 p4 p7 hu)
    let p9 := fun hu => k82 p8 hu
    let p10 := of_not_ne (fun hu => k40 hu p2 p9)
    let p11 := fun hu => k167 hu a3
    let p12 := of_not_ne (fun hu => k294 p3 p7 hu p9 a0 p11)
    k234 p10 p12
  have k298 : c 46 ≠ 2 → c 47 = 0 → c 38 ≠ 0 → c 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k289 hu a0 a2
    let p1 := fun hu => k229 hu a1
    let p2 := of_not_ne (fun hu => k297 hu p0 a0 a1)
    let p3 := fun hu => k212 p2 hu
    let p4 := of_not_ne (fun hu => k37 p1 hu p3)
    let p5 := fun hu => k227 p4 hu
    let p6 := of_not_ne (fun hu => k42 hu p5 a3)
    let p7 := fun hu => k243 p6 hu
    let p8 := fun hu => k218 p2 hu
    let p9 := of_not_ne (fun hu => k44 p7 hu p8)
    let p10 := fun hu => k249 p9 hu
    let p11 := fun hu => k252 p9 hu
    let p12 := of_not_ne (fun hu => k50 hu p11 a0)
    let p13 := fun hu => k135 hu p12
    let p14 := fun hu => k265 hu
    let p15 := of_not_ne (fun hu => k14 p13 p14 hu)
    let p16 := fun hu => k134 p15 hu
    let p17 := of_not_ne (fun hu => k47 hu p10 p16)
    let p18 := fun hu => k234 hu p17
    let p19 := fun hu => k215 p2 hu
    let p20 := of_not_ne (fun hu => k40 p18 hu p19)
    let p21 := fun hu => k220 hu p20
    let p22 := fun hu => k151 hu p17
    let p23 := fun hu => k266 hu
    let p24 := of_not_ne (fun hu => k16 p22 p23 hu)
    let p25 := fun hu => k148 p24 hu
    k34 p0 p21 p25
  have k299 : c 25 = 0 → c 50 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k247 hu a1
    let p1 := fun hu => k291 a0 hu p0
    let p2 := fun hu => k258 hu a1
    let p3 := of_not_ne (fun hu => k52 hu p1 p2)
    let p4 := fun hu => k167 hu p3
    let p5 := fun hu => k266 hu
    let p6 := fun hu => k265 hu
    let p7 := fun hu => k196 a0 hu
    let p8 := of_not_ne (fun hu => k298 hu p3 p7 p0)
    let p9 := fun hu => k136 hu p8
    let p10 := of_not_ne (fun hu => k14 hu p6 p9)
    let p11 := fun hu => k133 p10 hu
    let p12 := of_not_ne (fun hu => k286 p8 p7 hu p0)
    let p13 := fun hu => k227 p12 hu
    let p14 := of_not_ne (fun hu => k42 hu p13 p0)
    let p15 := fun hu => k243 p14 hu
    let p16 := fun hu => k253 hu p8
    let p17 := of_not_ne (fun hu => k44 p15 hu p16)
    let p18 := fun hu => k249 p17 hu
    let p19 := of_not_ne (fun hu => k47 p11 p18 hu)
    let p20 := fun hu => k152 hu p19
    let p21 := of_not_ne (fun hu => k16 hu p5 p20)
    let p22 := fun hu => k147 p21 hu
    let p23 := fun hu => k224 hu p8
    let p24 := of_not_ne (fun hu => k34 p22 hu p23)
    let p25 := fun hu => k220 p24 hu
    let p26 := fun hu => k236 hu p19
    let p27 := of_not_ne (fun hu => k40 hu p25 p26)
    let p28 := fun hu => k80 hu p27
    let p29 := fun hu => k131 p10 hu
    let p30 := fun hu => k202 hu p24
    let p31 := of_not_ne (fun hu => k28 p29 p30 hu)
    let p32 := fun hu => k79 hu p31
    let p33 := of_not_ne (fun hu => k5 p28 hu p32)
    let p34 := fun hu => k75 p33 hu
    let p35 := fun hu => k213 hu p27
    let p36 := fun hu => k211 hu p12
    let p37 := of_not_ne (fun hu => k32 p35 p36 hu)
    let p38 := fun hu => k166 hu p37
    k20 p4 p34 p38
  have k300 : c 21 = 0 → c 5 ≠ 1 → c 48 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k261 hu
    let p1 := fun hu => k179 a0 hu
    let p2 := of_not_ne (fun hu => k53 p1 hu a2)
    let p3 := fun hu => k69 hu p2
    let p4 := fun hu => k86 hu a0
    let p5 := of_not_ne (fun hu => k7 p4 a1 hu)
    let p6 := fun hu => k67 hu p5
    k4 p0 p3 p6
  have k301 : c 21 = 1 → c 45 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k180 a0 hu
    let p1 := fun hu => k277 a1 hu
    let p2 := of_not_ne (fun hu => k53 hu p0 p1)
    let p3 := fun hu => k206 hu p2
    let p4 := fun hu => k274 hu
    let p5 := fun hu => k255 hu a1
    let p6 := of_not_ne (fun hu => k46 p4 hu p5)
    let p7 := fun hu => k204 hu p6
    let p8 := fun hu => k260 hu
    let p9 := fun hu => k62 hu a0
    let p10 := of_not_ne (fun hu => k3 p8 p9 hu)
    let p11 := fun hu => k65 p10 hu
    k30 p3 p7 p11
  have k302 : c 9 = 0 → c 26 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k272 hu
    let p1 := fun hu => k116 a0 hu
    let p2 := of_not_ne (fun hu => k27 p1 hu a1)
    let p3 := fun hu => k200 p2 hu
    let p4 := fun hu => k119 a0 hu
    let p5 := fun hu => k276 hu
    let p6 := of_not_ne (fun hu => k31 p4 p5 hu)
    let p7 := fun hu => k209 p6 hu
    k43 p0 p3 p7
  have k303 : c 15 = 1 → c 9 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k263 hu
    let p1 := fun hu => k101 hu a0
    let p2 := of_not_ne (fun hu => k10 p0 p1 hu)
    let p3 := fun hu => k105 p2 hu
    let p4 := fun hu => k302 hu p3
    let p5 := of_not_ne (fun hu => k12 p4 hu a1)
    let p6 := fun hu => k117 p5 hu
    let p7 := of_not_ne (fun hu => k27 hu p6 p3)
    let p8 := fun hu => k97 hu p7
    let p9 := fun hu => k95 hu a0
    let p10 := fun hu => k273 hu
    let p11 := fun hu => k121 p5 hu
    let p12 := of_not_ne (fun hu => k45 p10 p11 hu)
    let p13 := fun hu => k100 hu p12
    k9 p8 p9 p13
  have k304 : c 48 ≠ 2 → c 45 ≠ 1 → c 5 ≠ 1 → c 8 ≠ 2 → c 21 ≠ 2 → c 31 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k267 hu
    let p1 := fun hu => k300 hu a2 a0
    let p2 := of_not_ne (fun hu => k22 p1 hu a4)
    let p3 := fun hu => k301 p2 hu
    let p4 := of_not_ne (fun hu => k292 a5 a3 hu p3)
    let p5 := fun hu => k137 p4 hu
    let p6 := of_not_ne (fun hu => k19 p0 p5 hu)
    let p7 := of_not_ne (fun hu => k48 hu a1 p3)
    let p8 := fun hu => k189 hu p7
    let p9 := fun hu => k180 p2 hu
    let p10 := of_not_ne (fun hu => k53 hu p9 a0)
    let p11 := fun hu => k206 hu p10
    let p12 := fun hu => k260 hu
    let p13 := fun hu => k62 hu p2
    let p14 := of_not_ne (fun hu => k3 p12 p13 hu)
    let p15 := fun hu => k65 p14 hu
    let p16 := of_not_ne (fun hu => k30 p11 hu p15)
    let p17 := fun hu => k185 hu p16
    let p18 := of_not_ne (fun hu => k24 p8 p17 hu)
    k163 p6 p18
  have k305 : c 48 = 2 → c 8 ≠ 2 → c 31 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k283 hu a0
    let p1 := fun hu => k277 hu a0
    k292 a2 a1 p0 p1
  have k306 : c 45 = 1 → c 8 ≠ 2 → c 31 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k144 hu a0
    let p1 := fun hu => k49 a0 hu
    k292 a2 a1 p0 p1
  have k307 : c 8 ≠ 2 → c 49 = 2 → c 31 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k276 hu
    let p1 := fun hu => k305 hu a0 a2
    let p2 := fun hu => k306 hu a0 a2
    let p3 := fun hu => k183 hu a1
    let p4 := of_not_ne (fun hu => k304 p1 p2 hu a0 p3 a2)
    let p5 := fun hu => k90 p4 hu
    let p6 := fun hu => k192 hu a1
    let p7 := of_not_ne (fun hu => k25 hu p5 p6)
    let p8 := fun hu => k156 hu p7
    let p9 := fun hu => k270 hu
    let p10 := fun hu => k92 p4 hu
    let p11 := of_not_ne (fun hu => k38 p9 p10 hu)
    let p12 := fun hu => k160 hu p11
    let p13 := of_not_ne (fun hu => k18 p8 hu p12)
    let p14 := of_not_ne (fun hu => k303 p13 hu)
    let p15 := fun hu => k120 p14 hu
    let p16 := of_not_ne (fun hu => k31 hu p0 p15)
    let p17 := fun hu => k110 hu p16
    let p18 := fun hu => k269 hu
    let p19 := fun hu => k115 p14 hu
    let p20 := of_not_ne (fun hu => k23 p18 hu p19)
    let p21 := fun hu => k108 hu p20
    k11 p17 p21 a0
  have k308 : c 49 = 2 → c 31 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k274 hu
    let p1 := fun hu => k267 hu
    let p2 := of_not_ne (fun hu => k307 hu a0 a1)
    let p3 := fun hu => k113 p2 hu
    let p4 := of_not_ne (fun hu => k33 hu a1 p3)
    let p5 := fun hu => k141 hu p4
    let p6 := fun hu => k268 hu
    let p7 := fun hu => k107 p2 hu
    let p8 := of_not_ne (fun hu => k21 p6 hu p7)
    let p9 := fun hu => k139 hu p8
    let p10 := of_not_ne (fun hu => k15 p5 p9 hu)
    let p11 := fun hu => k138 p10 hu
    let p12 := of_not_ne (fun hu => k19 p1 hu p11)
    let p13 := fun hu => k162 p12 hu
    let p14 := fun hu => k271 hu
    let p15 := of_not_ne (fun hu => k285 p2 hu)
    let p16 := fun hu => k192 hu a0
    let p17 := of_not_ne (fun hu => k281 p15 hu p16)
    let p18 := fun hu => k87 p17 hu
    let p19 := fun hu => k183 hu a0
    let p20 := of_not_ne (fun hu => k22 hu p18 p19)
    let p21 := fun hu => k179 p20 hu
    let p22 := fun hu => k261 hu
    let p23 := fun hu => k66 hu p17
    let p24 := of_not_ne (fun hu => k4 p22 p23 hu)
    let p25 := fun hu => k70 p24 hu
    let p26 := of_not_ne (fun hu => k53 p21 hu p25)
    let p27 := fun hu => k232 hu p26
    let p28 := of_not_ne (fun hu => k39 p14 p27 hu)
    let p29 := fun hu => k188 hu p28
    let p30 := of_not_ne (fun hu => k24 hu p13 p29)
    let p31 := fun hu => k189 p30 hu
    let p32 := fun hu => k145 p10 hu
    let p33 := of_not_ne (fun hu => k48 p31 hu p32)
    let p34 := fun hu => k254 hu p33
    let p35 := fun hu => k184 p30 hu
    let p36 := fun hu => k207 hu p26
    let p37 := of_not_ne (fun hu => k30 p35 p36 hu)
    let p38 := fun hu => k205 p37 hu
    k46 p0 p34 p38
  have k309 : c 48 = 1 → c 12 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k274 hu
    let p1 := fun hu => k267 hu
    let p2 := fun hu => k138 a1 hu
    let p3 := of_not_ne (fun hu => k19 p1 hu p2)
    let p4 := fun hu => k162 p3 hu
    let p5 := fun hu => k271 hu
    let p6 := fun hu => k232 hu a0
    let p7 := of_not_ne (fun hu => k39 p5 p6 hu)
    let p8 := fun hu => k188 hu p7
    let p9 := of_not_ne (fun hu => k24 hu p4 p8)
    let p10 := fun hu => k189 p9 hu
    let p11 := fun hu => k145 a1 hu
    let p12 := of_not_ne (fun hu => k48 p10 hu p11)
    let p13 := fun hu => k254 hu p12
    let p14 := fun hu => k184 p9 hu
    let p15 := fun hu => k207 hu a0
    let p16 := of_not_ne (fun hu => k30 p14 p15 hu)
    let p17 := fun hu => k205 p16 hu
    k46 p0 p13 p17
  have k310 : c 28 = 2 → c 12 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k267 hu
    let p1 := fun hu => k138 a1 hu
    let p2 := of_not_ne (fun hu => k19 p0 hu p1)
    let p3 := fun hu => k162 p2 hu
    let p4 := fun hu => k186 hu a0
    let p5 := of_not_ne (fun hu => k24 hu p3 p4)
    let p6 := fun hu => k274 hu
    let p7 := fun hu => k205 a0 hu
    let p8 := of_not_ne (fun hu => k46 p6 hu p7)
    let p9 := fun hu => k254 p8 hu
    let p10 := fun hu => k145 a1 hu
    let p11 := of_not_ne (fun hu => k48 hu p9 p10)
    k189 p5 p11
  have k311 : c 48 = 2 → c 9 = 2 → c 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k181 hu a0
    let p1 := of_not_ne (fun hu => k22 hu a2 p0)
    let p2 := fun hu => k86 hu p1
    let p3 := fun hu => k261 hu
    let p4 := fun hu => k70 hu a0
    let p5 := of_not_ne (fun hu => k4 p3 hu p4)
    let p6 := fun hu => k66 p5 hu
    let p7 := of_not_ne (fun hu => k7 p2 p6 hu)
    let p8 := of_not_ne (fun hu => k281 a1 p6 hu)
    k91 p7 p8
  have k312 : c 8 = 2 → c 31 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k260 hu
    let p1 := fun hu => k113 a0 hu
    let p2 := of_not_ne (fun hu => k33 hu a1 p1)
    let p3 := fun hu => k141 hu p2
    let p4 := fun hu => k268 hu
    let p5 := fun hu => k107 a0 hu
    let p6 := of_not_ne (fun hu => k21 p4 hu p5)
    let p7 := fun hu => k139 hu p6
    let p8 := of_not_ne (fun hu => k15 p3 p7 hu)
    let p9 := fun hu => k309 hu p8
    let p10 := of_not_ne (fun hu => k285 a0 hu)
    let p11 := fun hu => k275 hu
    let p12 := fun hu => k308 hu a1
    let p13 := of_not_ne (fun hu => k54 p11 hu p12)
    let p14 := fun hu => k182 hu p13
    let p15 := fun hu => k311 hu p10 p14
    let p16 := of_not_ne (fun hu => k53 hu p9 p15)
    let p17 := fun hu => k206 hu p16
    let p18 := fun hu => k310 hu p8
    let p19 := of_not_ne (fun hu => k30 p17 hu p18)
    let p20 := fun hu => k64 hu p19
    let p21 := fun hu => k179 hu p16
    let p22 := of_not_ne (fun hu => k22 p21 p14 hu)
    let p23 := fun hu => k63 hu p22
    k3 p0 p20 p23
  have k313 : c 9 = 2 → c 8 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k276 hu
    let p1 := fun hu => k120 a0 hu
    let p2 := of_not_ne (fun hu => k31 hu p0 p1)
    let p3 := fun hu => k110 hu p2
    let p4 := fun hu => k269 hu
    let p5 := fun hu => k115 a0 hu
    let p6 := of_not_ne (fun hu => k23 p4 hu p5)
    let p7 := fun hu => k108 hu p6
    k11 p3 p7 a1
  have k314 : c 24 = 2 → c 6 ≠ 2 → c 15 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k158 hu a0
    let p1 := of_not_ne (fun hu => k18 hu a2 p0)
    let p2 := fun hu => k94 hu p1
    let p3 := fun hu => k259 hu
    let p4 := fun hu => k60 hu a0
    let p5 := of_not_ne (fun hu => k2 p3 hu p4)
    let p6 := fun hu => k56 p5 hu
    k9 p2 p6 a1
  have k315 : c 24 = 0 → c 5 ≠ 2 → c 15 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k270 hu
    let p1 := fun hu => k89 hu a0
    let p2 := of_not_ne (fun hu => k7 p1 hu a1)
    let p3 := fun hu => k92 p2 hu
    let p4 := fun hu => k156 hu a0
    let p5 := of_not_ne (fun hu => k18 p4 a2 hu)
    let p6 := fun hu => k160 p5 hu
    k38 p0 p3 p6
  have k316 : c 6 = 2 → c 9 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k98 a0 hu
    let p1 := fun hu => k302 hu p0
    let p2 := of_not_ne (fun hu => k12 p1 hu a1)
    let p3 := fun hu => k273 hu
    let p4 := fun hu => k100 a0 hu
    let p5 := of_not_ne (fun hu => k45 p3 hu p4)
    k121 p2 p5
  have k317 : c 31 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k312 hu a0
    let p1 := fun hu => k305 hu p0 a0
    let p2 := fun hu => k306 hu p0 a0
    let p3 := fun hu => k275 hu
    let p4 := fun hu => k308 hu a0
    let p5 := of_not_ne (fun hu => k54 p3 hu p4)
    let p6 := fun hu => k191 hu p5
    let p7 := fun hu => k313 hu p0
    let p8 := fun hu => k316 hu p7
    let p9 := fun hu => k303 hu p7
    let p10 := fun hu => k314 hu p8 p9
    let p11 := of_not_ne (fun hu => k25 hu p6 p10)
    let p12 := of_not_ne (fun hu => k315 p11 hu p9)
    let p13 := fun hu => k8 hu p12
    let p14 := fun hu => k88 p12 hu
    k304 p1 p2 p13 p0 p14 a0
  have k318 : c 25 = 1 → False := fun a0 =>
    let p0 := fun hu => k193 a0 hu
    k317 p0
  have k319 : c 27 = 2 → c 17 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k318 hu
    let p1 := fun hu => k264 hu
    let p2 := fun hu => k127 hu a0
    let p3 := of_not_ne (fun hu => k13 hu p1 p2)
    let p4 := fun hu => k128 p3 hu
    let p5 := fun hu => k79 hu a0
    let p6 := of_not_ne (fun hu => k5 a2 hu p5)
    let p7 := fun hu => k75 p6 hu
    let p8 := of_not_ne (fun hu => k20 hu p7 a1)
    let p9 := fun hu => k167 p8 hu
    let p10 := fun hu => k123 p3 hu
    let p11 := fun hu => k72 p6 hu
    let p12 := of_not_ne (fun hu => k17 p10 p11 hu)
    let p13 := fun hu => k155 p12 hu
    let p14 := of_not_ne (fun hu => k52 p9 hu p13)
    let p15 := fun hu => k225 hu p14
    let p16 := of_not_ne (fun hu => k36 p4 p15 hu)
    let p17 := fun hu => k195 hu p16
    let p18 := of_not_ne (fun hu => k26 hu p0 p17)
    let p19 := fun hu => k198 p18 hu
    let p20 := fun hu => k257 p14 hu
    let p21 := fun hu => k299 p18 hu
    k55 p19 p20 p21
  have k320 : c 30 = 2 → c 46 ≠ 1 → c 27 ≠ 1 → c 44 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k166 hu a0
    let p1 := fun hu => k319 hu p0 a4
    let p2 := of_not_ne (fun hu => k28 hu a2 p1)
    let p3 := fun hu => k131 hu p2
    let p4 := fun hu => k265 hu
    let p5 := of_not_ne (fun hu => k14 p3 p4 hu)
    let p6 := fun hu => k136 p5 hu
    let p7 := of_not_ne (fun hu => k50 hu a1 p6)
    let p8 := fun hu => k251 hu p7
    let p9 := fun hu => k134 p5 hu
    let p10 := of_not_ne (fun hu => k47 a3 hu p9)
    let p11 := fun hu => k249 hu p10
    let p12 := fun hu => k218 a0 hu
    k44 p8 p11 p12
  have k321 : c 47 = 1 → c 39 ≠ 2 → c 38 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k257 a0 hu
    let p1 := fun hu => k291 hu a0 a1
    let p2 := fun hu => k318 hu
    let p3 := of_not_ne (fun hu => k26 p1 p2 hu)
    let p4 := fun hu => k199 p3 hu
    let p5 := of_not_ne (fun hu => k55 hu p0 p4)
    let p6 := fun hu => k245 hu p5
    let p7 := fun hu => k197 p3 hu
    let p8 := of_not_ne (fun hu => k41 a2 hu p7)
    let p9 := fun hu => k238 p8 hu
    k42 p6 p9 a1
  have k322 : c 46 ≠ 2 → c 41 ≠ 1 → c 34 ≠ 1 → c 30 ≠ 2 → c 46 ≠ 1 → c 32 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k297 a3 a5 a0 hu
    let p1 := of_not_ne (fun hu => k50 hu a4 a0)
    let p2 := fun hu => k251 hu p1
    let p3 := of_not_ne (fun hu => k44 p2 a1 hu)
    let p4 := fun hu => k244 hu p3
    let p5 := fun hu => k240 hu p1
    let p6 := fun hu => k321 hu p4 p5
    let p7 := of_not_ne (fun hu => k52 p0 p6 hu)
    let p8 := fun hu => k231 hu p7
    let p9 := of_not_ne (fun hu => k37 hu a2 p8)
    let p10 := fun hu => k226 p9 hu
    let p11 := of_not_ne (fun hu => k42 p10 hu p4)
    let p12 := fun hu => k246 p11 hu
    let p13 := fun hu => k258 p7 hu
    let p14 := of_not_ne (fun hu => k55 hu p12 p13)
    let p15 := fun hu => k198 hu p14
    let p16 := fun hu => k318 hu
    let p17 := fun hu => k238 hu p11
    let p18 := of_not_ne (fun hu => k41 p5 p17 hu)
    let p19 := fun hu => k197 hu p18
    k26 p15 p16 p19
  have k323 : c 47 = 0 → c 39 ≠ 0 → c 46 = 2 → c 34 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k229 hu a0
    let p1 := of_not_ne (fun hu => k37 p0 a3 hu)
    let p2 := fun hu => k228 p1 hu
    let p3 := of_not_ne (fun hu => k286 a2 hu a3 p2)
    let p4 := fun hu => k196 hu p3
    let p5 := fun hu => k318 hu
    let p6 := of_not_ne (fun hu => k26 p4 p5 hu)
    let p7 := fun hu => k256 a0 hu
    let p8 := of_not_ne (fun hu => k42 a1 hu p2)
    let p9 := fun hu => k246 p8 hu
    let p10 := of_not_ne (fun hu => k55 p7 p9 hu)
    k199 p6 p10
  have k324 : c 37 = 0 → c 32 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k318 hu
    let p1 := fun hu => k264 hu
    let p2 := fun hu => k265 hu
    let p3 := fun hu => k213 hu a0
    let p4 := fun hu => k219 hu a0
    let p5 := of_not_ne (fun hu => k34 p4 hu a1)
    let p6 := fun hu => k223 p5 hu
    let p7 := fun hu => k202 hu p5
    let p8 := fun hu => k234 a0 hu
    let p9 := fun hu => k80 hu a0
    let p10 := fun hu => k320 hu p6 p7 p8 p9
    let p11 := of_not_ne (fun hu => k32 p3 hu p10)
    let p12 := fun hu => k217 p11 hu
    let p13 := fun hu => k211 p11 hu
    let p14 := of_not_ne (fun hu => k322 hu p12 p13 p10 p6 p4)
    let p15 := fun hu => k136 hu p14
    let p16 := of_not_ne (fun hu => k14 hu p2 p15)
    let p17 := fun hu => k131 p16 hu
    let p18 := of_not_ne (fun hu => k28 p17 p7 hu)
    let p19 := fun hu => k127 hu p18
    let p20 := of_not_ne (fun hu => k13 hu p1 p19)
    let p21 := fun hu => k128 p20 hu
    let p22 := fun hu => k253 hu p14
    let p23 := of_not_ne (fun hu => k44 hu p12 p22)
    let p24 := fun hu => k243 hu p23
    let p25 := fun hu => k323 hu p24 p14 p13
    let p26 := of_not_ne (fun hu => k319 p18 hu p9)
    let p27 := fun hu => k169 p26 hu
    let p28 := of_not_ne (fun hu => k52 p25 hu p27)
    let p29 := fun hu => k225 hu p28
    let p30 := of_not_ne (fun hu => k36 p21 p29 hu)
    let p31 := fun hu => k195 hu p30
    let p32 := of_not_ne (fun hu => k26 hu p0 p31)
    let p33 := fun hu => k198 p32 hu
    let p34 := fun hu => k257 p28 hu
    let p35 := fun hu => k299 p32 hu
    k55 p33 p34 p35
  have k325 : c 37 = 1 → c 32 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k81 hu a0
    let p1 := fun hu => k214 hu a0
    let p2 := fun hu => k235 a0 hu
    let p3 := fun hu => k220 hu a0
    let p4 := of_not_ne (fun hu => k34 hu p3 a1)
    let p5 := fun hu => k147 hu p4
    let p6 := fun hu => k266 hu
    let p7 := of_not_ne (fun hu => k16 p5 p6 hu)
    let p8 := fun hu => k152 p7 hu
    let p9 := of_not_ne (fun hu => k47 hu p2 p8)
    let p10 := fun hu => k248 hu p9
    let p11 := fun hu => k133 hu p9
    let p12 := fun hu => k265 hu
    let p13 := of_not_ne (fun hu => k14 p11 p12 hu)
    let p14 := fun hu => k136 p13 hu
    let p15 := fun hu => k201 hu p4
    let p16 := fun hu => k287 hu p8 p14 p15
    let p17 := of_not_ne (fun hu => k44 p10 p16 hu)
    let p18 := fun hu => k218 hu p17
    let p19 := of_not_ne (fun hu => k32 hu p1 p18)
    let p20 := fun hu => k164 hu p19
    let p21 := of_not_ne (fun hu => k288 p9 p14 p15 hu)
    let p22 := fun hu => k237 p21 hu
    let p23 := fun hu => k244 hu p17
    let p24 := of_not_ne (fun hu => k42 p22 hu p23)
    let p25 := fun hu => k246 p24 hu
    let p26 := fun hu => k196 hu p21
    let p27 := fun hu => k318 hu
    let p28 := of_not_ne (fun hu => k26 p26 p27 hu)
    let p29 := fun hu => k199 p28 hu
    let p30 := of_not_ne (fun hu => k55 hu p25 p29)
    let p31 := fun hu => k256 hu p30
    let p32 := fun hu => k210 p19 hu
    let p33 := fun hu => k227 hu p24
    let p34 := of_not_ne (fun hu => k37 p32 p33 hu)
    let p35 := fun hu => k231 p34 hu
    let p36 := of_not_ne (fun hu => k52 p31 hu p35)
    let p37 := fun hu => k168 hu p36
    let p38 := of_not_ne (fun hu => k20 p20 p37 hu)
    let p39 := fun hu => k76 hu p38
    let p40 := of_not_ne (fun hu => k5 hu p0 p39)
    let p41 := fun hu => k71 p40 hu
    let p42 := fun hu => k154 hu p36
    let p43 := fun hu => k225 hu p36
    let p44 := fun hu => k195 p28 hu
    let p45 := of_not_ne (fun hu => k36 hu p43 p44)
    let p46 := fun hu => k128 hu p45
    let p47 := fun hu => k264 hu
    let p48 := of_not_ne (fun hu => k13 p46 p47 hu)
    let p49 := fun hu => k124 p48 hu
    k17 p41 p42 p49
  have k326 : c 27 = 0 → c 47 = 1 → c 32 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k131 hu a0
    let p1 := fun hu => k265 hu
    let p2 := of_not_ne (fun hu => k14 p0 p1 hu)
    let p3 := fun hu => k136 p2 hu
    let p4 := fun hu => k230 hu a1
    let p5 := fun hu => k324 hu a2
    let p6 := fun hu => k325 hu a2
    let p7 := of_not_ne (fun hu => k40 p5 p6 hu)
    let p8 := fun hu => k215 hu p7
    let p9 := fun hu => k201 a0 hu
    let p10 := of_not_ne (fun hu => k34 p9 hu a2)
    let p11 := fun hu => k223 p10 hu
    let p12 := of_not_ne (fun hu => k322 p3 hu p4 p8 p11 p9)
    let p13 := fun hu => k217 hu p12
    let p14 := of_not_ne (fun hu => k32 hu p13 p8)
    let p15 := fun hu => k210 p14 hu
    let p16 := of_not_ne (fun hu => k50 hu p11 p3)
    let p17 := fun hu => k240 hu p16
    let p18 := of_not_ne (fun hu => k321 a1 hu p17)
    let p19 := fun hu => k228 hu p18
    k37 p15 p4 p19
  have k327 : c 10 = 2 → c 27 ≠ 0 → c 14 ≠ 1 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k124 a0 hu
    let p1 := of_not_ne (fun hu => k17 hu a2 p0)
    let p2 := fun hu => k71 hu p1
    let p3 := fun hu => k127 a0 hu
    let p4 := of_not_ne (fun hu => k28 a1 hu p3)
    let p5 := fun hu => k78 hu p4
    k5 p2 p5 a3
  have k328 : c 47 = 1 → c 32 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k318 hu
    let p1 := fun hu => k264 hu
    let p2 := fun hu => k326 hu a0 a1
    let p3 := fun hu => k154 hu a0
    let p4 := fun hu => k324 hu a1
    let p5 := fun hu => k325 hu a1
    let p6 := of_not_ne (fun hu => k40 p4 p5 hu)
    let p7 := fun hu => k82 hu p6
    let p8 := fun hu => k327 hu p2 p3 p7
    let p9 := of_not_ne (fun hu => k13 hu p1 p8)
    let p10 := fun hu => k128 p9 hu
    let p11 := fun hu => k225 hu a0
    let p12 := of_not_ne (fun hu => k36 p10 p11 hu)
    let p13 := fun hu => k195 hu p12
    let p14 := of_not_ne (fun hu => k26 hu p0 p13)
    let p15 := fun hu => k198 p14 hu
    let p16 := fun hu => k257 a0 hu
    let p17 := fun hu => k299 p14 hu
    k55 p15 p16 p17
  have k329 : c 46 = 2 → c 47 = 0 → c 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k265 hu
    let p1 := fun hu => k136 hu a0
    let p2 := of_not_ne (fun hu => k14 hu p0 p1)
    let p3 := fun hu => k133 p2 hu
    let p4 := fun hu => k236 a2 hu
    let p5 := of_not_ne (fun hu => k47 p3 hu p4)
    let p6 := fun hu => k249 hu p5
    let p7 := fun hu => k253 hu a0
    let p8 := of_not_ne (fun hu => k44 hu p6 p7)
    let p9 := fun hu => k216 hu p8
    let p10 := fun hu => k215 hu a2
    let p11 := of_not_ne (fun hu => k32 p9 hu p10)
    let p12 := fun hu => k243 hu p8
    let p13 := of_not_ne (fun hu => k323 a1 p12 a0 hu)
    k211 p11 p13
  have k330 : c 47 = 0 → c 27 ≠ 0 → c 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k236 a2 hu
    let p1 := fun hu => k329 hu a0 a2
    let p2 := fun hu => k287 hu p0 p1 a1
    let p3 := fun hu => k215 hu a2
    let p4 := of_not_ne (fun hu => k297 p3 hu p1 a0)
    let p5 := of_not_ne (fun hu => k289 p4 p1 hu)
    let p6 := fun hu => k237 p5 hu
    let p7 := fun hu => k256 a0 hu
    let p8 := fun hu => k196 hu p5
    let p9 := fun hu => k318 hu
    let p10 := of_not_ne (fun hu => k26 p8 p9 hu)
    let p11 := fun hu => k199 p10 hu
    let p12 := of_not_ne (fun hu => k55 p7 hu p11)
    let p13 := fun hu => k246 hu p12
    let p14 := of_not_ne (fun hu => k42 p6 p13 hu)
    let p15 := fun hu => k244 p14 hu
    let p16 := of_not_ne (fun hu => k44 hu p2 p15)
    let p17 := fun hu => k216 hu p16
    let p18 := fun hu => k229 hu a0
    let p19 := fun hu => k228 hu p14
    let p20 := of_not_ne (fun hu => k37 p18 hu p19)
    let p21 := fun hu => k211 hu p20
    k32 p17 p21 p3
  have k331 : c 46 ≠ 2 → c 30 = 0 → c 27 ≠ 0 → c 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k210 a1 hu
    let p1 := fun hu => k213 a1 hu
    let p2 := fun hu => k325 hu a3
    let p3 := of_not_ne (fun hu => k40 p1 p2 hu)
    let p4 := fun hu => k330 hu a2 p3
    let p5 := fun hu => k328 hu a3
    let p6 := of_not_ne (fun hu => k52 p4 p5 hu)
    let p7 := fun hu => k231 hu p6
    let p8 := of_not_ne (fun hu => k37 p0 hu p7)
    let p9 := fun hu => k290 hu a0 a2
    let p10 := of_not_ne (fun hu => k34 hu p9 a3)
    let p11 := of_not_ne (fun hu => k289 p10 a0 hu)
    let p12 := fun hu => k237 p11 hu
    let p13 := fun hu => k216 a1 hu
    let p14 := fun hu => k236 p3 hu
    let p15 := fun hu => k287 hu p14 a0 a2
    let p16 := of_not_ne (fun hu => k44 p13 p15 hu)
    let p17 := fun hu => k244 hu p16
    let p18 := of_not_ne (fun hu => k42 p12 hu p17)
    k227 p8 p18
  have k332 : c 30 = 0 → c 27 ≠ 0 → c 32 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k265 hu
    let p1 := of_not_ne (fun hu => k331 hu a0 a1 a2)
    let p2 := fun hu => k136 hu p1
    let p3 := of_not_ne (fun hu => k14 hu p0 p2)
    let p4 := fun hu => k133 p3 hu
    let p5 := fun hu => k216 a0 hu
    let p6 := fun hu => k253 hu p1
    let p7 := of_not_ne (fun hu => k44 p5 hu p6)
    let p8 := fun hu => k249 p7 hu
    let p9 := fun hu => k213 a0 hu
    let p10 := fun hu => k325 hu a2
    let p11 := of_not_ne (fun hu => k40 p9 p10 hu)
    let p12 := fun hu => k236 p11 hu
    k47 p4 p8 p12
  have k333 : c 27 ≠ 0 → c 32 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k332 hu a0 a1
    let p1 := fun hu => k324 hu a1
    let p2 := fun hu => k325 hu a1
    let p3 := of_not_ne (fun hu => k40 p1 p2 hu)
    let p4 := fun hu => k215 hu p3
    let p5 := of_not_ne (fun hu => k32 p0 hu p4)
    let p6 := fun hu => k165 hu p5
    let p7 := fun hu => k330 hu a0 p3
    let p8 := fun hu => k328 hu a1
    let p9 := of_not_ne (fun hu => k52 p7 p8 hu)
    let p10 := fun hu => k169 hu p9
    let p11 := of_not_ne (fun hu => k20 hu p6 p10)
    let p12 := fun hu => k74 hu p11
    let p13 := fun hu => k82 hu p3
    let p14 := of_not_ne (fun hu => k5 p12 hu p13)
    let p15 := fun hu => k319 hu p10 p12
    let p16 := of_not_ne (fun hu => k28 a0 hu p15)
    k78 p14 p16
  have k334 : c 32 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k333 hu a0)
    let p1 := fun hu => k131 hu p0
    let p2 := fun hu => k265 hu
    let p3 := of_not_ne (fun hu => k14 p1 p2 hu)
    let p4 := fun hu => k136 p3 hu
    let p5 := fun hu => k77 hu p0
    let p6 := fun hu => k324 hu a0
    let p7 := fun hu => k325 hu a0
    let p8 := of_not_ne (fun hu => k40 p6 p7 hu)
    let p9 := fun hu => k82 hu p8
    let p10 := of_not_ne (fun hu => k5 p5 hu p9)
    let p11 := fun hu => k75 p10 hu
    let p12 := fun hu => k215 hu p8
    let p13 := fun hu => k201 p0 hu
    let p14 := fun hu => k297 p12 p13 p4 hu
    let p15 := fun hu => k328 hu a0
    let p16 := of_not_ne (fun hu => k52 p14 p15 hu)
    let p17 := fun hu => k169 hu p16
    let p18 := of_not_ne (fun hu => k20 hu p11 p17)
    let p19 := fun hu => k164 p18 hu
    let p20 := of_not_ne (fun hu => k32 p19 hu p12)
    let p21 := fun hu => k217 p20 hu
    let p22 := fun hu => k211 p20 hu
    let p23 := of_not_ne (fun hu => k34 p13 hu a0)
    let p24 := fun hu => k223 p23 hu
    k322 p4 p21 p22 p12 p24 p13
  have k335 : c 32 = 0 → False := fun a0 =>
    let p0 := fun hu => k201 hu a0
    let p1 := fun hu => k35 a0 hu
    k333 p0 p1
  have k336 : c 13 = 2 → False := fun a0 =>
    let p0 := fun hu => k148 a0 hu
    k334 p0
  have k337 : c 46 = 2 → False := fun a0 =>
    let p0 := fun hu => k224 hu a0
    k334 p0
  have k338 : c 30 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k334 hu)
    let p1 := fun hu => k337 hu
    k295 a0 p0 p1
  have k339 : c 13 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k266 hu
    let p1 := fun hu => k336 hu
    k16 a0 p0 p1
  have k340 : c 38 = 0 → False := fun a0 =>
    let p0 := fun hu => k149 hu a0
    k339 p0
  have k341 : c 44 = 0 → False := fun a0 =>
    let p0 := fun hu => k151 hu a0
    k339 p0
  have k342 : c 30 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k338 hu
    let p1 := of_not_ne (fun hu => k32 p0 hu a0)
    let p2 := fun hu => k211 p1 hu
    let p3 := of_not_ne (fun hu => k334 hu)
    let p4 := fun hu => k337 hu
    let p5 := fun hu => k296 p3 a0 p4 hu
    let p6 := fun hu => k340 hu
    let p7 := fun hu => k217 p1 hu
    let p8 := fun hu => k335 hu
    let p9 := of_not_ne (fun hu => k322 p4 p7 p2 a0 hu p8)
    let p10 := fun hu => k241 hu p9
    let p11 := of_not_ne (fun hu => k41 p6 p10 hu)
    let p12 := fun hu => k239 p11 hu
    let p13 := fun hu => k321 hu p12 p6
    let p14 := of_not_ne (fun hu => k52 p5 p13 hu)
    let p15 := fun hu => k231 hu p14
    let p16 := of_not_ne (fun hu => k37 hu p2 p15)
    let p17 := fun hu => k226 p16 hu
    let p18 := fun hu => k318 hu
    let p19 := fun hu => k197 hu p11
    let p20 := of_not_ne (fun hu => k26 hu p18 p19)
    let p21 := fun hu => k198 p20 hu
    let p22 := fun hu => k258 p14 hu
    let p23 := of_not_ne (fun hu => k55 p21 hu p22)
    let p24 := fun hu => k246 hu p23
    k42 p17 p24 p12
  have k343 : c 41 = 2 → False := fun a0 =>
    let p0 := fun hu => k218 hu a0
    k342 p0
  have k344 : c 46 = 1 → False := fun a0 =>
    let p0 := fun hu => k318 hu
    let p1 := fun hu => k340 hu
    let p2 := fun hu => k241 hu a0
    let p3 := of_not_ne (fun hu => k41 p1 p2 hu)
    let p4 := fun hu => k197 hu p3
    let p5 := of_not_ne (fun hu => k26 hu p0 p4)
    let p6 := fun hu => k198 p5 hu
    let p7 := fun hu => k252 hu a0
    let p8 := fun hu => k343 hu
    let p9 := of_not_ne (fun hu => k44 hu p7 p8)
    let p10 := fun hu => k243 hu p9
    let p11 := fun hu => k239 p3 hu
    let p12 := of_not_ne (fun hu => k42 p10 hu p11)
    let p13 := fun hu => k246 p12 hu
    let p14 := fun hu => k51 a0 hu
    let p15 := fun hu => k298 p14 hu p1 p11
    let p16 := fun hu => k321 hu p11 p1
    let p17 := of_not_ne (fun hu => k52 p15 p16 hu)
    let p18 := fun hu => k258 p17 hu
    k55 p6 p13 p18
  have k345 : c 46 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k344 hu
    let p1 := fun hu => k337 hu
    k50 a0 p0 p1
  have k346 : c 11 = 0 → False := fun a0 =>
    let p0 := fun hu => k135 a0 hu
    k345 p0
  have k347 : c 41 = 0 → False := fun a0 =>
    let p0 := fun hu => k251 a0 hu
    k345 p0
  have k348 : c 11 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k346 hu
    let p1 := fun hu => k265 hu
    k14 p0 p1 a0
  have k349 : c 41 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k347 hu
    let p1 := fun hu => k343 hu
    k44 p0 a0 p1
  have k350 : c 44 = 2 → False := fun a0 =>
    let p0 := fun hu => k134 hu a0
    k348 p0
  have k351 : c 44 = 1 → False := fun a0 =>
    let p0 := fun hu => k249 hu a0
    k349 p0
  have k352 : False := 
    let p0 := fun hu => k341 hu
    let p1 := fun hu => k351 hu
    let p2 := fun hu => k350 hu
    k47 p0 p1 p2
  exact k352
