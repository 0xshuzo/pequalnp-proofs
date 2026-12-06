import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27628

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

end PEqualNP.Outside.L_lib_27628

open PEqualNP.Outside.L_lib_27628 in
theorem PEqualNP.Outside.L_lib_27628 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 34), (0, 41), (0, 44), (1, 14), (1, 21), (1, 38), (2, 26), (2, 43), (3, 10), (3, 29), (3, 31), (3, 33), (4, 23), (4, 26), (4, 41), (5, 12), (5, 15), (5, 35), (5, 39), (6, 14), (6, 29), (6, 50), (7, 34), (7, 35), (7, 44), (7, 48), (8, 14), (8, 36), (8, 37), (9, 11), (9, 14), (9, 37), (10, 14), (10, 36), (11, 12), (11, 21), (11, 26), (12, 14), (13, 26), (13, 43), (13, 49), (14, 20), (14, 22), (14, 24), (14, 28), (14, 31), (14, 32), (14, 39), (14, 46), (14, 51), (15, 32), (15, 40), (15, 46), (16, 18), (16, 19), (16, 30), (16, 47), (17, 19), (17, 23), (17, 26), (18, 26), (18, 48), (19, 49), (19, 52), (20, 29), (20, 33), (21, 22), (21, 37), (22, 35), (23, 43), (23, 49), (24, 33), (24, 38), (25, 26), (25, 34), (25, 48), (26, 30), (26, 44), (26, 45), (26, 52), (27, 28), (27, 29), (27, 31), (27, 50), (28, 42), (30, 49), (32, 42), (33, 36), (34, 45), (35, 46), (35, 47), (36, 38), (37, 38), (39, 40), (40, 42), (40, 51), (41, 43), (41, 45), (42, 50), (47, 48), (47, 52), (50, 51)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 1) (col0 14) (col0 n)
  have h : ∀ e ∈ [(0, 2), (0, 34), (0, 41), (0, 44), (1, 14), (1, 21), (1, 38), (2, 26), (2, 43), (3, 10), (3, 29), (3, 31), (3, 33), (4, 23), (4, 26), (4, 41), (5, 12), (5, 15), (5, 35), (5, 39), (6, 14), (6, 29), (6, 50), (7, 34), (7, 35), (7, 44), (7, 48), (8, 14), (8, 36), (8, 37), (9, 11), (9, 14), (9, 37), (10, 14), (10, 36), (11, 12), (11, 21), (11, 26), (12, 14), (13, 26), (13, 43), (13, 49), (14, 20), (14, 22), (14, 24), (14, 28), (14, 31), (14, 32), (14, 39), (14, 46), (14, 51), (15, 32), (15, 40), (15, 46), (16, 18), (16, 19), (16, 30), (16, 47), (17, 19), (17, 23), (17, 26), (18, 26), (18, 48), (19, 49), (19, 52), (20, 29), (20, 33), (21, 22), (21, 37), (22, 35), (23, 43), (23, 49), (24, 33), (24, 38), (25, 26), (25, 34), (25, 48), (26, 30), (26, 44), (26, 45), (26, 52), (27, 28), (27, 29), (27, 31), (27, 50), (28, 42), (30, 49), (32, 42), (33, 36), (34, 45), (35, 46), (35, 47), (36, 38), (37, 38), (39, 40), (40, 42), (40, 51), (41, 43), (41, 45), (42, 50), (47, 48), (47, 52), (50, 51)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 1) (col0 14) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 1 = 0 := perm_left (col0 1) (col0 14)
  have cv0 : c 14 = 1 := perm_right (col0 1) (col0 14) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have k0 : c 1 ≠ 0 → False := fun h => h cu0
  have k1 : c 14 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k4 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k5 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k6 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k7 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k10 : c 7 = 0 → c 7 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k11 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k12 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k13 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k14 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k15 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k16 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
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
  have k29 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k30 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k31 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k32 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k33 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k34 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k35 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k36 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k37 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k38 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k39 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k40 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k41 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k42 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k43 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k44 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k45 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k46 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k48 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k49 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k50 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k51 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k52 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k53 : c 47 = 1 → c 47 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k54 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k55 : c 48 = 0 → c 48 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k56 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k57 : c 49 = 1 → c 49 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k58 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k59 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k60 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k61 : c 0 = 0 → c 2 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k62 : c 0 = 1 → c 2 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k63 : c 0 = 2 → c 2 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k64 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k65 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k66 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k67 : c 0 = 0 → c 41 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k68 : c 0 = 1 → c 41 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k69 : c 0 = 2 → c 41 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k70 : c 0 = 0 → c 44 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k71 : c 0 = 1 → c 44 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k72 : c 0 = 2 → c 44 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k73 : c 1 = 0 → c 21 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k74 : c 1 = 0 → c 38 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k75 : c 2 = 0 → c 26 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k76 : c 2 = 1 → c 26 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k77 : c 2 = 2 → c 26 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k78 : c 2 = 0 → c 43 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k79 : c 2 = 1 → c 43 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k80 : c 2 = 2 → c 43 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k81 : c 3 = 0 → c 10 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k82 : c 3 = 2 → c 10 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k83 : c 3 = 0 → c 29 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k84 : c 3 = 1 → c 29 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k85 : c 3 = 2 → c 29 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k86 : c 3 = 0 → c 31 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k87 : c 3 = 2 → c 31 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k88 : c 3 = 1 → c 33 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k89 : c 3 = 2 → c 33 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k90 : c 4 = 0 → c 23 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k91 : c 4 = 1 → c 23 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k92 : c 4 = 2 → c 23 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k93 : c 4 = 0 → c 26 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k94 : c 4 = 1 → c 26 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k95 : c 4 = 2 → c 26 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k96 : c 4 = 0 → c 41 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k97 : c 4 = 1 → c 41 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k98 : c 4 = 2 → c 41 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k99 : c 5 = 0 → c 12 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k100 : c 5 = 2 → c 12 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k101 : c 5 = 0 → c 15 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k102 : c 5 = 1 → c 15 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k103 : c 5 = 2 → c 15 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k104 : c 5 = 0 → c 35 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k105 : c 5 = 1 → c 35 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k106 : c 5 = 2 → c 35 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k107 : c 5 = 0 → c 39 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k108 : c 5 = 2 → c 39 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k109 : c 6 = 1 → c 14 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k110 : c 6 = 0 → c 29 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k111 : c 6 = 2 → c 29 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k112 : c 6 = 0 → c 50 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k113 : c 6 = 2 → c 50 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k114 : c 7 = 0 → c 34 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k115 : c 7 = 1 → c 34 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k116 : c 7 = 2 → c 34 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k117 : c 7 = 0 → c 35 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k118 : c 7 = 1 → c 35 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k119 : c 7 = 2 → c 35 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k120 : c 7 = 0 → c 44 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k121 : c 7 = 1 → c 44 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k122 : c 7 = 2 → c 44 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k123 : c 7 = 0 → c 48 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k124 : c 7 = 1 → c 48 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k125 : c 7 = 2 → c 48 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k126 : c 8 = 1 → c 14 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k127 : c 8 = 0 → c 36 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k128 : c 8 = 2 → c 36 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k129 : c 8 = 0 → c 37 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k130 : c 8 = 2 → c 37 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k131 : c 9 = 0 → c 11 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k132 : c 9 = 2 → c 11 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k133 : c 9 = 1 → c 14 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k134 : c 9 = 0 → c 37 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k135 : c 9 = 2 → c 37 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k136 : c 10 = 1 → c 14 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k137 : c 10 = 0 → c 36 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k138 : c 10 = 2 → c 36 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k139 : c 11 = 0 → c 12 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k140 : c 11 = 2 → c 12 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k141 : c 11 = 1 → c 21 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k142 : c 11 = 2 → c 21 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k143 : c 11 = 0 → c 26 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k144 : c 11 = 1 → c 26 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k145 : c 11 = 2 → c 26 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k146 : c 12 = 1 → c 14 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k147 : c 13 = 0 → c 26 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k148 : c 13 = 1 → c 26 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k149 : c 13 = 2 → c 26 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k150 : c 13 = 0 → c 43 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k151 : c 13 = 1 → c 43 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k152 : c 13 = 2 → c 43 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k153 : c 13 = 0 → c 49 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k154 : c 13 = 1 → c 49 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k155 : c 13 = 2 → c 49 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k156 : c 14 = 1 → c 20 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k157 : c 14 = 1 → c 22 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k158 : c 14 = 1 → c 24 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k159 : c 14 = 1 → c 28 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k160 : c 14 = 1 → c 31 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k161 : c 14 = 1 → c 32 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k162 : c 14 = 1 → c 39 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k163 : c 14 = 1 → c 46 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k164 : c 14 = 1 → c 51 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k165 : c 15 = 0 → c 32 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k166 : c 15 = 2 → c 32 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k167 : c 15 = 0 → c 40 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k168 : c 15 = 1 → c 40 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k169 : c 15 = 2 → c 40 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k170 : c 15 = 0 → c 46 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k171 : c 15 = 2 → c 46 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k172 : c 16 = 0 → c 18 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k173 : c 16 = 1 → c 18 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k174 : c 16 = 2 → c 18 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k175 : c 16 = 0 → c 19 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k176 : c 16 = 1 → c 19 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k177 : c 16 = 2 → c 19 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k178 : c 16 = 0 → c 30 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k179 : c 16 = 1 → c 30 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k180 : c 16 = 2 → c 30 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k181 : c 16 = 0 → c 47 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k182 : c 16 = 1 → c 47 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k183 : c 16 = 2 → c 47 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k184 : c 17 = 0 → c 19 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k185 : c 17 = 1 → c 19 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k186 : c 17 = 2 → c 19 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k187 : c 17 = 0 → c 23 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k188 : c 17 = 1 → c 23 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k189 : c 17 = 2 → c 23 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k190 : c 17 = 0 → c 26 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k191 : c 17 = 1 → c 26 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k192 : c 17 = 2 → c 26 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k193 : c 18 = 0 → c 26 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k194 : c 18 = 1 → c 26 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k195 : c 18 = 2 → c 26 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k196 : c 18 = 0 → c 48 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k197 : c 18 = 1 → c 48 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k198 : c 18 = 2 → c 48 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k199 : c 19 = 0 → c 49 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k200 : c 19 = 1 → c 49 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k201 : c 19 = 2 → c 49 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k202 : c 19 = 0 → c 52 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k203 : c 19 = 1 → c 52 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k204 : c 19 = 2 → c 52 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k205 : c 20 = 0 → c 29 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k206 : c 20 = 2 → c 29 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k207 : c 20 = 0 → c 33 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k208 : c 20 = 2 → c 33 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k209 : c 21 = 2 → c 22 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k210 : c 21 = 1 → c 37 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k211 : c 21 = 2 → c 37 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k212 : c 22 = 0 → c 35 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k213 : c 23 = 0 → c 43 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k214 : c 23 = 1 → c 43 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k215 : c 23 = 2 → c 43 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k216 : c 23 = 0 → c 49 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k217 : c 23 = 1 → c 49 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k218 : c 23 = 2 → c 49 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k219 : c 24 = 0 → c 33 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k220 : c 24 = 2 → c 38 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k221 : c 25 = 0 → c 26 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k222 : c 25 = 1 → c 26 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k223 : c 25 = 2 → c 26 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k224 : c 25 = 0 → c 34 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k225 : c 25 = 1 → c 34 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k226 : c 25 = 2 → c 34 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k227 : c 25 = 0 → c 48 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k228 : c 25 = 1 → c 48 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k229 : c 25 = 2 → c 48 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k230 : c 26 = 0 → c 30 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k231 : c 26 = 1 → c 30 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k232 : c 26 = 2 → c 30 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k233 : c 26 = 0 → c 44 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k234 : c 26 = 1 → c 44 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k235 : c 26 = 2 → c 44 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k236 : c 26 = 0 → c 45 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k237 : c 26 = 1 → c 45 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k238 : c 26 = 2 → c 45 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k239 : c 26 = 0 → c 52 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k240 : c 26 = 1 → c 52 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k241 : c 26 = 2 → c 52 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k242 : c 27 = 0 → c 28 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k243 : c 27 = 2 → c 28 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k244 : c 27 = 0 → c 29 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k245 : c 27 = 1 → c 29 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k246 : c 27 = 2 → c 29 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k247 : c 27 = 0 → c 31 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k248 : c 27 = 2 → c 31 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k249 : c 27 = 0 → c 50 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k250 : c 27 = 1 → c 50 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k251 : c 27 = 2 → c 50 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k252 : c 28 = 0 → c 42 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k253 : c 28 = 2 → c 42 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k254 : c 30 = 0 → c 49 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k255 : c 30 = 1 → c 49 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k256 : c 30 = 2 → c 49 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k257 : c 32 = 0 → c 42 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k258 : c 32 = 2 → c 42 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k259 : c 33 = 0 → c 36 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k260 : c 33 = 1 → c 36 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k261 : c 33 = 2 → c 36 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k262 : c 34 = 0 → c 45 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k263 : c 34 = 1 → c 45 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k264 : c 34 = 2 → c 45 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k265 : c 35 = 0 → c 46 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k266 : c 35 = 2 → c 46 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k267 : c 35 = 0 → c 47 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k268 : c 35 = 1 → c 47 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k269 : c 35 = 2 → c 47 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k270 : c 36 = 1 → c 38 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k271 : c 36 = 2 → c 38 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k272 : c 37 = 1 → c 38 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k273 : c 37 = 2 → c 38 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k274 : c 39 = 0 → c 40 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k275 : c 39 = 2 → c 40 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k276 : c 40 = 0 → c 42 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k277 : c 40 = 1 → c 42 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k278 : c 40 = 2 → c 42 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k279 : c 40 = 0 → c 51 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k280 : c 40 = 2 → c 51 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k281 : c 41 = 0 → c 43 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k282 : c 41 = 1 → c 43 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k283 : c 41 = 2 → c 43 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k284 : c 41 = 0 → c 45 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k285 : c 41 = 1 → c 45 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k286 : c 41 = 2 → c 45 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k287 : c 42 = 0 → c 50 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k288 : c 42 = 1 → c 50 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k289 : c 42 = 2 → c 50 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k290 : c 47 = 0 → c 48 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k291 : c 47 = 1 → c 48 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k292 : c 47 = 2 → c 48 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k293 : c 47 = 0 → c 52 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k294 : c 47 = 1 → c 52 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k295 : c 47 = 2 → c 52 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k296 : c 50 = 0 → c 51 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k297 : c 50 = 2 → c 51 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k298:c 21 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k73 p0 a0
  have k299:c 38 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k74 p0 a0
  have k300:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k109 a0 p0
  have k301:c 8 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k126 a0 p0
  have k302:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k133 a0 p0
  have k303:c 10 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k136 a0 p0
  have k304:c 12 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k146 a0 p0
  have k305:c 20 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k156 p0 a0
  have k306:c 22 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k157 p0 a0
  have k307:c 24 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k158 p0 a0
  have k308:c 28 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k159 p0 a0
  have k309:c 31 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k160 p0 a0
  have k310:c 32 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k161 p0 a0
  have k311:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k162 p0 a0
  have k312:c 46 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k163 p0 a0
  have k313:c 51 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k164 p0 a0
  have k314:c 45 = 2 → c 7 = 1 → c 25 ≠ 2 → c 13 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k115 a1 hu
   let p1:=fun hu=>k264 hu a0
   let p2:=nn (fun hu=>k37 hu p0 p1)
   let p3:=fun hu=>k64 hu p2
   let p4:=fun hu=>k224 hu p2
   let p5:=nn (fun hu=>k27 p4 hu a2)
   let p6:=fun hu=>k222 p5 hu
   let p7:=nn (fun hu=>k28 hu p6 a4)
   let p8:=fun hu=>k233 p7 hu
   let p9:=fun hu=>k121 a1 hu
   let p10:=nn (fun hu=>k49 p8 p9 hu)
   let p11:=fun hu=>k72 hu p10
   let p12:=nn (fun hu=>k2 p3 hu p11)
   let p13:=fun hu=>k68 p12 hu
   let p14:=fun hu=>k286 hu a0
   let p15:=nn (fun hu=>k45 hu p13 p14)
   let p16:=fun hu=>k281 p15 hu
   let p17:=fun hu=>k147 hu p7
   let p18:=nn (fun hu=>k16 p17 hu a3)
   let p19:=fun hu=>k151 p18 hu
   let p20:=fun hu=>k75 hu p7
   let p21:=fun hu=>k62 p12 hu
   let p22:=nn (fun hu=>k3 p20 p21 hu)
   let p23:=fun hu=>k80 p22 hu
   k48 p16 p19 p23
  have k315:c 43 = 0 → c 45 ≠ 2 → c 49 = 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 hu a0
   let p1:=fun hu=>k150 hu a0
   let p2:=fun hu=>k155 hu a2
   let p3:=nn (fun hu=>k16 p1 hu p2)
   let p4:=fun hu=>k148 p3 hu
   let p5:=nn (fun hu=>k28 hu p4 a3)
   let p6:=fun hu=>k236 p5 hu
   let p7:=nn (fun hu=>k50 p6 hu a1)
   let p8:=fun hu=>k285 hu p7
   let p9:=fun hu=>k93 hu p5
   let p10:=fun hu=>k213 hu a0
   let p11:=fun hu=>k218 hu a2
   let p12:=nn (fun hu=>k25 p10 hu p11)
   let p13:=fun hu=>k91 hu p12
   let p14:=nn (fun hu=>k5 p9 p13 hu)
   let p15:=fun hu=>k98 p14 hu
   k45 p0 p8 p15
  have k316:c 43 = 1 → c 45 ≠ 2 → c 49 = 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k151 hu a0
   let p1:=fun hu=>k155 hu a2
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k147 p2 hu
   let p4:=nn (fun hu=>k28 p3 hu a3)
   let p5:=fun hu=>k237 p4 hu
   let p6:=nn (fun hu=>k50 hu p5 a1)
   let p7:=fun hu=>k284 hu p6
   let p8:=fun hu=>k282 hu a0
   let p9:=fun hu=>k214 hu a0
   let p10:=fun hu=>k218 hu a2
   let p11:=nn (fun hu=>k25 hu p9 p10)
   let p12:=fun hu=>k90 hu p11
   let p13:=fun hu=>k94 hu p4
   let p14:=nn (fun hu=>k5 p12 p13 hu)
   let p15:=fun hu=>k98 p14 hu
   k45 p7 p8 p15
  have k317:c 41 = 0 → c 0 ≠ 2 → c 2 ≠ 2 → c 45 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k67 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a1)
   let p2:=fun hu=>k62 p1 hu
   let p3:=nn (fun hu=>k3 hu p2 a2)
   let p4:=fun hu=>k284 a0 hu
   let p5:=nn (fun hu=>k50 p4 hu a3)
   let p6:=fun hu=>k237 hu p5
   let p7:=nn (fun hu=>k28 hu p6 a4)
   k75 p3 p7
  have k318:c 0 ≠ 2 → c 41 ≠ 2 → c 2 ≠ 2 → c 45 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k317 hu a0 a2 a3 a4
   let p1:=nn (fun hu=>k45 p0 hu a1)
   let p2:=fun hu=>k68 hu p1
   let p3:=nn (fun hu=>k2 hu p2 a0)
   let p4:=fun hu=>k61 p3 hu
   let p5:=nn (fun hu=>k3 p4 hu a2)
   let p6:=fun hu=>k285 p1 hu
   let p7:=nn (fun hu=>k50 hu p6 a3)
   let p8:=fun hu=>k236 hu p7
   let p9:=nn (fun hu=>k28 p8 hu a4)
   k76 p5 p9
  have k319:c 7 = 1 → c 25 ≠ 2 → c 49 = 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k115 a0 hu
   let p1:=fun hu=>k155 hu a2
   let p2:=fun hu=>k314 hu a0 a1 p1 a3
   let p3:=fun hu=>k315 hu p2 a2 a3
   let p4:=fun hu=>k316 hu p2 a2 a3
   let p5:=nn (fun hu=>k48 p3 p4 hu)
   let p6:=fun hu=>k283 hu p5
   let p7:=fun hu=>k80 hu p5
   let p8:=nn (fun hu=>k318 hu p6 p7 p2 a3)
   let p9:=fun hu=>k66 p8 hu
   let p10:=nn (fun hu=>k37 hu p0 p9)
   let p11:=fun hu=>k224 hu p10
   let p12:=nn (fun hu=>k27 p11 hu a1)
   let p13:=fun hu=>k121 a0 hu
   let p14:=fun hu=>k72 p8 hu
   let p15:=nn (fun hu=>k49 hu p13 p14)
   let p16:=fun hu=>k233 hu p15
   let p17:=nn (fun hu=>k28 p16 hu a3)
   k222 p12 p17
  have k320:c 0 = 2 → c 44 ≠ 0 → c 34 ≠ 0 → c 25 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k66 a0 hu
   let p1:=nn (fun hu=>k37 a2 hu p0)
   let p2:=fun hu=>k225 hu p1
   let p3:=nn (fun hu=>k27 hu p2 a3)
   let p4:=fun hu=>k72 a0 hu
   let p5:=nn (fun hu=>k49 a1 hu p4)
   let p6:=fun hu=>k234 hu p5
   let p7:=nn (fun hu=>k28 hu p6 a4)
   k221 p3 p7
  have k321:c 45 ≠ 2 → c 0 ≠ 2 → c 49 = 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k315 hu a0 a2 a3
   let p1:=fun hu=>k316 hu a0 a2 a3
   let p2:=nn (fun hu=>k48 p0 p1 hu)
   let p3:=fun hu=>k283 hu p2
   let p4:=fun hu=>k80 hu p2
   k318 a1 p3 p4 a0 a3
  have k322:c 48 = 2 → c 49 = 2 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k229 hu a0
   let p1:=fun hu=>k319 hu p0 a1 a2
   let p2:=fun hu=>k125 hu a0
   let p3:=nn (fun hu=>k9 hu p1 p2)
   let p4:=fun hu=>k114 p3 hu
   let p5:=fun hu=>k120 p3 hu
   let p6:=fun hu=>k320 hu p5 p4 p0 a2
   let p7:=nn (fun hu=>k321 hu p6 a1 a2)
   let p8:=fun hu=>k264 hu p7
   let p9:=nn (fun hu=>k37 p4 hu p8)
   let p10:=fun hu=>k225 hu p9
   let p11:=nn (fun hu=>k27 hu p10 p0)
   let p12:=fun hu=>k221 p11 hu
   let p13:=nn (fun hu=>k28 p12 hu a2)
   let p14:=fun hu=>k148 hu p13
   let p15:=fun hu=>k155 hu a1
   let p16:=nn (fun hu=>k16 hu p14 p15)
   let p17:=fun hu=>k150 p16 hu
   let p18:=fun hu=>k65 hu p9
   let p19:=nn (fun hu=>k2 hu p18 p6)
   let p20:=fun hu=>k67 p19 hu
   let p21:=fun hu=>k286 hu p7
   let p22:=nn (fun hu=>k45 p20 hu p21)
   let p23:=fun hu=>k282 p22 hu
   let p24:=fun hu=>k61 p19 hu
   let p25:=fun hu=>k76 hu p13
   let p26:=nn (fun hu=>k3 p24 p25 hu)
   let p27:=fun hu=>k80 p26 hu
   k48 p17 p23 p27
  have k323:c 34 = 0 → c 0 ≠ 2 → c 2 ≠ 2 → c 25 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k64 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a1)
   let p2:=fun hu=>k62 p1 hu
   let p3:=nn (fun hu=>k3 hu p2 a2)
   let p4:=fun hu=>k224 hu a0
   let p5:=nn (fun hu=>k27 p4 hu a3)
   let p6:=fun hu=>k222 p5 hu
   let p7:=nn (fun hu=>k28 hu p6 a4)
   k75 p3 p7
  have k324:c 0 ≠ 2 → c 2 ≠ 2 → c 25 ≠ 2 → c 34 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k323 hu a0 a1 a2 a4
   let p1:=nn (fun hu=>k37 p0 hu a3)
   let p2:=fun hu=>k65 hu p1
   let p3:=nn (fun hu=>k2 hu p2 a0)
   let p4:=fun hu=>k61 p3 hu
   let p5:=nn (fun hu=>k3 p4 hu a1)
   let p6:=fun hu=>k225 hu p1
   let p7:=nn (fun hu=>k27 hu p6 a2)
   let p8:=fun hu=>k221 p7 hu
   let p9:=nn (fun hu=>k28 p8 hu a4)
   k76 p5 p9
  have k325:c 36 = 0 → c 27 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k248 a1 hu
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k86 hu p2
   let p4:=fun hu=>k137 hu a0
   let p5:=fun hu=>k303 hu
   let p6:=nn (fun hu=>k13 p4 p5 hu)
   let p7:=fun hu=>k82 hu p6
   let p8:=nn (fun hu=>k4 p3 hu p7)
   let p9:=fun hu=>k84 p8 hu
   let p10:=fun hu=>k246 a1 hu
   let p11:=nn (fun hu=>k32 hu p9 p10)
   let p12:=fun hu=>k205 hu p11
   let p13:=fun hu=>k305 hu
   let p14:=fun hu=>k259 hu a0
   let p15:=fun hu=>k88 p8 hu
   let p16:=nn (fun hu=>k36 p14 p15 hu)
   let p17:=fun hu=>k208 hu p16
   k22 p12 p13 p17
  have k326:c 33 = 2 → c 27 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k248 a1 hu
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k86 hu p2
   let p4:=fun hu=>k89 hu a0
   let p5:=nn (fun hu=>k4 p3 hu p4)
   let p6:=fun hu=>k305 hu
   let p7:=fun hu=>k208 hu a0
   let p8:=nn (fun hu=>k22 hu p6 p7)
   let p9:=fun hu=>k205 p8 hu
   let p10:=fun hu=>k246 a1 hu
   let p11:=nn (fun hu=>k32 p9 hu p10)
   k84 p5 p11
  have k327:c 38 = 1 → c 37 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k272 hu a0
   let p1:=nn (fun hu=>k41 hu p0 a1)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k301 hu
   let p4:=fun hu=>k270 hu a0
   let p5:=nn (fun hu=>k40 a2 p4 hu)
   let p6:=fun hu=>k128 hu p5
   k11 p2 p3 p6
  have k328:c 38 = 2 → c 27 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k307 hu
   let p1:=fun hu=>k220 hu a0
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k219 p2 hu
   let p4:=fun hu=>k325 hu a1
   let p5:=fun hu=>k271 hu a0
   let p6:=nn (fun hu=>k40 p4 hu p5)
   let p7:=fun hu=>k260 hu p6
   let p8:=fun hu=>k326 hu a1
   k36 p3 p7 p8
  have k329:c 5 = 2 → c 15 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k311 hu
   let p1:=fun hu=>k108 a0 hu
   let p2:=nn (fun hu=>k43 hu p0 p1)
   let p3:=fun hu=>k274 p2 hu
   let p4:=fun hu=>k103 a0 hu
   let p5:=nn (fun hu=>k17 a1 hu p4)
   let p6:=fun hu=>k168 p5 hu
   k44 p3 p6 a2
  have k330:c 27 = 2 → c 37 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k299 hu
   let p1:=fun hu=>k325 hu a0
   let p2:=fun hu=>k327 hu a1 p1
   let p3:=fun hu=>k328 hu a0
   k42 p0 p2 p3
  have k331:c 15 ≠ 0 → c 5 ≠ 1 → c 11 ≠ 1 → c 50 = 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k288 hu a3
   let p1:=fun hu=>k250 hu a3
   let p2:=fun hu=>k329 hu a0 a4
   let p3:=nn (fun hu=>k6 hu a1 p2)
   let p4:=fun hu=>k99 p3 hu
   let p5:=fun hu=>k304 hu
   let p6:=nn (fun hu=>k15 p4 p5 hu)
   let p7:=fun hu=>k140 hu p6
   let p8:=nn (fun hu=>k14 hu a2 p7)
   let p9:=fun hu=>k131 hu p8
   let p10:=fun hu=>k302 hu
   let p11:=nn (fun hu=>k12 p9 p10 hu)
   let p12:=fun hu=>k135 p11 hu
   let p13:=fun hu=>k330 hu p12
   let p14:=nn (fun hu=>k30 hu p1 p13)
   let p15:=fun hu=>k242 p14 hu
   let p16:=fun hu=>k308 hu
   let p17:=nn (fun hu=>k31 p15 p16 hu)
   let p18:=fun hu=>k253 p17 hu
   let p19:=nn (fun hu=>k47 hu p0 p18)
   let p20:=fun hu=>k276 hu p19
   let p21:=nn (fun hu=>k44 p20 hu a4)
   let p22:=fun hu=>k168 hu p21
   let p23:=fun hu=>k257 hu p19
   let p24:=fun hu=>k310 hu
   let p25:=nn (fun hu=>k35 p23 p24 hu)
   let p26:=fun hu=>k166 hu p25
   k17 a0 p22 p26
  have k332:c 27 = 0 → c 36 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k303 hu
   let p1:=fun hu=>k138 hu a1
   let p2:=nn (fun hu=>k13 hu p0 p1)
   let p3:=fun hu=>k81 hu p2
   let p4:=fun hu=>k247 a0 hu
   let p5:=fun hu=>k309 hu
   let p6:=nn (fun hu=>k34 p4 p5 hu)
   let p7:=fun hu=>k87 hu p6
   let p8:=nn (fun hu=>k4 p3 hu p7)
   let p9:=fun hu=>k88 p8 hu
   let p10:=fun hu=>k261 hu a1
   let p11:=nn (fun hu=>k36 hu p9 p10)
   let p12:=fun hu=>k207 hu p11
   let p13:=fun hu=>k305 hu
   let p14:=fun hu=>k244 a0 hu
   let p15:=fun hu=>k84 p8 hu
   let p16:=nn (fun hu=>k32 p14 p15 hu)
   let p17:=fun hu=>k206 hu p16
   k22 p12 p13 p17
  have k333:c 48 = 1 → c 16 ≠ 1 → c 18 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu a0
   let p1:=nn (fun hu=>k52 hu p0 a3)
   let p2:=fun hu=>k181 hu p1
   let p3:=fun hu=>k197 hu a0
   let p4:=nn (fun hu=>k20 a2 p3 hu)
   let p5:=fun hu=>k174 hu p4
   k18 p2 a1 p5
  have k334:c 26 = 0 → c 7 ≠ 2 → c 45 = 2 → c 48 ≠ 2 → c 30 ≠ 2 → c 13 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k230 a0 hu
   let p1:=nn (fun hu=>k33 p0 hu a4)
   let p2:=fun hu=>k179 hu p1
   let p3:=fun hu=>k193 hu a0
   let p4:=fun hu=>k333 hu p2 p3 a6
   let p5:=nn (fun hu=>k54 hu p4 a3)
   let p6:=fun hu=>k123 hu p5
   let p7:=nn (fun hu=>k9 p6 hu a1)
   let p8:=fun hu=>k115 p7 hu
   let p9:=fun hu=>k264 hu a2
   let p10:=nn (fun hu=>k37 hu p8 p9)
   let p11:=fun hu=>k64 hu p10
   let p12:=fun hu=>k233 a0 hu
   let p13:=fun hu=>k121 p7 hu
   let p14:=nn (fun hu=>k49 p12 p13 hu)
   let p15:=fun hu=>k72 hu p14
   let p16:=nn (fun hu=>k2 p11 hu p15)
   let p17:=fun hu=>k68 p16 hu
   let p18:=fun hu=>k286 hu a2
   let p19:=nn (fun hu=>k45 hu p17 p18)
   let p20:=fun hu=>k281 p19 hu
   let p21:=fun hu=>k147 hu a0
   let p22:=nn (fun hu=>k16 p21 hu a5)
   let p23:=fun hu=>k151 p22 hu
   let p24:=fun hu=>k75 hu a0
   let p25:=fun hu=>k62 p16 hu
   let p26:=nn (fun hu=>k3 p24 p25 hu)
   let p27:=fun hu=>k80 p26 hu
   k48 p20 p23 p27
  have k335:c 48 = 0 → c 16 ≠ 0 → c 18 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k290 hu a0
   let p1:=nn (fun hu=>k52 p0 hu a3)
   let p2:=fun hu=>k182 hu p1
   let p3:=fun hu=>k196 hu a0
   let p4:=nn (fun hu=>k20 p3 a2 hu)
   let p5:=fun hu=>k174 hu p4
   k18 a1 p2 p5
  have k336:c 7 ≠ 2 → c 45 = 2 → c 49 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 hu a1
   let p1:=fun hu=>k322 hu a2 p0
   let p2:=fun hu=>k256 hu a2
   let p3:=fun hu=>k155 hu a2
   let p4:=fun hu=>k295 hu a3
   let p5:=fun hu=>k334 hu a0 a1 p1 p2 p3 p4
   let p6:=nn (fun hu=>k28 p5 hu p0)
   let p7:=fun hu=>k148 hu p6
   let p8:=nn (fun hu=>k16 hu p7 p3)
   let p9:=fun hu=>k150 p8 hu
   let p10:=fun hu=>k231 p6 hu
   let p11:=nn (fun hu=>k33 hu p10 p2)
   let p12:=fun hu=>k178 hu p11
   let p13:=fun hu=>k194 hu p6
   let p14:=fun hu=>k335 hu p12 p13 p4
   let p15:=nn (fun hu=>k54 p14 hu p1)
   let p16:=fun hu=>k124 hu p15
   let p17:=nn (fun hu=>k9 hu p16 a0)
   let p18:=fun hu=>k114 p17 hu
   let p19:=fun hu=>k264 hu a1
   let p20:=nn (fun hu=>k37 p18 hu p19)
   let p21:=fun hu=>k65 hu p20
   let p22:=fun hu=>k120 p17 hu
   let p23:=fun hu=>k234 p6 hu
   let p24:=nn (fun hu=>k49 p22 p23 hu)
   let p25:=fun hu=>k72 hu p24
   let p26:=nn (fun hu=>k2 hu p21 p25)
   let p27:=fun hu=>k67 p26 hu
   let p28:=fun hu=>k286 hu a1
   let p29:=nn (fun hu=>k45 p27 hu p28)
   let p30:=fun hu=>k282 p29 hu
   let p31:=fun hu=>k61 p26 hu
   let p32:=fun hu=>k76 hu p6
   let p33:=nn (fun hu=>k3 p31 p32 hu)
   let p34:=fun hu=>k80 p33 hu
   k48 p9 p30 p34
  have k337:c 11 ≠ 1 → c 5 ≠ 1 → c 50 = 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k301 hu
   let p1:=fun hu=>k302 hu
   let p2:=fun hu=>k304 hu
   let p3:=nn (fun hu=>k331 hu a1 a0 a2 a3)
   let p4:=fun hu=>k101 hu p3
   let p5:=nn (fun hu=>k6 p4 a1 hu)
   let p6:=fun hu=>k100 p5 hu
   let p7:=nn (fun hu=>k15 hu p2 p6)
   let p8:=fun hu=>k139 hu p7
   let p9:=nn (fun hu=>k14 p8 a0 hu)
   let p10:=fun hu=>k132 hu p9
   let p11:=nn (fun hu=>k12 hu p1 p10)
   let p12:=fun hu=>k134 p11 hu
   let p13:=fun hu=>k298 hu
   let p14:=fun hu=>k142 p9 hu
   let p15:=nn (fun hu=>k23 p13 hu p14)
   let p16:=fun hu=>k210 p15 hu
   let p17:=nn (fun hu=>k41 p12 p16 hu)
   let p18:=fun hu=>k130 hu p17
   let p19:=nn (fun hu=>k11 hu p0 p18)
   let p20:=fun hu=>k127 p19 hu
   let p21:=fun hu=>k299 hu
   let p22:=fun hu=>k273 p17 hu
   let p23:=nn (fun hu=>k42 p21 hu p22)
   let p24:=fun hu=>k270 hu p23
   let p25:=fun hu=>k250 hu a2
   let p26:=fun hu=>k288 hu a2
   let p27:=fun hu=>k165 p3 hu
   let p28:=fun hu=>k310 hu
   let p29:=nn (fun hu=>k35 p27 p28 hu)
   let p30:=fun hu=>k258 p29 hu
   let p31:=nn (fun hu=>k47 hu p26 p30)
   let p32:=fun hu=>k252 hu p31
   let p33:=fun hu=>k308 hu
   let p34:=nn (fun hu=>k31 p32 p33 hu)
   let p35:=fun hu=>k243 hu p34
   let p36:=nn (fun hu=>k30 hu p25 p35)
   let p37:=fun hu=>k332 p36 hu
   k40 p20 p24 p37
  have k338:c 48 = 1 → c 35 ≠ 2 → c 30 ≠ 2 → c 50 = 1 → c 40 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k291 hu a0
   let p1:=fun hu=>k295 hu a5
   let p2:=nn (fun hu=>k52 hu p0 p1)
   let p3:=fun hu=>k267 hu p2
   let p4:=nn (fun hu=>k39 p3 hu a1)
   let p5:=fun hu=>k105 hu p4
   let p6:=nn (fun hu=>k337 hu p5 a3 a4)
   let p7:=fun hu=>k144 p6 hu
   let p8:=fun hu=>k241 hu a5
   let p9:=nn (fun hu=>k28 hu p7 p8)
   let p10:=fun hu=>k193 hu p9
   let p11:=nn (fun hu=>k333 a0 hu p10 p1)
   let p12:=fun hu=>k230 p9 hu
   let p13:=nn (fun hu=>k33 p12 hu a2)
   k179 p11 p13
  have k339:c 37 = 2 → c 36 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k301 hu
   let p1:=fun hu=>k130 hu a0
   let p2:=nn (fun hu=>k11 hu p0 p1)
   let p3:=fun hu=>k127 p2 hu
   let p4:=fun hu=>k299 hu
   let p5:=fun hu=>k273 a0 hu
   let p6:=nn (fun hu=>k42 p4 hu p5)
   let p7:=fun hu=>k270 hu p6
   k40 p3 p7 a1
  have k340:c 35 ≠ 2 → c 49 = 2 → c 50 = 1 → c 40 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k256 hu a1
   let p1:=fun hu=>k338 hu a0 p0 a2 a3 a4
   let p2:=fun hu=>k241 hu a4
   let p3:=fun hu=>k322 hu a1 p2
   let p4:=nn (fun hu=>k54 hu p1 p3)
   let p5:=fun hu=>k298 hu
   let p6:=fun hu=>k290 hu p4
   let p7:=fun hu=>k295 hu a4
   let p8:=nn (fun hu=>k52 p6 hu p7)
   let p9:=fun hu=>k268 hu p8
   let p10:=nn (fun hu=>k39 hu p9 a0)
   let p11:=fun hu=>k212 hu p10
   let p12:=fun hu=>k306 hu
   let p13:=nn (fun hu=>k24 p11 p12 hu)
   let p14:=fun hu=>k209 hu p13
   let p15:=nn (fun hu=>k23 p5 hu p14)
   let p16:=fun hu=>k141 hu p15
   let p17:=fun hu=>k210 p15 hu
   let p18:=fun hu=>k250 hu a2
   let p19:=fun hu=>k288 hu a2
   let p20:=nn (fun hu=>k337 p16 hu a2 a3)
   let p21:=fun hu=>k102 p20 hu
   let p22:=fun hu=>k265 p10 hu
   let p23:=fun hu=>k312 hu
   let p24:=nn (fun hu=>k51 p22 p23 hu)
   let p25:=fun hu=>k171 hu p24
   let p26:=nn (fun hu=>k17 hu p21 p25)
   let p27:=fun hu=>k165 p26 hu
   let p28:=fun hu=>k310 hu
   let p29:=nn (fun hu=>k35 p27 p28 hu)
   let p30:=fun hu=>k258 p29 hu
   let p31:=nn (fun hu=>k47 hu p19 p30)
   let p32:=fun hu=>k252 hu p31
   let p33:=fun hu=>k308 hu
   let p34:=nn (fun hu=>k31 p32 p33 hu)
   let p35:=fun hu=>k243 hu p34
   let p36:=nn (fun hu=>k30 hu p18 p35)
   let p37:=fun hu=>k332 p36 hu
   let p38:=fun hu=>k339 hu p37
   let p39:=nn (fun hu=>k41 hu p17 p38)
   let p40:=fun hu=>k134 hu p39
   let p41:=fun hu=>k302 hu
   let p42:=nn (fun hu=>k12 p40 p41 hu)
   let p43:=fun hu=>k132 p42 hu
   let p44:=nn (fun hu=>k14 hu p16 p43)
   let p45:=fun hu=>k143 p44 hu
   let p46:=nn (fun hu=>k28 p45 hu p2)
   let p47:=fun hu=>k194 hu p46
   let p48:=nn (fun hu=>k335 p4 hu p47 p7)
   let p49:=fun hu=>k231 p46 hu
   let p50:=nn (fun hu=>k33 hu p49 p0)
   k178 p48 p50
  have k341:c 42 = 0 → c 15 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k276 hu a0
   let p1:=nn (fun hu=>k44 p0 hu a2)
   let p2:=fun hu=>k168 hu p1
   let p3:=fun hu=>k257 hu a0
   let p4:=fun hu=>k310 hu
   let p5:=nn (fun hu=>k35 p3 p4 hu)
   let p6:=fun hu=>k166 hu p5
   k17 a1 p2 p6
  have k342:c 26 = 1 → c 44 ≠ 2 → c 7 ≠ 2 → c 48 ≠ 2 → c 30 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k234 a0 hu
   let p1:=nn (fun hu=>k49 hu p0 a1)
   let p2:=fun hu=>k120 hu p1
   let p3:=nn (fun hu=>k9 p2 hu a2)
   let p4:=fun hu=>k231 a0 hu
   let p5:=nn (fun hu=>k33 hu p4 a4)
   let p6:=fun hu=>k178 hu p5
   let p7:=fun hu=>k194 hu a0
   let p8:=fun hu=>k335 hu p6 p7 a5
   let p9:=nn (fun hu=>k54 p8 hu a3)
   k124 p3 p9
  have k343:c 49 = 2 → c 50 = 1 → c 40 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k340 hu a0 a1 a2 a3)
   let p1:=fun hu=>k119 hu p0
   let p2:=fun hu=>k336 p1 hu a0 a3
   let p3:=fun hu=>k241 hu a3
   let p4:=nn (fun hu=>k321 p2 hu a0 p3)
   let p5:=fun hu=>k72 p4 hu
   let p6:=fun hu=>k322 hu a0 p3
   let p7:=fun hu=>k256 hu a0
   let p8:=fun hu=>k295 hu a3
   let p9:=fun hu=>k342 hu p5 p1 p6 p7 p8
   let p10:=nn (fun hu=>k28 hu p9 p3)
   let p11:=fun hu=>k233 p10 hu
   let p12:=nn (fun hu=>k49 p11 hu p5)
   let p13:=fun hu=>k121 hu p12
   let p14:=nn (fun hu=>k9 hu p13 p1)
   let p15:=fun hu=>k236 p10 hu
   let p16:=nn (fun hu=>k50 p15 hu p2)
   let p17:=fun hu=>k263 hu p16
   let p18:=fun hu=>k66 p4 hu
   let p19:=nn (fun hu=>k37 hu p17 p18)
   k114 p14 p19
  have k344:c 45 ≠ 2 → c 0 ≠ 2 → c 41 ≠ 2 → c 43 ≠ 1 → c 45 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k50 a4 hu a0)
   let p1:=fun hu=>k285 hu p0
   let p2:=nn (fun hu=>k45 hu p1 a2)
   let p3:=fun hu=>k281 p2 hu
   let p4:=nn (fun hu=>k318 a1 a2 hu a0 a5)
   let p5:=fun hu=>k80 p4 hu
   k48 p3 a3 p5
  have k345:c 48 ≠ 2 → c 7 ≠ 2 → c 41 ≠ 2 → c 43 ≠ 1 → c 30 ≠ 2 → c 48 ≠ 1 → c 26 = 0 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k233 a6 hu
   let p1:=nn (fun hu=>k54 hu a5 a0)
   let p2:=fun hu=>k123 hu p1
   let p3:=nn (fun hu=>k9 p2 hu a1)
   let p4:=fun hu=>k121 p3 hu
   let p5:=nn (fun hu=>k49 p0 p4 hu)
   let p6:=fun hu=>k72 hu p5
   let p7:=fun hu=>k236 a6 hu
   let p8:=fun hu=>k29 a6 hu
   let p9:=nn (fun hu=>k344 hu p6 a2 a3 p7 p8)
   let p10:=fun hu=>k295 hu a7
   let p11:=nn (fun hu=>k334 a6 a1 p9 a0 a4 hu p10)
   let p12:=fun hu=>k152 p11 hu
   let p13:=nn (fun hu=>k48 hu a3 p12)
   let p14:=fun hu=>k281 hu p13
   let p15:=fun hu=>k115 p3 hu
   let p16:=fun hu=>k264 hu p9
   let p17:=nn (fun hu=>k37 hu p15 p16)
   let p18:=fun hu=>k64 hu p17
   let p19:=nn (fun hu=>k2 p18 hu p6)
   let p20:=fun hu=>k68 p19 hu
   k45 p14 p20 a2
  have k346:c 0 ≠ 2 → c 34 ≠ 1 → c 25 ≠ 2 → c 41 ≠ 2 → c 43 ≠ 1 → c 45 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k344 hu a0 a3 a4 a5 a6)
   let p1:=fun hu=>k264 hu p0
   let p2:=nn (fun hu=>k324 a0 hu a2 p1 a6)
   let p3:=fun hu=>k80 p2 hu
   let p4:=nn (fun hu=>k48 hu a4 p3)
   let p5:=fun hu=>k281 hu p4
   let p6:=nn (fun hu=>k37 hu a1 p1)
   let p7:=fun hu=>k64 hu p6
   let p8:=nn (fun hu=>k2 p7 hu a0)
   let p9:=fun hu=>k68 p8 hu
   k45 p5 p9 a3
  have k347:c 7 ≠ 2 → c 41 ≠ 2 → c 43 ≠ 1 → c 30 ≠ 2 → c 48 ≠ 1 → c 26 = 0 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k221 hu a5
   let p1:=nn (fun hu=>k345 hu a0 a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k229 hu p1
   let p3:=nn (fun hu=>k27 p0 hu p2)
   let p4:=fun hu=>k225 p3 hu
   let p5:=fun hu=>k236 a5 hu
   let p6:=fun hu=>k29 a5 hu
   let p7:=nn (fun hu=>k346 hu p4 p2 a1 a2 p5 p6)
   let p8:=fun hu=>k233 a5 hu
   let p9:=nn (fun hu=>k320 p7 p8 hu p2 p6)
   let p10:=fun hu=>k114 hu p9
   let p11:=fun hu=>k72 p7 hu
   let p12:=nn (fun hu=>k49 p8 hu p11)
   let p13:=fun hu=>k121 hu p12
   k9 p10 p13 a0
  have k348:c 35 = 0 → c 11 ≠ 0 → c 50 = 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k302 hu
   let p1:=fun hu=>k298 hu
   let p2:=fun hu=>k212 hu a0
   let p3:=fun hu=>k306 hu
   let p4:=nn (fun hu=>k24 p2 p3 hu)
   let p5:=fun hu=>k209 hu p4
   let p6:=nn (fun hu=>k23 p1 hu p5)
   let p7:=fun hu=>k141 hu p6
   let p8:=nn (fun hu=>k14 a1 p7 hu)
   let p9:=fun hu=>k132 hu p8
   let p10:=nn (fun hu=>k12 hu p0 p9)
   let p11:=fun hu=>k134 p10 hu
   let p12:=fun hu=>k210 p6 hu
   let p13:=nn (fun hu=>k41 p11 p12 hu)
   let p14:=nn (fun hu=>k339 p13 hu)
   let p15:=fun hu=>k332 hu p14
   let p16:=fun hu=>k250 hu a2
   let p17:=nn (fun hu=>k30 p15 p16 hu)
   let p18:=fun hu=>k288 hu a2
   let p19:=nn (fun hu=>k337 p7 hu a2 a3)
   let p20:=fun hu=>k102 p19 hu
   let p21:=fun hu=>k265 a0 hu
   let p22:=fun hu=>k312 hu
   let p23:=nn (fun hu=>k51 p21 p22 hu)
   let p24:=fun hu=>k171 hu p23
   let p25:=nn (fun hu=>k17 hu p20 p24)
   let p26:=fun hu=>k165 p25 hu
   let p27:=fun hu=>k310 hu
   let p28:=nn (fun hu=>k35 p26 p27 hu)
   let p29:=fun hu=>k258 p28 hu
   let p30:=nn (fun hu=>k47 hu p18 p29)
   let p31:=fun hu=>k252 hu p30
   let p32:=fun hu=>k308 hu
   let p33:=nn (fun hu=>k31 p31 p32 hu)
   k243 p17 p33
  have k349:c 47 = 0 → c 48 ≠ 1 → c 26 = 0 → c 49 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k93 hu a2
   let p1:=fun hu=>k230 a2 hu
   let p2:=fun hu=>k181 hu a0
   let p3:=fun hu=>k193 hu a2
   let p4:=fun hu=>k290 a0 hu
   let p5:=nn (fun hu=>k54 p4 a1 hu)
   let p6:=fun hu=>k198 hu p5
   let p7:=nn (fun hu=>k20 p3 hu p6)
   let p8:=fun hu=>k173 hu p7
   let p9:=nn (fun hu=>k18 p2 p8 hu)
   let p10:=fun hu=>k180 p9 hu
   let p11:=nn (fun hu=>k33 p1 hu p10)
   let p12:=fun hu=>k255 p11 hu
   let p13:=nn (fun hu=>k56 hu p12 a3)
   let p14:=fun hu=>k216 hu p13
   let p15:=fun hu=>k190 hu a2
   let p16:=fun hu=>k199 hu p13
   let p17:=fun hu=>k204 hu a4
   let p18:=nn (fun hu=>k21 p16 hu p17)
   let p19:=fun hu=>k185 hu p18
   let p20:=nn (fun hu=>k19 p15 p19 hu)
   let p21:=fun hu=>k189 p20 hu
   let p22:=nn (fun hu=>k25 p14 hu p21)
   let p23:=fun hu=>k91 hu p22
   let p24:=nn (fun hu=>k5 p0 p23 hu)
   let p25:=fun hu=>k125 hu p5
   let p26:=fun hu=>k214 p22 hu
   let p27:=nn (fun hu=>k347 p25 hu p26 p10 a1 a2 a4)
   k98 p24 p27
  have k350:c 19 = 0 → c 16 ≠ 1 → c 30 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=nn (fun hu=>k56 p0 hu a3)
   let p2:=fun hu=>k255 hu p1
   let p3:=fun hu=>k175 hu a0
   let p4:=nn (fun hu=>k18 p3 a1 hu)
   let p5:=fun hu=>k180 p4 hu
   k33 a2 p2 p5
  have k351:c 25 ≠ 2 → c 41 ≠ 2 → c 43 ≠ 1 → c 7 ≠ 2 → c 26 = 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k221 hu a4
   let p1:=nn (fun hu=>k27 p0 hu a0)
   let p2:=fun hu=>k225 p1 hu
   let p3:=fun hu=>k236 a4 hu
   let p4:=nn (fun hu=>k346 hu p2 a0 a1 a2 p3 a5)
   let p5:=fun hu=>k233 a4 hu
   let p6:=nn (fun hu=>k320 p4 p5 hu a0 a5)
   let p7:=fun hu=>k114 hu p6
   let p8:=fun hu=>k72 p4 hu
   let p9:=nn (fun hu=>k49 p5 hu p8)
   let p10:=fun hu=>k121 hu p9
   k9 p7 p10 a3
  have k352:c 48 ≠ 1 → c 35 ≠ 0 → c 26 = 0 → c 49 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k93 hu a2
   let p1:=fun hu=>k349 hu a0 a2 a3 a4
   let p2:=fun hu=>k295 hu a4
   let p3:=nn (fun hu=>k52 p1 hu p2)
   let p4:=fun hu=>k182 hu p3
   let p5:=fun hu=>k230 a2 hu
   let p6:=fun hu=>k350 hu p4 p5 a3
   let p7:=fun hu=>k204 hu a4
   let p8:=nn (fun hu=>k21 p6 hu p7)
   let p9:=fun hu=>k200 p8 hu
   let p10:=nn (fun hu=>k56 hu p9 a3)
   let p11:=fun hu=>k216 hu p10
   let p12:=fun hu=>k190 hu a2
   let p13:=fun hu=>k185 hu p8
   let p14:=nn (fun hu=>k19 p12 p13 hu)
   let p15:=fun hu=>k189 p14 hu
   let p16:=nn (fun hu=>k25 p11 hu p15)
   let p17:=fun hu=>k91 hu p16
   let p18:=nn (fun hu=>k5 p0 p17 hu)
   let p19:=fun hu=>k98 p18 hu
   let p20:=fun hu=>k214 p16 hu
   let p21:=fun hu=>k268 hu p3
   let p22:=nn (fun hu=>k39 a1 p21 hu)
   let p23:=fun hu=>k119 hu p22
   let p24:=fun hu=>k29 a2 hu
   let p25:=nn (fun hu=>k351 hu p19 p20 p23 a2 p24)
   let p26:=fun hu=>k229 p25 hu
   let p27:=nn (fun hu=>k54 hu a0 p26)
   let p28:=fun hu=>k123 hu p27
   let p29:=nn (fun hu=>k9 p28 hu p23)
   let p30:=fun hu=>k115 p29 hu
   let p31:=fun hu=>k226 p25 hu
   let p32:=nn (fun hu=>k37 hu p30 p31)
   let p33:=fun hu=>k64 hu p32
   let p34:=fun hu=>k233 a2 hu
   let p35:=fun hu=>k121 p29 hu
   let p36:=nn (fun hu=>k49 p34 p35 hu)
   let p37:=fun hu=>k72 hu p36
   let p38:=nn (fun hu=>k2 p33 hu p37)
   let p39:=fun hu=>k68 p38 hu
   let p40:=nn (fun hu=>k45 hu p39 p19)
   let p41:=fun hu=>k281 p40 hu
   let p42:=fun hu=>k75 hu a2
   let p43:=fun hu=>k62 p38 hu
   let p44:=nn (fun hu=>k3 p42 p43 hu)
   let p45:=fun hu=>k80 p44 hu
   k48 p41 p20 p45
  have k353:c 43 = 0 → c 41 ≠ 2 → c 23 ≠ 1 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 hu a0
   let p1:=nn (fun hu=>k45 p0 hu a1)
   let p2:=fun hu=>k97 hu p1
   let p3:=fun hu=>k213 hu a0
   let p4:=nn (fun hu=>k25 p3 a2 hu)
   let p5:=fun hu=>k92 hu p4
   k5 a3 p2 p5
  have k354:c 0 = 1 → c 34 ≠ 2 → c 7 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k65 a0 hu
   let p1:=nn (fun hu=>k37 hu p0 a1)
   let p2:=fun hu=>k114 hu p1
   let p3:=fun hu=>k71 a0 hu
   let p4:=nn (fun hu=>k49 a3 p3 hu)
   let p5:=fun hu=>k122 hu p4
   k9 p2 a2 p5
  have k355:c 41 ≠ 2 → c 0 ≠ 1 → c 43 ≠ 2 → c 23 ≠ 1 → c 4 ≠ 0 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k353 hu a0 a3 a4
   let p1:=nn (fun hu=>k48 p0 hu a2)
   let p2:=fun hu=>k282 hu p1
   let p3:=nn (fun hu=>k45 hu p2 a0)
   let p4:=fun hu=>k67 hu p3
   let p5:=fun hu=>k79 hu p1
   let p6:=nn (fun hu=>k3 a5 p5 hu)
   let p7:=fun hu=>k63 hu p6
   k2 p4 a1 p7
  have k356:c 26 = 0 → c 50 = 1 → c 40 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k221 hu a0
   let p1:=fun hu=>k143 hu a0
   let p2:=fun hu=>k348 hu p1 a1 a2
   let p3:=fun hu=>k343 hu a1 a2 a3
   let p4:=nn (fun hu=>k352 hu p2 a0 p3 a3)
   let p5:=fun hu=>k228 hu p4
   let p6:=nn (fun hu=>k27 p0 p5 hu)
   let p7:=fun hu=>k226 p6 hu
   let p8:=fun hu=>k124 hu p4
   let p9:=fun hu=>k233 a0 hu
   let p10:=fun hu=>k354 hu p7 p8 p9
   let p11:=fun hu=>k147 hu a0
   let p12:=fun hu=>k193 hu a0
   let p13:=fun hu=>k295 hu a3
   let p14:=nn (fun hu=>k333 p4 hu p12 p13)
   let p15:=fun hu=>k176 p14 hu
   let p16:=fun hu=>k204 hu a3
   let p17:=nn (fun hu=>k21 hu p15 p16)
   let p18:=fun hu=>k199 p17 hu
   let p19:=nn (fun hu=>k56 p18 hu p3)
   let p20:=fun hu=>k154 hu p19
   let p21:=nn (fun hu=>k16 p11 p20 hu)
   let p22:=fun hu=>k152 p21 hu
   let p23:=fun hu=>k217 hu p19
   let p24:=fun hu=>k93 hu a0
   let p25:=fun hu=>k75 hu a0
   let p26:=nn (fun hu=>k355 hu p10 p22 p23 p24 p25)
   let p27:=fun hu=>k69 hu p26
   let p28:=nn (fun hu=>k2 hu p10 p27)
   let p29:=fun hu=>k64 p28 hu
   let p30:=fun hu=>k236 a0 hu
   let p31:=fun hu=>k286 p26 hu
   let p32:=nn (fun hu=>k50 p30 hu p31)
   let p33:=fun hu=>k263 hu p32
   k37 p29 p33 p7
  have k357:c 19 = 1 → c 48 ≠ 0 → c 30 ≠ 1 → c 18 ≠ 1 → c 49 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k176 hu a0
   let p1:=fun hu=>k200 a0 hu
   let p2:=nn (fun hu=>k56 hu p1 a4)
   let p3:=fun hu=>k254 hu p2
   let p4:=nn (fun hu=>k33 p3 a2 hu)
   let p5:=fun hu=>k180 hu p4
   let p6:=nn (fun hu=>k18 hu p0 p5)
   let p7:=fun hu=>k172 p6 hu
   let p8:=nn (fun hu=>k20 p7 a3 hu)
   let p9:=fun hu=>k333 hu p0 p7 a5
   let p10:=nn (fun hu=>k54 a1 p9 hu)
   k198 p8 p10
  have k358:c 45 ≠ 2 → c 41 ≠ 2 → c 43 ≠ 0 → c 0 ≠ 2 → c 45 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k50 hu a4 a0)
   let p1:=fun hu=>k284 hu p0
   let p2:=nn (fun hu=>k45 p1 hu a1)
   let p3:=fun hu=>k282 p2 hu
   let p4:=nn (fun hu=>k318 a3 a1 hu a0 a5)
   let p5:=fun hu=>k80 p4 hu
   k48 a2 p3 p5
  have k359:c 44 ≠ 0 → c 7 ≠ 1 → c 0 ≠ 2 → c 45 ≠ 1 → c 44 ≠ 1 → c 30 ≠ 1 → c 18 ≠ 1 → c 17 ≠ 1 → c 4 ≠ 1 → c 2 ≠ 1 → c 49 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k49 a0 a4 hu)
   let p1:=fun hu=>k122 hu p0
   let p2:=nn (fun hu=>k9 hu a1 p1)
   let p3:=fun hu=>k123 p2 hu
   let p4:=fun hu=>k295 hu a11
   let p5:=fun hu=>k357 hu p3 a5 a6 a10 p4
   let p6:=fun hu=>k204 hu a11
   let p7:=nn (fun hu=>k21 hu p5 p6)
   let p8:=fun hu=>k199 p7 hu
   let p9:=nn (fun hu=>k56 p8 hu a10)
   let p10:=fun hu=>k217 hu p9
   let p11:=fun hu=>k184 hu p7
   let p12:=nn (fun hu=>k19 p11 a7 hu)
   let p13:=fun hu=>k189 p12 hu
   let p14:=nn (fun hu=>k25 hu p10 p13)
   let p15:=fun hu=>k90 hu p14
   let p16:=nn (fun hu=>k5 p15 a8 hu)
   let p17:=fun hu=>k98 p16 hu
   let p18:=fun hu=>k213 p14 hu
   let p19:=fun hu=>k235 hu p0
   let p20:=nn (fun hu=>k358 hu p17 p18 a2 a3 p19)
   let p21:=fun hu=>k264 hu p20
   let p22:=fun hu=>k354 hu p21 a1 a0
   let p23:=nn (fun hu=>k2 hu p22 a2)
   let p24:=fun hu=>k61 p23 hu
   let p25:=nn (fun hu=>k3 p24 a9 hu)
   let p26:=nn (fun hu=>k355 p17 p22 hu p10 p15 p24)
   k80 p25 p26
  have k360:c 7 ≠ 1 → c 0 ≠ 2 → c 35 ≠ 1 → c 45 ≠ 1 → c 44 ≠ 1 → c 30 ≠ 1 → c 18 ≠ 1 → c 17 ≠ 1 → c 13 ≠ 1 → c 4 ≠ 1 → c 2 ≠ 1 → c 49 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=nn (fun hu=>k359 hu a0 a1 a3 a4 a5 a6 a7 a9 a10 a11 a12)
   let p1:=fun hu=>k70 hu p0
   let p2:=nn (fun hu=>k2 p1 hu a1)
   let p3:=fun hu=>k68 p2 hu
   let p4:=fun hu=>k65 p2 hu
   let p5:=fun hu=>k120 hu p0
   let p6:=nn (fun hu=>k9 p5 a0 hu)
   let p7:=fun hu=>k116 p6 hu
   let p8:=nn (fun hu=>k37 hu p4 p7)
   let p9:=fun hu=>k262 p8 hu
   let p10:=nn (fun hu=>k50 p9 a3 hu)
   let p11:=fun hu=>k286 hu p10
   let p12:=nn (fun hu=>k45 hu p3 p11)
   let p13:=fun hu=>k281 p12 hu
   let p14:=fun hu=>k119 p6 hu
   let p15:=nn (fun hu=>k39 hu a2 p14)
   let p16:=fun hu=>k267 p15 hu
   let p17:=fun hu=>k295 hu a12
   let p18:=nn (fun hu=>k52 p16 hu p17)
   let p19:=fun hu=>k291 p18 hu
   let p20:=fun hu=>k125 p6 hu
   let p21:=nn (fun hu=>k54 hu p19 p20)
   let p22:=nn (fun hu=>k335 p21 hu a6 p17)
   let p23:=fun hu=>k175 p22 hu
   let p24:=fun hu=>k204 hu a12
   let p25:=nn (fun hu=>k21 p23 hu p24)
   let p26:=fun hu=>k200 p25 hu
   let p27:=nn (fun hu=>k56 hu p26 a11)
   let p28:=fun hu=>k216 hu p27
   let p29:=fun hu=>k96 hu p12
   let p30:=nn (fun hu=>k5 p29 a9 hu)
   let p31:=fun hu=>k92 p30 hu
   let p32:=nn (fun hu=>k25 p28 hu p31)
   let p33:=fun hu=>k214 p32 hu
   let p34:=fun hu=>k153 hu p27
   let p35:=nn (fun hu=>k16 p34 a8 hu)
   let p36:=fun hu=>k152 p35 hu
   k48 p13 p33 p36
  have k361:c 34 = 0 → c 48 ≠ 1 → c 0 ≠ 2 → c 45 ≠ 1 → c 25 ≠ 1 → c 18 ≠ 1 → c 13 ≠ 1 → c 4 ≠ 1 → c 49 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k64 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a2)
   let p2:=fun hu=>k68 p1 hu
   let p3:=fun hu=>k262 a0 hu
   let p4:=nn (fun hu=>k50 p3 a3 hu)
   let p5:=fun hu=>k286 hu p4
   let p6:=nn (fun hu=>k45 hu p2 p5)
   let p7:=fun hu=>k281 p6 hu
   let p8:=fun hu=>k224 hu a0
   let p9:=nn (fun hu=>k27 p8 a4 hu)
   let p10:=fun hu=>k229 p9 hu
   let p11:=nn (fun hu=>k54 hu a1 p10)
   let p12:=fun hu=>k295 hu a9
   let p13:=nn (fun hu=>k335 p11 hu a5 p12)
   let p14:=fun hu=>k175 p13 hu
   let p15:=fun hu=>k204 hu a9
   let p16:=nn (fun hu=>k21 p14 hu p15)
   let p17:=fun hu=>k200 p16 hu
   let p18:=nn (fun hu=>k56 hu p17 a8)
   let p19:=fun hu=>k216 hu p18
   let p20:=fun hu=>k96 hu p6
   let p21:=nn (fun hu=>k5 p20 a7 hu)
   let p22:=fun hu=>k92 p21 hu
   let p23:=nn (fun hu=>k25 p19 hu p22)
   let p24:=fun hu=>k214 p23 hu
   let p25:=fun hu=>k153 hu p18
   let p26:=nn (fun hu=>k16 p25 a6 hu)
   let p27:=fun hu=>k152 p26 hu
   k48 p7 p24 p27
  have k362:c 0 ≠ 2 → c 35 ≠ 1 → c 45 ≠ 1 → c 44 ≠ 1 → c 30 ≠ 1 → c 25 ≠ 1 → c 18 ≠ 1 → c 17 ≠ 1 → c 13 ≠ 1 → c 4 ≠ 1 → c 2 ≠ 1 → c 49 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=nn (fun hu=>k360 hu a0 a1 a2 a3 a4 a6 a7 a8 a9 a10 a11 a12)
   let p1:=fun hu=>k124 p0 hu
   let p2:=fun hu=>k361 hu p1 a0 a2 a5 a6 a8 a9 a11 a12
   let p3:=fun hu=>k115 p0 hu
   let p4:=nn (fun hu=>k37 p2 p3 hu)
   let p5:=fun hu=>k226 hu p4
   let p6:=nn (fun hu=>k27 hu a5 p5)
   let p7:=fun hu=>k227 p6 hu
   let p8:=fun hu=>k295 hu a12
   let p9:=fun hu=>k357 hu p7 a4 a6 a11 p8
   let p10:=fun hu=>k204 hu a12
   let p11:=nn (fun hu=>k21 hu p9 p10)
   let p12:=fun hu=>k199 p11 hu
   let p13:=nn (fun hu=>k56 p12 hu a11)
   let p14:=fun hu=>k217 hu p13
   let p15:=fun hu=>k184 hu p11
   let p16:=nn (fun hu=>k19 p15 a7 hu)
   let p17:=fun hu=>k189 p16 hu
   let p18:=nn (fun hu=>k25 hu p14 p17)
   let p19:=fun hu=>k90 hu p18
   let p20:=nn (fun hu=>k5 p19 a9 hu)
   let p21:=fun hu=>k264 p4 hu
   let p22:=fun hu=>k213 p18 hu
   let p23:=fun hu=>k241 hu a12
   let p24:=nn (fun hu=>k358 p21 hu p22 a0 a2 p23)
   k98 p20 p24
  have k363:c 7 = 2 → c 48 ≠ 0 → c 35 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k119 a0 hu
   let p1:=nn (fun hu=>k39 hu a2 p0)
   let p2:=fun hu=>k267 p1 hu
   let p3:=fun hu=>k125 a0 hu
   let p4:=nn (fun hu=>k54 a1 hu p3)
   let p5:=fun hu=>k291 hu p4
   k52 p2 p5 a3
  have k364:c 48 ≠ 0 → c 7 ≠ 0 → c 34 ≠ 2 → c 35 ≠ 1 → c 25 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k363 hu a0 a3 a5
   let p1:=nn (fun hu=>k9 a1 hu p0)
   let p2:=fun hu=>k115 p1 hu
   let p3:=nn (fun hu=>k37 hu p2 a2)
   let p4:=fun hu=>k224 hu p3
   let p5:=fun hu=>k124 p1 hu
   let p6:=nn (fun hu=>k54 a0 p5 hu)
   let p7:=fun hu=>k229 hu p6
   k27 p4 a4 p7
  have k365:c 50 = 1 → c 40 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k356 hu a0 a1 a2
   let p1:=fun hu=>k241 hu a2
   let p2:=nn (fun hu=>k28 p0 hu p1)
   let p3:=fun hu=>k76 hu p2
   let p4:=fun hu=>k144 hu p2
   let p5:=nn (fun hu=>k337 p4 hu a0 a1)
   let p6:=fun hu=>k105 p5 hu
   let p7:=fun hu=>k237 p2 hu
   let p8:=fun hu=>k234 p2 hu
   let p9:=fun hu=>k231 p2 hu
   let p10:=fun hu=>k222 hu p2
   let p11:=fun hu=>k194 hu p2
   let p12:=fun hu=>k191 hu p2
   let p13:=fun hu=>k148 hu p2
   let p14:=fun hu=>k94 hu p2
   let p15:=fun hu=>k343 hu a0 a1 a2
   let p16:=nn (fun hu=>k362 hu p6 p7 p8 p9 p10 p11 p12 p13 p14 p3 p15 a2)
   let p17:=fun hu=>k63 p16 hu
   let p18:=nn (fun hu=>k3 hu p3 p17)
   let p19:=fun hu=>k78 p18 hu
   let p20:=fun hu=>k72 p16 hu
   let p21:=nn (fun hu=>k49 hu p8 p20)
   let p22:=fun hu=>k120 hu p21
   let p23:=fun hu=>k66 p16 hu
   let p24:=fun hu=>k295 hu a2
   let p25:=nn (fun hu=>k364 hu p22 p23 p6 p10 p24)
   let p26:=nn (fun hu=>k335 p25 hu p11 p24)
   let p27:=fun hu=>k175 p26 hu
   let p28:=fun hu=>k204 hu a2
   let p29:=nn (fun hu=>k21 p27 hu p28)
   let p30:=fun hu=>k200 p29 hu
   let p31:=nn (fun hu=>k56 hu p30 p15)
   let p32:=fun hu=>k153 hu p31
   let p33:=nn (fun hu=>k16 p32 p13 hu)
   let p34:=fun hu=>k152 p33 hu
   let p35:=nn (fun hu=>k48 p19 hu p34)
   let p36:=fun hu=>k282 hu p35
   let p37:=fun hu=>k69 p16 hu
   let p38:=nn (fun hu=>k45 hu p36 p37)
   let p39:=fun hu=>k96 hu p38
   let p40:=fun hu=>k216 hu p31
   let p41:=fun hu=>k214 hu p35
   let p42:=nn (fun hu=>k25 p40 p41 hu)
   let p43:=fun hu=>k92 hu p42
   k5 p39 p14 p43
  have k366:c 26 = 1 → c 0 = 2 → c 49 ≠ 1 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k76 hu a0
   let p1:=fun hu=>k63 a1 hu
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k78 p2 hu
   let p4:=fun hu=>k231 a0 hu
   let p5:=nn (fun hu=>k33 a3 p4 hu)
   let p6:=fun hu=>k256 p5 hu
   let p7:=nn (fun hu=>k56 hu a2 p6)
   let p8:=fun hu=>k153 hu p7
   let p9:=fun hu=>k148 hu a0
   let p10:=nn (fun hu=>k16 p8 p9 hu)
   let p11:=fun hu=>k152 p10 hu
   let p12:=nn (fun hu=>k48 p3 hu p11)
   let p13:=fun hu=>k282 hu p12
   let p14:=fun hu=>k69 a1 hu
   let p15:=nn (fun hu=>k45 hu p13 p14)
   let p16:=fun hu=>k96 hu p15
   let p17:=fun hu=>k94 hu a0
   let p18:=fun hu=>k216 hu p7
   let p19:=fun hu=>k214 hu p12
   let p20:=nn (fun hu=>k25 p18 p19 hu)
   let p21:=fun hu=>k92 hu p20
   k5 p16 p17 p21
  have k367:c 15 = 0 → c 42 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k167 a0 hu
   let p1:=nn (fun hu=>k44 p0 hu a2)
   let p2:=fun hu=>k277 p1 hu
   let p3:=fun hu=>k165 a0 hu
   let p4:=fun hu=>k310 hu
   let p5:=nn (fun hu=>k35 p3 p4 hu)
   let p6:=fun hu=>k258 p5 hu
   k47 a1 p2 p6
  have k368:c 0 = 2 → c 44 ≠ 1 → c 49 ≠ 1 → c 30 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k366 hu a0 a2 a3
   let p1:=nn (fun hu=>k28 hu p0 a4)
   let p2:=fun hu=>k72 a0 hu
   let p3:=nn (fun hu=>k49 hu a1 p2)
   k233 p1 p3
  have k369:c 49 = 2 → c 0 ≠ 2 → c 7 ≠ 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k241 hu a3
   let p1:=nn (fun hu=>k321 hu a1 a0 p0)
   k336 a2 p1 a0 a3
  have k370:c 35 ≠ 0 → c 18 ≠ 1 → c 48 = 0 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 hu a2
   let p1:=fun hu=>k290 hu a2
   let p2:=fun hu=>k295 hu a3
   let p3:=nn (fun hu=>k52 p1 hu p2)
   let p4:=fun hu=>k268 hu p3
   let p5:=nn (fun hu=>k39 a0 p4 hu)
   let p6:=fun hu=>k119 hu p5
   let p7:=nn (fun hu=>k9 p0 hu p6)
   let p8:=fun hu=>k121 p7 hu
   let p9:=nn (fun hu=>k335 a2 hu a1 p2)
   let p10:=fun hu=>k175 p9 hu
   let p11:=fun hu=>k204 hu a3
   let p12:=nn (fun hu=>k21 p10 hu p11)
   let p13:=fun hu=>k200 p12 hu
   let p14:=fun hu=>k178 p9 hu
   let p15:=fun hu=>k241 hu a3
   let p16:=fun hu=>k368 hu p8 p13 p14 p15
   let p17:=fun hu=>k55 a2 hu
   let p18:=fun hu=>k369 hu p16 p6 a3
   let p19:=fun hu=>k352 p17 a0 hu p18 a3
   let p20:=nn (fun hu=>k28 p19 hu p15)
   let p21:=fun hu=>k237 p20 hu
   let p22:=fun hu=>k231 p20 hu
   let p23:=fun hu=>k222 hu p20
   let p24:=fun hu=>k185 hu p12
   let p25:=fun hu=>k148 hu p20
   let p26:=fun hu=>k94 hu p20
   let p27:=fun hu=>k76 hu p20
   k362 p16 p4 p21 p8 p22 p23 a1 p24 p25 p26 p27 p18 a3
  have k371:c 35 = 0 → c 5 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k104 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a1)
   let p2:=fun hu=>k102 p1 hu
   let p3:=fun hu=>k265 a0 hu
   let p4:=fun hu=>k312 hu
   let p5:=nn (fun hu=>k51 p3 p4 hu)
   let p6:=fun hu=>k171 hu p5
   k17 a2 p2 p6
  have k372:c 48 = 0 → c 35 ≠ 0 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k55 a0 hu
   let p1:=nn (fun hu=>k370 a1 hu a0 a2)
   let p2:=fun hu=>k194 p1 hu
   let p3:=fun hu=>k241 hu a2
   let p4:=nn (fun hu=>k28 hu p2 p3)
   let p5:=nn (fun hu=>k352 p0 a1 p4 hu a2)
   let p6:=fun hu=>k290 hu a0
   let p7:=fun hu=>k295 hu a2
   let p8:=nn (fun hu=>k52 p6 hu p7)
   let p9:=fun hu=>k268 hu p8
   let p10:=nn (fun hu=>k39 a1 p9 hu)
   let p11:=fun hu=>k119 hu p10
   let p12:=nn (fun hu=>k369 p5 hu p11 a2)
   let p13:=fun hu=>k123 hu a0
   let p14:=nn (fun hu=>k9 p13 hu p11)
   let p15:=fun hu=>k121 p14 hu
   let p16:=fun hu=>k57 hu p5
   let p17:=fun hu=>k230 p4 hu
   k368 p12 p15 p16 p17 p3
  have k373:c 18 = 1 → c 35 ≠ 0 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=fun hu=>k194 a0 hu
   let p2:=fun hu=>k241 hu a2
   let p3:=nn (fun hu=>k28 hu p1 p2)
   let p4:=fun hu=>k372 hu a1 a2
   let p5:=nn (fun hu=>k54 p4 p0 hu)
   let p6:=fun hu=>k322 p5 hu p2
   k352 p0 a1 p3 p6 a2
  have k374:c 26 = 0 → c 35 ≠ 0 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k221 hu a0
   let p1:=fun hu=>k372 hu a1 a2
   let p2:=fun hu=>k193 hu a0
   let p3:=fun hu=>k373 hu a1 a2
   let p4:=nn (fun hu=>k20 p2 p3 hu)
   let p5:=fun hu=>k198 p4 hu
   let p6:=nn (fun hu=>k54 p1 hu p5)
   let p7:=fun hu=>k228 hu p6
   let p8:=nn (fun hu=>k27 p0 p7 hu)
   let p9:=fun hu=>k226 p8 hu
   let p10:=fun hu=>k124 hu p6
   let p11:=fun hu=>k233 a0 hu
   let p12:=fun hu=>k354 hu p9 p10 p11
   let p13:=fun hu=>k147 hu a0
   let p14:=fun hu=>k295 hu a2
   let p15:=nn (fun hu=>k333 p6 hu p2 p14)
   let p16:=fun hu=>k176 p15 hu
   let p17:=fun hu=>k204 hu a2
   let p18:=nn (fun hu=>k21 hu p16 p17)
   let p19:=fun hu=>k199 p18 hu
   let p20:=fun hu=>k230 a0 hu
   let p21:=fun hu=>k179 p15 hu
   let p22:=nn (fun hu=>k33 p20 p21 hu)
   let p23:=fun hu=>k256 p22 hu
   let p24:=nn (fun hu=>k56 p19 hu p23)
   let p25:=fun hu=>k154 hu p24
   let p26:=nn (fun hu=>k16 p13 p25 hu)
   let p27:=fun hu=>k152 p26 hu
   let p28:=fun hu=>k217 hu p24
   let p29:=fun hu=>k93 hu a0
   let p30:=fun hu=>k75 hu a0
   let p31:=nn (fun hu=>k355 hu p12 p27 p28 p29 p30)
   let p32:=fun hu=>k69 hu p31
   let p33:=nn (fun hu=>k2 hu p12 p32)
   let p34:=fun hu=>k64 p33 hu
   let p35:=fun hu=>k236 a0 hu
   let p36:=fun hu=>k286 p31 hu
   let p37:=nn (fun hu=>k50 p35 hu p36)
   let p38:=fun hu=>k263 hu p37
   k37 p34 p38 p9
  have k375:c 36 ≠ 0 → c 36 ≠ 2 → c 33 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k40 a0 hu a1)
   let p1:=fun hu=>k260 hu p0
   let p2:=nn (fun hu=>k36 hu p1 a2)
   let p3:=fun hu=>k219 hu p2
   let p4:=fun hu=>k307 hu
   let p5:=fun hu=>k299 hu
   let p6:=fun hu=>k270 p0 hu
   let p7:=nn (fun hu=>k42 p5 p6 hu)
   let p8:=fun hu=>k220 hu p7
   k26 p3 p4 p8
  have k376:c 36 = 0 → c 29 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k83 hu a1
   let p1:=fun hu=>k137 hu a0
   let p2:=fun hu=>k303 hu
   let p3:=nn (fun hu=>k13 p1 p2 hu)
   let p4:=fun hu=>k82 hu p3
   let p5:=nn (fun hu=>k4 p0 hu p4)
   let p6:=fun hu=>k259 hu a0
   let p7:=fun hu=>k205 hu a1
   let p8:=fun hu=>k305 hu
   let p9:=nn (fun hu=>k22 p7 p8 hu)
   let p10:=fun hu=>k208 p9 hu
   let p11:=nn (fun hu=>k36 p6 hu p10)
   k88 p5 p11
  have k377:c 37 ≠ 2 → c 50 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k249 hu a1
   let p1:=fun hu=>k330 hu a0
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k245 p2 hu
   let p4:=fun hu=>k112 hu a1
   let p5:=fun hu=>k300 hu
   let p6:=nn (fun hu=>k8 p4 p5 hu)
   let p7:=fun hu=>k111 p6 hu
   let p8:=nn (fun hu=>k32 hu p3 p7)
   let p9:=fun hu=>k376 hu p8
   let p10:=fun hu=>k205 hu p8
   let p11:=fun hu=>k305 hu
   let p12:=nn (fun hu=>k22 p10 p11 hu)
   let p13:=fun hu=>k208 p12 hu
   let p14:=nn (fun hu=>k375 p9 hu p13 a0)
   let p15:=fun hu=>k299 hu
   let p16:=fun hu=>k327 hu a0 p9
   let p17:=nn (fun hu=>k42 p15 p16 hu)
   k271 p14 p17
  have k378:c 7 ≠ 1 → c 49 ≠ 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k280 hu a2
   let p1:=fun hu=>k365 hu p0 a3
   let p2:=fun hu=>k297 hu a2
   let p3:=nn (fun hu=>k58 hu p1 p2)
   let p4:=fun hu=>k287 hu p3
   let p5:=fun hu=>k367 hu p4 p0
   let p6:=fun hu=>k329 hu p5 p0
   let p7:=fun hu=>k371 hu p6 p5
   let p8:=fun hu=>k372 hu p7 a3
   let p9:=fun hu=>k304 hu
   let p10:=fun hu=>k302 hu
   let p11:=nn (fun hu=>k377 hu p3)
   let p12:=fun hu=>k135 hu p11
   let p13:=nn (fun hu=>k12 hu p10 p12)
   let p14:=fun hu=>k131 p13 hu
   let p15:=fun hu=>k298 hu
   let p16:=fun hu=>k211 hu p11
   let p17:=nn (fun hu=>k23 p15 hu p16)
   let p18:=fun hu=>k141 hu p17
   let p19:=nn (fun hu=>k14 p14 p18 hu)
   let p20:=fun hu=>k140 p19 hu
   let p21:=nn (fun hu=>k15 hu p9 p20)
   let p22:=fun hu=>k99 hu p21
   let p23:=nn (fun hu=>k6 p22 hu p6)
   let p24:=fun hu=>k105 p23 hu
   let p25:=fun hu=>k295 hu a3
   let p26:=fun hu=>k363 hu p8 p24 p25
   let p27:=nn (fun hu=>k9 hu a0 p26)
   let p28:=fun hu=>k120 p27 hu
   let p29:=fun hu=>k374 hu p7 a3
   let p30:=fun hu=>k241 hu a3
   let p31:=nn (fun hu=>k28 p29 hu p30)
   let p32:=fun hu=>k234 p31 hu
   let p33:=fun hu=>k237 p31 hu
   let p34:=fun hu=>k231 p31 hu
   let p35:=fun hu=>k373 hu p7 a3
   let p36:=fun hu=>k191 hu p31
   let p37:=fun hu=>k148 hu p31
   let p38:=fun hu=>k94 hu p31
   let p39:=fun hu=>k76 hu p31
   let p40:=nn (fun hu=>k360 a0 hu p24 p33 p32 p34 p35 p36 p37 p38 p39 a1 a3)
   let p41:=fun hu=>k72 p40 hu
   k49 p28 p32 p41
  have k379:c 49 ≠ 2 → c 51 = 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k378 hu a0 a1 a2)
   let p1:=fun hu=>k118 p0 hu
   let p2:=fun hu=>k280 hu a1
   let p3:=fun hu=>k365 hu p2 a2
   let p4:=fun hu=>k297 hu a1
   let p5:=nn (fun hu=>k58 hu p3 p4)
   let p6:=fun hu=>k287 hu p5
   let p7:=fun hu=>k367 hu p6 p2
   let p8:=fun hu=>k329 hu p7 p2
   let p9:=fun hu=>k371 hu p8 p7
   let p10:=fun hu=>k374 hu p9 a2
   let p11:=fun hu=>k241 hu a2
   let p12:=nn (fun hu=>k28 p10 hu p11)
   let p13:=fun hu=>k237 p12 hu
   let p14:=fun hu=>k121 p0 hu
   let p15:=fun hu=>k231 p12 hu
   let p16:=fun hu=>k222 hu p12
   let p17:=fun hu=>k373 hu p9 a2
   let p18:=fun hu=>k191 hu p12
   let p19:=fun hu=>k148 hu p12
   let p20:=fun hu=>k94 hu p12
   let p21:=fun hu=>k76 hu p12
   let p22:=nn (fun hu=>k362 hu p1 p13 p14 p15 p16 p17 p18 p19 p20 p21 a0 a2)
   let p23:=fun hu=>k372 hu p9 a2
   let p24:=fun hu=>k10 hu p0
   let p25:=fun hu=>k295 hu a2
   let p26:=nn (fun hu=>k364 p23 p24 hu p1 p16 p25)
   k66 p22 p26
  have k380:c 51 = 2 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k280 hu a0
   let p1:=fun hu=>k365 hu p0 a1
   let p2:=fun hu=>k297 hu a0
   let p3:=nn (fun hu=>k58 hu p1 p2)
   let p4:=fun hu=>k287 hu p3
   let p5:=fun hu=>k367 hu p4 p0
   let p6:=fun hu=>k329 hu p5 p0
   let p7:=fun hu=>k371 hu p6 p5
   let p8:=fun hu=>k374 hu p7 a1
   let p9:=fun hu=>k241 hu a1
   let p10:=nn (fun hu=>k28 p8 hu p9)
   let p11:=nn (fun hu=>k379 hu a0 a1)
   let p12:=fun hu=>k372 hu p7 a1
   let p13:=fun hu=>k304 hu
   let p14:=fun hu=>k302 hu
   let p15:=nn (fun hu=>k377 hu p3)
   let p16:=fun hu=>k135 hu p15
   let p17:=nn (fun hu=>k12 hu p14 p16)
   let p18:=fun hu=>k131 p17 hu
   let p19:=fun hu=>k298 hu
   let p20:=fun hu=>k211 hu p15
   let p21:=nn (fun hu=>k23 p19 hu p20)
   let p22:=fun hu=>k141 hu p21
   let p23:=nn (fun hu=>k14 p18 p22 hu)
   let p24:=fun hu=>k140 p23 hu
   let p25:=nn (fun hu=>k15 hu p13 p24)
   let p26:=fun hu=>k99 hu p25
   let p27:=nn (fun hu=>k6 p26 hu p6)
   let p28:=fun hu=>k105 p27 hu
   let p29:=fun hu=>k295 hu a1
   let p30:=fun hu=>k363 hu p12 p28 p29
   let p31:=nn (fun hu=>k369 p11 hu p30 a1)
   let p32:=fun hu=>k72 p31 hu
   let p33:=fun hu=>k322 hu p11 p9
   let p34:=fun hu=>k256 hu p11
   k342 p10 p32 p30 p33 p34 p29
  have k381:c 48 ≠ 0 → c 35 ≠ 1 → c 44 ≠ 2 → c 49 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k295 hu a4
   let p1:=fun hu=>k363 hu a0 a1 p0
   let p2:=fun hu=>k241 hu a4
   let p3:=fun hu=>k322 hu a3 p2
   let p4:=fun hu=>k256 hu a3
   let p5:=fun hu=>k342 hu a2 p1 p3 p4 p0
   let p6:=nn (fun hu=>k28 hu p5 p2)
   let p7:=nn (fun hu=>k369 a3 hu p1 a4)
   let p8:=fun hu=>k66 p7 hu
   let p9:=nn (fun hu=>k54 a0 hu p3)
   let p10:=fun hu=>k228 hu p9
   let p11:=nn (fun hu=>k364 a0 hu p8 a1 p10 p0)
   let p12:=fun hu=>k117 p11 hu
   k374 p6 p12 a4
  have k382:c 29 = 2 → c 36 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k303 hu
   let p1:=fun hu=>k138 hu a1
   let p2:=nn (fun hu=>k13 hu p0 p1)
   let p3:=fun hu=>k81 hu p2
   let p4:=fun hu=>k85 hu a0
   let p5:=nn (fun hu=>k4 p3 hu p4)
   let p6:=fun hu=>k305 hu
   let p7:=fun hu=>k206 hu a0
   let p8:=nn (fun hu=>k22 hu p6 p7)
   let p9:=fun hu=>k207 p8 hu
   let p10:=fun hu=>k261 hu a1
   let p11:=nn (fun hu=>k36 p9 hu p10)
   k88 p5 p11
  have k383:c 50 = 1 → c 27 ≠ 0 → c 49 = 2 → c 52 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k250 hu a0
   let p2:=nn (fun hu=>k30 a1 p1 hu)
   let p3:=fun hu=>k243 p2 hu
   let p4:=nn (fun hu=>k31 hu p0 p3)
   let p5:=fun hu=>k288 hu a0
   let p6:=nn (fun hu=>k343 a2 a0 hu a3)
   let p7:=fun hu=>k278 p6 hu
   let p8:=nn (fun hu=>k47 hu p5 p7)
   k252 p4 p8
  have k384:c 36 = 2 → c 49 = 2 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k300 hu
   let p1:=fun hu=>k313 hu
   let p2:=fun hu=>k380 hu a2
   let p3:=nn (fun hu=>k59 hu p1 p2)
   let p4:=fun hu=>k296 hu p3
   let p5:=fun hu=>k332 hu a0
   let p6:=fun hu=>k383 hu p5 a1 a2
   let p7:=nn (fun hu=>k58 p4 p6 hu)
   let p8:=fun hu=>k113 hu p7
   let p9:=nn (fun hu=>k8 hu p0 p8)
   let p10:=fun hu=>k110 p9 hu
   let p11:=fun hu=>k251 hu p7
   let p12:=nn (fun hu=>k30 p5 hu p11)
   let p13:=fun hu=>k245 p12 hu
   let p14:=fun hu=>k382 hu a0
   k32 p10 p13 p14
  have k385:c 5 = 0 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k101 a0 hu
   let p1:=fun hu=>k107 a0 hu
   let p2:=fun hu=>k311 hu
   let p3:=nn (fun hu=>k43 p1 p2 hu)
   let p4:=fun hu=>k275 p3 hu
   let p5:=fun hu=>k341 hu p0 p4
   let p6:=fun hu=>k313 hu
   let p7:=fun hu=>k380 hu a1
   let p8:=nn (fun hu=>k59 hu p6 p7)
   let p9:=fun hu=>k279 hu p8
   let p10:=nn (fun hu=>k44 p9 hu p4)
   let p11:=fun hu=>k277 p10 hu
   let p12:=fun hu=>k296 hu p8
   let p13:=fun hu=>k104 a0 hu
   let p14:=fun hu=>k374 hu p13 a1
   let p15:=fun hu=>k241 hu a1
   let p16:=nn (fun hu=>k28 p14 hu p15)
   let p17:=fun hu=>k144 hu p16
   let p18:=fun hu=>k7 a0 hu
   let p19:=fun hu=>k337 p17 p18 hu p4
   let p20:=nn (fun hu=>k58 p12 p19 hu)
   let p21:=fun hu=>k289 hu p20
   k47 p5 p11 p21
  have k386:c 11 = 2 → c 37 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k302 hu
   let p1:=fun hu=>k132 hu a0
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k134 p2 hu
   let p4:=fun hu=>k298 hu
   let p5:=fun hu=>k142 a0 hu
   let p6:=nn (fun hu=>k23 p4 hu p5)
   let p7:=fun hu=>k210 p6 hu
   k41 p3 p7 a1
  have k387:c 11 = 1 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k306 hu
   let p1:=fun hu=>k298 hu
   let p2:=fun hu=>k141 a0 hu
   let p3:=nn (fun hu=>k23 p1 p2 hu)
   let p4:=fun hu=>k209 p3 hu
   let p5:=nn (fun hu=>k24 hu p0 p4)
   let p6:=fun hu=>k144 a0 hu
   let p7:=fun hu=>k241 hu a1
   let p8:=nn (fun hu=>k28 hu p6 p7)
   let p9:=nn (fun hu=>k374 p8 hu a1)
   k212 p5 p9
  have k388:c 49 = 2 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k387 hu a1
   let p1:=fun hu=>k384 hu a0 a1
   let p2:=fun hu=>k339 hu p1
   let p3:=fun hu=>k386 hu p2
   let p4:=nn (fun hu=>k14 hu p0 p3)
   let p5:=fun hu=>k143 p4 hu
   let p6:=fun hu=>k241 hu a1
   let p7:=nn (fun hu=>k28 p5 hu p6)
   let p8:=fun hu=>k231 p7 hu
   let p9:=fun hu=>k256 hu a0
   let p10:=nn (fun hu=>k33 hu p8 p9)
   let p11:=fun hu=>k178 hu p10
   let p12:=fun hu=>k194 hu p7
   let p13:=fun hu=>k295 hu a1
   let p14:=fun hu=>k335 hu p11 p12 p13
   let p15:=fun hu=>k385 hu a1
   let p16:=fun hu=>k139 p4 hu
   let p17:=fun hu=>k304 hu
   let p18:=nn (fun hu=>k15 p16 p17 hu)
   let p19:=fun hu=>k100 hu p18
   let p20:=nn (fun hu=>k6 p15 hu p19)
   let p21:=fun hu=>k105 p20 hu
   let p22:=fun hu=>k363 hu p14 p21 p13
   let p23:=nn (fun hu=>k369 a0 hu p22 a1)
   let p24:=nn (fun hu=>k381 p14 p21 hu a0 a1)
   k72 p23 p24
  have k389:c 11 = 0 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k143 a0 hu
   let p1:=fun hu=>k241 hu a1
   let p2:=nn (fun hu=>k28 p0 hu p1)
   let p3:=fun hu=>k234 p2 hu
   let p4:=fun hu=>k385 hu a1
   let p5:=fun hu=>k139 a0 hu
   let p6:=fun hu=>k304 hu
   let p7:=nn (fun hu=>k15 p5 p6 hu)
   let p8:=fun hu=>k100 hu p7
   let p9:=nn (fun hu=>k6 p4 hu p8)
   let p10:=fun hu=>k105 p9 hu
   let p11:=fun hu=>k237 p2 hu
   let p12:=fun hu=>k231 p2 hu
   let p13:=fun hu=>k222 hu p2
   let p14:=fun hu=>k194 hu p2
   let p15:=fun hu=>k191 hu p2
   let p16:=fun hu=>k148 hu p2
   let p17:=fun hu=>k94 hu p2
   let p18:=fun hu=>k76 hu p2
   let p19:=fun hu=>k388 hu a1
   let p20:=nn (fun hu=>k362 hu p10 p11 p3 p12 p13 p14 p15 p16 p17 p18 p19 a1)
   let p21:=fun hu=>k72 p20 hu
   let p22:=nn (fun hu=>k49 hu p3 p21)
   let p23:=fun hu=>k120 hu p22
   let p24:=fun hu=>k66 p20 hu
   let p25:=fun hu=>k295 hu a1
   let p26:=nn (fun hu=>k364 hu p23 p24 p10 p13 p25)
   let p27:=nn (fun hu=>k335 p26 hu p14 p25)
   let p28:=fun hu=>k175 p27 hu
   let p29:=fun hu=>k204 hu a1
   let p30:=nn (fun hu=>k21 p28 hu p29)
   let p31:=fun hu=>k178 p27 hu
   let p32:=nn (fun hu=>k366 p2 p20 hu p31)
   k200 p30 p32
  have k390:c 35 ≠ 1 → c 26 = 1 → c 52 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k234 a1 hu
   let p1:=fun hu=>k237 a1 hu
   let p2:=fun hu=>k231 a1 hu
   let p3:=fun hu=>k222 hu a1
   let p4:=fun hu=>k194 hu a1
   let p5:=fun hu=>k191 hu a1
   let p6:=fun hu=>k148 hu a1
   let p7:=fun hu=>k94 hu a1
   let p8:=fun hu=>k76 hu a1
   let p9:=fun hu=>k388 hu a2
   let p10:=nn (fun hu=>k362 hu a0 p1 p0 p2 p3 p4 p5 p6 p7 p8 p9 a2)
   let p11:=fun hu=>k72 p10 hu
   let p12:=nn (fun hu=>k49 hu p0 p11)
   let p13:=fun hu=>k120 hu p12
   let p14:=fun hu=>k66 p10 hu
   let p15:=fun hu=>k295 hu a2
   let p16:=nn (fun hu=>k364 hu p13 p14 a0 p3 p15)
   let p17:=nn (fun hu=>k335 p16 hu p4 p15)
   let p18:=fun hu=>k175 p17 hu
   let p19:=fun hu=>k204 hu a2
   let p20:=nn (fun hu=>k21 p18 hu p19)
   let p21:=fun hu=>k178 p17 hu
   let p22:=nn (fun hu=>k366 a1 p10 hu p21)
   k200 p20 p22
  have k391:c 50 = 2 → c 36 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k300 hu
   let p1:=fun hu=>k113 hu a0
   let p2:=nn (fun hu=>k8 hu p0 p1)
   let p3:=fun hu=>k110 p2 hu
   let p4:=fun hu=>k332 hu a1
   let p5:=fun hu=>k251 hu a0
   let p6:=nn (fun hu=>k30 p4 hu p5)
   let p7:=fun hu=>k245 p6 hu
   let p8:=fun hu=>k382 hu a1
   k32 p3 p7 p8
  have k392:c 52 = 2 → False :=fun a0=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k389 hu a0
   let p2:=fun hu=>k387 hu a0
   let p3:=nn (fun hu=>k14 p1 p2 hu)
   let p4:=nn (fun hu=>k386 p3 hu)
   let p5:=nn (fun hu=>k339 p4 hu)
   let p6:=fun hu=>k332 hu p5
   let p7:=fun hu=>k313 hu
   let p8:=fun hu=>k380 hu a0
   let p9:=nn (fun hu=>k59 hu p7 p8)
   let p10:=fun hu=>k296 hu p9
   let p11:=fun hu=>k391 hu p5
   let p12:=nn (fun hu=>k58 p10 hu p11)
   let p13:=fun hu=>k250 hu p12
   let p14:=nn (fun hu=>k30 p6 p13 hu)
   let p15:=fun hu=>k243 p14 hu
   let p16:=nn (fun hu=>k31 hu p0 p15)
   let p17:=fun hu=>k288 hu p12
   let p18:=nn (fun hu=>k365 p12 hu a0)
   let p19:=fun hu=>k278 p18 hu
   let p20:=nn (fun hu=>k47 hu p17 p19)
   k252 p16 p20
  have k393:c 0 = 2 → c 26 = 1 → c 47 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k94 hu a1
   let p1:=fun hu=>k191 hu a1
   let p2:=fun hu=>k240 a1 hu
   let p3:=fun hu=>k390 a3 a1 hu
   let p4:=nn (fun hu=>k60 hu p2 p3)
   let p5:=fun hu=>k202 hu p4
   let p6:=fun hu=>k234 a1 hu
   let p7:=fun hu=>k72 a0 hu
   let p8:=nn (fun hu=>k49 hu p6 p7)
   let p9:=fun hu=>k120 hu p8
   let p10:=fun hu=>k66 a0 hu
   let p11:=fun hu=>k222 hu a1
   let p12:=nn (fun hu=>k364 hu p9 p10 a3 p11 a2)
   let p13:=fun hu=>k194 hu a1
   let p14:=nn (fun hu=>k335 p12 hu p13 a2)
   let p15:=fun hu=>k178 p14 hu
   let p16:=nn (fun hu=>k366 a1 a0 hu p15)
   let p17:=fun hu=>k200 hu p16
   let p18:=nn (fun hu=>k21 p5 p17 hu)
   let p19:=fun hu=>k186 hu p18
   let p20:=nn (fun hu=>k19 hu p1 p19)
   let p21:=fun hu=>k187 p20 hu
   let p22:=fun hu=>k217 hu p16
   let p23:=nn (fun hu=>k25 p21 p22 hu)
   let p24:=fun hu=>k92 hu p23
   let p25:=nn (fun hu=>k5 hu p0 p24)
   let p26:=fun hu=>k96 p25 hu
   let p27:=fun hu=>k76 hu a1
   let p28:=fun hu=>k63 a0 hu
   let p29:=nn (fun hu=>k3 hu p27 p28)
   let p30:=fun hu=>k78 p29 hu
   let p31:=fun hu=>k215 p23 hu
   let p32:=nn (fun hu=>k48 p30 hu p31)
   let p33:=fun hu=>k282 hu p32
   let p34:=fun hu=>k69 a0 hu
   k45 p26 p33 p34
  have k394:c 49 = 1 → c 23 ≠ 2 → c 26 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k25 hu p0 a1)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k191 hu a2
   let p4:=nn (fun hu=>k19 p2 p3 hu)
   let p5:=fun hu=>k240 a2 hu
   let p6:=fun hu=>k392 hu
   let p7:=nn (fun hu=>k60 hu p5 p6)
   let p8:=fun hu=>k202 hu p7
   let p9:=fun hu=>k200 hu a0
   let p10:=nn (fun hu=>k21 p8 p9 hu)
   k186 p4 p10
  have k395:c 41 = 0 → c 49 ≠ 2 → c 26 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k281 a0 hu
   let p1:=fun hu=>k96 hu a0
   let p2:=fun hu=>k94 hu a2
   let p3:=nn (fun hu=>k5 p1 p2 hu)
   let p4:=fun hu=>k92 p3 hu
   let p5:=fun hu=>k394 hu p4 a2
   let p6:=nn (fun hu=>k56 hu p5 a1)
   let p7:=fun hu=>k216 hu p6
   let p8:=nn (fun hu=>k25 p7 hu p4)
   let p9:=fun hu=>k214 p8 hu
   let p10:=fun hu=>k153 hu p6
   let p11:=fun hu=>k148 hu a2
   let p12:=nn (fun hu=>k16 p10 p11 hu)
   let p13:=fun hu=>k152 p12 hu
   k48 p0 p9 p13
  have k396:c 34 = 0 → c 41 ≠ 0 → c 0 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k64 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a2)
   let p2:=fun hu=>k68 p1 hu
   let p3:=fun hu=>k262 a0 hu
   let p4:=nn (fun hu=>k50 p3 a3 hu)
   let p5:=fun hu=>k286 hu p4
   k45 a1 p2 p5
  have k397:c 48 ≠ 0 → c 49 ≠ 2 → c 26 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k240 a2 hu
   let p1:=fun hu=>k392 hu
   let p2:=nn (fun hu=>k60 hu p0 p1)
   let p3:=fun hu=>k293 hu p2
   let p4:=nn (fun hu=>k52 p3 hu a3)
   let p5:=fun hu=>k182 hu p4
   let p6:=fun hu=>k202 hu p2
   let p7:=fun hu=>k231 a2 hu
   let p8:=fun hu=>k194 hu a2
   let p9:=fun hu=>k357 hu a0 p7 p8 a1 a3
   let p10:=nn (fun hu=>k21 p6 p9 hu)
   let p11:=fun hu=>k177 hu p10
   let p12:=nn (fun hu=>k18 hu p5 p11)
   let p13:=fun hu=>k172 p12 hu
   let p14:=fun hu=>k291 p4 hu
   let p15:=nn (fun hu=>k54 a0 p14 hu)
   let p16:=fun hu=>k198 hu p15
   k20 p13 p8 p16
  have k398:c 49 ≠ 2 → c 0 ≠ 2 → c 26 = 1 → c 35 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k395 hu a0 a2
   let p1:=fun hu=>k237 a2 hu
   let p2:=fun hu=>k396 hu p0 a1 p1
   let p3:=fun hu=>k269 a3 hu
   let p4:=nn (fun hu=>k397 hu a0 a2 p3)
   let p5:=fun hu=>k123 hu p4
   let p6:=fun hu=>k119 hu a3
   let p7:=nn (fun hu=>k9 p5 hu p6)
   let p8:=fun hu=>k115 p7 hu
   let p9:=fun hu=>k227 hu p4
   let p10:=fun hu=>k222 hu a2
   let p11:=nn (fun hu=>k27 p9 p10 hu)
   let p12:=fun hu=>k226 p11 hu
   k37 p2 p8 p12
  have k399:c 26 = 1 → c 35 = 2 → c 35 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=fun hu=>k269 a1 hu
   let p2:=fun hu=>k393 hu a0 p1 a2
   let p3:=nn (fun hu=>k398 hu p2 a0 a1)
   let p4:=fun hu=>k256 hu p3
   let p5:=nn (fun hu=>k33 hu p0 p4)
   let p6:=fun hu=>k178 hu p5
   let p7:=fun hu=>k194 hu a0
   let p8:=fun hu=>k335 hu p6 p7 p1
   let p9:=fun hu=>k240 a0 hu
   let p10:=fun hu=>k390 a2 a0 hu
   let p11:=nn (fun hu=>k60 hu p9 p10)
   let p12:=fun hu=>k293 hu p11
   let p13:=nn (fun hu=>k52 p12 hu p1)
   let p14:=fun hu=>k291 p13 hu
   let p15:=fun hu=>k322 hu p3 a3
   k54 p8 p14 p15
  have k400:c 49 = 2 → c 48 ≠ 0 → c 30 ≠ 0 → c 18 ≠ 0 → c 47 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k322 hu a0 a5
   let p1:=nn (fun hu=>k54 a1 hu p0)
   let p2:=fun hu=>k256 hu a0
   let p3:=nn (fun hu=>k33 a2 hu p2)
   let p4:=fun hu=>k179 hu p3
   k333 p1 p4 a3 a4
  have k401:c 16 ≠ 1 → c 49 ≠ 2 → c 16 ≠ 0 → c 19 ≠ 1 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k350 hu a0 a4 a1
   let p1:=nn (fun hu=>k18 a2 a0 hu)
   let p2:=fun hu=>k177 p1 hu
   k21 p0 a3 p2
  have k402:c 23 ≠ 1 → c 41 ≠ 2 → c 0 ≠ 1 → c 49 ≠ 2 → c 13 ≠ 0 → c 4 ≠ 0 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k355 a1 a2 hu a0 a5 a6)
   let p1:=fun hu=>k215 hu p0
   let p2:=nn (fun hu=>k25 hu a0 p1)
   let p3:=fun hu=>k216 p2 hu
   let p4:=fun hu=>k152 hu p0
   let p5:=nn (fun hu=>k16 a4 hu p4)
   let p6:=fun hu=>k154 p5 hu
   k56 p3 p6 a3
  have k403:c 50 = 1 → c 37 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k302 hu
   let p1:=fun hu=>k135 hu a1
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k131 p2 hu
   let p4:=fun hu=>k308 hu
   let p5:=nn (fun hu=>k339 a1 hu)
   let p6:=fun hu=>k332 hu p5
   let p7:=fun hu=>k250 hu a0
   let p8:=nn (fun hu=>k30 p6 p7 hu)
   let p9:=fun hu=>k243 p8 hu
   let p10:=nn (fun hu=>k31 hu p4 p9)
   let p11:=fun hu=>k252 p10 hu
   let p12:=fun hu=>k288 hu a0
   let p13:=nn (fun hu=>k47 p11 p12 hu)
   let p14:=fun hu=>k278 hu p13
   let p15:=fun hu=>k348 hu p3 a0 p14
   let p16:=fun hu=>k298 hu
   let p17:=fun hu=>k211 hu a1
   let p18:=nn (fun hu=>k23 p16 hu p17)
   let p19:=fun hu=>k141 hu p18
   let p20:=nn (fun hu=>k337 p19 hu a0 p14)
   let p21:=fun hu=>k105 p20 hu
   let p22:=nn (fun hu=>k39 p15 p21 hu)
   let p23:=nn (fun hu=>k14 p3 p19 hu)
   let p24:=fun hu=>k145 p23 hu
   let p25:=fun hu=>k399 hu p22 p21 p24
   let p26:=nn (fun hu=>k28 hu p25 p24)
   let p27:=fun hu=>k236 p26 hu
   let p28:=fun hu=>k239 p26 hu
   let p29:=fun hu=>k392 hu
   let p30:=nn (fun hu=>k60 p28 hu p29)
   let p31:=fun hu=>k294 hu p30
   let p32:=fun hu=>k269 p22 hu
   let p33:=nn (fun hu=>k52 hu p31 p32)
   let p34:=fun hu=>k290 p33 hu
   let p35:=fun hu=>k193 hu p26
   let p36:=fun hu=>k230 p26 hu
   let p37:=fun hu=>k400 hu p34 p36 p35 p32 p24
   let p38:=fun hu=>k181 hu p33
   let p39:=fun hu=>k203 hu p30
   let p40:=nn (fun hu=>k401 hu p37 p38 p39 p36)
   let p41:=fun hu=>k173 p40 hu
   let p42:=nn (fun hu=>k20 p35 p41 hu)
   let p43:=fun hu=>k198 p42 hu
   let p44:=nn (fun hu=>k54 p34 hu p43)
   let p45:=fun hu=>k124 hu p44
   let p46:=fun hu=>k119 hu p22
   let p47:=nn (fun hu=>k9 hu p45 p46)
   let p48:=fun hu=>k114 p47 hu
   let p49:=fun hu=>k221 hu p26
   let p50:=fun hu=>k228 hu p44
   let p51:=nn (fun hu=>k27 p49 p50 hu)
   let p52:=fun hu=>k226 p51 hu
   let p53:=nn (fun hu=>k37 p48 hu p52)
   let p54:=fun hu=>k263 p53 hu
   let p55:=nn (fun hu=>k50 p27 p54 hu)
   let p56:=fun hu=>k286 hu p55
   let p57:=fun hu=>k233 p26 hu
   let p58:=fun hu=>k354 hu p52 p45 p57
   let p59:=fun hu=>k147 hu p26
   let p60:=fun hu=>k93 hu p26
   let p61:=fun hu=>k75 hu p26
   let p62:=nn (fun hu=>k402 hu p56 p58 p37 p59 p60 p61)
   let p63:=fun hu=>k217 p62 hu
   let p64:=nn (fun hu=>k56 hu p63 p37)
   let p65:=fun hu=>k199 hu p64
   let p66:=fun hu=>k190 hu p26
   let p67:=fun hu=>k188 hu p62
   let p68:=nn (fun hu=>k19 p66 p67 hu)
   let p69:=fun hu=>k186 p68 hu
   k21 p65 p39 p69
  have k404:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k403 hu a0
   let p1:=nn (fun hu=>k339 a0 hu)
   let p2:=fun hu=>k391 hu p1
   let p3:=nn (fun hu=>k58 hu p0 p2)
   let p4:=fun hu=>k287 hu p3
   let p5:=fun hu=>k296 p3 hu
   let p6:=fun hu=>k313 hu
   let p7:=nn (fun hu=>k59 p5 p6 hu)
   let p8:=fun hu=>k280 hu p7
   let p9:=fun hu=>k367 hu p4 p8
   let p10:=fun hu=>k329 hu p9 p8
   let p11:=fun hu=>k371 hu p10 p9
   let p12:=fun hu=>k304 hu
   let p13:=fun hu=>k302 hu
   let p14:=fun hu=>k135 hu a0
   let p15:=nn (fun hu=>k12 hu p13 p14)
   let p16:=fun hu=>k131 p15 hu
   let p17:=fun hu=>k298 hu
   let p18:=fun hu=>k211 hu a0
   let p19:=nn (fun hu=>k23 p17 hu p18)
   let p20:=fun hu=>k141 hu p19
   let p21:=nn (fun hu=>k14 p16 p20 hu)
   let p22:=fun hu=>k140 p21 hu
   let p23:=nn (fun hu=>k15 hu p12 p22)
   let p24:=fun hu=>k99 hu p23
   let p25:=nn (fun hu=>k6 p24 hu p10)
   let p26:=fun hu=>k105 p25 hu
   let p27:=nn (fun hu=>k39 p11 p26 hu)
   let p28:=fun hu=>k145 p21 hu
   let p29:=fun hu=>k399 hu p27 p26 p28
   let p30:=nn (fun hu=>k28 hu p29 p28)
   let p31:=fun hu=>k236 p30 hu
   let p32:=fun hu=>k239 p30 hu
   let p33:=fun hu=>k392 hu
   let p34:=nn (fun hu=>k60 p32 hu p33)
   let p35:=fun hu=>k294 hu p34
   let p36:=fun hu=>k269 p27 hu
   let p37:=nn (fun hu=>k52 hu p35 p36)
   let p38:=fun hu=>k290 p37 hu
   let p39:=fun hu=>k193 hu p30
   let p40:=fun hu=>k230 p30 hu
   let p41:=fun hu=>k400 hu p38 p40 p39 p36 p28
   let p42:=fun hu=>k181 hu p37
   let p43:=fun hu=>k203 hu p34
   let p44:=nn (fun hu=>k401 hu p41 p42 p43 p40)
   let p45:=fun hu=>k173 p44 hu
   let p46:=nn (fun hu=>k20 p39 p45 hu)
   let p47:=fun hu=>k198 p46 hu
   let p48:=nn (fun hu=>k54 p38 hu p47)
   let p49:=fun hu=>k124 hu p48
   let p50:=fun hu=>k119 hu p27
   let p51:=nn (fun hu=>k9 hu p49 p50)
   let p52:=fun hu=>k114 p51 hu
   let p53:=fun hu=>k221 hu p30
   let p54:=fun hu=>k228 hu p48
   let p55:=nn (fun hu=>k27 p53 p54 hu)
   let p56:=fun hu=>k226 p55 hu
   let p57:=nn (fun hu=>k37 p52 hu p56)
   let p58:=fun hu=>k263 p57 hu
   let p59:=nn (fun hu=>k50 p31 p58 hu)
   let p60:=fun hu=>k286 hu p59
   let p61:=fun hu=>k233 p30 hu
   let p62:=fun hu=>k354 hu p56 p49 p61
   let p63:=fun hu=>k147 hu p30
   let p64:=fun hu=>k93 hu p30
   let p65:=fun hu=>k75 hu p30
   let p66:=nn (fun hu=>k402 hu p60 p62 p41 p63 p64 p65)
   let p67:=fun hu=>k217 p66 hu
   let p68:=nn (fun hu=>k56 hu p67 p41)
   let p69:=fun hu=>k199 hu p68
   let p70:=fun hu=>k190 hu p30
   let p71:=fun hu=>k188 hu p66
   let p72:=nn (fun hu=>k19 p70 p71 hu)
   let p73:=fun hu=>k186 p72 hu
   k21 p69 p43 p73
  have k405:c 27 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k330 a0 hu)
   k404 p0
  have k406:c 50 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k377 hu a0)
   k404 p0
  have k407:c 11 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k386 a0 hu)
   k404 p0
  have k408:c 23 = 1 → c 26 = 0 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k217 a0 hu
   let p1:=nn (fun hu=>k56 hu p0 a2)
   let p2:=fun hu=>k199 hu p1
   let p3:=fun hu=>k239 a1 hu
   let p4:=fun hu=>k392 hu
   let p5:=nn (fun hu=>k60 p3 hu p4)
   let p6:=fun hu=>k203 hu p5
   let p7:=fun hu=>k190 hu a1
   let p8:=fun hu=>k188 hu a0
   let p9:=nn (fun hu=>k19 p7 p8 hu)
   let p10:=fun hu=>k186 p9 hu
   k21 p2 p6 p10
  have k409:c 26 = 0 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k221 hu a0
   let p1:=fun hu=>k239 a0 hu
   let p2:=fun hu=>k392 hu
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k294 hu p3
   let p5:=nn (fun hu=>k52 hu p4 a1)
   let p6:=fun hu=>k290 p5 hu
   let p7:=fun hu=>k193 hu a0
   let p8:=fun hu=>k181 hu p5
   let p9:=fun hu=>k203 hu p3
   let p10:=fun hu=>k230 a0 hu
   let p11:=nn (fun hu=>k401 hu a2 p8 p9 p10)
   let p12:=fun hu=>k173 p11 hu
   let p13:=nn (fun hu=>k20 p7 p12 hu)
   let p14:=fun hu=>k198 p13 hu
   let p15:=nn (fun hu=>k54 p6 hu p14)
   let p16:=fun hu=>k228 hu p15
   let p17:=nn (fun hu=>k27 p0 p16 hu)
   let p18:=fun hu=>k226 p17 hu
   let p19:=fun hu=>k124 hu p15
   let p20:=fun hu=>k233 a0 hu
   let p21:=fun hu=>k354 hu p18 p19 p20
   let p22:=fun hu=>k408 hu a0 a2
   let p23:=fun hu=>k147 hu a0
   let p24:=fun hu=>k93 hu a0
   let p25:=fun hu=>k75 hu a0
   let p26:=nn (fun hu=>k402 p22 hu p21 a2 p23 p24 p25)
   let p27:=fun hu=>k69 hu p26
   let p28:=nn (fun hu=>k2 hu p21 p27)
   let p29:=fun hu=>k64 p28 hu
   let p30:=fun hu=>k236 a0 hu
   let p31:=fun hu=>k286 p26 hu
   let p32:=nn (fun hu=>k50 p30 hu p31)
   let p33:=fun hu=>k263 hu p32
   k37 p29 p33 p18
  have k410:c 50 = 2 → c 42 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k313 hu
   let p1:=fun hu=>k297 a0 hu
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k279 hu p2
   let p4:=fun hu=>k289 hu a0
   let p5:=nn (fun hu=>k47 a1 hu p4)
   let p6:=fun hu=>k277 hu p5
   k44 p3 p6 a2
  have k411:c 42 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k406 hu
   let p1:=fun hu=>k410 hu a0 a1
   let p2:=nn (fun hu=>k58 p0 hu p1)
   let p3:=fun hu=>k250 hu p2
   let p4:=fun hu=>k405 hu
   let p5:=nn (fun hu=>k30 hu p3 p4)
   let p6:=fun hu=>k242 p5 hu
   let p7:=fun hu=>k308 hu
   let p8:=fun hu=>k288 hu p2
   let p9:=nn (fun hu=>k47 a0 p8 hu)
   let p10:=fun hu=>k253 hu p9
   k31 p6 p7 p10
  have k412:c 40 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k341 hu a1 a0
   k411 p0 a0
  have k413:c 35 = 2 → False :=fun a0=>
   let p0:=fun hu=>k311 hu
   let p1:=fun hu=>k312 hu
   let p2:=fun hu=>k266 a0 hu
   let p3:=nn (fun hu=>k51 hu p1 p2)
   let p4:=fun hu=>k170 hu p3
   let p5:=nn (fun hu=>k412 hu p4)
   let p6:=fun hu=>k275 hu p5
   let p7:=nn (fun hu=>k43 hu p0 p6)
   let p8:=fun hu=>k107 hu p7
   let p9:=fun hu=>k169 hu p5
   let p10:=nn (fun hu=>k17 p4 hu p9)
   let p11:=fun hu=>k102 hu p10
   let p12:=fun hu=>k106 hu a0
   k6 p8 p11 p12
  have k414:c 35 ≠ 1 → c 7 ≠ 1 → c 25 ≠ 2 → c 34 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k413 hu
   let p1:=nn (fun hu=>k39 hu a0 p0)
   let p2:=fun hu=>k117 hu p1
   let p3:=nn (fun hu=>k9 p2 a1 hu)
   let p4:=nn (fun hu=>k363 p3 hu a0 a4)
   let p5:=fun hu=>k227 hu p4
   let p6:=fun hu=>k116 p3 hu
   let p7:=nn (fun hu=>k37 a3 hu p6)
   let p8:=fun hu=>k225 hu p7
   k27 p5 p8 a2
  have k415:c 26 = 2 → c 0 = 0 → c 43 ≠ 2 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k70 a1 hu
   let p1:=fun hu=>k235 a0 hu
   let p2:=nn (fun hu=>k49 p0 hu p1)
   let p3:=fun hu=>k121 hu p2
   let p4:=fun hu=>k223 hu a0
   let p5:=fun hu=>k64 a1 hu
   let p6:=nn (fun hu=>k414 hu p3 p4 p5 a3)
   let p7:=fun hu=>k268 p6 hu
   let p8:=nn (fun hu=>k52 hu p7 a3)
   let p9:=fun hu=>k181 hu p8
   let p10:=fun hu=>k293 p8 hu
   let p11:=fun hu=>k241 a0 hu
   let p12:=nn (fun hu=>k60 p10 hu p11)
   let p13:=fun hu=>k203 hu p12
   let p14:=fun hu=>k61 a1 hu
   let p15:=fun hu=>k77 hu a0
   let p16:=nn (fun hu=>k3 p14 hu p15)
   let p17:=fun hu=>k79 p16 hu
   let p18:=nn (fun hu=>k48 hu p17 a2)
   let p19:=fun hu=>k150 hu p18
   let p20:=fun hu=>k149 hu a0
   let p21:=nn (fun hu=>k16 p19 hu p20)
   let p22:=fun hu=>k154 p21 hu
   let p23:=nn (fun hu=>k56 hu p22 a4)
   let p24:=fun hu=>k254 hu p23
   let p25:=nn (fun hu=>k401 hu a4 p9 p13 p24)
   let p26:=fun hu=>k232 a0 hu
   let p27:=nn (fun hu=>k33 p24 hu p26)
   k179 p25 p27
  have k416:c 0 = 0 → c 43 ≠ 2 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k64 a0 hu
   let p1:=fun hu=>k409 hu a2 a3
   let p2:=fun hu=>k415 hu a0 a1 a2 a3
   let p3:=nn (fun hu=>k28 p1 hu p2)
   let p4:=nn (fun hu=>k397 hu a3 p3 a2)
   let p5:=fun hu=>k123 hu p4
   let p6:=fun hu=>k70 a0 hu
   let p7:=fun hu=>k234 p3 hu
   let p8:=nn (fun hu=>k49 p6 p7 hu)
   let p9:=fun hu=>k122 hu p8
   let p10:=nn (fun hu=>k9 p5 hu p9)
   let p11:=fun hu=>k115 p10 hu
   let p12:=fun hu=>k227 hu p4
   let p13:=fun hu=>k222 hu p3
   let p14:=nn (fun hu=>k27 p12 p13 hu)
   let p15:=fun hu=>k226 p14 hu
   k37 p0 p11 p15
  have k417:c 26 = 1 → c 25 ≠ 2 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k27 hu p0 a1)
   let p2:=nn (fun hu=>k397 hu a3 a0 a2)
   k227 p1 p2
  have k418:c 26 = 2 → c 47 = 1 → c 2 ≠ 1 → c 43 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k77 hu a0
   let p1:=nn (fun hu=>k3 hu a2 p0)
   let p2:=fun hu=>k78 p1 hu
   let p3:=nn (fun hu=>k48 p2 hu a3)
   let p4:=fun hu=>k151 hu p3
   let p5:=fun hu=>k149 hu a0
   let p6:=nn (fun hu=>k16 hu p4 p5)
   let p7:=fun hu=>k153 p6 hu
   let p8:=nn (fun hu=>k56 p7 hu a4)
   let p9:=fun hu=>k255 hu p8
   let p10:=fun hu=>k232 a0 hu
   let p11:=nn (fun hu=>k33 hu p9 p10)
   let p12:=fun hu=>k178 hu p11
   let p13:=fun hu=>k182 hu a1
   let p14:=fun hu=>k294 a1 hu
   let p15:=fun hu=>k241 a0 hu
   let p16:=nn (fun hu=>k60 hu p14 p15)
   let p17:=fun hu=>k202 hu p16
   let p18:=fun hu=>k200 hu p8
   let p19:=nn (fun hu=>k21 p17 p18 hu)
   let p20:=fun hu=>k177 hu p19
   k18 p12 p13 p20
  have k419:c 26 = 1 → c 41 = 2 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k46 hu a1
   let p1:=fun hu=>k69 hu a1
   let p2:=fun hu=>k237 a0 hu
   let p3:=fun hu=>k396 hu p0 p1 p2
   let p4:=fun hu=>k283 a1 hu
   let p5:=fun hu=>k416 hu p4 a2 a3
   let p6:=nn (fun hu=>k2 p5 hu p1)
   let p7:=fun hu=>k65 p6 hu
   let p8:=nn (fun hu=>k417 a0 hu a2 a3)
   let p9:=fun hu=>k226 p8 hu
   k37 p3 p7 p9
  have k420:c 41 = 2 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k283 a0 hu
   let p1:=fun hu=>k416 hu p0 a1 a2
   let p2:=fun hu=>k69 hu a0
   let p3:=nn (fun hu=>k2 p1 hu p2)
   let p4:=fun hu=>k65 p3 hu
   let p5:=fun hu=>k71 p3 hu
   let p6:=fun hu=>k409 hu a1 a2
   let p7:=fun hu=>k419 hu a0 a1 a2
   let p8:=nn (fun hu=>k28 p6 p7 hu)
   let p9:=fun hu=>k235 p8 hu
   let p10:=nn (fun hu=>k49 hu p5 p9)
   let p11:=fun hu=>k120 hu p10
   let p12:=fun hu=>k62 p3 hu
   let p13:=fun hu=>k418 p8 hu p12 p0 a2
   let p14:=nn (fun hu=>k52 hu p13 a1)
   let p15:=fun hu=>k267 hu p14
   let p16:=fun hu=>k413 hu
   let p17:=nn (fun hu=>k39 p15 hu p16)
   let p18:=fun hu=>k118 hu p17
   let p19:=nn (fun hu=>k9 p11 p18 hu)
   let p20:=fun hu=>k116 p19 hu
   let p21:=nn (fun hu=>k37 hu p4 p20)
   let p22:=fun hu=>k224 hu p21
   let p23:=fun hu=>k290 p14 hu
   let p24:=fun hu=>k125 p19 hu
   let p25:=nn (fun hu=>k54 p23 hu p24)
   let p26:=fun hu=>k228 hu p25
   let p27:=fun hu=>k223 hu p8
   k27 p22 p26 p27
  have k421:c 47 = 0 → c 48 ≠ 1 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k267 hu a0
   let p1:=fun hu=>k413 hu
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k290 a0 hu
   let p5:=nn (fun hu=>k54 p4 a1 hu)
   let p6:=fun hu=>k125 hu p5
   k9 a2 p3 p6
  have k422:c 23 = 0 → c 47 = 1 → c 26 = 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k216 a0 hu
   let p1:=nn (fun hu=>k56 p0 hu a3)
   let p2:=fun hu=>k255 hu p1
   let p3:=fun hu=>k232 a2 hu
   let p4:=nn (fun hu=>k33 hu p2 p3)
   let p5:=fun hu=>k178 hu p4
   let p6:=fun hu=>k182 hu a1
   let p7:=fun hu=>k294 a1 hu
   let p8:=fun hu=>k241 a2 hu
   let p9:=nn (fun hu=>k60 hu p7 p8)
   let p10:=fun hu=>k202 hu p9
   let p11:=fun hu=>k187 hu a0
   let p12:=fun hu=>k192 hu a2
   let p13:=nn (fun hu=>k19 p11 hu p12)
   let p14:=fun hu=>k185 p13 hu
   let p15:=nn (fun hu=>k21 p10 p14 hu)
   let p16:=fun hu=>k177 hu p15
   k18 p5 p6 p16
  have k423:c 34 = 0 → c 26 = 2 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 hu a0
   let p1:=fun hu=>k223 hu a1
   let p2:=nn (fun hu=>k27 p0 hu p1)
   let p3:=fun hu=>k228 p2 hu
   let p4:=fun hu=>k114 hu a0
   let p5:=fun hu=>k421 hu p3 p4
   let p6:=nn (fun hu=>k52 p5 hu a2)
   let p7:=fun hu=>k422 hu p6 a1 a3
   let p8:=fun hu=>k262 a0 hu
   let p9:=fun hu=>k238 a1 hu
   let p10:=nn (fun hu=>k50 p8 hu p9)
   let p11:=fun hu=>k285 hu p10
   let p12:=fun hu=>k420 hu a2 a3
   let p13:=nn (fun hu=>k45 hu p11 p12)
   let p14:=fun hu=>k96 hu p13
   let p15:=fun hu=>k95 hu a1
   let p16:=nn (fun hu=>k5 p14 hu p15)
   let p17:=fun hu=>k91 p16 hu
   let p18:=nn (fun hu=>k25 p7 p17 hu)
   let p19:=fun hu=>k215 p18 hu
   let p20:=nn (fun hu=>k418 a1 p6 hu p19 a3)
   let p21:=fun hu=>k281 p13 hu
   let p22:=nn (fun hu=>k48 p21 hu p19)
   k79 p20 p22
  have k424:c 30 ≠ 0 → c 47 = 0 → c 30 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k33 a0 hu a2)
   let p1:=fun hu=>k179 hu p0
   let p2:=fun hu=>k181 hu a1
   let p3:=nn (fun hu=>k401 p1 a3 p2 hu a0)
   let p4:=fun hu=>k293 a1 hu
   let p5:=fun hu=>k392 hu
   let p6:=nn (fun hu=>k60 p4 hu p5)
   k203 p3 p6
  have k425:c 34 = 1 → c 26 = 2 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k115 hu a0
   let p1:=fun hu=>k223 hu a1
   let p2:=fun hu=>k38 hu a0
   let p3:=nn (fun hu=>k414 hu p0 p1 p2 a2)
   let p4:=fun hu=>k268 p3 hu
   let p5:=nn (fun hu=>k52 hu p4 a2)
   let p6:=fun hu=>k232 a1 hu
   let p7:=nn (fun hu=>k424 hu p5 p6 a3)
   let p8:=fun hu=>k254 p7 hu
   let p9:=nn (fun hu=>k56 p8 hu a3)
   let p10:=fun hu=>k154 hu p9
   let p11:=fun hu=>k149 hu a1
   let p12:=nn (fun hu=>k16 hu p10 p11)
   let p13:=fun hu=>k150 p12 hu
   let p14:=fun hu=>k263 a0 hu
   let p15:=fun hu=>k238 a1 hu
   let p16:=nn (fun hu=>k50 hu p14 p15)
   let p17:=fun hu=>k284 hu p16
   let p18:=fun hu=>k420 hu a2 a3
   let p19:=nn (fun hu=>k45 p17 hu p18)
   let p20:=fun hu=>k282 p19 hu
   let p21:=fun hu=>k97 hu p19
   let p22:=fun hu=>k95 hu a1
   let p23:=nn (fun hu=>k5 hu p21 p22)
   let p24:=fun hu=>k90 p23 hu
   let p25:=fun hu=>k217 hu p9
   let p26:=nn (fun hu=>k25 p24 p25 hu)
   let p27:=fun hu=>k215 p26 hu
   k48 p13 p20 p27
  have k426:c 47 = 0 → c 26 = 2 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k267 hu a0
   let p1:=fun hu=>k413 hu
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k423 hu a1 a2 a3
   let p5:=fun hu=>k425 hu a1 a2 a3
   let p6:=nn (fun hu=>k37 p4 p5 hu)
   let p7:=fun hu=>k116 hu p6
   let p8:=nn (fun hu=>k9 hu p3 p7)
   let p9:=fun hu=>k120 p8 hu
   let p10:=fun hu=>k235 a1 hu
   let p11:=nn (fun hu=>k49 p9 hu p10)
   let p12:=fun hu=>k71 hu p11
   let p13:=fun hu=>k66 hu p6
   let p14:=nn (fun hu=>k2 hu p12 p13)
   let p15:=fun hu=>k67 p14 hu
   let p16:=fun hu=>k420 hu a2 a3
   let p17:=nn (fun hu=>k45 p15 hu p16)
   let p18:=fun hu=>k97 hu p17
   let p19:=fun hu=>k95 hu a1
   let p20:=nn (fun hu=>k5 hu p18 p19)
   let p21:=fun hu=>k232 a1 hu
   let p22:=nn (fun hu=>k424 hu a0 p21 a3)
   let p23:=fun hu=>k254 p22 hu
   let p24:=nn (fun hu=>k56 p23 hu a3)
   let p25:=fun hu=>k217 hu p24
   let p26:=nn (fun hu=>k416 p14 hu a2 a3)
   let p27:=fun hu=>k215 hu p26
   let p28:=nn (fun hu=>k25 hu p25 p27)
   k90 p20 p28
  have k427:c 26 = 2 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k426 hu a0 a1 a2
   let p1:=nn (fun hu=>k52 p0 hu a1)
   let p2:=fun hu=>k268 hu p1
   let p3:=fun hu=>k223 hu a0
   let p4:=fun hu=>k423 hu a0 a1 a2
   let p5:=nn (fun hu=>k414 p2 hu p3 p4 a1)
   let p6:=fun hu=>k121 p5 hu
   let p7:=fun hu=>k235 a0 hu
   let p8:=nn (fun hu=>k49 hu p6 p7)
   let p9:=fun hu=>k70 hu p8
   let p10:=fun hu=>k425 hu a0 a1 a2
   let p11:=nn (fun hu=>k37 p4 p10 hu)
   let p12:=fun hu=>k66 hu p11
   let p13:=nn (fun hu=>k2 p9 hu p12)
   let p14:=fun hu=>k68 p13 hu
   let p15:=fun hu=>k420 hu a1 a2
   let p16:=nn (fun hu=>k45 hu p14 p15)
   let p17:=fun hu=>k96 hu p16
   let p18:=fun hu=>k95 hu a0
   let p19:=nn (fun hu=>k5 p17 hu p18)
   let p20:=fun hu=>k422 hu p1 a0 a2
   let p21:=fun hu=>k62 p13 hu
   let p22:=nn (fun hu=>k418 a0 p1 p21 hu a2)
   let p23:=fun hu=>k215 hu p22
   let p24:=nn (fun hu=>k25 p20 hu p23)
   k91 p19 p24
  have k428:c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k409 hu a0 a1
   let p1:=fun hu=>k427 hu a0 a1
   let p2:=nn (fun hu=>k28 p0 hu p1)
   let p3:=fun hu=>k395 hu a1 p2
   let p4:=fun hu=>k420 hu a0 a1
   let p5:=nn (fun hu=>k45 p3 hu p4)
   let p6:=fun hu=>k68 hu p5
   let p7:=nn (fun hu=>k397 hu a1 p2 a0)
   let p8:=fun hu=>k290 hu p7
   let p9:=nn (fun hu=>k52 p8 hu a0)
   let p10:=fun hu=>k268 hu p9
   let p11:=fun hu=>k393 hu p2 a0 p10
   let p12:=nn (fun hu=>k2 hu p6 p11)
   let p13:=fun hu=>k61 p12 hu
   let p14:=fun hu=>k76 hu p2
   let p15:=nn (fun hu=>k3 p13 p14 hu)
   let p16:=nn (fun hu=>k416 p12 hu a0 a1)
   k80 p15 p16
  have k429:c 26 = 1 → c 43 = 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k148 hu a0
   let p1:=fun hu=>k152 hu a1
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k215 hu a1
   let p4:=fun hu=>k394 hu p3 a0
   let p5:=nn (fun hu=>k56 hu p4 a2)
   k153 p2 p5
  have k430:c 43 = 2 → c 41 ≠ 2 → c 26 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k429 hu a0 a3
   let p1:=nn (fun hu=>k28 hu p0 a2)
   let p2:=fun hu=>k408 hu p1 a3
   let p3:=fun hu=>k75 hu p1
   let p4:=fun hu=>k80 hu a0
   let p5:=nn (fun hu=>k3 p3 hu p4)
   let p6:=fun hu=>k62 hu p5
   let p7:=fun hu=>k147 hu p1
   let p8:=fun hu=>k93 hu p1
   k402 p2 a1 p6 a3 p7 p8 p3
  have k431:c 26 = 0 → c 43 ≠ 2 → c 41 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k221 hu a0
   let p1:=fun hu=>k408 hu a0 a3
   let p2:=fun hu=>k93 hu a0
   let p3:=fun hu=>k75 hu a0
   let p4:=nn (fun hu=>k355 a2 hu a1 p1 p2 p3)
   let p5:=fun hu=>k306 hu
   let p6:=fun hu=>k298 hu
   let p7:=fun hu=>k143 hu a0
   let p8:=fun hu=>k407 hu
   let p9:=nn (fun hu=>k14 p7 hu p8)
   let p10:=fun hu=>k141 p9 hu
   let p11:=nn (fun hu=>k23 p6 p10 hu)
   let p12:=fun hu=>k209 p11 hu
   let p13:=nn (fun hu=>k24 hu p5 p12)
   let p14:=fun hu=>k212 p13 hu
   let p15:=fun hu=>k413 hu
   let p16:=nn (fun hu=>k39 p14 hu p15)
   let p17:=fun hu=>k118 hu p16
   let p18:=fun hu=>k233 a0 hu
   let p19:=nn (fun hu=>k354 p4 hu p17 p18)
   let p20:=fun hu=>k226 hu p19
   let p21:=nn (fun hu=>k27 p0 hu p20)
   let p22:=fun hu=>k71 p4 hu
   let p23:=nn (fun hu=>k49 p18 p22 hu)
   let p24:=fun hu=>k122 hu p23
   let p25:=nn (fun hu=>k9 hu p17 p24)
   let p26:=fun hu=>k123 p25 hu
   let p27:=nn (fun hu=>k428 hu a3)
   let p28:=fun hu=>k292 p27 hu
   let p29:=nn (fun hu=>k54 p26 hu p28)
   k228 p21 p29
  have k432:c 5 = 0 → False :=fun a0=>
   let p0:=fun hu=>k107 a0 hu
   let p1:=fun hu=>k311 hu
   let p2:=nn (fun hu=>k43 p0 p1 hu)
   let p3:=fun hu=>k101 a0 hu
   let p4:=nn (fun hu=>k412 hu p3)
   k275 p2 p4
  have k433:c 41 = 1 → c 7 ≠ 0 → c 41 ≠ 0 → c 45 ≠ 1 → c 44 ≠ 1 → c 25 ≠ 1 → c 2 ≠ 1 → c 43 ≠ 2 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k68 hu a0
   let p1:=fun hu=>k282 a0 hu
   let p2:=nn (fun hu=>k48 hu p1 a7)
   let p3:=fun hu=>k78 hu p2
   let p4:=nn (fun hu=>k3 p3 a6 hu)
   let p5:=fun hu=>k63 hu p4
   let p6:=nn (fun hu=>k2 hu p0 p5)
   let p7:=fun hu=>k70 p6 hu
   let p8:=nn (fun hu=>k49 p7 a4 hu)
   let p9:=fun hu=>k122 hu p8
   let p10:=nn (fun hu=>k9 a1 hu p9)
   let p11:=fun hu=>k124 p10 hu
   let p12:=nn (fun hu=>k54 hu p11 a8)
   let p13:=fun hu=>k227 hu p12
   let p14:=fun hu=>k396 hu a2 p5 a3
   let p15:=fun hu=>k115 p10 hu
   let p16:=nn (fun hu=>k37 p14 p15 hu)
   let p17:=fun hu=>k226 hu p16
   k27 p13 a5 p17
  have k434:c 7 = 1 → c 34 ≠ 0 → c 25 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k124 a0 hu
   let p1:=nn (fun hu=>k54 hu p0 a3)
   let p2:=fun hu=>k227 hu p1
   let p3:=fun hu=>k115 a0 hu
   let p4:=nn (fun hu=>k37 a1 p3 hu)
   let p5:=fun hu=>k226 hu p4
   k27 p2 a2 p5
  have k435:c 7 ≠ 0 → c 41 ≠ 0 → c 48 ≠ 2 → c 45 ≠ 1 → c 44 ≠ 1 → c 25 ≠ 1 → c 2 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k433 hu a0 a1 a3 a4 a5 a6 a7 a2
   let p1:=nn (fun hu=>k45 a1 p0 hu)
   let p2:=fun hu=>k69 hu p1
   let p3:=fun hu=>k396 hu a1 p2 a3
   let p4:=fun hu=>k434 hu p3 a5 a2
   let p5:=nn (fun hu=>k9 a0 p4 hu)
   let p6:=fun hu=>k122 p5 hu
   let p7:=nn (fun hu=>k49 hu a4 p6)
   let p8:=fun hu=>k70 hu p7
   let p9:=fun hu=>k116 p5 hu
   let p10:=nn (fun hu=>k37 p3 hu p9)
   let p11:=fun hu=>k65 hu p10
   k2 p8 p11 p2
  have k436:c 26 = 1 → c 43 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k432 hu
   let p1:=fun hu=>k144 hu a0
   let p2:=fun hu=>k407 hu
   let p3:=nn (fun hu=>k14 hu p1 p2)
   let p4:=fun hu=>k139 p3 hu
   let p5:=fun hu=>k304 hu
   let p6:=nn (fun hu=>k15 p4 p5 hu)
   let p7:=fun hu=>k100 hu p6
   let p8:=nn (fun hu=>k6 p0 hu p7)
   let p9:=fun hu=>k395 hu a2 a0
   let p10:=nn (fun hu=>k428 hu a2)
   let p11:=fun hu=>k292 p10 hu
   let p12:=fun hu=>k237 a0 hu
   let p13:=fun hu=>k234 a0 hu
   let p14:=fun hu=>k222 hu a0
   let p15:=fun hu=>k76 hu a0
   let p16:=nn (fun hu=>k435 hu p9 p11 p12 p13 p14 p15 a1)
   let p17:=fun hu=>k117 p16 hu
   let p18:=fun hu=>k413 hu
   let p19:=nn (fun hu=>k39 p17 hu p18)
   k105 p8 p19
  have k437:c 34 ≠ 2 → c 7 ≠ 1 → c 34 ≠ 1 → c 0 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k37 hu a2 a0)
   let p1:=fun hu=>k64 hu p0
   let p2:=fun hu=>k354 hu a0 a1 a4
   k2 p1 p2 a3
  have k438:c 43 ≠ 2 → c 26 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k306 hu
   let p1:=fun hu=>k298 hu
   let p2:=fun hu=>k436 hu a0 a2
   let p3:=nn (fun hu=>k28 hu p2 a1)
   let p4:=fun hu=>k143 hu p3
   let p5:=fun hu=>k407 hu
   let p6:=nn (fun hu=>k14 p4 hu p5)
   let p7:=fun hu=>k141 p6 hu
   let p8:=nn (fun hu=>k23 p1 p7 hu)
   let p9:=fun hu=>k209 p8 hu
   let p10:=nn (fun hu=>k24 hu p0 p9)
   let p11:=fun hu=>k212 p10 hu
   let p12:=fun hu=>k413 hu
   let p13:=nn (fun hu=>k39 p11 hu p12)
   let p14:=fun hu=>k118 hu p13
   let p15:=fun hu=>k236 p3 hu
   let p16:=nn (fun hu=>k431 p3 a0 hu a2)
   let p17:=fun hu=>k286 p16 hu
   let p18:=nn (fun hu=>k50 p15 hu p17)
   let p19:=fun hu=>k263 hu p18
   let p20:=fun hu=>k69 hu p16
   let p21:=fun hu=>k233 p3 hu
   let p22:=nn (fun hu=>k437 hu p14 p19 p20 p21)
   let p23:=fun hu=>k116 hu p22
   let p24:=nn (fun hu=>k9 hu p14 p23)
   let p25:=fun hu=>k123 p24 hu
   let p26:=fun hu=>k221 hu p3
   let p27:=fun hu=>k226 hu p22
   let p28:=nn (fun hu=>k27 p26 hu p27)
   let p29:=fun hu=>k228 p28 hu
   let p30:=nn (fun hu=>k428 hu a2)
   let p31:=fun hu=>k292 p30 hu
   k54 p25 p29 p31
  have k439:c 26 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k438 hu a0 a1)
   let p1:=fun hu=>k283 hu p0
   k430 p0 p1 a0 a1
  have k440:c 45 = 1 → c 23 ≠ 2 → c 41 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k285 hu a0
   let p1:=nn (fun hu=>k45 hu p0 a2)
   let p2:=fun hu=>k96 hu p1
   let p3:=nn (fun hu=>k439 hu a3)
   let p4:=fun hu=>k95 hu p3
   let p5:=nn (fun hu=>k5 p2 hu p4)
   let p6:=fun hu=>k91 p5 hu
   let p7:=nn (fun hu=>k25 hu p6 a1)
   let p8:=fun hu=>k216 p7 hu
   let p9:=nn (fun hu=>k56 p8 hu a3)
   let p10:=fun hu=>k255 hu p9
   let p11:=fun hu=>k232 p3 hu
   let p12:=nn (fun hu=>k33 hu p10 p11)
   let p13:=fun hu=>k178 hu p12
   let p14:=nn (fun hu=>k428 hu a3)
   let p15:=fun hu=>k183 hu p14
   let p16:=nn (fun hu=>k18 p13 hu p15)
   let p17:=fun hu=>k173 p16 hu
   let p18:=fun hu=>k195 hu p3
   let p19:=nn (fun hu=>k20 hu p17 p18)
   let p20:=fun hu=>k196 p19 hu
   let p21:=fun hu=>k292 p14 hu
   let p22:=nn (fun hu=>k54 p20 hu p21)
   let p23:=fun hu=>k124 hu p22
   let p24:=fun hu=>k228 hu p22
   let p25:=fun hu=>k223 hu p3
   let p26:=nn (fun hu=>k27 hu p24 p25)
   let p27:=fun hu=>k224 p26 hu
   let p28:=fun hu=>k263 hu a0
   let p29:=nn (fun hu=>k37 p27 p28 hu)
   let p30:=fun hu=>k116 hu p29
   let p31:=nn (fun hu=>k9 hu p23 p30)
   let p32:=fun hu=>k120 p31 hu
   let p33:=fun hu=>k67 hu p1
   let p34:=fun hu=>k66 hu p29
   let p35:=nn (fun hu=>k2 p33 hu p34)
   let p36:=fun hu=>k71 p35 hu
   let p37:=fun hu=>k235 p3 hu
   k49 p32 p36 p37
  have k441:c 23 ≠ 2 → c 41 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k440 hu a0 a1 a2
   let p1:=nn (fun hu=>k439 hu a2)
   let p2:=fun hu=>k238 p1 hu
   let p3:=nn (fun hu=>k50 hu p0 p2)
   let p4:=fun hu=>k284 hu p3
   let p5:=nn (fun hu=>k45 p4 hu a1)
   let p6:=fun hu=>k68 hu p5
   let p7:=fun hu=>k262 hu p3
   let p8:=fun hu=>k97 hu p5
   let p9:=fun hu=>k95 hu p1
   let p10:=nn (fun hu=>k5 hu p8 p9)
   let p11:=fun hu=>k90 p10 hu
   let p12:=nn (fun hu=>k25 p11 hu a0)
   let p13:=fun hu=>k217 p12 hu
   let p14:=nn (fun hu=>k56 hu p13 a2)
   let p15:=fun hu=>k254 hu p14
   let p16:=fun hu=>k232 p1 hu
   let p17:=nn (fun hu=>k33 p15 hu p16)
   let p18:=fun hu=>k179 hu p17
   let p19:=nn (fun hu=>k428 hu a2)
   let p20:=fun hu=>k183 hu p19
   let p21:=nn (fun hu=>k18 hu p18 p20)
   let p22:=fun hu=>k172 p21 hu
   let p23:=fun hu=>k195 hu p1
   let p24:=nn (fun hu=>k20 p22 hu p23)
   let p25:=fun hu=>k197 p24 hu
   let p26:=fun hu=>k292 p19 hu
   let p27:=nn (fun hu=>k54 hu p25 p26)
   let p28:=fun hu=>k227 hu p27
   let p29:=fun hu=>k223 hu p1
   let p30:=nn (fun hu=>k27 p28 hu p29)
   let p31:=fun hu=>k225 p30 hu
   let p32:=nn (fun hu=>k37 p7 p31 hu)
   let p33:=fun hu=>k66 hu p32
   let p34:=nn (fun hu=>k2 hu p6 p33)
   let p35:=fun hu=>k70 p34 hu
   let p36:=fun hu=>k123 hu p27
   let p37:=fun hu=>k116 hu p32
   let p38:=nn (fun hu=>k9 p36 hu p37)
   let p39:=fun hu=>k121 p38 hu
   let p40:=fun hu=>k235 p1 hu
   k49 p35 p39 p40
  have k442:c 45 = 0 → c 41 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k284 hu a0
   let p1:=nn (fun hu=>k45 p0 hu a1)
   let p2:=fun hu=>k68 hu p1
   let p3:=fun hu=>k262 hu a0
   let p4:=fun hu=>k282 p1 hu
   let p5:=nn (fun hu=>k441 hu a1 a2)
   let p6:=fun hu=>k215 p5 hu
   let p7:=nn (fun hu=>k48 hu p4 p6)
   let p8:=fun hu=>k150 hu p7
   let p9:=nn (fun hu=>k439 hu a2)
   let p10:=fun hu=>k149 hu p9
   let p11:=nn (fun hu=>k16 p8 hu p10)
   let p12:=fun hu=>k154 p11 hu
   let p13:=nn (fun hu=>k56 hu p12 a2)
   let p14:=fun hu=>k254 hu p13
   let p15:=fun hu=>k232 p9 hu
   let p16:=nn (fun hu=>k33 p14 hu p15)
   let p17:=fun hu=>k179 hu p16
   let p18:=nn (fun hu=>k428 hu a2)
   let p19:=fun hu=>k183 hu p18
   let p20:=nn (fun hu=>k18 hu p17 p19)
   let p21:=fun hu=>k172 p20 hu
   let p22:=fun hu=>k195 hu p9
   let p23:=nn (fun hu=>k20 p21 hu p22)
   let p24:=fun hu=>k197 p23 hu
   let p25:=fun hu=>k292 p18 hu
   let p26:=nn (fun hu=>k54 hu p24 p25)
   let p27:=fun hu=>k227 hu p26
   let p28:=fun hu=>k223 hu p9
   let p29:=nn (fun hu=>k27 p27 hu p28)
   let p30:=fun hu=>k225 p29 hu
   let p31:=nn (fun hu=>k37 p3 p30 hu)
   let p32:=fun hu=>k66 hu p31
   let p33:=nn (fun hu=>k2 hu p2 p32)
   let p34:=fun hu=>k70 p33 hu
   let p35:=fun hu=>k123 hu p26
   let p36:=fun hu=>k116 hu p31
   let p37:=nn (fun hu=>k9 p35 hu p36)
   let p38:=fun hu=>k121 p37 hu
   let p39:=fun hu=>k235 p9 hu
   k49 p34 p38 p39
  have k443:c 41 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k442 hu a0 a1
   let p1:=nn (fun hu=>k439 hu a1)
   let p2:=fun hu=>k238 p1 hu
   let p3:=nn (fun hu=>k50 p0 hu p2)
   let p4:=fun hu=>k285 hu p3
   let p5:=nn (fun hu=>k45 hu p4 a0)
   let p6:=fun hu=>k281 p5 hu
   let p7:=nn (fun hu=>k441 hu a0 a1)
   let p8:=fun hu=>k215 p7 hu
   let p9:=nn (fun hu=>k48 p6 hu p8)
   let p10:=fun hu=>k151 hu p9
   let p11:=fun hu=>k149 hu p1
   let p12:=nn (fun hu=>k16 hu p10 p11)
   let p13:=fun hu=>k153 p12 hu
   let p14:=nn (fun hu=>k56 p13 hu a1)
   let p15:=fun hu=>k255 hu p14
   let p16:=fun hu=>k232 p1 hu
   let p17:=nn (fun hu=>k33 hu p15 p16)
   let p18:=fun hu=>k178 hu p17
   let p19:=nn (fun hu=>k428 hu a1)
   let p20:=fun hu=>k183 hu p19
   let p21:=nn (fun hu=>k18 p18 hu p20)
   let p22:=fun hu=>k173 p21 hu
   let p23:=fun hu=>k195 hu p1
   let p24:=nn (fun hu=>k20 hu p22 p23)
   let p25:=fun hu=>k196 p24 hu
   let p26:=fun hu=>k292 p19 hu
   let p27:=nn (fun hu=>k54 p25 hu p26)
   let p28:=fun hu=>k124 hu p27
   let p29:=fun hu=>k228 hu p27
   let p30:=fun hu=>k223 hu p1
   let p31:=nn (fun hu=>k27 hu p29 p30)
   let p32:=fun hu=>k224 p31 hu
   let p33:=fun hu=>k263 hu p3
   let p34:=nn (fun hu=>k37 p32 p33 hu)
   let p35:=fun hu=>k116 hu p34
   let p36:=nn (fun hu=>k9 hu p28 p35)
   let p37:=fun hu=>k120 p36 hu
   let p38:=fun hu=>k67 hu p5
   let p39:=fun hu=>k66 hu p34
   let p40:=nn (fun hu=>k2 p38 hu p39)
   let p41:=fun hu=>k71 p40 hu
   let p42:=fun hu=>k235 p1 hu
   k49 p37 p41 p42
  have k444:c 7 = 0 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k120 a0 hu
   let p1:=nn (fun hu=>k439 hu a1)
   let p2:=fun hu=>k235 p1 hu
   let p3:=nn (fun hu=>k49 p0 hu p2)
   let p4:=fun hu=>k71 hu p3
   let p5:=nn (fun hu=>k443 hu a1)
   let p6:=fun hu=>k69 hu p5
   let p7:=nn (fun hu=>k2 hu p4 p6)
   let p8:=fun hu=>k61 p7 hu
   let p9:=fun hu=>k77 hu p1
   let p10:=nn (fun hu=>k3 p8 hu p9)
   let p11:=fun hu=>k79 p10 hu
   let p12:=fun hu=>k283 p5 hu
   let p13:=nn (fun hu=>k48 hu p11 p12)
   let p14:=fun hu=>k150 hu p13
   let p15:=fun hu=>k149 hu p1
   let p16:=nn (fun hu=>k16 p14 hu p15)
   let p17:=fun hu=>k123 a0 hu
   let p18:=nn (fun hu=>k428 hu a1)
   let p19:=fun hu=>k292 p18 hu
   let p20:=nn (fun hu=>k54 p17 hu p19)
   let p21:=fun hu=>k197 hu p20
   let p22:=fun hu=>k195 hu p1
   let p23:=nn (fun hu=>k20 hu p21 p22)
   let p24:=fun hu=>k172 hu p23
   let p25:=fun hu=>k183 hu p18
   let p26:=nn (fun hu=>k18 p24 hu p25)
   let p27:=fun hu=>k179 p26 hu
   let p28:=fun hu=>k232 p1 hu
   let p29:=nn (fun hu=>k33 hu p27 p28)
   let p30:=fun hu=>k254 p29 hu
   let p31:=nn (fun hu=>k56 p30 hu a1)
   k154 p16 p31
  have k445:c 34 = 0 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k224 hu a0
   let p1:=nn (fun hu=>k439 hu a1)
   let p2:=fun hu=>k223 hu p1
   let p3:=nn (fun hu=>k27 p0 hu p2)
   let p4:=fun hu=>k228 p3 hu
   let p5:=nn (fun hu=>k428 hu a1)
   let p6:=fun hu=>k292 p5 hu
   let p7:=nn (fun hu=>k54 hu p4 p6)
   let p8:=fun hu=>k196 hu p7
   let p9:=fun hu=>k195 hu p1
   let p10:=nn (fun hu=>k20 p8 hu p9)
   let p11:=fun hu=>k173 hu p10
   let p12:=fun hu=>k183 hu p5
   let p13:=nn (fun hu=>k18 hu p11 p12)
   let p14:=fun hu=>k178 p13 hu
   let p15:=fun hu=>k232 p1 hu
   let p16:=nn (fun hu=>k33 p14 hu p15)
   let p17:=fun hu=>k64 hu a0
   let p18:=nn (fun hu=>k443 hu a1)
   let p19:=fun hu=>k69 hu p18
   let p20:=nn (fun hu=>k2 p17 hu p19)
   let p21:=fun hu=>k62 p20 hu
   let p22:=fun hu=>k77 hu p1
   let p23:=nn (fun hu=>k3 hu p21 p22)
   let p24:=fun hu=>k78 p23 hu
   let p25:=fun hu=>k283 p18 hu
   let p26:=nn (fun hu=>k48 p24 hu p25)
   let p27:=fun hu=>k151 hu p26
   let p28:=fun hu=>k149 hu p1
   let p29:=nn (fun hu=>k16 hu p27 p28)
   let p30:=fun hu=>k153 p29 hu
   let p31:=nn (fun hu=>k56 p30 hu a1)
   k255 p16 p31
  have k446:c 7 = 1 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k121 a0 hu
   let p1:=nn (fun hu=>k439 hu a1)
   let p2:=fun hu=>k235 p1 hu
   let p3:=nn (fun hu=>k49 hu p0 p2)
   let p4:=fun hu=>k70 hu p3
   let p5:=fun hu=>k445 hu a1
   let p6:=fun hu=>k115 a0 hu
   let p7:=nn (fun hu=>k37 p5 p6 hu)
   let p8:=fun hu=>k66 hu p7
   let p9:=nn (fun hu=>k2 p4 hu p8)
   let p10:=fun hu=>k62 p9 hu
   let p11:=fun hu=>k77 hu p1
   let p12:=nn (fun hu=>k3 hu p10 p11)
   let p13:=fun hu=>k78 p12 hu
   let p14:=nn (fun hu=>k443 hu a1)
   let p15:=fun hu=>k283 p14 hu
   let p16:=nn (fun hu=>k48 p13 hu p15)
   let p17:=fun hu=>k151 hu p16
   let p18:=fun hu=>k149 hu p1
   let p19:=nn (fun hu=>k16 hu p17 p18)
   let p20:=fun hu=>k124 a0 hu
   let p21:=nn (fun hu=>k428 hu a1)
   let p22:=fun hu=>k292 p21 hu
   let p23:=nn (fun hu=>k54 hu p20 p22)
   let p24:=fun hu=>k196 hu p23
   let p25:=fun hu=>k195 hu p1
   let p26:=nn (fun hu=>k20 p24 hu p25)
   let p27:=fun hu=>k173 hu p26
   let p28:=fun hu=>k183 hu p21
   let p29:=nn (fun hu=>k18 hu p27 p28)
   let p30:=fun hu=>k178 p29 hu
   let p31:=fun hu=>k232 p1 hu
   let p32:=nn (fun hu=>k33 p30 hu p31)
   let p33:=fun hu=>k255 p32 hu
   let p34:=nn (fun hu=>k56 hu p33 a1)
   k153 p19 p34
  have k447:c 49 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k445 hu a0
   let p1:=fun hu=>k444 hu a0
   let p2:=fun hu=>k446 hu a0
   let p3:=nn (fun hu=>k9 p1 p2 hu)
   let p4:=fun hu=>k116 p3 hu
   let p5:=nn (fun hu=>k37 p0 hu p4)
   let p6:=fun hu=>k225 hu p5
   let p7:=nn (fun hu=>k439 hu a0)
   let p8:=fun hu=>k223 hu p7
   let p9:=nn (fun hu=>k27 hu p6 p8)
   let p10:=fun hu=>k227 p9 hu
   let p11:=fun hu=>k125 p3 hu
   let p12:=nn (fun hu=>k54 p10 hu p11)
   let p13:=fun hu=>k197 hu p12
   let p14:=fun hu=>k195 hu p7
   let p15:=nn (fun hu=>k20 hu p13 p14)
   let p16:=fun hu=>k172 hu p15
   let p17:=nn (fun hu=>k428 hu a0)
   let p18:=fun hu=>k183 hu p17
   let p19:=nn (fun hu=>k18 p16 hu p18)
   let p20:=fun hu=>k179 p19 hu
   let p21:=fun hu=>k232 p7 hu
   let p22:=nn (fun hu=>k33 hu p20 p21)
   let p23:=fun hu=>k65 hu p5
   let p24:=nn (fun hu=>k443 hu a0)
   let p25:=fun hu=>k69 hu p24
   let p26:=nn (fun hu=>k2 hu p23 p25)
   let p27:=fun hu=>k61 p26 hu
   let p28:=fun hu=>k77 hu p7
   let p29:=nn (fun hu=>k3 p27 hu p28)
   let p30:=fun hu=>k79 p29 hu
   let p31:=fun hu=>k283 p24 hu
   let p32:=nn (fun hu=>k48 hu p30 p31)
   let p33:=fun hu=>k150 hu p32
   let p34:=fun hu=>k149 hu p7
   let p35:=nn (fun hu=>k16 p33 hu p34)
   let p36:=fun hu=>k154 p35 hu
   let p37:=nn (fun hu=>k56 hu p36 a0)
   k254 p22 p37
  have k448:c 19 = 2 → False :=fun a0=>
   let p0:=fun hu=>k201 a0 hu
   k447 p0
  have k449:c 23 = 2 → False :=fun a0=>
   let p0:=fun hu=>k218 a0 hu
   k447 p0
  have k450:c 30 = 2 → False :=fun a0=>
   let p0:=fun hu=>k232 hu a0
   let p1:=fun hu=>k256 a0 hu
   k439 p0 p1
  have k451:c 19 = 0 → c 26 ≠ 0 → c 2 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k184 hu a0
   let p1:=fun hu=>k202 a0 hu
   let p2:=fun hu=>k392 hu
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k240 hu p3
   let p5:=nn (fun hu=>k28 a1 p4 hu)
   let p6:=fun hu=>k192 hu p5
   let p7:=nn (fun hu=>k19 p0 hu p6)
   let p8:=fun hu=>k188 p7 hu
   let p9:=fun hu=>k449 hu
   let p10:=nn (fun hu=>k25 hu p8 p9)
   let p11:=fun hu=>k77 hu p5
   let p12:=nn (fun hu=>k3 a2 hu p11)
   let p13:=fun hu=>k79 p12 hu
   let p14:=nn (fun hu=>k48 hu p13 a3)
   k213 p10 p14
  have k452:c 30 = 0 → c 2 ≠ 0 → c 47 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 hu a0
   let p1:=fun hu=>k451 hu p0 a1 a3
   let p2:=fun hu=>k448 hu
   let p3:=nn (fun hu=>k21 p1 hu p2)
   let p4:=fun hu=>k203 p3 hu
   let p5:=fun hu=>k392 hu
   let p6:=nn (fun hu=>k60 hu p4 p5)
   let p7:=fun hu=>k293 hu p6
   let p8:=fun hu=>k178 hu a0
   let p9:=fun hu=>k176 hu p3
   let p10:=nn (fun hu=>k18 p8 p9 hu)
   let p11:=fun hu=>k183 p10 hu
   k52 p7 a2 p11
  have k453:c 26 ≠ 0 → c 2 ≠ 0 → c 48 = 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 hu a2
   let p1:=fun hu=>k291 hu a2
   let p2:=fun hu=>k452 hu a1 p1 a3
   let p3:=fun hu=>k450 hu
   let p4:=nn (fun hu=>k33 p2 hu p3)
   let p5:=fun hu=>k231 hu p4
   let p6:=nn (fun hu=>k28 a0 p5 hu)
   let p7:=fun hu=>k195 hu p6
   let p8:=nn (fun hu=>k20 hu p0 p7)
   let p9:=fun hu=>k172 hu p8
   let p10:=fun hu=>k451 hu a0 a1 a3
   let p11:=fun hu=>k448 hu
   let p12:=nn (fun hu=>k21 p10 hu p11)
   let p13:=fun hu=>k176 hu p12
   let p14:=fun hu=>k203 p12 hu
   let p15:=fun hu=>k392 hu
   let p16:=nn (fun hu=>k60 hu p14 p15)
   let p17:=fun hu=>k293 hu p16
   let p18:=nn (fun hu=>k52 p17 p1 hu)
   let p19:=fun hu=>k183 hu p18
   k18 p9 p13 p19
  have k454:c 2 ≠ 0 → c 48 = 1 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k291 hu a1
   let p1:=fun hu=>k452 hu a0 p0 a2
   let p2:=fun hu=>k450 hu
   let p3:=nn (fun hu=>k33 p1 hu p2)
   let p4:=fun hu=>k179 hu p3
   let p5:=nn (fun hu=>k453 hu a0 a1 a2)
   let p6:=fun hu=>k193 hu p5
   let p7:=fun hu=>k197 hu a1
   let p8:=nn (fun hu=>k20 p6 p7 hu)
   let p9:=fun hu=>k174 hu p8
   let p10:=nn (fun hu=>k18 hu p4 p9)
   let p11:=fun hu=>k239 p5 hu
   let p12:=fun hu=>k392 hu
   let p13:=nn (fun hu=>k60 p11 hu p12)
   let p14:=fun hu=>k203 hu p13
   let p15:=fun hu=>k448 hu
   let p16:=nn (fun hu=>k21 hu p14 p15)
   k175 p10 p16
  have k455:c 26 = 2 → c 44 ≠ 1 → c 34 ≠ 1 → c 25 ≠ 1 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k235 a0 hu
   let p1:=nn (fun hu=>k49 hu a1 p0)
   let p2:=fun hu=>k120 hu p1
   let p3:=nn (fun hu=>k9 p2 a4 hu)
   let p4:=fun hu=>k223 hu a0
   let p5:=nn (fun hu=>k27 hu a3 p4)
   let p6:=fun hu=>k224 p5 hu
   let p7:=nn (fun hu=>k37 p6 a2 hu)
   k116 p3 p7
  have k456:c 48 = 1 → c 0 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k454 hu a0 a2)
   let p1:=fun hu=>k75 p0 hu
   let p2:=fun hu=>k61 hu p0
   let p3:=nn (fun hu=>k2 p2 hu a1)
   let p4:=fun hu=>k71 p3 hu
   let p5:=fun hu=>k65 p3 hu
   let p6:=fun hu=>k228 hu a0
   let p7:=fun hu=>k124 hu a0
   let p8:=fun hu=>k455 hu p4 p5 p6 p7
   let p9:=nn (fun hu=>k28 p1 hu p8)
   let p10:=fun hu=>k231 p9 hu
   let p11:=fun hu=>k450 hu
   let p12:=nn (fun hu=>k33 hu p10 p11)
   let p13:=fun hu=>k178 hu p12
   let p14:=fun hu=>k240 p9 hu
   let p15:=fun hu=>k392 hu
   let p16:=nn (fun hu=>k60 hu p14 p15)
   let p17:=fun hu=>k202 hu p16
   let p18:=fun hu=>k448 hu
   let p19:=nn (fun hu=>k21 p17 hu p18)
   let p20:=fun hu=>k176 hu p19
   let p21:=fun hu=>k293 hu p16
   let p22:=fun hu=>k291 hu a0
   let p23:=nn (fun hu=>k52 p21 p22 hu)
   let p24:=fun hu=>k183 hu p23
   k18 p13 p20 p24
  have k457:c 26 = 1 → c 18 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=fun hu=>k450 hu
   let p2:=nn (fun hu=>k33 hu p0 p1)
   let p3:=fun hu=>k178 hu p2
   let p4:=fun hu=>k194 hu a0
   let p5:=nn (fun hu=>k20 a1 p4 hu)
   let p6:=fun hu=>k174 hu p5
   let p7:=nn (fun hu=>k18 p3 hu p6)
   let p8:=fun hu=>k240 a0 hu
   let p9:=fun hu=>k392 hu
   let p10:=nn (fun hu=>k60 hu p8 p9)
   let p11:=fun hu=>k202 hu p10
   let p12:=fun hu=>k448 hu
   let p13:=nn (fun hu=>k21 p11 hu p12)
   k176 p7 p13
  have k458:c 0 = 0 → c 34 ≠ 1 → c 44 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k70 a0 hu
   let p1:=nn (fun hu=>k49 p0 hu a2)
   let p2:=fun hu=>k121 hu p1
   let p3:=fun hu=>k64 a0 hu
   let p4:=nn (fun hu=>k37 p3 a1 hu)
   let p5:=fun hu=>k116 hu p4
   k9 a3 p2 p5
  have k459:c 26 = 2 → c 48 = 0 → c 0 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k290 hu a1
   let p1:=fun hu=>k227 hu a1
   let p2:=fun hu=>k223 hu a0
   let p3:=nn (fun hu=>k27 p1 hu p2)
   let p4:=fun hu=>k225 p3 hu
   let p5:=fun hu=>k235 a0 hu
   let p6:=fun hu=>k123 hu a1
   let p7:=fun hu=>k458 hu p4 p5 p6
   let p8:=nn (fun hu=>k2 p7 hu a2)
   let p9:=fun hu=>k62 p8 hu
   let p10:=fun hu=>k77 hu a0
   let p11:=nn (fun hu=>k3 hu p9 p10)
   let p12:=fun hu=>k78 p11 hu
   let p13:=nn (fun hu=>k48 p12 hu a3)
   let p14:=fun hu=>k214 hu p13
   let p15:=fun hu=>k449 hu
   let p16:=nn (fun hu=>k25 hu p14 p15)
   let p17:=fun hu=>k187 hu p16
   let p18:=fun hu=>k192 hu a0
   let p19:=nn (fun hu=>k19 p17 hu p18)
   let p20:=fun hu=>k185 p19 hu
   let p21:=fun hu=>k448 hu
   let p22:=nn (fun hu=>k21 hu p20 p21)
   let p23:=fun hu=>k202 p22 hu
   let p24:=fun hu=>k241 a0 hu
   let p25:=nn (fun hu=>k60 p23 hu p24)
   let p26:=fun hu=>k294 hu p25
   let p27:=fun hu=>k175 hu p22
   let p28:=fun hu=>k196 hu a1
   let p29:=fun hu=>k195 hu a0
   let p30:=nn (fun hu=>k20 p28 hu p29)
   let p31:=fun hu=>k173 hu p30
   let p32:=nn (fun hu=>k18 p27 p31 hu)
   let p33:=fun hu=>k183 p32 hu
   k52 p0 p26 p33
  have k460:c 48 = 0 → c 0 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k196 hu a0
   let p1:=fun hu=>k457 hu p0
   let p2:=fun hu=>k459 hu a0 a1 a2
   let p3:=nn (fun hu=>k28 hu p1 p2)
   let p4:=fun hu=>k239 p3 hu
   let p5:=fun hu=>k392 hu
   let p6:=nn (fun hu=>k60 p4 hu p5)
   let p7:=fun hu=>k203 hu p6
   let p8:=fun hu=>k448 hu
   let p9:=nn (fun hu=>k21 hu p7 p8)
   let p10:=fun hu=>k175 hu p9
   let p11:=fun hu=>k230 p3 hu
   let p12:=fun hu=>k450 hu
   let p13:=nn (fun hu=>k33 p11 hu p12)
   let p14:=fun hu=>k179 hu p13
   let p15:=fun hu=>k290 hu a0
   let p16:=fun hu=>k294 hu p6
   let p17:=nn (fun hu=>k52 p15 p16 hu)
   let p18:=fun hu=>k183 hu p17
   k18 p10 p14 p18
  have k461:c 19 = 0 → c 0 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k460 hu a1 a2
   let p1:=fun hu=>k456 hu a1 a2
   let p2:=nn (fun hu=>k54 p0 p1 hu)
   let p3:=nn (fun hu=>k447 hu)
   let p4:=nn (fun hu=>k322 p2 p3 hu)
   let p5:=fun hu=>k29 hu p4
   let p6:=nn (fun hu=>k451 a0 p5 hu a2)
   let p7:=fun hu=>k61 hu p6
   let p8:=nn (fun hu=>k2 p7 hu a1)
   let p9:=fun hu=>k202 a0 hu
   let p10:=fun hu=>k392 hu
   let p11:=nn (fun hu=>k60 p9 hu p10)
   let p12:=fun hu=>k294 hu p11
   let p13:=fun hu=>k292 hu p2
   let p14:=nn (fun hu=>k52 hu p12 p13)
   let p15:=nn (fun hu=>k421 p14 p1 hu)
   let p16:=fun hu=>k120 p15 hu
   let p17:=fun hu=>k235 p4 hu
   let p18:=nn (fun hu=>k49 p16 hu p17)
   k71 p8 p18
  have k462:c 0 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k461 hu a0 a1
   let p1:=fun hu=>k448 hu
   let p2:=nn (fun hu=>k21 p0 hu p1)
   let p3:=fun hu=>k203 p2 hu
   let p4:=fun hu=>k392 hu
   let p5:=nn (fun hu=>k60 hu p3 p4)
   let p6:=fun hu=>k293 hu p5
   let p7:=fun hu=>k460 hu a0 a1
   let p8:=fun hu=>k456 hu a0 a1
   let p9:=nn (fun hu=>k54 p7 p8 hu)
   let p10:=fun hu=>k292 hu p9
   let p11:=nn (fun hu=>k52 p6 hu p10)
   let p12:=fun hu=>k268 hu p11
   let p13:=fun hu=>k413 hu
   let p14:=nn (fun hu=>k39 hu p12 p13)
   let p15:=fun hu=>k117 hu p14
   let p16:=fun hu=>k125 hu p9
   let p17:=nn (fun hu=>k9 p15 hu p16)
   let p18:=fun hu=>k115 p17 hu
   let p19:=nn (fun hu=>k447 hu)
   let p20:=nn (fun hu=>k322 p9 p19 hu)
   let p21:=fun hu=>k235 p20 hu
   let p22:=fun hu=>k458 hu p18 p21 p15
   let p23:=nn (fun hu=>k2 p22 hu a0)
   let p24:=fun hu=>k185 hu p2
   let p25:=fun hu=>k192 hu p20
   let p26:=nn (fun hu=>k19 hu p24 p25)
   let p27:=fun hu=>k187 p26 hu
   let p28:=fun hu=>k449 hu
   let p29:=nn (fun hu=>k25 p27 hu p28)
   let p30:=fun hu=>k214 p29 hu
   let p31:=nn (fun hu=>k48 hu p30 a1)
   let p32:=fun hu=>k78 hu p31
   let p33:=fun hu=>k77 hu p20
   let p34:=nn (fun hu=>k3 p32 hu p33)
   k62 p23 p34
  have k463:c 47 = 1 → c 19 = 1 → c 0 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k268 hu a0
   let p1:=fun hu=>k203 a1 hu
   let p2:=fun hu=>k392 hu
   let p3:=nn (fun hu=>k60 hu p1 p2)
   let p4:=fun hu=>k239 hu p3
   let p5:=fun hu=>k53 a0 hu
   let p6:=fun hu=>k393 a2 hu p5 p0
   let p7:=nn (fun hu=>k28 p4 p6 hu)
   let p8:=fun hu=>k223 hu p7
   let p9:=fun hu=>k185 hu a1
   let p10:=fun hu=>k192 hu p7
   let p11:=nn (fun hu=>k19 hu p9 p10)
   let p12:=fun hu=>k187 p11 hu
   let p13:=fun hu=>k449 hu
   let p14:=nn (fun hu=>k25 p12 hu p13)
   let p15:=fun hu=>k91 hu p14
   let p16:=fun hu=>k95 hu p7
   let p17:=nn (fun hu=>k5 hu p15 p16)
   let p18:=fun hu=>k96 p17 hu
   let p19:=fun hu=>k69 a2 hu
   let p20:=nn (fun hu=>k45 p18 hu p19)
   let p21:=fun hu=>k285 p20 hu
   let p22:=fun hu=>k238 p7 hu
   let p23:=nn (fun hu=>k50 hu p21 p22)
   let p24:=fun hu=>k262 hu p23
   let p25:=nn (fun hu=>k414 p0 hu p8 p24 p5)
   let p26:=fun hu=>k66 a2 hu
   let p27:=nn (fun hu=>k37 p24 hu p26)
   k115 p25 p27
  have k464:c 19 = 1 → c 0 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k176 hu a0
   let p1:=fun hu=>k203 a0 hu
   let p2:=fun hu=>k392 hu
   let p3:=nn (fun hu=>k60 hu p1 p2)
   let p4:=fun hu=>k293 hu p3
   let p5:=fun hu=>k463 hu a0 a1
   let p6:=nn (fun hu=>k52 p4 p5 hu)
   let p7:=fun hu=>k183 hu p6
   let p8:=nn (fun hu=>k18 hu p0 p7)
   let p9:=fun hu=>k172 p8 hu
   let p10:=fun hu=>k239 hu p3
   let p11:=fun hu=>k200 a0 hu
   let p12:=fun hu=>k178 p8 hu
   let p13:=fun hu=>k366 hu a1 p11 p12
   let p14:=nn (fun hu=>k28 p10 p13 hu)
   let p15:=fun hu=>k195 hu p14
   let p16:=nn (fun hu=>k20 p9 hu p15)
   let p17:=fun hu=>k197 p16 hu
   let p18:=fun hu=>k292 p6 hu
   let p19:=nn (fun hu=>k54 hu p17 p18)
   let p20:=fun hu=>k227 hu p19
   let p21:=fun hu=>k223 hu p14
   let p22:=nn (fun hu=>k27 p20 hu p21)
   let p23:=fun hu=>k225 p22 hu
   let p24:=fun hu=>k66 a1 hu
   let p25:=nn (fun hu=>k37 hu p23 p24)
   let p26:=fun hu=>k262 p25 hu
   let p27:=fun hu=>k185 hu a0
   let p28:=fun hu=>k192 hu p14
   let p29:=nn (fun hu=>k19 hu p27 p28)
   let p30:=fun hu=>k187 p29 hu
   let p31:=fun hu=>k449 hu
   let p32:=nn (fun hu=>k25 p30 hu p31)
   let p33:=fun hu=>k91 hu p32
   let p34:=fun hu=>k95 hu p14
   let p35:=nn (fun hu=>k5 hu p33 p34)
   let p36:=fun hu=>k96 p35 hu
   let p37:=fun hu=>k69 a1 hu
   let p38:=nn (fun hu=>k45 p36 hu p37)
   let p39:=fun hu=>k285 p38 hu
   let p40:=fun hu=>k238 p14 hu
   k50 p26 p39 p40
  have k465:c 41 = 2 → False :=fun a0=>
   let p0:=fun hu=>k69 hu a0
   let p1:=fun hu=>k283 a0 hu
   k462 p0 p1
  have k466:c 26 = 0 → c 26 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k239 a0 hu
   let p1:=fun hu=>k392 hu
   let p2:=nn (fun hu=>k60 p0 hu p1)
   let p3:=fun hu=>k294 hu p2
   let p4:=fun hu=>k203 hu p2
   let p5:=fun hu=>k448 hu
   let p6:=nn (fun hu=>k21 hu p4 p5)
   let p7:=fun hu=>k175 hu p6
   let p8:=fun hu=>k230 a0 hu
   let p9:=fun hu=>k450 hu
   let p10:=nn (fun hu=>k33 p8 hu p9)
   let p11:=fun hu=>k179 hu p10
   let p12:=nn (fun hu=>k18 p7 p11 hu)
   let p13:=fun hu=>k183 p12 hu
   let p14:=nn (fun hu=>k52 hu p3 p13)
   let p15:=nn (fun hu=>k439 a1 hu)
   let p16:=fun hu=>k193 hu a0
   let p17:=nn (fun hu=>k400 p15 hu p8 p16 p13 a1)
   k290 p14 p17
  have k467:c 26 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k466 hu a0
   let p1:=nn (fun hu=>k28 p0 hu a0)
   let p2:=nn (fun hu=>k457 p1 hu)
   let p3:=fun hu=>k172 hu p2
   let p4:=fun hu=>k240 p1 hu
   let p5:=fun hu=>k392 hu
   let p6:=nn (fun hu=>k60 hu p4 p5)
   let p7:=fun hu=>k202 hu p6
   let p8:=fun hu=>k448 hu
   let p9:=nn (fun hu=>k21 p7 hu p8)
   let p10:=fun hu=>k176 hu p9
   let p11:=nn (fun hu=>k18 p3 p10 hu)
   let p12:=fun hu=>k293 hu p6
   let p13:=fun hu=>k196 p2 hu
   let p14:=nn (fun hu=>k439 a0 hu)
   let p15:=fun hu=>k322 hu p14 a0
   let p16:=nn (fun hu=>k54 p13 hu p15)
   let p17:=fun hu=>k291 hu p16
   let p18:=nn (fun hu=>k52 p12 p17 hu)
   k183 p11 p18
  have k468:c 4 = 2 → False :=fun a0=>
   let p0:=fun hu=>k95 a0 hu
   k467 p0
  have k469:c 17 = 2 → False :=fun a0=>
   let p0:=fun hu=>k192 a0 hu
   k467 p0
  have k470:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k195 a0 hu
   k467 p0
  have k471:c 25 = 2 → False :=fun a0=>
   let p0:=fun hu=>k223 a0 hu
   k467 p0
  have k472:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k235 hu a0
   k467 p0
  have k473:c 45 = 2 → False :=fun a0=>
   let p0:=fun hu=>k238 hu a0
   k467 p0
  have k474:c 48 = 0 → c 0 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k227 hu a0
   let p1:=fun hu=>k471 hu
   let p2:=nn (fun hu=>k27 p0 hu p1)
   let p3:=fun hu=>k225 p2 hu
   let p4:=fun hu=>k472 hu
   let p5:=fun hu=>k123 hu a0
   k458 a1 p3 p4 p5
  have k475:c 47 ≠ 2 → c 19 = 1 → c 47 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k185 hu a1
   let p1:=fun hu=>k469 hu
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k187 p2 hu
   let p4:=fun hu=>k449 hu
   let p5:=nn (fun hu=>k25 p3 hu p4)
   let p6:=fun hu=>k91 hu p5
   let p7:=fun hu=>k468 hu
   let p8:=nn (fun hu=>k5 hu p6 p7)
   let p9:=fun hu=>k96 p8 hu
   let p10:=fun hu=>k465 hu
   let p11:=nn (fun hu=>k45 p9 hu p10)
   let p12:=fun hu=>k68 hu p11
   let p13:=fun hu=>k464 a1 hu
   let p14:=nn (fun hu=>k2 hu p12 p13)
   let p15:=nn (fun hu=>k52 a2 hu a0)
   let p16:=fun hu=>k268 hu p15
   let p17:=fun hu=>k471 hu
   let p18:=fun hu=>k285 p11 hu
   let p19:=fun hu=>k396 hu p9 p13 p18
   let p20:=nn (fun hu=>k414 p16 hu p17 p19 a0)
   let p21:=fun hu=>k115 p20 hu
   let p22:=fun hu=>k472 hu
   let p23:=fun hu=>k413 hu
   let p24:=nn (fun hu=>k39 hu p16 p23)
   let p25:=fun hu=>k117 hu p24
   k458 p14 p21 p22 p25
  have k476:c 19 = 1 → c 47 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k176 hu a0
   let p1:=nn (fun hu=>k475 hu a0 a1)
   let p2:=fun hu=>k183 hu p1
   let p3:=nn (fun hu=>k18 hu p0 p2)
   let p4:=fun hu=>k172 p3 hu
   let p5:=fun hu=>k470 hu
   let p6:=nn (fun hu=>k20 p4 hu p5)
   let p7:=fun hu=>k197 p6 hu
   let p8:=fun hu=>k292 p1 hu
   let p9:=nn (fun hu=>k54 hu p7 p8)
   let p10:=fun hu=>k474 p9 hu
   let p11:=fun hu=>k185 hu a0
   let p12:=fun hu=>k469 hu
   let p13:=nn (fun hu=>k19 hu p11 p12)
   let p14:=fun hu=>k187 p13 hu
   let p15:=fun hu=>k449 hu
   let p16:=nn (fun hu=>k25 p14 hu p15)
   let p17:=fun hu=>k91 hu p16
   let p18:=fun hu=>k468 hu
   let p19:=nn (fun hu=>k5 hu p17 p18)
   let p20:=fun hu=>k96 p19 hu
   let p21:=fun hu=>k465 hu
   let p22:=nn (fun hu=>k45 p20 hu p21)
   let p23:=fun hu=>k68 hu p22
   let p24:=fun hu=>k464 a0 hu
   k2 p10 p23 p24
  have k477:c 47 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k476 hu a0
   let p1:=fun hu=>k448 hu
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k184 hu p2
   let p4:=fun hu=>k469 hu
   let p5:=nn (fun hu=>k19 p3 hu p4)
   let p6:=fun hu=>k188 p5 hu
   let p7:=fun hu=>k449 hu
   let p8:=nn (fun hu=>k25 hu p6 p7)
   let p9:=fun hu=>k90 hu p8
   let p10:=fun hu=>k468 hu
   let p11:=nn (fun hu=>k5 p9 hu p10)
   let p12:=fun hu=>k97 p11 hu
   let p13:=fun hu=>k465 hu
   let p14:=nn (fun hu=>k45 hu p12 p13)
   let p15:=fun hu=>k67 hu p14
   let p16:=nn (fun hu=>k467 hu)
   let p17:=fun hu=>k284 p14 hu
   let p18:=fun hu=>k473 hu
   let p19:=nn (fun hu=>k50 p17 hu p18)
   let p20:=fun hu=>k263 hu p19
   let p21:=fun hu=>k175 hu p2
   let p22:=fun hu=>k202 p2 hu
   let p23:=fun hu=>k392 hu
   let p24:=nn (fun hu=>k60 p22 hu p23)
   let p25:=fun hu=>k294 hu p24
   let p26:=nn (fun hu=>k52 a0 p25 hu)
   let p27:=fun hu=>k183 hu p26
   let p28:=nn (fun hu=>k18 p21 hu p27)
   let p29:=fun hu=>k173 p28 hu
   let p30:=fun hu=>k470 hu
   let p31:=nn (fun hu=>k20 hu p29 p30)
   let p32:=fun hu=>k196 p31 hu
   let p33:=fun hu=>k292 p26 hu
   let p34:=nn (fun hu=>k54 p32 hu p33)
   let p35:=fun hu=>k228 hu p34
   let p36:=fun hu=>k124 hu p34
   let p37:=nn (fun hu=>k455 p16 hu p20 p35 p36)
   let p38:=fun hu=>k71 hu p37
   let p39:=nn (fun hu=>k2 p15 p38 hu)
   let p40:=fun hu=>k471 hu
   let p41:=nn (fun hu=>k27 hu p35 p40)
   let p42:=fun hu=>k224 p41 hu
   let p43:=nn (fun hu=>k37 p42 p20 hu)
   k66 p39 p43
  have k478:c 48 = 0 → False :=fun a0=>
   let p0:=fun hu=>k290 hu a0
   k477 p0
  have k479:c 52 = 0 → False :=fun a0=>
   let p0:=fun hu=>k293 hu a0
   k477 p0
  have k480:c 52 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k479 hu
   let p1:=fun hu=>k392 hu
   k60 p0 a0 p1
  have k481:c 7 = 1 → False :=fun a0=>
   let p0:=fun hu=>k124 a0 hu
   let p1:=fun hu=>k10 hu a0
   let p2:=fun hu=>k421 hu p0 p1
   k477 p2
  have k482:c 19 = 1 → False :=fun a0=>
   let p0:=fun hu=>k203 a0 hu
   k480 p0
  have k483:c 19 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k482 hu
   let p1:=fun hu=>k448 hu
   k21 a0 p0 p1
  have k484:c 17 = 0 → False :=fun a0=>
   let p0:=fun hu=>k184 a0 hu
   k483 p0
  have k485:c 17 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k484 hu
   let p1:=fun hu=>k469 hu
   k19 p0 a0 p1
  have k486:c 23 = 1 → False :=fun a0=>
   let p0:=fun hu=>k188 hu a0
   k485 p0
  have k487:c 23 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k486 hu
   let p1:=fun hu=>k449 hu
   k25 a0 p0 p1
  have k488:c 4 = 0 → False :=fun a0=>
   let p0:=fun hu=>k90 a0 hu
   k487 p0
  have k489:c 4 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k488 hu
   let p1:=fun hu=>k468 hu
   k5 p0 a0 p1
  have k490:c 41 = 1 → False :=fun a0=>
   let p0:=fun hu=>k97 hu a0
   k489 p0
  have k491:c 41 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k490 hu
   let p1:=fun hu=>k465 hu
   k45 a0 p0 p1
  have k492:c 0 = 0 → False :=fun a0=>
   let p0:=fun hu=>k67 a0 hu
   k491 p0
  have k493:c 45 = 0 → False :=fun a0=>
   let p0:=fun hu=>k284 hu a0
   k491 p0
  have k494:c 45 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k493 hu
   let p1:=fun hu=>k473 hu
   k50 p0 a0 p1
  have k495:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k263 a0 hu
   k494 p0
  have k496:c 25 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k492 hu
   let p1:=nn (fun hu=>k467 hu)
   let p2:=fun hu=>k495 hu
   let p3:=fun hu=>k481 hu
   let p4:=nn (fun hu=>k455 p1 hu p2 a0 p3)
   let p5:=fun hu=>k71 hu p4
   let p6:=fun hu=>k471 hu
   let p7:=nn (fun hu=>k27 hu a0 p6)
   let p8:=fun hu=>k224 p7 hu
   let p9:=nn (fun hu=>k37 p8 p2 hu)
   let p10:=fun hu=>k66 hu p9
   k2 p0 p5 p10
  have k497:c 48 = 1 → False :=fun a0=>
   let p0:=fun hu=>k228 hu a0
   k496 p0
  have k498:c 48 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k478 hu
   let p1:=fun hu=>k497 hu
   k54 p0 p1 a0
  have k499:c 7 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k481 hu
   let p1:=nn (fun hu=>k9 a0 p0 hu)
   let p2:=nn (fun hu=>k498 hu)
   k125 p1 p2
  have k500:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k114 hu a0
   k499 p0
  have k501:c 44 = 0 → False :=fun a0=>
   let p0:=fun hu=>k120 hu a0
   k499 p0
  have k502:c 34 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k500 hu
   let p1:=fun hu=>k495 hu
   k37 p0 p1 a0
  have k503:c 44 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k501 hu
   let p1:=fun hu=>k472 hu
   k49 p0 a0 p1
  have k504:c 0 = 2 → False :=fun a0=>
   let p0:=fun hu=>k66 a0 hu
   k502 p0
  have k505:c 0 = 1 → False :=fun a0=>
   let p0:=fun hu=>k71 a0 hu
   k503 p0
  have k506:False :=
   let p0:=fun hu=>k492 hu
   let p1:=fun hu=>k505 hu
   let p2:=fun hu=>k504 hu
   k2 p0 p1 p2
  exact k506
