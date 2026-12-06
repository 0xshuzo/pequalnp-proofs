import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27598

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

end PEqualNP.Outside.L_lib_27598

open PEqualNP.Outside.L_lib_27598 in
theorem PEqualNP.Outside.L_lib_27598 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 25), (0, 30), (0, 37), (1, 19), (1, 26), (1, 43), (1, 47), (2, 12), (2, 27), (2, 36), (3, 5), (3, 20), (3, 22), (3, 48), (4, 27), (4, 41), (4, 49), (5, 9), (5, 21), (5, 29), (6, 30), (6, 33), (6, 37), (7, 15), (7, 16), (7, 30), (8, 10), (8, 19), (8, 25), (8, 47), (9, 15), (9, 22), (9, 28), (10, 13), (10, 14), (10, 24), (11, 19), (11, 25), (11, 37), (11, 38), (12, 41), (12, 45), (12, 49), (13, 16), (13, 30), (14, 16), (14, 31), (14, 47), (15, 29), (15, 34), (16, 29), (17, 27), (17, 36), (17, 41), (18, 21), (18, 30), (18, 42), (19, 40), (20, 21), (20, 30), (21, 31), (22, 33), (22, 39), (23, 33), (23, 37), (23, 38), (23, 39), (24, 25), (24, 30), (26, 30), (26, 40), (27, 32), (27, 35), (27, 38), (27, 39), (28, 34), (28, 39), (28, 44), (29, 31), (30, 34), (30, 35), (30, 43), (30, 44), (30, 48), (31, 42), (32, 46), (32, 49), (33, 48), (35, 40), (36, 46), (36, 49), (38, 40), (41, 46), (42, 43), (42, 47), (44, 45), (45, 46)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 0) (col0 30) (col0 n)
  have h : ∀ e ∈ [(0, 25), (0, 30), (0, 37), (1, 19), (1, 26), (1, 43), (1, 47), (2, 12), (2, 27), (2, 36), (3, 5), (3, 20), (3, 22), (3, 48), (4, 27), (4, 41), (4, 49), (5, 9), (5, 21), (5, 29), (6, 30), (6, 33), (6, 37), (7, 15), (7, 16), (7, 30), (8, 10), (8, 19), (8, 25), (8, 47), (9, 15), (9, 22), (9, 28), (10, 13), (10, 14), (10, 24), (11, 19), (11, 25), (11, 37), (11, 38), (12, 41), (12, 45), (12, 49), (13, 16), (13, 30), (14, 16), (14, 31), (14, 47), (15, 29), (15, 34), (16, 29), (17, 27), (17, 36), (17, 41), (18, 21), (18, 30), (18, 42), (19, 40), (20, 21), (20, 30), (21, 31), (22, 33), (22, 39), (23, 33), (23, 37), (23, 38), (23, 39), (24, 25), (24, 30), (26, 30), (26, 40), (27, 32), (27, 35), (27, 38), (27, 39), (28, 34), (28, 39), (28, 44), (29, 31), (30, 34), (30, 35), (30, 43), (30, 44), (30, 48), (31, 42), (32, 46), (32, 49), (33, 48), (35, 40), (36, 46), (36, 49), (38, 40), (41, 46), (42, 43), (42, 47), (44, 45), (45, 46)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 30) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 0 = 0 := perm_left (col0 0) (col0 30)
  have cv0 : c 30 = 1 := perm_right (col0 0) (col0 30) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨e89, h⟩ := peel h
  have ⟨e90, h⟩ := peel h
  have ⟨e91, h⟩ := peel h
  have ⟨e92, h⟩ := peel h
  have ⟨e93, h⟩ := peel h
  have ⟨e94, h⟩ := peel h
  have ⟨e95, h⟩ := peel h
  have e96 := (peel h).1
  have k0 : c 0 ≠ 0 → False := fun h => h cu0
  have k1 : c 30 ≠ 1 → False := fun h => h cv0
  have k2 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k3 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k4 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k5 : c 3 = 0 → c 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k9 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k10 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k11 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k12 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k13 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k14 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k15 : c 10 = 0 → c 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k18 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k19 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k20 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k21 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k22 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k23 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k24 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k25 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k26 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k27 : c 19 = 1 → c 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k28 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k29 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k30 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k31 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k32 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k33 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k34 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k35 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k36 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k37 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k38 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k39 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k40 : c 29 = 0 → c 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k41 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k42 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k43 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k44 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k45 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k46 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k47 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k48 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k49 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k50 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k51 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k52 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k53 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k54 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k56 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k57 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k59 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k60 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k61 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k62 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k63 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k64 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k65 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k66 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k67 : c 0 = 0 → c 25 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k68 : c 0 = 0 → c 37 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k69 : c 1 = 0 → c 19 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k70 : c 1 = 1 → c 19 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k71 : c 1 = 2 → c 19 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k72 : c 1 = 0 → c 26 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k73 : c 1 = 2 → c 26 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k74 : c 1 = 0 → c 43 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k75 : c 1 = 2 → c 43 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k76 : c 1 = 0 → c 47 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k77 : c 1 = 1 → c 47 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k78 : c 1 = 2 → c 47 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k79 : c 2 = 0 → c 12 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k80 : c 2 = 1 → c 12 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k81 : c 2 = 2 → c 12 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k82 : c 2 = 0 → c 27 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k83 : c 2 = 2 → c 27 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k84 : c 2 = 0 → c 36 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k85 : c 2 = 1 → c 36 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k86 : c 2 = 2 → c 36 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k87 : c 3 = 0 → c 5 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k88 : c 3 = 1 → c 5 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k89 : c 3 = 2 → c 5 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k90 : c 3 = 0 → c 20 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k91 : c 3 = 2 → c 20 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k92 : c 3 = 0 → c 22 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k93 : c 3 = 1 → c 22 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k94 : c 3 = 2 → c 22 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k95 : c 3 = 0 → c 48 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k96 : c 3 = 2 → c 48 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k97 : c 4 = 0 → c 27 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k98 : c 4 = 1 → c 27 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k99 : c 4 = 2 → c 27 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k100 : c 4 = 0 → c 41 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k101 : c 4 = 1 → c 41 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k102 : c 4 = 2 → c 41 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k103 : c 4 = 0 → c 49 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k104 : c 4 = 1 → c 49 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k105 : c 4 = 2 → c 49 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k106 : c 5 = 0 → c 9 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k107 : c 5 = 1 → c 9 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k108 : c 5 = 2 → c 9 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k109 : c 5 = 0 → c 21 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k110 : c 5 = 1 → c 21 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k111 : c 5 = 2 → c 21 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k112 : c 5 = 0 → c 29 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k113 : c 5 = 1 → c 29 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k114 : c 5 = 2 → c 29 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k115 : c 6 = 1 → c 30 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k116 : c 6 = 0 → c 33 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k117 : c 6 = 2 → c 37 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k118 : c 7 = 0 → c 15 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k119 : c 7 = 2 → c 15 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k120 : c 7 = 0 → c 16 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k121 : c 7 = 2 → c 16 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k122 : c 7 = 1 → c 30 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k123 : c 8 = 0 → c 10 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k124 : c 8 = 1 → c 10 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k125 : c 8 = 2 → c 10 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k126 : c 8 = 0 → c 19 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k127 : c 8 = 1 → c 19 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k128 : c 8 = 2 → c 19 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k129 : c 8 = 1 → c 25 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k130 : c 8 = 2 → c 25 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k131 : c 8 = 0 → c 47 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k132 : c 8 = 1 → c 47 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k133 : c 8 = 2 → c 47 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k134 : c 9 = 0 → c 15 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k135 : c 9 = 1 → c 15 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k136 : c 9 = 2 → c 15 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k137 : c 9 = 0 → c 22 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k138 : c 9 = 1 → c 22 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k139 : c 9 = 2 → c 22 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k140 : c 9 = 0 → c 28 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k141 : c 9 = 1 → c 28 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k142 : c 9 = 2 → c 28 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k143 : c 10 = 0 → c 13 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k144 : c 10 = 2 → c 13 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k145 : c 10 = 0 → c 14 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k146 : c 10 = 1 → c 14 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k147 : c 10 = 2 → c 14 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k148 : c 10 = 0 → c 24 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k149 : c 11 = 0 → c 19 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k150 : c 11 = 1 → c 19 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k151 : c 11 = 2 → c 19 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k152 : c 11 = 1 → c 25 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k153 : c 11 = 2 → c 25 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k154 : c 11 = 1 → c 37 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k155 : c 11 = 2 → c 37 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k156 : c 11 = 0 → c 38 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k157 : c 11 = 1 → c 38 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k158 : c 11 = 2 → c 38 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k159 : c 12 = 0 → c 41 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k160 : c 12 = 1 → c 41 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k161 : c 12 = 2 → c 41 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k162 : c 12 = 0 → c 45 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k163 : c 12 = 1 → c 45 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k164 : c 12 = 2 → c 45 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k165 : c 12 = 0 → c 49 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k166 : c 12 = 1 → c 49 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k167 : c 12 = 2 → c 49 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k168 : c 13 = 0 → c 16 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k169 : c 13 = 2 → c 16 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k170 : c 13 = 1 → c 30 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k171 : c 14 = 0 → c 16 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k172 : c 14 = 1 → c 16 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k173 : c 14 = 2 → c 16 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k174 : c 14 = 0 → c 31 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k175 : c 14 = 1 → c 31 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k176 : c 14 = 2 → c 31 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k177 : c 14 = 0 → c 47 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k178 : c 14 = 1 → c 47 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k179 : c 14 = 2 → c 47 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k180 : c 15 = 0 → c 29 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k181 : c 15 = 1 → c 29 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k182 : c 15 = 2 → c 29 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k183 : c 15 = 0 → c 34 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k184 : c 15 = 2 → c 34 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k185 : c 16 = 0 → c 29 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k186 : c 16 = 1 → c 29 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k187 : c 16 = 2 → c 29 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k188 : c 17 = 0 → c 27 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k189 : c 17 = 2 → c 27 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k190 : c 17 = 0 → c 36 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k191 : c 17 = 1 → c 36 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k192 : c 17 = 2 → c 36 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k193 : c 17 = 0 → c 41 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k194 : c 17 = 1 → c 41 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k195 : c 17 = 2 → c 41 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k196 : c 18 = 0 → c 21 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k197 : c 18 = 2 → c 21 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k198 : c 18 = 1 → c 30 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k199 : c 18 = 0 → c 42 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k200 : c 18 = 2 → c 42 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k201 : c 19 = 0 → c 40 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k202 : c 19 = 1 → c 40 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k203 : c 19 = 2 → c 40 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k204 : c 20 = 0 → c 21 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k205 : c 20 = 2 → c 21 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k206 : c 20 = 1 → c 30 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k207 : c 21 = 0 → c 31 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k208 : c 21 = 1 → c 31 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k209 : c 21 = 2 → c 31 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k210 : c 22 = 1 → c 33 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k211 : c 22 = 2 → c 33 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k212 : c 22 = 0 → c 39 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k213 : c 22 = 1 → c 39 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k214 : c 22 = 2 → c 39 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k215 : c 23 = 0 → c 33 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k216 : c 23 = 1 → c 33 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k217 : c 23 = 2 → c 33 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k218 : c 23 = 1 → c 37 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k219 : c 23 = 2 → c 37 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k220 : c 23 = 0 → c 38 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k221 : c 23 = 1 → c 38 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k222 : c 23 = 2 → c 38 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k223 : c 23 = 0 → c 39 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k224 : c 23 = 1 → c 39 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k225 : c 23 = 2 → c 39 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k226 : c 24 = 2 → c 25 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k227 : c 24 = 1 → c 30 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k228 : c 26 = 1 → c 30 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k229 : c 26 = 0 → c 40 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k230 : c 26 = 2 → c 40 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k231 : c 27 = 0 → c 32 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k232 : c 27 = 2 → c 32 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k233 : c 27 = 0 → c 35 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k234 : c 27 = 2 → c 35 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k235 : c 27 = 0 → c 38 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k236 : c 27 = 1 → c 38 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k237 : c 27 = 2 → c 38 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k238 : c 27 = 0 → c 39 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k239 : c 27 = 1 → c 39 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k240 : c 27 = 2 → c 39 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k241 : c 28 = 0 → c 34 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k242 : c 28 = 2 → c 34 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k243 : c 28 = 0 → c 39 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k244 : c 28 = 1 → c 39 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k245 : c 28 = 2 → c 39 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k246 : c 28 = 0 → c 44 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k247 : c 28 = 2 → c 44 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k248 : c 29 = 0 → c 31 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k249 : c 29 = 1 → c 31 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k250 : c 29 = 2 → c 31 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k251 : c 30 = 1 → c 34 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k252 : c 30 = 1 → c 35 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k253 : c 30 = 1 → c 43 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k254 : c 30 = 1 → c 44 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k255 : c 30 = 1 → c 48 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k256 : c 31 = 0 → c 42 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k257 : c 31 = 1 → c 42 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k258 : c 31 = 2 → c 42 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k259 : c 32 = 0 → c 46 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k260 : c 32 = 1 → c 46 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k261 : c 32 = 2 → c 46 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k262 : c 32 = 0 → c 49 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k263 : c 32 = 1 → c 49 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k264 : c 32 = 2 → c 49 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k265 : c 33 = 0 → c 48 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k266 : c 33 = 2 → c 48 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k267 : c 35 = 0 → c 40 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k268 : c 35 = 2 → c 40 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k269 : c 36 = 0 → c 46 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k270 : c 36 = 1 → c 46 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k271 : c 36 = 2 → c 46 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k272 : c 36 = 0 → c 49 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k273 : c 36 = 1 → c 49 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k274 : c 36 = 2 → c 49 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k275 : c 38 = 0 → c 40 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k276 : c 38 = 1 → c 40 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k277 : c 38 = 2 → c 40 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k278 : c 41 = 0 → c 46 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k279 : c 41 = 1 → c 46 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k280 : c 41 = 2 → c 46 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k281 : c 42 = 0 → c 43 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k282 : c 42 = 2 → c 43 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k283 : c 42 = 0 → c 47 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k284 : c 42 = 1 → c 47 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k285 : c 42 = 2 → c 47 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k286 : c 44 = 0 → c 45 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k287 : c 44 = 2 → c 45 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k288 : c 45 = 0 → c 46 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k289 : c 45 = 1 → c 46 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k290 : c 45 = 2 → c 46 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k291 : c 25 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k67 p0 a0
  have k292 : c 37 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k68 p0 a0
  have k293 : c 6 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k115 a0 p0
  have k294 : c 7 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k122 a0 p0
  have k295 : c 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k170 a0 p0
  have k296 : c 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k198 a0 p0
  have k297 : c 20 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k206 a0 p0
  have k298 : c 24 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k227 a0 p0
  have k299 : c 26 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k228 a0 p0
  have k300 : c 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k251 p0 a0
  have k301 : c 35 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k252 p0 a0
  have k302 : c 43 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k253 p0 a0
  have k303 : c 44 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k254 p0 a0
  have k304 : c 48 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k255 p0 a0
  have k305 : c 40 = 2 → c 47 = 2 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k293 hu
    let p1 := fun hu => k292 hu
    let p2 := fun hu => k299 hu
    let p3 := fun hu => k230 hu a0
    let p4 := of_not_ne (fun hu => k34 hu p2 p3)
    let p5 := fun hu => k72 hu p4
    let p6 := fun hu => k78 hu a1
    let p7 := of_not_ne (fun hu => k2 p5 hu p6)
    let p8 := fun hu => k70 p7 hu
    let p9 := fun hu => k203 hu a0
    let p10 := of_not_ne (fun hu => k26 hu p8 p9)
    let p11 := fun hu => k149 hu p10
    let p12 := fun hu => k291 hu
    let p13 := fun hu => k126 hu p10
    let p14 := fun hu => k133 hu a1
    let p15 := of_not_ne (fun hu => k11 p13 hu p14)
    let p16 := fun hu => k129 p15 hu
    let p17 := of_not_ne (fun hu => k33 p12 p16 hu)
    let p18 := fun hu => k153 hu p17
    let p19 := of_not_ne (fun hu => k16 p11 hu p18)
    let p20 := fun hu => k154 p19 hu
    let p21 := of_not_ne (fun hu => k49 p1 p20 hu)
    let p22 := fun hu => k117 hu p21
    let p23 := of_not_ne (fun hu => k9 hu p0 p22)
    let p24 := fun hu => k116 p23 hu
    let p25 := fun hu => k157 p19 hu
    let p26 := fun hu => k277 hu a0
    let p27 := of_not_ne (fun hu => k50 hu p25 p26)
    let p28 := fun hu => k220 hu p27
    let p29 := fun hu => k219 hu p21
    let p30 := of_not_ne (fun hu => k31 p28 hu p29)
    let p31 := fun hu => k216 p30 hu
    k44 p24 p31 a2
  have k306 : c 37 = 2 → c 23 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k293 hu
    let p1 := fun hu => k117 hu a0
    let p2 := of_not_ne (fun hu => k9 hu p0 p1)
    let p3 := fun hu => k116 p2 hu
    let p4 := fun hu => k219 hu a0
    let p5 := of_not_ne (fun hu => k31 a1 hu p4)
    let p6 := fun hu => k216 p5 hu
    k44 p3 p6 a2
  have k307 : c 38 = 0 → c 47 = 2 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k275 a0 hu
    let p1 := fun hu => k305 hu a1 a2
    let p2 := of_not_ne (fun hu => k56 p0 hu p1)
    let p3 := fun hu => k202 hu p2
    let p4 := fun hu => k156 hu a0
    let p5 := fun hu => k292 hu
    let p6 := fun hu => k220 hu a0
    let p7 := fun hu => k306 hu p6 a2
    let p8 := of_not_ne (fun hu => k49 p5 hu p7)
    let p9 := fun hu => k154 hu p8
    let p10 := of_not_ne (fun hu => k16 p4 p9 hu)
    let p11 := fun hu => k151 p10 hu
    let p12 := of_not_ne (fun hu => k26 hu p3 p11)
    let p13 := fun hu => k126 hu p12
    let p14 := fun hu => k291 hu
    let p15 := fun hu => k153 p10 hu
    let p16 := of_not_ne (fun hu => k33 p14 hu p15)
    let p17 := fun hu => k129 hu p16
    let p18 := fun hu => k133 hu a1
    k11 p13 p17 p18
  have k308 : c 38 = 1 → c 27 ≠ 0 → c 40 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k276 a0 hu
    let p1 := of_not_ne (fun hu => k56 hu p0 a2)
    let p2 := fun hu => k267 hu p1
    let p3 := fun hu => k301 hu
    let p4 := fun hu => k236 hu a0
    let p5 := of_not_ne (fun hu => k35 a1 p4 hu)
    let p6 := fun hu => k234 p5 hu
    k47 p2 p3 p6
  have k309 : c 16 = 0 → c 10 ≠ 0 → c 14 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k171 hu a0
    let p1 := of_not_ne (fun hu => k20 p0 hu a2)
    let p2 := fun hu => k146 hu p1
    let p3 := fun hu => k168 hu a0
    let p4 := fun hu => k295 hu
    let p5 := of_not_ne (fun hu => k19 p3 p4 hu)
    let p6 := fun hu => k144 hu p5
    k14 a1 p2 p6
  have k310 : c 29 = 0 → c 15 ≠ 2 → c 5 ≠ 1 → c 9 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k180 hu a0
    let p1 := of_not_ne (fun hu => k22 p0 hu a1)
    let p2 := fun hu => k135 hu p1
    let p3 := fun hu => k112 hu a0
    let p4 := of_not_ne (fun hu => k7 p3 a2 hu)
    let p5 := fun hu => k108 p4 hu
    k13 a3 p2 p5
  have k311 : c 29 = 1 → c 15 ≠ 2 → c 16 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k181 hu a0
    let p1 := of_not_ne (fun hu => k22 hu p0 a1)
    let p2 := fun hu => k118 hu p1
    let p3 := fun hu => k294 hu
    let p4 := fun hu => k186 hu a0
    let p5 := of_not_ne (fun hu => k23 a2 p4 hu)
    let p6 := fun hu => k121 hu p5
    k10 p2 p3 p6
  have k312 : c 29 = 2 → c 16 ≠ 0 → c 31 ≠ 1 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k250 a0 hu
    let p1 := of_not_ne (fun hu => k41 hu a2 p0)
    let p2 := fun hu => k174 hu p1
    let p3 := fun hu => k187 hu a0
    let p4 := of_not_ne (fun hu => k23 a1 hu p3)
    let p5 := fun hu => k172 hu p4
    k20 p2 p5 a3
  have k313 : c 15 = 2 → c 9 ≠ 0 → c 28 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k300 hu
    let p1 := fun hu => k184 a0 hu
    let p2 := of_not_ne (fun hu => k46 hu p0 p1)
    let p3 := fun hu => k241 hu p2
    let p4 := fun hu => k136 hu a0
    let p5 := of_not_ne (fun hu => k13 a1 hu p4)
    let p6 := fun hu => k141 p5 hu
    k38 p3 p6 a2
  have k314 : c 16 ≠ 0 → c 29 ≠ 0 → c 15 ≠ 2 → c 31 ≠ 1 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k311 hu a2 a0
    let p1 := fun hu => k312 hu a0 a3 a4
    k39 a1 p0 p1
  have k315 : c 10 = 0 → c 8 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k291 hu
    let p1 := fun hu => k123 hu a0
    let p2 := of_not_ne (fun hu => k11 p1 hu a1)
    let p3 := fun hu => k129 p2 hu
    let p4 := fun hu => k148 a0 hu
    let p5 := fun hu => k298 hu
    let p6 := of_not_ne (fun hu => k32 p4 p5 hu)
    let p7 := fun hu => k226 p6 hu
    k33 p0 p3 p7
  have k316 : c 23 ≠ 0 → c 23 ≠ 2 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k292 hu
    let p1 := of_not_ne (fun hu => k31 a0 hu a1)
    let p2 := fun hu => k218 p1 hu
    let p3 := fun hu => k306 hu a0 a2
    k49 p0 p2 p3
  have k317 : c 15 ≠ 2 → c 5 ≠ 1 → c 9 ≠ 0 → c 47 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k133 hu a3
    let p1 := fun hu => k315 hu p0
    let p2 := fun hu => k179 hu a3
    let p3 := fun hu => k309 hu p1 p2
    let p4 := fun hu => k310 hu a0 a1 a2
    let p5 := of_not_ne (fun hu => k314 p3 p4 a0 hu p2)
    let p6 := fun hu => k257 p5 hu
    let p7 := fun hu => k285 hu a3
    let p8 := of_not_ne (fun hu => k59 hu p6 p7)
    let p9 := fun hu => k199 hu p8
    let p10 := fun hu => k296 hu
    let p11 := of_not_ne (fun hu => k25 p9 p10 hu)
    let p12 := fun hu => k311 hu a0 p3
    let p13 := of_not_ne (fun hu => k39 p4 p12 hu)
    let p14 := fun hu => k114 hu p13
    let p15 := of_not_ne (fun hu => k7 hu a1 p14)
    let p16 := fun hu => k109 p15 hu
    let p17 := fun hu => k208 hu p5
    let p18 := of_not_ne (fun hu => k29 p16 p17 hu)
    k197 p11 p18
  have k318 : c 27 ≠ 0 → c 47 = 2 → c 48 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k266 hu a2
    let p1 := fun hu => k307 hu a1 p0
    let p2 := fun hu => k305 hu a1 p0
    let p3 := fun hu => k308 hu a0 p2
    let p4 := of_not_ne (fun hu => k50 p1 p3 hu)
    let p5 := fun hu => k222 hu p4
    let p6 := of_not_ne (fun hu => k316 hu p5 p0)
    let p7 := fun hu => k215 p6 hu
    let p8 := of_not_ne (fun hu => k44 p7 hu p0)
    let p9 := fun hu => k210 hu p8
    let p10 := fun hu => k223 p6 hu
    let p11 := fun hu => k237 hu p4
    let p12 := of_not_ne (fun hu => k35 a0 hu p11)
    let p13 := fun hu => k239 p12 hu
    let p14 := of_not_ne (fun hu => k52 p10 p13 hu)
    let p15 := fun hu => k214 hu p14
    let p16 := of_not_ne (fun hu => k30 hu p9 p15)
    let p17 := fun hu => k92 hu p16
    let p18 := fun hu => k96 hu a2
    let p19 := of_not_ne (fun hu => k4 p17 hu p18)
    let p20 := fun hu => k137 hu p16
    let p21 := fun hu => k245 hu p14
    let p22 := fun hu => k313 hu p20 p21
    let p23 := of_not_ne (fun hu => k317 p22 hu p20 a1)
    k88 p19 p23
  have k319 : c 9 = 0 → c 28 ≠ 2 → c 39 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k140 a0 hu
    let p1 := of_not_ne (fun hu => k38 p0 hu a1)
    let p2 := fun hu => k244 p1 hu
    let p3 := of_not_ne (fun hu => k52 a2 p2 hu)
    let p4 := fun hu => k225 hu p3
    let p5 := of_not_ne (fun hu => k316 hu p4 a3)
    let p6 := fun hu => k215 p5 hu
    let p7 := fun hu => k137 a0 hu
    let p8 := fun hu => k214 hu p3
    let p9 := of_not_ne (fun hu => k30 p7 hu p8)
    let p10 := fun hu => k210 p9 hu
    k44 p6 p10 a3
  have k320 : c 22 = 1 → c 39 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k210 a0 hu
    let p1 := of_not_ne (fun hu => k44 hu p0 a2)
    let p2 := fun hu => k215 hu p1
    let p3 := fun hu => k213 a0 hu
    let p4 := of_not_ne (fun hu => k52 a1 p3 hu)
    let p5 := fun hu => k225 hu p4
    k316 p2 p5 a2
  have k321 : c 9 ≠ 0 → c 15 ≠ 2 → c 9 ≠ 2 → c 47 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k13 a0 hu a2)
    let p1 := fun hu => k107 hu p0
    k317 a1 p1 a0 a3
  have k322 : c 46 = 2 → c 45 ≠ 0 → c 41 ≠ 1 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k280 hu a0
    let p1 := of_not_ne (fun hu => k58 hu a2 p0)
    let p2 := fun hu => k159 hu p1
    let p3 := fun hu => k290 hu a0
    let p4 := of_not_ne (fun hu => k62 a1 hu p3)
    let p5 := fun hu => k163 hu p4
    k18 p2 p5 a3
  have k323 : c 46 = 0 → c 41 ≠ 1 → c 17 ≠ 0 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k269 hu a0
    let p1 := of_not_ne (fun hu => k48 p0 hu a3)
    let p2 := fun hu => k191 hu p1
    let p3 := fun hu => k278 hu a0
    let p4 := of_not_ne (fun hu => k58 p3 a1 hu)
    let p5 := fun hu => k195 hu p4
    k24 a2 p2 p5
  have k324 : c 47 = 2 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k318 hu a0 a1)
    let p1 := fun hu => k97 hu p0
    let p2 := fun hu => k105 hu a2
    let p3 := of_not_ne (fun hu => k6 p1 hu p2)
    let p4 := fun hu => k101 p3 hu
    let p5 := fun hu => k188 hu p0
    let p6 := fun hu => k274 hu a2
    let p7 := fun hu => k323 hu p4 p5 p6
    let p8 := fun hu => k231 p0 hu
    let p9 := fun hu => k264 hu a2
    let p10 := of_not_ne (fun hu => k43 p8 hu p9)
    let p11 := fun hu => k260 p10 hu
    let p12 := of_not_ne (fun hu => k63 p7 p11 hu)
    let p13 := fun hu => k167 hu a2
    let p14 := of_not_ne (fun hu => k322 p12 hu p4 p13)
    let p15 := fun hu => k286 hu p14
    let p16 := fun hu => k303 hu
    let p17 := of_not_ne (fun hu => k61 p15 p16 hu)
    let p18 := fun hu => k247 hu p17
    let p19 := fun hu => k238 p0 hu
    let p20 := fun hu => k266 hu a1
    let p21 := fun hu => k319 hu p18 p19 p20
    let p22 := fun hu => k313 hu p21 p18
    let p23 := of_not_ne (fun hu => k317 p22 hu p21 a0)
    let p24 := fun hu => k88 hu p23
    let p25 := fun hu => k96 hu a1
    let p26 := of_not_ne (fun hu => k4 hu p24 p25)
    let p27 := fun hu => k320 hu p19 p20
    let p28 := of_not_ne (fun hu => k321 p21 p22 hu a0)
    let p29 := fun hu => k139 p28 hu
    let p30 := of_not_ne (fun hu => k30 hu p27 p29)
    k92 p26 p30
  have k325 : c 14 ≠ 2 → c 16 ≠ 0 → c 1 ≠ 2 → c 21 ≠ 0 → c 29 ≠ 0 → c 15 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k314 a1 a4 a5 hu a0)
    let p1 := fun hu => k175 hu p0
    let p2 := of_not_ne (fun hu => k20 hu p1 a0)
    let p3 := fun hu => k177 p2 hu
    let p4 := of_not_ne (fun hu => k64 p3 hu a6)
    let p5 := fun hu => k77 hu p4
    let p6 := of_not_ne (fun hu => k2 hu p5 a2)
    let p7 := fun hu => k74 p6 hu
    let p8 := fun hu => k302 hu
    let p9 := fun hu => k296 hu
    let p10 := fun hu => k208 hu p0
    let p11 := of_not_ne (fun hu => k29 a3 p10 hu)
    let p12 := fun hu => k197 hu p11
    let p13 := of_not_ne (fun hu => k25 hu p9 p12)
    let p14 := fun hu => k199 p13 hu
    let p15 := fun hu => k257 p0 hu
    let p16 := of_not_ne (fun hu => k59 p14 p15 hu)
    let p17 := fun hu => k282 p16 hu
    k60 p7 p8 p17
  have k326 : c 1 = 1 → c 10 ≠ 2 → c 19 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k77 a0 hu
    let p1 := of_not_ne (fun hu => k64 hu p0 a3)
    let p2 := fun hu => k131 hu p1
    let p3 := fun hu => k70 a0 hu
    let p4 := of_not_ne (fun hu => k26 a2 p3 hu)
    let p5 := fun hu => k128 hu p4
    let p6 := of_not_ne (fun hu => k11 p2 hu p5)
    let p7 := fun hu => k315 hu p5
    let p8 := of_not_ne (fun hu => k14 p7 hu a1)
    k124 p6 p8
  have k327 : c 42 = 0 → c 31 ≠ 2 → c 21 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k256 hu a0
    let p1 := of_not_ne (fun hu => k41 p0 hu a1)
    let p2 := fun hu => k208 hu p1
    let p3 := fun hu => k199 hu a0
    let p4 := fun hu => k296 hu
    let p5 := of_not_ne (fun hu => k25 p3 p4 hu)
    let p6 := fun hu => k197 p5 hu
    k29 a2 p2 p6
  have k328 : c 16 ≠ 0 → c 40 = 0 → c 21 ≠ 0 → c 29 ≠ 0 → c 15 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k311 hu a4 a0
    let p1 := of_not_ne (fun hu => k39 a3 p0 hu)
    let p2 := fun hu => k250 p1 hu
    let p3 := fun hu => k327 hu p2 a2
    let p4 := fun hu => k229 hu a1
    let p5 := fun hu => k299 hu
    let p6 := of_not_ne (fun hu => k34 p4 p5 hu)
    let p7 := fun hu => k73 hu p6
    let p8 := of_not_ne (fun hu => k325 hu a0 p7 a2 a3 a4 a5)
    let p9 := fun hu => k147 hu p8
    let p10 := fun hu => k201 hu a1
    let p11 := fun hu => k326 hu p9 p10 a5
    let p12 := of_not_ne (fun hu => k2 hu p11 p7)
    let p13 := fun hu => k76 p12 hu
    let p14 := of_not_ne (fun hu => k64 p13 hu a5)
    let p15 := fun hu => k284 hu p14
    let p16 := fun hu => k74 p12 hu
    let p17 := fun hu => k302 hu
    let p18 := of_not_ne (fun hu => k60 p16 p17 hu)
    let p19 := fun hu => k282 hu p18
    k59 p3 p15 p19
  have k329 : c 40 = 0 → c 21 ≠ 0 → c 29 ≠ 0 → c 15 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k328 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k168 hu p0
    let p2 := fun hu => k295 hu
    let p3 := of_not_ne (fun hu => k19 p1 p2 hu)
    let p4 := fun hu => k144 hu p3
    let p5 := fun hu => k201 hu a0
    let p6 := fun hu => k326 hu p4 p5 a4
    let p7 := fun hu => k229 hu a0
    let p8 := fun hu => k299 hu
    let p9 := of_not_ne (fun hu => k34 p7 p8 hu)
    let p10 := fun hu => k73 hu p9
    let p11 := of_not_ne (fun hu => k2 hu p6 p10)
    let p12 := fun hu => k76 p11 hu
    let p13 := of_not_ne (fun hu => k64 p12 hu a4)
    let p14 := fun hu => k284 hu p13
    let p15 := fun hu => k74 p11 hu
    let p16 := fun hu => k302 hu
    let p17 := of_not_ne (fun hu => k60 p15 p16 hu)
    let p18 := fun hu => k282 hu p17
    let p19 := of_not_ne (fun hu => k59 hu p14 p18)
    let p20 := fun hu => k171 hu p0
    let p21 := fun hu => k178 hu p13
    let p22 := of_not_ne (fun hu => k20 p20 p21 hu)
    let p23 := fun hu => k176 p22 hu
    k327 p19 p23 a1
  have k330 : c 42 = 0 → c 21 ≠ 0 → c 29 ≠ 0 → c 15 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k283 a0 hu
    let p1 := of_not_ne (fun hu => k64 p0 hu a4)
    let p2 := fun hu => k178 hu p1
    let p3 := of_not_ne (fun hu => k327 a0 hu a1)
    let p4 := fun hu => k176 hu p3
    let p5 := of_not_ne (fun hu => k20 hu p2 p4)
    let p6 := fun hu => k42 hu p3
    let p7 := of_not_ne (fun hu => k314 hu a2 a3 p6 p4)
    k171 p5 p7
  have k331 : c 47 = 1 → c 1 ≠ 0 → c 11 ≠ 2 → c 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k291 hu
    let p1 := fun hu => k77 hu a0
    let p2 := of_not_ne (fun hu => k2 a1 p1 hu)
    let p3 := fun hu => k71 p2 hu
    let p4 := of_not_ne (fun hu => k26 hu a3 p3)
    let p5 := fun hu => k149 hu p4
    let p6 := of_not_ne (fun hu => k16 p5 hu a2)
    let p7 := fun hu => k152 p6 hu
    let p8 := fun hu => k126 hu p4
    let p9 := fun hu => k132 hu a0
    let p10 := of_not_ne (fun hu => k11 p8 p9 hu)
    let p11 := fun hu => k130 p10 hu
    k33 p0 p7 p11
  have k332 : c 8 = 2 → c 11 ≠ 2 → c 19 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k128 a0 hu
    let p1 := of_not_ne (fun hu => k26 hu a2 p0)
    let p2 := fun hu => k149 hu p1
    let p3 := fun hu => k291 hu
    let p4 := fun hu => k130 a0 hu
    let p5 := of_not_ne (fun hu => k33 p3 hu p4)
    let p6 := fun hu => k152 hu p5
    k16 p2 p6 a1
  have k333 : c 47 = 0 → c 8 ≠ 2 → c 29 ≠ 0 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k177 hu a0
    let p1 := fun hu => k315 hu a1
    let p2 := fun hu => k131 hu a0
    let p3 := of_not_ne (fun hu => k11 p2 hu a1)
    let p4 := fun hu => k124 p3 hu
    let p5 := of_not_ne (fun hu => k14 p1 p4 hu)
    let p6 := fun hu => k147 p5 hu
    let p7 := of_not_ne (fun hu => k20 p0 hu p6)
    let p8 := fun hu => k309 hu p1 p6
    let p9 := of_not_ne (fun hu => k314 p8 a2 a3 hu p6)
    k175 p7 p9
  have k334 : c 21 ≠ 0 → c 29 ≠ 0 → c 15 ≠ 2 → c 40 ≠ 2 → c 38 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k329 hu a0 a1 a2 a5
    let p1 := of_not_ne (fun hu => k56 p0 hu a3)
    let p2 := fun hu => k276 hu p1
    let p3 := of_not_ne (fun hu => k50 a4 p2 hu)
    let p4 := fun hu => k158 hu p3
    let p5 := fun hu => k202 hu p1
    let p6 := fun hu => k332 hu p4 p5
    let p7 := fun hu => k333 hu p6 a1 a2
    let p8 := of_not_ne (fun hu => k64 p7 hu a5)
    let p9 := of_not_ne (fun hu => k331 p8 hu p4 p5)
    let p10 := fun hu => k74 p9 hu
    let p11 := fun hu => k302 hu
    let p12 := fun hu => k330 hu a0 a1 a2 a5
    let p13 := fun hu => k284 hu p8
    let p14 := of_not_ne (fun hu => k59 p12 p13 hu)
    let p15 := fun hu => k282 p14 hu
    k60 p10 p11 p15
  have k335 : c 19 ≠ 1 → c 8 = 2 → c 27 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k235 a2 hu
    let p1 := of_not_ne (fun hu => k332 a1 hu a0)
    let p2 := fun hu => k158 p1 hu
    let p3 := of_not_ne (fun hu => k50 p0 hu p2)
    let p4 := fun hu => k128 a1 hu
    let p5 := of_not_ne (fun hu => k26 hu a0 p4)
    let p6 := fun hu => k201 p5 hu
    let p7 := fun hu => k233 a2 hu
    let p8 := fun hu => k301 hu
    let p9 := of_not_ne (fun hu => k47 p7 p8 hu)
    let p10 := fun hu => k268 p9 hu
    let p11 := of_not_ne (fun hu => k56 p6 hu p10)
    k276 p3 p11
  have k336 : c 5 ≠ 1 → c 15 ≠ 2 → c 9 ≠ 0 → c 27 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k310 hu a1 a0 a2
    let p1 := fun hu => k233 a3 hu
    let p2 := fun hu => k301 hu
    let p3 := of_not_ne (fun hu => k47 p1 p2 hu)
    let p4 := fun hu => k268 p3 hu
    let p5 := fun hu => k235 a3 hu
    let p6 := of_not_ne (fun hu => k334 hu p0 a1 p4 p5 a4)
    let p7 := fun hu => k109 hu p6
    let p8 := of_not_ne (fun hu => k7 p7 a0 hu)
    let p9 := fun hu => k114 p8 hu
    let p10 := of_not_ne (fun hu => k39 p0 hu p9)
    let p11 := of_not_ne (fun hu => k311 p10 a1 hu)
    let p12 := fun hu => k171 hu p11
    let p13 := fun hu => k207 p6 hu
    let p14 := fun hu => k249 p10 hu
    let p15 := of_not_ne (fun hu => k41 p13 p14 hu)
    let p16 := fun hu => k176 hu p15
    let p17 := of_not_ne (fun hu => k20 p12 hu p16)
    let p18 := fun hu => k178 p17 hu
    let p19 := of_not_ne (fun hu => k64 hu p18 a4)
    let p20 := fun hu => k76 hu p19
    let p21 := of_not_ne (fun hu => k309 p11 hu p16)
    let p22 := of_not_ne (fun hu => k315 p21 hu)
    let p23 := of_not_ne (fun hu => k335 hu p22 a3)
    let p24 := fun hu => k70 hu p23
    let p25 := of_not_ne (fun hu => k2 p20 p24 hu)
    let p26 := fun hu => k202 p23 hu
    let p27 := of_not_ne (fun hu => k56 hu p26 p4)
    let p28 := fun hu => k229 hu p27
    let p29 := fun hu => k299 hu
    let p30 := of_not_ne (fun hu => k34 p28 p29 hu)
    k73 p25 p30
  have k337 : c 27 = 0 → c 28 ≠ 2 → c 47 ≠ 2 → c 33 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k238 a0 hu
    let p1 := fun hu => k319 hu a1 p0 a3
    let p2 := fun hu => k313 hu p1 a1
    let p3 := of_not_ne (fun hu => k336 hu p2 p1 a0 a2)
    let p4 := fun hu => k88 hu p3
    let p5 := of_not_ne (fun hu => k4 hu p4 a4)
    let p6 := fun hu => k92 p5 hu
    let p7 := fun hu => k320 hu p0 a3
    let p8 := fun hu => k107 p3 hu
    let p9 := of_not_ne (fun hu => k13 p1 p8 hu)
    let p10 := fun hu => k139 p9 hu
    k30 p6 p7 p10
  have k338 : c 41 ≠ 1 → c 46 = 2 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k280 hu a1
    let p1 := of_not_ne (fun hu => k58 hu a0 p0)
    let p2 := fun hu => k159 hu p1
    let p3 := fun hu => k167 hu a3
    let p4 := of_not_ne (fun hu => k18 p2 hu p3)
    let p5 := fun hu => k80 hu p4
    let p6 := of_not_ne (fun hu => k322 a1 hu a0 p3)
    let p7 := fun hu => k286 hu p6
    let p8 := fun hu => k303 hu
    let p9 := of_not_ne (fun hu => k61 p7 p8 hu)
    let p10 := fun hu => k247 hu p9
    let p11 := fun hu => k324 hu a2 a3
    let p12 := fun hu => k266 hu a2
    let p13 := fun hu => k96 hu a2
    let p14 := fun hu => k337 hu p10 p11 p12 p13
    let p15 := fun hu => k100 hu p1
    let p16 := fun hu => k105 hu a3
    let p17 := of_not_ne (fun hu => k6 p15 hu p16)
    let p18 := fun hu => k98 p17 hu
    let p19 := of_not_ne (fun hu => k35 p14 p18 hu)
    let p20 := fun hu => k83 hu p19
    let p21 := of_not_ne (fun hu => k3 hu p5 p20)
    let p22 := fun hu => k84 p21 hu
    let p23 := fun hu => k193 hu p1
    let p24 := fun hu => k189 hu p19
    let p25 := of_not_ne (fun hu => k24 p23 hu p24)
    let p26 := fun hu => k191 p25 hu
    let p27 := fun hu => k271 hu a1
    k48 p22 p26 p27
  have k339 : c 42 = 1 → c 10 ≠ 2 → c 31 ≠ 0 → c 29 ≠ 1 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k284 a0 hu
    let p1 := of_not_ne (fun hu => k64 hu p0 a4)
    let p2 := fun hu => k177 hu p1
    let p3 := fun hu => k257 hu a0
    let p4 := of_not_ne (fun hu => k41 a2 p3 hu)
    let p5 := fun hu => k176 hu p4
    let p6 := of_not_ne (fun hu => k20 p2 hu p5)
    let p7 := fun hu => k146 hu p6
    let p8 := of_not_ne (fun hu => k14 hu p7 a1)
    let p9 := fun hu => k143 p8 hu
    let p10 := fun hu => k295 hu
    let p11 := fun hu => k250 hu p4
    let p12 := of_not_ne (fun hu => k39 hu a3 p11)
    let p13 := fun hu => k185 hu p12
    let p14 := fun hu => k172 p6 hu
    let p15 := of_not_ne (fun hu => k23 p13 p14 hu)
    let p16 := fun hu => k169 hu p15
    k19 p9 p10 p16
  have k340 : c 1 = 0 → c 19 ≠ 2 → c 40 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k69 a0 hu
    let p1 := of_not_ne (fun hu => k26 p0 hu a1)
    let p2 := fun hu => k202 p1 hu
    let p3 := fun hu => k72 a0 hu
    let p4 := fun hu => k299 hu
    let p5 := of_not_ne (fun hu => k34 p3 p4 hu)
    let p6 := fun hu => k230 p5 hu
    k56 a2 p2 p6
  have k341 : c 42 = 1 → c 8 ≠ 1 → c 31 ≠ 0 → c 29 ≠ 1 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k284 a0 hu
    let p1 := of_not_ne (fun hu => k64 hu p0 a4)
    let p2 := fun hu => k131 hu p1
    let p3 := of_not_ne (fun hu => k339 a0 hu a2 a3 a4)
    let p4 := fun hu => k125 hu p3
    k11 p2 a1 p4
  have k342 : c 5 = 1 → c 9 ≠ 0 → c 38 ≠ 1 → c 47 ≠ 2 → c 33 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k88 hu a0
    let p1 := of_not_ne (fun hu => k4 hu p0 a5)
    let p2 := fun hu => k92 p1 hu
    let p3 := fun hu => k107 a0 hu
    let p4 := of_not_ne (fun hu => k13 a1 p3 hu)
    let p5 := fun hu => k139 p4 hu
    let p6 := of_not_ne (fun hu => k30 p2 hu p5)
    let p7 := fun hu => k210 p6 hu
    let p8 := of_not_ne (fun hu => k44 hu p7 a4)
    let p9 := fun hu => k215 hu p8
    let p10 := of_not_ne (fun hu => k316 p9 hu a4)
    let p11 := fun hu => k222 p10 hu
    let p12 := of_not_ne (fun hu => k50 hu a2 p11)
    let p13 := fun hu => k156 hu p12
    let p14 := fun hu => k292 hu
    let p15 := fun hu => k306 hu p9 a4
    let p16 := of_not_ne (fun hu => k49 p14 hu p15)
    let p17 := fun hu => k154 hu p16
    let p18 := of_not_ne (fun hu => k16 p13 p17 hu)
    let p19 := fun hu => k151 p18 hu
    let p20 := fun hu => k275 p12 hu
    let p21 := fun hu => k340 hu p19 p20
    let p22 := fun hu => k291 hu
    let p23 := fun hu => k153 p18 hu
    let p24 := of_not_ne (fun hu => k33 p22 hu p23)
    let p25 := fun hu => k129 hu p24
    let p26 := fun hu => k110 a0 hu
    let p27 := fun hu => k90 p1 hu
    let p28 := fun hu => k297 hu
    let p29 := of_not_ne (fun hu => k28 p27 p28 hu)
    let p30 := fun hu => k205 p29 hu
    let p31 := of_not_ne (fun hu => k29 hu p26 p30)
    let p32 := fun hu => k207 p31 hu
    let p33 := fun hu => k113 a0 hu
    let p34 := fun hu => k341 hu p25 p32 p33 a3
    let p35 := fun hu => k196 hu p31
    let p36 := fun hu => k296 hu
    let p37 := of_not_ne (fun hu => k25 p35 p36 hu)
    let p38 := fun hu => k200 p37 hu
    let p39 := of_not_ne (fun hu => k59 hu p34 p38)
    let p40 := fun hu => k283 p39 hu
    let p41 := of_not_ne (fun hu => k64 p40 hu a3)
    let p42 := fun hu => k77 hu p41
    let p43 := fun hu => k281 p39 hu
    let p44 := fun hu => k302 hu
    let p45 := of_not_ne (fun hu => k60 p43 p44 hu)
    let p46 := fun hu => k75 hu p45
    k2 p21 p42 p46
  have k343 : c 21 = 0 → c 14 ≠ 1 → c 29 ≠ 0 → c 5 ≠ 1 → c 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k109 hu a0
    let p1 := of_not_ne (fun hu => k7 p0 a3 hu)
    let p2 := fun hu => k114 p1 hu
    let p3 := of_not_ne (fun hu => k39 a2 hu p2)
    let p4 := of_not_ne (fun hu => k311 p3 a4 hu)
    let p5 := fun hu => k171 hu p4
    let p6 := fun hu => k207 a0 hu
    let p7 := fun hu => k249 p3 hu
    let p8 := of_not_ne (fun hu => k41 p6 p7 hu)
    let p9 := fun hu => k176 hu p8
    k20 p5 a1 p9
  have k344 : c 38 ≠ 0 → c 21 ≠ 0 → c 29 ≠ 0 → c 15 ≠ 2 → c 38 ≠ 1 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k50 a0 a4 hu)
    let p1 := fun hu => k277 p0 hu
    k334 a1 a2 a3 p1 a0 a5
  have k345 : c 39 = 0 → c 5 ≠ 1 → c 9 ≠ 0 → c 28 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k243 hu a0
    let p1 := of_not_ne (fun hu => k38 p0 hu a3)
    let p2 := fun hu => k141 hu p1
    let p3 := of_not_ne (fun hu => k13 a2 p2 hu)
    let p4 := fun hu => k108 hu p3
    let p5 := of_not_ne (fun hu => k7 hu a1 p4)
    let p6 := fun hu => k87 hu p5
    let p7 := fun hu => k212 hu a0
    let p8 := fun hu => k139 p3 hu
    let p9 := of_not_ne (fun hu => k30 p7 hu p8)
    let p10 := fun hu => k93 hu p9
    k4 p6 p10 a4
  have k346 : c 9 ≠ 0 → c 15 ≠ 2 → c 27 = 1 → c 28 ≠ 2 → c 47 ≠ 2 → c 33 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k236 a2 hu
    let p1 := fun hu => k342 hu a0 p0 a4 a5 a6
    let p2 := fun hu => k310 hu a1 p1 a0
    let p3 := fun hu => k345 hu p1 a0 a3 a6
    let p4 := fun hu => k239 a2 hu
    let p5 := of_not_ne (fun hu => k52 p3 p4 hu)
    let p6 := fun hu => k225 hu p5
    let p7 := of_not_ne (fun hu => k316 hu p6 a5)
    let p8 := fun hu => k220 p7 hu
    let p9 := of_not_ne (fun hu => k344 p8 hu p2 a1 p0 a4)
    let p10 := of_not_ne (fun hu => k343 p9 hu p2 p1 a1)
    let p11 := fun hu => k175 p10 hu
    let p12 := fun hu => k21 p10 hu
    let p13 := of_not_ne (fun hu => k314 hu p2 a1 p11 p12)
    let p14 := of_not_ne (fun hu => k309 p13 hu p12)
    let p15 := of_not_ne (fun hu => k315 p14 hu)
    let p16 := of_not_ne (fun hu => k50 p8 p0 hu)
    let p17 := fun hu => k158 hu p16
    let p18 := of_not_ne (fun hu => k332 p15 p17 hu)
    let p19 := fun hu => k202 p18 hu
    let p20 := fun hu => k277 p16 hu
    let p21 := of_not_ne (fun hu => k56 hu p19 p20)
    let p22 := fun hu => k229 hu p21
    let p23 := fun hu => k299 hu
    let p24 := fun hu => k178 p10 hu
    let p25 := of_not_ne (fun hu => k64 hu p24 a4)
    let p26 := fun hu => k76 hu p25
    let p27 := fun hu => k70 hu p18
    let p28 := of_not_ne (fun hu => k2 p26 p27 hu)
    let p29 := fun hu => k73 p28 hu
    k34 p22 p23 p29
  have k347 : c 42 = 0 → c 1 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k283 a0 hu
    let p1 := of_not_ne (fun hu => k64 p0 hu a2)
    let p2 := fun hu => k77 hu p1
    let p3 := fun hu => k281 a0 hu
    let p4 := fun hu => k302 hu
    let p5 := of_not_ne (fun hu => k60 p3 p4 hu)
    let p6 := fun hu => k75 hu p5
    k2 a1 p2 p6
  have k348 : c 5 = 2 → c 42 ≠ 0 → c 8 ≠ 1 → c 29 ≠ 1 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k296 hu
    let p1 := fun hu => k114 a0 hu
    let p2 := of_not_ne (fun hu => k39 hu a3 p1)
    let p3 := fun hu => k248 p2 hu
    let p4 := fun hu => k341 hu a2 p3 a3 a4
    let p5 := of_not_ne (fun hu => k59 a1 p4 hu)
    let p6 := fun hu => k200 hu p5
    let p7 := of_not_ne (fun hu => k25 hu p0 p6)
    let p8 := fun hu => k196 p7 hu
    let p9 := fun hu => k258 hu p5
    let p10 := of_not_ne (fun hu => k41 p3 hu p9)
    let p11 := fun hu => k208 hu p10
    let p12 := fun hu => k111 a0 hu
    k29 p8 p11 p12
  have k349 : c 15 ≠ 2 → c 27 = 1 → c 28 ≠ 2 → c 47 ≠ 2 → c 33 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k346 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => k106 hu p0
    let p2 := fun hu => k236 a1 hu
    let p3 := of_not_ne (fun hu => k319 p0 a2 hu a4)
    let p4 := fun hu => k223 hu p3
    let p5 := of_not_ne (fun hu => k316 p4 hu a4)
    let p6 := fun hu => k222 p5 hu
    let p7 := of_not_ne (fun hu => k50 hu p2 p6)
    let p8 := fun hu => k156 hu p7
    let p9 := fun hu => k292 hu
    let p10 := fun hu => k306 hu p4 a4
    let p11 := of_not_ne (fun hu => k49 p9 hu p10)
    let p12 := fun hu => k154 hu p11
    let p13 := of_not_ne (fun hu => k16 p8 p12 hu)
    let p14 := fun hu => k151 p13 hu
    let p15 := fun hu => k275 p7 hu
    let p16 := fun hu => k340 hu p14 p15
    let p17 := fun hu => k347 hu p16 a3
    let p18 := fun hu => k291 hu
    let p19 := fun hu => k153 p13 hu
    let p20 := of_not_ne (fun hu => k33 p18 hu p19)
    let p21 := fun hu => k129 hu p20
    let p22 := fun hu => k134 p0 hu
    let p23 := of_not_ne (fun hu => k22 p22 hu a0)
    let p24 := fun hu => k181 p23 hu
    let p25 := fun hu => k348 hu p17 p21 p24 a3
    let p26 := of_not_ne (fun hu => k7 p1 hu p25)
    let p27 := fun hu => k110 p26 hu
    let p28 := fun hu => k88 hu p26
    let p29 := of_not_ne (fun hu => k4 hu p28 a5)
    let p30 := fun hu => k90 p29 hu
    let p31 := fun hu => k297 hu
    let p32 := of_not_ne (fun hu => k28 p30 p31 hu)
    let p33 := fun hu => k205 p32 hu
    let p34 := of_not_ne (fun hu => k29 hu p27 p33)
    let p35 := fun hu => k196 hu p34
    let p36 := fun hu => k296 hu
    let p37 := of_not_ne (fun hu => k25 p35 p36 hu)
    let p38 := fun hu => k207 p34 hu
    let p39 := fun hu => k341 hu p21 p38 p24 a3
    let p40 := of_not_ne (fun hu => k59 p17 p39 hu)
    k200 p37 p40
  have k350 : c 5 = 1 → c 21 ≠ 0 → c 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k88 hu a0
    let p1 := of_not_ne (fun hu => k4 hu p0 a2)
    let p2 := fun hu => k90 p1 hu
    let p3 := fun hu => k297 hu
    let p4 := fun hu => k110 a0 hu
    let p5 := of_not_ne (fun hu => k29 a1 p4 hu)
    let p6 := fun hu => k205 hu p5
    k28 p2 p3 p6
  have k351 : c 42 = 2 → c 8 ≠ 1 → c 42 ≠ 0 → c 16 ≠ 0 → c 5 ≠ 0 → c 47 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k296 hu
    let p1 := fun hu => k200 hu a0
    let p2 := of_not_ne (fun hu => k25 hu p0 p1)
    let p3 := fun hu => k196 p2 hu
    let p4 := fun hu => k350 hu p3 a6
    let p5 := of_not_ne (fun hu => k7 a4 p4 hu)
    let p6 := fun hu => k111 p5 hu
    let p7 := of_not_ne (fun hu => k29 p3 hu p6)
    let p8 := fun hu => k208 p7 hu
    let p9 := fun hu => k258 hu a0
    let p10 := of_not_ne (fun hu => k41 hu p8 p9)
    let p11 := fun hu => k174 hu p10
    let p12 := of_not_ne (fun hu => k348 p5 a2 a1 hu a5)
    let p13 := fun hu => k186 hu p12
    let p14 := of_not_ne (fun hu => k23 a3 p13 hu)
    let p15 := fun hu => k173 hu p14
    let p16 := of_not_ne (fun hu => k20 p11 hu p15)
    let p17 := fun hu => k178 p16 hu
    let p18 := of_not_ne (fun hu => k64 hu p17 a5)
    let p19 := fun hu => k131 hu p18
    let p20 := fun hu => k295 hu
    let p21 := fun hu => k169 hu p14
    let p22 := of_not_ne (fun hu => k19 hu p20 p21)
    let p23 := fun hu => k143 hu p22
    let p24 := fun hu => k146 hu p16
    let p25 := of_not_ne (fun hu => k14 p23 p24 hu)
    let p26 := fun hu => k125 hu p25
    k11 p19 a1 p26
  have k352 : c 16 = 2 → c 10 ≠ 2 → c 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k295 hu
    let p1 := fun hu => k169 hu a0
    let p2 := of_not_ne (fun hu => k19 hu p0 p1)
    let p3 := fun hu => k143 hu p2
    let p4 := fun hu => k173 hu a0
    let p5 := of_not_ne (fun hu => k20 a2 hu p4)
    let p6 := fun hu => k146 hu p5
    k14 p3 p6 a1
  have k353 : c 27 = 1 → c 28 ≠ 2 → c 47 ≠ 2 → c 33 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k294 hu
    let p1 := of_not_ne (fun hu => k349 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => k119 hu p1
    let p3 := of_not_ne (fun hu => k10 hu p0 p2)
    let p4 := fun hu => k120 p3 hu
    let p5 := fun hu => k236 a0 hu
    let p6 := of_not_ne (fun hu => k313 p1 hu a1)
    let p7 := of_not_ne (fun hu => k319 p6 a1 hu a3)
    let p8 := fun hu => k223 hu p7
    let p9 := of_not_ne (fun hu => k316 p8 hu a3)
    let p10 := fun hu => k222 p9 hu
    let p11 := of_not_ne (fun hu => k50 hu p5 p10)
    let p12 := fun hu => k156 hu p11
    let p13 := fun hu => k292 hu
    let p14 := fun hu => k306 hu p8 a3
    let p15 := of_not_ne (fun hu => k49 p13 hu p14)
    let p16 := fun hu => k154 hu p15
    let p17 := of_not_ne (fun hu => k16 p12 p16 hu)
    let p18 := fun hu => k151 p17 hu
    let p19 := fun hu => k275 p11 hu
    let p20 := fun hu => k340 hu p18 p19
    let p21 := fun hu => k347 hu p20 a2
    let p22 := fun hu => k291 hu
    let p23 := fun hu => k153 p17 hu
    let p24 := of_not_ne (fun hu => k33 p22 hu p23)
    let p25 := fun hu => k129 hu p24
    let p26 := fun hu => k106 hu p6
    let p27 := fun hu => k351 hu p25 p21 p4 p26 a2 a4
    let p28 := of_not_ne (fun hu => k59 p21 hu p27)
    let p29 := fun hu => k284 p28 hu
    let p30 := of_not_ne (fun hu => k64 hu p29 a2)
    let p31 := fun hu => k131 hu p30
    let p32 := of_not_ne (fun hu => k11 p31 p25 hu)
    let p33 := fun hu => k125 p32 hu
    let p34 := fun hu => k177 hu p30
    let p35 := fun hu => k352 hu p33 p34
    let p36 := of_not_ne (fun hu => k23 p4 hu p35)
    let p37 := fun hu => k186 p36 hu
    let p38 := fun hu => k182 p1 hu
    let p39 := of_not_ne (fun hu => k39 hu p37 p38)
    let p40 := of_not_ne (fun hu => k339 p28 p33 hu p37 a2)
    k248 p39 p40
  have k354 : c 27 = 2 → c 2 ≠ 0 → c 17 ≠ 1 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k189 hu a0
    let p1 := of_not_ne (fun hu => k24 hu a2 p0)
    let p2 := fun hu => k190 p1 hu
    let p3 := fun hu => k83 hu a0
    let p4 := of_not_ne (fun hu => k3 a1 hu p3)
    let p5 := fun hu => k85 p4 hu
    k48 p2 p5 a3
  have k355 : c 31 = 0 → c 5 ≠ 2 → c 29 ≠ 1 → c 28 = 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k207 hu a0
    let p1 := fun hu => k350 hu p0 a4
    let p2 := of_not_ne (fun hu => k7 hu p1 a1)
    let p3 := fun hu => k106 p2 hu
    let p4 := fun hu => k142 hu a3
    let p5 := of_not_ne (fun hu => k13 p3 hu p4)
    let p6 := fun hu => k300 hu
    let p7 := fun hu => k242 a3 hu
    let p8 := of_not_ne (fun hu => k46 hu p6 p7)
    let p9 := fun hu => k183 hu p8
    let p10 := fun hu => k248 hu a0
    let p11 := of_not_ne (fun hu => k39 p10 a2 hu)
    let p12 := fun hu => k182 hu p11
    let p13 := of_not_ne (fun hu => k22 p9 hu p12)
    k135 p5 p13
  have k356 : c 16 ≠ 0 → c 16 ≠ 2 → c 8 ≠ 1 → c 42 ≠ 0 → c 28 = 2 → c 47 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k300 hu
    let p1 := fun hu => k242 a4 hu
    let p2 := of_not_ne (fun hu => k46 hu p0 p1)
    let p3 := fun hu => k183 hu p2
    let p4 := of_not_ne (fun hu => k23 a0 hu a1)
    let p5 := fun hu => k186 p4 hu
    let p6 := fun hu => k348 hu a3 a2 p5 a5
    let p7 := fun hu => k355 hu p6 p5 a4 a6
    let p8 := fun hu => k341 hu a2 p7 p5 a5
    let p9 := of_not_ne (fun hu => k59 a3 p8 hu)
    let p10 := of_not_ne (fun hu => k351 p9 a2 a3 a0 hu a5 a6)
    let p11 := fun hu => k106 p10 hu
    let p12 := fun hu => k142 hu a4
    let p13 := of_not_ne (fun hu => k13 p11 hu p12)
    let p14 := fun hu => k135 p13 hu
    let p15 := fun hu => k112 p10 hu
    let p16 := of_not_ne (fun hu => k39 p15 p5 hu)
    let p17 := fun hu => k182 hu p16
    k22 p3 p14 p17
  have k357 : c 15 = 1 → c 8 ≠ 1 → c 42 ≠ 0 → c 28 = 2 → c 47 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k296 hu
    let p1 := fun hu => k181 a0 hu
    let p2 := fun hu => k348 hu a2 a1 p1 a4
    let p3 := fun hu => k355 hu p2 p1 a3 a5
    let p4 := fun hu => k341 hu a1 p3 p1 a4
    let p5 := of_not_ne (fun hu => k59 a2 p4 hu)
    let p6 := fun hu => k200 hu p5
    let p7 := of_not_ne (fun hu => k25 hu p0 p6)
    let p8 := fun hu => k135 hu a0
    let p9 := fun hu => k142 hu a3
    let p10 := of_not_ne (fun hu => k13 hu p8 p9)
    let p11 := fun hu => k106 hu p10
    let p12 := of_not_ne (fun hu => k7 p11 hu p2)
    let p13 := of_not_ne (fun hu => k350 p12 hu a5)
    k196 p7 p13
  have k358 : c 14 ≠ 0 → c 16 = 2 → c 8 ≠ 1 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k352 a1 hu a0)
    let p1 := fun hu => k125 hu p0
    let p2 := of_not_ne (fun hu => k11 hu a2 p1)
    let p3 := fun hu => k173 hu a1
    let p4 := of_not_ne (fun hu => k20 a0 hu p3)
    let p5 := fun hu => k178 p4 hu
    let p6 := of_not_ne (fun hu => k64 hu p5 a3)
    k131 p2 p6
  have k359 : c 27 = 1 → c 47 ≠ 2 → c 33 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k236 a0 hu
    let p1 := fun hu => k239 a0 hu
    let p2 := of_not_ne (fun hu => k353 a0 hu a1 a2 a3)
    let p3 := fun hu => k245 p2 hu
    let p4 := of_not_ne (fun hu => k52 hu p1 p3)
    let p5 := fun hu => k223 hu p4
    let p6 := of_not_ne (fun hu => k316 p5 hu a2)
    let p7 := fun hu => k222 p6 hu
    let p8 := of_not_ne (fun hu => k50 hu p0 p7)
    let p9 := fun hu => k156 hu p8
    let p10 := fun hu => k292 hu
    let p11 := fun hu => k306 hu p5 a2
    let p12 := of_not_ne (fun hu => k49 p10 hu p11)
    let p13 := fun hu => k154 hu p12
    let p14 := of_not_ne (fun hu => k16 p9 p13 hu)
    let p15 := fun hu => k151 p14 hu
    let p16 := fun hu => k275 p8 hu
    let p17 := fun hu => k340 hu p15 p16
    let p18 := fun hu => k347 hu p17 a1
    let p19 := fun hu => k294 hu
    let p20 := fun hu => k300 hu
    let p21 := fun hu => k242 p2 hu
    let p22 := of_not_ne (fun hu => k46 hu p20 p21)
    let p23 := fun hu => k183 hu p22
    let p24 := fun hu => k291 hu
    let p25 := fun hu => k153 p14 hu
    let p26 := of_not_ne (fun hu => k33 p24 hu p25)
    let p27 := fun hu => k129 hu p26
    let p28 := fun hu => k357 hu p27 p18 p2 a1 a3
    let p29 := of_not_ne (fun hu => k22 p23 p28 hu)
    let p30 := fun hu => k119 hu p29
    let p31 := of_not_ne (fun hu => k10 hu p19 p30)
    let p32 := fun hu => k120 p31 hu
    let p33 := of_not_ne (fun hu => k356 p32 hu p27 p18 p2 a1 a3)
    let p34 := of_not_ne (fun hu => k358 hu p33 p27 a1)
    let p35 := fun hu => k177 p34 hu
    let p36 := of_not_ne (fun hu => k64 p35 hu a1)
    let p37 := fun hu => k284 hu p36
    let p38 := of_not_ne (fun hu => k59 p18 p37 hu)
    let p39 := of_not_ne (fun hu => k351 p38 p27 p18 p32 hu a1 a3)
    let p40 := fun hu => k112 p39 hu
    let p41 := fun hu => k174 p34 hu
    let p42 := fun hu => k258 hu p38
    let p43 := of_not_ne (fun hu => k41 p41 hu p42)
    let p44 := fun hu => k249 hu p43
    let p45 := fun hu => k182 p29 hu
    k39 p40 p44 p45
  have k360 : c 28 = 2 → c 8 ≠ 1 → c 31 ≠ 0 → c 42 ≠ 0 → c 47 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k294 hu
    let p1 := fun hu => k300 hu
    let p2 := fun hu => k242 a0 hu
    let p3 := of_not_ne (fun hu => k46 hu p1 p2)
    let p4 := fun hu => k183 hu p3
    let p5 := fun hu => k357 hu a1 a3 a0 a4 a5
    let p6 := of_not_ne (fun hu => k22 p4 p5 hu)
    let p7 := fun hu => k119 hu p6
    let p8 := of_not_ne (fun hu => k10 hu p0 p7)
    let p9 := fun hu => k120 p8 hu
    let p10 := of_not_ne (fun hu => k356 p9 hu a1 a3 a0 a4 a5)
    let p11 := of_not_ne (fun hu => k358 hu p10 a1 a4)
    let p12 := fun hu => k177 p11 hu
    let p13 := of_not_ne (fun hu => k64 p12 hu a4)
    let p14 := fun hu => k284 hu p13
    let p15 := of_not_ne (fun hu => k59 a3 p14 hu)
    let p16 := of_not_ne (fun hu => k351 p15 a1 a3 p9 hu a4 a5)
    let p17 := fun hu => k112 p16 hu
    let p18 := fun hu => k258 hu p15
    let p19 := of_not_ne (fun hu => k41 a2 hu p18)
    let p20 := fun hu => k249 hu p19
    let p21 := fun hu => k182 p6 hu
    k39 p17 p20 p21
  have k361 : c 41 = 1 → c 27 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k194 hu a0
    let p1 := fun hu => k274 hu a2
    let p2 := of_not_ne (fun hu => k354 a1 hu p0 p1)
    let p3 := fun hu => k160 hu a0
    let p4 := fun hu => k167 hu a2
    let p5 := of_not_ne (fun hu => k18 hu p3 p4)
    k79 p2 p5
  have k362 : c 2 = 0 → c 45 ≠ 2 → c 46 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k79 a0 hu
    let p1 := fun hu => k167 hu a3
    let p2 := of_not_ne (fun hu => k18 p0 hu p1)
    let p3 := fun hu => k163 p2 hu
    let p4 := of_not_ne (fun hu => k62 hu p3 a1)
    let p5 := fun hu => k84 a0 hu
    let p6 := fun hu => k274 hu a3
    let p7 := of_not_ne (fun hu => k48 p5 hu p6)
    let p8 := fun hu => k270 p7 hu
    let p9 := of_not_ne (fun hu => k63 hu p8 a2)
    k288 p4 p9
  have k363 : c 45 ≠ 2 → c 46 ≠ 2 → c 27 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k362 hu a0 a1 a3
    let p1 := fun hu => k83 hu a2
    let p2 := of_not_ne (fun hu => k3 p0 hu p1)
    let p3 := fun hu => k80 p2 hu
    let p4 := fun hu => k167 hu a3
    let p5 := of_not_ne (fun hu => k18 hu p3 p4)
    let p6 := fun hu => k162 p5 hu
    let p7 := of_not_ne (fun hu => k62 p6 hu a0)
    let p8 := fun hu => k85 p2 hu
    let p9 := fun hu => k274 hu a3
    let p10 := of_not_ne (fun hu => k48 hu p8 p9)
    let p11 := fun hu => k269 p10 hu
    let p12 := of_not_ne (fun hu => k63 p11 hu a1)
    k289 p7 p12
  have k364 : c 5 = 0 → c 39 = 0 → c 28 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k8 a0 hu
    let p1 := fun hu => k106 a0 hu
    k345 a1 p0 p1 a2 a3
  have k365 : c 16 ≠ 0 → c 5 ≠ 0 → c 8 ≠ 1 → c 31 ≠ 0 → c 42 ≠ 0 → c 47 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k351 hu a2 a4 a0 a1 a5 a6
    let p1 := of_not_ne (fun hu => k59 a4 hu p0)
    let p2 := of_not_ne (fun hu => k341 p1 a2 a3 hu a5)
    let p3 := fun hu => k186 hu p2
    let p4 := fun hu => k284 p1 hu
    let p5 := of_not_ne (fun hu => k64 hu p4 a5)
    let p6 := fun hu => k177 hu p5
    let p7 := fun hu => k358 p6 hu a2 a5
    k23 a0 p3 p7
  have k366 : c 29 = 1 → c 15 ≠ 2 → c 39 = 0 → c 28 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k113 hu a0
    let p1 := of_not_ne (fun hu => k345 a2 p0 hu a3 a4)
    let p2 := fun hu => k181 hu a0
    let p3 := of_not_ne (fun hu => k22 hu p2 a1)
    k134 p1 p3
  have k367 : c 8 ≠ 1 → c 31 ≠ 0 → c 42 ≠ 0 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k296 hu
    let p1 := fun hu => k303 hu
    let p2 := fun hu => k324 hu a3 a4
    let p3 := fun hu => k96 hu a3
    let p4 := fun hu => k360 hu a0 a1 a2 p2 p3
    let p5 := fun hu => k266 hu a3
    let p6 := fun hu => k337 hu p4 p2 p5 p3
    let p7 := fun hu => k359 hu p2 p5 p3
    let p8 := of_not_ne (fun hu => k35 p6 p7 hu)
    let p9 := fun hu => k361 hu p8 a4
    let p10 := fun hu => k338 p9 hu a3 a4
    let p11 := of_not_ne (fun hu => k363 hu p10 p8 a4)
    let p12 := fun hu => k287 hu p11
    let p13 := of_not_ne (fun hu => k61 hu p1 p12)
    let p14 := fun hu => k246 hu p13
    let p15 := of_not_ne (fun hu => k38 p14 hu p4)
    let p16 := fun hu => k244 p15 hu
    let p17 := fun hu => k240 p8 hu
    let p18 := of_not_ne (fun hu => k52 hu p16 p17)
    let p19 := fun hu => k364 hu p18 p4 p3
    let p20 := of_not_ne (fun hu => k365 hu p19 a0 a1 a2 p2 p3)
    let p21 := fun hu => k168 hu p20
    let p22 := fun hu => k295 hu
    let p23 := of_not_ne (fun hu => k19 p21 p22 hu)
    let p24 := fun hu => k144 hu p23
    let p25 := fun hu => k120 hu p20
    let p26 := fun hu => k294 hu
    let p27 := of_not_ne (fun hu => k10 p25 p26 hu)
    let p28 := fun hu => k119 p27 hu
    let p29 := fun hu => k366 hu p28 p18 p4 p3
    let p30 := fun hu => k339 hu p24 a1 p29 p2
    let p31 := of_not_ne (fun hu => k59 a2 p30 hu)
    let p32 := fun hu => k200 hu p31
    let p33 := of_not_ne (fun hu => k25 hu p0 p32)
    let p34 := fun hu => k185 p20 hu
    let p35 := of_not_ne (fun hu => k39 p34 p29 hu)
    let p36 := fun hu => k114 hu p35
    let p37 := of_not_ne (fun hu => k7 p19 hu p36)
    let p38 := of_not_ne (fun hu => k350 p37 hu p3)
    k196 p33 p38
  have k368 : c 39 = 0 → c 8 = 1 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k292 hu
    let p1 := fun hu => k223 hu a0
    let p2 := fun hu => k306 hu p1 a2
    let p3 := of_not_ne (fun hu => k49 p0 hu p2)
    let p4 := fun hu => k154 hu p3
    let p5 := fun hu => k291 hu
    let p6 := fun hu => k129 a1 hu
    let p7 := of_not_ne (fun hu => k33 p5 p6 hu)
    let p8 := fun hu => k153 hu p7
    let p9 := of_not_ne (fun hu => k16 hu p4 p8)
    let p10 := fun hu => k156 p9 hu
    let p11 := of_not_ne (fun hu => k316 p1 hu a2)
    let p12 := fun hu => k222 p11 hu
    let p13 := of_not_ne (fun hu => k50 p10 hu p12)
    let p14 := fun hu => k238 hu a0
    let p15 := fun hu => k149 p9 hu
    let p16 := fun hu => k127 a1 hu
    let p17 := of_not_ne (fun hu => k26 p15 p16 hu)
    let p18 := fun hu => k203 p17 hu
    k308 p13 p14 p18
  have k369 : c 38 = 0 → c 11 ≠ 2 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k156 hu a0
    let p1 := of_not_ne (fun hu => k16 p0 hu a1)
    let p2 := fun hu => k292 hu
    let p3 := fun hu => k220 hu a0
    let p4 := fun hu => k306 hu p3 a2
    let p5 := of_not_ne (fun hu => k49 p2 hu p4)
    k154 p1 p5
  have k370 : c 27 ≠ 0 → c 38 ≠ 0 → c 11 ≠ 2 → c 19 ≠ 1 → c 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k35 a0 a4 hu)
    let p1 := fun hu => k237 p0 hu
    let p2 := of_not_ne (fun hu => k50 a1 hu p1)
    let p3 := fun hu => k157 hu p2
    let p4 := of_not_ne (fun hu => k16 hu p3 a2)
    let p5 := fun hu => k149 p4 hu
    let p6 := of_not_ne (fun hu => k308 p2 a0 hu)
    let p7 := fun hu => k203 hu p6
    k26 p5 a3 p7
  have k371 : c 27 = 0 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k97 hu a0
    let p1 := fun hu => k105 hu a2
    let p2 := of_not_ne (fun hu => k6 p0 hu p1)
    let p3 := fun hu => k101 p2 hu
    let p4 := fun hu => k188 hu a0
    let p5 := fun hu => k274 hu a2
    let p6 := fun hu => k323 hu p3 p4 p5
    let p7 := fun hu => k231 a0 hu
    let p8 := fun hu => k264 hu a2
    let p9 := of_not_ne (fun hu => k43 p7 hu p8)
    let p10 := fun hu => k260 p9 hu
    let p11 := fun hu => k338 p3 hu a1 a2
    k63 p6 p10 p11
  have k372 : c 28 = 2 → c 16 ≠ 2 → c 8 ≠ 1 → c 42 ≠ 0 → c 47 ≠ 2 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k356 hu a1 a2 a3 a0 a4 a5)
    let p1 := fun hu => k120 hu p0
    let p2 := fun hu => k294 hu
    let p3 := of_not_ne (fun hu => k10 p1 p2 hu)
    let p4 := fun hu => k300 hu
    let p5 := fun hu => k242 a0 hu
    let p6 := of_not_ne (fun hu => k46 hu p4 p5)
    let p7 := fun hu => k183 hu p6
    let p8 := fun hu => k357 hu a2 a3 a0 a4 a5
    let p9 := of_not_ne (fun hu => k22 p7 p8 hu)
    k119 p3 p9
  have k373 : c 8 ≠ 1 → c 42 ≠ 0 → c 48 = 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k294 hu
    let p1 := fun hu => k303 hu
    let p2 := fun hu => k371 hu a2 a3
    let p3 := fun hu => k324 hu a2 a3
    let p4 := fun hu => k266 hu a2
    let p5 := fun hu => k96 hu a2
    let p6 := fun hu => k359 hu p3 p4 p5
    let p7 := of_not_ne (fun hu => k35 p2 p6 hu)
    let p8 := fun hu => k361 hu p7 a3
    let p9 := fun hu => k338 p8 hu a2 a3
    let p10 := of_not_ne (fun hu => k363 hu p9 p7 a3)
    let p11 := fun hu => k287 hu p10
    let p12 := of_not_ne (fun hu => k61 hu p1 p11)
    let p13 := fun hu => k246 hu p12
    let p14 := of_not_ne (fun hu => k367 a0 hu a1 a2 a3)
    let p15 := fun hu => k174 hu p14
    let p16 := fun hu => k358 p15 hu a0 p3
    let p17 := fun hu => k372 hu p16 a0 a1 p3 p5
    let p18 := of_not_ne (fun hu => k38 p13 hu p17)
    let p19 := fun hu => k244 p18 hu
    let p20 := fun hu => k240 p7 hu
    let p21 := of_not_ne (fun hu => k52 hu p19 p20)
    let p22 := fun hu => k364 hu p21 p17 p5
    let p23 := fun hu => k207 hu p14
    let p24 := fun hu => k350 hu p23 p5
    let p25 := of_not_ne (fun hu => k7 p22 p24 hu)
    let p26 := of_not_ne (fun hu => k348 p25 a1 a0 hu p3)
    let p27 := of_not_ne (fun hu => k366 p26 hu p21 p17 p5)
    let p28 := fun hu => k119 hu p27
    let p29 := of_not_ne (fun hu => k10 hu p0 p28)
    let p30 := fun hu => k186 hu p26
    let p31 := of_not_ne (fun hu => k23 hu p30 p16)
    k120 p29 p31
  have k374 : c 8 = 1 → c 27 ≠ 0 → c 27 ≠ 1 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k291 hu
    let p1 := fun hu => k129 a0 hu
    let p2 := of_not_ne (fun hu => k33 p0 p1 hu)
    let p3 := fun hu => k153 hu p2
    let p4 := fun hu => k369 hu p3 a3
    let p5 := fun hu => k127 a0 hu
    k370 a1 p4 p3 p5 a2
  have k375 : c 48 = 2 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k371 hu a0 a1
    let p1 := fun hu => k324 hu a0 a1
    let p2 := fun hu => k266 hu a0
    let p3 := fun hu => k96 hu a0
    let p4 := fun hu => k359 hu p1 p2 p3
    let p5 := fun hu => k374 hu p0 p4 p2
    let p6 := of_not_ne (fun hu => k373 p5 hu a0 a1)
    let p7 := of_not_ne (fun hu => k347 p6 hu p1)
    let p8 := fun hu => k301 hu
    let p9 := of_not_ne (fun hu => k35 p0 p4 hu)
    let p10 := fun hu => k234 p9 hu
    let p11 := of_not_ne (fun hu => k47 hu p8 p10)
    let p12 := fun hu => k267 p11 hu
    let p13 := of_not_ne (fun hu => k340 p7 hu p12)
    let p14 := fun hu => k151 hu p13
    let p15 := fun hu => k369 hu p14 p2
    let p16 := fun hu => k27 hu p13
    k370 p0 p15 p14 p16 p4
  have k376 : c 27 = 1 → c 42 = 0 → c 47 ≠ 2 → c 22 ≠ 1 → c 5 ≠ 1 → c 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k359 a0 a2 hu a5)
    let p1 := fun hu => k211 hu p0
    let p2 := of_not_ne (fun hu => k30 hu a3 p1)
    let p3 := fun hu => k137 hu p2
    let p4 := fun hu => k212 p2 hu
    let p5 := fun hu => k239 a0 hu
    let p6 := of_not_ne (fun hu => k52 p4 p5 hu)
    let p7 := fun hu => k245 hu p6
    let p8 := fun hu => k313 hu p3 p7
    let p9 := fun hu => k310 hu p8 a4 p3
    let p10 := of_not_ne (fun hu => k330 a1 hu p9 p8 a2)
    let p11 := fun hu => k283 a1 hu
    let p12 := of_not_ne (fun hu => k64 p11 hu a2)
    let p13 := fun hu => k178 hu p12
    k343 p10 p13 p9 a4 p8
  have k377 : c 27 = 0 → c 47 ≠ 2 → c 3 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k304 hu
    let p1 := fun hu => k375 hu a3
    let p2 := of_not_ne (fun hu => k65 hu p0 p1)
    let p3 := fun hu => k95 hu p2
    let p4 := of_not_ne (fun hu => k4 p3 hu a2)
    let p5 := fun hu => k88 p4 hu
    let p6 := fun hu => k93 p4 hu
    let p7 := fun hu => k97 hu a0
    let p8 := fun hu => k105 hu a3
    let p9 := of_not_ne (fun hu => k6 p7 hu p8)
    let p10 := fun hu => k101 p9 hu
    let p11 := fun hu => k188 hu a0
    let p12 := fun hu => k274 hu a3
    let p13 := fun hu => k323 hu p10 p11 p12
    let p14 := fun hu => k231 a0 hu
    let p15 := fun hu => k264 hu a3
    let p16 := of_not_ne (fun hu => k43 p14 hu p15)
    let p17 := fun hu => k260 p16 hu
    let p18 := of_not_ne (fun hu => k63 p13 p17 hu)
    let p19 := fun hu => k167 hu a3
    let p20 := of_not_ne (fun hu => k322 p18 hu p10 p19)
    let p21 := fun hu => k286 hu p20
    let p22 := fun hu => k303 hu
    let p23 := of_not_ne (fun hu => k61 p21 p22 hu)
    let p24 := fun hu => k247 hu p23
    let p25 := of_not_ne (fun hu => k337 a0 p24 a1 hu a2)
    let p26 := fun hu => k211 hu p25
    let p27 := of_not_ne (fun hu => k30 hu p6 p26)
    let p28 := fun hu => k137 hu p27
    let p29 := fun hu => k313 hu p28 p24
    k336 p5 p29 p28 a0 a1
  have k378 : c 42 = 0 → c 27 ≠ 0 → c 47 ≠ 2 → c 22 ≠ 1 → c 5 ≠ 1 → c 3 ≠ 2 → c 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k347 a0 hu a2)
    let p1 := fun hu => k69 p0 hu
    let p2 := of_not_ne (fun hu => k26 p1 a6 hu)
    let p3 := fun hu => k151 hu p2
    let p4 := fun hu => k376 hu a0 a2 a3 a4 a5
    let p5 := of_not_ne (fun hu => k370 a1 hu p3 a6 p4)
    let p6 := of_not_ne (fun hu => k369 p5 p3 hu)
    let p7 := fun hu => k211 hu p6
    let p8 := of_not_ne (fun hu => k30 hu a3 p7)
    let p9 := fun hu => k212 p8 hu
    let p10 := fun hu => k220 hu p5
    let p11 := fun hu => k217 hu p6
    let p12 := of_not_ne (fun hu => k31 p10 hu p11)
    let p13 := fun hu => k224 p12 hu
    let p14 := of_not_ne (fun hu => k35 a1 p4 hu)
    let p15 := fun hu => k240 p14 hu
    k52 p9 p13 p15
  have k379 : c 11 ≠ 2 → c 42 ≠ 0 → c 47 ≠ 2 → c 8 ≠ 1 → c 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k332 hu a0 a4
    let p1 := of_not_ne (fun hu => k11 hu a3 p0)
    let p2 := fun hu => k131 p1 hu
    let p3 := of_not_ne (fun hu => k64 p2 hu a2)
    let p4 := of_not_ne (fun hu => k331 p3 hu a0 a4)
    let p5 := fun hu => k74 p4 hu
    let p6 := fun hu => k302 hu
    let p7 := fun hu => k284 hu p3
    let p8 := of_not_ne (fun hu => k59 a1 p7 hu)
    let p9 := fun hu => k282 p8 hu
    k60 p5 p6 p9
  have k380 : c 46 = 2 → c 27 = 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k361 hu a1 a2
    let p1 := fun hu => k280 hu a0
    let p2 := of_not_ne (fun hu => k58 hu p0 p1)
    let p3 := fun hu => k159 hu p2
    let p4 := fun hu => k167 hu a2
    let p5 := of_not_ne (fun hu => k18 p3 hu p4)
    let p6 := fun hu => k80 hu p5
    let p7 := fun hu => k83 hu a1
    let p8 := of_not_ne (fun hu => k3 hu p6 p7)
    let p9 := fun hu => k193 hu p2
    let p10 := fun hu => k189 hu a1
    let p11 := of_not_ne (fun hu => k24 p9 hu p10)
    let p12 := fun hu => k191 p11 hu
    let p13 := fun hu => k271 hu a0
    let p14 := of_not_ne (fun hu => k48 hu p12 p13)
    k84 p8 p14
  have k381 : c 28 = 2 → c 42 ≠ 0 → c 8 ≠ 1 → c 3 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k360 a0 a2 hu a1 a4 a3)
    let p1 := fun hu => k174 hu p0
    let p2 := of_not_ne (fun hu => k372 a0 hu a2 a1 a4 a3)
    k358 p1 p2 a2 a4
  have k382 : c 39 = 0 → c 42 ≠ 0 → c 47 ≠ 2 → c 5 ≠ 1 → c 3 ≠ 2 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k294 hu
    let p1 := fun hu => k381 hu a1 a5 a4 a2
    let p2 := fun hu => k364 hu a0 p1 a4
    let p3 := of_not_ne (fun hu => k7 p2 a3 hu)
    let p4 := of_not_ne (fun hu => k348 p3 a1 a5 hu a2)
    let p5 := of_not_ne (fun hu => k366 p4 hu a0 p1 a4)
    let p6 := fun hu => k119 hu p5
    let p7 := of_not_ne (fun hu => k10 hu p0 p6)
    let p8 := fun hu => k120 p7 hu
    let p9 := of_not_ne (fun hu => k365 p8 p2 a5 hu a1 a2 a4)
    let p10 := fun hu => k174 hu p9
    let p11 := fun hu => k186 hu p4
    let p12 := of_not_ne (fun hu => k23 p8 p11 hu)
    k358 p10 p12 a5 a2
  have k383 : c 39 = 1 → c 28 ≠ 2 → c 27 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k244 hu a0
    let p1 := of_not_ne (fun hu => k38 hu p0 a1)
    let p2 := fun hu => k246 p1 hu
    let p3 := fun hu => k303 hu
    let p4 := of_not_ne (fun hu => k61 p2 p3 hu)
    let p5 := fun hu => k287 p4 hu
    let p6 := fun hu => k239 hu a0
    let p7 := of_not_ne (fun hu => k35 a2 p6 hu)
    let p8 := fun hu => k380 hu p7 a3
    k363 p5 p8 p7 a3
  have k384 : c 47 ≠ 2 → c 3 ≠ 2 → c 8 ≠ 1 → c 19 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k292 hu
    let p1 := fun hu => k377 hu a0 a1 a4
    let p2 := fun hu => k304 hu
    let p3 := fun hu => k375 hu a4
    let p4 := of_not_ne (fun hu => k65 hu p2 p3)
    let p5 := fun hu => k95 hu p4
    let p6 := of_not_ne (fun hu => k4 p5 hu a1)
    let p7 := fun hu => k93 p6 hu
    let p8 := fun hu => k88 p6 hu
    let p9 := fun hu => k378 hu p1 a0 p7 p8 a1 a3
    let p10 := of_not_ne (fun hu => k379 hu p9 a0 a2 a3)
    let p11 := fun hu => k155 p10 hu
    let p12 := of_not_ne (fun hu => k49 p0 hu p11)
    let p13 := fun hu => k218 hu p12
    let p14 := fun hu => k382 hu p9 a0 p8 a1 a2
    let p15 := fun hu => k381 hu p9 a2 a1 a0
    let p16 := fun hu => k383 hu p15 p1 a4
    let p17 := of_not_ne (fun hu => k52 p14 p16 hu)
    let p18 := fun hu => k225 hu p17
    let p19 := of_not_ne (fun hu => k31 hu p13 p18)
    let p20 := fun hu => k240 hu p17
    let p21 := of_not_ne (fun hu => k35 p1 hu p20)
    let p22 := fun hu => k236 p21 hu
    let p23 := fun hu => k158 p10 hu
    let p24 := of_not_ne (fun hu => k50 hu p22 p23)
    k220 p19 p24
  have k385 : c 9 ≠ 0 → c 28 ≠ 2 → c 47 = 2 → c 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k313 hu a0 a1
    k317 p0 a3 a0 a2
  have k386 : c 28 ≠ 2 → c 38 ≠ 1 → c 11 ≠ 2 → c 47 = 2 → c 22 ≠ 1 → c 5 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k385 hu a0 a3 a5)
    let p1 := fun hu => k137 p0 hu
    let p2 := of_not_ne (fun hu => k30 p1 a4 hu)
    let p3 := fun hu => k211 p2 hu
    let p4 := of_not_ne (fun hu => k319 p0 a0 hu p3)
    let p5 := fun hu => k223 hu p4
    let p6 := fun hu => k307 hu a3 p3
    let p7 := of_not_ne (fun hu => k50 p6 a1 hu)
    let p8 := fun hu => k222 hu p7
    k316 p5 p8 p3
  have k387 : c 33 ≠ 2 → c 39 ≠ 2 → c 38 ≠ 1 → c 27 ≠ 0 → c 11 ≠ 2 → c 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k369 hu a4 a0
    let p1 := of_not_ne (fun hu => k50 p0 a2 hu)
    let p2 := fun hu => k222 hu p1
    let p3 := of_not_ne (fun hu => k316 hu p2 a0)
    let p4 := of_not_ne (fun hu => k370 a3 p0 a4 a5 hu)
    let p5 := fun hu => k239 p4 hu
    let p6 := of_not_ne (fun hu => k52 hu p5 a1)
    k223 p3 p6
  have k388 : c 27 ≠ 0 → c 40 ≠ 2 → c 11 ≠ 2 → c 47 = 2 → c 22 ≠ 1 → c 5 ≠ 1 → c 19 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k308 hu a0 a1
    let p1 := of_not_ne (fun hu => k386 hu p0 a2 a3 a4 a5 a7)
    let p2 := fun hu => k245 p1 hu
    let p3 := of_not_ne (fun hu => k387 hu p2 p0 a0 a2 a6)
    let p4 := fun hu => k211 hu p3
    let p5 := of_not_ne (fun hu => k30 hu a4 p4)
    let p6 := fun hu => k212 p5 hu
    let p7 := of_not_ne (fun hu => k52 p6 hu p2)
    let p8 := fun hu => k224 hu p7
    let p9 := fun hu => k217 hu p3
    let p10 := of_not_ne (fun hu => k31 hu p8 p9)
    let p11 := fun hu => k239 hu p7
    let p12 := of_not_ne (fun hu => k370 a0 hu a2 a6 p11)
    k220 p10 p12
  have k389 : c 3 ≠ 2 → c 8 ≠ 1 → c 19 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k384 hu a0 a1 a2 a3)
    let p1 := fun hu => k133 hu p0
    let p2 := of_not_ne (fun hu => k11 hu a1 p1)
    let p3 := fun hu => k126 p2 hu
    let p4 := of_not_ne (fun hu => k26 p3 a2 hu)
    let p5 := fun hu => k203 p4 hu
    let p6 := fun hu => k151 hu p4
    let p7 := fun hu => k304 hu
    let p8 := fun hu => k375 hu a3
    let p9 := of_not_ne (fun hu => k65 hu p7 p8)
    let p10 := fun hu => k95 hu p9
    let p11 := of_not_ne (fun hu => k4 p10 hu a0)
    let p12 := fun hu => k93 p11 hu
    let p13 := fun hu => k88 p11 hu
    let p14 := fun hu => k265 hu p9
    let p15 := of_not_ne (fun hu => k388 hu p5 p6 p0 p12 p13 a2 p14)
    let p16 := fun hu => k97 hu p15
    let p17 := fun hu => k105 hu a3
    let p18 := of_not_ne (fun hu => k6 p16 hu p17)
    let p19 := fun hu => k101 p18 hu
    let p20 := fun hu => k188 hu p15
    let p21 := fun hu => k274 hu a3
    let p22 := fun hu => k323 hu p19 p20 p21
    let p23 := fun hu => k231 p15 hu
    let p24 := fun hu => k264 hu a3
    let p25 := of_not_ne (fun hu => k43 p23 hu p24)
    let p26 := fun hu => k260 p25 hu
    let p27 := of_not_ne (fun hu => k63 p22 p26 hu)
    let p28 := fun hu => k167 hu a3
    let p29 := of_not_ne (fun hu => k322 p27 hu p19 p28)
    let p30 := fun hu => k286 hu p29
    let p31 := fun hu => k303 hu
    let p32 := of_not_ne (fun hu => k61 p30 p31 hu)
    let p33 := fun hu => k247 hu p32
    let p34 := of_not_ne (fun hu => k385 hu p33 p0 p13)
    let p35 := fun hu => k137 p34 hu
    let p36 := of_not_ne (fun hu => k30 p35 p12 hu)
    let p37 := fun hu => k238 p15 hu
    let p38 := of_not_ne (fun hu => k319 p34 p33 p37 hu)
    k211 p36 p38
  have k390 : c 5 ≠ 1 → c 47 = 2 → c 28 ≠ 2 → c 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k7 hu a0 a3)
    let p1 := fun hu => k106 p0 hu
    let p2 := fun hu => k313 hu p1 a2
    k317 p2 a0 p1 a1
  have k391 : c 47 = 2 → c 10 ≠ 0 → c 28 ≠ 2 → c 3 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k89 a3 hu
    let p1 := of_not_ne (fun hu => k390 hu a0 a2 p0)
    let p2 := fun hu => k113 p1 hu
    let p3 := fun hu => k179 hu a0
    let p4 := fun hu => k309 hu a1 p3
    let p5 := fun hu => k297 hu
    let p6 := fun hu => k91 a3 hu
    let p7 := of_not_ne (fun hu => k28 hu p5 p6)
    let p8 := fun hu => k204 p7 hu
    let p9 := fun hu => k110 p1 hu
    let p10 := of_not_ne (fun hu => k29 p8 p9 hu)
    let p11 := fun hu => k209 p10 hu
    let p12 := fun hu => k327 hu p11 p8
    let p13 := fun hu => k285 hu a0
    let p14 := of_not_ne (fun hu => k59 p12 hu p13)
    let p15 := fun hu => k257 hu p14
    let p16 := fun hu => k312 hu p4 p15 p3
    let p17 := of_not_ne (fun hu => k39 hu p2 p16)
    let p18 := of_not_ne (fun hu => k41 hu p15 p11)
    k248 p17 p18
  have k392 : c 27 = 0 → c 28 ≠ 2 → c 3 = 2 → c 8 ≠ 1 → c 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k335 a4 hu a0
    let p1 := of_not_ne (fun hu => k11 hu a3 p0)
    let p2 := fun hu => k123 p1 hu
    let p3 := fun hu => k126 p1 hu
    let p4 := of_not_ne (fun hu => k26 p3 a4 hu)
    let p5 := fun hu => k151 hu p4
    let p6 := fun hu => k391 hu p2 a1 a2
    let p7 := of_not_ne (fun hu => k379 p5 hu p6 a3 a4)
    let p8 := fun hu => k297 hu
    let p9 := fun hu => k91 a2 hu
    let p10 := of_not_ne (fun hu => k28 hu p8 p9)
    let p11 := fun hu => k204 p10 hu
    let p12 := of_not_ne (fun hu => k327 p7 hu p11)
    let p13 := fun hu => k176 hu p12
    let p14 := fun hu => k309 hu p2 p13
    let p15 := fun hu => k199 hu p7
    let p16 := fun hu => k296 hu
    let p17 := of_not_ne (fun hu => k25 p15 p16 hu)
    let p18 := fun hu => k197 p17 hu
    let p19 := of_not_ne (fun hu => k29 p11 hu p18)
    let p20 := fun hu => k110 hu p19
    let p21 := fun hu => k89 a2 hu
    let p22 := of_not_ne (fun hu => k7 hu p20 p21)
    let p23 := fun hu => k112 p22 hu
    let p24 := fun hu => k106 p22 hu
    let p25 := fun hu => k313 hu p24 a1
    let p26 := fun hu => k42 hu p12
    k314 p14 p23 p25 p26 p13
  have k393 : c 39 = 2 → c 23 ≠ 1 → c 15 ≠ 2 → c 29 ≠ 0 → c 47 ≠ 2 → c 27 ≠ 0 → c 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k225 hu a0
    let p1 := of_not_ne (fun hu => k31 hu a1 p0)
    let p2 := fun hu => k220 p1 hu
    let p3 := fun hu => k240 hu a0
    let p4 := of_not_ne (fun hu => k35 a5 hu p3)
    let p5 := fun hu => k236 p4 hu
    k344 p2 a6 a3 a2 p5 a4
  have k394 : c 5 = 0 → c 47 ≠ 2 → c 39 ≠ 1 → c 27 ≠ 0 → c 28 ≠ 2 → c 21 ≠ 0 → c 22 ≠ 2 → c 8 ≠ 1 → c 19 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k292 hu
    let p1 := fun hu => k112 a0 hu
    let p2 := fun hu => k106 a0 hu
    let p3 := fun hu => k313 hu p2 a4
    let p4 := fun hu => k330 hu a5 p1 p3 a1
    let p5 := of_not_ne (fun hu => k379 hu p4 a1 a7 a8)
    let p6 := fun hu => k155 p5 hu
    let p7 := of_not_ne (fun hu => k49 p0 hu p6)
    let p8 := fun hu => k218 hu p7
    let p9 := fun hu => k393 hu p8 p3 p1 a1 a3 a5
    let p10 := of_not_ne (fun hu => k52 hu a2 p9)
    let p11 := fun hu => k212 hu p10
    let p12 := of_not_ne (fun hu => k30 p11 hu a6)
    let p13 := fun hu => k210 p12 hu
    let p14 := fun hu => k223 hu p10
    let p15 := of_not_ne (fun hu => k31 p14 p8 hu)
    let p16 := fun hu => k217 p15 hu
    k44 a9 p13 p16
  have k395 : c 39 = 0 → c 23 ≠ 1 → c 22 ≠ 2 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k212 hu a0
    let p1 := of_not_ne (fun hu => k30 p0 hu a2)
    let p2 := fun hu => k210 p1 hu
    let p3 := fun hu => k223 hu a0
    let p4 := of_not_ne (fun hu => k31 p3 a1 hu)
    let p5 := fun hu => k217 p4 hu
    k44 a3 p2 p5
  have k396 : c 11 = 2 → c 39 ≠ 1 → c 27 ≠ 0 → c 22 ≠ 2 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k292 hu
    let p1 := fun hu => k155 a0 hu
    let p2 := of_not_ne (fun hu => k49 p0 hu p1)
    let p3 := fun hu => k218 hu p2
    let p4 := fun hu => k395 hu p3 a3 a4
    let p5 := of_not_ne (fun hu => k52 p4 a1 hu)
    let p6 := fun hu => k225 hu p5
    let p7 := of_not_ne (fun hu => k31 hu p3 p6)
    let p8 := fun hu => k220 p7 hu
    let p9 := fun hu => k240 hu p5
    let p10 := of_not_ne (fun hu => k35 a2 hu p9)
    let p11 := fun hu => k236 p10 hu
    let p12 := fun hu => k158 a0 hu
    k50 p8 p11 p12
  have k397 : c 28 ≠ 2 → c 8 ≠ 1 → c 19 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k389 hu a1 a2 a3)
    let p1 := fun hu => k392 hu a0 p0 a1 a2
    let p2 := fun hu => k383 hu a0 p1 a3
    let p3 := fun hu => k94 p0 hu
    let p4 := fun hu => k304 hu
    let p5 := fun hu => k375 hu a3
    let p6 := of_not_ne (fun hu => k65 hu p4 p5)
    let p7 := fun hu => k265 hu p6
    let p8 := fun hu => k396 hu p2 p1 p3 p7
    let p9 := fun hu => k332 hu p8 a2
    let p10 := of_not_ne (fun hu => k11 hu a1 p9)
    let p11 := fun hu => k123 p10 hu
    let p12 := fun hu => k391 hu p11 a0 p0
    let p13 := of_not_ne (fun hu => k379 p8 hu p12 a1 a2)
    let p14 := fun hu => k297 hu
    let p15 := fun hu => k91 p0 hu
    let p16 := of_not_ne (fun hu => k28 hu p14 p15)
    let p17 := fun hu => k204 p16 hu
    let p18 := fun hu => k394 hu p12 p2 p1 a0 p17 p3 a1 a2 p7
    let p19 := fun hu => k89 p0 hu
    let p20 := of_not_ne (fun hu => k7 p18 hu p19)
    let p21 := fun hu => k110 p20 hu
    let p22 := of_not_ne (fun hu => k29 p17 p21 hu)
    let p23 := fun hu => k209 p22 hu
    k327 p13 p23 p17
  have k398 : c 39 ≠ 1 → c 39 ≠ 2 → c 9 ≠ 2 → c 21 ≠ 0 → c 22 ≠ 2 → c 5 ≠ 2 → c 8 ≠ 1 → c 19 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k52 hu a0 a1)
    let p1 := fun hu => k212 hu p0
    let p2 := of_not_ne (fun hu => k30 p1 hu a4)
    let p3 := fun hu => k138 hu p2
    let p4 := of_not_ne (fun hu => k13 hu p3 a2)
    let p5 := fun hu => k106 hu p4
    let p6 := of_not_ne (fun hu => k7 p5 hu a5)
    let p7 := fun hu => k113 p6 hu
    let p8 := fun hu => k238 hu p0
    let p9 := fun hu => k396 hu a0 p8 a4 a8
    let p10 := fun hu => k332 hu p9 a7
    let p11 := of_not_ne (fun hu => k11 hu a6 p10)
    let p12 := fun hu => k123 p11 hu
    let p13 := fun hu => k110 p6 hu
    let p14 := of_not_ne (fun hu => k29 a3 p13 hu)
    let p15 := fun hu => k209 p14 hu
    let p16 := fun hu => k327 hu p15 a3
    let p17 := of_not_ne (fun hu => k379 p9 p16 hu a6 a7)
    let p18 := fun hu => k179 hu p17
    let p19 := fun hu => k309 hu p12 p18
    let p20 := fun hu => k285 hu p17
    let p21 := of_not_ne (fun hu => k59 p16 hu p20)
    let p22 := fun hu => k257 hu p21
    let p23 := fun hu => k312 hu p19 p22 p18
    let p24 := of_not_ne (fun hu => k39 hu p7 p23)
    let p25 := of_not_ne (fun hu => k41 hu p22 p15)
    k248 p24 p25
  have k399 : c 27 = 0 → c 45 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k97 hu a0
    let p1 := fun hu => k105 hu a2
    let p2 := of_not_ne (fun hu => k6 p0 hu p1)
    let p3 := fun hu => k101 p2 hu
    let p4 := fun hu => k188 hu a0
    let p5 := fun hu => k274 hu a2
    let p6 := fun hu => k323 hu p3 p4 p5
    let p7 := fun hu => k231 a0 hu
    let p8 := fun hu => k264 hu a2
    let p9 := of_not_ne (fun hu => k43 p7 hu p8)
    let p10 := fun hu => k260 p9 hu
    let p11 := fun hu => k167 hu a2
    let p12 := fun hu => k322 hu a1 p3 p11
    k63 p6 p10 p12
  have k400 : c 47 = 2 → c 27 ≠ 0 → c 5 ≠ 1 → c 22 ≠ 1 → c 8 ≠ 1 → c 19 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k133 hu a0
    let p1 := of_not_ne (fun hu => k11 hu a4 p0)
    let p2 := fun hu => k126 p1 hu
    let p3 := of_not_ne (fun hu => k26 p2 a5 hu)
    let p4 := fun hu => k203 p3 hu
    let p5 := fun hu => k151 hu p3
    k388 a1 p4 p5 a0 a3 a2 a5 a6
  have k401 : c 8 ≠ 1 → c 19 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k303 hu
    let p1 := of_not_ne (fun hu => k397 hu a0 a1 a2)
    let p2 := fun hu => k247 p1 hu
    let p3 := of_not_ne (fun hu => k61 hu p0 p2)
    let p4 := fun hu => k286 p3 hu
    let p5 := fun hu => k399 hu p4 a2
    let p6 := fun hu => k294 hu
    let p7 := fun hu => k300 hu
    let p8 := fun hu => k242 p1 hu
    let p9 := of_not_ne (fun hu => k46 hu p7 p8)
    let p10 := fun hu => k183 hu p9
    let p11 := fun hu => k245 p1 hu
    let p12 := fun hu => k142 hu p1
    let p13 := fun hu => k297 hu
    let p14 := of_not_ne (fun hu => k389 hu a0 a1 a2)
    let p15 := fun hu => k91 p14 hu
    let p16 := of_not_ne (fun hu => k28 hu p13 p15)
    let p17 := fun hu => k204 p16 hu
    let p18 := fun hu => k94 p14 hu
    let p19 := fun hu => k89 p14 hu
    let p20 := fun hu => k304 hu
    let p21 := fun hu => k375 hu a2
    let p22 := of_not_ne (fun hu => k65 hu p20 p21)
    let p23 := fun hu => k265 hu p22
    let p24 := of_not_ne (fun hu => k398 hu p11 p12 p17 p18 p19 a0 a1 p23)
    let p25 := fun hu => k213 hu p24
    let p26 := of_not_ne (fun hu => k30 hu p25 p18)
    let p27 := fun hu => k137 hu p26
    let p28 := of_not_ne (fun hu => k13 p27 hu p12)
    let p29 := fun hu => k135 p28 hu
    let p30 := of_not_ne (fun hu => k22 p10 p29 hu)
    let p31 := fun hu => k119 hu p30
    let p32 := of_not_ne (fun hu => k10 hu p6 p31)
    let p33 := fun hu => k120 p32 hu
    let p34 := fun hu => k107 hu p28
    let p35 := of_not_ne (fun hu => k7 hu p34 p19)
    let p36 := fun hu => k112 p35 hu
    let p37 := fun hu => k182 p30 hu
    let p38 := of_not_ne (fun hu => k39 p36 hu p37)
    let p39 := fun hu => k186 hu p38
    let p40 := of_not_ne (fun hu => k23 p33 p39 hu)
    let p41 := fun hu => k400 hu p5 p34 p25 a0 a1 p23
    let p42 := of_not_ne (fun hu => k358 hu p40 a0 p41)
    let p43 := fun hu => k177 p42 hu
    let p44 := of_not_ne (fun hu => k64 p43 hu p41)
    let p45 := fun hu => k284 hu p44
    let p46 := fun hu => k174 p42 hu
    let p47 := fun hu => k249 p38 hu
    let p48 := of_not_ne (fun hu => k41 p46 p47 hu)
    let p49 := fun hu => k258 p48 hu
    let p50 := of_not_ne (fun hu => k59 hu p45 p49)
    let p51 := of_not_ne (fun hu => k347 p50 hu p41)
    let p52 := fun hu => k301 hu
    let p53 := fun hu => k239 hu p24
    let p54 := of_not_ne (fun hu => k35 p5 p53 hu)
    let p55 := fun hu => k234 p54 hu
    let p56 := of_not_ne (fun hu => k47 hu p52 p55)
    let p57 := fun hu => k267 p56 hu
    let p58 := of_not_ne (fun hu => k340 p51 hu p57)
    let p59 := fun hu => k151 hu p58
    let p60 := of_not_ne (fun hu => k370 p5 hu p59 a1 p53)
    let p61 := fun hu => k220 hu p60
    let p62 := fun hu => k224 hu p24
    let p63 := fun hu => k203 p58 hu
    let p64 := fun hu => k308 hu p5 p63
    let p65 := of_not_ne (fun hu => k387 hu p11 p64 p5 p59 a1)
    let p66 := fun hu => k217 hu p65
    k31 p61 p62 p66
  have k402 : c 39 = 1 → c 27 ≠ 0 → c 8 = 1 → c 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k224 hu a0
    let p1 := fun hu => k239 hu a0
    let p2 := of_not_ne (fun hu => k374 a2 a1 p1 hu)
    let p3 := fun hu => k217 hu p2
    let p4 := of_not_ne (fun hu => k31 hu p0 p3)
    let p5 := fun hu => k291 hu
    let p6 := fun hu => k129 a2 hu
    let p7 := of_not_ne (fun hu => k33 p5 p6 hu)
    let p8 := fun hu => k153 hu p7
    let p9 := of_not_ne (fun hu => k370 a1 hu p8 a3 p1)
    k220 p4 p9
  have k403 : c 22 = 0 → c 5 ≠ 1 → c 39 ≠ 1 → c 47 = 0 → c 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k137 hu a0
    let p1 := fun hu => k212 a0 hu
    let p2 := of_not_ne (fun hu => k52 p1 a2 hu)
    let p3 := fun hu => k245 hu p2
    let p4 := fun hu => k313 hu p0 p3
    let p5 := of_not_ne (fun hu => k333 a3 a4 hu p4)
    k310 p5 p4 a1 p0
  have k404 : c 22 = 2 → c 27 ≠ 0 → c 47 ≠ 2 → c 8 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k211 a0 hu
    let p1 := fun hu => k94 hu a0
    let p2 := fun hu => k359 hu a2 p0 p1
    k374 a3 a1 p2 p0
  have k405 : c 5 ≠ 1 → c 22 ≠ 2 → c 39 ≠ 1 → c 47 = 0 → c 8 = 1 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k12 a4 hu
    let p1 := fun hu => k403 hu a0 a2 a3 p0
    let p2 := of_not_ne (fun hu => k30 p1 hu a1)
    let p3 := fun hu => k93 hu p2
    let p4 := of_not_ne (fun hu => k4 a5 p3 hu)
    let p5 := fun hu => k89 p4 hu
    let p6 := of_not_ne (fun hu => k7 hu a0 p5)
    let p7 := fun hu => k106 p6 hu
    let p8 := fun hu => k138 hu p2
    let p9 := of_not_ne (fun hu => k13 p7 p8 hu)
    let p10 := fun hu => k315 hu p0
    let p11 := fun hu => k124 a4 hu
    let p12 := of_not_ne (fun hu => k14 p10 p11 hu)
    let p13 := fun hu => k147 p12 hu
    let p14 := fun hu => k309 hu p10 p13
    let p15 := fun hu => k112 p6 hu
    let p16 := fun hu => k177 hu a3
    let p17 := of_not_ne (fun hu => k20 p16 hu p13)
    let p18 := fun hu => k175 p17 hu
    let p19 := of_not_ne (fun hu => k314 p14 p15 hu p18 p13)
    k136 p9 p19
  have k406 : c 5 = 1 → c 29 ≠ 2 → c 31 ≠ 1 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k297 hu
    let p1 := fun hu => k88 hu a0
    let p2 := of_not_ne (fun hu => k4 a3 p1 hu)
    let p3 := fun hu => k91 p2 hu
    let p4 := of_not_ne (fun hu => k28 hu p0 p3)
    let p5 := fun hu => k204 p4 hu
    let p6 := fun hu => k110 a0 hu
    let p7 := fun hu => k113 a0 hu
    let p8 := of_not_ne (fun hu => k39 hu p7 a1)
    let p9 := fun hu => k248 p8 hu
    let p10 := of_not_ne (fun hu => k41 p9 a2 hu)
    let p11 := fun hu => k209 hu p10
    k29 p5 p6 p11
  have k407 : c 22 ≠ 2 → c 47 ≠ 2 → c 19 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k401 hu a2 a3)
    let p1 := fun hu => k12 p0 hu
    let p2 := fun hu => k315 hu p1
    let p3 := fun hu => k124 p0 hu
    let p4 := of_not_ne (fun hu => k14 p2 p3 hu)
    let p5 := fun hu => k147 p4 hu
    let p6 := fun hu => k309 hu p2 p5
    let p7 := fun hu => k132 p0 hu
    let p8 := of_not_ne (fun hu => k64 hu p7 a1)
    let p9 := fun hu => k177 hu p8
    let p10 := of_not_ne (fun hu => k20 p9 hu p5)
    let p11 := fun hu => k175 p10 hu
    let p12 := fun hu => k312 hu p6 p11 p5
    let p13 := fun hu => k304 hu
    let p14 := fun hu => k375 hu a3
    let p15 := of_not_ne (fun hu => k65 hu p13 p14)
    let p16 := fun hu => k95 hu p15
    let p17 := fun hu => k406 hu p12 p11 p16
    let p18 := of_not_ne (fun hu => k405 p17 a0 hu p8 p0 p16)
    let p19 := fun hu => k213 hu p18
    let p20 := of_not_ne (fun hu => k30 hu p19 a0)
    let p21 := fun hu => k137 hu p20
    let p22 := of_not_ne (fun hu => k402 p18 hu p0 a2)
    let p23 := of_not_ne (fun hu => k336 p17 hu p21 p22 a1)
    let p24 := of_not_ne (fun hu => k313 p23 p21 hu)
    let p25 := of_not_ne (fun hu => k399 p22 hu a3)
    let p26 := fun hu => k286 hu p25
    let p27 := fun hu => k303 hu
    let p28 := of_not_ne (fun hu => k61 p26 p27 hu)
    k247 p24 p28
  have k408 : c 47 ≠ 2 → c 19 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k401 hu a1 a2)
    let p1 := of_not_ne (fun hu => k407 hu a0 a1 a2)
    let p2 := fun hu => k211 p1 hu
    let p3 := fun hu => k94 hu p1
    let p4 := fun hu => k359 hu a0 p2 p3
    let p5 := of_not_ne (fun hu => k374 p0 hu p4 p2)
    k377 p5 a0 p3 a2
  have k409 : c 22 = 2 → c 19 ≠ 1 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k408 hu a1 a2)
    let p1 := fun hu => k211 a0 hu
    let p2 := fun hu => k307 hu p0 p1
    let p3 := fun hu => k291 hu
    let p4 := of_not_ne (fun hu => k401 hu a1 a2)
    let p5 := fun hu => k129 p4 hu
    let p6 := of_not_ne (fun hu => k33 p3 p5 hu)
    let p7 := fun hu => k153 hu p6
    let p8 := fun hu => k368 hu p4 p1
    let p9 := fun hu => k214 a0 hu
    let p10 := of_not_ne (fun hu => k52 p8 hu p9)
    let p11 := fun hu => k239 hu p10
    let p12 := of_not_ne (fun hu => k370 hu p2 p7 a1 p11)
    let p13 := of_not_ne (fun hu => k399 p12 hu a2)
    let p14 := fun hu => k286 hu p13
    let p15 := fun hu => k303 hu
    let p16 := of_not_ne (fun hu => k61 p14 p15 hu)
    let p17 := fun hu => k247 hu p16
    let p18 := fun hu => k319 hu p17 p8 p1
    let p19 := fun hu => k304 hu
    let p20 := fun hu => k375 hu a2
    let p21 := of_not_ne (fun hu => k65 hu p19 p20)
    let p22 := fun hu => k95 hu p21
    let p23 := fun hu => k94 hu a0
    let p24 := of_not_ne (fun hu => k4 p22 hu p23)
    let p25 := fun hu => k88 p24 hu
    k385 p18 p17 p0 p25
  have k410 : c 28 ≠ 2 → c 22 ≠ 2 → c 47 = 2 → c 10 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k391 a2 a3 a0 hu
    let p1 := of_not_ne (fun hu => k4 a4 hu p0)
    let p2 := fun hu => k88 p1 hu
    let p3 := of_not_ne (fun hu => k385 hu a0 a2 p2)
    let p4 := fun hu => k93 p1 hu
    let p5 := of_not_ne (fun hu => k30 hu p4 a1)
    k137 p3 p5
  have k411 : c 19 ≠ 1 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k409 hu a0 a1
    let p2 := of_not_ne (fun hu => k408 hu a0 a1)
    let p3 := of_not_ne (fun hu => k401 hu a0 a1)
    let p4 := fun hu => k12 p3 hu
    let p5 := fun hu => k315 hu p4
    let p6 := fun hu => k304 hu
    let p7 := fun hu => k375 hu a1
    let p8 := of_not_ne (fun hu => k65 hu p6 p7)
    let p9 := fun hu => k95 hu p8
    let p10 := of_not_ne (fun hu => k410 hu p1 p2 p5 p9)
    let p11 := fun hu => k247 p10 hu
    let p12 := of_not_ne (fun hu => k61 hu p0 p11)
    let p13 := fun hu => k286 p12 hu
    let p14 := fun hu => k399 hu p13 a1
    let p15 := fun hu => k402 hu p14 p3 a0
    let p16 := fun hu => k245 p10 hu
    let p17 := of_not_ne (fun hu => k52 hu p15 p16)
    let p18 := fun hu => k212 hu p17
    let p19 := of_not_ne (fun hu => k30 p18 hu p1)
    let p20 := fun hu => k138 hu p19
    let p21 := fun hu => k142 hu p10
    let p22 := of_not_ne (fun hu => k13 hu p20 p21)
    let p23 := fun hu => k106 hu p22
    let p24 := fun hu => k93 hu p19
    let p25 := of_not_ne (fun hu => k4 p9 p24 hu)
    let p26 := fun hu => k89 p25 hu
    let p27 := of_not_ne (fun hu => k7 p23 hu p26)
    let p28 := fun hu => k179 hu p2
    let p29 := fun hu => k309 hu p5 p28
    let p30 := fun hu => k297 hu
    let p31 := fun hu => k91 p25 hu
    let p32 := of_not_ne (fun hu => k28 hu p30 p31)
    let p33 := fun hu => k204 p32 hu
    let p34 := fun hu => k110 p27 hu
    let p35 := of_not_ne (fun hu => k29 p33 p34 hu)
    let p36 := fun hu => k209 p35 hu
    let p37 := fun hu => k327 hu p36 p33
    let p38 := fun hu => k285 hu p2
    let p39 := of_not_ne (fun hu => k59 p37 hu p38)
    let p40 := fun hu => k257 hu p39
    let p41 := fun hu => k312 hu p29 p40 p28
    k406 p27 p41 p40 p9
  have k412 : c 47 = 2 → c 22 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k303 hu
    let p1 := fun hu => k133 hu a0
    let p2 := fun hu => k315 hu p1
    let p3 := fun hu => k304 hu
    let p4 := fun hu => k324 a0 hu a2
    let p5 := of_not_ne (fun hu => k65 hu p3 p4)
    let p6 := fun hu => k95 hu p5
    let p7 := of_not_ne (fun hu => k410 hu a1 a0 p2 p6)
    let p8 := fun hu => k247 p7 hu
    let p9 := of_not_ne (fun hu => k61 hu p0 p8)
    let p10 := fun hu => k286 p9 hu
    let p11 := fun hu => k399 hu p10 a2
    let p12 := of_not_ne (fun hu => k411 hu a2)
    let p13 := fun hu => k70 hu p12
    let p14 := fun hu => k78 hu a0
    let p15 := of_not_ne (fun hu => k2 hu p13 p14)
    let p16 := fun hu => k27 p12 hu
    let p17 := of_not_ne (fun hu => k340 p15 p16 hu)
    let p18 := fun hu => k267 hu p17
    let p19 := fun hu => k301 hu
    let p20 := of_not_ne (fun hu => k47 p18 p19 hu)
    let p21 := fun hu => k234 hu p20
    let p22 := of_not_ne (fun hu => k35 p11 hu p21)
    let p23 := fun hu => k239 p22 hu
    let p24 := fun hu => k245 p7 hu
    let p25 := of_not_ne (fun hu => k52 hu p23 p24)
    let p26 := fun hu => k212 hu p25
    let p27 := of_not_ne (fun hu => k30 p26 hu a1)
    let p28 := fun hu => k138 hu p27
    let p29 := fun hu => k142 hu p7
    let p30 := of_not_ne (fun hu => k13 hu p28 p29)
    let p31 := fun hu => k106 hu p30
    let p32 := fun hu => k93 hu p27
    let p33 := of_not_ne (fun hu => k4 p6 p32 hu)
    let p34 := fun hu => k89 p33 hu
    let p35 := of_not_ne (fun hu => k7 p31 hu p34)
    let p36 := fun hu => k179 hu a0
    let p37 := fun hu => k309 hu p2 p36
    let p38 := fun hu => k297 hu
    let p39 := fun hu => k91 p33 hu
    let p40 := of_not_ne (fun hu => k28 hu p38 p39)
    let p41 := fun hu => k204 p40 hu
    let p42 := fun hu => k110 p35 hu
    let p43 := of_not_ne (fun hu => k29 p41 p42 hu)
    let p44 := fun hu => k209 p43 hu
    let p45 := fun hu => k327 hu p44 p41
    let p46 := fun hu => k285 hu a0
    let p47 := of_not_ne (fun hu => k59 p45 hu p46)
    let p48 := fun hu => k257 hu p47
    let p49 := fun hu => k312 hu p37 p48 p36
    k406 p35 p49 p48 p6
  have k413 : c 1 = 0 → c 42 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k76 a0 hu
    let p1 := of_not_ne (fun hu => k64 p0 hu a2)
    let p2 := fun hu => k284 hu p1
    let p3 := fun hu => k74 a0 hu
    let p4 := fun hu => k302 hu
    let p5 := of_not_ne (fun hu => k60 p3 p4 hu)
    let p6 := fun hu => k282 hu p5
    k59 a1 p2 p6
  have k414 : c 39 ≠ 1 → c 40 = 2 → c 22 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k301 hu
    let p1 := fun hu => k268 hu a1
    let p2 := of_not_ne (fun hu => k47 hu p0 p1)
    let p3 := fun hu => k233 hu p2
    let p4 := of_not_ne (fun hu => k411 hu a3)
    let p5 := fun hu => k150 hu p4
    let p6 := fun hu => k304 hu
    let p7 := fun hu => k375 hu a3
    let p8 := of_not_ne (fun hu => k65 hu p6 p7)
    let p9 := fun hu => k265 hu p8
    let p10 := fun hu => k396 hu a0 p3 a2 p9
    let p11 := of_not_ne (fun hu => k16 hu p5 p10)
    let p12 := fun hu => k156 p11 hu
    let p13 := fun hu => k277 hu a1
    let p14 := of_not_ne (fun hu => k50 p12 hu p13)
    let p15 := fun hu => k236 hu p14
    let p16 := of_not_ne (fun hu => k35 p3 p15 hu)
    let p17 := fun hu => k221 hu p14
    let p18 := fun hu => k395 hu p17 a2 p9
    let p19 := of_not_ne (fun hu => k52 p18 a0 hu)
    k240 p16 p19
  have k415 : c 5 = 1 → c 21 ≠ 0 → c 22 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k299 hu
    let p1 := fun hu => k110 a0 hu
    let p2 := of_not_ne (fun hu => k29 a1 p1 hu)
    let p3 := fun hu => k209 p2 hu
    let p4 := fun hu => k327 hu p3 a1
    let p5 := fun hu => k412 hu a2 a3
    let p6 := fun hu => k413 hu p4 p5
    let p7 := of_not_ne (fun hu => k411 hu a3)
    let p8 := fun hu => k70 hu p7
    let p9 := of_not_ne (fun hu => k2 p6 p8 hu)
    let p10 := fun hu => k73 p9 hu
    let p11 := of_not_ne (fun hu => k34 hu p0 p10)
    let p12 := fun hu => k229 p11 hu
    let p13 := fun hu => k202 p7 hu
    let p14 := of_not_ne (fun hu => k56 p12 p13 hu)
    let p15 := of_not_ne (fun hu => k414 hu p14 a2 a3)
    let p16 := fun hu => k213 hu p15
    let p17 := of_not_ne (fun hu => k30 hu p16 a2)
    let p18 := fun hu => k137 hu p17
    let p19 := fun hu => k107 a0 hu
    let p20 := fun hu => k301 hu
    let p21 := fun hu => k268 hu p14
    let p22 := of_not_ne (fun hu => k47 hu p20 p21)
    let p23 := fun hu => k233 hu p22
    let p24 := of_not_ne (fun hu => k383 p15 hu p23 a3)
    let p25 := fun hu => k142 hu p24
    k13 p18 p19 p25
  have k416 : c 39 = 1 → c 27 ≠ 0 → c 5 = 0 → c 47 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k411 hu a4)
    let p1 := fun hu => k27 p0 hu
    let p2 := fun hu => k301 hu
    let p3 := fun hu => k239 hu a0
    let p4 := of_not_ne (fun hu => k35 a1 p3 hu)
    let p5 := fun hu => k234 p4 hu
    let p6 := of_not_ne (fun hu => k47 hu p2 p5)
    let p7 := fun hu => k267 p6 hu
    let p8 := fun hu => k340 hu p1 p7
    let p9 := fun hu => k347 hu p8 a3
    let p10 := fun hu => k294 hu
    let p11 := fun hu => k300 hu
    let p12 := of_not_ne (fun hu => k383 a0 hu a1 a4)
    let p13 := fun hu => k242 p12 hu
    let p14 := of_not_ne (fun hu => k46 hu p11 p13)
    let p15 := fun hu => k183 hu p14
    let p16 := fun hu => k106 a2 hu
    let p17 := fun hu => k142 hu p12
    let p18 := of_not_ne (fun hu => k13 p16 hu p17)
    let p19 := fun hu => k135 p18 hu
    let p20 := of_not_ne (fun hu => k22 p15 p19 hu)
    let p21 := fun hu => k119 hu p20
    let p22 := of_not_ne (fun hu => k10 hu p10 p21)
    let p23 := fun hu => k120 p22 hu
    let p24 := fun hu => k112 a2 hu
    let p25 := fun hu => k182 p20 hu
    let p26 := of_not_ne (fun hu => k39 p24 hu p25)
    let p27 := fun hu => k186 hu p26
    let p28 := of_not_ne (fun hu => k23 p23 p27 hu)
    let p29 := fun hu => k127 hu p0
    let p30 := of_not_ne (fun hu => k358 hu p28 p29 a3)
    let p31 := fun hu => k177 p30 hu
    let p32 := of_not_ne (fun hu => k64 p31 hu a3)
    let p33 := fun hu => k284 hu p32
    let p34 := fun hu => k174 p30 hu
    let p35 := fun hu => k249 p26 hu
    let p36 := of_not_ne (fun hu => k41 p34 p35 hu)
    let p37 := fun hu => k258 p36 hu
    k59 p9 p33 p37
  have k417 : c 39 ≠ 1 → c 39 ≠ 0 → c 3 = 2 → c 22 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k411 hu a4)
    let p1 := fun hu => k202 p0 hu
    let p2 := fun hu => k414 a0 hu a3 a4
    let p3 := of_not_ne (fun hu => k56 hu p1 p2)
    let p4 := fun hu => k297 hu
    let p5 := fun hu => k91 a2 hu
    let p6 := of_not_ne (fun hu => k28 hu p4 p5)
    let p7 := fun hu => k204 p6 hu
    let p8 := fun hu => k415 hu p7 a3 a4
    let p9 := fun hu => k89 a2 hu
    let p10 := of_not_ne (fun hu => k7 hu p8 p9)
    let p11 := fun hu => k112 p10 hu
    let p12 := fun hu => k106 p10 hu
    let p13 := of_not_ne (fun hu => k52 a1 a0 hu)
    let p14 := fun hu => k245 hu p13
    let p15 := fun hu => k313 hu p12 p14
    let p16 := fun hu => k412 hu a3 a4
    k329 p3 p7 p11 p15 p16
  have k418 : c 27 = 0 → c 9 ≠ 0 → c 5 ≠ 1 → c 47 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k336 a2 hu a1 a0 a3)
    let p1 := of_not_ne (fun hu => k313 p0 a1 hu)
    let p2 := of_not_ne (fun hu => k399 a0 hu a4)
    let p3 := fun hu => k286 hu p2
    let p4 := fun hu => k303 hu
    let p5 := of_not_ne (fun hu => k61 p3 p4 hu)
    k247 p1 p5
  have k419 : c 3 = 2 → c 22 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k297 hu
    let p1 := fun hu => k91 a0 hu
    let p2 := of_not_ne (fun hu => k28 hu p0 p1)
    let p3 := fun hu => k204 p2 hu
    let p4 := fun hu => k415 hu p3 a1 a2
    let p5 := fun hu => k89 a0 hu
    let p6 := of_not_ne (fun hu => k7 hu p4 p5)
    let p7 := fun hu => k106 p6 hu
    let p8 := fun hu => k412 hu a1 a2
    let p9 := fun hu => k418 hu p7 p4 p8 a2
    let p10 := fun hu => k416 hu p9 p6 p8 a2
    let p11 := of_not_ne (fun hu => k417 p10 hu a0 a1 a2)
    let p12 := fun hu => k212 hu p11
    let p13 := of_not_ne (fun hu => k30 p12 hu a1)
    let p14 := fun hu => k138 hu p13
    let p15 := of_not_ne (fun hu => k13 p7 p14 hu)
    let p16 := of_not_ne (fun hu => k411 hu a2)
    let p17 := fun hu => k202 p16 hu
    let p18 := fun hu => k414 p10 hu a1 a2
    let p19 := of_not_ne (fun hu => k56 hu p17 p18)
    let p20 := fun hu => k112 p6 hu
    let p21 := of_not_ne (fun hu => k329 p19 p3 p20 hu p8)
    k136 p15 p21
  have k420 : c 39 ≠ 1 → c 22 ≠ 2 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k411 hu a2)
    let p1 := fun hu => k70 hu p0
    let p2 := fun hu => k202 p0 hu
    let p3 := fun hu => k414 a0 hu a1 a2
    let p4 := of_not_ne (fun hu => k56 hu p2 p3)
    let p5 := fun hu => k229 hu p4
    let p6 := fun hu => k299 hu
    let p7 := of_not_ne (fun hu => k34 p5 p6 hu)
    let p8 := fun hu => k73 hu p7
    let p9 := of_not_ne (fun hu => k2 hu p1 p8)
    let p10 := fun hu => k412 hu a1 a2
    let p11 := fun hu => k419 hu a1 a2
    let p12 := fun hu => k377 hu p10 p11 a2
    let p13 := fun hu => k267 hu p4
    let p14 := fun hu => k301 hu
    let p15 := of_not_ne (fun hu => k47 p13 p14 hu)
    let p16 := fun hu => k234 hu p15
    let p17 := of_not_ne (fun hu => k35 p12 hu p16)
    let p18 := fun hu => k304 hu
    let p19 := fun hu => k375 hu a2
    let p20 := of_not_ne (fun hu => k65 hu p18 p19)
    let p21 := fun hu => k95 hu p20
    let p22 := of_not_ne (fun hu => k4 p21 hu p11)
    let p23 := fun hu => k93 p22 hu
    let p24 := fun hu => k88 p22 hu
    let p25 := fun hu => k376 p17 hu p10 p23 p24 p11
    k413 p9 p25 p10
  have k421 : c 22 ≠ 2 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k420 hu a0 a1)
    let p1 := fun hu => k412 hu a0 a1
    let p2 := fun hu => k419 hu a0 a1
    let p3 := fun hu => k377 hu p1 p2 a1
    let p4 := of_not_ne (fun hu => k383 p0 hu p3 a1)
    let p5 := of_not_ne (fun hu => k411 hu a1)
    let p6 := fun hu => k127 hu p5
    let p7 := of_not_ne (fun hu => k381 p4 hu p6 p2 p1)
    let p8 := fun hu => k27 p5 hu
    let p9 := fun hu => k301 hu
    let p10 := fun hu => k239 hu p0
    let p11 := of_not_ne (fun hu => k35 p3 p10 hu)
    let p12 := fun hu => k234 p11 hu
    let p13 := of_not_ne (fun hu => k47 hu p9 p12)
    let p14 := fun hu => k267 p13 hu
    let p15 := fun hu => k340 hu p8 p14
    k347 p7 p15 p1
  have k422 : c 39 = 1 → c 27 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k383 a0 hu a1 a2)
    let p1 := of_not_ne (fun hu => k411 hu a2)
    let p2 := fun hu => k27 p1 hu
    let p3 := fun hu => k301 hu
    let p4 := fun hu => k239 hu a0
    let p5 := of_not_ne (fun hu => k35 a1 p4 hu)
    let p6 := fun hu => k234 p5 hu
    let p7 := of_not_ne (fun hu => k47 hu p3 p6)
    let p8 := fun hu => k267 p7 hu
    let p9 := fun hu => k340 hu p2 p8
    let p10 := fun hu => k70 hu p1
    let p11 := of_not_ne (fun hu => k2 p9 p10 hu)
    let p12 := fun hu => k78 p11 hu
    let p13 := fun hu => k347 hu p9 p12
    let p14 := fun hu => k127 hu p1
    let p15 := of_not_ne (fun hu => k421 hu a2)
    let p16 := fun hu => k94 hu p15
    k381 p0 p13 p14 p16 p12
  have k423 : c 47 ≠ 2 → c 27 ≠ 0 → c 49 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k422 hu a1 a2
    let p1 := of_not_ne (fun hu => k421 hu a2)
    let p2 := fun hu => k214 p1 hu
    let p3 := of_not_ne (fun hu => k52 hu p0 p2)
    let p4 := fun hu => k304 hu
    let p5 := fun hu => k375 hu a2
    let p6 := of_not_ne (fun hu => k65 hu p4 p5)
    let p7 := fun hu => k95 hu p6
    let p8 := fun hu => k94 hu p1
    let p9 := of_not_ne (fun hu => k4 p7 hu p8)
    let p10 := fun hu => k88 p9 hu
    let p11 := of_not_ne (fun hu => k411 hu a2)
    let p12 := fun hu => k127 hu p11
    let p13 := of_not_ne (fun hu => k382 p3 hu a0 p10 p8 p12)
    let p14 := fun hu => k27 p11 hu
    let p15 := fun hu => k301 hu
    let p16 := fun hu => k211 p1 hu
    let p17 := fun hu => k359 hu a0 p16 p8
    let p18 := of_not_ne (fun hu => k35 a1 p17 hu)
    let p19 := fun hu => k234 p18 hu
    let p20 := of_not_ne (fun hu => k47 hu p15 p19)
    let p21 := fun hu => k267 p20 hu
    let p22 := fun hu => k340 hu p14 p21
    k347 p13 p22 a0
  have k424 : c 27 ≠ 0 → c 49 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k422 hu a0 a1
    let p1 := of_not_ne (fun hu => k421 hu a1)
    let p2 := fun hu => k214 p1 hu
    let p3 := of_not_ne (fun hu => k52 hu p0 p2)
    let p4 := fun hu => k223 hu p3
    let p5 := of_not_ne (fun hu => k423 hu a0 a1)
    let p6 := fun hu => k211 p1 hu
    let p7 := fun hu => k307 hu p5 p6
    let p8 := fun hu => k305 hu p5 p6
    let p9 := fun hu => k308 hu a0 p8
    let p10 := of_not_ne (fun hu => k50 p7 p9 hu)
    let p11 := fun hu => k222 hu p10
    k316 p4 p11 p6
  have k425 : c 49 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k424 hu a0)
    let p1 := of_not_ne (fun hu => k399 p0 hu a0)
    let p2 := fun hu => k286 hu p1
    let p3 := fun hu => k303 hu
    let p4 := of_not_ne (fun hu => k61 p2 p3 hu)
    let p5 := fun hu => k247 hu p4
    let p6 := fun hu => k238 p0 hu
    let p7 := of_not_ne (fun hu => k421 hu a0)
    let p8 := fun hu => k211 p7 hu
    let p9 := fun hu => k319 hu p5 p6 p8
    let p10 := fun hu => k94 hu p7
    let p11 := of_not_ne (fun hu => k377 p0 hu p10 a0)
    let p12 := fun hu => k304 hu
    let p13 := fun hu => k375 hu a0
    let p14 := of_not_ne (fun hu => k65 hu p12 p13)
    let p15 := fun hu => k95 hu p14
    let p16 := of_not_ne (fun hu => k4 p15 hu p10)
    let p17 := fun hu => k88 p16 hu
    k385 p9 p5 p11 p17
  have k426 : c 46 = 2 → c 45 ≠ 0 → c 27 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k82 hu a2
    let p1 := fun hu => k231 a2 hu
    let p2 := fun hu => k261 hu a0
    let p3 := of_not_ne (fun hu => k43 p1 hu p2)
    let p4 := fun hu => k263 p3 hu
    let p5 := fun hu => k399 a2 a1 hu
    let p6 := of_not_ne (fun hu => k66 hu p4 p5)
    let p7 := fun hu => k272 hu p6
    let p8 := fun hu => k271 hu a0
    let p9 := of_not_ne (fun hu => k48 p7 hu p8)
    let p10 := fun hu => k85 hu p9
    let p11 := fun hu => k165 hu p6
    let p12 := fun hu => k290 hu a0
    let p13 := of_not_ne (fun hu => k62 a1 hu p12)
    let p14 := fun hu => k163 hu p13
    let p15 := of_not_ne (fun hu => k18 p11 p14 hu)
    let p16 := fun hu => k81 hu p15
    k3 p0 p10 p16
  have k427 : c 12 = 2 → c 36 ≠ 2 → c 46 ≠ 2 → c 45 ≠ 0 → c 2 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k81 hu a0
    let p1 := of_not_ne (fun hu => k3 a4 hu p0)
    let p2 := fun hu => k85 p1 hu
    let p3 := of_not_ne (fun hu => k48 hu p2 a1)
    let p4 := fun hu => k164 a0 hu
    let p5 := of_not_ne (fun hu => k62 a3 hu p4)
    let p6 := fun hu => k289 p5 hu
    let p7 := of_not_ne (fun hu => k63 hu p6 a2)
    k269 p3 p7
  have k428 : c 36 = 1 → c 12 ≠ 2 → c 36 ≠ 2 → c 46 ≠ 2 → c 17 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k273 a0 hu
    let p1 := fun hu => k425 hu
    let p2 := of_not_ne (fun hu => k66 hu p0 p1)
    let p3 := fun hu => k165 hu p2
    let p4 := of_not_ne (fun hu => k18 p3 hu a1)
    let p5 := fun hu => k270 a0 hu
    let p6 := of_not_ne (fun hu => k63 hu p5 a3)
    let p7 := of_not_ne (fun hu => k323 p6 hu a4 a2)
    k160 p4 p7
  have k429 : c 36 ≠ 2 → c 45 ≠ 0 → c 27 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k426 hu a1 a2
    let p1 := fun hu => k82 hu a2
    let p2 := fun hu => k427 hu a0 p0 a1 p1
    let p3 := fun hu => k188 hu a2
    let p4 := fun hu => k428 hu p2 a0 p0 p3
    let p5 := of_not_ne (fun hu => k48 hu p4 a0)
    let p6 := fun hu => k272 p5 hu
    let p7 := fun hu => k399 a2 a1 hu
    let p8 := of_not_ne (fun hu => k66 p6 hu p7)
    let p9 := fun hu => k166 hu p8
    let p10 := of_not_ne (fun hu => k18 hu p9 p2)
    let p11 := fun hu => k159 p10 hu
    let p12 := fun hu => k269 p5 hu
    let p13 := of_not_ne (fun hu => k63 p12 hu p0)
    let p14 := fun hu => k279 hu p13
    let p15 := fun hu => k97 hu a2
    let p16 := fun hu => k104 hu p8
    let p17 := of_not_ne (fun hu => k6 p15 p16 hu)
    let p18 := fun hu => k102 p17 hu
    k58 p11 p14 p18
  have k430 : c 12 = 0 → c 41 ≠ 1 → c 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k165 a0 hu
    let p1 := fun hu => k425 hu
    let p2 := of_not_ne (fun hu => k66 p0 hu p1)
    let p3 := fun hu => k104 hu p2
    let p4 := fun hu => k159 a0 hu
    let p5 := of_not_ne (fun hu => k58 p4 a1 hu)
    let p6 := fun hu => k102 hu p5
    k6 a2 p3 p6
  have k431 : c 45 ≠ 0 → c 27 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k188 hu a1
    let p1 := of_not_ne (fun hu => k429 hu a0 a1)
    let p2 := fun hu => k192 hu p1
    let p3 := of_not_ne (fun hu => k24 p0 hu p2)
    let p4 := fun hu => k194 p3 hu
    let p5 := fun hu => k97 hu a1
    let p6 := fun hu => k430 hu p4 p5
    let p7 := fun hu => k82 hu a1
    let p8 := fun hu => k86 hu p1
    let p9 := of_not_ne (fun hu => k3 p7 hu p8)
    let p10 := fun hu => k80 p9 hu
    let p11 := of_not_ne (fun hu => k18 p6 p10 hu)
    let p12 := fun hu => k161 p11 hu
    let p13 := of_not_ne (fun hu => k58 hu p4 p12)
    let p14 := fun hu => k278 p13 hu
    let p15 := fun hu => k164 p11 hu
    let p16 := of_not_ne (fun hu => k62 a0 hu p15)
    let p17 := fun hu => k289 p16 hu
    let p18 := fun hu => k426 hu a0 a1
    k63 p14 p17 p18
  have k432 : c 33 ≠ 2 → c 47 = 2 → c 27 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k431 hu a2)
    let p1 := fun hu => k286 hu p0
    let p2 := fun hu => k303 hu
    let p3 := of_not_ne (fun hu => k61 p1 p2 hu)
    let p4 := fun hu => k247 hu p3
    let p5 := fun hu => k238 a2 hu
    let p6 := fun hu => k319 hu p4 p5 a0
    let p7 := of_not_ne (fun hu => k385 p6 p4 a1 hu)
    let p8 := fun hu => k88 hu p7
    let p9 := fun hu => k133 hu a1
    let p10 := fun hu => k315 hu p9
    let p11 := fun hu => k391 a1 p10 p4 hu
    let p12 := of_not_ne (fun hu => k4 hu p8 p11)
    let p13 := fun hu => k92 p12 hu
    let p14 := fun hu => k320 hu p5 a0
    let p15 := fun hu => k313 hu p6 p4
    let p16 := of_not_ne (fun hu => k321 p6 p15 hu a1)
    let p17 := fun hu => k139 p16 hu
    k30 p13 p14 p17
  have k433 : c 47 = 2 → c 27 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k431 hu a1)
    let p1 := fun hu => k286 hu p0
    let p2 := fun hu => k303 hu
    let p3 := of_not_ne (fun hu => k61 p1 p2 hu)
    let p4 := fun hu => k247 hu p3
    let p5 := of_not_ne (fun hu => k432 hu a0 a1)
    let p6 := fun hu => k211 hu p5
    let p7 := fun hu => k133 hu a0
    let p8 := fun hu => k315 hu p7
    let p9 := fun hu => k304 hu
    let p10 := fun hu => k266 p5 hu
    let p11 := of_not_ne (fun hu => k65 hu p9 p10)
    let p12 := fun hu => k95 hu p11
    k410 p4 p6 a0 p8 p12
  have k434 : c 40 = 0 → c 1 ≠ 0 → c 14 ≠ 1 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k229 hu a0
    let p1 := fun hu => k299 hu
    let p2 := of_not_ne (fun hu => k34 p0 p1 hu)
    let p3 := fun hu => k73 hu p2
    let p4 := of_not_ne (fun hu => k2 a1 hu p3)
    let p5 := fun hu => k77 p4 hu
    let p6 := of_not_ne (fun hu => k64 hu p5 a3)
    let p7 := fun hu => k177 hu p6
    let p8 := fun hu => k201 hu a0
    let p9 := of_not_ne (fun hu => k326 p4 hu p8 a3)
    let p10 := fun hu => k147 p9 hu
    k20 p7 a2 p10
  have k435 : c 9 ≠ 0 → c 10 ≠ 0 → c 3 ≠ 0 → c 27 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k431 hu a3)
    let p1 := fun hu => k286 hu p0
    let p2 := fun hu => k303 hu
    let p3 := of_not_ne (fun hu => k61 p1 p2 hu)
    let p4 := fun hu => k247 hu p3
    let p5 := fun hu => k313 hu a0 p4
    let p6 := fun hu => k433 hu a3
    let p7 := of_not_ne (fun hu => k336 hu p5 a0 a3 p6)
    let p8 := fun hu => k88 hu p7
    let p9 := of_not_ne (fun hu => k4 a2 p8 hu)
    let p10 := fun hu => k297 hu
    let p11 := fun hu => k91 p9 hu
    let p12 := of_not_ne (fun hu => k28 hu p10 p11)
    let p13 := fun hu => k204 p12 hu
    let p14 := fun hu => k110 p7 hu
    let p15 := of_not_ne (fun hu => k29 p13 p14 hu)
    let p16 := fun hu => k209 p15 hu
    let p17 := fun hu => k327 hu p16 p13
    let p18 := fun hu => k413 hu p17 p6
    let p19 := fun hu => k233 a3 hu
    let p20 := fun hu => k301 hu
    let p21 := of_not_ne (fun hu => k47 p19 p20 hu)
    let p22 := fun hu => k268 p21 hu
    let p23 := fun hu => k235 a3 hu
    let p24 := of_not_ne (fun hu => k334 p13 hu p5 p22 p23 p6)
    let p25 := fun hu => k40 p24 hu
    let p26 := of_not_ne (fun hu => k406 p7 p25 hu a2)
    let p27 := fun hu => k175 hu p26
    let p28 := fun hu => k434 hu p18 p27 p6
    let p29 := of_not_ne (fun hu => k56 p28 hu p22)
    let p30 := fun hu => k202 hu p29
    let p31 := of_not_ne (fun hu => k392 a3 p4 p9 hu p30)
    let p32 := fun hu => k132 p31 hu
    let p33 := of_not_ne (fun hu => k64 hu p32 p6)
    let p34 := fun hu => k177 hu p33
    let p35 := fun hu => k124 p31 hu
    let p36 := of_not_ne (fun hu => k14 a1 p35 hu)
    let p37 := fun hu => k147 p36 hu
    k20 p34 p27 p37
  have k436 : c 8 = 1 → c 5 = 1 → c 10 ≠ 0 → c 3 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k124 a0 hu
    let p1 := of_not_ne (fun hu => k14 a2 p0 hu)
    let p2 := fun hu => k147 p1 hu
    let p3 := fun hu => k309 hu a2 p2
    let p4 := fun hu => k132 a0 hu
    let p5 := of_not_ne (fun hu => k64 hu p4 a4)
    let p6 := fun hu => k177 hu p5
    let p7 := of_not_ne (fun hu => k20 p6 hu p2)
    let p8 := fun hu => k175 p7 hu
    let p9 := fun hu => k312 hu p3 p8 p2
    k406 a1 p9 p8 a3
  have k437 : c 10 ≠ 0 → c 33 = 2 → c 27 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k431 hu a2)
    let p1 := fun hu => k286 hu p0
    let p2 := fun hu => k303 hu
    let p3 := of_not_ne (fun hu => k61 p1 p2 hu)
    let p4 := fun hu => k247 hu p3
    let p5 := fun hu => k304 hu
    let p6 := fun hu => k266 a1 hu
    let p7 := of_not_ne (fun hu => k65 hu p5 p6)
    let p8 := fun hu => k95 hu p7
    let p9 := of_not_ne (fun hu => k435 hu a0 p8 a2)
    let p10 := fun hu => k137 p9 hu
    let p11 := fun hu => k211 hu a1
    let p12 := of_not_ne (fun hu => k30 p10 hu p11)
    let p13 := fun hu => k93 hu p12
    let p14 := of_not_ne (fun hu => k4 p8 p13 hu)
    let p15 := fun hu => k106 hu p9
    let p16 := fun hu => k89 p14 hu
    let p17 := of_not_ne (fun hu => k7 p15 hu p16)
    let p18 := fun hu => k433 hu a2
    let p19 := fun hu => k436 hu p17 a0 p8 p18
    let p20 := of_not_ne (fun hu => k392 a2 p4 p14 p19 hu)
    let p21 := fun hu => k202 p20 hu
    let p22 := fun hu => k233 a2 hu
    let p23 := fun hu => k301 hu
    let p24 := of_not_ne (fun hu => k47 p22 p23 hu)
    let p25 := fun hu => k268 p24 hu
    let p26 := of_not_ne (fun hu => k56 hu p21 p25)
    let p27 := fun hu => k229 hu p26
    let p28 := fun hu => k299 hu
    let p29 := fun hu => k297 hu
    let p30 := fun hu => k91 p14 hu
    let p31 := of_not_ne (fun hu => k28 hu p29 p30)
    let p32 := fun hu => k204 p31 hu
    let p33 := fun hu => k110 p17 hu
    let p34 := of_not_ne (fun hu => k29 p32 p33 hu)
    let p35 := fun hu => k209 p34 hu
    let p36 := fun hu => k327 hu p35 p32
    let p37 := fun hu => k413 hu p36 p18
    let p38 := fun hu => k70 hu p20
    let p39 := of_not_ne (fun hu => k2 p37 p38 hu)
    let p40 := fun hu => k73 p39 hu
    k34 p27 p28 p40
  have k438 : c 33 = 2 → c 27 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k304 hu
    let p1 := fun hu => k266 a0 hu
    let p2 := of_not_ne (fun hu => k65 hu p0 p1)
    let p3 := fun hu => k95 hu p2
    let p4 := of_not_ne (fun hu => k437 hu a0 a1)
    let p5 := of_not_ne (fun hu => k315 p4 hu)
    let p6 := of_not_ne (fun hu => k335 hu p5 a1)
    let p7 := fun hu => k70 hu p6
    let p8 := fun hu => k202 p6 hu
    let p9 := fun hu => k233 a1 hu
    let p10 := fun hu => k301 hu
    let p11 := of_not_ne (fun hu => k47 p9 p10 hu)
    let p12 := fun hu => k268 p11 hu
    let p13 := of_not_ne (fun hu => k56 hu p8 p12)
    let p14 := fun hu => k229 hu p13
    let p15 := fun hu => k299 hu
    let p16 := of_not_ne (fun hu => k34 p14 p15 hu)
    let p17 := fun hu => k73 hu p16
    let p18 := of_not_ne (fun hu => k2 hu p7 p17)
    let p19 := fun hu => k433 hu a1
    let p20 := of_not_ne (fun hu => k413 p18 hu p19)
    let p21 := fun hu => k145 p4 hu
    let p22 := fun hu => k76 p18 hu
    let p23 := of_not_ne (fun hu => k64 p22 hu p19)
    let p24 := fun hu => k178 hu p23
    let p25 := of_not_ne (fun hu => k20 p21 p24 hu)
    let p26 := fun hu => k176 p25 hu
    let p27 := of_not_ne (fun hu => k327 p20 p26 hu)
    let p28 := fun hu => k204 hu p27
    let p29 := fun hu => k297 hu
    let p30 := of_not_ne (fun hu => k28 p28 p29 hu)
    let p31 := fun hu => k91 hu p30
    let p32 := of_not_ne (fun hu => k4 p3 hu p31)
    let p33 := fun hu => k88 p32 hu
    let p34 := fun hu => k93 p32 hu
    let p35 := fun hu => k211 hu a0
    let p36 := of_not_ne (fun hu => k30 hu p34 p35)
    let p37 := fun hu => k137 hu p36
    let p38 := of_not_ne (fun hu => k431 hu a1)
    let p39 := fun hu => k286 hu p38
    let p40 := fun hu => k303 hu
    let p41 := of_not_ne (fun hu => k61 p39 p40 hu)
    let p42 := fun hu => k247 hu p41
    let p43 := fun hu => k313 hu p37 p42
    k336 p33 p43 p37 a1 p19
  have k439 : c 27 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k431 hu a0)
    let p1 := fun hu => k286 hu p0
    let p2 := fun hu => k303 hu
    let p3 := of_not_ne (fun hu => k61 p1 p2 hu)
    let p4 := fun hu => k247 hu p3
    let p5 := fun hu => k238 a0 hu
    let p6 := fun hu => k438 hu a0
    let p7 := fun hu => k319 hu p4 p5 p6
    let p8 := fun hu => k433 hu a0
    let p9 := of_not_ne (fun hu => k337 a0 p4 p8 p6 hu)
    let p10 := fun hu => k5 hu p9
    let p11 := of_not_ne (fun hu => k435 p7 hu p10 a0)
    let p12 := of_not_ne (fun hu => k315 p11 hu)
    let p13 := of_not_ne (fun hu => k335 hu p12 a0)
    let p14 := fun hu => k202 p13 hu
    let p15 := fun hu => k233 a0 hu
    let p16 := fun hu => k301 hu
    let p17 := of_not_ne (fun hu => k47 p15 p16 hu)
    let p18 := fun hu => k268 p17 hu
    let p19 := of_not_ne (fun hu => k56 hu p14 p18)
    let p20 := fun hu => k297 hu
    let p21 := fun hu => k91 p9 hu
    let p22 := of_not_ne (fun hu => k28 hu p20 p21)
    let p23 := fun hu => k204 p22 hu
    let p24 := fun hu => k313 hu p7 p4
    let p25 := of_not_ne (fun hu => k336 hu p24 p7 a0 p8)
    let p26 := fun hu => k110 p25 hu
    let p27 := of_not_ne (fun hu => k29 p23 p26 hu)
    let p28 := fun hu => k209 p27 hu
    let p29 := fun hu => k327 hu p28 p23
    let p30 := fun hu => k413 hu p29 p8
    let p31 := fun hu => k235 a0 hu
    let p32 := of_not_ne (fun hu => k334 p23 hu p24 p18 p31 p8)
    let p33 := fun hu => k185 hu p32
    let p34 := fun hu => k15 p11 hu
    let p35 := fun hu => k145 p11 hu
    let p36 := fun hu => k352 hu p34 p35
    let p37 := of_not_ne (fun hu => k23 p33 hu p36)
    let p38 := fun hu => k172 hu p37
    k434 p19 p30 p38 p8
  have k440 : c 41 = 0 → c 27 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k278 a0 hu
    let p1 := fun hu => k100 hu a0
    let p2 := fun hu => k99 hu a1
    let p3 := of_not_ne (fun hu => k6 p1 hu p2)
    let p4 := fun hu => k104 p3 hu
    let p5 := fun hu => k37 hu a1
    let p6 := fun hu => k424 p5 hu
    let p7 := of_not_ne (fun hu => k66 hu p4 p6)
    let p8 := fun hu => k262 hu p7
    let p9 := fun hu => k232 a1 hu
    let p10 := of_not_ne (fun hu => k43 p8 hu p9)
    let p11 := fun hu => k260 p10 hu
    let p12 := fun hu => k272 hu p7
    let p13 := fun hu => k193 hu a0
    let p14 := fun hu => k189 hu a1
    let p15 := of_not_ne (fun hu => k24 p13 hu p14)
    let p16 := fun hu => k191 p15 hu
    let p17 := of_not_ne (fun hu => k48 p12 p16 hu)
    let p18 := fun hu => k271 p17 hu
    k63 p0 p11 p18
  have k441 : c 41 = 1 → c 27 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k101 hu a0
    let p1 := fun hu => k99 hu a1
    let p2 := of_not_ne (fun hu => k6 hu p0 p1)
    let p3 := fun hu => k103 p2 hu
    let p4 := fun hu => k361 a0 a1 hu
    let p5 := of_not_ne (fun hu => k66 p3 hu p4)
    let p6 := fun hu => k263 hu p5
    let p7 := fun hu => k232 a1 hu
    let p8 := of_not_ne (fun hu => k43 hu p6 p7)
    let p9 := fun hu => k259 p8 hu
    let p10 := fun hu => k279 a0 hu
    let p11 := fun hu => k194 hu a0
    let p12 := fun hu => k189 hu a1
    let p13 := of_not_ne (fun hu => k24 hu p11 p12)
    let p14 := fun hu => k190 p13 hu
    let p15 := fun hu => k273 hu p5
    let p16 := of_not_ne (fun hu => k48 p14 p15 hu)
    let p17 := fun hu => k271 p16 hu
    k63 p9 p10 p17
  have k442 : c 49 = 1 → c 46 ≠ 2 → c 12 ≠ 2 → c 45 ≠ 2 → c 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k166 hu a0
    let p1 := of_not_ne (fun hu => k18 hu p0 a2)
    let p2 := fun hu => k162 p1 hu
    let p3 := of_not_ne (fun hu => k62 p2 hu a3)
    let p4 := fun hu => k263 hu a0
    let p5 := of_not_ne (fun hu => k43 hu p4 a4)
    let p6 := fun hu => k259 p5 hu
    let p7 := of_not_ne (fun hu => k63 p6 hu a1)
    k289 p3 p7
  have k443 : c 46 ≠ 2 → c 32 ≠ 2 → c 12 ≠ 2 → c 45 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k442 hu a0 a2 a3 a1
    let p1 := fun hu => k425 hu
    let p2 := of_not_ne (fun hu => k66 hu p0 p1)
    let p3 := fun hu => k165 hu p2
    let p4 := of_not_ne (fun hu => k18 p3 hu a2)
    let p5 := fun hu => k163 p4 hu
    let p6 := of_not_ne (fun hu => k62 hu p5 a3)
    let p7 := fun hu => k262 hu p2
    let p8 := of_not_ne (fun hu => k43 p7 hu a1)
    let p9 := fun hu => k260 p8 hu
    let p10 := of_not_ne (fun hu => k63 hu p9 a0)
    k288 p6 p10
  have k444 : c 27 = 2 → c 39 ≠ 0 → c 28 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k240 a0 hu
    let p1 := of_not_ne (fun hu => k52 a1 hu p0)
    let p2 := fun hu => k244 hu p1
    let p3 := of_not_ne (fun hu => k38 hu p2 a2)
    let p4 := fun hu => k246 p3 hu
    let p5 := fun hu => k303 hu
    let p6 := fun hu => k440 hu a0
    let p7 := fun hu => k441 hu a0
    let p8 := of_not_ne (fun hu => k58 p6 p7 hu)
    let p9 := fun hu => k280 p8 hu
    let p10 := fun hu => k232 a0 hu
    let p11 := fun hu => k161 hu p8
    let p12 := of_not_ne (fun hu => k443 p9 p10 p11 hu)
    let p13 := fun hu => k287 hu p12
    k61 p4 p5 p13
  have k445 : c 27 = 1 → c 38 ≠ 2 → c 3 = 2 → c 11 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k236 a0 hu
    let p1 := of_not_ne (fun hu => k50 hu p0 a1)
    let p2 := fun hu => k156 hu p1
    let p3 := fun hu => k239 a0 hu
    let p4 := fun hu => k36 hu a0
    let p5 := fun hu => k94 a2 hu
    let p6 := fun hu => k304 hu
    let p7 := fun hu => k96 a2 hu
    let p8 := of_not_ne (fun hu => k65 hu p6 p7)
    let p9 := fun hu => k265 hu p8
    let p10 := fun hu => k396 hu p3 p4 p5 p9
    k16 p2 a3 p10
  have k446 : c 38 ≠ 2 → c 3 = 2 → c 11 ≠ 1 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k439 hu
    let p1 := fun hu => k445 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => k35 p0 p1 hu)
    let p3 := of_not_ne (fun hu => k444 p2 hu a3)
    let p4 := fun hu => k53 p3 hu
    let p5 := fun hu => k94 a1 hu
    let p6 := fun hu => k304 hu
    let p7 := fun hu => k96 a1 hu
    let p8 := of_not_ne (fun hu => k65 hu p6 p7)
    let p9 := fun hu => k265 hu p8
    let p10 := fun hu => k396 hu p4 p0 p5 p9
    let p11 := of_not_ne (fun hu => k16 hu a2 p10)
    let p12 := fun hu => k156 p11 hu
    let p13 := of_not_ne (fun hu => k395 p3 hu p5 p9)
    let p14 := fun hu => k221 p13 hu
    k50 p12 p14 a0
  have k447 : c 3 = 2 → c 10 = 0 → c 28 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k145 a1 hu
    let p1 := of_not_ne (fun hu => k315 a1 hu)
    let p2 := fun hu => k291 hu
    let p3 := fun hu => k130 p1 hu
    let p4 := of_not_ne (fun hu => k33 p2 hu p3)
    let p5 := fun hu => k152 hu p4
    let p6 := of_not_ne (fun hu => k446 hu a0 p5 a2)
    let p7 := fun hu => k158 hu p6
    let p8 := of_not_ne (fun hu => k332 p1 p7 hu)
    let p9 := fun hu => k70 hu p8
    let p10 := fun hu => k202 p8 hu
    let p11 := fun hu => k277 p6 hu
    let p12 := of_not_ne (fun hu => k56 hu p10 p11)
    let p13 := fun hu => k229 hu p12
    let p14 := fun hu => k299 hu
    let p15 := of_not_ne (fun hu => k34 p13 p14 hu)
    let p16 := fun hu => k73 hu p15
    let p17 := of_not_ne (fun hu => k2 hu p9 p16)
    let p18 := fun hu => k76 p17 hu
    let p19 := of_not_ne (fun hu => k64 p18 hu a3)
    let p20 := fun hu => k178 hu p19
    let p21 := of_not_ne (fun hu => k20 p0 p20 hu)
    let p22 := of_not_ne (fun hu => k413 p17 hu a3)
    let p23 := fun hu => k297 hu
    let p24 := fun hu => k91 a0 hu
    let p25 := of_not_ne (fun hu => k28 hu p23 p24)
    let p26 := fun hu => k204 p25 hu
    let p27 := of_not_ne (fun hu => k327 p22 hu p26)
    k176 p21 p27
  have k448 : c 38 = 2 → c 40 ≠ 2 → c 22 ≠ 1 → c 5 ≠ 1 → c 3 ≠ 2 → c 8 = 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k158 hu a0
    let p1 := of_not_ne (fun hu => k332 a5 p0 hu)
    let p2 := fun hu => k202 p1 hu
    let p3 := of_not_ne (fun hu => k56 hu p2 a1)
    let p4 := fun hu => k229 hu p3
    let p5 := fun hu => k299 hu
    let p6 := fun hu => k439 hu
    let p7 := fun hu => k237 hu a0
    let p8 := of_not_ne (fun hu => k35 p6 hu p7)
    let p9 := fun hu => k376 p8 hu a6 a2 a3 a4
    let p10 := fun hu => k413 hu p9 a6
    let p11 := fun hu => k70 hu p1
    let p12 := of_not_ne (fun hu => k2 p10 p11 hu)
    let p13 := fun hu => k73 p12 hu
    k34 p4 p5 p13
  have k449 : c 38 = 0 → c 5 ≠ 1 → c 3 ≠ 2 → c 11 ≠ 1 → c 19 ≠ 2 → c 8 ≠ 1 → c 28 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k156 hu a0
    let p1 := of_not_ne (fun hu => k16 p0 a3 hu)
    let p2 := fun hu => k235 hu a0
    let p3 := fun hu => k275 a0 hu
    let p4 := fun hu => k340 hu a4 p3
    let p5 := fun hu => k347 hu p4 a7
    let p6 := fun hu => k382 hu p5 a7 a1 a2 a5
    let p7 := fun hu => k444 hu p6 a6
    let p8 := of_not_ne (fun hu => k35 p2 hu p7)
    let p9 := fun hu => k239 p8 hu
    let p10 := of_not_ne (fun hu => k359 p8 a7 hu a2)
    let p11 := fun hu => k211 hu p10
    let p12 := fun hu => k45 hu p10
    k396 p1 p9 p2 p11 p12
  have k450 : c 38 = 1 → c 5 ≠ 1 → c 3 ≠ 2 → c 19 ≠ 2 → c 8 ≠ 1 → c 28 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k439 hu
    let p1 := fun hu => k236 hu a0
    let p2 := of_not_ne (fun hu => k35 p0 p1 hu)
    let p3 := of_not_ne (fun hu => k444 p2 hu a5)
    let p4 := of_not_ne (fun hu => k308 a0 p0 hu)
    let p5 := fun hu => k57 hu p4
    let p6 := fun hu => k340 hu a3 p5
    let p7 := fun hu => k347 hu p6 a6
    k382 p3 p7 a6 a1 a2 a4
  have k451 : c 10 = 0 → c 3 ≠ 0 → c 28 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k447 hu a0 a2 a3
    let p1 := of_not_ne (fun hu => k4 a1 hu p0)
    let p2 := fun hu => k88 p1 hu
    let p3 := fun hu => k291 hu
    let p4 := of_not_ne (fun hu => k315 a0 hu)
    let p5 := fun hu => k130 p4 hu
    let p6 := of_not_ne (fun hu => k33 p3 hu p5)
    let p7 := fun hu => k152 hu p6
    let p8 := fun hu => k128 p4 hu
    let p9 := fun hu => k12 hu p4
    let p10 := fun hu => k449 hu p2 p0 p7 p8 p9 a2 a3
    let p11 := fun hu => k450 hu p2 p0 p8 p9 a2 a3
    let p12 := of_not_ne (fun hu => k50 p10 p11 hu)
    let p13 := fun hu => k277 p12 hu
    let p14 := fun hu => k93 p1 hu
    k448 p12 p13 p14 p2 p0 p4 a3
  have k452 : c 38 = 2 → c 22 ≠ 1 → c 5 ≠ 1 → c 3 ≠ 2 → c 28 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k439 hu
    let p1 := fun hu => k237 hu a0
    let p2 := of_not_ne (fun hu => k35 p0 hu p1)
    let p3 := of_not_ne (fun hu => k359 p2 a5 hu a3)
    let p4 := fun hu => k211 hu p3
    let p5 := of_not_ne (fun hu => k30 hu a1 p4)
    let p6 := fun hu => k137 hu p5
    let p7 := fun hu => k313 hu p6 a4
    let p8 := fun hu => k310 hu p7 a2 p6
    let p9 := fun hu => k277 a0 hu
    let p10 := fun hu => k51 hu a0
    let p11 := of_not_ne (fun hu => k334 hu p8 p7 p9 p10 a5)
    let p12 := fun hu => k239 p2 hu
    let p13 := fun hu => k448 a0 p9 a1 a2 a3 hu a5
    let p14 := fun hu => k403 p5 a2 p12 hu p13
    let p15 := of_not_ne (fun hu => k64 p14 hu a5)
    let p16 := fun hu => k178 hu p15
    k343 p11 p16 p8 a2 p7
  have k453 : c 38 = 1 → c 22 ≠ 1 → c 5 ≠ 1 → c 3 ≠ 2 → c 28 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k439 hu
    let p1 := fun hu => k236 hu a0
    let p2 := of_not_ne (fun hu => k35 p0 p1 hu)
    let p3 := of_not_ne (fun hu => k444 p2 hu a4)
    let p4 := fun hu => k212 hu p3
    let p5 := of_not_ne (fun hu => k308 a0 p0 hu)
    let p6 := fun hu => k203 hu p5
    let p7 := fun hu => k57 hu p5
    let p8 := fun hu => k340 hu p6 p7
    let p9 := fun hu => k347 hu p8 a5
    let p10 := of_not_ne (fun hu => k382 p3 p9 a5 a2 a3 hu)
    let p11 := fun hu => k404 hu p0 a5 p10
    k30 p4 a1 p11
  have k454 : c 39 = 0 → c 42 ≠ 0 → c 22 ≠ 1 → c 5 ≠ 1 → c 3 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k212 hu a0
    let p1 := fun hu => k238 hu a0
    let p2 := of_not_ne (fun hu => k382 a0 a1 a5 a3 a4 hu)
    let p3 := fun hu => k404 hu p1 a5 p2
    k30 p0 a2 p3
  have k455 : c 1 ≠ 0 → c 8 ≠ 2 → c 22 ≠ 1 → c 5 ≠ 1 → c 3 ≠ 2 → c 28 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k439 hu
    let p1 := fun hu => k347 hu a0 a6
    let p2 := fun hu => k454 hu p1 a2 a3 a4 a6
    let p3 := fun hu => k444 hu p2 a5
    let p4 := of_not_ne (fun hu => k35 p0 hu p3)
    let p5 := of_not_ne (fun hu => k359 p4 a6 hu a4)
    let p6 := fun hu => k211 hu p5
    let p7 := of_not_ne (fun hu => k30 hu a2 p6)
    let p8 := fun hu => k239 p4 hu
    let p9 := fun hu => k403 p7 a3 p8 hu a1
    let p10 := fun hu => k45 hu p5
    let p11 := fun hu => k396 hu p8 p0 p6 p10
    let p12 := fun hu => k453 hu a2 a3 a4 a5 a6
    let p13 := fun hu => k452 hu a2 a3 a4 a5 a6
    let p14 := of_not_ne (fun hu => k50 hu p12 p13)
    let p15 := fun hu => k156 hu p14
    let p16 := of_not_ne (fun hu => k16 p15 hu p11)
    let p17 := fun hu => k150 p16 hu
    let p18 := fun hu => k331 hu a0 p11 p17
    k64 p9 p18 a6
  have k456 : c 1 = 0 → c 40 ≠ 0 → c 22 ≠ 1 → c 5 ≠ 1 → c 3 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k413 a0 hu a5)
    let p1 := fun hu => k439 hu
    let p2 := of_not_ne (fun hu => k340 a0 hu a1)
    let p3 := fun hu => k27 hu p2
    k378 p0 p1 a5 a2 a3 a4 p3
  have k457 : c 22 ≠ 1 → c 5 ≠ 1 → c 47 ≠ 2 → c 3 ≠ 2 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k453 hu a0 a1 a3 a4 a2
    let p1 := fun hu => k452 hu a0 a1 a3 a4 a2
    let p2 := of_not_ne (fun hu => k50 hu p0 p1)
    let p3 := fun hu => k275 p2 hu
    let p4 := fun hu => k456 hu p3 a0 a1 a3 a2
    let p5 := of_not_ne (fun hu => k455 p4 hu a0 a1 a3 a4 a2)
    let p6 := fun hu => k128 p5 hu
    let p7 := fun hu => k12 hu p5
    let p8 := of_not_ne (fun hu => k449 p2 a1 a3 hu p6 p7 a4 a2)
    let p9 := fun hu => k291 hu
    let p10 := fun hu => k130 p5 hu
    let p11 := of_not_ne (fun hu => k33 p9 hu p10)
    k152 p8 p11
  have k458 : c 3 ≠ 2 → c 3 ≠ 0 → c 28 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k4 a1 hu a0)
    let p1 := fun hu => k93 p0 hu
    let p2 := fun hu => k88 p0 hu
    k457 p1 p2 a3 a0 a2
  have k459 : c 27 = 1 → c 15 ≠ 2 → c 29 ≠ 0 → c 5 ≠ 1 → c 33 ≠ 0 → c 21 ≠ 0 → c 22 ≠ 2 → c 3 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k239 a0 hu
    let p1 := fun hu => k36 hu a0
    let p2 := fun hu => k396 hu p0 p1 a6 a4
    let p3 := fun hu => k236 a0 hu
    let p4 := of_not_ne (fun hu => k344 hu a5 a2 a1 p3 a8)
    let p5 := fun hu => k156 hu p4
    let p6 := of_not_ne (fun hu => k16 p5 hu p2)
    let p7 := fun hu => k150 p6 hu
    let p8 := fun hu => k332 hu p2 p7
    let p9 := fun hu => k333 hu p8 a2 a1
    let p10 := fun hu => k330 hu a5 a2 a1 a8
    let p11 := fun hu => k413 hu p10 a8
    let p12 := fun hu => k331 hu p11 p2 p7
    k64 p9 p12 a8
  have k460 : c 5 ≠ 1 → c 3 ≠ 0 → c 28 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k439 hu
    let p1 := of_not_ne (fun hu => k458 hu a1 a2 a3)
    let p2 := fun hu => k89 p1 hu
    let p3 := of_not_ne (fun hu => k7 hu a0 p2)
    let p4 := fun hu => k106 p3 hu
    let p5 := fun hu => k313 hu p4 a2
    let p6 := fun hu => k112 p3 hu
    let p7 := fun hu => k304 hu
    let p8 := fun hu => k96 p1 hu
    let p9 := of_not_ne (fun hu => k65 hu p7 p8)
    let p10 := fun hu => k265 hu p9
    let p11 := fun hu => k109 p3 hu
    let p12 := fun hu => k94 p1 hu
    let p13 := fun hu => k459 hu p5 p6 a0 p10 p11 p12 a1 a3
    let p14 := of_not_ne (fun hu => k35 p0 p13 hu)
    let p15 := fun hu => k237 p14 hu
    let p16 := of_not_ne (fun hu => k446 p15 p1 hu a2)
    let p17 := fun hu => k17 p16 hu
    let p18 := fun hu => k150 p16 hu
    let p19 := fun hu => k332 hu p17 p18
    let p20 := fun hu => k333 hu p19 p6 p5
    let p21 := fun hu => k330 hu p11 p6 p5 a3
    let p22 := fun hu => k413 hu p21 a3
    let p23 := fun hu => k331 hu p22 p17 p18
    k64 p20 p23 a3
  have k461 : c 11 = 1 → c 42 ≠ 0 → c 8 ≠ 1 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k17 a0 hu
    let p1 := fun hu => k150 a0 hu
    k379 p0 a1 a3 a2 p1
  have k462 : c 3 ≠ 0 → c 28 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k458 hu a0 a1 a2)
    let p1 := fun hu => k297 hu
    let p2 := fun hu => k91 p0 hu
    let p3 := of_not_ne (fun hu => k28 hu p1 p2)
    let p4 := fun hu => k204 p3 hu
    let p5 := of_not_ne (fun hu => k460 hu a0 a1 a2)
    let p6 := fun hu => k110 p5 hu
    let p7 := of_not_ne (fun hu => k29 p4 p6 hu)
    let p8 := fun hu => k209 p7 hu
    let p9 := fun hu => k327 hu p8 p4
    let p10 := fun hu => k451 hu a0 a1 a2
    let p11 := fun hu => k436 hu p5 p10 a0 a2
    let p12 := fun hu => k461 hu p9 p11 a2
    let p13 := of_not_ne (fun hu => k446 hu p0 p12 a1)
    let p14 := fun hu => k158 hu p13
    let p15 := of_not_ne (fun hu => k379 p14 p9 a2 p11 hu)
    let p16 := fun hu => k202 p15 hu
    let p17 := fun hu => k277 p13 hu
    let p18 := of_not_ne (fun hu => k56 hu p16 p17)
    let p19 := fun hu => k229 hu p18
    let p20 := fun hu => k299 hu
    let p21 := fun hu => k413 hu p9 a2
    let p22 := fun hu => k70 hu p15
    let p23 := of_not_ne (fun hu => k2 p21 p22 hu)
    let p24 := fun hu => k73 p23 hu
    k34 p19 p20 p24
  have k463 : c 19 = 2 → c 27 ≠ 1 → c 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k151 hu a0
    let p1 := fun hu => k369 hu p0 a2
    let p2 := fun hu => k27 hu a0
    let p3 := of_not_ne (fun hu => k370 hu p1 p0 p2 a1)
    k439 p3
  have k464 : c 42 ≠ 0 → c 39 = 0 → c 47 ≠ 2 → c 3 ≠ 2 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k382 a1 a0 a2 hu a3 a4)
    let p1 := of_not_ne (fun hu => k350 p0 hu a3)
    let p2 := fun hu => k196 hu p1
    let p3 := fun hu => k296 hu
    let p4 := of_not_ne (fun hu => k25 p2 p3 hu)
    let p5 := fun hu => k207 p1 hu
    let p6 := fun hu => k113 p0 hu
    let p7 := fun hu => k341 hu a4 p5 p6 a2
    let p8 := of_not_ne (fun hu => k59 a0 p7 hu)
    k200 p4 p8
  have k465 : c 28 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k439 hu
    let p1 := of_not_ne (fun hu => k462 hu a0 a1)
    let p2 := fun hu => k95 p1 hu
    let p3 := fun hu => k304 hu
    let p4 := of_not_ne (fun hu => k65 p2 p3 hu)
    let p5 := fun hu => k266 hu p4
    let p6 := fun hu => k5 p1 hu
    let p7 := fun hu => k359 hu a1 p5 p6
    let p8 := of_not_ne (fun hu => k35 p0 p7 hu)
    let p9 := of_not_ne (fun hu => k444 p8 hu a0)
    let p10 := fun hu => k374 hu p0 p7 p5
    let p11 := of_not_ne (fun hu => k464 hu p9 a1 p6 p10)
    let p12 := fun hu => k463 hu p7 p5
    let p13 := fun hu => k301 hu
    let p14 := fun hu => k234 p8 hu
    let p15 := of_not_ne (fun hu => k47 hu p13 p14)
    let p16 := fun hu => k267 p15 hu
    let p17 := fun hu => k340 hu p12 p16
    k347 p11 p17 a1
  have k466 : c 33 = 2 → c 22 ≠ 0 → c 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k304 hu
    let p1 := fun hu => k266 a0 hu
    let p2 := of_not_ne (fun hu => k65 hu p0 p1)
    let p3 := fun hu => k95 hu p2
    let p4 := fun hu => k211 hu a0
    let p5 := of_not_ne (fun hu => k30 a1 hu p4)
    let p6 := fun hu => k93 hu p5
    k4 p3 p6 a2
  have k467 : c 39 = 0 → c 1 = 0 → c 3 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k301 hu
    let p1 := fun hu => k238 hu a0
    let p2 := fun hu => k212 hu a0
    let p3 := fun hu => k466 hu p2 a2
    let p4 := fun hu => k359 hu a3 p3 a2
    let p5 := of_not_ne (fun hu => k35 p1 p4 hu)
    let p6 := fun hu => k234 p5 hu
    let p7 := of_not_ne (fun hu => k47 hu p0 p6)
    let p8 := fun hu => k463 hu p4 p3
    let p9 := of_not_ne (fun hu => k340 a1 p8 hu)
    k267 p7 p9
  have k468 : c 1 = 0 → c 3 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k439 hu
    let p1 := fun hu => k72 a0 hu
    let p2 := fun hu => k299 hu
    let p3 := of_not_ne (fun hu => k34 p1 p2 hu)
    let p4 := fun hu => k230 p3 hu
    let p5 := fun hu => k308 hu p0 p4
    let p6 := fun hu => k467 hu a0 a1 a2
    let p7 := of_not_ne (fun hu => k465 hu a2)
    let p8 := fun hu => k245 p7 hu
    let p9 := of_not_ne (fun hu => k52 p6 hu p8)
    let p10 := fun hu => k239 hu p9
    let p11 := of_not_ne (fun hu => k35 p0 p10 hu)
    let p12 := fun hu => k237 p11 hu
    let p13 := of_not_ne (fun hu => k50 hu p5 p12)
    let p14 := fun hu => k220 hu p13
    let p15 := fun hu => k224 hu p9
    let p16 := of_not_ne (fun hu => k31 p14 p15 hu)
    let p17 := fun hu => k301 hu
    let p18 := fun hu => k234 p11 hu
    let p19 := of_not_ne (fun hu => k47 hu p17 p18)
    let p20 := fun hu => k267 p19 hu
    let p21 := of_not_ne (fun hu => k340 a0 hu p20)
    let p22 := of_not_ne (fun hu => k463 p21 p10 hu)
    k217 p16 p22
  have k469 : c 3 ≠ 2 → c 47 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k439 hu
    let p1 := of_not_ne (fun hu => k465 hu a1)
    let p2 := fun hu => k468 hu a0 a1
    let p3 := fun hu => k347 hu p2 a1
    let p4 := of_not_ne (fun hu => k381 p1 p3 hu a0 a1)
    let p5 := fun hu => k127 p4 hu
    let p6 := fun hu => k402 hu p0 p4 p5
    let p7 := fun hu => k245 p1 hu
    let p8 := of_not_ne (fun hu => k52 hu p6 p7)
    let p9 := of_not_ne (fun hu => k368 p8 p4 hu)
    let p10 := fun hu => k212 hu p8
    k466 p9 p10 a0
  have k470 : c 19 ≠ 1 → c 39 = 0 → c 47 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k212 hu a1
    let p1 := of_not_ne (fun hu => k469 hu a2)
    let p2 := fun hu => k94 p1 hu
    let p3 := of_not_ne (fun hu => k30 p0 hu p2)
    let p4 := fun hu => k138 hu p3
    let p5 := of_not_ne (fun hu => k465 hu a2)
    let p6 := fun hu => k142 hu p5
    let p7 := of_not_ne (fun hu => k13 hu p4 p6)
    let p8 := fun hu => k106 hu p7
    let p9 := fun hu => k53 a1 hu
    let p10 := fun hu => k54 a1 hu
    let p11 := fun hu => k297 hu
    let p12 := fun hu => k91 p1 hu
    let p13 := of_not_ne (fun hu => k28 hu p11 p12)
    let p14 := fun hu => k204 p13 hu
    let p15 := fun hu => k89 p1 hu
    let p16 := fun hu => k304 hu
    let p17 := fun hu => k96 p1 hu
    let p18 := of_not_ne (fun hu => k65 hu p16 p17)
    let p19 := fun hu => k265 hu p18
    let p20 := of_not_ne (fun hu => k398 p9 p10 p6 p14 p2 p15 hu a0 p19)
    let p21 := fun hu => k12 p20 hu
    let p22 := fun hu => k315 hu p21
    let p23 := fun hu => k5 hu p1
    let p24 := fun hu => k436 p20 hu p22 p23 a2
    k7 p8 p24 p15
  have k471 : c 39 = 0 → c 47 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k297 hu
    let p1 := of_not_ne (fun hu => k469 hu a1)
    let p2 := fun hu => k91 p1 hu
    let p3 := of_not_ne (fun hu => k28 hu p0 p2)
    let p4 := fun hu => k204 p3 hu
    let p5 := fun hu => k212 hu a0
    let p6 := fun hu => k94 p1 hu
    let p7 := of_not_ne (fun hu => k30 p5 hu p6)
    let p8 := fun hu => k138 hu p7
    let p9 := of_not_ne (fun hu => k465 hu a1)
    let p10 := fun hu => k142 hu p9
    let p11 := of_not_ne (fun hu => k13 hu p8 p10)
    let p12 := fun hu => k106 hu p11
    let p13 := fun hu => k89 p1 hu
    let p14 := of_not_ne (fun hu => k7 p12 hu p13)
    let p15 := fun hu => k110 p14 hu
    let p16 := of_not_ne (fun hu => k29 p4 p15 hu)
    let p17 := fun hu => k209 p16 hu
    let p18 := fun hu => k327 hu p17 p4
    let p19 := fun hu => k413 hu p18 a1
    let p20 := of_not_ne (fun hu => k470 hu a0 a1)
    let p21 := fun hu => k70 hu p20
    let p22 := of_not_ne (fun hu => k2 p19 p21 hu)
    let p23 := fun hu => k202 p20 hu
    let p24 := fun hu => k150 hu p20
    let p25 := fun hu => k53 a0 hu
    let p26 := fun hu => k238 hu a0
    let p27 := fun hu => k304 hu
    let p28 := fun hu => k96 p1 hu
    let p29 := of_not_ne (fun hu => k65 hu p27 p28)
    let p30 := fun hu => k265 hu p29
    let p31 := fun hu => k396 hu p25 p26 p6 p30
    let p32 := of_not_ne (fun hu => k16 hu p24 p31)
    let p33 := fun hu => k156 p32 hu
    let p34 := of_not_ne (fun hu => k395 a0 hu p6 p30)
    let p35 := fun hu => k221 p34 hu
    let p36 := of_not_ne (fun hu => k50 p33 p35 hu)
    let p37 := fun hu => k277 p36 hu
    let p38 := of_not_ne (fun hu => k56 hu p23 p37)
    let p39 := fun hu => k229 hu p38
    let p40 := fun hu => k299 hu
    let p41 := of_not_ne (fun hu => k34 p39 p40 hu)
    k73 p22 p41
  have k472 : c 14 = 0 → c 42 ≠ 0 → c 47 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k471 hu a2
    let p1 := of_not_ne (fun hu => k465 hu a2)
    let p2 := fun hu => k245 p1 hu
    let p3 := of_not_ne (fun hu => k52 p0 hu p2)
    let p4 := fun hu => k213 hu p3
    let p5 := of_not_ne (fun hu => k469 hu a2)
    let p6 := fun hu => k94 p5 hu
    let p7 := of_not_ne (fun hu => k30 hu p4 p6)
    let p8 := fun hu => k137 hu p7
    let p9 := fun hu => k142 hu p1
    let p10 := of_not_ne (fun hu => k13 p8 hu p9)
    let p11 := fun hu => k107 hu p10
    let p12 := fun hu => k89 p5 hu
    let p13 := of_not_ne (fun hu => k7 hu p11 p12)
    let p14 := fun hu => k112 p13 hu
    let p15 := fun hu => k174 a0 hu
    let p16 := fun hu => k177 a0 hu
    let p17 := of_not_ne (fun hu => k64 p16 hu a2)
    let p18 := fun hu => k284 hu p17
    let p19 := of_not_ne (fun hu => k59 a1 p18 hu)
    let p20 := fun hu => k258 hu p19
    let p21 := of_not_ne (fun hu => k41 p15 hu p20)
    let p22 := fun hu => k249 hu p21
    let p23 := fun hu => k300 hu
    let p24 := fun hu => k242 p1 hu
    let p25 := of_not_ne (fun hu => k46 hu p23 p24)
    let p26 := fun hu => k183 hu p25
    let p27 := fun hu => k135 p10 hu
    let p28 := of_not_ne (fun hu => k22 p26 p27 hu)
    let p29 := fun hu => k182 p28 hu
    k39 p14 p22 p29
  have k473 : c 8 = 1 → c 39 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k127 a0 hu
    let p1 := of_not_ne (fun hu => k402 a1 hu a0 p0)
    k439 p1
  have k474 : c 47 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k471 hu a0
    let p1 := of_not_ne (fun hu => k465 hu a0)
    let p2 := fun hu => k245 p1 hu
    let p3 := of_not_ne (fun hu => k52 p0 hu p2)
    let p4 := fun hu => k224 hu p3
    let p5 := fun hu => k294 hu
    let p6 := fun hu => k300 hu
    let p7 := fun hu => k242 p1 hu
    let p8 := of_not_ne (fun hu => k46 hu p6 p7)
    let p9 := fun hu => k183 hu p8
    let p10 := fun hu => k213 hu p3
    let p11 := of_not_ne (fun hu => k469 hu a0)
    let p12 := fun hu => k94 p11 hu
    let p13 := of_not_ne (fun hu => k30 hu p10 p12)
    let p14 := fun hu => k137 hu p13
    let p15 := fun hu => k142 hu p1
    let p16 := of_not_ne (fun hu => k13 p14 hu p15)
    let p17 := fun hu => k135 p16 hu
    let p18 := of_not_ne (fun hu => k22 p9 p17 hu)
    let p19 := fun hu => k119 hu p18
    let p20 := of_not_ne (fun hu => k10 hu p5 p19)
    let p21 := fun hu => k120 p20 hu
    let p22 := fun hu => k107 hu p16
    let p23 := fun hu => k89 p11 hu
    let p24 := of_not_ne (fun hu => k7 hu p22 p23)
    let p25 := fun hu => k112 p24 hu
    let p26 := fun hu => k182 p18 hu
    let p27 := of_not_ne (fun hu => k39 p25 hu p26)
    let p28 := fun hu => k186 hu p27
    let p29 := of_not_ne (fun hu => k23 p21 p28 hu)
    let p30 := fun hu => k473 hu p3
    let p31 := of_not_ne (fun hu => k358 hu p29 p30 a0)
    let p32 := of_not_ne (fun hu => k472 p31 hu a0)
    let p33 := of_not_ne (fun hu => k347 p32 hu a0)
    let p34 := fun hu => k301 hu
    let p35 := fun hu => k439 hu
    let p36 := fun hu => k239 hu p3
    let p37 := of_not_ne (fun hu => k35 p35 p36 hu)
    let p38 := fun hu => k234 p37 hu
    let p39 := of_not_ne (fun hu => k47 hu p34 p38)
    let p40 := fun hu => k267 p39 hu
    let p41 := of_not_ne (fun hu => k340 p33 hu p40)
    let p42 := of_not_ne (fun hu => k463 p41 p36 hu)
    let p43 := fun hu => k217 hu p42
    let p44 := of_not_ne (fun hu => k31 hu p4 p43)
    let p45 := fun hu => k151 hu p41
    let p46 := fun hu => k27 hu p41
    let p47 := of_not_ne (fun hu => k370 p35 hu p45 p46 p36)
    k220 p44 p47
  have k475 : c 1 = 2 → False := fun a0 =>
    let p0 := fun hu => k78 a0 hu
    k474 p0
  have k476 : c 8 = 2 → False := fun a0 =>
    let p0 := fun hu => k133 a0 hu
    k474 p0
  have k477 : c 14 = 2 → False := fun a0 =>
    let p0 := fun hu => k179 a0 hu
    k474 p0
  have k478 : c 42 = 2 → False := fun a0 =>
    let p0 := fun hu => k285 a0 hu
    k474 p0
  have k479 : c 48 = 2 → False := fun a0 =>
    let p0 := fun hu => k439 hu
    let p1 := fun hu => k96 hu a0
    let p2 := of_not_ne (fun hu => k469 p1 hu)
    k318 p0 p2 a0
  have k480 : c 10 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k315 a0 hu)
    k476 p0
  have k481 : c 16 = 0 → False := fun a0 =>
    let p0 := fun hu => k480 hu
    let p1 := fun hu => k477 hu
    k309 a0 p0 p1
  have k482 : c 48 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k304 hu
    let p1 := fun hu => k479 hu
    k65 a0 p0 p1
  have k483 : c 3 = 0 → False := fun a0 =>
    let p0 := fun hu => k95 a0 hu
    k482 p0
  have k484 : c 39 = 1 → c 38 ≠ 1 → c 11 ≠ 2 → c 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k439 hu
    let p1 := fun hu => k239 hu a0
    let p2 := of_not_ne (fun hu => k370 p0 hu a2 a3 p1)
    let p3 := fun hu => k220 hu p2
    let p4 := fun hu => k224 hu a0
    let p5 := fun hu => k55 a0 hu
    let p6 := of_not_ne (fun hu => k387 hu p5 a1 p0 a2 a3)
    let p7 := fun hu => k217 hu p6
    k31 p3 p4 p7
  have k485 : c 39 = 2 → False := fun a0 =>
    let p0 := fun hu => k245 hu a0
    let p1 := fun hu => k214 hu a0
    let p2 := of_not_ne (fun hu => k465 p0 hu)
    let p3 := fun hu => k480 hu
    let p4 := fun hu => k483 hu
    k410 p0 p1 p2 p3 p4
  have k486 : c 19 ≠ 1 → c 39 = 1 → c 19 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k26 a2 a0 hu)
    let p1 := fun hu => k151 hu p0
    let p2 := of_not_ne (fun hu => k484 a1 hu p1 a0)
    let p3 := fun hu => k439 hu
    let p4 := fun hu => k203 p0 hu
    k308 p2 p3 p4
  have k487 : c 39 = 1 → c 19 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k486 hu a0 a1)
    let p1 := fun hu => k70 hu p0
    let p2 := fun hu => k475 hu
    let p3 := of_not_ne (fun hu => k2 hu p1 p2)
    let p4 := fun hu => k27 p0 hu
    let p5 := fun hu => k301 hu
    let p6 := fun hu => k439 hu
    let p7 := fun hu => k239 hu a0
    let p8 := of_not_ne (fun hu => k35 p6 p7 hu)
    let p9 := fun hu => k234 p8 hu
    let p10 := of_not_ne (fun hu => k47 hu p5 p9)
    let p11 := fun hu => k267 p10 hu
    k340 p3 p4 p11
  have k488 : c 33 = 2 → c 29 ≠ 2 → c 22 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k211 hu a0
    let p1 := of_not_ne (fun hu => k30 a2 hu p0)
    let p2 := fun hu => k138 hu p1
    let p3 := of_not_ne (fun hu => k474 hu)
    let p4 := fun hu => k480 hu
    let p5 := of_not_ne (fun hu => k466 a0 a2 hu)
    let p6 := of_not_ne (fun hu => k391 p3 p4 hu p5)
    let p7 := fun hu => k142 hu p6
    let p8 := of_not_ne (fun hu => k13 hu p2 p7)
    let p9 := fun hu => k106 hu p8
    let p10 := fun hu => k89 p5 hu
    let p11 := of_not_ne (fun hu => k7 p9 hu p10)
    let p12 := fun hu => k483 hu
    let p13 := of_not_ne (fun hu => k406 p11 a1 hu p12)
    let p14 := fun hu => k42 p13 hu
    let p15 := fun hu => k297 hu
    let p16 := fun hu => k91 p5 hu
    let p17 := of_not_ne (fun hu => k28 hu p15 p16)
    let p18 := fun hu => k204 p17 hu
    let p19 := fun hu => k327 hu p14 p18
    let p20 := fun hu => k257 p13 hu
    let p21 := fun hu => k478 hu
    k59 p19 p20 p21
  have k489 : c 33 ≠ 2 → c 23 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k474 hu)
    let p1 := fun hu => k307 hu p0 a0
    let p2 := fun hu => k439 hu
    let p3 := fun hu => k305 hu p0 a0
    let p4 := fun hu => k308 hu p2 p3
    let p5 := of_not_ne (fun hu => k316 a1 hu a0)
    let p6 := fun hu => k222 p5 hu
    k50 p1 p4 p6
  have k490 : c 33 = 2 → c 22 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k488 a0 hu a1)
    let p1 := fun hu => k250 p0 hu
    let p2 := fun hu => k297 hu
    let p3 := of_not_ne (fun hu => k466 a0 a1 hu)
    let p4 := fun hu => k91 p3 hu
    let p5 := of_not_ne (fun hu => k28 hu p2 p4)
    let p6 := fun hu => k204 p5 hu
    let p7 := fun hu => k327 hu p1 p6
    let p8 := fun hu => k481 hu
    let p9 := fun hu => k477 hu
    let p10 := of_not_ne (fun hu => k312 p0 p8 hu p9)
    let p11 := fun hu => k257 p10 hu
    let p12 := fun hu => k478 hu
    k59 p7 p11 p12
  have k491 : c 39 = 0 → False := fun a0 =>
    let p0 := fun hu => k223 hu a0
    let p1 := of_not_ne (fun hu => k489 hu p0)
    let p2 := fun hu => k212 hu a0
    k490 p1 p2
  have k492 : c 39 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k491 hu
    let p1 := fun hu => k485 hu
    k52 p0 a0 p1
  have k493 : c 8 = 1 → False := fun a0 =>
    let p0 := fun hu => k473 a0 hu
    k492 p0
  have k494 : c 19 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k487 hu a0
    k492 p0
  have k495 : c 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k493 hu
    let p1 := fun hu => k476 hu
    k11 a0 p0 p1
  have k496 : False := 
    let p0 := of_not_ne (fun hu => k495 hu)
    let p1 := of_not_ne (fun hu => k494 hu)
    k126 p0 p1
  exact k496
