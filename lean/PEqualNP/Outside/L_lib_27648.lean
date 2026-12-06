import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27648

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

end PEqualNP.Outside.L_lib_27648

open PEqualNP.Outside.L_lib_27648 in
theorem PEqualNP.Outside.L_lib_27648 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 8), (0, 32), (0, 34), (1, 18), (1, 28), (1, 51), (2, 3), (2, 11), (2, 14), (2, 22), (3, 23), (3, 26), (3, 33), (4, 28), (4, 30), (4, 39), (5, 23), (5, 32), (5, 44), (6, 12), (6, 29), (6, 43), (6, 53), (7, 11), (7, 14), (7, 41), (7, 44), (8, 10), (8, 36), (8, 40), (9, 11), (9, 32), (9, 44), (10, 17), (10, 25), (10, 35), (11, 26), (12, 21), (12, 28), (13, 28), (13, 29), (13, 30), (14, 48), (15, 28), (15, 46), (15, 53), (16, 18), (16, 28), (16, 46), (17, 18), (17, 34), (18, 52), (19, 45), (19, 48), (19, 50), (19, 54), (20, 25), (20, 34), (20, 50), (21, 46), (21, 47), (21, 53), (22, 23), (22, 32), (23, 38), (24, 27), (24, 29), (24, 30), (24, 43), (25, 36), (25, 39), (26, 32), (27, 28), (27, 51), (28, 37), (28, 43), (28, 47), (28, 49), (29, 37), (30, 51), (31, 34), (31, 45), (31, 50), (32, 33), (32, 40), (32, 41), (32, 45), (33, 38), (34, 35), (34, 36), (34, 42), (34, 48), (34, 54), (35, 40), (37, 53), (38, 41), (38, 44), (39, 49), (39, 50), (39, 51), (39, 54), (40, 42), (42, 45), (46, 52), (47, 52), (49, 52)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 1) (col0 28) (col0 n)
  have h : ∀ e ∈ [(0, 8), (0, 32), (0, 34), (1, 18), (1, 28), (1, 51), (2, 3), (2, 11), (2, 14), (2, 22), (3, 23), (3, 26), (3, 33), (4, 28), (4, 30), (4, 39), (5, 23), (5, 32), (5, 44), (6, 12), (6, 29), (6, 43), (6, 53), (7, 11), (7, 14), (7, 41), (7, 44), (8, 10), (8, 36), (8, 40), (9, 11), (9, 32), (9, 44), (10, 17), (10, 25), (10, 35), (11, 26), (12, 21), (12, 28), (13, 28), (13, 29), (13, 30), (14, 48), (15, 28), (15, 46), (15, 53), (16, 18), (16, 28), (16, 46), (17, 18), (17, 34), (18, 52), (19, 45), (19, 48), (19, 50), (19, 54), (20, 25), (20, 34), (20, 50), (21, 46), (21, 47), (21, 53), (22, 23), (22, 32), (23, 38), (24, 27), (24, 29), (24, 30), (24, 43), (25, 36), (25, 39), (26, 32), (27, 28), (27, 51), (28, 37), (28, 43), (28, 47), (28, 49), (29, 37), (30, 51), (31, 34), (31, 45), (31, 50), (32, 33), (32, 40), (32, 41), (32, 45), (33, 38), (34, 35), (34, 36), (34, 42), (34, 48), (34, 54), (35, 40), (37, 53), (38, 41), (38, 44), (39, 49), (39, 50), (39, 51), (39, 54), (40, 42), (42, 45), (46, 52), (47, 52), (49, 52)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 1) (col0 28) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 1 = 0 := perm_left (col0 1) (col0 28)
  have cv0 : c 28 = 1 := perm_right (col0 1) (col0 28) h_uv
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
  have ⟨e102, h⟩ := peel h
  have ⟨e103, h⟩ := peel h
  have ⟨e104, h⟩ := peel h
  have e105 := (peel h).1
  have k0 : c 1 ≠ 0 → False := fun h => h cu0
  have k1 : c 28 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k4 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 3 = 0 → c 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k9 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k10 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k11 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k12 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k13 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k14 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k15 : c 10 = 1 → c 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k18 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k19 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k20 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k21 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k22 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k23 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k24 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k25 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k26 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k27 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k28 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k29 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k30 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k31 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k32 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k33 : c 25 = 0 → c 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k35 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k36 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k37 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k38 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k39 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k40 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k41 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k42 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k43 : c 34 = 1 → c 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k44 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k45 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k46 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k47 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k48 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k49 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k50 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k51 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k52 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k53 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k54 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k55 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k56 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k57 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k58 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k59 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k60 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k61 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k62 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k63 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k64 : c 0 = 0 → c 8 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k65 : c 0 = 1 → c 8 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k66 : c 0 = 2 → c 8 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k67 : c 0 = 0 → c 32 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k68 : c 0 = 1 → c 32 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k69 : c 0 = 2 → c 32 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k70 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k71 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k72 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k73 : c 1 = 0 → c 18 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k74 : c 1 = 0 → c 51 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k75 : c 2 = 0 → c 3 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k76 : c 2 = 1 → c 3 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k77 : c 2 = 2 → c 3 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k78 : c 2 = 0 → c 11 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k79 : c 2 = 1 → c 11 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k80 : c 2 = 2 → c 11 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k81 : c 2 = 0 → c 14 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k82 : c 2 = 1 → c 14 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k83 : c 2 = 2 → c 14 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k84 : c 2 = 0 → c 22 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k85 : c 2 = 1 → c 22 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k86 : c 2 = 2 → c 22 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k87 : c 3 = 0 → c 23 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k88 : c 3 = 1 → c 23 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k89 : c 3 = 2 → c 23 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k90 : c 3 = 0 → c 26 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k91 : c 3 = 1 → c 26 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k92 : c 3 = 2 → c 26 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k93 : c 3 = 0 → c 33 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k94 : c 3 = 1 → c 33 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k95 : c 3 = 2 → c 33 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k96 : c 4 = 1 → c 28 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k97 : c 4 = 0 → c 30 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k98 : c 4 = 2 → c 30 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k99 : c 4 = 0 → c 39 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k100 : c 4 = 2 → c 39 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k101 : c 5 = 0 → c 23 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k102 : c 5 = 1 → c 23 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k103 : c 5 = 2 → c 23 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k104 : c 5 = 0 → c 32 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k105 : c 5 = 1 → c 32 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k106 : c 5 = 2 → c 32 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k107 : c 5 = 0 → c 44 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k108 : c 5 = 1 → c 44 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k109 : c 5 = 2 → c 44 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k110 : c 6 = 0 → c 12 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k111 : c 6 = 2 → c 12 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k112 : c 6 = 0 → c 29 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k113 : c 6 = 1 → c 29 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k114 : c 6 = 2 → c 29 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k115 : c 6 = 0 → c 43 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k116 : c 6 = 2 → c 43 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k117 : c 6 = 0 → c 53 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k118 : c 6 = 1 → c 53 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k119 : c 6 = 2 → c 53 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k120 : c 7 = 0 → c 11 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k121 : c 7 = 1 → c 11 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k122 : c 7 = 2 → c 11 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k123 : c 7 = 0 → c 14 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k124 : c 7 = 1 → c 14 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k125 : c 7 = 2 → c 14 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k126 : c 7 = 0 → c 41 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k127 : c 7 = 1 → c 41 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k128 : c 7 = 2 → c 41 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k129 : c 7 = 0 → c 44 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k130 : c 7 = 1 → c 44 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k131 : c 7 = 2 → c 44 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k132 : c 8 = 0 → c 10 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k133 : c 8 = 1 → c 10 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k134 : c 8 = 2 → c 10 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k135 : c 8 = 0 → c 36 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k136 : c 8 = 1 → c 36 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k137 : c 8 = 2 → c 36 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k138 : c 8 = 0 → c 40 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k139 : c 8 = 1 → c 40 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k140 : c 8 = 2 → c 40 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k141 : c 9 = 0 → c 11 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k142 : c 9 = 1 → c 11 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k143 : c 9 = 2 → c 11 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k144 : c 9 = 0 → c 32 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k145 : c 9 = 1 → c 32 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k146 : c 9 = 2 → c 32 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k147 : c 9 = 0 → c 44 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k148 : c 9 = 1 → c 44 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k149 : c 9 = 2 → c 44 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k150 : c 10 = 0 → c 17 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k151 : c 10 = 1 → c 17 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k152 : c 10 = 2 → c 17 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k153 : c 10 = 0 → c 25 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k154 : c 10 = 1 → c 25 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k155 : c 10 = 2 → c 25 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k156 : c 10 = 0 → c 35 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k157 : c 10 = 1 → c 35 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k158 : c 10 = 2 → c 35 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k159 : c 11 = 0 → c 26 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k160 : c 11 = 1 → c 26 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k161 : c 11 = 2 → c 26 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k162 : c 12 = 0 → c 21 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k163 : c 12 = 2 → c 21 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k164 : c 12 = 1 → c 28 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k165 : c 13 = 1 → c 28 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k166 : c 13 = 0 → c 29 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k167 : c 13 = 2 → c 29 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k168 : c 13 = 0 → c 30 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k169 : c 13 = 2 → c 30 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k170 : c 14 = 0 → c 48 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k171 : c 14 = 1 → c 48 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k172 : c 14 = 2 → c 48 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k173 : c 15 = 1 → c 28 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k174 : c 15 = 0 → c 46 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k175 : c 15 = 2 → c 46 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k176 : c 15 = 0 → c 53 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k177 : c 15 = 2 → c 53 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k178 : c 16 = 2 → c 18 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k179 : c 16 = 1 → c 28 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k180 : c 16 = 0 → c 46 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k181 : c 17 = 1 → c 18 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k182 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k183 : c 17 = 0 → c 34 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k184 : c 17 = 1 → c 34 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k185 : c 17 = 2 → c 34 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k186 : c 18 = 1 → c 52 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k187 : c 18 = 2 → c 52 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k188 : c 19 = 0 → c 45 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k189 : c 19 = 1 → c 45 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k190 : c 19 = 2 → c 45 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k191 : c 19 = 0 → c 48 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k192 : c 19 = 1 → c 48 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k193 : c 19 = 2 → c 48 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k194 : c 19 = 0 → c 50 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k195 : c 19 = 1 → c 50 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k196 : c 19 = 2 → c 50 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k197 : c 19 = 0 → c 54 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k198 : c 19 = 1 → c 54 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k199 : c 19 = 2 → c 54 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k200 : c 20 = 0 → c 25 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k201 : c 20 = 1 → c 25 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k202 : c 20 = 2 → c 25 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k203 : c 20 = 1 → c 34 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k204 : c 20 = 2 → c 34 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k205 : c 20 = 0 → c 50 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k206 : c 20 = 1 → c 50 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k207 : c 20 = 2 → c 50 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k208 : c 21 = 1 → c 46 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k209 : c 21 = 2 → c 46 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k210 : c 21 = 0 → c 47 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k211 : c 21 = 2 → c 47 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k212 : c 21 = 0 → c 53 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k213 : c 21 = 1 → c 53 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k214 : c 21 = 2 → c 53 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k215 : c 22 = 0 → c 23 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k216 : c 22 = 1 → c 23 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k217 : c 22 = 2 → c 23 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k218 : c 22 = 0 → c 32 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k219 : c 22 = 1 → c 32 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k220 : c 22 = 2 → c 32 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k221 : c 23 = 0 → c 38 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k222 : c 23 = 1 → c 38 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k223 : c 23 = 2 → c 38 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k224 : c 24 = 0 → c 27 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k225 : c 24 = 1 → c 29 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k226 : c 24 = 2 → c 29 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k227 : c 24 = 0 → c 30 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k228 : c 24 = 1 → c 30 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k229 : c 24 = 2 → c 30 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k230 : c 24 = 0 → c 43 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k231 : c 24 = 2 → c 43 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k232 : c 25 = 0 → c 36 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k233 : c 25 = 1 → c 36 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k234 : c 25 = 2 → c 36 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k235 : c 25 = 1 → c 39 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k236 : c 25 = 2 → c 39 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k237 : c 26 = 0 → c 32 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k238 : c 26 = 1 → c 32 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k239 : c 26 = 2 → c 32 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k240 : c 27 = 1 → c 28 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k241 : c 27 = 2 → c 51 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k242 : c 28 = 1 → c 37 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k243 : c 28 = 1 → c 43 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k244 : c 28 = 1 → c 47 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k245 : c 28 = 1 → c 49 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k246 : c 29 = 0 → c 37 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k247 : c 29 = 2 → c 37 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k248 : c 30 = 1 → c 51 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k249 : c 30 = 2 → c 51 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k250 : c 31 = 0 → c 34 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k251 : c 31 = 1 → c 34 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k252 : c 31 = 2 → c 34 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k253 : c 31 = 0 → c 45 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k254 : c 31 = 1 → c 45 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k255 : c 31 = 2 → c 45 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k256 : c 31 = 0 → c 50 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k257 : c 31 = 1 → c 50 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k258 : c 31 = 2 → c 50 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k259 : c 32 = 0 → c 33 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k260 : c 32 = 1 → c 33 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k261 : c 32 = 2 → c 33 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k262 : c 32 = 0 → c 40 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k263 : c 32 = 1 → c 40 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k264 : c 32 = 2 → c 40 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k265 : c 32 = 0 → c 41 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k266 : c 32 = 1 → c 41 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k267 : c 32 = 2 → c 41 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k268 : c 32 = 0 → c 45 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k269 : c 32 = 1 → c 45 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k270 : c 32 = 2 → c 45 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k271 : c 33 = 0 → c 38 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k272 : c 33 = 1 → c 38 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k273 : c 33 = 2 → c 38 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k274 : c 34 = 0 → c 35 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k275 : c 34 = 1 → c 35 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k276 : c 34 = 2 → c 35 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k277 : c 34 = 0 → c 36 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k278 : c 34 = 1 → c 36 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k279 : c 34 = 2 → c 36 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k280 : c 34 = 0 → c 42 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k281 : c 34 = 1 → c 42 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k282 : c 34 = 2 → c 42 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k283 : c 34 = 0 → c 48 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k284 : c 34 = 1 → c 48 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k285 : c 34 = 2 → c 48 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k286 : c 34 = 0 → c 54 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k287 : c 34 = 1 → c 54 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k288 : c 34 = 2 → c 54 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k289 : c 35 = 0 → c 40 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k290 : c 35 = 1 → c 40 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k291 : c 35 = 2 → c 40 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k292 : c 37 = 0 → c 53 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k293 : c 37 = 2 → c 53 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k294 : c 38 = 0 → c 41 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k295 : c 38 = 1 → c 41 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k296 : c 38 = 2 → c 41 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k297 : c 38 = 0 → c 44 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k298 : c 38 = 1 → c 44 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k299 : c 38 = 2 → c 44 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k300 : c 39 = 0 → c 49 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k301 : c 39 = 2 → c 49 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k302 : c 39 = 1 → c 50 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k303 : c 39 = 2 → c 50 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k304 : c 39 = 1 → c 51 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k305 : c 39 = 2 → c 51 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k306 : c 39 = 0 → c 54 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k307 : c 39 = 1 → c 54 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k308 : c 39 = 2 → c 54 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k309 : c 40 = 0 → c 42 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k310 : c 40 = 1 → c 42 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k311 : c 40 = 2 → c 42 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k312 : c 42 = 0 → c 45 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k313 : c 42 = 1 → c 45 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k314 : c 42 = 2 → c 45 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k315 : c 46 = 0 → c 52 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k316 : c 46 = 1 → c 52 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k317 : c 46 = 2 → c 52 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k318 : c 47 = 0 → c 52 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k319 : c 47 = 2 → c 52 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k320 : c 49 = 0 → c 52 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k321 : c 49 = 2 → c 52 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k322:c 18 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k73 p0 a0
  have k323:c 51 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k74 p0 a0
  have k324:c 4 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k96 a0 p0
  have k325:c 12 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k164 a0 p0
  have k326:c 13 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k165 a0 p0
  have k327:c 15 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k173 a0 p0
  have k328:c 16 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k179 a0 p0
  have k329:c 27 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k240 a0 p0
  have k330:c 37 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k242 p0 a0
  have k331:c 43 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k243 p0 a0
  have k332:c 47 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k244 p0 a0
  have k333:c 49 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k245 p0 a0
  have k334:c 52 = 2 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k332 hu
   let p1:=fun hu=>k319 hu a0
   let p2:=nn (fun hu=>k56 hu p0 p1)
   let p3:=fun hu=>k210 hu p2
   let p4:=fun hu=>k214 hu a1
   let p5:=nn (fun hu=>k27 p3 hu p4)
   let p6:=fun hu=>k327 hu
   let p7:=fun hu=>k177 hu a1
   let p8:=nn (fun hu=>k21 hu p6 p7)
   let p9:=fun hu=>k174 p8 hu
   let p10:=fun hu=>k317 hu a0
   let p11:=nn (fun hu=>k55 p9 hu p10)
   k208 p5 p11
  have k335:c 24 = 1 → c 30 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k228 a0 hu
   let p1:=nn (fun hu=>k37 hu p0 a1)
   let p2:=fun hu=>k168 hu p1
   let p3:=fun hu=>k326 hu
   let p4:=fun hu=>k225 a0 hu
   let p5:=nn (fun hu=>k36 a2 p4 hu)
   let p6:=fun hu=>k167 hu p5
   k19 p2 p3 p6
  have k336:c 24 = 2 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k331 hu
   let p1:=fun hu=>k231 a0 hu
   let p2:=nn (fun hu=>k52 hu p0 p1)
   let p3:=fun hu=>k115 hu p2
   let p4:=fun hu=>k119 hu a1
   let p5:=nn (fun hu=>k9 p3 hu p4)
   let p6:=fun hu=>k330 hu
   let p7:=fun hu=>k293 hu a1
   let p8:=nn (fun hu=>k46 hu p6 p7)
   let p9:=fun hu=>k246 hu p8
   let p10:=fun hu=>k226 a0 hu
   let p11:=nn (fun hu=>k36 p9 hu p10)
   k113 p5 p11
  have k337:c 24 = 0 → c 39 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k323 hu
   let p1:=fun hu=>k224 a0 hu
   let p2:=fun hu=>k329 hu
   let p3:=nn (fun hu=>k35 p1 p2 hu)
   let p4:=fun hu=>k241 p3 hu
   let p5:=nn (fun hu=>k60 p0 hu p4)
   let p6:=fun hu=>k304 hu p5
   let p7:=nn (fun hu=>k48 hu p6 a1)
   let p8:=fun hu=>k99 hu p7
   let p9:=fun hu=>k324 hu
   let p10:=fun hu=>k227 a0 hu
   let p11:=fun hu=>k248 hu p5
   let p12:=nn (fun hu=>k37 p10 p11 hu)
   let p13:=fun hu=>k98 hu p12
   k7 p8 p9 p13
  have k338:c 30 = 2 → c 39 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k324 hu
   let p1:=fun hu=>k98 hu a0
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k99 p2 hu
   let p4:=fun hu=>k323 hu
   let p5:=fun hu=>k249 a0 hu
   let p6:=nn (fun hu=>k60 p4 hu p5)
   let p7:=fun hu=>k304 hu p6
   k48 p3 p7 a1
  have k339:c 52 = 1 → c 46 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k316 hu a0
   let p1:=nn (fun hu=>k55 hu p0 a1)
   let p2:=fun hu=>k180 hu p1
   let p3:=fun hu=>k328 hu
   let p4:=fun hu=>k322 hu
   let p5:=fun hu=>k186 hu a0
   let p6:=nn (fun hu=>k24 p4 p5 hu)
   let p7:=fun hu=>k178 hu p6
   k22 p2 p3 p7
  have k340:c 53 = 0 → c 52 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k212 hu a0
   let p1:=fun hu=>k176 hu a0
   let p2:=fun hu=>k327 hu
   let p3:=nn (fun hu=>k21 p1 p2 hu)
   let p4:=fun hu=>k175 p3 hu
   let p5:=fun hu=>k339 hu p4
   let p6:=nn (fun hu=>k61 hu p5 a1)
   let p7:=fun hu=>k315 hu p6
   let p8:=nn (fun hu=>k55 p7 hu p4)
   let p9:=fun hu=>k208 hu p8
   let p10:=fun hu=>k318 hu p6
   let p11:=fun hu=>k332 hu
   let p12:=nn (fun hu=>k56 p10 p11 hu)
   let p13:=fun hu=>k211 hu p12
   k27 p0 p9 p13
  have k341:c 52 ≠ 2 → c 29 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k332 hu
   let p1:=fun hu=>k325 hu
   let p2:=fun hu=>k112 hu a1
   let p3:=fun hu=>k340 hu a0
   let p4:=fun hu=>k246 a1 hu
   let p5:=fun hu=>k330 hu
   let p6:=nn (fun hu=>k46 p4 p5 hu)
   let p7:=fun hu=>k293 p6 hu
   let p8:=nn (fun hu=>k62 p3 hu p7)
   let p9:=fun hu=>k118 hu p8
   let p10:=nn (fun hu=>k9 p2 p9 hu)
   let p11:=fun hu=>k111 p10 hu
   let p12:=nn (fun hu=>k18 hu p1 p11)
   let p13:=fun hu=>k162 p12 hu
   let p14:=fun hu=>k213 hu p8
   let p15:=nn (fun hu=>k27 p13 p14 hu)
   let p16:=fun hu=>k211 p15 hu
   let p17:=nn (fun hu=>k56 hu p0 p16)
   let p18:=fun hu=>k209 p15 hu
   let p19:=fun hu=>k339 hu p18
   let p20:=nn (fun hu=>k61 hu p19 a0)
   k318 p17 p20
  have k342:c 40 = 2 → c 10 ≠ 2 → c 36 ≠ 0 → c 35 ≠ 0 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k291 hu a0
   let p1:=nn (fun hu=>k44 a3 hu p0)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k13 hu p2 a1)
   let p4:=fun hu=>k132 hu p3
   let p5:=fun hu=>k140 hu a0
   let p6:=nn (fun hu=>k11 p4 hu p5)
   let p7:=fun hu=>k136 p6 hu
   let p8:=fun hu=>k153 p3 hu
   let p9:=nn (fun hu=>k32 p8 a4 hu)
   let p10:=fun hu=>k234 p9 hu
   k45 a2 p7 p10
  have k343:c 42 = 1 → c 32 ≠ 2 → c 25 ≠ 1 → c 17 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k310 hu a0
   let p1:=fun hu=>k281 hu a0
   let p2:=nn (fun hu=>k42 hu p1 a4)
   let p3:=fun hu=>k183 hu p2
   let p4:=nn (fun hu=>k23 p3 a3 hu)
   let p5:=fun hu=>k152 hu p4
   let p6:=fun hu=>k277 p2 hu
   let p7:=fun hu=>k274 p2 hu
   let p8:=fun hu=>k342 hu p5 p6 p7 a2
   let p9:=nn (fun hu=>k49 hu p0 p8)
   let p10:=fun hu=>k138 hu p9
   let p11:=fun hu=>k70 hu p2
   let p12:=fun hu=>k262 hu p9
   let p13:=nn (fun hu=>k39 p12 hu a1)
   let p14:=fun hu=>k68 hu p13
   let p15:=nn (fun hu=>k2 p11 p14 hu)
   let p16:=fun hu=>k66 p15 hu
   let p17:=nn (fun hu=>k11 p10 hu p16)
   let p18:=fun hu=>k133 p17 hu
   let p19:=nn (fun hu=>k13 hu p18 p5)
   let p20:=fun hu=>k153 p19 hu
   let p21:=fun hu=>k136 p17 hu
   let p22:=nn (fun hu=>k45 p6 p21 hu)
   let p23:=fun hu=>k234 hu p22
   k32 p20 a2 p23
  have k344:c 40 = 1 → c 8 ≠ 0 → c 0 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k263 hu a0
   let p1:=nn (fun hu=>k39 hu p0 a3)
   let p2:=fun hu=>k67 hu p1
   let p3:=fun hu=>k139 hu a0
   let p4:=nn (fun hu=>k11 a1 p3 hu)
   let p5:=fun hu=>k66 hu p4
   k2 p2 a2 p5
  have k345:c 45 = 2 → c 20 ≠ 2 → c 25 ≠ 1 → c 17 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k270 hu a0
   let p1:=fun hu=>k343 hu p0 a2 a3 a4
   let p2:=fun hu=>k314 hu a0
   let p3:=nn (fun hu=>k51 hu p1 p2)
   let p4:=fun hu=>k280 hu p3
   let p5:=nn (fun hu=>k42 p4 hu a4)
   let p6:=fun hu=>k275 p5 hu
   let p7:=fun hu=>k309 hu p3
   let p8:=fun hu=>k278 p5 hu
   let p9:=fun hu=>k203 hu p5
   let p10:=nn (fun hu=>k26 hu p9 a1)
   let p11:=fun hu=>k200 p10 hu
   let p12:=nn (fun hu=>k32 p11 a2 hu)
   let p13:=fun hu=>k234 p12 hu
   let p14:=nn (fun hu=>k45 hu p8 p13)
   let p15:=fun hu=>k135 hu p14
   let p16:=fun hu=>k71 hu p5
   let p17:=fun hu=>k344 hu p15 p16 p0
   let p18:=nn (fun hu=>k49 p7 p17 hu)
   let p19:=fun hu=>k291 hu p18
   let p20:=nn (fun hu=>k44 hu p6 p19)
   let p21:=fun hu=>k156 hu p20
   let p22:=fun hu=>k140 hu p18
   let p23:=nn (fun hu=>k11 p15 hu p22)
   let p24:=fun hu=>k133 p23 hu
   let p25:=fun hu=>k155 hu p12
   k13 p21 p24 p25
  have k346:c 40 = 2 → c 20 ≠ 2 → c 25 ≠ 1 → c 17 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k264 hu a0
   let p1:=fun hu=>k343 hu p0 a2 a3 a4
   let p2:=fun hu=>k311 a0 hu
   let p3:=nn (fun hu=>k51 hu p1 p2)
   let p4:=fun hu=>k280 hu p3
   let p5:=nn (fun hu=>k42 p4 hu a4)
   let p6:=fun hu=>k278 p5 hu
   let p7:=fun hu=>k203 hu p5
   let p8:=nn (fun hu=>k26 hu p7 a1)
   let p9:=fun hu=>k200 p8 hu
   let p10:=nn (fun hu=>k32 p9 a2 hu)
   let p11:=fun hu=>k234 p10 hu
   let p12:=nn (fun hu=>k45 hu p6 p11)
   let p13:=fun hu=>k135 hu p12
   let p14:=fun hu=>k275 p5 hu
   let p15:=fun hu=>k291 hu a0
   let p16:=nn (fun hu=>k44 hu p14 p15)
   let p17:=fun hu=>k156 hu p16
   let p18:=fun hu=>k155 hu p10
   let p19:=nn (fun hu=>k13 p17 hu p18)
   let p20:=fun hu=>k133 hu p19
   let p21:=fun hu=>k140 hu a0
   k11 p13 p20 p21
  have k347:c 2 = 1 → c 3 ≠ 0 → c 23 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k85 a0 hu
   let p1:=nn (fun hu=>k28 hu p0 a3)
   let p2:=fun hu=>k215 p1 hu
   let p3:=fun hu=>k76 a0 hu
   let p4:=nn (fun hu=>k5 a1 p3 hu)
   let p5:=fun hu=>k89 p4 hu
   k29 p2 a2 p5
  have k348:c 41 = 0 → c 44 = 2 → c 32 = 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k126 hu a0
   let p1:=fun hu=>k131 hu a1
   let p2:=nn (fun hu=>k10 p0 hu p1)
   let p3:=fun hu=>k121 p2 hu
   let p4:=fun hu=>k124 p2 hu
   let p5:=nn (fun hu=>k20 hu p4 a3)
   let p6:=fun hu=>k81 hu p5
   let p7:=fun hu=>k294 hu a0
   let p8:=fun hu=>k299 hu a1
   let p9:=nn (fun hu=>k47 p7 hu p8)
   let p10:=fun hu=>k272 hu p9
   let p11:=fun hu=>k261 a2 hu
   let p12:=nn (fun hu=>k41 hu p10 p11)
   let p13:=fun hu=>k93 hu p12
   let p14:=fun hu=>k222 hu p9
   let p15:=fun hu=>k220 hu a2
   let p16:=fun hu=>k347 hu p13 p14 p15
   let p17:=nn (fun hu=>k3 p6 p16 hu)
   let p18:=fun hu=>k80 p17 hu
   let p19:=nn (fun hu=>k16 hu p3 p18)
   let p20:=fun hu=>k159 p19 hu
   let p21:=fun hu=>k77 p17 hu
   let p22:=nn (fun hu=>k5 p13 hu p21)
   let p23:=fun hu=>k91 p22 hu
   let p24:=fun hu=>k239 hu a2
   k34 p20 p23 p24
  have k349:c 3 = 0 → c 2 ≠ 1 → c 11 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k90 a0 hu
   let p1:=nn (fun hu=>k34 p0 hu a3)
   let p2:=fun hu=>k160 hu p1
   let p3:=fun hu=>k75 hu a0
   let p4:=nn (fun hu=>k3 p3 a1 hu)
   let p5:=fun hu=>k80 p4 hu
   k16 a2 p2 p5
  have k350:c 44 = 2 → c 32 = 2 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k348 hu a0 a1 a2
   let p1:=fun hu=>k267 a1 hu
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k127 hu p2
   let p4:=fun hu=>k131 hu a0
   let p5:=nn (fun hu=>k10 hu p3 p4)
   let p6:=fun hu=>k123 p5 hu
   let p7:=nn (fun hu=>k20 p6 hu a2)
   let p8:=fun hu=>k82 hu p7
   let p9:=fun hu=>k120 p5 hu
   let p10:=fun hu=>k239 hu a1
   let p11:=fun hu=>k349 hu p8 p9 p10
   let p12:=fun hu=>k295 hu p2
   let p13:=fun hu=>k299 hu a0
   let p14:=nn (fun hu=>k47 hu p12 p13)
   let p15:=fun hu=>k271 hu p14
   let p16:=fun hu=>k261 a1 hu
   let p17:=nn (fun hu=>k41 p15 hu p16)
   let p18:=fun hu=>k94 hu p17
   let p19:=nn (fun hu=>k5 p11 p18 hu)
   let p20:=fun hu=>k77 hu p19
   let p21:=nn (fun hu=>k3 hu p8 p20)
   let p22:=fun hu=>k84 p21 hu
   let p23:=fun hu=>k221 hu p14
   let p24:=fun hu=>k89 p19 hu
   let p25:=nn (fun hu=>k29 p23 hu p24)
   let p26:=fun hu=>k216 hu p25
   let p27:=fun hu=>k220 hu a1
   k28 p22 p26 p27
  have k351:c 2 = 0 → c 23 ≠ 2 → c 32 = 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k78 a0 hu
   let p1:=fun hu=>k84 a0 hu
   let p2:=fun hu=>k220 hu a2
   let p3:=nn (fun hu=>k28 p1 hu p2)
   let p4:=fun hu=>k216 p3 hu
   let p5:=nn (fun hu=>k29 hu p4 a1)
   let p6:=fun hu=>k101 hu p5
   let p7:=fun hu=>k106 hu a2
   let p8:=nn (fun hu=>k8 p6 hu p7)
   let p9:=fun hu=>k108 p8 hu
   let p10:=fun hu=>k350 hu a2 a3
   let p11:=nn (fun hu=>k53 hu p9 p10)
   let p12:=fun hu=>k147 hu p11
   let p13:=fun hu=>k146 hu a2
   let p14:=nn (fun hu=>k12 p12 hu p13)
   let p15:=fun hu=>k142 p14 hu
   let p16:=fun hu=>k129 hu p11
   let p17:=fun hu=>k81 a0 hu
   let p18:=nn (fun hu=>k20 p17 hu a3)
   let p19:=fun hu=>k124 hu p18
   let p20:=nn (fun hu=>k10 p16 p19 hu)
   let p21:=fun hu=>k122 p20 hu
   k16 p0 p15 p21
  have k352:c 3 = 2 → c 32 = 2 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k89 a0 hu
   let p1:=fun hu=>k351 hu p0 a1 a2
   let p2:=fun hu=>k77 hu a0
   let p3:=nn (fun hu=>k3 p1 hu p2)
   let p4:=fun hu=>k6 hu a0
   let p5:=fun hu=>k220 hu a1
   let p6:=nn (fun hu=>k347 p3 p4 hu p5)
   let p7:=fun hu=>k102 hu p6
   let p8:=fun hu=>k106 hu a1
   let p9:=nn (fun hu=>k8 hu p7 p8)
   let p10:=fun hu=>k107 p9 hu
   let p11:=fun hu=>k350 hu a1 a2
   let p12:=nn (fun hu=>k53 p10 hu p11)
   let p13:=fun hu=>k148 hu p12
   let p14:=fun hu=>k146 hu a1
   let p15:=nn (fun hu=>k12 hu p13 p14)
   let p16:=fun hu=>k141 p15 hu
   let p17:=fun hu=>k79 p3 hu
   let p18:=fun hu=>k82 p3 hu
   let p19:=nn (fun hu=>k20 hu p18 a2)
   let p20:=fun hu=>k123 hu p19
   let p21:=fun hu=>k130 hu p12
   let p22:=nn (fun hu=>k10 p20 p21 hu)
   let p23:=fun hu=>k122 p22 hu
   k16 p16 p17 p23
  have k353:c 7 = 1 → c 38 ≠ 1 → c 23 ≠ 0 → c 44 ≠ 2 → c 41 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k53 hu p0 a3)
   let p2:=fun hu=>k107 hu p1
   let p3:=nn (fun hu=>k8 p2 hu a5)
   let p4:=fun hu=>k102 p3 hu
   let p5:=fun hu=>k127 a0 hu
   let p6:=nn (fun hu=>k50 hu p5 a4)
   let p7:=fun hu=>k294 hu p6
   let p8:=nn (fun hu=>k47 p7 a1 hu)
   let p9:=fun hu=>k223 hu p8
   k29 a2 p4 p9
  have k354:c 2 = 1 → c 32 = 2 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k76 a0 hu
   let p1:=fun hu=>k352 hu a1 a2
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k87 p2 hu
   let p4:=fun hu=>k79 a0 hu
   let p5:=fun hu=>k82 a0 hu
   let p6:=nn (fun hu=>k20 hu p5 a2)
   let p7:=fun hu=>k123 hu p6
   let p8:=fun hu=>k93 p2 hu
   let p9:=fun hu=>k261 a1 hu
   let p10:=nn (fun hu=>k41 p8 hu p9)
   let p11:=fun hu=>k272 p10 hu
   let p12:=fun hu=>k350 hu a1 a2
   let p13:=fun hu=>k267 a1 hu
   let p14:=fun hu=>k106 hu a1
   let p15:=fun hu=>k353 hu p11 p3 p12 p13 p14
   let p16:=nn (fun hu=>k10 p7 p15 hu)
   let p17:=fun hu=>k122 p16 hu
   let p18:=nn (fun hu=>k16 hu p4 p17)
   let p19:=fun hu=>k141 hu p18
   let p20:=fun hu=>k146 hu a1
   let p21:=nn (fun hu=>k12 p19 hu p20)
   let p22:=fun hu=>k148 p21 hu
   let p23:=nn (fun hu=>k53 hu p22 p12)
   let p24:=fun hu=>k107 hu p23
   let p25:=nn (fun hu=>k8 p24 hu p14)
   let p26:=fun hu=>k102 p25 hu
   let p27:=fun hu=>k297 hu p23
   let p28:=nn (fun hu=>k47 p27 p11 hu)
   let p29:=fun hu=>k223 hu p28
   k29 p3 p26 p29
  have k355:c 2 = 0 → c 32 = 2 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k78 a0 hu
   let p1:=fun hu=>k75 a0 hu
   let p2:=fun hu=>k352 hu a1 a2
   let p3:=nn (fun hu=>k5 p1 hu p2)
   let p4:=fun hu=>k94 p3 hu
   let p5:=fun hu=>k261 a1 hu
   let p6:=nn (fun hu=>k41 hu p4 p5)
   let p7:=fun hu=>k271 p6 hu
   let p8:=nn (fun hu=>k351 a0 hu a1 a2)
   let p9:=fun hu=>k223 p8 hu
   let p10:=nn (fun hu=>k47 p7 hu p9)
   let p11:=fun hu=>k298 p10 hu
   let p12:=fun hu=>k350 hu a1 a2
   let p13:=nn (fun hu=>k53 hu p11 p12)
   let p14:=fun hu=>k147 hu p13
   let p15:=fun hu=>k146 hu a1
   let p16:=nn (fun hu=>k12 p14 hu p15)
   let p17:=fun hu=>k142 p16 hu
   let p18:=fun hu=>k295 p10 hu
   let p19:=fun hu=>k267 a1 hu
   let p20:=nn (fun hu=>k50 hu p18 p19)
   let p21:=fun hu=>k126 hu p20
   let p22:=fun hu=>k81 a0 hu
   let p23:=nn (fun hu=>k20 p22 hu a2)
   let p24:=fun hu=>k124 hu p23
   let p25:=nn (fun hu=>k10 p21 p24 hu)
   let p26:=fun hu=>k122 p25 hu
   k16 p0 p17 p26
  have k356:c 44 = 0 → c 38 ≠ 2 → c 11 ≠ 2 → c 3 ≠ 2 → c 33 ≠ 2 → c 26 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k297 hu a0
   let p1:=nn (fun hu=>k47 p0 hu a1)
   let p2:=fun hu=>k272 hu p1
   let p3:=nn (fun hu=>k41 hu p2 a4)
   let p4:=fun hu=>k93 hu p3
   let p5:=nn (fun hu=>k5 p4 hu a3)
   let p6:=fun hu=>k147 hu a0
   let p7:=nn (fun hu=>k12 p6 hu a6)
   let p8:=fun hu=>k142 p7 hu
   let p9:=nn (fun hu=>k16 hu p8 a2)
   let p10:=fun hu=>k159 p9 hu
   let p11:=nn (fun hu=>k34 p10 hu a5)
   k91 p5 p11
  have k357:c 38 ≠ 2 → c 11 ≠ 2 → c 2 ≠ 1 → c 3 ≠ 2 → c 44 ≠ 2 → c 33 ≠ 2 → c 26 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k356 hu a0 a1 a3 a5 a6 a7
   let p1:=nn (fun hu=>k53 p0 hu a4)
   let p2:=fun hu=>k148 hu p1
   let p3:=nn (fun hu=>k12 hu p2 a7)
   let p4:=fun hu=>k141 p3 hu
   let p5:=fun hu=>k349 hu a2 p4 a6
   let p6:=nn (fun hu=>k5 p5 hu a3)
   let p7:=fun hu=>k298 hu p1
   let p8:=nn (fun hu=>k47 hu p7 a0)
   let p9:=fun hu=>k271 hu p8
   let p10:=nn (fun hu=>k41 p9 hu a5)
   k94 p6 p10
  have k358:c 44 = 1 → c 23 ≠ 2 → c 2 ≠ 1 → c 3 ≠ 2 → c 26 ≠ 2 → c 9 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k148 hu a0
   let p1:=nn (fun hu=>k12 hu p0 a5)
   let p2:=fun hu=>k141 p1 hu
   let p3:=fun hu=>k349 hu a2 p2 a4
   let p4:=nn (fun hu=>k5 p3 hu a3)
   let p5:=fun hu=>k108 hu a0
   let p6:=nn (fun hu=>k8 hu p5 a6)
   let p7:=fun hu=>k101 p6 hu
   let p8:=nn (fun hu=>k29 p7 hu a1)
   k88 p4 p8
  have k359:c 32 = 2 → c 14 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k355 hu a0 a1
   let p1:=fun hu=>k354 hu a0 a1
   let p2:=nn (fun hu=>k3 p0 p1 hu)
   let p3:=fun hu=>k80 p2 hu
   let p4:=fun hu=>k352 hu a0 a1
   let p5:=fun hu=>k350 hu a0 a1
   let p6:=fun hu=>k261 a0 hu
   let p7:=fun hu=>k239 hu a0
   let p8:=fun hu=>k146 hu a0
   let p9:=nn (fun hu=>k357 hu p3 p1 p4 p5 p6 p7 p8)
   let p10:=fun hu=>k223 hu p9
   let p11:=fun hu=>k106 hu a0
   let p12:=fun hu=>k358 hu p10 p1 p4 p7 p8 p11
   let p13:=nn (fun hu=>k53 hu p12 p5)
   let p14:=fun hu=>k107 hu p13
   let p15:=nn (fun hu=>k8 p14 hu p11)
   let p16:=fun hu=>k102 p15 hu
   let p17:=nn (fun hu=>k29 hu p16 p10)
   let p18:=fun hu=>k87 hu p17
   let p19:=nn (fun hu=>k5 p18 hu p4)
   let p20:=fun hu=>k147 hu p13
   let p21:=nn (fun hu=>k12 p20 hu p8)
   let p22:=fun hu=>k142 p21 hu
   let p23:=nn (fun hu=>k16 hu p22 p3)
   let p24:=fun hu=>k159 p23 hu
   let p25:=nn (fun hu=>k34 p24 hu p7)
   k91 p19 p25
  have k360:c 36 = 0 → c 32 ≠ 2 → c 40 ≠ 2 → c 45 ≠ 2 → c 31 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k135 hu a0
   let p1:=fun hu=>k277 hu a0
   let p2:=nn (fun hu=>k42 p1 hu a5)
   let p3:=fun hu=>k71 hu p2
   let p4:=fun hu=>k344 hu p0 p3 a1
   let p5:=nn (fun hu=>k49 hu p4 a2)
   let p6:=fun hu=>k262 hu p5
   let p7:=nn (fun hu=>k39 p6 hu a1)
   let p8:=fun hu=>k251 hu p2
   let p9:=nn (fun hu=>k38 hu p8 a4)
   let p10:=fun hu=>k253 p9 hu
   let p11:=nn (fun hu=>k54 p10 hu a3)
   k269 p7 p11
  have k361:c 34 = 1 → c 36 ≠ 0 → c 20 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 hu a0
   let p1:=nn (fun hu=>k26 hu p0 a2)
   let p2:=fun hu=>k200 p1 hu
   let p3:=fun hu=>k278 a0 hu
   let p4:=nn (fun hu=>k45 a1 p3 hu)
   let p5:=fun hu=>k234 hu p4
   k32 p2 a3 p5
  have k362:c 32 ≠ 2 → c 50 = 2 → c 25 ≠ 1 → c 17 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k207 hu a1
   let p1:=fun hu=>k346 hu p0 a2 a3 a4
   let p2:=fun hu=>k345 hu p0 a2 a3 a4
   let p3:=fun hu=>k258 hu a1
   let p4:=fun hu=>k360 hu a0 p1 p2 p3 a4
   let p5:=fun hu=>k361 hu p4 p0 a2
   let p6:=nn (fun hu=>k42 hu p5 a4)
   let p7:=fun hu=>k250 hu p6
   let p8:=nn (fun hu=>k38 p7 hu p3)
   let p9:=fun hu=>k254 p8 hu
   let p10:=nn (fun hu=>k54 hu p9 p2)
   let p11:=fun hu=>k268 hu p10
   let p12:=nn (fun hu=>k39 p11 hu a0)
   let p13:=fun hu=>k263 p12 hu
   let p14:=nn (fun hu=>k49 hu p13 p1)
   let p15:=fun hu=>k138 hu p14
   let p16:=fun hu=>k70 hu p6
   let p17:=fun hu=>k68 hu p12
   let p18:=nn (fun hu=>k2 p16 p17 hu)
   let p19:=fun hu=>k66 p18 hu
   let p20:=nn (fun hu=>k11 p15 hu p19)
   let p21:=fun hu=>k133 p20 hu
   let p22:=fun hu=>k183 hu p6
   let p23:=nn (fun hu=>k23 p22 a3 hu)
   let p24:=fun hu=>k152 hu p23
   let p25:=nn (fun hu=>k13 hu p21 p24)
   let p26:=fun hu=>k153 p25 hu
   let p27:=fun hu=>k136 p20 hu
   let p28:=nn (fun hu=>k45 p4 p27 hu)
   let p29:=fun hu=>k234 hu p28
   k32 p26 a2 p29
  have k363:c 34 = 0 → c 48 ≠ 2 → c 45 ≠ 2 → c 31 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k283 a0 hu
   let p1:=nn (fun hu=>k57 p0 hu a1)
   let p2:=fun hu=>k192 hu p1
   let p3:=nn (fun hu=>k25 hu p2 a4)
   let p4:=fun hu=>k250 hu a0
   let p5:=nn (fun hu=>k38 p4 hu a3)
   let p6:=fun hu=>k254 p5 hu
   let p7:=nn (fun hu=>k54 hu p6 a2)
   k188 p3 p7
  have k364:c 50 = 2 → c 52 = 2 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k321 hu a1
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k300 hu p2
   let p4:=fun hu=>k303 hu a0
   let p5:=nn (fun hu=>k48 p3 hu p4)
   let p6:=fun hu=>k235 hu p5
   let p7:=fun hu=>k322 hu
   let p8:=fun hu=>k187 hu a1
   let p9:=nn (fun hu=>k24 p7 hu p8)
   let p10:=fun hu=>k181 hu p9
   let p11:=fun hu=>k288 hu a2
   let p12:=nn (fun hu=>k362 hu a0 p6 p10 p11)
   let p13:=nn (fun hu=>k359 p12 hu)
   let p14:=fun hu=>k172 p13 hu
   let p15:=fun hu=>k207 hu a0
   let p16:=fun hu=>k345 hu p15 p6 p10 p11
   let p17:=fun hu=>k258 hu a0
   let p18:=fun hu=>k196 hu a0
   let p19:=fun hu=>k363 hu p14 p16 p17 p18
   let p20:=nn (fun hu=>k42 p19 hu p11)
   let p21:=fun hu=>k284 p20 hu
   let p22:=nn (fun hu=>k57 hu p21 p14)
   let p23:=fun hu=>k191 hu p22
   let p24:=nn (fun hu=>k25 p23 hu p18)
   let p25:=fun hu=>k251 hu p20
   let p26:=nn (fun hu=>k38 hu p25 p17)
   let p27:=fun hu=>k253 p26 hu
   let p28:=nn (fun hu=>k54 p27 hu p16)
   k189 p24 p28
  have k365:c 8 = 1 → c 40 ≠ 2 → c 10 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=nn (fun hu=>k49 hu p0 a1)
   let p2:=fun hu=>k289 hu p1
   let p3:=fun hu=>k133 a0 hu
   let p4:=nn (fun hu=>k13 a2 p3 hu)
   let p5:=fun hu=>k158 p4 hu
   k44 p2 a3 p5
  have k366:c 34 = 1 → c 45 ≠ 1 → c 31 ≠ 0 → c 20 ≠ 0 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k251 hu a0
   let p1:=nn (fun hu=>k38 a2 p0 hu)
   let p2:=fun hu=>k255 p1 hu
   let p3:=nn (fun hu=>k54 hu a1 p2)
   let p4:=fun hu=>k268 hu p3
   let p5:=fun hu=>k312 hu p3
   let p6:=fun hu=>k281 a0 hu
   let p7:=nn (fun hu=>k51 p5 p6 hu)
   let p8:=fun hu=>k311 hu p7
   let p9:=fun hu=>k203 hu a0
   let p10:=nn (fun hu=>k26 a3 p9 hu)
   let p11:=fun hu=>k202 p10 hu
   let p12:=nn (fun hu=>k32 hu a4 p11)
   let p13:=fun hu=>k153 hu p12
   let p14:=fun hu=>k275 a0 hu
   let p15:=fun hu=>k365 hu p8 p13 p14
   let p16:=fun hu=>k232 p12 hu
   let p17:=fun hu=>k278 a0 hu
   let p18:=nn (fun hu=>k45 p16 p17 hu)
   let p19:=fun hu=>k137 hu p18
   let p20:=nn (fun hu=>k11 hu p15 p19)
   let p21:=fun hu=>k138 p20 hu
   let p22:=nn (fun hu=>k49 p21 hu p8)
   let p23:=fun hu=>k263 hu p22
   let p24:=fun hu=>k64 hu p20
   let p25:=fun hu=>k71 hu a0
   let p26:=nn (fun hu=>k2 p24 p25 hu)
   let p27:=fun hu=>k69 p26 hu
   k39 p4 p23 p27
  have k367:c 52 = 2 → c 54 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k321 hu a0
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k300 hu p2
   let p4:=fun hu=>k308 hu a1
   let p5:=nn (fun hu=>k48 p3 hu p4)
   let p6:=fun hu=>k302 p5 hu
   let p7:=fun hu=>k364 hu a0 a1
   let p8:=nn (fun hu=>k59 hu p6 p7)
   let p9:=fun hu=>k194 hu p8
   let p10:=fun hu=>k199 hu a1
   let p11:=nn (fun hu=>k25 p9 hu p10)
   let p12:=fun hu=>k189 p11 hu
   let p13:=fun hu=>k256 hu p8
   let p14:=fun hu=>k205 hu p8
   let p15:=fun hu=>k235 hu p5
   let p16:=fun hu=>k366 hu p12 p13 p14 p15
   let p17:=fun hu=>k288 hu a1
   let p18:=nn (fun hu=>k42 hu p16 p17)
   let p19:=fun hu=>k280 p18 hu
   let p20:=fun hu=>k283 p18 hu
   let p21:=fun hu=>k192 p11 hu
   let p22:=nn (fun hu=>k57 p20 p21 hu)
   let p23:=fun hu=>k172 hu p22
   let p24:=fun hu=>k359 hu p23
   let p25:=fun hu=>k322 hu
   let p26:=fun hu=>k187 hu a0
   let p27:=nn (fun hu=>k24 p25 hu p26)
   let p28:=fun hu=>k181 hu p27
   let p29:=fun hu=>k343 hu p24 p15 p28 p17
   let p30:=nn (fun hu=>k51 p19 p29 hu)
   let p31:=fun hu=>k314 p30 hu
   let p32:=nn (fun hu=>k54 hu p12 p31)
   let p33:=fun hu=>k268 hu p32
   let p34:=nn (fun hu=>k39 p33 hu p24)
   let p35:=fun hu=>k263 p34 hu
   let p36:=fun hu=>k183 hu p18
   let p37:=nn (fun hu=>k23 p36 p28 hu)
   let p38:=fun hu=>k152 hu p37
   let p39:=fun hu=>k277 p18 hu
   let p40:=fun hu=>k274 p18 hu
   let p41:=fun hu=>k342 hu p38 p39 p40 p15
   let p42:=nn (fun hu=>k49 hu p35 p41)
   let p43:=fun hu=>k138 hu p42
   let p44:=fun hu=>k70 hu p18
   let p45:=fun hu=>k68 hu p34
   let p46:=nn (fun hu=>k2 p44 p45 hu)
   let p47:=fun hu=>k66 p46 hu
   let p48:=nn (fun hu=>k11 p43 hu p47)
   let p49:=fun hu=>k133 p48 hu
   let p50:=nn (fun hu=>k13 hu p49 p38)
   let p51:=fun hu=>k153 p50 hu
   let p52:=fun hu=>k136 p48 hu
   let p53:=nn (fun hu=>k45 p39 p52 hu)
   let p54:=fun hu=>k234 hu p53
   k32 p51 p15 p54
  have k368:c 54 = 2 → False :=fun a0=>
   let p0:=fun hu=>k332 hu
   let p1:=fun hu=>k325 hu
   let p2:=fun hu=>k331 hu
   let p3:=fun hu=>k308 hu a0
   let p4:=fun hu=>k337 hu p3
   let p5:=fun hu=>k338 hu p3
   let p6:=fun hu=>k367 hu a0
   let p7:=fun hu=>k341 p6 hu
   let p8:=fun hu=>k335 hu p5 p7
   let p9:=nn (fun hu=>k31 p4 p8 hu)
   let p10:=fun hu=>k231 p9 hu
   let p11:=nn (fun hu=>k52 hu p2 p10)
   let p12:=fun hu=>k115 hu p11
   let p13:=fun hu=>k226 p9 hu
   let p14:=nn (fun hu=>k36 p7 hu p13)
   let p15:=fun hu=>k113 hu p14
   let p16:=nn (fun hu=>k9 p12 p15 hu)
   let p17:=fun hu=>k111 p16 hu
   let p18:=nn (fun hu=>k18 hu p1 p17)
   let p19:=fun hu=>k162 p18 hu
   let p20:=fun hu=>k340 hu p6
   let p21:=fun hu=>k336 p9 hu
   let p22:=nn (fun hu=>k62 p20 hu p21)
   let p23:=fun hu=>k213 hu p22
   let p24:=nn (fun hu=>k27 p19 p23 hu)
   let p25:=fun hu=>k211 p24 hu
   let p26:=nn (fun hu=>k56 hu p0 p25)
   let p27:=fun hu=>k209 p24 hu
   let p28:=fun hu=>k339 hu p27
   let p29:=nn (fun hu=>k61 hu p28 p6)
   k318 p26 p29
  have k369:c 3 = 1 → c 23 ≠ 2 → c 2 ≠ 0 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k88 a0 hu
   let p1:=nn (fun hu=>k29 hu p0 a1)
   let p2:=fun hu=>k215 hu p1
   let p3:=fun hu=>k76 hu a0
   let p4:=nn (fun hu=>k3 a2 p3 hu)
   let p5:=fun hu=>k86 p4 hu
   k28 p2 a3 p5
  have k370:c 3 = 2 → c 44 ≠ 1 → c 23 ≠ 2 → c 2 ≠ 0 → c 32 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k105 hu a4
   let p1:=fun hu=>k145 hu a4
   let p2:=fun hu=>k238 hu a4
   let p3:=fun hu=>k92 a0 hu
   let p4:=nn (fun hu=>k34 hu p2 p3)
   let p5:=fun hu=>k159 hu p4
   let p6:=fun hu=>k77 hu a0
   let p7:=nn (fun hu=>k3 a3 hu p6)
   let p8:=fun hu=>k79 p7 hu
   let p9:=nn (fun hu=>k16 p5 p8 hu)
   let p10:=fun hu=>k143 hu p9
   let p11:=nn (fun hu=>k12 hu p1 p10)
   let p12:=fun hu=>k147 p11 hu
   let p13:=nn (fun hu=>k53 p12 a1 hu)
   let p14:=fun hu=>k109 hu p13
   let p15:=nn (fun hu=>k8 hu p0 p14)
   let p16:=fun hu=>k101 p15 hu
   let p17:=fun hu=>k260 a4 hu
   let p18:=fun hu=>k95 a0 hu
   let p19:=nn (fun hu=>k41 hu p17 p18)
   let p20:=fun hu=>k271 p19 hu
   let p21:=fun hu=>k299 hu p13
   let p22:=nn (fun hu=>k47 p20 hu p21)
   let p23:=fun hu=>k222 hu p22
   k29 p16 p23 a2
  have k371:c 44 ≠ 1 → c 23 ≠ 2 → c 14 = 0 → c 32 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k145 hu a3
   let p1:=fun hu=>k81 hu a2
   let p2:=fun hu=>k219 hu a3
   let p3:=fun hu=>k369 hu a1 p1 p2
   let p4:=fun hu=>k370 hu a0 a1 p1 a3
   let p5:=nn (fun hu=>k5 hu p3 p4)
   let p6:=fun hu=>k87 p5 hu
   let p7:=nn (fun hu=>k29 p6 hu a1)
   let p8:=fun hu=>k222 p7 hu
   let p9:=fun hu=>k93 p5 hu
   let p10:=fun hu=>k260 a3 hu
   let p11:=nn (fun hu=>k41 p9 p10 hu)
   let p12:=fun hu=>k273 p11 hu
   let p13:=nn (fun hu=>k47 hu p8 p12)
   let p14:=fun hu=>k297 p13 hu
   let p15:=nn (fun hu=>k53 p14 a0 hu)
   let p16:=fun hu=>k149 hu p15
   let p17:=nn (fun hu=>k12 hu p0 p16)
   let p18:=fun hu=>k141 p17 hu
   let p19:=fun hu=>k123 hu a2
   let p20:=fun hu=>k294 p13 hu
   let p21:=fun hu=>k266 a3 hu
   let p22:=nn (fun hu=>k50 p20 p21 hu)
   let p23:=fun hu=>k128 hu p22
   let p24:=nn (fun hu=>k10 p19 hu p23)
   let p25:=fun hu=>k121 p24 hu
   let p26:=fun hu=>k90 p5 hu
   let p27:=fun hu=>k238 hu a3
   let p28:=nn (fun hu=>k34 p26 p27 hu)
   let p29:=fun hu=>k161 hu p28
   k16 p18 p25 p29
  have k372:c 23 ≠ 2 → c 14 = 0 → c 32 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k238 hu a2
   let p1:=fun hu=>k260 a2 hu
   let p2:=fun hu=>k266 a2 hu
   let p3:=fun hu=>k123 hu a1
   let p4:=nn (fun hu=>k371 hu a0 a1 a2)
   let p5:=fun hu=>k130 hu p4
   let p6:=nn (fun hu=>k10 p3 p5 hu)
   let p7:=fun hu=>k128 p6 hu
   let p8:=nn (fun hu=>k50 hu p2 p7)
   let p9:=fun hu=>k294 hu p8
   let p10:=fun hu=>k298 hu p4
   let p11:=nn (fun hu=>k47 p9 p10 hu)
   let p12:=fun hu=>k273 hu p11
   let p13:=nn (fun hu=>k41 hu p1 p12)
   let p14:=fun hu=>k93 hu p13
   let p15:=fun hu=>k81 hu a1
   let p16:=fun hu=>k219 hu a2
   let p17:=fun hu=>k369 hu a0 p15 p16
   let p18:=nn (fun hu=>k5 p14 p17 hu)
   let p19:=fun hu=>k92 p18 hu
   let p20:=nn (fun hu=>k34 hu p0 p19)
   let p21:=fun hu=>k159 hu p20
   let p22:=fun hu=>k77 hu p18
   let p23:=nn (fun hu=>k3 p15 hu p22)
   let p24:=fun hu=>k79 p23 hu
   let p25:=fun hu=>k122 p6 hu
   k16 p21 p24 p25
  have k373:c 44 = 1 → c 38 ≠ 2 → c 7 ≠ 0 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k298 hu a0
   let p1:=nn (fun hu=>k47 hu p0 a1)
   let p2:=fun hu=>k294 p1 hu
   let p3:=fun hu=>k130 hu a0
   let p4:=nn (fun hu=>k10 a2 p3 hu)
   let p5:=fun hu=>k128 p4 hu
   k50 p2 a3 p5
  have k374:c 14 = 0 → c 32 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k81 hu a0
   let p1:=fun hu=>k145 hu a1
   let p2:=fun hu=>k105 hu a1
   let p3:=nn (fun hu=>k372 hu a0 a1)
   let p4:=fun hu=>k103 hu p3
   let p5:=nn (fun hu=>k8 hu p2 p4)
   let p6:=fun hu=>k107 p5 hu
   let p7:=fun hu=>k223 p3 hu
   let p8:=fun hu=>k123 hu a0
   let p9:=fun hu=>k266 a1 hu
   let p10:=fun hu=>k373 hu p7 p8 p9
   let p11:=nn (fun hu=>k53 p6 p10 hu)
   let p12:=fun hu=>k149 hu p11
   let p13:=nn (fun hu=>k12 hu p1 p12)
   let p14:=fun hu=>k141 p13 hu
   let p15:=fun hu=>k131 hu p11
   let p16:=nn (fun hu=>k10 p8 hu p15)
   let p17:=fun hu=>k121 p16 hu
   let p18:=nn (fun hu=>k16 p14 p17 hu)
   let p19:=fun hu=>k80 hu p18
   let p20:=nn (fun hu=>k3 p0 hu p19)
   let p21:=fun hu=>k238 hu a1
   let p22:=fun hu=>k161 p18 hu
   let p23:=nn (fun hu=>k34 hu p21 p22)
   let p24:=fun hu=>k90 hu p23
   let p25:=fun hu=>k30 hu p3
   let p26:=fun hu=>k217 hu p3
   k347 p20 p24 p25 p26
  have k375:c 23 = 2 → c 2 ≠ 2 → c 41 ≠ 1 → c 26 ≠ 1 → c 22 ≠ 1 → c 9 ≠ 1 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k28 hu a4 p0)
   let p2:=fun hu=>k84 hu p1
   let p3:=nn (fun hu=>k3 p2 hu a1)
   let p4:=fun hu=>k79 p3 hu
   let p5:=fun hu=>k30 hu a0
   let p6:=nn (fun hu=>k347 p3 hu p5 p0)
   let p7:=fun hu=>k90 p6 hu
   let p8:=nn (fun hu=>k34 p7 a3 hu)
   let p9:=fun hu=>k161 hu p8
   let p10:=nn (fun hu=>k16 hu p4 p9)
   let p11:=fun hu=>k141 hu p10
   let p12:=nn (fun hu=>k12 p11 a5 hu)
   let p13:=fun hu=>k103 hu a0
   let p14:=nn (fun hu=>k8 hu a6 p13)
   let p15:=fun hu=>k107 p14 hu
   let p16:=fun hu=>k223 a0 hu
   let p17:=fun hu=>k120 hu p10
   let p18:=fun hu=>k373 hu p16 p17 a2
   let p19:=nn (fun hu=>k53 p15 p18 hu)
   k149 p12 p19
  have k376:c 3 = 0 → c 11 ≠ 1 → c 38 ≠ 2 → c 44 ≠ 1 → c 23 ≠ 2 → c 26 ≠ 1 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k90 a0 hu
   let p1:=nn (fun hu=>k34 p0 a5 hu)
   let p2:=fun hu=>k161 hu p1
   let p3:=nn (fun hu=>k16 hu a1 p2)
   let p4:=fun hu=>k141 hu p3
   let p5:=nn (fun hu=>k12 p4 a6 hu)
   let p6:=fun hu=>k87 a0 hu
   let p7:=nn (fun hu=>k29 p6 hu a4)
   let p8:=fun hu=>k222 p7 hu
   let p9:=nn (fun hu=>k47 hu p8 a2)
   let p10:=fun hu=>k297 p9 hu
   let p11:=nn (fun hu=>k53 p10 a3 hu)
   k149 p5 p11
  have k377:c 2 ≠ 0 → c 3 ≠ 0 → c 44 ≠ 1 → c 23 ≠ 2 → c 32 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k219 hu a4
   let p1:=fun hu=>k369 hu a3 a0 p0
   let p2:=fun hu=>k370 hu a2 a3 a0 a4
   k5 a1 p1 p2
  have k378:c 11 ≠ 1 → c 38 ≠ 2 → c 44 ≠ 1 → c 23 ≠ 2 → c 32 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k105 hu a4
   let p1:=fun hu=>k145 hu a4
   let p2:=fun hu=>k238 hu a4
   let p3:=fun hu=>k376 hu a0 a1 a2 a3 p2 p1
   let p4:=nn (fun hu=>k377 hu p3 a2 a3 a4)
   let p5:=fun hu=>k78 p4 hu
   let p6:=nn (fun hu=>k16 p5 a0 hu)
   let p7:=fun hu=>k143 hu p6
   let p8:=nn (fun hu=>k12 hu p1 p7)
   let p9:=fun hu=>k147 p8 hu
   let p10:=nn (fun hu=>k53 p9 a2 hu)
   let p11:=fun hu=>k109 hu p10
   let p12:=nn (fun hu=>k8 hu p0 p11)
   let p13:=fun hu=>k101 p12 hu
   let p14:=nn (fun hu=>k29 p13 hu a3)
   let p15:=fun hu=>k222 p14 hu
   let p16:=nn (fun hu=>k47 hu p15 a1)
   let p17:=fun hu=>k271 hu p16
   let p18:=fun hu=>k260 a4 hu
   let p19:=fun hu=>k88 hu p14
   let p20:=nn (fun hu=>k5 p3 p19 hu)
   let p21:=fun hu=>k95 p20 hu
   k41 p17 p18 p21
  have k379:c 38 ≠ 2 → c 44 ≠ 1 → c 7 ≠ 2 → c 2 ≠ 2 → c 32 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k105 hu a4
   let p1:=fun hu=>k266 a4 hu
   let p2:=fun hu=>k238 hu a4
   let p3:=fun hu=>k219 hu a4
   let p4:=fun hu=>k145 hu a4
   let p5:=fun hu=>k375 hu a3 p1 p2 p3 p4 p0
   let p6:=nn (fun hu=>k378 hu a0 a1 p5 a4)
   let p7:=fun hu=>k121 hu p6
   let p8:=nn (fun hu=>k10 hu p7 a2)
   let p9:=fun hu=>k129 p8 hu
   let p10:=nn (fun hu=>k53 p9 a1 hu)
   let p11:=fun hu=>k109 hu p10
   let p12:=nn (fun hu=>k8 hu p0 p11)
   let p13:=fun hu=>k101 p12 hu
   let p14:=nn (fun hu=>k29 p13 hu p5)
   let p15:=fun hu=>k222 p14 hu
   let p16:=nn (fun hu=>k47 hu p15 a0)
   let p17:=fun hu=>k271 hu p16
   let p18:=fun hu=>k260 a4 hu
   let p19:=fun hu=>k79 hu p6
   let p20:=nn (fun hu=>k3 hu p19 a3)
   let p21:=fun hu=>k75 p20 hu
   let p22:=fun hu=>k88 hu p14
   let p23:=nn (fun hu=>k5 p21 p22 hu)
   let p24:=fun hu=>k95 p23 hu
   k41 p17 p18 p24
  have k380:c 44 ≠ 1 → c 7 ≠ 2 → c 2 ≠ 2 → c 32 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k260 a3 hu
   let p1:=nn (fun hu=>k379 hu a0 a1 a2 a3)
   let p2:=fun hu=>k273 hu p1
   let p3:=nn (fun hu=>k41 hu p0 p2)
   let p4:=fun hu=>k93 hu p3
   let p5:=fun hu=>k266 a3 hu
   let p6:=fun hu=>k238 hu a3
   let p7:=fun hu=>k219 hu a3
   let p8:=fun hu=>k145 hu a3
   let p9:=fun hu=>k105 hu a3
   let p10:=fun hu=>k375 hu a2 p5 p6 p7 p8 p9
   let p11:=nn (fun hu=>k377 hu p4 a0 p10 a3)
   let p12:=fun hu=>k78 p11 hu
   let p13:=fun hu=>k296 p1 hu
   let p14:=nn (fun hu=>k50 hu p5 p13)
   let p15:=fun hu=>k126 hu p14
   let p16:=nn (fun hu=>k10 p15 hu a1)
   let p17:=fun hu=>k121 p16 hu
   let p18:=fun hu=>k299 p1 hu
   let p19:=nn (fun hu=>k53 hu a0 p18)
   let p20:=fun hu=>k147 hu p19
   let p21:=nn (fun hu=>k12 p20 p8 hu)
   let p22:=fun hu=>k143 p21 hu
   k16 p12 p17 p22
  have k381:c 42 = 2 → c 0 ≠ 1 → c 32 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k282 hu a0
   let p1:=nn (fun hu=>k42 hu a3 p0)
   let p2:=fun hu=>k70 hu p1
   let p3:=nn (fun hu=>k2 p2 a1 hu)
   let p4:=fun hu=>k69 p3 hu
   let p5:=nn (fun hu=>k39 a2 hu p4)
   let p6:=fun hu=>k374 hu p5
   let p7:=fun hu=>k283 p1 hu
   let p8:=fun hu=>k269 p5 hu
   let p9:=fun hu=>k314 a0 hu
   let p10:=nn (fun hu=>k54 hu p8 p9)
   let p11:=fun hu=>k188 hu p10
   let p12:=fun hu=>k286 p1 hu
   let p13:=fun hu=>k368 hu
   let p14:=nn (fun hu=>k63 p12 hu p13)
   let p15:=fun hu=>k198 hu p14
   let p16:=nn (fun hu=>k25 p11 p15 hu)
   let p17:=fun hu=>k193 p16 hu
   let p18:=nn (fun hu=>k57 p7 hu p17)
   let p19:=fun hu=>k171 hu p18
   let p20:=nn (fun hu=>k20 p6 p19 hu)
   let p21:=fun hu=>k125 hu p20
   let p22:=fun hu=>k83 hu p20
   let p23:=nn (fun hu=>k380 hu p21 p22 p5)
   let p24:=fun hu=>k130 hu p23
   let p25:=nn (fun hu=>k10 hu p24 p21)
   let p26:=fun hu=>k120 p25 hu
   let p27:=fun hu=>k298 hu p23
   let p28:=fun hu=>k126 p25 hu
   let p29:=fun hu=>k266 p5 hu
   let p30:=nn (fun hu=>k50 p28 p29 hu)
   let p31:=fun hu=>k296 hu p30
   let p32:=nn (fun hu=>k47 hu p27 p31)
   let p33:=fun hu=>k221 hu p32
   let p34:=fun hu=>k238 hu p5
   let p35:=fun hu=>k219 hu p5
   let p36:=fun hu=>k145 hu p5
   let p37:=fun hu=>k105 hu p5
   let p38:=fun hu=>k375 hu p22 p29 p34 p35 p36 p37
   let p39:=nn (fun hu=>k29 p33 hu p38)
   let p40:=fun hu=>k88 hu p39
   let p41:=fun hu=>k271 hu p32
   let p42:=fun hu=>k260 p5 hu
   let p43:=nn (fun hu=>k41 p41 p42 hu)
   let p44:=fun hu=>k95 hu p43
   let p45:=nn (fun hu=>k5 hu p40 p44)
   let p46:=fun hu=>k75 hu p45
   let p47:=nn (fun hu=>k3 p46 hu p22)
   let p48:=fun hu=>k79 p47 hu
   let p49:=fun hu=>k90 p45 hu
   let p50:=nn (fun hu=>k34 p49 p34 hu)
   let p51:=fun hu=>k161 hu p50
   k16 p26 p48 p51
  have k382:c 19 = 2 → c 31 ≠ 0 → c 48 ≠ 1 → c 17 ≠ 0 → c 25 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k332 hu
   let p1:=fun hu=>k325 hu
   let p2:=fun hu=>k331 hu
   let p3:=fun hu=>k193 a0 hu
   let p4:=nn (fun hu=>k57 hu a2 p3)
   let p5:=fun hu=>k283 hu p4
   let p6:=nn (fun hu=>k42 p5 a5 hu)
   let p7:=fun hu=>k252 hu p6
   let p8:=nn (fun hu=>k38 a1 hu p7)
   let p9:=fun hu=>k257 p8 hu
   let p10:=fun hu=>k196 a0 hu
   let p11:=nn (fun hu=>k59 hu p9 p10)
   let p12:=fun hu=>k205 hu p11
   let p13:=fun hu=>k204 hu p6
   let p14:=nn (fun hu=>k26 p12 hu p13)
   let p15:=fun hu=>k201 p14 hu
   let p16:=nn (fun hu=>k32 a4 p15 hu)
   let p17:=fun hu=>k236 p16 hu
   let p18:=fun hu=>k337 hu p17
   let p19:=fun hu=>k338 hu p17
   let p20:=fun hu=>k322 hu
   let p21:=fun hu=>k185 hu p6
   let p22:=nn (fun hu=>k23 a3 hu p21)
   let p23:=fun hu=>k181 p22 hu
   let p24:=nn (fun hu=>k24 p20 p23 hu)
   let p25:=fun hu=>k187 p24 hu
   let p26:=fun hu=>k341 p25 hu
   let p27:=fun hu=>k335 hu p19 p26
   let p28:=nn (fun hu=>k31 p18 p27 hu)
   let p29:=fun hu=>k231 p28 hu
   let p30:=nn (fun hu=>k52 hu p2 p29)
   let p31:=fun hu=>k115 hu p30
   let p32:=fun hu=>k226 p28 hu
   let p33:=nn (fun hu=>k36 p26 hu p32)
   let p34:=fun hu=>k113 hu p33
   let p35:=nn (fun hu=>k9 p31 p34 hu)
   let p36:=fun hu=>k111 p35 hu
   let p37:=nn (fun hu=>k18 hu p1 p36)
   let p38:=fun hu=>k162 p37 hu
   let p39:=fun hu=>k340 hu p25
   let p40:=fun hu=>k336 p28 hu
   let p41:=nn (fun hu=>k62 p39 hu p40)
   let p42:=fun hu=>k213 hu p41
   let p43:=nn (fun hu=>k27 p38 p42 hu)
   let p44:=fun hu=>k211 p43 hu
   let p45:=nn (fun hu=>k56 hu p0 p44)
   let p46:=fun hu=>k209 p43 hu
   let p47:=fun hu=>k339 hu p46
   let p48:=nn (fun hu=>k61 hu p47 p25)
   k318 p45 p48
  have k383:c 21 = 2 → c 52 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k332 hu
   let p1:=fun hu=>k211 a0 hu
   let p2:=nn (fun hu=>k56 hu p0 p1)
   let p3:=fun hu=>k209 a0 hu
   let p4:=fun hu=>k339 hu p3
   let p5:=nn (fun hu=>k61 hu p4 a1)
   k318 p2 p5
  have k384:c 24 = 2 → c 52 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k340 hu a1
   let p1:=fun hu=>k336 a0 hu
   let p2:=nn (fun hu=>k62 p0 hu p1)
   let p3:=fun hu=>k213 hu p2
   let p4:=fun hu=>k383 hu a1
   let p5:=nn (fun hu=>k27 hu p3 p4)
   let p6:=fun hu=>k162 hu p5
   let p7:=fun hu=>k325 hu
   let p8:=fun hu=>k331 hu
   let p9:=fun hu=>k231 a0 hu
   let p10:=nn (fun hu=>k52 hu p8 p9)
   let p11:=fun hu=>k115 hu p10
   let p12:=fun hu=>k341 a1 hu
   let p13:=fun hu=>k226 a0 hu
   let p14:=nn (fun hu=>k36 p12 hu p13)
   let p15:=fun hu=>k113 hu p14
   let p16:=nn (fun hu=>k9 p11 p15 hu)
   let p17:=fun hu=>k111 p16 hu
   k18 p6 p7 p17
  have k385:c 39 = 2 → c 20 ≠ 2 → c 50 ≠ 1 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=nn (fun hu=>k59 hu a2 p0)
   let p2:=fun hu=>k205 hu p1
   let p3:=fun hu=>k236 hu a0
   let p4:=nn (fun hu=>k32 a3 hu p3)
   let p5:=fun hu=>k201 hu p4
   k26 p2 p5 a1
  have k386:c 19 = 1 → c 17 ≠ 0 → c 25 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=fun hu=>k368 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k286 hu p2
   let p4:=nn (fun hu=>k42 p3 a3 hu)
   let p5:=fun hu=>k204 hu p4
   let p6:=fun hu=>k195 a0 hu
   let p7:=fun hu=>k385 hu p5 p6 a2
   let p8:=fun hu=>k337 hu p7
   let p9:=fun hu=>k322 hu
   let p10:=fun hu=>k185 hu p4
   let p11:=nn (fun hu=>k23 a1 hu p10)
   let p12:=fun hu=>k181 p11 hu
   let p13:=nn (fun hu=>k24 p9 p12 hu)
   let p14:=fun hu=>k187 p13 hu
   let p15:=fun hu=>k384 hu p14
   let p16:=nn (fun hu=>k31 p8 hu p15)
   let p17:=fun hu=>k338 hu p7
   let p18:=fun hu=>k341 p14 hu
   k335 p16 p17 p18
  have k387:c 19 = 2 → c 48 ≠ 1 → c 17 ≠ 0 → c 45 ≠ 1 → c 25 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k382 a0 hu a1 a2 a4 a5)
   let p1:=fun hu=>k190 a0 hu
   let p2:=nn (fun hu=>k54 hu a3 p1)
   k253 p0 p2
  have k388:c 39 ≠ 2 → c 24 ≠ 0 → c 39 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k48 hu a2 a0)
   let p1:=fun hu=>k300 p0 hu
   let p2:=fun hu=>k333 hu
   let p3:=nn (fun hu=>k58 p1 p2 hu)
   let p4:=fun hu=>k321 p3 hu
   let p5:=fun hu=>k384 hu p4
   let p6:=nn (fun hu=>k31 a1 hu p5)
   let p7:=fun hu=>k338 hu a0
   let p8:=fun hu=>k341 p4 hu
   k335 p6 p7 p8
  have k389:c 48 ≠ 1 → c 17 ≠ 0 → c 45 ≠ 1 → c 36 ≠ 1 → c 25 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k386 hu a1 a4 a5
   let p1:=fun hu=>k387 hu a0 a1 a2 a4 a5
   let p2:=nn (fun hu=>k25 hu p0 p1)
   let p3:=fun hu=>k194 p2 hu
   let p4:=fun hu=>k191 p2 hu
   let p5:=nn (fun hu=>k57 p4 a0 hu)
   let p6:=fun hu=>k285 hu p5
   let p7:=nn (fun hu=>k42 hu a5 p6)
   let p8:=fun hu=>k250 hu p7
   let p9:=fun hu=>k188 p2 hu
   let p10:=nn (fun hu=>k54 p9 a2 hu)
   let p11:=fun hu=>k255 hu p10
   let p12:=nn (fun hu=>k38 p8 hu p11)
   let p13:=fun hu=>k257 p12 hu
   let p14:=nn (fun hu=>k59 p3 p13 hu)
   let p15:=fun hu=>k303 hu p14
   let p16:=fun hu=>k337 hu p15
   let p17:=fun hu=>k197 p2 hu
   let p18:=fun hu=>k368 hu
   let p19:=nn (fun hu=>k63 p17 hu p18)
   let p20:=fun hu=>k307 hu p19
   k388 p15 p16 p20
  have k390:c 44 = 1 → c 23 ≠ 2 → c 7 ≠ 2 → c 2 ≠ 2 → c 41 ≠ 1 → c 33 ≠ 1 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k130 hu a0
   let p1:=nn (fun hu=>k10 hu p0 a2)
   let p2:=fun hu=>k120 p1 hu
   let p3:=fun hu=>k298 hu a0
   let p4:=fun hu=>k126 p1 hu
   let p5:=nn (fun hu=>k50 p4 a4 hu)
   let p6:=fun hu=>k296 hu p5
   let p7:=nn (fun hu=>k47 hu p3 p6)
   let p8:=fun hu=>k221 hu p7
   let p9:=nn (fun hu=>k29 p8 hu a1)
   let p10:=fun hu=>k88 hu p9
   let p11:=fun hu=>k271 hu p7
   let p12:=nn (fun hu=>k41 p11 a5 hu)
   let p13:=fun hu=>k95 hu p12
   let p14:=nn (fun hu=>k5 hu p10 p13)
   let p15:=fun hu=>k75 hu p14
   let p16:=nn (fun hu=>k3 p15 hu a3)
   let p17:=fun hu=>k79 p16 hu
   let p18:=fun hu=>k90 p14 hu
   let p19:=nn (fun hu=>k34 p18 a6 hu)
   let p20:=fun hu=>k161 hu p19
   k16 p2 p17 p20
  have k391:c 32 = 1 → c 14 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k374 hu a0
   let p1:=nn (fun hu=>k20 p0 a1 hu)
   let p2:=fun hu=>k125 hu p1
   let p3:=fun hu=>k83 hu p1
   let p4:=nn (fun hu=>k380 hu p2 p3 a0)
   let p5:=fun hu=>k266 a0 hu
   let p6:=fun hu=>k238 hu a0
   let p7:=fun hu=>k219 hu a0
   let p8:=fun hu=>k145 hu a0
   let p9:=fun hu=>k105 hu a0
   let p10:=fun hu=>k375 hu p3 p5 p6 p7 p8 p9
   let p11:=fun hu=>k260 a0 hu
   k390 p4 p10 p2 p3 p5 p11 p6
  have k392:c 17 ≠ 0 → c 45 ≠ 1 → c 36 ≠ 1 → c 0 ≠ 1 → c 32 ≠ 0 → c 25 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k389 hu a0 a1 a2 a5 a6)
   let p1:=fun hu=>k171 hu p0
   let p2:=fun hu=>k391 hu p1
   let p3:=nn (fun hu=>k39 a4 p2 hu)
   let p4:=fun hu=>k69 hu p3
   let p5:=nn (fun hu=>k2 hu a3 p4)
   let p6:=fun hu=>k70 p5 hu
   let p7:=nn (fun hu=>k42 p6 a6 hu)
   let p8:=fun hu=>k204 hu p7
   let p9:=fun hu=>k270 p3 hu
   let p10:=nn (fun hu=>k54 hu a1 p9)
   let p11:=fun hu=>k253 hu p10
   let p12:=fun hu=>k252 hu p7
   let p13:=nn (fun hu=>k38 p11 hu p12)
   let p14:=fun hu=>k257 p13 hu
   let p15:=fun hu=>k385 hu p8 p14 a5
   let p16:=fun hu=>k337 hu p15
   let p17:=fun hu=>k322 hu
   let p18:=fun hu=>k185 hu p7
   let p19:=nn (fun hu=>k23 a0 hu p18)
   let p20:=fun hu=>k181 p19 hu
   let p21:=nn (fun hu=>k24 p17 p20 hu)
   let p22:=fun hu=>k187 p21 hu
   let p23:=fun hu=>k384 hu p22
   let p24:=nn (fun hu=>k31 p16 hu p23)
   let p25:=fun hu=>k338 hu p15
   let p26:=fun hu=>k341 p22 hu
   k335 p24 p25 p26
  have k393:c 39 ≠ 2 → c 39 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k337 hu a0
   k388 a0 p0 a1
  have k394:c 8 = 1 → c 40 = 0 → c 25 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 hu a1
   let p1:=fun hu=>k309 a1 hu
   let p2:=fun hu=>k65 hu a0
   let p3:=fun hu=>k381 hu p2 p0 a3
   let p4:=nn (fun hu=>k51 p1 hu p3)
   let p5:=fun hu=>k313 p4 hu
   let p6:=fun hu=>k136 a0 hu
   let p7:=nn (fun hu=>k392 hu p5 p6 p2 p0 a2 a3)
   let p8:=fun hu=>k150 hu p7
   let p9:=fun hu=>k133 a0 hu
   let p10:=nn (fun hu=>k13 p8 p9 hu)
   let p11:=fun hu=>k155 p10 hu
   let p12:=nn (fun hu=>k32 a2 hu p11)
   let p13:=fun hu=>k235 p12 hu
   let p14:=nn (fun hu=>k393 hu p13)
   let p15:=fun hu=>k183 p7 hu
   let p16:=nn (fun hu=>k42 p15 a3 hu)
   let p17:=fun hu=>k204 hu p16
   let p18:=nn (fun hu=>k385 p14 p17 hu a2)
   let p19:=fun hu=>k257 hu p18
   let p20:=fun hu=>k252 hu p16
   let p21:=nn (fun hu=>k38 hu p19 p20)
   let p22:=fun hu=>k253 p21 hu
   let p23:=nn (fun hu=>k54 p22 p5 hu)
   let p24:=fun hu=>k270 hu p23
   let p25:=nn (fun hu=>k39 p0 hu p24)
   let p26:=nn (fun hu=>k391 p25 hu)
   let p27:=fun hu=>k195 hu p18
   let p28:=fun hu=>k190 hu p23
   let p29:=nn (fun hu=>k25 hu p27 p28)
   let p30:=fun hu=>k191 p29 hu
   let p31:=fun hu=>k285 p16 hu
   let p32:=nn (fun hu=>k57 p30 hu p31)
   k171 p26 p32
  have k395:c 50 = 1 → c 36 ≠ 2 → c 10 ≠ 2 → c 42 ≠ 0 → c 32 ≠ 0 → c 25 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k302 hu a0
   let p1:=nn (fun hu=>k393 hu p0)
   let p2:=fun hu=>k236 hu p1
   let p3:=nn (fun hu=>k32 a5 hu p2)
   let p4:=fun hu=>k154 hu p3
   let p5:=nn (fun hu=>k13 hu p4 a2)
   let p6:=fun hu=>k150 p5 hu
   let p7:=fun hu=>k233 p3 hu
   let p8:=nn (fun hu=>k45 hu p7 a1)
   let p9:=fun hu=>k277 hu p8
   let p10:=nn (fun hu=>k42 p9 a6 hu)
   let p11:=fun hu=>k282 p10 hu
   let p12:=nn (fun hu=>k51 a3 hu p11)
   let p13:=fun hu=>k313 p12 hu
   let p14:=nn (fun hu=>k392 p6 p13 p7 hu a4 a5 a6)
   let p15:=fun hu=>k68 p14 hu
   let p16:=fun hu=>k257 hu a0
   let p17:=fun hu=>k252 hu p10
   let p18:=nn (fun hu=>k38 hu p16 p17)
   let p19:=fun hu=>k253 p18 hu
   let p20:=nn (fun hu=>k54 p19 p13 hu)
   let p21:=fun hu=>k270 hu p20
   k39 a4 p15 p21
  have k396:c 39 = 2 → c 50 ≠ 1 → c 36 ≠ 2 → c 25 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k385 a0 hu a1 a3)
   let p1:=fun hu=>k204 p0 hu
   let p2:=nn (fun hu=>k42 hu a4 p1)
   let p3:=fun hu=>k236 hu a0
   let p4:=nn (fun hu=>k32 a3 hu p3)
   let p5:=fun hu=>k233 p4 hu
   let p6:=nn (fun hu=>k45 hu p5 a2)
   k277 p2 p6
  have k397:c 40 = 0 → c 8 ≠ 0 → c 25 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k394 hu a0 a2 a3
   let p1:=nn (fun hu=>k11 a1 p0 hu)
   let p2:=fun hu=>k137 p1 hu
   let p3:=fun hu=>k134 p1 hu
   let p4:=fun hu=>k309 a0 hu
   let p5:=fun hu=>k262 hu a0
   let p6:=fun hu=>k395 hu p2 p3 p4 p5 a2 a3
   let p7:=fun hu=>k396 hu p6 p2 a2 a3
   let p8:=fun hu=>k337 hu p7
   let p9:=fun hu=>k322 hu
   let p10:=fun hu=>k289 hu a0
   let p11:=nn (fun hu=>k393 p7 hu)
   let p12:=fun hu=>k307 p11 hu
   let p13:=fun hu=>k368 hu
   let p14:=nn (fun hu=>k63 hu p12 p13)
   let p15:=fun hu=>k286 hu p14
   let p16:=nn (fun hu=>k42 p15 a3 hu)
   let p17:=fun hu=>k276 p16 hu
   let p18:=nn (fun hu=>k44 p10 hu p17)
   let p19:=fun hu=>k157 hu p18
   let p20:=nn (fun hu=>k13 hu p19 p3)
   let p21:=fun hu=>k150 p20 hu
   let p22:=fun hu=>k185 hu p16
   let p23:=nn (fun hu=>k23 p21 hu p22)
   let p24:=fun hu=>k181 p23 hu
   let p25:=nn (fun hu=>k24 p9 p24 hu)
   let p26:=fun hu=>k187 p25 hu
   let p27:=fun hu=>k384 hu p26
   let p28:=nn (fun hu=>k31 p8 hu p27)
   let p29:=fun hu=>k338 hu p7
   let p30:=fun hu=>k341 p26 hu
   k335 p28 p29 p30
  have k398:c 45 = 1 → c 31 ≠ 2 → c 19 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 hu a0
   let p1:=nn (fun hu=>k38 hu p0 a1)
   let p2:=fun hu=>k256 p1 hu
   let p3:=fun hu=>k189 hu a0
   let p4:=nn (fun hu=>k25 a2 p3 hu)
   let p5:=fun hu=>k196 p4 hu
   k59 p2 a3 p5
  have k399:c 52 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k337 hu a1
   let p1:=fun hu=>k384 hu a0
   let p2:=nn (fun hu=>k31 p0 hu p1)
   let p3:=fun hu=>k338 hu a1
   let p4:=fun hu=>k341 a0 hu
   k335 p2 p3 p4
  have k400:c 44 = 1 → c 23 ≠ 2 → c 14 = 2 → c 32 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k130 hu a0
   let p1:=fun hu=>k125 hu a2
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k120 p2 hu
   let p4:=fun hu=>k144 hu a3
   let p5:=fun hu=>k148 hu a0
   let p6:=nn (fun hu=>k12 p4 p5 hu)
   let p7:=fun hu=>k143 p6 hu
   let p8:=nn (fun hu=>k16 p3 hu p7)
   let p9:=fun hu=>k79 hu p8
   let p10:=fun hu=>k83 hu a2
   let p11:=nn (fun hu=>k3 hu p9 p10)
   let p12:=fun hu=>k75 p11 hu
   let p13:=fun hu=>k237 hu a3
   let p14:=fun hu=>k160 p8 hu
   let p15:=nn (fun hu=>k34 p13 p14 hu)
   let p16:=fun hu=>k92 hu p15
   let p17:=nn (fun hu=>k5 p12 hu p16)
   let p18:=fun hu=>k88 p17 hu
   let p19:=nn (fun hu=>k29 hu p18 a1)
   let p20:=fun hu=>k221 p19 hu
   let p21:=fun hu=>k298 hu a0
   let p22:=fun hu=>k259 a3 hu
   let p23:=fun hu=>k94 p17 hu
   let p24:=nn (fun hu=>k41 p22 p23 hu)
   let p25:=fun hu=>k273 p24 hu
   k47 p20 p21 p25
  have k401:c 9 ≠ 1 → c 11 ≠ 2 → c 26 ≠ 1 → c 33 = 2 → c 44 ≠ 1 → c 23 ≠ 2 → c 14 = 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k12 a7 a0 hu)
   let p1:=fun hu=>k149 p0 hu
   let p2:=nn (fun hu=>k53 hu a4 p1)
   let p3:=fun hu=>k129 hu p2
   let p4:=fun hu=>k125 hu a6
   let p5:=nn (fun hu=>k10 p3 hu p4)
   let p6:=fun hu=>k121 p5 hu
   let p7:=nn (fun hu=>k16 hu p6 a1)
   let p8:=fun hu=>k78 hu p7
   let p9:=fun hu=>k273 a3 hu
   let p10:=fun hu=>k376 hu p6 p9 a4 a5 a2 a0
   let p11:=fun hu=>k95 hu a3
   let p12:=nn (fun hu=>k5 p10 hu p11)
   let p13:=fun hu=>k76 hu p12
   let p14:=fun hu=>k83 hu a6
   k3 p8 p13 p14
  have k402:c 23 = 1 → c 38 ≠ 2 → c 44 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k222 a0 hu
   let p1:=nn (fun hu=>k47 hu p0 a1)
   let p2:=fun hu=>k297 p1 hu
   let p3:=fun hu=>k102 hu a0
   let p4:=nn (fun hu=>k8 a3 p3 hu)
   let p5:=fun hu=>k109 p4 hu
   k53 p2 a2 p5
  have k403:c 33 = 2 → c 23 ≠ 2 → c 14 = 2 → c 32 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k237 hu a3
   let p1:=fun hu=>k273 a0 hu
   let p2:=fun hu=>k400 hu a1 a2 a3
   let p3:=fun hu=>k104 hu a3
   let p4:=fun hu=>k402 hu p1 p2 p3
   let p5:=nn (fun hu=>k29 hu p4 a1)
   let p6:=fun hu=>k87 hu p5
   let p7:=fun hu=>k95 hu a0
   let p8:=nn (fun hu=>k5 p6 hu p7)
   let p9:=fun hu=>k91 p8 hu
   let p10:=nn (fun hu=>k34 p0 p9 hu)
   let p11:=fun hu=>k161 hu p10
   let p12:=fun hu=>k144 hu a3
   let p13:=nn (fun hu=>k401 hu p11 p9 a0 p2 a1 a2 p12)
   let p14:=fun hu=>k76 hu p8
   let p15:=fun hu=>k83 hu a2
   let p16:=nn (fun hu=>k3 hu p14 p15)
   let p17:=fun hu=>k78 p16 hu
   let p18:=nn (fun hu=>k16 p17 hu p11)
   k142 p13 p18
  have k404:c 38 ≠ 2 → c 38 ≠ 1 → c 44 ≠ 1 → c 23 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k47 hu a1 a0)
   let p1:=fun hu=>k221 hu p0
   let p2:=fun hu=>k402 hu a0 a2 a4
   k29 p1 p2 a3
  have k405:c 14 = 2 → c 44 ≠ 1 → c 23 ≠ 2 → c 32 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k259 a3 hu
   let p1:=fun hu=>k403 hu a2 a0 a3
   let p2:=nn (fun hu=>k41 p0 hu p1)
   let p3:=fun hu=>k272 p2 hu
   let p4:=fun hu=>k104 hu a3
   let p5:=nn (fun hu=>k404 hu p3 a1 a2 p4)
   let p6:=fun hu=>k299 p5 hu
   let p7:=nn (fun hu=>k53 hu a1 p6)
   let p8:=fun hu=>k129 hu p7
   let p9:=fun hu=>k265 a3 hu
   let p10:=fun hu=>k296 p5 hu
   let p11:=nn (fun hu=>k50 p9 hu p10)
   let p12:=fun hu=>k127 hu p11
   let p13:=fun hu=>k125 hu a0
   k10 p8 p12 p13
  have k406:c 34 = 2 → c 19 ≠ 0 → c 50 ≠ 1 → c 48 ≠ 0 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k285 a0 hu
   let p1:=nn (fun hu=>k57 a3 hu p0)
   let p2:=fun hu=>k192 hu p1
   let p3:=fun hu=>k252 hu a0
   let p4:=fun hu=>k398 hu p3 a1 a2
   let p5:=nn (fun hu=>k54 a4 p4 hu)
   let p6:=fun hu=>k190 hu p5
   k25 a1 p2 p6
  have k407:c 39 ≠ 2 → c 25 ≠ 0 → c 50 ≠ 1 → c 48 ≠ 0 → c 32 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k393 a0 hu)
   let p1:=fun hu=>k307 p0 hu
   let p2:=fun hu=>k368 hu
   let p3:=nn (fun hu=>k63 hu p1 p2)
   let p4:=fun hu=>k286 hu p3
   let p5:=fun hu=>k197 hu p3
   let p6:=fun hu=>k268 a4 hu
   let p7:=fun hu=>k406 hu p5 a2 a3 p6
   let p8:=nn (fun hu=>k42 p4 hu p7)
   let p9:=fun hu=>k203 hu p8
   let p10:=fun hu=>k235 hu p0
   let p11:=nn (fun hu=>k32 a1 p10 hu)
   let p12:=fun hu=>k202 hu p11
   let p13:=nn (fun hu=>k26 hu p9 p12)
   let p14:=fun hu=>k40 a4 hu
   let p15:=fun hu=>k322 hu
   let p16:=nn (fun hu=>k399 hu a0)
   let p17:=fun hu=>k187 hu p16
   let p18:=nn (fun hu=>k24 p15 hu p17)
   let p19:=fun hu=>k181 hu p18
   let p20:=fun hu=>k362 p14 hu p10 p19 p7
   let p21:=nn (fun hu=>k59 hu a2 p20)
   k205 p13 p21
  have k408:c 34 = 1 → c 50 ≠ 1 → c 48 ≠ 0 → c 32 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k251 hu a0
   let p1:=fun hu=>k268 a3 hu
   let p2:=fun hu=>k287 a0 hu
   let p3:=fun hu=>k368 hu
   let p4:=nn (fun hu=>k63 hu p2 p3)
   let p5:=fun hu=>k197 hu p4
   let p6:=fun hu=>k284 a0 hu
   let p7:=nn (fun hu=>k57 a2 p6 hu)
   let p8:=fun hu=>k193 hu p7
   let p9:=nn (fun hu=>k25 p5 hu p8)
   let p10:=fun hu=>k189 p9 hu
   let p11:=nn (fun hu=>k54 p1 p10 hu)
   let p12:=fun hu=>k255 hu p11
   let p13:=nn (fun hu=>k38 hu p0 p12)
   let p14:=fun hu=>k256 p13 hu
   let p15:=nn (fun hu=>k59 p14 a1 hu)
   let p16:=fun hu=>k303 hu p15
   let p17:=nn (fun hu=>k407 p16 hu a1 a2 a3)
   let p18:=fun hu=>k207 hu p15
   let p19:=fun hu=>k184 hu a0
   let p20:=fun hu=>k43 a0 hu
   let p21:=nn (fun hu=>k345 p11 p18 hu p19 p20)
   k33 p17 p21
  have k409:c 25 = 1 → c 10 ≠ 2 → c 8 ≠ 1 → c 39 = 2 → c 34 ≠ 1 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k154 hu a0
   let p1:=nn (fun hu=>k13 hu p0 a1)
   let p2:=fun hu=>k132 hu p1
   let p3:=fun hu=>k33 hu a0
   let p4:=nn (fun hu=>k396 a3 a5 hu p3 a4)
   let p5:=fun hu=>k137 hu p4
   k11 p2 a2 p5
  have k410:c 29 = 2 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k247 a0 hu
   let p2:=nn (fun hu=>k46 hu p0 p1)
   let p3:=fun hu=>k292 p2 hu
   let p4:=fun hu=>k334 a1 hu
   let p5:=nn (fun hu=>k62 p3 hu p4)
   let p6:=fun hu=>k118 hu p5
   let p7:=fun hu=>k114 hu a0
   let p8:=nn (fun hu=>k9 hu p6 p7)
   let p9:=fun hu=>k110 p8 hu
   let p10:=fun hu=>k325 hu
   let p11:=fun hu=>k332 hu
   let p12:=fun hu=>k319 hu a1
   let p13:=nn (fun hu=>k56 hu p11 p12)
   let p14:=fun hu=>k210 hu p13
   let p15:=fun hu=>k213 hu p5
   let p16:=nn (fun hu=>k27 p14 p15 hu)
   let p17:=fun hu=>k163 hu p16
   k18 p9 p10 p17
  have k411:c 52 = 2 → c 30 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k332 hu
   let p1:=fun hu=>k319 hu a0
   let p2:=nn (fun hu=>k56 hu p0 p1)
   let p3:=fun hu=>k210 hu p2
   let p4:=fun hu=>k326 hu
   let p5:=fun hu=>k169 hu a1
   let p6:=nn (fun hu=>k19 hu p4 p5)
   let p7:=fun hu=>k166 p6 hu
   let p8:=fun hu=>k410 hu a0
   let p9:=nn (fun hu=>k36 p7 hu p8)
   let p10:=fun hu=>k113 hu p9
   let p11:=fun hu=>k225 hu p9
   let p12:=fun hu=>k229 hu a1
   let p13:=nn (fun hu=>k31 hu p11 p12)
   let p14:=fun hu=>k230 p13 hu
   let p15:=fun hu=>k331 hu
   let p16:=nn (fun hu=>k52 p14 p15 hu)
   let p17:=fun hu=>k116 hu p16
   let p18:=nn (fun hu=>k9 hu p10 p17)
   let p19:=fun hu=>k117 p18 hu
   let p20:=fun hu=>k334 a0 hu
   let p21:=nn (fun hu=>k62 p19 hu p20)
   let p22:=fun hu=>k213 hu p21
   let p23:=fun hu=>k110 p18 hu
   let p24:=fun hu=>k325 hu
   let p25:=nn (fun hu=>k18 p23 p24 hu)
   let p26:=fun hu=>k163 p25 hu
   k27 p3 p22 p26
  have k412:c 34 = 0 → c 34 ≠ 1 → c 50 ≠ 1 → c 32 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k183 hu a0
   let p1:=fun hu=>k322 hu
   let p2:=fun hu=>k333 hu
   let p3:=fun hu=>k286 a0 hu
   let p4:=fun hu=>k368 hu
   let p5:=nn (fun hu=>k63 p3 hu p4)
   let p6:=fun hu=>k307 hu p5
   let p7:=nn (fun hu=>k393 hu p6)
   let p8:=fun hu=>k301 p7 hu
   let p9:=nn (fun hu=>k58 hu p2 p8)
   let p10:=fun hu=>k320 p9 hu
   let p11:=fun hu=>k324 hu
   let p12:=fun hu=>k100 hu p7
   let p13:=nn (fun hu=>k7 hu p11 p12)
   let p14:=fun hu=>k97 p13 hu
   let p15:=fun hu=>k323 hu
   let p16:=fun hu=>k305 p7 hu
   let p17:=nn (fun hu=>k60 p15 hu p16)
   let p18:=fun hu=>k248 hu p17
   let p19:=nn (fun hu=>k37 p14 p18 hu)
   let p20:=fun hu=>k411 hu p19
   let p21:=nn (fun hu=>k61 p10 hu p20)
   let p22:=fun hu=>k186 hu p21
   let p23:=nn (fun hu=>k24 p1 p22 hu)
   let p24:=fun hu=>k182 hu p23
   let p25:=nn (fun hu=>k23 p0 hu p24)
   let p26:=fun hu=>k151 hu p25
   let p27:=fun hu=>k274 a0 hu
   let p28:=fun hu=>k262 a3 hu
   let p29:=fun hu=>k280 a0 hu
   let p30:=fun hu=>k268 a3 hu
   let p31:=fun hu=>k303 p7 hu
   let p32:=nn (fun hu=>k59 hu a2 p31)
   let p33:=fun hu=>k194 hu p32
   let p34:=fun hu=>k198 hu p5
   let p35:=nn (fun hu=>k25 p33 p34 hu)
   let p36:=fun hu=>k190 p35 hu
   let p37:=nn (fun hu=>k54 p30 hu p36)
   let p38:=fun hu=>k313 hu p37
   let p39:=nn (fun hu=>k51 p29 p38 hu)
   let p40:=fun hu=>k311 hu p39
   let p41:=nn (fun hu=>k49 p28 hu p40)
   let p42:=fun hu=>k290 hu p41
   let p43:=nn (fun hu=>k44 p27 p42 hu)
   let p44:=fun hu=>k158 hu p43
   let p45:=nn (fun hu=>k13 hu p26 p44)
   let p46:=fun hu=>k139 hu p41
   let p47:=fun hu=>k409 hu p44 p46 p7 a1 a2
   let p48:=fun hu=>k236 hu p7
   let p49:=nn (fun hu=>k32 hu p47 p48)
   k153 p45 p49
  have k413:c 34 = 2 → c 50 ≠ 1 → c 45 ≠ 0 → c 48 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k406 a0 hu a1 a3 a2)
   let p1:=fun hu=>k194 p0 hu
   let p2:=nn (fun hu=>k59 p1 a1 hu)
   let p3:=fun hu=>k303 hu p2
   let p4:=fun hu=>k197 p0 hu
   let p5:=fun hu=>k288 a0 hu
   let p6:=nn (fun hu=>k63 p4 hu p5)
   let p7:=fun hu=>k307 hu p6
   k393 p3 p7
  have k414:c 50 ≠ 1 → c 48 ≠ 0 → c 32 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k408 hu a0 a1 a2
   let p1:=fun hu=>k412 hu p0 a0 a2
   let p2:=fun hu=>k268 a2 hu
   let p3:=fun hu=>k413 hu a0 p2 a1
   k42 p1 p0 p3
  have k415:c 34 = 2 → c 50 = 1 → c 32 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k206 hu a1
   let p1:=fun hu=>k204 hu a0
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k200 p2 hu
   let p4:=fun hu=>k302 hu a1
   let p5:=nn (fun hu=>k393 hu p4)
   let p6:=fun hu=>k236 hu p5
   let p7:=nn (fun hu=>k32 p3 hu p6)
   let p8:=fun hu=>k154 hu p7
   let p9:=fun hu=>k233 p7 hu
   let p10:=fun hu=>k279 a0 hu
   let p11:=nn (fun hu=>k45 hu p9 p10)
   let p12:=fun hu=>k135 hu p11
   let p13:=fun hu=>k67 hu a2
   let p14:=fun hu=>k72 hu a0
   let p15:=nn (fun hu=>k2 p13 hu p14)
   let p16:=fun hu=>k65 p15 hu
   let p17:=nn (fun hu=>k11 p12 p16 hu)
   let p18:=fun hu=>k134 p17 hu
   let p19:=nn (fun hu=>k13 hu p8 p18)
   let p20:=fun hu=>k156 p19 hu
   let p21:=fun hu=>k262 a2 hu
   let p22:=fun hu=>k140 p17 hu
   let p23:=nn (fun hu=>k49 p21 hu p22)
   let p24:=fun hu=>k290 hu p23
   let p25:=fun hu=>k276 a0 hu
   k44 p20 p24 p25
  have k416:c 8 ≠ 0 → c 40 = 1 → c 36 ≠ 1 → c 34 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k344 a1 a0 hu a4)
   let p1:=fun hu=>k71 p0 hu
   let p2:=nn (fun hu=>k42 hu p1 a3)
   let p3:=fun hu=>k139 hu a1
   let p4:=nn (fun hu=>k11 a0 p3 hu)
   let p5:=fun hu=>k137 p4 hu
   let p6:=nn (fun hu=>k45 hu a2 p5)
   k277 p2 p6
  have k417:c 34 = 1 → c 19 ≠ 1 → c 48 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k287 a0 hu
   let p1:=fun hu=>k368 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k197 hu p2
   let p4:=fun hu=>k284 a0 hu
   let p5:=nn (fun hu=>k57 a2 p4 hu)
   let p6:=fun hu=>k193 hu p5
   k25 p3 a1 p6
  have k418:c 25 = 1 → c 10 ≠ 2 → c 40 = 1 → c 34 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k233 a0 hu
   let p1:=nn (fun hu=>k416 hu a2 p0 a3 a4)
   let p2:=fun hu=>k154 hu a0
   let p3:=nn (fun hu=>k13 hu p2 a1)
   k132 p1 p3
  have k419:c 48 ≠ 0 → c 32 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k414 hu a0 a1)
   let p1:=fun hu=>k195 hu p0
   let p2:=fun hu=>k417 hu p1 a0
   let p3:=fun hu=>k415 hu p0 a1
   let p4:=nn (fun hu=>k42 hu p2 p3)
   let p5:=fun hu=>k183 hu p4
   let p6:=fun hu=>k322 hu
   let p7:=fun hu=>k333 hu
   let p8:=fun hu=>k302 hu p0
   let p9:=nn (fun hu=>k393 hu p8)
   let p10:=fun hu=>k301 p9 hu
   let p11:=nn (fun hu=>k58 hu p7 p10)
   let p12:=fun hu=>k320 p11 hu
   let p13:=fun hu=>k324 hu
   let p14:=fun hu=>k100 hu p9
   let p15:=nn (fun hu=>k7 hu p13 p14)
   let p16:=fun hu=>k97 p15 hu
   let p17:=fun hu=>k323 hu
   let p18:=fun hu=>k305 p9 hu
   let p19:=nn (fun hu=>k60 p17 hu p18)
   let p20:=fun hu=>k248 hu p19
   let p21:=nn (fun hu=>k37 p16 p20 hu)
   let p22:=fun hu=>k411 hu p21
   let p23:=nn (fun hu=>k61 p12 hu p22)
   let p24:=fun hu=>k186 hu p23
   let p25:=nn (fun hu=>k24 p6 p24 hu)
   let p26:=fun hu=>k182 hu p25
   let p27:=nn (fun hu=>k23 p5 hu p26)
   let p28:=fun hu=>k151 hu p27
   let p29:=fun hu=>k274 p4 hu
   let p30:=fun hu=>k262 a1 hu
   let p31:=fun hu=>k280 p4 hu
   let p32:=fun hu=>k268 a1 hu
   let p33:=fun hu=>k250 hu p4
   let p34:=fun hu=>k257 hu p0
   let p35:=nn (fun hu=>k38 p33 p34 hu)
   let p36:=fun hu=>k255 p35 hu
   let p37:=nn (fun hu=>k54 p32 hu p36)
   let p38:=fun hu=>k313 hu p37
   let p39:=nn (fun hu=>k51 p31 p38 hu)
   let p40:=fun hu=>k311 hu p39
   let p41:=nn (fun hu=>k49 p30 hu p40)
   let p42:=fun hu=>k290 hu p41
   let p43:=nn (fun hu=>k44 p29 p42 hu)
   let p44:=fun hu=>k158 hu p43
   let p45:=nn (fun hu=>k13 hu p28 p44)
   let p46:=fun hu=>k40 a1 hu
   let p47:=fun hu=>k418 hu p44 p41 p3 p46
   let p48:=fun hu=>k236 hu p9
   let p49:=nn (fun hu=>k32 hu p47 p48)
   k153 p45 p49
  have k420:c 3 = 2 → c 11 ≠ 2 → c 2 ≠ 1 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k77 hu a0
   let p1:=nn (fun hu=>k3 hu a2 p0)
   let p2:=fun hu=>k78 p1 hu
   let p3:=fun hu=>k92 a0 hu
   let p4:=nn (fun hu=>k34 a3 hu p3)
   let p5:=fun hu=>k160 hu p4
   k16 p2 p5 a1
  have k421:c 3 = 0 → c 2 ≠ 1 → c 23 ≠ 2 → c 22 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k87 a0 hu
   let p1:=nn (fun hu=>k29 p0 hu a2)
   let p2:=fun hu=>k216 hu p1
   let p3:=fun hu=>k75 hu a0
   let p4:=nn (fun hu=>k3 p3 a1 hu)
   let p5:=fun hu=>k86 p4 hu
   k28 a3 p2 p5
  have k422:c 2 = 2 → c 44 ≠ 1 → c 23 ≠ 2 → c 32 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k144 hu a3
   let p1:=nn (fun hu=>k419 hu a3)
   let p2:=fun hu=>k170 hu p1
   let p3:=fun hu=>k83 a0 hu
   let p4:=nn (fun hu=>k20 p2 hu p3)
   let p5:=fun hu=>k124 hu p4
   let p6:=fun hu=>k265 a3 hu
   let p7:=fun hu=>k259 a3 hu
   let p8:=fun hu=>k4 hu a0
   let p9:=fun hu=>k218 hu a3
   let p10:=fun hu=>k421 hu p8 a2 p9
   let p11:=fun hu=>k77 a0 hu
   let p12:=nn (fun hu=>k5 p10 hu p11)
   let p13:=fun hu=>k94 p12 hu
   let p14:=nn (fun hu=>k41 p7 p13 hu)
   let p15:=fun hu=>k273 p14 hu
   let p16:=fun hu=>k104 hu a3
   let p17:=nn (fun hu=>k404 p15 hu a1 a2 p16)
   let p18:=fun hu=>k295 p17 hu
   let p19:=nn (fun hu=>k50 p6 p18 hu)
   let p20:=fun hu=>k128 hu p19
   let p21:=nn (fun hu=>k10 hu p5 p20)
   let p22:=fun hu=>k120 p21 hu
   let p23:=fun hu=>k80 a0 hu
   let p24:=nn (fun hu=>k16 p22 hu p23)
   let p25:=fun hu=>k142 hu p24
   let p26:=fun hu=>k129 p21 hu
   let p27:=nn (fun hu=>k53 p26 a1 hu)
   let p28:=fun hu=>k149 hu p27
   k12 p0 p25 p28
  have k423:c 3 = 1 → c 44 ≠ 1 → c 23 ≠ 2 → c 32 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k76 hu a0
   let p1:=fun hu=>k422 hu a1 a2 a3
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k78 p2 hu
   let p4:=fun hu=>k237 hu a3
   let p5:=fun hu=>k91 a0 hu
   let p6:=nn (fun hu=>k34 p4 p5 hu)
   let p7:=fun hu=>k161 hu p6
   let p8:=nn (fun hu=>k16 p3 hu p7)
   let p9:=fun hu=>k121 hu p8
   let p10:=fun hu=>k265 a3 hu
   let p11:=fun hu=>k259 a3 hu
   let p12:=fun hu=>k94 a0 hu
   let p13:=nn (fun hu=>k41 p11 p12 hu)
   let p14:=fun hu=>k273 p13 hu
   let p15:=fun hu=>k104 hu a3
   let p16:=nn (fun hu=>k404 p14 hu a1 a2 p15)
   let p17:=fun hu=>k295 p16 hu
   let p18:=nn (fun hu=>k50 p10 p17 hu)
   let p19:=fun hu=>k128 hu p18
   let p20:=nn (fun hu=>k10 hu p9 p19)
   let p21:=fun hu=>k144 hu a3
   let p22:=fun hu=>k142 hu p8
   let p23:=nn (fun hu=>k12 p21 p22 hu)
   let p24:=fun hu=>k149 p23 hu
   let p25:=nn (fun hu=>k53 hu a1 p24)
   k129 p20 p25
  have k424:c 44 ≠ 1 → c 23 ≠ 2 → c 32 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k419 hu a2)
   let p1:=fun hu=>k170 hu p0
   let p2:=fun hu=>k405 hu a0 a1 a2
   let p3:=nn (fun hu=>k20 p1 hu p2)
   let p4:=fun hu=>k124 hu p3
   let p5:=fun hu=>k82 hu p3
   let p6:=fun hu=>k218 hu a2
   let p7:=fun hu=>k421 hu p5 a1 p6
   let p8:=fun hu=>k423 hu a0 a1 a2
   let p9:=nn (fun hu=>k5 p7 p8 hu)
   let p10:=fun hu=>k237 hu a2
   let p11:=nn (fun hu=>k420 p9 hu p5 p10)
   let p12:=fun hu=>k122 hu p11
   let p13:=nn (fun hu=>k10 hu p4 p12)
   let p14:=fun hu=>k129 p13 hu
   let p15:=fun hu=>k259 a2 hu
   let p16:=fun hu=>k95 p9 hu
   let p17:=nn (fun hu=>k41 p15 hu p16)
   let p18:=fun hu=>k272 p17 hu
   let p19:=fun hu=>k104 hu a2
   let p20:=nn (fun hu=>k404 hu p18 a0 a1 p19)
   let p21:=fun hu=>k299 p20 hu
   k53 p14 a0 p21
  have k425:c 23 ≠ 2 → c 32 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k419 hu a1)
   let p1:=fun hu=>k170 hu p0
   let p2:=nn (fun hu=>k424 hu a0 a1)
   let p3:=fun hu=>k400 p2 a0 hu a1
   let p4:=nn (fun hu=>k20 p1 hu p3)
   let p5:=fun hu=>k82 hu p4
   let p6:=fun hu=>k218 hu a1
   let p7:=fun hu=>k421 hu p5 a0 p6
   let p8:=fun hu=>k144 hu a1
   let p9:=fun hu=>k148 hu p2
   let p10:=nn (fun hu=>k12 p8 p9 hu)
   let p11:=fun hu=>k143 p10 hu
   let p12:=fun hu=>k237 hu a1
   let p13:=fun hu=>k420 hu p11 p5 p12
   let p14:=nn (fun hu=>k5 p7 hu p13)
   let p15:=fun hu=>k88 p14 hu
   let p16:=nn (fun hu=>k29 hu p15 a0)
   let p17:=fun hu=>k221 p16 hu
   let p18:=fun hu=>k298 hu p2
   let p19:=fun hu=>k259 a1 hu
   let p20:=fun hu=>k94 p14 hu
   let p21:=nn (fun hu=>k41 p19 p20 hu)
   let p22:=fun hu=>k273 p21 hu
   k47 p17 p18 p22
  have k426:c 44 = 2 → c 11 ≠ 2 → c 32 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k419 hu a2)
   let p1:=fun hu=>k170 hu p0
   let p2:=fun hu=>k144 hu a2
   let p3:=fun hu=>k149 hu a0
   let p4:=nn (fun hu=>k12 p2 hu p3)
   let p5:=fun hu=>k142 p4 hu
   let p6:=nn (fun hu=>k16 hu p5 a1)
   let p7:=fun hu=>k120 hu p6
   let p8:=fun hu=>k131 hu a0
   let p9:=nn (fun hu=>k10 p7 hu p8)
   let p10:=fun hu=>k124 p9 hu
   let p11:=fun hu=>k78 hu p6
   let p12:=fun hu=>k218 hu a2
   let p13:=nn (fun hu=>k425 hu a2)
   let p14:=fun hu=>k217 hu p13
   let p15:=nn (fun hu=>k28 p12 hu p14)
   let p16:=fun hu=>k85 hu p15
   let p17:=nn (fun hu=>k3 p11 p16 hu)
   let p18:=fun hu=>k83 p17 hu
   k20 p1 p10 p18
  have k427:c 11 ≠ 2 → c 32 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k104 hu a1
   let p1:=nn (fun hu=>k425 hu a1)
   let p2:=fun hu=>k103 hu p1
   let p3:=nn (fun hu=>k8 p0 hu p2)
   let p4:=fun hu=>k108 p3 hu
   let p5:=fun hu=>k426 hu a0 a1
   let p6:=nn (fun hu=>k53 hu p4 p5)
   let p7:=fun hu=>k129 hu p6
   let p8:=fun hu=>k265 a1 hu
   let p9:=fun hu=>k297 hu p6
   let p10:=fun hu=>k223 p1 hu
   let p11:=nn (fun hu=>k47 p9 hu p10)
   let p12:=fun hu=>k295 p11 hu
   let p13:=nn (fun hu=>k50 p8 p12 hu)
   let p14:=fun hu=>k128 hu p13
   let p15:=nn (fun hu=>k10 p7 hu p14)
   let p16:=fun hu=>k121 p15 hu
   let p17:=nn (fun hu=>k16 hu p16 a0)
   let p18:=fun hu=>k78 hu p17
   let p19:=fun hu=>k218 hu a1
   let p20:=fun hu=>k217 hu p1
   let p21:=nn (fun hu=>k28 p19 hu p20)
   let p22:=fun hu=>k85 hu p21
   let p23:=nn (fun hu=>k419 hu a1)
   let p24:=fun hu=>k170 hu p23
   let p25:=fun hu=>k124 p15 hu
   let p26:=nn (fun hu=>k20 p24 p25 hu)
   let p27:=fun hu=>k83 hu p26
   k3 p18 p22 p27
  have k428:c 32 = 0 → False :=fun a0=>
   let p0:=fun hu=>k218 hu a0
   let p1:=nn (fun hu=>k425 hu a0)
   let p2:=fun hu=>k217 hu p1
   let p3:=nn (fun hu=>k28 p0 hu p2)
   let p4:=fun hu=>k85 hu p3
   let p5:=nn (fun hu=>k427 hu a0)
   let p6:=fun hu=>k17 hu p5
   let p7:=fun hu=>k161 p5 hu
   let p8:=fun hu=>k349 hu p4 p6 p7
   let p9:=fun hu=>k237 hu a0
   let p10:=nn (fun hu=>k34 p9 hu p7)
   let p11:=fun hu=>k91 hu p10
   let p12:=fun hu=>k89 hu p1
   k5 p8 p11 p12
  have k429:c 34 = 1 → c 8 ≠ 1 → c 36 ≠ 0 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k71 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a3)
   let p2:=fun hu=>k64 p1 hu
   let p3:=fun hu=>k278 a0 hu
   let p4:=nn (fun hu=>k45 a2 p3 hu)
   let p5:=fun hu=>k137 hu p4
   k11 p2 a1 p5
  have k430:c 40 = 1 → c 25 = 0 → c 34 ≠ 2 → c 17 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k153 hu a1
   let p1:=fun hu=>k139 hu a0
   let p2:=fun hu=>k232 a1 hu
   let p3:=fun hu=>k429 hu p1 p2 a4
   let p4:=nn (fun hu=>k42 hu p3 a2)
   let p5:=fun hu=>k183 hu p4
   let p6:=nn (fun hu=>k23 p5 hu a3)
   let p7:=fun hu=>k151 hu p6
   let p8:=fun hu=>k274 p4 hu
   let p9:=fun hu=>k290 hu a0
   let p10:=nn (fun hu=>k44 p8 p9 hu)
   let p11:=fun hu=>k158 hu p10
   k13 p0 p7 p11
  have k431:c 34 = 0 → c 8 ≠ 0 → c 10 ≠ 0 → c 17 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k70 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a4)
   let p2:=fun hu=>k65 p1 hu
   let p3:=nn (fun hu=>k11 a1 p2 hu)
   let p4:=fun hu=>k183 hu a0
   let p5:=nn (fun hu=>k23 p4 hu a3)
   let p6:=fun hu=>k151 hu p5
   let p7:=nn (fun hu=>k13 a2 p6 hu)
   k134 p3 p7
  have k432:c 25 = 0 → c 34 ≠ 2 → c 17 ≠ 2 → c 32 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k69 hu a3
   let p1:=fun hu=>k430 hu a0 a1 a2 p0
   let p2:=fun hu=>k264 a3 hu
   let p3:=nn (fun hu=>k49 hu p1 p2)
   let p4:=fun hu=>k138 hu p3
   let p5:=fun hu=>k153 hu a0
   let p6:=fun hu=>k431 hu p4 p5 a2 p0
   let p7:=nn (fun hu=>k42 p6 hu a1)
   let p8:=fun hu=>k275 p7 hu
   let p9:=fun hu=>k365 hu p2 p5 p8
   let p10:=fun hu=>k232 a0 hu
   k429 p7 p9 p10 p0
  have k433:c 34 = 1 → c 10 ≠ 1 → c 17 ≠ 2 → c 32 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k71 hu a0
   let p1:=fun hu=>k69 hu a3
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k64 p2 hu
   let p4:=fun hu=>k264 a3 hu
   let p5:=fun hu=>k184 hu a0
   let p6:=nn (fun hu=>k23 hu p5 a2)
   let p7:=fun hu=>k150 hu p6
   let p8:=fun hu=>k275 a0 hu
   let p9:=fun hu=>k365 hu p4 p7 p8
   let p10:=nn (fun hu=>k11 p3 p9 hu)
   let p11:=nn (fun hu=>k13 p7 a1 hu)
   k134 p10 p11
  have k434:c 34 ≠ 2 → c 39 = 2 → c 32 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k333 hu
   let p2:=fun hu=>k301 a1 hu
   let p3:=nn (fun hu=>k58 hu p1 p2)
   let p4:=fun hu=>k320 p3 hu
   let p5:=fun hu=>k324 hu
   let p6:=fun hu=>k100 hu a1
   let p7:=nn (fun hu=>k7 hu p5 p6)
   let p8:=fun hu=>k97 p7 hu
   let p9:=fun hu=>k323 hu
   let p10:=fun hu=>k305 a1 hu
   let p11:=nn (fun hu=>k60 p9 hu p10)
   let p12:=fun hu=>k248 hu p11
   let p13:=nn (fun hu=>k37 p8 p12 hu)
   let p14:=fun hu=>k411 hu p13
   let p15:=nn (fun hu=>k61 p4 hu p14)
   let p16:=fun hu=>k186 hu p15
   let p17:=nn (fun hu=>k24 p0 p16 hu)
   let p18:=fun hu=>k182 hu p17
   let p19:=fun hu=>k432 hu a0 p18 a2
   let p20:=fun hu=>k236 hu a1
   let p21:=nn (fun hu=>k32 p19 hu p20)
   let p22:=fun hu=>k154 hu p21
   let p23:=fun hu=>k433 hu p22 p18 a2
   let p24:=nn (fun hu=>k42 hu p23 a0)
   let p25:=fun hu=>k274 p24 hu
   let p26:=fun hu=>k70 hu p24
   let p27:=fun hu=>k69 hu a2
   let p28:=nn (fun hu=>k2 p26 hu p27)
   let p29:=fun hu=>k65 p28 hu
   let p30:=fun hu=>k277 p24 hu
   let p31:=fun hu=>k233 p21 hu
   let p32:=nn (fun hu=>k45 p30 p31 hu)
   let p33:=fun hu=>k137 hu p32
   let p34:=nn (fun hu=>k11 hu p29 p33)
   let p35:=fun hu=>k138 p34 hu
   let p36:=fun hu=>k264 a2 hu
   let p37:=nn (fun hu=>k49 p35 hu p36)
   let p38:=fun hu=>k290 hu p37
   let p39:=fun hu=>k132 p34 hu
   let p40:=nn (fun hu=>k13 p39 p22 hu)
   let p41:=fun hu=>k158 p40 hu
   k44 p25 p38 p41
  have k435:c 50 = 1 → c 32 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k257 hu a0
   let p1:=fun hu=>k302 hu a0
   let p2:=nn (fun hu=>k393 hu p1)
   let p3:=nn (fun hu=>k434 hu p2 a1)
   let p4:=fun hu=>k252 hu p3
   let p5:=nn (fun hu=>k38 hu p0 p4)
   let p6:=fun hu=>k253 p5 hu
   let p7:=fun hu=>k270 a1 hu
   let p8:=nn (fun hu=>k54 p6 hu p7)
   let p9:=fun hu=>k313 hu p8
   let p10:=fun hu=>k282 p3 hu
   let p11:=nn (fun hu=>k51 hu p9 p10)
   let p12:=fun hu=>k309 hu p11
   let p13:=fun hu=>k264 a1 hu
   let p14:=nn (fun hu=>k49 p12 hu p13)
   let p15:=fun hu=>k290 hu p14
   let p16:=fun hu=>k276 p3 hu
   let p17:=nn (fun hu=>k44 hu p15 p16)
   let p18:=fun hu=>k156 hu p17
   let p19:=fun hu=>k206 hu a0
   let p20:=fun hu=>k204 hu p3
   let p21:=nn (fun hu=>k26 hu p19 p20)
   let p22:=fun hu=>k200 p21 hu
   let p23:=fun hu=>k236 hu p2
   let p24:=nn (fun hu=>k32 p22 hu p23)
   let p25:=fun hu=>k154 hu p24
   let p26:=fun hu=>k233 p24 hu
   let p27:=fun hu=>k279 p3 hu
   let p28:=nn (fun hu=>k45 hu p26 p27)
   let p29:=fun hu=>k135 hu p28
   let p30:=fun hu=>k139 hu p14
   let p31:=nn (fun hu=>k11 p29 p30 hu)
   let p32:=fun hu=>k134 p31 hu
   k13 p18 p25 p32
  have k436:c 34 = 2 → c 35 ≠ 1 → c 32 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k276 a0 hu
   let p1:=nn (fun hu=>k44 hu a1 p0)
   let p2:=fun hu=>k289 p1 hu
   let p3:=fun hu=>k264 a2 hu
   let p4:=nn (fun hu=>k49 p2 hu p3)
   let p5:=fun hu=>k310 p4 hu
   let p6:=fun hu=>k282 a0 hu
   let p7:=nn (fun hu=>k51 hu p5 p6)
   let p8:=fun hu=>k312 p7 hu
   let p9:=fun hu=>k270 a2 hu
   let p10:=nn (fun hu=>k54 p8 hu p9)
   let p11:=fun hu=>k252 hu a0
   let p12:=fun hu=>k435 hu a2
   let p13:=nn (fun hu=>k413 a0 p12 p8 hu)
   let p14:=fun hu=>k191 hu p13
   k398 p10 p11 p14 p12
  have k437:c 10 = 1 → c 8 ≠ 1 → c 32 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=fun hu=>k436 hu p0 a2
   let p2:=fun hu=>k434 p1 hu a2
   let p3:=nn (fun hu=>k393 p2 hu)
   let p4:=fun hu=>k307 p3 hu
   let p5:=fun hu=>k368 hu
   let p6:=nn (fun hu=>k63 hu p4 p5)
   let p7:=fun hu=>k286 hu p6
   let p8:=nn (fun hu=>k42 p7 hu p1)
   let p9:=fun hu=>k251 hu p8
   let p10:=fun hu=>k203 hu p8
   let p11:=fun hu=>k69 hu a2
   let p12:=nn (fun hu=>k429 p8 a1 hu p11)
   let p13:=fun hu=>k232 hu p12
   let p14:=fun hu=>k154 a0 hu
   let p15:=nn (fun hu=>k32 p13 p14 hu)
   let p16:=fun hu=>k202 hu p15
   let p17:=nn (fun hu=>k26 hu p10 p16)
   let p18:=fun hu=>k205 p17 hu
   let p19:=fun hu=>k435 hu a2
   let p20:=nn (fun hu=>k59 p18 p19 hu)
   let p21:=fun hu=>k258 hu p20
   let p22:=nn (fun hu=>k38 hu p9 p21)
   let p23:=fun hu=>k197 hu p6
   let p24:=fun hu=>k398 hu p21 p23 p19
   let p25:=fun hu=>k270 a2 hu
   let p26:=nn (fun hu=>k54 hu p24 p25)
   k253 p22 p26
  have k438:c 10 = 2 → c 8 ≠ 1 → c 32 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k15 hu a0
   let p1:=fun hu=>k152 a0 hu
   let p2:=fun hu=>k433 hu p0 p1 a2
   let p3:=fun hu=>k134 hu a0
   let p4:=nn (fun hu=>k11 hu a1 p3)
   let p5:=fun hu=>k138 p4 hu
   let p6:=fun hu=>k264 a2 hu
   let p7:=nn (fun hu=>k49 p5 hu p6)
   let p8:=fun hu=>k290 hu p7
   let p9:=fun hu=>k436 hu p8 a2
   let p10:=nn (fun hu=>k42 hu p2 p9)
   let p11:=fun hu=>k158 a0 hu
   let p12:=nn (fun hu=>k44 hu p8 p11)
   k274 p10 p12
  have k439:c 34 ≠ 2 → c 25 ≠ 0 → c 32 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k434 a0 hu a2
   let p1:=nn (fun hu=>k393 p0 hu)
   let p2:=fun hu=>k307 p1 hu
   let p3:=fun hu=>k368 hu
   let p4:=nn (fun hu=>k63 hu p2 p3)
   let p5:=fun hu=>k286 hu p4
   let p6:=nn (fun hu=>k42 p5 hu a0)
   let p7:=fun hu=>k251 hu p6
   let p8:=fun hu=>k203 hu p6
   let p9:=fun hu=>k235 hu p1
   let p10:=nn (fun hu=>k32 a1 p9 hu)
   let p11:=fun hu=>k202 hu p10
   let p12:=nn (fun hu=>k26 hu p8 p11)
   let p13:=fun hu=>k205 p12 hu
   let p14:=fun hu=>k435 hu a2
   let p15:=nn (fun hu=>k59 p13 p14 hu)
   let p16:=fun hu=>k258 hu p15
   let p17:=nn (fun hu=>k38 hu p7 p16)
   let p18:=fun hu=>k197 hu p4
   let p19:=fun hu=>k398 hu p16 p18 p14
   let p20:=fun hu=>k270 a2 hu
   let p21:=nn (fun hu=>k54 hu p19 p20)
   k253 p17 p21
  have k440:c 10 = 0 → c 32 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=nn (fun hu=>k439 hu p0 a1)
   let p2:=nn (fun hu=>k436 p1 hu a1)
   let p3:=fun hu=>k132 hu a0
   let p4:=fun hu=>k43 hu p1
   let p5:=fun hu=>k397 hu p3 p0 p4
   let p6:=fun hu=>k264 a1 hu
   let p7:=nn (fun hu=>k49 p5 hu p6)
   k290 p2 p7
  have k441:c 35 = 1 → c 32 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=fun hu=>k264 a1 hu
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k138 hu p2
   let p4:=fun hu=>k275 hu a0
   let p5:=nn (fun hu=>k397 p2 p3 hu p4)
   let p6:=fun hu=>k232 p5 hu
   let p7:=fun hu=>k440 hu a1
   let p8:=fun hu=>k157 hu a0
   let p9:=nn (fun hu=>k13 p7 p8 hu)
   let p10:=nn (fun hu=>k438 p9 hu a1)
   let p11:=fun hu=>k136 p10 hu
   let p12:=fun hu=>k152 p9 hu
   let p13:=nn (fun hu=>k432 p5 hu p12 a1)
   let p14:=fun hu=>k279 p13 hu
   k45 p6 p11 p14
  have k442:c 32 = 2 → False :=fun a0=>
   let p0:=fun hu=>k440 hu a0
   let p1:=fun hu=>k264 a0 hu
   let p2:=fun hu=>k441 hu a0
   let p3:=fun hu=>k365 hu p1 p0 p2
   let p4:=fun hu=>k437 hu p3 a0
   let p5:=fun hu=>k438 hu p3 a0
   k13 p0 p4 p5
  have k443:c 32 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k428 hu
   let p1:=fun hu=>k442 hu
   k39 p0 a0 p1
  have k444:c 0 = 1 → False :=fun a0=>
   let p0:=fun hu=>k68 a0 hu
   k443 p0
  have k445:c 40 = 1 → False :=fun a0=>
   let p0:=fun hu=>k263 hu a0
   k443 p0
  have k446:c 45 = 1 → False :=fun a0=>
   let p0:=fun hu=>k269 hu a0
   k443 p0
  have k447:c 48 = 1 → False :=fun a0=>
   let p0:=fun hu=>k171 hu a0
   let p1:=fun hu=>k391 hu p0
   k443 p1
  have k448:c 34 = 0 → c 10 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k274 a0 hu
   let p1:=nn (fun hu=>k44 p0 a2 hu)
   let p2:=fun hu=>k291 p1 hu
   let p3:=fun hu=>k365 hu p2 a1 a2
   let p4:=fun hu=>k70 hu a0
   let p5:=fun hu=>k444 hu
   let p6:=nn (fun hu=>k2 p4 p5 hu)
   let p7:=fun hu=>k66 p6 hu
   let p8:=nn (fun hu=>k11 hu p3 p7)
   let p9:=fun hu=>k445 hu
   let p10:=nn (fun hu=>k49 hu p9 p2)
   k138 p8 p10
  have k449:c 40 ≠ 2 → c 10 ≠ 0 → c 34 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k448 hu a1 a3
   let p1:=nn (fun hu=>k42 p0 hu a2)
   let p2:=fun hu=>k365 hu a0 a1 a3
   let p3:=fun hu=>k445 hu
   let p4:=nn (fun hu=>k49 hu p3 a0)
   let p5:=fun hu=>k138 hu p4
   let p6:=nn (fun hu=>k11 p5 p2 hu)
   let p7:=fun hu=>k66 hu p6
   let p8:=nn (fun hu=>k429 p1 p2 hu p7)
   let p9:=fun hu=>k232 hu p8
   let p10:=fun hu=>k134 p6 hu
   let p11:=nn (fun hu=>k13 a1 hu p10)
   let p12:=fun hu=>k154 p11 hu
   let p13:=nn (fun hu=>k32 p9 p12 hu)
   let p14:=fun hu=>k236 p13 hu
   let p15:=nn (fun hu=>k393 p14 hu)
   let p16:=fun hu=>k446 hu
   let p17:=fun hu=>k309 p4 hu
   let p18:=fun hu=>k281 p1 hu
   let p19:=nn (fun hu=>k51 p17 p18 hu)
   let p20:=fun hu=>k314 p19 hu
   let p21:=nn (fun hu=>k54 hu p16 p20)
   let p22:=fun hu=>k253 hu p21
   let p23:=nn (fun hu=>k366 p1 p16 p22 hu p12)
   let p24:=fun hu=>k205 p23 hu
   let p25:=fun hu=>k442 hu
   let p26:=fun hu=>k184 hu p1
   let p27:=fun hu=>k362 p25 hu p12 p26 a2
   let p28:=nn (fun hu=>k59 p24 hu p27)
   k302 p15 p28
  have k450:c 10 ≠ 0 → c 34 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k448 hu a0 a2
   let p1:=nn (fun hu=>k42 p0 hu a1)
   let p2:=fun hu=>k281 p1 hu
   let p3:=nn (fun hu=>k449 hu a0 a1 a2)
   let p4:=fun hu=>k311 p3 hu
   let p5:=nn (fun hu=>k51 hu p2 p4)
   let p6:=fun hu=>k312 p5 hu
   let p7:=fun hu=>k446 hu
   let p8:=nn (fun hu=>k54 p6 p7 hu)
   let p9:=fun hu=>k251 hu p1
   let p10:=fun hu=>k255 hu p8
   let p11:=nn (fun hu=>k38 hu p9 p10)
   let p12:=fun hu=>k256 p11 hu
   let p13:=fun hu=>k287 p1 hu
   let p14:=fun hu=>k368 hu
   let p15:=nn (fun hu=>k63 hu p13 p14)
   let p16:=fun hu=>k197 hu p15
   let p17:=fun hu=>k190 hu p8
   let p18:=nn (fun hu=>k25 p16 hu p17)
   let p19:=fun hu=>k195 p18 hu
   let p20:=nn (fun hu=>k59 p12 p19 hu)
   let p21:=fun hu=>k207 hu p20
   let p22:=fun hu=>k184 hu p1
   let p23:=nn (fun hu=>k345 p8 p21 hu p22 a1)
   let p24:=fun hu=>k303 hu p20
   let p25:=nn (fun hu=>k393 p24 hu)
   k235 p23 p25
  have k451:c 39 = 2 → c 52 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k301 a0 hu
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k320 p2 hu
   let p4:=nn (fun hu=>k61 p3 a1 hu)
   let p5:=fun hu=>k324 hu
   let p6:=fun hu=>k100 hu a0
   let p7:=nn (fun hu=>k7 hu p5 p6)
   let p8:=fun hu=>k97 p7 hu
   let p9:=fun hu=>k323 hu
   let p10:=fun hu=>k305 a0 hu
   let p11:=nn (fun hu=>k60 p9 hu p10)
   let p12:=fun hu=>k248 hu p11
   let p13:=nn (fun hu=>k37 p8 p12 hu)
   k411 p4 p13
  have k452:c 10 = 0 → c 35 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k445 hu
   let p1:=fun hu=>k156 a0 hu
   let p2:=nn (fun hu=>k44 p1 a1 hu)
   let p3:=fun hu=>k291 p2 hu
   let p4:=nn (fun hu=>k49 hu p0 p3)
   let p5:=fun hu=>k132 hu a0
   let p6:=fun hu=>k153 a0 hu
   let p7:=nn (fun hu=>k397 p4 p5 p6 hu)
   let p8:=fun hu=>k446 hu
   let p9:=fun hu=>k309 p4 hu
   let p10:=fun hu=>k281 p7 hu
   let p11:=nn (fun hu=>k51 p9 p10 hu)
   let p12:=fun hu=>k314 p11 hu
   let p13:=nn (fun hu=>k54 hu p8 p12)
   let p14:=fun hu=>k253 hu p13
   let p15:=fun hu=>k287 p7 hu
   let p16:=fun hu=>k368 hu
   let p17:=nn (fun hu=>k63 hu p15 p16)
   let p18:=fun hu=>k306 hu p17
   let p19:=fun hu=>k322 hu
   let p20:=fun hu=>k150 a0 hu
   let p21:=fun hu=>k184 hu p7
   let p22:=nn (fun hu=>k23 p20 p21 hu)
   let p23:=fun hu=>k182 p22 hu
   let p24:=nn (fun hu=>k24 p19 hu p23)
   let p25:=fun hu=>k186 p24 hu
   let p26:=fun hu=>k451 hu p25
   let p27:=nn (fun hu=>k48 p18 hu p26)
   let p28:=fun hu=>k235 hu p27
   let p29:=nn (fun hu=>k366 p7 p8 p14 hu p28)
   let p30:=fun hu=>k302 p27 hu
   let p31:=fun hu=>k251 hu p7
   let p32:=nn (fun hu=>k38 p14 p31 hu)
   let p33:=fun hu=>k258 p32 hu
   let p34:=nn (fun hu=>k59 hu p30 p33)
   k205 p29 p34
  have k453:c 10 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k444 hu
   let p1:=nn (fun hu=>k450 a0 hu a1)
   let p2:=fun hu=>k72 hu p1
   let p3:=nn (fun hu=>k2 hu p0 p2)
   let p4:=fun hu=>k64 p3 hu
   let p5:=fun hu=>k276 p1 hu
   let p6:=nn (fun hu=>k44 hu a1 p5)
   let p7:=fun hu=>k289 p6 hu
   let p8:=fun hu=>k445 hu
   let p9:=nn (fun hu=>k49 p7 p8 hu)
   let p10:=fun hu=>k140 hu p9
   let p11:=nn (fun hu=>k11 p4 hu p10)
   let p12:=fun hu=>k136 p11 hu
   let p13:=fun hu=>k279 p1 hu
   let p14:=nn (fun hu=>k45 hu p12 p13)
   let p15:=fun hu=>k232 hu p14
   let p16:=fun hu=>k133 p11 hu
   let p17:=nn (fun hu=>k13 a0 p16 hu)
   let p18:=fun hu=>k155 p17 hu
   let p19:=nn (fun hu=>k32 p15 hu p18)
   let p20:=fun hu=>k235 p19 hu
   let p21:=nn (fun hu=>k393 hu p20)
   let p22:=fun hu=>k43 hu p1
   let p23:=nn (fun hu=>k396 p21 hu p13 p15 p22)
   let p24:=fun hu=>k257 hu p23
   let p25:=fun hu=>k252 hu p1
   let p26:=nn (fun hu=>k38 hu p24 p25)
   let p27:=fun hu=>k253 p26 hu
   let p28:=fun hu=>k446 hu
   let p29:=fun hu=>k447 hu
   let p30:=fun hu=>k285 p1 hu
   let p31:=nn (fun hu=>k57 hu p29 p30)
   let p32:=fun hu=>k191 hu p31
   let p33:=fun hu=>k195 hu p23
   let p34:=nn (fun hu=>k25 p32 p33 hu)
   let p35:=fun hu=>k190 p34 hu
   k54 p27 p28 p35
  have k454:c 10 = 1 → False :=fun a0=>
   let p0:=fun hu=>k14 hu a0
   let p1:=fun hu=>k157 a0 hu
   k453 p0 p1
  have k455:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=fun hu=>k452 hu p0
   k453 p1 p0
  have k456:c 50 = 1 → c 34 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k447 hu
   let p1:=fun hu=>k285 a1 hu
   let p2:=nn (fun hu=>k57 hu p0 p1)
   let p3:=fun hu=>k191 hu p2
   let p4:=fun hu=>k195 hu a0
   let p5:=nn (fun hu=>k25 p3 p4 hu)
   let p6:=fun hu=>k257 hu a0
   let p7:=fun hu=>k252 hu a1
   let p8:=nn (fun hu=>k38 hu p6 p7)
   let p9:=fun hu=>k253 p8 hu
   let p10:=fun hu=>k446 hu
   let p11:=nn (fun hu=>k54 p9 p10 hu)
   k190 p5 p11
  have k457:c 34 = 2 → c 39 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k444 hu
   let p1:=fun hu=>k72 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k64 p2 hu
   let p4:=fun hu=>k204 hu a0
   let p5:=fun hu=>k456 hu a0
   let p6:=nn (fun hu=>k385 a1 p4 p5 hu)
   let p7:=fun hu=>k232 p6 hu
   let p8:=fun hu=>k279 a0 hu
   let p9:=nn (fun hu=>k45 p7 hu p8)
   let p10:=fun hu=>k136 hu p9
   let p11:=fun hu=>k153 hu p6
   let p12:=fun hu=>k454 hu
   let p13:=nn (fun hu=>k13 p11 p12 hu)
   let p14:=fun hu=>k134 hu p13
   k11 p3 p10 p14
  have k458:c 39 = 2 → False :=fun a0=>
   let p0:=fun hu=>k455 hu
   let p1:=fun hu=>k457 hu a0
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k250 hu p2
   let p4:=fun hu=>k286 p2 hu
   let p5:=fun hu=>k308 a0 hu
   let p6:=nn (fun hu=>k63 p4 hu p5)
   let p7:=fun hu=>k198 hu p6
   let p8:=fun hu=>k283 p2 hu
   let p9:=fun hu=>k447 hu
   let p10:=nn (fun hu=>k57 p8 p9 hu)
   let p11:=fun hu=>k193 hu p10
   let p12:=nn (fun hu=>k25 hu p7 p11)
   let p13:=fun hu=>k194 p12 hu
   let p14:=fun hu=>k303 a0 hu
   let p15:=nn (fun hu=>k59 p13 hu p14)
   let p16:=fun hu=>k257 hu p15
   let p17:=fun hu=>k188 p12 hu
   let p18:=fun hu=>k446 hu
   let p19:=nn (fun hu=>k54 p17 p18 hu)
   let p20:=fun hu=>k255 hu p19
   k38 p3 p16 p20
  have k459:c 25 = 1 → False :=fun a0=>
   let p0:=fun hu=>k235 a0 hu
   let p1:=nn (fun hu=>k393 hu p0)
   k458 p1
  have k460:c 54 = 1 → False :=fun a0=>
   let p0:=fun hu=>k307 hu a0
   let p1:=nn (fun hu=>k393 hu p0)
   k458 p1
  have k461:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k187 a0 hu
   let p1:=nn (fun hu=>k399 p0 hu)
   k458 p1
  have k462:c 54 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k460 hu
   let p1:=fun hu=>k368 hu
   k63 a0 p0 p1
  have k463:c 18 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k461 hu
   k24 p0 a0 p1
  have k464:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k286 a0 hu
   k462 p0
  have k465:c 17 = 1 → False :=fun a0=>
   let p0:=fun hu=>k181 a0 hu
   k463 p0
  have k466:c 34 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k464 hu
   let p1:=fun hu=>k455 hu
   k42 p0 p1 a0
  have k467:c 0 = 2 → False :=fun a0=>
   let p0:=fun hu=>k72 a0 hu
   k466 p0
  have k468:c 17 = 2 → False :=fun a0=>
   let p0:=fun hu=>k185 a0 hu
   k466 p0
  have k469:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k279 hu a0
   k466 p0
  have k470:c 0 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k444 hu
   let p1:=fun hu=>k467 hu
   k2 a0 p0 p1
  have k471:c 17 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k465 hu
   let p1:=fun hu=>k468 hu
   k23 a0 p0 p1
  have k472:c 8 = 0 → False :=fun a0=>
   let p0:=fun hu=>k64 hu a0
   k470 p0
  have k473:c 10 = 0 → False :=fun a0=>
   let p0:=fun hu=>k150 a0 hu
   k471 p0
  have k474:c 10 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k473 hu
   let p1:=fun hu=>k454 hu
   k13 p0 p1 a0
  have k475:c 8 = 2 → False :=fun a0=>
   let p0:=fun hu=>k134 a0 hu
   k474 p0
  have k476:c 25 = 2 → False :=fun a0=>
   let p0:=fun hu=>k155 hu a0
   k474 p0
  have k477:c 8 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k472 hu
   let p1:=fun hu=>k475 hu
   k11 p0 a0 p1
  have k478:c 25 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k459 hu
   let p1:=fun hu=>k476 hu
   k32 a0 p0 p1
  have k479:c 36 = 1 → False :=fun a0=>
   let p0:=fun hu=>k136 hu a0
   k477 p0
  have k480:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k232 hu a0
   k478 p0
  have k481:False :=
   let p0:=fun hu=>k480 hu
   let p1:=fun hu=>k479 hu
   let p2:=fun hu=>k469 hu
   k45 p0 p1 p2
  exact k481
