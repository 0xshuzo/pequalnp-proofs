import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27625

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

end PEqualNP.Outside.L_lib_27625

open PEqualNP.Outside.L_lib_27625 in
theorem PEqualNP.Outside.L_lib_27625 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 12), (0, 13), (0, 45), (0, 52), (1, 13), (1, 31), (1, 34), (2, 3), (2, 12), (2, 37), (2, 43), (3, 15), (3, 46), (4, 5), (4, 20), (4, 30), (4, 49), (5, 10), (5, 22), (5, 35), (6, 7), (6, 13), (6, 40), (7, 23), (7, 24), (7, 27), (8, 28), (8, 33), (8, 39), (8, 42), (9, 13), (9, 23), (9, 27), (10, 16), (10, 19), (10, 30), (11, 18), (11, 43), (11, 44), (12, 18), (13, 19), (13, 20), (13, 22), (13, 24), (13, 25), (13, 26), (13, 30), (13, 32), (13, 35), (14, 17), (14, 29), (14, 41), (14, 45), (15, 18), (15, 43), (16, 25), (16, 35), (16, 36), (17, 21), (17, 47), (17, 50), (18, 21), (18, 29), (18, 33), (18, 37), (18, 38), (18, 39), (18, 45), (18, 46), (18, 47), (18, 51), (19, 36), (20, 27), (21, 41), (22, 49), (23, 26), (23, 40), (24, 49), (25, 34), (26, 31), (27, 49), (28, 38), (28, 44), (28, 51), (29, 50), (31, 40), (31, 52), (32, 40), (32, 52), (33, 44), (34, 36), (34, 52), (36, 41), (37, 48), (38, 42), (39, 50), (41, 46), (42, 47), (42, 50), (43, 48), (44, 48), (48, 51)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 0) (col0 13) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 12), (0, 13), (0, 45), (0, 52), (1, 13), (1, 31), (1, 34), (2, 3), (2, 12), (2, 37), (2, 43), (3, 15), (3, 46), (4, 5), (4, 20), (4, 30), (4, 49), (5, 10), (5, 22), (5, 35), (6, 7), (6, 13), (6, 40), (7, 23), (7, 24), (7, 27), (8, 28), (8, 33), (8, 39), (8, 42), (9, 13), (9, 23), (9, 27), (10, 16), (10, 19), (10, 30), (11, 18), (11, 43), (11, 44), (12, 18), (13, 19), (13, 20), (13, 22), (13, 24), (13, 25), (13, 26), (13, 30), (13, 32), (13, 35), (14, 17), (14, 29), (14, 41), (14, 45), (15, 18), (15, 43), (16, 25), (16, 35), (16, 36), (17, 21), (17, 47), (17, 50), (18, 21), (18, 29), (18, 33), (18, 37), (18, 38), (18, 39), (18, 45), (18, 46), (18, 47), (18, 51), (19, 36), (20, 27), (21, 41), (22, 49), (23, 26), (23, 40), (24, 49), (25, 34), (26, 31), (27, 49), (28, 38), (28, 44), (28, 51), (29, 50), (31, 40), (31, 52), (32, 40), (32, 52), (33, 44), (34, 36), (34, 52), (36, 41), (37, 48), (38, 42), (39, 50), (41, 46), (42, 47), (42, 50), (43, 48), (44, 48), (48, 51)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 13) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 0 = 0 := perm_left (col0 0) (col0 13)
  have cv0 : c 13 = 1 := perm_right (col0 0) (col0 13) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨e96, h⟩ := peel h
  have ⟨e97, h⟩ := peel h
  have ⟨e98, h⟩ := peel h
  have ⟨e99, h⟩ := peel h
  have ⟨e100, h⟩ := peel h
  have ⟨e101, h⟩ := peel h
  have e102 := (peel h).1
  have k0 : c 0 ≠ 0 → False := fun h => h cu0
  have k1 : c 13 ≠ 1 → False := fun h => h cv0
  have k2 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k3 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k4 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k5 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k6 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k7 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k8 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k9 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k10 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k11 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k12 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k13 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k14 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k15 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k16 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k17 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k18 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k20 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k21 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k22 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k23 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k24 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k25 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k26 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k27 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k28 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k29 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k30 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k31 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k32 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k33 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k34 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k35 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k36 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k37 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k38 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k39 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k40 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k41 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k42 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k43 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k44 : c 42 = 0 → c 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k45 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k46 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k47 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k48 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k49 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k50 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k51 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k52 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k53 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k54 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k55 : c 0 = 0 → c 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k56 : c 0 = 0 → c 12 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k57 : c 0 = 0 → c 45 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k58 : c 0 = 0 → c 52 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k59 : c 1 = 1 → c 13 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k60 : c 1 = 0 → c 31 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k61 : c 1 = 2 → c 31 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k62 : c 1 = 0 → c 34 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k63 : c 1 = 2 → c 34 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k64 : c 2 = 1 → c 3 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k65 : c 2 = 2 → c 3 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k66 : c 2 = 1 → c 12 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k67 : c 2 = 2 → c 12 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k68 : c 2 = 0 → c 37 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k69 : c 2 = 1 → c 37 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k70 : c 2 = 2 → c 37 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k71 : c 2 = 0 → c 43 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k72 : c 2 = 1 → c 43 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k73 : c 2 = 2 → c 43 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k74 : c 3 = 1 → c 15 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k75 : c 3 = 2 → c 15 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k76 : c 3 = 1 → c 46 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k77 : c 3 = 2 → c 46 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k78 : c 4 = 0 → c 5 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k79 : c 4 = 1 → c 5 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k80 : c 4 = 2 → c 5 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k81 : c 4 = 0 → c 20 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k82 : c 4 = 2 → c 20 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k83 : c 4 = 0 → c 30 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k84 : c 4 = 2 → c 30 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k85 : c 4 = 0 → c 49 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k86 : c 4 = 1 → c 49 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k87 : c 4 = 2 → c 49 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k88 : c 5 = 1 → c 10 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k89 : c 5 = 2 → c 10 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k90 : c 5 = 0 → c 22 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k91 : c 5 = 2 → c 22 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k92 : c 5 = 0 → c 35 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k93 : c 5 = 2 → c 35 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k94 : c 6 = 0 → c 7 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k95 : c 6 = 2 → c 7 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k96 : c 6 = 1 → c 13 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k97 : c 6 = 0 → c 40 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k98 : c 6 = 2 → c 40 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k99 : c 7 = 0 → c 23 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k100 : c 7 = 1 → c 23 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k101 : c 7 = 2 → c 23 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k102 : c 7 = 0 → c 24 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k103 : c 7 = 2 → c 24 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k104 : c 7 = 0 → c 27 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k105 : c 7 = 1 → c 27 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k106 : c 7 = 2 → c 27 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k107 : c 8 = 0 → c 28 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k108 : c 8 = 1 → c 28 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k109 : c 8 = 2 → c 28 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k110 : c 8 = 0 → c 33 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k111 : c 8 = 1 → c 33 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k112 : c 8 = 2 → c 33 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k113 : c 8 = 1 → c 39 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k114 : c 8 = 2 → c 39 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k115 : c 8 = 0 → c 42 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k116 : c 8 = 1 → c 42 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k117 : c 8 = 2 → c 42 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k118 : c 9 = 1 → c 13 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k119 : c 9 = 0 → c 23 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k120 : c 9 = 2 → c 23 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k121 : c 9 = 0 → c 27 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k122 : c 9 = 2 → c 27 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k123 : c 10 = 0 → c 16 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k124 : c 10 = 1 → c 16 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k125 : c 10 = 2 → c 16 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k126 : c 10 = 0 → c 19 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k127 : c 10 = 0 → c 30 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k128 : c 10 = 2 → c 30 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k129 : c 11 = 0 → c 18 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k130 : c 11 = 1 → c 18 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k131 : c 11 = 2 → c 18 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k132 : c 11 = 1 → c 43 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k133 : c 11 = 2 → c 43 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k134 : c 11 = 0 → c 44 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k135 : c 11 = 1 → c 44 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k136 : c 11 = 2 → c 44 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k137 : c 12 = 1 → c 18 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k138 : c 12 = 2 → c 18 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k139 : c 13 = 1 → c 19 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k140 : c 13 = 1 → c 20 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k141 : c 13 = 1 → c 22 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k142 : c 13 = 1 → c 24 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k143 : c 13 = 1 → c 25 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k144 : c 13 = 1 → c 26 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k145 : c 13 = 1 → c 30 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k146 : c 13 = 1 → c 32 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k147 : c 13 = 1 → c 35 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k148 : c 14 = 0 → c 17 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k149 : c 14 = 1 → c 17 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k150 : c 14 = 2 → c 17 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k151 : c 14 = 0 → c 29 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k152 : c 14 = 1 → c 29 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k153 : c 14 = 2 → c 29 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k154 : c 14 = 1 → c 41 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k155 : c 14 = 2 → c 41 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k156 : c 14 = 1 → c 45 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k157 : c 14 = 2 → c 45 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k158 : c 15 = 0 → c 18 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k159 : c 15 = 1 → c 18 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k160 : c 15 = 2 → c 18 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k161 : c 15 = 0 → c 43 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k162 : c 15 = 1 → c 43 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k163 : c 15 = 2 → c 43 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k164 : c 16 = 0 → c 25 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k165 : c 16 = 2 → c 25 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k166 : c 16 = 0 → c 35 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k167 : c 16 = 2 → c 35 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k168 : c 16 = 1 → c 36 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k169 : c 16 = 2 → c 36 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k170 : c 17 = 0 → c 21 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k171 : c 17 = 1 → c 21 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k172 : c 17 = 2 → c 21 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k173 : c 17 = 1 → c 47 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k174 : c 17 = 2 → c 47 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k175 : c 17 = 0 → c 50 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k176 : c 17 = 1 → c 50 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k177 : c 17 = 2 → c 50 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k178 : c 18 = 0 → c 21 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k179 : c 18 = 1 → c 21 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k180 : c 18 = 2 → c 21 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k181 : c 18 = 0 → c 29 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k182 : c 18 = 1 → c 29 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k183 : c 18 = 2 → c 29 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k184 : c 18 = 0 → c 33 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k185 : c 18 = 1 → c 33 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k186 : c 18 = 2 → c 33 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k187 : c 18 = 0 → c 37 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k188 : c 18 = 1 → c 37 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k189 : c 18 = 2 → c 37 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k190 : c 18 = 0 → c 38 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k191 : c 18 = 1 → c 38 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k192 : c 18 = 2 → c 38 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k193 : c 18 = 0 → c 39 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k194 : c 18 = 1 → c 39 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k195 : c 18 = 2 → c 39 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k196 : c 18 = 1 → c 45 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k197 : c 18 = 2 → c 45 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k198 : c 18 = 0 → c 46 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k199 : c 18 = 0 → c 47 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k200 : c 18 = 1 → c 47 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k201 : c 18 = 2 → c 47 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k202 : c 18 = 0 → c 51 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k203 : c 18 = 1 → c 51 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k204 : c 18 = 2 → c 51 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k205 : c 19 = 2 → c 36 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k206 : c 20 = 0 → c 27 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k207 : c 20 = 2 → c 27 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k208 : c 21 = 1 → c 41 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k209 : c 21 = 2 → c 41 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k210 : c 22 = 0 → c 49 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k211 : c 22 = 2 → c 49 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k212 : c 23 = 0 → c 26 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k213 : c 23 = 2 → c 26 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k214 : c 23 = 1 → c 40 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k215 : c 23 = 2 → c 40 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k216 : c 24 = 0 → c 49 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k217 : c 24 = 2 → c 49 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k218 : c 25 = 0 → c 34 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k219 : c 25 = 2 → c 34 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k220 : c 26 = 0 → c 31 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k221 : c 26 = 2 → c 31 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k222 : c 27 = 0 → c 49 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k223 : c 27 = 1 → c 49 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k224 : c 27 = 2 → c 49 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k225 : c 28 = 0 → c 38 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k226 : c 28 = 1 → c 38 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k227 : c 28 = 2 → c 38 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k228 : c 28 = 0 → c 44 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k229 : c 28 = 1 → c 44 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k230 : c 28 = 2 → c 44 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k231 : c 28 = 0 → c 51 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k232 : c 28 = 1 → c 51 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k233 : c 28 = 2 → c 51 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k234 : c 29 = 1 → c 50 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k235 : c 29 = 2 → c 50 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k236 : c 31 = 0 → c 40 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k237 : c 31 = 1 → c 40 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k238 : c 31 = 2 → c 40 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k239 : c 31 = 1 → c 52 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k240 : c 31 = 2 → c 52 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k241 : c 32 = 0 → c 40 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k242 : c 32 = 2 → c 52 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k243 : c 33 = 1 → c 44 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k244 : c 33 = 2 → c 44 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k245 : c 34 = 1 → c 36 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k246 : c 34 = 2 → c 36 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k247 : c 34 = 1 → c 52 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k248 : c 34 = 2 → c 52 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k249 : c 36 = 0 → c 41 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k250 : c 37 = 1 → c 48 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k251 : c 37 = 2 → c 48 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k252 : c 38 = 1 → c 42 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k253 : c 38 = 2 → c 42 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k254 : c 39 = 0 → c 50 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k255 : c 39 = 1 → c 50 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k256 : c 39 = 2 → c 50 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k257 : c 41 = 1 → c 46 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k258 : c 41 = 2 → c 46 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k259 : c 42 = 0 → c 47 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k260 : c 42 = 1 → c 47 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k261 : c 42 = 2 → c 47 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k262 : c 42 = 0 → c 50 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k263 : c 42 = 1 → c 50 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k264 : c 42 = 2 → c 50 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k265 : c 43 = 0 → c 48 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k266 : c 43 = 1 → c 48 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k267 : c 43 = 2 → c 48 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k268 : c 44 = 0 → c 48 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k269 : c 44 = 1 → c 48 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k270 : c 44 = 2 → c 48 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k271 : c 48 = 0 → c 51 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k272 : c 48 = 1 → c 51 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k273 : c 48 = 2 → c 51 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k274:c 3 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k55 p0 a0
  have k275:c 12 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k56 p0 a0
  have k276:c 45 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k57 p0 a0
  have k277:c 52 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k58 p0 a0
  have k278:c 1 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k59 a0 p0
  have k279:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k96 a0 p0
  have k280:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k118 a0 p0
  have k281:c 19 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k139 p0 a0
  have k282:c 20 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k140 p0 a0
  have k283:c 22 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k141 p0 a0
  have k284:c 24 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k142 p0 a0
  have k285:c 25 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k143 p0 a0
  have k286:c 26 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k144 p0 a0
  have k287:c 30 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k145 p0 a0
  have k288:c 32 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k146 p0 a0
  have k289:c 35 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k147 p0 a0
  have k290:c 5 = 1 → c 10 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k79 hu a0
   let p1:=nn (fun hu=>k5 hu p0 a2)
   let p2:=fun hu=>k83 p1 hu
   let p3:=fun hu=>k287 hu
   let p4:=fun hu=>k88 a0 hu
   let p5:=nn (fun hu=>k11 a1 p4 hu)
   let p6:=fun hu=>k128 p5 hu
   k31 p2 p3 p6
  have k291:c 36 = 2 → c 49 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k289 hu
   let p1:=fun hu=>k283 hu
   let p2:=fun hu=>k211 hu a1
   let p3:=nn (fun hu=>k23 hu p1 p2)
   let p4:=fun hu=>k90 hu p3
   let p5:=fun hu=>k281 hu
   let p6:=fun hu=>k205 hu a0
   let p7:=nn (fun hu=>k20 hu p5 p6)
   let p8:=fun hu=>k126 hu p7
   let p9:=fun hu=>k87 hu a1
   let p10:=fun hu=>k290 hu p8 p9
   let p11:=nn (fun hu=>k6 p4 p10 hu)
   let p12:=fun hu=>k93 p11 hu
   let p13:=nn (fun hu=>k36 hu p0 p12)
   let p14:=fun hu=>k166 hu p13
   let p15:=fun hu=>k89 p11 hu
   let p16:=nn (fun hu=>k11 p8 hu p15)
   let p17:=fun hu=>k124 p16 hu
   let p18:=fun hu=>k169 hu a0
   k16 p14 p17 p18
  have k292:c 16 = 0 → c 49 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k211 hu a1
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k90 hu p2
   let p4:=fun hu=>k123 hu a0
   let p5:=fun hu=>k87 hu a1
   let p6:=fun hu=>k290 hu p4 p5
   let p7:=fun hu=>k166 a0 hu
   let p8:=fun hu=>k289 hu
   let p9:=nn (fun hu=>k36 p7 p8 hu)
   let p10:=fun hu=>k93 hu p9
   k6 p3 p6 p10
  have k293:c 18 = 0 → c 3 = 1 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k64 hu a1
   let p1:=fun hu=>k187 a0 hu
   let p2:=fun hu=>k250 hu a2
   let p3:=nn (fun hu=>k38 p1 p2 hu)
   let p4:=fun hu=>k70 hu p3
   let p5:=nn (fun hu=>k3 hu p0 p4)
   let p6:=fun hu=>k266 hu a2
   let p7:=fun hu=>k158 hu a0
   let p8:=fun hu=>k74 a1 hu
   let p9:=nn (fun hu=>k15 p7 p8 hu)
   let p10:=fun hu=>k163 p9 hu
   let p11:=nn (fun hu=>k45 hu p6 p10)
   k71 p5 p11
  have k294:c 36 = 1 → c 16 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k245 hu a0
   let p1:=nn (fun hu=>k35 hu p0 a2)
   let p2:=fun hu=>k218 hu p1
   let p3:=fun hu=>k285 hu
   let p4:=fun hu=>k168 hu a0
   let p5:=nn (fun hu=>k16 a1 p4 hu)
   let p6:=fun hu=>k165 p5 hu
   k26 p2 p3 p6
  have k295:c 46 = 2 → c 48 = 1 → c 41 ≠ 0 → c 29 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k274 hu
   let p1:=fun hu=>k77 hu a0
   let p2:=nn (fun hu=>k4 p0 hu p1)
   let p3:=fun hu=>k293 hu p2 a1
   let p4:=nn (fun hu=>k19 p3 hu a4)
   let p5:=fun hu=>k182 p4 hu
   let p6:=nn (fun hu=>k30 hu p5 a3)
   let p7:=fun hu=>k151 hu p6
   let p8:=fun hu=>k258 hu a0
   let p9:=nn (fun hu=>k42 a2 hu p8)
   let p10:=fun hu=>k154 hu p9
   let p11:=fun hu=>k276 hu
   let p12:=fun hu=>k196 p4 hu
   let p13:=nn (fun hu=>k47 p11 p12 hu)
   let p14:=fun hu=>k157 hu p13
   k14 p7 p10 p14
  have k296:c 18 = 1 → c 41 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=fun hu=>k235 hu a2
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k151 hu p2
   let p4:=fun hu=>k276 hu
   let p5:=fun hu=>k196 a0 hu
   let p6:=nn (fun hu=>k47 p4 p5 hu)
   let p7:=fun hu=>k157 hu p6
   let p8:=nn (fun hu=>k14 p3 hu p7)
   let p9:=fun hu=>k149 p8 hu
   let p10:=fun hu=>k177 hu a2
   let p11:=nn (fun hu=>k17 hu p9 p10)
   let p12:=fun hu=>k170 p11 hu
   let p13:=fun hu=>k179 a0 hu
   let p14:=fun hu=>k154 p8 hu
   let p15:=nn (fun hu=>k42 a1 p14 hu)
   let p16:=fun hu=>k209 hu p15
   k22 p12 p13 p16
  have k297:c 41 = 2 → c 14 ≠ 1 → c 21 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k155 hu a0
   let p1:=nn (fun hu=>k14 hu a1 p0)
   let p2:=fun hu=>k148 p1 hu
   let p3:=fun hu=>k209 hu a0
   let p4:=nn (fun hu=>k22 a2 hu p3)
   let p5:=fun hu=>k171 hu p4
   k17 p2 p5 a3
  have k298:c 41 ≠ 0 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k296 hu a0 a1
   let p1:=fun hu=>k204 hu a2
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k198 p2 hu
   let p4:=fun hu=>k181 p2 hu
   let p5:=fun hu=>k235 hu a1
   let p6:=nn (fun hu=>k30 p4 hu p5)
   let p7:=fun hu=>k152 hu p6
   let p8:=fun hu=>k178 p2 hu
   let p9:=fun hu=>k177 hu a1
   let p10:=fun hu=>k297 hu p7 p8 p9
   let p11:=nn (fun hu=>k42 a0 hu p10)
   let p12:=fun hu=>k257 p11 hu
   let p13:=nn (fun hu=>k48 p3 p12 hu)
   let p14:=fun hu=>k295 p13 hu a0 p5 p1
   let p15:=fun hu=>k273 hu a2
   let p16:=nn (fun hu=>k50 hu p14 p15)
   let p17:=fun hu=>k268 hu p16
   let p18:=fun hu=>k129 hu p2
   let p19:=fun hu=>k265 hu p16
   let p20:=fun hu=>k158 hu p2
   let p21:=fun hu=>k274 hu
   let p22:=fun hu=>k77 hu p13
   let p23:=nn (fun hu=>k4 p21 hu p22)
   let p24:=fun hu=>k74 p23 hu
   let p25:=nn (fun hu=>k15 p20 p24 hu)
   let p26:=fun hu=>k163 p25 hu
   let p27:=nn (fun hu=>k45 p19 hu p26)
   let p28:=fun hu=>k132 hu p27
   let p29:=nn (fun hu=>k12 p18 p28 hu)
   let p30:=fun hu=>k136 p29 hu
   let p31:=nn (fun hu=>k46 p17 hu p30)
   let p32:=fun hu=>k229 hu p31
   let p33:=fun hu=>k233 hu a2
   let p34:=nn (fun hu=>k29 hu p32 p33)
   let p35:=fun hu=>k107 hu p34
   let p36:=fun hu=>k193 p2 hu
   let p37:=fun hu=>k256 hu a1
   let p38:=nn (fun hu=>k40 p36 hu p37)
   let p39:=fun hu=>k113 hu p38
   let p40:=fun hu=>k184 p2 hu
   let p41:=fun hu=>k243 hu p31
   let p42:=nn (fun hu=>k34 p40 p41 hu)
   let p43:=fun hu=>k112 hu p42
   k9 p35 p39 p43
  have k299:c 44 = 1 → c 8 ≠ 1 → c 33 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 hu a0
   let p1:=nn (fun hu=>k29 hu p0 a3)
   let p2:=fun hu=>k107 hu p1
   let p3:=fun hu=>k243 hu a0
   let p4:=nn (fun hu=>k34 a2 p3 hu)
   let p5:=fun hu=>k112 hu p4
   k9 p2 a1 p5
  have k300:c 49 = 2 → c 36 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k292 hu a0
   let p1:=fun hu=>k294 hu p0 a2
   let p2:=fun hu=>k291 hu a0
   k37 a1 p1 p2
  have k301:c 40 = 2 → c 49 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k98 hu a0
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k94 p2 hu
   let p4:=fun hu=>k216 hu a1
   let p5:=fun hu=>k284 hu
   let p6:=nn (fun hu=>k25 p4 p5 hu)
   let p7:=fun hu=>k103 hu p6
   let p8:=nn (fun hu=>k8 p3 hu p7)
   let p9:=fun hu=>k100 p8 hu
   let p10:=fun hu=>k215 hu a0
   let p11:=nn (fun hu=>k24 hu p9 p10)
   let p12:=fun hu=>k119 hu p11
   let p13:=fun hu=>k280 hu
   let p14:=fun hu=>k222 hu a1
   let p15:=fun hu=>k105 p8 hu
   let p16:=nn (fun hu=>k28 p14 p15 hu)
   let p17:=fun hu=>k122 hu p16
   k10 p12 p13 p17
  have k302:c 49 = 0 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k222 hu a0
   let p1:=fun hu=>k288 hu
   let p2:=fun hu=>k242 hu a1
   let p3:=nn (fun hu=>k33 hu p1 p2)
   let p4:=fun hu=>k241 p3 hu
   let p5:=fun hu=>k301 hu a0
   let p6:=nn (fun hu=>k41 p4 hu p5)
   let p7:=fun hu=>k214 hu p6
   let p8:=fun hu=>k237 hu p6
   let p9:=fun hu=>k240 hu a1
   let p10:=nn (fun hu=>k32 hu p8 p9)
   let p11:=fun hu=>k220 hu p10
   let p12:=fun hu=>k286 hu
   let p13:=nn (fun hu=>k27 p11 p12 hu)
   let p14:=fun hu=>k213 hu p13
   let p15:=nn (fun hu=>k24 hu p7 p14)
   let p16:=fun hu=>k99 hu p15
   let p17:=fun hu=>k216 hu a0
   let p18:=fun hu=>k284 hu
   let p19:=nn (fun hu=>k25 p17 p18 hu)
   let p20:=fun hu=>k103 hu p19
   let p21:=nn (fun hu=>k8 p16 hu p20)
   let p22:=fun hu=>k105 p21 hu
   let p23:=fun hu=>k119 hu p15
   let p24:=fun hu=>k280 hu
   let p25:=nn (fun hu=>k10 p23 p24 hu)
   let p26:=fun hu=>k122 p25 hu
   k28 p0 p22 p26
  have k303:c 16 ≠ 0 → c 10 ≠ 2 → c 36 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k294 hu a0 a3
   let p2:=nn (fun hu=>k37 a2 p1 hu)
   let p3:=fun hu=>k205 hu p2
   let p4:=nn (fun hu=>k20 hu p0 p3)
   let p5:=fun hu=>k126 hu p4
   let p6:=fun hu=>k169 hu p2
   let p7:=nn (fun hu=>k16 a0 hu p6)
   let p8:=fun hu=>k124 hu p7
   k11 p5 p8 a1
  have k304:c 4 ≠ 2 → c 4 ≠ 1 → c 36 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k5 hu a1 a0)
   let p1:=fun hu=>k78 p0 hu
   let p2:=fun hu=>k83 p0 hu
   let p3:=fun hu=>k287 hu
   let p4:=nn (fun hu=>k31 p2 p3 hu)
   let p5:=fun hu=>k128 hu p4
   let p6:=nn (fun hu=>k303 hu p5 a2 a3)
   let p7:=fun hu=>k123 hu p6
   let p8:=fun hu=>k290 hu p7 a0
   let p9:=nn (fun hu=>k6 p1 p8 hu)
   let p10:=fun hu=>k166 p6 hu
   let p11:=fun hu=>k289 hu
   let p12:=nn (fun hu=>k36 p10 p11 hu)
   k93 p9 p12
  have k305:c 40 = 1 → c 23 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k237 hu a0
   let p1:=nn (fun hu=>k32 hu p0 a2)
   let p2:=fun hu=>k220 hu p1
   let p3:=fun hu=>k286 hu
   let p4:=fun hu=>k214 hu a0
   let p5:=nn (fun hu=>k24 a1 p4 hu)
   let p6:=fun hu=>k213 p5 hu
   k27 p2 p3 p6
  have k306:c 27 = 2 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k288 hu
   let p2:=fun hu=>k242 hu a1
   let p3:=nn (fun hu=>k33 hu p1 p2)
   let p4:=fun hu=>k241 p3 hu
   let p5:=fun hu=>k280 hu
   let p6:=fun hu=>k122 hu a0
   let p7:=nn (fun hu=>k10 hu p5 p6)
   let p8:=fun hu=>k119 p7 hu
   let p9:=fun hu=>k240 hu a1
   let p10:=fun hu=>k305 hu p8 p9
   let p11:=nn (fun hu=>k41 p4 p10 hu)
   let p12:=fun hu=>k98 hu p11
   let p13:=nn (fun hu=>k7 hu p0 p12)
   let p14:=fun hu=>k94 p13 hu
   let p15:=fun hu=>k215 hu p11
   let p16:=nn (fun hu=>k24 p8 hu p15)
   let p17:=fun hu=>k100 hu p16
   let p18:=fun hu=>k106 hu a0
   k8 p14 p17 p18
  have k307:c 3 = 1 → c 43 ≠ 1 → c 18 = 0 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 a2 a0 hu
   let p1:=nn (fun hu=>k50 hu p0 a3)
   let p2:=fun hu=>k265 hu p1
   let p3:=fun hu=>k158 hu a2
   let p4:=fun hu=>k74 a0 hu
   let p5:=nn (fun hu=>k15 p3 p4 hu)
   let p6:=fun hu=>k163 p5 hu
   k45 p2 a1 p6
  have k308:c 42 = 2 → c 8 ≠ 1 → c 38 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k117 hu a0
   let p1:=nn (fun hu=>k9 hu a1 p0)
   let p2:=fun hu=>k107 p1 hu
   let p3:=fun hu=>k253 hu a0
   let p4:=nn (fun hu=>k39 a2 hu p3)
   let p5:=fun hu=>k226 hu p4
   k29 p2 p5 a3
  have k309:c 50 = 0 → c 42 ≠ 2 → c 17 ≠ 1 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 hu a0
   let p1:=nn (fun hu=>k43 p0 hu a1)
   let p2:=fun hu=>k260 p1 hu
   let p3:=fun hu=>k175 hu a0
   let p4:=nn (fun hu=>k17 p3 a2 hu)
   let p5:=fun hu=>k174 p4 hu
   k49 a3 p2 p5
  have k310:c 44 = 2 → c 18 = 0 → c 41 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k184 a1 hu
   let p1:=fun hu=>k244 hu a0
   let p2:=nn (fun hu=>k34 p0 hu p1)
   let p3:=fun hu=>k111 hu p2
   let p4:=fun hu=>k190 a1 hu
   let p5:=fun hu=>k230 hu a0
   let p6:=fun hu=>k308 hu p3 p4 p5
   let p7:=fun hu=>k178 a1 hu
   let p8:=fun hu=>k198 a1 hu
   let p9:=fun hu=>k274 hu
   let p10:=fun hu=>k129 hu a1
   let p11:=fun hu=>k136 hu a0
   let p12:=nn (fun hu=>k12 p10 hu p11)
   let p13:=fun hu=>k132 p12 hu
   let p14:=fun hu=>k270 a0 hu
   let p15:=fun hu=>k307 hu p13 a1 p14
   let p16:=nn (fun hu=>k4 p9 p15 hu)
   let p17:=fun hu=>k77 p16 hu
   let p18:=nn (fun hu=>k48 p8 hu p17)
   let p19:=fun hu=>k257 hu p18
   let p20:=nn (fun hu=>k42 a2 p19 hu)
   let p21:=fun hu=>k209 hu p20
   let p22:=nn (fun hu=>k22 p7 hu p21)
   let p23:=fun hu=>k171 hu p22
   let p24:=fun hu=>k199 a1 hu
   let p25:=fun hu=>k309 hu p6 p23 p24
   let p26:=fun hu=>k298 a2 hu a3
   let p27:=nn (fun hu=>k52 p25 hu p26)
   let p28:=fun hu=>k263 hu p27
   let p29:=nn (fun hu=>k43 hu p28 p6)
   let p30:=fun hu=>k115 hu p29
   let p31:=fun hu=>k193 a1 hu
   let p32:=fun hu=>k255 hu p27
   let p33:=nn (fun hu=>k40 p31 p32 hu)
   let p34:=fun hu=>k114 hu p33
   k9 p30 p3 p34
  have k311:c 8 ≠ 1 → c 18 = 0 → c 41 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k190 a1 hu
   let p1:=fun hu=>k233 hu a3
   let p2:=fun hu=>k308 hu a0 p0 p1
   let p3:=fun hu=>k178 a1 hu
   let p4:=fun hu=>k198 a1 hu
   let p5:=fun hu=>k274 hu
   let p6:=fun hu=>k184 a1 hu
   let p7:=fun hu=>k299 hu a0 p6 p1
   let p8:=fun hu=>k310 hu a1 a2 a3
   let p9:=nn (fun hu=>k46 hu p7 p8)
   let p10:=fun hu=>k268 p9 hu
   let p11:=fun hu=>k273 hu a3
   let p12:=nn (fun hu=>k50 p10 hu p11)
   let p13:=fun hu=>k293 a1 hu p12
   let p14:=nn (fun hu=>k4 p5 p13 hu)
   let p15:=fun hu=>k77 p14 hu
   let p16:=nn (fun hu=>k48 p4 hu p15)
   let p17:=fun hu=>k257 hu p16
   let p18:=nn (fun hu=>k42 a2 p17 hu)
   let p19:=fun hu=>k209 hu p18
   let p20:=nn (fun hu=>k22 p3 hu p19)
   let p21:=fun hu=>k171 hu p20
   let p22:=fun hu=>k199 a1 hu
   let p23:=fun hu=>k309 hu p2 p21 p22
   let p24:=fun hu=>k298 a2 hu a3
   let p25:=nn (fun hu=>k52 p23 hu p24)
   let p26:=fun hu=>k263 hu p25
   let p27:=nn (fun hu=>k43 hu p26 p2)
   let p28:=fun hu=>k115 hu p27
   let p29:=fun hu=>k193 a1 hu
   let p30:=fun hu=>k255 hu p25
   let p31:=nn (fun hu=>k40 p29 p30 hu)
   let p32:=fun hu=>k114 hu p31
   k9 p28 a0 p32
  have k312:c 50 = 1 → c 17 ≠ 2 → c 14 ≠ 1 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k176 hu a0
   let p1:=nn (fun hu=>k17 hu p0 a1)
   let p2:=fun hu=>k148 hu p1
   let p3:=fun hu=>k234 hu a0
   let p4:=nn (fun hu=>k30 a3 p3 hu)
   let p5:=fun hu=>k153 hu p4
   k14 p2 a2 p5
  have k313:c 18 = 0 → c 41 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=fun hu=>k178 a0 hu
   let p2:=fun hu=>k198 a0 hu
   let p3:=fun hu=>k274 hu
   let p4:=fun hu=>k158 hu a0
   let p5:=nn (fun hu=>k311 hu a0 a1 a2)
   let p6:=fun hu=>k108 p5 hu
   let p7:=fun hu=>k233 hu a2
   let p8:=nn (fun hu=>k29 hu p6 p7)
   let p9:=fun hu=>k228 p8 hu
   let p10:=fun hu=>k310 hu a0 a1 a2
   let p11:=nn (fun hu=>k46 p9 hu p10)
   let p12:=fun hu=>k269 p11 hu
   let p13:=fun hu=>k273 hu a2
   let p14:=nn (fun hu=>k50 hu p12 p13)
   let p15:=fun hu=>k265 hu p14
   let p16:=fun hu=>k129 hu a0
   let p17:=fun hu=>k135 hu p11
   let p18:=nn (fun hu=>k12 p16 p17 hu)
   let p19:=fun hu=>k133 p18 hu
   let p20:=nn (fun hu=>k45 p15 hu p19)
   let p21:=fun hu=>k162 hu p20
   let p22:=nn (fun hu=>k15 p4 p21 hu)
   let p23:=fun hu=>k75 hu p22
   let p24:=nn (fun hu=>k4 p3 hu p23)
   let p25:=fun hu=>k76 p24 hu
   let p26:=nn (fun hu=>k48 p2 p25 hu)
   let p27:=fun hu=>k258 hu p26
   let p28:=nn (fun hu=>k42 a1 hu p27)
   let p29:=fun hu=>k208 hu p28
   let p30:=nn (fun hu=>k22 p1 p29 hu)
   let p31:=fun hu=>k172 hu p30
   let p32:=fun hu=>k154 hu p28
   let p33:=fun hu=>k181 a0 hu
   let p34:=fun hu=>k312 hu p31 p32 p33
   let p35:=fun hu=>k298 a1 hu a2
   let p36:=nn (fun hu=>k52 hu p34 p35)
   let p37:=fun hu=>k175 hu p36
   let p38:=nn (fun hu=>k17 p37 hu p31)
   let p39:=fun hu=>k173 p38 hu
   let p40:=fun hu=>k262 hu p36
   let p41:=fun hu=>k116 p5 hu
   let p42:=nn (fun hu=>k43 p40 p41 hu)
   let p43:=fun hu=>k261 p42 hu
   k49 p0 p39 p43
  have k314:c 8 = 1 → c 42 ≠ 0 → c 38 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k108 a0 hu
   let p1:=nn (fun hu=>k29 hu p0 a3)
   let p2:=fun hu=>k225 p1 hu
   let p3:=fun hu=>k116 a0 hu
   let p4:=nn (fun hu=>k43 a1 p3 hu)
   let p5:=fun hu=>k253 hu p4
   k39 p2 a2 p5
  have k315:c 43 = 0 → c 18 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k71 hu a0
   let p1:=fun hu=>k275 hu
   let p2:=fun hu=>k137 hu a1
   let p3:=nn (fun hu=>k13 p1 p2 hu)
   let p4:=fun hu=>k67 hu p3
   let p5:=nn (fun hu=>k3 p0 hu p4)
   let p6:=fun hu=>k274 hu
   let p7:=fun hu=>k161 hu a0
   let p8:=fun hu=>k159 hu a1
   let p9:=nn (fun hu=>k15 p7 p8 hu)
   let p10:=fun hu=>k75 hu p9
   let p11:=nn (fun hu=>k4 p6 hu p10)
   k64 p5 p11
  have k316:c 50 = 0 → c 44 ≠ 0 → c 18 = 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 hu a0
   let p1:=fun hu=>k191 a2 hu
   let p2:=fun hu=>k314 hu p0 p1 a3
   let p3:=fun hu=>k254 hu a0
   let p4:=fun hu=>k194 a2 hu
   let p5:=nn (fun hu=>k40 p3 p4 hu)
   let p6:=fun hu=>k114 hu p5
   let p7:=nn (fun hu=>k9 hu p2 p6)
   let p8:=fun hu=>k110 p7 hu
   let p9:=fun hu=>k185 a2 hu
   let p10:=nn (fun hu=>k34 p8 p9 hu)
   let p11:=fun hu=>k299 hu p2 p8 a3
   let p12:=nn (fun hu=>k46 a1 p11 hu)
   k244 p10 p12
  have k317:c 33 ≠ 0 → c 8 ≠ 1 → c 44 ≠ 0 → c 33 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k299 hu a1 a0 a4
   let p1:=nn (fun hu=>k34 a0 a3 hu)
   let p2:=fun hu=>k244 p1 hu
   k46 a2 p0 p2
  have k318:c 17 = 0 → c 14 ≠ 2 → c 21 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k148 hu a0
   let p1:=nn (fun hu=>k14 p0 hu a1)
   let p2:=fun hu=>k154 p1 hu
   let p3:=fun hu=>k170 a0 hu
   let p4:=nn (fun hu=>k22 p3 a2 hu)
   let p5:=fun hu=>k209 p4 hu
   k42 a3 p2 p5
  have k319:c 44 = 0 → c 18 = 1 → c 48 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k315 hu a1
   let p1:=fun hu=>k268 a0 hu
   let p2:=nn (fun hu=>k50 p1 hu a2)
   let p3:=fun hu=>k266 hu p2
   let p4:=fun hu=>k134 hu a0
   let p5:=fun hu=>k130 hu a1
   let p6:=nn (fun hu=>k12 p4 p5 hu)
   let p7:=fun hu=>k133 p6 hu
   k45 p0 p3 p7
  have k320:c 41 ≠ 0 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k313 hu a0 a1
   let p1:=fun hu=>k204 hu a1
   let p2:=nn (fun hu=>k19 p0 hu p1)
   let p3:=fun hu=>k200 p2 hu
   let p4:=fun hu=>k276 hu
   let p5:=fun hu=>k196 p2 hu
   let p6:=nn (fun hu=>k47 p4 p5 hu)
   let p7:=fun hu=>k157 hu p6
   let p8:=fun hu=>k179 p2 hu
   let p9:=fun hu=>k318 hu p7 p8 a0
   let p10:=fun hu=>k273 hu a1
   let p11:=fun hu=>k319 hu p2 p10
   let p12:=fun hu=>k233 hu a1
   let p13:=fun hu=>k316 hu p11 p2 p12
   let p14:=fun hu=>k298 a0 hu a1
   let p15:=nn (fun hu=>k52 p13 hu p14)
   let p16:=fun hu=>k176 hu p15
   let p17:=nn (fun hu=>k17 p9 p16 hu)
   let p18:=fun hu=>k174 p17 hu
   let p19:=nn (fun hu=>k49 hu p3 p18)
   let p20:=fun hu=>k259 hu p19
   let p21:=fun hu=>k191 p2 hu
   let p22:=fun hu=>k314 hu p20 p21 p12
   let p23:=fun hu=>k185 p2 hu
   let p24:=nn (fun hu=>k317 hu p22 p11 p23 p12)
   let p25:=fun hu=>k110 hu p24
   let p26:=fun hu=>k263 hu p15
   let p27:=nn (fun hu=>k43 p20 p26 hu)
   let p28:=fun hu=>k117 hu p27
   k9 p25 p22 p28
  have k321:c 36 ≠ 0 → c 52 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k302 hu a1
   let p1:=fun hu=>k248 hu a1
   let p2:=fun hu=>k300 hu a0 p1
   let p3:=nn (fun hu=>k51 p0 hu p2)
   let p4:=fun hu=>k223 hu p3
   let p5:=fun hu=>k306 hu a1
   let p6:=nn (fun hu=>k28 hu p4 p5)
   let p7:=fun hu=>k206 hu p6
   let p8:=fun hu=>k282 hu
   let p9:=fun hu=>k86 hu p3
   let p10:=nn (fun hu=>k304 hu p9 a0 p1)
   let p11:=fun hu=>k82 p10 hu
   k21 p7 p8 p11
  have k322:c 44 = 2 → c 44 ≠ 0 → c 17 ≠ 0 → c 28 ≠ 0 → c 50 ≠ 2 → c 18 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k230 hu a0
   let p1:=fun hu=>k316 hu a1 a5 p0
   let p2:=nn (fun hu=>k52 p1 hu a4)
   let p3:=fun hu=>k263 hu p2
   let p4:=fun hu=>k185 a5 hu
   let p5:=fun hu=>k244 hu a0
   let p6:=nn (fun hu=>k34 hu p4 p5)
   let p7:=fun hu=>k110 hu p6
   let p8:=nn (fun hu=>k29 a3 hu p0)
   let p9:=fun hu=>k108 hu p8
   let p10:=nn (fun hu=>k9 p7 p9 hu)
   let p11:=fun hu=>k117 p10 hu
   let p12:=nn (fun hu=>k43 hu p3 p11)
   let p13:=fun hu=>k200 a5 hu
   let p14:=fun hu=>k176 hu p2
   let p15:=nn (fun hu=>k17 a2 p14 hu)
   let p16:=fun hu=>k174 p15 hu
   let p17:=nn (fun hu=>k49 hu p13 p16)
   k259 p12 p17
  have k323:c 48 = 2 → c 18 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k188 a1 hu
   let p1:=fun hu=>k251 hu a0
   let p2:=nn (fun hu=>k38 hu p0 p1)
   let p3:=fun hu=>k68 hu p2
   let p4:=fun hu=>k315 hu a1
   let p5:=fun hu=>k267 hu a0
   let p6:=nn (fun hu=>k45 p4 hu p5)
   let p7:=fun hu=>k72 hu p6
   let p8:=fun hu=>k275 hu
   let p9:=fun hu=>k137 hu a1
   let p10:=nn (fun hu=>k13 p8 p9 hu)
   let p11:=fun hu=>k67 hu p10
   k3 p3 p7 p11
  have k324:c 18 = 1 → c 41 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k323 hu a0
   let p1:=fun hu=>k319 hu a0 p0
   let p2:=fun hu=>k276 hu
   let p3:=fun hu=>k196 a0 hu
   let p4:=nn (fun hu=>k47 p2 p3 hu)
   let p5:=fun hu=>k157 hu p4
   let p6:=fun hu=>k179 a0 hu
   let p7:=fun hu=>k318 hu p5 p6 a1
   let p8:=fun hu=>k203 a0 hu
   let p9:=fun hu=>k320 a1 hu
   let p10:=nn (fun hu=>k53 hu p8 p9)
   let p11:=fun hu=>k231 hu p10
   let p12:=fun hu=>k296 a0 a1 hu
   let p13:=fun hu=>k322 hu p1 p7 p11 p12 a0
   let p14:=nn (fun hu=>k46 p1 hu p13)
   let p15:=fun hu=>k271 hu p10
   let p16:=nn (fun hu=>k50 p15 hu p0)
   k269 p14 p16
  have k325:c 48 = 1 → c 41 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k266 hu a0
   let p1:=fun hu=>k250 hu a0
   let p2:=fun hu=>k272 a0 hu
   let p3:=fun hu=>k320 a1 hu
   let p4:=nn (fun hu=>k53 hu p2 p3)
   let p5:=fun hu=>k202 hu p4
   let p6:=fun hu=>k324 hu a1
   let p7:=nn (fun hu=>k19 p5 p6 hu)
   let p8:=fun hu=>k189 p7 hu
   let p9:=nn (fun hu=>k38 hu p1 p8)
   let p10:=fun hu=>k68 hu p9
   let p11:=fun hu=>k275 hu
   let p12:=fun hu=>k138 hu p7
   let p13:=nn (fun hu=>k13 p11 hu p12)
   let p14:=fun hu=>k66 hu p13
   let p15:=nn (fun hu=>k3 p10 p14 hu)
   let p16:=fun hu=>k73 p15 hu
   let p17:=nn (fun hu=>k45 hu p0 p16)
   let p18:=fun hu=>k161 hu p17
   let p19:=fun hu=>k274 hu
   let p20:=fun hu=>k65 p15 hu
   let p21:=nn (fun hu=>k4 p19 hu p20)
   let p22:=fun hu=>k74 p21 hu
   let p23:=fun hu=>k160 hu p7
   k15 p18 p22 p23
  have k326:c 43 = 0 → c 18 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k71 hu a0
   let p1:=fun hu=>k275 hu
   let p2:=fun hu=>k138 hu a1
   let p3:=nn (fun hu=>k13 p1 hu p2)
   let p4:=fun hu=>k66 hu p3
   let p5:=nn (fun hu=>k3 p0 p4 hu)
   let p6:=fun hu=>k274 hu
   let p7:=fun hu=>k161 hu a0
   let p8:=fun hu=>k160 hu a1
   let p9:=nn (fun hu=>k15 p7 hu p8)
   let p10:=fun hu=>k74 hu p9
   let p11:=nn (fun hu=>k4 p6 p10 hu)
   k65 p5 p11
  have k327:c 50 = 2 → c 17 ≠ 0 → c 42 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k264 hu a0
   let p1:=nn (fun hu=>k43 hu a2 p0)
   let p2:=fun hu=>k259 p1 hu
   let p3:=fun hu=>k177 hu a0
   let p4:=nn (fun hu=>k17 a1 hu p3)
   let p5:=fun hu=>k173 p4 hu
   k49 p2 p5 a3
  have k328:c 17 ≠ 0 → c 50 ≠ 0 → c 42 ≠ 1 → c 14 ≠ 1 → c 47 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k327 hu a0 a2 a4
   let p1:=nn (fun hu=>k52 a1 hu p0)
   let p2:=fun hu=>k234 hu p1
   let p3:=nn (fun hu=>k30 hu p2 a5)
   let p4:=fun hu=>k151 hu p3
   let p5:=fun hu=>k176 hu p1
   let p6:=nn (fun hu=>k17 a0 p5 hu)
   let p7:=fun hu=>k150 hu p6
   k14 p4 a3 p7
  have k329:c 51 = 0 → c 41 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k202 hu a0
   let p1:=fun hu=>k324 hu a1
   let p2:=nn (fun hu=>k19 p0 p1 hu)
   let p3:=fun hu=>k326 hu p2
   let p4:=fun hu=>k271 hu a0
   let p5:=fun hu=>k325 hu a1
   let p6:=nn (fun hu=>k50 p4 p5 hu)
   let p7:=fun hu=>k267 hu p6
   let p8:=nn (fun hu=>k45 p3 hu p7)
   let p9:=fun hu=>k132 hu p8
   let p10:=fun hu=>k131 hu p2
   let p11:=nn (fun hu=>k12 hu p9 p10)
   let p12:=fun hu=>k134 p11 hu
   let p13:=fun hu=>k270 hu p6
   let p14:=nn (fun hu=>k46 p12 hu p13)
   let p15:=fun hu=>k243 hu p14
   let p16:=fun hu=>k186 p2 hu
   let p17:=nn (fun hu=>k34 hu p15 p16)
   let p18:=fun hu=>k110 hu p17
   let p19:=fun hu=>k231 hu a0
   let p20:=fun hu=>k229 hu p14
   let p21:=nn (fun hu=>k29 p19 p20 hu)
   let p22:=fun hu=>k109 hu p21
   let p23:=nn (fun hu=>k9 p18 hu p22)
   let p24:=fun hu=>k113 p23 hu
   let p25:=fun hu=>k195 p2 hu
   let p26:=nn (fun hu=>k40 hu p24 p25)
   let p27:=fun hu=>k254 p26 hu
   let p28:=fun hu=>k116 p23 hu
   let p29:=fun hu=>k276 hu
   let p30:=fun hu=>k197 p2 hu
   let p31:=nn (fun hu=>k47 p29 hu p30)
   let p32:=fun hu=>k156 hu p31
   let p33:=fun hu=>k201 p2 hu
   let p34:=fun hu=>k183 p2 hu
   let p35:=nn (fun hu=>k328 hu p27 p28 p32 p33 p34)
   let p36:=fun hu=>k170 p35 hu
   let p37:=fun hu=>k180 p2 hu
   let p38:=nn (fun hu=>k22 p36 hu p37)
   let p39:=fun hu=>k18 p35 hu
   let p40:=fun hu=>k297 hu p32 p36 p39
   let p41:=nn (fun hu=>k42 a1 hu p40)
   k208 p38 p41
  have k330:c 17 = 0 → c 18 = 2 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k170 a0 hu
   let p1:=fun hu=>k180 a1 hu
   let p2:=nn (fun hu=>k22 p0 hu p1)
   let p3:=fun hu=>k208 p2 hu
   let p4:=fun hu=>k276 hu
   let p5:=fun hu=>k197 a1 hu
   let p6:=nn (fun hu=>k47 p4 hu p5)
   let p7:=fun hu=>k156 hu p6
   let p8:=fun hu=>k18 a0 hu
   let p9:=fun hu=>k297 hu p7 p0 p8
   k42 a2 p3 p9
  have k331:c 8 = 1 → c 17 ≠ 0 → c 14 ≠ 1 → c 47 ≠ 2 → c 39 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=nn (fun hu=>k40 hu p0 a4)
   let p2:=fun hu=>k116 a0 hu
   let p3:=nn (fun hu=>k328 a1 hu p2 a2 a3 a5)
   k254 p1 p3
  have k332:c 44 = 0 → c 18 = 2 → c 48 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k326 hu a1
   let p1:=fun hu=>k134 hu a0
   let p2:=fun hu=>k131 hu a1
   let p3:=nn (fun hu=>k12 p1 hu p2)
   let p4:=fun hu=>k132 p3 hu
   let p5:=fun hu=>k268 a0 hu
   let p6:=nn (fun hu=>k50 p5 a2 hu)
   let p7:=fun hu=>k267 hu p6
   k45 p0 p4 p7
  have k333:c 8 = 2 → c 42 ≠ 0 → c 38 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k109 a0 hu
   let p1:=nn (fun hu=>k29 hu a3 p0)
   let p2:=fun hu=>k225 p1 hu
   let p3:=fun hu=>k117 a0 hu
   let p4:=nn (fun hu=>k43 a1 hu p3)
   let p5:=fun hu=>k252 hu p4
   k39 p2 p5 a2
  have k334:c 8 = 0 → c 44 ≠ 0 → c 33 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 a0 hu
   let p1:=nn (fun hu=>k34 p0 hu a2)
   let p2:=fun hu=>k243 p1 hu
   let p3:=fun hu=>k107 a0 hu
   let p4:=nn (fun hu=>k29 p3 a3 hu)
   let p5:=fun hu=>k230 p4 hu
   k46 a1 p2 p5
  have k335:c 18 = 2 → c 41 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k330 hu a0 a1
   let p1:=fun hu=>k325 hu a1
   let p2:=fun hu=>k332 hu a0 p1
   let p3:=fun hu=>k186 a0 hu
   let p4:=fun hu=>k329 hu a1
   let p5:=fun hu=>k204 a0 hu
   let p6:=nn (fun hu=>k53 p4 hu p5)
   let p7:=fun hu=>k232 hu p6
   let p8:=fun hu=>k334 hu p2 p3 p7
   let p9:=fun hu=>k276 hu
   let p10:=fun hu=>k197 a0 hu
   let p11:=nn (fun hu=>k47 p9 hu p10)
   let p12:=fun hu=>k156 hu p11
   let p13:=fun hu=>k201 a0 hu
   let p14:=fun hu=>k195 a0 hu
   let p15:=fun hu=>k183 a0 hu
   let p16:=fun hu=>k331 hu p0 p12 p13 p14 p15
   let p17:=nn (fun hu=>k9 p8 p16 hu)
   let p18:=fun hu=>k192 a0 hu
   let p19:=nn (fun hu=>k333 p17 hu p18 p7)
   let p20:=fun hu=>k262 p19 hu
   let p21:=fun hu=>k44 p19 hu
   k328 p0 p20 p21 p12 p13 p15
  have k336:c 8 = 2 → c 8 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k324 hu a2
   let p1:=fun hu=>k335 hu a2
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k198 p2 hu
   let p4:=fun hu=>k274 hu
   let p5:=fun hu=>k129 hu p2
   let p6:=fun hu=>k329 hu a2
   let p7:=fun hu=>k320 a2 hu
   let p8:=nn (fun hu=>k53 p6 hu p7)
   let p9:=fun hu=>k232 hu p8
   let p10:=fun hu=>k109 a0 hu
   let p11:=nn (fun hu=>k29 hu p9 p10)
   let p12:=fun hu=>k228 p11 hu
   let p13:=fun hu=>k184 p2 hu
   let p14:=fun hu=>k299 hu a1 p13 p10
   let p15:=nn (fun hu=>k46 p12 p14 hu)
   let p16:=fun hu=>k136 hu p15
   let p17:=nn (fun hu=>k12 p5 hu p16)
   let p18:=fun hu=>k132 p17 hu
   let p19:=fun hu=>k270 p15 hu
   let p20:=fun hu=>k307 hu p18 p2 p19
   let p21:=nn (fun hu=>k4 p4 p20 hu)
   let p22:=fun hu=>k77 p21 hu
   let p23:=nn (fun hu=>k48 p3 hu p22)
   let p24:=fun hu=>k257 hu p23
   let p25:=nn (fun hu=>k42 a2 p24 hu)
   let p26:=fun hu=>k178 p2 hu
   let p27:=fun hu=>k117 a0 hu
   let p28:=fun hu=>k209 hu p25
   let p29:=nn (fun hu=>k22 p26 hu p28)
   let p30:=fun hu=>k171 hu p29
   let p31:=fun hu=>k199 p2 hu
   let p32:=fun hu=>k309 hu p27 p30 p31
   let p33:=fun hu=>k193 p2 hu
   let p34:=fun hu=>k114 a0 hu
   let p35:=nn (fun hu=>k40 p33 hu p34)
   let p36:=fun hu=>k255 p35 hu
   let p37:=nn (fun hu=>k52 p32 p36 hu)
   let p38:=fun hu=>k177 hu p37
   let p39:=nn (fun hu=>k297 p25 hu p26 p38)
   let p40:=fun hu=>k181 p2 hu
   let p41:=fun hu=>k235 hu p37
   let p42:=nn (fun hu=>k30 p40 hu p41)
   k152 p39 p42
  have k337:c 3 = 2 → c 43 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k324 hu a2
   let p1:=fun hu=>k335 hu a2
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k187 p2 hu
   let p4:=fun hu=>k158 hu p2
   let p5:=fun hu=>k75 a0 hu
   let p6:=nn (fun hu=>k15 p4 hu p5)
   let p7:=fun hu=>k162 p6 hu
   let p8:=nn (fun hu=>k45 hu p7 a1)
   let p9:=fun hu=>k71 hu p8
   let p10:=fun hu=>k65 hu a0
   let p11:=nn (fun hu=>k3 p9 hu p10)
   let p12:=fun hu=>k69 p11 hu
   let p13:=fun hu=>k265 p8 hu
   let p14:=fun hu=>k325 hu a2
   let p15:=nn (fun hu=>k50 p13 p14 hu)
   let p16:=fun hu=>k251 hu p15
   k38 p3 p12 p16
  have k338:c 41 = 1 → c 42 = 2 → c 18 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k199 a2 hu
   let p1:=fun hu=>k261 a1 hu
   let p2:=nn (fun hu=>k49 p0 hu p1)
   let p3:=fun hu=>k173 hu p2
   let p4:=fun hu=>k178 a2 hu
   let p5:=fun hu=>k208 hu a0
   let p6:=nn (fun hu=>k22 p4 p5 hu)
   let p7:=fun hu=>k172 hu p6
   let p8:=nn (fun hu=>k17 hu p3 p7)
   let p9:=fun hu=>k154 hu a0
   let p10:=fun hu=>k181 a2 hu
   let p11:=fun hu=>k312 hu p7 p9 p10
   let p12:=fun hu=>k264 a1 hu
   let p13:=nn (fun hu=>k52 hu p11 p12)
   k175 p8 p13
  have k339:c 8 = 0 → c 41 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k325 hu a1
   let p1:=fun hu=>k274 hu
   let p2:=fun hu=>k324 hu a1
   let p3:=fun hu=>k335 hu a1
   let p4:=nn (fun hu=>k19 hu p2 p3)
   let p5:=fun hu=>k198 p4 hu
   let p6:=fun hu=>k115 a0 hu
   let p7:=fun hu=>k190 p4 hu
   let p8:=fun hu=>k107 a0 hu
   let p9:=fun hu=>k329 hu a1
   let p10:=fun hu=>k320 a1 hu
   let p11:=nn (fun hu=>k53 p9 hu p10)
   let p12:=fun hu=>k232 hu p11
   let p13:=nn (fun hu=>k29 p8 p12 hu)
   let p14:=fun hu=>k227 p13 hu
   let p15:=nn (fun hu=>k39 p7 hu p14)
   let p16:=fun hu=>k252 p15 hu
   let p17:=nn (fun hu=>k43 p6 p16 hu)
   let p18:=fun hu=>k338 hu p17 p4
   let p19:=nn (fun hu=>k42 a1 p18 hu)
   let p20:=fun hu=>k258 p19 hu
   let p21:=nn (fun hu=>k48 p5 hu p20)
   let p22:=fun hu=>k76 hu p21
   let p23:=nn (fun hu=>k4 p1 p22 hu)
   let p24:=nn (fun hu=>k337 p23 hu a1)
   let p25:=fun hu=>k267 p24 hu
   let p26:=nn (fun hu=>k50 hu p0 p25)
   let p27:=fun hu=>k268 hu p26
   let p28:=fun hu=>k129 hu p4
   let p29:=fun hu=>k133 hu p24
   let p30:=nn (fun hu=>k12 p28 hu p29)
   let p31:=fun hu=>k135 p30 hu
   let p32:=fun hu=>k230 p13 hu
   k46 p27 p31 p32
  have k340:c 42 = 2 → c 41 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k325 hu a1
   let p1:=fun hu=>k274 hu
   let p2:=fun hu=>k324 hu a1
   let p3:=fun hu=>k335 hu a1
   let p4:=nn (fun hu=>k19 hu p2 p3)
   let p5:=fun hu=>k198 p4 hu
   let p6:=fun hu=>k338 hu a0 p4
   let p7:=nn (fun hu=>k42 a1 p6 hu)
   let p8:=fun hu=>k258 p7 hu
   let p9:=nn (fun hu=>k48 p5 hu p8)
   let p10:=fun hu=>k76 hu p9
   let p11:=nn (fun hu=>k4 p1 p10 hu)
   let p12:=nn (fun hu=>k337 p11 hu a1)
   let p13:=fun hu=>k267 p12 hu
   let p14:=nn (fun hu=>k50 hu p0 p13)
   let p15:=fun hu=>k268 hu p14
   let p16:=fun hu=>k129 hu p4
   let p17:=fun hu=>k133 hu p12
   let p18:=nn (fun hu=>k12 p16 hu p17)
   let p19:=fun hu=>k135 p18 hu
   let p20:=fun hu=>k184 p4 hu
   let p21:=fun hu=>k339 hu a1
   let p22:=fun hu=>k117 hu a0
   let p23:=nn (fun hu=>k9 p21 hu p22)
   let p24:=fun hu=>k111 p23 hu
   let p25:=nn (fun hu=>k34 p20 p24 hu)
   let p26:=fun hu=>k244 p25 hu
   k46 p15 p19 p26
  have k341:c 8 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k339 hu a1
   let p1:=fun hu=>k336 hu a0 a1
   k9 p0 a0 p1
  have k342:c 43 = 2 → c 41 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k325 hu a1
   let p1:=fun hu=>k267 a0 hu
   let p2:=nn (fun hu=>k50 hu p0 p1)
   let p3:=fun hu=>k268 hu p2
   let p4:=fun hu=>k324 hu a1
   let p5:=fun hu=>k335 hu a1
   let p6:=nn (fun hu=>k19 hu p4 p5)
   let p7:=fun hu=>k129 hu p6
   let p8:=fun hu=>k133 hu a0
   let p9:=nn (fun hu=>k12 p7 hu p8)
   let p10:=fun hu=>k135 p9 hu
   let p11:=fun hu=>k184 p6 hu
   let p12:=nn (fun hu=>k341 hu a1)
   let p13:=fun hu=>k111 p12 hu
   let p14:=nn (fun hu=>k34 p11 p13 hu)
   let p15:=fun hu=>k244 p14 hu
   k46 p3 p10 p15
  have k343:c 41 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k341 hu a0)
   let p1:=fun hu=>k116 p0 hu
   let p2:=fun hu=>k340 hu a0
   let p3:=nn (fun hu=>k43 hu p1 p2)
   let p4:=fun hu=>k262 p3 hu
   let p5:=fun hu=>k324 hu a0
   let p6:=fun hu=>k335 hu a0
   let p7:=nn (fun hu=>k19 hu p5 p6)
   let p8:=fun hu=>k193 p7 hu
   let p9:=fun hu=>k113 p0 hu
   let p10:=nn (fun hu=>k40 p8 p9 hu)
   let p11:=fun hu=>k256 p10 hu
   let p12:=nn (fun hu=>k52 p4 hu p11)
   let p13:=fun hu=>k198 p7 hu
   let p14:=fun hu=>k274 hu
   let p15:=fun hu=>k342 hu a0
   let p16:=fun hu=>k337 hu p15 a0
   let p17:=nn (fun hu=>k4 p14 hu p16)
   let p18:=fun hu=>k76 p17 hu
   let p19:=nn (fun hu=>k48 p13 p18 hu)
   let p20:=fun hu=>k258 hu p19
   let p21:=nn (fun hu=>k42 a0 hu p20)
   let p22:=fun hu=>k154 hu p21
   let p23:=fun hu=>k181 p7 hu
   let p24:=nn (fun hu=>k312 p12 hu p22 p23)
   let p25:=fun hu=>k178 p7 hu
   let p26:=fun hu=>k208 hu p21
   let p27:=nn (fun hu=>k22 p25 p26 hu)
   k172 p24 p27
  have k344:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k249 a0 hu
   k343 p0
  have k345:c 52 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k321 hu a0)
   k344 p0
  have k346:c 52 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k277 hu
   let p1:=fun hu=>k345 hu
   k54 p0 a0 p1
  have k347:c 31 = 1 → False :=fun a0=>
   let p0:=fun hu=>k239 a0 hu
   k346 p0
  have k348:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k247 a0 hu
   k346 p0
  have k349:c 34 ≠ 2 → c 27 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k206 hu a1
   let p1:=fun hu=>k282 hu
   let p2:=nn (fun hu=>k21 p0 p1 hu)
   let p3:=fun hu=>k82 hu p2
   let p4:=fun hu=>k344 hu
   let p5:=nn (fun hu=>k304 p3 hu p4 a0)
   let p6:=fun hu=>k222 a1 hu
   let p7:=fun hu=>k300 hu p4 a0
   let p8:=nn (fun hu=>k51 p6 hu p7)
   k86 p5 p8
  have k350:c 27 = 0 → False :=fun a0=>
   let p0:=fun hu=>k286 hu
   let p1:=fun hu=>k278 hu
   let p2:=nn (fun hu=>k349 hu a0)
   let p3:=fun hu=>k63 hu p2
   let p4:=nn (fun hu=>k2 hu p1 p3)
   let p5:=fun hu=>k60 p4 hu
   let p6:=fun hu=>k347 hu
   let p7:=nn (fun hu=>k32 p5 p6 hu)
   let p8:=fun hu=>k221 hu p7
   let p9:=nn (fun hu=>k27 hu p0 p8)
   let p10:=fun hu=>k212 hu p9
   let p11:=fun hu=>k121 hu a0
   let p12:=fun hu=>k280 hu
   let p13:=nn (fun hu=>k10 p11 p12 hu)
   let p14:=fun hu=>k120 p13 hu
   let p15:=nn (fun hu=>k24 p10 hu p14)
   let p16:=fun hu=>k214 p15 hu
   let p17:=fun hu=>k238 p7 hu
   let p18:=nn (fun hu=>k41 hu p16 p17)
   let p19:=fun hu=>k97 hu p18
   let p20:=fun hu=>k279 hu
   let p21:=fun hu=>k104 hu a0
   let p22:=fun hu=>k100 hu p15
   let p23:=nn (fun hu=>k8 p21 p22 hu)
   let p24:=fun hu=>k95 hu p23
   k7 p19 p20 p24
  have k351:c 7 = 2 → c 31 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k286 hu
   let p1:=fun hu=>k221 hu a1
   let p2:=nn (fun hu=>k27 hu p0 p1)
   let p3:=fun hu=>k212 hu p2
   let p4:=fun hu=>k101 a0 hu
   let p5:=nn (fun hu=>k24 p3 hu p4)
   let p6:=fun hu=>k279 hu
   let p7:=fun hu=>k95 hu a0
   let p8:=nn (fun hu=>k7 hu p6 p7)
   let p9:=fun hu=>k97 p8 hu
   let p10:=fun hu=>k238 a1 hu
   let p11:=nn (fun hu=>k41 p9 hu p10)
   k214 p5 p11
  have k352:c 34 = 2 → c 27 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k289 hu
   let p1:=fun hu=>k285 hu
   let p2:=fun hu=>k219 hu a0
   let p3:=nn (fun hu=>k26 hu p1 p2)
   let p4:=fun hu=>k164 hu p3
   let p5:=fun hu=>k344 hu
   let p6:=fun hu=>k246 a0 hu
   let p7:=nn (fun hu=>k37 p5 hu p6)
   let p8:=fun hu=>k168 hu p7
   let p9:=nn (fun hu=>k16 p4 p8 hu)
   let p10:=fun hu=>k167 p9 hu
   let p11:=nn (fun hu=>k36 hu p0 p10)
   let p12:=fun hu=>k92 hu p11
   let p13:=fun hu=>k223 a1 hu
   let p14:=fun hu=>k105 hu a1
   let p15:=fun hu=>k278 hu
   let p16:=fun hu=>k63 hu a0
   let p17:=nn (fun hu=>k2 hu p15 p16)
   let p18:=fun hu=>k60 p17 hu
   let p19:=fun hu=>k347 hu
   let p20:=nn (fun hu=>k32 p18 p19 hu)
   let p21:=fun hu=>k351 hu p20
   let p22:=nn (fun hu=>k8 hu p14 p21)
   let p23:=fun hu=>k102 p22 hu
   let p24:=fun hu=>k284 hu
   let p25:=nn (fun hu=>k25 p23 p24 hu)
   let p26:=fun hu=>k217 p25 hu
   let p27:=nn (fun hu=>k51 hu p13 p26)
   let p28:=fun hu=>k210 hu p27
   let p29:=fun hu=>k283 hu
   let p30:=nn (fun hu=>k23 p28 p29 hu)
   let p31:=fun hu=>k91 hu p30
   let p32:=nn (fun hu=>k6 p12 hu p31)
   let p33:=fun hu=>k88 p32 hu
   let p34:=fun hu=>k125 hu p9
   let p35:=nn (fun hu=>k11 hu p33 p34)
   let p36:=fun hu=>k127 p35 hu
   let p37:=fun hu=>k287 hu
   let p38:=fun hu=>k85 hu p27
   let p39:=fun hu=>k79 hu p32
   let p40:=nn (fun hu=>k5 p38 p39 hu)
   let p41:=fun hu=>k84 p40 hu
   k31 p36 p37 p41
  have k353:c 27 = 1 → False :=fun a0=>
   let p0:=fun hu=>k347 hu
   let p1:=fun hu=>k348 hu
   let p2:=fun hu=>k352 hu a0
   let p3:=nn (fun hu=>k35 hu p1 p2)
   let p4:=fun hu=>k62 hu p3
   let p5:=fun hu=>k278 hu
   let p6:=nn (fun hu=>k2 p4 p5 hu)
   let p7:=fun hu=>k61 p6 hu
   let p8:=nn (fun hu=>k32 hu p0 p7)
   let p9:=fun hu=>k236 p8 hu
   let p10:=fun hu=>k223 a0 hu
   let p11:=fun hu=>k344 hu
   let p12:=fun hu=>k300 hu p11 p2
   let p13:=nn (fun hu=>k51 hu p10 p12)
   let p14:=fun hu=>k301 hu p13
   let p15:=nn (fun hu=>k41 p9 hu p14)
   let p16:=fun hu=>k105 hu a0
   let p17:=fun hu=>k216 hu p13
   let p18:=fun hu=>k284 hu
   let p19:=nn (fun hu=>k25 p17 p18 hu)
   let p20:=fun hu=>k103 hu p19
   let p21:=nn (fun hu=>k8 hu p16 p20)
   let p22:=fun hu=>k99 p21 hu
   k305 p15 p22 p7
  have k354:c 27 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k350 hu
   let p1:=fun hu=>k353 hu
   k28 p0 p1 a0
  have k355:c 7 = 2 → False :=fun a0=>
   let p0:=fun hu=>k106 a0 hu
   k354 p0
  have k356:c 9 = 2 → False :=fun a0=>
   let p0:=fun hu=>k122 a0 hu
   k354 p0
  have k357:c 20 = 2 → False :=fun a0=>
   let p0:=fun hu=>k207 a0 hu
   k354 p0
  have k358:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k224 hu a0
   k354 p0
  have k359:c 9 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k280 hu
   let p1:=fun hu=>k356 hu
   k10 a0 p0 p1
  have k360:c 20 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k357 hu
   k21 a0 p0 p1
  have k361:c 23 = 0 → False :=fun a0=>
   let p0:=fun hu=>k119 hu a0
   k359 p0
  have k362:c 4 = 0 → False :=fun a0=>
   let p0:=fun hu=>k81 a0 hu
   k360 p0
  have k363:c 31 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k347 hu
   let p2:=nn (fun hu=>k32 hu p1 a0)
   let p3:=fun hu=>k236 p2 hu
   let p4:=fun hu=>k361 hu
   let p5:=fun hu=>k305 hu p4 a0
   let p6:=nn (fun hu=>k41 p3 p5 hu)
   let p7:=fun hu=>k98 hu p6
   let p8:=nn (fun hu=>k7 hu p0 p7)
   let p9:=fun hu=>k94 p8 hu
   let p10:=fun hu=>k220 hu p2
   let p11:=fun hu=>k286 hu
   let p12:=nn (fun hu=>k27 p10 p11 hu)
   let p13:=fun hu=>k213 hu p12
   let p14:=nn (fun hu=>k24 p4 hu p13)
   let p15:=fun hu=>k100 hu p14
   let p16:=fun hu=>k355 hu
   k8 p9 p15 p16
  have k364:c 1 = 2 → False :=fun a0=>
   let p0:=fun hu=>k61 a0 hu
   k363 p0
  have k365:c 1 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k278 hu
   let p1:=fun hu=>k364 hu
   k2 a0 p0 p1
  have k366:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k62 hu a0
   k365 p0
  have k367:c 34 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k348 hu
   k35 p0 p1 a0
  have k368:c 25 = 2 → False :=fun a0=>
   let p0:=fun hu=>k219 a0 hu
   k367 p0
  have k369:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k246 hu a0
   k367 p0
  have k370:c 25 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k285 hu
   let p1:=fun hu=>k368 hu
   k26 a0 p0 p1
  have k371:c 36 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k344 hu
   let p1:=fun hu=>k369 hu
   k37 p0 a0 p1
  have k372:c 16 = 0 → False :=fun a0=>
   let p0:=fun hu=>k164 a0 hu
   k370 p0
  have k373:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k168 a0 hu
   k371 p0
  have k374:c 16 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k372 hu
   let p1:=fun hu=>k373 hu
   k16 p0 p1 a0
  have k375:c 10 = 2 → False :=fun a0=>
   let p0:=fun hu=>k125 a0 hu
   k374 p0
  have k376:c 35 = 2 → False :=fun a0=>
   let p0:=fun hu=>k167 hu a0
   k374 p0
  have k377:c 35 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k289 hu
   let p1:=fun hu=>k376 hu
   k36 a0 p0 p1
  have k378:c 5 = 0 → False :=fun a0=>
   let p0:=fun hu=>k92 a0 hu
   k377 p0
  have k379:c 4 = 2 → False :=fun a0=>
   let p0:=fun hu=>k287 hu
   let p1:=fun hu=>k84 a0 hu
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k127 hu p2
   let p4:=fun hu=>k378 hu
   let p5:=fun hu=>k80 a0 hu
   let p6:=nn (fun hu=>k6 p4 hu p5)
   let p7:=fun hu=>k88 p6 hu
   let p8:=fun hu=>k375 hu
   k11 p3 p7 p8
  have k380:c 4 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k362 hu
   let p1:=fun hu=>k379 hu
   k5 p0 a0 p1
  have k381:c 5 = 1 → False :=fun a0=>
   let p0:=fun hu=>k79 hu a0
   k380 p0
  have k382:c 49 = 1 → False :=fun a0=>
   let p0:=fun hu=>k86 hu a0
   k380 p0
  have k383:c 5 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k381 hu
   k6 p0 p1 a0
  have k384:c 49 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k382 hu
   let p1:=fun hu=>k358 hu
   k51 a0 p0 p1
  have k385:c 22 = 2 → False :=fun a0=>
   let p0:=fun hu=>k91 hu a0
   k383 p0
  have k386:c 22 = 0 → False :=fun a0=>
   let p0:=fun hu=>k210 a0 hu
   k384 p0
  have k387:False :=
   let p0:=fun hu=>k386 hu
   let p1:=fun hu=>k283 hu
   let p2:=fun hu=>k385 hu
   k23 p0 p1 p2
  exact k387
