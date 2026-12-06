import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27530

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

end PEqualNP.Outside.L_lib_27530

open PEqualNP.Outside.L_lib_27530 in
theorem PEqualNP.Outside.L_lib_27530 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 15), (0, 23), (0, 33), (1, 11), (1, 36), (1, 38), (1, 42), (2, 9), (2, 25), (2, 27), (3, 5), (3, 8), (3, 31), (3, 32), (4, 7), (4, 11), (4, 18), (4, 38), (5, 10), (5, 29), (6, 14), (6, 15), (6, 26), (7, 13), (7, 19), (7, 28), (8, 10), (8, 20), (9, 19), (9, 30), (9, 36), (10, 15), (10, 21), (10, 33), (10, 37), (10, 40), (11, 16), (11, 24), (12, 16), (12, 22), (12, 24), (12, 26), (13, 18), (13, 39), (13, 41), (14, 18), (14, 32), (14, 35), (14, 39), (15, 25), (16, 18), (16, 35), (17, 23), (17, 28), (17, 31), (17, 43), (19, 27), (19, 41), (20, 23), (20, 31), (20, 33), (21, 22), (21, 26), (22, 30), (22, 40), (23, 27), (24, 30), (24, 36), (25, 30), (25, 40), (26, 35), (26, 37), (27, 28), (28, 38), (29, 32), (29, 35), (29, 37), (31, 34), (32, 34), (34, 39), (34, 43), (36, 41), (38, 43), (39, 42), (41, 42), (42, 43)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 10) (col0 15) (col0 n)
  have h : ∀ e ∈ [(0, 2), (0, 15), (0, 23), (0, 33), (1, 11), (1, 36), (1, 38), (1, 42), (2, 9), (2, 25), (2, 27), (3, 5), (3, 8), (3, 31), (3, 32), (4, 7), (4, 11), (4, 18), (4, 38), (5, 10), (5, 29), (6, 14), (6, 15), (6, 26), (7, 13), (7, 19), (7, 28), (8, 10), (8, 20), (9, 19), (9, 30), (9, 36), (10, 15), (10, 21), (10, 33), (10, 37), (10, 40), (11, 16), (11, 24), (12, 16), (12, 22), (12, 24), (12, 26), (13, 18), (13, 39), (13, 41), (14, 18), (14, 32), (14, 35), (14, 39), (15, 25), (16, 18), (16, 35), (17, 23), (17, 28), (17, 31), (17, 43), (19, 27), (19, 41), (20, 23), (20, 31), (20, 33), (21, 22), (21, 26), (22, 30), (22, 40), (23, 27), (24, 30), (24, 36), (25, 30), (25, 40), (26, 35), (26, 37), (27, 28), (28, 38), (29, 32), (29, 35), (29, 37), (31, 34), (32, 34), (34, 39), (34, 43), (36, 41), (38, 43), (39, 42), (41, 42), (42, 43)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 10) (col0 15) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 10 = 0 := perm_left (col0 10) (col0 15)
  have cv0 : col 15 = 1 := perm_right (col0 10) (col0 15) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e86 := (peel h).1
  have cl0 : col 10 ≠ 0 → False := fun h => h cu0
  have cl1 : col 15 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl7 : col 1 = 0 → col 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl8 : col 1 = 0 → col 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl9 : col 1 = 1 → col 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl12 : col 2 = 0 → col 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl15 : col 3 = 0 → col 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl19 : col 4 = 0 → col 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl31 : col 7 = 0 → col 7 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl33 : col 7 = 1 → col 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl41 : col 9 = 1 → col 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl47 : col 11 = 0 → col 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl48 : col 11 = 0 → col 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl49 : col 11 = 1 → col 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl51 : col 12 = 0 → col 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl52 : col 12 = 0 → col 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl60 : col 14 = 0 → col 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl61 : col 14 = 1 → col 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl69 : col 16 = 1 → col 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl71 : col 17 = 0 → col 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl72 : col 17 = 0 → col 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl73 : col 17 = 1 → col 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl75 : col 18 = 0 → col 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl76 : col 18 = 0 → col 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl77 : col 18 = 1 → col 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl79 : col 19 = 0 → col 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl80 : col 19 = 0 → col 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl93 : col 22 = 1 → col 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl96 : col 23 = 0 → col 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl99 : col 24 = 0 → col 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl107 : col 26 = 0 → col 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl108 : col 26 = 0 → col 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl109 : col 26 = 1 → col 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl113 : col 27 = 1 → col 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl115 : col 28 = 0 → col 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl116 : col 28 = 0 → col 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl120 : col 29 = 0 → col 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl121 : col 29 = 1 → col 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl124 : col 30 = 0 → col 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl131 : col 32 = 0 → col 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl143 : col 35 = 0 → col 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl145 : col 35 = 1 → col 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl147 : col 36 = 0 → col 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl148 : col 36 = 0 → col 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl149 : col 36 = 1 → col 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl156 : col 38 = 0 → col 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl161 : col 39 = 1 → col 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl171 : col 42 = 0 → col 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl174 : col 43 ≠ 0 → col 43 ≠ 1 → col 43 ≠ 2 → False := fun h0 h1 h2 => fc (col 43) h0 h1 h2
  have cl178 : col 0 = 0 → col 2 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl180 : col 0 = 2 → col 2 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl182 : col 0 = 1 → col 15 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl184 : col 0 = 0 → col 23 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl186 : col 0 = 2 → col 23 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl189 : col 0 = 2 → col 33 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl190 : col 1 = 0 → col 11 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl191 : col 1 = 1 → col 11 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl192 : col 1 = 2 → col 11 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl193 : col 1 = 0 → col 36 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl194 : col 1 = 1 → col 36 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl195 : col 1 = 2 → col 36 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl196 : col 1 = 0 → col 38 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl197 : col 1 = 1 → col 38 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl198 : col 1 = 2 → col 38 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl199 : col 1 = 0 → col 42 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl200 : col 1 = 1 → col 42 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl201 : col 1 = 2 → col 42 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl202 : col 2 = 0 → col 9 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl203 : col 2 = 1 → col 9 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl204 : col 2 = 2 → col 9 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl205 : col 2 = 0 → col 25 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl207 : col 2 = 2 → col 25 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl208 : col 2 = 0 → col 27 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl209 : col 2 = 1 → col 27 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl210 : col 2 = 2 → col 27 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl212 : col 3 = 1 → col 5 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl213 : col 3 = 2 → col 5 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl215 : col 3 = 1 → col 8 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl216 : col 3 = 2 → col 8 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl217 : col 3 = 0 → col 31 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl218 : col 3 = 1 → col 31 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl219 : col 3 = 2 → col 31 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl220 : col 3 = 0 → col 32 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl221 : col 3 = 1 → col 32 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl222 : col 3 = 2 → col 32 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl223 : col 4 = 0 → col 7 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl224 : col 4 = 1 → col 7 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl225 : col 4 = 2 → col 7 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl226 : col 4 = 0 → col 11 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl227 : col 4 = 1 → col 11 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl228 : col 4 = 2 → col 11 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl229 : col 4 = 0 → col 18 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl230 : col 4 = 1 → col 18 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl231 : col 4 = 2 → col 18 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl232 : col 4 = 0 → col 38 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl233 : col 4 = 1 → col 38 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl234 : col 4 = 2 → col 38 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl235 : col 5 = 0 → col 10 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl239 : col 5 = 1 → col 29 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl240 : col 5 = 2 → col 29 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl241 : col 6 = 0 → col 14 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl243 : col 6 = 2 → col 14 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl245 : col 6 = 1 → col 15 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl247 : col 6 = 0 → col 26 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl249 : col 6 = 2 → col 26 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl250 : col 7 = 0 → col 13 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl251 : col 7 = 1 → col 13 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl252 : col 7 = 2 → col 13 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl253 : col 7 = 0 → col 19 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl254 : col 7 = 1 → col 19 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl255 : col 7 = 2 → col 19 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl256 : col 7 = 0 → col 28 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl257 : col 7 = 1 → col 28 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl258 : col 7 = 2 → col 28 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl259 : col 8 = 0 → col 10 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl263 : col 8 = 1 → col 20 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl264 : col 8 = 2 → col 20 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl265 : col 9 = 0 → col 19 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl266 : col 9 = 1 → col 19 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl267 : col 9 = 2 → col 19 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl268 : col 9 = 0 → col 30 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl269 : col 9 = 1 → col 30 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl270 : col 9 = 2 → col 30 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl271 : col 9 = 0 → col 36 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl272 : col 9 = 1 → col 36 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl273 : col 9 = 2 → col 36 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl277 : col 10 = 0 → col 21 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl280 : col 10 = 0 → col 33 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl283 : col 10 = 0 → col 37 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl286 : col 10 = 0 → col 40 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl289 : col 11 = 0 → col 16 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl290 : col 11 = 1 → col 16 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl291 : col 11 = 2 → col 16 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl292 : col 11 = 0 → col 24 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl293 : col 11 = 1 → col 24 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl294 : col 11 = 2 → col 24 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl295 : col 12 = 0 → col 16 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl296 : col 12 = 1 → col 16 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl297 : col 12 = 2 → col 16 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl298 : col 12 = 0 → col 22 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl299 : col 12 = 1 → col 22 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl300 : col 12 = 2 → col 22 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl301 : col 12 = 0 → col 24 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl302 : col 12 = 1 → col 24 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl303 : col 12 = 2 → col 24 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl304 : col 12 = 0 → col 26 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl305 : col 12 = 1 → col 26 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl306 : col 12 = 2 → col 26 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl307 : col 13 = 0 → col 18 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl308 : col 13 = 1 → col 18 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl309 : col 13 = 2 → col 18 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl310 : col 13 = 0 → col 39 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl311 : col 13 = 1 → col 39 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl312 : col 13 = 2 → col 39 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl313 : col 13 = 0 → col 41 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl314 : col 13 = 1 → col 41 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl315 : col 13 = 2 → col 41 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl316 : col 14 = 0 → col 18 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl317 : col 14 = 1 → col 18 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl318 : col 14 = 2 → col 18 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl319 : col 14 = 0 → col 32 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl320 : col 14 = 1 → col 32 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl321 : col 14 = 2 → col 32 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl322 : col 14 = 0 → col 35 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl323 : col 14 = 1 → col 35 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl324 : col 14 = 2 → col 35 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl325 : col 14 = 0 → col 39 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl326 : col 14 = 1 → col 39 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl327 : col 14 = 2 → col 39 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl329 : col 15 = 1 → col 25 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl331 : col 16 = 0 → col 18 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl332 : col 16 = 1 → col 18 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl333 : col 16 = 2 → col 18 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl334 : col 16 = 0 → col 35 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl335 : col 16 = 1 → col 35 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl336 : col 16 = 2 → col 35 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl337 : col 17 = 0 → col 23 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl338 : col 17 = 1 → col 23 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl339 : col 17 = 2 → col 23 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl340 : col 17 = 0 → col 28 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl341 : col 17 = 1 → col 28 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl342 : col 17 = 2 → col 28 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl343 : col 17 = 0 → col 31 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl344 : col 17 = 1 → col 31 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl345 : col 17 = 2 → col 31 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl346 : col 17 = 0 → col 43 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl347 : col 17 = 1 → col 43 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl348 : col 17 = 2 → col 43 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl349 : col 19 = 0 → col 27 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl350 : col 19 = 1 → col 27 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl351 : col 19 = 2 → col 27 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl352 : col 19 = 0 → col 41 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl353 : col 19 = 1 → col 41 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl354 : col 19 = 2 → col 41 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl355 : col 20 = 0 → col 23 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl356 : col 20 = 1 → col 23 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl357 : col 20 = 2 → col 23 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl358 : col 20 = 0 → col 31 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl360 : col 20 = 2 → col 31 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl362 : col 20 = 1 → col 33 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl365 : col 21 = 1 → col 22 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl366 : col 21 = 2 → col 22 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl368 : col 21 = 1 → col 26 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl369 : col 21 = 2 → col 26 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl370 : col 22 = 0 → col 30 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl371 : col 22 = 1 → col 30 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl372 : col 22 = 2 → col 30 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl374 : col 22 = 1 → col 40 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl375 : col 22 = 2 → col 40 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl376 : col 23 = 0 → col 27 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl377 : col 23 = 1 → col 27 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl378 : col 23 = 2 → col 27 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl379 : col 24 = 0 → col 30 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl380 : col 24 = 1 → col 30 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl381 : col 24 = 2 → col 30 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl382 : col 24 = 0 → col 36 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl383 : col 24 = 1 → col 36 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl384 : col 24 = 2 → col 36 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl385 : col 25 = 0 → col 30 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl387 : col 25 = 2 → col 30 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl390 : col 25 = 2 → col 40 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl391 : col 26 = 0 → col 35 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl392 : col 26 = 1 → col 35 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl393 : col 26 = 2 → col 35 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl395 : col 26 = 1 → col 37 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl396 : col 26 = 2 → col 37 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl397 : col 27 = 0 → col 28 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl398 : col 27 = 1 → col 28 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl399 : col 27 = 2 → col 28 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl400 : col 28 = 0 → col 38 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl401 : col 28 = 1 → col 38 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl402 : col 28 = 2 → col 38 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl403 : col 29 = 0 → col 32 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl404 : col 29 = 1 → col 32 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl405 : col 29 = 2 → col 32 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl406 : col 29 = 0 → col 35 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl407 : col 29 = 1 → col 35 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl408 : col 29 = 2 → col 35 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl410 : col 29 = 1 → col 37 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl411 : col 29 = 2 → col 37 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl412 : col 31 = 0 → col 34 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl413 : col 31 = 1 → col 34 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl414 : col 31 = 2 → col 34 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl415 : col 32 = 0 → col 34 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl416 : col 32 = 1 → col 34 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl417 : col 32 = 2 → col 34 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl418 : col 34 = 0 → col 39 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl419 : col 34 = 1 → col 39 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl420 : col 34 = 2 → col 39 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl421 : col 34 = 0 → col 43 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl422 : col 34 = 1 → col 43 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl423 : col 34 = 2 → col 43 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl424 : col 36 = 0 → col 41 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl425 : col 36 = 1 → col 41 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl426 : col 36 = 2 → col 41 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl427 : col 38 = 0 → col 43 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl428 : col 38 = 1 → col 43 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl429 : col 38 = 2 → col 43 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl430 : col 39 = 0 → col 42 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl431 : col 39 = 1 → col 42 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl432 : col 39 = 2 → col 42 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl433 : col 41 = 0 → col 42 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl434 : col 41 = 1 → col 42 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl435 : col 41 = 2 → col 42 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl436 : col 42 = 0 → col 43 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have cl437 : col 42 = 1 → col 43 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have cl438 : col 42 = 2 → col 43 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have cl443 : col 0 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl182 a0 p0
  have cl444 : col 5 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl235 a0 p0
  have cl445 : col 6 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl245 a0 p0
  have cl446 : col 8 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl259 a0 p0
  have cl447 : col 21 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl277 p0 a0
  have cl448 : col 33 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl280 p0 a0
  have cl449 : col 37 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl283 p0 a0
  have cl450 : col 40 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl286 p0 a0
  have cl451 : col 25 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl329 p0 a0
  have cl452 : col 7 = 0 → col 11 ≠ 0 → col 16 ≠ 2 → col 4 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl250 a0 hu
    let p1 := of_not_ne (fun hu => cl54 p0 hu a4)
    let p2 := fun hu => cl308 p1 hu
    let p3 := fun hu => cl223 hu a0
    let p4 := of_not_ne (fun hu => cl18 p3 a3 hu)
    let p5 := fun hu => cl231 p4 hu
    let p6 := of_not_ne (fun hu => cl74 hu p2 p5)
    let p7 := fun hu => cl331 hu p6
    let p8 := fun hu => cl228 p4 hu
    let p9 := of_not_ne (fun hu => cl46 a1 hu p8)
    let p10 := fun hu => cl290 p9 hu
    cl66 p7 p10 a2
  have cl453 : col 30 = 2 → col 23 ≠ 0 → col 16 ≠ 2 → col 36 = 1 → col 38 = 1 → col 41 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl401 hu a4
    let p1 := fun hu => cl383 hu a3
    let p2 := fun hu => cl381 hu a0
    let p3 := of_not_ne (fun hu => cl98 hu p1 p2)
    let p4 := fun hu => cl292 hu p3
    let p5 := fun hu => cl233 hu a4
    let p6 := fun hu => cl315 hu a5
    let p7 := fun hu => cl452 hu p4 a2 p5 p6
    let p8 := fun hu => cl272 hu a3
    let p9 := fun hu => cl270 hu a0
    let p10 := of_not_ne (fun hu => cl38 hu p8 p9)
    let p11 := fun hu => cl265 p10 hu
    let p12 := fun hu => cl354 hu a5
    let p13 := of_not_ne (fun hu => cl78 p11 hu p12)
    let p14 := fun hu => cl254 hu p13
    let p15 := of_not_ne (fun hu => cl30 p7 p14 hu)
    let p16 := fun hu => cl258 p15 hu
    let p17 := of_not_ne (fun hu => cl114 hu p0 p16)
    let p18 := fun hu => cl340 hu p17
    let p19 := of_not_ne (fun hu => cl70 p18 hu a6)
    let p20 := fun hu => cl338 p19 hu
    let p21 := fun hu => cl397 hu p17
    let p22 := fun hu => cl350 p13 hu
    let p23 := of_not_ne (fun hu => cl110 p21 p22 hu)
    let p24 := fun hu => cl378 hu p23
    cl94 a1 p20 p24
  have cl454 : col 27 = 1 → col 9 ≠ 1 → col 2 ≠ 0 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl350 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu p0 a3)
    let p2 := fun hu => cl265 hu p1
    let p3 := fun hu => cl209 hu a0
    let p4 := of_not_ne (fun hu => cl10 a2 p3 hu)
    let p5 := fun hu => cl204 p4 hu
    cl38 p2 a1 p5
  have cl455 : col 27 = 0 → col 7 ≠ 0 → col 28 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl349 hu a0
    let p1 := of_not_ne (fun hu => cl78 p0 hu a3)
    let p2 := fun hu => cl254 hu p1
    let p3 := fun hu => cl397 a0 hu
    let p4 := of_not_ne (fun hu => cl114 p3 a2 hu)
    let p5 := fun hu => cl258 hu p4
    cl30 a1 p2 p5
  have cl456 : col 27 = 2 → col 23 ≠ 0 → col 28 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl399 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu a2 p0)
    let p2 := fun hu => cl340 hu p1
    let p3 := fun hu => cl378 hu a0
    let p4 := of_not_ne (fun hu => cl94 a1 hu p3)
    let p5 := fun hu => cl338 hu p4
    cl70 p2 p5 a3
  have cl457 : col 23 ≠ 0 → col 16 ≠ 2 → col 36 = 1 → col 38 = 1 → col 40 = 2 → col 41 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl390 hu a4
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl385 p2 hu
    let p4 := fun hu => cl453 hu a0 a1 a2 a3 a5 a6
    let p5 := of_not_ne (fun hu => cl122 p3 hu p4)
    let p6 := fun hu => cl371 hu p5
    let p7 := fun hu => cl375 hu a4
    let p8 := of_not_ne (fun hu => cl90 hu p6 p7)
    let p9 := fun hu => cl298 hu p8
    let p10 := fun hu => cl272 hu a2
    let p11 := fun hu => cl205 hu p2
    let p12 := fun hu => cl354 hu a5
    let p13 := fun hu => cl454 hu p10 p11 p12
    let p14 := fun hu => cl401 hu a3
    let p15 := fun hu => cl456 hu a0 p14 a6
    let p16 := of_not_ne (fun hu => cl110 hu p13 p15)
    let p17 := of_not_ne (fun hu => cl455 p16 hu p14 p12)
    let p18 := fun hu => cl233 hu a3
    let p19 := fun hu => cl315 hu a5
    let p20 := of_not_ne (fun hu => cl452 p17 hu a1 p18 p19)
    let p21 := fun hu => cl289 p20 hu
    let p22 := of_not_ne (fun hu => cl66 p21 hu a1)
    let p23 := fun hu => cl296 hu p22
    let p24 := fun hu => cl292 p20 hu
    let p25 := fun hu => cl383 hu a2
    let p26 := of_not_ne (fun hu => cl98 p24 p25 hu)
    let p27 := fun hu => cl303 hu p26
    cl50 p9 p23 p27
  have cl458 : col 34 = 1 → col 20 = 2 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl416 hu a0
    let p1 := fun hu => cl413 hu a0
    let p2 := fun hu => cl360 a1 hu
    let p3 := of_not_ne (fun hu => cl126 hu p1 p2)
    let p4 := fun hu => cl217 hu p3
    let p5 := fun hu => cl446 hu
    let p6 := fun hu => cl264 hu a1
    let p7 := of_not_ne (fun hu => cl34 p5 hu p6)
    let p8 := fun hu => cl215 hu p7
    let p9 := of_not_ne (fun hu => cl14 p4 p8 hu)
    let p10 := fun hu => cl222 p9 hu
    let p11 := of_not_ne (fun hu => cl130 hu p0 p10)
    let p12 := fun hu => cl403 hu p11
    let p13 := fun hu => cl444 hu
    let p14 := fun hu => cl213 p9 hu
    let p15 := of_not_ne (fun hu => cl22 p13 hu p14)
    let p16 := fun hu => cl239 p15 hu
    cl118 p12 p16 a2
  have cl459 : col 23 = 0 → col 29 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl337 hu a0
    let p1 := fun hu => cl348 hu a2
    let p2 := of_not_ne (fun hu => cl70 p0 hu p1)
    let p3 := fun hu => cl344 p2 hu
    let p4 := fun hu => cl355 hu a0
    let p5 := fun hu => cl448 hu
    let p6 := fun hu => cl184 hu a0
    let p7 := fun hu => cl443 hu
    let p8 := of_not_ne (fun hu => cl2 p6 p7 hu)
    let p9 := fun hu => cl189 p8 hu
    let p10 := of_not_ne (fun hu => cl134 p5 hu p9)
    let p11 := fun hu => cl362 hu p10
    let p12 := of_not_ne (fun hu => cl82 p4 p11 hu)
    let p13 := fun hu => cl360 p12 hu
    let p14 := of_not_ne (fun hu => cl126 hu p3 p13)
    let p15 := fun hu => cl458 hu p12 a1
    let p16 := fun hu => cl423 hu a2
    let p17 := of_not_ne (fun hu => cl138 hu p15 p16)
    cl412 p14 p17
  have cl460 : col 36 = 1 → col 23 ≠ 0 → col 26 ≠ 2 → col 38 = 1 → col 14 ≠ 2 → col 40 = 2 → col 41 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl390 hu a5
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl385 p2 hu
    let p4 := fun hu => cl272 hu a0
    let p5 := fun hu => cl205 hu p2
    let p6 := fun hu => cl354 hu a6
    let p7 := fun hu => cl454 hu p4 p5 p6
    let p8 := fun hu => cl401 hu a3
    let p9 := fun hu => cl456 hu a1 p8 a7
    let p10 := of_not_ne (fun hu => cl110 hu p7 p9)
    let p11 := of_not_ne (fun hu => cl455 p10 hu p8 p6)
    let p12 := fun hu => cl250 p11 hu
    let p13 := fun hu => cl315 hu a6
    let p14 := of_not_ne (fun hu => cl54 p12 hu p13)
    let p15 := fun hu => cl308 p14 hu
    let p16 := of_not_ne (fun hu => cl457 a1 hu a0 a3 a5 a6 a7)
    let p17 := fun hu => cl333 p16 hu
    let p18 := of_not_ne (fun hu => cl74 hu p15 p17)
    let p19 := fun hu => cl316 hu p18
    let p20 := of_not_ne (fun hu => cl58 p19 hu a4)
    let p21 := fun hu => cl323 p20 hu
    let p22 := fun hu => cl336 p16 hu
    let p23 := of_not_ne (fun hu => cl142 hu p21 p22)
    let p24 := fun hu => cl391 hu p23
    let p25 := of_not_ne (fun hu => cl106 p24 hu a2)
    let p26 := fun hu => cl305 hu p25
    let p27 := fun hu => cl297 hu p16
    let p28 := of_not_ne (fun hu => cl50 hu p26 p27)
    let p29 := fun hu => cl298 p28 hu
    let p30 := fun hu => cl375 hu a5
    let p31 := of_not_ne (fun hu => cl90 p29 hu p30)
    let p32 := fun hu => cl371 p31 hu
    let p33 := fun hu => cl301 p28 hu
    let p34 := fun hu => cl383 hu a0
    let p35 := of_not_ne (fun hu => cl98 p33 p34 hu)
    let p36 := fun hu => cl381 p35 hu
    cl122 p3 p32 p36
  have cl461 : col 27 = 0 → col 16 = 2 → col 9 ≠ 0 → col 26 ≠ 2 → col 28 ≠ 1 → col 14 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl354 hu a7
    let p1 := of_not_ne (fun hu => cl455 a0 hu a4 p0)
    let p2 := fun hu => cl250 p1 hu
    let p3 := fun hu => cl315 hu a7
    let p4 := of_not_ne (fun hu => cl54 p2 hu p3)
    let p5 := fun hu => cl308 p4 hu
    let p6 := fun hu => cl333 a1 hu
    let p7 := of_not_ne (fun hu => cl74 hu p5 p6)
    let p8 := fun hu => cl316 hu p7
    let p9 := of_not_ne (fun hu => cl58 p8 hu a5)
    let p10 := fun hu => cl323 p9 hu
    let p11 := fun hu => cl336 a1 hu
    let p12 := of_not_ne (fun hu => cl142 hu p10 p11)
    let p13 := fun hu => cl391 hu p12
    let p14 := fun hu => cl451 hu
    let p15 := fun hu => cl390 hu a6
    let p16 := of_not_ne (fun hu => cl102 hu p14 p15)
    let p17 := fun hu => cl385 p16 hu
    let p18 := fun hu => cl349 hu a0
    let p19 := of_not_ne (fun hu => cl78 p18 hu p0)
    let p20 := fun hu => cl266 hu p19
    let p21 := of_not_ne (fun hu => cl38 a2 p20 hu)
    let p22 := fun hu => cl270 p21 hu
    let p23 := of_not_ne (fun hu => cl122 p17 hu p22)
    let p24 := fun hu => cl371 hu p23
    let p25 := fun hu => cl375 hu a6
    let p26 := of_not_ne (fun hu => cl90 hu p24 p25)
    let p27 := fun hu => cl298 hu p26
    let p28 := fun hu => cl297 hu a1
    let p29 := of_not_ne (fun hu => cl50 p27 hu p28)
    let p30 := fun hu => cl305 p29 hu
    cl106 p13 p30 a3
  have cl462 : col 16 = 2 → col 11 ≠ 2 → col 24 ≠ 0 → col 9 ≠ 0 → col 27 ≠ 2 → col 26 ≠ 2 → col 38 = 1 → col 14 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl401 hu a6
    let p1 := fun hu => cl461 hu a0 a3 a5 p0 a7 a8 a9
    let p2 := of_not_ne (fun hu => cl110 p1 hu a4)
    let p3 := fun hu => cl350 hu p2
    let p4 := fun hu => cl354 hu a9
    let p5 := of_not_ne (fun hu => cl78 hu p3 p4)
    let p6 := fun hu => cl253 hu p5
    let p7 := fun hu => cl451 hu
    let p8 := fun hu => cl390 hu a8
    let p9 := of_not_ne (fun hu => cl102 hu p7 p8)
    let p10 := fun hu => cl385 p9 hu
    let p11 := fun hu => cl205 hu p9
    let p12 := of_not_ne (fun hu => cl454 p2 hu p11 p4)
    let p13 := fun hu => cl269 p12 hu
    let p14 := of_not_ne (fun hu => cl122 p10 p13 hu)
    let p15 := fun hu => cl381 hu p14
    let p16 := of_not_ne (fun hu => cl98 a2 hu p15)
    let p17 := fun hu => cl293 hu p16
    let p18 := of_not_ne (fun hu => cl46 hu p17 a1)
    let p19 := fun hu => cl226 hu p18
    let p20 := fun hu => cl233 hu a6
    let p21 := of_not_ne (fun hu => cl18 p19 p20 hu)
    let p22 := fun hu => cl225 p21 hu
    let p23 := of_not_ne (fun hu => cl30 p6 hu p22)
    let p24 := fun hu => cl251 p23 hu
    let p25 := fun hu => cl315 hu a9
    let p26 := of_not_ne (fun hu => cl54 hu p24 p25)
    let p27 := fun hu => cl307 p26 hu
    let p28 := fun hu => cl302 hu p16
    let p29 := fun hu => cl297 hu a0
    let p30 := of_not_ne (fun hu => cl50 hu p28 p29)
    let p31 := fun hu => cl304 p30 hu
    let p32 := of_not_ne (fun hu => cl106 p31 hu a5)
    let p33 := fun hu => cl392 p32 hu
    let p34 := fun hu => cl336 a0 hu
    let p35 := of_not_ne (fun hu => cl142 hu p33 p34)
    let p36 := fun hu => cl322 hu p35
    let p37 := of_not_ne (fun hu => cl58 p36 hu a7)
    let p38 := fun hu => cl317 p37 hu
    let p39 := fun hu => cl333 a0 hu
    cl74 p27 p38 p39
  have cl463 : col 27 = 1 → col 16 ≠ 2 → col 11 ≠ 2 → col 24 ≠ 0 → col 4 ≠ 1 → col 25 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl385 a5 hu
    let p1 := fun hu => cl205 hu a5
    let p2 := fun hu => cl354 hu a6
    let p3 := of_not_ne (fun hu => cl454 a0 hu p1 p2)
    let p4 := fun hu => cl269 p3 hu
    let p5 := of_not_ne (fun hu => cl122 p0 p4 hu)
    let p6 := fun hu => cl381 hu p5
    let p7 := of_not_ne (fun hu => cl98 a3 hu p6)
    let p8 := fun hu => cl293 hu p7
    let p9 := of_not_ne (fun hu => cl46 hu p8 a2)
    let p10 := fun hu => cl289 p9 hu
    let p11 := of_not_ne (fun hu => cl66 p10 hu a1)
    let p12 := fun hu => cl332 p11 hu
    let p13 := fun hu => cl226 hu p9
    let p14 := of_not_ne (fun hu => cl18 p13 a4 hu)
    let p15 := fun hu => cl231 p14 hu
    let p16 := of_not_ne (fun hu => cl74 hu p12 p15)
    let p17 := fun hu => cl307 hu p16
    let p18 := fun hu => cl350 hu a0
    let p19 := of_not_ne (fun hu => cl78 hu p18 p2)
    let p20 := fun hu => cl253 hu p19
    let p21 := fun hu => cl225 p14 hu
    let p22 := of_not_ne (fun hu => cl30 p20 hu p21)
    let p23 := fun hu => cl251 p22 hu
    let p24 := fun hu => cl315 hu a6
    cl54 p17 p23 p24
  have cl464 : col 37 = 2 → col 38 = 1 → col 14 ≠ 2 → col 40 = 2 → col 41 = 2 → col 1 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl390 hu a3
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl385 p2 hu
    let p4 := fun hu => cl411 hu a0
    let p5 := fun hu => cl459 hu p4 a6
    let p6 := fun hu => cl396 hu a0
    let p7 := fun hu => cl348 hu a6
    let p8 := fun hu => cl460 hu p5 p6 a1 a2 a3 a4 p7
    let p9 := fun hu => cl426 hu a4
    let p10 := of_not_ne (fun hu => cl146 hu p8 p9)
    let p11 := fun hu => cl271 hu p10
    let p12 := fun hu => cl193 hu p10
    let p13 := of_not_ne (fun hu => cl6 p12 a5 hu)
    let p14 := fun hu => cl192 p13 hu
    let p15 := fun hu => cl382 hu p10
    let p16 := fun hu => cl401 hu a1
    let p17 := fun hu => cl456 hu p5 p16 p7
    let p18 := fun hu => cl462 hu p14 p15 p11 p17 p6 a1 a2 a3 a4
    let p19 := fun hu => cl233 hu a1
    let p20 := fun hu => cl463 hu p18 p14 p15 p19 p2 a4
    let p21 := of_not_ne (fun hu => cl110 hu p20 p17)
    let p22 := fun hu => cl349 hu p21
    let p23 := fun hu => cl354 hu a4
    let p24 := of_not_ne (fun hu => cl78 p22 hu p23)
    let p25 := fun hu => cl266 hu p24
    let p26 := of_not_ne (fun hu => cl38 p11 p25 hu)
    let p27 := fun hu => cl270 p26 hu
    let p28 := of_not_ne (fun hu => cl122 p3 hu p27)
    let p29 := fun hu => cl371 hu p28
    let p30 := fun hu => cl375 hu a3
    let p31 := of_not_ne (fun hu => cl90 hu p29 p30)
    let p32 := fun hu => cl298 hu p31
    let p33 := of_not_ne (fun hu => cl455 p21 hu p16 p23)
    let p34 := fun hu => cl315 hu a4
    let p35 := of_not_ne (fun hu => cl452 p33 hu p18 p19 p34)
    let p36 := fun hu => cl289 p35 hu
    let p37 := of_not_ne (fun hu => cl66 p36 hu p18)
    let p38 := fun hu => cl296 hu p37
    let p39 := fun hu => cl380 hu p28
    let p40 := of_not_ne (fun hu => cl98 p15 p39 hu)
    let p41 := fun hu => cl303 hu p40
    cl50 p32 p38 p41
  have cl465 : col 27 = 0 → col 16 ≠ 2 → col 38 = 1 → col 40 = 2 → col 41 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl390 hu a3
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl385 p2 hu
    let p4 := fun hu => cl376 hu a0
    let p5 := fun hu => cl457 p4 a1 hu a2 a3 a4 a5
    let p6 := fun hu => cl426 hu a4
    let p7 := of_not_ne (fun hu => cl146 hu p5 p6)
    let p8 := fun hu => cl271 hu p7
    let p9 := fun hu => cl349 hu a0
    let p10 := fun hu => cl354 hu a4
    let p11 := of_not_ne (fun hu => cl78 p9 hu p10)
    let p12 := fun hu => cl266 hu p11
    let p13 := of_not_ne (fun hu => cl38 p8 p12 hu)
    let p14 := fun hu => cl270 p13 hu
    let p15 := of_not_ne (fun hu => cl122 p3 hu p14)
    let p16 := fun hu => cl371 hu p15
    let p17 := fun hu => cl375 hu a3
    let p18 := of_not_ne (fun hu => cl90 hu p16 p17)
    let p19 := fun hu => cl298 hu p18
    let p20 := fun hu => cl401 hu a2
    let p21 := of_not_ne (fun hu => cl455 a0 hu p20 p10)
    let p22 := fun hu => cl233 hu a2
    let p23 := fun hu => cl315 hu a4
    let p24 := of_not_ne (fun hu => cl452 p21 hu a1 p22 p23)
    let p25 := fun hu => cl289 p24 hu
    let p26 := of_not_ne (fun hu => cl66 p25 hu a1)
    let p27 := fun hu => cl296 hu p26
    let p28 := fun hu => cl382 hu p7
    let p29 := fun hu => cl380 hu p15
    let p30 := of_not_ne (fun hu => cl98 p28 p29 hu)
    let p31 := fun hu => cl303 hu p30
    cl50 p19 p27 p31
  have cl466 : col 27 = 1 → col 16 ≠ 2 → col 4 ≠ 1 → col 25 = 0 → col 41 = 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl205 hu a3
    let p1 := fun hu => cl354 hu a4
    let p2 := of_not_ne (fun hu => cl454 a0 hu p0 p1)
    let p3 := fun hu => cl272 p2 hu
    let p4 := fun hu => cl426 hu a4
    let p5 := of_not_ne (fun hu => cl146 hu p3 p4)
    let p6 := fun hu => cl193 hu p5
    let p7 := of_not_ne (fun hu => cl6 p6 a5 hu)
    let p8 := fun hu => cl382 hu p5
    let p9 := of_not_ne (fun hu => cl463 a0 a1 hu p8 a2 a3 a4)
    cl192 p7 p9
  have cl467 : col 16 ≠ 2 → col 38 = 1 → col 14 ≠ 2 → col 40 = 2 → col 41 = 2 → col 1 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl348 hu a6
    let p1 := fun hu => cl465 hu a0 a1 a3 a4 p0
    let p2 := fun hu => cl233 hu a1
    let p3 := fun hu => cl451 hu
    let p4 := fun hu => cl390 hu a3
    let p5 := of_not_ne (fun hu => cl102 hu p3 p4)
    let p6 := fun hu => cl466 hu a0 p2 p5 a4 a5
    let p7 := of_not_ne (fun hu => cl110 p1 p6 hu)
    let p8 := fun hu => cl401 hu a1
    let p9 := of_not_ne (fun hu => cl456 p7 hu p8 p0)
    let p10 := fun hu => cl337 hu p9
    let p11 := of_not_ne (fun hu => cl70 p10 hu p0)
    let p12 := fun hu => cl344 p11 hu
    let p13 := fun hu => cl355 hu p9
    let p14 := fun hu => cl448 hu
    let p15 := fun hu => cl184 hu p9
    let p16 := fun hu => cl443 hu
    let p17 := of_not_ne (fun hu => cl2 p15 p16 hu)
    let p18 := fun hu => cl189 p17 hu
    let p19 := of_not_ne (fun hu => cl134 p14 hu p18)
    let p20 := fun hu => cl362 hu p19
    let p21 := of_not_ne (fun hu => cl82 p13 p20 hu)
    let p22 := fun hu => cl360 p21 hu
    let p23 := of_not_ne (fun hu => cl126 hu p12 p22)
    let p24 := fun hu => cl412 p23 hu
    let p25 := fun hu => cl423 hu a6
    let p26 := of_not_ne (fun hu => cl138 p24 hu p25)
    let p27 := fun hu => cl416 hu p26
    let p28 := of_not_ne (fun hu => cl459 p9 hu a6)
    let p29 := fun hu => cl405 p28 hu
    let p30 := of_not_ne (fun hu => cl130 hu p27 p29)
    let p31 := fun hu => cl319 hu p30
    let p32 := of_not_ne (fun hu => cl58 p31 hu a2)
    let p33 := fun hu => cl323 p32 hu
    let p34 := fun hu => cl408 p28 hu
    let p35 := of_not_ne (fun hu => cl142 hu p33 p34)
    let p36 := fun hu => cl334 hu p35
    let p37 := of_not_ne (fun hu => cl66 p36 hu a0)
    let p38 := fun hu => cl296 hu p37
    let p39 := fun hu => cl391 hu p35
    let p40 := fun hu => cl449 hu
    let p41 := fun hu => cl464 hu a1 a2 a3 a4 a5 a6
    let p42 := of_not_ne (fun hu => cl150 p40 hu p41)
    let p43 := fun hu => cl395 hu p42
    let p44 := of_not_ne (fun hu => cl106 p39 p43 hu)
    let p45 := fun hu => cl306 hu p44
    let p46 := of_not_ne (fun hu => cl50 hu p38 p45)
    let p47 := fun hu => cl298 p46 hu
    let p48 := fun hu => cl447 hu
    let p49 := fun hu => cl369 hu p44
    let p50 := of_not_ne (fun hu => cl86 p48 hu p49)
    let p51 := fun hu => cl365 p50 hu
    let p52 := fun hu => cl375 hu a3
    cl90 p47 p51 p52
  have cl468 : col 27 = 2 → col 18 ≠ 2 → col 28 ≠ 1 → col 4 ≠ 1 → col 14 ≠ 2 → col 13 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl399 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu a2 p0)
    let p2 := fun hu => cl256 hu p1
    let p3 := fun hu => cl348 hu a6
    let p4 := of_not_ne (fun hu => cl456 a0 hu a2 p3)
    let p5 := fun hu => cl337 hu p4
    let p6 := of_not_ne (fun hu => cl70 p5 hu p3)
    let p7 := fun hu => cl344 p6 hu
    let p8 := fun hu => cl355 hu p4
    let p9 := fun hu => cl448 hu
    let p10 := fun hu => cl184 hu p4
    let p11 := fun hu => cl443 hu
    let p12 := of_not_ne (fun hu => cl2 p10 p11 hu)
    let p13 := fun hu => cl189 p12 hu
    let p14 := of_not_ne (fun hu => cl134 p9 hu p13)
    let p15 := fun hu => cl362 hu p14
    let p16 := of_not_ne (fun hu => cl82 p8 p15 hu)
    let p17 := fun hu => cl360 p16 hu
    let p18 := of_not_ne (fun hu => cl126 hu p7 p17)
    let p19 := fun hu => cl412 p18 hu
    let p20 := fun hu => cl423 hu a6
    let p21 := of_not_ne (fun hu => cl138 p19 hu p20)
    let p22 := fun hu => cl416 hu p21
    let p23 := of_not_ne (fun hu => cl459 p4 hu a6)
    let p24 := fun hu => cl405 p23 hu
    let p25 := of_not_ne (fun hu => cl130 hu p22 p24)
    let p26 := fun hu => cl319 hu p25
    let p27 := of_not_ne (fun hu => cl58 p26 hu a4)
    let p28 := fun hu => cl317 p27 hu
    let p29 := of_not_ne (fun hu => cl74 hu p28 a1)
    let p30 := fun hu => cl307 hu p29
    let p31 := of_not_ne (fun hu => cl54 p30 hu a5)
    let p32 := fun hu => cl251 hu p31
    let p33 := fun hu => cl229 hu p29
    let p34 := of_not_ne (fun hu => cl18 p33 a3 hu)
    let p35 := fun hu => cl225 p34 hu
    cl30 p2 p32 p35
  have cl469 : col 23 = 0 → col 27 ≠ 2 → col 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl376 a0 hu
    let p1 := of_not_ne (fun hu => cl110 p0 hu a1)
    let p2 := fun hu => cl209 hu p1
    let p3 := fun hu => cl184 hu a0
    let p4 := fun hu => cl443 hu
    let p5 := of_not_ne (fun hu => cl2 p3 p4 hu)
    let p6 := fun hu => cl180 p5 hu
    cl10 a2 p2 p6
  have cl471 : col 14 = 1 → col 23 ≠ 0 → col 35 ≠ 2 → col 29 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl320 a0 hu
    let p1 := fun hu => cl323 a0 hu
    let p2 := of_not_ne (fun hu => cl142 hu p1 a2)
    let p3 := fun hu => cl406 hu p2
    let p4 := of_not_ne (fun hu => cl118 p3 a3 hu)
    let p5 := fun hu => cl405 p4 hu
    let p6 := of_not_ne (fun hu => cl130 hu p0 p5)
    let p7 := fun hu => cl415 p6 hu
    let p8 := fun hu => cl423 hu a4
    let p9 := of_not_ne (fun hu => cl138 p7 hu p8)
    let p10 := fun hu => cl413 hu p9
    let p11 := fun hu => cl220 hu p6
    let p12 := fun hu => cl444 hu
    let p13 := fun hu => cl240 hu p4
    let p14 := of_not_ne (fun hu => cl22 p12 hu p13)
    let p15 := fun hu => cl212 hu p14
    let p16 := of_not_ne (fun hu => cl14 p11 p15 hu)
    let p17 := fun hu => cl219 p16 hu
    let p18 := of_not_ne (fun hu => cl126 hu p10 p17)
    let p19 := fun hu => cl343 hu p18
    let p20 := fun hu => cl348 hu a4
    let p21 := of_not_ne (fun hu => cl70 p19 hu p20)
    let p22 := fun hu => cl338 p21 hu
    let p23 := fun hu => cl358 hu p18
    let p24 := fun hu => cl446 hu
    let p25 := fun hu => cl216 p16 hu
    let p26 := of_not_ne (fun hu => cl34 p24 hu p25)
    let p27 := fun hu => cl263 p26 hu
    let p28 := of_not_ne (fun hu => cl82 p23 p27 hu)
    let p29 := fun hu => cl357 p28 hu
    cl94 a1 p22 p29
  have cl472 : col 38 = 1 → col 14 ≠ 2 → col 40 = 2 → col 41 = 2 → col 1 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl467 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl291 hu p0
    let p2 := fun hu => cl333 p0 hu
    let p3 := fun hu => cl401 hu a0
    let p4 := fun hu => cl233 hu a0
    let p5 := fun hu => cl315 hu a3
    let p6 := fun hu => cl468 hu p2 p3 p4 a1 p5 a5
    let p7 := fun hu => cl451 hu
    let p8 := fun hu => cl390 hu a2
    let p9 := of_not_ne (fun hu => cl102 hu p7 p8)
    let p10 := fun hu => cl205 hu p9
    let p11 := fun hu => cl469 hu p6 p10
    let p12 := fun hu => cl336 p0 hu
    let p13 := fun hu => cl449 hu
    let p14 := fun hu => cl464 hu a0 a1 a2 a3 a4 a5
    let p15 := of_not_ne (fun hu => cl150 p13 hu p14)
    let p16 := fun hu => cl410 hu p15
    let p17 := fun hu => cl471 hu p11 p12 p16 a5
    let p18 := of_not_ne (fun hu => cl58 hu p17 a1)
    let p19 := fun hu => cl241 hu p18
    let p20 := fun hu => cl445 hu
    let p21 := of_not_ne (fun hu => cl26 p19 p20 hu)
    let p22 := fun hu => cl249 p21 hu
    let p23 := fun hu => cl348 hu a5
    let p24 := fun hu => cl460 hu p11 p22 a0 a1 a2 a3 p23
    let p25 := fun hu => cl426 hu a3
    let p26 := of_not_ne (fun hu => cl146 hu p24 p25)
    let p27 := fun hu => cl382 hu p26
    let p28 := fun hu => cl271 hu p26
    cl462 p0 p1 p27 p28 p6 p22 a0 a1 a2 a3
  have cl473 : col 14 = 0 → col 16 = 2 → col 27 ≠ 2 → col 4 ≠ 0 → col 25 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl316 a0 hu
    let p1 := fun hu => cl333 a1 hu
    let p2 := of_not_ne (fun hu => cl74 p0 hu p1)
    let p3 := fun hu => cl308 hu p2
    let p4 := fun hu => cl315 hu a5
    let p5 := of_not_ne (fun hu => cl54 hu p3 p4)
    let p6 := fun hu => cl250 hu p5
    let p7 := fun hu => cl230 hu p2
    let p8 := of_not_ne (fun hu => cl18 a3 p7 hu)
    let p9 := fun hu => cl225 p8 hu
    let p10 := of_not_ne (fun hu => cl30 p6 hu p9)
    let p11 := fun hu => cl257 p10 hu
    let p12 := fun hu => cl354 hu a5
    let p13 := fun hu => cl455 hu p6 p11 p12
    let p14 := of_not_ne (fun hu => cl110 p13 hu a2)
    let p15 := fun hu => cl205 hu a4
    let p16 := of_not_ne (fun hu => cl454 p14 hu p15 p12)
    let p17 := fun hu => cl272 p16 hu
    let p18 := fun hu => cl426 hu a5
    let p19 := of_not_ne (fun hu => cl146 hu p17 p18)
    let p20 := fun hu => cl382 hu p19
    let p21 := fun hu => cl322 a0 hu
    let p22 := fun hu => cl336 a1 hu
    let p23 := of_not_ne (fun hu => cl142 p21 hu p22)
    let p24 := fun hu => cl392 hu p23
    let p25 := fun hu => cl241 hu a0
    let p26 := fun hu => cl445 hu
    let p27 := of_not_ne (fun hu => cl26 p25 p26 hu)
    let p28 := fun hu => cl249 p27 hu
    let p29 := of_not_ne (fun hu => cl106 hu p24 p28)
    let p30 := fun hu => cl304 hu p29
    let p31 := fun hu => cl297 hu a1
    let p32 := of_not_ne (fun hu => cl50 p30 hu p31)
    let p33 := fun hu => cl302 p32 hu
    let p34 := fun hu => cl385 a4 hu
    let p35 := fun hu => cl269 p16 hu
    let p36 := of_not_ne (fun hu => cl122 p34 p35 hu)
    let p37 := fun hu => cl381 hu p36
    cl98 p20 p33 p37
  have cl474 : col 16 = 2 → col 27 ≠ 2 → col 28 ≠ 0 → col 4 ≠ 0 → col 14 ≠ 2 → col 40 = 2 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl390 hu a5
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl473 hu a0 a1 a3 p2 a6
    let p4 := of_not_ne (fun hu => cl58 p3 hu a4)
    let p5 := fun hu => cl323 p4 hu
    let p6 := fun hu => cl336 a0 hu
    let p7 := of_not_ne (fun hu => cl142 hu p5 p6)
    let p8 := fun hu => cl391 hu p7
    let p9 := fun hu => cl449 hu
    let p10 := fun hu => cl205 hu p2
    let p11 := fun hu => cl469 hu a1 p10
    let p12 := of_not_ne (fun hu => cl471 p4 p11 p6 hu a7)
    let p13 := fun hu => cl410 p12 hu
    let p14 := of_not_ne (fun hu => cl150 p9 p13 hu)
    let p15 := fun hu => cl396 hu p14
    let p16 := of_not_ne (fun hu => cl106 p8 hu p15)
    let p17 := fun hu => cl305 hu p16
    let p18 := fun hu => cl297 hu a0
    let p19 := of_not_ne (fun hu => cl50 hu p17 p18)
    let p20 := fun hu => cl301 p19 hu
    let p21 := fun hu => cl385 p2 hu
    let p22 := fun hu => cl298 p19 hu
    let p23 := fun hu => cl375 hu a5
    let p24 := of_not_ne (fun hu => cl90 p22 hu p23)
    let p25 := fun hu => cl371 p24 hu
    let p26 := of_not_ne (fun hu => cl122 p21 p25 hu)
    let p27 := fun hu => cl381 hu p26
    let p28 := of_not_ne (fun hu => cl98 p20 hu p27)
    let p29 := fun hu => cl383 p28 hu
    let p30 := fun hu => cl426 hu a6
    let p31 := of_not_ne (fun hu => cl146 hu p29 p30)
    let p32 := fun hu => cl271 hu p31
    let p33 := fun hu => cl270 hu p26
    let p34 := of_not_ne (fun hu => cl38 p32 hu p33)
    let p35 := fun hu => cl266 p34 hu
    let p36 := fun hu => cl354 hu a6
    let p37 := of_not_ne (fun hu => cl78 hu p35 p36)
    let p38 := fun hu => cl349 p37 hu
    let p39 := of_not_ne (fun hu => cl110 p38 hu a1)
    let p40 := fun hu => cl398 p39 hu
    let p41 := fun hu => cl253 hu p37
    let p42 := fun hu => cl317 p4 hu
    let p43 := fun hu => cl333 a0 hu
    let p44 := of_not_ne (fun hu => cl74 hu p42 p43)
    let p45 := fun hu => cl307 hu p44
    let p46 := fun hu => cl315 hu a6
    let p47 := of_not_ne (fun hu => cl54 p45 hu p46)
    let p48 := fun hu => cl251 hu p47
    let p49 := of_not_ne (fun hu => cl30 p41 p48 hu)
    let p50 := fun hu => cl258 p49 hu
    cl114 a2 p40 p50
  have cl475 : col 30 = 1 → col 24 ≠ 0 → col 12 ≠ 1 → col 22 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl371 hu a0
    let p1 := of_not_ne (fun hu => cl90 hu p0 a3)
    let p2 := fun hu => cl298 hu p1
    let p3 := fun hu => cl380 hu a0
    let p4 := of_not_ne (fun hu => cl98 a1 p3 hu)
    let p5 := fun hu => cl303 hu p4
    cl50 p2 a2 p5
  have cl476 : col 19 = 0 → col 16 ≠ 2 → col 27 ≠ 2 → col 28 ≠ 0 → col 25 = 0 → col 41 = 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl253 hu a0
    let p1 := fun hu => cl349 a0 hu
    let p2 := of_not_ne (fun hu => cl110 p1 hu a2)
    let p3 := of_not_ne (fun hu => cl466 p2 a1 hu a4 a5 a6)
    let p4 := fun hu => cl224 p3 hu
    let p5 := fun hu => cl398 p2 hu
    let p6 := of_not_ne (fun hu => cl114 a3 p5 hu)
    let p7 := fun hu => cl258 hu p6
    cl30 p0 p4 p7
  have cl477 : col 11 = 0 → col 9 ≠ 1 → col 16 ≠ 2 → col 40 = 2 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl390 hu a3
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl385 p2 hu
    let p4 := fun hu => cl292 a0 hu
    let p5 := fun hu => cl289 a0 hu
    let p6 := of_not_ne (fun hu => cl66 p5 hu a2)
    let p7 := fun hu => cl296 hu p6
    let p8 := fun hu => cl375 hu a3
    let p9 := fun hu => cl475 hu p4 p7 p8
    let p10 := of_not_ne (fun hu => cl122 p3 p9 hu)
    let p11 := fun hu => cl270 hu p10
    let p12 := of_not_ne (fun hu => cl38 hu a1 p11)
    let p13 := fun hu => cl271 p12 hu
    let p14 := fun hu => cl381 hu p10
    let p15 := of_not_ne (fun hu => cl98 p4 hu p14)
    let p16 := fun hu => cl383 p15 hu
    cl146 p13 p16 a4
  have cl478 : col 27 ≠ 2 → col 14 ≠ 2 → col 40 = 2 → col 41 = 2 → col 1 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl472 hu a1 a2 a3 a4 a5
    let p1 := fun hu => cl429 hu a5
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl232 hu p2
    let p4 := fun hu => cl400 hu p2
    let p5 := fun hu => cl474 hu a0 p4 p3 a1 a2 a3 a5
    let p6 := fun hu => cl451 hu
    let p7 := fun hu => cl390 hu a2
    let p8 := of_not_ne (fun hu => cl102 hu p6 p7)
    let p9 := fun hu => cl476 hu p5 a0 p4 p8 a3 a4
    let p10 := fun hu => cl354 hu a3
    let p11 := of_not_ne (fun hu => cl78 p9 hu p10)
    let p12 := fun hu => cl266 hu p11
    let p13 := fun hu => cl426 hu a3
    let p14 := fun hu => cl477 hu p12 p5 a2 p13
    let p15 := fun hu => cl196 hu p2
    let p16 := of_not_ne (fun hu => cl6 p15 a4 hu)
    let p17 := fun hu => cl192 p16 hu
    let p18 := of_not_ne (fun hu => cl46 p14 hu p17)
    let p19 := fun hu => cl227 hu p18
    let p20 := of_not_ne (fun hu => cl18 p3 p19 hu)
    let p21 := fun hu => cl315 hu a3
    let p22 := fun hu => cl452 hu p14 p5 p19 p21
    let p23 := fun hu => cl254 hu p11
    let p24 := of_not_ne (fun hu => cl30 p22 p23 hu)
    cl225 p20 p24
  have cl479 : col 16 ≠ 2 → col 7 ≠ 1 → col 9 ≠ 1 → col 11 ≠ 2 → col 4 ≠ 0 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl426 hu a6
    let p1 := fun hu => cl477 hu a2 a0 a5 p0
    let p2 := of_not_ne (fun hu => cl46 p1 hu a3)
    let p3 := fun hu => cl227 hu p2
    let p4 := of_not_ne (fun hu => cl18 a4 p3 hu)
    let p5 := fun hu => cl315 hu a6
    let p6 := fun hu => cl452 hu p1 a0 p3 p5
    let p7 := of_not_ne (fun hu => cl30 p6 a1 hu)
    cl225 p4 p7
  have cl480 : col 11 = 1 → col 35 ≠ 2 → col 18 ≠ 2 → col 12 ≠ 2 → col 23 ≠ 0 → col 7 ≠ 1 → col 4 ≠ 0 → col 14 ≠ 2 → col 40 = 2 → col 13 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl227 hu a0
    let p1 := of_not_ne (fun hu => cl18 a6 p0 hu)
    let p2 := fun hu => cl225 p1 hu
    let p3 := of_not_ne (fun hu => cl30 hu a5 p2)
    let p4 := fun hu => cl250 p3 hu
    let p5 := of_not_ne (fun hu => cl54 p4 hu a9)
    let p6 := fun hu => cl308 p5 hu
    let p7 := of_not_ne (fun hu => cl74 hu p6 a2)
    let p8 := fun hu => cl316 hu p7
    let p9 := of_not_ne (fun hu => cl58 p8 hu a7)
    let p10 := fun hu => cl323 p9 hu
    let p11 := of_not_ne (fun hu => cl142 hu p10 a1)
    let p12 := fun hu => cl391 hu p11
    let p13 := fun hu => cl449 hu
    let p14 := of_not_ne (fun hu => cl471 p9 a4 a1 hu a10)
    let p15 := fun hu => cl410 p14 hu
    let p16 := of_not_ne (fun hu => cl150 p13 p15 hu)
    let p17 := fun hu => cl396 hu p16
    let p18 := of_not_ne (fun hu => cl106 p12 hu p17)
    let p19 := fun hu => cl305 hu p18
    let p20 := of_not_ne (fun hu => cl50 hu p19 a3)
    let p21 := fun hu => cl301 p20 hu
    let p22 := fun hu => cl293 a0 hu
    let p23 := of_not_ne (fun hu => cl98 p21 p22 hu)
    let p24 := fun hu => cl451 hu
    let p25 := fun hu => cl390 hu a8
    let p26 := of_not_ne (fun hu => cl102 hu p24 p25)
    let p27 := fun hu => cl385 p26 hu
    let p28 := fun hu => cl375 hu a8
    let p29 := fun hu => cl475 hu p21 p19 p28
    let p30 := of_not_ne (fun hu => cl122 p27 p29 hu)
    cl381 p23 p30
  have cl481 : col 30 = 2 → col 24 ≠ 0 → col 9 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl270 hu a0
    let p1 := of_not_ne (fun hu => cl38 hu a2 p0)
    let p2 := fun hu => cl271 p1 hu
    let p3 := fun hu => cl381 hu a0
    let p4 := of_not_ne (fun hu => cl98 a1 hu p3)
    let p5 := fun hu => cl383 p4 hu
    cl146 p2 p5 a3
  have cl482 : col 14 = 1 → col 26 ≠ 1 → col 35 ≠ 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl323 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a2)
    let p2 := fun hu => cl391 hu p1
    let p3 := of_not_ne (fun hu => cl106 p2 a1 hu)
    let p4 := fun hu => cl449 hu
    let p5 := of_not_ne (fun hu => cl471 a0 a3 a2 hu a4)
    let p6 := fun hu => cl410 p5 hu
    let p7 := of_not_ne (fun hu => cl150 p4 p6 hu)
    cl396 p3 p7
  have cl483 : col 14 ≠ 2 → col 40 = 2 → col 41 = 2 → col 1 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl390 hu a1
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl385 p2 hu
    let p4 := fun hu => cl472 hu a0 a1 a2 a3 a4
    let p5 := fun hu => cl429 hu a4
    let p6 := of_not_ne (fun hu => cl154 hu p4 p5)
    let p7 := fun hu => cl400 hu p6
    let p8 := of_not_ne (fun hu => cl478 hu a0 a1 a2 a3 a4)
    let p9 := fun hu => cl399 p8 hu
    let p10 := of_not_ne (fun hu => cl114 p7 hu p9)
    let p11 := fun hu => cl257 hu p10
    let p12 := fun hu => cl205 hu p2
    let p13 := fun hu => cl210 hu p8
    let p14 := of_not_ne (fun hu => cl10 p12 hu p13)
    let p15 := fun hu => cl203 p14 hu
    let p16 := fun hu => cl196 hu p6
    let p17 := of_not_ne (fun hu => cl6 p16 a3 hu)
    let p18 := fun hu => cl192 p17 hu
    let p19 := fun hu => cl232 hu p6
    let p20 := of_not_ne (fun hu => cl479 hu p11 p15 p18 p19 a1 a2)
    let p21 := fun hu => cl336 p20 hu
    let p22 := fun hu => cl333 p20 hu
    let p23 := fun hu => cl297 hu p20
    let p24 := fun hu => cl341 hu p10
    let p25 := fun hu => cl348 hu a4
    let p26 := of_not_ne (fun hu => cl70 hu p24 p25)
    let p27 := fun hu => cl337 p26 hu
    let p28 := fun hu => cl315 hu a2
    let p29 := fun hu => cl480 hu p21 p22 p23 p27 p11 p19 a0 a1 p28 a4
    let p30 := of_not_ne (fun hu => cl46 hu p29 p18)
    let p31 := fun hu => cl292 p30 hu
    let p32 := fun hu => cl426 hu a2
    let p33 := fun hu => cl481 hu p31 p15 p32
    let p34 := of_not_ne (fun hu => cl122 p3 hu p33)
    let p35 := fun hu => cl375 hu a1
    let p36 := of_not_ne (fun hu => cl475 p34 p31 hu p35)
    let p37 := fun hu => cl305 p36 hu
    let p38 := fun hu => cl482 hu p37 p21 p27 a4
    let p39 := of_not_ne (fun hu => cl58 hu p38 a0)
    let p40 := fun hu => cl316 p39 hu
    let p41 := of_not_ne (fun hu => cl74 p40 hu p22)
    let p42 := fun hu => cl308 hu p41
    let p43 := of_not_ne (fun hu => cl54 hu p42 p28)
    let p44 := fun hu => cl250 hu p43
    let p45 := fun hu => cl230 hu p41
    let p46 := of_not_ne (fun hu => cl18 p19 p45 hu)
    let p47 := fun hu => cl225 p46 hu
    cl30 p44 p11 p47
  have cl484 : col 28 = 0 → col 4 ≠ 0 → col 7 ≠ 1 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl400 a0 hu
    let p1 := of_not_ne (fun hu => cl154 p0 hu a3)
    let p2 := fun hu => cl233 hu p1
    let p3 := fun hu => cl256 hu a0
    let p4 := of_not_ne (fun hu => cl30 p3 a2 hu)
    let p5 := fun hu => cl225 hu p4
    cl18 a1 p2 p5
  have cl485 : col 7 = 2 → col 11 ≠ 2 → col 28 ≠ 0 → col 29 ≠ 0 → col 3 ≠ 0 → col 4 ≠ 0 → col 31 ≠ 1 → col 26 ≠ 0 → col 30 ≠ 0 → col 2 ≠ 0 → col 22 ≠ 2 → col 41 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => cl225 hu a0
    let p1 := of_not_ne (fun hu => cl18 a5 hu p0)
    let p2 := fun hu => cl227 p1 hu
    let p3 := of_not_ne (fun hu => cl46 hu p2 a1)
    let p4 := fun hu => cl292 p3 hu
    let p5 := fun hu => cl449 hu
    let p6 := fun hu => cl444 hu
    let p7 := fun hu => cl258 a0 hu
    let p8 := of_not_ne (fun hu => cl114 a2 hu p7)
    let p9 := fun hu => cl341 hu p8
    let p10 := of_not_ne (fun hu => cl70 hu p9 a12)
    let p11 := fun hu => cl343 p10 hu
    let p12 := of_not_ne (fun hu => cl126 p11 a6 hu)
    let p13 := fun hu => cl219 hu p12
    let p14 := of_not_ne (fun hu => cl14 a4 hu p13)
    let p15 := fun hu => cl212 p14 hu
    let p16 := of_not_ne (fun hu => cl22 p6 p15 hu)
    let p17 := fun hu => cl240 p16 hu
    let p18 := of_not_ne (fun hu => cl118 a3 hu p17)
    let p19 := fun hu => cl410 p18 hu
    let p20 := of_not_ne (fun hu => cl150 p5 p19 hu)
    let p21 := fun hu => cl396 hu p20
    let p22 := of_not_ne (fun hu => cl106 a7 hu p21)
    let p23 := fun hu => cl305 hu p22
    let p24 := fun hu => cl475 hu p4 p23 a10
    let p25 := of_not_ne (fun hu => cl122 a8 p24 hu)
    let p26 := fun hu => cl426 hu a11
    let p27 := of_not_ne (fun hu => cl481 p25 p4 hu p26)
    let p28 := fun hu => cl266 p27 hu
    let p29 := fun hu => cl255 a0 hu
    let p30 := of_not_ne (fun hu => cl78 hu p28 p29)
    let p31 := fun hu => cl349 p30 hu
    let p32 := fun hu => cl398 hu p8
    let p33 := fun hu => cl203 hu p27
    let p34 := of_not_ne (fun hu => cl10 a9 p33 hu)
    let p35 := fun hu => cl210 p34 hu
    cl110 p31 p32 p35
  have cl486 : col 3 = 2 → col 28 ≠ 0 → col 31 ≠ 1 → col 2 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl219 a0 hu
    let p1 := of_not_ne (fun hu => cl126 hu a2 p0)
    let p2 := fun hu => cl343 hu p1
    let p3 := of_not_ne (fun hu => cl70 p2 hu a4)
    let p4 := fun hu => cl338 p3 hu
    let p5 := fun hu => cl358 hu p1
    let p6 := fun hu => cl446 hu
    let p7 := fun hu => cl216 a0 hu
    let p8 := of_not_ne (fun hu => cl34 p6 hu p7)
    let p9 := fun hu => cl263 p8 hu
    let p10 := of_not_ne (fun hu => cl82 p5 p9 hu)
    let p11 := fun hu => cl357 p10 hu
    let p12 := of_not_ne (fun hu => cl94 hu p4 p11)
    let p13 := fun hu => cl341 p3 hu
    let p14 := of_not_ne (fun hu => cl114 a1 p13 hu)
    let p15 := fun hu => cl399 hu p14
    cl469 p12 p15 a3
  have cl487 : col 16 = 2 → col 28 ≠ 0 → col 29 ≠ 0 → col 3 ≠ 0 → col 4 ≠ 0 → col 31 ≠ 1 → col 7 ≠ 1 → col 26 ≠ 0 → col 30 ≠ 0 → col 2 ≠ 0 → col 22 ≠ 2 → col 41 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => cl449 hu
    let p1 := fun hu => cl444 hu
    let p2 := fun hu => cl486 hu a1 a5 a9 a12
    let p3 := of_not_ne (fun hu => cl14 a3 hu p2)
    let p4 := fun hu => cl212 p3 hu
    let p5 := of_not_ne (fun hu => cl22 p1 p4 hu)
    let p6 := fun hu => cl240 p5 hu
    let p7 := of_not_ne (fun hu => cl118 a2 hu p6)
    let p8 := fun hu => cl410 p7 hu
    let p9 := of_not_ne (fun hu => cl150 p0 p8 hu)
    let p10 := fun hu => cl396 hu p9
    let p11 := of_not_ne (fun hu => cl106 a7 hu p10)
    let p12 := fun hu => cl305 hu p11
    let p13 := fun hu => cl297 hu a0
    let p14 := of_not_ne (fun hu => cl50 hu p12 p13)
    let p15 := fun hu => cl301 p14 hu
    let p16 := fun hu => cl475 hu p15 p12 a10
    let p17 := fun hu => cl291 hu a0
    let p18 := fun hu => cl485 hu p17 a1 a2 a3 a4 a5 a7 a8 a9 a10 a11 a12
    let p19 := of_not_ne (fun hu => cl30 hu a6 p18)
    let p20 := fun hu => cl253 p19 hu
    let p21 := fun hu => cl354 hu a11
    let p22 := of_not_ne (fun hu => cl78 p20 hu p21)
    let p23 := fun hu => cl266 hu p22
    let p24 := fun hu => cl426 hu a11
    let p25 := fun hu => cl481 hu p15 p23 p24
    cl122 a8 p16 p25
  have cl488 : col 7 = 0 → col 16 ≠ 2 → col 4 ≠ 0 → col 7 ≠ 1 → col 40 = 2 → col 41 = 2 → col 1 ≠ 1 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl253 a0 hu
    let p1 := fun hu => cl354 hu a5
    let p2 := of_not_ne (fun hu => cl78 p0 hu p1)
    let p3 := fun hu => cl266 hu p2
    let p4 := of_not_ne (fun hu => cl479 a1 a3 p3 hu a2 a4 a5)
    let p5 := fun hu => cl192 hu p4
    let p6 := of_not_ne (fun hu => cl6 hu a6 p5)
    let p7 := fun hu => cl196 p6 hu
    let p8 := fun hu => cl426 hu a5
    let p9 := fun hu => cl477 hu p3 a1 a4 p8
    let p10 := fun hu => cl315 hu a5
    let p11 := of_not_ne (fun hu => cl452 a0 p9 a1 hu p10)
    let p12 := fun hu => cl233 p11 hu
    cl154 p7 p12 a7
  have cl489 : col 40 = 2 → col 41 = 2 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl200 hu a2
    let p1 := fun hu => cl431 hu a2
    let p2 := of_not_ne (fun hu => cl483 hu a0 a1 p0 a3)
    let p3 := fun hu => cl327 p2 hu
    let p4 := of_not_ne (fun hu => cl158 hu p1 p3)
    let p5 := fun hu => cl310 hu p4
    let p6 := fun hu => cl315 hu a1
    let p7 := of_not_ne (fun hu => cl54 p5 hu p6)
    let p8 := fun hu => cl308 p7 hu
    let p9 := fun hu => cl318 p2 hu
    let p10 := of_not_ne (fun hu => cl74 hu p8 p9)
    let p11 := fun hu => cl229 hu p10
    let p12 := fun hu => cl251 hu p7
    let p13 := fun hu => cl429 hu a3
    let p14 := fun hu => cl484 hu p11 p12 p13
    let p15 := fun hu => cl418 hu p4
    let p16 := fun hu => cl423 hu a3
    let p17 := of_not_ne (fun hu => cl138 p15 hu p16)
    let p18 := fun hu => cl416 hu p17
    let p19 := fun hu => cl321 p2 hu
    let p20 := of_not_ne (fun hu => cl130 hu p18 p19)
    let p21 := fun hu => cl403 hu p20
    let p22 := fun hu => cl220 hu p20
    let p23 := fun hu => cl413 hu p17
    let p24 := fun hu => cl445 hu
    let p25 := fun hu => cl243 hu p2
    let p26 := of_not_ne (fun hu => cl26 hu p24 p25)
    let p27 := fun hu => cl247 p26 hu
    let p28 := fun hu => cl451 hu
    let p29 := fun hu => cl390 hu a0
    let p30 := of_not_ne (fun hu => cl102 hu p28 p29)
    let p31 := fun hu => cl385 p30 hu
    let p32 := fun hu => cl205 hu p30
    let p33 := fun hu => cl375 hu a0
    let p34 := fun hu => cl348 hu a3
    let p35 := fun hu => cl487 hu p14 p21 p22 p11 p23 p12 p27 p31 p32 p33 a1 p34
    let p36 := fun hu => cl488 hu p35 p11 p12 a0 a1 p0 p13
    let p37 := of_not_ne (fun hu => cl30 p36 p12 hu)
    let p38 := of_not_ne (fun hu => cl485 p37 hu p14 p21 p22 p11 p23 p27 p31 p32 p33 a1 p34)
    let p39 := fun hu => cl192 hu p38
    let p40 := of_not_ne (fun hu => cl6 hu p0 p39)
    let p41 := fun hu => cl225 hu p37
    let p42 := of_not_ne (fun hu => cl18 p11 hu p41)
    let p43 := fun hu => cl233 p42 hu
    let p44 := of_not_ne (fun hu => cl154 hu p43 p13)
    cl196 p40 p44
  have cl490 : col 30 = 2 → col 16 ≠ 2 → col 24 ≠ 0 → col 2 ≠ 0 → col 28 ≠ 0 → col 41 = 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl426 hu a5
    let p1 := of_not_ne (fun hu => cl481 a0 a2 hu p0)
    let p2 := fun hu => cl266 p1 hu
    let p3 := fun hu => cl354 hu a5
    let p4 := of_not_ne (fun hu => cl78 hu p2 p3)
    let p5 := fun hu => cl203 hu p1
    let p6 := of_not_ne (fun hu => cl10 a3 p5 hu)
    let p7 := fun hu => cl210 p6 hu
    let p8 := fun hu => cl451 hu
    let p9 := fun hu => cl387 hu a0
    let p10 := of_not_ne (fun hu => cl102 hu p8 p9)
    cl476 p4 a1 p7 a4 p10 a5 a6
  have cl491 : col 26 = 2 → col 35 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl393 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu a1 p0)
    let p2 := fun hu => cl406 hu p1
    let p3 := fun hu => cl449 hu
    let p4 := fun hu => cl396 a0 hu
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    let p6 := fun hu => cl410 hu p5
    cl118 p2 p6 a2
  have cl492 : col 22 ≠ 2 → col 30 ≠ 2 → col 12 ≠ 1 → col 24 ≠ 0 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl90 hu a4 a0)
    let p1 := fun hu => cl370 p0 hu
    let p2 := fun hu => cl475 hu a3 a2 a0
    cl122 p1 p2 a1
  have cl493 : col 16 ≠ 2 → col 11 = 0 → col 29 ≠ 2 → col 2 ≠ 0 → col 28 ≠ 0 → col 22 ≠ 1 → col 41 = 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl289 a1 hu
    let p1 := of_not_ne (fun hu => cl66 p0 hu a0)
    let p2 := fun hu => cl296 hu p1
    let p3 := fun hu => cl292 a1 hu
    let p4 := fun hu => cl490 hu a0 p3 a3 a4 a6 a7
    let p5 := of_not_ne (fun hu => cl492 hu p4 p2 p3 a5)
    let p6 := fun hu => cl300 hu p5
    let p7 := of_not_ne (fun hu => cl50 hu p2 p6)
    let p8 := fun hu => cl304 p7 hu
    let p9 := fun hu => cl447 hu
    let p10 := fun hu => cl366 hu p5
    let p11 := of_not_ne (fun hu => cl86 p9 hu p10)
    let p12 := fun hu => cl368 p11 hu
    let p13 := fun hu => cl335 p1 hu
    let p14 := fun hu => cl491 hu p13 a2
    cl106 p8 p12 p14
  have cl494 : col 26 ≠ 1 → col 14 ≠ 0 → col 35 ≠ 2 → col 3 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl444 hu
    let p2 := fun hu => cl212 a3 hu
    let p3 := of_not_ne (fun hu => cl22 p1 p2 hu)
    let p4 := fun hu => cl240 p3 hu
    let p5 := fun hu => cl459 hu p4 a4
    let p6 := fun hu => cl482 hu a0 a2 p5 a4
    let p7 := of_not_ne (fun hu => cl58 a1 p6 hu)
    let p8 := fun hu => cl243 hu p7
    let p9 := of_not_ne (fun hu => cl26 hu p0 p8)
    let p10 := fun hu => cl247 p9 hu
    let p11 := of_not_ne (fun hu => cl106 p10 a0 hu)
    let p12 := fun hu => cl221 a3 hu
    let p13 := fun hu => cl321 p7 hu
    let p14 := of_not_ne (fun hu => cl130 hu p12 p13)
    let p15 := fun hu => cl403 hu p14
    let p16 := of_not_ne (fun hu => cl118 p15 hu p4)
    let p17 := fun hu => cl407 p16 hu
    cl491 p11 p17 p4
  have cl495 : col 26 = 1 → col 12 ≠ 2 → col 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl305 hu a0
    let p1 := of_not_ne (fun hu => cl50 hu p0 a1)
    let p2 := fun hu => cl298 p1 hu
    let p3 := fun hu => cl447 hu
    let p4 := fun hu => cl368 hu a0
    let p5 := of_not_ne (fun hu => cl86 p3 p4 hu)
    let p6 := fun hu => cl366 p5 hu
    cl90 p2 a2 p6
  have cl496 : col 4 = 1 → col 3 = 1 → col 2 ≠ 0 → col 28 ≠ 0 → col 22 ≠ 1 → col 41 = 2 → col 1 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl227 a0 hu
    let p1 := fun hu => cl233 a0 hu
    let p2 := fun hu => cl429 hu a7
    let p3 := of_not_ne (fun hu => cl154 hu p1 p2)
    let p4 := fun hu => cl196 hu p3
    let p5 := of_not_ne (fun hu => cl6 p4 a6 hu)
    let p6 := fun hu => cl192 p5 hu
    let p7 := of_not_ne (fun hu => cl46 hu p0 p6)
    let p8 := fun hu => cl444 hu
    let p9 := fun hu => cl212 a1 hu
    let p10 := of_not_ne (fun hu => cl22 p8 p9 hu)
    let p11 := fun hu => cl240 p10 hu
    let p12 := of_not_ne (fun hu => cl493 hu p7 p11 a2 a3 a4 a5 a6)
    let p13 := fun hu => cl297 hu p12
    let p14 := fun hu => cl495 hu p13 a4
    let p15 := fun hu => cl230 a0 hu
    let p16 := fun hu => cl333 p12 hu
    let p17 := of_not_ne (fun hu => cl74 hu p15 p16)
    let p18 := fun hu => cl316 hu p17
    let p19 := fun hu => cl336 p12 hu
    cl494 p14 p18 p19 a1 a7
  have cl497 : col 16 = 2 → col 14 ≠ 0 → col 3 = 1 → col 22 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl336 a0 hu
    let p1 := of_not_ne (fun hu => cl494 hu a1 p0 a2 a4)
    let p2 := fun hu => cl297 hu a0
    cl495 p1 p2 a3
  have cl498 : col 3 = 1 → col 2 ≠ 0 → col 7 ≠ 1 → col 4 ≠ 0 → col 22 ≠ 1 → col 41 = 2 → col 1 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl429 hu a7
    let p1 := fun hu => cl484 hu a3 a2 p0
    let p2 := fun hu => cl496 hu a0 a1 p1 a4 a5 a6 a7
    let p3 := of_not_ne (fun hu => cl18 a3 p2 hu)
    let p4 := fun hu => cl225 p3 hu
    let p5 := of_not_ne (fun hu => cl30 hu a2 p4)
    let p6 := fun hu => cl250 p5 hu
    let p7 := fun hu => cl315 hu a5
    let p8 := of_not_ne (fun hu => cl54 p6 hu p7)
    let p9 := fun hu => cl308 p8 hu
    let p10 := fun hu => cl231 p3 hu
    let p11 := of_not_ne (fun hu => cl74 hu p9 p10)
    let p12 := fun hu => cl316 hu p11
    let p13 := fun hu => cl497 hu p12 a0 a4 a7
    let p14 := of_not_ne (fun hu => cl452 p5 hu p13 p2 p7)
    let p15 := fun hu => cl444 hu
    let p16 := fun hu => cl212 a0 hu
    let p17 := of_not_ne (fun hu => cl22 p15 p16 hu)
    let p18 := fun hu => cl240 p17 hu
    cl493 p13 p14 p18 a1 p1 a4 a5 a6
  have cl499 : col 11 = 2 → col 4 ≠ 0 → col 1 ≠ 1 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl192 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu a2 p0)
    let p2 := fun hu => cl196 p1 hu
    let p3 := fun hu => cl228 hu a0
    let p4 := of_not_ne (fun hu => cl18 a1 hu p3)
    let p5 := fun hu => cl233 p4 hu
    cl154 p2 p5 a3
  have cl500 : col 32 = 1 → col 14 ≠ 0 → col 39 ≠ 1 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl416 a0 hu
    let p1 := of_not_ne (fun hu => cl138 hu p0 a3)
    let p2 := fun hu => cl418 p1 hu
    let p3 := fun hu => cl320 hu a0
    let p4 := of_not_ne (fun hu => cl58 a1 p3 hu)
    let p5 := fun hu => cl327 p4 hu
    cl158 p2 a2 p5
  have cl501 : col 11 ≠ 0 → col 16 ≠ 2 → col 7 ≠ 1 → col 11 ≠ 2 → col 4 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl46 a0 hu a3)
    let p1 := fun hu => cl227 hu p0
    let p2 := of_not_ne (fun hu => cl18 a4 p1 hu)
    let p3 := fun hu => cl452 hu a0 a1 p1 a5
    let p4 := of_not_ne (fun hu => cl30 p3 a2 hu)
    cl225 p2 p4
  have cl502 : col 16 ≠ 2 → col 32 ≠ 0 → col 2 ≠ 0 → col 28 ≠ 0 → col 7 ≠ 1 → col 11 ≠ 2 → col 4 ≠ 0 → col 22 ≠ 1 → col 41 = 2 → col 42 = 1 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl315 hu a8
    let p1 := of_not_ne (fun hu => cl501 hu a0 a4 a5 a6 p0)
    let p2 := fun hu => cl200 hu a9
    let p3 := of_not_ne (fun hu => cl493 a0 p1 hu a2 a3 a7 a8 p2)
    let p4 := fun hu => cl405 p3 hu
    let p5 := of_not_ne (fun hu => cl130 a1 hu p4)
    let p6 := fun hu => cl289 p1 hu
    let p7 := of_not_ne (fun hu => cl66 p6 hu a0)
    let p8 := fun hu => cl335 p7 hu
    let p9 := fun hu => cl408 p3 hu
    let p10 := of_not_ne (fun hu => cl142 hu p8 p9)
    let p11 := fun hu => cl322 hu p10
    let p12 := fun hu => cl431 hu a9
    cl500 p5 p11 p12 a10
  have cl503 : col 18 = 1 → col 7 ≠ 1 → col 4 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl308 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a3)
    let p2 := fun hu => cl250 hu p1
    let p3 := fun hu => cl230 hu a0
    let p4 := of_not_ne (fun hu => cl18 a2 p3 hu)
    let p5 := fun hu => cl225 p4 hu
    cl30 p2 a1 p5
  have cl504 : col 32 ≠ 0 → col 2 ≠ 0 → col 7 ≠ 1 → col 4 ≠ 0 → col 41 = 2 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl315 hu a4
    let p1 := fun hu => cl503 hu a2 a3 p0
    let p2 := fun hu => cl429 hu a6
    let p3 := fun hu => cl484 hu a3 a2 p2
    let p4 := fun hu => cl200 hu a5
    let p5 := fun hu => cl499 hu a3 p4 p2
    let p6 := fun hu => cl450 hu
    let p7 := fun hu => cl489 hu a4 a5 a6
    let p8 := of_not_ne (fun hu => cl162 p6 hu p7)
    let p9 := fun hu => cl374 hu p8
    let p10 := fun hu => cl423 hu a6
    let p11 := of_not_ne (fun hu => cl502 hu a0 a1 p3 a2 p5 a3 p9 a4 a5 p10)
    let p12 := fun hu => cl333 p11 hu
    let p13 := of_not_ne (fun hu => cl74 hu p1 p12)
    let p14 := fun hu => cl316 hu p13
    let p15 := fun hu => cl297 hu p11
    let p16 := fun hu => cl495 hu p15 p9
    let p17 := fun hu => cl336 p11 hu
    let p18 := fun hu => cl431 hu a5
    let p19 := fun hu => cl500 hu p14 p18 p10
    let p20 := of_not_ne (fun hu => cl130 a0 p19 hu)
    let p21 := fun hu => cl405 hu p20
    let p22 := fun hu => cl459 hu p21 a6
    let p23 := fun hu => cl482 hu p16 p17 p22 a6
    let p24 := fun hu => cl321 hu p20
    cl58 p14 p23 p24
  have cl505 : col 2 ≠ 0 → col 7 ≠ 1 → col 4 ≠ 0 → col 41 = 2 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl504 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl220 hu p0
    let p2 := fun hu => cl450 hu
    let p3 := fun hu => cl489 hu a3 a4 a5
    let p4 := of_not_ne (fun hu => cl162 p2 hu p3)
    let p5 := fun hu => cl374 hu p4
    let p6 := fun hu => cl200 hu a4
    let p7 := fun hu => cl498 hu a0 a1 a2 p5 a3 p6 a5
    let p8 := of_not_ne (fun hu => cl14 p1 p7 hu)
    let p9 := fun hu => cl429 hu a5
    let p10 := fun hu => cl484 hu a2 a1 p9
    let p11 := fun hu => cl415 p0 hu
    let p12 := fun hu => cl423 hu a5
    let p13 := of_not_ne (fun hu => cl138 p11 hu p12)
    let p14 := fun hu => cl413 hu p13
    let p15 := fun hu => cl348 hu a5
    cl486 p8 p10 p14 a0 p15
  have cl506 : col 28 = 2 → col 27 ≠ 0 → col 7 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl258 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu a2 p0)
    let p2 := fun hu => cl253 p1 hu
    let p3 := fun hu => cl399 hu a0
    let p4 := of_not_ne (fun hu => cl110 a1 hu p3)
    let p5 := fun hu => cl350 hu p4
    cl78 p2 p5 a3
  have cl507 : col 32 = 0 → col 31 ≠ 0 → col 30 ≠ 2 → col 7 ≠ 1 → col 11 ≠ 2 → col 4 ≠ 0 → col 22 ≠ 1 → col 13 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl319 hu a0
    let p1 := fun hu => cl220 hu a0
    let p2 := fun hu => cl415 a0 hu
    let p3 := fun hu => cl423 hu a8
    let p4 := of_not_ne (fun hu => cl138 p2 hu p3)
    let p5 := fun hu => cl413 hu p4
    let p6 := of_not_ne (fun hu => cl126 a1 p5 hu)
    let p7 := fun hu => cl219 hu p6
    let p8 := of_not_ne (fun hu => cl14 p1 hu p7)
    let p9 := fun hu => cl497 hu p0 p8 a6 a8
    let p10 := of_not_ne (fun hu => cl501 hu p9 a3 a4 a5 a7)
    let p11 := fun hu => cl289 p10 hu
    let p12 := of_not_ne (fun hu => cl66 p11 hu p9)
    let p13 := fun hu => cl296 hu p12
    let p14 := fun hu => cl292 p10 hu
    let p15 := of_not_ne (fun hu => cl492 hu a2 p13 p14 a6)
    let p16 := fun hu => cl300 hu p15
    let p17 := of_not_ne (fun hu => cl50 hu p13 p16)
    let p18 := fun hu => cl495 hu p16 a6
    let p19 := fun hu => cl335 p12 hu
    let p20 := fun hu => cl444 hu
    let p21 := fun hu => cl212 p8 hu
    let p22 := of_not_ne (fun hu => cl22 p20 p21 hu)
    let p23 := fun hu => cl240 p22 hu
    let p24 := fun hu => cl491 hu p19 p23
    let p25 := of_not_ne (fun hu => cl106 hu p18 p24)
    cl304 p17 p25
  have cl508 : col 16 ≠ 2 → col 29 ≠ 2 → col 30 ≠ 2 → col 7 ≠ 1 → col 11 ≠ 2 → col 4 ≠ 0 → col 22 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl501 hu a0 a3 a4 a5 a7)
    let p1 := fun hu => cl289 p0 hu
    let p2 := of_not_ne (fun hu => cl66 p1 hu a0)
    let p3 := fun hu => cl296 hu p2
    let p4 := fun hu => cl292 p0 hu
    let p5 := of_not_ne (fun hu => cl492 hu a2 p3 p4 a6)
    let p6 := fun hu => cl300 hu p5
    let p7 := of_not_ne (fun hu => cl50 hu p3 p6)
    let p8 := fun hu => cl495 hu p6 a6
    let p9 := fun hu => cl335 p2 hu
    let p10 := fun hu => cl491 hu p9 a1
    let p11 := of_not_ne (fun hu => cl106 hu p8 p10)
    cl304 p7 p11
  have cl510 : col 16 = 2 → col 14 ≠ 2 → col 23 ≠ 0 → col 18 ≠ 1 → col 22 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl333 a0 hu
    let p1 := of_not_ne (fun hu => cl74 hu a3 p0)
    let p2 := fun hu => cl316 hu p1
    let p3 := fun hu => cl297 hu a0
    let p4 := fun hu => cl495 hu p3 a4
    let p5 := fun hu => cl336 a0 hu
    let p6 := fun hu => cl482 hu p4 p5 a2 a5
    cl58 p2 p6 a1
  have cl511 : col 14 ≠ 2 → col 23 ≠ 0 → col 30 ≠ 2 → col 7 ≠ 1 → col 11 ≠ 2 → col 4 ≠ 0 → col 22 ≠ 1 → col 13 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl503 hu a3 a5 a7
    let p1 := fun hu => cl510 hu a0 a1 p0 a6 a8
    let p2 := of_not_ne (fun hu => cl508 p1 hu a2 a3 a4 a5 a6 a7)
    let p3 := fun hu => cl408 p2 hu
    let p4 := fun hu => cl121 hu p2
    let p5 := fun hu => cl471 hu a1 p3 p4 a8
    let p6 := of_not_ne (fun hu => cl58 hu p5 a0)
    let p7 := fun hu => cl322 p6 hu
    let p8 := of_not_ne (fun hu => cl501 hu p1 a3 a4 a5 a7)
    let p9 := fun hu => cl289 p8 hu
    let p10 := of_not_ne (fun hu => cl66 p9 hu p1)
    let p11 := fun hu => cl335 p10 hu
    cl142 p7 p11 p3
  have cl512 : col 7 ≠ 1 → col 4 ≠ 0 → col 41 = 2 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl429 hu a4
    let p1 := fun hu => cl484 hu a1 a0 p0
    let p2 := of_not_ne (fun hu => cl505 hu a0 a1 a2 a3 a4)
    let p3 := fun hu => cl208 p2 hu
    let p4 := fun hu => cl354 hu a2
    let p5 := fun hu => cl506 hu p3 a0 p4
    let p6 := of_not_ne (fun hu => cl114 p1 hu p5)
    let p7 := fun hu => cl341 hu p6
    let p8 := fun hu => cl348 hu a4
    let p9 := of_not_ne (fun hu => cl70 hu p7 p8)
    let p10 := fun hu => cl343 p9 hu
    let p11 := fun hu => cl205 p2 hu
    let p12 := fun hu => cl451 hu
    let p13 := of_not_ne (fun hu => cl102 p11 p12 hu)
    let p14 := fun hu => cl387 p13 hu
    let p15 := fun hu => cl200 hu a3
    let p16 := fun hu => cl499 hu a1 p15 p0
    let p17 := fun hu => cl450 hu
    let p18 := fun hu => cl489 hu a2 a3 a4
    let p19 := of_not_ne (fun hu => cl162 p17 hu p18)
    let p20 := fun hu => cl374 hu p19
    let p21 := fun hu => cl315 hu a2
    let p22 := fun hu => cl507 hu p10 p14 a0 p16 a1 p20 p21 a4
    let p23 := fun hu => cl337 p9 hu
    let p24 := of_not_ne (fun hu => cl511 hu p23 p14 a0 p16 a1 p20 p21 a4)
    let p25 := fun hu => cl60 hu p24
    let p26 := fun hu => cl431 hu a3
    let p27 := fun hu => cl423 hu a4
    let p28 := fun hu => cl500 hu p25 p26 p27
    let p29 := fun hu => cl321 p24 hu
    cl130 p22 p28 p29
  have cl513 : col 25 = 0 → col 27 = 1 → col 27 ≠ 2 → col 14 = 0 → col 4 ≠ 1 → col 4 ≠ 0 → col 41 = 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl466 a1 hu a4 a0 a6 a7)
    cl473 a3 p0 a2 a5 a0 a6
  have cl514 : col 4 ≠ 0 → col 41 = 2 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl512 hu a0 a1 a2 a3)
    let p1 := fun hu => cl31 hu p0
    let p2 := fun hu => cl257 p0 hu
    let p3 := fun hu => cl354 hu a1
    let p4 := fun hu => cl455 hu p1 p2 p3
    let p5 := fun hu => cl224 hu p0
    let p6 := of_not_ne (fun hu => cl18 a0 p5 hu)
    let p7 := fun hu => cl231 p6 hu
    let p8 := fun hu => cl251 p0 hu
    let p9 := fun hu => cl315 hu a1
    let p10 := of_not_ne (fun hu => cl54 hu p8 p9)
    let p11 := fun hu => cl310 p10 hu
    let p12 := fun hu => cl431 hu a2
    let p13 := of_not_ne (fun hu => cl158 p11 p12 hu)
    let p14 := fun hu => cl327 hu p13
    let p15 := fun hu => cl468 hu p7 p2 p5 p14 p9 a3
    let p16 := of_not_ne (fun hu => cl110 p4 hu p15)
    let p17 := fun hu => cl377 hu p16
    let p18 := fun hu => cl209 hu p16
    let p19 := fun hu => cl307 p10 hu
    let p20 := of_not_ne (fun hu => cl74 p19 hu p7)
    let p21 := fun hu => cl317 hu p20
    let p22 := of_not_ne (fun hu => cl58 hu p21 p14)
    let p23 := fun hu => cl200 hu a2
    let p24 := fun hu => cl513 hu p16 p15 p22 p5 a0 a1 p23
    let p25 := fun hu => cl451 hu
    let p26 := of_not_ne (fun hu => cl102 p24 p25 hu)
    let p27 := fun hu => cl207 hu p26
    let p28 := of_not_ne (fun hu => cl10 hu p18 p27)
    let p29 := fun hu => cl178 hu p28
    let p30 := fun hu => cl443 hu
    let p31 := of_not_ne (fun hu => cl2 p29 p30 hu)
    let p32 := fun hu => cl186 p31 hu
    let p33 := of_not_ne (fun hu => cl94 hu p17 p32)
    let p34 := fun hu => cl337 hu p33
    let p35 := fun hu => cl348 hu a3
    let p36 := of_not_ne (fun hu => cl70 p34 hu p35)
    let p37 := fun hu => cl344 p36 hu
    let p38 := fun hu => cl355 hu p33
    let p39 := fun hu => cl448 hu
    let p40 := fun hu => cl189 p31 hu
    let p41 := of_not_ne (fun hu => cl134 p39 hu p40)
    let p42 := fun hu => cl362 hu p41
    let p43 := of_not_ne (fun hu => cl82 p38 p42 hu)
    let p44 := fun hu => cl360 p43 hu
    let p45 := of_not_ne (fun hu => cl126 hu p37 p44)
    let p46 := fun hu => cl412 p45 hu
    let p47 := fun hu => cl319 p22 hu
    let p48 := of_not_ne (fun hu => cl459 p33 hu a3)
    let p49 := fun hu => cl405 p48 hu
    let p50 := of_not_ne (fun hu => cl130 p47 hu p49)
    let p51 := fun hu => cl416 p50 hu
    let p52 := fun hu => cl423 hu a3
    cl138 p46 p51 p52
  have cl515 : col 27 = 1 → col 2 ≠ 2 → col 32 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl377 hu a0
    let p1 := fun hu => cl209 hu a0
    let p2 := of_not_ne (fun hu => cl10 hu p1 a1)
    let p3 := fun hu => cl178 hu p2
    let p4 := fun hu => cl443 hu
    let p5 := of_not_ne (fun hu => cl2 p3 p4 hu)
    let p6 := fun hu => cl186 p5 hu
    let p7 := of_not_ne (fun hu => cl94 hu p0 p6)
    let p8 := fun hu => cl337 hu p7
    let p9 := fun hu => cl348 hu a3
    let p10 := of_not_ne (fun hu => cl70 p8 hu p9)
    let p11 := fun hu => cl344 p10 hu
    let p12 := fun hu => cl355 hu p7
    let p13 := fun hu => cl448 hu
    let p14 := fun hu => cl189 p5 hu
    let p15 := of_not_ne (fun hu => cl134 p13 hu p14)
    let p16 := fun hu => cl362 hu p15
    let p17 := of_not_ne (fun hu => cl82 p12 p16 hu)
    let p18 := fun hu => cl360 p17 hu
    let p19 := of_not_ne (fun hu => cl126 hu p11 p18)
    let p20 := fun hu => cl412 p19 hu
    let p21 := of_not_ne (fun hu => cl459 p7 hu a3)
    let p22 := fun hu => cl405 p21 hu
    let p23 := of_not_ne (fun hu => cl130 a2 hu p22)
    let p24 := fun hu => cl416 p23 hu
    let p25 := fun hu => cl423 hu a3
    cl138 p20 p24 p25
  have cl516 : col 23 = 0 → col 32 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl459 a0 hu a2)
    let p1 := fun hu => cl405 p0 hu
    let p2 := of_not_ne (fun hu => cl130 a1 hu p1)
    let p3 := fun hu => cl416 p2 hu
    let p4 := fun hu => cl423 hu a2
    let p5 := of_not_ne (fun hu => cl138 hu p3 p4)
    let p6 := fun hu => cl412 hu p5
    let p7 := fun hu => cl337 hu a0
    let p8 := fun hu => cl348 hu a2
    let p9 := of_not_ne (fun hu => cl70 p7 hu p8)
    let p10 := fun hu => cl344 p9 hu
    let p11 := fun hu => cl355 hu a0
    let p12 := fun hu => cl448 hu
    let p13 := fun hu => cl184 hu a0
    let p14 := fun hu => cl443 hu
    let p15 := of_not_ne (fun hu => cl2 p13 p14 hu)
    let p16 := fun hu => cl189 p15 hu
    let p17 := of_not_ne (fun hu => cl134 p12 hu p16)
    let p18 := fun hu => cl362 hu p17
    let p19 := of_not_ne (fun hu => cl82 p11 p18 hu)
    let p20 := fun hu => cl360 p19 hu
    cl126 p6 p10 p20
  have cl517 : col 32 ≠ 0 → col 27 ≠ 0 → col 28 ≠ 1 → col 11 ≠ 0 → col 4 ≠ 1 → col 41 = 2 → col 1 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl516 hu a0 a7
    let p1 := fun hu => cl348 hu a7
    let p2 := fun hu => cl456 hu p0 a2 p1
    let p3 := of_not_ne (fun hu => cl110 a1 hu p2)
    let p4 := fun hu => cl451 hu
    let p5 := of_not_ne (fun hu => cl515 p3 hu a0 a7)
    let p6 := fun hu => cl207 p5 hu
    let p7 := of_not_ne (fun hu => cl102 hu p4 p6)
    let p8 := of_not_ne (fun hu => cl466 p3 hu a4 p7 a5 a6)
    let p9 := fun hu => cl291 hu p8
    let p10 := of_not_ne (fun hu => cl46 a3 hu p9)
    let p11 := fun hu => cl12 hu p5
    let p12 := fun hu => cl354 hu a5
    let p13 := of_not_ne (fun hu => cl454 p3 hu p11 p12)
    let p14 := fun hu => cl272 p13 hu
    let p15 := fun hu => cl426 hu a5
    let p16 := of_not_ne (fun hu => cl146 hu p14 p15)
    let p17 := fun hu => cl382 hu p16
    let p18 := fun hu => cl385 p7 hu
    let p19 := fun hu => cl269 p13 hu
    let p20 := of_not_ne (fun hu => cl122 p18 p19 hu)
    let p21 := fun hu => cl381 hu p20
    let p22 := of_not_ne (fun hu => cl98 p17 hu p21)
    cl293 p10 p22
  have cl518 : col 29 = 2 → col 16 ≠ 2 → col 35 ≠ 1 → col 11 ≠ 0 → col 36 ≠ 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl408 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu a2 p0)
    let p2 := fun hu => cl334 hu p1
    let p3 := of_not_ne (fun hu => cl66 p2 hu a1)
    let p4 := fun hu => cl290 hu p3
    let p5 := of_not_ne (fun hu => cl46 a3 p4 hu)
    let p6 := fun hu => cl192 hu p5
    let p7 := of_not_ne (fun hu => cl6 hu a5 p6)
    let p8 := fun hu => cl193 p7 hu
    let p9 := fun hu => cl296 hu p3
    let p10 := fun hu => cl391 hu p1
    let p11 := fun hu => cl449 hu
    let p12 := fun hu => cl411 a0 hu
    let p13 := of_not_ne (fun hu => cl150 p11 hu p12)
    let p14 := fun hu => cl395 hu p13
    let p15 := of_not_ne (fun hu => cl106 p10 p14 hu)
    let p16 := fun hu => cl306 hu p15
    let p17 := of_not_ne (fun hu => cl50 hu p9 p16)
    let p18 := fun hu => cl301 p17 hu
    let p19 := fun hu => cl294 p5 hu
    let p20 := of_not_ne (fun hu => cl98 p18 hu p19)
    let p21 := fun hu => cl383 p20 hu
    cl146 p8 p21 a4
  have cl519 : col 14 = 1 → col 27 ≠ 0 → col 28 ≠ 1 → col 18 ≠ 0 → col 11 ≠ 0 → col 4 ≠ 1 → col 41 = 2 → col 1 ≠ 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl443 hu
    let p1 := fun hu => cl317 a0 hu
    let p2 := of_not_ne (fun hu => cl74 a3 p1 hu)
    let p3 := fun hu => cl333 hu p2
    let p4 := fun hu => cl323 a0 hu
    let p5 := fun hu => cl426 hu a6
    let p6 := fun hu => cl518 hu p3 p4 a4 p5 a7
    let p7 := fun hu => cl459 hu p6 a8
    let p8 := fun hu => cl348 hu a8
    let p9 := fun hu => cl456 hu p7 a2 p8
    let p10 := of_not_ne (fun hu => cl110 a1 hu p9)
    let p11 := fun hu => cl377 hu p10
    let p12 := of_not_ne (fun hu => cl94 p7 p11 hu)
    let p13 := fun hu => cl186 hu p12
    let p14 := of_not_ne (fun hu => cl2 hu p0 p13)
    let p15 := fun hu => cl209 hu p10
    let p16 := fun hu => cl466 p10 p3 a5 hu a6 a7
    let p17 := fun hu => cl451 hu
    let p18 := of_not_ne (fun hu => cl102 p16 p17 hu)
    let p19 := fun hu => cl207 hu p18
    let p20 := of_not_ne (fun hu => cl10 hu p15 p19)
    cl178 p14 p20
  have cl520 : col 41 = 2 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl431 hu a1
    let p1 := of_not_ne (fun hu => cl514 hu a0 a1 a2)
    let p2 := fun hu => cl223 p1 hu
    let p3 := fun hu => cl232 p1 hu
    let p4 := fun hu => cl429 hu a2
    let p5 := of_not_ne (fun hu => cl154 p3 hu p4)
    let p6 := fun hu => cl401 hu p5
    let p7 := fun hu => cl354 hu a0
    let p8 := fun hu => cl455 hu p2 p6 p7
    let p9 := fun hu => cl226 p1 hu
    let p10 := fun hu => cl19 p1 hu
    let p11 := fun hu => cl200 hu a1
    let p12 := of_not_ne (fun hu => cl517 hu p8 p6 p9 p10 a0 p11 a2)
    let p13 := fun hu => cl319 hu p12
    let p14 := fun hu => cl229 p1 hu
    let p15 := fun hu => cl519 hu p8 p6 p14 p9 p10 a0 p11 a2
    let p16 := of_not_ne (fun hu => cl58 p13 p15 hu)
    let p17 := fun hu => cl327 p16 hu
    let p18 := of_not_ne (fun hu => cl158 hu p0 p17)
    let p19 := fun hu => cl310 hu p18
    let p20 := fun hu => cl318 p16 hu
    let p21 := of_not_ne (fun hu => cl74 p14 hu p20)
    let p22 := fun hu => cl308 hu p21
    let p23 := fun hu => cl315 hu a0
    cl54 p19 p22 p23
  have cl521 : col 3 = 2 → col 20 ≠ 2 → col 31 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl219 a0 hu
    let p1 := of_not_ne (fun hu => cl126 hu a2 p0)
    let p2 := fun hu => cl358 hu p1
    let p3 := fun hu => cl446 hu
    let p4 := fun hu => cl216 a0 hu
    let p5 := of_not_ne (fun hu => cl34 p3 hu p4)
    let p6 := fun hu => cl263 p5 hu
    cl82 p2 p6 a1
  have cl523 : col 23 = 0 → col 26 ≠ 0 → col 27 ≠ 2 → col 9 ≠ 2 → col 16 ≠ 1 → col 11 ≠ 0 → col 36 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl469 a0 a2 hu)
    let p1 := fun hu => cl202 p0 hu
    let p2 := of_not_ne (fun hu => cl38 p1 hu a3)
    let p3 := fun hu => cl269 p2 hu
    let p4 := fun hu => cl205 p0 hu
    let p5 := fun hu => cl451 hu
    let p6 := of_not_ne (fun hu => cl102 p4 p5 hu)
    let p7 := fun hu => cl387 p6 hu
    let p8 := of_not_ne (fun hu => cl122 hu p3 p7)
    let p9 := fun hu => cl379 hu p8
    let p10 := fun hu => cl272 p2 hu
    let p11 := of_not_ne (fun hu => cl146 a6 p10 hu)
    let p12 := fun hu => cl384 hu p11
    let p13 := of_not_ne (fun hu => cl98 p9 hu p12)
    let p14 := fun hu => cl302 hu p13
    let p15 := fun hu => cl449 hu
    let p16 := of_not_ne (fun hu => cl459 a0 hu a7)
    let p17 := fun hu => cl411 p16 hu
    let p18 := of_not_ne (fun hu => cl150 p15 hu p17)
    let p19 := fun hu => cl395 hu p18
    let p20 := of_not_ne (fun hu => cl106 a1 p19 hu)
    let p21 := fun hu => cl306 hu p20
    let p22 := of_not_ne (fun hu => cl50 hu p14 p21)
    let p23 := fun hu => cl295 p22 hu
    let p24 := fun hu => cl293 hu p13
    let p25 := of_not_ne (fun hu => cl46 a5 p24 hu)
    let p26 := fun hu => cl291 p25 hu
    cl66 p23 a4 p26
  have cl524 : col 3 = 1 → col 35 ≠ 2 → col 14 ≠ 0 → col 16 ≠ 1 → col 11 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl450 hu
    let p2 := of_not_ne (fun hu => cl494 hu a2 a1 a0 a5)
    let p3 := fun hu => cl392 p2 hu
    let p4 := of_not_ne (fun hu => cl142 hu p3 a1)
    let p5 := fun hu => cl334 hu p4
    let p6 := of_not_ne (fun hu => cl66 p5 a3 hu)
    let p7 := fun hu => cl297 hu p6
    let p8 := of_not_ne (fun hu => cl495 p2 p7 hu)
    let p9 := fun hu => cl374 p8 hu
    let p10 := of_not_ne (fun hu => cl162 p1 p9 hu)
    let p11 := fun hu => cl390 hu p10
    let p12 := of_not_ne (fun hu => cl102 hu p0 p11)
    let p13 := fun hu => cl371 p8 hu
    let p14 := fun hu => cl305 hu p2
    let p15 := of_not_ne (fun hu => cl50 hu p14 p7)
    let p16 := fun hu => cl301 p15 hu
    let p17 := fun hu => cl291 hu p6
    let p18 := of_not_ne (fun hu => cl46 a4 hu p17)
    let p19 := fun hu => cl293 p18 hu
    let p20 := of_not_ne (fun hu => cl98 p16 p19 hu)
    let p21 := fun hu => cl381 p20 hu
    let p22 := of_not_ne (fun hu => cl122 hu p13 p21)
    cl385 p12 p22
  have cl525 : col 18 = 1 → col 14 ≠ 1 → col 4 = 0 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl431 hu a3
    let p1 := fun hu => cl434 hu a3
    let p2 := fun hu => cl520 hu a3 a4
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl313 hu p3
    let p5 := fun hu => cl308 hu a0
    let p6 := of_not_ne (fun hu => cl54 p4 p5 hu)
    let p7 := fun hu => cl312 p6 hu
    let p8 := of_not_ne (fun hu => cl158 hu p0 p7)
    let p9 := fun hu => cl418 hu p8
    let p10 := fun hu => cl423 hu a4
    let p11 := of_not_ne (fun hu => cl138 p9 hu p10)
    let p12 := fun hu => cl413 hu p11
    let p13 := fun hu => cl325 hu p8
    let p14 := fun hu => cl500 hu p13 p0 p10
    let p15 := of_not_ne (fun hu => cl58 p13 a1 hu)
    let p16 := fun hu => cl321 p15 hu
    let p17 := of_not_ne (fun hu => cl130 hu p14 p16)
    let p18 := fun hu => cl220 hu p17
    let p19 := fun hu => cl324 p15 hu
    let p20 := fun hu => cl332 hu a0
    let p21 := fun hu => cl226 a2 hu
    let p22 := fun hu => cl524 hu p19 p13 p20 p21 a4
    let p23 := of_not_ne (fun hu => cl14 p18 p22 hu)
    let p24 := fun hu => cl219 p23 hu
    let p25 := of_not_ne (fun hu => cl126 hu p12 p24)
    let p26 := fun hu => cl343 hu p25
    let p27 := fun hu => cl348 hu a4
    let p28 := of_not_ne (fun hu => cl70 p26 hu p27)
    let p29 := fun hu => cl445 hu
    let p30 := fun hu => cl243 hu p15
    let p31 := of_not_ne (fun hu => cl26 hu p29 p30)
    let p32 := fun hu => cl247 p31 hu
    let p33 := fun hu => cl352 hu p3
    let p34 := fun hu => cl223 a2 hu
    let p35 := fun hu => cl252 hu p6
    let p36 := of_not_ne (fun hu => cl30 p34 hu p35)
    let p37 := fun hu => cl254 p36 hu
    let p38 := of_not_ne (fun hu => cl78 p33 p37 hu)
    let p39 := fun hu => cl351 p38 hu
    let p40 := fun hu => cl267 hu p38
    let p41 := fun hu => cl424 hu p3
    let p42 := fun hu => cl523 hu p32 p39 p40 p20 p21 p41 a4
    let p43 := of_not_ne (fun hu => cl521 p23 hu p12)
    let p44 := fun hu => cl357 p43 hu
    let p45 := of_not_ne (fun hu => cl94 p42 hu p44)
    cl338 p28 p45
  have cl526 : col 14 ≠ 1 → col 4 = 0 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl434 hu a2
    let p1 := fun hu => cl520 hu a2 a3
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl352 hu p2
    let p4 := fun hu => cl223 a1 hu
    let p5 := fun hu => cl313 hu p2
    let p6 := fun hu => cl229 a1 hu
    let p7 := fun hu => cl525 hu a0 a1 a2 a3
    let p8 := of_not_ne (fun hu => cl74 p6 p7 hu)
    let p9 := fun hu => cl309 hu p8
    let p10 := of_not_ne (fun hu => cl54 p5 hu p9)
    let p11 := fun hu => cl251 hu p10
    let p12 := of_not_ne (fun hu => cl30 p4 p11 hu)
    let p13 := fun hu => cl255 p12 hu
    let p14 := of_not_ne (fun hu => cl78 p3 hu p13)
    let p15 := fun hu => cl232 a1 hu
    let p16 := fun hu => cl429 hu a3
    let p17 := of_not_ne (fun hu => cl154 p15 hu p16)
    let p18 := fun hu => cl401 hu p17
    let p19 := fun hu => cl455 hu p4 p18 p13
    let p20 := fun hu => cl318 hu p8
    let p21 := of_not_ne (fun hu => cl58 hu a0 p20)
    let p22 := fun hu => cl319 p21 hu
    let p23 := fun hu => cl516 hu p22 a3
    let p24 := fun hu => cl348 hu a3
    let p25 := fun hu => cl456 hu p23 p18 p24
    let p26 := of_not_ne (fun hu => cl110 p19 hu p25)
    cl350 p14 p26
  have cl527 : col 4 = 0 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl434 hu a1
    let p1 := fun hu => cl520 hu a1 a2
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl352 hu p2
    let p4 := fun hu => cl223 a0 hu
    let p5 := fun hu => cl313 hu p2
    let p6 := fun hu => cl229 a0 hu
    let p7 := of_not_ne (fun hu => cl526 hu a0 a1 a2)
    let p8 := fun hu => cl317 p7 hu
    let p9 := of_not_ne (fun hu => cl74 p6 p8 hu)
    let p10 := fun hu => cl309 hu p9
    let p11 := of_not_ne (fun hu => cl54 p5 hu p10)
    let p12 := fun hu => cl251 hu p11
    let p13 := of_not_ne (fun hu => cl30 p4 p12 hu)
    let p14 := fun hu => cl255 p13 hu
    let p15 := of_not_ne (fun hu => cl78 p3 hu p14)
    let p16 := fun hu => cl266 hu p15
    let p17 := fun hu => cl232 a0 hu
    let p18 := fun hu => cl429 hu a2
    let p19 := of_not_ne (fun hu => cl154 p17 hu p18)
    let p20 := fun hu => cl401 hu p19
    let p21 := fun hu => cl455 hu p4 p20 p14
    let p22 := fun hu => cl350 p15 hu
    let p23 := of_not_ne (fun hu => cl110 p21 p22 hu)
    let p24 := fun hu => cl348 hu a2
    let p25 := of_not_ne (fun hu => cl456 p23 hu p20 p24)
    let p26 := of_not_ne (fun hu => cl459 p25 hu a2)
    let p27 := fun hu => cl333 hu p9
    let p28 := fun hu => cl323 p7 hu
    let p29 := fun hu => cl226 a0 hu
    let p30 := fun hu => cl200 hu a1
    let p31 := of_not_ne (fun hu => cl518 p26 p27 p28 p29 hu p30)
    let p32 := fun hu => cl273 hu p31
    let p33 := of_not_ne (fun hu => cl38 hu p16 p32)
    let p34 := fun hu => cl268 p33 hu
    let p35 := fun hu => cl408 p26 hu
    let p36 := of_not_ne (fun hu => cl142 hu p28 p35)
    let p37 := fun hu => cl334 hu p36
    let p38 := of_not_ne (fun hu => cl66 p37 hu p27)
    let p39 := fun hu => cl296 hu p38
    let p40 := fun hu => cl391 hu p36
    let p41 := fun hu => cl449 hu
    let p42 := fun hu => cl411 p26 hu
    let p43 := of_not_ne (fun hu => cl150 p41 hu p42)
    let p44 := fun hu => cl395 hu p43
    let p45 := of_not_ne (fun hu => cl106 p40 p44 hu)
    let p46 := fun hu => cl306 hu p45
    let p47 := of_not_ne (fun hu => cl50 hu p39 p46)
    let p48 := fun hu => cl301 p47 hu
    let p49 := fun hu => cl384 hu p31
    let p50 := of_not_ne (fun hu => cl98 p48 hu p49)
    let p51 := fun hu => cl380 p50 hu
    let p52 := fun hu => cl298 p47 hu
    let p53 := fun hu => cl447 hu
    let p54 := fun hu => cl369 hu p45
    let p55 := of_not_ne (fun hu => cl86 p53 hu p54)
    let p56 := fun hu => cl365 p55 hu
    let p57 := of_not_ne (fun hu => cl90 p52 p56 hu)
    let p58 := fun hu => cl372 p57 hu
    cl122 p34 p51 p58
  have cl528 : col 19 ≠ 2 → col 28 ≠ 1 → col 27 ≠ 0 → col 4 ≠ 0 → col 19 ≠ 0 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl78 a4 hu a0)
    let p1 := fun hu => cl254 hu p0
    let p2 := fun hu => cl484 hu a3 p1 a5
    let p3 := fun hu => cl506 hu a2 p1 a0
    cl114 p2 a1 p3
  have cl529 : col 23 = 0 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl200 hu a1
    let p1 := fun hu => cl434 hu a1
    let p2 := fun hu => cl520 hu a1 a2
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl424 hu p3
    let p5 := fun hu => cl337 hu a0
    let p6 := fun hu => cl348 hu a2
    let p7 := of_not_ne (fun hu => cl70 p5 hu p6)
    let p8 := fun hu => cl341 p7 hu
    let p9 := fun hu => cl376 a0 hu
    let p10 := fun hu => cl527 hu a1 a2
    let p11 := fun hu => cl352 hu p3
    let p12 := fun hu => cl429 hu a2
    let p13 := of_not_ne (fun hu => cl528 hu p8 p9 p10 p11 p12)
    let p14 := fun hu => cl351 p13 hu
    let p15 := of_not_ne (fun hu => cl469 a0 p14 hu)
    let p16 := fun hu => cl202 p15 hu
    let p17 := fun hu => cl267 hu p13
    let p18 := of_not_ne (fun hu => cl38 p16 hu p17)
    let p19 := fun hu => cl272 p18 hu
    let p20 := of_not_ne (fun hu => cl146 p4 p19 hu)
    let p21 := fun hu => cl195 hu p20
    let p22 := of_not_ne (fun hu => cl6 hu p0 p21)
    let p23 := fun hu => cl190 p22 hu
    let p24 := fun hu => cl269 p18 hu
    let p25 := fun hu => cl205 p15 hu
    let p26 := fun hu => cl451 hu
    let p27 := of_not_ne (fun hu => cl102 p25 p26 hu)
    let p28 := fun hu => cl387 p27 hu
    let p29 := of_not_ne (fun hu => cl122 hu p24 p28)
    let p30 := fun hu => cl379 hu p29
    let p31 := fun hu => cl384 hu p20
    let p32 := of_not_ne (fun hu => cl98 p30 hu p31)
    let p33 := fun hu => cl293 hu p32
    let p34 := fun hu => cl499 hu p10 p0 p12
    cl46 p23 p33 p34
  have cl531 : col 16 = 2 → col 32 ≠ 1 → col 14 ≠ 0 → col 22 ≠ 1 → col 3 ≠ 2 → col 18 ≠ 1 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl497 a0 a2 hu a3 a7
    let p1 := of_not_ne (fun hu => cl14 hu p0 a4)
    let p2 := fun hu => cl220 p1 hu
    let p3 := of_not_ne (fun hu => cl510 a0 hu a6 a5 a3 a7)
    let p4 := fun hu => cl321 p3 hu
    cl130 p2 a1 p4
  have cl532 : col 14 ≠ 0 → col 22 ≠ 1 → col 12 ≠ 2 → col 16 ≠ 0 → col 3 ≠ 2 → col 18 ≠ 1 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl495 hu a2 a1
    let p1 := fun hu => cl431 hu a6
    let p2 := fun hu => cl423 hu a7
    let p3 := fun hu => cl500 hu a0 p1 p2
    let p4 := fun hu => cl529 hu a6 a7
    let p5 := fun hu => cl531 hu p3 a0 a1 a4 a5 p4 a7
    let p6 := of_not_ne (fun hu => cl66 a3 hu p5)
    let p7 := fun hu => cl296 hu p6
    let p8 := of_not_ne (fun hu => cl50 hu p7 a2)
    let p9 := fun hu => cl304 p8 hu
    let p10 := of_not_ne (fun hu => cl106 p9 p0 hu)
    let p11 := fun hu => cl393 p10 hu
    let p12 := fun hu => cl494 p0 a0 p11 hu a7
    let p13 := of_not_ne (fun hu => cl14 hu p12 a4)
    let p14 := fun hu => cl220 p13 hu
    let p15 := fun hu => cl482 hu p0 p11 p4 a7
    let p16 := of_not_ne (fun hu => cl58 a0 p15 hu)
    let p17 := fun hu => cl321 p16 hu
    cl130 p14 p3 p17
  have cl535 : col 11 = 0 → col 24 ≠ 2 → col 36 ≠ 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl292 a0 hu
    let p1 := of_not_ne (fun hu => cl98 p0 hu a1)
    let p2 := fun hu => cl383 p1 hu
    let p3 := fun hu => cl190 hu a0
    let p4 := of_not_ne (fun hu => cl6 p3 a3 hu)
    let p5 := fun hu => cl195 p4 hu
    cl146 a2 p2 p5
  have cl538 : col 16 = 0 → col 18 ≠ 1 → col 11 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl289 hu a0
    let p1 := of_not_ne (fun hu => cl46 p0 hu a2)
    let p2 := fun hu => cl227 hu p1
    let p3 := fun hu => cl331 a0 hu
    let p4 := of_not_ne (fun hu => cl74 p3 a1 hu)
    let p5 := fun hu => cl231 hu p4
    cl18 a3 p2 p5
  have cl539 : col 22 ≠ 1 → col 32 ≠ 1 → col 14 ≠ 0 → col 16 = 2 → col 18 ≠ 1 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl531 a3 a1 a2 a0 hu a4 a5 a6)
    let p1 := fun hu => cl222 p0 hu
    let p2 := of_not_ne (fun hu => cl130 hu a1 p1)
    let p3 := fun hu => cl415 p2 hu
    let p4 := fun hu => cl423 hu a6
    let p5 := of_not_ne (fun hu => cl138 p3 hu p4)
    let p6 := fun hu => cl413 hu p5
    let p7 := fun hu => cl219 p0 hu
    let p8 := of_not_ne (fun hu => cl126 hu p6 p7)
    let p9 := fun hu => cl343 hu p8
    let p10 := fun hu => cl348 hu a6
    let p11 := of_not_ne (fun hu => cl70 p9 hu p10)
    let p12 := of_not_ne (fun hu => cl521 p0 hu p6)
    let p13 := fun hu => cl357 p12 hu
    let p14 := of_not_ne (fun hu => cl94 a5 hu p13)
    cl338 p11 p14
  have cl540 : col 11 = 1 → col 18 ≠ 1 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl450 hu
    let p2 := fun hu => cl527 hu a2 a3
    let p3 := fun hu => cl227 hu a0
    let p4 := of_not_ne (fun hu => cl18 p2 p3 hu)
    let p5 := fun hu => cl231 p4 hu
    let p6 := of_not_ne (fun hu => cl74 hu a1 p5)
    let p7 := fun hu => cl316 hu p6
    let p8 := fun hu => cl431 hu a2
    let p9 := fun hu => cl423 hu a3
    let p10 := fun hu => cl500 hu p7 p8 p9
    let p11 := fun hu => cl49 a0 hu
    let p12 := fun hu => cl538 hu a1 p11 p2
    let p13 := fun hu => cl290 a0 hu
    let p14 := of_not_ne (fun hu => cl66 p12 p13 hu)
    let p15 := fun hu => cl529 hu a2 a3
    let p16 := of_not_ne (fun hu => cl539 hu p10 p7 p14 a1 p15 a3)
    let p17 := fun hu => cl374 p16 hu
    let p18 := of_not_ne (fun hu => cl162 p1 p17 hu)
    let p19 := fun hu => cl390 hu p18
    let p20 := of_not_ne (fun hu => cl102 hu p0 p19)
    let p21 := fun hu => cl385 p20 hu
    let p22 := fun hu => cl371 p16 hu
    let p23 := fun hu => cl299 hu p16
    let p24 := fun hu => cl297 hu p14
    let p25 := of_not_ne (fun hu => cl50 hu p23 p24)
    let p26 := fun hu => cl301 p25 hu
    let p27 := fun hu => cl293 a0 hu
    let p28 := of_not_ne (fun hu => cl98 p26 p27 hu)
    let p29 := fun hu => cl381 p28 hu
    cl122 p21 p22 p29
  have cl541 : col 22 = 1 → col 30 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl371 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu p0 a1)
    let p2 := fun hu => cl385 hu p1
    let p3 := fun hu => cl451 hu
    let p4 := fun hu => cl450 hu
    let p5 := fun hu => cl374 a0 hu
    let p6 := of_not_ne (fun hu => cl162 p4 p5 hu)
    let p7 := fun hu => cl390 hu p6
    cl102 p2 p3 p7
  have cl542 : col 14 ≠ 0 → col 18 ≠ 1 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl431 hu a2
    let p1 := fun hu => cl423 hu a3
    let p2 := fun hu => cl500 hu a0 p0 p1
    let p3 := fun hu => cl540 hu a1 a2 a3
    let p4 := fun hu => cl527 hu a2 a3
    let p5 := fun hu => cl200 hu a2
    let p6 := fun hu => cl429 hu a3
    let p7 := fun hu => cl499 hu p4 p5 p6
    let p8 := of_not_ne (fun hu => cl46 hu p3 p7)
    let p9 := fun hu => cl434 hu a2
    let p10 := fun hu => cl520 hu a2 a3
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl424 hu p11
    let p13 := of_not_ne (fun hu => cl535 p8 hu p12 p5)
    let p14 := fun hu => cl381 p13 hu
    let p15 := fun hu => cl541 hu p14
    let p16 := fun hu => cl303 hu p13
    let p17 := fun hu => cl538 hu a1 p7 p4
    let p18 := of_not_ne (fun hu => cl532 a0 p15 p16 p17 hu a1 a2 a3)
    let p19 := fun hu => cl222 p18 hu
    let p20 := of_not_ne (fun hu => cl130 hu p2 p19)
    let p21 := fun hu => cl415 p20 hu
    let p22 := of_not_ne (fun hu => cl138 p21 hu p1)
    let p23 := fun hu => cl413 hu p22
    let p24 := fun hu => cl219 p18 hu
    let p25 := of_not_ne (fun hu => cl126 hu p23 p24)
    let p26 := fun hu => cl343 hu p25
    let p27 := fun hu => cl348 hu a3
    let p28 := of_not_ne (fun hu => cl70 p26 hu p27)
    let p29 := fun hu => cl529 hu a2 a3
    let p30 := of_not_ne (fun hu => cl521 p18 hu p23)
    let p31 := fun hu => cl357 p30 hu
    let p32 := of_not_ne (fun hu => cl94 p29 hu p31)
    cl338 p28 p32
  have cl543 : col 18 ≠ 1 → col 42 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl542 hu a0 a1 a2)
    let p1 := fun hu => cl60 p0 hu
    let p2 := fun hu => cl529 hu a1 a2
    let p3 := fun hu => cl540 hu a0 a1 a2
    let p4 := fun hu => cl527 hu a1 a2
    let p5 := fun hu => cl200 hu a1
    let p6 := fun hu => cl429 hu a2
    let p7 := fun hu => cl499 hu p4 p5 p6
    let p8 := of_not_ne (fun hu => cl46 hu p3 p7)
    let p9 := fun hu => cl434 hu a1
    let p10 := fun hu => cl520 hu a1 a2
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl424 hu p11
    let p13 := of_not_ne (fun hu => cl535 p8 hu p12 p5)
    let p14 := fun hu => cl381 p13 hu
    let p15 := fun hu => cl316 p0 hu
    let p16 := of_not_ne (fun hu => cl74 p15 a0 hu)
    let p17 := fun hu => cl231 hu p16
    let p18 := of_not_ne (fun hu => cl18 p4 hu p17)
    let p19 := fun hu => cl224 p18 hu
    let p20 := fun hu => cl309 hu p16
    let p21 := of_not_ne (fun hu => cl511 p1 p2 p14 p19 p7 p4 hu p20 a2)
    cl541 p21 p14
  have cl544 : col 3 = 2 → col 31 ≠ 1 → col 23 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl219 a0 hu
    let p1 := of_not_ne (fun hu => cl126 hu a1 p0)
    let p2 := fun hu => cl343 hu p1
    let p3 := of_not_ne (fun hu => cl70 p2 hu a3)
    let p4 := of_not_ne (fun hu => cl521 a0 hu a1)
    let p5 := fun hu => cl357 p4 hu
    let p6 := of_not_ne (fun hu => cl94 a2 hu p5)
    cl338 p3 p6
  have cl545 : col 42 = 1 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl431 hu a0
    let p1 := fun hu => cl434 hu a0
    let p2 := fun hu => cl520 hu a0 a1
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl313 hu p3
    let p5 := of_not_ne (fun hu => cl543 hu a0 a1)
    let p6 := fun hu => cl308 hu p5
    let p7 := of_not_ne (fun hu => cl54 p4 p6 hu)
    let p8 := fun hu => cl312 p7 hu
    let p9 := of_not_ne (fun hu => cl158 hu p0 p8)
    let p10 := fun hu => cl325 hu p9
    let p11 := fun hu => cl317 hu p5
    let p12 := of_not_ne (fun hu => cl58 p10 p11 hu)
    let p13 := fun hu => cl324 p12 hu
    let p14 := fun hu => cl423 hu a1
    let p15 := fun hu => cl500 hu p10 p0 p14
    let p16 := fun hu => cl321 p12 hu
    let p17 := of_not_ne (fun hu => cl130 hu p15 p16)
    let p18 := fun hu => cl220 hu p17
    let p19 := fun hu => cl418 hu p9
    let p20 := of_not_ne (fun hu => cl138 p19 hu p14)
    let p21 := fun hu => cl413 hu p20
    let p22 := fun hu => cl529 hu a0 a1
    let p23 := fun hu => cl348 hu a1
    let p24 := fun hu => cl544 hu p21 p22 p23
    let p25 := of_not_ne (fun hu => cl14 p18 hu p24)
    let p26 := of_not_ne (fun hu => cl494 hu p10 p13 p25 a1)
    let p27 := fun hu => cl332 hu p5
    let p28 := of_not_ne (fun hu => cl524 p25 p13 p10 p27 hu a1)
    let p29 := fun hu => cl424 hu p3
    let p30 := fun hu => cl200 hu a0
    let p31 := of_not_ne (fun hu => cl535 p28 hu p29 p30)
    let p32 := fun hu => cl303 hu p31
    let p33 := of_not_ne (fun hu => cl495 p26 p32 hu)
    let p34 := fun hu => cl381 p31 hu
    cl541 p33 p34
  have cl546 : col 16 = 2 → col 35 ≠ 0 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl299 hu a2
    let p1 := fun hu => cl297 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl304 p2 hu
    let p4 := fun hu => cl336 a0 hu
    let p5 := of_not_ne (fun hu => cl142 a1 hu p4)
    let p6 := fun hu => cl392 hu p5
    let p7 := fun hu => cl447 hu
    let p8 := fun hu => cl365 hu a2
    let p9 := of_not_ne (fun hu => cl86 p7 p8 hu)
    let p10 := fun hu => cl369 p9 hu
    cl106 p3 p6 p10
  have cl547 : col 1 ≠ 1 → col 11 ≠ 0 → col 22 = 1 → col 14 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl545 hu a4
    let p1 := fun hu => cl438 hu a4
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl433 hu p2
    let p4 := fun hu => cl450 hu
    let p5 := fun hu => cl374 a2 hu
    let p6 := of_not_ne (fun hu => cl162 p4 p5 hu)
    let p7 := fun hu => cl483 a3 p6 hu a0 a4
    let p8 := of_not_ne (fun hu => cl166 p3 hu p7)
    let p9 := fun hu => cl425 hu p8
    let p10 := fun hu => cl199 hu p2
    let p11 := of_not_ne (fun hu => cl6 p10 a0 hu)
    let p12 := fun hu => cl195 p11 hu
    let p13 := of_not_ne (fun hu => cl146 hu p9 p12)
    let p14 := fun hu => cl382 hu p13
    let p15 := fun hu => cl192 p11 hu
    let p16 := of_not_ne (fun hu => cl46 a1 hu p15)
    let p17 := fun hu => cl293 p16 hu
    let p18 := of_not_ne (fun hu => cl541 a2 hu)
    let p19 := fun hu => cl381 hu p18
    cl98 p14 p17 p19
  have cl548 : col 18 = 1 → col 22 = 1 → col 14 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl332 hu a0
    let p1 := fun hu => cl317 hu a0
    let p2 := of_not_ne (fun hu => cl58 hu p1 a2)
    let p3 := fun hu => cl322 p2 hu
    let p4 := fun hu => cl546 hu p3 a1
    let p5 := of_not_ne (fun hu => cl66 hu p0 p4)
    let p6 := fun hu => cl289 hu p5
    let p7 := of_not_ne (fun hu => cl547 hu p6 a1 a2 a3)
    let p8 := fun hu => cl197 p7 hu
    let p9 := fun hu => cl429 hu a3
    let p10 := of_not_ne (fun hu => cl154 hu p8 p9)
    let p11 := fun hu => cl232 hu p10
    let p12 := fun hu => cl230 hu a0
    let p13 := fun hu => cl191 p7 hu
    let p14 := of_not_ne (fun hu => cl46 p6 p13 hu)
    let p15 := fun hu => cl228 hu p14
    cl18 p11 p12 p15
  have cl549 : col 7 = 2 → col 27 ≠ 2 → col 19 ≠ 1 → col 28 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl255 a0 hu
    let p1 := of_not_ne (fun hu => cl78 hu a2 p0)
    let p2 := fun hu => cl349 p1 hu
    let p3 := fun hu => cl258 a0 hu
    let p4 := of_not_ne (fun hu => cl114 a3 hu p3)
    let p5 := fun hu => cl398 hu p4
    cl110 p2 p5 a1
  have cl550 : col 9 = 1 → col 7 ≠ 1 → col 28 ≠ 0 → col 2 ≠ 0 → col 13 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl203 hu a0
    let p1 := of_not_ne (fun hu => cl10 a3 p0 hu)
    let p2 := fun hu => cl210 p1 hu
    let p3 := fun hu => cl266 a0 hu
    let p4 := fun hu => cl549 hu p2 p3 a2
    let p5 := of_not_ne (fun hu => cl30 hu a1 p4)
    let p6 := fun hu => cl250 p5 hu
    let p7 := of_not_ne (fun hu => cl54 p6 hu a4)
    let p8 := fun hu => cl314 p7 hu
    let p9 := fun hu => cl253 p5 hu
    let p10 := of_not_ne (fun hu => cl78 p9 p3 hu)
    let p11 := fun hu => cl354 p10 hu
    cl166 a5 p8 p11
  have cl552 : col 19 = 2 → col 7 ≠ 1 → col 13 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl255 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu a1 p0)
    let p2 := fun hu => cl250 p1 hu
    let p3 := fun hu => cl354 a0 hu
    let p4 := of_not_ne (fun hu => cl166 a3 hu p3)
    let p5 := fun hu => cl314 hu p4
    cl54 p2 p5 a2
  have cl553 : col 7 ≠ 1 → col 28 ≠ 0 → col 22 = 1 → col 39 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl327 hu a3
    let p1 := fun hu => cl450 hu
    let p2 := fun hu => cl374 a2 hu
    let p3 := of_not_ne (fun hu => cl162 p1 p2 hu)
    let p4 := fun hu => cl545 hu a4
    let p5 := fun hu => cl432 a3 hu
    let p6 := of_not_ne (fun hu => cl170 hu p4 p5)
    let p7 := fun hu => cl433 hu p6
    let p8 := fun hu => cl451 hu
    let p9 := of_not_ne (fun hu => cl541 a2 hu)
    let p10 := fun hu => cl387 hu p9
    let p11 := of_not_ne (fun hu => cl102 hu p8 p10)
    let p12 := fun hu => cl205 hu p11
    let p13 := fun hu => cl312 hu a3
    let p14 := fun hu => cl550 hu a0 a1 p12 p13 p7
    let p15 := fun hu => cl270 hu p9
    let p16 := of_not_ne (fun hu => cl38 hu p14 p15)
    let p17 := fun hu => cl265 p16 hu
    let p18 := fun hu => cl552 hu a0 p13 p7
    let p19 := of_not_ne (fun hu => cl78 p17 hu p18)
    let p20 := fun hu => cl353 p19 hu
    let p21 := of_not_ne (fun hu => cl166 p7 p20 hu)
    let p22 := of_not_ne (fun hu => cl483 p0 p3 p21 hu a4)
    let p23 := fun hu => cl271 p16 hu
    let p24 := fun hu => cl426 hu p21
    let p25 := of_not_ne (fun hu => cl146 p23 hu p24)
    cl194 p22 p25
  have cl554 : col 38 = 0 → col 22 = 1 → col 39 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl400 hu a0
    let p1 := of_not_ne (fun hu => cl553 hu p0 a1 a2 a3)
    let p2 := fun hu => cl251 p1 hu
    let p3 := fun hu => cl312 hu a2
    let p4 := of_not_ne (fun hu => cl54 hu p2 p3)
    let p5 := fun hu => cl307 p4 hu
    let p6 := fun hu => cl327 hu a2
    let p7 := fun hu => cl548 hu a1 p6 a3
    let p8 := fun hu => cl232 hu a0
    let p9 := fun hu => cl224 hu p1
    let p10 := of_not_ne (fun hu => cl18 p8 p9 hu)
    let p11 := fun hu => cl231 p10 hu
    cl74 p5 p7 p11
  have cl555 : col 22 = 1 → col 39 = 2 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl545 hu a2
    let p1 := fun hu => cl432 a1 hu
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl433 hu p2
    let p4 := fun hu => cl327 hu a1
    let p5 := fun hu => cl450 hu
    let p6 := fun hu => cl374 a0 hu
    let p7 := of_not_ne (fun hu => cl162 p5 p6 hu)
    let p8 := fun hu => cl554 hu a0 a1 a2
    let p9 := fun hu => cl429 hu a2
    let p10 := of_not_ne (fun hu => cl154 p8 hu p9)
    let p11 := fun hu => cl197 hu p10
    let p12 := fun hu => cl483 p4 p7 hu p11 a2
    let p13 := of_not_ne (fun hu => cl166 p3 hu p12)
    let p14 := fun hu => cl314 hu p13
    let p15 := fun hu => cl312 hu a1
    let p16 := of_not_ne (fun hu => cl54 hu p14 p15)
    let p17 := fun hu => cl307 p16 hu
    let p18 := fun hu => cl548 hu a0 p4 a2
    let p19 := of_not_ne (fun hu => cl547 p11 hu a0 p4 a2)
    let p20 := fun hu => cl226 hu p19
    let p21 := fun hu => cl233 hu p10
    let p22 := of_not_ne (fun hu => cl18 p20 p21 hu)
    let p23 := fun hu => cl231 p22 hu
    cl74 p17 p18 p23
  have cl557 : col 19 ≠ 2 → col 30 ≠ 2 → col 7 ≠ 0 → col 27 ≠ 2 → col 28 ≠ 1 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl443 hu
    let p2 := fun hu => cl455 hu a2 a4 a0
    let p3 := of_not_ne (fun hu => cl110 p2 hu a3)
    let p4 := fun hu => cl377 hu p3
    let p5 := of_not_ne (fun hu => cl94 a5 p4 hu)
    let p6 := fun hu => cl186 hu p5
    let p7 := of_not_ne (fun hu => cl2 hu p1 p6)
    let p8 := fun hu => cl178 p7 hu
    let p9 := fun hu => cl209 hu p3
    let p10 := of_not_ne (fun hu => cl10 p8 p9 hu)
    let p11 := fun hu => cl207 p10 hu
    let p12 := of_not_ne (fun hu => cl102 hu p0 p11)
    let p13 := of_not_ne (fun hu => cl454 p3 hu p8 a0)
    let p14 := fun hu => cl269 p13 hu
    let p15 := of_not_ne (fun hu => cl122 hu p14 a1)
    cl385 p12 p15
  have cl558 : col 2 = 0 → col 27 ≠ 2 → col 23 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl208 a0 hu
    let p1 := of_not_ne (fun hu => cl110 p0 hu a1)
    let p2 := fun hu => cl377 hu p1
    let p3 := fun hu => cl178 hu a0
    let p4 := fun hu => cl443 hu
    let p5 := of_not_ne (fun hu => cl2 p3 p4 hu)
    let p6 := fun hu => cl186 p5 hu
    cl94 a2 p2 p6
  have cl559 : col 27 = 1 → col 24 ≠ 1 → col 16 ≠ 2 → col 2 ≠ 0 → col 36 ≠ 2 → col 4 ≠ 1 → col 1 ≠ 1 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl209 hu a0
    let p2 := of_not_ne (fun hu => cl10 a3 p1 hu)
    let p3 := fun hu => cl207 p2 hu
    let p4 := of_not_ne (fun hu => cl102 hu p0 p3)
    let p5 := fun hu => cl385 p4 hu
    let p6 := fun hu => cl466 a0 a2 a5 p4 hu a6
    let p7 := of_not_ne (fun hu => cl166 a7 hu p6)
    let p8 := fun hu => cl425 hu p7
    let p9 := of_not_ne (fun hu => cl146 hu p8 a4)
    let p10 := fun hu => cl271 hu p9
    let p11 := fun hu => cl204 p2 hu
    let p12 := of_not_ne (fun hu => cl38 p10 hu p11)
    let p13 := fun hu => cl269 p12 hu
    let p14 := fun hu => cl382 hu p9
    let p15 := of_not_ne (fun hu => cl98 p14 a1 hu)
    let p16 := fun hu => cl381 p15 hu
    cl122 p5 p13 p16
  have cl560 : col 18 ≠ 1 → col 13 = 0 → col 38 = 1 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl313 a1 hu
    let p1 := fun hu => cl233 hu a2
    let p2 := fun hu => cl307 a1 hu
    let p3 := of_not_ne (fun hu => cl74 p2 a0 hu)
    let p4 := fun hu => cl231 hu p3
    let p5 := of_not_ne (fun hu => cl18 hu p1 p4)
    let p6 := fun hu => cl226 p5 hu
    let p7 := fun hu => cl545 hu a5
    let p8 := fun hu => cl432 a3 hu
    let p9 := of_not_ne (fun hu => cl170 hu p7 p8)
    let p10 := fun hu => cl199 hu p9
    let p11 := fun hu => cl197 hu a2
    let p12 := of_not_ne (fun hu => cl6 p10 p11 hu)
    let p13 := fun hu => cl192 p12 hu
    let p14 := of_not_ne (fun hu => cl46 p6 hu p13)
    let p15 := fun hu => cl293 p14 hu
    let p16 := fun hu => cl333 hu p3
    let p17 := fun hu => cl401 hu a2
    let p18 := fun hu => cl348 hu a5
    let p19 := fun hu => cl456 hu a4 p17 p18
    let p20 := fun hu => cl558 hu p19 a4
    let p21 := fun hu => cl195 p12 hu
    let p22 := fun hu => cl559 hu p15 p16 p20 p21 p1 p11 p0
    let p23 := of_not_ne (fun hu => cl110 hu p22 p19)
    let p24 := fun hu => cl250 hu a1
    let p25 := of_not_ne (fun hu => cl455 p23 p24 p17 hu)
    let p26 := fun hu => cl354 p25 hu
    let p27 := of_not_ne (fun hu => cl166 p0 hu p26)
    let p28 := fun hu => cl425 hu p27
    let p29 := of_not_ne (fun hu => cl146 hu p28 p21)
    let p30 := fun hu => cl271 hu p29
    let p31 := fun hu => cl267 hu p25
    let p32 := of_not_ne (fun hu => cl38 p30 hu p31)
    let p33 := fun hu => cl269 p32 hu
    let p34 := fun hu => cl382 hu p29
    let p35 := of_not_ne (fun hu => cl98 p34 p15 hu)
    let p36 := fun hu => cl381 p35 hu
    let p37 := of_not_ne (fun hu => cl122 hu p33 p36)
    let p38 := fun hu => cl385 hu p37
    let p39 := fun hu => cl451 hu
    let p40 := fun hu => cl203 hu p32
    let p41 := of_not_ne (fun hu => cl10 p20 p40 hu)
    let p42 := fun hu => cl207 p41 hu
    cl102 p38 p39 p42
  have cl561 : col 19 = 2 → col 16 ≠ 1 → col 2 ≠ 0 → col 36 ≠ 2 → col 11 ≠ 2 → col 22 ≠ 1 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl354 a0 hu
    let p1 := of_not_ne (fun hu => cl166 a6 hu p0)
    let p2 := fun hu => cl425 hu p1
    let p3 := of_not_ne (fun hu => cl146 hu p2 a3)
    let p4 := fun hu => cl382 hu p3
    let p5 := fun hu => cl451 hu
    let p6 := fun hu => cl271 hu p3
    let p7 := fun hu => cl267 hu a0
    let p8 := of_not_ne (fun hu => cl38 p6 hu p7)
    let p9 := fun hu => cl203 hu p8
    let p10 := of_not_ne (fun hu => cl10 a2 p9 hu)
    let p11 := fun hu => cl207 p10 hu
    let p12 := of_not_ne (fun hu => cl102 hu p5 p11)
    let p13 := fun hu => cl385 p12 hu
    let p14 := fun hu => cl269 p8 hu
    let p15 := of_not_ne (fun hu => cl122 p13 p14 hu)
    let p16 := fun hu => cl381 hu p15
    let p17 := of_not_ne (fun hu => cl98 p4 hu p16)
    let p18 := fun hu => cl293 hu p17
    let p19 := of_not_ne (fun hu => cl46 hu p18 a4)
    let p20 := fun hu => cl289 p19 hu
    let p21 := fun hu => cl372 hu p15
    let p22 := of_not_ne (fun hu => cl90 hu a5 p21)
    let p23 := fun hu => cl298 hu p22
    let p24 := fun hu => cl302 hu p17
    let p25 := of_not_ne (fun hu => cl50 p23 p24 hu)
    let p26 := fun hu => cl297 p25 hu
    cl66 p20 a1 p26
  have cl562 : col 13 = 0 → col 38 = 1 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl250 hu a0
    let p1 := fun hu => cl401 hu a1
    let p2 := of_not_ne (fun hu => cl560 hu a0 a1 a2 a3 a4)
    let p3 := fun hu => cl332 hu p2
    let p4 := fun hu => cl348 hu a4
    let p5 := fun hu => cl456 hu a3 p1 p4
    let p6 := fun hu => cl558 hu p5 a3
    let p7 := fun hu => cl545 hu a4
    let p8 := fun hu => cl432 a2 hu
    let p9 := of_not_ne (fun hu => cl170 hu p7 p8)
    let p10 := fun hu => cl199 hu p9
    let p11 := fun hu => cl197 hu a1
    let p12 := of_not_ne (fun hu => cl6 p10 p11 hu)
    let p13 := fun hu => cl195 p12 hu
    let p14 := fun hu => cl192 p12 hu
    let p15 := fun hu => cl555 hu a2 a4
    let p16 := fun hu => cl313 a0 hu
    let p17 := fun hu => cl561 hu p3 p6 p13 p14 p15 p16
    let p18 := fun hu => cl455 hu p0 p1 p17
    let p19 := of_not_ne (fun hu => cl110 p18 hu p5)
    let p20 := of_not_ne (fun hu => cl454 p19 hu p6 p17)
    let p21 := fun hu => cl272 p20 hu
    let p22 := of_not_ne (fun hu => cl146 hu p21 p13)
    let p23 := fun hu => cl382 hu p22
    let p24 := of_not_ne (fun hu => cl557 p17 hu p0 p5 p1 a3)
    let p25 := fun hu => cl381 hu p24
    let p26 := of_not_ne (fun hu => cl98 p23 hu p25)
    let p27 := fun hu => cl293 hu p26
    let p28 := of_not_ne (fun hu => cl46 hu p27 p14)
    let p29 := fun hu => cl289 p28 hu
    let p30 := fun hu => cl372 hu p24
    let p31 := of_not_ne (fun hu => cl90 hu p15 p30)
    let p32 := fun hu => cl298 hu p31
    let p33 := fun hu => cl302 hu p26
    let p34 := of_not_ne (fun hu => cl50 p32 p33 hu)
    let p35 := fun hu => cl297 p34 hu
    cl66 p29 p3 p35
  have cl563 : col 38 = 1 → col 3 = 1 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl401 hu a0
    let p1 := fun hu => cl348 hu a4
    let p2 := fun hu => cl456 hu a3 p0 p1
    let p3 := fun hu => cl558 hu p2 a3
    let p4 := fun hu => cl562 hu a0 a2 a3 a4
    let p5 := fun hu => cl312 hu a2
    let p6 := of_not_ne (fun hu => cl54 p4 hu p5)
    let p7 := fun hu => cl251 hu p6
    let p8 := fun hu => cl555 hu a2 a4
    let p9 := fun hu => cl545 hu a4
    let p10 := fun hu => cl432 a2 hu
    let p11 := of_not_ne (fun hu => cl170 hu p9 p10)
    let p12 := fun hu => cl433 hu p11
    let p13 := fun hu => cl314 p6 hu
    let p14 := of_not_ne (fun hu => cl166 p12 p13 hu)
    let p15 := fun hu => cl197 hu a0
    let p16 := of_not_ne (fun hu => cl498 a1 p3 p7 hu p8 p14 p15 a4)
    let p17 := fun hu => cl223 p16 hu
    let p18 := fun hu => cl552 hu p7 p5 p12
    let p19 := fun hu => cl455 hu p17 p0 p18
    let p20 := fun hu => cl229 p16 hu
    let p21 := fun hu => cl226 p16 hu
    let p22 := fun hu => cl233 hu a0
    let p23 := fun hu => cl519 hu p19 p0 p20 p21 p22 p14 p15 a4
    let p24 := fun hu => cl327 hu a2
    let p25 := of_not_ne (fun hu => cl58 hu p23 p24)
    let p26 := of_not_ne (fun hu => cl517 hu p19 p0 p21 p22 p14 p15 a4)
    cl319 p25 p26
  have cl566 : col 7 ≠ 1 → col 28 = 2 → col 27 ≠ 0 → col 13 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl506 a1 a2 a0 hu)
    cl552 p0 a0 a3 a4
  have cl567 : col 11 = 0 → col 12 ≠ 0 → col 24 ≠ 2 → col 16 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl292 a0 hu
    let p1 := of_not_ne (fun hu => cl98 p0 hu a2)
    let p2 := fun hu => cl302 hu p1
    let p3 := fun hu => cl289 a0 hu
    let p4 := of_not_ne (fun hu => cl66 p3 a3 hu)
    let p5 := fun hu => cl297 hu p4
    cl50 a1 p2 p5
  have cl568 : col 19 ≠ 2 → col 16 ≠ 1 → col 11 ≠ 2 → col 7 ≠ 0 → col 27 = 1 → col 27 ≠ 2 → col 2 ≠ 0 → col 22 ≠ 1 → col 23 ≠ 0 → col 1 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl398 a4 hu
    let p1 := of_not_ne (fun hu => cl557 a0 hu a3 a5 p0 a8)
    let p2 := fun hu => cl372 hu p1
    let p3 := of_not_ne (fun hu => cl90 hu a7 p2)
    let p4 := fun hu => cl298 hu p3
    let p5 := fun hu => cl381 hu p1
    let p6 := fun hu => cl567 hu p4 p5 a1
    let p7 := of_not_ne (fun hu => cl46 p6 hu a2)
    let p8 := fun hu => cl293 p7 hu
    let p9 := of_not_ne (fun hu => cl98 hu p8 p5)
    let p10 := fun hu => cl382 p9 hu
    let p11 := of_not_ne (fun hu => cl454 a4 hu a6 a0)
    let p12 := fun hu => cl272 p11 hu
    let p13 := fun hu => cl191 hu p7
    let p14 := of_not_ne (fun hu => cl6 a9 p13 hu)
    let p15 := fun hu => cl195 p14 hu
    cl146 p10 p12 p15
  have cl569 : col 27 ≠ 0 → col 27 ≠ 2 → col 2 ≠ 0 → col 38 = 0 → col 22 ≠ 1 → col 14 ≠ 2 → col 13 ≠ 2 → col 23 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl196 hu a3
    let p1 := fun hu => cl400 hu a3
    let p2 := of_not_ne (fun hu => cl110 a0 hu a1)
    let p3 := fun hu => cl398 p2 hu
    let p4 := of_not_ne (fun hu => cl114 p1 p3 hu)
    let p5 := fun hu => cl433 hu a8
    let p6 := of_not_ne (fun hu => cl566 hu p4 a0 a6 p5)
    let p7 := fun hu => cl251 p6 hu
    let p8 := of_not_ne (fun hu => cl54 hu p7 a6)
    let p9 := fun hu => cl307 p8 hu
    let p10 := fun hu => cl232 hu a3
    let p11 := fun hu => cl224 hu p6
    let p12 := of_not_ne (fun hu => cl18 p10 p11 hu)
    let p13 := fun hu => cl231 p12 hu
    let p14 := of_not_ne (fun hu => cl74 p9 hu p13)
    let p15 := fun hu => cl332 hu p14
    let p16 := fun hu => cl228 p12 hu
    let p17 := fun hu => cl31 hu p6
    let p18 := of_not_ne (fun hu => cl568 hu p15 p16 p17 p2 a1 a2 a4 a7 p0)
    let p19 := of_not_ne (fun hu => cl561 p18 p15 a2 hu p16 a4 p5)
    let p20 := fun hu => cl195 hu p19
    let p21 := of_not_ne (fun hu => cl6 p0 hu p20)
    let p22 := fun hu => cl191 p21 hu
    let p23 := of_not_ne (fun hu => cl46 hu p22 p16)
    let p24 := fun hu => cl384 hu p19
    let p25 := of_not_ne (fun hu => cl567 p23 hu p24 p15)
    let p26 := fun hu => cl304 p25 hu
    let p27 := fun hu => cl52 p25 hu
    let p28 := fun hu => cl495 hu p27 a4
    let p29 := fun hu => cl317 hu p14
    let p30 := of_not_ne (fun hu => cl58 hu p29 a5)
    let p31 := fun hu => cl241 hu p30
    let p32 := fun hu => cl445 hu
    let p33 := of_not_ne (fun hu => cl26 p31 p32 hu)
    let p34 := fun hu => cl249 p33 hu
    cl106 p26 p28 p34
  have cl570 : col 18 = 1 → col 27 = 0 → col 2 ≠ 0 → col 4 ≠ 0 → col 22 ≠ 1 → col 14 ≠ 2 → col 13 ≠ 2 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl199 hu a7
    let p1 := of_not_ne (fun hu => cl503 a0 hu a3 a6)
    let p2 := fun hu => cl31 hu p1
    let p3 := fun hu => cl257 p1 hu
    let p4 := of_not_ne (fun hu => cl455 a1 p2 p3 hu)
    let p5 := fun hu => cl332 hu a0
    let p6 := fun hu => cl230 hu a0
    let p7 := of_not_ne (fun hu => cl18 a3 p6 hu)
    let p8 := fun hu => cl228 p7 hu
    let p9 := fun hu => cl433 hu a7
    let p10 := of_not_ne (fun hu => cl561 p4 p5 a2 hu p8 a4 p9)
    let p11 := fun hu => cl195 hu p10
    let p12 := of_not_ne (fun hu => cl6 p0 hu p11)
    let p13 := fun hu => cl191 p12 hu
    let p14 := of_not_ne (fun hu => cl46 hu p13 p8)
    let p15 := fun hu => cl384 hu p10
    let p16 := of_not_ne (fun hu => cl567 p14 hu p15 p5)
    let p17 := fun hu => cl304 p16 hu
    let p18 := fun hu => cl52 p16 hu
    let p19 := fun hu => cl495 hu p18 a4
    let p20 := fun hu => cl317 hu a0
    let p21 := of_not_ne (fun hu => cl58 hu p20 a5)
    let p22 := fun hu => cl241 hu p21
    let p23 := fun hu => cl445 hu
    let p24 := of_not_ne (fun hu => cl26 p22 p23 hu)
    let p25 := fun hu => cl249 p24 hu
    cl106 p17 p19 p25
  have cl571 : col 12 = 0 → col 26 ≠ 2 → col 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl304 a0 hu
    let p1 := fun hu => cl52 a0 hu
    let p2 := fun hu => cl495 hu p1 a2
    cl106 p0 p2 a1
  have cl572 : col 7 = 1 → col 18 ≠ 1 → col 4 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl251 a0 hu
    let p1 := of_not_ne (fun hu => cl54 hu p0 a3)
    let p2 := fun hu => cl307 p1 hu
    let p3 := fun hu => cl224 hu a0
    let p4 := of_not_ne (fun hu => cl18 a2 p3 hu)
    let p5 := fun hu => cl231 p4 hu
    cl74 p2 a1 p5
  have cl573 : col 27 = 0 → col 2 ≠ 0 → col 3 = 1 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl563 hu a2 a3 a4 a5
    let p1 := fun hu => cl429 hu a5
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl232 hu p2
    let p4 := fun hu => cl555 hu a3 a5
    let p5 := fun hu => cl327 hu a3
    let p6 := fun hu => cl312 hu a3
    let p7 := fun hu => cl545 hu a5
    let p8 := fun hu => cl432 a3 hu
    let p9 := of_not_ne (fun hu => cl170 hu p7 p8)
    let p10 := fun hu => cl570 hu a0 a1 p3 p4 p5 p6 p9
    let p11 := fun hu => cl572 hu p10 p3 p6
    let p12 := fun hu => cl433 hu p9
    let p13 := fun hu => cl349 hu a0
    let p14 := fun hu => cl552 hu p11 p6 p12
    let p15 := of_not_ne (fun hu => cl78 p13 hu p14)
    let p16 := fun hu => cl353 p15 hu
    let p17 := of_not_ne (fun hu => cl166 p12 p16 hu)
    let p18 := of_not_ne (fun hu => cl498 a2 a1 p11 p3 p4 p17 hu a5)
    let p19 := fun hu => cl194 p18 hu
    let p20 := fun hu => cl426 hu p17
    let p21 := of_not_ne (fun hu => cl146 hu p19 p20)
    let p22 := fun hu => cl382 hu p21
    let p23 := fun hu => cl510 hu p5 a4 p10 p4 a5
    let p24 := fun hu => cl444 hu
    let p25 := fun hu => cl212 a2 hu
    let p26 := of_not_ne (fun hu => cl22 p24 p25 hu)
    let p27 := fun hu => cl240 p26 hu
    let p28 := fun hu => cl397 a0 hu
    let p29 := fun hu => cl550 hu p11 p28 a1 p6 p12
    let p30 := fun hu => cl481 hu p22 p29 p20
    let p31 := of_not_ne (fun hu => cl508 p23 p27 p30 p11 hu p3 p4 p6)
    let p32 := fun hu => cl294 p31 hu
    let p33 := of_not_ne (fun hu => cl98 p22 hu p32)
    let p34 := fun hu => cl302 hu p33
    let p35 := of_not_ne (fun hu => cl492 hu p30 p34 p22 p4)
    let p36 := fun hu => cl300 hu p35
    let p37 := of_not_ne (fun hu => cl50 hu p34 p36)
    let p38 := of_not_ne (fun hu => cl571 p37 hu p4)
    let p39 := fun hu => cl295 p37 hu
    let p40 := of_not_ne (fun hu => cl66 p39 hu p23)
    let p41 := fun hu => cl335 p40 hu
    cl491 p38 p41 p27
  have cl574 : col 12 = 0 → col 16 ≠ 2 → col 29 ≠ 2 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl571 a0 hu a3)
    let p1 := fun hu => cl295 a0 hu
    let p2 := of_not_ne (fun hu => cl66 p1 hu a1)
    let p3 := fun hu => cl335 p2 hu
    cl491 p0 p3 a2
  have cl575 : col 26 = 2 → col 3 = 1 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl249 hu a0
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl109 hu a0
    let p4 := fun hu => cl393 a0 hu
    let p5 := of_not_ne (fun hu => cl494 p3 hu p4 a1 a2)
    cl241 p2 p5
  have cl576 : col 36 = 2 → col 9 ≠ 1 → col 19 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl273 hu a0
    let p1 := of_not_ne (fun hu => cl38 hu a1 p0)
    let p2 := fun hu => cl265 p1 hu
    let p3 := fun hu => cl426 a0 hu
    let p4 := of_not_ne (fun hu => cl166 a3 hu p3)
    let p5 := fun hu => cl353 hu p4
    cl78 p2 p5 a2
  have cl577 : col 11 = 2 → col 36 ≠ 2 → col 12 ≠ 0 → col 9 ≠ 1 → col 4 ≠ 0 → col 22 ≠ 1 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl499 a0 a4 hu a6)
    let p1 := fun hu => cl194 p0 hu
    let p2 := of_not_ne (fun hu => cl146 hu p1 a1)
    let p3 := fun hu => cl382 hu p2
    let p4 := fun hu => cl294 a0 hu
    let p5 := of_not_ne (fun hu => cl98 p3 hu p4)
    let p6 := fun hu => cl302 hu p5
    let p7 := of_not_ne (fun hu => cl50 a2 p6 hu)
    let p8 := fun hu => cl481 hu p3 a3 a1
    let p9 := of_not_ne (fun hu => cl492 hu p8 p6 p3 a5)
    cl300 p7 p9
  have cl578 : col 2 ≠ 0 → col 3 = 1 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl327 hu a2
    let p1 := fun hu => cl573 hu a0 a1 a2 a3 a4
    let p2 := fun hu => cl563 hu a1 a2 a3 a4
    let p3 := fun hu => cl429 hu a4
    let p4 := of_not_ne (fun hu => cl154 hu p2 p3)
    let p5 := fun hu => cl555 hu a2 a4
    let p6 := fun hu => cl312 hu a2
    let p7 := fun hu => cl545 hu a4
    let p8 := fun hu => cl432 a2 hu
    let p9 := of_not_ne (fun hu => cl170 hu p7 p8)
    let p10 := of_not_ne (fun hu => cl569 p1 hu a0 p4 p5 p0 p6 a3 p9)
    let p11 := fun hu => cl348 hu a4
    let p12 := of_not_ne (fun hu => cl456 p10 a3 hu p11)
    let p13 := fun hu => cl257 hu p12
    let p14 := fun hu => cl232 hu p4
    let p15 := fun hu => cl503 hu p13 p14 p6
    let p16 := fun hu => cl510 hu p0 a3 p15 p5 a4
    let p17 := fun hu => cl444 hu
    let p18 := fun hu => cl212 a1 hu
    let p19 := of_not_ne (fun hu => cl22 p17 p18 hu)
    let p20 := fun hu => cl240 p19 hu
    let p21 := fun hu => cl210 hu p10
    let p22 := of_not_ne (fun hu => cl10 a0 hu p21)
    let p23 := fun hu => cl203 p22 hu
    let p24 := fun hu => cl351 hu p10
    let p25 := fun hu => cl433 hu p9
    let p26 := fun hu => cl576 hu p23 p24 p25
    let p27 := fun hu => cl575 hu a1 a4
    let p28 := fun hu => cl571 hu p27 p5
    let p29 := fun hu => cl577 hu p26 p28 p23 p14 p5 p3
    let p30 := of_not_ne (fun hu => cl508 p16 p20 hu p13 p29 p14 p5 p6)
    let p31 := of_not_ne (fun hu => cl501 hu p16 p13 p29 p14 p6)
    let p32 := fun hu => cl292 p31 hu
    cl481 p30 p32 p23 p26
  have cl579 : col 36 ≠ 2 → col 11 = 2 → col 30 ≠ 2 → col 12 ≠ 0 → col 4 ≠ 0 → col 22 ≠ 1 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl577 a1 a0 a3 hu a4 a5 a6)
    let p1 := fun hu => cl269 p0 hu
    let p2 := of_not_ne (fun hu => cl122 hu p1 a2)
    let p3 := fun hu => cl379 hu p2
    let p4 := fun hu => cl294 a1 hu
    let p5 := of_not_ne (fun hu => cl98 p3 hu p4)
    let p6 := fun hu => cl302 hu p5
    let p7 := fun hu => cl370 hu p2
    let p8 := of_not_ne (fun hu => cl90 p7 a5 hu)
    let p9 := fun hu => cl300 hu p8
    cl50 a3 p6 p9
  have cl580 : col 3 = 1 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl575 hu a0 a3
    let p1 := fun hu => cl555 hu a1 a3
    let p2 := fun hu => cl571 hu p0 p1
    let p3 := fun hu => cl327 hu a1
    let p4 := of_not_ne (fun hu => cl578 hu a0 a1 a2 a3)
    let p5 := fun hu => cl205 p4 hu
    let p6 := fun hu => cl451 hu
    let p7 := of_not_ne (fun hu => cl102 p5 p6 hu)
    let p8 := fun hu => cl387 p7 hu
    let p9 := of_not_ne (fun hu => cl558 p4 hu a2)
    let p10 := fun hu => cl348 hu a3
    let p11 := of_not_ne (fun hu => cl456 p9 a2 hu p10)
    let p12 := fun hu => cl257 hu p11
    let p13 := fun hu => cl563 hu a0 a1 a2 a3
    let p14 := fun hu => cl429 hu a3
    let p15 := of_not_ne (fun hu => cl154 hu p13 p14)
    let p16 := fun hu => cl232 hu p15
    let p17 := fun hu => cl312 hu a1
    let p18 := of_not_ne (fun hu => cl511 p3 a2 p8 p12 hu p16 p1 p17 a3)
    let p19 := of_not_ne (fun hu => cl579 hu p18 p8 p2 p16 p1 p14)
    let p20 := fun hu => cl351 hu p9
    let p21 := fun hu => cl545 hu a3
    let p22 := fun hu => cl432 a1 hu
    let p23 := of_not_ne (fun hu => cl170 hu p21 p22)
    let p24 := fun hu => cl433 hu p23
    let p25 := of_not_ne (fun hu => cl576 p19 hu p20 p24)
    let p26 := fun hu => cl269 p25 hu
    let p27 := of_not_ne (fun hu => cl122 hu p26 p8)
    let p28 := fun hu => cl379 hu p27
    let p29 := fun hu => cl294 p18 hu
    let p30 := of_not_ne (fun hu => cl98 p28 hu p29)
    let p31 := fun hu => cl302 hu p30
    let p32 := fun hu => cl370 hu p27
    let p33 := of_not_ne (fun hu => cl90 p32 p1 hu)
    let p34 := fun hu => cl300 hu p33
    cl50 p2 p31 p34
  have cl581 : col 30 = 0 → col 12 ≠ 0 → col 24 ≠ 2 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl379 hu a0
    let p1 := of_not_ne (fun hu => cl98 p0 hu a2)
    let p2 := fun hu => cl302 hu p1
    let p3 := fun hu => cl370 hu a0
    let p4 := of_not_ne (fun hu => cl90 p3 a3 hu)
    let p5 := fun hu => cl300 hu p4
    cl50 a1 p2 p5
  have cl582 : col 2 ≠ 0 → col 9 = 1 → col 38 = 0 → col 22 ≠ 1 → col 14 ≠ 2 → col 13 ≠ 2 → col 23 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl400 hu a2
    let p1 := fun hu => cl433 hu a7
    let p2 := of_not_ne (fun hu => cl550 a1 hu p0 a0 a5 p1)
    let p3 := fun hu => cl232 hu a2
    let p4 := of_not_ne (fun hu => cl572 p2 hu p3 a5)
    let p5 := fun hu => cl203 hu a1
    let p6 := of_not_ne (fun hu => cl10 a0 p5 hu)
    let p7 := fun hu => cl210 p6 hu
    let p8 := of_not_ne (fun hu => cl569 hu p7 a0 a2 a3 a4 a5 a6 a7)
    cl570 p4 p8 a0 p3 a3 a4 a5 a7
  have cl583 : col 9 = 1 → col 36 = 2 → col 29 ≠ 2 → col 22 ≠ 1 → col 14 ≠ 2 → col 13 ≠ 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl269 a0 hu
    let p1 := fun hu => cl545 hu a7
    let p2 := fun hu => cl438 hu a7
    let p3 := of_not_ne (fun hu => cl170 hu p1 p2)
    let p4 := fun hu => cl199 hu p3
    let p5 := fun hu => cl195 hu a1
    let p6 := of_not_ne (fun hu => cl6 p4 hu p5)
    let p7 := fun hu => cl197 p6 hu
    let p8 := fun hu => cl429 hu a7
    let p9 := of_not_ne (fun hu => cl154 hu p7 p8)
    let p10 := of_not_ne (fun hu => cl582 hu a0 p9 a3 a4 a5 a6 p3)
    let p11 := fun hu => cl205 p10 hu
    let p12 := fun hu => cl451 hu
    let p13 := of_not_ne (fun hu => cl102 p11 p12 hu)
    let p14 := fun hu => cl387 p13 hu
    let p15 := of_not_ne (fun hu => cl122 hu p0 p14)
    let p16 := of_not_ne (fun hu => cl558 p10 hu a6)
    let p17 := fun hu => cl348 hu a7
    let p18 := of_not_ne (fun hu => cl456 p16 a6 hu p17)
    let p19 := fun hu => cl257 hu p18
    let p20 := fun hu => cl232 hu p9
    let p21 := fun hu => cl503 hu p19 p20 a5
    let p22 := fun hu => cl510 hu a4 a6 p21 a3 a7
    let p23 := fun hu => cl574 hu p22 a2 a3
    let p24 := fun hu => cl384 hu a1
    cl581 p15 p23 p24 a3
  have cl584 : col 36 = 2 → col 29 ≠ 2 → col 22 ≠ 1 → col 14 ≠ 2 → col 13 ≠ 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl583 hu a0 a1 a2 a3 a4 a5 a6
    let p1 := fun hu => cl545 hu a6
    let p2 := fun hu => cl438 hu a6
    let p3 := of_not_ne (fun hu => cl170 hu p1 p2)
    let p4 := fun hu => cl433 hu p3
    let p5 := of_not_ne (fun hu => cl576 a0 p0 hu p4)
    let p6 := of_not_ne (fun hu => cl552 p5 hu a4 p4)
    let p7 := fun hu => cl351 p5 hu
    let p8 := fun hu => cl273 hu a0
    let p9 := of_not_ne (fun hu => cl38 hu p0 p8)
    let p10 := fun hu => cl202 hu p9
    let p11 := fun hu => cl199 hu p3
    let p12 := fun hu => cl195 hu a0
    let p13 := of_not_ne (fun hu => cl6 p11 hu p12)
    let p14 := fun hu => cl197 p13 hu
    let p15 := fun hu => cl429 hu a6
    let p16 := of_not_ne (fun hu => cl154 hu p14 p15)
    let p17 := of_not_ne (fun hu => cl569 hu p7 p10 p16 a2 a3 a4 a5 p3)
    let p18 := fun hu => cl232 hu p16
    let p19 := fun hu => cl570 hu p17 p10 p18 a2 a3 a4 p3
    cl572 p6 p19 p18 a4
  have cl585 : col 7 = 1 → col 38 = 0 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl232 hu a1
    let p1 := fun hu => cl312 hu a2
    let p2 := of_not_ne (fun hu => cl572 a0 hu p0 p1)
    let p3 := fun hu => cl257 a0 hu
    let p4 := fun hu => cl348 hu a4
    let p5 := fun hu => cl456 hu a3 p3 p4
    let p6 := fun hu => cl558 hu p5 a3
    let p7 := fun hu => cl555 hu a2 a4
    let p8 := fun hu => cl327 hu a2
    let p9 := fun hu => cl545 hu a4
    let p10 := fun hu => cl432 a2 hu
    let p11 := of_not_ne (fun hu => cl170 hu p9 p10)
    let p12 := of_not_ne (fun hu => cl569 hu p5 p6 a1 p7 p8 p1 a3 p11)
    cl570 p2 p12 p6 p0 p7 p8 p1 p11
  have cl586 : col 38 = 0 → col 9 ≠ 1 → col 29 ≠ 2 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl327 hu a3
    let p1 := fun hu => cl585 hu a0 a3 a4 a5
    let p2 := fun hu => cl232 hu a0
    let p3 := fun hu => cl312 hu a3
    let p4 := fun hu => cl503 hu p1 p2 p3
    let p5 := fun hu => cl555 hu a3 a5
    let p6 := fun hu => cl510 hu p0 a4 p4 p5 a5
    let p7 := fun hu => cl584 hu a2 p5 p0 p3 a4 a5
    let p8 := fun hu => cl574 hu p6 a2 p5
    let p9 := fun hu => cl156 a0 hu
    let p10 := fun hu => cl577 hu p7 p8 a1 p2 p5 p9
    let p11 := of_not_ne (fun hu => cl508 p6 a2 hu p1 p10 p2 p5 p3)
    let p12 := of_not_ne (fun hu => cl501 hu p6 p1 p10 p2 p3)
    let p13 := fun hu => cl292 p12 hu
    cl481 p11 p13 a1 p7
  have cl587 : col 9 ≠ 1 → col 29 ≠ 2 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl327 hu a2
    let p1 := fun hu => cl586 hu a0 a1 a2 a3 a4
    let p2 := fun hu => cl429 hu a4
    let p3 := of_not_ne (fun hu => cl154 p1 hu p2)
    let p4 := fun hu => cl562 hu p3 a2 a3 a4
    let p5 := fun hu => cl312 hu a2
    let p6 := of_not_ne (fun hu => cl54 p4 hu p5)
    let p7 := fun hu => cl308 p6 hu
    let p8 := fun hu => cl555 hu a2 a4
    let p9 := fun hu => cl510 hu p0 a3 p7 p8 a4
    let p10 := fun hu => cl401 hu p3
    let p11 := fun hu => cl348 hu a4
    let p12 := fun hu => cl456 hu a3 p10 p11
    let p13 := fun hu => cl558 hu p12 a3
    let p14 := fun hu => cl251 hu p6
    let p15 := fun hu => cl545 hu a4
    let p16 := fun hu => cl432 a2 hu
    let p17 := of_not_ne (fun hu => cl170 hu p15 p16)
    let p18 := fun hu => cl433 hu p17
    let p19 := fun hu => cl552 hu p14 p5 p18
    let p20 := fun hu => cl454 hu a0 p13 p19
    let p21 := of_not_ne (fun hu => cl110 hu p20 p12)
    let p22 := fun hu => cl397 p21 hu
    let p23 := fun hu => cl314 p6 hu
    let p24 := of_not_ne (fun hu => cl166 p18 p23 hu)
    let p25 := fun hu => cl197 hu p3
    let p26 := fun hu => cl493 p9 hu a1 p13 p22 p8 p24 p25
    let p27 := fun hu => cl199 hu p17
    let p28 := of_not_ne (fun hu => cl6 p27 p25 hu)
    let p29 := fun hu => cl192 p28 hu
    let p30 := of_not_ne (fun hu => cl501 p26 p9 p14 p29 hu p5)
    let p31 := of_not_ne (fun hu => cl455 p21 hu p10 p19)
    cl223 p30 p31
  have cl588 : col 38 = 1 → col 9 = 1 → col 32 ≠ 0 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl266 a1 hu
    let p1 := fun hu => cl562 hu a0 a3 a4 a5
    let p2 := fun hu => cl312 hu a3
    let p3 := of_not_ne (fun hu => cl54 p1 hu p2)
    let p4 := fun hu => cl251 hu p3
    let p5 := fun hu => cl545 hu a5
    let p6 := fun hu => cl432 a3 hu
    let p7 := of_not_ne (fun hu => cl170 hu p5 p6)
    let p8 := fun hu => cl433 hu p7
    let p9 := fun hu => cl552 hu p4 p2 p8
    let p10 := of_not_ne (fun hu => cl78 hu p0 p9)
    let p11 := fun hu => cl349 p10 hu
    let p12 := fun hu => cl327 hu a3
    let p13 := fun hu => cl308 p3 hu
    let p14 := fun hu => cl555 hu a3 a5
    let p15 := fun hu => cl510 hu p12 a4 p13 p14 a5
    let p16 := fun hu => cl233 hu a0
    let p17 := fun hu => cl451 hu
    let p18 := fun hu => cl401 hu a0
    let p19 := fun hu => cl348 hu a5
    let p20 := fun hu => cl456 hu a4 p18 p19
    let p21 := fun hu => cl558 hu p20 a4
    let p22 := fun hu => cl203 hu a1
    let p23 := of_not_ne (fun hu => cl10 p21 p22 hu)
    let p24 := fun hu => cl207 p23 hu
    let p25 := of_not_ne (fun hu => cl102 hu p17 p24)
    let p26 := fun hu => cl314 p3 hu
    let p27 := of_not_ne (fun hu => cl166 p8 p26 hu)
    let p28 := fun hu => cl197 hu a0
    let p29 := fun hu => cl466 hu p15 p16 p25 p27 p28
    cl110 p11 p29 p20
  have cl589 : col 34 = 1 → col 3 ≠ 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl545 hu a3
    let p1 := fun hu => cl438 hu a3
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl430 hu p2
    let p4 := fun hu => cl419 a0 hu
    let p5 := of_not_ne (fun hu => cl158 p3 p4 hu)
    let p6 := fun hu => cl580 hu p5 a2 a3
    let p7 := of_not_ne (fun hu => cl14 hu p6 a1)
    let p8 := fun hu => cl220 p7 hu
    let p9 := fun hu => cl416 hu a0
    let p10 := of_not_ne (fun hu => cl130 p8 p9 hu)
    let p11 := fun hu => cl405 hu p10
    let p12 := fun hu => cl555 hu p5 a3
    let p13 := fun hu => cl327 hu p5
    let p14 := fun hu => cl312 hu p5
    let p15 := fun hu => cl584 hu p11 p12 p13 p14 a2 a3
    let p16 := of_not_ne (fun hu => cl587 hu p11 p5 a2 a3)
    let p17 := fun hu => cl588 hu p16 p8 p5 a2 a3
    let p18 := fun hu => cl429 hu a3
    let p19 := of_not_ne (fun hu => cl154 hu p17 p18)
    let p20 := fun hu => cl585 hu p19 p5 a2 a3
    let p21 := fun hu => cl232 hu p19
    let p22 := fun hu => cl503 hu p20 p21 p14
    let p23 := fun hu => cl510 hu p13 a2 p22 p12 a3
    let p24 := of_not_ne (fun hu => cl582 hu p16 p19 p12 p13 p14 a2 p2)
    let p25 := fun hu => cl205 p24 hu
    let p26 := fun hu => cl451 hu
    let p27 := of_not_ne (fun hu => cl102 p25 p26 hu)
    let p28 := fun hu => cl387 p27 hu
    let p29 := of_not_ne (fun hu => cl508 p23 p11 p28 p20 hu p21 p12 p14)
    let p30 := fun hu => cl574 hu p23 p11 p12
    cl579 p15 p29 p28 p30 p21 p12 p18
  have cl590 : col 12 = 0 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl555 hu a1 a3
    let p2 := of_not_ne (fun hu => cl571 a0 hu p1)
    let p3 := fun hu => cl249 hu p2
    let p4 := of_not_ne (fun hu => cl26 hu p0 p3)
    let p5 := fun hu => cl109 hu p2
    let p6 := fun hu => cl393 p2 hu
    let p7 := fun hu => cl482 hu p5 p6 a2 a3
    let p8 := fun hu => cl327 hu a1
    let p9 := of_not_ne (fun hu => cl58 hu p7 p8)
    cl241 p4 p9
  have cl591 : col 9 = 1 → col 30 ≠ 0 → col 38 = 0 → col 22 ≠ 1 → col 14 ≠ 2 → col 13 ≠ 2 → col 23 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl582 hu a0 a2 a3 a4 a5 a6 a7)
    let p1 := fun hu => cl205 p0 hu
    let p2 := fun hu => cl451 hu
    let p3 := fun hu => cl269 a0 hu
    let p4 := of_not_ne (fun hu => cl122 a1 p3 hu)
    let p5 := fun hu => cl387 hu p4
    cl102 p1 p2 p5
  have cl592 : col 9 ≠ 1 → col 38 = 0 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl585 hu a1 a2 a3 a4
    let p1 := fun hu => cl232 hu a1
    let p2 := fun hu => cl312 hu a2
    let p3 := fun hu => cl503 hu p0 p1 p2
    let p4 := fun hu => cl545 hu a4
    let p5 := fun hu => cl432 a2 hu
    let p6 := of_not_ne (fun hu => cl170 hu p4 p5)
    let p7 := fun hu => cl433 hu p6
    let p8 := fun hu => cl552 hu p0 p2 p7
    let p9 := fun hu => cl576 hu a0 p8 p7
    let p10 := fun hu => cl590 hu a2 a3 a4
    let p11 := fun hu => cl555 hu a2 a4
    let p12 := fun hu => cl156 a1 hu
    let p13 := fun hu => cl577 hu p9 p10 a0 p1 p11 p12
    let p14 := fun hu => cl538 hu p3 p13 p1
    let p15 := fun hu => cl327 hu a2
    let p16 := fun hu => cl510 hu p15 a3 p3 p11 a4
    let p17 := of_not_ne (fun hu => cl66 p14 hu p16)
    let p18 := of_not_ne (fun hu => cl587 a0 hu a2 a3 a4)
    let p19 := fun hu => cl408 p18 hu
    let p20 := fun hu => cl121 hu p18
    let p21 := fun hu => cl471 hu a3 p19 p20 a4
    let p22 := of_not_ne (fun hu => cl58 hu p21 p15)
    let p23 := fun hu => cl322 p22 hu
    let p24 := of_not_ne (fun hu => cl142 p23 hu p19)
    cl335 p17 p24
  have cl593 : col 38 = 0 → col 39 = 2 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl327 hu a1
    let p1 := of_not_ne (fun hu => cl592 hu a0 a1 a2 a3)
    let p2 := fun hu => cl555 hu a1 a3
    let p3 := fun hu => cl312 hu a1
    let p4 := fun hu => cl545 hu a3
    let p5 := fun hu => cl432 a1 hu
    let p6 := of_not_ne (fun hu => cl170 hu p4 p5)
    let p7 := of_not_ne (fun hu => cl591 p1 hu a0 p2 p0 p3 a2 p6)
    let p8 := fun hu => cl124 p7 hu
    let p9 := fun hu => cl585 hu a0 a1 a2 a3
    let p10 := fun hu => cl232 hu a0
    let p11 := of_not_ne (fun hu => cl511 p0 a2 p8 p9 hu p10 p2 p3 a3)
    let p12 := fun hu => cl590 hu a1 a2 a3
    let p13 := of_not_ne (fun hu => cl581 p7 p12 hu p2)
    cl294 p11 p13
  have cl594 : col 39 = 2 → col 32 ≠ 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl593 hu a0 a2 a3
    let p1 := fun hu => cl429 hu a3
    let p2 := of_not_ne (fun hu => cl154 p0 hu p1)
    let p3 := fun hu => cl588 p2 hu a1 a0 a2 a3
    let p4 := fun hu => cl401 hu p2
    let p5 := fun hu => cl348 hu a3
    let p6 := fun hu => cl456 hu a2 p4 p5
    let p7 := fun hu => cl558 hu p6 a2
    let p8 := fun hu => cl562 hu p2 a0 a2 a3
    let p9 := fun hu => cl312 hu a0
    let p10 := of_not_ne (fun hu => cl54 p8 hu p9)
    let p11 := fun hu => cl251 hu p10
    let p12 := fun hu => cl545 hu a3
    let p13 := fun hu => cl432 a0 hu
    let p14 := of_not_ne (fun hu => cl170 hu p12 p13)
    let p15 := fun hu => cl433 hu p14
    let p16 := fun hu => cl552 hu p11 p9 p15
    let p17 := fun hu => cl454 hu p3 p7 p16
    let p18 := of_not_ne (fun hu => cl110 hu p17 p6)
    let p19 := of_not_ne (fun hu => cl455 p18 hu p4 p16)
    let p20 := fun hu => cl223 hu p19
    let p21 := fun hu => cl233 hu p2
    let p22 := of_not_ne (fun hu => cl587 p3 hu a0 a2 a3)
    let p23 := fun hu => cl408 p22 hu
    let p24 := fun hu => cl121 hu p22
    let p25 := fun hu => cl471 hu a2 p23 p24 a3
    let p26 := fun hu => cl327 hu a0
    let p27 := of_not_ne (fun hu => cl58 hu p25 p26)
    let p28 := fun hu => cl316 p27 hu
    let p29 := fun hu => cl308 p10 hu
    let p30 := of_not_ne (fun hu => cl74 p28 p29 hu)
    let p31 := fun hu => cl231 hu p30
    cl18 p20 p21 p31
  have cl595 : col 19 ≠ 2 → col 9 ≠ 1 → col 7 ≠ 0 → col 2 ≠ 0 → col 27 ≠ 2 → col 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl455 hu a2 a5 a0
    let p1 := fun hu => cl454 hu a1 a3 a0
    cl110 p0 p1 a4
  have cl596 : col 9 ≠ 1 → col 7 ≠ 0 → col 2 ≠ 0 → col 36 ≠ 2 → col 27 ≠ 2 → col 28 ≠ 1 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl595 hu a0 a1 a2 a4 a5)
    let p1 := fun hu => cl267 hu p0
    let p2 := of_not_ne (fun hu => cl38 hu a0 p1)
    let p3 := fun hu => cl271 p2 hu
    let p4 := fun hu => cl354 p0 hu
    let p5 := of_not_ne (fun hu => cl166 a6 hu p4)
    let p6 := fun hu => cl425 hu p5
    cl146 p3 p6 a3
  have cl597 : col 13 = 0 → col 2 ≠ 0 → col 36 ≠ 2 → col 11 ≠ 2 → col 27 ≠ 2 → col 28 ≠ 1 → col 4 ≠ 1 → col 32 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl250 hu a0
    let p1 := fun hu => cl313 a0 hu
    let p2 := of_not_ne (fun hu => cl596 hu p0 a1 a2 a4 a5 p1)
    let p3 := fun hu => cl272 p2 hu
    let p4 := of_not_ne (fun hu => cl146 hu p3 a2)
    let p5 := fun hu => cl382 hu p4
    let p6 := fun hu => cl451 hu
    let p7 := fun hu => cl203 hu p2
    let p8 := of_not_ne (fun hu => cl10 a1 p7 hu)
    let p9 := fun hu => cl207 p8 hu
    let p10 := of_not_ne (fun hu => cl102 hu p6 p9)
    let p11 := fun hu => cl385 p10 hu
    let p12 := fun hu => cl269 p2 hu
    let p13 := of_not_ne (fun hu => cl122 p11 p12 hu)
    let p14 := fun hu => cl381 hu p13
    let p15 := of_not_ne (fun hu => cl98 p5 hu p14)
    let p16 := fun hu => cl293 hu p15
    let p17 := of_not_ne (fun hu => cl46 hu p16 a3)
    let p18 := fun hu => cl289 p17 hu
    let p19 := fun hu => cl307 a0 hu
    let p20 := fun hu => cl226 hu p17
    let p21 := of_not_ne (fun hu => cl18 p20 a6 hu)
    let p22 := fun hu => cl231 p21 hu
    let p23 := of_not_ne (fun hu => cl74 p19 hu p22)
    let p24 := fun hu => cl332 hu p23
    let p25 := of_not_ne (fun hu => cl66 p18 p24 hu)
    let p26 := of_not_ne (fun hu => cl567 p17 hu p14 p24)
    let p27 := fun hu => cl298 p26 hu
    let p28 := fun hu => cl372 hu p13
    let p29 := of_not_ne (fun hu => cl90 p27 hu p28)
    let p30 := of_not_ne (fun hu => cl546 p25 hu p29)
    let p31 := fun hu => cl406 hu p30
    let p32 := of_not_ne (fun hu => cl548 p23 p29 hu a8)
    let p33 := fun hu => cl321 p32 hu
    let p34 := of_not_ne (fun hu => cl130 a7 hu p33)
    let p35 := fun hu => cl404 hu p34
    let p36 := of_not_ne (fun hu => cl118 p31 p35 hu)
    let p37 := fun hu => cl449 hu
    let p38 := fun hu => cl304 p26 hu
    let p39 := fun hu => cl447 hu
    let p40 := fun hu => cl365 hu p29
    let p41 := of_not_ne (fun hu => cl86 p39 p40 hu)
    let p42 := fun hu => cl369 p41 hu
    let p43 := of_not_ne (fun hu => cl106 p38 hu p42)
    let p44 := fun hu => cl395 p43 hu
    let p45 := of_not_ne (fun hu => cl150 p37 p44 hu)
    cl411 p36 p45
  have cl598 : col 12 = 0 → col 26 ≠ 1 → col 22 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl447 hu
    let p1 := fun hu => cl298 a0 hu
    let p2 := of_not_ne (fun hu => cl90 p1 hu a2)
    let p3 := fun hu => cl365 hu p2
    let p4 := fun hu => cl304 a0 hu
    let p5 := of_not_ne (fun hu => cl106 p4 a1 hu)
    let p6 := fun hu => cl369 hu p5
    cl86 p0 p3 p6
  have cl599 : col 29 = 2 → col 11 = 0 → col 12 ≠ 1 → col 24 ≠ 2 → col 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl449 hu
    let p1 := fun hu => cl411 a0 hu
    let p2 := of_not_ne (fun hu => cl150 p0 hu p1)
    let p3 := fun hu => cl395 hu p2
    let p4 := fun hu => cl598 hu p3 a4
    let p5 := of_not_ne (fun hu => cl50 p4 a2 hu)
    let p6 := fun hu => cl306 p5 hu
    let p7 := of_not_ne (fun hu => cl106 hu p3 p6)
    let p8 := fun hu => cl391 p7 hu
    let p9 := of_not_ne (fun hu => cl567 a1 p4 a3 hu)
    let p10 := fun hu => cl335 p9 hu
    let p11 := fun hu => cl408 a0 hu
    cl142 p8 p10 p11
  have cl600 : col 16 = 1 → col 29 ≠ 2 → col 18 ≠ 2 → col 14 ≠ 1 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl335 a0 hu
    let p1 := fun hu => cl332 a0 hu
    let p2 := of_not_ne (fun hu => cl74 hu p1 a2)
    let p3 := fun hu => cl316 hu p2
    let p4 := of_not_ne (fun hu => cl58 p3 a3 hu)
    let p5 := fun hu => cl324 p4 hu
    let p6 := of_not_ne (fun hu => cl142 hu p0 p5)
    let p7 := fun hu => cl406 hu p6
    let p8 := fun hu => cl321 p4 hu
    let p9 := of_not_ne (fun hu => cl130 a4 hu p8)
    let p10 := fun hu => cl404 hu p9
    cl118 p7 p10 a1
  have cl601 : col 30 = 2 → col 24 ≠ 0 → col 18 ≠ 2 → col 11 ≠ 2 → col 14 ≠ 1 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl381 hu a0
    let p1 := of_not_ne (fun hu => cl98 a1 hu p0)
    let p2 := fun hu => cl293 hu p1
    let p3 := of_not_ne (fun hu => cl46 hu p2 a3)
    let p4 := fun hu => cl289 p3 hu
    let p5 := fun hu => cl302 hu p1
    let p6 := fun hu => cl372 hu a0
    let p7 := fun hu => cl599 hu p3 p5 p0 p6
    let p8 := fun hu => cl600 hu p7 a2 a4 a5
    let p9 := of_not_ne (fun hu => cl66 p4 p8 hu)
    let p10 := of_not_ne (fun hu => cl567 p3 hu p0 p8)
    let p11 := of_not_ne (fun hu => cl598 p10 hu p6)
    let p12 := fun hu => cl297 hu p9
    let p13 := of_not_ne (fun hu => cl495 p11 p12 hu)
    let p14 := of_not_ne (fun hu => cl546 p9 hu p13)
    let p15 := fun hu => cl406 hu p14
    let p16 := of_not_ne (fun hu => cl118 p15 hu p7)
    let p17 := fun hu => cl404 p16 hu
    let p18 := fun hu => cl322 hu p14
    let p19 := of_not_ne (fun hu => cl58 p18 a4 hu)
    let p20 := fun hu => cl321 p19 hu
    cl130 a5 p17 p20
  have cl602 : col 2 ≠ 2 → col 9 ≠ 0 → col 19 ≠ 1 → col 2 ≠ 0 → col 27 ≠ 2 → col 32 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl10 a3 hu a0)
    let p1 := fun hu => cl209 p0 hu
    let p2 := of_not_ne (fun hu => cl110 hu p1 a4)
    let p3 := fun hu => cl349 hu p2
    let p4 := fun hu => cl203 p0 hu
    let p5 := of_not_ne (fun hu => cl38 a1 p4 hu)
    let p6 := fun hu => cl267 p5 hu
    cl78 p3 a2 p6
  have cl603 : col 38 = 1 → col 32 ≠ 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl545 hu a3
    let p2 := fun hu => cl438 hu a3
    let p3 := of_not_ne (fun hu => cl170 hu p1 p2)
    let p4 := fun hu => cl433 hu p3
    let p5 := fun hu => cl401 hu a0
    let p6 := fun hu => cl348 hu a3
    let p7 := fun hu => cl456 hu a2 p5 p6
    let p8 := fun hu => cl558 hu p7 a2
    let p9 := fun hu => cl199 hu p3
    let p10 := fun hu => cl197 hu a0
    let p11 := of_not_ne (fun hu => cl6 p9 p10 hu)
    let p12 := fun hu => cl195 p11 hu
    let p13 := fun hu => cl192 p11 hu
    let p14 := fun hu => cl233 hu a0
    let p15 := fun hu => cl597 hu p8 p12 p13 p7 p5 p14 a1 a3
    let p16 := fun hu => cl430 hu p3
    let p17 := fun hu => cl594 hu a1 a2 a3
    let p18 := of_not_ne (fun hu => cl158 p16 hu p17)
    let p19 := fun hu => cl311 hu p18
    let p20 := of_not_ne (fun hu => cl54 p15 p19 hu)
    let p21 := fun hu => cl315 p20 hu
    let p22 := of_not_ne (fun hu => cl166 p4 hu p21)
    let p23 := fun hu => cl425 hu p22
    let p24 := of_not_ne (fun hu => cl146 hu p23 p12)
    let p25 := fun hu => cl271 hu p24
    let p26 := fun hu => cl353 hu p22
    let p27 := of_not_ne (fun hu => cl602 hu p25 p26 p8 p7 a1 a3)
    let p28 := fun hu => cl207 p27 hu
    let p29 := of_not_ne (fun hu => cl102 hu p0 p28)
    let p30 := fun hu => cl385 p29 hu
    let p31 := fun hu => cl204 p27 hu
    let p32 := of_not_ne (fun hu => cl38 p25 hu p31)
    let p33 := fun hu => cl269 p32 hu
    let p34 := fun hu => cl382 hu p24
    let p35 := fun hu => cl309 p20 hu
    let p36 := fun hu => cl326 hu p18
    let p37 := fun hu => cl601 hu p34 p35 p13 p36 a1
    cl122 p30 p33 p37
  have cl604 : col 18 ≠ 2 → col 30 = 2 → col 24 ≠ 0 → col 4 ≠ 0 → col 14 ≠ 1 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl449 hu
    let p1 := of_not_ne (fun hu => cl601 a1 a2 a0 hu a4 a5)
    let p2 := fun hu => cl228 hu p1
    let p3 := of_not_ne (fun hu => cl18 a3 hu p2)
    let p4 := fun hu => cl230 p3 hu
    let p5 := of_not_ne (fun hu => cl74 hu p4 a0)
    let p6 := fun hu => cl331 hu p5
    let p7 := fun hu => cl291 p1 hu
    let p8 := of_not_ne (fun hu => cl66 p6 hu p7)
    let p9 := of_not_ne (fun hu => cl600 p8 hu a0 a4 a5)
    let p10 := fun hu => cl411 p9 hu
    let p11 := of_not_ne (fun hu => cl150 p0 hu p10)
    let p12 := fun hu => cl395 hu p11
    let p13 := fun hu => cl372 hu a1
    let p14 := fun hu => cl598 hu p12 p13
    let p15 := fun hu => cl381 hu a1
    let p16 := of_not_ne (fun hu => cl98 a2 hu p15)
    let p17 := fun hu => cl302 hu p16
    let p18 := of_not_ne (fun hu => cl50 p14 p17 hu)
    let p19 := fun hu => cl445 hu
    let p20 := fun hu => cl316 hu p5
    let p21 := of_not_ne (fun hu => cl58 p20 a4 hu)
    let p22 := fun hu => cl243 hu p21
    let p23 := of_not_ne (fun hu => cl26 hu p19 p22)
    let p24 := fun hu => cl247 p23 hu
    let p25 := of_not_ne (fun hu => cl106 p24 p12 hu)
    cl306 p18 p25
  have cl605 : col 2 ≠ 0 → col 9 = 1 → col 24 ≠ 0 → col 28 ≠ 0 → col 4 ≠ 0 → col 14 ≠ 1 → col 32 ≠ 0 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl203 hu a1
    let p2 := of_not_ne (fun hu => cl10 a0 p1 hu)
    let p3 := fun hu => cl207 p2 hu
    let p4 := of_not_ne (fun hu => cl102 hu p0 p3)
    let p5 := fun hu => cl385 p4 hu
    let p6 := fun hu => cl269 a1 hu
    let p7 := of_not_ne (fun hu => cl122 p5 p6 hu)
    let p8 := of_not_ne (fun hu => cl604 hu p7 a2 a4 a5 a6)
    let p9 := fun hu => cl309 hu p8
    let p10 := of_not_ne (fun hu => cl550 a1 hu a3 a0 p9 a7)
    let p11 := fun hu => cl77 hu p8
    cl572 p10 p11 a4 p9
  have cl606 : col 9 = 1 → col 36 = 0 → col 32 ≠ 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl545 hu a4
    let p1 := fun hu => cl438 hu a4
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl430 hu p2
    let p4 := fun hu => cl594 hu a2 a3 a4
    let p5 := of_not_ne (fun hu => cl158 p3 hu p4)
    let p6 := fun hu => cl326 hu p5
    let p7 := fun hu => cl311 hu p5
    let p8 := fun hu => cl266 a0 hu
    let p9 := fun hu => cl382 hu a1
    let p10 := fun hu => cl603 hu a2 a3 a4
    let p11 := fun hu => cl429 hu a4
    let p12 := of_not_ne (fun hu => cl154 hu p10 p11)
    let p13 := fun hu => cl400 hu p12
    let p14 := fun hu => cl232 hu p12
    let p15 := fun hu => cl424 a1 hu
    let p16 := of_not_ne (fun hu => cl605 hu a0 p9 p13 p14 p6 a2 p15)
    let p17 := of_not_ne (fun hu => cl558 p16 hu a3)
    let p18 := fun hu => cl351 hu p17
    let p19 := of_not_ne (fun hu => cl78 hu p8 p18)
    let p20 := fun hu => cl253 hu p19
    let p21 := fun hu => cl348 hu a4
    let p22 := of_not_ne (fun hu => cl456 p17 a3 hu p21)
    let p23 := fun hu => cl257 hu p22
    let p24 := of_not_ne (fun hu => cl30 p20 p23 hu)
    let p25 := fun hu => cl252 p24 hu
    let p26 := of_not_ne (fun hu => cl54 hu p7 p25)
    let p27 := fun hu => cl307 p26 hu
    let p28 := fun hu => cl503 hu p23 p14 p25
    let p29 := of_not_ne (fun hu => cl74 p27 p28 hu)
    let p30 := fun hu => cl318 hu p29
    let p31 := of_not_ne (fun hu => cl58 hu p6 p30)
    let p32 := fun hu => cl241 hu p31
    let p33 := fun hu => cl445 hu
    let p34 := of_not_ne (fun hu => cl26 p32 p33 hu)
    let p35 := fun hu => cl148 a1 hu
    let p36 := fun hu => cl205 p16 hu
    let p37 := fun hu => cl451 hu
    let p38 := of_not_ne (fun hu => cl102 p36 p37 hu)
    let p39 := fun hu => cl387 p38 hu
    let p40 := fun hu => cl541 hu p39
    let p41 := of_not_ne (fun hu => cl511 p30 a3 p39 p23 hu p14 p40 p25 a4)
    let p42 := of_not_ne (fun hu => cl579 p35 p41 p39 hu p14 p40 p11)
    let p43 := of_not_ne (fun hu => cl571 p42 hu p40)
    cl249 p34 p43
  have cl607 : col 18 = 2 → col 13 ≠ 2 → col 36 = 0 → col 32 ≠ 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl545 hu a5
    let p1 := fun hu => cl438 hu a5
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl430 hu p2
    let p4 := fun hu => cl594 hu a3 a4 a5
    let p5 := of_not_ne (fun hu => cl158 p3 hu p4)
    let p6 := fun hu => cl326 hu p5
    let p7 := fun hu => cl318 hu a0
    let p8 := of_not_ne (fun hu => cl58 hu p6 p7)
    let p9 := fun hu => cl241 hu p8
    let p10 := fun hu => cl445 hu
    let p11 := of_not_ne (fun hu => cl26 p9 p10 hu)
    let p12 := fun hu => cl271 hu a2
    let p13 := fun hu => cl606 hu a2 a3 a4 a5
    let p14 := of_not_ne (fun hu => cl38 p12 p13 hu)
    let p15 := fun hu => cl270 p14 hu
    let p16 := fun hu => cl77 hu a0
    let p17 := fun hu => cl603 hu a3 a4 a5
    let p18 := fun hu => cl429 hu a5
    let p19 := of_not_ne (fun hu => cl154 hu p17 p18)
    let p20 := fun hu => cl232 hu p19
    let p21 := fun hu => cl572 hu p16 p20 a1
    let p22 := fun hu => cl541 hu p15
    let p23 := of_not_ne (fun hu => cl511 p7 a4 p15 p21 hu p20 p22 a1 a5)
    let p24 := fun hu => cl148 a2 hu
    let p25 := of_not_ne (fun hu => cl577 p23 p24 hu p13 p20 p22 p18)
    let p26 := of_not_ne (fun hu => cl571 p25 hu p22)
    cl249 p11 p26
  have cl608 : col 13 ≠ 2 → col 36 = 0 → col 32 ≠ 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl271 hu a1
    let p1 := fun hu => cl606 hu a1 a2 a3 a4
    let p2 := of_not_ne (fun hu => cl38 p0 p1 hu)
    let p3 := fun hu => cl267 p2 hu
    let p4 := fun hu => cl270 p2 hu
    let p5 := fun hu => cl545 hu a4
    let p6 := fun hu => cl438 hu a4
    let p7 := of_not_ne (fun hu => cl170 hu p5 p6)
    let p8 := fun hu => cl430 hu p7
    let p9 := fun hu => cl594 hu a2 a3 a4
    let p10 := of_not_ne (fun hu => cl158 p8 hu p9)
    let p11 := fun hu => cl311 hu p10
    let p12 := of_not_ne (fun hu => cl54 hu p11 a0)
    let p13 := fun hu => cl250 hu p12
    let p14 := fun hu => cl307 p12 hu
    let p15 := fun hu => cl607 hu a0 a1 a2 a3 a4
    let p16 := of_not_ne (fun hu => cl74 p14 hu p15)
    let p17 := fun hu => cl603 hu a2 a3 a4
    let p18 := fun hu => cl429 hu a4
    let p19 := of_not_ne (fun hu => cl154 hu p17 p18)
    let p20 := fun hu => cl232 hu p19
    let p21 := of_not_ne (fun hu => cl503 p16 hu p20 a0)
    let p22 := fun hu => cl257 p21 hu
    let p23 := fun hu => cl348 hu a4
    let p24 := fun hu => cl456 hu a3 p22 p23
    cl557 p3 p4 p13 p24 p22 a3
  have cl609 : col 36 = 0 → col 32 ≠ 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl424 a0 hu
    let p1 := of_not_ne (fun hu => cl608 hu a0 a1 a2 a3)
    let p2 := fun hu => cl315 p1 hu
    let p3 := of_not_ne (fun hu => cl166 p0 hu p2)
    let p4 := fun hu => cl353 hu p3
    let p5 := fun hu => cl271 hu a0
    let p6 := fun hu => cl606 hu a0 a1 a2 a3
    let p7 := of_not_ne (fun hu => cl38 p5 p6 hu)
    let p8 := fun hu => cl267 p7 hu
    let p9 := of_not_ne (fun hu => cl78 hu p4 p8)
    let p10 := fun hu => cl349 p9 hu
    let p11 := fun hu => cl204 hu p7
    let p12 := fun hu => cl515 hu p11 a1 a3
    let p13 := of_not_ne (fun hu => cl110 p10 p12 hu)
    let p14 := fun hu => cl253 hu p9
    let p15 := fun hu => cl252 hu p1
    let p16 := of_not_ne (fun hu => cl30 p14 hu p15)
    let p17 := fun hu => cl257 p16 hu
    let p18 := fun hu => cl348 hu a3
    cl456 p13 a2 p17 p18
  have cl610 : col 7 = 1 → col 13 = 2 → col 32 ≠ 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl257 a0 hu
    let p1 := fun hu => cl348 hu a4
    let p2 := fun hu => cl456 hu a3 p0 p1
    let p3 := fun hu => cl558 hu p2 a3
    let p4 := fun hu => cl603 hu a2 a3 a4
    let p5 := fun hu => cl429 hu a4
    let p6 := of_not_ne (fun hu => cl154 hu p4 p5)
    let p7 := fun hu => cl196 hu p6
    let p8 := fun hu => cl609 hu a2 a3 a4
    let p9 := fun hu => cl545 hu a4
    let p10 := fun hu => cl438 hu a4
    let p11 := of_not_ne (fun hu => cl170 hu p9 p10)
    let p12 := fun hu => cl433 hu p11
    let p13 := fun hu => cl315 a1 hu
    let p14 := of_not_ne (fun hu => cl166 p12 hu p13)
    let p15 := fun hu => cl425 hu p14
    let p16 := of_not_ne (fun hu => cl146 p8 p15 hu)
    let p17 := fun hu => cl195 hu p16
    let p18 := of_not_ne (fun hu => cl6 p7 hu p17)
    let p19 := fun hu => cl191 p18 hu
    let p20 := fun hu => cl232 hu p6
    let p21 := fun hu => cl224 hu a0
    let p22 := of_not_ne (fun hu => cl18 p20 p21 hu)
    let p23 := fun hu => cl228 p22 hu
    let p24 := of_not_ne (fun hu => cl46 hu p19 p23)
    let p25 := fun hu => cl292 p24 hu
    let p26 := fun hu => cl400 hu p6
    let p27 := fun hu => cl430 hu p11
    let p28 := fun hu => cl312 a1 hu
    let p29 := of_not_ne (fun hu => cl158 p27 hu p28)
    let p30 := fun hu => cl326 hu p29
    let p31 := fun hu => cl605 p3 hu p25 p26 p20 p30 a2 p12
    let p32 := fun hu => cl273 hu p16
    let p33 := of_not_ne (fun hu => cl38 hu p31 p32)
    let p34 := fun hu => cl268 p33 hu
    let p35 := fun hu => cl384 hu p16
    let p36 := of_not_ne (fun hu => cl98 p25 hu p35)
    let p37 := fun hu => cl380 p36 hu
    let p38 := fun hu => cl309 a1 hu
    let p39 := fun hu => cl601 hu p25 p38 p23 p30 a2
    cl122 p34 p37 p39
  have cl611 : col 24 = 0 → col 11 ≠ 1 → col 18 ≠ 2 → col 4 ≠ 0 → col 14 ≠ 1 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl292 hu a0
    let p2 := of_not_ne (fun hu => cl46 p1 a1 hu)
    let p3 := fun hu => cl228 hu p2
    let p4 := of_not_ne (fun hu => cl18 a3 hu p3)
    let p5 := fun hu => cl230 p4 hu
    let p6 := of_not_ne (fun hu => cl74 hu p5 a2)
    let p7 := fun hu => cl316 hu p6
    let p8 := of_not_ne (fun hu => cl58 p7 a4 hu)
    let p9 := fun hu => cl243 hu p8
    let p10 := of_not_ne (fun hu => cl26 hu p0 p9)
    let p11 := fun hu => cl247 p10 hu
    let p12 := fun hu => cl301 hu a0
    let p13 := fun hu => cl331 hu p6
    let p14 := fun hu => cl291 p2 hu
    let p15 := of_not_ne (fun hu => cl66 p13 hu p14)
    let p16 := fun hu => cl296 hu p15
    let p17 := of_not_ne (fun hu => cl50 p12 p16 hu)
    let p18 := fun hu => cl306 p17 hu
    let p19 := of_not_ne (fun hu => cl106 p11 hu p18)
    let p20 := fun hu => cl449 hu
    let p21 := of_not_ne (fun hu => cl600 p15 hu a2 a4 a5)
    let p22 := fun hu => cl411 p21 hu
    let p23 := of_not_ne (fun hu => cl150 p20 hu p22)
    cl395 p19 p23
  have cl612 : col 13 = 2 → col 32 ≠ 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl610 hu a0 a1 a2 a3
    let p1 := fun hu => cl252 hu a0
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl253 p2 hu
    let p4 := fun hu => cl545 hu a3
    let p5 := fun hu => cl438 hu a3
    let p6 := of_not_ne (fun hu => cl170 hu p4 p5)
    let p7 := fun hu => cl433 hu p6
    let p8 := fun hu => cl315 a0 hu
    let p9 := of_not_ne (fun hu => cl166 p7 hu p8)
    let p10 := fun hu => cl353 hu p9
    let p11 := of_not_ne (fun hu => cl78 p3 p10 hu)
    let p12 := fun hu => cl351 p11 hu
    let p13 := fun hu => cl558 hu p12 a2
    let p14 := fun hu => cl603 hu a1 a2 a3
    let p15 := fun hu => cl429 hu a3
    let p16 := of_not_ne (fun hu => cl154 hu p14 p15)
    let p17 := fun hu => cl196 hu p16
    let p18 := fun hu => cl609 hu a1 a2 a3
    let p19 := fun hu => cl425 hu p9
    let p20 := of_not_ne (fun hu => cl146 p18 p19 hu)
    let p21 := fun hu => cl195 hu p20
    let p22 := of_not_ne (fun hu => cl6 p17 hu p21)
    let p23 := fun hu => cl191 p22 hu
    let p24 := fun hu => cl309 a0 hu
    let p25 := fun hu => cl223 hu p2
    let p26 := fun hu => cl430 hu p6
    let p27 := fun hu => cl312 a0 hu
    let p28 := of_not_ne (fun hu => cl158 p26 hu p27)
    let p29 := fun hu => cl326 hu p28
    let p30 := fun hu => cl611 hu p23 p24 p25 p29 a1
    let p31 := fun hu => cl256 p2 hu
    let p32 := fun hu => cl605 p13 hu p30 p31 p25 p29 a1 p7
    let p33 := fun hu => cl267 hu p11
    let p34 := of_not_ne (fun hu => cl38 hu p32 p33)
    let p35 := fun hu => cl384 hu p20
    let p36 := of_not_ne (fun hu => cl98 p30 hu p35)
    let p37 := fun hu => cl380 p36 hu
    let p38 := fun hu => cl604 p24 hu p30 p25 p29 a1
    let p39 := of_not_ne (fun hu => cl122 hu p37 p38)
    cl268 p34 p39
  have cl613 : col 18 ≠ 2 → col 32 ≠ 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl545 hu a3
    let p1 := fun hu => cl438 hu a3
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl430 hu p2
    let p4 := fun hu => cl594 hu a1 a2 a3
    let p5 := of_not_ne (fun hu => cl158 p3 hu p4)
    let p6 := fun hu => cl311 hu p5
    let p7 := fun hu => cl612 hu a1 a2 a3
    let p8 := of_not_ne (fun hu => cl54 hu p6 p7)
    let p9 := fun hu => cl307 p8 hu
    let p10 := of_not_ne (fun hu => cl74 p9 hu a0)
    let p11 := fun hu => cl603 hu a1 a2 a3
    let p12 := fun hu => cl429 hu a3
    let p13 := of_not_ne (fun hu => cl154 hu p11 p12)
    let p14 := fun hu => cl232 hu p13
    let p15 := of_not_ne (fun hu => cl503 p10 hu p14 p7)
    let p16 := fun hu => cl257 p15 hu
    let p17 := fun hu => cl348 hu a3
    let p18 := fun hu => cl456 hu a2 p16 p17
    let p19 := fun hu => cl558 hu p18 a2
    let p20 := fun hu => cl196 hu p13
    let p21 := fun hu => cl230 hu p10
    let p22 := of_not_ne (fun hu => cl18 p14 p21 hu)
    let p23 := fun hu => cl228 p22 hu
    let p24 := of_not_ne (fun hu => cl597 p8 p19 hu p23 p18 p16 p21 a1 a3)
    let p25 := fun hu => cl195 hu p24
    let p26 := of_not_ne (fun hu => cl6 p20 hu p25)
    let p27 := fun hu => cl191 p26 hu
    let p28 := fun hu => cl326 hu p5
    let p29 := fun hu => cl611 hu p27 a0 p14 p28 a1
    let p30 := fun hu => cl400 hu p13
    let p31 := fun hu => cl433 hu p2
    let p32 := fun hu => cl605 p19 hu p29 p30 p14 p28 a1 p31
    let p33 := fun hu => cl273 hu p24
    let p34 := of_not_ne (fun hu => cl38 hu p32 p33)
    let p35 := fun hu => cl384 hu p24
    let p36 := of_not_ne (fun hu => cl98 p29 hu p35)
    let p37 := fun hu => cl380 p36 hu
    let p38 := fun hu => cl601 hu p29 a0 p23 p28 a1
    let p39 := of_not_ne (fun hu => cl122 hu p37 p38)
    cl268 p34 p39
  have cl614 : col 24 ≠ 2 → col 24 ≠ 0 → col 26 ≠ 2 → col 19 ≠ 2 → col 36 ≠ 0 → col 28 ≠ 0 → col 4 ≠ 0 → col 14 ≠ 1 → col 32 ≠ 0 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl98 a1 hu a0)
    let p1 := fun hu => cl383 p0 hu
    let p2 := of_not_ne (fun hu => cl146 a4 p1 hu)
    let p3 := of_not_ne (fun hu => cl576 p2 hu a3 a9)
    let p4 := of_not_ne (fun hu => cl605 hu p3 a1 a5 a6 a7 a8 a9)
    let p5 := fun hu => cl205 p4 hu
    let p6 := fun hu => cl451 hu
    let p7 := of_not_ne (fun hu => cl102 p5 p6 hu)
    let p8 := fun hu => cl387 p7 hu
    let p9 := fun hu => cl541 hu p8
    let p10 := fun hu => cl571 hu a2 p9
    let p11 := fun hu => cl581 hu p10 a0 p9
    let p12 := fun hu => cl380 p0 hu
    cl122 p11 p12 p8
  have cl615 : col 24 = 2 → col 32 ≠ 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl613 hu a1 a2 a3)
    let p1 := fun hu => cl318 hu p0
    let p2 := fun hu => cl381 a0 hu
    let p3 := fun hu => cl294 hu a0
    let p4 := fun hu => cl603 hu a1 a2 a3
    let p5 := fun hu => cl429 hu a3
    let p6 := of_not_ne (fun hu => cl154 hu p4 p5)
    let p7 := fun hu => cl232 hu p6
    let p8 := fun hu => cl541 hu p2
    let p9 := fun hu => cl612 hu a1 a2 a3
    let p10 := of_not_ne (fun hu => cl511 p1 a2 p2 hu p3 p7 p8 p9 a3)
    let p11 := fun hu => cl77 hu p0
    cl572 p10 p11 p7 p9
  have cl616 : col 32 ≠ 0 → col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl609 hu a0 a1 a2
    let p1 := fun hu => cl615 hu a0 a1 a2
    let p2 := fun hu => cl545 hu a2
    let p3 := fun hu => cl438 hu a2
    let p4 := of_not_ne (fun hu => cl170 hu p2 p3)
    let p5 := fun hu => cl430 hu p4
    let p6 := fun hu => cl594 hu a0 a1 a2
    let p7 := of_not_ne (fun hu => cl158 p5 hu p6)
    let p8 := fun hu => cl326 hu p7
    let p9 := of_not_ne (fun hu => cl613 hu a0 a1 a2)
    let p10 := fun hu => cl318 hu p9
    let p11 := of_not_ne (fun hu => cl58 hu p8 p10)
    let p12 := fun hu => cl241 hu p11
    let p13 := fun hu => cl445 hu
    let p14 := of_not_ne (fun hu => cl26 p12 p13 hu)
    let p15 := fun hu => cl249 p14 hu
    let p16 := fun hu => cl77 hu p9
    let p17 := fun hu => cl603 hu a0 a1 a2
    let p18 := fun hu => cl429 hu a2
    let p19 := of_not_ne (fun hu => cl154 hu p17 p18)
    let p20 := fun hu => cl232 hu p19
    let p21 := fun hu => cl612 hu a0 a1 a2
    let p22 := fun hu => cl572 hu p16 p20 p21
    let p23 := fun hu => cl433 hu p4
    let p24 := fun hu => cl552 hu p22 p21 p23
    let p25 := fun hu => cl400 hu p19
    let p26 := of_not_ne (fun hu => cl614 p1 hu p15 p24 p0 p25 p20 p8 a0 p23)
    let p27 := fun hu => cl292 hu p26
    let p28 := fun hu => cl333 hu p9
    let p29 := of_not_ne (fun hu => cl501 p27 p28 p22 hu p20 p21)
    let p30 := of_not_ne (fun hu => cl499 p29 p20 hu p18)
    let p31 := fun hu => cl194 p30 hu
    let p32 := of_not_ne (fun hu => cl146 p0 p31 hu)
    let p33 := of_not_ne (fun hu => cl576 p32 hu p24 p23)
    let p34 := of_not_ne (fun hu => cl550 p33 p22 p25 hu p21 p23)
    let p35 := fun hu => cl205 p34 hu
    let p36 := fun hu => cl451 hu
    let p37 := fun hu => cl379 p26 hu
    let p38 := of_not_ne (fun hu => cl591 p33 p37 p19 hu p10 p21 a1 p4)
    let p39 := of_not_ne (fun hu => cl541 p38 hu)
    let p40 := fun hu => cl387 hu p39
    cl102 p35 p36 p40
  have cl617 : col 23 ≠ 0 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl616 hu a0 a1)
    let p1 := fun hu => cl415 p0 hu
    let p2 := fun hu => cl423 hu a1
    let p3 := of_not_ne (fun hu => cl138 p1 hu p2)
    let p4 := fun hu => cl413 hu p3
    let p5 := fun hu => cl348 hu a1
    let p6 := fun hu => cl544 hu p4 a0 p5
    cl589 p3 p6 a0 a1
  have cl618 : col 4 ≠ 0 → col 43 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl617 hu a1)
    let p1 := of_not_ne (fun hu => cl516 p0 hu a1)
    let p2 := fun hu => cl319 hu p1
    let p3 := fun hu => cl545 hu a1
    let p4 := fun hu => cl438 hu a1
    let p5 := of_not_ne (fun hu => cl170 hu p3 p4)
    let p6 := fun hu => cl430 hu p5
    let p7 := fun hu => cl415 p1 hu
    let p8 := fun hu => cl423 hu a1
    let p9 := of_not_ne (fun hu => cl138 p7 hu p8)
    let p10 := fun hu => cl419 p9 hu
    let p11 := of_not_ne (fun hu => cl158 p6 p10 hu)
    let p12 := fun hu => cl327 hu p11
    let p13 := of_not_ne (fun hu => cl58 p2 hu p12)
    let p14 := fun hu => cl317 p13 hu
    let p15 := fun hu => cl312 hu p11
    let p16 := fun hu => cl572 hu p14 a0 p15
    let p17 := fun hu => cl429 hu a1
    let p18 := fun hu => cl484 hu a0 p16 p17
    let p19 := fun hu => cl337 hu p0
    let p20 := fun hu => cl348 hu a1
    let p21 := of_not_ne (fun hu => cl70 p19 hu p20)
    let p22 := fun hu => cl341 p21 hu
    let p23 := fun hu => cl376 p0 hu
    let p24 := fun hu => cl433 hu p5
    let p25 := fun hu => cl566 p16 hu p23 p15 p24
    cl114 p18 p22 p25
  have cl619 : col 43 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl617 hu a0)
    let p1 := of_not_ne (fun hu => cl459 p0 hu a0)
    let p2 := of_not_ne (fun hu => cl516 p0 hu a0)
    let p3 := fun hu => cl319 hu p2
    let p4 := fun hu => cl545 hu a0
    let p5 := fun hu => cl438 hu a0
    let p6 := of_not_ne (fun hu => cl170 hu p4 p5)
    let p7 := fun hu => cl430 hu p6
    let p8 := fun hu => cl415 p2 hu
    let p9 := fun hu => cl423 hu a0
    let p10 := of_not_ne (fun hu => cl138 p8 hu p9)
    let p11 := fun hu => cl419 p10 hu
    let p12 := of_not_ne (fun hu => cl158 p7 p11 hu)
    let p13 := fun hu => cl327 hu p12
    let p14 := of_not_ne (fun hu => cl58 p3 hu p13)
    let p15 := fun hu => cl323 p14 hu
    let p16 := of_not_ne (fun hu => cl618 hu a0)
    let p17 := fun hu => cl226 p16 hu
    let p18 := fun hu => cl199 hu p6
    let p19 := fun hu => cl232 p16 hu
    let p20 := fun hu => cl429 hu a0
    let p21 := of_not_ne (fun hu => cl154 p19 hu p20)
    let p22 := fun hu => cl197 hu p21
    let p23 := of_not_ne (fun hu => cl6 p18 p22 hu)
    let p24 := fun hu => cl195 p23 hu
    let p25 := of_not_ne (fun hu => cl518 p1 hu p15 p17 p24 p22)
    let p26 := fun hu => cl229 p16 hu
    let p27 := fun hu => cl317 p14 hu
    let p28 := of_not_ne (fun hu => cl74 p26 p27 hu)
    cl333 p25 p28
  have cl620 : col 41 = 1 → col 42 ≠ 0 → col 39 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl314 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a3)
    let p2 := fun hu => cl310 p1 hu
    let p3 := fun hu => cl434 a0 hu
    let p4 := of_not_ne (fun hu => cl170 a1 p3 hu)
    let p5 := fun hu => cl432 hu p4
    cl158 p2 a2 p5
  have cl621 : col 42 ≠ 0 → col 29 = 2 → col 14 = 1 → col 16 ≠ 2 → col 41 ≠ 0 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl323 a2 hu
    let p1 := fun hu => cl326 a2 hu
    let p2 := fun hu => cl620 hu a0 p1 a6
    let p3 := of_not_ne (fun hu => cl166 a4 p2 hu)
    let p4 := fun hu => cl426 hu p3
    let p5 := of_not_ne (fun hu => cl518 a1 a3 p0 a5 p4 hu)
    let p6 := fun hu => cl435 p3 hu
    let p7 := of_not_ne (fun hu => cl170 a0 hu p6)
    cl200 p5 p7
  have cl622 : col 42 = 0 → col 39 ≠ 1 → col 34 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl436 a0 hu
    let p1 := fun hu => cl619 hu
    let p2 := of_not_ne (fun hu => cl174 p0 hu p1)
    let p3 := fun hu => cl422 hu p2
    let p4 := fun hu => cl430 hu a0
    let p5 := of_not_ne (fun hu => cl158 p4 a1 hu)
    let p6 := fun hu => cl420 hu p5
    cl138 a2 p3 p6
  have cl623 : col 20 = 1 → col 23 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl356 a0 hu
    let p1 := of_not_ne (fun hu => cl94 hu p0 a1)
    let p2 := fun hu => cl184 hu p1
    let p3 := fun hu => cl443 hu
    let p4 := fun hu => cl448 hu
    let p5 := fun hu => cl362 a0 hu
    let p6 := of_not_ne (fun hu => cl134 p4 p5 hu)
    let p7 := fun hu => cl189 hu p6
    cl2 p2 p3 p7
  have cl624 : col 42 ≠ 0 → col 14 = 1 → col 20 = 2 → col 16 ≠ 2 → col 41 ≠ 0 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl444 hu
    let p1 := fun hu => cl320 a1 hu
    let p2 := fun hu => cl326 a1 hu
    let p3 := fun hu => cl620 hu a0 p2 a6
    let p4 := of_not_ne (fun hu => cl166 a4 p3 hu)
    let p5 := fun hu => cl435 p4 hu
    let p6 := of_not_ne (fun hu => cl170 a0 hu p5)
    let p7 := fun hu => cl437 p6 hu
    let p8 := fun hu => cl619 hu
    let p9 := of_not_ne (fun hu => cl174 hu p7 p8)
    let p10 := fun hu => cl421 hu p9
    let p11 := fun hu => cl621 a0 hu a1 a3 a4 a5 a6
    let p12 := fun hu => cl458 hu a2 p11
    let p13 := of_not_ne (fun hu => cl138 p10 p12 hu)
    let p14 := fun hu => cl417 hu p13
    let p15 := of_not_ne (fun hu => cl130 hu p1 p14)
    let p16 := fun hu => cl403 hu p15
    let p17 := of_not_ne (fun hu => cl118 p16 hu p11)
    let p18 := fun hu => cl239 hu p17
    let p19 := fun hu => cl220 hu p15
    let p20 := fun hu => cl446 hu
    let p21 := fun hu => cl264 hu a2
    let p22 := of_not_ne (fun hu => cl34 p20 hu p21)
    let p23 := fun hu => cl215 hu p22
    let p24 := of_not_ne (fun hu => cl14 p19 p23 hu)
    let p25 := fun hu => cl213 p24 hu
    cl22 p0 p18 p25
  have cl625 : col 30 ≠ 2 → col 30 ≠ 1 → col 24 ≠ 2 → col 29 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl122 hu a1 a0)
    let p1 := fun hu => cl541 hu a0
    let p2 := fun hu => cl574 hu a4 a3 p1
    cl581 p0 p2 a2 p1
  have cl626 : col 36 ≠ 2 → col 24 ≠ 2 → col 29 ≠ 2 → col 36 ≠ 1 → col 16 ≠ 2 → col 28 ≠ 0 → col 41 ≠ 0 → col 7 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl146 hu a3 a0)
    let p1 := fun hu => cl382 hu p0
    let p2 := of_not_ne (fun hu => cl98 p1 hu a1)
    let p3 := fun hu => cl380 p2 hu
    let p4 := of_not_ne (fun hu => cl625 hu p3 a1 a2 a4)
    let p5 := of_not_ne (fun hu => cl481 p4 p1 hu a0)
    let p6 := of_not_ne (fun hu => cl550 p5 a7 a5 hu a8 a6)
    let p7 := fun hu => cl451 hu
    let p8 := fun hu => cl387 hu p4
    let p9 := of_not_ne (fun hu => cl102 hu p7 p8)
    cl205 p6 p9
  have cl627 : col 14 = 1 → col 20 = 2 → col 16 ≠ 2 → col 1 ≠ 2 → col 28 ≠ 0 → col 41 ≠ 0 → col 19 ≠ 2 → col 7 ≠ 1 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl624 hu a0 a1 a2 a5 a8 a9)
    let p1 := fun hu => cl199 hu p0
    let p2 := of_not_ne (fun hu => cl6 p1 hu a3)
    let p3 := fun hu => cl191 p2 hu
    let p4 := of_not_ne (fun hu => cl46 a8 p3 hu)
    let p5 := fun hu => cl294 p4 hu
    let p6 := fun hu => cl326 a0 hu
    let p7 := of_not_ne (fun hu => cl622 p0 p6 hu)
    let p8 := fun hu => cl415 hu p7
    let p9 := fun hu => cl320 a0 hu
    let p10 := of_not_ne (fun hu => cl130 p8 p9 hu)
    let p11 := fun hu => cl405 hu p10
    let p12 := fun hu => cl194 p2 hu
    let p13 := of_not_ne (fun hu => cl626 hu p5 p11 p12 a2 a4 a5 a7 a9)
    let p14 := of_not_ne (fun hu => cl576 p13 hu a6 a5)
    let p15 := of_not_ne (fun hu => cl550 p14 a7 a4 hu a9 a5)
    let p16 := fun hu => cl205 p15 hu
    let p17 := fun hu => cl451 hu
    let p18 := fun hu => cl269 p14 hu
    let p19 := of_not_ne (fun hu => cl625 hu p18 p5 p11 a2)
    let p20 := fun hu => cl387 hu p19
    cl102 p16 p17 p20
  have cl628 : col 36 = 1 → col 42 ≠ 1 → col 1 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl194 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu p0 a2)
    let p2 := fun hu => cl199 p1 hu
    let p3 := fun hu => cl425 a0 hu
    let p4 := of_not_ne (fun hu => cl166 a3 p3 hu)
    let p5 := fun hu => cl435 p4 hu
    cl170 p2 a1 p5
  have cl629 : col 24 ≠ 2 → col 36 ≠ 1 → col 29 ≠ 2 → col 16 ≠ 2 → col 28 ≠ 0 → col 41 ≠ 0 → col 19 ≠ 2 → col 7 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl626 hu a0 a2 a1 a3 a4 a5 a7 a8)
    let p1 := of_not_ne (fun hu => cl576 p0 hu a6 a5)
    let p2 := of_not_ne (fun hu => cl550 p1 a7 a4 hu a8 a5)
    let p3 := fun hu => cl205 p2 hu
    let p4 := fun hu => cl451 hu
    let p5 := fun hu => cl269 p1 hu
    let p6 := of_not_ne (fun hu => cl625 hu p5 a0 a2 a3)
    let p7 := fun hu => cl387 hu p6
    cl102 p3 p4 p7
  have cl630 : col 36 ≠ 1 → col 29 ≠ 2 → col 16 ≠ 2 → col 1 ≠ 2 → col 28 ≠ 0 → col 41 ≠ 0 → col 19 ≠ 2 → col 7 ≠ 1 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl629 hu a0 a1 a2 a4 a5 a6 a7 a9)
    let p1 := fun hu => cl384 p0 hu
    let p2 := of_not_ne (fun hu => cl146 hu a0 p1)
    let p3 := fun hu => cl193 hu p2
    let p4 := fun hu => cl294 hu p0
    let p5 := of_not_ne (fun hu => cl46 a8 hu p4)
    let p6 := fun hu => cl191 hu p5
    cl6 p3 p6 a3
  have cl631 : col 29 ≠ 2 → col 39 ≠ 0 → col 20 = 2 → col 16 ≠ 2 → col 1 ≠ 2 → col 28 ≠ 0 → col 41 ≠ 0 → col 19 ≠ 2 → col 7 ≠ 1 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl630 hu a0 a3 a4 a5 a6 a7 a8 a9 a10)
    let p1 := of_not_ne (fun hu => cl628 p0 hu a4 a6)
    let p2 := fun hu => cl437 p1 hu
    let p3 := fun hu => cl619 hu
    let p4 := of_not_ne (fun hu => cl174 hu p2 p3)
    let p5 := fun hu => cl421 hu p4
    let p6 := fun hu => cl458 hu a2 a0
    let p7 := fun hu => cl431 hu p1
    let p8 := of_not_ne (fun hu => cl158 a1 p7 hu)
    let p9 := fun hu => cl420 hu p8
    cl138 p5 p6 p9
  have cl632 : col 42 = 1 → col 34 ≠ 1 → col 39 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl437 a0 hu
    let p1 := fun hu => cl545 a0 hu
    let p2 := of_not_ne (fun hu => cl174 hu p0 p1)
    let p3 := fun hu => cl421 hu p2
    let p4 := fun hu => cl431 hu a0
    let p5 := of_not_ne (fun hu => cl158 a2 p4 hu)
    let p6 := fun hu => cl420 hu p5
    cl138 p3 a1 p6
  have cl633 : col 24 = 2 → col 36 ≠ 1 → col 1 ≠ 2 → col 11 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl384 a0 hu
    let p1 := of_not_ne (fun hu => cl146 hu a1 p0)
    let p2 := fun hu => cl193 hu p1
    let p3 := fun hu => cl294 hu a0
    let p4 := of_not_ne (fun hu => cl46 a3 hu p3)
    let p5 := fun hu => cl191 hu p4
    cl6 p2 p5 a2
  have cl634 : col 30 ≠ 2 → col 22 ≠ 2 → col 12 ≠ 1 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl492 a1 a0 a2 a3 hu)
    cl541 p0 a0
  have cl635 : col 36 ≠ 2 → col 24 ≠ 2 → col 36 ≠ 1 → col 12 ≠ 0 → col 28 ≠ 0 → col 41 ≠ 0 → col 7 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl146 hu a2 a0)
    let p1 := fun hu => cl382 hu p0
    let p2 := of_not_ne (fun hu => cl98 p1 hu a1)
    let p3 := fun hu => cl302 hu p2
    let p4 := of_not_ne (fun hu => cl50 a3 p3 hu)
    let p5 := fun hu => cl300 p4 hu
    let p6 := of_not_ne (fun hu => cl634 hu p5 p3 p1)
    let p7 := of_not_ne (fun hu => cl481 p6 p1 hu a0)
    let p8 := of_not_ne (fun hu => cl550 p7 a6 a4 hu a7 a5)
    let p9 := fun hu => cl451 hu
    let p10 := fun hu => cl387 hu p6
    let p11 := of_not_ne (fun hu => cl102 hu p9 p10)
    cl205 p8 p11
  have cl636 : col 20 = 2 → col 18 = 2 → col 1 ≠ 2 → col 28 ≠ 0 → col 41 ≠ 0 → col 19 ≠ 2 → col 7 ≠ 1 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl333 hu a1
    let p1 := fun hu => cl627 hu a0 p0 a2 a3 a4 a5 a6 a7 a8
    let p2 := fun hu => cl318 hu a1
    let p3 := of_not_ne (fun hu => cl58 hu p1 p2)
    let p4 := fun hu => cl322 p3 hu
    let p5 := fun hu => cl325 p3 hu
    let p6 := of_not_ne (fun hu => cl631 hu p5 a0 p0 a2 a3 a4 a5 a6 a7 a8)
    let p7 := fun hu => cl408 p6 hu
    let p8 := of_not_ne (fun hu => cl142 p4 hu p7)
    let p9 := fun hu => cl335 hu p8
    let p10 := of_not_ne (fun hu => cl66 hu p9 p0)
    let p11 := fun hu => cl295 hu p10
    let p12 := fun hu => cl319 p3 hu
    let p13 := fun hu => cl405 p6 hu
    let p14 := of_not_ne (fun hu => cl130 p12 hu p13)
    let p15 := fun hu => cl416 p14 hu
    let p16 := fun hu => cl632 hu p15 p5
    let p17 := fun hu => cl628 hu p16 a2 a4
    let p18 := fun hu => cl633 hu p17 a2 a7
    let p19 := of_not_ne (fun hu => cl635 hu p18 p17 p11 a3 a4 a6 a8)
    let p20 := of_not_ne (fun hu => cl576 p19 hu a5 a4)
    let p21 := of_not_ne (fun hu => cl550 p20 a6 a3 hu a8 a4)
    let p22 := fun hu => cl205 p21 hu
    let p23 := fun hu => cl451 hu
    let p24 := of_not_ne (fun hu => cl102 p22 p23 hu)
    let p25 := fun hu => cl387 p24 hu
    let p26 := fun hu => cl541 hu p25
    let p27 := fun hu => cl581 hu p11 p18 p26
    let p28 := fun hu => cl269 p20 hu
    cl122 p27 p28 p25
  have cl637 : col 14 = 1 → col 29 = 2 → col 16 ≠ 2 → col 41 ≠ 0 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl320 a0 hu
    let p1 := fun hu => cl405 a1 hu
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := of_not_ne (fun hu => cl621 hu a1 a0 a2 a3 a4 a5)
    let p4 := fun hu => cl326 a0 hu
    let p5 := of_not_ne (fun hu => cl622 p3 p4 hu)
    cl415 p2 p5
  have cl638 : col 36 ≠ 1 → col 30 ≠ 2 → col 18 = 2 → col 1 ≠ 2 → col 28 ≠ 0 → col 41 ≠ 0 → col 19 ≠ 2 → col 7 ≠ 1 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl633 hu a0 a3 a8
    let p1 := fun hu => cl333 hu a2
    let p2 := of_not_ne (fun hu => cl630 a0 hu p1 a3 a4 a5 a6 a7 a8 a9)
    let p3 := fun hu => cl637 hu p2 p1 a5 a8 a9
    let p4 := fun hu => cl318 hu a2
    let p5 := of_not_ne (fun hu => cl58 hu p3 p4)
    let p6 := fun hu => cl241 hu p5
    let p7 := fun hu => cl445 hu
    let p8 := of_not_ne (fun hu => cl26 p6 p7 hu)
    let p9 := fun hu => cl249 p8 hu
    let p10 := fun hu => cl541 hu a1
    let p11 := fun hu => cl571 hu p9 p10
    let p12 := of_not_ne (fun hu => cl635 hu p0 a0 p11 a4 a5 a7 a9)
    let p13 := fun hu => cl581 hu p11 p0 p10
    let p14 := of_not_ne (fun hu => cl122 p13 hu a1)
    let p15 := fun hu => cl269 hu p14
    cl576 p12 p15 a6 a5
  have cl639 : col 42 = 1 → col 31 ≠ 0 → col 18 = 2 → col 17 ≠ 1 → col 41 ≠ 0 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl444 hu
    let p1 := fun hu => cl437 a0 hu
    let p2 := fun hu => cl545 a0 hu
    let p3 := of_not_ne (fun hu => cl174 hu p1 p2)
    let p4 := fun hu => cl346 hu p3
    let p5 := of_not_ne (fun hu => cl70 p4 a3 hu)
    let p6 := fun hu => cl345 p5 hu
    let p7 := of_not_ne (fun hu => cl126 a1 hu p6)
    let p8 := fun hu => cl413 p7 hu
    let p9 := of_not_ne (fun hu => cl632 a0 p8 hu)
    let p10 := fun hu => cl325 hu p9
    let p11 := fun hu => cl318 hu a2
    let p12 := of_not_ne (fun hu => cl58 p10 hu p11)
    let p13 := fun hu => cl320 p12 hu
    let p14 := fun hu => cl421 hu p3
    let p15 := of_not_ne (fun hu => cl138 p14 p8 hu)
    let p16 := fun hu => cl417 hu p15
    let p17 := of_not_ne (fun hu => cl130 hu p13 p16)
    let p18 := fun hu => cl403 hu p17
    let p19 := fun hu => cl333 hu a2
    let p20 := fun hu => cl323 p12 hu
    let p21 := fun hu => cl434 hu a0
    let p22 := of_not_ne (fun hu => cl166 a4 p21 hu)
    let p23 := fun hu => cl426 hu p22
    let p24 := fun hu => cl200 hu a0
    let p25 := fun hu => cl518 hu p19 p20 a5 p23 p24
    let p26 := of_not_ne (fun hu => cl118 p18 hu p25)
    let p27 := fun hu => cl239 hu p26
    let p28 := fun hu => cl220 hu p17
    let p29 := fun hu => cl218 hu p7
    let p30 := of_not_ne (fun hu => cl14 p28 p29 hu)
    let p31 := fun hu => cl213 p30 hu
    cl22 p0 p27 p31
  have cl640 : col 36 ≠ 1 → col 18 = 2 → col 1 ≠ 2 → col 28 ≠ 0 → col 41 ≠ 0 → col 19 ≠ 2 → col 7 ≠ 1 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl451 hu
    let p1 := of_not_ne (fun hu => cl638 a0 hu a1 a2 a3 a4 a5 a6 a7 a8)
    let p2 := fun hu => cl387 hu p1
    let p3 := of_not_ne (fun hu => cl102 hu p0 p2)
    let p4 := fun hu => cl205 hu p3
    let p5 := fun hu => cl550 hu a6 a3 p4 a8 a4
    let p6 := fun hu => cl576 hu p5 a5 a4
    let p7 := fun hu => cl633 hu a0 a2 a7
    let p8 := fun hu => cl333 hu a1
    let p9 := of_not_ne (fun hu => cl630 a0 hu p8 a2 a3 a4 a5 a6 a7 a8)
    let p10 := fun hu => cl637 hu p9 p8 a4 a7 a8
    let p11 := fun hu => cl318 hu a1
    let p12 := of_not_ne (fun hu => cl58 hu p10 p11)
    let p13 := fun hu => cl322 p12 hu
    let p14 := fun hu => cl408 p9 hu
    let p15 := of_not_ne (fun hu => cl142 p13 hu p14)
    let p16 := fun hu => cl392 hu p15
    let p17 := fun hu => cl372 hu p1
    let p18 := fun hu => cl598 hu p16 p17
    cl635 p6 p7 a0 p18 a3 a4 a6 a8
  have cl641 : col 18 = 2 → col 1 ≠ 2 → col 17 ≠ 1 → col 28 ≠ 0 → col 41 ≠ 0 → col 19 ≠ 2 → col 7 ≠ 1 → col 11 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl640 hu a0 a1 a3 a4 a5 a6 a7 a8)
    let p1 := of_not_ne (fun hu => cl628 p0 hu a1 a4)
    let p2 := of_not_ne (fun hu => cl639 p1 hu a0 a2 a4 a7 a8)
    let p3 := fun hu => cl358 hu p2
    let p4 := fun hu => cl636 hu a0 a1 a3 a4 a5 a6 a7 a8
    let p5 := of_not_ne (fun hu => cl82 p3 hu p4)
    let p6 := fun hu => cl343 hu p2
    let p7 := of_not_ne (fun hu => cl70 p6 a2 hu)
    let p8 := fun hu => cl339 p7 hu
    cl623 p5 p8
  have cl642 : col 42 = 1 → col 39 ≠ 0 → col 14 ≠ 1 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl632 a0 hu a1)
    let p1 := fun hu => cl413 hu p0
    let p2 := fun hu => cl437 a0 hu
    let p3 := fun hu => cl545 a0 hu
    let p4 := of_not_ne (fun hu => cl174 hu p2 p3)
    let p5 := fun hu => cl346 hu p4
    let p6 := of_not_ne (fun hu => cl70 p5 a3 hu)
    let p7 := fun hu => cl345 p6 hu
    let p8 := of_not_ne (fun hu => cl126 hu p1 p7)
    let p9 := fun hu => cl358 hu p8
    let p10 := fun hu => cl339 p6 hu
    let p11 := fun hu => cl623 hu p10
    let p12 := fun hu => cl431 hu a0
    let p13 := of_not_ne (fun hu => cl158 a1 p12 hu)
    let p14 := fun hu => cl327 hu p13
    let p15 := of_not_ne (fun hu => cl58 hu a2 p14)
    let p16 := fun hu => cl319 p15 hu
    let p17 := fun hu => cl416 hu p0
    let p18 := of_not_ne (fun hu => cl130 p16 p17 hu)
    let p19 := fun hu => cl405 hu p18
    let p20 := fun hu => cl458 p0 hu p19
    cl82 p9 p11 p20
  have cl643 : col 11 = 1 → col 24 ≠ 2 → col 36 ≠ 1 → col 1 ≠ 2 → col 28 ≠ 0 → col 41 ≠ 0 → col 19 ≠ 2 → col 7 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl293 a0 hu
    let p1 := of_not_ne (fun hu => cl98 hu p0 a1)
    let p2 := fun hu => cl301 hu p1
    let p3 := of_not_ne (fun hu => cl635 hu a1 a2 p2 a4 a5 a7 a8)
    let p4 := of_not_ne (fun hu => cl576 p3 hu a6 a5)
    let p5 := of_not_ne (fun hu => cl550 p4 a7 a4 hu a8 a5)
    let p6 := fun hu => cl205 p5 hu
    let p7 := fun hu => cl451 hu
    let p8 := fun hu => cl379 p1 hu
    let p9 := fun hu => cl269 p4 hu
    let p10 := of_not_ne (fun hu => cl122 p8 p9 hu)
    let p11 := fun hu => cl387 hu p10
    cl102 p6 p7 p11
  have cl644 : col 28 ≠ 0 → col 41 ≠ 0 → col 7 ≠ 1 → col 4 = 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl229 a3 hu
    let p1 := fun hu => cl232 a3 hu
    let p2 := fun hu => cl223 a3 hu
    let p3 := of_not_ne (fun hu => cl30 p2 a2 hu)
    let p4 := fun hu => cl258 p3 hu
    let p5 := of_not_ne (fun hu => cl114 a0 hu p4)
    let p6 := fun hu => cl401 p5 hu
    let p7 := of_not_ne (fun hu => cl154 p1 p6 hu)
    let p8 := fun hu => cl198 hu p7
    let p9 := fun hu => cl341 hu p5
    let p10 := fun hu => cl552 hu a2 a4 a1
    let p11 := fun hu => cl226 a3 hu
    let p12 := fun hu => cl641 hu p8 p9 a0 a1 p10 a2 p11 a4
    let p13 := of_not_ne (fun hu => cl74 p0 hu p12)
    let p14 := fun hu => cl332 hu p13
    let p15 := fun hu => cl308 hu p13
    let p16 := of_not_ne (fun hu => cl54 hu p15 a4)
    let p17 := fun hu => cl310 p16 hu
    let p18 := fun hu => cl317 hu p13
    let p19 := fun hu => cl642 hu p17 p18 p9
    let p20 := fun hu => cl628 hu p19 p8 a1
    let p21 := fun hu => cl633 hu p20 p8 p11
    let p22 := fun hu => cl643 hu p21 p20 p8 a0 a1 p10 a2 a4
    let p23 := of_not_ne (fun hu => cl46 p11 p22 hu)
    let p24 := fun hu => cl291 p23 hu
    let p25 := of_not_ne (fun hu => cl66 hu p14 p24)
    let p26 := fun hu => cl295 hu p25
    let p27 := of_not_ne (fun hu => cl635 hu p21 p20 p26 a0 a1 a2 a4)
    let p28 := of_not_ne (fun hu => cl576 p27 hu p10 a1)
    let p29 := of_not_ne (fun hu => cl550 p28 a2 a0 hu a4 a1)
    let p30 := fun hu => cl205 p29 hu
    let p31 := fun hu => cl451 hu
    let p32 := of_not_ne (fun hu => cl102 p30 p31 hu)
    let p33 := fun hu => cl387 p32 hu
    let p34 := fun hu => cl541 hu p33
    let p35 := fun hu => cl581 hu p26 p21 p34
    let p36 := fun hu => cl269 p28 hu
    cl122 p35 p36 p33
  have cl645 : col 30 = 0 → col 22 ≠ 1 → col 24 ≠ 2 → col 41 ≠ 0 → col 4 = 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl445 hu
    let p1 := of_not_ne (fun hu => cl581 a0 hu a2 a1)
    let p2 := of_not_ne (fun hu => cl571 p1 hu a1)
    let p3 := fun hu => cl249 hu p2
    let p4 := of_not_ne (fun hu => cl26 hu p0 p3)
    let p5 := fun hu => cl241 p4 hu
    let p6 := fun hu => cl226 a4 hu
    let p7 := fun hu => cl379 hu a0
    let p8 := of_not_ne (fun hu => cl98 p7 hu a2)
    let p9 := fun hu => cl293 hu p8
    let p10 := of_not_ne (fun hu => cl46 p6 p9 hu)
    let p11 := fun hu => cl291 p10 hu
    let p12 := of_not_ne (fun hu => cl574 p1 p11 hu a1)
    let p13 := fun hu => cl637 hu p12 p11 a3 p6 a5
    let p14 := of_not_ne (fun hu => cl58 p5 p13 hu)
    let p15 := fun hu => cl229 a4 hu
    let p16 := fun hu => cl295 p1 hu
    let p17 := of_not_ne (fun hu => cl66 p16 hu p11)
    let p18 := fun hu => cl332 p17 hu
    let p19 := of_not_ne (fun hu => cl74 p15 p18 hu)
    cl318 p14 p19
  have cl646 : col 30 = 1 → col 24 ≠ 2 → col 36 ≠ 1 → col 41 ≠ 0 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl380 hu a0
    let p1 := of_not_ne (fun hu => cl98 hu p0 a1)
    let p2 := fun hu => cl269 hu a0
    let p3 := fun hu => cl576 hu p2 a4 a3
    let p4 := of_not_ne (fun hu => cl146 hu a2 p3)
    cl382 p1 p4
  have cl647 : col 30 ≠ 2 → col 30 ≠ 1 → col 24 ≠ 2 → col 41 ≠ 0 → col 4 = 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl122 hu a1 a0)
    let p1 := fun hu => cl541 hu a0
    cl645 p0 p1 a2 a3 a4 a5
  have cl648 : col 36 = 2 → col 22 ≠ 1 → col 2 ≠ 0 → col 27 ≠ 0 → col 17 ≠ 0 → col 41 ≠ 0 → col 19 ≠ 2 → col 18 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl445 hu
    let p1 := of_not_ne (fun hu => cl576 a0 hu a6 a5)
    let p2 := fun hu => cl203 hu p1
    let p3 := of_not_ne (fun hu => cl10 a2 p2 hu)
    let p4 := fun hu => cl210 p3 hu
    let p5 := fun hu => cl469 hu p4 a2
    let p6 := of_not_ne (fun hu => cl110 a3 hu p4)
    let p7 := fun hu => cl377 hu p6
    let p8 := of_not_ne (fun hu => cl94 p5 p7 hu)
    let p9 := fun hu => cl339 hu p8
    let p10 := of_not_ne (fun hu => cl70 a4 hu p9)
    let p11 := fun hu => cl344 p10 hu
    let p12 := fun hu => cl347 p10 hu
    let p13 := fun hu => cl619 hu
    let p14 := of_not_ne (fun hu => cl174 hu p12 p13)
    let p15 := fun hu => cl421 hu p14
    let p16 := fun hu => cl426 a0 hu
    let p17 := of_not_ne (fun hu => cl166 a5 hu p16)
    let p18 := fun hu => cl436 hu p14
    let p19 := of_not_ne (fun hu => cl620 p17 p18 hu a8)
    let p20 := fun hu => cl419 hu p19
    let p21 := of_not_ne (fun hu => cl138 p15 p20 hu)
    let p22 := fun hu => cl414 hu p21
    let p23 := of_not_ne (fun hu => cl126 hu p11 p22)
    let p24 := fun hu => cl217 hu p23
    let p25 := fun hu => cl357 hu p8
    let p26 := fun hu => cl521 hu p25 p11
    let p27 := of_not_ne (fun hu => cl14 p24 hu p26)
    let p28 := fun hu => cl221 p27 hu
    let p29 := fun hu => cl417 hu p21
    let p30 := of_not_ne (fun hu => cl130 hu p28 p29)
    let p31 := fun hu => cl319 hu p30
    let p32 := fun hu => cl326 hu p19
    let p33 := of_not_ne (fun hu => cl58 p31 p32 hu)
    let p34 := fun hu => cl243 hu p33
    let p35 := of_not_ne (fun hu => cl26 hu p0 p34)
    let p36 := fun hu => cl247 p35 hu
    let p37 := fun hu => cl403 hu p30
    let p38 := fun hu => cl444 hu
    let p39 := fun hu => cl212 p27 hu
    let p40 := of_not_ne (fun hu => cl22 p38 p39 hu)
    let p41 := fun hu => cl240 p40 hu
    let p42 := of_not_ne (fun hu => cl118 p37 hu p41)
    let p43 := fun hu => cl407 p42 hu
    let p44 := fun hu => cl491 hu p43 p41
    let p45 := of_not_ne (fun hu => cl106 p36 hu p44)
    let p46 := fun hu => cl324 p33 hu
    let p47 := of_not_ne (fun hu => cl142 hu p43 p46)
    let p48 := fun hu => cl334 hu p47
    let p49 := fun hu => cl318 p33 hu
    let p50 := of_not_ne (fun hu => cl74 a7 hu p49)
    let p51 := fun hu => cl332 hu p50
    let p52 := of_not_ne (fun hu => cl66 p48 p51 hu)
    let p53 := fun hu => cl297 hu p52
    cl495 p45 p53 a1
  have cl649 : col 36 = 0 → col 42 ≠ 1 → col 2 ≠ 0 → col 9 ≠ 2 → col 1 ≠ 2 → col 27 ≠ 0 → col 17 ≠ 0 → col 41 ≠ 0 → col 4 = 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl271 hu a0
    let p1 := of_not_ne (fun hu => cl38 p0 hu a3)
    let p2 := fun hu => cl203 hu p1
    let p3 := of_not_ne (fun hu => cl10 a2 p2 hu)
    let p4 := fun hu => cl210 p3 hu
    let p5 := fun hu => cl469 hu p4 a2
    let p6 := of_not_ne (fun hu => cl110 a5 hu p4)
    let p7 := fun hu => cl377 hu p6
    let p8 := of_not_ne (fun hu => cl94 p5 p7 hu)
    let p9 := fun hu => cl339 hu p8
    let p10 := of_not_ne (fun hu => cl70 a6 hu p9)
    let p11 := fun hu => cl344 p10 hu
    let p12 := fun hu => cl347 p10 hu
    let p13 := fun hu => cl619 hu
    let p14 := of_not_ne (fun hu => cl174 hu p12 p13)
    let p15 := fun hu => cl421 hu p14
    let p16 := fun hu => cl436 hu p14
    let p17 := of_not_ne (fun hu => cl170 p16 a1 hu)
    let p18 := fun hu => cl435 hu p17
    let p19 := of_not_ne (fun hu => cl166 a7 hu p18)
    let p20 := of_not_ne (fun hu => cl620 p19 p16 hu a9)
    let p21 := fun hu => cl419 hu p20
    let p22 := of_not_ne (fun hu => cl138 p15 p21 hu)
    let p23 := fun hu => cl414 hu p22
    let p24 := of_not_ne (fun hu => cl126 hu p11 p23)
    let p25 := fun hu => cl217 hu p24
    let p26 := fun hu => cl357 hu p8
    let p27 := fun hu => cl521 hu p26 p11
    let p28 := of_not_ne (fun hu => cl14 p25 hu p27)
    let p29 := fun hu => cl221 p28 hu
    let p30 := fun hu => cl417 hu p22
    let p31 := of_not_ne (fun hu => cl130 hu p29 p30)
    let p32 := fun hu => cl403 hu p31
    let p33 := fun hu => cl444 hu
    let p34 := fun hu => cl212 p28 hu
    let p35 := of_not_ne (fun hu => cl22 p33 p34 hu)
    let p36 := fun hu => cl240 p35 hu
    let p37 := of_not_ne (fun hu => cl118 p32 hu p36)
    let p38 := fun hu => cl407 p37 hu
    let p39 := fun hu => cl319 hu p31
    let p40 := fun hu => cl326 hu p20
    let p41 := of_not_ne (fun hu => cl58 p39 p40 hu)
    let p42 := fun hu => cl324 p41 hu
    let p43 := of_not_ne (fun hu => cl142 hu p38 p42)
    let p44 := fun hu => cl334 hu p43
    let p45 := fun hu => cl229 a8 hu
    let p46 := fun hu => cl318 p41 hu
    let p47 := of_not_ne (fun hu => cl74 p45 hu p46)
    let p48 := fun hu => cl332 hu p47
    let p49 := fun hu => cl226 a8 hu
    let p50 := fun hu => cl193 hu a0
    let p51 := of_not_ne (fun hu => cl6 p50 hu a4)
    let p52 := fun hu => cl191 p51 hu
    let p53 := of_not_ne (fun hu => cl46 p49 p52 hu)
    let p54 := fun hu => cl291 p53 hu
    cl66 p44 p48 p54
  have cl650 : col 36 = 2 → col 2 ≠ 0 → col 24 ≠ 2 → col 27 ≠ 0 → col 17 ≠ 0 → col 41 ≠ 0 → col 19 ≠ 2 → col 4 = 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl229 a7 hu
    let p1 := of_not_ne (fun hu => cl648 a0 hu a1 a3 a4 a5 a6 p0 a8)
    let p2 := fun hu => cl299 hu p1
    let p3 := of_not_ne (fun hu => cl576 a0 hu a6 a5)
    let p4 := fun hu => cl203 hu p3
    let p5 := of_not_ne (fun hu => cl10 a1 p4 hu)
    let p6 := fun hu => cl210 p5 hu
    let p7 := fun hu => cl469 hu p6 a1
    let p8 := of_not_ne (fun hu => cl110 a3 hu p6)
    let p9 := fun hu => cl377 hu p8
    let p10 := of_not_ne (fun hu => cl94 p7 p9 hu)
    let p11 := fun hu => cl339 hu p10
    let p12 := of_not_ne (fun hu => cl70 a4 hu p11)
    let p13 := fun hu => cl344 p12 hu
    let p14 := fun hu => cl347 p12 hu
    let p15 := fun hu => cl619 hu
    let p16 := of_not_ne (fun hu => cl174 hu p14 p15)
    let p17 := fun hu => cl421 hu p16
    let p18 := fun hu => cl426 a0 hu
    let p19 := of_not_ne (fun hu => cl166 a5 hu p18)
    let p20 := fun hu => cl436 hu p16
    let p21 := of_not_ne (fun hu => cl620 p19 p20 hu a8)
    let p22 := fun hu => cl419 hu p21
    let p23 := of_not_ne (fun hu => cl138 p17 p22 hu)
    let p24 := fun hu => cl414 hu p23
    let p25 := of_not_ne (fun hu => cl126 hu p13 p24)
    let p26 := fun hu => cl217 hu p25
    let p27 := fun hu => cl357 hu p10
    let p28 := fun hu => cl521 hu p27 p13
    let p29 := of_not_ne (fun hu => cl14 p26 hu p28)
    let p30 := fun hu => cl221 p29 hu
    let p31 := fun hu => cl417 hu p23
    let p32 := of_not_ne (fun hu => cl130 hu p30 p31)
    let p33 := fun hu => cl403 hu p32
    let p34 := fun hu => cl444 hu
    let p35 := fun hu => cl212 p29 hu
    let p36 := of_not_ne (fun hu => cl22 p34 p35 hu)
    let p37 := fun hu => cl240 p36 hu
    let p38 := of_not_ne (fun hu => cl118 p33 hu p37)
    let p39 := fun hu => cl407 p38 hu
    let p40 := fun hu => cl319 hu p32
    let p41 := fun hu => cl326 hu p21
    let p42 := of_not_ne (fun hu => cl58 p40 p41 hu)
    let p43 := fun hu => cl324 p42 hu
    let p44 := of_not_ne (fun hu => cl142 hu p39 p43)
    let p45 := fun hu => cl334 hu p44
    let p46 := fun hu => cl318 p42 hu
    let p47 := of_not_ne (fun hu => cl74 p0 hu p46)
    let p48 := fun hu => cl332 hu p47
    let p49 := of_not_ne (fun hu => cl66 p45 p48 hu)
    let p50 := fun hu => cl297 hu p49
    let p51 := of_not_ne (fun hu => cl50 hu p2 p50)
    let p52 := fun hu => cl301 p51 hu
    let p53 := fun hu => cl226 a7 hu
    let p54 := fun hu => cl291 hu p49
    let p55 := of_not_ne (fun hu => cl46 p53 hu p54)
    let p56 := fun hu => cl293 p55 hu
    cl98 p52 p56 a2
  have cl651 : col 1 ≠ 2 → col 36 ≠ 1 → col 27 ≠ 0 → col 17 ≠ 0 → col 41 ≠ 0 → col 19 ≠ 2 → col 4 = 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl226 a6 hu
    let p2 := fun hu => cl633 hu a1 a0 p1
    let p3 := fun hu => cl646 hu p2 a1 a4 a5
    let p4 := of_not_ne (fun hu => cl647 hu p3 p2 a4 a6 a7)
    let p5 := fun hu => cl387 hu p4
    let p6 := of_not_ne (fun hu => cl102 hu p0 p5)
    let p7 := fun hu => cl205 hu p6
    let p8 := fun hu => cl650 hu p7 p2 a2 a3 a4 a5 a6 a7
    let p9 := of_not_ne (fun hu => cl146 hu a1 p8)
    let p10 := fun hu => cl193 hu p9
    let p11 := of_not_ne (fun hu => cl6 p10 hu a0)
    let p12 := fun hu => cl270 hu p4
    let p13 := of_not_ne (fun hu => cl649 p9 hu p7 p12 a0 a2 a3 a4 a6 a7)
    cl200 p11 p13
  have cl652 : col 18 = 1 → col 27 = 2 → col 42 = 1 → col 28 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl308 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a4)
    let p2 := fun hu => cl310 p1 hu
    let p3 := of_not_ne (fun hu => cl632 a2 hu p2)
    let p4 := fun hu => cl317 hu a0
    let p5 := of_not_ne (fun hu => cl642 a2 p2 p4 hu)
    let p6 := fun hu => cl73 p5 hu
    let p7 := of_not_ne (fun hu => cl456 a1 hu a3 p6)
    let p8 := fun hu => cl355 hu p7
    let p9 := fun hu => cl378 hu a1
    let p10 := fun hu => cl623 hu p9
    let p11 := of_not_ne (fun hu => cl82 p8 p10 hu)
    let p12 := fun hu => cl431 hu a2
    let p13 := of_not_ne (fun hu => cl158 p2 p12 hu)
    let p14 := fun hu => cl327 hu p13
    let p15 := of_not_ne (fun hu => cl58 hu p4 p14)
    let p16 := fun hu => cl319 p15 hu
    let p17 := fun hu => cl416 hu p3
    let p18 := of_not_ne (fun hu => cl130 p16 p17 hu)
    let p19 := fun hu => cl405 hu p18
    cl458 p3 p11 p19
  have cl653 : col 14 ≠ 1 → col 14 ≠ 2 → col 27 = 2 → col 42 = 1 → col 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl58 hu a0 a1)
    let p1 := fun hu => cl325 p0 hu
    let p2 := of_not_ne (fun hu => cl642 a3 p1 a0 hu)
    let p3 := fun hu => cl73 p2 hu
    let p4 := of_not_ne (fun hu => cl456 a2 hu a4 p3)
    let p5 := fun hu => cl355 hu p4
    let p6 := fun hu => cl378 hu a2
    let p7 := fun hu => cl623 hu p6
    let p8 := of_not_ne (fun hu => cl632 a3 hu p1)
    let p9 := fun hu => cl319 p0 hu
    let p10 := fun hu => cl416 hu p8
    let p11 := of_not_ne (fun hu => cl130 p9 p10 hu)
    let p12 := fun hu => cl405 hu p11
    let p13 := fun hu => cl458 p8 hu p12
    cl82 p5 p7 p13
  have cl654 : col 1 = 2 → col 30 ≠ 0 → col 2 ≠ 0 → col 28 ≠ 1 → col 24 ≠ 0 → col 36 ≠ 2 → col 41 ≠ 0 → col 4 = 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl232 a7 hu
    let p1 := fun hu => cl198 a0 hu
    let p2 := of_not_ne (fun hu => cl154 p0 hu p1)
    let p3 := fun hu => cl428 p2 hu
    let p4 := fun hu => cl619 hu
    let p5 := of_not_ne (fun hu => cl174 hu p3 p4)
    let p6 := fun hu => cl436 hu p5
    let p7 := fun hu => cl201 a0 hu
    let p8 := of_not_ne (fun hu => cl170 p6 hu p7)
    let p9 := fun hu => cl226 a7 hu
    let p10 := fun hu => cl192 a0 hu
    let p11 := of_not_ne (fun hu => cl46 p9 hu p10)
    let p12 := fun hu => cl290 p11 hu
    let p13 := fun hu => cl293 p11 hu
    let p14 := of_not_ne (fun hu => cl98 a4 p13 hu)
    let p15 := fun hu => cl381 p14 hu
    let p16 := fun hu => cl541 hu p15
    let p17 := fun hu => cl561 hu p12 a2 a5 p10 p16 a6
    let p18 := of_not_ne (fun hu => cl122 a1 hu p15)
    let p19 := fun hu => cl269 hu p18
    let p20 := fun hu => cl223 a7 hu
    let p21 := of_not_ne (fun hu => cl595 p17 p19 p20 a2 hu a3)
    let p22 := fun hu => cl378 hu p21
    let p23 := fun hu => cl623 hu p22
    let p24 := fun hu => cl229 a7 hu
    let p25 := fun hu => cl652 hu p21 p8 a3 a8
    let p26 := of_not_ne (fun hu => cl74 p24 p25 hu)
    let p27 := fun hu => cl318 hu p26
    let p28 := of_not_ne (fun hu => cl653 hu p27 p21 p8 a3)
    let p29 := fun hu => cl333 hu p26
    let p30 := fun hu => cl624 p6 p28 hu p29 a6 p9 a8
    let p31 := of_not_ne (fun hu => cl82 hu p23 p30)
    let p32 := fun hu => cl358 p31 hu
    let p33 := of_not_ne (fun hu => cl639 p8 p32 p26 hu a6 p9 a8)
    let p34 := fun hu => cl355 p31 hu
    let p35 := of_not_ne (fun hu => cl456 p21 p34 a3 hu)
    cl73 p33 p35
  have cl657 : col 14 = 1 → col 4 = 0 → col 41 ≠ 0 → col 13 ≠ 2 → col 42 = 1 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl623 hu a5
    let p1 := fun hu => cl171 hu a4
    let p2 := fun hu => cl229 a1 hu
    let p3 := fun hu => cl317 a0 hu
    let p4 := of_not_ne (fun hu => cl74 p2 p3 hu)
    let p5 := fun hu => cl333 hu p4
    let p6 := fun hu => cl226 a1 hu
    let p7 := fun hu => cl624 p1 a0 hu p5 a2 p6 a3
    let p8 := of_not_ne (fun hu => cl82 hu p0 p7)
    let p9 := fun hu => cl358 p8 hu
    let p10 := of_not_ne (fun hu => cl639 a4 p9 p4 hu a2 p6 a3)
    let p11 := fun hu => cl355 p8 hu
    let p12 := of_not_ne (fun hu => cl94 p11 hu a5)
    cl338 p10 p12
  have cl658 : col 14 = 0 → col 32 ≠ 2 → col 42 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl319 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a1)
    let p2 := fun hu => cl325 a0 hu
    let p3 := of_not_ne (fun hu => cl632 a2 hu p2)
    cl416 p1 p3
  have cl659 : col 14 = 2 → col 18 ≠ 0 → col 13 ≠ 2 → col 39 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl327 a0 hu
    let p1 := of_not_ne (fun hu => cl158 hu a3 p0)
    let p2 := fun hu => cl310 hu p1
    let p3 := fun hu => cl318 a0 hu
    let p4 := of_not_ne (fun hu => cl74 a1 hu p3)
    let p5 := fun hu => cl308 hu p4
    cl54 p2 p5 a2
  have cl661 : col 23 = 0 → col 20 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl355 hu a0
    let p1 := fun hu => cl96 a0 hu
    let p2 := fun hu => cl623 hu p1
    cl82 p0 p2 a1
  have cl662 : col 28 = 0 → col 41 = 2 → col 41 ≠ 0 → col 4 ≠ 0 → col 23 ≠ 0 → col 27 ≠ 2 → col 28 ≠ 1 → col 14 = 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl354 hu a1
    let p2 := fun hu => cl256 hu a0
    let p3 := of_not_ne (fun hu => cl557 p1 hu p2 a5 a6 a4)
    let p4 := fun hu => cl387 hu p3
    let p5 := of_not_ne (fun hu => cl102 hu p0 p4)
    let p6 := fun hu => cl397 hu a0
    let p7 := of_not_ne (fun hu => cl110 p6 hu a5)
    let p8 := of_not_ne (fun hu => cl513 p5 p7 a5 a7 hu a3 a1 a8)
    let p9 := fun hu => cl224 p8 hu
    let p10 := fun hu => cl558 hu a5 a4
    let p11 := of_not_ne (fun hu => cl595 p1 hu p2 p10 a5 a6)
    let p12 := fun hu => cl272 p11 hu
    let p13 := fun hu => cl426 hu a1
    let p14 := of_not_ne (fun hu => cl146 hu p12 p13)
    let p15 := fun hu => cl193 hu p14
    let p16 := of_not_ne (fun hu => cl6 p15 a8 hu)
    let p17 := fun hu => cl198 p16 hu
    cl484 a0 a3 p9 p17
  have cl663 : col 41 ≠ 0 → col 4 ≠ 0 → col 27 ≠ 2 → col 28 ≠ 1 → col 14 = 0 → col 42 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl316 a4 hu
    let p1 := fun hu => cl437 a5 hu
    let p2 := fun hu => cl545 a5 hu
    let p3 := of_not_ne (fun hu => cl174 hu p1 p2)
    let p4 := fun hu => cl427 hu p3
    let p5 := fun hu => cl434 hu a5
    let p6 := of_not_ne (fun hu => cl166 a0 p5 hu)
    let p7 := fun hu => cl325 a4 hu
    let p8 := of_not_ne (fun hu => cl632 a5 hu p7)
    let p9 := of_not_ne (fun hu => cl658 a4 hu a5)
    let p10 := fun hu => cl405 hu p9
    let p11 := fun hu => cl458 p8 hu p10
    let p12 := fun hu => cl661 hu p11
    let p13 := fun hu => cl200 hu a5
    let p14 := fun hu => cl662 hu p6 a0 a1 p12 a2 a3 a4 p13
    let p15 := of_not_ne (fun hu => cl114 p14 a3 hu)
    let p16 := fun hu => cl402 p15 hu
    let p17 := of_not_ne (fun hu => cl154 p4 hu p16)
    let p18 := fun hu => cl233 hu p17
    let p19 := of_not_ne (fun hu => cl18 a1 p18 hu)
    let p20 := fun hu => cl231 p19 hu
    let p21 := of_not_ne (fun hu => cl74 p0 hu p20)
    let p22 := fun hu => cl431 hu a5
    let p23 := of_not_ne (fun hu => cl158 p7 p22 hu)
    let p24 := fun hu => cl312 hu p23
    let p25 := of_not_ne (fun hu => cl503 p21 hu a1 p24)
    let p26 := fun hu => cl31 hu p25
    let p27 := fun hu => cl354 hu p6
    let p28 := fun hu => cl455 hu p26 a3 p27
    let p29 := of_not_ne (fun hu => cl110 p28 hu a2)
    let p30 := fun hu => cl513 hu p29 a2 a4 p18 a1 p6 p13
    let p31 := fun hu => cl451 hu
    let p32 := of_not_ne (fun hu => cl557 p27 hu p26 a2 a3 p12)
    let p33 := fun hu => cl387 hu p32
    cl102 p30 p31 p33
  have cl664 : col 4 ≠ 0 → col 27 ≠ 2 → col 28 ≠ 1 → col 14 = 0 → col 42 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl663 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl352 hu p0
    let p2 := fun hu => cl437 a4 hu
    let p3 := fun hu => cl545 a4 hu
    let p4 := of_not_ne (fun hu => cl174 hu p2 p3)
    let p5 := fun hu => cl427 hu p4
    let p6 := fun hu => cl316 a3 hu
    let p7 := fun hu => cl313 hu p0
    let p8 := fun hu => cl325 a3 hu
    let p9 := fun hu => cl431 hu a4
    let p10 := of_not_ne (fun hu => cl158 p8 p9 hu)
    let p11 := fun hu => cl312 hu p10
    let p12 := of_not_ne (fun hu => cl54 p7 hu p11)
    let p13 := fun hu => cl308 p12 hu
    let p14 := of_not_ne (fun hu => cl74 p6 p13 hu)
    let p15 := fun hu => cl231 hu p14
    let p16 := of_not_ne (fun hu => cl18 a0 hu p15)
    let p17 := fun hu => cl233 p16 hu
    let p18 := of_not_ne (fun hu => cl154 p5 p17 hu)
    let p19 := fun hu => cl402 hu p18
    let p20 := of_not_ne (fun hu => cl114 hu a2 p19)
    let p21 := fun hu => cl397 hu p20
    let p22 := of_not_ne (fun hu => cl110 p21 hu a1)
    let p23 := fun hu => cl350 hu p22
    let p24 := fun hu => cl256 hu p20
    let p25 := fun hu => cl251 hu p12
    let p26 := of_not_ne (fun hu => cl30 p24 p25 hu)
    let p27 := fun hu => cl255 p26 hu
    cl78 p1 p23 p27
  have cl665 : col 41 = 0 → col 7 ≠ 0 → col 2 ≠ 0 → col 27 ≠ 2 → col 13 ≠ 2 → col 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl313 hu a0
    let p1 := of_not_ne (fun hu => cl54 p0 hu a4)
    let p2 := fun hu => cl251 hu p1
    let p3 := of_not_ne (fun hu => cl30 a1 p2 hu)
    let p4 := fun hu => cl255 p3 hu
    let p5 := of_not_ne (fun hu => cl595 p4 hu a1 a2 a3 a5)
    let p6 := fun hu => cl352 hu a0
    let p7 := of_not_ne (fun hu => cl78 p6 hu p4)
    cl266 p5 p7
  have cl666 : col 14 ≠ 2 → col 14 ≠ 1 → col 42 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl58 hu a1 a0)
    let p1 := fun hu => cl325 p0 hu
    let p2 := of_not_ne (fun hu => cl642 a2 p1 a1 hu)
    let p3 := fun hu => cl341 p2 hu
    let p4 := fun hu => cl653 a1 a0 hu a2 p3
    let p5 := of_not_ne (fun hu => cl664 hu p4 p3 p0 a2)
    let p6 := fun hu => cl223 p5 hu
    let p7 := of_not_ne (fun hu => cl632 a2 hu p1)
    let p8 := of_not_ne (fun hu => cl658 p0 hu a2)
    let p9 := fun hu => cl405 hu p8
    let p10 := fun hu => cl458 p7 hu p9
    let p11 := fun hu => cl661 hu p10
    let p12 := fun hu => cl558 hu p4 p11
    let p13 := fun hu => cl431 hu a2
    let p14 := of_not_ne (fun hu => cl158 p1 p13 hu)
    let p15 := fun hu => cl312 hu p14
    let p16 := fun hu => cl665 hu p6 p12 p4 p15 p3
    let p17 := fun hu => cl434 hu a2
    let p18 := of_not_ne (fun hu => cl166 p16 p17 hu)
    let p19 := fun hu => cl354 hu p18
    let p20 := of_not_ne (fun hu => cl595 p19 hu p6 p12 p4 p3)
    let p21 := fun hu => cl272 p20 hu
    let p22 := fun hu => cl455 hu p6 p3 p19
    let p23 := fun hu => cl71 hu p2
    let p24 := of_not_ne (fun hu => cl651 hu p21 p22 p23 p16 p19 p5 p15)
    let p25 := of_not_ne (fun hu => cl557 p19 hu p6 p4 p3 p11)
    let p26 := fun hu => cl124 hu p25
    let p27 := fun hu => cl426 hu p18
    let p28 := of_not_ne (fun hu => cl654 p24 p26 p12 p3 hu p27 p16 p5 p15)
    let p29 := of_not_ne (fun hu => cl146 hu p21 p27)
    cl382 p28 p29
  have cl667 : col 32 = 0 → col 24 ≠ 2 → col 3 ≠ 2 → col 4 = 0 → col 14 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl243 hu a4
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl247 p2 hu
    let p4 := fun hu => cl403 hu a0
    let p5 := fun hu => cl444 hu
    let p6 := fun hu => cl220 hu a0
    let p7 := of_not_ne (fun hu => cl14 p6 hu a2)
    let p8 := fun hu => cl212 p7 hu
    let p9 := of_not_ne (fun hu => cl22 p5 p8 hu)
    let p10 := fun hu => cl240 p9 hu
    let p11 := of_not_ne (fun hu => cl118 p4 hu p10)
    let p12 := fun hu => cl407 p11 hu
    let p13 := fun hu => cl491 hu p12 p10
    let p14 := of_not_ne (fun hu => cl106 p3 hu p13)
    let p15 := fun hu => cl305 hu p14
    let p16 := fun hu => cl324 a4 hu
    let p17 := of_not_ne (fun hu => cl142 hu p12 p16)
    let p18 := fun hu => cl334 hu p17
    let p19 := fun hu => cl229 a3 hu
    let p20 := fun hu => cl318 a4 hu
    let p21 := of_not_ne (fun hu => cl74 p19 hu p20)
    let p22 := fun hu => cl332 hu p21
    let p23 := of_not_ne (fun hu => cl66 p18 p22 hu)
    let p24 := fun hu => cl297 hu p23
    let p25 := of_not_ne (fun hu => cl50 hu p15 p24)
    let p26 := fun hu => cl301 p25 hu
    let p27 := fun hu => cl226 a3 hu
    let p28 := fun hu => cl291 hu p23
    let p29 := of_not_ne (fun hu => cl46 p27 hu p28)
    let p30 := fun hu => cl293 p29 hu
    cl98 p26 p30 a1
  have cl668 : col 32 = 1 → col 3 ≠ 2 → col 31 ≠ 1 → col 14 ≠ 0 → col 39 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl221 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu p0 a1)
    let p2 := fun hu => cl217 p1 hu
    let p3 := of_not_ne (fun hu => cl500 a0 a3 a4 hu)
    let p4 := fun hu => cl414 hu p3
    cl126 p2 a2 p4
  have cl669 : col 3 ≠ 2 → col 31 ≠ 1 → col 4 = 0 → col 14 = 2 → col 39 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl243 hu a3
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl247 p2 hu
    let p4 := fun hu => cl60 hu a3
    let p5 := fun hu => cl668 hu a0 a1 p4 a4
    let p6 := fun hu => cl321 a3 hu
    let p7 := of_not_ne (fun hu => cl130 hu p5 p6)
    let p8 := of_not_ne (fun hu => cl667 p7 hu a0 a2 a3)
    let p9 := fun hu => cl303 hu p8
    let p10 := fun hu => cl381 p8 hu
    let p11 := fun hu => cl541 hu p10
    let p12 := fun hu => cl495 hu p9 p11
    let p13 := of_not_ne (fun hu => cl106 p3 p12 hu)
    let p14 := fun hu => cl403 hu p7
    let p15 := fun hu => cl444 hu
    let p16 := fun hu => cl220 hu p7
    let p17 := of_not_ne (fun hu => cl14 p16 hu a0)
    let p18 := fun hu => cl212 p17 hu
    let p19 := of_not_ne (fun hu => cl22 p15 p18 hu)
    let p20 := fun hu => cl240 p19 hu
    let p21 := of_not_ne (fun hu => cl118 p14 hu p20)
    let p22 := fun hu => cl407 p21 hu
    cl491 p13 p22 p20
  have cl670 : col 2 = 0 → col 9 ≠ 2 → col 36 ≠ 0 → col 16 ≠ 1 → col 11 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl202 a0 hu
    let p1 := of_not_ne (fun hu => cl38 p0 hu a1)
    let p2 := fun hu => cl269 p1 hu
    let p3 := fun hu => cl205 a0 hu
    let p4 := fun hu => cl451 hu
    let p5 := of_not_ne (fun hu => cl102 p3 p4 hu)
    let p6 := fun hu => cl387 p5 hu
    let p7 := of_not_ne (fun hu => cl122 hu p2 p6)
    let p8 := fun hu => cl379 hu p7
    let p9 := fun hu => cl272 p1 hu
    let p10 := of_not_ne (fun hu => cl146 a2 p9 hu)
    let p11 := fun hu => cl384 hu p10
    let p12 := of_not_ne (fun hu => cl98 p8 hu p11)
    let p13 := fun hu => cl293 hu p12
    let p14 := of_not_ne (fun hu => cl46 a4 p13 hu)
    let p15 := fun hu => cl541 hu p6
    let p16 := of_not_ne (fun hu => cl581 p7 hu p11 p15)
    let p17 := fun hu => cl295 p16 hu
    let p18 := of_not_ne (fun hu => cl66 p17 a3 hu)
    cl291 p14 p18
  have cl671 : col 24 = 1 → col 30 ≠ 2 → col 24 ≠ 2 → col 16 ≠ 1 → col 11 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl380 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu p0 a1)
    let p2 := fun hu => cl541 hu a1
    let p3 := of_not_ne (fun hu => cl581 p1 hu a2 p2)
    let p4 := fun hu => cl293 hu a0
    let p5 := of_not_ne (fun hu => cl46 a4 p4 hu)
    let p6 := fun hu => cl291 p5 hu
    let p7 := of_not_ne (fun hu => cl66 hu a3 p6)
    cl295 p3 p7
  have cl672 : col 17 ≠ 2 → col 4 = 0 → col 14 = 2 → col 42 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl437 a3 hu
    let p1 := fun hu => cl545 a3 hu
    let p2 := of_not_ne (fun hu => cl174 hu p0 p1)
    let p3 := fun hu => cl346 hu p2
    let p4 := of_not_ne (fun hu => cl70 p3 hu a0)
    let p5 := fun hu => cl344 p4 hu
    let p6 := fun hu => cl431 hu a3
    let p7 := of_not_ne (fun hu => cl669 hu p5 a1 a2 p6)
    let p8 := of_not_ne (fun hu => cl544 p7 p5 hu a0)
    let p9 := fun hu => cl434 hu a3
    let p10 := fun hu => cl229 a1 hu
    let p11 := of_not_ne (fun hu => cl659 a2 p10 hu p6)
    let p12 := fun hu => cl315 p11 hu
    let p13 := of_not_ne (fun hu => cl166 hu p9 p12)
    let p14 := fun hu => cl352 hu p13
    let p15 := fun hu => cl223 a1 hu
    let p16 := fun hu => cl252 hu p11
    let p17 := of_not_ne (fun hu => cl30 p15 hu p16)
    let p18 := fun hu => cl254 p17 hu
    let p19 := of_not_ne (fun hu => cl78 p14 p18 hu)
    let p20 := fun hu => cl351 p19 hu
    let p21 := fun hu => cl267 hu p19
    let p22 := fun hu => cl424 hu p13
    let p23 := fun hu => cl318 a2 hu
    let p24 := of_not_ne (fun hu => cl74 p10 hu p23)
    let p25 := fun hu => cl332 hu p24
    let p26 := fun hu => cl226 a1 hu
    let p27 := fun hu => cl670 hu p21 p22 p25 p26
    cl469 p8 p20 p27
  have cl673 : col 4 = 0 → col 14 = 2 → col 42 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl434 hu a2
    let p1 := fun hu => cl229 a0 hu
    let p2 := fun hu => cl431 hu a2
    let p3 := of_not_ne (fun hu => cl659 a1 p1 hu p2)
    let p4 := fun hu => cl315 p3 hu
    let p5 := of_not_ne (fun hu => cl166 hu p0 p4)
    let p6 := fun hu => cl352 hu p5
    let p7 := fun hu => cl223 a0 hu
    let p8 := fun hu => cl252 hu p3
    let p9 := of_not_ne (fun hu => cl30 p7 hu p8)
    let p10 := fun hu => cl254 p9 hu
    let p11 := of_not_ne (fun hu => cl78 p6 p10 hu)
    let p12 := fun hu => cl351 p11 hu
    let p13 := fun hu => cl267 hu p11
    let p14 := fun hu => cl424 hu p5
    let p15 := fun hu => cl318 a1 hu
    let p16 := of_not_ne (fun hu => cl74 p1 hu p15)
    let p17 := fun hu => cl332 hu p16
    let p18 := fun hu => cl226 a0 hu
    let p19 := fun hu => cl670 hu p13 p14 p17 p18
    let p20 := fun hu => cl469 hu p12 p19
    let p21 := fun hu => cl257 p9 hu
    let p22 := of_not_ne (fun hu => cl672 hu a0 a1 a2)
    let p23 := fun hu => cl342 p22 hu
    let p24 := of_not_ne (fun hu => cl114 hu p21 p23)
    let p25 := fun hu => cl397 hu p24
    let p26 := of_not_ne (fun hu => cl110 p25 hu p12)
    let p27 := fun hu => cl377 hu p26
    let p28 := fun hu => cl339 p22 hu
    cl94 p20 p27 p28
  have cl674 : col 18 = 1 → col 27 ≠ 1 → col 28 ≠ 2 → col 14 = 2 → col 42 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl437 a4 hu
    let p1 := fun hu => cl545 a4 hu
    let p2 := of_not_ne (fun hu => cl174 hu p0 p1)
    let p3 := fun hu => cl427 hu p2
    let p4 := fun hu => cl673 hu a3 a4
    let p5 := fun hu => cl230 hu a0
    let p6 := of_not_ne (fun hu => cl18 p4 p5 hu)
    let p7 := fun hu => cl234 p6 hu
    let p8 := of_not_ne (fun hu => cl154 p3 hu p7)
    let p9 := fun hu => cl401 hu p8
    let p10 := of_not_ne (fun hu => cl114 hu p9 a2)
    let p11 := fun hu => cl397 hu p10
    let p12 := fun hu => cl434 hu a4
    let p13 := fun hu => cl75 hu a0
    let p14 := fun hu => cl431 hu a4
    let p15 := of_not_ne (fun hu => cl659 a3 p13 hu p14)
    let p16 := fun hu => cl315 p15 hu
    let p17 := of_not_ne (fun hu => cl166 hu p12 p16)
    let p18 := fun hu => cl352 hu p17
    let p19 := of_not_ne (fun hu => cl528 hu p9 p11 p4 p18 p7)
    let p20 := of_not_ne (fun hu => cl110 p11 a1 hu)
    cl351 p19 p20
  have cl675 : col 38 ≠ 2 → col 18 ≠ 1 → col 27 ≠ 1 → col 28 ≠ 2 → col 4 ≠ 0 → col 42 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl437 a5 hu
    let p1 := fun hu => cl545 a5 hu
    let p2 := of_not_ne (fun hu => cl174 hu p0 p1)
    let p3 := fun hu => cl427 hu p2
    let p4 := of_not_ne (fun hu => cl154 p3 hu a0)
    let p5 := fun hu => cl401 hu p4
    let p6 := of_not_ne (fun hu => cl114 hu p5 a3)
    let p7 := fun hu => cl397 hu p6
    let p8 := of_not_ne (fun hu => cl110 p7 a2 hu)
    let p9 := fun hu => cl351 hu p8
    let p10 := of_not_ne (fun hu => cl528 p9 p5 p7 a4 hu a0)
    let p11 := fun hu => cl434 hu a5
    let p12 := of_not_ne (fun hu => cl484 p6 a4 hu a0)
    let p13 := of_not_ne (fun hu => cl572 p12 a1 a4 hu)
    let p14 := fun hu => cl315 p13 hu
    let p15 := of_not_ne (fun hu => cl166 hu p11 p14)
    cl352 p10 p15
  have cl676 : col 26 ≠ 1 → col 30 ≠ 0 → col 12 ≠ 1 → col 24 ≠ 2 → col 26 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl106 a4 a0 hu)
    let p1 := fun hu => cl306 hu p0
    let p2 := of_not_ne (fun hu => cl50 hu a2 p1)
    let p3 := fun hu => cl301 p2 hu
    let p4 := of_not_ne (fun hu => cl98 p3 hu a3)
    let p5 := fun hu => cl380 p4 hu
    let p6 := of_not_ne (fun hu => cl598 p2 a0 hu)
    let p7 := fun hu => cl372 p6 hu
    cl122 a1 p5 p7
  have cl677 : col 3 = 1 → col 17 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl218 a0 hu
    let p1 := fun hu => cl345 a1 hu
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl358 hu p2
    let p4 := fun hu => cl339 a1 hu
    let p5 := fun hu => cl623 hu p4
    let p6 := fun hu => cl446 hu
    let p7 := fun hu => cl215 a0 hu
    let p8 := of_not_ne (fun hu => cl34 p6 p7 hu)
    let p9 := fun hu => cl264 p8 hu
    cl82 p3 p5 p9
  have cl678 : col 32 ≠ 0 → col 9 ≠ 1 → col 16 = 1 → col 11 ≠ 0 → col 11 ≠ 1 → col 4 ≠ 0 → col 18 ≠ 2 → col 14 ≠ 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl611 hu a4 a6 a5 a7 a0
    let p1 := of_not_ne (fun hu => cl46 a3 a4 hu)
    let p2 := fun hu => cl294 p1 hu
    let p3 := of_not_ne (fun hu => cl98 p0 hu p2)
    let p4 := fun hu => cl380 p3 hu
    let p5 := fun hu => cl604 a6 hu p0 a5 a7 a0
    let p6 := of_not_ne (fun hu => cl122 hu p4 p5)
    let p7 := fun hu => cl268 hu p6
    let p8 := of_not_ne (fun hu => cl600 a2 hu a6 a7 a0)
    let p9 := fun hu => cl69 a2 hu
    let p10 := fun hu => cl335 a2 hu
    let p11 := of_not_ne (fun hu => cl518 p8 p9 p10 a3 hu a8)
    let p12 := fun hu => cl273 hu p11
    cl38 p7 a1 p12
  have cl679 : col 9 ≠ 1 → col 29 ≠ 0 → col 16 = 1 → col 11 ≠ 0 → col 3 ≠ 1 → col 11 ≠ 1 → col 4 ≠ 0 → col 26 ≠ 0 → col 18 ≠ 2 → col 14 ≠ 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl444 hu
    let p1 := of_not_ne (fun hu => cl678 hu a0 a2 a3 a5 a6 a8 a9 a10)
    let p2 := fun hu => cl220 hu p1
    let p3 := of_not_ne (fun hu => cl14 p2 a4 hu)
    let p4 := fun hu => cl213 p3 hu
    let p5 := of_not_ne (fun hu => cl22 p0 hu p4)
    let p6 := fun hu => cl239 p5 hu
    let p7 := of_not_ne (fun hu => cl118 a1 p6 hu)
    let p8 := fun hu => cl69 a2 hu
    let p9 := fun hu => cl335 a2 hu
    let p10 := of_not_ne (fun hu => cl518 p7 p8 p9 a3 hu a10)
    let p11 := fun hu => cl273 hu p10
    let p12 := of_not_ne (fun hu => cl38 hu a0 p11)
    let p13 := fun hu => cl449 hu
    let p14 := fun hu => cl411 p7 hu
    let p15 := of_not_ne (fun hu => cl150 p13 hu p14)
    let p16 := fun hu => cl395 hu p15
    let p17 := fun hu => cl296 hu a2
    let p18 := of_not_ne (fun hu => cl46 a3 a5 hu)
    let p19 := fun hu => cl294 p18 hu
    let p20 := of_not_ne (fun hu => cl676 p16 hu p17 p19 a7)
    cl268 p12 p20
  have cl680 : col 29 ≠ 2 → col 29 ≠ 0 → col 16 = 1 → col 3 ≠ 1 → col 18 ≠ 2 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl600 a2 a0 a4 a5 hu)
    let p1 := fun hu => cl220 hu p0
    let p2 := fun hu => cl444 hu
    let p3 := of_not_ne (fun hu => cl118 a1 hu a0)
    let p4 := fun hu => cl239 hu p3
    let p5 := of_not_ne (fun hu => cl22 p2 p4 hu)
    let p6 := fun hu => cl213 hu p5
    cl14 p1 a3 p6
  have cl681 : col 11 ≠ 0 → col 17 = 2 → col 23 ≠ 0 → col 14 ≠ 1 → col 42 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl434 hu a4
    let p1 := fun hu => cl339 a1 hu
    let p2 := of_not_ne (fun hu => cl94 a2 hu p1)
    let p3 := fun hu => cl377 p2 hu
    let p4 := fun hu => cl342 a1 hu
    let p5 := of_not_ne (fun hu => cl666 hu a3 a4)
    let p6 := fun hu => cl674 hu p3 p4 p5 a4
    let p7 := fun hu => cl318 p5 hu
    let p8 := of_not_ne (fun hu => cl74 hu p6 p7)
    let p9 := fun hu => cl331 hu p8
    let p10 := fun hu => cl673 hu p5 a4
    let p11 := of_not_ne (fun hu => cl675 hu p6 p3 p4 p10 a4)
    let p12 := fun hu => cl234 hu p11
    let p13 := of_not_ne (fun hu => cl18 p10 hu p12)
    let p14 := fun hu => cl227 p13 hu
    let p15 := of_not_ne (fun hu => cl46 a0 p14 hu)
    let p16 := fun hu => cl291 p15 hu
    let p17 := of_not_ne (fun hu => cl66 p9 hu p16)
    let p18 := fun hu => cl335 p17 hu
    let p19 := fun hu => cl324 p5 hu
    let p20 := of_not_ne (fun hu => cl142 hu p18 p19)
    let p21 := fun hu => cl406 hu p20
    let p22 := fun hu => cl677 hu a1
    let p23 := of_not_ne (fun hu => cl680 hu p21 p17 p22 p7 a3)
    let p24 := fun hu => cl200 hu a4
    let p25 := of_not_ne (fun hu => cl518 p23 p16 p18 a0 hu p24)
    let p26 := fun hu => cl426 p25 hu
    let p27 := of_not_ne (fun hu => cl166 hu p0 p26)
    let p28 := fun hu => cl352 hu p27
    let p29 := fun hu => cl445 hu
    let p30 := fun hu => cl243 hu p5
    let p31 := of_not_ne (fun hu => cl26 hu p29 p30)
    let p32 := fun hu => cl247 p31 hu
    let p33 := of_not_ne (fun hu => cl679 hu p21 p17 a0 p22 p14 p10 p32 p7 a3 p24)
    let p34 := fun hu => cl266 p33 hu
    let p35 := of_not_ne (fun hu => cl78 p28 p34 hu)
    let p36 := fun hu => cl351 p35 hu
    let p37 := fun hu => cl558 hu p36 a2
    let p38 := fun hu => cl203 hu p33
    let p39 := fun hu => cl449 hu
    let p40 := fun hu => cl411 p23 hu
    let p41 := of_not_ne (fun hu => cl150 p39 hu p40)
    let p42 := fun hu => cl395 hu p41
    let p43 := fun hu => cl296 hu p17
    let p44 := fun hu => cl294 p15 hu
    let p45 := of_not_ne (fun hu => cl676 p42 hu p43 p44 p32)
    let p46 := fun hu => cl385 hu p45
    let p47 := fun hu => cl451 hu
    let p48 := of_not_ne (fun hu => cl102 p46 p47 hu)
    let p49 := fun hu => cl207 hu p48
    cl10 p37 p38 p49
  have cl682 : col 17 = 2 → col 23 ≠ 0 → col 14 ≠ 1 → col 42 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl681 hu a0 a1 a2 a3)
    let p1 := fun hu => cl190 hu p0
    let p2 := fun hu => cl200 hu a3
    let p3 := of_not_ne (fun hu => cl6 p1 p2 hu)
    let p4 := fun hu => cl339 a0 hu
    let p5 := of_not_ne (fun hu => cl94 a1 hu p4)
    let p6 := fun hu => cl377 p5 hu
    let p7 := fun hu => cl342 a0 hu
    let p8 := of_not_ne (fun hu => cl666 hu a2 a3)
    let p9 := fun hu => cl674 hu p6 p7 p8 a3
    let p10 := fun hu => cl673 hu p8 a3
    let p11 := of_not_ne (fun hu => cl675 hu p9 p6 p7 p10 a3)
    cl198 p3 p11
  have cl683 : col 11 = 0 → col 26 = 1 → col 14 = 2 → col 42 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl447 hu
    let p1 := fun hu => cl368 hu a1
    let p2 := of_not_ne (fun hu => cl86 p0 p1 hu)
    let p3 := fun hu => cl366 p2 hu
    let p4 := fun hu => cl305 hu a1
    let p5 := fun hu => cl292 a0 hu
    let p6 := of_not_ne (fun hu => cl634 hu p3 p4 p5)
    let p7 := fun hu => cl226 hu a0
    let p8 := fun hu => cl431 hu a3
    let p9 := fun hu => cl327 a2 hu
    let p10 := of_not_ne (fun hu => cl158 hu p8 p9)
    let p11 := fun hu => cl310 hu p10
    let p12 := fun hu => cl381 hu p6
    let p13 := fun hu => cl200 hu a3
    let p14 := of_not_ne (fun hu => cl535 a0 p12 hu p13)
    let p15 := fun hu => cl424 p14 hu
    let p16 := fun hu => cl434 hu a3
    let p17 := of_not_ne (fun hu => cl166 p15 p16 hu)
    let p18 := fun hu => cl315 hu p17
    let p19 := of_not_ne (fun hu => cl54 p11 hu p18)
    let p20 := fun hu => cl251 hu p19
    let p21 := fun hu => cl190 hu a0
    let p22 := of_not_ne (fun hu => cl6 p21 p13 hu)
    let p23 := fun hu => cl198 p22 hu
    let p24 := fun hu => cl484 hu p7 p20 p23
    let p25 := fun hu => cl392 a1 hu
    let p26 := fun hu => cl324 a2 hu
    let p27 := of_not_ne (fun hu => cl142 hu p25 p26)
    let p28 := fun hu => cl406 hu p27
    let p29 := fun hu => cl318 a2 hu
    let p30 := fun hu => cl48 a0 hu
    let p31 := fun hu => cl61 hu a2
    let p32 := of_not_ne (fun hu => cl601 p6 p5 p29 p30 p31 hu)
    let p33 := fun hu => cl220 hu p32
    let p34 := fun hu => cl444 hu
    let p35 := fun hu => cl449 hu
    let p36 := fun hu => cl395 a1 hu
    let p37 := of_not_ne (fun hu => cl150 p35 p36 hu)
    let p38 := fun hu => cl411 hu p37
    let p39 := of_not_ne (fun hu => cl118 p28 hu p38)
    let p40 := fun hu => cl239 hu p39
    let p41 := of_not_ne (fun hu => cl22 p34 p40 hu)
    let p42 := fun hu => cl213 hu p41
    let p43 := of_not_ne (fun hu => cl14 p33 hu p42)
    let p44 := fun hu => cl218 p43 hu
    let p45 := fun hu => cl107 hu a1
    let p46 := fun hu => cl124 hu p6
    let p47 := fun hu => cl451 hu
    let p48 := fun hu => cl387 hu p6
    let p49 := of_not_ne (fun hu => cl102 hu p47 p48)
    let p50 := fun hu => cl205 hu p49
    let p51 := fun hu => cl677 p43 hu
    let p52 := fun hu => cl487 hu p24 p28 p33 p7 p44 p20 p45 p46 p50 p3 p17 p51
    cl490 p6 p52 p5 p50 p24 p17 p13
  have cl684 : col 11 = 1 → col 26 = 1 → col 16 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl305 hu a1
    let p1 := fun hu => cl290 a0 hu
    let p2 := of_not_ne (fun hu => cl66 a2 p1 hu)
    let p3 := fun hu => cl297 hu p2
    let p4 := of_not_ne (fun hu => cl50 hu p0 p3)
    let p5 := fun hu => cl301 p4 hu
    let p6 := fun hu => cl293 a0 hu
    let p7 := of_not_ne (fun hu => cl495 a1 p3 hu)
    let p8 := of_not_ne (fun hu => cl541 p7 hu)
    let p9 := fun hu => cl381 hu p8
    cl98 p5 p6 p9
  have cl685 : col 23 ≠ 0 → col 14 ≠ 1 → col 42 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl200 hu a2
    let p1 := fun hu => cl445 hu
    let p2 := of_not_ne (fun hu => cl666 hu a1 a2)
    let p3 := fun hu => cl243 hu p2
    let p4 := of_not_ne (fun hu => cl26 hu p1 p3)
    let p5 := fun hu => cl247 p4 hu
    let p6 := fun hu => cl437 a2 hu
    let p7 := fun hu => cl545 a2 hu
    let p8 := of_not_ne (fun hu => cl174 hu p6 p7)
    let p9 := fun hu => cl346 hu p8
    let p10 := fun hu => cl682 hu a0 a1 a2
    let p11 := of_not_ne (fun hu => cl70 p9 hu p10)
    let p12 := fun hu => cl344 p11 hu
    let p13 := fun hu => cl544 hu p12 a0 p10
    let p14 := fun hu => cl60 hu p2
    let p15 := fun hu => cl431 hu a2
    let p16 := fun hu => cl668 hu p13 p12 p14 p15
    let p17 := fun hu => cl321 p2 hu
    let p18 := of_not_ne (fun hu => cl130 hu p16 p17)
    let p19 := fun hu => cl403 hu p18
    let p20 := fun hu => cl444 hu
    let p21 := fun hu => cl220 hu p18
    let p22 := of_not_ne (fun hu => cl14 p21 hu p13)
    let p23 := fun hu => cl212 p22 hu
    let p24 := of_not_ne (fun hu => cl22 p20 p23 hu)
    let p25 := fun hu => cl240 p24 hu
    let p26 := of_not_ne (fun hu => cl118 p19 hu p25)
    let p27 := fun hu => cl407 p26 hu
    let p28 := fun hu => cl491 hu p27 p25
    let p29 := of_not_ne (fun hu => cl106 p5 hu p28)
    let p30 := fun hu => cl683 hu p29 p2 a2
    let p31 := fun hu => cl324 p2 hu
    let p32 := of_not_ne (fun hu => cl142 hu p27 p31)
    let p33 := fun hu => cl334 hu p32
    let p34 := fun hu => cl684 hu p29 p33
    let p35 := of_not_ne (fun hu => cl46 p30 p34 hu)
    let p36 := fun hu => cl192 hu p35
    let p37 := of_not_ne (fun hu => cl6 hu p0 p36)
    let p38 := fun hu => cl193 p37 hu
    let p39 := fun hu => cl341 p11 hu
    let p40 := fun hu => cl673 hu p2 a2
    let p41 := of_not_ne (fun hu => cl499 p35 p40 p0 hu)
    let p42 := fun hu => cl402 hu p41
    let p43 := of_not_ne (fun hu => cl114 hu p39 p42)
    let p44 := fun hu => cl397 hu p43
    let p45 := fun hu => cl456 hu a0 p39 p10
    let p46 := of_not_ne (fun hu => cl110 p44 hu p45)
    let p47 := fun hu => cl558 hu p45 a0
    let p48 := fun hu => cl256 hu p43
    let p49 := fun hu => cl228 hu p35
    let p50 := of_not_ne (fun hu => cl18 p40 hu p49)
    let p51 := fun hu => cl224 p50 hu
    let p52 := of_not_ne (fun hu => cl30 p48 p51 hu)
    let p53 := fun hu => cl255 p52 hu
    let p54 := of_not_ne (fun hu => cl454 p46 hu p47 p53)
    let p55 := fun hu => cl272 p54 hu
    let p56 := fun hu => cl252 p52 hu
    let p57 := fun hu => cl665 hu p48 p47 p45 p56 p39
    let p58 := fun hu => cl434 hu a2
    let p59 := of_not_ne (fun hu => cl166 p57 p58 hu)
    let p60 := fun hu => cl426 hu p59
    cl146 p38 p55 p60
  have cl686 : col 26 = 1 → col 11 ≠ 0 → col 3 ≠ 1 → col 35 ≠ 2 → col 18 ≠ 2 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl392 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a3)
    let p2 := fun hu => cl334 hu p1
    let p3 := fun hu => cl684 hu a0 p2
    let p4 := of_not_ne (fun hu => cl46 a1 p3 hu)
    let p5 := fun hu => cl449 hu
    let p6 := fun hu => cl395 a0 hu
    let p7 := of_not_ne (fun hu => cl150 p5 p6 hu)
    let p8 := fun hu => cl411 hu p7
    let p9 := fun hu => cl406 hu p1
    let p10 := fun hu => cl680 p8 p9 hu a2 a4 a5
    let p11 := of_not_ne (fun hu => cl66 p2 p10 hu)
    cl291 p4 p11
  have cl687 : col 11 ≠ 1 → col 35 = 0 → col 16 ≠ 0 → col 11 ≠ 0 → col 14 ≠ 1 → col 42 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl666 hu a4 a5)
    let p1 := fun hu => cl673 hu p0 a5
    let p2 := of_not_ne (fun hu => cl46 a3 a0 hu)
    let p3 := fun hu => cl228 hu p2
    let p4 := of_not_ne (fun hu => cl18 p1 hu p3)
    let p5 := fun hu => cl224 p4 hu
    let p6 := fun hu => cl434 hu a5
    let p7 := fun hu => cl406 hu a1
    let p8 := fun hu => cl291 p2 hu
    let p9 := of_not_ne (fun hu => cl66 a2 hu p8)
    let p10 := fun hu => cl446 hu
    let p11 := of_not_ne (fun hu => cl685 hu a4 a5)
    let p12 := of_not_ne (fun hu => cl661 p11 hu)
    let p13 := fun hu => cl264 hu p12
    let p14 := of_not_ne (fun hu => cl34 p10 hu p13)
    let p15 := fun hu => cl215 hu p14
    let p16 := fun hu => cl318 p0 hu
    let p17 := of_not_ne (fun hu => cl680 hu p7 p9 p15 p16 a4)
    let p18 := fun hu => cl143 a1 hu
    let p19 := fun hu => cl200 hu a5
    let p20 := of_not_ne (fun hu => cl518 p17 p8 p18 a3 hu p19)
    let p21 := fun hu => cl426 p20 hu
    let p22 := of_not_ne (fun hu => cl166 hu p6 p21)
    let p23 := fun hu => cl352 hu p22
    let p24 := fun hu => cl391 hu a1
    let p25 := of_not_ne (fun hu => cl679 hu p7 p9 a3 p15 a0 p1 p24 p16 a4 p19)
    let p26 := fun hu => cl266 p25 hu
    let p27 := of_not_ne (fun hu => cl78 p23 p26 hu)
    let p28 := fun hu => cl255 hu p27
    let p29 := of_not_ne (fun hu => cl30 hu p5 p28)
    let p30 := fun hu => cl256 p29 hu
    let p31 := fun hu => cl376 p11 hu
    let p32 := fun hu => cl351 p27 hu
    let p33 := of_not_ne (fun hu => cl110 p31 hu p32)
    let p34 := fun hu => cl398 p33 hu
    let p35 := of_not_ne (fun hu => cl499 p2 p1 p19 hu)
    let p36 := fun hu => cl402 hu p35
    cl114 p30 p34 p36
  have cl689 : col 41 = 0 → col 28 ≠ 1 → col 38 ≠ 2 → col 16 ≠ 1 → col 11 ≠ 0 → col 23 = 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl376 a5 hu
    let p1 := fun hu => cl352 hu a0
    let p2 := of_not_ne (fun hu => cl528 hu a1 p0 a6 p1 a2)
    let p3 := fun hu => cl351 p2 hu
    let p4 := of_not_ne (fun hu => cl469 a5 p3 hu)
    let p5 := fun hu => cl267 hu p2
    let p6 := fun hu => cl424 hu a0
    cl670 p4 p5 p6 a3 a4
  have cl690 : col 11 = 1 → col 11 ≠ 0 → col 14 ≠ 1 → col 42 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl437 a3 hu
    let p1 := fun hu => cl545 a3 hu
    let p2 := of_not_ne (fun hu => cl174 hu p0 p1)
    let p3 := fun hu => cl427 hu p2
    let p4 := of_not_ne (fun hu => cl666 hu a2 a3)
    let p5 := fun hu => cl673 hu p4 a3
    let p6 := fun hu => cl227 hu a0
    let p7 := of_not_ne (fun hu => cl18 p5 p6 hu)
    let p8 := fun hu => cl234 p7 hu
    let p9 := of_not_ne (fun hu => cl154 p3 hu p8)
    let p10 := fun hu => cl401 hu p9
    let p11 := fun hu => cl290 a0 hu
    let p12 := of_not_ne (fun hu => cl685 hu a2 a3)
    let p13 := fun hu => cl689 hu p10 p8 p11 a1 p12 p5
    let p14 := fun hu => cl434 hu a3
    let p15 := of_not_ne (fun hu => cl166 p13 p14 hu)
    let p16 := fun hu => cl354 hu p15
    let p17 := fun hu => cl376 p12 hu
    let p18 := of_not_ne (fun hu => cl528 p16 p10 p17 p5 hu p8)
    let p19 := fun hu => cl253 hu p18
    let p20 := fun hu => cl431 hu a3
    let p21 := fun hu => cl327 p4 hu
    let p22 := of_not_ne (fun hu => cl158 hu p20 p21)
    let p23 := fun hu => cl310 hu p22
    let p24 := fun hu => cl315 hu p15
    let p25 := of_not_ne (fun hu => cl54 p23 hu p24)
    let p26 := fun hu => cl251 hu p25
    let p27 := fun hu => cl225 p7 hu
    cl30 p19 p26 p27
  have cl691 : col 16 ≠ 0 → col 11 ≠ 0 → col 14 ≠ 1 → col 42 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl690 hu a1 a2 a3
    let p1 := of_not_ne (fun hu => cl46 a1 p0 hu)
    let p2 := fun hu => cl291 p1 hu
    let p3 := of_not_ne (fun hu => cl66 a0 hu p2)
    let p4 := fun hu => cl687 p0 hu a0 a1 a2 a3
    let p5 := of_not_ne (fun hu => cl666 hu a2 a3)
    let p6 := fun hu => cl324 p5 hu
    let p7 := of_not_ne (fun hu => cl142 p4 hu p6)
    cl335 p3 p7
  have cl692 : col 11 ≠ 0 → col 14 ≠ 1 → col 42 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl666 hu a1 a2)
    let p1 := fun hu => cl673 hu p0 a2
    let p2 := fun hu => cl690 hu a0 a1 a2
    let p3 := of_not_ne (fun hu => cl46 a0 p2 hu)
    let p4 := fun hu => cl228 hu p3
    let p5 := of_not_ne (fun hu => cl18 p1 hu p4)
    let p6 := of_not_ne (fun hu => cl691 hu a0 a1 a2)
    let p7 := fun hu => cl331 p6 hu
    let p8 := fun hu => cl318 p0 hu
    let p9 := of_not_ne (fun hu => cl74 p7 hu p8)
    cl230 p5 p9
  have cl693 : col 41 = 2 → col 18 ≠ 1 → col 7 ≠ 2 → col 28 ≠ 1 → col 38 ≠ 2 → col 27 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl315 hu a0
    let p1 := fun hu => cl572 hu a1 a6 p0
    let p2 := of_not_ne (fun hu => cl30 hu p1 a2)
    let p3 := fun hu => cl354 hu a0
    let p4 := of_not_ne (fun hu => cl528 p3 a3 a5 a6 hu a4)
    cl253 p2 p4
  have cl694 : col 41 = 0 → col 28 ≠ 1 → col 38 ≠ 2 → col 36 ≠ 2 → col 23 = 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl376 a4 hu
    let p1 := fun hu => cl352 hu a0
    let p2 := of_not_ne (fun hu => cl528 hu a1 p0 a5 p1 a2)
    let p3 := fun hu => cl351 p2 hu
    let p4 := of_not_ne (fun hu => cl469 a4 p3 hu)
    let p5 := fun hu => cl424 hu a0
    let p6 := of_not_ne (fun hu => cl146 p5 hu a3)
    let p7 := fun hu => cl272 hu p6
    let p8 := fun hu => cl267 hu p2
    let p9 := of_not_ne (fun hu => cl38 hu p7 p8)
    cl202 p4 p9
  have cl695 : col 14 ≠ 1 → col 42 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl666 hu a0 a1)
    let p1 := fun hu => cl437 a1 hu
    let p2 := fun hu => cl545 a1 hu
    let p3 := of_not_ne (fun hu => cl174 hu p1 p2)
    let p4 := fun hu => cl427 hu p3
    let p5 := of_not_ne (fun hu => cl692 hu a0 a1)
    let p6 := fun hu => cl190 hu p5
    let p7 := fun hu => cl200 hu a1
    let p8 := of_not_ne (fun hu => cl6 p6 p7 hu)
    let p9 := fun hu => cl198 p8 hu
    let p10 := of_not_ne (fun hu => cl154 p4 hu p9)
    let p11 := fun hu => cl401 hu p10
    let p12 := fun hu => cl195 p8 hu
    let p13 := of_not_ne (fun hu => cl685 hu a0 a1)
    let p14 := fun hu => cl673 hu p0 a1
    let p15 := fun hu => cl694 hu p11 p9 p12 p13 p14
    let p16 := fun hu => cl434 hu a1
    let p17 := of_not_ne (fun hu => cl166 p15 p16 hu)
    let p18 := fun hu => cl315 hu p17
    let p19 := fun hu => cl431 hu a1
    let p20 := of_not_ne (fun hu => cl659 p0 hu p18 p19)
    let p21 := fun hu => cl233 hu p10
    let p22 := of_not_ne (fun hu => cl18 p14 p21 hu)
    let p23 := fun hu => cl225 p22 hu
    let p24 := fun hu => cl376 p13 hu
    let p25 := of_not_ne (fun hu => cl693 p17 hu p23 p11 p9 p24 p14)
    cl75 p20 p25
  have cl696 : col 29 = 2 → col 3 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl405 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu a2 p0)
    let p2 := fun hu => cl220 hu p1
    let p3 := fun hu => cl444 hu
    let p4 := fun hu => cl240 hu a0
    let p5 := of_not_ne (fun hu => cl22 p3 hu p4)
    let p6 := fun hu => cl212 hu p5
    cl14 p2 p6 a1
  have cl697 : col 30 ≠ 2 → col 29 ≠ 2 → col 7 ≠ 1 → col 13 ≠ 2 → col 11 ≠ 2 → col 4 ≠ 0 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl541 hu a0
    let p1 := of_not_ne (fun hu => cl508 hu a1 a0 a2 a4 a5 p0 a3)
    let p2 := fun hu => cl297 hu p1
    let p3 := fun hu => cl495 hu p2 p0
    let p4 := fun hu => cl491 hu a6 a1
    let p5 := of_not_ne (fun hu => cl106 hu p3 p4)
    let p6 := fun hu => cl336 p1 hu
    let p7 := of_not_ne (fun hu => cl142 hu a6 p6)
    cl391 p5 p7
  have cl698 : col 41 ≠ 0 → col 38 ≠ 2 → col 4 ≠ 0 → col 42 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl695 hu a3)
    let p1 := fun hu => cl317 p0 hu
    let p2 := fun hu => cl434 hu a3
    let p3 := of_not_ne (fun hu => cl166 a0 p2 hu)
    let p4 := fun hu => cl315 hu p3
    let p5 := fun hu => cl572 hu p1 a2 p4
    let p6 := fun hu => cl484 hu a2 p5 a1
    let p7 := fun hu => cl437 a3 hu
    let p8 := fun hu => cl545 a3 hu
    let p9 := of_not_ne (fun hu => cl174 hu p7 p8)
    let p10 := fun hu => cl346 hu p9
    let p11 := fun hu => cl427 hu p9
    let p12 := of_not_ne (fun hu => cl154 p11 hu a1)
    let p13 := fun hu => cl401 hu p12
    let p14 := of_not_ne (fun hu => cl114 p6 p13 hu)
    let p15 := fun hu => cl342 hu p14
    let p16 := of_not_ne (fun hu => cl70 p10 hu p15)
    let p17 := fun hu => cl344 p16 hu
    let p18 := fun hu => cl354 hu p3
    let p19 := of_not_ne (fun hu => cl506 p14 hu p5 p18)
    let p20 := fun hu => cl208 hu p19
    let p21 := fun hu => cl486 hu p6 p17 p20 p15
    let p22 := fun hu => cl320 p0 hu
    let p23 := fun hu => cl696 hu p21 p22
    let p24 := fun hu => cl200 hu a3
    let p25 := fun hu => cl499 hu a2 p24 a1
    let p26 := fun hu => cl323 p0 hu
    let p27 := of_not_ne (fun hu => cl697 hu p23 p5 p4 p25 a2 p26)
    let p28 := fun hu => cl550 hu p5 p6 p20 p4 a0
    let p29 := fun hu => cl426 hu p3
    let p30 := of_not_ne (fun hu => cl481 p27 hu p28 p29)
    let p31 := fun hu => cl292 hu p30
    let p32 := of_not_ne (fun hu => cl46 p31 hu p25)
    let p33 := fun hu => cl538 hu p1 p25 a2
    let p34 := fun hu => cl684 p32 hu p33
    let p35 := fun hu => cl491 hu p26 p23
    let p36 := of_not_ne (fun hu => cl106 hu p34 p35)
    let p37 := fun hu => cl233 hu p12
    let p38 := of_not_ne (fun hu => cl18 a2 p37 hu)
    let p39 := fun hu => cl225 p38 hu
    let p40 := of_not_ne (fun hu => cl30 hu p5 p39)
    let p41 := of_not_ne (fun hu => cl452 p40 p31 hu p37 p4)
    let p42 := fun hu => cl336 p41 hu
    let p43 := of_not_ne (fun hu => cl142 hu p26 p42)
    cl391 p36 p43
  have cl700 : col 26 = 1 → col 9 ≠ 1 → col 36 ≠ 2 → col 16 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl447 hu
    let p1 := fun hu => cl368 hu a0
    let p2 := of_not_ne (fun hu => cl86 p0 p1 hu)
    let p3 := fun hu => cl366 p2 hu
    let p4 := fun hu => cl684 hu a0 a3
    let p5 := of_not_ne (fun hu => cl46 hu p4 a4)
    let p6 := fun hu => cl292 p5 hu
    let p7 := fun hu => cl481 hu p6 a1 a2
    let p8 := fun hu => cl305 hu a0
    let p9 := of_not_ne (fun hu => cl492 p3 p7 p8 p6 hu)
    cl541 p9 p7
  have cl701 : col 26 = 0 → col 36 ≠ 0 → col 16 ≠ 0 → col 11 ≠ 2 → col 42 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl391 a0 hu
    let p1 := of_not_ne (fun hu => cl695 hu a4)
    let p2 := fun hu => cl323 p1 hu
    let p3 := of_not_ne (fun hu => cl142 p0 p2 hu)
    let p4 := fun hu => cl336 hu p3
    let p5 := of_not_ne (fun hu => cl66 a2 hu p4)
    let p6 := fun hu => cl290 hu p5
    let p7 := of_not_ne (fun hu => cl46 hu p6 a3)
    let p8 := fun hu => cl304 hu a0
    let p9 := fun hu => cl296 hu p5
    let p10 := of_not_ne (fun hu => cl50 p8 p9 hu)
    let p11 := fun hu => cl303 p10 hu
    let p12 := fun hu => cl200 hu a4
    cl535 p7 p11 a1 p12
  have cl702 : col 26 = 1 → col 36 ≠ 0 → col 16 ≠ 0 → col 11 ≠ 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl684 hu a0 a2
    let p1 := of_not_ne (fun hu => cl46 hu p0 a3)
    let p2 := of_not_ne (fun hu => cl535 p1 hu a1 a4)
    let p3 := fun hu => cl447 hu
    let p4 := fun hu => cl368 hu a0
    let p5 := of_not_ne (fun hu => cl86 p3 p4 hu)
    let p6 := fun hu => cl366 p5 hu
    let p7 := fun hu => cl305 hu a0
    let p8 := fun hu => cl292 p1 hu
    let p9 := of_not_ne (fun hu => cl634 hu p6 p7 p8)
    cl381 p2 p9
  have cl703 : col 17 ≠ 2 → col 23 ≠ 0 → col 3 = 2 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl70 a3 hu a0)
    let p1 := fun hu => cl344 p0 hu
    cl544 a2 p1 a1 a0
  have cl704 : col 23 ≠ 0 → col 38 ≠ 2 → col 4 ≠ 0 → col 42 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl698 hu a1 a2 a3)
    let p1 := fun hu => cl424 hu p0
    let p2 := of_not_ne (fun hu => cl695 hu a3)
    let p3 := fun hu => cl317 p2 hu
    let p4 := fun hu => cl200 hu a3
    let p5 := fun hu => cl499 hu a2 p4 a1
    let p6 := fun hu => cl538 hu p3 p5 a2
    let p7 := fun hu => cl701 hu p1 p6 p5 a3
    let p8 := fun hu => cl702 hu p1 p6 p5 p4
    let p9 := of_not_ne (fun hu => cl106 p7 p8 hu)
    let p10 := fun hu => cl323 p2 hu
    let p11 := of_not_ne (fun hu => cl491 p9 p10 hu)
    let p12 := fun hu => cl320 p2 hu
    let p13 := of_not_ne (fun hu => cl696 p11 hu p12)
    let p14 := fun hu => cl437 a3 hu
    let p15 := fun hu => cl545 a3 hu
    let p16 := of_not_ne (fun hu => cl174 hu p14 p15)
    let p17 := fun hu => cl346 hu p16
    let p18 := of_not_ne (fun hu => cl703 hu a0 p13 p17)
    let p19 := fun hu => cl339 p18 hu
    let p20 := of_not_ne (fun hu => cl94 a0 hu p19)
    let p21 := fun hu => cl342 p18 hu
    let p22 := of_not_ne (fun hu => cl675 a1 p3 hu p21 a2 a3)
    cl377 p20 p22
  have cl705 : col 38 ≠ 2 → col 4 ≠ 0 → col 42 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl698 hu a0 a1 a2)
    let p1 := fun hu => cl437 a2 hu
    let p2 := fun hu => cl545 a2 hu
    let p3 := of_not_ne (fun hu => cl174 hu p1 p2)
    let p4 := fun hu => cl427 hu p3
    let p5 := of_not_ne (fun hu => cl154 p4 hu a0)
    let p6 := fun hu => cl401 hu p5
    let p7 := of_not_ne (fun hu => cl704 hu a0 a1 a2)
    let p8 := of_not_ne (fun hu => cl694 p0 p6 a0 hu p7 a1)
    let p9 := fun hu => cl384 hu p8
    let p10 := fun hu => cl424 hu p0
    let p11 := fun hu => cl200 hu a2
    let p12 := fun hu => cl535 hu p9 p10 p11
    let p13 := fun hu => cl499 hu a1 p11 a0
    let p14 := of_not_ne (fun hu => cl46 p12 hu p13)
    let p15 := fun hu => cl376 p7 hu
    let p16 := fun hu => cl352 hu p0
    let p17 := of_not_ne (fun hu => cl528 hu p6 p15 a1 p16 a0)
    let p18 := fun hu => cl351 p17 hu
    let p19 := of_not_ne (fun hu => cl469 p7 p18 hu)
    let p20 := fun hu => cl267 hu p17
    let p21 := of_not_ne (fun hu => cl670 p19 p20 p10 hu p12)
    cl290 p14 p21
  have cl706 : col 29 = 2 → col 12 ≠ 1 → col 30 ≠ 0 → col 24 ≠ 2 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl449 hu
    let p1 := fun hu => cl411 a0 hu
    let p2 := of_not_ne (fun hu => cl150 p0 hu p1)
    let p3 := fun hu => cl395 hu p2
    let p4 := fun hu => cl408 a0 hu
    let p5 := of_not_ne (fun hu => cl142 hu a4 p4)
    let p6 := fun hu => cl391 hu p5
    cl676 p3 a2 a1 a3 p6
  have cl707 : col 29 ≠ 2 → col 20 = 2 → col 42 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl444 hu
    let p1 := of_not_ne (fun hu => cl695 hu a2)
    let p2 := fun hu => cl320 p1 hu
    let p3 := fun hu => cl458 hu a1 a0
    let p4 := of_not_ne (fun hu => cl632 a2 p3 hu)
    let p5 := fun hu => cl418 hu p4
    let p6 := of_not_ne (fun hu => cl138 p5 p3 hu)
    let p7 := fun hu => cl417 hu p6
    let p8 := of_not_ne (fun hu => cl130 hu p2 p7)
    let p9 := fun hu => cl403 hu p8
    let p10 := of_not_ne (fun hu => cl118 p9 hu a0)
    let p11 := fun hu => cl239 hu p10
    let p12 := fun hu => cl220 hu p8
    let p13 := fun hu => cl446 hu
    let p14 := fun hu => cl264 hu a1
    let p15 := of_not_ne (fun hu => cl34 p13 hu p14)
    let p16 := fun hu => cl215 hu p15
    let p17 := of_not_ne (fun hu => cl14 p12 p16 hu)
    let p18 := fun hu => cl213 p17 hu
    cl22 p0 p11 p18
  have cl708 : col 23 = 0 → col 9 ≠ 2 → col 19 ≠ 0 → col 4 ≠ 0 → col 42 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl705 hu a3 a4)
    let p1 := fun hu => cl234 hu p0
    let p2 := of_not_ne (fun hu => cl18 a3 hu p1)
    let p3 := fun hu => cl224 p2 hu
    let p4 := fun hu => cl449 hu
    let p5 := of_not_ne (fun hu => cl661 a0 hu)
    let p6 := of_not_ne (fun hu => cl707 hu p5 a4)
    let p7 := fun hu => cl411 p6 hu
    let p8 := of_not_ne (fun hu => cl150 p4 hu p7)
    let p9 := fun hu => cl395 hu p8
    let p10 := of_not_ne (fun hu => cl695 hu a4)
    let p11 := fun hu => cl323 p10 hu
    let p12 := fun hu => cl408 p6 hu
    let p13 := of_not_ne (fun hu => cl142 hu p11 p12)
    let p14 := fun hu => cl334 hu p13
    let p15 := fun hu => cl200 hu a4
    let p16 := fun hu => cl198 hu p0
    let p17 := of_not_ne (fun hu => cl6 hu p15 p16)
    let p18 := fun hu => cl190 p17 hu
    let p19 := fun hu => cl227 p2 hu
    let p20 := of_not_ne (fun hu => cl46 p18 p19 hu)
    let p21 := fun hu => cl291 p20 hu
    let p22 := of_not_ne (fun hu => cl66 p14 hu p21)
    let p23 := fun hu => cl296 hu p22
    let p24 := fun hu => cl294 p20 hu
    let p25 := fun hu => cl391 hu p13
    let p26 := of_not_ne (fun hu => cl676 p9 hu p23 p24 p25)
    let p27 := fun hu => cl268 hu p26
    let p28 := of_not_ne (fun hu => cl38 p27 hu a1)
    let p29 := fun hu => cl266 p28 hu
    let p30 := of_not_ne (fun hu => cl78 a2 p29 hu)
    let p31 := fun hu => cl255 hu p30
    let p32 := of_not_ne (fun hu => cl30 hu p3 p31)
    let p33 := fun hu => cl256 p32 hu
    let p34 := fun hu => cl376 a0 hu
    let p35 := fun hu => cl351 p30 hu
    let p36 := of_not_ne (fun hu => cl110 p34 hu p35)
    let p37 := fun hu => cl398 p36 hu
    let p38 := fun hu => cl402 hu p0
    cl114 p33 p37 p38
  have cl709 : col 30 = 0 → col 23 ≠ 0 → col 9 ≠ 2 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl268 hu a0
    let p1 := of_not_ne (fun hu => cl38 p0 hu a2)
    let p2 := fun hu => cl203 hu p1
    let p3 := fun hu => cl385 hu a0
    let p4 := fun hu => cl451 hu
    let p5 := of_not_ne (fun hu => cl102 p3 p4 hu)
    let p6 := fun hu => cl207 hu p5
    let p7 := of_not_ne (fun hu => cl10 hu p2 p6)
    let p8 := fun hu => cl266 p1 hu
    let p9 := of_not_ne (fun hu => cl78 a3 p8 hu)
    let p10 := fun hu => cl351 p9 hu
    cl558 p7 p10 a1
  have cl710 : col 29 = 2 → col 30 ≠ 0 → col 11 = 2 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl408 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu a3 p0)
    let p2 := fun hu => cl334 hu p1
    let p3 := fun hu => cl294 a2 hu
    let p4 := of_not_ne (fun hu => cl706 a0 hu a1 p3 a3)
    let p5 := fun hu => cl296 p4 hu
    let p6 := fun hu => cl291 a2 hu
    cl66 p2 p5 p6
  have cl711 : col 17 = 2 → col 29 ≠ 2 → col 42 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl444 hu
    let p1 := of_not_ne (fun hu => cl695 hu a2)
    let p2 := fun hu => cl320 p1 hu
    let p3 := fun hu => cl437 a2 hu
    let p4 := fun hu => cl348 a0 hu
    let p5 := of_not_ne (fun hu => cl174 hu p3 p4)
    let p6 := fun hu => cl421 hu p5
    let p7 := fun hu => cl339 a0 hu
    let p8 := fun hu => cl623 hu p7
    let p9 := fun hu => cl707 a1 hu a2
    let p10 := of_not_ne (fun hu => cl82 hu p8 p9)
    let p11 := fun hu => cl358 p10 hu
    let p12 := fun hu => cl345 a0 hu
    let p13 := of_not_ne (fun hu => cl126 p11 hu p12)
    let p14 := fun hu => cl413 p13 hu
    let p15 := of_not_ne (fun hu => cl138 p6 p14 hu)
    let p16 := fun hu => cl417 hu p15
    let p17 := of_not_ne (fun hu => cl130 hu p2 p16)
    let p18 := fun hu => cl403 hu p17
    let p19 := of_not_ne (fun hu => cl118 p18 hu a1)
    let p20 := fun hu => cl239 hu p19
    let p21 := fun hu => cl220 hu p17
    let p22 := fun hu => cl677 hu a0
    let p23 := of_not_ne (fun hu => cl14 p21 p22 hu)
    let p24 := fun hu => cl213 p23 hu
    cl22 p0 p20 p24
  have cl713 : col 9 ≠ 2 → col 41 = 0 → col 4 ≠ 0 → col 42 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl437 a3 hu
    let p1 := fun hu => cl545 a3 hu
    let p2 := of_not_ne (fun hu => cl174 hu p0 p1)
    let p3 := fun hu => cl346 hu p2
    let p4 := fun hu => cl352 hu a1
    let p5 := fun hu => cl708 hu a0 p4 a2 a3
    let p6 := fun hu => cl709 hu p5 a0 p4
    let p7 := fun hu => cl200 hu a3
    let p8 := of_not_ne (fun hu => cl705 hu a2 a3)
    let p9 := fun hu => cl198 hu p8
    let p10 := of_not_ne (fun hu => cl6 hu p7 p9)
    let p11 := fun hu => cl190 p10 hu
    let p12 := fun hu => cl234 hu p8
    let p13 := of_not_ne (fun hu => cl18 a2 hu p12)
    let p14 := fun hu => cl227 p13 hu
    let p15 := of_not_ne (fun hu => cl46 p11 p14 hu)
    let p16 := of_not_ne (fun hu => cl695 hu a3)
    let p17 := fun hu => cl323 p16 hu
    let p18 := fun hu => cl710 hu p6 p15 p17
    let p19 := fun hu => cl711 hu p18 a3
    let p20 := of_not_ne (fun hu => cl70 p3 hu p19)
    let p21 := fun hu => cl341 p20 hu
    let p22 := fun hu => cl402 hu p8
    let p23 := of_not_ne (fun hu => cl114 hu p21 p22)
    let p24 := fun hu => cl256 hu p23
    let p25 := fun hu => cl224 p13 hu
    let p26 := of_not_ne (fun hu => cl30 p24 p25 hu)
    let p27 := fun hu => cl456 hu p5 p21 p19
    let p28 := fun hu => cl558 hu p27 p5
    let p29 := of_not_ne (fun hu => cl665 a1 p24 p28 p27 hu p21)
    cl252 p26 p29
  have cl714 : col 9 = 2 → col 4 ≠ 0 → col 42 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl267 a0 hu
    let p1 := fun hu => cl270 a0 hu
    let p2 := fun hu => cl437 a2 hu
    let p3 := fun hu => cl545 a2 hu
    let p4 := of_not_ne (fun hu => cl174 hu p2 p3)
    let p5 := fun hu => cl346 hu p4
    let p6 := fun hu => cl200 hu a2
    let p7 := of_not_ne (fun hu => cl705 hu a1 a2)
    let p8 := fun hu => cl198 hu p7
    let p9 := of_not_ne (fun hu => cl6 hu p6 p8)
    let p10 := fun hu => cl190 p9 hu
    let p11 := fun hu => cl234 hu p7
    let p12 := of_not_ne (fun hu => cl18 a1 hu p11)
    let p13 := fun hu => cl227 p12 hu
    let p14 := of_not_ne (fun hu => cl46 p10 p13 hu)
    let p15 := fun hu => cl291 p14 hu
    let p16 := of_not_ne (fun hu => cl695 hu a2)
    let p17 := fun hu => cl323 p16 hu
    let p18 := fun hu => cl273 a0 hu
    let p19 := fun hu => cl518 hu p15 p17 p10 p18 p6
    let p20 := fun hu => cl711 hu p19 a2
    let p21 := of_not_ne (fun hu => cl70 p5 hu p20)
    let p22 := fun hu => cl341 p21 hu
    let p23 := fun hu => cl402 hu p7
    let p24 := of_not_ne (fun hu => cl114 hu p22 p23)
    let p25 := fun hu => cl256 hu p24
    let p26 := fun hu => cl707 p19 hu a2
    let p27 := fun hu => cl661 hu p26
    let p28 := fun hu => cl338 p21 hu
    let p29 := of_not_ne (fun hu => cl94 p27 p28 hu)
    let p30 := fun hu => cl378 p29 hu
    cl557 p0 p1 p25 p30 p22 p27
  have cl715 : col 4 ≠ 0 → col 42 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl714 hu a0 a1
    let p1 := fun hu => cl713 p0 hu a0 a1
    let p2 := fun hu => cl434 hu a1
    let p3 := of_not_ne (fun hu => cl166 p1 p2 hu)
    let p4 := fun hu => cl354 hu p3
    let p5 := fun hu => cl200 hu a1
    let p6 := of_not_ne (fun hu => cl705 hu a0 a1)
    let p7 := fun hu => cl198 hu p6
    let p8 := of_not_ne (fun hu => cl6 hu p5 p7)
    let p9 := fun hu => cl193 p8 hu
    let p10 := fun hu => cl426 hu p3
    let p11 := of_not_ne (fun hu => cl146 p9 hu p10)
    let p12 := fun hu => cl272 hu p11
    let p13 := of_not_ne (fun hu => cl38 hu p12 p0)
    let p14 := fun hu => cl202 hu p13
    let p15 := fun hu => cl171 hu a1
    let p16 := of_not_ne (fun hu => cl695 hu a1)
    let p17 := fun hu => cl190 p8 hu
    let p18 := fun hu => cl234 hu p6
    let p19 := of_not_ne (fun hu => cl18 a0 hu p18)
    let p20 := fun hu => cl227 p19 hu
    let p21 := of_not_ne (fun hu => cl46 p17 p20 hu)
    let p22 := fun hu => cl291 p21 hu
    let p23 := fun hu => cl315 hu p3
    let p24 := fun hu => cl624 p15 p16 hu p22 p1 p17 p23
    let p25 := fun hu => cl661 hu p24
    let p26 := fun hu => cl437 a1 hu
    let p27 := fun hu => cl545 a1 hu
    let p28 := of_not_ne (fun hu => cl174 hu p26 p27)
    let p29 := fun hu => cl346 hu p28
    let p30 := fun hu => cl323 p16 hu
    let p31 := fun hu => cl518 hu p22 p30 p17 p10 p5
    let p32 := fun hu => cl711 hu p31 a1
    let p33 := of_not_ne (fun hu => cl70 p29 hu p32)
    let p34 := fun hu => cl341 p33 hu
    let p35 := fun hu => cl456 hu p25 p34 p32
    let p36 := of_not_ne (fun hu => cl595 p4 p12 hu p14 p35 p34)
    let p37 := fun hu => cl402 hu p6
    let p38 := of_not_ne (fun hu => cl114 hu p34 p37)
    cl256 p36 p38
  have cl716 : col 23 ≠ 0 → col 17 ≠ 2 → col 42 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl715 hu a2)
    let p1 := fun hu => cl223 p0 hu
    let p2 := fun hu => cl437 a2 hu
    let p3 := fun hu => cl545 a2 hu
    let p4 := of_not_ne (fun hu => cl174 hu p2 p3)
    let p5 := fun hu => cl346 hu p4
    let p6 := of_not_ne (fun hu => cl70 p5 hu a1)
    let p7 := fun hu => cl341 p6 hu
    let p8 := fun hu => cl456 hu a0 p7 a1
    let p9 := fun hu => cl558 hu p8 a0
    let p10 := fun hu => cl229 p0 hu
    let p11 := of_not_ne (fun hu => cl695 hu a2)
    let p12 := fun hu => cl317 p11 hu
    let p13 := of_not_ne (fun hu => cl74 p10 p12 hu)
    let p14 := fun hu => cl309 hu p13
    let p15 := fun hu => cl665 hu p1 p9 p8 p14 p7
    let p16 := fun hu => cl434 hu a2
    let p17 := of_not_ne (fun hu => cl166 p15 p16 hu)
    let p18 := fun hu => cl354 hu p17
    let p19 := of_not_ne (fun hu => cl595 p18 hu p1 p9 p8 p7)
    let p20 := fun hu => cl272 p19 hu
    let p21 := fun hu => cl455 hu p1 p7 p18
    let p22 := of_not_ne (fun hu => cl651 hu p20 p21 p5 p15 p18 p0 p14)
    let p23 := of_not_ne (fun hu => cl557 p18 hu p1 p8 p7 a0)
    let p24 := fun hu => cl124 hu p23
    let p25 := fun hu => cl426 hu p17
    let p26 := of_not_ne (fun hu => cl654 p22 p24 p9 p7 hu p25 p15 p0 p14)
    let p27 := of_not_ne (fun hu => cl110 p21 hu p8)
    let p28 := fun hu => cl333 hu p13
    let p29 := fun hu => cl19 p0 hu
    let p30 := fun hu => cl200 hu a2
    let p31 := of_not_ne (fun hu => cl559 p27 hu p28 p9 p25 p29 p30 p15)
    cl99 p26 p31
  have cl717 : col 23 = 0 → col 42 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl171 hu a1
    let p1 := of_not_ne (fun hu => cl695 hu a1)
    let p2 := of_not_ne (fun hu => cl661 a0 hu)
    let p3 := of_not_ne (fun hu => cl715 hu a1)
    let p4 := fun hu => cl229 p3 hu
    let p5 := fun hu => cl317 p1 hu
    let p6 := of_not_ne (fun hu => cl74 p4 p5 hu)
    let p7 := fun hu => cl333 hu p6
    let p8 := fun hu => cl226 p3 hu
    let p9 := fun hu => cl309 hu p6
    let p10 := of_not_ne (fun hu => cl624 p0 p1 p2 p7 hu p8 p9)
    let p11 := fun hu => cl352 hu p10
    let p12 := fun hu => cl449 hu
    let p13 := of_not_ne (fun hu => cl707 hu p2 a1)
    let p14 := fun hu => cl411 p13 hu
    let p15 := of_not_ne (fun hu => cl150 p12 hu p14)
    let p16 := fun hu => cl395 hu p15
    let p17 := fun hu => cl323 p1 hu
    let p18 := fun hu => cl408 p13 hu
    let p19 := of_not_ne (fun hu => cl142 hu p17 p18)
    let p20 := fun hu => cl334 hu p19
    let p21 := of_not_ne (fun hu => cl66 p20 hu p7)
    let p22 := fun hu => cl296 hu p21
    let p23 := fun hu => cl200 hu a1
    let p24 := of_not_ne (fun hu => cl518 p13 p7 p17 p8 hu p23)
    let p25 := fun hu => cl384 hu p24
    let p26 := fun hu => cl391 hu p19
    let p27 := of_not_ne (fun hu => cl676 p16 hu p22 p25 p26)
    let p28 := fun hu => cl268 hu p27
    let p29 := fun hu => cl273 hu p24
    let p30 := of_not_ne (fun hu => cl38 p28 hu p29)
    let p31 := fun hu => cl266 p30 hu
    let p32 := fun hu => cl223 p3 hu
    let p33 := fun hu => cl313 hu p10
    let p34 := of_not_ne (fun hu => cl54 p33 hu p9)
    let p35 := fun hu => cl251 hu p34
    let p36 := of_not_ne (fun hu => cl30 p32 p35 hu)
    let p37 := fun hu => cl255 p36 hu
    cl78 p11 p31 p37
  have cl718 : col 42 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl715 hu a0)
    let p1 := fun hu => cl226 p0 hu
    let p2 := fun hu => cl717 hu a0
    let p3 := of_not_ne (fun hu => cl716 p2 hu a0)
    let p4 := of_not_ne (fun hu => cl711 p3 hu a0)
    let p5 := fun hu => cl229 p0 hu
    let p6 := of_not_ne (fun hu => cl695 hu a0)
    let p7 := fun hu => cl317 p6 hu
    let p8 := of_not_ne (fun hu => cl74 p5 p7 hu)
    let p9 := fun hu => cl333 hu p8
    let p10 := fun hu => cl323 p6 hu
    let p11 := fun hu => cl200 hu a0
    let p12 := of_not_ne (fun hu => cl518 p4 p9 p10 p1 hu p11)
    let p13 := fun hu => cl273 hu p12
    let p14 := fun hu => cl309 hu p8
    let p15 := fun hu => cl339 p3 hu
    let p16 := of_not_ne (fun hu => cl657 p6 p0 hu p14 a0 p15)
    let p17 := fun hu => cl352 hu p16
    let p18 := fun hu => cl709 hu p2 p13 p17
    let p19 := fun hu => cl710 p4 p18 hu p10
    let p20 := of_not_ne (fun hu => cl46 p1 hu p19)
    let p21 := fun hu => cl408 p4 hu
    let p22 := of_not_ne (fun hu => cl142 hu p10 p21)
    let p23 := fun hu => cl334 hu p22
    let p24 := of_not_ne (fun hu => cl66 p23 hu p9)
    cl290 p20 p24
  have cl719 : col 35 ≠ 1 → col 29 = 2 → col 24 ≠ 2 → col 30 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl408 a1 hu
    let p1 := of_not_ne (fun hu => cl142 hu a0 p0)
    let p2 := fun hu => cl334 hu p1
    let p3 := of_not_ne (fun hu => cl706 a1 hu a3 a2 a0)
    let p4 := fun hu => cl296 p3 hu
    cl66 p2 p4 a4
  have cl720 : col 35 = 1 → col 14 ≠ 0 → col 39 ≠ 1 → col 13 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := of_not_ne (fun hu => cl58 a1 p0 hu)
    let p2 := fun hu => cl335 hu a0
    let p3 := of_not_ne (fun hu => cl66 hu p2 a4)
    let p4 := fun hu => cl331 p3 hu
    cl659 p1 p4 a3 a2
  have cl721 : col 14 ≠ 1 → col 26 ≠ 2 → col 14 ≠ 0 → col 11 ≠ 0 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl445 hu
    let p1 := of_not_ne (fun hu => cl58 a2 a0 hu)
    let p2 := fun hu => cl243 hu p1
    let p3 := of_not_ne (fun hu => cl26 hu p0 p2)
    let p4 := fun hu => cl324 p1 hu
    let p5 := fun hu => cl318 p1 hu
    let p6 := fun hu => cl686 hu a3 a4 p4 p5 a0
    let p7 := of_not_ne (fun hu => cl106 hu p6 a1)
    cl247 p3 p7
  have cl722 : col 3 = 0 → col 32 ≠ 1 → col 34 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl217 a0 hu
    let p1 := of_not_ne (fun hu => cl126 p0 hu a3)
    let p2 := fun hu => cl413 p1 hu
    let p3 := fun hu => cl220 a0 hu
    let p4 := of_not_ne (fun hu => cl130 p3 a1 hu)
    let p5 := fun hu => cl417 p4 hu
    cl138 a2 p2 p5
  have cl723 : col 29 ≠ 2 → col 35 ≠ 1 → col 34 ≠ 0 → col 14 ≠ 0 → col 11 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl491 hu a1 a0
    let p1 := fun hu => cl677 hu a5
    let p2 := of_not_ne (fun hu => cl721 hu p0 a3 a4 p1)
    let p3 := fun hu => cl320 p2 hu
    let p4 := fun hu => cl345 a5 hu
    let p5 := fun hu => cl722 hu p3 a2 p4
    let p6 := of_not_ne (fun hu => cl14 p5 p1 hu)
    let p7 := fun hu => cl222 p6 hu
    let p8 := of_not_ne (fun hu => cl130 hu p3 p7)
    let p9 := fun hu => cl403 hu p8
    let p10 := fun hu => cl444 hu
    let p11 := fun hu => cl213 p6 hu
    let p12 := of_not_ne (fun hu => cl22 p10 hu p11)
    let p13 := fun hu => cl239 p12 hu
    cl118 p9 p13 a0
  have cl724 : col 13 ≠ 2 → col 1 ≠ 1 → col 16 ≠ 2 → col 41 = 0 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl313 hu a3
    let p1 := of_not_ne (fun hu => cl54 p0 hu a0)
    let p2 := fun hu => cl311 p1 hu
    let p3 := fun hu => cl433 a3 hu
    let p4 := fun hu => cl718 hu
    let p5 := of_not_ne (fun hu => cl170 p3 p4 hu)
    let p6 := fun hu => cl432 hu p5
    let p7 := of_not_ne (fun hu => cl158 hu p2 p6)
    let p8 := fun hu => cl325 hu p7
    let p9 := fun hu => cl720 hu p8 p2 a0 a2
    let p10 := fun hu => cl418 hu p7
    let p11 := fun hu => cl201 hu p5
    let p12 := of_not_ne (fun hu => cl6 hu a1 p11)
    let p13 := fun hu => cl190 p12 hu
    let p14 := of_not_ne (fun hu => cl723 hu p9 p10 p8 p13 a5)
    let p15 := of_not_ne (fun hu => cl518 p14 a2 p9 p13 hu a1)
    let p16 := fun hu => cl384 hu p15
    let p17 := fun hu => cl273 hu p15
    let p18 := fun hu => cl352 hu a3
    let p19 := fun hu => cl709 hu a4 p17 p18
    cl719 p9 p14 p16 p19 a2
  have cl725 : col 7 = 1 → col 19 ≠ 0 → col 27 ≠ 1 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl257 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a3)
    let p2 := fun hu => cl397 hu p1
    let p3 := fun hu => cl254 a0 hu
    let p4 := of_not_ne (fun hu => cl78 a1 p3 hu)
    let p5 := fun hu => cl351 p4 hu
    cl110 p2 a2 p5
  have cl726 : col 16 ≠ 2 → col 11 ≠ 0 → col 35 ≠ 1 → col 29 = 2 → col 13 ≠ 2 → col 41 = 0 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl724 a4 hu a0 a5 a6 a7)
    let p1 := fun hu => cl194 p0 hu
    let p2 := fun hu => cl9 p0 hu
    let p3 := fun hu => cl633 hu p1 p2 a1
    let p4 := of_not_ne (fun hu => cl719 a2 a3 p3 hu a0)
    let p5 := fun hu => cl424 hu a5
    let p6 := of_not_ne (fun hu => cl146 p5 p1 hu)
    let p7 := fun hu => cl273 hu p6
    let p8 := fun hu => cl352 hu a5
    cl709 p4 a6 p7 p8
  have cl727 : col 11 ≠ 0 → col 35 ≠ 1 → col 29 = 2 → col 7 = 2 → col 41 = 0 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl313 hu a4
    let p1 := fun hu => cl252 a3 hu
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl308 p2 hu
    let p4 := of_not_ne (fun hu => cl726 hu a0 a1 a2 p1 a4 a5 a6)
    let p5 := fun hu => cl333 p4 hu
    let p6 := of_not_ne (fun hu => cl74 hu p3 p5)
    let p7 := fun hu => cl229 hu p6
    let p8 := fun hu => cl291 hu p4
    let p9 := of_not_ne (fun hu => cl46 a0 hu p8)
    let p10 := fun hu => cl227 hu p9
    let p11 := fun hu => cl225 hu a3
    cl18 p7 p10 p11
  have cl728 : col 35 ≠ 1 → col 29 = 2 → col 7 = 2 → col 41 = 0 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl449 hu
    let p1 := fun hu => cl411 a1 hu
    let p2 := of_not_ne (fun hu => cl150 p0 hu p1)
    let p3 := fun hu => cl395 hu p2
    let p4 := fun hu => cl424 hu a3
    let p5 := of_not_ne (fun hu => cl727 hu a0 a1 a2 a3 a4 a5)
    let p6 := fun hu => cl190 hu p5
    let p7 := fun hu => cl433 a3 hu
    let p8 := fun hu => cl718 hu
    let p9 := of_not_ne (fun hu => cl170 p7 p8 hu)
    let p10 := fun hu => cl201 hu p9
    let p11 := of_not_ne (fun hu => cl6 p6 hu p10)
    let p12 := fun hu => cl194 p11 hu
    let p13 := of_not_ne (fun hu => cl146 p4 p12 hu)
    let p14 := fun hu => cl273 hu p13
    let p15 := fun hu => cl352 hu a3
    let p16 := fun hu => cl709 hu a4 p14 p15
    let p17 := fun hu => cl292 p5 hu
    let p18 := fun hu => cl384 hu p13
    let p19 := of_not_ne (fun hu => cl98 p17 hu p18)
    let p20 := fun hu => cl302 hu p19
    let p21 := fun hu => cl408 a1 hu
    let p22 := of_not_ne (fun hu => cl142 hu a0 p21)
    let p23 := fun hu => cl391 hu p22
    cl676 p3 p16 p20 p18 p23
  have cl729 : col 29 = 2 → col 7 = 2 → col 41 = 0 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl728 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl392 hu p0
    let p2 := fun hu => cl424 hu a2
    let p3 := fun hu => cl313 hu a2
    let p4 := fun hu => cl252 a1 hu
    let p5 := of_not_ne (fun hu => cl54 p3 hu p4)
    let p6 := fun hu => cl311 p5 hu
    let p7 := fun hu => cl433 a2 hu
    let p8 := fun hu => cl718 hu
    let p9 := of_not_ne (fun hu => cl170 p7 p8 hu)
    let p10 := fun hu => cl432 hu p9
    let p11 := of_not_ne (fun hu => cl158 hu p6 p10)
    let p12 := fun hu => cl325 hu p11
    let p13 := fun hu => cl323 hu p0
    let p14 := of_not_ne (fun hu => cl58 p12 p13 hu)
    let p15 := of_not_ne (fun hu => cl659 p14 hu p4 p6)
    let p16 := fun hu => cl229 hu p15
    let p17 := fun hu => cl225 hu a1
    let p18 := of_not_ne (fun hu => cl18 p16 hu p17)
    let p19 := fun hu => cl227 p18 hu
    let p20 := of_not_ne (fun hu => cl720 p0 p12 p6 p4 hu)
    let p21 := fun hu => cl291 hu p20
    let p22 := of_not_ne (fun hu => cl46 hu p19 p21)
    let p23 := fun hu => cl190 hu p22
    let p24 := fun hu => cl201 hu p9
    let p25 := of_not_ne (fun hu => cl6 p23 hu p24)
    let p26 := fun hu => cl194 p25 hu
    let p27 := of_not_ne (fun hu => cl146 p2 p26 hu)
    let p28 := fun hu => cl273 hu p27
    let p29 := fun hu => cl352 hu a2
    let p30 := fun hu => cl709 hu a3 p28 p29
    let p31 := fun hu => cl384 hu p27
    let p32 := fun hu => cl335 hu p0
    let p33 := of_not_ne (fun hu => cl567 p22 hu p31 p32)
    let p34 := fun hu => cl51 p33 hu
    let p35 := fun hu => cl445 hu
    let p36 := fun hu => cl243 hu p14
    let p37 := of_not_ne (fun hu => cl26 hu p35 p36)
    let p38 := fun hu => cl247 p37 hu
    cl676 p1 p30 p34 p31 p38
  have cl730 : col 35 = 1 → col 29 ≠ 2 → col 13 ≠ 2 → col 4 ≠ 2 → col 41 = 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl313 hu a4
    let p1 := of_not_ne (fun hu => cl54 p0 hu a2)
    let p2 := fun hu => cl311 p1 hu
    let p3 := fun hu => cl433 a4 hu
    let p4 := fun hu => cl323 hu a0
    let p5 := fun hu => cl695 p4 hu
    let p6 := of_not_ne (fun hu => cl170 p3 p5 hu)
    let p7 := fun hu => cl432 hu p6
    let p8 := of_not_ne (fun hu => cl158 hu p2 p7)
    let p9 := fun hu => cl325 hu p8
    let p10 := of_not_ne (fun hu => cl58 p9 p4 hu)
    let p11 := of_not_ne (fun hu => cl659 p10 hu a2 p2)
    let p12 := fun hu => cl229 hu p11
    let p13 := of_not_ne (fun hu => cl18 p12 hu a3)
    let p14 := fun hu => cl227 p13 hu
    let p15 := fun hu => cl318 p10 hu
    let p16 := fun hu => cl407 hu a0
    let p17 := of_not_ne (fun hu => cl118 hu p16 a1)
    let p18 := fun hu => cl403 p17 hu
    let p19 := fun hu => cl611 hu p14 p15 p12 p4 p18
    let p20 := fun hu => cl424 hu a4
    let p21 := of_not_ne (fun hu => cl720 a0 p9 p2 a2 hu)
    let p22 := fun hu => cl291 hu p21
    let p23 := of_not_ne (fun hu => cl46 hu p14 p22)
    let p24 := fun hu => cl190 hu p23
    let p25 := fun hu => cl201 hu p6
    let p26 := of_not_ne (fun hu => cl6 p24 hu p25)
    let p27 := fun hu => cl194 p26 hu
    let p28 := of_not_ne (fun hu => cl146 p20 p27 hu)
    let p29 := fun hu => cl384 hu p28
    let p30 := of_not_ne (fun hu => cl98 p19 hu p29)
    let p31 := fun hu => cl273 hu p28
    let p32 := fun hu => cl352 hu a4
    let p33 := fun hu => cl709 hu a5 p31 p32
    let p34 := fun hu => cl601 hu p19 p15 p22 p4 p18
    let p35 := of_not_ne (fun hu => cl122 p33 hu p34)
    cl380 p30 p35
  have cl731 : col 29 = 1 → col 34 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl404 a0 hu
    let p1 := fun hu => cl345 a2 hu
    let p2 := fun hu => cl722 hu p0 a1 p1
    let p3 := fun hu => cl677 hu a2
    let p4 := of_not_ne (fun hu => cl14 p2 p3 hu)
    let p5 := fun hu => cl444 hu
    let p6 := fun hu => cl239 hu a0
    let p7 := of_not_ne (fun hu => cl22 p5 p6 hu)
    cl213 p4 p7
  have cl732 : col 7 = 2 → col 41 = 0 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl313 hu a1
    let p1 := fun hu => cl252 a0 hu
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl311 p2 hu
    let p4 := fun hu => cl433 a1 hu
    let p5 := fun hu => cl718 hu
    let p6 := of_not_ne (fun hu => cl170 p4 p5 hu)
    let p7 := fun hu => cl432 hu p6
    let p8 := of_not_ne (fun hu => cl158 hu p3 p7)
    let p9 := fun hu => cl325 hu p8
    let p10 := fun hu => cl418 hu p8
    let p11 := fun hu => cl731 hu p10 a3
    let p12 := fun hu => cl729 hu a0 a1 a2 a3
    let p13 := of_not_ne (fun hu => cl118 hu p11 p12)
    let p14 := fun hu => cl406 p13 hu
    let p15 := fun hu => cl225 hu a0
    let p16 := fun hu => cl730 hu p12 p1 p15 a1 a2
    let p17 := of_not_ne (fun hu => cl142 p14 p16 hu)
    let p18 := fun hu => cl324 hu p17
    let p19 := of_not_ne (fun hu => cl58 p9 hu p18)
    let p20 := fun hu => cl320 p19 hu
    let p21 := fun hu => cl345 a3 hu
    let p22 := fun hu => cl722 hu p20 p10 p21
    let p23 := fun hu => cl677 hu a3
    let p24 := of_not_ne (fun hu => cl14 p22 p23 hu)
    let p25 := fun hu => cl403 p13 hu
    let p26 := of_not_ne (fun hu => cl130 p25 p20 hu)
    cl222 p24 p26
  have cl733 : col 1 = 1 → col 18 ≠ 2 → col 14 ≠ 1 → col 32 ≠ 0 → col 4 ≠ 0 → col 36 ≠ 0 → col 19 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl191 a0 hu
    let p1 := fun hu => cl611 hu p0 a1 a4 a2 a3
    let p2 := fun hu => cl194 a0 hu
    let p3 := of_not_ne (fun hu => cl146 a5 p2 hu)
    let p4 := fun hu => cl384 hu p3
    let p5 := of_not_ne (fun hu => cl98 p1 hu p4)
    let p6 := fun hu => cl273 hu p3
    let p7 := fun hu => cl709 hu a7 p6 a6
    let p8 := fun hu => cl604 a1 hu p1 a4 a2 a3
    let p9 := of_not_ne (fun hu => cl122 p7 hu p8)
    cl380 p5 p9
  have cl734 : col 14 ≠ 1 → col 14 ≠ 0 → col 32 ≠ 0 → col 29 ≠ 2 → col 38 ≠ 1 → col 4 ≠ 0 → col 1 ≠ 2 → col 36 ≠ 0 → col 19 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl58 a1 a0 hu)
    let p1 := fun hu => cl318 p0 hu
    let p2 := fun hu => cl733 hu p1 a0 a2 a5 a7 a8 a9
    let p3 := of_not_ne (fun hu => cl6 hu p2 a6)
    let p4 := fun hu => cl196 p3 hu
    let p5 := of_not_ne (fun hu => cl154 p4 a4 hu)
    let p6 := fun hu => cl234 hu p5
    let p7 := of_not_ne (fun hu => cl18 a5 hu p6)
    let p8 := fun hu => cl230 p7 hu
    let p9 := of_not_ne (fun hu => cl74 hu p8 p1)
    let p10 := fun hu => cl331 hu p9
    let p11 := fun hu => cl600 hu a3 p1 a0 a2
    let p12 := fun hu => cl190 p3 hu
    let p13 := fun hu => cl227 p7 hu
    let p14 := of_not_ne (fun hu => cl46 p12 p13 hu)
    let p15 := fun hu => cl291 p14 hu
    cl66 p10 p11 p15
  have cl735 : col 39 = 0 → col 32 ≠ 0 → col 29 ≠ 2 → col 41 = 0 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl325 hu a0
    let p1 := fun hu => cl352 hu a3
    let p2 := fun hu => cl339 a5 hu
    let p3 := of_not_ne (fun hu => cl94 a4 hu p2)
    let p4 := fun hu => cl377 p3 hu
    let p5 := fun hu => cl342 a5 hu
    let p6 := fun hu => cl725 hu p1 p4 p5
    let p7 := fun hu => cl732 hu a3 a4 a5
    let p8 := of_not_ne (fun hu => cl30 hu p6 p7)
    let p9 := fun hu => cl256 p8 hu
    let p10 := of_not_ne (fun hu => cl114 p9 hu p5)
    let p11 := fun hu => cl401 p10 hu
    let p12 := fun hu => cl223 hu p8
    let p13 := fun hu => cl430 a0 hu
    let p14 := fun hu => cl711 a5 a2 hu
    let p15 := of_not_ne (fun hu => cl170 p13 p14 hu)
    let p16 := fun hu => cl201 hu p15
    let p17 := fun hu => cl424 hu a3
    let p18 := of_not_ne (fun hu => cl734 hu p0 a1 a2 p11 p12 p16 p17 p1 a4)
    let p19 := fun hu => cl320 p18 hu
    let p20 := fun hu => cl418 hu a0
    let p21 := fun hu => cl345 a5 hu
    let p22 := fun hu => cl722 hu p19 p20 p21
    let p23 := fun hu => cl677 hu a5
    let p24 := of_not_ne (fun hu => cl14 p22 p23 hu)
    let p25 := of_not_ne (fun hu => cl130 a1 p19 hu)
    cl222 p24 p25
  have cl736 : col 32 ≠ 0 → col 29 ≠ 2 → col 41 = 0 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl352 hu a2
    let p1 := fun hu => cl339 a4 hu
    let p2 := of_not_ne (fun hu => cl94 a3 hu p1)
    let p3 := fun hu => cl377 p2 hu
    let p4 := fun hu => cl342 a4 hu
    let p5 := fun hu => cl725 hu p0 p3 p4
    let p6 := fun hu => cl732 hu a2 a3 a4
    let p7 := of_not_ne (fun hu => cl30 hu p5 p6)
    let p8 := fun hu => cl223 hu p7
    let p9 := fun hu => cl735 hu a0 a1 a2 a3 a4
    let p10 := fun hu => cl433 a2 hu
    let p11 := fun hu => cl711 a4 a1 hu
    let p12 := of_not_ne (fun hu => cl170 p10 p11 hu)
    let p13 := fun hu => cl432 hu p12
    let p14 := of_not_ne (fun hu => cl158 p9 hu p13)
    let p15 := fun hu => cl326 hu p14
    let p16 := fun hu => cl256 p7 hu
    let p17 := of_not_ne (fun hu => cl114 p16 hu p4)
    let p18 := fun hu => cl401 p17 hu
    let p19 := fun hu => cl201 hu p12
    let p20 := fun hu => cl424 hu a2
    let p21 := of_not_ne (fun hu => cl734 p15 hu a0 a1 p18 p8 p19 p20 p0 a3)
    let p22 := fun hu => cl316 p21 hu
    let p23 := fun hu => cl313 hu a2
    let p24 := fun hu => cl311 hu p14
    let p25 := of_not_ne (fun hu => cl54 p23 p24 hu)
    let p26 := fun hu => cl309 p25 hu
    let p27 := of_not_ne (fun hu => cl74 p22 hu p26)
    let p28 := fun hu => cl230 hu p27
    let p29 := fun hu => cl733 hu p26 p15 a0 p8 p20 p0 a3
    let p30 := of_not_ne (fun hu => cl6 hu p29 p19)
    let p31 := fun hu => cl196 p30 hu
    let p32 := of_not_ne (fun hu => cl154 p31 p18 hu)
    let p33 := fun hu => cl234 hu p32
    cl18 p8 p28 p33
  have cl737 : col 29 ≠ 2 → col 41 = 0 → col 17 = 2 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl736 hu a0 a1 a3 a2)
    let p1 := fun hu => cl403 hu p0
    let p2 := fun hu => cl415 p0 hu
    let p3 := fun hu => cl731 hu p2 a2
    cl118 p1 p3 a0
  have cl738 : col 1 ≠ 1 → col 26 ≠ 0 → col 18 ≠ 2 → col 14 ≠ 1 → col 29 = 2 → col 38 ≠ 1 → col 4 ≠ 0 → col 1 ≠ 2 → col 19 ≠ 0 → col 23 ≠ 0 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl120 hu a4
    let p1 := of_not_ne (fun hu => cl6 hu a0 a7)
    let p2 := fun hu => cl196 p1 hu
    let p3 := of_not_ne (fun hu => cl154 p2 a5 hu)
    let p4 := fun hu => cl234 hu p3
    let p5 := of_not_ne (fun hu => cl18 a6 hu p4)
    let p6 := fun hu => cl230 p5 hu
    let p7 := of_not_ne (fun hu => cl74 hu p6 a2)
    let p8 := fun hu => cl331 hu p7
    let p9 := fun hu => cl190 p1 hu
    let p10 := fun hu => cl227 p5 hu
    let p11 := of_not_ne (fun hu => cl46 p9 p10 hu)
    let p12 := fun hu => cl291 p11 hu
    let p13 := of_not_ne (fun hu => cl66 p8 hu p12)
    let p14 := of_not_ne (fun hu => cl679 hu p0 p13 p9 a10 p10 a6 a1 a2 a3 a0)
    let p15 := fun hu => cl408 a4 hu
    let p16 := fun hu => cl686 hu p9 a10 p15 a2 a3
    let p17 := fun hu => cl296 hu p13
    let p18 := fun hu => cl294 p11 hu
    let p19 := of_not_ne (fun hu => cl676 p16 hu p17 p18 a1)
    let p20 := of_not_ne (fun hu => cl709 p19 a9 hu a8)
    cl41 p14 p20
  have cl739 : col 14 ≠ 1 → col 14 ≠ 0 → col 29 = 2 → col 38 ≠ 1 → col 4 ≠ 0 → col 1 ≠ 2 → col 36 ≠ 0 → col 19 ≠ 0 → col 23 ≠ 0 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl449 hu
    let p1 := fun hu => cl411 a2 hu
    let p2 := of_not_ne (fun hu => cl150 p0 hu p1)
    let p3 := fun hu => cl395 hu p2
    let p4 := fun hu => cl445 hu
    let p5 := of_not_ne (fun hu => cl58 a1 a0 hu)
    let p6 := fun hu => cl243 hu p5
    let p7 := of_not_ne (fun hu => cl26 hu p4 p6)
    let p8 := fun hu => cl247 p7 hu
    let p9 := fun hu => cl318 p5 hu
    let p10 := of_not_ne (fun hu => cl738 hu p8 p9 a0 a2 a3 a4 a5 a7 a8 a9)
    let p11 := fun hu => cl194 p10 hu
    let p12 := of_not_ne (fun hu => cl146 a6 p11 hu)
    let p13 := fun hu => cl273 hu p12
    let p14 := fun hu => cl709 hu a8 p13 a7
    let p15 := fun hu => cl384 hu p12
    let p16 := of_not_ne (fun hu => cl676 p3 p14 hu p15 p8)
    let p17 := fun hu => cl296 p16 hu
    let p18 := fun hu => cl51 hu p16
    let p19 := fun hu => cl567 hu p18 p15 p17
    let p20 := fun hu => cl191 p10 hu
    let p21 := of_not_ne (fun hu => cl46 p19 p20 hu)
    let p22 := fun hu => cl291 p21 hu
    let p23 := of_not_ne (fun hu => cl66 hu p17 p22)
    let p24 := fun hu => cl331 p23 hu
    let p25 := fun hu => cl228 hu p21
    let p26 := of_not_ne (fun hu => cl18 a4 hu p25)
    let p27 := fun hu => cl230 p26 hu
    cl74 p24 p27 p9
  have cl740 : col 1 = 1 → col 35 ≠ 1 → col 29 = 2 → col 36 ≠ 0 → col 19 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl191 a0 hu
    let p1 := fun hu => cl194 a0 hu
    let p2 := of_not_ne (fun hu => cl146 a3 p1 hu)
    let p3 := fun hu => cl273 hu p2
    let p4 := fun hu => cl709 hu a5 p3 a4
    let p5 := fun hu => cl710 a2 p4 hu a1
    let p6 := of_not_ne (fun hu => cl46 hu p0 p5)
    let p7 := fun hu => cl384 hu p2
    let p8 := of_not_ne (fun hu => cl719 a1 a2 p7 p4 hu)
    let p9 := fun hu => cl69 hu p8
    let p10 := of_not_ne (fun hu => cl567 p6 hu p7 p9)
    let p11 := fun hu => cl449 hu
    let p12 := fun hu => cl411 a2 hu
    let p13 := of_not_ne (fun hu => cl150 p11 hu p12)
    let p14 := fun hu => cl395 hu p13
    let p15 := fun hu => cl408 a2 hu
    let p16 := of_not_ne (fun hu => cl142 hu a1 p15)
    let p17 := fun hu => cl391 hu p16
    let p18 := of_not_ne (fun hu => cl676 p14 p4 hu p7 p17)
    cl51 p10 p18
  have cl741 : col 35 ≠ 1 → col 29 = 2 → col 38 ≠ 1 → col 4 ≠ 0 → col 1 ≠ 2 → col 36 ≠ 0 → col 19 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl740 hu a0 a1 a5 a6 a7
    let p1 := of_not_ne (fun hu => cl6 hu p0 a4)
    let p2 := fun hu => cl190 p1 hu
    let p3 := fun hu => cl196 p1 hu
    let p4 := of_not_ne (fun hu => cl154 p3 a2 hu)
    let p5 := fun hu => cl234 hu p4
    let p6 := of_not_ne (fun hu => cl18 a3 hu p5)
    let p7 := fun hu => cl227 p6 hu
    let p8 := of_not_ne (fun hu => cl46 p2 p7 hu)
    let p9 := of_not_ne (fun hu => cl710 a1 hu p8 a0)
    let p10 := fun hu => cl291 p8 hu
    let p11 := of_not_ne (fun hu => cl518 a1 p10 a0 p2 hu p0)
    let p12 := fun hu => cl273 hu p11
    cl709 p9 a7 p12 a6
  have cl742 : col 41 = 0 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl352 hu a0
    let p1 := fun hu => cl339 a2 hu
    let p2 := of_not_ne (fun hu => cl94 a1 hu p1)
    let p3 := fun hu => cl377 p2 hu
    let p4 := fun hu => cl342 a2 hu
    let p5 := fun hu => cl725 hu p0 p3 p4
    let p6 := fun hu => cl732 hu a0 a1 a2
    let p7 := of_not_ne (fun hu => cl30 hu p5 p6)
    let p8 := fun hu => cl223 hu p7
    let p9 := of_not_ne (fun hu => cl737 hu a0 a2 a1)
    let p10 := fun hu => cl256 p7 hu
    let p11 := of_not_ne (fun hu => cl114 p10 hu p4)
    let p12 := fun hu => cl401 p11 hu
    let p13 := fun hu => cl433 a0 hu
    let p14 := fun hu => cl718 hu
    let p15 := of_not_ne (fun hu => cl170 p13 p14 hu)
    let p16 := fun hu => cl201 hu p15
    let p17 := fun hu => cl424 hu a0
    let p18 := of_not_ne (fun hu => cl741 hu p9 p12 p8 p16 p17 p0 a1)
    let p19 := fun hu => cl323 hu p18
    let p20 := fun hu => cl677 hu a2
    let p21 := of_not_ne (fun hu => cl739 p19 hu p9 p12 p8 p16 p17 p0 a1 p20)
    let p22 := fun hu => cl316 p21 hu
    let p23 := fun hu => cl313 hu a0
    let p24 := fun hu => cl325 p21 hu
    let p25 := fun hu => cl432 hu p15
    let p26 := of_not_ne (fun hu => cl158 p24 hu p25)
    let p27 := fun hu => cl311 hu p26
    let p28 := of_not_ne (fun hu => cl54 p23 p27 hu)
    let p29 := fun hu => cl309 p28 hu
    let p30 := of_not_ne (fun hu => cl74 p22 hu p29)
    let p31 := fun hu => cl230 hu p30
    let p32 := of_not_ne (fun hu => cl18 p8 p31 hu)
    let p33 := fun hu => cl319 p21 hu
    let p34 := fun hu => cl733 hu p29 p19 p33 p8 p17 p0 a1
    let p35 := of_not_ne (fun hu => cl6 hu p34 p16)
    let p36 := fun hu => cl196 p35 hu
    let p37 := of_not_ne (fun hu => cl154 p36 p12 hu)
    cl234 p32 p37
  have cl743 : col 0 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl2 a0 hu a1)
    cl443 p0
  have cl744 : col 5 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl22 hu a0 a1)
    cl444 p0
  have cl745 : col 6 ≠ 0 → col 6 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl26 a0 hu a1)
    cl445 p0
  have cl746 : col 8 ≠ 1 → col 8 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl34 hu a0 a1)
    cl446 p0
  have cl747 : col 21 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl86 hu a0 a1)
    cl447 p0
  have cl748 : col 25 ≠ 0 → col 25 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl102 a0 hu a1)
    cl451 p0
  have cl750 : col 37 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl150 hu a0 a1)
    cl449 p0
  have cl752 : col 42 ≠ 0 → col 42 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl170 a0 hu a1)
    cl718 p0
  have cl753 : col 43 ≠ 0 → col 43 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl174 a0 a1 hu)
    cl619 p0
  have cl754 : col 36 = 1 → col 1 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl628 a0 hu a1 a2)
    cl718 p0
  have cl756 : col 1 ≠ 2 → col 36 ≠ 0 → col 1 ≠ 1 → col 19 ≠ 0 → col 14 ≠ 1 → col 29 = 2 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl339 a7 hu
    let p1 := of_not_ne (fun hu => cl94 a6 hu p0)
    let p2 := fun hu => cl377 p1 hu
    let p3 := fun hu => cl342 a7 hu
    let p4 := fun hu => cl725 hu a3 p2 p3
    let p5 := fun hu => cl742 hu a6 a7
    let p6 := fun hu => cl754 hu a0 p5
    let p7 := of_not_ne (fun hu => cl146 a1 p6 hu)
    let p8 := fun hu => cl426 p7 hu
    let p9 := of_not_ne (fun hu => cl166 p5 hu p8)
    let p10 := fun hu => cl353 hu p9
    let p11 := of_not_ne (fun hu => cl78 a3 p10 hu)
    let p12 := fun hu => cl255 hu p11
    let p13 := of_not_ne (fun hu => cl30 hu p4 p12)
    let p14 := fun hu => cl223 hu p13
    let p15 := of_not_ne (fun hu => cl6 hu a2 a0)
    let p16 := fun hu => cl196 p15 hu
    let p17 := fun hu => cl256 p13 hu
    let p18 := of_not_ne (fun hu => cl114 p17 hu p3)
    let p19 := fun hu => cl401 p18 hu
    let p20 := of_not_ne (fun hu => cl154 p16 p19 hu)
    let p21 := fun hu => cl234 hu p20
    let p22 := of_not_ne (fun hu => cl18 p14 hu p21)
    let p23 := fun hu => cl677 hu a7
    let p24 := of_not_ne (fun hu => cl739 a4 hu a5 p19 p14 a0 a1 a3 a6 p23)
    let p25 := fun hu => cl316 p24 hu
    let p26 := of_not_ne (fun hu => cl552 p11 p4 hu p5)
    let p27 := fun hu => cl309 p26 hu
    let p28 := of_not_ne (fun hu => cl74 p25 hu p27)
    cl230 p22 p28
  have cl757 : col 18 = 0 → col 13 ≠ 2 → col 39 ≠ 0 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl307 hu a0
    let p1 := of_not_ne (fun hu => cl54 p0 hu a1)
    let p2 := fun hu => cl311 p1 hu
    let p3 := fun hu => cl316 hu a0
    let p4 := of_not_ne (fun hu => cl58 p3 a3 hu)
    let p5 := fun hu => cl327 p4 hu
    cl158 a2 p2 p5
  have cl758 : col 36 ≠ 0 → col 1 ≠ 1 → col 19 ≠ 0 → col 14 ≠ 1 → col 29 = 2 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl742 hu a5 a6
    let p1 := of_not_ne (fun hu => cl756 hu a0 a1 a2 a3 a4 a5 a6)
    let p2 := fun hu => cl195 p1 hu
    let p3 := of_not_ne (fun hu => cl146 a0 hu p2)
    let p4 := fun hu => cl425 p3 hu
    let p5 := of_not_ne (fun hu => cl166 p0 p4 hu)
    let p6 := fun hu => cl315 hu p5
    let p7 := fun hu => cl201 p1 hu
    let p8 := of_not_ne (fun hu => cl752 hu p7)
    let p9 := fun hu => cl430 hu p8
    let p10 := fun hu => cl757 hu p6 p9 a3
    let p11 := fun hu => cl339 a6 hu
    let p12 := of_not_ne (fun hu => cl94 a5 hu p11)
    let p13 := fun hu => cl377 p12 hu
    let p14 := fun hu => cl342 a6 hu
    let p15 := fun hu => cl725 hu a2 p13 p14
    let p16 := fun hu => cl436 p8 hu
    let p17 := of_not_ne (fun hu => cl753 p16 hu)
    let p18 := fun hu => cl428 hu p17
    let p19 := fun hu => cl198 p1 hu
    let p20 := of_not_ne (fun hu => cl154 hu p18 p19)
    let p21 := fun hu => cl232 hu p20
    let p22 := fun hu => cl503 hu p15 p21 p6
    let p23 := of_not_ne (fun hu => cl74 p10 p22 hu)
    let p24 := fun hu => cl318 hu p23
    let p25 := of_not_ne (fun hu => cl58 hu a3 p24)
    let p26 := fun hu => cl322 p25 hu
    let p27 := fun hu => cl192 p1 hu
    let p28 := fun hu => cl538 hu p22 p27 p21
    let p29 := fun hu => cl333 hu p23
    let p30 := of_not_ne (fun hu => cl66 p28 hu p29)
    let p31 := fun hu => cl335 p30 hu
    let p32 := fun hu => cl408 a4 hu
    cl142 p26 p31 p32
  have cl759 : col 18 = 2 → col 1 = 2 → col 14 ≠ 1 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl318 hu a0
    let p1 := of_not_ne (fun hu => cl58 hu a2 p0)
    let p2 := fun hu => cl322 p1 hu
    let p3 := of_not_ne (fun hu => cl142 p2 hu a3)
    let p4 := fun hu => cl335 hu p3
    let p5 := fun hu => cl333 hu a0
    let p6 := of_not_ne (fun hu => cl66 hu p4 p5)
    let p7 := fun hu => cl77 hu a0
    let p8 := fun hu => cl192 a1 hu
    let p9 := fun hu => cl201 a1 hu
    let p10 := of_not_ne (fun hu => cl752 hu p9)
    let p11 := fun hu => cl436 p10 hu
    let p12 := of_not_ne (fun hu => cl753 p11 hu)
    let p13 := fun hu => cl428 hu p12
    let p14 := fun hu => cl198 a1 hu
    let p15 := of_not_ne (fun hu => cl154 hu p13 p14)
    let p16 := fun hu => cl232 hu p15
    cl538 p6 p7 p8 p16
  have cl760 : col 18 = 0 → col 39 ≠ 0 → col 11 ≠ 2 → col 9 ≠ 0 → col 36 ≠ 2 → col 19 ≠ 0 → col 14 ≠ 1 → col 26 ≠ 1 → col 41 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl757 a0 hu a1 a6)
    let p1 := fun hu => cl315 p0 hu
    let p2 := of_not_ne (fun hu => cl166 a8 hu p1)
    let p3 := fun hu => cl353 hu p2
    let p4 := of_not_ne (fun hu => cl78 a5 p3 hu)
    let p5 := fun hu => cl267 hu p4
    let p6 := fun hu => cl709 hu a9 p5 a5
    let p7 := fun hu => cl351 p4 hu
    let p8 := fun hu => cl558 hu p7 a9
    let p9 := fun hu => cl316 hu a0
    let p10 := of_not_ne (fun hu => cl58 p9 a6 hu)
    let p11 := fun hu => cl243 hu p10
    let p12 := of_not_ne (fun hu => cl745 hu p11)
    let p13 := fun hu => cl247 p12 hu
    let p14 := of_not_ne (fun hu => cl106 p13 a7 hu)
    let p15 := fun hu => cl369 hu p14
    let p16 := of_not_ne (fun hu => cl747 hu p15)
    let p17 := fun hu => cl365 p16 hu
    let p18 := of_not_ne (fun hu => cl561 p4 hu p8 a4 a2 p17 a8)
    let p19 := fun hu => cl296 hu p18
    let p20 := of_not_ne (fun hu => cl38 a3 hu p5)
    let p21 := fun hu => cl269 p20 hu
    let p22 := of_not_ne (fun hu => cl122 p6 p21 hu)
    let p23 := fun hu => cl381 hu p22
    cl676 a7 p6 p19 p23 p13
  have cl761 : col 1 ≠ 1 → col 19 ≠ 0 → col 14 ≠ 1 → col 29 = 2 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl411 a3 hu
    let p1 := of_not_ne (fun hu => cl750 hu p0)
    let p2 := fun hu => cl395 hu p1
    let p3 := fun hu => cl742 hu a4 a5
    let p4 := of_not_ne (fun hu => cl758 hu a0 a1 a2 a3 a4 a5)
    let p5 := fun hu => cl193 hu p4
    let p6 := of_not_ne (fun hu => cl6 p5 a0 hu)
    let p7 := fun hu => cl201 p6 hu
    let p8 := of_not_ne (fun hu => cl752 hu p7)
    let p9 := fun hu => cl430 hu p8
    let p10 := fun hu => cl192 p6 hu
    let p11 := fun hu => cl271 hu p4
    let p12 := fun hu => cl148 p4 hu
    let p13 := fun hu => cl760 hu p9 p10 p11 p12 a1 a2 p2 p3 a4
    let p14 := fun hu => cl408 a3 hu
    let p15 := fun hu => cl759 hu p6 a2 p14
    let p16 := of_not_ne (fun hu => cl74 p13 hu p15)
    let p17 := fun hu => cl339 a5 hu
    let p18 := of_not_ne (fun hu => cl94 a4 hu p17)
    let p19 := fun hu => cl377 p18 hu
    let p20 := fun hu => cl342 a5 hu
    let p21 := fun hu => cl725 hu a1 p19 p20
    let p22 := fun hu => cl436 p8 hu
    let p23 := of_not_ne (fun hu => cl753 p22 hu)
    let p24 := fun hu => cl428 hu p23
    let p25 := fun hu => cl198 p6 hu
    let p26 := of_not_ne (fun hu => cl154 hu p24 p25)
    let p27 := fun hu => cl232 hu p26
    let p28 := of_not_ne (fun hu => cl503 p16 p21 p27 hu)
    let p29 := fun hu => cl315 p28 hu
    let p30 := of_not_ne (fun hu => cl166 p3 hu p29)
    let p31 := fun hu => cl353 hu p30
    let p32 := of_not_ne (fun hu => cl78 a1 p31 hu)
    let p33 := fun hu => cl332 hu p16
    let p34 := fun hu => cl351 p32 hu
    let p35 := fun hu => cl558 hu p34 a4
    let p36 := of_not_ne (fun hu => cl561 p32 p33 p35 p12 p10 hu p3)
    let p37 := fun hu => cl93 p36 hu
    let p38 := fun hu => cl598 hu p2 p37
    let p39 := fun hu => cl299 hu p36
    let p40 := of_not_ne (fun hu => cl50 p38 p39 hu)
    let p41 := fun hu => cl306 p40 hu
    let p42 := of_not_ne (fun hu => cl541 p36 hu)
    let p43 := fun hu => cl382 hu p4
    let p44 := of_not_ne (fun hu => cl601 p42 p43 p15 p10 a2 hu)
    let p45 := fun hu => cl319 hu p44
    let p46 := fun hu => cl303 p40 hu
    let p47 := fun hu => cl567 hu p38 p46 p33
    let p48 := fun hu => cl677 hu a5
    cl721 a2 p41 p45 p47 p48
  have cl762 : col 11 ≠ 2 → col 14 ≠ 0 → col 18 = 1 → col 38 ≠ 1 → col 11 ≠ 1 → col 1 ≠ 2 → col 7 ≠ 1 → col 19 ≠ 0 → col 14 ≠ 1 → col 29 = 2 → col 41 ≠ 0 → col 23 ≠ 0 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := of_not_ne (fun hu => cl46 hu a4 a0)
    let p1 := fun hu => cl226 hu p0
    let p2 := of_not_ne (fun hu => cl503 a2 a6 p1 hu)
    let p3 := fun hu => cl315 p2 hu
    let p4 := of_not_ne (fun hu => cl166 a10 hu p3)
    let p5 := fun hu => cl353 hu p4
    let p6 := of_not_ne (fun hu => cl78 a7 p5 hu)
    let p7 := fun hu => cl332 hu a2
    let p8 := fun hu => cl351 p6 hu
    let p9 := fun hu => cl558 hu p8 a11
    let p10 := of_not_ne (fun hu => cl739 a8 a1 a9 a3 p1 a5 hu a7 a11 a12)
    let p11 := fun hu => cl148 p10 hu
    let p12 := of_not_ne (fun hu => cl58 a1 a8 hu)
    let p13 := fun hu => cl243 hu p12
    let p14 := of_not_ne (fun hu => cl745 hu p13)
    let p15 := fun hu => cl247 p14 hu
    let p16 := fun hu => cl411 a9 hu
    let p17 := of_not_ne (fun hu => cl750 hu p16)
    let p18 := fun hu => cl395 hu p17
    let p19 := of_not_ne (fun hu => cl106 p15 p18 hu)
    let p20 := fun hu => cl369 hu p19
    let p21 := of_not_ne (fun hu => cl747 hu p20)
    let p22 := fun hu => cl365 p21 hu
    cl561 p6 p7 p9 p11 a0 p22 a10
  have cl763 : col 4 = 0 → col 36 ≠ 1 → col 1 ≠ 2 → col 7 ≠ 1 → col 41 ≠ 0 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl223 a0 hu
    let p1 := of_not_ne (fun hu => cl30 p0 a3 hu)
    let p2 := fun hu => cl255 p1 hu
    let p3 := fun hu => cl252 p1 hu
    let p4 := of_not_ne (fun hu => cl651 a2 a1 hu a5 a4 p2 a0 p3)
    let p5 := of_not_ne (fun hu => cl644 hu a4 a3 a0 p3)
    cl397 p4 p5
  have cl764 : col 18 = 1 → col 18 ≠ 2 → col 4 ≠ 0 → col 1 = 1 → col 7 ≠ 1 → col 19 ≠ 0 → col 14 ≠ 1 → col 29 = 2 → col 41 ≠ 0 → col 23 ≠ 0 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl503 a0 a4 a2 hu)
    let p1 := fun hu => cl315 p0 hu
    let p2 := of_not_ne (fun hu => cl166 a8 hu p1)
    let p3 := fun hu => cl353 hu p2
    let p4 := of_not_ne (fun hu => cl78 a5 p3 hu)
    let p5 := fun hu => cl332 hu a0
    let p6 := fun hu => cl351 p4 hu
    let p7 := fun hu => cl558 hu p6 a9
    let p8 := fun hu => cl230 hu a0
    let p9 := of_not_ne (fun hu => cl18 a2 p8 hu)
    let p10 := fun hu => cl228 p9 hu
    let p11 := fun hu => cl197 a3 hu
    let p12 := fun hu => cl191 a3 hu
    let p13 := fun hu => cl9 a3 hu
    let p14 := of_not_ne (fun hu => cl762 p10 hu a0 p11 p12 p13 a4 a5 a6 a7 a8 a9 a10)
    let p15 := fun hu => cl319 p14 hu
    let p16 := of_not_ne (fun hu => cl733 a3 a1 a6 p15 a2 hu a5 a9)
    let p17 := fun hu => cl148 p16 hu
    let p18 := of_not_ne (fun hu => cl46 hu p12 p10)
    let p19 := fun hu => cl292 p18 hu
    let p20 := fun hu => cl601 hu p19 a1 p10 a6 p15
    let p21 := fun hu => cl541 hu p20
    cl561 p4 p5 p7 p17 p10 p21 a8
  have cl765 : col 9 ≠ 2 → col 26 ≠ 0 → col 24 ≠ 0 → col 9 ≠ 0 → col 19 ≠ 0 → col 26 ≠ 1 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl709 hu a6 a0 a4
    let p1 := of_not_ne (fun hu => cl38 a3 hu a0)
    let p2 := fun hu => cl269 p1 hu
    let p3 := of_not_ne (fun hu => cl122 p0 p2 hu)
    let p4 := fun hu => cl381 hu p3
    let p5 := of_not_ne (fun hu => cl676 a5 p0 hu p4 a1)
    let p6 := of_not_ne (fun hu => cl98 a2 hu p4)
    cl302 p5 p6
  have cl766 : col 18 = 0 → col 4 ≠ 0 → col 38 ≠ 1 → col 1 ≠ 2 → col 19 ≠ 0 → col 14 ≠ 1 → col 29 = 2 → col 41 ≠ 0 → col 23 ≠ 0 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl316 hu a0
    let p1 := of_not_ne (fun hu => cl58 p0 a5 hu)
    let p2 := fun hu => cl243 hu p1
    let p3 := of_not_ne (fun hu => cl745 hu p2)
    let p4 := fun hu => cl247 p3 hu
    let p5 := of_not_ne (fun hu => cl739 a5 p0 a6 a2 a1 a3 hu a4 a8 a9)
    let p6 := fun hu => cl382 hu p5
    let p7 := fun hu => cl271 hu p5
    let p8 := fun hu => cl411 a6 hu
    let p9 := of_not_ne (fun hu => cl750 hu p8)
    let p10 := fun hu => cl395 hu p9
    let p11 := of_not_ne (fun hu => cl765 hu p4 p6 p7 a4 p10 a8)
    let p12 := fun hu => cl267 p11 hu
    let p13 := of_not_ne (fun hu => cl78 a4 hu p12)
    let p14 := fun hu => cl353 p13 hu
    let p15 := of_not_ne (fun hu => cl166 a7 p14 hu)
    let p16 := fun hu => cl315 hu p15
    let p17 := of_not_ne (fun hu => cl757 a0 p16 hu a5)
    let p18 := fun hu => cl435 p15 hu
    let p19 := of_not_ne (fun hu => cl752 hu p18)
    cl430 p17 p19
  have cl767 : col 19 ≠ 2 → col 18 ≠ 0 → col 4 ≠ 0 → col 36 ≠ 1 → col 1 ≠ 2 → col 7 ≠ 1 → col 19 ≠ 0 → col 14 ≠ 1 → col 35 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl78 a6 hu a0)
    let p1 := fun hu => cl266 hu p0
    let p2 := fun hu => cl576 hu p1 a0 a9
    let p3 := of_not_ne (fun hu => cl146 hu a3 p2)
    let p4 := fun hu => cl382 hu p3
    let p5 := fun hu => cl481 hu p4 p1 p2
    let p6 := fun hu => cl353 p0 hu
    let p7 := of_not_ne (fun hu => cl166 a9 p6 hu)
    let p8 := fun hu => cl315 hu p7
    let p9 := fun hu => cl503 hu a5 a2 p8
    let p10 := of_not_ne (fun hu => cl74 a1 p9 hu)
    let p11 := fun hu => cl318 hu p10
    let p12 := of_not_ne (fun hu => cl58 hu a7 p11)
    let p13 := fun hu => cl322 p12 hu
    let p14 := of_not_ne (fun hu => cl142 p13 hu a8)
    let p15 := fun hu => cl335 hu p14
    let p16 := fun hu => cl333 hu p10
    let p17 := of_not_ne (fun hu => cl66 hu p15 p16)
    let p18 := fun hu => cl289 hu p17
    let p19 := fun hu => cl633 hu a3 a4 p18
    let p20 := fun hu => cl671 hu p5 p19 p15 p18
    cl98 p4 p20 p19
  have cl768 : col 19 ≠ 0 → col 14 ≠ 1 → col 29 = 2 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl761 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl194 p0 hu
    let p2 := fun hu => cl9 p0 hu
    let p3 := fun hu => cl339 a4 hu
    let p4 := of_not_ne (fun hu => cl94 a3 hu p3)
    let p5 := fun hu => cl377 p4 hu
    let p6 := fun hu => cl342 a4 hu
    let p7 := fun hu => cl725 hu a0 p5 p6
    let p8 := fun hu => cl742 hu a3 a4
    let p9 := fun hu => cl72 hu a4
    let p10 := fun hu => cl763 hu p1 p2 p7 p8 p9
    let p11 := fun hu => cl197 p0 hu
    let p12 := fun hu => cl677 hu a4
    let p13 := fun hu => cl766 hu p10 p11 p2 a0 a1 a2 p8 a3 p12
    let p14 := fun hu => cl408 a2 hu
    let p15 := of_not_ne (fun hu => cl767 hu p13 p10 p1 p2 p7 a0 a1 p14 p8)
    let p16 := of_not_ne (fun hu => cl552 p15 p7 hu p8)
    let p17 := fun hu => cl309 p16 hu
    let p18 := fun hu => cl764 hu p17 p10 p0 p7 a0 a1 a2 p8 a3 p12
    cl74 p13 p18 p17
  have cl769 : col 36 = 0 → col 16 ≠ 1 → col 24 ≠ 2 → col 11 ≠ 0 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl382 hu a0
    let p1 := of_not_ne (fun hu => cl98 p0 hu a2)
    let p2 := of_not_ne (fun hu => cl671 p1 hu a2 a1 a3)
    let p3 := fun hu => cl387 hu p2
    let p4 := of_not_ne (fun hu => cl748 hu p3)
    let p5 := fun hu => cl205 hu p4
    let p6 := fun hu => cl148 a0 hu
    let p7 := of_not_ne (fun hu => cl481 p2 p0 hu p6)
    let p8 := fun hu => cl203 hu p7
    cl10 p5 p8 a4
  have cl770 : col 4 = 0 → col 18 ≠ 2 → col 1 ≠ 2 → col 2 ≠ 2 → col 19 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl229 a0 hu
    let p1 := of_not_ne (fun hu => cl74 p0 hu a1)
    let p2 := fun hu => cl332 hu p1
    let p3 := fun hu => cl754 hu a2 a5
    let p4 := fun hu => cl226 a0 hu
    let p5 := fun hu => cl633 hu p3 a2 p4
    let p6 := fun hu => cl769 hu p2 p5 p4 a3
    let p7 := of_not_ne (fun hu => cl146 p6 p3 hu)
    let p8 := fun hu => cl273 hu p7
    let p9 := fun hu => cl670 hu p8 p6 p2 p4
    let p10 := of_not_ne (fun hu => cl10 p9 hu a3)
    let p11 := of_not_ne (fun hu => cl576 p7 hu a4 a5)
    cl203 p10 p11
  have cl771 : col 13 = 2 → col 1 ≠ 2 → col 2 ≠ 2 → col 7 ≠ 0 → col 19 ≠ 2 → col 41 ≠ 0 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl252 hu a0
    let p1 := of_not_ne (fun hu => cl30 a3 hu p0)
    let p2 := fun hu => cl257 p1 hu
    let p3 := of_not_ne (fun hu => cl114 hu p2 a6)
    let p4 := fun hu => cl400 p3 hu
    let p5 := fun hu => cl309 a0 hu
    let p6 := fun hu => cl770 hu p5 a1 a2 a4 a5
    let p7 := fun hu => cl224 hu p1
    let p8 := of_not_ne (fun hu => cl18 p6 p7 hu)
    let p9 := fun hu => cl234 p8 hu
    let p10 := of_not_ne (fun hu => cl154 p4 hu p9)
    let p11 := fun hu => cl197 hu p10
    let p12 := of_not_ne (fun hu => cl6 hu p11 a1)
    let p13 := fun hu => cl193 p12 hu
    let p14 := fun hu => cl754 hu a1 a5
    let p15 := of_not_ne (fun hu => cl146 p13 p14 hu)
    let p16 := fun hu => cl273 hu p15
    let p17 := fun hu => cl190 p12 hu
    let p18 := fun hu => cl228 p8 hu
    let p19 := of_not_ne (fun hu => cl46 p17 hu p18)
    let p20 := fun hu => cl290 p19 hu
    let p21 := fun hu => cl670 hu p16 p13 p20 p17
    let p22 := of_not_ne (fun hu => cl10 p21 hu a2)
    let p23 := of_not_ne (fun hu => cl576 p15 hu a4 a5)
    cl203 p22 p23
  have cl772 : col 36 ≠ 0 → col 4 ≠ 0 → col 13 ≠ 2 → col 36 ≠ 1 → col 2 ≠ 2 → col 19 ≠ 2 → col 14 ≠ 1 → col 41 ≠ 0 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl146 a0 a3 hu)
    let p1 := fun hu => cl426 p0 hu
    let p2 := of_not_ne (fun hu => cl166 a7 hu p1)
    let p3 := fun hu => cl314 hu p2
    let p4 := of_not_ne (fun hu => cl54 hu p3 a2)
    let p5 := fun hu => cl307 p4 hu
    let p6 := fun hu => cl384 hu p0
    let p7 := fun hu => cl646 hu p6 a3 a7 a5
    let p8 := of_not_ne (fun hu => cl576 p0 hu a5 a7)
    let p9 := fun hu => cl203 hu p8
    let p10 := of_not_ne (fun hu => cl10 hu p9 a4)
    let p11 := fun hu => cl205 p10 hu
    let p12 := of_not_ne (fun hu => cl748 p11 hu)
    let p13 := fun hu => cl387 p12 hu
    let p14 := of_not_ne (fun hu => cl122 hu p7 p13)
    let p15 := fun hu => cl541 hu p13
    let p16 := of_not_ne (fun hu => cl581 p14 hu p6 p15)
    let p17 := of_not_ne (fun hu => cl571 p16 hu p15)
    let p18 := fun hu => cl249 hu p17
    let p19 := of_not_ne (fun hu => cl745 hu p18)
    let p20 := fun hu => cl241 p19 hu
    let p21 := of_not_ne (fun hu => cl58 p20 a6 hu)
    let p22 := fun hu => cl318 p21 hu
    let p23 := of_not_ne (fun hu => cl74 p5 hu p22)
    let p24 := of_not_ne (fun hu => cl503 p23 hu a1 a2)
    let p25 := fun hu => cl257 p24 hu
    let p26 := of_not_ne (fun hu => cl114 hu p25 a8)
    let p27 := fun hu => cl400 p26 hu
    let p28 := fun hu => cl273 hu p0
    let p29 := fun hu => cl332 hu p23
    let p30 := of_not_ne (fun hu => cl670 p10 p28 a0 p29 hu)
    let p31 := of_not_ne (fun hu => cl535 p30 p6 a0 hu)
    let p32 := fun hu => cl197 p31 hu
    let p33 := fun hu => cl230 hu p23
    let p34 := of_not_ne (fun hu => cl18 a1 p33 hu)
    let p35 := fun hu => cl234 p34 hu
    cl154 p27 p32 p35
  have cl773 : col 4 = 2 → col 38 ≠ 1 → col 7 ≠ 0 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl234 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu a1 p0)
    let p2 := fun hu => cl400 hu p1
    let p3 := fun hu => cl225 a0 hu
    let p4 := of_not_ne (fun hu => cl30 a2 hu p3)
    let p5 := fun hu => cl257 p4 hu
    cl114 p2 p5 a3
  have cl774 : col 18 = 0 → col 13 ≠ 2 → col 14 ≠ 1 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl307 hu a0
    let p1 := of_not_ne (fun hu => cl54 p0 hu a1)
    let p2 := fun hu => cl314 p1 hu
    let p3 := of_not_ne (fun hu => cl166 a3 p2 hu)
    let p4 := of_not_ne (fun hu => cl757 a0 a1 hu a2)
    let p5 := fun hu => cl430 p4 hu
    let p6 := of_not_ne (fun hu => cl752 p5 hu)
    cl435 p3 p6
  have cl775 : col 16 ≠ 1 → col 16 ≠ 2 → col 36 = 0 → col 36 ≠ 1 → col 1 ≠ 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl66 hu a0 a1)
    let p1 := fun hu => cl289 hu p0
    let p2 := fun hu => cl633 hu a3 a4 p1
    cl769 a2 a0 p2 p1 a5
  have cl776 : col 1 ≠ 2 → col 2 ≠ 2 → col 27 ≠ 0 → col 7 ≠ 0 → col 19 ≠ 2 → col 14 ≠ 1 → col 35 ≠ 2 → col 41 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl342 a8 hu
    let p1 := fun hu => cl771 hu a0 a1 a3 a4 a7 p0
    let p2 := fun hu => cl774 hu p1 a5 a7
    let p3 := fun hu => cl754 hu a0 a7
    let p4 := fun hu => cl72 hu a8
    let p5 := fun hu => cl651 a0 p3 a2 p4 a7 a4 hu p1
    let p6 := of_not_ne (fun hu => cl772 hu p5 p1 p3 a1 a4 a5 a7 p0)
    let p7 := fun hu => cl193 hu p6
    let p8 := of_not_ne (fun hu => cl6 p7 hu a0)
    let p9 := fun hu => cl197 p8 hu
    let p10 := fun hu => cl773 hu p9 a3 p0
    let p11 := of_not_ne (fun hu => cl18 p5 hu p10)
    let p12 := fun hu => cl230 p11 hu
    let p13 := of_not_ne (fun hu => cl74 p2 p12 hu)
    let p14 := fun hu => cl318 hu p13
    let p15 := of_not_ne (fun hu => cl58 hu a5 p14)
    let p16 := fun hu => cl322 p15 hu
    let p17 := fun hu => cl333 hu p13
    let p18 := of_not_ne (fun hu => cl775 hu p17 p6 p3 a0 a1)
    let p19 := fun hu => cl335 p18 hu
    cl142 p16 p19 a6
  have cl777 : col 14 ≠ 1 → col 29 = 2 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl768 hu a0 a1 a2 a3)
    let p1 := fun hu => cl349 p0 hu
    let p2 := fun hu => cl339 a3 hu
    let p3 := of_not_ne (fun hu => cl94 a2 hu p2)
    let p4 := fun hu => cl377 p3 hu
    let p5 := of_not_ne (fun hu => cl110 p1 p4 hu)
    let p6 := fun hu => cl210 hu p5
    let p7 := fun hu => cl253 hu p0
    let p8 := fun hu => cl80 p0 hu
    let p9 := fun hu => cl408 a1 hu
    let p10 := fun hu => cl742 hu a2 a3
    let p11 := of_not_ne (fun hu => cl776 hu p6 p1 p7 p8 a0 p9 p10 a3)
    let p12 := fun hu => cl201 p11 hu
    let p13 := of_not_ne (fun hu => cl752 hu p12)
    let p14 := fun hu => cl436 p13 hu
    let p15 := of_not_ne (fun hu => cl753 p14 hu)
    let p16 := fun hu => cl428 hu p15
    let p17 := fun hu => cl198 p11 hu
    let p18 := of_not_ne (fun hu => cl154 hu p16 p17)
    let p19 := fun hu => cl232 hu p18
    let p20 := fun hu => cl342 a3 hu
    let p21 := fun hu => cl773 hu p16 p7 p20
    let p22 := of_not_ne (fun hu => cl18 p19 hu p21)
    let p23 := fun hu => cl230 p22 hu
    let p24 := fun hu => cl759 hu p11 a0 p9
    let p25 := of_not_ne (fun hu => cl74 hu p23 p24)
    let p26 := fun hu => cl224 p22 hu
    let p27 := of_not_ne (fun hu => cl30 p7 p26 hu)
    let p28 := fun hu => cl252 p27 hu
    let p29 := fun hu => cl430 hu p13
    cl757 p25 p28 p29 a0
  have cl778 : col 19 ≠ 2 → col 2 ≠ 2 → col 13 = 2 → col 19 ≠ 1 → col 1 ≠ 2 → col 41 ≠ 0 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl78 hu a3 a0)
    let p1 := fun hu => cl253 hu p0
    cl771 a2 a4 a1 p1 a0 a5 a6
  have cl779 : col 2 ≠ 2 → col 4 ≠ 0 → col 13 = 2 → col 19 ≠ 1 → col 1 ≠ 2 → col 35 ≠ 1 → col 29 = 2 → col 41 ≠ 0 → col 27 ≠ 1 → col 23 ≠ 0 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl778 hu a0 a2 a3 a4 a7 a10)
    let p1 := fun hu => cl80 hu p0
    let p2 := fun hu => cl725 hu p1 a8 a10
    let p3 := fun hu => cl252 hu a2
    let p4 := of_not_ne (fun hu => cl30 hu p2 p3)
    let p5 := fun hu => cl256 p4 hu
    let p6 := of_not_ne (fun hu => cl114 p5 hu a10)
    let p7 := fun hu => cl401 p6 hu
    let p8 := fun hu => cl351 p0 hu
    let p9 := fun hu => cl558 hu p8 a9
    let p10 := of_not_ne (fun hu => cl10 p9 hu a0)
    let p11 := fun hu => cl203 p10 hu
    let p12 := fun hu => cl267 hu p0
    let p13 := of_not_ne (fun hu => cl38 hu p11 p12)
    let p14 := fun hu => cl271 p13 hu
    cl741 a5 a6 p7 a1 a4 p14 p1 a9
  have cl780 : col 29 = 2 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl777 hu a0 a1 a2)
    let p1 := fun hu => cl317 p0 hu
    let p2 := fun hu => cl742 hu a1 a2
    let p3 := fun hu => cl326 p0 hu
    let p4 := fun hu => cl320 p0 hu
    let p5 := fun hu => cl405 a0 hu
    let p6 := of_not_ne (fun hu => cl130 hu p4 p5)
    let p7 := fun hu => cl415 p6 hu
    let p8 := fun hu => cl622 hu p3 p7
    let p9 := of_not_ne (fun hu => cl752 p8 hu)
    let p10 := fun hu => cl435 hu p9
    let p11 := of_not_ne (fun hu => cl166 p2 hu p10)
    let p12 := of_not_ne (fun hu => cl620 p11 p8 p3 hu)
    let p13 := fun hu => cl309 p12 hu
    let p14 := of_not_ne (fun hu => cl74 hu p1 p13)
    let p15 := fun hu => cl229 hu p14
    let p16 := fun hu => cl353 hu p11
    let p17 := fun hu => cl201 hu p9
    let p18 := fun hu => cl323 p0 hu
    let p19 := fun hu => cl339 a2 hu
    let p20 := of_not_ne (fun hu => cl94 a1 hu p19)
    let p21 := fun hu => cl377 p20 hu
    let p22 := fun hu => cl342 a2 hu
    let p23 := of_not_ne (fun hu => cl779 hu p15 p12 p16 p17 p18 a0 p2 p21 a1 p22)
    let p24 := fun hu => cl204 p23 hu
    let p25 := fun hu => cl408 a0 hu
    let p26 := of_not_ne (fun hu => cl142 hu p18 p25)
    let p27 := fun hu => cl391 hu p26
    let p28 := fun hu => cl210 p23 hu
    let p29 := of_not_ne (fun hu => cl110 hu p21 p28)
    let p30 := fun hu => cl397 p29 hu
    let p31 := of_not_ne (fun hu => cl114 p30 hu p22)
    let p32 := fun hu => cl401 p31 hu
    let p33 := fun hu => cl349 hu p29
    let p34 := of_not_ne (fun hu => cl741 p18 a0 p32 p15 p17 hu p33 a1)
    let p35 := fun hu => cl382 hu p34
    let p36 := fun hu => cl271 hu p34
    let p37 := fun hu => cl411 a0 hu
    let p38 := of_not_ne (fun hu => cl750 hu p37)
    let p39 := fun hu => cl395 hu p38
    cl765 p24 p27 p35 p36 p33 p39 a1
  have cl781 : col 32 ≠ 1 → col 32 ≠ 0 → col 34 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl345 a3 hu
    let p1 := fun hu => cl722 hu a0 a2 p0
    let p2 := fun hu => cl677 hu a3
    let p3 := of_not_ne (fun hu => cl130 a1 a0 hu)
    let p4 := fun hu => cl222 hu p3
    cl14 p1 p2 p4
  have cl782 : col 39 = 0 → col 2 = 2 → col 1 ≠ 2 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl204 a1 hu
    let p1 := fun hu => cl325 hu a0
    let p2 := fun hu => cl418 hu a0
    let p3 := fun hu => cl731 hu p2 a4
    let p4 := fun hu => cl780 hu a3 a4
    let p5 := of_not_ne (fun hu => cl118 hu p3 p4)
    let p6 := fun hu => cl403 p5 hu
    let p7 := of_not_ne (fun hu => cl781 hu p6 p2 a4)
    let p8 := fun hu => cl320 hu p7
    let p9 := of_not_ne (fun hu => cl58 p1 p8 hu)
    let p10 := fun hu => cl243 hu p9
    let p11 := of_not_ne (fun hu => cl745 hu p10)
    let p12 := fun hu => cl247 p11 hu
    let p13 := fun hu => cl339 a4 hu
    let p14 := of_not_ne (fun hu => cl94 a3 hu p13)
    let p15 := fun hu => cl377 p14 hu
    let p16 := fun hu => cl210 a1 hu
    let p17 := of_not_ne (fun hu => cl110 hu p15 p16)
    let p18 := fun hu => cl397 p17 hu
    let p19 := fun hu => cl342 a4 hu
    let p20 := of_not_ne (fun hu => cl114 p18 hu p19)
    let p21 := fun hu => cl401 p20 hu
    let p22 := fun hu => cl742 hu a3 a4
    let p23 := fun hu => cl754 hu a2 p22
    let p24 := fun hu => cl349 hu p17
    let p25 := fun hu => cl725 hu p24 p15 p19
    let p26 := fun hu => cl72 hu a4
    let p27 := fun hu => cl763 hu p23 a2 p25 p22 p26
    let p28 := of_not_ne (fun hu => cl734 p8 p1 p6 p4 p21 p27 a2 hu p24 a3)
    let p29 := fun hu => cl382 hu p28
    let p30 := fun hu => cl271 hu p28
    let p31 := fun hu => cl406 p5 hu
    let p32 := fun hu => cl324 p9 hu
    let p33 := of_not_ne (fun hu => cl142 p31 hu p32)
    let p34 := fun hu => cl392 hu p33
    cl765 p0 p12 p29 p30 p24 p34 a3
  have cl783 : col 36 = 0 → col 32 ≠ 0 → col 14 ≠ 1 → col 4 ≠ 0 → col 28 ≠ 0 → col 9 ≠ 2 → col 2 ≠ 0 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl271 hu a0
    let p1 := fun hu => cl382 hu a0
    let p2 := fun hu => cl605 a6 hu p1 a4 a3 a2 a1 a7
    cl38 p0 p2 a5
  have cl784 : col 32 ≠ 0 → col 14 ≠ 1 → col 18 ≠ 2 → col 38 ≠ 1 → col 4 ≠ 0 → col 28 ≠ 0 → col 19 ≠ 0 → col 9 ≠ 2 → col 2 ≠ 0 → col 1 ≠ 2 → col 29 ≠ 2 → col 41 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => cl783 hu a0 a1 a4 a5 a7 a8 a11
    let p1 := of_not_ne (fun hu => cl734 a1 hu a0 a10 a3 a4 a9 p0 a6 a12)
    let p2 := fun hu => cl316 p1 hu
    let p3 := of_not_ne (fun hu => cl74 p2 hu a2)
    let p4 := fun hu => cl230 hu p3
    let p5 := fun hu => cl733 hu a2 a1 a0 a4 p0 a6 a12
    let p6 := of_not_ne (fun hu => cl6 hu p5 a9)
    let p7 := fun hu => cl196 p6 hu
    let p8 := of_not_ne (fun hu => cl154 p7 a3 hu)
    let p9 := fun hu => cl234 hu p8
    cl18 a4 p4 p9
  have cl785 : col 32 = 0 → col 29 ≠ 2 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl403 hu a0
    let p1 := fun hu => cl415 a0 hu
    let p2 := fun hu => cl731 hu p1 a2
    cl118 p0 p2 a1
  have cl786 : col 14 ≠ 1 → col 38 ≠ 1 → col 4 ≠ 0 → col 7 ≠ 1 → col 28 ≠ 0 → col 19 ≠ 0 → col 9 ≠ 2 → col 2 ≠ 0 → col 1 ≠ 2 → col 32 ≠ 0 → col 29 ≠ 2 → col 41 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => cl783 hu a9 a0 a2 a4 a6 a7 a11
    let p1 := fun hu => cl754 hu a8 a11
    let p2 := of_not_ne (fun hu => cl146 p0 p1 hu)
    let p3 := of_not_ne (fun hu => cl784 a9 a0 hu a1 a2 a4 a5 a6 a7 a8 a10 a11 a12)
    let p4 := fun hu => cl309 hu p3
    let p5 := fun hu => cl550 hu a3 a4 a7 p4 a11
    let p6 := fun hu => cl552 hu a3 p4 a11
    cl576 p2 p5 p6 a11
  have cl787 : col 2 = 2 → col 1 ≠ 2 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl339 a3 hu
    let p1 := of_not_ne (fun hu => cl94 a2 hu p0)
    let p2 := fun hu => cl377 p1 hu
    let p3 := fun hu => cl210 a0 hu
    let p4 := of_not_ne (fun hu => cl110 hu p2 p3)
    let p5 := fun hu => cl349 hu p4
    let p6 := fun hu => cl342 a3 hu
    let p7 := fun hu => cl725 hu p5 p2 p6
    let p8 := fun hu => cl397 p4 hu
    let p9 := fun hu => cl12 hu a0
    let p10 := fun hu => cl782 hu a0 a1 a2 a3
    let p11 := of_not_ne (fun hu => cl114 p8 hu p6)
    let p12 := fun hu => cl401 p11 hu
    let p13 := fun hu => cl742 hu a2 a3
    let p14 := fun hu => cl754 hu a1 p13
    let p15 := fun hu => cl72 hu a3
    let p16 := fun hu => cl763 hu p14 a1 p7 p13 p15
    let p17 := fun hu => cl204 a0 hu
    let p18 := fun hu => cl780 hu a2 a3
    let p19 := fun hu => cl785 hu p18 a3
    let p20 := of_not_ne (fun hu => cl786 hu p12 p16 p7 p8 p5 p17 p9 a1 p19 p18 p13 a2)
    let p21 := fun hu => cl326 p20 hu
    let p22 := of_not_ne (fun hu => cl158 p10 p21 hu)
    let p23 := fun hu => cl312 hu p22
    let p24 := fun hu => cl550 hu p7 p8 p9 p23 p13
    let p25 := of_not_ne (fun hu => cl38 hu p24 p17)
    let p26 := fun hu => cl552 hu p7 p23 p13
    let p27 := fun hu => cl576 hu p24 p26 p13
    let p28 := of_not_ne (fun hu => cl146 hu p14 p27)
    cl271 p25 p28
  have cl788 : col 9 ≠ 1 → col 9 ≠ 2 → col 19 ≠ 2 → col 36 ≠ 1 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl38 hu a0 a1)
    let p1 := fun hu => cl271 p0 hu
    let p2 := fun hu => cl576 hu a0 a2 a4
    cl146 p1 a3 p2
  have cl789 : col 9 = 1 → col 28 ≠ 0 → col 7 ≠ 1 → col 4 ≠ 0 → col 13 ≠ 2 → col 35 ≠ 1 → col 29 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl269 a0 hu
    let p1 := of_not_ne (fun hu => cl550 a0 a2 a1 hu a4 a7)
    let p2 := fun hu => cl205 p1 hu
    let p3 := of_not_ne (fun hu => cl748 p2 hu)
    let p4 := fun hu => cl387 p3 hu
    let p5 := of_not_ne (fun hu => cl122 hu p0 p4)
    let p6 := fun hu => cl491 hu a5 a6
    let p7 := fun hu => cl541 hu p4
    let p8 := fun hu => cl571 hu p6 p7
    let p9 := of_not_ne (fun hu => cl697 p4 a6 a2 a4 hu a3 a5)
    let p10 := fun hu => cl294 p9 hu
    cl581 p5 p8 p10 p7
  have cl790 : col 28 ≠ 0 → col 7 ≠ 1 → col 4 ≠ 0 → col 13 ≠ 2 → col 35 ≠ 1 → col 36 ≠ 1 → col 29 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl789 hu a0 a1 a2 a3 a4 a6 a7
    let p1 := fun hu => cl552 hu a1 a3 a7
    let p2 := of_not_ne (fun hu => cl788 p0 hu p1 a5 a7)
    let p3 := fun hu => cl270 p2 hu
    let p4 := of_not_ne (fun hu => cl697 p3 a6 a1 a3 hu a2 a4)
    let p5 := fun hu => cl576 hu p0 p1 a7
    let p6 := fun hu => cl491 hu a4 a6
    let p7 := fun hu => cl541 hu p3
    let p8 := fun hu => cl571 hu p6 p7
    let p9 := of_not_ne (fun hu => cl635 p5 hu a5 p8 a0 a7 a1 a3)
    cl294 p4 p9
  have cl791 : col 30 ≠ 2 → col 7 ≠ 1 → col 4 ≠ 0 → col 13 ≠ 2 → col 35 ≠ 1 → col 36 ≠ 1 → col 29 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl697 a0 a6 a1 a3 hu a2 a4)
    let p1 := fun hu => cl294 p0 hu
    let p2 := fun hu => cl291 p0 hu
    let p3 := of_not_ne (fun hu => cl625 a0 hu p1 a6 p2)
    let p4 := fun hu => cl552 hu a1 a3 a7
    cl646 p3 p1 a5 a7 p4
  have cl792 : col 4 ≠ 0 → col 13 ≠ 2 → col 35 ≠ 1 → col 18 ≠ 1 → col 2 ≠ 2 → col 36 ≠ 1 → col 29 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl572 hu a3 a0 a1
    let p1 := of_not_ne (fun hu => cl791 hu p0 a0 a1 a2 a5 a6 a7)
    let p2 := fun hu => cl387 hu p1
    let p3 := of_not_ne (fun hu => cl748 hu p2)
    let p4 := fun hu => cl205 hu p3
    let p5 := fun hu => cl270 hu p1
    let p6 := fun hu => cl552 hu p0 a1 a7
    let p7 := of_not_ne (fun hu => cl788 hu p5 p6 a5 a7)
    let p8 := fun hu => cl203 hu p7
    cl10 p4 p8 a4
  have cl793 : col 14 = 1 → col 1 ≠ 2 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl742 hu a2 a3
    let p1 := fun hu => cl754 hu a1 p0
    let p2 := fun hu => cl320 a0 hu
    let p3 := fun hu => cl780 hu a2 a3
    let p4 := fun hu => cl785 hu p3 a3
    let p5 := of_not_ne (fun hu => cl781 p2 p4 hu a3)
    let p6 := fun hu => cl418 p5 hu
    let p7 := fun hu => cl326 a0 hu
    let p8 := of_not_ne (fun hu => cl158 p6 p7 hu)
    let p9 := fun hu => cl312 hu p8
    let p10 := fun hu => cl323 a0 hu
    let p11 := fun hu => cl317 a0 hu
    let p12 := fun hu => cl787 hu a1 a2 a3
    let p13 := of_not_ne (fun hu => cl792 hu p9 p10 p11 p12 p1 p3 p0)
    let p14 := fun hu => cl72 hu a3
    let p15 := of_not_ne (fun hu => cl763 p13 p1 a1 hu p0 p14)
    let p16 := fun hu => cl339 a3 hu
    let p17 := of_not_ne (fun hu => cl94 a2 hu p16)
    let p18 := fun hu => cl377 p17 hu
    let p19 := fun hu => cl342 a3 hu
    let p20 := of_not_ne (fun hu => cl725 p15 hu p18 p19)
    let p21 := fun hu => cl349 p20 hu
    let p22 := fun hu => cl80 p20 hu
    cl651 a1 p1 p21 p14 p0 p22 p13 p9
  have cl794 : col 7 = 1 → col 1 ≠ 2 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl787 hu a1 a2 a3
    let p1 := fun hu => cl257 a0 hu
    let p2 := fun hu => cl342 a3 hu
    let p3 := of_not_ne (fun hu => cl114 hu p1 p2)
    let p4 := fun hu => cl397 hu p3
    let p5 := fun hu => cl31 hu a0
    let p6 := fun hu => cl339 a3 hu
    let p7 := of_not_ne (fun hu => cl94 a2 hu p6)
    let p8 := fun hu => cl377 p7 hu
    let p9 := of_not_ne (fun hu => cl725 a0 hu p8 p2)
    let p10 := fun hu => cl80 p9 hu
    let p11 := fun hu => cl793 hu a1 a2 a3
    let p12 := fun hu => cl742 hu a2 a3
    let p13 := of_not_ne (fun hu => cl776 a1 p0 p4 p5 p10 p11 hu p12 a3)
    let p14 := fun hu => cl336 hu p13
    let p15 := fun hu => cl754 hu a1 p12
    let p16 := fun hu => cl72 hu a3
    let p17 := fun hu => cl771 hu a1 p0 p5 p10 p12 p2
    let p18 := fun hu => cl651 a1 p15 p4 p16 p12 p10 hu p17
    let p19 := of_not_ne (fun hu => cl772 hu p18 p17 p15 p0 p10 p11 p12 p2)
    let p20 := of_not_ne (fun hu => cl775 hu p14 p19 p15 a1 p0)
    let p21 := fun hu => cl145 hu p13
    let p22 := fun hu => cl780 hu a2 a3
    let p23 := of_not_ne (fun hu => cl792 p18 p17 p21 hu p0 p15 p22 p12)
    cl332 p20 p23
  have cl795 : col 13 ≠ 2 → col 4 ≠ 0 → col 7 ≠ 1 → col 14 ≠ 1 → col 2 ≠ 2 → col 1 ≠ 2 → col 29 ≠ 2 → col 41 ≠ 0 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl503 hu a2 a1 a0
    let p1 := fun hu => cl754 hu a5 a7
    let p2 := of_not_ne (fun hu => cl792 a1 a0 hu p0 a4 p1 a6 a7)
    let p3 := fun hu => cl335 hu p2
    let p4 := fun hu => cl774 hu a0 a3 a7
    let p5 := of_not_ne (fun hu => cl74 p4 p0 hu)
    let p6 := fun hu => cl333 hu p5
    let p7 := fun hu => cl552 hu a2 a0 a7
    let p8 := of_not_ne (fun hu => cl772 hu a1 a0 p1 a4 p7 a3 a7 a8)
    cl775 p3 p6 p8 p1 a5 a4
  have cl796 : col 1 ≠ 2 → col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl780 hu a1 a2
    let p1 := fun hu => cl785 hu p0 a2
    let p2 := fun hu => cl793 hu a0 a1 a2
    let p3 := fun hu => cl742 hu a1 a2
    let p4 := fun hu => cl754 hu a0 p3
    let p5 := fun hu => cl794 hu a0 a1 a2
    let p6 := fun hu => cl72 hu a2
    let p7 := fun hu => cl763 hu p4 a0 p5 p3 p6
    let p8 := fun hu => cl787 hu a0 a1 a2
    let p9 := fun hu => cl342 a2 hu
    let p10 := of_not_ne (fun hu => cl795 hu p7 p5 p2 p8 a0 p0 p3 p9)
    let p11 := fun hu => cl309 p10 hu
    let p12 := fun hu => cl252 hu p10
    let p13 := of_not_ne (fun hu => cl30 hu p5 p12)
    let p14 := fun hu => cl256 p13 hu
    let p15 := of_not_ne (fun hu => cl114 p14 hu p9)
    let p16 := fun hu => cl401 p15 hu
    let p17 := fun hu => cl253 p13 hu
    let p18 := fun hu => cl315 p10 hu
    let p19 := of_not_ne (fun hu => cl166 p3 hu p18)
    let p20 := fun hu => cl353 hu p19
    let p21 := of_not_ne (fun hu => cl778 hu p8 p10 p20 a0 p3 p9)
    let p22 := fun hu => cl267 hu p21
    let p23 := fun hu => cl351 p21 hu
    let p24 := fun hu => cl558 hu p23 a1
    cl784 p1 p2 p11 p16 p7 p14 p17 p22 p24 a0 p0 p3 a1
  have cl797 : col 13 = 2 → col 24 ≠ 0 → col 7 ≠ 1 → col 39 ≠ 0 → col 36 ≠ 2 → col 11 ≠ 2 → col 32 ≠ 0 → col 29 ≠ 2 → col 41 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl252 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu a2 p0)
    let p2 := fun hu => cl253 p1 hu
    let p3 := fun hu => cl315 a0 hu
    let p4 := of_not_ne (fun hu => cl166 a8 hu p3)
    let p5 := fun hu => cl353 hu p4
    let p6 := of_not_ne (fun hu => cl78 p2 p5 hu)
    let p7 := fun hu => cl309 a0 hu
    let p8 := fun hu => cl312 a0 hu
    let p9 := of_not_ne (fun hu => cl158 a3 hu p8)
    let p10 := fun hu => cl326 hu p9
    let p11 := fun hu => cl600 hu a7 p7 p10 a6
    let p12 := fun hu => cl351 p6 hu
    let p13 := fun hu => cl558 hu p12 a9
    let p14 := fun hu => cl601 hu a1 p7 a5 p10 a6
    let p15 := fun hu => cl541 hu p14
    cl561 p6 p11 p13 a4 a5 p15 a8
  have cl798 : col 36 ≠ 1 → col 7 ≠ 1 → col 1 = 2 → col 32 ≠ 0 → col 29 ≠ 2 → col 41 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl195 a2 hu
    let p1 := of_not_ne (fun hu => cl146 hu a0 p0)
    let p2 := fun hu => cl382 hu p1
    let p3 := fun hu => cl201 a2 hu
    let p4 := of_not_ne (fun hu => cl752 hu p3)
    let p5 := fun hu => cl430 hu p4
    let p6 := fun hu => cl192 a2 hu
    let p7 := fun hu => cl797 hu p2 a1 p5 p0 p6 a3 a4 a5 a6
    let p8 := fun hu => cl436 p4 hu
    let p9 := of_not_ne (fun hu => cl753 p8 hu)
    let p10 := fun hu => cl428 hu p9
    let p11 := fun hu => cl198 a2 hu
    let p12 := of_not_ne (fun hu => cl154 hu p10 p11)
    let p13 := fun hu => cl400 hu p12
    let p14 := fun hu => cl232 hu p12
    let p15 := of_not_ne (fun hu => cl790 p13 a1 p14 p7 hu a0 a4 a5)
    let p16 := fun hu => cl323 hu p15
    let p17 := fun hu => cl757 hu p7 p5 p16
    let p18 := fun hu => cl503 hu a1 p14 p7
    let p19 := fun hu => cl145 p15 hu
    let p20 := fun hu => cl759 hu a2 p16 p19
    cl74 p17 p18 p20
  have cl799 : col 14 ≠ 1 → col 13 ≠ 2 → col 9 ≠ 1 → col 7 ≠ 1 → col 1 = 2 → col 29 ≠ 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl774 hu a1 a0 a6
    let p1 := fun hu => cl201 a4 hu
    let p2 := of_not_ne (fun hu => cl752 hu p1)
    let p3 := fun hu => cl436 p2 hu
    let p4 := of_not_ne (fun hu => cl753 p3 hu)
    let p5 := fun hu => cl428 hu p4
    let p6 := fun hu => cl198 a4 hu
    let p7 := of_not_ne (fun hu => cl154 hu p5 p6)
    let p8 := fun hu => cl232 hu p7
    let p9 := fun hu => cl503 hu a3 p8 a1
    let p10 := of_not_ne (fun hu => cl74 p0 p9 hu)
    let p11 := fun hu => cl333 hu p10
    let p12 := fun hu => cl192 a4 hu
    let p13 := of_not_ne (fun hu => cl501 hu p11 a3 p12 p8 a1)
    let p14 := fun hu => cl292 p13 hu
    let p15 := fun hu => cl195 a4 hu
    let p16 := fun hu => cl481 hu p14 a2 p15
    let p17 := of_not_ne (fun hu => cl508 p11 a5 p16 a3 p12 p8 hu a1)
    cl541 p17 p16
  have cl800 : col 23 ≠ 0 → col 17 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl780 hu a0 a1
    let p1 := of_not_ne (fun hu => cl796 hu a0 a1)
    let p2 := fun hu => cl201 p1 hu
    let p3 := of_not_ne (fun hu => cl752 hu p2)
    let p4 := fun hu => cl436 p3 hu
    let p5 := of_not_ne (fun hu => cl753 p4 hu)
    let p6 := fun hu => cl428 hu p5
    let p7 := fun hu => cl198 p1 hu
    let p8 := of_not_ne (fun hu => cl154 hu p6 p7)
    let p9 := fun hu => cl400 hu p8
    let p10 := fun hu => cl342 a1 hu
    let p11 := of_not_ne (fun hu => cl114 p9 hu p10)
    let p12 := fun hu => cl257 hu p11
    let p13 := fun hu => cl742 hu a0 a1
    let p14 := fun hu => cl785 hu p0 a1
    let p15 := of_not_ne (fun hu => cl798 hu p12 p1 p14 p0 p13 a0)
    let p16 := fun hu => cl425 p15 hu
    let p17 := of_not_ne (fun hu => cl166 p13 p16 hu)
    let p18 := fun hu => cl315 hu p17
    let p19 := fun hu => cl192 p1 hu
    let p20 := fun hu => cl232 hu p8
    let p21 := fun hu => cl272 hu p15
    let p22 := of_not_ne (fun hu => cl799 hu p18 p21 p12 p1 p0 p13)
    let p23 := fun hu => cl323 p22 hu
    let p24 := of_not_ne (fun hu => cl697 hu p0 p12 p18 p19 p20 p23)
    let p25 := fun hu => cl381 hu p24
    let p26 := fun hu => cl147 hu p15
    let p27 := fun hu => cl9 hu p1
    let p28 := fun hu => cl535 hu p25 p26 p27
    let p29 := fun hu => cl195 p1 hu
    let p30 := fun hu => cl503 hu p12 p20 p18
    let p31 := fun hu => cl538 hu p30 p19 p20
    let p32 := fun hu => cl700 hu p21 p29 p31 p19
    let p33 := fun hu => cl491 hu p23 p0
    let p34 := of_not_ne (fun hu => cl106 hu p32 p33)
    let p35 := fun hu => cl391 p34 hu
    let p36 := of_not_ne (fun hu => cl142 p35 p23 hu)
    let p37 := fun hu => cl336 hu p36
    cl501 p28 p37 p12 p19 p20 p18
  have cl801 : col 1 = 2 → col 14 = 1 → col 13 ≠ 2 → col 7 ≠ 1 → col 41 ≠ 0 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl201 a0 hu
    let p1 := of_not_ne (fun hu => cl752 hu p0)
    let p2 := fun hu => cl326 a1 hu
    let p3 := of_not_ne (fun hu => cl622 p1 p2 hu)
    let p4 := fun hu => cl415 hu p3
    let p5 := fun hu => cl320 a1 hu
    let p6 := of_not_ne (fun hu => cl130 p4 p5 hu)
    let p7 := fun hu => cl405 hu p6
    let p8 := fun hu => cl192 a0 hu
    let p9 := fun hu => cl436 p1 hu
    let p10 := of_not_ne (fun hu => cl753 p9 hu)
    let p11 := fun hu => cl428 hu p10
    let p12 := fun hu => cl198 a0 hu
    let p13 := of_not_ne (fun hu => cl154 hu p11 p12)
    let p14 := fun hu => cl232 hu p13
    let p15 := fun hu => cl323 a1 hu
    let p16 := of_not_ne (fun hu => cl697 hu p7 a3 a2 p8 p14 p15)
    let p17 := fun hu => cl381 hu p16
    let p18 := fun hu => cl400 hu p13
    let p19 := of_not_ne (fun hu => cl790 p18 a3 p14 a2 p15 hu p7 a4)
    let p20 := fun hu => cl147 hu p19
    let p21 := fun hu => cl9 hu a0
    let p22 := fun hu => cl535 hu p17 p20 p21
    let p23 := of_not_ne (fun hu => cl501 p22 hu a3 p8 p14 a2)
    let p24 := fun hu => cl789 hu p18 a3 p14 a2 p15 p7 a4
    let p25 := fun hu => cl195 a0 hu
    let p26 := fun hu => cl317 a1 hu
    let p27 := fun hu => cl538 hu p26 p8 p14
    let p28 := fun hu => cl700 hu p24 p25 p27 p8
    let p29 := fun hu => cl491 hu p15 p7
    let p30 := of_not_ne (fun hu => cl106 hu p28 p29)
    let p31 := fun hu => cl391 p30 hu
    let p32 := of_not_ne (fun hu => cl142 p31 p15 hu)
    cl336 p23 p32
  have cl802 : col 14 = 1 → col 13 ≠ 2 → col 7 ≠ 1 → col 41 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl326 a0 hu
    let p1 := fun hu => cl320 a0 hu
    let p2 := of_not_ne (fun hu => cl800 hu a4)
    let p3 := fun hu => cl184 hu p2
    let p4 := of_not_ne (fun hu => cl743 p3 hu)
    let p5 := fun hu => cl180 p4 hu
    let p6 := fun hu => cl801 hu a0 a1 a2 a3 p5
    let p7 := fun hu => cl754 hu p6 a3
    let p8 := fun hu => cl72 hu a4
    let p9 := fun hu => cl763 hu p7 p6 a2 a3 p8
    let p10 := fun hu => cl323 a0 hu
    let p11 := fun hu => cl317 a0 hu
    let p12 := of_not_ne (fun hu => cl792 p9 a1 p10 p11 p5 p7 hu a3)
    let p13 := fun hu => cl405 p12 hu
    let p14 := of_not_ne (fun hu => cl130 hu p1 p13)
    let p15 := fun hu => cl415 p14 hu
    let p16 := fun hu => cl622 hu p0 p15
    let p17 := fun hu => cl620 hu p16 p0 a1
    let p18 := of_not_ne (fun hu => cl752 p16 hu)
    let p19 := fun hu => cl435 hu p18
    cl166 a3 p17 p19
  have cl803 : col 1 ≠ 2 → col 13 ≠ 2 → col 7 ≠ 1 → col 41 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl802 hu a1 a2 a3 a4
    let p1 := fun hu => cl774 hu a1 p0 a3
    let p2 := fun hu => cl754 hu a0 a3
    let p3 := fun hu => cl72 hu a4
    let p4 := fun hu => cl763 hu p2 a0 a2 a3 p3
    let p5 := fun hu => cl503 hu a2 p4 a1
    let p6 := of_not_ne (fun hu => cl74 p1 p5 hu)
    let p7 := fun hu => cl318 hu p6
    let p8 := of_not_ne (fun hu => cl58 hu p0 p7)
    let p9 := fun hu => cl322 p8 hu
    let p10 := fun hu => cl333 hu p6
    let p11 := of_not_ne (fun hu => cl800 hu a4)
    let p12 := fun hu => cl184 hu p11
    let p13 := of_not_ne (fun hu => cl743 p12 hu)
    let p14 := fun hu => cl180 p13 hu
    let p15 := fun hu => cl552 hu a2 a1 a3
    let p16 := fun hu => cl342 a4 hu
    let p17 := of_not_ne (fun hu => cl772 hu p4 a1 p2 p14 p15 p0 a3 p16)
    let p18 := of_not_ne (fun hu => cl775 hu p10 p17 p2 a0 p14)
    let p19 := fun hu => cl335 p18 hu
    let p20 := of_not_ne (fun hu => cl795 a1 p4 a2 p0 p14 a0 hu a3 p16)
    let p21 := fun hu => cl408 p20 hu
    cl142 p9 p19 p21
  have cl804 : col 13 ≠ 2 → col 7 ≠ 1 → col 17 = 2 → col 41 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl802 hu a0 a1 a3 a2
    let p1 := of_not_ne (fun hu => cl803 hu a0 a1 a3 a2)
    let p2 := fun hu => cl201 p1 hu
    let p3 := of_not_ne (fun hu => cl752 hu p2)
    let p4 := fun hu => cl436 p3 hu
    let p5 := of_not_ne (fun hu => cl753 p4 hu)
    let p6 := fun hu => cl428 hu p5
    let p7 := fun hu => cl198 p1 hu
    let p8 := of_not_ne (fun hu => cl154 hu p6 p7)
    let p9 := fun hu => cl400 hu p8
    let p10 := fun hu => cl232 hu p8
    let p11 := fun hu => cl774 hu a0 p0 a3
    let p12 := fun hu => cl503 hu a1 p10 a0
    let p13 := of_not_ne (fun hu => cl74 p11 p12 hu)
    let p14 := of_not_ne (fun hu => cl759 p13 p1 p0 hu)
    let p15 := fun hu => cl145 hu p14
    let p16 := fun hu => cl408 hu p14
    let p17 := fun hu => cl789 hu p9 a1 p10 a0 p15 p16 a3
    cl799 p0 a0 p17 a1 p1 p16 a3
  have cl805 : col 7 ≠ 1 → col 41 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl800 hu a2)
    let p1 := fun hu => cl376 p0 hu
    let p2 := of_not_ne (fun hu => cl804 hu a0 a2 a1)
    let p3 := fun hu => cl252 hu p2
    let p4 := of_not_ne (fun hu => cl30 hu a0 p3)
    let p5 := fun hu => cl256 p4 hu
    let p6 := fun hu => cl342 a2 hu
    let p7 := of_not_ne (fun hu => cl114 p5 hu p6)
    let p8 := fun hu => cl398 hu p7
    let p9 := fun hu => cl253 p4 hu
    let p10 := fun hu => cl315 p2 hu
    let p11 := of_not_ne (fun hu => cl166 a1 hu p10)
    let p12 := fun hu => cl353 hu p11
    let p13 := of_not_ne (fun hu => cl78 p9 p12 hu)
    let p14 := fun hu => cl351 p13 hu
    cl110 p1 p8 p14
  have cl806 : col 1 = 2 → col 38 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl201 a0 hu
    let p1 := of_not_ne (fun hu => cl752 hu p0)
    let p2 := fun hu => cl436 p1 hu
    let p3 := fun hu => cl198 a0 hu
    let p4 := of_not_ne (fun hu => cl154 a1 hu p3)
    let p5 := fun hu => cl428 p4 hu
    cl753 p2 p5
  have cl807 : col 4 = 0 → col 24 ≠ 0 → col 30 ≠ 2 → col 36 ≠ 1 → col 18 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl226 a0 hu
    let p1 := fun hu => cl633 hu a3 a5 p0
    let p2 := of_not_ne (fun hu => cl98 a1 hu p1)
    let p3 := fun hu => cl229 a0 hu
    let p4 := of_not_ne (fun hu => cl74 p3 hu a4)
    let p5 := fun hu => cl332 hu p4
    cl671 p2 a2 p1 p5 p0
  have cl808 : col 19 = 2 → col 36 ≠ 1 → col 18 ≠ 2 → col 7 = 1 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl800 hu a4)
    let p1 := fun hu => cl351 a0 hu
    let p2 := of_not_ne (fun hu => cl469 p0 p1 hu)
    let p3 := fun hu => cl202 p2 hu
    let p4 := fun hu => cl267 hu a0
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl269 p5 hu
    let p7 := fun hu => cl205 p2 hu
    let p8 := of_not_ne (fun hu => cl748 p7 hu)
    let p9 := fun hu => cl387 p8 hu
    let p10 := of_not_ne (fun hu => cl122 hu p6 p9)
    let p11 := fun hu => cl379 hu p10
    let p12 := fun hu => cl257 a3 hu
    let p13 := fun hu => cl342 a4 hu
    let p14 := of_not_ne (fun hu => cl114 hu p12 p13)
    let p15 := fun hu => cl400 p14 hu
    let p16 := fun hu => cl806 hu p15
    let p17 := fun hu => cl807 hu p11 p9 a1 a2 p16
    let p18 := fun hu => cl224 hu a3
    let p19 := of_not_ne (fun hu => cl18 p17 p18 hu)
    let p20 := fun hu => cl31 hu a3
    let p21 := of_not_ne (fun hu => cl773 p19 hu p20 p13)
    let p22 := fun hu => cl197 hu p21
    let p23 := of_not_ne (fun hu => cl6 hu p22 p16)
    let p24 := fun hu => cl190 p23 hu
    let p25 := fun hu => cl228 p19 hu
    let p26 := of_not_ne (fun hu => cl46 p24 hu p25)
    let p27 := fun hu => cl193 p23 hu
    let p28 := of_not_ne (fun hu => cl670 p2 p4 p27 hu p24)
    cl290 p26 p28
  have cl809 : col 13 = 2 → col 41 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl800 hu a2)
    let p1 := fun hu => cl184 hu p0
    let p2 := of_not_ne (fun hu => cl743 p1 hu)
    let p3 := fun hu => cl180 p2 hu
    let p4 := of_not_ne (fun hu => cl805 hu a1 a2)
    let p5 := fun hu => cl31 hu p4
    let p6 := fun hu => cl315 a0 hu
    let p7 := of_not_ne (fun hu => cl166 a1 hu p6)
    let p8 := fun hu => cl425 hu p7
    let p9 := fun hu => cl309 a0 hu
    let p10 := fun hu => cl808 hu p8 p9 p4 a2
    let p11 := fun hu => cl342 a2 hu
    let p12 := of_not_ne (fun hu => cl771 a0 hu p3 p5 p10 a1 p11)
    let p13 := fun hu => cl257 p4 hu
    let p14 := of_not_ne (fun hu => cl114 hu p13 p11)
    let p15 := fun hu => cl400 p14 hu
    cl806 p12 p15
  have cl810 : col 18 ≠ 2 → col 41 ≠ 0 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl805 hu a1 a2)
    let p1 := fun hu => cl251 p0 hu
    let p2 := fun hu => cl809 hu a1 a2
    let p3 := of_not_ne (fun hu => cl54 hu p1 p2)
    let p4 := fun hu => cl307 p3 hu
    let p5 := of_not_ne (fun hu => cl74 p4 hu a0)
    let p6 := fun hu => cl332 hu p5
    let p7 := fun hu => cl257 p0 hu
    let p8 := fun hu => cl342 a2 hu
    let p9 := of_not_ne (fun hu => cl114 hu p7 p8)
    let p10 := fun hu => cl400 p9 hu
    let p11 := fun hu => cl806 hu p10
    let p12 := fun hu => cl754 hu p11 a1
    let p13 := of_not_ne (fun hu => cl800 hu a2)
    let p14 := fun hu => cl376 p13 hu
    let p15 := fun hu => cl72 hu a2
    let p16 := fun hu => cl808 hu p12 a0 p0 a2
    let p17 := fun hu => cl651 p11 p12 p14 p15 a1 p16 hu p2
    let p18 := fun hu => cl184 hu p13
    let p19 := of_not_ne (fun hu => cl743 p18 hu)
    let p20 := fun hu => cl180 p19 hu
    let p21 := fun hu => cl317 hu p5
    let p22 := of_not_ne (fun hu => cl772 hu p17 p2 p12 p20 p16 p21 a1 p8)
    let p23 := of_not_ne (fun hu => cl775 p6 hu p22 p12 p11 p20)
    let p24 := fun hu => cl31 hu p0
    let p25 := of_not_ne (fun hu => cl776 p11 p20 p14 p24 p16 p21 hu a1 a2)
    cl336 p23 p25
  have cl811 : col 41 ≠ 0 → col 17 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl800 hu a1)
    let p1 := of_not_ne (fun hu => cl805 hu a0 a1)
    let p2 := of_not_ne (fun hu => cl810 hu a0 a1)
    let p3 := fun hu => cl77 hu p2
    let p4 := fun hu => cl809 hu a0 a1
    let p5 := of_not_ne (fun hu => cl572 p1 p3 hu p4)
    let p6 := fun hu => cl232 p5 hu
    let p7 := fun hu => cl806 hu p6
    let p8 := fun hu => cl754 hu p7 a0
    let p9 := fun hu => cl376 p0 hu
    let p10 := fun hu => cl72 hu a1
    let p11 := of_not_ne (fun hu => cl651 p7 p8 p9 p10 a0 hu p5 p4)
    let p12 := fun hu => cl351 p11 hu
    let p13 := of_not_ne (fun hu => cl469 p0 p12 hu)
    let p14 := fun hu => cl205 p13 hu
    let p15 := of_not_ne (fun hu => cl748 p14 hu)
    let p16 := fun hu => cl387 p15 hu
    let p17 := fun hu => cl202 p13 hu
    let p18 := fun hu => cl267 hu p11
    let p19 := of_not_ne (fun hu => cl38 p17 hu p18)
    let p20 := fun hu => cl269 p19 hu
    let p21 := fun hu => cl226 p5 hu
    let p22 := fun hu => cl633 hu p8 p7 p21
    cl647 p16 p20 p22 a0 p5 p4
  have cl812 : col 19 = 2 → col 7 ≠ 1 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl800 hu a2)
    let p1 := fun hu => cl376 p0 hu
    let p2 := fun hu => cl351 a0 hu
    let p3 := of_not_ne (fun hu => cl110 p1 hu p2)
    let p4 := fun hu => cl255 hu a0
    let p5 := of_not_ne (fun hu => cl30 hu a1 p4)
    let p6 := fun hu => cl256 p5 hu
    let p7 := fun hu => cl342 a2 hu
    let p8 := of_not_ne (fun hu => cl114 p6 hu p7)
    cl398 p3 p8
  have cl813 : col 36 = 2 → col 29 = 2 → col 35 ≠ 1 → col 16 ≠ 2 → col 9 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl273 hu a0
    let p1 := of_not_ne (fun hu => cl38 hu a4 p0)
    let p2 := fun hu => cl384 hu a0
    let p3 := of_not_ne (fun hu => cl719 a2 a1 p2 hu a3)
    cl268 p1 p3
  have cl814 : col 18 = 2 → col 13 ≠ 2 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl811 hu a2)
    let p1 := fun hu => cl424 hu p0
    let p2 := fun hu => cl313 hu p0
    let p3 := of_not_ne (fun hu => cl54 p2 hu a1)
    let p4 := fun hu => cl311 p3 hu
    let p5 := fun hu => cl433 p0 hu
    let p6 := of_not_ne (fun hu => cl752 p5 hu)
    let p7 := fun hu => cl432 hu p6
    let p8 := of_not_ne (fun hu => cl158 hu p4 p7)
    let p9 := fun hu => cl325 hu p8
    let p10 := fun hu => cl318 hu a0
    let p11 := of_not_ne (fun hu => cl58 p9 hu p10)
    let p12 := fun hu => cl320 p11 hu
    let p13 := fun hu => cl418 hu p8
    let p14 := of_not_ne (fun hu => cl781 p12 hu p13 a2)
    let p15 := of_not_ne (fun hu => cl785 p14 hu a2)
    let p16 := fun hu => cl333 hu a0
    let p17 := fun hu => cl720 hu p9 p4 a1 p16
    let p18 := fun hu => cl352 hu p0
    let p19 := fun hu => cl251 hu p3
    let p20 := fun hu => cl812 hu p19 a2
    let p21 := of_not_ne (fun hu => cl78 p18 hu p20)
    let p22 := fun hu => cl266 hu p21
    let p23 := fun hu => cl813 hu p15 p17 p16 p22
    let p24 := of_not_ne (fun hu => cl146 p1 hu p23)
    let p25 := fun hu => cl194 hu p24
    let p26 := fun hu => cl201 hu p6
    let p27 := of_not_ne (fun hu => cl6 hu p25 p26)
    let p28 := of_not_ne (fun hu => cl518 p15 p16 p17 hu p23 p25)
    cl190 p27 p28
  have cl815 : col 16 ≠ 2 → col 36 = 1 → col 13 ≠ 2 → col 17 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl811 hu a3)
    let p1 := fun hu => cl313 hu p0
    let p2 := of_not_ne (fun hu => cl54 p1 hu a2)
    let p3 := fun hu => cl308 p2 hu
    let p4 := fun hu => cl814 hu a2 a3
    let p5 := of_not_ne (fun hu => cl74 hu p3 p4)
    let p6 := fun hu => cl316 hu p5
    let p7 := fun hu => cl311 p2 hu
    let p8 := fun hu => cl720 hu p6 p7 a2 a0
    let p9 := fun hu => cl433 p0 hu
    let p10 := of_not_ne (fun hu => cl752 p9 hu)
    let p11 := fun hu => cl432 hu p10
    let p12 := of_not_ne (fun hu => cl158 hu p7 p11)
    let p13 := fun hu => cl418 hu p12
    let p14 := fun hu => cl194 hu a1
    let p15 := fun hu => cl201 hu p10
    let p16 := of_not_ne (fun hu => cl6 hu p14 p15)
    let p17 := fun hu => cl190 p16 hu
    let p18 := of_not_ne (fun hu => cl723 hu p8 p13 p6 p17 a3)
    let p19 := fun hu => cl149 a1 hu
    cl518 p18 a0 p8 p17 p19 p14
  have cl816 : col 36 = 1 → col 13 ≠ 2 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl811 hu a2)
    let p1 := fun hu => cl313 hu p0
    let p2 := of_not_ne (fun hu => cl54 p1 hu a1)
    let p3 := fun hu => cl251 hu p2
    let p4 := fun hu => cl812 hu p3 a2
    let p5 := of_not_ne (fun hu => cl800 hu a2)
    let p6 := fun hu => cl376 p5 hu
    let p7 := fun hu => cl308 p2 hu
    let p8 := fun hu => cl814 hu a1 a2
    let p9 := of_not_ne (fun hu => cl74 hu p7 p8)
    let p10 := fun hu => cl229 hu p9
    let p11 := fun hu => cl352 hu p0
    let p12 := fun hu => cl194 hu a0
    let p13 := fun hu => cl433 p0 hu
    let p14 := of_not_ne (fun hu => cl752 p13 hu)
    let p15 := fun hu => cl201 hu p14
    let p16 := of_not_ne (fun hu => cl6 hu p12 p15)
    let p17 := fun hu => cl190 p16 hu
    let p18 := of_not_ne (fun hu => cl815 hu a0 a1 a2)
    let p19 := fun hu => cl291 hu p18
    let p20 := of_not_ne (fun hu => cl46 p17 hu p19)
    let p21 := fun hu => cl227 hu p20
    let p22 := of_not_ne (fun hu => cl18 p10 p21 hu)
    let p23 := fun hu => cl234 p22 hu
    let p24 := of_not_ne (fun hu => cl528 p4 hu p6 p10 p11 p23)
    let p25 := fun hu => cl196 p16 hu
    let p26 := of_not_ne (fun hu => cl154 p25 hu p23)
    cl401 p24 p26
  have cl817 : col 11 = 1 → col 13 ≠ 2 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl811 hu a2)
    let p1 := fun hu => cl313 hu p0
    let p2 := of_not_ne (fun hu => cl54 p1 hu a1)
    let p3 := fun hu => cl251 hu p2
    let p4 := fun hu => cl812 hu p3 a2
    let p5 := of_not_ne (fun hu => cl800 hu a2)
    let p6 := fun hu => cl376 p5 hu
    let p7 := fun hu => cl308 p2 hu
    let p8 := fun hu => cl814 hu a1 a2
    let p9 := of_not_ne (fun hu => cl74 hu p7 p8)
    let p10 := fun hu => cl229 hu p9
    let p11 := fun hu => cl352 hu p0
    let p12 := fun hu => cl227 hu a0
    let p13 := of_not_ne (fun hu => cl18 p10 p12 hu)
    let p14 := fun hu => cl234 p13 hu
    let p15 := of_not_ne (fun hu => cl528 p4 hu p6 p10 p11 p14)
    let p16 := fun hu => cl191 hu a0
    let p17 := fun hu => cl424 hu p0
    let p18 := fun hu => cl816 hu a1 a2
    let p19 := of_not_ne (fun hu => cl146 p17 p18 hu)
    let p20 := fun hu => cl195 hu p19
    let p21 := of_not_ne (fun hu => cl6 hu p16 p20)
    let p22 := fun hu => cl196 p21 hu
    let p23 := of_not_ne (fun hu => cl154 p22 hu p14)
    cl401 p15 p23
  have cl818 : col 16 = 2 → col 11 ≠ 1 → col 30 ≠ 0 → col 24 ≠ 2 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl291 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a1 p0)
    let p2 := fun hu => cl69 hu a0
    let p3 := of_not_ne (fun hu => cl567 p1 hu a3 p2)
    let p4 := fun hu => cl51 p3 hu
    let p5 := fun hu => cl292 p1 hu
    let p6 := of_not_ne (fun hu => cl98 p5 hu a3)
    let p7 := fun hu => cl380 p6 hu
    let p8 := of_not_ne (fun hu => cl122 a2 p7 hu)
    let p9 := fun hu => cl372 hu p8
    let p10 := fun hu => cl599 hu p1 p4 a3 p9
    let p11 := of_not_ne (fun hu => cl118 hu a4 p10)
    let p12 := fun hu => cl304 p3 hu
    let p13 := of_not_ne (fun hu => cl676 hu a2 p4 a3 p12)
    let p14 := fun hu => cl297 hu a0
    let p15 := of_not_ne (fun hu => cl495 p13 p14 hu)
    let p16 := of_not_ne (fun hu => cl546 a0 hu p15)
    cl406 p11 p16
  have cl819 : col 13 ≠ 2 → col 17 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl811 hu a1)
    let p1 := fun hu => cl313 hu p0
    let p2 := of_not_ne (fun hu => cl54 p1 hu a0)
    let p3 := fun hu => cl308 p2 hu
    let p4 := fun hu => cl814 hu a0 a1
    let p5 := of_not_ne (fun hu => cl74 hu p3 p4)
    let p6 := fun hu => cl331 hu p5
    let p7 := fun hu => cl817 hu a0 a1
    let p8 := fun hu => cl352 hu p0
    let p9 := fun hu => cl251 hu p2
    let p10 := fun hu => cl812 hu p9 a1
    let p11 := of_not_ne (fun hu => cl78 p8 hu p10)
    let p12 := fun hu => cl266 hu p11
    let p13 := fun hu => cl424 hu p0
    let p14 := fun hu => cl816 hu a0 a1
    let p15 := of_not_ne (fun hu => cl146 p13 p14 hu)
    let p16 := fun hu => cl273 hu p15
    let p17 := of_not_ne (fun hu => cl38 hu p12 p16)
    let p18 := fun hu => cl268 p17 hu
    let p19 := fun hu => cl384 hu p15
    let p20 := fun hu => cl311 p2 hu
    let p21 := fun hu => cl433 p0 hu
    let p22 := of_not_ne (fun hu => cl752 p21 hu)
    let p23 := fun hu => cl432 hu p22
    let p24 := of_not_ne (fun hu => cl158 hu p20 p23)
    let p25 := fun hu => cl418 hu p24
    let p26 := fun hu => cl731 hu p25 a1
    let p27 := fun hu => cl818 hu p7 p18 p19 p26
    let p28 := of_not_ne (fun hu => cl66 p6 hu p27)
    let p29 := fun hu => cl296 hu p28
    let p30 := fun hu => cl335 p28 hu
    let p31 := fun hu => cl706 hu p29 p18 p19 p30
    let p32 := fun hu => cl785 hu p31 a1
    let p33 := of_not_ne (fun hu => cl600 p28 p31 p4 hu p32)
    let p34 := of_not_ne (fun hu => cl781 hu p32 p25 a1)
    cl320 p33 p34
  have cl820 : col 16 ≠ 1 → col 9 ≠ 2 → col 16 ≠ 2 → col 11 ≠ 1 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl66 hu a0 a2)
    let p1 := fun hu => cl331 p0 hu
    let p2 := of_not_ne (fun hu => cl819 hu a4)
    let p3 := fun hu => cl309 p2 hu
    let p4 := of_not_ne (fun hu => cl74 p1 hu p3)
    let p5 := fun hu => cl230 hu p4
    let p6 := fun hu => cl289 hu p0
    let p7 := of_not_ne (fun hu => cl46 p6 a3 hu)
    let p8 := fun hu => cl228 hu p7
    let p9 := of_not_ne (fun hu => cl18 hu p5 p8)
    let p10 := fun hu => cl223 p9 hu
    let p11 := of_not_ne (fun hu => cl811 hu a4)
    let p12 := fun hu => cl352 hu p11
    let p13 := of_not_ne (fun hu => cl800 hu a4)
    let p14 := fun hu => cl424 hu p11
    let p15 := fun hu => cl670 hu a1 p14 a0 p6
    let p16 := of_not_ne (fun hu => cl469 p13 hu p15)
    let p17 := fun hu => cl113 hu p16
    let p18 := fun hu => cl342 a4 hu
    let p19 := fun hu => cl725 hu p12 p17 p18
    let p20 := fun hu => cl252 hu p2
    cl30 p10 p19 p20
  have cl821 : col 29 ≠ 2 → col 16 = 1 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl819 hu a2)
    let p1 := fun hu => cl309 p0 hu
    let p2 := fun hu => cl785 hu a0 a2
    let p3 := of_not_ne (fun hu => cl600 a1 a0 p1 hu p2)
    let p4 := fun hu => cl320 p3 hu
    let p5 := of_not_ne (fun hu => cl781 p4 p2 hu a2)
    let p6 := fun hu => cl326 p3 hu
    let p7 := fun hu => cl312 p0 hu
    let p8 := of_not_ne (fun hu => cl158 hu p6 p7)
    cl418 p5 p8
  have cl822 : col 19 = 2 → col 36 ≠ 1 → col 18 ≠ 2 → col 17 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl808 a0 a1 a2 hu a3
    cl812 a0 p0 a3
  have cl823 : col 36 = 2 → col 16 ≠ 2 → col 11 ≠ 1 → col 17 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl273 hu a0
    let p1 := of_not_ne (fun hu => cl820 hu p0 a1 a2 a3)
    let p2 := of_not_ne (fun hu => cl821 hu p1 a3)
    let p3 := fun hu => cl335 p1 hu
    let p4 := of_not_ne (fun hu => cl813 a0 p2 p3 a1 hu)
    let p5 := of_not_ne (fun hu => cl811 hu a3)
    let p6 := fun hu => cl352 hu p5
    let p7 := fun hu => cl149 hu a0
    let p8 := of_not_ne (fun hu => cl819 hu a3)
    let p9 := fun hu => cl309 p8 hu
    let p10 := fun hu => cl822 hu p7 p9 a3
    let p11 := of_not_ne (fun hu => cl78 p6 hu p10)
    cl266 p4 p11
  have cl824 : col 19 = 2 → col 9 ≠ 1 → col 23 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl351 a0 hu
    let p1 := of_not_ne (fun hu => cl469 a2 p0 hu)
    let p2 := fun hu => cl267 hu a0
    let p3 := of_not_ne (fun hu => cl38 hu a1 p2)
    cl202 p1 p3
  have cl825 : col 16 ≠ 2 → col 11 ≠ 1 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl811 hu a2)
    let p1 := fun hu => cl352 hu p0
    let p2 := fun hu => cl424 hu p0
    let p3 := fun hu => cl823 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => cl146 p2 hu p3)
    let p5 := fun hu => cl272 hu p4
    let p6 := of_not_ne (fun hu => cl800 hu a2)
    let p7 := fun hu => cl824 hu p5 p6
    let p8 := of_not_ne (fun hu => cl78 p1 hu p7)
    let p9 := fun hu => cl254 hu p8
    let p10 := of_not_ne (fun hu => cl819 hu a2)
    let p11 := fun hu => cl252 hu p10
    let p12 := of_not_ne (fun hu => cl30 hu p9 p11)
    let p13 := fun hu => cl223 hu p12
    let p14 := fun hu => cl194 hu p4
    let p15 := fun hu => cl433 p0 hu
    let p16 := of_not_ne (fun hu => cl752 p15 hu)
    let p17 := fun hu => cl201 hu p16
    let p18 := of_not_ne (fun hu => cl6 hu p14 p17)
    let p19 := fun hu => cl190 p18 hu
    let p20 := of_not_ne (fun hu => cl46 p19 a1 hu)
    let p21 := fun hu => cl228 hu p20
    let p22 := of_not_ne (fun hu => cl18 p13 hu p21)
    let p23 := fun hu => cl230 p22 hu
    let p24 := fun hu => cl309 p10 hu
    let p25 := of_not_ne (fun hu => cl74 hu p23 p24)
    let p26 := fun hu => cl331 hu p25
    let p27 := of_not_ne (fun hu => cl66 p26 hu a0)
    let p28 := fun hu => cl335 p27 hu
    let p29 := fun hu => cl518 hu a0 p28 p19 p3 p14
    cl821 p29 p27 a2
  have cl826 : col 11 ≠ 1 → col 17 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl811 hu a1)
    let p1 := fun hu => cl352 hu p0
    let p2 := of_not_ne (fun hu => cl825 hu a0 a1)
    let p3 := fun hu => cl291 hu p2
    let p4 := of_not_ne (fun hu => cl46 hu a0 p3)
    let p5 := fun hu => cl190 hu p4
    let p6 := fun hu => cl433 p0 hu
    let p7 := of_not_ne (fun hu => cl752 p6 hu)
    let p8 := fun hu => cl201 hu p7
    let p9 := of_not_ne (fun hu => cl6 p5 hu p8)
    let p10 := fun hu => cl194 p9 hu
    let p11 := of_not_ne (fun hu => cl819 hu a1)
    let p12 := fun hu => cl309 p11 hu
    let p13 := fun hu => cl822 hu p10 p12 a1
    let p14 := of_not_ne (fun hu => cl78 p1 hu p13)
    let p15 := fun hu => cl266 hu p14
    let p16 := fun hu => cl424 hu p0
    let p17 := of_not_ne (fun hu => cl146 p16 p10 hu)
    let p18 := fun hu => cl273 hu p17
    let p19 := of_not_ne (fun hu => cl38 hu p15 p18)
    let p20 := fun hu => cl268 p19 hu
    let p21 := fun hu => cl292 p4 hu
    let p22 := fun hu => cl384 hu p17
    let p23 := of_not_ne (fun hu => cl98 p21 hu p22)
    let p24 := fun hu => cl380 p23 hu
    let p25 := of_not_ne (fun hu => cl122 p20 p24 hu)
    let p26 := of_not_ne (fun hu => cl818 p2 a0 p20 p22 hu)
    let p27 := fun hu => cl121 p26 hu
    let p28 := fun hu => cl785 hu p27 a1
    let p29 := of_not_ne (fun hu => cl601 p25 p21 p12 p3 hu p28)
    let p30 := of_not_ne (fun hu => cl731 p26 hu a1)
    let p31 := fun hu => cl418 p30 hu
    let p32 := fun hu => cl312 p11 hu
    let p33 := of_not_ne (fun hu => cl158 p31 hu p32)
    cl326 p29 p33
  have cl827 : col 7 = 0 → col 17 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl826 hu a1)
    let p1 := fun hu => cl191 hu p0
    let p2 := of_not_ne (fun hu => cl811 hu a1)
    let p3 := fun hu => cl433 p2 hu
    let p4 := of_not_ne (fun hu => cl752 p3 hu)
    let p5 := fun hu => cl201 hu p4
    let p6 := of_not_ne (fun hu => cl6 hu p1 p5)
    let p7 := fun hu => cl256 a0 hu
    let p8 := fun hu => cl342 a1 hu
    let p9 := of_not_ne (fun hu => cl114 p7 hu p8)
    let p10 := fun hu => cl401 p9 hu
    let p11 := fun hu => cl223 hu a0
    let p12 := fun hu => cl227 hu p0
    let p13 := of_not_ne (fun hu => cl18 p11 p12 hu)
    let p14 := fun hu => cl234 p13 hu
    let p15 := of_not_ne (fun hu => cl154 hu p10 p14)
    cl196 p6 p15
  have cl828 : col 17 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl800 hu a0)
    let p1 := fun hu => cl827 hu a0
    let p2 := of_not_ne (fun hu => cl819 hu a0)
    let p3 := fun hu => cl252 hu p2
    let p4 := of_not_ne (fun hu => cl30 p1 hu p3)
    let p5 := of_not_ne (fun hu => cl811 hu a0)
    let p6 := fun hu => cl352 hu p5
    let p7 := fun hu => cl342 a0 hu
    let p8 := of_not_ne (fun hu => cl725 p4 p6 hu p7)
    let p9 := fun hu => cl113 p8 hu
    let p10 := of_not_ne (fun hu => cl469 p0 p9 hu)
    let p11 := fun hu => cl254 p4 hu
    let p12 := of_not_ne (fun hu => cl78 p6 p11 hu)
    let p13 := fun hu => cl267 hu p12
    let p14 := fun hu => cl424 hu p5
    let p15 := of_not_ne (fun hu => cl826 hu a0)
    let p16 := fun hu => cl290 p15 hu
    let p17 := fun hu => cl47 hu p15
    cl670 p10 p13 p14 p16 p17
  have cl829 : col 35 ≠ 1 → col 29 ≠ 2 → col 26 ≠ 1 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl142 hu a0 a3)
    let p1 := fun hu => cl391 hu p0
    let p2 := fun hu => cl491 hu a0 a1
    cl106 p1 a2 p2
  have cl830 : col 34 = 2 → col 32 ≠ 0 → col 3 ≠ 2 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl414 hu a0
    let p1 := of_not_ne (fun hu => cl126 hu a3 p0)
    let p2 := fun hu => cl217 hu p1
    let p3 := fun hu => cl417 hu a0
    let p4 := of_not_ne (fun hu => cl130 a1 hu p3)
    let p5 := fun hu => cl221 hu p4
    cl14 p2 p5 a2
  have cl831 : col 32 ≠ 0 → col 14 ≠ 1 → col 3 ≠ 2 → col 39 ≠ 2 → col 34 ≠ 0 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl830 hu a0 a2 a5
    let p1 := of_not_ne (fun hu => cl138 a4 hu p0)
    let p2 := fun hu => cl419 p1 hu
    let p3 := of_not_ne (fun hu => cl158 hu p2 a3)
    let p4 := fun hu => cl325 hu p3
    let p5 := fun hu => cl416 hu p1
    let p6 := of_not_ne (fun hu => cl130 a0 p5 hu)
    let p7 := fun hu => cl321 hu p6
    cl58 p4 a1 p7
  have cl833 : col 32 = 1 → col 3 ≠ 2 → col 39 ≠ 2 → col 34 ≠ 0 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl131 hu a0
    let p1 := fun hu => cl320 hu a0
    cl831 p0 p1 a1 a2 a3 a4
  have cl835 : col 14 ≠ 1 → col 3 ≠ 2 → col 39 ≠ 2 → col 11 = 1 → col 34 ≠ 0 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl831 hu a0 a1 a2 a4 a5)
    let p1 := fun hu => cl403 hu p0
    let p2 := fun hu => cl833 hu a1 a2 a4 a5
    let p3 := fun hu => cl696 hu a1 p2
    let p4 := of_not_ne (fun hu => cl118 p1 hu p3)
    let p5 := fun hu => cl407 p4 hu
    let p6 := fun hu => cl319 hu p0
    let p7 := of_not_ne (fun hu => cl58 p6 a0 hu)
    let p8 := fun hu => cl324 p7 hu
    let p9 := of_not_ne (fun hu => cl829 p5 p3 hu p8)
    let p10 := of_not_ne (fun hu => cl142 hu p5 p8)
    let p11 := fun hu => cl334 hu p10
    cl684 a3 p9 p11
  have cl836 : col 3 ≠ 2 → col 39 ≠ 2 → col 11 = 1 → col 34 ≠ 0 → col 31 ≠ 1 → col 11 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl835 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl317 p0 hu
    let p2 := fun hu => cl538 hu p1 a5 a6
    let p3 := fun hu => cl290 a2 hu
    let p4 := of_not_ne (fun hu => cl66 p2 p3 hu)
    let p5 := fun hu => cl323 p0 hu
    let p6 := fun hu => cl833 hu a0 a1 a3 a4
    let p7 := fun hu => cl696 hu a0 p6
    let p8 := fun hu => cl684 a2 hu p2
    let p9 := of_not_ne (fun hu => cl829 p5 p7 p8 hu)
    cl336 p4 p9
  have cl837 : col 28 ≠ 2 → col 7 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl224 hu a1
    let p1 := of_not_ne (fun hu => cl18 a2 p0 hu)
    let p2 := fun hu => cl31 hu a1
    let p3 := of_not_ne (fun hu => cl773 p1 hu p2 a0)
    let p4 := fun hu => cl197 hu p3
    let p5 := fun hu => cl257 a1 hu
    let p6 := of_not_ne (fun hu => cl114 hu p5 a0)
    let p7 := fun hu => cl400 p6 hu
    let p8 := fun hu => cl806 hu p7
    let p9 := of_not_ne (fun hu => cl6 hu p4 p8)
    let p10 := fun hu => cl193 p9 hu
    let p11 := fun hu => cl234 p1 hu
    let p12 := fun hu => cl190 p9 hu
    let p13 := fun hu => cl228 p1 hu
    let p14 := of_not_ne (fun hu => cl46 p12 hu p13)
    let p15 := fun hu => cl290 p14 hu
    let p16 := fun hu => cl199 p9 hu
    let p17 := of_not_ne (fun hu => cl752 p16 hu)
    let p18 := fun hu => cl432 hu p17
    let p19 := fun hu => cl340 hu p6
    let p20 := fun hu => cl828 hu
    let p21 := of_not_ne (fun hu => cl70 p19 hu p20)
    let p22 := fun hu => cl347 p21 hu
    let p23 := of_not_ne (fun hu => cl753 hu p22)
    let p24 := fun hu => cl421 hu p23
    let p25 := fun hu => cl344 p21 hu
    let p26 := of_not_ne (fun hu => cl836 hu p18 p14 p24 p25 p13 a2)
    let p27 := of_not_ne (fun hu => cl544 p26 p25 hu p20)
    let p28 := fun hu => cl689 hu p5 p11 p15 p12 p27 a2
    let p29 := fun hu => cl754 hu p8 p28
    let p30 := of_not_ne (fun hu => cl146 p10 p29 hu)
    let p31 := fun hu => cl273 hu p30
    let p32 := fun hu => cl670 hu p31 p10 p15 p12
    let p33 := fun hu => cl184 hu p27
    let p34 := of_not_ne (fun hu => cl743 p33 hu)
    let p35 := fun hu => cl180 p34 hu
    let p36 := of_not_ne (fun hu => cl10 p32 hu p35)
    let p37 := fun hu => cl203 p36 hu
    let p38 := of_not_ne (fun hu => cl469 p27 hu p32)
    let p39 := fun hu => cl351 hu p38
    cl576 p30 p37 p39 p28
  have cl838 : col 31 ≠ 1 → col 3 = 2 → col 7 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl837 hu a2 a3)
    let p1 := fun hu => cl116 hu p0
    let p2 := fun hu => cl828 hu
    let p3 := of_not_ne (fun hu => cl486 a1 p1 a0 hu p2)
    let p4 := fun hu => cl219 a1 hu
    let p5 := of_not_ne (fun hu => cl126 hu a0 p4)
    let p6 := fun hu => cl343 hu p5
    let p7 := of_not_ne (fun hu => cl70 p6 hu p2)
    let p8 := fun hu => cl347 p7 hu
    let p9 := of_not_ne (fun hu => cl753 hu p8)
    let p10 := fun hu => cl427 hu p9
    let p11 := fun hu => cl224 hu a2
    let p12 := of_not_ne (fun hu => cl18 a3 p11 hu)
    let p13 := fun hu => cl234 p12 hu
    let p14 := of_not_ne (fun hu => cl154 p10 hu p13)
    let p15 := fun hu => cl197 hu p14
    let p16 := fun hu => cl806 hu p10
    let p17 := of_not_ne (fun hu => cl6 hu p15 p16)
    let p18 := fun hu => cl193 p17 hu
    let p19 := fun hu => cl190 p17 hu
    let p20 := fun hu => cl228 p12 hu
    let p21 := of_not_ne (fun hu => cl46 p19 hu p20)
    let p22 := fun hu => cl290 p21 hu
    let p23 := of_not_ne (fun hu => cl670 p3 hu p18 p22 p19)
    let p24 := fun hu => cl257 a2 hu
    let p25 := of_not_ne (fun hu => cl544 a1 a0 hu p2)
    let p26 := fun hu => cl689 hu p24 p13 p22 p19 p25 a3
    let p27 := fun hu => cl754 hu p16 p26
    let p28 := of_not_ne (fun hu => cl146 p18 p27 hu)
    cl273 p23 p28
  have cl839 : col 11 = 1 → col 1 ≠ 0 → col 2 ≠ 0 → col 27 ≠ 2 → col 28 ≠ 1 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl191 hu a0
    let p1 := of_not_ne (fun hu => cl6 a1 p0 hu)
    let p2 := fun hu => cl195 p1 hu
    let p3 := fun hu => cl201 p1 hu
    let p4 := of_not_ne (fun hu => cl752 hu p3)
    let p5 := fun hu => cl433 hu p4
    let p6 := of_not_ne (fun hu => cl596 hu a5 a2 p2 a3 a4 p5)
    let p7 := fun hu => cl272 p6 hu
    let p8 := of_not_ne (fun hu => cl146 hu p7 p2)
    let p9 := fun hu => cl382 hu p8
    let p10 := fun hu => cl293 a0 hu
    let p11 := of_not_ne (fun hu => cl98 p9 p10 hu)
    let p12 := fun hu => cl381 p11 hu
    let p13 := fun hu => cl469 hu a3 a2
    let p14 := of_not_ne (fun hu => cl557 hu p12 a5 a3 a4 p13)
    let p15 := fun hu => cl290 a0 hu
    let p16 := fun hu => cl49 a0 hu
    let p17 := fun hu => cl541 hu p12
    cl561 p14 p15 a2 p2 p16 p17 p5
  have cl840 : col 9 = 1 → col 11 = 0 → col 11 ≠ 1 → col 2 ≠ 0 → col 29 ≠ 1 → col 32 ≠ 2 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl289 a1 hu
    let p1 := fun hu => cl203 hu a0
    let p2 := of_not_ne (fun hu => cl10 a3 p1 hu)
    let p3 := fun hu => cl207 p2 hu
    let p4 := of_not_ne (fun hu => cl748 hu p3)
    let p5 := fun hu => cl385 p4 hu
    let p6 := fun hu => cl269 a0 hu
    let p7 := of_not_ne (fun hu => cl122 p5 p6 hu)
    let p8 := fun hu => cl381 hu p7
    let p9 := fun hu => cl818 hu a2 p5 p8 a4
    let p10 := of_not_ne (fun hu => cl66 p0 hu p9)
    let p11 := fun hu => cl296 hu p10
    let p12 := fun hu => cl372 hu p7
    let p13 := fun hu => cl599 hu a1 p11 p8 p12
    let p14 := of_not_ne (fun hu => cl118 hu a4 p13)
    let p15 := fun hu => cl403 p14 hu
    let p16 := of_not_ne (fun hu => cl600 p10 p13 a6 hu p15)
    let p17 := of_not_ne (fun hu => cl130 p15 hu a5)
    cl320 p16 p17
  have cl841 : col 36 = 2 → col 30 ≠ 0 → col 9 ≠ 1 → col 16 ≠ 0 → col 11 ≠ 1 → col 29 ≠ 1 → col 32 ≠ 2 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl384 hu a0
    let p1 := fun hu => cl818 hu a4 a1 p0 a5
    let p2 := of_not_ne (fun hu => cl66 a3 hu p1)
    let p3 := fun hu => cl296 hu p2
    let p4 := fun hu => cl335 p2 hu
    let p5 := fun hu => cl706 hu p3 a1 p0 p4
    let p6 := of_not_ne (fun hu => cl118 hu a5 p5)
    let p7 := fun hu => cl403 p6 hu
    let p8 := of_not_ne (fun hu => cl600 p2 p5 a7 hu p7)
    let p9 := of_not_ne (fun hu => cl130 p7 hu a6)
    cl320 p8 p9
  have cl842 : col 3 = 2 → col 7 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl838 hu a0 a1 a2)
    let p1 := fun hu => cl344 hu p0
    let p2 := fun hu => cl828 hu
    let p3 := of_not_ne (fun hu => cl70 hu p1 p2)
    let p4 := fun hu => cl346 p3 hu
    let p5 := of_not_ne (fun hu => cl753 p4 hu)
    let p6 := fun hu => cl428 hu p5
    let p7 := fun hu => cl224 hu a1
    let p8 := of_not_ne (fun hu => cl18 a2 p7 hu)
    let p9 := fun hu => cl234 p8 hu
    let p10 := of_not_ne (fun hu => cl154 hu p6 p9)
    let p11 := fun hu => cl196 hu p10
    let p12 := of_not_ne (fun hu => cl837 hu a1 a2)
    let p13 := fun hu => cl399 hu p12
    let p14 := fun hu => cl337 p3 hu
    let p15 := fun hu => cl558 hu p13 p14
    let p16 := fun hu => cl257 a1 hu
    let p17 := fun hu => cl31 hu a1
    let p18 := fun hu => cl839 hu p11 p15 p13 p16 p17
    let p19 := fun hu => cl228 p8 hu
    let p20 := of_not_ne (fun hu => cl46 hu p18 p19)
    let p21 := fun hu => cl213 a0 hu
    let p22 := of_not_ne (fun hu => cl744 hu p21)
    let p23 := fun hu => cl239 p22 hu
    let p24 := fun hu => cl222 a0 hu
    let p25 := fun hu => cl231 p8 hu
    let p26 := fun hu => cl840 hu p20 p18 p15 p23 p24 p25
    let p27 := of_not_ne (fun hu => cl595 hu p26 p17 p15 p13 p16)
    let p28 := fun hu => cl267 hu p27
    let p29 := of_not_ne (fun hu => cl38 hu p26 p28)
    let p30 := fun hu => cl271 p29 hu
    let p31 := fun hu => cl80 hu p27
    let p32 := fun hu => cl709 hu p14 p28 p31
    let p33 := fun hu => cl289 p20 hu
    let p34 := fun hu => cl841 hu p32 p26 p33 p18 p23 p24 p25
    let p35 := of_not_ne (fun hu => cl146 p30 hu p34)
    let p36 := fun hu => cl194 hu p35
    let p37 := of_not_ne (fun hu => cl6 p11 p36 hu)
    let p38 := of_not_ne (fun hu => cl596 p26 p17 p15 p34 p13 p16 hu)
    let p39 := fun hu => cl433 p38 hu
    let p40 := of_not_ne (fun hu => cl752 p39 hu)
    cl201 p37 p40
  have cl843 : col 41 = 0 → col 36 ≠ 2 → col 1 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl424 hu a0
    let p1 := of_not_ne (fun hu => cl146 p0 hu a1)
    let p2 := fun hu => cl194 hu p1
    let p3 := fun hu => cl433 a0 hu
    let p4 := of_not_ne (fun hu => cl752 p3 hu)
    let p5 := fun hu => cl201 hu p4
    cl6 a2 p2 p5
  have cl844 : col 43 = 1 → col 9 = 1 → col 2 ≠ 0 → col 11 = 0 → col 11 ≠ 1 → col 34 ≠ 0 → col 3 ≠ 2 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl422 hu a0
    let p1 := of_not_ne (fun hu => cl138 a5 p0 hu)
    let p2 := fun hu => cl417 hu p1
    let p3 := of_not_ne (fun hu => cl840 a1 a3 a4 a2 hu p2 a7)
    let p4 := fun hu => cl404 p3 hu
    let p5 := fun hu => cl414 hu p1
    let p6 := fun hu => cl722 hu p4 a5 p5
    let p7 := fun hu => cl347 hu a0
    let p8 := fun hu => cl826 a4 hu
    let p9 := of_not_ne (fun hu => cl70 hu p7 p8)
    let p10 := fun hu => cl343 p9 hu
    let p11 := of_not_ne (fun hu => cl126 p10 hu p5)
    let p12 := fun hu => cl218 hu p11
    cl14 p6 p12 a6
  have cl845 : col 38 ≠ 0 → col 1 ≠ 0 → col 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl154 a0 hu a2)
    let p1 := fun hu => cl197 hu p0
    let p2 := fun hu => cl806 hu a0
    cl6 a1 p1 p2
  have cl846 : col 23 ≠ 0 → col 43 = 1 → col 11 = 0 → col 11 ≠ 1 → col 34 ≠ 0 → col 3 ≠ 2 → col 27 ≠ 2 → col 18 ≠ 2 → col 28 ≠ 1 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl558 hu a6 a0
    let p1 := fun hu => cl844 a1 hu p0 a2 a3 a4 a5 a7
    let p2 := of_not_ne (fun hu => cl595 hu p1 a9 p0 a6 a8)
    let p3 := fun hu => cl267 hu p2
    let p4 := of_not_ne (fun hu => cl38 hu p1 p3)
    let p5 := fun hu => cl271 p4 hu
    let p6 := fun hu => cl80 hu p2
    let p7 := fun hu => cl709 hu a0 p3 p6
    let p8 := fun hu => cl289 a2 hu
    let p9 := fun hu => cl347 hu a1
    let p10 := fun hu => cl800 a0 hu
    let p11 := of_not_ne (fun hu => cl70 hu p9 p10)
    let p12 := fun hu => cl343 p11 hu
    let p13 := fun hu => cl422 hu a1
    let p14 := of_not_ne (fun hu => cl138 a4 p13 hu)
    let p15 := fun hu => cl414 hu p14
    let p16 := of_not_ne (fun hu => cl126 p12 hu p15)
    let p17 := fun hu => cl218 hu p16
    let p18 := of_not_ne (fun hu => cl14 hu p17 a5)
    let p19 := of_not_ne (fun hu => cl722 p18 hu a4 p15)
    let p20 := fun hu => cl404 hu p19
    let p21 := fun hu => cl417 hu p14
    let p22 := fun hu => cl841 hu p7 p1 p8 a3 p20 p21 a7
    let p23 := of_not_ne (fun hu => cl146 p5 hu p22)
    let p24 := fun hu => cl190 hu a2
    let p25 := fun hu => cl843 hu p22 p24
    let p26 := fun hu => cl354 p2 hu
    let p27 := of_not_ne (fun hu => cl166 p25 hu p26)
    cl425 p23 p27
  have cl847 : col 11 ≠ 1 → col 34 ≠ 0 → col 3 ≠ 2 → col 27 ≠ 2 → col 38 ≠ 2 → col 18 ≠ 2 → col 11 ≠ 2 → col 28 ≠ 1 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl46 hu a0 a6)
    let p1 := fun hu => cl190 hu p0
    let p2 := of_not_ne (fun hu => cl845 hu p1 a4)
    let p3 := fun hu => cl427 p2 hu
    let p4 := of_not_ne (fun hu => cl753 p3 hu)
    let p5 := of_not_ne (fun hu => cl846 hu p4 p0 a0 a1 a2 a3 a5 a7 a8)
    let p6 := fun hu => cl337 hu p5
    let p7 := fun hu => cl347 hu p4
    let p8 := fun hu => cl826 a0 hu
    cl70 p6 p7 p8
  have cl848 : col 43 = 1 → col 11 = 1 → col 27 ≠ 2 → col 38 ≠ 2 → col 28 ≠ 1 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl428 hu a0
    let p1 := of_not_ne (fun hu => cl154 hu p0 a3)
    let p2 := fun hu => cl196 hu p1
    let p3 := fun hu => cl347 hu a0
    let p4 := fun hu => cl828 hu
    let p5 := of_not_ne (fun hu => cl70 hu p3 p4)
    let p6 := fun hu => cl337 p5 hu
    let p7 := fun hu => cl558 hu a2 p6
    cl839 a1 p2 p7 a2 a4 a5
  have cl849 : col 34 ≠ 0 → col 7 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl842 hu a1 a2
    let p1 := of_not_ne (fun hu => cl837 hu a1 a2)
    let p2 := fun hu => cl399 hu p1
    let p3 := fun hu => cl224 hu a1
    let p4 := of_not_ne (fun hu => cl18 a2 p3 hu)
    let p5 := fun hu => cl234 p4 hu
    let p6 := fun hu => cl231 p4 hu
    let p7 := fun hu => cl228 p4 hu
    let p8 := fun hu => cl257 a1 hu
    let p9 := fun hu => cl31 hu a1
    let p10 := of_not_ne (fun hu => cl847 hu a0 p0 p2 p5 p6 p7 p8 p9)
    let p11 := fun hu => cl848 hu p10 p2 p5 p8 p9
    let p12 := of_not_ne (fun hu => cl753 hu p11)
    let p13 := fun hu => cl436 hu p12
    let p14 := of_not_ne (fun hu => cl752 p13 hu)
    let p15 := fun hu => cl432 hu p14
    let p16 := fun hu => cl346 hu p12
    let p17 := fun hu => cl828 hu
    let p18 := of_not_ne (fun hu => cl70 p16 hu p17)
    let p19 := fun hu => cl344 p18 hu
    cl836 p0 p15 p10 a0 p19 p7 a2
  have cl850 : col 42 = 2 → col 7 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl849 hu a1 a2)
    let p1 := fun hu => cl421 p0 hu
    let p2 := of_not_ne (fun hu => cl753 p1 hu)
    let p3 := of_not_ne (fun hu => cl837 hu a1 a2)
    let p4 := fun hu => cl399 hu p3
    let p5 := fun hu => cl224 hu a1
    let p6 := of_not_ne (fun hu => cl18 a2 p5 hu)
    let p7 := fun hu => cl234 p6 hu
    let p8 := fun hu => cl257 a1 hu
    let p9 := fun hu => cl31 hu a1
    let p10 := fun hu => cl848 p2 hu p4 p7 p8 p9
    let p11 := fun hu => cl228 p6 hu
    let p12 := of_not_ne (fun hu => cl46 hu p10 p11)
    let p13 := fun hu => cl190 hu p12
    let p14 := fun hu => cl201 hu a0
    let p15 := of_not_ne (fun hu => cl6 p13 hu p14)
    let p16 := fun hu => cl231 p6 hu
    let p17 := fun hu => cl418 p0 hu
    let p18 := fun hu => cl432 hu a0
    let p19 := of_not_ne (fun hu => cl158 p17 hu p18)
    let p20 := fun hu => cl326 hu p19
    let p21 := fun hu => cl415 hu p0
    let p22 := fun hu => cl292 p12 hu
    let p23 := fun hu => cl601 hu p22 p16 p11 p20 p21
    let p24 := fun hu => cl347 hu p2
    let p25 := fun hu => cl828 hu
    let p26 := of_not_ne (fun hu => cl70 hu p24 p25)
    let p27 := fun hu => cl337 p26 hu
    let p28 := of_not_ne (fun hu => cl557 hu p23 p9 p4 p8 p27)
    let p29 := fun hu => cl80 hu p28
    let p30 := of_not_ne (fun hu => cl733 p15 p16 p20 p21 a2 hu p29 p27)
    let p31 := fun hu => cl116 hu p3
    let p32 := fun hu => cl267 hu p28
    let p33 := fun hu => cl558 hu p4 p27
    let p34 := of_not_ne (fun hu => cl783 p30 p21 p20 a2 p31 p32 p33 hu)
    let p35 := of_not_ne (fun hu => cl843 p34 hu p13)
    cl148 p30 p35
  have cl851 : col 14 ≠ 1 → col 7 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl849 hu a1 a2)
    let p1 := fun hu => cl421 p0 hu
    let p2 := of_not_ne (fun hu => cl753 p1 hu)
    let p3 := of_not_ne (fun hu => cl837 hu a1 a2)
    let p4 := fun hu => cl399 hu p3
    let p5 := fun hu => cl224 hu a1
    let p6 := of_not_ne (fun hu => cl18 a2 p5 hu)
    let p7 := fun hu => cl234 p6 hu
    let p8 := fun hu => cl257 a1 hu
    let p9 := fun hu => cl31 hu a1
    let p10 := fun hu => cl848 p2 hu p4 p7 p8 p9
    let p11 := fun hu => cl228 p6 hu
    let p12 := of_not_ne (fun hu => cl46 hu p10 p11)
    let p13 := fun hu => cl347 hu p2
    let p14 := fun hu => cl828 hu
    let p15 := of_not_ne (fun hu => cl70 hu p13 p14)
    let p16 := fun hu => cl337 p15 hu
    let p17 := fun hu => cl558 hu p4 p16
    let p18 := fun hu => cl292 p12 hu
    let p19 := fun hu => cl116 hu p3
    let p20 := fun hu => cl415 hu p0
    let p21 := fun hu => cl850 hu a1 a2
    let p22 := of_not_ne (fun hu => cl752 hu p21)
    let p23 := fun hu => cl433 hu p22
    let p24 := fun hu => cl605 p17 hu p18 p19 a2 a0 p20 p23
    let p25 := of_not_ne (fun hu => cl596 p24 p9 p17 hu p4 p8 p23)
    let p26 := fun hu => cl384 hu p25
    let p27 := fun hu => cl231 p6 hu
    let p28 := fun hu => cl601 hu p18 p27 p11 a0 p20
    let p29 := of_not_ne (fun hu => cl557 hu p28 p9 p4 p8 p16)
    let p30 := fun hu => cl267 hu p29
    let p31 := fun hu => cl783 hu p20 a0 a2 p19 p30 p17 p23
    let p32 := of_not_ne (fun hu => cl535 p12 p26 p31 hu)
    let p33 := fun hu => cl80 hu p29
    cl733 p32 p27 a0 p20 a2 p31 p33 p16
  have cl852 : col 7 = 1 → col 4 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl851 hu a0 a1)
    let p1 := fun hu => cl317 p0 hu
    let p2 := of_not_ne (fun hu => cl572 a0 p1 a1 hu)
    let p3 := of_not_ne (fun hu => cl849 hu a0 a1)
    let p4 := fun hu => cl418 p3 hu
    let p5 := fun hu => cl326 p0 hu
    let p6 := of_not_ne (fun hu => cl158 p4 p5 hu)
    cl312 p2 p6
  have cl853 : col 39 = 2 → col 14 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl323 a1 hu
    let p1 := fun hu => cl432 a0 hu
    let p2 := of_not_ne (fun hu => cl752 hu p1)
    let p3 := fun hu => cl161 hu a0
    let p4 := of_not_ne (fun hu => cl622 p2 p3 hu)
    let p5 := fun hu => cl415 hu p4
    let p6 := fun hu => cl320 a1 hu
    let p7 := of_not_ne (fun hu => cl130 p5 p6 hu)
    let p8 := fun hu => cl405 hu p7
    let p9 := fun hu => cl436 p2 hu
    let p10 := of_not_ne (fun hu => cl753 p9 hu)
    let p11 := fun hu => cl347 hu p10
    let p12 := fun hu => cl312 hu a0
    let p13 := fun hu => cl819 p12 hu
    let p14 := of_not_ne (fun hu => cl70 hu p11 p13)
    let p15 := fun hu => cl340 p14 hu
    let p16 := fun hu => cl317 a1 hu
    let p17 := fun hu => cl572 hu p16 a2 p12
    let p18 := fun hu => cl433 hu p2
    let p19 := fun hu => cl789 hu p15 p17 a2 p12 p0 p8 p18
    let p20 := of_not_ne (fun hu => cl790 p15 p17 a2 p12 p0 hu p8 p18)
    let p21 := fun hu => cl149 p20 hu
    let p22 := of_not_ne (fun hu => cl754 p20 hu p18)
    let p23 := fun hu => cl192 p22 hu
    let p24 := fun hu => cl538 hu p16 p23 a2
    let p25 := fun hu => cl700 hu p19 p21 p24 p23
    let p26 := of_not_ne (fun hu => cl829 p0 p8 p25 hu)
    let p27 := fun hu => cl336 hu p26
    let p28 := of_not_ne (fun hu => cl501 hu p27 p17 p23 a2 p12)
    let p29 := of_not_ne (fun hu => cl697 hu p8 p17 p12 p23 a2 p0)
    let p30 := fun hu => cl381 hu p29
    let p31 := fun hu => cl147 hu p20
    let p32 := fun hu => cl194 hu p20
    cl535 p28 p30 p31 p32
  have cl854 : col 32 = 2 → col 1 ≠ 1 → col 13 ≠ 2 → col 14 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl326 a3 hu
    let p1 := fun hu => cl853 hu a3 a4
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl430 p2 hu
    let p4 := of_not_ne (fun hu => cl752 p3 hu)
    let p5 := fun hu => cl201 hu p4
    let p6 := of_not_ne (fun hu => cl6 hu a1 p5)
    let p7 := fun hu => cl190 p6 hu
    let p8 := fun hu => cl222 hu a0
    let p9 := fun hu => cl418 hu p2
    let p10 := fun hu => cl417 a0 hu
    let p11 := of_not_ne (fun hu => cl138 p9 hu p10)
    let p12 := fun hu => cl413 hu p11
    let p13 := fun hu => cl620 hu p3 p0 a2
    let p14 := fun hu => cl435 hu p4
    let p15 := of_not_ne (fun hu => cl166 hu p13 p14)
    let p16 := fun hu => cl405 hu a0
    let p17 := fun hu => cl458 p11 hu p16
    let p18 := fun hu => cl661 hu p17
    let p19 := fun hu => cl422 p11 hu
    let p20 := of_not_ne (fun hu => cl753 hu p19)
    let p21 := fun hu => cl346 hu p20
    let p22 := fun hu => cl819 a2 hu
    let p23 := of_not_ne (fun hu => cl70 p21 hu p22)
    let p24 := fun hu => cl341 p23 hu
    let p25 := fun hu => cl456 hu p18 p24 p22
    let p26 := fun hu => cl558 hu p25 p18
    let p27 := of_not_ne (fun hu => cl665 p15 hu p26 p25 a2 p24)
    let p28 := fun hu => cl256 p27 hu
    let p29 := of_not_ne (fun hu => cl114 p28 p24 hu)
    let p30 := fun hu => cl402 p29 hu
    let p31 := fun hu => cl499 hu a4 a1 p30
    let p32 := fun hu => cl836 p8 p1 hu p9 p12 p31 a4
    cl46 p7 p32 p31
  have cl855 : col 17 ≠ 0 → col 28 ≠ 0 → col 1 ≠ 1 → col 41 = 0 → col 14 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl828 hu
    let p1 := of_not_ne (fun hu => cl70 a0 hu p0)
    let p2 := fun hu => cl341 p1 hu
    let p3 := of_not_ne (fun hu => cl114 a1 p2 hu)
    let p4 := fun hu => cl402 p3 hu
    let p5 := fun hu => cl433 a3 hu
    let p6 := of_not_ne (fun hu => cl752 p5 hu)
    let p7 := fun hu => cl201 hu p6
    let p8 := of_not_ne (fun hu => cl6 hu a2 p7)
    let p9 := fun hu => cl190 p8 hu
    let p10 := fun hu => cl499 hu a5 a2 p4
    let p11 := of_not_ne (fun hu => cl46 p9 hu p10)
    let p12 := fun hu => cl290 p11 hu
    let p13 := fun hu => cl689 a3 p2 p4 p12 p9 hu a5
    let p14 := fun hu => cl703 p0 p13 hu a0
    let p15 := fun hu => cl853 hu a4 a5
    let p16 := fun hu => cl326 a4 hu
    let p17 := of_not_ne (fun hu => cl158 hu p16 p15)
    let p18 := fun hu => cl418 hu p17
    let p19 := fun hu => cl344 p1 hu
    cl836 p14 p15 p11 p18 p19 p10 a5
  have cl856 : col 17 = 0 → col 32 = 0 → col 41 = 0 → col 14 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl220 hu a1
    let p1 := fun hu => cl343 a0 hu
    let p2 := fun hu => cl415 a1 hu
    let p3 := fun hu => cl346 a0 hu
    let p4 := of_not_ne (fun hu => cl753 p3 hu)
    let p5 := fun hu => cl422 hu p4
    let p6 := of_not_ne (fun hu => cl138 p2 p5 hu)
    let p7 := fun hu => cl414 hu p6
    let p8 := of_not_ne (fun hu => cl126 p1 hu p7)
    let p9 := fun hu => cl218 hu p8
    let p10 := fun hu => cl403 hu a1
    let p11 := fun hu => cl323 a3 hu
    let p12 := fun hu => cl428 hu p4
    let p13 := fun hu => cl433 a2 hu
    let p14 := of_not_ne (fun hu => cl752 p13 hu)
    let p15 := fun hu => cl201 hu p14
    let p16 := fun hu => cl424 hu a2
    let p17 := fun hu => cl352 hu a2
    let p18 := fun hu => cl337 a0 hu
    let p19 := fun hu => cl741 p11 hu p12 a4 p15 p16 p17 p18
    let p20 := of_not_ne (fun hu => cl118 p10 hu p19)
    let p21 := fun hu => cl239 hu p20
    let p22 := of_not_ne (fun hu => cl744 p21 hu)
    let p23 := fun hu => cl213 hu p22
    cl14 p0 p9 p23
  have cl857 : col 1 ≠ 1 → col 13 ≠ 2 → col 14 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl320 a2 hu
    let p1 := fun hu => cl854 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl403 hu p2
    let p4 := fun hu => cl220 hu p2
    let p5 := fun hu => cl326 a2 hu
    let p6 := fun hu => cl853 hu a2 a3
    let p7 := of_not_ne (fun hu => cl158 hu p5 p6)
    let p8 := fun hu => cl430 p7 hu
    let p9 := fun hu => cl620 hu p8 p5 a1
    let p10 := of_not_ne (fun hu => cl752 p8 hu)
    let p11 := fun hu => cl435 hu p10
    let p12 := of_not_ne (fun hu => cl166 hu p9 p11)
    let p13 := fun hu => cl856 hu p2 p12 a2 a3
    let p14 := of_not_ne (fun hu => cl855 p13 hu a0 p12 a2 a3)
    let p15 := fun hu => cl397 hu p14
    let p16 := fun hu => cl352 hu p12
    let p17 := fun hu => cl256 hu p14
    let p18 := fun hu => cl317 a2 hu
    let p19 := fun hu => cl572 hu p18 a3 a1
    let p20 := of_not_ne (fun hu => cl30 p17 p19 hu)
    let p21 := fun hu => cl255 p20 hu
    let p22 := of_not_ne (fun hu => cl78 p16 hu p21)
    let p23 := fun hu => cl350 p22 hu
    let p24 := of_not_ne (fun hu => cl110 p15 p23 hu)
    let p25 := fun hu => cl819 a1 hu
    let p26 := of_not_ne (fun hu => cl70 p13 hu p25)
    let p27 := fun hu => cl341 p26 hu
    let p28 := of_not_ne (fun hu => cl456 p24 hu p27 p25)
    let p29 := of_not_ne (fun hu => cl661 p28 hu)
    let p30 := fun hu => cl264 hu p29
    let p31 := of_not_ne (fun hu => cl746 hu p30)
    let p32 := fun hu => cl215 hu p31
    let p33 := of_not_ne (fun hu => cl14 p4 p32 hu)
    let p34 := fun hu => cl213 p33 hu
    let p35 := of_not_ne (fun hu => cl744 hu p34)
    let p36 := fun hu => cl239 p35 hu
    let p37 := of_not_ne (fun hu => cl118 p3 p36 hu)
    let p38 := fun hu => cl201 hu p10
    let p39 := of_not_ne (fun hu => cl6 hu a0 p38)
    let p40 := fun hu => cl190 p39 hu
    let p41 := fun hu => cl225 hu p20
    let p42 := of_not_ne (fun hu => cl18 a3 hu p41)
    let p43 := fun hu => cl227 p42 hu
    let p44 := of_not_ne (fun hu => cl46 p40 p43 hu)
    let p45 := fun hu => cl291 p44 hu
    let p46 := fun hu => cl323 a2 hu
    let p47 := of_not_ne (fun hu => cl518 p37 p45 p46 p40 hu a0)
    let p48 := fun hu => cl266 hu p22
    cl813 p47 p37 p46 p45 p48
  have cl858 : col 28 = 0 → col 36 = 2 → col 11 ≠ 1 → col 19 ≠ 0 → col 34 ≠ 0 → col 35 ≠ 1 → col 32 ≠ 1 → col 7 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl397 hu a0
    let p1 := fun hu => cl256 hu a0
    let p2 := of_not_ne (fun hu => cl30 p1 a7 hu)
    let p3 := fun hu => cl255 p2 hu
    let p4 := of_not_ne (fun hu => cl78 a3 hu p3)
    let p5 := fun hu => cl350 p4 hu
    let p6 := of_not_ne (fun hu => cl110 p0 p5 hu)
    let p7 := fun hu => cl115 a0 hu
    let p8 := fun hu => cl826 a2 hu
    let p9 := of_not_ne (fun hu => cl456 p6 hu p7 p8)
    let p10 := of_not_ne (fun hu => cl661 p9 hu)
    let p11 := fun hu => cl360 p10 hu
    let p12 := fun hu => cl722 hu a6 a4 p11
    let p13 := fun hu => cl264 hu p10
    let p14 := of_not_ne (fun hu => cl746 hu p13)
    let p15 := fun hu => cl215 hu p14
    let p16 := of_not_ne (fun hu => cl14 p12 p15 hu)
    let p17 := fun hu => cl222 p16 hu
    let p18 := of_not_ne (fun hu => cl130 hu a6 p17)
    let p19 := fun hu => cl403 hu p18
    let p20 := fun hu => cl213 p16 hu
    let p21 := of_not_ne (fun hu => cl744 hu p20)
    let p22 := fun hu => cl239 p21 hu
    let p23 := of_not_ne (fun hu => cl118 p19 p22 hu)
    let p24 := fun hu => cl384 hu a1
    let p25 := fun hu => cl266 hu p4
    let p26 := fun hu => cl273 hu a1
    let p27 := of_not_ne (fun hu => cl38 hu p25 p26)
    let p28 := fun hu => cl268 p27 hu
    let p29 := fun hu => cl818 hu a2 p28 p24 p22
    cl719 a5 p23 p24 p28 p29
  have cl859 : col 17 = 1 → col 28 ≠ 0 → col 1 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl347 a0 hu
    let p1 := of_not_ne (fun hu => cl753 hu p0)
    let p2 := fun hu => cl427 hu p1
    let p3 := fun hu => cl341 a0 hu
    let p4 := of_not_ne (fun hu => cl114 a1 p3 hu)
    let p5 := fun hu => cl402 p4 hu
    cl845 p2 a2 p5
  have cl860 : col 13 ≠ 2 → col 14 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl326 a1 hu
    let p1 := fun hu => cl853 hu a1 a2
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl418 hu p2
    let p4 := fun hu => cl430 p2 hu
    let p5 := fun hu => cl620 hu p4 p0 a0
    let p6 := of_not_ne (fun hu => cl752 p4 hu)
    let p7 := fun hu => cl435 hu p6
    let p8 := of_not_ne (fun hu => cl166 hu p5 p7)
    let p9 := of_not_ne (fun hu => cl857 hu a0 a1 a2)
    let p10 := fun hu => cl7 hu p9
    let p11 := of_not_ne (fun hu => cl843 p8 hu p10)
    let p12 := fun hu => cl191 p9 hu
    let p13 := fun hu => cl352 hu p8
    let p14 := fun hu => cl323 a1 hu
    let p15 := fun hu => cl320 a1 hu
    let p16 := fun hu => cl317 a1 hu
    let p17 := fun hu => cl572 hu p16 a2 a0
    let p18 := fun hu => cl858 hu p11 p12 p13 p3 p14 p15 p17
    let p19 := fun hu => cl859 hu p18 p10
    let p20 := fun hu => cl819 a0 hu
    let p21 := of_not_ne (fun hu => cl70 hu p19 p20)
    let p22 := fun hu => cl346 p21 hu
    let p23 := of_not_ne (fun hu => cl753 p22 hu)
    let p24 := fun hu => cl422 hu p23
    let p25 := fun hu => cl856 p21 hu p8 a1 a2
    let p26 := of_not_ne (fun hu => cl130 p25 p15 hu)
    let p27 := fun hu => cl417 p26 hu
    cl138 p3 p24 p27
  have cl861 : col 1 = 1 → col 14 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl852 hu a2
    let p1 := of_not_ne (fun hu => cl860 hu a1 a2)
    let p2 := fun hu => cl252 hu p1
    let p3 := of_not_ne (fun hu => cl30 hu p0 p2)
    let p4 := fun hu => cl253 p3 hu
    let p5 := fun hu => cl256 p3 hu
    let p6 := fun hu => cl7 hu a0
    let p7 := fun hu => cl859 hu p5 p6
    let p8 := fun hu => cl191 a0 hu
    let p9 := fun hu => cl826 p8 hu
    let p10 := of_not_ne (fun hu => cl70 hu p7 p9)
    let p11 := fun hu => cl320 a1 hu
    let p12 := fun hu => cl326 a1 hu
    let p13 := fun hu => cl853 hu a1 a2
    let p14 := of_not_ne (fun hu => cl158 hu p12 p13)
    let p15 := fun hu => cl418 hu p14
    let p16 := fun hu => cl346 p10 hu
    let p17 := of_not_ne (fun hu => cl753 p16 hu)
    let p18 := fun hu => cl422 hu p17
    let p19 := of_not_ne (fun hu => cl138 p15 p18 hu)
    let p20 := fun hu => cl417 hu p19
    let p21 := of_not_ne (fun hu => cl130 hu p11 p20)
    let p22 := fun hu => cl856 p10 p21 hu a1 a2
    let p23 := fun hu => cl315 p1 hu
    let p24 := of_not_ne (fun hu => cl166 p22 hu p23)
    let p25 := fun hu => cl353 hu p24
    let p26 := of_not_ne (fun hu => cl78 p4 p25 hu)
    let p27 := fun hu => cl267 hu p26
    let p28 := fun hu => cl323 a1 hu
    let p29 := fun hu => cl403 hu p21
    let p30 := fun hu => cl414 hu p19
    let p31 := fun hu => cl722 hu p11 p15 p30
    let p32 := fun hu => cl343 p10 hu
    let p33 := of_not_ne (fun hu => cl126 p32 hu p30)
    let p34 := fun hu => cl218 hu p33
    let p35 := of_not_ne (fun hu => cl14 p31 p34 hu)
    let p36 := fun hu => cl213 p35 hu
    let p37 := of_not_ne (fun hu => cl744 hu p36)
    let p38 := fun hu => cl239 p37 hu
    let p39 := of_not_ne (fun hu => cl118 p29 p38 hu)
    let p40 := fun hu => cl408 p39 hu
    let p41 := of_not_ne (fun hu => cl142 hu p28 p40)
    let p42 := fun hu => cl391 hu p41
    let p43 := fun hu => cl337 p10 hu
    let p44 := fun hu => cl709 hu p43 p27 p4
    let p45 := fun hu => cl710 p39 p44 hu p28
    let p46 := of_not_ne (fun hu => cl46 hu p8 p45)
    let p47 := fun hu => cl292 p46 hu
    let p48 := of_not_ne (fun hu => cl740 a0 p28 p39 hu p4 p43)
    let p49 := fun hu => cl271 hu p48
    let p50 := fun hu => cl411 p39 hu
    let p51 := of_not_ne (fun hu => cl750 hu p50)
    let p52 := fun hu => cl395 hu p51
    cl765 p27 p42 p47 p49 p4 p52 p43
  have cl862 : col 17 = 0 → col 14 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl320 a1 hu
    let p1 := fun hu => cl326 a1 hu
    let p2 := fun hu => cl853 hu a1 a2
    let p3 := of_not_ne (fun hu => cl158 hu p1 p2)
    let p4 := fun hu => cl418 hu p3
    let p5 := fun hu => cl346 a0 hu
    let p6 := of_not_ne (fun hu => cl753 p5 hu)
    let p7 := fun hu => cl422 hu p6
    let p8 := of_not_ne (fun hu => cl138 p4 p7 hu)
    let p9 := fun hu => cl417 hu p8
    let p10 := of_not_ne (fun hu => cl130 hu p0 p9)
    let p11 := fun hu => cl403 hu p10
    let p12 := fun hu => cl323 a1 hu
    let p13 := fun hu => cl428 hu p6
    let p14 := fun hu => cl430 p3 hu
    let p15 := of_not_ne (fun hu => cl752 p14 hu)
    let p16 := fun hu => cl201 hu p15
    let p17 := fun hu => cl861 hu a1 a2
    let p18 := of_not_ne (fun hu => cl6 hu p17 p16)
    let p19 := fun hu => cl193 p18 hu
    let p20 := fun hu => cl852 hu a2
    let p21 := of_not_ne (fun hu => cl860 hu a1 a2)
    let p22 := fun hu => cl252 hu p21
    let p23 := of_not_ne (fun hu => cl30 hu p20 p22)
    let p24 := fun hu => cl253 p23 hu
    let p25 := fun hu => cl337 a0 hu
    let p26 := fun hu => cl741 p12 hu p13 a2 p16 p19 p24 p25
    let p27 := of_not_ne (fun hu => cl118 p11 hu p26)
    let p28 := fun hu => cl239 hu p27
    let p29 := fun hu => cl414 hu p8
    let p30 := fun hu => cl722 hu p0 p4 p29
    let p31 := fun hu => cl343 a0 hu
    let p32 := of_not_ne (fun hu => cl126 p31 hu p29)
    let p33 := fun hu => cl218 hu p32
    let p34 := of_not_ne (fun hu => cl14 p30 p33 hu)
    let p35 := fun hu => cl213 p34 hu
    cl744 p28 p35
  have cl863 : col 14 = 1 → col 4 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl853 hu a0 a1
    let p1 := fun hu => cl862 hu a0 a1
    let p2 := fun hu => cl828 hu
    let p3 := of_not_ne (fun hu => cl70 p1 hu p2)
    let p4 := fun hu => cl852 hu a1
    let p5 := of_not_ne (fun hu => cl860 hu a0 a1)
    let p6 := fun hu => cl252 hu p5
    let p7 := of_not_ne (fun hu => cl30 hu p4 p6)
    let p8 := fun hu => cl256 p7 hu
    let p9 := of_not_ne (fun hu => cl859 p3 p8 hu)
    let p10 := fun hu => cl190 p9 hu
    let p11 := fun hu => cl861 hu a0 a1
    let p12 := fun hu => cl341 p3 hu
    let p13 := of_not_ne (fun hu => cl114 p8 p12 hu)
    let p14 := fun hu => cl402 p13 hu
    let p15 := fun hu => cl499 hu a1 p11 p14
    let p16 := of_not_ne (fun hu => cl46 p10 hu p15)
    let p17 := fun hu => cl326 a0 hu
    let p18 := of_not_ne (fun hu => cl158 hu p17 p0)
    let p19 := fun hu => cl418 hu p18
    let p20 := fun hu => cl344 p3 hu
    let p21 := of_not_ne (fun hu => cl836 hu p0 p16 p19 p20 p15 a1)
    let p22 := fun hu => cl253 p7 hu
    let p23 := fun hu => cl855 p1 p8 p11 hu a0 a1
    let p24 := fun hu => cl315 p5 hu
    let p25 := of_not_ne (fun hu => cl166 p23 hu p24)
    let p26 := fun hu => cl353 hu p25
    let p27 := of_not_ne (fun hu => cl78 p22 p26 hu)
    let p28 := fun hu => cl267 hu p27
    let p29 := fun hu => cl193 p9 hu
    let p30 := fun hu => cl290 p16 hu
    let p31 := fun hu => cl670 hu p28 p29 p30 p10
    cl486 p21 p8 p20 p31 p2
  have cl864 : col 28 ≠ 0 → col 1 ≠ 1 → col 36 ≠ 0 → col 27 ≠ 0 → col 3 = 2 → col 17 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl344 a5 hu
    let p1 := fun hu => cl73 a5 hu
    let p2 := of_not_ne (fun hu => cl486 a4 a0 p0 hu p1)
    let p3 := fun hu => cl341 a5 hu
    let p4 := of_not_ne (fun hu => cl114 a0 p3 hu)
    let p5 := fun hu => cl842 a4 hu a6
    let p6 := of_not_ne (fun hu => cl506 p4 a3 p5 hu)
    let p7 := of_not_ne (fun hu => cl544 a4 p0 hu p1)
    let p8 := of_not_ne (fun hu => cl824 p6 hu p7)
    let p9 := fun hu => cl41 p8 hu
    let p10 := of_not_ne (fun hu => cl859 a5 a0 hu)
    let p11 := fun hu => cl190 p10 hu
    let p12 := fun hu => cl402 p4 hu
    let p13 := fun hu => cl499 hu a6 a1 p12
    let p14 := of_not_ne (fun hu => cl46 p11 hu p13)
    let p15 := fun hu => cl290 p14 hu
    cl670 p2 p9 a2 p15 p11
  have cl865 : col 9 = 1 → col 28 = 0 → col 36 ≠ 0 → col 2 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl266 a0 hu
    let p1 := fun hu => cl256 hu a1
    let p2 := fun hu => cl116 a1 hu
    let p3 := fun hu => cl837 p2 hu a4
    let p4 := of_not_ne (fun hu => cl30 p1 p3 hu)
    let p5 := fun hu => cl255 p4 hu
    let p6 := of_not_ne (fun hu => cl78 hu p0 p5)
    let p7 := fun hu => cl252 p4 hu
    let p8 := fun hu => cl272 a0 hu
    let p9 := fun hu => cl863 hu a4
    let p10 := of_not_ne (fun hu => cl772 a2 a4 p7 p8 a3 p5 p9 hu p2)
    cl352 p6 p10
  have cl866 : col 9 = 0 → col 11 = 2 → col 19 ≠ 2 → col 13 ≠ 2 → col 11 ≠ 0 → col 3 ≠ 1 → col 42 = 2 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl265 a0 hu
    let p1 := of_not_ne (fun hu => cl78 p0 hu a2)
    let p2 := fun hu => cl353 p1 hu
    let p3 := fun hu => cl435 hu a6
    let p4 := of_not_ne (fun hu => cl166 hu p2 p3)
    let p5 := fun hu => cl313 hu p4
    let p6 := of_not_ne (fun hu => cl54 p5 hu a3)
    let p7 := fun hu => cl311 p6 hu
    let p8 := fun hu => cl432 hu a6
    let p9 := of_not_ne (fun hu => cl158 hu p7 p8)
    let p10 := fun hu => cl325 hu p9
    let p11 := of_not_ne (fun hu => cl721 a7 hu p10 a4 a5)
    let p12 := fun hu => cl291 a1 hu
    let p13 := fun hu => cl720 hu p10 p7 a3 p12
    let p14 := of_not_ne (fun hu => cl491 p11 p13 hu)
    let p15 := fun hu => cl268 a0 hu
    cl710 p14 p15 a1 p13
  have cl867 : col 1 ≠ 1 → col 36 ≠ 0 → col 2 ≠ 2 → col 27 ≠ 0 → col 3 = 2 → col 17 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl863 hu a6
    let p1 := of_not_ne (fun hu => cl864 hu a0 a1 a3 a4 a5 a6)
    let p2 := fun hu => cl400 p1 hu
    let p3 := fun hu => cl806 hu p2
    let p4 := of_not_ne (fun hu => cl6 hu a0 p3)
    let p5 := fun hu => cl190 p4 hu
    let p6 := fun hu => cl256 hu p1
    let p7 := fun hu => cl842 a4 hu a6
    let p8 := of_not_ne (fun hu => cl30 p6 p7 hu)
    let p9 := fun hu => cl225 hu p8
    let p10 := of_not_ne (fun hu => cl18 a6 hu p9)
    let p11 := fun hu => cl227 p10 hu
    let p12 := of_not_ne (fun hu => cl46 p5 p11 hu)
    let p13 := fun hu => cl865 hu p1 a1 a2 a6
    let p14 := fun hu => cl344 a5 hu
    let p15 := fun hu => cl73 a5 hu
    let p16 := of_not_ne (fun hu => cl544 a4 p14 hu p15)
    let p17 := fun hu => cl824 hu p13 p16
    let p18 := fun hu => cl252 p8 hu
    let p19 := fun hu => cl17 hu a4
    let p20 := fun hu => cl347 a5 hu
    let p21 := of_not_ne (fun hu => cl753 hu p20)
    let p22 := fun hu => cl436 hu p21
    let p23 := of_not_ne (fun hu => cl752 p22 hu)
    let p24 := fun hu => cl866 hu p12 p17 p18 p5 p19 p23 p0
    let p25 := of_not_ne (fun hu => cl38 p24 p13 hu)
    let p26 := fun hu => cl273 p25 hu
    let p27 := of_not_ne (fun hu => cl146 a1 hu p26)
    let p28 := of_not_ne (fun hu => cl754 p27 p3 hu)
    let p29 := fun hu => cl313 hu p28
    let p30 := of_not_ne (fun hu => cl54 p29 hu p18)
    let p31 := fun hu => cl311 p30 hu
    let p32 := fun hu => cl432 hu p23
    let p33 := of_not_ne (fun hu => cl158 hu p31 p32)
    let p34 := fun hu => cl325 hu p33
    let p35 := of_not_ne (fun hu => cl721 p0 hu p34 p5 p19)
    let p36 := fun hu => cl291 p12 hu
    let p37 := fun hu => cl720 hu p34 p31 p18 p36
    let p38 := of_not_ne (fun hu => cl491 p35 p37 hu)
    cl518 p38 p36 p37 p5 p26 a0
  have cl868 : col 36 ≠ 0 → col 23 = 0 → col 3 = 2 → col 17 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl213 a2 hu
    let p1 := of_not_ne (fun hu => cl744 hu p0)
    let p2 := fun hu => cl239 p1 hu
    let p3 := fun hu => cl184 hu a1
    let p4 := of_not_ne (fun hu => cl743 p3 hu)
    let p5 := fun hu => cl180 p4 hu
    let p6 := fun hu => cl376 a1 hu
    let p7 := of_not_ne (fun hu => cl867 hu a0 p5 p6 a2 a3 a4)
    let p8 := fun hu => cl194 p7 hu
    let p9 := of_not_ne (fun hu => cl146 a0 p8 hu)
    let p10 := fun hu => cl7 hu p7
    let p11 := of_not_ne (fun hu => cl859 a3 hu p10)
    let p12 := fun hu => cl865 hu p11 a0 p5 a4
    let p13 := fun hu => cl824 hu p12 a1
    let p14 := of_not_ne (fun hu => cl576 p9 p12 p13 hu)
    let p15 := fun hu => cl313 hu p14
    let p16 := fun hu => cl256 hu p11
    let p17 := fun hu => cl842 a2 hu a4
    let p18 := of_not_ne (fun hu => cl30 p16 p17 hu)
    let p19 := fun hu => cl252 p18 hu
    let p20 := of_not_ne (fun hu => cl54 p15 hu p19)
    let p21 := fun hu => cl311 p20 hu
    let p22 := fun hu => cl347 a3 hu
    let p23 := of_not_ne (fun hu => cl753 hu p22)
    let p24 := fun hu => cl436 hu p23
    let p25 := of_not_ne (fun hu => cl752 p24 hu)
    let p26 := fun hu => cl432 hu p25
    let p27 := of_not_ne (fun hu => cl158 hu p21 p26)
    let p28 := fun hu => cl325 hu p27
    let p29 := fun hu => cl191 p7 hu
    let p30 := fun hu => cl273 hu p9
    let p31 := of_not_ne (fun hu => cl38 hu p12 p30)
    let p32 := fun hu => cl268 p31 hu
    let p33 := fun hu => cl384 hu p9
    let p34 := fun hu => cl818 hu p29 p32 p33 p2
    let p35 := fun hu => cl720 hu p28 p21 p19 p34
    let p36 := fun hu => cl813 p9 hu p35 p34 p12
    let p37 := of_not_ne (fun hu => cl118 hu p2 p36)
    let p38 := fun hu => cl406 p37 hu
    let p39 := fun hu => cl863 hu a4
    let p40 := of_not_ne (fun hu => cl58 p28 p39 hu)
    let p41 := fun hu => cl324 p40 hu
    cl142 p38 p35 p41
  have cl869 : col 3 = 2 → col 17 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl863 hu a2
    let p1 := fun hu => cl828 hu
    let p2 := of_not_ne (fun hu => cl70 a1 hu p1)
    let p3 := fun hu => cl344 p2 hu
    let p4 := of_not_ne (fun hu => cl544 a0 p3 hu p1)
    let p5 := of_not_ne (fun hu => cl868 hu p4 a0 p2 a2)
    let p6 := fun hu => cl193 hu p5
    let p7 := of_not_ne (fun hu => cl859 p2 hu p6)
    let p8 := fun hu => cl256 hu p7
    let p9 := fun hu => cl842 a0 hu a2
    let p10 := of_not_ne (fun hu => cl30 p8 p9 hu)
    let p11 := fun hu => cl252 p10 hu
    let p12 := fun hu => cl424 p5 hu
    let p13 := fun hu => cl774 hu p11 p0 p12
    let p14 := fun hu => cl347 p2 hu
    let p15 := of_not_ne (fun hu => cl753 hu p14)
    let p16 := fun hu => cl427 hu p15
    let p17 := of_not_ne (fun hu => cl845 p16 p6 hu)
    let p18 := fun hu => cl234 hu p17
    let p19 := of_not_ne (fun hu => cl18 a2 hu p18)
    let p20 := fun hu => cl230 p19 hu
    let p21 := of_not_ne (fun hu => cl74 p13 p20 hu)
    let p22 := fun hu => cl318 hu p21
    let p23 := of_not_ne (fun hu => cl58 hu p0 p22)
    let p24 := fun hu => cl322 p23 hu
    let p25 := fun hu => cl333 hu p21
    let p26 := fun hu => cl147 p5 hu
    let p27 := fun hu => cl806 hu p16
    let p28 := fun hu => cl184 hu p4
    let p29 := of_not_ne (fun hu => cl743 p28 hu)
    let p30 := fun hu => cl180 p29 hu
    let p31 := of_not_ne (fun hu => cl775 hu p25 p5 p26 p27 p30)
    let p32 := fun hu => cl335 p31 hu
    let p33 := fun hu => cl116 p7 hu
    let p34 := of_not_ne (fun hu => cl795 p11 a2 p9 p0 p30 p27 hu p12 p33)
    let p35 := fun hu => cl408 p34 hu
    cl142 p24 p32 p35
  have cl870 : col 13 ≠ 2 → col 41 ≠ 0 → col 18 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl863 hu a3
    let p1 := fun hu => cl774 hu a0 p0 a1
    let p2 := fun hu => cl852 hu a3
    let p3 := fun hu => cl503 hu p2 a3 a0
    cl74 p1 p3 a2
  have cl871 : col 28 ≠ 0 → col 16 ≠ 0 → col 26 = 1 → col 17 = 1 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl859 a3 a0 hu)
    let p1 := fun hu => cl193 p0 hu
    let p2 := fun hu => cl7 p0 hu
    let p3 := fun hu => cl341 a3 hu
    let p4 := of_not_ne (fun hu => cl114 a0 p3 hu)
    let p5 := fun hu => cl402 p4 hu
    let p6 := fun hu => cl499 hu a4 p2 p5
    cl702 a2 p1 a1 p6 p2
  have cl872 : col 17 ≠ 0 → col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl863 hu a2
    let p1 := fun hu => cl869 hu a0 a2
    let p2 := fun hu => cl828 hu
    let p3 := of_not_ne (fun hu => cl70 a0 hu p2)
    let p4 := fun hu => cl347 p3 hu
    let p5 := of_not_ne (fun hu => cl753 hu p4)
    let p6 := fun hu => cl436 hu p5
    let p7 := of_not_ne (fun hu => cl752 p6 hu)
    let p8 := fun hu => cl432 hu p7
    let p9 := fun hu => cl344 p3 hu
    let p10 := of_not_ne (fun hu => cl831 hu p0 p1 p8 a1 p9)
    let p11 := fun hu => cl403 hu p10
    let p12 := fun hu => cl833 hu p1 p8 a1 p9
    let p13 := fun hu => cl696 hu p1 p12
    let p14 := of_not_ne (fun hu => cl118 p11 hu p13)
    let p15 := fun hu => cl407 p14 hu
    let p16 := fun hu => cl319 hu p10
    let p17 := of_not_ne (fun hu => cl58 p16 p0 hu)
    let p18 := fun hu => cl324 p17 hu
    let p19 := of_not_ne (fun hu => cl142 hu p15 p18)
    let p20 := fun hu => cl334 hu p19
    let p21 := of_not_ne (fun hu => cl829 p15 p13 hu p18)
    let p22 := of_not_ne (fun hu => cl871 hu p20 p21 p3 a2)
    let p23 := fun hu => cl256 hu p22
    let p24 := fun hu => cl852 hu a2
    let p25 := of_not_ne (fun hu => cl30 p23 p24 hu)
    let p26 := fun hu => cl252 p25 hu
    let p27 := fun hu => cl220 hu p10
    let p28 := of_not_ne (fun hu => cl14 p27 hu p1)
    let p29 := fun hu => cl215 p28 hu
    let p30 := of_not_ne (fun hu => cl746 p29 hu)
    let p31 := fun hu => cl264 p30 hu
    let p32 := fun hu => cl661 hu p31
    let p33 := fun hu => cl338 p3 hu
    let p34 := of_not_ne (fun hu => cl94 p32 p33 hu)
    let p35 := fun hu => cl378 p34 hu
    let p36 := fun hu => cl558 hu p35 p32
    let p37 := fun hu => cl341 p3 hu
    let p38 := fun hu => cl665 hu p23 p36 p35 p26 p37
    let p39 := fun hu => cl318 p17 hu
    cl870 p26 p38 p39 a2
  have cl873 : col 35 ≠ 2 → col 35 ≠ 0 → col 29 ≠ 2 → col 7 = 2 → col 17 = 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl252 a3 hu
    let p1 := of_not_ne (fun hu => cl142 a1 hu a0)
    let p2 := fun hu => cl225 hu a3
    let p3 := fun hu => cl337 a4 hu
    let p4 := fun hu => cl730 p1 a2 p0 p2 hu p3
    let p5 := of_not_ne (fun hu => cl870 p0 p4 hu a5)
    let p6 := fun hu => cl323 hu p1
    let p7 := fun hu => cl759 p5 hu p6 a0
    let p8 := fun hu => cl71 a4 hu
    let p9 := fun hu => cl340 a4 hu
    let p10 := fun hu => cl255 a3 hu
    let p11 := fun hu => cl33 hu a3
    let p12 := fun hu => cl335 hu p1
    let p13 := fun hu => cl333 hu p5
    let p14 := of_not_ne (fun hu => cl66 hu p12 p13)
    let p15 := fun hu => cl289 hu p14
    cl641 p5 p7 p8 p9 p4 p10 p11 p15 p0
  have cl874 : col 29 ≠ 2 → col 7 = 2 → col 29 ≠ 1 → col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl872 hu a3 a4)
    let p1 := fun hu => cl340 p0 hu
    let p2 := fun hu => cl33 hu a1
    let p3 := fun hu => cl252 a1 hu
    let p4 := of_not_ne (fun hu => cl118 hu a2 a0)
    let p5 := fun hu => cl406 p4 hu
    let p6 := of_not_ne (fun hu => cl873 hu p5 a0 a1 p0 a4)
    let p7 := fun hu => cl145 hu p6
    let p8 := fun hu => cl863 hu a4
    let p9 := fun hu => cl324 hu p6
    let p10 := of_not_ne (fun hu => cl58 hu p8 p9)
    let p11 := fun hu => cl325 p10 hu
    let p12 := fun hu => cl346 p0 hu
    let p13 := of_not_ne (fun hu => cl753 p12 hu)
    let p14 := fun hu => cl422 hu p13
    let p15 := of_not_ne (fun hu => cl138 a3 p14 hu)
    let p16 := fun hu => cl420 p15 hu
    let p17 := of_not_ne (fun hu => cl158 p11 hu p16)
    let p18 := fun hu => cl311 hu p17
    let p19 := of_not_ne (fun hu => cl54 hu p18 p3)
    let p20 := fun hu => cl313 p19 hu
    let p21 := of_not_ne (fun hu => cl790 p1 p2 a4 p3 p7 hu a0 p20)
    let p22 := fun hu => cl789 hu p1 p2 a4 p3 p7 a0 p20
    let p23 := fun hu => cl799 p8 p3 p22 p2 hu a0 p20
    cl754 p21 p23 p20
  have cl875 : col 41 ≠ 0 → col 16 ≠ 1 → col 35 ≠ 2 → col 19 ≠ 2 → col 13 ≠ 2 → col 17 = 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl870 a4 a0 hu a6)
    let p1 := fun hu => cl863 hu a6
    let p2 := fun hu => cl759 p0 hu p1 a2
    let p3 := fun hu => cl71 a5 hu
    let p4 := fun hu => cl340 a5 hu
    let p5 := fun hu => cl852 hu a6
    let p6 := fun hu => cl333 hu p0
    let p7 := of_not_ne (fun hu => cl66 hu a1 p6)
    let p8 := fun hu => cl289 hu p7
    cl641 p0 p2 p3 p4 a0 a3 p5 p8 a4
  have cl876 : col 41 = 0 → col 29 = 2 → col 13 ≠ 2 → col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl863 hu a4
    let p1 := fun hu => cl313 hu a0
    let p2 := of_not_ne (fun hu => cl54 p1 hu a2)
    let p3 := fun hu => cl311 p2 hu
    let p4 := fun hu => cl433 a0 hu
    let p5 := of_not_ne (fun hu => cl752 p4 hu)
    let p6 := fun hu => cl432 hu p5
    let p7 := of_not_ne (fun hu => cl158 hu p3 p6)
    let p8 := fun hu => cl325 hu p7
    let p9 := of_not_ne (fun hu => cl872 hu a3 a4)
    let p10 := fun hu => cl346 p9 hu
    let p11 := of_not_ne (fun hu => cl753 p10 hu)
    let p12 := fun hu => cl428 hu p11
    let p13 := fun hu => cl201 hu p5
    let p14 := fun hu => cl424 hu a0
    let p15 := fun hu => cl352 hu a0
    let p16 := fun hu => cl337 p9 hu
    let p17 := fun hu => cl240 hu a1
    let p18 := of_not_ne (fun hu => cl744 hu p17)
    let p19 := fun hu => cl212 hu p18
    cl739 p0 p8 a1 p12 a4 p13 p14 p15 p16 p19
  have cl877 : col 7 = 2 → col 29 ≠ 1 → col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl863 hu a3
    let p1 := fun hu => cl252 a0 hu
    let p2 := of_not_ne (fun hu => cl874 hu a0 a1 a2 a3)
    let p3 := fun hu => cl876 hu p2 p1 a2 a3
    let p4 := of_not_ne (fun hu => cl870 p1 p3 hu a3)
    let p5 := fun hu => cl318 hu p4
    let p6 := of_not_ne (fun hu => cl58 hu p0 p5)
    let p7 := fun hu => cl408 p2 hu
    let p8 := fun hu => cl255 a0 hu
    let p9 := of_not_ne (fun hu => cl872 hu a2 a3)
    let p10 := of_not_ne (fun hu => cl875 p3 hu p7 p8 p1 p9 a3)
    let p11 := fun hu => cl335 p10 hu
    let p12 := of_not_ne (fun hu => cl142 hu p11 p7)
    cl322 p6 p12
  have cl878 : col 18 ≠ 0 → col 19 ≠ 2 → col 14 ≠ 1 → col 41 ≠ 0 → col 1 ≠ 2 → col 4 ≠ 0 → col 19 ≠ 0 → col 7 ≠ 1 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl754 hu a4 a3
    cl767 a1 a0 a5 p0 a4 a7 a6 a2 a8 a3
  have cl879 : col 13 ≠ 2 → col 41 ≠ 0 → col 35 ≠ 2 → col 19 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl870 a0 a1 hu a4)
    let p1 := fun hu => cl76 hu p0
    let p2 := fun hu => cl852 hu a4
    let p3 := fun hu => cl552 hu p2 a0 a1
    let p4 := fun hu => cl863 hu a4
    let p5 := fun hu => cl759 p0 hu p4 a2
    cl878 p1 p3 p4 a1 p5 a4 a3 p2 a2
  have cl880 : col 41 ≠ 0 → col 29 = 2 → col 3 = 0 → col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl872 hu a3 a4)
    let p1 := fun hu => cl346 p0 hu
    let p2 := of_not_ne (fun hu => cl753 p1 hu)
    let p3 := fun hu => cl428 hu p2
    let p4 := fun hu => cl220 a2 hu
    let p5 := fun hu => cl863 hu a4
    let p6 := fun hu => cl852 hu a4
    let p7 := fun hu => cl121 hu a1
    let p8 := fun hu => cl877 hu p7 a3 a4
    let p9 := of_not_ne (fun hu => cl30 hu p6 p8)
    let p10 := fun hu => cl256 p9 hu
    let p11 := fun hu => cl253 p9 hu
    let p12 := fun hu => cl408 a1 hu
    let p13 := of_not_ne (fun hu => cl879 hu a0 p12 p11 a4)
    let p14 := fun hu => cl315 p13 hu
    let p15 := of_not_ne (fun hu => cl166 a0 hu p14)
    let p16 := fun hu => cl353 hu p15
    let p17 := of_not_ne (fun hu => cl78 p11 p16 hu)
    let p18 := fun hu => cl267 hu p17
    let p19 := fun hu => cl351 p17 hu
    let p20 := fun hu => cl337 p0 hu
    let p21 := fun hu => cl558 hu p19 p20
    let p22 := fun hu => cl783 hu p4 p5 a4 p10 p18 p21 a0
    let p23 := fun hu => cl425 hu p15
    let p24 := of_not_ne (fun hu => cl146 p22 p23 hu)
    let p25 := fun hu => cl195 hu p24
    let p26 := fun hu => cl15 a2 hu
    let p27 := fun hu => cl766 hu a4 p3 p25 p11 p5 a1 a0 p20 p26
    let p28 := fun hu => cl309 p13 hu
    let p29 := of_not_ne (fun hu => cl74 p27 hu p28)
    let p30 := fun hu => cl230 hu p29
    let p31 := of_not_ne (fun hu => cl18 a4 p30 hu)
    let p32 := fun hu => cl733 hu p28 p5 p4 a4 p22 p11 p20
    let p33 := of_not_ne (fun hu => cl6 hu p32 p25)
    let p34 := fun hu => cl196 p33 hu
    let p35 := of_not_ne (fun hu => cl154 p34 p3 hu)
    cl234 p31 p35
  have cl881 : col 29 = 2 → col 3 = 0 → col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl863 hu a3
    let p1 := of_not_ne (fun hu => cl872 hu a2 a3)
    let p2 := fun hu => cl346 p1 hu
    let p3 := of_not_ne (fun hu => cl753 p2 hu)
    let p4 := fun hu => cl428 hu p3
    let p5 := of_not_ne (fun hu => cl880 hu a0 a1 a2 a3)
    let p6 := fun hu => cl433 p5 hu
    let p7 := of_not_ne (fun hu => cl752 p6 hu)
    let p8 := fun hu => cl201 hu p7
    let p9 := fun hu => cl424 hu p5
    let p10 := fun hu => cl852 hu a3
    let p11 := fun hu => cl121 hu a0
    let p12 := fun hu => cl877 hu p11 a2 a3
    let p13 := of_not_ne (fun hu => cl30 hu p10 p12)
    let p14 := fun hu => cl253 p13 hu
    let p15 := fun hu => cl337 p1 hu
    let p16 := fun hu => cl15 a1 hu
    let p17 := of_not_ne (fun hu => cl739 p0 hu a0 p4 a3 p8 p9 p14 p15 p16)
    let p18 := fun hu => cl316 p17 hu
    let p19 := of_not_ne (fun hu => cl876 p5 a0 hu a2 a3)
    let p20 := fun hu => cl309 p19 hu
    let p21 := of_not_ne (fun hu => cl74 p18 hu p20)
    let p22 := fun hu => cl230 hu p21
    let p23 := fun hu => cl220 a1 hu
    let p24 := fun hu => cl733 hu p20 p0 p23 a3 p9 p14 p15
    let p25 := of_not_ne (fun hu => cl6 hu p24 p8)
    let p26 := fun hu => cl196 p25 hu
    let p27 := of_not_ne (fun hu => cl154 p26 p4 hu)
    let p28 := fun hu => cl234 hu p27
    cl18 a3 p22 p28
  have cl882 : col 41 = 0 → col 3 = 0 → col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl863 hu a3
    let p1 := fun hu => cl220 a1 hu
    let p2 := fun hu => cl881 hu a1 a2 a3
    let p3 := of_not_ne (fun hu => cl872 hu a2 a3)
    let p4 := fun hu => cl346 p3 hu
    let p5 := of_not_ne (fun hu => cl753 p4 hu)
    let p6 := fun hu => cl428 hu p5
    let p7 := fun hu => cl433 a0 hu
    let p8 := of_not_ne (fun hu => cl752 p7 hu)
    let p9 := fun hu => cl201 hu p8
    let p10 := fun hu => cl424 hu a0
    let p11 := fun hu => cl352 hu a0
    let p12 := fun hu => cl337 p3 hu
    let p13 := of_not_ne (fun hu => cl734 p0 hu p1 p2 p6 a3 p9 p10 p11 p12)
    let p14 := fun hu => cl316 p13 hu
    let p15 := fun hu => cl313 hu a0
    let p16 := fun hu => cl325 p13 hu
    let p17 := fun hu => cl432 hu p8
    let p18 := of_not_ne (fun hu => cl158 p16 hu p17)
    let p19 := fun hu => cl311 hu p18
    let p20 := of_not_ne (fun hu => cl54 p15 p19 hu)
    let p21 := fun hu => cl309 p20 hu
    let p22 := of_not_ne (fun hu => cl74 p14 hu p21)
    let p23 := fun hu => cl230 hu p22
    let p24 := of_not_ne (fun hu => cl18 a3 p23 hu)
    let p25 := fun hu => cl733 hu p21 p0 p1 a3 p10 p11 p12
    let p26 := of_not_ne (fun hu => cl6 hu p25 p9)
    let p27 := fun hu => cl196 p26 hu
    let p28 := of_not_ne (fun hu => cl154 p27 p6 hu)
    cl234 p24 p28
  have cl883 : col 13 = 2 → col 1 ≠ 2 → col 41 ≠ 0 → col 29 ≠ 2 → col 19 ≠ 0 → col 32 ≠ 0 → col 17 = 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl863 hu a7
    let p1 := fun hu => cl309 a0 hu
    let p2 := fun hu => cl346 a6 hu
    let p3 := of_not_ne (fun hu => cl753 p2 hu)
    let p4 := fun hu => cl428 hu p3
    let p5 := fun hu => cl340 a6 hu
    let p6 := fun hu => cl315 a0 hu
    let p7 := of_not_ne (fun hu => cl166 a2 hu p6)
    let p8 := fun hu => cl353 hu p7
    let p9 := of_not_ne (fun hu => cl78 a4 p8 hu)
    let p10 := fun hu => cl267 hu p9
    let p11 := fun hu => cl351 p9 hu
    let p12 := fun hu => cl337 a6 hu
    let p13 := fun hu => cl558 hu p11 p12
    cl784 a5 p0 p1 p4 a7 p5 a4 p10 p13 a1 a3 a2 p12
  have cl884 : col 1 ≠ 2 → col 41 ≠ 0 → col 29 ≠ 2 → col 19 ≠ 0 → col 32 ≠ 0 → col 17 = 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl340 a5 hu
    let p1 := fun hu => cl852 hu a6
    let p2 := fun hu => cl883 hu a0 a1 a2 a3 a4 a5 a6
    let p3 := fun hu => cl754 hu a0 a1
    let p4 := of_not_ne (fun hu => cl790 p0 p1 a6 p2 hu p3 a2 a1)
    let p5 := fun hu => cl863 hu a6
    let p6 := fun hu => cl774 hu p2 p5 a1
    let p7 := fun hu => cl552 hu p1 p2 a1
    let p8 := of_not_ne (fun hu => cl878 p6 p7 p5 a1 a0 a6 a3 p1 hu)
    cl145 p4 p8
  have cl885 : col 3 = 0 → col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl863 hu a2
    let p1 := fun hu => cl852 hu a2
    let p2 := fun hu => cl882 hu a0 a1 a2
    let p3 := fun hu => cl881 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => cl872 hu a1 a2)
    let p5 := fun hu => cl346 p4 hu
    let p6 := of_not_ne (fun hu => cl753 p5 hu)
    let p7 := fun hu => cl422 hu p6
    let p8 := of_not_ne (fun hu => cl138 a1 p7 hu)
    let p9 := fun hu => cl414 hu p8
    let p10 := of_not_ne (fun hu => cl722 a0 hu a1 p9)
    let p11 := fun hu => cl404 hu p10
    let p12 := fun hu => cl877 hu p11 a1 a2
    let p13 := of_not_ne (fun hu => cl30 hu p1 p12)
    let p14 := fun hu => cl253 p13 hu
    let p15 := fun hu => cl220 a0 hu
    let p16 := of_not_ne (fun hu => cl884 hu p2 p3 p14 p15 p4 a2)
    let p17 := fun hu => cl337 p4 hu
    let p18 := of_not_ne (fun hu => cl798 hu p1 p16 p15 p3 p2 p17)
    let p19 := fun hu => cl272 hu p18
    let p20 := of_not_ne (fun hu => cl799 p0 hu p19 p1 p16 p3 p2)
    let p21 := fun hu => cl425 p18 hu
    let p22 := of_not_ne (fun hu => cl166 p2 p21 hu)
    cl315 p20 p22
  have cl886 : col 41 ≠ 0 → col 29 ≠ 2 → col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl863 hu a3
    let p1 := fun hu => cl852 hu a3
    let p2 := fun hu => cl885 hu a2 a3
    let p3 := of_not_ne (fun hu => cl872 hu a2 a3)
    let p4 := fun hu => cl343 p3 hu
    let p5 := fun hu => cl346 p3 hu
    let p6 := of_not_ne (fun hu => cl753 p5 hu)
    let p7 := fun hu => cl422 hu p6
    let p8 := of_not_ne (fun hu => cl138 a2 p7 hu)
    let p9 := fun hu => cl414 hu p8
    let p10 := of_not_ne (fun hu => cl126 p4 hu p9)
    let p11 := fun hu => cl218 hu p10
    let p12 := of_not_ne (fun hu => cl14 p2 p11 hu)
    let p13 := fun hu => cl213 p12 hu
    let p14 := of_not_ne (fun hu => cl744 hu p13)
    let p15 := fun hu => cl239 p14 hu
    let p16 := fun hu => cl877 hu p15 a2 a3
    let p17 := of_not_ne (fun hu => cl30 hu p1 p16)
    let p18 := fun hu => cl253 p17 hu
    let p19 := of_not_ne (fun hu => cl118 hu p15 a1)
    let p20 := fun hu => cl403 p19 hu
    let p21 := of_not_ne (fun hu => cl884 hu a0 a1 p18 p20 p3 a3)
    let p22 := fun hu => cl337 p3 hu
    let p23 := of_not_ne (fun hu => cl798 hu p1 p21 p20 a1 a0 p22)
    let p24 := fun hu => cl272 hu p23
    let p25 := of_not_ne (fun hu => cl799 p0 hu p24 p1 p21 a1 a0)
    let p26 := fun hu => cl425 p23 hu
    let p27 := of_not_ne (fun hu => cl166 a0 p26 hu)
    cl315 p25 p27
  have cl887 : col 29 ≠ 2 → col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl863 hu a2
    let p1 := fun hu => cl885 hu a1 a2
    let p2 := of_not_ne (fun hu => cl872 hu a1 a2)
    let p3 := fun hu => cl343 p2 hu
    let p4 := fun hu => cl346 p2 hu
    let p5 := of_not_ne (fun hu => cl753 p4 hu)
    let p6 := fun hu => cl422 hu p5
    let p7 := of_not_ne (fun hu => cl138 a1 p6 hu)
    let p8 := fun hu => cl414 hu p7
    let p9 := of_not_ne (fun hu => cl126 p3 hu p8)
    let p10 := fun hu => cl218 hu p9
    let p11 := of_not_ne (fun hu => cl14 p1 p10 hu)
    let p12 := fun hu => cl213 p11 hu
    let p13 := of_not_ne (fun hu => cl744 hu p12)
    let p14 := fun hu => cl239 p13 hu
    let p15 := of_not_ne (fun hu => cl118 hu p14 a0)
    let p16 := fun hu => cl403 p15 hu
    let p17 := fun hu => cl428 hu p5
    let p18 := of_not_ne (fun hu => cl886 hu a0 a1 a2)
    let p19 := fun hu => cl433 p18 hu
    let p20 := of_not_ne (fun hu => cl752 p19 hu)
    let p21 := fun hu => cl201 hu p20
    let p22 := fun hu => cl424 hu p18
    let p23 := fun hu => cl352 hu p18
    let p24 := fun hu => cl337 p2 hu
    let p25 := of_not_ne (fun hu => cl734 p0 hu p16 a0 p17 a2 p21 p22 p23 p24)
    let p26 := fun hu => cl316 p25 hu
    let p27 := fun hu => cl313 hu p18
    let p28 := fun hu => cl325 p25 hu
    let p29 := fun hu => cl432 hu p20
    let p30 := of_not_ne (fun hu => cl158 p28 hu p29)
    let p31 := fun hu => cl311 hu p30
    let p32 := of_not_ne (fun hu => cl54 p27 p31 hu)
    let p33 := fun hu => cl309 p32 hu
    let p34 := of_not_ne (fun hu => cl74 p26 hu p33)
    let p35 := fun hu => cl230 hu p34
    let p36 := of_not_ne (fun hu => cl18 a2 p35 hu)
    let p37 := fun hu => cl733 hu p33 p0 p16 a2 p22 p23 p24
    let p38 := of_not_ne (fun hu => cl6 hu p37 p21)
    let p39 := fun hu => cl196 p38 hu
    let p40 := of_not_ne (fun hu => cl154 p39 p17 hu)
    cl234 p36 p40
  have cl888 : col 41 = 0 → col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl863 hu a2
    let p1 := of_not_ne (fun hu => cl887 hu a1 a2)
    let p2 := of_not_ne (fun hu => cl872 hu a1 a2)
    let p3 := fun hu => cl346 p2 hu
    let p4 := of_not_ne (fun hu => cl753 p3 hu)
    let p5 := fun hu => cl428 hu p4
    let p6 := fun hu => cl433 a0 hu
    let p7 := of_not_ne (fun hu => cl752 p6 hu)
    let p8 := fun hu => cl201 hu p7
    let p9 := fun hu => cl424 hu a0
    let p10 := fun hu => cl352 hu a0
    let p11 := fun hu => cl337 p2 hu
    let p12 := fun hu => cl240 hu p1
    let p13 := of_not_ne (fun hu => cl744 hu p12)
    let p14 := fun hu => cl212 hu p13
    let p15 := of_not_ne (fun hu => cl739 p0 hu p1 p5 a2 p8 p9 p10 p11 p14)
    let p16 := fun hu => cl316 p15 hu
    let p17 := of_not_ne (fun hu => cl876 a0 p1 hu a1 a2)
    let p18 := fun hu => cl309 p17 hu
    let p19 := of_not_ne (fun hu => cl74 p16 hu p18)
    let p20 := fun hu => cl230 hu p19
    let p21 := of_not_ne (fun hu => cl18 a2 p20 hu)
    let p22 := fun hu => cl319 p15 hu
    let p23 := fun hu => cl733 hu p18 p0 p22 a2 p9 p10 p11
    let p24 := of_not_ne (fun hu => cl6 hu p23 p8)
    let p25 := fun hu => cl196 p24 hu
    let p26 := of_not_ne (fun hu => cl154 p25 p5 hu)
    cl234 p21 p26
  have cl889 : col 1 ≠ 2 → col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl872 hu a1 a2)
    let p1 := fun hu => cl346 p0 hu
    let p2 := of_not_ne (fun hu => cl753 p1 hu)
    let p3 := fun hu => cl428 hu p2
    let p4 := fun hu => cl852 hu a2
    let p5 := of_not_ne (fun hu => cl887 hu a1 a2)
    let p6 := fun hu => cl121 hu p5
    let p7 := fun hu => cl877 hu p6 a1 a2
    let p8 := of_not_ne (fun hu => cl30 hu p4 p7)
    let p9 := fun hu => cl253 p8 hu
    let p10 := fun hu => cl863 hu a2
    let p11 := fun hu => cl888 hu a1 a2
    let p12 := fun hu => cl337 p0 hu
    let p13 := fun hu => cl240 hu p5
    let p14 := of_not_ne (fun hu => cl744 hu p13)
    let p15 := fun hu => cl212 hu p14
    let p16 := fun hu => cl766 hu a2 p3 a0 p9 p10 p5 p11 p12 p15
    let p17 := fun hu => cl408 p5 hu
    let p18 := of_not_ne (fun hu => cl879 hu p11 p17 p9 a2)
    let p19 := fun hu => cl309 p18 hu
    let p20 := of_not_ne (fun hu => cl74 p16 hu p19)
    let p21 := fun hu => cl764 p20 p19 a2 hu p4 p9 p10 p5 p11 p12 p15
    let p22 := of_not_ne (fun hu => cl6 hu p21 a0)
    let p23 := fun hu => cl196 p22 hu
    let p24 := fun hu => cl230 hu p20
    let p25 := of_not_ne (fun hu => cl18 a2 p24 hu)
    let p26 := fun hu => cl234 p25 hu
    cl154 p23 p3 p26
  have cl890 : col 34 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl863 hu a1
    let p1 := fun hu => cl852 hu a1
    let p2 := of_not_ne (fun hu => cl887 hu a0 a1)
    let p3 := fun hu => cl121 hu p2
    let p4 := fun hu => cl877 hu p3 a0 a1
    let p5 := of_not_ne (fun hu => cl30 hu p1 p4)
    let p6 := fun hu => cl253 p5 hu
    let p7 := fun hu => cl888 hu a0 a1
    let p8 := of_not_ne (fun hu => cl889 hu a0 a1)
    let p9 := fun hu => cl408 p2 hu
    let p10 := fun hu => cl759 hu p8 p0 p9
    let p11 := of_not_ne (fun hu => cl870 hu p7 p10 a1)
    let p12 := fun hu => cl315 p11 hu
    let p13 := of_not_ne (fun hu => cl166 p7 hu p12)
    let p14 := fun hu => cl353 hu p13
    let p15 := of_not_ne (fun hu => cl78 p6 p14 hu)
    let p16 := fun hu => cl267 hu p15
    let p17 := fun hu => cl425 hu p13
    let p18 := fun hu => cl195 p8 hu
    let p19 := of_not_ne (fun hu => cl146 hu p17 p18)
    let p20 := fun hu => cl382 hu p19
    let p21 := fun hu => cl271 hu p19
    let p22 := fun hu => cl411 p2 hu
    let p23 := of_not_ne (fun hu => cl750 hu p22)
    let p24 := fun hu => cl395 hu p23
    let p25 := of_not_ne (fun hu => cl872 hu a0 a1)
    let p26 := fun hu => cl337 p25 hu
    let p27 := of_not_ne (fun hu => cl765 p16 hu p20 p21 p6 p24 p26)
    let p28 := fun hu => cl108 p27 hu
    let p29 := fun hu => cl340 p25 hu
    let p30 := fun hu => cl351 p15 hu
    let p31 := fun hu => cl558 hu p30 p26
    let p32 := of_not_ne (fun hu => cl783 p19 hu p0 a1 p29 p16 p31 p7)
    let p33 := fun hu => cl319 hu p32
    let p34 := fun hu => cl240 hu p2
    let p35 := of_not_ne (fun hu => cl744 hu p34)
    let p36 := fun hu => cl212 hu p35
    let p37 := of_not_ne (fun hu => cl721 p0 p28 p33 hu p36)
    let p38 := of_not_ne (fun hu => cl38 p21 hu p16)
    let p39 := fun hu => cl405 p2 hu
    let p40 := of_not_ne (fun hu => cl840 p38 p37 hu p31 p3 p39 p10)
    cl47 p37 p40
  have cl891 : col 1 = 2 → col 41 ≠ 0 → col 35 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl863 hu a3
    let p1 := fun hu => cl759 hu a0 p0 a2
    let p2 := of_not_ne (fun hu => cl870 hu a1 p1 a3)
    let p3 := fun hu => cl315 p2 hu
    let p4 := of_not_ne (fun hu => cl166 a1 hu p3)
    let p5 := fun hu => cl425 hu p4
    let p6 := fun hu => cl195 a0 hu
    let p7 := of_not_ne (fun hu => cl146 hu p5 p6)
    let p8 := of_not_ne (fun hu => cl890 hu a3)
    let p9 := fun hu => cl415 hu p8
    let p10 := of_not_ne (fun hu => cl806 a0 hu)
    let p11 := fun hu => cl400 hu p10
    let p12 := fun hu => cl852 hu a3
    let p13 := fun hu => cl252 hu p2
    let p14 := of_not_ne (fun hu => cl30 hu p12 p13)
    let p15 := fun hu => cl253 p14 hu
    let p16 := fun hu => cl353 hu p4
    let p17 := of_not_ne (fun hu => cl78 p15 p16 hu)
    let p18 := fun hu => cl267 hu p17
    let p19 := fun hu => cl351 p17 hu
    let p20 := fun hu => cl8 hu a0
    let p21 := fun hu => cl859 hu p11 p20
    let p22 := fun hu => cl811 a1 hu
    let p23 := of_not_ne (fun hu => cl70 hu p21 p22)
    let p24 := fun hu => cl337 p23 hu
    let p25 := fun hu => cl558 hu p19 p24
    cl783 p7 p9 p0 a3 p11 p18 p25 a1
  have cl892 : col 19 ≠ 0 → col 41 ≠ 0 → col 29 = 2 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl408 a2 hu
    let p1 := of_not_ne (fun hu => cl879 hu a1 p0 a0 a3)
    let p2 := fun hu => cl309 p1 hu
    let p3 := fun hu => cl863 hu a3
    let p4 := of_not_ne (fun hu => cl890 hu a3)
    let p5 := fun hu => cl415 hu p4
    let p6 := fun hu => cl852 hu a3
    let p7 := fun hu => cl252 hu p1
    let p8 := of_not_ne (fun hu => cl30 hu p6 p7)
    let p9 := fun hu => cl256 p8 hu
    let p10 := fun hu => cl315 p1 hu
    let p11 := of_not_ne (fun hu => cl166 a1 hu p10)
    let p12 := fun hu => cl353 hu p11
    let p13 := of_not_ne (fun hu => cl78 a0 p12 hu)
    let p14 := fun hu => cl267 hu p13
    let p15 := fun hu => cl351 p13 hu
    let p16 := fun hu => cl421 p4 hu
    let p17 := of_not_ne (fun hu => cl753 p16 hu)
    let p18 := fun hu => cl347 hu p17
    let p19 := fun hu => cl811 a1 hu
    let p20 := of_not_ne (fun hu => cl70 hu p18 p19)
    let p21 := fun hu => cl337 p20 hu
    let p22 := fun hu => cl558 hu p15 p21
    let p23 := fun hu => cl783 hu p5 p3 a3 p9 p14 p22 a1
    let p24 := fun hu => cl733 hu p2 p3 p5 a3 p23 a0 p21
    let p25 := fun hu => cl891 hu a1 p0 a3
    let p26 := of_not_ne (fun hu => cl6 hu p24 p25)
    let p27 := fun hu => cl196 p26 hu
    let p28 := fun hu => cl428 hu p17
    let p29 := fun hu => cl240 hu a2
    let p30 := of_not_ne (fun hu => cl744 hu p29)
    let p31 := fun hu => cl212 hu p30
    let p32 := fun hu => cl766 hu a3 p28 p25 a0 p3 a2 a1 p21 p31
    let p33 := of_not_ne (fun hu => cl74 p32 hu p2)
    let p34 := fun hu => cl230 hu p33
    let p35 := of_not_ne (fun hu => cl18 a3 p34 hu)
    let p36 := fun hu => cl234 p35 hu
    cl154 p27 p28 p36
  have cl893 : col 41 ≠ 0 → col 29 = 2 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl863 hu a2
    let p1 := of_not_ne (fun hu => cl892 hu a0 a1 a2)
    let p2 := fun hu => cl253 hu p1
    let p3 := fun hu => cl852 hu a2
    let p4 := of_not_ne (fun hu => cl30 p2 p3 hu)
    let p5 := fun hu => cl252 p4 hu
    let p6 := of_not_ne (fun hu => cl870 p5 a0 hu a2)
    let p7 := fun hu => cl318 hu p6
    let p8 := of_not_ne (fun hu => cl58 hu p0 p7)
    let p9 := fun hu => cl322 p8 hu
    let p10 := fun hu => cl408 a1 hu
    let p11 := fun hu => cl80 p1 hu
    let p12 := of_not_ne (fun hu => cl890 hu a2)
    let p13 := fun hu => cl421 p12 hu
    let p14 := of_not_ne (fun hu => cl753 p13 hu)
    let p15 := fun hu => cl347 hu p14
    let p16 := fun hu => cl811 a0 hu
    let p17 := of_not_ne (fun hu => cl70 hu p15 p16)
    let p18 := of_not_ne (fun hu => cl875 a0 hu p10 p11 p5 p17 a2)
    let p19 := fun hu => cl335 p18 hu
    cl142 p9 p19 p10
  have cl894 : col 29 = 2 → col 4 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl863 hu a1
    let p1 := of_not_ne (fun hu => cl890 hu a1)
    let p2 := fun hu => cl421 p1 hu
    let p3 := of_not_ne (fun hu => cl753 p2 hu)
    let p4 := fun hu => cl428 hu p3
    let p5 := of_not_ne (fun hu => cl893 hu a0 a1)
    let p6 := fun hu => cl433 p5 hu
    let p7 := of_not_ne (fun hu => cl752 p6 hu)
    let p8 := fun hu => cl201 hu p7
    let p9 := fun hu => cl424 hu p5
    let p10 := fun hu => cl352 hu p5
    let p11 := fun hu => cl347 hu p3
    let p12 := fun hu => cl828 hu
    let p13 := of_not_ne (fun hu => cl70 hu p11 p12)
    let p14 := fun hu => cl337 p13 hu
    let p15 := fun hu => cl240 hu a0
    let p16 := of_not_ne (fun hu => cl744 hu p15)
    let p17 := fun hu => cl212 hu p16
    let p18 := of_not_ne (fun hu => cl739 p0 hu a0 p4 a1 p8 p9 p10 p14 p17)
    let p19 := fun hu => cl316 p18 hu
    let p20 := fun hu => cl313 hu p5
    let p21 := fun hu => cl418 p1 hu
    let p22 := fun hu => cl432 hu p7
    let p23 := of_not_ne (fun hu => cl158 p21 hu p22)
    let p24 := fun hu => cl311 hu p23
    let p25 := of_not_ne (fun hu => cl54 p20 p24 hu)
    let p26 := fun hu => cl309 p25 hu
    let p27 := of_not_ne (fun hu => cl74 p19 hu p26)
    let p28 := fun hu => cl230 hu p27
    let p29 := of_not_ne (fun hu => cl18 a1 p28 hu)
    let p30 := fun hu => cl415 hu p1
    let p31 := fun hu => cl733 hu p26 p0 p30 a1 p9 p10 p14
    let p32 := of_not_ne (fun hu => cl6 hu p31 p8)
    let p33 := fun hu => cl196 p32 hu
    let p34 := of_not_ne (fun hu => cl154 p33 p4 hu)
    cl234 p29 p34
  have cl895 : col 41 = 0 → col 4 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl863 hu a1
    let p1 := of_not_ne (fun hu => cl890 hu a1)
    let p2 := fun hu => cl415 hu p1
    let p3 := fun hu => cl894 hu a1
    let p4 := fun hu => cl421 p1 hu
    let p5 := of_not_ne (fun hu => cl753 p4 hu)
    let p6 := fun hu => cl428 hu p5
    let p7 := fun hu => cl433 a0 hu
    let p8 := of_not_ne (fun hu => cl752 p7 hu)
    let p9 := fun hu => cl201 hu p8
    let p10 := fun hu => cl424 hu a0
    let p11 := fun hu => cl352 hu a0
    let p12 := fun hu => cl347 hu p5
    let p13 := fun hu => cl828 hu
    let p14 := of_not_ne (fun hu => cl70 hu p12 p13)
    let p15 := fun hu => cl337 p14 hu
    let p16 := of_not_ne (fun hu => cl734 p0 hu p2 p3 p6 a1 p9 p10 p11 p15)
    let p17 := fun hu => cl316 p16 hu
    let p18 := fun hu => cl313 hu a0
    let p19 := fun hu => cl418 p1 hu
    let p20 := fun hu => cl432 hu p8
    let p21 := of_not_ne (fun hu => cl158 p19 hu p20)
    let p22 := fun hu => cl311 hu p21
    let p23 := of_not_ne (fun hu => cl54 p18 p22 hu)
    let p24 := fun hu => cl309 p23 hu
    let p25 := of_not_ne (fun hu => cl74 p17 hu p24)
    let p26 := fun hu => cl230 hu p25
    let p27 := fun hu => cl733 hu p24 p0 p2 a1 p10 p11 p15
    let p28 := of_not_ne (fun hu => cl6 hu p27 p9)
    let p29 := fun hu => cl196 p28 hu
    let p30 := of_not_ne (fun hu => cl154 p29 p6 hu)
    let p31 := fun hu => cl234 hu p30
    cl18 a1 p26 p31
  have cl896 : col 1 = 2 → col 4 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl863 hu a1
    let p1 := fun hu => cl852 hu a1
    let p2 := of_not_ne (fun hu => cl890 hu a1)
    let p3 := fun hu => cl415 hu p2
    let p4 := fun hu => cl894 hu a1
    let p5 := fun hu => cl195 a0 hu
    let p6 := fun hu => cl8 hu a0
    let p7 := fun hu => cl843 hu p5 p6
    let p8 := of_not_ne (fun hu => cl806 a0 hu)
    let p9 := fun hu => cl400 hu p8
    let p10 := fun hu => cl859 hu p9 p6
    let p11 := fun hu => cl828 hu
    let p12 := of_not_ne (fun hu => cl70 hu p10 p11)
    let p13 := fun hu => cl337 p12 hu
    let p14 := of_not_ne (fun hu => cl798 hu p1 a0 p3 p4 p7 p13)
    let p15 := fun hu => cl272 hu p14
    let p16 := of_not_ne (fun hu => cl799 p0 hu p15 p1 a0 p4 p7)
    let p17 := fun hu => cl425 p14 hu
    let p18 := of_not_ne (fun hu => cl166 p7 p17 hu)
    cl315 p16 p18
  have cl897 : col 4 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl896 hu a0
    let p1 := fun hu => cl895 hu a0
    let p2 := fun hu => cl894 hu a0
    let p3 := of_not_ne (fun hu => cl890 hu a0)
    let p4 := fun hu => cl415 hu p3
    let p5 := fun hu => cl421 p3 hu
    let p6 := of_not_ne (fun hu => cl753 p5 hu)
    let p7 := fun hu => cl347 hu p6
    let p8 := fun hu => cl828 hu
    let p9 := of_not_ne (fun hu => cl70 hu p7 p8)
    let p10 := of_not_ne (fun hu => cl884 p0 p1 p2 hu p4 p9 a0)
    let p11 := fun hu => cl253 hu p10
    let p12 := fun hu => cl852 hu a0
    let p13 := of_not_ne (fun hu => cl30 p11 p12 hu)
    let p14 := fun hu => cl252 p13 hu
    let p15 := fun hu => cl863 hu a0
    let p16 := fun hu => cl349 p10 hu
    let p17 := fun hu => cl80 p10 hu
    let p18 := fun hu => cl506 hu p16 p12 p17
    let p19 := of_not_ne (fun hu => cl795 p14 a0 p12 p15 hu p0 p2 p1 p18)
    let p20 := fun hu => cl79 p10 hu
    let p21 := fun hu => cl340 p9 hu
    let p22 := of_not_ne (fun hu => cl549 p13 hu p20 p21)
    cl210 p19 p22
  have cl900 : col 7 = 0 → False := fun a0 =>
    let p0 := fun hu => cl223 hu a0
    cl897 p0
  have cl901 : col 11 = 0 → False := fun a0 =>
    let p0 := fun hu => cl226 hu a0
    cl897 p0
  have cl902 : col 18 = 0 → False := fun a0 =>
    let p0 := fun hu => cl229 hu a0
    cl897 p0
  have cl903 : col 38 = 0 → False := fun a0 =>
    let p0 := fun hu => cl232 hu a0
    cl897 p0
  have cl904 : col 1 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl806 a0 hu)
    cl903 p0
  have cl905 : col 13 ≠ 2 → col 19 ≠ 2 → col 36 ≠ 1 → col 41 ≠ 0 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl904 hu
    let p1 := of_not_ne (fun hu => cl897 hu)
    let p2 := of_not_ne (fun hu => cl651 p0 a2 a4 hu a3 a1 p1 a0)
    let p3 := fun hu => cl340 p2 hu
    let p4 := of_not_ne (fun hu => cl644 p3 a3 hu p1 a0)
    let p5 := fun hu => cl257 p4 hu
    let p6 := of_not_ne (fun hu => cl114 p3 p5 hu)
    let p7 := fun hu => cl903 hu
    let p8 := fun hu => cl346 p2 hu
    let p9 := of_not_ne (fun hu => cl753 p8 hu)
    let p10 := fun hu => cl428 hu p9
    let p11 := of_not_ne (fun hu => cl154 p7 p10 hu)
    cl402 p6 p11
  have cl906 : col 17 = 0 → col 28 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl903 hu
    let p1 := fun hu => cl346 a0 hu
    let p2 := of_not_ne (fun hu => cl753 p1 hu)
    let p3 := fun hu => cl428 hu p2
    let p4 := fun hu => cl340 a0 hu
    let p5 := of_not_ne (fun hu => cl114 p4 a1 hu)
    let p6 := fun hu => cl402 p5 hu
    cl154 p0 p3 p6
  have cl907 : col 14 ≠ 1 → col 34 ≠ 0 → col 31 ≠ 1 → col 3 ≠ 2 → col 39 ≠ 2 → col 24 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl831 hu a0 a3 a4 a1 a2)
    let p1 := fun hu => cl319 hu p0
    let p2 := of_not_ne (fun hu => cl890 a1 hu)
    let p3 := fun hu => cl667 p0 a5 a3 p2 hu
    cl58 p1 a0 p3
  have cl908 : col 19 = 0 → col 41 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl902 hu
    let p1 := fun hu => cl80 a0 hu
    let p2 := fun hu => cl904 hu
    let p3 := fun hu => cl754 hu p2 a1
    let p4 := fun hu => cl349 a0 hu
    let p5 := of_not_ne (fun hu => cl905 hu p1 p3 a1 p4)
    let p6 := fun hu => cl309 p5 hu
    let p7 := of_not_ne (fun hu => cl74 p0 hu p6)
    let p8 := fun hu => cl317 hu p7
    let p9 := fun hu => cl253 hu a0
    let p10 := fun hu => cl252 hu p5
    let p11 := of_not_ne (fun hu => cl30 p9 hu p10)
    let p12 := fun hu => cl257 p11 hu
    let p13 := fun hu => cl906 hu p12
    let p14 := fun hu => cl811 a1 hu
    let p15 := of_not_ne (fun hu => cl70 p13 hu p14)
    let p16 := fun hu => cl344 p15 hu
    let p17 := of_not_ne (fun hu => cl897 hu)
    let p18 := of_not_ne (fun hu => cl770 p17 p6 p2 hu p1 a1)
    let p19 := fun hu => cl210 p18 hu
    let p20 := fun hu => cl12 hu p18
    let p21 := fun hu => cl469 hu p19 p20
    let p22 := fun hu => cl544 hu p16 p21 p14
    let p23 := fun hu => cl312 p5 hu
    let p24 := fun hu => cl901 hu
    let p25 := fun hu => cl633 hu p3 p2 p24
    let p26 := of_not_ne (fun hu => cl907 p8 hu p16 p22 p23 p25)
    let p27 := fun hu => cl347 p15 hu
    let p28 := of_not_ne (fun hu => cl753 hu p27)
    cl421 p26 p28
  have cl909 : col 18 = 1 → col 27 ≠ 2 → col 9 ≠ 2 → col 17 ≠ 0 → col 24 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl317 hu a0
    let p1 := fun hu => cl828 hu
    let p2 := of_not_ne (fun hu => cl70 a3 hu p1)
    let p3 := fun hu => cl347 p2 hu
    let p4 := of_not_ne (fun hu => cl753 hu p3)
    let p5 := fun hu => cl421 hu p4
    let p6 := fun hu => cl344 p2 hu
    let p7 := fun hu => cl436 hu p4
    let p8 := of_not_ne (fun hu => cl752 p7 hu)
    let p9 := fun hu => cl432 hu p8
    let p10 := of_not_ne (fun hu => cl907 p0 p5 p6 hu p9 a4)
    let p11 := of_not_ne (fun hu => cl544 p10 p6 hu p1)
    let p12 := of_not_ne (fun hu => cl469 p11 a1 hu)
    let p13 := fun hu => cl332 hu a0
    let p14 := fun hu => cl901 hu
    let p15 := of_not_ne (fun hu => cl670 p12 a2 hu p13 p14)
    let p16 := of_not_ne (fun hu => cl769 p15 p13 a4 p14 hu)
    cl12 p12 p16
  have cl910 : col 17 ≠ 0 → col 41 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl908 hu a1
    let p1 := of_not_ne (fun hu => cl897 hu)
    let p2 := fun hu => cl904 hu
    let p3 := fun hu => cl754 hu p2 a1
    let p4 := of_not_ne (fun hu => cl763 p1 p3 p2 hu a1 a0)
    let p5 := fun hu => cl254 p4 hu
    let p6 := of_not_ne (fun hu => cl78 p0 p5 hu)
    let p7 := fun hu => cl354 p6 hu
    let p8 := of_not_ne (fun hu => cl166 a1 hu p7)
    let p9 := fun hu => cl811 a1 hu
    let p10 := of_not_ne (fun hu => cl70 a0 hu p9)
    let p11 := fun hu => cl347 p10 hu
    let p12 := of_not_ne (fun hu => cl753 hu p11)
    let p13 := fun hu => cl436 hu p12
    let p14 := fun hu => cl902 hu
    let p15 := fun hu => cl351 p6 hu
    let p16 := fun hu => cl267 hu p6
    let p17 := fun hu => cl901 hu
    let p18 := fun hu => cl633 hu p3 p2 p17
    let p19 := fun hu => cl909 hu p15 p16 a0 p18
    let p20 := of_not_ne (fun hu => cl74 p14 p19 hu)
    let p21 := fun hu => cl309 hu p20
    let p22 := of_not_ne (fun hu => cl620 p8 p13 hu p21)
    let p23 := fun hu => cl326 hu p22
    let p24 := fun hu => cl421 hu p12
    let p25 := fun hu => cl344 p10 hu
    let p26 := of_not_ne (fun hu => cl752 p13 hu)
    let p27 := fun hu => cl432 hu p26
    let p28 := of_not_ne (fun hu => cl907 p23 p24 p25 hu p27 p18)
    let p29 := of_not_ne (fun hu => cl544 p28 p25 hu p9)
    let p30 := of_not_ne (fun hu => cl469 p29 p15 hu)
    let p31 := fun hu => cl205 p30 hu
    let p32 := of_not_ne (fun hu => cl824 p6 hu p29)
    let p33 := fun hu => cl269 p32 hu
    let p34 := of_not_ne (fun hu => cl647 hu p33 p18 a1 p1 p21)
    let p35 := fun hu => cl387 hu p34
    cl748 p31 p35
  have cl911 : col 41 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl900 hu
    let p1 := of_not_ne (fun hu => cl910 hu a0)
    let p2 := of_not_ne (fun hu => cl906 p1 hu)
    let p3 := fun hu => cl257 hu p2
    let p4 := of_not_ne (fun hu => cl30 p0 p3 hu)
    let p5 := fun hu => cl340 p1 hu
    let p6 := of_not_ne (fun hu => cl897 hu)
    let p7 := of_not_ne (fun hu => cl644 p5 a0 p3 p6 hu)
    cl252 p4 p7
  have cl914 : col 13 = 0 → False := fun a0 =>
    let p0 := fun hu => cl313 a0 hu
    cl911 p0
  have cl915 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl352 a0 hu
    cl908 a0 p0
  have cl916 : col 36 = 0 → False := fun a0 =>
    let p0 := fun hu => cl424 a0 hu
    cl911 p0
  have cl917 : col 42 = 0 → False := fun a0 =>
    let p0 := fun hu => cl433 hu a0
    cl911 p0
  have cl919 : col 39 = 2 → False := fun a0 =>
    let p0 := fun hu => cl432 a0 hu
    let p1 := of_not_ne (fun hu => cl752 hu p0)
    cl917 p1
  have cl920 : col 17 = 0 → col 29 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl914 hu
    let p1 := fun hu => cl900 hu
    let p2 := of_not_ne (fun hu => cl906 a0 hu)
    let p3 := fun hu => cl257 hu p2
    let p4 := of_not_ne (fun hu => cl30 p1 p3 hu)
    let p5 := fun hu => cl252 p4 hu
    let p6 := of_not_ne (fun hu => cl54 p0 hu p5)
    let p7 := fun hu => cl311 p6 hu
    let p8 := fun hu => cl919 hu
    let p9 := of_not_ne (fun hu => cl158 hu p7 p8)
    let p10 := fun hu => cl325 hu p9
    let p11 := fun hu => cl902 hu
    let p12 := fun hu => cl659 hu p11 p5 p7
    let p13 := of_not_ne (fun hu => cl58 p10 hu p12)
    let p14 := fun hu => cl320 p13 hu
    let p15 := fun hu => cl418 hu p9
    let p16 := fun hu => cl346 a0 hu
    let p17 := of_not_ne (fun hu => cl753 p16 hu)
    let p18 := fun hu => cl422 hu p17
    let p19 := of_not_ne (fun hu => cl138 p15 p18 hu)
    let p20 := fun hu => cl417 hu p19
    let p21 := of_not_ne (fun hu => cl130 hu p14 p20)
    let p22 := fun hu => cl403 hu p21
    let p23 := of_not_ne (fun hu => cl118 p22 hu a1)
    let p24 := fun hu => cl239 hu p23
    let p25 := fun hu => cl414 hu p19
    let p26 := fun hu => cl722 hu p14 p15 p25
    let p27 := fun hu => cl343 a0 hu
    let p28 := of_not_ne (fun hu => cl126 p27 hu p25)
    let p29 := fun hu => cl218 hu p28
    let p30 := of_not_ne (fun hu => cl14 p26 p29 hu)
    let p31 := fun hu => cl213 p30 hu
    cl744 p24 p31
  have cl921 : col 14 = 1 → col 29 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl320 a0 hu
    let p1 := fun hu => cl326 a0 hu
    let p2 := fun hu => cl919 hu
    let p3 := of_not_ne (fun hu => cl158 hu p1 p2)
    let p4 := fun hu => cl418 hu p3
    let p5 := fun hu => cl900 hu
    let p6 := fun hu => cl920 hu a1
    let p7 := fun hu => cl828 hu
    let p8 := of_not_ne (fun hu => cl70 p6 hu p7)
    let p9 := fun hu => cl341 p8 hu
    let p10 := fun hu => cl914 hu
    let p11 := fun hu => cl902 hu
    let p12 := fun hu => cl317 a0 hu
    let p13 := of_not_ne (fun hu => cl74 p11 p12 hu)
    let p14 := fun hu => cl309 hu p13
    let p15 := of_not_ne (fun hu => cl54 p10 hu p14)
    let p16 := fun hu => cl251 hu p15
    let p17 := of_not_ne (fun hu => cl30 p5 p16 hu)
    let p18 := fun hu => cl255 p17 hu
    let p19 := fun hu => cl455 hu p5 p9 p18
    let p20 := fun hu => cl915 hu
    let p21 := of_not_ne (fun hu => cl78 p20 hu p18)
    let p22 := fun hu => cl350 p21 hu
    let p23 := of_not_ne (fun hu => cl110 p19 p22 hu)
    let p24 := of_not_ne (fun hu => cl456 p23 hu p9 p7)
    let p25 := of_not_ne (fun hu => cl661 p24 hu)
    let p26 := fun hu => cl360 p25 hu
    let p27 := fun hu => cl722 hu p0 p4 p26
    let p28 := fun hu => cl264 hu p25
    let p29 := of_not_ne (fun hu => cl746 hu p28)
    let p30 := fun hu => cl215 hu p29
    let p31 := of_not_ne (fun hu => cl14 p27 p30 hu)
    let p32 := fun hu => cl213 p31 hu
    let p33 := of_not_ne (fun hu => cl744 hu p32)
    let p34 := fun hu => cl458 hu p25 a1
    let p35 := of_not_ne (fun hu => cl138 p4 p34 hu)
    let p36 := fun hu => cl417 hu p35
    let p37 := of_not_ne (fun hu => cl130 hu p0 p36)
    let p38 := fun hu => cl403 hu p37
    let p39 := of_not_ne (fun hu => cl118 p38 hu a1)
    cl239 p33 p39
  have cl922 : col 13 ≠ 2 → col 14 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl902 hu
    let p1 := fun hu => cl914 hu
    let p2 := of_not_ne (fun hu => cl54 p1 hu a0)
    let p3 := fun hu => cl311 p2 hu
    let p4 := fun hu => cl659 hu p0 a0 p3
    let p5 := of_not_ne (fun hu => cl58 hu a1 p4)
    let p6 := fun hu => cl919 hu
    let p7 := of_not_ne (fun hu => cl158 hu p3 p6)
    cl325 p5 p7
  have cl923 : col 3 = 2 → col 29 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl920 hu a1
    let p1 := fun hu => cl828 hu
    let p2 := of_not_ne (fun hu => cl70 p0 hu p1)
    let p3 := fun hu => cl344 p2 hu
    let p4 := of_not_ne (fun hu => cl544 a0 p3 hu p1)
    let p5 := fun hu => cl915 hu
    let p6 := fun hu => cl900 hu
    let p7 := fun hu => cl921 hu a1
    let p8 := of_not_ne (fun hu => cl922 hu p7)
    let p9 := fun hu => cl252 hu p8
    let p10 := of_not_ne (fun hu => cl30 p6 hu p9)
    let p11 := fun hu => cl254 p10 hu
    let p12 := of_not_ne (fun hu => cl78 p5 p11 hu)
    let p13 := fun hu => cl351 p12 hu
    let p14 := of_not_ne (fun hu => cl469 p4 p13 hu)
    let p15 := fun hu => cl267 hu p12
    let p16 := fun hu => cl916 hu
    let p17 := fun hu => cl902 hu
    let p18 := fun hu => cl309 p8 hu
    let p19 := of_not_ne (fun hu => cl74 p17 hu p18)
    let p20 := fun hu => cl332 hu p19
    let p21 := fun hu => cl901 hu
    cl670 p14 p15 p16 p20 p21
  have cl924 : col 29 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl901 hu
    let p1 := fun hu => cl921 hu a0
    let p2 := fun hu => cl923 hu a0
    let p3 := fun hu => cl919 hu
    let p4 := fun hu => cl920 hu a0
    let p5 := fun hu => cl828 hu
    let p6 := of_not_ne (fun hu => cl70 p4 hu p5)
    let p7 := fun hu => cl347 p6 hu
    let p8 := of_not_ne (fun hu => cl753 hu p7)
    let p9 := fun hu => cl421 hu p8
    let p10 := fun hu => cl344 p6 hu
    let p11 := fun hu => cl835 p1 p2 p3 hu p9 p10
    let p12 := of_not_ne (fun hu => cl46 p0 p11 hu)
    let p13 := of_not_ne (fun hu => cl907 p1 p9 p10 p2 p3 hu)
    cl294 p12 p13
  have cl929 : col 35 = 2 → False := fun a0 =>
    let p0 := fun hu => cl408 hu a0
    cl924 p0
  have cl930 : col 37 = 2 → False := fun a0 =>
    let p0 := fun hu => cl411 hu a0
    cl924 p0
  have cl934 : col 26 = 1 → False := fun a0 =>
    let p0 := fun hu => cl395 a0 hu
    let p1 := of_not_ne (fun hu => cl750 p0 hu)
    cl930 p1
  have cl935 : col 14 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl924 hu)
    let p1 := fun hu => cl900 hu
    let p2 := of_not_ne (fun hu => cl922 hu a0)
    let p3 := fun hu => cl252 hu p2
    let p4 := of_not_ne (fun hu => cl30 p1 hu p3)
    let p5 := fun hu => cl257 p4 hu
    let p6 := fun hu => cl906 hu p5
    let p7 := fun hu => cl828 hu
    let p8 := of_not_ne (fun hu => cl70 p6 hu p7)
    let p9 := fun hu => cl344 p8 hu
    let p10 := fun hu => cl915 hu
    let p11 := fun hu => cl254 p4 hu
    let p12 := of_not_ne (fun hu => cl78 p10 p11 hu)
    let p13 := fun hu => cl351 p12 hu
    let p14 := fun hu => cl267 hu p12
    let p15 := fun hu => cl916 hu
    let p16 := fun hu => cl902 hu
    let p17 := fun hu => cl309 p2 hu
    let p18 := of_not_ne (fun hu => cl74 p16 hu p17)
    let p19 := fun hu => cl332 hu p18
    let p20 := fun hu => cl901 hu
    let p21 := fun hu => cl670 hu p14 p15 p19 p20
    let p22 := fun hu => cl469 hu p13 p21
    let p23 := fun hu => cl544 hu p9 p22 p7
    let p24 := of_not_ne (fun hu => cl696 p0 p23 hu)
    let p25 := fun hu => cl919 hu
    let p26 := fun hu => cl347 p8 hu
    let p27 := of_not_ne (fun hu => cl753 hu p26)
    let p28 := fun hu => cl421 hu p27
    cl833 p24 p23 p25 p28 p9
  have cl938 : col 18 = 1 → False := fun a0 =>
    let p0 := fun hu => cl317 hu a0
    cl935 p0
  have cl940 : col 35 = 1 → False := fun a0 =>
    let p0 := fun hu => cl323 hu a0
    cl935 p0
  have cl942 : col 18 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl902 hu
    let p1 := fun hu => cl938 hu
    cl74 p0 p1 a0
  have cl945 : col 35 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl940 hu
    let p1 := fun hu => cl929 hu
    cl142 a0 p0 p1
  have cl947 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl309 a0 hu
    cl942 p0
  have cl948 : col 16 = 2 → False := fun a0 =>
    let p0 := fun hu => cl333 a0 hu
    cl942 p0
  have cl953 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl334 a0 hu
    cl945 p0
  have cl954 : col 26 = 0 → False := fun a0 =>
    let p0 := fun hu => cl391 a0 hu
    cl945 p0
  have cl955 : col 13 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl914 hu
    let p1 := fun hu => cl947 hu
    cl54 p0 a0 p1
  have cl957 : col 16 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl953 hu
    let p1 := fun hu => cl948 hu
    cl66 p0 a0 p1
  have cl958 : col 26 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl954 hu
    let p1 := fun hu => cl934 hu
    cl106 p0 p1 a0
  have cl959 : col 7 = 1 → False := fun a0 =>
    let p0 := fun hu => cl251 a0 hu
    cl955 p0
  have cl961 : col 11 = 1 → False := fun a0 =>
    let p0 := fun hu => cl290 a0 hu
    cl957 p0
  have cl962 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl296 a0 hu
    cl957 p0
  have cl964 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl306 a0 hu
    cl958 p0
  have cl966 : col 7 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl900 hu
    let p1 := fun hu => cl959 hu
    cl30 p0 p1 a0
  have cl967 : col 11 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl901 hu
    let p1 := fun hu => cl961 hu
    cl46 p0 p1 a0
  have cl968 : col 12 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl962 hu
    let p1 := fun hu => cl964 hu
    cl50 a0 p0 p1
  have cl971 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl255 hu a0
    cl966 p0
  have cl973 : col 24 = 2 → False := fun a0 =>
    let p0 := fun hu => cl294 hu a0
    cl967 p0
  have cl974 : col 30 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl934 hu
    let p1 := fun hu => cl962 hu
    let p2 := fun hu => cl973 hu
    let p3 := fun hu => cl954 hu
    cl676 p0 a0 p1 p2 p3
  have cl976 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl301 hu a0
    cl968 p0
  have cl979 : col 19 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl915 hu
    let p1 := fun hu => cl971 hu
    cl78 p0 a0 p1
  have cl982 : col 9 = 0 → False := fun a0 =>
    let p0 := fun hu => cl268 a0 hu
    cl974 p0
  have cl984 : col 24 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl976 hu
    let p1 := fun hu => cl973 hu
    cl98 p0 a0 p1
  have cl986 : col 9 = 1 → False := fun a0 =>
    let p0 := fun hu => cl266 a0 hu
    cl979 p0
  have cl989 : col 36 = 1 → False := fun a0 =>
    let p0 := fun hu => cl383 hu a0
    cl984 p0
  have cl991 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl982 hu
    let p1 := fun hu => cl986 hu
    let p2 := fun hu => cl273 hu a0
    cl38 p0 p1 p2
  have cl994 : False := 
    let p0 := fun hu => cl916 hu
    let p1 := fun hu => cl989 hu
    let p2 := fun hu => cl991 hu
    cl146 p0 p1 p2
  exact cl994
