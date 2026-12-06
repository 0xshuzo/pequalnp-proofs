import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27523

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

end PEqualNP.Outside.L_lib_27523

open PEqualNP.Outside.L_lib_27523 in
theorem PEqualNP.Outside.L_lib_27523 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 17), (0, 21), (0, 33), (1, 7), (1, 35), (1, 40), (2, 8), (2, 34), (2, 42), (2, 43), (3, 4), (3, 7), (3, 35), (4, 26), (4, 38), (4, 39), (5, 13), (5, 16), (5, 24), (6, 12), (6, 17), (6, 22), (6, 23), (7, 8), (7, 18), (7, 30), (7, 34), (7, 37), (7, 39), (7, 41), (8, 40), (9, 21), (9, 23), (9, 28), (10, 11), (10, 26), (10, 30), (10, 39), (11, 15), (11, 42), (11, 43), (12, 21), (12, 28), (13, 24), (13, 27), (13, 32), (14, 19), (14, 26), (14, 31), (14, 38), (15, 18), (15, 29), (15, 30), (16, 20), (16, 24), (17, 28), (17, 36), (18, 21), (19, 27), (19, 37), (19, 41), (20, 32), (20, 38), (21, 22), (22, 33), (23, 33), (23, 36), (25, 27), (25, 29), (25, 35), (25, 40), (26, 43), (27, 32), (27, 36), (28, 33), (29, 36), (29, 42), (31, 34), (31, 41), (31, 43), (35, 38), (36, 37), (40, 42)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 5) (col0 24) (col0 n)
  have h : ∀ e ∈ [(0, 17), (0, 21), (0, 33), (1, 7), (1, 35), (1, 40), (2, 8), (2, 34), (2, 42), (2, 43), (3, 4), (3, 7), (3, 35), (4, 26), (4, 38), (4, 39), (5, 13), (5, 16), (5, 24), (6, 12), (6, 17), (6, 22), (6, 23), (7, 8), (7, 18), (7, 30), (7, 34), (7, 37), (7, 39), (7, 41), (8, 40), (9, 21), (9, 23), (9, 28), (10, 11), (10, 26), (10, 30), (10, 39), (11, 15), (11, 42), (11, 43), (12, 21), (12, 28), (13, 24), (13, 27), (13, 32), (14, 19), (14, 26), (14, 31), (14, 38), (15, 18), (15, 29), (15, 30), (16, 20), (16, 24), (17, 28), (17, 36), (18, 21), (19, 27), (19, 37), (19, 41), (20, 32), (20, 38), (21, 22), (22, 33), (23, 33), (23, 36), (25, 27), (25, 29), (25, 35), (25, 40), (26, 43), (27, 32), (27, 36), (28, 33), (29, 36), (29, 42), (31, 34), (31, 41), (31, 43), (35, 38), (36, 37), (40, 42)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 5) (col0 24) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 5 = 0 := perm_left (col0 5) (col0 24)
  have cv0 : col 24 = 1 := perm_right (col0 5) (col0 24) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e82 := (peel h).1
  have cl0 : col 5 ≠ 0 → False := fun h => h cu0
  have cl1 : col 24 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl3 : col 0 = 0 → col 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl7 : col 1 = 0 → col 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl11 : col 2 = 0 → col 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl12 : col 2 = 0 → col 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl15 : col 3 = 0 → col 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl16 : col 3 = 0 → col 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl20 : col 4 = 0 → col 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl31 : col 7 = 0 → col 7 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl32 : col 7 = 0 → col 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl33 : col 7 = 1 → col 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl36 : col 8 = 0 → col 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl43 : col 10 = 0 → col 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl44 : col 10 = 0 → col 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl47 : col 11 = 0 → col 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl48 : col 11 = 0 → col 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl63 : col 15 = 0 → col 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl64 : col 15 = 0 → col 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl65 : col 15 = 1 → col 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl71 : col 17 = 0 → col 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl72 : col 17 = 0 → col 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl73 : col 17 = 1 → col 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl79 : col 19 = 0 → col 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl87 : col 21 = 0 → col 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl88 : col 21 = 0 → col 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl89 : col 21 = 1 → col 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl97 : col 23 = 1 → col 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl103 : col 25 = 0 → col 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl107 : col 26 = 0 → col 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl109 : col 26 = 1 → col 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl120 : col 29 = 0 → col 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl121 : col 29 = 1 → col 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl124 : col 30 = 0 → col 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl125 : col 30 = 1 → col 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl127 : col 31 = 0 → col 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl143 : col 35 = 0 → col 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl145 : col 35 = 1 → col 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl155 : col 38 = 0 → col 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl157 : col 38 = 1 → col 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl161 : col 39 = 1 → col 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl172 : col 42 = 0 → col 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl173 : col 42 = 1 → col 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl174 : col 43 ≠ 0 → col 43 ≠ 1 → col 43 ≠ 2 → False := fun h0 h1 h2 => fc (col 43) h0 h1 h2
  have cl176 : col 43 = 0 → col 43 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl177 : col 43 = 1 → col 43 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl178 : col 0 = 0 → col 17 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl179 : col 0 = 1 → col 17 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl180 : col 0 = 2 → col 17 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl181 : col 0 = 0 → col 21 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl182 : col 0 = 1 → col 21 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl183 : col 0 = 2 → col 21 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl184 : col 0 = 0 → col 33 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl185 : col 0 = 1 → col 33 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl186 : col 0 = 2 → col 33 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl187 : col 1 = 0 → col 7 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl188 : col 1 = 1 → col 7 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl189 : col 1 = 2 → col 7 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl190 : col 1 = 0 → col 35 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl191 : col 1 = 1 → col 35 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl192 : col 1 = 2 → col 35 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl193 : col 1 = 0 → col 40 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl194 : col 1 = 1 → col 40 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl195 : col 1 = 2 → col 40 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl196 : col 2 = 0 → col 8 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl197 : col 2 = 1 → col 8 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl198 : col 2 = 2 → col 8 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl199 : col 2 = 0 → col 34 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl200 : col 2 = 1 → col 34 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl201 : col 2 = 2 → col 34 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl202 : col 2 = 0 → col 42 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl203 : col 2 = 1 → col 42 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl204 : col 2 = 2 → col 42 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl205 : col 2 = 0 → col 43 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl206 : col 2 = 1 → col 43 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl207 : col 2 = 2 → col 43 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl208 : col 3 = 0 → col 4 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl209 : col 3 = 1 → col 4 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl210 : col 3 = 2 → col 4 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl211 : col 3 = 0 → col 7 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl212 : col 3 = 1 → col 7 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl213 : col 3 = 2 → col 7 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl214 : col 3 = 0 → col 35 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl215 : col 3 = 1 → col 35 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl216 : col 3 = 2 → col 35 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl217 : col 4 = 0 → col 26 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl218 : col 4 = 1 → col 26 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl219 : col 4 = 2 → col 26 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl220 : col 4 = 0 → col 38 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl221 : col 4 = 1 → col 38 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl222 : col 4 = 2 → col 38 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl223 : col 4 = 0 → col 39 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl224 : col 4 = 1 → col 39 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl225 : col 4 = 2 → col 39 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl226 : col 5 = 0 → col 13 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl229 : col 5 = 0 → col 16 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl235 : col 6 = 0 → col 12 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl236 : col 6 = 1 → col 12 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl237 : col 6 = 2 → col 12 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl238 : col 6 = 0 → col 17 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl239 : col 6 = 1 → col 17 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl240 : col 6 = 2 → col 17 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl241 : col 6 = 0 → col 22 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl242 : col 6 = 1 → col 22 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl243 : col 6 = 2 → col 22 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl244 : col 6 = 0 → col 23 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl245 : col 6 = 1 → col 23 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl246 : col 6 = 2 → col 23 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl247 : col 7 = 0 → col 8 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl248 : col 7 = 1 → col 8 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl249 : col 7 = 2 → col 8 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl250 : col 7 = 0 → col 18 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl251 : col 7 = 1 → col 18 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl252 : col 7 = 2 → col 18 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl253 : col 7 = 0 → col 30 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl254 : col 7 = 1 → col 30 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl255 : col 7 = 2 → col 30 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl256 : col 7 = 0 → col 34 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl257 : col 7 = 1 → col 34 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl258 : col 7 = 2 → col 34 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl259 : col 7 = 0 → col 37 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl260 : col 7 = 1 → col 37 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl262 : col 7 = 0 → col 39 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl263 : col 7 = 1 → col 39 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl264 : col 7 = 2 → col 39 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl265 : col 7 = 0 → col 41 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl266 : col 7 = 1 → col 41 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl267 : col 7 = 2 → col 41 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl268 : col 8 = 0 → col 40 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl269 : col 8 = 1 → col 40 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl270 : col 8 = 2 → col 40 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl271 : col 9 = 0 → col 21 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl272 : col 9 = 1 → col 21 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl273 : col 9 = 2 → col 21 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl274 : col 9 = 0 → col 23 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl275 : col 9 = 1 → col 23 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl276 : col 9 = 2 → col 23 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl277 : col 9 = 0 → col 28 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl278 : col 9 = 1 → col 28 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl279 : col 9 = 2 → col 28 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl280 : col 10 = 0 → col 11 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl281 : col 10 = 1 → col 11 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl282 : col 10 = 2 → col 11 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl283 : col 10 = 0 → col 26 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl284 : col 10 = 1 → col 26 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl285 : col 10 = 2 → col 26 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl286 : col 10 = 0 → col 30 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl287 : col 10 = 1 → col 30 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl288 : col 10 = 2 → col 30 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl289 : col 10 = 0 → col 39 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl290 : col 10 = 1 → col 39 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl291 : col 10 = 2 → col 39 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl292 : col 11 = 0 → col 15 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl293 : col 11 = 1 → col 15 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl294 : col 11 = 2 → col 15 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl295 : col 11 = 0 → col 42 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl296 : col 11 = 1 → col 42 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl297 : col 11 = 2 → col 42 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl298 : col 11 = 0 → col 43 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl299 : col 11 = 1 → col 43 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl300 : col 11 = 2 → col 43 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl301 : col 12 = 0 → col 21 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl302 : col 12 = 1 → col 21 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl303 : col 12 = 2 → col 21 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl304 : col 12 = 0 → col 28 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl305 : col 12 = 1 → col 28 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl306 : col 12 = 2 → col 28 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl308 : col 13 = 1 → col 24 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl312 : col 13 = 2 → col 27 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl315 : col 13 = 2 → col 32 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl316 : col 14 = 0 → col 19 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl317 : col 14 = 1 → col 19 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl318 : col 14 = 2 → col 19 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl319 : col 14 = 0 → col 26 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl320 : col 14 = 1 → col 26 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl321 : col 14 = 2 → col 26 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl322 : col 14 = 0 → col 31 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl323 : col 14 = 1 → col 31 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl324 : col 14 = 2 → col 31 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl325 : col 14 = 0 → col 38 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl326 : col 14 = 1 → col 38 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl327 : col 14 = 2 → col 38 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl328 : col 15 = 0 → col 18 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl329 : col 15 = 1 → col 18 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl330 : col 15 = 2 → col 18 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl331 : col 15 = 0 → col 29 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl332 : col 15 = 1 → col 29 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl333 : col 15 = 2 → col 29 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl334 : col 15 = 0 → col 30 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl335 : col 15 = 1 → col 30 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl336 : col 15 = 2 → col 30 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl339 : col 16 = 2 → col 20 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl341 : col 16 = 1 → col 24 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl343 : col 17 = 0 → col 28 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl344 : col 17 = 1 → col 28 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl345 : col 17 = 2 → col 28 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl346 : col 17 = 0 → col 36 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl347 : col 17 = 1 → col 36 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl348 : col 17 = 2 → col 36 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl349 : col 18 = 0 → col 21 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl350 : col 18 = 1 → col 21 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl351 : col 18 = 2 → col 21 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl352 : col 19 = 0 → col 27 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl353 : col 19 = 1 → col 27 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl355 : col 19 = 0 → col 37 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl356 : col 19 = 1 → col 37 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl357 : col 19 = 2 → col 37 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl358 : col 19 = 0 → col 41 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl359 : col 19 = 1 → col 41 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl360 : col 19 = 2 → col 41 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl361 : col 20 = 0 → col 32 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl362 : col 20 = 1 → col 32 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl364 : col 20 = 0 → col 38 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl365 : col 20 = 1 → col 38 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl367 : col 21 = 0 → col 22 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl368 : col 21 = 1 → col 22 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl369 : col 21 = 2 → col 22 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl370 : col 22 = 0 → col 33 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl371 : col 22 = 1 → col 33 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl372 : col 22 = 2 → col 33 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl373 : col 23 = 0 → col 33 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl374 : col 23 = 1 → col 33 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl375 : col 23 = 2 → col 33 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl376 : col 23 = 0 → col 36 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl377 : col 23 = 1 → col 36 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl378 : col 23 = 2 → col 36 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl379 : col 25 = 0 → col 27 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl380 : col 25 = 1 → col 27 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl382 : col 25 = 0 → col 29 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl383 : col 25 = 1 → col 29 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl384 : col 25 = 2 → col 29 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl385 : col 25 = 0 → col 35 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl386 : col 25 = 1 → col 35 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl387 : col 25 = 2 → col 35 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl388 : col 25 = 0 → col 40 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl389 : col 25 = 1 → col 40 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl390 : col 25 = 2 → col 40 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl391 : col 26 = 0 → col 43 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl392 : col 26 = 1 → col 43 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl393 : col 26 = 2 → col 43 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl394 : col 27 = 0 → col 32 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl395 : col 27 = 1 → col 32 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl397 : col 27 = 0 → col 36 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl398 : col 27 = 1 → col 36 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl400 : col 28 = 0 → col 33 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl401 : col 28 = 1 → col 33 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl402 : col 28 = 2 → col 33 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl403 : col 29 = 0 → col 36 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl404 : col 29 = 1 → col 36 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl405 : col 29 = 2 → col 36 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl406 : col 29 = 0 → col 42 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl407 : col 29 = 1 → col 42 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl408 : col 29 = 2 → col 42 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl409 : col 31 = 0 → col 34 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl410 : col 31 = 1 → col 34 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl411 : col 31 = 2 → col 34 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl412 : col 31 = 0 → col 41 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl413 : col 31 = 1 → col 41 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl414 : col 31 = 2 → col 41 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl415 : col 31 = 0 → col 43 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl416 : col 31 = 1 → col 43 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl417 : col 31 = 2 → col 43 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl418 : col 35 = 0 → col 38 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl419 : col 35 = 1 → col 38 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl420 : col 35 = 2 → col 38 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl421 : col 36 = 0 → col 37 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl422 : col 36 = 1 → col 37 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl423 : col 36 = 2 → col 37 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl424 : col 40 = 0 → col 42 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl425 : col 40 = 1 → col 42 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl426 : col 40 = 2 → col 42 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl431 : col 13 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl226 p0 a0
  have cl432 : col 16 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl229 p0 a0
  have cl433 : col 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl308 a0 p0
  have cl434 : col 13 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl433 hu
    cl54 p0 p1 a0
  have cl435 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl312 hu a0
    cl434 p0
  have cl436 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl315 hu a0
    cl434 p0
  have cl437 : col 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl341 a0 p0
  have cl438 : col 16 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl437 hu
    cl66 p0 p1 a0
  have cl439 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl339 hu a0
    cl438 p0
  have cl440 : col 28 = 1 → col 9 ≠ 0 → col 6 ≠ 0 → col 22 ≠ 2 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl278 hu a0
    let p1 := of_not_ne (fun hu => cl38 a1 p0 hu)
    let p2 := fun hu => cl273 p1 hu
    let p3 := of_not_ne (fun hu => cl86 hu a4 p2)
    let p4 := fun hu => cl367 p3 hu
    let p5 := of_not_ne (fun hu => cl90 p4 hu a3)
    let p6 := fun hu => cl242 hu p5
    let p7 := fun hu => cl301 hu p3
    let p8 := fun hu => cl305 hu a0
    let p9 := of_not_ne (fun hu => cl50 p7 p8 hu)
    let p10 := fun hu => cl237 hu p9
    cl26 a2 p6 p10
  have cl441 : col 33 = 2 → col 21 ≠ 1 → col 23 ≠ 1 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl375 hu a0
    let p1 := of_not_ne (fun hu => cl94 hu a2 p0)
    let p2 := fun hu => cl244 hu p1
    let p3 := fun hu => cl274 hu p1
    let p4 := fun hu => cl372 hu a0
    let p5 := fun hu => cl440 hu p3 p2 p4 a1
    let p6 := fun hu => cl402 hu a0
    let p7 := of_not_ne (fun hu => cl114 hu p5 p6)
    let p8 := fun hu => cl343 hu p7
    let p9 := of_not_ne (fun hu => cl70 p8 a3 hu)
    let p10 := fun hu => cl240 hu p9
    let p11 := of_not_ne (fun hu => cl26 p2 hu p10)
    let p12 := fun hu => cl242 p11 hu
    let p13 := of_not_ne (fun hu => cl90 hu p12 p4)
    let p14 := fun hu => cl367 hu p13
    let p15 := fun hu => cl304 hu p7
    let p16 := fun hu => cl236 p11 hu
    let p17 := of_not_ne (fun hu => cl50 p15 p16 hu)
    let p18 := fun hu => cl303 p17 hu
    cl86 p14 a1 p18
  have cl442 : col 21 = 2 → col 0 ≠ 1 → col 6 ≠ 0 → col 28 ≠ 1 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl183 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a1 p0)
    let p2 := fun hu => cl178 p1 hu
    let p3 := of_not_ne (fun hu => cl70 p2 a4 hu)
    let p4 := fun hu => cl345 p3 hu
    let p5 := of_not_ne (fun hu => cl114 hu a3 p4)
    let p6 := fun hu => cl304 hu p5
    let p7 := fun hu => cl240 hu p3
    let p8 := of_not_ne (fun hu => cl26 a2 hu p7)
    let p9 := fun hu => cl236 p8 hu
    let p10 := fun hu => cl303 hu a0
    cl50 p6 p9 p10
  have cl443 : col 23 = 0 → col 28 ≠ 1 → col 33 ≠ 2 → col 21 ≠ 1 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl373 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a2)
    let p2 := fun hu => cl185 hu p1
    let p3 := fun hu => cl244 hu a0
    let p4 := fun hu => cl442 hu p2 p3 a1 a4
    let p5 := of_not_ne (fun hu => cl86 hu a3 p4)
    let p6 := fun hu => cl301 hu p5
    let p7 := fun hu => cl367 p5 hu
    let p8 := fun hu => cl371 hu p1
    let p9 := of_not_ne (fun hu => cl90 p7 p8 hu)
    let p10 := fun hu => cl243 hu p9
    let p11 := of_not_ne (fun hu => cl26 p3 hu p10)
    let p12 := fun hu => cl236 p11 hu
    let p13 := of_not_ne (fun hu => cl50 p6 p12 hu)
    let p14 := fun hu => cl181 hu p5
    let p15 := of_not_ne (fun hu => cl2 p14 p2 hu)
    let p16 := fun hu => cl180 p15 hu
    let p17 := of_not_ne (fun hu => cl70 hu a4 p16)
    let p18 := fun hu => cl343 p17 hu
    let p19 := of_not_ne (fun hu => cl114 p18 a1 hu)
    cl306 p13 p19
  have cl444 : col 28 = 0 → col 0 ≠ 0 → col 33 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl400 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a2)
    let p2 := fun hu => cl185 hu p1
    let p3 := fun hu => cl343 hu a0
    let p4 := of_not_ne (fun hu => cl70 p3 a3 hu)
    let p5 := fun hu => cl180 hu p4
    cl2 a1 p2 p5
  have cl445 : col 21 = 0 → col 6 ≠ 2 → col 28 ≠ 1 → col 33 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl181 hu a0
    let p1 := fun hu => cl444 hu p0 a3 a4
    let p2 := of_not_ne (fun hu => cl114 p1 a2 hu)
    let p3 := fun hu => cl345 hu p2
    let p4 := of_not_ne (fun hu => cl70 hu a4 p3)
    let p5 := fun hu => cl238 hu p4
    let p6 := fun hu => cl301 hu a0
    let p7 := fun hu => cl306 hu p2
    let p8 := of_not_ne (fun hu => cl50 p6 hu p7)
    let p9 := fun hu => cl236 hu p8
    cl26 p5 p9 a1
  have cl446 : col 17 = 0 → col 22 ≠ 2 → col 0 ≠ 2 → col 6 ≠ 2 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl238 hu a0
    let p1 := of_not_ne (fun hu => cl26 p0 hu a3)
    let p2 := fun hu => cl242 p1 hu
    let p3 := of_not_ne (fun hu => cl90 hu p2 a1)
    let p4 := fun hu => cl178 hu a0
    let p5 := of_not_ne (fun hu => cl2 p4 hu a2)
    let p6 := fun hu => cl185 p5 hu
    let p7 := of_not_ne (fun hu => cl134 hu p6 a4)
    cl370 p3 p7
  have cl447 : col 28 ≠ 1 → col 21 ≠ 1 → col 23 ≠ 1 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl441 hu a1 a2 a3
    let p1 := fun hu => cl443 hu a0 p0 a1 a3
    let p2 := of_not_ne (fun hu => cl94 p1 a2 hu)
    let p3 := fun hu => cl246 hu p2
    let p4 := fun hu => cl445 hu p3 a0 p0 a3
    let p5 := of_not_ne (fun hu => cl86 p4 a1 hu)
    let p6 := fun hu => cl369 p5 hu
    let p7 := fun hu => cl183 hu p5
    let p8 := fun hu => cl446 hu p6 p7 p3 p0
    let p9 := of_not_ne (fun hu => cl70 p8 a3 hu)
    let p10 := fun hu => cl345 p9 hu
    let p11 := of_not_ne (fun hu => cl114 hu a0 p10)
    let p12 := of_not_ne (fun hu => cl444 p11 hu p0 a3)
    let p13 := fun hu => cl3 p12 hu
    let p14 := of_not_ne (fun hu => cl442 p5 p13 hu a0 a3)
    let p15 := fun hu => cl400 p11 hu
    let p16 := of_not_ne (fun hu => cl134 p15 hu p0)
    let p17 := fun hu => cl371 hu p16
    let p18 := of_not_ne (fun hu => cl90 hu p17 p6)
    cl241 p14 p18
  have cl448 : col 21 ≠ 1 → col 17 ≠ 1 → col 23 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl447 hu a0 a2 a1)
    let p1 := fun hu => cl305 hu p0
    let p2 := fun hu => cl278 hu p0
    let p3 := fun hu => cl401 p0 hu
    let p4 := fun hu => cl441 hu a0 a2 a1
    let p5 := of_not_ne (fun hu => cl134 hu p3 p4)
    let p6 := fun hu => cl373 hu p5
    let p7 := of_not_ne (fun hu => cl94 p6 a2 hu)
    let p8 := fun hu => cl276 hu p7
    let p9 := of_not_ne (fun hu => cl38 hu p2 p8)
    let p10 := fun hu => cl271 p9 hu
    let p11 := of_not_ne (fun hu => cl86 p10 a0 hu)
    let p12 := fun hu => cl303 hu p11
    let p13 := of_not_ne (fun hu => cl50 hu p1 p12)
    let p14 := fun hu => cl235 hu p13
    let p15 := fun hu => cl370 hu p5
    let p16 := fun hu => cl369 p11 hu
    let p17 := of_not_ne (fun hu => cl90 p15 hu p16)
    let p18 := fun hu => cl242 hu p17
    let p19 := fun hu => cl246 hu p7
    cl26 p14 p18 p19
  have cl449 : col 36 = 1 → col 14 ≠ 2 → col 10 ≠ 2 → col 41 = 2 → col 29 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl347 hu a0
    let p1 := fun hu => cl377 hu a0
    let p2 := of_not_ne (fun hu => cl448 hu p0 p1)
    let p3 := fun hu => cl350 hu p2
    let p4 := fun hu => cl404 hu a0
    let p5 := of_not_ne (fun hu => cl118 hu p4 a4)
    let p6 := fun hu => cl331 hu p5
    let p7 := fun hu => cl398 hu a0
    let p8 := fun hu => cl435 hu
    let p9 := of_not_ne (fun hu => cl110 hu p7 p8)
    let p10 := fun hu => cl352 hu p9
    let p11 := fun hu => cl360 hu a3
    let p12 := of_not_ne (fun hu => cl78 p10 hu p11)
    let p13 := fun hu => cl317 hu p12
    let p14 := of_not_ne (fun hu => cl58 hu p13 a1)
    let p15 := fun hu => cl319 p14 hu
    let p16 := fun hu => cl393 hu a5
    let p17 := of_not_ne (fun hu => cl106 p15 hu p16)
    let p18 := fun hu => cl284 hu p17
    let p19 := of_not_ne (fun hu => cl42 hu p18 a2)
    let p20 := fun hu => cl280 p19 hu
    let p21 := fun hu => cl300 hu a5
    let p22 := of_not_ne (fun hu => cl46 p20 hu p21)
    let p23 := fun hu => cl293 p22 hu
    let p24 := of_not_ne (fun hu => cl62 p6 p23 hu)
    let p25 := fun hu => cl330 p24 hu
    let p26 := of_not_ne (fun hu => cl74 hu p3 p25)
    let p27 := fun hu => cl250 hu p26
    let p28 := fun hu => cl286 p19 hu
    let p29 := fun hu => cl336 p24 hu
    let p30 := of_not_ne (fun hu => cl122 p28 hu p29)
    let p31 := fun hu => cl254 hu p30
    let p32 := fun hu => cl267 hu a3
    cl30 p27 p31 p32
  have cl450 : col 17 ≠ 1 → col 12 ≠ 2 → col 9 ≠ 2 → col 21 ≠ 1 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl448 a3 a0 hu)
    let p1 := fun hu => cl245 hu p0
    let p2 := of_not_ne (fun hu => cl70 a4 a0 hu)
    let p3 := fun hu => cl240 hu p2
    let p4 := of_not_ne (fun hu => cl26 hu p1 p3)
    let p5 := fun hu => cl235 p4 hu
    let p6 := of_not_ne (fun hu => cl50 p5 hu a1)
    let p7 := fun hu => cl275 hu p0
    let p8 := of_not_ne (fun hu => cl38 hu p7 a2)
    let p9 := fun hu => cl277 p8 hu
    let p10 := fun hu => cl345 p2 hu
    let p11 := of_not_ne (fun hu => cl114 p9 hu p10)
    cl305 p6 p11
  have cl451 : col 23 = 1 → col 33 ≠ 0 → col 28 ≠ 1 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl275 hu a0
    let p1 := of_not_ne (fun hu => cl38 hu p0 a3)
    let p2 := fun hu => cl277 p1 hu
    let p3 := fun hu => cl374 a0 hu
    let p4 := of_not_ne (fun hu => cl134 a1 p3 hu)
    let p5 := fun hu => cl402 hu p4
    cl114 p2 a2 p5
  have cl452 : col 21 ≠ 1 → col 21 ≠ 0 → col 23 ≠ 0 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl86 a1 a0 hu)
    let p1 := fun hu => cl303 hu p0
    let p2 := fun hu => cl273 hu p0
    let p3 := of_not_ne (fun hu => cl450 hu p1 p2 a0 a3)
    let p4 := fun hu => cl239 hu p3
    let p5 := fun hu => cl179 hu p3
    let p6 := fun hu => cl183 hu p0
    let p7 := of_not_ne (fun hu => cl2 hu p5 p6)
    let p8 := fun hu => cl184 p7 hu
    let p9 := fun hu => cl344 p3 hu
    let p10 := fun hu => cl451 hu p8 p9 p2
    let p11 := of_not_ne (fun hu => cl94 a2 p10 hu)
    let p12 := fun hu => cl246 hu p11
    let p13 := of_not_ne (fun hu => cl26 hu p4 p12)
    let p14 := fun hu => cl241 p13 hu
    let p15 := fun hu => cl375 p11 hu
    let p16 := of_not_ne (fun hu => cl134 p8 hu p15)
    let p17 := fun hu => cl371 hu p16
    let p18 := fun hu => cl369 p0 hu
    cl90 p14 p17 p18
  have cl453 : col 23 = 2 → col 17 = 1 → col 21 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl239 hu a1
    let p1 := fun hu => cl246 hu a0
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl235 p2 hu
    let p4 := fun hu => cl302 hu a2
    let p5 := of_not_ne (fun hu => cl50 p3 p4 hu)
    let p6 := fun hu => cl272 hu a2
    let p7 := fun hu => cl276 hu a0
    let p8 := of_not_ne (fun hu => cl38 hu p6 p7)
    let p9 := fun hu => cl277 p8 hu
    let p10 := fun hu => cl344 a1 hu
    let p11 := of_not_ne (fun hu => cl114 p9 p10 hu)
    cl306 p5 p11
  have cl454 : col 9 ≠ 2 → col 23 = 1 → col 28 ≠ 1 → col 6 ≠ 1 → col 21 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl451 a1 hu a2 a0)
    let p1 := fun hu => cl370 hu p0
    let p2 := fun hu => cl368 a4 hu
    let p3 := of_not_ne (fun hu => cl90 p1 p2 hu)
    let p4 := fun hu => cl243 hu p3
    let p5 := of_not_ne (fun hu => cl26 hu a3 p4)
    let p6 := fun hu => cl302 hu a4
    let p7 := fun hu => cl272 hu a4
    let p8 := of_not_ne (fun hu => cl38 hu p7 a0)
    let p9 := fun hu => cl277 p8 hu
    let p10 := of_not_ne (fun hu => cl114 p9 a2 hu)
    let p11 := fun hu => cl306 hu p10
    let p12 := of_not_ne (fun hu => cl50 hu p6 p11)
    cl235 p5 p12
  have cl455 : col 17 = 1 → col 21 = 1 → col 23 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl239 hu a0
    let p1 := fun hu => cl344 a0 hu
    let p2 := fun hu => cl453 hu a0 a1
    let p3 := of_not_ne (fun hu => cl94 a2 hu p2)
    let p4 := of_not_ne (fun hu => cl454 hu p3 p1 p0 a1)
    let p5 := fun hu => cl279 p4 hu
    let p6 := of_not_ne (fun hu => cl114 hu p1 p5)
    let p7 := fun hu => cl304 hu p6
    let p8 := fun hu => cl302 hu a1
    let p9 := of_not_ne (fun hu => cl50 p7 p8 hu)
    let p10 := fun hu => cl237 hu p9
    let p11 := of_not_ne (fun hu => cl26 hu p0 p10)
    let p12 := fun hu => cl368 a1 hu
    let p13 := fun hu => cl400 p6 hu
    let p14 := fun hu => cl374 p3 hu
    let p15 := of_not_ne (fun hu => cl134 p13 p14 hu)
    let p16 := fun hu => cl372 hu p15
    let p17 := of_not_ne (fun hu => cl90 hu p12 p16)
    cl241 p11 p17
  have cl456 : col 23 = 1 → col 33 ≠ 0 → col 6 ≠ 2 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl245 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu p0 a2)
    let p2 := fun hu => cl241 p1 hu
    let p3 := fun hu => cl374 a0 hu
    let p4 := of_not_ne (fun hu => cl134 a1 p3 hu)
    let p5 := fun hu => cl372 hu p4
    cl90 p2 a3 p5
  have cl457 : col 21 ≠ 0 → col 17 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl452 hu a0 a2 a1)
    let p1 := fun hu => cl272 hu p0
    let p2 := fun hu => cl182 hu p0
    let p3 := fun hu => cl455 hu p0 a2
    let p4 := of_not_ne (fun hu => cl70 a1 p3 hu)
    let p5 := fun hu => cl180 hu p4
    let p6 := of_not_ne (fun hu => cl2 hu p2 p5)
    let p7 := fun hu => cl184 p6 hu
    let p8 := fun hu => cl240 hu p4
    let p9 := fun hu => cl368 p0 hu
    let p10 := fun hu => cl456 hu p7 p8 p9
    let p11 := of_not_ne (fun hu => cl94 a2 p10 hu)
    let p12 := fun hu => cl276 hu p11
    let p13 := of_not_ne (fun hu => cl38 hu p1 p12)
    let p14 := fun hu => cl277 p13 hu
    let p15 := fun hu => cl375 p11 hu
    let p16 := of_not_ne (fun hu => cl134 p7 hu p15)
    let p17 := fun hu => cl401 hu p16
    let p18 := fun hu => cl345 p4 hu
    cl114 p14 p17 p18
  have cl458 : col 36 = 0 → col 14 ≠ 2 → col 10 ≠ 2 → col 41 = 2 → col 29 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl397 hu a0
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl353 hu p2
    let p4 := fun hu => cl360 hu a3
    let p5 := of_not_ne (fun hu => cl78 hu p3 p4)
    let p6 := fun hu => cl316 hu p5
    let p7 := of_not_ne (fun hu => cl58 p6 hu a1)
    let p8 := fun hu => cl320 p7 hu
    let p9 := fun hu => cl393 hu a5
    let p10 := of_not_ne (fun hu => cl106 hu p8 p9)
    let p11 := fun hu => cl283 hu p10
    let p12 := of_not_ne (fun hu => cl42 p11 hu a2)
    let p13 := fun hu => cl287 p12 hu
    let p14 := fun hu => cl281 p12 hu
    let p15 := fun hu => cl300 hu a5
    let p16 := of_not_ne (fun hu => cl46 hu p14 p15)
    let p17 := fun hu => cl292 p16 hu
    let p18 := fun hu => cl403 hu a0
    let p19 := of_not_ne (fun hu => cl118 p18 hu a4)
    let p20 := fun hu => cl332 hu p19
    let p21 := of_not_ne (fun hu => cl62 p17 p20 hu)
    let p22 := fun hu => cl336 p21 hu
    let p23 := of_not_ne (fun hu => cl122 hu p13 p22)
    let p24 := fun hu => cl253 hu p23
    let p25 := fun hu => cl346 hu a0
    let p26 := fun hu => cl376 hu a0
    let p27 := of_not_ne (fun hu => cl457 hu p25 p26)
    let p28 := fun hu => cl349 hu p27
    let p29 := fun hu => cl330 p21 hu
    let p30 := of_not_ne (fun hu => cl74 p28 hu p29)
    let p31 := fun hu => cl251 hu p30
    let p32 := fun hu => cl267 hu a3
    cl30 p24 p31 p32
  have cl459 : col 18 = 0 → col 37 ≠ 2 → col 14 ≠ 2 → col 10 ≠ 2 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl328 hu a0
    let p1 := fun hu => cl250 hu a0
    let p2 := fun hu => cl267 hu a4
    let p3 := of_not_ne (fun hu => cl30 p1 hu p2)
    let p4 := fun hu => cl260 p3 hu
    let p5 := of_not_ne (fun hu => cl150 hu p4 a1)
    let p6 := fun hu => cl355 hu p5
    let p7 := fun hu => cl360 hu a4
    let p8 := of_not_ne (fun hu => cl78 p6 hu p7)
    let p9 := fun hu => cl317 hu p8
    let p10 := of_not_ne (fun hu => cl58 hu p9 a2)
    let p11 := fun hu => cl319 p10 hu
    let p12 := fun hu => cl393 hu a5
    let p13 := of_not_ne (fun hu => cl106 p11 hu p12)
    let p14 := fun hu => cl284 hu p13
    let p15 := of_not_ne (fun hu => cl42 hu p14 a3)
    let p16 := fun hu => cl280 p15 hu
    let p17 := fun hu => cl300 hu a5
    let p18 := of_not_ne (fun hu => cl46 p16 hu p17)
    let p19 := fun hu => cl293 p18 hu
    let p20 := fun hu => cl286 p15 hu
    let p21 := fun hu => cl254 p3 hu
    let p22 := of_not_ne (fun hu => cl122 p20 p21 hu)
    let p23 := fun hu => cl336 hu p22
    cl62 p0 p19 p23
  have cl460 : col 21 = 1 → col 12 ≠ 2 → col 9 ≠ 0 → col 28 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl302 hu a0
    let p1 := of_not_ne (fun hu => cl50 hu p0 a1)
    let p2 := fun hu => cl304 p1 hu
    let p3 := fun hu => cl272 hu a0
    let p4 := of_not_ne (fun hu => cl38 a2 p3 hu)
    let p5 := fun hu => cl279 p4 hu
    cl114 p2 a3 p5
  have cl461 : col 18 = 1 → col 37 ≠ 2 → col 14 ≠ 2 → col 10 ≠ 2 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl251 hu a0
    let p1 := fun hu => cl267 hu a4
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl259 p2 hu
    let p4 := of_not_ne (fun hu => cl150 p3 hu a1)
    let p5 := fun hu => cl356 hu p4
    let p6 := fun hu => cl360 hu a4
    let p7 := of_not_ne (fun hu => cl78 hu p5 p6)
    let p8 := fun hu => cl316 hu p7
    let p9 := of_not_ne (fun hu => cl58 p8 hu a2)
    let p10 := fun hu => cl320 p9 hu
    let p11 := fun hu => cl393 hu a5
    let p12 := of_not_ne (fun hu => cl106 hu p10 p11)
    let p13 := fun hu => cl283 hu p12
    let p14 := of_not_ne (fun hu => cl42 p13 hu a3)
    let p15 := fun hu => cl281 p14 hu
    let p16 := fun hu => cl300 hu a5
    let p17 := of_not_ne (fun hu => cl46 hu p15 p16)
    let p18 := fun hu => cl292 p17 hu
    let p19 := fun hu => cl329 hu a0
    let p20 := fun hu => cl253 p2 hu
    let p21 := fun hu => cl287 p14 hu
    let p22 := of_not_ne (fun hu => cl122 p20 p21 hu)
    let p23 := fun hu => cl336 hu p22
    cl62 p18 p19 p23
  have cl462 : col 21 ≠ 0 → col 28 ≠ 1 → col 6 ≠ 1 → col 17 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl457 a0 a3 hu)
    let p1 := fun hu => cl244 hu p0
    let p2 := of_not_ne (fun hu => cl26 p1 a2 hu)
    let p3 := of_not_ne (fun hu => cl86 a0 hu a4)
    let p4 := fun hu => cl274 hu p0
    let p5 := of_not_ne (fun hu => cl460 p3 hu p4 a1)
    cl237 p2 p5
  have cl463 : col 23 = 0 → col 33 ≠ 2 → col 22 ≠ 0 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl373 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a1)
    let p2 := fun hu => cl371 hu p1
    let p3 := fun hu => cl244 hu a0
    let p4 := of_not_ne (fun hu => cl26 p3 a3 hu)
    let p5 := fun hu => cl243 p4 hu
    cl90 a2 p2 p5
  have cl464 : col 17 ≠ 0 → col 21 ≠ 2 → col 23 ≠ 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl70 a0 hu a3)
    let p1 := fun hu => cl344 p0 hu
    let p2 := fun hu => cl239 hu p0
    let p3 := of_not_ne (fun hu => cl462 hu p1 p2 a0 a1)
    let p4 := fun hu => cl181 hu p3
    let p5 := fun hu => cl179 hu p0
    let p6 := of_not_ne (fun hu => cl2 p4 p5 hu)
    let p7 := fun hu => cl186 p6 hu
    let p8 := fun hu => cl367 p3 hu
    let p9 := fun hu => cl463 hu p7 p8 p2
    let p10 := of_not_ne (fun hu => cl94 p9 hu a2)
    let p11 := fun hu => cl374 p10 hu
    let p12 := of_not_ne (fun hu => cl134 hu p11 p7)
    let p13 := fun hu => cl400 hu p12
    let p14 := fun hu => cl271 hu p3
    let p15 := fun hu => cl275 hu p10
    let p16 := of_not_ne (fun hu => cl38 p14 p15 hu)
    let p17 := fun hu => cl279 p16 hu
    cl114 p13 p1 p17
  have cl465 : col 21 = 0 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl343 a1 hu
    let p1 := fun hu => cl271 hu a0
    let p2 := fun hu => cl238 hu a1
    let p3 := fun hu => cl87 a0 hu
    let p4 := fun hu => cl71 a1 hu
    let p5 := of_not_ne (fun hu => cl448 p3 p4 hu)
    let p6 := fun hu => cl245 hu p5
    let p7 := of_not_ne (fun hu => cl26 p2 p6 hu)
    let p8 := fun hu => cl243 p7 hu
    let p9 := fun hu => cl440 hu p1 p2 p8 p3
    let p10 := fun hu => cl275 hu p5
    let p11 := of_not_ne (fun hu => cl38 p1 p10 hu)
    let p12 := fun hu => cl279 p11 hu
    cl114 p0 p9 p12
  have cl466 : col 6 = 2 → col 33 ≠ 2 → col 21 = 1 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl237 a0 hu
    let p1 := fun hu => cl368 a2 hu
    let p2 := fun hu => cl243 a0 hu
    let p3 := of_not_ne (fun hu => cl90 hu p1 p2)
    let p4 := fun hu => cl370 p3 hu
    let p5 := of_not_ne (fun hu => cl134 p4 hu a1)
    let p6 := fun hu => cl401 hu p5
    let p7 := of_not_ne (fun hu => cl460 a2 p0 hu p6)
    let p8 := fun hu => cl374 hu p5
    let p9 := of_not_ne (fun hu => cl94 hu p8 a3)
    cl274 p7 p9
  have cl467 : col 21 ≠ 2 → col 17 ≠ 2 → col 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl464 hu a0 a2 a1)
    let p1 := fun hu => cl343 p0 hu
    let p2 := fun hu => cl238 hu p0
    let p3 := fun hu => cl178 hu p0
    let p4 := fun hu => cl465 hu p0
    let p5 := of_not_ne (fun hu => cl86 p4 hu a0)
    let p6 := fun hu => cl182 hu p5
    let p7 := of_not_ne (fun hu => cl2 p3 p6 hu)
    let p8 := fun hu => cl186 p7 hu
    let p9 := fun hu => cl466 hu p8 p5 a2
    let p10 := of_not_ne (fun hu => cl26 p2 hu p9)
    let p11 := fun hu => cl245 p10 hu
    let p12 := of_not_ne (fun hu => cl94 hu p11 a2)
    let p13 := fun hu => cl373 p12 hu
    let p14 := of_not_ne (fun hu => cl134 p13 hu p8)
    let p15 := fun hu => cl401 hu p14
    let p16 := fun hu => cl274 hu p12
    let p17 := fun hu => cl272 hu p5
    let p18 := of_not_ne (fun hu => cl38 p16 p17 hu)
    let p19 := fun hu => cl279 p18 hu
    cl114 p1 p15 p19
  have cl468 : col 14 ≠ 2 → col 10 ≠ 2 → col 43 = 2 → col 41 = 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl458 hu a0 a1 a3 a4 a2
    let p1 := fun hu => cl449 hu a0 a1 a3 a4 a2
    let p2 := of_not_ne (fun hu => cl146 p0 p1 hu)
    let p3 := fun hu => cl423 p2 hu
    let p4 := fun hu => cl459 hu p3 a0 a1 a3 a2
    let p5 := fun hu => cl461 hu p3 a0 a1 a3 a2
    let p6 := of_not_ne (fun hu => cl74 p4 p5 hu)
    let p7 := fun hu => cl348 hu p2
    let p8 := fun hu => cl378 hu p2
    let p9 := of_not_ne (fun hu => cl467 hu p7 p8)
    cl351 p6 p9
  have cl469 : col 36 = 1 → col 15 ≠ 2 → col 38 ≠ 2 → col 10 ≠ 2 → col 4 ≠ 2 → col 29 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl398 hu a0
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl394 p2 hu
    let p4 := fun hu => cl436 hu
    let p5 := of_not_ne (fun hu => cl130 p3 hu p4)
    let p6 := fun hu => cl362 hu p5
    let p7 := fun hu => cl439 hu
    let p8 := of_not_ne (fun hu => cl82 hu p6 p7)
    let p9 := fun hu => cl364 p8 hu
    let p10 := of_not_ne (fun hu => cl154 p9 hu a2)
    let p11 := fun hu => cl221 hu p10
    let p12 := of_not_ne (fun hu => cl18 hu p11 a4)
    let p13 := fun hu => cl404 hu a0
    let p14 := of_not_ne (fun hu => cl118 hu p13 a5)
    let p15 := fun hu => cl331 hu p14
    let p16 := of_not_ne (fun hu => cl62 p15 hu a1)
    let p17 := fun hu => cl293 hu p16
    let p18 := fun hu => cl300 hu a6
    let p19 := of_not_ne (fun hu => cl46 hu p17 p18)
    let p20 := fun hu => cl280 hu p19
    let p21 := of_not_ne (fun hu => cl42 p20 hu a3)
    let p22 := fun hu => cl284 p21 hu
    let p23 := fun hu => cl393 hu a6
    let p24 := of_not_ne (fun hu => cl106 hu p22 p23)
    cl217 p12 p24
  have cl470 : col 15 ≠ 2 → col 36 ≠ 2 → col 38 ≠ 2 → col 10 ≠ 2 → col 4 ≠ 2 → col 29 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl469 hu a0 a2 a3 a4 a5 a6
    let p1 := of_not_ne (fun hu => cl146 hu p0 a1)
    let p2 := fun hu => cl397 hu p1
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl110 p2 hu p3)
    let p5 := fun hu => cl395 p4 hu
    let p6 := fun hu => cl436 hu
    let p7 := of_not_ne (fun hu => cl130 hu p5 p6)
    let p8 := fun hu => cl361 hu p7
    let p9 := fun hu => cl439 hu
    let p10 := of_not_ne (fun hu => cl82 p8 hu p9)
    let p11 := fun hu => cl365 p10 hu
    let p12 := of_not_ne (fun hu => cl154 hu p11 a2)
    let p13 := fun hu => cl220 hu p12
    let p14 := of_not_ne (fun hu => cl18 p13 hu a4)
    let p15 := fun hu => cl403 hu p1
    let p16 := of_not_ne (fun hu => cl118 p15 hu a5)
    let p17 := fun hu => cl332 hu p16
    let p18 := of_not_ne (fun hu => cl62 hu p17 a0)
    let p19 := fun hu => cl292 hu p18
    let p20 := fun hu => cl300 hu a6
    let p21 := of_not_ne (fun hu => cl46 p19 hu p20)
    let p22 := fun hu => cl281 hu p21
    let p23 := of_not_ne (fun hu => cl42 hu p22 a3)
    let p24 := fun hu => cl283 p23 hu
    let p25 := fun hu => cl393 hu a6
    let p26 := of_not_ne (fun hu => cl106 p24 hu p25)
    cl218 p14 p26
  have cl471 : col 36 = 0 → col 30 ≠ 2 → col 18 ≠ 2 → col 17 ≠ 0 → col 38 ≠ 2 → col 10 ≠ 2 → col 4 ≠ 2 → col 7 ≠ 2 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl376 hu a0
    let p1 := of_not_ne (fun hu => cl457 hu a3 p0)
    let p2 := fun hu => cl349 hu p1
    let p3 := of_not_ne (fun hu => cl74 p2 hu a2)
    let p4 := fun hu => cl251 hu p3
    let p5 := of_not_ne (fun hu => cl30 hu p4 a7)
    let p6 := fun hu => cl253 p5 hu
    let p7 := of_not_ne (fun hu => cl122 p6 hu a1)
    let p8 := fun hu => cl287 hu p7
    let p9 := of_not_ne (fun hu => cl42 hu p8 a5)
    let p10 := fun hu => cl283 p9 hu
    let p11 := fun hu => cl397 hu a0
    let p12 := fun hu => cl435 hu
    let p13 := of_not_ne (fun hu => cl110 p11 hu p12)
    let p14 := fun hu => cl395 p13 hu
    let p15 := fun hu => cl436 hu
    let p16 := of_not_ne (fun hu => cl130 hu p14 p15)
    let p17 := fun hu => cl361 hu p16
    let p18 := fun hu => cl439 hu
    let p19 := of_not_ne (fun hu => cl82 p17 hu p18)
    let p20 := fun hu => cl365 p19 hu
    let p21 := of_not_ne (fun hu => cl154 hu p20 a4)
    let p22 := fun hu => cl220 hu p21
    let p23 := of_not_ne (fun hu => cl18 p22 hu a6)
    let p24 := fun hu => cl218 p23 hu
    cl106 p10 p24 a8
  have cl472 : col 17 = 2 → col 38 ≠ 2 → col 10 ≠ 2 → col 4 ≠ 2 → col 7 ≠ 2 → col 29 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl348 a0 hu
    let p1 := of_not_ne (fun hu => cl470 hu p0 a1 a2 a3 a5 a6)
    let p2 := fun hu => cl336 p1 hu
    let p3 := fun hu => cl330 p1 hu
    let p4 := fun hu => cl72 hu a0
    let p5 := fun hu => cl393 hu a6
    let p6 := fun hu => cl471 hu p2 p3 p4 a1 a2 a3 a4 p5
    let p7 := of_not_ne (fun hu => cl146 p6 hu p0)
    let p8 := fun hu => cl398 hu p7
    let p9 := fun hu => cl435 hu
    let p10 := of_not_ne (fun hu => cl110 hu p8 p9)
    let p11 := fun hu => cl394 p10 hu
    let p12 := fun hu => cl436 hu
    let p13 := of_not_ne (fun hu => cl130 p11 hu p12)
    let p14 := fun hu => cl362 hu p13
    let p15 := fun hu => cl439 hu
    let p16 := of_not_ne (fun hu => cl82 hu p14 p15)
    let p17 := fun hu => cl364 p16 hu
    let p18 := of_not_ne (fun hu => cl154 p17 hu a1)
    let p19 := fun hu => cl221 hu p18
    let p20 := of_not_ne (fun hu => cl18 hu p19 a3)
    let p21 := fun hu => cl217 p20 hu
    let p22 := fun hu => cl73 hu a0
    let p23 := fun hu => cl377 hu p7
    let p24 := of_not_ne (fun hu => cl448 hu p22 p23)
    let p25 := fun hu => cl350 hu p24
    let p26 := of_not_ne (fun hu => cl74 hu p25 p3)
    let p27 := fun hu => cl250 hu p26
    let p28 := of_not_ne (fun hu => cl30 p27 hu a4)
    let p29 := fun hu => cl254 p28 hu
    let p30 := of_not_ne (fun hu => cl122 hu p29 p2)
    let p31 := fun hu => cl286 hu p30
    let p32 := of_not_ne (fun hu => cl42 p31 hu a2)
    let p33 := fun hu => cl284 p32 hu
    cl106 p21 p33 p5
  have cl473 : col 36 = 1 → col 30 ≠ 2 → col 18 ≠ 2 → col 23 ≠ 1 → col 38 ≠ 2 → col 10 ≠ 2 → col 4 ≠ 2 → col 7 ≠ 2 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl398 hu a0
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl394 p2 hu
    let p4 := fun hu => cl436 hu
    let p5 := of_not_ne (fun hu => cl130 p3 hu p4)
    let p6 := fun hu => cl362 hu p5
    let p7 := fun hu => cl439 hu
    let p8 := of_not_ne (fun hu => cl82 hu p6 p7)
    let p9 := fun hu => cl364 p8 hu
    let p10 := of_not_ne (fun hu => cl154 p9 hu a4)
    let p11 := fun hu => cl221 hu p10
    let p12 := of_not_ne (fun hu => cl18 hu p11 a6)
    let p13 := fun hu => cl217 p12 hu
    let p14 := fun hu => cl347 hu a0
    let p15 := of_not_ne (fun hu => cl448 hu p14 a3)
    let p16 := fun hu => cl350 hu p15
    let p17 := of_not_ne (fun hu => cl74 hu p16 a2)
    let p18 := fun hu => cl250 hu p17
    let p19 := of_not_ne (fun hu => cl30 p18 hu a7)
    let p20 := fun hu => cl254 p19 hu
    let p21 := of_not_ne (fun hu => cl122 hu p20 a1)
    let p22 := fun hu => cl286 hu p21
    let p23 := of_not_ne (fun hu => cl42 p22 hu a5)
    let p24 := fun hu => cl284 p23 hu
    cl106 p13 p24 a8
  have cl474 : col 23 = 2 → col 38 ≠ 2 → col 10 ≠ 2 → col 4 ≠ 2 → col 7 ≠ 2 → col 29 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl378 a0 hu
    let p1 := of_not_ne (fun hu => cl470 hu p0 a1 a2 a3 a5 a6)
    let p2 := fun hu => cl336 p1 hu
    let p3 := fun hu => cl330 p1 hu
    let p4 := fun hu => cl97 hu a0
    let p5 := fun hu => cl393 hu a6
    let p6 := fun hu => cl473 hu p2 p3 p4 a1 a2 a3 a4 p5
    let p7 := of_not_ne (fun hu => cl146 hu p6 p0)
    let p8 := fun hu => cl346 hu p7
    cl471 p7 p2 p3 p8 a1 a2 a3 a4 p5
  have cl475 : col 36 = 0 → col 21 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl346 hu a0
    let p1 := fun hu => cl376 hu a0
    cl457 a1 p0 p1
  have cl476 : col 26 = 0 → col 30 ≠ 2 → col 37 ≠ 2 → col 38 ≠ 2 → col 10 ≠ 2 → col 4 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl283 hu a0
    let p1 := of_not_ne (fun hu => cl42 p0 hu a4)
    let p2 := fun hu => cl287 p1 hu
    let p3 := of_not_ne (fun hu => cl122 hu p2 a1)
    let p4 := fun hu => cl253 hu p3
    let p5 := fun hu => cl267 hu a6
    let p6 := of_not_ne (fun hu => cl30 p4 hu p5)
    let p7 := fun hu => cl260 p6 hu
    let p8 := of_not_ne (fun hu => cl150 hu p7 a2)
    let p9 := fun hu => cl355 hu p8
    let p10 := fun hu => cl360 hu a6
    let p11 := of_not_ne (fun hu => cl78 p9 hu p10)
    let p12 := fun hu => cl217 hu a0
    let p13 := of_not_ne (fun hu => cl18 p12 hu a5)
    let p14 := fun hu => cl221 p13 hu
    let p15 := of_not_ne (fun hu => cl154 hu p14 a3)
    let p16 := fun hu => cl364 hu p15
    let p17 := fun hu => cl439 hu
    let p18 := of_not_ne (fun hu => cl82 p16 hu p17)
    let p19 := fun hu => cl362 p18 hu
    let p20 := fun hu => cl436 hu
    let p21 := of_not_ne (fun hu => cl130 hu p19 p20)
    let p22 := fun hu => cl394 hu p21
    let p23 := fun hu => cl435 hu
    let p24 := of_not_ne (fun hu => cl110 p22 hu p23)
    cl353 p11 p24
  have cl477 : col 30 ≠ 2 → col 37 ≠ 2 → col 38 ≠ 2 → col 10 ≠ 2 → col 4 ≠ 2 → col 41 = 2 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl476 hu a0 a1 a2 a3 a4 a5
    let p1 := of_not_ne (fun hu => cl106 p0 hu a6)
    let p2 := fun hu => cl284 hu p1
    let p3 := of_not_ne (fun hu => cl42 hu p2 a3)
    let p4 := fun hu => cl286 p3 hu
    let p5 := of_not_ne (fun hu => cl122 p4 hu a0)
    let p6 := fun hu => cl254 hu p5
    let p7 := fun hu => cl267 hu a5
    let p8 := of_not_ne (fun hu => cl30 hu p6 p7)
    let p9 := fun hu => cl259 p8 hu
    let p10 := of_not_ne (fun hu => cl150 p9 hu a1)
    let p11 := fun hu => cl356 hu p10
    let p12 := fun hu => cl360 hu a5
    let p13 := of_not_ne (fun hu => cl78 hu p11 p12)
    let p14 := fun hu => cl218 hu p1
    let p15 := of_not_ne (fun hu => cl18 hu p14 a4)
    let p16 := fun hu => cl220 p15 hu
    let p17 := of_not_ne (fun hu => cl154 p16 hu a2)
    let p18 := fun hu => cl365 hu p17
    let p19 := fun hu => cl439 hu
    let p20 := of_not_ne (fun hu => cl82 hu p18 p19)
    let p21 := fun hu => cl361 p20 hu
    let p22 := fun hu => cl436 hu
    let p23 := of_not_ne (fun hu => cl130 p21 hu p22)
    let p24 := fun hu => cl395 hu p23
    let p25 := fun hu => cl435 hu
    let p26 := of_not_ne (fun hu => cl110 hu p24 p25)
    cl352 p13 p26
  have cl478 : col 26 = 1 → col 15 ≠ 2 → col 37 ≠ 2 → col 18 ≠ 2 → col 38 ≠ 2 → col 10 ≠ 2 → col 4 ≠ 2 → col 41 = 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl218 hu a0
    let p1 := of_not_ne (fun hu => cl18 hu p0 a6)
    let p2 := fun hu => cl220 p1 hu
    let p3 := of_not_ne (fun hu => cl154 p2 hu a4)
    let p4 := fun hu => cl365 hu p3
    let p5 := fun hu => cl439 hu
    let p6 := of_not_ne (fun hu => cl82 hu p4 p5)
    let p7 := fun hu => cl361 p6 hu
    let p8 := fun hu => cl436 hu
    let p9 := of_not_ne (fun hu => cl130 p7 hu p8)
    let p10 := fun hu => cl395 hu p9
    let p11 := fun hu => cl435 hu
    let p12 := of_not_ne (fun hu => cl110 hu p10 p11)
    let p13 := fun hu => cl352 hu p12
    let p14 := fun hu => cl360 hu a7
    let p15 := of_not_ne (fun hu => cl78 p13 hu p14)
    let p16 := fun hu => cl284 hu a0
    let p17 := of_not_ne (fun hu => cl42 hu p16 a5)
    let p18 := fun hu => cl280 p17 hu
    let p19 := of_not_ne (fun hu => cl46 p18 hu a8)
    let p20 := fun hu => cl293 p19 hu
    let p21 := of_not_ne (fun hu => cl62 hu p20 a1)
    let p22 := fun hu => cl328 p21 hu
    let p23 := of_not_ne (fun hu => cl74 p22 hu a3)
    let p24 := fun hu => cl251 hu p23
    let p25 := fun hu => cl267 hu a7
    let p26 := of_not_ne (fun hu => cl30 hu p24 p25)
    let p27 := fun hu => cl259 p26 hu
    let p28 := of_not_ne (fun hu => cl150 p27 hu a2)
    cl356 p15 p28
  have cl479 : col 37 ≠ 2 → col 18 ≠ 2 → col 38 ≠ 2 → col 10 ≠ 2 → col 4 ≠ 2 → col 41 = 2 → col 43 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl393 hu a6
    let p1 := of_not_ne (fun hu => cl477 hu a0 a2 a3 a4 a5 p0)
    let p2 := fun hu => cl336 hu p1
    let p3 := fun hu => cl300 hu a6
    let p4 := fun hu => cl478 hu p2 a0 a1 a2 a3 a4 a5 p3
    let p5 := of_not_ne (fun hu => cl106 hu p4 p0)
    let p6 := fun hu => cl217 hu p5
    let p7 := of_not_ne (fun hu => cl18 p6 hu a4)
    let p8 := fun hu => cl221 p7 hu
    let p9 := of_not_ne (fun hu => cl154 hu p8 a2)
    let p10 := fun hu => cl364 hu p9
    let p11 := fun hu => cl439 hu
    let p12 := of_not_ne (fun hu => cl82 p10 hu p11)
    let p13 := fun hu => cl362 p12 hu
    let p14 := fun hu => cl436 hu
    let p15 := of_not_ne (fun hu => cl130 hu p13 p14)
    let p16 := fun hu => cl394 hu p15
    let p17 := fun hu => cl435 hu
    let p18 := of_not_ne (fun hu => cl110 p16 hu p17)
    let p19 := fun hu => cl353 hu p18
    let p20 := fun hu => cl360 hu a5
    let p21 := of_not_ne (fun hu => cl78 hu p19 p20)
    let p22 := fun hu => cl283 hu p5
    let p23 := of_not_ne (fun hu => cl42 p22 hu a3)
    let p24 := fun hu => cl281 p23 hu
    let p25 := of_not_ne (fun hu => cl46 hu p24 p3)
    let p26 := fun hu => cl292 p25 hu
    let p27 := of_not_ne (fun hu => cl62 p26 hu p2)
    let p28 := fun hu => cl329 p27 hu
    let p29 := of_not_ne (fun hu => cl74 hu p28 a1)
    let p30 := fun hu => cl250 hu p29
    let p31 := fun hu => cl267 hu a5
    let p32 := of_not_ne (fun hu => cl30 p30 hu p31)
    let p33 := fun hu => cl260 p32 hu
    let p34 := of_not_ne (fun hu => cl150 hu p33 a0)
    cl355 p21 p34
  have cl480 : col 39 = 2 → col 41 = 2 → col 29 ≠ 2 → col 43 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl291 hu a0
    let p1 := of_not_ne (fun hu => cl468 hu p0 a3 a1 a2)
    let p2 := fun hu => cl327 p1 hu
    let p3 := fun hu => cl225 hu a0
    let p4 := fun hu => cl264 hu a0
    let p5 := fun hu => cl472 hu p2 p0 p3 p4 a2 a3
    let p6 := fun hu => cl474 hu p2 p0 p3 p4 a2 a3
    let p7 := of_not_ne (fun hu => cl467 hu p5 p6)
    let p8 := fun hu => cl89 hu p7
    let p9 := fun hu => cl88 hu p7
    let p10 := fun hu => cl475 hu p9
    let p11 := fun hu => cl351 hu p7
    let p12 := of_not_ne (fun hu => cl479 hu p11 p2 p0 p3 a1 a3)
    let p13 := fun hu => cl423 hu p12
    let p14 := of_not_ne (fun hu => cl146 p10 hu p13)
    let p15 := fun hu => cl347 hu p14
    let p16 := fun hu => cl377 hu p14
    cl448 p8 p15 p16
  have cl482 : col 21 = 2 → col 36 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl89 hu a0
    let p1 := fun hu => cl88 hu a0
    let p2 := fun hu => cl475 hu p1
    let p3 := of_not_ne (fun hu => cl146 p2 hu a1)
    let p4 := fun hu => cl347 hu p3
    let p5 := fun hu => cl377 hu p3
    cl448 p0 p4 p5
  have cl483 : col 36 = 1 → col 3 ≠ 2 → col 18 ≠ 2 → col 38 ≠ 2 → col 25 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl347 hu a0
    let p1 := fun hu => cl377 hu a0
    let p2 := of_not_ne (fun hu => cl448 hu p0 p1)
    let p3 := fun hu => cl350 hu p2
    let p4 := of_not_ne (fun hu => cl74 hu p3 a2)
    let p5 := fun hu => cl250 hu p4
    let p6 := of_not_ne (fun hu => cl30 p5 hu a5)
    let p7 := fun hu => cl212 hu p6
    let p8 := of_not_ne (fun hu => cl14 hu p7 a1)
    let p9 := fun hu => cl214 p8 hu
    let p10 := fun hu => cl398 hu a0
    let p11 := fun hu => cl435 hu
    let p12 := of_not_ne (fun hu => cl110 hu p10 p11)
    let p13 := fun hu => cl394 p12 hu
    let p14 := fun hu => cl436 hu
    let p15 := of_not_ne (fun hu => cl130 p13 hu p14)
    let p16 := fun hu => cl362 hu p15
    let p17 := fun hu => cl439 hu
    let p18 := of_not_ne (fun hu => cl82 hu p16 p17)
    let p19 := fun hu => cl364 p18 hu
    let p20 := of_not_ne (fun hu => cl154 p19 hu a3)
    let p21 := fun hu => cl419 hu p20
    let p22 := fun hu => cl379 hu p12
    let p23 := of_not_ne (fun hu => cl102 p22 a4 hu)
    let p24 := fun hu => cl387 p23 hu
    cl142 p9 p21 p24
  have cl484 : col 36 = 0 → col 3 ≠ 2 → col 18 ≠ 2 → col 38 ≠ 2 → col 1 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl397 hu a0
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl395 p2 hu
    let p4 := fun hu => cl436 hu
    let p5 := of_not_ne (fun hu => cl130 hu p3 p4)
    let p6 := fun hu => cl361 hu p5
    let p7 := fun hu => cl439 hu
    let p8 := of_not_ne (fun hu => cl82 p6 hu p7)
    let p9 := fun hu => cl365 p8 hu
    let p10 := of_not_ne (fun hu => cl154 hu p9 a3)
    let p11 := fun hu => cl418 hu p10
    let p12 := fun hu => cl346 hu a0
    let p13 := fun hu => cl376 hu a0
    let p14 := of_not_ne (fun hu => cl457 hu p12 p13)
    let p15 := fun hu => cl349 hu p14
    let p16 := of_not_ne (fun hu => cl74 p15 hu a2)
    let p17 := fun hu => cl251 hu p16
    let p18 := of_not_ne (fun hu => cl30 hu p17 a5)
    let p19 := fun hu => cl211 hu p18
    let p20 := of_not_ne (fun hu => cl14 p19 hu a1)
    let p21 := fun hu => cl215 p20 hu
    let p22 := fun hu => cl187 hu p18
    let p23 := of_not_ne (fun hu => cl6 p22 a4 hu)
    let p24 := fun hu => cl192 p23 hu
    cl142 p11 p21 p24
  have cl485 : col 27 = 1 → col 37 ≠ 2 → col 3 ≠ 2 → col 38 ≠ 2 → col 1 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl395 a0 hu
    let p1 := fun hu => cl436 hu
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl361 hu p2
    let p4 := fun hu => cl439 hu
    let p5 := of_not_ne (fun hu => cl82 p3 hu p4)
    let p6 := fun hu => cl365 p5 hu
    let p7 := of_not_ne (fun hu => cl154 hu p6 a3)
    let p8 := fun hu => cl418 hu p7
    let p9 := fun hu => cl353 hu a0
    let p10 := fun hu => cl360 hu a5
    let p11 := of_not_ne (fun hu => cl78 hu p9 p10)
    let p12 := fun hu => cl355 p11 hu
    let p13 := of_not_ne (fun hu => cl150 p12 hu a1)
    let p14 := fun hu => cl260 hu p13
    let p15 := fun hu => cl267 hu a5
    let p16 := of_not_ne (fun hu => cl30 hu p14 p15)
    let p17 := fun hu => cl211 hu p16
    let p18 := of_not_ne (fun hu => cl14 p17 hu a2)
    let p19 := fun hu => cl215 p18 hu
    let p20 := fun hu => cl187 hu p16
    let p21 := of_not_ne (fun hu => cl6 p20 a4 hu)
    let p22 := fun hu => cl192 p21 hu
    cl142 p8 p19 p22
  have cl487 : col 27 = 0 → col 7 ≠ 2 → col 4 = 2 → col 14 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl352 hu a0
    let p1 := fun hu => cl318 a3 hu
    let p2 := of_not_ne (fun hu => cl78 p0 hu p1)
    let p3 := fun hu => cl356 p2 hu
    let p4 := fun hu => cl423 a4 hu
    let p5 := of_not_ne (fun hu => cl150 hu p3 p4)
    let p6 := fun hu => cl259 hu p5
    let p7 := of_not_ne (fun hu => cl30 p6 hu a1)
    let p8 := fun hu => cl263 p7 hu
    let p9 := fun hu => cl225 a2 hu
    let p10 := of_not_ne (fun hu => cl158 hu p8 p9)
    let p11 := fun hu => cl289 hu p10
    let p12 := fun hu => cl257 p7 hu
    let p13 := fun hu => cl248 p7 hu
    let p14 := fun hu => cl188 hu p7
    let p15 := fun hu => cl212 hu p7
    let p16 := fun hu => cl210 hu a2
    let p17 := of_not_ne (fun hu => cl14 hu p15 p16)
    let p18 := fun hu => cl214 p17 hu
    let p19 := fun hu => cl394 a0 hu
    let p20 := fun hu => cl436 hu
    let p21 := of_not_ne (fun hu => cl130 p19 hu p20)
    let p22 := fun hu => cl362 hu p21
    let p23 := fun hu => cl439 hu
    let p24 := of_not_ne (fun hu => cl82 hu p22 p23)
    let p25 := fun hu => cl364 p24 hu
    let p26 := fun hu => cl222 a2 hu
    let p27 := of_not_ne (fun hu => cl154 p25 hu p26)
    let p28 := fun hu => cl419 hu p27
    let p29 := of_not_ne (fun hu => cl142 p18 p28 hu)
    let p30 := fun hu => cl192 hu p29
    let p31 := of_not_ne (fun hu => cl6 hu p14 p30)
    let p32 := fun hu => cl193 p31 hu
    let p33 := fun hu => cl379 hu a0
    let p34 := fun hu => cl387 hu p29
    let p35 := of_not_ne (fun hu => cl102 p33 hu p34)
    let p36 := fun hu => cl389 p35 hu
    let p37 := of_not_ne (fun hu => cl162 p32 p36 hu)
    let p38 := fun hu => cl270 hu p37
    let p39 := of_not_ne (fun hu => cl34 hu p13 p38)
    let p40 := fun hu => cl196 hu p39
    let p41 := fun hu => cl383 p35 hu
    let p42 := fun hu => cl405 hu a4
    let p43 := of_not_ne (fun hu => cl118 hu p41 p42)
    let p44 := fun hu => cl406 p43 hu
    let p45 := fun hu => cl426 p37 hu
    let p46 := of_not_ne (fun hu => cl170 p44 hu p45)
    let p47 := fun hu => cl203 hu p46
    let p48 := of_not_ne (fun hu => cl10 p40 p47 hu)
    let p49 := fun hu => cl201 p48 hu
    let p50 := of_not_ne (fun hu => cl138 hu p12 p49)
    let p51 := fun hu => cl409 hu p50
    let p52 := fun hu => cl324 a3 hu
    let p53 := of_not_ne (fun hu => cl126 p51 hu p52)
    let p54 := fun hu => cl416 p53 hu
    let p55 := fun hu => cl207 p48 hu
    let p56 := of_not_ne (fun hu => cl174 hu p54 p55)
    let p57 := fun hu => cl391 hu p56
    let p58 := fun hu => cl219 a2 hu
    let p59 := of_not_ne (fun hu => cl106 p57 hu p58)
    let p60 := fun hu => cl284 hu p59
    let p61 := fun hu => cl298 hu p56
    let p62 := fun hu => cl296 hu p46
    let p63 := of_not_ne (fun hu => cl46 p61 p62 hu)
    let p64 := fun hu => cl282 hu p63
    cl42 p11 p60 p64
  have cl488 : col 41 = 2 → col 4 = 2 → col 14 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl267 hu a0
    let p1 := fun hu => cl487 hu p0 a1 a2 a3
    let p2 := fun hu => cl435 hu
    let p3 := of_not_ne (fun hu => cl110 p1 hu p2)
    let p4 := fun hu => cl423 a3 hu
    let p5 := fun hu => cl210 hu a1
    let p6 := fun hu => cl222 a1 hu
    let p7 := of_not_ne (fun hu => cl485 p3 p4 p5 p6 hu a0)
    let p8 := fun hu => cl188 p7 hu
    let p9 := of_not_ne (fun hu => cl30 hu p8 p0)
    let p10 := fun hu => cl256 p9 hu
    let p11 := fun hu => cl380 hu p3
    let p12 := fun hu => cl395 p3 hu
    let p13 := fun hu => cl436 hu
    let p14 := of_not_ne (fun hu => cl130 hu p12 p13)
    let p15 := fun hu => cl361 hu p14
    let p16 := fun hu => cl439 hu
    let p17 := of_not_ne (fun hu => cl82 p15 hu p16)
    let p18 := fun hu => cl365 p17 hu
    let p19 := of_not_ne (fun hu => cl154 hu p18 p6)
    let p20 := fun hu => cl418 hu p19
    let p21 := fun hu => cl191 p7 hu
    let p22 := of_not_ne (fun hu => cl142 p20 p21 hu)
    let p23 := fun hu => cl387 hu p22
    let p24 := of_not_ne (fun hu => cl102 hu p11 p23)
    let p25 := fun hu => cl382 p24 hu
    let p26 := fun hu => cl405 hu a3
    let p27 := of_not_ne (fun hu => cl118 p25 hu p26)
    let p28 := fun hu => cl407 p27 hu
    let p29 := fun hu => cl388 p24 hu
    let p30 := fun hu => cl194 p7 hu
    let p31 := of_not_ne (fun hu => cl162 p29 p30 hu)
    let p32 := fun hu => cl426 p31 hu
    let p33 := of_not_ne (fun hu => cl170 hu p28 p32)
    let p34 := fun hu => cl202 hu p33
    let p35 := fun hu => cl247 p9 hu
    let p36 := fun hu => cl270 hu p31
    let p37 := of_not_ne (fun hu => cl34 p35 hu p36)
    let p38 := fun hu => cl197 hu p37
    let p39 := of_not_ne (fun hu => cl10 p34 p38 hu)
    let p40 := fun hu => cl201 p39 hu
    let p41 := of_not_ne (fun hu => cl138 p10 hu p40)
    let p42 := fun hu => cl410 hu p41
    let p43 := fun hu => cl324 a2 hu
    let p44 := of_not_ne (fun hu => cl126 hu p42 p43)
    let p45 := fun hu => cl415 p44 hu
    let p46 := fun hu => cl207 p39 hu
    let p47 := of_not_ne (fun hu => cl174 p45 hu p46)
    let p48 := fun hu => cl392 hu p47
    let p49 := fun hu => cl219 a1 hu
    let p50 := of_not_ne (fun hu => cl106 hu p48 p49)
    let p51 := fun hu => cl283 hu p50
    let p52 := fun hu => cl262 p9 hu
    let p53 := fun hu => cl225 a1 hu
    let p54 := of_not_ne (fun hu => cl158 p52 hu p53)
    let p55 := fun hu => cl290 hu p54
    let p56 := fun hu => cl295 hu p33
    let p57 := fun hu => cl299 hu p47
    let p58 := of_not_ne (fun hu => cl46 p56 p57 hu)
    let p59 := fun hu => cl282 hu p58
    cl42 p51 p55 p59
  have cl489 : col 7 ≠ 2 → col 4 = 2 → col 14 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl487 hu a0 a1 a2 a3
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl353 hu p2
    let p4 := fun hu => cl318 a2 hu
    let p5 := of_not_ne (fun hu => cl78 hu p3 p4)
    let p6 := fun hu => cl358 p5 hu
    let p7 := fun hu => cl488 hu a1 a2 a3
    let p8 := of_not_ne (fun hu => cl166 p6 hu p7)
    let p9 := fun hu => cl413 hu p8
    let p10 := fun hu => cl324 a2 hu
    let p11 := of_not_ne (fun hu => cl126 hu p9 p10)
    let p12 := fun hu => cl415 p11 hu
    let p13 := fun hu => cl380 hu p2
    let p14 := fun hu => cl395 p2 hu
    let p15 := fun hu => cl436 hu
    let p16 := of_not_ne (fun hu => cl130 hu p14 p15)
    let p17 := fun hu => cl361 hu p16
    let p18 := fun hu => cl439 hu
    let p19 := of_not_ne (fun hu => cl82 p17 hu p18)
    let p20 := fun hu => cl365 p19 hu
    let p21 := fun hu => cl222 a1 hu
    let p22 := of_not_ne (fun hu => cl154 hu p20 p21)
    let p23 := fun hu => cl418 hu p22
    let p24 := fun hu => cl355 p5 hu
    let p25 := fun hu => cl423 a3 hu
    let p26 := of_not_ne (fun hu => cl150 p24 hu p25)
    let p27 := fun hu => cl260 hu p26
    let p28 := of_not_ne (fun hu => cl30 hu p27 a0)
    let p29 := fun hu => cl211 hu p28
    let p30 := fun hu => cl210 hu a1
    let p31 := of_not_ne (fun hu => cl14 p29 hu p30)
    let p32 := fun hu => cl215 p31 hu
    let p33 := of_not_ne (fun hu => cl142 p23 p32 hu)
    let p34 := fun hu => cl387 hu p33
    let p35 := of_not_ne (fun hu => cl102 hu p13 p34)
    let p36 := fun hu => cl382 p35 hu
    let p37 := fun hu => cl405 hu a3
    let p38 := of_not_ne (fun hu => cl118 p36 hu p37)
    let p39 := fun hu => cl407 p38 hu
    let p40 := fun hu => cl388 p35 hu
    let p41 := fun hu => cl187 hu p28
    let p42 := fun hu => cl192 hu p33
    let p43 := of_not_ne (fun hu => cl6 p41 hu p42)
    let p44 := fun hu => cl194 p43 hu
    let p45 := of_not_ne (fun hu => cl162 p40 p44 hu)
    let p46 := fun hu => cl426 p45 hu
    let p47 := of_not_ne (fun hu => cl170 hu p39 p46)
    let p48 := fun hu => cl202 hu p47
    let p49 := fun hu => cl247 p28 hu
    let p50 := fun hu => cl270 hu p45
    let p51 := of_not_ne (fun hu => cl34 p49 hu p50)
    let p52 := fun hu => cl197 hu p51
    let p53 := of_not_ne (fun hu => cl10 p48 p52 hu)
    let p54 := fun hu => cl207 p53 hu
    let p55 := of_not_ne (fun hu => cl174 p12 hu p54)
    let p56 := fun hu => cl392 hu p55
    let p57 := fun hu => cl219 a1 hu
    let p58 := of_not_ne (fun hu => cl106 hu p56 p57)
    let p59 := fun hu => cl283 hu p58
    let p60 := fun hu => cl262 p28 hu
    let p61 := fun hu => cl225 a1 hu
    let p62 := of_not_ne (fun hu => cl158 p60 hu p61)
    let p63 := fun hu => cl290 hu p62
    let p64 := fun hu => cl295 hu p47
    let p65 := fun hu => cl299 hu p55
    let p66 := of_not_ne (fun hu => cl46 p64 p65 hu)
    let p67 := fun hu => cl282 hu p66
    cl42 p59 p63 p67
  have cl490 : col 25 = 0 → col 40 ≠ 1 → col 2 ≠ 1 → col 43 ≠ 0 → col 30 ≠ 2 → col 26 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl382 a0 hu
    let p1 := of_not_ne (fun hu => cl118 p0 hu a6)
    let p2 := fun hu => cl332 hu p1
    let p3 := fun hu => cl407 p1 hu
    let p4 := fun hu => cl388 a0 hu
    let p5 := of_not_ne (fun hu => cl162 p4 a1 hu)
    let p6 := fun hu => cl426 p5 hu
    let p7 := of_not_ne (fun hu => cl170 hu p3 p6)
    let p8 := fun hu => cl295 hu p7
    let p9 := fun hu => cl202 hu p7
    let p10 := of_not_ne (fun hu => cl10 p9 a2 hu)
    let p11 := fun hu => cl207 p10 hu
    let p12 := of_not_ne (fun hu => cl174 a3 hu p11)
    let p13 := fun hu => cl299 hu p12
    let p14 := of_not_ne (fun hu => cl46 p8 p13 hu)
    let p15 := fun hu => cl294 p14 hu
    let p16 := of_not_ne (fun hu => cl62 hu p2 p15)
    let p17 := fun hu => cl334 p16 hu
    let p18 := fun hu => cl392 hu p12
    let p19 := of_not_ne (fun hu => cl106 hu p18 a5)
    let p20 := fun hu => cl283 hu p19
    let p21 := fun hu => cl282 hu p14
    let p22 := of_not_ne (fun hu => cl42 p20 hu p21)
    let p23 := fun hu => cl287 p22 hu
    cl122 p17 p23 a4
  have cl491 : col 40 ≠ 1 → col 2 ≠ 1 → col 35 ≠ 0 → col 43 ≠ 0 → col 25 ≠ 1 → col 7 = 2 → col 26 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl255 a5 hu
    let p1 := fun hu => cl490 hu a0 a1 a3 p0 a6 a7
    let p2 := of_not_ne (fun hu => cl102 p1 a4 hu)
    let p3 := fun hu => cl390 p2 hu
    let p4 := of_not_ne (fun hu => cl162 hu a0 p3)
    let p5 := fun hu => cl193 hu p4
    let p6 := fun hu => cl387 p2 hu
    let p7 := of_not_ne (fun hu => cl142 a2 hu p6)
    let p8 := fun hu => cl191 hu p7
    let p9 := fun hu => cl189 hu a5
    cl6 p5 p8 p9
  have cl492 : col 27 = 1 → col 7 = 2 → col 41 ≠ 2 → col 14 = 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl353 hu a0
    let p1 := fun hu => cl318 a3 hu
    let p2 := of_not_ne (fun hu => cl78 hu p0 p1)
    let p3 := fun hu => cl358 p2 hu
    let p4 := of_not_ne (fun hu => cl166 p3 hu a2)
    let p5 := fun hu => cl413 hu p4
    let p6 := fun hu => cl324 a3 hu
    let p7 := of_not_ne (fun hu => cl126 hu p5 p6)
    let p8 := fun hu => cl409 p7 hu
    let p9 := fun hu => cl258 a1 hu
    let p10 := of_not_ne (fun hu => cl138 p8 hu p9)
    let p11 := fun hu => cl200 hu p10
    let p12 := fun hu => cl395 a0 hu
    let p13 := fun hu => cl436 hu
    let p14 := of_not_ne (fun hu => cl130 hu p12 p13)
    let p15 := fun hu => cl361 hu p14
    let p16 := fun hu => cl439 hu
    let p17 := of_not_ne (fun hu => cl82 p15 hu p16)
    let p18 := fun hu => cl365 p17 hu
    let p19 := fun hu => cl327 a3 hu
    let p20 := of_not_ne (fun hu => cl154 hu p18 p19)
    let p21 := fun hu => cl418 hu p20
    let p22 := fun hu => cl415 p7 hu
    let p23 := fun hu => cl380 hu a0
    let p24 := fun hu => cl321 a3 hu
    let p25 := of_not_ne (fun hu => cl491 hu p11 p21 p22 p23 a1 p24 a4)
    let p26 := fun hu => cl425 p25 hu
    let p27 := fun hu => cl269 hu p25
    let p28 := fun hu => cl249 a1 hu
    let p29 := of_not_ne (fun hu => cl34 hu p27 p28)
    let p30 := fun hu => cl196 hu p29
    let p31 := of_not_ne (fun hu => cl10 p30 p11 hu)
    let p32 := fun hu => cl204 p31 hu
    let p33 := of_not_ne (fun hu => cl170 hu p26 p32)
    let p34 := fun hu => cl406 hu p33
    let p35 := of_not_ne (fun hu => cl118 p34 hu a4)
    let p36 := fun hu => cl332 hu p35
    let p37 := fun hu => cl295 hu p33
    let p38 := fun hu => cl207 p31 hu
    let p39 := of_not_ne (fun hu => cl174 p22 hu p38)
    let p40 := fun hu => cl299 hu p39
    let p41 := of_not_ne (fun hu => cl46 p37 p40 hu)
    let p42 := fun hu => cl294 p41 hu
    let p43 := of_not_ne (fun hu => cl62 hu p36 p42)
    let p44 := fun hu => cl334 p43 hu
    let p45 := fun hu => cl392 hu p39
    let p46 := of_not_ne (fun hu => cl106 hu p45 p24)
    let p47 := fun hu => cl283 hu p46
    let p48 := fun hu => cl282 hu p41
    let p49 := of_not_ne (fun hu => cl42 p47 hu p48)
    let p50 := fun hu => cl287 p49 hu
    let p51 := fun hu => cl255 a1 hu
    cl122 p44 p50 p51
  have cl493 : col 40 = 1 → col 35 ≠ 1 → col 25 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl194 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu p0 a3)
    let p2 := fun hu => cl190 p1 hu
    let p3 := fun hu => cl389 hu a0
    let p4 := of_not_ne (fun hu => cl102 a2 p3 hu)
    let p5 := fun hu => cl387 p4 hu
    cl142 p2 a1 p5
  have cl494 : col 40 = 0 → col 2 ≠ 0 → col 43 ≠ 1 → col 30 ≠ 2 → col 8 ≠ 2 → col 26 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl268 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 hu a4)
    let p2 := fun hu => cl197 hu p1
    let p3 := of_not_ne (fun hu => cl10 a1 p2 hu)
    let p4 := fun hu => cl207 p3 hu
    let p5 := of_not_ne (fun hu => cl174 hu a2 p4)
    let p6 := fun hu => cl391 hu p5
    let p7 := of_not_ne (fun hu => cl106 p6 hu a5)
    let p8 := fun hu => cl284 hu p7
    let p9 := fun hu => cl298 hu p5
    let p10 := fun hu => cl424 a0 hu
    let p11 := fun hu => cl204 p3 hu
    let p12 := of_not_ne (fun hu => cl170 p10 hu p11)
    let p13 := fun hu => cl296 hu p12
    let p14 := of_not_ne (fun hu => cl46 p9 p13 hu)
    let p15 := fun hu => cl282 hu p14
    let p16 := of_not_ne (fun hu => cl42 hu p8 p15)
    let p17 := fun hu => cl286 p16 hu
    let p18 := fun hu => cl407 hu p12
    let p19 := of_not_ne (fun hu => cl118 hu p18 a6)
    let p20 := fun hu => cl331 hu p19
    let p21 := fun hu => cl294 p14 hu
    let p22 := of_not_ne (fun hu => cl62 p20 hu p21)
    let p23 := fun hu => cl335 p22 hu
    cl122 p17 p23 a3
  have cl495 : col 7 = 2 → col 14 = 2 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl267 a0 hu
    let p1 := fun hu => cl492 hu a0 p0 a1 a2
    let p2 := fun hu => cl435 hu
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl352 hu p3
    let p5 := fun hu => cl318 a1 hu
    let p6 := of_not_ne (fun hu => cl78 p4 hu p5)
    let p7 := fun hu => cl359 p6 hu
    let p8 := of_not_ne (fun hu => cl166 hu p7 p0)
    let p9 := fun hu => cl412 hu p8
    let p10 := fun hu => cl324 a1 hu
    let p11 := of_not_ne (fun hu => cl126 p9 hu p10)
    let p12 := fun hu => cl416 p11 hu
    let p13 := fun hu => cl410 p11 hu
    let p14 := fun hu => cl258 a0 hu
    let p15 := of_not_ne (fun hu => cl138 hu p13 p14)
    let p16 := fun hu => cl199 hu p15
    let p17 := fun hu => cl379 hu p3
    let p18 := fun hu => cl255 a0 hu
    let p19 := fun hu => cl249 a0 hu
    let p20 := fun hu => cl321 a1 hu
    let p21 := fun hu => cl494 hu p16 p12 p18 p19 p20 a2
    let p22 := fun hu => cl394 p3 hu
    let p23 := fun hu => cl436 hu
    let p24 := of_not_ne (fun hu => cl130 p22 hu p23)
    let p25 := fun hu => cl362 hu p24
    let p26 := fun hu => cl439 hu
    let p27 := of_not_ne (fun hu => cl82 hu p25 p26)
    let p28 := fun hu => cl364 p27 hu
    let p29 := fun hu => cl327 a1 hu
    let p30 := of_not_ne (fun hu => cl154 p28 hu p29)
    let p31 := fun hu => cl419 hu p30
    let p32 := fun hu => cl189 hu a0
    let p33 := fun hu => cl493 hu p31 p17 p32
    let p34 := of_not_ne (fun hu => cl162 p21 p33 hu)
    let p35 := fun hu => cl390 hu p34
    let p36 := of_not_ne (fun hu => cl102 p17 hu p35)
    let p37 := fun hu => cl383 p36 hu
    let p38 := of_not_ne (fun hu => cl118 hu p37 a2)
    let p39 := fun hu => cl406 p38 hu
    let p40 := fun hu => cl426 p34 hu
    let p41 := of_not_ne (fun hu => cl170 p39 hu p40)
    let p42 := fun hu => cl203 hu p41
    let p43 := of_not_ne (fun hu => cl10 p16 p42 hu)
    let p44 := fun hu => cl207 p43 hu
    let p45 := of_not_ne (fun hu => cl174 hu p12 p44)
    let p46 := fun hu => cl391 hu p45
    let p47 := of_not_ne (fun hu => cl106 p46 hu p20)
    let p48 := fun hu => cl284 hu p47
    let p49 := fun hu => cl298 hu p45
    let p50 := fun hu => cl296 hu p41
    let p51 := of_not_ne (fun hu => cl46 p49 p50 hu)
    let p52 := fun hu => cl282 hu p51
    let p53 := of_not_ne (fun hu => cl42 hu p48 p52)
    let p54 := fun hu => cl286 p53 hu
    let p55 := fun hu => cl331 hu p38
    let p56 := fun hu => cl294 p51 hu
    let p57 := of_not_ne (fun hu => cl62 p55 hu p56)
    let p58 := fun hu => cl335 p57 hu
    cl122 p54 p58 p18
  have cl496 : col 43 = 0 → col 40 ≠ 1 → col 14 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl205 hu a0
    let p1 := fun hu => cl391 hu a0
    let p2 := fun hu => cl321 a2 hu
    let p3 := of_not_ne (fun hu => cl106 p1 hu p2)
    let p4 := fun hu => cl218 hu p3
    let p5 := fun hu => cl405 hu a3
    let p6 := fun hu => cl495 hu a2 p5
    let p7 := fun hu => cl489 p6 hu a2 a3
    let p8 := of_not_ne (fun hu => cl18 hu p4 p7)
    let p9 := fun hu => cl220 p8 hu
    let p10 := fun hu => cl327 a2 hu
    let p11 := of_not_ne (fun hu => cl154 p9 hu p10)
    let p12 := fun hu => cl419 hu p11
    let p13 := fun hu => cl208 hu p8
    let p14 := fun hu => cl365 hu p11
    let p15 := fun hu => cl439 hu
    let p16 := of_not_ne (fun hu => cl82 hu p14 p15)
    let p17 := fun hu => cl361 p16 hu
    let p18 := fun hu => cl436 hu
    let p19 := of_not_ne (fun hu => cl130 p17 hu p18)
    let p20 := fun hu => cl395 hu p19
    let p21 := fun hu => cl435 hu
    let p22 := of_not_ne (fun hu => cl110 hu p20 p21)
    let p23 := fun hu => cl352 hu p22
    let p24 := fun hu => cl318 a2 hu
    let p25 := of_not_ne (fun hu => cl78 p23 hu p24)
    let p26 := fun hu => cl356 p25 hu
    let p27 := fun hu => cl423 a3 hu
    let p28 := of_not_ne (fun hu => cl150 hu p26 p27)
    let p29 := fun hu => cl259 hu p28
    let p30 := of_not_ne (fun hu => cl30 p29 hu p6)
    let p31 := fun hu => cl212 hu p30
    let p32 := of_not_ne (fun hu => cl14 p13 p31 hu)
    let p33 := fun hu => cl216 p32 hu
    let p34 := of_not_ne (fun hu => cl142 hu p12 p33)
    let p35 := fun hu => cl190 hu p34
    let p36 := fun hu => cl188 hu p30
    let p37 := of_not_ne (fun hu => cl6 p35 p36 hu)
    let p38 := fun hu => cl195 p37 hu
    let p39 := of_not_ne (fun hu => cl162 hu a1 p38)
    let p40 := fun hu => cl268 hu p39
    let p41 := fun hu => cl248 p30 hu
    let p42 := of_not_ne (fun hu => cl34 p40 p41 hu)
    let p43 := fun hu => cl198 hu p42
    let p44 := of_not_ne (fun hu => cl10 p0 hu p43)
    let p45 := fun hu => cl424 p39 hu
    let p46 := fun hu => cl298 hu a0
    let p47 := fun hu => cl251 p30 hu
    let p48 := fun hu => cl348 hu a3
    let p49 := fun hu => cl378 hu a3
    let p50 := of_not_ne (fun hu => cl467 hu p48 p49)
    let p51 := fun hu => cl351 hu p50
    let p52 := of_not_ne (fun hu => cl74 hu p47 p51)
    let p53 := fun hu => cl328 hu p52
    let p54 := fun hu => cl284 hu p3
    let p55 := fun hu => cl223 p8 hu
    let p56 := fun hu => cl263 p30 hu
    let p57 := of_not_ne (fun hu => cl158 p55 p56 hu)
    let p58 := fun hu => cl291 hu p57
    let p59 := of_not_ne (fun hu => cl42 hu p54 p58)
    let p60 := fun hu => cl286 p59 hu
    let p61 := fun hu => cl254 p30 hu
    let p62 := of_not_ne (fun hu => cl122 p60 p61 hu)
    let p63 := fun hu => cl336 hu p62
    let p64 := of_not_ne (fun hu => cl62 p53 hu p63)
    let p65 := fun hu => cl293 hu p64
    let p66 := of_not_ne (fun hu => cl46 p46 p65 hu)
    let p67 := fun hu => cl297 p66 hu
    let p68 := of_not_ne (fun hu => cl170 p45 hu p67)
    cl203 p44 p68
  have cl498 : col 11 = 1 → col 30 = 2 → col 14 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl293 a0 hu
    let p1 := fun hu => cl336 hu a1
    let p2 := of_not_ne (fun hu => cl62 hu p0 p1)
    let p3 := fun hu => cl328 p2 hu
    let p4 := fun hu => cl348 hu a3
    let p5 := fun hu => cl378 hu a3
    let p6 := of_not_ne (fun hu => cl467 hu p4 p5)
    let p7 := fun hu => cl351 hu p6
    let p8 := of_not_ne (fun hu => cl74 p3 hu p7)
    let p9 := fun hu => cl251 hu p8
    let p10 := fun hu => cl255 hu a1
    let p11 := of_not_ne (fun hu => cl30 hu p9 p10)
    let p12 := fun hu => cl259 p11 hu
    let p13 := fun hu => cl423 a3 hu
    let p14 := of_not_ne (fun hu => cl150 p12 hu p13)
    let p15 := fun hu => cl356 hu p14
    let p16 := fun hu => cl318 a2 hu
    let p17 := of_not_ne (fun hu => cl78 hu p15 p16)
    let p18 := fun hu => cl352 p17 hu
    let p19 := fun hu => cl435 hu
    let p20 := of_not_ne (fun hu => cl110 p18 hu p19)
    let p21 := fun hu => cl281 hu a0
    let p22 := fun hu => cl288 hu a1
    let p23 := of_not_ne (fun hu => cl42 hu p21 p22)
    let p24 := fun hu => cl283 p23 hu
    let p25 := fun hu => cl321 a2 hu
    let p26 := of_not_ne (fun hu => cl106 p24 hu p25)
    let p27 := fun hu => cl218 hu p26
    let p28 := fun hu => cl489 p10 hu a2 a3
    let p29 := of_not_ne (fun hu => cl18 hu p27 p28)
    let p30 := fun hu => cl220 p29 hu
    let p31 := fun hu => cl327 a2 hu
    let p32 := of_not_ne (fun hu => cl154 p30 hu p31)
    let p33 := fun hu => cl365 hu p32
    let p34 := fun hu => cl439 hu
    let p35 := of_not_ne (fun hu => cl82 hu p33 p34)
    let p36 := fun hu => cl361 p35 hu
    let p37 := fun hu => cl436 hu
    let p38 := of_not_ne (fun hu => cl130 p36 hu p37)
    cl395 p20 p38
  have cl499 : col 30 = 2 → col 11 ≠ 2 → col 14 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl498 hu a0 a2 a3
    let p1 := of_not_ne (fun hu => cl46 hu p0 a1)
    let p2 := fun hu => cl292 p1 hu
    let p3 := fun hu => cl336 hu a0
    let p4 := of_not_ne (fun hu => cl62 p2 hu p3)
    let p5 := fun hu => cl329 p4 hu
    let p6 := fun hu => cl348 hu a3
    let p7 := fun hu => cl378 hu a3
    let p8 := of_not_ne (fun hu => cl467 hu p6 p7)
    let p9 := fun hu => cl351 hu p8
    let p10 := of_not_ne (fun hu => cl74 hu p5 p9)
    let p11 := fun hu => cl250 hu p10
    let p12 := fun hu => cl255 hu a0
    let p13 := of_not_ne (fun hu => cl30 p11 hu p12)
    let p14 := fun hu => cl260 p13 hu
    let p15 := fun hu => cl423 a3 hu
    let p16 := of_not_ne (fun hu => cl150 hu p14 p15)
    let p17 := fun hu => cl355 hu p16
    let p18 := fun hu => cl318 a2 hu
    let p19 := of_not_ne (fun hu => cl78 p17 hu p18)
    let p20 := fun hu => cl353 p19 hu
    let p21 := fun hu => cl435 hu
    let p22 := of_not_ne (fun hu => cl110 hu p20 p21)
    let p23 := fun hu => cl280 hu p1
    let p24 := fun hu => cl288 hu a0
    let p25 := of_not_ne (fun hu => cl42 p23 hu p24)
    let p26 := fun hu => cl284 p25 hu
    let p27 := fun hu => cl321 a2 hu
    let p28 := of_not_ne (fun hu => cl106 hu p26 p27)
    let p29 := fun hu => cl217 hu p28
    let p30 := fun hu => cl489 p12 hu a2 a3
    let p31 := of_not_ne (fun hu => cl18 p29 hu p30)
    let p32 := fun hu => cl221 p31 hu
    let p33 := fun hu => cl327 a2 hu
    let p34 := of_not_ne (fun hu => cl154 hu p32 p33)
    let p35 := fun hu => cl364 hu p34
    let p36 := fun hu => cl439 hu
    let p37 := of_not_ne (fun hu => cl82 p35 hu p36)
    let p38 := fun hu => cl362 p37 hu
    let p39 := fun hu => cl436 hu
    let p40 := of_not_ne (fun hu => cl130 hu p38 p39)
    cl394 p22 p40
  have cl500 : col 7 = 1 → col 10 ≠ 0 → col 4 ≠ 2 → col 38 ≠ 2 → col 26 ≠ 2 → col 19 ≠ 2 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl260 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu p0 a6)
    let p2 := fun hu => cl355 hu p1
    let p3 := of_not_ne (fun hu => cl78 p2 hu a5)
    let p4 := fun hu => cl353 p3 hu
    let p5 := fun hu => cl435 hu
    let p6 := of_not_ne (fun hu => cl110 hu p4 p5)
    let p7 := fun hu => cl394 p6 hu
    let p8 := fun hu => cl436 hu
    let p9 := of_not_ne (fun hu => cl130 p7 hu p8)
    let p10 := fun hu => cl362 hu p9
    let p11 := fun hu => cl439 hu
    let p12 := of_not_ne (fun hu => cl82 hu p10 p11)
    let p13 := fun hu => cl364 p12 hu
    let p14 := of_not_ne (fun hu => cl154 p13 hu a3)
    let p15 := fun hu => cl221 hu p14
    let p16 := of_not_ne (fun hu => cl18 hu p15 a2)
    let p17 := fun hu => cl217 p16 hu
    let p18 := of_not_ne (fun hu => cl106 p17 hu a4)
    let p19 := fun hu => cl284 hu p18
    let p20 := fun hu => cl223 p16 hu
    let p21 := fun hu => cl263 a0 hu
    let p22 := of_not_ne (fun hu => cl158 p20 p21 hu)
    let p23 := fun hu => cl291 hu p22
    cl42 a1 p19 p23
  have cl501 : col 10 ≠ 0 → col 30 ≠ 2 → col 4 ≠ 2 → col 7 ≠ 2 → col 38 ≠ 2 → col 26 ≠ 2 → col 19 ≠ 2 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl500 hu a0 a2 a4 a5 a6 a7
    let p1 := of_not_ne (fun hu => cl30 hu p0 a3)
    let p2 := fun hu => cl259 p1 hu
    let p3 := of_not_ne (fun hu => cl150 p2 hu a7)
    let p4 := fun hu => cl356 hu p3
    let p5 := of_not_ne (fun hu => cl78 hu p4 a6)
    let p6 := fun hu => cl352 p5 hu
    let p7 := fun hu => cl435 hu
    let p8 := of_not_ne (fun hu => cl110 p6 hu p7)
    let p9 := fun hu => cl395 p8 hu
    let p10 := fun hu => cl436 hu
    let p11 := of_not_ne (fun hu => cl130 hu p9 p10)
    let p12 := fun hu => cl361 hu p11
    let p13 := fun hu => cl439 hu
    let p14 := of_not_ne (fun hu => cl82 p12 hu p13)
    let p15 := fun hu => cl262 p1 hu
    let p16 := fun hu => cl253 p1 hu
    let p17 := of_not_ne (fun hu => cl122 p16 hu a1)
    let p18 := fun hu => cl287 hu p17
    let p19 := of_not_ne (fun hu => cl42 a0 p18 hu)
    let p20 := fun hu => cl291 p19 hu
    let p21 := of_not_ne (fun hu => cl158 p15 hu p20)
    let p22 := fun hu => cl224 hu p21
    let p23 := of_not_ne (fun hu => cl18 hu p22 a2)
    let p24 := fun hu => cl220 p23 hu
    let p25 := of_not_ne (fun hu => cl154 p24 hu a4)
    cl365 p14 p25
  have cl502 : col 30 ≠ 2 → col 4 ≠ 2 → col 37 ≠ 2 → col 7 ≠ 2 → col 38 ≠ 2 → col 26 ≠ 2 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl501 hu a0 a1 a3 a4 a5 a6 a2)
    let p1 := fun hu => cl286 p0 hu
    let p2 := of_not_ne (fun hu => cl122 p1 hu a0)
    let p3 := fun hu => cl254 hu p2
    let p4 := of_not_ne (fun hu => cl30 hu p3 a3)
    let p5 := fun hu => cl259 p4 hu
    let p6 := of_not_ne (fun hu => cl150 p5 hu a2)
    let p7 := fun hu => cl356 hu p6
    let p8 := of_not_ne (fun hu => cl78 hu p7 a6)
    let p9 := fun hu => cl352 p8 hu
    let p10 := fun hu => cl435 hu
    let p11 := of_not_ne (fun hu => cl110 p9 hu p10)
    let p12 := fun hu => cl283 p0 hu
    let p13 := of_not_ne (fun hu => cl106 p12 hu a5)
    let p14 := fun hu => cl218 hu p13
    let p15 := of_not_ne (fun hu => cl18 hu p14 a1)
    let p16 := fun hu => cl220 p15 hu
    let p17 := of_not_ne (fun hu => cl154 p16 hu a4)
    let p18 := fun hu => cl365 hu p17
    let p19 := fun hu => cl439 hu
    let p20 := of_not_ne (fun hu => cl82 hu p18 p19)
    let p21 := fun hu => cl361 p20 hu
    let p22 := fun hu => cl436 hu
    let p23 := of_not_ne (fun hu => cl130 p21 hu p22)
    cl395 p11 p23
  have cl503 : col 40 ≠ 1 → col 14 = 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl496 hu a0 a1 a2
    let p1 := fun hu => cl405 hu a2
    let p2 := fun hu => cl495 hu a1 p1
    let p3 := fun hu => cl489 p2 hu a1 a2
    let p4 := fun hu => cl423 a2 hu
    let p5 := fun hu => cl327 a1 hu
    let p6 := fun hu => cl321 a1 hu
    let p7 := fun hu => cl318 a1 hu
    let p8 := of_not_ne (fun hu => cl502 hu p3 p4 p2 p5 p6 p7)
    let p9 := of_not_ne (fun hu => cl499 p8 hu a1 a2)
    let p10 := fun hu => cl300 p9 hu
    let p11 := of_not_ne (fun hu => cl174 p0 hu p10)
    let p12 := fun hu => cl392 hu p11
    let p13 := of_not_ne (fun hu => cl106 hu p12 p6)
    let p14 := fun hu => cl283 hu p13
    let p15 := fun hu => cl500 hu p14 p3 p5 p6 p7 p4
    let p16 := of_not_ne (fun hu => cl30 hu p15 p2)
    let p17 := fun hu => cl187 hu p16
    let p18 := fun hu => cl217 hu p13
    let p19 := of_not_ne (fun hu => cl18 p18 hu p3)
    let p20 := fun hu => cl221 p19 hu
    let p21 := of_not_ne (fun hu => cl154 hu p20 p5)
    let p22 := fun hu => cl418 hu p21
    let p23 := fun hu => cl211 hu p16
    let p24 := fun hu => cl209 hu p19
    let p25 := of_not_ne (fun hu => cl14 p23 p24 hu)
    let p26 := fun hu => cl216 p25 hu
    let p27 := of_not_ne (fun hu => cl142 p22 hu p26)
    let p28 := fun hu => cl191 hu p27
    let p29 := of_not_ne (fun hu => cl6 p17 p28 hu)
    let p30 := fun hu => cl195 p29 hu
    let p31 := of_not_ne (fun hu => cl162 hu a0 p30)
    let p32 := fun hu => cl250 p16 hu
    let p33 := fun hu => cl348 hu a2
    let p34 := fun hu => cl378 hu a2
    let p35 := of_not_ne (fun hu => cl467 hu p33 p34)
    let p36 := fun hu => cl351 hu p35
    let p37 := of_not_ne (fun hu => cl74 p32 hu p36)
    let p38 := fun hu => cl329 hu p37
    let p39 := fun hu => cl336 hu p8
    let p40 := of_not_ne (fun hu => cl62 hu p38 p39)
    let p41 := fun hu => cl331 p40 hu
    let p42 := of_not_ne (fun hu => cl118 p41 hu p1)
    let p43 := fun hu => cl407 p42 hu
    let p44 := fun hu => cl297 p9 hu
    let p45 := of_not_ne (fun hu => cl170 hu p43 p44)
    cl424 p31 p45
  have cl504 : col 14 = 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl503 hu a0 a1)
    let p1 := fun hu => cl425 p0 hu
    let p2 := fun hu => cl405 hu a1
    let p3 := fun hu => cl495 hu a0 p2
    let p4 := fun hu => cl489 p3 hu a0 a1
    let p5 := fun hu => cl423 a1 hu
    let p6 := fun hu => cl327 a0 hu
    let p7 := fun hu => cl321 a0 hu
    let p8 := fun hu => cl318 a0 hu
    let p9 := of_not_ne (fun hu => cl502 hu p4 p5 p3 p6 p7 p8)
    let p10 := of_not_ne (fun hu => cl499 p9 hu a0 a1)
    let p11 := fun hu => cl297 p10 hu
    let p12 := of_not_ne (fun hu => cl170 hu p1 p11)
    let p13 := fun hu => cl202 hu p12
    let p14 := fun hu => cl406 hu p12
    let p15 := of_not_ne (fun hu => cl118 p14 hu p2)
    let p16 := fun hu => cl332 hu p15
    let p17 := fun hu => cl336 hu p9
    let p18 := of_not_ne (fun hu => cl62 hu p16 p17)
    let p19 := fun hu => cl328 p18 hu
    let p20 := fun hu => cl348 hu a1
    let p21 := fun hu => cl378 hu a1
    let p22 := of_not_ne (fun hu => cl467 hu p20 p21)
    let p23 := fun hu => cl351 hu p22
    let p24 := of_not_ne (fun hu => cl74 p19 hu p23)
    let p25 := fun hu => cl251 hu p24
    let p26 := of_not_ne (fun hu => cl30 hu p25 p3)
    let p27 := fun hu => cl247 p26 hu
    let p28 := fun hu => cl269 hu p0
    let p29 := of_not_ne (fun hu => cl34 p27 p28 hu)
    let p30 := fun hu => cl198 hu p29
    let p31 := of_not_ne (fun hu => cl10 p13 hu p30)
    let p32 := fun hu => cl206 p31 hu
    let p33 := fun hu => cl300 p10 hu
    let p34 := of_not_ne (fun hu => cl174 hu p32 p33)
    let p35 := fun hu => cl391 hu p34
    let p36 := of_not_ne (fun hu => cl106 p35 hu p7)
    let p37 := fun hu => cl218 hu p36
    let p38 := of_not_ne (fun hu => cl18 hu p37 p4)
    let p39 := fun hu => cl220 p38 hu
    let p40 := fun hu => cl259 p26 hu
    let p41 := of_not_ne (fun hu => cl150 p40 hu p5)
    let p42 := fun hu => cl356 hu p41
    let p43 := of_not_ne (fun hu => cl78 hu p42 p8)
    let p44 := fun hu => cl352 p43 hu
    let p45 := fun hu => cl435 hu
    let p46 := of_not_ne (fun hu => cl110 p44 hu p45)
    let p47 := fun hu => cl395 p46 hu
    let p48 := fun hu => cl436 hu
    let p49 := of_not_ne (fun hu => cl130 hu p47 p48)
    let p50 := fun hu => cl361 hu p49
    let p51 := fun hu => cl439 hu
    let p52 := of_not_ne (fun hu => cl82 p50 hu p51)
    let p53 := fun hu => cl365 p52 hu
    cl154 p39 p53 p6
  have cl505 : col 19 = 0 → col 38 = 2 → col 26 ≠ 2 → col 7 = 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl352 a0 hu
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl380 hu p2
    let p4 := fun hu => cl250 a3 hu
    let p5 := fun hu => cl348 hu a4
    let p6 := fun hu => cl378 hu a4
    let p7 := of_not_ne (fun hu => cl467 hu p5 p6)
    let p8 := fun hu => cl351 hu p7
    let p9 := of_not_ne (fun hu => cl74 p4 hu p8)
    let p10 := fun hu => cl329 hu p9
    let p11 := fun hu => cl253 a3 hu
    let p12 := fun hu => cl316 hu a0
    let p13 := fun hu => cl327 hu a1
    let p14 := of_not_ne (fun hu => cl58 p12 hu p13)
    let p15 := fun hu => cl320 p14 hu
    let p16 := of_not_ne (fun hu => cl106 hu p15 a2)
    let p17 := fun hu => cl283 hu p16
    let p18 := fun hu => cl262 a3 hu
    let p19 := fun hu => cl217 hu p16
    let p20 := fun hu => cl222 hu a1
    let p21 := of_not_ne (fun hu => cl18 p19 hu p20)
    let p22 := fun hu => cl224 p21 hu
    let p23 := of_not_ne (fun hu => cl158 p18 p22 hu)
    let p24 := fun hu => cl291 hu p23
    let p25 := of_not_ne (fun hu => cl42 p17 hu p24)
    let p26 := fun hu => cl287 p25 hu
    let p27 := of_not_ne (fun hu => cl122 p11 p26 hu)
    let p28 := fun hu => cl336 hu p27
    let p29 := of_not_ne (fun hu => cl62 hu p10 p28)
    let p30 := fun hu => cl331 p29 hu
    let p31 := fun hu => cl405 hu a4
    let p32 := of_not_ne (fun hu => cl118 p30 hu p31)
    let p33 := fun hu => cl407 p32 hu
    let p34 := fun hu => cl292 hu p29
    let p35 := fun hu => cl281 p25 hu
    let p36 := of_not_ne (fun hu => cl46 p34 p35 hu)
    let p37 := fun hu => cl297 p36 hu
    let p38 := of_not_ne (fun hu => cl170 hu p33 p37)
    let p39 := fun hu => cl424 hu p38
    let p40 := fun hu => cl247 a3 hu
    let p41 := fun hu => cl202 hu p38
    let p42 := fun hu => cl391 p16 hu
    let p43 := fun hu => cl300 p36 hu
    let p44 := of_not_ne (fun hu => cl174 p42 hu p43)
    let p45 := fun hu => cl206 hu p44
    let p46 := of_not_ne (fun hu => cl10 p41 p45 hu)
    let p47 := fun hu => cl198 p46 hu
    let p48 := of_not_ne (fun hu => cl34 p40 hu p47)
    let p49 := fun hu => cl269 p48 hu
    let p50 := of_not_ne (fun hu => cl162 p39 p49 hu)
    let p51 := fun hu => cl390 hu p50
    let p52 := of_not_ne (fun hu => cl102 hu p3 p51)
    let p53 := fun hu => cl385 p52 hu
    let p54 := fun hu => cl187 hu a3
    let p55 := fun hu => cl195 hu p50
    let p56 := of_not_ne (fun hu => cl6 p54 hu p55)
    let p57 := fun hu => cl191 p56 hu
    let p58 := fun hu => cl420 hu a1
    cl142 p53 p57 p58
  have cl506 : col 4 = 1 → col 35 ≠ 2 → col 26 ≠ 2 → col 15 ≠ 1 → col 39 ≠ 0 → col 30 ≠ 0 → col 8 ≠ 0 → col 1 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl218 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu p0 a2)
    let p2 := fun hu => cl283 hu p1
    let p3 := fun hu => cl224 a0 hu
    let p4 := of_not_ne (fun hu => cl158 a4 p3 hu)
    let p5 := fun hu => cl291 hu p4
    let p6 := of_not_ne (fun hu => cl42 p2 hu p5)
    let p7 := fun hu => cl287 p6 hu
    let p8 := of_not_ne (fun hu => cl122 a5 p7 hu)
    let p9 := fun hu => cl336 hu p8
    let p10 := of_not_ne (fun hu => cl62 hu a3 p9)
    let p11 := fun hu => cl331 p10 hu
    let p12 := of_not_ne (fun hu => cl118 p11 hu a8)
    let p13 := fun hu => cl383 hu p12
    let p14 := fun hu => cl407 p12 hu
    let p15 := fun hu => cl292 hu p10
    let p16 := fun hu => cl281 p6 hu
    let p17 := of_not_ne (fun hu => cl46 p15 p16 hu)
    let p18 := fun hu => cl297 p17 hu
    let p19 := of_not_ne (fun hu => cl170 hu p14 p18)
    let p20 := fun hu => cl424 hu p19
    let p21 := fun hu => cl202 hu p19
    let p22 := fun hu => cl391 p1 hu
    let p23 := fun hu => cl300 p17 hu
    let p24 := of_not_ne (fun hu => cl174 p22 hu p23)
    let p25 := fun hu => cl206 hu p24
    let p26 := of_not_ne (fun hu => cl10 p21 p25 hu)
    let p27 := fun hu => cl198 p26 hu
    let p28 := of_not_ne (fun hu => cl34 a6 hu p27)
    let p29 := fun hu => cl269 p28 hu
    let p30 := of_not_ne (fun hu => cl162 p20 p29 hu)
    let p31 := fun hu => cl390 hu p30
    let p32 := of_not_ne (fun hu => cl102 hu p13 p31)
    let p33 := fun hu => cl385 p32 hu
    let p34 := fun hu => cl195 hu p30
    let p35 := of_not_ne (fun hu => cl6 a7 hu p34)
    let p36 := fun hu => cl191 p35 hu
    cl142 p33 p36 a1
  have cl507 : col 29 = 1 → col 40 ≠ 1 → col 42 ≠ 2 → col 35 ≠ 2 → col 1 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl383 hu a0
    let p1 := fun hu => cl407 a0 hu
    let p2 := of_not_ne (fun hu => cl170 hu p1 a2)
    let p3 := fun hu => cl424 hu p2
    let p4 := of_not_ne (fun hu => cl162 p3 a1 hu)
    let p5 := fun hu => cl390 hu p4
    let p6 := of_not_ne (fun hu => cl102 hu p0 p5)
    let p7 := fun hu => cl385 p6 hu
    let p8 := fun hu => cl195 hu p4
    let p9 := of_not_ne (fun hu => cl6 a4 hu p8)
    let p10 := fun hu => cl191 p9 hu
    cl142 p7 p10 a3
  have cl508 : col 38 = 2 → col 26 ≠ 2 → col 7 = 0 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl420 hu a0
    let p1 := fun hu => cl250 a2 hu
    let p2 := fun hu => cl348 hu a3
    let p3 := fun hu => cl378 hu a3
    let p4 := of_not_ne (fun hu => cl467 hu p2 p3)
    let p5 := fun hu => cl351 hu p4
    let p6 := of_not_ne (fun hu => cl74 p1 hu p5)
    let p7 := fun hu => cl329 hu p6
    let p8 := fun hu => cl262 a2 hu
    let p9 := fun hu => cl253 a2 hu
    let p10 := fun hu => cl247 a2 hu
    let p11 := fun hu => cl187 hu a2
    let p12 := fun hu => cl405 hu a3
    let p13 := fun hu => cl506 hu p0 a1 p7 p8 p9 p10 p11 p12
    let p14 := fun hu => cl222 hu a0
    let p15 := of_not_ne (fun hu => cl18 hu p13 p14)
    let p16 := fun hu => cl217 p15 hu
    let p17 := of_not_ne (fun hu => cl106 p16 hu a1)
    let p18 := fun hu => cl392 p17 hu
    let p19 := fun hu => cl320 hu p17
    let p20 := fun hu => cl327 hu a0
    let p21 := of_not_ne (fun hu => cl58 hu p19 p20)
    let p22 := fun hu => cl322 p21 hu
    let p23 := fun hu => cl265 a2 hu
    let p24 := fun hu => cl505 hu a0 a1 a2 a3
    let p25 := fun hu => cl259 a2 hu
    let p26 := fun hu => cl423 a3 hu
    let p27 := of_not_ne (fun hu => cl150 p25 hu p26)
    let p28 := fun hu => cl356 hu p27
    let p29 := of_not_ne (fun hu => cl78 p24 p28 hu)
    let p30 := fun hu => cl360 p29 hu
    let p31 := of_not_ne (fun hu => cl166 p23 hu p30)
    let p32 := fun hu => cl413 hu p31
    let p33 := of_not_ne (fun hu => cl126 p22 p32 hu)
    let p34 := fun hu => cl417 p33 hu
    let p35 := of_not_ne (fun hu => cl174 hu p18 p34)
    let p36 := fun hu => cl298 hu p35
    let p37 := fun hu => cl205 hu p35
    let p38 := fun hu => cl256 a2 hu
    let p39 := fun hu => cl411 p33 hu
    let p40 := of_not_ne (fun hu => cl138 p38 hu p39)
    let p41 := fun hu => cl200 hu p40
    let p42 := of_not_ne (fun hu => cl10 p37 p41 hu)
    let p43 := fun hu => cl198 p42 hu
    let p44 := of_not_ne (fun hu => cl34 p10 hu p43)
    let p45 := fun hu => cl269 p44 hu
    let p46 := fun hu => cl204 p42 hu
    let p47 := fun hu => cl507 hu p45 p46 p0 p11
    let p48 := of_not_ne (fun hu => cl118 hu p47 p12)
    let p49 := fun hu => cl406 p48 hu
    let p50 := of_not_ne (fun hu => cl170 p49 hu p46)
    let p51 := fun hu => cl296 hu p50
    let p52 := fun hu => cl331 hu p48
    let p53 := of_not_ne (fun hu => cl62 p52 p7 hu)
    let p54 := fun hu => cl294 hu p53
    cl46 p36 p51 p54
  have cl509 : col 35 ≠ 2 → col 38 = 0 → col 26 ≠ 2 → col 15 ≠ 1 → col 39 ≠ 0 → col 30 ≠ 0 → col 8 ≠ 0 → col 3 ≠ 0 → col 1 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl418 hu a1
    let p1 := of_not_ne (fun hu => cl142 p0 hu a0)
    let p2 := fun hu => cl215 hu p1
    let p3 := fun hu => cl220 hu a1
    let p4 := fun hu => cl506 hu a0 a2 a3 a4 a5 a6 a8 a9
    let p5 := of_not_ne (fun hu => cl18 p3 p4 hu)
    let p6 := fun hu => cl210 hu p5
    cl14 a7 p2 p6
  have cl510 : col 38 = 0 → col 26 ≠ 2 → col 7 = 0 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl325 hu a0
    let p1 := fun hu => cl504 hu a3
    let p2 := of_not_ne (fun hu => cl58 p0 hu p1)
    let p3 := fun hu => cl320 p2 hu
    let p4 := of_not_ne (fun hu => cl106 hu p3 a1)
    let p5 := fun hu => cl283 hu p4
    let p6 := fun hu => cl262 a2 hu
    let p7 := fun hu => cl220 hu a0
    let p8 := fun hu => cl211 hu a2
    let p9 := fun hu => cl250 a2 hu
    let p10 := fun hu => cl348 hu a3
    let p11 := fun hu => cl378 hu a3
    let p12 := of_not_ne (fun hu => cl467 hu p10 p11)
    let p13 := fun hu => cl351 hu p12
    let p14 := of_not_ne (fun hu => cl74 p9 hu p13)
    let p15 := fun hu => cl329 hu p14
    let p16 := fun hu => cl253 a2 hu
    let p17 := fun hu => cl247 a2 hu
    let p18 := fun hu => cl187 hu a2
    let p19 := fun hu => cl405 hu a3
    let p20 := of_not_ne (fun hu => cl509 hu a0 a1 p15 p6 p16 p17 p8 p18 p19)
    let p21 := fun hu => cl216 hu p20
    let p22 := of_not_ne (fun hu => cl14 p8 hu p21)
    let p23 := fun hu => cl209 p22 hu
    let p24 := of_not_ne (fun hu => cl18 p7 p23 hu)
    let p25 := fun hu => cl225 p24 hu
    let p26 := of_not_ne (fun hu => cl158 p6 hu p25)
    let p27 := fun hu => cl290 hu p26
    let p28 := of_not_ne (fun hu => cl42 p5 p27 hu)
    let p29 := fun hu => cl364 hu a0
    let p30 := fun hu => cl439 hu
    let p31 := of_not_ne (fun hu => cl82 p29 hu p30)
    let p32 := fun hu => cl362 p31 hu
    let p33 := fun hu => cl436 hu
    let p34 := of_not_ne (fun hu => cl130 hu p32 p33)
    let p35 := fun hu => cl394 hu p34
    let p36 := fun hu => cl435 hu
    let p37 := of_not_ne (fun hu => cl110 p35 hu p36)
    let p38 := fun hu => cl380 hu p37
    let p39 := fun hu => cl387 hu p20
    let p40 := of_not_ne (fun hu => cl102 hu p38 p39)
    let p41 := fun hu => cl192 hu p20
    let p42 := of_not_ne (fun hu => cl6 p18 hu p41)
    let p43 := fun hu => cl194 p42 hu
    let p44 := fun hu => cl388 p40 hu
    let p45 := of_not_ne (fun hu => cl162 p44 p43 hu)
    let p46 := fun hu => cl270 hu p45
    let p47 := of_not_ne (fun hu => cl34 p17 hu p46)
    let p48 := fun hu => cl197 hu p47
    let p49 := fun hu => cl391 p4 hu
    let p50 := of_not_ne (fun hu => cl490 p40 p43 p48 p49 hu a1 p19)
    cl288 p28 p50
  have cl511 : col 29 = 0 → col 42 ≠ 2 → col 11 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl406 a0 hu
    let p1 := of_not_ne (fun hu => cl170 p0 hu a1)
    let p2 := fun hu => cl296 hu p1
    let p3 := fun hu => cl331 hu a0
    let p4 := of_not_ne (fun hu => cl62 p3 a3 hu)
    let p5 := fun hu => cl294 hu p4
    cl46 a2 p2 p5
  have cl512 : col 26 ≠ 2 → col 7 = 0 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl510 hu a0 a1 a2
    let p1 := fun hu => cl508 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => cl154 p0 hu p1)
    let p3 := fun hu => cl365 hu p2
    let p4 := fun hu => cl439 hu
    let p5 := of_not_ne (fun hu => cl82 hu p3 p4)
    let p6 := fun hu => cl361 p5 hu
    let p7 := fun hu => cl436 hu
    let p8 := of_not_ne (fun hu => cl130 p6 hu p7)
    let p9 := fun hu => cl395 hu p8
    let p10 := fun hu => cl435 hu
    let p11 := of_not_ne (fun hu => cl110 hu p9 p10)
    let p12 := fun hu => cl379 hu p11
    let p13 := fun hu => cl326 hu p2
    let p14 := fun hu => cl504 hu a2
    let p15 := of_not_ne (fun hu => cl58 hu p13 p14)
    let p16 := fun hu => cl319 p15 hu
    let p17 := of_not_ne (fun hu => cl106 p16 hu a0)
    let p18 := fun hu => cl392 p17 hu
    let p19 := fun hu => cl322 p15 hu
    let p20 := fun hu => cl265 a1 hu
    let p21 := fun hu => cl316 p15 hu
    let p22 := fun hu => cl259 a1 hu
    let p23 := fun hu => cl423 a2 hu
    let p24 := of_not_ne (fun hu => cl150 p22 hu p23)
    let p25 := fun hu => cl356 hu p24
    let p26 := of_not_ne (fun hu => cl78 p21 p25 hu)
    let p27 := fun hu => cl360 p26 hu
    let p28 := of_not_ne (fun hu => cl166 p20 hu p27)
    let p29 := fun hu => cl413 hu p28
    let p30 := of_not_ne (fun hu => cl126 p19 p29 hu)
    let p31 := fun hu => cl417 p30 hu
    let p32 := of_not_ne (fun hu => cl174 hu p18 p31)
    let p33 := fun hu => cl205 hu p32
    let p34 := fun hu => cl256 a1 hu
    let p35 := fun hu => cl411 p30 hu
    let p36 := of_not_ne (fun hu => cl138 p34 hu p35)
    let p37 := fun hu => cl200 hu p36
    let p38 := of_not_ne (fun hu => cl10 p33 p37 hu)
    let p39 := fun hu => cl204 p38 hu
    let p40 := fun hu => cl298 hu p32
    let p41 := fun hu => cl250 a1 hu
    let p42 := fun hu => cl348 hu a2
    let p43 := fun hu => cl378 hu a2
    let p44 := of_not_ne (fun hu => cl467 hu p42 p43)
    let p45 := fun hu => cl351 hu p44
    let p46 := of_not_ne (fun hu => cl74 p41 hu p45)
    let p47 := fun hu => cl329 hu p46
    let p48 := fun hu => cl511 hu p39 p40 p47
    let p49 := fun hu => cl405 hu a2
    let p50 := of_not_ne (fun hu => cl118 p48 hu p49)
    let p51 := fun hu => cl383 hu p50
    let p52 := of_not_ne (fun hu => cl102 p12 p51 hu)
    let p53 := fun hu => cl247 a1 hu
    let p54 := fun hu => cl198 p38 hu
    let p55 := of_not_ne (fun hu => cl34 p53 hu p54)
    let p56 := fun hu => cl269 p55 hu
    let p57 := fun hu => cl187 hu a1
    let p58 := of_not_ne (fun hu => cl507 p50 p56 p39 hu p57)
    cl387 p52 p58
  have cl513 : col 35 = 2 → col 25 ≠ 1 → col 4 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl387 hu a0
    let p1 := of_not_ne (fun hu => cl102 hu a1 p0)
    let p2 := fun hu => cl379 p1 hu
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl110 p2 hu p3)
    let p5 := fun hu => cl395 p4 hu
    let p6 := fun hu => cl436 hu
    let p7 := of_not_ne (fun hu => cl130 hu p5 p6)
    let p8 := fun hu => cl361 hu p7
    let p9 := fun hu => cl216 hu a0
    let p10 := of_not_ne (fun hu => cl14 a3 hu p9)
    let p11 := fun hu => cl209 p10 hu
    let p12 := of_not_ne (fun hu => cl18 hu p11 a2)
    let p13 := fun hu => cl220 p12 hu
    let p14 := fun hu => cl420 a0 hu
    let p15 := of_not_ne (fun hu => cl154 p13 hu p14)
    let p16 := fun hu => cl365 hu p15
    let p17 := fun hu => cl439 hu
    cl82 p8 p16 p17
  have cl514 : col 31 = 1 → col 19 ≠ 1 → col 41 ≠ 0 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := of_not_ne (fun hu => cl58 hu p0 a3)
    let p2 := fun hu => cl316 p1 hu
    let p3 := fun hu => cl413 a0 hu
    let p4 := of_not_ne (fun hu => cl166 a2 p3 hu)
    let p5 := fun hu => cl360 hu p4
    cl78 p2 a1 p5
  have cl515 : col 43 = 0 → col 31 ≠ 1 → col 4 ≠ 2 → col 15 ≠ 1 → col 34 ≠ 0 → col 8 ≠ 0 → col 3 ≠ 0 → col 1 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl205 hu a0
    let p1 := fun hu => cl415 hu a0
    let p2 := of_not_ne (fun hu => cl126 p1 a1 hu)
    let p3 := fun hu => cl411 p2 hu
    let p4 := of_not_ne (fun hu => cl138 a4 hu p3)
    let p5 := fun hu => cl200 hu p4
    let p6 := of_not_ne (fun hu => cl10 p0 p5 hu)
    let p7 := fun hu => cl204 p6 hu
    let p8 := fun hu => cl298 hu a0
    let p9 := fun hu => cl511 hu p7 p8 a3
    let p10 := of_not_ne (fun hu => cl118 p9 hu a8)
    let p11 := fun hu => cl198 p6 hu
    let p12 := of_not_ne (fun hu => cl34 a5 hu p11)
    let p13 := fun hu => cl269 p12 hu
    let p14 := of_not_ne (fun hu => cl507 p10 p13 p7 hu a7)
    let p15 := fun hu => cl383 hu p10
    cl513 p14 p15 a2 a6
  have cl516 : col 29 = 1 → col 42 ≠ 2 → col 2 ≠ 1 → col 4 ≠ 2 → col 8 ≠ 0 → col 3 ≠ 0 → col 1 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl383 hu a0
    let p1 := fun hu => cl513 hu p0 a3 a5
    let p2 := of_not_ne (fun hu => cl507 a0 hu a1 p1 a6)
    let p3 := fun hu => cl269 hu p2
    let p4 := fun hu => cl407 a0 hu
    let p5 := of_not_ne (fun hu => cl170 hu p4 a1)
    let p6 := fun hu => cl202 hu p5
    let p7 := of_not_ne (fun hu => cl10 p6 a2 hu)
    let p8 := fun hu => cl198 p7 hu
    cl34 a4 p3 p8
  have cl517 : col 42 ≠ 2 → col 2 ≠ 1 → col 10 ≠ 2 → col 4 ≠ 2 → col 15 ≠ 1 → col 30 ≠ 0 → col 8 ≠ 0 → col 3 ≠ 0 → col 1 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl516 hu a0 a1 a3 a6 a7 a8
    let p1 := of_not_ne (fun hu => cl118 hu p0 a9)
    let p2 := of_not_ne (fun hu => cl511 p1 a0 hu a4)
    let p3 := fun hu => cl280 hu p2
    let p4 := of_not_ne (fun hu => cl42 p3 hu a2)
    let p5 := fun hu => cl331 hu p1
    let p6 := of_not_ne (fun hu => cl62 p5 a4 hu)
    let p7 := fun hu => cl336 p6 hu
    let p8 := of_not_ne (fun hu => cl122 a5 hu p7)
    cl287 p4 p8
  have cl518 : col 7 = 0 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl253 a0 hu
    let p1 := fun hu => cl259 a0 hu
    let p2 := fun hu => cl423 a1 hu
    let p3 := of_not_ne (fun hu => cl150 p1 hu p2)
    let p4 := fun hu => cl356 hu p3
    let p5 := fun hu => cl265 a0 hu
    let p6 := fun hu => cl504 hu a1
    let p7 := fun hu => cl514 hu p4 p5 p6
    let p8 := of_not_ne (fun hu => cl512 hu a0 a1)
    let p9 := fun hu => cl219 hu p8
    let p10 := fun hu => cl250 a0 hu
    let p11 := fun hu => cl348 hu a1
    let p12 := fun hu => cl378 hu a1
    let p13 := of_not_ne (fun hu => cl467 hu p11 p12)
    let p14 := fun hu => cl351 hu p13
    let p15 := of_not_ne (fun hu => cl74 p10 hu p14)
    let p16 := fun hu => cl329 hu p15
    let p17 := fun hu => cl256 a0 hu
    let p18 := fun hu => cl247 a0 hu
    let p19 := fun hu => cl211 hu a0
    let p20 := fun hu => cl187 hu a0
    let p21 := fun hu => cl405 hu a1
    let p22 := fun hu => cl515 hu p7 p9 p16 p17 p18 p19 p20 p21
    let p23 := fun hu => cl393 p8 hu
    let p24 := of_not_ne (fun hu => cl174 p22 hu p23)
    let p25 := fun hu => cl299 hu p24
    let p26 := fun hu => cl206 hu p24
    let p27 := fun hu => cl285 hu p8
    let p28 := of_not_ne (fun hu => cl517 hu p26 p27 p9 p16 p0 p18 p19 p20 p21)
    let p29 := fun hu => cl297 hu p28
    let p30 := of_not_ne (fun hu => cl46 hu p25 p29)
    let p31 := fun hu => cl280 hu p30
    let p32 := of_not_ne (fun hu => cl42 p31 hu p27)
    let p33 := fun hu => cl287 p32 hu
    let p34 := fun hu => cl292 p30 hu
    let p35 := of_not_ne (fun hu => cl62 p34 p16 hu)
    let p36 := fun hu => cl336 p35 hu
    cl122 p0 p33 p36
  have cl519 : col 31 = 0 → col 19 ≠ 0 → col 41 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl322 hu a0
    let p1 := of_not_ne (fun hu => cl58 p0 hu a3)
    let p2 := fun hu => cl317 p1 hu
    let p3 := fun hu => cl412 a0 hu
    let p4 := of_not_ne (fun hu => cl166 p3 a2 hu)
    let p5 := fun hu => cl360 hu p4
    cl78 a1 p2 p5
  have cl520 : col 11 = 1 → col 10 ≠ 2 → col 15 ≠ 0 → col 30 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl281 hu a0
    let p1 := of_not_ne (fun hu => cl42 hu p0 a1)
    let p2 := fun hu => cl286 p1 hu
    let p3 := fun hu => cl293 a0 hu
    let p4 := of_not_ne (fun hu => cl62 a2 p3 hu)
    let p5 := fun hu => cl336 p4 hu
    cl122 p2 a3 p5
  have cl521 : col 43 = 1 → col 2 ≠ 2 → col 31 ≠ 0 → col 34 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl206 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a1)
    let p2 := fun hu => cl199 p1 hu
    let p3 := fun hu => cl416 hu a0
    let p4 := of_not_ne (fun hu => cl126 a2 p3 hu)
    let p5 := fun hu => cl411 p4 hu
    cl138 p2 a3 p5
  have cl522 : col 43 = 0 → col 35 ≠ 2 → col 11 ≠ 2 → col 15 ≠ 0 → col 39 ≠ 1 → col 30 ≠ 1 → col 3 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl298 hu a0
    let p1 := of_not_ne (fun hu => cl46 p0 hu a2)
    let p2 := of_not_ne (fun hu => cl520 p1 hu a3 a5)
    let p3 := fun hu => cl291 p2 hu
    let p4 := of_not_ne (fun hu => cl158 hu a4 p3)
    let p5 := fun hu => cl223 hu p4
    let p6 := fun hu => cl391 hu a0
    let p7 := fun hu => cl285 p2 hu
    let p8 := of_not_ne (fun hu => cl106 p6 hu p7)
    let p9 := fun hu => cl218 hu p8
    let p10 := of_not_ne (fun hu => cl18 p5 p9 hu)
    let p11 := fun hu => cl210 hu p10
    let p12 := of_not_ne (fun hu => cl14 hu a6 p11)
    let p13 := fun hu => cl214 p12 hu
    let p14 := fun hu => cl320 hu p8
    let p15 := of_not_ne (fun hu => cl58 hu p14 a7)
    let p16 := fun hu => cl325 p15 hu
    let p17 := fun hu => cl222 p10 hu
    let p18 := of_not_ne (fun hu => cl154 p16 hu p17)
    let p19 := fun hu => cl419 hu p18
    cl142 p13 p19 a1
  have cl523 : col 4 = 2 → col 38 ≠ 0 → col 35 ≠ 2 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl210 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu a3 p0)
    let p2 := fun hu => cl214 p1 hu
    let p3 := fun hu => cl222 a0 hu
    let p4 := of_not_ne (fun hu => cl154 a1 hu p3)
    let p5 := fun hu => cl419 hu p4
    cl142 p2 p5 a2
  have cl524 : col 35 ≠ 2 → col 43 ≠ 1 → col 11 ≠ 2 → col 31 ≠ 0 → col 15 ≠ 0 → col 39 ≠ 1 → col 30 ≠ 1 → col 3 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl522 hu a0 a2 a4 a5 a6 a7 a8
    let p1 := of_not_ne (fun hu => cl174 p0 a1 hu)
    let p2 := fun hu => cl417 hu p1
    let p3 := of_not_ne (fun hu => cl126 a3 hu p2)
    let p4 := fun hu => cl323 hu p3
    let p5 := of_not_ne (fun hu => cl58 hu p4 a8)
    let p6 := fun hu => cl319 p5 hu
    let p7 := fun hu => cl393 hu p1
    let p8 := of_not_ne (fun hu => cl106 p6 hu p7)
    let p9 := fun hu => cl284 hu p8
    let p10 := fun hu => cl218 hu p8
    let p11 := fun hu => cl325 p5 hu
    let p12 := fun hu => cl523 hu p11 a0 a7
    let p13 := of_not_ne (fun hu => cl18 hu p10 p12)
    let p14 := fun hu => cl223 p13 hu
    let p15 := of_not_ne (fun hu => cl158 p14 a5 hu)
    let p16 := fun hu => cl291 hu p15
    let p17 := of_not_ne (fun hu => cl42 hu p9 p16)
    let p18 := fun hu => cl520 hu p16 a4 a6
    let p19 := of_not_ne (fun hu => cl46 hu p18 a2)
    cl280 p17 p19
  have cl525 : col 42 = 2 → col 31 ≠ 0 → col 15 ≠ 0 → col 39 ≠ 1 → col 34 ≠ 1 → col 30 ≠ 1 → col 3 ≠ 1 → col 1 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl204 hu a0
    let p1 := fun hu => cl521 hu p0 a1 a4
    let p2 := fun hu => cl297 hu a0
    let p3 := of_not_ne (fun hu => cl524 hu p1 p2 a1 a2 a3 a5 a6 a8)
    let p4 := fun hu => cl192 hu p3
    let p5 := of_not_ne (fun hu => cl6 hu a7 p4)
    let p6 := fun hu => cl193 p5 hu
    let p7 := fun hu => cl426 hu a0
    let p8 := of_not_ne (fun hu => cl162 p6 hu p7)
    let p9 := fun hu => cl145 hu p3
    let p10 := of_not_ne (fun hu => cl493 p8 p9 hu p4)
    let p11 := fun hu => cl379 p10 hu
    let p12 := fun hu => cl435 hu
    let p13 := of_not_ne (fun hu => cl110 p11 hu p12)
    let p14 := fun hu => cl395 p13 hu
    let p15 := fun hu => cl436 hu
    let p16 := of_not_ne (fun hu => cl130 hu p14 p15)
    let p17 := fun hu => cl361 hu p16
    let p18 := fun hu => cl439 hu
    let p19 := of_not_ne (fun hu => cl82 p17 hu p18)
    let p20 := fun hu => cl365 p19 hu
    let p21 := fun hu => cl420 p3 hu
    let p22 := of_not_ne (fun hu => cl154 hu p20 p21)
    let p23 := fun hu => cl325 hu p22
    let p24 := of_not_ne (fun hu => cl58 p23 hu a8)
    let p25 := fun hu => cl323 p24 hu
    let p26 := of_not_ne (fun hu => cl126 a1 p25 hu)
    let p27 := fun hu => cl417 p26 hu
    let p28 := of_not_ne (fun hu => cl174 hu p1 p27)
    let p29 := fun hu => cl298 hu p28
    let p30 := of_not_ne (fun hu => cl46 p29 hu p2)
    let p31 := fun hu => cl391 hu p28
    let p32 := fun hu => cl320 p24 hu
    let p33 := of_not_ne (fun hu => cl106 p31 p32 hu)
    let p34 := fun hu => cl285 hu p33
    cl520 p30 p34 a2 a5
  have cl526 : col 11 = 1 → col 43 ≠ 2 → col 26 ≠ 1 → col 15 ≠ 0 → col 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl299 a0 hu
    let p1 := of_not_ne (fun hu => cl174 hu p0 a1)
    let p2 := fun hu => cl391 hu p1
    let p3 := of_not_ne (fun hu => cl520 a0 hu a3 a4)
    let p4 := fun hu => cl285 p3 hu
    cl106 p2 a2 p4
  have cl527 : col 29 = 0 → col 2 ≠ 0 → col 38 ≠ 1 → col 42 ≠ 2 → col 8 ≠ 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl406 a0 hu
    let p1 := of_not_ne (fun hu => cl170 p0 hu a3)
    let p2 := fun hu => cl203 hu p1
    let p3 := of_not_ne (fun hu => cl10 a1 p2 hu)
    let p4 := fun hu => cl198 p3 hu
    let p5 := of_not_ne (fun hu => cl34 hu a4 p4)
    let p6 := fun hu => cl268 p5 hu
    let p7 := fun hu => cl425 hu p1
    let p8 := of_not_ne (fun hu => cl162 p6 p7 hu)
    let p9 := fun hu => cl195 hu p8
    let p10 := of_not_ne (fun hu => cl6 hu a5 p9)
    let p11 := fun hu => cl190 p10 hu
    let p12 := fun hu => cl382 hu a0
    let p13 := fun hu => cl390 hu p8
    let p14 := of_not_ne (fun hu => cl102 p12 hu p13)
    let p15 := fun hu => cl386 p14 hu
    let p16 := of_not_ne (fun hu => cl142 p11 p15 hu)
    let p17 := fun hu => cl420 p16 hu
    let p18 := of_not_ne (fun hu => cl154 hu a2 p17)
    let p19 := fun hu => cl364 hu p18
    let p20 := fun hu => cl380 p14 hu
    let p21 := fun hu => cl435 hu
    let p22 := of_not_ne (fun hu => cl110 hu p20 p21)
    let p23 := fun hu => cl394 p22 hu
    let p24 := fun hu => cl436 hu
    let p25 := of_not_ne (fun hu => cl130 p23 hu p24)
    let p26 := fun hu => cl362 hu p25
    let p27 := fun hu => cl439 hu
    cl82 p19 p26 p27
  have cl528 : col 14 = 1 → col 42 ≠ 2 → col 31 ≠ 0 → col 15 ≠ 0 → col 34 ≠ 1 → col 30 ≠ 1 → col 8 ≠ 1 → col 1 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl323 a0 hu
    let p1 := of_not_ne (fun hu => cl126 a2 p0 hu)
    let p2 := fun hu => cl411 p1 hu
    let p3 := of_not_ne (fun hu => cl138 hu a4 p2)
    let p4 := fun hu => cl199 hu p3
    let p5 := fun hu => cl326 a0 hu
    let p6 := fun hu => cl527 hu p4 p5 a1 a6 a7
    let p7 := of_not_ne (fun hu => cl118 p6 hu a8)
    let p8 := fun hu => cl407 p7 hu
    let p9 := of_not_ne (fun hu => cl170 hu p8 a1)
    let p10 := fun hu => cl295 hu p9
    let p11 := fun hu => cl417 p1 hu
    let p12 := fun hu => cl320 a0 hu
    let p13 := fun hu => cl526 hu p11 p12 a3 a5
    let p14 := fun hu => cl332 hu p7
    let p15 := of_not_ne (fun hu => cl62 a3 p14 hu)
    let p16 := fun hu => cl294 hu p15
    cl46 p10 p13 p16
  have cl529 : col 29 = 1 → col 35 ≠ 2 → col 42 ≠ 2 → col 31 ≠ 0 → col 15 ≠ 0 → col 39 ≠ 1 → col 30 ≠ 1 → col 3 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl407 a0 hu
    let p1 := of_not_ne (fun hu => cl170 hu p0 a2)
    let p2 := fun hu => cl295 hu p1
    let p3 := fun hu => cl332 hu a0
    let p4 := of_not_ne (fun hu => cl62 a4 p3 hu)
    let p5 := fun hu => cl294 hu p4
    let p6 := of_not_ne (fun hu => cl46 p2 hu p5)
    let p7 := of_not_ne (fun hu => cl524 a1 hu p5 a3 a4 a5 a6 a7 a8)
    cl299 p6 p7
  have cl530 : col 38 ≠ 1 → col 7 = 1 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl260 a1 hu
    let p1 := fun hu => cl423 a2 hu
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := fun hu => cl355 hu p2
    let p4 := fun hu => cl266 a1 hu
    let p5 := fun hu => cl504 hu a2
    let p6 := fun hu => cl519 hu p3 p4 p5
    let p7 := fun hu => cl251 a1 hu
    let p8 := fun hu => cl348 hu a2
    let p9 := fun hu => cl378 hu a2
    let p10 := of_not_ne (fun hu => cl467 hu p8 p9)
    let p11 := fun hu => cl351 hu p10
    let p12 := of_not_ne (fun hu => cl74 hu p7 p11)
    let p13 := fun hu => cl328 hu p12
    let p14 := fun hu => cl263 a1 hu
    let p15 := fun hu => cl257 a1 hu
    let p16 := fun hu => cl254 a1 hu
    let p17 := fun hu => cl212 hu a1
    let p18 := fun hu => cl188 hu a1
    let p19 := fun hu => cl525 hu p6 p13 p14 p15 p16 p17 p18 p5
    let p20 := fun hu => cl248 a1 hu
    let p21 := fun hu => cl405 hu a2
    let p22 := fun hu => cl528 hu p19 p6 p13 p15 p16 p20 p18 p21
    let p23 := of_not_ne (fun hu => cl58 hu p22 p5)
    let p24 := fun hu => cl325 p23 hu
    let p25 := of_not_ne (fun hu => cl154 p24 a0 hu)
    let p26 := fun hu => cl420 hu p25
    let p27 := fun hu => cl529 hu p26 p19 p6 p13 p14 p16 p17 p5
    let p28 := of_not_ne (fun hu => cl118 hu p27 p21)
    let p29 := of_not_ne (fun hu => cl527 p28 hu a0 p19 p20 p18)
    let p30 := fun hu => cl12 p29 hu
    let p31 := fun hu => cl521 hu p30 p6 p15
    let p32 := of_not_ne (fun hu => cl524 p26 p31 hu p6 p13 p14 p16 p17 p5)
    let p33 := fun hu => cl205 p29 hu
    let p34 := of_not_ne (fun hu => cl174 p33 p31 hu)
    cl300 p32 p34
  have cl531 : col 2 ≠ 2 → col 43 ≠ 2 → col 2 ≠ 1 → col 31 ≠ 0 → col 34 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl10 hu a2 a0)
    let p1 := fun hu => cl205 p0 hu
    let p2 := fun hu => cl521 hu a0 a3 a4
    cl174 p1 p2 a1
  have cl532 : col 11 = 2 → col 42 = 1 → col 35 ≠ 1 → col 4 ≠ 1 → col 26 ≠ 0 → col 31 ≠ 0 → col 39 ≠ 1 → col 34 ≠ 1 → col 8 ≠ 1 → col 3 ≠ 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl300 a0 hu
    let p1 := fun hu => cl203 hu a1
    let p2 := of_not_ne (fun hu => cl531 hu p0 p1 a5 a7)
    let p3 := fun hu => cl198 p2 hu
    let p4 := of_not_ne (fun hu => cl34 hu a8 p3)
    let p5 := fun hu => cl268 p4 hu
    let p6 := fun hu => cl425 hu a1
    let p7 := of_not_ne (fun hu => cl162 p5 p6 hu)
    let p8 := fun hu => cl195 hu p7
    let p9 := of_not_ne (fun hu => cl6 hu a10 p8)
    let p10 := fun hu => cl190 p9 hu
    let p11 := of_not_ne (fun hu => cl142 p10 a2 hu)
    let p12 := fun hu => cl216 hu p11
    let p13 := of_not_ne (fun hu => cl14 hu a9 p12)
    let p14 := fun hu => cl208 p13 hu
    let p15 := of_not_ne (fun hu => cl18 p14 a3 hu)
    let p16 := fun hu => cl225 p15 hu
    let p17 := of_not_ne (fun hu => cl158 hu a6 p16)
    let p18 := fun hu => cl289 hu p17
    let p19 := fun hu => cl219 p15 hu
    let p20 := of_not_ne (fun hu => cl106 a4 hu p19)
    let p21 := fun hu => cl284 hu p20
    let p22 := fun hu => cl282 hu a0
    cl42 p18 p21 p22
  have cl533 : col 43 ≠ 2 → col 43 ≠ 0 → col 40 ≠ 1 → col 2 ≠ 1 → col 35 ≠ 1 → col 4 ≠ 1 → col 26 ≠ 0 → col 31 ≠ 0 → col 34 ≠ 1 → col 8 ≠ 1 → col 3 ≠ 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := of_not_ne (fun hu => cl174 a1 hu a0)
    let p1 := of_not_ne (fun hu => cl521 p0 hu a7 a8)
    let p2 := fun hu => cl198 p1 hu
    let p3 := of_not_ne (fun hu => cl34 hu a9 p2)
    let p4 := fun hu => cl268 p3 hu
    let p5 := of_not_ne (fun hu => cl162 p4 a2 hu)
    let p6 := fun hu => cl195 hu p5
    let p7 := of_not_ne (fun hu => cl6 hu a11 p6)
    let p8 := fun hu => cl392 hu p0
    let p9 := of_not_ne (fun hu => cl106 a6 p8 hu)
    let p10 := fun hu => cl219 hu p9
    let p11 := of_not_ne (fun hu => cl18 hu a5 p10)
    let p12 := fun hu => cl208 hu p11
    let p13 := of_not_ne (fun hu => cl14 p12 a10 hu)
    let p14 := fun hu => cl216 p13 hu
    let p15 := of_not_ne (fun hu => cl142 hu a4 p14)
    cl190 p7 p15
  have cl534 : col 42 = 1 → col 35 ≠ 1 → col 4 ≠ 1 → col 26 ≠ 0 → col 31 ≠ 0 → col 15 ≠ 0 → col 39 ≠ 1 → col 34 ≠ 1 → col 30 ≠ 1 → col 8 ≠ 1 → col 3 ≠ 1 → col 1 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => cl296 hu a0
    let p1 := fun hu => cl532 hu a0 a1 a2 a3 a4 a6 a7 a9 a10 a11
    let p2 := of_not_ne (fun hu => cl46 hu p0 p1)
    let p3 := fun hu => cl298 p2 hu
    let p4 := fun hu => cl425 hu a0
    let p5 := fun hu => cl203 hu a0
    let p6 := of_not_ne (fun hu => cl533 hu p3 p4 p5 a1 a2 a3 a4 a7 a9 a10 a11)
    let p7 := fun hu => cl177 hu p6
    let p8 := of_not_ne (fun hu => cl524 hu p7 p1 a4 a5 a6 a8 a10 a12)
    let p9 := fun hu => cl192 hu p8
    let p10 := of_not_ne (fun hu => cl6 hu a11 p9)
    let p11 := fun hu => cl193 p10 hu
    let p12 := fun hu => cl207 hu p6
    let p13 := of_not_ne (fun hu => cl10 hu p5 p12)
    let p14 := fun hu => cl196 p13 hu
    let p15 := of_not_ne (fun hu => cl34 p14 a9 hu)
    let p16 := fun hu => cl270 p15 hu
    cl162 p11 p4 p16
  have cl535 : col 7 = 1 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl530 hu a0 a1)
    let p1 := fun hu => cl365 hu p0
    let p2 := fun hu => cl439 hu
    let p3 := of_not_ne (fun hu => cl82 hu p1 p2)
    let p4 := fun hu => cl361 p3 hu
    let p5 := fun hu => cl436 hu
    let p6 := of_not_ne (fun hu => cl130 p4 hu p5)
    let p7 := fun hu => cl395 hu p6
    let p8 := fun hu => cl435 hu
    let p9 := of_not_ne (fun hu => cl110 hu p7 p8)
    let p10 := fun hu => cl379 hu p9
    let p11 := fun hu => cl419 hu p0
    let p12 := fun hu => cl221 hu p0
    let p13 := fun hu => cl326 hu p0
    let p14 := fun hu => cl504 hu a1
    let p15 := of_not_ne (fun hu => cl58 hu p13 p14)
    let p16 := fun hu => cl319 p15 hu
    let p17 := fun hu => cl260 a0 hu
    let p18 := fun hu => cl423 a1 hu
    let p19 := of_not_ne (fun hu => cl150 hu p17 p18)
    let p20 := fun hu => cl355 hu p19
    let p21 := fun hu => cl266 a0 hu
    let p22 := fun hu => cl519 hu p20 p21 p14
    let p23 := fun hu => cl251 a0 hu
    let p24 := fun hu => cl348 hu a1
    let p25 := fun hu => cl378 hu a1
    let p26 := of_not_ne (fun hu => cl467 hu p24 p25)
    let p27 := fun hu => cl351 hu p26
    let p28 := of_not_ne (fun hu => cl74 hu p23 p27)
    let p29 := fun hu => cl328 hu p28
    let p30 := fun hu => cl263 a0 hu
    let p31 := fun hu => cl257 a0 hu
    let p32 := fun hu => cl254 a0 hu
    let p33 := fun hu => cl248 a0 hu
    let p34 := fun hu => cl212 hu a0
    let p35 := fun hu => cl188 hu a0
    let p36 := fun hu => cl534 hu p11 p12 p16 p22 p29 p30 p31 p32 p33 p34 p35 p14
    let p37 := fun hu => cl525 hu p22 p29 p30 p31 p32 p34 p35 p14
    let p38 := of_not_ne (fun hu => cl170 hu p36 p37)
    let p39 := fun hu => cl406 hu p38
    let p40 := fun hu => cl405 hu a1
    let p41 := of_not_ne (fun hu => cl118 p39 hu p40)
    let p42 := fun hu => cl383 hu p41
    let p43 := of_not_ne (fun hu => cl102 p10 p42 hu)
    let p44 := of_not_ne (fun hu => cl529 p41 hu p37 p22 p29 p30 p32 p34 p14)
    cl387 p43 p44
  have cl536 : col 25 ≠ 0 → col 35 = 2 → col 40 ≠ 0 → col 42 ≠ 1 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl387 hu a1
    let p1 := of_not_ne (fun hu => cl102 a0 hu p0)
    let p2 := fun hu => cl383 p1 hu
    let p3 := fun hu => cl405 hu a4
    let p4 := of_not_ne (fun hu => cl118 hu p2 p3)
    let p5 := fun hu => cl145 hu a1
    let p6 := fun hu => cl192 hu a1
    let p7 := fun hu => cl493 hu p5 a0 p6
    let p8 := of_not_ne (fun hu => cl162 a2 p7 hu)
    let p9 := fun hu => cl426 p8 hu
    let p10 := of_not_ne (fun hu => cl170 hu a3 p9)
    cl406 p4 p10
  have cl538 : col 26 = 2 → col 10 ≠ 1 → col 4 ≠ 0 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl285 hu a0
    let p1 := of_not_ne (fun hu => cl42 hu a1 p0)
    let p2 := fun hu => cl289 p1 hu
    let p3 := fun hu => cl219 hu a0
    let p4 := of_not_ne (fun hu => cl18 a2 hu p3)
    let p5 := fun hu => cl224 p4 hu
    cl158 p2 p5 a3
  have cl540 : col 10 = 1 → col 11 ≠ 0 → col 15 ≠ 1 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl287 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu p0 a3)
    let p2 := fun hu => cl334 hu p1
    let p3 := fun hu => cl281 a0 hu
    let p4 := of_not_ne (fun hu => cl46 a1 p3 hu)
    let p5 := fun hu => cl294 p4 hu
    cl62 p2 a2 p5
  have cl541 : col 11 ≠ 0 → col 43 ≠ 2 → col 26 ≠ 1 → col 15 ≠ 1 → col 4 ≠ 0 → col 7 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl255 a5 hu
    let p1 := fun hu => cl540 hu a0 a3 p0
    let p2 := fun hu => cl264 a5 hu
    let p3 := fun hu => cl538 hu p1 a4 p2
    let p4 := of_not_ne (fun hu => cl106 hu a2 p3)
    let p5 := fun hu => cl391 p4 hu
    let p6 := of_not_ne (fun hu => cl174 p5 hu a1)
    let p7 := fun hu => cl299 hu p6
    let p8 := fun hu => cl283 hu p4
    let p9 := of_not_ne (fun hu => cl42 p8 p1 hu)
    let p10 := fun hu => cl282 p9 hu
    cl46 a0 p7 p10
  have cl542 : col 35 = 2 → col 40 ≠ 0 → col 4 ≠ 0 → col 42 ≠ 1 → col 34 ≠ 1 → col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl536 hu a0 a1 a3 a6)
    let p1 := fun hu => cl379 p0 hu
    let p2 := fun hu => cl435 hu
    let p3 := of_not_ne (fun hu => cl110 p1 hu p2)
    let p4 := fun hu => cl395 p3 hu
    let p5 := fun hu => cl436 hu
    let p6 := of_not_ne (fun hu => cl130 hu p4 p5)
    let p7 := fun hu => cl361 hu p6
    let p8 := fun hu => cl439 hu
    let p9 := of_not_ne (fun hu => cl82 p7 hu p8)
    let p10 := fun hu => cl365 p9 hu
    let p11 := fun hu => cl420 a0 hu
    let p12 := of_not_ne (fun hu => cl154 hu p10 p11)
    let p13 := fun hu => cl325 hu p12
    let p14 := fun hu => cl504 hu a6
    let p15 := of_not_ne (fun hu => cl58 p13 hu p14)
    let p16 := fun hu => cl323 p15 hu
    let p17 := of_not_ne (fun hu => cl126 a5 p16 hu)
    let p18 := fun hu => cl417 p17 hu
    let p19 := fun hu => cl320 p15 hu
    let p20 := fun hu => cl382 p0 hu
    let p21 := fun hu => cl405 hu a6
    let p22 := of_not_ne (fun hu => cl118 p20 hu p21)
    let p23 := fun hu => cl332 hu p22
    let p24 := fun hu => cl518 hu a6
    let p25 := fun hu => cl535 hu a6
    let p26 := of_not_ne (fun hu => cl30 p24 p25 hu)
    let p27 := of_not_ne (fun hu => cl541 hu p18 p19 p23 a2 p26)
    let p28 := fun hu => cl298 p27 hu
    let p29 := of_not_ne (fun hu => cl174 p28 hu p18)
    let p30 := fun hu => cl295 p27 hu
    let p31 := of_not_ne (fun hu => cl170 p30 a3 hu)
    let p32 := fun hu => cl204 hu p31
    cl521 p29 p32 a5 a4
  have cl543 : col 43 = 2 → col 35 ≠ 2 → col 4 ≠ 0 → col 3 ≠ 1 → col 31 ≠ 0 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl417 hu a0
    let p1 := of_not_ne (fun hu => cl126 a4 hu p0)
    let p2 := fun hu => cl323 hu p1
    let p3 := of_not_ne (fun hu => cl58 hu p2 a5)
    let p4 := fun hu => cl325 p3 hu
    let p5 := fun hu => cl523 hu p4 a1 a3
    let p6 := of_not_ne (fun hu => cl18 a2 hu p5)
    let p7 := fun hu => cl319 p3 hu
    let p8 := fun hu => cl393 hu a0
    let p9 := of_not_ne (fun hu => cl106 p7 hu p8)
    cl218 p6 p9
  have cl544 : col 26 = 1 → col 35 ≠ 2 → col 4 ≠ 0 → col 3 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl218 hu a0
    let p1 := of_not_ne (fun hu => cl18 a2 p0 hu)
    let p2 := fun hu => cl320 hu a0
    let p3 := of_not_ne (fun hu => cl58 hu p2 a4)
    let p4 := fun hu => cl325 p3 hu
    cl523 p1 p4 a1 a3
  have cl545 : col 42 = 2 → col 26 ≠ 1 → col 43 ≠ 2 → col 4 ≠ 0 → col 34 ≠ 1 → col 31 ≠ 0 → col 7 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl204 hu a0
    let p1 := fun hu => cl521 hu p0 a5 a4
    let p2 := of_not_ne (fun hu => cl174 hu p1 a2)
    let p3 := fun hu => cl298 hu p2
    let p4 := fun hu => cl297 hu a0
    let p5 := of_not_ne (fun hu => cl46 p3 hu p4)
    let p6 := of_not_ne (fun hu => cl541 p3 a2 a1 hu a3 a6)
    cl293 p5 p6
  have cl546 : col 35 ≠ 2 → col 3 ≠ 1 → col 42 ≠ 1 → col 34 ≠ 1 → col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl518 hu a5
    let p1 := fun hu => cl535 hu a5
    let p2 := of_not_ne (fun hu => cl30 p0 p1 hu)
    let p3 := fun hu => cl213 hu p2
    let p4 := of_not_ne (fun hu => cl14 hu a1 p3)
    let p5 := fun hu => cl208 p4 hu
    let p6 := fun hu => cl504 hu a5
    let p7 := fun hu => cl544 hu a0 p5 a1 p6
    let p8 := fun hu => cl543 hu a0 p5 a1 a4 p6
    let p9 := fun hu => cl545 hu p7 p8 p5 a3 a4 p2
    let p10 := of_not_ne (fun hu => cl170 hu a2 p9)
    let p11 := fun hu => cl295 hu p10
    let p12 := of_not_ne (fun hu => cl541 p11 p8 p7 hu p5 p2)
    let p13 := fun hu => cl406 hu p10
    let p14 := fun hu => cl405 hu a5
    let p15 := of_not_ne (fun hu => cl118 p13 hu p14)
    cl332 p12 p15
  have cl547 : col 40 = 0 → col 42 ≠ 1 → col 2 ≠ 0 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl268 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 hu a3)
    let p2 := fun hu => cl197 hu p1
    let p3 := fun hu => cl424 a0 hu
    let p4 := of_not_ne (fun hu => cl170 p3 a1 hu)
    let p5 := fun hu => cl204 hu p4
    cl10 a2 p2 p5
  have cl548 : col 35 ≠ 2 → col 42 ≠ 1 → col 34 ≠ 1 → col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl546 a0 hu a1 a2 a3 a4)
    let p1 := fun hu => cl215 p0 hu
    let p2 := of_not_ne (fun hu => cl142 hu p1 a0)
    let p3 := fun hu => cl385 hu p2
    let p4 := fun hu => cl518 hu a4
    let p5 := fun hu => cl535 hu a4
    let p6 := of_not_ne (fun hu => cl30 p4 p5 hu)
    let p7 := fun hu => cl189 hu p6
    let p8 := fun hu => cl493 hu p1 p3 p7
    let p9 := fun hu => cl258 p6 hu
    let p10 := of_not_ne (fun hu => cl138 hu a2 p9)
    let p11 := fun hu => cl199 hu p10
    let p12 := fun hu => cl249 p6 hu
    let p13 := fun hu => cl547 hu a1 p11 p12
    let p14 := of_not_ne (fun hu => cl162 p13 p8 hu)
    let p15 := fun hu => cl426 p14 hu
    let p16 := fun hu => cl190 hu p2
    let p17 := fun hu => cl507 hu p8 p15 a0 p16
    let p18 := fun hu => cl405 hu a4
    let p19 := of_not_ne (fun hu => cl118 hu p17 p18)
    let p20 := of_not_ne (fun hu => cl170 hu a1 p15)
    cl406 p19 p20
  have cl549 : col 35 = 2 → col 40 ≠ 0 → col 36 = 2 → col 42 ≠ 1 → col 34 ≠ 1 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl536 hu a0 a1 a3 a2)
    let p1 := fun hu => cl103 p0 hu
    let p2 := of_not_ne (fun hu => cl542 a0 a1 hu a3 a4 a5 a2)
    let p3 := fun hu => cl20 p2 hu
    let p4 := fun hu => cl208 hu p2
    cl513 a0 p1 p3 p4
  have cl550 : col 42 ≠ 1 → col 34 ≠ 1 → col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl548 hu a0 a1 a2 a3)
    let p1 := of_not_ne (fun hu => cl549 p0 hu a3 a0 a1 a2)
    let p2 := fun hu => cl518 hu a3
    let p3 := fun hu => cl535 hu a3
    let p4 := of_not_ne (fun hu => cl30 p2 p3 hu)
    let p5 := fun hu => cl249 p4 hu
    let p6 := of_not_ne (fun hu => cl547 p1 a0 hu p5)
    let p7 := fun hu => cl258 p4 hu
    let p8 := of_not_ne (fun hu => cl138 hu a1 p7)
    cl199 p6 p8
  have cl551 : col 10 = 0 → col 29 = 0 → col 42 ≠ 2 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := of_not_ne (fun hu => cl511 a1 a2 p0 hu)
    let p2 := fun hu => cl286 a0 hu
    let p3 := of_not_ne (fun hu => cl122 p2 hu a3)
    cl335 p1 p3
  have cl552 : col 10 = 2 → col 26 ≠ 0 → col 43 ≠ 2 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl282 a0 hu
    let p1 := of_not_ne (fun hu => cl46 hu a3 p0)
    let p2 := fun hu => cl298 p1 hu
    let p3 := fun hu => cl285 a0 hu
    let p4 := of_not_ne (fun hu => cl106 a1 hu p3)
    let p5 := fun hu => cl392 p4 hu
    cl174 p2 p5 a2
  have cl553 : col 38 = 1 → col 10 ≠ 0 → col 43 ≠ 2 → col 11 ≠ 1 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl326 hu a0
    let p1 := fun hu => cl504 hu a4
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl319 p2 hu
    let p4 := fun hu => cl552 hu p3 a2 a3
    let p5 := of_not_ne (fun hu => cl42 a1 hu p4)
    let p6 := fun hu => cl290 p5 hu
    let p7 := fun hu => cl518 hu a4
    let p8 := fun hu => cl535 hu a4
    let p9 := of_not_ne (fun hu => cl30 p7 p8 hu)
    let p10 := fun hu => cl264 p9 hu
    let p11 := of_not_ne (fun hu => cl158 hu p6 p10)
    let p12 := fun hu => cl223 hu p11
    let p13 := fun hu => cl221 hu a0
    let p14 := fun hu => cl284 p5 hu
    let p15 := of_not_ne (fun hu => cl106 p3 p14 hu)
    let p16 := fun hu => cl219 hu p15
    cl18 p12 p13 p16
  have cl554 : col 35 = 1 → col 25 ≠ 0 → col 40 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl191 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu p0 a3)
    let p2 := fun hu => cl193 p1 hu
    let p3 := fun hu => cl386 hu a0
    let p4 := of_not_ne (fun hu => cl102 a1 p3 hu)
    let p5 := fun hu => cl390 p4 hu
    cl162 p2 a2 p5
  have cl555 : col 35 = 0 → col 4 ≠ 0 → col 38 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl214 hu a0
    let p1 := of_not_ne (fun hu => cl14 p0 hu a3)
    let p2 := fun hu => cl209 p1 hu
    let p3 := fun hu => cl418 a0 hu
    let p4 := of_not_ne (fun hu => cl154 p3 a2 hu)
    let p5 := fun hu => cl222 hu p4
    cl18 a1 p2 p5
  have cl556 : col 35 = 2 → col 38 ≠ 1 → col 25 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl387 hu a0
    let p1 := of_not_ne (fun hu => cl102 a2 hu p0)
    let p2 := fun hu => cl380 p1 hu
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl110 hu p2 p3)
    let p5 := fun hu => cl394 p4 hu
    let p6 := fun hu => cl420 a0 hu
    let p7 := of_not_ne (fun hu => cl154 hu a1 p6)
    let p8 := fun hu => cl364 hu p7
    let p9 := fun hu => cl439 hu
    let p10 := of_not_ne (fun hu => cl82 p8 hu p9)
    let p11 := fun hu => cl362 p10 hu
    let p12 := fun hu => cl436 hu
    cl130 p5 p11 p12
  have cl557 : col 34 ≠ 1 → col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl550 hu a0 a1 a2)
    let p1 := fun hu => cl407 hu p0
    let p2 := fun hu => cl405 hu a2
    let p3 := of_not_ne (fun hu => cl118 hu p1 p2)
    let p4 := fun hu => cl173 p0 hu
    let p5 := fun hu => cl518 hu a2
    let p6 := fun hu => cl535 hu a2
    let p7 := of_not_ne (fun hu => cl30 p5 p6 hu)
    let p8 := fun hu => cl255 p7 hu
    let p9 := fun hu => cl551 hu p3 p4 p8
    let p10 := fun hu => cl382 hu p3
    let p11 := fun hu => cl425 hu p0
    let p12 := fun hu => cl189 hu p7
    let p13 := fun hu => cl554 hu p10 p11 p12
    let p14 := fun hu => cl258 p7 hu
    let p15 := of_not_ne (fun hu => cl138 hu a0 p14)
    let p16 := fun hu => cl199 hu p15
    let p17 := fun hu => cl203 hu p0
    let p18 := of_not_ne (fun hu => cl10 p16 p17 hu)
    let p19 := fun hu => cl207 p18 hu
    let p20 := fun hu => cl296 hu p0
    let p21 := fun hu => cl553 hu p9 p19 p20 a2
    let p22 := fun hu => cl556 hu p21 p10
    let p23 := of_not_ne (fun hu => cl142 hu p13 p22)
    let p24 := fun hu => cl213 hu p7
    let p25 := of_not_ne (fun hu => cl555 p23 hu p21 p24)
    let p26 := fun hu => cl217 p25 hu
    let p27 := fun hu => cl552 hu p26 p19 p20
    let p28 := of_not_ne (fun hu => cl42 p9 hu p27)
    let p29 := fun hu => cl223 p25 hu
    let p30 := fun hu => cl264 p7 hu
    let p31 := of_not_ne (fun hu => cl158 p29 hu p30)
    cl290 p28 p31
  have cl558 : col 11 ≠ 1 → col 10 ≠ 0 → col 35 = 0 → col 43 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl553 hu a1 a3 a0 a4
    let p1 := fun hu => cl518 hu a4
    let p2 := fun hu => cl535 hu a4
    let p3 := of_not_ne (fun hu => cl30 p1 p2 hu)
    let p4 := fun hu => cl213 hu p3
    let p5 := of_not_ne (fun hu => cl555 a2 hu p0 p4)
    let p6 := fun hu => cl217 p5 hu
    let p7 := fun hu => cl552 hu p6 a3 a0
    let p8 := of_not_ne (fun hu => cl42 a1 hu p7)
    let p9 := fun hu => cl223 p5 hu
    let p10 := fun hu => cl264 p3 hu
    let p11 := of_not_ne (fun hu => cl158 p9 hu p10)
    cl290 p8 p11
  have cl559 : col 11 = 1 → col 40 ≠ 1 → col 1 ≠ 0 → col 35 ≠ 2 → col 43 ≠ 2 → col 2 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl299 a0 hu
    let p1 := of_not_ne (fun hu => cl174 hu p0 a4)
    let p2 := fun hu => cl205 hu p1
    let p3 := of_not_ne (fun hu => cl10 p2 a5 hu)
    let p4 := fun hu => cl204 p3 hu
    let p5 := fun hu => cl47 hu a0
    let p6 := fun hu => cl293 a0 hu
    let p7 := fun hu => cl511 hu p4 p5 p6
    let p8 := fun hu => cl507 hu a1 p4 a3 a2
    cl118 p7 p8 a6
  have cl560 : col 35 ≠ 1 → col 35 ≠ 2 → col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl142 hu a0 a1)
    let p1 := fun hu => cl385 hu p0
    let p2 := fun hu => cl518 hu a3
    let p3 := fun hu => cl535 hu a3
    let p4 := of_not_ne (fun hu => cl30 p2 p3 hu)
    let p5 := fun hu => cl189 hu p4
    let p6 := fun hu => cl493 hu a0 p1 p5
    let p7 := fun hu => cl190 hu p0
    let p8 := of_not_ne (fun hu => cl557 hu a2 a3)
    let p9 := fun hu => cl410 hu p8
    let p10 := of_not_ne (fun hu => cl126 a2 p9 hu)
    let p11 := fun hu => cl417 p10 hu
    let p12 := fun hu => cl200 hu p8
    let p13 := fun hu => cl405 hu a3
    let p14 := fun hu => cl559 hu p6 p7 a1 p11 p12 p13
    let p15 := of_not_ne (fun hu => cl558 p14 hu p0 p11 a3)
    let p16 := fun hu => cl280 p15 hu
    let p17 := of_not_ne (fun hu => cl46 p16 p14 hu)
    let p18 := fun hu => cl297 p17 hu
    let p19 := fun hu => cl286 p15 hu
    let p20 := fun hu => cl255 p4 hu
    let p21 := of_not_ne (fun hu => cl122 p19 hu p20)
    let p22 := fun hu => cl335 hu p21
    let p23 := fun hu => cl511 hu p18 p16 p22
    let p24 := fun hu => cl507 hu p6 p18 a1 p7
    cl118 p23 p24 p13
  have cl561 : col 10 = 0 → col 26 ≠ 1 → col 4 ≠ 0 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl283 a0 hu
    let p1 := fun hu => cl43 a0 hu
    let p2 := fun hu => cl538 hu p1 a2 a3
    cl106 p0 a1 p2
  have cl562 : col 10 ≠ 1 → col 35 ≠ 2 → col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl557 hu a2 a3)
    let p1 := fun hu => cl200 hu p0
    let p2 := of_not_ne (fun hu => cl560 hu a1 a2 a3)
    let p3 := fun hu => cl143 hu p2
    let p4 := fun hu => cl215 hu p2
    let p5 := fun hu => cl518 hu a3
    let p6 := fun hu => cl535 hu a3
    let p7 := of_not_ne (fun hu => cl30 p5 p6 hu)
    let p8 := fun hu => cl213 hu p7
    let p9 := of_not_ne (fun hu => cl14 hu p4 p8)
    let p10 := fun hu => cl208 p9 hu
    let p11 := fun hu => cl504 hu a3
    let p12 := fun hu => cl544 hu a1 p10 p4 p11
    let p13 := fun hu => cl264 p7 hu
    let p14 := fun hu => cl538 hu a0 p10 p13
    let p15 := of_not_ne (fun hu => cl106 hu p12 p14)
    let p16 := fun hu => cl391 p15 hu
    let p17 := fun hu => cl386 hu p2
    let p18 := fun hu => cl405 hu a3
    let p19 := of_not_ne (fun hu => cl491 hu p1 p3 p16 p17 p7 p14 p18)
    let p20 := fun hu => cl269 hu p19
    let p21 := fun hu => cl249 p7 hu
    let p22 := of_not_ne (fun hu => cl34 hu p20 p21)
    let p23 := fun hu => cl196 hu p22
    let p24 := of_not_ne (fun hu => cl10 p23 p1 hu)
    let p25 := fun hu => cl410 hu p0
    let p26 := of_not_ne (fun hu => cl126 a2 p25 hu)
    let p27 := fun hu => cl417 p26 hu
    let p28 := of_not_ne (fun hu => cl174 p16 hu p27)
    let p29 := fun hu => cl299 hu p28
    let p30 := fun hu => cl561 hu p12 p10 p13
    let p31 := of_not_ne (fun hu => cl42 p30 a0 hu)
    let p32 := fun hu => cl282 p31 hu
    let p33 := of_not_ne (fun hu => cl46 hu p29 p32)
    let p34 := fun hu => cl295 p33 hu
    let p35 := fun hu => cl425 p19 hu
    let p36 := of_not_ne (fun hu => cl170 p34 p35 hu)
    cl204 p24 p36
  have cl563 : col 8 ≠ 1 → col 35 ≠ 2 → col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl518 hu a3
    let p1 := fun hu => cl535 hu a3
    let p2 := of_not_ne (fun hu => cl30 p0 p1 hu)
    let p3 := fun hu => cl249 p2 hu
    let p4 := of_not_ne (fun hu => cl34 hu a0 p3)
    let p5 := fun hu => cl196 hu p4
    let p6 := of_not_ne (fun hu => cl560 hu a1 a2 a3)
    let p7 := fun hu => cl419 p6 hu
    let p8 := of_not_ne (fun hu => cl557 hu a2 a3)
    let p9 := fun hu => cl200 hu p8
    let p10 := of_not_ne (fun hu => cl10 p5 p9 hu)
    let p11 := fun hu => cl204 p10 hu
    let p12 := fun hu => cl191 hu p6
    let p13 := fun hu => cl527 hu p5 p7 p11 a0 p12
    let p14 := of_not_ne (fun hu => cl562 hu a1 a2 a3)
    let p15 := fun hu => cl287 p14 hu
    let p16 := fun hu => cl255 p2 hu
    let p17 := of_not_ne (fun hu => cl122 hu p15 p16)
    let p18 := fun hu => cl334 hu p17
    let p19 := fun hu => cl290 p14 hu
    let p20 := fun hu => cl215 hu p6
    let p21 := fun hu => cl504 hu a3
    let p22 := fun hu => cl529 hu a1 p11 a2 p18 p19 p15 p20 p21
    let p23 := fun hu => cl405 hu a3
    cl118 p13 p22 p23
  have cl564 : col 35 ≠ 2 → col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl560 hu a0 a1 a2)
    let p1 := of_not_ne (fun hu => cl563 hu a0 a1 a2)
    let p2 := fun hu => cl269 p1 hu
    let p3 := fun hu => cl518 hu a2
    let p4 := fun hu => cl535 hu a2
    let p5 := of_not_ne (fun hu => cl30 p3 p4 hu)
    let p6 := fun hu => cl189 hu p5
    let p7 := of_not_ne (fun hu => cl554 p0 hu p2 p6)
    let p8 := fun hu => cl382 p7 hu
    let p9 := fun hu => cl405 hu a2
    let p10 := of_not_ne (fun hu => cl118 p8 hu p9)
    let p11 := fun hu => cl191 hu p0
    let p12 := of_not_ne (fun hu => cl6 hu p11 p6)
    let p13 := fun hu => cl193 p12 hu
    let p14 := of_not_ne (fun hu => cl162 p13 p2 hu)
    let p15 := fun hu => cl426 p14 hu
    let p16 := of_not_ne (fun hu => cl562 hu a0 a1 a2)
    let p17 := fun hu => cl287 p16 hu
    let p18 := fun hu => cl255 p5 hu
    let p19 := of_not_ne (fun hu => cl122 hu p17 p18)
    let p20 := fun hu => cl334 hu p19
    let p21 := fun hu => cl290 p16 hu
    let p22 := fun hu => cl215 hu p0
    let p23 := fun hu => cl504 hu a2
    cl529 p10 a0 p15 a1 p20 p21 p17 p22 p23
  have cl565 : col 29 = 1 → col 4 ≠ 0 → col 42 ≠ 2 → col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl564 hu a3 a4)
    let p1 := fun hu => cl407 a0 hu
    let p2 := of_not_ne (fun hu => cl170 hu p1 a2)
    let p3 := fun hu => cl424 hu p2
    let p4 := of_not_ne (fun hu => cl536 hu p0 p3 p1 a4)
    let p5 := fun hu => cl379 p4 hu
    let p6 := fun hu => cl435 hu
    let p7 := of_not_ne (fun hu => cl110 p5 hu p6)
    let p8 := fun hu => cl395 p7 hu
    let p9 := fun hu => cl436 hu
    let p10 := of_not_ne (fun hu => cl130 hu p8 p9)
    let p11 := fun hu => cl361 hu p10
    let p12 := fun hu => cl439 hu
    let p13 := of_not_ne (fun hu => cl82 p11 hu p12)
    let p14 := fun hu => cl295 hu p2
    let p15 := fun hu => cl202 hu p2
    let p16 := of_not_ne (fun hu => cl557 hu a3 a4)
    let p17 := fun hu => cl200 hu p16
    let p18 := of_not_ne (fun hu => cl10 p15 p17 hu)
    let p19 := fun hu => cl207 p18 hu
    let p20 := fun hu => cl332 hu a0
    let p21 := fun hu => cl518 hu a4
    let p22 := fun hu => cl535 hu a4
    let p23 := of_not_ne (fun hu => cl30 p21 p22 hu)
    let p24 := of_not_ne (fun hu => cl541 p14 p19 hu p20 a1 p23)
    let p25 := fun hu => cl320 hu p24
    let p26 := fun hu => cl504 hu a4
    let p27 := of_not_ne (fun hu => cl58 hu p25 p26)
    let p28 := fun hu => cl325 p27 hu
    let p29 := fun hu => cl420 p0 hu
    let p30 := of_not_ne (fun hu => cl154 p28 hu p29)
    cl365 p13 p30
  have cl566 : col 29 = 0 → col 42 ≠ 2 → col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl564 hu a2 a3)
    let p1 := fun hu => cl382 hu a0
    let p2 := of_not_ne (fun hu => cl556 p0 hu p1)
    let p3 := fun hu => cl518 hu a3
    let p4 := fun hu => cl535 hu a3
    let p5 := of_not_ne (fun hu => cl30 p3 p4 hu)
    let p6 := fun hu => cl255 p5 hu
    let p7 := fun hu => cl551 hu a0 a1 p6
    let p8 := of_not_ne (fun hu => cl557 hu a2 a3)
    let p9 := fun hu => cl410 hu p8
    let p10 := of_not_ne (fun hu => cl126 a2 p9 hu)
    let p11 := fun hu => cl417 p10 hu
    let p12 := fun hu => cl406 a0 hu
    let p13 := of_not_ne (fun hu => cl170 p12 hu a1)
    let p14 := fun hu => cl296 hu p13
    cl553 p2 p7 p11 p14 a3
  have cl567 : col 42 ≠ 2 → col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl564 hu a1 a2)
    let p1 := fun hu => cl566 hu a0 a1 a2
    let p2 := fun hu => cl405 hu a2
    let p3 := of_not_ne (fun hu => cl118 p1 hu p2)
    let p4 := fun hu => cl383 hu p3
    let p5 := of_not_ne (fun hu => cl565 p3 hu a0 a1 a2)
    let p6 := fun hu => cl20 p5 hu
    let p7 := fun hu => cl208 hu p5
    cl513 p0 p4 p6 p7
  have cl568 : col 31 ≠ 0 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl564 hu a0 a1)
    let p1 := of_not_ne (fun hu => cl557 hu a0 a1)
    let p2 := fun hu => cl200 hu p1
    let p3 := of_not_ne (fun hu => cl567 hu a0 a1)
    let p4 := fun hu => cl204 hu p3
    let p5 := of_not_ne (fun hu => cl10 hu p2 p4)
    let p6 := fun hu => cl205 p5 hu
    let p7 := fun hu => cl410 hu p1
    let p8 := of_not_ne (fun hu => cl126 a0 p7 hu)
    let p9 := fun hu => cl417 p8 hu
    let p10 := of_not_ne (fun hu => cl174 p6 hu p9)
    let p11 := fun hu => cl299 hu p10
    let p12 := fun hu => cl297 hu p3
    let p13 := of_not_ne (fun hu => cl46 hu p11 p12)
    let p14 := fun hu => cl280 hu p13
    let p15 := fun hu => cl553 hu p14 p9 p11 a1
    let p16 := fun hu => cl196 p5 hu
    let p17 := fun hu => cl518 hu a1
    let p18 := fun hu => cl535 hu a1
    let p19 := of_not_ne (fun hu => cl30 p17 p18 hu)
    let p20 := fun hu => cl249 p19 hu
    let p21 := of_not_ne (fun hu => cl34 p16 hu p20)
    let p22 := fun hu => cl269 p21 hu
    let p23 := fun hu => cl426 hu p3
    let p24 := of_not_ne (fun hu => cl162 hu p22 p23)
    let p25 := fun hu => cl388 hu p24
    cl556 p0 p15 p25
  have cl569 : col 42 = 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl568 hu a1)
    let p1 := fun hu => cl409 p0 hu
    let p2 := fun hu => cl518 hu a1
    let p3 := fun hu => cl535 hu a1
    let p4 := of_not_ne (fun hu => cl30 p2 p3 hu)
    let p5 := fun hu => cl258 p4 hu
    let p6 := of_not_ne (fun hu => cl138 p1 hu p5)
    let p7 := fun hu => cl200 hu p6
    let p8 := fun hu => cl204 hu a0
    let p9 := of_not_ne (fun hu => cl10 hu p7 p8)
    let p10 := fun hu => cl196 p9 hu
    let p11 := fun hu => cl249 p4 hu
    let p12 := of_not_ne (fun hu => cl34 p10 hu p11)
    let p13 := fun hu => cl269 p12 hu
    let p14 := fun hu => cl426 hu a0
    let p15 := of_not_ne (fun hu => cl162 hu p13 p14)
    let p16 := fun hu => cl388 hu p15
    let p17 := fun hu => cl189 hu p4
    let p18 := fun hu => cl554 hu p16 p13 p17
    let p19 := fun hu => cl322 hu p0
    let p20 := fun hu => cl504 hu a1
    let p21 := of_not_ne (fun hu => cl58 p19 hu p20)
    let p22 := fun hu => cl326 p21 hu
    let p23 := fun hu => cl556 hu p22 p16
    let p24 := of_not_ne (fun hu => cl142 hu p18 p23)
    let p25 := fun hu => cl213 hu p4
    let p26 := of_not_ne (fun hu => cl555 p24 hu p22 p25)
    let p27 := fun hu => cl223 p26 hu
    let p28 := fun hu => cl264 p4 hu
    let p29 := of_not_ne (fun hu => cl158 p27 hu p28)
    let p30 := fun hu => cl290 hu p29
    let p31 := fun hu => cl217 p26 hu
    let p32 := fun hu => cl320 p21 hu
    let p33 := of_not_ne (fun hu => cl106 p31 p32 hu)
    let p34 := fun hu => cl285 hu p33
    let p35 := of_not_ne (fun hu => cl42 hu p30 p34)
    let p36 := fun hu => cl193 hu p15
    let p37 := fun hu => cl393 p33 hu
    let p38 := fun hu => cl405 hu a1
    let p39 := fun hu => cl559 hu p13 p36 p23 p37 p7 p38
    let p40 := fun hu => cl297 hu a0
    let p41 := of_not_ne (fun hu => cl46 hu p39 p40)
    cl280 p35 p41
  have cl570 : col 10 = 0 → col 25 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl569 hu a2
    let p1 := fun hu => cl518 hu a2
    let p2 := fun hu => cl535 hu a2
    let p3 := of_not_ne (fun hu => cl30 p1 p2 hu)
    let p4 := fun hu => cl255 p3 hu
    let p5 := fun hu => cl551 a0 hu p0 p4
    let p6 := fun hu => cl405 hu a2
    let p7 := of_not_ne (fun hu => cl118 p5 hu p6)
    let p8 := fun hu => cl407 p7 hu
    let p9 := of_not_ne (fun hu => cl170 hu p8 p0)
    let p10 := fun hu => cl424 hu p9
    let p11 := fun hu => cl383 hu p7
    let p12 := of_not_ne (fun hu => cl102 a1 p11 hu)
    let p13 := fun hu => cl390 p12 hu
    let p14 := of_not_ne (fun hu => cl162 p10 hu p13)
    let p15 := of_not_ne (fun hu => cl568 hu a2)
    let p16 := fun hu => cl322 hu p15
    let p17 := fun hu => cl504 hu a2
    let p18 := of_not_ne (fun hu => cl58 p16 hu p17)
    let p19 := fun hu => cl320 p18 hu
    let p20 := fun hu => cl264 p3 hu
    let p21 := of_not_ne (fun hu => cl561 a0 p19 hu p20)
    let p22 := fun hu => cl208 hu p21
    let p23 := fun hu => cl213 hu p3
    let p24 := of_not_ne (fun hu => cl14 p22 hu p23)
    let p25 := fun hu => cl215 p24 hu
    let p26 := fun hu => cl189 hu p3
    cl493 p14 p25 a1 p26
  have cl571 : col 43 ≠ 2 → col 25 ≠ 0 → col 35 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl568 hu a3)
    let p1 := fun hu => cl415 p0 hu
    let p2 := of_not_ne (fun hu => cl174 p1 hu a0)
    let p3 := fun hu => cl299 hu p2
    let p4 := fun hu => cl570 hu a1 a3
    let p5 := fun hu => cl558 p3 p4 hu a0 a3
    let p6 := of_not_ne (fun hu => cl142 p5 hu a2)
    let p7 := fun hu => cl518 hu a3
    let p8 := fun hu => cl535 hu a3
    let p9 := of_not_ne (fun hu => cl30 p7 p8 hu)
    let p10 := fun hu => cl189 hu p9
    let p11 := of_not_ne (fun hu => cl554 p6 a1 hu p10)
    let p12 := fun hu => cl425 p11 hu
    let p13 := fun hu => cl569 hu a3
    let p14 := of_not_ne (fun hu => cl170 hu p12 p13)
    let p15 := fun hu => cl295 hu p14
    let p16 := fun hu => cl322 hu p0
    let p17 := fun hu => cl504 hu a3
    let p18 := of_not_ne (fun hu => cl58 p16 hu p17)
    let p19 := fun hu => cl320 p18 hu
    let p20 := fun hu => cl215 hu p6
    let p21 := fun hu => cl213 hu p9
    let p22 := of_not_ne (fun hu => cl14 hu p20 p21)
    let p23 := fun hu => cl208 p22 hu
    let p24 := of_not_ne (fun hu => cl541 p15 a0 p19 hu p23 p9)
    let p25 := fun hu => cl406 hu p14
    let p26 := fun hu => cl405 hu a3
    let p27 := of_not_ne (fun hu => cl118 p25 hu p26)
    cl332 p24 p27
  have cl572 : col 25 ≠ 0 → col 35 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl568 hu a2)
    let p1 := fun hu => cl409 p0 hu
    let p2 := fun hu => cl518 hu a2
    let p3 := fun hu => cl535 hu a2
    let p4 := of_not_ne (fun hu => cl30 p2 p3 hu)
    let p5 := fun hu => cl258 p4 hu
    let p6 := of_not_ne (fun hu => cl138 p1 hu p5)
    let p7 := fun hu => cl200 hu p6
    let p8 := of_not_ne (fun hu => cl571 hu a0 a1 a2)
    let p9 := fun hu => cl207 hu p8
    let p10 := of_not_ne (fun hu => cl10 hu p7 p9)
    let p11 := fun hu => cl196 p10 hu
    let p12 := fun hu => cl249 p4 hu
    let p13 := of_not_ne (fun hu => cl34 p11 hu p12)
    let p14 := fun hu => cl269 p13 hu
    let p15 := fun hu => cl322 hu p0
    let p16 := fun hu => cl504 hu a2
    let p17 := of_not_ne (fun hu => cl58 p15 hu p16)
    let p18 := fun hu => cl320 p17 hu
    let p19 := fun hu => cl393 hu p8
    let p20 := of_not_ne (fun hu => cl106 hu p18 p19)
    let p21 := fun hu => cl217 hu p20
    let p22 := fun hu => cl326 p17 hu
    let p23 := fun hu => cl213 hu p4
    let p24 := fun hu => cl555 hu p21 p22 p23
    let p25 := fun hu => cl176 hu p8
    let p26 := of_not_ne (fun hu => cl142 p24 hu a1)
    let p27 := fun hu => cl386 hu p26
    let p28 := fun hu => cl405 hu a2
    cl491 p14 p7 p24 p25 p27 p4 p19 p28
  have cl573 : col 35 ≠ 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl572 hu a0 a1)
    let p1 := fun hu => cl382 p0 hu
    let p2 := fun hu => cl405 hu a1
    let p3 := of_not_ne (fun hu => cl118 p1 hu p2)
    let p4 := fun hu => cl407 p3 hu
    let p5 := fun hu => cl569 hu a1
    let p6 := of_not_ne (fun hu => cl170 hu p4 p5)
    let p7 := fun hu => cl202 hu p6
    let p8 := of_not_ne (fun hu => cl568 hu a1)
    let p9 := fun hu => cl409 p8 hu
    let p10 := fun hu => cl518 hu a1
    let p11 := fun hu => cl535 hu a1
    let p12 := of_not_ne (fun hu => cl30 p10 p11 hu)
    let p13 := fun hu => cl258 p12 hu
    let p14 := of_not_ne (fun hu => cl138 p9 hu p13)
    let p15 := fun hu => cl200 hu p14
    let p16 := of_not_ne (fun hu => cl10 p7 p15 hu)
    let p17 := fun hu => cl295 hu p6
    let p18 := fun hu => cl322 hu p8
    let p19 := fun hu => cl504 hu a1
    let p20 := of_not_ne (fun hu => cl58 p18 hu p19)
    let p21 := fun hu => cl320 p20 hu
    let p22 := fun hu => cl332 hu p3
    let p23 := fun hu => cl385 p0 hu
    let p24 := of_not_ne (fun hu => cl142 p23 hu a0)
    let p25 := fun hu => cl215 hu p24
    let p26 := fun hu => cl213 hu p12
    let p27 := of_not_ne (fun hu => cl14 hu p25 p26)
    let p28 := fun hu => cl208 p27 hu
    let p29 := of_not_ne (fun hu => cl541 p17 hu p21 p22 p28 p12)
    cl207 p16 p29
  have cl574 : col 36 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl573 hu a0)
    let p1 := of_not_ne (fun hu => cl568 hu a0)
    let p2 := fun hu => cl322 hu p1
    let p3 := fun hu => cl504 hu a0
    let p4 := of_not_ne (fun hu => cl58 p2 hu p3)
    let p5 := fun hu => cl326 p4 hu
    let p6 := of_not_ne (fun hu => cl556 p0 p5 hu)
    let p7 := fun hu => cl382 p6 hu
    let p8 := fun hu => cl405 hu a0
    let p9 := of_not_ne (fun hu => cl118 p7 hu p8)
    let p10 := fun hu => cl407 p9 hu
    let p11 := fun hu => cl569 hu a0
    let p12 := of_not_ne (fun hu => cl170 hu p10 p11)
    let p13 := fun hu => cl202 hu p12
    let p14 := fun hu => cl409 p1 hu
    let p15 := fun hu => cl518 hu a0
    let p16 := fun hu => cl535 hu a0
    let p17 := of_not_ne (fun hu => cl30 p15 p16 hu)
    let p18 := fun hu => cl258 p17 hu
    let p19 := of_not_ne (fun hu => cl138 p14 hu p18)
    let p20 := fun hu => cl200 hu p19
    let p21 := of_not_ne (fun hu => cl10 p13 p20 hu)
    let p22 := fun hu => cl295 hu p12
    let p23 := fun hu => cl320 p4 hu
    let p24 := fun hu => cl332 hu p9
    let p25 := fun hu => cl420 p0 hu
    let p26 := of_not_ne (fun hu => cl154 hu p5 p25)
    let p27 := fun hu => cl220 hu p26
    let p28 := of_not_ne (fun hu => cl541 p22 hu p23 p24 p27 p17)
    cl207 p21 p28
  have cl575 : col 21 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl482 a0 hu)
    cl574 p0
  have cl576 : col 42 = 1 → col 8 ≠ 0 → col 10 ≠ 0 → col 11 ≠ 2 → col 35 = 2 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl388 a5 hu
    let p1 := fun hu => cl425 hu a0
    let p2 := of_not_ne (fun hu => cl162 p0 p1 hu)
    let p3 := fun hu => cl270 hu p2
    let p4 := of_not_ne (fun hu => cl34 a1 hu p3)
    let p5 := fun hu => cl248 hu p4
    let p6 := fun hu => cl379 a5 hu
    let p7 := fun hu => cl435 hu
    let p8 := of_not_ne (fun hu => cl110 p6 hu p7)
    let p9 := fun hu => cl398 p8 hu
    let p10 := fun hu => cl574 hu
    let p11 := of_not_ne (fun hu => cl146 hu p9 p10)
    let p12 := fun hu => cl346 hu p11
    let p13 := fun hu => cl376 hu p11
    let p14 := of_not_ne (fun hu => cl457 hu p12 p13)
    let p15 := fun hu => cl349 hu p14
    let p16 := fun hu => cl296 hu a0
    let p17 := of_not_ne (fun hu => cl46 hu p16 a3)
    let p18 := fun hu => cl292 p17 hu
    let p19 := fun hu => cl382 a5 hu
    let p20 := fun hu => cl407 hu a0
    let p21 := of_not_ne (fun hu => cl118 p19 p20 hu)
    let p22 := fun hu => cl333 hu p21
    let p23 := of_not_ne (fun hu => cl62 p18 hu p22)
    let p24 := fun hu => cl329 p23 hu
    let p25 := of_not_ne (fun hu => cl74 p15 p24 hu)
    let p26 := fun hu => cl252 hu p25
    let p27 := of_not_ne (fun hu => cl30 hu p5 p26)
    let p28 := fun hu => cl253 p27 hu
    let p29 := fun hu => cl335 p23 hu
    let p30 := of_not_ne (fun hu => cl122 p28 p29 hu)
    let p31 := fun hu => cl288 hu p30
    let p32 := of_not_ne (fun hu => cl42 a2 hu p31)
    let p33 := fun hu => cl262 p27 hu
    let p34 := fun hu => cl103 a5 hu
    let p35 := fun hu => cl211 hu p27
    let p36 := of_not_ne (fun hu => cl513 a4 p34 hu p35)
    let p37 := fun hu => cl225 p36 hu
    let p38 := of_not_ne (fun hu => cl158 p33 hu p37)
    cl290 p32 p38
  have cl577 : col 2 = 0 → col 10 ≠ 0 → col 11 ≠ 2 → col 35 = 2 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl382 a4 hu
    let p1 := fun hu => cl202 a0 hu
    let p2 := fun hu => cl196 a0 hu
    let p3 := fun hu => cl576 hu p2 a1 a2 a3 a4
    let p4 := of_not_ne (fun hu => cl170 p1 p3 hu)
    let p5 := fun hu => cl408 hu p4
    let p6 := of_not_ne (fun hu => cl118 p0 hu p5)
    let p7 := fun hu => cl332 hu p6
    let p8 := fun hu => cl379 a4 hu
    let p9 := fun hu => cl435 hu
    let p10 := of_not_ne (fun hu => cl110 p8 hu p9)
    let p11 := fun hu => cl398 p10 hu
    let p12 := fun hu => cl574 hu
    let p13 := of_not_ne (fun hu => cl146 hu p11 p12)
    let p14 := fun hu => cl216 hu a3
    let p15 := fun hu => cl420 a3 hu
    let p16 := fun hu => cl388 a4 hu
    let p17 := fun hu => cl426 hu p4
    let p18 := of_not_ne (fun hu => cl162 p16 hu p17)
    let p19 := fun hu => cl194 hu p18
    let p20 := fun hu => cl269 hu p18
    let p21 := of_not_ne (fun hu => cl34 p2 p20 hu)
    let p22 := fun hu => cl249 hu p21
    let p23 := of_not_ne (fun hu => cl484 p13 p14 hu p15 p19 p22)
    let p24 := fun hu => cl330 hu p23
    let p25 := of_not_ne (fun hu => cl62 hu p7 p24)
    let p26 := fun hu => cl292 hu p25
    let p27 := of_not_ne (fun hu => cl46 p26 hu a2)
    let p28 := fun hu => cl281 hu p27
    let p29 := fun hu => cl334 p25 hu
    let p30 := fun hu => cl192 hu a3
    let p31 := of_not_ne (fun hu => cl6 hu p19 p30)
    let p32 := fun hu => cl187 p31 hu
    let p33 := of_not_ne (fun hu => cl30 p32 hu p22)
    let p34 := fun hu => cl254 p33 hu
    let p35 := of_not_ne (fun hu => cl122 p29 p34 hu)
    let p36 := fun hu => cl288 hu p35
    cl42 a1 p28 p36
  have cl578 : col 7 ≠ 2 → col 30 ≠ 2 → col 1 ≠ 1 → col 15 ≠ 1 → col 35 = 2 → col 36 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl216 hu a4
    let p1 := fun hu => cl420 a4 hu
    let p2 := of_not_ne (fun hu => cl484 a5 p0 hu p1 a2 a0)
    let p3 := fun hu => cl330 hu p2
    let p4 := of_not_ne (fun hu => cl62 hu a3 p3)
    let p5 := fun hu => cl334 p4 hu
    let p6 := fun hu => cl192 hu a4
    let p7 := of_not_ne (fun hu => cl6 hu a2 p6)
    let p8 := fun hu => cl187 p7 hu
    let p9 := of_not_ne (fun hu => cl30 p8 hu a0)
    let p10 := fun hu => cl254 p9 hu
    cl122 p5 p10 a1
  have cl579 : col 7 = 2 → col 29 ≠ 2 → col 34 ≠ 1 → col 31 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl258 a0 hu
    let p1 := of_not_ne (fun hu => cl138 hu a2 p0)
    let p2 := fun hu => cl409 hu p1
    let p3 := fun hu => cl495 a0 hu a1
    let p4 := of_not_ne (fun hu => cl58 a4 hu p3)
    let p5 := fun hu => cl323 p4 hu
    cl126 p2 p5 a3
  have cl580 : col 42 = 2 → col 34 ≠ 1 → col 10 ≠ 0 → col 31 ≠ 2 → col 11 ≠ 2 → col 35 = 2 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl382 a6 hu
    let p1 := fun hu => cl408 hu a0
    let p2 := of_not_ne (fun hu => cl118 p0 hu p1)
    let p3 := fun hu => cl332 hu p2
    let p4 := fun hu => cl379 a6 hu
    let p5 := fun hu => cl435 hu
    let p6 := of_not_ne (fun hu => cl110 p4 hu p5)
    let p7 := fun hu => cl398 p6 hu
    let p8 := fun hu => cl569 a0 hu
    let p9 := of_not_ne (fun hu => cl146 hu p7 p8)
    let p10 := fun hu => cl216 hu a5
    let p11 := fun hu => cl420 a5 hu
    let p12 := fun hu => cl388 a6 hu
    let p13 := fun hu => cl426 hu a0
    let p14 := of_not_ne (fun hu => cl162 p12 hu p13)
    let p15 := fun hu => cl194 hu p14
    let p16 := fun hu => cl395 p6 hu
    let p17 := fun hu => cl436 hu
    let p18 := of_not_ne (fun hu => cl130 hu p16 p17)
    let p19 := fun hu => cl361 hu p18
    let p20 := fun hu => cl439 hu
    let p21 := of_not_ne (fun hu => cl82 p19 hu p20)
    let p22 := fun hu => cl365 p21 hu
    let p23 := of_not_ne (fun hu => cl154 hu p22 p11)
    let p24 := fun hu => cl325 hu p23
    let p25 := fun hu => cl579 hu p1 a1 a3 p24
    let p26 := of_not_ne (fun hu => cl484 p9 p10 hu p11 p15 p25)
    let p27 := fun hu => cl330 hu p26
    let p28 := of_not_ne (fun hu => cl62 hu p3 p27)
    let p29 := fun hu => cl292 hu p28
    let p30 := of_not_ne (fun hu => cl578 p25 hu p15 p3 a5 p9)
    let p31 := fun hu => cl288 hu p30
    let p32 := of_not_ne (fun hu => cl42 a2 hu p31)
    let p33 := fun hu => cl281 p32 hu
    cl46 p29 p33 a4
  have cl581 : col 7 ≠ 2 → col 30 ≠ 2 → col 15 ≠ 1 → col 8 ≠ 1 → col 35 = 2 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl379 a5 hu
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl398 p2 hu
    let p4 := fun hu => cl574 hu
    let p5 := of_not_ne (fun hu => cl146 hu p3 p4)
    let p6 := of_not_ne (fun hu => cl578 a0 a1 hu a2 a4 p5)
    let p7 := fun hu => cl188 p6 hu
    let p8 := of_not_ne (fun hu => cl30 hu p7 a0)
    let p9 := fun hu => cl247 p8 hu
    let p10 := fun hu => cl388 a5 hu
    let p11 := fun hu => cl194 p6 hu
    let p12 := of_not_ne (fun hu => cl162 p10 p11 hu)
    let p13 := fun hu => cl270 hu p12
    cl34 p9 a3 p13
  have cl582 : col 43 = 2 → col 35 = 2 → col 26 ≠ 1 → col 25 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl393 hu a0
    let p1 := of_not_ne (fun hu => cl106 hu a2 p0)
    let p2 := fun hu => cl283 hu p1
    let p3 := fun hu => cl300 hu a0
    let p4 := fun hu => cl577 hu p2 p3 a1 a3
    let p5 := fun hu => cl207 hu a0
    let p6 := of_not_ne (fun hu => cl10 p4 hu p5)
    let p7 := fun hu => cl200 p6 hu
    let p8 := fun hu => cl203 p6 hu
    let p9 := fun hu => cl417 hu a0
    let p10 := fun hu => cl580 hu p7 p2 p9 p3 a1 a3
    let p11 := of_not_ne (fun hu => cl170 hu p8 p10)
    let p12 := fun hu => cl295 hu p11
    let p13 := of_not_ne (fun hu => cl46 p12 hu p3)
    let p14 := fun hu => cl281 hu p13
    let p15 := of_not_ne (fun hu => cl42 p2 p14 hu)
    let p16 := fun hu => cl288 p15 hu
    let p17 := fun hu => cl293 p13 hu
    let p18 := fun hu => cl197 p6 hu
    let p19 := of_not_ne (fun hu => cl581 hu p16 p17 p18 a1 a3)
    let p20 := fun hu => cl258 p19 hu
    let p21 := of_not_ne (fun hu => cl138 hu p7 p20)
    let p22 := fun hu => cl409 hu p21
    let p23 := of_not_ne (fun hu => cl126 p22 hu p9)
    let p24 := fun hu => cl413 p23 hu
    let p25 := fun hu => cl267 p19 hu
    let p26 := of_not_ne (fun hu => cl166 hu p24 p25)
    let p27 := fun hu => cl358 hu p26
    let p28 := fun hu => cl379 a3 hu
    let p29 := fun hu => cl435 hu
    let p30 := of_not_ne (fun hu => cl110 p28 hu p29)
    let p31 := fun hu => cl353 hu p30
    let p32 := fun hu => cl319 hu p1
    let p33 := fun hu => cl323 hu p23
    let p34 := of_not_ne (fun hu => cl58 p32 p33 hu)
    let p35 := fun hu => cl318 p34 hu
    cl78 p27 p31 p35
  have cl583 : col 7 = 2 → col 35 = 2 → col 26 ≠ 1 → col 4 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl582 hu a1 a2 a4
    let p1 := fun hu => cl379 a4 hu
    let p2 := fun hu => cl435 hu
    let p3 := of_not_ne (fun hu => cl110 p1 hu p2)
    let p4 := fun hu => cl398 p3 hu
    let p5 := fun hu => cl574 hu
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl346 hu p6
    let p8 := fun hu => cl376 hu p6
    let p9 := of_not_ne (fun hu => cl457 hu p7 p8)
    let p10 := fun hu => cl349 hu p9
    let p11 := fun hu => cl252 a0 hu
    let p12 := of_not_ne (fun hu => cl74 p10 hu p11)
    let p13 := fun hu => cl329 hu p12
    let p14 := of_not_ne (fun hu => cl541 hu p0 a2 p13 a3 a0)
    let p15 := fun hu => cl295 p14 hu
    let p16 := fun hu => cl382 a4 hu
    let p17 := fun hu => cl292 p14 hu
    let p18 := of_not_ne (fun hu => cl62 p17 p13 hu)
    let p19 := fun hu => cl333 p18 hu
    let p20 := of_not_ne (fun hu => cl118 p16 hu p19)
    let p21 := fun hu => cl407 p20 hu
    let p22 := fun hu => cl264 a0 hu
    let p23 := fun hu => cl561 hu a2 a3 p22
    let p24 := fun hu => cl48 p14 hu
    let p25 := fun hu => cl577 hu p23 p24 a1 a4
    let p26 := fun hu => cl298 p14 hu
    let p27 := of_not_ne (fun hu => cl174 p26 hu p0)
    let p28 := fun hu => cl206 hu p27
    let p29 := of_not_ne (fun hu => cl10 p25 p28 hu)
    let p30 := fun hu => cl204 p29 hu
    cl170 p15 p21 p30
  have cl584 : col 11 = 0 → col 42 ≠ 2 → col 15 ≠ 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl295 a0 hu
    let p1 := of_not_ne (fun hu => cl170 p0 hu a1)
    let p2 := fun hu => cl407 hu p1
    let p3 := fun hu => cl292 a0 hu
    let p4 := of_not_ne (fun hu => cl62 p3 a2 hu)
    let p5 := fun hu => cl333 p4 hu
    cl118 a3 p2 p5
  have cl585 : col 7 = 0 → col 39 ≠ 1 → col 35 = 2 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl211 hu a0
    let p1 := of_not_ne (fun hu => cl513 a2 a3 hu p0)
    let p2 := fun hu => cl262 a0 hu
    let p3 := of_not_ne (fun hu => cl158 p2 a1 hu)
    cl225 p1 p3
  have cl586 : col 31 = 1 → col 41 ≠ 0 → col 43 ≠ 2 → col 26 ≠ 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl416 a0 hu
    let p1 := of_not_ne (fun hu => cl174 hu p0 a2)
    let p2 := fun hu => cl391 hu p1
    let p3 := of_not_ne (fun hu => cl514 a0 a4 a1 hu)
    let p4 := fun hu => cl321 p3 hu
    cl106 p2 a3 p4
  have cl587 : col 7 = 1 → col 8 ≠ 2 → col 2 ≠ 1 → col 43 ≠ 2 → col 26 ≠ 1 → col 27 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl257 a0 hu
    let p1 := fun hu => cl248 a0 hu
    let p2 := of_not_ne (fun hu => cl34 hu p1 a1)
    let p3 := fun hu => cl196 hu p2
    let p4 := of_not_ne (fun hu => cl10 p3 a2 hu)
    let p5 := fun hu => cl201 p4 hu
    let p6 := of_not_ne (fun hu => cl138 hu p0 p5)
    let p7 := fun hu => cl409 hu p6
    let p8 := fun hu => cl353 hu a5
    let p9 := fun hu => cl398 a5 hu
    let p10 := fun hu => cl535 a0 hu
    let p11 := of_not_ne (fun hu => cl146 hu p9 p10)
    let p12 := fun hu => cl421 p11 hu
    let p13 := fun hu => cl260 a0 hu
    let p14 := of_not_ne (fun hu => cl150 p12 p13 hu)
    let p15 := fun hu => cl357 hu p14
    let p16 := of_not_ne (fun hu => cl78 hu p8 p15)
    let p17 := fun hu => cl358 p16 hu
    let p18 := fun hu => cl586 hu p17 a3 a4 p8
    let p19 := of_not_ne (fun hu => cl126 p7 p18 hu)
    let p20 := fun hu => cl266 a0 hu
    let p21 := of_not_ne (fun hu => cl166 p17 p20 hu)
    cl414 p19 p21
  have cl588 : col 42 = 1 → col 11 ≠ 0 → col 2 ≠ 1 → col 35 = 2 → col 26 ≠ 1 → col 4 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl388 a6 hu
    let p1 := fun hu => cl425 hu a0
    let p2 := of_not_ne (fun hu => cl162 p0 p1 hu)
    let p3 := fun hu => cl270 hu p2
    let p4 := fun hu => cl582 hu a3 a4 a6
    let p5 := fun hu => cl379 a6 hu
    let p6 := fun hu => cl435 hu
    let p7 := of_not_ne (fun hu => cl110 p5 hu p6)
    let p8 := fun hu => cl587 hu p3 a2 p4 a4 p7
    let p9 := fun hu => cl583 hu a3 a4 a5 a6
    let p10 := of_not_ne (fun hu => cl30 hu p8 p9)
    let p11 := fun hu => cl103 a6 hu
    let p12 := of_not_ne (fun hu => cl585 p10 hu a3 p11)
    let p13 := fun hu => cl161 p12 hu
    let p14 := fun hu => cl561 hu a4 a5 p13
    let p15 := fun hu => cl290 hu p12
    let p16 := fun hu => cl296 hu a0
    let p17 := of_not_ne (fun hu => cl46 a1 p16 hu)
    let p18 := fun hu => cl282 hu p17
    cl42 p14 p15 p18
  have cl589 : col 42 ≠ 2 → col 2 ≠ 1 → col 15 ≠ 1 → col 35 = 2 → col 26 ≠ 1 → col 4 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl382 a6 hu
    let p1 := fun hu => cl584 hu a0 a2 p0
    let p2 := fun hu => cl588 hu p1 a1 a3 a4 a5 a6
    let p3 := of_not_ne (fun hu => cl170 hu p2 a0)
    let p4 := fun hu => cl202 hu p3
    let p5 := of_not_ne (fun hu => cl10 p4 a1 hu)
    let p6 := fun hu => cl198 p5 hu
    let p7 := fun hu => cl582 hu a3 a4 a6
    let p8 := fun hu => cl379 a6 hu
    let p9 := fun hu => cl435 hu
    let p10 := of_not_ne (fun hu => cl110 p8 hu p9)
    let p11 := fun hu => cl587 hu p6 a1 p7 a4 p10
    let p12 := fun hu => cl583 hu a3 a4 a5 a6
    let p13 := of_not_ne (fun hu => cl30 hu p11 p12)
    let p14 := fun hu => cl103 a6 hu
    let p15 := of_not_ne (fun hu => cl585 p13 hu a3 p14)
    let p16 := fun hu => cl161 p15 hu
    let p17 := fun hu => cl561 hu a4 a5 p16
    let p18 := fun hu => cl290 hu p15
    let p19 := of_not_ne (fun hu => cl42 p17 p18 hu)
    let p20 := fun hu => cl282 p19 hu
    let p21 := of_not_ne (fun hu => cl46 p1 hu p20)
    let p22 := fun hu => cl211 hu p13
    let p23 := of_not_ne (fun hu => cl513 a3 p14 hu p22)
    let p24 := fun hu => cl219 p23 hu
    let p25 := of_not_ne (fun hu => cl106 hu a4 p24)
    let p26 := fun hu => cl391 p25 hu
    let p27 := of_not_ne (fun hu => cl174 p26 hu p7)
    cl299 p21 p27
  have cl590 : col 2 ≠ 1 → col 15 ≠ 1 → col 35 = 2 → col 26 ≠ 1 → col 4 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl589 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl204 hu p0
    let p2 := of_not_ne (fun hu => cl10 hu a0 p1)
    let p3 := fun hu => cl297 hu p0
    let p4 := of_not_ne (fun hu => cl577 p2 hu p3 a2 a5)
    let p5 := fun hu => cl280 p4 hu
    let p6 := fun hu => cl205 p2 hu
    let p7 := fun hu => cl582 hu a2 a3 a5
    let p8 := of_not_ne (fun hu => cl174 p6 hu p7)
    let p9 := fun hu => cl299 hu p8
    cl46 p5 p9 p3
  have cl591 : col 43 = 0 → col 7 ≠ 2 → col 35 = 2 → col 26 ≠ 1 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl415 hu a0
    let p1 := fun hu => cl103 a4 hu
    let p2 := fun hu => cl391 hu a0
    let p3 := of_not_ne (fun hu => cl106 p2 a3 hu)
    let p4 := fun hu => cl219 hu p3
    let p5 := of_not_ne (fun hu => cl513 a2 p1 p4 hu)
    let p6 := fun hu => cl208 p5 hu
    let p7 := of_not_ne (fun hu => cl18 p6 hu p4)
    let p8 := fun hu => cl221 p7 hu
    let p9 := fun hu => cl420 a2 hu
    let p10 := of_not_ne (fun hu => cl154 hu p8 p9)
    let p11 := fun hu => cl325 hu p10
    let p12 := fun hu => cl321 hu p3
    let p13 := of_not_ne (fun hu => cl58 p11 hu p12)
    let p14 := fun hu => cl323 p13 hu
    let p15 := of_not_ne (fun hu => cl126 p0 p14 hu)
    let p16 := fun hu => cl379 a4 hu
    let p17 := fun hu => cl435 hu
    let p18 := of_not_ne (fun hu => cl110 p16 hu p17)
    let p19 := fun hu => cl353 hu p18
    let p20 := fun hu => cl398 p18 hu
    let p21 := fun hu => cl568 p0 hu
    let p22 := of_not_ne (fun hu => cl146 hu p20 p21)
    let p23 := fun hu => cl421 p22 hu
    let p24 := fun hu => cl211 p5 hu
    let p25 := of_not_ne (fun hu => cl30 p24 hu a1)
    let p26 := fun hu => cl260 p25 hu
    let p27 := of_not_ne (fun hu => cl150 p23 p26 hu)
    let p28 := fun hu => cl357 hu p27
    let p29 := of_not_ne (fun hu => cl78 hu p19 p28)
    let p30 := fun hu => cl358 p29 hu
    let p31 := fun hu => cl266 p25 hu
    let p32 := of_not_ne (fun hu => cl166 p30 p31 hu)
    cl414 p15 p32
  have cl592 : col 8 = 2 → col 42 ≠ 2 → col 2 ≠ 1 → col 40 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl198 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a2 p0)
    let p2 := fun hu => cl202 p1 hu
    let p3 := fun hu => cl270 a0 hu
    let p4 := of_not_ne (fun hu => cl162 a3 hu p3)
    let p5 := fun hu => cl425 p4 hu
    cl170 p2 p5 a1
  have cl593 : col 35 = 2 → col 26 ≠ 1 → col 4 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl382 a3 hu
    let p1 := fun hu => cl583 hu a0 a1 a2 a3
    let p2 := fun hu => cl591 hu p1 a0 a1 a3
    let p3 := fun hu => cl582 hu a0 a1 a3
    let p4 := of_not_ne (fun hu => cl174 p2 hu p3)
    let p5 := fun hu => cl206 hu p4
    let p6 := of_not_ne (fun hu => cl590 p5 hu a0 a1 a2 a3)
    let p7 := fun hu => cl332 p6 hu
    let p8 := of_not_ne (fun hu => cl118 p0 p7 hu)
    let p9 := fun hu => cl408 p8 hu
    let p10 := fun hu => cl388 a3 hu
    let p11 := fun hu => cl592 hu p9 p5 p10
    let p12 := fun hu => cl379 a3 hu
    let p13 := fun hu => cl435 hu
    let p14 := of_not_ne (fun hu => cl110 p12 hu p13)
    let p15 := fun hu => cl587 hu p11 p5 p3 a1 p14
    let p16 := of_not_ne (fun hu => cl30 hu p15 p1)
    let p17 := fun hu => cl103 a3 hu
    let p18 := of_not_ne (fun hu => cl585 p16 hu a0 p17)
    let p19 := fun hu => cl161 p18 hu
    let p20 := fun hu => cl561 hu a1 a2 p19
    let p21 := fun hu => cl290 hu p18
    let p22 := fun hu => cl253 p16 hu
    let p23 := fun hu => cl335 p6 hu
    let p24 := of_not_ne (fun hu => cl122 p22 p23 hu)
    let p25 := fun hu => cl288 hu p24
    cl42 p20 p21 p25
  have cl594 : col 7 = 0 → col 8 ≠ 2 → col 1 ≠ 1 → col 40 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl247 a0 hu
    let p1 := of_not_ne (fun hu => cl34 p0 hu a1)
    let p2 := fun hu => cl269 p1 hu
    let p3 := fun hu => cl187 hu a0
    let p4 := of_not_ne (fun hu => cl6 p3 a2 hu)
    let p5 := fun hu => cl195 p4 hu
    cl162 a3 p2 p5
  have cl595 : col 42 ≠ 2 → col 7 ≠ 1 → col 2 ≠ 1 → col 43 ≠ 2 → col 26 ≠ 1 → col 4 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl379 a6 hu
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl398 p2 hu
    let p4 := fun hu => cl574 hu
    let p5 := of_not_ne (fun hu => cl146 hu p3 p4)
    let p6 := fun hu => cl346 hu p5
    let p7 := fun hu => cl376 hu p5
    let p8 := of_not_ne (fun hu => cl457 hu p6 p7)
    let p9 := fun hu => cl349 hu p8
    let p10 := fun hu => cl388 a6 hu
    let p11 := fun hu => cl592 hu a0 a2 p10
    let p12 := fun hu => cl385 a6 hu
    let p13 := fun hu => cl593 hu a4 a5 a6
    let p14 := of_not_ne (fun hu => cl142 p12 hu p13)
    let p15 := fun hu => cl191 hu p14
    let p16 := fun hu => cl594 hu p11 p15 p10
    let p17 := of_not_ne (fun hu => cl30 p16 a1 hu)
    let p18 := fun hu => cl252 p17 hu
    let p19 := of_not_ne (fun hu => cl74 p9 hu p18)
    let p20 := fun hu => cl329 hu p19
    let p21 := of_not_ne (fun hu => cl541 hu a3 a4 p20 a5 p17)
    let p22 := fun hu => cl382 a6 hu
    cl584 p21 a0 p20 p22
  have cl596 : col 7 ≠ 1 → col 43 = 1 → col 43 ≠ 2 → col 26 ≠ 1 → col 4 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl206 hu a1
    let p1 := of_not_ne (fun hu => cl595 hu a0 p0 a2 a3 a4 a5)
    let p2 := fun hu => cl204 hu p1
    let p3 := of_not_ne (fun hu => cl10 hu p0 p2)
    let p4 := fun hu => cl196 p3 hu
    let p5 := fun hu => cl388 a5 hu
    let p6 := fun hu => cl426 hu p1
    let p7 := of_not_ne (fun hu => cl162 p5 hu p6)
    let p8 := fun hu => cl269 hu p7
    let p9 := of_not_ne (fun hu => cl34 p4 p8 hu)
    let p10 := fun hu => cl249 hu p9
    let p11 := of_not_ne (fun hu => cl30 hu a0 p10)
    let p12 := fun hu => cl211 hu p11
    let p13 := fun hu => cl385 a5 hu
    let p14 := fun hu => cl593 hu a3 a4 a5
    let p15 := of_not_ne (fun hu => cl142 p13 hu p14)
    let p16 := fun hu => cl215 hu p15
    let p17 := of_not_ne (fun hu => cl14 p12 p16 hu)
    let p18 := fun hu => cl210 p17 hu
    let p19 := of_not_ne (fun hu => cl18 a4 hu p18)
    let p20 := fun hu => cl299 hu a1
    let p21 := fun hu => cl297 hu p1
    let p22 := of_not_ne (fun hu => cl46 hu p20 p21)
    let p23 := fun hu => cl280 hu p22
    let p24 := fun hu => cl253 p11 hu
    let p25 := fun hu => cl292 p22 hu
    let p26 := fun hu => cl382 a5 hu
    let p27 := fun hu => cl408 hu p1
    let p28 := of_not_ne (fun hu => cl118 p26 hu p27)
    let p29 := fun hu => cl332 hu p28
    let p30 := of_not_ne (fun hu => cl62 p25 p29 hu)
    let p31 := fun hu => cl336 p30 hu
    let p32 := of_not_ne (fun hu => cl122 p24 hu p31)
    let p33 := fun hu => cl287 hu p32
    let p34 := of_not_ne (fun hu => cl42 p23 p33 hu)
    let p35 := fun hu => cl285 p34 hu
    let p36 := fun hu => cl262 p11 hu
    let p37 := fun hu => cl187 hu p11
    cl506 p19 p14 p35 p29 p36 p24 p4 p37 p27
  have cl597 : col 43 = 1 → col 43 ≠ 2 → col 26 ≠ 1 → col 4 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl299 hu a0
    let p1 := of_not_ne (fun hu => cl596 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => cl206 hu a0
    let p3 := fun hu => cl379 a4 hu
    let p4 := fun hu => cl435 hu
    let p5 := of_not_ne (fun hu => cl110 p3 hu p4)
    let p6 := of_not_ne (fun hu => cl587 p1 hu p2 a1 a2 p5)
    let p7 := fun hu => cl388 a4 hu
    let p8 := of_not_ne (fun hu => cl592 p6 hu p2 p7)
    let p9 := fun hu => cl297 hu p8
    let p10 := of_not_ne (fun hu => cl46 hu p0 p9)
    let p11 := fun hu => cl292 p10 hu
    let p12 := fun hu => cl382 a4 hu
    let p13 := fun hu => cl408 hu p8
    let p14 := of_not_ne (fun hu => cl118 p12 hu p13)
    let p15 := fun hu => cl332 hu p14
    let p16 := of_not_ne (fun hu => cl62 p11 p15 hu)
    let p17 := fun hu => cl398 p5 hu
    let p18 := fun hu => cl574 hu
    let p19 := of_not_ne (fun hu => cl146 hu p17 p18)
    let p20 := fun hu => cl346 hu p19
    let p21 := fun hu => cl376 hu p19
    let p22 := of_not_ne (fun hu => cl457 hu p20 p21)
    let p23 := fun hu => cl349 hu p22
    let p24 := fun hu => cl251 p1 hu
    let p25 := of_not_ne (fun hu => cl74 p23 p24 hu)
    cl330 p16 p25
  have cl598 : col 42 = 2 → col 2 ≠ 1 → col 41 = 2 → col 15 ≠ 2 → col 39 ≠ 1 → col 30 ≠ 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl408 hu a0
    let p1 := of_not_ne (fun hu => cl118 a6 hu p0)
    let p2 := fun hu => cl332 hu p1
    let p3 := of_not_ne (fun hu => cl62 hu p2 a3)
    let p4 := fun hu => cl292 hu p3
    let p5 := fun hu => cl297 hu a0
    let p6 := of_not_ne (fun hu => cl46 p4 hu p5)
    let p7 := fun hu => cl281 hu p6
    let p8 := fun hu => cl334 p3 hu
    let p9 := of_not_ne (fun hu => cl122 p8 a5 hu)
    let p10 := fun hu => cl288 hu p9
    let p11 := of_not_ne (fun hu => cl42 hu p7 p10)
    let p12 := fun hu => cl289 p11 hu
    let p13 := fun hu => cl204 hu a0
    let p14 := of_not_ne (fun hu => cl10 hu a1 p13)
    let p15 := fun hu => cl205 p14 hu
    let p16 := fun hu => cl299 p6 hu
    let p17 := of_not_ne (fun hu => cl174 p15 p16 hu)
    let p18 := fun hu => cl480 hu a2 p0 p17
    cl158 p12 a4 p18
  have cl599 : col 2 ≠ 1 → col 7 = 1 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl254 a1 hu
    let p1 := fun hu => cl263 a1 hu
    let p2 := fun hu => cl379 a2 hu
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl110 p2 hu p3)
    let p5 := fun hu => cl395 p4 hu
    let p6 := fun hu => cl436 hu
    let p7 := of_not_ne (fun hu => cl130 hu p5 p6)
    let p8 := fun hu => cl361 hu p7
    let p9 := fun hu => cl439 hu
    let p10 := of_not_ne (fun hu => cl82 p8 hu p9)
    let p11 := fun hu => cl365 p10 hu
    let p12 := fun hu => cl353 hu p4
    let p13 := fun hu => cl398 p4 hu
    let p14 := fun hu => cl535 a1 hu
    let p15 := of_not_ne (fun hu => cl146 hu p13 p14)
    let p16 := fun hu => cl421 p15 hu
    let p17 := fun hu => cl260 a1 hu
    let p18 := of_not_ne (fun hu => cl150 p16 p17 hu)
    let p19 := fun hu => cl357 hu p18
    let p20 := of_not_ne (fun hu => cl78 hu p12 p19)
    let p21 := fun hu => cl316 hu p20
    let p22 := fun hu => cl358 p20 hu
    let p23 := fun hu => cl266 a1 hu
    let p24 := of_not_ne (fun hu => cl166 p22 p23 hu)
    let p25 := fun hu => cl346 hu p15
    let p26 := fun hu => cl376 hu p15
    let p27 := of_not_ne (fun hu => cl457 hu p25 p26)
    let p28 := fun hu => cl349 hu p27
    let p29 := fun hu => cl251 a1 hu
    let p30 := of_not_ne (fun hu => cl74 p28 p29 hu)
    let p31 := fun hu => cl330 hu p30
    let p32 := fun hu => cl382 a2 hu
    let p33 := fun hu => cl598 hu a0 p24 p31 p1 p0 p32
    let p34 := fun hu => cl388 a2 hu
    let p35 := fun hu => cl592 hu p33 a0 p34
    let p36 := fun hu => cl248 a1 hu
    let p37 := of_not_ne (fun hu => cl34 hu p36 p35)
    let p38 := fun hu => cl196 hu p37
    let p39 := of_not_ne (fun hu => cl10 p38 a0 hu)
    let p40 := fun hu => cl207 p39 hu
    let p41 := of_not_ne (fun hu => cl587 a1 p35 a0 p40 hu p4)
    let p42 := fun hu => cl320 hu p41
    let p43 := of_not_ne (fun hu => cl58 p21 p42 hu)
    let p44 := fun hu => cl327 p43 hu
    let p45 := of_not_ne (fun hu => cl154 hu p11 p44)
    let p46 := fun hu => cl220 hu p45
    let p47 := fun hu => cl218 hu p41
    let p48 := of_not_ne (fun hu => cl18 p46 p47 hu)
    let p49 := fun hu => cl225 p48 hu
    let p50 := of_not_ne (fun hu => cl158 hu p1 p49)
    let p51 := fun hu => cl289 hu p50
    let p52 := fun hu => cl284 hu p41
    let p53 := of_not_ne (fun hu => cl42 p51 p52 hu)
    let p54 := fun hu => cl288 p53 hu
    let p55 := of_not_ne (fun hu => cl122 hu p0 p54)
    let p56 := fun hu => cl334 hu p55
    let p57 := fun hu => cl107 hu p41
    let p58 := of_not_ne (fun hu => cl552 p53 p57 p40 hu)
    let p59 := fun hu => cl293 p58 hu
    cl62 p56 p59 p31
  have cl600 : col 43 ≠ 2 → col 43 ≠ 1 → col 31 ≠ 2 → col 41 ≠ 0 → col 15 ≠ 2 → col 39 ≠ 1 → col 30 ≠ 1 → col 27 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl395 a7 hu
    let p1 := fun hu => cl436 hu
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl361 hu p2
    let p4 := fun hu => cl439 hu
    let p5 := of_not_ne (fun hu => cl82 p3 hu p4)
    let p6 := fun hu => cl365 p5 hu
    let p7 := of_not_ne (fun hu => cl174 hu a1 a0)
    let p8 := fun hu => cl415 hu p7
    let p9 := of_not_ne (fun hu => cl126 p8 hu a2)
    let p10 := fun hu => cl353 hu a7
    let p11 := of_not_ne (fun hu => cl514 p9 p10 a3 hu)
    let p12 := fun hu => cl327 p11 hu
    let p13 := of_not_ne (fun hu => cl154 hu p6 p12)
    let p14 := fun hu => cl220 hu p13
    let p15 := of_not_ne (fun hu => cl586 p9 a3 a0 hu p10)
    let p16 := fun hu => cl218 hu p15
    let p17 := of_not_ne (fun hu => cl18 p14 p16 hu)
    let p18 := fun hu => cl225 p17 hu
    let p19 := of_not_ne (fun hu => cl158 hu a5 p18)
    let p20 := fun hu => cl289 hu p19
    let p21 := fun hu => cl284 hu p15
    let p22 := of_not_ne (fun hu => cl42 p20 p21 hu)
    let p23 := fun hu => cl288 p22 hu
    let p24 := of_not_ne (fun hu => cl122 hu a6 p23)
    let p25 := fun hu => cl334 hu p24
    let p26 := fun hu => cl391 hu p7
    let p27 := of_not_ne (fun hu => cl552 p22 p26 a0 hu)
    let p28 := fun hu => cl293 p27 hu
    cl62 p25 p28 a4
  have cl601 : col 10 = 0 → col 26 ≠ 2 → col 14 ≠ 0 → col 39 ≠ 1 → col 38 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl283 a0 hu
    let p1 := of_not_ne (fun hu => cl106 p0 hu a1)
    let p2 := fun hu => cl218 hu p1
    let p3 := fun hu => cl289 a0 hu
    let p4 := of_not_ne (fun hu => cl158 p3 a3 hu)
    let p5 := fun hu => cl225 hu p4
    let p6 := of_not_ne (fun hu => cl18 hu p2 p5)
    let p7 := fun hu => cl220 p6 hu
    let p8 := fun hu => cl320 hu p1
    let p9 := of_not_ne (fun hu => cl58 a2 p8 hu)
    let p10 := fun hu => cl327 p9 hu
    cl154 p7 a4 p10
  have cl602 : col 15 = 1 → col 11 ≠ 2 → col 42 ≠ 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl293 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu p0 a1)
    let p2 := fun hu => cl295 p1 hu
    let p3 := fun hu => cl332 a0 hu
    let p4 := of_not_ne (fun hu => cl118 a3 p3 hu)
    let p5 := fun hu => cl408 p4 hu
    cl170 p2 a2 p5
  have cl603 : col 7 = 1 → col 25 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl599 hu a0 a1)
    let p1 := fun hu => cl206 p0 hu
    let p2 := fun hu => cl379 a1 hu
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl110 p2 hu p3)
    let p5 := fun hu => cl353 hu p4
    let p6 := fun hu => cl398 p4 hu
    let p7 := fun hu => cl535 a0 hu
    let p8 := of_not_ne (fun hu => cl146 hu p6 p7)
    let p9 := fun hu => cl421 p8 hu
    let p10 := fun hu => cl260 a0 hu
    let p11 := of_not_ne (fun hu => cl150 p9 p10 hu)
    let p12 := fun hu => cl357 hu p11
    let p13 := of_not_ne (fun hu => cl78 hu p5 p12)
    let p14 := fun hu => cl358 p13 hu
    let p15 := fun hu => cl266 a0 hu
    let p16 := of_not_ne (fun hu => cl166 p14 p15 hu)
    let p17 := fun hu => cl414 hu p16
    let p18 := fun hu => cl346 hu p8
    let p19 := fun hu => cl376 hu p8
    let p20 := of_not_ne (fun hu => cl457 hu p18 p19)
    let p21 := fun hu => cl349 hu p20
    let p22 := fun hu => cl251 a0 hu
    let p23 := of_not_ne (fun hu => cl74 p21 p22 hu)
    let p24 := fun hu => cl330 hu p23
    let p25 := fun hu => cl263 a0 hu
    let p26 := fun hu => cl254 a0 hu
    let p27 := of_not_ne (fun hu => cl600 hu p1 p17 p14 p24 p25 p26 p4)
    let p28 := fun hu => cl393 hu p27
    let p29 := fun hu => cl316 hu p13
    let p30 := fun hu => cl395 p4 hu
    let p31 := fun hu => cl436 hu
    let p32 := of_not_ne (fun hu => cl130 hu p30 p31)
    let p33 := fun hu => cl361 hu p32
    let p34 := fun hu => cl439 hu
    let p35 := of_not_ne (fun hu => cl82 p33 hu p34)
    let p36 := fun hu => cl365 p35 hu
    let p37 := fun hu => cl601 hu p28 p29 p25 p36
    let p38 := fun hu => cl300 hu p27
    let p39 := fun hu => cl203 p0 hu
    let p40 := fun hu => cl382 a1 hu
    let p41 := fun hu => cl602 hu p38 p39 p40
    let p42 := of_not_ne (fun hu => cl62 hu p41 p24)
    let p43 := fun hu => cl292 hu p42
    let p44 := of_not_ne (fun hu => cl46 p43 hu p38)
    let p45 := fun hu => cl281 hu p44
    let p46 := fun hu => cl334 p42 hu
    let p47 := of_not_ne (fun hu => cl122 p46 p26 hu)
    let p48 := fun hu => cl288 hu p47
    cl42 p37 p45 p48
  have cl604 : col 39 = 0 → col 34 ≠ 1 → col 43 = 2 → col 25 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl223 hu a0
    let p1 := fun hu => cl262 hu a0
    let p2 := fun hu => cl603 hu a3
    let p3 := of_not_ne (fun hu => cl30 p1 p2 hu)
    let p4 := fun hu => cl258 p3 hu
    let p5 := of_not_ne (fun hu => cl138 hu a1 p4)
    let p6 := fun hu => cl409 hu p5
    let p7 := fun hu => cl417 hu a2
    let p8 := of_not_ne (fun hu => cl126 p6 hu p7)
    let p9 := fun hu => cl323 hu p8
    let p10 := fun hu => cl413 p8 hu
    let p11 := fun hu => cl267 p3 hu
    let p12 := of_not_ne (fun hu => cl166 hu p10 p11)
    let p13 := fun hu => cl358 hu p12
    let p14 := fun hu => cl379 a3 hu
    let p15 := fun hu => cl435 hu
    let p16 := of_not_ne (fun hu => cl110 p14 hu p15)
    let p17 := fun hu => cl353 hu p16
    let p18 := of_not_ne (fun hu => cl78 p13 p17 hu)
    let p19 := fun hu => cl318 hu p18
    let p20 := of_not_ne (fun hu => cl58 hu p9 p19)
    let p21 := fun hu => cl319 p20 hu
    let p22 := fun hu => cl393 hu a2
    let p23 := of_not_ne (fun hu => cl106 p21 hu p22)
    let p24 := fun hu => cl218 hu p23
    let p25 := fun hu => cl325 p20 hu
    let p26 := fun hu => cl395 p16 hu
    let p27 := fun hu => cl436 hu
    let p28 := of_not_ne (fun hu => cl130 hu p26 p27)
    let p29 := fun hu => cl361 hu p28
    let p30 := fun hu => cl439 hu
    let p31 := of_not_ne (fun hu => cl82 p29 hu p30)
    let p32 := fun hu => cl365 p31 hu
    let p33 := of_not_ne (fun hu => cl154 p25 p32 hu)
    let p34 := fun hu => cl222 hu p33
    cl18 p0 p24 p34
  have cl605 : col 14 = 0 → col 14 ≠ 2 → col 4 ≠ 1 → col 31 ≠ 2 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl325 a0 hu
    let p1 := fun hu => cl379 a4 hu
    let p2 := fun hu => cl435 hu
    let p3 := of_not_ne (fun hu => cl110 p1 hu p2)
    let p4 := fun hu => cl395 p3 hu
    let p5 := fun hu => cl436 hu
    let p6 := of_not_ne (fun hu => cl130 hu p4 p5)
    let p7 := fun hu => cl361 hu p6
    let p8 := fun hu => cl439 hu
    let p9 := of_not_ne (fun hu => cl82 p7 hu p8)
    let p10 := fun hu => cl365 p9 hu
    let p11 := of_not_ne (fun hu => cl154 p0 p10 hu)
    let p12 := fun hu => cl222 hu p11
    let p13 := of_not_ne (fun hu => cl18 hu a2 p12)
    let p14 := fun hu => cl208 hu p13
    let p15 := fun hu => cl385 a4 hu
    let p16 := fun hu => cl420 hu p11
    let p17 := of_not_ne (fun hu => cl142 p15 hu p16)
    let p18 := fun hu => cl215 hu p17
    let p19 := fun hu => cl322 a0 hu
    let p20 := of_not_ne (fun hu => cl126 p19 hu a3)
    let p21 := fun hu => cl353 hu p3
    let p22 := of_not_ne (fun hu => cl514 p20 p21 hu a1)
    let p23 := fun hu => cl265 hu p22
    let p24 := fun hu => cl603 hu a4
    let p25 := of_not_ne (fun hu => cl30 p23 p24 hu)
    let p26 := fun hu => cl213 hu p25
    cl14 p14 p18 p26
  have cl606 : col 14 = 1 → col 4 ≠ 1 → col 34 ≠ 1 → col 43 = 2 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl385 a4 hu
    let p1 := fun hu => cl320 a0 hu
    let p2 := fun hu => cl582 a3 hu p1 a4
    let p3 := of_not_ne (fun hu => cl142 p0 hu p2)
    let p4 := fun hu => cl215 hu p3
    let p5 := fun hu => cl393 hu a3
    let p6 := of_not_ne (fun hu => cl106 hu p1 p5)
    let p7 := fun hu => cl217 hu p6
    let p8 := of_not_ne (fun hu => cl18 p7 a1 hu)
    let p9 := fun hu => cl210 hu p8
    let p10 := of_not_ne (fun hu => cl14 hu p4 p9)
    let p11 := fun hu => cl603 hu a4
    let p12 := fun hu => cl323 a0 hu
    let p13 := fun hu => cl417 hu a3
    let p14 := of_not_ne (fun hu => cl126 hu p12 p13)
    let p15 := fun hu => cl409 p14 hu
    let p16 := of_not_ne (fun hu => cl138 p15 a2 hu)
    let p17 := fun hu => cl258 hu p16
    let p18 := of_not_ne (fun hu => cl30 hu p11 p17)
    cl211 p10 p18
  have cl607 : col 7 ≠ 2 → col 3 ≠ 2 → col 30 ≠ 2 → col 15 ≠ 1 → col 8 ≠ 1 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl603 hu a5
    let p1 := of_not_ne (fun hu => cl30 hu p0 a0)
    let p2 := fun hu => cl211 hu p1
    let p3 := fun hu => cl385 a5 hu
    let p4 := fun hu => cl581 a0 a2 a3 a4 hu a5
    let p5 := of_not_ne (fun hu => cl142 p3 hu p4)
    let p6 := fun hu => cl215 hu p5
    cl14 p2 p6 a1
  have cl608 : col 14 = 2 → col 4 ≠ 1 → col 30 ≠ 2 → col 15 ≠ 1 → col 34 ≠ 1 → col 8 ≠ 1 → col 31 ≠ 2 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl379 a7 hu
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl395 p2 hu
    let p4 := fun hu => cl436 hu
    let p5 := of_not_ne (fun hu => cl130 hu p3 p4)
    let p6 := fun hu => cl361 hu p5
    let p7 := fun hu => cl439 hu
    let p8 := of_not_ne (fun hu => cl82 p6 hu p7)
    let p9 := fun hu => cl365 p8 hu
    let p10 := fun hu => cl327 a0 hu
    let p11 := of_not_ne (fun hu => cl154 hu p9 p10)
    let p12 := fun hu => cl220 hu p11
    let p13 := of_not_ne (fun hu => cl18 p12 a1 hu)
    let p14 := fun hu => cl210 hu p13
    let p15 := of_not_ne (fun hu => cl607 hu p14 a2 a3 a5 a7)
    let p16 := fun hu => cl258 p15 hu
    let p17 := of_not_ne (fun hu => cl138 hu a4 p16)
    let p18 := fun hu => cl409 hu p17
    let p19 := fun hu => cl353 hu p2
    let p20 := fun hu => cl318 a0 hu
    let p21 := of_not_ne (fun hu => cl78 hu p19 p20)
    let p22 := fun hu => cl358 p21 hu
    let p23 := fun hu => cl267 p15 hu
    let p24 := of_not_ne (fun hu => cl166 p22 hu p23)
    let p25 := fun hu => cl413 hu p24
    cl126 p18 p25 a6
  have cl609 : col 10 = 2 → col 2 = 1 → col 43 = 2 → col 25 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl200 a1 hu
    let p1 := fun hu => cl604 hu p0 a2 a3
    let p2 := fun hu => cl291 a0 hu
    let p3 := of_not_ne (fun hu => cl158 p1 hu p2)
    let p4 := fun hu => cl224 hu p3
    let p5 := fun hu => cl606 hu p4 p0 a2 a3
    let p6 := fun hu => cl288 a0 hu
    let p7 := fun hu => cl282 a0 hu
    let p8 := fun hu => cl203 a1 hu
    let p9 := fun hu => cl382 a3 hu
    let p10 := fun hu => cl602 hu p7 p8 p9
    let p11 := fun hu => cl197 a1 hu
    let p12 := fun hu => cl417 hu a2
    let p13 := fun hu => cl608 hu p4 p6 p10 p0 p11 p12 a3
    let p14 := of_not_ne (fun hu => cl58 hu p5 p13)
    cl605 p14 p13 p4 p12 a3
  have cl610 : col 14 ≠ 2 → col 26 = 1 → col 31 ≠ 2 → col 25 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl218 hu a1
    let p1 := fun hu => cl605 hu a0 p0 a2 a3
    let p2 := fun hu => cl320 hu a1
    cl58 p1 p2 a0
  have cl611 : col 26 = 1 → col 15 ≠ 1 → col 34 ≠ 1 → col 8 ≠ 1 → col 31 ≠ 2 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl385 a5 hu
    let p1 := fun hu => cl603 hu a5
    let p2 := of_not_ne (fun hu => cl610 hu a0 a4 a5)
    let p3 := fun hu => cl218 hu a0
    let p4 := of_not_ne (fun hu => cl608 p2 p3 hu a1 a2 a3 a4 a5)
    let p5 := fun hu => cl255 hu p4
    let p6 := of_not_ne (fun hu => cl30 hu p1 p5)
    let p7 := fun hu => cl211 hu p6
    let p8 := fun hu => cl379 a5 hu
    let p9 := fun hu => cl435 hu
    let p10 := of_not_ne (fun hu => cl110 p8 hu p9)
    let p11 := fun hu => cl395 p10 hu
    let p12 := fun hu => cl436 hu
    let p13 := of_not_ne (fun hu => cl130 hu p11 p12)
    let p14 := fun hu => cl361 hu p13
    let p15 := fun hu => cl439 hu
    let p16 := of_not_ne (fun hu => cl82 p14 hu p15)
    let p17 := fun hu => cl365 p16 hu
    let p18 := fun hu => cl327 p2 hu
    let p19 := of_not_ne (fun hu => cl154 hu p17 p18)
    let p20 := fun hu => cl220 hu p19
    let p21 := of_not_ne (fun hu => cl18 p20 p3 hu)
    let p22 := fun hu => cl210 hu p21
    let p23 := of_not_ne (fun hu => cl14 p7 hu p22)
    let p24 := fun hu => cl215 p23 hu
    let p25 := fun hu => cl187 hu p6
    let p26 := fun hu => cl388 a5 hu
    let p27 := fun hu => cl247 p6 hu
    let p28 := of_not_ne (fun hu => cl34 p27 a3 hu)
    let p29 := fun hu => cl270 p28 hu
    let p30 := of_not_ne (fun hu => cl162 p26 hu p29)
    let p31 := fun hu => cl194 hu p30
    let p32 := of_not_ne (fun hu => cl6 p25 p31 hu)
    let p33 := fun hu => cl192 p32 hu
    cl142 p0 p24 p33
  have cl612 : col 2 = 1 → col 43 = 2 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl300 hu a1
    let p1 := fun hu => cl203 a0 hu
    let p2 := fun hu => cl382 a2 hu
    let p3 := fun hu => cl602 hu p0 p1 p2
    let p4 := fun hu => cl200 a0 hu
    let p5 := fun hu => cl197 a0 hu
    let p6 := fun hu => cl417 hu a1
    let p7 := fun hu => cl611 hu p3 p4 p5 p6 a2
    let p8 := fun hu => cl393 hu a1
    let p9 := of_not_ne (fun hu => cl106 hu p7 p8)
    let p10 := fun hu => cl217 hu p9
    let p11 := fun hu => cl604 hu p4 a1 a2
    let p12 := fun hu => cl283 hu p9
    let p13 := fun hu => cl609 hu a0 a1 a2
    let p14 := of_not_ne (fun hu => cl42 p12 hu p13)
    let p15 := fun hu => cl290 p14 hu
    let p16 := of_not_ne (fun hu => cl158 p11 p15 hu)
    let p17 := fun hu => cl225 hu p16
    let p18 := of_not_ne (fun hu => cl18 p10 hu p17)
    let p19 := fun hu => cl582 a1 hu p7 a2
    let p20 := fun hu => cl603 hu a2
    let p21 := fun hu => cl264 hu p16
    let p22 := of_not_ne (fun hu => cl30 hu p20 p21)
    let p23 := fun hu => cl253 p22 hu
    let p24 := fun hu => cl247 p22 hu
    let p25 := fun hu => cl187 hu p22
    let p26 := fun hu => cl281 p14 hu
    let p27 := of_not_ne (fun hu => cl46 hu p26 p0)
    let p28 := fun hu => cl292 p27 hu
    let p29 := of_not_ne (fun hu => cl62 p28 p3 hu)
    let p30 := fun hu => cl333 p29 hu
    cl506 p18 p19 p8 p3 p11 p23 p24 p25 p30
  have cl613 : col 8 ≠ 1 → col 30 ≠ 2 → col 15 ≠ 1 → col 43 = 2 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl612 hu a3 a4
    let p1 := fun hu => cl207 hu a3
    let p2 := of_not_ne (fun hu => cl10 hu p0 p1)
    let p3 := fun hu => cl196 p2 hu
    let p4 := of_not_ne (fun hu => cl34 p3 a0 hu)
    let p5 := fun hu => cl249 hu p4
    let p6 := fun hu => cl581 p5 a1 a2 a0 hu a4
    let p7 := fun hu => cl393 hu a3
    let p8 := fun hu => cl603 hu a4
    let p9 := of_not_ne (fun hu => cl30 hu p8 p5)
    let p10 := fun hu => cl262 p9 hu
    let p11 := fun hu => cl253 p9 hu
    let p12 := fun hu => cl187 hu p9
    let p13 := fun hu => cl388 a4 hu
    let p14 := of_not_ne (fun hu => cl592 p4 hu p0 p13)
    let p15 := fun hu => cl408 hu p14
    let p16 := fun hu => cl506 hu p6 p7 a2 p10 p11 p3 p12 p15
    let p17 := of_not_ne (fun hu => cl607 p5 hu a1 a2 a0 a4)
    let p18 := fun hu => cl210 p17 hu
    let p19 := of_not_ne (fun hu => cl18 hu p16 p18)
    let p20 := fun hu => cl217 p19 hu
    let p21 := fun hu => cl16 hu p17
    let p22 := fun hu => cl509 p6 hu p7 a2 p10 p11 p3 p21 p12 p15
    let p23 := fun hu => cl379 a4 hu
    let p24 := fun hu => cl435 hu
    let p25 := of_not_ne (fun hu => cl110 p23 hu p24)
    let p26 := fun hu => cl395 p25 hu
    let p27 := fun hu => cl436 hu
    let p28 := of_not_ne (fun hu => cl130 hu p26 p27)
    let p29 := fun hu => cl361 hu p28
    let p30 := fun hu => cl439 hu
    let p31 := of_not_ne (fun hu => cl82 p29 hu p30)
    let p32 := fun hu => cl365 p31 hu
    let p33 := of_not_ne (fun hu => cl154 p22 p32 hu)
    let p34 := fun hu => cl327 hu p33
    let p35 := fun hu => cl417 hu a3
    let p36 := fun hu => cl610 p34 hu p35 a4
    cl106 p20 p36 p7
  have cl614 : col 42 ≠ 2 → col 15 ≠ 1 → col 42 ≠ 0 → col 11 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl584 hu a0 a1 a4
    let p1 := of_not_ne (fun hu => cl170 a2 hu a0)
    let p2 := fun hu => cl296 hu p1
    cl46 p0 p2 a3
  have cl615 : col 15 ≠ 1 → col 43 = 2 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl388 a2 hu
    let p1 := fun hu => cl612 hu a1 a2
    let p2 := fun hu => cl207 hu a1
    let p3 := of_not_ne (fun hu => cl10 hu p1 p2)
    let p4 := fun hu => cl202 p3 hu
    let p5 := fun hu => cl300 hu a1
    let p6 := fun hu => cl382 a2 hu
    let p7 := of_not_ne (fun hu => cl614 hu a0 p4 p5 p6)
    let p8 := fun hu => cl426 hu p7
    let p9 := of_not_ne (fun hu => cl162 p0 hu p8)
    let p10 := fun hu => cl269 hu p9
    let p11 := of_not_ne (fun hu => cl613 p10 hu a0 a1 a2)
    let p12 := fun hu => cl336 hu p11
    let p13 := of_not_ne (fun hu => cl62 hu a0 p12)
    let p14 := fun hu => cl292 hu p13
    let p15 := of_not_ne (fun hu => cl46 p14 hu p5)
    let p16 := fun hu => cl281 hu p15
    let p17 := fun hu => cl288 hu p11
    let p18 := of_not_ne (fun hu => cl42 hu p16 p17)
    let p19 := fun hu => cl283 p18 hu
    let p20 := fun hu => cl603 hu a2
    let p21 := fun hu => cl196 p3 hu
    let p22 := of_not_ne (fun hu => cl34 p21 p10 hu)
    let p23 := fun hu => cl249 hu p22
    let p24 := of_not_ne (fun hu => cl30 hu p20 p23)
    let p25 := fun hu => cl187 hu p24
    let p26 := fun hu => cl194 hu p9
    let p27 := of_not_ne (fun hu => cl6 p25 p26 hu)
    let p28 := fun hu => cl192 p27 hu
    let p29 := fun hu => cl393 hu a1
    let p30 := fun hu => cl262 p24 hu
    let p31 := fun hu => cl124 hu p11
    let p32 := fun hu => cl211 hu p24
    let p33 := fun hu => cl408 hu p7
    let p34 := fun hu => cl509 p28 hu p29 a0 p30 p31 p21 p32 p25 p33
    let p35 := fun hu => cl379 a2 hu
    let p36 := fun hu => cl435 hu
    let p37 := of_not_ne (fun hu => cl110 p35 hu p36)
    let p38 := fun hu => cl395 p37 hu
    let p39 := fun hu => cl436 hu
    let p40 := of_not_ne (fun hu => cl130 hu p38 p39)
    let p41 := fun hu => cl361 hu p40
    let p42 := fun hu => cl439 hu
    let p43 := of_not_ne (fun hu => cl82 p41 hu p42)
    let p44 := fun hu => cl365 p43 hu
    let p45 := of_not_ne (fun hu => cl154 p34 p44 hu)
    let p46 := fun hu => cl327 hu p45
    let p47 := fun hu => cl417 hu a1
    let p48 := fun hu => cl610 p46 hu p47 a2
    cl106 p19 p48 p29
  have cl616 : col 43 = 2 → col 25 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl615 hu a0 a1)
    let p1 := fun hu => cl300 hu a0
    let p2 := fun hu => cl382 a1 hu
    let p3 := of_not_ne (fun hu => cl602 p0 p1 hu p2)
    let p4 := fun hu => cl173 p3 hu
    let p5 := fun hu => cl612 hu a0 a1
    let p6 := fun hu => cl388 a1 hu
    let p7 := fun hu => cl592 hu p4 p5 p6
    let p8 := fun hu => cl385 a1 hu
    let p9 := fun hu => cl207 hu a0
    let p10 := of_not_ne (fun hu => cl10 hu p5 p9)
    let p11 := fun hu => cl196 p10 hu
    let p12 := fun hu => cl293 hu p0
    let p13 := of_not_ne (fun hu => cl46 hu p12 p1)
    let p14 := fun hu => cl280 hu p13
    let p15 := fun hu => cl576 p3 p11 p14 p1 hu a1
    let p16 := of_not_ne (fun hu => cl142 p8 hu p15)
    let p17 := fun hu => cl191 hu p16
    let p18 := fun hu => cl594 hu p7 p17 p6
    let p19 := fun hu => cl603 hu a1
    let p20 := of_not_ne (fun hu => cl30 p18 p19 hu)
    let p21 := fun hu => cl379 a1 hu
    let p22 := fun hu => cl435 hu
    let p23 := of_not_ne (fun hu => cl110 p21 hu p22)
    let p24 := fun hu => cl398 p23 hu
    let p25 := fun hu => cl574 hu
    let p26 := of_not_ne (fun hu => cl146 hu p24 p25)
    let p27 := fun hu => cl346 hu p26
    let p28 := fun hu => cl376 hu p26
    let p29 := of_not_ne (fun hu => cl457 hu p27 p28)
    let p30 := fun hu => cl349 hu p29
    let p31 := fun hu => cl329 p0 hu
    let p32 := of_not_ne (fun hu => cl74 p30 p31 hu)
    cl252 p20 p32
  have cl617 : col 11 ≠ 2 → col 15 = 1 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl382 a2 hu
    let p1 := of_not_ne (fun hu => cl602 a1 a0 hu p0)
    let p2 := fun hu => cl173 p1 hu
    let p3 := fun hu => cl203 hu p1
    let p4 := fun hu => cl388 a2 hu
    let p5 := fun hu => cl592 hu p2 p3 p4
    let p6 := fun hu => cl385 a2 hu
    let p7 := fun hu => cl103 a2 hu
    let p8 := fun hu => cl603 hu a2
    let p9 := fun hu => cl616 hu a2
    let p10 := fun hu => cl293 hu a1
    let p11 := of_not_ne (fun hu => cl46 hu p10 a0)
    let p12 := fun hu => cl298 p11 hu
    let p13 := of_not_ne (fun hu => cl174 p12 hu p9)
    let p14 := fun hu => cl392 hu p13
    let p15 := of_not_ne (fun hu => cl595 p2 p8 p3 p9 p14 hu a2)
    let p16 := fun hu => cl20 p15 hu
    let p17 := fun hu => cl208 hu p15
    let p18 := fun hu => cl513 hu p7 p16 p17
    let p19 := of_not_ne (fun hu => cl142 p6 hu p18)
    let p20 := fun hu => cl191 hu p19
    let p21 := fun hu => cl594 hu p5 p20 p4
    let p22 := fun hu => cl379 a2 hu
    let p23 := fun hu => cl435 hu
    let p24 := of_not_ne (fun hu => cl110 p22 hu p23)
    let p25 := fun hu => cl398 p24 hu
    let p26 := fun hu => cl574 hu
    let p27 := of_not_ne (fun hu => cl146 hu p25 p26)
    let p28 := fun hu => cl346 hu p27
    let p29 := fun hu => cl376 hu p27
    let p30 := of_not_ne (fun hu => cl457 hu p28 p29)
    let p31 := fun hu => cl349 hu p30
    let p32 := fun hu => cl329 a1 hu
    let p33 := of_not_ne (fun hu => cl74 p31 p32 hu)
    let p34 := fun hu => cl252 hu p33
    cl30 p21 p8 p34
  have cl618 : col 35 = 1 → col 15 = 1 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl616 hu a2
    let p1 := fun hu => cl603 hu a2
    let p2 := fun hu => cl379 a2 hu
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl110 p2 hu p3)
    let p5 := fun hu => cl398 p4 hu
    let p6 := fun hu => cl145 a0 hu
    let p7 := fun hu => cl573 p6 hu
    let p8 := of_not_ne (fun hu => cl146 hu p5 p7)
    let p9 := fun hu => cl346 hu p8
    let p10 := fun hu => cl376 hu p8
    let p11 := of_not_ne (fun hu => cl457 hu p9 p10)
    let p12 := fun hu => cl349 hu p11
    let p13 := fun hu => cl329 a1 hu
    let p14 := of_not_ne (fun hu => cl74 p12 p13 hu)
    let p15 := fun hu => cl252 hu p14
    let p16 := of_not_ne (fun hu => cl30 hu p1 p15)
    let p17 := fun hu => cl191 hu a0
    let p18 := fun hu => cl388 a2 hu
    let p19 := of_not_ne (fun hu => cl594 p16 hu p17 p18)
    let p20 := of_not_ne (fun hu => cl617 hu a1 a2)
    let p21 := fun hu => cl297 p20 hu
    let p22 := of_not_ne (fun hu => cl592 p19 p21 hu p18)
    let p23 := fun hu => cl206 p22 hu
    let p24 := fun hu => cl256 p16 hu
    let p25 := fun hu => cl200 p22 hu
    let p26 := of_not_ne (fun hu => cl138 p24 p25 hu)
    let p27 := fun hu => cl411 hu p26
    let p28 := fun hu => cl265 p16 hu
    let p29 := fun hu => cl65 a1 hu
    let p30 := fun hu => cl335 a1 hu
    let p31 := of_not_ne (fun hu => cl600 p0 p23 p27 p28 p29 hu p30 p4)
    let p32 := fun hu => cl224 hu p31
    let p33 := fun hu => cl211 hu p16
    let p34 := fun hu => cl215 hu a0
    let p35 := of_not_ne (fun hu => cl14 p33 p34 hu)
    let p36 := fun hu => cl210 p35 hu
    let p37 := of_not_ne (fun hu => cl18 hu p32 p36)
    let p38 := fun hu => cl220 p37 hu
    let p39 := fun hu => cl419 a0 hu
    let p40 := of_not_ne (fun hu => cl174 hu p23 p0)
    let p41 := fun hu => cl415 hu p40
    let p42 := of_not_ne (fun hu => cl126 p41 hu p27)
    let p43 := fun hu => cl353 hu p4
    let p44 := of_not_ne (fun hu => cl514 p42 p43 p28 hu)
    let p45 := fun hu => cl327 p44 hu
    cl154 p38 p39 p45
  have cl619 : col 15 = 1 → col 25 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl603 hu a1
    let p1 := fun hu => cl379 a1 hu
    let p2 := fun hu => cl435 hu
    let p3 := of_not_ne (fun hu => cl110 p1 hu p2)
    let p4 := fun hu => cl398 p3 hu
    let p5 := fun hu => cl574 hu
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl346 hu p6
    let p8 := fun hu => cl376 hu p6
    let p9 := of_not_ne (fun hu => cl457 hu p7 p8)
    let p10 := fun hu => cl349 hu p9
    let p11 := fun hu => cl329 a0 hu
    let p12 := of_not_ne (fun hu => cl74 p10 p11 hu)
    let p13 := fun hu => cl252 hu p12
    let p14 := of_not_ne (fun hu => cl30 hu p0 p13)
    let p15 := fun hu => cl256 p14 hu
    let p16 := fun hu => cl385 a1 hu
    let p17 := fun hu => cl618 hu a0 a1
    let p18 := of_not_ne (fun hu => cl142 p16 p17 hu)
    let p19 := fun hu => cl395 p3 hu
    let p20 := fun hu => cl436 hu
    let p21 := of_not_ne (fun hu => cl130 hu p19 p20)
    let p22 := fun hu => cl361 hu p21
    let p23 := fun hu => cl439 hu
    let p24 := of_not_ne (fun hu => cl82 p22 hu p23)
    let p25 := fun hu => cl365 p24 hu
    let p26 := fun hu => cl420 p18 hu
    let p27 := of_not_ne (fun hu => cl154 hu p25 p26)
    let p28 := fun hu => cl220 hu p27
    let p29 := of_not_ne (fun hu => cl593 p18 hu p28 a1)
    let p30 := fun hu => cl392 p29 hu
    let p31 := fun hu => cl616 hu a1
    let p32 := of_not_ne (fun hu => cl174 hu p30 p31)
    let p33 := fun hu => cl415 hu p32
    let p34 := fun hu => cl325 hu p27
    let p35 := fun hu => cl320 hu p29
    let p36 := of_not_ne (fun hu => cl58 p34 p35 hu)
    let p37 := fun hu => cl324 p36 hu
    let p38 := of_not_ne (fun hu => cl126 p33 hu p37)
    let p39 := fun hu => cl410 p38 hu
    let p40 := of_not_ne (fun hu => cl138 p15 p39 hu)
    let p41 := fun hu => cl201 hu p40
    let p42 := fun hu => cl247 p14 hu
    let p43 := fun hu => cl388 a1 hu
    let p44 := fun hu => cl187 hu p14
    let p45 := fun hu => cl192 hu p18
    let p46 := of_not_ne (fun hu => cl6 p44 hu p45)
    let p47 := fun hu => cl194 p46 hu
    let p48 := of_not_ne (fun hu => cl162 p43 p47 hu)
    let p49 := fun hu => cl270 hu p48
    let p50 := of_not_ne (fun hu => cl34 p42 hu p49)
    let p51 := fun hu => cl197 hu p50
    cl531 p41 p31 p51 p33 p39
  have cl620 : col 35 = 2 → col 7 = 0 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl103 a2 hu
    let p1 := fun hu => cl211 hu a1
    let p2 := of_not_ne (fun hu => cl513 a0 p0 hu p1)
    let p3 := fun hu => cl20 hu p2
    let p4 := of_not_ne (fun hu => cl593 a0 hu p3 a2)
    let p5 := fun hu => cl392 p4 hu
    let p6 := fun hu => cl616 hu a2
    let p7 := of_not_ne (fun hu => cl174 hu p5 p6)
    let p8 := fun hu => cl415 hu p7
    let p9 := fun hu => cl256 a1 hu
    let p10 := fun hu => cl205 hu p7
    let p11 := fun hu => cl247 a1 hu
    let p12 := fun hu => cl388 a2 hu
    let p13 := fun hu => cl187 hu a1
    let p14 := fun hu => cl192 hu a0
    let p15 := of_not_ne (fun hu => cl6 p13 hu p14)
    let p16 := fun hu => cl194 p15 hu
    let p17 := of_not_ne (fun hu => cl162 p12 p16 hu)
    let p18 := fun hu => cl270 hu p17
    let p19 := of_not_ne (fun hu => cl34 p11 hu p18)
    let p20 := fun hu => cl197 hu p19
    let p21 := of_not_ne (fun hu => cl10 p10 p20 hu)
    let p22 := fun hu => cl201 p21 hu
    let p23 := of_not_ne (fun hu => cl138 p9 hu p22)
    let p24 := fun hu => cl410 hu p23
    let p25 := fun hu => cl379 a2 hu
    let p26 := fun hu => cl435 hu
    let p27 := of_not_ne (fun hu => cl110 p25 hu p26)
    let p28 := fun hu => cl395 p27 hu
    let p29 := fun hu => cl436 hu
    let p30 := of_not_ne (fun hu => cl130 hu p28 p29)
    let p31 := fun hu => cl361 hu p30
    let p32 := fun hu => cl439 hu
    let p33 := of_not_ne (fun hu => cl82 p31 hu p32)
    let p34 := fun hu => cl365 p33 hu
    let p35 := fun hu => cl420 a0 hu
    let p36 := of_not_ne (fun hu => cl154 hu p34 p35)
    let p37 := fun hu => cl325 hu p36
    let p38 := fun hu => cl320 hu p4
    let p39 := of_not_ne (fun hu => cl58 p37 p38 hu)
    let p40 := fun hu => cl324 p39 hu
    cl126 p8 p24 p40
  have cl621 : col 2 ≠ 1 → col 7 = 0 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl253 a1 hu
    let p1 := fun hu => cl385 a2 hu
    let p2 := fun hu => cl620 hu a1 a2
    let p3 := of_not_ne (fun hu => cl142 p1 hu p2)
    let p4 := fun hu => cl191 hu p3
    let p5 := fun hu => cl388 a2 hu
    let p6 := of_not_ne (fun hu => cl594 a1 hu p4 p5)
    let p7 := fun hu => cl198 hu p6
    let p8 := of_not_ne (fun hu => cl10 hu a0 p7)
    let p9 := fun hu => cl205 p8 hu
    let p10 := fun hu => cl616 hu a2
    let p11 := of_not_ne (fun hu => cl174 p9 hu p10)
    let p12 := fun hu => cl299 hu p11
    let p13 := of_not_ne (fun hu => cl592 p6 hu a0 p5)
    let p14 := fun hu => cl297 hu p13
    let p15 := of_not_ne (fun hu => cl46 hu p12 p14)
    let p16 := fun hu => cl280 hu p15
    let p17 := fun hu => cl392 hu p11
    let p18 := of_not_ne (fun hu => cl597 p11 p10 p17 hu a2)
    let p19 := fun hu => cl217 p18 hu
    let p20 := fun hu => cl552 hu p19 p10 p12
    let p21 := of_not_ne (fun hu => cl42 p16 hu p20)
    let p22 := fun hu => cl287 p21 hu
    let p23 := fun hu => cl292 p15 hu
    let p24 := fun hu => cl619 hu a2
    let p25 := of_not_ne (fun hu => cl62 p23 p24 hu)
    let p26 := fun hu => cl336 p25 hu
    cl122 p0 p22 p26
  have cl622 : col 7 = 0 → col 25 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl621 hu a0 a1)
    let p1 := fun hu => cl206 p0 hu
    let p2 := fun hu => cl616 hu a1
    let p3 := of_not_ne (fun hu => cl174 hu p1 p2)
    let p4 := fun hu => cl415 hu p3
    let p5 := fun hu => cl256 a0 hu
    let p6 := fun hu => cl200 p0 hu
    let p7 := of_not_ne (fun hu => cl138 p5 p6 hu)
    let p8 := fun hu => cl411 hu p7
    let p9 := of_not_ne (fun hu => cl126 p4 hu p8)
    let p10 := fun hu => cl379 a1 hu
    let p11 := fun hu => cl435 hu
    let p12 := of_not_ne (fun hu => cl110 p10 hu p11)
    let p13 := fun hu => cl353 hu p12
    let p14 := fun hu => cl265 a0 hu
    let p15 := fun hu => cl391 hu p3
    let p16 := fun hu => cl619 hu a1
    let p17 := fun hu => cl197 p0 hu
    let p18 := fun hu => cl611 hu p16 p6 p17 p8 a1
    let p19 := of_not_ne (fun hu => cl106 p15 p18 hu)
    let p20 := fun hu => cl321 hu p19
    cl514 p9 p13 p14 p20
  have cl623 : col 4 = 0 → col 25 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl208 hu a0
    let p1 := fun hu => cl385 a1 hu
    let p2 := fun hu => cl103 a1 hu
    let p3 := fun hu => cl20 a0 hu
    let p4 := fun hu => cl513 hu p2 p3 p0
    let p5 := of_not_ne (fun hu => cl142 p1 hu p4)
    let p6 := fun hu => cl215 hu p5
    let p7 := fun hu => cl622 hu a1
    let p8 := fun hu => cl603 hu a1
    let p9 := of_not_ne (fun hu => cl30 p7 p8 hu)
    let p10 := fun hu => cl213 hu p9
    cl14 p0 p6 p10
  have cl625 : col 26 = 1 → col 25 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl379 a1 hu
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl353 hu p2
    let p4 := fun hu => cl395 p2 hu
    let p5 := fun hu => cl436 hu
    let p6 := of_not_ne (fun hu => cl130 hu p4 p5)
    let p7 := fun hu => cl361 hu p6
    let p8 := fun hu => cl439 hu
    let p9 := of_not_ne (fun hu => cl82 p7 hu p8)
    let p10 := fun hu => cl365 p9 hu
    let p11 := fun hu => cl623 hu a1
    let p12 := fun hu => cl218 hu a0
    let p13 := of_not_ne (fun hu => cl18 p11 p12 hu)
    let p14 := fun hu => cl222 p13 hu
    let p15 := of_not_ne (fun hu => cl154 hu p10 p14)
    let p16 := fun hu => cl325 hu p15
    let p17 := fun hu => cl320 hu a0
    let p18 := of_not_ne (fun hu => cl58 p16 p17 hu)
    let p19 := fun hu => cl318 p18 hu
    let p20 := of_not_ne (fun hu => cl78 hu p3 p19)
    let p21 := fun hu => cl358 p20 hu
    let p22 := fun hu => cl392 a0 hu
    let p23 := fun hu => cl616 hu a1
    let p24 := of_not_ne (fun hu => cl174 hu p22 p23)
    let p25 := fun hu => cl415 hu p24
    let p26 := fun hu => cl324 p18 hu
    let p27 := of_not_ne (fun hu => cl126 p25 hu p26)
    let p28 := fun hu => cl413 p27 hu
    let p29 := fun hu => cl622 hu a1
    let p30 := fun hu => cl603 hu a1
    let p31 := of_not_ne (fun hu => cl30 p29 p30 hu)
    let p32 := fun hu => cl267 p31 hu
    cl166 p21 p28 p32
  have cl626 : col 25 = 0 → False := fun a0 =>
    let p0 := fun hu => cl616 hu a0
    let p1 := fun hu => cl625 hu a0
    let p2 := fun hu => cl619 hu a0
    let p3 := fun hu => cl623 hu a0
    let p4 := fun hu => cl622 hu a0
    let p5 := fun hu => cl603 hu a0
    let p6 := of_not_ne (fun hu => cl30 p4 p5 hu)
    let p7 := of_not_ne (fun hu => cl541 hu p0 p1 p2 p3 p6)
    let p8 := fun hu => cl597 hu p0 p1 p3 a0
    let p9 := of_not_ne (fun hu => cl174 hu p8 p0)
    cl298 p7 p9
  have cl627 : col 38 ≠ 1 → col 14 = 2 → col 41 ≠ 0 → col 4 = 2 → col 4 ≠ 0 → col 26 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl219 a3 hu
    let p1 := of_not_ne (fun hu => cl106 hu a5 p0)
    let p2 := fun hu => cl391 p1 hu
    let p3 := of_not_ne (fun hu => cl174 p2 hu a6)
    let p4 := fun hu => cl206 hu p3
    let p5 := fun hu => cl210 hu a3
    let p6 := fun hu => cl555 hu a4 a0 p5
    let p7 := fun hu => cl626 hu
    let p8 := fun hu => cl556 hu a0 p7
    let p9 := of_not_ne (fun hu => cl142 p6 hu p8)
    let p10 := fun hu => cl215 hu p9
    let p11 := of_not_ne (fun hu => cl14 hu p10 p5)
    let p12 := fun hu => cl211 p11 hu
    let p13 := fun hu => cl386 hu p9
    let p14 := of_not_ne (fun hu => cl102 p7 p13 hu)
    let p15 := fun hu => cl384 p14 hu
    let p16 := fun hu => cl495 hu a1 p15
    let p17 := of_not_ne (fun hu => cl30 p12 hu p16)
    let p18 := fun hu => cl222 a3 hu
    let p19 := of_not_ne (fun hu => cl154 hu a0 p18)
    let p20 := fun hu => cl364 hu p19
    let p21 := fun hu => cl439 hu
    let p22 := of_not_ne (fun hu => cl82 p20 hu p21)
    let p23 := fun hu => cl362 p22 hu
    let p24 := fun hu => cl436 hu
    let p25 := of_not_ne (fun hu => cl130 hu p23 p24)
    let p26 := fun hu => cl394 hu p25
    let p27 := fun hu => cl435 hu
    let p28 := of_not_ne (fun hu => cl110 p26 hu p27)
    let p29 := of_not_ne (fun hu => cl587 p17 hu p4 a6 a5 p28)
    let p30 := fun hu => cl198 hu p29
    let p31 := of_not_ne (fun hu => cl10 hu p4 p30)
    let p32 := fun hu => cl202 p31 hu
    let p33 := fun hu => cl398 p28 hu
    let p34 := fun hu => cl504 a1 hu
    let p35 := of_not_ne (fun hu => cl146 hu p33 p34)
    let p36 := fun hu => cl403 hu p35
    let p37 := of_not_ne (fun hu => cl118 p36 hu p15)
    let p38 := fun hu => cl407 p37 hu
    let p39 := fun hu => cl266 p17 hu
    let p40 := of_not_ne (fun hu => cl166 a2 p39 hu)
    let p41 := fun hu => cl191 hu p9
    let p42 := of_not_ne (fun hu => cl484 p35 p5 hu p18 p41 p16)
    let p43 := fun hu => cl330 hu p42
    let p44 := fun hu => cl263 p17 hu
    let p45 := fun hu => cl254 p17 hu
    let p46 := fun hu => cl598 hu p4 p40 p43 p44 p45 p36
    cl170 p32 p38 p46
  have cl628 : col 7 = 0 → col 18 ≠ 1 → col 11 ≠ 1 → col 10 ≠ 0 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl262 a0 hu
    let p1 := of_not_ne (fun hu => cl158 p0 hu a4)
    let p2 := fun hu => cl290 hu p1
    let p3 := of_not_ne (fun hu => cl42 a3 p2 hu)
    let p4 := fun hu => cl282 p3 hu
    let p5 := of_not_ne (fun hu => cl46 hu a2 p4)
    let p6 := fun hu => cl292 p5 hu
    let p7 := fun hu => cl253 a0 hu
    let p8 := fun hu => cl288 p3 hu
    let p9 := of_not_ne (fun hu => cl122 p7 hu p8)
    let p10 := fun hu => cl335 hu p9
    let p11 := fun hu => cl250 a0 hu
    let p12 := of_not_ne (fun hu => cl74 p11 a1 hu)
    let p13 := fun hu => cl330 hu p12
    cl62 p6 p10 p13
  have cl629 : col 14 = 2 → col 31 = 0 → col 4 = 2 → col 4 ≠ 0 → col 26 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl415 a1 hu
    let p1 := of_not_ne (fun hu => cl174 p0 hu a5)
    let p2 := fun hu => cl206 hu p1
    let p3 := fun hu => cl409 a1 hu
    let p4 := fun hu => cl412 a1 hu
    let p5 := of_not_ne (fun hu => cl627 hu a0 p4 a2 a3 a4 a5)
    let p6 := fun hu => cl365 hu p5
    let p7 := fun hu => cl439 hu
    let p8 := of_not_ne (fun hu => cl82 hu p6 p7)
    let p9 := fun hu => cl361 p8 hu
    let p10 := fun hu => cl436 hu
    let p11 := of_not_ne (fun hu => cl130 p9 hu p10)
    let p12 := fun hu => cl395 hu p11
    let p13 := fun hu => cl435 hu
    let p14 := of_not_ne (fun hu => cl110 hu p12 p13)
    let p15 := fun hu => cl397 p14 hu
    let p16 := fun hu => cl504 a0 hu
    let p17 := of_not_ne (fun hu => cl146 p15 hu p16)
    let p18 := fun hu => cl347 hu p17
    let p19 := fun hu => cl377 hu p17
    let p20 := of_not_ne (fun hu => cl448 hu p18 p19)
    let p21 := fun hu => cl350 hu p20
    let p22 := fun hu => cl299 hu p1
    let p23 := fun hu => cl225 a2 hu
    let p24 := fun hu => cl561 hu a4 a3 p23
    let p25 := fun hu => cl628 hu p21 p22 p24 p23
    let p26 := fun hu => cl352 hu p14
    let p27 := fun hu => cl318 a0 hu
    let p28 := of_not_ne (fun hu => cl78 p26 hu p27)
    let p29 := fun hu => cl359 p28 hu
    let p30 := of_not_ne (fun hu => cl166 p4 p29 hu)
    let p31 := fun hu => cl267 hu p30
    let p32 := of_not_ne (fun hu => cl30 p25 hu p31)
    let p33 := fun hu => cl257 p32 hu
    let p34 := of_not_ne (fun hu => cl138 p3 p33 hu)
    let p35 := fun hu => cl201 hu p34
    let p36 := of_not_ne (fun hu => cl10 hu p2 p35)
    let p37 := fun hu => cl196 p36 hu
    let p38 := fun hu => cl248 p32 hu
    let p39 := of_not_ne (fun hu => cl34 p37 p38 hu)
    let p40 := fun hu => cl188 hu p32
    let p41 := fun hu => cl155 hu p5
    let p42 := fun hu => cl212 hu p32
    let p43 := of_not_ne (fun hu => cl523 a2 p41 hu p42)
    let p44 := fun hu => cl192 hu p43
    let p45 := of_not_ne (fun hu => cl6 hu p40 p44)
    let p46 := fun hu => cl193 p45 hu
    let p47 := fun hu => cl419 hu p5
    let p48 := fun hu => cl626 hu
    let p49 := fun hu => cl493 hu p47 p48 p44
    let p50 := of_not_ne (fun hu => cl162 p46 p49 hu)
    cl270 p39 p50
  have cl630 : col 7 ≠ 2 → col 42 ≠ 1 → col 27 = 1 → col 7 ≠ 0 → col 1 ≠ 1 → col 41 ≠ 0 → col 4 = 2 → col 26 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl30 a3 hu a0)
    let p1 := fun hu => cl219 a6 hu
    let p2 := of_not_ne (fun hu => cl106 hu a7 p1)
    let p3 := fun hu => cl391 p2 hu
    let p4 := of_not_ne (fun hu => cl174 p3 hu a8)
    let p5 := fun hu => cl206 hu p4
    let p6 := of_not_ne (fun hu => cl587 p0 hu p5 a8 a7 a2)
    let p7 := fun hu => cl266 p0 hu
    let p8 := of_not_ne (fun hu => cl166 a5 p7 hu)
    let p9 := fun hu => cl398 a2 hu
    let p10 := fun hu => cl535 p0 hu
    let p11 := of_not_ne (fun hu => cl146 hu p9 p10)
    let p12 := fun hu => cl210 hu a6
    let p13 := fun hu => cl222 a6 hu
    let p14 := of_not_ne (fun hu => cl484 p11 p12 hu p13 a4 a0)
    let p15 := fun hu => cl330 hu p14
    let p16 := fun hu => cl263 p0 hu
    let p17 := fun hu => cl254 p0 hu
    let p18 := fun hu => cl403 hu p11
    let p19 := fun hu => cl598 hu p5 p8 p15 p16 p17 p18
    let p20 := of_not_ne (fun hu => cl170 hu a1 p19)
    let p21 := fun hu => cl424 hu p20
    cl592 p6 p19 p5 p21
  have cl631 : col 31 = 0 → col 4 = 2 → col 4 ≠ 0 → col 26 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl415 a0 hu
    let p1 := of_not_ne (fun hu => cl174 p0 hu a4)
    let p2 := fun hu => cl206 hu p1
    let p3 := fun hu => cl322 hu a0
    let p4 := fun hu => cl629 hu a0 a1 a2 a3 a4
    let p5 := of_not_ne (fun hu => cl58 p3 hu p4)
    let p6 := fun hu => cl326 p5 hu
    let p7 := fun hu => cl222 a1 hu
    let p8 := of_not_ne (fun hu => cl154 hu p6 p7)
    let p9 := fun hu => cl364 hu p8
    let p10 := fun hu => cl439 hu
    let p11 := of_not_ne (fun hu => cl82 p9 hu p10)
    let p12 := fun hu => cl362 p11 hu
    let p13 := fun hu => cl436 hu
    let p14 := of_not_ne (fun hu => cl130 hu p12 p13)
    let p15 := fun hu => cl394 hu p14
    let p16 := fun hu => cl435 hu
    let p17 := of_not_ne (fun hu => cl110 p15 hu p16)
    let p18 := fun hu => cl398 p17 hu
    let p19 := fun hu => cl574 hu
    let p20 := of_not_ne (fun hu => cl146 hu p18 p19)
    let p21 := fun hu => cl403 hu p20
    let p22 := fun hu => cl626 hu
    let p23 := fun hu => cl210 hu a1
    let p24 := fun hu => cl555 hu a2 p6 p23
    let p25 := fun hu => cl556 hu p6 p22
    let p26 := of_not_ne (fun hu => cl142 p24 hu p25)
    let p27 := fun hu => cl386 hu p26
    let p28 := of_not_ne (fun hu => cl102 p22 p27 hu)
    let p29 := fun hu => cl384 p28 hu
    let p30 := of_not_ne (fun hu => cl118 p21 hu p29)
    let p31 := fun hu => cl332 hu p30
    let p32 := fun hu => cl407 p30 hu
    let p33 := fun hu => cl215 hu p26
    let p34 := of_not_ne (fun hu => cl14 hu p33 p23)
    let p35 := fun hu => cl211 p34 hu
    let p36 := fun hu => cl191 hu p26
    let p37 := fun hu => cl412 a0 hu
    let p38 := of_not_ne (fun hu => cl630 hu p32 p17 p35 p36 p37 a1 a3 a4)
    let p39 := of_not_ne (fun hu => cl541 hu a4 a3 p31 a2 p38)
    let p40 := of_not_ne (fun hu => cl584 p39 hu p31 p21)
    let p41 := fun hu => cl204 hu p40
    let p42 := of_not_ne (fun hu => cl10 hu p2 p41)
    let p43 := fun hu => cl219 a1 hu
    let p44 := of_not_ne (fun hu => cl491 hu p2 p24 p0 p27 p38 p43 p29)
    let p45 := fun hu => cl269 hu p44
    let p46 := fun hu => cl249 p38 hu
    let p47 := of_not_ne (fun hu => cl34 hu p45 p46)
    cl196 p42 p47
  have cl632 : col 7 = 2 → col 4 = 2 → col 4 ≠ 0 → col 26 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl219 a1 hu
    let p1 := of_not_ne (fun hu => cl106 hu a3 p0)
    let p2 := fun hu => cl319 hu p1
    let p3 := fun hu => cl631 hu a1 a2 a3 a4
    let p4 := fun hu => cl391 p1 hu
    let p5 := of_not_ne (fun hu => cl174 p4 hu a4)
    let p6 := fun hu => cl416 hu p5
    let p7 := of_not_ne (fun hu => cl126 p3 p6 hu)
    let p8 := fun hu => cl324 hu p7
    let p9 := of_not_ne (fun hu => cl58 p2 hu p8)
    let p10 := fun hu => cl326 p9 hu
    let p11 := fun hu => cl210 hu a1
    let p12 := fun hu => cl555 hu a2 p10 p11
    let p13 := fun hu => cl626 hu
    let p14 := fun hu => cl556 hu p10 p13
    let p15 := of_not_ne (fun hu => cl142 p12 hu p14)
    let p16 := fun hu => cl189 hu a0
    let p17 := of_not_ne (fun hu => cl554 p15 p13 hu p16)
    let p18 := fun hu => cl425 p17 hu
    let p19 := fun hu => cl269 hu p17
    let p20 := fun hu => cl249 a0 hu
    let p21 := of_not_ne (fun hu => cl34 hu p19 p20)
    let p22 := fun hu => cl196 hu p21
    let p23 := fun hu => cl206 hu p5
    let p24 := of_not_ne (fun hu => cl10 p22 p23 hu)
    let p25 := fun hu => cl204 p24 hu
    let p26 := of_not_ne (fun hu => cl170 hu p18 p25)
    let p27 := fun hu => cl295 hu p26
    let p28 := fun hu => cl191 hu p15
    let p29 := fun hu => cl527 hu p22 p10 p25 p19 p28
    let p30 := fun hu => cl386 hu p15
    let p31 := of_not_ne (fun hu => cl102 p13 p30 hu)
    let p32 := fun hu => cl384 p31 hu
    let p33 := of_not_ne (fun hu => cl118 p29 hu p32)
    let p34 := fun hu => cl332 hu p33
    cl541 p27 a4 a3 p34 a2 a0
  have cl633 : col 4 = 2 → col 4 ≠ 0 → col 26 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl219 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu a2 p0)
    let p2 := fun hu => cl319 hu p1
    let p3 := fun hu => cl631 hu a0 a1 a2 a3
    let p4 := fun hu => cl391 p1 hu
    let p5 := of_not_ne (fun hu => cl174 p4 hu a3)
    let p6 := fun hu => cl416 hu p5
    let p7 := of_not_ne (fun hu => cl126 p3 p6 hu)
    let p8 := fun hu => cl324 hu p7
    let p9 := of_not_ne (fun hu => cl58 p2 hu p8)
    let p10 := fun hu => cl326 p9 hu
    let p11 := fun hu => cl210 hu a0
    let p12 := fun hu => cl555 hu a1 p10 p11
    let p13 := fun hu => cl626 hu
    let p14 := fun hu => cl556 hu p10 p13
    let p15 := of_not_ne (fun hu => cl142 p12 hu p14)
    let p16 := fun hu => cl215 hu p15
    let p17 := of_not_ne (fun hu => cl14 hu p16 p11)
    let p18 := fun hu => cl211 p17 hu
    let p19 := fun hu => cl632 hu a0 a1 a2 a3
    let p20 := of_not_ne (fun hu => cl30 p18 hu p19)
    let p21 := fun hu => cl257 p20 hu
    let p22 := of_not_ne (fun hu => cl521 p5 hu p3 p21)
    let p23 := fun hu => cl198 p22 hu
    let p24 := fun hu => cl206 hu p5
    let p25 := fun hu => cl222 a0 hu
    let p26 := of_not_ne (fun hu => cl154 hu p10 p25)
    let p27 := fun hu => cl364 hu p26
    let p28 := fun hu => cl439 hu
    let p29 := of_not_ne (fun hu => cl82 p27 hu p28)
    let p30 := fun hu => cl362 p29 hu
    let p31 := fun hu => cl436 hu
    let p32 := of_not_ne (fun hu => cl130 hu p30 p31)
    let p33 := fun hu => cl394 hu p32
    let p34 := fun hu => cl435 hu
    let p35 := of_not_ne (fun hu => cl110 p33 hu p34)
    cl587 p20 p23 p24 a3 a2 p35
  have cl634 : col 36 = 0 → col 41 = 2 → col 30 ≠ 1 → col 18 ≠ 1 → col 29 ≠ 2 → col 42 ≠ 0 → col 2 ≠ 1 → col 39 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl403 hu a0
    let p1 := of_not_ne (fun hu => cl118 p0 hu a4)
    let p2 := fun hu => cl407 p1 hu
    let p3 := of_not_ne (fun hu => cl170 a5 p2 hu)
    let p4 := fun hu => cl346 hu a0
    let p5 := fun hu => cl376 hu a0
    let p6 := of_not_ne (fun hu => cl457 hu p4 p5)
    let p7 := fun hu => cl349 hu p6
    let p8 := of_not_ne (fun hu => cl74 p7 a3 hu)
    let p9 := fun hu => cl330 hu p8
    cl598 p3 a6 a1 p9 a7 a2 p0
  have cl635 : col 7 = 1 → col 29 ≠ 2 → col 2 ≠ 2 → col 2 ≠ 1 → col 4 = 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl257 a0 hu
    let p1 := of_not_ne (fun hu => cl531 a2 a5 a3 hu p0)
    let p2 := fun hu => cl412 p1 hu
    let p3 := fun hu => cl266 a0 hu
    let p4 := of_not_ne (fun hu => cl166 p2 p3 hu)
    let p5 := fun hu => cl254 a0 hu
    let p6 := fun hu => cl251 a0 hu
    let p7 := of_not_ne (fun hu => cl10 hu a3 a2)
    let p8 := fun hu => cl202 p7 hu
    let p9 := fun hu => cl224 a4 hu
    let p10 := fun hu => cl634 hu p4 p5 p6 a1 p8 a3 p9
    let p11 := fun hu => cl535 a0 hu
    let p12 := of_not_ne (fun hu => cl146 p10 hu p11)
    let p13 := fun hu => cl398 hu p12
    let p14 := fun hu => cl435 hu
    let p15 := of_not_ne (fun hu => cl110 hu p13 p14)
    let p16 := fun hu => cl394 p15 hu
    let p17 := fun hu => cl436 hu
    let p18 := of_not_ne (fun hu => cl130 p16 hu p17)
    let p19 := fun hu => cl362 hu p18
    let p20 := fun hu => cl439 hu
    let p21 := of_not_ne (fun hu => cl82 hu p19 p20)
    let p22 := fun hu => cl221 a4 hu
    let p23 := fun hu => cl352 hu p15
    let p24 := of_not_ne (fun hu => cl519 p1 p23 p3 hu)
    let p25 := fun hu => cl327 p24 hu
    let p26 := of_not_ne (fun hu => cl154 hu p22 p25)
    cl364 p21 p26
  have cl636 : col 26 ≠ 2 → col 39 ≠ 0 → col 37 ≠ 0 → col 30 ≠ 0 → col 1 ≠ 0 → col 29 ≠ 2 → col 8 ≠ 0 → col 4 = 1 → col 26 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl221 a7 hu
    let p1 := fun hu => cl626 hu
    let p2 := fun hu => cl556 hu p0 p1
    let p3 := of_not_ne (fun hu => cl506 a7 p2 a0 hu a1 a3 a6 a4 a5)
    let p4 := fun hu => cl332 p3 hu
    let p5 := of_not_ne (fun hu => cl118 hu p4 a5)
    let p6 := fun hu => cl403 p5 hu
    let p7 := fun hu => cl574 hu
    let p8 := of_not_ne (fun hu => cl146 p6 hu p7)
    let p9 := fun hu => cl398 hu p8
    let p10 := fun hu => cl435 hu
    let p11 := of_not_ne (fun hu => cl110 hu p9 p10)
    let p12 := fun hu => cl394 p11 hu
    let p13 := fun hu => cl436 hu
    let p14 := of_not_ne (fun hu => cl130 p12 hu p13)
    let p15 := fun hu => cl362 hu p14
    let p16 := fun hu => cl439 hu
    let p17 := of_not_ne (fun hu => cl82 hu p15 p16)
    let p18 := fun hu => cl364 p17 hu
    let p19 := of_not_ne (fun hu => cl106 hu a8 a0)
    let p20 := fun hu => cl319 hu p19
    let p21 := fun hu => cl352 hu p11
    let p22 := fun hu => cl422 p8 hu
    let p23 := of_not_ne (fun hu => cl150 a2 p22 hu)
    let p24 := fun hu => cl357 hu p23
    let p25 := of_not_ne (fun hu => cl78 p21 hu p24)
    let p26 := fun hu => cl317 hu p25
    let p27 := of_not_ne (fun hu => cl58 p20 p26 hu)
    let p28 := fun hu => cl327 p27 hu
    cl154 p18 p0 p28
  have cl637 : col 36 = 1 → col 14 ≠ 2 → col 41 ≠ 0 → col 37 ≠ 0 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl398 hu a0
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl352 hu p2
    let p4 := fun hu => cl422 a0 hu
    let p5 := of_not_ne (fun hu => cl150 a3 p4 hu)
    let p6 := fun hu => cl357 hu p5
    let p7 := of_not_ne (fun hu => cl78 p3 hu p6)
    let p8 := fun hu => cl359 p7 hu
    let p9 := fun hu => cl519 hu p3 p8 a1
    let p10 := of_not_ne (fun hu => cl126 p9 a4 hu)
    let p11 := of_not_ne (fun hu => cl166 a2 p8 hu)
    cl414 p10 p11
  have cl638 : col 29 ≠ 2 → col 8 = 2 → col 2 ≠ 1 → col 7 ≠ 2 → col 4 ≠ 0 → col 26 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl198 hu a1
    let p1 := fun hu => cl633 hu a4 a5 a6
    let p2 := of_not_ne (fun hu => cl18 a4 hu p1)
    let p3 := fun hu => cl635 hu a0 p0 a2 p2 a6
    let p4 := of_not_ne (fun hu => cl30 hu p3 a3)
    let p5 := fun hu => cl253 p4 hu
    let p6 := of_not_ne (fun hu => cl10 hu a2 p0)
    let p7 := fun hu => cl205 p6 hu
    let p8 := of_not_ne (fun hu => cl174 p7 hu a6)
    let p9 := fun hu => cl299 hu p8
    let p10 := fun hu => cl262 p4 hu
    let p11 := fun hu => cl259 p4 hu
    let p12 := fun hu => cl187 hu p4
    let p13 := fun hu => cl36 hu a1
    let p14 := of_not_ne (fun hu => cl636 hu p10 p11 p5 p12 a0 p13 p2 a5)
    let p15 := fun hu => cl321 hu p14
    let p16 := fun hu => cl265 p4 hu
    let p17 := fun hu => cl416 hu p8
    let p18 := fun hu => cl637 hu p15 p16 p11 p17
    let p19 := fun hu => cl574 hu
    let p20 := of_not_ne (fun hu => cl146 hu p18 p19)
    let p21 := fun hu => cl403 hu p20
    let p22 := of_not_ne (fun hu => cl118 p21 hu a0)
    let p23 := fun hu => cl211 hu p4
    let p24 := of_not_ne (fun hu => cl516 p22 hu a2 p1 p13 p23 p12)
    let p25 := fun hu => cl297 hu p24
    let p26 := of_not_ne (fun hu => cl46 hu p9 p25)
    let p27 := fun hu => cl280 hu p26
    let p28 := fun hu => cl285 hu p14
    let p29 := of_not_ne (fun hu => cl42 p27 hu p28)
    let p30 := fun hu => cl287 p29 hu
    let p31 := fun hu => cl292 p26 hu
    let p32 := fun hu => cl332 hu p22
    let p33 := of_not_ne (fun hu => cl62 p31 p32 hu)
    let p34 := fun hu => cl336 p33 hu
    cl122 p5 p30 p34
  have cl639 : col 7 = 0 → col 14 ≠ 2 → col 36 = 1 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl265 a0 hu
    let p1 := fun hu => cl259 a0 hu
    cl637 a2 a1 p0 p1 a3
  have cl640 : col 8 = 2 → col 2 ≠ 1 → col 7 ≠ 2 → col 4 ≠ 0 → col 26 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl198 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a1 p0)
    let p2 := fun hu => cl205 p1 hu
    let p3 := of_not_ne (fun hu => cl174 p2 hu a5)
    let p4 := fun hu => cl626 hu
    let p5 := of_not_ne (fun hu => cl638 hu a0 a1 a2 a3 a4 a5)
    let p6 := fun hu => cl384 hu p5
    let p7 := of_not_ne (fun hu => cl102 p4 hu p6)
    let p8 := fun hu => cl380 p7 hu
    let p9 := fun hu => cl435 hu
    let p10 := of_not_ne (fun hu => cl110 hu p8 p9)
    let p11 := fun hu => cl352 hu p10
    let p12 := fun hu => cl386 p7 hu
    let p13 := fun hu => cl633 hu a3 a4 a5
    let p14 := of_not_ne (fun hu => cl18 a3 hu p13)
    let p15 := fun hu => cl221 p14 hu
    let p16 := fun hu => cl556 hu p15 p4
    let p17 := of_not_ne (fun hu => cl142 hu p12 p16)
    let p18 := fun hu => cl418 p17 hu
    let p19 := of_not_ne (fun hu => cl154 p18 p15 hu)
    let p20 := fun hu => cl327 hu p19
    let p21 := fun hu => cl397 p10 hu
    let p22 := fun hu => cl574 hu
    let p23 := of_not_ne (fun hu => cl146 p21 hu p22)
    let p24 := fun hu => cl416 hu p3
    let p25 := fun hu => cl639 hu p20 p23 p24
    let p26 := of_not_ne (fun hu => cl30 p25 hu a2)
    let p27 := fun hu => cl266 p26 hu
    let p28 := fun hu => cl519 hu p11 p27 p20
    let p29 := fun hu => cl257 p26 hu
    cl521 p3 p0 p28 p29
  have cl641 : col 7 = 1 → col 36 = 1 → col 8 ≠ 2 → col 2 ≠ 1 → col 38 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl603 a0 hu
    let p1 := fun hu => cl248 a0 hu
    let p2 := of_not_ne (fun hu => cl34 hu p1 a2)
    let p3 := fun hu => cl196 hu p2
    let p4 := of_not_ne (fun hu => cl10 p3 a3 hu)
    let p5 := fun hu => cl204 p4 hu
    let p6 := fun hu => cl188 hu a0
    let p7 := fun hu => cl527 hu p3 a4 p5 p1 p6
    let p8 := fun hu => cl404 hu a1
    let p9 := of_not_ne (fun hu => cl118 p7 p8 hu)
    let p10 := fun hu => cl384 hu p9
    let p11 := of_not_ne (fun hu => cl102 p0 hu p10)
    let p12 := fun hu => cl386 p11 hu
    let p13 := fun hu => cl556 hu a4 p0
    let p14 := of_not_ne (fun hu => cl142 hu p12 p13)
    let p15 := fun hu => cl190 hu p14
    let p16 := fun hu => cl268 p2 hu
    let p17 := fun hu => cl389 p11 hu
    let p18 := of_not_ne (fun hu => cl162 p16 p17 hu)
    let p19 := fun hu => cl195 hu p18
    cl6 p15 p6 p19
  have cl642 : col 36 = 1 → col 8 ≠ 2 → col 2 ≠ 1 → col 7 ≠ 2 → col 38 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl398 hu a0
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl352 hu p2
    let p4 := fun hu => cl641 hu a0 a1 a2 a4 a5
    let p5 := of_not_ne (fun hu => cl30 hu p4 a3)
    let p6 := fun hu => cl259 p5 hu
    let p7 := fun hu => cl422 a0 hu
    let p8 := of_not_ne (fun hu => cl150 p6 p7 hu)
    let p9 := fun hu => cl357 hu p8
    let p10 := of_not_ne (fun hu => cl78 p3 hu p9)
    let p11 := fun hu => cl359 p10 hu
    let p12 := fun hu => cl394 p2 hu
    let p13 := fun hu => cl436 hu
    let p14 := of_not_ne (fun hu => cl130 p12 hu p13)
    let p15 := fun hu => cl362 hu p14
    let p16 := fun hu => cl439 hu
    let p17 := of_not_ne (fun hu => cl82 hu p15 p16)
    let p18 := fun hu => cl364 p17 hu
    let p19 := of_not_ne (fun hu => cl154 p18 a4 hu)
    let p20 := fun hu => cl327 hu p19
    let p21 := fun hu => cl519 hu p3 p11 p20
    let p22 := fun hu => cl265 p5 hu
    let p23 := of_not_ne (fun hu => cl637 a0 p20 p22 p6 hu)
    let p24 := fun hu => cl410 p23 hu
    let p25 := of_not_ne (fun hu => cl531 hu a5 a2 p21 p24)
    let p26 := fun hu => cl256 p5 hu
    let p27 := of_not_ne (fun hu => cl138 p26 p24 hu)
    cl201 p25 p27
  have cl643 : col 2 ≠ 1 → col 7 ≠ 2 → col 4 ≠ 0 → col 26 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl640 hu a0 a1 a2 a3 a4
    let p1 := fun hu => cl633 hu a2 a3 a4
    let p2 := of_not_ne (fun hu => cl18 a2 hu p1)
    let p3 := fun hu => cl221 p2 hu
    let p4 := fun hu => cl642 hu p0 a0 a1 p3 a4
    let p5 := fun hu => cl574 hu
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl397 hu p6
    let p8 := fun hu => cl435 hu
    let p9 := of_not_ne (fun hu => cl110 p7 hu p8)
    let p10 := fun hu => cl587 hu p0 a0 a4 a3 p9
    let p11 := of_not_ne (fun hu => cl30 hu p10 a1)
    let p12 := fun hu => cl253 p11 hu
    let p13 := fun hu => cl247 p11 hu
    let p14 := of_not_ne (fun hu => cl34 p13 hu p0)
    let p15 := fun hu => cl269 p14 hu
    let p16 := fun hu => cl187 hu p11
    let p17 := fun hu => cl626 hu
    let p18 := fun hu => cl556 hu p3 p17
    let p19 := fun hu => cl380 hu p9
    let p20 := of_not_ne (fun hu => cl102 p17 p19 hu)
    let p21 := fun hu => cl384 p20 hu
    let p22 := fun hu => cl559 hu p15 p16 p18 a4 a0 p21
    let p23 := fun hu => cl403 hu p6
    let p24 := of_not_ne (fun hu => cl118 p23 hu p21)
    let p25 := of_not_ne (fun hu => cl507 p24 p15 hu p18 p16)
    let p26 := fun hu => cl297 hu p25
    let p27 := of_not_ne (fun hu => cl46 hu p22 p26)
    let p28 := fun hu => cl280 hu p27
    let p29 := fun hu => cl262 p11 hu
    let p30 := fun hu => cl421 p6 hu
    let p31 := of_not_ne (fun hu => cl636 hu p29 p30 p12 p16 p21 p13 p2 a3)
    let p32 := fun hu => cl285 hu p31
    let p33 := of_not_ne (fun hu => cl42 p28 hu p32)
    let p34 := fun hu => cl287 p33 hu
    let p35 := fun hu => cl292 p27 hu
    let p36 := fun hu => cl332 hu p24
    let p37 := of_not_ne (fun hu => cl62 p35 p36 hu)
    let p38 := fun hu => cl336 p37 hu
    cl122 p12 p34 p38
  have cl644 : col 7 = 0 → col 36 = 0 → col 43 = 0 → col 4 ≠ 2 → col 26 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl397 hu a1
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl353 hu p2
    let p4 := fun hu => cl265 a0 hu
    let p5 := fun hu => cl391 hu a2
    let p6 := of_not_ne (fun hu => cl106 p5 a4 hu)
    let p7 := fun hu => cl321 hu p6
    let p8 := fun hu => cl514 hu p3 p4 p7
    let p9 := fun hu => cl256 a0 hu
    let p10 := fun hu => cl247 a0 hu
    let p11 := fun hu => cl211 hu a0
    let p12 := fun hu => cl187 hu a0
    let p13 := fun hu => cl622 a0 hu
    let p14 := fun hu => cl380 hu p2
    let p15 := of_not_ne (fun hu => cl102 p13 p14 hu)
    let p16 := fun hu => cl384 p15 hu
    let p17 := of_not_ne (fun hu => cl515 a2 p8 a3 hu p9 p10 p11 p12 p16)
    let p18 := fun hu => cl403 hu a1
    let p19 := of_not_ne (fun hu => cl118 p18 hu p16)
    cl332 p17 p19
  have cl645 : col 36 = 0 → col 7 ≠ 2 → col 4 ≠ 0 → col 26 ≠ 1 → col 43 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl643 hu a1 a2 a3 a4)
    let p1 := fun hu => cl206 p0 hu
    let p2 := fun hu => cl397 hu a0
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl110 p2 hu p3)
    let p5 := fun hu => cl353 hu p4
    let p6 := fun hu => cl421 a0 hu
    let p7 := of_not_ne (fun hu => cl174 hu p1 a4)
    let p8 := fun hu => cl633 hu a2 a3 a4
    let p9 := fun hu => cl644 hu a0 p7 p8 a3 a4
    let p10 := of_not_ne (fun hu => cl30 p9 hu a1)
    let p11 := fun hu => cl260 p10 hu
    let p12 := of_not_ne (fun hu => cl150 p6 p11 hu)
    let p13 := fun hu => cl357 hu p12
    let p14 := of_not_ne (fun hu => cl78 hu p5 p13)
    let p15 := fun hu => cl358 p14 hu
    let p16 := fun hu => cl346 hu a0
    let p17 := fun hu => cl376 hu a0
    let p18 := of_not_ne (fun hu => cl457 hu p16 p17)
    let p19 := fun hu => cl349 hu p18
    let p20 := fun hu => cl251 p10 hu
    let p21 := of_not_ne (fun hu => cl74 p19 p20 hu)
    let p22 := fun hu => cl330 hu p21
    let p23 := of_not_ne (fun hu => cl18 a2 hu p8)
    let p24 := fun hu => cl224 p23 hu
    let p25 := fun hu => cl254 p10 hu
    let p26 := of_not_ne (fun hu => cl600 a4 p1 hu p15 p22 p24 p25 p4)
    let p27 := fun hu => cl266 p10 hu
    let p28 := of_not_ne (fun hu => cl166 p15 p27 hu)
    cl414 p26 p28
  have cl646 : col 7 = 2 → col 43 ≠ 1 → col 14 ≠ 2 → col 43 ≠ 2 → col 26 ≠ 1 → col 4 ≠ 0 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl174 hu a1 a3)
    let p1 := fun hu => cl205 hu p0
    let p2 := fun hu => cl633 hu a5 a4 a3
    let p3 := of_not_ne (fun hu => cl18 a5 hu p2)
    let p4 := fun hu => cl221 p3 hu
    let p5 := fun hu => cl298 hu p0
    let p6 := of_not_ne (fun hu => cl541 p5 a3 a4 hu a5 a0)
    let p7 := fun hu => cl293 hu p6
    let p8 := of_not_ne (fun hu => cl46 p5 p7 hu)
    let p9 := fun hu => cl297 p8 hu
    let p10 := fun hu => cl213 hu a0
    let p11 := fun hu => cl555 hu a5 p4 p10
    let p12 := fun hu => cl619 p6 hu
    let p13 := fun hu => cl556 hu p4 p12
    let p14 := of_not_ne (fun hu => cl142 p11 hu p13)
    let p15 := fun hu => cl189 hu a0
    let p16 := of_not_ne (fun hu => cl554 p14 p12 hu p15)
    let p17 := fun hu => cl269 hu p16
    let p18 := fun hu => cl191 hu p14
    let p19 := fun hu => cl527 hu p1 p4 p9 p17 p18
    let p20 := fun hu => cl386 hu p14
    let p21 := of_not_ne (fun hu => cl102 p12 p20 hu)
    let p22 := fun hu => cl384 p21 hu
    cl118 p19 a6 p22
  have cl647 : col 29 = 0 → col 30 ≠ 1 → col 1 ≠ 1 → col 34 ≠ 1 → col 8 ≠ 1 → col 31 ≠ 0 → col 2 ≠ 0 → col 14 ≠ 2 → col 39 ≠ 1 → col 38 ≠ 1 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl331 hu a0
    let p1 := fun hu => cl525 hu a5 p0 a8 a3 a1 a10 a2 a7
    cl527 a0 a6 a9 p1 a4 a2
  have cl648 : col 43 ≠ 1 → col 14 ≠ 2 → col 43 ≠ 2 → col 26 ≠ 1 → col 4 ≠ 0 → col 7 ≠ 0 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl626 hu
    let p1 := fun hu => cl646 hu a0 a1 a2 a3 a4 a6
    let p2 := of_not_ne (fun hu => cl30 a5 hu p1)
    let p3 := fun hu => cl254 p2 hu
    let p4 := fun hu => cl188 hu p2
    let p5 := fun hu => cl257 p2 hu
    let p6 := fun hu => cl248 p2 hu
    let p7 := of_not_ne (fun hu => cl174 hu a0 a2)
    let p8 := fun hu => cl415 hu p7
    let p9 := fun hu => cl205 hu p7
    let p10 := fun hu => cl633 hu a4 a3 a2
    let p11 := of_not_ne (fun hu => cl18 a4 hu p10)
    let p12 := fun hu => cl224 p11 hu
    let p13 := fun hu => cl221 p11 hu
    let p14 := fun hu => cl209 hu p11
    let p15 := fun hu => cl647 hu p3 p4 p5 p6 p8 p9 a1 p12 p13 p14
    let p16 := of_not_ne (fun hu => cl118 p15 a6 hu)
    let p17 := fun hu => cl384 hu p16
    let p18 := of_not_ne (fun hu => cl102 p0 hu p17)
    let p19 := fun hu => cl386 p18 hu
    let p20 := fun hu => cl556 hu p13 p0
    let p21 := of_not_ne (fun hu => cl142 hu p19 p20)
    let p22 := fun hu => cl190 hu p21
    let p23 := of_not_ne (fun hu => cl643 hu p1 a4 a3 a2)
    let p24 := fun hu => cl203 p23 hu
    let p25 := fun hu => cl408 p16 hu
    let p26 := of_not_ne (fun hu => cl170 hu p24 p25)
    let p27 := fun hu => cl424 hu p26
    let p28 := fun hu => cl389 p18 hu
    let p29 := of_not_ne (fun hu => cl162 p27 p28 hu)
    let p30 := fun hu => cl195 hu p29
    cl6 p22 p4 p30
  have cl649 : col 43 ≠ 2 → col 26 ≠ 1 → col 4 ≠ 0 → col 7 ≠ 0 → col 36 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl633 hu a2 a1 a0
    let p1 := of_not_ne (fun hu => cl18 a2 hu p0)
    let p2 := fun hu => cl221 p1 hu
    let p3 := fun hu => cl398 hu a4
    let p4 := fun hu => cl435 hu
    let p5 := of_not_ne (fun hu => cl110 hu p3 p4)
    let p6 := fun hu => cl394 p5 hu
    let p7 := fun hu => cl436 hu
    let p8 := of_not_ne (fun hu => cl130 p6 hu p7)
    let p9 := fun hu => cl362 hu p8
    let p10 := fun hu => cl439 hu
    let p11 := of_not_ne (fun hu => cl82 hu p9 p10)
    let p12 := fun hu => cl364 p11 hu
    let p13 := of_not_ne (fun hu => cl154 p12 p2 hu)
    let p14 := fun hu => cl327 hu p13
    let p15 := fun hu => cl404 hu a4
    let p16 := of_not_ne (fun hu => cl648 hu p14 a0 a1 a2 a3 p15)
    let p17 := fun hu => cl206 hu p16
    let p18 := of_not_ne (fun hu => cl643 p17 hu a2 a1 a0)
    let p19 := fun hu => cl213 hu p18
    let p20 := fun hu => cl555 hu a2 p2 p19
    let p21 := fun hu => cl626 hu
    let p22 := fun hu => cl556 hu p2 p21
    let p23 := of_not_ne (fun hu => cl142 p20 hu p22)
    let p24 := fun hu => cl189 hu p18
    let p25 := of_not_ne (fun hu => cl554 p23 p21 hu p24)
    let p26 := fun hu => cl269 hu p25
    let p27 := fun hu => cl249 p18 hu
    let p28 := of_not_ne (fun hu => cl34 hu p26 p27)
    let p29 := fun hu => cl196 hu p28
    let p30 := of_not_ne (fun hu => cl10 p29 p17 hu)
    let p31 := fun hu => cl386 hu p23
    let p32 := of_not_ne (fun hu => cl102 p21 p31 hu)
    let p33 := fun hu => cl384 p32 hu
    let p34 := of_not_ne (fun hu => cl118 hu p15 p33)
    let p35 := fun hu => cl191 hu p23
    let p36 := of_not_ne (fun hu => cl527 p34 p29 p2 hu p26 p35)
    cl204 p30 p36
  have cl651 : col 7 = 2 → col 3 ≠ 0 → col 1 ≠ 1 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl189 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu a2 p0)
    let p2 := fun hu => cl190 p1 hu
    let p3 := fun hu => cl213 hu a0
    let p4 := of_not_ne (fun hu => cl14 a1 hu p3)
    let p5 := fun hu => cl215 p4 hu
    cl142 p2 p5 a3
  have cl652 : col 7 = 1 → col 1 ≠ 1 → col 34 ≠ 1 → col 42 = 2 → col 14 ≠ 2 → col 19 ≠ 0 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl266 a0 hu
    let p1 := fun hu => cl519 hu a5 p0 a4
    let p2 := fun hu => cl263 a0 hu
    let p3 := fun hu => cl254 a0 hu
    let p4 := fun hu => cl212 hu a0
    cl525 a3 p1 a6 p2 a2 p3 p4 a1 a4
  have cl653 : col 31 = 0 → col 2 = 1 → col 14 ≠ 2 → col 7 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl415 a0 hu
    let p1 := fun hu => cl206 a1 hu
    let p2 := of_not_ne (fun hu => cl174 p0 p1 hu)
    let p3 := fun hu => cl300 hu p2
    let p4 := fun hu => cl203 a1 hu
    let p5 := fun hu => cl412 a0 hu
    let p6 := fun hu => cl266 a3 hu
    let p7 := of_not_ne (fun hu => cl519 a0 hu p6 a2)
    let p8 := fun hu => cl355 p7 hu
    let p9 := fun hu => cl127 a0 hu
    let p10 := fun hu => cl637 hu a2 p5 p8 p9
    let p11 := fun hu => cl535 a3 hu
    let p12 := of_not_ne (fun hu => cl146 hu p10 p11)
    let p13 := fun hu => cl403 hu p12
    let p14 := fun hu => cl602 hu p3 p4 p13
    let p15 := fun hu => cl346 hu p12
    let p16 := fun hu => cl376 hu p12
    let p17 := of_not_ne (fun hu => cl457 hu p15 p16)
    let p18 := fun hu => cl349 hu p17
    let p19 := fun hu => cl251 a3 hu
    let p20 := of_not_ne (fun hu => cl74 p18 p19 hu)
    let p21 := fun hu => cl330 hu p20
    let p22 := of_not_ne (fun hu => cl62 hu p14 p21)
    let p23 := fun hu => cl254 a3 hu
    let p24 := of_not_ne (fun hu => cl166 p5 p6 hu)
    let p25 := fun hu => cl603 a3 hu
    let p26 := fun hu => cl352 p7 hu
    let p27 := fun hu => cl435 hu
    let p28 := of_not_ne (fun hu => cl110 p26 hu p27)
    let p29 := fun hu => cl380 hu p28
    let p30 := of_not_ne (fun hu => cl102 p25 p29 hu)
    let p31 := fun hu => cl384 p30 hu
    let p32 := of_not_ne (fun hu => cl458 p12 a2 hu p24 p31 p2)
    let p33 := fun hu => cl288 p32 hu
    let p34 := of_not_ne (fun hu => cl122 hu p23 p33)
    cl334 p22 p34
  have cl654 : col 19 = 0 → col 31 ≠ 0 → col 14 ≠ 2 → col 41 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl79 a0 hu
    let p1 := fun hu => cl358 a0 hu
    let p2 := fun hu => cl514 hu p0 p1 a2
    let p3 := of_not_ne (fun hu => cl126 a1 p2 hu)
    let p4 := of_not_ne (fun hu => cl166 p1 a3 hu)
    cl414 p3 p4
  have cl655 : col 29 = 2 → col 42 ≠ 1 → col 35 ≠ 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl626 hu
    let p1 := fun hu => cl384 hu a0
    let p2 := of_not_ne (fun hu => cl102 p0 hu p1)
    let p3 := fun hu => cl386 p2 hu
    let p4 := of_not_ne (fun hu => cl142 hu p3 a2)
    let p5 := fun hu => cl190 hu p4
    let p6 := fun hu => cl408 a0 hu
    let p7 := of_not_ne (fun hu => cl170 hu a1 p6)
    let p8 := fun hu => cl424 hu p7
    let p9 := fun hu => cl389 p2 hu
    let p10 := of_not_ne (fun hu => cl162 p8 p9 hu)
    let p11 := fun hu => cl195 hu p10
    cl6 p5 a3 p11
  have cl656 : col 2 = 1 → col 38 = 2 → col 14 ≠ 2 → col 7 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl653 hu a0 a2 a3
    let p1 := fun hu => cl266 a3 hu
    let p2 := fun hu => cl654 hu p0 a2 p1
    let p3 := fun hu => cl254 a3 hu
    let p4 := fun hu => cl188 hu a3
    let p5 := fun hu => cl200 a0 hu
    let p6 := fun hu => cl197 a0 hu
    let p7 := fun hu => cl11 hu a0
    let p8 := fun hu => cl263 a3 hu
    let p9 := fun hu => cl157 hu a1
    let p10 := fun hu => cl212 hu a3
    let p11 := fun hu => cl647 hu p3 p4 p5 p6 p0 p7 a2 p8 p9 p10
    let p12 := fun hu => cl203 a0 hu
    let p13 := fun hu => cl420 hu a1
    let p14 := fun hu => cl655 hu p12 p13 p4
    let p15 := of_not_ne (fun hu => cl118 p11 hu p14)
    let p16 := fun hu => cl404 p15 hu
    let p17 := fun hu => cl535 a3 hu
    let p18 := of_not_ne (fun hu => cl146 hu p16 p17)
    let p19 := fun hu => cl397 hu p18
    let p20 := fun hu => cl435 hu
    let p21 := of_not_ne (fun hu => cl110 p19 hu p20)
    let p22 := fun hu => cl353 hu p21
    let p23 := fun hu => cl421 p18 hu
    let p24 := fun hu => cl260 a3 hu
    let p25 := of_not_ne (fun hu => cl150 p23 p24 hu)
    let p26 := fun hu => cl357 hu p25
    cl78 p2 p22 p26
  have cl657 : col 29 ≠ 2 → col 29 ≠ 0 → col 2 ≠ 1 → col 7 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl118 a1 hu a0)
    let p1 := fun hu => cl404 p0 hu
    let p2 := fun hu => cl535 a3 hu
    let p3 := of_not_ne (fun hu => cl146 hu p1 p2)
    let p4 := fun hu => cl397 hu p3
    let p5 := fun hu => cl435 hu
    let p6 := of_not_ne (fun hu => cl110 p4 hu p5)
    let p7 := fun hu => cl353 hu p6
    let p8 := fun hu => cl421 p3 hu
    let p9 := fun hu => cl260 a3 hu
    let p10 := of_not_ne (fun hu => cl150 p8 p9 hu)
    let p11 := fun hu => cl357 hu p10
    let p12 := of_not_ne (fun hu => cl78 hu p7 p11)
    let p13 := fun hu => cl358 p12 hu
    let p14 := fun hu => cl266 a3 hu
    let p15 := of_not_ne (fun hu => cl166 p13 p14 hu)
    let p16 := fun hu => cl346 hu p3
    let p17 := fun hu => cl376 hu p3
    let p18 := of_not_ne (fun hu => cl457 hu p16 p17)
    let p19 := fun hu => cl349 hu p18
    let p20 := fun hu => cl251 a3 hu
    let p21 := of_not_ne (fun hu => cl74 p19 p20 hu)
    let p22 := fun hu => cl330 hu p21
    let p23 := fun hu => cl263 a3 hu
    let p24 := fun hu => cl254 a3 hu
    let p25 := fun hu => cl598 hu a2 p15 p22 p23 p24 a1
    let p26 := of_not_ne (fun hu => cl634 p3 p15 p24 p20 a0 hu a2 p23)
    let p27 := fun hu => cl424 hu p26
    let p28 := fun hu => cl592 hu p25 a2 p27
    let p29 := fun hu => cl202 hu p26
    let p30 := of_not_ne (fun hu => cl10 p29 a2 hu)
    let p31 := fun hu => cl207 p30 hu
    let p32 := of_not_ne (fun hu => cl587 a3 p28 a2 p31 hu p6)
    let p33 := fun hu => cl414 hu p15
    let p34 := of_not_ne (fun hu => cl600 p31 hu p33 p13 p22 p23 p24 p6)
    cl392 p32 p34
  have cl658 : col 2 = 2 → col 14 ≠ 2 → col 29 = 2 → col 2 ≠ 1 → col 7 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl254 a4 hu
    let p1 := fun hu => cl263 a4 hu
    let p2 := fun hu => cl212 hu a4
    let p3 := fun hu => cl188 hu a4
    let p4 := fun hu => cl248 a4 hu
    let p5 := fun hu => cl198 a0 hu
    let p6 := of_not_ne (fun hu => cl34 hu p4 p5)
    let p7 := fun hu => cl268 p6 hu
    let p8 := fun hu => cl603 a4 hu
    let p9 := fun hu => cl384 hu a2
    let p10 := of_not_ne (fun hu => cl102 p8 hu p9)
    let p11 := fun hu => cl389 p10 hu
    let p12 := of_not_ne (fun hu => cl162 p7 p11 hu)
    let p13 := fun hu => cl195 hu p12
    let p14 := of_not_ne (fun hu => cl6 hu p3 p13)
    let p15 := fun hu => cl190 p14 hu
    let p16 := fun hu => cl386 p10 hu
    let p17 := of_not_ne (fun hu => cl142 p15 p16 hu)
    let p18 := fun hu => cl216 hu p17
    let p19 := of_not_ne (fun hu => cl14 hu p2 p18)
    let p20 := fun hu => cl208 p19 hu
    let p21 := fun hu => cl380 p10 hu
    let p22 := fun hu => cl435 hu
    let p23 := of_not_ne (fun hu => cl110 hu p21 p22)
    let p24 := fun hu => cl397 p23 hu
    let p25 := fun hu => cl405 a2 hu
    let p26 := of_not_ne (fun hu => cl146 p24 hu p25)
    let p27 := fun hu => cl207 a0 hu
    let p28 := of_not_ne (fun hu => cl641 a4 p26 p5 a3 hu p27)
    let p29 := fun hu => cl221 hu p28
    let p30 := of_not_ne (fun hu => cl18 p20 p29 hu)
    let p31 := fun hu => cl225 p30 hu
    let p32 := of_not_ne (fun hu => cl158 hu p1 p31)
    let p33 := fun hu => cl289 hu p32
    let p34 := fun hu => cl33 a4 hu
    let p35 := of_not_ne (fun hu => cl643 a3 p34 p20 hu p27)
    let p36 := fun hu => cl284 hu p35
    let p37 := of_not_ne (fun hu => cl42 p33 p36 hu)
    let p38 := fun hu => cl288 p37 hu
    let p39 := of_not_ne (fun hu => cl122 hu p0 p38)
    let p40 := fun hu => cl334 hu p39
    let p41 := fun hu => cl326 hu p28
    let p42 := of_not_ne (fun hu => cl58 hu p41 a1)
    let p43 := fun hu => cl319 p42 hu
    let p44 := of_not_ne (fun hu => cl552 p37 p43 p27 hu)
    let p45 := fun hu => cl293 p44 hu
    let p46 := fun hu => cl333 hu a2
    cl62 p40 p45 p46
  have cl659 : col 14 ≠ 2 → col 29 ≠ 0 → col 2 ≠ 1 → col 7 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl657 hu a1 a2 a3)
    let p1 := fun hu => cl658 hu a0 p0 a2 a3
    let p2 := of_not_ne (fun hu => cl10 hu a2 p1)
    let p3 := fun hu => cl196 p2 hu
    let p4 := fun hu => cl248 a3 hu
    let p5 := of_not_ne (fun hu => cl34 p3 p4 hu)
    let p6 := fun hu => cl408 p0 hu
    let p7 := of_not_ne (fun hu => cl592 p5 p6 a2 hu)
    let p8 := fun hu => cl193 hu p7
    let p9 := fun hu => cl188 hu a3
    let p10 := of_not_ne (fun hu => cl6 p8 p9 hu)
    let p11 := fun hu => cl192 p10 hu
    let p12 := fun hu => cl603 a3 hu
    let p13 := fun hu => cl384 hu p0
    let p14 := of_not_ne (fun hu => cl102 p12 hu p13)
    let p15 := fun hu => cl380 p14 hu
    let p16 := fun hu => cl435 hu
    let p17 := of_not_ne (fun hu => cl110 hu p15 p16)
    let p18 := fun hu => cl352 hu p17
    let p19 := fun hu => cl266 a3 hu
    let p20 := fun hu => cl519 hu p18 p19 a0
    let p21 := fun hu => cl257 a3 hu
    let p22 := fun hu => cl521 hu p1 p20 p21
    let p23 := of_not_ne (fun hu => cl531 p1 hu a2 p20 p21)
    let p24 := fun hu => cl300 hu p23
    let p25 := fun hu => cl263 a3 hu
    let p26 := fun hu => cl254 a3 hu
    let p27 := fun hu => cl212 hu a3
    let p28 := of_not_ne (fun hu => cl524 p11 p22 p24 p20 hu p25 p26 p27 a0)
    let p29 := fun hu => cl202 p2 hu
    let p30 := of_not_ne (fun hu => cl614 p6 hu p29 p24 a1)
    cl63 p28 p30
  have cl660 : col 2 = 0 → col 29 ≠ 0 → col 2 ≠ 1 → col 7 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl603 a3 hu
    let p1 := of_not_ne (fun hu => cl657 hu a1 a2 a3)
    let p2 := fun hu => cl384 hu p1
    let p3 := of_not_ne (fun hu => cl102 p0 hu p2)
    let p4 := fun hu => cl386 p3 hu
    let p5 := fun hu => cl196 a0 hu
    let p6 := fun hu => cl248 a3 hu
    let p7 := of_not_ne (fun hu => cl34 p5 p6 hu)
    let p8 := fun hu => cl408 p1 hu
    let p9 := of_not_ne (fun hu => cl592 p7 p8 a2 hu)
    let p10 := fun hu => cl193 hu p9
    let p11 := fun hu => cl188 hu a3
    let p12 := of_not_ne (fun hu => cl6 p10 p11 hu)
    let p13 := fun hu => cl192 p12 hu
    let p14 := of_not_ne (fun hu => cl142 hu p4 p13)
    let p15 := fun hu => cl418 p14 hu
    let p16 := of_not_ne (fun hu => cl659 hu a1 a2 a3)
    let p17 := fun hu => cl327 p16 hu
    let p18 := of_not_ne (fun hu => cl154 p15 hu p17)
    let p19 := fun hu => cl221 hu p18
    let p20 := fun hu => cl212 hu a3
    let p21 := fun hu => cl523 hu p15 p13 p20
    let p22 := of_not_ne (fun hu => cl18 hu p19 p21)
    let p23 := fun hu => cl217 p22 hu
    let p24 := fun hu => cl321 p16 hu
    let p25 := of_not_ne (fun hu => cl106 p23 hu p24)
    let p26 := fun hu => cl284 hu p25
    let p27 := fun hu => cl223 p22 hu
    let p28 := fun hu => cl263 a3 hu
    let p29 := of_not_ne (fun hu => cl158 p27 p28 hu)
    let p30 := fun hu => cl291 hu p29
    let p31 := of_not_ne (fun hu => cl42 hu p26 p30)
    let p32 := fun hu => cl280 p31 hu
    let p33 := fun hu => cl202 a0 hu
    let p34 := of_not_ne (fun hu => cl170 p33 hu p8)
    let p35 := fun hu => cl296 hu p34
    let p36 := fun hu => cl205 a0 hu
    let p37 := fun hu => cl392 p25 hu
    let p38 := of_not_ne (fun hu => cl174 p36 p37 hu)
    let p39 := fun hu => cl300 hu p38
    cl46 p32 p35 p39
  have cl661 : col 29 ≠ 0 → col 2 ≠ 1 → col 7 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl254 a2 hu
    let p1 := fun hu => cl263 a2 hu
    let p2 := fun hu => cl212 hu a2
    let p3 := fun hu => cl188 hu a2
    let p4 := fun hu => cl248 a2 hu
    let p5 := fun hu => cl660 hu a0 a1 a2
    let p6 := of_not_ne (fun hu => cl10 p5 a1 hu)
    let p7 := fun hu => cl198 p6 hu
    let p8 := of_not_ne (fun hu => cl34 hu p4 p7)
    let p9 := fun hu => cl268 p8 hu
    let p10 := fun hu => cl603 a2 hu
    let p11 := of_not_ne (fun hu => cl657 hu a0 a1 a2)
    let p12 := fun hu => cl384 hu p11
    let p13 := of_not_ne (fun hu => cl102 p10 hu p12)
    let p14 := fun hu => cl389 p13 hu
    let p15 := of_not_ne (fun hu => cl162 p9 p14 hu)
    let p16 := fun hu => cl195 hu p15
    let p17 := of_not_ne (fun hu => cl6 hu p3 p16)
    let p18 := fun hu => cl190 p17 hu
    let p19 := fun hu => cl386 p13 hu
    let p20 := of_not_ne (fun hu => cl142 p18 p19 hu)
    let p21 := fun hu => cl216 hu p20
    let p22 := of_not_ne (fun hu => cl14 hu p2 p21)
    let p23 := fun hu => cl208 p22 hu
    let p24 := fun hu => cl257 a2 hu
    let p25 := fun hu => cl201 p6 hu
    let p26 := of_not_ne (fun hu => cl138 hu p24 p25)
    let p27 := fun hu => cl409 hu p26
    let p28 := of_not_ne (fun hu => cl659 hu a0 a1 a2)
    let p29 := fun hu => cl324 p28 hu
    let p30 := of_not_ne (fun hu => cl126 p27 hu p29)
    let p31 := fun hu => cl416 p30 hu
    let p32 := fun hu => cl207 p6 hu
    let p33 := of_not_ne (fun hu => cl174 hu p31 p32)
    let p34 := fun hu => cl391 hu p33
    let p35 := fun hu => cl321 p28 hu
    let p36 := of_not_ne (fun hu => cl106 p34 hu p35)
    let p37 := fun hu => cl218 hu p36
    let p38 := of_not_ne (fun hu => cl18 p23 p37 hu)
    let p39 := fun hu => cl225 p38 hu
    let p40 := of_not_ne (fun hu => cl158 hu p1 p39)
    let p41 := fun hu => cl289 hu p40
    let p42 := fun hu => cl284 hu p36
    let p43 := of_not_ne (fun hu => cl42 p41 p42 hu)
    let p44 := fun hu => cl288 p43 hu
    let p45 := of_not_ne (fun hu => cl122 hu p0 p44)
    let p46 := fun hu => cl334 hu p45
    let p47 := of_not_ne (fun hu => cl552 p43 p34 p32 hu)
    let p48 := fun hu => cl293 p47 hu
    let p49 := fun hu => cl333 hu p11
    cl62 p46 p48 p49
  have cl662 : col 2 ≠ 0 → col 2 ≠ 1 → col 7 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl33 a2 hu
    let p1 := fun hu => cl212 hu a2
    let p2 := fun hu => cl188 hu a2
    let p3 := fun hu => cl248 a2 hu
    let p4 := of_not_ne (fun hu => cl10 a0 a1 hu)
    let p5 := fun hu => cl198 p4 hu
    let p6 := of_not_ne (fun hu => cl34 hu p3 p5)
    let p7 := fun hu => cl268 p6 hu
    let p8 := of_not_ne (fun hu => cl661 hu a1 a2)
    let p9 := fun hu => cl406 p8 hu
    let p10 := fun hu => cl204 p4 hu
    let p11 := of_not_ne (fun hu => cl170 p9 hu p10)
    let p12 := fun hu => cl425 hu p11
    let p13 := of_not_ne (fun hu => cl162 p7 p12 hu)
    let p14 := fun hu => cl195 hu p13
    let p15 := of_not_ne (fun hu => cl6 hu p2 p14)
    let p16 := fun hu => cl190 p15 hu
    let p17 := of_not_ne (fun hu => cl527 p8 a0 hu p10 p3 p2)
    let p18 := fun hu => cl419 hu p17
    let p19 := of_not_ne (fun hu => cl142 p16 p18 hu)
    let p20 := fun hu => cl216 hu p19
    let p21 := of_not_ne (fun hu => cl14 hu p1 p20)
    let p22 := fun hu => cl208 p21 hu
    let p23 := fun hu => cl207 p4 hu
    let p24 := of_not_ne (fun hu => cl643 a1 p0 p22 hu p23)
    let p25 := fun hu => cl284 hu p24
    let p26 := fun hu => cl107 hu p24
    let p27 := fun hu => cl296 hu p11
    let p28 := fun hu => cl552 hu p26 p23 p27
    let p29 := of_not_ne (fun hu => cl42 hu p25 p28)
    let p30 := fun hu => cl221 hu p17
    let p31 := fun hu => cl257 a2 hu
    let p32 := fun hu => cl201 p4 hu
    let p33 := of_not_ne (fun hu => cl138 hu p31 p32)
    let p34 := fun hu => cl409 hu p33
    let p35 := fun hu => cl263 a2 hu
    let p36 := fun hu => cl532 hu p11 p18 p30 p26 p34 p35 p31 p3 p1 p2
    let p37 := of_not_ne (fun hu => cl46 hu p27 p36)
    cl280 p29 p37
  have cl663 : col 10 ≠ 2 → col 43 = 2 → col 4 ≠ 2 → col 38 ≠ 2 → col 7 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl575 hu
    let p1 := fun hu => cl472 hu a3 a0 a2 a4 a5 a1
    let p2 := fun hu => cl474 hu a3 a0 a2 a4 a5 a1
    cl467 p0 p1 p2
  have cl664 : col 40 ≠ 0 → col 2 ≠ 1 → col 7 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl662 hu a1 a2)
    let p1 := fun hu => cl205 p0 hu
    let p2 := of_not_ne (fun hu => cl661 hu a1 a2)
    let p3 := fun hu => cl403 p2 hu
    let p4 := fun hu => cl535 a2 hu
    let p5 := of_not_ne (fun hu => cl146 p3 hu p4)
    let p6 := fun hu => cl398 hu p5
    let p7 := fun hu => cl435 hu
    let p8 := of_not_ne (fun hu => cl110 hu p6 p7)
    let p9 := fun hu => cl394 p8 hu
    let p10 := fun hu => cl436 hu
    let p11 := of_not_ne (fun hu => cl130 p9 hu p10)
    let p12 := fun hu => cl362 hu p11
    let p13 := fun hu => cl439 hu
    let p14 := of_not_ne (fun hu => cl82 hu p12 p13)
    let p15 := fun hu => cl364 p14 hu
    let p16 := fun hu => cl188 hu a2
    let p17 := fun hu => cl257 a2 hu
    let p18 := fun hu => cl196 p0 hu
    let p19 := fun hu => cl248 a2 hu
    let p20 := of_not_ne (fun hu => cl34 p18 p19 hu)
    let p21 := of_not_ne (fun hu => cl592 p20 hu a1 a0)
    let p22 := fun hu => cl352 hu p8
    let p23 := fun hu => cl331 hu p2
    let p24 := of_not_ne (fun hu => cl652 a2 p16 p17 p21 hu p22 p23)
    let p25 := fun hu => cl327 p24 hu
    let p26 := of_not_ne (fun hu => cl154 p15 hu p25)
    let p27 := fun hu => cl221 hu p26
    let p28 := fun hu => cl603 a2 hu
    let p29 := fun hu => cl270 p20 hu
    let p30 := of_not_ne (fun hu => cl162 a0 hu p29)
    let p31 := fun hu => cl389 hu p30
    let p32 := of_not_ne (fun hu => cl102 p28 p31 hu)
    let p33 := fun hu => cl387 p32 hu
    let p34 := fun hu => cl212 hu a2
    let p35 := fun hu => cl523 hu p15 p33 p34
    let p36 := of_not_ne (fun hu => cl18 hu p27 p35)
    let p37 := fun hu => cl217 p36 hu
    let p38 := fun hu => cl321 p24 hu
    let p39 := of_not_ne (fun hu => cl106 p37 hu p38)
    let p40 := fun hu => cl392 p39 hu
    let p41 := fun hu => cl223 p36 hu
    let p42 := fun hu => cl263 a2 hu
    let p43 := of_not_ne (fun hu => cl158 p41 p42 hu)
    let p44 := fun hu => cl291 hu p43
    let p45 := fun hu => cl33 a2 hu
    let p46 := fun hu => cl120 p2 hu
    let p47 := fun hu => cl663 p44 hu p35 p25 p45 p46
    cl174 p1 p40 p47
  have cl665 : col 14 ≠ 2 → col 43 = 2 → col 2 ≠ 1 → col 7 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl664 hu a2 a3)
    let p1 := fun hu => cl193 hu p0
    let p2 := fun hu => cl188 hu a3
    let p3 := of_not_ne (fun hu => cl6 p1 p2 hu)
    let p4 := fun hu => cl192 p3 hu
    let p5 := fun hu => cl177 hu a1
    let p6 := fun hu => cl300 hu a1
    let p7 := of_not_ne (fun hu => cl661 hu a2 a3)
    let p8 := fun hu => cl331 hu p7
    let p9 := fun hu => cl263 a3 hu
    let p10 := fun hu => cl254 a3 hu
    let p11 := fun hu => cl212 hu a3
    let p12 := of_not_ne (fun hu => cl524 p4 p5 p6 hu p8 p9 p10 p11 a0)
    let p13 := fun hu => cl403 p7 hu
    let p14 := fun hu => cl535 a3 hu
    let p15 := of_not_ne (fun hu => cl146 p13 hu p14)
    let p16 := fun hu => cl398 hu p15
    let p17 := fun hu => cl435 hu
    let p18 := of_not_ne (fun hu => cl110 hu p16 p17)
    let p19 := fun hu => cl352 hu p18
    let p20 := fun hu => cl266 a3 hu
    cl519 p12 p19 p20 a0
  have cl666 : col 43 = 2 → col 2 ≠ 1 → col 7 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl661 hu a1 a2)
    let p1 := fun hu => cl403 p0 hu
    let p2 := fun hu => cl535 a2 hu
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl398 hu p3
    let p5 := fun hu => cl435 hu
    let p6 := of_not_ne (fun hu => cl110 hu p4 p5)
    let p7 := fun hu => cl394 p6 hu
    let p8 := fun hu => cl436 hu
    let p9 := of_not_ne (fun hu => cl130 p7 hu p8)
    let p10 := fun hu => cl362 hu p9
    let p11 := fun hu => cl439 hu
    let p12 := of_not_ne (fun hu => cl82 hu p10 p11)
    let p13 := fun hu => cl364 p12 hu
    let p14 := of_not_ne (fun hu => cl665 hu a0 a1 a2)
    let p15 := fun hu => cl327 p14 hu
    let p16 := of_not_ne (fun hu => cl154 p13 hu p15)
    let p17 := fun hu => cl221 hu p16
    let p18 := of_not_ne (fun hu => cl664 hu a1 a2)
    let p19 := fun hu => cl193 hu p18
    let p20 := fun hu => cl188 hu a2
    let p21 := of_not_ne (fun hu => cl6 p19 p20 hu)
    let p22 := fun hu => cl192 p21 hu
    let p23 := fun hu => cl212 hu a2
    let p24 := fun hu => cl523 hu p13 p22 p23
    let p25 := of_not_ne (fun hu => cl18 hu p17 p24)
    let p26 := fun hu => cl263 a2 hu
    let p27 := fun hu => cl33 a2 hu
    let p28 := fun hu => cl120 p0 hu
    let p29 := of_not_ne (fun hu => cl663 hu a0 p24 p15 p27 p28)
    let p30 := fun hu => cl291 p29 hu
    let p31 := of_not_ne (fun hu => cl158 hu p26 p30)
    cl223 p25 p31
  have cl667 : col 2 ≠ 1 → col 7 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl662 hu a0 a1)
    let p1 := fun hu => cl12 p0 hu
    let p2 := fun hu => cl666 hu a0 a1
    let p3 := fun hu => cl257 a1 hu
    let p4 := of_not_ne (fun hu => cl531 p1 p2 a0 hu p3)
    let p5 := of_not_ne (fun hu => cl661 hu a0 a1)
    let p6 := fun hu => cl403 p5 hu
    let p7 := fun hu => cl535 a1 hu
    let p8 := of_not_ne (fun hu => cl146 p6 hu p7)
    let p9 := fun hu => cl398 hu p8
    let p10 := fun hu => cl435 hu
    let p11 := of_not_ne (fun hu => cl110 hu p9 p10)
    let p12 := fun hu => cl352 hu p11
    let p13 := fun hu => cl266 a1 hu
    let p14 := of_not_ne (fun hu => cl519 p4 p12 p13 hu)
    let p15 := fun hu => cl33 a1 hu
    let p16 := fun hu => cl205 p0 hu
    let p17 := of_not_ne (fun hu => cl174 p16 hu p2)
    let p18 := fun hu => cl392 hu p17
    let p19 := of_not_ne (fun hu => cl643 a0 p15 hu p18 p2)
    let p20 := fun hu => cl217 p19 hu
    let p21 := of_not_ne (fun hu => cl106 p20 p18 hu)
    cl321 p14 p21
  have cl668 : col 4 = 0 → col 38 ≠ 2 → col 11 ≠ 0 → col 7 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl223 a0 hu
    let p1 := fun hu => cl263 a3 hu
    let p2 := of_not_ne (fun hu => cl158 p0 p1 hu)
    let p3 := fun hu => cl291 hu p2
    let p4 := fun hu => cl220 a0 hu
    let p5 := of_not_ne (fun hu => cl154 p4 hu a1)
    let p6 := fun hu => cl365 hu p5
    let p7 := fun hu => cl439 hu
    let p8 := of_not_ne (fun hu => cl82 hu p6 p7)
    let p9 := fun hu => cl361 p8 hu
    let p10 := fun hu => cl436 hu
    let p11 := of_not_ne (fun hu => cl130 p9 hu p10)
    let p12 := fun hu => cl395 hu p11
    let p13 := fun hu => cl435 hu
    let p14 := of_not_ne (fun hu => cl110 hu p12 p13)
    let p15 := fun hu => cl397 p14 hu
    let p16 := fun hu => cl535 a3 hu
    let p17 := of_not_ne (fun hu => cl146 p15 hu p16)
    let p18 := fun hu => cl404 hu p17
    let p19 := of_not_ne (fun hu => cl667 hu a3)
    let p20 := fun hu => cl203 p19 hu
    let p21 := fun hu => cl208 hu a0
    let p22 := fun hu => cl212 hu a3
    let p23 := of_not_ne (fun hu => cl14 p21 p22 hu)
    let p24 := fun hu => cl216 p23 hu
    let p25 := fun hu => cl188 hu a3
    let p26 := fun hu => cl655 hu p20 p24 p25
    let p27 := of_not_ne (fun hu => cl118 hu p18 p26)
    let p28 := fun hu => cl331 hu p27
    let p29 := fun hu => cl254 a3 hu
    let p30 := fun hu => cl520 hu p3 p28 p29
    let p31 := of_not_ne (fun hu => cl46 a2 p30 hu)
    let p32 := fun hu => cl406 p27 hu
    let p33 := of_not_ne (fun hu => cl170 p32 p20 hu)
    cl297 p31 p33
  have cl669 : col 14 = 2 → col 43 ≠ 2 → col 7 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl188 hu a2
    let p1 := fun hu => cl212 hu a2
    let p2 := fun hu => cl327 a0 hu
    let p3 := of_not_ne (fun hu => cl667 hu a2)
    let p4 := fun hu => cl206 p3 hu
    let p5 := of_not_ne (fun hu => cl174 hu p4 a1)
    let p6 := fun hu => cl298 hu p5
    let p7 := fun hu => cl668 hu p2 p6 a2
    let p8 := fun hu => cl391 hu p5
    let p9 := fun hu => cl321 a0 hu
    let p10 := of_not_ne (fun hu => cl106 p8 hu p9)
    let p11 := fun hu => cl218 hu p10
    let p12 := of_not_ne (fun hu => cl18 p7 p11 hu)
    let p13 := fun hu => cl210 hu p12
    let p14 := of_not_ne (fun hu => cl14 hu p1 p13)
    let p15 := fun hu => cl214 p14 hu
    let p16 := fun hu => cl254 a2 hu
    let p17 := fun hu => cl263 a2 hu
    let p18 := fun hu => cl225 p12 hu
    let p19 := of_not_ne (fun hu => cl158 hu p17 p18)
    let p20 := fun hu => cl289 hu p19
    let p21 := fun hu => cl284 hu p10
    let p22 := of_not_ne (fun hu => cl42 p20 p21 hu)
    let p23 := fun hu => cl288 p22 hu
    let p24 := of_not_ne (fun hu => cl122 hu p16 p23)
    let p25 := fun hu => cl334 hu p24
    let p26 := of_not_ne (fun hu => cl552 p22 p8 a1 hu)
    let p27 := fun hu => cl293 p26 hu
    let p28 := of_not_ne (fun hu => cl62 p25 p27 hu)
    let p29 := fun hu => cl330 p28 hu
    let p30 := fun hu => cl33 a2 hu
    let p31 := fun hu => cl484 hu p13 p29 p2 p0 p30
    let p32 := fun hu => cl504 a0 hu
    let p33 := of_not_ne (fun hu => cl146 p31 hu p32)
    let p34 := of_not_ne (fun hu => cl483 p33 p13 p29 p2 hu p30)
    let p35 := fun hu => cl386 p34 hu
    let p36 := of_not_ne (fun hu => cl142 p15 p35 hu)
    let p37 := fun hu => cl192 hu p36
    let p38 := of_not_ne (fun hu => cl6 hu p0 p37)
    let p39 := fun hu => cl389 p34 hu
    let p40 := fun hu => cl404 hu p33
    let p41 := fun hu => cl333 p28 hu
    let p42 := of_not_ne (fun hu => cl118 hu p40 p41)
    let p43 := of_not_ne (fun hu => cl511 p42 hu p6 p27)
    let p44 := fun hu => cl426 hu p43
    let p45 := of_not_ne (fun hu => cl162 hu p39 p44)
    cl193 p38 p45
  have cl670 : col 4 = 2 → col 43 ≠ 2 → col 7 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl667 hu a2)
    let p1 := fun hu => cl203 p0 hu
    let p2 := fun hu => cl669 hu a1 a2
    let p3 := fun hu => cl653 hu p0 p2 a2
    let p4 := fun hu => cl254 a2 hu
    let p5 := fun hu => cl263 a2 hu
    let p6 := fun hu => cl225 a0 hu
    let p7 := of_not_ne (fun hu => cl158 hu p5 p6)
    let p8 := fun hu => cl289 hu p7
    let p9 := fun hu => cl20 hu a0
    let p10 := of_not_ne (fun hu => cl633 a0 p9 hu a1)
    let p11 := fun hu => cl284 hu p10
    let p12 := of_not_ne (fun hu => cl42 p8 p11 hu)
    let p13 := fun hu => cl288 p12 hu
    let p14 := of_not_ne (fun hu => cl122 hu p4 p13)
    let p15 := fun hu => cl334 hu p14
    let p16 := fun hu => cl257 a2 hu
    let p17 := fun hu => cl212 hu a2
    let p18 := fun hu => cl188 hu a2
    let p19 := fun hu => cl525 hu p3 p15 p5 p16 p4 p17 p18 p2
    let p20 := of_not_ne (fun hu => cl170 hu p1 p19)
    let p21 := fun hu => cl406 hu p20
    let p22 := fun hu => cl603 a2 hu
    let p23 := of_not_ne (fun hu => cl544 p10 hu p9 p17 p2)
    let p24 := fun hu => cl387 hu p23
    let p25 := of_not_ne (fun hu => cl102 p22 hu p24)
    let p26 := fun hu => cl383 p25 hu
    let p27 := fun hu => cl107 hu p10
    let p28 := of_not_ne (fun hu => cl552 p12 p27 a1 hu)
    let p29 := fun hu => cl293 p28 hu
    let p30 := of_not_ne (fun hu => cl62 p15 p29 hu)
    let p31 := fun hu => cl333 p30 hu
    cl118 p21 p26 p31
  have cl671 : col 43 ≠ 2 → col 7 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl33 a1 hu
    let p1 := of_not_ne (fun hu => cl667 hu a1)
    let p2 := fun hu => cl669 hu a0 a1
    let p3 := fun hu => cl656 p1 hu p2 a1
    let p4 := fun hu => cl206 p1 hu
    let p5 := of_not_ne (fun hu => cl174 hu p4 a0)
    let p6 := fun hu => cl298 hu p5
    let p7 := fun hu => cl668 hu p3 p6 a1
    let p8 := fun hu => cl670 hu a0 a1
    let p9 := of_not_ne (fun hu => cl18 p7 hu p8)
    let p10 := fun hu => cl218 p9 hu
    let p11 := fun hu => cl645 hu p0 p7 p10 a0
    let p12 := fun hu => cl31 hu a1
    let p13 := fun hu => cl649 a0 p10 p7 p12 hu
    let p14 := fun hu => cl535 a1 hu
    cl146 p11 p13 p14
  have cl672 : col 4 = 0 → col 14 ≠ 2 → col 7 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl223 a0 hu
    let p1 := fun hu => cl263 a2 hu
    let p2 := of_not_ne (fun hu => cl158 p0 p1 hu)
    let p3 := fun hu => cl291 hu p2
    let p4 := of_not_ne (fun hu => cl671 hu a2)
    let p5 := fun hu => cl20 a0 hu
    let p6 := of_not_ne (fun hu => cl667 hu a2)
    let p7 := fun hu => cl656 p6 hu a1 a2
    let p8 := fun hu => cl33 a2 hu
    let p9 := fun hu => cl203 p6 hu
    let p10 := fun hu => cl208 hu a0
    let p11 := fun hu => cl212 hu a2
    let p12 := of_not_ne (fun hu => cl14 p10 p11 hu)
    let p13 := fun hu => cl216 p12 hu
    let p14 := fun hu => cl188 hu a2
    let p15 := fun hu => cl655 hu p9 p13 p14
    cl663 p3 p4 p5 p7 p8 p15
  have cl673 : col 14 ≠ 2 → col 7 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl254 a1 hu
    let p1 := fun hu => cl263 a1 hu
    let p2 := fun hu => cl672 hu a0 a1
    let p3 := of_not_ne (fun hu => cl671 hu a1)
    let p4 := fun hu => cl212 hu a1
    let p5 := of_not_ne (fun hu => cl667 hu a1)
    let p6 := fun hu => cl653 hu p5 a0 a1
    let p7 := of_not_ne (fun hu => cl543 p3 hu p2 p4 p6 a0)
    let p8 := fun hu => cl603 a1 hu
    let p9 := of_not_ne (fun hu => cl556 p7 hu p8)
    let p10 := fun hu => cl221 hu p9
    let p11 := of_not_ne (fun hu => cl18 p2 p10 hu)
    let p12 := fun hu => cl225 p11 hu
    let p13 := of_not_ne (fun hu => cl158 hu p1 p12)
    let p14 := fun hu => cl289 hu p13
    let p15 := fun hu => cl417 hu p3
    let p16 := of_not_ne (fun hu => cl126 p6 hu p15)
    let p17 := fun hu => cl323 hu p16
    let p18 := of_not_ne (fun hu => cl58 hu p17 a0)
    let p19 := fun hu => cl319 p18 hu
    let p20 := fun hu => cl393 hu p3
    let p21 := of_not_ne (fun hu => cl106 p19 hu p20)
    let p22 := fun hu => cl284 hu p21
    let p23 := of_not_ne (fun hu => cl42 p14 p22 hu)
    let p24 := fun hu => cl288 p23 hu
    let p25 := of_not_ne (fun hu => cl122 hu p0 p24)
    let p26 := fun hu => cl334 hu p25
    let p27 := fun hu => cl300 hu p3
    let p28 := fun hu => cl203 p5 hu
    let p29 := fun hu => cl188 hu a1
    let p30 := fun hu => cl192 hu p7
    let p31 := of_not_ne (fun hu => cl6 hu p29 p30)
    let p32 := fun hu => cl193 p31 hu
    let p33 := fun hu => cl145 hu p7
    let p34 := fun hu => cl493 hu p33 p8 p30
    let p35 := of_not_ne (fun hu => cl162 p32 p34 hu)
    let p36 := fun hu => cl426 p35 hu
    let p37 := of_not_ne (fun hu => cl170 hu p28 p36)
    let p38 := fun hu => cl406 hu p37
    let p39 := fun hu => cl602 hu p27 p28 p38
    let p40 := fun hu => cl387 hu p7
    let p41 := of_not_ne (fun hu => cl102 p8 hu p40)
    let p42 := fun hu => cl383 p41 hu
    let p43 := of_not_ne (fun hu => cl118 p38 p42 hu)
    let p44 := fun hu => cl333 hu p43
    cl62 p26 p39 p44
  have cl674 : col 36 = 1 → col 15 ≠ 0 → col 4 = 2 → col 7 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl671 hu a3)
    let p1 := fun hu => cl300 hu p0
    let p2 := of_not_ne (fun hu => cl667 hu a3)
    let p3 := fun hu => cl203 p2 hu
    let p4 := fun hu => cl188 hu a3
    let p5 := fun hu => cl398 hu a0
    let p6 := fun hu => cl435 hu
    let p7 := of_not_ne (fun hu => cl110 hu p5 p6)
    let p8 := fun hu => cl394 p7 hu
    let p9 := fun hu => cl436 hu
    let p10 := of_not_ne (fun hu => cl130 p8 hu p9)
    let p11 := fun hu => cl362 hu p10
    let p12 := fun hu => cl439 hu
    let p13 := of_not_ne (fun hu => cl82 hu p11 p12)
    let p14 := fun hu => cl364 p13 hu
    let p15 := fun hu => cl212 hu a3
    let p16 := of_not_ne (fun hu => cl523 a2 p14 hu p15)
    let p17 := fun hu => cl192 hu p16
    let p18 := of_not_ne (fun hu => cl6 hu p4 p17)
    let p19 := fun hu => cl193 p18 hu
    let p20 := fun hu => cl145 hu p16
    let p21 := fun hu => cl603 a3 hu
    let p22 := fun hu => cl493 hu p20 p21 p17
    let p23 := of_not_ne (fun hu => cl162 p19 p22 hu)
    let p24 := fun hu => cl426 p23 hu
    let p25 := of_not_ne (fun hu => cl170 hu p3 p24)
    let p26 := fun hu => cl406 hu p25
    let p27 := fun hu => cl602 hu p1 p3 p26
    let p28 := of_not_ne (fun hu => cl62 a1 p27 hu)
    let p29 := fun hu => cl404 hu a0
    let p30 := of_not_ne (fun hu => cl118 p26 p29 hu)
    cl333 p28 p30
  have cl675 : col 15 ≠ 0 → col 4 = 2 → col 7 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl671 hu a2)
    let p1 := fun hu => cl300 hu p0
    let p2 := of_not_ne (fun hu => cl667 hu a2)
    let p3 := fun hu => cl203 p2 hu
    let p4 := fun hu => cl674 hu a0 a1 a2
    let p5 := fun hu => cl535 a2 hu
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl403 hu p6
    let p8 := fun hu => cl602 hu p1 p3 p7
    let p9 := of_not_ne (fun hu => cl62 a0 p8 hu)
    let p10 := fun hu => cl210 hu a1
    let p11 := fun hu => cl222 a1 hu
    let p12 := fun hu => cl188 hu a2
    let p13 := fun hu => cl33 a2 hu
    let p14 := of_not_ne (fun hu => cl484 p6 p10 hu p11 p12 p13)
    cl330 p9 p14
  have cl676 : col 4 = 2 → col 7 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl263 a1 hu
    let p1 := fun hu => cl225 a0 hu
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl289 hu p2
    let p4 := of_not_ne (fun hu => cl675 hu a0 a1)
    let p5 := fun hu => cl292 hu p4
    let p6 := of_not_ne (fun hu => cl671 hu a1)
    let p7 := fun hu => cl300 hu p6
    let p8 := of_not_ne (fun hu => cl46 p5 hu p7)
    let p9 := fun hu => cl281 hu p8
    let p10 := fun hu => cl334 p4 hu
    let p11 := fun hu => cl254 a1 hu
    let p12 := of_not_ne (fun hu => cl122 p10 p11 hu)
    let p13 := fun hu => cl288 hu p12
    cl42 p3 p9 p13
  have cl677 : col 15 = 0 → col 7 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl64 a0 hu
    let p1 := fun hu => cl535 a1 hu
    let p2 := of_not_ne (fun hu => cl673 hu a1)
    let p3 := fun hu => cl327 p2 hu
    let p4 := fun hu => cl334 a0 hu
    let p5 := fun hu => cl254 a1 hu
    let p6 := of_not_ne (fun hu => cl122 p4 p5 hu)
    let p7 := fun hu => cl288 hu p6
    let p8 := fun hu => cl676 hu a1
    let p9 := of_not_ne (fun hu => cl671 hu a1)
    let p10 := of_not_ne (fun hu => cl470 p0 p1 p3 p7 p8 hu p9)
    let p11 := of_not_ne (fun hu => cl667 hu a1)
    let p12 := fun hu => cl203 p11 hu
    let p13 := fun hu => cl188 hu a1
    let p14 := of_not_ne (fun hu => cl655 p10 p12 hu p13)
    let p15 := fun hu => cl292 hu a0
    let p16 := fun hu => cl668 hu p3 p15 a1
    let p17 := of_not_ne (fun hu => cl18 p16 hu p8)
    let p18 := fun hu => cl221 p17 hu
    let p19 := fun hu => cl603 a1 hu
    cl556 p14 p18 p19
  have cl679 : col 29 = 2 → col 7 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl677 hu a1
    let p1 := fun hu => cl333 hu a0
    let p2 := of_not_ne (fun hu => cl62 p0 hu p1)
    let p3 := of_not_ne (fun hu => cl671 hu a1)
    let p4 := fun hu => cl300 hu p3
    let p5 := of_not_ne (fun hu => cl667 hu a1)
    let p6 := fun hu => cl203 p5 hu
    let p7 := fun hu => cl120 hu a0
    cl602 p2 p4 p6 p7
  have cl680 : col 7 = 1 → False := fun a0 =>
    let p0 := fun hu => cl263 a0 hu
    let p1 := of_not_ne (fun hu => cl671 hu a0)
    let p2 := fun hu => cl676 hu a0
    let p3 := of_not_ne (fun hu => cl673 hu a0)
    let p4 := fun hu => cl327 p3 hu
    let p5 := fun hu => cl33 a0 hu
    let p6 := fun hu => cl679 hu a0
    let p7 := of_not_ne (fun hu => cl663 hu p1 p2 p4 p5 p6)
    let p8 := fun hu => cl291 p7 hu
    let p9 := of_not_ne (fun hu => cl158 hu p0 p8)
    let p10 := fun hu => cl223 hu p9
    let p11 := of_not_ne (fun hu => cl18 p10 hu p2)
    let p12 := fun hu => cl221 p11 hu
    let p13 := of_not_ne (fun hu => cl154 hu p12 p4)
    let p14 := fun hu => cl364 hu p13
    let p15 := fun hu => cl439 hu
    let p16 := of_not_ne (fun hu => cl82 p14 hu p15)
    let p17 := fun hu => cl362 p16 hu
    let p18 := fun hu => cl436 hu
    let p19 := of_not_ne (fun hu => cl130 hu p17 p18)
    let p20 := fun hu => cl394 hu p19
    let p21 := fun hu => cl435 hu
    let p22 := of_not_ne (fun hu => cl110 p20 hu p21)
    let p23 := fun hu => cl398 p22 hu
    let p24 := fun hu => cl535 a0 hu
    let p25 := of_not_ne (fun hu => cl146 hu p23 p24)
    let p26 := fun hu => cl346 hu p25
    let p27 := fun hu => cl376 hu p25
    let p28 := of_not_ne (fun hu => cl457 hu p26 p27)
    let p29 := fun hu => cl349 hu p28
    let p30 := fun hu => cl251 a0 hu
    let p31 := fun hu => cl677 hu a0
    let p32 := fun hu => cl300 hu p1
    let p33 := of_not_ne (fun hu => cl667 hu a0)
    let p34 := fun hu => cl203 p33 hu
    let p35 := fun hu => cl403 hu p25
    let p36 := fun hu => cl602 hu p32 p34 p35
    let p37 := of_not_ne (fun hu => cl62 p31 p36 hu)
    let p38 := fun hu => cl330 p37 hu
    cl74 p29 p30 p38
  have cl681 : col 43 = 2 → col 2 ≠ 0 → col 7 = 2 → col 14 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl207 hu a0
    let p1 := of_not_ne (fun hu => cl10 a1 hu p0)
    let p2 := fun hu => cl417 hu a0
    let p3 := of_not_ne (fun hu => cl579 a2 a4 hu p2 a3)
    cl200 p1 p3
  have cl682 : col 15 ≠ 1 → col 29 ≠ 0 → col 38 ≠ 2 → col 10 = 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl62 a4 a0 hu)
    let p1 := fun hu => cl333 p0 hu
    let p2 := of_not_ne (fun hu => cl118 a1 hu p1)
    let p3 := fun hu => cl404 p2 hu
    let p4 := fun hu => cl574 hu
    let p5 := of_not_ne (fun hu => cl146 hu p3 p4)
    let p6 := fun hu => cl397 hu p5
    let p7 := fun hu => cl435 hu
    let p8 := of_not_ne (fun hu => cl110 p6 hu p7)
    let p9 := fun hu => cl395 p8 hu
    let p10 := fun hu => cl436 hu
    let p11 := of_not_ne (fun hu => cl130 hu p9 p10)
    let p12 := fun hu => cl361 hu p11
    let p13 := fun hu => cl439 hu
    let p14 := of_not_ne (fun hu => cl82 p12 hu p13)
    let p15 := fun hu => cl365 p14 hu
    let p16 := of_not_ne (fun hu => cl154 hu p15 a2)
    let p17 := fun hu => cl418 hu p16
    let p18 := fun hu => cl626 hu
    let p19 := fun hu => cl383 hu p2
    let p20 := of_not_ne (fun hu => cl102 p18 p19 hu)
    let p21 := fun hu => cl387 p20 hu
    let p22 := of_not_ne (fun hu => cl142 p17 hu p21)
    let p23 := fun hu => cl220 hu p16
    let p24 := of_not_ne (fun hu => cl18 p23 hu a5)
    let p25 := fun hu => cl224 p24 hu
    let p26 := fun hu => cl291 a3 hu
    let p27 := of_not_ne (fun hu => cl158 hu p25 p26)
    let p28 := fun hu => cl262 hu p27
    let p29 := fun hu => cl680 hu
    let p30 := of_not_ne (fun hu => cl30 p28 p29 hu)
    let p31 := fun hu => cl189 hu p30
    let p32 := of_not_ne (fun hu => cl554 p22 p18 hu p31)
    let p33 := fun hu => cl269 hu p32
    let p34 := fun hu => cl249 p30 hu
    let p35 := of_not_ne (fun hu => cl34 hu p33 p34)
    let p36 := fun hu => cl196 hu p35
    let p37 := fun hu => cl218 p24 hu
    let p38 := fun hu => cl285 a3 hu
    let p39 := of_not_ne (fun hu => cl106 hu p37 p38)
    let p40 := fun hu => cl391 p39 hu
    let p41 := fun hu => cl325 hu p16
    let p42 := fun hu => cl681 hu p36 p30 p41 p1
    let p43 := of_not_ne (fun hu => cl174 p40 hu p42)
    let p44 := fun hu => cl206 hu p43
    let p45 := of_not_ne (fun hu => cl10 p36 p44 hu)
    let p46 := of_not_ne (fun hu => cl541 hu p42 p37 a0 p23 p30)
    let p47 := of_not_ne (fun hu => cl584 p46 hu a0 a1)
    cl204 p45 p47
  have cl683 : col 29 ≠ 0 → col 38 ≠ 2 → col 10 = 2 → col 11 ≠ 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl626 hu
    let p1 := of_not_ne (fun hu => cl682 hu a0 a1 a2 a4 a5)
    let p2 := fun hu => cl332 p1 hu
    let p3 := of_not_ne (fun hu => cl118 a0 p2 hu)
    let p4 := fun hu => cl384 hu p3
    let p5 := of_not_ne (fun hu => cl102 p0 hu p4)
    let p6 := fun hu => cl380 p5 hu
    let p7 := fun hu => cl435 hu
    let p8 := of_not_ne (fun hu => cl110 hu p6 p7)
    let p9 := fun hu => cl352 hu p8
    let p10 := of_not_ne (fun hu => cl602 p1 a3 hu a0)
    let p11 := fun hu => cl203 hu p10
    let p12 := fun hu => cl394 p8 hu
    let p13 := fun hu => cl436 hu
    let p14 := of_not_ne (fun hu => cl130 p12 hu p13)
    let p15 := fun hu => cl362 hu p14
    let p16 := fun hu => cl439 hu
    let p17 := of_not_ne (fun hu => cl82 hu p15 p16)
    let p18 := fun hu => cl364 p17 hu
    let p19 := of_not_ne (fun hu => cl154 p18 hu a1)
    let p20 := fun hu => cl221 hu p19
    let p21 := of_not_ne (fun hu => cl18 hu p20 a5)
    let p22 := fun hu => cl217 p21 hu
    let p23 := fun hu => cl293 hu p1
    let p24 := of_not_ne (fun hu => cl552 a2 p22 hu p23)
    let p25 := fun hu => cl207 hu p24
    let p26 := of_not_ne (fun hu => cl10 hu p11 p25)
    let p27 := fun hu => cl199 p26 hu
    let p28 := fun hu => cl329 p1 hu
    let p29 := fun hu => cl44 hu a2
    let p30 := fun hu => cl291 a2 hu
    let p31 := fun hu => cl628 hu p28 p23 p29 p30
    let p32 := fun hu => cl680 hu
    let p33 := of_not_ne (fun hu => cl30 p31 p32 hu)
    let p34 := fun hu => cl258 p33 hu
    let p35 := of_not_ne (fun hu => cl138 p27 hu p34)
    let p36 := fun hu => cl410 hu p35
    let p37 := fun hu => cl417 hu p24
    let p38 := of_not_ne (fun hu => cl126 hu p36 p37)
    let p39 := fun hu => cl412 p38 hu
    let p40 := fun hu => cl267 p33 hu
    let p41 := of_not_ne (fun hu => cl166 p39 hu p40)
    let p42 := fun hu => cl359 hu p41
    let p43 := fun hu => cl322 hu p38
    let p44 := fun hu => cl326 hu p19
    let p45 := of_not_ne (fun hu => cl58 p43 p44 hu)
    let p46 := fun hu => cl318 p45 hu
    cl78 p9 p42 p46
  have cl684 : col 43 = 2 → col 31 ≠ 0 → col 40 ≠ 1 → col 34 ≠ 2 → col 8 ≠ 2 → col 43 ≠ 1 → col 42 ≠ 0 → col 29 ≠ 2 → col 10 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl417 hu a0
    let p1 := of_not_ne (fun hu => cl126 a1 hu p0)
    let p2 := fun hu => cl410 p1 hu
    let p3 := of_not_ne (fun hu => cl138 hu p2 a3)
    let p4 := fun hu => cl199 hu p3
    let p5 := fun hu => cl207 hu a0
    let p6 := of_not_ne (fun hu => cl10 p4 hu p5)
    let p7 := fun hu => cl203 p6 hu
    let p8 := fun hu => cl288 a8 hu
    let p9 := fun hu => cl285 a8 hu
    let p10 := fun hu => cl494 hu p4 a5 p8 a4 p9 a7
    let p11 := of_not_ne (fun hu => cl162 p10 a2 hu)
    let p12 := fun hu => cl426 p11 hu
    cl170 a6 p7 p12
  have cl685 : col 7 = 2 → col 26 ≠ 0 → col 35 ≠ 1 → col 14 ≠ 1 → col 29 = 0 → col 10 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl285 a5 hu
    let p1 := of_not_ne (fun hu => cl106 a1 hu p0)
    let p2 := fun hu => cl392 p1 hu
    let p3 := fun hu => cl120 a4 hu
    let p4 := fun hu => cl495 a0 hu p3
    let p5 := of_not_ne (fun hu => cl58 hu a3 p4)
    let p6 := fun hu => cl322 p5 hu
    let p7 := fun hu => cl382 hu a4
    let p8 := fun hu => cl189 hu a0
    let p9 := fun hu => cl493 hu a2 p7 p8
    let p10 := fun hu => cl258 a0 hu
    let p11 := fun hu => cl249 a0 hu
    let p12 := fun hu => cl406 a4 hu
    let p13 := fun hu => cl684 hu p6 p9 p10 p11 p2 p12 p3 a5
    let p14 := of_not_ne (fun hu => cl174 hu p2 p13)
    let p15 := fun hu => cl205 hu p14
    let p16 := fun hu => cl255 a0 hu
    let p17 := fun hu => cl494 hu p15 p2 p16 p11 p0 p3
    let p18 := of_not_ne (fun hu => cl162 p17 p9 hu)
    let p19 := fun hu => cl426 p18 hu
    let p20 := fun hu => cl298 hu p14
    let p21 := of_not_ne (fun hu => cl552 a5 a1 p13 hu)
    let p22 := fun hu => cl293 p21 hu
    cl511 a4 p19 p20 p22
  have cl686 : col 38 ≠ 2 → col 10 = 2 → col 11 ≠ 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl680 hu
    let p1 := of_not_ne (fun hu => cl683 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => cl403 p1 hu
    let p3 := fun hu => cl574 hu
    let p4 := of_not_ne (fun hu => cl146 p2 hu p3)
    let p5 := fun hu => cl398 hu p4
    let p6 := fun hu => cl435 hu
    let p7 := of_not_ne (fun hu => cl110 hu p5 p6)
    let p8 := fun hu => cl394 p7 hu
    let p9 := fun hu => cl436 hu
    let p10 := of_not_ne (fun hu => cl130 p8 hu p9)
    let p11 := fun hu => cl362 hu p10
    let p12 := fun hu => cl439 hu
    let p13 := of_not_ne (fun hu => cl82 hu p11 p12)
    let p14 := fun hu => cl364 p13 hu
    let p15 := of_not_ne (fun hu => cl154 p14 hu a0)
    let p16 := fun hu => cl221 hu p15
    let p17 := of_not_ne (fun hu => cl18 hu p16 a4)
    let p18 := fun hu => cl217 p17 hu
    let p19 := fun hu => cl419 hu p15
    let p20 := fun hu => cl326 hu p15
    let p21 := fun hu => cl685 hu p18 p19 p20 p1 a1
    let p22 := of_not_ne (fun hu => cl30 hu p0 p21)
    let p23 := fun hu => cl347 hu p4
    let p24 := fun hu => cl377 hu p4
    let p25 := of_not_ne (fun hu => cl448 hu p23 p24)
    let p26 := fun hu => cl350 hu p25
    let p27 := fun hu => cl44 hu a1
    let p28 := fun hu => cl291 a1 hu
    let p29 := of_not_ne (fun hu => cl628 p22 p26 hu p27 p28)
    let p30 := fun hu => cl293 p29 hu
    let p31 := fun hu => cl250 p22 hu
    let p32 := of_not_ne (fun hu => cl74 p31 p26 hu)
    let p33 := fun hu => cl330 hu p32
    cl62 a3 p30 p33
  have cl687 : col 36 = 1 → col 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl347 hu a0
    let p1 := fun hu => cl377 hu a0
    cl448 a1 p0 p1
  have cl688 : col 7 = 0 → col 14 ≠ 2 → col 39 ≠ 2 → col 30 ≠ 2 → col 26 ≠ 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl262 a0 hu
    let p1 := of_not_ne (fun hu => cl158 p0 hu a2)
    let p2 := fun hu => cl224 hu p1
    let p3 := of_not_ne (fun hu => cl18 hu p2 a6)
    let p4 := fun hu => cl217 p3 hu
    let p5 := of_not_ne (fun hu => cl106 p4 hu a4)
    let p6 := fun hu => cl320 hu p5
    let p7 := of_not_ne (fun hu => cl58 hu p6 a1)
    let p8 := fun hu => cl322 p7 hu
    let p9 := fun hu => cl250 a0 hu
    let p10 := fun hu => cl253 a0 hu
    let p11 := of_not_ne (fun hu => cl122 p10 hu a3)
    let p12 := fun hu => cl335 hu p11
    let p13 := of_not_ne (fun hu => cl62 a5 p12 hu)
    let p14 := fun hu => cl330 p13 hu
    let p15 := of_not_ne (fun hu => cl74 p9 hu p14)
    let p16 := fun hu => cl350 p15 hu
    let p17 := fun hu => cl687 hu p16
    let p18 := fun hu => cl518 a0 hu
    let p19 := of_not_ne (fun hu => cl146 hu p17 p18)
    let p20 := fun hu => cl397 hu p19
    let p21 := fun hu => cl435 hu
    let p22 := of_not_ne (fun hu => cl110 p20 hu p21)
    let p23 := fun hu => cl353 hu p22
    let p24 := fun hu => cl265 a0 hu
    let p25 := fun hu => cl514 hu p23 p24 a1
    let p26 := of_not_ne (fun hu => cl126 p8 p25 hu)
    let p27 := fun hu => cl256 a0 hu
    let p28 := fun hu => cl247 a0 hu
    let p29 := fun hu => cl211 hu a0
    let p30 := fun hu => cl187 hu a0
    let p31 := fun hu => cl333 p13 hu
    let p32 := fun hu => cl515 hu p25 a6 p12 p27 p28 p29 p30 p31
    let p33 := fun hu => cl392 p5 hu
    let p34 := of_not_ne (fun hu => cl174 p32 p33 hu)
    cl417 p26 p34
  have cl689 : col 4 = 0 → col 40 ≠ 2 → col 29 = 1 → col 29 ≠ 2 → col 7 = 2 → col 35 ≠ 2 → col 14 ≠ 2 → col 10 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl208 hu a0
    let p1 := of_not_ne (fun hu => cl651 a4 p0 hu a5)
    let p2 := fun hu => cl194 p1 hu
    let p3 := of_not_ne (fun hu => cl162 hu p2 a1)
    let p4 := fun hu => cl217 a0 hu
    let p5 := fun hu => cl285 a7 hu
    let p6 := of_not_ne (fun hu => cl106 p4 hu p5)
    let p7 := fun hu => cl392 p6 hu
    let p8 := fun hu => cl255 a4 hu
    let p9 := fun hu => cl249 a4 hu
    let p10 := of_not_ne (fun hu => cl494 p3 hu p7 p8 p9 p5 a3)
    let p11 := fun hu => cl320 hu p6
    let p12 := of_not_ne (fun hu => cl58 hu p11 a6)
    let p13 := fun hu => cl322 p12 hu
    let p14 := fun hu => cl258 a4 hu
    let p15 := fun hu => cl7 hu p1
    let p16 := of_not_ne (fun hu => cl507 a2 p2 hu a5 p15)
    let p17 := fun hu => cl172 hu p16
    let p18 := fun hu => cl684 hu p13 p2 p14 p9 p7 p17 a3 a7
    let p19 := of_not_ne (fun hu => cl174 hu p7 p18)
    cl205 p10 p19
  have cl690 : col 18 = 1 → col 35 ≠ 2 → col 14 ≠ 2 → col 38 ≠ 1 → col 10 = 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl626 hu
    let p1 := fun hu => cl350 a0 hu
    let p2 := fun hu => cl687 hu p1
    let p3 := fun hu => cl573 a1 hu
    let p4 := of_not_ne (fun hu => cl146 hu p2 p3)
    let p5 := fun hu => cl397 hu p4
    let p6 := fun hu => cl435 hu
    let p7 := of_not_ne (fun hu => cl110 p5 hu p6)
    let p8 := fun hu => cl380 hu p7
    let p9 := of_not_ne (fun hu => cl102 p0 p8 hu)
    let p10 := fun hu => cl390 p9 hu
    let p11 := fun hu => cl403 hu p4
    let p12 := fun hu => cl329 hu a0
    let p13 := of_not_ne (fun hu => cl62 a5 p12 hu)
    let p14 := fun hu => cl333 p13 hu
    let p15 := of_not_ne (fun hu => cl118 p11 hu p14)
    let p16 := fun hu => cl291 a4 hu
    let p17 := fun hu => cl288 a4 hu
    let p18 := fun hu => cl285 a4 hu
    let p19 := fun hu => cl688 hu a2 p16 p17 p18 a5 a6
    let p20 := fun hu => cl251 hu a0
    let p21 := of_not_ne (fun hu => cl30 p19 p20 hu)
    let p22 := fun hu => cl689 hu p10 p15 p14 p21 a1 a2 a4
    let p23 := fun hu => cl213 hu p21
    let p24 := fun hu => cl555 hu p22 a3 p23
    let p25 := of_not_ne (fun hu => cl142 p24 hu a1)
    let p26 := fun hu => cl189 hu p21
    let p27 := of_not_ne (fun hu => cl554 p25 p0 hu p26)
    let p28 := fun hu => cl269 hu p27
    let p29 := fun hu => cl249 p21 hu
    let p30 := of_not_ne (fun hu => cl34 hu p28 p29)
    let p31 := fun hu => cl196 hu p30
    let p32 := of_not_ne (fun hu => cl18 p22 hu a6)
    let p33 := fun hu => cl218 p32 hu
    let p34 := of_not_ne (fun hu => cl106 hu p33 p18)
    let p35 := fun hu => cl391 p34 hu
    let p36 := fun hu => cl319 hu p34
    let p37 := fun hu => cl681 hu p31 p21 p36 p14
    let p38 := of_not_ne (fun hu => cl174 p35 hu p37)
    let p39 := fun hu => cl206 hu p38
    let p40 := of_not_ne (fun hu => cl10 p31 p39 hu)
    let p41 := of_not_ne (fun hu => cl541 hu p37 p33 p12 p22 p21)
    let p42 := of_not_ne (fun hu => cl584 p41 hu p12 p11)
    cl204 p40 p42
  have cl691 : col 4 ≠ 0 → col 36 = 1 → col 7 ≠ 0 → col 35 ≠ 2 → col 38 ≠ 1 → col 26 ≠ 2 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl18 a0 hu a6)
    let p1 := fun hu => cl218 p0 hu
    let p2 := of_not_ne (fun hu => cl649 hu p1 a0 a2 a1)
    let p3 := fun hu => cl680 hu
    let p4 := of_not_ne (fun hu => cl30 a2 p3 hu)
    let p5 := of_not_ne (fun hu => cl106 hu p1 a5)
    let p6 := fun hu => cl319 hu p5
    let p7 := fun hu => cl626 hu
    let p8 := fun hu => cl213 hu p4
    let p9 := fun hu => cl555 hu a0 a4 p8
    let p10 := of_not_ne (fun hu => cl142 p9 hu a3)
    let p11 := fun hu => cl386 hu p10
    let p12 := of_not_ne (fun hu => cl102 p7 p11 hu)
    let p13 := fun hu => cl384 p12 hu
    let p14 := of_not_ne (fun hu => cl681 p2 hu p4 p6 p13)
    let p15 := fun hu => cl189 hu p4
    let p16 := of_not_ne (fun hu => cl554 p10 p7 hu p15)
    let p17 := fun hu => cl269 hu p16
    let p18 := fun hu => cl249 p4 hu
    let p19 := of_not_ne (fun hu => cl34 hu p17 p18)
    cl196 p14 p19
  have cl692 : col 10 = 2 → col 11 ≠ 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl686 hu a0 a1 a2 a3)
    let p1 := fun hu => cl327 hu p0
    let p2 := fun hu => cl291 a0 hu
    let p3 := fun hu => cl288 a0 hu
    let p4 := fun hu => cl285 a0 hu
    let p5 := fun hu => cl688 hu p1 p2 p3 p4 a2 a3
    let p6 := fun hu => cl680 hu
    let p7 := of_not_ne (fun hu => cl30 p5 p6 hu)
    let p8 := fun hu => cl420 hu p0
    let p9 := fun hu => cl157 hu p0
    let p10 := fun hu => cl690 hu p8 p1 p9 a0 a2 a3
    let p11 := fun hu => cl252 p7 hu
    let p12 := of_not_ne (fun hu => cl74 hu p10 p11)
    let p13 := fun hu => cl349 p12 hu
    let p14 := fun hu => cl475 hu p13
    let p15 := fun hu => cl574 hu
    let p16 := of_not_ne (fun hu => cl146 p14 hu p15)
    let p17 := of_not_ne (fun hu => cl691 hu p16 p5 p8 p9 p4 a3)
    let p18 := fun hu => cl217 p17 hu
    let p19 := fun hu => cl208 hu p17
    let p20 := of_not_ne (fun hu => cl651 p7 p19 hu p8)
    let p21 := fun hu => cl191 p20 hu
    let p22 := of_not_ne (fun hu => cl106 p18 hu p4)
    let p23 := fun hu => cl320 hu p22
    let p24 := fun hu => cl685 p7 p18 p21 p23 hu a0
    let p25 := fun hu => cl404 hu p16
    let p26 := of_not_ne (fun hu => cl118 p24 p25 hu)
    let p27 := fun hu => cl333 hu p26
    let p28 := of_not_ne (fun hu => cl62 a2 hu p27)
    let p29 := of_not_ne (fun hu => cl602 p28 a1 hu p24)
    let p30 := fun hu => cl203 hu p29
    let p31 := fun hu => cl293 hu p28
    let p32 := of_not_ne (fun hu => cl552 a0 p18 hu p31)
    let p33 := fun hu => cl207 hu p32
    let p34 := of_not_ne (fun hu => cl10 hu p30 p33)
    let p35 := fun hu => cl199 p34 hu
    let p36 := of_not_ne (fun hu => cl58 hu p23 p1)
    let p37 := fun hu => cl322 p36 hu
    let p38 := fun hu => cl417 hu p32
    let p39 := of_not_ne (fun hu => cl126 p37 hu p38)
    let p40 := fun hu => cl410 p39 hu
    let p41 := fun hu => cl258 p7 hu
    cl138 p35 p40 p41
  have cl693 : col 42 ≠ 2 → col 29 ≠ 2 → col 10 = 0 → col 40 ≠ 1 → col 1 ≠ 0 → col 35 ≠ 2 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl551 a2 hu a0 a6
    let p1 := fun hu => cl507 hu a3 a0 a5 a4
    cl118 p0 p1 a1
  have cl694 : col 4 = 0 → col 38 = 2 → col 7 = 2 → col 10 ≠ 2 → col 11 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl208 hu a0
    let p1 := fun hu => cl420 hu a1
    let p2 := of_not_ne (fun hu => cl651 a2 p0 hu p1)
    let p3 := fun hu => cl194 p2 hu
    let p4 := fun hu => cl223 a0 hu
    let p5 := fun hu => cl264 a2 hu
    let p6 := of_not_ne (fun hu => cl158 p4 hu p5)
    let p7 := fun hu => cl290 hu p6
    let p8 := of_not_ne (fun hu => cl42 hu p7 a3)
    let p9 := fun hu => cl280 p8 hu
    let p10 := of_not_ne (fun hu => cl46 p9 hu a4)
    let p11 := fun hu => cl293 p10 hu
    let p12 := of_not_ne (fun hu => cl62 a5 p11 hu)
    let p13 := fun hu => cl333 p12 hu
    let p14 := fun hu => cl7 hu p2
    let p15 := fun hu => cl255 a2 hu
    let p16 := of_not_ne (fun hu => cl693 hu p13 p8 p3 p14 p1 p15)
    let p17 := fun hu => cl426 hu p16
    let p18 := of_not_ne (fun hu => cl162 hu p3 p17)
    let p19 := fun hu => cl296 p10 hu
    let p20 := fun hu => cl249 a2 hu
    let p21 := of_not_ne (fun hu => cl547 p18 p19 hu p20)
    let p22 := fun hu => cl199 p21 hu
    let p23 := fun hu => cl258 a2 hu
    let p24 := of_not_ne (fun hu => cl138 p22 hu p23)
    let p25 := fun hu => cl410 hu p24
    let p26 := fun hu => cl11 p21 hu
    let p27 := of_not_ne (fun hu => cl559 p10 p3 p14 p1 hu p26 p13)
    let p28 := fun hu => cl417 hu p27
    let p29 := of_not_ne (fun hu => cl126 hu p25 p28)
    let p30 := fun hu => cl322 hu p29
    let p31 := fun hu => cl217 a0 hu
    let p32 := fun hu => cl393 hu p27
    let p33 := of_not_ne (fun hu => cl106 p31 hu p32)
    let p34 := fun hu => cl320 hu p33
    let p35 := fun hu => cl327 hu a1
    cl58 p30 p34 p35
  have cl695 : col 38 = 2 → col 7 = 2 → col 11 ≠ 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl420 hu a0
    let p1 := fun hu => cl692 hu a2 a3 a4
    let p2 := fun hu => cl694 hu a0 a1 p1 a2 a3
    let p3 := fun hu => cl157 hu a0
    let p4 := fun hu => cl213 hu a1
    let p5 := fun hu => cl555 hu p2 p3 p4
    let p6 := of_not_ne (fun hu => cl142 p5 hu p0)
    let p7 := fun hu => cl626 hu
    let p8 := fun hu => cl189 hu a1
    let p9 := of_not_ne (fun hu => cl554 p6 p7 hu p8)
    let p10 := fun hu => cl269 hu p9
    let p11 := fun hu => cl249 a1 hu
    let p12 := of_not_ne (fun hu => cl34 hu p10 p11)
    let p13 := fun hu => cl196 hu p12
    let p14 := of_not_ne (fun hu => cl18 p2 hu a4)
    let p15 := fun hu => cl218 p14 hu
    let p16 := fun hu => cl264 a1 hu
    let p17 := fun hu => cl561 hu p15 p2 p16
    let p18 := of_not_ne (fun hu => cl42 p17 hu p1)
    let p19 := fun hu => cl281 p18 hu
    let p20 := of_not_ne (fun hu => cl46 hu p19 a2)
    let p21 := fun hu => cl295 p20 hu
    let p22 := fun hu => cl425 p9 hu
    let p23 := of_not_ne (fun hu => cl170 p21 p22 hu)
    let p24 := fun hu => cl204 hu p23
    let p25 := of_not_ne (fun hu => cl10 p13 hu p24)
    let p26 := fun hu => cl206 p25 hu
    let p27 := fun hu => cl224 p14 hu
    let p28 := fun hu => cl287 p18 hu
    let p29 := fun hu => cl209 hu p14
    let p30 := fun hu => cl327 hu a0
    let p31 := of_not_ne (fun hu => cl524 p0 p26 a2 hu a3 p27 p28 p29 p30)
    let p32 := fun hu => cl200 p25 hu
    let p33 := fun hu => cl258 a1 hu
    let p34 := of_not_ne (fun hu => cl138 hu p32 p33)
    cl409 p31 p34
  have cl696 : col 3 = 0 → col 35 ≠ 2 → col 7 = 2 → col 11 ≠ 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl214 a0 hu
    let p1 := of_not_ne (fun hu => cl142 p0 hu a1)
    let p2 := fun hu => cl626 hu
    let p3 := fun hu => cl189 hu a2
    let p4 := of_not_ne (fun hu => cl554 p1 p2 hu p3)
    let p5 := fun hu => cl269 hu p4
    let p6 := fun hu => cl249 a2 hu
    let p7 := of_not_ne (fun hu => cl34 hu p5 p6)
    let p8 := fun hu => cl196 hu p7
    let p9 := fun hu => cl208 a0 hu
    let p10 := of_not_ne (fun hu => cl18 p9 hu a5)
    let p11 := fun hu => cl224 p10 hu
    let p12 := fun hu => cl218 p10 hu
    let p13 := fun hu => cl264 a2 hu
    let p14 := fun hu => cl561 hu p12 p9 p13
    let p15 := fun hu => cl692 hu a3 a4 a5
    let p16 := of_not_ne (fun hu => cl42 p14 hu p15)
    let p17 := fun hu => cl287 p16 hu
    let p18 := fun hu => cl15 a0 hu
    let p19 := fun hu => cl386 hu p1
    let p20 := of_not_ne (fun hu => cl102 p2 p19 hu)
    let p21 := fun hu => cl384 p20 hu
    let p22 := fun hu => cl495 a2 hu p21
    let p23 := fun hu => cl522 hu a1 a3 a4 p11 p17 p18 p22
    let p24 := fun hu => cl221 p10 hu
    let p25 := fun hu => cl695 hu a2 a3 a4 a5
    let p26 := of_not_ne (fun hu => cl154 hu p24 p25)
    let p27 := fun hu => cl325 hu p26
    let p28 := fun hu => cl681 hu p8 a2 p27 p21
    let p29 := of_not_ne (fun hu => cl174 p23 hu p28)
    let p30 := fun hu => cl206 hu p29
    let p31 := fun hu => cl281 p16 hu
    let p32 := of_not_ne (fun hu => cl46 hu p31 a3)
    let p33 := fun hu => cl295 p32 hu
    let p34 := fun hu => cl425 p4 hu
    let p35 := of_not_ne (fun hu => cl170 p33 p34 hu)
    let p36 := fun hu => cl204 hu p35
    cl10 p8 p30 p36
  have cl697 : col 35 ≠ 2 → col 7 = 2 → col 11 ≠ 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl696 hu a0 a1 a2 a3 a4
    let p1 := fun hu => cl213 hu a1
    let p2 := of_not_ne (fun hu => cl14 p0 hu p1)
    let p3 := fun hu => cl209 p2 hu
    let p4 := of_not_ne (fun hu => cl18 hu p3 a4)
    let p5 := fun hu => cl220 p4 hu
    let p6 := fun hu => cl695 hu a1 a2 a3 a4
    let p7 := of_not_ne (fun hu => cl154 p5 hu p6)
    let p8 := fun hu => cl326 hu p7
    let p9 := fun hu => cl223 p4 hu
    let p10 := fun hu => cl264 a1 hu
    let p11 := of_not_ne (fun hu => cl158 p9 hu p10)
    let p12 := fun hu => cl290 hu p11
    let p13 := fun hu => cl692 hu a2 a3 a4
    let p14 := of_not_ne (fun hu => cl42 hu p12 p13)
    let p15 := fun hu => cl280 p14 hu
    let p16 := of_not_ne (fun hu => cl46 p15 hu a2)
    let p17 := fun hu => cl293 p16 hu
    let p18 := of_not_ne (fun hu => cl62 a3 p17 hu)
    let p19 := fun hu => cl333 p18 hu
    let p20 := fun hu => cl495 a1 hu p19
    let p21 := of_not_ne (fun hu => cl58 hu p8 p20)
    let p22 := fun hu => cl322 p21 hu
    let p23 := fun hu => cl215 p2 hu
    let p24 := fun hu => cl626 hu
    let p25 := fun hu => cl189 hu a1
    let p26 := fun hu => cl493 hu p23 p24 p25
    let p27 := of_not_ne (fun hu => cl651 a1 p0 hu a0)
    let p28 := fun hu => cl7 hu p27
    let p29 := fun hu => cl255 a1 hu
    let p30 := of_not_ne (fun hu => cl693 hu p19 p14 p26 p28 a0 p29)
    let p31 := fun hu => cl426 hu p30
    let p32 := of_not_ne (fun hu => cl162 hu p26 p31)
    let p33 := fun hu => cl296 p16 hu
    let p34 := fun hu => cl249 a1 hu
    let p35 := of_not_ne (fun hu => cl547 p32 p33 hu p34)
    let p36 := fun hu => cl199 p35 hu
    let p37 := fun hu => cl258 a1 hu
    let p38 := of_not_ne (fun hu => cl138 p36 hu p37)
    let p39 := fun hu => cl410 hu p38
    let p40 := fun hu => cl11 p35 hu
    let p41 := of_not_ne (fun hu => cl559 p16 p26 p28 a0 hu p40 p19)
    let p42 := fun hu => cl417 hu p41
    cl126 p22 p39 p42
  have cl698 : col 7 = 2 → col 11 ≠ 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl697 hu a0 a1 a2 a3)
    let p1 := fun hu => cl626 hu
    let p2 := of_not_ne (fun hu => cl556 p0 hu p1)
    let p3 := fun hu => cl326 hu p2
    let p4 := fun hu => cl221 hu p2
    let p5 := of_not_ne (fun hu => cl18 hu p4 a3)
    let p6 := fun hu => cl223 p5 hu
    let p7 := fun hu => cl264 a0 hu
    let p8 := of_not_ne (fun hu => cl158 p6 hu p7)
    let p9 := fun hu => cl290 hu p8
    let p10 := fun hu => cl692 hu a1 a2 a3
    let p11 := of_not_ne (fun hu => cl42 hu p9 p10)
    let p12 := fun hu => cl280 p11 hu
    let p13 := of_not_ne (fun hu => cl46 p12 hu a1)
    let p14 := fun hu => cl293 p13 hu
    let p15 := of_not_ne (fun hu => cl62 a2 p14 hu)
    let p16 := fun hu => cl333 p15 hu
    let p17 := fun hu => cl495 a0 hu p16
    let p18 := of_not_ne (fun hu => cl58 hu p3 p17)
    let p19 := fun hu => cl322 p18 hu
    let p20 := fun hu => cl145 hu p0
    let p21 := fun hu => cl189 hu a0
    let p22 := fun hu => cl493 hu p20 p1 p21
    let p23 := fun hu => cl387 hu p0
    let p24 := of_not_ne (fun hu => cl102 p1 hu p23)
    let p25 := fun hu => cl383 p24 hu
    let p26 := of_not_ne (fun hu => cl118 hu p25 p16)
    let p27 := of_not_ne (fun hu => cl511 p26 hu p12 p14)
    let p28 := fun hu => cl426 hu p27
    let p29 := of_not_ne (fun hu => cl162 hu p22 p28)
    let p30 := fun hu => cl296 p13 hu
    let p31 := fun hu => cl249 a0 hu
    let p32 := of_not_ne (fun hu => cl547 p29 p30 hu p31)
    let p33 := fun hu => cl199 p32 hu
    let p34 := fun hu => cl258 a0 hu
    let p35 := of_not_ne (fun hu => cl138 p33 hu p34)
    let p36 := fun hu => cl410 hu p35
    let p37 := fun hu => cl205 p32 hu
    let p38 := fun hu => cl299 p13 hu
    let p39 := of_not_ne (fun hu => cl174 p37 p38 hu)
    let p40 := fun hu => cl417 hu p39
    cl126 p19 p36 p40
  have cl699 : col 35 = 2 → col 11 ≠ 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl626 hu
    let p1 := fun hu => cl387 hu a0
    let p2 := of_not_ne (fun hu => cl102 p0 hu p1)
    let p3 := fun hu => cl380 p2 hu
    let p4 := fun hu => cl435 hu
    let p5 := of_not_ne (fun hu => cl110 hu p3 p4)
    let p6 := fun hu => cl397 p5 hu
    let p7 := fun hu => cl574 hu
    let p8 := of_not_ne (fun hu => cl146 p6 hu p7)
    let p9 := fun hu => cl680 hu
    let p10 := fun hu => cl698 hu a1 a2 a3
    let p11 := of_not_ne (fun hu => cl30 hu p9 p10)
    let p12 := fun hu => cl211 hu p11
    let p13 := fun hu => cl216 hu a0
    let p14 := of_not_ne (fun hu => cl14 p12 hu p13)
    let p15 := fun hu => cl209 p14 hu
    let p16 := of_not_ne (fun hu => cl18 hu p15 a3)
    let p17 := fun hu => cl217 p16 hu
    let p18 := fun hu => cl250 p11 hu
    let p19 := fun hu => cl347 hu p8
    let p20 := fun hu => cl377 hu p8
    let p21 := of_not_ne (fun hu => cl448 hu p19 p20)
    let p22 := fun hu => cl350 hu p21
    let p23 := of_not_ne (fun hu => cl74 p18 p22 hu)
    let p24 := fun hu => cl330 hu p23
    let p25 := of_not_ne (fun hu => cl62 a2 hu p24)
    let p26 := fun hu => cl293 hu p25
    let p27 := of_not_ne (fun hu => cl46 hu p26 a1)
    let p28 := fun hu => cl280 hu p27
    let p29 := fun hu => cl692 hu a1 a2 a3
    let p30 := of_not_ne (fun hu => cl42 p28 hu p29)
    let p31 := fun hu => cl284 p30 hu
    let p32 := of_not_ne (fun hu => cl106 p17 p31 hu)
    let p33 := fun hu => cl321 hu p32
    let p34 := fun hu => cl265 p11 hu
    let p35 := fun hu => cl259 p11 hu
    let p36 := of_not_ne (fun hu => cl637 p8 p33 p34 p35 hu)
    let p37 := fun hu => cl298 p27 hu
    let p38 := fun hu => cl393 p32 hu
    let p39 := of_not_ne (fun hu => cl174 p37 hu p38)
    cl416 p36 p39
  have cl700 : col 36 = 0 → col 29 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl626 hu
    let p1 := fun hu => cl397 hu a0
    let p2 := fun hu => cl435 hu
    let p3 := of_not_ne (fun hu => cl110 p1 hu p2)
    let p4 := fun hu => cl380 hu p3
    let p5 := fun hu => cl403 hu a0
    let p6 := of_not_ne (fun hu => cl118 p5 a1 hu)
    let p7 := fun hu => cl384 hu p6
    cl102 p0 p4 p7
  have cl701 : col 43 ≠ 2 → col 36 = 1 → col 43 ≠ 0 → col 26 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl174 a2 hu a0)
    let p1 := fun hu => cl206 hu p0
    let p2 := fun hu => cl667 p1 hu
    let p3 := of_not_ne (fun hu => cl30 hu p2 a4)
    let p4 := fun hu => cl265 p3 hu
    let p5 := fun hu => cl259 p3 hu
    let p6 := fun hu => cl416 hu p0
    let p7 := of_not_ne (fun hu => cl637 a1 hu p4 p5 p6)
    let p8 := of_not_ne (fun hu => cl643 p1 a4 hu a3 a0)
    let p9 := fun hu => cl217 p8 hu
    let p10 := of_not_ne (fun hu => cl106 p9 a3 hu)
    cl321 p7 p10
  have cl702 : col 10 = 1 → col 11 ≠ 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl680 hu
    let p1 := fun hu => cl698 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl253 p2 hu
    let p4 := fun hu => cl287 a0 hu
    let p5 := of_not_ne (fun hu => cl122 p3 p4 hu)
    let p6 := fun hu => cl336 hu p5
    let p7 := of_not_ne (fun hu => cl62 a2 hu p6)
    let p8 := fun hu => cl332 p7 hu
    let p9 := fun hu => cl700 hu p8
    let p10 := fun hu => cl574 hu
    let p11 := of_not_ne (fun hu => cl146 p9 hu p10)
    let p12 := fun hu => cl398 hu p11
    let p13 := fun hu => cl435 hu
    let p14 := of_not_ne (fun hu => cl110 hu p12 p13)
    let p15 := fun hu => cl394 p14 hu
    let p16 := fun hu => cl436 hu
    let p17 := of_not_ne (fun hu => cl130 p15 hu p16)
    let p18 := fun hu => cl362 hu p17
    let p19 := fun hu => cl439 hu
    let p20 := of_not_ne (fun hu => cl82 hu p18 p19)
    let p21 := fun hu => cl364 p20 hu
    let p22 := fun hu => cl284 a0 hu
    let p23 := fun hu => cl281 a0 hu
    let p24 := of_not_ne (fun hu => cl46 hu p23 a1)
    let p25 := fun hu => cl298 p24 hu
    let p26 := of_not_ne (fun hu => cl701 hu p11 p25 p22 p1)
    let p27 := fun hu => cl393 hu p26
    let p28 := of_not_ne (fun hu => cl106 hu p22 p27)
    let p29 := fun hu => cl217 hu p28
    let p30 := of_not_ne (fun hu => cl18 p29 hu a3)
    let p31 := fun hu => cl221 p30 hu
    let p32 := fun hu => cl319 hu p28
    let p33 := fun hu => cl352 hu p14
    let p34 := fun hu => cl259 p2 hu
    let p35 := fun hu => cl422 p11 hu
    let p36 := of_not_ne (fun hu => cl150 p34 p35 hu)
    let p37 := fun hu => cl357 hu p36
    let p38 := of_not_ne (fun hu => cl78 p33 hu p37)
    let p39 := fun hu => cl317 hu p38
    let p40 := of_not_ne (fun hu => cl58 p32 p39 hu)
    let p41 := fun hu => cl327 p40 hu
    cl154 p21 p31 p41
  have cl703 : col 4 ≠ 0 → col 36 = 0 → col 29 ≠ 2 → col 15 ≠ 1 → col 35 ≠ 2 → col 7 ≠ 2 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl18 a0 hu a6)
    let p1 := fun hu => cl218 p0 hu
    let p2 := of_not_ne (fun hu => cl645 a1 a5 a0 p1 hu)
    let p3 := fun hu => cl393 hu p2
    let p4 := fun hu => cl680 hu
    let p5 := of_not_ne (fun hu => cl30 hu p4 a5)
    let p6 := fun hu => cl262 p5 hu
    let p7 := fun hu => cl253 p5 hu
    let p8 := fun hu => cl247 p5 hu
    let p9 := fun hu => cl187 hu p5
    cl506 p0 a4 p3 a3 p6 p7 p8 p9 a2
  have cl704 : col 11 ≠ 2 → col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl702 hu a0 a1 a2
    let p1 := fun hu => cl692 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl680 hu
    let p4 := fun hu => cl698 hu a0 a1 a2
    let p5 := of_not_ne (fun hu => cl30 hu p3 p4)
    let p6 := fun hu => cl250 p5 hu
    let p7 := fun hu => cl280 p2 hu
    let p8 := of_not_ne (fun hu => cl46 p7 hu a0)
    let p9 := fun hu => cl293 p8 hu
    let p10 := of_not_ne (fun hu => cl62 a1 p9 hu)
    let p11 := fun hu => cl330 p10 hu
    let p12 := of_not_ne (fun hu => cl74 p6 hu p11)
    let p13 := fun hu => cl350 p12 hu
    let p14 := fun hu => cl687 hu p13
    let p15 := fun hu => cl574 hu
    let p16 := of_not_ne (fun hu => cl146 hu p14 p15)
    let p17 := fun hu => cl397 hu p16
    let p18 := fun hu => cl435 hu
    let p19 := of_not_ne (fun hu => cl110 p17 hu p18)
    let p20 := fun hu => cl353 hu p19
    let p21 := fun hu => cl265 p5 hu
    let p22 := fun hu => cl333 p10 hu
    let p23 := fun hu => cl699 hu a0 a1 a2
    let p24 := of_not_ne (fun hu => cl703 hu p16 p22 p9 p23 p4 a2)
    let p25 := fun hu => cl220 p24 hu
    let p26 := fun hu => cl395 p19 hu
    let p27 := fun hu => cl436 hu
    let p28 := of_not_ne (fun hu => cl130 hu p26 p27)
    let p29 := fun hu => cl361 hu p28
    let p30 := fun hu => cl439 hu
    let p31 := of_not_ne (fun hu => cl82 p29 hu p30)
    let p32 := fun hu => cl365 p31 hu
    let p33 := of_not_ne (fun hu => cl154 p25 p32 hu)
    let p34 := fun hu => cl327 hu p33
    let p35 := fun hu => cl514 hu p20 p21 p34
    let p36 := fun hu => cl256 p5 hu
    let p37 := fun hu => cl247 p5 hu
    let p38 := fun hu => cl211 hu p5
    let p39 := fun hu => cl187 hu p5
    let p40 := fun hu => cl515 hu p35 a2 p9 p36 p37 p38 p39 p22
    let p41 := fun hu => cl299 p8 hu
    let p42 := of_not_ne (fun hu => cl174 p40 p41 hu)
    let p43 := fun hu => cl393 hu p42
    let p44 := fun hu => cl417 hu p42
    let p45 := of_not_ne (fun hu => cl126 hu p35 p44)
    let p46 := fun hu => cl322 hu p45
    let p47 := of_not_ne (fun hu => cl520 p8 p1 a1 hu)
    let p48 := fun hu => cl125 p47 hu
    let p49 := of_not_ne (fun hu => cl688 p5 p34 hu p48 p43 a1 a2)
    let p50 := fun hu => cl161 hu p49
    cl601 p2 p43 p46 p50 p32
  have cl705 : col 26 = 1 → col 30 ≠ 1 → col 29 ≠ 1 → col 43 ≠ 2 → col 42 ≠ 2 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl625 a0 hu
    let p1 := fun hu => cl671 a3 hu
    let p2 := fun hu => cl284 hu a0
    let p3 := of_not_ne (fun hu => cl42 hu p2 a5)
    let p4 := fun hu => cl286 p3 hu
    let p5 := of_not_ne (fun hu => cl122 p4 a1 hu)
    let p6 := fun hu => cl255 hu p5
    let p7 := of_not_ne (fun hu => cl30 hu p1 p6)
    let p8 := fun hu => cl256 p7 hu
    let p9 := fun hu => cl392 a0 hu
    let p10 := of_not_ne (fun hu => cl174 hu p9 a3)
    let p11 := fun hu => cl415 hu p10
    let p12 := fun hu => cl265 p7 hu
    let p13 := fun hu => cl700 hu a2
    let p14 := fun hu => cl574 hu
    let p15 := of_not_ne (fun hu => cl146 p13 hu p14)
    let p16 := fun hu => cl398 hu p15
    let p17 := fun hu => cl435 hu
    let p18 := of_not_ne (fun hu => cl110 hu p16 p17)
    let p19 := fun hu => cl352 hu p18
    let p20 := fun hu => cl259 p7 hu
    let p21 := fun hu => cl422 p15 hu
    let p22 := of_not_ne (fun hu => cl150 p20 p21 hu)
    let p23 := fun hu => cl357 hu p22
    let p24 := of_not_ne (fun hu => cl78 p19 hu p23)
    let p25 := fun hu => cl359 p24 hu
    let p26 := of_not_ne (fun hu => cl166 p12 p25 hu)
    let p27 := fun hu => cl414 hu p26
    let p28 := of_not_ne (fun hu => cl126 p11 hu p27)
    let p29 := fun hu => cl410 p28 hu
    let p30 := of_not_ne (fun hu => cl138 p8 p29 hu)
    let p31 := fun hu => cl201 hu p30
    let p32 := of_not_ne (fun hu => cl531 p31 a3 hu p11 p29)
    let p33 := fun hu => cl203 p32 hu
    let p34 := of_not_ne (fun hu => cl170 hu p33 a4)
    let p35 := fun hu => cl424 hu p34
    let p36 := fun hu => cl247 p7 hu
    let p37 := fun hu => cl197 p32 hu
    let p38 := of_not_ne (fun hu => cl34 p36 p37 hu)
    let p39 := fun hu => cl270 p38 hu
    let p40 := of_not_ne (fun hu => cl162 p35 hu p39)
    let p41 := fun hu => cl389 hu p40
    let p42 := fun hu => cl406 hu p34
    let p43 := of_not_ne (fun hu => cl118 p42 a2 hu)
    let p44 := fun hu => cl384 hu p43
    cl102 p0 p41 p44
  have cl706 : col 7 ≠ 2 → col 14 ≠ 2 → col 26 ≠ 1 → col 29 ≠ 1 → col 43 ≠ 2 → col 42 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl671 a4 hu
    let p1 := of_not_ne (fun hu => cl30 hu p0 a0)
    let p2 := fun hu => cl256 p1 hu
    let p3 := fun hu => cl700 hu a3
    let p4 := fun hu => cl574 hu
    let p5 := of_not_ne (fun hu => cl146 p3 hu p4)
    let p6 := fun hu => cl265 p1 hu
    let p7 := fun hu => cl259 p1 hu
    let p8 := of_not_ne (fun hu => cl637 p5 a1 p6 p7 hu)
    let p9 := fun hu => cl410 p8 hu
    let p10 := of_not_ne (fun hu => cl138 p2 p9 hu)
    let p11 := fun hu => cl201 hu p10
    let p12 := fun hu => cl127 hu p8
    let p13 := of_not_ne (fun hu => cl531 p11 a4 hu p12 p9)
    let p14 := fun hu => cl203 p13 hu
    let p15 := of_not_ne (fun hu => cl170 hu p14 a5)
    let p16 := fun hu => cl406 hu p15
    let p17 := of_not_ne (fun hu => cl118 p16 a3 hu)
    let p18 := fun hu => cl424 hu p15
    let p19 := fun hu => cl247 p1 hu
    let p20 := fun hu => cl197 p13 hu
    let p21 := of_not_ne (fun hu => cl34 p19 p20 hu)
    let p22 := fun hu => cl270 p21 hu
    let p23 := of_not_ne (fun hu => cl162 p18 hu p22)
    let p24 := fun hu => cl389 hu p23
    let p25 := of_not_ne (fun hu => cl701 a4 p5 hu a2 a0)
    let p26 := fun hu => cl391 hu p25
    let p27 := of_not_ne (fun hu => cl106 p26 a2 hu)
    let p28 := fun hu => cl219 hu p27
    let p29 := fun hu => cl211 hu p1
    let p30 := fun hu => cl513 hu p24 p28 p29
    let p31 := fun hu => cl194 hu p23
    cl655 p17 p14 p30 p31
  have cl707 : col 4 = 0 → col 30 ≠ 1 → col 29 ≠ 1 → col 43 ≠ 2 → col 42 ≠ 2 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl217 a0 hu
    let p1 := fun hu => cl705 hu a1 a2 a3 a4 a5
    let p2 := of_not_ne (fun hu => cl106 p0 p1 hu)
    let p3 := fun hu => cl321 hu p2
    let p4 := of_not_ne (fun hu => cl706 hu p3 p1 a2 a3 a4)
    let p5 := fun hu => cl255 p4 hu
    let p6 := of_not_ne (fun hu => cl122 hu a1 p5)
    let p7 := fun hu => cl286 hu p6
    let p8 := fun hu => cl223 a0 hu
    let p9 := fun hu => cl264 p4 hu
    let p10 := of_not_ne (fun hu => cl158 p8 hu p9)
    let p11 := fun hu => cl290 hu p10
    cl42 p7 p11 a5
  have cl708 : col 15 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl704 hu a0 a1)
    let p1 := fun hu => cl300 p0 hu
    let p2 := fun hu => cl294 p0 hu
    let p3 := of_not_ne (fun hu => cl62 a0 hu p2)
    let p4 := fun hu => cl332 p3 hu
    let p5 := fun hu => cl700 hu p4
    let p6 := fun hu => cl574 hu
    let p7 := of_not_ne (fun hu => cl146 p5 hu p6)
    let p8 := fun hu => cl335 p3 hu
    let p9 := fun hu => cl297 p0 hu
    let p10 := fun hu => cl282 hu p0
    let p11 := fun hu => cl705 hu p8 p4 p1 p9 p10
    let p12 := fun hu => cl707 hu p8 p4 p1 p9 p10
    let p13 := of_not_ne (fun hu => cl649 p1 p11 p12 hu p7)
    let p14 := fun hu => cl32 p13 hu
    let p15 := of_not_ne (fun hu => cl701 p1 p7 hu p11 p14)
    let p16 := fun hu => cl391 hu p15
    let p17 := of_not_ne (fun hu => cl706 p14 hu p11 p4 p1 p9)
    let p18 := fun hu => cl321 p17 hu
    cl106 p16 p11 p18
  have cl709 : col 29 ≠ 1 → col 7 ≠ 2 → col 26 ≠ 1 → col 11 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl300 a3 hu
    let p1 := fun hu => cl297 a3 hu
    let p2 := of_not_ne (fun hu => cl706 a1 hu a2 a0 p0 p1)
    let p3 := fun hu => cl321 p2 hu
    let p4 := of_not_ne (fun hu => cl106 hu a2 p3)
    let p5 := fun hu => cl700 hu a0
    let p6 := fun hu => cl574 hu
    let p7 := of_not_ne (fun hu => cl146 p5 hu p6)
    let p8 := of_not_ne (fun hu => cl701 p0 p7 hu a2 a1)
    cl391 p4 p8
  have cl710 : col 7 ≠ 2 → col 26 ≠ 1 → col 11 = 2 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl300 a2 hu
    let p1 := fun hu => cl671 p0 hu
    let p2 := of_not_ne (fun hu => cl30 hu p1 a0)
    let p3 := of_not_ne (fun hu => cl709 hu a0 a1 a2)
    let p4 := fun hu => cl404 p3 hu
    let p5 := fun hu => cl574 hu
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl644 p2 p6 hu a3 a1 p0
    let p8 := fun hu => cl297 a2 hu
    let p9 := fun hu => cl247 p2 hu
    let p10 := fun hu => cl211 hu p2
    let p11 := fun hu => cl187 hu p2
    let p12 := of_not_ne (fun hu => cl516 p3 p8 hu a3 p9 p10 p11)
    let p13 := fun hu => cl206 p12 hu
    cl174 p7 p13 p0
  have cl711 : col 26 ≠ 1 → col 11 = 2 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl297 a1 hu
    let p1 := of_not_ne (fun hu => cl708 hu a2)
    let p2 := fun hu => cl328 p1 hu
    let p3 := of_not_ne (fun hu => cl710 hu a0 a1 a2)
    let p4 := fun hu => cl252 p3 hu
    let p5 := of_not_ne (fun hu => cl74 p2 hu p4)
    let p6 := fun hu => cl350 p5 hu
    let p7 := fun hu => cl687 hu p6
    let p8 := fun hu => cl574 hu
    let p9 := of_not_ne (fun hu => cl146 hu p7 p8)
    let p10 := of_not_ne (fun hu => cl700 p9 hu)
    let p11 := fun hu => cl121 p10 hu
    let p12 := fun hu => cl48 hu a1
    let p13 := fun hu => cl63 p1 hu
    let p14 := fun hu => cl255 p3 hu
    let p15 := fun hu => cl540 hu p12 p13 p14
    let p16 := fun hu => cl282 hu a1
    let p17 := of_not_ne (fun hu => cl42 hu p15 p16)
    let p18 := fun hu => cl300 a1 hu
    let p19 := of_not_ne (fun hu => cl541 p12 p18 a0 p13 hu p3)
    let p20 := fun hu => cl208 hu p19
    let p21 := fun hu => cl213 hu p3
    let p22 := of_not_ne (fun hu => cl14 p20 hu p21)
    let p23 := fun hu => cl215 p22 hu
    let p24 := fun hu => cl626 hu
    let p25 := fun hu => cl189 hu p3
    let p26 := fun hu => cl493 hu p23 p24 p25
    let p27 := fun hu => cl397 hu p9
    let p28 := fun hu => cl435 hu
    let p29 := of_not_ne (fun hu => cl110 p27 hu p28)
    let p30 := fun hu => cl380 hu p29
    let p31 := fun hu => cl513 hu p30 a2 p20
    let p32 := of_not_ne (fun hu => cl693 p0 p11 p17 p26 hu p31 p14)
    let p33 := of_not_ne (fun hu => cl651 p3 p20 hu p31)
    cl7 p32 p33
  have cl712 : col 7 = 2 → col 2 ≠ 0 → col 3 ≠ 0 → col 43 ≠ 1 → col 26 ≠ 2 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl626 hu
    let p1 := fun hu => cl252 a0 hu
    let p2 := of_not_ne (fun hu => cl74 a5 hu p1)
    let p3 := fun hu => cl350 p2 hu
    let p4 := fun hu => cl687 hu p3
    let p5 := fun hu => cl574 hu
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl397 hu p6
    let p8 := fun hu => cl435 hu
    let p9 := of_not_ne (fun hu => cl110 p7 hu p8)
    let p10 := fun hu => cl380 hu p9
    let p11 := of_not_ne (fun hu => cl102 p0 p10 hu)
    let p12 := fun hu => cl255 a0 hu
    let p13 := fun hu => cl249 a0 hu
    let p14 := of_not_ne (fun hu => cl700 p6 hu)
    let p15 := fun hu => cl121 p14 hu
    let p16 := fun hu => cl494 hu a1 a3 p12 p13 a4 p15
    let p17 := fun hu => cl213 hu a0
    let p18 := of_not_ne (fun hu => cl14 a2 hu p17)
    let p19 := fun hu => cl215 p18 hu
    let p20 := fun hu => cl189 hu a0
    let p21 := fun hu => cl493 hu p19 p0 p20
    let p22 := of_not_ne (fun hu => cl162 p16 p21 hu)
    cl390 p11 p22
  have cl713 : col 29 = 1 → col 11 = 2 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl711 hu a1 a2)
    let p1 := fun hu => cl392 p0 hu
    let p2 := fun hu => cl300 a1 hu
    let p3 := of_not_ne (fun hu => cl174 hu p1 p2)
    let p4 := fun hu => cl332 hu a0
    let p5 := fun hu => cl671 p2 hu
    let p6 := fun hu => cl218 hu p0
    let p7 := of_not_ne (fun hu => cl18 hu p6 a2)
    let p8 := fun hu => cl208 hu p7
    let p9 := fun hu => cl407 a0 hu
    let p10 := fun hu => cl297 a1 hu
    let p11 := of_not_ne (fun hu => cl170 hu p9 p10)
    let p12 := fun hu => cl424 hu p11
    let p13 := fun hu => cl626 hu
    let p14 := fun hu => cl383 hu a0
    let p15 := of_not_ne (fun hu => cl102 p13 p14 hu)
    let p16 := fun hu => cl390 p15 hu
    let p17 := of_not_ne (fun hu => cl162 p12 hu p16)
    let p18 := fun hu => cl194 hu p17
    let p19 := fun hu => cl387 p15 hu
    let p20 := fun hu => cl651 hu p8 p18 p19
    let p21 := of_not_ne (fun hu => cl30 hu p5 p20)
    let p22 := fun hu => cl256 p21 hu
    let p23 := fun hu => cl247 p21 hu
    let p24 := fun hu => cl187 hu p21
    let p25 := fun hu => cl121 a0 hu
    let p26 := of_not_ne (fun hu => cl515 p3 hu a2 p4 p22 p23 p8 p24 p25)
    let p27 := fun hu => cl404 a0 hu
    let p28 := fun hu => cl574 hu
    let p29 := of_not_ne (fun hu => cl146 hu p27 p28)
    let p30 := fun hu => cl397 hu p29
    let p31 := fun hu => cl435 hu
    let p32 := of_not_ne (fun hu => cl110 p30 hu p31)
    let p33 := fun hu => cl353 hu p32
    let p34 := fun hu => cl265 p21 hu
    let p35 := of_not_ne (fun hu => cl514 p26 p33 p34 hu)
    let p36 := fun hu => cl220 p7 hu
    let p37 := fun hu => cl395 p32 hu
    let p38 := fun hu => cl436 hu
    let p39 := of_not_ne (fun hu => cl130 hu p37 p38)
    let p40 := fun hu => cl361 hu p39
    let p41 := fun hu => cl439 hu
    let p42 := of_not_ne (fun hu => cl82 p40 hu p41)
    let p43 := fun hu => cl365 p42 hu
    let p44 := of_not_ne (fun hu => cl154 p36 p43 hu)
    cl327 p35 p44
  have cl714 : col 11 = 2 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl300 a0 hu
    let p1 := fun hu => cl671 p0 hu
    let p2 := of_not_ne (fun hu => cl711 hu a0 a1)
    let p3 := fun hu => cl392 p2 hu
    let p4 := of_not_ne (fun hu => cl174 hu p3 p0)
    let p5 := fun hu => cl205 hu p4
    let p6 := fun hu => cl218 hu p2
    let p7 := of_not_ne (fun hu => cl18 hu p6 a1)
    let p8 := fun hu => cl208 hu p7
    let p9 := fun hu => cl109 p2 hu
    let p10 := of_not_ne (fun hu => cl708 hu a1)
    let p11 := fun hu => cl328 p10 hu
    let p12 := fun hu => cl712 hu p5 p8 p3 p9 p11
    let p13 := of_not_ne (fun hu => cl30 hu p1 p12)
    let p14 := fun hu => cl256 p13 hu
    let p15 := fun hu => cl415 hu p4
    let p16 := fun hu => cl265 p13 hu
    let p17 := fun hu => cl713 hu a0 a1
    let p18 := fun hu => cl700 hu p17
    let p19 := fun hu => cl574 hu
    let p20 := of_not_ne (fun hu => cl146 p18 hu p19)
    let p21 := fun hu => cl398 hu p20
    let p22 := fun hu => cl435 hu
    let p23 := of_not_ne (fun hu => cl110 hu p21 p22)
    let p24 := fun hu => cl352 hu p23
    let p25 := fun hu => cl259 p13 hu
    let p26 := fun hu => cl422 p20 hu
    let p27 := of_not_ne (fun hu => cl150 p25 p26 hu)
    let p28 := fun hu => cl357 hu p27
    let p29 := of_not_ne (fun hu => cl78 p24 hu p28)
    let p30 := fun hu => cl359 p29 hu
    let p31 := of_not_ne (fun hu => cl166 p16 p30 hu)
    let p32 := fun hu => cl414 hu p31
    let p33 := of_not_ne (fun hu => cl126 p15 hu p32)
    let p34 := fun hu => cl410 p33 hu
    let p35 := of_not_ne (fun hu => cl138 p14 p34 hu)
    let p36 := fun hu => cl201 hu p35
    let p37 := of_not_ne (fun hu => cl531 p36 p0 hu p15 p34)
    let p38 := fun hu => cl203 p37 hu
    let p39 := fun hu => cl297 a0 hu
    let p40 := of_not_ne (fun hu => cl170 hu p38 p39)
    let p41 := fun hu => cl424 hu p40
    let p42 := fun hu => cl626 hu
    let p43 := fun hu => cl331 p10 hu
    let p44 := of_not_ne (fun hu => cl118 p43 p17 hu)
    let p45 := fun hu => cl384 hu p44
    let p46 := of_not_ne (fun hu => cl102 p42 hu p45)
    let p47 := fun hu => cl389 p46 hu
    let p48 := fun hu => cl247 p13 hu
    let p49 := fun hu => cl197 p37 hu
    let p50 := of_not_ne (fun hu => cl34 p48 p49 hu)
    let p51 := fun hu => cl270 p50 hu
    cl162 p41 p47 p51
  have cl715 : col 29 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl708 hu a1)
    let p1 := fun hu => cl292 hu p0
    let p2 := fun hu => cl714 hu a1
    let p3 := of_not_ne (fun hu => cl46 p1 hu p2)
    let p4 := fun hu => cl299 p3 hu
    let p5 := fun hu => cl331 p0 hu
    let p6 := of_not_ne (fun hu => cl118 p5 a0 hu)
    let p7 := fun hu => cl408 p6 hu
    let p8 := fun hu => cl63 p0 hu
    let p9 := of_not_ne (fun hu => cl614 p7 p8 hu p2 p5)
    let p10 := fun hu => cl202 hu p9
    let p11 := fun hu => cl680 hu
    let p12 := fun hu => cl328 p0 hu
    let p13 := fun hu => cl700 hu a0
    let p14 := fun hu => cl574 hu
    let p15 := of_not_ne (fun hu => cl146 p13 hu p14)
    let p16 := fun hu => cl347 hu p15
    let p17 := fun hu => cl377 hu p15
    let p18 := of_not_ne (fun hu => cl448 hu p16 p17)
    let p19 := fun hu => cl350 hu p18
    let p20 := of_not_ne (fun hu => cl74 p12 p19 hu)
    let p21 := fun hu => cl252 hu p20
    let p22 := of_not_ne (fun hu => cl30 hu p11 p21)
    let p23 := fun hu => cl247 p22 hu
    let p24 := fun hu => cl424 hu p9
    let p25 := fun hu => cl626 hu
    let p26 := fun hu => cl384 hu p6
    let p27 := of_not_ne (fun hu => cl102 p25 hu p26)
    let p28 := fun hu => cl389 p27 hu
    let p29 := of_not_ne (fun hu => cl162 p24 p28 hu)
    let p30 := fun hu => cl270 hu p29
    let p31 := of_not_ne (fun hu => cl34 p23 hu p30)
    let p32 := fun hu => cl197 hu p31
    let p33 := of_not_ne (fun hu => cl10 p10 p32 hu)
    let p34 := fun hu => cl207 p33 hu
    let p35 := of_not_ne (fun hu => cl174 hu p4 p34)
    let p36 := fun hu => cl415 hu p35
    let p37 := fun hu => cl256 p22 hu
    let p38 := fun hu => cl201 p33 hu
    let p39 := of_not_ne (fun hu => cl138 p37 hu p38)
    let p40 := fun hu => cl410 hu p39
    let p41 := fun hu => cl265 p22 hu
    let p42 := fun hu => cl398 hu p15
    let p43 := fun hu => cl435 hu
    let p44 := of_not_ne (fun hu => cl110 hu p42 p43)
    let p45 := fun hu => cl352 hu p44
    let p46 := fun hu => cl259 p22 hu
    let p47 := fun hu => cl422 p15 hu
    let p48 := of_not_ne (fun hu => cl150 p46 p47 hu)
    let p49 := fun hu => cl357 hu p48
    let p50 := of_not_ne (fun hu => cl78 p45 hu p49)
    let p51 := fun hu => cl359 p50 hu
    let p52 := of_not_ne (fun hu => cl166 p41 p51 hu)
    let p53 := fun hu => cl414 hu p52
    cl126 p36 p40 p53
  have cl716 : col 8 ≠ 2 → col 8 ≠ 0 → col 2 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl626 hu
    let p1 := of_not_ne (fun hu => cl715 hu a3)
    let p2 := fun hu => cl383 hu p1
    let p3 := of_not_ne (fun hu => cl102 p0 p2 hu)
    let p4 := fun hu => cl407 p1 hu
    let p5 := fun hu => cl547 hu p4 a2 a0
    let p6 := of_not_ne (fun hu => cl34 a1 hu a0)
    let p7 := fun hu => cl269 p6 hu
    let p8 := of_not_ne (fun hu => cl162 p5 p7 hu)
    cl390 p3 p8
  have cl717 : col 8 ≠ 0 → col 43 = 0 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl715 hu a2)
    let p1 := fun hu => cl404 p0 hu
    let p2 := fun hu => cl415 hu a1
    let p3 := fun hu => cl568 p2 hu
    let p4 := of_not_ne (fun hu => cl146 hu p1 p3)
    let p5 := fun hu => cl397 hu p4
    let p6 := fun hu => cl435 hu
    let p7 := of_not_ne (fun hu => cl110 p5 hu p6)
    let p8 := fun hu => cl395 p7 hu
    let p9 := fun hu => cl436 hu
    let p10 := of_not_ne (fun hu => cl130 hu p8 p9)
    let p11 := fun hu => cl361 hu p10
    let p12 := fun hu => cl439 hu
    let p13 := of_not_ne (fun hu => cl82 p11 hu p12)
    let p14 := fun hu => cl121 p0 hu
    let p15 := of_not_ne (fun hu => cl708 hu a2)
    let p16 := fun hu => cl63 p15 hu
    let p17 := fun hu => cl626 hu
    let p18 := fun hu => cl383 hu p0
    let p19 := of_not_ne (fun hu => cl102 p17 p18 hu)
    let p20 := fun hu => cl387 p19 hu
    let p21 := fun hu => cl205 hu a1
    let p22 := of_not_ne (fun hu => cl716 hu a0 p21 a2)
    let p23 := fun hu => cl249 hu p22
    let p24 := of_not_ne (fun hu => cl703 hu p4 p14 p16 p20 p23 a2)
    let p25 := fun hu => cl220 p24 hu
    let p26 := fun hu => cl176 a1 hu
    let p27 := fun hu => cl671 p26 hu
    let p28 := of_not_ne (fun hu => cl30 hu p27 p23)
    let p29 := fun hu => cl256 p28 hu
    let p30 := fun hu => cl211 hu p28
    let p31 := fun hu => cl187 hu p28
    let p32 := of_not_ne (fun hu => cl515 a1 hu a2 p16 p29 a0 p30 p31 p14)
    let p33 := fun hu => cl353 hu p7
    let p34 := fun hu => cl265 p28 hu
    let p35 := of_not_ne (fun hu => cl514 p32 p33 p34 hu)
    let p36 := fun hu => cl327 p35 hu
    let p37 := of_not_ne (fun hu => cl154 p25 hu p36)
    cl365 p13 p37
  have cl718 : col 43 = 0 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl298 hu a0
    let p1 := fun hu => cl176 a0 hu
    let p2 := of_not_ne (fun hu => cl708 hu a1)
    let p3 := fun hu => cl63 p2 hu
    let p4 := of_not_ne (fun hu => cl717 hu a0 a1)
    let p5 := fun hu => cl247 hu p4
    let p6 := fun hu => cl671 p1 hu
    let p7 := of_not_ne (fun hu => cl30 p5 p6 hu)
    let p8 := fun hu => cl268 p4 hu
    let p9 := fun hu => cl626 hu
    let p10 := of_not_ne (fun hu => cl715 hu a1)
    let p11 := fun hu => cl383 hu p10
    let p12 := of_not_ne (fun hu => cl102 p9 p11 hu)
    let p13 := fun hu => cl390 p12 hu
    let p14 := of_not_ne (fun hu => cl162 p8 hu p13)
    let p15 := fun hu => cl194 hu p14
    let p16 := fun hu => cl387 p12 hu
    let p17 := of_not_ne (fun hu => cl651 p7 hu p15 p16)
    let p18 := fun hu => cl208 p17 hu
    let p19 := of_not_ne (fun hu => cl541 p0 p1 hu p3 p18 p7)
    let p20 := fun hu => cl15 p17 hu
    let p21 := fun hu => cl121 p10 hu
    let p22 := fun hu => cl495 p7 hu p21
    cl544 p19 p16 p18 p20 p22
  have cl719 : col 8 = 0 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl718 hu a1
    let p1 := of_not_ne (fun hu => cl708 hu a1)
    let p2 := fun hu => cl292 hu p1
    let p3 := fun hu => cl714 hu a1
    let p4 := of_not_ne (fun hu => cl46 p2 hu p3)
    let p5 := fun hu => cl299 p4 hu
    let p6 := of_not_ne (fun hu => cl174 p0 p5 hu)
    let p7 := fun hu => cl626 hu
    let p8 := of_not_ne (fun hu => cl715 hu a1)
    let p9 := fun hu => cl383 hu p8
    let p10 := of_not_ne (fun hu => cl102 p7 p9 hu)
    let p11 := fun hu => cl387 p10 hu
    let p12 := fun hu => cl247 hu a0
    let p13 := fun hu => cl680 hu
    let p14 := of_not_ne (fun hu => cl30 p12 p13 hu)
    let p15 := fun hu => cl268 a0 hu
    let p16 := fun hu => cl390 p10 hu
    let p17 := of_not_ne (fun hu => cl162 p15 hu p16)
    let p18 := fun hu => cl194 hu p17
    let p19 := of_not_ne (fun hu => cl651 p14 hu p18 p11)
    let p20 := fun hu => cl208 p19 hu
    let p21 := fun hu => cl15 p19 hu
    let p22 := fun hu => cl196 hu a0
    let p23 := fun hu => cl121 p8 hu
    let p24 := of_not_ne (fun hu => cl681 p6 p22 p14 hu p23)
    let p25 := fun hu => cl322 p24 hu
    let p26 := fun hu => cl495 p14 hu p23
    cl543 p6 p11 p20 p21 p25 p26
  have cl720 : col 7 = 2 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl626 hu
    let p1 := fun hu => cl719 hu a1
    let p2 := fun hu => cl249 a0 hu
    let p3 := of_not_ne (fun hu => cl34 p1 hu p2)
    let p4 := fun hu => cl269 p3 hu
    let p5 := fun hu => cl189 hu a0
    let p6 := fun hu => cl554 hu p0 p4 p5
    let p7 := of_not_ne (fun hu => cl715 hu a1)
    let p8 := fun hu => cl383 hu p7
    let p9 := of_not_ne (fun hu => cl102 p0 p8 hu)
    let p10 := fun hu => cl387 p9 hu
    let p11 := of_not_ne (fun hu => cl142 hu p6 p10)
    let p12 := fun hu => cl214 hu p11
    let p13 := fun hu => cl213 hu a0
    let p14 := of_not_ne (fun hu => cl14 p12 hu p13)
    let p15 := fun hu => cl209 p14 hu
    let p16 := of_not_ne (fun hu => cl18 hu p15 a1)
    let p17 := fun hu => cl217 p16 hu
    let p18 := of_not_ne (fun hu => cl716 p2 p1 hu a1)
    let p19 := fun hu => cl199 p18 hu
    let p20 := fun hu => cl258 a0 hu
    let p21 := of_not_ne (fun hu => cl138 p19 hu p20)
    let p22 := fun hu => cl410 hu p21
    let p23 := fun hu => cl718 hu a1
    let p24 := of_not_ne (fun hu => cl708 hu a1)
    let p25 := fun hu => cl292 hu p24
    let p26 := fun hu => cl714 hu a1
    let p27 := of_not_ne (fun hu => cl46 p25 hu p26)
    let p28 := fun hu => cl299 p27 hu
    let p29 := of_not_ne (fun hu => cl174 p23 p28 hu)
    let p30 := fun hu => cl417 hu p29
    let p31 := of_not_ne (fun hu => cl126 hu p22 p30)
    let p32 := fun hu => cl322 hu p31
    let p33 := fun hu => cl121 p7 hu
    let p34 := fun hu => cl495 a0 hu p33
    let p35 := of_not_ne (fun hu => cl58 p32 hu p34)
    let p36 := fun hu => cl320 p35 hu
    let p37 := fun hu => cl393 hu p29
    cl106 p17 p36 p37
  have cl721 : col 4 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl715 hu a0)
    let p1 := fun hu => cl404 p0 hu
    let p2 := fun hu => cl574 hu
    let p3 := of_not_ne (fun hu => cl146 hu p1 p2)
    let p4 := fun hu => cl121 p0 hu
    let p5 := of_not_ne (fun hu => cl708 hu a0)
    let p6 := fun hu => cl63 p5 hu
    let p7 := fun hu => cl383 hu p0
    let p8 := fun hu => cl680 hu
    let p9 := fun hu => cl720 hu a0
    let p10 := of_not_ne (fun hu => cl30 hu p8 p9)
    let p11 := fun hu => cl211 hu p10
    let p12 := fun hu => cl513 hu p7 a0 p11
    let p13 := of_not_ne (fun hu => cl703 hu p3 p4 p6 p12 p9 a0)
    let p14 := fun hu => cl217 p13 hu
    let p15 := fun hu => cl718 hu a0
    let p16 := fun hu => cl292 hu p5
    let p17 := fun hu => cl714 hu a0
    let p18 := of_not_ne (fun hu => cl46 p16 hu p17)
    let p19 := fun hu => cl299 p18 hu
    let p20 := of_not_ne (fun hu => cl174 p15 p19 hu)
    let p21 := fun hu => cl393 hu p20
    let p22 := of_not_ne (fun hu => cl106 p14 hu p21)
    let p23 := fun hu => cl320 hu p22
    let p24 := fun hu => cl220 p13 hu
    let p25 := fun hu => cl397 hu p3
    let p26 := fun hu => cl435 hu
    let p27 := of_not_ne (fun hu => cl110 p25 hu p26)
    let p28 := fun hu => cl395 p27 hu
    let p29 := fun hu => cl436 hu
    let p30 := of_not_ne (fun hu => cl130 hu p28 p29)
    let p31 := fun hu => cl361 hu p30
    let p32 := fun hu => cl439 hu
    let p33 := of_not_ne (fun hu => cl82 p31 hu p32)
    let p34 := fun hu => cl365 p33 hu
    let p35 := of_not_ne (fun hu => cl154 p24 p34 hu)
    let p36 := fun hu => cl327 hu p35
    let p37 := of_not_ne (fun hu => cl58 hu p23 p36)
    let p38 := fun hu => cl353 hu p27
    let p39 := fun hu => cl265 p10 hu
    let p40 := fun hu => cl514 hu p38 p39 p36
    let p41 := fun hu => cl417 hu p20
    let p42 := of_not_ne (fun hu => cl126 hu p40 p41)
    cl322 p37 p42
  have cl722 : col 4 = 0 → False := fun a0 =>
    let p0 := fun hu => cl20 a0 hu
    cl721 p0
  have cl724 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl210 a0 hu
    cl721 p0
  have cl725 : col 26 = 2 → False := fun a0 =>
    let p0 := fun hu => cl219 hu a0
    cl721 p0
  have cl726 : col 38 = 2 → False := fun a0 =>
    let p0 := fun hu => cl222 hu a0
    cl721 p0
  have cl727 : col 39 = 2 → False := fun a0 =>
    let p0 := fun hu => cl225 hu a0
    cl721 p0
  have cl729 : col 38 ≠ 1 → col 35 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl726 hu
    let p1 := of_not_ne (fun hu => cl154 hu a0 p0)
    let p2 := fun hu => cl418 hu p1
    let p3 := fun hu => cl626 hu
    let p4 := fun hu => cl556 hu a0 p3
    cl142 p2 a1 p4
  have cl730 : col 7 = 0 → col 29 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl211 hu a0
    let p1 := fun hu => cl724 hu
    let p2 := of_not_ne (fun hu => cl14 p0 hu p1)
    let p3 := fun hu => cl215 p2 hu
    let p4 := of_not_ne (fun hu => cl729 hu p3)
    let p5 := fun hu => cl365 hu p4
    let p6 := fun hu => cl439 hu
    let p7 := of_not_ne (fun hu => cl82 hu p5 p6)
    let p8 := fun hu => cl361 p7 hu
    let p9 := fun hu => cl436 hu
    let p10 := of_not_ne (fun hu => cl130 p8 hu p9)
    let p11 := fun hu => cl395 hu p10
    let p12 := fun hu => cl435 hu
    let p13 := of_not_ne (fun hu => cl110 hu p11 p12)
    let p14 := fun hu => cl397 p13 hu
    let p15 := fun hu => cl518 a0 hu
    let p16 := of_not_ne (fun hu => cl146 p14 hu p15)
    let p17 := fun hu => cl347 hu p16
    let p18 := fun hu => cl377 hu p16
    let p19 := of_not_ne (fun hu => cl448 hu p17 p18)
    let p20 := fun hu => cl350 hu p19
    let p21 := fun hu => cl404 hu p16
    let p22 := of_not_ne (fun hu => cl118 hu p21 a1)
    let p23 := fun hu => cl331 hu p22
    let p24 := fun hu => cl250 a0 hu
    let p25 := of_not_ne (fun hu => cl74 p24 p20 hu)
    let p26 := fun hu => cl330 hu p25
    let p27 := of_not_ne (fun hu => cl62 p23 hu p26)
    let p28 := fun hu => cl293 hu p27
    let p29 := fun hu => cl727 hu
    let p30 := of_not_ne (fun hu => cl628 a0 p20 p28 hu p29)
    let p31 := fun hu => cl722 hu
    let p32 := of_not_ne (fun hu => cl561 p30 hu p31 p29)
    let p33 := fun hu => cl335 p27 hu
    let p34 := fun hu => cl280 p30 hu
    let p35 := of_not_ne (fun hu => cl46 p34 p28 hu)
    let p36 := fun hu => cl300 p35 hu
    let p37 := fun hu => cl297 p35 hu
    let p38 := fun hu => cl44 p30 hu
    cl705 p32 p33 p21 p36 p37 p38
  have cl731 : col 29 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl626 hu
    let p1 := fun hu => cl730 hu a0
    let p2 := fun hu => cl680 hu
    let p3 := of_not_ne (fun hu => cl30 p1 p2 hu)
    let p4 := fun hu => cl249 p3 hu
    let p5 := of_not_ne (fun hu => cl34 a1 hu p4)
    let p6 := fun hu => cl269 p5 hu
    let p7 := fun hu => cl189 hu p3
    let p8 := fun hu => cl554 hu p0 p6 p7
    let p9 := of_not_ne (fun hu => cl729 hu p8)
    let p10 := fun hu => cl326 hu p9
    let p11 := fun hu => cl495 p3 hu a0
    let p12 := of_not_ne (fun hu => cl58 hu p10 p11)
    let p13 := fun hu => cl322 p12 hu
    let p14 := fun hu => cl197 hu p5
    let p15 := fun hu => cl319 p12 hu
    let p16 := fun hu => cl725 hu
    let p17 := of_not_ne (fun hu => cl106 p15 hu p16)
    let p18 := fun hu => cl284 hu p17
    let p19 := fun hu => cl365 hu p9
    let p20 := fun hu => cl439 hu
    let p21 := of_not_ne (fun hu => cl82 hu p19 p20)
    let p22 := fun hu => cl361 p21 hu
    let p23 := fun hu => cl436 hu
    let p24 := of_not_ne (fun hu => cl130 p22 hu p23)
    let p25 := fun hu => cl395 hu p24
    let p26 := fun hu => cl435 hu
    let p27 := of_not_ne (fun hu => cl110 hu p25 p26)
    let p28 := fun hu => cl397 p27 hu
    let p29 := fun hu => cl574 hu
    let p30 := of_not_ne (fun hu => cl146 p28 hu p29)
    let p31 := fun hu => cl404 hu p30
    let p32 := of_not_ne (fun hu => cl118 hu p31 a0)
    let p33 := fun hu => cl685 p3 p15 p8 p10 p32 hu
    let p34 := of_not_ne (fun hu => cl42 hu p18 p33)
    let p35 := fun hu => cl255 p3 hu
    let p36 := of_not_ne (fun hu => cl551 p34 p32 hu p35)
    let p37 := fun hu => cl204 hu p36
    let p38 := of_not_ne (fun hu => cl10 hu p14 p37)
    let p39 := fun hu => cl199 p38 hu
    let p40 := fun hu => cl258 p3 hu
    let p41 := of_not_ne (fun hu => cl138 p39 hu p40)
    let p42 := fun hu => cl410 hu p41
    let p43 := fun hu => cl205 p38 hu
    let p44 := fun hu => cl392 p17 hu
    let p45 := of_not_ne (fun hu => cl174 p43 p44 hu)
    let p46 := fun hu => cl417 hu p45
    cl126 p13 p42 p46
  have cl732 : col 31 = 0 → col 41 ≠ 2 → col 25 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl322 hu a0
    let p1 := fun hu => cl386 a2 hu
    let p2 := of_not_ne (fun hu => cl729 hu p1)
    let p3 := fun hu => cl326 hu p2
    let p4 := of_not_ne (fun hu => cl58 p0 p3 hu)
    let p5 := fun hu => cl380 a2 hu
    let p6 := fun hu => cl435 hu
    let p7 := of_not_ne (fun hu => cl110 hu p5 p6)
    let p8 := fun hu => cl352 hu p7
    let p9 := fun hu => cl412 a0 hu
    let p10 := of_not_ne (fun hu => cl166 p9 hu a1)
    let p11 := fun hu => cl359 hu p10
    let p12 := of_not_ne (fun hu => cl78 p8 p11 hu)
    cl318 p4 p12
  have cl733 : col 31 = 1 → col 30 ≠ 1 → col 11 ≠ 1 → col 2 ≠ 1 → col 34 ≠ 2 → col 29 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl121 hu a5
    let p1 := of_not_ne (fun hu => cl715 p0 hu)
    let p2 := fun hu => cl722 hu
    let p3 := fun hu => cl410 a0 hu
    let p4 := of_not_ne (fun hu => cl138 hu p3 a4)
    let p5 := fun hu => cl199 hu p4
    let p6 := of_not_ne (fun hu => cl10 p5 a3 hu)
    let p7 := fun hu => cl207 p6 hu
    let p8 := of_not_ne (fun hu => cl633 p1 p2 hu p7)
    let p9 := fun hu => cl408 a5 hu
    let p10 := of_not_ne (fun hu => cl705 p8 a1 p0 p7 p9 hu)
    let p11 := fun hu => cl107 hu p8
    cl552 p10 p11 p7 a2
  have cl734 : col 7 = 2 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl720 a0 hu)
    let p1 := fun hu => cl722 hu
    let p2 := fun hu => cl267 a0 hu
    let p3 := fun hu => cl626 hu
    let p4 := of_not_ne (fun hu => cl731 hu a1)
    let p5 := fun hu => cl384 hu p4
    let p6 := of_not_ne (fun hu => cl102 p3 hu p5)
    let p7 := fun hu => cl732 hu p2 p6
    let p8 := fun hu => cl121 hu p4
    let p9 := fun hu => cl700 hu p8
    let p10 := fun hu => cl574 hu
    let p11 := of_not_ne (fun hu => cl146 p9 hu p10)
    let p12 := fun hu => cl347 hu p11
    let p13 := fun hu => cl377 hu p11
    let p14 := of_not_ne (fun hu => cl448 hu p12 p13)
    let p15 := fun hu => cl350 hu p14
    let p16 := fun hu => cl252 a0 hu
    let p17 := of_not_ne (fun hu => cl74 hu p15 p16)
    let p18 := fun hu => cl328 hu p17
    let p19 := fun hu => cl333 hu p4
    let p20 := of_not_ne (fun hu => cl62 p18 hu p19)
    let p21 := fun hu => cl335 p20 hu
    let p22 := fun hu => cl293 hu p20
    let p23 := fun hu => cl249 a0 hu
    let p24 := of_not_ne (fun hu => cl34 a1 hu p23)
    let p25 := fun hu => cl197 hu p24
    let p26 := fun hu => cl258 a0 hu
    let p27 := fun hu => cl733 hu p21 p22 p25 p26 p4
    let p28 := of_not_ne (fun hu => cl126 p7 p27 hu)
    let p29 := fun hu => cl417 p28 hu
    let p30 := of_not_ne (fun hu => cl633 p0 p1 hu p29)
    let p31 := fun hu => cl408 p4 hu
    let p32 := of_not_ne (fun hu => cl705 p30 p21 p8 p29 p31 hu)
    let p33 := fun hu => cl107 hu p30
    cl552 p32 p33 p29 p22
  have cl735 : col 42 = 0 → col 2 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl424 hu a0
    let p1 := fun hu => cl626 hu
    let p2 := of_not_ne (fun hu => cl731 hu a2)
    let p3 := fun hu => cl384 hu p2
    let p4 := of_not_ne (fun hu => cl102 p1 hu p3)
    let p5 := fun hu => cl389 p4 hu
    let p6 := fun hu => cl202 hu a0
    let p7 := of_not_ne (fun hu => cl10 p6 hu a1)
    let p8 := fun hu => cl197 p7 hu
    let p9 := of_not_ne (fun hu => cl34 a2 p8 hu)
    let p10 := fun hu => cl270 p9 hu
    cl162 p0 p5 p10
  have cl736 : col 43 = 2 → col 8 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl680 hu
    let p1 := fun hu => cl734 hu a1
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := of_not_ne (fun hu => cl731 hu a1)
    let p4 := fun hu => cl408 p3 hu
    let p5 := fun hu => cl207 hu a0
    let p6 := fun hu => cl735 hu p5 a1
    let p7 := fun hu => cl300 hu a0
    let p8 := fun hu => cl120 hu p3
    let p9 := of_not_ne (fun hu => cl614 p4 hu p6 p7 p8)
    let p10 := fun hu => cl329 p9 hu
    let p11 := fun hu => cl293 hu p9
    let p12 := fun hu => cl727 hu
    let p13 := of_not_ne (fun hu => cl628 p2 p10 p11 hu p12)
    let p14 := of_not_ne (fun hu => cl46 hu p11 p7)
    cl280 p13 p14
  have cl737 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl680 hu
    let p1 := fun hu => cl734 hu a0
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl256 p2 hu
    let p4 := of_not_ne (fun hu => cl721 hu)
    let p5 := fun hu => cl722 hu
    let p6 := fun hu => cl736 hu a0
    let p7 := of_not_ne (fun hu => cl633 p4 p5 hu p6)
    let p8 := fun hu => cl392 p7 hu
    let p9 := of_not_ne (fun hu => cl174 hu p8 p6)
    let p10 := fun hu => cl415 hu p9
    let p11 := fun hu => cl265 p2 hu
    let p12 := fun hu => cl626 hu
    let p13 := of_not_ne (fun hu => cl731 hu a0)
    let p14 := fun hu => cl384 hu p13
    let p15 := of_not_ne (fun hu => cl102 p12 hu p14)
    let p16 := fun hu => cl380 p15 hu
    let p17 := fun hu => cl435 hu
    let p18 := of_not_ne (fun hu => cl110 hu p16 p17)
    let p19 := fun hu => cl352 hu p18
    let p20 := fun hu => cl259 p2 hu
    let p21 := fun hu => cl121 hu p13
    let p22 := fun hu => cl700 hu p21
    let p23 := fun hu => cl574 hu
    let p24 := of_not_ne (fun hu => cl146 p22 hu p23)
    let p25 := fun hu => cl422 p24 hu
    let p26 := of_not_ne (fun hu => cl150 p20 p25 hu)
    let p27 := fun hu => cl357 hu p26
    let p28 := of_not_ne (fun hu => cl78 p19 hu p27)
    let p29 := fun hu => cl359 p28 hu
    let p30 := of_not_ne (fun hu => cl166 p11 p29 hu)
    let p31 := fun hu => cl414 hu p30
    let p32 := of_not_ne (fun hu => cl126 p10 hu p31)
    let p33 := fun hu => cl410 p32 hu
    let p34 := of_not_ne (fun hu => cl138 p3 p33 hu)
    let p35 := fun hu => cl201 hu p34
    let p36 := of_not_ne (fun hu => cl531 p35 p6 hu p10 p33)
    let p37 := fun hu => cl735 hu p35 a0
    let p38 := fun hu => cl408 p13 hu
    let p39 := of_not_ne (fun hu => cl170 p37 hu p38)
    cl203 p36 p39
  have cl740 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl196 a0 hu
    cl737 p0
  have cl741 : col 7 = 0 → False := fun a0 =>
    let p0 := fun hu => cl247 a0 hu
    cl737 p0
  have cl742 : col 40 = 0 → False := fun a0 =>
    let p0 := fun hu => cl268 hu a0
    cl737 p0
  have cl743 : col 7 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl741 hu
    let p1 := fun hu => cl680 hu
    cl30 p0 p1 a0
  have cl744 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl189 a0 hu
    cl743 p0
  have cl745 : col 18 = 2 → False := fun a0 =>
    let p0 := fun hu => cl252 hu a0
    cl743 p0
  have cl747 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl258 hu a0
    cl743 p0
  have cl750 : col 15 = 1 → col 42 ≠ 2 → col 43 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl63 hu a0
    let p1 := of_not_ne (fun hu => cl708 p0 hu)
    let p2 := fun hu => cl722 hu
    let p3 := of_not_ne (fun hu => cl633 p1 p2 hu a2)
    let p4 := fun hu => cl335 a0 hu
    let p5 := fun hu => cl332 a0 hu
    let p6 := of_not_ne (fun hu => cl705 p3 p4 p5 a2 a1 hu)
    let p7 := fun hu => cl107 hu p3
    let p8 := fun hu => cl293 hu a0
    cl552 p6 p7 a2 p8
  have cl751 : col 18 ≠ 0 → col 26 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl625 a1 hu
    let p1 := fun hu => cl745 hu
    let p2 := of_not_ne (fun hu => cl74 a0 hu p1)
    let p3 := fun hu => cl350 p2 hu
    let p4 := fun hu => cl687 hu p3
    let p5 := fun hu => cl574 hu
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl397 hu p6
    let p8 := fun hu => cl435 hu
    let p9 := of_not_ne (fun hu => cl110 p7 hu p8)
    let p10 := fun hu => cl380 hu p9
    let p11 := of_not_ne (fun hu => cl102 p0 p10 hu)
    let p12 := fun hu => cl722 hu
    let p13 := of_not_ne (fun hu => cl743 hu)
    let p14 := fun hu => cl740 hu
    let p15 := fun hu => cl392 a1 hu
    let p16 := fun hu => cl109 a1 hu
    let p17 := of_not_ne (fun hu => cl712 p13 p14 hu p15 p16 a0)
    let p18 := fun hu => cl15 p17 hu
    let p19 := of_not_ne (fun hu => cl700 p6 hu)
    let p20 := fun hu => cl121 p19 hu
    let p21 := fun hu => cl495 p13 hu p20
    let p22 := of_not_ne (fun hu => cl544 a1 hu p12 p18 p21)
    cl387 p11 p22
  have cl752 : col 43 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl742 hu
    let p1 := of_not_ne (fun hu => cl721 hu)
    let p2 := fun hu => cl722 hu
    let p3 := of_not_ne (fun hu => cl633 p1 p2 hu a0)
    let p4 := of_not_ne (fun hu => cl751 hu p3)
    let p5 := fun hu => cl349 p4 hu
    let p6 := fun hu => cl475 hu p5
    let p7 := fun hu => cl574 hu
    let p8 := of_not_ne (fun hu => cl146 p6 hu p7)
    let p9 := fun hu => cl398 hu p8
    let p10 := fun hu => cl435 hu
    let p11 := of_not_ne (fun hu => cl110 hu p9 p10)
    let p12 := fun hu => cl394 p11 hu
    let p13 := fun hu => cl436 hu
    let p14 := of_not_ne (fun hu => cl130 p12 hu p13)
    let p15 := fun hu => cl362 hu p14
    let p16 := fun hu => cl439 hu
    let p17 := of_not_ne (fun hu => cl82 hu p15 p16)
    let p18 := fun hu => cl364 p17 hu
    let p19 := fun hu => cl726 hu
    let p20 := of_not_ne (fun hu => cl154 p18 hu p19)
    let p21 := fun hu => cl419 hu p20
    let p22 := fun hu => cl626 hu
    let p23 := fun hu => cl744 hu
    let p24 := fun hu => cl493 hu p21 p22 p23
    let p25 := of_not_ne (fun hu => cl162 p0 p24 hu)
    let p26 := fun hu => cl426 p25 hu
    let p27 := fun hu => cl392 p3 hu
    let p28 := of_not_ne (fun hu => cl174 hu p27 a0)
    let p29 := fun hu => cl298 hu p28
    let p30 := fun hu => cl750 hu p26 a0
    let p31 := fun hu => cl511 hu p26 p29 p30
    let p32 := fun hu => cl404 hu p8
    let p33 := fun hu => cl328 hu p4
    let p34 := of_not_ne (fun hu => cl62 p33 p30 hu)
    let p35 := fun hu => cl333 p34 hu
    cl118 p31 p32 p35
  have cl755 : col 2 = 2 → False := fun a0 =>
    let p0 := fun hu => cl207 a0 hu
    cl752 p0
  have cl756 : col 11 = 2 → False := fun a0 =>
    let p0 := fun hu => cl300 a0 hu
    cl752 p0
  have cl757 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl417 a0 hu
    cl752 p0
  have cl758 : col 2 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl740 hu
    let p1 := fun hu => cl755 hu
    cl10 p0 a0 p1
  have cl759 : col 34 = 1 → False := fun a0 =>
    let p0 := fun hu => cl200 hu a0
    cl758 p0
  have cl760 : col 42 = 1 → False := fun a0 =>
    let p0 := fun hu => cl203 hu a0
    cl758 p0
  have cl761 : col 34 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl759 hu
    let p1 := fun hu => cl747 hu
    cl138 a0 p0 p1
  have cl762 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl409 a0 hu
    cl761 p0
  have cl763 : col 31 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl762 hu
    let p1 := fun hu => cl757 hu
    cl126 p0 a0 p1
  have cl764 : col 14 = 1 → False := fun a0 =>
    let p0 := fun hu => cl323 a0 hu
    cl763 p0
  have cl768 : col 18 = 0 → False := fun a0 =>
    let p0 := fun hu => cl328 hu a0
    let p1 := fun hu => cl756 hu
    let p2 := fun hu => cl760 hu
    let p3 := fun hu => cl742 hu
    let p4 := fun hu => cl349 a0 hu
    let p5 := fun hu => cl475 hu p4
    let p6 := fun hu => cl574 hu
    let p7 := of_not_ne (fun hu => cl146 p5 hu p6)
    let p8 := fun hu => cl398 hu p7
    let p9 := fun hu => cl435 hu
    let p10 := of_not_ne (fun hu => cl110 hu p8 p9)
    let p11 := fun hu => cl394 p10 hu
    let p12 := fun hu => cl436 hu
    let p13 := of_not_ne (fun hu => cl130 p11 hu p12)
    let p14 := fun hu => cl362 hu p13
    let p15 := fun hu => cl439 hu
    let p16 := of_not_ne (fun hu => cl82 hu p14 p15)
    let p17 := fun hu => cl364 p16 hu
    let p18 := fun hu => cl726 hu
    let p19 := of_not_ne (fun hu => cl154 p17 hu p18)
    let p20 := fun hu => cl419 hu p19
    let p21 := fun hu => cl626 hu
    let p22 := fun hu => cl744 hu
    let p23 := fun hu => cl493 hu p20 p21 p22
    let p24 := of_not_ne (fun hu => cl162 p3 p23 hu)
    let p25 := fun hu => cl426 p24 hu
    let p26 := of_not_ne (fun hu => cl170 hu p2 p25)
    let p27 := fun hu => cl406 hu p26
    let p28 := fun hu => cl602 hu p1 p2 p27
    let p29 := of_not_ne (fun hu => cl62 p0 p28 hu)
    let p30 := fun hu => cl404 hu p7
    let p31 := of_not_ne (fun hu => cl118 p27 p30 hu)
    cl333 p29 p31
  have cl769 : col 18 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl768 hu
    let p1 := fun hu => cl745 hu
    cl74 p0 a0 p1
  have cl771 : col 26 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl751 hu a0)
    cl768 p0
  have cl773 : col 21 = 1 → False := fun a0 =>
    let p0 := fun hu => cl350 hu a0
    cl769 p0
  have cl776 : col 26 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl771 hu
    let p1 := fun hu => cl725 hu
    cl106 a0 p0 p1
  have cl779 : col 36 = 1 → False := fun a0 =>
    let p0 := fun hu => cl347 hu a0
    let p1 := fun hu => cl377 hu a0
    let p2 := of_not_ne (fun hu => cl448 hu p0 p1)
    cl773 p2
  have cl780 : col 14 = 0 → False := fun a0 =>
    let p0 := fun hu => cl319 a0 hu
    cl776 p0
  have cl786 : col 36 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl779 hu
    let p1 := fun hu => cl574 hu
    cl146 a0 p0 p1
  have cl787 : col 14 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl780 hu
    let p1 := fun hu => cl764 hu
    cl58 p0 p1 a0
  have cl788 : col 29 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl743 hu)
    let p1 := of_not_ne (fun hu => cl787 hu)
    cl495 p0 p1 a0
  have cl793 : col 29 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl700 hu a0
    cl786 p0
  have cl798 : False := 
    let p0 := of_not_ne (fun hu => cl793 hu)
    let p1 := of_not_ne (fun hu => cl788 hu)
    cl121 p0 p1
  exact cl798
