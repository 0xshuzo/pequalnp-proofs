import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27507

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

end PEqualNP.Outside.L_lib_27507

open PEqualNP.Outside.L_lib_27507 in
theorem PEqualNP.Outside.L_lib_27507 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 32), (0, 37), (1, 2), (1, 6), (1, 11), (1, 30), (1, 38), (1, 40), (2, 18), (2, 25), (3, 10), (3, 18), (3, 34), (3, 41), (4, 8), (4, 21), (4, 26), (4, 39), (5, 15), (5, 21), (5, 31), (5, 39), (6, 24), (6, 41), (7, 13), (7, 17), (7, 24), (7, 37), (8, 19), (8, 27), (8, 34), (9, 10), (9, 17), (9, 24), (9, 41), (10, 12), (10, 35), (11, 24), (11, 37), (12, 15), (12, 22), (12, 34), (13, 22), (13, 27), (13, 33), (14, 16), (14, 22), (14, 28), (14, 36), (15, 20), (15, 35), (16, 19), (16, 22), (16, 28), (17, 27), (17, 35), (18, 26), (18, 38), (19, 29), (20, 22), (20, 31), (20, 33), (21, 23), (21, 25), (22, 36), (23, 30), (23, 31), (23, 40), (25, 26), (25, 40), (26, 34), (27, 39), (28, 29), (29, 36), (30, 32), (31, 32), (32, 33), (33, 37), (35, 39), (38, 41)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 14) (col0 22) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 32), (0, 37), (1, 2), (1, 6), (1, 11), (1, 30), (1, 38), (1, 40), (2, 18), (2, 25), (3, 10), (3, 18), (3, 34), (3, 41), (4, 8), (4, 21), (4, 26), (4, 39), (5, 15), (5, 21), (5, 31), (5, 39), (6, 24), (6, 41), (7, 13), (7, 17), (7, 24), (7, 37), (8, 19), (8, 27), (8, 34), (9, 10), (9, 17), (9, 24), (9, 41), (10, 12), (10, 35), (11, 24), (11, 37), (12, 15), (12, 22), (12, 34), (13, 22), (13, 27), (13, 33), (14, 16), (14, 22), (14, 28), (14, 36), (15, 20), (15, 35), (16, 19), (16, 22), (16, 28), (17, 27), (17, 35), (18, 26), (18, 38), (19, 29), (20, 22), (20, 31), (20, 33), (21, 23), (21, 25), (22, 36), (23, 30), (23, 31), (23, 40), (25, 26), (25, 40), (26, 34), (27, 39), (28, 29), (29, 36), (30, 32), (31, 32), (32, 33), (33, 37), (35, 39), (38, 41)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 14) (col0 22) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 14 = 0 := perm_left (col0 14) (col0 22)
  have cv0 : col 22 = 1 := perm_right (col0 14) (col0 22) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e80 := (peel h).1
  have cl0 : col 14 ≠ 0 → False := fun h => h cu0
  have cl1 : col 22 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl11 : col 2 = 0 → col 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl15 : col 3 = 0 → col 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl20 : col 4 = 0 → col 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl25 : col 5 = 1 → col 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl32 : col 7 = 0 → col 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl33 : col 7 = 1 → col 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl39 : col 9 = 0 → col 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl40 : col 9 = 0 → col 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl41 : col 9 = 1 → col 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl45 : col 10 = 1 → col 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl64 : col 15 = 0 → col 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl71 : col 17 = 0 → col 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl77 : col 18 = 1 → col 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl95 : col 23 = 0 → col 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl96 : col 23 = 0 → col 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl97 : col 23 = 1 → col 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl101 : col 24 = 1 → col 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl104 : col 25 = 0 → col 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl107 : col 26 = 0 → col 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl109 : col 26 = 1 → col 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl112 : col 27 = 0 → col 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl136 : col 33 = 0 → col 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl139 : col 34 = 0 → col 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl140 : col 34 = 0 → col 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl143 : col 35 = 0 → col 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl151 : col 37 = 0 → col 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl152 : col 37 = 0 → col 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl153 : col 37 = 1 → col 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl159 : col 39 = 0 → col 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl160 : col 39 = 0 → col 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl161 : col 39 = 1 → col 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl163 : col 40 = 0 → col 40 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl165 : col 40 = 1 → col 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 0 = 0 → col 1 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl171 : col 0 = 1 → col 1 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl172 : col 0 = 2 → col 1 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl173 : col 0 = 0 → col 32 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl174 : col 0 = 1 → col 32 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl175 : col 0 = 2 → col 32 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl176 : col 0 = 0 → col 37 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl177 : col 0 = 1 → col 37 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl178 : col 0 = 2 → col 37 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl179 : col 1 = 0 → col 2 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl180 : col 1 = 1 → col 2 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl181 : col 1 = 2 → col 2 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl182 : col 1 = 0 → col 6 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl183 : col 1 = 1 → col 6 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl184 : col 1 = 2 → col 6 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl185 : col 1 = 0 → col 11 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl186 : col 1 = 1 → col 11 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl187 : col 1 = 2 → col 11 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl188 : col 1 = 0 → col 30 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl189 : col 1 = 1 → col 30 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl190 : col 1 = 2 → col 30 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl191 : col 1 = 0 → col 38 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl192 : col 1 = 1 → col 38 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl193 : col 1 = 2 → col 38 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl194 : col 1 = 0 → col 40 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl195 : col 1 = 1 → col 40 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl196 : col 1 = 2 → col 40 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl197 : col 2 = 0 → col 18 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl198 : col 2 = 1 → col 18 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl199 : col 2 = 2 → col 18 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl200 : col 2 = 0 → col 25 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl201 : col 2 = 1 → col 25 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl202 : col 2 = 2 → col 25 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl203 : col 3 = 0 → col 10 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl204 : col 3 = 1 → col 10 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl205 : col 3 = 2 → col 10 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl206 : col 3 = 0 → col 18 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl207 : col 3 = 1 → col 18 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl208 : col 3 = 2 → col 18 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl209 : col 3 = 0 → col 34 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl210 : col 3 = 1 → col 34 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl211 : col 3 = 2 → col 34 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl212 : col 3 = 0 → col 41 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl213 : col 3 = 1 → col 41 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl214 : col 3 = 2 → col 41 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl215 : col 4 = 0 → col 8 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl217 : col 4 = 2 → col 8 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl218 : col 4 = 0 → col 21 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl219 : col 4 = 1 → col 21 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl220 : col 4 = 2 → col 21 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl221 : col 4 = 0 → col 26 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl222 : col 4 = 1 → col 26 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl223 : col 4 = 2 → col 26 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl224 : col 4 = 0 → col 39 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl225 : col 4 = 1 → col 39 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl226 : col 4 = 2 → col 39 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl227 : col 5 = 0 → col 15 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl228 : col 5 = 1 → col 15 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl229 : col 5 = 2 → col 15 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl230 : col 5 = 0 → col 21 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl231 : col 5 = 1 → col 21 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl232 : col 5 = 2 → col 21 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl233 : col 5 = 0 → col 31 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl234 : col 5 = 1 → col 31 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl235 : col 5 = 2 → col 31 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl236 : col 5 = 0 → col 39 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl237 : col 5 = 1 → col 39 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl238 : col 5 = 2 → col 39 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl239 : col 6 = 0 → col 24 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl240 : col 6 = 1 → col 24 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl241 : col 6 = 2 → col 24 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl242 : col 6 = 0 → col 41 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl243 : col 6 = 1 → col 41 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl244 : col 6 = 2 → col 41 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl245 : col 7 = 0 → col 13 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl247 : col 7 = 2 → col 13 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl248 : col 7 = 0 → col 17 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl249 : col 7 = 1 → col 17 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl250 : col 7 = 2 → col 17 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl251 : col 7 = 0 → col 24 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl252 : col 7 = 1 → col 24 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl253 : col 7 = 2 → col 24 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl254 : col 7 = 0 → col 37 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl255 : col 7 = 1 → col 37 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl256 : col 7 = 2 → col 37 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl258 : col 8 = 1 → col 19 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl260 : col 8 = 0 → col 27 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl262 : col 8 = 2 → col 27 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl263 : col 8 = 0 → col 34 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl265 : col 8 = 2 → col 34 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl266 : col 9 = 0 → col 10 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl267 : col 9 = 1 → col 10 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl268 : col 9 = 2 → col 10 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl269 : col 9 = 0 → col 17 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl270 : col 9 = 1 → col 17 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl271 : col 9 = 2 → col 17 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl272 : col 9 = 0 → col 24 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl273 : col 9 = 1 → col 24 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl274 : col 9 = 2 → col 24 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl275 : col 9 = 0 → col 41 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl276 : col 9 = 1 → col 41 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl277 : col 9 = 2 → col 41 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl278 : col 10 = 0 → col 12 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl280 : col 10 = 2 → col 12 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl281 : col 10 = 0 → col 35 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl282 : col 10 = 1 → col 35 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl283 : col 10 = 2 → col 35 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl284 : col 11 = 0 → col 24 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl285 : col 11 = 1 → col 24 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl286 : col 11 = 2 → col 24 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl287 : col 11 = 0 → col 37 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl288 : col 11 = 1 → col 37 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl289 : col 11 = 2 → col 37 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl290 : col 12 = 0 → col 15 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl292 : col 12 = 2 → col 15 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl294 : col 12 = 1 → col 22 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl296 : col 12 = 0 → col 34 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl298 : col 12 = 2 → col 34 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl300 : col 13 = 1 → col 22 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl302 : col 13 = 0 → col 27 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl304 : col 13 = 2 → col 27 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl305 : col 13 = 0 → col 33 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl307 : col 13 = 2 → col 33 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl308 : col 14 = 0 → col 16 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl314 : col 14 = 0 → col 28 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl317 : col 14 = 0 → col 36 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl320 : col 15 = 0 → col 20 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl321 : col 15 = 1 → col 20 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl322 : col 15 = 2 → col 20 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl323 : col 15 = 0 → col 35 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl324 : col 15 = 1 → col 35 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl325 : col 15 = 2 → col 35 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl328 : col 16 = 2 → col 19 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl330 : col 16 = 1 → col 22 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl334 : col 16 = 2 → col 28 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl335 : col 17 = 0 → col 27 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl336 : col 17 = 1 → col 27 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl337 : col 17 = 2 → col 27 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl338 : col 17 = 0 → col 35 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl339 : col 17 = 1 → col 35 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl340 : col 17 = 2 → col 35 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl341 : col 18 = 0 → col 26 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl342 : col 18 = 1 → col 26 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl343 : col 18 = 2 → col 26 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl344 : col 18 = 0 → col 38 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl345 : col 18 = 1 → col 38 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl346 : col 18 = 2 → col 38 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl347 : col 19 = 0 → col 29 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl351 : col 20 = 1 → col 22 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl353 : col 20 = 0 → col 31 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl355 : col 20 = 2 → col 31 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl356 : col 20 = 0 → col 33 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl358 : col 20 = 2 → col 33 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl359 : col 21 = 0 → col 23 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl360 : col 21 = 1 → col 23 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl361 : col 21 = 2 → col 23 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl362 : col 21 = 0 → col 25 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl363 : col 21 = 1 → col 25 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl364 : col 21 = 2 → col 25 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl366 : col 22 = 1 → col 36 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl368 : col 23 = 0 → col 30 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl369 : col 23 = 1 → col 30 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl370 : col 23 = 2 → col 30 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl371 : col 23 = 0 → col 31 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl372 : col 23 = 1 → col 31 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl373 : col 23 = 2 → col 31 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl374 : col 23 = 0 → col 40 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl375 : col 23 = 1 → col 40 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl376 : col 23 = 2 → col 40 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl377 : col 25 = 0 → col 26 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl378 : col 25 = 1 → col 26 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl379 : col 25 = 2 → col 26 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl380 : col 25 = 0 → col 40 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl381 : col 25 = 1 → col 40 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl382 : col 25 = 2 → col 40 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl383 : col 26 = 0 → col 34 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl384 : col 26 = 1 → col 34 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl385 : col 26 = 2 → col 34 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl386 : col 27 = 0 → col 39 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl387 : col 27 = 1 → col 39 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl388 : col 27 = 2 → col 39 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl390 : col 28 = 1 → col 29 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl394 : col 29 = 2 → col 36 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl395 : col 30 = 0 → col 32 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl396 : col 30 = 1 → col 32 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl397 : col 30 = 2 → col 32 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl398 : col 31 = 0 → col 32 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl399 : col 31 = 1 → col 32 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl400 : col 31 = 2 → col 32 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl401 : col 32 = 0 → col 33 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl402 : col 32 = 1 → col 33 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl403 : col 32 = 2 → col 33 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl404 : col 33 = 0 → col 37 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl405 : col 33 = 1 → col 37 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl406 : col 33 = 2 → col 37 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl407 : col 35 = 0 → col 39 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl408 : col 35 = 1 → col 39 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl409 : col 35 = 2 → col 39 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl410 : col 38 = 0 → col 41 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl411 : col 38 = 1 → col 41 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl412 : col 38 = 2 → col 41 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl417 : col 12 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl294 a0 p0
  have cl418 : col 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl300 a0 p0
  have cl419 : col 16 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl308 p0 a0
  have cl420 : col 28 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl314 p0 a0
  have cl421 : col 36 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl317 p0 a0
  have cl422 : col 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl330 a0 p0
  have cl423 : col 16 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl419 hu
    let p1 := fun hu => cl422 hu
    cl66 p0 p1 a0
  have cl424 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl328 hu a0
    cl423 p0
  have cl425 : col 28 = 2 → False := fun a0 =>
    let p0 := fun hu => cl334 hu a0
    cl423 p0
  have cl426 : col 28 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl425 hu
    cl114 p0 a0 p1
  have cl427 : col 20 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl351 a0 p0
  have cl428 : col 36 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl366 p0 a0
  have cl429 : col 36 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl421 hu
    let p1 := fun hu => cl428 hu
    cl146 p0 p1 a0
  have cl430 : col 29 = 1 → False := fun a0 =>
    let p0 := fun hu => cl390 hu a0
    cl426 p0
  have cl431 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl394 a0 hu
    cl429 p0
  have cl432 : col 29 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl431 hu
    cl118 a0 p0 p1
  have cl433 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl347 a0 hu
    cl432 p0
  have cl434 : col 19 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl433 hu
    let p1 := fun hu => cl424 hu
    cl78 p0 a0 p1
  have cl435 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl258 a0 hu
    cl434 p0
  have cl436 : col 26 = 0 → col 2 ≠ 0 → col 18 ≠ 1 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl377 hu a0
    let p1 := of_not_ne (fun hu => cl102 p0 hu a3)
    let p2 := fun hu => cl201 hu p1
    let p3 := fun hu => cl341 hu a0
    let p4 := of_not_ne (fun hu => cl74 p3 a2 hu)
    let p5 := fun hu => cl199 hu p4
    cl10 a1 p2 p5
  have cl437 : col 31 = 0 → col 32 ≠ 1 → col 30 ≠ 0 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl371 hu a0
    let p1 := of_not_ne (fun hu => cl94 p0 hu a3)
    let p2 := fun hu => cl369 p1 hu
    let p3 := fun hu => cl398 a0 hu
    let p4 := of_not_ne (fun hu => cl130 p3 a1 hu)
    let p5 := fun hu => cl397 hu p4
    cl122 a2 p2 p5
  have cl438 : col 26 = 1 → col 34 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl222 hu a0
    let p1 := of_not_ne (fun hu => cl18 hu p0 a2)
    let p2 := fun hu => cl215 p1 hu
    let p3 := fun hu => cl435 hu
    let p4 := fun hu => cl384 a0 hu
    let p5 := of_not_ne (fun hu => cl138 a1 p4 hu)
    let p6 := fun hu => cl265 hu p5
    cl34 p2 p3 p6
  have cl439 : col 34 ≠ 0 → col 26 ≠ 0 → col 18 ≠ 1 → col 4 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl438 hu a0 a3
    let p1 := of_not_ne (fun hu => cl106 a1 p0 hu)
    let p2 := fun hu => cl343 hu p1
    let p3 := of_not_ne (fun hu => cl74 hu a2 p2)
    let p4 := fun hu => cl206 hu p3
    let p5 := fun hu => cl385 p1 hu
    let p6 := of_not_ne (fun hu => cl138 a0 hu p5)
    let p7 := fun hu => cl210 hu p6
    cl14 p4 p7 a4
  have cl440 : col 15 = 0 → col 31 ≠ 0 → col 5 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl227 hu a0
    let p1 := of_not_ne (fun hu => cl22 p0 hu a2)
    let p2 := fun hu => cl234 p1 hu
    let p3 := fun hu => cl320 a0 hu
    let p4 := fun hu => cl427 hu
    let p5 := of_not_ne (fun hu => cl82 p3 p4 hu)
    let p6 := fun hu => cl355 p5 hu
    cl126 a1 p2 p6
  have cl441 : col 38 = 1 → col 39 = 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl192 hu a0
    let p1 := fun hu => cl196 hu a2
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl179 p2 hu
    let p4 := fun hu => cl345 hu a0
    let p5 := fun hu => cl382 hu a2
    let p6 := fun hu => cl436 hu p3 p4 p5
    let p7 := fun hu => cl226 hu a1
    let p8 := fun hu => cl214 hu a3
    let p9 := of_not_ne (fun hu => cl439 hu p6 p4 p7 p8)
    let p10 := fun hu => cl209 hu p9
    let p11 := of_not_ne (fun hu => cl14 p10 hu p8)
    let p12 := fun hu => cl204 p11 hu
    let p13 := fun hu => cl296 hu p9
    let p14 := fun hu => cl417 hu
    let p15 := of_not_ne (fun hu => cl50 p13 p14 hu)
    let p16 := fun hu => cl280 hu p15
    let p17 := of_not_ne (fun hu => cl42 hu p12 p16)
    let p18 := fun hu => cl281 p17 hu
    let p19 := fun hu => cl409 hu a1
    let p20 := of_not_ne (fun hu => cl142 p18 hu p19)
    let p21 := fun hu => cl324 hu p20
    let p22 := fun hu => cl292 p15 hu
    let p23 := of_not_ne (fun hu => cl62 hu p21 p22)
    let p24 := fun hu => cl238 hu a1
    let p25 := of_not_ne (fun hu => cl440 p23 hu p24)
    let p26 := fun hu => cl188 p2 hu
    let p27 := fun hu => cl376 hu a2
    let p28 := of_not_ne (fun hu => cl437 p25 hu p26 p27)
    let p29 := fun hu => cl402 p28 hu
    let p30 := fun hu => cl320 p23 hu
    let p31 := fun hu => cl427 hu
    let p32 := of_not_ne (fun hu => cl82 p30 p31 hu)
    let p33 := fun hu => cl358 p32 hu
    let p34 := of_not_ne (fun hu => cl134 hu p29 p33)
    let p35 := fun hu => cl404 p34 hu
    let p36 := fun hu => cl170 hu p2
    let p37 := fun hu => cl174 hu p28
    let p38 := of_not_ne (fun hu => cl2 p36 p37 hu)
    let p39 := fun hu => cl178 p38 hu
    let p40 := of_not_ne (fun hu => cl150 p35 hu p39)
    let p41 := fun hu => cl255 hu p40
    let p42 := fun hu => cl305 hu p34
    let p43 := fun hu => cl418 hu
    let p44 := of_not_ne (fun hu => cl54 p42 p43 hu)
    let p45 := fun hu => cl247 hu p44
    let p46 := of_not_ne (fun hu => cl30 hu p41 p45)
    let p47 := fun hu => cl251 p46 hu
    let p48 := fun hu => cl182 p2 hu
    let p49 := fun hu => cl244 hu a3
    let p50 := of_not_ne (fun hu => cl26 p48 hu p49)
    let p51 := fun hu => cl240 p50 hu
    let p52 := fun hu => cl185 p2 hu
    let p53 := fun hu => cl288 hu p40
    let p54 := of_not_ne (fun hu => cl46 p52 p53 hu)
    let p55 := fun hu => cl286 p54 hu
    cl98 p47 p51 p55
  have cl442 : col 15 = 0 → col 2 ≠ 1 → col 18 ≠ 0 → col 35 ≠ 2 → col 25 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl323 a0 hu
    let p1 := of_not_ne (fun hu => cl142 p0 hu a3)
    let p2 := fun hu => cl282 hu p1
    let p3 := fun hu => cl290 hu a0
    let p4 := fun hu => cl417 hu
    let p5 := of_not_ne (fun hu => cl50 p3 p4 hu)
    let p6 := fun hu => cl280 hu p5
    let p7 := of_not_ne (fun hu => cl42 hu p2 p6)
    let p8 := fun hu => cl203 hu p7
    let p9 := of_not_ne (fun hu => cl14 p8 hu a5)
    let p10 := fun hu => cl207 p9 hu
    let p11 := of_not_ne (fun hu => cl74 a2 p10 hu)
    let p12 := fun hu => cl199 hu p11
    let p13 := of_not_ne (fun hu => cl10 hu a1 p12)
    let p14 := fun hu => cl200 p13 hu
    let p15 := fun hu => cl210 p9 hu
    let p16 := fun hu => cl298 p5 hu
    let p17 := of_not_ne (fun hu => cl138 hu p15 p16)
    let p18 := fun hu => cl383 hu p17
    let p19 := fun hu => cl343 p11 hu
    let p20 := of_not_ne (fun hu => cl106 p18 hu p19)
    let p21 := fun hu => cl378 hu p20
    cl102 p14 p21 a4
  have cl443 : col 15 = 1 → col 32 = 1 → col 24 ≠ 0 → col 11 ≠ 1 → col 35 ≠ 2 → col 27 ≠ 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl321 a0 hu
    let p2 := fun hu => cl228 hu a0
    let p3 := of_not_ne (fun hu => cl22 hu p2 a6)
    let p4 := fun hu => cl233 p3 hu
    let p5 := fun hu => cl399 hu a1
    let p6 := of_not_ne (fun hu => cl126 p4 p5 hu)
    let p7 := fun hu => cl355 hu p6
    let p8 := of_not_ne (fun hu => cl82 hu p1 p7)
    let p9 := fun hu => cl356 p8 hu
    let p10 := fun hu => cl402 a1 hu
    let p11 := of_not_ne (fun hu => cl134 p9 p10 hu)
    let p12 := fun hu => cl307 hu p11
    let p13 := of_not_ne (fun hu => cl54 hu p0 p12)
    let p14 := fun hu => cl245 hu p13
    let p15 := fun hu => cl324 a0 hu
    let p16 := of_not_ne (fun hu => cl142 hu p15 a4)
    let p17 := fun hu => cl338 hu p16
    let p18 := fun hu => cl302 p13 hu
    let p19 := of_not_ne (fun hu => cl110 p18 hu a5)
    let p20 := fun hu => cl336 hu p19
    let p21 := of_not_ne (fun hu => cl70 p17 p20 hu)
    let p22 := fun hu => cl250 hu p21
    let p23 := of_not_ne (fun hu => cl30 p14 hu p22)
    let p24 := fun hu => cl255 p23 hu
    let p25 := fun hu => cl406 p11 hu
    let p26 := of_not_ne (fun hu => cl150 hu p24 p25)
    let p27 := fun hu => cl287 hu p26
    let p28 := fun hu => cl252 p23 hu
    let p29 := of_not_ne (fun hu => cl98 a2 p28 hu)
    let p30 := fun hu => cl286 hu p29
    cl46 p27 a3 p30
  have cl444 : col 7 = 1 → col 37 ≠ 2 → col 24 ≠ 0 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl255 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu p0 a1)
    let p2 := fun hu => cl287 hu p1
    let p3 := fun hu => cl252 a0 hu
    let p4 := of_not_ne (fun hu => cl98 a2 p3 hu)
    let p5 := fun hu => cl286 hu p4
    cl46 p2 a3 p5
  have cl445 : col 33 = 2 → col 24 ≠ 0 → col 11 ≠ 1 → col 27 ≠ 2 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl307 hu a0
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl302 p2 hu
    let p4 := of_not_ne (fun hu => cl110 p3 hu a3)
    let p5 := fun hu => cl336 hu p4
    let p6 := fun hu => cl245 hu p2
    let p7 := fun hu => cl406 a0 hu
    let p8 := fun hu => cl444 hu p7 a1 a2
    let p9 := of_not_ne (fun hu => cl30 p6 p8 hu)
    let p10 := fun hu => cl250 p9 hu
    let p11 := of_not_ne (fun hu => cl70 hu p5 p10)
    let p12 := fun hu => cl269 hu p11
    let p13 := fun hu => cl253 p9 hu
    let p14 := of_not_ne (fun hu => cl98 a1 hu p13)
    let p15 := fun hu => cl273 hu p14
    cl38 p12 p15 a4
  have cl446 : col 7 = 2 → col 17 ≠ 0 → col 27 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl247 a0 hu
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl302 p2 hu
    let p4 := fun hu => cl250 a0 hu
    let p5 := of_not_ne (fun hu => cl70 a1 hu p4)
    let p6 := fun hu => cl336 p5 hu
    cl110 p3 p6 a2
  have cl447 : col 33 = 0 → col 15 ≠ 0 → col 24 ≠ 0 → col 30 ≠ 1 → col 11 ≠ 1 → col 35 ≠ 2 → col 27 ≠ 2 → col 5 ≠ 2 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl401 hu a0
    let p1 := fun hu => cl356 hu a0
    let p2 := fun hu => cl427 hu
    let p3 := of_not_ne (fun hu => cl82 p1 p2 hu)
    let p4 := fun hu => cl322 hu p3
    let p5 := of_not_ne (fun hu => cl62 a1 hu p4)
    let p6 := fun hu => cl443 p5 hu a2 a4 a5 a6 a7
    let p7 := of_not_ne (fun hu => cl130 p0 p6 hu)
    let p8 := fun hu => cl397 hu p7
    let p9 := of_not_ne (fun hu => cl122 hu a3 p8)
    let p10 := fun hu => cl368 hu p9
    let p11 := fun hu => cl228 hu p5
    let p12 := of_not_ne (fun hu => cl22 hu p11 a7)
    let p13 := fun hu => cl233 p12 hu
    let p14 := fun hu => cl355 p3 hu
    let p15 := of_not_ne (fun hu => cl126 p13 hu p14)
    let p16 := fun hu => cl372 hu p15
    cl94 p10 p16 a8
  have cl448 : col 7 = 2 → col 24 ≠ 0 → col 27 ≠ 2 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl446 a0 hu a2)
    let p1 := fun hu => cl269 hu p0
    let p2 := fun hu => cl253 a0 hu
    let p3 := of_not_ne (fun hu => cl98 a1 hu p2)
    let p4 := fun hu => cl273 hu p3
    cl38 p1 p4 a3
  have cl449 : col 17 = 0 → col 7 ≠ 2 → col 32 ≠ 1 → col 15 ≠ 0 → col 24 ≠ 0 → col 30 ≠ 1 → col 11 ≠ 1 → col 0 ≠ 1 → col 35 ≠ 2 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl248 hu a0
    let p1 := of_not_ne (fun hu => cl30 p0 hu a1)
    let p2 := of_not_ne (fun hu => cl444 p1 hu a4 a6)
    let p3 := fun hu => cl178 hu p2
    let p4 := of_not_ne (fun hu => cl2 hu a7 p3)
    let p5 := fun hu => cl173 p4 hu
    let p6 := of_not_ne (fun hu => cl130 p5 a2 hu)
    let p7 := fun hu => cl397 hu p6
    let p8 := of_not_ne (fun hu => cl122 hu a5 p7)
    let p9 := fun hu => cl368 hu p8
    let p10 := fun hu => cl427 hu
    let p11 := fun hu => cl338 a0 hu
    let p12 := of_not_ne (fun hu => cl142 p11 hu a8)
    let p13 := fun hu => cl324 hu p12
    let p14 := of_not_ne (fun hu => cl62 a3 p13 hu)
    let p15 := fun hu => cl322 p14 hu
    let p16 := of_not_ne (fun hu => cl82 hu p10 p15)
    let p17 := fun hu => cl353 p16 hu
    let p18 := fun hu => cl400 hu p6
    let p19 := of_not_ne (fun hu => cl126 p17 hu p18)
    let p20 := fun hu => cl372 hu p19
    cl94 p9 p20 a9
  have cl450 : col 31 = 0 → col 15 ≠ 0 → col 5 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl233 hu a0
    let p1 := of_not_ne (fun hu => cl22 p0 hu a2)
    let p2 := fun hu => cl228 p1 hu
    let p3 := fun hu => cl353 hu a0
    let p4 := fun hu => cl427 hu
    let p5 := of_not_ne (fun hu => cl82 p3 p4 hu)
    let p6 := fun hu => cl322 hu p5
    cl62 a1 p2 p6
  have cl451 : col 37 ≠ 2 → col 7 ≠ 2 → col 37 ≠ 1 → col 24 ≠ 0 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl150 hu a2 a0)
    let p1 := fun hu => cl254 hu p0
    let p2 := fun hu => cl444 hu a0 a3 a4
    cl30 p1 p2 a1
  have cl452 : col 39 = 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl441 hu a0 a1 a2
    let p1 := fun hu => cl412 hu a2
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl191 hu p2
    let p4 := fun hu => cl196 hu a1
    let p5 := of_not_ne (fun hu => cl6 p3 hu p4)
    let p6 := fun hu => cl189 p5 hu
    let p7 := fun hu => cl171 hu p5
    let p8 := fun hu => cl183 p5 hu
    let p9 := fun hu => cl244 hu a2
    let p10 := of_not_ne (fun hu => cl26 hu p8 p9)
    let p11 := fun hu => cl239 p10 hu
    let p12 := fun hu => cl388 hu a0
    let p13 := fun hu => cl277 hu a2
    let p14 := fun hu => cl448 hu p11 p12 p13
    let p15 := fun hu => cl180 p5 hu
    let p16 := fun hu => cl344 hu p2
    let p17 := fun hu => cl409 hu a0
    let p18 := fun hu => cl382 hu a1
    let p19 := fun hu => cl214 hu a2
    let p20 := fun hu => cl442 hu p15 p16 p17 p18 p19
    let p21 := fun hu => cl186 p5 hu
    let p22 := fun hu => cl238 hu a0
    let p23 := fun hu => cl376 hu a1
    let p24 := fun hu => cl447 hu p20 p11 p6 p21 p17 p12 p22 p23
    let p25 := fun hu => cl445 hu p11 p21 p12 p13
    let p26 := of_not_ne (fun hu => cl134 p24 hu p25)
    let p27 := fun hu => cl405 p26 hu
    let p28 := of_not_ne (fun hu => cl451 hu p14 p27 p11 p21)
    let p29 := fun hu => cl178 hu p28
    let p30 := of_not_ne (fun hu => cl2 hu p7 p29)
    let p31 := fun hu => cl173 p30 hu
    let p32 := fun hu => cl402 hu p26
    let p33 := of_not_ne (fun hu => cl130 p31 p32 hu)
    let p34 := fun hu => cl397 hu p33
    let p35 := of_not_ne (fun hu => cl122 hu p6 p34)
    let p36 := fun hu => cl368 hu p35
    let p37 := fun hu => cl450 hu p20 p22
    let p38 := fun hu => cl400 hu p33
    let p39 := of_not_ne (fun hu => cl126 p37 hu p38)
    let p40 := fun hu => cl372 hu p39
    cl94 p36 p40 p23
  have cl453 : col 39 = 1 → col 4 ≠ 0 → col 27 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl387 hu a0
    let p1 := of_not_ne (fun hu => cl110 hu p0 a2)
    let p2 := fun hu => cl260 hu p1
    let p3 := fun hu => cl435 hu
    let p4 := fun hu => cl225 hu a0
    let p5 := of_not_ne (fun hu => cl18 a1 p4 hu)
    let p6 := fun hu => cl217 p5 hu
    cl34 p2 p3 p6
  have cl454 : col 15 ≠ 0 → col 31 = 0 → col 21 ≠ 1 → col 18 ≠ 0 → col 27 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl450 a1 a0 hu)
    let p1 := fun hu => cl232 p0 hu
    let p2 := of_not_ne (fun hu => cl86 hu a2 p1)
    let p3 := fun hu => cl218 hu p2
    let p4 := fun hu => cl453 hu p3 a4
    let p5 := fun hu => cl452 hu a5 a6
    let p6 := of_not_ne (fun hu => cl158 hu p4 p5)
    let p7 := fun hu => cl386 hu p6
    let p8 := of_not_ne (fun hu => cl110 p7 hu a4)
    let p9 := fun hu => cl336 hu p8
    let p10 := fun hu => cl407 hu p6
    let p11 := fun hu => cl229 p0 hu
    let p12 := of_not_ne (fun hu => cl62 a0 hu p11)
    let p13 := fun hu => cl324 p12 hu
    let p14 := of_not_ne (fun hu => cl142 p10 p13 hu)
    let p15 := fun hu => cl340 hu p14
    let p16 := of_not_ne (fun hu => cl70 hu p9 p15)
    let p17 := fun hu => cl269 hu p16
    let p18 := fun hu => cl277 hu a6
    let p19 := of_not_ne (fun hu => cl38 p17 hu p18)
    let p20 := fun hu => cl267 p19 hu
    let p21 := fun hu => cl283 hu p14
    let p22 := of_not_ne (fun hu => cl42 hu p20 p21)
    let p23 := fun hu => cl203 hu p22
    let p24 := fun hu => cl214 hu a6
    let p25 := of_not_ne (fun hu => cl14 p23 hu p24)
    let p26 := fun hu => cl210 p25 hu
    let p27 := fun hu => cl278 p22 hu
    let p28 := fun hu => cl417 hu
    let p29 := of_not_ne (fun hu => cl50 p27 p28 hu)
    let p30 := fun hu => cl298 p29 hu
    let p31 := of_not_ne (fun hu => cl138 hu p26 p30)
    let p32 := fun hu => cl383 hu p31
    let p33 := fun hu => cl362 p2 hu
    let p34 := fun hu => cl382 hu a5
    let p35 := of_not_ne (fun hu => cl102 p33 hu p34)
    let p36 := fun hu => cl378 p35 hu
    let p37 := fun hu => cl207 p25 hu
    let p38 := of_not_ne (fun hu => cl74 a3 p37 hu)
    let p39 := fun hu => cl343 p38 hu
    cl106 p32 p36 p39
  have cl455 : col 3 = 1 → col 34 ≠ 2 → col 18 ≠ 0 → col 2 ≠ 1 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl207 a0 hu
    let p1 := of_not_ne (fun hu => cl74 a2 p0 hu)
    let p2 := fun hu => cl199 hu p1
    let p3 := of_not_ne (fun hu => cl10 hu a3 p2)
    let p4 := fun hu => cl200 p3 hu
    let p5 := fun hu => cl210 a0 hu
    let p6 := of_not_ne (fun hu => cl138 hu p5 a1)
    let p7 := fun hu => cl383 hu p6
    let p8 := fun hu => cl343 p1 hu
    let p9 := of_not_ne (fun hu => cl106 p7 hu p8)
    let p10 := fun hu => cl378 hu p9
    cl102 p4 p10 a4
  have cl456 : col 32 = 2 → col 1 = 1 → col 27 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl189 a1 hu
    let p1 := fun hu => cl397 hu a0
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl368 hu p2
    let p4 := fun hu => cl376 hu a3
    let p5 := of_not_ne (fun hu => cl94 p3 hu p4)
    let p6 := fun hu => cl372 p5 hu
    let p7 := fun hu => cl400 hu a0
    let p8 := of_not_ne (fun hu => cl126 hu p6 p7)
    let p9 := fun hu => cl360 hu p5
    let p10 := fun hu => cl192 a1 hu
    let p11 := fun hu => cl412 hu a4
    let p12 := of_not_ne (fun hu => cl154 hu p10 p11)
    let p13 := fun hu => cl344 hu p12
    let p14 := of_not_ne (fun hu => cl454 hu p8 p9 p13 a2 a3 a4)
    let p15 := fun hu => cl290 hu p14
    let p16 := fun hu => cl417 hu
    let p17 := of_not_ne (fun hu => cl50 p15 p16 hu)
    let p18 := fun hu => cl298 p17 hu
    let p19 := fun hu => cl180 a1 hu
    let p20 := fun hu => cl382 hu a3
    let p21 := fun hu => cl455 hu p18 p13 p19 p20
    let p22 := fun hu => cl214 hu a4
    let p23 := of_not_ne (fun hu => cl14 hu p21 p22)
    let p24 := fun hu => cl203 p23 hu
    let p25 := fun hu => cl280 hu p17
    let p26 := of_not_ne (fun hu => cl42 p24 hu p25)
    let p27 := fun hu => cl267 hu p26
    let p28 := fun hu => cl277 hu a4
    let p29 := of_not_ne (fun hu => cl38 hu p27 p28)
    let p30 := fun hu => cl269 p29 hu
    let p31 := of_not_ne (fun hu => cl442 p14 p19 p13 hu p20 p22)
    let p32 := fun hu => cl340 hu p31
    let p33 := of_not_ne (fun hu => cl70 p30 hu p32)
    let p34 := fun hu => cl336 p33 hu
    let p35 := of_not_ne (fun hu => cl110 hu p34 a2)
    let p36 := fun hu => cl386 p35 hu
    let p37 := fun hu => cl452 hu a3 a4
    let p38 := of_not_ne (fun hu => cl158 p36 hu p37)
    let p39 := of_not_ne (fun hu => cl453 p38 hu a2)
    let p40 := fun hu => cl218 p39 hu
    let p41 := fun hu => cl233 hu p8
    let p42 := fun hu => cl237 hu p38
    let p43 := of_not_ne (fun hu => cl22 p41 p42 hu)
    let p44 := fun hu => cl232 p43 hu
    cl86 p40 p9 p44
  have cl457 : col 15 = 0 → col 21 ≠ 0 → col 5 ≠ 1 → col 17 ≠ 0 → col 32 ≠ 2 → col 18 ≠ 0 → col 33 ≠ 2 → col 2 ≠ 1 → col 0 ≠ 1 → col 7 ≠ 2 → col 40 = 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl382 hu a10
    let p1 := of_not_ne (fun hu => cl442 a0 a7 a5 hu p0 a11)
    let p2 := fun hu => cl340 hu p1
    let p3 := of_not_ne (fun hu => cl70 a3 hu p2)
    let p4 := fun hu => cl249 hu p3
    let p5 := of_not_ne (fun hu => cl30 hu p4 a9)
    let p6 := fun hu => cl254 p5 hu
    let p7 := fun hu => cl227 hu a0
    let p8 := of_not_ne (fun hu => cl22 p7 a2 hu)
    let p9 := fun hu => cl232 p8 hu
    let p10 := of_not_ne (fun hu => cl86 a1 hu p9)
    let p11 := fun hu => cl360 p10 hu
    let p12 := fun hu => cl376 hu a10
    let p13 := of_not_ne (fun hu => cl94 hu p11 p12)
    let p14 := fun hu => cl371 p13 hu
    let p15 := fun hu => cl235 p8 hu
    let p16 := of_not_ne (fun hu => cl126 p14 hu p15)
    let p17 := fun hu => cl399 p16 hu
    let p18 := of_not_ne (fun hu => cl130 hu p17 a4)
    let p19 := fun hu => cl401 p18 hu
    let p20 := of_not_ne (fun hu => cl134 p19 hu a6)
    let p21 := fun hu => cl405 p20 hu
    let p22 := fun hu => cl173 hu p18
    let p23 := of_not_ne (fun hu => cl2 p22 a8 hu)
    let p24 := fun hu => cl178 p23 hu
    cl150 p6 p21 p24
  have cl458 : col 32 = 0 → col 37 ≠ 0 → col 33 ≠ 2 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl401 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a2)
    let p2 := fun hu => cl405 p1 hu
    let p3 := fun hu => cl173 hu a0
    let p4 := of_not_ne (fun hu => cl2 p3 a3 hu)
    let p5 := fun hu => cl178 p4 hu
    cl150 a1 p2 p5
  have cl459 : col 31 = 0 → col 15 ≠ 0 → col 18 ≠ 0 → col 27 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl454 a1 a0 hu a2 a3 a4 a5)
    let p1 := fun hu => cl371 hu a0
    let p2 := fun hu => cl376 hu a4
    let p3 := of_not_ne (fun hu => cl94 p1 hu p2)
    cl360 p0 p3
  have cl460 : col 37 = 0 → col 11 ≠ 1 → col 7 ≠ 2 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl152 a0 hu
    let p1 := fun hu => cl151 a0 hu
    cl451 p0 a2 p1 a3 a1
  have cl461 : col 17 ≠ 0 → col 15 = 0 → col 32 ≠ 2 → col 18 ≠ 0 → col 33 ≠ 2 → col 2 ≠ 1 → col 0 ≠ 1 → col 7 ≠ 2 → col 27 ≠ 2 → col 39 ≠ 2 → col 40 = 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl382 hu a10
    let p1 := of_not_ne (fun hu => cl442 a1 a5 a3 hu p0 a11)
    let p2 := fun hu => cl340 hu p1
    let p3 := of_not_ne (fun hu => cl70 a0 hu p2)
    let p4 := fun hu => cl336 p3 hu
    let p5 := of_not_ne (fun hu => cl110 hu p4 a8)
    let p6 := fun hu => cl386 p5 hu
    let p7 := of_not_ne (fun hu => cl158 p6 hu a9)
    let p8 := of_not_ne (fun hu => cl453 p7 hu a8)
    let p9 := fun hu => cl237 hu p7
    let p10 := of_not_ne (fun hu => cl457 a1 hu p9 a0 a2 a3 a4 a5 a6 a7 a10 a11)
    cl218 p8 p10
  have cl462 : col 1 = 1 → col 24 ≠ 0 → col 27 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl186 a0 hu
    let p1 := fun hu => cl277 hu a4
    let p2 := fun hu => cl448 hu a1 a2 p1
    let p3 := fun hu => cl460 hu p0 p2 a1
    let p4 := fun hu => cl445 hu a1 p0 a2 p1
    let p5 := fun hu => cl171 hu a0
    let p6 := fun hu => cl458 hu p3 p4 p5
    let p7 := fun hu => cl456 hu a0 a2 a3 a4
    let p8 := of_not_ne (fun hu => cl130 p6 hu p7)
    let p9 := fun hu => cl399 hu p8
    let p10 := fun hu => cl402 p8 hu
    let p11 := of_not_ne (fun hu => cl134 hu p10 p4)
    let p12 := fun hu => cl356 hu p11
    let p13 := fun hu => cl427 hu
    let p14 := of_not_ne (fun hu => cl82 p12 p13 hu)
    let p15 := fun hu => cl355 p14 hu
    let p16 := of_not_ne (fun hu => cl126 hu p9 p15)
    let p17 := fun hu => cl192 a0 hu
    let p18 := fun hu => cl412 hu a4
    let p19 := of_not_ne (fun hu => cl154 hu p17 p18)
    let p20 := fun hu => cl344 hu p19
    let p21 := of_not_ne (fun hu => cl459 p16 hu p20 a2 a3 a4)
    let p22 := fun hu => cl290 hu p21
    let p23 := fun hu => cl417 hu
    let p24 := of_not_ne (fun hu => cl50 p22 p23 hu)
    let p25 := fun hu => cl298 p24 hu
    let p26 := fun hu => cl180 a0 hu
    let p27 := fun hu => cl382 hu a3
    let p28 := fun hu => cl455 hu p25 p20 p26 p27
    let p29 := fun hu => cl214 hu a4
    let p30 := of_not_ne (fun hu => cl14 hu p28 p29)
    let p31 := fun hu => cl452 hu a3 a4
    let p32 := of_not_ne (fun hu => cl461 hu p21 p7 p20 p4 p26 p5 p2 a2 p31 a3 p29)
    let p33 := fun hu => cl269 hu p32
    let p34 := of_not_ne (fun hu => cl38 p33 hu p1)
    let p35 := fun hu => cl267 p34 hu
    let p36 := fun hu => cl280 hu p24
    let p37 := of_not_ne (fun hu => cl42 hu p35 p36)
    cl203 p30 p37
  have cl463 : col 15 = 0 → col 26 = 1 → col 17 ≠ 1 → col 27 ≠ 2 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl222 hu a1
    let p1 := fun hu => cl384 a1 hu
    let p2 := fun hu => cl290 hu a0
    let p3 := fun hu => cl417 hu
    let p4 := of_not_ne (fun hu => cl50 p2 p3 hu)
    let p5 := fun hu => cl298 p4 hu
    let p6 := of_not_ne (fun hu => cl138 hu p1 p5)
    let p7 := fun hu => cl263 hu p6
    let p8 := fun hu => cl435 hu
    let p9 := of_not_ne (fun hu => cl34 p7 p8 hu)
    let p10 := fun hu => cl217 hu p9
    let p11 := of_not_ne (fun hu => cl18 hu p0 p10)
    let p12 := fun hu => cl224 p11 hu
    let p13 := of_not_ne (fun hu => cl158 p12 hu a4)
    let p14 := fun hu => cl387 hu p13
    let p15 := of_not_ne (fun hu => cl110 hu p14 a3)
    let p16 := fun hu => cl335 hu p15
    let p17 := fun hu => cl323 a0 hu
    let p18 := fun hu => cl408 hu p13
    let p19 := of_not_ne (fun hu => cl142 p17 p18 hu)
    let p20 := fun hu => cl340 hu p19
    cl70 p16 a2 p20
  have cl464 : col 12 = 2 → col 35 ≠ 2 → col 15 ≠ 0 → col 34 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl292 a0 hu
    let p1 := of_not_ne (fun hu => cl62 a2 hu p0)
    let p2 := fun hu => cl324 p1 hu
    let p3 := of_not_ne (fun hu => cl142 hu p2 a1)
    let p4 := fun hu => cl281 hu p3
    let p5 := fun hu => cl298 a0 hu
    let p6 := of_not_ne (fun hu => cl138 hu a3 p5)
    let p7 := fun hu => cl209 hu p6
    let p8 := of_not_ne (fun hu => cl14 p7 hu a4)
    let p9 := fun hu => cl204 p8 hu
    let p10 := fun hu => cl280 hu a0
    cl42 p4 p9 p10
  have cl465 : col 35 ≠ 2 → col 15 ≠ 0 → col 21 ≠ 0 → col 34 ≠ 1 → col 26 ≠ 0 → col 18 ≠ 1 → col 27 ≠ 2 → col 39 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl464 hu a0 a1 a3 a8
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl296 p2 hu
    let p4 := of_not_ne (fun hu => cl439 p3 a4 a5 hu a8)
    let p5 := fun hu => cl20 hu p4
    let p6 := fun hu => cl453 hu p5 a6
    let p7 := of_not_ne (fun hu => cl158 hu p6 a7)
    let p8 := fun hu => cl407 hu p7
    let p9 := of_not_ne (fun hu => cl142 p8 hu a0)
    let p10 := fun hu => cl324 hu p9
    let p11 := fun hu => cl236 hu p7
    let p12 := fun hu => cl220 p4 hu
    let p13 := of_not_ne (fun hu => cl86 a2 hu p12)
    let p14 := fun hu => cl231 hu p13
    let p15 := of_not_ne (fun hu => cl22 p11 p14 hu)
    let p16 := fun hu => cl229 p15 hu
    cl62 a1 p10 p16
  have cl466 : col 18 = 2 → col 17 ≠ 1 → col 1 = 0 → col 27 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl179 a2 hu
    let p2 := fun hu => cl77 hu a0
    let p3 := fun hu => cl382 hu a4
    let p4 := fun hu => cl436 hu p1 p2 p3
    let p5 := fun hu => cl343 a0 hu
    let p6 := of_not_ne (fun hu => cl106 p4 hu p5)
    let p7 := fun hu => cl452 hu a4 a5
    let p8 := fun hu => cl463 hu p6 a1 a3 p7
    let p9 := fun hu => cl199 hu a0
    let p10 := of_not_ne (fun hu => cl10 p1 hu p9)
    let p11 := fun hu => cl201 p10 hu
    let p12 := of_not_ne (fun hu => cl102 hu p11 p3)
    let p13 := fun hu => cl362 hu p12
    let p14 := fun hu => cl384 p6 hu
    let p15 := fun hu => cl208 hu a0
    let p16 := of_not_ne (fun hu => cl465 hu p8 p13 p14 p4 p2 a3 p7 p15)
    let p17 := fun hu => cl340 hu p16
    let p18 := of_not_ne (fun hu => cl70 hu a1 p17)
    let p19 := fun hu => cl335 p18 hu
    let p20 := of_not_ne (fun hu => cl110 p19 hu a3)
    let p21 := fun hu => cl387 p20 hu
    let p22 := of_not_ne (fun hu => cl158 hu p21 p7)
    let p23 := fun hu => cl224 hu p22
    let p24 := fun hu => cl222 hu p6
    let p25 := of_not_ne (fun hu => cl18 p23 p24 hu)
    let p26 := fun hu => cl217 p25 hu
    let p27 := of_not_ne (fun hu => cl34 hu p0 p26)
    let p28 := fun hu => cl269 hu p18
    let p29 := fun hu => cl277 hu a5
    let p30 := of_not_ne (fun hu => cl38 p28 hu p29)
    let p31 := fun hu => cl267 p30 hu
    let p32 := fun hu => cl283 hu p16
    let p33 := of_not_ne (fun hu => cl42 hu p31 p32)
    let p34 := fun hu => cl278 p33 hu
    let p35 := fun hu => cl417 hu
    let p36 := of_not_ne (fun hu => cl50 p34 p35 hu)
    let p37 := fun hu => cl298 p36 hu
    let p38 := of_not_ne (fun hu => cl138 hu p14 p37)
    cl263 p27 p38
  have cl467 : col 35 = 2 → col 15 ≠ 0 → col 31 ≠ 0 → col 34 ≠ 1 → col 10 ≠ 1 → col 17 ≠ 1 → col 27 ≠ 2 → col 39 ≠ 2 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl340 hu a0
    let p1 := of_not_ne (fun hu => cl70 hu a5 p0)
    let p2 := fun hu => cl335 p1 hu
    let p3 := of_not_ne (fun hu => cl110 p2 hu a6)
    let p4 := fun hu => cl387 p3 hu
    let p5 := of_not_ne (fun hu => cl158 hu p4 a7)
    let p6 := fun hu => cl224 hu p5
    let p7 := fun hu => cl283 hu a0
    let p8 := of_not_ne (fun hu => cl42 hu a4 p7)
    let p9 := fun hu => cl278 p8 hu
    let p10 := fun hu => cl417 hu
    let p11 := of_not_ne (fun hu => cl50 p9 p10 hu)
    let p12 := fun hu => cl298 p11 hu
    let p13 := of_not_ne (fun hu => cl138 hu a3 p12)
    let p14 := fun hu => cl263 hu p13
    let p15 := fun hu => cl435 hu
    let p16 := of_not_ne (fun hu => cl34 p14 p15 hu)
    let p17 := fun hu => cl217 hu p16
    let p18 := of_not_ne (fun hu => cl18 p6 hu p17)
    let p19 := fun hu => cl219 p18 hu
    let p20 := fun hu => cl236 hu p5
    let p21 := fun hu => cl325 hu a0
    let p22 := of_not_ne (fun hu => cl62 a1 hu p21)
    let p23 := fun hu => cl228 hu p22
    let p24 := of_not_ne (fun hu => cl22 p20 p23 hu)
    let p25 := fun hu => cl232 p24 hu
    let p26 := of_not_ne (fun hu => cl86 hu p19 p25)
    let p27 := fun hu => cl235 p24 hu
    let p28 := of_not_ne (fun hu => cl126 a2 hu p27)
    let p29 := fun hu => cl372 hu p28
    let p30 := of_not_ne (fun hu => cl94 hu p29 a8)
    cl359 p26 p30
  have cl468 : col 15 ≠ 0 → col 31 ≠ 0 → col 34 ≠ 1 → col 10 ≠ 1 → col 17 ≠ 1 → col 26 ≠ 0 → col 18 ≠ 1 → col 27 ≠ 2 → col 39 ≠ 2 → col 25 ≠ 2 → col 23 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl467 hu a0 a1 a2 a3 a4 a7 a8 a10
    let p1 := of_not_ne (fun hu => cl465 p0 a0 hu a2 a5 a6 a7 a8 a11)
    let p2 := fun hu => cl362 p1 hu
    let p3 := of_not_ne (fun hu => cl102 p2 hu a9)
    let p4 := fun hu => cl378 p3 hu
    let p5 := fun hu => cl417 hu
    let p6 := fun hu => cl464 hu p0 a0 a2 a11
    let p7 := of_not_ne (fun hu => cl50 hu p5 p6)
    let p8 := fun hu => cl296 p7 hu
    let p9 := of_not_ne (fun hu => cl439 p8 a5 a6 hu a11)
    let p10 := fun hu => cl223 p9 hu
    cl106 a5 p4 p10
  have cl469 : col 31 ≠ 0 → col 34 ≠ 1 → col 3 ≠ 2 → col 10 ≠ 1 → col 17 ≠ 1 → col 26 ≠ 0 → col 18 ≠ 1 → col 27 ≠ 2 → col 39 ≠ 2 → col 25 ≠ 2 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl468 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a2)
    let p1 := of_not_ne (fun hu => cl440 p0 a0 hu)
    let p2 := fun hu => cl235 p1 hu
    let p3 := of_not_ne (fun hu => cl126 a0 hu p2)
    let p4 := fun hu => cl372 hu p3
    let p5 := of_not_ne (fun hu => cl94 hu p4 a10)
    let p6 := fun hu => cl359 hu p5
    let p7 := fun hu => cl232 p1 hu
    let p8 := of_not_ne (fun hu => cl86 p6 hu p7)
    let p9 := fun hu => cl219 hu p8
    let p10 := fun hu => cl463 p0 hu a4 a7 a8
    let p11 := of_not_ne (fun hu => cl106 a5 p10 hu)
    let p12 := fun hu => cl223 hu p11
    let p13 := of_not_ne (fun hu => cl18 hu p9 p12)
    let p14 := fun hu => cl224 p13 hu
    let p15 := of_not_ne (fun hu => cl158 p14 hu a8)
    let p16 := fun hu => cl387 hu p15
    let p17 := of_not_ne (fun hu => cl110 hu p16 a7)
    let p18 := fun hu => cl335 hu p17
    let p19 := fun hu => cl323 p0 hu
    let p20 := fun hu => cl408 hu p15
    let p21 := of_not_ne (fun hu => cl142 p19 p20 hu)
    let p22 := fun hu => cl340 hu p21
    cl70 p18 a4 p22
  have cl470 : col 37 = 0 → col 24 ≠ 0 → col 27 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl404 hu a0
    let p1 := fun hu => cl462 hu a1 a2 a3 a4
    let p2 := fun hu => cl196 hu a3
    let p3 := of_not_ne (fun hu => cl6 hu p1 p2)
    let p4 := fun hu => cl191 p3 hu
    let p5 := fun hu => cl412 hu a4
    let p6 := of_not_ne (fun hu => cl154 p4 hu p5)
    let p7 := fun hu => cl345 hu p6
    let p8 := fun hu => cl254 hu a0
    let p9 := fun hu => cl277 hu a4
    let p10 := fun hu => cl448 hu a1 a2 p9
    let p11 := of_not_ne (fun hu => cl30 p8 hu p10)
    let p12 := fun hu => cl249 p11 hu
    let p13 := fun hu => cl466 hu p12 p3 a2 a3 a4
    let p14 := of_not_ne (fun hu => cl74 hu p7 p13)
    let p15 := fun hu => cl206 hu p14
    let p16 := fun hu => cl214 hu a4
    let p17 := of_not_ne (fun hu => cl14 p15 hu p16)
    let p18 := fun hu => cl210 p17 hu
    let p19 := fun hu => cl204 p17 hu
    let p20 := fun hu => cl179 p3 hu
    let p21 := fun hu => cl382 hu a3
    let p22 := fun hu => cl436 hu p20 p7 p21
    let p23 := fun hu => cl452 hu a3 a4
    let p24 := fun hu => cl376 hu a3
    let p25 := of_not_ne (fun hu => cl469 hu p18 p16 p19 p12 p22 p7 a2 p23 p21 p24)
    let p26 := fun hu => cl188 p3 hu
    let p27 := of_not_ne (fun hu => cl437 p25 hu p26 p24)
    let p28 := fun hu => cl402 p27 hu
    let p29 := fun hu => cl353 hu p25
    let p30 := fun hu => cl427 hu
    let p31 := of_not_ne (fun hu => cl82 p29 p30 hu)
    let p32 := fun hu => cl358 p31 hu
    cl134 p0 p28 p32
  have cl471 : col 17 ≠ 1 → col 24 ≠ 0 → col 27 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl462 hu a1 a2 a3 a4
    let p1 := fun hu => cl196 hu a3
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl170 hu p2
    let p4 := fun hu => cl470 hu a1 a2 a3 a4
    let p5 := fun hu => cl185 p2 hu
    let p6 := fun hu => cl182 p2 hu
    let p7 := fun hu => cl244 hu a4
    let p8 := of_not_ne (fun hu => cl26 p6 hu p7)
    let p9 := fun hu => cl240 p8 hu
    let p10 := of_not_ne (fun hu => cl98 a1 p9 hu)
    let p11 := fun hu => cl286 hu p10
    let p12 := of_not_ne (fun hu => cl46 p5 hu p11)
    let p13 := fun hu => cl288 p12 hu
    let p14 := of_not_ne (fun hu => cl150 p4 p13 hu)
    let p15 := fun hu => cl178 hu p14
    let p16 := of_not_ne (fun hu => cl2 p3 hu p15)
    let p17 := fun hu => cl191 p2 hu
    let p18 := fun hu => cl412 hu a4
    let p19 := of_not_ne (fun hu => cl154 p17 hu p18)
    let p20 := fun hu => cl345 hu p19
    let p21 := fun hu => cl466 hu a0 p2 a2 a3 a4
    let p22 := of_not_ne (fun hu => cl74 hu p20 p21)
    let p23 := fun hu => cl206 hu p22
    let p24 := fun hu => cl214 hu a4
    let p25 := of_not_ne (fun hu => cl14 p23 hu p24)
    let p26 := fun hu => cl210 p25 hu
    let p27 := fun hu => cl204 p25 hu
    let p28 := fun hu => cl179 p2 hu
    let p29 := fun hu => cl382 hu a3
    let p30 := fun hu => cl436 hu p28 p20 p29
    let p31 := fun hu => cl452 hu a3 a4
    let p32 := fun hu => cl376 hu a3
    let p33 := of_not_ne (fun hu => cl469 hu p26 p24 p27 a0 p30 p20 a2 p31 p29 p32)
    let p34 := fun hu => cl188 p2 hu
    let p35 := of_not_ne (fun hu => cl437 p33 hu p34 p32)
    cl174 p16 p35
  have cl472 : col 24 ≠ 0 → col 27 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl471 hu a0 a1 a2 a3)
    let p1 := fun hu => cl270 hu p0
    let p2 := fun hu => cl277 hu a3
    let p3 := of_not_ne (fun hu => cl38 hu p1 p2)
    let p4 := fun hu => cl266 p3 hu
    let p5 := fun hu => cl462 hu a0 a1 a2 a3
    let p6 := fun hu => cl196 hu a2
    let p7 := of_not_ne (fun hu => cl6 hu p5 p6)
    let p8 := fun hu => cl179 p7 hu
    let p9 := fun hu => cl191 p7 hu
    let p10 := fun hu => cl412 hu a3
    let p11 := of_not_ne (fun hu => cl154 p9 hu p10)
    let p12 := fun hu => cl345 hu p11
    let p13 := fun hu => cl382 hu a2
    let p14 := fun hu => cl436 hu p8 p12 p13
    let p15 := fun hu => cl336 p0 hu
    let p16 := of_not_ne (fun hu => cl110 hu p15 a1)
    let p17 := fun hu => cl260 hu p16
    let p18 := fun hu => cl435 hu
    let p19 := of_not_ne (fun hu => cl34 p17 p18 hu)
    let p20 := fun hu => cl217 hu p19
    let p21 := fun hu => cl214 hu a3
    let p22 := of_not_ne (fun hu => cl439 hu p14 p12 p20 p21)
    let p23 := fun hu => cl209 hu p22
    let p24 := of_not_ne (fun hu => cl14 p23 hu p21)
    let p25 := fun hu => cl204 p24 hu
    let p26 := fun hu => cl296 hu p22
    let p27 := fun hu => cl417 hu
    let p28 := of_not_ne (fun hu => cl50 p26 p27 hu)
    let p29 := fun hu => cl280 hu p28
    cl42 p4 p25 p29
  have cl473 : col 27 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl472 hu a0 a1 a2)
    let p1 := fun hu => cl251 hu p0
    let p2 := fun hu => cl239 hu p0
    let p3 := fun hu => cl244 hu a2
    let p4 := of_not_ne (fun hu => cl26 p2 hu p3)
    let p5 := fun hu => cl183 hu p4
    let p6 := fun hu => cl196 hu a1
    let p7 := of_not_ne (fun hu => cl6 hu p5 p6)
    let p8 := fun hu => cl191 p7 hu
    let p9 := fun hu => cl412 hu a2
    let p10 := of_not_ne (fun hu => cl154 p8 hu p9)
    let p11 := fun hu => cl345 hu p10
    let p12 := fun hu => cl272 hu p0
    let p13 := fun hu => cl277 hu a2
    let p14 := of_not_ne (fun hu => cl38 p12 hu p13)
    let p15 := fun hu => cl270 p14 hu
    let p16 := fun hu => cl466 hu p15 p7 a0 a1 a2
    let p17 := of_not_ne (fun hu => cl74 hu p11 p16)
    let p18 := fun hu => cl206 hu p17
    let p19 := fun hu => cl214 hu a2
    let p20 := of_not_ne (fun hu => cl14 p18 hu p19)
    let p21 := fun hu => cl210 p20 hu
    let p22 := fun hu => cl267 p14 hu
    let p23 := fun hu => cl179 p7 hu
    let p24 := fun hu => cl382 hu a1
    let p25 := fun hu => cl436 hu p23 p11 p24
    let p26 := fun hu => cl452 hu a1 a2
    let p27 := fun hu => cl376 hu a1
    let p28 := of_not_ne (fun hu => cl469 hu p21 p19 p22 p15 p25 p11 a0 p26 p24 p27)
    let p29 := fun hu => cl188 p7 hu
    let p30 := of_not_ne (fun hu => cl437 p28 hu p29 p27)
    let p31 := fun hu => cl402 p30 hu
    let p32 := fun hu => cl353 hu p28
    let p33 := fun hu => cl427 hu
    let p34 := of_not_ne (fun hu => cl82 p32 p33 hu)
    let p35 := fun hu => cl358 p34 hu
    let p36 := of_not_ne (fun hu => cl134 hu p31 p35)
    let p37 := fun hu => cl404 p36 hu
    let p38 := fun hu => cl170 hu p7
    let p39 := fun hu => cl174 hu p30
    let p40 := of_not_ne (fun hu => cl2 p38 p39 hu)
    let p41 := fun hu => cl178 p40 hu
    let p42 := of_not_ne (fun hu => cl150 p37 hu p41)
    let p43 := fun hu => cl255 hu p42
    let p44 := fun hu => cl305 hu p36
    let p45 := fun hu => cl418 hu
    let p46 := of_not_ne (fun hu => cl54 p44 p45 hu)
    let p47 := fun hu => cl247 hu p46
    cl30 p1 p43 p47
  have cl474 : col 26 ≠ 0 → col 21 ≠ 1 → col 26 ≠ 2 → col 18 ≠ 1 → col 34 ≠ 0 → col 25 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl106 a0 hu a2)
    let p1 := fun hu => cl378 hu p0
    let p2 := of_not_ne (fun hu => cl102 hu p1 a5)
    let p3 := fun hu => cl362 hu p2
    let p4 := of_not_ne (fun hu => cl438 p0 a4 hu)
    let p5 := fun hu => cl220 p4 hu
    cl86 p3 a1 p5
  have cl475 : col 3 = 1 → col 17 = 0 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl418 hu
    let p1 := of_not_ne (fun hu => cl473 hu a2 a3)
    let p2 := fun hu => cl304 hu p1
    let p3 := of_not_ne (fun hu => cl54 hu p0 p2)
    let p4 := fun hu => cl305 p3 hu
    let p5 := fun hu => cl338 a1 hu
    let p6 := fun hu => cl417 hu
    let p7 := fun hu => cl435 hu
    let p8 := fun hu => cl262 hu p1
    let p9 := of_not_ne (fun hu => cl34 hu p7 p8)
    let p10 := fun hu => cl263 p9 hu
    let p11 := fun hu => cl210 a0 hu
    let p12 := of_not_ne (fun hu => cl138 p10 p11 hu)
    let p13 := fun hu => cl298 hu p12
    let p14 := of_not_ne (fun hu => cl50 hu p6 p13)
    let p15 := fun hu => cl278 hu p14
    let p16 := fun hu => cl204 a0 hu
    let p17 := of_not_ne (fun hu => cl42 p15 p16 hu)
    let p18 := fun hu => cl283 p17 hu
    let p19 := of_not_ne (fun hu => cl142 p5 hu p18)
    let p20 := fun hu => cl408 p19 hu
    let p21 := fun hu => cl452 hu a2 a3
    let p22 := of_not_ne (fun hu => cl158 hu p20 p21)
    let p23 := fun hu => cl236 hu p22
    let p24 := fun hu => cl290 p14 hu
    let p25 := fun hu => cl324 hu p19
    let p26 := of_not_ne (fun hu => cl62 p24 p25 hu)
    let p27 := fun hu => cl229 hu p26
    let p28 := of_not_ne (fun hu => cl22 p23 hu p27)
    let p29 := fun hu => cl231 p28 hu
    let p30 := fun hu => cl385 hu p12
    let p31 := fun hu => cl207 a0 hu
    let p32 := fun hu => cl382 hu a2
    let p33 := fun hu => cl17 a0 hu
    let p34 := of_not_ne (fun hu => cl474 hu p29 p30 p31 p10 p32 p33)
    let p35 := of_not_ne (fun hu => cl436 p34 hu p31 p32)
    let p36 := fun hu => cl179 hu p35
    let p37 := fun hu => cl196 hu a2
    let p38 := of_not_ne (fun hu => cl6 p36 hu p37)
    let p39 := fun hu => cl183 p38 hu
    let p40 := fun hu => cl244 hu a3
    let p41 := of_not_ne (fun hu => cl26 hu p39 p40)
    let p42 := fun hu => cl239 p41 hu
    let p43 := fun hu => cl269 hu a1
    let p44 := fun hu => cl277 hu a3
    let p45 := of_not_ne (fun hu => cl38 p43 hu p44)
    let p46 := fun hu => cl273 p45 hu
    let p47 := of_not_ne (fun hu => cl98 p42 p46 hu)
    let p48 := fun hu => cl253 hu p47
    let p49 := fun hu => cl189 p38 hu
    let p50 := fun hu => cl186 p38 hu
    let p51 := fun hu => cl171 hu p38
    let p52 := fun hu => cl376 hu a2
    let p53 := of_not_ne (fun hu => cl449 a1 p48 hu p24 p42 p49 p50 p51 p18 p52)
    let p54 := fun hu => cl402 p53 hu
    let p55 := of_not_ne (fun hu => cl134 p4 p54 hu)
    let p56 := fun hu => cl248 hu a1
    let p57 := of_not_ne (fun hu => cl30 p56 hu p48)
    let p58 := of_not_ne (fun hu => cl444 p57 hu p42 p50)
    cl406 p55 p58
  have cl476 : col 1 = 1 → col 15 ≠ 0 → col 35 ≠ 2 → col 24 ≠ 1 → col 17 = 0 → col 33 ≠ 0 → col 7 ≠ 0 → col 23 ≠ 2 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl183 a0 hu
    let p1 := of_not_ne (fun hu => cl26 hu p0 a8)
    let p2 := fun hu => cl239 p1 hu
    let p3 := of_not_ne (fun hu => cl98 p2 a3 hu)
    let p4 := fun hu => cl253 hu p3
    let p5 := fun hu => cl189 a0 hu
    let p6 := fun hu => cl186 a0 hu
    let p7 := fun hu => cl171 hu a0
    let p8 := of_not_ne (fun hu => cl449 a4 p4 hu a1 p2 p5 p6 p7 a2 a7)
    let p9 := fun hu => cl402 p8 hu
    let p10 := of_not_ne (fun hu => cl134 a5 p9 hu)
    let p11 := of_not_ne (fun hu => cl30 a6 hu p4)
    let p12 := of_not_ne (fun hu => cl444 p11 hu p2 p6)
    cl406 p10 p12
  have cl477 : col 17 = 0 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl475 hu a0 a1 a2
    let p1 := fun hu => cl214 hu a2
    let p2 := of_not_ne (fun hu => cl14 hu p0 p1)
    let p3 := fun hu => cl209 p2 hu
    let p4 := fun hu => cl417 hu
    let p5 := fun hu => cl203 p2 hu
    let p6 := fun hu => cl269 hu a0
    let p7 := fun hu => cl277 hu a2
    let p8 := of_not_ne (fun hu => cl38 p6 hu p7)
    let p9 := fun hu => cl267 p8 hu
    let p10 := of_not_ne (fun hu => cl42 p5 p9 hu)
    let p11 := fun hu => cl280 p10 hu
    let p12 := of_not_ne (fun hu => cl50 hu p4 p11)
    let p13 := fun hu => cl290 p12 hu
    let p14 := fun hu => cl283 p10 hu
    let p15 := fun hu => cl273 p8 hu
    let p16 := fun hu => cl418 hu
    let p17 := of_not_ne (fun hu => cl473 hu a1 a2)
    let p18 := fun hu => cl304 hu p17
    let p19 := of_not_ne (fun hu => cl54 hu p16 p18)
    let p20 := fun hu => cl305 p19 hu
    let p21 := fun hu => cl248 hu a0
    let p22 := fun hu => cl376 hu a1
    let p23 := fun hu => cl244 hu a2
    let p24 := fun hu => cl476 hu p13 p14 p15 a0 p20 p21 p22 p23
    let p25 := fun hu => cl196 hu a1
    let p26 := of_not_ne (fun hu => cl6 hu p24 p25)
    let p27 := fun hu => cl179 p26 hu
    let p28 := fun hu => cl191 p26 hu
    let p29 := fun hu => cl412 hu a2
    let p30 := of_not_ne (fun hu => cl154 p28 hu p29)
    let p31 := fun hu => cl345 hu p30
    let p32 := fun hu => cl382 hu a1
    let p33 := fun hu => cl436 hu p27 p31 p32
    let p34 := of_not_ne (fun hu => cl439 p3 p33 p31 hu p1)
    let p35 := fun hu => cl338 a0 hu
    let p36 := of_not_ne (fun hu => cl142 p35 hu p14)
    let p37 := fun hu => cl408 p36 hu
    let p38 := fun hu => cl452 hu a1 a2
    let p39 := of_not_ne (fun hu => cl158 hu p37 p38)
    let p40 := fun hu => cl236 hu p39
    let p41 := fun hu => cl324 hu p36
    let p42 := of_not_ne (fun hu => cl62 p13 p41 hu)
    let p43 := fun hu => cl229 hu p42
    let p44 := of_not_ne (fun hu => cl22 p40 hu p43)
    let p45 := fun hu => cl231 p44 hu
    let p46 := of_not_ne (fun hu => cl474 p33 p45 hu p31 p3 p32 p1)
    cl223 p34 p46
  have cl478 : col 26 = 1 → col 18 ≠ 0 → col 2 ≠ 1 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl378 hu a0
    let p1 := of_not_ne (fun hu => cl102 hu p0 a3)
    let p2 := fun hu => cl200 hu p1
    let p3 := fun hu => cl342 hu a0
    let p4 := of_not_ne (fun hu => cl74 a1 p3 hu)
    let p5 := fun hu => cl199 hu p4
    cl10 p2 a2 p5
  have cl479 : col 31 = 0 → col 0 ≠ 1 → col 37 ≠ 2 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl353 hu a0
    let p1 := fun hu => cl427 hu
    let p2 := of_not_ne (fun hu => cl82 p0 p1 hu)
    let p3 := fun hu => cl358 p2 hu
    let p4 := of_not_ne (fun hu => cl134 a3 hu p3)
    let p5 := fun hu => cl405 p4 hu
    let p6 := of_not_ne (fun hu => cl150 hu p5 a2)
    let p7 := fun hu => cl176 hu p6
    let p8 := fun hu => cl398 a0 hu
    let p9 := fun hu => cl402 hu p4
    let p10 := of_not_ne (fun hu => cl130 p8 p9 hu)
    let p11 := fun hu => cl175 hu p10
    cl2 p7 a1 p11
  have cl480 : col 21 = 2 → col 5 ≠ 1 → col 4 ≠ 0 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl232 hu a0
    let p1 := of_not_ne (fun hu => cl22 hu a1 p0)
    let p2 := fun hu => cl236 p1 hu
    let p3 := fun hu => cl220 hu a0
    let p4 := of_not_ne (fun hu => cl18 a2 hu p3)
    let p5 := fun hu => cl225 p4 hu
    cl158 p2 p5 a3
  have cl481 : col 21 = 1 → col 26 ≠ 1 → col 4 ≠ 0 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl363 a0 hu
    let p1 := of_not_ne (fun hu => cl102 hu p0 a3)
    let p2 := fun hu => cl377 p1 hu
    let p3 := fun hu => cl219 hu a0
    let p4 := of_not_ne (fun hu => cl18 a2 p3 hu)
    let p5 := fun hu => cl223 p4 hu
    cl106 p2 a1 p5
  have cl482 : col 5 = 1 → col 15 ≠ 0 → col 35 ≠ 1 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl237 a0 hu
    let p1 := of_not_ne (fun hu => cl158 hu p0 a3)
    let p2 := fun hu => cl407 hu p1
    let p3 := fun hu => cl228 a0 hu
    let p4 := of_not_ne (fun hu => cl62 a1 p3 hu)
    let p5 := fun hu => cl325 p4 hu
    cl142 p2 a2 p5
  have cl483 : col 5 ≠ 1 → col 21 ≠ 1 → col 31 ≠ 0 → col 4 ≠ 0 → col 39 ≠ 2 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl480 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl86 hu a1 p0)
    let p2 := fun hu => cl359 p1 hu
    let p3 := of_not_ne (fun hu => cl94 p2 hu a5)
    let p4 := fun hu => cl372 p3 hu
    let p5 := fun hu => cl230 hu p1
    let p6 := of_not_ne (fun hu => cl22 p5 a0 hu)
    let p7 := fun hu => cl235 p6 hu
    cl126 a2 p4 p7
  have cl484 : col 40 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl477 hu a0 a1
    let p1 := of_not_ne (fun hu => cl473 hu a0 a1)
    let p2 := fun hu => cl337 hu p1
    let p3 := of_not_ne (fun hu => cl70 p0 hu p2)
    let p4 := fun hu => cl270 hu p3
    let p5 := fun hu => cl277 hu a1
    let p6 := of_not_ne (fun hu => cl38 hu p4 p5)
    let p7 := fun hu => cl272 p6 hu
    let p8 := fun hu => cl418 hu
    let p9 := fun hu => cl304 hu p1
    let p10 := of_not_ne (fun hu => cl54 hu p8 p9)
    let p11 := fun hu => cl245 hu p10
    let p12 := fun hu => cl249 hu p3
    let p13 := of_not_ne (fun hu => cl30 p11 p12 hu)
    let p14 := fun hu => cl253 p13 hu
    let p15 := of_not_ne (fun hu => cl98 p7 hu p14)
    let p16 := fun hu => cl240 hu p15
    let p17 := fun hu => cl244 hu a1
    let p18 := of_not_ne (fun hu => cl26 hu p16 p17)
    let p19 := fun hu => cl182 hu p18
    let p20 := fun hu => cl196 hu a0
    let p21 := of_not_ne (fun hu => cl6 p19 hu p20)
    let p22 := fun hu => cl192 p21 hu
    let p23 := fun hu => cl412 hu a1
    let p24 := of_not_ne (fun hu => cl154 hu p22 p23)
    let p25 := fun hu => cl344 hu p24
    let p26 := fun hu => cl180 p21 hu
    let p27 := fun hu => cl382 hu a0
    let p28 := fun hu => cl478 hu p25 p26 p27
    let p29 := fun hu => cl435 hu
    let p30 := fun hu => cl262 hu p1
    let p31 := of_not_ne (fun hu => cl34 hu p29 p30)
    let p32 := fun hu => cl215 hu p31
    let p33 := fun hu => cl481 hu p28 p32 p27
    let p34 := fun hu => cl171 hu p21
    let p35 := fun hu => cl256 p13 hu
    let p36 := fun hu => cl305 p10 hu
    let p37 := fun hu => cl479 hu p34 p35 p36
    let p38 := fun hu => cl452 hu a0 a1
    let p39 := fun hu => cl376 hu a0
    let p40 := of_not_ne (fun hu => cl483 hu p33 p37 p32 p38 p39)
    let p41 := fun hu => cl25 p40 hu
    let p42 := fun hu => cl440 hu p37 p41
    let p43 := fun hu => cl339 p3 hu
    cl482 p40 p42 p43 p38
  have cl485 : col 9 = 0 → col 17 ≠ 2 → col 33 ≠ 2 → col 31 = 0 → col 27 ≠ 0 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl272 a0 hu
    let p1 := fun hu => cl418 hu
    let p2 := fun hu => cl269 a0 hu
    let p3 := of_not_ne (fun hu => cl70 p2 hu a1)
    let p4 := fun hu => cl336 p3 hu
    let p5 := of_not_ne (fun hu => cl110 a4 p4 hu)
    let p6 := fun hu => cl304 hu p5
    let p7 := of_not_ne (fun hu => cl54 hu p1 p6)
    let p8 := fun hu => cl245 hu p7
    let p9 := fun hu => cl249 hu p3
    let p10 := of_not_ne (fun hu => cl30 p8 p9 hu)
    let p11 := fun hu => cl253 p10 hu
    let p12 := of_not_ne (fun hu => cl98 p0 hu p11)
    let p13 := fun hu => cl240 hu p12
    let p14 := of_not_ne (fun hu => cl26 hu p13 a5)
    let p15 := fun hu => cl182 hu p14
    let p16 := fun hu => cl256 p10 hu
    let p17 := fun hu => cl305 p7 hu
    let p18 := of_not_ne (fun hu => cl479 a3 hu p16 p17)
    let p19 := fun hu => cl171 p18 hu
    let p20 := of_not_ne (fun hu => cl134 p17 hu a2)
    let p21 := fun hu => cl405 p20 hu
    let p22 := of_not_ne (fun hu => cl150 hu p21 p16)
    let p23 := fun hu => cl287 hu p22
    let p24 := fun hu => cl285 hu p12
    let p25 := of_not_ne (fun hu => cl46 p23 p24 hu)
    let p26 := fun hu => cl187 hu p25
    cl6 p15 p19 p26
  have cl486 : col 25 = 0 → col 23 ≠ 0 → col 21 ≠ 1 → col 40 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl380 a0 hu
    let p1 := of_not_ne (fun hu => cl162 p0 hu a3)
    let p2 := fun hu => cl375 hu p1
    let p3 := fun hu => cl362 hu a0
    let p4 := of_not_ne (fun hu => cl86 p3 a2 hu)
    let p5 := fun hu => cl361 p4 hu
    cl94 a1 p2 p5
  have cl487 : col 9 = 1 → col 25 ≠ 0 → col 15 = 0 → col 39 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl267 a0 hu
    let p1 := fun hu => cl290 hu a2
    let p2 := fun hu => cl417 hu
    let p3 := of_not_ne (fun hu => cl50 p1 p2 hu)
    let p4 := fun hu => cl280 hu p3
    let p5 := of_not_ne (fun hu => cl42 hu p0 p4)
    let p6 := fun hu => cl203 hu p5
    let p7 := fun hu => cl214 hu a4
    let p8 := of_not_ne (fun hu => cl14 p6 hu p7)
    let p9 := fun hu => cl210 p8 hu
    let p10 := fun hu => cl298 p3 hu
    let p11 := of_not_ne (fun hu => cl138 hu p9 p10)
    let p12 := fun hu => cl383 hu p11
    let p13 := fun hu => cl270 a0 hu
    let p14 := fun hu => cl263 hu p11
    let p15 := fun hu => cl435 hu
    let p16 := of_not_ne (fun hu => cl34 p14 p15 hu)
    let p17 := fun hu => cl262 p16 hu
    let p18 := fun hu => cl463 a2 hu p13 p17 a3
    let p19 := of_not_ne (fun hu => cl106 p12 p18 hu)
    let p20 := fun hu => cl379 hu p19
    let p21 := of_not_ne (fun hu => cl102 a1 hu p20)
    let p22 := fun hu => cl381 p21 hu
    let p23 := fun hu => cl484 hu a4
    let p24 := of_not_ne (fun hu => cl162 hu p22 p23)
    let p25 := fun hu => cl194 hu p24
    let p26 := fun hu => cl207 p8 hu
    let p27 := fun hu => cl343 hu p19
    let p28 := of_not_ne (fun hu => cl74 hu p26 p27)
    let p29 := fun hu => cl344 p28 hu
    let p30 := fun hu => cl412 hu a4
    let p31 := of_not_ne (fun hu => cl154 p29 hu p30)
    let p32 := fun hu => cl192 hu p31
    let p33 := fun hu => cl197 hu p28
    let p34 := fun hu => cl201 hu p21
    let p35 := of_not_ne (fun hu => cl10 p33 p34 hu)
    let p36 := fun hu => cl181 hu p35
    cl6 p25 p32 p36
  have cl488 : col 15 = 0 → col 39 ≠ 2 → col 5 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl323 a0 hu
    let p1 := fun hu => cl25 a2 hu
    let p2 := of_not_ne (fun hu => cl440 a0 hu p1)
    let p3 := fun hu => cl371 hu p2
    let p4 := fun hu => cl231 a2 hu
    let p5 := fun hu => cl484 hu a3
    let p6 := fun hu => cl486 hu p3 p4 p5
    let p7 := fun hu => cl487 hu p6 a0 a1 a3
    let p8 := fun hu => cl277 hu a3
    let p9 := of_not_ne (fun hu => cl38 hu p7 p8)
    let p10 := fun hu => cl266 p9 hu
    let p11 := fun hu => cl290 hu a0
    let p12 := fun hu => cl417 hu
    let p13 := of_not_ne (fun hu => cl50 p11 p12 hu)
    let p14 := fun hu => cl280 hu p13
    let p15 := of_not_ne (fun hu => cl42 p10 hu p14)
    let p16 := fun hu => cl282 p15 hu
    let p17 := fun hu => cl320 a0 hu
    let p18 := fun hu => cl427 hu
    let p19 := of_not_ne (fun hu => cl82 p17 p18 hu)
    let p20 := fun hu => cl358 p19 hu
    let p21 := fun hu => cl237 a2 hu
    let p22 := of_not_ne (fun hu => cl158 hu p21 a1)
    let p23 := fun hu => cl386 hu p22
    let p24 := fun hu => cl244 hu a3
    let p25 := of_not_ne (fun hu => cl485 p9 hu p20 p2 p23 p24)
    let p26 := fun hu => cl340 p25 hu
    cl142 p0 p16 p26
  have cl489 : col 33 ≠ 2 → col 7 ≠ 2 → col 24 ≠ 0 → col 1 ≠ 0 → col 30 ≠ 1 → col 33 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl134 a5 hu a0)
    let p1 := fun hu => cl402 hu p0
    let p2 := of_not_ne (fun hu => cl130 hu p1 a6)
    let p3 := fun hu => cl395 hu p2
    let p4 := of_not_ne (fun hu => cl122 p3 a4 hu)
    let p5 := fun hu => cl190 hu p4
    let p6 := of_not_ne (fun hu => cl6 a3 hu p5)
    let p7 := fun hu => cl171 hu p6
    let p8 := of_not_ne (fun hu => cl458 p2 hu a0 p7)
    let p9 := fun hu => cl186 p6 hu
    cl460 p8 p9 a1 a2
  have cl490 : col 9 = 0 → col 1 ≠ 0 → col 30 ≠ 1 → col 33 ≠ 0 → col 32 ≠ 2 → col 17 ≠ 1 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl269 a0 hu
    let p1 := of_not_ne (fun hu => cl70 p0 a5 hu)
    let p2 := fun hu => cl250 hu p1
    let p3 := fun hu => cl272 a0 hu
    let p4 := of_not_ne (fun hu => cl489 hu p2 p3 a1 a2 a3 a4)
    let p5 := fun hu => cl337 p1 hu
    let p6 := of_not_ne (fun hu => cl445 p4 p3 hu p5 a6)
    let p7 := fun hu => cl186 hu p6
    let p8 := of_not_ne (fun hu => cl6 a1 p7 hu)
    let p9 := fun hu => cl190 p8 hu
    let p10 := of_not_ne (fun hu => cl122 hu a2 p9)
    let p11 := fun hu => cl395 p10 hu
    let p12 := fun hu => cl288 p6 hu
    let p13 := fun hu => cl406 p4 hu
    let p14 := of_not_ne (fun hu => cl150 hu p12 p13)
    let p15 := fun hu => cl176 hu p14
    let p16 := fun hu => cl172 hu p8
    let p17 := of_not_ne (fun hu => cl2 p15 hu p16)
    let p18 := fun hu => cl174 p17 hu
    cl130 p11 p18 a4
  have cl491 : col 1 = 2 → col 0 ≠ 0 → col 30 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl190 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu a2 p0)
    let p2 := fun hu => cl395 p1 hu
    let p3 := fun hu => cl172 hu a0
    let p4 := of_not_ne (fun hu => cl2 a1 hu p3)
    let p5 := fun hu => cl174 p4 hu
    cl130 p2 p5 a3
  have cl492 : col 33 = 2 → col 7 ≠ 2 → col 1 ≠ 0 → col 30 ≠ 1 → col 32 ≠ 2 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl307 hu a0
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl245 hu p2
    let p4 := of_not_ne (fun hu => cl30 p3 hu a1)
    let p5 := fun hu => cl255 p4 hu
    let p6 := fun hu => cl406 a0 hu
    let p7 := of_not_ne (fun hu => cl150 hu p5 p6)
    let p8 := fun hu => cl176 hu p7
    let p9 := fun hu => cl491 hu p8 a3 a4
    let p10 := of_not_ne (fun hu => cl6 a2 hu p9)
    let p11 := fun hu => cl183 p10 hu
    let p12 := of_not_ne (fun hu => cl26 hu p11 a5)
    let p13 := fun hu => cl186 p10 hu
    let p14 := of_not_ne (fun hu => cl444 p4 p6 hu p13)
    cl239 p12 p14
  have cl493 : col 7 ≠ 2 → col 1 ≠ 0 → col 30 ≠ 1 → col 33 ≠ 0 → col 32 ≠ 2 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl492 hu a0 a1 a2 a4 a5
    let p1 := of_not_ne (fun hu => cl134 a3 hu p0)
    let p2 := fun hu => cl402 hu p1
    let p3 := of_not_ne (fun hu => cl130 hu p2 a4)
    let p4 := fun hu => cl173 hu p3
    let p5 := fun hu => cl491 hu p4 a2 a4
    let p6 := of_not_ne (fun hu => cl6 a1 hu p5)
    let p7 := of_not_ne (fun hu => cl489 p0 a0 hu a1 a2 a3 a4)
    let p8 := fun hu => cl239 hu p7
    let p9 := of_not_ne (fun hu => cl26 p8 hu a5)
    cl183 p6 p9
  have cl494 : col 23 = 1 → col 33 ≠ 0 → col 32 ≠ 2 → col 23 ≠ 2 → col 17 ≠ 1 → col 35 ≠ 2 → col 15 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl375 a0 hu
    let p1 := fun hu => cl484 hu a7
    let p2 := of_not_ne (fun hu => cl162 hu p0 p1)
    let p3 := fun hu => cl194 hu p2
    let p4 := fun hu => cl369 a0 hu
    let p5 := fun hu => cl277 hu a7
    let p6 := fun hu => cl490 hu p3 p4 a1 a2 a4 p5
    let p7 := of_not_ne (fun hu => cl38 p6 hu p5)
    let p8 := fun hu => cl273 p7 hu
    let p9 := fun hu => cl244 hu a7
    let p10 := of_not_ne (fun hu => cl493 hu p3 p4 a1 a2 p9)
    let p11 := fun hu => cl250 p10 hu
    let p12 := of_not_ne (fun hu => cl70 hu a4 p11)
    let p13 := fun hu => cl32 hu p10
    let p14 := fun hu => cl476 hu a6 a5 p8 p12 a1 p13 a3 p9
    let p15 := of_not_ne (fun hu => cl6 p3 p14 hu)
    let p16 := of_not_ne (fun hu => cl491 p15 hu p4 a2)
    let p17 := fun hu => cl176 p16 hu
    let p18 := fun hu => cl253 p10 hu
    let p19 := of_not_ne (fun hu => cl98 hu p8 p18)
    let p20 := fun hu => cl284 hu p19
    let p21 := fun hu => cl187 p15 hu
    let p22 := of_not_ne (fun hu => cl46 p20 hu p21)
    let p23 := fun hu => cl288 p22 hu
    let p24 := fun hu => cl256 p10 hu
    cl150 p17 p23 p24
  have cl495 : col 39 ≠ 2 → col 5 = 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl488 hu a0 a1 a2
    let p2 := fun hu => cl228 a1 hu
    let p3 := of_not_ne (fun hu => cl62 p1 p2 hu)
    let p4 := fun hu => cl292 hu p3
    let p5 := of_not_ne (fun hu => cl50 hu p0 p4)
    let p6 := fun hu => cl296 p5 hu
    let p7 := fun hu => cl427 hu
    let p8 := fun hu => cl322 p3 hu
    let p9 := of_not_ne (fun hu => cl82 hu p7 p8)
    let p10 := fun hu => cl356 p9 hu
    let p11 := fun hu => cl25 a1 hu
    let p12 := fun hu => cl450 hu p1 p11
    let p13 := fun hu => cl234 a1 hu
    let p14 := of_not_ne (fun hu => cl126 p12 p13 hu)
    let p15 := fun hu => cl400 p14 hu
    let p16 := fun hu => cl373 hu p14
    let p17 := of_not_ne (fun hu => cl482 a1 p1 hu a0)
    let p18 := fun hu => cl339 hu p17
    let p19 := fun hu => cl325 p3 hu
    let p20 := fun hu => cl494 hu p10 p15 p16 p18 p19 p1 a2
    let p21 := of_not_ne (fun hu => cl94 hu p20 p16)
    let p22 := fun hu => cl374 p21 hu
    let p23 := fun hu => cl484 hu a2
    let p24 := of_not_ne (fun hu => cl162 p22 hu p23)
    let p25 := fun hu => cl381 hu p24
    let p26 := fun hu => cl359 hu p21
    let p27 := fun hu => cl231 a1 hu
    let p28 := of_not_ne (fun hu => cl86 p26 p27 hu)
    let p29 := fun hu => cl364 p28 hu
    let p30 := of_not_ne (fun hu => cl102 hu p25 p29)
    let p31 := fun hu => cl377 p30 hu
    let p32 := fun hu => cl220 hu p28
    let p33 := fun hu => cl214 hu a2
    let p34 := of_not_ne (fun hu => cl439 p6 p31 hu p32 p33)
    let p35 := fun hu => cl345 p34 hu
    let p36 := fun hu => cl412 hu a2
    let p37 := of_not_ne (fun hu => cl154 hu p35 p36)
    let p38 := fun hu => cl191 hu p37
    let p39 := fun hu => cl195 hu p24
    let p40 := fun hu => cl200 hu p30
    let p41 := fun hu => cl198 hu p34
    let p42 := of_not_ne (fun hu => cl10 p40 p41 hu)
    let p43 := fun hu => cl181 hu p42
    cl6 p38 p39 p43
  have cl496 : col 31 = 2 → col 23 ≠ 1 → col 2 ≠ 2 → col 5 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl373 hu a0
    let p1 := of_not_ne (fun hu => cl94 hu a1 p0)
    let p2 := fun hu => cl374 p1 hu
    let p3 := fun hu => cl484 hu a4
    let p4 := of_not_ne (fun hu => cl162 p2 hu p3)
    let p5 := fun hu => cl381 hu p4
    let p6 := fun hu => cl359 hu p1
    let p7 := fun hu => cl231 a3 hu
    let p8 := of_not_ne (fun hu => cl86 p6 p7 hu)
    let p9 := fun hu => cl364 p8 hu
    let p10 := of_not_ne (fun hu => cl102 hu p5 p9)
    let p11 := fun hu => cl200 hu p10
    let p12 := of_not_ne (fun hu => cl10 p11 hu a2)
    let p13 := fun hu => cl417 hu
    let p14 := fun hu => cl128 hu a0
    let p15 := fun hu => cl25 a3 hu
    let p16 := fun hu => cl440 hu p14 p15
    let p17 := fun hu => cl228 a3 hu
    let p18 := of_not_ne (fun hu => cl62 p16 p17 hu)
    let p19 := fun hu => cl292 hu p18
    let p20 := of_not_ne (fun hu => cl50 hu p13 p19)
    let p21 := fun hu => cl296 p20 hu
    let p22 := fun hu => cl377 p10 hu
    let p23 := of_not_ne (fun hu => cl495 hu a3 a4)
    let p24 := fun hu => cl226 hu p23
    let p25 := fun hu => cl214 hu a4
    let p26 := of_not_ne (fun hu => cl439 p21 p22 hu p24 p25)
    cl198 p12 p26
  have cl497 : col 23 ≠ 1 → col 2 ≠ 2 → col 5 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl234 a2 hu
    let p1 := fun hu => cl496 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl25 a2 hu
    let p4 := of_not_ne (fun hu => cl450 p2 hu p3)
    let p5 := fun hu => cl323 p4 hu
    let p6 := of_not_ne (fun hu => cl495 hu a2 a3)
    let p7 := fun hu => cl409 hu p6
    let p8 := of_not_ne (fun hu => cl142 p5 hu p7)
    let p9 := fun hu => cl282 hu p8
    let p10 := fun hu => cl290 hu p4
    let p11 := fun hu => cl417 hu
    let p12 := of_not_ne (fun hu => cl50 p10 p11 hu)
    let p13 := fun hu => cl280 hu p12
    let p14 := of_not_ne (fun hu => cl42 hu p9 p13)
    let p15 := fun hu => cl203 hu p14
    let p16 := fun hu => cl214 hu a3
    let p17 := of_not_ne (fun hu => cl14 p15 hu p16)
    let p18 := fun hu => cl207 p17 hu
    let p19 := fun hu => cl210 p17 hu
    let p20 := fun hu => cl298 p12 hu
    let p21 := of_not_ne (fun hu => cl138 hu p19 p20)
    let p22 := fun hu => cl383 hu p21
    let p23 := fun hu => cl231 a2 hu
    let p24 := fun hu => cl371 hu p2
    let p25 := of_not_ne (fun hu => cl94 p24 a0 hu)
    let p26 := fun hu => cl361 hu p25
    let p27 := of_not_ne (fun hu => cl86 hu p23 p26)
    let p28 := fun hu => cl218 hu p27
    let p29 := fun hu => cl226 hu p6
    let p30 := of_not_ne (fun hu => cl18 p28 hu p29)
    let p31 := fun hu => cl222 p30 hu
    let p32 := of_not_ne (fun hu => cl106 p22 p31 hu)
    let p33 := fun hu => cl343 hu p32
    let p34 := of_not_ne (fun hu => cl74 hu p18 p33)
    let p35 := fun hu => cl197 hu p34
    let p36 := fun hu => cl484 hu a3
    let p37 := fun hu => cl486 hu p24 p23 p36
    let p38 := fun hu => cl379 hu p32
    let p39 := of_not_ne (fun hu => cl102 p37 hu p38)
    let p40 := fun hu => cl201 hu p39
    cl10 p35 p40 a1
  have cl498 : col 25 ≠ 2 → col 15 = 0 → col 25 ≠ 0 → col 2 ≠ 2 → col 35 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl102 a2 hu a0)
    let p1 := fun hu => cl201 hu p0
    let p2 := of_not_ne (fun hu => cl10 hu p1 a3)
    let p3 := of_not_ne (fun hu => cl442 a1 p1 hu a4 a0 a5)
    cl197 p2 p3
  have cl499 : col 15 = 0 → col 25 ≠ 0 → col 2 ≠ 2 → col 35 ≠ 2 → col 4 ≠ 2 → col 21 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl498 hu a0 a1 a2 a3 a6)
    let p1 := fun hu => cl364 hu p0
    let p2 := of_not_ne (fun hu => cl86 hu a5 p1)
    let p3 := fun hu => cl218 hu p2
    let p4 := of_not_ne (fun hu => cl18 p3 hu a4)
    let p5 := fun hu => cl222 p4 hu
    let p6 := fun hu => cl379 p0 hu
    let p7 := of_not_ne (fun hu => cl106 hu p5 p6)
    let p8 := fun hu => cl323 a0 hu
    let p9 := of_not_ne (fun hu => cl142 p8 hu a3)
    let p10 := fun hu => cl282 hu p9
    let p11 := fun hu => cl290 hu a0
    let p12 := fun hu => cl417 hu
    let p13 := of_not_ne (fun hu => cl50 p11 p12 hu)
    let p14 := fun hu => cl280 hu p13
    let p15 := of_not_ne (fun hu => cl42 hu p10 p14)
    let p16 := fun hu => cl203 hu p15
    let p17 := of_not_ne (fun hu => cl14 p16 hu a6)
    let p18 := fun hu => cl210 p17 hu
    let p19 := fun hu => cl298 p13 hu
    let p20 := of_not_ne (fun hu => cl138 hu p18 p19)
    cl383 p7 p20
  have cl500 : col 1 ≠ 0 → col 1 ≠ 1 → col 5 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl6 a0 a1 hu)
    let p1 := fun hu => cl181 p0 hu
    let p2 := of_not_ne (fun hu => cl497 hu p1 a2 a3)
    let p3 := fun hu => cl369 p2 hu
    let p4 := fun hu => cl427 hu
    let p5 := fun hu => cl95 hu p2
    let p6 := fun hu => cl231 a2 hu
    let p7 := fun hu => cl196 p0 hu
    let p8 := fun hu => cl486 hu p5 p6 p7
    let p9 := of_not_ne (fun hu => cl495 hu a2 a3)
    let p10 := fun hu => cl409 hu p9
    let p11 := fun hu => cl226 hu p9
    let p12 := fun hu => cl214 hu a3
    let p13 := fun hu => cl499 hu p8 p1 p10 p11 p6 p12
    let p14 := fun hu => cl228 a2 hu
    let p15 := of_not_ne (fun hu => cl62 p13 p14 hu)
    let p16 := fun hu => cl322 p15 hu
    let p17 := of_not_ne (fun hu => cl82 hu p4 p16)
    let p18 := fun hu => cl356 p17 hu
    let p19 := fun hu => cl25 a2 hu
    let p20 := fun hu => cl450 hu p13 p19
    let p21 := fun hu => cl234 a2 hu
    let p22 := of_not_ne (fun hu => cl126 p20 p21 hu)
    let p23 := fun hu => cl400 p22 hu
    let p24 := fun hu => cl184 p0 hu
    let p25 := of_not_ne (fun hu => cl493 hu a0 p3 p18 p23 p24)
    let p26 := fun hu => cl97 p2 hu
    let p27 := of_not_ne (fun hu => cl494 p2 p18 p23 p26 hu p10 p13 a3)
    let p28 := fun hu => cl71 hu p27
    let p29 := fun hu => cl388 hu p9
    cl446 p25 p28 p29
  have cl501 : col 1 = 0 → col 5 = 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl179 a0 hu
    let p1 := fun hu => cl191 a0 hu
    let p2 := fun hu => cl412 hu a2
    let p3 := of_not_ne (fun hu => cl154 p1 hu p2)
    let p4 := fun hu => cl345 hu p3
    let p5 := fun hu => cl194 a0 hu
    let p6 := fun hu => cl484 hu a2
    let p7 := of_not_ne (fun hu => cl162 p5 hu p6)
    let p8 := fun hu => cl375 hu p7
    let p9 := of_not_ne (fun hu => cl497 p8 hu a1 a2)
    let p10 := fun hu => cl202 p9 hu
    let p11 := fun hu => cl436 hu p0 p4 p10
    let p12 := of_not_ne (fun hu => cl495 hu a1 a2)
    let p13 := fun hu => cl226 hu p12
    let p14 := fun hu => cl214 hu a2
    let p15 := of_not_ne (fun hu => cl439 hu p11 p4 p13 p14)
    let p16 := fun hu => cl296 hu p15
    let p17 := fun hu => cl417 hu
    let p18 := of_not_ne (fun hu => cl50 p16 p17 hu)
    let p19 := fun hu => cl409 hu p12
    let p20 := fun hu => cl381 hu p7
    let p21 := of_not_ne (fun hu => cl102 hu p20 p10)
    let p22 := fun hu => cl231 a1 hu
    let p23 := of_not_ne (fun hu => cl486 p21 hu p22 p6)
    let p24 := fun hu => cl371 p23 hu
    let p25 := fun hu => cl25 a1 hu
    let p26 := fun hu => cl440 hu p24 p25
    let p27 := fun hu => cl139 p15 hu
    cl464 p18 p19 p26 p27 p14
  have cl502 : col 15 ≠ 0 → col 7 ≠ 2 → col 24 ≠ 0 → col 30 ≠ 1 → col 11 ≠ 1 → col 1 ≠ 0 → col 35 ≠ 2 → col 27 ≠ 2 → col 31 ≠ 1 → col 5 ≠ 2 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl450 hu a0 a9
    let p1 := of_not_ne (fun hu => cl126 p0 a8 hu)
    let p2 := fun hu => cl373 hu p1
    let p3 := fun hu => cl447 hu a0 a2 a3 a4 a6 a7 a9 p2
    let p4 := fun hu => cl400 p1 hu
    let p5 := of_not_ne (fun hu => cl489 hu a1 a2 a5 a3 p3 p4)
    cl492 p5 a1 a5 a3 p4 a10
  have cl503 : col 5 = 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl501 hu a0 a1
    let p1 := of_not_ne (fun hu => cl500 p0 hu a0 a1)
    let p2 := fun hu => cl183 p1 hu
    let p3 := fun hu => cl244 hu a1
    let p4 := of_not_ne (fun hu => cl26 hu p2 p3)
    let p5 := fun hu => cl239 p4 hu
    let p6 := of_not_ne (fun hu => cl495 hu a0 a1)
    let p7 := fun hu => cl388 hu p6
    let p8 := fun hu => cl277 hu a1
    let p9 := fun hu => cl448 hu p5 p7 p8
    let p10 := fun hu => cl189 p1 hu
    let p11 := fun hu => cl186 p1 hu
    let p12 := fun hu => cl409 hu p6
    let p13 := fun hu => cl234 a0 hu
    let p14 := fun hu => cl25 a0 hu
    let p15 := of_not_ne (fun hu => cl502 hu p9 p5 p10 p11 p0 p12 p7 p13 p14 p3)
    let p16 := fun hu => cl195 p1 hu
    let p17 := fun hu => cl484 hu a1
    let p18 := of_not_ne (fun hu => cl162 hu p16 p17)
    let p19 := fun hu => cl380 hu p18
    let p20 := fun hu => cl226 hu p6
    let p21 := fun hu => cl231 a0 hu
    let p22 := fun hu => cl214 hu a1
    let p23 := of_not_ne (fun hu => cl499 p15 p19 hu p12 p20 p21 p22)
    let p24 := fun hu => cl180 p1 hu
    let p25 := fun hu => cl192 p1 hu
    let p26 := fun hu => cl412 hu a1
    let p27 := of_not_ne (fun hu => cl154 hu p25 p26)
    let p28 := fun hu => cl344 hu p27
    let p29 := of_not_ne (fun hu => cl442 p15 p24 p28 p12 hu p22)
    cl202 p23 p29
  have cl504 : col 35 = 1 → col 15 = 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl282 hu a0
    let p1 := fun hu => cl290 hu a1
    let p2 := fun hu => cl417 hu
    let p3 := of_not_ne (fun hu => cl50 p1 p2 hu)
    let p4 := fun hu => cl280 hu p3
    let p5 := of_not_ne (fun hu => cl42 hu p0 p4)
    let p6 := fun hu => cl266 hu p5
    let p7 := fun hu => cl277 hu a2
    let p8 := of_not_ne (fun hu => cl38 p6 hu p7)
    let p9 := fun hu => cl227 hu a1
    let p10 := fun hu => cl503 hu a2
    let p11 := of_not_ne (fun hu => cl22 p9 p10 hu)
    let p12 := fun hu => cl238 p11 hu
    let p13 := of_not_ne (fun hu => cl487 p8 hu a1 p12 a2)
    let p14 := fun hu => cl362 hu p13
    let p15 := fun hu => cl232 p11 hu
    let p16 := of_not_ne (fun hu => cl86 p14 hu p15)
    let p17 := fun hu => cl339 hu a0
    let p18 := fun hu => cl203 hu p5
    let p19 := fun hu => cl214 hu a2
    let p20 := of_not_ne (fun hu => cl14 p18 hu p19)
    let p21 := fun hu => cl210 p20 hu
    let p22 := fun hu => cl298 p3 hu
    let p23 := of_not_ne (fun hu => cl138 hu p21 p22)
    let p24 := fun hu => cl263 hu p23
    let p25 := fun hu => cl435 hu
    let p26 := of_not_ne (fun hu => cl34 p24 p25 hu)
    let p27 := fun hu => cl262 p26 hu
    let p28 := fun hu => cl463 a1 hu p17 p27 p12
    let p29 := fun hu => cl408 a0 hu
    let p30 := of_not_ne (fun hu => cl158 hu p29 p12)
    let p31 := fun hu => cl224 hu p30
    let p32 := fun hu => cl104 p13 hu
    cl481 p16 p28 p31 p32
  have cl505 : col 18 = 1 → col 1 ≠ 1 → col 2 ≠ 0 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl345 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu p0 a3)
    let p2 := fun hu => cl191 hu p1
    let p3 := fun hu => cl198 hu a0
    let p4 := of_not_ne (fun hu => cl10 a2 p3 hu)
    let p5 := fun hu => cl181 hu p4
    cl6 p2 a1 p5
  have cl506 : col 4 ≠ 2 → col 25 = 0 → col 4 ≠ 1 → col 15 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl18 hu a2 a0)
    let p1 := fun hu => cl224 p0 hu
    let p2 := fun hu => cl227 hu a3
    let p3 := fun hu => cl503 hu a4
    let p4 := of_not_ne (fun hu => cl22 p2 p3 hu)
    let p5 := fun hu => cl238 p4 hu
    let p6 := of_not_ne (fun hu => cl158 p1 hu p5)
    let p7 := fun hu => cl387 hu p6
    let p8 := fun hu => cl215 p0 hu
    let p9 := fun hu => cl435 hu
    let p10 := of_not_ne (fun hu => cl34 p8 p9 hu)
    let p11 := fun hu => cl262 p10 hu
    let p12 := of_not_ne (fun hu => cl110 hu p7 p11)
    let p13 := fun hu => cl335 hu p12
    let p14 := fun hu => cl323 a3 hu
    let p15 := fun hu => cl504 hu a3 a4
    let p16 := of_not_ne (fun hu => cl142 p14 p15 hu)
    let p17 := fun hu => cl340 hu p16
    let p18 := of_not_ne (fun hu => cl70 p13 hu p17)
    let p19 := fun hu => cl270 hu p18
    let p20 := fun hu => cl277 hu a4
    let p21 := of_not_ne (fun hu => cl38 hu p19 p20)
    let p22 := fun hu => cl221 p0 hu
    let p23 := fun hu => cl380 a1 hu
    let p24 := fun hu => cl484 hu a4
    let p25 := of_not_ne (fun hu => cl162 p23 hu p24)
    let p26 := fun hu => cl195 hu p25
    let p27 := fun hu => cl200 hu a1
    let p28 := fun hu => cl412 hu a4
    let p29 := fun hu => cl505 hu p26 p27 p28
    let p30 := fun hu => cl214 hu a4
    let p31 := of_not_ne (fun hu => cl439 hu p22 p29 a0 p30)
    let p32 := fun hu => cl209 hu p31
    let p33 := of_not_ne (fun hu => cl14 p32 hu p30)
    let p34 := fun hu => cl204 p33 hu
    let p35 := fun hu => cl290 hu a3
    let p36 := fun hu => cl417 hu
    let p37 := of_not_ne (fun hu => cl50 p35 p36 hu)
    let p38 := fun hu => cl280 hu p37
    let p39 := of_not_ne (fun hu => cl42 hu p34 p38)
    cl266 p21 p39
  have cl507 : col 25 = 0 → col 21 = 1 → col 15 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl219 hu a1
    let p2 := of_not_ne (fun hu => cl506 hu a0 p1 a2 a3)
    let p3 := fun hu => cl217 p2 hu
    let p4 := of_not_ne (fun hu => cl34 hu p0 p3)
    let p5 := fun hu => cl263 p4 hu
    let p6 := fun hu => cl20 hu p2
    let p7 := fun hu => cl104 a0 hu
    let p8 := of_not_ne (fun hu => cl481 a1 hu p6 p7)
    let p9 := fun hu => cl384 p8 hu
    let p10 := fun hu => cl290 hu a2
    let p11 := fun hu => cl417 hu
    let p12 := of_not_ne (fun hu => cl50 p10 p11 hu)
    let p13 := fun hu => cl298 p12 hu
    cl138 p5 p9 p13
  have cl508 : col 21 = 1 → col 15 = 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl507 hu a0 a1 a2
    let p1 := fun hu => cl227 hu a1
    let p2 := fun hu => cl231 hu a0
    let p3 := of_not_ne (fun hu => cl22 p1 p2 hu)
    let p4 := fun hu => cl238 p3 hu
    let p5 := fun hu => cl487 hu p0 a1 p4 a2
    let p6 := fun hu => cl277 hu a2
    let p7 := of_not_ne (fun hu => cl38 hu p5 p6)
    let p8 := fun hu => cl323 a1 hu
    let p9 := fun hu => cl504 hu a1 a2
    let p10 := of_not_ne (fun hu => cl142 p8 p9 hu)
    let p11 := fun hu => cl340 hu p10
    let p12 := fun hu => cl320 a1 hu
    let p13 := fun hu => cl427 hu
    let p14 := of_not_ne (fun hu => cl82 p12 p13 hu)
    let p15 := fun hu => cl358 p14 hu
    let p16 := fun hu => cl435 hu
    let p17 := fun hu => cl266 p7 hu
    let p18 := fun hu => cl290 hu a1
    let p19 := fun hu => cl417 hu
    let p20 := of_not_ne (fun hu => cl50 p18 p19 hu)
    let p21 := fun hu => cl280 hu p20
    let p22 := of_not_ne (fun hu => cl42 p17 hu p21)
    let p23 := fun hu => cl204 hu p22
    let p24 := fun hu => cl214 hu a2
    let p25 := of_not_ne (fun hu => cl14 hu p23 p24)
    let p26 := fun hu => cl209 p25 hu
    let p27 := fun hu => cl298 p20 hu
    let p28 := of_not_ne (fun hu => cl138 p26 hu p27)
    let p29 := fun hu => cl384 hu p28
    let p30 := fun hu => cl363 a0 hu
    let p31 := of_not_ne (fun hu => cl102 p0 p30 hu)
    let p32 := fun hu => cl379 p31 hu
    let p33 := of_not_ne (fun hu => cl106 hu p29 p32)
    let p34 := fun hu => cl221 hu p33
    let p35 := fun hu => cl219 hu a0
    let p36 := of_not_ne (fun hu => cl18 p34 p35 hu)
    let p37 := fun hu => cl217 p36 hu
    let p38 := of_not_ne (fun hu => cl34 hu p16 p37)
    let p39 := fun hu => cl260 p38 hu
    let p40 := fun hu => cl244 hu a2
    let p41 := fun hu => cl485 p7 p11 p15 hu p39 p40
    let p42 := fun hu => cl235 p3 hu
    let p43 := of_not_ne (fun hu => cl126 p41 hu p42)
    let p44 := fun hu => cl399 p43 hu
    let p45 := fun hu => cl418 hu
    let p46 := fun hu => cl269 p7 hu
    let p47 := of_not_ne (fun hu => cl70 p46 hu p11)
    let p48 := fun hu => cl336 p47 hu
    let p49 := of_not_ne (fun hu => cl110 p39 p48 hu)
    let p50 := fun hu => cl304 hu p49
    let p51 := of_not_ne (fun hu => cl54 hu p45 p50)
    let p52 := fun hu => cl305 p51 hu
    let p53 := of_not_ne (fun hu => cl134 p52 hu p15)
    let p54 := fun hu => cl405 p53 hu
    let p55 := fun hu => cl245 hu p51
    let p56 := fun hu => cl249 hu p47
    let p57 := of_not_ne (fun hu => cl30 p55 p56 hu)
    let p58 := fun hu => cl256 p57 hu
    let p59 := of_not_ne (fun hu => cl150 hu p54 p58)
    let p60 := fun hu => cl176 hu p59
    let p61 := fun hu => cl272 p7 hu
    let p62 := fun hu => cl253 p57 hu
    let p63 := of_not_ne (fun hu => cl98 p61 hu p62)
    let p64 := fun hu => cl240 hu p63
    let p65 := of_not_ne (fun hu => cl26 hu p64 p40)
    let p66 := fun hu => cl182 hu p65
    let p67 := fun hu => cl287 hu p59
    let p68 := fun hu => cl285 hu p63
    let p69 := of_not_ne (fun hu => cl46 p67 p68 hu)
    let p70 := fun hu => cl187 hu p69
    let p71 := of_not_ne (fun hu => cl6 p66 hu p70)
    let p72 := fun hu => cl171 hu p71
    let p73 := of_not_ne (fun hu => cl2 p60 p72 hu)
    let p74 := fun hu => cl175 p73 hu
    let p75 := of_not_ne (fun hu => cl130 hu p44 p74)
    let p76 := fun hu => cl395 hu p75
    let p77 := fun hu => cl189 p71 hu
    let p78 := fun hu => cl195 p71 hu
    let p79 := fun hu => cl484 hu a2
    let p80 := of_not_ne (fun hu => cl162 hu p78 p79)
    let p81 := fun hu => cl374 hu p80
    let p82 := fun hu => cl360 a0 hu
    let p83 := of_not_ne (fun hu => cl94 p81 p82 hu)
    let p84 := fun hu => cl370 p83 hu
    cl122 p76 p77 p84
  have cl509 : col 27 ≠ 0 → col 15 = 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl508 hu a1 a2
    let p1 := fun hu => cl227 hu a1
    let p2 := fun hu => cl503 hu a2
    let p3 := of_not_ne (fun hu => cl22 p1 p2 hu)
    let p4 := fun hu => cl232 p3 hu
    let p5 := of_not_ne (fun hu => cl86 hu p0 p4)
    let p6 := fun hu => cl362 p5 hu
    let p7 := fun hu => cl238 p3 hu
    let p8 := fun hu => cl487 hu p6 a1 p7 a2
    let p9 := fun hu => cl277 hu a2
    let p10 := of_not_ne (fun hu => cl38 hu p8 p9)
    let p11 := fun hu => cl272 p10 hu
    let p12 := fun hu => cl418 hu
    let p13 := fun hu => cl269 p10 hu
    let p14 := fun hu => cl323 a1 hu
    let p15 := fun hu => cl504 hu a1 a2
    let p16 := of_not_ne (fun hu => cl142 p14 p15 hu)
    let p17 := fun hu => cl340 hu p16
    let p18 := of_not_ne (fun hu => cl70 p13 hu p17)
    let p19 := fun hu => cl336 p18 hu
    let p20 := of_not_ne (fun hu => cl110 a0 p19 hu)
    let p21 := fun hu => cl304 hu p20
    let p22 := of_not_ne (fun hu => cl54 hu p12 p21)
    let p23 := fun hu => cl245 hu p22
    let p24 := fun hu => cl249 hu p18
    let p25 := of_not_ne (fun hu => cl30 p23 p24 hu)
    let p26 := fun hu => cl253 p25 hu
    let p27 := of_not_ne (fun hu => cl98 p11 hu p26)
    let p28 := fun hu => cl240 hu p27
    let p29 := fun hu => cl244 hu a2
    let p30 := of_not_ne (fun hu => cl26 hu p28 p29)
    let p31 := fun hu => cl182 hu p30
    let p32 := fun hu => cl305 p22 hu
    let p33 := fun hu => cl320 a1 hu
    let p34 := fun hu => cl427 hu
    let p35 := of_not_ne (fun hu => cl82 p33 p34 hu)
    let p36 := fun hu => cl358 p35 hu
    let p37 := of_not_ne (fun hu => cl134 p32 hu p36)
    let p38 := fun hu => cl405 p37 hu
    let p39 := fun hu => cl256 p25 hu
    let p40 := of_not_ne (fun hu => cl150 hu p38 p39)
    let p41 := fun hu => cl287 hu p40
    let p42 := fun hu => cl285 hu p27
    let p43 := of_not_ne (fun hu => cl46 p41 p42 hu)
    let p44 := fun hu => cl187 hu p43
    let p45 := of_not_ne (fun hu => cl6 p31 hu p44)
    let p46 := fun hu => cl189 p45 hu
    let p47 := fun hu => cl485 p10 p17 p36 hu a0 p29
    let p48 := fun hu => cl218 hu p5
    let p49 := of_not_ne (fun hu => cl483 p2 p0 p47 p48 p7 hu)
    let p50 := fun hu => cl370 p49 hu
    let p51 := of_not_ne (fun hu => cl122 hu p46 p50)
    let p52 := fun hu => cl395 p51 hu
    let p53 := fun hu => cl235 p3 hu
    let p54 := of_not_ne (fun hu => cl126 p47 hu p53)
    let p55 := fun hu => cl399 p54 hu
    let p56 := fun hu => cl176 hu p40
    let p57 := fun hu => cl171 hu p45
    let p58 := of_not_ne (fun hu => cl2 p56 p57 hu)
    let p59 := fun hu => cl175 p58 hu
    cl130 p52 p55 p59
  have cl510 : col 15 = 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl509 hu a0 a1)
    let p1 := fun hu => cl386 p0 hu
    let p2 := fun hu => cl227 hu a0
    let p3 := fun hu => cl503 hu a1
    let p4 := of_not_ne (fun hu => cl22 p2 p3 hu)
    let p5 := fun hu => cl238 p4 hu
    let p6 := of_not_ne (fun hu => cl158 p1 hu p5)
    let p7 := fun hu => cl508 hu a0 a1
    let p8 := fun hu => cl232 p4 hu
    let p9 := of_not_ne (fun hu => cl86 hu p7 p8)
    let p10 := fun hu => cl218 hu p9
    let p11 := fun hu => cl112 p0 hu
    cl453 p6 p10 p11
  have cl511 : col 10 = 0 → col 25 ≠ 0 → col 4 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl203 hu a0
    let p1 := fun hu => cl214 hu a3
    let p2 := of_not_ne (fun hu => cl14 p0 hu p1)
    let p3 := fun hu => cl210 p2 hu
    let p4 := fun hu => cl278 a0 hu
    let p5 := fun hu => cl417 hu
    let p6 := of_not_ne (fun hu => cl50 p4 p5 hu)
    let p7 := fun hu => cl298 p6 hu
    let p8 := of_not_ne (fun hu => cl138 hu p3 p7)
    let p9 := fun hu => cl383 hu p8
    let p10 := fun hu => cl263 hu p8
    let p11 := fun hu => cl435 hu
    let p12 := of_not_ne (fun hu => cl34 p10 p11 hu)
    let p13 := fun hu => cl217 hu p12
    let p14 := of_not_ne (fun hu => cl18 a2 hu p13)
    let p15 := fun hu => cl222 p14 hu
    let p16 := of_not_ne (fun hu => cl106 p9 p15 hu)
    let p17 := fun hu => cl379 hu p16
    let p18 := of_not_ne (fun hu => cl102 a1 hu p17)
    let p19 := fun hu => cl381 p18 hu
    let p20 := fun hu => cl484 hu a3
    let p21 := of_not_ne (fun hu => cl162 hu p19 p20)
    let p22 := fun hu => cl194 hu p21
    let p23 := fun hu => cl207 p2 hu
    let p24 := fun hu => cl343 hu p16
    let p25 := of_not_ne (fun hu => cl74 hu p23 p24)
    let p26 := fun hu => cl344 p25 hu
    let p27 := fun hu => cl412 hu a3
    let p28 := of_not_ne (fun hu => cl154 p26 hu p27)
    let p29 := fun hu => cl192 hu p28
    let p30 := fun hu => cl197 hu p25
    let p31 := fun hu => cl201 hu p18
    let p32 := of_not_ne (fun hu => cl10 p30 p31 hu)
    let p33 := fun hu => cl181 hu p32
    cl6 p22 p29 p33
  have cl512 : col 27 ≠ 2 → col 10 ≠ 0 → col 35 ≠ 1 → col 39 ≠ 2 → col 4 ≠ 0 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl453 hu a4 a0
    let p1 := of_not_ne (fun hu => cl158 hu p0 a3)
    let p2 := fun hu => cl386 hu p1
    let p3 := of_not_ne (fun hu => cl110 p2 hu a0)
    let p4 := fun hu => cl336 hu p3
    let p5 := fun hu => cl407 hu p1
    let p6 := of_not_ne (fun hu => cl142 p5 a2 hu)
    let p7 := fun hu => cl340 hu p6
    let p8 := of_not_ne (fun hu => cl70 hu p4 p7)
    let p9 := fun hu => cl269 hu p8
    let p10 := fun hu => cl283 hu p6
    let p11 := of_not_ne (fun hu => cl42 a1 hu p10)
    let p12 := fun hu => cl267 hu p11
    cl38 p9 p12 a5
  have cl513 : col 1 = 2 → col 11 ≠ 1 → col 37 ≠ 2 → col 33 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl187 a0 hu
    let p1 := of_not_ne (fun hu => cl46 hu a1 p0)
    let p2 := fun hu => cl287 p1 hu
    let p3 := of_not_ne (fun hu => cl150 p2 hu a2)
    let p4 := fun hu => cl177 hu p3
    let p5 := fun hu => cl172 hu a0
    let p6 := of_not_ne (fun hu => cl2 hu p4 p5)
    let p7 := fun hu => cl173 p6 hu
    let p8 := fun hu => cl479 hu p4 a2 a3
    let p9 := of_not_ne (fun hu => cl126 p8 hu a4)
    let p10 := fun hu => cl399 p9 hu
    let p11 := fun hu => cl405 hu p3
    let p12 := of_not_ne (fun hu => cl134 a3 p11 hu)
    let p13 := fun hu => cl403 hu p12
    cl130 p7 p10 p13
  have cl514 : col 9 = 0 → col 39 ≠ 2 → col 4 ≠ 0 → col 21 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl272 a0 hu
    let p1 := fun hu => cl418 hu
    let p2 := fun hu => cl266 a0 hu
    let p3 := fun hu => cl510 hu a4
    let p4 := fun hu => cl503 hu a4
    let p5 := fun hu => cl480 hu p4 a2 a1
    let p6 := of_not_ne (fun hu => cl86 hu a3 p5)
    let p7 := fun hu => cl230 hu p6
    let p8 := of_not_ne (fun hu => cl22 p7 p4 hu)
    let p9 := fun hu => cl229 p8 hu
    let p10 := of_not_ne (fun hu => cl62 p3 hu p9)
    let p11 := fun hu => cl324 p10 hu
    let p12 := fun hu => cl40 a0 hu
    let p13 := of_not_ne (fun hu => cl512 hu p2 p11 a1 a2 p12)
    let p14 := fun hu => cl304 hu p13
    let p15 := of_not_ne (fun hu => cl54 hu p1 p14)
    let p16 := fun hu => cl245 hu p15
    let p17 := fun hu => cl269 a0 hu
    let p18 := fun hu => cl337 hu p13
    let p19 := of_not_ne (fun hu => cl70 p17 hu p18)
    let p20 := fun hu => cl249 hu p19
    let p21 := of_not_ne (fun hu => cl30 p16 p20 hu)
    let p22 := fun hu => cl253 p21 hu
    let p23 := of_not_ne (fun hu => cl98 p0 hu p22)
    let p24 := fun hu => cl240 hu p23
    let p25 := fun hu => cl244 hu a4
    let p26 := of_not_ne (fun hu => cl26 hu p24 p25)
    let p27 := fun hu => cl182 hu p26
    let p28 := fun hu => cl285 hu p23
    let p29 := fun hu => cl256 p21 hu
    let p30 := fun hu => cl305 p15 hu
    let p31 := fun hu => cl235 p8 hu
    let p32 := fun hu => cl513 hu p28 p29 p30 p31
    let p33 := of_not_ne (fun hu => cl6 p27 hu p32)
    let p34 := fun hu => cl171 hu p33
    let p35 := fun hu => cl189 p33 hu
    let p36 := fun hu => cl479 hu p34 p29 p30
    let p37 := of_not_ne (fun hu => cl483 p4 a3 p36 a2 a1 hu)
    let p38 := fun hu => cl370 p37 hu
    let p39 := of_not_ne (fun hu => cl122 hu p35 p38)
    let p40 := fun hu => cl395 p39 hu
    let p41 := of_not_ne (fun hu => cl126 p36 hu p31)
    let p42 := fun hu => cl399 p41 hu
    let p43 := of_not_ne (fun hu => cl130 p40 p42 hu)
    let p44 := fun hu => cl175 hu p43
    let p45 := of_not_ne (fun hu => cl2 hu p34 p44)
    let p46 := fun hu => cl176 p45 hu
    let p47 := fun hu => cl403 p43 hu
    let p48 := of_not_ne (fun hu => cl134 p30 hu p47)
    let p49 := fun hu => cl405 p48 hu
    cl150 p46 p49 p29
  have cl515 : col 39 ≠ 2 → col 4 ≠ 0 → col 21 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl510 hu a3
    let p1 := fun hu => cl503 hu a3
    let p2 := fun hu => cl480 hu p1 a1 a0
    let p3 := of_not_ne (fun hu => cl86 hu a2 p2)
    let p4 := fun hu => cl230 hu p3
    let p5 := of_not_ne (fun hu => cl22 p4 p1 hu)
    let p6 := fun hu => cl229 p5 hu
    let p7 := of_not_ne (fun hu => cl62 p0 hu p6)
    let p8 := fun hu => cl324 p7 hu
    let p9 := fun hu => cl362 p3 hu
    let p10 := fun hu => cl511 hu p9 a1 a3
    let p11 := fun hu => cl514 hu a0 a1 a2 a3
    let p12 := fun hu => cl277 hu a3
    let p13 := of_not_ne (fun hu => cl38 p11 hu p12)
    let p14 := fun hu => cl267 p13 hu
    let p15 := of_not_ne (fun hu => cl42 p10 p14 hu)
    let p16 := fun hu => cl283 p15 hu
    let p17 := of_not_ne (fun hu => cl142 hu p8 p16)
    let p18 := fun hu => cl338 hu p17
    let p19 := fun hu => cl270 p13 hu
    let p20 := of_not_ne (fun hu => cl512 hu p10 p8 a0 a1 p12)
    let p21 := fun hu => cl337 hu p20
    cl70 p18 p19 p21
  have cl516 : col 23 = 1 → col 33 ≠ 0 → col 17 ≠ 1 → col 23 ≠ 2 → col 31 ≠ 0 → col 35 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl372 a0 hu
    let p1 := of_not_ne (fun hu => cl126 a4 p0 hu)
    let p2 := fun hu => cl400 p1 hu
    let p3 := fun hu => cl510 hu a6
    cl494 a0 a1 p2 a3 a2 a5 p3 a6
  have cl518 : col 34 = 0 → col 35 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl296 hu a0
    let p1 := fun hu => cl417 hu
    let p2 := of_not_ne (fun hu => cl50 p0 p1 hu)
    let p3 := fun hu => cl510 hu a2
    let p4 := fun hu => cl139 a0 hu
    let p5 := fun hu => cl214 hu a2
    cl464 p2 a1 p3 p4 p5
  have cl519 : col 40 = 1 → col 18 = 1 → col 25 ≠ 2 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl195 hu a0
    let p1 := of_not_ne (fun hu => cl505 a1 p0 hu a3)
    let p2 := fun hu => cl381 hu a0
    let p3 := of_not_ne (fun hu => cl102 hu p2 a2)
    cl200 p1 p3
  have cl520 : col 23 = 1 → col 17 ≠ 1 → col 23 ≠ 2 → col 31 ≠ 0 → col 35 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl516 a0 hu a1 a2 a3 a4 a5)
    let p1 := fun hu => cl356 hu p0
    let p2 := fun hu => cl427 hu
    let p3 := fun hu => cl372 a0 hu
    let p4 := of_not_ne (fun hu => cl126 a3 p3 hu)
    let p5 := fun hu => cl355 hu p4
    cl82 p1 p2 p5
  have cl521 : col 40 = 1 → col 34 ≠ 0 → col 25 ≠ 2 → col 4 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl381 hu a0
    let p1 := of_not_ne (fun hu => cl102 hu p0 a2)
    let p2 := fun hu => cl377 p1 hu
    let p3 := fun hu => cl412 hu a4
    let p4 := fun hu => cl519 a0 hu a2 p3
    let p5 := fun hu => cl214 hu a4
    cl439 a1 p2 p4 a3 p5
  have cl522 : col 39 = 2 → col 21 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl503 hu a2
    let p2 := fun hu => cl238 hu a0
    let p3 := of_not_ne (fun hu => cl22 hu p1 p2)
    let p4 := fun hu => cl233 p3 hu
    let p5 := fun hu => cl409 hu a0
    let p6 := fun hu => cl518 hu p5 a2
    let p7 := fun hu => cl230 p3 hu
    let p8 := of_not_ne (fun hu => cl86 p7 a1 hu)
    let p9 := fun hu => cl364 p8 hu
    let p10 := fun hu => cl226 hu a0
    let p11 := fun hu => cl521 hu p6 p9 p10 a2
    let p12 := fun hu => cl452 a0 hu a2
    let p13 := of_not_ne (fun hu => cl162 hu p11 p12)
    let p14 := fun hu => cl374 hu p13
    let p15 := fun hu => cl361 p8 hu
    let p16 := of_not_ne (fun hu => cl94 p14 hu p15)
    let p17 := fun hu => cl372 p16 hu
    let p18 := of_not_ne (fun hu => cl126 p4 p17 hu)
    let p19 := fun hu => cl355 hu p18
    let p20 := of_not_ne (fun hu => cl82 hu p0 p19)
    let p21 := of_not_ne (fun hu => cl520 p16 hu p15 p4 p5 a2)
    let p22 := fun hu => cl71 hu p21
    let p23 := fun hu => cl388 hu a0
    let p24 := fun hu => cl446 hu p22 p23
    let p25 := fun hu => cl194 hu p13
    let p26 := fun hu => cl369 p16 hu
    let p27 := fun hu => cl400 p18 hu
    let p28 := fun hu => cl244 hu a2
    let p29 := of_not_ne (fun hu => cl493 p24 p25 p26 hu p27 p28)
    cl356 p20 p29
  have cl523 : col 40 = 0 → col 7 ≠ 2 → col 31 ≠ 0 → col 23 ≠ 2 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl374 hu a0
    let p2 := of_not_ne (fun hu => cl94 p1 hu a3)
    let p3 := fun hu => cl372 p2 hu
    let p4 := of_not_ne (fun hu => cl126 a2 p3 hu)
    let p5 := fun hu => cl355 hu p4
    let p6 := of_not_ne (fun hu => cl82 hu p0 p5)
    let p7 := fun hu => cl194 hu a0
    let p8 := fun hu => cl369 p2 hu
    let p9 := fun hu => cl400 p4 hu
    let p10 := of_not_ne (fun hu => cl493 a1 p7 p8 hu p9 a4)
    cl356 p6 p10
  have cl524 : col 21 ≠ 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl522 hu a0 a1
    let p1 := of_not_ne (fun hu => cl515 p0 hu a0 a1)
    let p2 := fun hu => cl224 p1 hu
    let p3 := of_not_ne (fun hu => cl158 p2 hu p0)
    let p4 := fun hu => cl387 hu p3
    let p5 := fun hu => cl215 p1 hu
    let p6 := fun hu => cl435 hu
    let p7 := of_not_ne (fun hu => cl34 p5 p6 hu)
    let p8 := fun hu => cl262 p7 hu
    let p9 := of_not_ne (fun hu => cl110 hu p4 p8)
    let p10 := fun hu => cl335 hu p9
    let p11 := fun hu => cl446 hu p10 p8
    let p12 := fun hu => cl510 hu a1
    let p13 := fun hu => cl218 p1 hu
    let p14 := of_not_ne (fun hu => cl86 p13 a0 hu)
    let p15 := fun hu => cl232 hu p14
    let p16 := fun hu => cl450 hu p12 p15
    let p17 := fun hu => cl361 p14 hu
    let p18 := fun hu => cl244 hu a1
    let p19 := fun hu => cl523 hu p11 p16 p17 p18
    let p20 := fun hu => cl484 hu a1
    let p21 := of_not_ne (fun hu => cl162 p19 hu p20)
    let p22 := fun hu => cl364 p14 hu
    let p23 := fun hu => cl20 p1 hu
    let p24 := of_not_ne (fun hu => cl521 p21 hu p22 p23 a1)
    let p25 := fun hu => cl209 hu p24
    let p26 := fun hu => cl214 hu a1
    let p27 := of_not_ne (fun hu => cl14 p25 hu p26)
    let p28 := fun hu => cl204 p27 hu
    let p29 := fun hu => cl296 hu p24
    let p30 := fun hu => cl417 hu
    let p31 := of_not_ne (fun hu => cl50 p29 p30 hu)
    let p32 := fun hu => cl280 hu p31
    let p33 := of_not_ne (fun hu => cl42 hu p28 p32)
    let p34 := fun hu => cl266 hu p33
    let p35 := fun hu => cl139 p24 hu
    let p36 := fun hu => cl221 p1 hu
    let p37 := fun hu => cl412 hu a1
    let p38 := fun hu => cl519 p21 hu p22 p37
    let p39 := of_not_ne (fun hu => cl465 hu p12 p13 p35 p36 p38 p8 p0 p26)
    let p40 := of_not_ne (fun hu => cl467 p39 p12 p16 p35 p28 hu p8 p0 p17)
    let p41 := fun hu => cl270 hu p40
    let p42 := fun hu => cl277 hu a1
    cl38 p34 p41 p42
  have cl525 : col 34 ≠ 0 → col 4 = 0 → col 40 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl221 a1 hu
    let p1 := fun hu => cl20 a1 hu
    let p2 := fun hu => cl214 hu a3
    let p3 := of_not_ne (fun hu => cl439 a0 p0 hu p1 p2)
    let p4 := fun hu => cl412 hu a3
    let p5 := of_not_ne (fun hu => cl519 a2 p3 hu p4)
    let p6 := fun hu => cl438 hu a0 p1
    let p7 := of_not_ne (fun hu => cl106 p0 p6 hu)
    cl379 p5 p7
  have cl526 : col 34 = 0 → col 17 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl209 hu a0
    let p1 := fun hu => cl214 hu a2
    let p2 := of_not_ne (fun hu => cl14 p0 hu p1)
    let p3 := fun hu => cl204 p2 hu
    let p4 := fun hu => cl296 hu a0
    let p5 := fun hu => cl417 hu
    let p6 := of_not_ne (fun hu => cl50 p4 p5 hu)
    let p7 := fun hu => cl280 hu p6
    let p8 := of_not_ne (fun hu => cl42 hu p3 p7)
    let p9 := fun hu => cl266 hu p8
    let p10 := of_not_ne (fun hu => cl518 a0 hu a2)
    let p11 := fun hu => cl340 hu p10
    let p12 := of_not_ne (fun hu => cl70 a1 hu p11)
    let p13 := fun hu => cl270 hu p12
    let p14 := fun hu => cl277 hu a2
    cl38 p9 p13 p14
  have cl527 : col 17 ≠ 0 → col 30 ≠ 0 → col 39 ≠ 0 → col 40 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl526 hu a0 a4
    let p1 := fun hu => cl525 p0 hu a3 a4
    let p2 := of_not_ne (fun hu => cl524 hu a4)
    let p3 := fun hu => cl219 hu p2
    let p4 := of_not_ne (fun hu => cl18 p1 p3 hu)
    let p5 := fun hu => cl226 p4 hu
    let p6 := of_not_ne (fun hu => cl158 a2 hu p5)
    let p7 := of_not_ne (fun hu => cl453 p6 p1 hu)
    let p8 := fun hu => cl337 hu p7
    let p9 := of_not_ne (fun hu => cl70 a0 hu p8)
    let p10 := fun hu => cl270 hu p9
    let p11 := fun hu => cl277 hu a4
    let p12 := of_not_ne (fun hu => cl38 hu p10 p11)
    let p13 := fun hu => cl272 p12 hu
    let p14 := fun hu => cl418 hu
    let p15 := fun hu => cl304 hu p7
    let p16 := of_not_ne (fun hu => cl54 hu p14 p15)
    let p17 := fun hu => cl245 hu p16
    let p18 := fun hu => cl249 hu p9
    let p19 := of_not_ne (fun hu => cl30 p17 p18 hu)
    let p20 := fun hu => cl253 p19 hu
    let p21 := of_not_ne (fun hu => cl98 p13 hu p20)
    let p22 := fun hu => cl240 hu p21
    let p23 := fun hu => cl244 hu a4
    let p24 := of_not_ne (fun hu => cl26 hu p22 p23)
    let p25 := fun hu => cl182 hu p24
    let p26 := fun hu => cl195 hu a3
    let p27 := of_not_ne (fun hu => cl6 p25 p26 hu)
    let p28 := fun hu => cl190 p27 hu
    let p29 := of_not_ne (fun hu => cl122 a1 hu p28)
    let p30 := fun hu => cl396 p29 hu
    let p31 := fun hu => cl285 hu p21
    let p32 := fun hu => cl256 p19 hu
    let p33 := fun hu => cl305 p16 hu
    let p34 := of_not_ne (fun hu => cl513 p27 p31 p32 p33 hu)
    let p35 := fun hu => cl400 p34 hu
    let p36 := of_not_ne (fun hu => cl130 hu p30 p35)
    let p37 := fun hu => cl173 hu p36
    let p38 := fun hu => cl187 p27 hu
    let p39 := of_not_ne (fun hu => cl46 hu p31 p38)
    let p40 := fun hu => cl287 p39 hu
    let p41 := of_not_ne (fun hu => cl150 p40 hu p32)
    let p42 := fun hu => cl177 hu p41
    let p43 := fun hu => cl172 hu p27
    cl2 p37 p42 p43
  have cl528 : col 34 ≠ 0 → col 17 = 0 → col 39 ≠ 0 → col 40 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl269 hu a1
    let p1 := fun hu => cl277 hu a4
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl267 p2 hu
    let p4 := fun hu => cl338 a1 hu
    let p5 := fun hu => cl525 a0 hu a3 a4
    let p6 := of_not_ne (fun hu => cl524 hu a4)
    let p7 := fun hu => cl219 hu p6
    let p8 := of_not_ne (fun hu => cl18 p5 p7 hu)
    let p9 := fun hu => cl226 p8 hu
    let p10 := of_not_ne (fun hu => cl158 a2 hu p9)
    let p11 := fun hu => cl408 hu p10
    let p12 := of_not_ne (fun hu => cl142 p4 p11 hu)
    let p13 := fun hu => cl283 hu p12
    let p14 := of_not_ne (fun hu => cl42 hu p3 p13)
    let p15 := fun hu => cl203 hu p14
    let p16 := fun hu => cl214 hu a4
    let p17 := of_not_ne (fun hu => cl14 p15 hu p16)
    let p18 := fun hu => cl210 p17 hu
    let p19 := fun hu => cl278 p14 hu
    let p20 := fun hu => cl417 hu
    let p21 := of_not_ne (fun hu => cl50 p19 p20 hu)
    let p22 := fun hu => cl298 p21 hu
    cl138 a0 p18 p22
  have cl529 : col 23 ≠ 2 → col 5 ≠ 2 → col 40 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl375 hu a2
    let p1 := of_not_ne (fun hu => cl94 hu p0 a0)
    let p2 := fun hu => cl368 p1 hu
    let p3 := fun hu => cl503 hu a3
    let p4 := of_not_ne (fun hu => cl22 hu p3 a1)
    let p5 := fun hu => cl236 p4 hu
    let p6 := of_not_ne (fun hu => cl527 hu p2 p5 a2 a3)
    let p7 := of_not_ne (fun hu => cl528 hu p6 p5 a2 a3)
    let p8 := of_not_ne (fun hu => cl518 p7 hu a3)
    let p9 := fun hu => cl510 hu a3
    let p10 := fun hu => cl233 p4 hu
    let p11 := fun hu => cl139 p7 hu
    let p12 := fun hu => cl209 hu p7
    let p13 := fun hu => cl214 hu a3
    let p14 := of_not_ne (fun hu => cl14 p12 hu p13)
    let p15 := fun hu => cl204 p14 hu
    let p16 := fun hu => cl71 p6 hu
    let p17 := fun hu => cl263 hu p7
    let p18 := fun hu => cl435 hu
    let p19 := of_not_ne (fun hu => cl34 p17 p18 hu)
    let p20 := fun hu => cl262 p19 hu
    let p21 := fun hu => cl409 p8 hu
    cl467 p8 p9 p10 p11 p15 p16 p20 p21 a0
  have cl530 : col 34 = 0 → col 39 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl526 a0 hu a2)
    let p1 := fun hu => cl335 p0 hu
    let p2 := fun hu => cl263 hu a0
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl34 p2 p3 hu)
    let p5 := fun hu => cl262 p4 hu
    let p6 := of_not_ne (fun hu => cl110 p1 hu p5)
    let p7 := of_not_ne (fun hu => cl518 a0 hu a2)
    let p8 := fun hu => cl409 p7 hu
    let p9 := of_not_ne (fun hu => cl158 a1 hu p8)
    cl387 p6 p9
  have cl531 : col 5 ≠ 2 → col 40 = 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl503 hu a2
    let p1 := of_not_ne (fun hu => cl22 hu p0 a0)
    let p2 := fun hu => cl236 p1 hu
    let p3 := fun hu => cl530 hu p2 a2
    let p4 := fun hu => cl528 p3 hu p2 a1 a2
    let p5 := of_not_ne (fun hu => cl527 p4 hu p2 a1 a2)
    let p6 := fun hu => cl188 hu p5
    let p7 := fun hu => cl195 hu a1
    let p8 := of_not_ne (fun hu => cl6 p6 p7 hu)
    let p9 := fun hu => cl418 hu
    let p10 := fun hu => cl525 p3 hu a1 a2
    let p11 := of_not_ne (fun hu => cl524 hu a2)
    let p12 := fun hu => cl219 hu p11
    let p13 := of_not_ne (fun hu => cl18 p10 p12 hu)
    let p14 := fun hu => cl226 p13 hu
    let p15 := of_not_ne (fun hu => cl158 p2 hu p14)
    let p16 := of_not_ne (fun hu => cl453 p15 p10 hu)
    let p17 := fun hu => cl304 hu p16
    let p18 := of_not_ne (fun hu => cl54 hu p9 p17)
    let p19 := fun hu => cl245 hu p18
    let p20 := fun hu => cl337 hu p16
    let p21 := of_not_ne (fun hu => cl70 p4 hu p20)
    let p22 := fun hu => cl249 hu p21
    let p23 := of_not_ne (fun hu => cl30 p19 p22 hu)
    let p24 := fun hu => cl256 p23 hu
    let p25 := fun hu => cl305 p18 hu
    let p26 := of_not_ne (fun hu => cl529 hu a0 a1 a2)
    let p27 := fun hu => cl373 p26 hu
    let p28 := of_not_ne (fun hu => cl513 p8 hu p24 p25 p27)
    let p29 := fun hu => cl270 hu p21
    let p30 := fun hu => cl277 hu a2
    let p31 := of_not_ne (fun hu => cl38 hu p29 p30)
    let p32 := fun hu => cl272 p31 hu
    let p33 := fun hu => cl253 p23 hu
    let p34 := of_not_ne (fun hu => cl98 p32 hu p33)
    cl285 p28 p34
  have cl532 : col 39 ≠ 0 → col 17 ≠ 0 → col 4 ≠ 0 → col 40 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl527 a1 hu a0 a3 a4)
    let p1 := fun hu => cl188 hu p0
    let p2 := fun hu => cl195 hu a3
    let p3 := of_not_ne (fun hu => cl6 p1 p2 hu)
    let p4 := fun hu => cl418 hu
    let p5 := of_not_ne (fun hu => cl531 hu a3 a4)
    let p6 := fun hu => cl238 p5 hu
    let p7 := of_not_ne (fun hu => cl158 a0 hu p6)
    let p8 := of_not_ne (fun hu => cl453 p7 a2 hu)
    let p9 := fun hu => cl304 hu p8
    let p10 := of_not_ne (fun hu => cl54 hu p4 p9)
    let p11 := fun hu => cl245 hu p10
    let p12 := fun hu => cl337 hu p8
    let p13 := of_not_ne (fun hu => cl70 a1 hu p12)
    let p14 := fun hu => cl249 hu p13
    let p15 := of_not_ne (fun hu => cl30 p11 p14 hu)
    let p16 := fun hu => cl256 p15 hu
    let p17 := fun hu => cl305 p10 hu
    let p18 := fun hu => cl235 p5 hu
    let p19 := of_not_ne (fun hu => cl513 p3 hu p16 p17 p18)
    let p20 := fun hu => cl270 hu p13
    let p21 := fun hu => cl277 hu a4
    let p22 := of_not_ne (fun hu => cl38 hu p20 p21)
    let p23 := fun hu => cl272 p22 hu
    let p24 := fun hu => cl253 p15 hu
    let p25 := of_not_ne (fun hu => cl98 p23 hu p24)
    cl285 p19 p25
  have cl533 : col 17 = 1 → col 27 ≠ 0 → col 40 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl195 hu a2
    let p1 := fun hu => cl270 hu a0
    let p2 := fun hu => cl277 hu a3
    let p3 := of_not_ne (fun hu => cl38 hu p1 p2)
    let p4 := fun hu => cl272 p3 hu
    let p5 := fun hu => cl418 hu
    let p6 := fun hu => cl336 a0 hu
    let p7 := of_not_ne (fun hu => cl110 a1 p6 hu)
    let p8 := fun hu => cl304 hu p7
    let p9 := of_not_ne (fun hu => cl54 hu p5 p8)
    let p10 := fun hu => cl245 hu p9
    let p11 := fun hu => cl249 hu a0
    let p12 := of_not_ne (fun hu => cl30 p10 p11 hu)
    let p13 := fun hu => cl253 p12 hu
    let p14 := of_not_ne (fun hu => cl98 p4 hu p13)
    let p15 := fun hu => cl285 hu p14
    let p16 := fun hu => cl256 p12 hu
    let p17 := fun hu => cl305 p9 hu
    let p18 := of_not_ne (fun hu => cl531 hu a2 a3)
    let p19 := fun hu => cl235 p18 hu
    let p20 := fun hu => cl513 hu p15 p16 p17 p19
    let p21 := of_not_ne (fun hu => cl6 hu p0 p20)
    let p22 := fun hu => cl240 hu p14
    let p23 := fun hu => cl244 hu a3
    let p24 := of_not_ne (fun hu => cl26 hu p22 p23)
    cl182 p21 p24
  have cl534 : col 17 ≠ 0 → col 4 ≠ 0 → col 40 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl532 hu a0 a1 a2 a3)
    let p1 := fun hu => cl407 hu p0
    let p2 := fun hu => cl510 hu a3
    let p3 := of_not_ne (fun hu => cl531 hu a2 a3)
    let p4 := fun hu => cl229 p3 hu
    let p5 := of_not_ne (fun hu => cl62 p2 hu p4)
    let p6 := fun hu => cl324 p5 hu
    let p7 := fun hu => cl386 hu p0
    let p8 := fun hu => cl533 hu p7 a2 a3
    let p9 := of_not_ne (fun hu => cl70 a0 p8 hu)
    let p10 := fun hu => cl340 p9 hu
    cl142 p1 p6 p10
  have cl535 : col 34 ≠ 0 → col 40 = 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl525 a0 hu a1 a2
    let p1 := of_not_ne (fun hu => cl534 hu p0 a1 a2)
    let p2 := fun hu => cl269 hu p1
    let p3 := fun hu => cl277 hu a2
    let p4 := of_not_ne (fun hu => cl38 p2 hu p3)
    let p5 := fun hu => cl267 p4 hu
    let p6 := fun hu => cl338 p1 hu
    let p7 := fun hu => cl510 hu a2
    let p8 := of_not_ne (fun hu => cl531 hu a1 a2)
    let p9 := fun hu => cl229 p8 hu
    let p10 := of_not_ne (fun hu => cl62 p7 hu p9)
    let p11 := fun hu => cl324 p10 hu
    let p12 := of_not_ne (fun hu => cl142 p6 p11 hu)
    let p13 := fun hu => cl283 hu p12
    let p14 := of_not_ne (fun hu => cl42 hu p5 p13)
    let p15 := fun hu => cl203 hu p14
    let p16 := fun hu => cl214 hu a2
    let p17 := of_not_ne (fun hu => cl14 p15 hu p16)
    let p18 := fun hu => cl210 p17 hu
    let p19 := fun hu => cl278 p14 hu
    let p20 := fun hu => cl417 hu
    let p21 := of_not_ne (fun hu => cl50 p19 p20 hu)
    let p22 := fun hu => cl298 p21 hu
    cl138 a0 p18 p22
  have cl536 : col 34 = 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl530 a0 hu a1)
    let p1 := fun hu => cl224 hu p0
    let p2 := of_not_ne (fun hu => cl524 hu a1)
    let p3 := fun hu => cl219 hu p2
    let p4 := fun hu => cl263 hu a0
    let p5 := fun hu => cl435 hu
    let p6 := of_not_ne (fun hu => cl34 p4 p5 hu)
    let p7 := fun hu => cl217 hu p6
    cl18 p1 p3 p7
  have cl537 : col 39 = 0 → col 4 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl536 hu a2
    let p1 := fun hu => cl535 p0 hu a2
    let p2 := fun hu => cl484 hu a2
    let p3 := of_not_ne (fun hu => cl162 hu p1 p2)
    let p4 := fun hu => cl194 hu p3
    let p5 := fun hu => cl380 hu p3
    let p6 := fun hu => cl511 hu p5 a1 a2
    let p7 := fun hu => cl407 hu a0
    let p8 := fun hu => cl510 hu a2
    let p9 := fun hu => cl236 hu a0
    let p10 := fun hu => cl503 hu a2
    let p11 := of_not_ne (fun hu => cl22 p9 p10 hu)
    let p12 := fun hu => cl229 p11 hu
    let p13 := of_not_ne (fun hu => cl62 p8 hu p12)
    let p14 := fun hu => cl324 p13 hu
    let p15 := of_not_ne (fun hu => cl142 p7 p14 hu)
    let p16 := fun hu => cl283 hu p15
    let p17 := of_not_ne (fun hu => cl42 p6 hu p16)
    let p18 := fun hu => cl267 hu p17
    let p19 := fun hu => cl277 hu a2
    let p20 := of_not_ne (fun hu => cl38 hu p18 p19)
    let p21 := fun hu => cl272 p20 hu
    let p22 := fun hu => cl418 hu
    let p23 := fun hu => cl160 a0 hu
    let p24 := of_not_ne (fun hu => cl512 hu p6 p14 p23 a1 p19)
    let p25 := fun hu => cl304 hu p24
    let p26 := of_not_ne (fun hu => cl54 hu p22 p25)
    let p27 := fun hu => cl245 hu p26
    let p28 := fun hu => cl269 p20 hu
    let p29 := fun hu => cl337 hu p24
    let p30 := of_not_ne (fun hu => cl70 p28 hu p29)
    let p31 := fun hu => cl249 hu p30
    let p32 := of_not_ne (fun hu => cl30 p27 p31 hu)
    let p33 := fun hu => cl253 p32 hu
    let p34 := of_not_ne (fun hu => cl98 p21 hu p33)
    let p35 := fun hu => cl285 hu p34
    let p36 := fun hu => cl256 p32 hu
    let p37 := fun hu => cl305 p26 hu
    let p38 := fun hu => cl235 p11 hu
    let p39 := fun hu => cl513 hu p35 p36 p37 p38
    let p40 := of_not_ne (fun hu => cl6 p4 hu p39)
    let p41 := fun hu => cl171 hu p40
    let p42 := fun hu => cl189 p40 hu
    let p43 := fun hu => cl374 hu p3
    let p44 := of_not_ne (fun hu => cl524 hu a2)
    let p45 := fun hu => cl360 p44 hu
    let p46 := of_not_ne (fun hu => cl94 p43 p45 hu)
    let p47 := fun hu => cl370 p46 hu
    let p48 := of_not_ne (fun hu => cl122 hu p42 p47)
    let p49 := fun hu => cl395 p48 hu
    let p50 := fun hu => cl479 hu p41 p36 p37
    let p51 := of_not_ne (fun hu => cl126 p50 hu p38)
    let p52 := fun hu => cl399 p51 hu
    let p53 := of_not_ne (fun hu => cl130 p49 p52 hu)
    let p54 := fun hu => cl175 hu p53
    let p55 := of_not_ne (fun hu => cl2 hu p41 p54)
    let p56 := fun hu => cl176 p55 hu
    let p57 := fun hu => cl403 p53 hu
    let p58 := of_not_ne (fun hu => cl134 p37 hu p57)
    let p59 := fun hu => cl405 p58 hu
    cl150 p56 p59 p36
  have cl538 : col 17 = 1 → col 13 = 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl302 a1 hu
    let p1 := fun hu => cl533 a0 p0 hu a2
    let p2 := fun hu => cl484 hu a2
    let p3 := of_not_ne (fun hu => cl162 hu p1 p2)
    let p4 := fun hu => cl194 hu p3
    let p5 := fun hu => cl270 hu a0
    let p6 := fun hu => cl277 hu a2
    let p7 := of_not_ne (fun hu => cl38 hu p5 p6)
    let p8 := fun hu => cl272 p7 hu
    let p9 := fun hu => cl245 hu a1
    let p10 := fun hu => cl249 hu a0
    let p11 := of_not_ne (fun hu => cl30 p9 p10 hu)
    let p12 := fun hu => cl253 p11 hu
    let p13 := of_not_ne (fun hu => cl98 p8 hu p12)
    let p14 := fun hu => cl285 hu p13
    let p15 := fun hu => cl256 p11 hu
    let p16 := fun hu => cl305 a1 hu
    let p17 := fun hu => cl374 hu p3
    let p18 := of_not_ne (fun hu => cl524 hu a2)
    let p19 := fun hu => cl360 p18 hu
    let p20 := of_not_ne (fun hu => cl94 p17 p19 hu)
    let p21 := fun hu => cl373 p20 hu
    let p22 := fun hu => cl513 hu p14 p15 p16 p21
    let p23 := of_not_ne (fun hu => cl6 p4 hu p22)
    let p24 := fun hu => cl171 hu p23
    let p25 := fun hu => cl189 p23 hu
    let p26 := fun hu => cl370 p20 hu
    let p27 := of_not_ne (fun hu => cl122 hu p25 p26)
    let p28 := fun hu => cl395 p27 hu
    let p29 := fun hu => cl479 hu p24 p15 p16
    let p30 := of_not_ne (fun hu => cl126 p29 hu p21)
    let p31 := fun hu => cl399 p30 hu
    let p32 := of_not_ne (fun hu => cl130 p28 p31 hu)
    let p33 := fun hu => cl175 hu p32
    let p34 := of_not_ne (fun hu => cl2 hu p24 p33)
    let p35 := fun hu => cl176 p34 hu
    let p36 := fun hu => cl403 p32 hu
    let p37 := of_not_ne (fun hu => cl134 p16 hu p36)
    let p38 := fun hu => cl405 p37 hu
    cl150 p35 p38 p15
  have cl539 : col 4 ≠ 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl536 hu a1
    let p1 := fun hu => cl535 p0 hu a1
    let p2 := fun hu => cl484 hu a1
    let p3 := of_not_ne (fun hu => cl162 hu p1 p2)
    let p4 := fun hu => cl380 hu p3
    let p5 := fun hu => cl511 hu p4 a0 a1
    let p6 := fun hu => cl418 hu
    let p7 := fun hu => cl537 hu a0 a1
    let p8 := of_not_ne (fun hu => cl524 hu a1)
    let p9 := fun hu => cl219 hu p8
    let p10 := of_not_ne (fun hu => cl18 a0 p9 hu)
    let p11 := fun hu => cl226 p10 hu
    let p12 := of_not_ne (fun hu => cl158 p7 hu p11)
    let p13 := of_not_ne (fun hu => cl453 p12 a0 hu)
    let p14 := fun hu => cl304 hu p13
    let p15 := of_not_ne (fun hu => cl54 hu p6 p14)
    let p16 := fun hu => cl538 hu p15 a1
    let p17 := fun hu => cl337 hu p13
    let p18 := of_not_ne (fun hu => cl70 hu p16 p17)
    let p19 := fun hu => cl269 hu p18
    let p20 := fun hu => cl277 hu a1
    let p21 := of_not_ne (fun hu => cl38 p19 hu p20)
    let p22 := fun hu => cl267 p21 hu
    let p23 := fun hu => cl338 p18 hu
    let p24 := fun hu => cl408 hu p12
    let p25 := of_not_ne (fun hu => cl142 p23 p24 hu)
    let p26 := fun hu => cl283 hu p25
    cl42 p5 p22 p26
  have cl540 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl536 hu a0
    let p1 := fun hu => cl535 p0 hu a0
    let p2 := fun hu => cl484 hu a0
    let p3 := of_not_ne (fun hu => cl162 hu p1 p2)
    let p4 := fun hu => cl380 hu p3
    let p5 := of_not_ne (fun hu => cl524 hu a0)
    let p6 := fun hu => cl363 p5 hu
    let p7 := of_not_ne (fun hu => cl539 hu a0)
    let p8 := fun hu => cl221 p7 hu
    let p9 := fun hu => cl20 p7 hu
    let p10 := fun hu => cl438 hu p0 p9
    let p11 := of_not_ne (fun hu => cl106 p8 p10 hu)
    let p12 := fun hu => cl379 hu p11
    cl102 p4 p6 p12
  have cl541 : col 1 = 2 → col 18 ≠ 2 → col 2 ≠ 1 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl181 a0 hu
    let p1 := of_not_ne (fun hu => cl10 hu a2 p0)
    let p2 := fun hu => cl197 p1 hu
    let p3 := fun hu => cl193 a0 hu
    let p4 := of_not_ne (fun hu => cl154 a3 hu p3)
    let p5 := fun hu => cl345 hu p4
    cl74 p2 p5 a1
  have cl542 : col 1 = 1 → col 31 = 0 → col 33 ≠ 0 → col 9 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl186 a0 hu
    let p1 := fun hu => cl171 hu a0
    let p2 := of_not_ne (fun hu => cl479 a1 p1 hu a2)
    let p3 := fun hu => cl289 hu p2
    let p4 := of_not_ne (fun hu => cl46 hu p0 p3)
    let p5 := fun hu => cl284 p4 hu
    let p6 := fun hu => cl273 a3 hu
    let p7 := fun hu => cl276 a3 hu
    let p8 := fun hu => cl540 hu
    let p9 := of_not_ne (fun hu => cl166 hu p7 p8)
    let p10 := fun hu => cl242 hu p9
    let p11 := fun hu => cl183 a0 hu
    let p12 := of_not_ne (fun hu => cl26 p10 p11 hu)
    let p13 := fun hu => cl241 p12 hu
    cl98 p5 p6 p13
  have cl543 : col 15 = 0 → col 35 ≠ 2 → col 5 ≠ 2 → col 21 ≠ 0 → col 4 ≠ 2 → col 33 ≠ 0 → col 9 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl440 a0 hu a2)
    let p1 := fun hu => cl320 a0 hu
    let p2 := fun hu => cl427 hu
    let p3 := of_not_ne (fun hu => cl82 p1 p2 hu)
    let p4 := fun hu => cl358 p3 hu
    let p5 := of_not_ne (fun hu => cl134 a5 hu p4)
    let p6 := fun hu => cl402 hu p5
    let p7 := fun hu => cl227 hu a0
    let p8 := of_not_ne (fun hu => cl22 p7 hu a2)
    let p9 := fun hu => cl231 p8 hu
    let p10 := of_not_ne (fun hu => cl86 a3 p9 hu)
    let p11 := fun hu => cl361 p10 hu
    let p12 := of_not_ne (fun hu => cl437 p0 p6 hu p11)
    let p13 := fun hu => cl188 hu p12
    let p14 := fun hu => cl542 hu p0 a5 a6
    let p15 := of_not_ne (fun hu => cl6 p13 p14 hu)
    let p16 := fun hu => cl364 p10 hu
    let p17 := fun hu => cl371 hu p0
    let p18 := fun hu => cl196 p15 hu
    let p19 := fun hu => cl486 hu p17 p9 p18
    let p20 := fun hu => cl181 p15 hu
    let p21 := of_not_ne (fun hu => cl498 p16 a0 p19 p20 a1 hu)
    let p22 := fun hu => cl208 p21 hu
    let p23 := of_not_ne (fun hu => cl102 p19 hu p16)
    let p24 := fun hu => cl201 hu p23
    let p25 := fun hu => cl276 a6 hu
    let p26 := fun hu => cl510 a0 hu
    let p27 := of_not_ne (fun hu => cl166 hu p25 p26)
    let p28 := fun hu => cl410 hu p27
    cl541 p15 p22 p24 p28
  have cl544 : col 4 = 0 → col 33 ≠ 0 → col 9 = 1 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl276 a2 hu
    let p1 := fun hu => cl540 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl212 hu p2
    let p4 := fun hu => cl417 hu
    let p5 := fun hu => cl224 a0 hu
    let p6 := fun hu => cl335 a3 hu
    let p7 := fun hu => cl215 a0 hu
    let p8 := fun hu => cl435 hu
    let p9 := of_not_ne (fun hu => cl34 p7 p8 hu)
    let p10 := fun hu => cl262 p9 hu
    let p11 := of_not_ne (fun hu => cl110 p6 hu p10)
    let p12 := fun hu => cl387 p11 hu
    let p13 := of_not_ne (fun hu => cl158 p5 p12 hu)
    let p14 := fun hu => cl409 hu p13
    let p15 := fun hu => cl238 hu p13
    let p16 := fun hu => cl218 a0 hu
    let p17 := fun hu => cl20 a0 hu
    let p18 := fun hu => cl543 hu p14 p15 p16 p17 a1 a2
    let p19 := fun hu => cl338 a3 hu
    let p20 := of_not_ne (fun hu => cl142 p19 hu p14)
    let p21 := fun hu => cl324 hu p20
    let p22 := of_not_ne (fun hu => cl62 p18 p21 hu)
    let p23 := fun hu => cl292 hu p22
    let p24 := of_not_ne (fun hu => cl50 hu p4 p23)
    let p25 := fun hu => cl296 p24 hu
    let p26 := fun hu => cl265 p9 hu
    let p27 := of_not_ne (fun hu => cl138 p25 hu p26)
    let p28 := fun hu => cl210 hu p27
    let p29 := fun hu => cl278 hu p24
    let p30 := fun hu => cl267 a2 hu
    let p31 := of_not_ne (fun hu => cl42 p29 p30 hu)
    let p32 := fun hu => cl205 hu p31
    cl14 p3 p28 p32
  have cl545 : col 21 = 2 → col 1 ≠ 1 → col 26 = 0 → col 27 ≠ 2 → col 18 ≠ 1 → col 31 ≠ 0 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl364 a0 hu
    let p1 := of_not_ne (fun hu => cl436 a2 hu a4 p0)
    let p2 := fun hu => cl179 hu p1
    let p3 := of_not_ne (fun hu => cl6 p2 a1 hu)
    let p4 := fun hu => cl377 hu a2
    let p5 := of_not_ne (fun hu => cl102 p4 hu p0)
    let p6 := fun hu => cl381 p5 hu
    let p7 := fun hu => cl196 p3 hu
    let p8 := of_not_ne (fun hu => cl162 hu p6 p7)
    let p9 := fun hu => cl374 hu p8
    let p10 := fun hu => cl361 a0 hu
    let p11 := of_not_ne (fun hu => cl94 p9 hu p10)
    let p12 := fun hu => cl369 p11 hu
    let p13 := fun hu => cl372 p11 hu
    let p14 := of_not_ne (fun hu => cl126 a5 p13 hu)
    let p15 := fun hu => cl400 p14 hu
    let p16 := of_not_ne (fun hu => cl491 p3 hu p12 p15)
    let p17 := fun hu => cl176 p16 hu
    let p18 := fun hu => cl184 p3 hu
    let p19 := of_not_ne (fun hu => cl523 p8 hu a5 p10 p18)
    let p20 := of_not_ne (fun hu => cl448 p19 hu a3 a6)
    let p21 := fun hu => cl284 hu p20
    let p22 := fun hu => cl187 p3 hu
    let p23 := of_not_ne (fun hu => cl46 p21 hu p22)
    let p24 := fun hu => cl288 p23 hu
    let p25 := fun hu => cl256 p19 hu
    cl150 p17 p24 p25
  have cl546 : col 1 ≠ 0 → col 30 ≠ 1 → col 32 ≠ 2 → col 1 ≠ 1 → col 27 ≠ 2 → col 33 ≠ 0 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl6 a0 a3 hu)
    let p1 := fun hu => cl184 p0 hu
    let p2 := of_not_ne (fun hu => cl493 hu a0 a1 a5 a2 p1)
    let p3 := of_not_ne (fun hu => cl448 p2 hu a4 a6)
    let p4 := fun hu => cl284 hu p3
    let p5 := of_not_ne (fun hu => cl491 p0 hu a1 a2)
    let p6 := fun hu => cl176 p5 hu
    let p7 := fun hu => cl256 p2 hu
    let p8 := of_not_ne (fun hu => cl150 p6 hu p7)
    let p9 := fun hu => cl288 hu p8
    let p10 := fun hu => cl187 p0 hu
    cl46 p4 p9 p10
  have cl547 : col 39 = 2 → col 12 = 0 → col 31 ≠ 0 → col 5 ≠ 2 → col 4 ≠ 0 → col 33 ≠ 0 → col 9 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl296 a1 hu
    let p1 := fun hu => cl276 a6 hu
    let p2 := fun hu => cl539 a4 hu
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl212 hu p3
    let p5 := fun hu => cl278 hu a1
    let p6 := fun hu => cl267 a6 hu
    let p7 := of_not_ne (fun hu => cl42 p5 p6 hu)
    let p8 := fun hu => cl205 hu p7
    let p9 := of_not_ne (fun hu => cl14 p4 hu p8)
    let p10 := fun hu => cl207 p9 hu
    let p11 := fun hu => cl226 hu a0
    let p12 := of_not_ne (fun hu => cl439 p0 hu p10 p11 p8)
    let p13 := of_not_ne (fun hu => cl18 a4 hu p11)
    let p14 := fun hu => cl219 p13 hu
    let p15 := fun hu => cl410 hu p3
    let p16 := fun hu => cl341 hu p12
    let p17 := of_not_ne (fun hu => cl74 p16 p10 hu)
    let p18 := fun hu => cl346 p17 hu
    let p19 := of_not_ne (fun hu => cl154 p15 hu p18)
    let p20 := fun hu => cl192 hu p19
    let p21 := fun hu => cl388 hu a0
    let p22 := fun hu => cl41 a6 hu
    let p23 := fun hu => cl545 hu p20 p12 p21 p10 a2 p22
    let p24 := of_not_ne (fun hu => cl86 hu p14 p23)
    let p25 := fun hu => cl359 p24 hu
    let p26 := fun hu => cl230 hu p24
    let p27 := of_not_ne (fun hu => cl22 p26 hu a3)
    let p28 := fun hu => cl234 p27 hu
    let p29 := of_not_ne (fun hu => cl126 a2 p28 hu)
    let p30 := fun hu => cl373 hu p29
    let p31 := of_not_ne (fun hu => cl94 p25 hu p30)
    let p32 := fun hu => cl369 p31 hu
    let p33 := fun hu => cl400 p29 hu
    let p34 := of_not_ne (fun hu => cl546 hu p32 p33 p20 p21 a5 p22)
    let p35 := fun hu => cl179 p34 hu
    let p36 := of_not_ne (fun hu => cl436 p12 p35 p10 hu)
    let p37 := fun hu => cl194 p34 hu
    let p38 := fun hu => cl375 p31 hu
    let p39 := of_not_ne (fun hu => cl162 p37 p38 hu)
    cl382 p36 p39
  have cl552 : col 25 ≠ 2 → col 1 ≠ 0 → col 32 ≠ 2 → col 23 ≠ 2 → col 21 ≠ 1 → col 3 ≠ 2 → col 34 ≠ 0 → col 31 ≠ 0 → col 9 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl273 a8 hu
    let p1 := fun hu => cl276 a8 hu
    let p2 := fun hu => cl524 a4 hu
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl212 hu p3
    let p5 := of_not_ne (fun hu => cl14 p4 hu a5)
    let p6 := fun hu => cl210 p5 hu
    let p7 := of_not_ne (fun hu => cl138 a6 p6 hu)
    let p8 := fun hu => cl385 hu p7
    let p9 := fun hu => cl207 p5 hu
    let p10 := of_not_ne (fun hu => cl474 hu a4 p8 p9 a6 a0 a5)
    let p11 := fun hu => cl377 hu p10
    let p12 := of_not_ne (fun hu => cl102 p11 hu a0)
    let p13 := fun hu => cl381 p12 hu
    let p14 := fun hu => cl410 hu p3
    let p15 := fun hu => cl341 hu p10
    let p16 := of_not_ne (fun hu => cl74 p15 p9 hu)
    let p17 := fun hu => cl346 p16 hu
    let p18 := of_not_ne (fun hu => cl154 p14 hu p17)
    let p19 := fun hu => cl192 hu p18
    let p20 := of_not_ne (fun hu => cl6 a1 p19 hu)
    let p21 := fun hu => cl196 p20 hu
    let p22 := of_not_ne (fun hu => cl162 hu p13 p21)
    let p23 := fun hu => cl184 p20 hu
    let p24 := of_not_ne (fun hu => cl523 p22 hu a7 a3 p23)
    let p25 := fun hu => cl253 p24 hu
    let p26 := of_not_ne (fun hu => cl98 hu p0 p25)
    let p27 := fun hu => cl284 hu p26
    let p28 := fun hu => cl187 p20 hu
    let p29 := of_not_ne (fun hu => cl46 p27 hu p28)
    let p30 := fun hu => cl374 hu p22
    let p31 := of_not_ne (fun hu => cl94 p30 hu a3)
    let p32 := fun hu => cl369 p31 hu
    let p33 := of_not_ne (fun hu => cl491 p20 hu p32 a2)
    let p34 := fun hu => cl176 p33 hu
    let p35 := fun hu => cl256 p24 hu
    let p36 := of_not_ne (fun hu => cl150 p34 hu p35)
    cl288 p29 p36
  have cl553 : col 1 = 2 → col 30 ≠ 1 → col 1 ≠ 0 → col 32 ≠ 2 → col 33 ≠ 0 → col 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl184 a0 hu
    let p1 := of_not_ne (fun hu => cl493 hu a2 a1 a4 a3 p0)
    let p2 := fun hu => cl253 p1 hu
    let p3 := of_not_ne (fun hu => cl98 hu a5 p2)
    let p4 := fun hu => cl284 hu p3
    let p5 := of_not_ne (fun hu => cl491 a0 hu a1 a3)
    let p6 := fun hu => cl176 p5 hu
    let p7 := fun hu => cl256 p1 hu
    let p8 := of_not_ne (fun hu => cl150 p6 hu p7)
    let p9 := fun hu => cl288 hu p8
    let p10 := fun hu => cl187 a0 hu
    cl46 p4 p9 p10
  have cl554 : col 1 ≠ 0 → col 32 ≠ 2 → col 23 ≠ 2 → col 21 ≠ 1 → col 3 ≠ 2 → col 34 ≠ 0 → col 31 ≠ 0 → col 33 ≠ 0 → col 9 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl552 hu a0 a1 a2 a3 a4 a5 a6 a8)
    let p1 := fun hu => cl364 hu p0
    let p2 := of_not_ne (fun hu => cl86 hu a3 p1)
    let p3 := fun hu => cl359 p2 hu
    let p4 := of_not_ne (fun hu => cl94 p3 hu a2)
    let p5 := fun hu => cl369 p4 hu
    let p6 := fun hu => cl273 a8 hu
    let p7 := fun hu => cl553 hu p5 a0 a1 a7 p6
    let p8 := of_not_ne (fun hu => cl6 a0 hu p7)
    let p9 := fun hu => cl180 p8 hu
    let p10 := fun hu => cl202 hu p0
    let p11 := of_not_ne (fun hu => cl10 hu p9 p10)
    let p12 := fun hu => cl197 p11 hu
    let p13 := fun hu => cl276 a8 hu
    let p14 := fun hu => cl524 a3 hu
    let p15 := of_not_ne (fun hu => cl166 hu p13 p14)
    let p16 := fun hu => cl212 hu p15
    let p17 := of_not_ne (fun hu => cl14 p16 hu a4)
    let p18 := fun hu => cl207 p17 hu
    let p19 := fun hu => cl410 hu p15
    let p20 := fun hu => cl192 p8 hu
    let p21 := of_not_ne (fun hu => cl154 p19 p20 hu)
    let p22 := fun hu => cl346 hu p21
    cl74 p12 p18 p22
  have cl555 : col 25 ≠ 2 → col 2 ≠ 0 → col 21 ≠ 1 → col 26 ≠ 2 → col 18 ≠ 1 → col 3 ≠ 2 → col 34 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl436 hu a1 a4 a0
    cl474 p0 a2 a3 a4 a6 a0 a5
  have cl556 : col 35 = 1 → col 15 ≠ 0 → col 5 ≠ 2 → col 4 ≠ 0 → col 33 ≠ 0 → col 9 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl408 a0 hu
    let p1 := fun hu => cl417 hu
    let p2 := fun hu => cl324 hu a0
    let p3 := of_not_ne (fun hu => cl62 a1 p2 hu)
    let p4 := fun hu => cl292 hu p3
    let p5 := of_not_ne (fun hu => cl50 hu p1 p4)
    let p6 := fun hu => cl450 hu a1 a2
    let p7 := fun hu => cl547 hu p5 p6 a2 a3 a4 a5
    let p8 := of_not_ne (fun hu => cl158 hu p0 p7)
    let p9 := fun hu => cl236 hu p8
    let p10 := of_not_ne (fun hu => cl22 p9 hu a2)
    let p11 := fun hu => cl231 p10 hu
    let p12 := fun hu => cl234 p10 hu
    let p13 := of_not_ne (fun hu => cl126 p6 p12 hu)
    let p14 := fun hu => cl400 p13 hu
    let p15 := fun hu => cl373 hu p13
    let p16 := fun hu => cl278 hu p5
    let p17 := fun hu => cl267 a5 hu
    let p18 := of_not_ne (fun hu => cl42 p16 p17 hu)
    let p19 := fun hu => cl205 hu p18
    let p20 := fun hu => cl296 p5 hu
    let p21 := of_not_ne (fun hu => cl554 hu p14 p15 p11 p19 p20 p6 a4 a5)
    let p22 := fun hu => cl179 p21 hu
    let p23 := fun hu => cl276 a5 hu
    let p24 := fun hu => cl539 a3 hu
    let p25 := of_not_ne (fun hu => cl166 hu p23 p24)
    let p26 := fun hu => cl212 hu p25
    let p27 := of_not_ne (fun hu => cl14 p26 hu p19)
    let p28 := fun hu => cl210 p27 hu
    let p29 := of_not_ne (fun hu => cl138 p20 p28 hu)
    let p30 := fun hu => cl385 hu p29
    let p31 := fun hu => cl207 p27 hu
    let p32 := of_not_ne (fun hu => cl555 hu p22 p11 p30 p31 p19 p20)
    let p33 := fun hu => cl364 hu p32
    let p34 := of_not_ne (fun hu => cl86 hu p11 p33)
    let p35 := fun hu => cl359 p34 hu
    let p36 := fun hu => cl194 p21 hu
    let p37 := fun hu => cl382 p32 hu
    let p38 := of_not_ne (fun hu => cl162 p36 hu p37)
    let p39 := fun hu => cl375 hu p38
    cl94 p35 p39 p15
  have cl557 : col 15 ≠ 0 → col 5 ≠ 2 → col 4 ≠ 0 → col 33 ≠ 0 → col 9 = 1 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl556 hu a0 a1 a2 a3 a4
    let p2 := of_not_ne (fun hu => cl142 a5 p1 hu)
    let p3 := fun hu => cl409 p2 hu
    let p4 := fun hu => cl482 hu a0 p1 p3
    let p5 := of_not_ne (fun hu => cl22 hu p4 a1)
    let p6 := fun hu => cl230 p5 hu
    let p7 := fun hu => cl480 hu p4 a2 p3
    let p8 := of_not_ne (fun hu => cl86 p6 hu p7)
    let p9 := fun hu => cl219 hu p8
    let p10 := of_not_ne (fun hu => cl18 a2 p9 hu)
    let p11 := fun hu => cl217 p10 hu
    let p12 := of_not_ne (fun hu => cl34 hu p0 p11)
    let p13 := fun hu => cl263 p12 hu
    let p14 := fun hu => cl267 a4 hu
    let p15 := fun hu => cl283 hu p2
    let p16 := of_not_ne (fun hu => cl42 hu p14 p15)
    let p17 := fun hu => cl278 p16 hu
    let p18 := fun hu => cl417 hu
    let p19 := of_not_ne (fun hu => cl50 p17 p18 hu)
    let p20 := fun hu => cl298 p19 hu
    let p21 := of_not_ne (fun hu => cl138 p13 hu p20)
    let p22 := fun hu => cl384 hu p21
    let p23 := fun hu => cl223 p10 hu
    let p24 := of_not_ne (fun hu => cl106 hu p22 p23)
    let p25 := fun hu => cl341 hu p24
    let p26 := fun hu => cl276 a4 hu
    let p27 := fun hu => cl539 a2 hu
    let p28 := of_not_ne (fun hu => cl166 hu p26 p27)
    let p29 := fun hu => cl212 hu p28
    let p30 := fun hu => cl210 hu p21
    let p31 := of_not_ne (fun hu => cl14 p29 p30 hu)
    let p32 := fun hu => cl208 p31 hu
    let p33 := of_not_ne (fun hu => cl74 p25 hu p32)
    let p34 := fun hu => cl198 hu p33
    let p35 := of_not_ne (fun hu => cl481 p8 p22 a2 hu)
    let p36 := fun hu => cl202 hu p35
    let p37 := of_not_ne (fun hu => cl10 hu p34 p36)
    let p38 := fun hu => cl179 hu p37
    let p39 := fun hu => cl410 hu p28
    let p40 := fun hu => cl541 hu p32 p34 p39
    let p41 := of_not_ne (fun hu => cl6 p38 hu p40)
    let p42 := fun hu => cl171 hu p41
    let p43 := fun hu => cl189 p41 hu
    let p44 := fun hu => cl195 p41 hu
    let p45 := fun hu => cl382 p35 hu
    let p46 := of_not_ne (fun hu => cl162 hu p44 p45)
    let p47 := fun hu => cl374 hu p46
    let p48 := fun hu => cl360 p8 hu
    let p49 := of_not_ne (fun hu => cl94 p47 p48 hu)
    let p50 := fun hu => cl370 p49 hu
    let p51 := of_not_ne (fun hu => cl122 hu p43 p50)
    let p52 := fun hu => cl395 p51 hu
    let p53 := fun hu => cl450 hu a0 a1
    let p54 := fun hu => cl373 p49 hu
    let p55 := of_not_ne (fun hu => cl126 p53 hu p54)
    let p56 := fun hu => cl399 p55 hu
    let p57 := of_not_ne (fun hu => cl130 p52 p56 hu)
    let p58 := fun hu => cl175 hu p57
    let p59 := of_not_ne (fun hu => cl2 hu p42 p58)
    let p60 := fun hu => cl176 p59 hu
    let p61 := fun hu => cl403 p57 hu
    let p62 := of_not_ne (fun hu => cl134 a3 hu p61)
    let p63 := fun hu => cl405 p62 hu
    let p64 := fun hu => cl273 a4 hu
    let p65 := fun hu => cl242 hu p28
    let p66 := fun hu => cl183 p41 hu
    let p67 := of_not_ne (fun hu => cl26 p65 p66 hu)
    let p68 := fun hu => cl241 p67 hu
    let p69 := of_not_ne (fun hu => cl98 hu p64 p68)
    let p70 := fun hu => cl284 hu p69
    let p71 := fun hu => cl186 p41 hu
    let p72 := of_not_ne (fun hu => cl46 p70 p71 hu)
    let p73 := fun hu => cl289 p72 hu
    cl150 p60 p63 p73
  have cl558 : col 26 = 1 → col 34 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl384 a0 hu
    let p1 := of_not_ne (fun hu => cl138 hu p0 a1)
    let p2 := fun hu => cl263 hu p1
    let p3 := fun hu => cl435 hu
    let p4 := fun hu => cl222 hu a0
    let p5 := of_not_ne (fun hu => cl18 a2 p4 hu)
    let p6 := fun hu => cl217 p5 hu
    cl34 p2 p3 p6
  have cl559 : col 26 = 2 → col 25 ≠ 0 → col 1 = 2 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl343 hu a0
    let p1 := of_not_ne (fun hu => cl541 a2 p0 hu a3)
    let p2 := fun hu => cl379 hu a0
    let p3 := of_not_ne (fun hu => cl102 a1 hu p2)
    cl201 p1 p3
  have cl560 : col 1 = 2 → col 26 ≠ 1 → col 34 ≠ 2 → col 21 ≠ 1 → col 23 ≠ 0 → col 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl212 hu a5
    let p1 := fun hu => cl196 a0 hu
    let p2 := fun hu => cl486 hu a4 a3 p1
    let p3 := fun hu => cl410 hu a5
    let p4 := fun hu => cl559 hu p2 a0 p3
    let p5 := of_not_ne (fun hu => cl106 hu a1 p4)
    let p6 := fun hu => cl383 p5 hu
    let p7 := of_not_ne (fun hu => cl138 p6 hu a2)
    let p8 := fun hu => cl210 hu p7
    let p9 := fun hu => cl341 hu p5
    let p10 := fun hu => cl193 a0 hu
    let p11 := of_not_ne (fun hu => cl154 p3 hu p10)
    let p12 := fun hu => cl345 hu p11
    let p13 := of_not_ne (fun hu => cl74 p9 p12 hu)
    let p14 := fun hu => cl208 hu p13
    cl14 p0 p8 p14
  have cl561 : col 5 ≠ 2 → col 4 ≠ 0 → col 33 ≠ 0 → col 9 = 1 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl276 a3 hu
    let p1 := fun hu => cl539 a1 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl212 hu p2
    let p4 := of_not_ne (fun hu => cl557 hu a0 a1 a2 a3 a4)
    let p5 := fun hu => cl290 hu p4
    let p6 := fun hu => cl417 hu
    let p7 := of_not_ne (fun hu => cl50 p5 p6 hu)
    let p8 := fun hu => cl298 p7 hu
    let p9 := fun hu => cl558 hu p8 a1
    let p10 := of_not_ne (fun hu => cl440 p4 hu a0)
    let p11 := fun hu => cl371 hu p10
    let p12 := fun hu => cl227 hu p4
    let p13 := of_not_ne (fun hu => cl22 p12 hu a0)
    let p14 := fun hu => cl231 p13 hu
    let p15 := fun hu => cl320 p4 hu
    let p16 := fun hu => cl427 hu
    let p17 := of_not_ne (fun hu => cl82 p15 p16 hu)
    let p18 := fun hu => cl358 p17 hu
    let p19 := of_not_ne (fun hu => cl134 a2 hu p18)
    let p20 := fun hu => cl402 hu p19
    let p21 := fun hu => cl542 hu p10 a2 a3
    let p22 := fun hu => cl560 hu p9 p8 p14 p11 p2
    let p23 := of_not_ne (fun hu => cl6 hu p21 p22)
    let p24 := fun hu => cl188 p23 hu
    let p25 := of_not_ne (fun hu => cl437 p10 p20 p24 hu)
    let p26 := fun hu => cl376 p25 hu
    let p27 := fun hu => cl486 hu p11 p14 p26
    let p28 := fun hu => cl194 p23 hu
    let p29 := of_not_ne (fun hu => cl162 p28 hu p26)
    let p30 := fun hu => cl381 hu p29
    let p31 := of_not_ne (fun hu => cl102 p27 p30 hu)
    let p32 := fun hu => cl379 p31 hu
    let p33 := of_not_ne (fun hu => cl106 hu p9 p32)
    let p34 := fun hu => cl383 p33 hu
    let p35 := of_not_ne (fun hu => cl138 p34 hu p8)
    let p36 := fun hu => cl210 hu p35
    let p37 := fun hu => cl341 hu p33
    let p38 := fun hu => cl179 p23 hu
    let p39 := fun hu => cl202 hu p31
    let p40 := of_not_ne (fun hu => cl10 p38 hu p39)
    let p41 := fun hu => cl198 p40 hu
    let p42 := of_not_ne (fun hu => cl74 p37 p41 hu)
    let p43 := fun hu => cl208 hu p42
    cl14 p3 p36 p43
  have cl562 : col 12 = 0 → col 15 ≠ 2 → col 10 ≠ 1 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl290 a0 hu
    let p1 := of_not_ne (fun hu => cl62 p0 hu a1)
    let p2 := fun hu => cl324 p1 hu
    let p3 := fun hu => cl278 hu a0
    let p4 := of_not_ne (fun hu => cl42 p3 a2 hu)
    let p5 := fun hu => cl283 p4 hu
    cl142 a3 p2 p5
  have cl563 : col 31 = 0 → col 23 ≠ 2 → col 30 ≠ 0 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl437 a0 hu a2 a1)
    let p1 := fun hu => cl402 p0 hu
    let p2 := fun hu => cl353 hu a0
    let p3 := fun hu => cl427 hu
    let p4 := of_not_ne (fun hu => cl82 p2 p3 hu)
    let p5 := fun hu => cl358 p4 hu
    cl134 a3 p1 p5
  have cl564 : col 1 = 0 → col 2 ≠ 1 → col 25 ≠ 0 → col 26 ≠ 1 → col 39 ≠ 2 → col 5 ≠ 1 → col 4 ≠ 0 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl179 a0 hu
    let p1 := of_not_ne (fun hu => cl10 p0 a1 hu)
    let p2 := fun hu => cl202 p1 hu
    let p3 := fun hu => cl481 hu a3 a6 p2
    let p4 := fun hu => cl194 a0 hu
    let p5 := of_not_ne (fun hu => cl102 a2 hu p2)
    let p6 := fun hu => cl381 p5 hu
    let p7 := of_not_ne (fun hu => cl162 p4 p6 hu)
    let p8 := fun hu => cl376 hu p7
    let p9 := of_not_ne (fun hu => cl483 a5 p3 hu a6 a4 p8)
    let p10 := fun hu => cl188 a0 hu
    cl563 p9 p8 p10 a7
  have cl565 : col 32 = 2 → col 37 ≠ 2 → col 0 ≠ 1 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl175 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a2 p0)
    let p2 := fun hu => cl176 p1 hu
    let p3 := fun hu => cl403 a0 hu
    let p4 := of_not_ne (fun hu => cl134 a3 hu p3)
    let p5 := fun hu => cl405 p4 hu
    cl150 p2 p5 a1
  have cl566 : col 26 = 0 → col 34 ≠ 2 → col 39 ≠ 2 → col 31 ≠ 2 → col 5 ≠ 1 → col 4 ≠ 0 → col 33 ≠ 0 → col 9 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl341 hu a0
    let p1 := fun hu => cl276 a7 hu
    let p2 := fun hu => cl539 a5 hu
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl212 hu p3
    let p5 := fun hu => cl383 a0 hu
    let p6 := of_not_ne (fun hu => cl138 p5 hu a1)
    let p7 := fun hu => cl210 hu p6
    let p8 := of_not_ne (fun hu => cl14 p4 p7 hu)
    let p9 := fun hu => cl208 p8 hu
    let p10 := of_not_ne (fun hu => cl74 p0 hu p9)
    let p11 := fun hu => cl198 hu p10
    let p12 := fun hu => cl377 hu a0
    let p13 := fun hu => cl107 a0 hu
    let p14 := fun hu => cl564 hu p11 p12 p13 a2 a4 a5 a6
    let p15 := fun hu => cl410 hu p3
    let p16 := fun hu => cl541 hu p9 p11 p15
    let p17 := of_not_ne (fun hu => cl6 p14 hu p16)
    let p18 := fun hu => cl542 p17 hu a6 a7
    let p19 := of_not_ne (fun hu => cl126 p18 hu a3)
    let p20 := fun hu => cl399 p19 hu
    let p21 := fun hu => cl273 a7 hu
    let p22 := fun hu => cl242 hu p3
    let p23 := fun hu => cl183 p17 hu
    let p24 := of_not_ne (fun hu => cl26 p22 p23 hu)
    let p25 := fun hu => cl241 p24 hu
    let p26 := of_not_ne (fun hu => cl98 hu p21 p25)
    let p27 := fun hu => cl284 hu p26
    let p28 := fun hu => cl186 p17 hu
    let p29 := of_not_ne (fun hu => cl46 p27 p28 hu)
    let p30 := fun hu => cl289 p29 hu
    let p31 := fun hu => cl171 hu p17
    let p32 := fun hu => cl565 hu p30 p31 a6
    let p33 := of_not_ne (fun hu => cl130 hu p20 p32)
    let p34 := fun hu => cl395 hu p33
    let p35 := fun hu => cl189 p17 hu
    let p36 := of_not_ne (fun hu => cl122 p34 p35 hu)
    let p37 := fun hu => cl370 hu p36
    let p38 := of_not_ne (fun hu => cl483 a4 hu p18 a5 a2 p37)
    let p39 := of_not_ne (fun hu => cl481 p38 p13 a5 hu)
    let p40 := fun hu => cl372 hu p19
    let p41 := of_not_ne (fun hu => cl94 hu p40 p37)
    let p42 := fun hu => cl374 p41 hu
    let p43 := fun hu => cl195 p17 hu
    let p44 := of_not_ne (fun hu => cl162 p42 p43 hu)
    cl382 p39 p44
  have cl567 : col 33 ≠ 0 → col 9 = 1 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl544 hu a0 a1 a2
    let p1 := fun hu => cl338 a2 hu
    let p2 := of_not_ne (fun hu => cl561 hu p0 a0 a1 p1)
    let p3 := fun hu => cl229 p2 hu
    let p4 := fun hu => cl267 a1 hu
    let p5 := fun hu => cl562 hu p3 p4 p1
    let p6 := fun hu => cl417 hu
    let p7 := of_not_ne (fun hu => cl50 p5 p6 hu)
    let p8 := fun hu => cl298 p7 hu
    let p9 := fun hu => cl558 hu p8 p0
    let p10 := fun hu => cl238 p2 hu
    let p11 := fun hu => cl235 p2 hu
    let p12 := fun hu => cl25 hu p2
    let p13 := fun hu => cl566 hu p8 p10 p11 p12 p0 a0 a1
    let p14 := of_not_ne (fun hu => cl106 p13 p9 hu)
    let p15 := fun hu => cl379 hu p14
    let p16 := fun hu => cl481 hu p9 p0 p15
    let p17 := fun hu => cl232 p2 hu
    let p18 := of_not_ne (fun hu => cl86 hu p16 p17)
    let p19 := fun hu => cl362 p18 hu
    let p20 := of_not_ne (fun hu => cl102 p19 hu p15)
    let p21 := fun hu => cl201 hu p20
    let p22 := fun hu => cl564 hu p21 p19 p9 p10 p12 p0 a0
    let p23 := fun hu => cl276 a1 hu
    let p24 := fun hu => cl540 hu
    let p25 := of_not_ne (fun hu => cl166 hu p23 p24)
    let p26 := fun hu => cl410 hu p25
    let p27 := fun hu => cl559 p14 p19 hu p26
    let p28 := of_not_ne (fun hu => cl6 p22 hu p27)
    let p29 := fun hu => cl189 p28 hu
    let p30 := fun hu => cl542 p28 hu a0 a1
    let p31 := of_not_ne (fun hu => cl483 p12 p16 p30 p0 p10 hu)
    let p32 := fun hu => cl370 p31 hu
    let p33 := of_not_ne (fun hu => cl122 hu p29 p32)
    let p34 := fun hu => cl395 p33 hu
    let p35 := of_not_ne (fun hu => cl126 p30 hu p11)
    let p36 := fun hu => cl399 p35 hu
    let p37 := fun hu => cl273 a1 hu
    let p38 := fun hu => cl242 hu p25
    let p39 := fun hu => cl183 p28 hu
    let p40 := of_not_ne (fun hu => cl26 p38 p39 hu)
    let p41 := fun hu => cl241 p40 hu
    let p42 := of_not_ne (fun hu => cl98 hu p37 p41)
    let p43 := fun hu => cl284 hu p42
    let p44 := fun hu => cl186 p28 hu
    let p45 := of_not_ne (fun hu => cl46 p43 p44 hu)
    let p46 := fun hu => cl289 p45 hu
    let p47 := fun hu => cl171 hu p28
    let p48 := fun hu => cl565 hu p46 p47 a0
    cl130 p34 p36 p48
  have cl568 : col 1 = 1 → col 11 ≠ 2 → col 6 ≠ 0 → col 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl186 a0 hu
    let p1 := of_not_ne (fun hu => cl46 hu p0 a1)
    let p2 := fun hu => cl284 p1 hu
    let p3 := fun hu => cl183 a0 hu
    let p4 := of_not_ne (fun hu => cl26 a2 p3 hu)
    let p5 := fun hu => cl241 p4 hu
    cl98 p2 a3 p5
  have cl569 : col 4 ≠ 0 → col 21 ≠ 1 → col 1 = 2 → col 34 ≠ 2 → col 31 ≠ 2 → col 15 ≠ 2 → col 41 = 0 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl558 hu a3 a0
    let p1 := of_not_ne (fun hu => cl560 a2 p0 a3 a1 hu a6)
    let p2 := fun hu => cl371 p1 hu
    let p3 := fun hu => cl359 hu p1
    let p4 := of_not_ne (fun hu => cl86 p3 a1 hu)
    let p5 := fun hu => cl232 hu p4
    let p6 := fun hu => cl440 hu p2 p5
    let p7 := of_not_ne (fun hu => cl62 p6 hu a5)
    let p8 := fun hu => cl324 p7 hu
    let p9 := of_not_ne (fun hu => cl126 p2 hu a4)
    let p10 := fun hu => cl234 hu p9
    let p11 := of_not_ne (fun hu => cl480 p4 p10 a0 hu)
    let p12 := fun hu => cl409 hu p11
    cl142 a7 p8 p12
  have cl570 : col 21 ≠ 1 → col 1 = 2 → col 34 ≠ 2 → col 39 ≠ 1 → col 31 ≠ 2 → col 15 ≠ 2 → col 41 = 0 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl569 hu a0 a1 a2 a4 a5 a6 a7)
    let p1 := fun hu => cl224 p0 hu
    let p2 := of_not_ne (fun hu => cl158 p1 a3 hu)
    let p3 := fun hu => cl409 hu p2
    let p4 := of_not_ne (fun hu => cl142 a7 hu p3)
    let p5 := fun hu => cl324 hu p4
    let p6 := of_not_ne (fun hu => cl62 hu p5 a5)
    let p7 := fun hu => cl218 p0 hu
    let p8 := of_not_ne (fun hu => cl86 p7 a0 hu)
    let p9 := fun hu => cl232 hu p8
    let p10 := of_not_ne (fun hu => cl440 p6 hu p9)
    let p11 := fun hu => cl371 hu p10
    let p12 := fun hu => cl196 a1 hu
    let p13 := fun hu => cl486 hu p11 a0 p12
    let p14 := fun hu => cl364 p8 hu
    let p15 := of_not_ne (fun hu => cl102 p13 hu p14)
    let p16 := of_not_ne (fun hu => cl560 a1 hu a2 a0 p11 a6)
    cl378 p15 p16
  have cl571 : col 39 = 2 → col 5 ≠ 1 → col 15 ≠ 2 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl238 hu a0
    let p1 := of_not_ne (fun hu => cl22 hu a1 p0)
    let p2 := fun hu => cl227 p1 hu
    let p3 := fun hu => cl409 hu a0
    let p4 := of_not_ne (fun hu => cl142 a3 hu p3)
    let p5 := fun hu => cl324 hu p4
    cl62 p2 p5 a2
  have cl572 : col 1 = 2 → col 34 ≠ 2 → col 39 ≠ 1 → col 31 ≠ 2 → col 15 ≠ 2 → col 41 = 0 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl212 hu a5
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl570 hu a0 a1 a2 a3 a4 a5 a6)
    let p3 := fun hu => cl231 hu p2
    let p4 := fun hu => cl571 hu p3 a4 a6
    let p5 := of_not_ne (fun hu => cl158 hu a2 p4)
    let p6 := fun hu => cl224 hu p5
    let p7 := fun hu => cl219 hu p2
    let p8 := of_not_ne (fun hu => cl18 p6 p7 hu)
    let p9 := fun hu => cl217 p8 hu
    let p10 := of_not_ne (fun hu => cl34 hu p1 p9)
    let p11 := fun hu => cl263 p10 hu
    let p12 := of_not_ne (fun hu => cl138 p11 hu a1)
    let p13 := fun hu => cl210 hu p12
    let p14 := fun hu => cl558 hu a1 p6
    let p15 := fun hu => cl223 p8 hu
    let p16 := of_not_ne (fun hu => cl106 hu p14 p15)
    let p17 := fun hu => cl341 hu p16
    let p18 := fun hu => cl410 hu a5
    let p19 := fun hu => cl193 a0 hu
    let p20 := of_not_ne (fun hu => cl154 p18 hu p19)
    let p21 := fun hu => cl345 hu p20
    let p22 := of_not_ne (fun hu => cl74 p17 p21 hu)
    let p23 := fun hu => cl208 hu p22
    cl14 p0 p13 p23
  have cl573 : col 21 = 1 → col 2 ≠ 0 → col 34 ≠ 2 → col 39 ≠ 1 → col 15 ≠ 2 → col 3 ≠ 0 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl231 hu a0
    let p2 := fun hu => cl571 hu p1 a4 a6
    let p3 := of_not_ne (fun hu => cl158 hu a3 p2)
    let p4 := fun hu => cl224 hu p3
    let p5 := fun hu => cl219 hu a0
    let p6 := of_not_ne (fun hu => cl18 p4 p5 hu)
    let p7 := fun hu => cl217 p6 hu
    let p8 := of_not_ne (fun hu => cl34 hu p0 p7)
    let p9 := fun hu => cl263 p8 hu
    let p10 := of_not_ne (fun hu => cl138 p9 hu a2)
    let p11 := fun hu => cl210 hu p10
    let p12 := of_not_ne (fun hu => cl14 a5 p11 hu)
    let p13 := fun hu => cl558 hu a2 p4
    let p14 := fun hu => cl223 p6 hu
    let p15 := of_not_ne (fun hu => cl106 hu p13 p14)
    let p16 := fun hu => cl341 hu p15
    let p17 := of_not_ne (fun hu => cl481 a0 p13 p4 hu)
    let p18 := fun hu => cl202 hu p17
    let p19 := of_not_ne (fun hu => cl10 a1 hu p18)
    let p20 := fun hu => cl198 p19 hu
    let p21 := of_not_ne (fun hu => cl74 p16 p20 hu)
    cl208 p12 p21
  have cl574 : col 25 = 2 → col 26 ≠ 1 → col 2 ≠ 0 → col 34 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl379 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu a1 p0)
    let p2 := fun hu => cl383 p1 hu
    let p3 := of_not_ne (fun hu => cl138 p2 hu a3)
    let p4 := fun hu => cl210 hu p3
    let p5 := fun hu => cl341 hu p1
    let p6 := fun hu => cl202 hu a0
    let p7 := of_not_ne (fun hu => cl10 a2 hu p6)
    let p8 := fun hu => cl198 p7 hu
    let p9 := of_not_ne (fun hu => cl74 p5 p8 hu)
    let p10 := fun hu => cl208 hu p9
    cl14 a4 p4 p10
  have cl575 : col 23 ≠ 2 → col 4 ≠ 0 → col 39 ≠ 2 → col 32 ≠ 1 → col 21 ≠ 1 → col 30 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl437 hu a3 a5 a0
    let p1 := of_not_ne (fun hu => cl483 hu a4 p0 a1 a2 a0)
    let p2 := of_not_ne (fun hu => cl126 p0 hu a6)
    cl234 p1 p2
  have cl576 : col 39 ≠ 2 → col 32 ≠ 1 → col 21 ≠ 1 → col 40 ≠ 0 → col 30 ≠ 0 → col 2 ≠ 0 → col 34 ≠ 2 → col 39 ≠ 1 → col 31 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl158 hu a7 a0)
    let p1 := fun hu => cl224 hu p0
    let p2 := of_not_ne (fun hu => cl575 hu p1 a0 a1 a2 a4 a8)
    let p3 := fun hu => cl96 hu p2
    let p4 := fun hu => cl376 p2 hu
    let p5 := fun hu => cl486 hu p3 a2 p4
    let p6 := fun hu => cl558 hu a6 p1
    let p7 := fun hu => cl574 hu p6 a5 a6 a9
    let p8 := of_not_ne (fun hu => cl102 p5 hu p7)
    let p9 := of_not_ne (fun hu => cl162 a3 hu p4)
    cl381 p8 p9
  have cl577 : col 32 ≠ 1 → col 40 ≠ 0 → col 30 ≠ 0 → col 2 ≠ 0 → col 34 ≠ 2 → col 39 ≠ 1 → col 31 ≠ 2 → col 15 ≠ 2 → col 3 ≠ 0 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl573 hu a3 a4 a5 a7 a8 a9
    let p1 := of_not_ne (fun hu => cl576 hu a0 p0 a1 a2 a3 a4 a5 a6 a8)
    let p2 := of_not_ne (fun hu => cl571 p1 hu a7 a9)
    let p3 := fun hu => cl234 p2 hu
    let p4 := of_not_ne (fun hu => cl126 hu p3 a6)
    let p5 := fun hu => cl371 hu p4
    let p6 := of_not_ne (fun hu => cl437 p4 a0 a2 hu)
    let p7 := fun hu => cl376 p6 hu
    let p8 := fun hu => cl486 hu p5 p0 p7
    let p9 := of_not_ne (fun hu => cl162 a1 hu p7)
    let p10 := fun hu => cl381 hu p9
    let p11 := fun hu => cl361 hu p6
    let p12 := of_not_ne (fun hu => cl86 hu p0 p11)
    let p13 := fun hu => cl218 hu p12
    let p14 := fun hu => cl558 hu a4 p13
    let p15 := fun hu => cl574 hu p14 a3 a4 a8
    cl102 p8 p10 p15
  have cl578 : col 9 = 1 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl567 hu a0 a1)
    let p1 := fun hu => cl404 p0 hu
    let p2 := fun hu => cl248 hu a1
    let p3 := fun hu => cl305 hu p0
    let p4 := fun hu => cl418 hu
    let p5 := of_not_ne (fun hu => cl54 p3 p4 hu)
    let p6 := fun hu => cl247 hu p5
    let p7 := of_not_ne (fun hu => cl30 p2 hu p6)
    let p8 := fun hu => cl255 p7 hu
    let p9 := of_not_ne (fun hu => cl150 p1 p8 hu)
    let p10 := fun hu => cl289 hu p9
    let p11 := fun hu => cl276 a0 hu
    let p12 := fun hu => cl540 hu
    let p13 := of_not_ne (fun hu => cl166 hu p11 p12)
    let p14 := fun hu => cl242 hu p13
    let p15 := fun hu => cl273 a0 hu
    let p16 := fun hu => cl568 hu p10 p14 p15
    let p17 := fun hu => cl356 hu p0
    let p18 := fun hu => cl427 hu
    let p19 := of_not_ne (fun hu => cl82 p17 p18 hu)
    let p20 := fun hu => cl322 hu p19
    let p21 := fun hu => cl267 a0 hu
    let p22 := fun hu => cl338 a1 hu
    let p23 := fun hu => cl562 hu p20 p21 p22
    let p24 := fun hu => cl417 hu
    let p25 := of_not_ne (fun hu => cl50 p23 p24 hu)
    let p26 := fun hu => cl298 p25 hu
    let p27 := fun hu => cl335 a1 hu
    let p28 := fun hu => cl304 p5 hu
    let p29 := of_not_ne (fun hu => cl110 p27 hu p28)
    let p30 := fun hu => cl387 p29 hu
    let p31 := fun hu => cl355 p19 hu
    let p32 := fun hu => cl572 hu p26 p30 p31 p20 p13 p22
    let p33 := of_not_ne (fun hu => cl6 hu p16 p32)
    let p34 := fun hu => cl170 hu p33
    let p35 := fun hu => cl178 hu p9
    let p36 := of_not_ne (fun hu => cl2 p34 hu p35)
    let p37 := fun hu => cl194 p33 hu
    let p38 := fun hu => cl188 p33 hu
    let p39 := fun hu => cl179 p33 hu
    let p40 := fun hu => cl212 hu p13
    let p41 := of_not_ne (fun hu => cl577 hu p37 p38 p39 p26 p30 p31 p20 p40 p22)
    cl174 p36 p41
  have cl579 : col 32 = 1 → col 33 ≠ 2 → col 0 ≠ 0 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl402 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu p0 a1)
    let p2 := fun hu => cl404 p1 hu
    let p3 := fun hu => cl174 hu a0
    let p4 := of_not_ne (fun hu => cl2 a2 p3 hu)
    let p5 := fun hu => cl178 p4 hu
    let p6 := of_not_ne (fun hu => cl150 p2 hu p5)
    let p7 := fun hu => cl255 hu p6
    let p8 := fun hu => cl305 hu p1
    let p9 := fun hu => cl418 hu
    let p10 := of_not_ne (fun hu => cl54 p8 p9 hu)
    let p11 := fun hu => cl247 hu p10
    cl30 a3 p7 p11
  have cl580 : col 39 = 1 → col 3 ≠ 0 → col 34 ≠ 2 → col 1 = 0 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl387 hu a0
    let p2 := of_not_ne (fun hu => cl110 a4 p1 hu)
    let p3 := fun hu => cl262 hu p2
    let p4 := of_not_ne (fun hu => cl34 hu p0 p3)
    let p5 := fun hu => cl215 hu p4
    let p6 := fun hu => cl558 hu a2 p5
    let p7 := fun hu => cl179 a3 hu
    let p8 := fun hu => cl574 hu p6 p7 a2 a1
    let p9 := fun hu => cl481 hu p6 p5 p8
    let p10 := fun hu => cl237 hu a0
    let p11 := fun hu => cl161 a0 hu
    let p12 := fun hu => cl480 hu p10 p5 p11
    let p13 := of_not_ne (fun hu => cl86 hu p9 p12)
    let p14 := fun hu => cl362 p13 hu
    let p15 := fun hu => cl418 hu
    let p16 := fun hu => cl304 hu p2
    let p17 := of_not_ne (fun hu => cl54 hu p15 p16)
    let p18 := fun hu => cl305 p17 hu
    let p19 := of_not_ne (fun hu => cl564 a3 hu p14 p6 p11 p10 p5 p18)
    let p20 := fun hu => cl225 hu a0
    let p21 := of_not_ne (fun hu => cl18 p5 p20 hu)
    let p22 := fun hu => cl223 p21 hu
    let p23 := of_not_ne (fun hu => cl106 hu p6 p22)
    let p24 := of_not_ne (fun hu => cl436 p23 p7 hu p8)
    cl198 p19 p24
  have cl581 : col 31 ≠ 2 → col 15 ≠ 2 → col 3 ≠ 0 → col 34 ≠ 2 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl194 a4 hu
    let p1 := fun hu => cl188 a4 hu
    let p2 := fun hu => cl179 a4 hu
    let p3 := fun hu => cl335 a5 hu
    let p4 := fun hu => cl580 hu a2 a3 a4 p3
    let p5 := fun hu => cl338 a5 hu
    let p6 := of_not_ne (fun hu => cl577 hu p0 p1 p2 a3 p4 a0 a1 a2 p5)
    let p7 := fun hu => cl174 hu p6
    let p8 := fun hu => cl170 hu a4
    let p9 := fun hu => cl248 hu a5
    let p10 := of_not_ne (fun hu => cl579 p6 hu p8 p9)
    let p11 := fun hu => cl406 p10 hu
    let p12 := fun hu => cl136 hu p10
    let p13 := fun hu => cl479 hu p7 p11 p12
    let p14 := fun hu => cl399 hu p6
    cl126 p13 p14 a0
  have cl582 : col 15 ≠ 2 → col 3 ≠ 0 → col 34 ≠ 2 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl581 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl128 hu p0
    let p2 := fun hu => cl235 hu p0
    let p3 := fun hu => cl440 hu p1 p2
    let p4 := of_not_ne (fun hu => cl62 p3 hu a0)
    let p5 := fun hu => cl228 hu p4
    let p6 := of_not_ne (fun hu => cl22 hu p5 p2)
    let p7 := fun hu => cl335 a4 hu
    let p8 := fun hu => cl580 hu a1 a2 a3 p7
    let p9 := fun hu => cl338 a4 hu
    let p10 := fun hu => cl571 hu p5 a0 p9
    let p11 := of_not_ne (fun hu => cl158 hu p8 p10)
    cl236 p6 p11
  have cl583 : col 15 = 2 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl292 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl278 hu p2
    let p4 := fun hu => cl338 a1 hu
    let p5 := fun hu => cl325 a0 hu
    let p6 := of_not_ne (fun hu => cl142 p4 hu p5)
    let p7 := fun hu => cl282 hu p6
    let p8 := fun hu => cl269 hu a1
    let p9 := fun hu => cl578 hu a1
    let p10 := of_not_ne (fun hu => cl38 p8 p9 hu)
    let p11 := fun hu => cl268 p10 hu
    cl42 p3 p7 p11
  have cl584 : col 39 = 0 → col 5 ≠ 1 → col 2 ≠ 1 → col 39 ≠ 2 → col 26 ≠ 1 → col 1 = 0 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl224 hu a0
    let p1 := fun hu => cl179 a5 hu
    let p2 := of_not_ne (fun hu => cl10 p1 a2 hu)
    let p3 := fun hu => cl202 p2 hu
    let p4 := fun hu => cl481 hu a4 p0 p3
    let p5 := fun hu => cl480 hu a1 p0 a3
    let p6 := of_not_ne (fun hu => cl86 hu p4 p5)
    let p7 := fun hu => cl362 p6 hu
    let p8 := of_not_ne (fun hu => cl564 a5 a2 p7 a4 a3 a1 p0 hu)
    let p9 := fun hu => cl136 p8 hu
    let p10 := fun hu => cl170 hu a5
    let p11 := fun hu => cl579 hu p9 p10 a6
    let p12 := fun hu => cl188 a5 hu
    let p13 := fun hu => cl194 a5 hu
    let p14 := of_not_ne (fun hu => cl102 p7 hu p3)
    let p15 := fun hu => cl381 p14 hu
    let p16 := of_not_ne (fun hu => cl162 p13 p15 hu)
    let p17 := fun hu => cl376 hu p16
    let p18 := fun hu => cl437 hu p11 p12 p17
    cl483 a1 p4 p18 p0 a3 p17
  have cl585 : col 5 ≠ 1 → col 34 ≠ 2 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl583 hu a3
    let p1 := of_not_ne (fun hu => cl582 p0 hu a1 a2 a3)
    let p2 := fun hu => cl209 p1 hu
    let p3 := of_not_ne (fun hu => cl138 p2 hu a1)
    let p4 := fun hu => cl384 hu p3
    let p5 := fun hu => cl435 hu
    let p6 := fun hu => cl335 a3 hu
    let p7 := fun hu => cl206 p1 hu
    let p8 := fun hu => cl191 a2 hu
    let p9 := fun hu => cl212 p1 hu
    let p10 := fun hu => cl540 hu
    let p11 := of_not_ne (fun hu => cl166 p9 hu p10)
    let p12 := fun hu => cl411 hu p11
    let p13 := of_not_ne (fun hu => cl154 p8 p12 hu)
    let p14 := fun hu => cl346 hu p13
    let p15 := of_not_ne (fun hu => cl74 p7 hu p14)
    let p16 := fun hu => cl198 hu p15
    let p17 := fun hu => cl338 a3 hu
    let p18 := fun hu => cl571 hu a0 p0 p17
    let p19 := fun hu => cl248 hu a3
    let p20 := fun hu => cl584 hu a0 p16 p18 p4 a2 p19
    let p21 := of_not_ne (fun hu => cl158 p20 hu p18)
    let p22 := fun hu => cl387 hu p21
    let p23 := of_not_ne (fun hu => cl110 p6 p22 hu)
    let p24 := fun hu => cl262 hu p23
    let p25 := of_not_ne (fun hu => cl34 hu p5 p24)
    let p26 := fun hu => cl215 hu p25
    let p27 := fun hu => cl179 a2 hu
    let p28 := of_not_ne (fun hu => cl10 p27 p16 hu)
    let p29 := fun hu => cl202 p28 hu
    let p30 := fun hu => cl481 hu p4 p26 p29
    let p31 := fun hu => cl480 hu a0 p26 p18
    let p32 := of_not_ne (fun hu => cl86 hu p30 p31)
    let p33 := fun hu => cl418 hu
    let p34 := fun hu => cl304 hu p23
    let p35 := of_not_ne (fun hu => cl54 hu p33 p34)
    let p36 := fun hu => cl305 p35 hu
    let p37 := of_not_ne (fun hu => cl564 a2 p16 hu p4 p18 a0 p26 p36)
    cl362 p32 p37
  have cl586 : col 34 ≠ 2 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl585 hu a0 a1 a2)
    let p1 := fun hu => cl228 p0 hu
    let p2 := fun hu => cl583 hu a2
    let p3 := of_not_ne (fun hu => cl62 hu p1 p2)
    let p4 := fun hu => cl25 p0 hu
    let p5 := of_not_ne (fun hu => cl440 p3 hu p4)
    let p6 := fun hu => cl371 hu p5
    let p7 := fun hu => cl231 p0 hu
    let p8 := fun hu => cl320 p3 hu
    let p9 := fun hu => cl427 hu
    let p10 := of_not_ne (fun hu => cl82 p8 p9 hu)
    let p11 := fun hu => cl358 p10 hu
    let p12 := fun hu => cl170 hu a1
    let p13 := fun hu => cl248 hu a2
    let p14 := fun hu => cl579 hu p11 p12 p13
    let p15 := fun hu => cl188 a1 hu
    let p16 := of_not_ne (fun hu => cl437 p5 p14 p15 hu)
    let p17 := fun hu => cl376 p16 hu
    let p18 := fun hu => cl486 hu p6 p7 p17
    let p19 := fun hu => cl194 a1 hu
    let p20 := of_not_ne (fun hu => cl162 p19 hu p17)
    let p21 := fun hu => cl381 hu p20
    let p22 := fun hu => cl179 a1 hu
    let p23 := of_not_ne (fun hu => cl582 p2 hu a0 a1 a2)
    let p24 := fun hu => cl206 p23 hu
    let p25 := fun hu => cl191 a1 hu
    let p26 := fun hu => cl212 p23 hu
    let p27 := fun hu => cl540 hu
    let p28 := of_not_ne (fun hu => cl166 p26 hu p27)
    let p29 := fun hu => cl411 hu p28
    let p30 := of_not_ne (fun hu => cl154 p25 p29 hu)
    let p31 := fun hu => cl346 hu p30
    let p32 := of_not_ne (fun hu => cl74 p24 hu p31)
    let p33 := fun hu => cl198 hu p32
    let p34 := of_not_ne (fun hu => cl10 p22 p33 hu)
    let p35 := fun hu => cl202 p34 hu
    cl102 p18 p21 p35
  have cl587 : col 1 = 0 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl417 hu
    let p1 := of_not_ne (fun hu => cl586 hu a0 a1)
    let p2 := fun hu => cl298 hu p1
    let p3 := of_not_ne (fun hu => cl50 hu p0 p2)
    let p4 := fun hu => cl583 hu a1
    let p5 := fun hu => cl338 a1 hu
    let p6 := of_not_ne (fun hu => cl562 p3 p4 hu p5)
    let p7 := fun hu => cl204 hu p6
    let p8 := fun hu => cl211 hu p1
    let p9 := of_not_ne (fun hu => cl14 hu p7 p8)
    let p10 := fun hu => cl206 p9 hu
    let p11 := fun hu => cl191 a0 hu
    let p12 := fun hu => cl212 p9 hu
    let p13 := fun hu => cl540 hu
    let p14 := of_not_ne (fun hu => cl166 p12 hu p13)
    let p15 := fun hu => cl411 hu p14
    let p16 := of_not_ne (fun hu => cl154 p11 p15 hu)
    let p17 := fun hu => cl346 hu p16
    let p18 := of_not_ne (fun hu => cl74 p10 hu p17)
    let p19 := fun hu => cl198 hu p18
    let p20 := fun hu => cl342 p18 hu
    let p21 := fun hu => cl385 hu p1
    let p22 := of_not_ne (fun hu => cl106 hu p20 p21)
    let p23 := fun hu => cl377 hu p22
    let p24 := fun hu => cl290 p3 hu
    let p25 := of_not_ne (fun hu => cl62 p24 hu p4)
    let p26 := fun hu => cl228 hu p25
    let p27 := fun hu => cl571 hu p26 p4 p5
    let p28 := fun hu => cl435 hu
    let p29 := fun hu => cl265 hu p1
    let p30 := of_not_ne (fun hu => cl34 hu p28 p29)
    let p31 := fun hu => cl215 hu p30
    let p32 := of_not_ne (fun hu => cl564 a0 p19 p23 p20 p27 p26 p31 hu)
    let p33 := fun hu => cl305 hu p32
    let p34 := fun hu => cl418 hu
    let p35 := fun hu => cl248 hu a1
    let p36 := fun hu => cl584 hu p26 p19 p27 p20 a0 p35
    let p37 := of_not_ne (fun hu => cl158 p36 hu p27)
    let p38 := of_not_ne (fun hu => cl453 p37 p31 hu)
    let p39 := fun hu => cl304 hu p38
    cl54 p33 p34 p39
  have cl588 : col 30 ≠ 0 → col 32 ≠ 1 → col 31 ≠ 2 → col 21 ≠ 1 → col 30 ≠ 1 → col 4 ≠ 0 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl122 a0 a4 hu)
    let p1 := fun hu => cl370 hu p0
    cl575 p1 a5 a6 a1 a3 a0 a2
  have cl589 : col 37 = 2 → col 11 ≠ 1 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl289 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a1 p0)
    let p2 := fun hu => cl284 p1 hu
    let p3 := fun hu => cl248 hu a2
    let p4 := fun hu => cl256 hu a0
    let p5 := of_not_ne (fun hu => cl30 p3 hu p4)
    let p6 := fun hu => cl252 p5 hu
    let p7 := fun hu => cl269 hu a2
    let p8 := fun hu => cl578 hu a2
    let p9 := of_not_ne (fun hu => cl38 p7 p8 hu)
    let p10 := fun hu => cl274 p9 hu
    cl98 p2 p6 p10
  have cl590 : col 21 ≠ 1 → col 32 ≠ 2 → col 31 ≠ 0 → col 30 ≠ 1 → col 4 ≠ 0 → col 5 ≠ 1 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl483 a5 a0 a2 a4 a6 hu)
    let p1 := fun hu => cl370 p0 hu
    let p2 := of_not_ne (fun hu => cl122 hu a3 p1)
    let p3 := fun hu => cl395 p2 hu
    let p4 := fun hu => cl373 p0 hu
    let p5 := of_not_ne (fun hu => cl126 a2 hu p4)
    let p6 := fun hu => cl399 p5 hu
    cl130 p3 p6 a1
  have cl591 : col 1 = 1 → col 26 ≠ 1 → col 39 = 1 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl189 a0 hu
    let p1 := fun hu => cl195 a0 hu
    let p2 := fun hu => cl186 a0 hu
    let p3 := fun hu => cl589 hu p2 a3
    let p4 := fun hu => cl171 hu a0
    let p5 := fun hu => cl418 hu
    let p6 := fun hu => cl335 a3 hu
    let p7 := fun hu => cl387 hu a2
    let p8 := of_not_ne (fun hu => cl110 p6 p7 hu)
    let p9 := fun hu => cl304 hu p8
    let p10 := of_not_ne (fun hu => cl54 hu p5 p9)
    let p11 := fun hu => cl305 p10 hu
    let p12 := fun hu => cl565 hu p3 p4 p11
    let p13 := fun hu => cl479 hu p4 p3 p11
    let p14 := fun hu => cl435 hu
    let p15 := fun hu => cl262 hu p8
    let p16 := of_not_ne (fun hu => cl34 hu p14 p15)
    let p17 := fun hu => cl215 hu p16
    let p18 := fun hu => cl237 hu a2
    let p19 := fun hu => cl161 a2 hu
    let p20 := of_not_ne (fun hu => cl590 hu p12 p13 p0 p17 p18 p19)
    let p21 := of_not_ne (fun hu => cl481 p20 a1 p17 hu)
    let p22 := fun hu => cl382 p21 hu
    let p23 := of_not_ne (fun hu => cl162 hu p1 p22)
    let p24 := fun hu => cl374 hu p23
    let p25 := fun hu => cl360 p20 hu
    let p26 := of_not_ne (fun hu => cl94 p24 p25 hu)
    let p27 := fun hu => cl370 p26 hu
    let p28 := of_not_ne (fun hu => cl122 hu p0 p27)
    let p29 := fun hu => cl395 p28 hu
    let p30 := fun hu => cl373 p26 hu
    let p31 := of_not_ne (fun hu => cl126 p13 hu p30)
    let p32 := fun hu => cl399 p31 hu
    cl130 p29 p32 p12
  have cl592 : col 1 = 2 → col 6 ≠ 1 → col 39 = 1 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl237 hu a2
    let p1 := fun hu => cl184 a0 hu
    let p2 := of_not_ne (fun hu => cl26 hu a1 p1)
    let p3 := fun hu => cl239 p2 hu
    let p4 := fun hu => cl269 hu a3
    let p5 := fun hu => cl578 hu a3
    let p6 := of_not_ne (fun hu => cl38 p4 p5 hu)
    let p7 := fun hu => cl274 p6 hu
    let p8 := of_not_ne (fun hu => cl98 p3 hu p7)
    let p9 := fun hu => cl285 hu p8
    let p10 := fun hu => cl589 hu p9 a3
    let p11 := fun hu => cl418 hu
    let p12 := fun hu => cl335 a3 hu
    let p13 := fun hu => cl387 hu a2
    let p14 := of_not_ne (fun hu => cl110 p12 p13 hu)
    let p15 := fun hu => cl304 hu p14
    let p16 := of_not_ne (fun hu => cl54 hu p11 p15)
    let p17 := fun hu => cl305 p16 hu
    let p18 := of_not_ne (fun hu => cl513 a0 p9 p10 p17 hu)
    let p19 := fun hu => cl128 hu p18
    let p20 := fun hu => cl435 hu
    let p21 := fun hu => cl262 hu p14
    let p22 := of_not_ne (fun hu => cl34 hu p20 p21)
    let p23 := fun hu => cl215 hu p22
    let p24 := fun hu => cl161 a2 hu
    let p25 := fun hu => cl373 hu p18
    let p26 := of_not_ne (fun hu => cl483 p0 hu p19 p23 p24 p25)
    let p27 := fun hu => cl360 p26 hu
    let p28 := of_not_ne (fun hu => cl94 hu p27 p25)
    let p29 := fun hu => cl368 p28 hu
    let p30 := fun hu => cl187 a0 hu
    let p31 := of_not_ne (fun hu => cl46 hu p9 p30)
    let p32 := fun hu => cl287 p31 hu
    let p33 := of_not_ne (fun hu => cl150 p32 hu p10)
    let p34 := fun hu => cl177 hu p33
    let p35 := fun hu => cl172 hu a0
    let p36 := of_not_ne (fun hu => cl2 hu p34 p35)
    let p37 := fun hu => cl173 p36 hu
    let p38 := fun hu => cl400 p18 hu
    let p39 := of_not_ne (fun hu => cl130 p37 hu p38)
    let p40 := fun hu => cl396 hu p39
    let p41 := fun hu => cl190 a0 hu
    cl122 p29 p40 p41
  have cl593 : col 3 = 0 → col 2 ≠ 1 → col 39 = 1 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl587 hu a3
    let p1 := fun hu => cl212 a0 hu
    let p2 := fun hu => cl540 hu
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl243 hu p3
    let p5 := fun hu => cl592 hu p4 a2 a3
    let p6 := of_not_ne (fun hu => cl6 p0 hu p5)
    let p7 := fun hu => cl189 p6 hu
    let p8 := fun hu => cl195 p6 hu
    let p9 := of_not_ne (fun hu => cl591 p6 hu a2 a3)
    let p10 := fun hu => cl206 a0 hu
    let p11 := of_not_ne (fun hu => cl478 p9 p10 a1 hu)
    let p12 := fun hu => cl382 p11 hu
    let p13 := of_not_ne (fun hu => cl162 hu p8 p12)
    let p14 := fun hu => cl374 hu p13
    let p15 := fun hu => cl186 p6 hu
    let p16 := fun hu => cl589 hu p15 a3
    let p17 := fun hu => cl171 hu p6
    let p18 := fun hu => cl418 hu
    let p19 := fun hu => cl335 a3 hu
    let p20 := fun hu => cl387 hu a2
    let p21 := of_not_ne (fun hu => cl110 p19 p20 hu)
    let p22 := fun hu => cl304 hu p21
    let p23 := of_not_ne (fun hu => cl54 hu p18 p22)
    let p24 := fun hu => cl305 p23 hu
    let p25 := fun hu => cl565 hu p16 p17 p24
    let p26 := fun hu => cl479 hu p17 p16 p24
    let p27 := fun hu => cl435 hu
    let p28 := fun hu => cl262 hu p21
    let p29 := of_not_ne (fun hu => cl34 hu p27 p28)
    let p30 := fun hu => cl215 hu p29
    let p31 := fun hu => cl237 hu a2
    let p32 := fun hu => cl161 a2 hu
    let p33 := of_not_ne (fun hu => cl590 hu p25 p26 p7 p30 p31 p32)
    let p34 := fun hu => cl360 p33 hu
    let p35 := of_not_ne (fun hu => cl94 p14 p34 hu)
    let p36 := fun hu => cl370 p35 hu
    let p37 := of_not_ne (fun hu => cl122 hu p7 p36)
    let p38 := fun hu => cl395 p37 hu
    let p39 := fun hu => cl373 p35 hu
    let p40 := of_not_ne (fun hu => cl126 p26 hu p39)
    let p41 := fun hu => cl399 p40 hu
    cl130 p38 p41 p25
  have cl594 : col 34 = 2 → col 3 ≠ 0 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl298 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl583 hu a2
    let p4 := fun hu => cl211 hu a0
    let p5 := of_not_ne (fun hu => cl14 a1 hu p4)
    let p6 := fun hu => cl204 p5 hu
    let p7 := fun hu => cl338 a2 hu
    cl562 p2 p3 p6 p7
  have cl595 : col 2 ≠ 1 → col 39 = 1 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl587 hu a2
    let p1 := fun hu => cl593 hu a0 a1 a2
    let p2 := fun hu => cl594 hu p1 a2
    let p3 := fun hu => cl435 hu
    let p4 := fun hu => cl335 a2 hu
    let p5 := fun hu => cl387 hu a1
    let p6 := of_not_ne (fun hu => cl110 p4 p5 hu)
    let p7 := fun hu => cl262 hu p6
    let p8 := of_not_ne (fun hu => cl34 hu p3 p7)
    let p9 := fun hu => cl215 hu p8
    let p10 := fun hu => cl558 hu p2 p9
    let p11 := fun hu => cl591 hu p10 a1 a2
    let p12 := of_not_ne (fun hu => cl6 p0 p11 hu)
    let p13 := fun hu => cl263 p8 hu
    let p14 := of_not_ne (fun hu => cl138 p13 hu p2)
    let p15 := fun hu => cl210 hu p14
    let p16 := of_not_ne (fun hu => cl14 p1 p15 hu)
    let p17 := fun hu => cl208 p16 hu
    let p18 := of_not_ne (fun hu => cl541 p12 p17 a0 hu)
    let p19 := of_not_ne (fun hu => cl592 p12 hu a1 a2)
    let p20 := fun hu => cl243 p19 hu
    let p21 := fun hu => cl540 hu
    let p22 := of_not_ne (fun hu => cl166 hu p20 p21)
    cl410 p18 p22
  have cl596 : col 39 = 1 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl595 hu a0 a1)
    let p1 := fun hu => cl201 p0 hu
    let p2 := fun hu => cl435 hu
    let p3 := fun hu => cl335 a1 hu
    let p4 := fun hu => cl387 hu a0
    let p5 := of_not_ne (fun hu => cl110 p3 p4 hu)
    let p6 := fun hu => cl262 hu p5
    let p7 := of_not_ne (fun hu => cl34 hu p2 p6)
    let p8 := fun hu => cl263 p7 hu
    let p9 := fun hu => cl587 hu a1
    let p10 := fun hu => cl180 hu p0
    let p11 := of_not_ne (fun hu => cl6 p9 p10 hu)
    let p12 := of_not_ne (fun hu => cl592 p11 hu a0 a1)
    let p13 := fun hu => cl243 p12 hu
    let p14 := fun hu => cl540 hu
    let p15 := of_not_ne (fun hu => cl166 hu p13 p14)
    let p16 := fun hu => cl212 hu p15
    let p17 := fun hu => cl594 hu p16 a1
    let p18 := of_not_ne (fun hu => cl138 p8 hu p17)
    let p19 := fun hu => cl384 hu p18
    let p20 := fun hu => cl11 hu p0
    let p21 := fun hu => cl574 hu p19 p20 p17 p16
    let p22 := of_not_ne (fun hu => cl102 hu p1 p21)
    let p23 := fun hu => cl215 hu p7
    let p24 := fun hu => cl225 hu a0
    let p25 := of_not_ne (fun hu => cl18 p23 p24 hu)
    let p26 := fun hu => cl223 p25 hu
    let p27 := of_not_ne (fun hu => cl106 hu p19 p26)
    cl377 p22 p27
  have cl599 : col 1 = 2 → col 31 ≠ 2 → col 6 ≠ 1 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl248 hu a3
    let p2 := fun hu => cl184 a0 hu
    let p3 := of_not_ne (fun hu => cl26 hu a2 p2)
    let p4 := fun hu => cl239 p3 hu
    let p5 := fun hu => cl269 hu a3
    let p6 := fun hu => cl578 hu a3
    let p7 := of_not_ne (fun hu => cl38 p5 p6 hu)
    let p8 := fun hu => cl274 p7 hu
    let p9 := of_not_ne (fun hu => cl98 p4 hu p8)
    let p10 := fun hu => cl252 hu p9
    let p11 := of_not_ne (fun hu => cl30 p1 p10 hu)
    let p12 := fun hu => cl247 p11 hu
    let p13 := of_not_ne (fun hu => cl54 hu p0 p12)
    let p14 := fun hu => cl285 hu p9
    let p15 := fun hu => cl589 hu p14 a3
    let p16 := of_not_ne (fun hu => cl513 a0 p14 p15 hu a1)
    cl305 p13 p16
  have cl600 : col 31 = 0 → col 6 ≠ 1 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl248 hu a2
    let p1 := fun hu => cl587 hu a2
    let p2 := fun hu => cl128 a0 hu
    let p3 := fun hu => cl599 hu p2 a1 a2
    let p4 := of_not_ne (fun hu => cl6 p1 hu p3)
    let p5 := fun hu => cl171 hu p4
    let p6 := fun hu => cl186 p4 hu
    let p7 := fun hu => cl589 hu p6 a2
    let p8 := of_not_ne (fun hu => cl479 a0 p5 p7 hu)
    let p9 := fun hu => cl404 p8 hu
    let p10 := of_not_ne (fun hu => cl150 p9 hu p7)
    let p11 := fun hu => cl255 hu p10
    let p12 := fun hu => cl305 hu p8
    let p13 := fun hu => cl418 hu
    let p14 := of_not_ne (fun hu => cl54 p12 p13 hu)
    let p15 := fun hu => cl247 hu p14
    cl30 p0 p11 p15
  have cl601 : col 33 = 0 → col 37 ≠ 2 → col 7 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl404 a0 hu
    let p1 := of_not_ne (fun hu => cl150 p0 hu a1)
    let p2 := fun hu => cl255 hu p1
    let p3 := fun hu => cl305 hu a0
    let p4 := fun hu => cl418 hu
    let p5 := of_not_ne (fun hu => cl54 p3 p4 hu)
    let p6 := fun hu => cl247 hu p5
    cl30 a2 p2 p6
  have cl602 : col 31 ≠ 2 → col 30 ≠ 0 → col 32 ≠ 1 → col 1 = 1 → col 31 ≠ 0 → col 39 ≠ 2 → col 26 ≠ 1 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl126 a4 hu a0)
    let p1 := fun hu => cl372 hu p0
    let p2 := fun hu => cl189 a3 hu
    let p3 := of_not_ne (fun hu => cl122 a1 p2 hu)
    let p4 := fun hu => cl370 hu p3
    let p5 := of_not_ne (fun hu => cl94 hu p1 p4)
    let p6 := fun hu => cl374 p5 hu
    let p7 := fun hu => cl195 a3 hu
    let p8 := of_not_ne (fun hu => cl588 a1 a2 a0 hu p2 a7 a5)
    let p9 := of_not_ne (fun hu => cl481 p8 a6 a7 hu)
    let p10 := fun hu => cl382 p9 hu
    cl162 p6 p7 p10
  have cl603 : col 5 ≠ 2 → col 31 ≠ 0 → col 5 ≠ 0 → col 39 ≠ 2 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl22 a2 hu a0)
    let p1 := fun hu => cl440 hu a1 a0
    cl482 p0 p1 a4 a3
  have cl604 : col 1 = 1 → col 3 = 0 → col 26 ≠ 1 → col 4 ≠ 0 → col 17 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl183 a0 hu
    let p1 := fun hu => cl600 hu p0 a4
    let p2 := fun hu => cl596 hu a4
    let p3 := fun hu => cl338 a4 hu
    let p4 := fun hu => cl203 a1 hu
    let p5 := fun hu => cl269 hu a4
    let p6 := fun hu => cl578 hu a4
    let p7 := of_not_ne (fun hu => cl38 p5 p6 hu)
    let p8 := fun hu => cl268 p7 hu
    let p9 := of_not_ne (fun hu => cl42 p4 hu p8)
    let p10 := fun hu => cl282 p9 hu
    let p11 := of_not_ne (fun hu => cl142 p3 p10 hu)
    let p12 := fun hu => cl409 p11 hu
    let p13 := of_not_ne (fun hu => cl158 hu p2 p12)
    let p14 := fun hu => cl236 hu p13
    let p15 := of_not_ne (fun hu => cl603 hu p1 p14 p12 p10)
    let p16 := fun hu => cl235 p15 hu
    let p17 := of_not_ne (fun hu => cl126 p1 hu p16)
    let p18 := fun hu => cl399 p17 hu
    let p19 := of_not_ne (fun hu => cl602 p16 hu p18 a0 p1 p12 a2 a3)
    let p20 := fun hu => cl186 a0 hu
    let p21 := fun hu => cl589 hu p20 a4
    let p22 := fun hu => cl171 hu a0
    let p23 := fun hu => cl248 hu a4
    let p24 := fun hu => cl601 hu p21 p23
    let p25 := fun hu => cl565 hu p21 p22 p24
    let p26 := of_not_ne (fun hu => cl130 hu p18 p25)
    cl395 p19 p26
  have cl605 : col 3 = 0 → col 26 ≠ 1 → col 4 ≠ 0 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl587 hu a3
    let p1 := fun hu => cl604 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => cl6 p0 p1 hu)
    let p3 := fun hu => cl212 a0 hu
    let p4 := fun hu => cl539 a2 hu
    let p5 := of_not_ne (fun hu => cl166 p3 hu p4)
    let p6 := fun hu => cl243 hu p5
    let p7 := of_not_ne (fun hu => cl599 p2 hu p6 a3)
    let p8 := fun hu => cl235 hu p7
    let p9 := fun hu => cl600 hu p6 a3
    let p10 := fun hu => cl338 a3 hu
    let p11 := fun hu => cl203 a0 hu
    let p12 := fun hu => cl269 hu a3
    let p13 := fun hu => cl578 hu a3
    let p14 := of_not_ne (fun hu => cl38 p12 p13 hu)
    let p15 := fun hu => cl268 p14 hu
    let p16 := of_not_ne (fun hu => cl42 p11 hu p15)
    let p17 := fun hu => cl282 p16 hu
    let p18 := of_not_ne (fun hu => cl142 p10 p17 hu)
    let p19 := fun hu => cl409 p18 hu
    let p20 := of_not_ne (fun hu => cl603 p8 p9 hu p19 p17)
    let p21 := fun hu => cl596 hu a3
    let p22 := of_not_ne (fun hu => cl158 hu p21 p19)
    cl236 p20 p22
  have cl606 : col 1 = 2 → col 31 ≠ 2 → col 34 ≠ 2 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl596 hu a3
    let p1 := fun hu => cl583 hu a3
    let p2 := fun hu => cl338 a3 hu
    let p3 := fun hu => cl572 a0 a2 p0 a1 p1 hu p2
    let p4 := of_not_ne (fun hu => cl599 a0 a1 hu a3)
    let p5 := fun hu => cl243 p4 hu
    let p6 := fun hu => cl540 hu
    cl166 p3 p5 p6
  have cl607 : col 31 ≠ 2 → col 31 ≠ 0 → col 26 ≠ 1 → col 4 ≠ 0 → col 17 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl126 a1 hu a0)
    let p1 := fun hu => cl399 p0 hu
    let p2 := fun hu => cl587 hu a4
    let p3 := fun hu => cl605 hu a2 a3 a4
    let p4 := fun hu => cl594 hu p3 a4
    let p5 := fun hu => cl606 hu a0 p4 a4
    let p6 := of_not_ne (fun hu => cl6 p2 hu p5)
    let p7 := fun hu => cl234 hu p0
    let p8 := fun hu => cl583 hu a4
    let p9 := fun hu => cl338 a4 hu
    let p10 := fun hu => cl571 hu p7 p8 p9
    let p11 := of_not_ne (fun hu => cl602 a0 hu p1 p6 a1 p10 a2 a3)
    let p12 := fun hu => cl395 p11 hu
    let p13 := fun hu => cl186 p6 hu
    let p14 := fun hu => cl589 hu p13 a4
    let p15 := fun hu => cl171 hu p6
    let p16 := fun hu => cl248 hu a4
    let p17 := fun hu => cl601 hu p14 p16
    let p18 := fun hu => cl565 hu p14 p15 p17
    cl130 p12 p1 p18
  have cl608 : col 31 ≠ 0 → col 26 ≠ 1 → col 4 ≠ 0 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl607 hu a0 a1 a2 a3)
    let p1 := fun hu => cl235 hu p0
    let p2 := fun hu => cl440 hu a0 p1
    let p3 := fun hu => cl583 hu a3
    let p4 := of_not_ne (fun hu => cl62 p2 hu p3)
    let p5 := fun hu => cl228 hu p4
    let p6 := fun hu => cl338 a3 hu
    let p7 := fun hu => cl571 hu p5 p3 p6
    let p8 := fun hu => cl324 p4 hu
    let p9 := of_not_ne (fun hu => cl603 p1 a0 hu p7 p8)
    let p10 := fun hu => cl596 hu a3
    let p11 := of_not_ne (fun hu => cl158 hu p10 p7)
    cl236 p9 p11
  have cl609 : col 26 ≠ 1 → col 4 ≠ 0 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl587 hu a2
    let p1 := of_not_ne (fun hu => cl608 hu a0 a1 a2)
    let p2 := fun hu => cl128 p1 hu
    let p3 := fun hu => cl605 hu a0 a1 a2
    let p4 := fun hu => cl594 hu p3 a2
    let p5 := fun hu => cl606 hu p2 p4 a2
    let p6 := of_not_ne (fun hu => cl6 p0 hu p5)
    let p7 := of_not_ne (fun hu => cl600 p1 hu a2)
    cl183 p6 p7
  have cl610 : col 4 ≠ 0 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl587 hu a1
    let p1 := of_not_ne (fun hu => cl609 hu a0 a1)
    let p2 := of_not_ne (fun hu => cl558 p1 hu a0)
    let p3 := of_not_ne (fun hu => cl594 p2 hu a1)
    let p4 := fun hu => cl212 p3 hu
    let p5 := fun hu => cl539 a0 hu
    let p6 := of_not_ne (fun hu => cl166 p4 hu p5)
    let p7 := fun hu => cl243 hu p6
    let p8 := fun hu => cl600 hu p7 a1
    let p9 := fun hu => cl596 hu a1
    let p10 := fun hu => cl222 hu p1
    let p11 := of_not_ne (fun hu => cl18 a0 p10 hu)
    let p12 := fun hu => cl226 p11 hu
    let p13 := of_not_ne (fun hu => cl158 hu p9 p12)
    let p14 := fun hu => cl236 hu p13
    let p15 := fun hu => cl203 p3 hu
    let p16 := fun hu => cl269 hu a1
    let p17 := fun hu => cl578 hu a1
    let p18 := of_not_ne (fun hu => cl38 p16 p17 hu)
    let p19 := fun hu => cl268 p18 hu
    let p20 := of_not_ne (fun hu => cl42 p15 hu p19)
    let p21 := fun hu => cl282 p20 hu
    let p22 := of_not_ne (fun hu => cl603 hu p8 p14 p12 p21)
    let p23 := fun hu => cl235 p22 hu
    let p24 := fun hu => cl599 hu p23 p7 a1
    let p25 := of_not_ne (fun hu => cl6 p0 hu p24)
    let p26 := fun hu => cl195 p25 hu
    let p27 := fun hu => cl206 p3 hu
    let p28 := fun hu => cl180 p25 hu
    let p29 := of_not_ne (fun hu => cl478 p1 p27 p28 hu)
    let p30 := fun hu => cl382 p29 hu
    let p31 := of_not_ne (fun hu => cl162 hu p26 p30)
    let p32 := fun hu => cl374 hu p31
    let p33 := of_not_ne (fun hu => cl126 p8 hu p23)
    let p34 := fun hu => cl372 hu p33
    let p35 := of_not_ne (fun hu => cl94 p32 p34 hu)
    let p36 := fun hu => cl399 p33 hu
    let p37 := fun hu => cl186 p25 hu
    let p38 := fun hu => cl589 hu p37 a1
    let p39 := fun hu => cl171 hu p25
    let p40 := fun hu => cl248 hu a1
    let p41 := fun hu => cl601 hu p38 p40
    let p42 := fun hu => cl565 hu p38 p39 p41
    let p43 := of_not_ne (fun hu => cl130 hu p36 p42)
    let p44 := fun hu => cl395 hu p43
    let p45 := fun hu => cl189 p25 hu
    let p46 := of_not_ne (fun hu => cl122 p44 p45 hu)
    cl370 p35 p46
  have cl611 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl587 hu a0
    let p1 := of_not_ne (fun hu => cl610 hu a0)
    let p2 := fun hu => cl224 p1 hu
    let p3 := fun hu => cl596 hu a0
    let p4 := of_not_ne (fun hu => cl158 p2 p3 hu)
    let p5 := fun hu => cl583 hu a0
    let p6 := fun hu => cl338 a0 hu
    let p7 := of_not_ne (fun hu => cl571 p4 hu p5 p6)
    let p8 := fun hu => cl228 p7 hu
    let p9 := of_not_ne (fun hu => cl62 hu p8 p5)
    let p10 := fun hu => cl238 hu p4
    let p11 := of_not_ne (fun hu => cl440 p9 hu p10)
    let p12 := of_not_ne (fun hu => cl600 p11 hu a0)
    let p13 := fun hu => cl183 hu p12
    let p14 := fun hu => cl128 p11 hu
    let p15 := fun hu => cl215 p1 hu
    let p16 := fun hu => cl435 hu
    let p17 := of_not_ne (fun hu => cl34 p15 p16 hu)
    let p18 := fun hu => cl265 p17 hu
    let p19 := fun hu => cl606 hu p14 p18 a0
    cl6 p0 p13 p19
  have cl612 : col 39 = 2 → col 41 = 0 → col 1 = 2 → col 34 ≠ 2 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl161 hu a0
    let p1 := fun hu => cl238 hu a0
    let p2 := of_not_ne (fun hu => cl450 a4 hu p1)
    let p3 := fun hu => cl64 p2 hu
    let p4 := fun hu => cl323 p2 hu
    cl572 a2 a3 p0 a5 p3 a1 p4
  have cl613 : col 17 = 1 → col 6 = 1 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl243 a1 hu
    let p1 := fun hu => cl540 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl275 hu p2
    let p4 := fun hu => cl270 hu a0
    let p5 := of_not_ne (fun hu => cl38 p3 p4 hu)
    let p6 := fun hu => cl249 hu a0
    let p7 := of_not_ne (fun hu => cl30 hu p6 a2)
    let p8 := fun hu => cl251 p7 hu
    let p9 := fun hu => cl240 a1 hu
    let p10 := of_not_ne (fun hu => cl98 p8 p9 hu)
    cl274 p5 p10
  have cl614 : col 6 = 1 → col 1 = 2 → col 10 ≠ 2 → col 4 = 0 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl224 a3 hu
    let p1 := fun hu => cl243 a0 hu
    let p2 := fun hu => cl540 hu
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl215 a3 hu
    let p5 := fun hu => cl435 hu
    let p6 := of_not_ne (fun hu => cl34 p4 p5 hu)
    let p7 := fun hu => cl265 p6 hu
    let p8 := fun hu => cl612 hu p3 a1 p7 a4 a5
    let p9 := of_not_ne (fun hu => cl158 p0 hu p8)
    let p10 := fun hu => cl408 hu p9
    let p11 := fun hu => cl611 hu
    let p12 := fun hu => cl262 p6 hu
    let p13 := fun hu => cl446 hu p11 p12
    let p14 := fun hu => cl613 hu a0 p13
    let p15 := of_not_ne (fun hu => cl70 p11 p14 hu)
    let p16 := fun hu => cl340 p15 hu
    let p17 := of_not_ne (fun hu => cl142 hu p10 p16)
    let p18 := fun hu => cl281 hu p17
    let p19 := fun hu => cl275 hu p3
    let p20 := fun hu => cl271 hu p15
    let p21 := of_not_ne (fun hu => cl38 p19 hu p20)
    let p22 := fun hu => cl267 p21 hu
    cl42 p18 p22 a2
  have cl615 : col 1 = 2 → col 26 = 1 → col 4 = 0 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl20 a2 hu
    let p1 := of_not_ne (fun hu => cl438 a1 hu p0)
    let p2 := fun hu => cl296 hu p1
    let p3 := fun hu => cl417 hu
    let p4 := of_not_ne (fun hu => cl50 p2 p3 hu)
    let p5 := fun hu => cl280 hu p4
    let p6 := fun hu => cl614 hu a0 p5 a2 a3 a4
    let p7 := fun hu => cl184 a0 hu
    let p8 := of_not_ne (fun hu => cl26 hu p6 p7)
    let p9 := fun hu => cl242 p8 hu
    let p10 := fun hu => cl536 p1 hu
    let p11 := of_not_ne (fun hu => cl166 p9 hu p10)
    let p12 := fun hu => cl411 hu p11
    let p13 := fun hu => cl193 a0 hu
    let p14 := of_not_ne (fun hu => cl154 hu p12 p13)
    let p15 := fun hu => cl344 hu p14
    let p16 := fun hu => cl342 hu a1
    let p17 := fun hu => cl209 hu p1
    let p18 := fun hu => cl213 hu p11
    let p19 := of_not_ne (fun hu => cl14 p17 p18 hu)
    let p20 := fun hu => cl208 p19 hu
    cl74 p15 p16 p20
  have cl616 : col 24 ≠ 0 → col 37 ≠ 1 → col 24 ≠ 2 → col 11 ≠ 0 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl98 a0 hu a2)
    let p1 := fun hu => cl285 hu p0
    let p2 := of_not_ne (fun hu => cl46 a3 p1 hu)
    let p3 := of_not_ne (fun hu => cl451 hu a4 a1 a0 p1)
    cl289 p2 p3
  have cl617 : col 24 = 0 → col 9 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl611 hu
    let p1 := fun hu => cl251 hu a0
    let p2 := of_not_ne (fun hu => cl30 p1 hu a2)
    let p3 := fun hu => cl249 p2 hu
    let p4 := fun hu => cl272 hu a0
    let p5 := of_not_ne (fun hu => cl38 p4 a1 hu)
    let p6 := fun hu => cl271 p5 hu
    cl70 p0 p3 p6
  have cl618 : col 9 ≠ 1 → col 24 ≠ 2 → col 1 = 0 → col 10 ≠ 2 → col 4 = 0 → col 31 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl218 a4 hu
    let p1 := fun hu => cl371 hu a5
    let p2 := fun hu => cl188 a2 hu
    let p3 := fun hu => cl398 a5 hu
    let p4 := fun hu => cl170 hu a2
    let p5 := fun hu => cl587 a2 hu
    let p6 := fun hu => cl215 a4 hu
    let p7 := fun hu => cl435 hu
    let p8 := of_not_ne (fun hu => cl34 p6 p7 hu)
    let p9 := fun hu => cl262 p8 hu
    let p10 := fun hu => cl446 hu p5 p9
    let p11 := fun hu => cl617 hu a0 p10
    let p12 := fun hu => cl185 a2 hu
    let p13 := of_not_ne (fun hu => cl616 p11 hu a1 p12 p10)
    let p14 := fun hu => cl177 hu p13
    let p15 := of_not_ne (fun hu => cl2 p4 p14 hu)
    let p16 := fun hu => cl175 p15 hu
    let p17 := of_not_ne (fun hu => cl130 p3 hu p16)
    let p18 := fun hu => cl396 hu p17
    let p19 := of_not_ne (fun hu => cl122 p2 p18 hu)
    let p20 := fun hu => cl370 hu p19
    let p21 := of_not_ne (fun hu => cl94 p1 hu p20)
    let p22 := fun hu => cl360 hu p21
    let p23 := of_not_ne (fun hu => cl86 p0 p22 hu)
    let p24 := fun hu => cl232 hu p23
    let p25 := of_not_ne (fun hu => cl450 a5 hu p24)
    let p26 := fun hu => cl323 p25 hu
    let p27 := fun hu => cl224 a4 hu
    let p28 := fun hu => cl233 hu a5
    let p29 := of_not_ne (fun hu => cl22 p28 hu p24)
    let p30 := fun hu => cl237 p29 hu
    let p31 := of_not_ne (fun hu => cl158 p27 p30 hu)
    let p32 := fun hu => cl409 hu p31
    let p33 := of_not_ne (fun hu => cl142 p26 hu p32)
    let p34 := fun hu => cl282 hu p33
    let p35 := of_not_ne (fun hu => cl42 hu p34 a3)
    let p36 := fun hu => cl266 hu p35
    let p37 := fun hu => cl339 hu p33
    let p38 := of_not_ne (fun hu => cl70 p5 p37 hu)
    let p39 := fun hu => cl271 hu p38
    cl38 p36 a0 p39
  have cl619 : col 24 ≠ 2 → col 1 = 0 → col 34 = 0 → col 4 = 0 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl353 hu a4
    let p1 := fun hu => cl427 hu
    let p2 := of_not_ne (fun hu => cl82 p0 p1 hu)
    let p3 := fun hu => cl358 p2 hu
    let p4 := fun hu => cl170 hu a1
    let p5 := fun hu => cl296 hu a2
    let p6 := fun hu => cl417 hu
    let p7 := of_not_ne (fun hu => cl50 p5 p6 hu)
    let p8 := fun hu => cl280 hu p7
    let p9 := of_not_ne (fun hu => cl618 hu a0 a1 p8 a3 a4)
    let p10 := fun hu => cl273 p9 hu
    let p11 := of_not_ne (fun hu => cl98 hu p10 a0)
    let p12 := fun hu => cl251 hu p11
    let p13 := fun hu => cl579 hu p3 p4 p12
    let p14 := fun hu => cl194 a1 hu
    let p15 := fun hu => cl188 a1 hu
    let p16 := fun hu => cl179 a1 hu
    let p17 := fun hu => cl140 a2 hu
    let p18 := fun hu => cl267 p9 hu
    let p19 := of_not_ne (fun hu => cl42 hu p18 p8)
    let p20 := fun hu => cl281 p19 hu
    let p21 := fun hu => cl587 a1 hu
    let p22 := fun hu => cl270 p9 hu
    let p23 := of_not_ne (fun hu => cl70 p21 p22 hu)
    let p24 := fun hu => cl340 p23 hu
    let p25 := of_not_ne (fun hu => cl142 p20 hu p24)
    let p26 := fun hu => cl408 p25 hu
    let p27 := fun hu => cl292 p7 hu
    let p28 := fun hu => cl209 hu a2
    cl577 p13 p14 p15 p16 p17 p26 a5 p27 p28 p20
  have cl620 : col 1 = 0 → col 34 = 0 → col 4 = 0 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl170 hu a0
    let p1 := fun hu => cl194 a0 hu
    let p2 := fun hu => cl188 a0 hu
    let p3 := fun hu => cl179 a0 hu
    let p4 := fun hu => cl140 a1 hu
    let p5 := fun hu => cl182 a0 hu
    let p6 := of_not_ne (fun hu => cl619 hu a0 a1 a2 a3 a4)
    let p7 := fun hu => cl241 hu p6
    let p8 := of_not_ne (fun hu => cl26 p5 hu p7)
    let p9 := fun hu => cl243 p8 hu
    let p10 := fun hu => cl536 a1 hu
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl275 hu p11
    let p13 := fun hu => cl274 hu p6
    let p14 := of_not_ne (fun hu => cl38 p12 hu p13)
    let p15 := fun hu => cl267 p14 hu
    let p16 := fun hu => cl296 hu a1
    let p17 := fun hu => cl417 hu
    let p18 := of_not_ne (fun hu => cl50 p16 p17 hu)
    let p19 := fun hu => cl280 hu p18
    let p20 := of_not_ne (fun hu => cl42 hu p15 p19)
    let p21 := fun hu => cl281 p20 hu
    let p22 := fun hu => cl587 a0 hu
    let p23 := fun hu => cl253 hu p6
    let p24 := fun hu => cl613 hu p8 p23
    let p25 := of_not_ne (fun hu => cl70 p22 p24 hu)
    let p26 := fun hu => cl340 p25 hu
    let p27 := of_not_ne (fun hu => cl142 p21 hu p26)
    let p28 := fun hu => cl408 p27 hu
    let p29 := fun hu => cl292 p18 hu
    let p30 := fun hu => cl209 hu a1
    let p31 := of_not_ne (fun hu => cl577 hu p1 p2 p3 p4 p28 a4 p29 p30 p21)
    let p32 := fun hu => cl174 hu p31
    let p33 := of_not_ne (fun hu => cl2 p0 p32 hu)
    let p34 := fun hu => cl353 hu a3
    let p35 := fun hu => cl427 hu
    let p36 := of_not_ne (fun hu => cl82 p34 p35 hu)
    let p37 := fun hu => cl358 p36 hu
    let p38 := of_not_ne (fun hu => cl579 p31 p37 p0 hu)
    let p39 := fun hu => cl254 p38 hu
    let p40 := fun hu => cl185 a0 hu
    let p41 := fun hu => cl286 hu p6
    let p42 := of_not_ne (fun hu => cl46 p40 hu p41)
    let p43 := fun hu => cl288 p42 hu
    let p44 := of_not_ne (fun hu => cl150 p39 p43 hu)
    cl178 p33 p44
  have cl621 : col 24 = 2 → col 1 = 1 → col 10 ≠ 2 → col 3 ≠ 0 → col 25 ≠ 1 → col 18 ≠ 1 → col 4 = 0 → col 31 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl218 a6 hu
    let p1 := fun hu => cl371 hu a7
    let p2 := fun hu => cl286 hu a0
    let p3 := fun hu => cl101 hu a0
    let p4 := of_not_ne (fun hu => cl568 a1 p2 hu p3)
    let p5 := fun hu => cl242 p4 hu
    let p6 := fun hu => cl540 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl213 hu p7
    let p9 := of_not_ne (fun hu => cl14 a3 p8 hu)
    let p10 := fun hu => cl208 p9 hu
    let p11 := of_not_ne (fun hu => cl74 hu a5 p10)
    let p12 := fun hu => cl197 hu p11
    let p13 := fun hu => cl180 a1 hu
    let p14 := of_not_ne (fun hu => cl10 p12 p13 hu)
    let p15 := fun hu => cl202 p14 hu
    let p16 := of_not_ne (fun hu => cl102 hu a4 p15)
    let p17 := fun hu => cl380 p16 hu
    let p18 := fun hu => cl195 a1 hu
    let p19 := of_not_ne (fun hu => cl162 p17 p18 hu)
    let p20 := fun hu => cl376 hu p19
    let p21 := of_not_ne (fun hu => cl94 p1 hu p20)
    let p22 := fun hu => cl360 hu p21
    let p23 := of_not_ne (fun hu => cl86 p0 p22 hu)
    let p24 := fun hu => cl232 hu p23
    let p25 := of_not_ne (fun hu => cl450 a7 hu p24)
    let p26 := fun hu => cl323 p25 hu
    let p27 := fun hu => cl276 hu p7
    let p28 := fun hu => cl274 hu a0
    let p29 := of_not_ne (fun hu => cl38 hu p27 p28)
    let p30 := fun hu => cl266 p29 hu
    let p31 := of_not_ne (fun hu => cl42 p30 hu a2)
    let p32 := fun hu => cl282 p31 hu
    let p33 := of_not_ne (fun hu => cl142 p26 p32 hu)
    let p34 := fun hu => cl224 a6 hu
    let p35 := fun hu => cl233 hu a7
    let p36 := of_not_ne (fun hu => cl22 p35 hu p24)
    let p37 := fun hu => cl237 p36 hu
    let p38 := of_not_ne (fun hu => cl158 p34 p37 hu)
    cl409 p33 p38
  have cl622 : col 35 = 1 → col 9 ≠ 1 → col 10 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl282 hu a0
    let p1 := of_not_ne (fun hu => cl42 hu p0 a2)
    let p2 := fun hu => cl266 hu p1
    let p3 := fun hu => cl611 hu
    let p4 := fun hu => cl339 hu a0
    let p5 := of_not_ne (fun hu => cl70 p3 p4 hu)
    let p6 := fun hu => cl271 hu p5
    cl38 p2 a1 p6
  have cl623 : col 18 = 2 → col 38 ≠ 1 → col 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl346 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu a1 p0)
    let p2 := fun hu => cl410 p1 hu
    let p3 := fun hu => cl208 hu a0
    let p4 := of_not_ne (fun hu => cl14 a2 hu p3)
    let p5 := fun hu => cl213 p4 hu
    let p6 := fun hu => cl540 hu
    cl166 p2 p5 p6
  have cl624 : col 26 = 1 → col 4 = 0 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl20 a1 hu
    let p1 := of_not_ne (fun hu => cl438 a0 hu p0)
    let p2 := fun hu => cl620 hu p1 a1 a2 a3
    let p3 := fun hu => cl615 hu a0 a1 a2 a3
    let p4 := of_not_ne (fun hu => cl6 p2 hu p3)
    let p5 := fun hu => cl218 a1 hu
    let p6 := fun hu => cl371 hu a2
    let p7 := fun hu => cl378 hu a0
    let p8 := fun hu => cl342 hu a0
    let p9 := fun hu => cl192 p4 hu
    let p10 := fun hu => cl209 hu p1
    let p11 := fun hu => cl623 hu p9 p10
    let p12 := of_not_ne (fun hu => cl74 hu p8 p11)
    let p13 := fun hu => cl197 hu p12
    let p14 := fun hu => cl180 p4 hu
    let p15 := of_not_ne (fun hu => cl10 p13 p14 hu)
    let p16 := fun hu => cl202 p15 hu
    let p17 := of_not_ne (fun hu => cl102 hu p7 p16)
    let p18 := fun hu => cl380 p17 hu
    let p19 := fun hu => cl195 p4 hu
    let p20 := of_not_ne (fun hu => cl162 p18 p19 hu)
    let p21 := fun hu => cl376 hu p20
    let p22 := of_not_ne (fun hu => cl94 p6 hu p21)
    let p23 := fun hu => cl360 hu p22
    let p24 := of_not_ne (fun hu => cl86 p5 p23 hu)
    let p25 := fun hu => cl232 hu p24
    let p26 := of_not_ne (fun hu => cl450 a2 hu p25)
    let p27 := fun hu => cl323 p26 hu
    let p28 := fun hu => cl224 a1 hu
    let p29 := fun hu => cl233 hu a2
    let p30 := of_not_ne (fun hu => cl22 p29 hu p25)
    let p31 := fun hu => cl237 p30 hu
    let p32 := of_not_ne (fun hu => cl158 p28 p31 hu)
    let p33 := fun hu => cl409 hu p32
    let p34 := of_not_ne (fun hu => cl142 p27 hu p33)
    let p35 := fun hu => cl296 hu p1
    let p36 := fun hu => cl417 hu
    let p37 := of_not_ne (fun hu => cl50 p35 p36 hu)
    let p38 := fun hu => cl280 hu p37
    let p39 := of_not_ne (fun hu => cl622 p34 hu p38)
    let p40 := fun hu => cl273 p39 hu
    let p41 := fun hu => cl621 hu p4 p38 p10 p7 p8 a1 a2
    let p42 := of_not_ne (fun hu => cl98 hu p40 p41)
    let p43 := fun hu => cl239 hu p42
    let p44 := of_not_ne (fun hu => cl568 p4 hu p43 p40)
    let p45 := of_not_ne (fun hu => cl542 p4 a2 hu p39)
    let p46 := fun hu => cl251 hu p42
    let p47 := of_not_ne (fun hu => cl601 p45 hu p46)
    cl289 p44 p47
  have cl625 : col 9 = 1 → col 1 = 1 → col 31 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl542 a1 a2 hu a0)
    let p1 := fun hu => cl276 a0 hu
    let p2 := fun hu => cl540 hu
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl242 hu p3
    let p5 := fun hu => cl273 a0 hu
    let p6 := of_not_ne (fun hu => cl568 a1 hu p4 p5)
    let p7 := fun hu => cl289 p6 hu
    let p8 := of_not_ne (fun hu => cl601 p0 p7 hu)
    let p9 := fun hu => cl183 a1 hu
    let p10 := of_not_ne (fun hu => cl26 p4 p9 hu)
    let p11 := fun hu => cl241 p10 hu
    let p12 := of_not_ne (fun hu => cl98 hu p5 p11)
    cl251 p8 p12
  have cl626 : col 21 = 1 → col 40 ≠ 1 → col 25 ≠ 2 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl363 a0 hu
    let p1 := of_not_ne (fun hu => cl102 hu p0 a2)
    let p2 := fun hu => cl380 p1 hu
    let p3 := fun hu => cl360 a0 hu
    let p4 := of_not_ne (fun hu => cl94 a3 p3 hu)
    let p5 := fun hu => cl376 p4 hu
    cl162 p2 a1 p5
  have cl627 : col 1 = 1 → col 25 ≠ 2 → col 39 ≠ 0 → col 21 ≠ 0 → col 31 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl195 a0 hu
    let p1 := fun hu => cl371 hu a4
    let p2 := fun hu => cl626 hu p0 a1 p1
    let p3 := of_not_ne (fun hu => cl86 a3 p2 hu)
    let p4 := fun hu => cl232 hu p3
    let p5 := of_not_ne (fun hu => cl450 a4 hu p4)
    let p6 := fun hu => cl323 p5 hu
    let p7 := fun hu => cl625 hu a0 a4
    let p8 := fun hu => cl290 hu p5
    let p9 := fun hu => cl417 hu
    let p10 := of_not_ne (fun hu => cl50 p8 p9 hu)
    let p11 := fun hu => cl280 hu p10
    let p12 := fun hu => cl622 hu p7 p11
    let p13 := fun hu => cl233 hu a4
    let p14 := of_not_ne (fun hu => cl22 p13 hu p4)
    let p15 := fun hu => cl237 p14 hu
    let p16 := of_not_ne (fun hu => cl158 a2 p15 hu)
    let p17 := fun hu => cl409 hu p16
    cl142 p6 p12 p17
  have cl628 : col 21 ≠ 1 → col 1 ≠ 1 → col 26 ≠ 1 → col 34 ≠ 2 → col 39 ≠ 0 → col 21 ≠ 0 → col 4 ≠ 2 → col 31 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl371 hu a7
    let p1 := of_not_ne (fun hu => cl86 a5 a0 hu)
    let p2 := fun hu => cl232 hu p1
    let p3 := of_not_ne (fun hu => cl450 a7 hu p2)
    let p4 := fun hu => cl323 p3 hu
    let p5 := fun hu => cl233 hu a7
    let p6 := of_not_ne (fun hu => cl22 p5 hu p2)
    let p7 := fun hu => cl237 p6 hu
    let p8 := of_not_ne (fun hu => cl158 a4 p7 hu)
    let p9 := fun hu => cl409 hu p8
    let p10 := of_not_ne (fun hu => cl142 p4 hu p9)
    let p11 := fun hu => cl290 hu p3
    let p12 := fun hu => cl417 hu
    let p13 := of_not_ne (fun hu => cl50 p11 p12 hu)
    let p14 := fun hu => cl280 hu p13
    let p15 := of_not_ne (fun hu => cl622 p10 hu p14)
    let p16 := fun hu => cl276 p15 hu
    let p17 := fun hu => cl510 p3 hu
    let p18 := of_not_ne (fun hu => cl166 hu p16 p17)
    let p19 := fun hu => cl560 hu a2 a3 a0 p0 p18
    let p20 := of_not_ne (fun hu => cl6 hu a1 p19)
    let p21 := fun hu => cl185 p20 hu
    let p22 := fun hu => cl188 p20 hu
    let p23 := fun hu => cl361 p1 hu
    let p24 := of_not_ne (fun hu => cl437 a7 hu p22 p23)
    let p25 := fun hu => cl353 hu a7
    let p26 := fun hu => cl427 hu
    let p27 := of_not_ne (fun hu => cl82 p25 p26 hu)
    let p28 := fun hu => cl358 p27 hu
    let p29 := fun hu => cl170 hu p20
    let p30 := of_not_ne (fun hu => cl579 p24 p28 p29 hu)
    let p31 := fun hu => cl251 p30 hu
    let p32 := fun hu => cl273 p15 hu
    let p33 := of_not_ne (fun hu => cl98 p31 p32 hu)
    let p34 := fun hu => cl286 hu p33
    let p35 := of_not_ne (fun hu => cl46 p21 hu p34)
    let p36 := of_not_ne (fun hu => cl543 p3 p9 p2 a5 a6 hu p15)
    let p37 := fun hu => cl404 p36 hu
    let p38 := fun hu => cl174 hu p24
    let p39 := of_not_ne (fun hu => cl2 p29 p38 hu)
    let p40 := fun hu => cl178 p39 hu
    let p41 := of_not_ne (fun hu => cl150 p37 hu p40)
    cl288 p35 p41
  have cl629 : col 9 = 1 → col 35 ≠ 1 → col 26 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl578 a0 hu
    let p2 := fun hu => cl270 a0 hu
    let p3 := of_not_ne (fun hu => cl70 p1 p2 hu)
    let p4 := fun hu => cl340 p3 hu
    let p5 := of_not_ne (fun hu => cl142 hu a1 p4)
    let p6 := fun hu => cl281 hu p5
    let p7 := fun hu => cl267 a0 hu
    let p8 := of_not_ne (fun hu => cl42 p6 p7 hu)
    let p9 := fun hu => cl280 p8 hu
    let p10 := of_not_ne (fun hu => cl50 hu p0 p9)
    let p11 := fun hu => cl296 p10 hu
    let p12 := fun hu => cl276 a0 hu
    let p13 := fun hu => cl540 hu
    let p14 := of_not_ne (fun hu => cl166 hu p12 p13)
    let p15 := fun hu => cl212 hu p14
    let p16 := fun hu => cl205 hu p8
    let p17 := of_not_ne (fun hu => cl14 p15 hu p16)
    let p18 := fun hu => cl207 p17 hu
    cl439 p11 a2 p18 a3 p16
  have cl630 : col 10 = 2 → col 9 ≠ 1 → col 30 ≠ 2 → col 40 = 1 → col 1 ≠ 1 → col 25 ≠ 2 → col 7 ≠ 2 → col 26 ≠ 0 → col 4 ≠ 2 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl280 a0 hu
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl296 p2 hu
    let p4 := fun hu => cl205 hu a0
    let p5 := of_not_ne (fun hu => cl439 p3 a7 hu a8 p4)
    let p6 := fun hu => cl381 hu a3
    let p7 := of_not_ne (fun hu => cl102 hu p6 a5)
    let p8 := fun hu => cl200 hu p7
    let p9 := of_not_ne (fun hu => cl505 p5 a4 p8 hu)
    let p10 := fun hu => cl193 hu p9
    let p11 := of_not_ne (fun hu => cl6 hu a4 p10)
    let p12 := fun hu => cl170 hu p11
    let p13 := fun hu => cl617 hu a1 a6
    let p14 := fun hu => cl182 p11 hu
    let p15 := fun hu => cl268 hu a0
    let p16 := of_not_ne (fun hu => cl38 hu a1 p15)
    let p17 := fun hu => cl275 p16 hu
    let p18 := fun hu => cl540 hu
    let p19 := of_not_ne (fun hu => cl166 p17 hu p18)
    let p20 := fun hu => cl243 hu p19
    let p21 := of_not_ne (fun hu => cl26 p14 p20 hu)
    let p22 := fun hu => cl241 p21 hu
    let p23 := fun hu => cl185 p11 hu
    let p24 := of_not_ne (fun hu => cl616 p13 hu p22 p23 a6)
    let p25 := fun hu => cl177 hu p24
    let p26 := fun hu => cl188 p11 hu
    let p27 := of_not_ne (fun hu => cl122 p26 hu a2)
    let p28 := fun hu => cl396 p27 hu
    let p29 := of_not_ne (fun hu => cl130 a9 p28 hu)
    let p30 := fun hu => cl175 hu p29
    cl2 p12 p25 p30
  have cl631 : col 1 = 0 → col 6 ≠ 1 → col 10 ≠ 2 → col 9 ≠ 1 → col 4 = 0 → col 31 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl182 a0 hu
    let p1 := of_not_ne (fun hu => cl26 p0 a1 hu)
    let p2 := of_not_ne (fun hu => cl618 a3 hu a0 a2 a4 a5)
    cl241 p1 p2
  have cl632 : col 41 = 1 → col 10 ≠ 2 → col 9 ≠ 1 → col 2 ≠ 0 → col 1 ≠ 1 → col 18 ≠ 2 → col 4 = 0 → col 31 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl243 hu a0
    let p1 := fun hu => cl631 hu p0 a1 a2 a6 a7
    let p2 := of_not_ne (fun hu => cl6 p1 a4 hu)
    let p3 := fun hu => cl193 p2 hu
    let p4 := fun hu => cl505 hu a4 a3 p3
    let p5 := of_not_ne (fun hu => cl74 hu p4 a5)
    let p6 := fun hu => cl411 hu a0
    let p7 := of_not_ne (fun hu => cl154 hu p6 p3)
    cl344 p5 p7
  have cl633 : col 4 = 0 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl224 a0 hu
    let p1 := fun hu => cl233 hu a1
    let p2 := fun hu => cl221 a0 hu
    let p3 := fun hu => cl624 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => cl106 p2 p3 hu)
    let p5 := fun hu => cl379 hu p4
    let p6 := fun hu => cl218 a0 hu
    let p7 := fun hu => cl627 hu p5 p0 p6 a1
    let p8 := fun hu => cl215 a0 hu
    let p9 := fun hu => cl435 hu
    let p10 := of_not_ne (fun hu => cl34 p8 p9 hu)
    let p11 := fun hu => cl265 p10 hu
    let p12 := fun hu => cl20 a0 hu
    let p13 := of_not_ne (fun hu => cl628 hu p7 p3 p11 p0 p6 p12 a1)
    let p14 := fun hu => cl231 hu p13
    let p15 := of_not_ne (fun hu => cl22 p1 p14 hu)
    let p16 := fun hu => cl238 p15 hu
    let p17 := of_not_ne (fun hu => cl158 p0 hu p16)
    let p18 := fun hu => cl408 hu p17
    let p19 := fun hu => cl629 hu p18 p2 p12
    let p20 := fun hu => cl371 hu a1
    let p21 := fun hu => cl360 p13 hu
    let p22 := of_not_ne (fun hu => cl94 p20 p21 hu)
    let p23 := fun hu => cl370 p22 hu
    let p24 := of_not_ne (fun hu => cl626 p13 hu p5 p20)
    let p25 := fun hu => cl611 hu
    let p26 := fun hu => cl262 p10 hu
    let p27 := fun hu => cl446 hu p25 p26
    let p28 := fun hu => cl398 a1 hu
    let p29 := fun hu => cl630 hu p19 p23 p24 p7 p5 p27 p2 p12 p28
    let p30 := fun hu => cl363 p13 hu
    let p31 := of_not_ne (fun hu => cl102 hu p30 p5)
    let p32 := fun hu => cl200 hu p31
    let p33 := fun hu => cl343 hu p4
    let p34 := fun hu => cl632 hu p29 p19 p32 p7 p33 a0 a1
    let p35 := fun hu => cl540 hu
    let p36 := of_not_ne (fun hu => cl166 hu p34 p35)
    let p37 := fun hu => cl242 hu p36
    let p38 := fun hu => cl617 hu p19 p27
    let p39 := fun hu => cl275 hu p36
    let p40 := of_not_ne (fun hu => cl38 p39 p19 hu)
    let p41 := fun hu => cl274 p40 hu
    let p42 := of_not_ne (fun hu => cl98 p38 hu p41)
    let p43 := fun hu => cl240 hu p42
    let p44 := fun hu => cl618 p19 p41 hu p29 a0 a1
    let p45 := of_not_ne (fun hu => cl6 p44 p7 hu)
    let p46 := fun hu => cl184 p45 hu
    cl26 p37 p43 p46
  have cl634 : col 40 = 1 → col 25 ≠ 2 → col 21 ≠ 1 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl165 a0 hu
    let p1 := fun hu => cl486 hu a3 a2 p0
    let p2 := fun hu => cl381 hu a0
    cl102 p1 p2 a1
  have cl635 : col 39 = 2 → col 35 ≠ 1 → col 31 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl238 hu a0
    let p1 := of_not_ne (fun hu => cl450 a2 hu p0)
    let p2 := fun hu => cl409 hu a0
    let p3 := of_not_ne (fun hu => cl142 hu a1 p2)
    cl323 p1 p3
  have cl636 : col 34 ≠ 2 → col 1 ≠ 1 → col 32 ≠ 1 → col 35 ≠ 0 → col 39 ≠ 1 → col 26 ≠ 1 → col 21 ≠ 1 → col 41 = 0 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl371 hu a8
    let p1 := fun hu => cl560 hu a5 a0 a6 p0 a7
    let p2 := of_not_ne (fun hu => cl6 hu a1 p1)
    let p3 := fun hu => cl194 p2 hu
    let p4 := fun hu => cl188 p2 hu
    let p5 := fun hu => cl179 p2 hu
    let p6 := fun hu => cl353 hu a8
    let p7 := fun hu => cl427 hu
    let p8 := of_not_ne (fun hu => cl82 p6 p7 hu)
    let p9 := fun hu => cl322 hu p8
    let p10 := fun hu => cl212 hu a7
    cl577 a2 p3 p4 p5 a0 a4 a9 p9 p10 a3
  have cl637 : col 4 = 1 → col 27 ≠ 1 → col 7 ≠ 1 → col 41 = 0 → col 39 ≠ 2 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl418 hu
    let p2 := fun hu => cl225 a0 hu
    let p3 := of_not_ne (fun hu => cl158 hu p2 a4)
    let p4 := fun hu => cl386 hu p3
    let p5 := of_not_ne (fun hu => cl110 p4 a1 hu)
    let p6 := fun hu => cl304 hu p5
    let p7 := of_not_ne (fun hu => cl54 hu p1 p6)
    let p8 := fun hu => cl245 hu p7
    let p9 := of_not_ne (fun hu => cl30 p8 a2 hu)
    let p10 := fun hu => cl256 p9 hu
    let p11 := fun hu => cl305 p7 hu
    let p12 := of_not_ne (fun hu => cl479 a5 hu p10 p11)
    let p13 := fun hu => cl171 p12 hu
    let p14 := fun hu => cl353 hu a5
    let p15 := fun hu => cl427 hu
    let p16 := of_not_ne (fun hu => cl82 p14 p15 hu)
    let p17 := fun hu => cl358 p16 hu
    let p18 := of_not_ne (fun hu => cl134 p11 hu p17)
    let p19 := fun hu => cl402 hu p18
    let p20 := fun hu => cl407 hu p3
    let p21 := fun hu => cl222 a0 hu
    let p22 := fun hu => cl219 a0 hu
    let p23 := of_not_ne (fun hu => cl636 hu p13 p19 p20 p2 p21 p22 a3 a5 a6)
    let p24 := fun hu => cl298 hu p23
    let p25 := of_not_ne (fun hu => cl50 hu p0 p24)
    let p26 := fun hu => cl322 hu p16
    let p27 := fun hu => cl212 hu a3
    let p28 := fun hu => cl211 hu p23
    let p29 := of_not_ne (fun hu => cl14 p27 hu p28)
    let p30 := fun hu => cl204 p29 hu
    cl562 p25 p26 p30 p20
  have cl638 : col 34 = 2 → col 35 ≠ 0 → col 3 ≠ 0 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl298 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl211 hu a0
    let p4 := of_not_ne (fun hu => cl14 a2 hu p3)
    let p5 := fun hu => cl204 p4 hu
    cl562 p2 a3 p5 a1
  have cl639 : col 39 = 0 → col 1 ≠ 1 → col 32 ≠ 1 → col 41 = 0 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl407 hu a0
    let p1 := fun hu => cl212 hu a3
    let p2 := fun hu => cl353 hu a4
    let p3 := fun hu => cl427 hu
    let p4 := of_not_ne (fun hu => cl82 p2 p3 hu)
    let p5 := fun hu => cl322 hu p4
    let p6 := fun hu => cl638 hu p0 p1 p5
    let p7 := fun hu => cl159 a0 hu
    let p8 := fun hu => cl224 hu a0
    let p9 := fun hu => cl558 hu p6 p8
    let p10 := of_not_ne (fun hu => cl636 p6 a1 a2 p0 p7 p9 hu a3 a4 a5)
    let p11 := fun hu => cl572 hu p6 p7 a5 p5 a3 p0
    let p12 := of_not_ne (fun hu => cl6 hu a1 p11)
    let p13 := fun hu => cl179 p12 hu
    cl573 p10 p13 p6 p7 p5 p1 p0
  have cl640 : col 34 ≠ 2 → col 39 = 1 → col 1 ≠ 1 → col 34 ≠ 0 → col 27 ≠ 0 → col 26 ≠ 2 → col 38 ≠ 0 → col 3 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl580 a1 a7 a0 hu a4
    let p1 := of_not_ne (fun hu => cl6 p0 a2 hu)
    let p2 := of_not_ne (fun hu => cl138 a3 hu a0)
    let p3 := fun hu => cl210 hu p2
    let p4 := of_not_ne (fun hu => cl14 a7 p3 hu)
    let p5 := fun hu => cl208 p4 hu
    let p6 := of_not_ne (fun hu => cl541 p1 p5 hu a6)
    let p7 := fun hu => cl384 hu p2
    let p8 := of_not_ne (fun hu => cl106 hu p7 a5)
    let p9 := fun hu => cl341 hu p8
    let p10 := of_not_ne (fun hu => cl74 p9 hu p5)
    cl198 p6 p10
  have cl641 : col 41 = 0 → col 10 ≠ 2 → col 9 ≠ 1 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl418 hu
    let p2 := fun hu => cl435 hu
    let p3 := fun hu => cl633 hu a3 a4
    let p4 := fun hu => cl611 hu
    let p5 := fun hu => cl275 hu a0
    let p6 := of_not_ne (fun hu => cl38 p5 a2 hu)
    let p7 := fun hu => cl271 p6 hu
    let p8 := of_not_ne (fun hu => cl70 p4 hu p7)
    let p9 := fun hu => cl336 p8 hu
    let p10 := fun hu => cl249 hu p8
    let p11 := fun hu => cl622 hu a2 a1
    let p12 := fun hu => cl635 hu p11 a3
    let p13 := fun hu => cl637 hu p9 p10 a0 p12 a3 a4
    let p14 := of_not_ne (fun hu => cl18 p3 p13 hu)
    let p15 := fun hu => cl217 p14 hu
    let p16 := of_not_ne (fun hu => cl34 hu p2 p15)
    let p17 := fun hu => cl260 p16 hu
    let p18 := of_not_ne (fun hu => cl110 p17 p9 hu)
    let p19 := fun hu => cl304 hu p18
    let p20 := of_not_ne (fun hu => cl54 hu p1 p19)
    let p21 := fun hu => cl245 hu p20
    let p22 := of_not_ne (fun hu => cl30 p21 p10 hu)
    let p23 := fun hu => cl256 p22 hu
    let p24 := fun hu => cl305 p20 hu
    let p25 := of_not_ne (fun hu => cl479 a3 hu p23 p24)
    let p26 := fun hu => cl171 p25 hu
    let p27 := fun hu => cl353 hu a3
    let p28 := fun hu => cl427 hu
    let p29 := of_not_ne (fun hu => cl82 p27 p28 hu)
    let p30 := fun hu => cl358 p29 hu
    let p31 := of_not_ne (fun hu => cl134 p24 hu p30)
    let p32 := fun hu => cl402 hu p31
    let p33 := fun hu => cl639 hu p26 p32 a0 a3 a4
    let p34 := of_not_ne (fun hu => cl158 p33 hu p12)
    let p35 := fun hu => cl263 p16 hu
    let p36 := fun hu => cl223 p14 hu
    let p37 := fun hu => cl410 hu a0
    let p38 := fun hu => cl212 hu a0
    let p39 := of_not_ne (fun hu => cl640 hu p34 p26 p35 p17 p36 p37 p38 p3)
    let p40 := fun hu => cl298 hu p39
    let p41 := of_not_ne (fun hu => cl50 hu p0 p40)
    let p42 := fun hu => cl278 hu p41
    let p43 := fun hu => cl211 hu p39
    let p44 := of_not_ne (fun hu => cl14 p38 hu p43)
    let p45 := fun hu => cl204 p44 hu
    cl42 p42 p45 a1
  have cl642 : col 38 = 2 → col 18 ≠ 0 → col 1 ≠ 1 → col 33 ≠ 0 → col 26 ≠ 2 → col 5 ≠ 1 → col 39 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl193 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu a2 p0)
    let p2 := fun hu => cl346 hu a0
    let p3 := of_not_ne (fun hu => cl74 a1 hu p2)
    let p4 := fun hu => cl198 hu p3
    let p5 := fun hu => cl342 p3 hu
    let p6 := of_not_ne (fun hu => cl564 p1 p4 hu p5 a6 a5 a7 a3)
    let p7 := of_not_ne (fun hu => cl106 hu p5 a4)
    cl377 p6 p7
  have cl643 : col 1 = 2 → col 27 = 2 → col 6 ≠ 1 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl304 hu a1
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl245 hu p2
    let p4 := fun hu => cl599 a0 a3 a2 hu
    let p5 := fun hu => cl337 hu a1
    let p6 := of_not_ne (fun hu => cl70 p4 hu p5)
    let p7 := fun hu => cl249 hu p6
    let p8 := of_not_ne (fun hu => cl30 p3 p7 hu)
    let p9 := fun hu => cl256 p8 hu
    let p10 := fun hu => cl305 p2 hu
    let p11 := of_not_ne (fun hu => cl513 a0 hu p9 p10 a3)
    let p12 := fun hu => cl184 a0 hu
    let p13 := of_not_ne (fun hu => cl26 hu a2 p12)
    let p14 := fun hu => cl239 p13 hu
    let p15 := fun hu => cl253 p8 hu
    let p16 := of_not_ne (fun hu => cl98 p14 hu p15)
    cl285 p11 p16
  have cl644 : col 39 = 1 → col 38 ≠ 1 → col 6 ≠ 1 → col 3 ≠ 1 → col 39 ≠ 2 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl633 hu a5 a6
    let p2 := of_not_ne (fun hu => cl453 a0 p1 hu)
    let p3 := fun hu => cl304 hu p2
    let p4 := of_not_ne (fun hu => cl54 hu p0 p3)
    let p5 := fun hu => cl245 hu p4
    let p6 := fun hu => cl596 a0 hu
    let p7 := fun hu => cl337 hu p2
    let p8 := of_not_ne (fun hu => cl70 p6 hu p7)
    let p9 := fun hu => cl249 hu p8
    let p10 := of_not_ne (fun hu => cl30 p5 p9 hu)
    let p11 := fun hu => cl256 p10 hu
    let p12 := fun hu => cl305 p4 hu
    let p13 := of_not_ne (fun hu => cl479 a5 hu p11 p12)
    let p14 := fun hu => cl171 p13 hu
    let p15 := fun hu => cl643 hu p2 a2 a6
    let p16 := of_not_ne (fun hu => cl6 hu p14 p15)
    let p17 := fun hu => cl191 p16 hu
    let p18 := of_not_ne (fun hu => cl154 p17 a1 hu)
    let p19 := fun hu => cl225 hu a0
    let p20 := of_not_ne (fun hu => cl18 p1 p19 hu)
    let p21 := fun hu => cl223 p20 hu
    let p22 := fun hu => cl237 hu a0
    let p23 := of_not_ne (fun hu => cl642 p18 hu p14 p12 p21 p22 a4 p1)
    let p24 := fun hu => cl206 hu p23
    let p25 := of_not_ne (fun hu => cl14 p24 a3 hu)
    let p26 := fun hu => cl112 hu p2
    let p27 := of_not_ne (fun hu => cl580 a0 p24 hu p16 p26)
    cl211 p25 p27
  have cl645 : col 3 ≠ 0 → col 40 ≠ 0 → col 30 ≠ 0 → col 2 ≠ 0 → col 32 ≠ 1 → col 35 ≠ 0 → col 39 ≠ 1 → col 15 ≠ 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl577 a4 a1 a2 a3 hu a6 a8 a7 a0 a5)
    cl638 p0 a5 a0 a7
  have cl646 : col 10 ≠ 2 → col 9 ≠ 1 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl641 hu a0 a1 a2 a3
    let p2 := fun hu => cl540 hu
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl411 hu p3
    let p5 := fun hu => cl243 hu p3
    let p6 := fun hu => cl213 hu p3
    let p7 := fun hu => cl622 hu a1 a0
    let p8 := fun hu => cl635 hu p7 a2
    let p9 := fun hu => cl644 hu p4 p5 p6 p8 a2 a3
    let p10 := of_not_ne (fun hu => cl158 hu p9 p8)
    let p11 := fun hu => cl386 hu p10
    let p12 := fun hu => cl611 hu
    let p13 := fun hu => cl407 hu p10
    let p14 := of_not_ne (fun hu => cl142 p13 p7 hu)
    let p15 := fun hu => cl340 hu p14
    let p16 := of_not_ne (fun hu => cl70 p12 hu p15)
    let p17 := fun hu => cl336 p16 hu
    let p18 := of_not_ne (fun hu => cl110 p11 p17 hu)
    let p19 := fun hu => cl304 hu p18
    let p20 := of_not_ne (fun hu => cl54 hu p0 p19)
    let p21 := fun hu => cl245 hu p20
    let p22 := fun hu => cl249 hu p16
    let p23 := of_not_ne (fun hu => cl30 p21 p22 hu)
    let p24 := fun hu => cl256 p23 hu
    let p25 := fun hu => cl305 p20 hu
    let p26 := of_not_ne (fun hu => cl479 a2 hu p24 p25)
    let p27 := fun hu => cl171 p26 hu
    let p28 := fun hu => cl643 hu p18 p5 a3
    let p29 := of_not_ne (fun hu => cl6 hu p27 p28)
    let p30 := fun hu => cl194 p29 hu
    let p31 := fun hu => cl353 hu a2
    let p32 := fun hu => cl427 hu
    let p33 := of_not_ne (fun hu => cl82 p31 p32 hu)
    let p34 := fun hu => cl358 p33 hu
    let p35 := of_not_ne (fun hu => cl134 p25 hu p34)
    let p36 := fun hu => cl402 hu p35
    let p37 := fun hu => cl188 p29 hu
    let p38 := of_not_ne (fun hu => cl437 a2 p36 p37 hu)
    let p39 := fun hu => cl376 p38 hu
    let p40 := of_not_ne (fun hu => cl162 p30 hu p39)
    let p41 := fun hu => cl179 p29 hu
    let p42 := fun hu => cl322 hu p33
    let p43 := of_not_ne (fun hu => cl645 hu p30 p37 p41 p36 p13 p9 p42 a3)
    let p44 := fun hu => cl206 p43 hu
    let p45 := fun hu => cl191 p29 hu
    let p46 := of_not_ne (fun hu => cl154 p45 p4 hu)
    let p47 := fun hu => cl346 hu p46
    let p48 := of_not_ne (fun hu => cl74 p44 hu p47)
    let p49 := fun hu => cl198 hu p48
    let p50 := of_not_ne (fun hu => cl10 p41 p49 hu)
    let p51 := fun hu => cl202 p50 hu
    let p52 := fun hu => cl342 p48 hu
    let p53 := of_not_ne (fun hu => cl584 p10 hu p49 p8 p52 p29 p21)
    let p54 := fun hu => cl231 p53 hu
    let p55 := fun hu => cl371 hu a2
    cl634 p40 p51 p54 p55
  have cl647 : col 9 ≠ 1 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := of_not_ne (fun hu => cl646 hu a0 a1 a2)
    let p2 := fun hu => cl280 p1 hu
    let p3 := of_not_ne (fun hu => cl50 hu p0 p2)
    let p4 := fun hu => cl353 hu a1
    let p5 := fun hu => cl427 hu
    let p6 := of_not_ne (fun hu => cl82 p4 p5 hu)
    let p7 := fun hu => cl322 hu p6
    let p8 := fun hu => cl45 hu p1
    let p9 := of_not_ne (fun hu => cl562 p3 p7 p8 hu)
    let p10 := fun hu => cl407 p9 hu
    let p11 := fun hu => cl268 hu p1
    let p12 := of_not_ne (fun hu => cl38 hu a0 p11)
    let p13 := fun hu => cl275 p12 hu
    let p14 := fun hu => cl540 hu
    let p15 := of_not_ne (fun hu => cl166 p13 hu p14)
    let p16 := fun hu => cl411 hu p15
    let p17 := fun hu => cl243 hu p15
    let p18 := fun hu => cl213 hu p15
    let p19 := fun hu => cl290 p3 hu
    let p20 := of_not_ne (fun hu => cl450 a1 p19 hu)
    let p21 := fun hu => cl238 p20 hu
    let p22 := fun hu => cl644 hu p16 p17 p18 p21 a1 a2
    cl158 p10 p22 p21
  have cl649 : col 39 = 2 → col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl647 hu a1 a2)
    let p1 := fun hu => cl625 p0 hu a1
    let p2 := fun hu => cl633 hu a1 a2
    let p3 := fun hu => cl226 hu a0
    let p4 := of_not_ne (fun hu => cl18 p2 hu p3)
    let p5 := fun hu => cl222 p4 hu
    let p6 := fun hu => cl238 hu a0
    let p7 := of_not_ne (fun hu => cl450 a1 hu p6)
    let p8 := fun hu => cl290 hu p7
    let p9 := fun hu => cl417 hu
    let p10 := of_not_ne (fun hu => cl50 p8 p9 hu)
    let p11 := fun hu => cl298 p10 hu
    let p12 := fun hu => cl219 p4 hu
    let p13 := fun hu => cl371 hu a1
    let p14 := fun hu => cl276 p0 hu
    let p15 := fun hu => cl510 p7 hu
    let p16 := of_not_ne (fun hu => cl166 hu p14 p15)
    let p17 := fun hu => cl560 hu p5 p11 p12 p13 p16
    let p18 := of_not_ne (fun hu => cl6 hu p1 p17)
    let p19 := fun hu => cl185 p18 hu
    let p20 := of_not_ne (fun hu => cl635 a0 hu a1)
    let p21 := fun hu => cl143 hu p20
    let p22 := of_not_ne (fun hu => cl561 p6 p2 hu p0 p21)
    let p23 := fun hu => cl404 p22 hu
    let p24 := fun hu => cl170 hu p18
    let p25 := fun hu => cl161 hu a0
    let p26 := of_not_ne (fun hu => cl636 p11 p1 hu p21 p25 p5 p12 p16 a1 a2)
    let p27 := fun hu => cl174 hu p26
    let p28 := of_not_ne (fun hu => cl2 p24 p27 hu)
    let p29 := fun hu => cl178 p28 hu
    let p30 := of_not_ne (fun hu => cl150 p23 hu p29)
    let p31 := fun hu => cl288 hu p30
    let p32 := fun hu => cl353 hu a1
    let p33 := fun hu => cl427 hu
    let p34 := of_not_ne (fun hu => cl82 p32 p33 hu)
    let p35 := fun hu => cl358 p34 hu
    let p36 := of_not_ne (fun hu => cl579 p26 p35 p24 hu)
    let p37 := fun hu => cl251 p36 hu
    let p38 := fun hu => cl273 p0 hu
    let p39 := of_not_ne (fun hu => cl98 p37 p38 hu)
    let p40 := fun hu => cl286 hu p39
    cl46 p19 p31 p40
  have cl650 : col 31 = 0 → col 31 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl647 hu a0 a1)
    let p1 := fun hu => cl625 p0 hu a0
    let p2 := fun hu => cl633 hu a0 a1
    let p3 := fun hu => cl611 hu
    let p4 := fun hu => cl270 p0 hu
    let p5 := of_not_ne (fun hu => cl70 p3 p4 hu)
    let p6 := fun hu => cl337 p5 hu
    let p7 := fun hu => cl453 hu p2 p6
    let p8 := fun hu => cl649 hu a0 a1
    let p9 := of_not_ne (fun hu => cl158 hu p7 p8)
    let p10 := fun hu => cl407 hu p9
    let p11 := fun hu => cl276 p0 hu
    let p12 := fun hu => cl540 hu
    let p13 := of_not_ne (fun hu => cl166 hu p11 p12)
    let p14 := fun hu => cl212 hu p13
    let p15 := fun hu => cl353 hu a0
    let p16 := fun hu => cl427 hu
    let p17 := of_not_ne (fun hu => cl82 p15 p16 hu)
    let p18 := fun hu => cl322 hu p17
    let p19 := fun hu => cl638 hu p10 p14 p18
    let p20 := fun hu => cl572 hu p19 p7 a1 p18 p13 p10
    let p21 := of_not_ne (fun hu => cl6 hu p1 p20)
    let p22 := fun hu => cl185 p21 hu
    let p23 := of_not_ne (fun hu => cl639 p9 p1 hu p13 a0 a1)
    let p24 := fun hu => cl402 p23 hu
    let p25 := fun hu => cl358 p17 hu
    let p26 := of_not_ne (fun hu => cl134 hu p24 p25)
    let p27 := fun hu => cl404 p26 hu
    let p28 := fun hu => cl170 hu p21
    let p29 := fun hu => cl174 hu p23
    let p30 := of_not_ne (fun hu => cl2 p28 p29 hu)
    let p31 := fun hu => cl178 p30 hu
    let p32 := of_not_ne (fun hu => cl150 p27 hu p31)
    let p33 := fun hu => cl288 hu p32
    let p34 := of_not_ne (fun hu => cl579 p23 p25 p28 hu)
    let p35 := fun hu => cl251 p34 hu
    let p36 := fun hu => cl273 p0 hu
    let p37 := of_not_ne (fun hu => cl98 p35 p36 hu)
    let p38 := fun hu => cl286 hu p37
    cl46 p22 p33 p38
  have cl651 : col 1 = 0 → col 3 ≠ 0 → col 39 ≠ 2 → col 39 ≠ 1 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl158 hu a3 a2)
    let p1 := fun hu => cl236 hu p0
    let p2 := fun hu => cl650 hu a4
    let p3 := of_not_ne (fun hu => cl126 p2 hu a4)
    let p4 := fun hu => cl234 hu p3
    let p5 := of_not_ne (fun hu => cl22 p1 p4 hu)
    let p6 := fun hu => cl194 a0 hu
    let p7 := fun hu => cl188 a0 hu
    let p8 := fun hu => cl179 a0 hu
    let p9 := fun hu => cl399 p3 hu
    let p10 := fun hu => cl407 hu p0
    let p11 := of_not_ne (fun hu => cl645 a1 p6 p7 p8 p9 p10 a3 hu a4)
    cl229 p5 p11
  have cl652 : col 7 = 0 → col 24 ≠ 2 → col 9 ≠ 0 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl248 a0 hu
    let p1 := fun hu => cl245 a0 hu
    let p2 := fun hu => cl418 hu
    let p3 := of_not_ne (fun hu => cl54 p1 p2 hu)
    let p4 := fun hu => cl304 p3 hu
    let p5 := of_not_ne (fun hu => cl110 a3 hu p4)
    let p6 := fun hu => cl336 hu p5
    let p7 := fun hu => cl251 a0 hu
    let p8 := of_not_ne (fun hu => cl98 p7 hu a1)
    let p9 := fun hu => cl273 hu p8
    let p10 := of_not_ne (fun hu => cl38 a2 p9 hu)
    let p11 := fun hu => cl271 p10 hu
    cl70 p0 p6 p11
  have cl653 : col 37 ≠ 2 → col 7 ≠ 0 → col 32 = 2 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl565 a2 a0 a3 hu)
    cl601 p0 a0 a1
  have cl654 : col 41 = 0 → col 39 ≠ 2 → col 39 ≠ 1 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl242 hu a0
    let p1 := fun hu => cl212 hu a0
    let p2 := fun hu => cl651 hu p1 a1 a2 a3
    let p3 := of_not_ne (fun hu => cl158 hu a2 a1)
    let p4 := fun hu => cl407 hu p3
    let p5 := fun hu => cl236 hu p3
    let p6 := fun hu => cl650 hu a3
    let p7 := of_not_ne (fun hu => cl126 p6 hu a3)
    let p8 := fun hu => cl234 hu p7
    let p9 := of_not_ne (fun hu => cl22 p5 p8 hu)
    let p10 := fun hu => cl229 p9 hu
    let p11 := fun hu => cl638 hu p4 p1 p10
    let p12 := fun hu => cl572 hu p11 a2 a3 p10 a0 p4
    let p13 := of_not_ne (fun hu => cl6 p2 hu p12)
    let p14 := fun hu => cl183 p13 hu
    let p15 := of_not_ne (fun hu => cl26 p0 p14 hu)
    let p16 := fun hu => cl241 p15 hu
    let p17 := fun hu => cl275 hu a0
    let p18 := fun hu => cl386 hu p3
    let p19 := fun hu => cl652 hu p16 p17 p18
    let p20 := fun hu => cl399 p7 hu
    let p21 := fun hu => cl224 hu p3
    let p22 := fun hu => cl558 hu p11 p21
    let p23 := of_not_ne (fun hu => cl602 a3 hu p20 p13 p6 a1 p22 p21)
    let p24 := fun hu => cl395 p23 hu
    let p25 := of_not_ne (fun hu => cl130 p24 p20 hu)
    let p26 := fun hu => cl171 hu p13
    let p27 := of_not_ne (fun hu => cl653 hu p19 p25 p26)
    let p28 := fun hu => cl256 hu p27
    let p29 := of_not_ne (fun hu => cl30 p19 hu p28)
    let p30 := fun hu => cl289 hu p27
    let p31 := of_not_ne (fun hu => cl568 p13 p30 p0 hu)
    cl252 p29 p31
  have cl655 : col 1 = 1 → col 37 ≠ 2 → col 7 ≠ 0 → col 15 ≠ 2 → col 35 ≠ 0 → col 4 ≠ 0 → col 39 ≠ 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl650 hu a7
    let p1 := of_not_ne (fun hu => cl126 p0 hu a7)
    let p2 := fun hu => cl399 p1 hu
    let p3 := fun hu => cl171 hu a0
    let p4 := fun hu => cl653 a1 a2 hu p3
    let p5 := of_not_ne (fun hu => cl130 hu p2 p4)
    let p6 := fun hu => cl395 hu p5
    let p7 := of_not_ne (fun hu => cl602 a7 p6 p2 a0 p0 a6 hu a5)
    let p8 := of_not_ne (fun hu => cl558 p7 hu a5)
    let p9 := of_not_ne (fun hu => cl638 p8 a4 hu a3)
    let p10 := fun hu => cl206 p9 hu
    let p11 := fun hu => cl180 a0 hu
    let p12 := of_not_ne (fun hu => cl478 p7 p10 p11 hu)
    let p13 := fun hu => cl372 hu p1
    let p14 := fun hu => cl189 a0 hu
    let p15 := of_not_ne (fun hu => cl122 p6 p14 hu)
    let p16 := fun hu => cl370 hu p15
    let p17 := of_not_ne (fun hu => cl94 hu p13 p16)
    let p18 := fun hu => cl374 p17 hu
    let p19 := fun hu => cl195 a0 hu
    let p20 := of_not_ne (fun hu => cl162 p18 p19 hu)
    cl382 p12 p20
  have cl656 : col 17 = 1 → col 7 ≠ 0 → col 39 ≠ 2 → col 39 ≠ 1 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl158 hu a3 a2)
    let p1 := fun hu => cl650 hu a4
    let p2 := of_not_ne (fun hu => cl126 p1 hu a4)
    let p3 := fun hu => cl234 hu p2
    let p4 := fun hu => cl249 hu a0
    let p5 := of_not_ne (fun hu => cl30 a1 p4 hu)
    let p6 := fun hu => cl256 p5 hu
    let p7 := fun hu => cl407 hu p0
    let p8 := fun hu => cl339 a0 hu
    let p9 := of_not_ne (fun hu => cl142 p7 p8 hu)
    let p10 := fun hu => cl325 hu p9
    let p11 := fun hu => cl224 hu p0
    let p12 := fun hu => cl655 hu p6 a1 p10 p7 p11 a2 a4
    let p13 := fun hu => cl386 hu p0
    let p14 := fun hu => cl336 a0 hu
    let p15 := of_not_ne (fun hu => cl110 p13 p14 hu)
    let p16 := fun hu => cl654 hu a2 a3 a4
    let p17 := fun hu => cl539 p11 hu
    let p18 := of_not_ne (fun hu => cl166 p16 hu p17)
    let p19 := fun hu => cl243 hu p18
    let p20 := fun hu => cl643 hu p15 p19 a4
    let p21 := of_not_ne (fun hu => cl6 hu p12 p20)
    let p22 := fun hu => cl194 p21 hu
    let p23 := fun hu => cl188 p21 hu
    let p24 := fun hu => cl179 p21 hu
    let p25 := fun hu => cl399 p2 hu
    let p26 := of_not_ne (fun hu => cl645 hu p22 p23 p24 p25 p7 a3 p10 a4)
    let p27 := fun hu => cl206 p26 hu
    let p28 := fun hu => cl191 p21 hu
    let p29 := fun hu => cl411 hu p18
    let p30 := of_not_ne (fun hu => cl154 p28 p29 hu)
    let p31 := fun hu => cl346 hu p30
    let p32 := of_not_ne (fun hu => cl74 p27 hu p31)
    let p33 := fun hu => cl198 hu p32
    let p34 := fun hu => cl601 hu p6 a1
    let p35 := of_not_ne (fun hu => cl642 p30 p27 p12 p34 hu p3 a2 p11)
    let p36 := fun hu => cl109 hu p35
    cl584 p0 p3 p33 a2 p36 p21 a1
  have cl657 : col 35 = 1 → col 9 ≠ 1 → col 15 ≠ 2 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl622 a0 a1 hu)
    let p1 := fun hu => cl282 hu a0
    let p2 := fun hu => cl562 hu a2 p1 a3
    let p3 := fun hu => cl417 hu
    let p4 := of_not_ne (fun hu => cl50 p2 p3 hu)
    cl280 p0 p4
  have cl658 : col 39 ≠ 2 → col 39 ≠ 1 → col 31 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl158 hu a1 a0)
    let p1 := fun hu => cl224 hu p0
    let p2 := fun hu => cl610 p1 hu
    let p3 := fun hu => cl407 hu p0
    let p4 := fun hu => cl654 hu a0 a1 a2
    let p5 := fun hu => cl539 p1 hu
    let p6 := of_not_ne (fun hu => cl166 p4 hu p5)
    let p7 := fun hu => cl276 hu p6
    let p8 := fun hu => cl236 hu p0
    let p9 := fun hu => cl650 hu a2
    let p10 := of_not_ne (fun hu => cl126 p9 hu a2)
    let p11 := fun hu => cl234 hu p10
    let p12 := of_not_ne (fun hu => cl22 p8 p11 hu)
    let p13 := fun hu => cl229 p12 hu
    let p14 := fun hu => cl657 hu p7 p13 p3
    let p15 := of_not_ne (fun hu => cl142 p3 p14 hu)
    let p16 := fun hu => cl340 hu p15
    let p17 := of_not_ne (fun hu => cl70 p2 hu p16)
    let p18 := of_not_ne (fun hu => cl656 p17 hu a0 a1 a2)
    let p19 := fun hu => cl245 p18 hu
    let p20 := fun hu => cl418 hu
    let p21 := fun hu => cl386 hu p0
    let p22 := fun hu => cl336 p17 hu
    let p23 := of_not_ne (fun hu => cl110 p21 p22 hu)
    let p24 := fun hu => cl304 hu p23
    cl54 p19 p20 p24
  have cl659 : col 1 = 0 → col 37 ≠ 1 → col 6 ≠ 1 → col 24 ≠ 0 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl182 a0 hu
    let p1 := of_not_ne (fun hu => cl26 p0 a2 hu)
    let p2 := fun hu => cl185 a0 hu
    let p3 := of_not_ne (fun hu => cl616 a3 a1 hu p2 a4)
    cl241 p1 p3
  have cl660 : col 21 = 2 → col 40 ≠ 2 → col 38 ≠ 2 → col 1 ≠ 1 → col 35 ≠ 0 → col 39 = 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl650 hu a6
    let p2 := of_not_ne (fun hu => cl126 p1 hu a6)
    let p3 := fun hu => cl234 hu p2
    let p4 := of_not_ne (fun hu => cl571 a5 p3 hu a4)
    let p5 := fun hu => cl292 hu p4
    let p6 := of_not_ne (fun hu => cl50 hu p0 p5)
    let p7 := fun hu => cl296 p6 hu
    let p8 := fun hu => cl388 hu a5
    let p9 := fun hu => cl372 hu p2
    let p10 := fun hu => cl361 a0 hu
    let p11 := of_not_ne (fun hu => cl94 hu p9 p10)
    let p12 := fun hu => cl374 p11 hu
    let p13 := of_not_ne (fun hu => cl162 p12 hu a1)
    let p14 := fun hu => cl364 a0 hu
    let p15 := fun hu => cl519 p13 hu p14 a2
    let p16 := fun hu => cl611 hu
    let p17 := fun hu => cl409 hu a5
    let p18 := of_not_ne (fun hu => cl142 a4 hu p17)
    let p19 := fun hu => cl339 hu p18
    let p20 := of_not_ne (fun hu => cl70 p16 p19 hu)
    let p21 := fun hu => cl271 hu p20
    let p22 := fun hu => cl545 a0 a3 hu p8 p15 p1 p21
    let p23 := fun hu => cl220 hu a0
    let p24 := fun hu => cl278 hu p6
    let p25 := fun hu => cl282 hu p18
    let p26 := of_not_ne (fun hu => cl42 p24 p25 hu)
    let p27 := fun hu => cl205 hu p26
    cl439 p7 p22 p15 p23 p27
  have cl661 : col 1 ≠ 1 → col 1 ≠ 0 → col 35 ≠ 0 → col 39 = 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl650 hu a4
    let p2 := of_not_ne (fun hu => cl126 p1 hu a4)
    let p3 := fun hu => cl234 hu p2
    let p4 := of_not_ne (fun hu => cl571 a3 p3 hu a2)
    let p5 := fun hu => cl292 hu p4
    let p6 := of_not_ne (fun hu => cl50 hu p0 p5)
    let p7 := fun hu => cl296 p6 hu
    let p8 := fun hu => cl238 hu a3
    let p9 := of_not_ne (fun hu => cl22 hu p3 p8)
    let p10 := fun hu => cl230 p9 hu
    let p11 := of_not_ne (fun hu => cl6 a1 a0 hu)
    let p12 := fun hu => cl196 p11 hu
    let p13 := fun hu => cl193 p11 hu
    let p14 := fun hu => cl660 hu p12 p13 a0 a2 a3 a4
    let p15 := of_not_ne (fun hu => cl86 p10 hu p14)
    let p16 := fun hu => cl219 hu p15
    let p17 := fun hu => cl226 hu a3
    let p18 := of_not_ne (fun hu => cl18 hu p16 p17)
    let p19 := fun hu => cl221 p18 hu
    let p20 := fun hu => cl278 hu p6
    let p21 := fun hu => cl409 hu a3
    let p22 := of_not_ne (fun hu => cl142 a2 hu p21)
    let p23 := fun hu => cl282 hu p22
    let p24 := of_not_ne (fun hu => cl42 p20 p23 hu)
    let p25 := fun hu => cl205 hu p24
    let p26 := of_not_ne (fun hu => cl439 p7 p19 hu p17 p25)
    let p27 := of_not_ne (fun hu => cl505 p26 a0 hu p13)
    let p28 := fun hu => cl200 p27 hu
    let p29 := fun hu => cl363 p15 hu
    let p30 := fun hu => cl438 hu p7 p17
    let p31 := of_not_ne (fun hu => cl106 p19 p30 hu)
    let p32 := fun hu => cl379 hu p31
    cl102 p28 p29 p32
  have cl662 : col 1 ≠ 0 → col 9 = 0 → col 35 ≠ 0 → col 39 = 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl650 hu a4
    let p1 := of_not_ne (fun hu => cl126 p0 hu a4)
    let p2 := fun hu => cl234 hu p1
    let p3 := fun hu => cl238 hu a3
    let p4 := of_not_ne (fun hu => cl22 hu p2 p3)
    let p5 := fun hu => cl230 p4 hu
    let p6 := of_not_ne (fun hu => cl661 hu a0 a2 a3 a4)
    let p7 := fun hu => cl189 p6 hu
    let p8 := fun hu => cl186 p6 hu
    let p9 := fun hu => cl269 a1 hu
    let p10 := fun hu => cl388 hu a3
    let p11 := fun hu => cl446 hu p9 p10
    let p12 := fun hu => cl272 a1 hu
    let p13 := fun hu => cl460 hu p8 p11 p12
    let p14 := fun hu => cl40 a1 hu
    let p15 := fun hu => cl445 hu p12 p8 p10 p14
    let p16 := fun hu => cl171 hu p6
    let p17 := fun hu => cl458 hu p13 p15 p16
    let p18 := fun hu => cl399 p1 hu
    let p19 := of_not_ne (fun hu => cl130 p17 p18 hu)
    let p20 := fun hu => cl397 hu p19
    let p21 := of_not_ne (fun hu => cl122 hu p7 p20)
    let p22 := fun hu => cl368 hu p21
    let p23 := fun hu => cl372 hu p1
    let p24 := of_not_ne (fun hu => cl94 p22 p23 hu)
    let p25 := fun hu => cl361 hu p24
    let p26 := of_not_ne (fun hu => cl86 p5 hu p25)
    let p27 := fun hu => cl219 hu p26
    let p28 := fun hu => cl226 hu a3
    let p29 := of_not_ne (fun hu => cl18 hu p27 p28)
    let p30 := fun hu => cl221 p29 hu
    let p31 := fun hu => cl275 a1 hu
    let p32 := fun hu => cl540 hu
    let p33 := of_not_ne (fun hu => cl166 p31 hu p32)
    let p34 := fun hu => cl213 hu p33
    let p35 := fun hu => cl409 hu a3
    let p36 := of_not_ne (fun hu => cl142 a2 hu p35)
    let p37 := fun hu => cl39 a1 hu
    let p38 := of_not_ne (fun hu => cl622 p36 p37 hu)
    let p39 := fun hu => cl205 hu p38
    let p40 := of_not_ne (fun hu => cl14 hu p34 p39)
    let p41 := fun hu => cl209 p40 hu
    let p42 := fun hu => cl438 hu p41 p28
    let p43 := fun hu => cl195 p6 hu
    let p44 := of_not_ne (fun hu => cl626 p26 p43 hu p22)
    let p45 := fun hu => cl379 p44 hu
    cl106 p30 p42 p45
  have cl663 : col 9 ≠ 1 → col 35 ≠ 0 → col 39 = 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl409 hu a2
    let p1 := of_not_ne (fun hu => cl142 a1 hu p0)
    let p2 := of_not_ne (fun hu => cl622 p1 a0 hu)
    let p3 := fun hu => cl268 hu p2
    let p4 := of_not_ne (fun hu => cl38 hu a0 p3)
    let p5 := of_not_ne (fun hu => cl662 hu p4 a1 a2 a3)
    let p6 := fun hu => cl275 p4 hu
    let p7 := fun hu => cl540 hu
    let p8 := of_not_ne (fun hu => cl166 p6 hu p7)
    let p9 := fun hu => cl243 hu p8
    let p10 := fun hu => cl611 hu
    let p11 := fun hu => cl388 hu a2
    let p12 := fun hu => cl446 hu p10 p11
    let p13 := fun hu => cl617 hu a0 p12
    let p14 := of_not_ne (fun hu => cl659 p5 hu p9 p13 p12)
    let p15 := fun hu => cl151 hu p14
    let p16 := fun hu => cl288 hu p14
    let p17 := fun hu => cl445 hu p13 p16 p11 p3
    let p18 := fun hu => cl177 hu p14
    let p19 := fun hu => cl458 hu p15 p17 p18
    let p20 := fun hu => cl650 hu a3
    let p21 := of_not_ne (fun hu => cl126 p20 hu a3)
    let p22 := fun hu => cl399 p21 hu
    let p23 := fun hu => cl153 p14 hu
    let p24 := fun hu => cl427 hu
    let p25 := fun hu => cl234 hu p21
    let p26 := of_not_ne (fun hu => cl571 a2 p25 hu a1)
    let p27 := fun hu => cl322 p26 hu
    let p28 := of_not_ne (fun hu => cl82 hu p24 p27)
    let p29 := fun hu => cl356 p28 hu
    let p30 := fun hu => cl565 hu p23 p18 p29
    cl130 p19 p22 p30
  have cl664 : col 35 ≠ 0 → col 39 = 2 → col 31 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl663 hu a0 a1 a2)
    let p1 := fun hu => cl276 p0 hu
    let p2 := fun hu => cl540 hu
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl212 hu p3
    let p5 := fun hu => cl417 hu
    let p6 := fun hu => cl650 hu a2
    let p7 := of_not_ne (fun hu => cl126 p6 hu a2)
    let p8 := fun hu => cl234 hu p7
    let p9 := of_not_ne (fun hu => cl571 a1 p8 hu a0)
    let p10 := fun hu => cl292 hu p9
    let p11 := of_not_ne (fun hu => cl50 hu p5 p10)
    let p12 := fun hu => cl278 hu p11
    let p13 := fun hu => cl267 p0 hu
    let p14 := of_not_ne (fun hu => cl42 p12 p13 hu)
    let p15 := fun hu => cl205 hu p14
    let p16 := of_not_ne (fun hu => cl14 p4 hu p15)
    let p17 := fun hu => cl296 p11 hu
    let p18 := fun hu => cl238 hu a1
    let p19 := fun hu => cl427 hu
    let p20 := fun hu => cl322 p9 hu
    let p21 := of_not_ne (fun hu => cl82 hu p19 p20)
    let p22 := fun hu => cl356 p21 hu
    let p23 := of_not_ne (fun hu => cl547 a1 p11 p6 p18 hu p22 p0)
    let p24 := fun hu => cl221 p23 hu
    let p25 := fun hu => cl226 hu a1
    let p26 := of_not_ne (fun hu => cl439 p17 p24 hu p25 p15)
    cl207 p16 p26
  have cl665 : col 9 = 1 → col 10 ≠ 0 → col 35 ≠ 1 → col 21 ≠ 0 → col 27 ≠ 2 → col 4 ≠ 2 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl629 a0 a2 hu a5)
    let p1 := fun hu => cl221 hu p0
    let p2 := of_not_ne (fun hu => cl18 p1 hu a5)
    let p3 := fun hu => cl219 p2 hu
    let p4 := of_not_ne (fun hu => cl86 a3 p3 hu)
    let p5 := fun hu => cl276 a0 hu
    let p6 := fun hu => cl540 hu
    let p7 := of_not_ne (fun hu => cl166 hu p5 p6)
    let p8 := fun hu => cl212 hu p7
    let p9 := fun hu => cl267 a0 hu
    let p10 := of_not_ne (fun hu => cl42 a1 p9 hu)
    let p11 := fun hu => cl205 hu p10
    let p12 := of_not_ne (fun hu => cl14 p8 hu p11)
    let p13 := fun hu => cl207 p12 hu
    let p14 := fun hu => cl41 a0 hu
    let p15 := of_not_ne (fun hu => cl545 p4 hu p0 a4 p13 a6 p14)
    let p16 := fun hu => cl341 hu p0
    let p17 := of_not_ne (fun hu => cl74 p16 p13 hu)
    let p18 := of_not_ne (fun hu => cl623 p17 hu p8)
    cl192 p15 p18
  have cl666 : col 1 = 1 → col 30 ≠ 0 → col 33 ≠ 2 → col 37 ≠ 0 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl189 a0 hu
    let p1 := of_not_ne (fun hu => cl122 a1 p0 hu)
    let p2 := fun hu => cl171 hu a0
    let p3 := fun hu => cl458 hu a3 a2 p2
    let p4 := of_not_ne (fun hu => cl130 p3 a4 hu)
    cl397 p1 p4
  have cl667 : col 1 = 0 → col 9 = 2 → col 24 ≠ 0 → col 7 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl170 hu a0
    let p1 := fun hu => cl274 a1 hu
    let p2 := fun hu => cl185 a0 hu
    let p3 := of_not_ne (fun hu => cl616 a2 hu p1 p2 a3)
    let p4 := fun hu => cl177 hu p3
    let p5 := of_not_ne (fun hu => cl2 p0 p4 hu)
    let p6 := fun hu => cl175 p5 hu
    let p7 := of_not_ne (fun hu => cl130 hu a4 p6)
    let p8 := fun hu => cl151 hu p3
    let p9 := fun hu => cl587 a0 hu
    let p10 := fun hu => cl271 a1 hu
    let p11 := of_not_ne (fun hu => cl70 p9 hu p10)
    let p12 := fun hu => cl249 hu p11
    let p13 := of_not_ne (fun hu => cl30 hu p12 a3)
    let p14 := fun hu => cl245 p13 hu
    let p15 := fun hu => cl418 hu
    let p16 := of_not_ne (fun hu => cl54 p14 p15 hu)
    let p17 := fun hu => cl307 p16 hu
    cl458 p7 p8 p17 p4
  have cl668 : col 41 = 0 → col 9 ≠ 1 → col 10 ≠ 0 → col 21 ≠ 0 → col 7 ≠ 2 → col 4 ≠ 2 → col 31 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl275 hu a0
    let p1 := of_not_ne (fun hu => cl38 p0 a1 hu)
    let p2 := fun hu => cl617 hu a1 a4
    let p3 := fun hu => cl399 a6 hu
    let p4 := fun hu => cl667 hu p1 p2 a4 p3
    let p5 := fun hu => cl242 hu a0
    let p6 := fun hu => cl274 p1 hu
    let p7 := of_not_ne (fun hu => cl98 p2 hu p6)
    let p8 := fun hu => cl240 hu p7
    let p9 := of_not_ne (fun hu => cl26 p5 p8 hu)
    let p10 := fun hu => cl184 hu p9
    let p11 := of_not_ne (fun hu => cl6 p4 hu p10)
    let p12 := fun hu => cl180 p11 hu
    let p13 := fun hu => cl611 hu
    let p14 := fun hu => cl271 p1 hu
    let p15 := of_not_ne (fun hu => cl70 p13 hu p14)
    let p16 := fun hu => cl249 hu p15
    let p17 := of_not_ne (fun hu => cl30 hu p16 a4)
    let p18 := fun hu => cl245 p17 hu
    let p19 := fun hu => cl418 hu
    let p20 := of_not_ne (fun hu => cl54 p18 p19 hu)
    let p21 := fun hu => cl307 p20 hu
    let p22 := fun hu => cl285 hu p7
    let p23 := fun hu => cl460 hu p22 a4 p2
    let p24 := of_not_ne (fun hu => cl666 p11 hu p21 p23 p3)
    let p25 := fun hu => cl368 hu p24
    let p26 := fun hu => cl372 hu a6
    let p27 := of_not_ne (fun hu => cl94 p25 p26 hu)
    let p28 := fun hu => cl361 hu p27
    let p29 := of_not_ne (fun hu => cl86 a3 hu p28)
    let p30 := fun hu => cl195 p11 hu
    let p31 := of_not_ne (fun hu => cl626 p29 p30 hu p25)
    let p32 := fun hu => cl202 hu p31
    let p33 := of_not_ne (fun hu => cl10 hu p12 p32)
    let p34 := fun hu => cl197 p33 hu
    let p35 := fun hu => cl219 hu p29
    let p36 := of_not_ne (fun hu => cl18 hu p35 a5)
    let p37 := fun hu => cl221 p36 hu
    let p38 := fun hu => cl379 p31 hu
    let p39 := of_not_ne (fun hu => cl106 p37 hu p38)
    let p40 := fun hu => cl342 hu p39
    let p41 := fun hu => cl212 hu a0
    let p42 := fun hu => cl268 p1 hu
    let p43 := of_not_ne (fun hu => cl42 a2 hu p42)
    let p44 := fun hu => cl204 hu p43
    let p45 := of_not_ne (fun hu => cl14 p41 p44 hu)
    let p46 := fun hu => cl208 p45 hu
    cl74 p34 p40 p46
  have cl669 : col 23 ≠ 0 → col 1 = 1 → col 38 ≠ 1 → col 21 ≠ 0 → col 4 ≠ 2 → col 23 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl180 a1 hu
    let p1 := of_not_ne (fun hu => cl94 a0 a5 hu)
    let p2 := fun hu => cl361 hu p1
    let p3 := of_not_ne (fun hu => cl86 a3 hu p2)
    let p4 := fun hu => cl195 a1 hu
    let p5 := of_not_ne (fun hu => cl626 p3 p4 hu a0)
    let p6 := fun hu => cl202 hu p5
    let p7 := of_not_ne (fun hu => cl10 hu p0 p6)
    let p8 := fun hu => cl197 p7 hu
    let p9 := fun hu => cl219 hu p3
    let p10 := of_not_ne (fun hu => cl18 hu p9 a4)
    let p11 := fun hu => cl221 p10 hu
    let p12 := fun hu => cl379 p5 hu
    let p13 := of_not_ne (fun hu => cl106 p11 hu p12)
    let p14 := fun hu => cl342 hu p13
    let p15 := of_not_ne (fun hu => cl74 p8 p14 hu)
    let p16 := of_not_ne (fun hu => cl438 p13 hu a4)
    let p17 := fun hu => cl209 hu p16
    cl623 p15 a2 p17
  have cl670 : col 1 = 1 → col 38 ≠ 1 → col 24 ≠ 0 → col 21 ≠ 0 → col 7 ≠ 2 → col 4 ≠ 2 → col 31 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl372 hu a6
    let p1 := of_not_ne (fun hu => cl669 hu a0 a1 a3 a5 p0)
    let p2 := fun hu => cl368 p1 hu
    let p3 := fun hu => cl186 a0 hu
    let p4 := fun hu => cl460 hu p3 a4 a2
    let p5 := fun hu => cl399 a6 hu
    let p6 := of_not_ne (fun hu => cl666 a0 p2 hu p4 p5)
    let p7 := fun hu => cl406 p6 hu
    let p8 := fun hu => cl444 hu p7 a2 p3
    let p9 := of_not_ne (fun hu => cl30 hu p8 a4)
    let p10 := fun hu => cl418 hu
    let p11 := fun hu => cl307 hu p6
    let p12 := of_not_ne (fun hu => cl54 hu p10 p11)
    cl245 p9 p12
  have cl671 : col 18 ≠ 1 → col 26 ≠ 0 → col 18 ≠ 0 → col 38 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl74 a2 a0 hu)
    let p1 := of_not_ne (fun hu => cl623 p0 a3 hu)
    let p2 := fun hu => cl208 hu p0
    let p3 := of_not_ne (fun hu => cl439 hu a1 a0 a4 p2)
    cl209 p1 p3
  have cl672 : col 26 ≠ 0 → col 40 = 1 → col 38 ≠ 2 → col 38 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl154 hu a3 a2)
    let p1 := fun hu => cl344 hu p0
    let p2 := of_not_ne (fun hu => cl671 hu a0 p1 a3 a4)
    let p3 := of_not_ne (fun hu => cl519 a1 p2 hu a2)
    let p4 := fun hu => cl342 p2 hu
    let p5 := of_not_ne (fun hu => cl106 a0 p4 hu)
    cl379 p3 p5
  have cl673 : col 1 = 2 → col 40 ≠ 0 → col 38 ≠ 1 → col 21 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl196 a0 hu
    let p1 := of_not_ne (fun hu => cl162 a1 hu p0)
    let p2 := fun hu => cl193 a0 hu
    let p3 := of_not_ne (fun hu => cl672 hu p1 p2 a2 a4)
    let p4 := fun hu => cl221 hu p3
    let p5 := of_not_ne (fun hu => cl18 p4 hu a4)
    let p6 := fun hu => cl219 p5 hu
    let p7 := fun hu => cl377 hu p3
    let p8 := fun hu => cl381 hu p1
    let p9 := of_not_ne (fun hu => cl102 p7 p8 hu)
    let p10 := fun hu => cl364 hu p9
    cl86 a3 p6 p10
  have cl674 : col 1 = 0 → col 6 ≠ 1 → col 24 ≠ 0 → col 27 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl170 hu a0
    let p1 := fun hu => cl182 a0 hu
    let p2 := of_not_ne (fun hu => cl26 p1 a1 hu)
    let p3 := fun hu => cl241 p2 hu
    let p4 := fun hu => cl185 a0 hu
    let p5 := fun hu => cl587 a0 hu
    let p6 := fun hu => cl446 hu p5 a3
    let p7 := of_not_ne (fun hu => cl616 a2 hu p3 p4 p6)
    let p8 := fun hu => cl177 hu p7
    let p9 := of_not_ne (fun hu => cl2 p0 p8 hu)
    let p10 := fun hu => cl151 hu p7
    let p11 := of_not_ne (fun hu => cl98 a2 hu p3)
    let p12 := fun hu => cl285 hu p11
    let p13 := fun hu => cl667 a0 hu a2 p6 a4
    let p14 := fun hu => cl445 hu a2 p12 a3 p13
    let p15 := fun hu => cl458 hu p10 p14 p8
    let p16 := of_not_ne (fun hu => cl130 p15 a4 hu)
    cl175 p9 p16
  have cl675 : col 39 = 2 → col 31 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl650 hu a1
    let p1 := of_not_ne (fun hu => cl126 p0 hu a1)
    let p2 := fun hu => cl234 hu p1
    let p3 := fun hu => cl238 hu a0
    let p4 := of_not_ne (fun hu => cl22 hu p2 p3)
    let p5 := fun hu => cl230 p4 hu
    let p6 := of_not_ne (fun hu => cl664 hu a0 a1)
    let p7 := fun hu => cl281 hu p6
    let p8 := fun hu => cl143 p6 hu
    let p9 := fun hu => cl388 hu a0
    let p10 := fun hu => cl226 hu a0
    let p11 := fun hu => cl665 hu p7 p8 p5 p9 p10 p0
    let p12 := fun hu => cl611 hu
    let p13 := fun hu => cl446 hu p12 p9
    let p14 := fun hu => cl668 hu p11 p7 p5 p13 p10 p1
    let p15 := fun hu => cl540 hu
    let p16 := of_not_ne (fun hu => cl166 p14 hu p15)
    let p17 := fun hu => cl243 hu p16
    let p18 := fun hu => cl617 hu p11 p13
    let p19 := fun hu => cl399 p1 hu
    let p20 := fun hu => cl674 hu p17 p18 p9 p19
    let p21 := fun hu => cl411 hu p16
    let p22 := fun hu => cl670 hu p21 p18 p5 p13 p10 p1
    let p23 := of_not_ne (fun hu => cl6 p20 p22 hu)
    let p24 := of_not_ne (fun hu => cl673 p23 hu p21 p5 p10)
    let p25 := fun hu => cl184 p23 hu
    let p26 := of_not_ne (fun hu => cl523 p24 p13 p0 hu p25)
    let p27 := fun hu => cl361 hu p26
    let p28 := of_not_ne (fun hu => cl86 p5 hu p27)
    let p29 := fun hu => cl219 hu p28
    let p30 := of_not_ne (fun hu => cl18 hu p29 p10)
    let p31 := fun hu => cl221 p30 hu
    let p32 := fun hu => cl193 p23 hu
    let p33 := of_not_ne (fun hu => cl154 hu p21 p32)
    let p34 := fun hu => cl344 hu p33
    let p35 := of_not_ne (fun hu => cl671 hu p31 p34 p21 p10)
    let p36 := fun hu => cl163 p24 hu
    let p37 := fun hu => cl374 hu p24
    let p38 := of_not_ne (fun hu => cl626 p28 p36 hu p37)
    let p39 := fun hu => cl379 p38 hu
    let p40 := of_not_ne (fun hu => cl106 p31 hu p39)
    cl342 p35 p40
  have cl676 : col 1 = 2 → col 41 = 1 → col 31 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl675 hu a2
    let p1 := of_not_ne (fun hu => cl658 p0 hu a2)
    let p2 := fun hu => cl243 hu a1
    let p3 := fun hu => cl643 a0 hu p2 a2
    let p4 := of_not_ne (fun hu => cl453 p1 hu p3)
    let p5 := fun hu => cl218 p4 hu
    let p6 := fun hu => cl221 p4 hu
    let p7 := fun hu => cl193 a0 hu
    let p8 := fun hu => cl411 hu a1
    let p9 := fun hu => cl20 p4 hu
    let p10 := fun hu => cl672 p6 hu p7 p8 p9
    let p11 := of_not_ne (fun hu => cl154 hu p8 p7)
    let p12 := fun hu => cl344 hu p11
    let p13 := of_not_ne (fun hu => cl671 hu p6 p12 p8 p9)
    let p14 := fun hu => cl342 p13 hu
    let p15 := of_not_ne (fun hu => cl106 p6 p14 hu)
    let p16 := fun hu => cl379 hu p15
    let p17 := of_not_ne (fun hu => cl673 a0 hu p8 p5 p9)
    let p18 := fun hu => cl374 hu p17
    let p19 := fun hu => cl626 hu p10 p16 p18
    let p20 := fun hu => cl599 a0 a2 p2 hu
    let p21 := fun hu => cl446 hu p20 p3
    let p22 := fun hu => cl650 hu a2
    let p23 := fun hu => cl184 a0 hu
    let p24 := of_not_ne (fun hu => cl523 p17 p21 p22 hu p23)
    let p25 := fun hu => cl361 hu p24
    cl86 p5 p19 p25
  have cl677 : col 27 ≠ 2 → col 7 ≠ 2 → col 41 = 1 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl243 hu a2
    let p1 := fun hu => cl276 hu a2
    let p2 := fun hu => cl617 hu p1 a1
    let p3 := fun hu => cl650 hu a3
    let p4 := of_not_ne (fun hu => cl126 p3 hu a3)
    let p5 := fun hu => cl399 p4 hu
    let p6 := fun hu => cl674 hu p0 p2 a0 p5
    let p7 := fun hu => cl676 hu a2 a3
    let p8 := of_not_ne (fun hu => cl6 p6 hu p7)
    let p9 := fun hu => cl411 hu a2
    let p10 := fun hu => cl675 hu a3
    let p11 := of_not_ne (fun hu => cl658 p10 hu a3)
    let p12 := of_not_ne (fun hu => cl453 p11 hu a0)
    let p13 := fun hu => cl218 p12 hu
    let p14 := fun hu => cl20 p12 hu
    cl670 p8 p9 p2 p13 a1 p14 p4
  have cl678 : col 7 ≠ 2 → col 41 = 1 → col 31 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl418 hu
    let p1 := of_not_ne (fun hu => cl677 hu a0 a1 a2)
    let p2 := fun hu => cl304 hu p1
    let p3 := of_not_ne (fun hu => cl54 hu p0 p2)
    let p4 := fun hu => cl245 hu p3
    let p5 := fun hu => cl611 hu
    let p6 := fun hu => cl337 hu p1
    let p7 := of_not_ne (fun hu => cl70 p5 hu p6)
    let p8 := fun hu => cl249 hu p7
    cl30 p4 p8 a0
  have cl679 : col 1 = 1 → col 41 = 1 → col 31 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl213 hu a1
    let p1 := fun hu => cl650 hu a2
    let p2 := of_not_ne (fun hu => cl126 p1 hu a2)
    let p3 := fun hu => cl399 p2 hu
    let p4 := of_not_ne (fun hu => cl678 hu a1 a2)
    let p5 := fun hu => cl256 p4 hu
    let p6 := fun hu => cl32 hu p4
    let p7 := fun hu => cl171 hu a0
    let p8 := fun hu => cl653 p5 p6 hu p7
    let p9 := of_not_ne (fun hu => cl130 hu p3 p8)
    let p10 := fun hu => cl395 hu p9
    let p11 := fun hu => cl675 hu a2
    let p12 := fun hu => cl435 hu
    let p13 := fun hu => cl611 hu
    let p14 := of_not_ne (fun hu => cl446 p4 p13 hu)
    let p15 := fun hu => cl262 hu p14
    let p16 := of_not_ne (fun hu => cl34 hu p12 p15)
    let p17 := fun hu => cl215 hu p16
    let p18 := of_not_ne (fun hu => cl602 a2 p10 p3 a0 p1 p11 hu p17)
    let p19 := of_not_ne (fun hu => cl558 p18 hu p17)
    let p20 := fun hu => cl211 hu p19
    let p21 := of_not_ne (fun hu => cl14 hu p0 p20)
    let p22 := fun hu => cl180 a0 hu
    let p23 := fun hu => cl372 hu p2
    let p24 := fun hu => cl189 a0 hu
    let p25 := of_not_ne (fun hu => cl122 p10 p24 hu)
    let p26 := fun hu => cl370 hu p25
    let p27 := of_not_ne (fun hu => cl94 hu p23 p26)
    let p28 := fun hu => cl374 p27 hu
    let p29 := fun hu => cl195 a0 hu
    let p30 := of_not_ne (fun hu => cl162 p28 p29 hu)
    let p31 := fun hu => cl382 hu p30
    let p32 := of_not_ne (fun hu => cl478 p18 hu p22 p31)
    cl206 p21 p32
  have cl680 : col 41 = 1 → col 31 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl679 hu a0 a1
    let p1 := fun hu => cl676 hu a0 a1
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl191 p2 hu
    let p4 := fun hu => cl411 hu a0
    let p5 := of_not_ne (fun hu => cl154 p3 p4 hu)
    let p6 := of_not_ne (fun hu => cl678 hu a0 a1)
    let p7 := fun hu => cl256 p6 hu
    let p8 := fun hu => cl32 hu p6
    let p9 := fun hu => cl601 hu p7 p8
    let p10 := fun hu => cl435 hu
    let p11 := fun hu => cl611 hu
    let p12 := of_not_ne (fun hu => cl446 p6 p11 hu)
    let p13 := fun hu => cl262 hu p12
    let p14 := of_not_ne (fun hu => cl34 hu p10 p13)
    let p15 := fun hu => cl215 hu p14
    let p16 := fun hu => cl675 hu a1
    let p17 := of_not_ne (fun hu => cl658 p16 hu a1)
    let p18 := fun hu => cl225 hu p17
    let p19 := of_not_ne (fun hu => cl18 p15 p18 hu)
    let p20 := fun hu => cl223 p19 hu
    let p21 := fun hu => cl650 hu a1
    let p22 := of_not_ne (fun hu => cl126 p21 hu a1)
    let p23 := fun hu => cl234 hu p22
    let p24 := of_not_ne (fun hu => cl642 p5 hu p0 p9 p20 p23 p16 p15)
    let p25 := fun hu => cl206 hu p24
    let p26 := fun hu => cl213 hu a0
    let p27 := of_not_ne (fun hu => cl14 p25 p26 hu)
    let p28 := fun hu => cl112 hu p12
    let p29 := of_not_ne (fun hu => cl580 p17 p25 hu p2 p28)
    cl211 p27 p29
  have cl681 : col 34 = 2 → col 10 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl298 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl278 hu p2
    let p4 := fun hu => cl211 hu a0
    let p5 := of_not_ne (fun hu => cl14 a2 hu p4)
    let p6 := fun hu => cl204 p5 hu
    cl42 p3 p6 a1
  have cl682 : col 4 ≠ 0 → col 7 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl650 hu a2
    let p1 := of_not_ne (fun hu => cl126 p0 hu a2)
    let p2 := fun hu => cl399 p1 hu
    let p3 := fun hu => cl680 hu a2
    let p4 := fun hu => cl539 a0 hu
    let p5 := of_not_ne (fun hu => cl166 hu p3 p4)
    let p6 := fun hu => cl275 hu p5
    let p7 := fun hu => cl610 a0 hu
    let p8 := fun hu => cl675 hu a2
    let p9 := of_not_ne (fun hu => cl658 p8 hu a2)
    let p10 := of_not_ne (fun hu => cl453 p9 a0 hu)
    let p11 := fun hu => cl337 hu p10
    let p12 := of_not_ne (fun hu => cl70 p7 hu p11)
    let p13 := fun hu => cl270 hu p12
    let p14 := of_not_ne (fun hu => cl38 p6 p13 hu)
    let p15 := fun hu => cl268 p14 hu
    let p16 := fun hu => cl212 hu p5
    let p17 := fun hu => cl681 hu p15 p16
    let p18 := fun hu => cl435 hu
    let p19 := fun hu => cl225 hu p9
    let p20 := of_not_ne (fun hu => cl18 a0 p19 hu)
    let p21 := fun hu => cl217 p20 hu
    let p22 := of_not_ne (fun hu => cl34 hu p18 p21)
    let p23 := fun hu => cl263 p22 hu
    let p24 := fun hu => cl112 hu p10
    let p25 := fun hu => cl223 p20 hu
    let p26 := fun hu => cl410 hu p5
    let p27 := of_not_ne (fun hu => cl640 p17 p9 hu p23 p24 p25 p26 p16 a0)
    let p28 := of_not_ne (fun hu => cl138 p23 hu p17)
    let p29 := fun hu => cl384 hu p28
    let p30 := of_not_ne (fun hu => cl602 a2 hu p2 p27 p0 p8 p29 a0)
    let p31 := fun hu => cl249 hu p12
    let p32 := of_not_ne (fun hu => cl30 a1 p31 hu)
    let p33 := fun hu => cl256 p32 hu
    let p34 := fun hu => cl171 hu p27
    let p35 := fun hu => cl418 hu
    let p36 := fun hu => cl304 hu p10
    let p37 := of_not_ne (fun hu => cl54 hu p35 p36)
    let p38 := fun hu => cl305 p37 hu
    let p39 := fun hu => cl565 hu p33 p34 p38
    let p40 := of_not_ne (fun hu => cl130 hu p2 p39)
    cl395 p30 p40
  have cl683 : col 7 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl611 hu
    let p1 := of_not_ne (fun hu => cl682 hu a0 a1)
    let p2 := fun hu => cl215 p1 hu
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl34 p2 p3 hu)
    let p5 := fun hu => cl262 p4 hu
    let p6 := fun hu => cl446 hu p0 p5
    let p7 := of_not_ne (fun hu => cl30 a0 hu p6)
    let p8 := fun hu => cl249 p7 hu
    let p9 := fun hu => cl680 hu a1
    let p10 := fun hu => cl540 hu
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl275 hu p11
    let p13 := fun hu => cl675 hu a1
    let p14 := of_not_ne (fun hu => cl658 p13 hu a1)
    let p15 := fun hu => cl408 hu p14
    let p16 := fun hu => cl221 p1 hu
    let p17 := fun hu => cl20 p1 hu
    let p18 := fun hu => cl629 hu p15 p16 p17
    let p19 := of_not_ne (fun hu => cl38 p12 p18 hu)
    let p20 := fun hu => cl271 p19 hu
    cl70 p0 p8 p20
  have cl684 : col 31 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl680 hu a1
    let p1 := fun hu => cl540 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl275 hu p2
    let p4 := fun hu => cl675 hu a1
    let p5 := of_not_ne (fun hu => cl658 p4 hu a1)
    let p6 := fun hu => cl408 hu p5
    let p7 := of_not_ne (fun hu => cl683 hu a1)
    let p8 := fun hu => cl245 p7 hu
    let p9 := fun hu => cl418 hu
    let p10 := of_not_ne (fun hu => cl54 p8 p9 hu)
    let p11 := fun hu => cl304 p10 hu
    let p12 := of_not_ne (fun hu => cl453 p5 hu p11)
    let p13 := fun hu => cl221 p12 hu
    let p14 := fun hu => cl20 p12 hu
    let p15 := fun hu => cl629 hu p6 p13 p14
    let p16 := of_not_ne (fun hu => cl38 p3 p15 hu)
    let p17 := fun hu => cl251 p7 hu
    let p18 := fun hu => cl32 p7 hu
    let p19 := of_not_ne (fun hu => cl126 a0 hu a1)
    let p20 := fun hu => cl399 p19 hu
    let p21 := fun hu => cl667 hu p16 p17 p18 p20
    let p22 := fun hu => cl242 hu p2
    let p23 := fun hu => cl274 p16 hu
    let p24 := of_not_ne (fun hu => cl98 p17 hu p23)
    let p25 := fun hu => cl240 hu p24
    let p26 := of_not_ne (fun hu => cl26 p22 p25 hu)
    let p27 := fun hu => cl184 hu p26
    let p28 := of_not_ne (fun hu => cl6 p21 hu p27)
    let p29 := fun hu => cl192 p28 hu
    let p30 := fun hu => cl218 p12 hu
    cl670 p28 p29 p17 p30 p18 p14 p19
  have cl686 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl128 a0 hu
    cl650 a0 p0
  have cl688 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl235 a0 hu
    let p1 := fun hu => cl650 hu p0
    cl684 p1 p0
  have cl689 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl355 a0 hu
    let p1 := fun hu => cl650 hu p0
    cl684 p1 p0
  have cl690 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl373 a0 hu
    let p1 := fun hu => cl650 hu p0
    cl684 p1 p0
  have cl691 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl400 hu a0
    let p1 := fun hu => cl650 hu p0
    cl684 p1 p0
  have cl692 : col 15 = 0 → False := fun a0 =>
    let p0 := fun hu => cl320 a0 hu
    let p1 := fun hu => cl427 hu
    let p2 := fun hu => cl689 hu
    cl82 p0 p1 p2
  have cl693 : col 20 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl689 hu
    cl82 a0 p0 p1
  have cl694 : col 33 = 0 → False := fun a0 =>
    let p0 := fun hu => cl356 hu a0
    cl693 p0
  have cl695 : col 9 = 2 → col 4 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl611 hu
    let p1 := fun hu => cl271 a0 hu
    let p2 := of_not_ne (fun hu => cl70 p0 hu p1)
    let p3 := fun hu => cl215 a1 hu
    let p4 := fun hu => cl435 hu
    let p5 := of_not_ne (fun hu => cl34 p3 p4 hu)
    let p6 := fun hu => cl262 p5 hu
    let p7 := fun hu => cl446 hu p0 p6
    let p8 := fun hu => cl613 p2 hu p7
    let p9 := fun hu => cl694 hu
    let p10 := fun hu => cl249 hu p2
    let p11 := of_not_ne (fun hu => cl30 hu p10 p7)
    let p12 := fun hu => cl245 p11 hu
    let p13 := fun hu => cl418 hu
    let p14 := of_not_ne (fun hu => cl54 p12 p13 hu)
    let p15 := fun hu => cl307 p14 hu
    let p16 := of_not_ne (fun hu => cl134 p9 hu p15)
    let p17 := fun hu => cl405 p16 hu
    let p18 := fun hu => cl41 hu a0
    let p19 := fun hu => cl617 hu p18 p7
    let p20 := fun hu => cl659 hu p17 p8 p19 p7
    let p21 := fun hu => cl402 hu p16
    let p22 := fun hu => cl691 hu
    let p23 := of_not_ne (fun hu => cl130 hu p21 p22)
    let p24 := fun hu => cl395 hu p23
    let p25 := fun hu => cl254 p11 hu
    let p26 := fun hu => cl666 hu p24 p15 p25 p21
    let p27 := of_not_ne (fun hu => cl6 p20 p26 hu)
    let p28 := fun hu => cl184 p27 hu
    let p29 := of_not_ne (fun hu => cl26 hu p8 p28)
    let p30 := fun hu => cl242 p29 hu
    let p31 := fun hu => cl686 hu
    let p32 := fun hu => cl690 hu
    let p33 := fun hu => cl523 hu p7 p31 p32 p28
    let p34 := fun hu => cl218 a1 hu
    let p35 := fun hu => cl20 a1 hu
    let p36 := of_not_ne (fun hu => cl673 p27 p33 hu p34 p35)
    let p37 := fun hu => cl411 p36 hu
    let p38 := fun hu => cl277 a0 hu
    cl166 p30 p37 p38
  have cl696 : col 41 = 1 → col 7 = 0 → col 4 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl694 hu
    let p1 := fun hu => cl245 a1 hu
    let p2 := fun hu => cl418 hu
    let p3 := of_not_ne (fun hu => cl54 p1 p2 hu)
    let p4 := fun hu => cl307 p3 hu
    let p5 := of_not_ne (fun hu => cl134 p0 hu p4)
    let p6 := fun hu => cl405 p5 hu
    let p7 := fun hu => cl243 hu a0
    let p8 := fun hu => cl251 a1 hu
    let p9 := fun hu => cl32 a1 hu
    let p10 := fun hu => cl659 hu p6 p7 p8 p9
    let p11 := fun hu => cl402 hu p5
    let p12 := fun hu => cl691 hu
    let p13 := of_not_ne (fun hu => cl130 hu p11 p12)
    let p14 := fun hu => cl395 hu p13
    let p15 := fun hu => cl254 a1 hu
    let p16 := fun hu => cl666 hu p14 p4 p15 p11
    let p17 := of_not_ne (fun hu => cl6 p10 p16 hu)
    let p18 := fun hu => cl686 hu
    let p19 := fun hu => cl690 hu
    let p20 := fun hu => cl184 p17 hu
    let p21 := fun hu => cl523 hu p9 p18 p19 p20
    let p22 := fun hu => cl411 hu a0
    let p23 := fun hu => cl218 a2 hu
    let p24 := fun hu => cl20 a2 hu
    cl673 p17 p21 p22 p23 p24
  have cl697 : col 41 = 0 → col 4 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl212 hu a0
    let p1 := fun hu => cl417 hu
    let p2 := fun hu => cl692 hu
    let p3 := fun hu => cl275 hu a0
    let p4 := fun hu => cl695 hu a1
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl221 a1 hu
    let p7 := fun hu => cl20 a1 hu
    let p8 := of_not_ne (fun hu => cl629 p5 hu p6 p7)
    let p9 := fun hu => cl324 hu p8
    let p10 := of_not_ne (fun hu => cl62 p2 p9 hu)
    let p11 := fun hu => cl292 hu p10
    let p12 := of_not_ne (fun hu => cl50 hu p1 p11)
    let p13 := fun hu => cl296 p12 hu
    let p14 := fun hu => cl215 a1 hu
    let p15 := fun hu => cl435 hu
    let p16 := of_not_ne (fun hu => cl34 p14 p15 hu)
    let p17 := fun hu => cl265 p16 hu
    let p18 := of_not_ne (fun hu => cl138 p13 hu p17)
    let p19 := fun hu => cl210 hu p18
    let p20 := fun hu => cl278 hu p12
    let p21 := fun hu => cl267 p5 hu
    let p22 := of_not_ne (fun hu => cl42 p20 p21 hu)
    let p23 := fun hu => cl205 hu p22
    cl14 p0 p19 p23
  have cl698 : col 4 = 0 → False := fun a0 =>
    let p0 := fun hu => cl697 hu a0
    let p1 := fun hu => cl540 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl696 p2 hu a0
    let p4 := fun hu => cl611 hu
    let p5 := fun hu => cl215 a0 hu
    let p6 := fun hu => cl435 hu
    let p7 := of_not_ne (fun hu => cl34 p5 p6 hu)
    let p8 := fun hu => cl262 p7 hu
    let p9 := fun hu => cl446 hu p4 p8
    let p10 := of_not_ne (fun hu => cl30 p3 hu p9)
    let p11 := fun hu => cl255 p10 hu
    let p12 := fun hu => cl243 hu p2
    let p13 := fun hu => cl276 hu p2
    let p14 := fun hu => cl617 hu p13 p9
    let p15 := fun hu => cl659 hu p11 p12 p14 p9
    let p16 := fun hu => cl686 hu
    let p17 := fun hu => cl690 hu
    let p18 := fun hu => cl252 p10 hu
    let p19 := of_not_ne (fun hu => cl98 p14 p18 hu)
    let p20 := fun hu => cl241 hu p19
    let p21 := fun hu => cl523 hu p9 p16 p17 p20
    let p22 := fun hu => cl411 hu p2
    let p23 := fun hu => cl218 a0 hu
    let p24 := fun hu => cl20 a0 hu
    let p25 := fun hu => cl673 hu p21 p22 p23 p24
    let p26 := of_not_ne (fun hu => cl6 p15 hu p25)
    let p27 := fun hu => cl695 hu a0
    let p28 := of_not_ne (fun hu => cl38 hu p13 p27)
    let p29 := fun hu => cl694 hu
    let p30 := fun hu => cl691 hu
    let p31 := fun hu => cl249 p10 hu
    let p32 := of_not_ne (fun hu => cl490 p28 p15 hu p29 p30 p31 p27)
    cl189 p26 p32
  have cl699 : col 7 = 1 → col 17 ≠ 1 → col 9 ≠ 2 → col 41 = 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl255 a0 hu
    let p1 := fun hu => cl243 hu a3
    let p2 := fun hu => cl276 hu a3
    let p3 := fun hu => cl33 a0 hu
    let p4 := fun hu => cl617 hu p2 p3
    let p5 := fun hu => cl659 hu p0 p1 p4 p3
    let p6 := of_not_ne (fun hu => cl38 hu p2 a2)
    let p7 := fun hu => cl694 hu
    let p8 := fun hu => cl691 hu
    let p9 := of_not_ne (fun hu => cl490 p6 p5 hu p7 p8 a1 a2)
    let p10 := fun hu => cl189 hu p9
    let p11 := of_not_ne (fun hu => cl6 p5 p10 hu)
    let p12 := fun hu => cl686 hu
    let p13 := fun hu => cl690 hu
    let p14 := fun hu => cl252 a0 hu
    let p15 := of_not_ne (fun hu => cl98 p4 p14 hu)
    let p16 := fun hu => cl241 hu p15
    let p17 := fun hu => cl523 hu p3 p12 p13 p16
    let p18 := fun hu => cl411 hu a3
    let p19 := fun hu => cl369 hu p9
    let p20 := of_not_ne (fun hu => cl94 hu p19 p13)
    let p21 := fun hu => cl359 hu p20
    cl673 p11 p17 p18 p21 a4
  have cl703 : col 7 = 2 → col 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl692 hu
    let p1 := fun hu => cl611 hu
    let p2 := fun hu => cl250 a0 hu
    let p3 := of_not_ne (fun hu => cl70 p1 hu p2)
    let p4 := fun hu => cl339 p3 hu
    let p5 := of_not_ne (fun hu => cl446 a0 p1 hu)
    let p6 := fun hu => cl388 p5 hu
    let p7 := fun hu => cl482 hu p0 p4 p6
    let p8 := fun hu => cl686 hu
    let p9 := fun hu => cl698 hu
    let p10 := fun hu => cl690 hu
    cl483 p7 a1 p8 p9 p6 p10
  have cl704 : col 7 = 1 → col 9 ≠ 2 → col 41 = 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl249 a0 hu
    cl699 a0 p0 a1 a2 a3
  have cl705 : col 9 ≠ 2 → col 41 = 1 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl694 hu
    let p1 := fun hu => cl704 hu a0 a1 a2
    let p2 := fun hu => cl698 hu
    let p3 := of_not_ne (fun hu => cl18 p2 hu a2)
    let p4 := fun hu => cl219 p3 hu
    let p5 := fun hu => cl703 hu p4
    let p6 := of_not_ne (fun hu => cl30 hu p1 p5)
    let p7 := fun hu => cl245 p6 hu
    let p8 := fun hu => cl418 hu
    let p9 := of_not_ne (fun hu => cl54 p7 p8 hu)
    let p10 := fun hu => cl307 p9 hu
    let p11 := of_not_ne (fun hu => cl134 p0 hu p10)
    let p12 := fun hu => cl405 p11 hu
    let p13 := fun hu => cl243 hu a1
    let p14 := fun hu => cl276 hu a1
    let p15 := of_not_ne (fun hu => cl38 hu p14 a0)
    let p16 := fun hu => cl272 p15 hu
    let p17 := fun hu => cl659 hu p12 p13 p16 p5
    let p18 := fun hu => cl402 hu p11
    let p19 := fun hu => cl691 hu
    let p20 := of_not_ne (fun hu => cl130 hu p18 p19)
    let p21 := fun hu => cl395 hu p20
    let p22 := fun hu => cl254 p6 hu
    let p23 := fun hu => cl666 hu p21 p10 p22 p18
    let p24 := of_not_ne (fun hu => cl6 p17 p23 hu)
    let p25 := fun hu => cl686 hu
    let p26 := fun hu => cl690 hu
    let p27 := fun hu => cl184 p24 hu
    let p28 := fun hu => cl523 hu p5 p25 p26 p27
    let p29 := fun hu => cl411 hu a1
    let p30 := of_not_ne (fun hu => cl673 p24 p28 p29 hu a2)
    let p31 := of_not_ne (fun hu => cl489 p10 p5 p16 p17 hu p0 p19)
    let p32 := fun hu => cl369 hu p31
    let p33 := of_not_ne (fun hu => cl94 hu p32 p26)
    cl359 p30 p33
  have cl706 : col 41 = 1 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl694 hu
    let p1 := fun hu => cl611 hu
    let p2 := of_not_ne (fun hu => cl705 hu a0 a1)
    let p3 := fun hu => cl271 p2 hu
    let p4 := of_not_ne (fun hu => cl70 p1 hu p3)
    let p5 := fun hu => cl249 hu p4
    let p6 := fun hu => cl698 hu
    let p7 := of_not_ne (fun hu => cl18 p6 hu a1)
    let p8 := fun hu => cl219 p7 hu
    let p9 := fun hu => cl703 hu p8
    let p10 := of_not_ne (fun hu => cl30 hu p5 p9)
    let p11 := fun hu => cl245 p10 hu
    let p12 := fun hu => cl418 hu
    let p13 := of_not_ne (fun hu => cl54 p11 p12 hu)
    let p14 := fun hu => cl307 p13 hu
    let p15 := of_not_ne (fun hu => cl134 p0 hu p14)
    let p16 := fun hu => cl405 p15 hu
    let p17 := fun hu => cl243 hu a0
    let p18 := fun hu => cl276 hu a0
    let p19 := fun hu => cl617 hu p18 p9
    let p20 := fun hu => cl659 hu p16 p17 p19 p9
    let p21 := fun hu => cl402 hu p15
    let p22 := fun hu => cl691 hu
    let p23 := of_not_ne (fun hu => cl130 hu p21 p22)
    let p24 := fun hu => cl395 hu p23
    let p25 := fun hu => cl254 p10 hu
    let p26 := fun hu => cl666 hu p24 p14 p25 p21
    let p27 := of_not_ne (fun hu => cl6 p20 p26 hu)
    let p28 := fun hu => cl686 hu
    let p29 := fun hu => cl690 hu
    let p30 := fun hu => cl184 p27 hu
    let p31 := fun hu => cl523 hu p9 p28 p29 p30
    let p32 := fun hu => cl411 hu a0
    let p33 := of_not_ne (fun hu => cl673 p27 p31 p32 hu a1)
    let p34 := of_not_ne (fun hu => cl489 p14 p9 p19 p20 hu p0 p22)
    let p35 := fun hu => cl369 hu p34
    let p36 := of_not_ne (fun hu => cl94 hu p35 p29)
    cl359 p33 p36
  have cl707 : col 9 = 2 → col 7 = 0 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl694 hu
    let p1 := fun hu => cl245 a1 hu
    let p2 := fun hu => cl418 hu
    let p3 := of_not_ne (fun hu => cl54 p1 p2 hu)
    let p4 := fun hu => cl307 p3 hu
    let p5 := of_not_ne (fun hu => cl134 p0 hu p4)
    let p6 := fun hu => cl402 hu p5
    let p7 := fun hu => cl691 hu
    let p8 := of_not_ne (fun hu => cl130 hu p6 p7)
    let p9 := fun hu => cl254 a1 hu
    let p10 := fun hu => cl405 p5 hu
    let p11 := fun hu => cl251 a1 hu
    let p12 := fun hu => cl274 a0 hu
    let p13 := of_not_ne (fun hu => cl98 p11 hu p12)
    let p14 := fun hu => cl240 hu p13
    let p15 := fun hu => cl32 a1 hu
    let p16 := fun hu => cl659 hu p10 p14 p11 p15
    let p17 := fun hu => cl706 hu a2
    let p18 := fun hu => cl277 a0 hu
    let p19 := of_not_ne (fun hu => cl166 hu p17 p18)
    let p20 := fun hu => cl242 hu p19
    let p21 := of_not_ne (fun hu => cl26 p20 p14 hu)
    let p22 := fun hu => cl184 hu p21
    let p23 := of_not_ne (fun hu => cl6 p16 hu p22)
    let p24 := fun hu => cl171 hu p23
    cl458 p8 p9 p4 p24
  have cl708 : col 7 = 0 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl688 hu
    let p1 := fun hu => cl698 hu
    let p2 := fun hu => cl694 hu
    let p3 := fun hu => cl706 hu a1
    let p4 := fun hu => cl540 hu
    let p5 := of_not_ne (fun hu => cl166 hu p3 p4)
    let p6 := fun hu => cl275 hu p5
    let p7 := fun hu => cl707 hu a0 a1
    let p8 := of_not_ne (fun hu => cl38 p6 hu p7)
    let p9 := of_not_ne (fun hu => cl561 p0 p1 p2 p8 hu)
    let p10 := fun hu => cl281 hu p9
    let p11 := fun hu => cl267 p8 hu
    let p12 := of_not_ne (fun hu => cl42 p10 p11 hu)
    let p13 := fun hu => cl245 a0 hu
    let p14 := fun hu => cl418 hu
    let p15 := of_not_ne (fun hu => cl54 p13 p14 hu)
    let p16 := fun hu => cl304 p15 hu
    let p17 := fun hu => cl692 hu
    let p18 := fun hu => cl556 hu p17 p0 p1 p2 p8
    let p19 := of_not_ne (fun hu => cl512 p16 p10 p18 hu p1 p7)
    let p20 := fun hu => cl686 hu
    let p21 := fun hu => cl547 p19 hu p20 p0 p1 p2 p8
    let p22 := fun hu => cl417 hu
    let p23 := of_not_ne (fun hu => cl50 p21 p22 hu)
    cl280 p12 p23
  have cl709 : col 4 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl688 hu
    let p1 := fun hu => cl698 hu
    let p2 := fun hu => cl694 hu
    let p3 := fun hu => cl706 hu a0
    let p4 := fun hu => cl540 hu
    let p5 := of_not_ne (fun hu => cl166 hu p3 p4)
    let p6 := fun hu => cl275 hu p5
    let p7 := fun hu => cl611 hu
    let p8 := fun hu => cl708 hu a0
    let p9 := of_not_ne (fun hu => cl18 p1 hu a0)
    let p10 := fun hu => cl219 p9 hu
    let p11 := fun hu => cl703 hu p10
    let p12 := of_not_ne (fun hu => cl30 p8 hu p11)
    let p13 := fun hu => cl249 p12 hu
    let p14 := of_not_ne (fun hu => cl70 p7 p13 hu)
    let p15 := fun hu => cl271 hu p14
    let p16 := of_not_ne (fun hu => cl38 p6 hu p15)
    let p17 := of_not_ne (fun hu => cl561 p0 p1 p2 p16 hu)
    let p18 := fun hu => cl281 hu p17
    let p19 := fun hu => cl267 p16 hu
    let p20 := of_not_ne (fun hu => cl42 p18 p19 hu)
    let p21 := fun hu => cl337 p14 hu
    let p22 := fun hu => cl692 hu
    let p23 := fun hu => cl556 hu p22 p0 p1 p2 p16
    let p24 := of_not_ne (fun hu => cl512 p21 p18 p23 hu p1 p15)
    let p25 := fun hu => cl686 hu
    let p26 := fun hu => cl547 p24 hu p25 p0 p1 p2 p16
    let p27 := fun hu => cl417 hu
    let p28 := of_not_ne (fun hu => cl50 p26 p27 hu)
    cl280 p20 p28
  have cl711 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl217 hu a0
    cl709 p0
  have cl712 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl220 hu a0
    cl709 p0
  have cl713 : col 26 = 2 → False := fun a0 =>
    let p0 := fun hu => cl223 hu a0
    cl709 p0
  have cl714 : col 39 = 2 → False := fun a0 =>
    let p0 := fun hu => cl226 hu a0
    cl709 p0
  have cl715 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl711 hu
    cl34 a0 p0 p1
  have cl716 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl260 hu a0
    cl715 p0
  have cl717 : col 34 = 0 → False := fun a0 =>
    let p0 := fun hu => cl263 hu a0
    cl715 p0
  have cl718 : col 13 = 2 → col 9 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl307 a0 hu
    let p1 := fun hu => cl247 hu a0
    let p2 := fun hu => cl688 hu
    let p3 := fun hu => cl698 hu
    let p4 := fun hu => cl694 hu
    let p5 := fun hu => cl716 hu
    let p6 := fun hu => cl304 a0 hu
    let p7 := of_not_ne (fun hu => cl110 p5 hu p6)
    let p8 := fun hu => cl387 p7 hu
    let p9 := fun hu => cl714 hu
    let p10 := of_not_ne (fun hu => cl158 hu p8 p9)
    let p11 := fun hu => cl407 hu p10
    let p12 := fun hu => cl561 p2 p3 p4 hu p11
    let p13 := fun hu => cl617 hu p12 p1
    let p14 := of_not_ne (fun hu => cl134 p4 hu p0)
    let p15 := fun hu => cl405 p14 hu
    let p16 := of_not_ne (fun hu => cl38 hu p12 a1)
    let p17 := fun hu => cl275 p16 hu
    let p18 := fun hu => cl540 hu
    let p19 := of_not_ne (fun hu => cl166 p17 hu p18)
    let p20 := fun hu => cl243 hu p19
    let p21 := fun hu => cl659 hu p15 p20 p13 p1
    let p22 := fun hu => cl236 hu p10
    let p23 := of_not_ne (fun hu => cl22 p22 hu p2)
    let p24 := fun hu => cl231 p23 hu
    let p25 := fun hu => cl712 hu
    let p26 := of_not_ne (fun hu => cl86 hu p24 p25)
    let p27 := fun hu => cl359 p26 hu
    let p28 := fun hu => cl690 hu
    let p29 := of_not_ne (fun hu => cl94 p27 hu p28)
    let p30 := fun hu => cl369 p29 hu
    let p31 := fun hu => cl691 hu
    cl489 p0 p1 p13 p21 p30 p4 p31
  have cl719 : col 27 ≠ 2 → col 9 = 0 → col 9 ≠ 2 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl716 hu
    let p1 := of_not_ne (fun hu => cl110 p0 hu a0)
    let p2 := fun hu => cl387 p1 hu
    let p3 := fun hu => cl714 hu
    let p4 := of_not_ne (fun hu => cl158 hu p2 p3)
    let p5 := fun hu => cl236 hu p4
    let p6 := fun hu => cl688 hu
    let p7 := of_not_ne (fun hu => cl22 p5 hu p6)
    let p8 := fun hu => cl231 p7 hu
    let p9 := fun hu => cl712 hu
    let p10 := of_not_ne (fun hu => cl86 hu p8 p9)
    let p11 := fun hu => cl269 a1 hu
    let p12 := fun hu => cl446 hu p11 a0
    let p13 := of_not_ne (fun hu => cl30 a3 hu p12)
    let p14 := fun hu => cl255 p13 hu
    let p15 := fun hu => cl275 a1 hu
    let p16 := fun hu => cl540 hu
    let p17 := of_not_ne (fun hu => cl166 p15 hu p16)
    let p18 := fun hu => cl243 hu p17
    let p19 := fun hu => cl272 a1 hu
    let p20 := fun hu => cl659 hu p14 p18 p19 p12
    let p21 := fun hu => cl694 hu
    let p22 := fun hu => cl691 hu
    let p23 := fun hu => cl249 p13 hu
    let p24 := of_not_ne (fun hu => cl490 a1 p20 hu p21 p22 p23 a2)
    let p25 := fun hu => cl369 hu p24
    let p26 := fun hu => cl690 hu
    let p27 := of_not_ne (fun hu => cl94 hu p25 p26)
    cl359 p10 p27
  have cl720 : col 30 = 1 → col 1 ≠ 0 → col 11 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl189 hu a0
    let p1 := of_not_ne (fun hu => cl6 a1 p0 hu)
    let p2 := fun hu => cl187 p1 hu
    let p3 := of_not_ne (fun hu => cl46 hu a2 p2)
    let p4 := fun hu => cl287 p3 hu
    let p5 := fun hu => cl396 a0 hu
    let p6 := fun hu => cl691 hu
    let p7 := of_not_ne (fun hu => cl130 hu p5 p6)
    let p8 := fun hu => cl173 hu p7
    let p9 := fun hu => cl172 hu p1
    let p10 := of_not_ne (fun hu => cl2 p8 hu p9)
    let p11 := fun hu => cl177 p10 hu
    cl150 p4 p11 a3
  have cl721 : col 1 = 1 → col 21 = 1 → col 3 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl698 hu
    let p1 := fun hu => cl360 a1 hu
    let p2 := fun hu => cl690 hu
    let p3 := of_not_ne (fun hu => cl94 hu p1 p2)
    let p4 := fun hu => cl374 p3 hu
    let p5 := fun hu => cl195 a0 hu
    let p6 := of_not_ne (fun hu => cl162 p4 p5 hu)
    let p7 := fun hu => cl382 hu p6
    let p8 := of_not_ne (fun hu => cl481 a1 hu p0 p7)
    let p9 := of_not_ne (fun hu => cl558 p8 hu p0)
    let p10 := fun hu => cl211 hu p9
    let p11 := of_not_ne (fun hu => cl14 hu a2 p10)
    let p12 := fun hu => cl180 a0 hu
    let p13 := of_not_ne (fun hu => cl478 p8 hu p12 p7)
    cl206 p11 p13
  have cl722 : col 1 ≠ 0 → col 1 ≠ 1 → col 30 ≠ 0 → col 11 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl720 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl6 a0 a1 hu)
    let p2 := fun hu => cl190 p1 hu
    cl122 a2 p0 p2
  have cl723 : col 9 = 0 → col 9 ≠ 2 → col 7 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl692 hu
    let p1 := fun hu => cl269 a0 hu
    let p2 := of_not_ne (fun hu => cl719 hu a0 a1 a2)
    let p3 := fun hu => cl337 hu p2
    let p4 := of_not_ne (fun hu => cl70 p1 hu p3)
    let p5 := fun hu => cl339 p4 hu
    let p6 := fun hu => cl714 hu
    let p7 := fun hu => cl482 hu p0 p5 p6
    let p8 := fun hu => cl686 hu
    let p9 := fun hu => cl698 hu
    let p10 := fun hu => cl690 hu
    let p11 := of_not_ne (fun hu => cl483 p7 hu p8 p9 p6 p10)
    let p12 := fun hu => cl275 a0 hu
    let p13 := fun hu => cl540 hu
    let p14 := of_not_ne (fun hu => cl166 p12 hu p13)
    let p15 := fun hu => cl213 hu p14
    let p16 := fun hu => cl721 hu p11 p15
    let p17 := fun hu => cl360 p11 hu
    let p18 := of_not_ne (fun hu => cl94 hu p17 p10)
    let p19 := fun hu => cl368 p18 hu
    let p20 := fun hu => cl272 a0 hu
    let p21 := fun hu => cl249 hu p4
    let p22 := of_not_ne (fun hu => cl30 a2 p21 hu)
    let p23 := fun hu => cl253 p22 hu
    let p24 := of_not_ne (fun hu => cl98 p20 hu p23)
    let p25 := fun hu => cl285 hu p24
    let p26 := fun hu => cl256 p22 hu
    let p27 := of_not_ne (fun hu => cl722 hu p16 p19 p25 p26)
    let p28 := fun hu => cl191 p27 hu
    let p29 := fun hu => cl411 hu p14
    let p30 := of_not_ne (fun hu => cl154 p28 p29 hu)
    let p31 := fun hu => cl694 hu
    let p32 := fun hu => cl713 hu
    let p33 := of_not_ne (fun hu => cl642 p30 hu p16 p31 p32 p7 p6 p9)
    let p34 := fun hu => cl206 hu p33
    let p35 := of_not_ne (fun hu => cl14 p34 p15 hu)
    let p36 := fun hu => cl688 hu
    let p37 := of_not_ne (fun hu => cl603 p36 p8 hu p6 p5)
    let p38 := fun hu => cl236 p37 hu
    let p39 := of_not_ne (fun hu => cl158 p38 hu p6)
    let p40 := fun hu => cl716 hu
    let p41 := of_not_ne (fun hu => cl580 p39 p34 hu p27 p40)
    let p42 := of_not_ne (fun hu => cl681 p41 hu p34)
    cl205 p35 p42
  have cl724 : col 9 ≠ 0 → col 9 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl688 hu
    let p1 := fun hu => cl686 hu
    let p2 := fun hu => cl714 hu
    let p3 := fun hu => cl692 hu
    let p4 := fun hu => cl698 hu
    let p5 := fun hu => cl694 hu
    let p6 := of_not_ne (fun hu => cl38 a0 hu a1)
    let p7 := fun hu => cl556 hu p3 p0 p4 p5 p6
    let p8 := of_not_ne (fun hu => cl603 p0 p1 hu p2 p7)
    let p9 := fun hu => cl578 p6 hu
    let p10 := fun hu => cl270 p6 hu
    let p11 := of_not_ne (fun hu => cl70 p9 p10 hu)
    let p12 := fun hu => cl337 p11 hu
    let p13 := fun hu => cl453 hu p4 p12
    let p14 := of_not_ne (fun hu => cl158 hu p13 p2)
    cl236 p8 p14
  have cl725 : col 9 ≠ 2 → col 7 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl723 hu a0 a1
    cl724 p0 a0
  have cl726 : col 3 ≠ 0 → col 1 = 0 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl688 hu
    let p1 := fun hu => cl686 hu
    let p2 := fun hu => cl714 hu
    let p3 := fun hu => cl41 hu a2
    let p4 := fun hu => cl268 a2 hu
    let p5 := fun hu => cl622 hu p3 p4
    let p6 := of_not_ne (fun hu => cl603 p0 p1 hu p2 p5)
    let p7 := fun hu => cl681 hu p4 a0
    let p8 := fun hu => cl716 hu
    let p9 := fun hu => cl580 hu a0 p7 a1 p8
    let p10 := of_not_ne (fun hu => cl158 hu p9 p2)
    cl236 p6 p10
  have cl727 : col 1 = 0 → col 1 ≠ 1 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl191 a0 hu
    let p1 := of_not_ne (fun hu => cl726 hu a0 a2)
    let p2 := fun hu => cl206 p1 hu
    let p3 := fun hu => cl694 hu
    let p4 := fun hu => cl713 hu
    let p5 := fun hu => cl692 hu
    let p6 := fun hu => cl41 hu a2
    let p7 := fun hu => cl268 a2 hu
    let p8 := fun hu => cl622 hu p6 p7
    let p9 := fun hu => cl714 hu
    let p10 := fun hu => cl482 hu p5 p8 p9
    let p11 := fun hu => cl695 a2 hu
    let p12 := fun hu => cl642 hu p2 a1 p3 p4 p10 p9 p11
    let p13 := of_not_ne (fun hu => cl154 p0 hu p12)
    let p14 := fun hu => cl212 p1 hu
    let p15 := fun hu => cl277 a2 hu
    let p16 := of_not_ne (fun hu => cl166 p14 hu p15)
    cl411 p13 p16
  have cl728 : col 1 ≠ 1 → col 7 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl688 hu
    let p1 := fun hu => cl686 hu
    let p2 := fun hu => cl714 hu
    let p3 := of_not_ne (fun hu => cl725 hu a1)
    let p4 := fun hu => cl41 hu p3
    let p5 := fun hu => cl268 p3 hu
    let p6 := fun hu => cl622 hu p4 p5
    let p7 := of_not_ne (fun hu => cl603 p0 p1 hu p2 p6)
    let p8 := fun hu => cl236 p7 hu
    let p9 := of_not_ne (fun hu => cl158 p8 hu p2)
    let p10 := fun hu => cl717 hu
    let p11 := fun hu => cl716 hu
    let p12 := fun hu => cl713 hu
    let p13 := fun hu => cl727 hu a0 p3
    let p14 := fun hu => cl692 hu
    let p15 := fun hu => cl482 hu p14 p6 p2
    let p16 := fun hu => cl698 hu
    let p17 := fun hu => cl690 hu
    let p18 := of_not_ne (fun hu => cl483 p15 hu p1 p16 p2 p17)
    let p19 := fun hu => cl360 p18 hu
    let p20 := of_not_ne (fun hu => cl94 hu p19 p17)
    let p21 := fun hu => cl368 p20 hu
    let p22 := fun hu => cl611 hu
    let p23 := fun hu => cl271 p3 hu
    let p24 := of_not_ne (fun hu => cl70 p22 hu p23)
    let p25 := fun hu => cl249 hu p24
    let p26 := of_not_ne (fun hu => cl30 a1 p25 hu)
    let p27 := fun hu => cl256 p26 hu
    let p28 := of_not_ne (fun hu => cl722 p13 a0 p21 hu p27)
    let p29 := fun hu => cl285 p28 hu
    let p30 := fun hu => cl274 p3 hu
    let p31 := of_not_ne (fun hu => cl98 hu p29 p30)
    let p32 := fun hu => cl239 hu p31
    let p33 := of_not_ne (fun hu => cl6 p13 a0 hu)
    let p34 := fun hu => cl184 p33 hu
    let p35 := of_not_ne (fun hu => cl26 p32 hu p34)
    let p36 := fun hu => cl243 p35 hu
    let p37 := fun hu => cl540 hu
    let p38 := of_not_ne (fun hu => cl166 hu p36 p37)
    let p39 := fun hu => cl410 hu p38
    let p40 := fun hu => cl212 hu p38
    let p41 := of_not_ne (fun hu => cl640 hu p9 a0 p10 p11 p12 p39 p40 p16)
    cl681 p41 p5 p40
  have cl729 : col 7 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl717 hu
    let p1 := of_not_ne (fun hu => cl728 hu a0)
    let p2 := fun hu => cl692 hu
    let p3 := of_not_ne (fun hu => cl725 hu a0)
    let p4 := fun hu => cl41 hu p3
    let p5 := fun hu => cl268 p3 hu
    let p6 := fun hu => cl622 hu p4 p5
    let p7 := fun hu => cl714 hu
    let p8 := fun hu => cl482 hu p2 p6 p7
    let p9 := fun hu => cl686 hu
    let p10 := fun hu => cl698 hu
    let p11 := fun hu => cl690 hu
    let p12 := of_not_ne (fun hu => cl483 p8 hu p9 p10 p7 p11)
    let p13 := of_not_ne (fun hu => cl721 p1 p12 hu)
    let p14 := fun hu => cl210 p13 hu
    let p15 := fun hu => cl15 hu p13
    let p16 := fun hu => cl681 hu p5 p15
    cl138 p0 p14 p16
  have cl732 : col 13 = 0 → False := fun a0 =>
    let p0 := fun hu => cl245 hu a0
    cl729 p0
  have cl735 : col 13 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl732 hu
    let p1 := fun hu => cl418 hu
    cl54 p0 p1 a0
  have cl736 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl304 hu a0
    cl735 p0
  have cl740 : col 27 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl716 hu
    let p1 := fun hu => cl736 hu
    cl110 p0 a0 p1
  have cl745 : col 17 = 2 → False := fun a0 =>
    let p0 := fun hu => cl271 hu a0
    let p1 := fun hu => cl718 hu p0
    cl735 p1
  have cl748 : col 17 = 1 → False := fun a0 =>
    let p0 := fun hu => cl336 a0 hu
    cl740 p0
  have cl751 : False := 
    let p0 := fun hu => cl611 hu
    let p1 := fun hu => cl748 hu
    let p2 := fun hu => cl745 hu
    cl70 p0 p1 p2
  exact cl751
