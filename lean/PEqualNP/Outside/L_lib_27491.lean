import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27491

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

end PEqualNP.Outside.L_lib_27491

open PEqualNP.Outside.L_lib_27491 in
theorem PEqualNP.Outside.L_lib_27491 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 12), (0, 20), (0, 28), (0, 33), (1, 3), (1, 6), (1, 11), (1, 37), (2, 9), (2, 18), (2, 21), (2, 34), (2, 39), (3, 8), (3, 17), (3, 20), (4, 25), (4, 26), (4, 38), (5, 12), (5, 15), (5, 38), (6, 16), (6, 23), (6, 35), (7, 9), (7, 24), (7, 32), (7, 34), (8, 19), (8, 23), (8, 35), (9, 29), (10, 13), (10, 14), (10, 38), (11, 20), (11, 23), (11, 33), (12, 19), (12, 29), (13, 25), (13, 26), (13, 27), (14, 15), (14, 25), (14, 30), (15, 26), (15, 27), (16, 24), (16, 36), (16, 37), (17, 23), (17, 33), (17, 37), (18, 25), (18, 29), (19, 20), (19, 32), (21, 25), (21, 40), (22, 24), (22, 34), (22, 36), (22, 39), (24, 35), (25, 28), (26, 30), (27, 38), (28, 31), (28, 40), (29, 32), (30, 38), (31, 33), (31, 36), (31, 37), (32, 35), (36, 40), (39, 40)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 13) (col0 25) (col0 n)
  have h : ∀ e ∈ [(0, 12), (0, 20), (0, 28), (0, 33), (1, 3), (1, 6), (1, 11), (1, 37), (2, 9), (2, 18), (2, 21), (2, 34), (2, 39), (3, 8), (3, 17), (3, 20), (4, 25), (4, 26), (4, 38), (5, 12), (5, 15), (5, 38), (6, 16), (6, 23), (6, 35), (7, 9), (7, 24), (7, 32), (7, 34), (8, 19), (8, 23), (8, 35), (9, 29), (10, 13), (10, 14), (10, 38), (11, 20), (11, 23), (11, 33), (12, 19), (12, 29), (13, 25), (13, 26), (13, 27), (14, 15), (14, 25), (14, 30), (15, 26), (15, 27), (16, 24), (16, 36), (16, 37), (17, 23), (17, 33), (17, 37), (18, 25), (18, 29), (19, 20), (19, 32), (21, 25), (21, 40), (22, 24), (22, 34), (22, 36), (22, 39), (24, 35), (25, 28), (26, 30), (27, 38), (28, 31), (28, 40), (29, 32), (30, 38), (31, 33), (31, 36), (31, 37), (32, 35), (36, 40), (39, 40)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 13) (col0 25) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 13 = 0 := perm_left (col0 13) (col0 25)
  have cv0 : col 25 = 1 := perm_right (col0 13) (col0 25) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e78 := (peel h).1
  have cl0 : col 13 ≠ 0 → False := fun h => h cu0
  have cl1 : col 25 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl4 : col 0 = 0 → col 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl9 : col 1 = 1 → col 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl16 : col 3 = 0 → col 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl27 : col 6 = 0 → col 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl28 : col 6 = 0 → col 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl29 : col 6 = 1 → col 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl35 : col 8 = 0 → col 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl36 : col 8 = 0 → col 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl37 : col 8 = 1 → col 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl49 : col 11 = 1 → col 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl71 : col 17 = 0 → col 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl80 : col 19 = 0 → col 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl83 : col 20 = 0 → col 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl96 : col 23 = 0 → col 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl129 : col 31 = 1 → col 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl133 : col 32 = 1 → col 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl136 : col 33 = 0 → col 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl141 : col 34 = 1 → col 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl144 : col 35 = 0 → col 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl145 : col 35 = 1 → col 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl148 : col 36 = 0 → col 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl153 : col 37 = 1 → col 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 0 = 0 → col 12 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl167 : col 0 = 1 → col 12 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl168 : col 0 = 2 → col 12 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl169 : col 0 = 0 → col 20 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl170 : col 0 = 1 → col 20 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl171 : col 0 = 2 → col 20 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl172 : col 0 = 0 → col 28 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl174 : col 0 = 2 → col 28 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl175 : col 0 = 0 → col 33 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl176 : col 0 = 1 → col 33 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl177 : col 0 = 2 → col 33 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl178 : col 1 = 0 → col 3 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl179 : col 1 = 1 → col 3 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl180 : col 1 = 2 → col 3 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl181 : col 1 = 0 → col 6 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl182 : col 1 = 1 → col 6 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl183 : col 1 = 2 → col 6 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl184 : col 1 = 0 → col 11 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl185 : col 1 = 1 → col 11 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl186 : col 1 = 2 → col 11 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl187 : col 1 = 0 → col 37 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl188 : col 1 = 1 → col 37 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl189 : col 1 = 2 → col 37 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl190 : col 2 = 0 → col 9 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl191 : col 2 = 1 → col 9 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl192 : col 2 = 2 → col 9 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl193 : col 2 = 0 → col 18 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl195 : col 2 = 2 → col 18 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl196 : col 2 = 0 → col 21 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl198 : col 2 = 2 → col 21 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl199 : col 2 = 0 → col 34 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl200 : col 2 = 1 → col 34 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl201 : col 2 = 2 → col 34 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl202 : col 2 = 0 → col 39 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl203 : col 2 = 1 → col 39 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl204 : col 2 = 2 → col 39 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl205 : col 3 = 0 → col 8 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl206 : col 3 = 1 → col 8 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl207 : col 3 = 2 → col 8 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl208 : col 3 = 0 → col 17 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl209 : col 3 = 1 → col 17 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl210 : col 3 = 2 → col 17 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl211 : col 3 = 0 → col 20 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl212 : col 3 = 1 → col 20 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl213 : col 3 = 2 → col 20 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl215 : col 4 = 1 → col 25 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl219 : col 4 = 2 → col 26 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl220 : col 4 = 0 → col 38 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl224 : col 5 = 1 → col 12 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl226 : col 5 = 0 → col 15 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl228 : col 5 = 2 → col 15 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl229 : col 5 = 0 → col 38 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl231 : col 5 = 2 → col 38 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl232 : col 6 = 0 → col 16 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl233 : col 6 = 1 → col 16 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl234 : col 6 = 2 → col 16 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl235 : col 6 = 0 → col 23 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl236 : col 6 = 1 → col 23 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl237 : col 6 = 2 → col 23 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl238 : col 6 = 0 → col 35 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl239 : col 6 = 1 → col 35 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl240 : col 6 = 2 → col 35 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl241 : col 7 = 0 → col 9 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl242 : col 7 = 1 → col 9 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl243 : col 7 = 2 → col 9 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl244 : col 7 = 0 → col 24 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl245 : col 7 = 1 → col 24 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl246 : col 7 = 2 → col 24 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl247 : col 7 = 0 → col 32 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl248 : col 7 = 1 → col 32 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl249 : col 7 = 2 → col 32 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl250 : col 7 = 0 → col 34 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl251 : col 7 = 1 → col 34 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl252 : col 7 = 2 → col 34 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl253 : col 8 = 0 → col 19 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl254 : col 8 = 1 → col 19 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl255 : col 8 = 2 → col 19 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl256 : col 8 = 0 → col 23 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl257 : col 8 = 1 → col 23 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl258 : col 8 = 2 → col 23 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl259 : col 8 = 0 → col 35 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl260 : col 8 = 1 → col 35 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl261 : col 8 = 2 → col 35 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl262 : col 9 = 0 → col 29 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl263 : col 9 = 1 → col 29 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl264 : col 9 = 2 → col 29 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl265 : col 10 = 0 → col 13 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl270 : col 10 = 2 → col 14 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl272 : col 10 = 1 → col 38 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl274 : col 11 = 0 → col 20 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl275 : col 11 = 1 → col 20 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl276 : col 11 = 2 → col 20 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl277 : col 11 = 0 → col 23 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl278 : col 11 = 1 → col 23 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl279 : col 11 = 2 → col 23 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl280 : col 11 = 0 → col 33 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl281 : col 11 = 1 → col 33 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl282 : col 11 = 2 → col 33 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl283 : col 12 = 0 → col 19 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl285 : col 12 = 2 → col 19 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl286 : col 12 = 0 → col 29 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl287 : col 12 = 1 → col 29 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl288 : col 12 = 2 → col 29 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl292 : col 13 = 0 → col 26 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl295 : col 13 = 0 → col 27 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl298 : col 14 = 0 → col 15 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl300 : col 14 = 2 → col 15 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl302 : col 14 = 1 → col 25 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl304 : col 14 = 0 → col 30 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl306 : col 14 = 2 → col 30 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl308 : col 15 = 1 → col 26 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl309 : col 15 = 2 → col 26 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl311 : col 15 = 1 → col 27 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl312 : col 15 = 2 → col 27 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl313 : col 16 = 0 → col 24 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl314 : col 16 = 1 → col 24 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl315 : col 16 = 2 → col 24 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl316 : col 16 = 0 → col 36 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl317 : col 16 = 1 → col 36 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl318 : col 16 = 2 → col 36 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl319 : col 16 = 0 → col 37 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl320 : col 16 = 1 → col 37 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl321 : col 16 = 2 → col 37 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl322 : col 17 = 0 → col 23 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl323 : col 17 = 1 → col 23 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl324 : col 17 = 2 → col 23 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl325 : col 17 = 0 → col 33 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl326 : col 17 = 1 → col 33 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl327 : col 17 = 2 → col 33 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl328 : col 17 = 0 → col 37 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl329 : col 17 = 1 → col 37 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl330 : col 17 = 2 → col 37 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl332 : col 18 = 1 → col 25 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl334 : col 18 = 0 → col 29 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl336 : col 18 = 2 → col 29 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl337 : col 19 = 0 → col 20 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl338 : col 19 = 1 → col 20 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl339 : col 19 = 2 → col 20 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl340 : col 19 = 0 → col 32 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl341 : col 19 = 1 → col 32 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl342 : col 19 = 2 → col 32 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl344 : col 21 = 1 → col 25 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl346 : col 21 = 0 → col 40 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl348 : col 21 = 2 → col 40 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl349 : col 22 = 0 → col 24 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl350 : col 22 = 1 → col 24 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl351 : col 22 = 2 → col 24 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl352 : col 22 = 0 → col 34 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl353 : col 22 = 1 → col 34 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl354 : col 22 = 2 → col 34 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl355 : col 22 = 0 → col 36 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl356 : col 22 = 1 → col 36 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl357 : col 22 = 2 → col 36 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl358 : col 22 = 0 → col 39 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl359 : col 22 = 1 → col 39 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl360 : col 22 = 2 → col 39 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl361 : col 24 = 0 → col 35 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl362 : col 24 = 1 → col 35 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl363 : col 24 = 2 → col 35 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl365 : col 25 = 1 → col 28 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl368 : col 26 = 1 → col 30 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl369 : col 26 = 2 → col 30 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl371 : col 27 = 1 → col 38 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl372 : col 27 = 2 → col 38 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl373 : col 28 = 0 → col 31 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl375 : col 28 = 2 → col 31 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl376 : col 28 = 0 → col 40 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl378 : col 28 = 2 → col 40 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl379 : col 29 = 0 → col 32 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl380 : col 29 = 1 → col 32 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl381 : col 29 = 2 → col 32 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl382 : col 30 = 0 → col 38 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl383 : col 30 = 1 → col 38 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl384 : col 30 = 2 → col 38 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl385 : col 31 = 0 → col 33 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl386 : col 31 = 1 → col 33 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl387 : col 31 = 2 → col 33 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl388 : col 31 = 0 → col 36 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl389 : col 31 = 1 → col 36 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl390 : col 31 = 2 → col 36 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl391 : col 31 = 0 → col 37 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl392 : col 31 = 1 → col 37 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl393 : col 31 = 2 → col 37 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl394 : col 32 = 0 → col 35 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl395 : col 32 = 1 → col 35 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl396 : col 32 = 2 → col 35 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl397 : col 36 = 0 → col 40 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl398 : col 36 = 1 → col 40 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl399 : col 36 = 2 → col 40 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl400 : col 39 = 0 → col 40 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl401 : col 39 = 1 → col 40 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl402 : col 39 = 2 → col 40 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl407 : col 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl215 a0 p0
  have cl408 : col 10 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl265 a0 p0
  have cl409 : col 26 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl292 p0 a0
  have cl410 : col 27 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl295 p0 a0
  have cl411 : col 14 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl302 a0 p0
  have cl412 : col 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl332 a0 p0
  have cl413 : col 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl344 a0 p0
  have cl414 : col 28 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl365 p0 a0
  have cl415 : col 33 = 2 → col 11 ≠ 1 → col 3 ≠ 1 → col 32 ≠ 2 → col 8 ≠ 2 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl282 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a1 p0)
    let p2 := fun hu => cl274 p1 hu
    let p3 := fun hu => cl177 hu a0
    let p4 := of_not_ne (fun hu => cl2 a6 hu p3)
    let p5 := fun hu => cl170 p4 hu
    let p6 := of_not_ne (fun hu => cl82 p2 p5 hu)
    let p7 := fun hu => cl213 hu p6
    let p8 := of_not_ne (fun hu => cl14 hu a2 p7)
    let p9 := fun hu => cl205 p8 hu
    let p10 := of_not_ne (fun hu => cl34 p9 hu a4)
    let p11 := fun hu => cl254 p10 hu
    let p12 := fun hu => cl339 hu p6
    let p13 := of_not_ne (fun hu => cl78 hu p11 p12)
    let p14 := fun hu => cl340 p13 hu
    let p15 := of_not_ne (fun hu => cl130 p14 hu a3)
    let p16 := fun hu => cl380 hu p15
    let p17 := fun hu => cl283 hu p13
    let p18 := fun hu => cl167 p4 hu
    let p19 := of_not_ne (fun hu => cl50 p17 p18 hu)
    let p20 := fun hu => cl288 p19 hu
    cl118 a5 p16 p20
  have cl416 : col 35 = 2 → col 6 ≠ 1 → col 33 ≠ 1 → col 17 ≠ 2 → col 1 ≠ 2 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl240 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu a1 p0)
    let p2 := fun hu => cl235 p1 hu
    let p3 := fun hu => cl181 hu p1
    let p4 := of_not_ne (fun hu => cl6 p3 hu a4)
    let p5 := fun hu => cl185 p4 hu
    let p6 := fun hu => cl179 p4 hu
    let p7 := fun hu => cl396 hu a0
    let p8 := fun hu => cl261 hu a0
    let p9 := fun hu => cl415 hu p5 p6 p7 p8 a5 a6
    let p10 := of_not_ne (fun hu => cl134 hu a2 p9)
    let p11 := fun hu => cl325 hu p10
    let p12 := of_not_ne (fun hu => cl70 p11 hu a3)
    let p13 := fun hu => cl323 p12 hu
    let p14 := fun hu => cl280 hu p10
    let p15 := of_not_ne (fun hu => cl46 p14 p5 hu)
    let p16 := fun hu => cl279 p15 hu
    cl94 p2 p13 p16
  have cl417 : col 11 = 2 → col 19 ≠ 0 → col 17 = 1 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl209 hu a2
    let p1 := fun hu => cl323 a2 hu
    let p2 := fun hu => cl279 a0 hu
    let p3 := of_not_ne (fun hu => cl94 hu p1 p2)
    let p4 := fun hu => cl256 hu p3
    let p5 := of_not_ne (fun hu => cl34 p4 a3 hu)
    let p6 := fun hu => cl207 hu p5
    let p7 := of_not_ne (fun hu => cl14 hu p0 p6)
    let p8 := fun hu => cl211 p7 hu
    let p9 := fun hu => cl255 p5 hu
    let p10 := of_not_ne (fun hu => cl78 a1 hu p9)
    let p11 := fun hu => cl338 p10 hu
    let p12 := fun hu => cl276 a0 hu
    cl82 p8 p11 p12
  have cl418 : col 1 = 0 → col 17 = 1 → col 8 ≠ 1 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl178 a0 hu
    let p1 := fun hu => cl209 hu a1
    let p2 := of_not_ne (fun hu => cl14 p0 p1 hu)
    let p3 := fun hu => cl207 p2 hu
    let p4 := of_not_ne (fun hu => cl34 hu a2 p3)
    let p5 := fun hu => cl323 a1 hu
    let p6 := fun hu => cl181 a0 hu
    let p7 := of_not_ne (fun hu => cl26 p6 a3 hu)
    let p8 := fun hu => cl237 p7 hu
    let p9 := of_not_ne (fun hu => cl94 hu p5 p8)
    cl256 p4 p9
  have cl419 : col 33 = 0 → col 32 ≠ 1 → col 8 ≠ 1 → col 6 ≠ 1 → col 17 ≠ 2 → col 1 ≠ 2 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl280 hu a0
    let p1 := fun hu => cl325 hu a0
    let p2 := of_not_ne (fun hu => cl70 p1 hu a4)
    let p3 := fun hu => cl418 hu p2 a2 a3
    let p4 := of_not_ne (fun hu => cl6 p3 hu a5)
    let p5 := fun hu => cl185 p4 hu
    let p6 := of_not_ne (fun hu => cl46 p0 p5 hu)
    let p7 := of_not_ne (fun hu => cl417 p6 hu p2 a2)
    let p8 := fun hu => cl283 hu p7
    let p9 := fun hu => cl340 p7 hu
    let p10 := of_not_ne (fun hu => cl130 p9 a1 hu)
    let p11 := fun hu => cl381 hu p10
    let p12 := of_not_ne (fun hu => cl118 a6 hu p11)
    let p13 := fun hu => cl287 hu p12
    let p14 := fun hu => cl337 p7 hu
    let p15 := fun hu => cl276 p6 hu
    let p16 := of_not_ne (fun hu => cl82 p14 hu p15)
    let p17 := fun hu => cl170 hu p16
    let p18 := of_not_ne (fun hu => cl2 a7 p17 hu)
    let p19 := fun hu => cl168 p18 hu
    cl50 p8 p13 p19
  have cl420 : col 17 = 1 → col 20 ≠ 1 → col 11 ≠ 2 → col 8 ≠ 1 → col 6 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl209 hu a0
    let p1 := fun hu => cl418 hu a0 a3 a4
    let p2 := of_not_ne (fun hu => cl6 p1 hu a5)
    let p3 := fun hu => cl185 p2 hu
    let p4 := of_not_ne (fun hu => cl46 hu p3 a2)
    let p5 := fun hu => cl274 p4 hu
    let p6 := of_not_ne (fun hu => cl82 p5 a1 hu)
    let p7 := fun hu => cl213 hu p6
    let p8 := of_not_ne (fun hu => cl14 hu p0 p7)
    let p9 := fun hu => cl277 p4 hu
    let p10 := fun hu => cl323 a0 hu
    let p11 := of_not_ne (fun hu => cl94 p9 p10 hu)
    let p12 := fun hu => cl258 hu p11
    let p13 := of_not_ne (fun hu => cl34 hu a3 p12)
    cl205 p8 p13
  have cl421 : col 1 = 1 → col 3 ≠ 0 → col 20 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl185 a0 hu
    let p1 := of_not_ne (fun hu => cl46 hu p0 a3)
    let p2 := fun hu => cl274 p1 hu
    let p3 := fun hu => cl179 a0 hu
    let p4 := of_not_ne (fun hu => cl14 a1 p3 hu)
    let p5 := fun hu => cl213 p4 hu
    cl82 p2 a2 p5
  have cl422 : col 37 = 2 → col 39 = 1 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl378 hu a2
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl172 hu p2
    let p4 := fun hu => cl373 p2 hu
    let p5 := fun hu => cl393 hu a0
    let p6 := of_not_ne (fun hu => cl126 p4 hu p5)
    let p7 := fun hu => cl389 p6 hu
    let p8 := fun hu => cl399 hu a2
    let p9 := of_not_ne (fun hu => cl146 hu p7 p8)
    let p10 := fun hu => cl316 hu p9
    let p11 := fun hu => cl321 hu a0
    let p12 := of_not_ne (fun hu => cl66 p10 hu p11)
    let p13 := fun hu => cl314 p12 hu
    let p14 := fun hu => cl355 hu p9
    let p15 := fun hu => cl359 hu a1
    let p16 := of_not_ne (fun hu => cl90 p14 p15 hu)
    let p17 := fun hu => cl351 p16 hu
    let p18 := of_not_ne (fun hu => cl98 hu p13 p17)
    let p19 := fun hu => cl361 p18 hu
    let p20 := fun hu => cl233 hu p12
    let p21 := fun hu => cl386 p6 hu
    let p22 := fun hu => cl330 hu a0
    let p23 := fun hu => cl189 hu a0
    let p24 := fun hu => cl412 hu
    let p25 := fun hu => cl413 hu
    let p26 := fun hu => cl348 hu a2
    let p27 := of_not_ne (fun hu => cl86 hu p25 p26)
    let p28 := fun hu => cl196 hu p27
    let p29 := fun hu => cl203 hu a1
    let p30 := of_not_ne (fun hu => cl10 p28 p29 hu)
    let p31 := fun hu => cl195 p30 hu
    let p32 := of_not_ne (fun hu => cl74 hu p24 p31)
    let p33 := fun hu => cl334 p32 hu
    let p34 := fun hu => cl416 hu p20 p21 p22 p23 p33 p3
    let p35 := of_not_ne (fun hu => cl142 p19 hu p34)
    let p36 := fun hu => cl395 hu p35
    let p37 := fun hu => cl260 hu p35
    let p38 := fun hu => cl419 hu p36 p37 p20 p22 p23 p33 p3
    let p39 := of_not_ne (fun hu => cl134 p38 p21 hu)
    let p40 := fun hu => cl177 hu p39
    let p41 := of_not_ne (fun hu => cl2 p3 hu p40)
    let p42 := fun hu => cl170 p41 hu
    let p43 := fun hu => cl282 hu p39
    let p44 := fun hu => cl420 hu p42 p43 p37 p20 p23
    let p45 := of_not_ne (fun hu => cl70 hu p44 p22)
    let p46 := fun hu => cl322 p45 hu
    let p47 := fun hu => cl208 hu p45
    let p48 := fun hu => cl421 hu p47 p42 p43
    let p49 := of_not_ne (fun hu => cl6 hu p48 p23)
    let p50 := fun hu => cl184 p49 hu
    let p51 := of_not_ne (fun hu => cl46 p50 hu p43)
    let p52 := fun hu => cl278 p51 hu
    let p53 := fun hu => cl181 p49 hu
    let p54 := of_not_ne (fun hu => cl26 p53 p20 hu)
    let p55 := fun hu => cl237 p54 hu
    cl94 p46 p52 p55
  have cl423 : col 32 = 2 → col 7 ≠ 1 → col 2 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl249 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu a1 p0)
    let p2 := fun hu => cl241 p1 hu
    let p3 := fun hu => cl192 a2 hu
    let p4 := of_not_ne (fun hu => cl38 p2 hu p3)
    let p5 := fun hu => cl412 hu
    let p6 := fun hu => cl195 a2 hu
    let p7 := of_not_ne (fun hu => cl74 hu p5 p6)
    let p8 := fun hu => cl334 p7 hu
    let p9 := fun hu => cl381 hu a0
    let p10 := of_not_ne (fun hu => cl118 p8 hu p9)
    cl263 p4 p10
  have cl424 : col 32 = 1 → col 19 ≠ 2 → col 12 ≠ 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl341 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu p0 a1)
    let p2 := fun hu => cl283 hu p1
    let p3 := fun hu => cl380 hu a0
    let p4 := of_not_ne (fun hu => cl118 a3 p3 hu)
    let p5 := fun hu => cl288 hu p4
    cl50 p2 a2 p5
  have cl425 : col 35 = 1 → col 8 ≠ 0 → col 23 ≠ 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl239 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu p0 a3)
    let p2 := fun hu => cl235 p1 hu
    let p3 := fun hu => cl260 hu a0
    let p4 := of_not_ne (fun hu => cl34 a1 p3 hu)
    let p5 := fun hu => cl258 p4 hu
    cl94 p2 a2 p5
  have cl426 : col 35 = 0 → col 32 ≠ 1 → col 24 ≠ 2 → col 2 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl394 hu a0
    let p1 := of_not_ne (fun hu => cl130 p0 a1 hu)
    let p2 := fun hu => cl361 hu a0
    let p3 := of_not_ne (fun hu => cl98 p2 hu a2)
    let p4 := fun hu => cl245 hu p3
    cl423 p1 p4 a3
  have cl427 : col 33 = 2 → col 20 ≠ 1 → col 1 ≠ 1 → col 39 = 1 → col 40 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl378 hu a4
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl373 p2 hu
    let p4 := fun hu => cl387 hu a0
    let p5 := of_not_ne (fun hu => cl126 p3 hu p4)
    let p6 := fun hu => cl392 p5 hu
    let p7 := fun hu => cl422 hu a3 a4
    let p8 := of_not_ne (fun hu => cl150 hu p6 p7)
    let p9 := fun hu => cl328 hu p8
    let p10 := fun hu => cl327 hu a0
    let p11 := of_not_ne (fun hu => cl70 p9 hu p10)
    let p12 := fun hu => cl209 hu p11
    let p13 := fun hu => cl187 hu p8
    let p14 := of_not_ne (fun hu => cl6 p13 a2 hu)
    let p15 := fun hu => cl180 p14 hu
    let p16 := of_not_ne (fun hu => cl14 hu p12 p15)
    let p17 := fun hu => cl211 p16 hu
    let p18 := of_not_ne (fun hu => cl82 p17 a1 hu)
    let p19 := fun hu => cl339 hu p18
    let p20 := fun hu => cl172 hu p2
    let p21 := fun hu => cl177 hu a0
    let p22 := of_not_ne (fun hu => cl2 p20 hu p21)
    let p23 := fun hu => cl167 p22 hu
    let p24 := fun hu => cl412 hu
    let p25 := fun hu => cl413 hu
    let p26 := fun hu => cl348 hu a4
    let p27 := of_not_ne (fun hu => cl86 hu p25 p26)
    let p28 := fun hu => cl196 hu p27
    let p29 := fun hu => cl203 hu a3
    let p30 := of_not_ne (fun hu => cl10 p28 p29 hu)
    let p31 := fun hu => cl195 p30 hu
    let p32 := of_not_ne (fun hu => cl74 hu p24 p31)
    let p33 := fun hu => cl334 p32 hu
    let p34 := fun hu => cl424 hu p19 p23 p33
    let p35 := fun hu => cl389 p5 hu
    let p36 := fun hu => cl399 hu a4
    let p37 := of_not_ne (fun hu => cl146 hu p35 p36)
    let p38 := fun hu => cl355 hu p37
    let p39 := fun hu => cl359 hu a3
    let p40 := of_not_ne (fun hu => cl90 p38 p39 hu)
    let p41 := fun hu => cl351 p40 hu
    let p42 := fun hu => cl426 hu p34 p41 p30
    let p43 := fun hu => cl205 p16 hu
    let p44 := fun hu => cl323 p11 hu
    let p45 := fun hu => cl183 p14 hu
    let p46 := fun hu => cl425 hu p43 p44 p45
    let p47 := of_not_ne (fun hu => cl142 p42 p46 hu)
    let p48 := fun hu => cl396 hu p47
    let p49 := of_not_ne (fun hu => cl130 hu p34 p48)
    let p50 := fun hu => cl340 hu p49
    let p51 := fun hu => cl261 hu p47
    let p52 := of_not_ne (fun hu => cl34 p43 hu p51)
    let p53 := fun hu => cl254 p52 hu
    cl78 p50 p53 p19
  have cl428 : col 17 = 1 → col 3 ≠ 0 → col 1 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl329 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu p0 a3)
    let p2 := fun hu => cl187 hu p1
    let p3 := fun hu => cl209 hu a0
    let p4 := of_not_ne (fun hu => cl14 a1 p3 hu)
    let p5 := fun hu => cl180 hu p4
    cl6 p2 a2 p5
  have cl429 : col 1 = 0 → col 17 ≠ 1 → col 23 ≠ 0 → col 6 ≠ 2 → col 33 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl184 a0 hu
    let p1 := of_not_ne (fun hu => cl46 p0 hu a5)
    let p2 := fun hu => cl281 p1 hu
    let p3 := of_not_ne (fun hu => cl134 hu p2 a4)
    let p4 := fun hu => cl325 hu p3
    let p5 := fun hu => cl181 a0 hu
    let p6 := of_not_ne (fun hu => cl26 p5 hu a3)
    let p7 := fun hu => cl236 p6 hu
    let p8 := of_not_ne (fun hu => cl94 a2 p7 hu)
    let p9 := fun hu => cl324 hu p8
    cl70 p4 a1 p9
  have cl430 : col 33 = 1 → col 20 ≠ 1 → col 11 ≠ 2 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl281 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu p0 a2)
    let p2 := fun hu => cl274 p1 hu
    let p3 := fun hu => cl176 hu a0
    let p4 := of_not_ne (fun hu => cl2 a3 p3 hu)
    let p5 := fun hu => cl171 p4 hu
    cl82 p2 a1 p5
  have cl431 : col 8 = 0 → col 23 ≠ 1 → col 17 ≠ 0 → col 1 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl205 hu a0
    let p1 := fun hu => cl428 hu p0 a3 a4
    let p2 := of_not_ne (fun hu => cl70 a2 p1 hu)
    let p3 := fun hu => cl256 a0 hu
    let p4 := of_not_ne (fun hu => cl94 p3 a1 hu)
    cl324 p2 p4
  have cl432 : col 3 ≠ 0 → col 3 ≠ 1 → col 17 ≠ 0 → col 1 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl428 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl14 a0 a1 hu)
    let p2 := fun hu => cl210 p1 hu
    cl70 a2 p0 p2
  have cl433 : col 35 = 2 → col 8 ≠ 0 → col 17 ≠ 0 → col 20 ≠ 1 → col 1 ≠ 1 → col 37 ≠ 2 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl261 hu a0
    let p1 := of_not_ne (fun hu => cl34 a1 hu p0)
    let p2 := fun hu => cl254 p1 hu
    let p3 := fun hu => cl206 hu p1
    let p4 := of_not_ne (fun hu => cl432 hu p3 a2 a4 a5)
    let p5 := fun hu => cl211 p4 hu
    let p6 := of_not_ne (fun hu => cl82 p5 a3 hu)
    let p7 := fun hu => cl339 hu p6
    let p8 := of_not_ne (fun hu => cl78 hu p2 p7)
    let p9 := fun hu => cl340 p8 hu
    let p10 := fun hu => cl171 hu p6
    let p11 := of_not_ne (fun hu => cl2 a7 hu p10)
    let p12 := fun hu => cl167 p11 hu
    let p13 := fun hu => cl424 hu p7 p12 a6
    let p14 := fun hu => cl396 hu a0
    cl130 p9 p13 p14
  have cl434 : col 32 ≠ 1 → col 35 = 0 → col 2 = 2 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl426 a1 a0 hu a2)
    let p1 := fun hu => cl351 hu p0
    let p2 := of_not_ne (fun hu => cl90 hu a3 p1)
    let p3 := fun hu => cl352 p2 hu
    let p4 := fun hu => cl394 hu a1
    let p5 := of_not_ne (fun hu => cl130 p4 a0 hu)
    let p6 := of_not_ne (fun hu => cl423 p5 hu a2)
    let p7 := fun hu => cl251 p6 hu
    let p8 := fun hu => cl201 a2 hu
    cl138 p3 p7 p8
  have cl435 : col 19 = 2 → col 8 ≠ 0 → col 17 ≠ 0 → col 20 ≠ 1 → col 1 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl339 a0 hu
    let p1 := of_not_ne (fun hu => cl82 hu a3 p0)
    let p2 := fun hu => cl211 hu p1
    let p3 := fun hu => cl255 hu a0
    let p4 := of_not_ne (fun hu => cl34 a1 hu p3)
    let p5 := fun hu => cl206 hu p4
    cl432 p2 p5 a2 a4 a5
  have cl436 : col 32 = 1 → col 19 ≠ 2 → col 20 ≠ 1 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl424 a0 a1 hu a3)
    let p1 := fun hu => cl167 hu p0
    let p2 := of_not_ne (fun hu => cl2 a4 p1 hu)
    let p3 := fun hu => cl341 hu a0
    let p4 := of_not_ne (fun hu => cl78 hu p3 a1)
    let p5 := fun hu => cl337 p4 hu
    let p6 := of_not_ne (fun hu => cl82 p5 a2 hu)
    cl171 p2 p6
  have cl437 : col 20 ≠ 1 → col 11 ≠ 2 → col 1 ≠ 1 → col 39 = 1 → col 40 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl359 hu a3
    let p1 := fun hu => cl414 hu
    let p2 := fun hu => cl378 hu a4
    let p3 := of_not_ne (fun hu => cl114 hu p1 p2)
    let p4 := fun hu => cl172 hu p3
    let p5 := fun hu => cl430 hu a0 a1 p4
    let p6 := fun hu => cl427 hu a0 a2 a3 a4
    let p7 := of_not_ne (fun hu => cl134 hu p5 p6)
    let p8 := fun hu => cl280 hu p7
    let p9 := of_not_ne (fun hu => cl46 p8 hu a1)
    let p10 := fun hu => cl278 p9 hu
    let p11 := fun hu => cl325 hu p7
    let p12 := fun hu => cl422 hu a3 a4
    let p13 := fun hu => cl431 hu p10 p11 a2 p12
    let p14 := fun hu => cl435 hu p13 p11 a0 a2 p12
    let p15 := fun hu => cl412 hu
    let p16 := fun hu => cl413 hu
    let p17 := fun hu => cl348 hu a4
    let p18 := of_not_ne (fun hu => cl86 hu p16 p17)
    let p19 := fun hu => cl196 hu p18
    let p20 := fun hu => cl203 hu a3
    let p21 := of_not_ne (fun hu => cl10 p19 p20 hu)
    let p22 := fun hu => cl195 p21 hu
    let p23 := of_not_ne (fun hu => cl74 hu p15 p22)
    let p24 := fun hu => cl334 p23 hu
    let p25 := fun hu => cl436 hu p14 a0 p24 p4
    let p26 := fun hu => cl434 p25 hu p21 p0
    let p27 := fun hu => cl433 hu p13 p11 a0 a2 p12 p24 p4
    let p28 := of_not_ne (fun hu => cl142 p26 hu p27)
    let p29 := of_not_ne (fun hu => cl425 p28 p13 p10 hu)
    let p30 := fun hu => cl183 hu p29
    let p31 := of_not_ne (fun hu => cl6 hu a2 p30)
    let p32 := fun hu => cl187 p31 hu
    let p33 := of_not_ne (fun hu => cl150 p32 hu p12)
    let p34 := fun hu => cl320 hu p33
    let p35 := fun hu => cl234 p29 hu
    let p36 := of_not_ne (fun hu => cl66 hu p34 p35)
    let p37 := fun hu => cl313 p36 hu
    let p38 := fun hu => cl362 hu p28
    let p39 := of_not_ne (fun hu => cl98 p37 p38 hu)
    let p40 := fun hu => cl351 hu p39
    let p41 := of_not_ne (fun hu => cl90 hu p0 p40)
    let p42 := fun hu => cl352 p41 hu
    let p43 := fun hu => cl201 p21 hu
    let p44 := of_not_ne (fun hu => cl138 p42 hu p43)
    let p45 := fun hu => cl251 hu p44
    let p46 := fun hu => cl246 hu p39
    let p47 := of_not_ne (fun hu => cl30 hu p45 p46)
    let p48 := fun hu => cl423 hu p45 p21
    let p49 := of_not_ne (fun hu => cl130 hu p25 p48)
    cl247 p47 p49
  have cl438 : col 11 ≠ 2 → col 1 ≠ 1 → col 39 = 1 → col 40 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl412 hu
    let p1 := fun hu => cl413 hu
    let p2 := fun hu => cl348 hu a3
    let p3 := of_not_ne (fun hu => cl86 hu p1 p2)
    let p4 := fun hu => cl196 hu p3
    let p5 := fun hu => cl203 hu a2
    let p6 := of_not_ne (fun hu => cl10 p4 p5 hu)
    let p7 := fun hu => cl195 p6 hu
    let p8 := of_not_ne (fun hu => cl74 hu p0 p7)
    let p9 := fun hu => cl334 p8 hu
    let p10 := of_not_ne (fun hu => cl437 hu a0 a1 a2 a3)
    let p11 := fun hu => cl338 hu p10
    let p12 := fun hu => cl212 hu p10
    let p13 := fun hu => cl275 hu p10
    let p14 := of_not_ne (fun hu => cl46 hu p13 a0)
    let p15 := fun hu => cl184 hu p14
    let p16 := of_not_ne (fun hu => cl6 p15 a1 hu)
    let p17 := fun hu => cl180 p16 hu
    let p18 := of_not_ne (fun hu => cl14 hu p12 p17)
    let p19 := fun hu => cl205 p18 hu
    let p20 := fun hu => cl277 p14 hu
    let p21 := fun hu => cl208 p18 hu
    let p22 := fun hu => cl280 p14 hu
    let p23 := fun hu => cl414 hu
    let p24 := fun hu => cl378 hu a3
    let p25 := of_not_ne (fun hu => cl114 hu p23 p24)
    let p26 := fun hu => cl172 hu p25
    let p27 := fun hu => cl170 hu p10
    let p28 := of_not_ne (fun hu => cl2 p26 p27 hu)
    let p29 := fun hu => cl177 p28 hu
    let p30 := of_not_ne (fun hu => cl134 p22 hu p29)
    let p31 := fun hu => cl326 hu p30
    let p32 := of_not_ne (fun hu => cl70 p21 p31 hu)
    let p33 := fun hu => cl324 p32 hu
    let p34 := of_not_ne (fun hu => cl94 p20 hu p33)
    let p35 := fun hu => cl257 hu p34
    let p36 := of_not_ne (fun hu => cl34 p19 p35 hu)
    let p37 := fun hu => cl255 p36 hu
    let p38 := of_not_ne (fun hu => cl78 hu p11 p37)
    let p39 := fun hu => cl283 hu p38
    let p40 := fun hu => cl168 p28 hu
    let p41 := of_not_ne (fun hu => cl50 p39 hu p40)
    let p42 := fun hu => cl287 p41 hu
    let p43 := fun hu => cl340 p38 hu
    let p44 := fun hu => cl236 hu p34
    let p45 := fun hu => cl183 p16 hu
    let p46 := of_not_ne (fun hu => cl26 hu p44 p45)
    let p47 := fun hu => cl238 p46 hu
    let p48 := fun hu => cl261 p36 hu
    let p49 := of_not_ne (fun hu => cl142 p47 hu p48)
    let p50 := fun hu => cl395 hu p49
    let p51 := of_not_ne (fun hu => cl130 p43 p50 hu)
    let p52 := fun hu => cl381 hu p51
    cl118 p9 p42 p52
  have cl439 : col 24 = 2 → col 32 ≠ 1 → col 2 = 2 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl351 hu a0
    let p1 := of_not_ne (fun hu => cl90 hu a3 p0)
    let p2 := fun hu => cl352 p1 hu
    let p3 := fun hu => cl201 a2 hu
    let p4 := of_not_ne (fun hu => cl138 p2 hu p3)
    let p5 := fun hu => cl251 hu p4
    let p6 := fun hu => cl246 hu a0
    let p7 := of_not_ne (fun hu => cl30 hu p5 p6)
    let p8 := fun hu => cl423 hu p5 a2
    let p9 := of_not_ne (fun hu => cl130 hu a1 p8)
    cl247 p7 p9
  have cl440 : col 35 = 2 → col 20 ≠ 1 → col 17 ≠ 0 → col 6 ≠ 0 → col 1 ≠ 1 → col 37 ≠ 2 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl433 a0 hu a2 a1 a4 a5 a6 a7)
    let p1 := fun hu => cl240 hu a0
    let p2 := of_not_ne (fun hu => cl26 a3 hu p1)
    let p3 := fun hu => cl236 p2 hu
    cl431 p0 p3 a2 a4 a5
  have cl441 : col 35 = 1 → col 24 ≠ 2 → col 16 ≠ 1 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl362 hu a0
    let p1 := of_not_ne (fun hu => cl98 hu p0 a1)
    let p2 := fun hu => cl313 hu p1
    let p3 := fun hu => cl239 hu a0
    let p4 := of_not_ne (fun hu => cl26 a3 p3 hu)
    let p5 := fun hu => cl234 p4 hu
    cl66 p2 a2 p5
  have cl442 : col 35 = 2 → col 6 ≠ 0 → col 3 ≠ 0 → col 23 ≠ 2 → col 1 ≠ 1 → col 37 ≠ 2 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl240 hu a0
    let p1 := of_not_ne (fun hu => cl26 a1 hu p0)
    let p2 := fun hu => cl236 p1 hu
    let p3 := of_not_ne (fun hu => cl94 hu p2 a3)
    let p4 := fun hu => cl322 hu p3
    let p5 := of_not_ne (fun hu => cl432 a2 hu p4 a4 a5)
    let p6 := fun hu => cl256 hu p3
    let p7 := fun hu => cl261 hu a0
    let p8 := of_not_ne (fun hu => cl34 p6 hu p7)
    cl206 p5 p8
  have cl443 : col 35 = 1 → col 16 ≠ 1 → col 6 ≠ 0 → col 2 = 2 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl395 hu a0
    let p1 := fun hu => cl439 hu p0 a3 a4
    cl441 a0 p1 a1 a2
  have cl444 : col 17 ≠ 0 → col 32 = 1 → col 8 ≠ 0 → col 3 ≠ 0 → col 1 ≠ 1 → col 37 ≠ 2 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl432 a3 hu a0 a4 a5)
    let p1 := fun hu => cl212 p0 hu
    let p2 := fun hu => cl435 hu a2 a0 p1 a4 a5
    cl436 a1 p2 p1 a6 a7
  have cl445 : col 1 ≠ 1 → col 39 = 1 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl438 hu a0 a1 a2)
    let p1 := fun hu => cl186 hu p0
    let p2 := of_not_ne (fun hu => cl6 hu a0 p1)
    let p3 := fun hu => cl178 p2 hu
    let p4 := fun hu => cl187 p2 hu
    let p5 := fun hu => cl422 hu a1 a2
    let p6 := of_not_ne (fun hu => cl150 p4 hu p5)
    let p7 := fun hu => cl320 hu p6
    let p8 := fun hu => cl181 p2 hu
    let p9 := fun hu => cl413 hu
    let p10 := fun hu => cl348 hu a2
    let p11 := of_not_ne (fun hu => cl86 hu p9 p10)
    let p12 := fun hu => cl196 hu p11
    let p13 := fun hu => cl203 hu a1
    let p14 := of_not_ne (fun hu => cl10 p12 p13 hu)
    let p15 := fun hu => cl359 hu a1
    let p16 := fun hu => cl443 hu p7 p8 p14 p15
    let p17 := fun hu => cl279 p0 hu
    let p18 := fun hu => cl412 hu
    let p19 := fun hu => cl195 p14 hu
    let p20 := of_not_ne (fun hu => cl74 hu p18 p19)
    let p21 := fun hu => cl334 p20 hu
    let p22 := fun hu => cl414 hu
    let p23 := fun hu => cl378 hu a2
    let p24 := of_not_ne (fun hu => cl114 hu p22 p23)
    let p25 := fun hu => cl172 hu p24
    let p26 := fun hu => cl442 hu p8 p3 p17 a0 p5 p21 p25
    let p27 := of_not_ne (fun hu => cl142 hu p16 p26)
    let p28 := fun hu => cl259 hu p27
    let p29 := of_not_ne (fun hu => cl434 hu p27 p14 p15)
    let p30 := of_not_ne (fun hu => cl444 hu p29 p28 p3 a0 p5 p21 p25)
    let p31 := fun hu => cl322 p30 hu
    let p32 := of_not_ne (fun hu => cl94 p31 hu p17)
    let p33 := fun hu => cl257 hu p32
    let p34 := of_not_ne (fun hu => cl34 p28 p33 hu)
    let p35 := fun hu => cl207 hu p34
    let p36 := of_not_ne (fun hu => cl14 p3 hu p35)
    let p37 := fun hu => cl255 p34 hu
    let p38 := of_not_ne (fun hu => cl436 p29 p37 hu p21 p25)
    cl212 p36 p38
  have cl446 : col 35 = 0 → col 16 ≠ 0 → col 6 ≠ 1 → col 22 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl238 hu a0
    let p1 := of_not_ne (fun hu => cl26 p0 a2 hu)
    let p2 := fun hu => cl234 p1 hu
    let p3 := of_not_ne (fun hu => cl66 a1 hu p2)
    let p4 := fun hu => cl317 p3 hu
    let p5 := of_not_ne (fun hu => cl146 hu p4 a4)
    let p6 := fun hu => cl355 hu p5
    let p7 := fun hu => cl361 hu a0
    let p8 := fun hu => cl314 p3 hu
    let p9 := of_not_ne (fun hu => cl98 p7 p8 hu)
    let p10 := fun hu => cl351 hu p9
    cl90 p6 a3 p10
  have cl447 : col 20 = 1 → col 19 ≠ 2 → col 32 ≠ 1 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl338 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu p0 a1)
    let p2 := fun hu => cl283 hu p1
    let p3 := fun hu => cl170 hu a0
    let p4 := of_not_ne (fun hu => cl2 a4 p3 hu)
    let p5 := fun hu => cl168 p4 hu
    let p6 := of_not_ne (fun hu => cl50 p2 hu p5)
    let p7 := fun hu => cl287 p6 hu
    let p8 := fun hu => cl340 p1 hu
    let p9 := of_not_ne (fun hu => cl130 p8 a2 hu)
    let p10 := fun hu => cl381 hu p9
    cl118 a3 p7 p10
  have cl448 : col 8 = 2 → col 35 = 1 → col 17 ≠ 0 → col 11 ≠ 1 → col 6 ≠ 1 → col 3 ≠ 1 → col 1 ≠ 2 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl207 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu a5 p0)
    let p2 := fun hu => cl211 p1 hu
    let p3 := fun hu => cl255 a0 hu
    let p4 := fun hu => cl395 hu a1
    let p5 := fun hu => cl447 hu p3 p4 a7 a8
    let p6 := of_not_ne (fun hu => cl82 p2 p5 hu)
    let p7 := fun hu => cl276 hu p6
    let p8 := of_not_ne (fun hu => cl46 hu a3 p7)
    let p9 := fun hu => cl280 p8 hu
    let p10 := fun hu => cl430 hu p5 p7 a8
    let p11 := fun hu => cl37 hu a0
    let p12 := fun hu => cl420 hu p5 p7 p11 a4 a6
    let p13 := of_not_ne (fun hu => cl70 a2 p12 hu)
    let p14 := fun hu => cl327 p13 hu
    cl134 p9 p10 p14
  have cl449 : col 6 = 2 → col 35 ≠ 0 → col 17 ≠ 0 → col 11 ≠ 1 → col 6 ≠ 1 → col 3 ≠ 1 → col 1 ≠ 2 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl240 a0 hu
    let p1 := of_not_ne (fun hu => cl142 a1 hu p0)
    let p2 := fun hu => cl260 hu p1
    let p3 := fun hu => cl448 hu p1 a2 a3 a4 a5 a6 a7 a8
    let p4 := of_not_ne (fun hu => cl34 hu p2 p3)
    let p5 := fun hu => cl256 p4 hu
    let p6 := fun hu => cl237 a0 hu
    let p7 := of_not_ne (fun hu => cl94 p5 hu p6)
    let p8 := fun hu => cl323 hu p7
    let p9 := fun hu => cl205 hu p4
    let p10 := of_not_ne (fun hu => cl14 p9 a5 hu)
    let p11 := fun hu => cl210 p10 hu
    cl70 a2 p8 p11
  have cl450 : col 35 = 1 → col 17 ≠ 0 → col 11 ≠ 1 → col 6 ≠ 1 → col 3 ≠ 1 → col 1 ≠ 2 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl395 hu a0
    let p1 := fun hu => cl260 hu a0
    let p2 := fun hu => cl448 hu a0 a1 a2 a3 a4 a5 a6 a7
    let p3 := of_not_ne (fun hu => cl34 hu p1 p2)
    let p4 := fun hu => cl205 hu p3
    let p5 := of_not_ne (fun hu => cl14 p4 a4 hu)
    let p6 := fun hu => cl210 p5 hu
    let p7 := fun hu => cl419 hu p0 p1 a3 p6 a5 a6 a7
    let p8 := of_not_ne (fun hu => cl70 a1 hu p6)
    let p9 := fun hu => cl326 p8 hu
    let p10 := of_not_ne (fun hu => cl134 p7 p9 hu)
    let p11 := fun hu => cl253 p3 hu
    let p12 := fun hu => cl417 hu p11 p8 p1
    let p13 := of_not_ne (fun hu => cl420 p8 hu p12 p1 a3 a5)
    let p14 := of_not_ne (fun hu => cl447 p13 hu p0 a6 a7)
    let p15 := fun hu => cl342 p14 hu
    cl415 p10 a2 a4 p15 p2 a6 a7
  have cl451 : col 17 ≠ 2 → col 35 = 2 → col 17 ≠ 0 → col 6 ≠ 1 → col 1 ≠ 2 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl70 a2 hu a0)
    let p1 := fun hu => cl326 p0 hu
    cl416 a1 a3 p1 a0 a4 a5 a6
  have cl452 : col 35 ≠ 0 → col 17 ≠ 0 → col 0 ≠ 0 → col 11 ≠ 1 → col 6 ≠ 1 → col 3 ≠ 1 → col 1 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl450 hu a1 a3 a4 a5 a6 a7 a2
    let p1 := of_not_ne (fun hu => cl142 a0 p0 hu)
    let p2 := of_not_ne (fun hu => cl451 hu p1 a1 a4 a6 a7 a2)
    let p3 := fun hu => cl210 hu p2
    let p4 := of_not_ne (fun hu => cl14 hu a5 p3)
    let p5 := fun hu => cl205 p4 hu
    let p6 := fun hu => cl449 hu a0 a1 a3 a4 a5 a6 a7 a2
    let p7 := of_not_ne (fun hu => cl26 hu a4 p6)
    let p8 := fun hu => cl235 p7 hu
    let p9 := fun hu => cl324 p2 hu
    let p10 := of_not_ne (fun hu => cl94 p8 hu p9)
    let p11 := fun hu => cl257 hu p10
    let p12 := fun hu => cl261 hu p1
    cl34 p5 p11 p12
  have cl453 : col 39 = 1 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl412 hu
    let p1 := fun hu => cl413 hu
    let p2 := fun hu => cl348 hu a1
    let p3 := of_not_ne (fun hu => cl86 hu p1 p2)
    let p4 := fun hu => cl196 hu p3
    let p5 := fun hu => cl203 hu a0
    let p6 := of_not_ne (fun hu => cl10 p4 p5 hu)
    let p7 := fun hu => cl195 p6 hu
    let p8 := of_not_ne (fun hu => cl74 hu p0 p7)
    let p9 := of_not_ne (fun hu => cl445 hu a0 a1)
    let p10 := fun hu => cl188 p9 hu
    let p11 := fun hu => cl422 hu a0 a1
    let p12 := of_not_ne (fun hu => cl150 hu p10 p11)
    let p13 := fun hu => cl319 hu p12
    let p14 := fun hu => cl182 p9 hu
    let p15 := fun hu => cl359 hu a0
    let p16 := fun hu => cl399 hu a1
    let p17 := fun hu => cl446 hu p13 p14 p15 p16
    let p18 := fun hu => cl328 hu p12
    let p19 := fun hu => cl414 hu
    let p20 := fun hu => cl378 hu a1
    let p21 := of_not_ne (fun hu => cl114 hu p19 p20)
    let p22 := fun hu => cl172 hu p21
    let p23 := fun hu => cl185 p9 hu
    let p24 := fun hu => cl179 p9 hu
    let p25 := fun hu => cl9 p9 hu
    let p26 := of_not_ne (fun hu => cl452 p17 p18 p22 p23 p14 p24 p25 hu)
    cl334 p8 p26
  have cl454 : col 3 ≠ 1 → col 35 ≠ 0 → col 0 ≠ 0 → col 17 ≠ 0 → col 6 ≠ 1 → col 29 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl452 a1 a3 a2 hu a4 a0 a6 a5)
    let p1 := fun hu => cl185 hu p0
    let p2 := of_not_ne (fun hu => cl6 hu p1 a6)
    let p3 := fun hu => cl178 p2 hu
    let p4 := of_not_ne (fun hu => cl14 p3 a0 hu)
    let p5 := fun hu => cl210 p4 hu
    let p6 := of_not_ne (fun hu => cl70 a3 hu p5)
    let p7 := fun hu => cl181 p2 hu
    let p8 := of_not_ne (fun hu => cl26 p7 a4 hu)
    let p9 := fun hu => cl240 p8 hu
    let p10 := of_not_ne (fun hu => cl142 a1 hu p9)
    let p11 := fun hu => cl260 hu p10
    cl418 p2 p6 p11 a4
  have cl455 : col 35 ≠ 0 → col 1 ≠ 2 → col 17 ≠ 0 → col 6 ≠ 1 → col 29 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl453 hu a5
    let p1 := fun hu => cl402 hu a5
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl358 hu p2
    let p4 := fun hu => cl414 hu
    let p5 := fun hu => cl378 hu a5
    let p6 := of_not_ne (fun hu => cl114 hu p4 p5)
    let p7 := fun hu => cl172 hu p6
    let p8 := of_not_ne (fun hu => cl454 hu a0 p7 a2 a3 a4 a1)
    let p9 := fun hu => cl212 p8 hu
    let p10 := fun hu => cl179 hu p8
    let p11 := of_not_ne (fun hu => cl6 hu p10 a1)
    let p12 := fun hu => cl181 p11 hu
    let p13 := fun hu => cl209 p8 hu
    let p14 := of_not_ne (fun hu => cl70 a2 p13 hu)
    let p15 := fun hu => cl330 p14 hu
    let p16 := fun hu => cl440 hu p9 a2 p12 p10 p15 a4 p7
    let p17 := of_not_ne (fun hu => cl142 a0 hu p16)
    let p18 := fun hu => cl187 p11 hu
    let p19 := of_not_ne (fun hu => cl150 p18 hu p15)
    let p20 := fun hu => cl320 hu p19
    let p21 := of_not_ne (fun hu => cl441 p17 hu p20 p12)
    let p22 := fun hu => cl351 hu p21
    let p23 := of_not_ne (fun hu => cl90 p3 hu p22)
    let p24 := of_not_ne (fun hu => cl26 p12 a3 hu)
    let p25 := fun hu => cl234 p24 hu
    let p26 := of_not_ne (fun hu => cl66 hu p20 p25)
    let p27 := fun hu => cl316 p26 hu
    let p28 := fun hu => cl399 hu a5
    let p29 := of_not_ne (fun hu => cl146 p27 hu p28)
    cl356 p23 p29
  have cl456 : col 3 = 1 → col 16 ≠ 2 → col 35 = 0 → col 1 ≠ 2 → col 17 ≠ 0 → col 29 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl413 hu
    let p1 := fun hu => cl348 hu a6
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl196 hu p2
    let p4 := fun hu => cl259 hu a2
    let p5 := fun hu => cl206 a0 hu
    let p6 := of_not_ne (fun hu => cl34 p4 p5 hu)
    let p7 := fun hu => cl255 p6 hu
    let p8 := fun hu => cl212 a0 hu
    let p9 := fun hu => cl414 hu
    let p10 := fun hu => cl378 hu a6
    let p11 := of_not_ne (fun hu => cl114 hu p9 p10)
    let p12 := fun hu => cl172 hu p11
    let p13 := fun hu => cl436 hu p7 p8 a5 p12
    let p14 := fun hu => cl179 hu a0
    let p15 := of_not_ne (fun hu => cl6 hu p14 a3)
    let p16 := fun hu => cl187 p15 hu
    let p17 := fun hu => cl209 a0 hu
    let p18 := of_not_ne (fun hu => cl70 a4 p17 hu)
    let p19 := fun hu => cl330 p18 hu
    let p20 := of_not_ne (fun hu => cl150 p16 hu p19)
    let p21 := fun hu => cl320 hu p20
    let p22 := of_not_ne (fun hu => cl66 hu p21 a1)
    let p23 := fun hu => cl316 p22 hu
    let p24 := fun hu => cl399 hu a6
    let p25 := of_not_ne (fun hu => cl146 p23 hu p24)
    let p26 := fun hu => cl356 hu p25
    let p27 := fun hu => cl434 p13 a2 hu p26
    let p28 := of_not_ne (fun hu => cl10 p3 hu p27)
    let p29 := fun hu => cl200 p28 hu
    let p30 := fun hu => cl453 hu a6
    let p31 := fun hu => cl402 hu a6
    let p32 := of_not_ne (fun hu => cl158 hu p30 p31)
    let p33 := fun hu => cl358 hu p32
    let p34 := of_not_ne (fun hu => cl90 p33 p26 hu)
    let p35 := fun hu => cl354 p34 hu
    let p36 := of_not_ne (fun hu => cl138 hu p29 p35)
    let p37 := fun hu => cl250 hu p36
    let p38 := fun hu => cl361 hu a2
    let p39 := fun hu => cl351 p34 hu
    let p40 := of_not_ne (fun hu => cl98 p38 hu p39)
    let p41 := fun hu => cl245 hu p40
    let p42 := fun hu => cl394 hu a2
    let p43 := of_not_ne (fun hu => cl130 p42 p13 hu)
    let p44 := fun hu => cl249 hu p43
    cl30 p37 p41 p44
  have cl457 : col 32 = 1 → col 7 ≠ 2 → col 34 ≠ 1 → col 29 ≠ 0 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl248 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu p0 a1)
    let p2 := fun hu => cl241 p1 hu
    let p3 := fun hu => cl380 hu a0
    let p4 := of_not_ne (fun hu => cl118 a3 p3 hu)
    let p5 := fun hu => cl264 hu p4
    let p6 := of_not_ne (fun hu => cl38 p2 hu p5)
    let p7 := fun hu => cl191 hu p6
    let p8 := fun hu => cl250 p1 hu
    let p9 := of_not_ne (fun hu => cl138 p8 a2 hu)
    let p10 := fun hu => cl201 hu p9
    cl10 a4 p7 p10
  have cl458 : col 1 ≠ 1 → col 1 ≠ 2 → col 17 ≠ 0 → col 6 ≠ 1 → col 29 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl455 hu a1 a2 a3 a4 a5)
    let p1 := fun hu => cl259 hu p0
    let p2 := of_not_ne (fun hu => cl6 hu a0 a1)
    let p3 := fun hu => cl178 p2 hu
    let p4 := fun hu => cl181 p2 hu
    let p5 := of_not_ne (fun hu => cl26 p4 a3 hu)
    let p6 := fun hu => cl234 p5 hu
    let p7 := fun hu => cl456 hu p6 p0 a1 a2 a4 a5
    let p8 := of_not_ne (fun hu => cl14 p3 p7 hu)
    let p9 := fun hu => cl207 p8 hu
    let p10 := of_not_ne (fun hu => cl34 p1 hu p9)
    let p11 := fun hu => cl254 p10 hu
    let p12 := fun hu => cl394 hu p0
    let p13 := fun hu => cl361 hu p0
    let p14 := fun hu => cl414 hu
    let p15 := fun hu => cl378 hu a5
    let p16 := of_not_ne (fun hu => cl114 hu p14 p15)
    let p17 := fun hu => cl373 p16 hu
    let p18 := of_not_ne (fun hu => cl432 p3 p7 a2 a0 hu)
    let p19 := fun hu => cl393 hu p18
    let p20 := of_not_ne (fun hu => cl126 p17 hu p19)
    let p21 := fun hu => cl389 p20 hu
    let p22 := fun hu => cl399 hu a5
    let p23 := of_not_ne (fun hu => cl146 hu p21 p22)
    let p24 := fun hu => cl316 hu p23
    let p25 := of_not_ne (fun hu => cl66 p24 hu p6)
    let p26 := fun hu => cl314 p25 hu
    let p27 := of_not_ne (fun hu => cl98 p13 p26 hu)
    let p28 := fun hu => cl246 hu p27
    let p29 := of_not_ne (fun hu => cl446 p0 p24 a3 hu p22)
    let p30 := fun hu => cl353 p29 hu
    let p31 := fun hu => cl413 hu
    let p32 := fun hu => cl348 hu a5
    let p33 := of_not_ne (fun hu => cl86 hu p31 p32)
    let p34 := fun hu => cl196 hu p33
    let p35 := fun hu => cl457 hu p28 p30 a4 p34
    let p36 := of_not_ne (fun hu => cl130 p12 p35 hu)
    let p37 := fun hu => cl342 hu p36
    let p38 := of_not_ne (fun hu => cl78 hu p11 p37)
    let p39 := fun hu => cl172 hu p16
    let p40 := fun hu => cl447 hu p37 p35 a4 p39
    let p41 := fun hu => cl213 p8 hu
    let p42 := of_not_ne (fun hu => cl82 hu p40 p41)
    cl337 p38 p42
  have cl459 : col 17 ≠ 2 → col 19 ≠ 2 → col 32 ≠ 1 → col 11 ≠ 1 → col 23 ≠ 2 → col 1 ≠ 2 → col 17 ≠ 0 → col 6 ≠ 1 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl70 a6 hu a0)
    let p1 := fun hu => cl323 p0 hu
    let p2 := of_not_ne (fun hu => cl94 hu p1 a4)
    let p3 := fun hu => cl277 hu p2
    let p4 := of_not_ne (fun hu => cl46 p3 a3 hu)
    let p5 := fun hu => cl447 hu a1 a2 a8 a9
    let p6 := fun hu => cl276 p4 hu
    let p7 := of_not_ne (fun hu => cl82 hu p5 p6)
    let p8 := fun hu => cl337 hu p7
    let p9 := of_not_ne (fun hu => cl417 p4 p8 p0 hu)
    let p10 := of_not_ne (fun hu => cl78 p8 hu a1)
    cl254 p9 p10
  have cl460 : col 32 ≠ 1 → col 11 ≠ 1 → col 3 ≠ 1 → col 23 ≠ 2 → col 32 ≠ 0 → col 1 ≠ 2 → col 17 ≠ 0 → col 6 ≠ 1 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl130 a4 a0 hu)
    let p1 := fun hu => cl342 hu p0
    let p2 := of_not_ne (fun hu => cl459 hu p1 a0 a1 a3 a5 a6 a7 a8 a9)
    let p3 := fun hu => cl210 hu p2
    let p4 := of_not_ne (fun hu => cl14 hu a2 p3)
    let p5 := fun hu => cl211 p4 hu
    let p6 := fun hu => cl447 hu p1 a0 a8 a9
    let p7 := of_not_ne (fun hu => cl82 p5 p6 hu)
    let p8 := fun hu => cl276 hu p7
    let p9 := of_not_ne (fun hu => cl46 hu a1 p8)
    let p10 := fun hu => cl430 hu p6 p8 a9
    let p11 := fun hu => cl327 p2 hu
    let p12 := of_not_ne (fun hu => cl134 hu p10 p11)
    cl280 p9 p12
  have cl461 : col 16 = 0 → col 37 ≠ 1 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl378 hu a2
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl373 p2 hu
    let p4 := fun hu => cl316 a0 hu
    let p5 := fun hu => cl399 hu a2
    let p6 := of_not_ne (fun hu => cl146 p4 hu p5)
    let p7 := fun hu => cl389 hu p6
    let p8 := fun hu => cl319 a0 hu
    let p9 := of_not_ne (fun hu => cl150 p8 a1 hu)
    let p10 := fun hu => cl393 hu p9
    cl126 p3 p7 p10
  have cl462 : col 1 ≠ 2 → col 17 ≠ 0 → col 6 ≠ 1 → col 29 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl458 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl185 p0 hu
    let p2 := fun hu => cl179 p0 hu
    let p3 := of_not_ne (fun hu => cl455 hu a0 a1 a2 a3 a4)
    let p4 := fun hu => cl238 hu p3
    let p5 := of_not_ne (fun hu => cl26 p4 a2 hu)
    let p6 := fun hu => cl237 p5 hu
    let p7 := fun hu => cl394 hu p3
    let p8 := fun hu => cl414 hu
    let p9 := fun hu => cl378 hu a4
    let p10 := of_not_ne (fun hu => cl114 hu p8 p9)
    let p11 := fun hu => cl172 hu p10
    let p12 := of_not_ne (fun hu => cl460 hu p1 p2 p6 p7 a0 a1 a2 a3 p11)
    let p13 := fun hu => cl188 p0 hu
    let p14 := fun hu => cl461 hu p13 a4
    let p15 := fun hu => cl399 hu a4
    let p16 := of_not_ne (fun hu => cl446 p3 p14 a2 hu p15)
    let p17 := fun hu => cl353 p16 hu
    let p18 := fun hu => cl413 hu
    let p19 := fun hu => cl348 hu a4
    let p20 := of_not_ne (fun hu => cl86 hu p18 p19)
    let p21 := fun hu => cl196 hu p20
    let p22 := of_not_ne (fun hu => cl457 p12 hu p17 a3 p21)
    let p23 := fun hu => cl361 hu p3
    let p24 := fun hu => cl234 p5 hu
    let p25 := of_not_ne (fun hu => cl66 p14 hu p24)
    let p26 := fun hu => cl314 p25 hu
    let p27 := of_not_ne (fun hu => cl98 p23 p26 hu)
    cl246 p22 p27
  have cl463 : col 23 = 1 → col 33 ≠ 0 → col 8 ≠ 2 → col 11 ≠ 2 → col 3 ≠ 2 → col 17 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := of_not_ne (fun hu => cl70 a5 p0 hu)
    let p2 := fun hu => cl327 p1 hu
    let p3 := of_not_ne (fun hu => cl134 a1 hu p2)
    let p4 := fun hu => cl257 hu a0
    let p5 := of_not_ne (fun hu => cl34 hu p4 a2)
    let p6 := fun hu => cl205 hu p5
    let p7 := of_not_ne (fun hu => cl14 p6 hu a4)
    let p8 := fun hu => cl212 p7 hu
    cl430 p3 p8 a3 a6
  have cl464 : col 11 ≠ 1 → col 35 = 2 → col 32 ≠ 2 → col 23 ≠ 0 → col 37 ≠ 2 → col 11 ≠ 2 → col 3 ≠ 2 → col 1 ≠ 1 → col 17 ≠ 0 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl46 hu a0 a5)
    let p1 := fun hu => cl280 p0 hu
    let p2 := fun hu => cl261 hu a1
    let p3 := fun hu => cl463 hu p1 p2 a5 a6 a8 a10
    let p4 := of_not_ne (fun hu => cl94 a3 p3 hu)
    let p5 := fun hu => cl324 hu p4
    let p6 := of_not_ne (fun hu => cl70 a8 hu p5)
    let p7 := fun hu => cl326 p6 hu
    let p8 := fun hu => cl431 hu p3 a8 a7 a4
    let p9 := of_not_ne (fun hu => cl34 p8 hu p2)
    let p10 := fun hu => cl206 hu p9
    let p11 := fun hu => cl415 hu a0 p10 a2 p2 a9 a10
    cl134 p1 p7 p11
  have cl465 : col 35 = 2 → col 32 ≠ 2 → col 0 ≠ 0 → col 23 ≠ 0 → col 37 ≠ 2 → col 11 ≠ 2 → col 3 ≠ 2 → col 1 ≠ 1 → col 17 ≠ 0 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl464 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a2)
    let p1 := fun hu => cl278 p0 hu
    let p2 := fun hu => cl431 hu p1 a8 a7 a4
    let p3 := fun hu => cl275 p0 hu
    cl433 a0 p2 a8 p3 a7 a4 a9 a2
  have cl466 : col 32 = 1 → col 35 ≠ 0 → col 23 ≠ 0 → col 37 ≠ 2 → col 11 ≠ 2 → col 3 ≠ 2 → col 1 ≠ 1 → col 17 ≠ 0 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl395 a0 hu
    let p1 := fun hu => cl133 a0 hu
    let p2 := fun hu => cl465 hu p1 a9 a2 a3 a4 a5 a6 a7 a8
    cl142 a1 p0 p2
  have cl467 : col 35 = 2 → col 23 ≠ 0 → col 37 ≠ 2 → col 11 ≠ 2 → col 3 ≠ 2 → col 1 ≠ 1 → col 17 ≠ 0 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl396 hu a0
    cl465 a0 p0 a8 a1 a2 a3 a4 a5 a6 a7
  have cl468 : col 23 ≠ 1 → col 35 = 1 → col 37 ≠ 2 → col 6 ≠ 2 → col 1 ≠ 1 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl425 a1 hu a0 a3)
    cl431 p0 a0 a5 a4 a2
  have cl469 : col 17 ≠ 0 → col 6 ≠ 1 → col 29 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl462 hu a0 a1 a2 a3)
    let p1 := fun hu => cl183 p0 hu
    let p2 := of_not_ne (fun hu => cl26 hu a1 p1)
    let p3 := fun hu => cl238 p2 hu
    let p4 := fun hu => cl235 p2 hu
    let p5 := fun hu => cl189 p0 hu
    let p6 := fun hu => cl186 p0 hu
    let p7 := fun hu => cl180 p0 hu
    let p8 := fun hu => cl9 hu p0
    let p9 := fun hu => cl414 hu
    let p10 := fun hu => cl378 hu a3
    let p11 := of_not_ne (fun hu => cl114 hu p9 p10)
    let p12 := fun hu => cl172 hu p11
    let p13 := fun hu => cl467 hu p4 p5 p6 p7 p8 a0 a2 p12
    let p14 := of_not_ne (fun hu => cl142 p3 hu p13)
    let p15 := of_not_ne (fun hu => cl468 hu p14 p5 p1 p8 a0)
    let p16 := fun hu => cl278 hu p15
    let p17 := of_not_ne (fun hu => cl46 hu p16 p6)
    let p18 := fun hu => cl280 p17 hu
    let p19 := fun hu => cl323 hu p15
    let p20 := of_not_ne (fun hu => cl70 a0 p19 hu)
    let p21 := fun hu => cl327 p20 hu
    let p22 := of_not_ne (fun hu => cl134 p18 hu p21)
    let p23 := of_not_ne (fun hu => cl430 p22 hu p6 p12)
    let p24 := of_not_ne (fun hu => cl463 p15 p18 hu p6 p7 a0 p12)
    let p25 := fun hu => cl255 p24 hu
    let p26 := fun hu => cl466 hu p3 p4 p5 p6 p7 p8 a0 a2 p12
    cl447 p23 p25 p26 a2 p12
  have cl470 : col 1 = 2 → col 17 = 0 → col 28 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl373 a2 hu
    let p1 := fun hu => cl328 a1 hu
    let p2 := fun hu => cl189 a0 hu
    let p3 := of_not_ne (fun hu => cl150 p1 hu p2)
    let p4 := fun hu => cl392 hu p3
    let p5 := of_not_ne (fun hu => cl126 p0 p4 hu)
    let p6 := fun hu => cl325 a1 hu
    let p7 := fun hu => cl208 hu a1
    let p8 := fun hu => cl180 a0 hu
    let p9 := of_not_ne (fun hu => cl14 p7 hu p8)
    let p10 := fun hu => cl212 p9 hu
    let p11 := fun hu => cl186 a0 hu
    let p12 := fun hu => cl172 hu a2
    let p13 := fun hu => cl430 hu p10 p11 p12
    let p14 := of_not_ne (fun hu => cl134 p6 p13 hu)
    cl387 p5 p14
  have cl471 : col 37 = 1 → col 6 ≠ 1 → col 29 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl320 hu a0
    let p1 := fun hu => cl188 hu a0
    let p2 := of_not_ne (fun hu => cl469 hu a1 a2 a3)
    let p3 := fun hu => cl414 hu
    let p4 := fun hu => cl378 hu a3
    let p5 := of_not_ne (fun hu => cl114 hu p3 p4)
    let p6 := fun hu => cl470 hu p2 p5
    let p7 := of_not_ne (fun hu => cl6 hu p1 p6)
    let p8 := fun hu => cl181 p7 hu
    let p9 := of_not_ne (fun hu => cl26 p8 a1 hu)
    let p10 := fun hu => cl234 p9 hu
    let p11 := of_not_ne (fun hu => cl66 hu p0 p10)
    let p12 := fun hu => cl313 p11 hu
    let p13 := fun hu => cl453 hu a3
    let p14 := fun hu => cl402 hu a3
    let p15 := of_not_ne (fun hu => cl158 hu p13 p14)
    let p16 := fun hu => cl358 hu p15
    let p17 := fun hu => cl316 p11 hu
    let p18 := fun hu => cl399 hu a3
    let p19 := of_not_ne (fun hu => cl146 p17 hu p18)
    let p20 := fun hu => cl356 hu p19
    let p21 := of_not_ne (fun hu => cl90 p16 p20 hu)
    let p22 := fun hu => cl351 p21 hu
    let p23 := of_not_ne (fun hu => cl98 p12 hu p22)
    let p24 := fun hu => cl245 hu p23
    let p25 := fun hu => cl441 hu p22 p0 p8
    let p26 := fun hu => cl240 p9 hu
    let p27 := of_not_ne (fun hu => cl142 hu p25 p26)
    let p28 := fun hu => cl394 hu p27
    let p29 := fun hu => cl259 hu p27
    let p30 := fun hu => cl322 p2 hu
    let p31 := fun hu => cl237 p9 hu
    let p32 := of_not_ne (fun hu => cl94 p30 hu p31)
    let p33 := fun hu => cl257 hu p32
    let p34 := of_not_ne (fun hu => cl34 p29 p33 hu)
    let p35 := fun hu => cl255 p34 hu
    let p36 := fun hu => cl208 hu p2
    let p37 := fun hu => cl207 hu p34
    let p38 := of_not_ne (fun hu => cl14 p36 hu p37)
    let p39 := fun hu => cl212 p38 hu
    let p40 := fun hu => cl172 hu p5
    let p41 := fun hu => cl436 hu p35 p39 a2 p40
    let p42 := of_not_ne (fun hu => cl130 p28 p41 hu)
    let p43 := fun hu => cl249 hu p42
    let p44 := of_not_ne (fun hu => cl30 hu p24 p43)
    let p45 := fun hu => cl250 p44 hu
    let p46 := fun hu => cl413 hu
    let p47 := fun hu => cl348 hu a3
    let p48 := of_not_ne (fun hu => cl86 hu p46 p47)
    let p49 := fun hu => cl196 hu p48
    let p50 := fun hu => cl423 p42 p24 hu
    let p51 := of_not_ne (fun hu => cl10 p49 hu p50)
    let p52 := fun hu => cl200 p51 hu
    let p53 := fun hu => cl354 p21 hu
    cl138 p45 p52 p53
  have cl472 : col 6 ≠ 1 → col 29 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl469 hu a0 a1 a2)
    let p1 := fun hu => cl322 p0 hu
    let p2 := fun hu => cl208 hu p0
    let p3 := fun hu => cl414 hu
    let p4 := fun hu => cl378 hu a2
    let p5 := of_not_ne (fun hu => cl114 hu p3 p4)
    let p6 := fun hu => cl172 hu p5
    let p7 := fun hu => cl325 p0 hu
    let p8 := fun hu => cl373 p5 hu
    let p9 := fun hu => cl328 p0 hu
    let p10 := fun hu => cl471 hu a0 a1 a2
    let p11 := of_not_ne (fun hu => cl150 p9 p10 hu)
    let p12 := fun hu => cl393 hu p11
    let p13 := of_not_ne (fun hu => cl126 p8 hu p12)
    let p14 := fun hu => cl386 p13 hu
    let p15 := of_not_ne (fun hu => cl134 p7 p14 hu)
    let p16 := fun hu => cl177 hu p15
    let p17 := of_not_ne (fun hu => cl2 p6 hu p16)
    let p18 := fun hu => cl170 p17 hu
    let p19 := fun hu => cl282 hu p15
    let p20 := fun hu => cl421 hu p2 p18 p19
    let p21 := fun hu => cl470 hu p0 p5
    let p22 := of_not_ne (fun hu => cl6 hu p20 p21)
    let p23 := fun hu => cl184 p22 hu
    let p24 := of_not_ne (fun hu => cl46 p23 hu p19)
    let p25 := fun hu => cl278 p24 hu
    let p26 := fun hu => cl181 p22 hu
    let p27 := of_not_ne (fun hu => cl26 p26 a0 hu)
    let p28 := fun hu => cl237 p27 hu
    cl94 p1 p25 p28
  have cl473 : col 37 = 2 → col 16 ≠ 1 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl153 hu a0
    let p1 := fun hu => cl461 hu p0 a2
    let p2 := fun hu => cl321 hu a0
    cl66 p1 a1 p2
  have cl474 : col 23 ≠ 0 → col 33 ≠ 2 → col 17 ≠ 1 → col 1 = 0 → col 6 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl29 a4 hu
    let p1 := of_not_ne (fun hu => cl429 a3 a2 a0 p0 a1 hu)
    let p2 := fun hu => cl236 a4 hu
    let p3 := of_not_ne (fun hu => cl94 a0 p2 hu)
    cl279 p1 p3
  have cl475 : col 1 ≠ 2 → col 29 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl472 hu a1 a2)
    let p1 := fun hu => cl239 p0 hu
    let p2 := fun hu => cl27 hu p0
    let p3 := fun hu => cl182 hu p0
    let p4 := of_not_ne (fun hu => cl6 hu p3 a0)
    let p5 := fun hu => cl178 p4 hu
    let p6 := fun hu => cl414 hu
    let p7 := fun hu => cl378 hu a2
    let p8 := of_not_ne (fun hu => cl114 hu p6 p7)
    let p9 := fun hu => cl373 p8 hu
    let p10 := fun hu => cl187 p4 hu
    let p11 := fun hu => cl233 p0 hu
    let p12 := fun hu => cl473 hu p11 a2
    let p13 := of_not_ne (fun hu => cl150 p10 hu p12)
    let p14 := fun hu => cl392 hu p13
    let p15 := of_not_ne (fun hu => cl126 p9 p14 hu)
    let p16 := fun hu => cl387 p15 hu
    let p17 := fun hu => cl428 hu p5 p3 p12
    let p18 := of_not_ne (fun hu => cl474 hu p16 p17 p4 p0)
    let p19 := fun hu => cl96 p18 hu
    let p20 := fun hu => cl172 hu p8
    let p21 := fun hu => cl442 hu p2 p5 p19 p3 p12 a1 p20
    let p22 := of_not_ne (fun hu => cl142 hu p1 p21)
    let p23 := fun hu => cl361 hu p22
    let p24 := fun hu => cl322 hu p18
    let p25 := of_not_ne (fun hu => cl432 p5 hu p24 p3 p12)
    let p26 := of_not_ne (fun hu => cl456 p25 hu p22 a0 p24 a1 a2)
    let p27 := fun hu => cl315 p26 hu
    let p28 := of_not_ne (fun hu => cl98 p23 hu p27)
    let p29 := fun hu => cl245 hu p28
    let p30 := fun hu => cl394 hu p22
    let p31 := fun hu => cl256 hu p18
    let p32 := fun hu => cl444 p24 hu p31 p5 p3 p12 a1 p20
    let p33 := of_not_ne (fun hu => cl130 p30 p32 hu)
    let p34 := fun hu => cl249 hu p33
    let p35 := of_not_ne (fun hu => cl30 hu p29 p34)
    let p36 := fun hu => cl250 p35 hu
    let p37 := fun hu => cl413 hu
    let p38 := fun hu => cl348 hu a2
    let p39 := of_not_ne (fun hu => cl86 hu p37 p38)
    let p40 := fun hu => cl196 hu p39
    let p41 := fun hu => cl426 p22 p32 p27 hu
    let p42 := of_not_ne (fun hu => cl10 p40 hu p41)
    let p43 := fun hu => cl200 p42 hu
    let p44 := fun hu => cl453 hu a2
    let p45 := fun hu => cl402 hu a2
    let p46 := of_not_ne (fun hu => cl158 hu p44 p45)
    let p47 := fun hu => cl358 hu p46
    let p48 := fun hu => cl350 hu p28
    let p49 := of_not_ne (fun hu => cl90 p47 p48 hu)
    let p50 := fun hu => cl354 p49 hu
    cl138 p36 p43 p50
  have cl476 : col 24 ≠ 2 → col 35 = 0 → col 32 ≠ 1 → col 40 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl361 hu a1
    let p1 := of_not_ne (fun hu => cl98 p0 hu a0)
    let p2 := fun hu => cl245 hu p1
    let p3 := fun hu => cl394 hu a1
    let p4 := of_not_ne (fun hu => cl130 p3 a2 hu)
    let p5 := fun hu => cl249 hu p4
    let p6 := of_not_ne (fun hu => cl30 hu p2 p5)
    let p7 := fun hu => cl250 p6 hu
    let p8 := fun hu => cl413 hu
    let p9 := fun hu => cl348 hu a3
    let p10 := of_not_ne (fun hu => cl86 hu p8 p9)
    let p11 := fun hu => cl196 hu p10
    let p12 := fun hu => cl426 a1 a2 a0 hu
    let p13 := of_not_ne (fun hu => cl10 p11 hu p12)
    let p14 := fun hu => cl200 p13 hu
    let p15 := fun hu => cl453 hu a3
    let p16 := fun hu => cl402 hu a3
    let p17 := of_not_ne (fun hu => cl158 hu p15 p16)
    let p18 := fun hu => cl358 hu p17
    let p19 := fun hu => cl350 hu p1
    let p20 := of_not_ne (fun hu => cl90 p18 p19 hu)
    let p21 := fun hu => cl354 p20 hu
    cl138 p7 p14 p21
  have cl477 : col 24 = 2 → col 16 ≠ 1 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl453 hu a2
    let p1 := fun hu => cl402 hu a2
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl358 hu p2
    let p4 := fun hu => cl351 hu a0
    let p5 := of_not_ne (fun hu => cl90 p3 hu p4)
    let p6 := fun hu => cl315 hu a0
    let p7 := of_not_ne (fun hu => cl66 hu a1 p6)
    let p8 := fun hu => cl316 p7 hu
    let p9 := fun hu => cl399 hu a2
    let p10 := of_not_ne (fun hu => cl146 p8 hu p9)
    cl356 p5 p10
  have cl478 : col 20 ≠ 1 → col 29 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl472 hu a1 a2)
    let p1 := fun hu => cl233 p0 hu
    let p2 := fun hu => cl477 hu p1 a2
    let p3 := fun hu => cl236 p0 hu
    let p4 := of_not_ne (fun hu => cl475 hu a1 a2)
    let p5 := fun hu => cl414 hu
    let p6 := fun hu => cl378 hu a2
    let p7 := of_not_ne (fun hu => cl114 hu p5 p6)
    let p8 := fun hu => cl470 p4 hu p7
    let p9 := fun hu => cl9 hu p4
    let p10 := fun hu => cl189 p4 hu
    let p11 := fun hu => cl431 hu p3 p8 p9 p10
    let p12 := fun hu => cl435 hu p11 p8 a0 p9 p10
    let p13 := fun hu => cl172 hu p7
    let p14 := fun hu => cl436 hu p12 a0 a1 p13
    let p15 := fun hu => cl476 p2 hu p14 a2
    let p16 := fun hu => cl239 p0 hu
    let p17 := fun hu => cl433 hu p11 p8 a0 p9 p10 a1 p13
    cl142 p15 p16 p17
  have cl479 : col 29 ≠ 0 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl475 hu a0 a1)
    let p1 := fun hu => cl414 hu
    let p2 := fun hu => cl378 hu a1
    let p3 := of_not_ne (fun hu => cl114 hu p1 p2)
    let p4 := fun hu => cl470 p0 hu p3
    let p5 := of_not_ne (fun hu => cl478 hu a0 a1)
    let p6 := fun hu => cl275 hu p5
    let p7 := fun hu => cl186 p0 hu
    let p8 := of_not_ne (fun hu => cl46 hu p6 p7)
    let p9 := fun hu => cl280 p8 hu
    let p10 := fun hu => cl172 hu p3
    let p11 := fun hu => cl170 hu p5
    let p12 := of_not_ne (fun hu => cl2 p10 p11 hu)
    let p13 := fun hu => cl177 p12 hu
    let p14 := of_not_ne (fun hu => cl134 p9 hu p13)
    let p15 := fun hu => cl326 hu p14
    let p16 := fun hu => cl277 p8 hu
    let p17 := of_not_ne (fun hu => cl472 hu a0 a1)
    let p18 := fun hu => cl236 p17 hu
    let p19 := of_not_ne (fun hu => cl94 p16 p18 hu)
    let p20 := fun hu => cl324 hu p19
    cl70 p4 p15 p20
  have cl481 : col 38 = 2 → col 5 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl411 hu
    let p1 := fun hu => cl231 hu a0
    let p2 := of_not_ne (fun hu => cl22 hu a1 p1)
    let p3 := fun hu => cl226 p2 hu
    let p4 := fun hu => cl410 hu
    let p5 := fun hu => cl372 hu a0
    let p6 := of_not_ne (fun hu => cl110 p4 hu p5)
    let p7 := fun hu => cl311 hu p6
    let p8 := of_not_ne (fun hu => cl62 p3 p7 hu)
    let p9 := fun hu => cl300 hu p8
    let p10 := of_not_ne (fun hu => cl58 hu p0 p9)
    let p11 := fun hu => cl304 p10 hu
    let p12 := fun hu => cl409 hu
    let p13 := fun hu => cl309 p8 hu
    let p14 := of_not_ne (fun hu => cl106 p12 hu p13)
    let p15 := fun hu => cl368 p14 hu
    let p16 := fun hu => cl384 hu a0
    cl122 p11 p15 p16
  have cl482 : col 30 = 0 → col 38 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl408 hu
    let p1 := fun hu => cl382 a0 hu
    let p2 := of_not_ne (fun hu => cl154 p1 hu a1)
    let p3 := fun hu => cl272 hu p2
    let p4 := fun hu => cl304 hu a0
    let p5 := fun hu => cl411 hu
    let p6 := of_not_ne (fun hu => cl58 p4 p5 hu)
    let p7 := fun hu => cl270 hu p6
    cl42 p0 p3 p7
  have cl483 : col 30 = 1 → col 38 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl383 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu p0 a1)
    let p2 := fun hu => cl220 hu p1
    let p3 := fun hu => cl407 hu
    let p4 := fun hu => cl409 hu
    let p5 := fun hu => cl368 hu a0
    let p6 := of_not_ne (fun hu => cl106 p4 p5 hu)
    let p7 := fun hu => cl219 hu p6
    cl18 p2 p3 p7
  have cl484 : col 5 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl411 hu
    let p1 := fun hu => cl481 hu a0
    let p2 := fun hu => cl482 hu p1
    let p3 := fun hu => cl483 hu p1
    let p4 := of_not_ne (fun hu => cl122 p2 p3 hu)
    let p5 := fun hu => cl306 hu p4
    let p6 := of_not_ne (fun hu => cl58 hu p0 p5)
    let p7 := fun hu => cl298 p6 hu
    let p8 := fun hu => cl409 hu
    let p9 := fun hu => cl369 hu p4
    let p10 := of_not_ne (fun hu => cl106 p8 hu p9)
    let p11 := fun hu => cl308 hu p10
    let p12 := of_not_ne (fun hu => cl62 p7 p11 hu)
    let p13 := fun hu => cl228 hu p12
    let p14 := of_not_ne (fun hu => cl22 hu a0 p13)
    let p15 := fun hu => cl229 p14 hu
    let p16 := fun hu => cl410 hu
    let p17 := fun hu => cl312 p12 hu
    let p18 := of_not_ne (fun hu => cl110 p16 hu p17)
    let p19 := fun hu => cl371 p18 hu
    cl154 p15 p19 p1
  have cl487 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl224 hu a0
    cl484 p0
  have cl490 : col 35 = 2 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl453 hu a1
    let p1 := fun hu => cl402 hu a1
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl358 hu p2
    let p4 := of_not_ne (fun hu => cl479 hu a1)
    let p5 := fun hu => cl379 p4 hu
    let p6 := fun hu => cl396 hu a0
    let p7 := of_not_ne (fun hu => cl130 p5 hu p6)
    let p8 := fun hu => cl248 hu p7
    let p9 := fun hu => cl262 hu p4
    let p10 := fun hu => cl413 hu
    let p11 := fun hu => cl348 hu a1
    let p12 := of_not_ne (fun hu => cl86 hu p10 p11)
    let p13 := fun hu => cl196 hu p12
    let p14 := fun hu => cl334 hu p4
    let p15 := fun hu => cl412 hu
    let p16 := of_not_ne (fun hu => cl74 p14 p15 hu)
    let p17 := fun hu => cl195 hu p16
    let p18 := of_not_ne (fun hu => cl10 p13 hu p17)
    let p19 := fun hu => cl191 p18 hu
    let p20 := of_not_ne (fun hu => cl38 p9 p19 hu)
    let p21 := fun hu => cl243 hu p20
    let p22 := of_not_ne (fun hu => cl30 hu p8 p21)
    let p23 := fun hu => cl244 p22 hu
    let p24 := fun hu => cl363 hu a0
    let p25 := of_not_ne (fun hu => cl98 p23 hu p24)
    let p26 := fun hu => cl350 hu p25
    let p27 := fun hu => cl250 p22 hu
    let p28 := fun hu => cl200 p18 hu
    let p29 := of_not_ne (fun hu => cl138 p27 p28 hu)
    let p30 := fun hu => cl354 hu p29
    cl90 p3 p26 p30
  have cl491 : col 1 = 2 → col 35 = 1 → col 11 ≠ 1 → col 17 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl189 a0 hu
    let p1 := fun hu => cl183 a0 hu
    let p2 := fun hu => cl9 hu a0
    let p3 := of_not_ne (fun hu => cl468 hu a1 p0 p1 p2 a3)
    let p4 := fun hu => cl323 hu p3
    let p5 := of_not_ne (fun hu => cl70 a3 p4 hu)
    let p6 := fun hu => cl186 a0 hu
    let p7 := of_not_ne (fun hu => cl46 hu a2 p6)
    let p8 := fun hu => cl280 p7 hu
    let p9 := of_not_ne (fun hu => cl134 p8 a4 hu)
    cl327 p5 p9
  have cl492 : col 33 = 2 → col 1 ≠ 2 → col 8 ≠ 1 → col 6 ≠ 1 → col 17 ≠ 0 → col 20 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl282 hu a0
    let p1 := fun hu => cl420 hu a5 p0 a2 a3 a1
    let p2 := fun hu => cl327 hu a0
    cl70 a4 p1 p2
  have cl493 : col 35 = 1 → col 6 ≠ 1 → col 11 ≠ 1 → col 17 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl378 hu a4
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl172 hu p2
    let p4 := of_not_ne (fun hu => cl479 hu a4)
    let p5 := fun hu => cl286 hu p4
    let p6 := fun hu => cl487 hu
    let p7 := of_not_ne (fun hu => cl50 p5 p6 hu)
    let p8 := fun hu => cl168 hu p7
    let p9 := of_not_ne (fun hu => cl2 p3 hu p8)
    let p10 := fun hu => cl170 p9 hu
    let p11 := fun hu => cl176 p9 hu
    let p12 := fun hu => cl491 hu a0 a2 a3 p11
    let p13 := fun hu => cl260 hu a0
    let p14 := fun hu => cl492 hu p12 p13 a1 a3 p10
    let p15 := of_not_ne (fun hu => cl134 hu p11 p14)
    let p16 := fun hu => cl280 hu p15
    let p17 := of_not_ne (fun hu => cl46 p16 a2 hu)
    let p18 := fun hu => cl276 p17 hu
    let p19 := of_not_ne (fun hu => cl82 hu p10 p18)
    let p20 := fun hu => cl211 hu p19
    let p21 := fun hu => cl337 hu p19
    let p22 := fun hu => cl417 p17 p21 hu p13
    let p23 := of_not_ne (fun hu => cl70 a3 p22 hu)
    let p24 := fun hu => cl210 hu p23
    let p25 := of_not_ne (fun hu => cl14 p20 hu p24)
    let p26 := fun hu => cl179 hu p25
    let p27 := of_not_ne (fun hu => cl6 hu p26 p12)
    let p28 := fun hu => cl187 p27 hu
    let p29 := fun hu => cl330 p23 hu
    let p30 := of_not_ne (fun hu => cl150 p28 hu p29)
    let p31 := fun hu => cl320 hu p30
    let p32 := fun hu => cl181 p27 hu
    let p33 := of_not_ne (fun hu => cl441 a0 hu p31 p32)
    cl477 p33 p31 a4
  have cl494 : col 11 = 2 → col 1 ≠ 2 → col 35 = 0 → col 17 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl378 hu a4
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl172 hu p2
    let p4 := of_not_ne (fun hu => cl479 hu a4)
    let p5 := fun hu => cl286 hu p4
    let p6 := fun hu => cl487 hu
    let p7 := of_not_ne (fun hu => cl50 p5 p6 hu)
    let p8 := fun hu => cl168 hu p7
    let p9 := of_not_ne (fun hu => cl2 p3 hu p8)
    let p10 := fun hu => cl170 p9 hu
    let p11 := fun hu => cl276 a0 hu
    let p12 := of_not_ne (fun hu => cl82 hu p10 p11)
    let p13 := fun hu => cl337 hu p12
    let p14 := fun hu => cl285 p7 hu
    let p15 := of_not_ne (fun hu => cl78 p13 hu p14)
    let p16 := fun hu => cl341 p15 hu
    let p17 := of_not_ne (fun hu => cl476 hu a2 p16 a4)
    let p18 := of_not_ne (fun hu => cl477 p17 hu a4)
    let p19 := fun hu => cl320 p18 hu
    let p20 := fun hu => cl254 hu p15
    let p21 := fun hu => cl417 a0 p13 hu p20
    let p22 := of_not_ne (fun hu => cl70 a3 p21 hu)
    let p23 := fun hu => cl330 p22 hu
    let p24 := of_not_ne (fun hu => cl150 hu p19 p23)
    let p25 := fun hu => cl187 hu p24
    let p26 := fun hu => cl211 hu p12
    let p27 := fun hu => cl259 hu a2
    let p28 := of_not_ne (fun hu => cl34 p27 p20 hu)
    let p29 := fun hu => cl207 hu p28
    let p30 := of_not_ne (fun hu => cl14 p26 hu p29)
    let p31 := fun hu => cl179 hu p30
    cl6 p25 p31 a1
  have cl495 : col 6 ≠ 1 → col 11 ≠ 1 → col 17 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl493 hu a0 a1 a2 a3
    let p1 := fun hu => cl490 hu a3
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl238 hu p2
    let p4 := of_not_ne (fun hu => cl26 p3 a0 hu)
    let p5 := fun hu => cl183 hu p4
    let p6 := fun hu => cl494 hu p5 p2 a2 a3
    let p7 := of_not_ne (fun hu => cl46 hu a1 p6)
    let p8 := fun hu => cl280 p7 hu
    let p9 := fun hu => cl414 hu
    let p10 := fun hu => cl378 hu a3
    let p11 := of_not_ne (fun hu => cl114 hu p9 p10)
    let p12 := fun hu => cl172 hu p11
    let p13 := of_not_ne (fun hu => cl479 hu a3)
    let p14 := fun hu => cl286 hu p13
    let p15 := fun hu => cl487 hu
    let p16 := of_not_ne (fun hu => cl50 p14 p15 hu)
    let p17 := fun hu => cl168 hu p16
    let p18 := of_not_ne (fun hu => cl2 p12 hu p17)
    let p19 := fun hu => cl176 p18 hu
    let p20 := of_not_ne (fun hu => cl134 p8 p19 hu)
    let p21 := fun hu => cl277 p7 hu
    let p22 := fun hu => cl237 p4 hu
    let p23 := of_not_ne (fun hu => cl94 p21 hu p22)
    let p24 := fun hu => cl257 hu p23
    let p25 := fun hu => cl170 p18 hu
    cl492 p20 p5 p24 a0 a2 p25
  have cl496 : col 6 = 1 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl413 hu
    let p1 := fun hu => cl348 hu a1
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl196 hu p2
    let p4 := of_not_ne (fun hu => cl479 hu a1)
    let p5 := fun hu => cl334 hu p4
    let p6 := fun hu => cl412 hu
    let p7 := of_not_ne (fun hu => cl74 p5 p6 hu)
    let p8 := fun hu => cl195 hu p7
    let p9 := of_not_ne (fun hu => cl10 p3 hu p8)
    let p10 := fun hu => cl200 p9 hu
    let p11 := fun hu => cl453 hu a1
    let p12 := fun hu => cl402 hu a1
    let p13 := of_not_ne (fun hu => cl158 hu p11 p12)
    let p14 := fun hu => cl358 hu p13
    let p15 := fun hu => cl239 a0 hu
    let p16 := fun hu => cl490 hu a1
    let p17 := of_not_ne (fun hu => cl142 hu p15 p16)
    let p18 := fun hu => cl361 hu p17
    let p19 := fun hu => cl233 a0 hu
    let p20 := fun hu => cl477 hu p19 a1
    let p21 := of_not_ne (fun hu => cl98 p18 hu p20)
    let p22 := fun hu => cl350 hu p21
    let p23 := of_not_ne (fun hu => cl90 p14 p22 hu)
    let p24 := fun hu => cl354 p23 hu
    let p25 := of_not_ne (fun hu => cl138 hu p10 p24)
    let p26 := fun hu => cl250 hu p25
    let p27 := fun hu => cl245 hu p21
    let p28 := fun hu => cl262 hu p4
    let p29 := fun hu => cl191 p9 hu
    let p30 := of_not_ne (fun hu => cl38 p28 p29 hu)
    let p31 := fun hu => cl243 hu p30
    cl30 p26 p27 p31
  have cl497 : col 24 ≠ 2 → col 35 = 0 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl413 hu
    let p1 := fun hu => cl348 hu a2
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl196 hu p2
    let p4 := of_not_ne (fun hu => cl479 hu a2)
    let p5 := fun hu => cl334 hu p4
    let p6 := fun hu => cl412 hu
    let p7 := of_not_ne (fun hu => cl74 p5 p6 hu)
    let p8 := fun hu => cl195 hu p7
    let p9 := of_not_ne (fun hu => cl10 p3 hu p8)
    let p10 := fun hu => cl200 p9 hu
    let p11 := fun hu => cl453 hu a2
    let p12 := fun hu => cl402 hu a2
    let p13 := of_not_ne (fun hu => cl158 hu p11 p12)
    let p14 := fun hu => cl358 hu p13
    let p15 := fun hu => cl361 hu a1
    let p16 := of_not_ne (fun hu => cl98 p15 hu a0)
    let p17 := fun hu => cl350 hu p16
    let p18 := of_not_ne (fun hu => cl90 p14 p17 hu)
    let p19 := fun hu => cl354 p18 hu
    let p20 := of_not_ne (fun hu => cl138 hu p10 p19)
    let p21 := fun hu => cl250 hu p20
    let p22 := fun hu => cl245 hu p16
    let p23 := fun hu => cl262 hu p4
    let p24 := fun hu => cl191 p9 hu
    let p25 := of_not_ne (fun hu => cl38 p23 p24 hu)
    let p26 := fun hu => cl243 hu p25
    cl30 p21 p22 p26
  have cl498 : col 35 = 0 → col 17 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl496 hu a2
    let p1 := of_not_ne (fun hu => cl495 p0 hu a1 a2)
    let p2 := fun hu => cl185 hu p1
    let p3 := fun hu => cl238 hu a0
    let p4 := of_not_ne (fun hu => cl26 p3 p0 hu)
    let p5 := fun hu => cl183 hu p4
    let p6 := of_not_ne (fun hu => cl6 hu p2 p5)
    let p7 := fun hu => cl187 p6 hu
    let p8 := of_not_ne (fun hu => cl497 hu a0 a2)
    let p9 := of_not_ne (fun hu => cl477 p8 hu a2)
    let p10 := fun hu => cl320 p9 hu
    let p11 := of_not_ne (fun hu => cl150 p7 p10 hu)
    let p12 := fun hu => cl330 hu p11
    let p13 := of_not_ne (fun hu => cl70 a1 hu p12)
    let p14 := of_not_ne (fun hu => cl418 p6 p13 hu p0)
    let p15 := fun hu => cl254 p14 hu
    let p16 := of_not_ne (fun hu => cl479 hu a2)
    let p17 := fun hu => cl286 hu p16
    let p18 := fun hu => cl487 hu
    let p19 := of_not_ne (fun hu => cl50 p17 p18 hu)
    let p20 := fun hu => cl285 p19 hu
    let p21 := of_not_ne (fun hu => cl78 hu p15 p20)
    let p22 := fun hu => cl275 p1 hu
    let p23 := fun hu => cl178 p6 hu
    let p24 := fun hu => cl209 hu p13
    let p25 := of_not_ne (fun hu => cl14 p23 p24 hu)
    let p26 := fun hu => cl213 p25 hu
    let p27 := of_not_ne (fun hu => cl82 hu p22 p26)
    cl337 p21 p27
  have cl499 : col 1 ≠ 2 → col 37 ≠ 1 → col 17 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl496 hu a3
    let p1 := of_not_ne (fun hu => cl495 p0 hu a2 a3)
    let p2 := fun hu => cl185 hu p1
    let p3 := of_not_ne (fun hu => cl6 hu p2 a0)
    let p4 := fun hu => cl187 p3 hu
    let p5 := fun hu => cl275 p1 hu
    let p6 := fun hu => cl49 p1 hu
    let p7 := fun hu => cl498 hu a2 a3
    let p8 := fun hu => cl490 hu a3
    let p9 := of_not_ne (fun hu => cl142 p7 hu p8)
    let p10 := fun hu => cl260 hu p9
    let p11 := fun hu => cl420 hu p5 p6 p10 p0 a0
    let p12 := of_not_ne (fun hu => cl70 a2 p11 hu)
    let p13 := fun hu => cl330 p12 hu
    cl150 p4 a1 p13
  have cl500 : col 1 = 2 → col 35 = 1 → col 23 ≠ 1 → col 1 ≠ 1 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl183 a0 hu
    let p1 := of_not_ne (fun hu => cl425 a1 hu a2 p0)
    let p2 := fun hu => cl189 a0 hu
    cl431 p1 a2 a4 a3 p2
  have cl501 : col 17 ≠ 0 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl498 hu a0 a1
    let p1 := fun hu => cl490 hu a1
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl496 hu a1
    let p4 := of_not_ne (fun hu => cl495 p3 hu a0 a1)
    let p5 := fun hu => cl278 p4 hu
    let p6 := fun hu => cl185 hu p4
    let p7 := fun hu => cl500 hu p2 p5 p6 a0
    let p8 := of_not_ne (fun hu => cl499 p7 hu a0 a1)
    let p9 := fun hu => cl320 hu p8
    let p10 := of_not_ne (fun hu => cl6 hu p6 p7)
    let p11 := fun hu => cl181 p10 hu
    let p12 := of_not_ne (fun hu => cl441 p2 hu p9 p11)
    cl477 p12 p9 a1
  have cl502 : col 40 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl501 hu a0)
    let p1 := fun hu => cl322 p0 hu
    let p2 := fun hu => cl208 hu p0
    let p3 := fun hu => cl414 hu
    let p4 := fun hu => cl378 hu a0
    let p5 := of_not_ne (fun hu => cl114 hu p3 p4)
    let p6 := fun hu => cl172 hu p5
    let p7 := of_not_ne (fun hu => cl479 hu a0)
    let p8 := fun hu => cl286 hu p7
    let p9 := fun hu => cl487 hu
    let p10 := of_not_ne (fun hu => cl50 p8 p9 hu)
    let p11 := fun hu => cl168 hu p10
    let p12 := of_not_ne (fun hu => cl2 p6 hu p11)
    let p13 := fun hu => cl170 p12 hu
    let p14 := fun hu => cl325 p0 hu
    let p15 := fun hu => cl176 p12 hu
    let p16 := of_not_ne (fun hu => cl134 p14 p15 hu)
    let p17 := fun hu => cl282 hu p16
    let p18 := fun hu => cl421 hu p2 p13 p17
    let p19 := fun hu => cl470 hu p0 p5
    let p20 := of_not_ne (fun hu => cl6 hu p18 p19)
    let p21 := fun hu => cl184 p20 hu
    let p22 := of_not_ne (fun hu => cl46 p21 hu p17)
    let p23 := fun hu => cl278 p22 hu
    let p24 := fun hu => cl181 p20 hu
    let p25 := fun hu => cl496 hu a0
    let p26 := of_not_ne (fun hu => cl26 p24 p25 hu)
    let p27 := fun hu => cl237 p26 hu
    cl94 p1 p23 p27
  have cl503 : col 35 = 1 → col 31 ≠ 2 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl325 a3 hu
    let p1 := fun hu => cl184 a2 hu
    let p2 := fun hu => cl322 a3 hu
    let p3 := fun hu => cl181 a2 hu
    let p4 := fun hu => cl239 hu a0
    let p5 := of_not_ne (fun hu => cl26 p3 p4 hu)
    let p6 := fun hu => cl237 p5 hu
    let p7 := of_not_ne (fun hu => cl94 p2 hu p6)
    let p8 := fun hu => cl278 hu p7
    let p9 := of_not_ne (fun hu => cl46 p1 p8 hu)
    let p10 := fun hu => cl282 p9 hu
    let p11 := of_not_ne (fun hu => cl134 p0 hu p10)
    let p12 := fun hu => cl176 hu p11
    let p13 := fun hu => cl386 hu p11
    let p14 := of_not_ne (fun hu => cl126 hu p13 a1)
    let p15 := fun hu => cl373 hu p14
    let p16 := fun hu => cl414 hu
    let p17 := of_not_ne (fun hu => cl114 p15 p16 hu)
    let p18 := fun hu => cl174 hu p17
    let p19 := of_not_ne (fun hu => cl2 hu p12 p18)
    let p20 := fun hu => cl169 p19 hu
    let p21 := fun hu => cl276 p9 hu
    let p22 := of_not_ne (fun hu => cl82 p20 hu p21)
    let p23 := fun hu => cl338 hu p22
    let p24 := fun hu => cl166 p19 hu
    let p25 := fun hu => cl487 hu
    let p26 := of_not_ne (fun hu => cl50 p24 p25 hu)
    let p27 := fun hu => cl285 p26 hu
    let p28 := of_not_ne (fun hu => cl78 hu p23 p27)
    let p29 := fun hu => cl253 hu p28
    let p30 := fun hu => cl260 hu a0
    let p31 := fun hu => cl178 a2 hu
    let p32 := fun hu => cl212 hu p22
    let p33 := of_not_ne (fun hu => cl14 p31 p32 hu)
    let p34 := fun hu => cl207 p33 hu
    cl34 p29 p30 p34
  have cl504 : col 11 = 2 → col 31 ≠ 2 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl325 a3 hu
    let p1 := fun hu => cl282 a0 hu
    let p2 := of_not_ne (fun hu => cl134 p0 hu p1)
    let p3 := fun hu => cl176 hu p2
    let p4 := fun hu => cl386 hu p2
    let p5 := of_not_ne (fun hu => cl126 hu p4 a1)
    let p6 := fun hu => cl373 hu p5
    let p7 := fun hu => cl414 hu
    let p8 := of_not_ne (fun hu => cl114 p6 p7 hu)
    let p9 := fun hu => cl174 hu p8
    let p10 := of_not_ne (fun hu => cl2 hu p3 p9)
    let p11 := fun hu => cl169 p10 hu
    let p12 := fun hu => cl178 a2 hu
    let p13 := fun hu => cl503 hu a1 a2 a3
    let p14 := fun hu => cl181 a2 hu
    let p15 := fun hu => cl322 a3 hu
    let p16 := fun hu => cl71 a3 hu
    let p17 := fun hu => cl474 p15 p1 p16 a2 hu
    let p18 := of_not_ne (fun hu => cl26 p14 p17 hu)
    let p19 := fun hu => cl240 p18 hu
    let p20 := of_not_ne (fun hu => cl142 hu p13 p19)
    let p21 := fun hu => cl259 hu p20
    let p22 := fun hu => cl279 a0 hu
    let p23 := of_not_ne (fun hu => cl94 p15 hu p22)
    let p24 := fun hu => cl257 hu p23
    let p25 := of_not_ne (fun hu => cl34 p21 p24 hu)
    let p26 := fun hu => cl207 hu p25
    let p27 := of_not_ne (fun hu => cl14 p12 hu p26)
    let p28 := fun hu => cl212 p27 hu
    let p29 := fun hu => cl276 a0 hu
    cl82 p11 p28 p29
  have cl505 : col 22 = 0 → col 2 ≠ 0 → col 34 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl413 hu
    let p1 := fun hu => cl352 a0 hu
    let p2 := of_not_ne (fun hu => cl138 p1 hu a2)
    let p3 := fun hu => cl200 hu p2
    let p4 := of_not_ne (fun hu => cl10 a1 p3 hu)
    let p5 := fun hu => cl198 p4 hu
    let p6 := of_not_ne (fun hu => cl86 hu p0 p5)
    let p7 := fun hu => cl346 p6 hu
    let p8 := fun hu => cl358 a0 hu
    let p9 := fun hu => cl204 p4 hu
    let p10 := of_not_ne (fun hu => cl158 p8 hu p9)
    let p11 := fun hu => cl401 p10 hu
    let p12 := fun hu => cl502 hu
    cl162 p7 p11 p12
  have cl506 : col 2 ≠ 0 → col 34 ≠ 2 → col 22 ≠ 1 → col 36 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl505 hu a0 a1
    let p1 := of_not_ne (fun hu => cl90 p0 a2 hu)
    let p2 := fun hu => cl357 p1 hu
    let p3 := of_not_ne (fun hu => cl146 a3 hu p2)
    let p4 := fun hu => cl398 p3 hu
    let p5 := fun hu => cl502 hu
    let p6 := of_not_ne (fun hu => cl162 hu p4 p5)
    let p7 := fun hu => cl400 hu p6
    let p8 := fun hu => cl360 p1 hu
    let p9 := of_not_ne (fun hu => cl158 p7 hu p8)
    let p10 := fun hu => cl203 hu p9
    let p11 := fun hu => cl346 hu p6
    let p12 := fun hu => cl413 hu
    let p13 := of_not_ne (fun hu => cl86 p11 p12 hu)
    let p14 := fun hu => cl198 hu p13
    cl10 a0 p10 p14
  have cl507 : col 32 = 0 → col 24 = 1 → col 36 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl379 hu a0
    let p1 := fun hu => cl247 hu a0
    let p2 := fun hu => cl245 hu a1
    let p3 := of_not_ne (fun hu => cl30 p1 p2 hu)
    let p4 := fun hu => cl252 p3 hu
    let p5 := fun hu => cl350 hu a1
    let p6 := of_not_ne (fun hu => cl506 hu p4 p5 a2)
    let p7 := fun hu => cl190 p6 hu
    let p8 := fun hu => cl243 p3 hu
    let p9 := of_not_ne (fun hu => cl38 p7 hu p8)
    let p10 := fun hu => cl263 p9 hu
    let p11 := fun hu => cl193 p6 hu
    let p12 := fun hu => cl412 hu
    let p13 := of_not_ne (fun hu => cl74 p11 p12 hu)
    let p14 := fun hu => cl336 p13 hu
    cl118 p0 p10 p14
  have cl508 : col 8 = 0 → col 36 ≠ 0 → col 24 ≠ 0 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl259 a0 hu
    let p1 := of_not_ne (fun hu => cl142 p0 a3 hu)
    let p2 := fun hu => cl363 hu p1
    let p3 := of_not_ne (fun hu => cl98 a2 hu p2)
    let p4 := fun hu => cl507 hu p3 a1
    let p5 := fun hu => cl396 hu p1
    let p6 := of_not_ne (fun hu => cl130 p4 hu p5)
    let p7 := fun hu => cl412 hu
    let p8 := fun hu => cl487 hu
    let p9 := fun hu => cl253 a0 hu
    let p10 := fun hu => cl341 hu p6
    let p11 := of_not_ne (fun hu => cl78 p9 p10 hu)
    let p12 := fun hu => cl285 hu p11
    let p13 := of_not_ne (fun hu => cl50 hu p8 p12)
    let p14 := fun hu => cl286 p13 hu
    let p15 := fun hu => cl380 hu p6
    let p16 := of_not_ne (fun hu => cl118 p14 p15 hu)
    let p17 := fun hu => cl336 hu p16
    let p18 := of_not_ne (fun hu => cl74 hu p7 p17)
    let p19 := fun hu => cl193 hu p18
    let p20 := fun hu => cl350 hu p3
    let p21 := of_not_ne (fun hu => cl506 p19 hu p20 a1)
    let p22 := fun hu => cl252 hu p21
    let p23 := fun hu => cl141 hu p21
    cl457 p6 p22 p23 p14 p19
  have cl509 : col 32 = 0 → col 36 ≠ 0 → col 24 ≠ 0 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl507 a0 hu a1
    let p1 := of_not_ne (fun hu => cl98 a2 p0 hu)
    let p2 := fun hu => cl394 a0 hu
    let p3 := of_not_ne (fun hu => cl142 p2 a3 hu)
    cl363 p1 p3
  have cl510 : col 34 = 2 → col 32 = 1 → col 29 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl252 hu a0
    let p1 := fun hu => cl141 hu a0
    let p2 := of_not_ne (fun hu => cl457 a1 p0 p1 a2 hu)
    let p3 := fun hu => cl193 p2 hu
    let p4 := fun hu => cl412 hu
    let p5 := fun hu => cl380 hu a1
    let p6 := of_not_ne (fun hu => cl118 a2 p5 hu)
    let p7 := fun hu => cl336 hu p6
    cl74 p3 p4 p7
  have cl511 : col 37 = 2 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl181 a1 hu
    let p1 := fun hu => cl322 a2 hu
    let p2 := fun hu => cl184 a1 hu
    let p3 := fun hu => cl393 hu a0
    let p4 := fun hu => cl504 hu p3 a1 a2
    let p5 := of_not_ne (fun hu => cl46 p2 hu p4)
    let p6 := fun hu => cl278 p5 hu
    let p7 := of_not_ne (fun hu => cl94 p1 p6 hu)
    let p8 := fun hu => cl237 hu p7
    let p9 := of_not_ne (fun hu => cl26 p0 hu p8)
    let p10 := fun hu => cl233 p9 hu
    let p11 := fun hu => cl321 hu a0
    let p12 := of_not_ne (fun hu => cl66 hu p10 p11)
    let p13 := fun hu => cl316 p12 hu
    let p14 := fun hu => cl313 p12 hu
    let p15 := fun hu => cl503 hu p3 a1 a2
    let p16 := fun hu => cl509 hu p13 p14 p15
    let p17 := fun hu => cl275 p5 hu
    let p18 := fun hu => cl178 a1 hu
    let p19 := fun hu => cl508 hu p13 p14 p15
    let p20 := fun hu => cl258 hu p7
    let p21 := of_not_ne (fun hu => cl34 p19 hu p20)
    let p22 := fun hu => cl206 hu p21
    let p23 := of_not_ne (fun hu => cl14 p18 p22 hu)
    let p24 := fun hu => cl213 p23 hu
    let p25 := of_not_ne (fun hu => cl82 hu p17 p24)
    let p26 := fun hu => cl337 hu p25
    let p27 := fun hu => cl254 p21 hu
    let p28 := of_not_ne (fun hu => cl78 p26 p27 hu)
    let p29 := fun hu => cl342 p28 hu
    let p30 := of_not_ne (fun hu => cl130 p16 hu p29)
    let p31 := fun hu => cl412 hu
    let p32 := fun hu => cl487 hu
    let p33 := fun hu => cl285 hu p28
    let p34 := of_not_ne (fun hu => cl50 hu p32 p33)
    let p35 := fun hu => cl286 p34 hu
    let p36 := fun hu => cl380 hu p30
    let p37 := of_not_ne (fun hu => cl118 p35 p36 hu)
    let p38 := fun hu => cl336 hu p37
    let p39 := of_not_ne (fun hu => cl74 hu p31 p38)
    let p40 := fun hu => cl193 hu p39
    let p41 := fun hu => cl510 hu p30 p35
    let p42 := of_not_ne (fun hu => cl506 p40 p41 hu p13)
    let p43 := fun hu => cl353 p42 hu
    let p44 := of_not_ne (fun hu => cl457 p30 hu p43 p35 p40)
    let p45 := fun hu => cl350 p42 hu
    let p46 := of_not_ne (fun hu => cl98 p14 p45 hu)
    cl246 p44 p46
  have cl512 : col 22 = 1 → col 32 = 1 → col 36 ≠ 0 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl248 hu a1
    let p1 := fun hu => cl187 a3 hu
    let p2 := fun hu => cl511 hu a3 a4
    let p3 := of_not_ne (fun hu => cl150 p1 hu p2)
    let p4 := fun hu => cl320 hu p3
    let p5 := fun hu => cl356 a0 hu
    let p6 := of_not_ne (fun hu => cl146 a2 p5 hu)
    let p7 := fun hu => cl318 hu p6
    let p8 := of_not_ne (fun hu => cl66 hu p4 p7)
    let p9 := fun hu => cl313 p8 hu
    let p10 := fun hu => cl350 a0 hu
    let p11 := of_not_ne (fun hu => cl98 p9 p10 hu)
    let p12 := fun hu => cl246 hu p11
    let p13 := of_not_ne (fun hu => cl30 hu p0 p12)
    let p14 := fun hu => cl250 p13 hu
    let p15 := fun hu => cl353 a0 hu
    let p16 := of_not_ne (fun hu => cl138 p14 p15 hu)
    let p17 := of_not_ne (fun hu => cl510 p16 a1 hu)
    let p18 := fun hu => cl286 hu p17
    let p19 := fun hu => cl487 hu
    let p20 := of_not_ne (fun hu => cl50 p18 p19 hu)
    let p21 := fun hu => cl184 a3 hu
    let p22 := fun hu => cl390 hu p6
    let p23 := fun hu => cl504 hu p22 a3 a4
    let p24 := of_not_ne (fun hu => cl46 p21 hu p23)
    let p25 := fun hu => cl275 p24 hu
    let p26 := fun hu => cl178 a3 hu
    let p27 := fun hu => cl395 a1 hu
    let p28 := fun hu => cl508 hu a2 p9 p27
    let p29 := fun hu => cl322 a4 hu
    let p30 := fun hu => cl278 p24 hu
    let p31 := of_not_ne (fun hu => cl94 p29 p30 hu)
    let p32 := fun hu => cl258 hu p31
    let p33 := of_not_ne (fun hu => cl34 p28 hu p32)
    let p34 := fun hu => cl206 hu p33
    let p35 := of_not_ne (fun hu => cl14 p26 p34 hu)
    let p36 := fun hu => cl213 p35 hu
    let p37 := of_not_ne (fun hu => cl82 hu p25 p36)
    let p38 := fun hu => cl337 hu p37
    let p39 := fun hu => cl341 hu a1
    let p40 := of_not_ne (fun hu => cl78 p38 p39 hu)
    cl285 p20 p40
  have cl513 : col 11 = 1 → col 20 ≠ 0 → col 8 ≠ 0 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl208 hu a3
    let p1 := fun hu => cl275 a0 hu
    let p2 := of_not_ne (fun hu => cl82 a1 p1 hu)
    let p3 := fun hu => cl213 hu p2
    let p4 := of_not_ne (fun hu => cl14 p0 hu p3)
    let p5 := fun hu => cl322 a3 hu
    let p6 := fun hu => cl278 a0 hu
    let p7 := of_not_ne (fun hu => cl94 p5 p6 hu)
    let p8 := fun hu => cl258 hu p7
    let p9 := of_not_ne (fun hu => cl34 a2 hu p8)
    cl206 p4 p9
  have cl514 : col 12 = 2 → col 8 ≠ 0 → col 19 ≠ 1 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl285 a0 hu
    let p1 := of_not_ne (fun hu => cl78 hu a2 p0)
    let p2 := fun hu => cl337 p1 hu
    let p3 := fun hu => cl184 a3 hu
    let p4 := fun hu => cl513 hu p2 a1 a4
    let p5 := of_not_ne (fun hu => cl46 p3 p4 hu)
    let p6 := fun hu => cl276 p5 hu
    let p7 := of_not_ne (fun hu => cl82 p2 hu p6)
    let p8 := fun hu => cl170 hu p7
    let p9 := fun hu => cl168 hu a0
    let p10 := of_not_ne (fun hu => cl2 hu p8 p9)
    let p11 := fun hu => cl414 hu
    let p12 := of_not_ne (fun hu => cl504 p5 hu a3 a4)
    let p13 := fun hu => cl375 hu p12
    let p14 := of_not_ne (fun hu => cl114 hu p11 p13)
    cl172 p10 p14
  have cl515 : col 29 ≠ 0 → col 22 ≠ 1 → col 32 = 1 → col 36 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl510 hu a2 a0
    let p1 := of_not_ne (fun hu => cl506 hu p0 a1 a3)
    let p2 := fun hu => cl412 hu
    let p3 := fun hu => cl380 hu a2
    let p4 := of_not_ne (fun hu => cl118 a0 p3 hu)
    let p5 := fun hu => cl336 hu p4
    let p6 := of_not_ne (fun hu => cl74 hu p2 p5)
    cl193 p1 p6
  have cl516 : col 32 = 1 → col 36 ≠ 0 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl512 hu a0 a1 a2 a3
    let p1 := of_not_ne (fun hu => cl515 hu p0 a0 a1)
    let p2 := fun hu => cl286 hu p1
    let p3 := fun hu => cl487 hu
    let p4 := of_not_ne (fun hu => cl50 p2 p3 hu)
    let p5 := fun hu => cl341 hu a0
    let p6 := of_not_ne (fun hu => cl514 p4 hu p5 a2 a3)
    let p7 := fun hu => cl285 p4 hu
    let p8 := of_not_ne (fun hu => cl78 hu p5 p7)
    cl253 p6 p8
  have cl517 : col 31 = 2 → col 0 ≠ 2 → col 33 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl375 hu a0
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl172 hu p2
    let p4 := fun hu => cl387 a0 hu
    let p5 := of_not_ne (fun hu => cl134 a2 hu p4)
    let p6 := fun hu => cl176 hu p5
    cl2 p3 p6 a1
  have cl518 : col 8 ≠ 0 → col 12 = 2 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl322 a3 hu
    let p1 := fun hu => cl184 a2 hu
    let p2 := fun hu => cl168 hu a1
    let p3 := fun hu => cl325 a3 hu
    let p4 := fun hu => cl517 hu p2 p3
    let p5 := fun hu => cl504 hu p4 a2 a3
    let p6 := of_not_ne (fun hu => cl46 p1 hu p5)
    let p7 := fun hu => cl278 p6 hu
    let p8 := of_not_ne (fun hu => cl514 a1 a0 hu a2 a3)
    let p9 := fun hu => cl254 hu p8
    let p10 := of_not_ne (fun hu => cl34 a0 p9 hu)
    let p11 := fun hu => cl258 p10 hu
    cl94 p0 p7 p11
  have cl519 : col 22 ≠ 1 → col 9 ≠ 1 → col 22 ≠ 0 → col 7 ≠ 0 → col 36 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl90 a2 a0 hu)
    let p1 := fun hu => cl354 p0 hu
    let p2 := of_not_ne (fun hu => cl506 hu p1 a0 a4)
    let p3 := fun hu => cl199 p2 hu
    let p4 := of_not_ne (fun hu => cl138 p3 hu p1)
    let p5 := fun hu => cl251 hu p4
    let p6 := fun hu => cl190 p2 hu
    let p7 := of_not_ne (fun hu => cl38 p6 a1 hu)
    let p8 := fun hu => cl243 hu p7
    cl30 a3 p5 p8
  have cl520 : col 12 = 2 → col 36 ≠ 0 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl518 hu a0 a2 a3)
    let p1 := fun hu => cl168 hu a0
    let p2 := fun hu => cl325 a3 hu
    let p3 := fun hu => cl517 hu p1 p2
    let p4 := fun hu => cl503 hu p3 a2 a3
    let p5 := of_not_ne (fun hu => cl508 p0 a1 hu p4)
    let p6 := fun hu => cl313 hu p5
    let p7 := fun hu => cl187 a2 hu
    let p8 := fun hu => cl511 hu a2 a3
    let p9 := of_not_ne (fun hu => cl150 p7 hu p8)
    let p10 := fun hu => cl320 hu p9
    let p11 := of_not_ne (fun hu => cl66 p6 p10 hu)
    let p12 := fun hu => cl318 p11 hu
    let p13 := of_not_ne (fun hu => cl146 a1 hu p12)
    let p14 := fun hu => cl356 hu p13
    let p15 := fun hu => cl516 hu a1 a2 a3
    let p16 := fun hu => cl259 p0 hu
    let p17 := of_not_ne (fun hu => cl142 p16 p4 hu)
    let p18 := fun hu => cl396 hu p17
    let p19 := of_not_ne (fun hu => cl130 hu p15 p18)
    let p20 := fun hu => cl379 hu p19
    let p21 := fun hu => cl288 a0 hu
    let p22 := of_not_ne (fun hu => cl118 p20 hu p21)
    let p23 := fun hu => cl263 hu p22
    let p24 := fun hu => cl349 hu p5
    let p25 := fun hu => cl244 hu p5
    cl519 p14 p23 p24 p25 a1
  have cl521 : col 36 = 2 → col 36 ≠ 0 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl487 hu
    let p1 := fun hu => cl520 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl283 p2 hu
    let p4 := fun hu => cl187 a2 hu
    let p5 := fun hu => cl511 hu a2 a3
    let p6 := of_not_ne (fun hu => cl150 p4 hu p5)
    let p7 := fun hu => cl320 hu p6
    let p8 := fun hu => cl318 hu a0
    let p9 := of_not_ne (fun hu => cl66 hu p7 p8)
    let p10 := fun hu => cl313 p9 hu
    let p11 := fun hu => cl390 hu a0
    let p12 := fun hu => cl503 hu p11 a2 a3
    let p13 := fun hu => cl508 hu a1 p10 p12
    let p14 := fun hu => cl322 a3 hu
    let p15 := fun hu => cl184 a2 hu
    let p16 := fun hu => cl504 hu p11 a2 a3
    let p17 := of_not_ne (fun hu => cl46 p15 hu p16)
    let p18 := fun hu => cl278 p17 hu
    let p19 := of_not_ne (fun hu => cl94 p14 p18 hu)
    let p20 := fun hu => cl258 hu p19
    let p21 := of_not_ne (fun hu => cl34 p13 hu p20)
    let p22 := fun hu => cl254 p21 hu
    let p23 := fun hu => cl509 hu a1 p10 p12
    let p24 := fun hu => cl516 hu a1 a2 a3
    let p25 := of_not_ne (fun hu => cl130 p23 p24 hu)
    let p26 := fun hu => cl342 hu p25
    cl78 p3 p22 p26
  have cl522 : col 24 ≠ 0 → col 8 ≠ 2 → col 35 ≠ 1 → col 19 ≠ 0 → col 32 ≠ 1 → col 36 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl508 hu a5 a0 a2
    let p1 := of_not_ne (fun hu => cl34 p0 hu a1)
    let p2 := fun hu => cl254 p1 hu
    let p3 := fun hu => cl509 hu a5 a0 a2
    let p4 := of_not_ne (fun hu => cl130 p3 a4 hu)
    let p5 := fun hu => cl342 hu p4
    cl78 a3 p2 p5
  have cl523 : col 36 ≠ 0 → col 1 = 0 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl322 a2 hu
    let p1 := fun hu => cl184 a1 hu
    let p2 := fun hu => cl521 hu a0 a1 a2
    let p3 := of_not_ne (fun hu => cl146 a0 hu p2)
    let p4 := fun hu => cl398 p3 hu
    let p5 := fun hu => cl502 hu
    let p6 := of_not_ne (fun hu => cl162 hu p4 p5)
    let p7 := fun hu => cl376 hu p6
    let p8 := fun hu => cl414 hu
    let p9 := of_not_ne (fun hu => cl114 p7 p8 hu)
    let p10 := fun hu => cl375 p9 hu
    let p11 := fun hu => cl504 hu p10 a1 a2
    let p12 := of_not_ne (fun hu => cl46 p1 hu p11)
    let p13 := fun hu => cl278 p12 hu
    let p14 := of_not_ne (fun hu => cl94 p0 p13 hu)
    let p15 := fun hu => cl258 hu p14
    let p16 := fun hu => cl503 hu p10 a1 a2
    let p17 := fun hu => cl487 hu
    let p18 := fun hu => cl520 hu a0 a1 a2
    let p19 := of_not_ne (fun hu => cl50 hu p17 p18)
    let p20 := fun hu => cl283 p19 hu
    let p21 := fun hu => cl516 hu a0 a1 a2
    let p22 := of_not_ne (fun hu => cl522 hu p15 p16 p20 p21 a0)
    let p23 := fun hu => cl349 hu p22
    let p24 := fun hu => cl356 hu p3
    let p25 := of_not_ne (fun hu => cl90 p23 p24 hu)
    let p26 := fun hu => cl354 p25 hu
    let p27 := of_not_ne (fun hu => cl506 hu p26 p24 a0)
    let p28 := fun hu => cl193 p27 hu
    let p29 := fun hu => cl412 hu
    let p30 := fun hu => cl286 p19 hu
    let p31 := fun hu => cl244 hu p22
    let p32 := of_not_ne (fun hu => cl519 p24 hu p23 p31 a0)
    let p33 := fun hu => cl263 p32 hu
    let p34 := of_not_ne (fun hu => cl118 p30 p33 hu)
    let p35 := fun hu => cl336 hu p34
    cl74 p28 p29 p35
  have cl524 : col 1 = 0 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl181 a0 hu
    let p1 := fun hu => cl322 a1 hu
    let p2 := of_not_ne (fun hu => cl523 hu a0 a1)
    let p3 := fun hu => cl388 hu p2
    let p4 := fun hu => cl187 a0 hu
    let p5 := fun hu => cl511 hu a0 a1
    let p6 := of_not_ne (fun hu => cl150 p4 hu p5)
    let p7 := fun hu => cl392 hu p6
    let p8 := of_not_ne (fun hu => cl126 p3 p7 hu)
    let p9 := fun hu => cl387 p8 hu
    let p10 := fun hu => cl71 a1 hu
    let p11 := fun hu => cl474 p1 p9 p10 a0 hu
    let p12 := fun hu => cl316 hu p2
    let p13 := fun hu => cl320 hu p6
    let p14 := of_not_ne (fun hu => cl66 p12 p13 hu)
    let p15 := fun hu => cl234 hu p14
    cl26 p0 p11 p15
  have cl525 : col 36 = 0 → col 1 = 1 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl355 hu a0
    let p1 := fun hu => cl208 hu a2
    let p2 := fun hu => cl325 a2 hu
    let p3 := fun hu => cl388 hu a0
    let p4 := fun hu => cl328 a2 hu
    let p5 := fun hu => cl188 a1 hu
    let p6 := of_not_ne (fun hu => cl150 p4 p5 hu)
    let p7 := fun hu => cl393 hu p6
    let p8 := of_not_ne (fun hu => cl126 p3 hu p7)
    let p9 := fun hu => cl386 p8 hu
    let p10 := of_not_ne (fun hu => cl134 p2 p9 hu)
    let p11 := fun hu => cl282 hu p10
    let p12 := of_not_ne (fun hu => cl421 a1 p1 hu p11)
    let p13 := fun hu => cl338 hu p12
    let p14 := fun hu => cl170 hu p12
    let p15 := fun hu => cl177 hu p10
    let p16 := of_not_ne (fun hu => cl2 hu p14 p15)
    let p17 := fun hu => cl166 p16 hu
    let p18 := fun hu => cl487 hu
    let p19 := of_not_ne (fun hu => cl50 p17 p18 hu)
    let p20 := fun hu => cl285 p19 hu
    let p21 := of_not_ne (fun hu => cl78 hu p13 p20)
    let p22 := fun hu => cl340 p21 hu
    let p23 := fun hu => cl182 a1 hu
    let p24 := fun hu => cl322 a2 hu
    let p25 := fun hu => cl253 hu p21
    let p26 := fun hu => cl179 a1 hu
    let p27 := of_not_ne (fun hu => cl14 p1 p26 hu)
    let p28 := fun hu => cl207 p27 hu
    let p29 := of_not_ne (fun hu => cl34 p25 hu p28)
    let p30 := fun hu => cl257 p29 hu
    let p31 := of_not_ne (fun hu => cl94 p24 p30 hu)
    let p32 := fun hu => cl237 hu p31
    let p33 := of_not_ne (fun hu => cl26 hu p23 p32)
    let p34 := fun hu => cl238 p33 hu
    let p35 := fun hu => cl260 p29 hu
    let p36 := of_not_ne (fun hu => cl142 p34 p35 hu)
    let p37 := fun hu => cl396 hu p36
    let p38 := of_not_ne (fun hu => cl130 p22 hu p37)
    let p39 := of_not_ne (fun hu => cl424 p38 p20 p18 hu)
    let p40 := fun hu => cl262 hu p39
    let p41 := fun hu => cl316 hu a0
    let p42 := fun hu => cl321 hu p6
    let p43 := of_not_ne (fun hu => cl66 p41 hu p42)
    let p44 := fun hu => cl314 p43 hu
    let p45 := fun hu => cl363 hu p36
    let p46 := of_not_ne (fun hu => cl98 hu p44 p45)
    let p47 := fun hu => cl244 hu p46
    let p48 := fun hu => cl248 hu p38
    let p49 := of_not_ne (fun hu => cl30 p47 p48 hu)
    let p50 := fun hu => cl243 p49 hu
    let p51 := of_not_ne (fun hu => cl38 p40 hu p50)
    let p52 := fun hu => cl191 hu p51
    let p53 := fun hu => cl334 hu p39
    let p54 := fun hu => cl412 hu
    let p55 := of_not_ne (fun hu => cl74 p53 p54 hu)
    let p56 := fun hu => cl195 hu p55
    let p57 := of_not_ne (fun hu => cl10 hu p52 p56)
    let p58 := fun hu => cl199 p57 hu
    let p59 := fun hu => cl252 p49 hu
    let p60 := of_not_ne (fun hu => cl138 p58 hu p59)
    let p61 := fun hu => cl353 hu p60
    let p62 := fun hu => cl202 p57 hu
    let p63 := fun hu => cl397 a0 hu
    let p64 := fun hu => cl502 hu
    let p65 := of_not_ne (fun hu => cl162 p63 hu p64)
    let p66 := fun hu => cl401 hu p65
    let p67 := of_not_ne (fun hu => cl158 p62 p66 hu)
    let p68 := fun hu => cl360 hu p67
    cl90 p0 p61 p68
  have cl526 : col 33 = 2 → col 16 = 1 → col 1 = 1 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl314 a1 hu
    let p1 := fun hu => cl182 a2 hu
    let p2 := fun hu => cl322 a3 hu
    let p3 := fun hu => cl208 hu a3
    let p4 := fun hu => cl282 hu a0
    let p5 := of_not_ne (fun hu => cl421 a2 p3 hu p4)
    let p6 := fun hu => cl338 hu p5
    let p7 := fun hu => cl170 hu p5
    let p8 := fun hu => cl177 hu a0
    let p9 := of_not_ne (fun hu => cl2 hu p7 p8)
    let p10 := fun hu => cl166 p9 hu
    let p11 := fun hu => cl487 hu
    let p12 := of_not_ne (fun hu => cl50 p10 p11 hu)
    let p13 := fun hu => cl285 p12 hu
    let p14 := of_not_ne (fun hu => cl78 hu p6 p13)
    let p15 := fun hu => cl253 hu p14
    let p16 := fun hu => cl179 a2 hu
    let p17 := of_not_ne (fun hu => cl14 p3 p16 hu)
    let p18 := fun hu => cl207 p17 hu
    let p19 := of_not_ne (fun hu => cl34 p15 hu p18)
    let p20 := fun hu => cl257 p19 hu
    let p21 := of_not_ne (fun hu => cl94 p2 p20 hu)
    let p22 := fun hu => cl237 hu p21
    let p23 := of_not_ne (fun hu => cl26 hu p1 p22)
    let p24 := fun hu => cl238 p23 hu
    let p25 := fun hu => cl260 p19 hu
    let p26 := of_not_ne (fun hu => cl142 p24 p25 hu)
    let p27 := fun hu => cl363 hu p26
    let p28 := of_not_ne (fun hu => cl98 hu p0 p27)
    let p29 := fun hu => cl349 hu p28
    let p30 := fun hu => cl525 hu a2 a3
    let p31 := fun hu => cl317 a1 hu
    let p32 := of_not_ne (fun hu => cl146 p30 p31 hu)
    let p33 := fun hu => cl357 hu p32
    let p34 := of_not_ne (fun hu => cl90 p29 hu p33)
    let p35 := fun hu => cl353 p34 hu
    let p36 := fun hu => cl244 hu p28
    let p37 := fun hu => cl340 p14 hu
    let p38 := fun hu => cl396 hu p26
    let p39 := of_not_ne (fun hu => cl130 p37 hu p38)
    let p40 := fun hu => cl248 hu p39
    let p41 := of_not_ne (fun hu => cl30 p36 p40 hu)
    let p42 := fun hu => cl252 p41 hu
    let p43 := of_not_ne (fun hu => cl138 hu p35 p42)
    let p44 := fun hu => cl199 hu p43
    let p45 := of_not_ne (fun hu => cl424 p39 p13 p11 hu)
    let p46 := fun hu => cl262 hu p45
    let p47 := fun hu => cl243 p41 hu
    let p48 := of_not_ne (fun hu => cl38 p46 hu p47)
    let p49 := fun hu => cl191 hu p48
    let p50 := fun hu => cl334 hu p45
    let p51 := fun hu => cl412 hu
    let p52 := of_not_ne (fun hu => cl74 p50 p51 hu)
    let p53 := fun hu => cl195 hu p52
    cl10 p44 p49 p53
  have cl527 : col 16 = 1 → col 1 = 1 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl314 a0 hu
    let p1 := fun hu => cl182 a1 hu
    let p2 := fun hu => cl322 a2 hu
    let p3 := fun hu => cl325 a2 hu
    let p4 := fun hu => cl526 hu a0 a1 a2
    let p5 := of_not_ne (fun hu => cl134 p3 hu p4)
    let p6 := fun hu => cl176 hu p5
    let p7 := fun hu => cl386 hu p5
    let p8 := fun hu => cl525 hu a1 a2
    let p9 := fun hu => cl317 a0 hu
    let p10 := of_not_ne (fun hu => cl146 p8 p9 hu)
    let p11 := fun hu => cl390 hu p10
    let p12 := of_not_ne (fun hu => cl126 hu p7 p11)
    let p13 := fun hu => cl373 hu p12
    let p14 := fun hu => cl414 hu
    let p15 := of_not_ne (fun hu => cl114 p13 p14 hu)
    let p16 := fun hu => cl174 hu p15
    let p17 := of_not_ne (fun hu => cl2 hu p6 p16)
    let p18 := fun hu => cl169 p17 hu
    let p19 := fun hu => cl208 hu a2
    let p20 := fun hu => cl179 a1 hu
    let p21 := of_not_ne (fun hu => cl14 p19 p20 hu)
    let p22 := fun hu => cl213 p21 hu
    let p23 := of_not_ne (fun hu => cl82 p18 hu p22)
    let p24 := fun hu => cl338 hu p23
    let p25 := fun hu => cl166 p17 hu
    let p26 := fun hu => cl487 hu
    let p27 := of_not_ne (fun hu => cl50 p25 p26 hu)
    let p28 := fun hu => cl285 p27 hu
    let p29 := of_not_ne (fun hu => cl78 hu p24 p28)
    let p30 := fun hu => cl253 hu p29
    let p31 := fun hu => cl207 p21 hu
    let p32 := of_not_ne (fun hu => cl34 p30 hu p31)
    let p33 := fun hu => cl257 p32 hu
    let p34 := of_not_ne (fun hu => cl94 p2 p33 hu)
    let p35 := fun hu => cl237 hu p34
    let p36 := of_not_ne (fun hu => cl26 hu p1 p35)
    let p37 := fun hu => cl238 p36 hu
    let p38 := fun hu => cl260 p32 hu
    let p39 := of_not_ne (fun hu => cl142 p37 p38 hu)
    let p40 := fun hu => cl363 hu p39
    let p41 := of_not_ne (fun hu => cl98 hu p0 p40)
    let p42 := fun hu => cl349 hu p41
    let p43 := fun hu => cl357 hu p10
    let p44 := of_not_ne (fun hu => cl90 p42 hu p43)
    let p45 := fun hu => cl353 p44 hu
    let p46 := fun hu => cl244 hu p41
    let p47 := fun hu => cl340 p29 hu
    let p48 := fun hu => cl396 hu p39
    let p49 := of_not_ne (fun hu => cl130 p47 hu p48)
    let p50 := fun hu => cl248 hu p49
    let p51 := of_not_ne (fun hu => cl30 p46 p50 hu)
    let p52 := fun hu => cl252 p51 hu
    let p53 := of_not_ne (fun hu => cl138 hu p45 p52)
    let p54 := fun hu => cl199 hu p53
    let p55 := of_not_ne (fun hu => cl424 p49 p28 p26 hu)
    let p56 := fun hu => cl262 hu p55
    let p57 := fun hu => cl243 p51 hu
    let p58 := of_not_ne (fun hu => cl38 p56 hu p57)
    let p59 := fun hu => cl191 hu p58
    let p60 := fun hu => cl334 hu p55
    let p61 := fun hu => cl412 hu
    let p62 := of_not_ne (fun hu => cl74 p60 p61 hu)
    let p63 := fun hu => cl195 hu p62
    cl10 p54 p59 p63
  have cl528 : col 0 = 0 → col 19 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl169 a0 hu
    let p1 := of_not_ne (fun hu => cl82 p0 hu a2)
    let p2 := fun hu => cl338 hu p1
    let p3 := fun hu => cl166 a0 hu
    let p4 := fun hu => cl487 hu
    let p5 := of_not_ne (fun hu => cl50 p3 p4 hu)
    let p6 := fun hu => cl285 p5 hu
    cl78 a1 p2 p6
  have cl529 : col 0 = 1 → col 1 = 1 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl208 hu a2
    let p1 := fun hu => cl170 a0 hu
    let p2 := of_not_ne (fun hu => cl421 a1 p0 p1 hu)
    let p3 := fun hu => cl325 a2 hu
    let p4 := fun hu => cl176 a0 hu
    let p5 := of_not_ne (fun hu => cl134 p3 p4 hu)
    cl282 p2 p5
  have cl530 : col 1 = 1 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl322 a1 hu
    let p2 := fun hu => cl527 hu a0 a1
    let p3 := fun hu => cl328 a1 hu
    let p4 := fun hu => cl188 a0 hu
    let p5 := of_not_ne (fun hu => cl150 p3 p4 hu)
    let p6 := fun hu => cl321 hu p5
    let p7 := of_not_ne (fun hu => cl66 hu p2 p6)
    let p8 := fun hu => cl232 hu p7
    let p9 := fun hu => cl182 a0 hu
    let p10 := of_not_ne (fun hu => cl26 p8 p9 hu)
    let p11 := fun hu => cl237 p10 hu
    let p12 := of_not_ne (fun hu => cl94 p1 hu p11)
    let p13 := fun hu => cl257 hu p12
    let p14 := fun hu => cl208 hu a1
    let p15 := fun hu => cl179 a0 hu
    let p16 := of_not_ne (fun hu => cl14 p14 p15 hu)
    let p17 := fun hu => cl207 p16 hu
    let p18 := of_not_ne (fun hu => cl34 hu p13 p17)
    let p19 := fun hu => cl253 p18 hu
    let p20 := fun hu => cl213 p16 hu
    let p21 := fun hu => cl528 hu p19 p20
    let p22 := fun hu => cl529 hu a0 a1
    let p23 := of_not_ne (fun hu => cl2 p21 p22 hu)
    let p24 := fun hu => cl174 p23 hu
    let p25 := of_not_ne (fun hu => cl114 hu p0 p24)
    let p26 := fun hu => cl373 p25 hu
    let p27 := fun hu => cl325 a1 hu
    let p28 := fun hu => cl177 p23 hu
    let p29 := of_not_ne (fun hu => cl134 p27 hu p28)
    let p30 := fun hu => cl386 hu p29
    let p31 := fun hu => cl393 hu p5
    cl126 p26 p30 p31
  have cl531 : col 16 = 0 → col 8 ≠ 2 → col 32 ≠ 1 → col 19 ≠ 0 → col 17 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl232 hu a0
    let p1 := fun hu => cl313 a0 hu
    let p2 := fun hu => cl316 a0 hu
    let p3 := of_not_ne (fun hu => cl522 p1 a1 hu a3 a2 p2)
    let p4 := fun hu => cl239 hu p3
    let p5 := fun hu => cl524 hu a4
    let p6 := fun hu => cl530 hu a4
    let p7 := of_not_ne (fun hu => cl6 p5 p6 hu)
    let p8 := fun hu => cl183 p7 hu
    cl26 p0 p4 p8
  have cl532 : col 35 ≠ 1 → col 22 ≠ 1 → col 35 ≠ 0 → col 8 ≠ 2 → col 32 ≠ 1 → col 19 ≠ 0 → col 29 ≠ 2 → col 36 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl522 hu a3 a0 a5 a4 a7)
    let p1 := fun hu => cl349 hu p0
    let p2 := fun hu => cl244 hu p0
    let p3 := of_not_ne (fun hu => cl519 a1 hu p1 p2 a7)
    let p4 := of_not_ne (fun hu => cl142 a2 a0 hu)
    let p5 := fun hu => cl396 hu p4
    let p6 := of_not_ne (fun hu => cl130 hu a4 p5)
    let p7 := fun hu => cl379 hu p6
    let p8 := of_not_ne (fun hu => cl118 p7 hu a6)
    cl263 p3 p8
  have cl533 : col 8 = 0 → col 32 ≠ 1 → col 19 ≠ 0 → col 29 ≠ 2 → col 17 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl328 a4 hu
    let p1 := fun hu => cl524 hu a4
    let p2 := fun hu => cl530 hu a4
    let p3 := of_not_ne (fun hu => cl6 p1 p2 hu)
    let p4 := fun hu => cl189 p3 hu
    let p5 := of_not_ne (fun hu => cl150 p0 hu p4)
    let p6 := fun hu => cl392 hu p5
    let p7 := fun hu => cl470 p3 a4 hu
    let p8 := fun hu => cl414 hu
    let p9 := of_not_ne (fun hu => cl114 p7 p8 hu)
    let p10 := fun hu => cl375 p9 hu
    let p11 := of_not_ne (fun hu => cl126 hu p6 p10)
    let p12 := fun hu => cl388 p11 hu
    let p13 := fun hu => cl36 a0 hu
    let p14 := fun hu => cl531 hu p13 a1 a2 a4
    let p15 := fun hu => cl320 hu p5
    let p16 := of_not_ne (fun hu => cl66 p14 p15 hu)
    let p17 := fun hu => cl318 p16 hu
    let p18 := of_not_ne (fun hu => cl146 p12 hu p17)
    let p19 := fun hu => cl356 hu p18
    let p20 := fun hu => cl259 a0 hu
    let p21 := of_not_ne (fun hu => cl532 hu p19 p20 p13 a1 a2 a3 p12)
    let p22 := fun hu => cl362 hu p21
    let p23 := fun hu => cl315 p16 hu
    let p24 := of_not_ne (fun hu => cl98 hu p22 p23)
    let p25 := fun hu => cl349 hu p24
    let p26 := fun hu => cl244 hu p24
    let p27 := of_not_ne (fun hu => cl519 p19 hu p25 p26 p12)
    let p28 := fun hu => cl263 p27 hu
    let p29 := of_not_ne (fun hu => cl118 hu p28 a3)
    let p30 := fun hu => cl379 p29 hu
    let p31 := fun hu => cl242 hu p27
    let p32 := of_not_ne (fun hu => cl30 p26 p31 hu)
    let p33 := fun hu => cl249 p32 hu
    cl130 p30 a1 p33
  have cl534 : col 19 ≠ 0 → col 12 = 2 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl328 a2 hu
    let p1 := fun hu => cl524 hu a2
    let p2 := fun hu => cl530 hu a2
    let p3 := of_not_ne (fun hu => cl6 p1 p2 hu)
    let p4 := fun hu => cl189 p3 hu
    let p5 := of_not_ne (fun hu => cl150 p0 hu p4)
    let p6 := fun hu => cl392 hu p5
    let p7 := fun hu => cl168 hu a1
    let p8 := fun hu => cl325 a2 hu
    let p9 := fun hu => cl517 hu p7 p8
    let p10 := of_not_ne (fun hu => cl126 hu p6 p9)
    let p11 := fun hu => cl388 p10 hu
    let p12 := fun hu => cl322 a2 hu
    let p13 := fun hu => cl285 a1 hu
    let p14 := of_not_ne (fun hu => cl78 a0 hu p13)
    let p15 := fun hu => cl341 p14 hu
    let p16 := fun hu => cl288 a1 hu
    let p17 := fun hu => cl533 hu p15 a0 p16 a2
    let p18 := fun hu => cl254 hu p14
    let p19 := of_not_ne (fun hu => cl34 p17 p18 hu)
    let p20 := fun hu => cl258 p19 hu
    let p21 := of_not_ne (fun hu => cl94 p12 hu p20)
    let p22 := fun hu => cl236 hu p21
    let p23 := fun hu => cl183 p3 hu
    let p24 := of_not_ne (fun hu => cl26 hu p22 p23)
    let p25 := fun hu => cl232 p24 hu
    let p26 := fun hu => cl320 hu p5
    let p27 := of_not_ne (fun hu => cl66 p25 p26 hu)
    let p28 := fun hu => cl318 p27 hu
    let p29 := of_not_ne (fun hu => cl146 p11 hu p28)
    let p30 := fun hu => cl356 hu p29
    let p31 := fun hu => cl238 p24 hu
    let p32 := fun hu => cl261 p19 hu
    let p33 := of_not_ne (fun hu => cl142 p31 hu p32)
    let p34 := fun hu => cl362 hu p33
    let p35 := fun hu => cl315 p27 hu
    let p36 := of_not_ne (fun hu => cl98 hu p34 p35)
    let p37 := fun hu => cl349 hu p36
    let p38 := fun hu => cl244 hu p36
    let p39 := of_not_ne (fun hu => cl519 p30 hu p37 p38 p11)
    let p40 := fun hu => cl263 p39 hu
    let p41 := of_not_ne (fun hu => cl118 hu p40 p16)
    let p42 := fun hu => cl379 p41 hu
    let p43 := fun hu => cl242 hu p39
    let p44 := of_not_ne (fun hu => cl30 p38 p43 hu)
    let p45 := fun hu => cl249 p44 hu
    cl130 p42 p15 p45
  have cl535 : col 19 = 0 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl322 a1 hu
    let p1 := fun hu => cl253 hu a0
    let p2 := fun hu => cl208 hu a1
    let p3 := fun hu => cl524 hu a1
    let p4 := fun hu => cl530 hu a1
    let p5 := of_not_ne (fun hu => cl6 p3 p4 hu)
    let p6 := fun hu => cl180 p5 hu
    let p7 := of_not_ne (fun hu => cl14 p2 hu p6)
    let p8 := fun hu => cl206 p7 hu
    let p9 := of_not_ne (fun hu => cl34 p1 p8 hu)
    let p10 := fun hu => cl258 p9 hu
    let p11 := of_not_ne (fun hu => cl94 p0 hu p10)
    let p12 := fun hu => cl236 hu p11
    let p13 := fun hu => cl183 p5 hu
    let p14 := of_not_ne (fun hu => cl26 hu p12 p13)
    let p15 := fun hu => cl238 p14 hu
    let p16 := fun hu => cl261 p9 hu
    let p17 := of_not_ne (fun hu => cl142 p15 hu p16)
    let p18 := fun hu => cl362 hu p17
    let p19 := fun hu => cl232 p14 hu
    let p20 := fun hu => cl328 a1 hu
    let p21 := fun hu => cl189 p5 hu
    let p22 := of_not_ne (fun hu => cl150 p20 hu p21)
    let p23 := fun hu => cl320 hu p22
    let p24 := of_not_ne (fun hu => cl66 p19 p23 hu)
    let p25 := fun hu => cl315 p24 hu
    let p26 := of_not_ne (fun hu => cl98 hu p18 p25)
    let p27 := fun hu => cl244 hu p26
    let p28 := fun hu => cl340 a0 hu
    let p29 := fun hu => cl395 hu p17
    let p30 := of_not_ne (fun hu => cl130 p28 p29 hu)
    let p31 := fun hu => cl249 hu p30
    let p32 := of_not_ne (fun hu => cl30 p27 hu p31)
    let p33 := fun hu => cl392 hu p22
    let p34 := fun hu => cl283 hu a0
    let p35 := fun hu => cl487 hu
    let p36 := of_not_ne (fun hu => cl50 p34 p35 hu)
    let p37 := fun hu => cl168 hu p36
    let p38 := fun hu => cl325 a1 hu
    let p39 := fun hu => cl517 hu p37 p38
    let p40 := of_not_ne (fun hu => cl126 hu p33 p39)
    let p41 := fun hu => cl388 p40 hu
    let p42 := fun hu => cl318 p24 hu
    let p43 := of_not_ne (fun hu => cl146 p41 hu p42)
    let p44 := fun hu => cl356 hu p43
    let p45 := fun hu => cl349 hu p26
    let p46 := of_not_ne (fun hu => cl519 p44 hu p45 p27 p41)
    cl242 p32 p46
  have cl536 : col 8 = 2 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl322 a1 hu
    let p1 := fun hu => cl258 a0 hu
    let p2 := of_not_ne (fun hu => cl94 p0 hu p1)
    let p3 := fun hu => cl236 hu p2
    let p4 := fun hu => cl524 hu a1
    let p5 := fun hu => cl530 hu a1
    let p6 := of_not_ne (fun hu => cl6 p4 p5 hu)
    let p7 := fun hu => cl183 p6 hu
    let p8 := of_not_ne (fun hu => cl26 hu p3 p7)
    let p9 := fun hu => cl238 p8 hu
    let p10 := fun hu => cl261 a0 hu
    let p11 := of_not_ne (fun hu => cl142 p9 hu p10)
    let p12 := fun hu => cl362 hu p11
    let p13 := fun hu => cl232 p8 hu
    let p14 := fun hu => cl328 a1 hu
    let p15 := fun hu => cl189 p6 hu
    let p16 := of_not_ne (fun hu => cl150 p14 hu p15)
    let p17 := fun hu => cl320 hu p16
    let p18 := of_not_ne (fun hu => cl66 p13 p17 hu)
    let p19 := fun hu => cl315 p18 hu
    let p20 := of_not_ne (fun hu => cl98 hu p12 p19)
    let p21 := fun hu => cl349 hu p20
    let p22 := fun hu => cl392 hu p16
    let p23 := fun hu => cl470 p6 a1 hu
    let p24 := fun hu => cl414 hu
    let p25 := of_not_ne (fun hu => cl114 p23 p24 hu)
    let p26 := fun hu => cl375 p25 hu
    let p27 := of_not_ne (fun hu => cl126 hu p22 p26)
    let p28 := fun hu => cl388 p27 hu
    let p29 := fun hu => cl318 p18 hu
    let p30 := of_not_ne (fun hu => cl146 p28 hu p29)
    let p31 := fun hu => cl356 hu p30
    let p32 := of_not_ne (fun hu => cl90 p21 p31 hu)
    let p33 := fun hu => cl354 p32 hu
    let p34 := of_not_ne (fun hu => cl506 hu p33 p31 p28)
    let p35 := fun hu => cl193 p34 hu
    let p36 := fun hu => cl412 hu
    let p37 := fun hu => cl487 hu
    let p38 := fun hu => cl535 hu a1
    let p39 := fun hu => cl534 p38 hu a1
    let p40 := of_not_ne (fun hu => cl50 hu p37 p39)
    let p41 := fun hu => cl286 p40 hu
    let p42 := fun hu => cl244 hu p20
    let p43 := of_not_ne (fun hu => cl519 p31 hu p21 p42 p28)
    let p44 := fun hu => cl263 p43 hu
    let p45 := of_not_ne (fun hu => cl118 p41 p44 hu)
    let p46 := fun hu => cl336 hu p45
    cl74 p35 p36 p46
  have cl537 : col 24 = 0 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl349 hu a0
    let p1 := fun hu => cl328 a1 hu
    let p2 := fun hu => cl524 hu a1
    let p3 := fun hu => cl530 hu a1
    let p4 := of_not_ne (fun hu => cl6 p2 p3 hu)
    let p5 := fun hu => cl189 p4 hu
    let p6 := of_not_ne (fun hu => cl150 p1 hu p5)
    let p7 := fun hu => cl392 hu p6
    let p8 := fun hu => cl470 p4 a1 hu
    let p9 := fun hu => cl414 hu
    let p10 := of_not_ne (fun hu => cl114 p8 p9 hu)
    let p11 := fun hu => cl375 p10 hu
    let p12 := of_not_ne (fun hu => cl126 hu p7 p11)
    let p13 := fun hu => cl388 p12 hu
    let p14 := fun hu => cl313 hu a0
    let p15 := fun hu => cl320 hu p6
    let p16 := of_not_ne (fun hu => cl66 p14 p15 hu)
    let p17 := fun hu => cl318 p16 hu
    let p18 := of_not_ne (fun hu => cl146 p13 hu p17)
    let p19 := fun hu => cl356 hu p18
    let p20 := of_not_ne (fun hu => cl90 p0 p19 hu)
    let p21 := fun hu => cl354 p20 hu
    let p22 := of_not_ne (fun hu => cl506 hu p21 p19 p13)
    let p23 := fun hu => cl412 hu
    let p24 := fun hu => cl208 hu a1
    let p25 := fun hu => cl180 p4 hu
    let p26 := of_not_ne (fun hu => cl14 p24 hu p25)
    let p27 := fun hu => cl206 p26 hu
    let p28 := fun hu => cl536 hu a1
    let p29 := of_not_ne (fun hu => cl34 hu p27 p28)
    let p30 := fun hu => cl487 hu
    let p31 := fun hu => cl535 hu a1
    let p32 := fun hu => cl534 p31 hu a1
    let p33 := of_not_ne (fun hu => cl50 hu p30 p32)
    let p34 := fun hu => cl286 p33 hu
    let p35 := fun hu => cl515 p34 p19 hu p13
    let p36 := of_not_ne (fun hu => cl533 p29 p35 p31 hu a1)
    let p37 := fun hu => cl336 hu p36
    let p38 := of_not_ne (fun hu => cl74 hu p23 p37)
    cl193 p22 p38
  have cl538 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl536 hu a0
    let p1 := fun hu => cl208 hu a0
    let p2 := fun hu => cl524 hu a0
    let p3 := fun hu => cl530 hu a0
    let p4 := of_not_ne (fun hu => cl6 p2 p3 hu)
    let p5 := fun hu => cl180 p4 hu
    let p6 := of_not_ne (fun hu => cl14 p1 hu p5)
    let p7 := fun hu => cl206 p6 hu
    let p8 := of_not_ne (fun hu => cl34 hu p7 p0)
    let p9 := fun hu => cl328 a0 hu
    let p10 := fun hu => cl189 p4 hu
    let p11 := of_not_ne (fun hu => cl150 p9 hu p10)
    let p12 := fun hu => cl392 hu p11
    let p13 := fun hu => cl470 p4 a0 hu
    let p14 := fun hu => cl414 hu
    let p15 := of_not_ne (fun hu => cl114 p13 p14 hu)
    let p16 := fun hu => cl375 p15 hu
    let p17 := of_not_ne (fun hu => cl126 hu p12 p16)
    let p18 := fun hu => cl388 p17 hu
    let p19 := fun hu => cl537 hu a0
    let p20 := of_not_ne (fun hu => cl508 p8 p18 p19 hu)
    let p21 := fun hu => cl395 hu p20
    let p22 := fun hu => cl535 hu a0
    let p23 := fun hu => cl531 hu p0 p21 p22 a0
    let p24 := fun hu => cl320 hu p11
    let p25 := of_not_ne (fun hu => cl66 p23 p24 hu)
    let p26 := fun hu => cl362 hu p20
    let p27 := of_not_ne (fun hu => cl98 p19 p26 hu)
    cl315 p25 p27
  have cl539 : col 36 = 1 → col 16 ≠ 2 → col 6 ≠ 1 → col 8 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl205 hu a3
    let p1 := fun hu => cl538 hu
    let p2 := fun hu => cl256 a3 hu
    let p3 := fun hu => cl317 hu a0
    let p4 := of_not_ne (fun hu => cl66 hu p3 a1)
    let p5 := fun hu => cl232 hu p4
    let p6 := of_not_ne (fun hu => cl26 p5 a2 hu)
    let p7 := fun hu => cl237 p6 hu
    let p8 := of_not_ne (fun hu => cl94 p2 hu p7)
    let p9 := fun hu => cl323 hu p8
    let p10 := of_not_ne (fun hu => cl70 p1 p9 hu)
    let p11 := fun hu => cl210 hu p10
    let p12 := of_not_ne (fun hu => cl14 p0 hu p11)
    let p13 := fun hu => cl179 hu p12
    let p14 := fun hu => cl183 hu p6
    let p15 := of_not_ne (fun hu => cl6 hu p13 p14)
    let p16 := fun hu => cl184 p15 hu
    let p17 := fun hu => cl278 hu p8
    let p18 := of_not_ne (fun hu => cl46 p16 p17 hu)
    let p19 := fun hu => cl389 hu a0
    let p20 := fun hu => cl398 a0 hu
    let p21 := fun hu => cl502 hu
    let p22 := of_not_ne (fun hu => cl162 hu p20 p21)
    let p23 := fun hu => cl376 hu p22
    let p24 := fun hu => cl414 hu
    let p25 := of_not_ne (fun hu => cl114 p23 p24 hu)
    let p26 := fun hu => cl375 p25 hu
    let p27 := of_not_ne (fun hu => cl126 hu p19 p26)
    let p28 := fun hu => cl385 p27 hu
    let p29 := fun hu => cl327 p10 hu
    let p30 := of_not_ne (fun hu => cl134 p28 hu p29)
    let p31 := fun hu => cl176 hu p30
    let p32 := fun hu => cl174 hu p25
    let p33 := of_not_ne (fun hu => cl2 hu p31 p32)
    let p34 := fun hu => cl253 a3 hu
    let p35 := of_not_ne (fun hu => cl528 p33 p34 hu)
    cl276 p18 p35
  have cl540 : col 16 = 0 → col 31 ≠ 2 → col 6 ≠ 1 → col 8 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl253 a3 hu
    let p1 := fun hu => cl205 hu a3
    let p2 := fun hu => cl538 hu
    let p3 := fun hu => cl256 a3 hu
    let p4 := fun hu => cl232 hu a0
    let p5 := of_not_ne (fun hu => cl26 p4 a2 hu)
    let p6 := fun hu => cl237 p5 hu
    let p7 := of_not_ne (fun hu => cl94 p3 hu p6)
    let p8 := fun hu => cl323 hu p7
    let p9 := of_not_ne (fun hu => cl70 p2 p8 hu)
    let p10 := fun hu => cl210 hu p9
    let p11 := of_not_ne (fun hu => cl14 p1 hu p10)
    let p12 := fun hu => cl179 hu p11
    let p13 := fun hu => cl183 hu p5
    let p14 := of_not_ne (fun hu => cl6 hu p12 p13)
    let p15 := fun hu => cl184 p14 hu
    let p16 := fun hu => cl278 hu p7
    let p17 := of_not_ne (fun hu => cl46 p15 p16 hu)
    let p18 := fun hu => cl276 p17 hu
    let p19 := fun hu => cl528 hu p0 p18
    let p20 := fun hu => cl319 a0 hu
    let p21 := fun hu => cl330 p9 hu
    let p22 := of_not_ne (fun hu => cl150 p20 hu p21)
    let p23 := fun hu => cl392 hu p22
    let p24 := of_not_ne (fun hu => cl126 hu p23 a1)
    let p25 := fun hu => cl385 p24 hu
    let p26 := fun hu => cl327 p9 hu
    let p27 := of_not_ne (fun hu => cl134 p25 hu p26)
    let p28 := fun hu => cl176 hu p27
    let p29 := fun hu => cl373 hu p24
    let p30 := fun hu => cl414 hu
    let p31 := of_not_ne (fun hu => cl114 p29 p30 hu)
    let p32 := fun hu => cl174 hu p31
    cl2 p19 p28 p32
  have cl541 : col 6 = 2 → col 37 ≠ 1 → col 8 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl538 hu
    let p1 := fun hu => cl256 a2 hu
    let p2 := fun hu => cl237 a0 hu
    let p3 := of_not_ne (fun hu => cl94 p1 hu p2)
    let p4 := fun hu => cl323 hu p3
    let p5 := of_not_ne (fun hu => cl70 p0 p4 hu)
    let p6 := fun hu => cl330 p5 hu
    let p7 := of_not_ne (fun hu => cl150 hu a1 p6)
    let p8 := fun hu => cl187 hu p7
    let p9 := fun hu => cl205 hu a2
    let p10 := fun hu => cl210 hu p5
    let p11 := of_not_ne (fun hu => cl14 p9 hu p10)
    let p12 := fun hu => cl179 hu p11
    let p13 := fun hu => cl183 hu a0
    cl6 p8 p12 p13
  have cl542 : col 23 = 1 → col 1 ≠ 0 → col 37 ≠ 1 → col 31 ≠ 2 → col 35 = 1 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl538 hu
    let p1 := fun hu => cl323 hu a0
    let p2 := of_not_ne (fun hu => cl70 p0 p1 hu)
    let p3 := fun hu => cl210 hu p2
    let p4 := of_not_ne (fun hu => cl14 a5 hu p3)
    let p5 := fun hu => cl179 hu p4
    let p6 := of_not_ne (fun hu => cl6 a1 p5 hu)
    let p7 := fun hu => cl278 hu a0
    let p8 := fun hu => cl330 p2 hu
    let p9 := of_not_ne (fun hu => cl150 hu a2 p8)
    let p10 := fun hu => cl391 hu p9
    let p11 := of_not_ne (fun hu => cl126 p10 hu a3)
    let p12 := fun hu => cl386 p11 hu
    cl491 p6 a4 p7 p0 p12
  have cl543 : col 36 ≠ 0 → col 24 ≠ 0 → col 8 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl508 a2 a0 a1 hu)
    let p1 := fun hu => cl538 hu
    let p2 := fun hu => cl239 hu p0
    let p3 := fun hu => cl362 hu p0
    let p4 := of_not_ne (fun hu => cl98 a1 p3 hu)
    let p5 := fun hu => cl315 hu p4
    let p6 := fun hu => cl539 hu p5 p2 a2
    let p7 := of_not_ne (fun hu => cl146 a0 p6 hu)
    let p8 := fun hu => cl390 hu p7
    let p9 := fun hu => cl540 hu p8 p2 a2
    let p10 := of_not_ne (fun hu => cl66 p9 hu p5)
    let p11 := fun hu => cl320 p10 hu
    let p12 := fun hu => cl541 hu p11 a2
    let p13 := of_not_ne (fun hu => cl26 hu p2 p12)
    let p14 := fun hu => cl181 hu p13
    let p15 := fun hu => cl205 hu a2
    let p16 := fun hu => cl256 a2 hu
    let p17 := fun hu => cl542 hu p14 p11 p8 p0 p15
    let p18 := of_not_ne (fun hu => cl94 p16 p17 hu)
    let p19 := fun hu => cl324 hu p18
    let p20 := of_not_ne (fun hu => cl70 p1 hu p19)
    let p21 := fun hu => cl209 hu p20
    let p22 := of_not_ne (fun hu => cl14 p15 p21 hu)
    let p23 := fun hu => cl180 hu p22
    let p24 := of_not_ne (fun hu => cl6 p14 hu p23)
    let p25 := fun hu => cl185 p24 hu
    let p26 := fun hu => cl253 a2 hu
    let p27 := fun hu => cl213 p22 hu
    let p28 := fun hu => cl528 hu p26 p27
    let p29 := of_not_ne (fun hu => cl450 p0 p1 p25 p2 p21 p23 hu p28)
    let p30 := fun hu => cl286 hu p29
    let p31 := fun hu => cl487 hu
    let p32 := fun hu => cl279 hu p18
    let p33 := fun hu => cl35 a2 hu
    let p34 := of_not_ne (fun hu => cl420 p20 hu p32 p33 p2 p23)
    let p35 := fun hu => cl170 hu p34
    let p36 := of_not_ne (fun hu => cl2 p28 p35 hu)
    let p37 := fun hu => cl168 p36 hu
    cl50 p30 p31 p37
  have cl544 : col 23 = 2 → col 6 ≠ 1 → col 8 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl538 hu
    let p1 := fun hu => cl324 hu a0
    let p2 := of_not_ne (fun hu => cl70 p0 hu p1)
    let p3 := fun hu => cl209 hu p2
    let p4 := fun hu => cl259 a2 hu
    let p5 := fun hu => cl253 a2 hu
    let p6 := fun hu => cl205 hu a2
    let p7 := of_not_ne (fun hu => cl14 p6 p3 hu)
    let p8 := fun hu => cl213 p7 hu
    let p9 := fun hu => cl528 hu p5 p8
    let p10 := fun hu => cl180 hu p7
    let p11 := of_not_ne (fun hu => cl454 p3 p4 p9 p0 a1 hu p10)
    let p12 := fun hu => cl286 hu p11
    let p13 := fun hu => cl487 hu
    let p14 := fun hu => cl279 hu a0
    let p15 := fun hu => cl35 a2 hu
    let p16 := of_not_ne (fun hu => cl420 p2 hu p14 p15 a1 p10)
    let p17 := fun hu => cl170 hu p16
    let p18 := of_not_ne (fun hu => cl2 p9 p17 hu)
    let p19 := fun hu => cl168 p18 hu
    cl50 p12 p13 p19
  have cl545 : col 6 = 0 → col 31 ≠ 0 → col 8 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl235 a0 hu
    let p1 := fun hu => cl27 a0 hu
    let p2 := fun hu => cl544 hu p1 a2
    let p3 := of_not_ne (fun hu => cl94 p0 hu p2)
    let p4 := fun hu => cl278 hu p3
    let p5 := fun hu => cl181 hu a0
    let p6 := fun hu => cl205 hu a2
    let p7 := fun hu => cl538 hu
    let p8 := fun hu => cl323 hu p3
    let p9 := of_not_ne (fun hu => cl70 p7 p8 hu)
    let p10 := fun hu => cl210 hu p9
    let p11 := of_not_ne (fun hu => cl14 p6 hu p10)
    let p12 := fun hu => cl179 hu p11
    let p13 := of_not_ne (fun hu => cl6 p5 p12 hu)
    let p14 := fun hu => cl186 p13 hu
    let p15 := of_not_ne (fun hu => cl46 hu p4 p14)
    let p16 := fun hu => cl280 p15 hu
    let p17 := fun hu => cl327 p9 hu
    let p18 := of_not_ne (fun hu => cl134 p16 hu p17)
    let p19 := fun hu => cl386 hu p18
    let p20 := fun hu => cl36 a2 hu
    let p21 := of_not_ne (fun hu => cl463 p3 p16 p20 p14 p10 p7 hu)
    let p22 := fun hu => cl4 p21 hu
    let p23 := fun hu => cl517 hu p22 p16
    cl126 a1 p19 p23
  have cl546 : col 6 = 2 → col 16 ≠ 0 → col 8 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl234 a0 hu
    let p1 := of_not_ne (fun hu => cl66 a1 hu p0)
    let p2 := of_not_ne (fun hu => cl541 a0 hu a2)
    cl320 p1 p2
  have cl547 : col 36 = 0 → col 8 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl316 hu a0
    let p1 := fun hu => cl388 hu a0
    let p2 := fun hu => cl545 hu p1 a1
    let p3 := fun hu => cl546 hu p0 a1
    let p4 := of_not_ne (fun hu => cl26 p2 hu p3)
    let p5 := fun hu => cl233 p4 hu
    let p6 := of_not_ne (fun hu => cl66 p0 p5 hu)
    let p7 := fun hu => cl236 p4 hu
    let p8 := fun hu => cl538 hu
    let p9 := fun hu => cl182 hu p4
    let p10 := of_not_ne (fun hu => cl431 a1 p7 p8 p9 hu)
    cl321 p6 p10
  have cl548 : col 6 = 1 → col 8 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl547 hu a1
    let p1 := fun hu => cl239 a0 hu
    let p2 := of_not_ne (fun hu => cl508 a1 p0 hu p1)
    let p3 := fun hu => cl313 hu p2
    let p4 := fun hu => cl233 a0 hu
    let p5 := fun hu => cl236 a0 hu
    let p6 := fun hu => cl538 hu
    let p7 := fun hu => cl182 hu a0
    let p8 := of_not_ne (fun hu => cl431 a1 p5 p6 p7 hu)
    let p9 := fun hu => cl321 hu p8
    cl66 p3 p4 p9
  have cl549 : col 8 = 0 → False := fun a0 =>
    let p0 := fun hu => cl547 hu a0
    let p1 := of_not_ne (fun hu => cl543 p0 hu a0)
    let p2 := fun hu => cl313 hu p1
    let p3 := fun hu => cl548 hu a0
    let p4 := fun hu => cl546 hu p2 a0
    let p5 := of_not_ne (fun hu => cl26 hu p3 p4)
    let p6 := of_not_ne (fun hu => cl545 p5 hu a0)
    let p7 := fun hu => cl391 p6 hu
    let p8 := fun hu => cl538 hu
    let p9 := fun hu => cl256 a0 hu
    let p10 := fun hu => cl544 hu p3 a0
    let p11 := of_not_ne (fun hu => cl94 p9 hu p10)
    let p12 := fun hu => cl323 hu p11
    let p13 := of_not_ne (fun hu => cl70 p8 p12 hu)
    let p14 := fun hu => cl330 p13 hu
    let p15 := of_not_ne (fun hu => cl150 p7 hu p14)
    let p16 := fun hu => cl320 hu p15
    let p17 := of_not_ne (fun hu => cl66 p2 p16 hu)
    let p18 := fun hu => cl318 p17 hu
    let p19 := of_not_ne (fun hu => cl146 p0 hu p18)
    let p20 := fun hu => cl356 hu p19
    let p21 := fun hu => cl349 hu p1
    let p22 := fun hu => cl244 hu p1
    let p23 := of_not_ne (fun hu => cl519 p20 hu p21 p22 p0)
    let p24 := fun hu => cl263 p23 hu
    let p25 := fun hu => cl385 p6 hu
    let p26 := fun hu => cl327 p13 hu
    let p27 := of_not_ne (fun hu => cl134 p25 hu p26)
    let p28 := fun hu => cl205 hu a0
    let p29 := fun hu => cl210 hu p13
    let p30 := of_not_ne (fun hu => cl14 p28 hu p29)
    let p31 := fun hu => cl212 p30 hu
    let p32 := fun hu => cl181 hu p5
    let p33 := fun hu => cl179 hu p30
    let p34 := of_not_ne (fun hu => cl6 p32 p33 hu)
    let p35 := fun hu => cl186 p34 hu
    let p36 := of_not_ne (fun hu => cl430 p27 p31 p35 hu)
    let p37 := fun hu => cl166 p36 hu
    let p38 := fun hu => cl487 hu
    let p39 := of_not_ne (fun hu => cl50 p37 p38 hu)
    let p40 := fun hu => cl288 p39 hu
    let p41 := of_not_ne (fun hu => cl118 hu p24 p40)
    let p42 := fun hu => cl379 p41 hu
    let p43 := fun hu => cl253 a0 hu
    let p44 := of_not_ne (fun hu => cl528 p36 p43 hu)
    let p45 := fun hu => cl339 hu p44
    let p46 := of_not_ne (fun hu => cl78 p43 hu p45)
    let p47 := fun hu => cl341 p46 hu
    let p48 := fun hu => cl242 hu p23
    let p49 := of_not_ne (fun hu => cl30 p22 p48 hu)
    let p50 := fun hu => cl249 p49 hu
    cl130 p42 p47 p50
  have cl550 : col 36 ≠ 0 → col 22 ≠ 0 → col 7 ≠ 0 → col 32 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl146 a0 hu a4)
    let p1 := fun hu => cl356 hu p0
    let p2 := of_not_ne (fun hu => cl519 p1 hu a1 a2 a0)
    let p3 := fun hu => cl242 hu p2
    let p4 := of_not_ne (fun hu => cl30 a2 p3 hu)
    let p5 := fun hu => cl249 p4 hu
    let p6 := of_not_ne (fun hu => cl130 hu a3 p5)
    let p7 := fun hu => cl379 hu p6
    let p8 := fun hu => cl263 p2 hu
    let p9 := of_not_ne (fun hu => cl90 a1 p1 hu)
    let p10 := fun hu => cl354 p9 hu
    let p11 := of_not_ne (fun hu => cl506 hu p10 p1 a0)
    let p12 := fun hu => cl193 p11 hu
    let p13 := fun hu => cl412 hu
    let p14 := of_not_ne (fun hu => cl74 p12 p13 hu)
    let p15 := fun hu => cl336 p14 hu
    cl118 p7 p8 p15
  have cl551 : col 1 = 2 → col 31 ≠ 0 → col 35 = 1 → col 19 ≠ 2 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl487 hu
    let p1 := fun hu => cl538 hu
    let p2 := of_not_ne (fun hu => cl491 a0 a2 a4 p1 hu)
    let p3 := fun hu => cl386 hu p2
    let p4 := of_not_ne (fun hu => cl126 a1 p3 hu)
    let p5 := fun hu => cl186 a0 hu
    let p6 := of_not_ne (fun hu => cl46 hu a4 p5)
    let p7 := fun hu => cl280 p6 hu
    let p8 := of_not_ne (fun hu => cl517 p4 hu p7)
    let p9 := fun hu => cl168 p8 hu
    let p10 := of_not_ne (fun hu => cl50 hu p0 p9)
    let p11 := fun hu => cl4 hu p8
    let p12 := of_not_ne (fun hu => cl430 p2 hu p5 p11)
    let p13 := fun hu => cl395 hu a2
    let p14 := of_not_ne (fun hu => cl447 p12 a3 p13 hu p11)
    cl286 p10 p14
  have cl552 : col 33 ≠ 0 → col 0 ≠ 2 → col 31 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl134 a0 hu a3)
    let p1 := fun hu => cl386 hu p0
    let p2 := fun hu => cl517 hu a1 a0
    cl126 a2 p1 p2
  have cl553 : col 0 ≠ 2 → col 20 ≠ 0 → col 31 ≠ 0 → col 33 ≠ 2 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl552 hu a0 a2 a3)
    let p1 := fun hu => cl175 hu p0
    let p2 := of_not_ne (fun hu => cl2 p1 hu a0)
    let p3 := fun hu => cl170 p2 hu
    let p4 := fun hu => cl280 hu p0
    let p5 := of_not_ne (fun hu => cl46 p4 a4 hu)
    let p6 := fun hu => cl276 p5 hu
    cl82 a1 p3 p6
  have cl554 : col 23 = 1 → col 16 = 2 → col 6 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl487 hu
    let p1 := fun hu => cl181 hu a2
    let p2 := fun hu => cl238 a2 hu
    let p3 := fun hu => cl549 hu
    let p4 := fun hu => cl257 hu a0
    let p5 := of_not_ne (fun hu => cl34 p3 p4 hu)
    let p6 := fun hu => cl261 p5 hu
    let p7 := of_not_ne (fun hu => cl142 p2 hu p6)
    let p8 := fun hu => cl362 hu p7
    let p9 := fun hu => cl315 a1 hu
    let p10 := of_not_ne (fun hu => cl98 hu p8 p9)
    let p11 := fun hu => cl349 hu p10
    let p12 := fun hu => cl244 hu p10
    let p13 := fun hu => cl395 hu p7
    let p14 := fun hu => cl318 a1 hu
    let p15 := of_not_ne (fun hu => cl550 hu p11 p12 p13 p14)
    let p16 := fun hu => cl388 hu p15
    let p17 := fun hu => cl255 p5 hu
    let p18 := fun hu => cl278 hu a0
    let p19 := fun hu => cl551 hu p16 p7 p17 p18
    let p20 := of_not_ne (fun hu => cl6 p1 hu p19)
    let p21 := fun hu => cl179 p20 hu
    let p22 := fun hu => cl207 hu p5
    let p23 := of_not_ne (fun hu => cl14 hu p21 p22)
    let p24 := fun hu => cl211 p23 hu
    let p25 := fun hu => cl538 hu
    let p26 := fun hu => cl323 hu a0
    let p27 := of_not_ne (fun hu => cl70 p25 p26 hu)
    let p28 := fun hu => cl327 p27 hu
    let p29 := of_not_ne (fun hu => cl553 hu p24 p16 p28 p18)
    let p30 := fun hu => cl168 p29 hu
    let p31 := of_not_ne (fun hu => cl50 hu p0 p30)
    let p32 := fun hu => cl27 a2 hu
    let p33 := fun hu => cl4 hu p29
    let p34 := of_not_ne (fun hu => cl450 p7 p25 p18 p32 p21 p19 hu p33)
    cl286 p31 p34
  have cl555 : col 0 = 2 → col 16 = 2 → col 6 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl238 a2 hu
    let p1 := fun hu => cl549 hu
    let p2 := fun hu => cl554 hu a1 a2
    let p3 := fun hu => cl28 a2 hu
    let p4 := fun hu => cl425 hu p1 p2 p3
    let p5 := of_not_ne (fun hu => cl142 p0 p4 hu)
    let p6 := fun hu => cl235 a2 hu
    let p7 := fun hu => cl321 a1 hu
    let p8 := of_not_ne (fun hu => cl94 p6 p2 hu)
    let p9 := fun hu => cl279 hu p8
    let p10 := fun hu => cl27 a2 hu
    let p11 := fun hu => cl538 hu
    let p12 := fun hu => cl324 hu p8
    let p13 := of_not_ne (fun hu => cl70 p11 hu p12)
    let p14 := fun hu => cl326 p13 hu
    let p15 := fun hu => cl487 hu
    let p16 := fun hu => cl168 a0 hu
    let p17 := of_not_ne (fun hu => cl50 hu p15 p16)
    let p18 := fun hu => cl286 p17 hu
    let p19 := fun hu => cl4 hu a0
    let p20 := of_not_ne (fun hu => cl416 p5 p10 p14 p12 hu p18 p19)
    let p21 := fun hu => cl180 p20 hu
    let p22 := fun hu => cl9 hu p20
    cl467 p5 p6 p7 p9 p21 p22 p11 p18 p19
  have cl556 : col 12 = 0 → col 16 = 2 → col 6 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl238 a2 hu
    let p1 := fun hu => cl549 hu
    let p2 := fun hu => cl554 hu a1 a2
    let p3 := fun hu => cl28 a2 hu
    let p4 := fun hu => cl425 hu p1 p2 p3
    let p5 := of_not_ne (fun hu => cl142 p0 p4 hu)
    let p6 := fun hu => cl538 hu
    let p7 := fun hu => cl166 hu a0
    let p8 := fun hu => cl555 hu a1 a2
    let p9 := of_not_ne (fun hu => cl2 p7 hu p8)
    let p10 := fun hu => cl170 p9 hu
    let p11 := fun hu => cl321 a1 hu
    let p12 := fun hu => cl286 a0 hu
    let p13 := of_not_ne (fun hu => cl433 p5 p1 p6 p10 hu p11 p12 p7)
    let p14 := fun hu => cl27 a2 hu
    let p15 := fun hu => cl176 p9 hu
    let p16 := fun hu => cl235 a2 hu
    let p17 := of_not_ne (fun hu => cl94 p16 p2 hu)
    let p18 := fun hu => cl324 hu p17
    let p19 := of_not_ne (fun hu => cl416 p5 p14 p15 p18 hu p12 p7)
    cl9 p13 p19
  have cl557 : col 7 = 2 → col 36 = 0 → col 29 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl355 hu a1
    let p1 := fun hu => cl262 hu a2
    let p2 := fun hu => cl243 a0 hu
    let p3 := of_not_ne (fun hu => cl38 p1 hu p2)
    let p4 := fun hu => cl191 hu p3
    let p5 := fun hu => cl334 hu a2
    let p6 := fun hu => cl412 hu
    let p7 := of_not_ne (fun hu => cl74 p5 p6 hu)
    let p8 := fun hu => cl195 hu p7
    let p9 := of_not_ne (fun hu => cl10 hu p4 p8)
    let p10 := fun hu => cl199 p9 hu
    let p11 := fun hu => cl252 a0 hu
    let p12 := of_not_ne (fun hu => cl138 p10 hu p11)
    let p13 := fun hu => cl353 hu p12
    let p14 := fun hu => cl202 p9 hu
    let p15 := fun hu => cl397 a1 hu
    let p16 := fun hu => cl502 hu
    let p17 := of_not_ne (fun hu => cl162 p15 hu p16)
    let p18 := fun hu => cl401 hu p17
    let p19 := of_not_ne (fun hu => cl158 p14 p18 hu)
    let p20 := fun hu => cl360 hu p19
    cl90 p0 p13 p20
  have cl558 : col 36 = 0 → col 29 = 0 → col 7 ≠ 1 → col 24 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl397 a0 hu
    let p1 := fun hu => cl502 hu
    let p2 := of_not_ne (fun hu => cl162 p0 hu p1)
    let p3 := fun hu => cl401 hu p2
    let p4 := fun hu => cl355 hu a0
    let p5 := fun hu => cl557 hu a0 a1
    let p6 := of_not_ne (fun hu => cl30 hu a2 p5)
    let p7 := fun hu => cl244 p6 hu
    let p8 := of_not_ne (fun hu => cl98 p7 hu a3)
    let p9 := fun hu => cl350 hu p8
    let p10 := of_not_ne (fun hu => cl90 p4 p9 hu)
    let p11 := fun hu => cl360 p10 hu
    let p12 := of_not_ne (fun hu => cl158 hu p3 p11)
    let p13 := fun hu => cl202 hu p12
    let p14 := fun hu => cl250 p6 hu
    let p15 := fun hu => cl354 p10 hu
    let p16 := of_not_ne (fun hu => cl138 p14 hu p15)
    let p17 := fun hu => cl200 hu p16
    let p18 := fun hu => cl334 hu a1
    let p19 := fun hu => cl412 hu
    let p20 := of_not_ne (fun hu => cl74 p18 p19 hu)
    let p21 := fun hu => cl195 hu p20
    cl10 p13 p17 p21
  have cl559 : col 16 = 2 → col 6 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl549 hu
    let p1 := fun hu => cl235 a1 hu
    let p2 := fun hu => cl554 hu a0 a1
    let p3 := of_not_ne (fun hu => cl94 p1 p2 hu)
    let p4 := fun hu => cl258 hu p3
    let p5 := of_not_ne (fun hu => cl34 p0 hu p4)
    let p6 := fun hu => cl254 p5 hu
    let p7 := fun hu => cl556 hu a0 a1
    let p8 := fun hu => cl487 hu
    let p9 := of_not_ne (fun hu => cl50 p7 p8 hu)
    let p10 := fun hu => cl285 p9 hu
    let p11 := of_not_ne (fun hu => cl78 hu p6 p10)
    let p12 := fun hu => cl340 p11 hu
    let p13 := fun hu => cl238 a1 hu
    let p14 := fun hu => cl28 a1 hu
    let p15 := fun hu => cl425 hu p0 p2 p14
    let p16 := of_not_ne (fun hu => cl142 p13 p15 hu)
    let p17 := fun hu => cl396 hu p16
    let p18 := of_not_ne (fun hu => cl130 p12 hu p17)
    let p19 := of_not_ne (fun hu => cl424 p18 p10 p8 hu)
    let p20 := fun hu => cl248 hu p18
    let p21 := fun hu => cl315 a0 hu
    let p22 := fun hu => cl558 hu p19 p20 p21
    let p23 := fun hu => cl318 a0 hu
    let p24 := of_not_ne (fun hu => cl146 p22 hu p23)
    let p25 := fun hu => cl398 p24 hu
    let p26 := fun hu => cl502 hu
    let p27 := of_not_ne (fun hu => cl162 hu p25 p26)
    let p28 := fun hu => cl376 hu p27
    let p29 := fun hu => cl414 hu
    let p30 := fun hu => cl538 hu
    let p31 := fun hu => cl324 hu p3
    let p32 := of_not_ne (fun hu => cl70 p30 hu p31)
    let p33 := fun hu => cl329 p32 hu
    let p34 := fun hu => cl321 a0 hu
    let p35 := of_not_ne (fun hu => cl150 hu p33 p34)
    let p36 := fun hu => cl391 hu p35
    let p37 := fun hu => cl389 hu p24
    let p38 := of_not_ne (fun hu => cl126 p36 p37 hu)
    let p39 := fun hu => cl375 hu p38
    cl114 p28 p29 p39
  have cl560 : col 32 = 1 → col 22 ≠ 2 → col 29 = 0 → col 6 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl232 a3 hu
    let p1 := fun hu => cl559 hu a3
    let p2 := of_not_ne (fun hu => cl66 p0 hu p1)
    let p3 := fun hu => cl314 p2 hu
    let p4 := fun hu => cl238 a3 hu
    let p5 := fun hu => cl395 a0 hu
    let p6 := of_not_ne (fun hu => cl142 p4 p5 hu)
    let p7 := fun hu => cl363 hu p6
    let p8 := of_not_ne (fun hu => cl98 hu p3 p7)
    let p9 := fun hu => cl349 hu p8
    let p10 := of_not_ne (fun hu => cl90 p9 hu a1)
    let p11 := fun hu => cl353 p10 hu
    let p12 := fun hu => cl244 hu p8
    let p13 := fun hu => cl248 hu a0
    let p14 := of_not_ne (fun hu => cl30 p12 p13 hu)
    let p15 := fun hu => cl252 p14 hu
    let p16 := of_not_ne (fun hu => cl138 hu p11 p15)
    let p17 := fun hu => cl199 hu p16
    let p18 := fun hu => cl262 hu a2
    let p19 := fun hu => cl243 p14 hu
    let p20 := of_not_ne (fun hu => cl38 p18 hu p19)
    let p21 := fun hu => cl191 hu p20
    let p22 := fun hu => cl334 hu a2
    let p23 := fun hu => cl412 hu
    let p24 := of_not_ne (fun hu => cl74 p22 p23 hu)
    let p25 := fun hu => cl195 hu p24
    cl10 p17 p21 p25
  have cl561 : col 36 = 2 → col 29 = 0 → col 6 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl286 hu a1
    let p1 := fun hu => cl487 hu
    let p2 := of_not_ne (fun hu => cl50 p0 p1 hu)
    let p3 := fun hu => cl168 hu p2
    let p4 := fun hu => cl238 a2 hu
    let p5 := fun hu => cl379 a1 hu
    let p6 := fun hu => cl357 hu a0
    let p7 := fun hu => cl560 hu p6 a1 a2
    let p8 := of_not_ne (fun hu => cl130 p5 p7 hu)
    let p9 := fun hu => cl396 p8 hu
    let p10 := of_not_ne (fun hu => cl142 p4 hu p9)
    let p11 := fun hu => cl549 hu
    let p12 := fun hu => cl28 a2 hu
    let p13 := of_not_ne (fun hu => cl425 p10 p11 hu p12)
    let p14 := fun hu => cl181 hu a2
    let p15 := fun hu => cl232 a2 hu
    let p16 := fun hu => cl318 hu a0
    let p17 := of_not_ne (fun hu => cl66 p15 hu p16)
    let p18 := fun hu => cl320 p17 hu
    let p19 := fun hu => cl390 hu a0
    let p20 := of_not_ne (fun hu => cl542 p13 p14 p18 p19 p10 hu)
    let p21 := fun hu => cl211 p20 hu
    let p22 := fun hu => cl538 hu
    let p23 := fun hu => cl323 hu p13
    let p24 := of_not_ne (fun hu => cl70 p22 p23 hu)
    let p25 := fun hu => cl327 p24 hu
    let p26 := fun hu => cl278 hu p13
    let p27 := of_not_ne (fun hu => cl553 p3 p21 hu p25 p26)
    let p28 := fun hu => cl330 p24 hu
    let p29 := of_not_ne (fun hu => cl150 hu p18 p28)
    cl391 p27 p29
  have cl562 : col 35 = 1 → col 29 = 0 → col 6 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl181 hu a2
    let p1 := fun hu => cl232 a2 hu
    let p2 := fun hu => cl559 hu a2
    let p3 := of_not_ne (fun hu => cl66 p1 hu p2)
    let p4 := fun hu => cl317 p3 hu
    let p5 := fun hu => cl561 hu a1 a2
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl388 hu p6
    let p8 := fun hu => cl549 hu
    let p9 := fun hu => cl260 hu a0
    let p10 := of_not_ne (fun hu => cl34 p8 p9 hu)
    let p11 := fun hu => cl255 p10 hu
    let p12 := fun hu => cl28 a2 hu
    let p13 := of_not_ne (fun hu => cl425 a0 p8 hu p12)
    let p14 := fun hu => cl278 hu p13
    let p15 := fun hu => cl551 hu p7 a0 p11 p14
    let p16 := of_not_ne (fun hu => cl6 p0 hu p15)
    let p17 := fun hu => cl179 p16 hu
    let p18 := fun hu => cl207 hu p10
    let p19 := of_not_ne (fun hu => cl14 hu p17 p18)
    let p20 := fun hu => cl286 hu a1
    let p21 := fun hu => cl487 hu
    let p22 := of_not_ne (fun hu => cl50 p20 p21 hu)
    let p23 := fun hu => cl168 hu p22
    let p24 := fun hu => cl538 hu
    let p25 := fun hu => cl323 hu p13
    let p26 := of_not_ne (fun hu => cl70 p24 p25 hu)
    let p27 := fun hu => cl327 p26 hu
    let p28 := of_not_ne (fun hu => cl553 p23 hu p7 p27 p14)
    cl211 p19 p28
  have cl563 : col 29 = 0 → col 6 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl232 a1 hu
    let p1 := fun hu => cl559 hu a1
    let p2 := of_not_ne (fun hu => cl66 p0 hu p1)
    let p3 := fun hu => cl317 p2 hu
    let p4 := fun hu => cl561 hu a0 a1
    let p5 := of_not_ne (fun hu => cl146 hu p3 p4)
    let p6 := fun hu => cl379 a0 hu
    let p7 := fun hu => cl238 a1 hu
    let p8 := fun hu => cl562 hu a0 a1
    let p9 := of_not_ne (fun hu => cl142 p7 p8 hu)
    let p10 := fun hu => cl396 hu p9
    let p11 := of_not_ne (fun hu => cl130 p6 hu p10)
    let p12 := fun hu => cl248 hu p11
    let p13 := fun hu => cl363 hu p9
    cl558 p5 a0 p12 p13
  have cl564 : col 0 ≠ 0 → col 35 = 2 → col 6 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl235 a2 hu
    let p1 := fun hu => cl549 hu
    let p2 := fun hu => cl261 hu a1
    let p3 := of_not_ne (fun hu => cl34 p1 hu p2)
    let p4 := fun hu => cl206 hu p3
    let p5 := fun hu => cl144 hu a1
    let p6 := fun hu => cl538 hu
    let p7 := fun hu => cl27 a2 hu
    let p8 := fun hu => cl563 hu a2
    let p9 := of_not_ne (fun hu => cl454 p4 p5 a0 p6 p7 p8 hu)
    let p10 := fun hu => cl189 p9 hu
    let p11 := fun hu => cl186 p9 hu
    let p12 := fun hu => cl180 p9 hu
    let p13 := fun hu => cl9 hu p9
    cl467 a1 p0 p10 p11 p12 p13 p6 p8 a0
  have cl565 : col 35 = 2 → col 6 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl549 hu
    let p1 := fun hu => cl261 hu a0
    let p2 := of_not_ne (fun hu => cl34 p0 hu p1)
    let p3 := fun hu => cl254 p2 hu
    let p4 := of_not_ne (fun hu => cl564 hu a0 a1)
    let p5 := fun hu => cl166 p4 hu
    let p6 := fun hu => cl487 hu
    let p7 := of_not_ne (fun hu => cl50 p5 p6 hu)
    let p8 := fun hu => cl285 p7 hu
    let p9 := of_not_ne (fun hu => cl78 hu p3 p8)
    let p10 := fun hu => cl563 hu a1
    let p11 := fun hu => cl424 hu p8 p6 p10
    let p12 := fun hu => cl396 hu a0
    let p13 := of_not_ne (fun hu => cl130 hu p11 p12)
    cl340 p9 p13
  have cl566 : col 6 = 0 → False := fun a0 =>
    let p0 := fun hu => cl238 a0 hu
    let p1 := fun hu => cl565 hu a0
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl538 hu
    let p4 := fun hu => cl549 hu
    let p5 := fun hu => cl28 a0 hu
    let p6 := of_not_ne (fun hu => cl425 p2 p4 hu p5)
    let p7 := fun hu => cl278 hu p6
    let p8 := fun hu => cl27 a0 hu
    let p9 := fun hu => cl181 hu a0
    let p10 := fun hu => cl232 a0 hu
    let p11 := fun hu => cl559 hu a0
    let p12 := of_not_ne (fun hu => cl66 p10 hu p11)
    let p13 := fun hu => cl320 p12 hu
    let p14 := fun hu => cl323 hu p6
    let p15 := of_not_ne (fun hu => cl70 p3 p14 hu)
    let p16 := fun hu => cl330 p15 hu
    let p17 := of_not_ne (fun hu => cl150 hu p13 p16)
    let p18 := fun hu => cl391 hu p17
    let p19 := fun hu => cl260 hu p2
    let p20 := of_not_ne (fun hu => cl34 p4 p19 hu)
    let p21 := fun hu => cl255 p20 hu
    let p22 := fun hu => cl551 hu p18 p2 p21 p7
    let p23 := of_not_ne (fun hu => cl6 p9 hu p22)
    let p24 := fun hu => cl179 p23 hu
    let p25 := fun hu => cl563 hu a0
    let p26 := of_not_ne (fun hu => cl450 p2 p3 p7 p8 p24 p22 p25 hu)
    let p27 := fun hu => cl175 p26 hu
    let p28 := fun hu => cl4 p26 hu
    let p29 := fun hu => cl327 p15 hu
    cl552 p27 p28 p18 p29
  have cl567 : col 33 = 2 → col 11 ≠ 1 → col 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl282 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a1 p0)
    let p2 := fun hu => cl277 p1 hu
    let p3 := fun hu => cl538 hu
    let p4 := fun hu => cl327 hu a0
    let p5 := of_not_ne (fun hu => cl70 p3 hu p4)
    let p6 := fun hu => cl323 p5 hu
    cl94 p2 p6 a2
  have cl568 : col 1 = 1 → col 23 ≠ 2 → col 33 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl185 a0 hu
    let p1 := fun hu => cl567 hu p0 a1
    let p2 := of_not_ne (fun hu => cl552 a2 a3 hu p1)
    let p3 := fun hu => cl391 p2 hu
    let p4 := fun hu => cl188 a0 hu
    let p5 := fun hu => cl530 a0 hu
    let p6 := of_not_ne (fun hu => cl134 a2 hu p1)
    let p7 := fun hu => cl326 hu p6
    let p8 := of_not_ne (fun hu => cl70 p5 p7 hu)
    let p9 := fun hu => cl330 p8 hu
    cl150 p3 p4 p9
  have cl569 : col 6 ≠ 1 → col 1 ≠ 1 → col 3 ≠ 2 → col 8 ≠ 1 → col 33 ≠ 0 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl566 hu
    let p1 := of_not_ne (fun hu => cl26 p0 a0 hu)
    let p2 := fun hu => cl183 hu p1
    let p3 := of_not_ne (fun hu => cl6 hu a1 p2)
    let p4 := fun hu => cl184 p3 hu
    let p5 := fun hu => cl538 hu
    let p6 := fun hu => cl418 p3 hu a3 a0
    let p7 := of_not_ne (fun hu => cl70 p5 p6 hu)
    let p8 := fun hu => cl327 p7 hu
    let p9 := of_not_ne (fun hu => cl134 a4 hu p8)
    let p10 := fun hu => cl281 hu p9
    let p11 := fun hu => cl178 p3 hu
    let p12 := of_not_ne (fun hu => cl14 p11 hu a2)
    let p13 := fun hu => cl212 p12 hu
    let p14 := of_not_ne (fun hu => cl82 a5 p13 hu)
    let p15 := fun hu => cl276 hu p14
    cl46 p4 p10 p15
  have cl570 : col 11 = 2 → col 1 ≠ 1 → col 3 ≠ 2 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl186 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu a1 p0)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl276 a0 hu
    let p4 := of_not_ne (fun hu => cl82 a3 hu p3)
    let p5 := fun hu => cl212 hu p4
    cl14 p2 p5 a2
  have cl571 : col 8 = 2 → col 33 ≠ 0 → col 7 ≠ 2 → col 0 ≠ 2 → col 32 ≠ 1 → col 20 ≠ 0 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl536 a0 hu
    let p1 := fun hu => cl258 a0 hu
    let p2 := fun hu => cl568 hu p1 a1 a3
    let p3 := fun hu => cl207 hu a0
    let p4 := fun hu => cl37 hu a0
    let p5 := of_not_ne (fun hu => cl569 hu p2 p3 p4 a1 a5)
    let p6 := fun hu => cl236 p5 hu
    let p7 := of_not_ne (fun hu => cl94 hu p6 p1)
    let p8 := fun hu => cl277 hu p7
    let p9 := fun hu => cl570 hu p2 p3 a5
    let p10 := of_not_ne (fun hu => cl46 p8 hu p9)
    let p11 := fun hu => cl281 p10 hu
    let p12 := of_not_ne (fun hu => cl134 a1 p11 hu)
    let p13 := fun hu => cl327 hu p12
    let p14 := of_not_ne (fun hu => cl70 p0 hu p13)
    let p15 := fun hu => cl329 p14 hu
    let p16 := fun hu => cl209 hu p14
    let p17 := of_not_ne (fun hu => cl14 hu p16 p3)
    let p18 := fun hu => cl178 hu p17
    let p19 := of_not_ne (fun hu => cl6 p18 p2 hu)
    let p20 := fun hu => cl189 p19 hu
    let p21 := of_not_ne (fun hu => cl150 hu p15 p20)
    let p22 := fun hu => cl391 hu p21
    let p23 := fun hu => cl517 hu a3 a1
    let p24 := of_not_ne (fun hu => cl126 p22 hu p23)
    let p25 := fun hu => cl389 p24 hu
    let p26 := fun hu => cl319 hu p21
    let p27 := fun hu => cl233 p5 hu
    let p28 := of_not_ne (fun hu => cl66 p26 p27 hu)
    let p29 := fun hu => cl318 p28 hu
    let p30 := of_not_ne (fun hu => cl146 hu p25 p29)
    let p31 := fun hu => cl397 p30 hu
    let p32 := fun hu => cl502 hu
    let p33 := of_not_ne (fun hu => cl162 p31 hu p32)
    let p34 := fun hu => cl401 hu p33
    let p35 := fun hu => cl355 hu p30
    let p36 := fun hu => cl239 p5 hu
    let p37 := of_not_ne (fun hu => cl142 hu p36 a6)
    let p38 := fun hu => cl361 hu p37
    let p39 := fun hu => cl315 p28 hu
    let p40 := of_not_ne (fun hu => cl98 p38 hu p39)
    let p41 := fun hu => cl350 hu p40
    let p42 := of_not_ne (fun hu => cl90 p35 p41 hu)
    let p43 := fun hu => cl360 p42 hu
    let p44 := of_not_ne (fun hu => cl158 hu p34 p43)
    let p45 := fun hu => cl202 hu p44
    let p46 := fun hu => cl245 hu p40
    let p47 := of_not_ne (fun hu => cl30 hu p46 a2)
    let p48 := fun hu => cl250 p47 hu
    let p49 := fun hu => cl354 p42 hu
    let p50 := of_not_ne (fun hu => cl138 p48 hu p49)
    let p51 := fun hu => cl200 hu p50
    let p52 := fun hu => cl426 p37 a4 p39 hu
    cl10 p45 p51 p52
  have cl572 : col 11 = 1 → col 1 ≠ 1 → col 35 = 0 → col 3 ≠ 1 → col 31 ≠ 2 → col 33 ≠ 0 → col 7 ≠ 2 → col 32 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl259 hu a2
    let p1 := fun hu => cl513 a0 a8 p0 hu
    let p2 := fun hu => cl281 a0 hu
    let p3 := of_not_ne (fun hu => cl134 a5 p2 hu)
    let p4 := fun hu => cl327 hu p3
    let p5 := of_not_ne (fun hu => cl70 p1 hu p4)
    let p6 := fun hu => cl329 p5 hu
    let p7 := fun hu => cl275 a0 hu
    let p8 := of_not_ne (fun hu => cl82 a8 p7 hu)
    let p9 := fun hu => cl213 hu p8
    let p10 := of_not_ne (fun hu => cl14 hu a3 p9)
    let p11 := fun hu => cl178 hu p10
    let p12 := of_not_ne (fun hu => cl6 p11 a1 hu)
    let p13 := fun hu => cl189 p12 hu
    let p14 := of_not_ne (fun hu => cl150 hu p6 p13)
    let p15 := fun hu => cl391 hu p14
    let p16 := of_not_ne (fun hu => cl126 p15 hu a4)
    let p17 := fun hu => cl389 p16 hu
    let p18 := fun hu => cl319 hu p14
    let p19 := fun hu => cl238 hu a2
    let p20 := fun hu => cl183 p12 hu
    let p21 := of_not_ne (fun hu => cl26 p19 hu p20)
    let p22 := fun hu => cl233 p21 hu
    let p23 := of_not_ne (fun hu => cl66 p18 p22 hu)
    let p24 := fun hu => cl318 p23 hu
    let p25 := of_not_ne (fun hu => cl146 hu p17 p24)
    let p26 := fun hu => cl397 p25 hu
    let p27 := fun hu => cl502 hu
    let p28 := of_not_ne (fun hu => cl162 p26 hu p27)
    let p29 := fun hu => cl401 hu p28
    let p30 := fun hu => cl355 hu p25
    let p31 := fun hu => cl361 hu a2
    let p32 := fun hu => cl315 p23 hu
    let p33 := of_not_ne (fun hu => cl98 p31 hu p32)
    let p34 := fun hu => cl350 hu p33
    let p35 := of_not_ne (fun hu => cl90 p30 p34 hu)
    let p36 := fun hu => cl360 p35 hu
    let p37 := of_not_ne (fun hu => cl158 hu p29 p36)
    let p38 := fun hu => cl202 hu p37
    let p39 := fun hu => cl245 hu p33
    let p40 := of_not_ne (fun hu => cl30 hu p39 a6)
    let p41 := fun hu => cl250 p40 hu
    let p42 := fun hu => cl354 p35 hu
    let p43 := of_not_ne (fun hu => cl138 p41 hu p42)
    let p44 := fun hu => cl200 hu p43
    let p45 := fun hu => cl426 a2 a7 p32 hu
    cl10 p38 p44 p45
  have cl573 : col 1 = 2 → col 11 ≠ 1 → col 35 = 0 → col 23 ≠ 1 → col 31 ≠ 2 → col 7 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl538 hu
    let p1 := fun hu => cl186 a0 hu
    let p2 := of_not_ne (fun hu => cl46 hu a1 p1)
    let p3 := fun hu => cl277 p2 hu
    let p4 := of_not_ne (fun hu => cl94 p3 a3 hu)
    let p5 := fun hu => cl324 hu p4
    let p6 := of_not_ne (fun hu => cl70 p0 hu p5)
    let p7 := fun hu => cl329 p6 hu
    let p8 := fun hu => cl189 a0 hu
    let p9 := of_not_ne (fun hu => cl150 hu p7 p8)
    let p10 := fun hu => cl391 hu p9
    let p11 := of_not_ne (fun hu => cl126 p10 hu a4)
    let p12 := fun hu => cl389 p11 hu
    let p13 := fun hu => cl319 hu p9
    let p14 := fun hu => cl238 hu a2
    let p15 := fun hu => cl183 a0 hu
    let p16 := of_not_ne (fun hu => cl26 p14 hu p15)
    let p17 := fun hu => cl233 p16 hu
    let p18 := of_not_ne (fun hu => cl66 p13 p17 hu)
    let p19 := fun hu => cl318 p18 hu
    let p20 := of_not_ne (fun hu => cl146 hu p12 p19)
    let p21 := fun hu => cl397 p20 hu
    let p22 := fun hu => cl502 hu
    let p23 := of_not_ne (fun hu => cl162 p21 hu p22)
    let p24 := fun hu => cl401 hu p23
    let p25 := fun hu => cl355 hu p20
    let p26 := fun hu => cl361 hu a2
    let p27 := fun hu => cl315 p18 hu
    let p28 := of_not_ne (fun hu => cl98 p26 hu p27)
    let p29 := fun hu => cl350 hu p28
    let p30 := of_not_ne (fun hu => cl90 p25 p29 hu)
    let p31 := fun hu => cl360 p30 hu
    let p32 := of_not_ne (fun hu => cl158 hu p24 p31)
    let p33 := fun hu => cl202 hu p32
    let p34 := fun hu => cl245 hu p28
    let p35 := of_not_ne (fun hu => cl30 hu p34 a5)
    let p36 := fun hu => cl250 p35 hu
    let p37 := fun hu => cl354 p30 hu
    let p38 := of_not_ne (fun hu => cl138 p36 hu p37)
    let p39 := fun hu => cl200 hu p38
    let p40 := fun hu => cl426 a2 a6 p27 hu
    cl10 p33 p39 p40
  have cl574 : col 1 ≠ 1 → col 35 = 0 → col 23 ≠ 1 → col 3 ≠ 1 → col 31 ≠ 2 → col 33 ≠ 0 → col 7 ≠ 2 → col 32 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl538 hu
    let p1 := fun hu => cl572 hu a0 a1 a3 a4 a5 a6 a7 a8
    let p2 := fun hu => cl573 hu p1 a1 a2 a4 a6 a7
    let p3 := of_not_ne (fun hu => cl6 hu a0 p2)
    let p4 := fun hu => cl178 p3 hu
    let p5 := of_not_ne (fun hu => cl14 p4 a3 hu)
    let p6 := fun hu => cl210 p5 hu
    let p7 := of_not_ne (fun hu => cl70 p0 hu p6)
    let p8 := fun hu => cl184 p3 hu
    let p9 := of_not_ne (fun hu => cl46 p8 p1 hu)
    let p10 := fun hu => cl282 p9 hu
    let p11 := of_not_ne (fun hu => cl134 a5 hu p10)
    cl326 p7 p11
  have cl575 : col 33 ≠ 0 → col 7 ≠ 2 → col 0 ≠ 2 → col 32 ≠ 1 → col 20 ≠ 0 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl566 hu
    let p1 := fun hu => cl549 hu
    let p2 := fun hu => cl571 hu a0 a1 a2 a3 a4 a5
    let p3 := of_not_ne (fun hu => cl34 p1 hu p2)
    let p4 := fun hu => cl260 p3 hu
    let p5 := of_not_ne (fun hu => cl142 hu p4 a5)
    let p6 := fun hu => cl257 p3 hu
    let p7 := fun hu => cl206 hu p3
    let p8 := fun hu => cl517 hu a2 a0
    let p9 := of_not_ne (fun hu => cl574 hu p5 p6 p7 p8 a0 a1 a3 a4)
    let p10 := fun hu => cl182 p9 hu
    let p11 := of_not_ne (fun hu => cl26 p0 p10 hu)
    let p12 := of_not_ne (fun hu => cl568 p9 hu a0 a2)
    cl237 p11 p12
  have cl576 : col 31 = 1 → col 16 ≠ 1 → col 35 = 0 → col 37 ≠ 2 → col 7 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl389 a0 hu
    let p1 := fun hu => cl392 a0 hu
    let p2 := of_not_ne (fun hu => cl150 hu p1 a3)
    let p3 := fun hu => cl319 hu p2
    let p4 := of_not_ne (fun hu => cl66 p3 a1 hu)
    let p5 := fun hu => cl318 p4 hu
    let p6 := of_not_ne (fun hu => cl146 hu p0 p5)
    let p7 := fun hu => cl397 p6 hu
    let p8 := fun hu => cl502 hu
    let p9 := of_not_ne (fun hu => cl162 p7 hu p8)
    let p10 := fun hu => cl401 hu p9
    let p11 := fun hu => cl355 hu p6
    let p12 := fun hu => cl361 hu a2
    let p13 := fun hu => cl315 p4 hu
    let p14 := of_not_ne (fun hu => cl98 p12 hu p13)
    let p15 := fun hu => cl350 hu p14
    let p16 := of_not_ne (fun hu => cl90 p11 p15 hu)
    let p17 := fun hu => cl360 p16 hu
    let p18 := of_not_ne (fun hu => cl158 hu p10 p17)
    let p19 := fun hu => cl202 hu p18
    let p20 := fun hu => cl245 hu p14
    let p21 := of_not_ne (fun hu => cl30 hu p20 a4)
    let p22 := fun hu => cl250 p21 hu
    let p23 := fun hu => cl354 p16 hu
    let p24 := of_not_ne (fun hu => cl138 p22 hu p23)
    let p25 := fun hu => cl200 hu p24
    let p26 := fun hu => cl426 a2 a5 p13 hu
    cl10 p19 p25 p26
  have cl577 : col 1 = 2 → col 23 ≠ 1 → col 1 ≠ 1 → col 31 ≠ 0 → col 7 ≠ 2 → col 32 ≠ 1 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl566 hu
    let p2 := fun hu => cl183 a0 hu
    let p3 := of_not_ne (fun hu => cl26 p1 hu p2)
    let p4 := fun hu => cl233 p3 hu
    let p5 := fun hu => cl239 p3 hu
    let p6 := of_not_ne (fun hu => cl142 hu p5 a6)
    let p7 := fun hu => cl189 a0 hu
    let p8 := fun hu => cl576 hu p4 p6 p7 a4 a5
    let p9 := of_not_ne (fun hu => cl126 a3 p8 hu)
    let p10 := fun hu => cl375 hu p9
    let p11 := of_not_ne (fun hu => cl114 hu p0 p10)
    let p12 := fun hu => cl376 p11 hu
    let p13 := fun hu => cl502 hu
    let p14 := of_not_ne (fun hu => cl162 p12 hu p13)
    let p15 := fun hu => cl401 hu p14
    let p16 := fun hu => cl398 hu p14
    let p17 := fun hu => cl390 p9 hu
    let p18 := of_not_ne (fun hu => cl146 hu p16 p17)
    let p19 := fun hu => cl355 hu p18
    let p20 := fun hu => cl361 hu p6
    let p21 := fun hu => cl316 hu p18
    let p22 := of_not_ne (fun hu => cl66 p21 p4 hu)
    let p23 := fun hu => cl315 p22 hu
    let p24 := of_not_ne (fun hu => cl98 p20 hu p23)
    let p25 := fun hu => cl350 hu p24
    let p26 := of_not_ne (fun hu => cl90 p19 p25 hu)
    let p27 := fun hu => cl360 p26 hu
    let p28 := of_not_ne (fun hu => cl158 hu p15 p27)
    let p29 := fun hu => cl202 hu p28
    let p30 := fun hu => cl245 hu p24
    let p31 := of_not_ne (fun hu => cl30 hu p30 a4)
    let p32 := fun hu => cl250 p31 hu
    let p33 := fun hu => cl354 p26 hu
    let p34 := of_not_ne (fun hu => cl138 p32 hu p33)
    let p35 := fun hu => cl200 hu p34
    let p36 := fun hu => cl426 p6 a5 p23 hu
    cl10 p29 p35 p36
  have cl578 : col 19 = 0 → col 35 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl340 a0 hu
    let p2 := fun hu => cl80 a0 hu
    let p3 := fun hu => cl487 hu
    let p4 := fun hu => cl424 hu p2 p3 a2
    let p5 := of_not_ne (fun hu => cl130 p1 p4 hu)
    let p6 := fun hu => cl249 hu p5
    let p7 := fun hu => cl283 hu a0
    let p8 := of_not_ne (fun hu => cl50 p7 p3 hu)
    let p9 := fun hu => cl168 hu p8
    let p10 := fun hu => cl337 a0 hu
    let p11 := of_not_ne (fun hu => cl575 hu p6 p9 p4 p10 a1)
    let p12 := fun hu => cl385 hu p11
    let p13 := fun hu => cl136 p11 hu
    let p14 := of_not_ne (fun hu => cl553 p9 p10 p12 p13 hu)
    let p15 := fun hu => cl185 hu p14
    let p16 := fun hu => cl278 p14 hu
    let p17 := fun hu => cl577 hu p16 p15 p12 p6 p4 a1
    let p18 := of_not_ne (fun hu => cl6 hu p15 p17)
    let p19 := fun hu => cl187 p18 hu
    let p20 := fun hu => cl535 a0 hu
    let p21 := fun hu => cl178 p18 hu
    let p22 := fun hu => cl175 hu p11
    let p23 := fun hu => cl447 hu p2 p4 a2 p22
    let p24 := of_not_ne (fun hu => cl82 p10 p23 hu)
    let p25 := fun hu => cl213 hu p24
    let p26 := of_not_ne (fun hu => cl14 p21 hu p25)
    let p27 := fun hu => cl209 p26 hu
    let p28 := of_not_ne (fun hu => cl70 p20 p27 hu)
    let p29 := fun hu => cl330 p28 hu
    let p30 := of_not_ne (fun hu => cl150 p19 hu p29)
    let p31 := fun hu => cl392 hu p30
    let p32 := of_not_ne (fun hu => cl126 p12 p31 hu)
    let p33 := fun hu => cl375 hu p32
    let p34 := of_not_ne (fun hu => cl114 hu p0 p33)
    let p35 := fun hu => cl376 p34 hu
    let p36 := fun hu => cl479 a2 hu
    let p37 := of_not_ne (fun hu => cl162 p35 hu p36)
    let p38 := fun hu => cl401 hu p37
    let p39 := fun hu => cl398 hu p37
    let p40 := fun hu => cl390 p32 hu
    let p41 := of_not_ne (fun hu => cl146 hu p39 p40)
    let p42 := fun hu => cl355 hu p41
    let p43 := fun hu => cl253 hu a0
    let p44 := fun hu => cl316 hu p41
    let p45 := fun hu => cl320 hu p30
    let p46 := of_not_ne (fun hu => cl66 p44 p45 hu)
    let p47 := fun hu => cl234 hu p46
    let p48 := fun hu => cl425 hu p43 p16 p47
    let p49 := of_not_ne (fun hu => cl142 hu p48 a1)
    let p50 := fun hu => cl361 hu p49
    let p51 := fun hu => cl315 p46 hu
    let p52 := of_not_ne (fun hu => cl98 p50 hu p51)
    let p53 := fun hu => cl350 hu p52
    let p54 := of_not_ne (fun hu => cl90 p42 p53 hu)
    let p55 := fun hu => cl360 p54 hu
    let p56 := of_not_ne (fun hu => cl158 hu p38 p55)
    let p57 := fun hu => cl202 hu p56
    let p58 := fun hu => cl245 hu p52
    let p59 := of_not_ne (fun hu => cl30 hu p58 p6)
    let p60 := fun hu => cl250 p59 hu
    let p61 := fun hu => cl354 p54 hu
    let p62 := of_not_ne (fun hu => cl138 p60 hu p61)
    let p63 := fun hu => cl200 hu p62
    let p64 := fun hu => cl426 p49 p4 p51 hu
    cl10 p57 p63 p64
  have cl579 : col 22 = 2 → col 34 ≠ 0 → col 2 ≠ 2 → col 39 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl360 a0 hu
    let p1 := of_not_ne (fun hu => cl158 hu a3 p0)
    let p2 := fun hu => cl202 hu p1
    let p3 := fun hu => cl354 a0 hu
    let p4 := of_not_ne (fun hu => cl138 a1 hu p3)
    let p5 := fun hu => cl200 hu p4
    cl10 p2 p5 a2
  have cl580 : col 16 = 1 → col 1 ≠ 2 → col 31 = 2 → col 23 ≠ 2 → col 32 ≠ 1 → col 32 ≠ 0 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl320 a0 hu
    let p1 := fun hu => cl393 a2 hu
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := fun hu => cl187 hu p2
    let p4 := of_not_ne (fun hu => cl6 p3 hu a1)
    let p5 := fun hu => cl185 p4 hu
    let p6 := fun hu => cl179 p4 hu
    let p7 := fun hu => cl538 hu
    let p8 := fun hu => cl233 hu a0
    let p9 := fun hu => cl414 hu
    let p10 := fun hu => cl375 hu a2
    let p11 := of_not_ne (fun hu => cl114 hu p9 p10)
    let p12 := fun hu => cl172 hu p11
    cl460 a4 p5 p6 a3 a5 a1 p7 p8 a6 p12
  have cl581 : col 24 ≠ 2 → col 31 = 2 → col 32 ≠ 1 → col 35 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl361 hu a3
    let p1 := of_not_ne (fun hu => cl98 p0 hu a0)
    let p2 := fun hu => cl350 hu p1
    let p3 := fun hu => cl245 hu p1
    let p4 := fun hu => cl394 hu a3
    let p5 := of_not_ne (fun hu => cl130 p4 a2 hu)
    let p6 := fun hu => cl249 hu p5
    let p7 := of_not_ne (fun hu => cl30 hu p3 p6)
    let p8 := fun hu => cl250 p7 hu
    let p9 := fun hu => cl426 a3 a2 a0 hu
    let p10 := fun hu => cl414 hu
    let p11 := fun hu => cl375 hu a1
    let p12 := of_not_ne (fun hu => cl114 hu p10 p11)
    let p13 := fun hu => cl376 p12 hu
    let p14 := fun hu => cl497 a0 a3 hu
    let p15 := of_not_ne (fun hu => cl162 p13 hu p14)
    let p16 := fun hu => cl401 hu p15
    let p17 := fun hu => cl579 hu p8 p9 p16
    let p18 := of_not_ne (fun hu => cl90 hu p2 p17)
    let p19 := fun hu => cl398 hu p15
    let p20 := fun hu => cl390 a1 hu
    let p21 := of_not_ne (fun hu => cl146 hu p19 p20)
    cl355 p18 p21
  have cl582 : col 31 = 2 → col 23 ≠ 2 → col 32 ≠ 1 → col 35 = 0 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl375 hu a0
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl376 p2 hu
    let p4 := fun hu => cl479 a4 hu
    let p5 := of_not_ne (fun hu => cl162 p3 hu p4)
    let p6 := fun hu => cl398 hu p5
    let p7 := fun hu => cl390 a0 hu
    let p8 := of_not_ne (fun hu => cl146 hu p6 p7)
    let p9 := fun hu => cl316 hu p8
    let p10 := of_not_ne (fun hu => cl581 hu a0 a2 a3)
    let p11 := fun hu => cl315 hu p10
    let p12 := of_not_ne (fun hu => cl66 p9 hu p11)
    let p13 := fun hu => cl394 hu a3
    let p14 := of_not_ne (fun hu => cl580 p12 hu a0 a1 a2 p13 a4)
    let p15 := fun hu => cl238 hu a3
    let p16 := fun hu => cl233 hu p12
    let p17 := of_not_ne (fun hu => cl26 p15 p16 hu)
    cl183 p14 p17
  have cl584 : col 17 = 2 → col 16 ≠ 1 → col 31 ≠ 2 → col 32 ≠ 1 → col 35 = 0 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl330 a0 hu
    let p1 := fun hu => cl394 hu a4
    let p2 := of_not_ne (fun hu => cl130 p1 a3 hu)
    let p3 := fun hu => cl249 hu p2
    let p4 := fun hu => cl576 hu a1 a4 p0 p3 a3
    let p5 := of_not_ne (fun hu => cl126 hu p4 a2)
    let p6 := fun hu => cl385 p5 hu
    let p7 := fun hu => cl327 a0 hu
    let p8 := of_not_ne (fun hu => cl134 p6 hu p7)
    let p9 := fun hu => cl176 hu p8
    let p10 := fun hu => cl373 hu p5
    let p11 := fun hu => cl414 hu
    let p12 := of_not_ne (fun hu => cl114 p10 p11 hu)
    let p13 := fun hu => cl174 hu p12
    let p14 := of_not_ne (fun hu => cl2 hu p9 p13)
    let p15 := of_not_ne (fun hu => cl575 p6 p3 p13 a3 hu a5)
    cl169 p14 p15
  have cl585 : col 17 = 1 → col 1 ≠ 2 → col 19 = 1 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl338 a2 hu
    let p1 := fun hu => cl254 hu a2
    let p2 := fun hu => cl417 hu a3 a0 p1
    let p3 := of_not_ne (fun hu => cl420 a0 p0 p2 p1 hu a1)
    let p4 := fun hu => cl182 hu p3
    let p5 := of_not_ne (fun hu => cl6 hu p4 a1)
    let p6 := fun hu => cl209 hu a0
    let p7 := fun hu => cl548 p3 hu
    let p8 := of_not_ne (fun hu => cl34 p7 p1 hu)
    let p9 := fun hu => cl207 hu p8
    let p10 := of_not_ne (fun hu => cl14 hu p6 p9)
    cl178 p5 p10
  have cl586 : col 1 ≠ 2 → col 32 ≠ 1 → col 35 = 0 → col 35 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl538 hu
    let p1 := fun hu => cl578 hu a3 a4
    let p2 := fun hu => cl394 hu a2
    let p3 := of_not_ne (fun hu => cl130 p2 a1 hu)
    let p4 := fun hu => cl342 hu p3
    let p5 := of_not_ne (fun hu => cl78 p1 hu p4)
    let p6 := fun hu => cl585 hu a0 p5 p1
    let p7 := of_not_ne (fun hu => cl70 p0 p6 hu)
    let p8 := fun hu => cl259 hu a2
    let p9 := fun hu => cl254 hu p5
    let p10 := of_not_ne (fun hu => cl34 p8 p9 hu)
    let p11 := fun hu => cl258 p10 hu
    let p12 := fun hu => cl582 hu p11 a1 a2 a4
    let p13 := of_not_ne (fun hu => cl584 p7 hu p12 a1 a2 a3)
    let p14 := fun hu => cl320 p13 hu
    let p15 := fun hu => cl330 p7 hu
    let p16 := of_not_ne (fun hu => cl150 hu p14 p15)
    let p17 := fun hu => cl187 hu p16
    let p18 := of_not_ne (fun hu => cl6 p17 hu a0)
    let p19 := fun hu => cl185 p18 hu
    let p20 := fun hu => cl179 p18 hu
    let p21 := fun hu => cl233 hu p13
    let p22 := of_not_ne (fun hu => cl460 a1 p19 p20 p11 p2 a0 p0 p21 a4 hu)
    let p23 := fun hu => cl391 hu p16
    let p24 := of_not_ne (fun hu => cl126 p23 hu p12)
    let p25 := fun hu => cl386 p24 hu
    let p26 := fun hu => cl327 p7 hu
    let p27 := of_not_ne (fun hu => cl134 hu p25 p26)
    cl175 p22 p27
  have cl587 : col 32 ≠ 1 → col 35 = 0 → col 35 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl538 hu
    let p1 := fun hu => cl238 hu a1
    let p2 := of_not_ne (fun hu => cl586 hu a0 a1 a2 a3)
    let p3 := fun hu => cl183 p2 hu
    let p4 := of_not_ne (fun hu => cl26 p1 hu p3)
    let p5 := fun hu => cl233 p4 hu
    let p6 := fun hu => cl236 p4 hu
    let p7 := fun hu => cl9 hu p2
    let p8 := fun hu => cl394 hu a1
    let p9 := of_not_ne (fun hu => cl130 p8 a0 hu)
    let p10 := fun hu => cl249 hu p9
    let p11 := of_not_ne (fun hu => cl577 p2 p6 p7 hu p10 a0 a2)
    let p12 := fun hu => cl128 p11 hu
    let p13 := fun hu => cl584 hu p5 p12 a0 a1 a2
    let p14 := of_not_ne (fun hu => cl70 p0 hu p13)
    let p15 := fun hu => cl391 p11 hu
    let p16 := fun hu => cl189 p2 hu
    let p17 := of_not_ne (fun hu => cl150 p15 hu p16)
    cl329 p14 p17
  have cl588 : col 16 = 2 → col 17 = 1 → col 0 ≠ 0 → col 19 = 2 → col 32 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl549 hu
    let p1 := fun hu => cl71 hu a1
    let p2 := fun hu => cl559 a0 hu
    let p3 := fun hu => cl234 hu a0
    let p4 := of_not_ne (fun hu => cl26 p2 hu p3)
    let p5 := fun hu => cl182 hu p4
    let p6 := fun hu => cl321 a0 hu
    let p7 := of_not_ne (fun hu => cl435 a3 p0 p1 hu p5 p6)
    let p8 := fun hu => cl275 hu p7
    let p9 := fun hu => cl329 a1 hu
    let p10 := of_not_ne (fun hu => cl150 hu p9 p6)
    let p11 := fun hu => cl187 hu p10
    let p12 := of_not_ne (fun hu => cl6 p11 p5 hu)
    let p13 := fun hu => cl186 p12 hu
    let p14 := of_not_ne (fun hu => cl46 hu p8 p13)
    let p15 := fun hu => cl326 a1 hu
    let p16 := fun hu => cl209 hu a1
    let p17 := fun hu => cl255 hu a3
    let p18 := fun hu => cl415 hu p8 p16 a4 p17 a5 a2
    let p19 := of_not_ne (fun hu => cl134 hu p15 p18)
    cl280 p14 p19
  have cl589 : col 1 = 2 → col 16 ≠ 2 → col 37 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl189 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu a2 p0)
    let p2 := fun hu => cl319 hu p1
    let p3 := fun hu => cl566 hu
    let p4 := fun hu => cl183 a0 hu
    let p5 := of_not_ne (fun hu => cl26 p3 hu p4)
    let p6 := fun hu => cl233 p5 hu
    cl66 p2 p6 a1
  have cl590 : col 22 = 1 → col 32 = 1 → col 24 ≠ 0 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl350 a0 hu
    let p1 := of_not_ne (fun hu => cl98 a2 p0 hu)
    let p2 := fun hu => cl246 hu p1
    let p3 := fun hu => cl353 a0 hu
    let p4 := fun hu => cl510 hu a1 a3
    let p5 := of_not_ne (fun hu => cl138 hu p3 p4)
    let p6 := fun hu => cl199 hu p5
    cl457 a1 p2 p3 a3 p6
  have cl591 : col 35 = 0 → col 35 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl587 hu a0 a1 a2)
    let p1 := fun hu => cl487 hu
    let p2 := of_not_ne (fun hu => cl424 p0 hu p1 a2)
    let p3 := fun hu => cl259 hu a0
    let p4 := fun hu => cl538 hu
    let p5 := fun hu => cl361 hu a0
    let p6 := fun hu => cl590 hu p0 p5 a2
    let p7 := of_not_ne (fun hu => cl515 a2 p6 p0 hu)
    let p8 := fun hu => cl316 hu p7
    let p9 := fun hu => cl148 p7 hu
    let p10 := of_not_ne (fun hu => cl446 a0 p8 hu p6 p9)
    let p11 := fun hu => cl182 hu p10
    let p12 := fun hu => cl233 p10 hu
    let p13 := of_not_ne (fun hu => cl66 p8 p12 hu)
    let p14 := fun hu => cl321 p13 hu
    let p15 := of_not_ne (fun hu => cl435 p2 p3 p4 hu p11 p14)
    let p16 := fun hu => cl275 hu p15
    let p17 := fun hu => cl255 hu p2
    let p18 := of_not_ne (fun hu => cl34 p3 hu p17)
    let p19 := fun hu => cl206 hu p18
    let p20 := of_not_ne (fun hu => cl432 hu p19 p4 p11 p14)
    let p21 := fun hu => cl16 p20 hu
    let p22 := fun hu => cl83 hu p15
    let p23 := fun hu => cl570 hu p11 p21 p22
    let p24 := of_not_ne (fun hu => cl46 hu p16 p23)
    let p25 := fun hu => cl236 p10 hu
    let p26 := fun hu => cl578 hu a1 a2
    let p27 := fun hu => cl339 p2 hu
    let p28 := fun hu => cl528 hu p26 p27
    let p29 := fun hu => cl133 p0 hu
    let p30 := fun hu => cl588 p13 hu p28 p2 p29 a2
    let p31 := of_not_ne (fun hu => cl70 p4 p30 hu)
    let p32 := fun hu => cl324 p31 hu
    let p33 := of_not_ne (fun hu => cl94 hu p25 p32)
    cl277 p24 p33
  have cl592 : col 36 = 0 → col 35 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl591 hu a1 a2
    let p1 := of_not_ne (fun hu => cl142 p0 hu a1)
    let p2 := fun hu => cl538 hu
    let p3 := fun hu => cl316 hu a0
    let p4 := fun hu => cl566 hu
    let p5 := fun hu => cl239 hu p1
    let p6 := of_not_ne (fun hu => cl26 p4 p5 hu)
    let p7 := fun hu => cl234 p6 hu
    let p8 := of_not_ne (fun hu => cl66 p3 hu p7)
    let p9 := fun hu => cl320 p8 hu
    let p10 := fun hu => cl183 hu p6
    let p11 := fun hu => cl578 hu a1 a2
    let p12 := fun hu => cl547 a0 hu
    let p13 := fun hu => cl260 hu p1
    let p14 := of_not_ne (fun hu => cl34 p12 p13 hu)
    let p15 := fun hu => cl255 p14 hu
    let p16 := of_not_ne (fun hu => cl78 p11 hu p15)
    let p17 := fun hu => cl585 hu p10 p16 p11
    let p18 := of_not_ne (fun hu => cl70 p2 p17 hu)
    let p19 := fun hu => cl330 p18 hu
    let p20 := of_not_ne (fun hu => cl150 hu p9 p19)
    let p21 := fun hu => cl187 hu p20
    let p22 := of_not_ne (fun hu => cl6 p21 hu p10)
    let p23 := fun hu => cl185 p22 hu
    let p24 := fun hu => cl179 p22 hu
    let p25 := of_not_ne (fun hu => cl450 p1 p2 p23 p5 p24 p10 a2 hu)
    let p26 := fun hu => cl175 p25 hu
    let p27 := fun hu => cl4 p25 hu
    let p28 := fun hu => cl388 hu a0
    let p29 := fun hu => cl338 p16 hu
    let p30 := fun hu => cl492 hu p10 p13 p5 p2 p29
    cl552 p26 p27 p28 p30
  have cl593 : col 0 = 0 → col 35 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl239 hu a1
    let p1 := fun hu => cl566 hu
    let p2 := of_not_ne (fun hu => cl26 p1 p0 hu)
    let p3 := fun hu => cl237 p2 hu
    let p4 := fun hu => cl175 a0 hu
    let p5 := fun hu => cl4 a0 hu
    let p6 := fun hu => cl568 hu p3 p4 p5
    let p7 := fun hu => cl549 hu
    let p8 := fun hu => cl260 hu a1
    let p9 := of_not_ne (fun hu => cl34 p7 p8 hu)
    let p10 := fun hu => cl207 hu p9
    let p11 := fun hu => cl169 a0 hu
    cl569 p0 p6 p10 p8 p4 p11
  have cl594 : col 28 = 0 → col 31 ≠ 1 → col 36 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl376 a0 hu
    let p1 := fun hu => cl502 hu
    let p2 := of_not_ne (fun hu => cl162 p0 hu p1)
    let p3 := fun hu => cl398 hu p2
    let p4 := fun hu => cl373 a0 hu
    let p5 := of_not_ne (fun hu => cl126 p4 a1 hu)
    let p6 := fun hu => cl390 p5 hu
    cl146 a2 p3 p6
  have cl595 : col 35 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl591 hu a0 a1
    let p1 := of_not_ne (fun hu => cl142 p0 hu a0)
    let p2 := fun hu => cl593 hu p1
    let p3 := fun hu => cl538 hu
    let p4 := fun hu => cl239 hu p1
    let p5 := fun hu => cl566 hu
    let p6 := of_not_ne (fun hu => cl26 p5 p4 hu)
    let p7 := fun hu => cl183 hu p6
    let p8 := of_not_ne (fun hu => cl454 hu p0 p2 p3 p4 a1 p7)
    let p9 := fun hu => cl179 hu p8
    let p10 := of_not_ne (fun hu => cl6 hu p9 p7)
    let p11 := fun hu => cl187 p10 hu
    let p12 := fun hu => cl209 p8 hu
    let p13 := of_not_ne (fun hu => cl70 p3 p12 hu)
    let p14 := fun hu => cl330 p13 hu
    let p15 := of_not_ne (fun hu => cl150 p11 hu p14)
    let p16 := fun hu => cl392 hu p15
    let p17 := fun hu => cl592 hu a0 a1
    let p18 := fun hu => cl594 hu p16 p17
    let p19 := fun hu => cl414 hu
    let p20 := of_not_ne (fun hu => cl114 p18 p19 hu)
    let p21 := fun hu => cl375 p20 hu
    let p22 := of_not_ne (fun hu => cl126 hu p16 p21)
    let p23 := fun hu => cl385 p22 hu
    let p24 := fun hu => cl174 hu p20
    let p25 := of_not_ne (fun hu => cl2 p2 hu p24)
    let p26 := fun hu => cl176 p25 hu
    let p27 := fun hu => cl260 hu p1
    let p28 := fun hu => cl549 hu
    let p29 := of_not_ne (fun hu => cl34 p28 p27 hu)
    let p30 := fun hu => cl255 p29 hu
    let p31 := fun hu => cl395 hu p1
    let p32 := fun hu => cl447 hu p30 p31 a1 p2
    let p33 := fun hu => cl492 hu p7 p27 p4 p3 p32
    cl134 p23 p26 p33
  have cl597 : col 24 ≠ 0 → col 36 ≠ 0 → col 29 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl595 hu a2)
    let p1 := fun hu => cl363 hu p0
    let p2 := of_not_ne (fun hu => cl98 a0 hu p1)
    let p3 := fun hu => cl350 hu p2
    let p4 := fun hu => cl145 hu p0
    let p5 := fun hu => cl509 hu a1 a0 p4
    let p6 := fun hu => cl396 hu p0
    let p7 := of_not_ne (fun hu => cl130 p5 hu p6)
    cl515 a2 p3 p7 a1
  have cl598 : col 36 ≠ 0 → col 29 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl597 hu a0 a1)
    let p1 := fun hu => cl313 hu p0
    let p2 := fun hu => cl566 hu
    let p3 := of_not_ne (fun hu => cl595 hu a1)
    let p4 := fun hu => cl240 hu p3
    let p5 := of_not_ne (fun hu => cl26 p2 hu p4)
    let p6 := fun hu => cl233 p5 hu
    let p7 := of_not_ne (fun hu => cl66 p1 p6 hu)
    let p8 := fun hu => cl318 p7 hu
    let p9 := of_not_ne (fun hu => cl146 a0 hu p8)
    let p10 := fun hu => cl356 hu p9
    let p11 := fun hu => cl349 hu p0
    let p12 := fun hu => cl244 hu p0
    let p13 := of_not_ne (fun hu => cl550 a0 p11 p12 hu p8)
    cl515 a1 p10 p13 a0
  have cl599 : col 19 = 2 → col 29 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl595 hu a1)
    let p1 := fun hu => cl549 hu
    let p2 := fun hu => cl538 hu
    let p3 := fun hu => cl566 hu
    let p4 := fun hu => cl240 hu p0
    let p5 := of_not_ne (fun hu => cl26 p3 hu p4)
    let p6 := fun hu => cl182 hu p5
    let p7 := of_not_ne (fun hu => cl598 hu a1)
    let p8 := fun hu => cl316 hu p7
    let p9 := fun hu => cl233 p5 hu
    let p10 := of_not_ne (fun hu => cl66 p8 p9 hu)
    let p11 := fun hu => cl321 p10 hu
    let p12 := fun hu => cl80 hu a0
    let p13 := fun hu => cl339 a0 hu
    let p14 := fun hu => cl528 hu p12 p13
    let p15 := of_not_ne (fun hu => cl433 p0 p1 p2 hu p6 p11 a1 p14)
    let p16 := fun hu => cl275 hu p15
    let p17 := fun hu => cl255 hu a0
    let p18 := of_not_ne (fun hu => cl34 p1 hu p17)
    let p19 := fun hu => cl206 hu p18
    let p20 := of_not_ne (fun hu => cl432 hu p19 p2 p6 p11)
    let p21 := fun hu => cl16 p20 hu
    let p22 := fun hu => cl83 hu p15
    let p23 := fun hu => cl570 hu p6 p21 p22
    let p24 := of_not_ne (fun hu => cl46 hu p16 p23)
    let p25 := fun hu => cl257 p18 hu
    let p26 := fun hu => cl342 a0 hu
    let p27 := fun hu => cl588 p10 hu p14 a0 p26 a1
    let p28 := of_not_ne (fun hu => cl70 p2 p27 hu)
    let p29 := fun hu => cl324 p28 hu
    let p30 := of_not_ne (fun hu => cl94 hu p25 p29)
    cl277 p24 p30
  have cl600 : col 29 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl599 hu a0
    let p1 := fun hu => cl487 hu
    let p2 := fun hu => cl424 hu p0 p1 a0
    let p3 := of_not_ne (fun hu => cl595 hu a0)
    let p4 := fun hu => cl396 hu p3
    let p5 := of_not_ne (fun hu => cl130 hu p2 p4)
    let p6 := fun hu => cl340 hu p5
    let p7 := fun hu => cl549 hu
    let p8 := fun hu => cl261 hu p3
    let p9 := of_not_ne (fun hu => cl34 p7 hu p8)
    let p10 := fun hu => cl254 p9 hu
    cl78 p6 p10 p0
  have cl604 : col 12 = 0 → False := fun a0 =>
    let p0 := fun hu => cl286 a0 hu
    cl600 p0
  have cl606 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl379 hu a0
    cl600 p0
  have cl607 : col 12 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl604 hu
    let p1 := fun hu => cl487 hu
    cl50 p0 p1 a0
  have cl609 : col 0 = 2 → False := fun a0 =>
    let p0 := fun hu => cl168 a0 hu
    cl607 p0
  have cl610 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl285 hu a0
    cl607 p0
  have cl612 : col 11 = 0 → col 32 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := fun hu => cl606 hu
    let p2 := of_not_ne (fun hu => cl130 p1 a1 hu)
    let p3 := fun hu => cl249 hu p2
    let p4 := fun hu => cl609 hu
    let p5 := fun hu => cl274 a0 hu
    let p6 := fun hu => cl396 p2 hu
    cl575 p0 p3 p4 a1 p5 p6
  have cl613 : col 11 = 2 → col 3 ≠ 2 → col 37 ≠ 2 → col 1 ≠ 1 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl414 hu
    let p1 := of_not_ne (fun hu => cl570 a0 a3 a1 hu)
    let p2 := fun hu => cl169 hu p1
    let p3 := fun hu => cl609 hu
    let p4 := of_not_ne (fun hu => cl2 p2 hu p3)
    let p5 := fun hu => cl176 p4 hu
    let p6 := fun hu => cl282 a0 hu
    let p7 := of_not_ne (fun hu => cl134 hu p5 p6)
    let p8 := fun hu => cl385 hu p7
    let p9 := fun hu => cl186 hu a0
    let p10 := of_not_ne (fun hu => cl6 hu a3 p9)
    let p11 := fun hu => cl187 p10 hu
    let p12 := of_not_ne (fun hu => cl150 p11 hu a2)
    let p13 := fun hu => cl392 hu p12
    let p14 := of_not_ne (fun hu => cl126 p8 p13 hu)
    let p15 := fun hu => cl375 hu p14
    let p16 := of_not_ne (fun hu => cl114 hu p0 p15)
    let p17 := of_not_ne (fun hu => cl594 p16 p13 hu)
    let p18 := fun hu => cl316 hu p17
    let p19 := fun hu => cl320 hu p12
    let p20 := of_not_ne (fun hu => cl66 p18 p19 hu)
    let p21 := fun hu => cl315 p20 hu
    let p22 := fun hu => cl581 p21 p14 a4 hu
    let p23 := fun hu => cl566 hu
    let p24 := fun hu => cl441 hu p21 p19 p23
    let p25 := fun hu => cl606 hu
    let p26 := of_not_ne (fun hu => cl130 p25 a4 hu)
    let p27 := fun hu => cl396 p26 hu
    cl142 p22 p24 p27
  have cl614 : col 31 ≠ 0 → col 23 ≠ 1 → col 37 ≠ 2 → col 1 ≠ 1 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl606 hu
    let p2 := of_not_ne (fun hu => cl130 p1 a4 hu)
    let p3 := fun hu => cl249 hu p2
    let p4 := fun hu => cl396 p2 hu
    let p5 := fun hu => cl577 hu a1 a3 a0 p3 a4 p4
    let p6 := of_not_ne (fun hu => cl6 hu a3 p5)
    let p7 := fun hu => cl187 p6 hu
    let p8 := of_not_ne (fun hu => cl150 p7 hu a2)
    let p9 := fun hu => cl392 hu p8
    let p10 := of_not_ne (fun hu => cl126 a0 p9 hu)
    let p11 := fun hu => cl375 hu p10
    let p12 := of_not_ne (fun hu => cl114 hu p0 p11)
    let p13 := of_not_ne (fun hu => cl594 p12 p9 hu)
    let p14 := fun hu => cl316 hu p13
    let p15 := fun hu => cl320 hu p8
    let p16 := of_not_ne (fun hu => cl66 p14 p15 hu)
    let p17 := fun hu => cl315 p16 hu
    let p18 := fun hu => cl581 p17 p10 a4 hu
    let p19 := fun hu => cl549 hu
    let p20 := fun hu => cl234 hu p16
    let p21 := fun hu => cl425 hu p19 a1 p20
    cl142 p18 p21 p4
  have cl615 : col 11 = 1 → col 37 ≠ 2 → col 1 ≠ 1 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl538 hu
    let p1 := fun hu => cl278 a0 hu
    let p2 := of_not_ne (fun hu => cl614 hu p1 a1 a2 a3)
    let p3 := fun hu => cl391 p2 hu
    let p4 := of_not_ne (fun hu => cl150 p3 hu a1)
    let p5 := fun hu => cl329 hu p4
    let p6 := fun hu => cl385 p2 hu
    let p7 := fun hu => cl281 a0 hu
    let p8 := of_not_ne (fun hu => cl134 p6 p7 hu)
    let p9 := fun hu => cl327 hu p8
    cl70 p0 p5 p9
  have cl616 : col 11 = 2 → col 37 ≠ 2 → col 32 ≠ 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl613 a0 hu a1 a3 a2)
    let p1 := fun hu => cl16 hu p0
    let p2 := fun hu => cl17 hu p0
    let p3 := fun hu => cl538 hu
    cl432 p1 p2 p3 a3 a1
  have cl617 : col 37 ≠ 2 → col 1 ≠ 1 → col 32 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl612 hu a2
    let p1 := fun hu => cl615 hu a0 a1 a2
    let p2 := fun hu => cl616 hu a0 a2 a1
    cl46 p0 p1 p2
  have cl618 : col 1 ≠ 1 → col 32 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl609 hu
    let p1 := fun hu => cl549 hu
    let p2 := of_not_ne (fun hu => cl617 hu a0 a1)
    let p3 := fun hu => cl189 hu p2
    let p4 := of_not_ne (fun hu => cl6 hu a0 p3)
    let p5 := fun hu => cl178 p4 hu
    let p6 := fun hu => cl538 hu
    let p7 := fun hu => cl330 hu p2
    let p8 := of_not_ne (fun hu => cl70 p6 hu p7)
    let p9 := fun hu => cl209 hu p8
    let p10 := of_not_ne (fun hu => cl14 p5 p9 hu)
    let p11 := fun hu => cl207 p10 hu
    let p12 := of_not_ne (fun hu => cl34 p1 hu p11)
    let p13 := fun hu => cl254 p12 hu
    let p14 := fun hu => cl610 hu
    let p15 := of_not_ne (fun hu => cl78 hu p13 p14)
    let p16 := fun hu => cl337 p15 hu
    let p17 := fun hu => cl260 p12 hu
    let p18 := fun hu => cl606 hu
    let p19 := of_not_ne (fun hu => cl130 p18 a1 hu)
    let p20 := fun hu => cl396 p19 hu
    let p21 := of_not_ne (fun hu => cl142 hu p17 p20)
    let p22 := fun hu => cl323 p8 hu
    let p23 := fun hu => cl393 hu p2
    let p24 := fun hu => cl249 hu p19
    let p25 := of_not_ne (fun hu => cl574 a0 p21 p22 p9 p23 hu p24 a1 p16)
    let p26 := fun hu => cl385 hu p25
    let p27 := fun hu => cl136 p25 hu
    let p28 := fun hu => cl213 p10 hu
    let p29 := of_not_ne (fun hu => cl82 p16 hu p28)
    let p30 := fun hu => cl275 hu p29
    cl553 p0 p16 p26 p27 p30
  have cl619 : col 32 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl549 hu
    let p1 := fun hu => cl609 hu
    let p2 := of_not_ne (fun hu => cl618 hu a0)
    let p3 := fun hu => cl566 hu
    let p4 := fun hu => cl182 p2 hu
    let p5 := of_not_ne (fun hu => cl26 p3 p4 hu)
    let p6 := fun hu => cl237 p5 hu
    let p7 := of_not_ne (fun hu => cl568 p2 p6 hu p1)
    let p8 := fun hu => cl385 hu p7
    let p9 := fun hu => cl612 hu a0
    let p10 := fun hu => cl185 p2 hu
    let p11 := of_not_ne (fun hu => cl46 p9 p10 hu)
    let p12 := fun hu => cl282 p11 hu
    let p13 := of_not_ne (fun hu => cl553 p1 hu p8 p12 p10)
    let p14 := fun hu => cl337 hu p13
    let p15 := fun hu => cl610 hu
    let p16 := of_not_ne (fun hu => cl78 p14 hu p15)
    let p17 := fun hu => cl254 hu p16
    let p18 := fun hu => cl211 hu p13
    let p19 := fun hu => cl179 p2 hu
    let p20 := of_not_ne (fun hu => cl14 p18 p19 hu)
    let p21 := fun hu => cl207 p20 hu
    cl34 p0 p17 p21
  have cl621 : col 7 = 1 → False := fun a0 =>
    let p0 := fun hu => cl248 a0 hu
    cl619 p0
  have cl622 : col 19 = 1 → False := fun a0 =>
    let p0 := fun hu => cl341 a0 hu
    cl619 p0
  have cl624 : col 19 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl622 hu
    let p1 := fun hu => cl610 hu
    cl78 a0 p0 p1
  have cl625 : col 20 = 0 → False := fun a0 =>
    let p0 := fun hu => cl337 hu a0
    cl624 p0
  have cl626 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl609 hu
    let p1 := fun hu => cl625 hu
    let p2 := fun hu => cl566 hu
    let p3 := fun hu => cl182 a0 hu
    let p4 := of_not_ne (fun hu => cl26 p2 p3 hu)
    let p5 := fun hu => cl237 p4 hu
    let p6 := of_not_ne (fun hu => cl568 a0 p5 hu p0)
    let p7 := fun hu => cl385 hu p6
    let p8 := fun hu => cl185 a0 hu
    let p9 := fun hu => cl567 hu p8 p5
    cl553 p0 p1 p7 p9 p8
  have cl627 : col 37 = 2 → False := fun a0 =>
    let p0 := fun hu => cl625 hu
    let p1 := fun hu => cl626 hu
    let p2 := fun hu => cl189 hu a0
    let p3 := of_not_ne (fun hu => cl6 hu p1 p2)
    let p4 := fun hu => cl178 p3 hu
    let p5 := fun hu => cl538 hu
    let p6 := fun hu => cl330 hu a0
    let p7 := of_not_ne (fun hu => cl70 p5 hu p6)
    let p8 := fun hu => cl209 hu p7
    let p9 := of_not_ne (fun hu => cl14 p4 p8 hu)
    let p10 := fun hu => cl213 p9 hu
    let p11 := of_not_ne (fun hu => cl82 p0 hu p10)
    let p12 := fun hu => cl170 hu p11
    let p13 := fun hu => cl609 hu
    let p14 := of_not_ne (fun hu => cl2 hu p12 p13)
    let p15 := fun hu => cl175 p14 hu
    let p16 := fun hu => cl326 p7 hu
    let p17 := fun hu => cl184 p3 hu
    let p18 := fun hu => cl275 hu p11
    let p19 := of_not_ne (fun hu => cl46 p17 p18 hu)
    let p20 := fun hu => cl282 p19 hu
    cl134 p15 p16 p20
  have cl628 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl538 hu
    let p1 := fun hu => cl210 a0 hu
    let p2 := of_not_ne (fun hu => cl70 p0 hu p1)
    let p3 := fun hu => cl16 hu a0
    let p4 := fun hu => cl626 hu
    let p5 := fun hu => cl627 hu
    cl428 p2 p3 p4 p5
  have cl629 : col 11 = 2 → False := fun a0 =>
    let p0 := fun hu => cl626 hu
    let p1 := fun hu => cl186 hu a0
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl178 p2 hu
    let p4 := fun hu => cl625 hu
    let p5 := fun hu => cl276 a0 hu
    let p6 := of_not_ne (fun hu => cl82 p4 hu p5)
    let p7 := fun hu => cl212 hu p6
    let p8 := fun hu => cl538 hu
    let p9 := fun hu => cl627 hu
    cl432 p3 p7 p8 p0 p9
  have cl630 : col 37 ≠ 1 → col 31 ≠ 2 → col 1 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl189 a2 hu
    let p1 := of_not_ne (fun hu => cl150 hu a0 p0)
    let p2 := fun hu => cl391 hu p1
    let p3 := of_not_ne (fun hu => cl126 p2 hu a1)
    let p4 := of_not_ne (fun hu => cl600 hu)
    let p5 := fun hu => cl621 hu
    let p6 := of_not_ne (fun hu => cl589 a2 hu a0)
    let p7 := fun hu => cl315 p6 hu
    let p8 := fun hu => cl558 hu p4 p5 p7
    let p9 := fun hu => cl318 p6 hu
    let p10 := of_not_ne (fun hu => cl146 p8 hu p9)
    cl389 p3 p10
  have cl631 : col 33 ≠ 0 → col 1 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl566 hu
    let p1 := fun hu => cl183 a1 hu
    let p2 := of_not_ne (fun hu => cl26 p0 hu p1)
    let p3 := fun hu => cl236 p2 hu
    let p4 := fun hu => cl538 hu
    let p5 := fun hu => cl609 hu
    let p6 := fun hu => cl517 hu p5 a0
    let p7 := of_not_ne (fun hu => cl630 hu p6 a1)
    let p8 := fun hu => cl329 hu p7
    let p9 := of_not_ne (fun hu => cl70 p4 p8 hu)
    let p10 := fun hu => cl324 p9 hu
    let p11 := of_not_ne (fun hu => cl94 hu p3 p10)
    let p12 := fun hu => cl277 hu p11
    let p13 := fun hu => cl327 p9 hu
    let p14 := of_not_ne (fun hu => cl134 a0 hu p13)
    let p15 := fun hu => cl281 hu p14
    let p16 := fun hu => cl186 a1 hu
    cl46 p12 p15 p16
  have cl632 : col 31 ≠ 2 → col 1 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl631 hu a1)
    let p1 := fun hu => cl385 hu p0
    let p2 := of_not_ne (fun hu => cl630 hu a0 a1)
    let p3 := fun hu => cl392 hu p2
    cl126 p1 p3 a0
  have cl633 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl414 hu
    let p1 := of_not_ne (fun hu => cl632 hu a0)
    let p2 := fun hu => cl375 hu p1
    let p3 := of_not_ne (fun hu => cl114 hu p0 p2)
    let p4 := fun hu => cl129 hu p1
    let p5 := of_not_ne (fun hu => cl594 p3 p4 hu)
    let p6 := fun hu => cl316 hu p5
    let p7 := fun hu => cl566 hu
    let p8 := fun hu => cl183 a0 hu
    let p9 := of_not_ne (fun hu => cl26 p7 hu p8)
    let p10 := fun hu => cl233 p9 hu
    let p11 := of_not_ne (fun hu => cl66 p6 p10 hu)
    let p12 := of_not_ne (fun hu => cl600 hu)
    let p13 := fun hu => cl621 hu
    let p14 := of_not_ne (fun hu => cl558 p5 p12 p13 hu)
    cl315 p11 p14
  have cl634 : col 1 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl626 hu
    let p1 := fun hu => cl633 hu
    cl6 a0 p0 p1
  have cl635 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl178 hu a0
    cl634 p0
  have cl636 : col 11 = 0 → False := fun a0 =>
    let p0 := fun hu => cl184 hu a0
    cl634 p0
  have cl637 : col 37 = 0 → False := fun a0 =>
    let p0 := fun hu => cl187 hu a0
    cl634 p0
  have cl638 : col 3 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl635 hu
    let p1 := fun hu => cl628 hu
    cl14 p0 a0 p1
  have cl639 : col 17 = 1 → False := fun a0 =>
    let p0 := fun hu => cl209 hu a0
    cl638 p0
  have cl640 : col 11 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl636 hu
    let p1 := fun hu => cl629 hu
    cl46 p0 a0 p1
  have cl641 : col 37 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl637 hu
    let p1 := fun hu => cl627 hu
    cl150 p0 a0 p1
  have cl644 : col 17 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl538 hu
    let p1 := fun hu => cl639 hu
    cl70 p0 p1 a0
  have cl646 : col 33 = 1 → False := fun a0 =>
    let p0 := fun hu => cl281 hu a0
    cl640 p0
  have cl647 : col 16 = 1 → False := fun a0 =>
    let p0 := fun hu => cl320 a0 hu
    cl641 p0
  have cl648 : col 31 = 1 → False := fun a0 =>
    let p0 := fun hu => cl392 a0 hu
    cl641 p0
  have cl652 : col 33 = 2 → False := fun a0 =>
    let p0 := fun hu => cl327 hu a0
    cl644 p0
  have cl655 : col 33 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl646 hu
    let p1 := fun hu => cl652 hu
    cl134 a0 p0 p1
  have cl658 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl385 a0 hu
    cl655 p0
  have cl661 : col 31 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl658 hu
    let p1 := fun hu => cl648 hu
    cl126 p0 p1 a0
  have cl662 : col 28 = 2 → False := fun a0 =>
    let p0 := fun hu => cl375 a0 hu
    cl661 p0
  have cl663 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl390 hu a0
    cl661 p0
  have cl664 : col 28 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl662 hu
    cl114 a0 p0 p1
  have cl665 : col 40 = 0 → False := fun a0 =>
    let p0 := fun hu => cl376 hu a0
    cl664 p0
  have cl666 : col 36 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl663 hu
    let p1 := of_not_ne (fun hu => cl146 a0 hu p0)
    let p2 := fun hu => cl665 hu
    let p3 := fun hu => cl502 hu
    let p4 := of_not_ne (fun hu => cl162 p2 hu p3)
    cl398 p1 p4
  have cl669 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl316 a0 hu
    cl666 p0
  have cl672 : col 24 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl666 hu)
    let p1 := of_not_ne (fun hu => cl600 hu)
    let p2 := fun hu => cl621 hu
    cl558 p0 p1 p2 a0
  have cl674 : col 16 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl669 hu
    let p1 := fun hu => cl647 hu
    cl66 p0 p1 a0
  have cl678 : False := 
    let p0 := of_not_ne (fun hu => cl674 hu)
    let p1 := of_not_ne (fun hu => cl672 hu)
    cl315 p0 p1
  exact cl678
