import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27504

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

end PEqualNP.Outside.L_lib_27504

open PEqualNP.Outside.L_lib_27504 in
theorem PEqualNP.Outside.L_lib_27504 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 8), (0, 26), (0, 27), (0, 41), (1, 5), (1, 26), (1, 34), (1, 41), (2, 5), (2, 31), (2, 34), (3, 19), (3, 28), (3, 34), (3, 37), (3, 40), (3, 41), (4, 8), (4, 14), (4, 25), (4, 26), (5, 29), (5, 36), (6, 7), (6, 22), (6, 24), (6, 30), (7, 15), (7, 31), (8, 31), (9, 14), (9, 22), (9, 25), (9, 30), (10, 16), (10, 27), (10, 40), (10, 41), (11, 15), (11, 19), (11, 33), (11, 40), (12, 13), (12, 24), (12, 30), (12, 38), (13, 21), (13, 32), (13, 39), (14, 31), (15, 18), (15, 24), (16, 20), (16, 31), (17, 21), (17, 29), (17, 32), (17, 36), (18, 19), (18, 31), (19, 23), (20, 33), (20, 35), (20, 40), (21, 25), (21, 30), (22, 31), (23, 31), (23, 34), (24, 33), (25, 29), (26, 29), (27, 31), (28, 37), (31, 32), (31, 35), (31, 36), (31, 39), (33, 38), (35, 38), (38, 39)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 3) (col0 28) (col0 n)
  have h : ∀ e ∈ [(0, 8), (0, 26), (0, 27), (0, 41), (1, 5), (1, 26), (1, 34), (1, 41), (2, 5), (2, 31), (2, 34), (3, 19), (3, 28), (3, 34), (3, 37), (3, 40), (3, 41), (4, 8), (4, 14), (4, 25), (4, 26), (5, 29), (5, 36), (6, 7), (6, 22), (6, 24), (6, 30), (7, 15), (7, 31), (8, 31), (9, 14), (9, 22), (9, 25), (9, 30), (10, 16), (10, 27), (10, 40), (10, 41), (11, 15), (11, 19), (11, 33), (11, 40), (12, 13), (12, 24), (12, 30), (12, 38), (13, 21), (13, 32), (13, 39), (14, 31), (15, 18), (15, 24), (16, 20), (16, 31), (17, 21), (17, 29), (17, 32), (17, 36), (18, 19), (18, 31), (19, 23), (20, 33), (20, 35), (20, 40), (21, 25), (21, 30), (22, 31), (23, 31), (23, 34), (24, 33), (25, 29), (26, 29), (27, 31), (28, 37), (31, 32), (31, 35), (31, 36), (31, 39), (33, 38), (35, 38), (38, 39)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 3) (col0 28) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 3 = 0 := perm_left (col0 3) (col0 28)
  have cv0 : col 28 = 1 := perm_right (col0 3) (col0 28) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨e13, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e74, h⟩ := peel h
  have ⟨e75, h⟩ := peel h
  have ⟨e76, h⟩ := peel h
  have ⟨e77, h⟩ := peel h
  have ⟨e78, h⟩ := peel h
  have ⟨e79, h⟩ := peel h
  have e80 := (peel h).1
  have cl0 : col 3 ≠ 0 → False := fun h => h cu0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl12 : col 2 = 0 → col 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl21 : col 4 = 1 → col 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl23 : col 5 = 0 → col 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl24 : col 5 = 0 → col 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl25 : col 5 = 1 → col 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl27 : col 6 = 0 → col 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl28 : col 6 = 0 → col 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl39 : col 9 = 0 → col 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl40 : col 9 = 0 → col 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl41 : col 9 = 1 → col 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl48 : col 11 = 0 → col 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl51 : col 12 = 0 → col 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl53 : col 12 = 1 → col 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl55 : col 13 = 0 → col 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl56 : col 13 = 0 → col 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl57 : col 13 = 1 → col 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl63 : col 15 = 0 → col 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl77 : col 18 = 1 → col 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl87 : col 21 = 0 → col 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl88 : col 21 = 0 → col 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl93 : col 22 = 1 → col 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl101 : col 24 = 1 → col 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl105 : col 25 = 1 → col 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl107 : col 26 = 0 → col 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl119 : col 29 = 0 → col 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl120 : col 29 = 0 → col 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl121 : col 29 = 1 → col 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl123 : col 30 = 0 → col 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl124 : col 30 = 0 → col 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl125 : col 30 = 1 → col 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl127 : col 31 = 0 → col 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl129 : col 31 = 1 → col 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl133 : col 32 = 1 → col 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl135 : col 33 = 0 → col 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl143 : col 35 = 0 → col 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl145 : col 35 = 1 → col 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl155 : col 38 = 0 → col 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 0 = 0 → col 8 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl171 : col 0 = 1 → col 8 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl172 : col 0 = 2 → col 8 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl173 : col 0 = 0 → col 26 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl174 : col 0 = 1 → col 26 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl175 : col 0 = 2 → col 26 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl176 : col 0 = 0 → col 27 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl177 : col 0 = 1 → col 27 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl178 : col 0 = 2 → col 27 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl180 : col 0 = 1 → col 41 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl181 : col 0 = 2 → col 41 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl182 : col 1 = 0 → col 5 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl183 : col 1 = 1 → col 5 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl184 : col 1 = 2 → col 5 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl185 : col 1 = 0 → col 26 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl186 : col 1 = 1 → col 26 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl187 : col 1 = 2 → col 26 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl189 : col 1 = 1 → col 34 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl190 : col 1 = 2 → col 34 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl192 : col 1 = 1 → col 41 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl193 : col 1 = 2 → col 41 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl194 : col 2 = 0 → col 5 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl195 : col 2 = 1 → col 5 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl196 : col 2 = 2 → col 5 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl197 : col 2 = 0 → col 31 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl198 : col 2 = 1 → col 31 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl199 : col 2 = 2 → col 31 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl201 : col 2 = 1 → col 34 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl202 : col 2 = 2 → col 34 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl203 : col 3 = 0 → col 19 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl209 : col 3 = 0 → col 34 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl215 : col 3 = 0 → col 40 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl218 : col 3 = 0 → col 41 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl221 : col 4 = 0 → col 8 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl222 : col 4 = 1 → col 8 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl223 : col 4 = 2 → col 8 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl224 : col 4 = 0 → col 14 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl225 : col 4 = 1 → col 14 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl226 : col 4 = 2 → col 14 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl227 : col 4 = 0 → col 25 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl228 : col 4 = 1 → col 25 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl229 : col 4 = 2 → col 25 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl230 : col 4 = 0 → col 26 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl231 : col 4 = 1 → col 26 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl232 : col 4 = 2 → col 26 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl233 : col 5 = 0 → col 29 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl234 : col 5 = 1 → col 29 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl235 : col 5 = 2 → col 29 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl236 : col 5 = 0 → col 36 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl237 : col 5 = 1 → col 36 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl238 : col 5 = 2 → col 36 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl239 : col 6 = 0 → col 7 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl240 : col 6 = 1 → col 7 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl241 : col 6 = 2 → col 7 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl242 : col 6 = 0 → col 22 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl243 : col 6 = 1 → col 22 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl244 : col 6 = 2 → col 22 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl245 : col 6 = 0 → col 24 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl246 : col 6 = 1 → col 24 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl247 : col 6 = 2 → col 24 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl248 : col 6 = 0 → col 30 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl249 : col 6 = 1 → col 30 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl250 : col 6 = 2 → col 30 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl251 : col 7 = 0 → col 15 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl252 : col 7 = 1 → col 15 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl253 : col 7 = 2 → col 15 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl254 : col 7 = 0 → col 31 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl255 : col 7 = 1 → col 31 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl256 : col 7 = 2 → col 31 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl257 : col 8 = 0 → col 31 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl258 : col 8 = 1 → col 31 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl259 : col 8 = 2 → col 31 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl260 : col 9 = 0 → col 14 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl261 : col 9 = 1 → col 14 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl262 : col 9 = 2 → col 14 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl263 : col 9 = 0 → col 22 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl264 : col 9 = 1 → col 22 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl265 : col 9 = 2 → col 22 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl266 : col 9 = 0 → col 25 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl267 : col 9 = 1 → col 25 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl268 : col 9 = 2 → col 25 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl269 : col 9 = 0 → col 30 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl270 : col 9 = 1 → col 30 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl271 : col 9 = 2 → col 30 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl272 : col 10 = 0 → col 16 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl273 : col 10 = 1 → col 16 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl274 : col 10 = 2 → col 16 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl275 : col 10 = 0 → col 27 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl276 : col 10 = 1 → col 27 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl277 : col 10 = 2 → col 27 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl279 : col 10 = 1 → col 40 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl280 : col 10 = 2 → col 40 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl282 : col 10 = 1 → col 41 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl283 : col 10 = 2 → col 41 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl284 : col 11 = 0 → col 15 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl285 : col 11 = 1 → col 15 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl286 : col 11 = 2 → col 15 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl288 : col 11 = 1 → col 19 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl289 : col 11 = 2 → col 19 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl290 : col 11 = 0 → col 33 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl291 : col 11 = 1 → col 33 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl292 : col 11 = 2 → col 33 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl294 : col 11 = 1 → col 40 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl295 : col 11 = 2 → col 40 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl296 : col 12 = 0 → col 13 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl297 : col 12 = 1 → col 13 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl298 : col 12 = 2 → col 13 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl299 : col 12 = 0 → col 24 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl300 : col 12 = 1 → col 24 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl301 : col 12 = 2 → col 24 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl302 : col 12 = 0 → col 30 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl303 : col 12 = 1 → col 30 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl304 : col 12 = 2 → col 30 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl305 : col 12 = 0 → col 38 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl306 : col 12 = 1 → col 38 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl307 : col 12 = 2 → col 38 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl308 : col 13 = 0 → col 21 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl309 : col 13 = 1 → col 21 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl310 : col 13 = 2 → col 21 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl311 : col 13 = 0 → col 32 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl312 : col 13 = 1 → col 32 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl313 : col 13 = 2 → col 32 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl314 : col 13 = 0 → col 39 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl315 : col 13 = 1 → col 39 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl316 : col 13 = 2 → col 39 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl317 : col 14 = 0 → col 31 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl318 : col 14 = 1 → col 31 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl319 : col 14 = 2 → col 31 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl320 : col 15 = 0 → col 18 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl321 : col 15 = 1 → col 18 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl322 : col 15 = 2 → col 18 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl323 : col 15 = 0 → col 24 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl324 : col 15 = 1 → col 24 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl325 : col 15 = 2 → col 24 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl326 : col 16 = 0 → col 20 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl327 : col 16 = 1 → col 20 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl328 : col 16 = 2 → col 20 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl329 : col 16 = 0 → col 31 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl330 : col 16 = 1 → col 31 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl331 : col 16 = 2 → col 31 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl332 : col 17 = 0 → col 21 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl333 : col 17 = 1 → col 21 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl334 : col 17 = 2 → col 21 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl335 : col 17 = 0 → col 29 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl336 : col 17 = 1 → col 29 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl337 : col 17 = 2 → col 29 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl338 : col 17 = 0 → col 32 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl339 : col 17 = 1 → col 32 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl340 : col 17 = 2 → col 32 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl341 : col 17 = 0 → col 36 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl342 : col 17 = 1 → col 36 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl343 : col 17 = 2 → col 36 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl345 : col 18 = 1 → col 19 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl346 : col 18 = 2 → col 19 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl347 : col 18 = 0 → col 31 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl348 : col 18 = 1 → col 31 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl349 : col 18 = 2 → col 31 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl351 : col 19 = 1 → col 23 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl352 : col 19 = 2 → col 23 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl353 : col 20 = 0 → col 33 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl354 : col 20 = 1 → col 33 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl355 : col 20 = 2 → col 33 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl356 : col 20 = 0 → col 35 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl357 : col 20 = 1 → col 35 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl358 : col 20 = 2 → col 35 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl360 : col 20 = 1 → col 40 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl361 : col 20 = 2 → col 40 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl362 : col 21 = 0 → col 25 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl363 : col 21 = 1 → col 25 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl364 : col 21 = 2 → col 25 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl365 : col 21 = 0 → col 30 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl366 : col 21 = 1 → col 30 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl367 : col 21 = 2 → col 30 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl368 : col 22 = 0 → col 31 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl369 : col 22 = 1 → col 31 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl370 : col 22 = 2 → col 31 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl371 : col 23 = 0 → col 31 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl372 : col 23 = 1 → col 31 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl375 : col 23 = 1 → col 34 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl376 : col 23 = 2 → col 34 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl377 : col 24 = 0 → col 33 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl378 : col 24 = 1 → col 33 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl379 : col 24 = 2 → col 33 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl380 : col 25 = 0 → col 29 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl381 : col 25 = 1 → col 29 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl382 : col 25 = 2 → col 29 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl383 : col 26 = 0 → col 29 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl384 : col 26 = 1 → col 29 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl385 : col 26 = 2 → col 29 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl387 : col 27 = 1 → col 31 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl388 : col 27 = 2 → col 31 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl392 : col 31 = 0 → col 32 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl393 : col 31 = 1 → col 32 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl394 : col 31 = 2 → col 32 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl395 : col 31 = 0 → col 35 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl396 : col 31 = 1 → col 35 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl397 : col 31 = 2 → col 35 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl398 : col 31 = 0 → col 36 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl399 : col 31 = 1 → col 36 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl400 : col 31 = 2 → col 36 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl401 : col 31 = 0 → col 39 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl402 : col 31 = 1 → col 39 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl403 : col 31 = 2 → col 39 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl404 : col 33 = 0 → col 38 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl405 : col 33 = 1 → col 38 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl406 : col 33 = 2 → col 38 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl407 : col 35 = 0 → col 38 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl408 : col 35 = 1 → col 38 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl409 : col 35 = 2 → col 38 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl410 : col 38 = 0 → col 39 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl411 : col 38 = 1 → col 39 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl412 : col 38 = 2 → col 39 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl417 : col 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl203 p0 a0
  have cl418 : col 34 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl209 p0 a0
  have cl420 : col 40 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl215 p0 a0
  have cl421 : col 41 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl218 p0 a0
  have cl424 : col 15 = 0 → col 18 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl284 hu a0
    let p2 := of_not_ne (fun hu => cl46 p1 hu a2)
    let p3 := fun hu => cl288 p2 hu
    let p4 := fun hu => cl320 a0 hu
    let p5 := of_not_ne (fun hu => cl74 p4 a1 hu)
    let p6 := fun hu => cl346 p5 hu
    cl78 p0 p3 p6
  have cl425 : col 29 = 2 → col 9 ≠ 0 → col 26 ≠ 0 → col 14 ≠ 1 → col 8 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl385 hu a0
    let p1 := of_not_ne (fun hu => cl106 a2 hu p0)
    let p2 := fun hu => cl231 hu p1
    let p3 := fun hu => cl174 hu p1
    let p4 := of_not_ne (fun hu => cl2 hu p3 a5)
    let p5 := fun hu => cl170 p4 hu
    let p6 := of_not_ne (fun hu => cl34 p5 a4 hu)
    let p7 := fun hu => cl223 hu p6
    let p8 := of_not_ne (fun hu => cl18 hu p2 p7)
    let p9 := fun hu => cl227 p8 hu
    let p10 := fun hu => cl382 hu a0
    let p11 := of_not_ne (fun hu => cl102 p9 hu p10)
    let p12 := fun hu => cl267 hu p11
    let p13 := fun hu => cl224 p8 hu
    let p14 := of_not_ne (fun hu => cl58 p13 a3 hu)
    let p15 := fun hu => cl262 hu p14
    cl38 a1 p12 p15
  have cl426 : col 4 = 2 → col 26 ≠ 0 → col 8 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl223 a0 hu
    let p1 := of_not_ne (fun hu => cl34 hu a2 p0)
    let p2 := fun hu => cl170 hu p1
    let p3 := fun hu => cl232 a0 hu
    let p4 := of_not_ne (fun hu => cl106 a1 hu p3)
    let p5 := fun hu => cl174 hu p4
    cl2 p2 p5 a3
  have cl427 : col 30 = 0 → col 4 = 0 → col 26 ≠ 0 → col 29 ≠ 1 → col 14 ≠ 1 → col 8 ≠ 1 → col 17 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl365 hu a0
    let p1 := fun hu => cl269 hu a0
    let p2 := fun hu => cl425 hu p1 a2 a4 a5 a7
    let p3 := of_not_ne (fun hu => cl118 hu a3 p2)
    let p4 := fun hu => cl335 hu p3
    let p5 := of_not_ne (fun hu => cl70 p4 hu a6)
    let p6 := fun hu => cl333 p5 hu
    let p7 := of_not_ne (fun hu => cl86 p0 p6 hu)
    let p8 := fun hu => cl227 a1 hu
    let p9 := fun hu => cl224 a1 hu
    let p10 := of_not_ne (fun hu => cl58 p9 a4 hu)
    let p11 := fun hu => cl262 hu p10
    let p12 := of_not_ne (fun hu => cl38 p1 hu p11)
    let p13 := fun hu => cl267 p12 hu
    let p14 := of_not_ne (fun hu => cl102 p8 p13 hu)
    cl364 p7 p14
  have cl428 : col 4 = 0 → col 30 ≠ 2 → col 6 ≠ 0 → col 26 ≠ 0 → col 29 ≠ 1 → col 22 ≠ 1 → col 14 ≠ 1 → col 8 ≠ 1 → col 17 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl427 hu a0 a3 a4 a6 a7 a8 a9
    let p1 := of_not_ne (fun hu => cl122 p0 hu a1)
    let p2 := fun hu => cl270 hu p1
    let p3 := fun hu => cl224 a0 hu
    let p4 := of_not_ne (fun hu => cl58 p3 a6 hu)
    let p5 := fun hu => cl262 hu p4
    let p6 := of_not_ne (fun hu => cl38 hu p2 p5)
    let p7 := fun hu => cl263 p6 hu
    let p8 := fun hu => cl249 hu p1
    let p9 := of_not_ne (fun hu => cl26 a2 p8 hu)
    let p10 := fun hu => cl244 p9 hu
    cl90 p7 a5 p10
  have cl429 : col 24 = 0 → col 26 ≠ 0 → col 29 ≠ 1 → col 22 ≠ 1 → col 14 ≠ 1 → col 8 ≠ 1 → col 17 ≠ 2 → col 12 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl299 hu a0
    let p1 := of_not_ne (fun hu => cl50 p0 a7 hu)
    let p2 := fun hu => cl304 p1 hu
    let p3 := fun hu => cl245 hu a0
    let p4 := fun hu => cl428 hu p2 p3 a1 a2 a3 a4 a5 a6 a8
    let p5 := fun hu => cl426 hu a1 a5 a8
    let p6 := of_not_ne (fun hu => cl18 p4 hu p5)
    let p7 := fun hu => cl231 p6 hu
    let p8 := of_not_ne (fun hu => cl106 a1 p7 hu)
    let p9 := fun hu => cl385 p8 hu
    let p10 := of_not_ne (fun hu => cl118 hu a2 p9)
    let p11 := fun hu => cl335 hu p10
    let p12 := of_not_ne (fun hu => cl70 p11 hu a6)
    let p13 := fun hu => cl333 p12 hu
    let p14 := fun hu => cl380 hu p10
    let p15 := fun hu => cl228 p6 hu
    let p16 := of_not_ne (fun hu => cl102 p14 p15 hu)
    let p17 := fun hu => cl364 hu p16
    let p18 := of_not_ne (fun hu => cl86 hu p13 p17)
    let p19 := fun hu => cl365 p18 hu
    let p20 := of_not_ne (fun hu => cl122 p19 hu p2)
    let p21 := fun hu => cl270 hu p20
    let p22 := fun hu => cl268 hu p16
    let p23 := of_not_ne (fun hu => cl38 hu p21 p22)
    let p24 := fun hu => cl263 p23 hu
    let p25 := fun hu => cl249 hu p20
    let p26 := of_not_ne (fun hu => cl26 p3 p25 hu)
    let p27 := fun hu => cl244 p26 hu
    cl90 p24 a3 p27
  have cl430 : col 31 = 1 → col 24 ≠ 2 → col 2 ≠ 2 → col 36 = 2 → col 12 ≠ 1 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl198 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a2)
    let p2 := fun hu => cl194 p1 hu
    let p3 := fun hu => cl238 hu a3
    let p4 := of_not_ne (fun hu => cl22 p2 hu p3)
    let p5 := fun hu => cl234 p4 hu
    let p6 := fun hu => cl369 hu a0
    let p7 := fun hu => cl255 hu a0
    let p8 := fun hu => cl348 hu a0
    let p9 := fun hu => cl424 hu p8 a5
    let p10 := fun hu => cl183 hu p4
    let p11 := fun hu => cl193 hu a6
    let p12 := of_not_ne (fun hu => cl6 hu p10 p11)
    let p13 := fun hu => cl185 p12 hu
    let p14 := fun hu => cl318 hu a0
    let p15 := fun hu => cl258 hu a0
    let p16 := fun hu => cl343 hu a3
    let p17 := fun hu => cl181 hu a6
    let p18 := fun hu => cl429 hu p13 p5 p6 p14 p15 p16 a4 p17
    let p19 := of_not_ne (fun hu => cl98 p18 hu a1)
    let p20 := fun hu => cl324 hu p19
    let p21 := of_not_ne (fun hu => cl62 p9 p20 hu)
    let p22 := fun hu => cl253 hu p21
    let p23 := of_not_ne (fun hu => cl30 hu p7 p22)
    let p24 := fun hu => cl239 hu p23
    let p25 := fun hu => cl246 hu p19
    let p26 := of_not_ne (fun hu => cl26 p24 p25 hu)
    let p27 := fun hu => cl244 p26 hu
    let p28 := of_not_ne (fun hu => cl90 hu p6 p27)
    let p29 := fun hu => cl263 hu p28
    let p30 := fun hu => cl425 hu p29 p13 p14 p15 p17
    let p31 := of_not_ne (fun hu => cl118 hu p5 p30)
    let p32 := fun hu => cl335 hu p31
    let p33 := of_not_ne (fun hu => cl70 p32 hu p16)
    let p34 := fun hu => cl333 p33 hu
    let p35 := fun hu => cl380 hu p31
    let p36 := fun hu => cl250 p26 hu
    let p37 := fun hu => cl428 hu p36 p24 p13 p5 p6 p14 p15 p16 p17
    let p38 := fun hu => cl426 hu p13 p15 p17
    let p39 := of_not_ne (fun hu => cl18 p37 hu p38)
    let p40 := fun hu => cl228 p39 hu
    let p41 := of_not_ne (fun hu => cl102 p35 p40 hu)
    let p42 := fun hu => cl364 hu p41
    let p43 := of_not_ne (fun hu => cl86 hu p34 p42)
    let p44 := fun hu => cl365 p43 hu
    let p45 := fun hu => cl268 hu p41
    let p46 := of_not_ne (fun hu => cl38 p29 hu p45)
    let p47 := fun hu => cl270 p46 hu
    cl122 p44 p47 p36
  have cl431 : col 30 = 2 → col 21 ≠ 0 → col 12 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl304 hu a0
    let p1 := of_not_ne (fun hu => cl50 hu a2 p0)
    let p2 := fun hu => cl296 p1 hu
    let p3 := fun hu => cl367 hu a0
    let p4 := of_not_ne (fun hu => cl86 a1 hu p3)
    let p5 := fun hu => cl309 hu p4
    cl54 p2 p5 a3
  have cl432 : col 30 = 1 → col 9 ≠ 2 → col 21 ≠ 0 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl270 hu a0
    let p1 := of_not_ne (fun hu => cl38 hu p0 a1)
    let p2 := fun hu => cl266 p1 hu
    let p3 := fun hu => cl366 hu a0
    let p4 := of_not_ne (fun hu => cl86 a2 p3 hu)
    let p5 := fun hu => cl364 p4 hu
    cl102 p2 a3 p5
  have cl433 : col 6 = 1 → col 15 ≠ 1 → col 7 ≠ 0 → col 24 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl246 a0 hu
    let p1 := of_not_ne (fun hu => cl98 hu p0 a3)
    let p2 := fun hu => cl323 hu p1
    let p3 := fun hu => cl240 a0 hu
    let p4 := of_not_ne (fun hu => cl30 a2 p3 hu)
    let p5 := fun hu => cl253 p4 hu
    cl62 p2 a1 p5
  have cl434 : col 9 = 2 → col 25 ≠ 1 → col 4 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl268 a0 hu
    let p1 := of_not_ne (fun hu => cl102 hu a1 p0)
    let p2 := fun hu => cl227 hu p1
    let p3 := fun hu => cl262 a0 hu
    let p4 := of_not_ne (fun hu => cl58 a3 hu p3)
    let p5 := fun hu => cl225 hu p4
    cl18 p2 p5 a2
  have cl435 : col 26 = 2 → col 6 ≠ 1 → col 29 ≠ 0 → col 22 ≠ 0 → col 14 ≠ 0 → col 17 ≠ 2 → col 12 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl385 a0 hu
    let p1 := of_not_ne (fun hu => cl118 a2 hu p0)
    let p2 := fun hu => cl381 hu p1
    let p3 := fun hu => cl232 hu a0
    let p4 := fun hu => cl434 hu p2 p3 a4
    let p5 := fun hu => cl336 hu p1
    let p6 := of_not_ne (fun hu => cl70 hu p5 a5)
    let p7 := fun hu => cl332 p6 hu
    let p8 := fun hu => cl432 hu p4 p7 p2
    let p9 := fun hu => cl431 hu p7 a6 a7
    let p10 := of_not_ne (fun hu => cl122 hu p8 p9)
    let p11 := fun hu => cl269 hu p10
    let p12 := of_not_ne (fun hu => cl38 p11 hu p4)
    let p13 := fun hu => cl264 p12 hu
    let p14 := fun hu => cl248 hu p10
    let p15 := of_not_ne (fun hu => cl26 p14 a1 hu)
    let p16 := fun hu => cl244 p15 hu
    cl90 a3 p13 p16
  have cl436 : col 21 = 0 → col 25 ≠ 1 → col 29 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl332 hu a0
    let p1 := of_not_ne (fun hu => cl70 p0 hu a3)
    let p2 := fun hu => cl336 p1 hu
    let p3 := fun hu => cl362 a0 hu
    let p4 := of_not_ne (fun hu => cl102 p3 a1 hu)
    let p5 := fun hu => cl382 p4 hu
    cl118 a2 p2 p5
  have cl437 : col 24 ≠ 2 → col 34 = 2 → col 36 = 2 → col 12 ≠ 1 → col 39 = 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl202 hu a1
    let p1 := fun hu => cl430 hu a0 p0 a2 a3 a5 a6
    let p2 := fun hu => cl400 hu a2
    let p3 := of_not_ne (fun hu => cl126 hu p1 p2)
    let p4 := fun hu => cl368 hu p3
    let p5 := fun hu => cl197 hu p3
    let p6 := of_not_ne (fun hu => cl10 p5 hu p0)
    let p7 := fun hu => cl195 p6 hu
    let p8 := fun hu => cl238 hu a2
    let p9 := of_not_ne (fun hu => cl22 hu p7 p8)
    let p10 := fun hu => cl182 hu p9
    let p11 := fun hu => cl190 hu a1
    let p12 := of_not_ne (fun hu => cl6 p10 hu p11)
    let p13 := fun hu => cl186 p12 hu
    let p14 := fun hu => cl347 hu p3
    let p15 := fun hu => cl417 hu
    let p16 := fun hu => cl371 hu p3
    let p17 := fun hu => cl376 hu a1
    let p18 := of_not_ne (fun hu => cl94 p16 hu p17)
    let p19 := fun hu => cl351 hu p18
    let p20 := of_not_ne (fun hu => cl78 p15 p19 hu)
    let p21 := fun hu => cl346 hu p20
    let p22 := of_not_ne (fun hu => cl74 p14 hu p21)
    let p23 := fun hu => cl321 hu p22
    let p24 := fun hu => cl254 hu p3
    let p25 := fun hu => cl433 hu p23 p24 a0
    let p26 := fun hu => cl233 p9 hu
    let p27 := fun hu => cl317 hu p3
    let p28 := fun hu => cl343 hu a2
    let p29 := fun hu => cl316 hu a4
    let p30 := fun hu => cl435 hu p25 p26 p4 p27 p28 a3 p29
    let p31 := of_not_ne (fun hu => cl106 hu p13 p30)
    let p32 := fun hu => cl230 hu p31
    let p33 := fun hu => cl257 hu p3
    let p34 := fun hu => cl173 hu p31
    let p35 := fun hu => cl181 hu a6
    let p36 := of_not_ne (fun hu => cl2 p34 hu p35)
    let p37 := fun hu => cl171 p36 hu
    let p38 := of_not_ne (fun hu => cl34 p33 p37 hu)
    let p39 := fun hu => cl223 hu p38
    let p40 := of_not_ne (fun hu => cl18 p32 hu p39)
    let p41 := fun hu => cl228 p40 hu
    let p42 := fun hu => cl434 hu p41 p39 p27
    let p43 := fun hu => cl436 hu p41 p26 p28
    let p44 := fun hu => cl432 hu p42 p43 p41
    let p45 := fun hu => cl431 hu p43 a3 p29
    let p46 := of_not_ne (fun hu => cl122 hu p44 p45)
    let p47 := fun hu => cl269 hu p46
    let p48 := of_not_ne (fun hu => cl38 p47 hu p42)
    let p49 := fun hu => cl264 p48 hu
    let p50 := fun hu => cl248 hu p46
    let p51 := of_not_ne (fun hu => cl26 p50 p25 hu)
    let p52 := fun hu => cl244 p51 hu
    cl90 p4 p49 p52
  have cl438 : col 25 ≠ 1 → col 26 ≠ 1 → col 29 ≠ 0 → col 22 ≠ 0 → col 14 ≠ 0 → col 8 ≠ 0 → col 30 ≠ 0 → col 17 ≠ 2 → col 12 ≠ 1 → col 13 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl436 hu a0 a2 a7
    let p1 := fun hu => cl431 hu p0 a8 a9
    let p2 := of_not_ne (fun hu => cl122 a6 hu p1)
    let p3 := fun hu => cl249 hu p2
    let p4 := fun hu => cl435 hu p3 a2 a3 a4 a7 a8 a9
    let p5 := of_not_ne (fun hu => cl106 hu a1 p4)
    let p6 := fun hu => cl173 hu p5
    let p7 := of_not_ne (fun hu => cl2 p6 hu a10)
    let p8 := of_not_ne (fun hu => cl432 p2 hu p0 a0)
    let p9 := of_not_ne (fun hu => cl434 p8 a0 hu a4)
    let p10 := fun hu => cl223 p9 hu
    let p11 := of_not_ne (fun hu => cl34 a5 hu p10)
    cl171 p7 p11
  have cl439 : col 26 ≠ 1 → col 29 ≠ 0 → col 0 ≠ 2 → col 22 ≠ 0 → col 14 ≠ 0 → col 8 ≠ 0 → col 30 ≠ 0 → col 17 ≠ 2 → col 12 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl438 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a2)
    let p1 := fun hu => cl381 p0 hu
    let p2 := of_not_ne (fun hu => cl118 a1 p1 hu)
    let p3 := fun hu => cl385 hu p2
    let p4 := of_not_ne (fun hu => cl106 hu a0 p3)
    let p5 := fun hu => cl173 hu p4
    let p6 := of_not_ne (fun hu => cl2 p5 hu a2)
    let p7 := fun hu => cl171 p6 hu
    let p8 := fun hu => cl230 hu p4
    let p9 := fun hu => cl228 hu p0
    let p10 := of_not_ne (fun hu => cl18 p8 p9 hu)
    let p11 := fun hu => cl223 p10 hu
    cl34 a5 p7 p11
  have cl440 : col 34 = 2 → col 36 = 2 → col 38 = 1 → col 39 = 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl405 hu a2
    let p1 := fun hu => cl306 hu a2
    let p2 := of_not_ne (fun hu => cl437 hu a0 a1 p1 a3 a4 a5)
    let p3 := fun hu => cl379 p2 hu
    let p4 := of_not_ne (fun hu => cl134 hu p0 p3)
    let p5 := fun hu => cl290 hu p4
    let p6 := of_not_ne (fun hu => cl46 p5 hu a4)
    let p7 := fun hu => cl285 p6 hu
    let p8 := fun hu => cl325 hu p2
    let p9 := of_not_ne (fun hu => cl62 hu p7 p8)
    let p10 := of_not_ne (fun hu => cl424 p9 hu a4)
    let p11 := fun hu => cl348 p10 hu
    let p12 := fun hu => cl400 hu a1
    let p13 := of_not_ne (fun hu => cl126 hu p11 p12)
    let p14 := fun hu => cl197 hu p13
    let p15 := fun hu => cl202 hu a0
    let p16 := of_not_ne (fun hu => cl10 p14 hu p15)
    let p17 := fun hu => cl195 p16 hu
    let p18 := fun hu => cl238 hu a1
    let p19 := of_not_ne (fun hu => cl22 hu p17 p18)
    let p20 := fun hu => cl182 hu p19
    let p21 := fun hu => cl190 hu a0
    let p22 := of_not_ne (fun hu => cl6 p20 hu p21)
    let p23 := fun hu => cl233 p19 hu
    let p24 := fun hu => cl181 hu a5
    let p25 := fun hu => cl368 hu p13
    let p26 := fun hu => cl317 hu p13
    let p27 := fun hu => cl257 hu p13
    let p28 := fun hu => cl301 hu p2
    let p29 := of_not_ne (fun hu => cl50 hu p1 p28)
    let p30 := fun hu => cl302 p29 hu
    let p31 := fun hu => cl343 hu a1
    let p32 := fun hu => cl316 hu a3
    let p33 := of_not_ne (fun hu => cl439 hu p23 p24 p25 p26 p27 p30 p31 p1 p32)
    cl186 p22 p33
  have cl441 : col 31 = 0 → col 30 ≠ 0 → col 23 ≠ 1 → col 38 = 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl371 hu a0
    let p2 := of_not_ne (fun hu => cl94 p1 a2 hu)
    let p3 := fun hu => cl352 hu p2
    let p4 := of_not_ne (fun hu => cl78 p0 hu p3)
    let p5 := fun hu => cl345 hu p4
    let p6 := fun hu => cl424 hu p5 a4
    let p7 := fun hu => cl347 hu a0
    let p8 := of_not_ne (fun hu => cl74 p7 p5 hu)
    let p9 := fun hu => cl322 hu p8
    let p10 := of_not_ne (fun hu => cl62 p6 hu p9)
    let p11 := fun hu => cl324 p10 hu
    let p12 := fun hu => cl288 hu p4
    let p13 := of_not_ne (fun hu => cl46 hu p12 a4)
    let p14 := fun hu => cl290 p13 hu
    let p15 := fun hu => cl405 hu a3
    let p16 := of_not_ne (fun hu => cl134 p14 p15 hu)
    let p17 := fun hu => cl379 hu p16
    let p18 := of_not_ne (fun hu => cl98 hu p11 p17)
    let p19 := fun hu => cl245 hu p18
    let p20 := fun hu => cl254 hu a0
    let p21 := fun hu => cl252 hu p10
    let p22 := of_not_ne (fun hu => cl30 p20 p21 hu)
    let p23 := fun hu => cl241 hu p22
    let p24 := of_not_ne (fun hu => cl26 p19 hu p23)
    let p25 := fun hu => cl249 p24 hu
    let p26 := fun hu => cl299 hu p18
    let p27 := fun hu => cl306 hu a3
    let p28 := of_not_ne (fun hu => cl50 p26 p27 hu)
    let p29 := fun hu => cl304 p28 hu
    cl122 a1 p25 p29
  have cl443 : col 24 = 1 → col 6 ≠ 2 → col 15 ≠ 0 → col 7 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl246 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu p0 a1)
    let p2 := fun hu => cl239 p1 hu
    let p3 := fun hu => cl324 hu a0
    let p4 := of_not_ne (fun hu => cl62 a2 p3 hu)
    let p5 := fun hu => cl253 hu p4
    cl30 p2 a3 p5
  have cl444 : col 24 = 2 → col 15 ≠ 0 → col 33 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl379 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu a2 p0)
    let p2 := fun hu => cl290 hu p1
    let p3 := fun hu => cl325 hu a0
    let p4 := of_not_ne (fun hu => cl62 a1 hu p3)
    let p5 := fun hu => cl285 hu p4
    cl46 p2 p5 a3
  have cl445 : col 31 = 1 → col 29 = 2 → col 29 ≠ 1 → col 26 ≠ 0 → col 17 ≠ 2 → col 38 = 1 → col 11 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl369 hu a0
    let p1 := fun hu => cl318 hu a0
    let p2 := fun hu => cl258 hu a0
    let p3 := fun hu => cl306 hu a5
    let p4 := fun hu => cl429 hu a3 a2 p0 p1 p2 a4 p3 a7
    let p5 := fun hu => cl348 hu a0
    let p6 := fun hu => cl424 hu p5 a6
    let p7 := fun hu => cl405 hu a5
    let p8 := fun hu => cl444 hu p6 p7 a6
    let p9 := of_not_ne (fun hu => cl98 p4 hu p8)
    let p10 := fun hu => cl255 hu a0
    let p11 := of_not_ne (fun hu => cl443 p9 hu p6 p10)
    let p12 := of_not_ne (fun hu => cl425 a1 hu a3 p1 p2 a7)
    let p13 := fun hu => cl263 p12 hu
    let p14 := of_not_ne (fun hu => cl90 p13 p0 hu)
    cl244 p11 p14
  have cl446 : col 29 = 2 → col 29 ≠ 1 → col 26 ≠ 0 → col 23 ≠ 1 → col 17 ≠ 2 → col 38 = 1 → col 31 ≠ 2 → col 11 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl445 hu a0 a1 a2 a4 a5 a7 a8
    let p1 := of_not_ne (fun hu => cl126 hu p0 a6)
    let p2 := of_not_ne (fun hu => cl441 p1 hu a3 a5 a7)
    let p3 := fun hu => cl269 hu p2
    let p4 := fun hu => cl368 hu p1
    let p5 := fun hu => cl248 hu p2
    let p6 := fun hu => cl254 hu p1
    let p7 := fun hu => cl417 hu
    let p8 := fun hu => cl371 hu p1
    let p9 := of_not_ne (fun hu => cl94 p8 a3 hu)
    let p10 := fun hu => cl352 hu p9
    let p11 := of_not_ne (fun hu => cl78 p7 hu p10)
    let p12 := fun hu => cl345 hu p11
    let p13 := fun hu => cl424 hu p12 a7
    let p14 := fun hu => cl347 hu p1
    let p15 := of_not_ne (fun hu => cl74 p14 p12 hu)
    let p16 := fun hu => cl322 hu p15
    let p17 := of_not_ne (fun hu => cl62 p13 hu p16)
    let p18 := fun hu => cl252 hu p17
    let p19 := of_not_ne (fun hu => cl30 p6 p18 hu)
    let p20 := fun hu => cl241 hu p19
    let p21 := of_not_ne (fun hu => cl26 p5 hu p20)
    let p22 := fun hu => cl243 p21 hu
    let p23 := of_not_ne (fun hu => cl90 p4 p22 hu)
    let p24 := fun hu => cl265 hu p23
    let p25 := of_not_ne (fun hu => cl38 p3 hu p24)
    let p26 := fun hu => cl267 p25 hu
    let p27 := fun hu => cl382 hu a0
    let p28 := of_not_ne (fun hu => cl102 hu p26 p27)
    let p29 := fun hu => cl227 hu p28
    let p30 := fun hu => cl385 hu a0
    let p31 := of_not_ne (fun hu => cl106 a2 hu p30)
    let p32 := fun hu => cl231 hu p31
    let p33 := fun hu => cl317 hu p1
    let p34 := fun hu => cl261 p25 hu
    let p35 := of_not_ne (fun hu => cl58 p33 p34 hu)
    let p36 := fun hu => cl226 hu p35
    cl18 p29 p32 p36
  have cl447 : col 31 = 0 → col 7 ≠ 1 → col 21 ≠ 1 → col 25 ≠ 0 → col 23 ≠ 1 → col 38 = 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl441 a0 hu a4 a5 a6)
    let p1 := fun hu => cl269 hu p0
    let p2 := fun hu => cl365 hu p0
    let p3 := of_not_ne (fun hu => cl86 p2 a2 hu)
    let p4 := fun hu => cl364 p3 hu
    let p5 := of_not_ne (fun hu => cl102 a3 hu p4)
    let p6 := fun hu => cl267 hu p5
    let p7 := fun hu => cl368 hu a0
    let p8 := fun hu => cl248 hu p0
    let p9 := fun hu => cl254 hu a0
    let p10 := of_not_ne (fun hu => cl30 p9 a1 hu)
    let p11 := fun hu => cl241 hu p10
    let p12 := of_not_ne (fun hu => cl26 p8 hu p11)
    let p13 := fun hu => cl243 p12 hu
    let p14 := of_not_ne (fun hu => cl90 p7 p13 hu)
    let p15 := fun hu => cl265 hu p14
    cl38 p1 p6 p15
  have cl448 : col 7 ≠ 1 → col 15 ≠ 0 → col 29 ≠ 1 → col 26 ≠ 0 → col 23 ≠ 1 → col 17 ≠ 2 → col 38 = 1 → col 31 ≠ 2 → col 11 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl446 hu a2 a3 a4 a5 a6 a7 a8 a9
    let p1 := of_not_ne (fun hu => cl118 hu a2 p0)
    let p2 := fun hu => cl335 hu p1
    let p3 := of_not_ne (fun hu => cl70 p2 hu a5)
    let p4 := fun hu => cl333 p3 hu
    let p5 := fun hu => cl380 hu p1
    let p6 := fun hu => cl447 hu a0 p4 p5 a4 a6 a8
    let p7 := of_not_ne (fun hu => cl126 p6 hu a7)
    let p8 := fun hu => cl369 hu p7
    let p9 := fun hu => cl318 hu p7
    let p10 := fun hu => cl258 hu p7
    let p11 := fun hu => cl306 hu a6
    let p12 := fun hu => cl429 hu a3 a2 p8 p9 p10 a5 p11 a9
    let p13 := fun hu => cl405 hu a6
    let p14 := fun hu => cl444 hu a1 p13 a8
    let p15 := of_not_ne (fun hu => cl98 p12 hu p14)
    let p16 := of_not_ne (fun hu => cl443 p15 hu a1 a0)
    let p17 := fun hu => cl250 p16 hu
    let p18 := fun hu => cl28 hu p16
    let p19 := fun hu => cl428 hu p17 p18 a3 a2 p8 p9 p10 a5 a9
    let p20 := fun hu => cl426 hu a3 p10 a9
    let p21 := of_not_ne (fun hu => cl18 p19 hu p20)
    let p22 := fun hu => cl228 p21 hu
    let p23 := of_not_ne (fun hu => cl102 p5 p22 hu)
    let p24 := fun hu => cl364 hu p23
    let p25 := of_not_ne (fun hu => cl86 hu p4 p24)
    let p26 := fun hu => cl365 p25 hu
    let p27 := fun hu => cl244 p16 hu
    let p28 := of_not_ne (fun hu => cl90 hu p8 p27)
    let p29 := fun hu => cl263 hu p28
    let p30 := fun hu => cl268 hu p23
    let p31 := of_not_ne (fun hu => cl38 p29 hu p30)
    let p32 := fun hu => cl270 p31 hu
    cl122 p26 p32 p17
  have cl449 : col 18 ≠ 1 → col 29 ≠ 1 → col 26 ≠ 0 → col 23 ≠ 1 → col 17 ≠ 2 → col 38 = 1 → col 31 ≠ 2 → col 11 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl424 hu a0 a7
    let p1 := of_not_ne (fun hu => cl448 hu p0 a1 a2 a3 a4 a5 a6 a7 a8)
    let p2 := fun hu => cl255 p1 hu
    let p3 := of_not_ne (fun hu => cl126 hu p2 a6)
    let p4 := fun hu => cl347 hu p3
    let p5 := fun hu => cl252 p1 hu
    let p6 := of_not_ne (fun hu => cl62 p0 p5 hu)
    let p7 := fun hu => cl322 p6 hu
    cl74 p4 a0 p7
  have cl450 : col 29 ≠ 1 → col 26 ≠ 0 → col 0 ≠ 2 → col 23 ≠ 1 → col 17 ≠ 2 → col 38 = 1 → col 31 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl449 hu a0 a1 a3 a4 a5 a6 a7 a2)
    let p1 := fun hu => cl348 p0 hu
    let p2 := of_not_ne (fun hu => cl126 hu p1 a6)
    let p3 := fun hu => cl371 hu p2
    let p4 := fun hu => cl417 hu
    let p5 := fun hu => cl345 p0 hu
    let p6 := of_not_ne (fun hu => cl78 p4 p5 hu)
    let p7 := fun hu => cl352 p6 hu
    cl94 p3 a3 p7
  have cl451 : col 36 = 2 → col 38 = 1 → col 39 = 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl440 hu a0 a1 a2 a3 a4
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := fun hu => cl189 hu p2
    let p4 := fun hu => cl193 hu a4
    let p5 := of_not_ne (fun hu => cl6 hu p3 p4)
    let p6 := fun hu => cl182 p5 hu
    let p7 := fun hu => cl238 hu a0
    let p8 := of_not_ne (fun hu => cl22 p6 hu p7)
    let p9 := fun hu => cl185 p5 hu
    let p10 := fun hu => cl181 hu a4
    let p11 := fun hu => cl375 hu p2
    let p12 := fun hu => cl343 hu a0
    let p13 := fun hu => cl400 hu a0
    let p14 := of_not_ne (fun hu => cl450 hu p9 p10 p11 p12 a1 p13 a3)
    cl234 p8 p14
  have cl452 : col 29 = 1 → col 17 ≠ 2 → col 23 ≠ 1 → col 36 ≠ 2 → col 31 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl336 hu a0
    let p2 := of_not_ne (fun hu => cl70 hu p1 a1)
    let p3 := fun hu => cl341 p2 hu
    let p4 := of_not_ne (fun hu => cl146 p3 hu a3)
    let p5 := fun hu => cl399 hu p4
    let p6 := of_not_ne (fun hu => cl126 hu p5 a4)
    let p7 := fun hu => cl371 hu p6
    let p8 := of_not_ne (fun hu => cl94 p7 a2 hu)
    let p9 := fun hu => cl376 p8 hu
    let p10 := of_not_ne (fun hu => cl138 p0 hu p9)
    let p11 := fun hu => cl189 hu p10
    let p12 := of_not_ne (fun hu => cl6 hu p11 a5)
    let p13 := fun hu => cl182 p12 hu
    let p14 := fun hu => cl234 hu a0
    let p15 := fun hu => cl197 hu p6
    let p16 := fun hu => cl201 hu p10
    let p17 := of_not_ne (fun hu => cl10 p15 p16 hu)
    let p18 := fun hu => cl196 p17 hu
    cl22 p13 p14 p18
  have cl453 : col 17 ≠ 2 → col 23 ≠ 1 → col 36 ≠ 2 → col 38 = 1 → col 31 ≠ 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl193 hu a6
    let p2 := fun hu => cl452 hu a0 a1 a2 a4 p1
    let p3 := fun hu => cl181 hu a6
    let p4 := of_not_ne (fun hu => cl450 p2 hu p3 a1 a0 a3 a4 a5)
    let p5 := fun hu => cl185 hu p4
    let p6 := of_not_ne (fun hu => cl6 p5 hu p1)
    let p7 := fun hu => cl189 p6 hu
    let p8 := of_not_ne (fun hu => cl138 p0 p7 hu)
    let p9 := fun hu => cl376 hu p8
    let p10 := of_not_ne (fun hu => cl94 hu a1 p9)
    let p11 := fun hu => cl371 p10 hu
    let p12 := fun hu => cl183 p6 hu
    let p13 := fun hu => cl383 p4 hu
    let p14 := of_not_ne (fun hu => cl118 p13 p2 hu)
    let p15 := fun hu => cl235 hu p14
    let p16 := of_not_ne (fun hu => cl22 hu p12 p15)
    let p17 := fun hu => cl194 hu p16
    let p18 := fun hu => cl202 hu p8
    let p19 := of_not_ne (fun hu => cl10 p17 hu p18)
    let p20 := fun hu => cl198 p19 hu
    cl126 p11 p20 a4
  have cl454 : col 24 = 0 → col 9 ≠ 2 → col 30 ≠ 0 → col 22 ≠ 1 → col 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl299 hu a0
    let p1 := of_not_ne (fun hu => cl50 p0 a4 hu)
    let p2 := fun hu => cl304 p1 hu
    let p3 := of_not_ne (fun hu => cl122 a2 hu p2)
    let p4 := fun hu => cl270 hu p3
    let p5 := of_not_ne (fun hu => cl38 hu p4 a1)
    let p6 := fun hu => cl263 p5 hu
    let p7 := fun hu => cl245 hu a0
    let p8 := fun hu => cl249 hu p3
    let p9 := of_not_ne (fun hu => cl26 p7 p8 hu)
    let p10 := fun hu => cl244 p9 hu
    cl90 p6 a3 p10
  have cl455 : col 26 = 0 → col 32 ≠ 2 → col 29 ≠ 2 → col 21 ≠ 2 → col 23 ≠ 1 → col 38 = 1 → col 39 = 2 → col 11 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl185 hu a0
    let p2 := of_not_ne (fun hu => cl6 p1 hu a8)
    let p3 := fun hu => cl189 p2 hu
    let p4 := of_not_ne (fun hu => cl138 p0 p3 hu)
    let p5 := fun hu => cl376 hu p4
    let p6 := of_not_ne (fun hu => cl94 hu a4 p5)
    let p7 := fun hu => cl371 p6 hu
    let p8 := fun hu => cl403 hu a6
    let p9 := of_not_ne (fun hu => cl126 p7 hu p8)
    let p10 := fun hu => cl369 hu p9
    let p11 := fun hu => cl393 p9 hu
    let p12 := of_not_ne (fun hu => cl130 hu p11 a1)
    let p13 := fun hu => cl311 hu p12
    let p14 := fun hu => cl316 hu a6
    let p15 := of_not_ne (fun hu => cl54 p13 hu p14)
    let p16 := fun hu => cl309 p15 hu
    let p17 := of_not_ne (fun hu => cl86 hu p16 a3)
    let p18 := fun hu => cl362 p17 hu
    let p19 := fun hu => cl383 a0 hu
    let p20 := of_not_ne (fun hu => cl118 p19 hu a2)
    let p21 := fun hu => cl381 hu p20
    let p22 := of_not_ne (fun hu => cl102 p18 p21 hu)
    let p23 := fun hu => cl268 hu p22
    let p24 := fun hu => cl365 p17 hu
    let p25 := fun hu => cl306 hu a5
    let p26 := fun hu => cl454 hu p23 p24 p10 p25
    let p27 := fun hu => cl348 hu p9
    let p28 := fun hu => cl424 hu p27 a7
    let p29 := fun hu => cl405 hu a5
    let p30 := fun hu => cl444 hu p28 p29 a7
    let p31 := of_not_ne (fun hu => cl98 p26 hu p30)
    let p32 := fun hu => cl255 hu p9
    let p33 := of_not_ne (fun hu => cl443 p31 hu p28 p32)
    let p34 := fun hu => cl244 p33 hu
    let p35 := of_not_ne (fun hu => cl90 hu p10 p34)
    let p36 := fun hu => cl263 hu p35
    let p37 := fun hu => cl250 p33 hu
    let p38 := of_not_ne (fun hu => cl122 p24 hu p37)
    let p39 := fun hu => cl270 hu p38
    cl38 p36 p39 p23
  have cl456 : col 9 = 2 → col 25 ≠ 0 → col 4 ≠ 2 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl262 a0 hu
    let p1 := of_not_ne (fun hu => cl58 hu a3 p0)
    let p2 := fun hu => cl224 hu p1
    let p3 := fun hu => cl268 a0 hu
    let p4 := of_not_ne (fun hu => cl102 a1 hu p3)
    let p5 := fun hu => cl228 hu p4
    cl18 p2 p5 a2
  have cl457 : col 31 = 1 → col 26 ≠ 0 → col 32 ≠ 2 → col 21 ≠ 2 → col 38 = 1 → col 13 ≠ 2 → col 11 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl369 hu a0
    let p1 := fun hu => cl393 a0 hu
    let p2 := of_not_ne (fun hu => cl130 hu p1 a2)
    let p3 := fun hu => cl311 hu p2
    let p4 := of_not_ne (fun hu => cl54 p3 hu a5)
    let p5 := fun hu => cl309 p4 hu
    let p6 := of_not_ne (fun hu => cl86 hu p5 a3)
    let p7 := fun hu => cl362 p6 hu
    let p8 := fun hu => cl258 hu a0
    let p9 := fun hu => cl426 hu a1 p8 a7
    let p10 := fun hu => cl318 hu a0
    let p11 := fun hu => cl456 hu p7 p9 p10
    let p12 := fun hu => cl365 p6 hu
    let p13 := fun hu => cl306 hu a4
    let p14 := fun hu => cl454 hu p11 p12 p0 p13
    let p15 := fun hu => cl348 hu a0
    let p16 := fun hu => cl424 hu p15 a6
    let p17 := fun hu => cl405 hu a4
    let p18 := fun hu => cl444 hu p16 p17 a6
    let p19 := of_not_ne (fun hu => cl98 p14 hu p18)
    let p20 := fun hu => cl255 hu a0
    let p21 := of_not_ne (fun hu => cl443 p19 hu p16 p20)
    let p22 := fun hu => cl244 p21 hu
    let p23 := of_not_ne (fun hu => cl90 hu p0 p22)
    let p24 := fun hu => cl263 hu p23
    let p25 := fun hu => cl250 p21 hu
    let p26 := of_not_ne (fun hu => cl122 p12 hu p25)
    let p27 := fun hu => cl270 hu p26
    cl38 p24 p27 p11
  have cl458 : col 23 ≠ 1 → col 38 = 1 → col 39 = 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl451 hu a1 a2 a3 a4
    let p2 := fun hu => cl403 hu a2
    let p3 := of_not_ne (fun hu => cl453 hu a0 p1 a1 p2 a3 a4)
    let p4 := fun hu => cl340 p3 hu
    let p5 := fun hu => cl337 p3 hu
    let p6 := fun hu => cl334 p3 hu
    let p7 := fun hu => cl193 hu a4
    let p8 := fun hu => cl455 hu p4 p5 p6 a0 a1 a2 a3 p7
    let p9 := fun hu => cl316 hu a2
    let p10 := fun hu => cl181 hu a4
    let p11 := fun hu => cl457 hu p8 p4 p6 a1 p9 a3 p10
    let p12 := of_not_ne (fun hu => cl126 hu p11 p2)
    let p13 := fun hu => cl371 hu p12
    let p14 := of_not_ne (fun hu => cl94 p13 a0 hu)
    let p15 := fun hu => cl376 p14 hu
    let p16 := of_not_ne (fun hu => cl138 p0 hu p15)
    let p17 := fun hu => cl189 hu p16
    let p18 := of_not_ne (fun hu => cl6 hu p17 p7)
    let p19 := fun hu => cl182 p18 hu
    let p20 := fun hu => cl398 p12 hu
    let p21 := of_not_ne (fun hu => cl146 p20 hu p1)
    let p22 := fun hu => cl237 hu p21
    let p23 := fun hu => cl197 hu p12
    let p24 := fun hu => cl201 hu p16
    let p25 := of_not_ne (fun hu => cl10 p23 p24 hu)
    let p26 := fun hu => cl196 p25 hu
    cl22 p19 p22 p26
  have cl459 : col 17 = 2 → col 26 ≠ 0 → col 15 ≠ 1 → col 32 ≠ 0 → col 22 ≠ 0 → col 14 ≠ 0 → col 7 ≠ 0 → col 12 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl340 a0 hu
    let p1 := of_not_ne (fun hu => cl130 a3 hu p0)
    let p2 := fun hu => cl312 hu p1
    let p3 := of_not_ne (fun hu => cl54 hu p2 a8)
    let p4 := fun hu => cl308 p3 hu
    let p5 := fun hu => cl334 a0 hu
    let p6 := of_not_ne (fun hu => cl86 p4 hu p5)
    let p7 := fun hu => cl366 p6 hu
    let p8 := fun hu => cl431 hu p4 a7 a8
    let p9 := of_not_ne (fun hu => cl122 hu p7 p8)
    let p10 := fun hu => cl269 hu p9
    let p11 := fun hu => cl248 hu p9
    let p12 := fun hu => cl296 hu p3
    let p13 := of_not_ne (fun hu => cl50 p12 a7 hu)
    let p14 := fun hu => cl301 p13 hu
    let p15 := fun hu => cl433 hu a2 a6 p14
    let p16 := of_not_ne (fun hu => cl26 p11 p15 hu)
    let p17 := fun hu => cl244 p16 hu
    let p18 := of_not_ne (fun hu => cl90 a4 hu p17)
    let p19 := fun hu => cl264 hu p18
    let p20 := of_not_ne (fun hu => cl38 p10 p19 hu)
    let p21 := fun hu => cl363 p6 hu
    let p22 := of_not_ne (fun hu => cl434 p20 p21 hu a5)
    let p23 := fun hu => cl232 p22 hu
    let p24 := of_not_ne (fun hu => cl106 a1 hu p23)
    let p25 := fun hu => cl268 p20 hu
    let p26 := of_not_ne (fun hu => cl102 hu p21 p25)
    let p27 := fun hu => cl380 p26 hu
    let p28 := fun hu => cl337 a0 hu
    let p29 := of_not_ne (fun hu => cl118 p27 hu p28)
    cl384 p24 p29
  have cl460 : col 26 ≠ 1 → col 29 ≠ 0 → col 17 ≠ 2 → col 26 ≠ 0 → col 15 ≠ 1 → col 22 ≠ 0 → col 14 ≠ 0 → col 8 ≠ 0 → col 7 ≠ 0 → col 12 ≠ 1 → col 13 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := of_not_ne (fun hu => cl439 a0 a1 a11 a5 a6 a7 hu a2 a9 a10)
    let p1 := fun hu => cl302 hu p0
    let p2 := of_not_ne (fun hu => cl50 p1 a9 hu)
    let p3 := of_not_ne (fun hu => cl106 a3 a0 hu)
    let p4 := of_not_ne (fun hu => cl435 p3 hu a1 a5 a6 a2 a9 a10)
    let p5 := of_not_ne (fun hu => cl433 p4 a4 a8 hu)
    cl301 p2 p5
  have cl461 : col 26 ≠ 0 → col 17 ≠ 1 → col 5 ≠ 1 → col 15 ≠ 1 → col 32 ≠ 0 → col 22 ≠ 0 → col 14 ≠ 0 → col 8 ≠ 0 → col 7 ≠ 0 → col 12 ≠ 1 → col 13 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl459 hu a0 a3 a4 a5 a6 a8 a9 a10
    let p1 := of_not_ne (fun hu => cl70 hu a1 p0)
    let p2 := fun hu => cl335 p1 hu
    let p3 := fun hu => cl181 hu a11
    let p4 := of_not_ne (fun hu => cl460 hu p2 p0 a0 a3 a5 a6 a7 a8 a9 a10 p3)
    let p5 := fun hu => cl186 hu p4
    let p6 := fun hu => cl193 hu a11
    let p7 := of_not_ne (fun hu => cl6 hu p5 p6)
    let p8 := fun hu => cl182 p7 hu
    let p9 := fun hu => cl384 p4 hu
    let p10 := of_not_ne (fun hu => cl118 p2 p9 hu)
    let p11 := fun hu => cl235 hu p10
    cl22 p8 a2 p11
  have cl462 : col 30 = 0 → col 9 ≠ 2 → col 15 ≠ 1 → col 22 ≠ 0 → col 7 ≠ 0 → col 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl248 hu a0
    let p1 := fun hu => cl302 hu a0
    let p2 := of_not_ne (fun hu => cl50 p1 a5 hu)
    let p3 := fun hu => cl301 p2 hu
    let p4 := fun hu => cl433 hu a2 a4 p3
    let p5 := of_not_ne (fun hu => cl26 p0 p4 hu)
    let p6 := fun hu => cl269 hu a0
    let p7 := of_not_ne (fun hu => cl38 p6 hu a1)
    let p8 := fun hu => cl264 p7 hu
    let p9 := of_not_ne (fun hu => cl90 a3 p8 hu)
    cl244 p5 p9
  have cl463 : col 38 = 1 → col 39 = 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl458 hu a0 a1 a2 a3)
    let p1 := fun hu => cl372 p0 hu
    let p2 := fun hu => cl403 hu a1
    let p3 := of_not_ne (fun hu => cl126 hu p1 p2)
    let p4 := fun hu => cl398 p3 hu
    let p5 := fun hu => cl451 hu a0 a1 a2 a3
    let p6 := of_not_ne (fun hu => cl146 p4 hu p5)
    let p7 := fun hu => cl342 hu p6
    let p8 := fun hu => cl197 hu p3
    let p9 := fun hu => cl418 hu
    let p10 := fun hu => cl375 p0 hu
    let p11 := of_not_ne (fun hu => cl138 p9 p10 hu)
    let p12 := fun hu => cl202 hu p11
    let p13 := of_not_ne (fun hu => cl10 p8 hu p12)
    let p14 := fun hu => cl195 p13 hu
    let p15 := fun hu => cl347 hu p3
    let p16 := fun hu => cl417 hu
    let p17 := fun hu => cl351 hu p0
    let p18 := of_not_ne (fun hu => cl78 p16 p17 hu)
    let p19 := fun hu => cl346 hu p18
    let p20 := of_not_ne (fun hu => cl74 p15 hu p19)
    let p21 := fun hu => cl321 hu p20
    let p22 := fun hu => cl392 p3 hu
    let p23 := fun hu => cl368 hu p3
    let p24 := fun hu => cl317 hu p3
    let p25 := fun hu => cl257 hu p3
    let p26 := fun hu => cl254 hu p3
    let p27 := fun hu => cl306 hu a0
    let p28 := fun hu => cl316 hu a1
    let p29 := of_not_ne (fun hu => cl461 hu p7 p14 p21 p22 p23 p24 p25 p26 p27 p28 a3)
    let p30 := fun hu => cl230 hu p29
    let p31 := fun hu => cl173 hu p29
    let p32 := fun hu => cl181 hu a3
    let p33 := of_not_ne (fun hu => cl2 p31 hu p32)
    let p34 := fun hu => cl171 p33 hu
    let p35 := of_not_ne (fun hu => cl34 p25 p34 hu)
    let p36 := fun hu => cl223 hu p35
    let p37 := of_not_ne (fun hu => cl18 p30 hu p36)
    let p38 := fun hu => cl228 p37 hu
    let p39 := fun hu => cl434 hu p38 p36 p24
    let p40 := fun hu => cl462 hu p39 p21 p23 p26 p27
    let p41 := fun hu => cl107 p29 hu
    let p42 := fun hu => cl383 p29 hu
    let p43 := of_not_ne (fun hu => cl439 p41 p42 p32 p23 p24 p25 p40 hu p27 p28)
    let p44 := fun hu => cl340 p43 hu
    let p45 := of_not_ne (fun hu => cl130 p22 hu p44)
    let p46 := fun hu => cl312 hu p45
    let p47 := of_not_ne (fun hu => cl54 hu p46 p28)
    let p48 := fun hu => cl308 p47 hu
    let p49 := fun hu => cl432 hu p39 p48 p38
    let p50 := fun hu => cl431 hu p48 p27 p28
    cl122 p40 p49 p50
  have cl464 : col 15 ≠ 1 → col 12 ≠ 1 → col 31 = 0 → col 17 = 2 → col 13 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl392 a2 hu
    let p1 := fun hu => cl368 hu a2
    let p2 := fun hu => cl317 hu a2
    let p3 := fun hu => cl254 hu a2
    let p4 := of_not_ne (fun hu => cl459 a3 hu a0 p0 p1 p2 p3 a1 a4)
    let p5 := fun hu => cl383 p4 hu
    let p6 := fun hu => cl337 a3 hu
    let p7 := of_not_ne (fun hu => cl118 p5 hu p6)
    let p8 := fun hu => cl381 hu p7
    let p9 := fun hu => cl257 hu a2
    let p10 := fun hu => cl173 hu p4
    let p11 := of_not_ne (fun hu => cl2 p10 hu a5)
    let p12 := fun hu => cl171 p11 hu
    let p13 := of_not_ne (fun hu => cl34 p9 p12 hu)
    let p14 := fun hu => cl223 hu p13
    let p15 := fun hu => cl434 hu p8 p14 p2
    let p16 := fun hu => cl462 hu p15 a0 p1 p3 a1
    let p17 := fun hu => cl340 a3 hu
    let p18 := of_not_ne (fun hu => cl130 p0 hu p17)
    let p19 := fun hu => cl312 hu p18
    let p20 := of_not_ne (fun hu => cl54 hu p19 a4)
    let p21 := fun hu => cl308 p20 hu
    let p22 := fun hu => cl334 a3 hu
    let p23 := of_not_ne (fun hu => cl86 p21 hu p22)
    let p24 := fun hu => cl366 p23 hu
    let p25 := fun hu => cl431 hu p21 a1 a4
    cl122 p16 p24 p25
  have cl465 : col 34 = 1 → col 5 ≠ 1 → col 2 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl189 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu p0 a3)
    let p2 := fun hu => cl182 p1 hu
    let p3 := fun hu => cl201 hu a0
    let p4 := of_not_ne (fun hu => cl10 a2 p3 hu)
    let p5 := fun hu => cl196 p4 hu
    cl22 p2 a1 p5
  have cl466 : col 24 = 2 → col 15 ≠ 1 → col 33 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl325 hu a0
    let p1 := of_not_ne (fun hu => cl62 hu a1 p0)
    let p2 := fun hu => cl284 hu p1
    let p3 := fun hu => cl379 a0 hu
    let p4 := of_not_ne (fun hu => cl134 a2 hu p3)
    let p5 := fun hu => cl291 hu p4
    cl46 p2 p5 a3
  have cl467 : col 9 = 2 → col 26 ≠ 0 → col 25 ≠ 1 → col 14 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl434 a0 a2 hu a3)
    let p1 := fun hu => cl232 p0 hu
    let p2 := of_not_ne (fun hu => cl106 a1 hu p1)
    let p3 := fun hu => cl268 a0 hu
    let p4 := of_not_ne (fun hu => cl102 hu a2 p3)
    let p5 := fun hu => cl380 p4 hu
    let p6 := of_not_ne (fun hu => cl118 p5 hu a4)
    cl384 p2 p6
  have cl468 : col 31 = 0 → col 17 = 2 → col 39 = 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl392 a0 hu
    let p1 := fun hu => cl340 a1 hu
    let p2 := of_not_ne (fun hu => cl130 p0 hu p1)
    let p3 := fun hu => cl312 hu p2
    let p4 := fun hu => cl316 hu a2
    let p5 := of_not_ne (fun hu => cl54 hu p3 p4)
    let p6 := fun hu => cl308 p5 hu
    let p7 := fun hu => cl334 a1 hu
    let p8 := of_not_ne (fun hu => cl86 p6 hu p7)
    let p9 := fun hu => cl366 p8 hu
    let p10 := fun hu => cl347 hu a0
    let p11 := fun hu => cl417 hu
    let p12 := fun hu => cl371 hu a0
    let p13 := fun hu => cl418 hu
    let p14 := fun hu => cl398 a0 hu
    let p15 := fun hu => cl343 a1 hu
    let p16 := of_not_ne (fun hu => cl146 p14 hu p15)
    let p17 := fun hu => cl237 hu p16
    let p18 := fun hu => cl197 hu a0
    let p19 := fun hu => cl193 hu a4
    let p20 := fun hu => cl465 hu p17 p18 p19
    let p21 := of_not_ne (fun hu => cl138 p13 p20 hu)
    let p22 := fun hu => cl376 hu p21
    let p23 := of_not_ne (fun hu => cl94 p12 hu p22)
    let p24 := fun hu => cl351 hu p23
    let p25 := of_not_ne (fun hu => cl78 p11 p24 hu)
    let p26 := fun hu => cl346 hu p25
    let p27 := of_not_ne (fun hu => cl74 p10 hu p26)
    let p28 := fun hu => cl321 hu p27
    let p29 := fun hu => cl181 hu a4
    let p30 := of_not_ne (fun hu => cl464 p28 hu a0 a1 p4 p29)
    let p31 := fun hu => cl300 p30 hu
    let p32 := fun hu => cl463 hu a2 a3 a4
    let p33 := fun hu => cl412 hu a2
    let p34 := of_not_ne (fun hu => cl154 hu p32 p33)
    let p35 := fun hu => cl404 hu p34
    let p36 := fun hu => cl466 hu p28 p35 a3
    let p37 := of_not_ne (fun hu => cl98 hu p31 p36)
    let p38 := fun hu => cl245 hu p37
    let p39 := fun hu => cl254 hu a0
    let p40 := fun hu => cl433 hu p28 p39 p36
    let p41 := of_not_ne (fun hu => cl26 p38 p40 hu)
    let p42 := fun hu => cl250 p41 hu
    let p43 := of_not_ne (fun hu => cl122 hu p9 p42)
    let p44 := fun hu => cl269 hu p43
    let p45 := fun hu => cl368 hu a0
    let p46 := fun hu => cl244 p41 hu
    let p47 := of_not_ne (fun hu => cl90 p45 hu p46)
    let p48 := fun hu => cl264 hu p47
    let p49 := of_not_ne (fun hu => cl38 p44 p48 hu)
    let p50 := fun hu => cl363 p8 hu
    let p51 := fun hu => cl317 hu a0
    let p52 := fun hu => cl337 a1 hu
    let p53 := of_not_ne (fun hu => cl467 p49 hu p50 p51 p52)
    let p54 := fun hu => cl173 hu p53
    let p55 := of_not_ne (fun hu => cl2 p54 hu p29)
    let p56 := fun hu => cl257 hu a0
    let p57 := of_not_ne (fun hu => cl434 p49 p50 hu p51)
    let p58 := fun hu => cl223 p57 hu
    let p59 := of_not_ne (fun hu => cl34 p56 hu p58)
    cl171 p55 p59
  have cl469 : col 9 ≠ 2 → col 9 ≠ 1 → col 30 ≠ 0 → col 24 ≠ 2 → col 12 ≠ 1 → col 15 ≠ 0 → col 22 ≠ 1 → col 7 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl454 hu a0 a2 a6 a4
    let p1 := of_not_ne (fun hu => cl98 p0 hu a3)
    let p2 := of_not_ne (fun hu => cl38 hu a1 a0)
    let p3 := fun hu => cl263 p2 hu
    let p4 := of_not_ne (fun hu => cl90 p3 a6 hu)
    let p5 := fun hu => cl244 hu p4
    cl443 p1 p5 a5 a7
  have cl470 : col 17 = 2 → col 39 = 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl468 hu a0 a1 a2 a3
    let p1 := fun hu => cl403 hu a1
    let p2 := of_not_ne (fun hu => cl126 p0 hu p1)
    let p3 := fun hu => cl393 p2 hu
    let p4 := fun hu => cl340 a0 hu
    let p5 := of_not_ne (fun hu => cl130 hu p3 p4)
    let p6 := fun hu => cl311 hu p5
    let p7 := fun hu => cl316 hu a1
    let p8 := of_not_ne (fun hu => cl54 p6 hu p7)
    let p9 := fun hu => cl309 p8 hu
    let p10 := fun hu => cl334 a0 hu
    let p11 := of_not_ne (fun hu => cl86 hu p9 p10)
    let p12 := fun hu => cl365 p11 hu
    let p13 := fun hu => cl463 hu a1 a2 a3
    let p14 := fun hu => cl412 hu a1
    let p15 := of_not_ne (fun hu => cl154 hu p13 p14)
    let p16 := fun hu => cl305 hu p15
    let p17 := fun hu => cl297 hu p8
    let p18 := of_not_ne (fun hu => cl50 p16 p17 hu)
    let p19 := fun hu => cl304 p18 hu
    let p20 := of_not_ne (fun hu => cl122 p12 hu p19)
    let p21 := fun hu => cl270 hu p20
    let p22 := fun hu => cl301 p18 hu
    let p23 := fun hu => cl348 hu p2
    let p24 := fun hu => cl424 hu p23 a2
    let p25 := fun hu => cl369 hu p2
    let p26 := fun hu => cl255 hu p2
    let p27 := of_not_ne (fun hu => cl469 hu p21 p12 p22 p17 p24 p25 p26)
    let p28 := fun hu => cl362 p11 hu
    let p29 := fun hu => cl318 hu p2
    let p30 := of_not_ne (fun hu => cl456 p27 p28 hu p29)
    let p31 := fun hu => cl258 hu p2
    let p32 := fun hu => cl181 hu a3
    let p33 := of_not_ne (fun hu => cl426 p30 hu p31 p32)
    let p34 := fun hu => cl268 p27 hu
    let p35 := of_not_ne (fun hu => cl102 p28 hu p34)
    let p36 := fun hu => cl381 p35 hu
    let p37 := fun hu => cl337 a0 hu
    let p38 := of_not_ne (fun hu => cl118 hu p36 p37)
    cl383 p33 p38
  have cl471 : col 31 = 1 → col 29 ≠ 1 → col 25 ≠ 0 → col 9 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl318 hu a0
    let p1 := of_not_ne (fun hu => cl456 a3 a2 hu p0)
    let p2 := fun hu => cl258 hu a0
    let p3 := fun hu => cl181 hu a4
    let p4 := of_not_ne (fun hu => cl426 p1 hu p2 p3)
    let p5 := fun hu => cl185 hu p4
    let p6 := fun hu => cl193 hu a4
    let p7 := of_not_ne (fun hu => cl6 p5 hu p6)
    let p8 := fun hu => cl183 p7 hu
    let p9 := fun hu => cl383 p4 hu
    let p10 := of_not_ne (fun hu => cl118 p9 a1 hu)
    let p11 := fun hu => cl235 hu p10
    let p12 := of_not_ne (fun hu => cl22 hu p8 p11)
    let p13 := fun hu => cl194 hu p12
    let p14 := fun hu => cl198 hu a0
    let p15 := fun hu => cl418 hu
    let p16 := fun hu => cl189 p7 hu
    let p17 := of_not_ne (fun hu => cl138 p15 p16 hu)
    let p18 := fun hu => cl202 hu p17
    cl10 p13 p14 p18
  have cl472 : col 31 = 0 → col 6 ≠ 1 → col 24 ≠ 2 → col 15 ≠ 0 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl347 hu a0
    let p1 := of_not_ne (fun hu => cl74 p0 a4 hu)
    let p2 := fun hu => cl322 hu p1
    let p3 := of_not_ne (fun hu => cl62 a3 hu p2)
    let p4 := fun hu => cl324 p3 hu
    let p5 := of_not_ne (fun hu => cl98 hu p4 a2)
    let p6 := fun hu => cl245 hu p5
    let p7 := fun hu => cl254 hu a0
    let p8 := fun hu => cl252 hu p3
    let p9 := of_not_ne (fun hu => cl30 p7 p8 hu)
    let p10 := fun hu => cl241 hu p9
    cl26 p6 a1 p10
  have cl475 : col 1 = 1 → col 5 ≠ 2 → col 2 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl183 a0 hu
    let p1 := of_not_ne (fun hu => cl22 hu p0 a1)
    let p2 := fun hu => cl194 hu p1
    let p3 := fun hu => cl418 hu
    let p4 := fun hu => cl189 a0 hu
    let p5 := of_not_ne (fun hu => cl138 p3 p4 hu)
    let p6 := fun hu => cl202 hu p5
    cl10 p2 a2 p6
  have cl477 : col 31 = 0 → col 24 ≠ 2 → col 15 ≠ 0 → col 18 ≠ 1 → col 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl472 a0 hu a1 a2 a3)
    let p1 := fun hu => cl368 hu a0
    let p2 := of_not_ne (fun hu => cl90 p1 hu a4)
    cl243 p0 p2
  have cl478 : col 29 = 2 → col 31 = 1 → col 9 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl235 hu a0
    let p1 := fun hu => cl198 hu a1
    let p2 := fun hu => cl475 hu p0 p1
    let p3 := fun hu => cl193 hu a3
    let p4 := of_not_ne (fun hu => cl6 hu p2 p3)
    let p5 := fun hu => cl318 hu a1
    let p6 := fun hu => cl258 hu a1
    let p7 := fun hu => cl181 hu a3
    let p8 := of_not_ne (fun hu => cl425 a0 a2 hu p5 p6 p7)
    cl185 p4 p8
  have cl479 : col 29 ≠ 1 → col 31 = 1 → col 9 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl471 a1 a0 hu a2 a3)
    let p1 := fun hu => cl40 hu a2
    let p2 := fun hu => cl478 hu a1 p1 a3
    let p3 := of_not_ne (fun hu => cl118 hu a0 p2)
    cl380 p0 p3
  have cl480 : col 31 = 1 → col 9 = 2 → col 17 ≠ 2 → col 31 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl479 hu a0 a1 a4)
    let p1 := fun hu => cl372 hu a0
    let p2 := fun hu => cl193 hu a4
    let p3 := of_not_ne (fun hu => cl452 p0 a2 p1 hu a3 p2)
    let p4 := fun hu => cl238 hu p3
    let p5 := fun hu => cl198 hu a0
    let p6 := fun hu => cl475 hu p4 p5
    let p7 := of_not_ne (fun hu => cl6 hu p6 p2)
    let p8 := fun hu => cl234 hu p0
    let p9 := of_not_ne (fun hu => cl22 hu p8 p4)
    cl182 p7 p9
  have cl481 : col 24 = 2 → col 6 ≠ 1 → col 30 ≠ 2 → col 12 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl247 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu a1 p0)
    let p2 := fun hu => cl248 p1 hu
    let p3 := fun hu => cl301 hu a0
    let p4 := of_not_ne (fun hu => cl50 a3 hu p3)
    let p5 := fun hu => cl303 p4 hu
    cl122 p2 p5 a2
  have cl482 : col 18 ≠ 1 → col 24 ≠ 2 → col 31 = 0 → col 22 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl424 hu a0 a4
    cl477 a2 a1 p0 a0 a3
  have cl483 : col 29 = 1 → col 14 ≠ 0 → col 8 ≠ 0 → col 9 = 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl381 hu a0
    let p1 := fun hu => cl121 a0 hu
    let p2 := of_not_ne (fun hu => cl467 a3 hu p0 a1 p1)
    let p3 := fun hu => cl173 hu p2
    let p4 := of_not_ne (fun hu => cl2 p3 hu a4)
    let p5 := of_not_ne (fun hu => cl434 a3 p0 hu a1)
    let p6 := fun hu => cl223 p5 hu
    let p7 := of_not_ne (fun hu => cl34 a2 hu p6)
    cl171 p4 p7
  have cl484 : col 29 = 0 → col 5 ≠ 1 → col 36 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl335 hu a0
    let p1 := of_not_ne (fun hu => cl70 p0 hu a3)
    let p2 := fun hu => cl342 p1 hu
    let p3 := fun hu => cl233 hu a0
    let p4 := of_not_ne (fun hu => cl22 p3 a1 hu)
    let p5 := fun hu => cl238 p4 hu
    cl146 a2 p2 p5
  have cl485 : col 9 = 2 → col 39 = 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl470 hu a1 a2 a3
    let p1 := fun hu => cl403 hu a1
    let p2 := fun hu => cl480 hu a0 p0 p1 a3
    let p3 := of_not_ne (fun hu => cl126 hu p2 p1)
    let p4 := fun hu => cl257 hu p3
    let p5 := fun hu => cl197 hu p3
    let p6 := fun hu => cl418 hu
    let p7 := fun hu => cl371 hu p3
    let p8 := fun hu => cl417 hu
    let p9 := fun hu => cl368 hu p3
    let p10 := fun hu => cl265 a0 hu
    let p11 := of_not_ne (fun hu => cl90 p9 hu p10)
    let p12 := fun hu => cl243 hu p11
    let p13 := fun hu => cl271 a0 hu
    let p14 := fun hu => cl463 hu a1 a2 a3
    let p15 := fun hu => cl412 hu a1
    let p16 := of_not_ne (fun hu => cl154 hu p14 p15)
    let p17 := fun hu => cl305 hu p16
    let p18 := fun hu => cl481 hu p12 p13 p17
    let p19 := of_not_ne (fun hu => cl482 hu p18 p3 p10 a2)
    let p20 := fun hu => cl345 p19 hu
    let p21 := of_not_ne (fun hu => cl78 p8 p20 hu)
    let p22 := fun hu => cl352 p21 hu
    let p23 := of_not_ne (fun hu => cl94 p7 hu p22)
    let p24 := fun hu => cl375 p23 hu
    let p25 := of_not_ne (fun hu => cl138 p6 p24 hu)
    let p26 := fun hu => cl202 hu p25
    let p27 := of_not_ne (fun hu => cl10 p5 hu p26)
    let p28 := fun hu => cl195 p27 hu
    let p29 := fun hu => cl398 p3 hu
    let p30 := fun hu => cl484 hu p28 p29 p0
    let p31 := fun hu => cl317 hu p3
    let p32 := fun hu => cl181 hu a3
    let p33 := fun hu => cl483 hu p31 p4 a0 p32
    let p34 := of_not_ne (fun hu => cl118 p30 p33 hu)
    let p35 := fun hu => cl235 hu p34
    let p36 := of_not_ne (fun hu => cl22 hu p28 p35)
    let p37 := fun hu => cl182 hu p36
    let p38 := fun hu => cl193 hu a3
    let p39 := of_not_ne (fun hu => cl6 p37 hu p38)
    let p40 := fun hu => cl186 p39 hu
    let p41 := fun hu => cl385 hu p34
    let p42 := of_not_ne (fun hu => cl106 hu p40 p41)
    let p43 := fun hu => cl173 hu p42
    let p44 := of_not_ne (fun hu => cl2 p43 hu p32)
    let p45 := fun hu => cl171 p44 hu
    let p46 := fun hu => cl230 hu p42
    let p47 := fun hu => cl262 a0 hu
    let p48 := of_not_ne (fun hu => cl58 p31 hu p47)
    let p49 := fun hu => cl225 hu p48
    let p50 := of_not_ne (fun hu => cl18 p46 p49 hu)
    let p51 := fun hu => cl223 p50 hu
    cl34 p4 p45 p51
  have cl486 : col 2 = 1 → col 29 = 2 → col 31 = 0 → col 39 = 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl195 a0 hu
    let p1 := fun hu => cl235 hu a1
    let p2 := of_not_ne (fun hu => cl22 hu p0 p1)
    let p3 := fun hu => cl182 hu p2
    let p4 := fun hu => cl193 hu a5
    let p5 := of_not_ne (fun hu => cl6 p3 hu p4)
    let p6 := fun hu => cl186 p5 hu
    let p7 := fun hu => cl120 hu a1
    let p8 := fun hu => cl181 hu a5
    let p9 := fun hu => cl368 hu a2
    let p10 := fun hu => cl317 hu a2
    let p11 := fun hu => cl257 hu a2
    let p12 := fun hu => cl347 hu a2
    let p13 := fun hu => cl417 hu
    let p14 := fun hu => cl371 hu a2
    let p15 := fun hu => cl418 hu
    let p16 := fun hu => cl201 a0 hu
    let p17 := of_not_ne (fun hu => cl138 p15 p16 hu)
    let p18 := fun hu => cl376 hu p17
    let p19 := of_not_ne (fun hu => cl94 p14 hu p18)
    let p20 := fun hu => cl351 hu p19
    let p21 := of_not_ne (fun hu => cl78 p13 p20 hu)
    let p22 := fun hu => cl346 hu p21
    let p23 := of_not_ne (fun hu => cl74 p12 hu p22)
    let p24 := fun hu => cl321 hu p23
    let p25 := fun hu => cl254 hu a2
    let p26 := fun hu => cl463 hu a3 a4 a5
    let p27 := fun hu => cl412 hu a3
    let p28 := of_not_ne (fun hu => cl154 hu p26 p27)
    let p29 := fun hu => cl404 hu p28
    let p30 := fun hu => cl466 hu p24 p29 a4
    let p31 := fun hu => cl433 hu p24 p25 p30
    let p32 := fun hu => cl385 hu a1
    let p33 := of_not_ne (fun hu => cl106 hu p6 p32)
    let p34 := fun hu => cl230 hu p33
    let p35 := fun hu => cl173 hu p33
    let p36 := of_not_ne (fun hu => cl2 p35 hu p8)
    let p37 := fun hu => cl171 p36 hu
    let p38 := of_not_ne (fun hu => cl34 p11 p37 hu)
    let p39 := fun hu => cl223 hu p38
    let p40 := of_not_ne (fun hu => cl18 p34 hu p39)
    let p41 := fun hu => cl228 p40 hu
    let p42 := fun hu => cl382 hu a1
    let p43 := of_not_ne (fun hu => cl102 hu p41 p42)
    let p44 := fun hu => cl266 hu p43
    let p45 := fun hu => cl485 hu a3 a4 a5
    let p46 := of_not_ne (fun hu => cl38 p44 hu p45)
    let p47 := fun hu => cl264 p46 hu
    let p48 := of_not_ne (fun hu => cl90 p9 p47 hu)
    let p49 := fun hu => cl244 hu p48
    let p50 := of_not_ne (fun hu => cl26 hu p31 p49)
    let p51 := fun hu => cl248 p50 hu
    let p52 := fun hu => cl337 hu a1
    let p53 := fun hu => cl316 hu a3
    let p54 := of_not_ne (fun hu => cl439 p6 p7 p8 p9 p10 p11 p51 p52 hu p53)
    let p55 := fun hu => cl245 p50 hu
    let p56 := of_not_ne (fun hu => cl98 p55 hu p30)
    cl300 p54 p56
  have cl487 : col 24 ≠ 2 → col 25 = 1 → col 18 ≠ 1 → col 31 = 0 → col 9 ≠ 2 → col 13 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl267 hu a1
    let p1 := of_not_ne (fun hu => cl38 hu p0 a4)
    let p2 := fun hu => cl269 p1 hu
    let p3 := fun hu => cl424 hu a2 a6
    let p4 := of_not_ne (fun hu => cl477 a3 a0 p3 a2 hu)
    let p5 := fun hu => cl93 hu p4
    let p6 := of_not_ne (fun hu => cl472 a3 hu a0 p3 a2)
    let p7 := fun hu => cl240 p6 hu
    let p8 := of_not_ne (fun hu => cl469 a4 p0 p2 a0 hu p3 p5 p7)
    let p9 := fun hu => cl297 p8 hu
    let p10 := of_not_ne (fun hu => cl54 hu p9 a5)
    let p11 := fun hu => cl363 hu a1
    let p12 := fun hu => cl249 p6 hu
    let p13 := of_not_ne (fun hu => cl122 p2 p12 hu)
    let p14 := fun hu => cl367 hu p13
    let p15 := of_not_ne (fun hu => cl86 hu p11 p14)
    cl308 p10 p15
  have cl488 : col 25 = 1 → col 18 ≠ 1 → col 31 = 0 → col 9 ≠ 2 → col 12 ≠ 0 → col 13 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl487 hu a0 a1 a2 a3 a5 a6)
    let p1 := fun hu => cl301 hu p0
    let p2 := of_not_ne (fun hu => cl50 a4 hu p1)
    let p3 := fun hu => cl297 p2 hu
    let p4 := of_not_ne (fun hu => cl54 hu p3 a5)
    let p5 := fun hu => cl308 p4 hu
    let p6 := fun hu => cl363 hu a0
    let p7 := fun hu => cl267 hu a0
    let p8 := of_not_ne (fun hu => cl38 hu p7 a3)
    let p9 := fun hu => cl269 p8 hu
    let p10 := fun hu => cl303 p2 hu
    let p11 := of_not_ne (fun hu => cl122 p9 p10 hu)
    let p12 := fun hu => cl367 hu p11
    cl86 p5 p6 p12
  have cl489 : col 29 = 2 → col 31 = 0 → col 39 = 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl317 hu a1
    let p1 := fun hu => cl417 hu
    let p2 := fun hu => cl371 hu a1
    let p3 := fun hu => cl418 hu
    let p4 := fun hu => cl197 hu a1
    let p5 := fun hu => cl486 hu a0 a1 a2 a3 a4
    let p6 := of_not_ne (fun hu => cl10 p4 p5 hu)
    let p7 := fun hu => cl202 p6 hu
    let p8 := of_not_ne (fun hu => cl138 p3 hu p7)
    let p9 := fun hu => cl375 hu p8
    let p10 := of_not_ne (fun hu => cl94 p2 p9 hu)
    let p11 := fun hu => cl352 hu p10
    let p12 := of_not_ne (fun hu => cl78 p1 hu p11)
    let p13 := fun hu => cl345 hu p12
    let p14 := fun hu => cl485 hu a2 a3 a4
    let p15 := fun hu => cl463 hu a2 a3 a4
    let p16 := fun hu => cl412 hu a2
    let p17 := of_not_ne (fun hu => cl154 hu p15 p16)
    let p18 := fun hu => cl305 hu p17
    let p19 := fun hu => cl316 hu a2
    let p20 := fun hu => cl488 hu p13 a1 p14 p18 p19 a3
    let p21 := fun hu => cl382 hu a0
    let p22 := of_not_ne (fun hu => cl102 hu p20 p21)
    let p23 := fun hu => cl266 hu p22
    let p24 := of_not_ne (fun hu => cl38 p23 hu p14)
    let p25 := fun hu => cl261 p24 hu
    let p26 := fun hu => cl227 hu p22
    let p27 := fun hu => cl235 hu a0
    let p28 := fun hu => cl475 hu p27 p5
    let p29 := fun hu => cl193 hu a4
    let p30 := of_not_ne (fun hu => cl6 hu p28 p29)
    let p31 := fun hu => cl185 p30 hu
    let p32 := fun hu => cl385 hu a0
    let p33 := of_not_ne (fun hu => cl106 p31 hu p32)
    let p34 := fun hu => cl231 hu p33
    let p35 := of_not_ne (fun hu => cl18 p26 p34 hu)
    let p36 := fun hu => cl226 p35 hu
    cl58 p0 p25 p36
  have cl490 : col 29 = 0 → col 31 = 0 → col 9 ≠ 2 → col 17 ≠ 2 → col 12 ≠ 0 → col 13 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl335 hu a0
    let p1 := of_not_ne (fun hu => cl70 p0 hu a3)
    let p2 := fun hu => cl333 p1 hu
    let p3 := fun hu => cl380 hu a0
    let p4 := fun hu => cl417 hu
    let p5 := fun hu => cl371 hu a1
    let p6 := fun hu => cl418 hu
    let p7 := fun hu => cl197 hu a1
    let p8 := fun hu => cl398 a1 hu
    let p9 := of_not_ne (fun hu => cl484 a0 hu p8 a3)
    let p10 := fun hu => cl195 hu p9
    let p11 := of_not_ne (fun hu => cl10 p7 p10 hu)
    let p12 := fun hu => cl202 p11 hu
    let p13 := of_not_ne (fun hu => cl138 p6 hu p12)
    let p14 := fun hu => cl375 hu p13
    let p15 := of_not_ne (fun hu => cl94 p5 p14 hu)
    let p16 := fun hu => cl352 hu p15
    let p17 := of_not_ne (fun hu => cl78 p4 hu p16)
    let p18 := fun hu => cl345 hu p17
    let p19 := fun hu => cl488 hu p18 a1 a2 a4 a5 a6
    let p20 := of_not_ne (fun hu => cl102 p3 p19 hu)
    let p21 := fun hu => cl364 hu p20
    let p22 := of_not_ne (fun hu => cl86 hu p2 p21)
    let p23 := fun hu => cl308 hu p22
    let p24 := of_not_ne (fun hu => cl54 p23 hu a5)
    let p25 := fun hu => cl297 hu p24
    let p26 := of_not_ne (fun hu => cl50 a4 p25 hu)
    let p27 := fun hu => cl301 p26 hu
    let p28 := fun hu => cl424 hu p18 a6
    let p29 := of_not_ne (fun hu => cl472 a1 hu p27 p28 p18)
    let p30 := fun hu => cl365 p22 hu
    let p31 := fun hu => cl304 p26 hu
    let p32 := of_not_ne (fun hu => cl122 p30 hu p31)
    cl249 p29 p32
  have cl491 : col 12 ≠ 1 → col 15 ≠ 1 → col 26 ≠ 1 → col 29 ≠ 0 → col 22 ≠ 0 → col 14 ≠ 0 → col 8 ≠ 0 → col 7 ≠ 0 → col 9 ≠ 2 → col 17 ≠ 2 → col 13 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := of_not_ne (fun hu => cl439 a2 a3 a11 a4 a5 a6 hu a9 a0 a10)
    cl462 p0 a8 a1 a4 a7 a0
  have cl492 : col 31 = 0 → col 39 = 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl485 hu a1 a2 a3
    let p1 := fun hu => cl470 hu a1 a2 a3
    let p2 := fun hu => cl463 hu a1 a2 a3
    let p3 := fun hu => cl412 hu a1
    let p4 := of_not_ne (fun hu => cl154 hu p2 p3)
    let p5 := fun hu => cl305 hu p4
    let p6 := fun hu => cl316 hu a1
    let p7 := fun hu => cl490 hu a0 p0 p1 p5 p6 a2
    let p8 := fun hu => cl489 hu a0 a1 a2 a3
    let p9 := of_not_ne (fun hu => cl118 p7 hu p8)
    let p10 := fun hu => cl381 hu p9
    let p11 := fun hu => cl436 hu p10 p7 p1
    let p12 := fun hu => cl432 hu p0 p11 p10
    let p13 := fun hu => cl347 hu a0
    let p14 := fun hu => cl417 hu
    let p15 := fun hu => cl371 hu a0
    let p16 := fun hu => cl418 hu
    let p17 := fun hu => cl234 hu p9
    let p18 := fun hu => cl197 hu a0
    let p19 := fun hu => cl193 hu a3
    let p20 := fun hu => cl465 hu p17 p18 p19
    let p21 := of_not_ne (fun hu => cl138 p16 p20 hu)
    let p22 := fun hu => cl376 hu p21
    let p23 := of_not_ne (fun hu => cl94 p15 hu p22)
    let p24 := fun hu => cl351 hu p23
    let p25 := of_not_ne (fun hu => cl78 p14 p24 hu)
    let p26 := fun hu => cl346 hu p25
    let p27 := of_not_ne (fun hu => cl74 p13 hu p26)
    let p28 := fun hu => cl321 hu p27
    let p29 := fun hu => cl384 hu p9
    let p30 := fun hu => cl368 hu a0
    let p31 := fun hu => cl317 hu a0
    let p32 := fun hu => cl257 hu a0
    let p33 := fun hu => cl254 hu a0
    let p34 := fun hu => cl181 hu a3
    let p35 := of_not_ne (fun hu => cl491 hu p28 p29 p7 p30 p31 p32 p33 p0 p1 p6 p34)
    let p36 := fun hu => cl300 p35 hu
    let p37 := fun hu => cl404 hu p4
    let p38 := fun hu => cl466 hu p28 p37 a2
    let p39 := of_not_ne (fun hu => cl98 hu p36 p38)
    let p40 := fun hu => cl245 hu p39
    let p41 := fun hu => cl433 hu p28 p33 p38
    let p42 := of_not_ne (fun hu => cl26 p40 p41 hu)
    let p43 := fun hu => cl250 p42 hu
    let p44 := of_not_ne (fun hu => cl122 hu p12 p43)
    let p45 := fun hu => cl269 hu p44
    let p46 := fun hu => cl244 p42 hu
    let p47 := of_not_ne (fun hu => cl90 p30 hu p46)
    let p48 := fun hu => cl264 hu p47
    cl38 p45 p48 p0
  have cl493 : col 29 = 1 → col 23 ≠ 1 → col 2 ≠ 1 → col 17 ≠ 2 → col 31 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl452 a0 a3 a1 hu a4 a5)
    let p1 := fun hu => cl238 hu p0
    let p2 := fun hu => cl475 hu p1 a2
    let p3 := of_not_ne (fun hu => cl6 hu p2 a5)
    let p4 := fun hu => cl234 hu a0
    let p5 := of_not_ne (fun hu => cl22 hu p4 p1)
    cl182 p3 p5
  have cl494 : col 9 ≠ 0 → col 21 ≠ 0 → col 29 ≠ 1 → col 31 = 1 → col 9 ≠ 2 → col 17 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl478 hu a3 a0 a6
    let p1 := of_not_ne (fun hu => cl118 hu a2 p0)
    let p2 := fun hu => cl335 hu p1
    let p3 := of_not_ne (fun hu => cl70 p2 hu a5)
    let p4 := fun hu => cl333 p3 hu
    let p5 := fun hu => cl380 hu p1
    let p6 := of_not_ne (fun hu => cl38 a0 hu a4)
    let p7 := fun hu => cl267 p6 hu
    let p8 := of_not_ne (fun hu => cl102 p5 p7 hu)
    let p9 := fun hu => cl364 hu p8
    cl86 a1 p4 p9
  have cl495 : col 12 = 1 → col 29 ≠ 1 → col 31 = 1 → col 9 ≠ 2 → col 17 ≠ 2 → col 13 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl297 a0 hu
    let p1 := of_not_ne (fun hu => cl54 hu p0 a5)
    let p2 := fun hu => cl308 p1 hu
    let p3 := of_not_ne (fun hu => cl494 hu p2 a1 a2 a3 a4 a6)
    let p4 := fun hu => cl269 p3 hu
    let p5 := fun hu => cl303 a0 hu
    let p6 := of_not_ne (fun hu => cl122 p4 p5 hu)
    let p7 := fun hu => cl367 hu p6
    let p8 := of_not_ne (fun hu => cl86 p2 hu p7)
    let p9 := fun hu => cl333 hu p8
    let p10 := of_not_ne (fun hu => cl70 hu p9 a4)
    let p11 := fun hu => cl335 p10 hu
    let p12 := fun hu => cl266 p3 hu
    let p13 := fun hu => cl363 p8 hu
    let p14 := of_not_ne (fun hu => cl102 p12 p13 hu)
    let p15 := fun hu => cl382 p14 hu
    cl118 p11 a1 p15
  have cl496 : col 9 = 0 → col 24 ≠ 2 → col 12 ≠ 1 → col 15 ≠ 0 → col 22 ≠ 1 → col 7 ≠ 1 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl39 a0 hu
    let p1 := fun hu => cl269 a0 hu
    cl469 a6 p0 p1 a1 a2 a3 a4 a5
  have cl497 : col 39 = 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl463 hu a0 a1 a2
    let p1 := fun hu => cl412 hu a0
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl305 hu p2
    let p4 := fun hu => cl492 hu a0 a1 a2
    let p5 := fun hu => cl403 hu a0
    let p6 := of_not_ne (fun hu => cl126 p4 hu p5)
    let p7 := fun hu => cl372 hu p6
    let p8 := fun hu => cl198 hu p6
    let p9 := fun hu => cl470 hu a0 a1 a2
    let p10 := fun hu => cl193 hu a2
    let p11 := fun hu => cl493 hu p7 p8 p9 p5 p10
    let p12 := fun hu => cl485 hu a0 a1 a2
    let p13 := fun hu => cl316 hu a0
    let p14 := fun hu => cl495 hu p11 p6 p12 p9 p13 a2
    let p15 := of_not_ne (fun hu => cl50 p3 p14 hu)
    let p16 := fun hu => cl301 p15 hu
    let p17 := fun hu => cl348 hu p6
    let p18 := fun hu => cl424 hu p17 a1
    let p19 := fun hu => cl369 hu p6
    let p20 := fun hu => cl255 hu p6
    let p21 := fun hu => cl496 hu p16 p14 p18 p19 p20 p12
    let p22 := of_not_ne (fun hu => cl494 p21 hu p11 p6 p12 p9 a2)
    let p23 := of_not_ne (fun hu => cl38 p21 hu p12)
    let p24 := fun hu => cl270 p23 hu
    let p25 := fun hu => cl304 p15 hu
    let p26 := of_not_ne (fun hu => cl122 hu p24 p25)
    cl365 p22 p26
  have cl498 : col 9 ≠ 0 → col 30 ≠ 0 → col 31 = 1 → col 29 ≠ 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl479 a3 a2 hu a6
    let p1 := of_not_ne (fun hu => cl38 a0 hu p0)
    let p2 := fun hu => cl270 p1 hu
    let p3 := of_not_ne (fun hu => cl122 a1 p2 hu)
    let p4 := fun hu => cl250 hu p3
    let p5 := fun hu => cl348 hu a2
    let p6 := fun hu => cl295 hu a5
    let p7 := fun hu => cl424 hu p5 p6
    let p8 := fun hu => cl255 hu a2
    let p9 := fun hu => cl443 hu p4 p7 p8
    let p10 := fun hu => cl396 a2 hu
    let p11 := fun hu => cl402 a2 hu
    let p12 := fun hu => cl497 hu p6 a6
    let p13 := of_not_ne (fun hu => cl158 hu p11 p12)
    let p14 := fun hu => cl410 hu p13
    let p15 := fun hu => cl478 hu a2 a0 a6
    let p16 := of_not_ne (fun hu => cl118 hu a3 p15)
    let p17 := fun hu => cl383 hu p16
    let p18 := fun hu => cl372 hu a2
    let p19 := fun hu => cl129 a2 hu
    let p20 := fun hu => cl181 hu a6
    let p21 := fun hu => cl448 p8 p7 a3 p17 p18 a4 hu p19 p6 p20
    let p22 := of_not_ne (fun hu => cl154 p14 p21 hu)
    let p23 := fun hu => cl409 hu p22
    let p24 := of_not_ne (fun hu => cl142 hu p10 p23)
    let p25 := fun hu => cl356 hu p24
    let p26 := fun hu => cl361 hu a5
    let p27 := of_not_ne (fun hu => cl82 p25 hu p26)
    let p28 := fun hu => cl354 p27 hu
    let p29 := fun hu => cl444 hu p7 p28 p6
    let p30 := of_not_ne (fun hu => cl98 hu p9 p29)
    let p31 := fun hu => cl406 hu p22
    let p32 := of_not_ne (fun hu => cl134 hu p28 p31)
    cl377 p30 p32
  have cl499 : col 24 ≠ 2 → col 9 = 0 → col 38 ≠ 0 → col 15 ≠ 0 → col 9 ≠ 2 → col 35 ≠ 1 → col 22 ≠ 1 → col 7 ≠ 1 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl39 a1 hu
    let p1 := fun hu => cl269 a1 hu
    let p2 := of_not_ne (fun hu => cl469 a4 p0 p1 a0 hu a3 a6 a7)
    let p3 := fun hu => cl306 p2 hu
    let p4 := of_not_ne (fun hu => cl154 a2 p3 hu)
    let p5 := fun hu => cl409 hu p4
    let p6 := of_not_ne (fun hu => cl142 hu a5 p5)
    let p7 := fun hu => cl356 hu p6
    let p8 := fun hu => cl300 p2 hu
    let p9 := of_not_ne (fun hu => cl98 hu p8 a0)
    let p10 := fun hu => cl377 p9 hu
    let p11 := fun hu => cl406 hu p4
    let p12 := of_not_ne (fun hu => cl134 p10 hu p11)
    let p13 := fun hu => cl354 hu p12
    cl82 p7 p13 a8
  have cl500 : col 33 = 1 → col 38 ≠ 0 → col 35 ≠ 1 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl354 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu p0 a3)
    let p2 := fun hu => cl356 p1 hu
    let p3 := fun hu => cl405 a0 hu
    let p4 := of_not_ne (fun hu => cl154 a1 p3 hu)
    let p5 := fun hu => cl409 hu p4
    cl142 p2 a2 p5
  have cl501 : col 31 = 1 → col 29 ≠ 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl348 hu a0
    let p1 := fun hu => cl295 hu a3
    let p2 := fun hu => cl424 hu p0 p1
    let p3 := fun hu => cl402 a0 hu
    let p4 := fun hu => cl497 hu p1 a4
    let p5 := of_not_ne (fun hu => cl158 hu p3 p4)
    let p6 := fun hu => cl410 hu p5
    let p7 := fun hu => cl396 a0 hu
    let p8 := fun hu => cl361 hu a3
    let p9 := fun hu => cl500 hu p6 p7 p8
    let p10 := fun hu => cl444 hu p2 p9 p1
    let p11 := fun hu => cl479 a1 a0 hu a4
    let p12 := fun hu => cl369 hu a0
    let p13 := fun hu => cl255 hu a0
    let p14 := fun hu => cl499 p10 hu p6 p2 p11 p7 p12 p13 p8
    let p15 := of_not_ne (fun hu => cl494 p14 hu a1 a0 p11 a2 a4)
    let p16 := of_not_ne (fun hu => cl498 p14 hu a0 a1 a2 a3 a4)
    cl365 p15 p16
  have cl502 : col 38 = 2 → col 12 ≠ 0 → col 33 ≠ 1 → col 24 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl406 hu a0
    let p1 := of_not_ne (fun hu => cl134 hu a2 p0)
    let p2 := fun hu => cl377 hu p1
    let p3 := fun hu => cl307 hu a0
    let p4 := of_not_ne (fun hu => cl50 a1 hu p3)
    let p5 := fun hu => cl300 p4 hu
    cl98 p2 p5 a3
  have cl503 : col 30 = 0 → col 9 ≠ 2 → col 8 ≠ 1 → col 36 ≠ 2 → col 32 ≠ 2 → col 13 ≠ 0 → col 33 ≠ 1 → col 38 ≠ 0 → col 24 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl269 hu a0
    let p1 := of_not_ne (fun hu => cl38 p0 hu a1)
    let p2 := fun hu => cl267 p1 hu
    let p3 := fun hu => cl365 hu a0
    let p4 := fun hu => cl302 hu a0
    let p5 := fun hu => cl502 hu p4 a6 a8
    let p6 := of_not_ne (fun hu => cl154 a7 hu p5)
    let p7 := fun hu => cl306 hu p6
    let p8 := of_not_ne (fun hu => cl50 p4 p7 hu)
    let p9 := fun hu => cl298 p8 hu
    let p10 := of_not_ne (fun hu => cl54 a5 hu p9)
    let p11 := fun hu => cl309 p10 hu
    let p12 := of_not_ne (fun hu => cl86 p3 p11 hu)
    let p13 := fun hu => cl364 p12 hu
    let p14 := of_not_ne (fun hu => cl102 hu p2 p13)
    let p15 := fun hu => cl380 p14 hu
    let p16 := of_not_ne (fun hu => cl118 p15 a9 hu)
    let p17 := fun hu => cl261 p1 hu
    let p18 := fun hu => cl181 hu a11
    let p19 := of_not_ne (fun hu => cl425 p16 p0 hu p17 a2 p18)
    let p20 := fun hu => cl185 hu p19
    let p21 := fun hu => cl312 p10 hu
    let p22 := of_not_ne (fun hu => cl130 hu p21 a4)
    let p23 := fun hu => cl338 hu p22
    let p24 := of_not_ne (fun hu => cl70 p23 hu a10)
    let p25 := fun hu => cl342 p24 hu
    let p26 := of_not_ne (fun hu => cl146 hu p25 a3)
    let p27 := fun hu => cl236 hu p26
    let p28 := fun hu => cl235 hu p16
    let p29 := of_not_ne (fun hu => cl22 p27 hu p28)
    let p30 := fun hu => cl183 hu p29
    let p31 := fun hu => cl193 hu a11
    cl6 p20 p30 p31
  have cl505 : col 9 = 0 → col 4 ≠ 0 → col 8 ≠ 1 → col 36 ≠ 2 → col 32 ≠ 2 → col 14 ≠ 2 → col 13 ≠ 0 → col 29 ≠ 1 → col 17 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl260 a0 hu
    let p1 := of_not_ne (fun hu => cl58 p0 hu a5)
    let p2 := fun hu => cl225 hu p1
    let p3 := of_not_ne (fun hu => cl18 a1 p2 hu)
    let p4 := fun hu => cl181 hu a9
    let p5 := of_not_ne (fun hu => cl426 p3 hu a2 p4)
    let p6 := fun hu => cl185 hu p5
    let p7 := fun hu => cl193 hu a9
    let p8 := of_not_ne (fun hu => cl6 p6 hu p7)
    let p9 := fun hu => cl183 p8 hu
    let p10 := fun hu => cl383 p5 hu
    let p11 := of_not_ne (fun hu => cl118 p10 a7 hu)
    let p12 := fun hu => cl235 hu p11
    let p13 := of_not_ne (fun hu => cl22 hu p9 p12)
    let p14 := fun hu => cl236 p13 hu
    let p15 := of_not_ne (fun hu => cl146 p14 hu a3)
    let p16 := fun hu => cl342 hu p15
    let p17 := of_not_ne (fun hu => cl70 hu p16 a8)
    let p18 := fun hu => cl338 p17 hu
    let p19 := of_not_ne (fun hu => cl130 p18 hu a4)
    let p20 := fun hu => cl312 hu p19
    let p21 := fun hu => cl332 p17 hu
    let p22 := fun hu => cl266 a0 hu
    let p23 := fun hu => cl229 p3 hu
    let p24 := of_not_ne (fun hu => cl102 p22 hu p23)
    let p25 := fun hu => cl363 hu p24
    let p26 := of_not_ne (fun hu => cl86 p21 p25 hu)
    let p27 := fun hu => cl310 hu p26
    cl54 a6 p20 p27
  have cl506 : col 9 ≠ 2 → col 9 ≠ 0 → col 8 ≠ 1 → col 36 ≠ 2 → col 32 ≠ 2 → col 22 ≠ 2 → col 13 ≠ 0 → col 33 ≠ 1 → col 38 ≠ 0 → col 24 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := of_not_ne (fun hu => cl38 a1 hu a0)
    let p1 := fun hu => cl264 p0 hu
    let p2 := of_not_ne (fun hu => cl90 hu p1 a5)
    let p3 := fun hu => cl242 hu p2
    let p4 := fun hu => cl503 hu a0 a2 a3 a4 a6 a7 a8 a9 a10 a11 a12
    let p5 := fun hu => cl270 p0 hu
    let p6 := of_not_ne (fun hu => cl122 p4 p5 hu)
    let p7 := fun hu => cl250 hu p6
    let p8 := of_not_ne (fun hu => cl26 p3 hu p7)
    let p9 := fun hu => cl246 p8 hu
    let p10 := of_not_ne (fun hu => cl98 hu p9 a9)
    let p11 := of_not_ne (fun hu => cl454 p10 a0 p4 p1 hu)
    let p12 := fun hu => cl299 hu p10
    let p13 := fun hu => cl502 hu p12 a7 a9
    let p14 := of_not_ne (fun hu => cl154 a8 hu p13)
    cl306 p11 p14
  have cl507 : col 17 = 0 → col 21 ≠ 1 → col 32 ≠ 2 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl338 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a2)
    let p2 := fun hu => cl312 hu p1
    let p3 := fun hu => cl332 a0 hu
    let p4 := of_not_ne (fun hu => cl86 p3 a1 hu)
    let p5 := fun hu => cl310 hu p4
    cl54 a3 p2 p5
  have cl508 : col 29 = 2 → col 5 ≠ 0 → col 26 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl385 hu a0
    let p1 := of_not_ne (fun hu => cl106 hu a2 p0)
    let p2 := fun hu => cl185 hu p1
    let p3 := fun hu => cl235 hu a0
    let p4 := of_not_ne (fun hu => cl22 a1 hu p3)
    let p5 := fun hu => cl183 hu p4
    cl6 p2 p5 a3
  have cl509 : col 29 = 0 → col 25 ≠ 2 → col 4 ≠ 0 → col 8 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl383 hu a0
    let p1 := fun hu => cl426 hu p0 a3 a4
    let p2 := of_not_ne (fun hu => cl18 a2 hu p1)
    let p3 := fun hu => cl380 hu a0
    let p4 := of_not_ne (fun hu => cl102 p3 hu a1)
    cl228 p2 p4
  have cl510 : col 39 = 0 → col 35 ≠ 1 → col 33 ≠ 1 → col 38 ≠ 0 → col 24 ≠ 2 → col 31 ≠ 1 → col 29 ≠ 1 → col 17 ≠ 2 → col 20 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl401 hu a0
    let p1 := of_not_ne (fun hu => cl126 p0 a5 hu)
    let p2 := fun hu => cl397 p1 hu
    let p3 := of_not_ne (fun hu => cl142 hu a1 p2)
    let p4 := fun hu => cl356 hu p3
    let p5 := of_not_ne (fun hu => cl82 p4 hu a8)
    let p6 := fun hu => cl327 hu p5
    let p7 := fun hu => cl331 hu p1
    let p8 := of_not_ne (fun hu => cl66 hu p6 p7)
    let p9 := fun hu => cl272 hu p8
    let p10 := fun hu => cl283 hu a9
    let p11 := of_not_ne (fun hu => cl42 p9 hu p10)
    let p12 := fun hu => cl276 p11 hu
    let p13 := fun hu => cl388 hu p1
    let p14 := of_not_ne (fun hu => cl110 hu p12 p13)
    let p15 := fun hu => cl176 hu p14
    let p16 := fun hu => cl181 hu a9
    let p17 := of_not_ne (fun hu => cl2 p15 hu p16)
    let p18 := fun hu => cl171 p17 hu
    let p19 := fun hu => cl259 hu p1
    let p20 := of_not_ne (fun hu => cl34 hu p18 p19)
    let p21 := fun hu => cl221 hu p20
    let p22 := fun hu => cl400 p1 hu
    let p23 := fun hu => cl394 p1 hu
    let p24 := fun hu => cl319 hu p1
    let p25 := fun hu => cl314 hu a0
    let p26 := fun hu => cl505 hu p21 p18 p22 p23 p24 p25 a6 a7 a9
    let p27 := fun hu => cl370 hu p1
    let p28 := of_not_ne (fun hu => cl506 hu p26 p18 p22 p23 p27 p25 a2 a3 a4 a6 a7 a9)
    let p29 := fun hu => cl268 p28 hu
    let p30 := fun hu => cl509 hu p29 p21 p18 p16
    let p31 := of_not_ne (fun hu => cl118 p30 a6 hu)
    let p32 := fun hu => cl174 p17 hu
    let p33 := fun hu => cl193 hu a9
    let p34 := of_not_ne (fun hu => cl508 p31 hu p32 p33)
    let p35 := fun hu => cl236 p34 hu
    let p36 := of_not_ne (fun hu => cl146 p35 hu p22)
    let p37 := fun hu => cl342 hu p36
    let p38 := of_not_ne (fun hu => cl70 hu p37 a7)
    let p39 := of_not_ne (fun hu => cl507 p38 hu p23 p25)
    let p40 := fun hu => cl366 p39 hu
    let p41 := fun hu => cl271 p28 hu
    let p42 := of_not_ne (fun hu => cl122 hu p40 p41)
    let p43 := fun hu => cl302 hu p42
    let p44 := fun hu => cl309 hu p39
    let p45 := of_not_ne (fun hu => cl54 p25 p44 hu)
    let p46 := fun hu => cl298 hu p45
    let p47 := of_not_ne (fun hu => cl50 p43 hu p46)
    let p48 := fun hu => cl502 hu p43 a2 a4
    let p49 := of_not_ne (fun hu => cl154 a3 hu p48)
    cl306 p47 p49
  have cl511 : col 35 ≠ 1 → col 33 ≠ 1 → col 38 ≠ 0 → col 24 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl501 hu a4 a5 a6 a7
    let p1 := fun hu => cl361 hu a6
    let p2 := fun hu => cl510 hu a0 a1 a2 a3 p0 a4 a5 p1 a7
    let p3 := fun hu => cl295 hu a6
    let p4 := fun hu => cl497 hu p3 a7
    let p5 := of_not_ne (fun hu => cl158 p2 hu p4)
    let p6 := fun hu => cl411 hu p5
    let p7 := of_not_ne (fun hu => cl154 a2 p6 hu)
    let p8 := fun hu => cl406 hu p7
    let p9 := of_not_ne (fun hu => cl134 hu a1 p8)
    let p10 := fun hu => cl353 hu p9
    let p11 := of_not_ne (fun hu => cl82 p10 hu p1)
    let p12 := fun hu => cl327 hu p11
    let p13 := fun hu => cl409 hu p7
    let p14 := of_not_ne (fun hu => cl142 hu a0 p13)
    let p15 := fun hu => cl395 hu p14
    let p16 := of_not_ne (fun hu => cl126 p15 p0 hu)
    let p17 := fun hu => cl331 hu p16
    let p18 := of_not_ne (fun hu => cl66 hu p12 p17)
    let p19 := fun hu => cl272 hu p18
    let p20 := fun hu => cl280 hu a6
    let p21 := of_not_ne (fun hu => cl42 p19 hu p20)
    let p22 := fun hu => cl276 p21 hu
    let p23 := fun hu => cl388 hu p16
    let p24 := of_not_ne (fun hu => cl110 hu p22 p23)
    let p25 := fun hu => cl176 hu p24
    let p26 := fun hu => cl181 hu a7
    let p27 := of_not_ne (fun hu => cl2 p25 hu p26)
    let p28 := fun hu => cl171 p27 hu
    let p29 := fun hu => cl259 hu p16
    let p30 := of_not_ne (fun hu => cl34 hu p28 p29)
    let p31 := fun hu => cl221 hu p30
    let p32 := fun hu => cl400 p16 hu
    let p33 := of_not_ne (fun hu => cl502 p7 hu a1 a3)
    let p34 := fun hu => cl296 p33 hu
    let p35 := fun hu => cl315 hu p5
    let p36 := of_not_ne (fun hu => cl54 p34 p35 hu)
    let p37 := fun hu => cl313 p36 hu
    let p38 := fun hu => cl319 hu p16
    let p39 := fun hu => cl505 hu p31 p28 p32 p37 p38 p34 a4 a5 a7
    let p40 := fun hu => cl370 hu p16
    let p41 := of_not_ne (fun hu => cl506 hu p39 p28 p32 p37 p40 p34 a1 a2 a3 a4 a5 a7)
    let p42 := fun hu => cl268 p41 hu
    let p43 := fun hu => cl509 hu p42 p31 p28 p26
    let p44 := of_not_ne (fun hu => cl118 p43 a4 hu)
    let p45 := fun hu => cl174 p27 hu
    let p46 := fun hu => cl193 hu a7
    let p47 := of_not_ne (fun hu => cl508 p44 hu p45 p46)
    let p48 := fun hu => cl236 p47 hu
    let p49 := fun hu => cl302 p33 hu
    let p50 := fun hu => cl271 p41 hu
    let p51 := of_not_ne (fun hu => cl122 p49 hu p50)
    let p52 := fun hu => cl366 hu p51
    let p53 := fun hu => cl507 hu p52 p37 p34
    let p54 := of_not_ne (fun hu => cl70 p53 hu a5)
    let p55 := fun hu => cl342 p54 hu
    cl146 p48 p55 p32
  have cl512 : col 33 ≠ 1 → col 38 ≠ 0 → col 24 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl511 hu a0 a1 a2 a3 a4 a5 a6)
    let p1 := fun hu => cl357 hu p0
    let p2 := fun hu => cl361 hu a5
    let p3 := of_not_ne (fun hu => cl82 hu p1 p2)
    let p4 := fun hu => cl353 p3 hu
    let p5 := fun hu => cl408 p0 hu
    let p6 := of_not_ne (fun hu => cl154 a1 p5 hu)
    let p7 := fun hu => cl406 hu p6
    cl134 p4 a0 p7
  have cl513 : col 31 = 2 → col 27 ≠ 1 → col 16 ≠ 0 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl388 hu a0
    let p1 := of_not_ne (fun hu => cl110 hu a1 p0)
    let p2 := fun hu => cl275 hu p1
    let p3 := fun hu => cl331 hu a0
    let p4 := of_not_ne (fun hu => cl66 a2 hu p3)
    let p5 := fun hu => cl273 hu p4
    cl42 p2 p5 a3
  have cl514 : col 29 = 2 → col 4 ≠ 2 → col 23 ≠ 0 → col 22 ≠ 0 → col 18 ≠ 0 → col 14 ≠ 0 → col 7 ≠ 0 → col 26 ≠ 1 → col 6 ≠ 0 → col 24 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl418 hu
    let p2 := of_not_ne (fun hu => cl508 a0 hu a7 a10)
    let p3 := fun hu => cl23 p2 hu
    let p4 := fun hu => cl194 hu p2
    let p5 := fun hu => cl465 hu p3 p4 a10
    let p6 := of_not_ne (fun hu => cl138 p1 p5 hu)
    let p7 := fun hu => cl376 hu p6
    let p8 := of_not_ne (fun hu => cl94 a2 hu p7)
    let p9 := fun hu => cl351 hu p8
    let p10 := of_not_ne (fun hu => cl78 p0 p9 hu)
    let p11 := fun hu => cl346 hu p10
    let p12 := of_not_ne (fun hu => cl74 a4 hu p11)
    let p13 := fun hu => cl321 hu p12
    let p14 := fun hu => cl433 hu p13 a6 a9
    let p15 := fun hu => cl385 hu a0
    let p16 := of_not_ne (fun hu => cl106 hu a7 p15)
    let p17 := fun hu => cl230 hu p16
    let p18 := of_not_ne (fun hu => cl18 p17 hu a1)
    let p19 := fun hu => cl228 p18 hu
    let p20 := fun hu => cl382 hu a0
    let p21 := of_not_ne (fun hu => cl102 hu p19 p20)
    let p22 := fun hu => cl266 hu p21
    let p23 := fun hu => cl434 hu p19 a1 a5
    let p24 := of_not_ne (fun hu => cl38 p22 hu p23)
    let p25 := fun hu => cl264 p24 hu
    let p26 := of_not_ne (fun hu => cl90 a3 p25 hu)
    let p27 := fun hu => cl244 hu p26
    cl26 a8 p14 p27
  have cl515 : col 0 = 1 → col 12 ≠ 0 → col 6 ≠ 0 → col 16 ≠ 0 → col 24 ≠ 2 → col 31 ≠ 1 → col 29 ≠ 1 → col 17 ≠ 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl177 a0 hu
    let p2 := fun hu => cl283 hu a9
    let p3 := fun hu => cl513 hu p1 a3 p2
    let p4 := of_not_ne (fun hu => cl126 hu a5 p3)
    let p5 := fun hu => cl257 hu p4
    let p6 := fun hu => cl171 a0 hu
    let p7 := of_not_ne (fun hu => cl34 p5 p6 hu)
    let p8 := fun hu => cl223 hu p7
    let p9 := fun hu => cl371 hu p4
    let p10 := fun hu => cl368 hu p4
    let p11 := fun hu => cl347 hu p4
    let p12 := fun hu => cl317 hu p4
    let p13 := fun hu => cl254 hu p4
    let p14 := fun hu => cl174 a0 hu
    let p15 := fun hu => cl193 hu a9
    let p16 := fun hu => cl514 hu p8 p9 p10 p11 p12 p13 p14 a2 a4 p15
    let p17 := of_not_ne (fun hu => cl118 hu a6 p16)
    let p18 := fun hu => cl392 p4 hu
    let p19 := fun hu => cl335 hu p17
    let p20 := of_not_ne (fun hu => cl70 p19 hu a7)
    let p21 := fun hu => cl339 p20 hu
    let p22 := of_not_ne (fun hu => cl130 p18 p21 hu)
    let p23 := fun hu => cl313 hu p22
    let p24 := of_not_ne (fun hu => cl490 p17 p4 hu a7 a1 p23 a8)
    let p25 := fun hu => cl265 p24 hu
    let p26 := of_not_ne (fun hu => cl482 hu a4 p4 p25 a8)
    let p27 := fun hu => cl345 p26 hu
    let p28 := fun hu => cl418 hu
    let p29 := fun hu => cl197 hu p4
    let p30 := fun hu => cl398 p4 hu
    let p31 := of_not_ne (fun hu => cl484 p17 hu p30 a7)
    let p32 := fun hu => cl195 hu p31
    let p33 := of_not_ne (fun hu => cl10 p29 p32 hu)
    let p34 := fun hu => cl202 p33 hu
    let p35 := of_not_ne (fun hu => cl138 p28 hu p34)
    let p36 := fun hu => cl375 hu p35
    let p37 := of_not_ne (fun hu => cl94 p9 p36 hu)
    let p38 := fun hu => cl352 hu p37
    cl78 p0 p27 p38
  have cl516 : col 29 = 0 → col 31 = 0 → col 12 ≠ 0 → col 24 ≠ 2 → col 17 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl392 a1 hu
    let p2 := fun hu => cl335 hu a0
    let p3 := of_not_ne (fun hu => cl70 p2 hu a4)
    let p4 := fun hu => cl339 p3 hu
    let p5 := of_not_ne (fun hu => cl130 p1 p4 hu)
    let p6 := fun hu => cl313 hu p5
    let p7 := of_not_ne (fun hu => cl490 a0 a1 hu a4 a2 p6 a5)
    let p8 := fun hu => cl265 p7 hu
    let p9 := of_not_ne (fun hu => cl482 hu a3 a1 p8 a5)
    let p10 := fun hu => cl345 p9 hu
    let p11 := fun hu => cl371 hu a1
    let p12 := fun hu => cl418 hu
    let p13 := fun hu => cl197 hu a1
    let p14 := fun hu => cl398 a1 hu
    let p15 := of_not_ne (fun hu => cl484 a0 hu p14 a4)
    let p16 := fun hu => cl195 hu p15
    let p17 := of_not_ne (fun hu => cl10 p13 p16 hu)
    let p18 := fun hu => cl202 p17 hu
    let p19 := of_not_ne (fun hu => cl138 p12 hu p18)
    let p20 := fun hu => cl375 hu p19
    let p21 := of_not_ne (fun hu => cl94 p11 p20 hu)
    let p22 := fun hu => cl352 hu p21
    cl78 p0 p10 p22
  have cl517 : col 25 = 0 → col 9 ≠ 2 → col 4 ≠ 1 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl266 hu a0
    let p1 := of_not_ne (fun hu => cl38 p0 hu a1)
    let p2 := fun hu => cl261 p1 hu
    let p3 := fun hu => cl227 hu a0
    let p4 := of_not_ne (fun hu => cl18 p3 a2 hu)
    let p5 := fun hu => cl226 p4 hu
    cl58 a3 p2 p5
  have cl518 : col 31 = 0 → col 26 ≠ 0 → col 12 ≠ 0 → col 24 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → col 11 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl371 hu a0
    let p2 := fun hu => cl418 hu
    let p3 := fun hu => cl197 hu a0
    let p4 := fun hu => cl516 hu a0 a2 a3 a5 a6
    let p5 := of_not_ne (fun hu => cl118 p4 a4 hu)
    let p6 := fun hu => cl385 hu p5
    let p7 := of_not_ne (fun hu => cl106 a1 hu p6)
    let p8 := fun hu => cl186 hu p7
    let p9 := of_not_ne (fun hu => cl6 hu p8 a7)
    let p10 := fun hu => cl182 p9 hu
    let p11 := fun hu => cl235 hu p5
    let p12 := of_not_ne (fun hu => cl22 p10 hu p11)
    let p13 := fun hu => cl195 hu p12
    let p14 := of_not_ne (fun hu => cl10 p3 p13 hu)
    let p15 := fun hu => cl202 p14 hu
    let p16 := of_not_ne (fun hu => cl138 p2 hu p15)
    let p17 := fun hu => cl375 hu p16
    let p18 := of_not_ne (fun hu => cl94 p1 p17 hu)
    let p19 := fun hu => cl352 hu p18
    let p20 := of_not_ne (fun hu => cl78 p0 hu p19)
    let p21 := fun hu => cl345 hu p20
    let p22 := fun hu => cl424 hu p21 a6
    let p23 := of_not_ne (fun hu => cl477 a0 a3 p22 p21 hu)
    let p24 := fun hu => cl265 hu p23
    let p25 := fun hu => cl231 hu p7
    let p26 := fun hu => cl317 hu a0
    let p27 := fun hu => cl517 hu p24 p25 p26
    let p28 := fun hu => cl382 hu p5
    let p29 := of_not_ne (fun hu => cl102 p27 hu p28)
    let p30 := fun hu => cl363 hu p29
    let p31 := of_not_ne (fun hu => cl487 a3 p29 p21 a0 p24 hu a6)
    let p32 := fun hu => cl313 p31 hu
    let p33 := fun hu => cl56 hu p31
    let p34 := fun hu => cl507 hu p30 p32 p33
    let p35 := of_not_ne (fun hu => cl70 p34 hu a5)
    let p36 := fun hu => cl392 a0 hu
    let p37 := of_not_ne (fun hu => cl130 p36 hu p32)
    cl339 p35 p37
  have cl519 : col 9 = 0 → col 22 ≠ 2 → col 30 ≠ 1 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl263 a0 hu
    let p1 := of_not_ne (fun hu => cl90 p0 hu a1)
    let p2 := fun hu => cl243 hu p1
    let p3 := fun hu => cl269 a0 hu
    let p4 := of_not_ne (fun hu => cl122 p3 a2 hu)
    let p5 := fun hu => cl250 hu p4
    cl26 a3 p2 p5
  have cl520 : col 9 = 1 → col 4 ≠ 1 → col 36 ≠ 2 → col 32 ≠ 2 → col 14 ≠ 2 → col 26 ≠ 0 → col 13 ≠ 1 → col 29 ≠ 1 → col 17 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl261 a0 hu
    let p1 := of_not_ne (fun hu => cl58 hu p0 a4)
    let p2 := fun hu => cl224 hu p1
    let p3 := of_not_ne (fun hu => cl18 p2 a1 hu)
    let p4 := fun hu => cl232 p3 hu
    let p5 := of_not_ne (fun hu => cl106 a5 hu p4)
    let p6 := fun hu => cl186 hu p5
    let p7 := of_not_ne (fun hu => cl6 hu p6 a9)
    let p8 := fun hu => cl182 p7 hu
    let p9 := fun hu => cl267 a0 hu
    let p10 := fun hu => cl229 p3 hu
    let p11 := of_not_ne (fun hu => cl102 hu p9 p10)
    let p12 := fun hu => cl380 p11 hu
    let p13 := of_not_ne (fun hu => cl118 p12 a7 hu)
    let p14 := fun hu => cl235 hu p13
    let p15 := of_not_ne (fun hu => cl22 p8 hu p14)
    let p16 := fun hu => cl237 p15 hu
    let p17 := of_not_ne (fun hu => cl146 hu p16 a2)
    let p18 := fun hu => cl341 hu p17
    let p19 := of_not_ne (fun hu => cl70 p18 hu a8)
    let p20 := fun hu => cl339 p19 hu
    let p21 := of_not_ne (fun hu => cl130 hu p20 a3)
    let p22 := fun hu => cl311 hu p21
    let p23 := fun hu => cl362 hu p11
    let p24 := fun hu => cl333 p19 hu
    let p25 := of_not_ne (fun hu => cl86 p23 p24 hu)
    let p26 := fun hu => cl310 hu p25
    cl54 p22 a6 p26
  have cl521 : col 17 = 1 → col 21 ≠ 0 → col 32 ≠ 2 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl339 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu p0 a2)
    let p2 := fun hu => cl311 hu p1
    let p3 := fun hu => cl333 a0 hu
    let p4 := of_not_ne (fun hu => cl86 a1 p3 hu)
    let p5 := fun hu => cl310 hu p4
    cl54 p2 a3 p5
  have cl522 : col 38 ≠ 0 → col 24 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl512 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl378 hu p0
    let p2 := of_not_ne (fun hu => cl98 hu p1 a1)
    let p3 := fun hu => cl299 hu p2
    let p4 := fun hu => cl405 p0 hu
    let p5 := of_not_ne (fun hu => cl154 a0 p4 hu)
    let p6 := fun hu => cl307 hu p5
    let p7 := of_not_ne (fun hu => cl50 p3 hu p6)
    let p8 := fun hu => cl303 p7 hu
    let p9 := fun hu => cl245 hu p2
    let p10 := fun hu => cl354 hu p0
    let p11 := fun hu => cl361 hu a4
    let p12 := of_not_ne (fun hu => cl82 hu p10 p11)
    let p13 := fun hu => cl326 hu p12
    let p14 := fun hu => cl501 hu a2 a3 a4 a5
    let p15 := fun hu => cl295 hu a4
    let p16 := fun hu => cl515 hu p3 p9 p13 a1 p14 a2 a3 p15 a5
    let p17 := fun hu => cl181 hu a5
    let p18 := of_not_ne (fun hu => cl2 hu p16 p17)
    let p19 := fun hu => cl173 p18 hu
    let p20 := fun hu => cl193 hu a5
    let p21 := fun hu => cl518 hu p19 p3 a1 a2 a3 p15 p20
    let p22 := of_not_ne (fun hu => cl126 p21 p14 hu)
    let p23 := fun hu => cl370 hu p22
    let p24 := fun hu => cl519 hu p23 p8 p9
    let p25 := fun hu => cl170 p18 hu
    let p26 := fun hu => cl259 hu p22
    let p27 := of_not_ne (fun hu => cl34 p25 hu p26)
    let p28 := fun hu => cl222 hu p27
    let p29 := fun hu => cl400 p22 hu
    let p30 := fun hu => cl394 p22 hu
    let p31 := fun hu => cl319 hu p22
    let p32 := fun hu => cl297 p7 hu
    let p33 := fun hu => cl520 hu p28 p29 p30 p31 p19 p32 a2 a3 p20
    let p34 := of_not_ne (fun hu => cl38 p24 p33 hu)
    let p35 := fun hu => cl271 p34 hu
    let p36 := of_not_ne (fun hu => cl122 hu p8 p35)
    let p37 := fun hu => cl365 hu p36
    let p38 := fun hu => cl521 hu p37 p30 p32
    let p39 := of_not_ne (fun hu => cl70 hu p38 a3)
    let p40 := fun hu => cl341 p39 hu
    let p41 := of_not_ne (fun hu => cl146 p40 hu p29)
    let p42 := fun hu => cl237 hu p41
    let p43 := fun hu => cl335 p39 hu
    let p44 := of_not_ne (fun hu => cl118 p43 a2 hu)
    let p45 := fun hu => cl235 hu p44
    let p46 := of_not_ne (fun hu => cl22 hu p42 p45)
    let p47 := fun hu => cl182 hu p46
    let p48 := fun hu => cl385 hu p44
    let p49 := of_not_ne (fun hu => cl106 p19 hu p48)
    let p50 := fun hu => cl186 hu p49
    cl6 p47 p50 p20
  have cl523 : col 17 = 0 → col 26 ≠ 0 → col 36 ≠ 2 → col 29 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl341 a0 hu
    let p1 := of_not_ne (fun hu => cl146 p0 hu a2)
    let p2 := fun hu => cl237 hu p1
    let p3 := fun hu => cl335 a0 hu
    let p4 := of_not_ne (fun hu => cl118 p3 a3 hu)
    let p5 := fun hu => cl235 hu p4
    let p6 := of_not_ne (fun hu => cl22 hu p2 p5)
    let p7 := fun hu => cl182 hu p6
    let p8 := fun hu => cl385 hu p4
    let p9 := of_not_ne (fun hu => cl106 a1 hu p8)
    let p10 := fun hu => cl186 hu p9
    cl6 p7 p10 a4
  have cl524 : col 31 = 2 → col 13 ≠ 1 → col 35 ≠ 0 → col 12 ≠ 0 → col 24 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → col 20 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl370 hu a0
    let p1 := fun hu => cl397 a0 hu
    let p2 := of_not_ne (fun hu => cl142 a2 hu p1)
    let p3 := fun hu => cl357 hu p2
    let p4 := of_not_ne (fun hu => cl82 hu p3 a7)
    let p5 := fun hu => cl326 hu p4
    let p6 := fun hu => cl283 hu a8
    let p7 := of_not_ne (fun hu => cl513 a0 hu p5 p6)
    let p8 := fun hu => cl177 hu p7
    let p9 := fun hu => cl181 hu a8
    let p10 := of_not_ne (fun hu => cl2 hu p8 p9)
    let p11 := fun hu => cl173 p10 hu
    let p12 := fun hu => cl400 a0 hu
    let p13 := fun hu => cl193 hu a8
    let p14 := fun hu => cl523 hu p11 p12 a5 p13
    let p15 := of_not_ne (fun hu => cl70 p14 hu a6)
    let p16 := fun hu => cl394 a0 hu
    let p17 := of_not_ne (fun hu => cl521 p15 hu p16 a1)
    let p18 := fun hu => cl308 hu p17
    let p19 := of_not_ne (fun hu => cl54 p18 a1 hu)
    let p20 := fun hu => cl298 hu p19
    let p21 := of_not_ne (fun hu => cl50 a3 hu p20)
    let p22 := fun hu => cl303 p21 hu
    let p23 := fun hu => cl300 p21 hu
    let p24 := of_not_ne (fun hu => cl98 hu p23 a4)
    let p25 := fun hu => cl245 hu p24
    let p26 := fun hu => cl519 hu p0 p22 p25
    let p27 := fun hu => cl170 p10 hu
    let p28 := fun hu => cl259 hu a0
    let p29 := of_not_ne (fun hu => cl34 p27 hu p28)
    let p30 := fun hu => cl222 hu p29
    let p31 := fun hu => cl319 hu a0
    let p32 := fun hu => cl520 hu p30 p12 p16 p31 p11 a1 a5 a6 p13
    let p33 := fun hu => cl365 p17 hu
    let p34 := of_not_ne (fun hu => cl122 p33 p22 hu)
    let p35 := fun hu => cl271 hu p34
    cl38 p26 p32 p35
  have cl525 : col 24 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl522 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl305 hu p0
    let p2 := fun hu => cl501 hu a1 a2 a3 a4
    let p3 := fun hu => cl410 p0 hu
    let p4 := fun hu => cl295 hu a3
    let p5 := fun hu => cl497 hu p4 a4
    let p6 := of_not_ne (fun hu => cl158 p3 hu p5)
    let p7 := fun hu => cl315 hu p6
    let p8 := fun hu => cl407 hu p0
    let p9 := fun hu => cl361 hu a3
    let p10 := fun hu => cl524 hu p7 p8 p1 a0 a1 a2 p9 a4
    let p11 := of_not_ne (fun hu => cl126 hu p2 p10)
    let p12 := fun hu => cl193 hu a4
    let p13 := of_not_ne (fun hu => cl518 p11 hu p1 a0 a1 a2 p4 p12)
    let p14 := fun hu => cl173 hu p13
    let p15 := fun hu => cl181 hu a4
    let p16 := of_not_ne (fun hu => cl2 p14 hu p15)
    let p17 := fun hu => cl329 hu p11
    let p18 := of_not_ne (fun hu => cl515 p16 p1 hu p17 a0 p2 a1 a2 p4 a4)
    let p19 := fun hu => cl245 p18 hu
    let p20 := of_not_ne (fun hu => cl98 p19 hu a0)
    let p21 := fun hu => cl300 hu p20
    let p22 := of_not_ne (fun hu => cl50 p1 p21 hu)
    let p23 := fun hu => cl107 p13 hu
    let p24 := fun hu => cl516 hu p11 p1 a0 a2 p4
    let p25 := fun hu => cl368 hu p11
    let p26 := fun hu => cl317 hu p11
    let p27 := fun hu => cl257 hu p11
    let p28 := fun hu => cl248 p18 hu
    let p29 := of_not_ne (fun hu => cl439 p23 p24 p15 p25 p26 p27 p28 a2 p21 hu)
    cl298 p22 p29
  have cl526 : col 33 = 0 → col 38 ≠ 1 → col 35 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl353 hu a0
    let p1 := of_not_ne (fun hu => cl82 p0 hu a3)
    let p2 := fun hu => cl357 p1 hu
    let p3 := fun hu => cl404 a0 hu
    let p4 := of_not_ne (fun hu => cl154 p3 a1 hu)
    let p5 := fun hu => cl409 hu p4
    cl142 a2 p2 p5
  have cl527 : col 29 = 0 → col 13 ≠ 1 → col 31 = 0 → col 24 = 2 → col 17 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl392 a2 hu
    let p1 := fun hu => cl335 hu a0
    let p2 := of_not_ne (fun hu => cl70 p1 hu a4)
    let p3 := fun hu => cl339 p2 hu
    let p4 := of_not_ne (fun hu => cl130 p0 p3 hu)
    let p5 := fun hu => cl313 hu p4
    let p6 := of_not_ne (fun hu => cl54 hu a1 p5)
    let p7 := fun hu => cl296 hu p6
    let p8 := of_not_ne (fun hu => cl490 a0 a2 hu a4 p7 p5 a5)
    let p9 := fun hu => cl271 p8 hu
    let p10 := of_not_ne (fun hu => cl481 a3 hu p9 p7)
    let p11 := fun hu => cl368 hu a2
    let p12 := fun hu => cl265 p8 hu
    let p13 := of_not_ne (fun hu => cl90 p11 hu p12)
    cl243 p10 p13
  have cl528 : col 9 ≠ 2 → col 13 ≠ 2 → col 12 ≠ 0 → col 4 ≠ 1 → col 25 ≠ 2 → col 18 ≠ 1 → col 31 = 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl317 hu a6
    let p1 := fun hu => cl517 hu a0 a3 p0
    let p2 := fun hu => cl488 hu a5 a6 a0 a2 a1 a7
    cl102 p1 p2 a4
  have cl529 : col 9 = 2 → col 12 ≠ 0 → col 22 ≠ 0 → col 24 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl271 a0 hu
    let p1 := of_not_ne (fun hu => cl481 a3 hu p0 a1)
    let p2 := fun hu => cl265 a0 hu
    let p3 := of_not_ne (fun hu => cl90 a2 hu p2)
    cl243 p1 p3
  have cl530 : col 12 ≠ 0 → col 4 ≠ 1 → col 25 ≠ 2 → col 18 ≠ 1 → col 31 = 0 → col 24 = 2 → col 17 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl368 hu a4
    let p1 := fun hu => cl529 hu a0 p0 a5
    let p2 := fun hu => cl317 hu a4
    let p3 := fun hu => cl517 hu p1 a1 p2
    let p4 := of_not_ne (fun hu => cl102 p3 hu a2)
    let p5 := fun hu => cl363 hu p4
    let p6 := of_not_ne (fun hu => cl528 p1 hu a0 a1 a2 a3 a4 a7)
    let p7 := fun hu => cl313 p6 hu
    let p8 := fun hu => cl56 hu p6
    let p9 := fun hu => cl507 hu p5 p7 p8
    let p10 := of_not_ne (fun hu => cl70 p9 hu a6)
    let p11 := fun hu => cl392 a4 hu
    let p12 := of_not_ne (fun hu => cl130 p11 hu p7)
    cl339 p10 p12
  have cl531 : col 31 = 0 → col 24 = 2 → col 29 ≠ 1 → col 17 ≠ 2 → col 39 ≠ 2 → col 20 ≠ 2 → col 11 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl392 a0 hu
    let p1 := fun hu => cl401 a0 hu
    let p2 := of_not_ne (fun hu => cl158 p1 hu a4)
    let p3 := fun hu => cl315 hu p2
    let p4 := fun hu => cl527 hu p3 a0 a1 a3 a6
    let p5 := of_not_ne (fun hu => cl118 p4 a2 hu)
    let p6 := fun hu => cl418 hu
    let p7 := fun hu => cl371 hu a0
    let p8 := fun hu => cl417 hu
    let p9 := fun hu => cl347 hu a0
    let p10 := fun hu => cl411 hu p2
    let p11 := fun hu => cl395 a0 hu
    let p12 := fun hu => cl526 hu p10 p11 a5
    let p13 := of_not_ne (fun hu => cl466 a1 hu p12 a6)
    let p14 := fun hu => cl321 p13 hu
    let p15 := of_not_ne (fun hu => cl74 p9 p14 hu)
    let p16 := fun hu => cl346 p15 hu
    let p17 := of_not_ne (fun hu => cl78 p8 hu p16)
    let p18 := fun hu => cl351 p17 hu
    let p19 := of_not_ne (fun hu => cl94 p7 p18 hu)
    let p20 := fun hu => cl376 p19 hu
    let p21 := of_not_ne (fun hu => cl138 p6 hu p20)
    let p22 := fun hu => cl197 hu a0
    let p23 := of_not_ne (fun hu => cl465 p21 hu p22 a7)
    let p24 := fun hu => cl23 hu p23
    let p25 := of_not_ne (fun hu => cl508 p5 p24 hu a7)
    let p26 := fun hu => cl231 hu p25
    let p27 := fun hu => cl382 hu p5
    let p28 := of_not_ne (fun hu => cl530 hu p26 p27 p14 a0 a1 a3 a6)
    let p29 := fun hu => cl296 p28 hu
    let p30 := of_not_ne (fun hu => cl54 p29 p3 hu)
    let p31 := fun hu => cl313 p30 hu
    let p32 := of_not_ne (fun hu => cl130 p0 hu p31)
    let p33 := fun hu => cl339 hu p32
    let p34 := of_not_ne (fun hu => cl70 hu p33 a3)
    let p35 := of_not_ne (fun hu => cl507 p34 hu p31 p29)
    let p36 := fun hu => cl363 p35 hu
    let p37 := of_not_ne (fun hu => cl102 hu p36 p27)
    let p38 := fun hu => cl302 p28 hu
    let p39 := fun hu => cl366 p35 hu
    let p40 := of_not_ne (fun hu => cl122 p38 p39 hu)
    let p41 := fun hu => cl271 hu p40
    let p42 := fun hu => cl317 hu a0
    cl517 p37 p41 p26 p42
  have cl532 : col 9 = 2 → col 12 = 0 → col 29 ≠ 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl302 a1 hu
    let p1 := fun hu => cl271 a0 hu
    let p2 := of_not_ne (fun hu => cl122 p0 hu p1)
    let p3 := fun hu => cl366 hu p2
    let p4 := of_not_ne (fun hu => cl525 hu a2 a3 a4 a5)
    let p5 := fun hu => cl295 hu a4
    let p6 := fun hu => cl497 hu p5 a5
    let p7 := fun hu => cl361 hu a4
    let p8 := fun hu => cl193 hu a5
    let p9 := fun hu => cl531 hu p4 a2 a3 p6 p7 p5 p8
    let p10 := fun hu => cl479 a2 hu a0 a5
    let p11 := of_not_ne (fun hu => cl126 p9 p10 hu)
    let p12 := fun hu => cl394 p11 hu
    let p13 := fun hu => cl296 a1 hu
    let p14 := fun hu => cl507 hu p3 p12 p13
    let p15 := of_not_ne (fun hu => cl70 p14 hu a3)
    let p16 := fun hu => cl342 p15 hu
    let p17 := fun hu => cl400 p11 hu
    let p18 := of_not_ne (fun hu => cl146 hu p16 p17)
    let p19 := fun hu => cl236 hu p18
    let p20 := fun hu => cl249 hu p2
    let p21 := fun hu => cl247 hu p4
    let p22 := of_not_ne (fun hu => cl26 hu p20 p21)
    let p23 := fun hu => cl239 p22 hu
    let p24 := fun hu => cl256 hu p11
    let p25 := of_not_ne (fun hu => cl30 p23 hu p24)
    let p26 := fun hu => cl252 p25 hu
    let p27 := of_not_ne (fun hu => cl466 p4 p26 hu p5)
    let p28 := fun hu => cl353 hu p27
    let p29 := of_not_ne (fun hu => cl82 p28 hu p7)
    let p30 := fun hu => cl327 hu p29
    let p31 := fun hu => cl331 hu p11
    let p32 := of_not_ne (fun hu => cl66 hu p30 p31)
    let p33 := fun hu => cl272 hu p32
    let p34 := fun hu => cl280 hu a4
    let p35 := of_not_ne (fun hu => cl42 p33 hu p34)
    let p36 := fun hu => cl276 p35 hu
    let p37 := fun hu => cl388 hu p11
    let p38 := of_not_ne (fun hu => cl110 hu p36 p37)
    let p39 := fun hu => cl176 hu p38
    let p40 := fun hu => cl181 hu a5
    let p41 := of_not_ne (fun hu => cl2 p39 hu p40)
    let p42 := fun hu => cl174 p41 hu
    let p43 := fun hu => cl508 hu p19 p42 p8
    let p44 := of_not_ne (fun hu => cl118 hu a2 p43)
    let p45 := fun hu => cl268 a0 hu
    let p46 := fun hu => cl171 p41 hu
    let p47 := fun hu => cl259 hu p11
    let p48 := of_not_ne (fun hu => cl34 hu p46 p47)
    let p49 := fun hu => cl221 hu p48
    cl509 p44 p45 p49 p46 p40
  have cl533 : col 9 = 0 → col 13 ≠ 0 → col 29 ≠ 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl525 hu a2 a3 a4 a5)
    let p1 := fun hu => cl263 a0 hu
    let p2 := fun hu => cl295 hu a4
    let p3 := fun hu => cl497 hu p2 a5
    let p4 := fun hu => cl361 hu a4
    let p5 := fun hu => cl193 hu a5
    let p6 := fun hu => cl531 hu p0 a2 a3 p3 p4 p2 p5
    let p7 := fun hu => cl501 hu a2 a3 a4 a5
    let p8 := of_not_ne (fun hu => cl126 p6 p7 hu)
    let p9 := fun hu => cl370 hu p8
    let p10 := of_not_ne (fun hu => cl90 p1 hu p9)
    let p11 := fun hu => cl243 hu p10
    let p12 := fun hu => cl247 hu p0
    let p13 := of_not_ne (fun hu => cl26 hu p11 p12)
    let p14 := fun hu => cl239 p13 hu
    let p15 := fun hu => cl256 hu p8
    let p16 := of_not_ne (fun hu => cl30 p14 hu p15)
    let p17 := fun hu => cl252 p16 hu
    let p18 := of_not_ne (fun hu => cl466 p0 p17 hu p2)
    let p19 := fun hu => cl353 hu p18
    let p20 := of_not_ne (fun hu => cl82 p19 hu p4)
    let p21 := fun hu => cl327 hu p20
    let p22 := fun hu => cl331 hu p8
    let p23 := of_not_ne (fun hu => cl66 hu p21 p22)
    let p24 := fun hu => cl272 hu p23
    let p25 := fun hu => cl280 hu a4
    let p26 := of_not_ne (fun hu => cl42 p24 hu p25)
    let p27 := fun hu => cl276 p26 hu
    let p28 := fun hu => cl388 hu p8
    let p29 := of_not_ne (fun hu => cl110 hu p27 p28)
    let p30 := fun hu => cl176 hu p29
    let p31 := fun hu => cl181 hu a5
    let p32 := of_not_ne (fun hu => cl2 p30 hu p31)
    let p33 := fun hu => cl171 p32 hu
    let p34 := fun hu => cl400 p8 hu
    let p35 := fun hu => cl394 p8 hu
    let p36 := fun hu => cl319 hu p8
    let p37 := of_not_ne (fun hu => cl505 a0 hu p33 p34 p35 p36 a1 a2 a3 a5)
    let p38 := fun hu => cl259 hu p8
    let p39 := of_not_ne (fun hu => cl34 hu p33 p38)
    cl221 p37 p39
  have cl534 : col 12 = 0 → col 29 ≠ 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl525 hu a1 a2 a3 a4)
    let p1 := fun hu => cl295 hu a3
    let p2 := fun hu => cl497 hu p1 a4
    let p3 := fun hu => cl361 hu a3
    let p4 := fun hu => cl193 hu a4
    let p5 := fun hu => cl531 hu p0 a1 a2 p2 p3 p1 p4
    let p6 := fun hu => cl501 hu a1 a2 a3 a4
    let p7 := of_not_ne (fun hu => cl126 p5 p6 hu)
    let p8 := fun hu => cl296 a0 hu
    let p9 := fun hu => cl533 hu p8 a1 a2 a3 a4
    let p10 := fun hu => cl532 hu a0 a1 a2 a3 a4
    let p11 := of_not_ne (fun hu => cl38 p9 hu p10)
    let p12 := fun hu => cl264 p11 hu
    let p13 := fun hu => cl370 hu p7
    let p14 := of_not_ne (fun hu => cl90 hu p12 p13)
    let p15 := fun hu => cl242 hu p14
    let p16 := fun hu => cl247 hu p0
    let p17 := of_not_ne (fun hu => cl26 p15 hu p16)
    let p18 := fun hu => cl240 p17 hu
    let p19 := fun hu => cl256 hu p7
    let p20 := of_not_ne (fun hu => cl30 hu p18 p19)
    let p21 := fun hu => cl251 p20 hu
    let p22 := of_not_ne (fun hu => cl444 p0 p21 hu p1)
    let p23 := fun hu => cl354 hu p22
    let p24 := of_not_ne (fun hu => cl82 hu p23 p3)
    let p25 := fun hu => cl326 hu p24
    let p26 := fun hu => cl280 hu a3
    let p27 := of_not_ne (fun hu => cl513 p7 hu p25 p26)
    let p28 := fun hu => cl177 hu p27
    let p29 := fun hu => cl181 hu a4
    let p30 := of_not_ne (fun hu => cl2 hu p28 p29)
    let p31 := fun hu => cl173 p30 hu
    let p32 := fun hu => cl400 p7 hu
    let p33 := fun hu => cl523 hu p31 p32 a1 p4
    let p34 := of_not_ne (fun hu => cl70 p33 hu a2)
    let p35 := fun hu => cl333 p34 hu
    let p36 := fun hu => cl302 a0 hu
    let p37 := fun hu => cl270 p11 hu
    let p38 := of_not_ne (fun hu => cl122 p36 p37 hu)
    let p39 := fun hu => cl367 hu p38
    let p40 := of_not_ne (fun hu => cl86 hu p35 p39)
    let p41 := fun hu => cl362 p40 hu
    let p42 := fun hu => cl267 p11 hu
    let p43 := fun hu => cl261 p11 hu
    let p44 := fun hu => cl319 hu p7
    let p45 := of_not_ne (fun hu => cl58 hu p43 p44)
    let p46 := fun hu => cl224 hu p45
    let p47 := fun hu => cl170 p30 hu
    let p48 := fun hu => cl259 hu p7
    let p49 := of_not_ne (fun hu => cl34 p47 hu p48)
    let p50 := fun hu => cl222 hu p49
    let p51 := of_not_ne (fun hu => cl18 p46 p50 hu)
    let p52 := fun hu => cl229 p51 hu
    cl102 p41 p42 p52
  have cl535 : col 9 = 1 → col 29 ≠ 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl525 hu a1 a2 a3 a4)
    let p1 := fun hu => cl295 hu a3
    let p2 := fun hu => cl497 hu p1 a4
    let p3 := fun hu => cl361 hu a3
    let p4 := fun hu => cl193 hu a4
    let p5 := fun hu => cl531 hu p0 a1 a2 p2 p3 p1 p4
    let p6 := fun hu => cl501 hu a1 a2 a3 a4
    let p7 := of_not_ne (fun hu => cl126 p5 p6 hu)
    let p8 := fun hu => cl400 p7 hu
    let p9 := fun hu => cl394 p7 hu
    let p10 := fun hu => cl319 hu p7
    let p11 := fun hu => cl264 a0 hu
    let p12 := fun hu => cl370 hu p7
    let p13 := of_not_ne (fun hu => cl90 hu p11 p12)
    let p14 := fun hu => cl242 hu p13
    let p15 := fun hu => cl247 hu p0
    let p16 := of_not_ne (fun hu => cl26 p14 hu p15)
    let p17 := fun hu => cl240 p16 hu
    let p18 := fun hu => cl256 hu p7
    let p19 := of_not_ne (fun hu => cl30 hu p17 p18)
    let p20 := fun hu => cl251 p19 hu
    let p21 := of_not_ne (fun hu => cl444 p0 p20 hu p1)
    let p22 := fun hu => cl354 hu p21
    let p23 := of_not_ne (fun hu => cl82 hu p22 p3)
    let p24 := fun hu => cl326 hu p23
    let p25 := fun hu => cl280 hu a3
    let p26 := of_not_ne (fun hu => cl513 p7 hu p24 p25)
    let p27 := fun hu => cl177 hu p26
    let p28 := fun hu => cl181 hu a4
    let p29 := of_not_ne (fun hu => cl2 hu p27 p28)
    let p30 := fun hu => cl173 p29 hu
    let p31 := fun hu => cl534 hu a1 a2 a3 a4
    let p32 := fun hu => cl301 hu p0
    let p33 := of_not_ne (fun hu => cl50 p31 hu p32)
    let p34 := fun hu => cl297 p33 hu
    let p35 := of_not_ne (fun hu => cl520 a0 hu p8 p9 p10 p30 p34 a1 a2 p4)
    let p36 := fun hu => cl170 p29 hu
    let p37 := fun hu => cl259 hu p7
    let p38 := of_not_ne (fun hu => cl34 p36 hu p37)
    cl222 p35 p38
  have cl536 : col 9 = 0 → col 29 ≠ 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl533 a0 hu a1 a2 a3 a4)
    let p1 := fun hu => cl308 p0 hu
    let p2 := of_not_ne (fun hu => cl525 hu a1 a2 a3 a4)
    let p3 := fun hu => cl263 a0 hu
    let p4 := fun hu => cl295 hu a3
    let p5 := fun hu => cl497 hu p4 a4
    let p6 := fun hu => cl361 hu a3
    let p7 := fun hu => cl193 hu a4
    let p8 := fun hu => cl531 hu p2 a1 a2 p5 p6 p4 p7
    let p9 := fun hu => cl501 hu a1 a2 a3 a4
    let p10 := of_not_ne (fun hu => cl126 p8 p9 hu)
    let p11 := fun hu => cl370 hu p10
    let p12 := of_not_ne (fun hu => cl90 p3 hu p11)
    let p13 := fun hu => cl243 hu p12
    let p14 := fun hu => cl534 hu a1 a2 a3 a4
    let p15 := of_not_ne (fun hu => cl481 p2 p13 hu p14)
    let p16 := fun hu => cl367 hu p15
    let p17 := of_not_ne (fun hu => cl86 p1 hu p16)
    let p18 := fun hu => cl266 a0 hu
    let p19 := fun hu => cl394 p10 hu
    let p20 := fun hu => cl55 p0 hu
    let p21 := fun hu => cl521 hu p1 p19 p20
    let p22 := of_not_ne (fun hu => cl70 hu p21 a2)
    let p23 := fun hu => cl335 p22 hu
    let p24 := of_not_ne (fun hu => cl118 p23 a1 hu)
    let p25 := fun hu => cl382 hu p24
    let p26 := of_not_ne (fun hu => cl102 p18 hu p25)
    cl363 p17 p26
  have cl537 : col 29 ≠ 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl525 hu a0 a1 a2 a3)
    let p1 := fun hu => cl536 hu a0 a1 a2 a3
    let p2 := fun hu => cl535 hu a0 a1 a2 a3
    let p3 := of_not_ne (fun hu => cl38 p1 p2 hu)
    let p4 := fun hu => cl271 p3 hu
    let p5 := fun hu => cl534 hu a0 a1 a2 a3
    let p6 := of_not_ne (fun hu => cl481 p0 hu p4 p5)
    let p7 := fun hu => cl249 p6 hu
    let p8 := of_not_ne (fun hu => cl122 hu p7 p4)
    let p9 := fun hu => cl365 hu p8
    let p10 := fun hu => cl295 hu a2
    let p11 := fun hu => cl497 hu p10 a3
    let p12 := fun hu => cl361 hu a2
    let p13 := fun hu => cl193 hu a3
    let p14 := fun hu => cl531 hu p0 a0 a1 p11 p12 p10 p13
    let p15 := fun hu => cl501 hu a0 a1 a2 a3
    let p16 := of_not_ne (fun hu => cl126 p14 p15 hu)
    let p17 := fun hu => cl394 p16 hu
    let p18 := fun hu => cl301 hu p0
    let p19 := of_not_ne (fun hu => cl50 p5 hu p18)
    let p20 := fun hu => cl297 p19 hu
    let p21 := fun hu => cl521 hu p9 p17 p20
    let p22 := of_not_ne (fun hu => cl70 hu p21 a1)
    let p23 := fun hu => cl400 p16 hu
    let p24 := of_not_ne (fun hu => cl523 p22 hu p23 a0 p13)
    let p25 := fun hu => cl173 hu p24
    let p26 := fun hu => cl181 hu a3
    let p27 := of_not_ne (fun hu => cl2 p25 hu p26)
    let p28 := fun hu => cl240 p6 hu
    let p29 := fun hu => cl256 hu p16
    let p30 := of_not_ne (fun hu => cl30 hu p28 p29)
    let p31 := fun hu => cl251 p30 hu
    let p32 := of_not_ne (fun hu => cl444 p0 p31 hu p10)
    let p33 := fun hu => cl354 hu p32
    let p34 := of_not_ne (fun hu => cl82 hu p33 p12)
    let p35 := fun hu => cl326 hu p34
    let p36 := fun hu => cl280 hu a2
    let p37 := of_not_ne (fun hu => cl513 p16 hu p35 p36)
    cl177 p27 p37
  have cl538 : col 24 = 2 → col 12 ≠ 0 → col 31 ≠ 1 → col 4 ≠ 0 → col 9 = 2 → col 26 ≠ 1 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl529 a4 a1 hu a0)
    let p1 := fun hu => cl368 p0 hu
    let p2 := of_not_ne (fun hu => cl126 p1 a2 hu)
    let p3 := fun hu => cl271 a4 hu
    let p4 := of_not_ne (fun hu => cl481 a0 hu p3 a1)
    let p5 := fun hu => cl240 p4 hu
    let p6 := fun hu => cl256 hu p2
    let p7 := of_not_ne (fun hu => cl30 hu p5 p6)
    let p8 := fun hu => cl251 p7 hu
    let p9 := fun hu => cl295 hu a6
    let p10 := of_not_ne (fun hu => cl444 a0 p8 hu p9)
    let p11 := fun hu => cl354 hu p10
    let p12 := fun hu => cl361 hu a6
    let p13 := of_not_ne (fun hu => cl82 hu p11 p12)
    let p14 := fun hu => cl326 hu p13
    let p15 := fun hu => cl280 hu a6
    let p16 := of_not_ne (fun hu => cl513 p2 hu p14 p15)
    let p17 := fun hu => cl177 hu p16
    let p18 := fun hu => cl181 hu a7
    let p19 := of_not_ne (fun hu => cl2 hu p17 p18)
    let p20 := fun hu => cl170 p19 hu
    let p21 := fun hu => cl259 hu p2
    let p22 := of_not_ne (fun hu => cl34 p20 hu p21)
    let p23 := fun hu => cl222 hu p22
    let p24 := fun hu => cl173 p19 hu
    let p25 := of_not_ne (fun hu => cl106 p24 a5 hu)
    let p26 := fun hu => cl232 hu p25
    cl18 a3 p23 p26
  have cl539 : col 0 = 0 → col 8 ≠ 2 → col 4 ≠ 0 → col 26 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl170 a0 hu
    let p1 := of_not_ne (fun hu => cl34 p0 hu a1)
    let p2 := fun hu => cl222 hu p1
    let p3 := fun hu => cl173 a0 hu
    let p4 := of_not_ne (fun hu => cl106 p3 a3 hu)
    let p5 := fun hu => cl232 hu p4
    cl18 a2 p2 p5
  have cl540 : col 38 = 1 → col 12 ≠ 0 → col 13 ≠ 1 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl411 a0 hu
    let p1 := of_not_ne (fun hu => cl158 hu p0 a3)
    let p2 := fun hu => cl314 hu p1
    let p3 := fun hu => cl306 hu a0
    let p4 := of_not_ne (fun hu => cl50 a1 p3 hu)
    let p5 := fun hu => cl298 p4 hu
    cl54 p2 a2 p5
  have cl541 : col 31 = 2 → col 27 ≠ 1 → col 35 ≠ 0 → col 20 ≠ 2 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl513 a0 a1 hu a4)
    let p1 := fun hu => cl326 p0 hu
    let p2 := fun hu => cl397 a0 hu
    let p3 := of_not_ne (fun hu => cl142 a2 hu p2)
    let p4 := fun hu => cl357 hu p3
    cl82 p1 p4 a3
  have cl542 : col 31 = 0 → col 9 = 2 → col 29 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl317 hu a0
    let p1 := fun hu => cl257 hu a0
    cl483 a2 p0 p1 a1 a3
  have cl543 : col 12 ≠ 0 → col 33 ≠ 1 → col 38 ≠ 0 → col 31 ≠ 1 → col 13 ≠ 1 → col 4 ≠ 0 → col 9 = 2 → col 26 ≠ 1 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl295 hu a8
    let p1 := fun hu => cl497 hu p0 a9
    let p2 := fun hu => cl540 hu a0 a4 p1
    let p3 := of_not_ne (fun hu => cl154 a2 p2 hu)
    let p4 := fun hu => cl538 hu a0 a3 a5 a6 a7 a8 a9
    cl502 p3 a0 a1 p4
  have cl544 : col 32 ≠ 2 → col 9 = 2 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl537 hu a2 a3 a4)
    let p1 := fun hu => cl336 hu p0
    let p2 := of_not_ne (fun hu => cl70 hu p1 a2)
    let p3 := fun hu => cl181 hu a4
    let p4 := fun hu => cl542 hu a1 p0 p3
    let p5 := fun hu => cl338 p2 hu
    let p6 := of_not_ne (fun hu => cl130 p5 hu a0)
    let p7 := fun hu => cl393 hu p6
    let p8 := of_not_ne (fun hu => cl126 p4 p7 hu)
    let p9 := fun hu => cl259 hu p8
    let p10 := fun hu => cl381 hu p0
    let p11 := fun hu => cl268 a1 hu
    let p12 := of_not_ne (fun hu => cl102 hu p10 p11)
    let p13 := fun hu => cl227 hu p12
    let p14 := fun hu => cl384 hu p0
    let p15 := fun hu => cl539 hu p9 p13 p14
    let p16 := of_not_ne (fun hu => cl2 p15 hu p3)
    let p17 := fun hu => cl177 p16 hu
    let p18 := fun hu => cl361 hu a3
    let p19 := fun hu => cl280 hu a3
    let p20 := of_not_ne (fun hu => cl541 p8 p17 hu p18 p19)
    let p21 := fun hu => cl407 p20 hu
    let p22 := fun hu => cl143 p20 hu
    let p23 := fun hu => cl500 hu p21 p22 p18
    let p24 := fun hu => cl312 hu p6
    let p25 := of_not_ne (fun hu => cl543 hu p23 p21 p7 p24 p13 a1 p14 a3 a4)
    let p26 := fun hu => cl296 p25 hu
    let p27 := of_not_ne (fun hu => cl507 p2 hu a0 p26)
    let p28 := fun hu => cl302 p25 hu
    let p29 := fun hu => cl271 a1 hu
    let p30 := of_not_ne (fun hu => cl122 p28 hu p29)
    cl366 p27 p30
  have cl545 : col 9 = 2 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl537 hu a1 a2 a3)
    let p1 := fun hu => cl181 hu a3
    let p2 := fun hu => cl542 hu a0 p0 p1
    let p3 := of_not_ne (fun hu => cl544 hu a0 a1 a2 a3)
    let p4 := fun hu => cl394 hu p3
    let p5 := fun hu => cl480 hu a0 a1 p4 a3
    cl126 p2 p5 p4
  have cl546 : col 31 = 1 → col 29 = 1 → col 17 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl372 hu a0
    let p1 := fun hu => cl198 hu a0
    let p2 := fun hu => cl129 a0 hu
    cl493 a1 p0 p1 a2 p2 a3
  have cl547 : col 6 ≠ 0 → col 6 ≠ 1 → col 22 ≠ 0 → col 30 ≠ 1 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl26 a0 a1 hu)
    let p1 := fun hu => cl244 p0 hu
    let p2 := fun hu => cl519 hu p1 a3 a0
    let p3 := of_not_ne (fun hu => cl38 p2 hu a4)
    let p4 := of_not_ne (fun hu => cl90 a2 hu p1)
    cl264 p3 p4
  have cl548 : col 31 = 0 → col 30 ≠ 1 → col 9 ≠ 2 → col 5 ≠ 1 → col 39 ≠ 2 → col 20 ≠ 2 → col 11 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl347 hu a0
    let p1 := fun hu => cl417 hu
    let p2 := fun hu => cl371 hu a0
    let p3 := fun hu => cl418 hu
    let p4 := fun hu => cl197 hu a0
    let p5 := fun hu => cl465 hu a3 p4 a7
    let p6 := of_not_ne (fun hu => cl138 p3 p5 hu)
    let p7 := fun hu => cl376 hu p6
    let p8 := of_not_ne (fun hu => cl94 p2 hu p7)
    let p9 := fun hu => cl351 hu p8
    let p10 := of_not_ne (fun hu => cl78 p1 p9 hu)
    let p11 := fun hu => cl346 hu p10
    let p12 := of_not_ne (fun hu => cl74 p0 hu p11)
    let p13 := fun hu => cl321 hu p12
    let p14 := fun hu => cl254 hu a0
    let p15 := fun hu => cl401 a0 hu
    let p16 := of_not_ne (fun hu => cl158 p15 hu a4)
    let p17 := fun hu => cl411 hu p16
    let p18 := fun hu => cl395 a0 hu
    let p19 := fun hu => cl526 hu p17 p18 a5
    let p20 := fun hu => cl466 hu p13 p19 a6
    let p21 := fun hu => cl433 hu p13 p14 p20
    let p22 := fun hu => cl368 hu a0
    let p23 := of_not_ne (fun hu => cl547 hu p21 p22 a1 a2)
    let p24 := fun hu => cl245 p23 hu
    let p25 := of_not_ne (fun hu => cl98 p24 hu p20)
    let p26 := fun hu => cl300 hu p25
    let p27 := fun hu => cl248 p23 hu
    let p28 := of_not_ne (fun hu => cl122 p27 a1 hu)
    let p29 := fun hu => cl304 hu p28
    let p30 := of_not_ne (fun hu => cl50 hu p26 p29)
    let p31 := fun hu => cl305 p30 hu
    let p32 := fun hu => cl378 p25 hu
    let p33 := of_not_ne (fun hu => cl134 p19 p32 hu)
    let p34 := fun hu => cl406 p33 hu
    cl154 p31 p17 p34
  have cl549 : col 22 ≠ 0 → col 6 ≠ 1 → col 24 ≠ 2 → col 35 ≠ 2 → col 27 ≠ 2 → col 22 ≠ 2 → col 16 ≠ 2 → col 14 ≠ 2 → col 8 ≠ 2 → col 30 ≠ 1 → col 9 ≠ 2 → col 25 ≠ 1 → col 20 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let p0 := of_not_ne (fun hu => cl547 hu a1 a0 a9 a10)
    let p1 := fun hu => cl245 p0 hu
    let p2 := of_not_ne (fun hu => cl98 p1 hu a2)
    let p3 := fun hu => cl300 hu p2
    let p4 := fun hu => cl248 p0 hu
    let p5 := of_not_ne (fun hu => cl122 p4 a9 hu)
    let p6 := fun hu => cl304 hu p5
    let p7 := of_not_ne (fun hu => cl50 hu p3 p6)
    let p8 := fun hu => cl305 p7 hu
    let p9 := of_not_ne (fun hu => cl90 a0 hu a5)
    let p10 := fun hu => cl264 hu p9
    let p11 := of_not_ne (fun hu => cl38 hu p10 a10)
    let p12 := fun hu => cl260 p11 hu
    let p13 := of_not_ne (fun hu => cl58 p12 hu a7)
    let p14 := fun hu => cl225 hu p13
    let p15 := fun hu => cl266 p11 hu
    let p16 := of_not_ne (fun hu => cl102 p15 a11 hu)
    let p17 := fun hu => cl229 hu p16
    let p18 := of_not_ne (fun hu => cl18 hu p14 p17)
    let p19 := fun hu => cl221 p18 hu
    let p20 := of_not_ne (fun hu => cl34 p19 hu a8)
    let p21 := fun hu => cl171 hu p20
    let p22 := fun hu => cl181 hu a13
    let p23 := of_not_ne (fun hu => cl2 hu p21 p22)
    let p24 := fun hu => cl176 p23 hu
    let p25 := of_not_ne (fun hu => cl110 p24 hu a4)
    let p26 := fun hu => cl276 hu p25
    let p27 := fun hu => cl283 hu a13
    let p28 := of_not_ne (fun hu => cl42 hu p26 p27)
    let p29 := fun hu => cl272 p28 hu
    let p30 := of_not_ne (fun hu => cl66 p29 hu a6)
    let p31 := fun hu => cl327 p30 hu
    let p32 := of_not_ne (fun hu => cl82 hu p31 a12)
    let p33 := fun hu => cl356 p32 hu
    let p34 := of_not_ne (fun hu => cl142 p33 hu a3)
    let p35 := fun hu => cl408 p34 hu
    let p36 := fun hu => cl353 p32 hu
    let p37 := fun hu => cl378 p2 hu
    let p38 := of_not_ne (fun hu => cl134 p36 p37 hu)
    let p39 := fun hu => cl406 p38 hu
    cl154 p8 p35 p39
  have cl550 : col 6 ≠ 1 → col 24 ≠ 2 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl545 hu a2 a3 a4
    let p1 := of_not_ne (fun hu => cl537 hu a2 a3 a4)
    let p2 := fun hu => cl381 hu p1
    let p3 := fun hu => cl119 hu p1
    let p4 := fun hu => cl436 hu p2 p3 a2
    let p5 := fun hu => cl432 hu p0 p4 p2
    let p6 := fun hu => cl234 hu p1
    let p7 := fun hu => cl295 hu a3
    let p8 := fun hu => cl497 hu p7 a4
    let p9 := fun hu => cl361 hu a3
    let p10 := fun hu => cl193 hu a4
    let p11 := fun hu => cl548 hu p5 p0 p6 p8 p9 p7 p10
    let p12 := fun hu => cl546 hu p1 a2 p10
    let p13 := of_not_ne (fun hu => cl126 p11 p12 hu)
    let p14 := fun hu => cl259 hu p13
    let p15 := fun hu => cl397 p13 hu
    let p16 := fun hu => cl388 hu p13
    let p17 := fun hu => cl370 hu p13
    let p18 := fun hu => cl331 hu p13
    let p19 := fun hu => cl319 hu p13
    let p20 := of_not_ne (fun hu => cl549 hu a0 a1 p15 p16 p17 p18 p19 p14 p5 p0 p2 p9 a4)
    let p21 := fun hu => cl263 hu p20
    let p22 := of_not_ne (fun hu => cl38 p21 hu p0)
    let p23 := fun hu => cl261 p22 hu
    let p24 := of_not_ne (fun hu => cl58 hu p23 p19)
    let p25 := fun hu => cl224 hu p24
    let p26 := fun hu => cl384 hu p1
    let p27 := fun hu => cl539 hu p14 p25 p26
    let p28 := fun hu => cl181 hu a4
    let p29 := of_not_ne (fun hu => cl2 p27 hu p28)
    let p30 := fun hu => cl177 p29 hu
    let p31 := fun hu => cl280 hu a3
    let p32 := of_not_ne (fun hu => cl541 p13 p30 hu p9 p31)
    let p33 := fun hu => cl407 p32 hu
    let p34 := fun hu => cl242 hu p20
    let p35 := of_not_ne (fun hu => cl26 p34 a0 hu)
    let p36 := fun hu => cl250 p35 hu
    let p37 := of_not_ne (fun hu => cl122 hu p5 p36)
    let p38 := fun hu => cl302 hu p37
    let p39 := fun hu => cl336 hu p1
    let p40 := of_not_ne (fun hu => cl70 hu p39 a2)
    let p41 := fun hu => cl338 p40 hu
    let p42 := fun hu => cl394 p13 hu
    let p43 := of_not_ne (fun hu => cl130 p41 hu p42)
    let p44 := fun hu => cl312 hu p43
    let p45 := fun hu => cl540 hu p38 p44 p8
    let p46 := fun hu => cl143 p32 hu
    let p47 := fun hu => cl500 hu p33 p46 p9
    let p48 := fun hu => cl502 hu p38 p47 a1
    cl154 p33 p45 p48
  have cl551 : col 24 ≠ 2 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl550 hu a0 a1 a2 a3)
    let p1 := fun hu => cl249 p0 hu
    let p2 := fun hu => cl545 hu a1 a2 a3
    let p3 := of_not_ne (fun hu => cl537 hu a1 a2 a3)
    let p4 := fun hu => cl234 hu p3
    let p5 := fun hu => cl295 hu a2
    let p6 := fun hu => cl497 hu p5 a3
    let p7 := fun hu => cl361 hu a2
    let p8 := fun hu => cl193 hu a3
    let p9 := fun hu => cl548 hu p1 p2 p4 p6 p7 p5 p8
    let p10 := fun hu => cl546 hu p3 a1 p8
    let p11 := of_not_ne (fun hu => cl126 p9 p10 hu)
    let p12 := fun hu => cl259 hu p11
    let p13 := fun hu => cl370 hu p11
    let p14 := fun hu => cl27 hu p0
    let p15 := fun hu => cl519 hu p13 p1 p14
    let p16 := of_not_ne (fun hu => cl38 p15 hu p2)
    let p17 := fun hu => cl261 p16 hu
    let p18 := fun hu => cl319 hu p11
    let p19 := of_not_ne (fun hu => cl58 hu p17 p18)
    let p20 := fun hu => cl224 hu p19
    let p21 := fun hu => cl384 hu p3
    let p22 := fun hu => cl539 hu p12 p20 p21
    let p23 := fun hu => cl181 hu a3
    let p24 := of_not_ne (fun hu => cl2 p22 hu p23)
    let p25 := fun hu => cl177 p24 hu
    let p26 := fun hu => cl280 hu a2
    let p27 := of_not_ne (fun hu => cl541 p11 p25 hu p7 p26)
    let p28 := fun hu => cl407 p27 hu
    let p29 := fun hu => cl246 p0 hu
    let p30 := of_not_ne (fun hu => cl98 hu p29 a0)
    let p31 := fun hu => cl299 hu p30
    let p32 := fun hu => cl336 hu p3
    let p33 := of_not_ne (fun hu => cl70 hu p32 a1)
    let p34 := fun hu => cl338 p33 hu
    let p35 := fun hu => cl394 p11 hu
    let p36 := of_not_ne (fun hu => cl130 p34 hu p35)
    let p37 := fun hu => cl312 hu p36
    let p38 := fun hu => cl540 hu p31 p37 p6
    let p39 := fun hu => cl143 p27 hu
    let p40 := fun hu => cl500 hu p28 p39 p7
    let p41 := fun hu => cl502 hu p31 p40 a0
    cl154 p28 p38 p41
  have cl552 : col 6 = 1 → col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl249 a0 hu
    let p1 := fun hu => cl545 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => cl537 hu a1 a2 a3)
    let p3 := fun hu => cl234 hu p2
    let p4 := fun hu => cl295 hu a2
    let p5 := fun hu => cl497 hu p4 a3
    let p6 := fun hu => cl361 hu a2
    let p7 := fun hu => cl193 hu a3
    let p8 := fun hu => cl548 hu p0 p1 p3 p5 p6 p4 p7
    let p9 := fun hu => cl546 hu p2 a1 p7
    let p10 := of_not_ne (fun hu => cl126 p8 p9 hu)
    let p11 := fun hu => cl259 hu p10
    let p12 := fun hu => cl370 hu p10
    let p13 := fun hu => cl27 hu a0
    let p14 := fun hu => cl519 hu p12 p0 p13
    let p15 := of_not_ne (fun hu => cl38 p14 hu p1)
    let p16 := fun hu => cl261 p15 hu
    let p17 := fun hu => cl319 hu p10
    let p18 := of_not_ne (fun hu => cl58 hu p16 p17)
    let p19 := fun hu => cl224 hu p18
    let p20 := fun hu => cl384 hu p2
    let p21 := fun hu => cl539 hu p11 p19 p20
    let p22 := fun hu => cl181 hu a3
    let p23 := of_not_ne (fun hu => cl2 p21 hu p22)
    let p24 := fun hu => cl177 p23 hu
    let p25 := of_not_ne (fun hu => cl551 hu a1 a2 a3)
    let p26 := fun hu => cl240 a0 hu
    let p27 := fun hu => cl256 hu p10
    let p28 := of_not_ne (fun hu => cl30 hu p26 p27)
    let p29 := fun hu => cl251 p28 hu
    let p30 := of_not_ne (fun hu => cl444 p25 p29 hu p4)
    let p31 := fun hu => cl354 hu p30
    let p32 := of_not_ne (fun hu => cl82 hu p31 p6)
    let p33 := fun hu => cl326 hu p32
    let p34 := fun hu => cl280 hu a2
    cl513 p10 p24 p33 p34
  have cl553 : col 17 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl552 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl551 hu a0 a1 a2)
    let p2 := fun hu => cl247 hu p1
    let p3 := of_not_ne (fun hu => cl26 hu p0 p2)
    let p4 := fun hu => cl242 p3 hu
    let p5 := fun hu => cl545 hu a0 a1 a2
    let p6 := of_not_ne (fun hu => cl537 hu a0 a1 a2)
    let p7 := fun hu => cl381 hu p6
    let p8 := fun hu => cl119 hu p6
    let p9 := fun hu => cl436 hu p7 p8 a0
    let p10 := fun hu => cl432 hu p5 p9 p7
    let p11 := fun hu => cl234 hu p6
    let p12 := fun hu => cl295 hu a1
    let p13 := fun hu => cl497 hu p12 a2
    let p14 := fun hu => cl361 hu a1
    let p15 := fun hu => cl193 hu a2
    let p16 := fun hu => cl548 hu p10 p5 p11 p13 p14 p12 p15
    let p17 := fun hu => cl546 hu p6 a0 p15
    let p18 := of_not_ne (fun hu => cl126 p16 p17 hu)
    let p19 := fun hu => cl370 hu p18
    let p20 := of_not_ne (fun hu => cl90 p4 hu p19)
    let p21 := fun hu => cl264 hu p20
    let p22 := of_not_ne (fun hu => cl38 hu p21 p5)
    let p23 := fun hu => cl260 p22 hu
    let p24 := fun hu => cl319 hu p18
    let p25 := of_not_ne (fun hu => cl58 p23 hu p24)
    let p26 := fun hu => cl225 hu p25
    let p27 := fun hu => cl266 p22 hu
    let p28 := of_not_ne (fun hu => cl102 p27 p7 hu)
    let p29 := fun hu => cl229 hu p28
    let p30 := of_not_ne (fun hu => cl18 hu p26 p29)
    let p31 := fun hu => cl221 p30 hu
    let p32 := fun hu => cl259 hu p18
    let p33 := of_not_ne (fun hu => cl34 p31 hu p32)
    let p34 := fun hu => cl171 hu p33
    let p35 := fun hu => cl181 hu a2
    let p36 := of_not_ne (fun hu => cl2 hu p34 p35)
    let p37 := fun hu => cl239 p3 hu
    let p38 := fun hu => cl256 hu p18
    let p39 := of_not_ne (fun hu => cl30 p37 hu p38)
    let p40 := fun hu => cl252 p39 hu
    let p41 := of_not_ne (fun hu => cl466 p1 p40 hu p12)
    let p42 := fun hu => cl353 hu p41
    let p43 := of_not_ne (fun hu => cl82 p42 hu p14)
    let p44 := fun hu => cl327 hu p43
    let p45 := fun hu => cl331 hu p18
    let p46 := of_not_ne (fun hu => cl66 hu p44 p45)
    let p47 := fun hu => cl272 hu p46
    let p48 := fun hu => cl280 hu a1
    let p49 := of_not_ne (fun hu => cl42 p47 hu p48)
    let p50 := fun hu => cl276 p49 hu
    let p51 := fun hu => cl388 hu p18
    let p52 := of_not_ne (fun hu => cl110 hu p50 p51)
    cl176 p36 p52
  have cl554 : col 31 = 2 → col 6 = 0 → col 24 = 2 → col 9 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl242 a1 hu
    let p1 := fun hu => cl370 hu a0
    let p2 := of_not_ne (fun hu => cl90 p0 hu p1)
    let p3 := fun hu => cl264 hu p2
    let p4 := of_not_ne (fun hu => cl38 hu p3 a3)
    let p5 := fun hu => cl266 p4 hu
    let p6 := fun hu => cl239 a1 hu
    let p7 := fun hu => cl256 hu a0
    let p8 := of_not_ne (fun hu => cl30 p6 hu p7)
    let p9 := fun hu => cl252 p8 hu
    let p10 := fun hu => cl295 hu a4
    let p11 := of_not_ne (fun hu => cl466 a2 p9 hu p10)
    let p12 := fun hu => cl353 hu p11
    let p13 := fun hu => cl361 hu a4
    let p14 := of_not_ne (fun hu => cl82 p12 hu p13)
    let p15 := fun hu => cl327 hu p14
    let p16 := fun hu => cl331 hu a0
    let p17 := of_not_ne (fun hu => cl66 hu p15 p16)
    let p18 := fun hu => cl272 hu p17
    let p19 := fun hu => cl280 hu a4
    let p20 := of_not_ne (fun hu => cl42 p18 hu p19)
    let p21 := fun hu => cl276 p20 hu
    let p22 := fun hu => cl388 hu a0
    let p23 := of_not_ne (fun hu => cl110 hu p21 p22)
    let p24 := fun hu => cl176 hu p23
    let p25 := fun hu => cl181 hu a5
    let p26 := of_not_ne (fun hu => cl2 p24 hu p25)
    let p27 := fun hu => cl171 p26 hu
    let p28 := fun hu => cl259 hu a0
    let p29 := of_not_ne (fun hu => cl34 hu p27 p28)
    let p30 := fun hu => cl221 hu p29
    let p31 := fun hu => cl260 p4 hu
    let p32 := fun hu => cl319 hu a0
    let p33 := of_not_ne (fun hu => cl58 p31 hu p32)
    let p34 := fun hu => cl225 hu p33
    let p35 := of_not_ne (fun hu => cl18 p30 p34 hu)
    let p36 := fun hu => cl229 p35 hu
    let p37 := of_not_ne (fun hu => cl102 p5 hu p36)
    let p38 := fun hu => cl509 hu p36 p30 p27 p25
    let p39 := of_not_ne (fun hu => cl553 hu a4 a5)
    let p40 := fun hu => cl337 p39 hu
    let p41 := of_not_ne (fun hu => cl118 p38 hu p40)
    cl381 p37 p41
  have cl555 : col 31 = 0 → col 30 ≠ 1 → col 9 ≠ 2 → col 36 ≠ 2 → col 39 ≠ 2 → col 20 ≠ 2 → col 11 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl548 a0 a1 a2 hu a4 a5 a6 a7)
    let p1 := fun hu => cl398 a0 hu
    let p2 := of_not_ne (fun hu => cl146 p1 hu a3)
    cl237 p0 p2
  have cl556 : col 31 = 1 → col 24 = 2 → col 39 ≠ 2 → col 20 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl348 hu a0
    let p1 := fun hu => cl424 hu p0 a4
    let p2 := of_not_ne (fun hu => cl444 a1 p1 hu a4)
    let p3 := fun hu => cl396 a0 hu
    let p4 := of_not_ne (fun hu => cl500 p2 hu p3 a3)
    let p5 := fun hu => cl402 a0 hu
    let p6 := of_not_ne (fun hu => cl158 hu p5 a2)
    cl410 p4 p6
  have cl557 : col 24 = 2 → col 30 ≠ 1 → col 9 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl553 hu a3 a4)
    let p1 := fun hu => cl343 p0 hu
    let p2 := fun hu => cl295 hu a3
    let p3 := fun hu => cl497 hu p2 a4
    let p4 := fun hu => cl361 hu a3
    let p5 := fun hu => cl193 hu a4
    let p6 := fun hu => cl555 hu a1 a2 p1 p3 p4 p2 p5
    let p7 := fun hu => cl556 hu a0 p3 p4 p2
    let p8 := of_not_ne (fun hu => cl126 p6 p7 hu)
    let p9 := fun hu => cl554 p8 hu a0 a2 a3 a4
    let p10 := fun hu => cl247 hu a0
    let p11 := of_not_ne (fun hu => cl26 p9 hu p10)
    let p12 := fun hu => cl240 p11 hu
    let p13 := fun hu => cl256 hu p8
    let p14 := of_not_ne (fun hu => cl30 hu p12 p13)
    let p15 := fun hu => cl251 p14 hu
    let p16 := of_not_ne (fun hu => cl444 a0 p15 hu p2)
    let p17 := fun hu => cl354 hu p16
    let p18 := of_not_ne (fun hu => cl82 hu p17 p4)
    let p19 := fun hu => cl326 hu p18
    let p20 := fun hu => cl280 hu a3
    let p21 := of_not_ne (fun hu => cl513 p8 hu p19 p20)
    let p22 := fun hu => cl177 hu p21
    let p23 := fun hu => cl181 hu a4
    let p24 := of_not_ne (fun hu => cl2 hu p22 p23)
    let p25 := fun hu => cl259 hu p8
    let p26 := fun hu => cl370 hu p8
    let p27 := fun hu => cl519 hu p26 a1 p9
    let p28 := of_not_ne (fun hu => cl38 p27 hu a2)
    let p29 := fun hu => cl261 p28 hu
    let p30 := fun hu => cl319 hu p8
    let p31 := of_not_ne (fun hu => cl58 hu p29 p30)
    let p32 := fun hu => cl224 hu p31
    let p33 := of_not_ne (fun hu => cl539 p24 p25 p32 hu)
    let p34 := fun hu => cl384 p33 hu
    let p35 := fun hu => cl337 p0 hu
    let p36 := of_not_ne (fun hu => cl118 hu p34 p35)
    let p37 := fun hu => cl380 hu p36
    let p38 := fun hu => cl267 p28 hu
    let p39 := fun hu => cl170 p24 hu
    let p40 := of_not_ne (fun hu => cl34 p39 hu p25)
    let p41 := fun hu => cl222 hu p40
    let p42 := of_not_ne (fun hu => cl18 p32 p41 hu)
    let p43 := fun hu => cl229 p42 hu
    cl102 p37 p38 p43
  have cl558 : col 33 = 1 → col 31 = 2 → col 30 ≠ 1 → col 9 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl354 hu a0
    let p1 := fun hu => cl361 hu a4
    let p2 := of_not_ne (fun hu => cl82 hu p0 p1)
    let p3 := fun hu => cl326 hu p2
    let p4 := fun hu => cl280 hu a4
    let p5 := of_not_ne (fun hu => cl513 a1 hu p3 p4)
    let p6 := fun hu => cl177 hu p5
    let p7 := fun hu => cl181 hu a5
    let p8 := of_not_ne (fun hu => cl2 hu p6 p7)
    let p9 := fun hu => cl259 hu a1
    let p10 := fun hu => cl370 hu a1
    let p11 := fun hu => cl378 hu a0
    let p12 := fun hu => cl557 hu a2 a3 a4 a5
    let p13 := of_not_ne (fun hu => cl98 hu p11 p12)
    let p14 := fun hu => cl245 hu p13
    let p15 := fun hu => cl519 hu p10 a2 p14
    let p16 := of_not_ne (fun hu => cl38 p15 hu a3)
    let p17 := fun hu => cl261 p16 hu
    let p18 := fun hu => cl319 hu a1
    let p19 := of_not_ne (fun hu => cl58 hu p17 p18)
    let p20 := fun hu => cl224 hu p19
    let p21 := of_not_ne (fun hu => cl539 p8 p9 p20 hu)
    let p22 := fun hu => cl384 p21 hu
    let p23 := of_not_ne (fun hu => cl553 hu a4 a5)
    let p24 := fun hu => cl337 p23 hu
    let p25 := of_not_ne (fun hu => cl118 hu p22 p24)
    let p26 := fun hu => cl380 hu p25
    let p27 := fun hu => cl267 p16 hu
    let p28 := fun hu => cl170 p8 hu
    let p29 := of_not_ne (fun hu => cl34 p28 hu p9)
    let p30 := fun hu => cl222 hu p29
    let p31 := of_not_ne (fun hu => cl18 p20 p30 hu)
    let p32 := fun hu => cl229 p31 hu
    cl102 p26 p27 p32
  have cl559 : col 26 = 1 → col 4 ≠ 0 → col 25 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl384 a0 hu
    let p1 := of_not_ne (fun hu => cl118 hu p0 a3)
    let p2 := fun hu => cl380 hu p1
    let p3 := fun hu => cl231 hu a0
    let p4 := of_not_ne (fun hu => cl18 a1 p3 hu)
    let p5 := fun hu => cl229 p4 hu
    cl102 p2 a2 p5
  have cl560 : col 24 = 0 → col 38 ≠ 0 → col 22 ≠ 1 → col 33 ≠ 1 → col 24 ≠ 2 → col 9 ≠ 2 → col 21 ≠ 2 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl299 hu a0
    let p1 := fun hu => cl502 hu p0 a3 a4
    let p2 := of_not_ne (fun hu => cl154 a1 hu p1)
    let p3 := fun hu => cl306 hu p2
    let p4 := of_not_ne (fun hu => cl454 a0 a5 hu a2 p3)
    let p5 := fun hu => cl365 hu p4
    let p6 := of_not_ne (fun hu => cl540 p2 p0 hu a7)
    let p7 := fun hu => cl309 p6 hu
    cl86 p5 p7 a6
  have cl561 : col 6 ≠ 0 → col 31 = 2 → col 30 ≠ 1 → col 9 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl259 hu a1
    let p1 := fun hu => cl370 hu a1
    let p2 := fun hu => cl519 hu p1 a2 a0
    let p3 := of_not_ne (fun hu => cl38 p2 hu a3)
    let p4 := fun hu => cl261 p3 hu
    let p5 := fun hu => cl319 hu a1
    let p6 := of_not_ne (fun hu => cl58 hu p4 p5)
    let p7 := fun hu => cl224 hu p6
    let p8 := fun hu => cl267 p3 hu
    let p9 := of_not_ne (fun hu => cl553 hu a4 a5)
    let p10 := fun hu => cl337 p9 hu
    let p11 := fun hu => cl559 hu p7 p8 p10
    let p12 := fun hu => cl539 hu p0 p7 p11
    let p13 := fun hu => cl181 hu a5
    let p14 := of_not_ne (fun hu => cl2 p12 hu p13)
    let p15 := fun hu => cl177 p14 hu
    let p16 := fun hu => cl361 hu a4
    let p17 := fun hu => cl280 hu a4
    let p18 := of_not_ne (fun hu => cl541 a1 p15 hu p16 p17)
    let p19 := fun hu => cl407 p18 hu
    let p20 := fun hu => cl264 p3 hu
    let p21 := fun hu => cl558 hu a1 a2 a3 a4 a5
    let p22 := fun hu => cl557 hu a2 a3 a4 a5
    let p23 := fun hu => cl334 p9 hu
    let p24 := fun hu => cl403 a1 hu
    let p25 := fun hu => cl560 hu p19 p20 p21 p22 a3 p23 p24
    let p26 := of_not_ne (fun hu => cl98 p25 hu p22)
    let p27 := fun hu => cl246 hu p26
    let p28 := of_not_ne (fun hu => cl26 a0 p27 hu)
    let p29 := fun hu => cl250 p28 hu
    let p30 := of_not_ne (fun hu => cl122 hu a2 p29)
    let p31 := fun hu => cl302 hu p30
    let p32 := fun hu => cl502 hu p31 p21 p22
    let p33 := of_not_ne (fun hu => cl154 p19 hu p32)
    let p34 := fun hu => cl365 hu p30
    let p35 := of_not_ne (fun hu => cl86 p34 hu p23)
    let p36 := fun hu => cl309 hu p35
    cl540 p33 p31 p36 p24
  have cl562 : col 8 ≠ 1 → col 29 = 0 → col 25 ≠ 2 → col 8 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl34 hu a0 a3)
    let p1 := fun hu => cl221 hu p0
    cl509 a1 a2 p1 a0 a4
  have cl563 : col 31 = 2 → col 30 ≠ 1 → col 9 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl561 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl245 p0 hu
    let p2 := fun hu => cl557 hu a1 a2 a3 a4
    let p3 := of_not_ne (fun hu => cl98 p1 hu p2)
    let p4 := fun hu => cl300 hu p3
    let p5 := fun hu => cl248 p0 hu
    let p6 := of_not_ne (fun hu => cl122 p5 a1 hu)
    let p7 := fun hu => cl304 hu p6
    let p8 := of_not_ne (fun hu => cl50 hu p4 p7)
    let p9 := fun hu => cl305 p8 hu
    let p10 := fun hu => cl242 p0 hu
    let p11 := fun hu => cl27 p0 hu
    let p12 := fun hu => cl397 a0 hu
    let p13 := fun hu => cl388 hu a0
    let p14 := fun hu => cl370 hu a0
    let p15 := fun hu => cl331 hu a0
    let p16 := fun hu => cl319 hu a0
    let p17 := fun hu => cl259 hu a0
    let p18 := fun hu => cl361 hu a3
    let p19 := of_not_ne (fun hu => cl549 p10 p11 p2 p12 p13 p14 p15 p16 p17 a1 a2 hu p18 a4)
    let p20 := fun hu => cl381 p19 hu
    let p21 := of_not_ne (fun hu => cl553 hu a3 a4)
    let p22 := fun hu => cl337 p21 hu
    let p23 := of_not_ne (fun hu => cl118 hu p20 p22)
    let p24 := fun hu => cl105 p19 hu
    let p25 := fun hu => cl181 hu a4
    let p26 := of_not_ne (fun hu => cl562 hu p23 p24 p17 p25)
    let p27 := fun hu => cl171 hu p26
    let p28 := of_not_ne (fun hu => cl2 hu p27 p25)
    let p29 := fun hu => cl176 p28 hu
    let p30 := of_not_ne (fun hu => cl110 p29 hu p13)
    let p31 := fun hu => cl276 hu p30
    let p32 := fun hu => cl280 hu a3
    let p33 := of_not_ne (fun hu => cl42 hu p31 p32)
    let p34 := fun hu => cl272 p33 hu
    let p35 := of_not_ne (fun hu => cl66 p34 hu p15)
    let p36 := fun hu => cl327 p35 hu
    let p37 := of_not_ne (fun hu => cl82 hu p36 p18)
    let p38 := fun hu => cl356 p37 hu
    let p39 := of_not_ne (fun hu => cl142 p38 hu p12)
    let p40 := fun hu => cl408 p39 hu
    let p41 := fun hu => cl353 p37 hu
    let p42 := fun hu => cl558 hu a0 a1 a2 a3 a4
    let p43 := of_not_ne (fun hu => cl134 p41 p42 hu)
    let p44 := fun hu => cl406 p43 hu
    cl154 p9 p40 p44
  have cl564 : col 30 ≠ 1 → col 9 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl553 hu a2 a3)
    let p1 := fun hu => cl343 p0 hu
    let p2 := fun hu => cl295 hu a2
    let p3 := fun hu => cl497 hu p2 a3
    let p4 := fun hu => cl361 hu a2
    let p5 := fun hu => cl193 hu a3
    let p6 := fun hu => cl555 hu a0 a1 p1 p3 p4 p2 p5
    let p7 := fun hu => cl563 hu a0 a1 a2 a3
    let p8 := of_not_ne (fun hu => cl126 p6 hu p7)
    let p9 := fun hu => cl402 p8 hu
    let p10 := of_not_ne (fun hu => cl158 hu p9 p3)
    let p11 := fun hu => cl410 hu p10
    let p12 := fun hu => cl369 hu p8
    let p13 := fun hu => cl396 p8 hu
    let p14 := fun hu => cl500 hu p11 p13 p4
    let p15 := fun hu => cl557 hu a0 a1 a2 a3
    let p16 := fun hu => cl334 p0 hu
    let p17 := fun hu => cl560 hu p11 p12 p14 p15 a1 p16 p3
    let p18 := of_not_ne (fun hu => cl98 p17 hu p15)
    let p19 := fun hu => cl348 hu p8
    let p20 := fun hu => cl424 hu p19 p2
    let p21 := fun hu => cl255 hu p8
    let p22 := of_not_ne (fun hu => cl443 p18 hu p20 p21)
    let p23 := fun hu => cl250 p22 hu
    let p24 := of_not_ne (fun hu => cl122 hu a0 p23)
    let p25 := fun hu => cl302 hu p24
    let p26 := fun hu => cl502 hu p25 p14 p15
    let p27 := of_not_ne (fun hu => cl154 p11 hu p26)
    let p28 := fun hu => cl365 hu p24
    let p29 := of_not_ne (fun hu => cl86 p28 hu p16)
    let p30 := fun hu => cl309 hu p29
    cl540 p27 p25 p30 p3
  have cl565 : col 31 = 1 → col 24 ≠ 2 → col 12 ≠ 1 → col 9 ≠ 1 → col 30 ≠ 0 → col 9 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl348 hu a0
    let p1 := fun hu => cl424 hu p0 a6
    let p2 := fun hu => cl369 hu a0
    let p3 := fun hu => cl255 hu a0
    cl469 a5 a3 a4 a1 a2 p1 p2 p3
  have cl566 : col 24 ≠ 2 → col 31 ≠ 2 → col 13 ≠ 0 → col 12 ≠ 1 → col 9 ≠ 1 → col 30 ≠ 0 → col 9 ≠ 2 → col 32 ≠ 2 → col 39 ≠ 2 → col 20 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl565 hu a0 a3 a4 a5 a6 a10
    let p1 := of_not_ne (fun hu => cl126 hu p0 a1)
    let p2 := fun hu => cl401 p1 hu
    let p3 := of_not_ne (fun hu => cl158 p2 hu a8)
    let p4 := fun hu => cl411 hu p3
    let p5 := fun hu => cl395 p1 hu
    let p6 := fun hu => cl526 hu p4 p5 a9
    let p7 := fun hu => cl392 p1 hu
    let p8 := of_not_ne (fun hu => cl130 p7 hu a7)
    let p9 := fun hu => cl312 hu p8
    let p10 := of_not_ne (fun hu => cl54 a2 p9 hu)
    let p11 := fun hu => cl298 hu p10
    let p12 := of_not_ne (fun hu => cl50 hu a3 p11)
    let p13 := fun hu => cl299 p12 hu
    let p14 := of_not_ne (fun hu => cl98 p13 hu a0)
    let p15 := fun hu => cl378 p14 hu
    let p16 := fun hu => cl305 p12 hu
    let p17 := of_not_ne (fun hu => cl154 p16 p4 hu)
    let p18 := fun hu => cl406 hu p17
    cl134 p6 p15 p18
  have cl567 : col 31 ≠ 2 → col 13 ≠ 0 → col 12 ≠ 1 → col 9 ≠ 1 → col 30 ≠ 0 → col 9 ≠ 2 → col 36 ≠ 2 → col 32 ≠ 2 → col 39 ≠ 2 → col 20 ≠ 2 → col 11 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := of_not_ne (fun hu => cl566 hu a0 a1 a2 a3 a4 a5 a7 a8 a9 a10)
    let p1 := fun hu => cl556 hu p0 a8 a9 a10
    let p2 := of_not_ne (fun hu => cl126 hu p1 a0)
    let p3 := fun hu => cl347 hu p2
    let p4 := fun hu => cl401 p2 hu
    let p5 := of_not_ne (fun hu => cl158 p4 hu a8)
    let p6 := fun hu => cl411 hu p5
    let p7 := fun hu => cl395 p2 hu
    let p8 := fun hu => cl526 hu p6 p7 a9
    let p9 := of_not_ne (fun hu => cl466 p0 hu p8 a10)
    let p10 := fun hu => cl321 p9 hu
    let p11 := of_not_ne (fun hu => cl74 p3 p10 hu)
    let p12 := fun hu => cl417 hu
    let p13 := fun hu => cl371 hu p2
    let p14 := fun hu => cl418 hu
    let p15 := fun hu => cl398 p2 hu
    let p16 := of_not_ne (fun hu => cl146 p15 hu a6)
    let p17 := fun hu => cl237 hu p16
    let p18 := fun hu => cl197 hu p2
    let p19 := fun hu => cl465 hu p17 p18 a11
    let p20 := of_not_ne (fun hu => cl138 p14 p19 hu)
    let p21 := fun hu => cl376 hu p20
    let p22 := of_not_ne (fun hu => cl94 p13 hu p21)
    let p23 := fun hu => cl351 hu p22
    let p24 := of_not_ne (fun hu => cl78 p12 p23 hu)
    cl346 p11 p24
  have cl568 : col 24 = 2 → col 9 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl564 hu a1 a2 a3)
    let p1 := fun hu => cl249 hu p0
    let p2 := fun hu => cl247 hu a0
    let p3 := of_not_ne (fun hu => cl26 hu p1 p2)
    let p4 := fun hu => cl554 hu p3 a0 a1 a2 a3
    let p5 := fun hu => cl125 p0 hu
    let p6 := of_not_ne (fun hu => cl481 a0 p1 p5 hu)
    let p7 := fun hu => cl296 p6 hu
    let p8 := fun hu => cl303 hu p0
    let p9 := fun hu => cl270 hu p0
    let p10 := fun hu => cl123 hu p0
    let p11 := of_not_ne (fun hu => cl553 hu a2 a3)
    let p12 := fun hu => cl343 p11 hu
    let p13 := fun hu => cl340 p11 hu
    let p14 := fun hu => cl295 hu a2
    let p15 := fun hu => cl497 hu p14 a3
    let p16 := fun hu => cl361 hu a2
    let p17 := fun hu => cl193 hu a3
    cl567 p4 p7 p8 p9 p10 a1 p12 p13 p15 p16 p14 p17
  have cl569 : col 8 ≠ 1 → col 4 ≠ 1 → col 8 ≠ 2 → col 25 ≠ 0 → col 29 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl34 hu a0 a2)
    let p1 := fun hu => cl221 hu p0
    let p2 := of_not_ne (fun hu => cl18 p1 a1 hu)
    let p3 := fun hu => cl229 p2 hu
    let p4 := of_not_ne (fun hu => cl102 a3 hu p3)
    let p5 := fun hu => cl509 hu p3 p1 a0 a5
    let p6 := of_not_ne (fun hu => cl118 p5 hu a4)
    cl381 p4 p6
  have cl570 : col 38 = 0 → col 13 ≠ 0 → col 12 ≠ 1 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl410 a0 hu
    let p1 := of_not_ne (fun hu => cl158 p0 hu a3)
    let p2 := fun hu => cl315 hu p1
    let p3 := fun hu => cl305 hu a0
    let p4 := of_not_ne (fun hu => cl50 p3 a2 hu)
    let p5 := fun hu => cl298 p4 hu
    cl54 a1 p2 p5
  have cl571 : col 9 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl564 hu a0 a1 a2)
    let p1 := fun hu => cl303 hu p0
    let p2 := fun hu => cl366 hu p0
    let p3 := of_not_ne (fun hu => cl553 hu a1 a2)
    let p4 := fun hu => cl334 p3 hu
    let p5 := of_not_ne (fun hu => cl86 hu p2 p4)
    let p6 := fun hu => cl308 hu p5
    let p7 := fun hu => cl295 hu a1
    let p8 := fun hu => cl497 hu p7 a2
    let p9 := fun hu => cl570 hu p6 p1 p8
    let p10 := fun hu => cl270 hu p0
    let p11 := of_not_ne (fun hu => cl38 hu p10 a0)
    let p12 := fun hu => cl260 p11 hu
    let p13 := fun hu => cl568 hu a0 a1 a2
    let p14 := fun hu => cl123 hu p0
    let p15 := fun hu => cl340 p3 hu
    let p16 := fun hu => cl361 hu a1
    let p17 := of_not_ne (fun hu => cl566 p13 hu p6 p1 p10 p14 a0 p15 p8 p16 p7)
    let p18 := fun hu => cl319 hu p17
    let p19 := of_not_ne (fun hu => cl58 p12 hu p18)
    let p20 := fun hu => cl225 hu p19
    let p21 := fun hu => cl259 hu p17
    let p22 := fun hu => cl266 p11 hu
    let p23 := fun hu => cl337 p3 hu
    let p24 := fun hu => cl181 hu a2
    let p25 := of_not_ne (fun hu => cl569 hu p20 p21 p22 p23 p24)
    let p26 := fun hu => cl171 hu p25
    let p27 := of_not_ne (fun hu => cl2 hu p26 p24)
    let p28 := fun hu => cl176 p27 hu
    let p29 := fun hu => cl388 hu p17
    let p30 := of_not_ne (fun hu => cl110 p28 hu p29)
    let p31 := fun hu => cl276 hu p30
    let p32 := fun hu => cl280 hu a1
    let p33 := of_not_ne (fun hu => cl42 hu p31 p32)
    let p34 := fun hu => cl272 p33 hu
    let p35 := fun hu => cl331 hu p17
    let p36 := of_not_ne (fun hu => cl66 p34 hu p35)
    let p37 := fun hu => cl327 p36 hu
    let p38 := of_not_ne (fun hu => cl82 hu p37 p16)
    let p39 := fun hu => cl356 p38 hu
    let p40 := fun hu => cl397 p17 hu
    let p41 := of_not_ne (fun hu => cl142 p39 hu p40)
    let p42 := fun hu => cl408 p41 hu
    let p43 := of_not_ne (fun hu => cl154 p9 p42 hu)
    let p44 := fun hu => cl307 hu p43
    let p45 := of_not_ne (fun hu => cl50 hu p1 p44)
    let p46 := fun hu => cl299 p45 hu
    let p47 := fun hu => cl353 p38 hu
    let p48 := fun hu => cl406 hu p43
    let p49 := of_not_ne (fun hu => cl134 p47 hu p48)
    let p50 := fun hu => cl378 hu p49
    cl98 p46 p50 p13
  have cl572 : col 31 = 2 → col 38 = 2 → col 30 = 1 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl249 hu a2
    let p1 := fun hu => cl303 hu a2
    let p2 := fun hu => cl307 hu a1
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl299 p3 hu
    let p5 := fun hu => cl366 hu a2
    let p6 := of_not_ne (fun hu => cl553 hu a3 a4)
    let p7 := fun hu => cl334 p6 hu
    let p8 := of_not_ne (fun hu => cl86 hu p5 p7)
    let p9 := fun hu => cl362 p8 hu
    let p10 := of_not_ne (fun hu => cl571 hu a3 a4)
    let p11 := fun hu => cl268 p10 hu
    let p12 := of_not_ne (fun hu => cl102 p9 hu p11)
    let p13 := fun hu => cl228 hu p12
    let p14 := fun hu => cl259 hu a0
    let p15 := fun hu => cl337 p6 hu
    let p16 := fun hu => cl181 hu a4
    let p17 := of_not_ne (fun hu => cl569 hu p13 p14 p9 p15 p16)
    let p18 := fun hu => cl171 hu p17
    let p19 := of_not_ne (fun hu => cl2 hu p18 p16)
    let p20 := fun hu => cl176 p19 hu
    let p21 := fun hu => cl388 hu a0
    let p22 := of_not_ne (fun hu => cl110 p20 hu p21)
    let p23 := fun hu => cl276 hu p22
    let p24 := fun hu => cl280 hu a3
    let p25 := of_not_ne (fun hu => cl42 hu p23 p24)
    let p26 := fun hu => cl272 p25 hu
    let p27 := fun hu => cl331 hu a0
    let p28 := of_not_ne (fun hu => cl66 p26 hu p27)
    let p29 := fun hu => cl327 p28 hu
    let p30 := fun hu => cl361 hu a3
    let p31 := of_not_ne (fun hu => cl82 hu p29 p30)
    let p32 := fun hu => cl353 p31 hu
    let p33 := fun hu => cl406 hu a1
    let p34 := of_not_ne (fun hu => cl134 p32 hu p33)
    let p35 := fun hu => cl378 hu p34
    let p36 := of_not_ne (fun hu => cl98 p4 p35 hu)
    let p37 := fun hu => cl247 hu p36
    let p38 := of_not_ne (fun hu => cl26 hu p0 p37)
    let p39 := fun hu => cl239 p38 hu
    let p40 := fun hu => cl295 hu a3
    let p41 := of_not_ne (fun hu => cl466 p36 hu p32 p40)
    let p42 := fun hu => cl252 hu p41
    let p43 := fun hu => cl256 hu a0
    cl30 p39 p42 p43
  have cl573 : col 38 ≠ 1 → col 30 = 1 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl366 hu a1
    let p1 := of_not_ne (fun hu => cl553 hu a2 a3)
    let p2 := fun hu => cl334 p1 hu
    let p3 := of_not_ne (fun hu => cl86 hu p0 p2)
    let p4 := fun hu => cl362 p3 hu
    let p5 := of_not_ne (fun hu => cl571 hu a2 a3)
    let p6 := fun hu => cl268 p5 hu
    let p7 := of_not_ne (fun hu => cl102 p4 hu p6)
    let p8 := fun hu => cl381 p7 hu
    let p9 := fun hu => cl479 p8 hu p5 a3
    let p10 := fun hu => cl308 hu p3
    let p11 := fun hu => cl303 hu a1
    let p12 := fun hu => cl295 hu a2
    let p13 := fun hu => cl497 hu p12 a3
    let p14 := fun hu => cl570 hu p10 p11 p13
    let p15 := of_not_ne (fun hu => cl154 p14 a0 hu)
    let p16 := fun hu => cl572 hu p15 a1 a2 a3
    let p17 := of_not_ne (fun hu => cl126 hu p9 p16)
    let p18 := fun hu => cl347 hu p17
    let p19 := fun hu => cl307 hu p15
    let p20 := of_not_ne (fun hu => cl50 hu p11 p19)
    let p21 := fun hu => cl299 p20 hu
    let p22 := fun hu => cl395 p17 hu
    let p23 := fun hu => cl361 hu a2
    let p24 := fun hu => cl526 hu a0 p22 p23
    let p25 := fun hu => cl406 hu p15
    let p26 := of_not_ne (fun hu => cl134 p24 hu p25)
    let p27 := fun hu => cl378 hu p26
    let p28 := of_not_ne (fun hu => cl98 p21 p27 hu)
    let p29 := of_not_ne (fun hu => cl466 p28 hu p24 p12)
    let p30 := fun hu => cl321 p29 hu
    let p31 := of_not_ne (fun hu => cl74 p18 p30 hu)
    let p32 := fun hu => cl417 hu
    let p33 := fun hu => cl371 hu p17
    let p34 := fun hu => cl418 hu
    let p35 := fun hu => cl398 p17 hu
    let p36 := fun hu => cl343 p1 hu
    let p37 := of_not_ne (fun hu => cl146 p35 hu p36)
    let p38 := fun hu => cl237 hu p37
    let p39 := fun hu => cl197 hu p17
    let p40 := fun hu => cl193 hu a3
    let p41 := fun hu => cl465 hu p38 p39 p40
    let p42 := of_not_ne (fun hu => cl138 p34 p41 hu)
    let p43 := fun hu => cl376 hu p42
    let p44 := of_not_ne (fun hu => cl94 p33 hu p43)
    let p45 := fun hu => cl351 hu p44
    let p46 := of_not_ne (fun hu => cl78 p32 p45 hu)
    cl346 p31 p46
  have cl574 : col 30 = 1 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl573 hu a0 a1 a2)
    let p1 := fun hu => cl408 hu p0
    let p2 := fun hu => cl411 p0 hu
    let p3 := fun hu => cl295 hu a1
    let p4 := fun hu => cl497 hu p3 a2
    let p5 := of_not_ne (fun hu => cl158 hu p2 p4)
    let p6 := fun hu => cl401 hu p5
    let p7 := fun hu => cl366 hu a0
    let p8 := of_not_ne (fun hu => cl553 hu a1 a2)
    let p9 := fun hu => cl334 p8 hu
    let p10 := of_not_ne (fun hu => cl86 hu p7 p9)
    let p11 := fun hu => cl362 p10 hu
    let p12 := of_not_ne (fun hu => cl571 hu a1 a2)
    let p13 := fun hu => cl268 p12 hu
    let p14 := of_not_ne (fun hu => cl102 p11 hu p13)
    let p15 := fun hu => cl381 p14 hu
    let p16 := fun hu => cl479 p15 hu p12 a2
    let p17 := of_not_ne (fun hu => cl126 p6 p16 hu)
    let p18 := fun hu => cl397 p17 hu
    let p19 := of_not_ne (fun hu => cl142 hu p1 p18)
    let p20 := fun hu => cl356 hu p19
    let p21 := fun hu => cl361 hu a1
    let p22 := of_not_ne (fun hu => cl82 p20 hu p21)
    let p23 := fun hu => cl327 hu p22
    let p24 := fun hu => cl331 hu p17
    let p25 := of_not_ne (fun hu => cl66 hu p23 p24)
    let p26 := fun hu => cl272 hu p25
    let p27 := fun hu => cl337 p8 hu
    let p28 := of_not_ne (fun hu => cl118 hu p15 p27)
    let p29 := fun hu => cl259 hu p17
    let p30 := fun hu => cl181 hu a2
    let p31 := of_not_ne (fun hu => cl562 hu p28 p13 p29 p30)
    let p32 := fun hu => cl171 hu p31
    let p33 := of_not_ne (fun hu => cl2 hu p32 p30)
    let p34 := fun hu => cl176 p33 hu
    let p35 := fun hu => cl388 hu p17
    let p36 := of_not_ne (fun hu => cl110 p34 hu p35)
    let p37 := fun hu => cl276 hu p36
    let p38 := fun hu => cl280 hu a1
    cl42 p26 p37 p38
  have cl575 : col 31 = 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl574 hu a1 a2
    let p1 := of_not_ne (fun hu => cl571 hu a1 a2)
    let p2 := fun hu => cl271 p1 hu
    let p3 := of_not_ne (fun hu => cl122 hu p0 p2)
    let p4 := fun hu => cl302 hu p3
    let p5 := fun hu => cl259 hu a0
    let p6 := fun hu => cl365 hu p3
    let p7 := of_not_ne (fun hu => cl553 hu a1 a2)
    let p8 := fun hu => cl334 p7 hu
    let p9 := of_not_ne (fun hu => cl86 p6 hu p8)
    let p10 := fun hu => cl363 p9 hu
    let p11 := fun hu => cl268 p1 hu
    let p12 := of_not_ne (fun hu => cl102 hu p10 p11)
    let p13 := fun hu => cl227 hu p12
    let p14 := fun hu => cl337 p7 hu
    let p15 := fun hu => cl559 hu p13 p10 p14
    let p16 := fun hu => cl539 hu p5 p13 p15
    let p17 := fun hu => cl181 hu a2
    let p18 := of_not_ne (fun hu => cl2 p16 hu p17)
    let p19 := fun hu => cl177 p18 hu
    let p20 := fun hu => cl361 hu a1
    let p21 := fun hu => cl280 hu a1
    let p22 := of_not_ne (fun hu => cl541 a0 p19 hu p20 p21)
    let p23 := fun hu => cl407 p22 hu
    let p24 := fun hu => cl143 p22 hu
    let p25 := fun hu => cl500 hu p23 p24 p20
    let p26 := fun hu => cl129 hu a0
    let p27 := fun hu => cl309 hu p9
    cl543 p4 p25 p23 p26 p27 p13 p1 p15 a1 a2
  have cl576 : col 40 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl571 hu a0 a1)
    let p1 := fun hu => cl574 hu a0 a1
    let p2 := fun hu => cl271 p0 hu
    let p3 := of_not_ne (fun hu => cl122 hu p1 p2)
    let p4 := fun hu => cl365 hu p3
    let p5 := of_not_ne (fun hu => cl553 hu a0 a1)
    let p6 := fun hu => cl334 p5 hu
    let p7 := of_not_ne (fun hu => cl86 p4 hu p6)
    let p8 := fun hu => cl363 p7 hu
    let p9 := fun hu => cl268 p0 hu
    let p10 := of_not_ne (fun hu => cl102 hu p8 p9)
    let p11 := fun hu => cl380 p10 hu
    let p12 := fun hu => cl337 p5 hu
    let p13 := of_not_ne (fun hu => cl118 p11 hu p12)
    let p14 := fun hu => cl181 hu a1
    let p15 := fun hu => cl542 hu p0 p13 p14
    let p16 := fun hu => cl575 hu a0 a1
    let p17 := of_not_ne (fun hu => cl126 p15 hu p16)
    let p18 := fun hu => cl402 p17 hu
    let p19 := fun hu => cl295 hu a0
    let p20 := fun hu => cl497 hu p19 a1
    let p21 := of_not_ne (fun hu => cl158 hu p18 p20)
    let p22 := fun hu => cl410 hu p21
    let p23 := fun hu => cl302 hu p3
    let p24 := fun hu => cl309 hu p7
    let p25 := fun hu => cl540 hu p23 p24 p20
    let p26 := fun hu => cl396 p17 hu
    let p27 := fun hu => cl361 hu a0
    let p28 := fun hu => cl500 hu p22 p26 p27
    let p29 := fun hu => cl556 p17 hu p20 p27 p19
    let p30 := fun hu => cl502 hu p23 p28 p29
    cl154 p22 p25 p30
  have cl577 : col 9 = 2 → col 38 ≠ 2 → col 31 = 1 → col 31 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl479 hu a2 a0 a4)
    let p1 := fun hu => cl381 hu p0
    let p2 := fun hu => cl268 a0 hu
    let p3 := of_not_ne (fun hu => cl102 hu p1 p2)
    let p4 := fun hu => cl362 hu p3
    let p5 := of_not_ne (fun hu => cl480 a2 a0 hu a3 a4)
    let p6 := fun hu => cl334 p5 hu
    let p7 := of_not_ne (fun hu => cl86 p4 hu p6)
    let p8 := fun hu => cl366 p7 hu
    let p9 := fun hu => cl271 a0 hu
    let p10 := of_not_ne (fun hu => cl122 hu p8 p9)
    let p11 := fun hu => cl302 hu p10
    let p12 := fun hu => cl309 hu p7
    let p13 := fun hu => cl393 a2 hu
    let p14 := fun hu => cl340 p5 hu
    let p15 := of_not_ne (fun hu => cl130 hu p13 p14)
    let p16 := fun hu => cl311 hu p15
    let p17 := of_not_ne (fun hu => cl54 p16 p12 hu)
    let p18 := fun hu => cl316 p17 hu
    let p19 := fun hu => cl540 hu p11 p12 p18
    let p20 := of_not_ne (fun hu => cl154 hu p19 a1)
    let p21 := fun hu => cl402 a2 hu
    let p22 := of_not_ne (fun hu => cl158 hu p21 p18)
    cl410 p20 p22
  have cl578 : col 12 ≠ 0 → col 9 ≠ 0 → col 39 ≠ 2 → col 38 = 1 → col 9 ≠ 2 → col 31 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl38 a1 hu a4)
    let p1 := fun hu => cl270 p0 hu
    let p2 := fun hu => cl306 hu a3
    let p3 := of_not_ne (fun hu => cl50 a0 p2 hu)
    let p4 := fun hu => cl304 p3 hu
    let p5 := of_not_ne (fun hu => cl122 hu p1 p4)
    let p6 := fun hu => cl365 hu p5
    let p7 := fun hu => cl372 hu a5
    let p8 := fun hu => cl198 hu a5
    let p9 := of_not_ne (fun hu => cl540 a3 a0 hu a2)
    let p10 := fun hu => cl309 p9 hu
    let p11 := of_not_ne (fun hu => cl86 p6 p10 hu)
    let p12 := fun hu => cl334 hu p11
    let p13 := fun hu => cl129 a5 hu
    let p14 := fun hu => cl193 hu a6
    let p15 := fun hu => cl493 hu p7 p8 p12 p13 p14
    cl494 a1 p6 p15 a5 a4 p12 a6
  have cl579 : col 38 ≠ 0 → col 9 ≠ 2 → col 31 = 1 → col 20 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl576 hu a4
    let p2 := of_not_ne (fun hu => cl162 p0 hu p1)
    let p3 := fun hu => cl360 hu p2
    let p4 := of_not_ne (fun hu => cl82 hu p3 a3)
    let p5 := fun hu => cl353 p4 hu
    let p6 := fun hu => cl396 a2 hu
    let p7 := fun hu => cl500 hu a0 p6 a3
    let p8 := of_not_ne (fun hu => cl134 p5 p7 hu)
    let p9 := fun hu => cl379 hu p8
    let p10 := fun hu => cl348 hu a2
    let p11 := fun hu => cl292 hu p8
    let p12 := fun hu => cl424 hu p10 p11
    let p13 := fun hu => cl369 hu a2
    let p14 := fun hu => cl255 hu a2
    let p15 := fun hu => cl499 p9 hu a0 p12 a1 p6 p13 p14 a3
    let p16 := fun hu => cl497 hu p11 a4
    let p17 := fun hu => cl406 p8 hu
    let p18 := of_not_ne (fun hu => cl154 a0 hu p17)
    let p19 := of_not_ne (fun hu => cl578 hu p15 p16 p18 a1 a2 a4)
    let p20 := fun hu => cl299 p19 hu
    let p21 := of_not_ne (fun hu => cl98 p20 hu p9)
    let p22 := fun hu => cl302 p19 hu
    let p23 := of_not_ne (fun hu => cl38 p15 hu a1)
    let p24 := fun hu => cl270 p23 hu
    let p25 := of_not_ne (fun hu => cl122 p22 p24 hu)
    let p26 := fun hu => cl250 hu p25
    cl443 p21 p26 p12 p14
  have cl580 : col 12 = 1 → col 13 ≠ 2 → col 9 ≠ 2 → col 31 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl372 hu a3
    let p1 := fun hu => cl198 hu a3
    let p2 := fun hu => cl297 a0 hu
    let p3 := of_not_ne (fun hu => cl54 hu p2 a1)
    let p4 := fun hu => cl311 p3 hu
    let p5 := fun hu => cl393 a3 hu
    let p6 := of_not_ne (fun hu => cl130 p4 p5 hu)
    let p7 := fun hu => cl340 hu p6
    let p8 := fun hu => cl129 a3 hu
    let p9 := fun hu => cl193 hu a4
    let p10 := fun hu => cl493 hu p0 p1 p7 p8 p9
    cl495 a0 p10 a3 a2 p7 a1 a4
  have cl581 : col 17 ≠ 2 → col 30 = 0 → col 9 ≠ 2 → col 31 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl269 hu a1
    let p1 := fun hu => cl365 hu a1
    let p2 := fun hu => cl372 hu a3
    let p3 := fun hu => cl198 hu a3
    let p4 := fun hu => cl129 a3 hu
    let p5 := fun hu => cl193 hu a4
    let p6 := fun hu => cl493 hu p2 p3 a0 p4 p5
    cl494 p0 p1 p6 a3 a2 a0 a4
  have cl582 : col 30 = 0 → col 13 ≠ 2 → col 9 ≠ 2 → col 31 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl393 a3 hu
    let p1 := of_not_ne (fun hu => cl581 hu a0 a2 a3 a4)
    let p2 := fun hu => cl340 p1 hu
    let p3 := of_not_ne (fun hu => cl130 hu p0 p2)
    let p4 := fun hu => cl311 hu p3
    let p5 := fun hu => cl365 hu a0
    let p6 := fun hu => cl334 p1 hu
    let p7 := of_not_ne (fun hu => cl86 p5 hu p6)
    let p8 := fun hu => cl309 hu p7
    cl54 p4 p8 a1
  have cl583 : col 31 = 1 → col 20 ≠ 2 → col 31 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl576 hu a3
    let p2 := of_not_ne (fun hu => cl162 p0 hu p1)
    let p3 := fun hu => cl360 hu p2
    let p4 := of_not_ne (fun hu => cl82 hu p3 a1)
    let p5 := fun hu => cl356 p4 hu
    let p6 := fun hu => cl396 a0 hu
    let p7 := of_not_ne (fun hu => cl142 p5 p6 hu)
    let p8 := fun hu => cl409 p7 hu
    let p9 := fun hu => cl577 hu p8 a0 a2 a3
    let p10 := of_not_ne (fun hu => cl579 hu p9 a0 a1 a3)
    let p11 := fun hu => cl410 p10 hu
    let p12 := fun hu => cl402 a0 hu
    let p13 := of_not_ne (fun hu => cl158 p11 p12 hu)
    let p14 := fun hu => cl316 hu p13
    let p15 := fun hu => cl582 hu p14 p9 a0 a3
    let p16 := fun hu => cl369 hu a0
    let p17 := fun hu => cl580 hu p14 p9 a0 a3
    let p18 := fun hu => cl454 hu p9 p15 p16 p17
    let p19 := fun hu => cl305 hu p10
    let p20 := of_not_ne (fun hu => cl50 p19 p17 hu)
    let p21 := fun hu => cl301 p20 hu
    let p22 := of_not_ne (fun hu => cl98 p18 hu p21)
    let p23 := fun hu => cl353 p4 hu
    let p24 := of_not_ne (fun hu => cl497 p13 hu a3)
    let p25 := fun hu => cl292 p24 hu
    let p26 := of_not_ne (fun hu => cl134 p23 hu p25)
    cl378 p22 p26
  have cl584 : col 12 = 2 → col 24 ≠ 1 → col 18 ≠ 1 → col 30 ≠ 0 → col 31 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl304 a0 hu
    let p1 := of_not_ne (fun hu => cl122 a3 hu p0)
    let p2 := fun hu => cl249 hu p1
    let p3 := fun hu => cl301 a0 hu
    let p4 := of_not_ne (fun hu => cl98 hu a1 p3)
    let p5 := fun hu => cl323 hu p4
    cl472 a4 p2 p3 p5 a2
  have cl585 : col 39 = 2 → col 30 ≠ 0 → col 38 ≠ 2 → col 9 ≠ 2 → col 31 = 0 → col 33 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl497 a0 hu a6)
    let p1 := fun hu => cl292 p0 hu
    let p2 := of_not_ne (fun hu => cl134 a5 hu p1)
    let p3 := fun hu => cl405 p2 hu
    let p4 := of_not_ne (fun hu => cl154 hu p3 a2)
    let p5 := fun hu => cl305 hu p4
    let p6 := fun hu => cl378 hu p2
    let p7 := fun hu => cl417 hu
    let p8 := fun hu => cl289 p0 hu
    let p9 := of_not_ne (fun hu => cl78 p7 hu p8)
    let p10 := fun hu => cl345 hu p9
    let p11 := fun hu => cl584 hu p6 p10 a1 a4
    let p12 := of_not_ne (fun hu => cl50 p5 hu p11)
    let p13 := fun hu => cl297 p12 hu
    let p14 := fun hu => cl316 hu a0
    let p15 := of_not_ne (fun hu => cl54 hu p13 p14)
    let p16 := fun hu => cl308 p15 hu
    let p17 := fun hu => cl303 p12 hu
    let p18 := of_not_ne (fun hu => cl122 a1 p17 hu)
    let p19 := fun hu => cl367 hu p18
    let p20 := of_not_ne (fun hu => cl86 p16 hu p19)
    let p21 := fun hu => cl363 p20 hu
    let p22 := fun hu => cl333 hu p20
    let p23 := fun hu => cl398 a4 hu
    let p24 := fun hu => cl418 hu
    let p25 := fun hu => cl371 hu a4
    let p26 := fun hu => cl351 p9 hu
    let p27 := of_not_ne (fun hu => cl94 p25 p26 hu)
    let p28 := fun hu => cl376 p27 hu
    let p29 := of_not_ne (fun hu => cl138 p24 hu p28)
    let p30 := fun hu => cl197 hu a4
    let p31 := fun hu => cl193 hu a6
    let p32 := of_not_ne (fun hu => cl465 p29 hu p30 p31)
    let p33 := fun hu => cl237 p32 hu
    let p34 := of_not_ne (fun hu => cl146 p23 p33 hu)
    let p35 := fun hu => cl343 hu p34
    let p36 := of_not_ne (fun hu => cl70 hu p22 p35)
    let p37 := fun hu => cl335 p36 hu
    let p38 := fun hu => cl234 p32 hu
    let p39 := of_not_ne (fun hu => cl118 p37 p38 hu)
    let p40 := fun hu => cl382 hu p39
    let p41 := of_not_ne (fun hu => cl102 hu p21 p40)
    let p42 := fun hu => cl23 hu p32
    let p43 := of_not_ne (fun hu => cl508 p39 p42 hu p31)
    let p44 := fun hu => cl231 hu p43
    let p45 := fun hu => cl317 hu a4
    cl517 p41 a3 p44 p45
  have cl586 : col 21 = 1 → col 17 ≠ 2 → col 29 ≠ 1 → col 5 ≠ 0 → col 9 ≠ 2 → col 14 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl363 a0 hu
    let p1 := fun hu => cl333 hu a0
    let p2 := of_not_ne (fun hu => cl70 hu p1 a1)
    let p3 := fun hu => cl335 p2 hu
    let p4 := of_not_ne (fun hu => cl118 p3 a2 hu)
    let p5 := fun hu => cl382 hu p4
    let p6 := of_not_ne (fun hu => cl102 hu p0 p5)
    let p7 := of_not_ne (fun hu => cl508 p4 a3 hu a6)
    let p8 := fun hu => cl231 hu p7
    cl517 p6 a4 p8 a5
  have cl587 : col 5 = 1 → col 21 ≠ 2 → col 13 ≠ 1 → col 9 ≠ 2 → col 31 = 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl392 a4 hu
    let p1 := fun hu => cl398 a4 hu
    let p2 := fun hu => cl237 a0 hu
    let p3 := of_not_ne (fun hu => cl146 p1 p2 hu)
    let p4 := fun hu => cl343 hu p3
    let p5 := fun hu => cl234 a0 hu
    let p6 := fun hu => cl23 hu a0
    let p7 := fun hu => cl317 hu a4
    let p8 := fun hu => cl586 hu p4 p5 p6 a3 p7 a5
    let p9 := of_not_ne (fun hu => cl86 hu p8 a1)
    let p10 := fun hu => cl332 hu p9
    let p11 := of_not_ne (fun hu => cl70 p10 hu p4)
    let p12 := fun hu => cl339 p11 hu
    let p13 := fun hu => cl308 hu p9
    let p14 := of_not_ne (fun hu => cl54 p13 a2 hu)
    let p15 := fun hu => cl313 p14 hu
    cl130 p0 p12 p15
  have cl588 : col 30 ≠ 1 → col 39 ≠ 2 → col 30 ≠ 0 → col 9 ≠ 2 → col 31 = 0 → col 20 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl417 hu
    let p1 := of_not_ne (fun hu => cl122 a2 a0 hu)
    let p2 := fun hu => cl367 hu p1
    let p3 := fun hu => cl401 a4 hu
    let p4 := of_not_ne (fun hu => cl158 p3 hu a1)
    let p5 := fun hu => cl315 hu p4
    let p6 := fun hu => cl587 hu p2 p5 a3 a4 a6
    let p7 := of_not_ne (fun hu => cl548 a4 a0 a3 p6 a1 a5 hu a6)
    let p8 := fun hu => cl289 p7 hu
    let p9 := of_not_ne (fun hu => cl78 p0 hu p8)
    let p10 := fun hu => cl371 hu a4
    let p11 := fun hu => cl418 hu
    let p12 := fun hu => cl197 hu a4
    let p13 := fun hu => cl465 hu p6 p12 a6
    let p14 := of_not_ne (fun hu => cl138 p11 p13 hu)
    let p15 := fun hu => cl376 hu p14
    let p16 := of_not_ne (fun hu => cl94 p10 hu p15)
    cl351 p9 p16
  have cl589 : col 5 ≠ 1 → col 17 ≠ 2 → col 29 ≠ 1 → col 13 ≠ 2 → col 12 ≠ 1 → col 30 ≠ 0 → col 31 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl398 a6 hu
    let p1 := fun hu => cl484 hu a0 p0 a1
    let p2 := of_not_ne (fun hu => cl118 p1 a2 hu)
    let p3 := fun hu => cl235 hu p2
    let p4 := of_not_ne (fun hu => cl22 hu a0 p3)
    let p5 := fun hu => cl182 hu p4
    let p6 := fun hu => cl181 hu a7
    let p7 := fun hu => cl368 hu a6
    let p8 := fun hu => cl317 hu a6
    let p9 := fun hu => cl257 hu a6
    let p10 := of_not_ne (fun hu => cl439 hu p1 p6 p7 p8 p9 a5 a1 a4 a3)
    let p11 := fun hu => cl186 hu p10
    let p12 := fun hu => cl193 hu a7
    cl6 p5 p11 p12
  have cl590 : col 30 ≠ 0 → col 38 ≠ 2 → col 9 ≠ 2 → col 31 = 0 → col 20 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl401 a3 hu
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl576 hu a5
    let p3 := of_not_ne (fun hu => cl162 p1 hu p2)
    let p4 := fun hu => cl360 hu p3
    let p5 := of_not_ne (fun hu => cl82 hu p4 a4)
    let p6 := fun hu => cl353 p5 hu
    let p7 := fun hu => cl585 hu a0 a1 a2 a3 p6 a5
    let p8 := of_not_ne (fun hu => cl158 p0 hu p7)
    let p9 := fun hu => cl411 hu p8
    let p10 := of_not_ne (fun hu => cl154 hu p9 a1)
    let p11 := fun hu => cl305 hu p10
    let p12 := fun hu => cl193 hu a5
    let p13 := of_not_ne (fun hu => cl588 hu p7 a0 a2 a3 a4 p12)
    let p14 := fun hu => cl303 hu p13
    let p15 := of_not_ne (fun hu => cl50 p11 p14 hu)
    let p16 := of_not_ne (fun hu => cl570 p10 hu p14 p7)
    let p17 := fun hu => cl308 p16 hu
    let p18 := fun hu => cl366 hu p13
    let p19 := of_not_ne (fun hu => cl86 p17 p18 hu)
    let p20 := fun hu => cl334 hu p19
    let p21 := of_not_ne (fun hu => cl432 p13 a2 p17 hu)
    let p22 := fun hu => cl381 p21 hu
    let p23 := fun hu => cl56 p16 hu
    let p24 := of_not_ne (fun hu => cl589 hu p20 p22 p23 p14 a0 a3 a5)
    let p25 := fun hu => cl183 hu p24
    let p26 := of_not_ne (fun hu => cl6 hu p25 p12)
    let p27 := fun hu => cl185 p26 hu
    let p28 := fun hu => cl249 hu p13
    let p29 := fun hu => cl125 p13 hu
    let p30 := fun hu => cl481 hu p28 p29 p11
    let p31 := of_not_ne (fun hu => cl518 a3 p27 p11 p30 p22 p20 hu p12)
    let p32 := fun hu => cl292 p31 hu
    let p33 := of_not_ne (fun hu => cl134 p6 hu p32)
    let p34 := fun hu => cl378 hu p33
    let p35 := fun hu => cl417 hu
    let p36 := fun hu => cl289 p31 hu
    let p37 := of_not_ne (fun hu => cl78 p35 hu p36)
    let p38 := fun hu => cl345 hu p37
    cl584 p15 p34 p38 a0 a3
  have cl591 : col 5 = 1 → col 26 ≠ 1 → col 29 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl234 a0 hu
    let p1 := fun hu => cl23 hu a0
    let p2 := fun hu => cl508 hu p1 a1 a3
    cl118 a2 p0 p2
  have cl592 : col 5 ≠ 1 → col 30 ≠ 1 → col 9 ≠ 2 → col 31 = 0 → col 20 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl371 hu a3
    let p2 := fun hu => cl418 hu
    let p3 := fun hu => cl197 hu a3
    let p4 := fun hu => cl193 hu a5
    let p5 := fun hu => cl465 hu a0 p3 p4
    let p6 := of_not_ne (fun hu => cl138 p2 p5 hu)
    let p7 := fun hu => cl376 hu p6
    let p8 := of_not_ne (fun hu => cl94 p1 hu p7)
    let p9 := fun hu => cl351 hu p8
    let p10 := of_not_ne (fun hu => cl78 p0 p9 hu)
    let p11 := fun hu => cl289 hu p10
    let p12 := fun hu => cl497 hu p11 a5
    cl548 a3 a1 a2 a0 p12 a4 p11 p4
  have cl593 : col 30 = 0 → col 9 ≠ 2 → col 31 = 0 → col 20 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl269 hu a0
    let p1 := of_not_ne (fun hu => cl38 p0 hu a1)
    let p2 := fun hu => cl267 p1 hu
    let p3 := fun hu => cl365 hu a0
    let p4 := fun hu => cl398 a2 hu
    let p5 := fun hu => cl123 a0 hu
    let p6 := of_not_ne (fun hu => cl592 hu p5 a1 a2 a3 a4)
    let p7 := fun hu => cl237 p6 hu
    let p8 := of_not_ne (fun hu => cl146 p4 p7 hu)
    let p9 := fun hu => cl343 hu p8
    let p10 := fun hu => cl234 p6 hu
    let p11 := fun hu => cl23 hu p6
    let p12 := fun hu => cl317 hu a2
    let p13 := fun hu => cl193 hu a4
    let p14 := fun hu => cl586 hu p9 p10 p11 a1 p12 p13
    let p15 := of_not_ne (fun hu => cl86 p3 p14 hu)
    let p16 := fun hu => cl364 p15 hu
    let p17 := of_not_ne (fun hu => cl102 hu p2 p16)
    let p18 := of_not_ne (fun hu => cl517 p17 a1 hu p12)
    let p19 := fun hu => cl380 p17 hu
    let p20 := of_not_ne (fun hu => cl591 p6 hu p19 p13)
    cl231 p18 p20
  have cl594 : col 9 ≠ 2 → col 20 ≠ 2 → col 31 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl583 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => cl126 hu p1 a2)
    let p3 := fun hu => cl371 hu p2
    let p4 := fun hu => cl418 hu
    let p5 := fun hu => cl593 hu a0 p2 a1 a3
    let p6 := of_not_ne (fun hu => cl590 p5 hu a0 p2 a1 a3)
    let p7 := fun hu => cl412 p6 hu
    let p8 := fun hu => cl193 hu a3
    let p9 := of_not_ne (fun hu => cl588 hu p7 p5 a0 p2 a1 p8)
    let p10 := fun hu => cl303 hu p9
    let p11 := fun hu => cl307 hu p6
    let p12 := of_not_ne (fun hu => cl50 hu p10 p11)
    let p13 := fun hu => cl296 p12 hu
    let p14 := fun hu => cl401 p2 hu
    let p15 := of_not_ne (fun hu => cl158 p14 hu p7)
    let p16 := fun hu => cl315 hu p15
    let p17 := of_not_ne (fun hu => cl54 p13 p16 hu)
    let p18 := fun hu => cl310 p17 hu
    let p19 := fun hu => cl587 hu p18 p16 a0 p2 p8
    let p20 := fun hu => cl197 hu p2
    let p21 := fun hu => cl465 hu p19 p20 p8
    let p22 := of_not_ne (fun hu => cl138 p4 p21 hu)
    let p23 := fun hu => cl376 hu p22
    let p24 := of_not_ne (fun hu => cl94 p3 hu p23)
    let p25 := fun hu => cl351 hu p24
    let p26 := fun hu => cl270 hu p9
    let p27 := fun hu => cl366 hu p9
    let p28 := fun hu => cl313 p17 hu
    let p29 := fun hu => cl507 hu p27 p28 p13
    let p30 := fun hu => cl392 p2 hu
    let p31 := of_not_ne (fun hu => cl130 p30 hu p28)
    let p32 := fun hu => cl339 hu p31
    let p33 := of_not_ne (fun hu => cl70 p29 p32 hu)
    let p34 := fun hu => cl343 p33 hu
    let p35 := of_not_ne (fun hu => cl567 a2 p13 p10 p26 p5 a0 p34 p28 p7 a1 hu p8)
    let p36 := fun hu => cl289 p35 hu
    cl78 p0 p25 p36
  have cl595 : col 13 ≠ 0 → col 12 ≠ 1 → col 24 ≠ 2 → col 38 ≠ 1 → col 13 ≠ 1 → col 39 ≠ 2 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl54 a0 a4 hu)
    let p1 := fun hu => cl298 hu p0
    let p2 := of_not_ne (fun hu => cl50 hu a1 p1)
    let p3 := fun hu => cl299 p2 hu
    let p4 := of_not_ne (fun hu => cl98 p3 hu a2)
    let p5 := fun hu => cl570 hu a0 a1 a5
    let p6 := of_not_ne (fun hu => cl154 p5 a3 hu)
    let p7 := fun hu => cl406 hu p6
    let p8 := of_not_ne (fun hu => cl134 a6 hu p7)
    cl378 p4 p8
  have cl596 : col 30 ≠ 0 → col 5 ≠ 1 → col 29 ≠ 1 → col 30 ≠ 2 → col 31 = 0 → col 33 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl347 hu a4
    let p1 := fun hu => cl417 hu
    let p2 := fun hu => cl371 hu a4
    let p3 := fun hu => cl418 hu
    let p4 := fun hu => cl197 hu a4
    let p5 := fun hu => cl193 hu a6
    let p6 := fun hu => cl465 hu a1 p4 p5
    let p7 := of_not_ne (fun hu => cl138 p3 p6 hu)
    let p8 := fun hu => cl376 hu p7
    let p9 := of_not_ne (fun hu => cl94 p2 hu p8)
    let p10 := fun hu => cl351 hu p9
    let p11 := of_not_ne (fun hu => cl78 p1 p10 hu)
    let p12 := fun hu => cl346 hu p11
    let p13 := of_not_ne (fun hu => cl74 p0 hu p12)
    let p14 := fun hu => cl321 hu p13
    let p15 := of_not_ne (fun hu => cl122 a0 hu a3)
    let p16 := fun hu => cl303 hu p15
    let p17 := fun hu => cl289 hu p11
    let p18 := fun hu => cl466 hu p14 a5 p17
    let p19 := fun hu => cl401 a4 hu
    let p20 := fun hu => cl497 hu p17 a6
    let p21 := of_not_ne (fun hu => cl158 p19 hu p20)
    let p22 := fun hu => cl411 hu p21
    let p23 := fun hu => cl315 hu p21
    let p24 := of_not_ne (fun hu => cl595 hu p16 p18 p22 p23 p20 a5)
    let p25 := fun hu => cl56 p24 hu
    let p26 := fun hu => cl181 hu a6
    let p27 := fun hu => cl464 p14 p16 a4 hu p25 p26
    cl589 a1 p27 a2 p25 p16 a0 a4 a6
  have cl597 : col 17 ≠ 2 → col 12 ≠ 0 → col 6 ≠ 0 → col 24 ≠ 2 → col 11 ≠ 2 → col 29 ≠ 1 → col 31 = 0 → col 31 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl329 hu a6
    let p1 := fun hu => cl515 hu a1 a2 p0 a3 a7 a5 a0 a4 a8
    let p2 := fun hu => cl181 hu a8
    let p3 := of_not_ne (fun hu => cl2 hu p1 p2)
    let p4 := fun hu => cl193 hu a8
    let p5 := of_not_ne (fun hu => cl518 a6 hu a1 a3 a5 a0 a4 p4)
    cl173 p3 p5
  have cl598 : col 5 ≠ 1 → col 9 = 2 → col 31 = 0 → col 31 ≠ 1 → col 33 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl317 hu a2
    let p1 := fun hu => cl257 hu a2
    let p2 := fun hu => cl181 hu a5
    let p3 := fun hu => cl483 hu p0 p1 a1 p2
    let p4 := fun hu => cl271 a1 hu
    let p5 := of_not_ne (fun hu => cl596 hu a0 p3 p4 a2 a4 a5)
    let p6 := fun hu => cl302 hu p5
    let p7 := fun hu => cl248 hu p5
    let p8 := fun hu => cl368 hu a2
    let p9 := fun hu => cl265 a1 hu
    let p10 := of_not_ne (fun hu => cl90 p8 hu p9)
    let p11 := fun hu => cl243 hu p10
    let p12 := fun hu => cl481 hu p11 p4 p6
    let p13 := fun hu => cl417 hu
    let p14 := fun hu => cl371 hu a2
    let p15 := fun hu => cl418 hu
    let p16 := fun hu => cl197 hu a2
    let p17 := fun hu => cl193 hu a5
    let p18 := fun hu => cl465 hu a0 p16 p17
    let p19 := of_not_ne (fun hu => cl138 p15 p18 hu)
    let p20 := fun hu => cl376 hu p19
    let p21 := of_not_ne (fun hu => cl94 p14 hu p20)
    let p22 := fun hu => cl351 hu p21
    let p23 := of_not_ne (fun hu => cl78 p13 p22 hu)
    let p24 := fun hu => cl289 hu p23
    let p25 := of_not_ne (fun hu => cl597 hu p6 p7 p12 p24 p3 a2 a3 a5)
    let p26 := fun hu => cl337 p25 hu
    let p27 := of_not_ne (fun hu => cl118 hu p3 p26)
    let p28 := fun hu => cl383 hu p27
    let p29 := fun hu => cl365 hu p5
    let p30 := fun hu => cl334 p25 hu
    let p31 := of_not_ne (fun hu => cl86 p29 hu p30)
    let p32 := fun hu => cl363 p31 hu
    cl467 a1 p28 p32 p0 p26
  have cl599 : col 24 ≠ 2 → col 18 ≠ 1 → col 22 ≠ 2 → col 31 = 0 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl477 a3 a0 hu a1 a2)
    let p1 := fun hu => cl323 p0 hu
    let p2 := of_not_ne (fun hu => cl98 p1 hu a0)
    let p3 := of_not_ne (fun hu => cl482 a1 a0 a3 a2 hu)
    let p4 := fun hu => cl292 p3 hu
    let p5 := of_not_ne (fun hu => cl134 a4 hu p4)
    cl378 p2 p5
  have cl600 : col 20 ≠ 2 → col 31 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl583 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl126 hu p0 a1)
    let p2 := fun hu => cl368 hu p1
    let p3 := of_not_ne (fun hu => cl594 hu a0 a1 a2)
    let p4 := fun hu => cl265 p3 hu
    let p5 := of_not_ne (fun hu => cl90 p2 hu p4)
    let p6 := fun hu => cl243 hu p5
    let p7 := fun hu => cl417 hu
    let p8 := fun hu => cl371 hu p1
    let p9 := fun hu => cl418 hu
    let p10 := fun hu => cl197 hu p1
    let p11 := fun hu => cl420 hu
    let p12 := fun hu => cl576 hu a2
    let p13 := of_not_ne (fun hu => cl162 p11 hu p12)
    let p14 := fun hu => cl360 hu p13
    let p15 := of_not_ne (fun hu => cl82 hu p14 a0)
    let p16 := fun hu => cl353 p15 hu
    let p17 := of_not_ne (fun hu => cl598 hu p3 p1 p0 p16 a2)
    let p18 := fun hu => cl195 hu p17
    let p19 := of_not_ne (fun hu => cl10 p10 p18 hu)
    let p20 := fun hu => cl202 p19 hu
    let p21 := of_not_ne (fun hu => cl138 p9 hu p20)
    let p22 := fun hu => cl375 hu p21
    let p23 := of_not_ne (fun hu => cl94 p8 p22 hu)
    let p24 := fun hu => cl352 hu p23
    let p25 := of_not_ne (fun hu => cl78 p7 hu p24)
    let p26 := fun hu => cl345 hu p25
    let p27 := of_not_ne (fun hu => cl599 hu p26 p4 p1 p16)
    let p28 := fun hu => cl247 hu p27
    let p29 := of_not_ne (fun hu => cl26 hu p6 p28)
    let p30 := fun hu => cl248 p29 hu
    let p31 := fun hu => cl271 p3 hu
    let p32 := of_not_ne (fun hu => cl122 p30 hu p31)
    let p33 := fun hu => cl366 hu p32
    let p34 := of_not_ne (fun hu => cl481 p27 p6 p31 hu)
    let p35 := fun hu => cl296 p34 hu
    let p36 := fun hu => cl401 p1 hu
    let p37 := fun hu => cl305 p34 hu
    let p38 := fun hu => cl379 p27 hu
    let p39 := of_not_ne (fun hu => cl134 p16 hu p38)
    let p40 := fun hu => cl405 p39 hu
    let p41 := of_not_ne (fun hu => cl154 p37 p40 hu)
    let p42 := fun hu => cl412 p41 hu
    let p43 := of_not_ne (fun hu => cl158 p36 hu p42)
    let p44 := fun hu => cl315 hu p43
    let p45 := of_not_ne (fun hu => cl54 p35 p44 hu)
    let p46 := fun hu => cl313 p45 hu
    let p47 := fun hu => cl507 hu p33 p46 p35
    let p48 := fun hu => cl398 p1 hu
    let p49 := fun hu => cl237 p17 hu
    let p50 := of_not_ne (fun hu => cl146 p48 p49 hu)
    let p51 := fun hu => cl343 hu p50
    let p52 := of_not_ne (fun hu => cl70 p47 hu p51)
    let p53 := fun hu => cl392 p1 hu
    let p54 := of_not_ne (fun hu => cl130 p53 hu p46)
    cl339 p52 p54
  have cl601 : col 9 = 2 → col 24 = 2 → col 33 ≠ 0 → col 31 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl576 hu a4
    let p2 := of_not_ne (fun hu => cl162 p0 hu p1)
    let p3 := fun hu => cl279 hu p2
    let p4 := fun hu => cl283 hu a4
    let p5 := of_not_ne (fun hu => cl42 hu p3 p4)
    let p6 := fun hu => cl272 p5 hu
    let p7 := of_not_ne (fun hu => cl600 hu a3 a4)
    let p8 := fun hu => cl328 hu p7
    let p9 := of_not_ne (fun hu => cl66 p6 hu p8)
    let p10 := fun hu => cl330 p9 hu
    let p11 := of_not_ne (fun hu => cl126 hu p10 a3)
    let p12 := fun hu => cl368 hu p11
    let p13 := of_not_ne (fun hu => cl529 a0 hu p12 a1)
    let p14 := fun hu => cl302 p13 hu
    let p15 := fun hu => cl271 a0 hu
    let p16 := of_not_ne (fun hu => cl122 p14 hu p15)
    let p17 := fun hu => cl366 hu p16
    let p18 := fun hu => cl296 p13 hu
    let p19 := fun hu => cl401 p11 hu
    let p20 := fun hu => cl305 p13 hu
    let p21 := fun hu => cl379 a1 hu
    let p22 := of_not_ne (fun hu => cl134 a2 hu p21)
    let p23 := fun hu => cl405 p22 hu
    let p24 := of_not_ne (fun hu => cl154 p20 p23 hu)
    let p25 := fun hu => cl412 p24 hu
    let p26 := of_not_ne (fun hu => cl158 p19 hu p25)
    let p27 := fun hu => cl315 hu p26
    let p28 := of_not_ne (fun hu => cl54 p18 p27 hu)
    let p29 := fun hu => cl313 p28 hu
    let p30 := fun hu => cl507 hu p17 p29 p18
    let p31 := fun hu => cl398 p11 hu
    let p32 := of_not_ne (fun hu => cl598 hu a0 p11 p10 a2 a4)
    let p33 := fun hu => cl237 p32 hu
    let p34 := of_not_ne (fun hu => cl146 p31 p33 hu)
    let p35 := fun hu => cl343 hu p34
    let p36 := of_not_ne (fun hu => cl70 p30 hu p35)
    let p37 := fun hu => cl392 p11 hu
    let p38 := of_not_ne (fun hu => cl130 p37 hu p29)
    cl339 p36 p38
  have cl602 : col 19 = 2 → col 24 = 2 → col 33 ≠ 0 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl289 hu a0
    let p1 := of_not_ne (fun hu => cl466 a1 hu a2 p0)
    let p2 := fun hu => cl346 hu a0
    let p3 := of_not_ne (fun hu => cl74 a3 hu p2)
    cl321 p1 p3
  have cl604 : col 12 = 1 → col 30 ≠ 0 → col 5 = 1 → col 9 ≠ 2 → col 31 = 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl297 a0 hu
    let p1 := of_not_ne (fun hu => cl587 a2 hu p0 a3 a4 a5)
    let p2 := fun hu => cl303 a0 hu
    let p3 := of_not_ne (fun hu => cl122 a1 p2 hu)
    cl367 p1 p3
  have cl605 : col 12 = 0 → col 5 = 1 → col 9 ≠ 2 → col 38 ≠ 1 → col 31 = 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl296 a0 hu
    let p1 := fun hu => cl401 a4 hu
    let p2 := fun hu => cl305 a0 hu
    let p3 := of_not_ne (fun hu => cl154 p2 a3 hu)
    let p4 := fun hu => cl412 p3 hu
    let p5 := of_not_ne (fun hu => cl158 p1 hu p4)
    let p6 := fun hu => cl315 hu p5
    let p7 := of_not_ne (fun hu => cl54 p0 p6 hu)
    let p8 := of_not_ne (fun hu => cl587 a1 hu p6 a2 a4 a5)
    cl310 p7 p8
  have cl606 : col 24 = 2 → col 33 ≠ 0 → col 31 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl576 hu a3
    let p3 := of_not_ne (fun hu => cl162 p1 hu p2)
    let p4 := fun hu => cl279 hu p3
    let p5 := fun hu => cl283 hu a3
    let p6 := of_not_ne (fun hu => cl42 hu p4 p5)
    let p7 := fun hu => cl272 p6 hu
    let p8 := of_not_ne (fun hu => cl600 hu a2 a3)
    let p9 := fun hu => cl328 hu p8
    let p10 := of_not_ne (fun hu => cl66 p7 hu p9)
    let p11 := fun hu => cl330 p10 hu
    let p12 := of_not_ne (fun hu => cl126 hu p11 a2)
    let p13 := fun hu => cl371 hu p12
    let p14 := fun hu => cl417 hu
    let p15 := fun hu => cl347 hu p12
    let p16 := fun hu => cl602 hu a0 a1 p15
    let p17 := of_not_ne (fun hu => cl78 p14 hu p16)
    let p18 := fun hu => cl351 p17 hu
    let p19 := of_not_ne (fun hu => cl94 p13 p18 hu)
    let p20 := fun hu => cl376 p19 hu
    let p21 := of_not_ne (fun hu => cl138 p0 hu p20)
    let p22 := fun hu => cl197 hu p12
    let p23 := fun hu => cl193 hu a3
    let p24 := of_not_ne (fun hu => cl465 p21 hu p22 p23)
    let p25 := fun hu => cl601 hu a0 a1 a2 a3
    let p26 := fun hu => cl379 a0 hu
    let p27 := of_not_ne (fun hu => cl134 a1 hu p26)
    let p28 := fun hu => cl405 p27 hu
    let p29 := fun hu => cl605 hu p24 p25 p28 p12 p23
    let p30 := fun hu => cl301 hu a0
    let p31 := of_not_ne (fun hu => cl50 p29 hu p30)
    let p32 := of_not_ne (fun hu => cl604 p31 hu p24 p25 p12 p23)
    let p33 := fun hu => cl269 hu p32
    let p34 := of_not_ne (fun hu => cl38 p33 hu p25)
    let p35 := fun hu => cl267 p34 hu
    let p36 := fun hu => cl297 p31 hu
    let p37 := of_not_ne (fun hu => cl587 p24 hu p36 p25 p12 p23)
    let p38 := fun hu => cl364 p37 hu
    let p39 := of_not_ne (fun hu => cl102 hu p35 p38)
    let p40 := fun hu => cl317 hu p12
    let p41 := of_not_ne (fun hu => cl517 p39 p25 hu p40)
    let p42 := fun hu => cl380 p39 hu
    let p43 := of_not_ne (fun hu => cl591 p24 hu p42 p23)
    cl231 p41 p43
  have cl607 : col 25 = 0 → col 5 = 1 → col 9 ≠ 2 → col 14 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl517 a0 a2 hu a3)
    let p1 := fun hu => cl380 a0 hu
    let p2 := of_not_ne (fun hu => cl591 a1 hu p1 a4)
    cl231 p0 p2
  have cl608 : col 9 = 0 → col 22 ≠ 1 → col 7 ≠ 1 → col 5 = 1 → col 9 ≠ 2 → col 15 ≠ 0 → col 24 ≠ 2 → col 31 = 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl39 a0 hu
    let p1 := fun hu => cl269 a0 hu
    let p2 := of_not_ne (fun hu => cl469 a4 p0 p1 a6 hu a5 a1 a2)
    cl604 p2 p1 a3 a4 a7 a8
  have cl609 : col 5 = 1 → col 9 ≠ 2 → col 24 = 0 → col 24 ≠ 2 → col 33 ≠ 0 → col 31 = 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl398 a5 hu
    let p1 := fun hu => cl237 a0 hu
    let p2 := of_not_ne (fun hu => cl146 p0 p1 hu)
    let p3 := fun hu => cl343 hu p2
    let p4 := fun hu => cl234 a0 hu
    let p5 := fun hu => cl23 hu a0
    let p6 := fun hu => cl317 hu a5
    let p7 := fun hu => cl586 hu p3 p4 p5 a1 p6 a6
    let p8 := fun hu => cl607 hu a0 a1 p6 a6
    let p9 := fun hu => cl323 hu a2
    let p10 := fun hu => cl183 hu a0
    let p11 := of_not_ne (fun hu => cl6 hu p10 a6)
    let p12 := fun hu => cl185 p11 hu
    let p13 := fun hu => cl299 hu a2
    let p14 := of_not_ne (fun hu => cl518 a5 p12 p13 a3 p4 p3 hu a6)
    let p15 := fun hu => cl286 p14 hu
    let p16 := of_not_ne (fun hu => cl62 p9 hu p15)
    let p17 := fun hu => cl321 p16 hu
    let p18 := of_not_ne (fun hu => cl477 a5 a3 p9 p17 hu)
    let p19 := fun hu => cl93 hu p18
    let p20 := fun hu => cl252 hu p16
    let p21 := fun hu => cl608 hu p19 p20 a0 a1 p9 a3 a5 a6
    let p22 := of_not_ne (fun hu => cl38 p21 hu a1)
    let p23 := fun hu => cl267 p22 hu
    let p24 := of_not_ne (fun hu => cl102 p8 p23 hu)
    let p25 := fun hu => cl364 hu p24
    let p26 := of_not_ne (fun hu => cl86 hu p7 p25)
    let p27 := fun hu => cl365 p26 hu
    let p28 := of_not_ne (fun hu => cl587 a0 p25 hu a1 a5 a6)
    let p29 := fun hu => cl297 hu p28
    cl454 a2 a1 p27 p19 p29
  have cl610 : col 9 ≠ 2 → col 33 ≠ 0 → col 31 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl600 hu a2 a3)
    let p1 := fun hu => cl355 p0 hu
    let p2 := of_not_ne (fun hu => cl134 a1 hu p1)
    let p3 := fun hu => cl378 hu p2
    let p4 := fun hu => cl606 hu a1 a2 a3
    let p5 := of_not_ne (fun hu => cl98 hu p3 p4)
    let p6 := fun hu => cl245 hu p5
    let p7 := fun hu => cl420 hu
    let p8 := fun hu => cl576 hu a3
    let p9 := of_not_ne (fun hu => cl162 p7 hu p8)
    let p10 := fun hu => cl279 hu p9
    let p11 := fun hu => cl283 hu a3
    let p12 := of_not_ne (fun hu => cl42 hu p10 p11)
    let p13 := fun hu => cl272 p12 hu
    let p14 := fun hu => cl328 hu p0
    let p15 := of_not_ne (fun hu => cl66 p13 hu p14)
    let p16 := fun hu => cl330 p15 hu
    let p17 := of_not_ne (fun hu => cl126 hu p16 a2)
    let p18 := fun hu => cl347 hu p17
    let p19 := fun hu => cl417 hu
    let p20 := fun hu => cl371 hu p17
    let p21 := fun hu => cl418 hu
    let p22 := fun hu => cl193 hu a3
    let p23 := fun hu => cl609 hu a0 p5 p4 a1 p17 p22
    let p24 := fun hu => cl197 hu p17
    let p25 := fun hu => cl465 hu p23 p24 p22
    let p26 := of_not_ne (fun hu => cl138 p21 p25 hu)
    let p27 := fun hu => cl376 hu p26
    let p28 := of_not_ne (fun hu => cl94 p20 hu p27)
    let p29 := fun hu => cl351 hu p28
    let p30 := of_not_ne (fun hu => cl78 p19 p29 hu)
    let p31 := fun hu => cl346 hu p30
    let p32 := of_not_ne (fun hu => cl74 p18 hu p31)
    let p33 := fun hu => cl321 hu p32
    let p34 := fun hu => cl254 hu p17
    let p35 := fun hu => cl433 hu p33 p34 p4
    let p36 := fun hu => cl368 hu p17
    let p37 := of_not_ne (fun hu => cl547 p6 p35 p36 hu a0)
    let p38 := fun hu => cl303 hu p37
    let p39 := fun hu => cl405 p2 hu
    let p40 := fun hu => cl401 p17 hu
    let p41 := fun hu => cl289 hu p30
    let p42 := fun hu => cl497 hu p41 a3
    let p43 := of_not_ne (fun hu => cl158 p40 hu p42)
    let p44 := fun hu => cl315 hu p43
    let p45 := of_not_ne (fun hu => cl595 hu p38 p4 p39 p44 p42 a1)
    let p46 := fun hu => cl308 p45 hu
    let p47 := fun hu => cl123 hu p37
    let p48 := fun hu => cl125 p37 hu
    let p49 := of_not_ne (fun hu => cl596 p47 p23 hu p48 p17 a1 a3)
    let p50 := fun hu => cl381 hu p49
    cl432 p37 a0 p46 p50
  have cl611 : col 33 ≠ 0 → col 31 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl576 hu a2
    let p2 := of_not_ne (fun hu => cl162 p0 hu p1)
    let p3 := fun hu => cl279 hu p2
    let p4 := fun hu => cl283 hu a2
    let p5 := of_not_ne (fun hu => cl42 hu p3 p4)
    let p6 := fun hu => cl272 p5 hu
    let p7 := of_not_ne (fun hu => cl600 hu a1 a2)
    let p8 := fun hu => cl328 hu p7
    let p9 := of_not_ne (fun hu => cl66 p6 hu p8)
    let p10 := fun hu => cl330 p9 hu
    let p11 := of_not_ne (fun hu => cl126 hu p10 a1)
    let p12 := of_not_ne (fun hu => cl610 hu a0 a1 a2)
    let p13 := of_not_ne (fun hu => cl598 hu p12 p11 p10 a0 a2)
    let p14 := fun hu => cl183 hu p13
    let p15 := fun hu => cl193 hu a2
    let p16 := of_not_ne (fun hu => cl6 hu p14 p15)
    let p17 := fun hu => cl185 p16 hu
    let p18 := fun hu => cl355 p7 hu
    let p19 := of_not_ne (fun hu => cl134 a0 hu p18)
    let p20 := fun hu => cl378 hu p19
    let p21 := fun hu => cl606 hu a0 a1 a2
    let p22 := of_not_ne (fun hu => cl98 hu p20 p21)
    let p23 := fun hu => cl299 hu p22
    let p24 := fun hu => cl317 hu p11
    let p25 := fun hu => cl257 hu p11
    let p26 := fun hu => cl181 hu a2
    let p27 := fun hu => cl483 hu p24 p25 p12 p26
    let p28 := fun hu => cl398 p11 hu
    let p29 := fun hu => cl237 p13 hu
    let p30 := of_not_ne (fun hu => cl146 p28 p29 hu)
    let p31 := fun hu => cl343 hu p30
    let p32 := fun hu => cl323 hu p22
    let p33 := fun hu => cl265 p12 hu
    let p34 := of_not_ne (fun hu => cl477 p11 p21 p32 hu p33)
    let p35 := fun hu => cl321 hu p34
    let p36 := of_not_ne (fun hu => cl62 p32 p35 hu)
    let p37 := fun hu => cl286 hu p36
    cl518 p11 p17 p23 p21 p27 p31 p37 p15
  have cl612 : col 12 = 0 → col 30 ≠ 2 → col 17 ≠ 2 → col 13 ≠ 1 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl302 a0 hu
    let p1 := of_not_ne (fun hu => cl122 p0 hu a1)
    let p2 := fun hu => cl366 hu p1
    let p3 := fun hu => cl296 a0 hu
    let p4 := of_not_ne (fun hu => cl54 p3 a3 hu)
    let p5 := fun hu => cl313 p4 hu
    let p6 := fun hu => cl507 hu p2 p5 p3
    let p7 := of_not_ne (fun hu => cl70 p6 hu a2)
    let p8 := of_not_ne (fun hu => cl130 a4 hu p5)
    cl339 p7 p8
  have cl613 : col 9 = 2 → col 17 ≠ 2 → col 13 ≠ 1 → col 38 = 2 → col 33 ≠ 1 → col 32 ≠ 0 → col 22 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl271 a0 hu
    let p1 := fun hu => cl612 hu p0 a1 a2 a5
    let p2 := fun hu => cl265 a0 hu
    let p3 := of_not_ne (fun hu => cl90 a6 hu p2)
    let p4 := fun hu => cl243 hu p3
    let p5 := fun hu => cl481 hu p4 p0 p1
    cl502 a3 p1 a4 p5
  have cl614 : col 31 ≠ 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl576 hu a1
    let p3 := of_not_ne (fun hu => cl162 p1 hu p2)
    let p4 := fun hu => cl279 hu p3
    let p5 := fun hu => cl283 hu a1
    let p6 := of_not_ne (fun hu => cl42 hu p4 p5)
    let p7 := fun hu => cl272 p6 hu
    let p8 := of_not_ne (fun hu => cl600 hu a0 a1)
    let p9 := fun hu => cl328 hu p8
    let p10 := of_not_ne (fun hu => cl66 p7 hu p9)
    let p11 := fun hu => cl330 p10 hu
    let p12 := of_not_ne (fun hu => cl126 hu p11 a0)
    let p13 := fun hu => cl371 hu p12
    let p14 := fun hu => cl417 hu
    let p15 := of_not_ne (fun hu => cl611 hu a0 a1)
    let p16 := fun hu => cl290 hu p15
    let p17 := fun hu => cl294 hu p3
    let p18 := of_not_ne (fun hu => cl46 p16 p17 hu)
    let p19 := fun hu => cl289 p18 hu
    let p20 := of_not_ne (fun hu => cl78 p14 hu p19)
    let p21 := fun hu => cl351 p20 hu
    let p22 := of_not_ne (fun hu => cl94 p13 p21 hu)
    let p23 := fun hu => cl376 p22 hu
    let p24 := of_not_ne (fun hu => cl138 p0 hu p23)
    let p25 := fun hu => cl197 hu p12
    let p26 := fun hu => cl193 hu a1
    let p27 := of_not_ne (fun hu => cl465 p24 hu p25 p26)
    let p28 := fun hu => cl398 p12 hu
    let p29 := fun hu => cl237 p27 hu
    let p30 := of_not_ne (fun hu => cl146 p28 p29 hu)
    let p31 := fun hu => cl343 hu p30
    let p32 := fun hu => cl401 p12 hu
    let p33 := fun hu => cl404 p15 hu
    let p34 := fun hu => cl395 p12 hu
    let p35 := fun hu => cl358 p8 hu
    let p36 := of_not_ne (fun hu => cl142 p34 hu p35)
    let p37 := fun hu => cl408 p36 hu
    let p38 := of_not_ne (fun hu => cl154 p33 p37 hu)
    let p39 := fun hu => cl412 p38 hu
    let p40 := of_not_ne (fun hu => cl158 p32 hu p39)
    let p41 := fun hu => cl315 hu p40
    let p42 := fun hu => cl135 p15 hu
    let p43 := fun hu => cl392 p12 hu
    let p44 := fun hu => cl368 hu p12
    let p45 := fun hu => cl613 hu p31 p41 p38 p42 p43 p44
    let p46 := fun hu => cl605 hu p27 p45 p37 p12 p26
    let p47 := fun hu => cl307 hu p38
    let p48 := of_not_ne (fun hu => cl50 p46 hu p47)
    let p49 := of_not_ne (fun hu => cl604 p48 hu p27 p45 p12 p26)
    let p50 := fun hu => cl269 hu p49
    let p51 := fun hu => cl317 hu p12
    let p52 := fun hu => cl607 hu p27 p45 p51 p26
    let p53 := of_not_ne (fun hu => cl587 p27 hu p41 p45 p12 p26)
    let p54 := fun hu => cl364 p53 hu
    let p55 := of_not_ne (fun hu => cl102 p52 hu p54)
    let p56 := fun hu => cl267 hu p55
    cl38 p50 p56 p45
  have cl615 : col 9 = 1 → col 13 ≠ 1 → col 17 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl614 hu a3)
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl553 a2 hu a3
    let p3 := of_not_ne (fun hu => cl162 p1 hu p2)
    let p4 := fun hu => cl279 hu p3
    let p5 := fun hu => cl283 hu a3
    let p6 := of_not_ne (fun hu => cl42 hu p4 p5)
    let p7 := fun hu => cl272 p6 hu
    let p8 := of_not_ne (fun hu => cl513 p0 hu p7 p5)
    let p9 := fun hu => cl177 hu p8
    let p10 := fun hu => cl181 hu a3
    let p11 := of_not_ne (fun hu => cl2 hu p9 p10)
    let p12 := fun hu => cl170 p11 hu
    let p13 := fun hu => cl259 hu p0
    let p14 := of_not_ne (fun hu => cl34 p12 hu p13)
    let p15 := fun hu => cl222 hu p14
    let p16 := fun hu => cl400 p0 hu
    let p17 := fun hu => cl394 p0 hu
    let p18 := fun hu => cl319 hu p0
    let p19 := fun hu => cl173 p11 hu
    let p20 := fun hu => cl261 a0 hu
    let p21 := of_not_ne (fun hu => cl58 hu p20 p18)
    let p22 := fun hu => cl224 hu p21
    let p23 := of_not_ne (fun hu => cl539 p11 p13 p22 hu)
    let p24 := fun hu => cl267 a0 hu
    let p25 := of_not_ne (fun hu => cl559 p23 p22 p24 hu)
    let p26 := fun hu => cl121 hu p25
    let p27 := fun hu => cl193 hu a3
    cl520 a0 p15 p16 p17 p18 p19 a1 p26 a2 p27
  have cl616 : col 15 = 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl320 a0 hu
    let p2 := of_not_ne (fun hu => cl614 hu a1)
    let p3 := fun hu => cl349 hu p2
    let p4 := of_not_ne (fun hu => cl74 p1 hu p3)
    let p5 := fun hu => cl345 p4 hu
    let p6 := fun hu => cl284 hu a0
    let p7 := fun hu => cl420 hu
    let p8 := fun hu => cl576 hu a1
    let p9 := of_not_ne (fun hu => cl162 p7 hu p8)
    let p10 := fun hu => cl294 hu p9
    let p11 := of_not_ne (fun hu => cl46 p6 p10 hu)
    let p12 := fun hu => cl289 p11 hu
    cl78 p0 p5 p12
  have cl617 : col 11 = 2 → col 6 ≠ 1 → col 33 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl616 hu a3
    let p1 := fun hu => cl286 a0 hu
    let p2 := of_not_ne (fun hu => cl62 p0 hu p1)
    let p3 := fun hu => cl252 hu p2
    let p4 := of_not_ne (fun hu => cl614 hu a3)
    let p5 := fun hu => cl256 hu p4
    let p6 := of_not_ne (fun hu => cl30 hu p3 p5)
    let p7 := fun hu => cl239 hu p6
    let p8 := fun hu => cl292 a0 hu
    let p9 := of_not_ne (fun hu => cl134 hu a2 p8)
    let p10 := fun hu => cl377 hu p9
    let p11 := fun hu => cl324 p2 hu
    let p12 := of_not_ne (fun hu => cl98 p10 p11 hu)
    let p13 := fun hu => cl247 hu p12
    cl26 p7 a1 p13
  have cl618 : col 13 ≠ 1 → col 33 ≠ 1 → col 17 ≠ 2 → col 12 ≠ 0 → col 9 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl615 hu a0 a2 a5
    let p1 := of_not_ne (fun hu => cl38 hu p0 a4)
    let p2 := fun hu => cl263 p1 hu
    let p3 := of_not_ne (fun hu => cl614 hu a5)
    let p4 := fun hu => cl370 hu p3
    let p5 := of_not_ne (fun hu => cl90 p2 hu p4)
    let p6 := fun hu => cl243 hu p5
    let p7 := fun hu => cl616 hu a5
    let p8 := fun hu => cl617 hu p6 a1 a5
    let p9 := fun hu => cl444 hu p7 a1 p8
    let p10 := fun hu => cl397 p3 hu
    let p11 := fun hu => cl388 hu p3
    let p12 := fun hu => cl331 hu p3
    let p13 := fun hu => cl319 hu p3
    let p14 := fun hu => cl259 hu p3
    let p15 := fun hu => cl403 p3 hu
    let p16 := fun hu => cl540 hu a3 a0 p15
    let p17 := fun hu => cl502 hu a3 a1 p9
    let p18 := of_not_ne (fun hu => cl154 hu p16 p17)
    let p19 := fun hu => cl407 hu p18
    let p20 := fun hu => cl420 hu
    let p21 := fun hu => cl553 a2 hu a5
    let p22 := of_not_ne (fun hu => cl162 p20 hu p21)
    let p23 := fun hu => cl294 hu p22
    let p24 := of_not_ne (fun hu => cl46 hu p23 p8)
    let p25 := fun hu => cl290 p24 hu
    let p26 := of_not_ne (fun hu => cl134 p25 a1 hu)
    let p27 := fun hu => cl355 hu p26
    let p28 := of_not_ne (fun hu => cl524 p3 a0 p19 a3 p9 hu a2 p27 a5)
    let p29 := fun hu => cl381 hu p28
    let p30 := of_not_ne (fun hu => cl549 p2 p6 p9 p10 p11 p4 p12 p13 p14 hu a4 p29 p27 a5)
    let p31 := fun hu => cl119 hu p28
    let p32 := fun hu => cl436 hu p29 p31 a2
    cl432 p30 a4 p32 p29
  have cl619 : col 33 ≠ 1 → col 17 ≠ 2 → col 12 ≠ 0 → col 9 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl618 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl315 p0 hu
    let p2 := of_not_ne (fun hu => cl614 hu a4)
    let p3 := fun hu => cl403 p2 hu
    let p4 := of_not_ne (fun hu => cl158 hu p1 p3)
    let p5 := fun hu => cl55 hu p0
    let p6 := fun hu => cl297 hu p0
    let p7 := fun hu => cl570 hu p5 p6 p3
    let p8 := of_not_ne (fun hu => cl50 a2 p6 hu)
    let p9 := fun hu => cl307 p8 hu
    let p10 := of_not_ne (fun hu => cl154 p7 hu p9)
    let p11 := fun hu => cl408 hu p10
    let p12 := fun hu => cl301 p8 hu
    let p13 := fun hu => cl129 hu p2
    let p14 := fun hu => cl309 p0 hu
    let p15 := fun hu => cl394 p2 hu
    let p16 := fun hu => cl507 hu p14 p15 p5
    let p17 := of_not_ne (fun hu => cl70 p16 hu a1)
    let p18 := fun hu => cl336 p17 hu
    let p19 := of_not_ne (fun hu => cl510 p4 p11 a0 p7 p12 p13 p18 a1 hu a4)
    let p20 := fun hu => cl355 p19 hu
    let p21 := of_not_ne (fun hu => cl134 hu a0 p20)
    let p22 := fun hu => cl290 hu p21
    let p23 := fun hu => cl420 hu
    let p24 := fun hu => cl553 a1 hu a4
    let p25 := of_not_ne (fun hu => cl162 p23 hu p24)
    let p26 := fun hu => cl294 hu p25
    let p27 := of_not_ne (fun hu => cl46 p22 p26 hu)
    let p28 := fun hu => cl377 hu p21
    let p29 := of_not_ne (fun hu => cl98 p28 hu p12)
    let p30 := fun hu => cl246 hu p29
    cl617 p27 p30 a0 a4
  have cl620 : col 13 = 1 → col 38 ≠ 1 → col 12 ≠ 0 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl297 hu a0
    let p1 := of_not_ne (fun hu => cl50 a2 p0 hu)
    let p2 := fun hu => cl55 hu a0
    let p3 := fun hu => cl570 hu p2 p0 a3
    let p4 := of_not_ne (fun hu => cl154 p3 a1 hu)
    cl307 p1 p4
  have cl621 : col 21 ≠ 0 → col 30 = 1 → col 13 ≠ 1 → col 17 ≠ 2 → col 9 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl614 hu a5)
    let p1 := fun hu => cl394 p0 hu
    let p2 := fun hu => cl521 hu a0 p1 a2
    let p3 := of_not_ne (fun hu => cl70 hu p2 a3)
    let p4 := fun hu => cl400 p0 hu
    let p5 := of_not_ne (fun hu => cl432 a1 a4 a0 hu)
    let p6 := fun hu => cl381 p5 hu
    let p7 := fun hu => cl193 hu a5
    let p8 := of_not_ne (fun hu => cl523 p3 hu p4 p6 p7)
    let p9 := fun hu => cl173 hu p8
    let p10 := fun hu => cl420 hu
    let p11 := fun hu => cl553 a3 hu a5
    let p12 := of_not_ne (fun hu => cl162 p10 hu p11)
    let p13 := fun hu => cl279 hu p12
    let p14 := fun hu => cl283 hu a5
    let p15 := of_not_ne (fun hu => cl42 hu p13 p14)
    let p16 := fun hu => cl272 p15 hu
    let p17 := of_not_ne (fun hu => cl513 p0 hu p16 p14)
    let p18 := fun hu => cl177 hu p17
    let p19 := fun hu => cl181 hu a5
    cl2 p9 p18 p19
  have cl622 : col 30 = 1 → col 17 ≠ 2 → col 12 ≠ 0 → col 9 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl619 hu a1 a2 a3 a4)
    let p1 := fun hu => cl405 p0 hu
    let p2 := of_not_ne (fun hu => cl614 hu a4)
    let p3 := fun hu => cl403 p2 hu
    let p4 := fun hu => cl620 hu p1 a2 p3
    let p5 := fun hu => cl303 hu a0
    let p6 := of_not_ne (fun hu => cl50 a2 p5 hu)
    let p7 := fun hu => cl298 p6 hu
    let p8 := of_not_ne (fun hu => cl54 hu p4 p7)
    let p9 := of_not_ne (fun hu => cl621 hu a0 p4 a1 a3 a4)
    cl308 p8 p9
  have cl623 : col 17 ≠ 2 → col 12 ≠ 0 → col 9 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl616 hu a3
    let p1 := of_not_ne (fun hu => cl619 hu a0 a1 a2 a3)
    let p2 := fun hu => cl405 p1 hu
    let p3 := of_not_ne (fun hu => cl614 hu a3)
    let p4 := fun hu => cl403 p3 hu
    let p5 := fun hu => cl620 hu p2 a1 p4
    let p6 := fun hu => cl615 hu p5 a0 a3
    let p7 := of_not_ne (fun hu => cl38 hu p6 a2)
    let p8 := fun hu => cl370 hu p3
    let p9 := fun hu => cl622 hu a0 a1 a2 a3
    let p10 := of_not_ne (fun hu => cl519 p7 p8 p9 hu)
    let p11 := fun hu => cl239 p10 hu
    let p12 := fun hu => cl256 hu p3
    let p13 := of_not_ne (fun hu => cl30 p11 hu p12)
    let p14 := fun hu => cl252 p13 hu
    let p15 := fun hu => cl245 p10 hu
    let p16 := fun hu => cl378 hu p1
    let p17 := of_not_ne (fun hu => cl98 p15 p16 hu)
    let p18 := fun hu => cl325 hu p17
    cl62 p0 p14 p18
  have cl624 : col 30 ≠ 1 → col 9 = 0 → col 12 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl616 hu a3
    let p1 := of_not_ne (fun hu => cl614 hu a3)
    let p2 := fun hu => cl370 hu p1
    let p3 := of_not_ne (fun hu => cl519 a1 p2 a0 hu)
    let p4 := fun hu => cl239 p3 hu
    let p5 := fun hu => cl256 hu p1
    let p6 := of_not_ne (fun hu => cl30 p4 hu p5)
    let p7 := fun hu => cl252 p6 hu
    let p8 := fun hu => cl245 p3 hu
    let p9 := fun hu => cl269 a1 hu
    let p10 := of_not_ne (fun hu => cl122 p9 a0 hu)
    let p11 := fun hu => cl304 hu p10
    let p12 := of_not_ne (fun hu => cl50 a2 hu p11)
    let p13 := fun hu => cl300 p12 hu
    let p14 := of_not_ne (fun hu => cl98 p8 p13 hu)
    let p15 := fun hu => cl325 hu p14
    cl62 p0 p7 p15
  have cl625 : col 30 = 1 → col 13 ≠ 1 → col 21 ≠ 2 → col 12 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl366 hu a0
    let p1 := of_not_ne (fun hu => cl86 hu p0 a2)
    let p2 := fun hu => cl308 hu p1
    let p3 := fun hu => cl303 hu a0
    let p4 := of_not_ne (fun hu => cl50 a3 p3 hu)
    let p5 := fun hu => cl298 p4 hu
    cl54 p2 a1 p5
  have cl626 : col 9 = 1 → col 29 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl614 hu a2)
    let p1 := fun hu => cl259 hu p0
    let p2 := fun hu => cl261 a0 hu
    let p3 := fun hu => cl319 hu p0
    let p4 := of_not_ne (fun hu => cl58 hu p2 p3)
    let p5 := fun hu => cl224 hu p4
    let p6 := fun hu => cl267 a0 hu
    let p7 := fun hu => cl559 hu p5 p6 a1
    let p8 := fun hu => cl539 hu p1 p5 p7
    let p9 := fun hu => cl420 hu
    let p10 := fun hu => cl576 hu a2
    let p11 := of_not_ne (fun hu => cl162 p9 hu p10)
    let p12 := fun hu => cl279 hu p11
    let p13 := fun hu => cl283 hu a2
    let p14 := of_not_ne (fun hu => cl42 hu p12 p13)
    let p15 := fun hu => cl272 p14 hu
    let p16 := of_not_ne (fun hu => cl513 p0 hu p15 p13)
    let p17 := fun hu => cl177 hu p16
    let p18 := fun hu => cl181 hu a2
    cl2 p8 p17 p18
  have cl627 : col 12 ≠ 0 → col 9 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl623 hu a0 a1 a2)
    let p1 := fun hu => cl337 p0 hu
    let p2 := fun hu => cl626 hu p1 a2
    let p3 := of_not_ne (fun hu => cl38 hu p2 a1)
    let p4 := of_not_ne (fun hu => cl624 hu p3 a0 a2)
    let p5 := fun hu => cl334 p0 hu
    let p6 := of_not_ne (fun hu => cl625 p4 hu p5 a0)
    let p7 := of_not_ne (fun hu => cl614 hu a2)
    let p8 := fun hu => cl403 p7 hu
    let p9 := of_not_ne (fun hu => cl620 p6 hu a0 p8)
    let p10 := fun hu => cl408 hu p9
    let p11 := fun hu => cl397 p7 hu
    let p12 := of_not_ne (fun hu => cl142 hu p10 p11)
    let p13 := fun hu => cl356 hu p12
    let p14 := fun hu => cl420 hu
    let p15 := fun hu => cl576 hu a2
    let p16 := of_not_ne (fun hu => cl162 p14 hu p15)
    let p17 := fun hu => cl360 hu p16
    let p18 := of_not_ne (fun hu => cl82 p13 p17 hu)
    let p19 := fun hu => cl294 hu p16
    let p20 := fun hu => cl263 p3 hu
    let p21 := fun hu => cl370 hu p7
    let p22 := of_not_ne (fun hu => cl90 p20 hu p21)
    let p23 := fun hu => cl243 hu p22
    let p24 := fun hu => cl405 hu p9
    let p25 := fun hu => cl617 hu p23 p24 a2
    let p26 := of_not_ne (fun hu => cl46 hu p19 p25)
    let p27 := fun hu => cl290 p26 hu
    let p28 := of_not_ne (fun hu => cl134 p27 p24 hu)
    cl355 p18 p28
  have cl628 : col 38 = 1 → col 6 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl408 hu a0
    let p1 := of_not_ne (fun hu => cl614 hu a2)
    let p2 := fun hu => cl397 p1 hu
    let p3 := of_not_ne (fun hu => cl142 hu p0 p2)
    let p4 := fun hu => cl356 hu p3
    let p5 := fun hu => cl420 hu
    let p6 := fun hu => cl576 hu a2
    let p7 := of_not_ne (fun hu => cl162 p5 hu p6)
    let p8 := fun hu => cl360 hu p7
    let p9 := of_not_ne (fun hu => cl82 p4 p8 hu)
    let p10 := fun hu => cl294 hu p7
    let p11 := fun hu => cl405 hu a0
    let p12 := fun hu => cl617 hu a1 p11 a2
    let p13 := of_not_ne (fun hu => cl46 hu p10 p12)
    let p14 := fun hu => cl290 p13 hu
    let p15 := of_not_ne (fun hu => cl134 p14 p11 hu)
    cl355 p9 p15
  have cl629 : col 33 ≠ 1 → col 33 ≠ 2 → col 6 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl134 hu a0 a1)
    let p1 := fun hu => cl290 hu p0
    let p2 := fun hu => cl617 hu a2 a0 a3
    let p3 := of_not_ne (fun hu => cl46 p1 hu p2)
    let p4 := fun hu => cl420 hu
    let p5 := fun hu => cl576 hu a3
    let p6 := of_not_ne (fun hu => cl162 p4 hu p5)
    cl294 p3 p6
  have cl630 : col 6 ≠ 1 → col 12 = 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl299 a1 hu
    let p1 := fun hu => cl305 a1 hu
    let p2 := fun hu => cl628 hu a0 a2
    let p3 := of_not_ne (fun hu => cl154 p1 p2 hu)
    let p4 := fun hu => cl406 hu p3
    let p5 := of_not_ne (fun hu => cl629 hu p4 a0 a2)
    let p6 := fun hu => cl378 hu p5
    let p7 := of_not_ne (fun hu => cl98 p0 p6 hu)
    let p8 := fun hu => cl247 hu p7
    let p9 := of_not_ne (fun hu => cl26 hu a0 p8)
    let p10 := fun hu => cl239 p9 hu
    let p11 := fun hu => cl616 hu a2
    let p12 := fun hu => cl325 hu p7
    let p13 := of_not_ne (fun hu => cl62 p11 hu p12)
    let p14 := fun hu => cl252 hu p13
    let p15 := of_not_ne (fun hu => cl614 hu a2)
    let p16 := fun hu => cl256 hu p15
    cl30 p10 p14 p16
  have cl631 : col 9 ≠ 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl614 hu a1)
    let p1 := fun hu => cl370 hu p0
    let p2 := of_not_ne (fun hu => cl627 hu a0 a1)
    let p3 := of_not_ne (fun hu => cl630 hu p2 a1)
    let p4 := fun hu => cl249 p3 hu
    let p5 := fun hu => cl27 hu p3
    let p6 := fun hu => cl519 hu p1 p4 p5
    let p7 := of_not_ne (fun hu => cl38 p6 hu a0)
    let p8 := of_not_ne (fun hu => cl626 p7 hu a1)
    let p9 := fun hu => cl337 hu p8
    let p10 := of_not_ne (fun hu => cl615 p7 hu p9 a1)
    let p11 := fun hu => cl267 p7 hu
    let p12 := fun hu => cl120 hu p8
    let p13 := fun hu => cl436 hu p11 p12 p9
    let p14 := fun hu => cl302 p2 hu
    let p15 := of_not_ne (fun hu => cl122 p14 p4 hu)
    let p16 := fun hu => cl367 hu p15
    let p17 := of_not_ne (fun hu => cl86 p13 hu p16)
    cl309 p10 p17
  have cl632 : col 29 ≠ 1 → col 17 ≠ 2 → col 6 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl246 a2 hu
    let p1 := fun hu => cl249 a2 hu
    let p2 := of_not_ne (fun hu => cl631 hu a3)
    let p3 := fun hu => cl271 p2 hu
    let p4 := of_not_ne (fun hu => cl122 hu p1 p3)
    let p5 := fun hu => cl302 hu p4
    let p6 := of_not_ne (fun hu => cl614 hu a3)
    let p7 := fun hu => cl420 hu
    let p8 := fun hu => cl553 a1 hu a3
    let p9 := of_not_ne (fun hu => cl162 p7 hu p8)
    let p10 := fun hu => cl279 hu p9
    let p11 := fun hu => cl283 hu a3
    let p12 := of_not_ne (fun hu => cl42 hu p10 p11)
    let p13 := fun hu => cl272 p12 hu
    let p14 := of_not_ne (fun hu => cl513 p6 hu p13 p11)
    let p15 := fun hu => cl177 hu p14
    let p16 := fun hu => cl181 hu a3
    let p17 := of_not_ne (fun hu => cl2 hu p15 p16)
    let p18 := fun hu => cl173 p17 hu
    let p19 := fun hu => cl400 p6 hu
    let p20 := fun hu => cl193 hu a3
    let p21 := fun hu => cl523 hu p18 p19 a0 p20
    let p22 := of_not_ne (fun hu => cl70 p21 hu a1)
    let p23 := fun hu => cl365 hu p4
    let p24 := fun hu => cl394 p6 hu
    let p25 := of_not_ne (fun hu => cl521 p22 p23 p24 hu)
    let p26 := fun hu => cl297 hu p25
    let p27 := of_not_ne (fun hu => cl50 p5 p26 hu)
    let p28 := fun hu => cl301 p27 hu
    let p29 := of_not_ne (fun hu => cl98 hu p0 p28)
    let p30 := fun hu => cl377 p29 hu
    let p31 := fun hu => cl403 p6 hu
    let p32 := of_not_ne (fun hu => cl620 p25 hu p5 p31)
    let p33 := fun hu => cl405 hu p32
    let p34 := fun hu => cl315 p25 hu
    let p35 := of_not_ne (fun hu => cl158 hu p34 p31)
    let p36 := fun hu => cl408 hu p32
    let p37 := fun hu => cl155 hu p32
    let p38 := fun hu => cl129 hu p6
    let p39 := of_not_ne (fun hu => cl510 p35 p36 p33 p37 p28 p38 a0 a1 hu a3)
    let p40 := fun hu => cl355 p39 hu
    cl134 p30 p33 p40
  have cl633 : col 29 = 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl614 hu a1)
    let p1 := fun hu => cl259 hu p0
    let p2 := fun hu => cl381 hu a0
    let p3 := of_not_ne (fun hu => cl631 hu a1)
    let p4 := fun hu => cl268 p3 hu
    let p5 := of_not_ne (fun hu => cl102 hu p2 p4)
    let p6 := fun hu => cl227 hu p5
    let p7 := fun hu => cl384 hu a0
    let p8 := fun hu => cl539 hu p1 p6 p7
    let p9 := fun hu => cl181 hu a1
    let p10 := of_not_ne (fun hu => cl2 p8 hu p9)
    let p11 := fun hu => cl420 hu
    let p12 := fun hu => cl576 hu a1
    let p13 := of_not_ne (fun hu => cl162 p11 hu p12)
    let p14 := fun hu => cl279 hu p13
    let p15 := fun hu => cl283 hu a1
    let p16 := of_not_ne (fun hu => cl42 hu p14 p15)
    let p17 := fun hu => cl272 p16 hu
    let p18 := of_not_ne (fun hu => cl513 p0 hu p17 p15)
    cl177 p10 p18
  have cl634 : col 6 = 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl633 hu a1
    let p1 := of_not_ne (fun hu => cl632 p0 hu a0 a1)
    let p2 := fun hu => cl337 p1 hu
    let p3 := of_not_ne (fun hu => cl118 hu p0 p2)
    let p4 := fun hu => cl380 hu p3
    let p5 := fun hu => cl249 a0 hu
    let p6 := of_not_ne (fun hu => cl631 hu a1)
    let p7 := fun hu => cl271 p6 hu
    let p8 := of_not_ne (fun hu => cl122 hu p5 p7)
    let p9 := fun hu => cl365 hu p8
    let p10 := fun hu => cl334 p1 hu
    let p11 := of_not_ne (fun hu => cl86 p9 hu p10)
    let p12 := fun hu => cl363 p11 hu
    let p13 := fun hu => cl268 p6 hu
    cl102 p4 p12 p13
  have cl635 : col 17 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl633 hu a1
    let p1 := fun hu => cl337 a0 hu
    let p2 := of_not_ne (fun hu => cl118 hu p0 p1)
    let p3 := fun hu => cl380 hu p2
    let p4 := of_not_ne (fun hu => cl631 hu a1)
    let p5 := fun hu => cl268 p4 hu
    let p6 := of_not_ne (fun hu => cl102 p3 hu p5)
    let p7 := fun hu => cl363 hu p6
    let p8 := fun hu => cl334 a0 hu
    let p9 := of_not_ne (fun hu => cl86 hu p7 p8)
    let p10 := fun hu => cl634 hu a1
    let p11 := fun hu => cl628 hu p10 a1
    let p12 := fun hu => cl630 p10 hu a1
    let p13 := of_not_ne (fun hu => cl614 hu a1)
    let p14 := fun hu => cl403 p13 hu
    let p15 := fun hu => cl620 hu p11 p12 p14
    let p16 := fun hu => cl625 hu p15 p8 p12
    let p17 := fun hu => cl271 p4 hu
    let p18 := of_not_ne (fun hu => cl122 hu p16 p17)
    cl365 p9 p18
  have cl636 : col 41 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl614 hu a0)
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl576 hu a0
    let p3 := of_not_ne (fun hu => cl162 p1 hu p2)
    let p4 := fun hu => cl279 hu p3
    let p5 := fun hu => cl283 hu a0
    let p6 := of_not_ne (fun hu => cl42 hu p4 p5)
    let p7 := fun hu => cl272 p6 hu
    let p8 := of_not_ne (fun hu => cl513 p0 hu p7 p5)
    let p9 := fun hu => cl177 hu p8
    let p10 := fun hu => cl181 hu a0
    let p11 := of_not_ne (fun hu => cl2 hu p9 p10)
    let p12 := fun hu => cl173 p11 hu
    let p13 := fun hu => cl400 p0 hu
    let p14 := fun hu => cl633 hu a0
    let p15 := fun hu => cl193 hu a0
    let p16 := fun hu => cl523 hu p12 p13 p14 p15
    let p17 := fun hu => cl635 hu a0
    let p18 := of_not_ne (fun hu => cl70 p16 hu p17)
    let p19 := fun hu => cl394 p0 hu
    let p20 := fun hu => cl634 hu a0
    let p21 := fun hu => cl628 hu p20 a0
    let p22 := fun hu => cl630 p20 hu a0
    let p23 := fun hu => cl403 p0 hu
    let p24 := fun hu => cl620 hu p21 p22 p23
    let p25 := of_not_ne (fun hu => cl521 p18 hu p19 p24)
    let p26 := fun hu => cl365 p25 hu
    let p27 := fun hu => cl88 p25 hu
    let p28 := fun hu => cl625 hu p24 p27 p22
    let p29 := of_not_ne (fun hu => cl631 hu a0)
    let p30 := fun hu => cl271 p29 hu
    cl122 p26 p28 p30
  have cl637 : col 41 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl421 hu
    let p1 := fun hu => cl636 hu
    cl166 p0 a0 p1
  have cl638 : col 0 = 1 → False := fun a0 =>
    let p0 := fun hu => cl180 a0 hu
    cl637 p0
  have cl639 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl192 a0 hu
    cl637 p0
  have cl640 : col 10 = 1 → False := fun a0 =>
    let p0 := fun hu => cl282 a0 hu
    cl637 p0
  have cl641 : col 31 = 2 → col 24 = 2 → col 7 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl640 hu
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl256 hu a0
    let p3 := of_not_ne (fun hu => cl30 a2 hu p2)
    let p4 := fun hu => cl252 p3 hu
    let p5 := fun hu => cl325 hu a1
    let p6 := of_not_ne (fun hu => cl62 hu p4 p5)
    let p7 := fun hu => cl284 hu p6
    let p8 := fun hu => cl417 hu
    let p9 := fun hu => cl320 p6 hu
    let p10 := fun hu => cl349 hu a0
    let p11 := of_not_ne (fun hu => cl74 p9 hu p10)
    let p12 := fun hu => cl345 p11 hu
    let p13 := of_not_ne (fun hu => cl78 p8 p12 hu)
    let p14 := fun hu => cl289 hu p13
    let p15 := of_not_ne (fun hu => cl46 p7 hu p14)
    let p16 := fun hu => cl294 p15 hu
    let p17 := of_not_ne (fun hu => cl162 p1 p16 hu)
    let p18 := fun hu => cl280 hu p17
    let p19 := of_not_ne (fun hu => cl42 hu p0 p18)
    let p20 := fun hu => cl272 p19 hu
    let p21 := of_not_ne (fun hu => cl466 a1 p4 hu p14)
    let p22 := fun hu => cl353 hu p21
    let p23 := fun hu => cl361 hu p17
    let p24 := of_not_ne (fun hu => cl82 p22 hu p23)
    let p25 := fun hu => cl327 hu p24
    let p26 := fun hu => cl331 hu a0
    cl66 p20 p25 p26
  have cl642 : col 6 = 0 → col 31 ≠ 0 → col 39 ≠ 2 → col 38 ≠ 1 → col 24 ≠ 1 → col 14 ≠ 0 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl245 a0 hu
    let p2 := of_not_ne (fun hu => cl98 p1 a4 hu)
    let p3 := fun hu => cl239 a0 hu
    let p4 := fun hu => cl641 hu p2 p3
    let p5 := of_not_ne (fun hu => cl126 a1 hu p4)
    let p6 := fun hu => cl396 p5 hu
    let p7 := fun hu => cl402 p5 hu
    let p8 := of_not_ne (fun hu => cl158 hu p7 a2)
    let p9 := fun hu => cl410 hu p8
    let p10 := of_not_ne (fun hu => cl154 p9 a3 hu)
    let p11 := fun hu => cl409 hu p10
    let p12 := of_not_ne (fun hu => cl142 hu p6 p11)
    let p13 := fun hu => cl356 hu p12
    let p14 := fun hu => cl640 hu
    let p15 := fun hu => cl638 hu
    let p16 := fun hu => cl318 hu p5
    let p17 := of_not_ne (fun hu => cl58 a5 p16 hu)
    let p18 := fun hu => cl226 hu p17
    let p19 := of_not_ne (fun hu => cl18 hu a6 p18)
    let p20 := fun hu => cl221 p19 hu
    let p21 := fun hu => cl258 hu p5
    let p22 := of_not_ne (fun hu => cl34 p20 p21 hu)
    let p23 := fun hu => cl172 hu p22
    let p24 := of_not_ne (fun hu => cl2 hu p15 p23)
    let p25 := fun hu => cl176 p24 hu
    let p26 := fun hu => cl387 hu p5
    let p27 := of_not_ne (fun hu => cl110 p25 p26 hu)
    let p28 := fun hu => cl277 hu p27
    let p29 := of_not_ne (fun hu => cl42 hu p14 p28)
    let p30 := fun hu => cl272 p29 hu
    let p31 := fun hu => cl330 hu p5
    let p32 := of_not_ne (fun hu => cl66 p30 p31 hu)
    let p33 := fun hu => cl328 p32 hu
    let p34 := of_not_ne (fun hu => cl82 p13 hu p33)
    let p35 := fun hu => cl360 p34 hu
    let p36 := of_not_ne (fun hu => cl556 p5 p2 a2 p33 hu)
    let p37 := fun hu => cl295 p36 hu
    cl162 p0 p35 p37
  have cl643 : col 12 ≠ 0 → col 9 = 0 → col 4 ≠ 1 → col 12 ≠ 2 → col 30 ≠ 1 → col 13 ≠ 0 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl420 hu
    let p1 := of_not_ne (fun hu => cl50 a0 hu a3)
    let p2 := fun hu => cl297 p1 hu
    let p3 := of_not_ne (fun hu => cl54 a5 p2 hu)
    let p4 := fun hu => cl313 p3 hu
    let p5 := of_not_ne (fun hu => cl130 hu a6 p4)
    let p6 := fun hu => cl392 hu p5
    let p7 := fun hu => cl316 p3 hu
    let p8 := fun hu => cl306 p1 hu
    let p9 := fun hu => cl300 p1 hu
    let p10 := fun hu => cl260 a1 hu
    let p11 := fun hu => cl642 hu p6 p7 p8 p9 p10 a2
    let p12 := of_not_ne (fun hu => cl519 a1 hu a4 p11)
    let p13 := fun hu => cl370 p12 hu
    let p14 := of_not_ne (fun hu => cl126 p6 hu p13)
    let p15 := fun hu => cl396 p14 hu
    let p16 := fun hu => cl402 p14 hu
    let p17 := of_not_ne (fun hu => cl158 hu p16 p7)
    let p18 := fun hu => cl410 hu p17
    let p19 := of_not_ne (fun hu => cl154 p18 p8 hu)
    let p20 := fun hu => cl409 hu p19
    let p21 := of_not_ne (fun hu => cl142 hu p15 p20)
    let p22 := fun hu => cl356 hu p21
    let p23 := fun hu => cl640 hu
    let p24 := fun hu => cl638 hu
    let p25 := fun hu => cl318 hu p14
    let p26 := of_not_ne (fun hu => cl58 p10 p25 hu)
    let p27 := fun hu => cl226 hu p26
    let p28 := of_not_ne (fun hu => cl18 hu a2 p27)
    let p29 := fun hu => cl221 p28 hu
    let p30 := fun hu => cl258 hu p14
    let p31 := of_not_ne (fun hu => cl34 p29 p30 hu)
    let p32 := fun hu => cl172 hu p31
    let p33 := of_not_ne (fun hu => cl2 hu p24 p32)
    let p34 := fun hu => cl176 p33 hu
    let p35 := fun hu => cl387 hu p14
    let p36 := of_not_ne (fun hu => cl110 p34 p35 hu)
    let p37 := fun hu => cl277 hu p36
    let p38 := of_not_ne (fun hu => cl42 hu p23 p37)
    let p39 := fun hu => cl272 p38 hu
    let p40 := fun hu => cl330 hu p14
    let p41 := of_not_ne (fun hu => cl66 p39 p40 hu)
    let p42 := fun hu => cl328 p41 hu
    let p43 := of_not_ne (fun hu => cl82 p22 hu p42)
    let p44 := fun hu => cl360 p43 hu
    let p45 := fun hu => cl500 hu p18 p15 p42
    let p46 := of_not_ne (fun hu => cl502 p19 a0 p45 hu)
    let p47 := of_not_ne (fun hu => cl556 p14 p46 p7 p42 hu)
    let p48 := fun hu => cl295 p47 hu
    cl162 p0 p44 p48
  have cl644 : col 31 = 1 → col 20 ≠ 2 → col 24 = 2 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl348 hu a0
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl396 a0 hu
    let p3 := fun hu => cl500 hu a3 p2 a1
    let p4 := fun hu => cl379 a2 hu
    let p5 := of_not_ne (fun hu => cl134 hu p3 p4)
    let p6 := fun hu => cl353 hu p5
    let p7 := of_not_ne (fun hu => cl82 p6 hu a1)
    let p8 := fun hu => cl360 p7 hu
    let p9 := of_not_ne (fun hu => cl162 p1 p8 hu)
    let p10 := fun hu => cl295 hu p9
    let p11 := fun hu => cl424 hu p0 p10
    cl444 a2 p11 p3 p10
  have cl645 : col 15 = 0 → col 11 ≠ 2 → col 31 ≠ 1 → col 24 = 2 → col 29 = 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl251 hu a0
    let p2 := fun hu => cl641 hu a3 p1
    let p3 := of_not_ne (fun hu => cl126 hu a2 p2)
    let p4 := fun hu => cl371 hu p3
    let p5 := fun hu => cl417 hu
    let p6 := fun hu => cl284 hu a0
    let p7 := of_not_ne (fun hu => cl46 p6 hu a1)
    let p8 := fun hu => cl288 p7 hu
    let p9 := of_not_ne (fun hu => cl78 p5 p8 hu)
    let p10 := fun hu => cl352 p9 hu
    let p11 := of_not_ne (fun hu => cl94 p4 hu p10)
    let p12 := fun hu => cl375 p11 hu
    let p13 := fun hu => cl197 hu p3
    let p14 := fun hu => cl398 p3 hu
    let p15 := of_not_ne (fun hu => cl484 a4 hu p14 a5)
    let p16 := fun hu => cl195 hu p15
    let p17 := of_not_ne (fun hu => cl10 p13 p16 hu)
    let p18 := fun hu => cl202 p17 hu
    cl138 p0 p12 p18
  have cl646 : col 31 = 0 → col 39 ≠ 2 → col 11 ≠ 2 → col 24 = 2 → col 29 = 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl527 a4 hu a0 a3 a5 a2)
    let p1 := fun hu => cl401 a0 hu
    let p2 := of_not_ne (fun hu => cl158 p1 hu a1)
    cl315 p0 p2
  have cl647 : col 11 ≠ 2 → col 31 ≠ 1 → col 24 = 2 → col 38 ≠ 0 → col 9 = 0 → col 4 ≠ 1 → col 30 ≠ 1 → col 29 = 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl645 hu a0 a1 a2 a7 a8
    let p1 := of_not_ne (fun hu => cl444 a2 p0 hu a0)
    let p2 := fun hu => cl405 p1 hu
    let p3 := of_not_ne (fun hu => cl154 a3 p2 hu)
    let p4 := fun hu => cl412 p3 hu
    let p5 := fun hu => cl646 hu p4 a0 a2 a7 a8
    let p6 := of_not_ne (fun hu => cl126 p5 a1 hu)
    let p7 := fun hu => cl370 hu p6
    let p8 := of_not_ne (fun hu => cl519 a4 p7 a6 hu)
    let p9 := fun hu => cl101 hu a2
    let p10 := fun hu => cl260 a4 hu
    cl642 p8 p5 p4 p2 p9 p10 a5
  have cl648 : col 31 = 2 → col 39 ≠ 2 → col 38 ≠ 1 → col 24 ≠ 1 → col 9 = 0 → col 4 ≠ 1 → col 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl370 hu a0
    let p1 := of_not_ne (fun hu => cl519 a4 p0 a6 hu)
    let p2 := fun hu => cl128 hu a0
    let p3 := fun hu => cl260 a4 hu
    cl642 p1 p2 a1 a2 a3 p3 a5
  have cl649 : col 20 ≠ 2 → col 24 = 2 → col 38 ≠ 0 → col 9 = 0 → col 4 ≠ 1 → col 30 ≠ 1 → col 13 ≠ 0 → col 29 = 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl644 hu a0 a1 a2
    let p1 := fun hu => cl420 hu
    let p2 := of_not_ne (fun hu => cl647 hu p0 a1 a2 a3 a4 a5 a7 a8)
    let p3 := fun hu => cl295 p2 hu
    let p4 := of_not_ne (fun hu => cl162 p1 hu p3)
    let p5 := fun hu => cl360 hu p4
    let p6 := of_not_ne (fun hu => cl82 hu p5 a0)
    let p7 := fun hu => cl353 p6 hu
    let p8 := fun hu => cl379 a1 hu
    let p9 := of_not_ne (fun hu => cl134 p7 hu p8)
    let p10 := fun hu => cl405 p9 hu
    let p11 := of_not_ne (fun hu => cl154 a2 p10 hu)
    let p12 := fun hu => cl412 p11 hu
    let p13 := fun hu => cl101 hu a1
    let p14 := fun hu => cl648 hu p12 p10 p13 a3 a4 a5
    let p15 := of_not_ne (fun hu => cl126 hu p0 p14)
    let p16 := fun hu => cl401 p15 hu
    let p17 := of_not_ne (fun hu => cl158 p16 hu p12)
    let p18 := fun hu => cl315 hu p17
    let p19 := fun hu => cl392 p15 hu
    let p20 := fun hu => cl335 hu a7
    let p21 := of_not_ne (fun hu => cl70 p20 hu a8)
    let p22 := fun hu => cl339 p21 hu
    let p23 := of_not_ne (fun hu => cl130 p19 p22 hu)
    let p24 := fun hu => cl313 hu p23
    cl54 a6 p18 p24
  have cl650 : col 31 = 0 → col 35 ≠ 2 → col 38 ≠ 0 → col 13 ≠ 0 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl401 a0 hu
    let p1 := fun hu => cl392 a0 hu
    let p2 := of_not_ne (fun hu => cl130 p1 a4 hu)
    let p3 := fun hu => cl313 hu p2
    let p4 := of_not_ne (fun hu => cl54 a3 hu p3)
    let p5 := fun hu => cl315 p4 hu
    let p6 := fun hu => cl395 a0 hu
    let p7 := of_not_ne (fun hu => cl142 p6 hu a1)
    let p8 := fun hu => cl408 p7 hu
    let p9 := of_not_ne (fun hu => cl154 a2 p8 hu)
    let p10 := fun hu => cl412 p9 hu
    cl158 p0 p5 p10
  have cl651 : col 31 = 1 → col 16 ≠ 2 → col 14 ≠ 0 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl387 hu a0
    let p1 := fun hu => cl330 hu a0
    let p2 := of_not_ne (fun hu => cl66 hu p1 a1)
    let p3 := fun hu => cl272 hu p2
    let p4 := fun hu => cl640 hu
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl277 p5 hu
    let p7 := of_not_ne (fun hu => cl110 hu p0 p6)
    let p8 := fun hu => cl176 hu p7
    let p9 := fun hu => cl638 hu
    let p10 := fun hu => cl318 hu a0
    let p11 := of_not_ne (fun hu => cl58 a2 p10 hu)
    let p12 := fun hu => cl226 hu p11
    let p13 := of_not_ne (fun hu => cl18 hu a3 p12)
    let p14 := fun hu => cl221 p13 hu
    let p15 := fun hu => cl258 hu a0
    let p16 := of_not_ne (fun hu => cl34 p14 p15 hu)
    let p17 := fun hu => cl172 hu p16
    cl2 p8 p9 p17
  have cl652 : col 24 = 2 → col 38 ≠ 0 → col 9 = 0 → col 4 ≠ 1 → col 30 ≠ 1 → col 13 ≠ 0 → col 29 = 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl649 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p1 := fun hu => cl358 p0 hu
    let p2 := fun hu => cl335 hu a6
    let p3 := of_not_ne (fun hu => cl70 p2 hu a7)
    let p4 := fun hu => cl339 p3 hu
    let p5 := fun hu => cl650 hu p1 a1 a5 p4
    let p6 := fun hu => cl328 hu p0
    let p7 := fun hu => cl260 a2 hu
    let p8 := fun hu => cl651 hu p6 p7 a3
    let p9 := of_not_ne (fun hu => cl126 p5 p8 hu)
    let p10 := fun hu => cl370 hu p9
    let p11 := of_not_ne (fun hu => cl519 a2 p10 a4 hu)
    let p12 := of_not_ne (fun hu => cl641 p9 a0 hu)
    cl239 p11 p12
  have cl653 : col 20 = 2 → col 31 ≠ 0 → col 33 ≠ 1 → col 15 ≠ 1 → col 14 ≠ 0 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl355 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu a2 p0)
    let p2 := fun hu => cl290 hu p1
    let p3 := fun hu => cl420 hu
    let p4 := fun hu => cl361 a0 hu
    let p5 := of_not_ne (fun hu => cl162 p3 hu p4)
    let p6 := fun hu => cl294 hu p5
    let p7 := of_not_ne (fun hu => cl46 p2 p6 hu)
    let p8 := fun hu => cl286 p7 hu
    let p9 := of_not_ne (fun hu => cl62 hu a3 p8)
    let p10 := fun hu => cl320 p9 hu
    let p11 := fun hu => cl417 hu
    let p12 := fun hu => cl289 p7 hu
    let p13 := of_not_ne (fun hu => cl78 p11 hu p12)
    let p14 := fun hu => cl345 hu p13
    let p15 := fun hu => cl328 hu a0
    let p16 := fun hu => cl651 hu p15 a4 a5
    let p17 := of_not_ne (fun hu => cl126 a1 p16 hu)
    let p18 := fun hu => cl349 hu p17
    cl74 p10 p14 p18
  have cl654 : col 11 = 2 → col 18 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl286 a0 hu
    let p1 := of_not_ne (fun hu => cl62 hu a2 p0)
    let p2 := fun hu => cl320 p1 hu
    let p3 := fun hu => cl417 hu
    let p4 := fun hu => cl289 a0 hu
    let p5 := of_not_ne (fun hu => cl78 p3 hu p4)
    let p6 := fun hu => cl345 hu p5
    cl74 p2 p6 a1
  have cl655 : col 20 = 0 → col 35 ≠ 2 → col 33 ≠ 1 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl356 a0 hu
    let p1 := of_not_ne (fun hu => cl142 p0 hu a1)
    let p2 := fun hu => cl408 p1 hu
    let p3 := fun hu => cl353 a0 hu
    let p4 := of_not_ne (fun hu => cl134 p3 a2 hu)
    let p5 := fun hu => cl406 p4 hu
    cl154 a3 p2 p5
  have cl656 : col 31 = 2 → col 20 ≠ 2 → col 33 ≠ 1 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl397 a0 hu
    let p1 := fun hu => cl655 hu p0 a2 a3
    let p2 := of_not_ne (fun hu => cl82 p1 hu a1)
    let p3 := fun hu => cl327 hu p2
    let p4 := fun hu => cl331 hu a0
    let p5 := of_not_ne (fun hu => cl66 hu p3 p4)
    let p6 := fun hu => cl272 hu p5
    let p7 := fun hu => cl640 hu
    let p8 := fun hu => cl420 hu
    let p9 := fun hu => cl360 p2 hu
    let p10 := of_not_ne (fun hu => cl162 p8 p9 hu)
    let p11 := fun hu => cl280 hu p10
    cl42 p6 p7 p11
  have cl657 : col 31 ≠ 0 → col 33 ≠ 1 → col 15 ≠ 1 → col 24 ≠ 2 → col 38 ≠ 0 → col 12 ≠ 1 → col 9 ≠ 1 → col 4 ≠ 1 → col 9 ≠ 2 → col 30 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl38 hu a6 a8)
    let p1 := fun hu => cl260 p0 hu
    let p2 := fun hu => cl653 hu a0 a1 a2 p1 a7
    let p3 := fun hu => cl656 hu p2 a1 a4
    let p4 := of_not_ne (fun hu => cl126 a0 hu p3)
    let p5 := of_not_ne (fun hu => cl565 p4 a3 a5 a6 a9 a8 hu)
    let p6 := fun hu => cl292 p5 hu
    let p7 := of_not_ne (fun hu => cl134 hu a1 p6)
    let p8 := fun hu => cl353 hu p7
    let p9 := fun hu => cl420 hu
    let p10 := fun hu => cl295 p5 hu
    let p11 := of_not_ne (fun hu => cl162 p9 hu p10)
    let p12 := fun hu => cl360 hu p11
    cl82 p8 p12 p2
  have cl658 : col 25 = 1 → col 30 ≠ 1 → col 21 = 0 → col 29 = 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl267 hu a0
    let p1 := fun hu => cl365 a2 hu
    let p2 := of_not_ne (fun hu => cl122 p1 a1 hu)
    let p3 := fun hu => cl271 hu p2
    let p4 := of_not_ne (fun hu => cl38 hu p0 p3)
    let p5 := fun hu => cl228 hu a0
    let p6 := fun hu => cl304 hu p2
    let p7 := fun hu => cl308 hu a2
    let p8 := fun hu => cl332 hu a2
    let p9 := of_not_ne (fun hu => cl70 p8 hu a4)
    let p10 := fun hu => cl339 p9 hu
    let p11 := of_not_ne (fun hu => cl643 hu p4 p5 p6 a1 p7 p10)
    let p12 := fun hu => cl299 p11 hu
    let p13 := fun hu => cl305 p11 hu
    let p14 := fun hu => cl652 hu p13 p4 p5 a1 p7 a3 a4
    let p15 := of_not_ne (fun hu => cl98 p12 hu p14)
    let p16 := fun hu => cl378 p15 hu
    let p17 := fun hu => cl324 hu p15
    let p18 := fun hu => cl51 p11 hu
    let p19 := of_not_ne (fun hu => cl657 hu p16 p17 p14 p13 p18 p0 p5 p3 p1)
    let p20 := fun hu => cl418 hu
    let p21 := fun hu => cl197 hu p19
    let p22 := fun hu => cl398 p19 hu
    let p23 := of_not_ne (fun hu => cl484 a3 hu p22 a4)
    let p24 := fun hu => cl195 hu p23
    let p25 := of_not_ne (fun hu => cl10 p21 p24 hu)
    let p26 := fun hu => cl202 p25 hu
    let p27 := of_not_ne (fun hu => cl138 p20 hu p26)
    let p28 := fun hu => cl375 hu p27
    let p29 := of_not_ne (fun hu => cl650 p19 hu p13 p7 p10)
    let p30 := fun hu => cl409 p29 hu
    let p31 := of_not_ne (fun hu => cl154 p13 hu p30)
    let p32 := of_not_ne (fun hu => cl441 p19 p1 p28 p31 hu)
    let p33 := fun hu => cl292 p32 hu
    let p34 := of_not_ne (fun hu => cl134 hu p16 p33)
    let p35 := fun hu => cl353 hu p34
    let p36 := fun hu => cl420 hu
    let p37 := fun hu => cl295 p32 hu
    let p38 := of_not_ne (fun hu => cl162 p36 hu p37)
    let p39 := fun hu => cl360 hu p38
    let p40 := fun hu => cl358 hu p29
    cl82 p35 p39 p40
  have cl659 : col 31 = 0 → col 11 ≠ 2 → col 38 ≠ 0 → col 21 = 0 → col 29 = 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl365 a3 hu
    let p1 := fun hu => cl418 hu
    let p2 := fun hu => cl197 hu a0
    let p3 := fun hu => cl398 a0 hu
    let p4 := of_not_ne (fun hu => cl484 a4 hu p3 a5)
    let p5 := fun hu => cl195 hu p4
    let p6 := of_not_ne (fun hu => cl10 p2 p5 hu)
    let p7 := fun hu => cl202 p6 hu
    let p8 := of_not_ne (fun hu => cl138 p1 hu p7)
    let p9 := fun hu => cl375 hu p8
    let p10 := fun hu => cl308 hu a3
    let p11 := fun hu => cl332 hu a3
    let p12 := of_not_ne (fun hu => cl70 p11 hu a5)
    let p13 := fun hu => cl339 p12 hu
    let p14 := of_not_ne (fun hu => cl650 a0 hu a2 p10 p13)
    let p15 := fun hu => cl409 p14 hu
    let p16 := of_not_ne (fun hu => cl154 a2 hu p15)
    cl441 a0 p0 p9 p16 a1
  have cl660 : col 11 ≠ 2 → col 31 ≠ 2 → col 38 ≠ 0 → col 24 = 1 → col 6 ≠ 2 → col 21 = 0 → col 29 = 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl659 hu a0 a2 a5 a6 a7
    let p1 := of_not_ne (fun hu => cl126 p0 hu a1)
    let p2 := fun hu => cl348 hu p1
    let p3 := fun hu => cl424 hu p2 a0
    let p4 := fun hu => cl255 hu p1
    cl443 a3 a4 p3 p4
  have cl661 : col 20 ≠ 2 → col 38 ≠ 0 → col 24 = 1 → col 6 ≠ 2 → col 21 = 0 → col 29 = 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl378 a2 hu
    let p1 := fun hu => cl656 hu a0 p0 a1
    let p2 := of_not_ne (fun hu => cl660 hu p1 a1 a2 a3 a4 a5 a6)
    let p3 := fun hu => cl292 p2 hu
    let p4 := of_not_ne (fun hu => cl134 hu p0 p3)
    let p5 := fun hu => cl353 hu p4
    let p6 := fun hu => cl420 hu
    let p7 := fun hu => cl295 p2 hu
    let p8 := of_not_ne (fun hu => cl162 p6 hu p7)
    let p9 := fun hu => cl360 hu p8
    cl82 p5 p9 a0
  have cl662 : col 24 = 1 → col 30 ≠ 1 → col 21 = 0 → col 29 = 0 → col 29 ≠ 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl383 hu a3
    let p1 := fun hu => cl300 hu a0
    let p2 := fun hu => cl365 a2 hu
    let p3 := of_not_ne (fun hu => cl122 p2 a1 hu)
    let p4 := fun hu => cl304 hu p3
    let p5 := of_not_ne (fun hu => cl50 hu p1 p4)
    let p6 := fun hu => cl305 p5 hu
    let p7 := fun hu => cl250 hu p3
    let p8 := of_not_ne (fun hu => cl661 hu p6 a0 p7 a2 a3 a5)
    let p9 := fun hu => cl358 p8 hu
    let p10 := fun hu => cl308 hu a2
    let p11 := fun hu => cl332 hu a2
    let p12 := of_not_ne (fun hu => cl70 p11 hu a5)
    let p13 := fun hu => cl339 p12 hu
    let p14 := fun hu => cl650 hu p9 p6 p10 p13
    let p15 := fun hu => cl378 a0 hu
    let p16 := fun hu => cl355 p8 hu
    let p17 := of_not_ne (fun hu => cl134 hu p15 p16)
    let p18 := fun hu => cl290 hu p17
    let p19 := fun hu => cl420 hu
    let p20 := fun hu => cl361 p8 hu
    let p21 := of_not_ne (fun hu => cl162 p19 hu p20)
    let p22 := fun hu => cl294 hu p21
    let p23 := of_not_ne (fun hu => cl46 p18 p22 hu)
    let p24 := fun hu => cl324 hu a0
    let p25 := of_not_ne (fun hu => cl654 p23 hu p24)
    let p26 := fun hu => cl349 p25 hu
    let p27 := of_not_ne (fun hu => cl126 p14 hu p26)
    let p28 := fun hu => cl387 hu p27
    let p29 := fun hu => cl330 hu p27
    let p30 := fun hu => cl328 hu p8
    let p31 := of_not_ne (fun hu => cl66 hu p29 p30)
    let p32 := fun hu => cl272 hu p31
    let p33 := fun hu => cl640 hu
    let p34 := of_not_ne (fun hu => cl42 p32 p33 hu)
    let p35 := fun hu => cl277 p34 hu
    let p36 := of_not_ne (fun hu => cl110 hu p28 p35)
    let p37 := fun hu => cl176 hu p36
    let p38 := fun hu => cl638 hu
    let p39 := of_not_ne (fun hu => cl2 p37 p38 hu)
    let p40 := fun hu => cl175 p39 hu
    let p41 := of_not_ne (fun hu => cl106 p0 hu p40)
    let p42 := fun hu => cl258 hu p27
    let p43 := fun hu => cl172 p39 hu
    let p44 := of_not_ne (fun hu => cl34 hu p42 p43)
    let p45 := fun hu => cl221 hu p44
    let p46 := fun hu => cl658 hu a1 a2 a3 a5
    cl559 p41 p45 p46 a4
  have cl663 : col 31 = 1 → col 16 ≠ 2 → col 25 ≠ 1 → col 26 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl387 hu a0
    let p1 := fun hu => cl330 hu a0
    let p2 := of_not_ne (fun hu => cl66 hu p1 a1)
    let p3 := fun hu => cl272 hu p2
    let p4 := fun hu => cl640 hu
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl277 p5 hu
    let p7 := of_not_ne (fun hu => cl110 hu p0 p6)
    let p8 := fun hu => cl176 hu p7
    let p9 := fun hu => cl638 hu
    let p10 := of_not_ne (fun hu => cl2 p8 p9 hu)
    let p11 := fun hu => cl175 p10 hu
    let p12 := of_not_ne (fun hu => cl106 a3 hu p11)
    let p13 := fun hu => cl258 hu a0
    let p14 := fun hu => cl172 p10 hu
    let p15 := of_not_ne (fun hu => cl34 hu p13 p14)
    let p16 := fun hu => cl221 hu p15
    cl559 p12 p16 a2 a4
  have cl664 : col 31 = 2 → col 24 = 2 → col 25 ≠ 1 → col 9 ≠ 2 → col 30 ≠ 1 → col 26 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl259 hu a0
    let p1 := fun hu => cl370 hu a0
    let p2 := of_not_ne (fun hu => cl641 a0 a1 hu)
    let p3 := fun hu => cl239 hu p2
    let p4 := fun hu => cl519 hu p1 a4 p3
    let p5 := of_not_ne (fun hu => cl38 p4 hu a3)
    let p6 := fun hu => cl261 p5 hu
    let p7 := fun hu => cl319 hu a0
    let p8 := of_not_ne (fun hu => cl58 hu p6 p7)
    let p9 := fun hu => cl224 hu p8
    let p10 := fun hu => cl559 hu p9 a2 a6
    let p11 := fun hu => cl539 hu p0 p9 p10
    let p12 := fun hu => cl638 hu
    let p13 := of_not_ne (fun hu => cl106 a5 p10 hu)
    let p14 := fun hu => cl175 hu p13
    cl2 p11 p12 p14
  have cl665 : col 31 = 1 → col 24 = 2 → col 38 ≠ 0 → col 25 ≠ 1 → col 26 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl663 a0 hu a3 a4 a5)
    let p1 := of_not_ne (fun hu => cl644 a0 hu a1 a2)
    cl328 p0 p1
  have cl666 : col 24 = 2 → col 38 ≠ 0 → col 30 ≠ 1 → col 21 = 0 → col 29 = 0 → col 29 ≠ 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl658 hu a2 a3 a4 a6
    let p1 := fun hu => cl383 hu a4
    let p2 := fun hu => cl665 hu a0 a1 p0 p1 a5
    let p3 := fun hu => cl362 a3 hu
    let p4 := of_not_ne (fun hu => cl102 p3 p0 hu)
    let p5 := fun hu => cl268 hu p4
    let p6 := fun hu => cl664 hu a0 p0 p5 a2 p1 a5
    let p7 := of_not_ne (fun hu => cl126 hu p2 p6)
    let p8 := fun hu => cl308 hu a3
    let p9 := fun hu => cl332 hu a3
    let p10 := of_not_ne (fun hu => cl70 p9 hu a6)
    let p11 := fun hu => cl339 p10 hu
    let p12 := of_not_ne (fun hu => cl650 p7 hu a1 p8 p11)
    let p13 := fun hu => cl145 hu p12
    let p14 := fun hu => cl358 hu p12
    let p15 := fun hu => cl500 hu a1 p13 p14
    let p16 := fun hu => cl379 a0 hu
    let p17 := of_not_ne (fun hu => cl134 hu p15 p16)
    let p18 := fun hu => cl353 hu p17
    let p19 := fun hu => cl420 hu
    let p20 := of_not_ne (fun hu => cl659 p7 hu a1 a3 a4 a6)
    let p21 := fun hu => cl295 p20 hu
    let p22 := of_not_ne (fun hu => cl162 p19 hu p21)
    let p23 := fun hu => cl360 hu p22
    cl82 p18 p23 p14
  have cl667 : col 31 = 1 → col 33 = 1 → col 38 ≠ 0 → col 25 ≠ 1 → col 26 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl663 a0 hu a3 a4 a5)
    let p1 := fun hu => cl396 a0 hu
    let p2 := of_not_ne (fun hu => cl500 a1 a2 p1 hu)
    cl328 p0 p2
  have cl668 : col 38 ≠ 0 → col 30 ≠ 1 → col 21 = 0 → col 29 = 0 → col 29 ≠ 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl662 hu a1 a2 a3 a4 a5
    let p1 := fun hu => cl666 hu a0 a1 a2 a3 a4 a5
    let p2 := of_not_ne (fun hu => cl98 hu p0 p1)
    let p3 := fun hu => cl299 hu p2
    let p4 := fun hu => cl365 a2 hu
    let p5 := of_not_ne (fun hu => cl122 p4 a1 hu)
    let p6 := fun hu => cl304 hu p5
    let p7 := of_not_ne (fun hu => cl50 p3 hu p6)
    let p8 := fun hu => cl306 p7 hu
    let p9 := of_not_ne (fun hu => cl154 a0 p8 hu)
    let p10 := fun hu => cl409 hu p9
    let p11 := fun hu => cl308 hu a2
    let p12 := fun hu => cl332 hu a2
    let p13 := of_not_ne (fun hu => cl70 p12 hu a5)
    let p14 := fun hu => cl339 p13 hu
    let p15 := fun hu => cl650 hu p10 a0 p11 p14
    let p16 := of_not_ne (fun hu => cl502 p9 p3 hu p1)
    let p17 := fun hu => cl658 hu a1 a2 a3 a5
    let p18 := fun hu => cl383 hu a3
    let p19 := fun hu => cl667 hu p16 a0 p17 p18 a4
    let p20 := of_not_ne (fun hu => cl126 p15 p19 hu)
    let p21 := fun hu => cl259 hu p20
    let p22 := fun hu => cl370 hu p20
    let p23 := fun hu => cl245 hu p2
    let p24 := fun hu => cl519 hu p22 a1 p23
    let p25 := fun hu => cl362 a2 hu
    let p26 := of_not_ne (fun hu => cl102 p25 p17 hu)
    let p27 := fun hu => cl268 hu p26
    let p28 := of_not_ne (fun hu => cl38 p24 hu p27)
    let p29 := fun hu => cl261 p28 hu
    let p30 := fun hu => cl319 hu p20
    let p31 := of_not_ne (fun hu => cl58 hu p29 p30)
    let p32 := fun hu => cl224 hu p31
    let p33 := fun hu => cl559 hu p32 p17 a4
    let p34 := fun hu => cl539 hu p21 p32 p33
    let p35 := fun hu => cl638 hu
    let p36 := of_not_ne (fun hu => cl106 p18 p33 hu)
    let p37 := fun hu => cl175 hu p36
    cl2 p34 p35 p37
  have cl669 : col 30 ≠ 1 → col 21 = 0 → col 29 = 0 → col 29 ≠ 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl332 hu a1
    let p1 := of_not_ne (fun hu => cl70 p0 hu a4)
    let p2 := fun hu => cl339 p1 hu
    let p3 := fun hu => cl308 hu a1
    let p4 := of_not_ne (fun hu => cl668 hu a0 a1 a2 a3 a4)
    let p5 := fun hu => cl305 hu p4
    let p6 := fun hu => cl365 a1 hu
    let p7 := of_not_ne (fun hu => cl122 p6 a0 hu)
    let p8 := fun hu => cl304 hu p7
    let p9 := of_not_ne (fun hu => cl50 p5 hu p8)
    let p10 := fun hu => cl297 p9 hu
    let p11 := of_not_ne (fun hu => cl54 p3 p10 hu)
    let p12 := fun hu => cl313 p11 hu
    let p13 := of_not_ne (fun hu => cl130 hu p2 p12)
    let p14 := fun hu => cl392 hu p13
    let p15 := fun hu => cl410 p4 hu
    let p16 := fun hu => cl316 p11 hu
    let p17 := of_not_ne (fun hu => cl158 p15 hu p16)
    let p18 := fun hu => cl402 hu p17
    let p19 := of_not_ne (fun hu => cl126 p14 p18 hu)
    let p20 := fun hu => cl259 hu p19
    let p21 := fun hu => cl370 hu p19
    let p22 := fun hu => cl662 hu a0 a1 a2 a3 a4
    let p23 := fun hu => cl658 hu a0 a1 a2 a4
    let p24 := fun hu => cl362 a1 hu
    let p25 := of_not_ne (fun hu => cl102 p24 p23 hu)
    let p26 := fun hu => cl268 hu p25
    let p27 := fun hu => cl383 hu a2
    let p28 := fun hu => cl664 p19 hu p23 p26 a0 p27 a3
    let p29 := of_not_ne (fun hu => cl98 hu p22 p28)
    let p30 := fun hu => cl245 hu p29
    let p31 := fun hu => cl519 hu p21 a0 p30
    let p32 := of_not_ne (fun hu => cl38 p31 hu p26)
    let p33 := fun hu => cl261 p32 hu
    let p34 := fun hu => cl319 hu p19
    let p35 := of_not_ne (fun hu => cl58 hu p33 p34)
    let p36 := fun hu => cl224 hu p35
    let p37 := fun hu => cl559 hu p36 p23 a3
    let p38 := fun hu => cl539 hu p20 p36 p37
    let p39 := fun hu => cl638 hu
    let p40 := of_not_ne (fun hu => cl106 p27 p37 hu)
    let p41 := fun hu => cl175 hu p40
    cl2 p38 p39 p41
  have cl670 : col 33 ≠ 1 → col 24 ≠ 2 → col 14 ≠ 0 → col 38 ≠ 0 → col 31 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl656 a4 hu a0 a3)
    let p1 := fun hu => cl355 p0 hu
    let p2 := of_not_ne (fun hu => cl134 hu a0 p1)
    let p3 := fun hu => cl377 hu p2
    let p4 := fun hu => cl128 hu a4
    let p5 := fun hu => cl319 hu a4
    let p6 := of_not_ne (fun hu => cl58 a2 hu p5)
    let p7 := fun hu => cl225 hu p6
    let p8 := of_not_ne (fun hu => cl653 p0 p4 a0 hu a2 p7)
    let p9 := fun hu => cl324 p8 hu
    cl98 p3 p9 a1
  have cl671 : col 24 ≠ 2 → col 14 ≠ 0 → col 31 = 2 → col 12 ≠ 1 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl403 a2 hu
    let p1 := fun hu => cl570 hu a4 a3 p0
    let p2 := of_not_ne (fun hu => cl670 hu a0 a1 p1 a2)
    let p3 := fun hu => cl405 p2 hu
    let p4 := fun hu => cl135 hu p2
    let p5 := of_not_ne (fun hu => cl595 a4 a3 a0 p3 hu p0 p4)
    let p6 := of_not_ne (fun hu => cl620 p5 p3 hu p0)
    let p7 := fun hu => cl378 hu p2
    let p8 := of_not_ne (fun hu => cl98 hu p7 a0)
    cl299 p6 p8
  have cl672 : col 24 = 2 → col 31 = 2 → col 6 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl247 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu a2 p0)
    let p2 := of_not_ne (fun hu => cl641 a1 a0 hu)
    cl239 p1 p2
  have cl674 : col 33 ≠ 1 → col 11 ≠ 2 → col 38 ≠ 0 → col 31 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl656 a3 hu a0 a2)
    let p1 := fun hu => cl355 p0 hu
    let p2 := of_not_ne (fun hu => cl134 hu a0 p1)
    let p3 := fun hu => cl290 hu p2
    let p4 := fun hu => cl420 hu
    let p5 := fun hu => cl361 p0 hu
    let p6 := of_not_ne (fun hu => cl162 p4 hu p5)
    let p7 := fun hu => cl294 hu p6
    cl46 p3 p7 a1
  have cl675 : col 33 = 1 → col 24 ≠ 2 → col 39 ≠ 2 → col 12 ≠ 1 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl405 a0 hu
    let p1 := fun hu => cl135 hu a0
    let p2 := of_not_ne (fun hu => cl595 a4 a3 a1 p0 hu a2 p1)
    let p3 := of_not_ne (fun hu => cl620 p2 p0 hu a2)
    let p4 := fun hu => cl378 hu a0
    let p5 := of_not_ne (fun hu => cl98 hu p4 a1)
    cl299 p3 p5
  have cl676 : col 31 = 2 → col 12 ≠ 1 → col 6 ≠ 1 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl672 hu a0 a2
    let p1 := fun hu => cl403 a0 hu
    let p2 := fun hu => cl675 hu p0 p1 a1 a3
    let p3 := fun hu => cl570 hu a3 a1 p1
    let p4 := of_not_ne (fun hu => cl674 p2 hu p3 a0)
    let p5 := fun hu => cl292 p4 hu
    let p6 := of_not_ne (fun hu => cl134 hu p2 p5)
    let p7 := fun hu => cl377 hu p6
    let p8 := fun hu => cl349 hu a0
    let p9 := of_not_ne (fun hu => cl654 p4 p8 hu)
    let p10 := fun hu => cl324 p9 hu
    cl98 p7 p10 p0
  have cl677 : col 20 = 2 → col 22 ≠ 0 → col 38 ≠ 0 → col 31 ≠ 2 → col 9 ≠ 1 → col 13 ≠ 0 → col 32 ≠ 1 → col 26 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl358 a0 hu
    let p1 := fun hu => cl650 hu p0 a2 a5 a6
    let p2 := of_not_ne (fun hu => cl126 p1 hu a3)
    let p3 := fun hu => cl369 hu p2
    let p4 := of_not_ne (fun hu => cl90 a1 p3 hu)
    let p5 := fun hu => cl265 hu p4
    let p6 := of_not_ne (fun hu => cl38 hu a4 p5)
    let p7 := fun hu => cl328 hu a0
    let p8 := of_not_ne (fun hu => cl663 p2 p7 hu a7 a8)
    let p9 := fun hu => cl228 hu p8
    let p10 := of_not_ne (fun hu => cl651 p2 p7 hu p9)
    cl260 p6 p10
  have cl678 : col 33 = 0 → col 24 ≠ 1 → col 38 ≠ 0 → col 21 = 0 → col 29 = 0 → col 29 ≠ 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl377 hu a0
    let p1 := of_not_ne (fun hu => cl98 p0 a1 hu)
    let p2 := fun hu => cl135 a0 hu
    let p3 := fun hu => cl420 hu
    let p4 := fun hu => cl353 hu a0
    let p5 := of_not_ne (fun hu => cl669 hu a3 a4 a5 a6)
    let p6 := fun hu => cl249 hu p5
    let p7 := fun hu => cl247 hu p1
    let p8 := of_not_ne (fun hu => cl26 hu p6 p7)
    let p9 := fun hu => cl242 p8 hu
    let p10 := fun hu => cl672 p1 hu p6
    let p11 := fun hu => cl270 hu p5
    let p12 := fun hu => cl308 hu a3
    let p13 := fun hu => cl332 hu a3
    let p14 := of_not_ne (fun hu => cl70 p13 hu a6)
    let p15 := fun hu => cl339 p14 hu
    let p16 := fun hu => cl383 hu a4
    let p17 := fun hu => cl677 hu p9 a2 p10 p11 p12 p15 p16 a5
    let p18 := of_not_ne (fun hu => cl82 p4 hu p17)
    let p19 := fun hu => cl360 p18 hu
    let p20 := of_not_ne (fun hu => cl162 p3 p19 hu)
    let p21 := fun hu => cl295 hu p20
    let p22 := of_not_ne (fun hu => cl444 p1 hu p2 p21)
    let p23 := fun hu => cl644 hu p17 p1 a2
    cl645 p22 p21 p23 p1 a4 a6
  have cl680 : col 24 = 2 → col 31 = 1 → col 38 ≠ 0 → col 31 ≠ 2 → col 9 ≠ 1 → col 6 ≠ 1 → col 13 ≠ 0 → col 32 ≠ 1 → col 26 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl247 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu a5 p0)
    let p2 := of_not_ne (fun hu => cl644 a1 hu a0 a2)
    let p3 := of_not_ne (fun hu => cl677 p2 hu a2 a3 a4 a6 a7 a8 a9)
    cl242 p1 p3
  have cl681 : col 33 = 1 → col 38 ≠ 0 → col 12 ≠ 1 → col 9 ≠ 1 → col 6 ≠ 1 → col 13 ≠ 0 → col 32 ≠ 1 → col 26 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl405 a0 hu
    let p1 := of_not_ne (fun hu => cl154 a1 p0 hu)
    let p2 := fun hu => cl409 hu p1
    let p3 := fun hu => cl650 hu p2 a1 a5 a6
    let p4 := fun hu => cl412 p1 hu
    let p5 := of_not_ne (fun hu => cl675 a0 hu p4 a2 a5)
    let p6 := fun hu => cl676 hu a2 a4 a5
    let p7 := fun hu => cl680 p5 hu a1 p6 a3 a4 a5 a6 a7 a8
    cl126 p3 p7 p6
  have cl682 : col 33 = 2 → col 31 = 1 → col 38 ≠ 0 → col 31 ≠ 2 → col 26 ≠ 0 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl330 hu a1
    let p1 := fun hu => cl387 hu a1
    let p2 := fun hu => cl255 hu a1
    let p3 := fun hu => cl348 hu a1
    let p4 := fun hu => cl292 hu a0
    let p5 := fun hu => cl424 hu p3 p4
    let p6 := fun hu => cl372 hu a1
    let p7 := fun hu => cl406 a0 hu
    let p8 := of_not_ne (fun hu => cl154 a2 hu p7)
    let p9 := of_not_ne (fun hu => cl448 p2 p5 a5 a4 p6 a6 p8 a3 p4 hu)
    let p10 := fun hu => cl178 p9 hu
    let p11 := of_not_ne (fun hu => cl110 hu p1 p10)
    let p12 := fun hu => cl275 hu p11
    let p13 := fun hu => cl640 hu
    let p14 := of_not_ne (fun hu => cl42 p12 p13 hu)
    let p15 := fun hu => cl274 p14 hu
    let p16 := of_not_ne (fun hu => cl66 hu p0 p15)
    let p17 := fun hu => cl326 p16 hu
    let p18 := fun hu => cl420 hu
    let p19 := fun hu => cl280 p14 hu
    let p20 := of_not_ne (fun hu => cl162 p18 hu p19)
    let p21 := fun hu => cl360 hu p20
    let p22 := fun hu => cl355 hu a0
    cl82 p17 p21 p22
  have cl683 : col 40 = 2 → col 38 = 1 → col 31 = 1 → col 31 ≠ 2 → col 26 ≠ 0 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl640 hu
    let p1 := fun hu => cl280 hu a0
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl275 p2 hu
    let p4 := fun hu => cl387 hu a2
    let p5 := fun hu => cl255 hu a2
    let p6 := fun hu => cl348 hu a2
    let p7 := fun hu => cl295 hu a0
    let p8 := fun hu => cl424 hu p6 p7
    let p9 := fun hu => cl372 hu a2
    let p10 := of_not_ne (fun hu => cl448 p5 p8 a5 a4 p9 a6 a1 a3 p7 hu)
    let p11 := fun hu => cl178 p10 hu
    cl110 p3 p4 p11
  have cl684 : col 40 = 1 → col 15 ≠ 1 → col 20 ≠ 0 → col 11 ≠ 0 → col 7 ≠ 1 → col 38 ≠ 0 → col 31 ≠ 2 → col 9 ≠ 1 → col 6 ≠ 1 → col 13 ≠ 0 → col 32 ≠ 1 → col 26 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => cl360 hu a0
    let p1 := of_not_ne (fun hu => cl82 a2 p0 hu)
    let p2 := of_not_ne (fun hu => cl677 p1 hu a5 a6 a7 a9 a10 a11 a12)
    let p3 := fun hu => cl242 hu p2
    let p4 := of_not_ne (fun hu => cl26 p3 a8 hu)
    let p5 := fun hu => cl294 hu a0
    let p6 := of_not_ne (fun hu => cl46 a3 p5 hu)
    let p7 := fun hu => cl286 p6 hu
    let p8 := of_not_ne (fun hu => cl62 hu a1 p7)
    let p9 := fun hu => cl251 hu p8
    let p10 := of_not_ne (fun hu => cl30 p9 a4 hu)
    cl241 p4 p10
  have cl685 : col 31 = 1 → col 38 ≠ 0 → col 21 = 0 → col 29 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl118 hu a4 a3)
    let p1 := of_not_ne (fun hu => cl669 hu a2 p0 a3 a5)
    let p2 := fun hu => cl270 hu p1
    let p3 := fun hu => cl365 a2 hu
    let p4 := fun hu => cl129 a0 hu
    let p5 := fun hu => cl249 hu p1
    let p6 := fun hu => cl308 hu a2
    let p7 := fun hu => cl393 a0 hu
    let p8 := fun hu => cl383 hu p0
    let p9 := fun hu => cl680 hu a0 a1 p4 p2 p5 p6 p7 p8 a3
    let p10 := fun hu => cl303 hu p1
    let p11 := fun hu => cl348 hu a0
    let p12 := fun hu => cl420 hu
    let p13 := fun hu => cl681 hu a1 p10 p2 p5 p6 p7 p8 a3
    let p14 := fun hu => cl682 hu a0 a1 p4 p8 a4 a5
    let p15 := of_not_ne (fun hu => cl134 hu p13 p14)
    let p16 := of_not_ne (fun hu => cl678 p15 hu a1 a2 p0 a3 a5)
    let p17 := fun hu => cl324 hu p16
    let p18 := fun hu => cl353 hu p15
    let p19 := fun hu => cl290 hu p15
    let p20 := fun hu => cl255 hu a0
    let p21 := fun hu => cl684 hu p17 p18 p19 p20 a1 p4 p2 p5 p6 p7 p8 a3
    let p22 := of_not_ne (fun hu => cl162 p12 p21 hu)
    let p23 := fun hu => cl295 hu p22
    let p24 := fun hu => cl424 hu p11 p23
    let p25 := fun hu => cl369 hu a0
    let p26 := of_not_ne (fun hu => cl469 hu p2 p3 p9 p10 p24 p25 p20)
    let p27 := fun hu => cl362 a2 hu
    let p28 := fun hu => cl318 hu a0
    let p29 := of_not_ne (fun hu => cl456 p26 p27 hu p28)
    let p30 := fun hu => cl258 hu a0
    let p31 := fun hu => cl640 hu
    let p32 := fun hu => cl280 hu p22
    let p33 := of_not_ne (fun hu => cl42 hu p31 p32)
    let p34 := fun hu => cl275 p33 hu
    let p35 := fun hu => cl387 hu a0
    let p36 := of_not_ne (fun hu => cl110 p34 p35 hu)
    let p37 := fun hu => cl178 hu p36
    cl426 p29 p8 p30 p37
  have cl686 : col 38 ≠ 0 → col 21 = 0 → col 29 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl118 hu a3 a2)
    let p1 := of_not_ne (fun hu => cl669 hu a1 p0 a2 a4)
    let p2 := fun hu => cl303 hu p1
    let p3 := fun hu => cl270 hu p1
    let p4 := fun hu => cl249 hu p1
    let p5 := fun hu => cl308 hu a1
    let p6 := fun hu => cl332 hu a1
    let p7 := of_not_ne (fun hu => cl70 p6 hu a4)
    let p8 := fun hu => cl339 p7 hu
    let p9 := fun hu => cl383 hu p0
    let p10 := fun hu => cl681 hu a0 p2 p3 p4 p5 p8 p9 a2
    let p11 := fun hu => cl685 hu a0 a1 a2 a3 a4
    let p12 := fun hu => cl676 hu p2 p4 p5
    let p13 := of_not_ne (fun hu => cl126 hu p11 p12)
    let p14 := of_not_ne (fun hu => cl659 p13 hu a0 a1 p0 a4)
    let p15 := fun hu => cl292 p14 hu
    let p16 := of_not_ne (fun hu => cl134 hu p10 p15)
    let p17 := fun hu => cl353 hu p16
    let p18 := fun hu => cl420 hu
    let p19 := fun hu => cl295 p14 hu
    let p20 := of_not_ne (fun hu => cl162 p18 hu p19)
    let p21 := fun hu => cl360 hu p20
    let p22 := fun hu => cl368 hu p13
    let p23 := fun hu => cl677 hu p22 a0 p12 p3 p5 p8 p9 a2
    cl82 p17 p21 p23
  have cl687 : col 31 = 0 → col 24 ≠ 2 → col 12 = 2 → col 33 ≠ 0 → col 12 ≠ 0 → col 30 ≠ 0 → col 29 = 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl516 a6 a0 a4 a1 a7 hu)
    let p1 := fun hu => cl292 p0 hu
    let p2 := of_not_ne (fun hu => cl134 a3 hu p1)
    let p3 := fun hu => cl378 hu p2
    let p4 := fun hu => cl417 hu
    let p5 := fun hu => cl289 p0 hu
    let p6 := of_not_ne (fun hu => cl78 p4 hu p5)
    let p7 := fun hu => cl345 hu p6
    cl584 a2 p3 p7 a5 a0
  have cl688 : col 33 = 1 → col 20 ≠ 2 → col 27 ≠ 1 → col 22 ≠ 1 → col 16 ≠ 1 → col 14 ≠ 1 → col 8 ≠ 1 → col 24 ≠ 2 → col 12 ≠ 1 → col 26 ≠ 0 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl640 hu
    let p1 := fun hu => cl354 hu a0
    let p2 := of_not_ne (fun hu => cl82 hu p1 a1)
    let p3 := fun hu => cl326 hu p2
    let p4 := of_not_ne (fun hu => cl66 p3 a4 hu)
    let p5 := fun hu => cl274 hu p4
    let p6 := of_not_ne (fun hu => cl42 hu p0 p5)
    let p7 := fun hu => cl378 hu a0
    let p8 := of_not_ne (fun hu => cl98 hu p7 a7)
    let p9 := of_not_ne (fun hu => cl429 p8 a9 a10 a3 a5 a6 a11 a8 hu)
    let p10 := fun hu => cl178 p9 hu
    let p11 := of_not_ne (fun hu => cl110 hu a2 p10)
    cl275 p6 p11
  have cl689 : col 21 = 0 → col 29 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl118 hu a2 a1)
    let p1 := of_not_ne (fun hu => cl669 hu a0 p0 a1 a3)
    let p2 := fun hu => cl249 hu p1
    let p3 := fun hu => cl125 p1 hu
    let p4 := of_not_ne (fun hu => cl686 hu a0 a1 a2 a3)
    let p5 := fun hu => cl305 hu p4
    let p6 := fun hu => cl481 hu p2 p3 p5
    let p7 := fun hu => cl303 hu p1
    let p8 := of_not_ne (fun hu => cl50 p5 p7 hu)
    let p9 := fun hu => cl404 hu p4
    let p10 := fun hu => cl365 a0 hu
    let p11 := fun hu => cl687 hu p6 p8 p9 p5 p10 p0 a3
    let p12 := fun hu => cl308 hu a0
    let p13 := fun hu => cl676 hu p7 p2 p12
    let p14 := of_not_ne (fun hu => cl126 p11 hu p13)
    let p15 := fun hu => cl330 hu p14
    let p16 := fun hu => cl387 hu p14
    let p17 := fun hu => cl270 hu p1
    let p18 := fun hu => cl348 hu p14
    let p19 := fun hu => cl407 hu p4
    let p20 := fun hu => cl396 p14 hu
    let p21 := of_not_ne (fun hu => cl142 p19 p20 hu)
    let p22 := fun hu => cl358 hu p21
    let p23 := fun hu => cl369 hu p14
    let p24 := fun hu => cl318 hu p14
    let p25 := fun hu => cl258 hu p14
    let p26 := fun hu => cl383 hu p0
    let p27 := fun hu => cl688 hu p22 p16 p23 p15 p24 p25 p6 p7 p26 a2 a3
    let p28 := of_not_ne (fun hu => cl134 p9 p27 hu)
    let p29 := fun hu => cl292 hu p28
    let p30 := fun hu => cl424 hu p18 p29
    let p31 := fun hu => cl255 hu p14
    let p32 := of_not_ne (fun hu => cl469 hu p17 p10 p6 p7 p30 p23 p31)
    let p33 := fun hu => cl362 a0 hu
    let p34 := of_not_ne (fun hu => cl456 p32 p33 hu p24)
    let p35 := of_not_ne (fun hu => cl426 p34 p26 p25 hu)
    let p36 := fun hu => cl178 p35 hu
    let p37 := of_not_ne (fun hu => cl110 hu p16 p36)
    let p38 := fun hu => cl275 hu p37
    let p39 := fun hu => cl640 hu
    let p40 := of_not_ne (fun hu => cl42 p38 p39 hu)
    let p41 := fun hu => cl274 p40 hu
    let p42 := of_not_ne (fun hu => cl66 hu p15 p41)
    let p43 := fun hu => cl326 p42 hu
    let p44 := fun hu => cl420 hu
    let p45 := fun hu => cl280 p40 hu
    let p46 := of_not_ne (fun hu => cl162 p44 hu p45)
    let p47 := fun hu => cl360 hu p46
    cl82 p43 p47 p22
  have cl690 : col 0 ≠ 2 → col 33 = 2 → col 12 ≠ 1 → col 31 = 1 → col 29 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl689 hu a4 a5 a6
    let p1 := of_not_ne (fun hu => cl118 hu a5 a4)
    let p2 := fun hu => cl335 hu p1
    let p3 := of_not_ne (fun hu => cl70 p2 hu a6)
    let p4 := fun hu => cl333 p3 hu
    let p5 := of_not_ne (fun hu => cl86 p0 p4 hu)
    let p6 := fun hu => cl380 hu p1
    let p7 := fun hu => cl379 hu a1
    let p8 := fun hu => cl348 hu a3
    let p9 := fun hu => cl292 hu a1
    let p10 := fun hu => cl424 hu p8 p9
    let p11 := fun hu => cl369 hu a3
    let p12 := fun hu => cl255 hu a3
    let p13 := fun hu => cl383 hu p1
    let p14 := fun hu => cl258 hu a3
    let p15 := fun hu => cl426 hu p13 p14 a0
    let p16 := fun hu => cl318 hu a3
    let p17 := fun hu => cl456 hu p6 p15 p16
    let p18 := fun hu => cl496 hu p7 a2 p10 p11 p12 p17
    let p19 := of_not_ne (fun hu => cl38 p18 hu p17)
    let p20 := fun hu => cl267 p19 hu
    let p21 := of_not_ne (fun hu => cl102 p6 p20 hu)
    cl364 p5 p21
  have cl691 : col 33 = 2 → col 12 ≠ 1 → col 31 = 1 → col 29 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl330 hu a2
    let p1 := fun hu => cl387 hu a2
    let p2 := of_not_ne (fun hu => cl690 hu a0 a1 a2 a3 a4 a5)
    let p3 := fun hu => cl178 p2 hu
    let p4 := of_not_ne (fun hu => cl110 hu p1 p3)
    let p5 := fun hu => cl275 hu p4
    let p6 := fun hu => cl640 hu
    let p7 := of_not_ne (fun hu => cl42 p5 p6 hu)
    let p8 := fun hu => cl274 p7 hu
    let p9 := of_not_ne (fun hu => cl66 hu p0 p8)
    let p10 := fun hu => cl326 p9 hu
    let p11 := fun hu => cl420 hu
    let p12 := fun hu => cl280 p7 hu
    let p13 := of_not_ne (fun hu => cl162 p11 hu p12)
    let p14 := fun hu => cl360 hu p13
    let p15 := fun hu => cl355 hu a0
    cl82 p10 p14 p15
  have cl692 : col 38 ≠ 0 → col 33 = 1 → col 12 ≠ 1 → col 6 ≠ 1 → col 9 ≠ 1 → col 32 ≠ 1 → col 26 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl681 a1 a0 a2 a4 a3 hu a5 a6 a7)
    let p1 := fun hu => cl296 hu p0
    let p2 := fun hu => cl405 a1 hu
    let p3 := of_not_ne (fun hu => cl154 a0 p2 hu)
    let p4 := fun hu => cl307 hu p3
    cl50 p1 a2 p4
  have cl693 : col 33 = 1 → col 12 ≠ 1 → col 31 = 1 → col 6 ≠ 1 → col 29 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl387 hu a2
    let p1 := fun hu => cl369 hu a2
    let p2 := fun hu => cl330 hu a2
    let p3 := fun hu => cl318 hu a2
    let p4 := fun hu => cl258 hu a2
    let p5 := fun hu => cl689 hu a4 a5 a6
    let p6 := of_not_ne (fun hu => cl118 hu a5 a4)
    let p7 := fun hu => cl335 hu p6
    let p8 := of_not_ne (fun hu => cl70 p7 hu a6)
    let p9 := fun hu => cl333 p8 hu
    let p10 := of_not_ne (fun hu => cl86 p5 p9 hu)
    let p11 := fun hu => cl367 p10 hu
    let p12 := fun hu => cl380 hu p6
    let p13 := fun hu => cl364 p10 hu
    let p14 := of_not_ne (fun hu => cl102 p12 hu p13)
    let p15 := fun hu => cl267 hu p14
    let p16 := fun hu => cl393 a2 hu
    let p17 := fun hu => cl383 hu p6
    let p18 := of_not_ne (fun hu => cl692 hu a0 a1 a3 p15 p16 p17 a4)
    let p19 := fun hu => cl305 hu p18
    let p20 := fun hu => cl481 hu a3 p11 p19
    let p21 := of_not_ne (fun hu => cl688 a0 hu p0 p1 p2 p3 p4 p20 a1 p17 a5 a6)
    let p22 := fun hu => cl407 hu p18
    let p23 := fun hu => cl396 a2 hu
    let p24 := of_not_ne (fun hu => cl142 p22 p23 hu)
    cl358 p21 p24
  have cl694 : col 12 ≠ 0 → col 12 ≠ 1 → col 31 = 1 → col 6 ≠ 1 → col 29 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl693 hu a1 a2 a3 a4 a5 a6
    let p1 := fun hu => cl691 hu a1 a2 a4 a5 a6
    let p2 := of_not_ne (fun hu => cl134 hu p0 p1)
    let p3 := fun hu => cl377 hu p2
    let p4 := of_not_ne (fun hu => cl50 a0 a1 hu)
    let p5 := fun hu => cl301 p4 hu
    let p6 := of_not_ne (fun hu => cl98 p3 hu p5)
    let p7 := fun hu => cl324 hu p6
    let p8 := fun hu => cl290 hu p2
    let p9 := fun hu => cl420 hu
    let p10 := fun hu => cl404 p2 hu
    let p11 := fun hu => cl307 p4 hu
    let p12 := of_not_ne (fun hu => cl154 p10 hu p11)
    let p13 := fun hu => cl129 a2 hu
    let p14 := of_not_ne (fun hu => cl118 hu a5 a4)
    let p15 := fun hu => cl383 hu p14
    let p16 := fun hu => cl683 hu p12 a2 p13 p15 a5 a6
    let p17 := of_not_ne (fun hu => cl162 p9 hu p16)
    let p18 := fun hu => cl294 hu p17
    let p19 := of_not_ne (fun hu => cl46 p8 p18 hu)
    let p20 := fun hu => cl286 p19 hu
    let p21 := of_not_ne (fun hu => cl62 hu p7 p20)
    let p22 := fun hu => cl251 hu p21
    let p23 := fun hu => cl255 hu a2
    let p24 := of_not_ne (fun hu => cl30 p22 p23 hu)
    let p25 := fun hu => cl241 hu p24
    let p26 := of_not_ne (fun hu => cl26 hu a3 p25)
    let p27 := fun hu => cl369 hu a2
    let p28 := fun hu => cl353 hu p2
    let p29 := fun hu => cl360 hu p17
    let p30 := of_not_ne (fun hu => cl82 p28 p29 hu)
    let p31 := fun hu => cl328 hu p30
    let p32 := fun hu => cl380 hu p14
    let p33 := fun hu => cl689 hu a4 a5 a6
    let p34 := fun hu => cl335 hu p14
    let p35 := of_not_ne (fun hu => cl70 p34 hu a6)
    let p36 := fun hu => cl333 p35 hu
    let p37 := of_not_ne (fun hu => cl86 p33 p36 hu)
    let p38 := fun hu => cl364 p37 hu
    let p39 := of_not_ne (fun hu => cl102 p32 hu p38)
    let p40 := fun hu => cl228 hu p39
    let p41 := of_not_ne (fun hu => cl651 a2 p31 hu p40)
    let p42 := fun hu => cl260 hu p41
    let p43 := fun hu => cl267 hu p39
    let p44 := of_not_ne (fun hu => cl38 p42 p43 hu)
    let p45 := fun hu => cl265 p44 hu
    let p46 := of_not_ne (fun hu => cl90 hu p27 p45)
    cl242 p26 p46
  have cl695 : col 12 ≠ 1 → col 31 = 1 → col 6 ≠ 1 → col 29 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl127 hu a1
    let p1 := fun hu => cl693 hu a0 a1 a2 a3 a4 a5
    let p2 := of_not_ne (fun hu => cl694 hu a0 a1 a2 a3 a4 a5)
    let p3 := fun hu => cl299 p2 hu
    let p4 := fun hu => cl305 p2 hu
    let p5 := fun hu => cl129 a1 hu
    let p6 := of_not_ne (fun hu => cl118 hu a4 a3)
    let p7 := fun hu => cl380 hu p6
    let p8 := fun hu => cl689 hu a3 a4 a5
    let p9 := fun hu => cl335 hu p6
    let p10 := of_not_ne (fun hu => cl70 p9 hu a5)
    let p11 := fun hu => cl333 p10 hu
    let p12 := of_not_ne (fun hu => cl86 p8 p11 hu)
    let p13 := fun hu => cl364 p12 hu
    let p14 := of_not_ne (fun hu => cl102 p7 hu p13)
    let p15 := fun hu => cl267 hu p14
    let p16 := fun hu => cl296 p2 hu
    let p17 := fun hu => cl393 a1 hu
    let p18 := fun hu => cl383 hu p6
    let p19 := fun hu => cl680 hu a1 p4 p5 p15 a2 p16 p17 p18 a3
    let p20 := of_not_ne (fun hu => cl98 p3 hu p19)
    let p21 := fun hu => cl324 hu p20
    let p22 := fun hu => cl228 hu p14
    let p23 := fun hu => cl302 p2 hu
    let p24 := of_not_ne (fun hu => cl657 p0 p1 p21 p19 p4 a0 p15 p22 hu p23)
    let p25 := fun hu => cl318 hu a1
    let p26 := of_not_ne (fun hu => cl456 p24 p7 hu p25)
    let p27 := fun hu => cl258 hu a1
    let p28 := of_not_ne (fun hu => cl426 p26 p18 p27 hu)
    let p29 := fun hu => cl640 hu
    let p30 := fun hu => cl420 hu
    let p31 := fun hu => cl691 hu a0 a1 a3 a4 a5
    let p32 := of_not_ne (fun hu => cl134 hu p1 p31)
    let p33 := fun hu => cl353 hu p32
    let p34 := fun hu => cl290 hu p32
    let p35 := fun hu => cl255 hu a1
    let p36 := fun hu => cl684 hu p21 p33 p34 p35 p4 p5 p15 a2 p16 p17 p18 a3
    let p37 := of_not_ne (fun hu => cl162 p30 p36 hu)
    let p38 := fun hu => cl280 hu p37
    let p39 := of_not_ne (fun hu => cl42 hu p29 p38)
    let p40 := fun hu => cl275 p39 hu
    let p41 := fun hu => cl387 hu a1
    let p42 := of_not_ne (fun hu => cl110 p40 p41 hu)
    cl178 p28 p42
  have cl696 : col 31 = 1 → col 6 ≠ 1 → col 29 ≠ 2 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl330 hu a0
    let p1 := fun hu => cl387 hu a0
    let p2 := of_not_ne (fun hu => cl695 hu a0 a1 a2 a3 a4)
    let p3 := fun hu => cl303 p2 hu
    let p4 := fun hu => cl689 hu a2 a3 a4
    let p5 := of_not_ne (fun hu => cl118 hu a3 a2)
    let p6 := fun hu => cl335 hu p5
    let p7 := of_not_ne (fun hu => cl70 p6 hu a4)
    let p8 := fun hu => cl333 p7 hu
    let p9 := of_not_ne (fun hu => cl86 p4 p8 hu)
    let p10 := fun hu => cl367 p9 hu
    let p11 := of_not_ne (fun hu => cl122 hu p3 p10)
    let p12 := fun hu => cl269 hu p11
    let p13 := fun hu => cl380 hu p5
    let p14 := fun hu => cl364 p9 hu
    let p15 := of_not_ne (fun hu => cl102 p13 hu p14)
    let p16 := fun hu => cl267 hu p15
    let p17 := of_not_ne (fun hu => cl38 p12 p16 hu)
    let p18 := fun hu => cl318 hu a0
    let p19 := of_not_ne (fun hu => cl456 p17 p13 hu p18)
    let p20 := fun hu => cl383 hu p5
    let p21 := fun hu => cl258 hu a0
    let p22 := of_not_ne (fun hu => cl426 p19 p20 p21 hu)
    let p23 := fun hu => cl178 p22 hu
    let p24 := of_not_ne (fun hu => cl110 hu p1 p23)
    let p25 := fun hu => cl275 hu p24
    let p26 := fun hu => cl640 hu
    let p27 := of_not_ne (fun hu => cl42 p25 p26 hu)
    let p28 := fun hu => cl274 p27 hu
    let p29 := of_not_ne (fun hu => cl66 hu p0 p28)
    let p30 := fun hu => cl326 p29 hu
    let p31 := fun hu => cl420 hu
    let p32 := fun hu => cl280 p27 hu
    let p33 := of_not_ne (fun hu => cl162 p31 hu p32)
    let p34 := fun hu => cl360 hu p33
    let p35 := fun hu => cl306 p2 hu
    let p36 := fun hu => cl297 p2 hu
    let p37 := fun hu => cl310 hu p9
    let p38 := of_not_ne (fun hu => cl54 hu p36 p37)
    let p39 := fun hu => cl314 p38 hu
    let p40 := fun hu => cl402 a0 hu
    let p41 := of_not_ne (fun hu => cl158 p39 p40 hu)
    let p42 := fun hu => cl412 hu p41
    let p43 := of_not_ne (fun hu => cl154 hu p35 p42)
    let p44 := fun hu => cl407 hu p43
    let p45 := fun hu => cl396 a0 hu
    let p46 := of_not_ne (fun hu => cl142 p44 p45 hu)
    let p47 := fun hu => cl358 hu p46
    cl82 p30 p34 p47
  have cl697 : col 29 ≠ 1 → col 17 ≠ 2 → col 31 ≠ 1 → col 6 ≠ 1 → col 29 ≠ 2 → col 12 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl118 hu a0 a4)
    let p1 := fun hu => cl335 hu p0
    let p2 := of_not_ne (fun hu => cl70 p1 hu a1)
    let p3 := fun hu => cl303 a5 hu
    let p4 := fun hu => cl669 p3 hu p0 a4 a1
    let p5 := fun hu => cl297 a5 hu
    let p6 := of_not_ne (fun hu => cl521 p2 p4 hu p5)
    let p7 := fun hu => cl394 hu p6
    let p8 := of_not_ne (fun hu => cl126 hu a2 p7)
    let p9 := fun hu => cl51 hu a5
    let p10 := fun hu => cl333 p2 hu
    let p11 := of_not_ne (fun hu => cl86 p4 p10 hu)
    let p12 := fun hu => cl367 p11 hu
    let p13 := fun hu => cl481 hu a3 p12 p9
    let p14 := of_not_ne (fun hu => cl516 p0 p8 p9 p13 a1 hu)
    let p15 := fun hu => cl300 a5 hu
    let p16 := of_not_ne (fun hu => cl98 hu p15 p13)
    let p17 := fun hu => cl323 hu p16
    let p18 := of_not_ne (fun hu => cl472 p8 a3 p13 p17 hu)
    let p19 := fun hu => cl77 p18 hu
    let p20 := fun hu => cl321 hu p18
    cl654 p14 p19 p20
  have cl698 : col 9 = 2 → col 4 ≠ 2 → col 0 ≠ 2 → col 29 = 1 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl638 hu
    let p1 := of_not_ne (fun hu => cl2 hu p0 a2)
    let p2 := fun hu => cl542 hu a0 a3 a2
    let p3 := of_not_ne (fun hu => cl126 p2 a4 hu)
    let p4 := fun hu => cl259 hu p3
    let p5 := fun hu => cl381 hu a3
    let p6 := of_not_ne (fun hu => cl434 a0 p5 a1 hu)
    let p7 := fun hu => cl224 hu p6
    let p8 := fun hu => cl384 hu a3
    cl539 p1 p4 p7 p8
  have cl699 : col 17 ≠ 2 → col 31 ≠ 1 → col 9 ≠ 1 → col 33 ≠ 0 → col 6 ≠ 1 → col 26 ≠ 0 → col 29 ≠ 2 → col 12 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl417 hu
    let p1 := of_not_ne (fun hu => cl697 hu a0 a1 a4 a6 a7)
    let p2 := fun hu => cl384 hu p1
    let p3 := of_not_ne (fun hu => cl106 a5 p2 hu)
    let p4 := fun hu => cl232 hu p3
    let p5 := fun hu => cl175 hu p3
    let p6 := fun hu => cl698 hu p4 p5 p1 a1
    let p7 := of_not_ne (fun hu => cl38 hu a2 p6)
    let p8 := fun hu => cl263 p7 hu
    let p9 := fun hu => cl303 a7 hu
    let p10 := of_not_ne (fun hu => cl547 hu a4 p8 p9 p6)
    let p11 := fun hu => cl245 p10 hu
    let p12 := fun hu => cl300 a7 hu
    let p13 := of_not_ne (fun hu => cl98 p11 p12 hu)
    let p14 := fun hu => cl239 p10 hu
    let p15 := fun hu => cl641 hu p13 p14
    let p16 := of_not_ne (fun hu => cl126 hu a1 p15)
    let p17 := fun hu => cl347 hu p16
    let p18 := fun hu => cl602 hu p13 a3 p17
    let p19 := of_not_ne (fun hu => cl78 p0 hu p18)
    let p20 := fun hu => cl639 hu
    let p21 := fun hu => cl187 hu p3
    let p22 := of_not_ne (fun hu => cl6 hu p20 p21)
    let p23 := fun hu => cl182 p22 hu
    let p24 := fun hu => cl234 hu p1
    let p25 := of_not_ne (fun hu => cl22 p23 p24 hu)
    let p26 := fun hu => cl238 p25 hu
    let p27 := of_not_ne (fun hu => cl452 p1 a0 hu p26 p15 p21)
    cl351 p19 p27
  have cl700 : col 19 = 2 → col 24 = 2 → col 31 = 0 → col 38 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl347 hu a2
    let p2 := of_not_ne (fun hu => cl602 a0 a1 hu p1)
    let p3 := fun hu => cl290 hu p2
    let p4 := fun hu => cl289 hu a0
    let p5 := of_not_ne (fun hu => cl46 p3 hu p4)
    let p6 := fun hu => cl294 p5 hu
    let p7 := fun hu => cl395 a2 hu
    let p8 := of_not_ne (fun hu => cl526 p2 a3 p7 hu)
    let p9 := fun hu => cl361 p8 hu
    cl162 p0 p6 p9
  have cl704 : col 1 = 2 → col 5 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl184 a0 hu
    let p1 := of_not_ne (fun hu => cl22 hu a1 p0)
    let p2 := fun hu => cl194 hu p1
    let p3 := fun hu => cl418 hu
    let p4 := fun hu => cl190 a0 hu
    let p5 := of_not_ne (fun hu => cl138 p3 hu p4)
    let p6 := fun hu => cl201 hu p5
    cl10 p2 p6 a2
  have cl705 : col 29 = 1 → col 9 ≠ 0 → col 31 = 2 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl638 hu
    let p1 := fun hu => cl639 hu
    let p2 := fun hu => cl234 hu a0
    let p3 := fun hu => cl199 hu a2
    let p4 := fun hu => cl704 hu p2 p3
    let p5 := of_not_ne (fun hu => cl6 hu p1 p4)
    let p6 := fun hu => cl185 p5 hu
    let p7 := fun hu => cl384 hu a0
    let p8 := of_not_ne (fun hu => cl106 p6 p7 hu)
    let p9 := fun hu => cl175 hu p8
    let p10 := of_not_ne (fun hu => cl2 hu p0 p9)
    let p11 := fun hu => cl259 hu a2
    let p12 := of_not_ne (fun hu => cl539 p10 p11 hu p7)
    let p13 := fun hu => cl232 hu p8
    let p14 := fun hu => cl698 hu p13 p9 a0 a3
    let p15 := of_not_ne (fun hu => cl38 a1 hu p14)
    let p16 := fun hu => cl261 p15 hu
    let p17 := fun hu => cl319 hu a2
    let p18 := of_not_ne (fun hu => cl58 hu p16 p17)
    cl224 p12 p18
  have cl706 : col 1 ≠ 2 → col 17 ≠ 1 → col 21 ≠ 0 → col 29 ≠ 1 → col 9 ≠ 0 → col 31 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl259 hu a5
    let p1 := fun hu => cl639 hu
    let p2 := of_not_ne (fun hu => cl6 hu p1 a0)
    let p3 := fun hu => cl185 p2 hu
    let p4 := fun hu => cl400 a5 hu
    let p5 := fun hu => cl523 hu p3 p4 a3 a0
    let p6 := of_not_ne (fun hu => cl70 p5 a1 hu)
    let p7 := fun hu => cl337 p6 hu
    let p8 := of_not_ne (fun hu => cl118 hu a3 p7)
    let p9 := fun hu => cl380 hu p8
    let p10 := fun hu => cl334 p6 hu
    let p11 := of_not_ne (fun hu => cl86 a2 hu p10)
    let p12 := fun hu => cl363 p11 hu
    let p13 := of_not_ne (fun hu => cl102 p9 p12 hu)
    let p14 := fun hu => cl268 hu p13
    let p15 := of_not_ne (fun hu => cl38 a4 hu p14)
    let p16 := fun hu => cl261 p15 hu
    let p17 := fun hu => cl319 hu a5
    let p18 := of_not_ne (fun hu => cl58 hu p16 p17)
    let p19 := fun hu => cl224 hu p18
    let p20 := fun hu => cl559 hu p19 p12 p7
    let p21 := fun hu => cl539 hu p0 p19 p20
    let p22 := fun hu => cl638 hu
    let p23 := of_not_ne (fun hu => cl106 p3 p20 hu)
    let p24 := fun hu => cl175 hu p23
    cl2 p21 p22 p24
  have cl707 : col 21 ≠ 0 → col 29 ≠ 1 → col 9 ≠ 0 → col 31 = 2 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl394 a3 hu
    let p1 := fun hu => cl521 hu a0 p0 a4
    let p2 := of_not_ne (fun hu => cl706 hu p1 a0 a1 a2 a3)
    let p3 := fun hu => cl199 hu a3
    let p4 := of_not_ne (fun hu => cl704 p2 hu p3)
    let p5 := fun hu => cl237 p4 hu
    let p6 := fun hu => cl400 a3 hu
    let p7 := of_not_ne (fun hu => cl146 hu p5 p6)
    let p8 := fun hu => cl341 hu p7
    let p9 := of_not_ne (fun hu => cl70 p8 p1 hu)
    let p10 := fun hu => cl337 p9 hu
    let p11 := of_not_ne (fun hu => cl118 hu a1 p10)
    let p12 := fun hu => cl383 hu p11
    let p13 := fun hu => cl187 p2 hu
    let p14 := of_not_ne (fun hu => cl106 p12 hu p13)
    let p15 := fun hu => cl334 p9 hu
    let p16 := of_not_ne (fun hu => cl86 a0 hu p15)
    let p17 := fun hu => cl363 p16 hu
    let p18 := of_not_ne (fun hu => cl559 p14 hu p17 p10)
    let p19 := fun hu => cl224 p18 hu
    let p20 := fun hu => cl380 hu p11
    let p21 := of_not_ne (fun hu => cl102 p20 p17 hu)
    let p22 := fun hu => cl268 hu p21
    let p23 := of_not_ne (fun hu => cl38 a2 hu p22)
    let p24 := fun hu => cl261 p23 hu
    let p25 := fun hu => cl319 hu a3
    cl58 p19 p24 p25
  have cl708 : col 9 ≠ 0 → col 31 = 2 → col 31 ≠ 1 → col 12 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl259 hu a1
    let p1 := fun hu => cl705 hu a0 a1 a2
    let p2 := fun hu => cl297 a3 hu
    let p3 := of_not_ne (fun hu => cl707 hu p1 a0 a1 p2)
    let p4 := fun hu => cl365 p3 hu
    let p5 := fun hu => cl303 a3 hu
    let p6 := of_not_ne (fun hu => cl122 p4 p5 hu)
    let p7 := fun hu => cl271 hu p6
    let p8 := of_not_ne (fun hu => cl38 a0 hu p7)
    let p9 := fun hu => cl261 p8 hu
    let p10 := fun hu => cl319 hu a1
    let p11 := of_not_ne (fun hu => cl58 hu p9 p10)
    let p12 := fun hu => cl224 hu p11
    let p13 := fun hu => cl267 p8 hu
    let p14 := fun hu => cl362 p3 hu
    let p15 := of_not_ne (fun hu => cl102 p14 p13 hu)
    let p16 := fun hu => cl382 p15 hu
    let p17 := fun hu => cl559 hu p12 p13 p16
    let p18 := fun hu => cl539 hu p0 p12 p17
    let p19 := fun hu => cl638 hu
    let p20 := of_not_ne (fun hu => cl2 p18 p19 hu)
    let p21 := of_not_ne (fun hu => cl118 hu p1 p16)
    let p22 := fun hu => cl383 hu p21
    let p23 := of_not_ne (fun hu => cl106 p22 p17 hu)
    cl175 p20 p23
  have cl709 : col 31 = 2 → col 31 ≠ 1 → col 12 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl708 hu a0 a1 a2)
    let p1 := fun hu => cl370 hu a0
    let p2 := fun hu => cl303 a2 hu
    let p3 := of_not_ne (fun hu => cl519 p0 p1 p2 hu)
    let p4 := fun hu => cl128 hu a0
    let p5 := fun hu => cl403 a0 hu
    let p6 := fun hu => cl306 a2 hu
    let p7 := fun hu => cl300 a2 hu
    let p8 := fun hu => cl260 p0 hu
    let p9 := of_not_ne (fun hu => cl642 p3 p4 p5 p6 p7 p8 hu)
    let p10 := fun hu => cl319 hu a0
    let p11 := of_not_ne (fun hu => cl58 p8 hu p10)
    cl225 p9 p11
  have cl710 : col 19 = 2 → col 9 ≠ 2 → col 31 = 0 → col 12 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl300 a3 hu
    let p1 := fun hu => cl306 a3 hu
    let p2 := fun hu => cl700 a0 hu a2 p1
    let p3 := of_not_ne (fun hu => cl98 hu p0 p2)
    let p4 := fun hu => cl245 hu p3
    let p5 := fun hu => cl347 hu a2
    let p6 := fun hu => cl346 hu a0
    let p7 := of_not_ne (fun hu => cl74 p5 hu p6)
    let p8 := fun hu => cl321 hu p7
    let p9 := fun hu => cl254 hu a2
    let p10 := fun hu => cl433 hu p8 p9 p2
    let p11 := fun hu => cl368 hu a2
    let p12 := fun hu => cl303 a3 hu
    cl547 p4 p10 p11 p12 a1
  have cl711 : col 1 ≠ 2 → col 9 = 0 → col 31 = 0 → col 12 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl371 hu a2
    let p1 := fun hu => cl417 hu
    let p2 := fun hu => cl40 a1 hu
    let p3 := fun hu => cl710 hu p2 a2 a3
    let p4 := of_not_ne (fun hu => cl78 p1 hu p3)
    let p5 := fun hu => cl351 p4 hu
    let p6 := of_not_ne (fun hu => cl94 p0 p5 hu)
    let p7 := fun hu => cl418 hu
    let p8 := fun hu => cl269 a1 hu
    let p9 := fun hu => cl604 a3 p8 hu p2 a2 a0
    let p10 := fun hu => cl197 hu a2
    let p11 := fun hu => cl465 hu p9 p10 a0
    let p12 := of_not_ne (fun hu => cl138 p7 p11 hu)
    cl376 p6 p12
  have cl712 : col 29 = 2 → col 9 = 0 → col 4 ≠ 1 → col 12 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl266 a1 hu
    let p1 := fun hu => cl382 hu a0
    let p2 := of_not_ne (fun hu => cl102 p0 hu p1)
    let p3 := fun hu => cl363 hu p2
    let p4 := fun hu => cl269 a1 hu
    let p5 := fun hu => cl303 a3 hu
    let p6 := of_not_ne (fun hu => cl122 p4 p5 hu)
    let p7 := fun hu => cl367 hu p6
    let p8 := of_not_ne (fun hu => cl86 hu p3 p7)
    let p9 := fun hu => cl332 hu p8
    let p10 := fun hu => cl337 hu a0
    let p11 := of_not_ne (fun hu => cl70 p9 hu p10)
    let p12 := fun hu => cl51 hu a3
    let p13 := fun hu => cl53 a3 hu
    let p14 := fun hu => cl308 hu p8
    let p15 := of_not_ne (fun hu => cl643 p12 a1 a2 p13 p5 p14 hu)
    cl339 p11 p15
  have cl713 : col 29 ≠ 1 → col 29 ≠ 2 → col 5 ≠ 2 → col 21 ≠ 2 → col 36 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl118 hu a0 a1)
    let p1 := fun hu => cl335 hu p0
    let p2 := fun hu => cl233 hu p0
    let p3 := of_not_ne (fun hu => cl22 p2 hu a2)
    let p4 := fun hu => cl237 p3 hu
    let p5 := of_not_ne (fun hu => cl146 a4 p4 hu)
    let p6 := fun hu => cl343 hu p5
    let p7 := of_not_ne (fun hu => cl70 p1 hu p6)
    let p8 := fun hu => cl689 hu a1 a0 p6
    let p9 := of_not_ne (fun hu => cl86 p8 hu a3)
    cl333 p7 p9
  have cl714 : col 9 = 0 → col 4 ≠ 1 → col 31 = 0 → col 12 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl712 hu a0 a1 a3
    let p1 := of_not_ne (fun hu => cl711 hu a0 a2 a3)
    let p2 := fun hu => cl184 p1 hu
    let p3 := fun hu => cl269 a0 hu
    let p4 := fun hu => cl303 a3 hu
    let p5 := of_not_ne (fun hu => cl122 p3 p4 hu)
    let p6 := fun hu => cl367 hu p5
    let p7 := fun hu => cl398 a2 hu
    let p8 := of_not_ne (fun hu => cl713 hu p0 p2 p6 p7)
    let p9 := fun hu => cl384 hu p8
    let p10 := fun hu => cl187 p1 hu
    let p11 := of_not_ne (fun hu => cl106 hu p9 p10)
    let p12 := fun hu => cl230 hu p11
    let p13 := fun hu => cl266 a0 hu
    let p14 := fun hu => cl381 hu p8
    let p15 := of_not_ne (fun hu => cl102 p13 p14 hu)
    let p16 := fun hu => cl229 hu p15
    cl18 p12 a1 p16
  have cl715 : col 9 = 2 → col 31 ≠ 1 → col 12 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl303 a2 hu
    let p1 := fun hu => cl271 a0 hu
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl365 hu p2
    let p4 := fun hu => cl639 hu
    let p5 := fun hu => cl418 hu
    let p6 := fun hu => cl709 hu a1 a2
    let p7 := of_not_ne (fun hu => cl126 hu a1 p6)
    let p8 := fun hu => cl371 hu p7
    let p9 := fun hu => cl417 hu
    let p10 := fun hu => cl368 hu p7
    let p11 := fun hu => cl265 a0 hu
    let p12 := of_not_ne (fun hu => cl90 p10 hu p11)
    let p13 := fun hu => cl243 hu p12
    let p14 := fun hu => cl51 hu a2
    let p15 := fun hu => cl529 a0 p14 p10 hu
    let p16 := fun hu => cl300 a2 hu
    let p17 := of_not_ne (fun hu => cl98 hu p16 p15)
    let p18 := fun hu => cl323 hu p17
    let p19 := of_not_ne (fun hu => cl472 p7 p13 p15 p18 hu)
    let p20 := fun hu => cl345 p19 hu
    let p21 := of_not_ne (fun hu => cl78 p9 p20 hu)
    let p22 := fun hu => cl352 p21 hu
    let p23 := of_not_ne (fun hu => cl94 p8 hu p22)
    let p24 := fun hu => cl375 p23 hu
    let p25 := of_not_ne (fun hu => cl138 p5 p24 hu)
    let p26 := fun hu => cl190 hu p25
    let p27 := of_not_ne (fun hu => cl6 hu p4 p26)
    let p28 := fun hu => cl185 p27 hu
    let p29 := fun hu => cl317 hu p7
    let p30 := fun hu => cl182 p27 hu
    let p31 := fun hu => cl197 hu p7
    let p32 := fun hu => cl202 hu p25
    let p33 := of_not_ne (fun hu => cl10 p31 hu p32)
    let p34 := fun hu => cl195 p33 hu
    let p35 := of_not_ne (fun hu => cl22 p30 p34 hu)
    let p36 := fun hu => cl235 p35 hu
    let p37 := of_not_ne (fun hu => cl467 a0 p28 hu p29 p36)
    let p38 := fun hu => cl363 hu p37
    let p39 := fun hu => cl41 hu a0
    let p40 := fun hu => cl377 p17 hu
    let p41 := of_not_ne (fun hu => cl699 hu a1 p39 p40 p13 p28 p36 a2)
    let p42 := fun hu => cl334 p41 hu
    cl86 p3 p38 p42
  have cl716 : col 0 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl2 a0 hu a1)
    let p1 := fun hu => cl180 p0 hu
    cl637 p1
  have cl717 : col 1 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl6 a0 hu a1)
    let p1 := fun hu => cl192 p0 hu
    cl637 p1
  have cl718 : col 10 ≠ 0 → col 10 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl42 a0 hu a1)
    let p1 := fun hu => cl282 p0 hu
    cl637 p1
  have cl719 : col 19 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl78 hu a0 a1)
    cl417 p0
  have cl720 : col 34 ≠ 1 → col 34 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl138 hu a0 a1)
    cl418 p0
  have cl721 : col 40 ≠ 1 → col 40 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl162 hu a0 a1)
    cl420 p0
  have cl722 : col 29 ≠ 2 → col 29 ≠ 1 → col 25 ≠ 1 → col 5 ≠ 2 → col 36 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl713 a1 a0 a3 hu a4)
    let p1 := of_not_ne (fun hu => cl118 hu a1 a0)
    let p2 := fun hu => cl380 hu p1
    let p3 := of_not_ne (fun hu => cl102 p2 a2 hu)
    cl364 p0 p3
  have cl723 : col 29 = 2 → col 25 ≠ 1 → col 9 ≠ 2 → col 14 ≠ 0 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl382 hu a0
    let p1 := of_not_ne (fun hu => cl102 hu a1 p0)
    let p2 := of_not_ne (fun hu => cl517 p1 a2 hu a3)
    let p3 := fun hu => cl231 p2 hu
    let p4 := fun hu => cl385 hu a0
    let p5 := of_not_ne (fun hu => cl106 hu p3 p4)
    let p6 := fun hu => cl173 hu p5
    let p7 := fun hu => cl222 p2 hu
    let p8 := of_not_ne (fun hu => cl34 a4 p7 hu)
    let p9 := fun hu => cl172 hu p8
    cl716 p6 p9
  have cl724 : col 9 = 1 → col 34 = 1 → col 9 ≠ 2 → col 36 ≠ 0 → col 14 ≠ 0 → col 8 ≠ 0 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl267 a0 hu
    let p1 := fun hu => cl723 hu p0 a2 a4 a5
    let p2 := fun hu => cl201 hu a1
    let p3 := of_not_ne (fun hu => cl10 a6 p2 hu)
    let p4 := fun hu => cl196 p3 hu
    let p5 := of_not_ne (fun hu => cl722 p1 hu p0 p4 a3)
    let p6 := fun hu => cl384 hu p5
    let p7 := fun hu => cl234 hu p5
    let p8 := of_not_ne (fun hu => cl465 a1 p7 a6 hu)
    let p9 := fun hu => cl187 p8 hu
    let p10 := of_not_ne (fun hu => cl106 hu p6 p9)
    let p11 := fun hu => cl230 hu p10
    let p12 := fun hu => cl261 a0 hu
    let p13 := of_not_ne (fun hu => cl58 a4 p12 hu)
    let p14 := fun hu => cl226 hu p13
    let p15 := of_not_ne (fun hu => cl18 p11 hu p14)
    let p16 := fun hu => cl222 p15 hu
    let p17 := fun hu => cl173 hu p10
    let p18 := of_not_ne (fun hu => cl716 p17 hu)
    let p19 := fun hu => cl172 p18 hu
    cl34 a5 p16 p19
  have cl725 : col 31 ≠ 1 → col 12 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl709 hu a0 a1
    let p1 := of_not_ne (fun hu => cl126 hu a0 p0)
    let p2 := fun hu => cl371 hu p1
    let p3 := fun hu => cl715 hu a0 a1
    let p4 := fun hu => cl710 hu p3 p1 a1
    let p5 := of_not_ne (fun hu => cl719 hu p4)
    let p6 := fun hu => cl351 p5 hu
    let p7 := of_not_ne (fun hu => cl94 p2 p6 hu)
    let p8 := fun hu => cl376 p7 hu
    let p9 := of_not_ne (fun hu => cl720 hu p8)
    let p10 := fun hu => cl398 p1 hu
    let p11 := fun hu => cl317 hu p1
    let p12 := fun hu => cl257 hu p1
    let p13 := fun hu => cl197 hu p1
    let p14 := fun hu => cl724 hu p9 p3 p10 p11 p12 p13
    let p15 := of_not_ne (fun hu => cl38 hu p14 p3)
    let p16 := of_not_ne (fun hu => cl714 p15 hu p1 a1)
    let p17 := fun hu => cl231 p16 hu
    let p18 := of_not_ne (fun hu => cl711 hu p15 p1 a1)
    let p19 := fun hu => cl187 p18 hu
    let p20 := of_not_ne (fun hu => cl106 hu p17 p19)
    let p21 := fun hu => cl173 hu p20
    let p22 := fun hu => cl222 p16 hu
    let p23 := of_not_ne (fun hu => cl34 p12 p22 hu)
    let p24 := fun hu => cl172 hu p23
    cl716 p21 p24
  have cl726 : col 26 = 0 → col 9 = 0 → col 17 ≠ 2 → col 12 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl297 a3 hu
    let p1 := fun hu => cl230 hu a0
    let p2 := fun hu => cl260 a1 hu
    let p3 := of_not_ne (fun hu => cl725 hu a3)
    let p4 := fun hu => cl318 hu p3
    let p5 := of_not_ne (fun hu => cl58 p2 p4 hu)
    let p6 := fun hu => cl226 hu p5
    let p7 := of_not_ne (fun hu => cl18 p1 hu p6)
    let p8 := fun hu => cl228 p7 hu
    let p9 := fun hu => cl383 a0 hu
    let p10 := fun hu => cl436 hu p8 p9 a2
    let p11 := fun hu => cl269 a1 hu
    let p12 := fun hu => cl303 a3 hu
    let p13 := of_not_ne (fun hu => cl122 p11 p12 hu)
    let p14 := fun hu => cl367 hu p13
    let p15 := of_not_ne (fun hu => cl86 p10 hu p14)
    let p16 := fun hu => cl333 hu p15
    let p17 := of_not_ne (fun hu => cl70 hu p16 a2)
    let p18 := fun hu => cl338 p17 hu
    let p19 := fun hu => cl393 p3 hu
    let p20 := of_not_ne (fun hu => cl130 p18 p19 hu)
    let p21 := fun hu => cl313 hu p20
    let p22 := of_not_ne (fun hu => cl54 hu p0 p21)
    let p23 := fun hu => cl314 p22 hu
    let p24 := fun hu => cl402 p3 hu
    let p25 := fun hu => cl396 p3 hu
    let p26 := fun hu => cl330 hu p3
    let p27 := fun hu => cl387 hu p3
    let p28 := fun hu => cl173 hu a0
    let p29 := of_not_ne (fun hu => cl716 p28 hu)
    let p30 := fun hu => cl178 p29 hu
    let p31 := of_not_ne (fun hu => cl110 hu p27 p30)
    let p32 := fun hu => cl275 hu p31
    let p33 := of_not_ne (fun hu => cl718 p32 hu)
    let p34 := fun hu => cl274 p33 hu
    let p35 := of_not_ne (fun hu => cl66 hu p26 p34)
    let p36 := fun hu => cl326 p35 hu
    let p37 := fun hu => cl280 p33 hu
    let p38 := of_not_ne (fun hu => cl721 hu p37)
    let p39 := fun hu => cl360 hu p38
    let p40 := of_not_ne (fun hu => cl82 p36 p39 hu)
    let p41 := fun hu => cl358 p40 hu
    let p42 := of_not_ne (fun hu => cl142 hu p25 p41)
    let p43 := fun hu => cl407 p42 hu
    let p44 := fun hu => cl306 a3 hu
    let p45 := of_not_ne (fun hu => cl154 p43 p44 hu)
    let p46 := fun hu => cl412 p45 hu
    cl158 p23 p24 p46
  have cl727 : col 4 = 1 → col 26 ≠ 0 → col 25 ≠ 0 → col 36 ≠ 0 → col 31 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl372 hu a4
    let p1 := fun hu => cl198 hu a4
    let p2 := fun hu => cl399 a4 hu
    let p3 := of_not_ne (fun hu => cl146 a3 p2 hu)
    let p4 := fun hu => cl343 hu p3
    let p5 := fun hu => cl129 a4 hu
    let p6 := fun hu => cl231 a0 hu
    let p7 := of_not_ne (fun hu => cl106 a1 p6 hu)
    let p8 := fun hu => cl187 hu p7
    let p9 := fun hu => cl493 hu p0 p1 p4 p5 p8
    let p10 := fun hu => cl228 a0 hu
    let p11 := of_not_ne (fun hu => cl102 a2 p10 hu)
    let p12 := fun hu => cl382 p11 hu
    let p13 := fun hu => cl238 hu p3
    let p14 := fun hu => cl364 hu p11
    cl713 p9 p12 p13 p14 a3
  have cl728 : col 9 = 0 → col 36 ≠ 0 → col 12 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl725 hu a2)
    let p1 := fun hu => cl399 p0 hu
    let p2 := of_not_ne (fun hu => cl146 a1 p1 hu)
    let p3 := fun hu => cl343 hu p2
    let p4 := fun hu => cl726 hu a0 p3 a2
    let p5 := fun hu => cl266 a0 hu
    let p6 := fun hu => cl727 hu p4 p5 a1 p0
    let p7 := fun hu => cl712 hu a0 p6 a2
    let p8 := fun hu => cl238 hu p2
    let p9 := fun hu => cl269 a0 hu
    let p10 := fun hu => cl303 a2 hu
    let p11 := of_not_ne (fun hu => cl122 p9 p10 hu)
    let p12 := fun hu => cl367 hu p11
    let p13 := of_not_ne (fun hu => cl713 hu p7 p8 p12 a1)
    let p14 := fun hu => cl372 hu p0
    let p15 := fun hu => cl198 hu p0
    let p16 := fun hu => cl129 p0 hu
    let p17 := of_not_ne (fun hu => cl493 p13 p14 p15 p3 p16 hu)
    let p18 := fun hu => cl384 hu p13
    let p19 := of_not_ne (fun hu => cl106 p4 p18 hu)
    cl187 p17 p19
  have cl729 : col 32 ≠ 2 → col 21 ≠ 0 → col 17 ≠ 2 → col 12 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl297 a3 hu
    let p1 := fun hu => cl521 hu a1 a0 p0
    let p2 := of_not_ne (fun hu => cl70 hu p1 a2)
    let p3 := fun hu => cl338 p2 hu
    let p4 := of_not_ne (fun hu => cl725 hu a3)
    let p5 := fun hu => cl393 p4 hu
    cl130 p3 p5 a0
  have cl730 : col 10 = 2 → col 20 ≠ 2 → col 16 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl274 a0 hu
    let p1 := of_not_ne (fun hu => cl66 hu a2 p0)
    let p2 := fun hu => cl326 p1 hu
    let p3 := fun hu => cl280 a0 hu
    let p4 := of_not_ne (fun hu => cl721 hu p3)
    let p5 := fun hu => cl360 hu p4
    cl82 p2 p5 a1
  have cl731 : col 26 ≠ 0 → col 29 ≠ 0 → col 0 ≠ 2 → col 4 ≠ 0 → col 9 ≠ 0 → col 17 ≠ 2 → col 31 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl318 hu a6
    let p1 := fun hu => cl258 hu a6
    let p2 := fun hu => cl425 hu a4 a0 p0 p1 a2
    let p3 := of_not_ne (fun hu => cl118 a1 hu p2)
    let p4 := fun hu => cl372 hu a6
    let p5 := fun hu => cl198 hu a6
    let p6 := fun hu => cl129 a6 hu
    let p7 := of_not_ne (fun hu => cl493 p3 p4 p5 a5 p6 hu)
    let p8 := fun hu => cl426 hu a0 p1 a2
    let p9 := of_not_ne (fun hu => cl18 a3 hu p8)
    let p10 := fun hu => cl231 p9 hu
    let p11 := of_not_ne (fun hu => cl106 a0 p10 hu)
    cl187 p7 p11
  have cl732 : col 36 ≠ 0 → col 9 ≠ 1 → col 12 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl306 a2 hu
    let p1 := fun hu => cl297 a2 hu
    let p2 := fun hu => cl303 a2 hu
    let p3 := fun hu => cl728 hu a0 a2
    let p4 := of_not_ne (fun hu => cl38 p3 a1 hu)
    let p5 := fun hu => cl271 p4 hu
    let p6 := of_not_ne (fun hu => cl122 hu p2 p5)
    let p7 := fun hu => cl365 hu p6
    let p8 := of_not_ne (fun hu => cl725 hu a2)
    let p9 := fun hu => cl399 p8 hu
    let p10 := of_not_ne (fun hu => cl146 a0 p9 hu)
    let p11 := fun hu => cl343 hu p10
    let p12 := of_not_ne (fun hu => cl729 hu p7 p11 a2)
    let p13 := fun hu => cl313 hu p12
    let p14 := of_not_ne (fun hu => cl54 hu p1 p13)
    let p15 := fun hu => cl314 p14 hu
    let p16 := fun hu => cl402 p8 hu
    let p17 := of_not_ne (fun hu => cl158 p15 p16 hu)
    let p18 := fun hu => cl412 hu p17
    let p19 := of_not_ne (fun hu => cl154 hu p0 p18)
    let p20 := fun hu => cl407 hu p19
    let p21 := fun hu => cl396 p8 hu
    let p22 := of_not_ne (fun hu => cl142 p20 p21 hu)
    let p23 := fun hu => cl358 hu p22
    let p24 := fun hu => cl330 hu p8
    let p25 := fun hu => cl730 hu p23 p24
    let p26 := of_not_ne (fun hu => cl718 hu p25)
    let p27 := fun hu => cl275 p26 hu
    let p28 := fun hu => cl387 hu p8
    let p29 := of_not_ne (fun hu => cl110 p27 p28 hu)
    let p30 := fun hu => cl178 hu p29
    let p31 := of_not_ne (fun hu => cl716 hu p30)
    let p32 := fun hu => cl268 p4 hu
    let p33 := fun hu => cl318 hu p8
    let p34 := fun hu => cl262 p4 hu
    let p35 := of_not_ne (fun hu => cl58 hu p33 p34)
    let p36 := fun hu => cl224 hu p35
    let p37 := fun hu => cl258 hu p8
    let p38 := fun hu => cl509 hu p32 p36 p37 p30
    let p39 := of_not_ne (fun hu => cl731 hu p38 p30 p36 p3 p11 p8)
    cl173 p31 p39
  have cl733 : col 26 = 0 → col 17 ≠ 2 → col 9 ≠ 1 → col 12 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl725 hu a3)
    let p1 := fun hu => cl396 p0 hu
    let p2 := fun hu => cl387 hu p0
    let p3 := fun hu => cl173 hu a0
    let p4 := of_not_ne (fun hu => cl716 p3 hu)
    let p5 := fun hu => cl178 p4 hu
    let p6 := of_not_ne (fun hu => cl110 hu p2 p5)
    let p7 := fun hu => cl275 hu p6
    let p8 := of_not_ne (fun hu => cl718 p7 hu)
    let p9 := fun hu => cl330 hu p0
    let p10 := of_not_ne (fun hu => cl730 p8 hu p9)
    let p11 := fun hu => cl358 p10 hu
    let p12 := of_not_ne (fun hu => cl142 hu p1 p11)
    let p13 := fun hu => cl407 p12 hu
    let p14 := fun hu => cl306 a3 hu
    let p15 := of_not_ne (fun hu => cl154 p13 p14 hu)
    let p16 := fun hu => cl297 a3 hu
    let p17 := fun hu => cl303 a3 hu
    let p18 := fun hu => cl726 a0 hu a1 a3
    let p19 := of_not_ne (fun hu => cl38 p18 a2 hu)
    let p20 := fun hu => cl271 p19 hu
    let p21 := of_not_ne (fun hu => cl122 hu p17 p20)
    let p22 := fun hu => cl365 hu p21
    let p23 := of_not_ne (fun hu => cl732 hu a2 a3)
    let p24 := fun hu => cl341 hu p23
    let p25 := of_not_ne (fun hu => cl70 p24 hu a1)
    let p26 := fun hu => cl333 p25 hu
    let p27 := of_not_ne (fun hu => cl86 p22 p26 hu)
    let p28 := fun hu => cl310 hu p27
    let p29 := of_not_ne (fun hu => cl54 hu p16 p28)
    let p30 := fun hu => cl314 p29 hu
    let p31 := fun hu => cl402 p0 hu
    let p32 := of_not_ne (fun hu => cl158 p30 p31 hu)
    cl412 p15 p32
  have cl734 : col 9 ≠ 0 → col 17 ≠ 2 → col 9 ≠ 1 → col 12 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl733 hu a1 a2 a3
    let p1 := of_not_ne (fun hu => cl38 a0 a2 hu)
    let p2 := fun hu => cl268 p1 hu
    let p3 := of_not_ne (fun hu => cl715 p1 hu a3)
    let p4 := fun hu => cl318 hu p3
    let p5 := fun hu => cl262 p1 hu
    let p6 := of_not_ne (fun hu => cl58 hu p4 p5)
    let p7 := fun hu => cl224 hu p6
    let p8 := fun hu => cl258 hu p3
    let p9 := fun hu => cl306 a3 hu
    let p10 := fun hu => cl297 a3 hu
    let p11 := fun hu => cl303 a3 hu
    let p12 := fun hu => cl271 p1 hu
    let p13 := of_not_ne (fun hu => cl122 hu p11 p12)
    let p14 := fun hu => cl365 hu p13
    let p15 := of_not_ne (fun hu => cl729 hu p14 a1 a3)
    let p16 := fun hu => cl313 hu p15
    let p17 := of_not_ne (fun hu => cl54 hu p10 p16)
    let p18 := fun hu => cl314 p17 hu
    let p19 := fun hu => cl402 p3 hu
    let p20 := of_not_ne (fun hu => cl158 p18 p19 hu)
    let p21 := fun hu => cl412 hu p20
    let p22 := of_not_ne (fun hu => cl154 hu p9 p21)
    let p23 := fun hu => cl407 hu p22
    let p24 := fun hu => cl396 p3 hu
    let p25 := of_not_ne (fun hu => cl142 p23 p24 hu)
    let p26 := fun hu => cl358 hu p25
    let p27 := fun hu => cl330 hu p3
    let p28 := fun hu => cl730 hu p26 p27
    let p29 := of_not_ne (fun hu => cl718 hu p28)
    let p30 := fun hu => cl275 p29 hu
    let p31 := fun hu => cl387 hu p3
    let p32 := of_not_ne (fun hu => cl110 p30 p31 hu)
    let p33 := fun hu => cl178 hu p32
    let p34 := fun hu => cl509 hu p2 p7 p8 p33
    cl731 p0 p34 p33 p7 a0 a1 p3
  have cl735 : col 17 ≠ 2 → col 9 ≠ 1 → col 12 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl732 hu a1 a2)
    let p1 := fun hu => cl341 hu p0
    let p2 := of_not_ne (fun hu => cl70 p1 hu a0)
    let p3 := fun hu => cl333 p2 hu
    let p4 := of_not_ne (fun hu => cl734 hu a0 a1 a2)
    let p5 := fun hu => cl269 p4 hu
    let p6 := fun hu => cl303 a2 hu
    let p7 := of_not_ne (fun hu => cl122 p5 p6 hu)
    let p8 := fun hu => cl367 hu p7
    let p9 := of_not_ne (fun hu => cl86 hu p3 p8)
    let p10 := fun hu => cl51 hu a2
    let p11 := fun hu => cl53 a2 hu
    let p12 := fun hu => cl308 hu p9
    let p13 := of_not_ne (fun hu => cl725 hu a2)
    let p14 := fun hu => cl393 p13 hu
    let p15 := of_not_ne (fun hu => cl643 p10 p4 hu p11 p6 p12 p14)
    let p16 := fun hu => cl228 p15 hu
    let p17 := fun hu => cl336 p2 hu
    let p18 := of_not_ne (fun hu => cl689 p9 hu p17 a0)
    let p19 := fun hu => cl120 hu p18
    cl436 p9 p16 p19 a0
  have cl736 : col 26 ≠ 0 → col 25 ≠ 1 → col 17 = 2 → col 12 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl725 hu a3)
    let p1 := fun hu => cl402 p0 hu
    let p2 := fun hu => cl393 p0 hu
    let p3 := fun hu => cl340 a2 hu
    let p4 := of_not_ne (fun hu => cl130 hu p2 p3)
    let p5 := fun hu => cl311 hu p4
    let p6 := fun hu => cl297 a3 hu
    let p7 := of_not_ne (fun hu => cl54 p5 p6 hu)
    let p8 := fun hu => cl316 p7 hu
    let p9 := of_not_ne (fun hu => cl158 hu p1 p8)
    let p10 := fun hu => cl410 hu p9
    let p11 := fun hu => cl306 a3 hu
    let p12 := of_not_ne (fun hu => cl154 p10 p11 hu)
    let p13 := fun hu => cl51 hu a3
    let p14 := fun hu => cl396 p0 hu
    let p15 := fun hu => cl337 a2 hu
    let p16 := of_not_ne (fun hu => cl663 p0 hu a1 a0 p15)
    let p17 := fun hu => cl328 p16 hu
    let p18 := fun hu => cl500 hu p10 p14 p17
    let p19 := fun hu => cl644 p0 p17 hu p10
    cl502 p12 p13 p18 p19
  have cl737 : col 26 = 0 → col 29 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl383 a0 hu
    let p1 := of_not_ne (fun hu => cl118 p0 hu a1)
    let p2 := fun hu => cl234 hu p1
    let p3 := fun hu => cl185 hu a0
    let p4 := of_not_ne (fun hu => cl717 p3 hu)
    let p5 := fun hu => cl184 p4 hu
    cl22 a2 p2 p5
  have cl738 : col 9 ≠ 1 → col 12 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl735 hu a0 a1)
    let p1 := fun hu => cl337 p0 hu
    let p2 := of_not_ne (fun hu => cl732 hu a0 a1)
    let p3 := fun hu => cl236 hu p2
    let p4 := fun hu => cl737 hu p1 p3
    let p5 := of_not_ne (fun hu => cl736 p4 hu p0 a1)
    let p6 := fun hu => cl363 hu p5
    let p7 := fun hu => cl334 p0 hu
    let p8 := of_not_ne (fun hu => cl86 hu p6 p7)
    let p9 := fun hu => cl365 p8 hu
    let p10 := fun hu => cl303 a1 hu
    let p11 := fun hu => cl51 hu a1
    let p12 := fun hu => cl228 hu p5
    let p13 := fun hu => cl53 a1 hu
    let p14 := of_not_ne (fun hu => cl725 hu a1)
    let p15 := fun hu => cl393 p14 hu
    let p16 := fun hu => cl340 p0 hu
    let p17 := of_not_ne (fun hu => cl130 hu p15 p16)
    let p18 := fun hu => cl311 hu p17
    let p19 := fun hu => cl643 p11 hu p12 p13 p10 p18 p15
    let p20 := of_not_ne (fun hu => cl38 p19 a0 hu)
    let p21 := fun hu => cl271 p20 hu
    cl122 p9 p10 p21
  have cl739 : col 17 = 2 → col 12 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl738 hu a1)
    let p1 := fun hu => cl267 p0 hu
    let p2 := of_not_ne (fun hu => cl736 hu p1 a0 a1)
    let p3 := fun hu => cl337 a0 hu
    let p4 := of_not_ne (fun hu => cl737 p2 p3 hu)
    let p5 := of_not_ne (fun hu => cl725 hu a1)
    let p6 := fun hu => cl399 p5 hu
    let p7 := fun hu => cl343 a0 hu
    let p8 := of_not_ne (fun hu => cl146 hu p6 p7)
    cl236 p4 p8
  have cl740 : col 26 = 0 → col 12 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl725 hu a1)
    let p1 := fun hu => cl396 p0 hu
    let p2 := fun hu => cl387 hu p0
    let p3 := fun hu => cl173 hu a0
    let p4 := of_not_ne (fun hu => cl716 p3 hu)
    let p5 := fun hu => cl178 p4 hu
    let p6 := of_not_ne (fun hu => cl110 hu p2 p5)
    let p7 := fun hu => cl275 hu p6
    let p8 := of_not_ne (fun hu => cl718 p7 hu)
    let p9 := fun hu => cl330 hu p0
    let p10 := of_not_ne (fun hu => cl730 p8 hu p9)
    let p11 := fun hu => cl358 p10 hu
    let p12 := of_not_ne (fun hu => cl142 hu p1 p11)
    let p13 := fun hu => cl407 p12 hu
    let p14 := fun hu => cl306 a1 hu
    let p15 := fun hu => cl297 a1 hu
    let p16 := of_not_ne (fun hu => cl738 hu a1)
    let p17 := fun hu => cl267 p16 hu
    let p18 := fun hu => cl383 a0 hu
    let p19 := fun hu => cl739 hu a1
    let p20 := fun hu => cl436 hu p17 p18 p19
    let p21 := of_not_ne (fun hu => cl729 hu p20 p19 a1)
    let p22 := fun hu => cl313 hu p21
    let p23 := of_not_ne (fun hu => cl54 hu p15 p22)
    let p24 := fun hu => cl314 p23 hu
    let p25 := fun hu => cl402 p0 hu
    let p26 := of_not_ne (fun hu => cl158 p24 p25 hu)
    let p27 := fun hu => cl412 hu p26
    cl154 p13 p14 p27
  have cl741 : col 29 = 1 → col 12 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl725 hu a1)
    let p1 := fun hu => cl372 hu p0
    let p2 := fun hu => cl198 hu p0
    let p3 := fun hu => cl739 hu a1
    let p4 := fun hu => cl129 p0 hu
    let p5 := fun hu => cl740 hu a1
    let p6 := fun hu => cl384 hu a0
    let p7 := of_not_ne (fun hu => cl106 p5 p6 hu)
    let p8 := fun hu => cl187 hu p7
    cl493 a0 p1 p2 p3 p4 p8
  have cl742 : col 29 ≠ 2 → col 12 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl303 a1 hu
    let p1 := fun hu => cl741 hu a1
    let p2 := of_not_ne (fun hu => cl118 hu p1 a0)
    let p3 := fun hu => cl739 hu a1
    let p4 := fun hu => cl669 p0 hu p2 a0 p3
    let p5 := fun hu => cl335 hu p2
    let p6 := of_not_ne (fun hu => cl70 p5 hu p3)
    let p7 := fun hu => cl333 p6 hu
    let p8 := fun hu => cl380 hu p2
    let p9 := of_not_ne (fun hu => cl738 hu a1)
    let p10 := fun hu => cl267 p9 hu
    let p11 := of_not_ne (fun hu => cl102 p8 p10 hu)
    let p12 := fun hu => cl364 hu p11
    cl86 p4 p7 p12
  have cl743 : col 12 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl725 hu a0)
    let p1 := fun hu => cl396 p0 hu
    let p2 := fun hu => cl387 hu p0
    let p3 := of_not_ne (fun hu => cl742 hu a0)
    let p4 := of_not_ne (fun hu => cl738 hu a0)
    let p5 := fun hu => cl39 hu p4
    let p6 := fun hu => cl740 hu a0
    let p7 := fun hu => cl261 p4 hu
    let p8 := fun hu => cl258 hu p0
    let p9 := of_not_ne (fun hu => cl425 p3 p5 p6 p7 p8 hu)
    let p10 := fun hu => cl178 p9 hu
    let p11 := of_not_ne (fun hu => cl110 hu p2 p10)
    let p12 := fun hu => cl275 hu p11
    let p13 := of_not_ne (fun hu => cl718 p12 hu)
    let p14 := fun hu => cl330 hu p0
    let p15 := of_not_ne (fun hu => cl730 p13 hu p14)
    let p16 := fun hu => cl358 p15 hu
    let p17 := of_not_ne (fun hu => cl142 hu p1 p16)
    let p18 := fun hu => cl306 a0 hu
    let p19 := fun hu => cl297 a0 hu
    let p20 := fun hu => cl267 p4 hu
    let p21 := fun hu => cl120 hu p3
    let p22 := fun hu => cl739 hu a0
    let p23 := fun hu => cl436 hu p20 p21 p22
    let p24 := of_not_ne (fun hu => cl729 hu p23 p22 a0)
    let p25 := fun hu => cl313 hu p24
    let p26 := of_not_ne (fun hu => cl54 hu p19 p25)
    let p27 := fun hu => cl314 p26 hu
    let p28 := fun hu => cl402 p0 hu
    let p29 := of_not_ne (fun hu => cl158 p27 p28 hu)
    let p30 := fun hu => cl412 hu p29
    let p31 := of_not_ne (fun hu => cl154 hu p18 p30)
    cl407 p17 p31
  have cl744 : col 31 = 1 → col 26 ≠ 0 → col 21 = 1 → col 9 ≠ 0 → col 4 ≠ 0 → col 21 ≠ 0 → col 29 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl396 a0 hu
    let p1 := fun hu => cl387 hu a0
    let p2 := of_not_ne (fun hu => cl731 a1 a6 hu a4 a3 a7 a0)
    let p3 := fun hu => cl178 p2 hu
    let p4 := of_not_ne (fun hu => cl110 hu p1 p3)
    let p5 := fun hu => cl275 hu p4
    let p6 := of_not_ne (fun hu => cl718 p5 hu)
    let p7 := fun hu => cl330 hu a0
    let p8 := of_not_ne (fun hu => cl730 p6 hu p7)
    let p9 := fun hu => cl358 p8 hu
    let p10 := of_not_ne (fun hu => cl142 hu p0 p9)
    let p11 := fun hu => cl407 p10 hu
    let p12 := fun hu => cl743 hu
    let p13 := fun hu => cl333 hu a2
    let p14 := of_not_ne (fun hu => cl70 hu p13 a7)
    let p15 := fun hu => cl338 p14 hu
    let p16 := fun hu => cl393 a0 hu
    let p17 := of_not_ne (fun hu => cl130 p15 p16 hu)
    let p18 := fun hu => cl313 hu p17
    let p19 := fun hu => cl431 hu a5 p12 p18
    let p20 := fun hu => cl309 hu a2
    let p21 := fun hu => cl612 hu p19 a7 p20 p15
    let p22 := of_not_ne (fun hu => cl50 p21 p12 hu)
    let p23 := fun hu => cl307 p22 hu
    let p24 := of_not_ne (fun hu => cl154 p11 hu p23)
    let p25 := fun hu => cl405 hu p24
    let p26 := fun hu => cl355 p8 hu
    let p27 := of_not_ne (fun hu => cl134 hu p25 p26)
    let p28 := fun hu => cl377 hu p27
    let p29 := fun hu => cl301 p22 hu
    let p30 := of_not_ne (fun hu => cl98 p28 hu p29)
    let p31 := fun hu => cl324 hu p30
    let p32 := fun hu => cl290 hu p27
    let p33 := fun hu => cl280 p6 hu
    let p34 := of_not_ne (fun hu => cl721 hu p33)
    let p35 := fun hu => cl294 hu p34
    let p36 := of_not_ne (fun hu => cl46 p32 p35 hu)
    let p37 := fun hu => cl286 p36 hu
    let p38 := of_not_ne (fun hu => cl62 hu p31 p37)
    let p39 := fun hu => cl251 hu p38
    let p40 := fun hu => cl255 hu a0
    let p41 := fun hu => cl366 a2 hu
    let p42 := of_not_ne (fun hu => cl122 hu p41 p19)
    let p43 := fun hu => cl248 hu p42
    let p44 := fun hu => cl246 hu p30
    let p45 := of_not_ne (fun hu => cl26 p43 p44 hu)
    let p46 := fun hu => cl241 p45 hu
    cl30 p39 p40 p46
  have cl745 : col 18 ≠ 1 → col 38 ≠ 2 → col 24 ≠ 2 → col 22 ≠ 2 → col 31 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl599 a2 a0 a3 a4 hu)
    let p1 := fun hu => cl353 hu p0
    let p2 := of_not_ne (fun hu => cl482 a0 a2 a4 a3 hu)
    let p3 := fun hu => cl295 p2 hu
    let p4 := of_not_ne (fun hu => cl721 hu p3)
    let p5 := fun hu => cl360 hu p4
    let p6 := of_not_ne (fun hu => cl82 p1 p5 hu)
    let p7 := fun hu => cl395 a4 hu
    let p8 := fun hu => cl404 p0 hu
    let p9 := of_not_ne (fun hu => cl154 p8 hu a1)
    let p10 := fun hu => cl408 hu p9
    let p11 := of_not_ne (fun hu => cl142 p7 p10 hu)
    cl358 p6 p11
  have cl746 : col 26 ≠ 0 → col 21 = 1 → col 25 ≠ 1 → col 29 = 2 → col 29 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl382 hu a3
    let p1 := of_not_ne (fun hu => cl102 hu a2 p0)
    let p2 := fun hu => cl266 hu p1
    let p3 := fun hu => cl227 hu p1
    let p4 := fun hu => cl87 hu a1
    let p5 := fun hu => cl744 hu a0 a1 p2 p3 p4 a4 a5
    let p6 := fun hu => cl121 hu a3
    let p7 := fun hu => cl309 hu a1
    let p8 := fun hu => cl707 p4 p6 p2 hu p7
    let p9 := of_not_ne (fun hu => cl126 hu p5 p8)
    let p10 := fun hu => cl371 hu p9
    let p11 := fun hu => cl385 hu a3
    let p12 := of_not_ne (fun hu => cl106 a0 hu p11)
    let p13 := fun hu => cl231 hu p12
    let p14 := fun hu => cl317 hu p9
    let p15 := of_not_ne (fun hu => cl517 p1 hu p13 p14)
    let p16 := fun hu => cl271 p15 hu
    let p17 := fun hu => cl333 hu a1
    let p18 := of_not_ne (fun hu => cl70 hu p17 a5)
    let p19 := fun hu => cl338 p18 hu
    let p20 := fun hu => cl612 hu p16 a5 p7 p19
    let p21 := fun hu => cl743 hu
    let p22 := of_not_ne (fun hu => cl50 p20 p21 hu)
    let p23 := fun hu => cl307 p22 hu
    let p24 := fun hu => cl301 p22 hu
    let p25 := fun hu => cl265 p15 hu
    let p26 := of_not_ne (fun hu => cl745 hu p23 p24 p25 p9)
    let p27 := fun hu => cl345 p26 hu
    let p28 := of_not_ne (fun hu => cl719 p27 hu)
    let p29 := fun hu => cl352 p28 hu
    let p30 := of_not_ne (fun hu => cl94 p10 hu p29)
    let p31 := fun hu => cl375 p30 hu
    let p32 := fun hu => cl77 p26 hu
    let p33 := fun hu => cl321 hu p26
    let p34 := fun hu => cl654 hu p32 p33
    let p35 := of_not_ne (fun hu => cl518 p9 a0 p20 p24 p6 a5 p34 hu)
    let p36 := fun hu => cl190 p35 hu
    cl720 p31 p36
  have cl747 : col 31 = 0 → col 23 ≠ 1 → col 32 ≠ 0 → col 13 ≠ 1 → col 25 ≠ 1 → col 29 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl371 hu a0
    let p1 := of_not_ne (fun hu => cl94 p0 a1 hu)
    let p2 := fun hu => cl352 hu p1
    let p3 := of_not_ne (fun hu => cl719 hu p2)
    let p4 := fun hu => cl345 hu p3
    let p5 := fun hu => cl317 hu a0
    let p6 := fun hu => cl257 hu a0
    let p7 := of_not_ne (fun hu => cl723 a5 a4 hu p5 p6)
    let p8 := fun hu => cl271 p7 hu
    let p9 := fun hu => cl612 hu p8 a6 a3 a2
    let p10 := fun hu => cl127 a0 hu
    let p11 := fun hu => cl725 p10 hu
    let p12 := of_not_ne (fun hu => cl50 p9 p11 hu)
    let p13 := fun hu => cl307 p12 hu
    let p14 := fun hu => cl301 p12 hu
    let p15 := fun hu => cl265 p7 hu
    cl745 p4 p13 p14 p15 a0
  have cl748 : col 21 = 1 → col 25 ≠ 1 → col 29 = 2 → col 29 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl746 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl185 hu p0
    let p2 := of_not_ne (fun hu => cl717 p1 hu)
    let p3 := fun hu => cl190 p2 hu
    let p4 := of_not_ne (fun hu => cl720 hu p3)
    let p5 := fun hu => cl375 hu p4
    let p6 := fun hu => cl333 hu a0
    let p7 := of_not_ne (fun hu => cl70 hu p6 a4)
    let p8 := fun hu => cl338 p7 hu
    let p9 := fun hu => cl309 hu a0
    let p10 := fun hu => cl747 hu p5 p8 p9 a1 a2 a4
    let p11 := fun hu => cl87 hu a0
    let p12 := fun hu => cl121 hu a2
    let p13 := fun hu => cl382 hu a2
    let p14 := of_not_ne (fun hu => cl102 hu a1 p13)
    let p15 := fun hu => cl266 hu p14
    let p16 := fun hu => cl707 p11 p12 p15 hu p9
    let p17 := of_not_ne (fun hu => cl126 p10 hu p16)
    let p18 := fun hu => cl396 p17 hu
    let p19 := fun hu => cl387 hu p17
    let p20 := fun hu => cl173 hu p0
    let p21 := of_not_ne (fun hu => cl716 p20 hu)
    let p22 := fun hu => cl178 p21 hu
    let p23 := of_not_ne (fun hu => cl110 hu p19 p22)
    let p24 := fun hu => cl275 hu p23
    let p25 := of_not_ne (fun hu => cl718 p24 hu)
    let p26 := fun hu => cl330 hu p17
    let p27 := of_not_ne (fun hu => cl730 p25 hu p26)
    let p28 := fun hu => cl358 p27 hu
    let p29 := of_not_ne (fun hu => cl142 hu p18 p28)
    let p30 := fun hu => cl407 p29 hu
    let p31 := fun hu => cl743 hu
    let p32 := fun hu => cl393 p17 hu
    let p33 := of_not_ne (fun hu => cl130 p8 p32 hu)
    let p34 := fun hu => cl313 hu p33
    let p35 := fun hu => cl431 hu p11 p31 p34
    let p36 := fun hu => cl612 hu p35 a4 p9 p8
    let p37 := of_not_ne (fun hu => cl50 p36 p31 hu)
    let p38 := fun hu => cl307 p37 hu
    let p39 := of_not_ne (fun hu => cl154 p30 hu p38)
    let p40 := fun hu => cl405 hu p39
    let p41 := fun hu => cl355 p27 hu
    let p42 := of_not_ne (fun hu => cl134 hu p40 p41)
    let p43 := fun hu => cl377 hu p42
    let p44 := fun hu => cl301 p37 hu
    let p45 := of_not_ne (fun hu => cl98 p43 hu p44)
    let p46 := fun hu => cl324 hu p45
    let p47 := fun hu => cl290 hu p42
    let p48 := fun hu => cl280 p25 hu
    let p49 := of_not_ne (fun hu => cl721 hu p48)
    let p50 := fun hu => cl294 hu p49
    let p51 := of_not_ne (fun hu => cl46 p47 p50 hu)
    let p52 := fun hu => cl286 p51 hu
    let p53 := of_not_ne (fun hu => cl62 hu p46 p52)
    let p54 := fun hu => cl251 hu p53
    let p55 := fun hu => cl255 hu p17
    let p56 := fun hu => cl366 a0 hu
    let p57 := of_not_ne (fun hu => cl122 hu p56 p35)
    let p58 := fun hu => cl248 hu p57
    let p59 := fun hu => cl246 hu p45
    let p60 := of_not_ne (fun hu => cl26 p58 p59 hu)
    let p61 := fun hu => cl241 p60 hu
    cl30 p54 p55 p61
  have cl749 : col 6 = 0 → col 22 ≠ 1 → col 30 ≠ 2 → col 21 ≠ 0 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl248 a0 hu
    let p1 := of_not_ne (fun hu => cl122 p0 hu a2)
    let p2 := fun hu => cl242 a0 hu
    let p3 := of_not_ne (fun hu => cl90 p2 a1 hu)
    let p4 := fun hu => cl265 hu p3
    cl432 p1 p4 a3 a4
  have cl750 : col 20 ≠ 2 → col 33 = 1 → col 27 ≠ 1 → col 22 ≠ 1 → col 16 ≠ 1 → col 14 ≠ 1 → col 8 ≠ 1 → col 24 ≠ 2 → col 17 ≠ 2 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl743 hu
    let p1 := of_not_ne (fun hu => cl688 a1 a0 a2 a3 a4 a5 a6 a7 p0 hu a9 a8)
    let p2 := fun hu => cl173 hu p1
    let p3 := of_not_ne (fun hu => cl716 p2 hu)
    let p4 := fun hu => cl730 hu a0 a4
    let p5 := of_not_ne (fun hu => cl718 hu p4)
    let p6 := fun hu => cl275 p5 hu
    let p7 := of_not_ne (fun hu => cl110 p6 a2 hu)
    cl178 p3 p7
  have cl751 : col 33 = 1 → col 24 ≠ 2 → col 38 ≠ 2 → col 31 = 1 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl405 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu p0 a2)
    let p2 := fun hu => cl407 hu p1
    let p3 := fun hu => cl396 a3 hu
    let p4 := fun hu => cl387 hu a3
    let p5 := fun hu => cl369 hu a3
    let p6 := fun hu => cl330 hu a3
    let p7 := fun hu => cl318 hu a3
    let p8 := fun hu => cl258 hu a3
    let p9 := of_not_ne (fun hu => cl750 hu a0 p4 p5 p6 p7 p8 a1 a5 a4)
    let p10 := fun hu => cl358 p9 hu
    cl142 p2 p3 p10
  have cl752 : col 11 = 2 → col 33 ≠ 1 → col 24 ≠ 2 → col 6 ≠ 0 → col 7 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl292 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu a1 p0)
    let p2 := fun hu => cl377 hu p1
    let p3 := of_not_ne (fun hu => cl98 p2 hu a2)
    let p4 := fun hu => cl324 hu p3
    let p5 := fun hu => cl286 a0 hu
    let p6 := of_not_ne (fun hu => cl62 hu p4 p5)
    let p7 := fun hu => cl251 hu p6
    let p8 := fun hu => cl246 hu p3
    let p9 := of_not_ne (fun hu => cl26 a3 p8 hu)
    let p10 := fun hu => cl241 p9 hu
    cl30 p7 a4 p10
  have cl754 : col 0 ≠ 2 → col 31 = 1 → col 9 ≠ 0 → col 29 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl716 hu a0)
    let p1 := fun hu => cl318 hu a1
    let p2 := fun hu => cl258 hu a1
    let p3 := of_not_ne (fun hu => cl425 a3 a2 hu p1 p2 a0)
    cl173 p0 p3
  have cl755 : col 24 = 2 → col 6 ≠ 0 → col 30 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl743 hu
    let p1 := fun hu => cl301 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl302 p2 hu
    let p4 := fun hu => cl247 hu a0
    let p5 := of_not_ne (fun hu => cl26 a1 hu p4)
    let p6 := fun hu => cl249 p5 hu
    cl122 p3 p6 a2
  have cl756 : col 33 ≠ 1 → col 24 ≠ 2 → col 11 ≠ 1 → col 33 ≠ 2 → col 6 ≠ 0 → col 7 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl134 hu a0 a3)
    let p1 := fun hu => cl290 hu p0
    let p2 := fun hu => cl752 hu a0 a1 a4 a5
    cl46 p1 a2 p2
  have cl757 : col 31 = 1 → col 30 ≠ 2 → col 21 ≠ 0 → col 25 ≠ 1 → col 29 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl369 hu a0
    let p1 := fun hu => cl749 hu p0 a1 a2 a3
    let p2 := fun hu => cl755 hu p1 a1
    let p3 := fun hu => cl387 hu a0
    let p4 := fun hu => cl382 hu a4
    let p5 := of_not_ne (fun hu => cl102 hu a3 p4)
    let p6 := fun hu => cl266 hu p5
    let p7 := of_not_ne (fun hu => cl754 hu a0 p6 a4)
    let p8 := fun hu => cl178 p7 hu
    let p9 := of_not_ne (fun hu => cl110 hu p3 p8)
    let p10 := fun hu => cl275 hu p9
    let p11 := of_not_ne (fun hu => cl718 p10 hu)
    let p12 := fun hu => cl280 p11 hu
    let p13 := of_not_ne (fun hu => cl721 hu p12)
    let p14 := fun hu => cl294 hu p13
    let p15 := fun hu => cl330 hu a0
    let p16 := of_not_ne (fun hu => cl730 p11 hu p15)
    let p17 := fun hu => cl355 p16 hu
    let p18 := fun hu => cl255 hu a0
    let p19 := of_not_ne (fun hu => cl756 hu p2 p14 p17 p1 p18)
    let p20 := fun hu => cl378 hu p19
    let p21 := of_not_ne (fun hu => cl98 hu p20 p2)
    let p22 := fun hu => cl299 hu p21
    let p23 := fun hu => cl743 hu
    let p24 := fun hu => cl121 hu a4
    let p25 := of_not_ne (fun hu => cl751 p19 p2 hu a0 p24 a5)
    let p26 := fun hu => cl307 hu p25
    cl50 p22 p23 p26
  have cl758 : col 31 = 2 → col 12 ≠ 0 → col 38 ≠ 1 → col 9 ≠ 0 → col 21 ≠ 0 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl403 a0 hu
    let p1 := fun hu => cl620 hu a2 a1 p0
    cl707 a4 a5 a3 a0 p1
  have cl759 : col 33 = 1 → col 24 ≠ 2 → col 31 ≠ 1 → col 21 ≠ 0 → col 25 ≠ 1 → col 29 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl378 hu a0
    let p1 := of_not_ne (fun hu => cl98 hu p0 a1)
    let p2 := fun hu => cl299 hu p1
    let p3 := fun hu => cl405 a0 hu
    let p4 := fun hu => cl382 hu a5
    let p5 := of_not_ne (fun hu => cl102 hu a4 p4)
    let p6 := fun hu => cl266 hu p5
    let p7 := fun hu => cl121 hu a5
    let p8 := fun hu => cl758 hu p2 p3 p6 a3 p7
    let p9 := of_not_ne (fun hu => cl126 hu a2 p8)
    let p10 := fun hu => cl371 hu p9
    let p11 := fun hu => cl323 hu p1
    let p12 := fun hu => cl317 hu p9
    let p13 := fun hu => cl257 hu p9
    let p14 := of_not_ne (fun hu => cl723 a5 a4 hu p12 p13)
    let p15 := fun hu => cl265 p14 hu
    let p16 := of_not_ne (fun hu => cl477 p9 a1 p11 hu p15)
    let p17 := fun hu => cl345 p16 hu
    let p18 := of_not_ne (fun hu => cl719 p17 hu)
    let p19 := fun hu => cl352 p18 hu
    let p20 := of_not_ne (fun hu => cl94 p10 hu p19)
    let p21 := fun hu => cl375 p20 hu
    let p22 := of_not_ne (fun hu => cl720 p21 hu)
    let p23 := fun hu => cl190 hu p22
    let p24 := of_not_ne (fun hu => cl717 hu p23)
    let p25 := fun hu => cl77 p16 hu
    let p26 := fun hu => cl321 hu p16
    let p27 := fun hu => cl654 hu p25 p26
    let p28 := of_not_ne (fun hu => cl518 p9 hu p2 a1 p7 a6 p27 p23)
    cl185 p24 p28
  have cl760 : col 31 = 0 → col 11 ≠ 2 → col 33 ≠ 0 → col 12 ≠ 0 → col 24 ≠ 2 → col 25 ≠ 1 → col 29 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl371 hu a0
    let p1 := fun hu => cl317 hu a0
    let p2 := fun hu => cl257 hu a0
    let p3 := of_not_ne (fun hu => cl723 a6 a5 hu p1 p2)
    let p4 := fun hu => cl265 p3 hu
    let p5 := of_not_ne (fun hu => cl482 hu a4 a0 p4 a1)
    let p6 := fun hu => cl345 p5 hu
    let p7 := of_not_ne (fun hu => cl719 p6 hu)
    let p8 := fun hu => cl352 p7 hu
    let p9 := of_not_ne (fun hu => cl94 p0 hu p8)
    let p10 := fun hu => cl375 p9 hu
    let p11 := of_not_ne (fun hu => cl720 p10 hu)
    let p12 := fun hu => cl190 hu p11
    let p13 := of_not_ne (fun hu => cl717 hu p12)
    let p14 := fun hu => cl121 hu a6
    let p15 := of_not_ne (fun hu => cl518 a0 hu a3 a4 p14 a7 a1 p12)
    cl185 p13 p15
  have cl761 : col 33 ≠ 0 → col 12 ≠ 0 → col 24 ≠ 2 → col 31 ≠ 1 → col 21 ≠ 0 → col 25 ≠ 1 → col 29 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl759 hu a2 a3 a4 a5 a6 a7
    let p1 := of_not_ne (fun hu => cl134 a0 p0 hu)
    let p2 := fun hu => cl292 hu p1
    let p3 := fun hu => cl760 hu p2 a0 a1 a2 a5 a6 a7
    let p4 := of_not_ne (fun hu => cl126 p3 a3 hu)
    let p5 := fun hu => cl355 hu p1
    let p6 := of_not_ne (fun hu => cl656 p4 p5 p0 hu)
    let p7 := fun hu => cl382 hu a6
    let p8 := of_not_ne (fun hu => cl102 hu a5 p7)
    let p9 := fun hu => cl266 hu p8
    let p10 := fun hu => cl121 hu a6
    let p11 := of_not_ne (fun hu => cl758 p4 a1 hu p9 a4 p10)
    cl155 p6 p11
  have cl762 : col 31 = 2 → col 15 ≠ 1 → col 38 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl349 hu a0
    let p1 := fun hu => cl654 hu p0 a1
    cl674 a3 p1 a2 a0
  have cl763 : col 12 ≠ 0 → col 24 ≠ 2 → col 31 ≠ 1 → col 21 ≠ 0 → col 25 ≠ 1 → col 29 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl761 hu a0 a1 a2 a3 a4 a5 a6)
    let p1 := fun hu => cl377 hu p0
    let p2 := of_not_ne (fun hu => cl98 p1 hu a1)
    let p3 := fun hu => cl324 hu p2
    let p4 := fun hu => cl404 p0 hu
    let p5 := fun hu => cl759 hu a1 a2 a3 a4 a5 a6
    let p6 := fun hu => cl762 hu p3 p4 p5
    let p7 := of_not_ne (fun hu => cl126 hu a2 p6)
    let p8 := fun hu => cl371 hu p7
    let p9 := fun hu => cl725 a2 hu
    let p10 := of_not_ne (fun hu => cl50 a0 p9 hu)
    let p11 := fun hu => cl307 p10 hu
    let p12 := fun hu => cl317 hu p7
    let p13 := fun hu => cl257 hu p7
    let p14 := of_not_ne (fun hu => cl723 a5 a4 hu p12 p13)
    let p15 := fun hu => cl265 p14 hu
    let p16 := of_not_ne (fun hu => cl745 hu p11 a1 p15 p7)
    let p17 := fun hu => cl345 p16 hu
    let p18 := of_not_ne (fun hu => cl719 p17 hu)
    let p19 := fun hu => cl352 p18 hu
    let p20 := of_not_ne (fun hu => cl94 p8 hu p19)
    let p21 := fun hu => cl375 p20 hu
    let p22 := of_not_ne (fun hu => cl720 p21 hu)
    let p23 := fun hu => cl190 hu p22
    let p24 := of_not_ne (fun hu => cl717 hu p23)
    let p25 := fun hu => cl121 hu a5
    let p26 := fun hu => cl77 p16 hu
    let p27 := fun hu => cl654 hu p26 p3
    let p28 := of_not_ne (fun hu => cl518 p7 hu a0 a1 p25 a6 p27 p23)
    cl185 p24 p28
  have cl764 : col 24 ≠ 2 → col 30 ≠ 2 → col 13 ≠ 2 → col 21 ≠ 0 → col 25 ≠ 1 → col 29 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl757 hu a1 a3 a4 a5 a6
    let p1 := fun hu => cl743 hu
    let p2 := of_not_ne (fun hu => cl763 hu a0 p0 a3 a4 a5 a6)
    let p3 := fun hu => cl299 p2 hu
    let p4 := of_not_ne (fun hu => cl98 p3 hu a0)
    let p5 := fun hu => cl246 hu p4
    let p6 := fun hu => cl296 p2 hu
    let p7 := fun hu => cl676 hu p1 p5 p6
    let p8 := of_not_ne (fun hu => cl126 hu p0 p7)
    let p9 := fun hu => cl302 p2 hu
    let p10 := fun hu => cl305 p2 hu
    let p11 := of_not_ne (fun hu => cl54 p6 hu a2)
    let p12 := fun hu => cl312 p11 hu
    let p13 := of_not_ne (fun hu => cl650 p8 hu p10 p6 p12)
    let p14 := fun hu => cl409 p13 hu
    let p15 := of_not_ne (fun hu => cl154 p10 hu p14)
    let p16 := of_not_ne (fun hu => cl122 p9 hu a1)
    let p17 := of_not_ne (fun hu => cl432 p16 hu a3 a4)
    let p18 := fun hu => cl265 p17 hu
    let p19 := of_not_ne (fun hu => cl745 hu p14 a0 p18 p8)
    let p20 := fun hu => cl77 p19 hu
    let p21 := fun hu => cl324 hu p4
    let p22 := fun hu => cl654 hu p20 p21
    let p23 := of_not_ne (fun hu => cl441 p8 p9 hu p15 p22)
    let p24 := fun hu => cl375 p23 hu
    let p25 := of_not_ne (fun hu => cl720 p24 hu)
    let p26 := fun hu => cl190 hu p25
    let p27 := of_not_ne (fun hu => cl717 hu p26)
    let p28 := fun hu => cl182 p27 hu
    let p29 := fun hu => cl197 hu p8
    let p30 := fun hu => cl202 hu p25
    let p31 := of_not_ne (fun hu => cl10 p29 hu p30)
    let p32 := fun hu => cl195 p31 hu
    let p33 := fun hu => cl235 hu a5
    cl22 p28 p32 p33
  have cl765 : col 25 ≠ 1 → col 29 = 2 → col 29 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl436 hu a0 a2 a3
    let p1 := fun hu => cl748 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => cl86 p0 p1 hu)
    let p3 := fun hu => cl367 p2 hu
    let p4 := fun hu => cl757 hu p3 p0 a0 a1 a3
    let p5 := fun hu => cl310 hu p2
    let p6 := of_not_ne (fun hu => cl764 hu p3 p5 p0 a0 a1 a3)
    let p7 := of_not_ne (fun hu => cl755 p6 hu p3)
    let p8 := fun hu => cl239 p7 hu
    let p9 := fun hu => cl641 hu p6 p8
    let p10 := of_not_ne (fun hu => cl126 hu p4 p9)
    let p11 := fun hu => cl248 p7 hu
    let p12 := fun hu => cl743 hu
    let p13 := fun hu => cl301 hu p6
    let p14 := of_not_ne (fun hu => cl50 hu p12 p13)
    let p15 := fun hu => cl305 p14 hu
    let p16 := fun hu => cl296 p14 hu
    let p17 := of_not_ne (fun hu => cl54 p16 hu p5)
    let p18 := fun hu => cl312 p17 hu
    let p19 := of_not_ne (fun hu => cl650 p10 hu p15 p16 p18)
    let p20 := fun hu => cl409 p19 hu
    let p21 := of_not_ne (fun hu => cl154 p15 hu p20)
    let p22 := fun hu => cl145 hu p19
    let p23 := fun hu => cl358 hu p19
    let p24 := fun hu => cl500 hu p15 p22 p23
    let p25 := fun hu => cl379 p6 hu
    let p26 := of_not_ne (fun hu => cl134 hu p24 p25)
    let p27 := fun hu => cl353 hu p26
    let p28 := of_not_ne (fun hu => cl82 p27 hu p23)
    let p29 := fun hu => cl360 p28 hu
    let p30 := of_not_ne (fun hu => cl721 p29 hu)
    let p31 := fun hu => cl295 hu p30
    let p32 := of_not_ne (fun hu => cl441 p10 p11 hu p21 p31)
    let p33 := fun hu => cl375 p32 hu
    let p34 := of_not_ne (fun hu => cl720 p33 hu)
    let p35 := fun hu => cl190 hu p34
    let p36 := of_not_ne (fun hu => cl717 hu p35)
    let p37 := fun hu => cl182 p36 hu
    let p38 := fun hu => cl197 hu p10
    let p39 := fun hu => cl202 hu p34
    let p40 := of_not_ne (fun hu => cl10 p38 hu p39)
    let p41 := fun hu => cl195 p40 hu
    let p42 := fun hu => cl235 hu a1
    cl22 p37 p41 p42
  have cl766 : col 34 = 2 → col 2 ≠ 0 → col 5 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl190 hu a0
    let p1 := of_not_ne (fun hu => cl717 hu p0)
    let p2 := fun hu => cl182 p1 hu
    let p3 := fun hu => cl202 hu a0
    let p4 := of_not_ne (fun hu => cl10 a1 hu p3)
    let p5 := fun hu => cl195 p4 hu
    cl22 p2 p5 a2
  have cl767 : col 32 = 1 → col 13 ≠ 0 → col 21 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl133 a0 hu
    let p1 := fun hu => cl507 hu a2 p0 a1
    let p2 := fun hu => cl339 hu a0
    cl70 p1 p2 a3
  have cl768 : col 24 = 2 → col 23 ≠ 1 → col 31 = 0 → col 21 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl127 a2 hu
    let p1 := fun hu => cl725 p0 hu
    let p2 := fun hu => cl301 hu a0
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl305 p3 hu
    let p5 := fun hu => cl296 p3 hu
    let p6 := fun hu => cl767 hu p5 a3 a4
    let p7 := of_not_ne (fun hu => cl650 a2 hu p4 p5 p6)
    let p8 := fun hu => cl145 hu p7
    let p9 := fun hu => cl358 hu p7
    let p10 := fun hu => cl500 hu p4 p8 p9
    let p11 := fun hu => cl379 a0 hu
    let p12 := of_not_ne (fun hu => cl134 hu p10 p11)
    let p13 := fun hu => cl353 hu p12
    let p14 := of_not_ne (fun hu => cl82 p13 hu p9)
    let p15 := fun hu => cl360 p14 hu
    let p16 := fun hu => cl302 p3 hu
    let p17 := fun hu => cl409 p7 hu
    let p18 := of_not_ne (fun hu => cl154 p4 hu p17)
    let p19 := of_not_ne (fun hu => cl441 a2 p16 a1 p18 hu)
    let p20 := fun hu => cl295 p19 hu
    cl721 p15 p20
  have cl769 : col 12 = 0 → col 38 ≠ 0 → col 24 ≠ 2 → col 18 ≠ 1 → col 31 = 0 → col 21 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl299 a0 hu
    let p1 := of_not_ne (fun hu => cl98 p0 hu a2)
    let p2 := fun hu => cl378 p1 hu
    let p3 := fun hu => cl246 hu p1
    let p4 := of_not_ne (fun hu => cl472 a4 p3 a2 hu a3)
    let p5 := of_not_ne (fun hu => cl424 p4 a3 hu)
    let p6 := fun hu => cl292 p5 hu
    let p7 := of_not_ne (fun hu => cl134 hu p2 p6)
    let p8 := fun hu => cl353 hu p7
    let p9 := fun hu => cl295 p5 hu
    let p10 := of_not_ne (fun hu => cl721 hu p9)
    let p11 := fun hu => cl360 hu p10
    let p12 := fun hu => cl296 a0 hu
    let p13 := fun hu => cl767 hu p12 a5 a6
    let p14 := of_not_ne (fun hu => cl650 a4 hu a1 p12 p13)
    let p15 := fun hu => cl358 hu p14
    cl82 p8 p11 p15
  have cl770 : col 38 ≠ 0 → col 24 ≠ 2 → col 18 ≠ 1 → col 31 = 0 → col 21 ≠ 1 → col 4 ≠ 1 → col 25 ≠ 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl769 hu a0 a1 a2 a3 a4 a7
    let p1 := fun hu => cl127 a3 hu
    let p2 := fun hu => cl725 p1 hu
    let p3 := of_not_ne (fun hu => cl50 p0 p2 hu)
    let p4 := fun hu => cl307 p3 hu
    let p5 := of_not_ne (fun hu => cl154 a0 hu p4)
    let p6 := fun hu => cl405 hu p5
    let p7 := of_not_ne (fun hu => cl745 a2 p4 a1 hu a3)
    let p8 := fun hu => cl265 hu p7
    let p9 := fun hu => cl298 p3 hu
    let p10 := of_not_ne (fun hu => cl528 p8 p9 p0 a5 a6 a2 a3 hu)
    let p11 := fun hu => cl292 p10 hu
    let p12 := of_not_ne (fun hu => cl134 hu p6 p11)
    let p13 := fun hu => cl353 hu p12
    let p14 := fun hu => cl295 p10 hu
    let p15 := of_not_ne (fun hu => cl721 hu p14)
    let p16 := fun hu => cl360 hu p15
    let p17 := fun hu => cl395 a3 hu
    let p18 := fun hu => cl408 hu p5
    let p19 := of_not_ne (fun hu => cl142 p17 p18 hu)
    let p20 := fun hu => cl358 hu p19
    cl82 p13 p16 p20
  have cl771 : col 31 = 0 → col 21 ≠ 1 → col 9 ≠ 1 → col 4 ≠ 1 → col 25 ≠ 2 → col 5 ≠ 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl197 hu a0
    let p1 := fun hu => cl766 hu p0 a5
    let p2 := of_not_ne (fun hu => cl720 hu p1)
    let p3 := fun hu => cl375 hu p2
    let p4 := fun hu => cl768 hu p3 a0 a1 a6
    let p5 := fun hu => cl371 hu a0
    let p6 := of_not_ne (fun hu => cl94 p5 p3 hu)
    let p7 := fun hu => cl352 hu p6
    let p8 := of_not_ne (fun hu => cl719 hu p7)
    let p9 := fun hu => cl345 hu p8
    let p10 := of_not_ne (fun hu => cl770 hu p4 p9 a0 a1 a3 a4 a6)
    let p11 := fun hu => cl305 hu p10
    let p12 := fun hu => cl127 a0 hu
    let p13 := fun hu => cl725 p12 hu
    let p14 := of_not_ne (fun hu => cl50 p11 p13 hu)
    let p15 := fun hu => cl404 hu p10
    let p16 := of_not_ne (fun hu => cl599 p4 p9 hu a0 p15)
    let p17 := fun hu => cl265 hu p16
    let p18 := of_not_ne (fun hu => cl38 hu a2 p17)
    let p19 := fun hu => cl269 p18 hu
    let p20 := of_not_ne (fun hu => cl584 p14 hu p9 p19 a0)
    let p21 := fun hu => cl298 p14 hu
    let p22 := of_not_ne (fun hu => cl528 p17 p21 p11 a3 a4 p9 a0 hu)
    let p23 := fun hu => cl292 p22 hu
    let p24 := of_not_ne (fun hu => cl134 p15 hu p23)
    cl378 p20 p24
  have cl772 : col 5 ≠ 1 → col 2 ≠ 2 → col 5 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl22 hu a0 a2)
    let p1 := fun hu => cl182 hu p0
    let p2 := fun hu => cl704 hu a0 a1
    cl717 p1 p2
  have cl773 : col 31 = 2 → col 9 ≠ 1 → col 5 ≠ 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl129 hu a0
    let p1 := fun hu => cl725 p0 hu
    let p2 := fun hu => cl199 hu a0
    let p3 := of_not_ne (fun hu => cl772 hu p2 a2)
    let p4 := fun hu => cl237 p3 hu
    let p5 := fun hu => cl400 a0 hu
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl341 hu p6
    let p8 := of_not_ne (fun hu => cl70 p7 hu a3)
    let p9 := fun hu => cl339 p8 hu
    let p10 := fun hu => cl394 a0 hu
    let p11 := of_not_ne (fun hu => cl130 hu p9 p10)
    let p12 := fun hu => cl311 hu p11
    let p13 := of_not_ne (fun hu => cl676 a0 p1 hu p12)
    let p14 := fun hu => cl246 p13 hu
    let p15 := fun hu => cl27 hu p13
    let p16 := fun hu => cl370 hu a0
    let p17 := fun hu => cl249 p13 hu
    let p18 := fun hu => cl519 hu p16 p17 p15
    let p19 := of_not_ne (fun hu => cl38 p18 a1 hu)
    let p20 := fun hu => cl271 p19 hu
    let p21 := fun hu => cl755 hu p15 p20
    let p22 := of_not_ne (fun hu => cl98 hu p14 p21)
    let p23 := fun hu => cl377 p22 hu
    let p24 := fun hu => cl403 a0 hu
    let p25 := fun hu => cl675 hu p21 p24 p1 p12
    let p26 := of_not_ne (fun hu => cl134 p23 p25 hu)
    let p27 := fun hu => cl355 hu p26
    let p28 := fun hu => cl570 hu p12 p1 p24
    cl656 a0 p27 p25 p28
  have cl774 : col 9 = 2 → col 33 ≠ 1 → col 24 ≠ 2 → col 31 = 1 → col 29 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl387 hu a3
    let p1 := fun hu => cl40 hu a0
    let p2 := of_not_ne (fun hu => cl754 hu a3 p1 a4)
    let p3 := fun hu => cl178 p2 hu
    let p4 := of_not_ne (fun hu => cl110 hu p0 p3)
    let p5 := fun hu => cl275 hu p4
    let p6 := of_not_ne (fun hu => cl718 p5 hu)
    let p7 := fun hu => cl330 hu a3
    let p8 := of_not_ne (fun hu => cl730 p6 hu p7)
    let p9 := fun hu => cl355 p8 hu
    let p10 := fun hu => cl369 hu a3
    let p11 := fun hu => cl265 a0 hu
    let p12 := of_not_ne (fun hu => cl90 hu p10 p11)
    let p13 := fun hu => cl242 hu p12
    let p14 := fun hu => cl255 hu a3
    let p15 := of_not_ne (fun hu => cl756 a1 a2 hu p9 p13 p14)
    let p16 := fun hu => cl280 p6 hu
    let p17 := of_not_ne (fun hu => cl721 hu p16)
    cl294 p15 p17
  have cl775 : col 9 ≠ 2 → col 15 ≠ 0 → col 24 ≠ 2 → col 22 ≠ 1 → col 7 ≠ 1 → col 9 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl38 hu a5 a0)
    let p1 := fun hu => cl269 p0 hu
    let p2 := of_not_ne (fun hu => cl469 a0 a5 p1 a2 hu a1 a3 a4)
    cl738 a5 p2
  have cl776 : col 33 = 1 → col 24 ≠ 2 → col 31 = 1 → col 29 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl378 hu a0
    let p1 := of_not_ne (fun hu => cl98 hu p0 a1)
    let p2 := fun hu => cl299 hu p1
    let p3 := fun hu => cl743 hu
    let p4 := of_not_ne (fun hu => cl751 a0 a1 hu a2 a3 a4)
    let p5 := fun hu => cl307 hu p4
    cl50 p2 p3 p5
  have cl777 : col 24 ≠ 2 → col 38 ≠ 0 → col 31 ≠ 0 → col 9 ≠ 1 → col 4 ≠ 1 → col 29 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl235 hu a5
    let p1 := fun hu => cl773 hu a3 p0 a6
    let p2 := of_not_ne (fun hu => cl126 a2 hu p1)
    let p3 := fun hu => cl121 hu a5
    let p4 := fun hu => cl776 hu a0 p2 p3 a6
    let p5 := fun hu => cl774 hu p4 a0 p2 a5
    let p6 := fun hu => cl369 hu p2
    let p7 := fun hu => cl255 hu p2
    let p8 := of_not_ne (fun hu => cl775 p5 hu a0 p6 p7 a3)
    let p9 := fun hu => cl63 p8 hu
    let p10 := fun hu => cl738 a3 hu
    let p11 := of_not_ne (fun hu => cl38 hu a3 p5)
    let p12 := fun hu => cl269 p11 hu
    cl657 a2 p4 p9 a0 a1 p10 a3 a4 p5 p12
  have cl778 : col 38 ≠ 0 → col 31 ≠ 0 → col 9 ≠ 1 → col 4 ≠ 1 → col 29 = 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl777 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl235 hu a4
    let p2 := fun hu => cl773 hu a2 p1 a5
    let p3 := of_not_ne (fun hu => cl126 a1 hu p2)
    let p4 := of_not_ne (fun hu => cl644 p3 hu p0 a0)
    let p5 := fun hu => cl328 hu p4
    let p6 := of_not_ne (fun hu => cl651 p3 p5 hu a3)
    let p7 := fun hu => cl260 hu p6
    let p8 := of_not_ne (fun hu => cl38 p7 a2 hu)
    let p9 := fun hu => cl271 p8 hu
    let p10 := of_not_ne (fun hu => cl755 p0 hu p9)
    let p11 := fun hu => cl369 hu p3
    let p12 := fun hu => cl265 p8 hu
    let p13 := of_not_ne (fun hu => cl90 hu p11 p12)
    cl242 p10 p13
  have cl779 : col 29 = 2 → col 29 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl765 hu a0 a1 a2)
    let p1 := fun hu => cl363 hu p0
    let p2 := fun hu => cl267 hu p0
    let p3 := fun hu => cl228 hu p0
    let p4 := fun hu => cl382 hu a0
    let p5 := fun hu => cl235 hu a0
    let p6 := fun hu => cl771 hu p1 p2 p3 p4 p5 a2
    let p7 := of_not_ne (fun hu => cl778 hu p6 p2 p3 a0 a2)
    let p8 := fun hu => cl407 hu p7
    let p9 := fun hu => cl773 hu p2 p5 a2
    let p10 := of_not_ne (fun hu => cl126 p6 hu p9)
    let p11 := fun hu => cl396 p10 hu
    let p12 := of_not_ne (fun hu => cl142 p8 p11 hu)
    let p13 := fun hu => cl358 hu p12
    let p14 := fun hu => cl387 hu p10
    let p15 := fun hu => cl369 hu p10
    let p16 := fun hu => cl330 hu p10
    let p17 := fun hu => cl318 hu p10
    let p18 := fun hu => cl258 hu p10
    let p19 := fun hu => cl305 hu p7
    let p20 := fun hu => cl743 hu
    let p21 := of_not_ne (fun hu => cl50 p19 p20 hu)
    let p22 := fun hu => cl301 p21 hu
    let p23 := fun hu => cl121 hu a0
    let p24 := fun hu => cl750 p13 hu p14 p15 p16 p17 p18 p22 a2 p23
    let p25 := fun hu => cl774 hu p24 p22 p10 a0
    let p26 := fun hu => cl255 hu p10
    let p27 := of_not_ne (fun hu => cl775 p25 hu p22 p15 p26 p2)
    let p28 := fun hu => cl348 hu p10
    let p29 := fun hu => cl404 hu p7
    let p30 := of_not_ne (fun hu => cl134 p29 p24 hu)
    let p31 := fun hu => cl292 hu p30
    cl424 p27 p28 p31
  have cl780 : col 31 = 1 → col 29 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl369 hu a0
    let p1 := fun hu => cl779 hu a1 a2
    let p2 := of_not_ne (fun hu => cl118 a1 hu p1)
    let p3 := fun hu => cl381 hu p2
    let p4 := fun hu => cl436 hu p3 a1 a2
    let p5 := fun hu => cl743 hu
    let p6 := fun hu => cl336 hu p2
    let p7 := of_not_ne (fun hu => cl70 hu p6 a2)
    let p8 := fun hu => cl338 p7 hu
    let p9 := fun hu => cl393 a0 hu
    let p10 := of_not_ne (fun hu => cl130 p8 p9 hu)
    let p11 := fun hu => cl313 hu p10
    let p12 := fun hu => cl431 hu p4 p5 p11
    let p13 := fun hu => cl749 hu p0 p12 p4 p3
    let p14 := fun hu => cl755 hu p13 p12
    let p15 := fun hu => cl387 hu a0
    let p16 := fun hu => cl384 hu p2
    let p17 := fun hu => cl372 hu a0
    let p18 := fun hu => cl198 hu a0
    let p19 := fun hu => cl129 a0 hu
    let p20 := of_not_ne (fun hu => cl493 p2 p17 p18 a2 p19 hu)
    let p21 := fun hu => cl187 p20 hu
    let p22 := of_not_ne (fun hu => cl106 hu p16 p21)
    let p23 := fun hu => cl173 hu p22
    let p24 := of_not_ne (fun hu => cl716 p23 hu)
    let p25 := fun hu => cl178 p24 hu
    let p26 := of_not_ne (fun hu => cl110 hu p15 p25)
    let p27 := fun hu => cl275 hu p26
    let p28 := of_not_ne (fun hu => cl718 p27 hu)
    let p29 := fun hu => cl280 p28 hu
    let p30 := of_not_ne (fun hu => cl721 hu p29)
    let p31 := fun hu => cl294 hu p30
    let p32 := fun hu => cl330 hu a0
    let p33 := of_not_ne (fun hu => cl730 p28 hu p32)
    let p34 := fun hu => cl355 p33 hu
    let p35 := fun hu => cl255 hu a0
    let p36 := of_not_ne (fun hu => cl756 hu p14 p31 p34 p13 p35)
    let p37 := fun hu => cl378 hu p36
    let p38 := of_not_ne (fun hu => cl98 hu p37 p14)
    let p39 := fun hu => cl299 hu p38
    let p40 := fun hu => cl396 a0 hu
    let p41 := fun hu => cl358 p33 hu
    let p42 := of_not_ne (fun hu => cl142 hu p40 p41)
    let p43 := fun hu => cl407 p42 hu
    let p44 := fun hu => cl405 p36 hu
    let p45 := of_not_ne (fun hu => cl154 p43 p44 hu)
    let p46 := fun hu => cl307 hu p45
    cl50 p39 p5 p46
  have cl781 : col 33 = 1 → col 38 ≠ 0 → col 24 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl378 hu a0
    let p1 := of_not_ne (fun hu => cl98 hu p0 a2)
    let p2 := fun hu => cl299 hu p1
    let p3 := fun hu => cl743 hu
    let p4 := fun hu => cl405 a0 hu
    let p5 := of_not_ne (fun hu => cl154 a1 p4 hu)
    let p6 := fun hu => cl307 hu p5
    cl50 p2 p3 p6
  have cl784 : col 6 = 0 → col 22 ≠ 1 → col 24 ≠ 2 → col 31 ≠ 1 → col 36 ≠ 0 → col 21 ≠ 0 → col 26 ≠ 1 → col 25 ≠ 1 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl242 a0 hu
    let p1 := of_not_ne (fun hu => cl90 p0 a1 hu)
    let p2 := fun hu => cl370 p1 hu
    let p3 := of_not_ne (fun hu => cl126 hu a3 p2)
    let p4 := fun hu => cl257 hu p3
    let p5 := fun hu => cl371 hu p3
    let p6 := of_not_ne (fun hu => cl749 a0 a1 hu a5 a7)
    let p7 := fun hu => cl725 a3 hu
    let p8 := of_not_ne (fun hu => cl431 p6 a5 p7 hu)
    let p9 := fun hu => cl56 hu p8
    let p10 := fun hu => cl401 p3 hu
    let p11 := fun hu => cl316 p8 hu
    let p12 := of_not_ne (fun hu => cl158 p10 hu p11)
    let p13 := fun hu => cl411 hu p12
    let p14 := fun hu => cl57 hu p8
    let p15 := of_not_ne (fun hu => cl595 p9 p7 a2 p13 p14 p11 hu)
    let p16 := fun hu => cl290 hu p15
    let p17 := fun hu => cl395 p3 hu
    let p18 := of_not_ne (fun hu => cl526 p15 p13 p17 hu)
    let p19 := fun hu => cl361 p18 hu
    let p20 := of_not_ne (fun hu => cl721 hu p19)
    let p21 := fun hu => cl294 hu p20
    let p22 := of_not_ne (fun hu => cl46 p16 p21 hu)
    let p23 := fun hu => cl289 p22 hu
    let p24 := of_not_ne (fun hu => cl719 hu p23)
    let p25 := fun hu => cl351 p24 hu
    let p26 := of_not_ne (fun hu => cl94 p5 p25 hu)
    let p27 := fun hu => cl376 p26 hu
    let p28 := of_not_ne (fun hu => cl720 hu p27)
    let p29 := fun hu => cl197 hu p3
    let p30 := of_not_ne (fun hu => cl465 p28 a8 p29 hu)
    let p31 := fun hu => cl187 p30 hu
    let p32 := of_not_ne (fun hu => cl106 hu a6 p31)
    let p33 := fun hu => cl230 hu p32
    let p34 := fun hu => cl265 hu p1
    let p35 := fun hu => cl317 hu p3
    let p36 := fun hu => cl724 hu p28 p34 a4 p35 p4 p29
    let p37 := of_not_ne (fun hu => cl38 hu p36 p34)
    let p38 := fun hu => cl266 p37 hu
    let p39 := of_not_ne (fun hu => cl102 p38 a7 hu)
    let p40 := fun hu => cl229 hu p39
    let p41 := of_not_ne (fun hu => cl18 p33 hu p40)
    let p42 := fun hu => cl222 p41 hu
    let p43 := fun hu => cl173 hu p32
    let p44 := of_not_ne (fun hu => cl716 p43 hu)
    let p45 := fun hu => cl172 p44 hu
    cl34 p4 p42 p45
  have cl785 : col 31 = 0 → col 6 ≠ 0 → col 22 ≠ 1 → col 24 ≠ 2 → col 36 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl371 hu a0
    let p1 := fun hu => cl347 hu a0
    let p2 := fun hu => cl368 hu a0
    let p3 := of_not_ne (fun hu => cl90 p2 a2 hu)
    let p4 := fun hu => cl244 hu p3
    let p5 := of_not_ne (fun hu => cl26 a1 hu p4)
    let p6 := fun hu => cl254 hu a0
    let p7 := of_not_ne (fun hu => cl433 p5 hu p6 a3)
    let p8 := fun hu => cl321 p7 hu
    let p9 := of_not_ne (fun hu => cl74 p1 p8 hu)
    let p10 := fun hu => cl346 p9 hu
    let p11 := of_not_ne (fun hu => cl719 hu p10)
    let p12 := fun hu => cl351 p11 hu
    let p13 := of_not_ne (fun hu => cl94 p0 p12 hu)
    let p14 := fun hu => cl265 hu p3
    let p15 := fun hu => cl63 hu p7
    let p16 := fun hu => cl240 p5 hu
    let p17 := of_not_ne (fun hu => cl775 p14 p15 a3 a2 p16 hu)
    let p18 := fun hu => cl317 hu a0
    let p19 := fun hu => cl257 hu a0
    let p20 := fun hu => cl197 hu a0
    let p21 := fun hu => cl724 p17 hu p14 a4 p18 p19 p20
    let p22 := of_not_ne (fun hu => cl720 p21 hu)
    cl376 p13 p22
  have cl786 : col 22 ≠ 1 → col 24 ≠ 2 → col 31 ≠ 1 → col 36 ≠ 0 → col 21 ≠ 0 → col 29 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl384 hu a5
    let p1 := fun hu => cl381 hu a5
    let p2 := fun hu => cl234 hu a5
    let p3 := fun hu => cl784 hu a0 a1 a2 a3 a4 p0 p1 p2
    let p4 := fun hu => cl785 hu p3 a0 a1 a3
    let p5 := of_not_ne (fun hu => cl126 p4 a2 hu)
    let p6 := of_not_ne (fun hu => cl705 a5 hu p5 a2)
    let p7 := fun hu => cl370 hu p5
    let p8 := of_not_ne (fun hu => cl90 hu a0 p7)
    cl263 p6 p8
  have cl787 : col 9 = 0 → col 6 ≠ 0 → col 22 ≠ 2 → col 21 ≠ 0 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl40 a0 hu
    let p1 := fun hu => cl432 hu p0 a3 a4
    cl519 a0 a2 p1 a1
  have cl788 : col 6 ≠ 0 → col 24 ≠ 2 → col 29 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl780 hu a2 a3
    let p1 := fun hu => cl779 hu a2 a3
    let p2 := of_not_ne (fun hu => cl118 a2 hu p1)
    let p3 := fun hu => cl336 hu p2
    let p4 := of_not_ne (fun hu => cl70 hu p3 a3)
    let p5 := fun hu => cl341 p4 hu
    let p6 := fun hu => cl381 hu p2
    let p7 := fun hu => cl436 hu p6 a2 a3
    let p8 := of_not_ne (fun hu => cl786 hu a1 p0 p5 p7 p2)
    let p9 := fun hu => cl243 hu p8
    let p10 := of_not_ne (fun hu => cl26 a0 p9 hu)
    let p11 := fun hu => cl250 p10 hu
    let p12 := fun hu => cl93 p8 hu
    let p13 := fun hu => cl787 hu a0 p12 p7 p6
    let p14 := fun hu => cl705 p2 p13 hu p0
    let p15 := of_not_ne (fun hu => cl126 hu p0 p14)
    let p16 := fun hu => cl264 hu p8
    let p17 := of_not_ne (fun hu => cl38 p13 p16 hu)
    let p18 := fun hu => cl317 hu p15
    let p19 := of_not_ne (fun hu => cl434 p17 p6 hu p18)
    let p20 := fun hu => cl21 hu p19
    let p21 := fun hu => cl268 p17 hu
    let p22 := of_not_ne (fun hu => cl467 p17 hu p6 p18 p1)
    let p23 := of_not_ne (fun hu => cl737 p22 p1 hu)
    let p24 := fun hu => cl24 p23 hu
    let p25 := of_not_ne (fun hu => cl771 p15 hu p16 p20 p21 p24 a3)
    let p26 := fun hu => cl309 hu p25
    let p27 := fun hu => cl338 p4 hu
    let p28 := fun hu => cl612 hu p11 a3 p26 p27
    let p29 := fun hu => cl743 hu
    let p30 := of_not_ne (fun hu => cl50 p28 p29 hu)
    let p31 := fun hu => cl307 p30 hu
    let p32 := of_not_ne (fun hu => cl745 hu p31 a1 p12 p15)
    let p33 := fun hu => cl345 p32 hu
    let p34 := fun hu => cl371 hu p15
    let p35 := fun hu => cl197 hu p15
    let p36 := fun hu => cl766 hu p35 p24
    let p37 := of_not_ne (fun hu => cl720 hu p36)
    let p38 := fun hu => cl375 hu p37
    let p39 := of_not_ne (fun hu => cl94 p34 p38 hu)
    let p40 := fun hu => cl352 hu p39
    cl719 p33 p40
  have cl789 : col 9 = 2 → col 31 = 0 → col 24 ≠ 2 → col 29 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl788 hu a2 a3 a4)
    let p1 := fun hu => cl248 p0 hu
    let p2 := fun hu => cl271 a0 hu
    let p3 := of_not_ne (fun hu => cl122 p1 hu p2)
    let p4 := fun hu => cl366 hu p3
    let p5 := fun hu => cl41 hu a0
    let p6 := fun hu => cl317 hu a1
    let p7 := fun hu => cl262 a0 hu
    let p8 := of_not_ne (fun hu => cl58 p6 hu p7)
    let p9 := fun hu => cl225 hu p8
    let p10 := fun hu => cl268 a0 hu
    let p11 := fun hu => cl779 hu a3 a4
    let p12 := of_not_ne (fun hu => cl118 a3 hu p11)
    let p13 := fun hu => cl381 hu p12
    let p14 := of_not_ne (fun hu => cl467 a0 hu p13 p6 p11)
    let p15 := of_not_ne (fun hu => cl737 p14 p11 hu)
    let p16 := fun hu => cl24 p15 hu
    cl771 a1 p4 p5 p9 p10 p16 a4
  have cl790 : col 31 = 0 → col 24 ≠ 2 → col 29 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl257 hu a0
    let p1 := fun hu => cl779 hu a2 a3
    let p2 := of_not_ne (fun hu => cl118 a2 hu p1)
    let p3 := fun hu => cl384 hu p2
    let p4 := fun hu => cl371 hu a0
    let p5 := of_not_ne (fun hu => cl788 hu a1 a2 a3)
    let p6 := fun hu => cl248 p5 hu
    let p7 := fun hu => cl789 hu a0 a1 a2 a3
    let p8 := fun hu => cl381 hu p2
    let p9 := fun hu => cl436 hu p8 a2 a3
    let p10 := fun hu => cl432 hu p7 p9 p8
    let p11 := of_not_ne (fun hu => cl122 p6 p10 hu)
    let p12 := fun hu => cl127 a0 hu
    let p13 := fun hu => cl725 p12 hu
    let p14 := of_not_ne (fun hu => cl431 p11 p9 p13 hu)
    let p15 := fun hu => cl56 hu p14
    let p16 := fun hu => cl401 a0 hu
    let p17 := fun hu => cl316 p14 hu
    let p18 := of_not_ne (fun hu => cl158 p16 hu p17)
    let p19 := fun hu => cl411 hu p18
    let p20 := fun hu => cl57 hu p14
    let p21 := of_not_ne (fun hu => cl595 p15 p13 a1 p19 p20 p17 hu)
    let p22 := fun hu => cl290 hu p21
    let p23 := fun hu => cl395 a0 hu
    let p24 := of_not_ne (fun hu => cl526 p21 p19 p23 hu)
    let p25 := fun hu => cl361 p24 hu
    let p26 := of_not_ne (fun hu => cl721 hu p25)
    let p27 := fun hu => cl294 hu p26
    let p28 := of_not_ne (fun hu => cl46 p22 p27 hu)
    let p29 := fun hu => cl289 p28 hu
    let p30 := of_not_ne (fun hu => cl719 hu p29)
    let p31 := fun hu => cl351 p30 hu
    let p32 := of_not_ne (fun hu => cl94 p4 p31 hu)
    let p33 := fun hu => cl376 p32 hu
    let p34 := of_not_ne (fun hu => cl720 hu p33)
    let p35 := fun hu => cl234 hu p2
    let p36 := fun hu => cl197 hu a0
    let p37 := of_not_ne (fun hu => cl465 p34 p35 p36 hu)
    let p38 := fun hu => cl187 p37 hu
    let p39 := of_not_ne (fun hu => cl106 hu p3 p38)
    let p40 := fun hu => cl230 hu p39
    let p41 := fun hu => cl398 a0 hu
    let p42 := of_not_ne (fun hu => cl784 p5 hu a1 p12 p41 p9 p3 p8 p35)
    let p43 := fun hu => cl264 hu p42
    let p44 := of_not_ne (fun hu => cl38 hu p43 p7)
    let p45 := fun hu => cl266 p44 hu
    let p46 := of_not_ne (fun hu => cl102 p45 p8 hu)
    let p47 := fun hu => cl229 hu p46
    let p48 := of_not_ne (fun hu => cl18 p40 hu p47)
    let p49 := fun hu => cl222 p48 hu
    let p50 := fun hu => cl173 hu p39
    let p51 := of_not_ne (fun hu => cl716 p50 hu)
    let p52 := fun hu => cl172 p51 hu
    cl34 p0 p49 p52
  have cl791 : col 24 ≠ 2 → col 29 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl779 hu a1 a2
    let p1 := of_not_ne (fun hu => cl118 a1 hu p0)
    let p2 := fun hu => cl234 hu p1
    let p3 := fun hu => cl790 hu a0 a1 a2
    let p4 := fun hu => cl780 hu a1 a2
    let p5 := of_not_ne (fun hu => cl126 p3 p4 hu)
    let p6 := fun hu => cl199 hu p5
    let p7 := fun hu => cl704 hu p2 p6
    let p8 := of_not_ne (fun hu => cl717 hu p7)
    let p9 := fun hu => cl185 p8 hu
    let p10 := fun hu => cl384 hu p1
    let p11 := of_not_ne (fun hu => cl788 hu a0 a1 a2)
    let p12 := fun hu => cl27 p11 hu
    let p13 := fun hu => cl242 p11 hu
    let p14 := of_not_ne (fun hu => cl705 p1 hu p5 p4)
    let p15 := fun hu => cl260 p14 hu
    let p16 := fun hu => cl743 hu
    let p17 := of_not_ne (fun hu => cl676 p5 p16 p12 hu)
    let p18 := fun hu => cl56 p17 hu
    let p19 := fun hu => cl435 hu p12 a1 p13 p15 a2 p16 p18
    cl106 p9 p10 p19
  have cl792 : col 31 = 2 → col 13 ≠ 0 → col 31 ≠ 1 → col 21 ≠ 0 → col 29 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl705 a4 hu a0 a2)
    let p1 := fun hu => cl370 hu a0
    let p2 := fun hu => cl381 hu a4
    let p3 := of_not_ne (fun hu => cl787 p0 hu p1 a3 p2)
    let p4 := fun hu => cl239 p3 hu
    let p5 := fun hu => cl641 a0 hu p4
    let p6 := fun hu => cl260 p0 hu
    let p7 := fun hu => cl725 a2 hu
    cl671 p5 p6 a0 p7 a1
  have cl793 : col 9 = 0 → col 31 = 0 → col 24 = 2 → col 21 ≠ 0 → col 26 ≠ 1 → col 25 ≠ 1 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl257 hu a1
    let p1 := fun hu => cl371 hu a1
    let p2 := fun hu => cl401 a1 hu
    let p3 := fun hu => cl269 a0 hu
    let p4 := fun hu => cl40 a0 hu
    let p5 := fun hu => cl432 hu p4 a3 a5
    let p6 := of_not_ne (fun hu => cl122 p3 p5 hu)
    let p7 := fun hu => cl127 a1 hu
    let p8 := fun hu => cl725 p7 hu
    let p9 := of_not_ne (fun hu => cl431 p6 a3 p8 hu)
    let p10 := fun hu => cl316 p9 hu
    let p11 := of_not_ne (fun hu => cl158 p2 hu p10)
    let p12 := fun hu => cl411 hu p11
    let p13 := fun hu => cl700 hu a2 a1 p12
    let p14 := of_not_ne (fun hu => cl719 hu p13)
    let p15 := fun hu => cl351 p14 hu
    let p16 := of_not_ne (fun hu => cl94 p1 p15 hu)
    let p17 := fun hu => cl376 p16 hu
    let p18 := of_not_ne (fun hu => cl720 hu p17)
    let p19 := fun hu => cl197 hu a1
    let p20 := of_not_ne (fun hu => cl465 p18 a6 p19 hu)
    let p21 := fun hu => cl187 p20 hu
    let p22 := of_not_ne (fun hu => cl106 hu a4 p21)
    let p23 := fun hu => cl230 hu p22
    let p24 := fun hu => cl266 a0 hu
    let p25 := of_not_ne (fun hu => cl102 p24 a5 hu)
    let p26 := fun hu => cl229 hu p25
    let p27 := of_not_ne (fun hu => cl18 p23 hu p26)
    let p28 := fun hu => cl222 p27 hu
    let p29 := fun hu => cl173 hu p22
    let p30 := of_not_ne (fun hu => cl716 p29 hu)
    let p31 := fun hu => cl172 p30 hu
    cl34 p0 p28 p31
  have cl794 : col 9 ≠ 2 → col 9 ≠ 0 → col 31 = 0 → col 24 = 2 → col 36 ≠ 0 → col 21 ≠ 0 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl371 hu a2
    let p1 := of_not_ne (fun hu => cl38 a1 hu a0)
    let p2 := fun hu => cl317 hu a2
    let p3 := fun hu => cl257 hu a2
    let p4 := fun hu => cl197 hu a2
    let p5 := fun hu => cl724 p1 hu a0 a4 p2 p3 p4
    let p6 := of_not_ne (fun hu => cl720 p5 hu)
    let p7 := fun hu => cl376 hu p6
    let p8 := of_not_ne (fun hu => cl94 p0 hu p7)
    let p9 := fun hu => cl351 hu p8
    let p10 := of_not_ne (fun hu => cl719 p9 hu)
    let p11 := fun hu => cl401 a2 hu
    let p12 := fun hu => cl127 a2 hu
    let p13 := fun hu => cl725 p12 hu
    let p14 := fun hu => cl301 hu a3
    let p15 := of_not_ne (fun hu => cl50 hu p13 p14)
    let p16 := fun hu => cl302 p15 hu
    let p17 := fun hu => cl270 p1 hu
    let p18 := of_not_ne (fun hu => cl122 p16 p17 hu)
    let p19 := of_not_ne (fun hu => cl431 p18 a5 p13 hu)
    let p20 := fun hu => cl316 p19 hu
    let p21 := of_not_ne (fun hu => cl158 p11 hu p20)
    let p22 := fun hu => cl411 hu p21
    cl700 p10 a3 a2 p22
  have cl795 : col 29 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl780 hu a0 a1
    let p1 := fun hu => cl743 hu
    let p2 := of_not_ne (fun hu => cl791 hu a0 a1)
    let p3 := fun hu => cl301 hu p2
    let p4 := of_not_ne (fun hu => cl50 hu p1 p3)
    let p5 := fun hu => cl296 p4 hu
    let p6 := fun hu => cl779 hu a0 a1
    let p7 := of_not_ne (fun hu => cl118 a0 hu p6)
    let p8 := fun hu => cl381 hu p7
    let p9 := fun hu => cl436 hu p8 a0 a1
    let p10 := fun hu => cl792 hu p5 p0 p9 p7
    let p11 := of_not_ne (fun hu => cl126 hu p0 p10)
    let p12 := fun hu => cl384 hu p7
    let p13 := fun hu => cl234 hu p7
    let p14 := fun hu => cl793 hu p11 p2 p9 p12 p8 p13
    let p15 := fun hu => cl336 hu p7
    let p16 := of_not_ne (fun hu => cl70 hu p15 a1)
    let p17 := fun hu => cl341 p16 hu
    let p18 := of_not_ne (fun hu => cl794 hu p14 p11 p2 p17 p9 p8)
    let p19 := fun hu => cl271 p18 hu
    let p20 := fun hu => cl338 p16 hu
    let p21 := of_not_ne (fun hu => cl612 p4 p19 a1 hu p20)
    let p22 := fun hu => cl309 p21 hu
    let p23 := fun hu => cl41 hu p18
    let p24 := fun hu => cl317 hu p11
    let p25 := of_not_ne (fun hu => cl434 p18 p8 hu p24)
    let p26 := fun hu => cl21 hu p25
    let p27 := fun hu => cl268 p18 hu
    let p28 := of_not_ne (fun hu => cl467 p18 hu p8 p24 p6)
    let p29 := of_not_ne (fun hu => cl737 p28 p6 hu)
    let p30 := fun hu => cl24 p29 hu
    cl771 p11 p22 p23 p26 p27 p30 a1
  have cl796 : col 31 = 0 → col 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl795 hu a1)
    let p1 := fun hu => cl335 hu p0
    let p2 := of_not_ne (fun hu => cl70 p1 hu a1)
    let p3 := fun hu => cl333 p2 hu
    let p4 := fun hu => cl120 p0 hu
    let p5 := fun hu => cl119 p0 hu
    let p6 := fun hu => cl398 a0 hu
    let p7 := of_not_ne (fun hu => cl484 p0 hu p6 a1)
    let p8 := fun hu => cl25 p7 hu
    let p9 := of_not_ne (fun hu => cl722 p4 p5 hu p8 p6)
    let p10 := fun hu => cl267 hu p9
    let p11 := fun hu => cl228 hu p9
    let p12 := fun hu => cl105 p9 hu
    cl771 a0 p3 p10 p11 p12 p8 a1
  have cl797 : col 31 = 2 → col 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl795 hu a1)
    let p1 := fun hu => cl335 hu p0
    let p2 := of_not_ne (fun hu => cl70 p1 hu a1)
    let p3 := fun hu => cl120 p0 hu
    let p4 := fun hu => cl119 p0 hu
    let p5 := fun hu => cl689 hu p3 p4 a1
    let p6 := fun hu => cl394 a0 hu
    let p7 := of_not_ne (fun hu => cl521 p2 p5 p6 hu)
    let p8 := fun hu => cl55 hu p7
    let p9 := fun hu => cl129 hu a0
    let p10 := fun hu => cl725 p9 hu
    let p11 := fun hu => cl403 a0 hu
    let p12 := fun hu => cl570 hu p8 p10 p11
    let p13 := of_not_ne (fun hu => cl676 a0 p10 hu p8)
    let p14 := fun hu => cl27 hu p13
    let p15 := fun hu => cl333 p2 hu
    let p16 := of_not_ne (fun hu => cl86 p5 p15 hu)
    let p17 := fun hu => cl367 p16 hu
    let p18 := fun hu => cl755 hu p14 p17
    let p19 := fun hu => cl781 hu p12 p18
    let p20 := of_not_ne (fun hu => cl674 p19 hu p12 a0)
    let p21 := fun hu => cl240 p13 hu
    cl752 p20 p19 p18 p14 p21
  have cl798 : col 17 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl796 hu a0
    let p1 := fun hu => cl797 hu a0
    let p2 := of_not_ne (fun hu => cl126 p0 hu p1)
    let p3 := of_not_ne (fun hu => cl795 hu a0)
    let p4 := fun hu => cl120 p3 hu
    let p5 := fun hu => cl119 p3 hu
    let p6 := of_not_ne (fun hu => cl696 p2 hu p4 p5 a0)
    let p7 := fun hu => cl246 p6 hu
    let p8 := fun hu => cl27 hu p6
    let p9 := fun hu => cl689 hu p4 p5 a0
    let p10 := fun hu => cl335 hu p3
    let p11 := of_not_ne (fun hu => cl70 p10 hu a0)
    let p12 := fun hu => cl333 p11 hu
    let p13 := of_not_ne (fun hu => cl86 p9 p12 hu)
    let p14 := fun hu => cl367 p13 hu
    let p15 := fun hu => cl755 hu p8 p14
    let p16 := of_not_ne (fun hu => cl98 hu p7 p15)
    let p17 := fun hu => cl776 hu p15 p2 p5 a0
    let p18 := fun hu => cl743 hu
    let p19 := fun hu => cl691 hu p18 p2 p4 p5 a0
    let p20 := of_not_ne (fun hu => cl134 hu p17 p19)
    cl377 p16 p20
  have cl801 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl334 hu a0
    cl798 p0
  have cl802 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl120 hu a0
    let p1 := fun hu => cl337 hu a0
    cl795 p0 p1
  have cl803 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl340 hu a0
    cl798 p0
  have cl804 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl343 hu a0
    cl798 p0
  have cl805 : col 6 = 1 → col 30 ≠ 2 → col 24 ≠ 2 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl249 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu p0 a1)
    let p2 := fun hu => cl365 hu p1
    let p3 := fun hu => cl801 hu
    let p4 := of_not_ne (fun hu => cl86 p2 hu p3)
    let p5 := fun hu => cl309 hu p4
    let p6 := fun hu => cl246 a0 hu
    let p7 := of_not_ne (fun hu => cl98 hu p6 a2)
    let p8 := fun hu => cl299 hu p7
    let p9 := fun hu => cl743 hu
    let p10 := of_not_ne (fun hu => cl50 p8 p9 hu)
    let p11 := fun hu => cl298 p10 hu
    cl54 a3 p5 p11
  have cl806 : col 21 = 1 → col 30 ≠ 2 → col 13 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl366 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu p0 a1)
    let p2 := fun hu => cl302 hu p1
    let p3 := fun hu => cl743 hu
    let p4 := fun hu => cl309 hu a0
    let p5 := of_not_ne (fun hu => cl54 a2 p4 hu)
    let p6 := fun hu => cl298 hu p5
    cl50 p2 p3 p6
  have cl807 : col 6 ≠ 0 → col 33 ≠ 1 → col 30 ≠ 2 → col 24 ≠ 2 → col 31 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl387 hu a4
    let p1 := fun hu => cl393 a4 hu
    let p2 := fun hu => cl803 hu
    let p3 := of_not_ne (fun hu => cl130 hu p1 p2)
    let p4 := fun hu => cl311 hu p3
    let p5 := fun hu => cl806 hu a2 p4
    let p6 := fun hu => cl801 hu
    let p7 := of_not_ne (fun hu => cl86 hu p5 p6)
    let p8 := fun hu => cl365 p7 hu
    let p9 := of_not_ne (fun hu => cl122 p8 hu a2)
    let p10 := fun hu => cl270 hu p9
    let p11 := fun hu => cl743 hu
    let p12 := fun hu => cl348 hu a4
    let p13 := fun hu => cl255 hu a4
    let p14 := fun hu => cl752 hu a1 a3 a0 p13
    let p15 := fun hu => cl424 hu p12 p14
    let p16 := fun hu => cl369 hu a4
    let p17 := of_not_ne (fun hu => cl469 hu p10 p8 a3 p11 p15 p16 p13)
    let p18 := fun hu => cl362 p7 hu
    let p19 := fun hu => cl318 hu a4
    let p20 := of_not_ne (fun hu => cl456 p17 p18 hu p19)
    let p21 := fun hu => cl802 hu
    let p22 := fun hu => cl399 a4 hu
    let p23 := fun hu => cl804 hu
    let p24 := of_not_ne (fun hu => cl146 hu p22 p23)
    let p25 := fun hu => cl236 hu p24
    let p26 := fun hu => cl737 hu p21 p25
    let p27 := fun hu => cl258 hu a4
    let p28 := of_not_ne (fun hu => cl426 p20 p26 p27 hu)
    let p29 := fun hu => cl178 p28 hu
    let p30 := of_not_ne (fun hu => cl110 hu p0 p29)
    let p31 := fun hu => cl275 hu p30
    let p32 := of_not_ne (fun hu => cl718 p31 hu)
    let p33 := fun hu => cl330 hu a4
    let p34 := of_not_ne (fun hu => cl730 p32 hu p33)
    let p35 := fun hu => cl355 p34 hu
    let p36 := of_not_ne (fun hu => cl756 a1 a3 hu p35 a0 p13)
    let p37 := fun hu => cl280 p32 hu
    let p38 := of_not_ne (fun hu => cl721 hu p37)
    cl294 p36 p38
  have cl809 : col 6 = 0 → col 30 ≠ 2 → col 24 ≠ 2 → col 31 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl743 hu
    let p1 := fun hu => cl248 a0 hu
    let p2 := of_not_ne (fun hu => cl122 p1 hu a1)
    let p3 := fun hu => cl270 hu p2
    let p4 := fun hu => cl242 a0 hu
    let p5 := fun hu => cl369 hu a3
    let p6 := of_not_ne (fun hu => cl90 p4 p5 hu)
    let p7 := fun hu => cl265 hu p6
    let p8 := of_not_ne (fun hu => cl565 a3 a2 p0 p3 p1 p7 hu)
    let p9 := fun hu => cl295 p8 hu
    let p10 := of_not_ne (fun hu => cl721 hu p9)
    let p11 := fun hu => cl245 a0 hu
    let p12 := of_not_ne (fun hu => cl98 p11 hu a2)
    let p13 := fun hu => cl324 hu p12
    let p14 := fun hu => cl378 p12 hu
    let p15 := fun hu => cl292 p8 hu
    let p16 := of_not_ne (fun hu => cl134 hu p14 p15)
    let p17 := fun hu => cl353 hu p16
    let p18 := fun hu => cl48 hu p8
    let p19 := fun hu => cl255 hu a3
    let p20 := fun hu => cl404 p16 hu
    let p21 := fun hu => cl129 a3 hu
    let p22 := fun hu => cl27 a0 hu
    let p23 := fun hu => cl393 a3 hu
    let p24 := fun hu => cl803 hu
    let p25 := of_not_ne (fun hu => cl130 hu p23 p24)
    let p26 := fun hu => cl311 hu p25
    let p27 := fun hu => cl802 hu
    let p28 := fun hu => cl399 a3 hu
    let p29 := fun hu => cl804 hu
    let p30 := of_not_ne (fun hu => cl146 hu p28 p29)
    let p31 := fun hu => cl236 hu p30
    let p32 := fun hu => cl737 hu p27 p31
    cl684 p10 p13 p17 p18 p19 p20 p21 p3 p22 p26 p23 p32 p27
  have cl810 : col 30 ≠ 2 → col 24 ≠ 2 → col 31 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl809 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl807 p0 hu a0 a1 a2)
    let p2 := of_not_ne (fun hu => cl781 p1 hu a1)
    let p3 := fun hu => cl407 hu p2
    let p4 := fun hu => cl396 a2 hu
    let p5 := of_not_ne (fun hu => cl142 p3 p4 hu)
    let p6 := fun hu => cl358 hu p5
    let p7 := fun hu => cl330 hu a2
    let p8 := fun hu => cl730 hu p6 p7
    let p9 := of_not_ne (fun hu => cl718 hu p8)
    let p10 := fun hu => cl387 hu a2
    let p11 := fun hu => cl378 hu p1
    let p12 := of_not_ne (fun hu => cl98 hu p11 a1)
    let p13 := fun hu => cl393 a2 hu
    let p14 := fun hu => cl803 hu
    let p15 := of_not_ne (fun hu => cl130 hu p13 p14)
    let p16 := fun hu => cl311 hu p15
    let p17 := fun hu => cl806 hu a0 p16
    let p18 := fun hu => cl801 hu
    let p19 := of_not_ne (fun hu => cl86 hu p17 p18)
    let p20 := fun hu => cl365 p19 hu
    let p21 := fun hu => cl369 hu a2
    let p22 := fun hu => cl743 hu
    let p23 := of_not_ne (fun hu => cl454 p12 hu p20 p21 p22)
    let p24 := fun hu => cl362 p19 hu
    let p25 := fun hu => cl318 hu a2
    let p26 := of_not_ne (fun hu => cl456 p23 p24 hu p25)
    let p27 := fun hu => cl802 hu
    let p28 := fun hu => cl399 a2 hu
    let p29 := fun hu => cl804 hu
    let p30 := of_not_ne (fun hu => cl146 hu p28 p29)
    let p31 := fun hu => cl236 hu p30
    let p32 := fun hu => cl737 hu p27 p31
    let p33 := fun hu => cl258 hu a2
    let p34 := of_not_ne (fun hu => cl426 p26 p32 p33 hu)
    let p35 := fun hu => cl178 p34 hu
    let p36 := of_not_ne (fun hu => cl110 hu p10 p35)
    cl275 p9 p36
  have cl811 : col 24 ≠ 2 → col 31 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl810 hu a0 a1)
    let p1 := fun hu => cl271 hu p0
    let p2 := fun hu => cl124 hu p0
    let p3 := fun hu => cl369 hu a1
    let p4 := fun hu => cl743 hu
    let p5 := fun hu => cl454 hu p1 p2 p3 p4
    let p6 := of_not_ne (fun hu => cl98 p5 hu a0)
    let p7 := fun hu => cl378 p6 hu
    let p8 := fun hu => cl250 hu p0
    let p9 := fun hu => cl255 hu a1
    let p10 := of_not_ne (fun hu => cl443 p6 p8 hu p9)
    let p11 := fun hu => cl348 hu a1
    let p12 := of_not_ne (fun hu => cl424 p10 p11 hu)
    let p13 := fun hu => cl292 p12 hu
    let p14 := of_not_ne (fun hu => cl134 hu p7 p13)
    let p15 := fun hu => cl353 hu p14
    let p16 := fun hu => cl295 p12 hu
    let p17 := of_not_ne (fun hu => cl721 hu p16)
    let p18 := fun hu => cl360 hu p17
    let p19 := of_not_ne (fun hu => cl82 p15 p18 hu)
    let p20 := fun hu => cl328 hu p19
    let p21 := fun hu => cl324 hu p6
    let p22 := fun hu => cl284 hu p10
    let p23 := fun hu => cl304 hu p0
    let p24 := of_not_ne (fun hu => cl50 hu p4 p23)
    let p25 := fun hu => cl305 p24 hu
    let p26 := fun hu => cl129 a1 hu
    let p27 := fun hu => cl246 hu p6
    let p28 := fun hu => cl393 a1 hu
    let p29 := fun hu => cl803 hu
    let p30 := of_not_ne (fun hu => cl130 hu p28 p29)
    let p31 := fun hu => cl311 hu p30
    let p32 := fun hu => cl802 hu
    let p33 := fun hu => cl399 a1 hu
    let p34 := fun hu => cl804 hu
    let p35 := of_not_ne (fun hu => cl146 hu p33 p34)
    let p36 := fun hu => cl236 hu p35
    let p37 := fun hu => cl737 hu p32 p36
    let p38 := of_not_ne (fun hu => cl684 p17 p21 p15 p22 p9 p25 p26 hu p27 p31 p28 p37 p32)
    let p39 := fun hu => cl267 p38 hu
    cl663 a1 p20 p39 p37 p32
  have cl812 : col 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl811 hu a0)
    let p1 := fun hu => cl743 hu
    let p2 := fun hu => cl301 hu p0
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl305 p3 hu
    let p5 := of_not_ne (fun hu => cl644 a0 hu p0 p4)
    let p6 := fun hu => cl328 hu p5
    let p7 := fun hu => cl802 hu
    let p8 := fun hu => cl399 a0 hu
    let p9 := fun hu => cl804 hu
    let p10 := of_not_ne (fun hu => cl146 hu p8 p9)
    let p11 := fun hu => cl236 hu p10
    let p12 := fun hu => cl737 hu p7 p11
    let p13 := of_not_ne (fun hu => cl665 a0 p0 p4 hu p12 p7)
    let p14 := fun hu => cl228 hu p13
    let p15 := of_not_ne (fun hu => cl651 a0 p6 hu p14)
    let p16 := fun hu => cl260 hu p15
    let p17 := fun hu => cl267 hu p13
    let p18 := of_not_ne (fun hu => cl38 p16 p17 hu)
    let p19 := fun hu => cl129 a0 hu
    let p20 := fun hu => cl393 a0 hu
    let p21 := fun hu => cl803 hu
    let p22 := of_not_ne (fun hu => cl130 hu p20 p21)
    let p23 := fun hu => cl311 hu p22
    let p24 := of_not_ne (fun hu => cl680 p0 a0 p4 p19 p17 hu p23 p20 p12 p7)
    let p25 := fun hu => cl27 hu p24
    let p26 := of_not_ne (fun hu => cl755 p0 p25 hu)
    cl271 p18 p26
  have cl813 : col 31 = 0 → col 23 ≠ 1 → col 26 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl371 hu a0
    let p1 := of_not_ne (fun hu => cl94 p0 a1 hu)
    let p2 := fun hu => cl376 p1 hu
    let p3 := of_not_ne (fun hu => cl720 hu p2)
    let p4 := fun hu => cl398 a0 hu
    let p5 := fun hu => cl804 hu
    let p6 := of_not_ne (fun hu => cl146 p4 hu p5)
    let p7 := fun hu => cl237 hu p6
    let p8 := fun hu => cl197 hu a0
    let p9 := of_not_ne (fun hu => cl465 p3 p7 p8 hu)
    let p10 := fun hu => cl187 p9 hu
    let p11 := of_not_ne (fun hu => cl106 a2 hu p10)
    let p12 := fun hu => cl802 hu
    let p13 := fun hu => cl184 p9 hu
    let p14 := fun hu => cl801 hu
    let p15 := of_not_ne (fun hu => cl713 hu p12 p13 p14 p4)
    cl384 p11 p15
  have cl814 : col 31 = 2 → col 22 ≠ 1 → col 26 ≠ 0 → col 24 = 2 → col 30 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl370 hu a0
    let p1 := of_not_ne (fun hu => cl90 hu a1 p0)
    let p2 := fun hu => cl263 hu p1
    let p3 := fun hu => cl271 hu a4
    let p4 := of_not_ne (fun hu => cl38 p2 hu p3)
    let p5 := fun hu => cl125 hu a4
    let p6 := fun hu => cl802 hu
    let p7 := of_not_ne (fun hu => cl664 a0 a3 hu p3 p5 a2 p6)
    cl267 p4 p7
  have cl815 : col 31 = 0 → col 26 ≠ 0 → col 24 = 2 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl813 a0 hu a1)
    let p1 := fun hu => cl351 hu p0
    let p2 := of_not_ne (fun hu => cl719 p1 hu)
    let p3 := of_not_ne (fun hu => cl700 p2 a2 a0 hu)
    let p4 := fun hu => cl401 a0 hu
    let p5 := fun hu => cl392 a0 hu
    let p6 := fun hu => cl803 hu
    let p7 := of_not_ne (fun hu => cl130 p5 hu p6)
    let p8 := fun hu => cl312 hu p7
    let p9 := of_not_ne (fun hu => cl54 a3 p8 hu)
    let p10 := fun hu => cl316 p9 hu
    let p11 := of_not_ne (fun hu => cl158 p4 hu p10)
    cl411 p3 p11
  have cl816 : col 26 ≠ 0 → col 24 = 2 → col 30 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl743 hu
    let p1 := fun hu => cl301 hu a1
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl296 p2 hu
    let p4 := fun hu => cl815 hu a0 a1 p3
    let p5 := fun hu => cl812 hu
    let p6 := of_not_ne (fun hu => cl126 p4 p5 hu)
    let p7 := of_not_ne (fun hu => cl672 a1 p6 hu)
    let p8 := of_not_ne (fun hu => cl814 p6 hu a0 a1 a2)
    cl243 p7 p8
  have cl817 : col 26 = 0 → col 9 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl230 hu a0
    let p1 := fun hu => cl812 hu
    let p2 := fun hu => cl185 hu a0
    let p3 := of_not_ne (fun hu => cl717 p2 hu)
    let p4 := fun hu => cl383 a0 hu
    let p5 := fun hu => cl802 hu
    let p6 := of_not_ne (fun hu => cl118 p4 hu p5)
    let p7 := fun hu => cl234 hu p6
    let p8 := of_not_ne (fun hu => cl704 p3 p7 hu)
    let p9 := fun hu => cl199 p8 hu
    let p10 := of_not_ne (fun hu => cl126 hu p1 p9)
    let p11 := fun hu => cl257 hu p10
    let p12 := fun hu => cl173 hu a0
    let p13 := of_not_ne (fun hu => cl716 p12 hu)
    let p14 := fun hu => cl172 p13 hu
    let p15 := of_not_ne (fun hu => cl34 p11 hu p14)
    let p16 := fun hu => cl222 hu p15
    let p17 := of_not_ne (fun hu => cl18 p0 p16 hu)
    let p18 := fun hu => cl190 p3 hu
    let p19 := of_not_ne (fun hu => cl720 hu p18)
    let p20 := of_not_ne (fun hu => cl737 a0 p5 hu)
    let p21 := fun hu => cl236 p20 hu
    let p22 := fun hu => cl317 hu p10
    let p23 := fun hu => cl12 hu p8
    let p24 := fun hu => cl724 hu p19 a1 p21 p22 p11 p23
    let p25 := of_not_ne (fun hu => cl38 hu p24 a1)
    let p26 := fun hu => cl266 p25 hu
    let p27 := fun hu => cl381 hu p6
    let p28 := of_not_ne (fun hu => cl102 p26 p27 hu)
    cl229 p17 p28
  have cl818 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl743 hu
    let p1 := fun hu => cl304 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl296 p2 hu
    let p4 := fun hu => cl271 hu a0
    let p5 := fun hu => cl817 hu p4
    let p6 := fun hu => cl816 p5 hu a0
    let p7 := fun hu => cl812 hu
    let p8 := fun hu => cl299 p2 hu
    let p9 := of_not_ne (fun hu => cl98 p8 hu p6)
    let p10 := fun hu => cl246 hu p9
    let p11 := fun hu => cl676 hu p0 p10 p3
    let p12 := of_not_ne (fun hu => cl126 hu p7 p11)
    let p13 := fun hu => cl401 p12 hu
    let p14 := of_not_ne (fun hu => cl798 hu)
    let p15 := fun hu => cl324 hu p9
    let p16 := fun hu => cl392 p12 hu
    let p17 := fun hu => cl250 hu a0
    let p18 := of_not_ne (fun hu => cl26 hu p10 p17)
    let p19 := fun hu => cl242 p18 hu
    let p20 := fun hu => cl317 hu p12
    let p21 := fun hu => cl239 p18 hu
    let p22 := of_not_ne (fun hu => cl459 p14 p5 p15 p16 p19 p20 p21 p0 hu)
    let p23 := fun hu => cl316 p22 hu
    let p24 := of_not_ne (fun hu => cl158 p13 hu p23)
    let p25 := fun hu => cl411 hu p24
    let p26 := fun hu => cl57 hu p22
    let p27 := of_not_ne (fun hu => cl595 p3 p0 p6 p25 p26 p23 hu)
    let p28 := fun hu => cl290 hu p27
    let p29 := of_not_ne (fun hu => cl813 p12 hu p5)
    let p30 := fun hu => cl351 hu p29
    let p31 := of_not_ne (fun hu => cl719 p30 hu)
    let p32 := fun hu => cl289 hu p31
    let p33 := of_not_ne (fun hu => cl46 p28 hu p32)
    let p34 := fun hu => cl125 hu a0
    let p35 := fun hu => cl398 p12 hu
    let p36 := fun hu => cl804 hu
    let p37 := of_not_ne (fun hu => cl146 p35 hu p36)
    let p38 := fun hu => cl237 hu p37
    let p39 := fun hu => cl375 p29 hu
    let p40 := of_not_ne (fun hu => cl720 p39 hu)
    let p41 := fun hu => cl197 hu p12
    let p42 := of_not_ne (fun hu => cl766 p40 p41 hu)
    let p43 := fun hu => cl184 hu p42
    let p44 := of_not_ne (fun hu => cl548 p12 p34 p4 p38 p23 hu p32 p43)
    let p45 := fun hu => cl361 p44 hu
    let p46 := of_not_ne (fun hu => cl721 hu p45)
    cl294 p33 p46
  have cl819 : col 31 = 0 → col 26 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl796 a0 hu)
    let p1 := fun hu => cl347 hu a0
    let p2 := of_not_ne (fun hu => cl813 a0 hu a1)
    let p3 := fun hu => cl351 hu p2
    let p4 := of_not_ne (fun hu => cl719 p3 hu)
    let p5 := fun hu => cl346 hu p4
    let p6 := of_not_ne (fun hu => cl74 p1 hu p5)
    let p7 := fun hu => cl321 hu p6
    let p8 := fun hu => cl392 a0 hu
    let p9 := fun hu => cl368 hu a0
    let p10 := fun hu => cl317 hu a0
    let p11 := fun hu => cl254 hu a0
    let p12 := fun hu => cl127 a0 hu
    let p13 := fun hu => cl725 p12 hu
    let p14 := of_not_ne (fun hu => cl459 p0 a1 p7 p8 p9 p10 p11 p13 hu)
    let p15 := fun hu => cl56 hu p14
    let p16 := fun hu => cl815 a0 a1 hu p15
    let p17 := fun hu => cl401 a0 hu
    let p18 := fun hu => cl316 p14 hu
    let p19 := of_not_ne (fun hu => cl158 p17 hu p18)
    let p20 := fun hu => cl411 hu p19
    let p21 := fun hu => cl803 hu
    let p22 := of_not_ne (fun hu => cl130 p8 hu p21)
    let p23 := fun hu => cl312 hu p22
    let p24 := of_not_ne (fun hu => cl595 p15 p13 p16 p20 p23 p18 hu)
    let p25 := fun hu => cl290 hu p24
    let p26 := fun hu => cl289 hu p4
    let p27 := of_not_ne (fun hu => cl46 p25 hu p26)
    let p28 := fun hu => cl294 p27 hu
    let p29 := fun hu => cl395 a0 hu
    let p30 := of_not_ne (fun hu => cl526 p24 p20 p29 hu)
    let p31 := fun hu => cl361 p30 hu
    cl721 p28 p31
  have cl820 : col 14 ≠ 0 → col 24 ≠ 2 → col 26 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl819 hu a2
    let p1 := fun hu => cl811 a1 hu
    let p2 := of_not_ne (fun hu => cl126 p0 p1 hu)
    let p3 := fun hu => cl743 hu
    let p4 := of_not_ne (fun hu => cl671 a1 a0 p2 p3 hu)
    let p5 := fun hu => cl308 p4 hu
    let p6 := fun hu => cl55 p4 hu
    let p7 := fun hu => cl801 hu
    let p8 := fun hu => cl296 hu p4
    let p9 := fun hu => cl625 hu p6 p7 p8
    let p10 := fun hu => cl818 hu
    let p11 := of_not_ne (fun hu => cl122 hu p9 p10)
    let p12 := fun hu => cl269 hu p11
    let p13 := fun hu => cl705 hu p12 p2 p1
    cl707 p5 p13 p12 p2 p6
  have cl821 : col 13 = 0 → col 9 ≠ 0 → col 31 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl308 a0 hu
    let p1 := fun hu => cl129 hu a2
    let p2 := fun hu => cl705 hu a1 a2 p1
    let p3 := fun hu => cl55 a0 hu
    cl707 p0 p2 a1 a2 p3
  have cl822 : col 24 ≠ 2 → col 26 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl819 hu a1
    let p1 := fun hu => cl811 a0 hu
    let p2 := of_not_ne (fun hu => cl126 p0 p1 hu)
    let p3 := fun hu => cl743 hu
    let p4 := of_not_ne (fun hu => cl820 hu a0 a1)
    let p5 := fun hu => cl260 hu p4
    let p6 := fun hu => cl821 hu p5 p2
    let p7 := of_not_ne (fun hu => cl676 p2 p3 hu p6)
    let p8 := fun hu => cl818 hu
    cl805 p7 p8 a0 p6
  have cl823 : col 26 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl822 hu a0)
    let p1 := fun hu => cl818 hu
    let p2 := of_not_ne (fun hu => cl755 p0 hu p1)
    let p3 := fun hu => cl819 hu a0
    let p4 := fun hu => cl812 hu
    let p5 := of_not_ne (fun hu => cl126 p3 p4 hu)
    let p6 := of_not_ne (fun hu => cl672 p0 p5 hu)
    cl27 p2 p6
  have cl827 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl185 a0 hu
    cl823 p0
  have cl829 : col 29 = 0 → False := fun a0 =>
    let p0 := fun hu => cl383 hu a0
    cl823 p0
  have cl830 : col 5 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl823 hu)
    let p1 := fun hu => cl802 hu
    cl737 p0 p1 a0
  have cl833 : col 1 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl717 hu a0)
    cl827 p0
  have cl834 : col 29 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl829 hu
    let p1 := fun hu => cl802 hu
    cl118 p0 a0 p1
  have cl835 : col 5 = 1 → False := fun a0 =>
    let p0 := fun hu => cl23 hu a0
    cl830 p0
  have cl842 : col 22 = 2 → False := fun a0 =>
    let p0 := fun hu => cl265 hu a0
    let p1 := fun hu => cl817 hu p0
    cl823 p1
  have cl843 : col 25 = 2 → False := fun a0 =>
    let p0 := fun hu => cl268 hu a0
    let p1 := fun hu => cl817 hu p0
    cl823 p1
  have cl846 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl190 hu a0
    let p1 := of_not_ne (fun hu => cl717 hu p0)
    cl827 p1
  have cl847 : col 25 = 1 → False := fun a0 =>
    let p0 := fun hu => cl381 a0 hu
    cl834 p0
  have cl848 : col 2 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl833 hu)
    let p1 := fun hu => cl835 hu
    cl704 p0 p1 a0
  have cl850 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl199 hu a0
    cl848 p0
  have cl852 : col 25 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl847 hu
    let p1 := fun hu => cl843 hu
    cl102 a0 p0 p1
  have cl854 : col 31 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl812 hu
    let p1 := fun hu => cl850 hu
    cl126 a0 p0 p1
  have cl855 : col 23 = 1 → False := fun a0 =>
    let p0 := fun hu => cl375 a0 hu
    let p1 := of_not_ne (fun hu => cl720 p0 hu)
    cl846 p1
  have cl856 : col 21 = 0 → False := fun a0 =>
    let p0 := fun hu => cl362 a0 hu
    cl852 p0
  have cl863 : col 23 = 0 → False := fun a0 =>
    let p0 := fun hu => cl371 a0 hu
    cl854 p0
  have cl868 : col 21 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl856 hu
    let p1 := fun hu => cl801 hu
    cl86 p0 a0 p1
  have cl873 : col 23 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl863 hu
    let p1 := fun hu => cl855 hu
    cl94 p0 p1 a0
  have cl878 : col 13 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl868 hu)
    let p1 := fun hu => cl818 hu
    cl806 p0 p1 a0
  have cl881 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl352 a0 hu
    cl873 p0
  have cl884 : col 12 = 0 → False := fun a0 =>
    let p0 := fun hu => cl296 a0 hu
    cl878 p0
  have cl887 : col 12 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl884 hu
    let p1 := fun hu => cl743 hu
    cl50 p0 p1 a0
  have cl888 : col 24 = 2 → False := fun a0 =>
    let p0 := fun hu => cl301 hu a0
    cl887 p0
  have cl890 : col 18 = 1 → False := fun a0 =>
    let p0 := fun hu => cl345 a0 hu
    let p1 := of_not_ne (fun hu => cl719 p0 hu)
    cl881 p1
  have cl892 : col 38 = 2 → False := fun a0 =>
    let p0 := fun hu => cl307 hu a0
    cl887 p0
  have cl897 : False := 
    let p0 := fun hu => cl890 hu
    let p1 := fun hu => cl892 hu
    let p2 := fun hu => cl888 hu
    let p3 := fun hu => cl842 hu
    let p4 := of_not_ne (fun hu => cl854 hu)
    cl745 p0 p1 p2 p3 p4
  exact cl897
