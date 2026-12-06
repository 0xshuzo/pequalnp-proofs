import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27519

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

end PEqualNP.Outside.L_lib_27519

open PEqualNP.Outside.L_lib_27519 in
theorem PEqualNP.Outside.L_lib_27519 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 5), (0, 34), (0, 36), (1, 2), (1, 15), (1, 20), (1, 42), (2, 21), (2, 27), (2, 33), (3, 19), (3, 21), (3, 33), (3, 40), (4, 12), (4, 34), (4, 36), (5, 19), (5, 25), (5, 41), (6, 19), (6, 21), (6, 29), (7, 8), (7, 11), (7, 29), (8, 28), (8, 31), (8, 39), (9, 11), (9, 17), (9, 18), (9, 24), (9, 32), (9, 40), (10, 23), (10, 31), (10, 37), (10, 39), (11, 28), (11, 35), (12, 13), (12, 18), (12, 24), (13, 16), (13, 30), (13, 36), (14, 27), (14, 28), (14, 33), (14, 39), (15, 29), (15, 38), (16, 24), (16, 34), (17, 25), (17, 34), (18, 34), (19, 35), (20, 21), (20, 29), (22, 23), (22, 33), (22, 39), (22, 40), (23, 26), (23, 38), (24, 41), (25, 30), (25, 36), (26, 32), (26, 40), (26, 42), (27, 32), (27, 42), (28, 32), (29, 31), (29, 35), (29, 37), (30, 34), (34, 41), (37, 38), (38, 42)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 0) (col0 34) (col0 n)
  have h : ∀ e ∈ [(0, 5), (0, 34), (0, 36), (1, 2), (1, 15), (1, 20), (1, 42), (2, 21), (2, 27), (2, 33), (3, 19), (3, 21), (3, 33), (3, 40), (4, 12), (4, 34), (4, 36), (5, 19), (5, 25), (5, 41), (6, 19), (6, 21), (6, 29), (7, 8), (7, 11), (7, 29), (8, 28), (8, 31), (8, 39), (9, 11), (9, 17), (9, 18), (9, 24), (9, 32), (9, 40), (10, 23), (10, 31), (10, 37), (10, 39), (11, 28), (11, 35), (12, 13), (12, 18), (12, 24), (13, 16), (13, 30), (13, 36), (14, 27), (14, 28), (14, 33), (14, 39), (15, 29), (15, 38), (16, 24), (16, 34), (17, 25), (17, 34), (18, 34), (19, 35), (20, 21), (20, 29), (22, 23), (22, 33), (22, 39), (22, 40), (23, 26), (23, 38), (24, 41), (25, 30), (25, 36), (26, 32), (26, 40), (26, 42), (27, 32), (27, 42), (28, 32), (29, 31), (29, 35), (29, 37), (30, 34), (34, 41), (37, 38), (38, 42)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 34) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 0 = 0 := perm_left (col0 0) (col0 34)
  have cv0 : col 34 = 1 := perm_right (col0 0) (col0 34) h_uv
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
  have e82 := (peel h).1
  have cl0 : col 0 ≠ 0 → False := fun h => h cu0
  have cl1 : col 34 ≠ 1 → False := fun h => h cv0
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl7 : col 1 = 0 → col 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl9 : col 1 = 1 → col 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl11 : col 2 = 0 → col 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl13 : col 2 = 1 → col 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl32 : col 7 = 0 → col 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl33 : col 7 = 1 → col 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl36 : col 8 = 0 → col 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl43 : col 10 = 0 → col 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl44 : col 10 = 0 → col 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl59 : col 14 = 0 → col 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl61 : col 14 = 1 → col 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl65 : col 15 = 1 → col 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl87 : col 21 = 0 → col 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl88 : col 21 = 0 → col 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl89 : col 21 = 1 → col 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl91 : col 22 = 0 → col 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl92 : col 22 = 0 → col 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl93 : col 22 = 1 → col 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl95 : col 23 = 0 → col 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl96 : col 23 = 0 → col 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl109 : col 26 = 1 → col 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl111 : col 27 = 0 → col 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl112 : col 27 = 0 → col 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl115 : col 28 = 0 → col 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl116 : col 28 = 0 → col 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl117 : col 28 = 1 → col 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl119 : col 29 = 0 → col 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl120 : col 29 = 0 → col 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl121 : col 29 = 1 → col 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl135 : col 33 = 0 → col 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl136 : col 33 = 0 → col 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl137 : col 33 = 1 → col 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl151 : col 37 = 0 → col 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl153 : col 37 = 1 → col 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl155 : col 38 = 0 → col 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl159 : col 39 = 0 → col 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl161 : col 39 = 1 → col 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl163 : col 40 = 0 → col 40 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl174 : col 0 = 0 → col 5 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl180 : col 0 = 0 → col 36 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl183 : col 1 = 0 → col 2 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl184 : col 1 = 1 → col 2 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl185 : col 1 = 2 → col 2 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl186 : col 1 = 0 → col 15 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl187 : col 1 = 1 → col 15 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl188 : col 1 = 2 → col 15 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl189 : col 1 = 0 → col 20 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl190 : col 1 = 1 → col 20 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl191 : col 1 = 2 → col 20 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl192 : col 1 = 0 → col 42 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl193 : col 1 = 1 → col 42 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl194 : col 1 = 2 → col 42 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl195 : col 2 = 0 → col 21 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl196 : col 2 = 1 → col 21 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl197 : col 2 = 2 → col 21 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl198 : col 2 = 0 → col 27 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl199 : col 2 = 1 → col 27 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl200 : col 2 = 2 → col 27 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl201 : col 2 = 0 → col 33 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl202 : col 2 = 1 → col 33 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl203 : col 2 = 2 → col 33 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl204 : col 3 = 0 → col 19 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl205 : col 3 = 1 → col 19 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl206 : col 3 = 2 → col 19 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl207 : col 3 = 0 → col 21 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl208 : col 3 = 1 → col 21 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl209 : col 3 = 2 → col 21 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl210 : col 3 = 0 → col 33 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl211 : col 3 = 1 → col 33 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl212 : col 3 = 2 → col 33 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl213 : col 3 = 0 → col 40 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl214 : col 3 = 1 → col 40 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl215 : col 3 = 2 → col 40 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl216 : col 4 = 0 → col 12 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl220 : col 4 = 1 → col 34 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl224 : col 4 = 2 → col 36 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl226 : col 5 = 1 → col 19 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl227 : col 5 = 2 → col 19 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl229 : col 5 = 1 → col 25 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl230 : col 5 = 2 → col 25 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl233 : col 5 = 2 → col 41 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl234 : col 6 = 0 → col 19 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl235 : col 6 = 1 → col 19 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl236 : col 6 = 2 → col 19 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl237 : col 6 = 0 → col 21 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl238 : col 6 = 1 → col 21 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl239 : col 6 = 2 → col 21 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl240 : col 6 = 0 → col 29 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl241 : col 6 = 1 → col 29 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl242 : col 6 = 2 → col 29 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl243 : col 7 = 0 → col 8 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl244 : col 7 = 1 → col 8 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl245 : col 7 = 2 → col 8 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl246 : col 7 = 0 → col 11 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl247 : col 7 = 1 → col 11 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl248 : col 7 = 2 → col 11 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl249 : col 7 = 0 → col 29 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl250 : col 7 = 1 → col 29 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl251 : col 7 = 2 → col 29 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl252 : col 8 = 0 → col 28 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl253 : col 8 = 1 → col 28 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl254 : col 8 = 2 → col 28 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl255 : col 8 = 0 → col 31 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl256 : col 8 = 1 → col 31 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl257 : col 8 = 2 → col 31 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl258 : col 8 = 0 → col 39 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl259 : col 8 = 1 → col 39 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl260 : col 8 = 2 → col 39 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl262 : col 9 = 1 → col 11 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl263 : col 9 = 2 → col 11 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl264 : col 9 = 0 → col 17 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl266 : col 9 = 2 → col 17 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl267 : col 9 = 0 → col 18 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl269 : col 9 = 2 → col 18 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl270 : col 9 = 0 → col 24 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl271 : col 9 = 1 → col 24 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl272 : col 9 = 2 → col 24 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl274 : col 9 = 1 → col 32 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl275 : col 9 = 2 → col 32 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl276 : col 9 = 0 → col 40 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl277 : col 9 = 1 → col 40 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl278 : col 9 = 2 → col 40 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl279 : col 10 = 0 → col 23 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl280 : col 10 = 1 → col 23 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl281 : col 10 = 2 → col 23 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl282 : col 10 = 0 → col 31 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl283 : col 10 = 1 → col 31 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl284 : col 10 = 2 → col 31 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl285 : col 10 = 0 → col 37 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl286 : col 10 = 1 → col 37 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl287 : col 10 = 2 → col 37 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl288 : col 10 = 0 → col 39 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl289 : col 10 = 1 → col 39 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl290 : col 10 = 2 → col 39 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl291 : col 11 = 0 → col 28 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl292 : col 11 = 1 → col 28 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl293 : col 11 = 2 → col 28 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl294 : col 11 = 0 → col 35 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl295 : col 11 = 1 → col 35 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl296 : col 11 = 2 → col 35 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl297 : col 12 = 0 → col 13 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl298 : col 12 = 1 → col 13 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl299 : col 12 = 2 → col 13 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl300 : col 12 = 0 → col 18 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl302 : col 12 = 2 → col 18 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl304 : col 12 = 1 → col 24 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl305 : col 12 = 2 → col 24 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl306 : col 13 = 0 → col 16 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl308 : col 13 = 2 → col 16 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl309 : col 13 = 0 → col 30 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl311 : col 13 = 2 → col 30 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl313 : col 13 = 1 → col 36 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl314 : col 13 = 2 → col 36 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl315 : col 14 = 0 → col 27 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl316 : col 14 = 1 → col 27 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl317 : col 14 = 2 → col 27 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl318 : col 14 = 0 → col 28 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl319 : col 14 = 1 → col 28 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl320 : col 14 = 2 → col 28 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl321 : col 14 = 0 → col 33 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl322 : col 14 = 1 → col 33 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl323 : col 14 = 2 → col 33 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl324 : col 14 = 0 → col 39 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl325 : col 14 = 1 → col 39 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl326 : col 14 = 2 → col 39 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl327 : col 15 = 0 → col 29 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl328 : col 15 = 1 → col 29 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl329 : col 15 = 2 → col 29 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl330 : col 15 = 0 → col 38 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl331 : col 15 = 1 → col 38 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl332 : col 15 = 2 → col 38 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl333 : col 16 = 0 → col 24 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl335 : col 16 = 2 → col 24 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl337 : col 16 = 1 → col 34 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl339 : col 17 = 0 → col 25 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl341 : col 17 = 2 → col 25 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl343 : col 17 = 1 → col 34 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl346 : col 18 = 1 → col 34 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl348 : col 19 = 0 → col 35 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl349 : col 19 = 1 → col 35 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl350 : col 19 = 2 → col 35 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl351 : col 20 = 0 → col 21 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl352 : col 20 = 1 → col 21 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl353 : col 20 = 2 → col 21 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl354 : col 20 = 0 → col 29 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl355 : col 20 = 1 → col 29 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl356 : col 20 = 2 → col 29 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl357 : col 22 = 0 → col 23 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl358 : col 22 = 1 → col 23 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl359 : col 22 = 2 → col 23 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl360 : col 22 = 0 → col 33 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl361 : col 22 = 1 → col 33 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl362 : col 22 = 2 → col 33 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl363 : col 22 = 0 → col 39 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl364 : col 22 = 1 → col 39 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl365 : col 22 = 2 → col 39 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl366 : col 22 = 0 → col 40 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl367 : col 22 = 1 → col 40 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl368 : col 22 = 2 → col 40 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl369 : col 23 = 0 → col 26 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl370 : col 23 = 1 → col 26 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl371 : col 23 = 2 → col 26 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl372 : col 23 = 0 → col 38 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl373 : col 23 = 1 → col 38 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl374 : col 23 = 2 → col 38 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl375 : col 24 = 0 → col 41 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl377 : col 24 = 2 → col 41 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl378 : col 25 = 0 → col 30 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl380 : col 25 = 2 → col 30 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl382 : col 25 = 1 → col 36 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl383 : col 25 = 2 → col 36 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl384 : col 26 = 0 → col 32 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl385 : col 26 = 1 → col 32 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl386 : col 26 = 2 → col 32 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl387 : col 26 = 0 → col 40 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl388 : col 26 = 1 → col 40 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl389 : col 26 = 2 → col 40 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl390 : col 26 = 0 → col 42 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl391 : col 26 = 1 → col 42 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl392 : col 26 = 2 → col 42 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl393 : col 27 = 0 → col 32 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl394 : col 27 = 1 → col 32 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl395 : col 27 = 2 → col 32 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl396 : col 27 = 0 → col 42 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl397 : col 27 = 1 → col 42 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl398 : col 27 = 2 → col 42 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl399 : col 28 = 0 → col 32 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl400 : col 28 = 1 → col 32 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl401 : col 28 = 2 → col 32 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl402 : col 29 = 0 → col 31 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl403 : col 29 = 1 → col 31 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl404 : col 29 = 2 → col 31 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl405 : col 29 = 0 → col 35 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl406 : col 29 = 1 → col 35 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl407 : col 29 = 2 → col 35 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl408 : col 29 = 0 → col 37 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl409 : col 29 = 1 → col 37 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl410 : col 29 = 2 → col 37 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl412 : col 30 = 1 → col 34 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl415 : col 34 = 1 → col 41 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl417 : col 37 = 0 → col 38 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl418 : col 37 = 1 → col 38 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl419 : col 37 = 2 → col 38 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl420 : col 38 = 0 → col 42 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl421 : col 38 = 1 → col 42 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl422 : col 38 = 2 → col 42 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl427 : col 5 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl174 p0 a0
  have cl428 : col 36 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl180 p0 a0
  have cl429 : col 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl220 a0 p0
  have cl430 : col 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl337 a0 p0
  have cl431 : col 17 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl343 a0 p0
  have cl432 : col 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl346 a0 p0
  have cl433 : col 30 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl412 a0 p0
  have cl434 : col 41 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl415 p0 a0
  have cl435 : col 9 = 0 → col 12 ≠ 0 → col 24 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl270 a0 hu
    let p1 := of_not_ne (fun hu => cl98 p0 hu a2)
    let p2 := fun hu => cl304 hu p1
    let p3 := fun hu => cl267 a0 hu
    let p4 := fun hu => cl432 hu
    let p5 := of_not_ne (fun hu => cl74 p3 p4 hu)
    let p6 := fun hu => cl302 hu p5
    cl50 a1 p2 p6
  have cl436 : col 2 = 0 → col 21 ≠ 1 → col 6 ≠ 0 → col 29 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl183 hu a0
    let p1 := of_not_ne (fun hu => cl6 p0 hu a4)
    let p2 := fun hu => cl190 p1 hu
    let p3 := fun hu => cl195 a0 hu
    let p4 := of_not_ne (fun hu => cl86 p3 a1 hu)
    let p5 := fun hu => cl353 hu p4
    let p6 := of_not_ne (fun hu => cl82 hu p2 p5)
    let p7 := fun hu => cl354 p6 hu
    let p8 := fun hu => cl239 hu p4
    let p9 := of_not_ne (fun hu => cl26 a2 hu p8)
    let p10 := fun hu => cl241 p9 hu
    cl118 p7 p10 a3
  have cl437 : col 27 = 0 → col 28 ≠ 0 → col 32 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl315 hu a0
    let p1 := of_not_ne (fun hu => cl58 p0 hu a3)
    let p2 := fun hu => cl319 p1 hu
    let p3 := fun hu => cl393 a0 hu
    let p4 := of_not_ne (fun hu => cl130 p3 a2 hu)
    let p5 := fun hu => cl401 hu p4
    cl114 a1 p2 p5
  have cl438 : col 35 = 2 → col 9 = 1 → col 29 ≠ 2 → col 14 ≠ 2 → col 3 ≠ 2 → col 19 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl262 a1 hu
    let p1 := fun hu => cl296 hu a0
    let p2 := of_not_ne (fun hu => cl46 hu p0 p1)
    let p3 := fun hu => cl291 p2 hu
    let p4 := fun hu => cl274 a1 hu
    let p5 := fun hu => cl437 hu p3 p4 a3
    let p6 := fun hu => cl398 hu a6
    let p7 := of_not_ne (fun hu => cl110 p5 hu p6)
    let p8 := fun hu => cl316 hu p7
    let p9 := of_not_ne (fun hu => cl58 hu p8 a3)
    let p10 := fun hu => cl321 p9 hu
    let p11 := fun hu => cl350 hu a0
    let p12 := of_not_ne (fun hu => cl78 hu a5 p11)
    let p13 := fun hu => cl204 hu p12
    let p14 := of_not_ne (fun hu => cl14 p13 hu a4)
    let p15 := fun hu => cl211 p14 hu
    let p16 := fun hu => cl208 p14 hu
    let p17 := fun hu => cl234 hu p12
    let p18 := fun hu => cl194 hu a6
    let p19 := fun hu => cl436 hu p16 p17 a2 p18
    let p20 := fun hu => cl199 hu p7
    let p21 := of_not_ne (fun hu => cl10 p19 p20 hu)
    let p22 := fun hu => cl203 p21 hu
    cl134 p10 p15 p22
  have cl439 : col 21 ≠ 1 → col 6 ≠ 0 → col 33 ≠ 0 → col 2 ≠ 1 → col 29 ≠ 2 → col 3 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl436 hu a0 a1 a4 a6
    let p1 := of_not_ne (fun hu => cl10 p0 a3 hu)
    let p2 := fun hu => cl197 p1 hu
    let p3 := of_not_ne (fun hu => cl86 hu a0 p2)
    let p4 := fun hu => cl207 hu p3
    let p5 := fun hu => cl203 p1 hu
    let p6 := of_not_ne (fun hu => cl134 a2 hu p5)
    let p7 := fun hu => cl211 hu p6
    cl14 p4 p7 a5
  have cl440 : col 6 ≠ 0 → col 33 ≠ 0 → col 2 ≠ 1 → col 29 ≠ 2 → col 3 ≠ 2 → col 19 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl439 hu a0 a1 a2 a3 a4 a6)
    let p1 := fun hu => cl208 hu p0
    let p2 := of_not_ne (fun hu => cl14 hu p1 a4)
    let p3 := fun hu => cl204 p2 hu
    let p4 := fun hu => cl238 hu p0
    let p5 := of_not_ne (fun hu => cl26 a0 p4 hu)
    let p6 := fun hu => cl236 p5 hu
    cl78 p3 a5 p6
  have cl441 : col 28 ≠ 0 → col 9 = 1 → col 29 ≠ 2 → col 39 = 2 → col 3 ≠ 2 → col 19 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl274 a1 hu
    let p1 := fun hu => cl326 hu a3
    let p2 := fun hu => cl437 hu a0 p0 p1
    let p3 := fun hu => cl398 hu a6
    let p4 := of_not_ne (fun hu => cl110 p2 hu p3)
    let p5 := fun hu => cl316 hu p4
    let p6 := of_not_ne (fun hu => cl58 hu p5 p1)
    let p7 := fun hu => cl321 p6 hu
    let p8 := fun hu => cl199 hu p4
    let p9 := fun hu => cl194 hu a6
    let p10 := of_not_ne (fun hu => cl440 hu p7 p8 a2 a4 a5 p9)
    let p11 := fun hu => cl240 p10 hu
    let p12 := of_not_ne (fun hu => cl118 p11 hu a2)
    let p13 := fun hu => cl250 hu p12
    let p14 := fun hu => cl406 p12 hu
    let p15 := fun hu => cl438 hu a1 a2 p1 a4 a5 a6
    let p16 := of_not_ne (fun hu => cl142 hu p14 p15)
    let p17 := fun hu => cl294 hu p16
    let p18 := fun hu => cl262 a1 hu
    let p19 := of_not_ne (fun hu => cl46 p17 p18 hu)
    let p20 := fun hu => cl248 hu p19
    let p21 := of_not_ne (fun hu => cl30 hu p13 p20)
    let p22 := fun hu => cl243 p21 hu
    let p23 := fun hu => cl293 p19 hu
    let p24 := of_not_ne (fun hu => cl114 a0 hu p23)
    let p25 := fun hu => cl253 hu p24
    let p26 := fun hu => cl260 hu a3
    cl34 p22 p25 p26
  have cl442 : col 2 = 2 → col 21 ≠ 0 → col 33 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl203 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu a2 p0)
    let p2 := fun hu => cl210 hu p1
    let p3 := fun hu => cl197 a0 hu
    let p4 := of_not_ne (fun hu => cl86 a1 hu p3)
    let p5 := fun hu => cl208 hu p4
    cl14 p2 p5 a3
  have cl443 : col 9 = 1 → col 29 ≠ 2 → col 39 = 2 → col 3 ≠ 2 → col 19 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl441 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl318 hu p0
    let p2 := fun hu => cl326 hu a2
    let p3 := of_not_ne (fun hu => cl58 p1 hu p2)
    let p4 := fun hu => cl316 p3 hu
    let p5 := fun hu => cl398 hu a5
    let p6 := of_not_ne (fun hu => cl110 hu p4 p5)
    let p7 := fun hu => cl198 hu p6
    let p8 := fun hu => cl252 hu p0
    let p9 := fun hu => cl260 hu a2
    let p10 := of_not_ne (fun hu => cl34 p8 hu p9)
    let p11 := fun hu => cl244 hu p10
    let p12 := fun hu => cl291 hu p0
    let p13 := fun hu => cl262 a0 hu
    let p14 := of_not_ne (fun hu => cl46 p12 p13 hu)
    let p15 := fun hu => cl248 hu p14
    let p16 := of_not_ne (fun hu => cl30 hu p11 p15)
    let p17 := fun hu => cl249 p16 hu
    let p18 := of_not_ne (fun hu => cl118 p17 hu a1)
    let p19 := fun hu => cl241 hu p18
    let p20 := fun hu => cl406 p18 hu
    let p21 := fun hu => cl438 hu a0 a1 p2 a3 a4 a5
    let p22 := of_not_ne (fun hu => cl142 hu p20 p21)
    let p23 := fun hu => cl348 hu p22
    let p24 := of_not_ne (fun hu => cl78 p23 a4 hu)
    let p25 := fun hu => cl236 hu p24
    let p26 := of_not_ne (fun hu => cl26 hu p19 p25)
    let p27 := fun hu => cl237 p26 hu
    let p28 := fun hu => cl322 p3 hu
    let p29 := fun hu => cl442 hu p27 p28 a3
    let p30 := of_not_ne (fun hu => cl10 p7 hu p29)
    let p31 := fun hu => cl184 hu p30
    let p32 := fun hu => cl194 hu a5
    let p33 := of_not_ne (fun hu => cl6 hu p31 p32)
    let p34 := fun hu => cl189 p33 hu
    let p35 := fun hu => cl355 hu p18
    let p36 := fun hu => cl196 p30 hu
    let p37 := of_not_ne (fun hu => cl86 p27 p36 hu)
    let p38 := fun hu => cl353 hu p37
    cl82 p34 p35 p38
  have cl444 : col 9 = 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl377 hu a1
    let p1 := of_not_ne (fun hu => cl435 a0 hu p0)
    let p2 := fun hu => cl297 p1 hu
    let p3 := fun hu => cl428 hu
    let p4 := fun hu => cl216 hu p1
    let p5 := fun hu => cl429 hu
    let p6 := of_not_ne (fun hu => cl18 p4 p5 hu)
    let p7 := fun hu => cl224 p6 hu
    let p8 := of_not_ne (fun hu => cl146 p3 hu p7)
    let p9 := fun hu => cl313 hu p8
    let p10 := fun hu => cl427 hu
    let p11 := fun hu => cl233 hu a1
    let p12 := of_not_ne (fun hu => cl22 p10 hu p11)
    let p13 := fun hu => cl229 p12 hu
    let p14 := fun hu => cl264 a0 hu
    let p15 := fun hu => cl431 hu
    let p16 := of_not_ne (fun hu => cl70 p14 p15 hu)
    let p17 := fun hu => cl341 p16 hu
    let p18 := of_not_ne (fun hu => cl102 hu p13 p17)
    let p19 := fun hu => cl378 p18 hu
    let p20 := fun hu => cl433 hu
    let p21 := of_not_ne (fun hu => cl122 p19 p20 hu)
    let p22 := fun hu => cl311 hu p21
    cl54 p2 p9 p22
  have cl445 : col 38 = 1 → col 37 ≠ 2 → col 31 ≠ 2 → col 20 ≠ 2 → col 15 ≠ 2 → col 7 ≠ 2 → col 14 ≠ 2 → col 10 ≠ 2 → col 8 ≠ 2 → col 11 ≠ 1 → col 3 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl331 hu a0
    let p1 := of_not_ne (fun hu => cl62 hu p0 a4)
    let p2 := fun hu => cl186 hu p1
    let p3 := fun hu => cl194 hu a11
    let p4 := of_not_ne (fun hu => cl6 p2 hu p3)
    let p5 := fun hu => cl184 p4 hu
    let p6 := fun hu => cl190 p4 hu
    let p7 := of_not_ne (fun hu => cl82 hu p6 a3)
    let p8 := fun hu => cl351 p7 hu
    let p9 := fun hu => cl418 hu a0
    let p10 := of_not_ne (fun hu => cl150 hu p9 a1)
    let p11 := fun hu => cl285 hu p10
    let p12 := of_not_ne (fun hu => cl42 p11 hu a7)
    let p13 := fun hu => cl283 p12 hu
    let p14 := of_not_ne (fun hu => cl126 hu p13 a2)
    let p15 := fun hu => cl255 hu p14
    let p16 := of_not_ne (fun hu => cl34 p15 hu a8)
    let p17 := fun hu => cl253 p16 hu
    let p18 := fun hu => cl244 hu p16
    let p19 := of_not_ne (fun hu => cl30 hu p18 a5)
    let p20 := fun hu => cl246 p19 hu
    let p21 := of_not_ne (fun hu => cl46 p20 a9 hu)
    let p22 := fun hu => cl293 p21 hu
    let p23 := of_not_ne (fun hu => cl114 hu p17 p22)
    let p24 := fun hu => cl318 hu p23
    let p25 := of_not_ne (fun hu => cl58 p24 hu a6)
    let p26 := fun hu => cl322 p25 hu
    let p27 := fun hu => cl442 hu p8 p26 a10
    let p28 := of_not_ne (fun hu => cl10 hu p5 p27)
    let p29 := fun hu => cl316 p25 hu
    let p30 := fun hu => cl398 hu a11
    let p31 := of_not_ne (fun hu => cl110 hu p29 p30)
    cl198 p28 p31
  have cl446 : col 39 = 2 → col 9 = 1 → col 3 ≠ 2 → col 19 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl443 a1 hu a0 a2 a3 a4)
    let p1 := fun hu => cl410 p0 hu
    let p2 := fun hu => cl404 p0 hu
    let p3 := fun hu => cl356 hu p0
    let p4 := fun hu => cl329 hu p0
    let p5 := fun hu => cl251 hu p0
    let p6 := fun hu => cl326 hu a0
    let p7 := fun hu => cl290 hu a0
    let p8 := fun hu => cl260 hu a0
    let p9 := fun hu => cl262 a1 hu
    let p10 := fun hu => cl445 hu p1 p2 p3 p4 p5 p6 p7 p8 p9 a2 a4
    let p11 := fun hu => cl422 hu a4
    let p12 := of_not_ne (fun hu => cl154 hu p10 p11)
    let p13 := fun hu => cl330 hu p12
    let p14 := of_not_ne (fun hu => cl62 p13 hu p4)
    let p15 := fun hu => cl187 hu p14
    let p16 := fun hu => cl194 hu a4
    let p17 := of_not_ne (fun hu => cl6 hu p15 p16)
    let p18 := fun hu => cl189 p17 hu
    let p19 := of_not_ne (fun hu => cl82 p18 hu p3)
    let p20 := fun hu => cl352 p19 hu
    let p21 := fun hu => cl183 p17 hu
    let p22 := fun hu => cl417 hu p12
    let p23 := of_not_ne (fun hu => cl150 p22 hu p1)
    let p24 := fun hu => cl286 hu p23
    let p25 := of_not_ne (fun hu => cl42 hu p24 p7)
    let p26 := fun hu => cl282 p25 hu
    let p27 := of_not_ne (fun hu => cl126 p26 hu p2)
    let p28 := fun hu => cl256 hu p27
    let p29 := of_not_ne (fun hu => cl34 hu p28 p8)
    let p30 := fun hu => cl252 p29 hu
    let p31 := fun hu => cl274 a1 hu
    let p32 := fun hu => cl437 hu p30 p31 p6
    let p33 := fun hu => cl398 hu a4
    let p34 := of_not_ne (fun hu => cl110 p32 hu p33)
    let p35 := fun hu => cl199 hu p34
    let p36 := of_not_ne (fun hu => cl10 p21 p35 hu)
    let p37 := fun hu => cl197 p36 hu
    let p38 := of_not_ne (fun hu => cl86 hu p20 p37)
    let p39 := fun hu => cl207 hu p38
    let p40 := fun hu => cl316 hu p34
    let p41 := of_not_ne (fun hu => cl58 hu p40 p6)
    let p42 := fun hu => cl321 p41 hu
    let p43 := fun hu => cl203 p36 hu
    let p44 := of_not_ne (fun hu => cl134 p42 hu p43)
    let p45 := fun hu => cl211 hu p44
    cl14 p39 p45 a2
  have cl447 : col 38 = 1 → col 37 ≠ 2 → col 10 ≠ 1 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl418 hu a0
    let p1 := of_not_ne (fun hu => cl150 hu p0 a1)
    let p2 := fun hu => cl285 hu p1
    let p3 := fun hu => cl373 hu a0
    let p4 := of_not_ne (fun hu => cl94 a3 p3 hu)
    let p5 := fun hu => cl281 hu p4
    cl42 p2 a2 p5
  have cl448 : col 37 ≠ 2 → col 29 ≠ 0 → col 10 ≠ 1 → col 20 ≠ 1 → col 23 ≠ 0 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl447 hu a0 a2 a4
    let p1 := fun hu => cl422 hu a5
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl417 hu p2
    let p4 := of_not_ne (fun hu => cl150 p3 hu a0)
    let p5 := fun hu => cl409 hu p4
    let p6 := of_not_ne (fun hu => cl118 a1 p5 hu)
    let p7 := fun hu => cl356 hu p6
    let p8 := of_not_ne (fun hu => cl82 hu a3 p7)
    let p9 := fun hu => cl189 hu p8
    let p10 := fun hu => cl330 hu p2
    let p11 := fun hu => cl329 hu p6
    let p12 := of_not_ne (fun hu => cl62 p10 hu p11)
    let p13 := fun hu => cl187 hu p12
    let p14 := fun hu => cl194 hu a5
    cl6 p9 p13 p14
  have cl449 : col 33 = 1 → col 21 ≠ 2 → col 39 ≠ 2 → col 11 ≠ 1 → col 22 ≠ 2 → col 3 ≠ 2 → col 19 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl361 hu a0
    let p1 := of_not_ne (fun hu => cl90 hu p0 a4)
    let p2 := fun hu => cl363 p1 hu
    let p3 := of_not_ne (fun hu => cl158 p2 hu a2)
    let p4 := fun hu => cl259 hu p3
    let p5 := fun hu => cl289 hu p3
    let p6 := fun hu => cl211 hu a0
    let p7 := of_not_ne (fun hu => cl14 hu p6 a5)
    let p8 := fun hu => cl207 p7 hu
    let p9 := of_not_ne (fun hu => cl86 p8 hu a1)
    let p10 := fun hu => cl238 hu p9
    let p11 := fun hu => cl204 p7 hu
    let p12 := of_not_ne (fun hu => cl78 p11 a6 hu)
    let p13 := fun hu => cl236 hu p12
    let p14 := of_not_ne (fun hu => cl26 hu p10 p13)
    let p15 := fun hu => cl240 p14 hu
    let p16 := fun hu => cl352 hu p9
    let p17 := fun hu => cl357 p1 hu
    let p18 := of_not_ne (fun hu => cl448 hu p15 p5 p16 p17 a7)
    let p19 := fun hu => cl287 hu p18
    let p20 := of_not_ne (fun hu => cl42 hu p5 p19)
    let p21 := fun hu => cl282 p20 hu
    let p22 := fun hu => cl410 hu p18
    let p23 := of_not_ne (fun hu => cl118 p15 hu p22)
    let p24 := fun hu => cl403 p23 hu
    let p25 := of_not_ne (fun hu => cl126 p21 p24 hu)
    let p26 := fun hu => cl257 hu p25
    let p27 := of_not_ne (fun hu => cl34 hu p4 p26)
    let p28 := fun hu => cl243 hu p27
    let p29 := fun hu => cl250 hu p23
    let p30 := fun hu => cl406 p23 hu
    let p31 := fun hu => cl350 p12 hu
    let p32 := of_not_ne (fun hu => cl142 hu p30 p31)
    let p33 := fun hu => cl294 hu p32
    let p34 := of_not_ne (fun hu => cl46 p33 a3 hu)
    let p35 := fun hu => cl248 hu p34
    cl30 p28 p29 p35
  have cl450 : col 29 = 1 → col 8 ≠ 0 → col 28 ≠ 2 → col 6 ≠ 0 → col 11 ≠ 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl241 hu a0
    let p1 := of_not_ne (fun hu => cl26 a3 p0 hu)
    let p2 := fun hu => cl236 p1 hu
    let p3 := of_not_ne (fun hu => cl78 hu a5 p2)
    let p4 := fun hu => cl348 p3 hu
    let p5 := fun hu => cl406 a0 hu
    let p6 := of_not_ne (fun hu => cl142 p4 p5 hu)
    let p7 := fun hu => cl296 hu p6
    let p8 := of_not_ne (fun hu => cl46 hu a4 p7)
    let p9 := fun hu => cl291 p8 hu
    let p10 := of_not_ne (fun hu => cl114 p9 hu a2)
    let p11 := fun hu => cl253 hu p10
    let p12 := fun hu => cl246 hu p8
    let p13 := fun hu => cl250 hu a0
    let p14 := of_not_ne (fun hu => cl30 p12 p13 hu)
    let p15 := fun hu => cl245 p14 hu
    cl34 a1 p11 p15
  have cl451 : col 37 = 2 → col 29 ≠ 1 → col 10 ≠ 0 → col 8 ≠ 0 → col 28 ≠ 2 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl410 hu a0
    let p1 := of_not_ne (fun hu => cl118 hu a1 p0)
    let p2 := fun hu => cl402 p1 hu
    let p3 := fun hu => cl287 hu a0
    let p4 := of_not_ne (fun hu => cl42 a2 hu p3)
    let p5 := fun hu => cl283 p4 hu
    let p6 := of_not_ne (fun hu => cl126 p2 p5 hu)
    let p7 := fun hu => cl257 hu p6
    let p8 := of_not_ne (fun hu => cl34 a3 hu p7)
    let p9 := fun hu => cl253 p8 hu
    let p10 := of_not_ne (fun hu => cl114 hu p9 a4)
    let p11 := fun hu => cl291 hu p10
    let p12 := fun hu => cl249 hu p1
    let p13 := fun hu => cl244 hu p8
    let p14 := of_not_ne (fun hu => cl30 p12 p13 hu)
    let p15 := fun hu => cl248 p14 hu
    cl46 p11 a5 p15
  have cl452 : col 37 = 1 → col 10 ≠ 0 → col 23 ≠ 1 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl418 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu p0 a3)
    let p2 := fun hu => cl372 hu p1
    let p3 := fun hu => cl286 hu a0
    let p4 := of_not_ne (fun hu => cl42 a1 p3 hu)
    let p5 := fun hu => cl281 p4 hu
    cl94 p2 a2 p5
  have cl453 : col 2 = 2 → col 14 ≠ 1 → col 39 ≠ 2 → col 11 ≠ 1 → col 22 ≠ 2 → col 3 ≠ 2 → col 19 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl197 a0 hu
    let p1 := fun hu => cl449 hu p0 a2 a3 a4 a5 a6 a7
    let p2 := fun hu => cl203 a0 hu
    let p3 := of_not_ne (fun hu => cl134 hu p1 p2)
    let p4 := fun hu => cl360 hu p3
    let p5 := of_not_ne (fun hu => cl90 p4 hu a4)
    let p6 := fun hu => cl364 p5 hu
    let p7 := of_not_ne (fun hu => cl158 hu p6 a2)
    let p8 := fun hu => cl288 hu p7
    let p9 := fun hu => cl358 p5 hu
    let p10 := fun hu => cl422 hu a7
    let p11 := fun hu => cl452 hu p8 p9 p10
    let p12 := fun hu => cl258 hu p7
    let p13 := fun hu => cl321 hu p3
    let p14 := of_not_ne (fun hu => cl58 p13 a1 hu)
    let p15 := fun hu => cl320 p14 hu
    let p16 := of_not_ne (fun hu => cl442 a0 hu p1 a5)
    let p17 := fun hu => cl237 hu p16
    let p18 := fun hu => cl450 hu p12 p15 p17 a3 a6
    let p19 := fun hu => cl451 hu p18 p8 p12 p15 a3
    let p20 := of_not_ne (fun hu => cl150 hu p11 p19)
    let p21 := fun hu => cl417 p20 hu
    let p22 := of_not_ne (fun hu => cl154 p21 hu p10)
    let p23 := fun hu => cl331 hu p22
    let p24 := fun hu => cl408 hu p20
    let p25 := of_not_ne (fun hu => cl118 p24 p18 hu)
    let p26 := fun hu => cl329 hu p25
    let p27 := of_not_ne (fun hu => cl62 hu p23 p26)
    let p28 := fun hu => cl186 hu p27
    let p29 := fun hu => cl351 hu p16
    let p30 := fun hu => cl356 hu p25
    let p31 := of_not_ne (fun hu => cl82 p29 hu p30)
    let p32 := fun hu => cl190 hu p31
    let p33 := fun hu => cl185 hu a0
    cl6 p28 p32 p33
  have cl454 : col 39 = 0 → col 33 ≠ 0 → col 14 ≠ 1 → col 22 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl363 hu a0
    let p1 := of_not_ne (fun hu => cl90 p0 hu a3)
    let p2 := fun hu => cl361 p1 hu
    let p3 := fun hu => cl324 hu a0
    let p4 := of_not_ne (fun hu => cl58 p3 a2 hu)
    let p5 := fun hu => cl323 p4 hu
    cl134 a1 p2 p5
  have cl455 : col 33 = 1 → col 23 ≠ 0 → col 10 ≠ 1 → col 8 ≠ 1 → col 20 ≠ 1 → col 39 ≠ 2 → col 11 ≠ 1 → col 22 ≠ 2 → col 3 ≠ 2 → col 19 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl449 a0 hu a5 a6 a7 a8 a9 a10)
    let p1 := fun hu => cl353 hu p0
    let p2 := of_not_ne (fun hu => cl82 hu a4 p1)
    let p3 := fun hu => cl354 p2 hu
    let p4 := of_not_ne (fun hu => cl448 hu p3 a2 a4 a1 a10)
    let p5 := fun hu => cl287 hu p4
    let p6 := of_not_ne (fun hu => cl42 hu a2 p5)
    let p7 := fun hu => cl282 p6 hu
    let p8 := fun hu => cl410 hu p4
    let p9 := of_not_ne (fun hu => cl118 p3 hu p8)
    let p10 := fun hu => cl403 p9 hu
    let p11 := of_not_ne (fun hu => cl126 p7 p10 hu)
    let p12 := fun hu => cl257 hu p11
    let p13 := of_not_ne (fun hu => cl34 hu a3 p12)
    let p14 := fun hu => cl243 hu p13
    let p15 := fun hu => cl250 hu p9
    let p16 := fun hu => cl406 p9 hu
    let p17 := fun hu => cl211 hu a0
    let p18 := of_not_ne (fun hu => cl14 hu p17 a8)
    let p19 := fun hu => cl204 p18 hu
    let p20 := of_not_ne (fun hu => cl78 p19 a9 hu)
    let p21 := fun hu => cl350 p20 hu
    let p22 := of_not_ne (fun hu => cl142 hu p16 p21)
    let p23 := fun hu => cl294 hu p22
    let p24 := of_not_ne (fun hu => cl46 p23 a6 hu)
    let p25 := fun hu => cl248 hu p24
    cl30 p14 p15 p25
  have cl456 : col 37 = 2 → col 14 ≠ 2 → col 10 ≠ 1 → col 8 ≠ 1 → col 33 ≠ 0 → col 2 ≠ 1 → col 9 = 1 → col 3 ≠ 2 → col 19 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl287 hu a0
    let p1 := of_not_ne (fun hu => cl42 hu a2 p0)
    let p2 := fun hu => cl282 p1 hu
    let p3 := fun hu => cl410 hu a0
    let p4 := fun hu => cl194 hu a9
    let p5 := of_not_ne (fun hu => cl440 hu a4 a5 p3 a7 a8 p4)
    let p6 := fun hu => cl240 p5 hu
    let p7 := of_not_ne (fun hu => cl118 p6 hu p3)
    let p8 := fun hu => cl403 p7 hu
    let p9 := of_not_ne (fun hu => cl126 p2 p8 hu)
    let p10 := fun hu => cl257 hu p9
    let p11 := of_not_ne (fun hu => cl34 hu a3 p10)
    let p12 := fun hu => cl243 hu p11
    let p13 := fun hu => cl250 hu p7
    let p14 := fun hu => cl406 p7 hu
    let p15 := fun hu => cl438 hu a6 p3 a1 a7 a8 a9
    let p16 := of_not_ne (fun hu => cl142 hu p14 p15)
    let p17 := fun hu => cl294 hu p16
    let p18 := fun hu => cl262 a6 hu
    let p19 := of_not_ne (fun hu => cl46 p17 p18 hu)
    let p20 := fun hu => cl248 hu p19
    cl30 p12 p13 p20
  have cl457 : col 14 ≠ 1 → col 2 ≠ 1 → col 9 = 1 → col 22 ≠ 2 → col 3 ≠ 2 → col 19 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl446 hu a2 a4 a5 a6
    let p1 := fun hu => cl262 a2 hu
    let p2 := fun hu => cl453 hu a0 p0 p1 a3 a4 a5 a6
    let p3 := of_not_ne (fun hu => cl10 hu a1 p2)
    let p4 := fun hu => cl201 p3 hu
    let p5 := fun hu => cl454 hu p4 a0 a3
    let p6 := of_not_ne (fun hu => cl158 p5 hu p0)
    let p7 := fun hu => cl364 hu p6
    let p8 := of_not_ne (fun hu => cl90 hu p7 a3)
    let p9 := fun hu => cl357 p8 hu
    let p10 := fun hu => cl289 hu p6
    let p11 := fun hu => cl259 hu p6
    let p12 := fun hu => cl183 hu p3
    let p13 := fun hu => cl194 hu a6
    let p14 := of_not_ne (fun hu => cl6 p12 hu p13)
    let p15 := fun hu => cl190 p14 hu
    let p16 := fun hu => cl455 hu p9 p10 p11 p15 p0 p1 a3 a4 a5 a6
    let p17 := of_not_ne (fun hu => cl134 p4 p16 hu)
    let p18 := fun hu => cl323 hu p17
    let p19 := fun hu => cl456 hu p18 p10 p11 p4 a1 a2 a4 a5 a6
    let p20 := of_not_ne (fun hu => cl448 p19 hu p10 p15 p9 a6)
    let p21 := fun hu => cl240 hu p20
    let p22 := fun hu => cl120 p20 hu
    cl440 p21 p4 a1 p22 a4 a5 p13
  have cl458 : col 2 ≠ 1 → col 9 = 1 → col 22 ≠ 2 → col 3 ≠ 2 → col 19 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl457 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl325 p0 hu
    let p2 := fun hu => cl446 hu a1 a3 a4 a5
    let p3 := of_not_ne (fun hu => cl158 hu p1 p2)
    let p4 := fun hu => cl288 hu p3
    let p5 := fun hu => cl363 hu p3
    let p6 := of_not_ne (fun hu => cl90 p5 hu a2)
    let p7 := fun hu => cl358 p6 hu
    let p8 := fun hu => cl422 hu a5
    let p9 := fun hu => cl452 hu p4 p7 p8
    let p10 := fun hu => cl258 hu p3
    let p11 := fun hu => cl316 p0 hu
    let p12 := fun hu => cl398 hu a5
    let p13 := of_not_ne (fun hu => cl110 hu p11 p12)
    let p14 := fun hu => cl274 a1 hu
    let p15 := fun hu => cl61 p0 hu
    let p16 := of_not_ne (fun hu => cl437 p13 hu p14 p15)
    let p17 := fun hu => cl116 p16 hu
    let p18 := fun hu => cl198 hu p13
    let p19 := of_not_ne (fun hu => cl10 p18 a0 hu)
    let p20 := fun hu => cl322 p0 hu
    let p21 := of_not_ne (fun hu => cl442 p19 hu p20 a3)
    let p22 := fun hu => cl237 hu p21
    let p23 := fun hu => cl262 a1 hu
    let p24 := fun hu => cl450 hu p10 p17 p22 p23 a4
    let p25 := fun hu => cl451 hu p24 p4 p10 p17 p23
    let p26 := of_not_ne (fun hu => cl150 hu p9 p25)
    let p27 := fun hu => cl417 p26 hu
    let p28 := of_not_ne (fun hu => cl154 p27 hu p8)
    let p29 := fun hu => cl331 hu p28
    let p30 := fun hu => cl408 hu p26
    let p31 := of_not_ne (fun hu => cl118 p30 p24 hu)
    let p32 := fun hu => cl329 hu p31
    let p33 := of_not_ne (fun hu => cl62 hu p29 p32)
    let p34 := fun hu => cl186 hu p33
    let p35 := fun hu => cl351 hu p21
    let p36 := fun hu => cl356 hu p31
    let p37 := of_not_ne (fun hu => cl82 p35 hu p36)
    let p38 := fun hu => cl190 hu p37
    let p39 := fun hu => cl194 hu a5
    cl6 p34 p38 p39
  have cl459 : col 39 = 0 → col 37 = 1 → col 22 ≠ 2 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl363 hu a0
    let p1 := of_not_ne (fun hu => cl90 p0 hu a2)
    let p2 := fun hu => cl288 hu a0
    let p3 := of_not_ne (fun hu => cl452 a1 p2 hu a3)
    cl358 p1 p3
  have cl460 : col 39 = 1 → col 14 ≠ 0 → col 33 ≠ 1 → col 22 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl364 hu a0
    let p1 := of_not_ne (fun hu => cl90 hu p0 a3)
    let p2 := fun hu => cl360 p1 hu
    let p3 := fun hu => cl325 hu a0
    let p4 := of_not_ne (fun hu => cl58 a1 p3 hu)
    let p5 := fun hu => cl323 p4 hu
    cl134 p2 a2 p5
  have cl461 : col 29 = 1 → col 8 ≠ 0 → col 28 ≠ 2 → col 20 ≠ 0 → col 21 ≠ 1 → col 11 ≠ 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl450 a0 a1 a2 hu a5 a6)
    let p1 := fun hu => cl237 p0 hu
    let p2 := fun hu => cl355 hu a0
    let p3 := of_not_ne (fun hu => cl82 a3 p2 hu)
    let p4 := fun hu => cl353 p3 hu
    cl86 p1 a4 p4
  have cl462 : col 40 = 2 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl444 hu a1
    let p1 := fun hu => cl278 hu a0
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl368 hu a0
    let p4 := fun hu => cl215 hu a0
    let p5 := fun hu => cl427 hu
    let p6 := fun hu => cl233 hu a1
    let p7 := of_not_ne (fun hu => cl22 p5 hu p6)
    let p8 := fun hu => cl226 p7 hu
    let p9 := of_not_ne (fun hu => cl458 hu p2 p3 p4 p8 a2)
    let p10 := fun hu => cl184 hu p9
    let p11 := fun hu => cl194 hu a2
    let p12 := of_not_ne (fun hu => cl6 hu p10 p11)
    let p13 := fun hu => cl186 p12 hu
    let p14 := fun hu => cl199 p9 hu
    let p15 := fun hu => cl398 hu a2
    let p16 := of_not_ne (fun hu => cl110 hu p14 p15)
    let p17 := fun hu => cl315 hu p16
    let p18 := fun hu => cl202 p9 hu
    let p19 := fun hu => cl460 hu p17 p18 p3
    let p20 := fun hu => cl446 hu p2 p4 p8 a2
    let p21 := of_not_ne (fun hu => cl158 hu p19 p20)
    let p22 := fun hu => cl422 hu a2
    let p23 := fun hu => cl459 p21 hu p3 p22
    let p24 := fun hu => cl258 hu p21
    let p25 := fun hu => cl393 p16 hu
    let p26 := fun hu => cl274 p2 hu
    let p27 := of_not_ne (fun hu => cl130 p25 p26 hu)
    let p28 := fun hu => cl401 hu p27
    let p29 := fun hu => cl189 p12 hu
    let p30 := fun hu => cl196 p9 hu
    let p31 := fun hu => cl262 p2 hu
    let p32 := fun hu => cl461 hu p24 p28 p29 p30 p31 p8
    let p33 := fun hu => cl288 hu p21
    let p34 := fun hu => cl451 hu p32 p33 p24 p28 p31
    let p35 := of_not_ne (fun hu => cl150 hu p23 p34)
    let p36 := fun hu => cl417 p35 hu
    let p37 := of_not_ne (fun hu => cl154 p36 hu p22)
    let p38 := fun hu => cl331 hu p37
    let p39 := fun hu => cl408 hu p35
    let p40 := of_not_ne (fun hu => cl118 p39 p32 hu)
    let p41 := fun hu => cl329 hu p40
    cl62 p13 p38 p41
  have cl463 : col 29 = 2 → col 2 = 1 → col 39 = 0 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl258 hu a2
    let p1 := fun hu => cl427 hu
    let p2 := fun hu => cl233 hu a3
    let p3 := of_not_ne (fun hu => cl22 p1 hu p2)
    let p4 := fun hu => cl226 p3 hu
    let p5 := fun hu => cl202 a1 hu
    let p6 := fun hu => cl184 hu a1
    let p7 := fun hu => cl194 hu a4
    let p8 := of_not_ne (fun hu => cl6 hu p6 p7)
    let p9 := fun hu => cl186 p8 hu
    let p10 := fun hu => cl329 hu a0
    let p11 := of_not_ne (fun hu => cl62 p9 hu p10)
    let p12 := fun hu => cl331 p11 hu
    let p13 := fun hu => cl422 hu a4
    let p14 := of_not_ne (fun hu => cl154 hu p12 p13)
    let p15 := fun hu => cl417 hu p14
    let p16 := fun hu => cl410 a0 hu
    let p17 := of_not_ne (fun hu => cl150 p15 hu p16)
    let p18 := of_not_ne (fun hu => cl459 a2 p17 hu p13)
    let p19 := fun hu => cl362 p18 hu
    let p20 := of_not_ne (fun hu => cl134 hu p5 p19)
    let p21 := fun hu => cl210 hu p20
    let p22 := fun hu => cl288 hu a2
    let p23 := of_not_ne (fun hu => cl452 p17 p22 hu p13)
    let p24 := fun hu => cl370 p23 hu
    let p25 := fun hu => cl392 hu a4
    let p26 := of_not_ne (fun hu => cl106 hu p24 p25)
    let p27 := fun hu => cl387 p26 hu
    let p28 := fun hu => cl462 hu a3 a4
    let p29 := of_not_ne (fun hu => cl162 p27 hu p28)
    let p30 := fun hu => cl214 hu p29
    let p31 := of_not_ne (fun hu => cl14 p21 p30 hu)
    let p32 := fun hu => cl206 p31 hu
    let p33 := of_not_ne (fun hu => cl78 hu p4 p32)
    let p34 := fun hu => cl348 p33 hu
    let p35 := fun hu => cl407 a0 hu
    let p36 := of_not_ne (fun hu => cl142 p34 hu p35)
    let p37 := fun hu => cl295 hu p36
    let p38 := fun hu => cl444 hu a3
    let p39 := fun hu => cl277 hu p29
    let p40 := of_not_ne (fun hu => cl38 p38 p39 hu)
    let p41 := fun hu => cl263 p40 hu
    let p42 := of_not_ne (fun hu => cl46 hu p37 p41)
    let p43 := fun hu => cl246 hu p42
    let p44 := fun hu => cl251 hu a0
    let p45 := of_not_ne (fun hu => cl30 p43 hu p44)
    let p46 := fun hu => cl244 p45 hu
    let p47 := fun hu => cl291 p42 hu
    let p48 := fun hu => cl199 a1 hu
    let p49 := fun hu => cl398 hu a4
    let p50 := of_not_ne (fun hu => cl110 hu p48 p49)
    let p51 := fun hu => cl393 p50 hu
    let p52 := fun hu => cl275 p40 hu
    let p53 := of_not_ne (fun hu => cl130 p51 hu p52)
    let p54 := fun hu => cl400 hu p53
    let p55 := of_not_ne (fun hu => cl114 p47 p54 hu)
    let p56 := fun hu => cl254 hu p55
    cl34 p0 p46 p56
  have cl464 : col 9 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl433 hu
    let p2 := fun hu => cl431 hu
    let p3 := fun hu => cl266 a0 hu
    let p4 := of_not_ne (fun hu => cl70 hu p2 p3)
    let p5 := fun hu => cl339 p4 hu
    let p6 := fun hu => cl427 hu
    let p7 := fun hu => cl233 hu a1
    let p8 := of_not_ne (fun hu => cl22 p6 hu p7)
    let p9 := fun hu => cl229 p8 hu
    let p10 := of_not_ne (fun hu => cl102 p5 p9 hu)
    let p11 := fun hu => cl380 p10 hu
    let p12 := of_not_ne (fun hu => cl122 hu p1 p11)
    let p13 := fun hu => cl309 hu p12
    let p14 := fun hu => cl428 hu
    let p15 := fun hu => cl383 p10 hu
    let p16 := of_not_ne (fun hu => cl146 p14 hu p15)
    let p17 := fun hu => cl313 hu p16
    let p18 := of_not_ne (fun hu => cl54 p13 p17 hu)
    let p19 := fun hu => cl308 p18 hu
    let p20 := of_not_ne (fun hu => cl66 hu p0 p19)
    let p21 := fun hu => cl333 p20 hu
    let p22 := fun hu => cl432 hu
    let p23 := fun hu => cl269 a0 hu
    let p24 := of_not_ne (fun hu => cl74 hu p22 p23)
    let p25 := fun hu => cl300 hu p24
    let p26 := fun hu => cl299 hu p18
    let p27 := of_not_ne (fun hu => cl50 p25 hu p26)
    let p28 := fun hu => cl304 p27 hu
    let p29 := fun hu => cl272 a0 hu
    cl98 p21 p28 p29
  have cl465 : col 2 = 1 → col 39 = 0 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl258 hu a1
    let p1 := fun hu => cl199 a0 hu
    let p2 := fun hu => cl398 hu a3
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl393 p3 hu
    let p5 := fun hu => cl444 hu a2
    let p6 := fun hu => cl464 hu a2
    let p7 := of_not_ne (fun hu => cl38 p5 hu p6)
    let p8 := fun hu => cl274 p7 hu
    let p9 := of_not_ne (fun hu => cl130 p4 p8 hu)
    let p10 := fun hu => cl401 hu p9
    let p11 := fun hu => cl184 hu a0
    let p12 := fun hu => cl194 hu a3
    let p13 := of_not_ne (fun hu => cl6 hu p11 p12)
    let p14 := fun hu => cl189 p13 hu
    let p15 := fun hu => cl196 a0 hu
    let p16 := fun hu => cl262 p7 hu
    let p17 := fun hu => cl427 hu
    let p18 := fun hu => cl233 hu a2
    let p19 := of_not_ne (fun hu => cl22 p17 hu p18)
    let p20 := fun hu => cl226 p19 hu
    let p21 := fun hu => cl461 hu p0 p10 p14 p15 p16 p20
    let p22 := fun hu => cl463 hu a0 a1 a2 a3
    let p23 := of_not_ne (fun hu => cl118 hu p21 p22)
    let p24 := fun hu => cl408 p23 hu
    let p25 := fun hu => cl288 hu a1
    let p26 := fun hu => cl277 p7 hu
    let p27 := fun hu => cl462 hu a2 a3
    let p28 := of_not_ne (fun hu => cl162 hu p26 p27)
    let p29 := fun hu => cl387 hu p28
    let p30 := fun hu => cl392 hu a3
    let p31 := of_not_ne (fun hu => cl106 p29 hu p30)
    let p32 := fun hu => cl370 hu p31
    let p33 := fun hu => cl422 hu a3
    let p34 := fun hu => cl452 hu p25 p32 p33
    let p35 := fun hu => cl451 hu p21 p25 p0 p10 p16
    cl150 p24 p34 p35
  have cl466 : col 6 = 0 → col 2 ≠ 1 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl237 a0 hu
    let p1 := fun hu => cl444 hu a2
    let p2 := fun hu => cl464 hu a2
    let p3 := of_not_ne (fun hu => cl38 p1 hu p2)
    let p4 := fun hu => cl277 p3 hu
    let p5 := fun hu => cl462 hu a2 a3
    let p6 := of_not_ne (fun hu => cl162 hu p4 p5)
    let p7 := fun hu => cl213 hu p6
    let p8 := fun hu => cl234 a0 hu
    let p9 := fun hu => cl427 hu
    let p10 := fun hu => cl233 hu a2
    let p11 := of_not_ne (fun hu => cl22 p9 hu p10)
    let p12 := fun hu => cl226 p11 hu
    let p13 := of_not_ne (fun hu => cl78 p8 p12 hu)
    let p14 := fun hu => cl206 hu p13
    let p15 := of_not_ne (fun hu => cl14 p7 hu p14)
    let p16 := fun hu => cl211 p15 hu
    let p17 := fun hu => cl442 hu p0 p16 p14
    let p18 := of_not_ne (fun hu => cl10 hu a1 p17)
    let p19 := of_not_ne (fun hu => cl458 a1 p3 hu p14 p12 a3)
    let p20 := fun hu => cl362 p19 hu
    let p21 := of_not_ne (fun hu => cl134 hu p16 p20)
    cl201 p18 p21
  have cl467 : col 28 ≠ 2 → col 29 ≠ 2 → col 6 ≠ 0 → col 37 ≠ 1 → col 10 ≠ 0 → col 8 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl444 hu a6
    let p1 := fun hu => cl464 hu a6
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl262 p2 hu
    let p4 := fun hu => cl427 hu
    let p5 := fun hu => cl233 hu a6
    let p6 := of_not_ne (fun hu => cl22 p4 hu p5)
    let p7 := fun hu => cl226 p6 hu
    let p8 := fun hu => cl450 hu a5 a0 a2 p3 p7
    let p9 := of_not_ne (fun hu => cl118 hu p8 a1)
    let p10 := fun hu => cl451 hu p8 a4 a5 a0 p3
    let p11 := of_not_ne (fun hu => cl150 hu a3 p10)
    cl408 p9 p11
  have cl468 : col 28 = 2 → col 14 ≠ 0 → col 32 ≠ 1 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl320 hu a0
    let p1 := of_not_ne (fun hu => cl58 a1 hu p0)
    let p2 := fun hu => cl116 hu a0
    let p3 := fun hu => cl437 hu p2 a2 p0
    let p4 := of_not_ne (fun hu => cl110 p3 hu a3)
    cl316 p1 p4
  have cl469 : col 39 = 0 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl465 hu a0 a1 a2
    let p1 := fun hu => cl288 hu a0
    let p2 := fun hu => cl444 hu a1
    let p3 := fun hu => cl464 hu a1
    let p4 := of_not_ne (fun hu => cl38 p2 hu p3)
    let p5 := fun hu => cl277 p4 hu
    let p6 := fun hu => cl462 hu a1 a2
    let p7 := of_not_ne (fun hu => cl162 hu p5 p6)
    let p8 := fun hu => cl387 hu p7
    let p9 := fun hu => cl392 hu a2
    let p10 := of_not_ne (fun hu => cl106 p8 hu p9)
    let p11 := fun hu => cl370 hu p10
    let p12 := fun hu => cl422 hu a2
    let p13 := fun hu => cl452 hu p1 p11 p12
    let p14 := fun hu => cl258 hu a0
    let p15 := fun hu => cl324 hu a0
    let p16 := fun hu => cl274 p4 hu
    let p17 := fun hu => cl398 hu a2
    let p18 := fun hu => cl468 hu p15 p16 p17
    let p19 := fun hu => cl466 hu p0 a1 a2
    let p20 := fun hu => cl262 p4 hu
    let p21 := fun hu => cl427 hu
    let p22 := fun hu => cl233 hu a1
    let p23 := of_not_ne (fun hu => cl22 p21 hu p22)
    let p24 := fun hu => cl226 p23 hu
    let p25 := fun hu => cl450 hu p14 p18 p19 p20 p24
    let p26 := fun hu => cl451 hu p25 p1 p14 p18 p20
    let p27 := of_not_ne (fun hu => cl150 hu p13 p26)
    let p28 := fun hu => cl417 p27 hu
    let p29 := of_not_ne (fun hu => cl154 p28 hu p12)
    let p30 := fun hu => cl331 hu p29
    let p31 := of_not_ne (fun hu => cl467 p18 hu p19 p13 p1 p14 a1)
    let p32 := fun hu => cl329 hu p31
    let p33 := of_not_ne (fun hu => cl62 hu p30 p32)
    let p34 := fun hu => cl186 hu p33
    let p35 := fun hu => cl194 hu a2
    let p36 := of_not_ne (fun hu => cl6 p34 hu p35)
    let p37 := fun hu => cl190 p36 hu
    let p38 := fun hu => cl356 hu p31
    let p39 := of_not_ne (fun hu => cl82 hu p37 p38)
    let p40 := fun hu => cl351 p39 hu
    let p41 := fun hu => cl242 hu p31
    let p42 := of_not_ne (fun hu => cl26 p19 hu p41)
    let p43 := fun hu => cl238 p42 hu
    let p44 := of_not_ne (fun hu => cl86 p40 p43 hu)
    let p45 := fun hu => cl197 hu p44
    let p46 := of_not_ne (fun hu => cl10 hu p0 p45)
    let p47 := fun hu => cl201 p46 hu
    let p48 := fun hu => cl213 hu p7
    let p49 := fun hu => cl209 hu p44
    let p50 := of_not_ne (fun hu => cl14 p48 hu p49)
    let p51 := fun hu => cl211 p50 hu
    let p52 := of_not_ne (fun hu => cl458 p0 p4 hu p49 p24 a2)
    let p53 := fun hu => cl362 p52 hu
    cl134 p47 p51 p53
  have cl470 : col 1 = 1 → col 21 ≠ 1 → col 20 ≠ 2 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl184 a0 hu
    let p1 := fun hu => cl190 a0 hu
    let p2 := of_not_ne (fun hu => cl82 hu p1 a2)
    let p3 := fun hu => cl351 p2 hu
    let p4 := of_not_ne (fun hu => cl86 p3 a1 hu)
    let p5 := fun hu => cl197 hu p4
    let p6 := of_not_ne (fun hu => cl10 hu p0 p5)
    let p7 := fun hu => cl201 p6 hu
    let p8 := fun hu => cl444 hu a3
    let p9 := fun hu => cl464 hu a3
    let p10 := of_not_ne (fun hu => cl38 p8 hu p9)
    let p11 := fun hu => cl277 p10 hu
    let p12 := fun hu => cl462 hu a3 a4
    let p13 := of_not_ne (fun hu => cl162 hu p11 p12)
    let p14 := fun hu => cl213 hu p13
    let p15 := fun hu => cl209 hu p4
    let p16 := of_not_ne (fun hu => cl14 p14 hu p15)
    let p17 := fun hu => cl211 p16 hu
    let p18 := fun hu => cl427 hu
    let p19 := fun hu => cl233 hu a3
    let p20 := of_not_ne (fun hu => cl22 p18 hu p19)
    let p21 := fun hu => cl226 p20 hu
    let p22 := of_not_ne (fun hu => cl458 p0 p10 hu p15 p21 a4)
    let p23 := fun hu => cl362 p22 hu
    cl134 p7 p17 p23
  have cl471 : col 29 = 2 → col 6 ≠ 0 → col 8 ≠ 0 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl242 hu a0
    let p1 := of_not_ne (fun hu => cl26 a1 hu p0)
    let p2 := fun hu => cl238 p1 hu
    let p3 := fun hu => cl356 hu a0
    let p4 := fun hu => cl470 hu p2 p3 a3 a4
    let p5 := fun hu => cl194 hu a4
    let p6 := of_not_ne (fun hu => cl6 hu p4 p5)
    let p7 := fun hu => cl186 p6 hu
    let p8 := fun hu => cl329 hu a0
    let p9 := of_not_ne (fun hu => cl62 p7 hu p8)
    let p10 := fun hu => cl331 p9 hu
    let p11 := fun hu => cl422 hu a4
    let p12 := of_not_ne (fun hu => cl154 hu p10 p11)
    let p13 := fun hu => cl417 hu p12
    let p14 := fun hu => cl410 a0 hu
    let p15 := of_not_ne (fun hu => cl150 p13 hu p14)
    let p16 := fun hu => cl444 hu a3
    let p17 := fun hu => cl464 hu a3
    let p18 := of_not_ne (fun hu => cl38 p16 hu p17)
    let p19 := fun hu => cl277 p18 hu
    let p20 := fun hu => cl462 hu a3 a4
    let p21 := of_not_ne (fun hu => cl162 hu p19 p20)
    let p22 := fun hu => cl387 hu p21
    let p23 := fun hu => cl392 hu a4
    let p24 := of_not_ne (fun hu => cl106 p22 hu p23)
    let p25 := fun hu => cl370 hu p24
    let p26 := of_not_ne (fun hu => cl452 p15 hu p25 p11)
    let p27 := fun hu => cl282 p26 hu
    let p28 := fun hu => cl404 a0 hu
    let p29 := of_not_ne (fun hu => cl126 p27 hu p28)
    let p30 := fun hu => cl256 hu p29
    let p31 := fun hu => cl469 hu a3 a4
    let p32 := fun hu => cl366 hu p21
    let p33 := fun hu => cl372 hu p12
    let p34 := of_not_ne (fun hu => cl94 p33 p25 hu)
    let p35 := fun hu => cl359 hu p34
    let p36 := of_not_ne (fun hu => cl90 p32 hu p35)
    let p37 := fun hu => cl364 p36 hu
    let p38 := of_not_ne (fun hu => cl158 p31 p37 hu)
    let p39 := fun hu => cl260 hu p38
    cl34 a2 p30 p39
  have cl472 : col 8 = 1 → col 7 ≠ 0 → col 28 ≠ 2 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl253 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a2)
    let p2 := fun hu => cl291 hu p1
    let p3 := fun hu => cl244 hu a0
    let p4 := of_not_ne (fun hu => cl30 a1 p3 hu)
    let p5 := fun hu => cl248 p4 hu
    cl46 p2 a3 p5
  have cl473 : col 6 ≠ 0 → col 28 ≠ 2 → col 8 ≠ 0 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl471 hu a0 a2 a3 a4
    let p1 := fun hu => cl444 hu a3
    let p2 := fun hu => cl464 hu a3
    let p3 := of_not_ne (fun hu => cl38 p1 hu p2)
    let p4 := fun hu => cl277 p3 hu
    let p5 := fun hu => cl462 hu a3 a4
    let p6 := of_not_ne (fun hu => cl162 hu p4 p5)
    let p7 := fun hu => cl387 hu p6
    let p8 := fun hu => cl392 hu a4
    let p9 := of_not_ne (fun hu => cl106 p7 hu p8)
    let p10 := fun hu => cl370 hu p9
    let p11 := fun hu => cl366 hu p6
    let p12 := fun hu => cl469 hu a3 a4
    let p13 := fun hu => cl262 p3 hu
    let p14 := fun hu => cl427 hu
    let p15 := fun hu => cl233 hu a3
    let p16 := of_not_ne (fun hu => cl22 p14 hu p15)
    let p17 := fun hu => cl226 p16 hu
    let p18 := fun hu => cl450 hu a2 a1 a0 p13 p17
    let p19 := of_not_ne (fun hu => cl118 hu p18 p0)
    let p20 := fun hu => cl249 hu p19
    let p21 := fun hu => cl472 hu p20 a1 p13
    let p22 := of_not_ne (fun hu => cl34 a2 p21 hu)
    let p23 := fun hu => cl260 p22 hu
    let p24 := of_not_ne (fun hu => cl158 p12 hu p23)
    let p25 := fun hu => cl364 hu p24
    let p26 := of_not_ne (fun hu => cl90 p11 p25 hu)
    let p27 := fun hu => cl359 p26 hu
    let p28 := of_not_ne (fun hu => cl94 hu p10 p27)
    let p29 := fun hu => cl279 hu p28
    let p30 := fun hu => cl422 hu a4
    let p31 := fun hu => cl452 hu p29 p10 p30
    cl467 a1 p0 a0 p31 p29 a2 a3
  have cl474 : col 28 ≠ 2 → col 8 ≠ 0 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl444 hu a2
    let p1 := fun hu => cl464 hu a2
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl277 p2 hu
    let p4 := fun hu => cl462 hu a2 a3
    let p5 := of_not_ne (fun hu => cl162 hu p3 p4)
    let p6 := fun hu => cl387 hu p5
    let p7 := fun hu => cl392 hu a3
    let p8 := of_not_ne (fun hu => cl106 p6 hu p7)
    let p9 := fun hu => cl370 hu p8
    let p10 := fun hu => cl469 hu a2 a3
    let p11 := of_not_ne (fun hu => cl473 hu a0 a1 a2 a3)
    let p12 := fun hu => cl234 p11 hu
    let p13 := fun hu => cl427 hu
    let p14 := fun hu => cl233 hu a2
    let p15 := of_not_ne (fun hu => cl22 p13 hu p14)
    let p16 := fun hu => cl226 p15 hu
    let p17 := of_not_ne (fun hu => cl78 p12 p16 hu)
    let p18 := fun hu => cl206 hu p17
    let p19 := fun hu => cl446 hu p2 p18 p16 a3
    let p20 := of_not_ne (fun hu => cl158 p10 hu p19)
    let p21 := of_not_ne (fun hu => cl466 p11 hu a2 a3)
    let p22 := fun hu => cl199 p21 hu
    let p23 := fun hu => cl398 hu a3
    let p24 := of_not_ne (fun hu => cl110 hu p22 p23)
    let p25 := fun hu => cl315 hu p24
    let p26 := fun hu => cl202 p21 hu
    let p27 := of_not_ne (fun hu => cl460 p20 p25 p26 hu)
    let p28 := fun hu => cl359 p27 hu
    let p29 := of_not_ne (fun hu => cl94 hu p9 p28)
    let p30 := fun hu => cl372 p29 hu
    let p31 := fun hu => cl184 hu p21
    let p32 := fun hu => cl194 hu a3
    let p33 := of_not_ne (fun hu => cl6 hu p31 p32)
    let p34 := fun hu => cl186 p33 hu
    let p35 := fun hu => cl240 p11 hu
    let p36 := fun hu => cl189 p33 hu
    let p37 := fun hu => cl196 p21 hu
    let p38 := fun hu => cl262 p2 hu
    let p39 := fun hu => cl461 hu a1 a0 p36 p37 p38 p16
    let p40 := of_not_ne (fun hu => cl118 p35 p39 hu)
    let p41 := fun hu => cl329 hu p40
    let p42 := of_not_ne (fun hu => cl62 p34 hu p41)
    let p43 := fun hu => cl331 p42 hu
    let p44 := fun hu => cl422 hu a3
    cl154 p30 p43 p44
  have cl475 : col 8 ≠ 0 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl474 hu a0 a1 a2)
    let p1 := fun hu => cl444 hu a1
    let p2 := fun hu => cl464 hu a1
    let p3 := of_not_ne (fun hu => cl38 p1 hu p2)
    let p4 := fun hu => cl274 p3 hu
    let p5 := fun hu => cl398 hu a2
    let p6 := of_not_ne (fun hu => cl468 p0 hu p4 p5)
    let p7 := fun hu => cl321 p6 hu
    let p8 := fun hu => cl277 p3 hu
    let p9 := fun hu => cl462 hu a1 a2
    let p10 := of_not_ne (fun hu => cl162 hu p8 p9)
    let p11 := fun hu => cl366 hu p10
    let p12 := fun hu => cl469 hu a1 a2
    let p13 := fun hu => cl254 hu p0
    let p14 := of_not_ne (fun hu => cl34 a0 hu p13)
    let p15 := fun hu => cl259 p14 hu
    let p16 := of_not_ne (fun hu => cl158 p12 p15 hu)
    let p17 := fun hu => cl365 hu p16
    let p18 := of_not_ne (fun hu => cl90 p11 hu p17)
    let p19 := fun hu => cl361 p18 hu
    let p20 := fun hu => cl116 hu p0
    let p21 := fun hu => cl320 hu p0
    let p22 := fun hu => cl437 hu p20 p4 p21
    let p23 := of_not_ne (fun hu => cl110 p22 hu p5)
    let p24 := fun hu => cl199 hu p23
    let p25 := fun hu => cl466 hu p24 a1 a2
    let p26 := fun hu => cl471 hu p25 a0 a1 a2
    let p27 := fun hu => cl427 hu
    let p28 := fun hu => cl233 hu a1
    let p29 := of_not_ne (fun hu => cl22 p27 hu p28)
    let p30 := fun hu => cl226 p29 hu
    let p31 := fun hu => cl194 hu a2
    let p32 := of_not_ne (fun hu => cl440 p25 p7 p24 p26 hu p30 p31)
    let p33 := fun hu => cl212 p32 hu
    cl134 p7 p19 p33
  have cl476 : col 22 ≠ 2 → col 28 = 2 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl444 hu a2
    let p1 := fun hu => cl464 hu a2
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl274 p2 hu
    let p4 := fun hu => cl398 hu a3
    let p5 := of_not_ne (fun hu => cl468 a1 hu p3 p4)
    let p6 := fun hu => cl321 p5 hu
    let p7 := fun hu => cl277 p2 hu
    let p8 := fun hu => cl462 hu a2 a3
    let p9 := of_not_ne (fun hu => cl162 hu p7 p8)
    let p10 := fun hu => cl366 hu p9
    let p11 := of_not_ne (fun hu => cl90 p10 hu a0)
    let p12 := fun hu => cl361 p11 hu
    let p13 := fun hu => cl116 hu a1
    let p14 := fun hu => cl320 hu a1
    let p15 := fun hu => cl437 hu p13 p3 p14
    let p16 := of_not_ne (fun hu => cl110 p15 hu p4)
    let p17 := fun hu => cl199 hu p16
    let p18 := fun hu => cl427 hu
    let p19 := fun hu => cl233 hu a2
    let p20 := of_not_ne (fun hu => cl22 p18 hu p19)
    let p21 := fun hu => cl226 p20 hu
    let p22 := of_not_ne (fun hu => cl458 p17 p2 a0 hu p21 a3)
    let p23 := fun hu => cl212 p22 hu
    cl134 p6 p12 p23
  have cl477 : col 28 = 2 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl444 hu a1
    let p1 := fun hu => cl464 hu a1
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl274 p2 hu
    let p4 := fun hu => cl401 a0 hu
    let p5 := of_not_ne (fun hu => cl130 hu p3 p4)
    let p6 := fun hu => cl384 hu p5
    let p7 := fun hu => cl392 hu a2
    let p8 := of_not_ne (fun hu => cl106 p6 hu p7)
    let p9 := fun hu => cl370 hu p8
    let p10 := of_not_ne (fun hu => cl476 hu a0 a1 a2)
    let p11 := fun hu => cl359 p10 hu
    let p12 := of_not_ne (fun hu => cl94 hu p9 p11)
    let p13 := fun hu => cl372 p12 hu
    let p14 := fun hu => cl422 hu a2
    let p15 := of_not_ne (fun hu => cl154 p13 hu p14)
    let p16 := fun hu => cl331 hu p15
    let p17 := fun hu => cl279 hu p12
    let p18 := fun hu => cl452 hu p17 p9 p14
    let p19 := fun hu => cl469 hu a1 a2
    let p20 := fun hu => cl365 p10 hu
    let p21 := of_not_ne (fun hu => cl158 p19 hu p20)
    let p22 := fun hu => cl289 hu p21
    let p23 := of_not_ne (fun hu => cl42 p17 p22 hu)
    let p24 := fun hu => cl287 p23 hu
    let p25 := of_not_ne (fun hu => cl150 hu p18 p24)
    let p26 := fun hu => cl408 hu p25
    let p27 := of_not_ne (fun hu => cl475 hu a1 a2)
    let p28 := fun hu => cl255 p27 hu
    let p29 := fun hu => cl284 p23 hu
    let p30 := of_not_ne (fun hu => cl126 p28 hu p29)
    let p31 := fun hu => cl403 hu p30
    let p32 := of_not_ne (fun hu => cl118 p26 p31 hu)
    let p33 := fun hu => cl329 hu p32
    let p34 := of_not_ne (fun hu => cl62 hu p16 p33)
    let p35 := fun hu => cl186 hu p34
    let p36 := fun hu => cl116 hu a0
    let p37 := fun hu => cl320 hu a0
    let p38 := fun hu => cl437 hu p36 p3 p37
    let p39 := fun hu => cl398 hu a2
    let p40 := of_not_ne (fun hu => cl110 p38 hu p39)
    let p41 := fun hu => cl199 hu p40
    let p42 := fun hu => cl466 hu p41 a1 a2
    let p43 := fun hu => cl242 hu p32
    let p44 := of_not_ne (fun hu => cl26 p42 hu p43)
    let p45 := fun hu => cl238 p44 hu
    let p46 := fun hu => cl356 hu p32
    let p47 := fun hu => cl470 hu p45 p46 a1 a2
    let p48 := fun hu => cl194 hu a2
    cl6 p35 p47 p48
  have cl478 : col 22 = 2 → col 41 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl444 hu a1
    let p1 := fun hu => cl464 hu a1
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl277 p2 hu
    let p4 := fun hu => cl368 a0 hu
    let p5 := of_not_ne (fun hu => cl162 hu p3 p4)
    let p6 := fun hu => cl387 hu p5
    let p7 := fun hu => cl392 hu a2
    let p8 := of_not_ne (fun hu => cl106 p6 hu p7)
    let p9 := fun hu => cl370 hu p8
    let p10 := fun hu => cl359 a0 hu
    let p11 := of_not_ne (fun hu => cl94 hu p9 p10)
    let p12 := fun hu => cl372 p11 hu
    let p13 := fun hu => cl422 hu a2
    let p14 := of_not_ne (fun hu => cl154 p12 hu p13)
    let p15 := fun hu => cl331 hu p14
    let p16 := fun hu => cl279 hu p11
    let p17 := fun hu => cl452 hu p16 p9 p13
    let p18 := fun hu => cl469 hu a1 a2
    let p19 := fun hu => cl365 a0 hu
    let p20 := of_not_ne (fun hu => cl158 p18 hu p19)
    let p21 := fun hu => cl289 hu p20
    let p22 := of_not_ne (fun hu => cl42 p16 p21 hu)
    let p23 := fun hu => cl287 p22 hu
    let p24 := of_not_ne (fun hu => cl150 hu p17 p23)
    let p25 := fun hu => cl408 hu p24
    let p26 := of_not_ne (fun hu => cl475 hu a1 a2)
    let p27 := fun hu => cl255 p26 hu
    let p28 := fun hu => cl284 p22 hu
    let p29 := of_not_ne (fun hu => cl126 p27 hu p28)
    let p30 := fun hu => cl403 hu p29
    let p31 := of_not_ne (fun hu => cl118 p25 p30 hu)
    let p32 := fun hu => cl329 hu p31
    let p33 := of_not_ne (fun hu => cl62 hu p15 p32)
    let p34 := fun hu => cl186 hu p33
    let p35 := fun hu => cl194 hu a2
    let p36 := of_not_ne (fun hu => cl6 p34 hu p35)
    let p37 := fun hu => cl184 p36 hu
    let p38 := fun hu => cl466 hu p37 a1 a2
    let p39 := fun hu => cl242 hu p31
    let p40 := of_not_ne (fun hu => cl26 p38 hu p39)
    let p41 := fun hu => cl356 hu p31
    let p42 := of_not_ne (fun hu => cl470 p36 hu p41 a1 a2)
    cl238 p40 p42
  have cl479 : col 41 = 2 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl475 hu a0 a1)
    let p1 := fun hu => cl252 p0 hu
    let p2 := fun hu => cl477 hu a0 a1
    let p3 := of_not_ne (fun hu => cl114 p1 hu p2)
    let p4 := fun hu => cl319 hu p3
    let p5 := fun hu => cl469 hu a0 a1
    let p6 := fun hu => cl444 hu a0
    let p7 := fun hu => cl464 hu a0
    let p8 := of_not_ne (fun hu => cl38 p6 hu p7)
    let p9 := fun hu => cl277 p8 hu
    let p10 := fun hu => cl462 hu a0 a1
    let p11 := of_not_ne (fun hu => cl162 hu p9 p10)
    let p12 := fun hu => cl366 hu p11
    let p13 := fun hu => cl478 hu a0 a1
    let p14 := of_not_ne (fun hu => cl90 p12 hu p13)
    let p15 := fun hu => cl364 p14 hu
    let p16 := of_not_ne (fun hu => cl158 p5 p15 hu)
    let p17 := fun hu => cl326 hu p16
    let p18 := of_not_ne (fun hu => cl58 hu p4 p17)
    let p19 := fun hu => cl321 p18 hu
    let p20 := fun hu => cl361 p14 hu
    let p21 := fun hu => cl427 hu
    let p22 := fun hu => cl233 hu a0
    let p23 := of_not_ne (fun hu => cl22 p21 hu p22)
    let p24 := fun hu => cl226 p23 hu
    let p25 := of_not_ne (fun hu => cl446 p16 p8 hu p24 a1)
    let p26 := fun hu => cl212 p25 hu
    cl134 p19 p20 p26
  have cl480 : col 9 = 1 → col 19 ≠ 1 → col 33 ≠ 0 → col 39 = 2 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl277 a0 hu
    let p1 := of_not_ne (fun hu => cl446 a3 a0 hu a1 a5)
    let p2 := fun hu => cl215 p1 hu
    let p3 := of_not_ne (fun hu => cl162 hu p0 p2)
    let p4 := fun hu => cl366 hu p3
    let p5 := fun hu => cl212 p1 hu
    let p6 := of_not_ne (fun hu => cl134 a2 hu p5)
    let p7 := fun hu => cl361 hu p6
    cl90 p4 p7 a4
  have cl481 : col 13 = 1 → col 12 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl298 hu a0
    let p1 := of_not_ne (fun hu => cl50 hu p0 a1)
    let p2 := fun hu => cl216 hu p1
    let p3 := fun hu => cl429 hu
    let p4 := fun hu => cl428 hu
    let p5 := fun hu => cl313 a0 hu
    let p6 := of_not_ne (fun hu => cl146 p4 p5 hu)
    let p7 := fun hu => cl224 hu p6
    cl18 p2 p3 p7
  have cl482 : col 13 = 0 → col 9 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl306 a0 hu
    let p1 := fun hu => cl430 hu
    let p2 := of_not_ne (fun hu => cl66 p0 p1 hu)
    let p3 := fun hu => cl297 hu a0
    let p4 := of_not_ne (fun hu => cl435 a1 p3 hu)
    cl335 p2 p4
  have cl483 : col 9 = 0 → False := fun a0 =>
    let p0 := fun hu => cl433 hu
    let p1 := fun hu => cl482 hu a0
    let p2 := fun hu => cl267 a0 hu
    let p3 := fun hu => cl432 hu
    let p4 := of_not_ne (fun hu => cl74 p2 p3 hu)
    let p5 := fun hu => cl302 hu p4
    let p6 := fun hu => cl481 hu p5
    let p7 := of_not_ne (fun hu => cl54 p1 p6 hu)
    let p8 := fun hu => cl311 p7 hu
    let p9 := of_not_ne (fun hu => cl122 hu p0 p8)
    let p10 := fun hu => cl378 hu p9
    let p11 := fun hu => cl428 hu
    let p12 := fun hu => cl314 p7 hu
    let p13 := of_not_ne (fun hu => cl146 p11 hu p12)
    let p14 := fun hu => cl382 hu p13
    let p15 := fun hu => cl264 a0 hu
    let p16 := fun hu => cl431 hu
    let p17 := of_not_ne (fun hu => cl70 p15 p16 hu)
    let p18 := fun hu => cl341 p17 hu
    cl102 p10 p14 p18
  have cl484 : col 29 = 2 → col 20 ≠ 2 → col 15 ≠ 1 → col 3 ≠ 2 → col 11 ≠ 1 → col 39 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl329 hu a0
    let p1 := of_not_ne (fun hu => cl62 hu a2 p0)
    let p2 := fun hu => cl410 a0 hu
    let p3 := fun hu => cl404 a0 hu
    let p4 := fun hu => cl251 hu a0
    let p5 := fun hu => cl326 hu a5
    let p6 := fun hu => cl290 hu a5
    let p7 := fun hu => cl260 hu a5
    let p8 := fun hu => cl445 hu p2 p3 a1 p0 p4 p5 p6 p7 a4 a3 a6
    let p9 := fun hu => cl422 hu a6
    let p10 := of_not_ne (fun hu => cl154 hu p8 p9)
    cl330 p1 p10
  have cl485 : col 19 ≠ 1 → col 2 ≠ 1 → col 33 ≠ 0 → col 32 ≠ 1 → col 11 ≠ 1 → col 39 = 2 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl480 hu a0 a2 a5 a6 a7
    let p2 := of_not_ne (fun hu => cl38 p0 p1 hu)
    let p3 := fun hu => cl275 p2 hu
    let p4 := of_not_ne (fun hu => cl130 hu a3 p3)
    let p5 := fun hu => cl384 hu p4
    let p6 := fun hu => cl392 hu a7
    let p7 := of_not_ne (fun hu => cl106 p5 hu p6)
    let p8 := fun hu => cl388 p7 hu
    let p9 := fun hu => cl278 p2 hu
    let p10 := of_not_ne (fun hu => cl162 hu p8 p9)
    let p11 := fun hu => cl366 hu p10
    let p12 := of_not_ne (fun hu => cl90 p11 hu a6)
    let p13 := fun hu => cl361 p12 hu
    let p14 := of_not_ne (fun hu => cl134 a2 p13 hu)
    let p15 := fun hu => cl203 hu p14
    let p16 := of_not_ne (fun hu => cl10 hu a1 p15)
    let p17 := fun hu => cl213 hu p10
    let p18 := fun hu => cl212 hu p14
    let p19 := of_not_ne (fun hu => cl14 p17 hu p18)
    let p20 := fun hu => cl208 p19 hu
    let p21 := fun hu => cl195 p16 hu
    let p22 := of_not_ne (fun hu => cl86 p21 p20 hu)
    let p23 := fun hu => cl353 hu p22
    let p24 := fun hu => cl183 hu p16
    let p25 := fun hu => cl194 hu a7
    let p26 := of_not_ne (fun hu => cl6 p24 hu p25)
    let p27 := fun hu => cl187 p26 hu
    let p28 := fun hu => cl484 hu p23 p27 p18 a4 a5 a7
    let p29 := of_not_ne (fun hu => cl436 p16 p20 hu p28 p25)
    let p30 := fun hu => cl234 p29 hu
    let p31 := of_not_ne (fun hu => cl78 p30 a0 hu)
    let p32 := fun hu => cl263 p2 hu
    let p33 := of_not_ne (fun hu => cl46 hu a4 p32)
    let p34 := fun hu => cl294 p33 hu
    let p35 := fun hu => cl190 p26 hu
    let p36 := of_not_ne (fun hu => cl82 hu p35 p23)
    let p37 := fun hu => cl354 p36 hu
    let p38 := of_not_ne (fun hu => cl118 p37 hu p28)
    let p39 := fun hu => cl406 p38 hu
    let p40 := of_not_ne (fun hu => cl142 p34 p39 hu)
    cl350 p31 p40
  have cl486 : col 9 = 2 → col 40 ≠ 0 → col 32 ≠ 1 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl275 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu a2 p0)
    let p2 := fun hu => cl384 hu p1
    let p3 := fun hu => cl278 a0 hu
    let p4 := of_not_ne (fun hu => cl162 a1 hu p3)
    let p5 := fun hu => cl388 hu p4
    cl106 p2 p5 a3
  have cl487 : col 13 = 2 → col 25 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl433 hu
    let p1 := fun hu => cl311 a0 hu
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl378 hu p2
    let p4 := fun hu => cl428 hu
    let p5 := fun hu => cl314 a0 hu
    let p6 := of_not_ne (fun hu => cl146 p4 hu p5)
    let p7 := fun hu => cl382 hu p6
    cl102 p3 p7 a1
  have cl488 : col 40 = 0 → col 3 ≠ 1 → col 33 ≠ 0 → col 22 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl366 hu a0
    let p1 := of_not_ne (fun hu => cl90 p0 hu a3)
    let p2 := fun hu => cl361 p1 hu
    let p3 := fun hu => cl213 hu a0
    let p4 := of_not_ne (fun hu => cl14 p3 a1 hu)
    let p5 := fun hu => cl212 p4 hu
    cl134 a2 p2 p5
  have cl489 : col 28 ≠ 0 → col 28 ≠ 2 → col 39 = 2 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl479 hu a4
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl375 hu p2
    let p4 := fun hu => cl483 hu
    let p5 := of_not_ne (fun hu => cl114 a0 hu a1)
    let p6 := fun hu => cl400 p5 hu
    let p7 := fun hu => cl326 hu a2
    let p8 := fun hu => cl437 hu a0 p6 p7
    let p9 := fun hu => cl398 hu a4
    let p10 := of_not_ne (fun hu => cl110 p8 hu p9)
    let p11 := fun hu => cl199 hu p10
    let p12 := fun hu => cl319 hu p5
    let p13 := of_not_ne (fun hu => cl58 hu p12 p7)
    let p14 := fun hu => cl321 p13 hu
    let p15 := fun hu => cl292 hu p5
    let p16 := of_not_ne (fun hu => cl485 hu p11 p14 p6 p15 a2 a3 a4)
    let p17 := fun hu => cl205 hu p16
    let p18 := fun hu => cl488 hu p17 p14 a3
    let p19 := fun hu => cl392 hu a4
    let p20 := fun hu => cl486 hu p18 p6 p19
    let p21 := of_not_ne (fun hu => cl38 p4 hu p20)
    let p22 := fun hu => cl271 p21 hu
    let p23 := of_not_ne (fun hu => cl98 p3 p22 hu)
    let p24 := fun hu => cl305 hu p23
    let p25 := fun hu => cl481 hu p24
    let p26 := fun hu => cl427 hu
    let p27 := fun hu => cl226 hu p16
    let p28 := of_not_ne (fun hu => cl22 p26 p27 hu)
    let p29 := fun hu => cl230 p28 hu
    let p30 := fun hu => cl487 hu p29
    let p31 := of_not_ne (fun hu => cl54 hu p25 p30)
    let p32 := fun hu => cl430 hu
    let p33 := fun hu => cl335 hu p23
    let p34 := of_not_ne (fun hu => cl66 hu p32 p33)
    cl306 p31 p34
  have cl490 : col 9 = 1 → col 28 ≠ 2 → col 39 = 2 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl430 hu
    let p2 := fun hu => cl434 hu
    let p3 := fun hu => cl479 hu a4
    let p4 := of_not_ne (fun hu => cl166 hu p2 p3)
    let p5 := fun hu => cl375 hu p4
    let p6 := fun hu => cl271 a0 hu
    let p7 := of_not_ne (fun hu => cl98 p5 p6 hu)
    let p8 := fun hu => cl335 hu p7
    let p9 := of_not_ne (fun hu => cl66 hu p1 p8)
    let p10 := fun hu => cl306 hu p9
    let p11 := fun hu => cl305 hu p7
    let p12 := fun hu => cl481 hu p11
    let p13 := of_not_ne (fun hu => cl54 p10 p12 hu)
    let p14 := of_not_ne (fun hu => cl487 p13 hu)
    let p15 := fun hu => cl230 hu p14
    let p16 := of_not_ne (fun hu => cl22 p0 hu p15)
    let p17 := fun hu => cl226 p16 hu
    let p18 := of_not_ne (fun hu => cl446 a2 a0 hu p17 a4)
    let p19 := fun hu => cl206 p18 hu
    let p20 := of_not_ne (fun hu => cl78 hu p17 p19)
    let p21 := fun hu => cl234 hu p20
    let p22 := of_not_ne (fun hu => cl489 hu a1 a2 a3 a4)
    let p23 := fun hu => cl252 hu p22
    let p24 := fun hu => cl260 hu a2
    let p25 := of_not_ne (fun hu => cl34 p23 hu p24)
    let p26 := fun hu => cl262 a0 hu
    let p27 := of_not_ne (fun hu => cl472 p25 hu a1 p26)
    let p28 := fun hu => cl249 p27 hu
    let p29 := fun hu => cl450 hu p23 a1 p21 p26 p17
    let p30 := of_not_ne (fun hu => cl118 p28 p29 hu)
    let p31 := fun hu => cl242 hu p30
    let p32 := of_not_ne (fun hu => cl26 p21 hu p31)
    let p33 := fun hu => cl238 p32 hu
    let p34 := fun hu => cl209 p18 hu
    let p35 := of_not_ne (fun hu => cl86 hu p33 p34)
    let p36 := fun hu => cl351 hu p35
    let p37 := fun hu => cl356 hu p30
    let p38 := of_not_ne (fun hu => cl82 p36 hu p37)
    let p39 := fun hu => cl190 hu p38
    let p40 := fun hu => cl194 hu a4
    let p41 := of_not_ne (fun hu => cl6 hu p39 p40)
    let p42 := fun hu => cl256 p25 hu
    let p43 := fun hu => cl404 p30 hu
    let p44 := of_not_ne (fun hu => cl126 hu p42 p43)
    let p45 := fun hu => cl282 hu p44
    let p46 := of_not_ne (fun hu => cl480 a0 p17 hu a2 a3 a4)
    let p47 := fun hu => cl360 hu p46
    let p48 := of_not_ne (fun hu => cl90 p47 hu a3)
    let p49 := fun hu => cl358 p48 hu
    let p50 := fun hu => cl422 hu a4
    let p51 := fun hu => cl452 hu p45 p49 p50
    let p52 := fun hu => cl410 p30 hu
    let p53 := of_not_ne (fun hu => cl150 hu p51 p52)
    let p54 := fun hu => cl417 p53 hu
    let p55 := of_not_ne (fun hu => cl154 p54 hu p50)
    let p56 := fun hu => cl331 hu p55
    let p57 := fun hu => cl329 hu p30
    let p58 := of_not_ne (fun hu => cl62 hu p56 p57)
    cl186 p41 p58
  have cl491 : col 25 = 2 → col 13 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl433 hu
    let p1 := fun hu => cl380 a0 hu
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl309 hu p2
    let p4 := fun hu => cl428 hu
    let p5 := fun hu => cl383 a0 hu
    let p6 := of_not_ne (fun hu => cl146 p4 hu p5)
    let p7 := fun hu => cl313 hu p6
    cl54 p3 p7 a1
  have cl492 : col 28 ≠ 2 → col 39 = 2 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl489 hu a0 a1 a2 a3)
    let p1 := fun hu => cl318 hu p0
    let p2 := fun hu => cl326 hu a1
    let p3 := of_not_ne (fun hu => cl58 p1 hu p2)
    let p4 := fun hu => cl316 p3 hu
    let p5 := fun hu => cl398 hu a3
    let p6 := of_not_ne (fun hu => cl110 hu p4 p5)
    let p7 := fun hu => cl198 hu p6
    let p8 := fun hu => cl399 p0 hu
    let p9 := fun hu => cl483 hu
    let p10 := fun hu => cl490 hu a0 a1 a2 a3
    let p11 := of_not_ne (fun hu => cl38 p9 p10 hu)
    let p12 := fun hu => cl275 p11 hu
    let p13 := of_not_ne (fun hu => cl130 p8 hu p12)
    let p14 := fun hu => cl385 hu p13
    let p15 := fun hu => cl392 hu a3
    let p16 := of_not_ne (fun hu => cl106 hu p14 p15)
    let p17 := fun hu => cl387 p16 hu
    let p18 := fun hu => cl278 p11 hu
    let p19 := of_not_ne (fun hu => cl162 p17 hu p18)
    let p20 := fun hu => cl367 hu p19
    let p21 := of_not_ne (fun hu => cl90 hu p20 a2)
    let p22 := fun hu => cl360 p21 hu
    let p23 := fun hu => cl322 p3 hu
    let p24 := of_not_ne (fun hu => cl134 p22 p23 hu)
    let p25 := fun hu => cl203 hu p24
    let p26 := of_not_ne (fun hu => cl10 p7 hu p25)
    let p27 := fun hu => cl184 hu p26
    let p28 := fun hu => cl194 hu a3
    let p29 := of_not_ne (fun hu => cl6 hu p27 p28)
    let p30 := fun hu => cl186 p29 hu
    let p31 := fun hu => cl214 hu p19
    let p32 := fun hu => cl212 hu p24
    let p33 := of_not_ne (fun hu => cl14 hu p31 p32)
    let p34 := fun hu => cl204 p33 hu
    let p35 := fun hu => cl427 hu
    let p36 := fun hu => cl431 hu
    let p37 := fun hu => cl266 p11 hu
    let p38 := of_not_ne (fun hu => cl70 hu p36 p37)
    let p39 := fun hu => cl339 p38 hu
    let p40 := fun hu => cl432 hu
    let p41 := fun hu => cl269 p11 hu
    let p42 := of_not_ne (fun hu => cl74 hu p40 p41)
    let p43 := fun hu => cl300 hu p42
    let p44 := fun hu => cl434 hu
    let p45 := fun hu => cl479 hu a3
    let p46 := of_not_ne (fun hu => cl166 hu p44 p45)
    let p47 := fun hu => cl375 hu p46
    let p48 := fun hu => cl272 p11 hu
    let p49 := of_not_ne (fun hu => cl98 p47 hu p48)
    let p50 := fun hu => cl304 hu p49
    let p51 := of_not_ne (fun hu => cl50 p43 p50 hu)
    let p52 := fun hu => cl299 p51 hu
    let p53 := fun hu => cl491 hu p52
    let p54 := of_not_ne (fun hu => cl102 p39 hu p53)
    let p55 := fun hu => cl229 hu p54
    let p56 := of_not_ne (fun hu => cl22 p35 p55 hu)
    let p57 := fun hu => cl227 p56 hu
    let p58 := of_not_ne (fun hu => cl78 p34 hu p57)
    let p59 := fun hu => cl235 hu p58
    let p60 := fun hu => cl207 p33 hu
    let p61 := fun hu => cl196 p26 hu
    let p62 := of_not_ne (fun hu => cl86 p60 p61 hu)
    let p63 := fun hu => cl239 hu p62
    let p64 := of_not_ne (fun hu => cl26 hu p59 p63)
    let p65 := fun hu => cl240 p64 hu
    let p66 := fun hu => cl189 p29 hu
    let p67 := fun hu => cl353 hu p62
    let p68 := of_not_ne (fun hu => cl82 p66 hu p67)
    let p69 := fun hu => cl355 p68 hu
    let p70 := of_not_ne (fun hu => cl118 p65 p69 hu)
    let p71 := fun hu => cl329 hu p70
    let p72 := of_not_ne (fun hu => cl62 p30 hu p71)
    let p73 := fun hu => cl331 p72 hu
    let p74 := fun hu => cl422 hu a3
    let p75 := of_not_ne (fun hu => cl154 hu p73 p74)
    let p76 := fun hu => cl417 hu p75
    let p77 := fun hu => cl252 hu p0
    let p78 := fun hu => cl260 hu a1
    let p79 := of_not_ne (fun hu => cl34 p77 hu p78)
    let p80 := fun hu => cl256 p79 hu
    let p81 := fun hu => cl404 p70 hu
    let p82 := of_not_ne (fun hu => cl126 hu p80 p81)
    let p83 := fun hu => cl282 hu p82
    let p84 := fun hu => cl290 hu a1
    let p85 := of_not_ne (fun hu => cl42 p83 hu p84)
    let p86 := fun hu => cl286 p85 hu
    let p87 := fun hu => cl410 p70 hu
    cl150 p76 p86 p87
  have cl493 : col 33 ≠ 0 → col 19 = 1 → col 9 = 2 → col 39 = 2 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl205 hu a1
    let p1 := fun hu => cl488 hu p0 a0 a4
    let p2 := fun hu => cl392 hu a5
    let p3 := of_not_ne (fun hu => cl486 a2 p1 hu p2)
    let p4 := fun hu => cl394 hu p3
    let p5 := fun hu => cl398 hu a5
    let p6 := of_not_ne (fun hu => cl110 hu p4 p5)
    let p7 := fun hu => cl198 hu p6
    let p8 := fun hu => cl315 hu p6
    let p9 := fun hu => cl326 hu a3
    let p10 := of_not_ne (fun hu => cl58 p8 hu p9)
    let p11 := fun hu => cl322 p10 hu
    let p12 := of_not_ne (fun hu => cl134 a0 p11 hu)
    let p13 := fun hu => cl203 hu p12
    let p14 := of_not_ne (fun hu => cl10 p7 hu p13)
    let p15 := fun hu => cl184 hu p14
    let p16 := fun hu => cl194 hu a5
    let p17 := of_not_ne (fun hu => cl6 hu p15 p16)
    let p18 := fun hu => cl186 p17 hu
    let p19 := fun hu => cl235 hu a1
    let p20 := fun hu => cl212 hu p12
    let p21 := of_not_ne (fun hu => cl14 hu p0 p20)
    let p22 := fun hu => cl207 p21 hu
    let p23 := fun hu => cl196 p14 hu
    let p24 := of_not_ne (fun hu => cl86 p22 p23 hu)
    let p25 := fun hu => cl239 hu p24
    let p26 := of_not_ne (fun hu => cl26 hu p19 p25)
    let p27 := fun hu => cl240 p26 hu
    let p28 := fun hu => cl189 p17 hu
    let p29 := fun hu => cl353 hu p24
    let p30 := of_not_ne (fun hu => cl82 p28 hu p29)
    let p31 := fun hu => cl355 p30 hu
    let p32 := of_not_ne (fun hu => cl118 p27 p31 hu)
    let p33 := fun hu => cl329 hu p32
    let p34 := of_not_ne (fun hu => cl62 p18 hu p33)
    let p35 := fun hu => cl331 p34 hu
    let p36 := fun hu => cl422 hu a5
    let p37 := of_not_ne (fun hu => cl154 hu p35 p36)
    let p38 := fun hu => cl417 hu p37
    let p39 := fun hu => cl410 p32 hu
    let p40 := of_not_ne (fun hu => cl150 p38 hu p39)
    let p41 := fun hu => cl286 hu p40
    let p42 := fun hu => cl290 hu a3
    let p43 := of_not_ne (fun hu => cl42 hu p41 p42)
    let p44 := fun hu => cl282 p43 hu
    let p45 := fun hu => cl349 a1 hu
    let p46 := fun hu => cl407 p32 hu
    let p47 := of_not_ne (fun hu => cl142 hu p45 p46)
    let p48 := fun hu => cl294 hu p47
    let p49 := fun hu => cl263 a2 hu
    let p50 := of_not_ne (fun hu => cl46 p48 hu p49)
    let p51 := fun hu => cl247 hu p50
    let p52 := fun hu => cl251 hu p32
    let p53 := of_not_ne (fun hu => cl30 hu p51 p52)
    let p54 := fun hu => cl243 p53 hu
    let p55 := fun hu => cl260 hu a3
    let p56 := of_not_ne (fun hu => cl34 p54 hu p55)
    let p57 := fun hu => cl256 p56 hu
    let p58 := fun hu => cl404 p32 hu
    cl126 p44 p57 p58
  have cl494 : col 33 = 0 → col 40 ≠ 2 → col 28 = 2 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl321 hu a0
    let p1 := fun hu => cl398 hu a4
    let p2 := of_not_ne (fun hu => cl468 a2 p0 hu p1)
    let p3 := fun hu => cl385 hu p2
    let p4 := fun hu => cl392 hu a4
    let p5 := of_not_ne (fun hu => cl106 hu p3 p4)
    let p6 := fun hu => cl360 hu a0
    let p7 := of_not_ne (fun hu => cl90 p6 hu a3)
    let p8 := fun hu => cl367 p7 hu
    let p9 := of_not_ne (fun hu => cl162 hu p8 a1)
    cl387 p5 p9
  have cl495 : col 40 = 0 → col 35 ≠ 0 → col 6 ≠ 0 → col 19 ≠ 1 → col 33 ≠ 0 → col 39 = 2 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl492 hu a5 a6 a7)
    let p1 := fun hu => cl116 hu p0
    let p2 := fun hu => cl387 hu a0
    let p3 := fun hu => cl392 hu a7
    let p4 := of_not_ne (fun hu => cl106 p2 hu p3)
    let p5 := fun hu => cl385 p4 hu
    let p6 := fun hu => cl326 hu a5
    let p7 := fun hu => cl437 hu p1 p5 p6
    let p8 := fun hu => cl398 hu a7
    let p9 := of_not_ne (fun hu => cl110 p7 hu p8)
    let p10 := fun hu => cl199 hu p9
    let p11 := of_not_ne (fun hu => cl485 a3 p10 a4 p5 hu a5 a6 a7)
    let p12 := fun hu => cl295 p11 hu
    let p13 := of_not_ne (fun hu => cl488 a0 hu a4 a6)
    let p14 := fun hu => cl208 p13 hu
    let p15 := fun hu => cl17 p13 hu
    let p16 := fun hu => cl194 hu a7
    let p17 := of_not_ne (fun hu => cl439 p14 a2 a4 p10 hu p15 p16)
    let p18 := fun hu => cl407 p17 hu
    cl142 a1 p12 p18
  have cl496 : col 9 = 2 → col 25 ≠ 2 → col 39 = 2 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl278 a0 hu
    let p1 := of_not_ne (fun hu => cl492 hu a2 a3 a4)
    let p2 := fun hu => cl494 hu p0 p1 a3 a4
    let p3 := fun hu => cl493 p2 hu a0 a2 a3 a4
    let p4 := fun hu => cl427 hu
    let p5 := fun hu => cl431 hu
    let p6 := fun hu => cl266 a0 hu
    let p7 := of_not_ne (fun hu => cl70 hu p5 p6)
    let p8 := fun hu => cl339 p7 hu
    let p9 := of_not_ne (fun hu => cl102 p8 hu a1)
    let p10 := fun hu => cl229 hu p9
    let p11 := of_not_ne (fun hu => cl22 p4 p10 hu)
    let p12 := fun hu => cl227 p11 hu
    let p13 := of_not_ne (fun hu => cl78 hu p3 p12)
    let p14 := fun hu => cl348 p13 hu
    let p15 := fun hu => cl234 hu p13
    let p16 := fun hu => cl495 hu p14 p15 p3 p2 a2 a3 a4
    let p17 := fun hu => cl392 hu a4
    let p18 := of_not_ne (fun hu => cl486 a0 p16 hu p17)
    let p19 := fun hu => cl394 hu p18
    let p20 := fun hu => cl398 hu a4
    let p21 := of_not_ne (fun hu => cl110 hu p19 p20)
    let p22 := fun hu => cl315 hu p21
    let p23 := fun hu => cl204 hu p13
    let p24 := of_not_ne (fun hu => cl162 p16 hu p0)
    let p25 := fun hu => cl214 hu p24
    let p26 := of_not_ne (fun hu => cl14 p23 p25 hu)
    let p27 := fun hu => cl212 p26 hu
    let p28 := of_not_ne (fun hu => cl134 p2 hu p27)
    let p29 := fun hu => cl322 hu p28
    let p30 := fun hu => cl326 hu a2
    cl58 p22 p29 p30
  have cl497 : col 13 ≠ 2 → col 39 = 2 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl479 hu a3
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl375 hu p2
    let p4 := fun hu => cl483 hu
    let p5 := fun hu => cl491 hu a0
    let p6 := fun hu => cl496 hu p5 a1 a2 a3
    let p7 := of_not_ne (fun hu => cl38 p4 hu p6)
    let p8 := fun hu => cl271 p7 hu
    let p9 := of_not_ne (fun hu => cl98 p3 p8 hu)
    let p10 := fun hu => cl305 hu p9
    let p11 := fun hu => cl481 hu p10
    let p12 := of_not_ne (fun hu => cl54 hu p11 a0)
    let p13 := fun hu => cl430 hu
    let p14 := fun hu => cl335 hu p9
    let p15 := of_not_ne (fun hu => cl66 hu p13 p14)
    cl306 p12 p15
  have cl498 : col 9 = 1 → col 39 = 2 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl427 hu
    let p1 := of_not_ne (fun hu => cl497 hu a1 a2 a3)
    let p2 := of_not_ne (fun hu => cl487 p1 hu)
    let p3 := fun hu => cl230 hu p2
    let p4 := of_not_ne (fun hu => cl22 p0 hu p3)
    let p5 := of_not_ne (fun hu => cl492 hu a1 a2 a3)
    let p6 := fun hu => cl274 a0 hu
    let p7 := fun hu => cl398 hu a3
    let p8 := of_not_ne (fun hu => cl468 p5 hu p6 p7)
    let p9 := fun hu => cl321 p8 hu
    let p10 := of_not_ne (fun hu => cl480 a0 hu p9 a1 a2 a3)
    cl226 p4 p10
  have cl499 : col 39 = 2 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl498 hu a0 a1 a2
    let p3 := of_not_ne (fun hu => cl38 p1 p2 hu)
    let p4 := fun hu => cl269 p3 hu
    let p5 := of_not_ne (fun hu => cl74 hu p0 p4)
    let p6 := fun hu => cl300 hu p5
    let p7 := fun hu => cl434 hu
    let p8 := fun hu => cl479 hu a2
    let p9 := of_not_ne (fun hu => cl166 hu p7 p8)
    let p10 := fun hu => cl375 hu p9
    let p11 := fun hu => cl272 p3 hu
    let p12 := of_not_ne (fun hu => cl98 p10 hu p11)
    let p13 := fun hu => cl304 hu p12
    let p14 := of_not_ne (fun hu => cl497 hu a0 a1 a2)
    let p15 := fun hu => cl299 hu p14
    cl50 p6 p13 p15
  have cl500 : col 29 = 1 → col 29 ≠ 0 → col 31 ≠ 2 → col 23 ≠ 0 → col 10 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl403 a0 hu
    let p1 := of_not_ne (fun hu => cl126 hu p0 a2)
    let p2 := fun hu => cl282 hu p1
    let p3 := fun hu => cl355 hu a0
    let p4 := of_not_ne (fun hu => cl448 hu a1 a4 p3 a3 a5)
    let p5 := fun hu => cl287 hu p4
    cl42 p2 a4 p5
  have cl501 : col 9 = 2 → col 39 = 1 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl364 hu a1
    let p1 := of_not_ne (fun hu => cl90 hu p0 a2)
    let p2 := fun hu => cl366 p1 hu
    let p3 := fun hu => cl392 hu a3
    let p4 := of_not_ne (fun hu => cl486 a0 p2 hu p3)
    let p5 := fun hu => cl400 hu p4
    let p6 := fun hu => cl394 hu p4
    let p7 := fun hu => cl398 hu a3
    let p8 := of_not_ne (fun hu => cl110 hu p6 p7)
    let p9 := fun hu => cl315 hu p8
    let p10 := fun hu => cl325 hu a1
    let p11 := of_not_ne (fun hu => cl58 p9 p10 hu)
    let p12 := fun hu => cl320 p11 hu
    let p13 := of_not_ne (fun hu => cl114 hu p5 p12)
    let p14 := fun hu => cl291 hu p13
    let p15 := fun hu => cl263 a0 hu
    let p16 := of_not_ne (fun hu => cl46 p14 hu p15)
    let p17 := fun hu => cl247 hu p16
    let p18 := fun hu => cl252 hu p13
    let p19 := fun hu => cl259 hu a1
    let p20 := of_not_ne (fun hu => cl34 p18 p19 hu)
    let p21 := fun hu => cl245 hu p20
    let p22 := of_not_ne (fun hu => cl30 hu p17 p21)
    let p23 := fun hu => cl249 p22 hu
    let p24 := fun hu => cl257 p20 hu
    let p25 := fun hu => cl357 p1 hu
    let p26 := fun hu => cl289 hu a1
    let p27 := fun hu => cl500 hu p23 p24 p25 p26 a3
    let p28 := of_not_ne (fun hu => cl118 p23 p27 hu)
    let p29 := fun hu => cl410 p28 hu
    let p30 := of_not_ne (fun hu => cl448 p29 p23 p26 hu p25 a3)
    let p31 := fun hu => cl352 p30 hu
    let p32 := fun hu => cl198 hu p8
    let p33 := of_not_ne (fun hu => cl460 a1 p9 hu a2)
    let p34 := fun hu => cl202 hu p33
    let p35 := of_not_ne (fun hu => cl10 p32 p34 hu)
    let p36 := fun hu => cl197 p35 hu
    let p37 := of_not_ne (fun hu => cl86 hu p31 p36)
    let p38 := fun hu => cl237 hu p37
    let p39 := fun hu => cl295 p16 hu
    let p40 := fun hu => cl407 p28 hu
    let p41 := of_not_ne (fun hu => cl142 hu p39 p40)
    let p42 := fun hu => cl348 hu p41
    let p43 := fun hu => cl427 hu
    let p44 := fun hu => cl431 hu
    let p45 := fun hu => cl266 a0 hu
    let p46 := of_not_ne (fun hu => cl70 hu p44 p45)
    let p47 := fun hu => cl339 p46 hu
    let p48 := fun hu => cl432 hu
    let p49 := fun hu => cl269 a0 hu
    let p50 := of_not_ne (fun hu => cl74 hu p48 p49)
    let p51 := fun hu => cl300 hu p50
    let p52 := fun hu => cl434 hu
    let p53 := fun hu => cl464 a0 hu
    let p54 := of_not_ne (fun hu => cl166 hu p52 p53)
    let p55 := fun hu => cl375 hu p54
    let p56 := fun hu => cl272 a0 hu
    let p57 := of_not_ne (fun hu => cl98 p55 hu p56)
    let p58 := fun hu => cl304 hu p57
    let p59 := of_not_ne (fun hu => cl50 p51 p58 hu)
    let p60 := fun hu => cl299 p59 hu
    let p61 := fun hu => cl491 hu p60
    let p62 := of_not_ne (fun hu => cl102 p47 hu p61)
    let p63 := fun hu => cl229 hu p62
    let p64 := of_not_ne (fun hu => cl22 p43 p63 hu)
    let p65 := fun hu => cl227 p64 hu
    let p66 := of_not_ne (fun hu => cl78 p42 hu p65)
    let p67 := fun hu => cl235 hu p66
    let p68 := fun hu => cl242 hu p28
    cl26 p38 p67 p68
  have cl502 : col 39 = 1 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl501 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl364 hu a0
    let p4 := of_not_ne (fun hu => cl90 hu p3 a1)
    let p5 := fun hu => cl366 p4 hu
    let p6 := fun hu => cl277 p2 hu
    let p7 := of_not_ne (fun hu => cl162 p5 p6 hu)
    let p8 := fun hu => cl215 hu p7
    let p9 := fun hu => cl427 hu
    let p10 := fun hu => cl430 hu
    let p11 := fun hu => cl434 hu
    let p12 := fun hu => cl479 hu a2
    let p13 := of_not_ne (fun hu => cl166 hu p11 p12)
    let p14 := fun hu => cl375 hu p13
    let p15 := fun hu => cl271 p2 hu
    let p16 := of_not_ne (fun hu => cl98 p14 p15 hu)
    let p17 := fun hu => cl335 hu p16
    let p18 := of_not_ne (fun hu => cl66 hu p10 p17)
    let p19 := fun hu => cl306 hu p18
    let p20 := fun hu => cl305 hu p16
    let p21 := fun hu => cl481 hu p20
    let p22 := of_not_ne (fun hu => cl54 p19 p21 hu)
    let p23 := of_not_ne (fun hu => cl487 p22 hu)
    let p24 := fun hu => cl230 hu p23
    let p25 := of_not_ne (fun hu => cl22 p9 hu p24)
    let p26 := fun hu => cl226 p25 hu
    let p27 := of_not_ne (fun hu => cl458 hu p2 a1 p8 p26 a2)
    let p28 := fun hu => cl202 p27 hu
    let p29 := of_not_ne (fun hu => cl460 a0 hu p28 a1)
    let p30 := fun hu => cl199 p27 hu
    let p31 := fun hu => cl398 hu a2
    let p32 := of_not_ne (fun hu => cl110 hu p30 p31)
    cl315 p29 p32
  have cl503 : col 2 = 1 → col 9 = 1 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl184 hu a0
    let p1 := fun hu => cl194 hu a3
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl186 p2 hu
    let p4 := fun hu => cl502 hu a2 a3
    let p5 := fun hu => cl499 hu a2 a3
    let p6 := of_not_ne (fun hu => cl158 hu p4 p5)
    let p7 := fun hu => cl422 hu a3
    let p8 := fun hu => cl459 p6 hu a2 p7
    let p9 := fun hu => cl258 hu p6
    let p10 := fun hu => cl199 a0 hu
    let p11 := fun hu => cl398 hu a3
    let p12 := of_not_ne (fun hu => cl110 hu p10 p11)
    let p13 := fun hu => cl315 hu p12
    let p14 := fun hu => cl274 a1 hu
    let p15 := fun hu => cl468 hu p13 p14 p11
    let p16 := fun hu => cl189 p2 hu
    let p17 := fun hu => cl196 a0 hu
    let p18 := fun hu => cl262 a1 hu
    let p19 := fun hu => cl427 hu
    let p20 := fun hu => cl430 hu
    let p21 := fun hu => cl434 hu
    let p22 := fun hu => cl479 hu a3
    let p23 := of_not_ne (fun hu => cl166 hu p21 p22)
    let p24 := fun hu => cl375 hu p23
    let p25 := fun hu => cl271 a1 hu
    let p26 := of_not_ne (fun hu => cl98 p24 p25 hu)
    let p27 := fun hu => cl335 hu p26
    let p28 := of_not_ne (fun hu => cl66 hu p20 p27)
    let p29 := fun hu => cl306 hu p28
    let p30 := fun hu => cl305 hu p26
    let p31 := fun hu => cl481 hu p30
    let p32 := of_not_ne (fun hu => cl54 p29 p31 hu)
    let p33 := of_not_ne (fun hu => cl487 p32 hu)
    let p34 := fun hu => cl230 hu p33
    let p35 := of_not_ne (fun hu => cl22 p19 hu p34)
    let p36 := fun hu => cl226 p35 hu
    let p37 := fun hu => cl461 hu p9 p15 p16 p17 p18 p36
    let p38 := fun hu => cl288 hu p6
    let p39 := fun hu => cl451 hu p37 p38 p9 p15 p18
    let p40 := of_not_ne (fun hu => cl150 hu p8 p39)
    let p41 := fun hu => cl417 p40 hu
    let p42 := of_not_ne (fun hu => cl154 p41 hu p7)
    let p43 := fun hu => cl331 hu p42
    let p44 := fun hu => cl408 hu p40
    let p45 := of_not_ne (fun hu => cl118 p44 p37 hu)
    let p46 := fun hu => cl329 hu p45
    cl62 p3 p43 p46
  have cl504 : col 9 = 1 → col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl430 hu
    let p2 := fun hu => cl434 hu
    let p3 := fun hu => cl479 hu a2
    let p4 := of_not_ne (fun hu => cl166 hu p2 p3)
    let p5 := fun hu => cl375 hu p4
    let p6 := fun hu => cl271 a0 hu
    let p7 := of_not_ne (fun hu => cl98 p5 p6 hu)
    let p8 := fun hu => cl335 hu p7
    let p9 := of_not_ne (fun hu => cl66 hu p1 p8)
    let p10 := fun hu => cl306 hu p9
    let p11 := fun hu => cl305 hu p7
    let p12 := fun hu => cl481 hu p11
    let p13 := of_not_ne (fun hu => cl54 p10 p12 hu)
    let p14 := of_not_ne (fun hu => cl487 p13 hu)
    let p15 := fun hu => cl230 hu p14
    let p16 := of_not_ne (fun hu => cl22 p0 hu p15)
    let p17 := fun hu => cl226 p16 hu
    let p18 := fun hu => cl503 hu a0 a1 a2
    let p19 := of_not_ne (fun hu => cl458 p18 a0 a1 hu p17 a2)
    let p20 := fun hu => cl206 p19 hu
    let p21 := of_not_ne (fun hu => cl78 hu p17 p20)
    let p22 := fun hu => cl234 hu p21
    let p23 := fun hu => cl502 hu a1 a2
    let p24 := fun hu => cl499 hu a1 a2
    let p25 := of_not_ne (fun hu => cl158 hu p23 p24)
    let p26 := fun hu => cl422 hu a2
    let p27 := fun hu => cl459 p25 hu a1 p26
    let p28 := fun hu => cl258 hu p25
    let p29 := fun hu => cl324 hu p25
    let p30 := fun hu => cl274 a0 hu
    let p31 := fun hu => cl398 hu a2
    let p32 := fun hu => cl468 hu p29 p30 p31
    let p33 := fun hu => cl262 a0 hu
    let p34 := fun hu => cl450 hu p28 p32 p22 p33 p17
    let p35 := fun hu => cl288 hu p25
    let p36 := fun hu => cl451 hu p34 p35 p28 p32 p33
    let p37 := of_not_ne (fun hu => cl150 hu p27 p36)
    let p38 := fun hu => cl408 hu p37
    let p39 := of_not_ne (fun hu => cl118 p38 p34 hu)
    let p40 := fun hu => cl242 hu p39
    let p41 := of_not_ne (fun hu => cl26 p22 hu p40)
    let p42 := fun hu => cl238 p41 hu
    let p43 := fun hu => cl209 p19 hu
    let p44 := of_not_ne (fun hu => cl86 hu p42 p43)
    let p45 := fun hu => cl351 hu p44
    let p46 := fun hu => cl417 p37 hu
    let p47 := of_not_ne (fun hu => cl154 p46 hu p26)
    let p48 := fun hu => cl331 hu p47
    let p49 := fun hu => cl329 hu p39
    let p50 := of_not_ne (fun hu => cl62 hu p48 p49)
    let p51 := fun hu => cl186 hu p50
    let p52 := fun hu => cl194 hu a2
    let p53 := of_not_ne (fun hu => cl6 p51 hu p52)
    let p54 := fun hu => cl190 p53 hu
    let p55 := fun hu => cl356 hu p39
    cl82 p45 p54 p55
  have cl505 : col 22 ≠ 2 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl502 hu a0 a1
    let p1 := fun hu => cl499 hu a0 a1
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl422 hu a1
    let p4 := fun hu => cl459 p2 hu a0 p3
    let p5 := fun hu => cl363 hu p2
    let p6 := of_not_ne (fun hu => cl90 p5 hu a0)
    let p7 := fun hu => cl367 p6 hu
    let p8 := fun hu => cl483 hu
    let p9 := fun hu => cl504 hu a0 a1
    let p10 := of_not_ne (fun hu => cl38 p8 p9 hu)
    let p11 := fun hu => cl278 p10 hu
    let p12 := of_not_ne (fun hu => cl162 hu p7 p11)
    let p13 := fun hu => cl387 hu p12
    let p14 := fun hu => cl392 hu a1
    let p15 := of_not_ne (fun hu => cl106 p13 hu p14)
    let p16 := fun hu => cl385 p15 hu
    let p17 := fun hu => cl275 p10 hu
    let p18 := of_not_ne (fun hu => cl130 hu p16 p17)
    let p19 := fun hu => cl399 hu p18
    let p20 := fun hu => cl324 hu p2
    let p21 := fun hu => cl398 hu a1
    let p22 := fun hu => cl468 hu p20 p16 p21
    let p23 := of_not_ne (fun hu => cl114 p19 hu p22)
    let p24 := fun hu => cl292 hu p23
    let p25 := fun hu => cl263 p10 hu
    let p26 := of_not_ne (fun hu => cl46 hu p24 p25)
    let p27 := fun hu => cl246 hu p26
    let p28 := fun hu => cl258 hu p2
    let p29 := fun hu => cl253 hu p23
    let p30 := of_not_ne (fun hu => cl34 p28 p29 hu)
    let p31 := fun hu => cl245 hu p30
    let p32 := of_not_ne (fun hu => cl30 p27 hu p31)
    let p33 := fun hu => cl250 p32 hu
    let p34 := fun hu => cl288 hu p2
    let p35 := fun hu => cl451 hu p33 p34 p28 p22 p24
    let p36 := of_not_ne (fun hu => cl150 hu p4 p35)
    let p37 := fun hu => cl417 p36 hu
    let p38 := of_not_ne (fun hu => cl154 p37 hu p3)
    let p39 := fun hu => cl331 hu p38
    let p40 := fun hu => cl408 hu p36
    let p41 := of_not_ne (fun hu => cl118 p40 p33 hu)
    let p42 := fun hu => cl329 hu p41
    let p43 := of_not_ne (fun hu => cl62 hu p39 p42)
    let p44 := fun hu => cl186 hu p43
    let p45 := fun hu => cl194 hu a1
    let p46 := of_not_ne (fun hu => cl6 p44 hu p45)
    let p47 := fun hu => cl190 p46 hu
    let p48 := fun hu => cl356 hu p41
    let p49 := of_not_ne (fun hu => cl82 hu p47 p48)
    let p50 := fun hu => cl351 p49 hu
    let p51 := fun hu => cl294 p26 hu
    let p52 := fun hu => cl407 p41 hu
    let p53 := of_not_ne (fun hu => cl142 p51 hu p52)
    let p54 := fun hu => cl349 hu p53
    let p55 := fun hu => cl427 hu
    let p56 := fun hu => cl431 hu
    let p57 := fun hu => cl266 p10 hu
    let p58 := of_not_ne (fun hu => cl70 hu p56 p57)
    let p59 := fun hu => cl339 p58 hu
    let p60 := fun hu => cl432 hu
    let p61 := fun hu => cl269 p10 hu
    let p62 := of_not_ne (fun hu => cl74 hu p60 p61)
    let p63 := fun hu => cl300 hu p62
    let p64 := fun hu => cl434 hu
    let p65 := fun hu => cl479 hu a1
    let p66 := of_not_ne (fun hu => cl166 hu p64 p65)
    let p67 := fun hu => cl375 hu p66
    let p68 := fun hu => cl272 p10 hu
    let p69 := of_not_ne (fun hu => cl98 p67 hu p68)
    let p70 := fun hu => cl304 hu p69
    let p71 := of_not_ne (fun hu => cl50 p63 p70 hu)
    let p72 := fun hu => cl299 p71 hu
    let p73 := fun hu => cl491 hu p72
    let p74 := of_not_ne (fun hu => cl102 p59 hu p73)
    let p75 := fun hu => cl229 hu p74
    let p76 := of_not_ne (fun hu => cl22 p55 p75 hu)
    let p77 := fun hu => cl227 p76 hu
    let p78 := of_not_ne (fun hu => cl78 hu p54 p77)
    let p79 := fun hu => cl234 hu p78
    let p80 := fun hu => cl242 hu p41
    let p81 := of_not_ne (fun hu => cl26 p79 hu p80)
    let p82 := fun hu => cl238 p81 hu
    let p83 := fun hu => cl393 hu p18
    let p84 := of_not_ne (fun hu => cl110 p83 hu p21)
    let p85 := fun hu => cl316 hu p84
    let p86 := of_not_ne (fun hu => cl454 p2 hu p85 a0)
    let p87 := fun hu => cl201 hu p86
    let p88 := fun hu => cl199 hu p84
    let p89 := of_not_ne (fun hu => cl10 p87 p88 hu)
    let p90 := fun hu => cl197 p89 hu
    cl86 p50 p82 p90
  have cl506 : col 21 = 2 → col 2 ≠ 1 → col 3 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl197 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a1 p0)
    let p2 := fun hu => cl201 p1 hu
    let p3 := fun hu => cl209 hu a0
    let p4 := of_not_ne (fun hu => cl14 a2 hu p3)
    let p5 := fun hu => cl211 p4 hu
    cl134 p2 p5 a3
  have cl507 : col 29 = 2 → col 21 ≠ 2 → col 19 = 0 → col 9 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl348 a2 hu
    let p1 := fun hu => cl407 a0 hu
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl295 hu p2
    let p4 := fun hu => cl263 a3 hu
    let p5 := of_not_ne (fun hu => cl46 hu p3 p4)
    let p6 := fun hu => cl246 hu p5
    let p7 := fun hu => cl251 hu a0
    let p8 := of_not_ne (fun hu => cl30 p6 hu p7)
    let p9 := fun hu => cl244 p8 hu
    let p10 := fun hu => cl291 p5 hu
    let p11 := fun hu => cl234 hu a2
    let p12 := fun hu => cl242 hu a0
    let p13 := of_not_ne (fun hu => cl26 p11 hu p12)
    let p14 := fun hu => cl238 p13 hu
    let p15 := of_not_ne (fun hu => cl86 hu p14 a1)
    let p16 := fun hu => cl351 hu p15
    let p17 := fun hu => cl356 hu a0
    let p18 := of_not_ne (fun hu => cl82 p16 hu p17)
    let p19 := fun hu => cl190 hu p18
    let p20 := fun hu => cl194 hu a4
    let p21 := of_not_ne (fun hu => cl6 hu p19 p20)
    let p22 := fun hu => cl186 p21 hu
    let p23 := fun hu => cl329 hu a0
    let p24 := of_not_ne (fun hu => cl62 p22 hu p23)
    let p25 := fun hu => cl331 p24 hu
    let p26 := fun hu => cl422 hu a4
    let p27 := of_not_ne (fun hu => cl154 hu p25 p26)
    let p28 := fun hu => cl372 hu p27
    let p29 := of_not_ne (fun hu => cl505 hu a4)
    let p30 := fun hu => cl359 p29 hu
    let p31 := of_not_ne (fun hu => cl94 p28 hu p30)
    let p32 := fun hu => cl370 p31 hu
    let p33 := fun hu => cl392 hu a4
    let p34 := of_not_ne (fun hu => cl106 hu p32 p33)
    let p35 := fun hu => cl387 p34 hu
    let p36 := of_not_ne (fun hu => cl486 a3 p35 hu p33)
    let p37 := fun hu => cl400 hu p36
    let p38 := of_not_ne (fun hu => cl114 p10 p37 hu)
    let p39 := fun hu => cl254 hu p38
    let p40 := of_not_ne (fun hu => cl34 hu p9 p39)
    let p41 := fun hu => cl258 p40 hu
    let p42 := fun hu => cl394 hu p36
    let p43 := fun hu => cl398 hu a4
    let p44 := of_not_ne (fun hu => cl110 hu p42 p43)
    let p45 := fun hu => cl315 hu p44
    let p46 := fun hu => cl320 hu p38
    let p47 := of_not_ne (fun hu => cl58 p45 hu p46)
    let p48 := fun hu => cl325 p47 hu
    let p49 := fun hu => cl365 p29 hu
    cl158 p41 p48 p49
  have cl508 : col 8 = 0 → col 14 ≠ 2 → col 29 ≠ 2 → col 9 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl258 a0 hu
    let p1 := of_not_ne (fun hu => cl505 hu a4)
    let p2 := fun hu => cl365 p1 hu
    let p3 := of_not_ne (fun hu => cl158 p0 hu p2)
    let p4 := fun hu => cl325 hu p3
    let p5 := of_not_ne (fun hu => cl58 hu p4 a1)
    let p6 := fun hu => cl315 p5 hu
    let p7 := fun hu => cl398 hu a4
    let p8 := of_not_ne (fun hu => cl110 p6 hu p7)
    let p9 := fun hu => cl394 p8 hu
    let p10 := fun hu => cl275 a3 hu
    let p11 := of_not_ne (fun hu => cl130 hu p9 p10)
    let p12 := fun hu => cl384 hu p11
    let p13 := fun hu => cl392 hu a4
    let p14 := of_not_ne (fun hu => cl106 p12 hu p13)
    let p15 := fun hu => cl370 hu p14
    let p16 := fun hu => cl359 p1 hu
    let p17 := of_not_ne (fun hu => cl94 hu p15 p16)
    let p18 := fun hu => cl279 hu p17
    let p19 := fun hu => cl422 hu a4
    let p20 := fun hu => cl452 hu p18 p15 p19
    let p21 := fun hu => cl289 hu p3
    let p22 := of_not_ne (fun hu => cl42 p18 p21 hu)
    let p23 := fun hu => cl287 p22 hu
    let p24 := of_not_ne (fun hu => cl150 hu p20 p23)
    let p25 := fun hu => cl408 hu p24
    let p26 := fun hu => cl255 a0 hu
    let p27 := fun hu => cl284 p22 hu
    let p28 := of_not_ne (fun hu => cl126 p26 hu p27)
    let p29 := fun hu => cl403 hu p28
    cl118 p25 p29 a2
  have cl509 : col 28 = 2 → col 29 ≠ 2 → col 9 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl320 hu a0
    let p1 := fun hu => cl508 hu p0 a1 a2 a3
    let p2 := fun hu => cl254 hu a0
    let p3 := of_not_ne (fun hu => cl34 p1 hu p2)
    let p4 := fun hu => cl256 p3 hu
    let p5 := fun hu => cl259 p3 hu
    let p6 := of_not_ne (fun hu => cl505 hu a3)
    let p7 := fun hu => cl365 p6 hu
    let p8 := of_not_ne (fun hu => cl158 hu p5 p7)
    let p9 := fun hu => cl288 hu p8
    let p10 := fun hu => cl324 hu p8
    let p11 := fun hu => cl398 hu a3
    let p12 := of_not_ne (fun hu => cl468 a0 p10 hu p11)
    let p13 := fun hu => cl385 hu p12
    let p14 := fun hu => cl392 hu a3
    let p15 := of_not_ne (fun hu => cl106 hu p13 p14)
    let p16 := fun hu => cl369 hu p15
    let p17 := fun hu => cl359 p6 hu
    let p18 := of_not_ne (fun hu => cl94 p16 hu p17)
    let p19 := fun hu => cl280 hu p18
    let p20 := of_not_ne (fun hu => cl42 p9 p19 hu)
    let p21 := fun hu => cl284 p20 hu
    let p22 := of_not_ne (fun hu => cl126 hu p4 p21)
    let p23 := fun hu => cl402 hu p22
    let p24 := fun hu => cl373 p18 hu
    let p25 := fun hu => cl422 hu a3
    let p26 := of_not_ne (fun hu => cl154 hu p24 p25)
    let p27 := fun hu => cl417 hu p26
    let p28 := fun hu => cl287 p20 hu
    let p29 := of_not_ne (fun hu => cl150 p27 hu p28)
    let p30 := fun hu => cl409 hu p29
    cl118 p23 p30 a1
  have cl510 : col 10 = 2 → col 37 ≠ 0 → col 7 ≠ 1 → col 8 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl287 a0 hu
    let p1 := of_not_ne (fun hu => cl150 a1 hu p0)
    let p2 := fun hu => cl409 hu p1
    let p3 := of_not_ne (fun hu => cl118 hu p2 a4)
    let p4 := fun hu => cl402 p3 hu
    let p5 := fun hu => cl284 a0 hu
    let p6 := of_not_ne (fun hu => cl126 p4 hu p5)
    let p7 := fun hu => cl256 hu p6
    let p8 := fun hu => cl249 hu p3
    let p9 := of_not_ne (fun hu => cl30 p8 a2 hu)
    let p10 := fun hu => cl245 p9 hu
    cl34 a3 p7 p10
  have cl511 : col 32 = 1 → col 8 ≠ 0 → col 28 ≠ 2 → col 29 ≠ 2 → col 11 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl400 hu a0
    let p1 := of_not_ne (fun hu => cl114 hu p0 a2)
    let p2 := fun hu => cl291 hu p1
    let p3 := of_not_ne (fun hu => cl46 p2 hu a4)
    let p4 := fun hu => cl247 hu p3
    let p5 := fun hu => cl385 hu a0
    let p6 := fun hu => cl392 hu a5
    let p7 := of_not_ne (fun hu => cl106 hu p5 p6)
    let p8 := fun hu => cl369 hu p7
    let p9 := of_not_ne (fun hu => cl505 hu a5)
    let p10 := fun hu => cl359 p9 hu
    let p11 := of_not_ne (fun hu => cl94 p8 hu p10)
    let p12 := fun hu => cl280 hu p11
    let p13 := fun hu => cl373 p11 hu
    let p14 := fun hu => cl422 hu a5
    let p15 := of_not_ne (fun hu => cl154 hu p13 p14)
    let p16 := fun hu => cl417 hu p15
    let p17 := fun hu => cl510 hu p16 p4 a1 a3
    let p18 := of_not_ne (fun hu => cl42 hu p12 p17)
    let p19 := fun hu => cl288 p18 hu
    let p20 := fun hu => cl365 p9 hu
    let p21 := of_not_ne (fun hu => cl158 p19 hu p20)
    let p22 := fun hu => cl259 hu p21
    let p23 := of_not_ne (fun hu => cl34 a1 p22 hu)
    let p24 := fun hu => cl245 hu p23
    let p25 := of_not_ne (fun hu => cl30 hu p4 p24)
    let p26 := fun hu => cl249 p25 hu
    let p27 := fun hu => cl282 p18 hu
    let p28 := fun hu => cl257 p23 hu
    let p29 := of_not_ne (fun hu => cl126 p27 hu p28)
    let p30 := fun hu => cl403 hu p29
    cl118 p26 p30 a3
  have cl512 : col 8 ≠ 0 → col 29 ≠ 2 → col 19 ≠ 1 → col 9 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl509 hu a1 a3 a4
    let p1 := fun hu => cl263 a3 hu
    let p2 := fun hu => cl511 hu a0 p0 a1 p1 a4
    let p3 := fun hu => cl275 a3 hu
    let p4 := of_not_ne (fun hu => cl130 hu p2 p3)
    let p5 := fun hu => cl399 hu p4
    let p6 := of_not_ne (fun hu => cl114 p5 hu p0)
    let p7 := fun hu => cl292 hu p6
    let p8 := of_not_ne (fun hu => cl46 hu p7 p1)
    let p9 := fun hu => cl246 hu p8
    let p10 := fun hu => cl253 hu p6
    let p11 := of_not_ne (fun hu => cl34 a0 p10 hu)
    let p12 := fun hu => cl245 hu p11
    let p13 := of_not_ne (fun hu => cl30 p9 hu p12)
    let p14 := fun hu => cl250 p13 hu
    let p15 := of_not_ne (fun hu => cl118 hu p14 a1)
    let p16 := fun hu => cl384 hu p4
    let p17 := fun hu => cl392 hu a4
    let p18 := of_not_ne (fun hu => cl106 p16 hu p17)
    let p19 := fun hu => cl370 hu p18
    let p20 := of_not_ne (fun hu => cl505 hu a4)
    let p21 := fun hu => cl359 p20 hu
    let p22 := of_not_ne (fun hu => cl94 hu p19 p21)
    let p23 := fun hu => cl279 hu p22
    let p24 := fun hu => cl422 hu a4
    let p25 := fun hu => cl452 hu p23 p19 p24
    let p26 := fun hu => cl451 hu p14 p23 a0 p0 p7
    let p27 := of_not_ne (fun hu => cl150 hu p25 p26)
    cl408 p15 p27
  have cl513 : col 29 ≠ 2 → col 19 ≠ 1 → col 9 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl512 hu a0 a1 a2 a3)
    let p1 := fun hu => cl252 p0 hu
    let p2 := fun hu => cl509 hu a0 a2 a3
    let p3 := of_not_ne (fun hu => cl114 p1 hu p2)
    let p4 := fun hu => cl400 p3 hu
    let p5 := fun hu => cl275 a2 hu
    let p6 := of_not_ne (fun hu => cl130 hu p4 p5)
    let p7 := fun hu => cl384 hu p6
    let p8 := fun hu => cl392 hu a3
    let p9 := of_not_ne (fun hu => cl106 p7 hu p8)
    let p10 := fun hu => cl370 hu p9
    let p11 := of_not_ne (fun hu => cl505 hu a3)
    let p12 := fun hu => cl359 p11 hu
    let p13 := of_not_ne (fun hu => cl94 hu p10 p12)
    let p14 := fun hu => cl279 hu p13
    let p15 := fun hu => cl422 hu a3
    let p16 := fun hu => cl452 hu p14 p10 p15
    let p17 := fun hu => cl258 p0 hu
    let p18 := fun hu => cl365 p11 hu
    let p19 := of_not_ne (fun hu => cl158 p17 hu p18)
    let p20 := fun hu => cl289 hu p19
    let p21 := of_not_ne (fun hu => cl42 p14 p20 hu)
    let p22 := fun hu => cl287 p21 hu
    let p23 := of_not_ne (fun hu => cl150 hu p16 p22)
    let p24 := fun hu => cl408 hu p23
    let p25 := fun hu => cl255 p0 hu
    let p26 := fun hu => cl284 p21 hu
    let p27 := of_not_ne (fun hu => cl126 p25 hu p26)
    let p28 := fun hu => cl403 hu p27
    cl118 p24 p28 a0
  have cl514 : col 19 ≠ 1 → col 9 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl431 hu
    let p2 := fun hu => cl266 a1 hu
    let p3 := of_not_ne (fun hu => cl70 hu p1 p2)
    let p4 := fun hu => cl339 p3 hu
    let p5 := fun hu => cl432 hu
    let p6 := fun hu => cl269 a1 hu
    let p7 := of_not_ne (fun hu => cl74 hu p5 p6)
    let p8 := fun hu => cl300 hu p7
    let p9 := fun hu => cl434 hu
    let p10 := fun hu => cl464 a1 hu
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl375 hu p11
    let p13 := fun hu => cl272 a1 hu
    let p14 := of_not_ne (fun hu => cl98 p12 hu p13)
    let p15 := fun hu => cl304 hu p14
    let p16 := of_not_ne (fun hu => cl50 p8 p15 hu)
    let p17 := fun hu => cl299 p16 hu
    let p18 := fun hu => cl491 hu p17
    let p19 := of_not_ne (fun hu => cl102 p4 hu p18)
    let p20 := fun hu => cl229 hu p19
    let p21 := of_not_ne (fun hu => cl22 p0 p20 hu)
    let p22 := fun hu => cl227 p21 hu
    let p23 := of_not_ne (fun hu => cl78 hu a0 p22)
    let p24 := fun hu => cl204 hu p23
    let p25 := of_not_ne (fun hu => cl513 hu a0 a1 a2)
    let p26 := of_not_ne (fun hu => cl507 p25 hu p23 a1 a2)
    let p27 := fun hu => cl209 hu p26
    let p28 := of_not_ne (fun hu => cl14 p24 hu p27)
    let p29 := fun hu => cl214 p28 hu
    let p30 := fun hu => cl278 a1 hu
    let p31 := of_not_ne (fun hu => cl162 hu p29 p30)
    let p32 := fun hu => cl387 hu p31
    let p33 := fun hu => cl392 hu a2
    let p34 := of_not_ne (fun hu => cl106 p32 hu p33)
    let p35 := of_not_ne (fun hu => cl505 hu a2)
    let p36 := fun hu => cl362 p35 hu
    let p37 := of_not_ne (fun hu => cl506 p26 hu p24 p36)
    let p38 := fun hu => cl199 p37 hu
    let p39 := fun hu => cl398 hu a2
    let p40 := of_not_ne (fun hu => cl110 hu p38 p39)
    let p41 := fun hu => cl393 p40 hu
    let p42 := fun hu => cl275 a1 hu
    let p43 := of_not_ne (fun hu => cl130 p41 hu p42)
    cl385 p34 p43
  have cl515 : col 21 = 2 → col 9 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl514 hu a1 a2)
    let p1 := fun hu => cl205 hu p0
    let p2 := fun hu => cl209 hu a0
    let p3 := of_not_ne (fun hu => cl14 hu p1 p2)
    let p4 := fun hu => cl210 p3 hu
    let p5 := of_not_ne (fun hu => cl505 hu a2)
    let p6 := fun hu => cl362 p5 hu
    let p7 := of_not_ne (fun hu => cl134 p4 hu p6)
    let p8 := fun hu => cl202 hu p7
    let p9 := fun hu => cl197 hu a0
    let p10 := of_not_ne (fun hu => cl10 hu p8 p9)
    let p11 := fun hu => cl213 p3 hu
    let p12 := fun hu => cl392 hu a2
    let p13 := of_not_ne (fun hu => cl486 a1 p11 hu p12)
    let p14 := fun hu => cl394 hu p13
    let p15 := fun hu => cl398 hu a2
    let p16 := of_not_ne (fun hu => cl110 hu p14 p15)
    cl198 p10 p16
  have cl517 : col 29 = 2 → col 23 ≠ 0 → col 9 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl410 a0 hu
    let p1 := fun hu => cl120 hu a0
    let p2 := of_not_ne (fun hu => cl505 hu a3)
    let p3 := fun hu => cl359 p2 hu
    let p4 := of_not_ne (fun hu => cl94 a1 hu p3)
    let p5 := fun hu => cl280 hu p4
    let p6 := of_not_ne (fun hu => cl448 p0 p1 p5 hu a1 a3)
    let p7 := of_not_ne (fun hu => cl514 hu a2 a3)
    let p8 := fun hu => cl235 hu p7
    let p9 := fun hu => cl242 hu a0
    let p10 := of_not_ne (fun hu => cl26 hu p8 p9)
    let p11 := fun hu => cl237 p10 hu
    let p12 := fun hu => cl515 hu a2 a3
    let p13 := of_not_ne (fun hu => cl86 p11 hu p12)
    cl352 p6 p13
  have cl518 : col 32 = 1 → col 9 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl385 hu a0
    let p1 := fun hu => cl392 hu a2
    let p2 := of_not_ne (fun hu => cl106 hu p0 p1)
    let p3 := fun hu => cl369 hu p2
    let p4 := fun hu => cl517 hu p3 a1 a2
    let p5 := fun hu => cl509 hu p4 a1 a2
    let p6 := fun hu => cl263 a1 hu
    let p7 := of_not_ne (fun hu => cl511 a0 hu p5 p4 p6 a2)
    let p8 := fun hu => cl400 hu a0
    let p9 := of_not_ne (fun hu => cl114 hu p8 p5)
    cl252 p7 p9
  have cl519 : col 8 = 0 → col 29 ≠ 2 → col 37 ≠ 1 → col 10 ≠ 0 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl258 a0 hu
    let p1 := of_not_ne (fun hu => cl158 p0 hu a4)
    let p2 := fun hu => cl289 hu p1
    let p3 := of_not_ne (fun hu => cl42 a3 p2 hu)
    let p4 := fun hu => cl287 p3 hu
    let p5 := of_not_ne (fun hu => cl150 hu a2 p4)
    let p6 := fun hu => cl408 hu p5
    let p7 := fun hu => cl255 a0 hu
    let p8 := fun hu => cl284 p3 hu
    let p9 := of_not_ne (fun hu => cl126 p7 hu p8)
    let p10 := fun hu => cl403 hu p9
    cl118 p6 p10 a1
  have cl520 : col 29 ≠ 2 → col 9 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl518 hu a1 a2
    let p1 := fun hu => cl275 a1 hu
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl399 hu p2
    let p4 := fun hu => cl509 hu a0 a1 a2
    let p5 := of_not_ne (fun hu => cl114 p3 hu p4)
    let p6 := fun hu => cl292 hu p5
    let p7 := fun hu => cl263 a1 hu
    let p8 := of_not_ne (fun hu => cl46 hu p6 p7)
    let p9 := fun hu => cl246 hu p8
    let p10 := fun hu => cl384 hu p2
    let p11 := fun hu => cl392 hu a2
    let p12 := of_not_ne (fun hu => cl106 p10 hu p11)
    let p13 := fun hu => cl370 hu p12
    let p14 := of_not_ne (fun hu => cl505 hu a2)
    let p15 := fun hu => cl359 p14 hu
    let p16 := of_not_ne (fun hu => cl94 hu p13 p15)
    let p17 := fun hu => cl279 hu p16
    let p18 := fun hu => cl422 hu a2
    let p19 := fun hu => cl452 hu p17 p13 p18
    let p20 := fun hu => cl365 p14 hu
    let p21 := fun hu => cl519 hu a0 p19 p17 p20
    let p22 := fun hu => cl253 hu p5
    let p23 := of_not_ne (fun hu => cl34 p21 p22 hu)
    let p24 := fun hu => cl245 hu p23
    let p25 := of_not_ne (fun hu => cl30 p9 hu p24)
    let p26 := fun hu => cl250 p25 hu
    let p27 := of_not_ne (fun hu => cl118 hu p26 a0)
    let p28 := fun hu => cl451 hu p26 p17 p21 p4 p6
    let p29 := of_not_ne (fun hu => cl150 hu p19 p28)
    cl408 p27 p29
  have cl521 : col 9 = 2 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl518 hu a0 a1
    let p1 := fun hu => cl275 a0 hu
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl399 hu p2
    let p4 := of_not_ne (fun hu => cl514 hu a0 a1)
    let p5 := fun hu => cl349 p4 hu
    let p6 := of_not_ne (fun hu => cl520 hu a0 a1)
    let p7 := fun hu => cl407 p6 hu
    let p8 := of_not_ne (fun hu => cl142 hu p5 p7)
    let p9 := fun hu => cl294 hu p8
    let p10 := fun hu => cl263 a0 hu
    let p11 := of_not_ne (fun hu => cl46 p9 hu p10)
    let p12 := fun hu => cl292 p11 hu
    let p13 := of_not_ne (fun hu => cl114 p3 p12 hu)
    let p14 := fun hu => cl398 hu a1
    let p15 := of_not_ne (fun hu => cl468 p13 hu p0 p14)
    let p16 := fun hu => cl324 p15 hu
    let p17 := fun hu => cl247 hu p11
    let p18 := fun hu => cl251 hu p6
    let p19 := of_not_ne (fun hu => cl30 hu p17 p18)
    let p20 := fun hu => cl243 p19 hu
    let p21 := fun hu => cl254 hu p13
    let p22 := of_not_ne (fun hu => cl34 p20 hu p21)
    let p23 := fun hu => cl259 p22 hu
    let p24 := of_not_ne (fun hu => cl505 hu a1)
    let p25 := fun hu => cl365 p24 hu
    cl158 p16 p23 p25
  have cl522 : col 29 = 2 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl521 hu a1
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl277 p2 hu
    let p4 := of_not_ne (fun hu => cl505 hu a1)
    let p5 := fun hu => cl368 p4 hu
    let p6 := of_not_ne (fun hu => cl162 hu p3 p5)
    let p7 := fun hu => cl387 hu p6
    let p8 := fun hu => cl392 hu a1
    let p9 := of_not_ne (fun hu => cl106 p7 hu p8)
    let p10 := fun hu => cl370 hu p9
    let p11 := fun hu => cl359 p4 hu
    let p12 := of_not_ne (fun hu => cl94 hu p10 p11)
    let p13 := fun hu => cl372 p12 hu
    let p14 := fun hu => cl422 hu a1
    let p15 := of_not_ne (fun hu => cl154 p13 hu p14)
    let p16 := fun hu => cl331 hu p15
    let p17 := fun hu => cl329 hu a0
    let p18 := of_not_ne (fun hu => cl62 hu p16 p17)
    let p19 := fun hu => cl186 hu p18
    let p20 := fun hu => cl194 hu a1
    let p21 := of_not_ne (fun hu => cl6 p19 hu p20)
    let p22 := fun hu => cl190 p21 hu
    let p23 := fun hu => cl356 hu a0
    let p24 := of_not_ne (fun hu => cl82 hu p22 p23)
    let p25 := fun hu => cl351 p24 hu
    let p26 := fun hu => cl184 p21 hu
    let p27 := fun hu => cl213 hu p6
    let p28 := fun hu => cl362 p4 hu
    let p29 := fun hu => cl506 hu p26 p27 p28
    let p30 := of_not_ne (fun hu => cl86 p25 hu p29)
    let p31 := fun hu => cl238 hu p30
    let p32 := fun hu => cl242 hu a0
    let p33 := of_not_ne (fun hu => cl26 hu p31 p32)
    let p34 := fun hu => cl234 p33 hu
    let p35 := fun hu => cl427 hu
    let p36 := fun hu => cl430 hu
    let p37 := fun hu => cl434 hu
    let p38 := fun hu => cl479 hu a1
    let p39 := of_not_ne (fun hu => cl166 hu p37 p38)
    let p40 := fun hu => cl375 hu p39
    let p41 := fun hu => cl271 p2 hu
    let p42 := of_not_ne (fun hu => cl98 p40 p41 hu)
    let p43 := fun hu => cl335 hu p42
    let p44 := of_not_ne (fun hu => cl66 hu p36 p43)
    let p45 := fun hu => cl306 hu p44
    let p46 := fun hu => cl305 hu p42
    let p47 := fun hu => cl481 hu p46
    let p48 := of_not_ne (fun hu => cl54 p45 p47 hu)
    let p49 := of_not_ne (fun hu => cl487 p48 hu)
    let p50 := fun hu => cl230 hu p49
    let p51 := of_not_ne (fun hu => cl22 p35 hu p50)
    let p52 := fun hu => cl226 p51 hu
    let p53 := fun hu => cl208 hu p30
    let p54 := of_not_ne (fun hu => cl14 p27 p53 hu)
    let p55 := fun hu => cl206 p54 hu
    cl78 p34 p52 p55
  have cl523 : col 28 = 2 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl521 hu a1
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl274 p2 hu
    let p4 := fun hu => cl398 hu a1
    let p5 := of_not_ne (fun hu => cl468 a0 hu p3 p4)
    let p6 := fun hu => cl324 p5 hu
    let p7 := of_not_ne (fun hu => cl505 hu a1)
    let p8 := fun hu => cl365 p7 hu
    let p9 := of_not_ne (fun hu => cl158 p6 hu p8)
    let p10 := fun hu => cl259 hu p9
    let p11 := fun hu => cl254 hu a0
    let p12 := of_not_ne (fun hu => cl34 hu p10 p11)
    let p13 := fun hu => cl522 hu a1
    let p14 := fun hu => cl401 a0 hu
    let p15 := of_not_ne (fun hu => cl130 hu p3 p14)
    let p16 := fun hu => cl384 hu p15
    let p17 := fun hu => cl392 hu a1
    let p18 := of_not_ne (fun hu => cl106 p16 hu p17)
    let p19 := fun hu => cl370 hu p18
    let p20 := fun hu => cl359 p7 hu
    let p21 := of_not_ne (fun hu => cl94 hu p19 p20)
    let p22 := fun hu => cl279 hu p21
    let p23 := fun hu => cl422 hu a1
    let p24 := fun hu => cl452 hu p22 p19 p23
    cl519 p12 p13 p24 p22 p8
  have cl524 : col 29 ≠ 1 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl522 hu a1
    let p1 := of_not_ne (fun hu => cl118 hu a0 p0)
    let p2 := fun hu => cl408 p1 hu
    let p3 := fun hu => cl483 hu
    let p4 := fun hu => cl521 hu a1
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl277 p5 hu
    let p7 := of_not_ne (fun hu => cl505 hu a1)
    let p8 := fun hu => cl368 p7 hu
    let p9 := of_not_ne (fun hu => cl162 hu p6 p8)
    let p10 := fun hu => cl387 hu p9
    let p11 := fun hu => cl392 hu a1
    let p12 := of_not_ne (fun hu => cl106 p10 hu p11)
    let p13 := fun hu => cl370 hu p12
    let p14 := fun hu => cl359 p7 hu
    let p15 := of_not_ne (fun hu => cl94 hu p13 p14)
    let p16 := fun hu => cl279 hu p15
    let p17 := fun hu => cl422 hu a1
    let p18 := fun hu => cl452 hu p16 p13 p17
    let p19 := of_not_ne (fun hu => cl150 p2 p18 hu)
    let p20 := fun hu => cl365 p7 hu
    let p21 := fun hu => cl519 hu p0 p18 p16 p20
    let p22 := fun hu => cl523 hu a1
    let p23 := fun hu => cl262 p5 hu
    cl451 p19 a0 p16 p21 p22 p23
  have cl525 : col 42 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl524 hu a0)
    let p1 := fun hu => cl522 hu a0
    let p2 := fun hu => cl409 p0 hu
    let p3 := fun hu => cl483 hu
    let p4 := fun hu => cl521 hu a0
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl277 p5 hu
    let p7 := of_not_ne (fun hu => cl505 hu a0)
    let p8 := fun hu => cl368 p7 hu
    let p9 := of_not_ne (fun hu => cl162 hu p6 p8)
    let p10 := fun hu => cl387 hu p9
    let p11 := fun hu => cl392 hu a0
    let p12 := of_not_ne (fun hu => cl106 p10 hu p11)
    let p13 := fun hu => cl370 hu p12
    let p14 := fun hu => cl359 p7 hu
    let p15 := of_not_ne (fun hu => cl94 hu p13 p14)
    let p16 := fun hu => cl279 hu p15
    let p17 := fun hu => cl365 p7 hu
    let p18 := fun hu => cl519 hu p1 p2 p16 p17
    let p19 := fun hu => cl523 hu a0
    let p20 := fun hu => cl213 hu p9
    let p21 := fun hu => cl262 p5 hu
    let p22 := fun hu => cl427 hu
    let p23 := fun hu => cl430 hu
    let p24 := fun hu => cl434 hu
    let p25 := fun hu => cl479 hu a0
    let p26 := of_not_ne (fun hu => cl166 hu p24 p25)
    let p27 := fun hu => cl375 hu p26
    let p28 := fun hu => cl271 p5 hu
    let p29 := of_not_ne (fun hu => cl98 p27 p28 hu)
    let p30 := fun hu => cl335 hu p29
    let p31 := of_not_ne (fun hu => cl66 hu p23 p30)
    let p32 := fun hu => cl306 hu p31
    let p33 := fun hu => cl305 hu p29
    let p34 := fun hu => cl481 hu p33
    let p35 := of_not_ne (fun hu => cl54 p32 p34 hu)
    let p36 := of_not_ne (fun hu => cl487 p35 hu)
    let p37 := fun hu => cl230 hu p36
    let p38 := of_not_ne (fun hu => cl22 p22 hu p37)
    let p39 := fun hu => cl226 p38 hu
    let p40 := of_not_ne (fun hu => cl450 p0 p18 p19 hu p21 p39)
    let p41 := fun hu => cl234 p40 hu
    let p42 := of_not_ne (fun hu => cl78 p41 p39 hu)
    let p43 := fun hu => cl206 hu p42
    let p44 := of_not_ne (fun hu => cl14 p20 hu p43)
    let p45 := fun hu => cl208 p44 hu
    let p46 := of_not_ne (fun hu => cl461 p0 p18 p19 hu p45 p21 p39)
    let p47 := fun hu => cl189 hu p46
    let p48 := fun hu => cl194 hu a0
    let p49 := of_not_ne (fun hu => cl6 p47 hu p48)
    let p50 := fun hu => cl237 p40 hu
    let p51 := of_not_ne (fun hu => cl86 p50 p45 hu)
    let p52 := fun hu => cl362 p7 hu
    let p53 := of_not_ne (fun hu => cl506 p51 hu p20 p52)
    cl184 p49 p53
  have cl526 : col 42 = 1 → col 26 ≠ 2 → col 22 ≠ 0 → col 38 ≠ 0 → col 40 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl391 hu a0
    let p1 := of_not_ne (fun hu => cl106 hu p0 a1)
    let p2 := fun hu => cl369 hu p1
    let p3 := fun hu => cl421 hu a0
    let p4 := of_not_ne (fun hu => cl154 a3 p3 hu)
    let p5 := fun hu => cl374 hu p4
    let p6 := of_not_ne (fun hu => cl94 p2 hu p5)
    let p7 := fun hu => cl358 hu p6
    let p8 := fun hu => cl387 p1 hu
    let p9 := of_not_ne (fun hu => cl162 p8 a4 hu)
    let p10 := fun hu => cl368 hu p9
    cl90 a2 p7 p10
  have cl527 : col 21 = 2 → col 33 ≠ 2 → col 14 ≠ 1 → col 2 ≠ 1 → col 39 = 0 → col 40 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl197 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a3 p0)
    let p2 := fun hu => cl201 p1 hu
    let p3 := of_not_ne (fun hu => cl454 a4 p2 a2 hu)
    let p4 := of_not_ne (fun hu => cl506 a0 a3 hu a1)
    let p5 := fun hu => cl213 p4 hu
    let p6 := of_not_ne (fun hu => cl162 p5 a5 hu)
    cl368 p3 p6
  have cl529 : col 27 = 0 → col 22 ≠ 0 → col 38 ≠ 0 → col 9 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl396 a0 hu
    let p1 := fun hu => cl525 hu
    let p2 := of_not_ne (fun hu => cl170 p0 hu p1)
    let p3 := fun hu => cl393 a0 hu
    let p4 := fun hu => cl274 a3 hu
    let p5 := of_not_ne (fun hu => cl130 p3 p4 hu)
    let p6 := fun hu => cl386 hu p5
    let p7 := fun hu => cl277 a3 hu
    cl526 p2 p6 a1 a2 p7
  have cl530 : col 27 = 2 → col 14 ≠ 0 → col 32 ≠ 1 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl395 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu a2 p0)
    let p2 := fun hu => cl399 hu p1
    let p3 := fun hu => cl317 hu a0
    let p4 := of_not_ne (fun hu => cl58 a1 hu p3)
    let p5 := fun hu => cl319 p4 hu
    cl114 p2 p5 a3
  have cl531 : col 39 = 0 → col 38 ≠ 0 → col 9 = 1 → col 28 ≠ 2 → col 3 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl324 hu a0
    let p1 := fun hu => cl363 hu a0
    let p2 := fun hu => cl529 hu p1 a1 a2
    let p3 := fun hu => cl274 a2 hu
    let p4 := fun hu => cl530 hu p0 p3 a3
    let p5 := of_not_ne (fun hu => cl110 p2 hu p4)
    let p6 := fun hu => cl316 hu p5
    let p7 := of_not_ne (fun hu => cl58 p0 p6 hu)
    let p8 := fun hu => cl323 p7 hu
    let p9 := fun hu => cl199 hu p5
    let p10 := fun hu => cl277 a2 hu
    let p11 := fun hu => cl527 hu p8 p6 p9 a0 p10
    let p12 := of_not_ne (fun hu => cl86 a5 hu p11)
    let p13 := fun hu => cl208 hu p12
    let p14 := of_not_ne (fun hu => cl14 hu p13 a4)
    let p15 := fun hu => cl210 p14 hu
    let p16 := of_not_ne (fun hu => cl454 a0 p15 p6 hu)
    let p17 := fun hu => cl213 p14 hu
    let p18 := of_not_ne (fun hu => cl162 p17 p10 hu)
    cl368 p16 p18
  have cl532 : col 3 ≠ 0 → col 33 ≠ 2 → col 2 ≠ 1 → col 3 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl14 a0 hu a3)
    let p1 := fun hu => cl208 p0 hu
    let p2 := fun hu => cl506 hu a2 a0 a1
    cl86 a4 p1 p2
  have cl533 : col 40 = 2 → col 26 ≠ 0 → col 23 ≠ 2 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl368 hu a0
    let p1 := of_not_ne (fun hu => cl90 hu a3 p0)
    let p2 := fun hu => cl357 p1 hu
    let p3 := fun hu => cl389 hu a0
    let p4 := of_not_ne (fun hu => cl106 a1 hu p3)
    let p5 := fun hu => cl370 hu p4
    cl94 p2 p5 a2
  have cl534 : col 27 = 1 → col 23 ≠ 2 → col 22 ≠ 1 → col 40 ≠ 1 → col 3 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl397 a0 hu
    let p1 := fun hu => cl525 hu
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl390 hu p2
    let p4 := fun hu => cl533 hu p3 a1 a2
    let p5 := of_not_ne (fun hu => cl162 hu a3 p4)
    let p6 := fun hu => cl366 hu p5
    let p7 := of_not_ne (fun hu => cl90 p6 a2 hu)
    let p8 := fun hu => cl213 hu p5
    let p9 := fun hu => cl199 hu a0
    let p10 := of_not_ne (fun hu => cl532 p8 hu p9 a4 a5)
    cl362 p7 p10
  have cl535 : col 40 = 0 → col 27 ≠ 1 → col 22 ≠ 1 → col 38 ≠ 0 → col 9 = 1 → col 28 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl366 hu a0
    let p1 := fun hu => cl529 hu p0 a3 a4
    let p2 := of_not_ne (fun hu => cl110 p1 a1 hu)
    let p3 := fun hu => cl274 a4 hu
    let p4 := of_not_ne (fun hu => cl530 p2 hu p3 a5)
    let p5 := fun hu => cl213 hu a0
    let p6 := of_not_ne (fun hu => cl14 p5 hu a6)
    let p7 := fun hu => cl211 p6 hu
    let p8 := of_not_ne (fun hu => cl90 p0 a2 hu)
    let p9 := fun hu => cl362 p8 hu
    let p10 := of_not_ne (fun hu => cl134 hu p7 p9)
    cl321 p4 p10
  have cl536 : col 39 = 1 → col 38 ≠ 0 → col 10 ≠ 0 → col 37 ≠ 2 → col 9 = 1 → col 15 ≠ 1 → col 28 ≠ 2 → col 3 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl289 hu a0
    let p1 := of_not_ne (fun hu => cl42 a2 p0 hu)
    let p2 := fun hu => cl281 p1 hu
    let p3 := fun hu => cl364 hu a0
    let p4 := fun hu => cl277 a4 hu
    let p5 := fun hu => cl534 hu p2 p3 p4 a7 a8
    let p6 := fun hu => cl535 hu p5 p3 a1 a4 a6 a7
    let p7 := of_not_ne (fun hu => cl162 p6 p4 hu)
    let p8 := of_not_ne (fun hu => cl533 p7 hu p2 p3)
    let p9 := fun hu => cl384 p8 hu
    let p10 := fun hu => cl274 a4 hu
    let p11 := of_not_ne (fun hu => cl130 p9 p10 hu)
    let p12 := fun hu => cl395 hu p11
    let p13 := of_not_ne (fun hu => cl110 hu p5 p12)
    let p14 := fun hu => cl198 hu p13
    let p15 := fun hu => cl315 hu p13
    let p16 := fun hu => cl368 hu p7
    let p17 := of_not_ne (fun hu => cl460 a0 p15 hu p16)
    let p18 := fun hu => cl202 hu p17
    let p19 := of_not_ne (fun hu => cl90 hu p3 p16)
    let p20 := fun hu => cl357 p19 hu
    let p21 := fun hu => cl447 hu a3 p0 p20
    let p22 := of_not_ne (fun hu => cl154 a1 p21 hu)
    let p23 := fun hu => cl332 hu p22
    let p24 := of_not_ne (fun hu => cl62 hu a5 p23)
    let p25 := fun hu => cl186 hu p24
    let p26 := fun hu => cl390 p8 hu
    let p27 := fun hu => cl525 hu
    let p28 := of_not_ne (fun hu => cl170 p26 hu p27)
    let p29 := fun hu => cl193 hu p28
    let p30 := of_not_ne (fun hu => cl6 p25 p29 hu)
    let p31 := fun hu => cl185 p30 hu
    cl10 p14 p18 p31
  have cl537 : col 37 ≠ 2 → col 9 = 1 → col 37 ≠ 1 → col 15 ≠ 1 → col 28 ≠ 2 → col 8 ≠ 0 → col 3 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl150 hu a2 a0)
    let p1 := fun hu => cl417 p0 hu
    let p2 := fun hu => cl531 hu p1 a1 a4 a6 a7
    let p3 := fun hu => cl285 hu p0
    let p4 := fun hu => cl536 hu p1 p3 a0 a1 a3 a4 a6 a7
    let p5 := of_not_ne (fun hu => cl158 p2 p4 hu)
    let p6 := fun hu => cl260 hu p5
    let p7 := of_not_ne (fun hu => cl34 a5 hu p6)
    let p8 := fun hu => cl253 p7 hu
    let p9 := of_not_ne (fun hu => cl114 hu p8 a4)
    let p10 := fun hu => cl318 hu p9
    let p11 := fun hu => cl326 hu p5
    let p12 := of_not_ne (fun hu => cl58 p10 hu p11)
    let p13 := fun hu => cl316 p12 hu
    let p14 := fun hu => cl274 a1 hu
    let p15 := fun hu => cl530 hu p10 p14 a4
    let p16 := of_not_ne (fun hu => cl110 hu p13 p15)
    let p17 := of_not_ne (fun hu => cl529 p16 hu p1 a1)
    let p18 := fun hu => cl357 p17 hu
    let p19 := fun hu => cl290 hu p5
    let p20 := of_not_ne (fun hu => cl42 p3 hu p19)
    let p21 := fun hu => cl280 p20 hu
    let p22 := of_not_ne (fun hu => cl94 p18 p21 hu)
    let p23 := fun hu => cl396 p16 hu
    let p24 := fun hu => cl525 hu
    let p25 := of_not_ne (fun hu => cl170 p23 hu p24)
    let p26 := fun hu => cl421 hu p25
    let p27 := of_not_ne (fun hu => cl154 p1 p26 hu)
    cl374 p22 p27
  have cl538 : col 27 = 0 → col 22 ≠ 2 → col 39 ≠ 1 → col 29 = 1 → col 11 ≠ 1 → col 28 ≠ 2 → col 8 ≠ 0 → col 6 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl315 hu a0
    let p1 := fun hu => cl198 hu a0
    let p2 := fun hu => cl396 a0 hu
    let p3 := fun hu => cl505 a1 hu
    let p4 := of_not_ne (fun hu => cl170 p2 hu p3)
    let p5 := fun hu => cl193 hu p4
    let p6 := fun hu => cl421 hu p4
    let p7 := fun hu => cl483 hu
    let p8 := fun hu => cl406 a3 hu
    let p9 := fun hu => cl234 a7 hu
    let p10 := of_not_ne (fun hu => cl78 p9 a8 hu)
    let p11 := fun hu => cl350 p10 hu
    let p12 := of_not_ne (fun hu => cl142 hu p8 p11)
    let p13 := fun hu => cl294 hu p12
    let p14 := of_not_ne (fun hu => cl46 p13 a4 hu)
    let p15 := fun hu => cl263 hu p14
    let p16 := of_not_ne (fun hu => cl38 p7 hu p15)
    let p17 := fun hu => cl409 a3 hu
    let p18 := fun hu => cl328 hu a3
    let p19 := fun hu => cl206 hu p10
    let p20 := fun hu => cl237 a7 hu
    let p21 := of_not_ne (fun hu => cl537 hu p16 p17 p18 a5 a6 p19 p20)
    let p22 := fun hu => cl419 p21 hu
    let p23 := of_not_ne (fun hu => cl154 hu p6 p22)
    let p24 := fun hu => cl330 hu p23
    let p25 := of_not_ne (fun hu => cl62 p24 p18 hu)
    let p26 := fun hu => cl188 hu p25
    let p27 := of_not_ne (fun hu => cl6 hu p5 p26)
    let p28 := fun hu => cl189 p27 hu
    let p29 := of_not_ne (fun hu => cl461 a3 a6 a5 p28 hu a4 a8)
    let p30 := fun hu => cl196 hu p29
    let p31 := of_not_ne (fun hu => cl10 p1 p30 hu)
    let p32 := of_not_ne (fun hu => cl442 p31 p20 hu p19)
    let p33 := fun hu => cl322 hu p32
    let p34 := of_not_ne (fun hu => cl58 p0 p33 hu)
    let p35 := fun hu => cl208 hu p29
    let p36 := of_not_ne (fun hu => cl14 hu p35 p19)
    let p37 := fun hu => cl210 p36 hu
    let p38 := fun hu => cl454 hu p37 p33 a1
    let p39 := of_not_ne (fun hu => cl158 p38 a2 hu)
    cl326 p34 p39
  have cl539 : col 14 = 0 → col 39 ≠ 1 → col 28 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl318 a0 hu
    let p1 := of_not_ne (fun hu => cl114 p0 hu a2)
    let p2 := fun hu => cl253 hu p1
    let p3 := fun hu => cl324 a0 hu
    let p4 := of_not_ne (fun hu => cl158 p3 a1 hu)
    let p5 := fun hu => cl260 hu p4
    cl34 a3 p2 p5
  have cl540 : col 27 = 1 → col 14 ≠ 0 → col 39 ≠ 1 → col 9 = 1 → col 28 ≠ 2 → col 3 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl397 a0 hu
    let p1 := fun hu => cl525 hu
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl420 hu p2
    let p4 := fun hu => cl531 hu p3 a3 a4 a5 a6
    let p5 := fun hu => cl316 hu a0
    let p6 := of_not_ne (fun hu => cl58 a1 p5 hu)
    let p7 := fun hu => cl326 p6 hu
    cl158 p4 a2 p7
  have cl541 : col 39 ≠ 1 → col 29 = 1 → col 11 ≠ 1 → col 28 ≠ 2 → col 8 ≠ 0 → col 6 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl539 hu a0 a3 a4
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl406 a1 hu
    let p3 := fun hu => cl234 a5 hu
    let p4 := of_not_ne (fun hu => cl78 p3 a6 hu)
    let p5 := fun hu => cl350 p4 hu
    let p6 := of_not_ne (fun hu => cl142 hu p2 p5)
    let p7 := fun hu => cl294 hu p6
    let p8 := of_not_ne (fun hu => cl46 p7 a2 hu)
    let p9 := fun hu => cl263 hu p8
    let p10 := of_not_ne (fun hu => cl38 p1 hu p9)
    let p11 := fun hu => cl206 hu p4
    let p12 := fun hu => cl237 a5 hu
    let p13 := fun hu => cl540 hu p0 a0 p10 a3 p11 p12
    let p14 := fun hu => cl274 p10 hu
    let p15 := fun hu => cl530 hu p0 p14 a3
    let p16 := of_not_ne (fun hu => cl110 hu p13 p15)
    let p17 := fun hu => cl396 p16 hu
    let p18 := fun hu => cl525 hu
    let p19 := of_not_ne (fun hu => cl170 p17 hu p18)
    let p20 := fun hu => cl391 hu p19
    let p21 := fun hu => cl393 p16 hu
    let p22 := of_not_ne (fun hu => cl130 p21 p14 hu)
    let p23 := fun hu => cl386 hu p22
    let p24 := of_not_ne (fun hu => cl106 hu p20 p23)
    let p25 := fun hu => cl277 p10 hu
    let p26 := of_not_ne (fun hu => cl538 p16 hu a0 a1 a2 a3 a4 a5 a6)
    let p27 := fun hu => cl368 p26 hu
    let p28 := of_not_ne (fun hu => cl162 hu p25 p27)
    cl387 p24 p28
  have cl542 : col 29 = 1 → col 11 ≠ 1 → col 28 ≠ 2 → col 8 ≠ 0 → col 6 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl403 a0 hu
    let p1 := of_not_ne (fun hu => cl541 hu a0 a1 a2 a3 a4 a5)
    let p2 := fun hu => cl259 hu p1
    let p3 := of_not_ne (fun hu => cl34 a3 p2 hu)
    let p4 := fun hu => cl257 p3 hu
    let p5 := of_not_ne (fun hu => cl126 hu p0 p4)
    let p6 := fun hu => cl282 hu p5
    let p7 := fun hu => cl289 hu p1
    let p8 := of_not_ne (fun hu => cl42 p6 p7 hu)
    let p9 := fun hu => cl287 p8 hu
    let p10 := fun hu => cl483 hu
    let p11 := fun hu => cl406 a0 hu
    let p12 := fun hu => cl234 a4 hu
    let p13 := of_not_ne (fun hu => cl78 p12 a5 hu)
    let p14 := fun hu => cl350 p13 hu
    let p15 := of_not_ne (fun hu => cl142 hu p11 p14)
    let p16 := fun hu => cl294 hu p15
    let p17 := of_not_ne (fun hu => cl46 p16 a1 hu)
    let p18 := fun hu => cl263 hu p17
    let p19 := of_not_ne (fun hu => cl38 p10 hu p18)
    let p20 := fun hu => cl409 a0 hu
    let p21 := fun hu => cl328 hu a0
    let p22 := fun hu => cl206 hu p13
    let p23 := fun hu => cl237 a4 hu
    cl537 p9 p19 p20 p21 a2 a3 p22 p23
  have cl543 : col 15 ≠ 1 → col 9 = 1 → col 39 = 1 → col 29 = 2 → col 28 ≠ 2 → col 8 ≠ 0 → col 3 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl329 hu a3
    let p1 := of_not_ne (fun hu => cl62 hu a0 p0)
    let p2 := fun hu => cl330 p1 hu
    let p3 := fun hu => cl410 a3 hu
    let p4 := of_not_ne (fun hu => cl537 p3 a1 hu a0 a4 a5 a6 a7)
    let p5 := fun hu => cl418 p4 hu
    let p6 := of_not_ne (fun hu => cl154 p2 p5 hu)
    let p7 := fun hu => cl374 hu p6
    let p8 := fun hu => cl364 hu a2
    let p9 := fun hu => cl277 a1 hu
    let p10 := fun hu => cl534 hu p7 p8 p9 a6 a7
    let p11 := fun hu => cl535 hu p10 p8 p2 a1 a4 a6
    let p12 := of_not_ne (fun hu => cl162 p11 p9 hu)
    let p13 := of_not_ne (fun hu => cl533 p12 hu p7 p8)
    let p14 := fun hu => cl384 p13 hu
    let p15 := fun hu => cl274 a1 hu
    let p16 := of_not_ne (fun hu => cl130 p14 p15 hu)
    let p17 := fun hu => cl395 hu p16
    let p18 := of_not_ne (fun hu => cl110 hu p10 p17)
    let p19 := fun hu => cl198 hu p18
    let p20 := fun hu => cl186 hu p1
    let p21 := fun hu => cl390 p13 hu
    let p22 := fun hu => cl522 a3 hu
    let p23 := of_not_ne (fun hu => cl170 p21 hu p22)
    let p24 := fun hu => cl193 hu p23
    let p25 := of_not_ne (fun hu => cl6 p20 p24 hu)
    let p26 := fun hu => cl185 p25 hu
    let p27 := of_not_ne (fun hu => cl10 p19 hu p26)
    let p28 := fun hu => cl315 hu p18
    let p29 := fun hu => cl368 hu p12
    let p30 := of_not_ne (fun hu => cl460 a2 p28 hu p29)
    cl202 p27 p30
  have cl544 : col 2 = 2 → col 1 ≠ 1 → col 20 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl185 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu a1 p0)
    let p2 := fun hu => cl189 p1 hu
    let p3 := fun hu => cl197 a0 hu
    let p4 := of_not_ne (fun hu => cl86 a3 hu p3)
    let p5 := fun hu => cl352 hu p4
    cl82 p2 p5 a2
  have cl545 : col 27 = 1 → col 38 ≠ 1 → col 40 ≠ 1 → col 22 ≠ 1 → col 3 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl397 a0 hu
    let p1 := fun hu => cl525 hu
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl420 hu p2
    let p4 := of_not_ne (fun hu => cl534 a0 hu a3 a2 a4 a5)
    let p5 := fun hu => cl374 p4 hu
    cl154 p3 a1 p5
  have cl546 : col 27 = 0 → col 2 ≠ 2 → col 40 ≠ 1 → col 32 ≠ 1 → col 39 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl396 a0 hu
    let p1 := fun hu => cl525 hu
    let p2 := of_not_ne (fun hu => cl170 p0 hu p1)
    let p3 := fun hu => cl391 hu p2
    let p4 := fun hu => cl393 a0 hu
    let p5 := of_not_ne (fun hu => cl130 p4 a3 hu)
    let p6 := fun hu => cl386 hu p5
    let p7 := of_not_ne (fun hu => cl106 hu p3 p6)
    let p8 := fun hu => cl387 p7 hu
    let p9 := fun hu => cl315 hu a0
    let p10 := fun hu => cl198 hu a0
    let p11 := of_not_ne (fun hu => cl10 p10 hu a1)
    let p12 := fun hu => cl202 p11 hu
    let p13 := of_not_ne (fun hu => cl460 a4 p9 p12 hu)
    let p14 := fun hu => cl368 p13 hu
    cl162 p8 a2 p14
  have cl547 : col 40 = 0 → col 33 ≠ 0 → col 22 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl213 hu a0
    let p1 := of_not_ne (fun hu => cl14 p0 hu a3)
    let p2 := fun hu => cl211 p1 hu
    let p3 := fun hu => cl366 hu a0
    let p4 := of_not_ne (fun hu => cl90 p3 a2 hu)
    let p5 := fun hu => cl362 p4 hu
    cl134 a1 p2 p5
  have cl548 : col 9 = 1 → col 39 = 1 → col 29 = 2 → col 28 ≠ 2 → col 8 ≠ 0 → col 3 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl543 hu a0 a1 a2 a3 a4 a5 a6)
    let p1 := fun hu => cl331 p0 hu
    let p2 := fun hu => cl187 hu p0
    let p3 := fun hu => cl356 hu a2
    let p4 := fun hu => cl544 hu p2 p3 a6
    let p5 := fun hu => cl277 a0 hu
    let p6 := fun hu => cl274 a0 hu
    let p7 := fun hu => cl546 hu p4 p5 p6 a1
    let p8 := fun hu => cl364 hu a1
    let p9 := fun hu => cl545 hu p1 p5 p8 a5 a6
    let p10 := of_not_ne (fun hu => cl110 p7 p9 hu)
    let p11 := of_not_ne (fun hu => cl530 p10 hu p6 a3)
    let p12 := fun hu => cl321 p11 hu
    let p13 := fun hu => cl547 hu p12 p8 a5
    let p14 := of_not_ne (fun hu => cl162 p13 p5 hu)
    let p15 := fun hu => cl395 p10 hu
    let p16 := of_not_ne (fun hu => cl130 hu p6 p15)
    let p17 := fun hu => cl384 hu p16
    let p18 := of_not_ne (fun hu => cl533 p14 p17 hu p8)
    let p19 := fun hu => cl374 p18 hu
    let p20 := of_not_ne (fun hu => cl154 hu p1 p19)
    let p21 := fun hu => cl389 hu p14
    let p22 := of_not_ne (fun hu => cl106 p17 hu p21)
    let p23 := fun hu => cl391 p22 hu
    let p24 := fun hu => cl522 a2 hu
    let p25 := of_not_ne (fun hu => cl170 hu p23 p24)
    cl420 p20 p25
  have cl549 : col 9 = 2 → col 25 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl269 a0 hu
    let p2 := of_not_ne (fun hu => cl74 hu p0 p1)
    let p3 := fun hu => cl300 hu p2
    let p4 := fun hu => cl434 hu
    let p5 := fun hu => cl464 a0 hu
    let p6 := of_not_ne (fun hu => cl166 hu p4 p5)
    let p7 := fun hu => cl375 hu p6
    let p8 := fun hu => cl272 a0 hu
    let p9 := of_not_ne (fun hu => cl98 p7 hu p8)
    let p10 := fun hu => cl304 hu p9
    let p11 := of_not_ne (fun hu => cl50 p3 p10 hu)
    let p12 := fun hu => cl431 hu
    let p13 := fun hu => cl266 a0 hu
    let p14 := of_not_ne (fun hu => cl70 hu p12 p13)
    let p15 := fun hu => cl339 p14 hu
    let p16 := of_not_ne (fun hu => cl102 p15 a1 hu)
    let p17 := of_not_ne (fun hu => cl491 p16 hu)
    cl299 p11 p17
  have cl550 : col 10 = 1 → col 23 ≠ 0 → col 38 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl286 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu p0 a3)
    let p2 := fun hu => cl417 p1 hu
    let p3 := fun hu => cl280 a0 hu
    let p4 := of_not_ne (fun hu => cl94 a1 p3 hu)
    let p5 := fun hu => cl374 p4 hu
    cl154 p2 a2 p5
  have cl551 : col 39 = 2 → col 10 ≠ 1 → col 31 ≠ 2 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl290 hu a0
    let p1 := of_not_ne (fun hu => cl42 hu a1 p0)
    let p2 := fun hu => cl282 p1 hu
    let p3 := fun hu => cl260 hu a0
    let p4 := of_not_ne (fun hu => cl34 a3 hu p3)
    let p5 := fun hu => cl256 p4 hu
    cl126 p2 p5 a2
  have cl552 : col 29 = 2 → col 28 ≠ 2 → col 8 ≠ 0 → col 9 = 1 → col 3 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl548 a3 hu a0 a1 a2 a4 a5
    let p1 := fun hu => cl539 hu p0 a1 a2
    let p2 := fun hu => cl540 hu p1 p0 a3 a1 a4 a5
    let p3 := fun hu => cl274 a3 hu
    let p4 := fun hu => cl530 hu p1 p3 a1
    let p5 := of_not_ne (fun hu => cl110 hu p2 p4)
    let p6 := fun hu => cl396 p5 hu
    let p7 := fun hu => cl522 a0 hu
    let p8 := of_not_ne (fun hu => cl170 p6 hu p7)
    let p9 := fun hu => cl391 hu p8
    let p10 := fun hu => cl393 p5 hu
    let p11 := of_not_ne (fun hu => cl130 p10 p3 hu)
    let p12 := fun hu => cl386 hu p11
    let p13 := of_not_ne (fun hu => cl106 hu p9 p12)
    let p14 := fun hu => cl369 hu p13
    let p15 := fun hu => cl421 hu p8
    let p16 := fun hu => cl410 a0 hu
    let p17 := fun hu => cl550 hu p14 p15 p16
    let p18 := fun hu => cl404 a0 hu
    let p19 := fun hu => cl551 hu p17 p18 a2
    let p20 := of_not_ne (fun hu => cl158 hu p0 p19)
    let p21 := fun hu => cl363 hu p20
    let p22 := fun hu => cl387 p13 hu
    let p23 := fun hu => cl277 a3 hu
    let p24 := of_not_ne (fun hu => cl162 p22 p23 hu)
    let p25 := fun hu => cl368 hu p24
    let p26 := of_not_ne (fun hu => cl90 p21 hu p25)
    let p27 := fun hu => cl358 p26 hu
    let p28 := fun hu => cl288 hu p20
    let p29 := of_not_ne (fun hu => cl42 p28 p17 hu)
    let p30 := fun hu => cl281 p29 hu
    cl94 p14 p27 p30
  have cl553 : col 28 ≠ 2 → col 8 ≠ 0 → col 6 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl240 a2 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl427 hu
    let p3 := fun hu => cl234 a2 hu
    let p4 := of_not_ne (fun hu => cl78 p3 a3 hu)
    let p5 := fun hu => cl227 hu p4
    let p6 := of_not_ne (fun hu => cl22 p2 hu p5)
    let p7 := fun hu => cl229 p6 hu
    let p8 := fun hu => cl549 hu p7
    let p9 := of_not_ne (fun hu => cl38 p1 hu p8)
    let p10 := fun hu => cl262 p9 hu
    let p11 := fun hu => cl542 hu p10 a0 a1 a2 a3
    let p12 := fun hu => cl206 hu p4
    let p13 := fun hu => cl237 a2 hu
    let p14 := fun hu => cl552 hu a0 a1 p9 p12 p13
    cl118 p0 p11 p14
  have cl554 : col 8 ≠ 0 → col 6 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl240 a1 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl427 hu
    let p3 := fun hu => cl234 a1 hu
    let p4 := of_not_ne (fun hu => cl78 p3 a2 hu)
    let p5 := fun hu => cl227 hu p4
    let p6 := of_not_ne (fun hu => cl22 p2 hu p5)
    let p7 := fun hu => cl229 p6 hu
    let p8 := fun hu => cl549 hu p7
    let p9 := of_not_ne (fun hu => cl38 p1 hu p8)
    let p10 := fun hu => cl262 p9 hu
    let p11 := of_not_ne (fun hu => cl553 hu a0 a1 a2)
    let p12 := fun hu => cl293 hu p11
    let p13 := of_not_ne (fun hu => cl46 hu p10 p12)
    let p14 := fun hu => cl294 p13 hu
    let p15 := fun hu => cl350 p4 hu
    let p16 := of_not_ne (fun hu => cl142 p14 hu p15)
    let p17 := fun hu => cl406 hu p16
    let p18 := fun hu => cl246 hu p13
    let p19 := fun hu => cl254 hu p11
    let p20 := of_not_ne (fun hu => cl34 a0 hu p19)
    let p21 := fun hu => cl244 hu p20
    let p22 := of_not_ne (fun hu => cl30 p18 p21 hu)
    let p23 := fun hu => cl251 p22 hu
    cl118 p0 p17 p23
  have cl555 : col 29 = 1 → col 7 ≠ 0 → col 11 ≠ 1 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl406 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a3)
    let p2 := fun hu => cl294 hu p1
    let p3 := fun hu => cl250 hu a0
    let p4 := of_not_ne (fun hu => cl30 a1 p3 hu)
    let p5 := fun hu => cl248 p4 hu
    cl46 p2 a2 p5
  have cl556 : col 26 = 2 → col 22 ≠ 2 → col 23 ≠ 0 → col 40 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl389 a0 hu
    let p1 := of_not_ne (fun hu => cl162 hu a3 p0)
    let p2 := fun hu => cl366 hu p1
    let p3 := fun hu => cl371 hu a0
    let p4 := of_not_ne (fun hu => cl94 a2 hu p3)
    let p5 := fun hu => cl358 hu p4
    cl90 p2 p5 a1
  have cl557 : col 26 = 1 → col 23 ≠ 0 → col 38 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl391 a0 hu
    let p1 := fun hu => cl525 hu
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl420 hu p2
    let p4 := fun hu => cl370 hu a0
    let p5 := of_not_ne (fun hu => cl94 a1 p4 hu)
    let p6 := fun hu => cl374 p5 hu
    cl154 p3 a2 p6
  have cl558 : col 23 ≠ 0 → col 38 ≠ 1 → col 26 ≠ 0 → col 14 ≠ 2 → col 39 ≠ 0 → col 40 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl557 hu a0 a1
    let p1 := of_not_ne (fun hu => cl106 a2 p0 hu)
    let p2 := fun hu => cl389 p1 hu
    let p3 := of_not_ne (fun hu => cl162 hu a5 p2)
    let p4 := of_not_ne (fun hu => cl556 p1 hu a0 a5)
    let p5 := fun hu => cl93 hu p4
    let p6 := of_not_ne (fun hu => cl547 p3 hu p5 a6)
    let p7 := fun hu => cl321 hu p6
    let p8 := fun hu => cl365 p4 hu
    let p9 := of_not_ne (fun hu => cl158 a4 hu p8)
    let p10 := fun hu => cl325 hu p9
    cl58 p7 p10 a3
  have cl559 : col 23 = 0 → col 26 ≠ 0 → col 14 ≠ 2 → col 10 ≠ 1 → col 39 ≠ 0 → col 40 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl96 a0 hu
    let p1 := fun hu => cl279 hu a0
    let p2 := of_not_ne (fun hu => cl42 p1 a3 hu)
    let p3 := fun hu => cl290 p2 hu
    let p4 := of_not_ne (fun hu => cl158 a4 hu p3)
    let p5 := fun hu => cl364 hu p4
    let p6 := fun hu => cl533 hu a1 p0 p5
    let p7 := of_not_ne (fun hu => cl162 hu a5 p6)
    let p8 := fun hu => cl325 hu p4
    let p9 := of_not_ne (fun hu => cl58 hu p8 a2)
    let p10 := fun hu => cl321 p9 hu
    cl547 p7 p10 p5 a6
  have cl560 : col 28 = 2 → col 10 ≠ 1 → col 37 ≠ 2 → col 39 ≠ 0 → col 40 ≠ 1 → col 32 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl401 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu a5 p0)
    let p2 := fun hu => cl384 hu p1
    let p3 := fun hu => cl320 hu a0
    let p4 := fun hu => cl559 hu p2 p3 a1 a3 a4 a6
    let p5 := fun hu => cl447 hu a2 a1 p4
    cl558 p4 p5 p2 p3 a3 a4 a6
  have cl561 : col 26 ≠ 0 → col 38 ≠ 1 → col 23 ≠ 0 → col 39 ≠ 0 → col 40 ≠ 1 → col 32 ≠ 1 → col 3 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl557 hu a2 a1
    let p1 := of_not_ne (fun hu => cl106 a0 p0 hu)
    let p2 := fun hu => cl386 p1 hu
    let p3 := of_not_ne (fun hu => cl130 hu a5 p2)
    let p4 := fun hu => cl393 hu p3
    let p5 := fun hu => cl371 hu p1
    let p6 := of_not_ne (fun hu => cl556 p1 hu a2 a4)
    let p7 := fun hu => cl93 hu p6
    let p8 := fun hu => cl534 hu p5 p7 a4 a6 a7
    let p9 := of_not_ne (fun hu => cl558 a2 a1 a0 hu a3 a4 a6)
    let p10 := fun hu => cl317 p9 hu
    cl110 p4 p8 p10
  have cl562 : col 26 = 0 → col 20 ≠ 2 → col 39 ≠ 0 → col 28 ≠ 0 → col 40 ≠ 1 → col 32 ≠ 1 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl390 a0 hu
    let p1 := fun hu => cl525 hu
    let p2 := of_not_ne (fun hu => cl170 p0 hu p1)
    let p3 := fun hu => cl397 hu p2
    let p4 := fun hu => cl384 a0 hu
    let p5 := of_not_ne (fun hu => cl130 p4 a5 hu)
    let p6 := fun hu => cl395 hu p5
    let p7 := of_not_ne (fun hu => cl110 hu p3 p6)
    let p8 := of_not_ne (fun hu => cl437 p7 a3 a5 hu)
    let p9 := fun hu => cl193 hu p2
    let p10 := fun hu => cl544 hu p9 a1 a6
    let p11 := fun hu => cl546 p7 p10 a4 a5 hu
    let p12 := of_not_ne (fun hu => cl158 a2 p11 hu)
    cl326 p8 p12
  have cl563 : col 23 ≠ 0 → col 26 ≠ 0 → col 10 ≠ 1 → col 37 ≠ 2 → col 39 ≠ 0 → col 40 ≠ 1 → col 32 ≠ 1 → col 3 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl447 hu a3 a2 a0
    cl561 a1 p0 a0 a4 a5 a6 a7 a8
  have cl564 : col 6 = 0 → col 19 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl240 a0 hu
    let p1 := of_not_ne (fun hu => cl554 hu a0 a1)
    let p2 := fun hu => cl243 hu p1
    let p3 := fun hu => cl483 hu
    let p4 := fun hu => cl427 hu
    let p5 := fun hu => cl234 a0 hu
    let p6 := of_not_ne (fun hu => cl78 p5 a1 hu)
    let p7 := fun hu => cl227 hu p6
    let p8 := of_not_ne (fun hu => cl22 p4 hu p7)
    let p9 := fun hu => cl229 p8 hu
    let p10 := fun hu => cl549 hu p9
    let p11 := of_not_ne (fun hu => cl38 p3 hu p10)
    let p12 := fun hu => cl262 p11 hu
    let p13 := fun hu => cl350 p6 hu
    let p14 := fun hu => cl555 hu p2 p12 p13
    let p15 := of_not_ne (fun hu => cl118 p0 p14 hu)
    let p16 := fun hu => cl356 hu p15
    let p17 := fun hu => cl258 p1 hu
    let p18 := fun hu => cl252 p1 hu
    let p19 := fun hu => cl277 p11 hu
    let p20 := fun hu => cl274 p11 hu
    let p21 := fun hu => cl237 a0 hu
    let p22 := fun hu => cl562 hu p16 p17 p18 p19 p20 p21
    let p23 := fun hu => cl255 p1 hu
    let p24 := fun hu => cl404 p15 hu
    let p25 := of_not_ne (fun hu => cl126 p23 hu p24)
    let p26 := fun hu => cl283 hu p25
    let p27 := fun hu => cl410 p15 hu
    let p28 := fun hu => cl206 hu p6
    let p29 := of_not_ne (fun hu => cl563 hu p22 p26 p27 p17 p19 p20 p28 p21)
    let p30 := fun hu => cl357 hu p29
    let p31 := fun hu => cl372 p29 hu
    let p32 := fun hu => cl529 hu p30 p31 p11
    let p33 := of_not_ne (fun hu => cl559 p29 p22 hu p26 p17 p19 p28)
    let p34 := fun hu => cl317 p33 hu
    let p35 := of_not_ne (fun hu => cl110 p32 hu p34)
    let p36 := fun hu => cl96 p29 hu
    let p37 := fun hu => cl279 hu p29
    let p38 := of_not_ne (fun hu => cl42 p37 p26 hu)
    let p39 := fun hu => cl290 p38 hu
    let p40 := of_not_ne (fun hu => cl158 p17 hu p39)
    let p41 := fun hu => cl364 hu p40
    cl534 p35 p36 p41 p19 p28 p21
  have cl565 : col 14 = 2 → col 21 ≠ 0 → col 3 ≠ 2 → col 39 ≠ 0 → col 27 ≠ 0 → col 40 ≠ 1 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl317 a0 hu
    let p1 := of_not_ne (fun hu => cl110 a4 hu p0)
    let p2 := fun hu => cl326 a0 hu
    let p3 := of_not_ne (fun hu => cl158 a3 hu p2)
    let p4 := fun hu => cl364 hu p3
    cl534 p1 a6 p4 a5 a2 a1
  have cl566 : col 29 = 0 → col 15 ≠ 2 → col 37 ≠ 1 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl327 hu a0
    let p1 := of_not_ne (fun hu => cl62 p0 hu a1)
    let p2 := fun hu => cl331 p1 hu
    let p3 := fun hu => cl408 a0 hu
    let p4 := of_not_ne (fun hu => cl150 p3 a2 hu)
    let p5 := fun hu => cl419 p4 hu
    cl154 a3 p2 p5
  have cl567 : col 29 = 1 → col 21 ≠ 0 → col 3 ≠ 2 → col 7 ≠ 0 → col 11 ≠ 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl564 hu a5
    let p1 := fun hu => cl241 hu a0
    let p2 := of_not_ne (fun hu => cl26 p0 p1 hu)
    let p3 := fun hu => cl236 p2 hu
    let p4 := of_not_ne (fun hu => cl78 hu a5 p3)
    let p5 := fun hu => cl204 hu p4
    let p6 := fun hu => cl239 p2 hu
    let p7 := of_not_ne (fun hu => cl86 a1 hu p6)
    let p8 := fun hu => cl208 hu p7
    cl14 p5 p8 a2
  have cl568 : col 21 ≠ 0 → col 3 ≠ 2 → col 8 = 0 → col 9 = 1 → col 23 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl372 a4 hu
    let p1 := fun hu => cl243 hu a2
    let p2 := fun hu => cl262 a3 hu
    let p3 := fun hu => cl567 hu a0 a1 p1 p2 a5
    let p4 := fun hu => cl255 a2 hu
    let p5 := fun hu => cl369 a4 hu
    let p6 := fun hu => cl258 a2 hu
    let p7 := fun hu => cl357 hu a4
    let p8 := fun hu => cl529 hu p7 p0 a3
    let p9 := fun hu => cl277 a3 hu
    let p10 := fun hu => cl96 a4 hu
    let p11 := fun hu => cl565 hu a0 a1 p6 p8 p9 p10
    let p12 := of_not_ne (fun hu => cl559 a4 p5 p11 hu p6 p9 a1)
    let p13 := fun hu => cl283 p12 hu
    let p14 := of_not_ne (fun hu => cl126 p4 p13 hu)
    let p15 := fun hu => cl404 hu p14
    let p16 := of_not_ne (fun hu => cl118 hu p3 p15)
    let p17 := fun hu => cl286 p12 hu
    let p18 := of_not_ne (fun hu => cl566 p16 hu p17 p0)
    let p19 := fun hu => cl332 p18 hu
    let p20 := of_not_ne (fun hu => cl154 p0 hu p19)
    let p21 := fun hu => cl421 p20 hu
    let p22 := fun hu => cl525 hu
    let p23 := of_not_ne (fun hu => cl170 hu p21 p22)
    let p24 := fun hu => cl192 hu p23
    let p25 := fun hu => cl188 hu p18
    let p26 := of_not_ne (fun hu => cl6 p24 hu p25)
    let p27 := fun hu => cl184 p26 hu
    let p28 := fun hu => cl289 p12 hu
    let p29 := of_not_ne (fun hu => cl158 p6 p28 hu)
    let p30 := fun hu => cl365 hu p29
    let p31 := of_not_ne (fun hu => cl90 p7 hu p30)
    let p32 := fun hu => cl361 p31 hu
    let p33 := fun hu => cl442 hu a0 p32 a1
    let p34 := of_not_ne (fun hu => cl10 hu p27 p33)
    let p35 := fun hu => cl564 hu a5
    let p36 := of_not_ne (fun hu => cl440 p35 hu p27 p15 a1 a5 p25)
    cl201 p34 p36
  have cl569 : col 37 ≠ 1 → col 29 = 0 → col 29 ≠ 2 → col 2 ≠ 0 → col 3 ≠ 2 → col 8 = 0 → col 27 ≠ 0 → col 23 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl240 hu a1
    let p1 := fun hu => cl372 a7 hu
    let p2 := of_not_ne (fun hu => cl566 a1 hu a0 p1)
    let p3 := fun hu => cl332 p2 hu
    let p4 := of_not_ne (fun hu => cl154 p1 hu p3)
    let p5 := fun hu => cl421 p4 hu
    let p6 := fun hu => cl119 a1 hu
    let p7 := fun hu => cl524 p6 hu
    let p8 := of_not_ne (fun hu => cl170 hu p5 p7)
    let p9 := fun hu => cl192 hu p8
    let p10 := fun hu => cl188 hu p2
    let p11 := of_not_ne (fun hu => cl6 p9 hu p10)
    let p12 := fun hu => cl184 p11 hu
    let p13 := of_not_ne (fun hu => cl440 p0 hu p12 a2 a4 a8 p10)
    let p14 := fun hu => cl321 hu p13
    let p15 := fun hu => cl279 hu a7
    let p16 := of_not_ne (fun hu => cl519 a5 a2 a0 p15 hu)
    let p17 := fun hu => cl326 hu p16
    let p18 := of_not_ne (fun hu => cl58 p14 hu p17)
    let p19 := of_not_ne (fun hu => cl10 a3 p12 hu)
    let p20 := fun hu => cl200 p19 hu
    let p21 := of_not_ne (fun hu => cl110 a6 hu p20)
    cl316 p18 p21
  have cl570 : col 29 = 0 → col 29 ≠ 2 → col 3 ≠ 2 → col 8 = 0 → col 9 = 1 → col 23 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl357 hu a5
    let p1 := fun hu => cl372 a5 hu
    let p2 := fun hu => cl529 hu p0 p1 a4
    let p3 := fun hu => cl369 a5 hu
    let p4 := of_not_ne (fun hu => cl568 hu a2 a3 a4 a5 a6)
    let p5 := fun hu => cl195 hu p4
    let p6 := of_not_ne (fun hu => cl569 hu a0 a1 p5 a2 a3 p2 a5 a6)
    let p7 := fun hu => cl286 hu p6
    let p8 := fun hu => cl258 a3 hu
    let p9 := fun hu => cl277 a4 hu
    let p10 := of_not_ne (fun hu => cl559 a5 p3 hu p7 p8 p9 a2)
    let p11 := fun hu => cl317 p10 hu
    let p12 := of_not_ne (fun hu => cl110 p2 hu p11)
    let p13 := fun hu => cl397 p12 hu
    let p14 := fun hu => cl119 a0 hu
    let p15 := fun hu => cl524 p14 hu
    let p16 := of_not_ne (fun hu => cl170 hu p13 p15)
    let p17 := fun hu => cl192 hu p16
    let p18 := fun hu => cl327 hu a0
    let p19 := fun hu => cl279 hu a5
    let p20 := fun hu => cl95 a5 hu
    let p21 := of_not_ne (fun hu => cl452 p6 p19 p20 hu)
    let p22 := fun hu => cl332 hu p21
    let p23 := of_not_ne (fun hu => cl62 p18 hu p22)
    let p24 := fun hu => cl187 hu p23
    let p25 := fun hu => cl199 hu p12
    let p26 := of_not_ne (fun hu => cl10 p5 p25 hu)
    let p27 := fun hu => cl185 hu p26
    cl6 p17 p24 p27
  have cl571 : col 2 ≠ 1 → col 14 ≠ 2 → col 1 ≠ 2 → col 29 ≠ 2 → col 2 ≠ 0 → col 3 ≠ 2 → col 27 ≠ 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl10 a4 a0 hu)
    let p1 := fun hu => cl200 p0 hu
    let p2 := of_not_ne (fun hu => cl110 a6 hu p1)
    let p3 := fun hu => cl316 hu p2
    let p4 := of_not_ne (fun hu => cl58 hu p3 a1)
    let p5 := fun hu => cl564 hu a7
    let p6 := of_not_ne (fun hu => cl440 p5 hu a0 a3 a5 a7 a2)
    cl321 p4 p6
  have cl572 : col 29 ≠ 2 → col 3 ≠ 2 → col 8 = 0 → col 9 = 1 → col 23 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl372 a4 hu
    let p1 := fun hu => cl570 hu a0 a1 a2 a3 a4 a5
    let p2 := of_not_ne (fun hu => cl118 p1 hu a0)
    let p3 := fun hu => cl409 p2 hu
    let p4 := fun hu => cl279 hu a4
    let p5 := of_not_ne (fun hu => cl519 a2 a0 p3 p4 hu)
    let p6 := fun hu => cl326 hu p5
    let p7 := of_not_ne (fun hu => cl568 hu a1 a2 a3 a4 a5)
    let p8 := fun hu => cl351 hu p7
    let p9 := fun hu => cl355 hu p2
    let p10 := of_not_ne (fun hu => cl82 p8 p9 hu)
    let p11 := fun hu => cl191 hu p10
    let p12 := fun hu => cl195 hu p7
    let p13 := fun hu => cl357 hu a4
    let p14 := fun hu => cl529 hu p13 p0 a3
    let p15 := of_not_ne (fun hu => cl571 hu p6 p11 a0 p12 a1 p14 a5)
    let p16 := fun hu => cl184 hu p15
    let p17 := of_not_ne (fun hu => cl6 hu p16 p11)
    let p18 := fun hu => cl192 p17 hu
    let p19 := fun hu => cl525 hu
    let p20 := of_not_ne (fun hu => cl170 p18 hu p19)
    let p21 := fun hu => cl421 hu p20
    let p22 := fun hu => cl186 p17 hu
    let p23 := fun hu => cl328 hu p2
    let p24 := of_not_ne (fun hu => cl62 p22 p23 hu)
    let p25 := fun hu => cl332 p24 hu
    cl154 p0 p21 p25
  have cl573 : col 3 ≠ 2 → col 8 = 0 → col 9 = 1 → col 23 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl357 hu a3
    let p1 := fun hu => cl372 a3 hu
    let p2 := fun hu => cl529 hu p0 p1 a2
    let p3 := fun hu => cl369 a3 hu
    let p4 := fun hu => cl255 a1 hu
    let p5 := of_not_ne (fun hu => cl572 hu a0 a1 a2 a3 a4)
    let p6 := fun hu => cl404 p5 hu
    let p7 := of_not_ne (fun hu => cl126 p4 hu p6)
    let p8 := fun hu => cl283 hu p7
    let p9 := fun hu => cl258 a1 hu
    let p10 := fun hu => cl277 a2 hu
    let p11 := of_not_ne (fun hu => cl559 a3 p3 hu p8 p9 p10 a0)
    let p12 := fun hu => cl317 p11 hu
    let p13 := of_not_ne (fun hu => cl110 p2 hu p12)
    let p14 := fun hu => cl397 p13 hu
    let p15 := fun hu => cl525 hu
    let p16 := of_not_ne (fun hu => cl170 hu p14 p15)
    let p17 := fun hu => cl192 hu p16
    let p18 := of_not_ne (fun hu => cl568 hu a0 a1 a2 a3 a4)
    let p19 := fun hu => cl351 hu p18
    let p20 := fun hu => cl356 hu p5
    let p21 := of_not_ne (fun hu => cl82 p19 hu p20)
    let p22 := fun hu => cl190 hu p21
    let p23 := fun hu => cl195 hu p18
    let p24 := fun hu => cl199 hu p13
    let p25 := of_not_ne (fun hu => cl10 p23 p24 hu)
    let p26 := fun hu => cl185 hu p25
    cl6 p17 p22 p26
  have cl574 : col 27 = 2 → col 14 ≠ 1 → col 2 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl317 hu a0
    let p1 := of_not_ne (fun hu => cl58 hu a1 p0)
    let p2 := fun hu => cl321 p1 hu
    let p3 := fun hu => cl200 hu a0
    let p4 := of_not_ne (fun hu => cl10 a2 hu p3)
    let p5 := fun hu => cl202 p4 hu
    cl134 p2 p5 a3
  have cl575 : col 29 = 2 → col 33 ≠ 2 → col 21 ≠ 2 → col 39 ≠ 0 → col 31 ≠ 0 → col 27 ≠ 0 → col 10 ≠ 0 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl404 a0 hu
    let p1 := of_not_ne (fun hu => cl126 a4 hu p0)
    let p2 := fun hu => cl283 hu p1
    let p3 := of_not_ne (fun hu => cl42 a6 p2 hu)
    let p4 := fun hu => cl290 p3 hu
    let p5 := of_not_ne (fun hu => cl158 a3 hu p4)
    let p6 := fun hu => cl325 hu p5
    let p7 := fun hu => cl242 hu a0
    let p8 := of_not_ne (fun hu => cl26 a7 hu p7)
    let p9 := fun hu => cl238 p8 hu
    let p10 := of_not_ne (fun hu => cl86 hu p9 a2)
    let p11 := fun hu => cl195 hu p10
    let p12 := fun hu => cl574 hu p6 p11 a1
    let p13 := of_not_ne (fun hu => cl110 a5 hu p12)
    let p14 := fun hu => cl397 p13 hu
    let p15 := fun hu => cl522 a0 hu
    let p16 := of_not_ne (fun hu => cl170 hu p14 p15)
    let p17 := fun hu => cl192 hu p16
    let p18 := fun hu => cl351 hu p10
    let p19 := fun hu => cl356 hu a0
    let p20 := of_not_ne (fun hu => cl82 p18 hu p19)
    let p21 := fun hu => cl190 hu p20
    let p22 := fun hu => cl199 hu p13
    let p23 := of_not_ne (fun hu => cl10 p11 p22 hu)
    let p24 := fun hu => cl185 hu p23
    cl6 p17 p21 p24
  have cl576 : col 37 = 1 → col 15 ≠ 1 → col 29 ≠ 2 → col 23 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl409 hu a0
    let p1 := of_not_ne (fun hu => cl118 hu p0 a2)
    let p2 := fun hu => cl327 hu p1
    let p3 := fun hu => cl279 hu a3
    let p4 := fun hu => cl95 a3 hu
    let p5 := of_not_ne (fun hu => cl452 a0 p3 p4 hu)
    let p6 := fun hu => cl332 hu p5
    cl62 p2 a1 p6
  have cl577 : col 2 = 2 → col 29 ≠ 2 → col 40 = 0 → col 3 ≠ 1 → col 8 = 0 → col 27 ≠ 0 → col 23 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl200 a0 hu
    let p1 := of_not_ne (fun hu => cl110 a5 hu p0)
    let p2 := fun hu => cl316 hu p1
    let p3 := fun hu => cl397 p1 hu
    let p4 := fun hu => cl525 hu
    let p5 := of_not_ne (fun hu => cl170 hu p3 p4)
    let p6 := fun hu => cl192 hu p5
    let p7 := fun hu => cl185 hu a0
    let p8 := of_not_ne (fun hu => cl6 p6 hu p7)
    let p9 := fun hu => cl187 p8 hu
    let p10 := fun hu => cl576 hu p9 a1 a6
    let p11 := fun hu => cl279 hu a6
    let p12 := of_not_ne (fun hu => cl519 a4 a1 p10 p11 hu)
    let p13 := fun hu => cl326 hu p12
    let p14 := of_not_ne (fun hu => cl58 hu p2 p13)
    let p15 := fun hu => cl365 hu p12
    let p16 := of_not_ne (fun hu => cl488 a2 a3 hu p15)
    cl321 p14 p16
  have cl578 : col 2 = 0 → col 29 ≠ 2 → col 40 = 0 → col 21 ≠ 2 → col 3 ≠ 1 → col 8 = 0 → col 23 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl279 hu a6
    let p1 := fun hu => cl201 a0 hu
    let p2 := of_not_ne (fun hu => cl488 a2 a4 p1 hu)
    let p3 := fun hu => cl365 p2 hu
    let p4 := of_not_ne (fun hu => cl519 a5 a1 hu p0 p3)
    let p5 := of_not_ne (fun hu => cl576 p4 hu a1 a6)
    let p6 := fun hu => cl328 p5 hu
    let p7 := of_not_ne (fun hu => cl118 hu p6 a1)
    let p8 := fun hu => cl354 hu p7
    let p9 := fun hu => cl195 a0 hu
    let p10 := of_not_ne (fun hu => cl86 p9 hu a3)
    let p11 := fun hu => cl352 hu p10
    let p12 := fun hu => cl183 hu a0
    let p13 := fun hu => cl187 hu p5
    let p14 := of_not_ne (fun hu => cl6 p12 p13 hu)
    let p15 := fun hu => cl191 p14 hu
    cl82 p8 p11 p15
  have cl579 : col 15 = 1 → col 37 ≠ 1 → col 29 ≠ 2 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl65 a0 hu
    let p1 := fun hu => cl566 hu p0 a1 a3
    let p2 := fun hu => cl328 a0 hu
    cl118 p1 p2 a2
  have cl580 : col 15 = 2 → col 1 ≠ 1 → col 38 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl188 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu a1 p0)
    let p2 := fun hu => cl192 p1 hu
    let p3 := fun hu => cl332 a0 hu
    let p4 := of_not_ne (fun hu => cl154 a2 hu p3)
    let p5 := fun hu => cl421 p4 hu
    let p6 := fun hu => cl525 hu
    cl170 p2 p5 p6
  have cl581 : col 8 = 0 → col 9 = 1 → col 23 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl279 hu a2
    let p1 := fun hu => cl258 a0 hu
    let p2 := fun hu => cl357 hu a2
    let p3 := fun hu => cl372 a2 hu
    let p4 := fun hu => cl529 hu p2 p3 a1
    let p5 := of_not_ne (fun hu => cl573 hu a0 a1 a2 a3)
    let p6 := fun hu => cl212 p5 hu
    let p7 := fun hu => cl209 p5 hu
    let p8 := fun hu => cl255 a0 hu
    let p9 := fun hu => cl564 hu a3
    let p10 := fun hu => cl575 hu p6 p7 p1 p8 p4 p0 p9
    let p11 := fun hu => cl277 a1 hu
    let p12 := fun hu => cl215 p5 hu
    let p13 := of_not_ne (fun hu => cl162 hu p11 p12)
    let p14 := fun hu => cl17 hu p5
    let p15 := fun hu => cl578 hu p10 p13 p7 p14 a0 a2
    let p16 := fun hu => cl577 hu p10 p13 p14 a0 p4 a2
    let p17 := of_not_ne (fun hu => cl10 p15 hu p16)
    let p18 := fun hu => cl199 p17 hu
    let p19 := of_not_ne (fun hu => cl110 p4 p18 hu)
    let p20 := of_not_ne (fun hu => cl574 p19 hu p15 p6)
    let p21 := fun hu => cl325 p20 hu
    let p22 := of_not_ne (fun hu => cl158 p1 p21 hu)
    let p23 := fun hu => cl290 hu p22
    let p24 := of_not_ne (fun hu => cl42 p0 hu p23)
    let p25 := fun hu => cl286 p24 hu
    let p26 := fun hu => cl579 hu p25 p10 p3
    let p27 := fun hu => cl184 hu p17
    let p28 := fun hu => cl580 hu p27 p3
    let p29 := of_not_ne (fun hu => cl62 hu p26 p28)
    let p30 := fun hu => cl186 hu p29
    let p31 := of_not_ne (fun hu => cl6 p30 p27 hu)
    let p32 := fun hu => cl196 p17 hu
    let p33 := of_not_ne (fun hu => cl86 hu p32 p7)
    let p34 := fun hu => cl351 hu p33
    let p35 := fun hu => cl566 hu p28 p25 p3
    let p36 := of_not_ne (fun hu => cl118 p35 hu p10)
    let p37 := fun hu => cl355 hu p36
    let p38 := of_not_ne (fun hu => cl82 p34 p37 hu)
    cl191 p31 p38
  have cl582 : col 29 = 1 → col 20 ≠ 2 → col 21 ≠ 1 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl355 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu p0 a1)
    let p2 := fun hu => cl351 p1 hu
    let p3 := fun hu => cl241 hu a0
    let p4 := of_not_ne (fun hu => cl26 a3 p3 hu)
    let p5 := fun hu => cl239 p4 hu
    cl86 p2 a2 p5
  have cl583 : col 28 = 2 → col 7 ≠ 2 → col 8 ≠ 0 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl293 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a3 p0)
    let p2 := fun hu => cl246 hu p1
    let p3 := fun hu => cl254 hu a0
    let p4 := of_not_ne (fun hu => cl34 a2 hu p3)
    let p5 := fun hu => cl244 hu p4
    cl30 p2 p5 a1
  have cl584 : col 28 ≠ 2 → col 27 = 2 → col 2 ≠ 0 → col 8 ≠ 0 → col 40 ≠ 1 → col 32 ≠ 1 → col 23 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl369 a6 hu
    let p1 := fun hu => cl317 hu a1
    let p2 := of_not_ne (fun hu => cl530 a1 hu a5 a0)
    let p3 := of_not_ne (fun hu => cl539 p2 hu a0 a3)
    let p4 := fun hu => cl289 hu p3
    let p5 := fun hu => cl159 hu p3
    let p6 := of_not_ne (fun hu => cl559 a6 p0 p1 p4 p5 a4 hu)
    let p7 := fun hu => cl59 p2 hu
    let p8 := of_not_ne (fun hu => cl574 a1 p7 a2 hu)
    cl212 p6 p8
  have cl585 : col 2 = 1 → col 1 ≠ 1 → col 15 ≠ 2 → col 29 ≠ 0 → col 37 ≠ 1 → col 8 ≠ 0 → col 27 ≠ 0 → col 40 ≠ 1 → col 32 ≠ 1 → col 11 ≠ 1 → col 23 = 0 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl199 a0 hu
    let p1 := of_not_ne (fun hu => cl110 a6 p0 hu)
    let p2 := fun hu => cl11 hu a0
    let p3 := of_not_ne (fun hu => cl584 hu p1 p2 a5 a7 a8 a10)
    let p4 := of_not_ne (fun hu => cl583 p3 hu a5 a9)
    let p5 := fun hu => cl251 p4 hu
    let p6 := fun hu => cl372 a10 hu
    let p7 := fun hu => cl579 hu a4 p5 p6
    let p8 := of_not_ne (fun hu => cl62 hu p7 a2)
    let p9 := fun hu => cl186 hu p8
    let p10 := of_not_ne (fun hu => cl6 p9 a1 hu)
    let p11 := of_not_ne (fun hu => cl118 a3 hu p5)
    let p12 := fun hu => cl196 a0 hu
    let p13 := of_not_ne (fun hu => cl582 p11 hu p12 a11)
    cl191 p10 p13
  have cl586 : col 28 = 2 → col 20 ≠ 2 → col 33 ≠ 0 → col 21 ≠ 0 → col 14 ≠ 2 → col 29 ≠ 0 → col 8 ≠ 0 → col 40 ≠ 1 → col 11 ≠ 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl583 a0 hu a6 a8)
    let p1 := fun hu => cl251 p0 hu
    let p2 := of_not_ne (fun hu => cl118 a5 hu p1)
    let p3 := fun hu => cl32 hu p0
    let p4 := of_not_ne (fun hu => cl567 p2 a3 hu p3 a8 a9)
    let p5 := fun hu => cl212 p4 hu
    let p6 := of_not_ne (fun hu => cl134 a2 hu p5)
    let p7 := fun hu => cl322 hu p6
    let p8 := of_not_ne (fun hu => cl58 hu p7 a4)
    let p9 := fun hu => cl324 p8 hu
    let p10 := fun hu => cl254 hu a0
    let p11 := of_not_ne (fun hu => cl34 a6 hu p10)
    let p12 := fun hu => cl259 p11 hu
    let p13 := fun hu => cl215 p4 hu
    let p14 := of_not_ne (fun hu => cl162 hu a7 p13)
    let p15 := fun hu => cl17 hu p4
    let p16 := of_not_ne (fun hu => cl488 p14 p15 a2 hu)
    let p17 := fun hu => cl365 p16 hu
    cl158 p9 p12 p17
  have cl587 : col 27 = 2 → col 2 ≠ 1 → col 1 ≠ 1 → col 29 ≠ 0 → col 8 ≠ 0 → col 9 = 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl200 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a1 p0)
    let p2 := fun hu => cl195 p1 hu
    let p3 := fun hu => cl564 hu a6
    let p4 := fun hu => cl183 hu p1
    let p5 := of_not_ne (fun hu => cl6 p4 a2 hu)
    let p6 := fun hu => cl191 p5 hu
    let p7 := fun hu => cl201 p1 hu
    let p8 := fun hu => cl317 hu a0
    let p9 := fun hu => cl277 a5 hu
    let p10 := fun hu => cl262 a5 hu
    let p11 := fun hu => cl586 hu p6 p7 p2 p8 a3 a4 p9 p10 a6
    let p12 := fun hu => cl450 hu a4 p11 p3 p10 a6
    let p13 := of_not_ne (fun hu => cl118 a3 p12 hu)
    let p14 := fun hu => cl242 hu p13
    let p15 := of_not_ne (fun hu => cl26 p3 hu p14)
    let p16 := fun hu => cl238 p15 hu
    let p17 := of_not_ne (fun hu => cl552 p13 p11 a4 a5 hu p2)
    let p18 := fun hu => cl209 p17 hu
    cl86 p2 p16 p18
  have cl588 : col 28 ≠ 2 → col 21 ≠ 0 → col 29 ≠ 0 → col 8 ≠ 0 → col 9 = 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl564 hu a5
    let p1 := fun hu => cl262 a4 hu
    let p2 := fun hu => cl450 hu a3 a0 p0 p1 a5
    let p3 := of_not_ne (fun hu => cl118 a2 p2 hu)
    let p4 := fun hu => cl242 hu p3
    let p5 := of_not_ne (fun hu => cl26 p0 hu p4)
    let p6 := fun hu => cl238 p5 hu
    let p7 := of_not_ne (fun hu => cl552 p3 a0 a3 a4 hu a1)
    let p8 := fun hu => cl209 p7 hu
    cl86 a1 p6 p8
  have cl589 : col 1 ≠ 1 → col 15 ≠ 2 → col 29 ≠ 0 → col 37 ≠ 1 → col 9 = 1 → col 23 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl581 hu a4 a5 a6
    let p1 := fun hu => cl357 hu a5
    let p2 := fun hu => cl372 a5 hu
    let p3 := fun hu => cl529 hu p1 p2 a4
    let p4 := fun hu => cl277 a4 hu
    let p5 := fun hu => cl274 a4 hu
    let p6 := fun hu => cl262 a4 hu
    let p7 := fun hu => cl564 hu a6
    let p8 := fun hu => cl585 hu a0 a1 a2 a3 p0 p3 p4 p5 p6 a5 p7
    let p9 := fun hu => cl587 hu p8 a0 a2 p0 a4 a6
    let p10 := of_not_ne (fun hu => cl110 p3 hu p9)
    let p11 := fun hu => cl397 p10 hu
    let p12 := fun hu => cl525 hu
    let p13 := of_not_ne (fun hu => cl170 hu p11 p12)
    let p14 := fun hu => cl192 hu p13
    let p15 := of_not_ne (fun hu => cl6 p14 a0 hu)
    let p16 := fun hu => cl185 p15 hu
    let p17 := of_not_ne (fun hu => cl10 hu p8 p16)
    let p18 := fun hu => cl195 p17 hu
    let p19 := of_not_ne (fun hu => cl588 hu p18 a2 p0 a4 a6)
    let p20 := fun hu => cl191 p15 hu
    let p21 := fun hu => cl201 p17 hu
    let p22 := fun hu => cl320 hu p19
    cl586 p19 p20 p21 p18 p22 a2 p0 p4 p6 a6
  have cl590 : col 2 = 0 → col 29 = 1 → col 39 ≠ 1 → col 29 ≠ 2 → col 7 ≠ 0 → col 14 ≠ 2 → col 1 ≠ 2 → col 9 = 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl201 a0 hu
    let p1 := fun hu => cl195 a0 hu
    let p2 := fun hu => cl262 a7 hu
    let p3 := of_not_ne (fun hu => cl567 a1 p1 hu a4 p2 a8)
    let p4 := fun hu => cl212 p3 hu
    let p5 := of_not_ne (fun hu => cl134 p0 hu p4)
    let p6 := fun hu => cl322 hu p5
    let p7 := of_not_ne (fun hu => cl58 hu p6 a5)
    let p8 := fun hu => cl324 p7 hu
    let p9 := fun hu => cl277 a7 hu
    let p10 := fun hu => cl215 p3 hu
    let p11 := of_not_ne (fun hu => cl162 hu p9 p10)
    let p12 := fun hu => cl17 hu p3
    let p13 := of_not_ne (fun hu => cl488 p11 p12 p0 hu)
    let p14 := fun hu => cl365 p13 hu
    cl158 p8 a2 p14
  have cl591 : col 28 = 2 → col 1 = 1 → col 29 ≠ 0 → col 8 ≠ 0 → col 27 ≠ 0 → col 9 = 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl277 a5 hu
    let p1 := fun hu => cl184 a1 hu
    let p2 := fun hu => cl320 hu a0
    let p3 := fun hu => cl9 a1 hu
    let p4 := fun hu => cl262 a5 hu
    let p5 := of_not_ne (fun hu => cl583 a0 hu a3 p4)
    let p6 := fun hu => cl251 p5 hu
    let p7 := of_not_ne (fun hu => cl118 a2 hu p6)
    let p8 := fun hu => cl254 hu a0
    let p9 := of_not_ne (fun hu => cl34 a3 hu p8)
    let p10 := fun hu => cl259 p9 hu
    let p11 := fun hu => cl32 hu p5
    let p12 := fun hu => cl590 hu p7 p10 p6 p11 p2 p3 a5 a6
    let p13 := of_not_ne (fun hu => cl571 p1 p2 p3 p6 p12 hu a4 a6)
    let p14 := fun hu => cl215 p13 hu
    let p15 := of_not_ne (fun hu => cl162 hu p0 p14)
    let p16 := fun hu => cl17 hu p13
    let p17 := fun hu => cl274 a5 hu
    let p18 := of_not_ne (fun hu => cl10 p12 p1 hu)
    let p19 := fun hu => cl200 p18 hu
    let p20 := of_not_ne (fun hu => cl468 a0 hu p17 p19)
    let p21 := fun hu => cl321 p20 hu
    let p22 := fun hu => cl324 p20 hu
    let p23 := of_not_ne (fun hu => cl158 p22 p10 hu)
    let p24 := fun hu => cl365 hu p23
    cl488 p15 p16 p21 p24
  have cl592 : col 1 = 1 → col 29 ≠ 0 → col 8 ≠ 0 → col 27 ≠ 0 → col 9 = 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl591 hu a0 a1 a2 a3 a4 a5
    let p1 := of_not_ne (fun hu => cl588 p0 hu a1 a2 a4 a5)
    let p2 := fun hu => cl351 hu p1
    let p3 := fun hu => cl190 a0 hu
    let p4 := fun hu => cl564 hu a5
    let p5 := fun hu => cl262 a4 hu
    let p6 := fun hu => cl450 hu a2 p0 p4 p5 a5
    let p7 := of_not_ne (fun hu => cl118 a1 p6 hu)
    let p8 := fun hu => cl356 hu p7
    cl82 p2 p3 p8
  have cl593 : col 29 ≠ 0 → col 37 ≠ 1 → col 9 = 1 → col 23 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl581 hu a2 a3 a4
    let p1 := fun hu => cl357 hu a3
    let p2 := fun hu => cl372 a3 hu
    let p3 := fun hu => cl529 hu p1 p2 a2
    let p4 := fun hu => cl592 hu a0 p0 p3 a2 a4
    let p5 := fun hu => cl580 hu p4 p2
    cl589 p4 p5 a0 a1 a2 a3 a4
  have cl594 : col 2 ≠ 0 → col 39 ≠ 1 → col 2 ≠ 1 → col 28 = 2 → col 1 ≠ 2 → col 29 ≠ 2 → col 27 ≠ 0 → col 40 ≠ 1 → col 32 ≠ 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl320 hu a3
    let p1 := of_not_ne (fun hu => cl571 a2 p0 a4 a5 a0 hu a6 a9)
    let p2 := fun hu => cl215 p1 hu
    let p3 := of_not_ne (fun hu => cl162 hu a7 p2)
    let p4 := fun hu => cl17 hu p1
    let p5 := of_not_ne (fun hu => cl10 a0 a2 hu)
    let p6 := fun hu => cl200 p5 hu
    let p7 := of_not_ne (fun hu => cl468 a3 hu a8 p6)
    let p8 := fun hu => cl321 p7 hu
    let p9 := fun hu => cl324 p7 hu
    let p10 := of_not_ne (fun hu => cl158 p9 a1 hu)
    let p11 := fun hu => cl365 hu p10
    cl488 p3 p4 p8 p11
  have cl595 : col 37 ≠ 1 → col 9 = 1 → col 23 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl279 hu a2
    let p1 := of_not_ne (fun hu => cl593 hu a0 a1 a2 a3)
    let p2 := fun hu => cl408 p1 hu
    let p3 := of_not_ne (fun hu => cl150 p2 a0 hu)
    let p4 := fun hu => cl287 hu p3
    let p5 := of_not_ne (fun hu => cl42 p0 hu p4)
    let p6 := fun hu => cl289 p5 hu
    let p7 := fun hu => cl372 a2 hu
    let p8 := of_not_ne (fun hu => cl566 p1 hu a0 p7)
    let p9 := of_not_ne (fun hu => cl580 p8 hu p7)
    let p10 := fun hu => cl184 p9 hu
    let p11 := fun hu => cl119 p1 hu
    let p12 := fun hu => cl581 hu a1 a2 a3
    let p13 := fun hu => cl262 a1 hu
    let p14 := of_not_ne (fun hu => cl451 p3 p11 p0 p12 hu p13)
    let p15 := fun hu => cl9 p9 hu
    let p16 := fun hu => cl120 p1 hu
    let p17 := fun hu => cl357 hu a2
    let p18 := fun hu => cl529 hu p17 p7 a1
    let p19 := fun hu => cl277 a1 hu
    let p20 := fun hu => cl274 a1 hu
    let p21 := of_not_ne (fun hu => cl594 hu p6 p10 p14 p15 p16 p18 p19 p20 a3)
    let p22 := fun hu => cl201 p21 hu
    let p23 := fun hu => cl564 hu a3
    let p24 := of_not_ne (fun hu => cl440 p23 p22 p10 p16 hu a3 p15)
    let p25 := fun hu => cl212 p24 hu
    let p26 := of_not_ne (fun hu => cl134 p22 hu p25)
    let p27 := fun hu => cl322 hu p26
    let p28 := fun hu => cl320 hu p14
    let p29 := of_not_ne (fun hu => cl58 hu p27 p28)
    let p30 := fun hu => cl324 p29 hu
    let p31 := fun hu => cl215 p24 hu
    let p32 := of_not_ne (fun hu => cl162 hu p19 p31)
    let p33 := fun hu => cl17 hu p24
    let p34 := of_not_ne (fun hu => cl488 p32 p33 p22 hu)
    let p35 := fun hu => cl365 p34 hu
    cl158 p30 p6 p35
  have cl596 : col 2 = 0 → col 28 ≠ 2 → col 1 ≠ 1 → col 20 ≠ 0 → col 10 ≠ 1 → col 9 = 1 → col 23 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl369 a6 hu
    let p1 := fun hu => cl372 a6 hu
    let p2 := fun hu => cl195 a0 hu
    let p3 := fun hu => cl183 hu a0
    let p4 := of_not_ne (fun hu => cl6 p3 a2 hu)
    let p5 := fun hu => cl191 p4 hu
    let p6 := of_not_ne (fun hu => cl82 a3 hu p5)
    let p7 := fun hu => cl352 p6 hu
    let p8 := of_not_ne (fun hu => cl86 p2 p7 hu)
    let p9 := fun hu => cl209 hu p8
    let p10 := fun hu => cl531 hu p1 a5 a1 p9 p2
    let p11 := fun hu => cl277 a5 hu
    let p12 := of_not_ne (fun hu => cl559 a6 p0 hu a4 p10 p11 p9)
    let p13 := fun hu => cl198 a0 hu
    let p14 := fun hu => cl96 a6 hu
    cl565 p12 p2 p9 p10 p13 p11 p14
  have cl597 : col 29 = 0 → col 37 = 1 → col 8 ≠ 0 → col 9 = 1 → col 23 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl357 hu a4
    let p1 := fun hu => cl372 a4 hu
    let p2 := fun hu => cl529 hu p0 p1 a3
    let p3 := fun hu => cl279 hu a4
    let p4 := fun hu => cl286 hu a1
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl151 hu a1
    let p7 := fun hu => cl120 a0 hu
    let p8 := of_not_ne (fun hu => cl510 p5 p6 hu a2 p7)
    let p9 := fun hu => cl33 p8 hu
    let p10 := fun hu => cl262 a3 hu
    let p11 := fun hu => cl583 hu p9 a2 p10
    let p12 := of_not_ne (fun hu => cl576 a1 hu p7 a4)
    let p13 := fun hu => cl187 hu p12
    let p14 := fun hu => cl354 hu a0
    let p15 := fun hu => cl596 hu p11 p13 p14 p4 a3 a4
    let p16 := fun hu => cl277 a3 hu
    let p17 := fun hu => cl274 a3 hu
    let p18 := fun hu => cl584 p11 hu p15 a2 p16 p17 a4
    let p19 := of_not_ne (fun hu => cl110 p2 hu p18)
    let p20 := fun hu => cl397 p19 hu
    let p21 := fun hu => cl119 a0 hu
    let p22 := fun hu => cl524 p21 hu
    let p23 := of_not_ne (fun hu => cl170 hu p20 p22)
    let p24 := fun hu => cl192 hu p23
    let p25 := fun hu => cl199 hu p19
    let p26 := of_not_ne (fun hu => cl10 p15 p25 hu)
    let p27 := fun hu => cl185 hu p26
    cl6 p24 p13 p27
  have cl598 : col 9 = 1 → col 23 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl357 hu a1
    let p1 := fun hu => cl372 a1 hu
    let p2 := fun hu => cl529 hu p0 p1 a0
    let p3 := of_not_ne (fun hu => cl595 hu a0 a1 a2)
    let p4 := fun hu => cl581 hu a0 a1 a2
    let p5 := fun hu => cl597 hu p3 p4 a0 a1
    let p6 := fun hu => cl409 hu p3
    let p7 := of_not_ne (fun hu => cl118 p5 p6 hu)
    let p8 := fun hu => cl251 hu p7
    let p9 := fun hu => cl262 a0 hu
    let p10 := fun hu => cl583 hu p8 p4 p9
    let p11 := of_not_ne (fun hu => cl588 p10 hu p5 p4 a0 a2)
    let p12 := fun hu => cl195 hu p11
    let p13 := fun hu => cl277 a0 hu
    let p14 := fun hu => cl274 a0 hu
    let p15 := fun hu => cl584 p10 hu p12 p4 p13 p14 a1
    let p16 := of_not_ne (fun hu => cl110 p2 hu p15)
    let p17 := fun hu => cl397 p16 hu
    let p18 := fun hu => cl525 hu
    let p19 := of_not_ne (fun hu => cl170 hu p17 p18)
    let p20 := fun hu => cl192 hu p19
    let p21 := fun hu => cl592 hu p5 p4 p2 a0 a2
    let p22 := fun hu => cl199 hu p16
    let p23 := of_not_ne (fun hu => cl10 p12 p22 hu)
    let p24 := fun hu => cl185 hu p23
    cl6 p20 p21 p24
  have cl599 : col 27 = 1 → col 2 ≠ 0 → col 1 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl397 a0 hu
    let p1 := fun hu => cl525 hu
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl192 hu p2
    let p4 := fun hu => cl199 hu a0
    let p5 := of_not_ne (fun hu => cl10 a1 p4 hu)
    let p6 := fun hu => cl185 hu p5
    cl6 p3 a2 p6
  have cl600 : col 2 ≠ 0 → col 32 ≠ 1 → col 14 ≠ 1 → col 28 ≠ 2 → col 27 ≠ 0 → col 8 ≠ 0 → col 1 ≠ 1 → col 3 ≠ 0 → col 23 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl599 hu a0 a6
    let p1 := of_not_ne (fun hu => cl110 a4 p0 hu)
    let p2 := of_not_ne (fun hu => cl584 a3 p1 a0 a5 hu a1 a8)
    let p3 := fun hu => cl214 hu p2
    let p4 := of_not_ne (fun hu => cl574 p1 a2 a0 hu)
    let p5 := fun hu => cl212 hu p4
    cl14 a7 p3 p5
  have cl601 : col 28 ≠ 2 → col 11 ≠ 1 → col 27 ≠ 0 → col 8 ≠ 0 → col 1 ≠ 1 → col 29 ≠ 0 → col 23 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl369 a6 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl598 hu a6 a7
    let p3 := of_not_ne (fun hu => cl38 p1 p2 hu)
    let p4 := fun hu => cl263 p3 hu
    let p5 := of_not_ne (fun hu => cl46 hu a1 p4)
    let p6 := fun hu => cl291 p5 hu
    let p7 := of_not_ne (fun hu => cl114 p6 hu a0)
    let p8 := fun hu => cl400 p7 hu
    let p9 := fun hu => cl319 hu p7
    let p10 := fun hu => cl427 hu
    let p11 := of_not_ne (fun hu => cl549 p3 hu)
    let p12 := fun hu => cl229 hu p11
    let p13 := of_not_ne (fun hu => cl22 p10 p12 hu)
    let p14 := fun hu => cl227 p13 hu
    let p15 := of_not_ne (fun hu => cl78 hu a7 p14)
    let p16 := fun hu => cl204 hu p15
    let p17 := of_not_ne (fun hu => cl600 hu p8 p9 a0 a2 a3 a4 p16 a6)
    let p18 := fun hu => cl195 p17 hu
    let p19 := fun hu => cl564 hu a7
    let p20 := fun hu => cl450 hu a3 a0 p19 a1 a7
    let p21 := of_not_ne (fun hu => cl118 a5 p20 hu)
    let p22 := fun hu => cl242 hu p21
    let p23 := of_not_ne (fun hu => cl26 p19 hu p22)
    let p24 := fun hu => cl238 p23 hu
    let p25 := of_not_ne (fun hu => cl86 p18 p24 hu)
    let p26 := fun hu => cl11 p17 hu
    let p27 := of_not_ne (fun hu => cl506 p25 p26 p16 hu)
    let p28 := fun hu => cl323 hu p27
    let p29 := fun hu => cl201 p17 hu
    let p30 := fun hu => cl362 hu p27
    let p31 := fun hu => cl454 hu p29 p9 p30
    let p32 := fun hu => cl209 hu p25
    let p33 := of_not_ne (fun hu => cl14 p16 hu p32)
    let p34 := fun hu => cl214 p33 hu
    let p35 := of_not_ne (fun hu => cl559 a6 p0 p28 hu p31 p34 p32)
    let p36 := fun hu => cl246 hu p5
    let p37 := fun hu => cl472 hu p36 a0 a1
    let p38 := of_not_ne (fun hu => cl34 a3 p37 hu)
    let p39 := fun hu => cl260 p38 hu
    let p40 := of_not_ne (fun hu => cl158 p31 hu p39)
    cl289 p35 p40
  have cl602 : col 11 ≠ 1 → col 27 ≠ 0 → col 8 ≠ 0 → col 1 ≠ 1 → col 29 ≠ 0 → col 23 = 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl601 hu a0 a1 a2 a3 a4 a5 a6)
    let p1 := of_not_ne (fun hu => cl583 p0 hu a2 a0)
    let p2 := fun hu => cl251 p1 hu
    let p3 := of_not_ne (fun hu => cl118 a4 hu p2)
    let p4 := fun hu => cl328 hu p3
    let p5 := fun hu => cl372 a5 hu
    let p6 := fun hu => cl580 hu a3 p5
    let p7 := of_not_ne (fun hu => cl62 hu p4 p6)
    let p8 := fun hu => cl186 hu p7
    let p9 := of_not_ne (fun hu => cl6 p8 a3 hu)
    let p10 := fun hu => cl191 p9 hu
    let p11 := fun hu => cl564 hu a6
    let p12 := of_not_ne (fun hu => cl582 p3 p10 hu p11)
    let p13 := fun hu => cl196 hu p12
    let p14 := fun hu => cl185 p9 hu
    let p15 := of_not_ne (fun hu => cl10 hu p13 p14)
    let p16 := fun hu => cl201 p15 hu
    let p17 := fun hu => cl87 hu p12
    let p18 := fun hu => cl32 hu p1
    let p19 := of_not_ne (fun hu => cl567 p3 p17 hu p18 a0 a6)
    let p20 := fun hu => cl212 p19 hu
    let p21 := of_not_ne (fun hu => cl134 p16 hu p20)
    let p22 := fun hu => cl322 hu p21
    let p23 := fun hu => cl320 hu p0
    let p24 := of_not_ne (fun hu => cl58 hu p22 p23)
    let p25 := fun hu => cl324 p24 hu
    let p26 := fun hu => cl254 hu p0
    let p27 := of_not_ne (fun hu => cl34 a2 hu p26)
    let p28 := fun hu => cl259 p27 hu
    let p29 := fun hu => cl357 hu a5
    let p30 := fun hu => cl361 hu p21
    let p31 := of_not_ne (fun hu => cl90 p29 p30 hu)
    let p32 := fun hu => cl365 p31 hu
    cl158 p25 p28 p32
  have cl603 : col 33 = 1 → col 22 ≠ 0 → col 39 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl322 hu a0
    let p1 := of_not_ne (fun hu => cl58 hu p0 a3)
    let p2 := fun hu => cl324 p1 hu
    let p3 := fun hu => cl361 hu a0
    let p4 := of_not_ne (fun hu => cl90 a1 p3 hu)
    let p5 := fun hu => cl365 p4 hu
    cl158 p2 a2 p5
  have cl604 : col 11 = 1 → col 29 ≠ 0 → col 40 ≠ 1 → col 22 ≠ 2 → col 20 ≠ 2 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl262 hu a0
    let p2 := of_not_ne (fun hu => cl38 p0 p1 hu)
    let p3 := fun hu => cl278 p2 hu
    let p4 := of_not_ne (fun hu => cl162 hu a2 p3)
    let p5 := of_not_ne (fun hu => cl488 p4 hu a5 a3)
    let p6 := fun hu => cl205 p5 hu
    let p7 := fun hu => cl427 hu
    let p8 := of_not_ne (fun hu => cl549 p2 hu)
    let p9 := fun hu => cl229 hu p8
    let p10 := of_not_ne (fun hu => cl22 p7 p9 hu)
    let p11 := fun hu => cl227 p10 hu
    let p12 := of_not_ne (fun hu => cl78 hu p6 p11)
    let p13 := fun hu => cl348 p12 hu
    let p14 := fun hu => cl295 a0 hu
    let p15 := fun hu => cl208 p5 hu
    let p16 := fun hu => cl564 hu p6
    let p17 := fun hu => cl582 hu a4 p15 p16
    let p18 := of_not_ne (fun hu => cl118 a1 p17 hu)
    let p19 := fun hu => cl407 p18 hu
    cl142 p13 p14 p19
  have cl605 : col 19 = 1 → col 40 ≠ 1 → col 22 ≠ 2 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl427 hu
    let p2 := fun hu => cl226 hu a0
    let p3 := of_not_ne (fun hu => cl22 p1 p2 hu)
    let p4 := fun hu => cl233 p3 hu
    let p5 := of_not_ne (fun hu => cl166 hu p0 p4)
    let p6 := fun hu => cl375 hu p5
    let p7 := fun hu => cl483 hu
    let p8 := fun hu => cl205 hu a0
    let p9 := fun hu => cl488 hu p8 a3 a2
    let p10 := of_not_ne (fun hu => cl162 p9 a1 hu)
    let p11 := fun hu => cl278 hu p10
    let p12 := of_not_ne (fun hu => cl38 p7 hu p11)
    let p13 := fun hu => cl271 p12 hu
    let p14 := of_not_ne (fun hu => cl98 p6 p13 hu)
    let p15 := fun hu => cl305 hu p14
    let p16 := fun hu => cl481 hu p15
    let p17 := fun hu => cl230 p3 hu
    let p18 := fun hu => cl487 hu p17
    let p19 := of_not_ne (fun hu => cl54 hu p16 p18)
    let p20 := fun hu => cl430 hu
    let p21 := fun hu => cl335 hu p14
    let p22 := of_not_ne (fun hu => cl66 hu p20 p21)
    cl306 p19 p22
  have cl606 : col 29 ≠ 0 → col 22 ≠ 2 → col 23 = 0 → col 8 ≠ 0 → col 2 = 0 → col 27 ≠ 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl357 hu a2
    let p1 := of_not_ne (fun hu => cl90 p0 hu a1)
    let p2 := fun hu => cl367 p1 hu
    let p3 := fun hu => cl183 hu a4
    let p4 := of_not_ne (fun hu => cl6 p3 a6 hu)
    let p5 := fun hu => cl191 p4 hu
    let p6 := fun hu => cl201 a4 hu
    let p7 := fun hu => cl604 hu a0 p2 a1 p5 p6
    let p8 := fun hu => cl605 hu p2 a1 p6
    cl602 p7 a5 a3 a6 a0 a2 p8
  have cl607 : col 23 = 0 → col 28 = 2 → col 8 ≠ 0 → col 2 = 0 → col 27 ≠ 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl279 hu a0
    let p1 := fun hu => cl201 a3 hu
    let p2 := fun hu => cl357 hu a0
    let p3 := fun hu => cl254 hu a1
    let p4 := of_not_ne (fun hu => cl34 a2 hu p3)
    let p5 := fun hu => cl259 p4 hu
    let p6 := fun hu => cl320 hu a1
    let p7 := fun hu => cl603 hu p2 p5 p6
    let p8 := of_not_ne (fun hu => cl134 p1 p7 hu)
    let p9 := fun hu => cl362 hu p8
    let p10 := of_not_ne (fun hu => cl606 hu p9 a0 a2 a3 a4 a5)
    let p11 := fun hu => cl408 p10 hu
    let p12 := fun hu => cl244 hu p4
    let p13 := fun hu => cl120 p10 hu
    let p14 := fun hu => cl510 hu p11 p12 a2 p13
    let p15 := of_not_ne (fun hu => cl42 p0 hu p14)
    let p16 := fun hu => cl372 a0 hu
    let p17 := fun hu => cl580 hu a5 p16
    let p18 := of_not_ne (fun hu => cl566 p10 p17 hu p16)
    cl286 p15 p18
  have cl608 : col 40 ≠ 1 → col 28 = 2 → col 39 ≠ 0 → col 40 ≠ 0 → col 37 = 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl483 hu
    let p1 := of_not_ne (fun hu => cl162 a3 a0 hu)
    let p2 := fun hu => cl278 hu p1
    let p3 := of_not_ne (fun hu => cl38 p0 hu p2)
    let p4 := fun hu => cl286 hu a4
    let p5 := fun hu => cl153 a4 hu
    let p6 := of_not_ne (fun hu => cl560 a1 p4 p5 a2 a0 hu a5)
    cl274 p3 p6
  have cl609 : col 40 = 1 → col 19 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl277 hu a0
    let p3 := of_not_ne (fun hu => cl38 p1 p2 hu)
    let p4 := of_not_ne (fun hu => cl549 p3 hu)
    let p5 := fun hu => cl229 hu p4
    let p6 := fun hu => cl214 hu a0
    let p7 := of_not_ne (fun hu => cl14 hu p6 a2)
    let p8 := fun hu => cl204 p7 hu
    let p9 := of_not_ne (fun hu => cl78 p8 a1 hu)
    let p10 := fun hu => cl227 hu p9
    cl22 p0 p5 p10
  have cl610 : col 1 = 2 → col 23 ≠ 0 → col 29 = 0 → col 2 = 0 → col 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl327 hu a2
    let p1 := fun hu => cl188 a0 hu
    let p2 := of_not_ne (fun hu => cl62 p0 hu p1)
    let p3 := fun hu => cl331 p2 hu
    let p4 := fun hu => cl557 hu a1 p3
    let p5 := fun hu => cl362 hu a4
    let p6 := fun hu => cl240 hu a2
    let p7 := fun hu => cl195 a3 hu
    let p8 := fun hu => cl354 hu a2
    let p9 := fun hu => cl191 a0 hu
    let p10 := of_not_ne (fun hu => cl82 p8 hu p9)
    let p11 := fun hu => cl352 p10 hu
    let p12 := of_not_ne (fun hu => cl86 p7 p11 hu)
    let p13 := fun hu => cl239 hu p12
    let p14 := of_not_ne (fun hu => cl26 p6 hu p13)
    let p15 := fun hu => cl235 p14 hu
    let p16 := fun hu => cl212 hu a4
    let p17 := fun hu => cl609 hu p15 p16
    let p18 := fun hu => cl556 hu p5 a1 p17
    let p19 := of_not_ne (fun hu => cl106 hu p4 p18)
    let p20 := fun hu => cl384 p19 hu
    let p21 := fun hu => cl483 hu
    let p22 := fun hu => cl387 p19 hu
    let p23 := of_not_ne (fun hu => cl162 p22 p17 hu)
    let p24 := fun hu => cl278 hu p23
    let p25 := of_not_ne (fun hu => cl38 p21 hu p24)
    let p26 := fun hu => cl274 p25 hu
    let p27 := fun hu => cl198 a3 hu
    let p28 := fun hu => cl390 p19 hu
    let p29 := fun hu => cl194 a0 hu
    let p30 := of_not_ne (fun hu => cl170 p28 hu p29)
    let p31 := fun hu => cl397 hu p30
    let p32 := of_not_ne (fun hu => cl110 p27 p31 hu)
    let p33 := fun hu => cl395 p32 hu
    cl130 p20 p26 p33
  have cl611 : col 23 ≠ 0 → col 29 = 0 → col 2 = 0 → col 33 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl183 hu a2
    let p1 := fun hu => cl610 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => cl6 p0 hu p1)
    let p3 := fun hu => cl193 p2 hu
    let p4 := fun hu => cl362 hu a3
    let p5 := fun hu => cl505 p4 hu
    let p6 := of_not_ne (fun hu => cl170 hu p3 p5)
    let p7 := fun hu => cl420 hu p6
    let p8 := fun hu => cl327 hu a1
    let p9 := fun hu => cl187 p2 hu
    let p10 := of_not_ne (fun hu => cl62 p8 p9 hu)
    let p11 := fun hu => cl332 p10 hu
    let p12 := of_not_ne (fun hu => cl154 p7 hu p11)
    let p13 := fun hu => cl373 hu p12
    let p14 := fun hu => cl390 hu p6
    let p15 := fun hu => cl240 hu a1
    let p16 := fun hu => cl136 hu a3
    let p17 := fun hu => cl11 a2 hu
    let p18 := fun hu => cl120 a1 hu
    let p19 := fun hu => cl212 hu a3
    let p20 := of_not_ne (fun hu => cl440 p15 p16 p17 p18 p19 hu p1)
    let p21 := of_not_ne (fun hu => cl605 p20 hu p4 p16)
    let p22 := fun hu => cl388 hu p21
    let p23 := of_not_ne (fun hu => cl106 p14 p22 hu)
    let p24 := fun hu => cl371 hu p23
    cl94 a0 p13 p24
  have cl612 : col 29 = 0 → col 2 = 0 → col 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl611 hu a0 a1 a2)
    let p1 := fun hu => cl279 hu p0
    let p2 := fun hu => cl240 hu a0
    let p3 := fun hu => cl136 hu a2
    let p4 := fun hu => cl11 a1 hu
    let p5 := fun hu => cl120 a0 hu
    let p6 := fun hu => cl212 hu a2
    let p7 := fun hu => cl357 hu p0
    let p8 := fun hu => cl362 hu a2
    let p9 := of_not_ne (fun hu => cl90 p7 hu p8)
    let p10 := fun hu => cl367 p9 hu
    let p11 := fun hu => cl605 hu p10 p8 p3
    let p12 := of_not_ne (fun hu => cl440 p2 p3 p4 p5 p6 p11 hu)
    let p13 := fun hu => cl188 p12 hu
    let p14 := fun hu => cl372 p0 hu
    let p15 := of_not_ne (fun hu => cl566 a0 p13 hu p14)
    let p16 := fun hu => cl286 hu p15
    let p17 := of_not_ne (fun hu => cl42 p1 p16 hu)
    let p18 := fun hu => cl408 a0 hu
    let p19 := fun hu => cl369 p0 hu
    let p20 := fun hu => cl323 hu a2
    let p21 := of_not_ne (fun hu => cl559 p0 p19 p20 p16 hu p10 p6)
    let p22 := fun hu => cl258 hu p21
    let p23 := of_not_ne (fun hu => cl510 p17 p18 hu p22 p5)
    let p24 := fun hu => cl247 p23 hu
    let p25 := fun hu => cl483 hu
    let p26 := fun hu => cl598 hu p0 p11
    let p27 := of_not_ne (fun hu => cl38 p25 p26 hu)
    let p28 := fun hu => cl263 p27 hu
    let p29 := of_not_ne (fun hu => cl46 hu p24 p28)
    let p30 := of_not_ne (fun hu => cl454 p21 p3 hu p8)
    let p31 := fun hu => cl319 p30 hu
    let p32 := fun hu => cl198 a1 hu
    let p33 := fun hu => cl9 hu p12
    let p34 := fun hu => cl607 p0 hu p22 a1 p32 p33
    let p35 := of_not_ne (fun hu => cl114 hu p31 p34)
    cl291 p29 p35
  have cl613 : col 8 = 0 → col 31 ≠ 2 → col 23 = 0 → col 40 ≠ 1 → col 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl369 a2 hu
    let p1 := fun hu => cl323 hu a4
    let p2 := fun hu => cl258 a0 hu
    let p3 := fun hu => cl212 hu a4
    let p4 := of_not_ne (fun hu => cl559 a2 p0 p1 hu p2 a3 p3)
    let p5 := fun hu => cl255 a0 hu
    let p6 := of_not_ne (fun hu => cl126 p5 hu a1)
    cl283 p4 p6
  have cl614 : col 23 = 0 → col 40 ≠ 1 → col 2 = 0 → col 33 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl357 hu a0
    let p1 := fun hu => cl362 hu a3
    let p2 := of_not_ne (fun hu => cl90 p0 hu p1)
    let p3 := fun hu => cl364 p2 hu
    let p4 := fun hu => cl612 hu a2 a3
    let p5 := fun hu => cl195 a2 hu
    let p6 := fun hu => cl483 hu
    let p7 := fun hu => cl136 hu a3
    let p8 := fun hu => cl605 hu a1 p1 p7
    let p9 := fun hu => cl598 hu a0 p8
    let p10 := of_not_ne (fun hu => cl38 p6 p9 hu)
    let p11 := fun hu => cl278 p10 hu
    let p12 := of_not_ne (fun hu => cl162 hu a1 p11)
    let p13 := of_not_ne (fun hu => cl488 p12 hu p7 p1)
    let p14 := fun hu => cl208 p13 hu
    let p15 := of_not_ne (fun hu => cl86 p5 p14 hu)
    let p16 := fun hu => cl353 hu p15
    let p17 := fun hu => cl564 hu p8
    let p18 := fun hu => cl582 hu p16 p14 p17
    let p19 := of_not_ne (fun hu => cl118 p4 p18 hu)
    let p20 := fun hu => cl251 hu p19
    let p21 := fun hu => cl404 p19 hu
    let p22 := fun hu => cl613 hu p21 a0 a1 a3
    let p23 := fun hu => cl604 hu p4 a1 p1 p16 p7
    let p24 := fun hu => cl583 hu p20 p22 p23
    let p25 := fun hu => cl539 hu p3 p24 p22
    let p26 := fun hu => cl263 p10 hu
    let p27 := of_not_ne (fun hu => cl46 hu p23 p26)
    let p28 := fun hu => cl291 p27 hu
    let p29 := of_not_ne (fun hu => cl114 p28 hu p24)
    let p30 := fun hu => cl319 hu p29
    let p31 := fun hu => cl323 hu a3
    cl58 p25 p30 p31
  have cl615 : col 8 ≠ 0 → col 20 ≠ 2 → col 40 ≠ 1 → col 2 = 0 → col 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl136 hu a4
    let p2 := fun hu => cl195 a3 hu
    let p3 := fun hu => cl323 hu a4
    let p4 := fun hu => cl612 hu a3 a4
    let p5 := fun hu => cl362 hu a4
    let p6 := fun hu => cl604 hu p4 a2 p5 a1 p1
    let p7 := fun hu => cl605 hu a2 p5 p1
    let p8 := fun hu => cl586 hu a1 p1 p2 p3 p4 a0 a2 p6 p7
    let p9 := fun hu => cl588 p8 p2 p4 a0 hu p7
    let p10 := of_not_ne (fun hu => cl38 p0 p9 hu)
    let p11 := fun hu => cl278 p10 hu
    let p12 := of_not_ne (fun hu => cl162 hu a2 p11)
    let p13 := fun hu => cl212 hu a4
    let p14 := of_not_ne (fun hu => cl547 p12 p1 hu p13)
    let p15 := fun hu => cl364 p14 hu
    let p16 := fun hu => cl539 hu p15 p8 a0
    let p17 := fun hu => cl263 p10 hu
    let p18 := of_not_ne (fun hu => cl46 hu p6 p17)
    let p19 := fun hu => cl291 p18 hu
    let p20 := of_not_ne (fun hu => cl114 p19 hu p8)
    let p21 := fun hu => cl319 hu p20
    cl58 p16 p21 p3
  have cl616 : col 29 = 2 → col 40 ≠ 1 → col 2 = 0 → col 33 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl614 hu a1 a2 a3
    let p2 := fun hu => cl410 a0 hu
    let p3 := fun hu => cl356 hu a0
    let p4 := of_not_ne (fun hu => cl615 hu p3 a1 a2 a3)
    let p5 := fun hu => cl255 p4 hu
    let p6 := fun hu => cl404 a0 hu
    let p7 := of_not_ne (fun hu => cl126 p5 hu p6)
    let p8 := fun hu => cl283 hu p7
    let p9 := fun hu => cl447 hu p2 p8 p1
    let p10 := fun hu => cl323 hu a3
    let p11 := fun hu => cl258 p4 hu
    let p12 := fun hu => cl212 hu a3
    let p13 := of_not_ne (fun hu => cl558 p1 p9 hu p10 p11 a1 p12)
    let p14 := fun hu => cl252 p4 hu
    let p15 := fun hu => cl195 a2 hu
    let p16 := of_not_ne (fun hu => cl562 p13 p3 p11 p14 a1 hu p15)
    let p17 := fun hu => cl274 hu p16
    let p18 := of_not_ne (fun hu => cl38 p0 p17 hu)
    let p19 := fun hu => cl387 p13 hu
    let p20 := of_not_ne (fun hu => cl162 p19 a1 hu)
    cl278 p18 p20
  have cl617 : col 40 ≠ 1 → col 2 = 0 → col 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl362 hu a2
    let p1 := fun hu => cl136 hu a2
    let p2 := fun hu => cl605 hu a0 p0 p1
    let p3 := fun hu => cl564 hu p2
    let p4 := fun hu => cl612 hu a1 a2
    let p5 := fun hu => cl616 hu a0 a1 a2
    let p6 := of_not_ne (fun hu => cl118 p4 hu p5)
    let p7 := fun hu => cl241 hu p6
    let p8 := of_not_ne (fun hu => cl26 p3 p7 hu)
    let p9 := fun hu => cl236 p8 hu
    let p10 := of_not_ne (fun hu => cl78 hu p2 p9)
    let p11 := fun hu => cl204 hu p10
    let p12 := fun hu => cl195 a1 hu
    let p13 := fun hu => cl239 p8 hu
    let p14 := of_not_ne (fun hu => cl86 p12 hu p13)
    let p15 := fun hu => cl208 hu p14
    let p16 := fun hu => cl212 hu a2
    cl14 p11 p15 p16
  have cl618 : col 38 ≠ 1 → col 38 ≠ 0 → col 10 ≠ 2 → col 37 ≠ 1 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl154 a1 a0 hu)
    let p1 := fun hu => cl419 hu p0
    let p2 := fun hu => cl550 hu a4 a0 p1
    let p3 := of_not_ne (fun hu => cl42 hu p2 a2)
    let p4 := of_not_ne (fun hu => cl150 hu a3 p1)
    cl285 p3 p4
  have cl619 : col 38 = 1 → col 23 ≠ 0 → col 26 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl421 a0 hu
    let p1 := fun hu => cl525 hu
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl390 hu p2
    let p4 := fun hu => cl373 hu a0
    let p5 := of_not_ne (fun hu => cl94 a1 p4 hu)
    let p6 := fun hu => cl371 p5 hu
    cl106 p3 a2 p6
  have cl620 : col 38 = 0 → col 15 ≠ 1 → col 1 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl420 a0 hu
    let p1 := fun hu => cl525 hu
    let p2 := of_not_ne (fun hu => cl170 p0 hu p1)
    let p3 := fun hu => cl193 hu p2
    let p4 := fun hu => cl330 hu a0
    let p5 := of_not_ne (fun hu => cl62 p4 a1 hu)
    let p6 := fun hu => cl188 hu p5
    cl6 a2 p3 p6
  have cl621 : col 29 ≠ 2 → col 2 = 0 → col 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl612 hu a1 a2
    let p1 := of_not_ne (fun hu => cl118 p0 hu a0)
    let p2 := fun hu => cl250 hu p1
    let p3 := fun hu => cl409 p1 hu
    let p4 := of_not_ne (fun hu => cl617 hu a1 a2)
    let p5 := fun hu => cl367 hu p4
    let p6 := fun hu => cl362 hu a2
    let p7 := of_not_ne (fun hu => cl90 hu p5 p6)
    let p8 := fun hu => cl357 p7 hu
    let p9 := fun hu => cl388 hu p4
    let p10 := fun hu => cl619 hu p8 p9
    let p11 := fun hu => cl328 hu p1
    let p12 := fun hu => cl183 hu a1
    let p13 := fun hu => cl620 hu p11 p12
    let p14 := of_not_ne (fun hu => cl618 p10 p13 hu p3 p8)
    let p15 := fun hu => cl44 hu p14
    let p16 := fun hu => cl290 p14 hu
    let p17 := fun hu => cl519 hu a0 p3 p15 p16
    let p18 := fun hu => cl363 p7 hu
    let p19 := of_not_ne (fun hu => cl158 p18 hu p16)
    let p20 := fun hu => cl259 hu p19
    let p21 := of_not_ne (fun hu => cl34 p17 p20 hu)
    let p22 := fun hu => cl245 hu p21
    let p23 := of_not_ne (fun hu => cl30 hu p2 p22)
    let p24 := fun hu => cl246 p23 hu
    let p25 := fun hu => cl137 hu a2
    let p26 := of_not_ne (fun hu => cl460 p19 hu p25 p6)
    let p27 := fun hu => cl318 p26 hu
    let p28 := fun hu => cl254 p21 hu
    let p29 := of_not_ne (fun hu => cl114 p27 hu p28)
    let p30 := fun hu => cl292 hu p29
    let p31 := fun hu => cl483 hu
    let p32 := fun hu => cl277 hu p4
    let p33 := of_not_ne (fun hu => cl38 p31 p32 hu)
    let p34 := fun hu => cl263 p33 hu
    cl46 p24 p30 p34
  have cl622 : col 2 = 0 → col 33 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl617 hu a0 a1)
    let p1 := fun hu => cl367 hu p0
    let p2 := fun hu => cl362 hu a1
    let p3 := of_not_ne (fun hu => cl90 hu p1 p2)
    let p4 := fun hu => cl363 p3 hu
    let p5 := fun hu => cl357 p3 hu
    let p6 := fun hu => cl388 hu p0
    let p7 := fun hu => cl619 hu p5 p6
    let p8 := of_not_ne (fun hu => cl621 hu a0 a1)
    let p9 := fun hu => cl410 p8 hu
    let p10 := fun hu => cl550 hu p5 p7 p9
    let p11 := fun hu => cl404 p8 hu
    let p12 := fun hu => cl212 hu a1
    let p13 := of_not_ne (fun hu => cl609 p0 hu p12)
    let p14 := fun hu => cl349 p13 hu
    let p15 := fun hu => cl407 p8 hu
    let p16 := of_not_ne (fun hu => cl142 hu p14 p15)
    let p17 := fun hu => cl294 hu p16
    let p18 := fun hu => cl483 hu
    let p19 := fun hu => cl277 hu p0
    let p20 := of_not_ne (fun hu => cl38 p18 p19 hu)
    let p21 := fun hu => cl263 p20 hu
    let p22 := of_not_ne (fun hu => cl46 p17 hu p21)
    let p23 := fun hu => cl247 hu p22
    let p24 := fun hu => cl251 hu p8
    let p25 := of_not_ne (fun hu => cl30 hu p23 p24)
    let p26 := fun hu => cl243 p25 hu
    let p27 := fun hu => cl551 hu p10 p11 p26
    let p28 := of_not_ne (fun hu => cl158 p4 hu p27)
    let p29 := fun hu => cl137 hu a1
    let p30 := of_not_ne (fun hu => cl460 p28 hu p29 p2)
    let p31 := fun hu => cl318 p30 hu
    let p32 := fun hu => cl292 p22 hu
    let p33 := fun hu => cl259 hu p28
    let p34 := of_not_ne (fun hu => cl34 p26 p33 hu)
    let p35 := fun hu => cl254 p34 hu
    cl114 p31 p32 p35
  have cl623 : col 11 = 1 → col 39 ≠ 2 → col 8 ≠ 0 → col 29 = 2 → col 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl120 hu a3
    let p1 := fun hu => cl362 hu a4
    let p2 := fun hu => cl356 hu a3
    let p3 := fun hu => cl136 hu a4
    let p4 := of_not_ne (fun hu => cl604 a0 p0 hu p1 p2 p3)
    let p5 := fun hu => cl367 hu p4
    let p6 := of_not_ne (fun hu => cl90 hu p5 p1)
    let p7 := fun hu => cl363 p6 hu
    let p8 := of_not_ne (fun hu => cl158 p7 hu a1)
    let p9 := fun hu => cl137 hu a4
    let p10 := of_not_ne (fun hu => cl460 p8 hu p9 p1)
    let p11 := fun hu => cl318 p10 hu
    let p12 := fun hu => cl292 a0 hu
    let p13 := fun hu => cl259 hu p8
    let p14 := of_not_ne (fun hu => cl34 a2 p13 hu)
    let p15 := fun hu => cl254 p14 hu
    cl114 p11 p12 p15
  have cl624 : col 40 = 1 → col 11 ≠ 1 → col 35 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl277 hu a0
    let p2 := of_not_ne (fun hu => cl38 p0 p1 hu)
    let p3 := fun hu => cl263 p2 hu
    let p4 := of_not_ne (fun hu => cl46 hu a1 p3)
    let p5 := of_not_ne (fun hu => cl609 a0 hu a3)
    let p6 := fun hu => cl349 p5 hu
    let p7 := of_not_ne (fun hu => cl142 hu p6 a2)
    cl294 p4 p7
  have cl625 : col 39 = 0 → col 10 ≠ 1 → col 23 ≠ 0 → col 22 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl363 hu a0
    let p1 := of_not_ne (fun hu => cl90 p0 hu a3)
    let p2 := fun hu => cl358 p1 hu
    let p3 := fun hu => cl288 hu a0
    let p4 := of_not_ne (fun hu => cl42 p3 a1 hu)
    let p5 := fun hu => cl281 p4 hu
    cl94 a2 p2 p5
  have cl626 : col 8 ≠ 0 → col 39 ≠ 2 → col 29 = 2 → col 38 ≠ 1 → col 23 ≠ 0 → col 33 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl323 hu a5
    let p1 := fun hu => cl410 a2 hu
    let p2 := fun hu => cl550 hu a4 a3 p1
    let p3 := fun hu => cl362 hu a5
    let p4 := fun hu => cl625 hu p2 a4 p3
    let p5 := fun hu => cl623 hu a1 a0 a2 a5
    let p6 := fun hu => cl407 a2 hu
    let p7 := fun hu => cl212 hu a5
    let p8 := fun hu => cl624 hu p5 p6 p7
    let p9 := of_not_ne (fun hu => cl558 a4 a3 hu p0 p4 p8 p7)
    let p10 := fun hu => cl384 p9 hu
    let p11 := fun hu => cl483 hu
    let p12 := fun hu => cl136 hu a5
    let p13 := of_not_ne (fun hu => cl158 p4 hu a1)
    let p14 := fun hu => cl364 hu p13
    let p15 := fun hu => cl547 hu p12 p14 p7
    let p16 := of_not_ne (fun hu => cl162 p15 p8 hu)
    let p17 := fun hu => cl278 hu p16
    let p18 := of_not_ne (fun hu => cl38 p11 hu p17)
    let p19 := fun hu => cl274 p18 hu
    let p20 := fun hu => cl137 hu a5
    let p21 := of_not_ne (fun hu => cl460 p13 hu p20 p3)
    let p22 := fun hu => cl315 p21 hu
    let p23 := fun hu => cl622 hu a5
    let p24 := fun hu => cl203 hu a5
    let p25 := of_not_ne (fun hu => cl10 p23 hu p24)
    let p26 := fun hu => cl199 p25 hu
    let p27 := of_not_ne (fun hu => cl110 p22 p26 hu)
    let p28 := fun hu => cl395 p27 hu
    cl130 p10 p19 p28
  have cl627 : col 39 ≠ 2 → col 29 = 2 → col 38 ≠ 1 → col 23 ≠ 0 → col 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl323 hu a4
    let p1 := fun hu => cl410 a1 hu
    let p2 := fun hu => cl550 hu a3 a2 p1
    let p3 := fun hu => cl362 hu a4
    let p4 := fun hu => cl625 hu p2 a3 p3
    let p5 := of_not_ne (fun hu => cl626 hu a0 a1 a2 a3 a4)
    let p6 := fun hu => cl243 hu p5
    let p7 := fun hu => cl251 hu a1
    let p8 := of_not_ne (fun hu => cl30 p6 hu p7)
    let p9 := fun hu => cl247 p8 hu
    let p10 := fun hu => cl407 a1 hu
    let p11 := fun hu => cl212 hu a4
    let p12 := fun hu => cl624 hu p9 p10 p11
    let p13 := of_not_ne (fun hu => cl558 a3 a2 hu p0 p4 p12 p11)
    let p14 := fun hu => cl384 p13 hu
    let p15 := fun hu => cl483 hu
    let p16 := fun hu => cl136 hu a4
    let p17 := of_not_ne (fun hu => cl158 p4 hu a0)
    let p18 := fun hu => cl364 hu p17
    let p19 := fun hu => cl547 hu p16 p18 p11
    let p20 := of_not_ne (fun hu => cl162 p19 p12 hu)
    let p21 := fun hu => cl278 hu p20
    let p22 := of_not_ne (fun hu => cl38 p15 hu p21)
    let p23 := fun hu => cl274 p22 hu
    let p24 := fun hu => cl137 hu a4
    let p25 := of_not_ne (fun hu => cl460 p17 hu p24 p3)
    let p26 := fun hu => cl315 p25 hu
    let p27 := fun hu => cl622 hu a4
    let p28 := fun hu => cl203 hu a4
    let p29 := of_not_ne (fun hu => cl10 p27 hu p28)
    let p30 := fun hu => cl199 p29 hu
    let p31 := of_not_ne (fun hu => cl110 p26 p30 hu)
    let p32 := fun hu => cl395 p31 hu
    cl130 p14 p23 p32
  have cl628 : col 29 = 2 → col 38 ≠ 1 → col 23 ≠ 0 → col 33 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl627 hu a0 a1 a2 a3)
    let p1 := fun hu => cl410 a0 hu
    let p2 := fun hu => cl550 hu a2 a1 p1
    let p3 := fun hu => cl404 a0 hu
    let p4 := of_not_ne (fun hu => cl551 p0 p2 p3 hu)
    let p5 := fun hu => cl252 p4 hu
    let p6 := fun hu => cl243 hu p4
    let p7 := fun hu => cl251 hu a0
    let p8 := of_not_ne (fun hu => cl30 p6 hu p7)
    let p9 := fun hu => cl247 p8 hu
    let p10 := fun hu => cl407 a0 hu
    let p11 := fun hu => cl212 hu a3
    let p12 := fun hu => cl624 hu p9 p10 p11
    let p13 := fun hu => cl362 hu a3
    let p14 := fun hu => cl625 hu p2 a2 p13
    let p15 := fun hu => cl323 hu a3
    let p16 := of_not_ne (fun hu => cl558 a2 a1 hu p15 p14 p12 p11)
    let p17 := fun hu => cl387 p16 hu
    let p18 := fun hu => cl290 hu p0
    let p19 := of_not_ne (fun hu => cl42 hu p2 p18)
    let p20 := fun hu => cl285 p19 hu
    let p21 := of_not_ne (fun hu => cl150 p20 hu p1)
    let p22 := fun hu => cl608 p12 hu p14 p17 p21 p11
    let p23 := of_not_ne (fun hu => cl114 p5 hu p22)
    let p24 := fun hu => cl400 p23 hu
    let p25 := fun hu => cl437 hu p5 p24 p15
    let p26 := fun hu => cl622 hu a3
    let p27 := fun hu => cl203 hu a3
    let p28 := of_not_ne (fun hu => cl10 p26 hu p27)
    let p29 := fun hu => cl199 p28 hu
    let p30 := of_not_ne (fun hu => cl110 p25 p29 hu)
    let p31 := fun hu => cl384 p16 hu
    let p32 := of_not_ne (fun hu => cl130 p31 p24 hu)
    cl395 p30 p32
  have cl629 : col 40 ≠ 1 → col 28 ≠ 0 → col 39 ≠ 0 → col 38 ≠ 1 → col 23 ≠ 0 → col 33 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl323 hu a5
    let p2 := fun hu => cl212 hu a5
    let p3 := of_not_ne (fun hu => cl558 a4 a3 hu p1 a2 a0 p2)
    let p4 := fun hu => cl387 p3 hu
    let p5 := of_not_ne (fun hu => cl162 p4 a0 hu)
    let p6 := fun hu => cl278 hu p5
    let p7 := of_not_ne (fun hu => cl38 p0 hu p6)
    let p8 := fun hu => cl274 p7 hu
    let p9 := fun hu => cl437 hu a1 p8 p1
    let p10 := fun hu => cl622 hu a5
    let p11 := fun hu => cl203 hu a5
    let p12 := of_not_ne (fun hu => cl10 p10 hu p11)
    let p13 := fun hu => cl199 p12 hu
    let p14 := of_not_ne (fun hu => cl110 p9 p13 hu)
    let p15 := fun hu => cl384 p3 hu
    let p16 := of_not_ne (fun hu => cl130 p15 p8 hu)
    cl395 p14 p16
  have cl630 : col 40 = 1 → col 10 ≠ 2 → col 38 ≠ 1 → col 23 ≠ 0 → col 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl212 hu a4
    let p1 := of_not_ne (fun hu => cl609 a0 hu p0)
    let p2 := fun hu => cl235 hu p1
    let p3 := fun hu => cl214 hu a0
    let p4 := of_not_ne (fun hu => cl14 hu p3 p0)
    let p5 := fun hu => cl207 p4 hu
    let p6 := fun hu => cl622 hu a4
    let p7 := fun hu => cl203 hu a4
    let p8 := of_not_ne (fun hu => cl10 p6 hu p7)
    let p9 := fun hu => cl196 p8 hu
    let p10 := of_not_ne (fun hu => cl86 p5 p9 hu)
    let p11 := fun hu => cl239 hu p10
    let p12 := of_not_ne (fun hu => cl26 hu p2 p11)
    let p13 := fun hu => cl240 p12 hu
    let p14 := fun hu => cl628 hu a2 a3 a4
    let p15 := of_not_ne (fun hu => cl118 p13 hu p14)
    let p16 := fun hu => cl409 p15 hu
    let p17 := of_not_ne (fun hu => cl618 a2 hu a1 p16 a3)
    let p18 := fun hu => cl328 hu p15
    let p19 := of_not_ne (fun hu => cl620 p17 p18 hu)
    let p20 := fun hu => cl355 hu p15
    let p21 := fun hu => cl353 hu p10
    let p22 := of_not_ne (fun hu => cl82 hu p20 p21)
    cl189 p19 p22
  have cl631 : col 39 = 2 → col 39 ≠ 0 → col 38 ≠ 1 → col 23 ≠ 0 → col 33 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl290 hu a0
    let p1 := fun hu => cl630 hu p0 a2 a3 a4
    let p2 := of_not_ne (fun hu => cl629 p1 hu a1 a2 a3 a4)
    let p3 := fun hu => cl252 hu p2
    let p4 := fun hu => cl260 hu a0
    let p5 := of_not_ne (fun hu => cl34 p3 hu p4)
    let p6 := fun hu => cl116 p2 hu
    let p7 := fun hu => cl483 hu
    let p8 := fun hu => cl323 hu a4
    let p9 := fun hu => cl212 hu a4
    let p10 := of_not_ne (fun hu => cl558 a3 a2 hu p8 a1 p1 p9)
    let p11 := fun hu => cl387 p10 hu
    let p12 := of_not_ne (fun hu => cl162 p11 p1 hu)
    let p13 := fun hu => cl278 hu p12
    let p14 := of_not_ne (fun hu => cl38 p7 hu p13)
    let p15 := fun hu => cl262 p14 hu
    let p16 := of_not_ne (fun hu => cl472 p5 hu p6 p15)
    let p17 := fun hu => cl362 hu a4
    let p18 := fun hu => cl136 hu a4
    let p19 := fun hu => cl605 hu p1 p17 p18
    let p20 := fun hu => cl564 hu p19
    let p21 := fun hu => cl450 hu p3 p6 p20 p15 p19
    let p22 := fun hu => cl628 hu a2 a3 a4
    let p23 := of_not_ne (fun hu => cl118 hu p21 p22)
    cl249 p16 p23
  have cl632 : col 39 ≠ 0 → col 38 ≠ 1 → col 23 ≠ 0 → col 33 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl631 hu a0 a1 a2 a3
    let p1 := of_not_ne (fun hu => cl158 a0 hu p0)
    let p2 := fun hu => cl137 hu a3
    let p3 := fun hu => cl362 hu a3
    let p4 := of_not_ne (fun hu => cl460 p1 hu p2 p3)
    let p5 := fun hu => cl318 p4 hu
    let p6 := of_not_ne (fun hu => cl629 hu p5 a0 a1 a2 a3)
    let p7 := fun hu => cl212 hu a3
    let p8 := of_not_ne (fun hu => cl609 p6 hu p7)
    let p9 := fun hu => cl235 hu p8
    let p10 := fun hu => cl214 hu p6
    let p11 := of_not_ne (fun hu => cl14 hu p10 p7)
    let p12 := fun hu => cl207 p11 hu
    let p13 := fun hu => cl622 hu a3
    let p14 := fun hu => cl203 hu a3
    let p15 := of_not_ne (fun hu => cl10 p13 hu p14)
    let p16 := fun hu => cl196 p15 hu
    let p17 := of_not_ne (fun hu => cl86 p12 p16 hu)
    let p18 := fun hu => cl239 hu p17
    let p19 := of_not_ne (fun hu => cl26 hu p9 p18)
    let p20 := fun hu => cl240 p19 hu
    let p21 := fun hu => cl628 hu a1 a2 a3
    let p22 := of_not_ne (fun hu => cl118 p20 hu p21)
    let p23 := fun hu => cl250 hu p22
    let p24 := fun hu => cl409 p22 hu
    let p25 := of_not_ne (fun hu => cl630 p6 hu a1 a2 a3)
    let p26 := fun hu => cl44 hu p25
    let p27 := fun hu => cl519 hu p21 p24 p26 p0
    let p28 := fun hu => cl259 hu p1
    let p29 := of_not_ne (fun hu => cl34 p27 p28 hu)
    let p30 := fun hu => cl245 hu p29
    let p31 := of_not_ne (fun hu => cl30 hu p23 p30)
    let p32 := fun hu => cl246 p31 hu
    let p33 := fun hu => cl254 p29 hu
    let p34 := of_not_ne (fun hu => cl114 p5 hu p33)
    let p35 := fun hu => cl292 hu p34
    let p36 := fun hu => cl483 hu
    let p37 := fun hu => cl277 hu p6
    let p38 := of_not_ne (fun hu => cl38 p36 p37 hu)
    let p39 := fun hu => cl263 p38 hu
    cl46 p32 p35 p39
  have cl633 : col 38 ≠ 1 → col 23 ≠ 0 → col 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl632 hu a0 a1 a2)
    let p1 := fun hu => cl362 hu a2
    let p2 := of_not_ne (fun hu => cl625 p0 hu a1 p1)
    let p3 := of_not_ne (fun hu => cl550 p2 a1 a0 hu)
    let p4 := fun hu => cl258 hu p0
    let p5 := fun hu => cl557 hu a1 a0
    let p6 := fun hu => cl363 hu p0
    let p7 := of_not_ne (fun hu => cl90 p6 hu p1)
    let p8 := fun hu => cl367 p7 hu
    let p9 := fun hu => cl556 hu p1 a1 p8
    let p10 := of_not_ne (fun hu => cl106 hu p5 p9)
    let p11 := fun hu => cl384 p10 hu
    let p12 := fun hu => cl483 hu
    let p13 := fun hu => cl387 p10 hu
    let p14 := of_not_ne (fun hu => cl162 p13 p8 hu)
    let p15 := fun hu => cl278 hu p14
    let p16 := of_not_ne (fun hu => cl38 p12 hu p15)
    let p17 := fun hu => cl274 p16 hu
    let p18 := of_not_ne (fun hu => cl130 p11 p17 hu)
    let p19 := fun hu => cl401 hu p18
    let p20 := fun hu => cl136 hu a2
    let p21 := fun hu => cl605 hu p8 p1 p20
    let p22 := fun hu => cl564 hu p21
    let p23 := fun hu => cl262 p16 hu
    let p24 := fun hu => cl450 hu p4 p19 p22 p23 p21
    let p25 := fun hu => cl288 hu p0
    cl451 p3 p24 p25 p4 p19 p23
  have cl634 : col 23 ≠ 0 → col 33 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl633 hu a0 a1)
    let p1 := fun hu => cl421 p0 hu
    let p2 := fun hu => cl362 hu a1
    let p3 := fun hu => cl505 p2 hu
    let p4 := of_not_ne (fun hu => cl170 hu p1 p3)
    let p5 := fun hu => cl396 hu p4
    let p6 := fun hu => cl622 hu a1
    let p7 := fun hu => cl203 hu a1
    let p8 := of_not_ne (fun hu => cl10 p6 hu p7)
    let p9 := fun hu => cl199 p8 hu
    let p10 := of_not_ne (fun hu => cl110 p5 p9 hu)
    let p11 := of_not_ne (fun hu => cl619 p0 a0 hu)
    let p12 := fun hu => cl385 p11 hu
    let p13 := fun hu => cl331 hu p0
    let p14 := fun hu => cl184 hu p8
    let p15 := fun hu => cl155 hu p0
    let p16 := fun hu => cl580 hu p14 p15
    let p17 := of_not_ne (fun hu => cl62 hu p13 p16)
    let p18 := fun hu => cl327 p17 hu
    let p19 := fun hu => cl186 hu p17
    let p20 := of_not_ne (fun hu => cl6 p19 p14 hu)
    let p21 := fun hu => cl191 p20 hu
    let p22 := fun hu => cl196 p8 hu
    let p23 := fun hu => cl388 p11 hu
    let p24 := fun hu => cl136 hu a1
    let p25 := fun hu => cl605 hu p23 p2 p24
    let p26 := fun hu => cl564 hu p25
    let p27 := fun hu => cl582 hu p21 p22 p26
    let p28 := of_not_ne (fun hu => cl118 p18 p27 hu)
    let p29 := fun hu => cl251 hu p28
    let p30 := fun hu => cl410 p28 hu
    let p31 := of_not_ne (fun hu => cl447 p0 p30 hu a0)
    let p32 := fun hu => cl283 p31 hu
    let p33 := fun hu => cl404 p28 hu
    let p34 := of_not_ne (fun hu => cl126 hu p32 p33)
    let p35 := fun hu => cl255 hu p34
    let p36 := fun hu => cl604 hu p18 p23 p2 p21 p24
    let p37 := fun hu => cl583 hu p29 p35 p36
    let p38 := of_not_ne (fun hu => cl530 p10 hu p12 p37)
    let p39 := fun hu => cl289 p31 hu
    cl539 p38 p39 p37 p35
  have cl636 : col 8 = 0 → col 29 ≠ 1 → col 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl622 hu a2
    let p1 := fun hu => cl203 hu a2
    let p2 := of_not_ne (fun hu => cl10 p0 hu p1)
    let p3 := fun hu => cl184 hu p2
    let p4 := of_not_ne (fun hu => cl634 hu a2)
    let p5 := fun hu => cl372 p4 hu
    let p6 := fun hu => cl580 hu p3 p5
    let p7 := fun hu => cl369 p4 hu
    let p8 := fun hu => cl323 hu a2
    let p9 := fun hu => cl258 a0 hu
    let p10 := fun hu => cl357 hu p4
    let p11 := fun hu => cl362 hu a2
    let p12 := of_not_ne (fun hu => cl90 p10 hu p11)
    let p13 := fun hu => cl367 p12 hu
    let p14 := fun hu => cl212 hu a2
    let p15 := of_not_ne (fun hu => cl559 p4 p7 p8 hu p9 p13 p14)
    let p16 := fun hu => cl286 p15 hu
    let p17 := fun hu => cl566 hu p6 p16 p5
    let p18 := of_not_ne (fun hu => cl613 a0 hu p4 p13 a2)
    let p19 := fun hu => cl404 hu p18
    cl118 p17 a1 p19
  have cl637 : col 29 ≠ 2 → col 29 ≠ 1 → col 33 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl634 hu a2)
    let p1 := fun hu => cl279 hu p0
    let p2 := of_not_ne (fun hu => cl118 hu a1 a0)
    let p3 := fun hu => cl622 hu a2
    let p4 := fun hu => cl203 hu a2
    let p5 := of_not_ne (fun hu => cl10 p3 hu p4)
    let p6 := fun hu => cl184 hu p5
    let p7 := fun hu => cl372 p0 hu
    let p8 := fun hu => cl580 hu p6 p7
    let p9 := of_not_ne (fun hu => cl566 p2 p8 hu p7)
    let p10 := fun hu => cl286 hu p9
    let p11 := of_not_ne (fun hu => cl42 p1 p10 hu)
    let p12 := fun hu => cl408 p2 hu
    let p13 := fun hu => cl636 hu a1 a2
    let p14 := of_not_ne (fun hu => cl510 p11 p12 hu p13 a0)
    let p15 := fun hu => cl247 p14 hu
    let p16 := fun hu => cl483 hu
    let p17 := fun hu => cl597 p2 p9 p13 hu p0
    let p18 := of_not_ne (fun hu => cl38 p16 p17 hu)
    let p19 := fun hu => cl263 p18 hu
    let p20 := of_not_ne (fun hu => cl46 hu p15 p19)
    let p21 := fun hu => cl369 p0 hu
    let p22 := fun hu => cl323 hu a2
    let p23 := fun hu => cl357 hu p0
    let p24 := fun hu => cl362 hu a2
    let p25 := of_not_ne (fun hu => cl90 p23 hu p24)
    let p26 := fun hu => cl367 p25 hu
    let p27 := fun hu => cl212 hu a2
    let p28 := of_not_ne (fun hu => cl559 p0 p21 p22 p10 hu p26 p27)
    let p29 := fun hu => cl136 hu a2
    let p30 := of_not_ne (fun hu => cl454 p28 p29 hu p24)
    let p31 := fun hu => cl319 p30 hu
    let p32 := fun hu => cl33 p14 hu
    let p33 := fun hu => cl583 hu p32 p13 p15
    let p34 := of_not_ne (fun hu => cl114 hu p31 p33)
    cl291 p20 p34
  have cl638 : col 29 ≠ 1 → col 33 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl637 hu a0 a1)
    let p1 := fun hu => cl120 hu p0
    let p2 := of_not_ne (fun hu => cl634 hu a1)
    let p3 := fun hu => cl357 hu p2
    let p4 := fun hu => cl362 hu a1
    let p5 := of_not_ne (fun hu => cl90 p3 hu p4)
    let p6 := fun hu => cl367 p5 hu
    let p7 := fun hu => cl356 hu p0
    let p8 := fun hu => cl136 hu a1
    let p9 := fun hu => cl604 hu p1 p6 p4 p7 p8
    let p10 := fun hu => cl483 hu
    let p11 := fun hu => cl605 hu p6 p4 p8
    let p12 := fun hu => cl598 hu p2 p11
    let p13 := of_not_ne (fun hu => cl38 p10 p12 hu)
    let p14 := fun hu => cl263 p13 hu
    let p15 := of_not_ne (fun hu => cl46 hu p9 p14)
    let p16 := fun hu => cl291 p15 hu
    let p17 := fun hu => cl636 hu a0 a1
    let p18 := fun hu => cl622 hu a1
    let p19 := fun hu => cl203 hu a1
    let p20 := of_not_ne (fun hu => cl10 p18 hu p19)
    let p21 := fun hu => cl184 hu p20
    let p22 := of_not_ne (fun hu => cl602 p9 hu p17 p21 p1 p2 p11)
    let p23 := fun hu => cl315 hu p22
    let p24 := fun hu => cl323 hu a1
    let p25 := of_not_ne (fun hu => cl58 p23 hu p24)
    let p26 := fun hu => cl319 p25 hu
    let p27 := fun hu => cl251 hu p0
    let p28 := fun hu => cl583 hu p27 p17 p9
    cl114 p16 p26 p28
  have cl639 : col 33 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl638 hu a0)
    let p1 := fun hu => cl328 hu p0
    let p2 := fun hu => cl622 hu a0
    let p3 := fun hu => cl203 hu a0
    let p4 := of_not_ne (fun hu => cl10 p2 hu p3)
    let p5 := fun hu => cl184 hu p4
    let p6 := of_not_ne (fun hu => cl634 hu a0)
    let p7 := fun hu => cl372 p6 hu
    let p8 := fun hu => cl580 hu p5 p7
    let p9 := of_not_ne (fun hu => cl62 hu p1 p8)
    let p10 := fun hu => cl186 hu p9
    let p11 := of_not_ne (fun hu => cl6 p10 p5 hu)
    let p12 := fun hu => cl191 p11 hu
    let p13 := fun hu => cl196 p4 hu
    let p14 := fun hu => cl357 hu p6
    let p15 := fun hu => cl362 hu a0
    let p16 := of_not_ne (fun hu => cl90 p14 hu p15)
    let p17 := fun hu => cl367 p16 hu
    let p18 := fun hu => cl136 hu a0
    let p19 := fun hu => cl605 hu p17 p15 p18
    let p20 := fun hu => cl564 hu p19
    cl582 p0 p12 p13 p20
  have cl640 : col 28 ≠ 2 → col 28 ≠ 1 → col 27 ≠ 1 → col 14 ≠ 0 → col 11 ≠ 1 → col 23 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl357 hu a5
    let p1 := fun hu => cl372 a5 hu
    let p2 := fun hu => cl483 hu
    let p3 := of_not_ne (fun hu => cl114 hu a1 a0)
    let p4 := fun hu => cl291 hu p3
    let p5 := of_not_ne (fun hu => cl46 p4 a4 hu)
    let p6 := fun hu => cl263 hu p5
    let p7 := of_not_ne (fun hu => cl38 p2 hu p6)
    let p8 := fun hu => cl529 hu p0 p1 p7
    let p9 := fun hu => cl274 p7 hu
    let p10 := fun hu => cl530 hu a3 p9 a0
    cl110 p8 a2 p10
  have cl643 : col 9 = 1 → col 23 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl427 hu
    let p2 := of_not_ne (fun hu => cl598 a0 a1 hu)
    let p3 := fun hu => cl226 hu p2
    let p4 := of_not_ne (fun hu => cl22 p1 p3 hu)
    let p5 := fun hu => cl233 p4 hu
    let p6 := of_not_ne (fun hu => cl166 hu p0 p5)
    let p7 := fun hu => cl375 hu p6
    let p8 := fun hu => cl271 a0 hu
    let p9 := of_not_ne (fun hu => cl98 p7 p8 hu)
    let p10 := fun hu => cl305 hu p9
    let p11 := fun hu => cl481 hu p10
    let p12 := fun hu => cl230 p4 hu
    let p13 := fun hu => cl487 hu p12
    let p14 := of_not_ne (fun hu => cl54 hu p11 p13)
    let p15 := fun hu => cl430 hu
    let p16 := fun hu => cl335 hu p9
    let p17 := of_not_ne (fun hu => cl66 hu p15 p16)
    cl306 p14 p17
  have cl645 : col 33 = 1 → col 28 ≠ 1 → col 14 ≠ 2 → col 8 ≠ 0 → col 22 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl603 a0 a4 hu a2)
    let p1 := fun hu => cl259 hu p0
    let p2 := of_not_ne (fun hu => cl34 a3 p1 hu)
    let p3 := fun hu => cl322 hu a0
    let p4 := of_not_ne (fun hu => cl58 hu p3 a2)
    let p5 := fun hu => cl318 p4 hu
    let p6 := of_not_ne (fun hu => cl114 p5 a1 hu)
    cl254 p2 p6
  have cl646 : col 2 = 1 → col 21 ≠ 2 → col 29 = 1 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl328 hu a2
    let p1 := fun hu => cl184 hu a0
    let p2 := fun hu => cl580 hu p1 a3
    let p3 := of_not_ne (fun hu => cl62 hu p0 p2)
    let p4 := fun hu => cl186 hu p3
    let p5 := of_not_ne (fun hu => cl6 p4 p1 hu)
    let p6 := fun hu => cl196 a0 hu
    let p7 := of_not_ne (fun hu => cl86 hu p6 a1)
    let p8 := fun hu => cl237 hu p7
    let p9 := of_not_ne (fun hu => cl582 a2 hu p6 p8)
    cl191 p5 p9
  have cl647 : col 2 = 2 → col 27 ≠ 1 → col 15 ≠ 1 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl200 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu a1 p0)
    let p2 := fun hu => cl396 p1 hu
    let p3 := fun hu => cl525 hu
    let p4 := of_not_ne (fun hu => cl170 p2 hu p3)
    let p5 := fun hu => cl193 hu p4
    let p6 := fun hu => cl185 hu a0
    let p7 := of_not_ne (fun hu => cl6 hu p5 p6)
    let p8 := fun hu => cl580 hu p5 a3
    let p9 := of_not_ne (fun hu => cl62 hu a2 p8)
    cl186 p7 p9
  have cl648 : col 21 = 2 → col 6 ≠ 1 → col 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl239 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu a1 p0)
    let p2 := fun hu => cl209 hu a0
    let p3 := of_not_ne (fun hu => cl14 a2 hu p2)
    let p4 := fun hu => cl205 p3 hu
    cl564 p1 p4
  have cl652 : col 28 ≠ 2 → col 28 ≠ 0 → col 19 ≠ 1 → col 6 ≠ 0 → col 8 ≠ 0 → col 29 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl114 a1 hu a0)
    let p1 := fun hu => cl292 hu p0
    cl450 a5 a4 a0 a3 p1 a2
  have cl653 : col 28 = 2 → col 33 = 1 → col 8 ≠ 0 → col 22 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl117 hu a0
    let p1 := fun hu => cl320 hu a0
    cl645 a1 p0 p1 a2 a3
  have cl655 : col 28 = 0 → col 8 ≠ 0 → col 2 ≠ 1 → col 15 ≠ 1 → col 23 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl399 a0 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl643 hu a4
    let p3 := of_not_ne (fun hu => cl38 p1 p2 hu)
    let p4 := fun hu => cl275 p3 hu
    let p5 := of_not_ne (fun hu => cl130 p0 hu p4)
    let p6 := fun hu => cl394 hu p5
    let p7 := fun hu => cl372 a4 hu
    let p8 := fun hu => cl647 hu p6 a3 p7
    let p9 := of_not_ne (fun hu => cl10 hu a2 p8)
    let p10 := fun hu => cl201 p9 hu
    let p11 := fun hu => cl639 hu
    let p12 := of_not_ne (fun hu => cl134 p10 hu p11)
    let p13 := fun hu => cl115 a0 hu
    let p14 := fun hu => cl198 p9 hu
    let p15 := of_not_ne (fun hu => cl110 p14 p6 hu)
    let p16 := fun hu => cl317 hu p15
    let p17 := fun hu => cl357 hu a4
    cl645 p12 p13 p16 a1 p17
  have cl656 : col 28 = 1 → col 8 ≠ 0 → col 7 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl292 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu p0 a3)
    let p2 := fun hu => cl246 hu p1
    let p3 := fun hu => cl253 hu a0
    let p4 := of_not_ne (fun hu => cl34 a1 p3 hu)
    let p5 := fun hu => cl245 hu p4
    cl30 p2 a2 p5
  have cl657 : col 8 ≠ 0 → col 2 ≠ 1 → col 15 ≠ 1 → col 7 ≠ 1 → col 23 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl643 hu a4
    let p2 := of_not_ne (fun hu => cl38 p0 p1 hu)
    let p3 := fun hu => cl263 p2 hu
    let p4 := fun hu => cl656 hu a0 a3 p3
    let p5 := fun hu => cl655 hu a0 a1 a2 a4
    let p6 := of_not_ne (fun hu => cl114 p5 p4 hu)
    let p7 := fun hu => cl320 hu p6
    let p8 := fun hu => cl357 hu a4
    let p9 := fun hu => cl645 hu p4 p7 a0 p8
    let p10 := fun hu => cl639 hu
    let p11 := of_not_ne (fun hu => cl134 hu p9 p10)
    let p12 := fun hu => cl201 hu p11
    let p13 := of_not_ne (fun hu => cl10 p12 a1 hu)
    let p14 := fun hu => cl321 hu p11
    let p15 := of_not_ne (fun hu => cl58 p14 hu p7)
    let p16 := fun hu => cl316 p15 hu
    let p17 := fun hu => cl372 a4 hu
    cl647 p13 p16 a2 p17
  have cl658 : col 29 = 1 → col 3 ≠ 0 → col 23 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl357 hu a2
    let p1 := fun hu => cl241 hu a0
    let p2 := fun hu => cl648 hu p1 a1
    let p3 := fun hu => cl372 a2 hu
    let p4 := fun hu => cl646 hu p2 a0 p3
    let p5 := fun hu => cl328 hu a0
    let p6 := fun hu => cl250 hu a0
    let p7 := of_not_ne (fun hu => cl657 hu p4 p5 p6 a2)
    let p8 := fun hu => cl121 a0 hu
    let p9 := fun hu => cl409 a0 hu
    let p10 := fun hu => cl279 hu a2
    let p11 := of_not_ne (fun hu => cl519 p7 p8 p9 p10 hu)
    let p12 := fun hu => cl161 hu p11
    let p13 := fun hu => cl326 hu p11
    let p14 := fun hu => cl603 hu p0 p12 p13
    let p15 := fun hu => cl639 hu
    let p16 := of_not_ne (fun hu => cl134 hu p14 p15)
    let p17 := fun hu => cl201 hu p16
    let p18 := of_not_ne (fun hu => cl10 p17 p4 hu)
    let p19 := fun hu => cl321 hu p16
    let p20 := of_not_ne (fun hu => cl58 p19 hu p13)
    let p21 := fun hu => cl316 p20 hu
    cl647 p18 p21 p5 p3
  have cl659 : col 14 = 1 → col 2 ≠ 0 → col 29 = 0 → col 29 ≠ 2 → col 39 ≠ 0 → col 23 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl279 hu a5
    let p1 := fun hu => cl325 a0 hu
    let p2 := of_not_ne (fun hu => cl158 a4 p1 hu)
    let p3 := fun hu => cl290 hu p2
    let p4 := of_not_ne (fun hu => cl42 p0 hu p3)
    let p5 := fun hu => cl286 p4 hu
    let p6 := fun hu => cl372 a5 hu
    let p7 := of_not_ne (fun hu => cl566 a2 hu p5 p6)
    let p8 := of_not_ne (fun hu => cl580 p7 hu p6)
    let p9 := fun hu => cl316 a0 hu
    let p10 := fun hu => cl579 hu p5 a3 p6
    let p11 := fun hu => cl647 hu p9 p10 p6
    let p12 := of_not_ne (fun hu => cl10 a1 hu p11)
    cl184 p8 p12
  have cl660 : col 33 = 0 → col 29 = 0 → col 29 ≠ 2 → col 8 = 0 → col 23 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl201 hu a0
    let p1 := fun hu => cl279 hu a4
    let p2 := fun hu => cl321 hu a0
    let p3 := fun hu => cl258 a3 hu
    let p4 := fun hu => cl659 hu p0 a1 a2 p3 a4
    let p5 := of_not_ne (fun hu => cl58 p2 p4 hu)
    let p6 := fun hu => cl326 p5 hu
    let p7 := of_not_ne (fun hu => cl519 a3 a2 hu p1 p6)
    let p8 := of_not_ne (fun hu => cl576 p7 hu a2 a4)
    let p9 := fun hu => cl187 hu p8
    let p10 := fun hu => cl599 hu p0 p9
    let p11 := fun hu => cl317 p5 hu
    let p12 := of_not_ne (fun hu => cl110 hu p10 p11)
    let p13 := fun hu => cl252 a3 hu
    let p14 := fun hu => cl320 p5 hu
    let p15 := of_not_ne (fun hu => cl114 p13 hu p14)
    let p16 := fun hu => cl400 p15 hu
    let p17 := fun hu => cl483 hu
    let p18 := fun hu => cl643 hu a4
    let p19 := of_not_ne (fun hu => cl38 p17 p18 hu)
    let p20 := fun hu => cl275 p19 hu
    let p21 := of_not_ne (fun hu => cl130 hu p16 p20)
    cl393 p12 p21
  have cl661 : col 29 ≠ 2 → col 8 = 0 → col 40 = 0 → col 23 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl252 a1 hu
    let p1 := fun hu => cl213 hu a2
    let p2 := fun hu => cl658 hu p1 a3
    let p3 := of_not_ne (fun hu => cl118 hu p2 a0)
    let p4 := fun hu => cl660 hu p3 a0 a1 a3
    let p5 := fun hu => cl639 hu
    let p6 := of_not_ne (fun hu => cl134 p4 hu p5)
    let p7 := fun hu => cl202 hu p6
    let p8 := fun hu => cl506 hu p7 p1 p5
    let p9 := fun hu => cl211 hu p6
    let p10 := fun hu => cl578 hu a0 a2 p8 p9 a1 a3
    let p11 := of_not_ne (fun hu => cl10 p10 p7 hu)
    let p12 := of_not_ne (fun hu => cl577 p11 a0 a2 p9 a1 hu a3)
    let p13 := fun hu => cl393 p12 hu
    let p14 := fun hu => cl276 hu a2
    let p15 := fun hu => cl643 hu a3
    let p16 := of_not_ne (fun hu => cl38 p14 p15 hu)
    let p17 := fun hu => cl275 p16 hu
    let p18 := of_not_ne (fun hu => cl130 p13 hu p17)
    let p19 := fun hu => cl400 hu p18
    let p20 := fun hu => cl315 hu p12
    let p21 := fun hu => cl322 hu p6
    let p22 := of_not_ne (fun hu => cl58 p20 p21 hu)
    let p23 := fun hu => cl320 p22 hu
    cl114 p0 p19 p23
  have cl662 : col 27 = 0 → col 14 ≠ 1 → col 28 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl393 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a3)
    let p2 := fun hu => cl400 hu p1
    let p3 := fun hu => cl315 hu a0
    let p4 := of_not_ne (fun hu => cl58 p3 a1 hu)
    let p5 := fun hu => cl320 p4 hu
    cl114 a2 p2 p5
  have cl663 : col 8 = 0 → col 40 ≠ 1 → col 23 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl369 a2 hu
    let p1 := fun hu => cl255 a0 hu
    let p2 := fun hu => cl483 hu
    let p3 := fun hu => cl643 hu a2
    let p4 := of_not_ne (fun hu => cl38 p2 p3 hu)
    let p5 := fun hu => cl278 p4 hu
    let p6 := of_not_ne (fun hu => cl162 hu a1 p5)
    let p7 := of_not_ne (fun hu => cl661 hu a0 p6 a2)
    let p8 := fun hu => cl404 p7 hu
    let p9 := of_not_ne (fun hu => cl126 p1 hu p8)
    let p10 := fun hu => cl283 hu p9
    let p11 := fun hu => cl258 a0 hu
    let p12 := fun hu => cl639 hu
    let p13 := fun hu => cl279 hu a2
    let p14 := of_not_ne (fun hu => cl42 p13 p10 hu)
    let p15 := fun hu => cl290 p14 hu
    let p16 := of_not_ne (fun hu => cl158 p11 hu p15)
    let p17 := fun hu => cl325 hu p16
    let p18 := fun hu => cl252 a0 hu
    let p19 := fun hu => cl275 p4 hu
    let p20 := fun hu => cl662 hu p17 p18 p19
    let p21 := fun hu => cl243 hu a0
    let p22 := fun hu => cl251 hu p7
    let p23 := of_not_ne (fun hu => cl30 p21 hu p22)
    let p24 := fun hu => cl247 p23 hu
    let p25 := fun hu => cl263 p4 hu
    let p26 := of_not_ne (fun hu => cl46 hu p24 p25)
    let p27 := fun hu => cl294 p26 hu
    let p28 := fun hu => cl407 p7 hu
    let p29 := of_not_ne (fun hu => cl142 p27 hu p28)
    let p30 := fun hu => cl349 hu p29
    let p31 := fun hu => cl564 hu p30
    let p32 := of_not_ne (fun hu => cl575 p7 p12 hu p11 p1 p20 p13 p31)
    let p33 := fun hu => cl209 hu p32
    let p34 := of_not_ne (fun hu => cl559 a2 p0 hu p10 p11 a1 p33)
    let p35 := fun hu => cl88 hu p32
    let p36 := fun hu => cl96 a2 hu
    cl565 p34 p35 p33 p11 p20 a1 p36
  have cl664 : col 29 = 2 → col 11 ≠ 1 → col 21 ≠ 2 → col 27 ≠ 0 → col 8 ≠ 0 → col 23 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl120 hu a0
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl643 hu a5
    let p3 := of_not_ne (fun hu => cl38 p1 p2 hu)
    let p4 := fun hu => cl263 p3 hu
    let p5 := of_not_ne (fun hu => cl46 hu a1 p4)
    let p6 := fun hu => cl294 p5 hu
    let p7 := fun hu => cl407 a0 hu
    let p8 := of_not_ne (fun hu => cl142 p6 hu p7)
    let p9 := fun hu => cl349 hu p8
    let p10 := of_not_ne (fun hu => cl602 a1 a3 a4 hu p0 a5 p9)
    let p11 := fun hu => cl190 p10 hu
    let p12 := fun hu => cl356 hu a0
    let p13 := of_not_ne (fun hu => cl82 hu p11 p12)
    let p14 := fun hu => cl564 hu p9
    let p15 := fun hu => cl242 hu a0
    let p16 := of_not_ne (fun hu => cl26 p14 hu p15)
    let p17 := fun hu => cl238 p16 hu
    let p18 := of_not_ne (fun hu => cl86 hu p17 a2)
    cl351 p13 p18
  have cl665 : col 14 ≠ 1 → col 14 ≠ 2 → col 40 ≠ 1 → col 23 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl58 hu a0 a1)
    let p1 := fun hu => cl321 p0 hu
    let p2 := fun hu => cl639 hu
    let p3 := of_not_ne (fun hu => cl134 p1 hu p2)
    let p4 := fun hu => cl663 hu a2 a3
    let p5 := fun hu => cl357 hu a3
    let p6 := of_not_ne (fun hu => cl645 p3 hu a1 p4 p5)
    let p7 := fun hu => cl483 hu
    let p8 := fun hu => cl643 hu a3
    let p9 := of_not_ne (fun hu => cl38 p7 p8 hu)
    let p10 := fun hu => cl263 p9 hu
    let p11 := of_not_ne (fun hu => cl656 p6 p4 hu p10)
    let p12 := fun hu => cl250 p11 hu
    let p13 := fun hu => cl247 p11 hu
    let p14 := fun hu => cl202 hu p3
    let p15 := fun hu => cl278 p9 hu
    let p16 := of_not_ne (fun hu => cl162 hu a2 p15)
    let p17 := fun hu => cl213 hu p16
    let p18 := fun hu => cl506 hu p14 p17 p2
    let p19 := fun hu => cl315 p0 hu
    let p20 := fun hu => cl664 hu p13 p18 p19 p4 a3
    let p21 := of_not_ne (fun hu => cl118 hu p12 p20)
    let p22 := fun hu => cl354 hu p21
    let p23 := fun hu => cl400 p6 hu
    let p24 := fun hu => cl653 hu p3 p4 p5
    let p25 := fun hu => cl408 p21 hu
    let p26 := fun hu => cl279 hu a3
    let p27 := fun hu => cl451 hu p12 p26 p4 p24 p13
    let p28 := of_not_ne (fun hu => cl150 p25 hu p27)
    let p29 := of_not_ne (fun hu => cl576 p28 hu p20 a3)
    let p30 := fun hu => cl187 hu p29
    let p31 := of_not_ne (fun hu => cl600 hu p23 a0 p24 p19 p4 p30 p17 a3)
    let p32 := fun hu => cl195 p31 hu
    let p33 := of_not_ne (fun hu => cl86 p32 hu p18)
    let p34 := fun hu => cl352 hu p33
    let p35 := fun hu => cl183 hu p31
    let p36 := of_not_ne (fun hu => cl6 p35 p30 hu)
    let p37 := fun hu => cl191 p36 hu
    cl82 p22 p34 p37
  have cl666 : col 7 = 1 → col 14 = 1 → col 8 ≠ 0 → col 23 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl33 a0 hu
    let p1 := fun hu => cl247 a0 hu
    let p2 := fun hu => cl583 hu p0 a2 p1
    let p3 := fun hu => cl319 a1 hu
    let p4 := fun hu => cl316 a1 hu
    let p5 := fun hu => cl59 hu a1
    cl640 p2 p3 p4 p5 p1 a3
  have cl667 : col 29 ≠ 2 → col 7 ≠ 1 → col 40 ≠ 1 → col 23 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl643 hu a3
    let p2 := of_not_ne (fun hu => cl38 p0 p1 hu)
    let p3 := fun hu => cl278 p2 hu
    let p4 := of_not_ne (fun hu => cl162 hu a2 p3)
    let p5 := fun hu => cl213 hu p4
    let p6 := fun hu => cl658 hu p5 a3
    let p7 := of_not_ne (fun hu => cl118 hu p6 a0)
    let p8 := fun hu => cl279 hu a3
    let p9 := fun hu => cl408 p7 hu
    let p10 := fun hu => cl663 hu a2 a3
    let p11 := fun hu => cl510 hu p9 a1 p10 a0
    let p12 := of_not_ne (fun hu => cl42 p8 hu p11)
    let p13 := fun hu => cl286 p12 hu
    let p14 := fun hu => cl372 a3 hu
    let p15 := of_not_ne (fun hu => cl566 p7 hu p13 p14)
    let p16 := of_not_ne (fun hu => cl580 p15 hu p14)
    let p17 := fun hu => cl579 hu p13 a0 p14
    let p18 := of_not_ne (fun hu => cl657 p10 hu p17 a1 a3)
    cl184 p16 p18
  have cl668 : col 14 = 1 → col 40 ≠ 1 → col 23 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl322 a0 hu
    let p1 := fun hu => cl639 hu
    let p2 := of_not_ne (fun hu => cl134 hu p0 p1)
    let p3 := fun hu => cl201 hu p2
    let p4 := fun hu => cl663 hu a1 a2
    let p5 := fun hu => cl666 hu a0 p4 a2
    let p6 := of_not_ne (fun hu => cl667 hu p5 a1 a2)
    let p7 := fun hu => cl251 hu p6
    let p8 := of_not_ne (fun hu => cl30 hu p5 p7)
    let p9 := fun hu => cl246 p8 hu
    let p10 := fun hu => cl483 hu
    let p11 := fun hu => cl643 hu a2
    let p12 := of_not_ne (fun hu => cl38 p10 p11 hu)
    let p13 := fun hu => cl263 p12 hu
    let p14 := of_not_ne (fun hu => cl46 p9 hu p13)
    let p15 := fun hu => cl295 p14 hu
    let p16 := fun hu => cl407 p6 hu
    let p17 := of_not_ne (fun hu => cl142 hu p15 p16)
    let p18 := fun hu => cl348 hu p17
    let p19 := fun hu => cl427 hu
    let p20 := of_not_ne (fun hu => cl549 p12 hu)
    let p21 := fun hu => cl229 hu p20
    let p22 := of_not_ne (fun hu => cl22 p19 p21 hu)
    let p23 := fun hu => cl227 p22 hu
    let p24 := of_not_ne (fun hu => cl78 p18 hu p23)
    let p25 := fun hu => cl235 hu p24
    let p26 := fun hu => cl242 hu p6
    let p27 := of_not_ne (fun hu => cl26 hu p25 p26)
    let p28 := fun hu => cl237 p27 hu
    let p29 := fun hu => cl210 hu p2
    let p30 := fun hu => cl648 hu p25 p29
    let p31 := of_not_ne (fun hu => cl86 p28 hu p30)
    let p32 := fun hu => cl196 hu p31
    let p33 := of_not_ne (fun hu => cl10 p3 p32 hu)
    let p34 := of_not_ne (fun hu => cl657 p4 p32 hu p5 a2)
    let p35 := fun hu => cl187 hu p34
    let p36 := fun hu => cl356 hu p6
    cl544 p33 p35 p36 p28
  have cl669 : col 7 ≠ 1 → col 29 = 2 → col 28 ≠ 2 → col 27 ≠ 2 → col 8 ≠ 0 → col 3 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl263 a6 hu
    let p1 := fun hu => cl656 hu a4 a0 p0
    let p2 := of_not_ne (fun hu => cl114 hu p1 a2)
    let p3 := fun hu => cl399 p2 hu
    let p4 := fun hu => cl275 a6 hu
    let p5 := of_not_ne (fun hu => cl130 p3 hu p4)
    let p6 := fun hu => cl394 hu p5
    let p7 := of_not_ne (fun hu => cl110 hu p6 a3)
    let p8 := fun hu => cl198 hu p7
    let p9 := fun hu => cl396 p7 hu
    let p10 := fun hu => cl521 a6 hu
    let p11 := of_not_ne (fun hu => cl170 p9 hu p10)
    let p12 := fun hu => cl193 hu p11
    let p13 := fun hu => cl356 hu a1
    let p14 := fun hu => cl251 hu a1
    let p15 := of_not_ne (fun hu => cl30 hu a0 p14)
    let p16 := fun hu => cl246 p15 hu
    let p17 := of_not_ne (fun hu => cl46 p16 hu p0)
    let p18 := fun hu => cl295 p17 hu
    let p19 := fun hu => cl407 a1 hu
    let p20 := of_not_ne (fun hu => cl142 hu p18 p19)
    let p21 := fun hu => cl348 hu p20
    let p22 := fun hu => cl427 hu
    let p23 := of_not_ne (fun hu => cl549 a6 hu)
    let p24 := fun hu => cl229 hu p23
    let p25 := of_not_ne (fun hu => cl22 p22 p24 hu)
    let p26 := fun hu => cl227 p25 hu
    let p27 := of_not_ne (fun hu => cl78 p21 hu p26)
    let p28 := fun hu => cl235 hu p27
    let p29 := fun hu => cl242 hu a1
    let p30 := of_not_ne (fun hu => cl26 hu p28 p29)
    let p31 := fun hu => cl237 p30 hu
    let p32 := fun hu => cl544 hu p12 p13 p31
    let p33 := of_not_ne (fun hu => cl10 p8 hu p32)
    let p34 := fun hu => cl648 hu p28 a5
    let p35 := of_not_ne (fun hu => cl86 p31 hu p34)
    cl196 p33 p35
  have cl670 : col 29 = 2 → col 40 ≠ 1 → col 23 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl668 hu a1 a2
    let p1 := of_not_ne (fun hu => cl665 p0 hu a1 a2)
    let p2 := fun hu => cl320 p1 hu
    let p3 := fun hu => cl317 p1 hu
    let p4 := fun hu => cl663 hu a1 a2
    let p5 := fun hu => cl483 hu
    let p6 := fun hu => cl643 hu a2
    let p7 := of_not_ne (fun hu => cl38 p5 p6 hu)
    let p8 := fun hu => cl278 p7 hu
    let p9 := of_not_ne (fun hu => cl162 hu a1 p8)
    let p10 := fun hu => cl213 hu p9
    let p11 := of_not_ne (fun hu => cl669 hu a0 p2 p3 p4 p10 p7)
    let p12 := fun hu => cl247 p11 hu
    let p13 := fun hu => cl263 p7 hu
    let p14 := of_not_ne (fun hu => cl46 hu p12 p13)
    let p15 := fun hu => cl291 p14 hu
    let p16 := fun hu => cl275 p7 hu
    let p17 := fun hu => cl662 hu p0 p15 p16
    let p18 := of_not_ne (fun hu => cl664 a0 p12 hu p17 p4 a2)
    let p19 := of_not_ne (fun hu => cl110 p17 hu p3)
    let p20 := fun hu => cl199 hu p19
    let p21 := fun hu => cl121 hu a0
    let p22 := fun hu => cl638 p21 hu
    cl506 p18 p20 p10 p22
  have cl671 : col 40 ≠ 1 → col 23 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl670 hu a0 a1
    let p1 := of_not_ne (fun hu => cl667 p0 hu a0 a1)
    let p2 := fun hu => cl250 p1 hu
    let p3 := of_not_ne (fun hu => cl118 hu p2 p0)
    let p4 := fun hu => cl354 hu p3
    let p5 := fun hu => cl668 hu a0 a1
    let p6 := fun hu => cl247 p1 hu
    let p7 := fun hu => cl483 hu
    let p8 := fun hu => cl643 hu a1
    let p9 := of_not_ne (fun hu => cl38 p7 p8 hu)
    let p10 := fun hu => cl263 p9 hu
    let p11 := of_not_ne (fun hu => cl46 hu p6 p10)
    let p12 := fun hu => cl291 p11 hu
    let p13 := fun hu => cl275 p9 hu
    let p14 := fun hu => cl662 hu p5 p12 p13
    let p15 := of_not_ne (fun hu => cl665 p5 hu a0 a1)
    let p16 := fun hu => cl317 p15 hu
    let p17 := of_not_ne (fun hu => cl110 p14 hu p16)
    let p18 := fun hu => cl397 p17 hu
    let p19 := fun hu => cl525 hu
    let p20 := of_not_ne (fun hu => cl170 hu p18 p19)
    let p21 := fun hu => cl192 hu p20
    let p22 := fun hu => cl408 p3 hu
    let p23 := fun hu => cl279 hu a1
    let p24 := fun hu => cl663 hu a0 a1
    let p25 := fun hu => cl320 p15 hu
    let p26 := fun hu => cl451 hu p2 p23 p24 p25 p6
    let p27 := of_not_ne (fun hu => cl150 p22 hu p26)
    let p28 := of_not_ne (fun hu => cl576 p27 hu p0 a1)
    let p29 := fun hu => cl187 hu p28
    let p30 := of_not_ne (fun hu => cl6 p21 p29 hu)
    let p31 := fun hu => cl191 p30 hu
    let p32 := of_not_ne (fun hu => cl82 p4 hu p31)
    let p33 := of_not_ne (fun hu => cl599 p17 hu p29)
    let p34 := fun hu => cl195 p33 hu
    let p35 := fun hu => cl199 hu p17
    let p36 := fun hu => cl278 p9 hu
    let p37 := of_not_ne (fun hu => cl162 hu a0 p36)
    let p38 := fun hu => cl213 hu p37
    let p39 := fun hu => cl639 hu
    let p40 := fun hu => cl506 hu p35 p38 p39
    let p41 := of_not_ne (fun hu => cl86 p34 hu p40)
    cl352 p32 p41
  have cl672 : col 2 = 0 → col 21 ≠ 2 → col 1 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl195 a0 hu
    let p1 := of_not_ne (fun hu => cl86 p0 hu a1)
    let p2 := fun hu => cl352 hu p1
    let p3 := fun hu => cl183 hu a0
    let p4 := of_not_ne (fun hu => cl6 p3 a2 hu)
    let p5 := fun hu => cl191 p4 hu
    cl82 a3 p2 p5
  have cl673 : col 2 ≠ 0 → col 1 ≠ 1 → col 27 ≠ 0 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl599 hu a0 a1
    let p1 := of_not_ne (fun hu => cl110 a2 p0 hu)
    let p2 := fun hu => cl639 hu
    cl574 p1 a3 a0 p2
  have cl674 : col 7 = 1 → col 29 ≠ 2 → col 8 ≠ 0 → col 23 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl250 a0 hu
    let p1 := of_not_ne (fun hu => cl118 hu p0 a1)
    let p2 := fun hu => cl240 hu p1
    let p3 := fun hu => cl408 p1 hu
    let p4 := fun hu => cl279 hu a3
    let p5 := fun hu => cl33 a0 hu
    let p6 := fun hu => cl247 a0 hu
    let p7 := fun hu => cl583 hu p5 a2 p6
    let p8 := fun hu => cl451 hu p0 p4 a2 p7 p6
    let p9 := of_not_ne (fun hu => cl150 p3 hu p8)
    let p10 := of_not_ne (fun hu => cl576 p9 hu a1 a3)
    let p11 := fun hu => cl187 hu p10
    let p12 := fun hu => cl666 a0 hu a2 a3
    let p13 := fun hu => cl483 hu
    let p14 := fun hu => cl643 hu a3
    let p15 := of_not_ne (fun hu => cl38 p13 p14 hu)
    let p16 := fun hu => cl263 p15 hu
    let p17 := of_not_ne (fun hu => cl46 hu p6 p16)
    let p18 := fun hu => cl291 p17 hu
    let p19 := fun hu => cl275 p15 hu
    let p20 := fun hu => cl662 hu p12 p18 p19
    let p21 := of_not_ne (fun hu => cl673 hu p11 p20 p12)
    let p22 := fun hu => cl354 hu p1
    let p23 := of_not_ne (fun hu => cl672 p21 hu p11 p22)
    let p24 := fun hu => cl239 hu p23
    let p25 := of_not_ne (fun hu => cl26 p2 hu p24)
    let p26 := of_not_ne (fun hu => cl671 hu a3)
    let p27 := fun hu => cl209 hu p23
    let p28 := of_not_ne (fun hu => cl609 p26 hu p27)
    cl235 p25 p28
  have cl675 : col 21 = 2 → col 29 ≠ 2 → col 8 ≠ 0 → col 23 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl671 hu a3)
    let p1 := fun hu => cl214 hu p0
    let p2 := fun hu => cl209 hu a0
    let p3 := of_not_ne (fun hu => cl14 hu p1 p2)
    let p4 := fun hu => cl210 p3 hu
    let p5 := fun hu => cl639 hu
    let p6 := of_not_ne (fun hu => cl134 p4 hu p5)
    let p7 := fun hu => cl202 hu p6
    let p8 := fun hu => cl674 hu a1 a2 a3
    let p9 := of_not_ne (fun hu => cl657 a2 p7 hu p8 a3)
    let p10 := of_not_ne (fun hu => cl609 p0 hu p2)
    let p11 := fun hu => cl235 hu p10
    let p12 := fun hu => cl239 hu a0
    let p13 := of_not_ne (fun hu => cl26 hu p11 p12)
    let p14 := fun hu => cl240 p13 hu
    let p15 := of_not_ne (fun hu => cl118 p14 hu a1)
    cl328 p9 p15
  have cl676 : col 37 = 1 → col 7 ≠ 1 → col 29 ≠ 2 → col 8 ≠ 0 → col 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl286 hu a0
    let p1 := fun hu => cl151 hu a0
    let p2 := fun hu => cl510 hu p1 a1 a3 a2
    cl42 a4 p0 p2
  have cl677 : col 29 ≠ 2 → col 8 ≠ 0 → col 23 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl674 hu a0 a1 a2
    let p1 := fun hu => cl279 hu a2
    let p2 := fun hu => cl676 hu p0 a0 a1 p1
    let p3 := fun hu => cl372 a2 hu
    let p4 := fun hu => cl579 hu p2 a0 p3
    let p5 := of_not_ne (fun hu => cl657 a1 hu p4 p0 a2)
    let p6 := fun hu => cl184 hu p5
    let p7 := fun hu => cl580 hu p6 p3
    let p8 := of_not_ne (fun hu => cl62 hu p4 p7)
    let p9 := fun hu => cl675 hu a0 a1 a2
    let p10 := fun hu => cl646 p5 p9 hu p3
    let p11 := of_not_ne (fun hu => cl118 hu p10 a0)
    cl327 p8 p11
  have cl678 : col 7 ≠ 1 → col 15 ≠ 1 → col 8 ≠ 0 → col 23 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl657 a2 hu a1 a0 a3)
    let p1 := fun hu => cl196 p0 hu
    let p2 := fun hu => cl202 p0 hu
    let p3 := fun hu => cl639 hu
    let p4 := of_not_ne (fun hu => cl134 hu p2 p3)
    let p5 := fun hu => cl210 hu p4
    let p6 := of_not_ne (fun hu => cl671 hu a3)
    let p7 := fun hu => cl214 hu p6
    let p8 := of_not_ne (fun hu => cl14 p5 p7 hu)
    let p9 := fun hu => cl209 p8 hu
    let p10 := of_not_ne (fun hu => cl86 hu p1 p9)
    let p11 := fun hu => cl237 hu p10
    let p12 := of_not_ne (fun hu => cl677 hu a2 a3)
    let p13 := fun hu => cl242 hu p12
    let p14 := of_not_ne (fun hu => cl26 p11 hu p13)
    let p15 := fun hu => cl251 hu p12
    let p16 := of_not_ne (fun hu => cl30 hu a0 p15)
    let p17 := fun hu => cl246 p16 hu
    let p18 := fun hu => cl483 hu
    let p19 := fun hu => cl643 hu a3
    let p20 := of_not_ne (fun hu => cl38 p18 p19 hu)
    let p21 := fun hu => cl263 p20 hu
    let p22 := of_not_ne (fun hu => cl46 p17 hu p21)
    let p23 := fun hu => cl295 p22 hu
    let p24 := fun hu => cl407 p12 hu
    let p25 := of_not_ne (fun hu => cl142 hu p23 p24)
    let p26 := fun hu => cl348 hu p25
    let p27 := fun hu => cl206 p8 hu
    let p28 := of_not_ne (fun hu => cl78 p26 hu p27)
    cl235 p14 p28
  have cl679 : col 7 = 1 → col 8 ≠ 0 → col 23 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl677 hu a1 a2)
    let p1 := fun hu => cl247 a0 hu
    let p2 := of_not_ne (fun hu => cl671 hu a2)
    let p3 := fun hu => cl407 p0 hu
    let p4 := of_not_ne (fun hu => cl624 p2 p1 p3 hu)
    let p5 := fun hu => cl209 p4 hu
    let p6 := fun hu => cl666 a0 hu a1 a2
    let p7 := fun hu => cl483 hu
    let p8 := fun hu => cl643 hu a2
    let p9 := of_not_ne (fun hu => cl38 p7 p8 hu)
    let p10 := fun hu => cl263 p9 hu
    let p11 := of_not_ne (fun hu => cl46 hu p1 p10)
    let p12 := fun hu => cl291 p11 hu
    let p13 := fun hu => cl275 p9 hu
    let p14 := fun hu => cl662 hu p6 p12 p13
    cl664 p0 p1 p5 p14 a1 a2
  have cl680 : col 2 = 0 → col 8 ≠ 0 → col 23 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl198 a0 hu
    let p1 := fun hu => cl679 hu a1 a2
    let p2 := fun hu => cl483 hu
    let p3 := fun hu => cl643 hu a2
    let p4 := of_not_ne (fun hu => cl38 p2 p3 hu)
    let p5 := fun hu => cl263 p4 hu
    let p6 := fun hu => cl656 hu a1 p1 p5
    let p7 := fun hu => cl201 a0 hu
    let p8 := fun hu => cl622 a0 hu
    let p9 := of_not_ne (fun hu => cl134 p7 hu p8)
    let p10 := fun hu => cl357 hu a2
    let p11 := fun hu => cl653 hu p9 a1 p10
    let p12 := of_not_ne (fun hu => cl114 hu p6 p11)
    let p13 := fun hu => cl399 p12 hu
    let p14 := fun hu => cl275 p4 hu
    let p15 := of_not_ne (fun hu => cl130 p13 hu p14)
    let p16 := fun hu => cl394 hu p15
    let p17 := of_not_ne (fun hu => cl645 p9 p6 hu a1 p10)
    let p18 := fun hu => cl317 p17 hu
    cl110 p0 p16 p18
  have cl681 : col 8 ≠ 0 → col 23 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl679 hu a0 a1
    let p1 := of_not_ne (fun hu => cl677 hu a0 a1)
    let p2 := fun hu => cl251 hu p1
    let p3 := of_not_ne (fun hu => cl30 hu p0 p2)
    let p4 := fun hu => cl246 p3 hu
    let p5 := fun hu => cl483 hu
    let p6 := fun hu => cl643 hu a1
    let p7 := of_not_ne (fun hu => cl38 p5 p6 hu)
    let p8 := fun hu => cl263 p7 hu
    let p9 := of_not_ne (fun hu => cl46 p4 hu p8)
    let p10 := fun hu => cl295 p9 hu
    let p11 := fun hu => cl407 p1 hu
    let p12 := of_not_ne (fun hu => cl142 hu p10 p11)
    let p13 := fun hu => cl348 hu p12
    let p14 := fun hu => cl427 hu
    let p15 := of_not_ne (fun hu => cl549 p7 hu)
    let p16 := fun hu => cl229 hu p15
    let p17 := of_not_ne (fun hu => cl22 p14 p16 hu)
    let p18 := fun hu => cl227 p17 hu
    let p19 := of_not_ne (fun hu => cl78 p13 hu p18)
    let p20 := fun hu => cl235 hu p19
    let p21 := fun hu => cl242 hu p1
    let p22 := of_not_ne (fun hu => cl26 hu p20 p21)
    let p23 := fun hu => cl237 p22 hu
    let p24 := fun hu => cl680 hu a0 a1
    let p25 := of_not_ne (fun hu => cl678 p0 hu a0 a1)
    let p26 := fun hu => cl187 hu p25
    let p27 := fun hu => cl356 hu p1
    let p28 := fun hu => cl544 hu p26 p27 p23
    let p29 := of_not_ne (fun hu => cl10 p24 hu p28)
    let p30 := fun hu => cl196 p29 hu
    let p31 := of_not_ne (fun hu => cl86 p23 p30 hu)
    let p32 := fun hu => cl202 p29 hu
    let p33 := fun hu => cl639 hu
    let p34 := of_not_ne (fun hu => cl134 hu p32 p33)
    let p35 := fun hu => cl210 hu p34
    cl648 p31 p20 p35
  have cl683 : col 29 = 0 → col 2 = 0 → col 1 ≠ 1 → col 40 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl240 hu a0
    let p1 := fun hu => cl354 hu a0
    let p2 := of_not_ne (fun hu => cl672 a1 hu a2 p1)
    let p3 := fun hu => cl239 hu p2
    let p4 := of_not_ne (fun hu => cl26 p0 hu p3)
    let p5 := fun hu => cl209 hu p2
    let p6 := of_not_ne (fun hu => cl609 a3 hu p5)
    cl235 p4 p6
  have cl684 : col 29 = 2 → col 23 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl121 hu a0
    let p1 := fun hu => cl638 p0 hu
    let p2 := of_not_ne (fun hu => cl671 hu a1)
    let p3 := of_not_ne (fun hu => cl681 hu a1)
    let p4 := fun hu => cl243 hu p3
    let p5 := fun hu => cl251 hu a0
    let p6 := of_not_ne (fun hu => cl30 p4 hu p5)
    let p7 := fun hu => cl247 p6 hu
    let p8 := fun hu => cl407 a0 hu
    let p9 := of_not_ne (fun hu => cl624 p2 p7 p8 hu)
    let p10 := fun hu => cl209 p9 hu
    let p11 := fun hu => cl258 p3 hu
    let p12 := fun hu => cl255 p3 hu
    let p13 := fun hu => cl357 hu a1
    let p14 := fun hu => cl367 hu p2
    let p15 := of_not_ne (fun hu => cl90 p13 p14 hu)
    let p16 := fun hu => cl365 p15 hu
    let p17 := of_not_ne (fun hu => cl158 p11 hu p16)
    let p18 := fun hu => cl325 hu p17
    let p19 := fun hu => cl252 p3 hu
    let p20 := fun hu => cl483 hu
    let p21 := fun hu => cl643 hu a1
    let p22 := of_not_ne (fun hu => cl38 p20 p21 hu)
    let p23 := fun hu => cl275 p22 hu
    let p24 := fun hu => cl662 hu p18 p19 p23
    let p25 := fun hu => cl279 hu a1
    let p26 := fun hu => cl263 p22 hu
    let p27 := of_not_ne (fun hu => cl46 hu p7 p26)
    let p28 := fun hu => cl294 p27 hu
    let p29 := of_not_ne (fun hu => cl142 p28 hu p8)
    let p30 := fun hu => cl349 hu p29
    let p31 := fun hu => cl564 hu p30
    cl575 a0 p1 p10 p11 p12 p24 p25 p31
  have cl685 : col 23 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl681 hu a0)
    let p1 := fun hu => cl684 hu a0
    let p2 := fun hu => cl279 hu a0
    let p3 := fun hu => cl357 hu a0
    let p4 := of_not_ne (fun hu => cl671 hu a0)
    let p5 := fun hu => cl367 hu p4
    let p6 := of_not_ne (fun hu => cl90 p3 p5 hu)
    let p7 := fun hu => cl365 p6 hu
    let p8 := of_not_ne (fun hu => cl519 p0 p1 hu p2 p7)
    let p9 := of_not_ne (fun hu => cl576 p8 hu p1 a0)
    let p10 := fun hu => cl187 hu p9
    let p11 := fun hu => cl258 p0 hu
    let p12 := of_not_ne (fun hu => cl158 p11 hu p7)
    let p13 := fun hu => cl325 hu p12
    let p14 := fun hu => cl252 p0 hu
    let p15 := fun hu => cl483 hu
    let p16 := fun hu => cl643 hu a0
    let p17 := of_not_ne (fun hu => cl38 p15 p16 hu)
    let p18 := fun hu => cl275 p17 hu
    let p19 := fun hu => cl662 hu p13 p14 p18
    let p20 := of_not_ne (fun hu => cl673 hu p10 p19 p13)
    let p21 := fun hu => cl683 hu p20 p10 p4
    let p22 := fun hu => cl328 p9 hu
    cl118 p21 p22 p1
  have cl686 : col 14 = 1 → col 39 ≠ 0 → col 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl322 a0 hu
    let p1 := fun hu => cl639 hu
    let p2 := of_not_ne (fun hu => cl134 hu p0 p1)
    let p3 := fun hu => cl360 hu p2
    let p4 := fun hu => cl325 a0 hu
    let p5 := of_not_ne (fun hu => cl158 a1 p4 hu)
    let p6 := fun hu => cl365 hu p5
    cl90 p3 a2 p6
  have cl687 : col 1 ≠ 1 → col 14 ≠ 1 → col 29 = 0 → col 40 = 1 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl673 hu a0 a4 a1)
    cl683 a2 p0 a0 a3
  have cl688 : col 1 = 1 → col 15 ≠ 0 → col 38 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl187 a0 hu
    let p1 := of_not_ne (fun hu => cl62 a1 p0 hu)
    let p2 := fun hu => cl7 hu a0
    let p3 := fun hu => cl620 hu p0 p2
    let p4 := of_not_ne (fun hu => cl154 p3 a2 hu)
    cl332 p1 p4
  have cl689 : col 7 = 1 → col 8 ≠ 0 → col 28 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl247 a0 hu
    let p1 := of_not_ne (fun hu => cl46 hu p0 a3)
    let p2 := fun hu => cl33 a0 hu
    let p3 := fun hu => cl583 hu p2 a1 p0
    let p4 := of_not_ne (fun hu => cl114 hu a2 p3)
    cl291 p1 p4
  have cl690 : col 29 = 0 → col 40 = 1 → col 29 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl327 hu a0
    let p1 := fun hu => cl685 hu
    let p2 := fun hu => cl388 hu a1
    let p3 := fun hu => cl619 hu p1 p2
    let p4 := fun hu => cl688 hu p0 p3
    let p5 := of_not_ne (fun hu => cl687 p4 hu a0 a1 a3)
    let p6 := fun hu => cl367 hu a1
    let p7 := of_not_ne (fun hu => cl686 p5 hu p6)
    let p8 := fun hu => cl288 hu p7
    let p9 := fun hu => cl408 a0 hu
    let p10 := fun hu => cl258 hu p7
    let p11 := fun hu => cl319 p5 hu
    let p12 := fun hu => cl483 hu
    let p13 := fun hu => cl277 hu a1
    let p14 := of_not_ne (fun hu => cl38 p12 p13 hu)
    let p15 := fun hu => cl263 p14 hu
    let p16 := fun hu => cl689 hu p10 p11 p15
    let p17 := fun hu => cl510 hu p9 p16 p10 a2
    let p18 := of_not_ne (fun hu => cl42 p8 hu p17)
    let p19 := fun hu => cl322 p5 hu
    let p20 := fun hu => cl119 a0 hu
    let p21 := fun hu => cl638 p20 hu
    let p22 := of_not_ne (fun hu => cl134 hu p19 p21)
    let p23 := fun hu => cl360 hu p22
    let p24 := of_not_ne (fun hu => cl90 p23 p6 hu)
    let p25 := fun hu => cl359 p24 hu
    let p26 := of_not_ne (fun hu => cl94 p1 hu p25)
    cl280 p18 p26
  have cl691 : col 14 = 1 → col 40 = 1 → col 29 ≠ 2 → col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl367 hu a1
    let p1 := of_not_ne (fun hu => cl686 a0 hu p0)
    let p2 := fun hu => cl288 hu p1
    let p3 := fun hu => cl685 hu
    let p4 := fun hu => cl322 a0 hu
    let p5 := fun hu => cl639 hu
    let p6 := of_not_ne (fun hu => cl134 hu p4 p5)
    let p7 := fun hu => cl360 hu p6
    let p8 := of_not_ne (fun hu => cl90 p7 p0 hu)
    let p9 := fun hu => cl359 p8 hu
    let p10 := of_not_ne (fun hu => cl94 p3 hu p9)
    let p11 := fun hu => cl280 hu p10
    let p12 := fun hu => cl201 hu p6
    let p13 := fun hu => cl316 a0 hu
    let p14 := of_not_ne (fun hu => cl110 a4 p13 hu)
    let p15 := fun hu => cl200 hu p14
    let p16 := of_not_ne (fun hu => cl10 p12 hu p15)
    let p17 := fun hu => cl690 hu a1 a2 a4
    let p18 := of_not_ne (fun hu => cl118 p17 hu a2)
    let p19 := of_not_ne (fun hu => cl646 p16 a3 p18 hu)
    let p20 := fun hu => cl417 hu p19
    let p21 := fun hu => cl250 hu p18
    let p22 := fun hu => cl258 hu p1
    let p23 := fun hu => cl510 hu p20 p21 p22 a2
    cl42 p2 p11 p23
  have cl692 : col 39 = 0 → col 14 ≠ 1 → col 29 = 1 → col 32 ≠ 2 → col 19 ≠ 1 → col 6 ≠ 0 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl324 hu a0
    let p1 := of_not_ne (fun hu => cl58 p0 a1 hu)
    let p2 := fun hu => cl320 p1 hu
    let p3 := fun hu => cl258 hu a0
    let p4 := of_not_ne (fun hu => cl652 p2 hu a4 a5 p3 a2)
    let p5 := fun hu => cl399 p4 hu
    let p6 := fun hu => cl317 p1 hu
    let p7 := of_not_ne (fun hu => cl110 a6 hu p6)
    let p8 := fun hu => cl394 p7 hu
    cl130 p5 p8 a3
  have cl693 : col 27 = 1 → col 28 ≠ 1 → col 8 ≠ 0 → col 39 ≠ 0 → col 37 ≠ 1 → col 32 ≠ 2 → col 38 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl394 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu p0 a5)
    let p2 := fun hu => cl399 hu p1
    let p3 := of_not_ne (fun hu => cl114 p2 a1 hu)
    let p4 := fun hu => cl254 hu p3
    let p5 := of_not_ne (fun hu => cl34 a2 hu p4)
    let p6 := fun hu => cl397 a0 hu
    let p7 := fun hu => cl525 hu
    let p8 := of_not_ne (fun hu => cl170 hu p6 p7)
    let p9 := fun hu => cl420 hu p8
    let p10 := fun hu => cl681 a2 hu
    let p11 := of_not_ne (fun hu => cl618 a6 p9 hu a4 p10)
    let p12 := fun hu => cl290 p11 hu
    let p13 := of_not_ne (fun hu => cl158 a3 hu p12)
    cl259 p5 p13
  have cl694 : col 8 ≠ 0 → col 39 ≠ 0 → col 14 ≠ 1 → col 37 ≠ 1 → col 15 ≠ 1 → col 7 ≠ 1 → col 32 ≠ 2 → col 11 ≠ 2 → col 38 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl656 hu a0 a5 a7
    let p1 := fun hu => cl693 hu p0 a0 a1 a3 a6 a8
    let p2 := of_not_ne (fun hu => cl110 a9 p1 hu)
    let p3 := fun hu => cl317 hu p2
    let p4 := of_not_ne (fun hu => cl58 hu a2 p3)
    let p5 := fun hu => cl318 p4 hu
    let p6 := of_not_ne (fun hu => cl114 p5 p0 hu)
    let p7 := fun hu => cl254 hu p6
    let p8 := of_not_ne (fun hu => cl34 a0 hu p7)
    let p9 := fun hu => cl259 p8 hu
    let p10 := fun hu => cl639 hu
    let p11 := of_not_ne (fun hu => cl574 p2 a2 hu p10)
    let p12 := fun hu => cl183 hu p11
    let p13 := fun hu => cl620 hu a4 p12
    let p14 := fun hu => cl681 a0 hu
    let p15 := of_not_ne (fun hu => cl618 a8 p13 hu a3 p14)
    let p16 := fun hu => cl290 p15 hu
    cl158 a1 p9 p16
  have cl695 : col 40 = 1 → col 19 ≠ 1 → col 6 ≠ 0 → col 29 ≠ 2 → col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl685 hu
    let p1 := fun hu => cl388 hu a0
    let p2 := fun hu => cl619 hu p0 p1
    let p3 := fun hu => cl691 hu a0 a3 a4 a5
    let p4 := fun hu => cl690 hu a0 a3 a5
    let p5 := of_not_ne (fun hu => cl118 p4 hu a3)
    let p6 := fun hu => cl483 hu
    let p7 := fun hu => cl277 hu a0
    let p8 := of_not_ne (fun hu => cl38 p6 p7 hu)
    let p9 := fun hu => cl275 p8 hu
    let p10 := fun hu => cl692 hu p3 p5 p9 a1 a2 a5
    let p11 := fun hu => cl409 p5 hu
    let p12 := fun hu => cl328 hu p5
    let p13 := fun hu => cl250 hu p5
    let p14 := fun hu => cl263 p8 hu
    let p15 := of_not_ne (fun hu => cl694 hu p10 p3 p11 p12 p13 p9 p14 p2 a5)
    let p16 := fun hu => cl255 p15 hu
    let p17 := fun hu => cl403 p5 hu
    let p18 := of_not_ne (fun hu => cl126 p16 p17 hu)
    let p19 := fun hu => cl284 hu p18
    let p20 := of_not_ne (fun hu => cl618 p2 hu p19 p11 p0)
    let p21 := of_not_ne (fun hu => cl620 p20 p12 hu)
    let p22 := fun hu => cl183 p21 hu
    let p23 := fun hu => cl7 p21 hu
    cl673 p22 p23 a5 p3
  have cl696 : col 38 = 0 → col 15 ≠ 1 → col 14 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl620 a0 a1 hu)
    let p1 := fun hu => cl183 p0 hu
    let p2 := fun hu => cl330 hu a0
    let p3 := fun hu => cl155 a0 hu
    let p4 := fun hu => cl688 hu p2 p3
    cl673 p1 p4 a3 a2
  have cl697 : col 22 ≠ 2 → col 39 ≠ 0 → col 14 ≠ 1 → col 40 = 0 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl488 a3 a4 hu a0)
    let p1 := fun hu => cl321 hu p0
    let p2 := of_not_ne (fun hu => cl58 p1 a2 hu)
    let p3 := fun hu => cl366 hu a3
    let p4 := of_not_ne (fun hu => cl90 p3 hu a0)
    let p5 := fun hu => cl364 p4 hu
    let p6 := of_not_ne (fun hu => cl158 a1 p5 hu)
    cl326 p2 p6
  have cl698 : col 29 = 1 → col 38 ≠ 0 → col 31 ≠ 0 → col 38 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl403 a0 hu
    let p1 := of_not_ne (fun hu => cl126 a2 p0 hu)
    let p2 := fun hu => cl284 hu p1
    let p3 := fun hu => cl409 a0 hu
    let p4 := fun hu => cl685 hu
    cl618 a3 a1 p2 p3 p4
  have cl699 : col 29 = 0 → col 38 ≠ 1 → col 14 ≠ 1 → col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl327 hu a0
    let p1 := fun hu => cl688 hu p0 a1
    let p2 := fun hu => cl354 hu a0
    let p3 := fun hu => cl672 hu a3 p1 p2
    cl673 p3 p1 a4 a2
  have cl700 : col 39 ≠ 0 → col 14 ≠ 1 → col 40 = 0 → col 35 ≠ 0 → col 3 ≠ 1 → col 29 ≠ 2 → col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl163 a2 hu
    let p1 := fun hu => cl671 p0 hu
    let p2 := of_not_ne (fun hu => cl697 hu a0 a1 a2 a4)
    let p3 := fun hu => cl359 p2 hu
    let p4 := of_not_ne (fun hu => cl94 p1 hu p3)
    let p5 := fun hu => cl373 p4 hu
    let p6 := fun hu => cl699 hu p5 a1 a6 a7
    let p7 := of_not_ne (fun hu => cl118 p6 hu a5)
    let p8 := fun hu => cl328 hu p7
    let p9 := fun hu => cl696 hu p8 a1 a7
    let p10 := of_not_ne (fun hu => cl698 p7 p9 hu p5)
    let p11 := fun hu => cl255 hu p10
    let p12 := fun hu => cl409 p7 hu
    let p13 := fun hu => cl250 hu p7
    let p14 := fun hu => cl387 hu a2
    let p15 := fun hu => cl370 p4 hu
    let p16 := of_not_ne (fun hu => cl106 p14 p15 hu)
    let p17 := fun hu => cl386 p16 hu
    let p18 := fun hu => cl406 p7 hu
    let p19 := of_not_ne (fun hu => cl142 a3 p18 hu)
    let p20 := fun hu => cl296 hu p19
    cl694 p11 a0 a1 p12 p8 p13 p17 p20 p5 a7
  have cl701 : col 29 = 1 → col 39 = 0 → col 14 ≠ 1 → col 19 ≠ 1 → col 6 ≠ 0 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl483 hu
    let p1 := of_not_ne (fun hu => cl692 a1 a2 a0 hu a3 a4 a5)
    let p2 := fun hu => cl275 hu p1
    let p3 := of_not_ne (fun hu => cl38 p0 hu p2)
    let p4 := fun hu => cl258 hu a1
    let p5 := fun hu => cl324 hu a1
    let p6 := of_not_ne (fun hu => cl58 p5 a2 hu)
    let p7 := fun hu => cl320 p6 hu
    let p8 := of_not_ne (fun hu => cl450 a0 p4 p7 a4 hu a3)
    cl262 p3 p8
  have cl702 : col 14 ≠ 1 → col 3 = 2 → col 19 ≠ 1 → col 6 ≠ 0 → col 29 ≠ 2 → col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl695 hu a2 a3 a4 a5 a6
    let p1 := fun hu => cl215 a1 hu
    let p2 := of_not_ne (fun hu => cl162 hu p0 p1)
    let p3 := fun hu => cl206 a1 hu
    let p4 := of_not_ne (fun hu => cl78 hu a2 p3)
    let p5 := fun hu => cl348 p4 hu
    let p6 := fun hu => cl17 hu a1
    let p7 := of_not_ne (fun hu => cl700 hu a0 p2 p5 p6 a4 a5 a6)
    let p8 := fun hu => cl701 hu p7 a0 a2 a3 a6
    let p9 := of_not_ne (fun hu => cl118 hu p8 a4)
    let p10 := fun hu => cl408 p9 hu
    let p11 := of_not_ne (fun hu => cl699 p9 hu a0 a5 a6)
    let p12 := fun hu => cl418 hu p11
    let p13 := of_not_ne (fun hu => cl150 p10 p12 hu)
    let p14 := fun hu => cl288 hu p7
    let p15 := fun hu => cl258 hu p7
    let p16 := fun hu => cl324 hu p7
    let p17 := of_not_ne (fun hu => cl58 p16 a0 hu)
    let p18 := fun hu => cl320 p17 hu
    let p19 := of_not_ne (fun hu => cl451 p13 p8 p14 p15 p18 hu)
    let p20 := fun hu => cl292 p19 hu
    let p21 := of_not_ne (fun hu => cl114 hu p20 p18)
    let p22 := fun hu => cl399 p21 hu
    let p23 := fun hu => cl685 hu
    let p24 := of_not_ne (fun hu => cl619 p11 p23 hu)
    let p25 := fun hu => cl385 p24 hu
    let p26 := fun hu => cl483 hu
    let p27 := fun hu => cl262 hu p19
    let p28 := of_not_ne (fun hu => cl38 p26 p27 hu)
    let p29 := fun hu => cl275 p28 hu
    cl130 p22 p25 p29
  have cl703 : col 7 ≠ 1 → col 10 ≠ 0 → col 8 ≠ 0 → col 29 = 0 → col 1 ≠ 1 → col 26 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl676 hu a0 a6 a2 a1
    let p1 := fun hu => cl681 a2 hu
    let p2 := fun hu => cl408 a3 hu
    let p3 := fun hu => cl510 hu p2 a0 a2 a6
    let p4 := of_not_ne (fun hu => cl42 a1 hu p3)
    let p5 := fun hu => cl280 p4 hu
    let p6 := of_not_ne (fun hu => cl94 p1 p5 hu)
    let p7 := fun hu => cl371 p6 hu
    let p8 := of_not_ne (fun hu => cl106 a5 hu p7)
    let p9 := of_not_ne (fun hu => cl557 p8 p1 hu)
    let p10 := fun hu => cl155 hu p9
    let p11 := of_not_ne (fun hu => cl566 a3 hu p0 p10)
    cl580 p11 a4 p10
  have cl704 : col 7 = 1 → col 8 ≠ 0 → col 27 = 2 → col 28 ≠ 1 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl483 hu
    let p1 := of_not_ne (fun hu => cl689 a0 a1 a3 hu)
    let p2 := fun hu => cl263 hu p1
    let p3 := of_not_ne (fun hu => cl38 p0 hu p2)
    let p4 := fun hu => cl33 a0 hu
    let p5 := fun hu => cl247 a0 hu
    let p6 := fun hu => cl583 hu p4 a1 p5
    let p7 := of_not_ne (fun hu => cl530 a2 a4 hu p6)
    cl274 p3 p7
  have cl705 : col 38 = 1 → col 29 = 0 → col 1 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl418 hu a0
    let p1 := fun hu => cl155 hu a0
    let p2 := of_not_ne (fun hu => cl566 a1 hu p0 p1)
    cl580 p2 a2 p1
  have cl706 : col 29 = 0 → col 27 = 2 → col 14 = 1 → col 26 ≠ 0 → col 40 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl671 a4 hu
    let p1 := fun hu => cl322 a2 hu
    let p2 := fun hu => cl119 a0 hu
    let p3 := fun hu => cl638 p2 hu
    let p4 := of_not_ne (fun hu => cl134 hu p1 p3)
    let p5 := fun hu => cl201 hu p4
    let p6 := fun hu => cl200 hu a1
    let p7 := of_not_ne (fun hu => cl10 p5 hu p6)
    let p8 := fun hu => cl184 hu p7
    let p9 := fun hu => cl705 hu a0 p8
    let p10 := fun hu => cl557 hu p0 p9
    let p11 := of_not_ne (fun hu => cl106 a3 p10 hu)
    let p12 := of_not_ne (fun hu => cl556 p11 hu p0 a4)
    let p13 := fun hu => cl93 hu p12
    let p14 := of_not_ne (fun hu => cl686 a2 hu p13)
    let p15 := fun hu => cl288 hu p14
    let p16 := fun hu => cl258 hu p14
    let p17 := of_not_ne (fun hu => cl703 hu p15 p16 a0 p8 a3 a5)
    let p18 := fun hu => cl319 a2 hu
    let p19 := fun hu => cl59 hu a2
    cl704 p17 p16 a1 p18 p19
  have cl707 : col 3 = 2 → col 19 ≠ 1 → col 6 ≠ 0 → col 29 ≠ 2 → col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl685 hu
    let p1 := fun hu => cl695 hu a1 a2 a3 a4 a5
    let p2 := fun hu => cl215 a0 hu
    let p3 := of_not_ne (fun hu => cl162 hu p1 p2)
    let p4 := fun hu => cl387 hu p3
    let p5 := of_not_ne (fun hu => cl702 hu a0 a1 a2 a3 a4 a5)
    let p6 := fun hu => cl322 p5 hu
    let p7 := fun hu => cl212 a0 hu
    let p8 := of_not_ne (fun hu => cl134 hu p6 p7)
    let p9 := fun hu => cl201 hu p8
    let p10 := fun hu => cl316 p5 hu
    let p11 := of_not_ne (fun hu => cl110 a5 p10 hu)
    let p12 := fun hu => cl200 hu p11
    let p13 := of_not_ne (fun hu => cl10 p9 hu p12)
    let p14 := fun hu => cl706 hu p11 p5 p4 p1 a3
    let p15 := of_not_ne (fun hu => cl118 p14 hu a3)
    let p16 := of_not_ne (fun hu => cl646 p13 a4 p15 hu)
    let p17 := fun hu => cl155 p16 hu
    let p18 := fun hu => cl557 hu p0 p17
    let p19 := of_not_ne (fun hu => cl106 p4 p18 hu)
    let p20 := fun hu => cl371 hu p19
    let p21 := of_not_ne (fun hu => cl94 p0 hu p20)
    let p22 := fun hu => cl280 hu p21
    let p23 := fun hu => cl417 hu p16
    let p24 := fun hu => cl409 p15 hu
    let p25 := of_not_ne (fun hu => cl150 p23 p24 hu)
    let p26 := fun hu => cl287 hu p25
    let p27 := of_not_ne (fun hu => cl42 hu p22 p26)
    let p28 := of_not_ne (fun hu => cl556 p19 hu p0 p1)
    let p29 := fun hu => cl93 hu p28
    let p30 := of_not_ne (fun hu => cl686 p5 hu p29)
    cl288 p27 p30
  have cl708 : col 10 = 0 → col 38 ≠ 1 → col 29 = 1 → col 3 ≠ 2 → col 40 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl279 a0 hu
    let p2 := fun hu => cl44 a0 hu
    let p3 := fun hu => cl409 a2 hu
    let p4 := of_not_ne (fun hu => cl618 a1 hu p2 p3 p1)
    let p5 := fun hu => cl328 hu a2
    let p6 := of_not_ne (fun hu => cl696 p4 p5 hu a5)
    let p7 := fun hu => cl61 p6 hu
    let p8 := fun hu => cl288 a0 hu
    let p9 := of_not_ne (fun hu => cl558 p1 a1 hu p7 p8 a4 a3)
    let p10 := fun hu => cl384 p9 hu
    let p11 := fun hu => cl316 p6 hu
    let p12 := of_not_ne (fun hu => cl110 a5 p11 hu)
    let p13 := fun hu => cl395 p12 hu
    let p14 := of_not_ne (fun hu => cl130 p10 hu p13)
    let p15 := fun hu => cl274 hu p14
    let p16 := fun hu => cl387 p9 hu
    let p17 := of_not_ne (fun hu => cl162 p16 a4 hu)
    let p18 := fun hu => cl278 hu p17
    cl38 p0 p15 p18
  have cl709 : col 26 = 0 → col 40 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl384 a0 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl387 a0 hu
    let p3 := of_not_ne (fun hu => cl162 p2 a1 hu)
    let p4 := fun hu => cl278 hu p3
    let p5 := of_not_ne (fun hu => cl38 p1 hu p4)
    let p6 := fun hu => cl274 p5 hu
    let p7 := fun hu => cl390 a0 hu
    let p8 := fun hu => cl525 hu
    let p9 := of_not_ne (fun hu => cl170 p7 hu p8)
    let p10 := fun hu => cl397 hu p9
    let p11 := of_not_ne (fun hu => cl110 a2 p10 hu)
    let p12 := fun hu => cl395 p11 hu
    cl130 p0 p6 p12
  have cl710 : col 38 ≠ 1 → col 29 = 1 → col 19 ≠ 1 → col 6 ≠ 0 → col 29 ≠ 2 → col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl241 hu a1
    let p1 := of_not_ne (fun hu => cl26 a3 p0 hu)
    let p2 := fun hu => cl236 p1 hu
    let p3 := of_not_ne (fun hu => cl78 hu a2 p2)
    let p4 := fun hu => cl204 hu p3
    let p5 := fun hu => cl707 hu a2 a3 a4 a5 a6
    let p6 := of_not_ne (fun hu => cl14 p4 hu p5)
    let p7 := fun hu => cl208 p6 hu
    let p8 := of_not_ne (fun hu => cl86 hu p7 a5)
    let p9 := fun hu => cl195 hu p8
    let p10 := fun hu => cl695 hu a2 a3 a4 a5 a6
    let p11 := fun hu => cl708 hu a0 a1 p5 p10 a6
    let p12 := fun hu => cl685 hu
    let p13 := fun hu => cl709 hu p10 a6
    let p14 := fun hu => cl557 hu p12 a0
    let p15 := of_not_ne (fun hu => cl106 p13 p14 hu)
    let p16 := fun hu => cl371 hu p15
    let p17 := of_not_ne (fun hu => cl94 p12 hu p16)
    let p18 := fun hu => cl280 hu p17
    let p19 := of_not_ne (fun hu => cl42 p11 p18 hu)
    let p20 := fun hu => cl250 hu a1
    let p21 := fun hu => cl409 a1 hu
    let p22 := of_not_ne (fun hu => cl556 p15 hu p12 p10)
    let p23 := fun hu => cl365 p22 hu
    let p24 := fun hu => cl519 hu a4 p21 p11 p23
    let p25 := of_not_ne (fun hu => cl510 p19 hu p20 p24 a4)
    let p26 := fun hu => cl417 p25 hu
    let p27 := fun hu => cl646 hu a5 a1 p26
    let p28 := of_not_ne (fun hu => cl10 p9 p27 hu)
    let p29 := fun hu => cl328 hu a1
    let p30 := of_not_ne (fun hu => cl647 p28 hu p29 p26)
    let p31 := fun hu => cl348 p3 hu
    let p32 := fun hu => cl406 a1 hu
    let p33 := of_not_ne (fun hu => cl142 p31 p32 hu)
    let p34 := fun hu => cl296 hu p33
    let p35 := fun hu => cl656 hu p24 p20 p34
    let p36 := fun hu => cl386 p15 hu
    let p37 := of_not_ne (fun hu => cl693 p30 p35 p24 hu p21 p36 a0)
    let p38 := of_not_ne (fun hu => cl701 a1 p37 hu a2 a3 a6)
    let p39 := of_not_ne (fun hu => cl582 a1 hu p7 a3)
    let p40 := fun hu => cl191 hu p39
    let p41 := of_not_ne (fun hu => cl571 p27 hu p40 a4 p9 p5 a6 a2)
    cl61 p38 p41
  have cl711 : col 29 = 1 → col 19 ≠ 1 → col 6 ≠ 0 → col 29 ≠ 2 → col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl710 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl155 hu p0
    let p2 := fun hu => cl646 hu a4 a0 p1
    let p3 := fun hu => cl241 hu a0
    let p4 := of_not_ne (fun hu => cl26 a2 p3 hu)
    let p5 := fun hu => cl236 p4 hu
    let p6 := of_not_ne (fun hu => cl78 hu a1 p5)
    let p7 := fun hu => cl204 hu p6
    let p8 := fun hu => cl639 hu
    let p9 := fun hu => cl707 hu a1 a2 a3 a4 a5
    let p10 := of_not_ne (fun hu => cl532 p7 p8 p2 p9 hu)
    let p11 := fun hu => cl195 hu p10
    let p12 := of_not_ne (fun hu => cl10 p11 p2 hu)
    let p13 := fun hu => cl185 hu p12
    let p14 := of_not_ne (fun hu => cl571 p2 hu p13 a3 p11 p9 a5 a1)
    let p15 := fun hu => cl61 hu p14
    let p16 := fun hu => cl701 a0 hu p15 a1 a2 a5
    let p17 := of_not_ne (fun hu => cl14 p7 hu p9)
    let p18 := fun hu => cl211 p17 hu
    let p19 := of_not_ne (fun hu => cl134 hu p18 p8)
    let p20 := fun hu => cl321 hu p19
    let p21 := fun hu => cl685 hu
    let p22 := fun hu => cl373 hu p0
    let p23 := of_not_ne (fun hu => cl94 p21 p22 hu)
    let p24 := fun hu => cl359 hu p23
    let p25 := fun hu => cl460 hu p20 p18 p24
    let p26 := fun hu => cl326 p14 hu
    cl158 p16 p25 p26
  have cl712 : col 38 = 1 → col 29 ≠ 1 → col 3 ≠ 2 → col 19 ≠ 1 → col 6 ≠ 0 → col 29 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl118 hu a1 a5)
    let p1 := fun hu => cl408 p0 hu
    let p2 := fun hu => cl418 hu a0
    let p3 := of_not_ne (fun hu => cl150 p1 p2 hu)
    let p4 := fun hu => cl155 hu a0
    let p5 := of_not_ne (fun hu => cl566 p0 hu p2 p4)
    let p6 := of_not_ne (fun hu => cl580 p5 hu p4)
    let p7 := fun hu => cl184 p6 hu
    let p8 := fun hu => cl9 p6 hu
    let p9 := of_not_ne (fun hu => cl440 a4 hu p7 a5 a2 a3 p8)
    let p10 := fun hu => cl321 hu p9
    let p11 := fun hu => cl135 p9 hu
    let p12 := fun hu => cl609 hu a3 a2
    let p13 := fun hu => cl671 p12 hu
    let p14 := fun hu => cl373 hu a0
    let p15 := of_not_ne (fun hu => cl94 p13 p14 hu)
    let p16 := fun hu => cl359 hu p15
    let p17 := fun hu => cl460 hu p10 p11 p16
    let p18 := fun hu => cl201 hu p9
    let p19 := of_not_ne (fun hu => cl571 p7 hu p8 a5 p18 a2 a6 a3)
    let p20 := fun hu => cl326 p19 hu
    let p21 := of_not_ne (fun hu => cl158 hu p17 p20)
    let p22 := fun hu => cl288 hu p21
    let p23 := fun hu => cl258 hu p21
    let p24 := of_not_ne (fun hu => cl619 a0 p13 hu)
    let p25 := fun hu => cl385 p24 hu
    let p26 := fun hu => cl594 p18 p17 p7 hu p8 a5 a6 p12 p25 a3
    let p27 := of_not_ne (fun hu => cl451 p3 a1 p22 p23 p26 hu)
    let p28 := fun hu => cl292 p27 hu
    let p29 := of_not_ne (fun hu => cl114 hu p28 p26)
    let p30 := fun hu => cl399 p29 hu
    let p31 := fun hu => cl483 hu
    let p32 := fun hu => cl262 hu p27
    let p33 := of_not_ne (fun hu => cl38 p31 p32 hu)
    let p34 := fun hu => cl275 p33 hu
    cl130 p30 p25 p34
  have cl713 : col 19 ≠ 1 → col 6 ≠ 0 → col 27 ≠ 0 → col 29 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl711 hu a0 a1 a3 a4 a2
    let p1 := of_not_ne (fun hu => cl118 hu p0 a3)
    let p2 := fun hu => cl707 hu a0 a1 a3 a4 a2
    let p3 := fun hu => cl712 hu p0 p2 a0 a1 a3 a2
    let p4 := of_not_ne (fun hu => cl699 p1 p3 hu a4 a2)
    let p5 := fun hu => cl695 hu a0 a1 a3 a4 a2
    let p6 := fun hu => cl709 hu p5 a2
    let p7 := fun hu => cl706 p1 hu p4 p6 p5 a3
    let p8 := of_not_ne (fun hu => cl110 a2 hu p7)
    cl316 p4 p8
  have cl714 : col 14 = 1 → col 29 = 0 → col 29 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl316 a0 hu
    let p1 := of_not_ne (fun hu => cl110 a3 p0 hu)
    let p2 := fun hu => cl690 a1 hu a2 a3
    let p3 := fun hu => cl709 hu p2 a3
    cl706 a1 p1 a0 p3 p2 a2
  have cl715 : col 29 = 0 → col 19 = 1 → col 29 ≠ 2 → col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl408 a0 hu
    let p1 := fun hu => cl714 hu a0 a2 a4
    let p2 := of_not_ne (fun hu => cl699 a0 hu p1 a3 a4)
    let p3 := fun hu => cl418 hu p2
    let p4 := of_not_ne (fun hu => cl150 p0 p3 hu)
    let p5 := fun hu => cl119 a0 hu
    let p6 := fun hu => cl690 a0 hu a2 a4
    let p7 := fun hu => cl685 hu
    let p8 := fun hu => cl373 hu p2
    let p9 := of_not_ne (fun hu => cl94 p7 p8 hu)
    let p10 := fun hu => cl359 hu p9
    let p11 := of_not_ne (fun hu => cl605 a1 p6 p10 hu)
    let p12 := fun hu => cl321 hu p11
    let p13 := fun hu => cl135 p11 hu
    let p14 := fun hu => cl460 hu p12 p13 p10
    let p15 := of_not_ne (fun hu => cl58 p12 p1 hu)
    let p16 := fun hu => cl326 p15 hu
    let p17 := of_not_ne (fun hu => cl158 hu p14 p16)
    let p18 := fun hu => cl288 hu p17
    let p19 := fun hu => cl258 hu p17
    let p20 := fun hu => cl320 p15 hu
    let p21 := of_not_ne (fun hu => cl451 p4 p5 p18 p19 p20 hu)
    let p22 := fun hu => cl292 p21 hu
    let p23 := of_not_ne (fun hu => cl114 hu p22 p20)
    let p24 := fun hu => cl399 p23 hu
    let p25 := of_not_ne (fun hu => cl619 p2 p7 hu)
    let p26 := fun hu => cl385 p25 hu
    let p27 := fun hu => cl483 hu
    let p28 := fun hu => cl262 hu p21
    let p29 := of_not_ne (fun hu => cl38 p27 p28 hu)
    let p30 := fun hu => cl275 p29 hu
    cl130 p24 p26 p30
  have cl716 : col 24 = 2 → col 13 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl305 hu a0
    let p1 := fun hu => cl481 hu p0
    let p2 := of_not_ne (fun hu => cl54 hu p1 a1)
    let p3 := fun hu => cl430 hu
    let p4 := fun hu => cl335 hu a0
    let p5 := of_not_ne (fun hu => cl66 hu p3 p4)
    cl306 p2 p5
  have cl717 : col 38 = 1 → col 29 = 1 → col 19 = 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl685 hu
    let p1 := of_not_ne (fun hu => cl619 a0 p0 hu)
    let p2 := fun hu => cl385 p1 hu
    let p3 := fun hu => cl483 hu
    let p4 := fun hu => cl434 hu
    let p5 := fun hu => cl427 hu
    let p6 := fun hu => cl226 hu a2
    let p7 := of_not_ne (fun hu => cl22 p5 p6 hu)
    let p8 := fun hu => cl233 p7 hu
    let p9 := of_not_ne (fun hu => cl166 hu p4 p8)
    let p10 := fun hu => cl375 hu p9
    let p11 := fun hu => cl230 p7 hu
    let p12 := fun hu => cl487 hu p11
    let p13 := fun hu => cl716 hu p12
    let p14 := of_not_ne (fun hu => cl98 p10 hu p13)
    let p15 := fun hu => cl271 hu p14
    let p16 := of_not_ne (fun hu => cl38 p3 p15 hu)
    let p17 := fun hu => cl275 p16 hu
    let p18 := of_not_ne (fun hu => cl130 hu p2 p17)
    let p19 := fun hu => cl399 hu p18
    let p20 := fun hu => cl388 p1 hu
    let p21 := fun hu => cl373 hu a0
    let p22 := of_not_ne (fun hu => cl94 p0 p21 hu)
    let p23 := fun hu => cl359 hu p22
    let p24 := of_not_ne (fun hu => cl605 a2 p20 p23 hu)
    let p25 := fun hu => cl321 hu p24
    let p26 := fun hu => cl201 hu p24
    let p27 := fun hu => cl155 hu a0
    let p28 := fun hu => cl646 hu a3 a1 p27
    let p29 := of_not_ne (fun hu => cl10 p26 p28 hu)
    let p30 := fun hu => cl200 p29 hu
    let p31 := fun hu => cl468 hu p25 p2 p30
    let p32 := of_not_ne (fun hu => cl114 p19 hu p31)
    let p33 := fun hu => cl328 hu a1
    let p34 := of_not_ne (fun hu => cl647 p29 hu p33 p27)
    let p35 := fun hu => cl316 hu p34
    let p36 := fun hu => cl371 p22 hu
    let p37 := of_not_ne (fun hu => cl486 p16 hu p2 p36)
    let p38 := fun hu => cl205 hu a2
    let p39 := of_not_ne (fun hu => cl697 p23 hu p35 p37 p38)
    let p40 := fun hu => cl258 hu p39
    let p41 := fun hu => cl250 hu a1
    let p42 := fun hu => cl263 p16 hu
    cl656 p32 p40 p41 p42
  have cl718 : col 14 ≠ 1 → col 38 ≠ 1 → col 32 ≠ 2 → col 11 ≠ 2 → col 29 = 1 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl328 hu a4
    let p1 := fun hu => cl696 hu p0 a0 a5
    let p2 := of_not_ne (fun hu => cl698 a4 p1 hu a1)
    let p3 := fun hu => cl255 hu p2
    let p4 := fun hu => cl250 hu a4
    let p5 := fun hu => cl656 hu p3 p4 a3
    let p6 := fun hu => cl409 a4 hu
    let p7 := of_not_ne (fun hu => cl694 p3 hu a0 p6 p0 p4 a2 a3 a1 a5)
    let p8 := fun hu => cl324 hu p7
    let p9 := of_not_ne (fun hu => cl58 p8 a0 hu)
    let p10 := fun hu => cl320 p9 hu
    let p11 := of_not_ne (fun hu => cl114 hu p5 p10)
    let p12 := fun hu => cl399 p11 hu
    let p13 := fun hu => cl317 p9 hu
    let p14 := of_not_ne (fun hu => cl110 a5 hu p13)
    let p15 := fun hu => cl394 p14 hu
    cl130 p12 p15 a2
  have cl719 : col 19 = 1 → col 29 ≠ 2 → col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl715 hu a0 a1 a2 a3
    let p1 := of_not_ne (fun hu => cl118 p0 hu a1)
    let p2 := fun hu => cl717 hu p1 a0 a2
    let p3 := fun hu => cl483 hu
    let p4 := fun hu => cl434 hu
    let p5 := fun hu => cl427 hu
    let p6 := fun hu => cl226 hu a0
    let p7 := of_not_ne (fun hu => cl22 p5 p6 hu)
    let p8 := fun hu => cl233 p7 hu
    let p9 := of_not_ne (fun hu => cl166 hu p4 p8)
    let p10 := fun hu => cl375 hu p9
    let p11 := fun hu => cl230 p7 hu
    let p12 := fun hu => cl487 hu p11
    let p13 := fun hu => cl716 hu p12
    let p14 := of_not_ne (fun hu => cl98 p10 hu p13)
    let p15 := fun hu => cl271 hu p14
    let p16 := of_not_ne (fun hu => cl38 p3 p15 hu)
    let p17 := fun hu => cl275 p16 hu
    let p18 := fun hu => cl263 p16 hu
    let p19 := of_not_ne (fun hu => cl718 hu p2 p17 p18 p1 a3)
    let p20 := fun hu => cl691 p19 hu a1 a2 a3
    let p21 := fun hu => cl709 hu p20 a3
    let p22 := fun hu => cl685 hu
    let p23 := fun hu => cl557 hu p22 p2
    let p24 := of_not_ne (fun hu => cl106 p21 p23 hu)
    let p25 := of_not_ne (fun hu => cl556 p24 hu p22 p20)
    let p26 := fun hu => cl93 hu p25
    let p27 := of_not_ne (fun hu => cl686 p19 hu p26)
    let p28 := fun hu => cl288 hu p27
    let p29 := fun hu => cl371 hu p24
    let p30 := of_not_ne (fun hu => cl94 p22 hu p29)
    let p31 := fun hu => cl280 hu p30
    let p32 := fun hu => cl322 p19 hu
    let p33 := fun hu => cl639 hu
    let p34 := of_not_ne (fun hu => cl134 hu p32 p33)
    let p35 := fun hu => cl201 hu p34
    let p36 := fun hu => cl316 p19 hu
    let p37 := of_not_ne (fun hu => cl110 a3 p36 hu)
    let p38 := fun hu => cl200 hu p37
    let p39 := of_not_ne (fun hu => cl10 p35 hu p38)
    let p40 := of_not_ne (fun hu => cl646 p39 a2 p1 hu)
    let p41 := fun hu => cl417 hu p40
    let p42 := fun hu => cl250 hu p1
    let p43 := fun hu => cl258 hu p27
    let p44 := fun hu => cl510 hu p41 p42 p43 a1
    cl42 p28 p31 p44
  have cl720 : col 29 ≠ 2 → col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl719 hu a0 a1 a2
    let p1 := fun hu => cl564 hu p0
    cl713 p0 p1 a2 a0 a1
  have cl721 : col 11 = 1 → col 19 ≠ 1 → col 35 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl262 hu a0
    let p3 := of_not_ne (fun hu => cl38 p1 p2 hu)
    let p4 := of_not_ne (fun hu => cl549 p3 hu)
    let p5 := fun hu => cl229 hu p4
    let p6 := fun hu => cl295 a0 hu
    let p7 := of_not_ne (fun hu => cl142 hu p6 a2)
    let p8 := fun hu => cl348 hu p7
    let p9 := of_not_ne (fun hu => cl78 p8 a1 hu)
    let p10 := fun hu => cl227 hu p9
    cl22 p0 p5 p10
  have cl722 : col 8 ≠ 0 → col 11 ≠ 1 → col 27 = 2 → col 28 ≠ 1 → col 14 ≠ 0 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl583 hu a5 a0 a1
    let p2 := of_not_ne (fun hu => cl530 a2 a4 hu p1)
    let p3 := fun hu => cl274 hu p2
    let p4 := fun hu => cl704 hu a0 a2 a3 a4
    let p5 := of_not_ne (fun hu => cl30 hu p4 a5)
    let p6 := fun hu => cl246 p5 hu
    let p7 := of_not_ne (fun hu => cl46 p6 a1 hu)
    let p8 := fun hu => cl263 hu p7
    cl38 p0 p3 p8
  have cl723 : col 19 ≠ 1 → col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl564 hu a0
    let p1 := of_not_ne (fun hu => cl713 a0 p0 a2 hu a1)
    let p2 := fun hu => cl242 hu p1
    let p3 := of_not_ne (fun hu => cl26 p0 hu p2)
    let p4 := fun hu => cl238 p3 hu
    let p5 := of_not_ne (fun hu => cl86 hu p4 a1)
    let p6 := fun hu => cl195 hu p5
    let p7 := fun hu => cl351 hu p5
    let p8 := fun hu => cl356 hu p1
    let p9 := of_not_ne (fun hu => cl82 p7 hu p8)
    let p10 := fun hu => cl190 hu p9
    let p11 := of_not_ne (fun hu => cl673 p6 p10 a2 hu)
    let p12 := fun hu => cl407 p1 hu
    let p13 := fun hu => cl721 hu a0 p12
    let p14 := fun hu => cl599 hu p6 p10
    let p15 := of_not_ne (fun hu => cl110 a2 p14 hu)
    let p16 := fun hu => cl319 p11 hu
    let p17 := fun hu => cl59 hu p11
    let p18 := fun hu => cl251 hu p1
    let p19 := of_not_ne (fun hu => cl722 hu p13 p15 p16 p17 p18)
    let p20 := fun hu => cl258 p19 hu
    let p21 := of_not_ne (fun hu => cl686 p11 p20 hu)
    let p22 := fun hu => cl367 p21 hu
    let p23 := fun hu => cl709 hu p22 a2
    let p24 := fun hu => cl685 hu
    let p25 := fun hu => cl410 p1 hu
    let p26 := fun hu => cl639 hu
    let p27 := fun hu => cl255 p19 hu
    let p28 := of_not_ne (fun hu => cl575 p1 p26 a1 p20 p27 a2 hu p0)
    let p29 := fun hu => cl43 p28 hu
    let p30 := fun hu => cl447 hu p25 p29 p24
    let p31 := fun hu => cl557 hu p24 p30
    let p32 := fun hu => cl93 p21 hu
    let p33 := fun hu => cl556 hu p32 p24 p22
    cl106 p23 p31 p33
  have cl724 : col 14 = 1 → col 2 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl322 a0 hu
    let p1 := fun hu => cl639 hu
    let p2 := of_not_ne (fun hu => cl134 hu p0 p1)
    let p3 := fun hu => cl201 hu p2
    let p4 := fun hu => cl316 a0 hu
    let p5 := of_not_ne (fun hu => cl110 a2 p4 hu)
    let p6 := fun hu => cl200 hu p5
    cl10 p3 a1 p6
  have cl725 : col 27 = 2 → col 14 ≠ 1 → col 8 ≠ 0 → col 28 ≠ 1 → col 19 = 1 → col 37 ≠ 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl317 hu a0
    let p1 := of_not_ne (fun hu => cl58 hu a1 p0)
    let p2 := fun hu => cl324 p1 hu
    let p3 := fun hu => cl318 p1 hu
    let p4 := of_not_ne (fun hu => cl114 p3 a3 hu)
    let p5 := fun hu => cl254 hu p4
    let p6 := of_not_ne (fun hu => cl34 a2 hu p5)
    let p7 := fun hu => cl259 p6 hu
    let p8 := of_not_ne (fun hu => cl158 p2 p7 hu)
    let p9 := of_not_ne (fun hu => cl551 p8 hu a6 a2)
    let p10 := fun hu => cl681 a2 hu
    let p11 := fun hu => cl321 p1 hu
    let p12 := fun hu => cl639 hu
    let p13 := of_not_ne (fun hu => cl134 p11 hu p12)
    let p14 := of_not_ne (fun hu => cl645 p13 a3 p0 a2 hu)
    let p15 := fun hu => cl92 p14 hu
    let p16 := of_not_ne (fun hu => cl605 a4 hu p15 p11)
    let p17 := fun hu => cl388 hu p16
    let p18 := fun hu => cl619 hu p10 p17
    cl550 p9 p10 p18 a5
  have cl726 : col 21 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl723 hu a0 a1)
    let p1 := fun hu => cl235 hu p0
    let p2 := of_not_ne (fun hu => cl720 hu a0 a1)
    let p3 := fun hu => cl242 hu p2
    let p4 := of_not_ne (fun hu => cl26 hu p1 p3)
    let p5 := fun hu => cl237 p4 hu
    let p6 := of_not_ne (fun hu => cl86 p5 hu a0)
    let p7 := fun hu => cl196 hu p6
    let p8 := fun hu => cl724 hu p7 a1
    let p9 := fun hu => cl349 p0 hu
    let p10 := fun hu => cl407 p2 hu
    let p11 := of_not_ne (fun hu => cl142 hu p9 p10)
    let p12 := fun hu => cl294 hu p11
    let p13 := fun hu => cl483 hu
    let p14 := fun hu => cl434 hu
    let p15 := fun hu => cl427 hu
    let p16 := fun hu => cl226 hu p0
    let p17 := of_not_ne (fun hu => cl22 p15 p16 hu)
    let p18 := fun hu => cl233 p17 hu
    let p19 := of_not_ne (fun hu => cl166 hu p14 p18)
    let p20 := fun hu => cl375 hu p19
    let p21 := fun hu => cl230 p17 hu
    let p22 := fun hu => cl487 hu p21
    let p23 := fun hu => cl716 hu p22
    let p24 := of_not_ne (fun hu => cl98 p20 hu p23)
    let p25 := fun hu => cl271 hu p24
    let p26 := of_not_ne (fun hu => cl38 p13 p25 hu)
    let p27 := fun hu => cl263 p26 hu
    let p28 := of_not_ne (fun hu => cl46 p12 hu p27)
    let p29 := fun hu => cl247 hu p28
    let p30 := fun hu => cl251 hu p2
    let p31 := of_not_ne (fun hu => cl30 hu p29 p30)
    let p32 := fun hu => cl243 p31 hu
    let p33 := fun hu => cl292 p28 hu
    let p34 := fun hu => cl410 p2 hu
    let p35 := fun hu => cl404 p2 hu
    let p36 := fun hu => cl725 hu p8 p32 p33 p0 p34 p35
    let p37 := of_not_ne (fun hu => cl110 a1 hu p36)
    let p38 := fun hu => cl394 p37 hu
    let p39 := fun hu => cl275 p26 hu
    let p40 := of_not_ne (fun hu => cl130 hu p38 p39)
    let p41 := fun hu => cl399 hu p40
    let p42 := of_not_ne (fun hu => cl114 p41 p33 hu)
    let p43 := of_not_ne (fun hu => cl468 p42 hu p38 p36)
    let p44 := fun hu => cl324 p43 hu
    let p45 := fun hu => cl254 hu p42
    let p46 := of_not_ne (fun hu => cl34 p32 hu p45)
    let p47 := fun hu => cl259 p46 hu
    let p48 := of_not_ne (fun hu => cl158 p44 p47 hu)
    let p49 := of_not_ne (fun hu => cl551 p48 hu p35 p32)
    let p50 := fun hu => cl685 hu
    let p51 := of_not_ne (fun hu => cl550 p49 p50 hu p34)
    let p52 := fun hu => cl120 hu p2
    let p53 := fun hu => cl365 hu p48
    let p54 := fun hu => cl356 hu p2
    let p55 := fun hu => cl321 p43 hu
    let p56 := of_not_ne (fun hu => cl604 p28 p52 hu p53 p54 p55)
    let p57 := fun hu => cl388 hu p56
    cl619 p51 p50 p57
  have cl727 : col 19 = 1 → col 29 = 2 → col 40 ≠ 0 → col 32 ≠ 1 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl434 hu
    let p2 := fun hu => cl427 hu
    let p3 := fun hu => cl226 hu a0
    let p4 := of_not_ne (fun hu => cl22 p2 p3 hu)
    let p5 := fun hu => cl233 p4 hu
    let p6 := of_not_ne (fun hu => cl166 hu p1 p5)
    let p7 := fun hu => cl375 hu p6
    let p8 := fun hu => cl230 p4 hu
    let p9 := fun hu => cl487 hu p8
    let p10 := fun hu => cl716 hu p9
    let p11 := of_not_ne (fun hu => cl98 p7 hu p10)
    let p12 := fun hu => cl271 hu p11
    let p13 := of_not_ne (fun hu => cl38 p0 p12 hu)
    let p14 := fun hu => cl275 p13 hu
    let p15 := of_not_ne (fun hu => cl130 hu a3 p14)
    let p16 := fun hu => cl399 hu p15
    let p17 := fun hu => cl349 a0 hu
    let p18 := fun hu => cl407 a1 hu
    let p19 := of_not_ne (fun hu => cl142 hu p17 p18)
    let p20 := fun hu => cl294 hu p19
    let p21 := fun hu => cl263 p13 hu
    let p22 := of_not_ne (fun hu => cl46 p20 hu p21)
    let p23 := fun hu => cl292 p22 hu
    let p24 := of_not_ne (fun hu => cl114 p16 p23 hu)
    let p25 := of_not_ne (fun hu => cl468 p24 hu a3 a4)
    let p26 := fun hu => cl324 p25 hu
    let p27 := fun hu => cl247 hu p22
    let p28 := fun hu => cl251 hu a1
    let p29 := of_not_ne (fun hu => cl30 hu p27 p28)
    let p30 := fun hu => cl243 p29 hu
    let p31 := fun hu => cl254 hu p24
    let p32 := of_not_ne (fun hu => cl34 p30 hu p31)
    let p33 := fun hu => cl259 p32 hu
    let p34 := fun hu => cl684 a1 hu
    let p35 := of_not_ne (fun hu => cl486 p13 a2 a3 hu)
    let p36 := fun hu => cl371 hu p35
    let p37 := of_not_ne (fun hu => cl94 p34 hu p36)
    let p38 := fun hu => cl280 hu p37
    let p39 := fun hu => cl404 a1 hu
    let p40 := fun hu => cl551 hu p38 p39 p30
    cl158 p26 p33 p40
  have cl728 : col 29 = 2 → col 26 ≠ 0 → col 32 ≠ 1 → col 2 ≠ 1 → col 27 ≠ 2 → col 14 ≠ 1 → col 21 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl410 a0 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl121 hu a0
    let p3 := fun hu => cl638 p2 hu
    let p4 := of_not_ne (fun hu => cl506 a6 a3 hu p3)
    let p5 := fun hu => cl213 p4 hu
    let p6 := fun hu => cl727 hu a0 p5 a2 a4
    let p7 := fun hu => cl209 hu a6
    let p8 := fun hu => cl609 hu p6 p7
    let p9 := of_not_ne (fun hu => cl162 p5 p8 hu)
    let p10 := fun hu => cl278 hu p9
    let p11 := of_not_ne (fun hu => cl38 p1 hu p10)
    let p12 := fun hu => cl684 a0 hu
    let p13 := fun hu => cl197 hu a6
    let p14 := of_not_ne (fun hu => cl10 hu a3 p13)
    let p15 := fun hu => cl201 p14 hu
    let p16 := fun hu => cl368 hu p9
    let p17 := fun hu => cl454 hu p15 a5 p16
    let p18 := fun hu => cl88 hu a6
    let p19 := of_not_ne (fun hu => cl563 p12 a1 hu p0 p17 p8 a2 p7 p18)
    let p20 := fun hu => cl286 p19 hu
    let p21 := fun hu => cl198 p14 hu
    let p22 := of_not_ne (fun hu => cl110 p21 hu a4)
    let p23 := of_not_ne (fun hu => cl134 p15 hu p3)
    let p24 := fun hu => cl361 hu p23
    let p25 := of_not_ne (fun hu => cl545 p22 hu p8 p24 p7 p18)
    let p26 := fun hu => cl331 hu p25
    let p27 := fun hu => cl283 p19 hu
    let p28 := fun hu => cl404 a0 hu
    let p29 := of_not_ne (fun hu => cl126 hu p27 p28)
    let p30 := fun hu => cl255 hu p29
    let p31 := of_not_ne (fun hu => cl537 p0 p11 p20 p26 hu p30 p7 p18)
    let p32 := fun hu => cl251 hu a0
    let p33 := fun hu => cl407 a0 hu
    let p34 := fun hu => cl721 hu p6 p33
    cl583 p31 p32 p30 p34
  have cl729 : col 19 ≠ 1 → col 29 ≠ 2 → col 27 = 1 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl397 a2 hu
    let p1 := fun hu => cl525 hu
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl390 hu p2
    let p4 := fun hu => cl564 hu a0
    let p5 := of_not_ne (fun hu => cl713 a0 p4 a3 a1 hu)
    let p6 := fun hu => cl353 hu p5
    let p7 := fun hu => cl89 hu p5
    let p8 := fun hu => cl582 hu p6 p7 p4
    let p9 := fun hu => cl209 hu p5
    let p10 := fun hu => cl712 hu p8 p9 a0 p4 a1 a3
    let p11 := fun hu => cl685 hu
    let p12 := fun hu => cl639 hu
    let p13 := fun hu => cl316 hu a2
    let p14 := fun hu => cl199 hu a2
    let p15 := fun hu => cl609 hu a0 p9
    let p16 := fun hu => cl527 p5 p12 p13 p14 hu p15
    let p17 := fun hu => cl394 a2 hu
    let p18 := fun hu => cl88 hu p5
    cl561 p3 p10 p11 p16 p15 p17 p9 p18
  have cl730 : col 27 ≠ 2 → col 14 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl434 hu
    let p2 := fun hu => cl427 hu
    let p3 := of_not_ne (fun hu => cl110 a2 hu a0)
    let p4 := fun hu => cl397 p3 hu
    let p5 := fun hu => cl525 hu
    let p6 := of_not_ne (fun hu => cl170 hu p4 p5)
    let p7 := fun hu => cl390 hu p6
    let p8 := fun hu => cl394 p3 hu
    let p9 := fun hu => cl199 hu p3
    let p10 := of_not_ne (fun hu => cl726 hu a2)
    let p11 := fun hu => cl728 hu p7 p8 p9 a0 a1 p10
    let p12 := of_not_ne (fun hu => cl729 hu p11 p3 a2)
    let p13 := fun hu => cl226 hu p12
    let p14 := of_not_ne (fun hu => cl22 p2 p13 hu)
    let p15 := fun hu => cl233 p14 hu
    let p16 := of_not_ne (fun hu => cl166 hu p1 p15)
    let p17 := fun hu => cl375 hu p16
    let p18 := fun hu => cl230 p14 hu
    let p19 := fun hu => cl487 hu p18
    let p20 := fun hu => cl716 hu p19
    let p21 := of_not_ne (fun hu => cl98 p17 hu p20)
    let p22 := fun hu => cl271 hu p21
    let p23 := of_not_ne (fun hu => cl38 p0 p22 hu)
    let p24 := fun hu => cl275 p23 hu
    let p25 := fun hu => cl263 p23 hu
    let p26 := fun hu => cl235 hu p12
    let p27 := fun hu => cl239 hu p10
    let p28 := of_not_ne (fun hu => cl26 hu p26 p27)
    let p29 := fun hu => cl240 p28 hu
    let p30 := of_not_ne (fun hu => cl118 p29 hu p11)
    let p31 := of_not_ne (fun hu => cl718 a1 hu p24 p25 p30 a2)
    let p32 := fun hu => cl685 hu
    let p33 := fun hu => cl639 hu
    let p34 := of_not_ne (fun hu => cl506 p10 p9 hu p33)
    let p35 := fun hu => cl213 p34 hu
    let p36 := of_not_ne (fun hu => cl486 p23 p35 p8 hu)
    let p37 := fun hu => cl109 hu p36
    cl619 p31 p32 p37
  have cl732 : col 5 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl22 hu a0 a1)
    cl427 p0
  have cl733 : col 9 ≠ 2 → col 9 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl38 hu a1 a0)
    cl483 p0
  have cl737 : col 23 ≠ 1 → col 23 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl94 hu a0 a1)
    cl685 p0
  have cl739 : col 33 ≠ 1 → col 33 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl134 a1 a0 hu)
    cl639 p0
  have cl741 : col 41 ≠ 0 → col 41 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl166 a0 hu a1)
    cl434 p0
  have cl742 : col 42 ≠ 0 → col 42 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl170 a0 a1 hu)
    cl525 p0
  have cl743 : col 10 ≠ 1 → col 38 = 1 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl447 a1 a2 a0 hu)
    cl685 p0
  have cl744 : col 3 ≠ 0 → col 2 ≠ 1 → col 21 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl506 a2 a1 a0 hu)
    cl639 p0
  have cl745 : col 39 = 0 → col 40 ≠ 1 → col 14 ≠ 1 → col 2 ≠ 1 → col 21 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl527 a4 hu a2 a3 a0 a1)
    cl639 p0
  have cl747 : col 10 = 1 → col 38 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl550 a0 hu a1 a2)
    cl685 p0
  have cl748 : col 26 = 2 → col 22 ≠ 2 → col 40 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl556 a0 a1 hu a2)
    cl671 a2 p0
  have cl750 : col 40 ≠ 1 → col 26 ≠ 0 → col 38 ≠ 1 → col 14 ≠ 2 → col 3 ≠ 2 → col 39 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl558 hu a2 a1 a3 a5 a0 a4)
    cl671 a0 p0
  have cl753 : col 27 = 2 → col 2 ≠ 0 → col 14 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl574 a0 a2 a1 hu)
    cl639 p0
  have cl756 : col 38 = 1 → col 26 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl619 a0 hu a1)
    cl685 p0
  have cl757 : col 39 = 0 → col 22 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl258 hu a0
    let p1 := of_not_ne (fun hu => cl625 a0 a2 hu a1)
    cl681 p0 p1
  have cl758 : col 19 = 1 → col 29 ≠ 2 → col 14 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl730 hu a2 a3)
    let p1 := fun hu => cl395 p0 hu
    let p2 := fun hu => cl226 hu a0
    let p3 := of_not_ne (fun hu => cl732 p2 hu)
    let p4 := fun hu => cl233 p3 hu
    let p5 := of_not_ne (fun hu => cl741 hu p4)
    let p6 := fun hu => cl375 hu p5
    let p7 := fun hu => cl230 p3 hu
    let p8 := fun hu => cl487 hu p7
    let p9 := fun hu => cl716 hu p8
    let p10 := of_not_ne (fun hu => cl98 p6 hu p9)
    let p11 := fun hu => cl271 hu p10
    let p12 := of_not_ne (fun hu => cl733 hu p11)
    let p13 := fun hu => cl263 p12 hu
    let p14 := fun hu => cl235 hu a0
    let p15 := of_not_ne (fun hu => cl726 hu a3)
    let p16 := fun hu => cl239 hu p15
    let p17 := of_not_ne (fun hu => cl26 hu p14 p16)
    let p18 := fun hu => cl240 p17 hu
    let p19 := of_not_ne (fun hu => cl118 p18 hu a1)
    let p20 := of_not_ne (fun hu => cl718 a2 hu p1 p13 p19 a3)
    let p21 := of_not_ne (fun hu => cl756 p20 hu)
    let p22 := of_not_ne (fun hu => cl648 p15 p14 hu)
    let p23 := fun hu => cl213 p22 hu
    let p24 := fun hu => cl278 p12 hu
    let p25 := of_not_ne (fun hu => cl162 p23 hu p24)
    cl388 p21 p25
  have cl759 : col 29 ≠ 2 → col 14 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl758 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl726 hu a2)
    let p2 := fun hu => cl209 hu p1
    let p3 := fun hu => cl609 hu p0 p2
    let p4 := fun hu => cl709 hu p3 a2
    let p5 := fun hu => cl353 hu p1
    let p6 := fun hu => cl89 hu p1
    let p7 := fun hu => cl564 hu p0
    let p8 := fun hu => cl582 hu p5 p6 p7
    let p9 := fun hu => cl712 hu p8 p2 p0 p7 a0 a2
    let p10 := of_not_ne (fun hu => cl730 hu a1 a2)
    let p11 := fun hu => cl317 hu p10
    let p12 := of_not_ne (fun hu => cl753 p10 hu a1)
    let p13 := fun hu => cl11 p12 hu
    let p14 := fun hu => cl745 hu p3 a1 p13 p1
    cl750 p3 p4 p9 p11 p2 p14
  have cl760 : col 19 ≠ 1 → col 14 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl759 hu a1 a2)
    let p1 := fun hu => cl410 p0 hu
    let p2 := of_not_ne (fun hu => cl730 hu a1 a2)
    let p3 := of_not_ne (fun hu => cl753 p2 hu a1)
    let p4 := fun hu => cl11 p3 hu
    let p5 := of_not_ne (fun hu => cl723 a0 hu a2)
    let p6 := of_not_ne (fun hu => cl744 hu p4 p5)
    let p7 := fun hu => cl213 p6 hu
    let p8 := fun hu => cl209 hu p5
    let p9 := fun hu => cl609 hu a0 p8
    let p10 := fun hu => cl709 hu p9 a2
    let p11 := fun hu => cl317 hu p2
    let p12 := fun hu => cl745 hu p9 a1 p4 p5
    let p13 := of_not_ne (fun hu => cl750 p9 p10 hu p11 p8 p12)
    let p14 := of_not_ne (fun hu => cl756 p13 hu)
    let p15 := fun hu => cl385 p14 hu
    let p16 := fun hu => cl109 p14 hu
    let p17 := fun hu => cl486 hu p7 p15 p16
    let p18 := of_not_ne (fun hu => cl733 p17 hu)
    let p19 := fun hu => cl418 hu p13
    let p20 := fun hu => cl331 hu p13
    let p21 := of_not_ne (fun hu => cl743 hu p13 p1)
    let p22 := fun hu => cl283 p21 hu
    let p23 := fun hu => cl404 p0 hu
    let p24 := of_not_ne (fun hu => cl126 hu p22 p23)
    let p25 := fun hu => cl255 hu p24
    let p26 := fun hu => cl88 hu p5
    let p27 := of_not_ne (fun hu => cl537 p1 p18 p19 p20 hu p25 p8 p26)
    let p28 := fun hu => cl251 hu p0
    let p29 := fun hu => cl407 p0 hu
    let p30 := fun hu => cl721 hu a0 p29
    cl583 p27 p28 p25 p30
  have cl761 : col 14 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl760 hu a0 a1)
    let p1 := fun hu => cl349 p0 hu
    let p2 := of_not_ne (fun hu => cl759 hu a0 a1)
    let p3 := fun hu => cl407 p2 hu
    let p4 := of_not_ne (fun hu => cl142 hu p1 p3)
    let p5 := fun hu => cl294 hu p4
    let p6 := fun hu => cl226 hu p0
    let p7 := of_not_ne (fun hu => cl732 p6 hu)
    let p8 := fun hu => cl233 p7 hu
    let p9 := of_not_ne (fun hu => cl741 hu p8)
    let p10 := fun hu => cl375 hu p9
    let p11 := fun hu => cl230 p7 hu
    let p12 := fun hu => cl487 hu p11
    let p13 := fun hu => cl716 hu p12
    let p14 := of_not_ne (fun hu => cl98 p10 hu p13)
    let p15 := fun hu => cl271 hu p14
    let p16 := of_not_ne (fun hu => cl733 hu p15)
    let p17 := fun hu => cl263 p16 hu
    let p18 := of_not_ne (fun hu => cl46 p5 hu p17)
    let p19 := fun hu => cl247 hu p18
    let p20 := fun hu => cl251 hu p2
    let p21 := of_not_ne (fun hu => cl30 hu p19 p20)
    let p22 := of_not_ne (fun hu => cl730 hu a0 a1)
    let p23 := fun hu => cl292 p18 hu
    let p24 := fun hu => cl410 p2 hu
    let p25 := fun hu => cl404 p2 hu
    let p26 := of_not_ne (fun hu => cl725 p22 a0 hu p23 p0 p24 p25)
    cl243 p21 p26
  have cl762 : col 29 = 2 → col 27 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl761 hu a1)
    let p1 := fun hu => cl322 p0 hu
    let p2 := of_not_ne (fun hu => cl739 p1 hu)
    let p3 := fun hu => cl210 hu p2
    let p4 := of_not_ne (fun hu => cl726 hu a1)
    let p5 := fun hu => cl209 hu p4
    let p6 := of_not_ne (fun hu => cl14 p3 hu p5)
    let p7 := fun hu => cl205 p6 hu
    let p8 := fun hu => cl407 a0 hu
    let p9 := fun hu => cl721 hu p7 p8
    let p10 := fun hu => cl316 p0 hu
    let p11 := of_not_ne (fun hu => cl110 a1 p10 hu)
    let p12 := fun hu => cl319 p0 hu
    let p13 := fun hu => cl59 hu p0
    let p14 := fun hu => cl251 hu a0
    let p15 := of_not_ne (fun hu => cl722 hu p9 p11 p12 p13 p14)
    let p16 := fun hu => cl252 p15 hu
    let p17 := of_not_ne (fun hu => cl114 p16 p12 hu)
    let p18 := fun hu => cl255 p15 hu
    let p19 := fun hu => cl404 a0 hu
    let p20 := of_not_ne (fun hu => cl126 p18 hu p19)
    let p21 := fun hu => cl283 hu p20
    let p22 := fun hu => cl410 a0 hu
    let p23 := fun hu => cl258 p15 hu
    let p24 := fun hu => cl214 p6 hu
    let p25 := fun hu => cl709 hu p24 a1
    let p26 := fun hu => cl61 p0 hu
    let p27 := of_not_ne (fun hu => cl750 p24 p25 hu p26 p5 p23)
    let p28 := of_not_ne (fun hu => cl756 p27 hu)
    let p29 := fun hu => cl385 p28 hu
    cl560 p17 p21 p22 p23 p24 p29 p5
  have cl763 : col 27 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl726 hu a0)
    let p1 := of_not_ne (fun hu => cl761 hu a0)
    let p2 := fun hu => cl762 hu a0
    let p3 := fun hu => cl714 p1 hu p2 a0
    let p4 := of_not_ne (fun hu => cl118 p3 hu p2)
    let p5 := fun hu => cl241 hu p4
    let p6 := fun hu => cl322 p1 hu
    let p7 := of_not_ne (fun hu => cl739 p6 hu)
    let p8 := fun hu => cl210 hu p7
    cl648 p0 p5 p8
  have cl764 : col 27 = 1 → False := fun a0 =>
    let p0 := fun hu => cl316 hu a0
    let p1 := fun hu => cl111 hu a0
    cl761 p0 p1
  have cl765 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl112 hu a0
    cl763 p0
  have cl766 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl11 a0 hu
    let p1 := fun hu => cl198 a0 hu
    let p2 := fun hu => cl724 hu p0 p1
    cl761 p2 p1
  have cl767 : col 14 = 0 → False := fun a0 =>
    let p0 := fun hu => cl59 a0 hu
    let p1 := fun hu => cl315 a0 hu
    cl761 p0 p1
  have cl768 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl393 hu a0
    cl763 p0
  have cl769 : col 42 = 0 → False := fun a0 =>
    let p0 := fun hu => cl396 hu a0
    cl763 p0
  have cl771 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl193 a0 hu
    let p1 := of_not_ne (fun hu => cl742 hu p0)
    cl769 p1
  have cl772 : col 26 = 1 → False := fun a0 =>
    let p0 := fun hu => cl391 a0 hu
    let p1 := of_not_ne (fun hu => cl742 hu p0)
    cl769 p1
  have cl773 : col 38 = 1 → False := fun a0 =>
    let p0 := fun hu => cl421 a0 hu
    let p1 := of_not_ne (fun hu => cl742 hu p0)
    cl769 p1
  have cl774 : col 28 = 2 → col 39 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl772 hu
    let p1 := fun hu => cl767 hu
    let p2 := fun hu => cl320 hu a0
    let p3 := of_not_ne (fun hu => cl58 p1 hu p2)
    let p4 := of_not_ne (fun hu => cl686 p3 a1 hu)
    let p5 := fun hu => cl93 p4 hu
    let p6 := fun hu => cl367 p4 hu
    let p7 := fun hu => cl748 hu p5 p6
    let p8 := of_not_ne (fun hu => cl106 hu p0 p7)
    let p9 := fun hu => cl768 hu
    let p10 := fun hu => cl401 a0 hu
    let p11 := of_not_ne (fun hu => cl130 p9 hu p10)
    let p12 := fun hu => cl274 hu p11
    let p13 := of_not_ne (fun hu => cl733 hu p12)
    let p14 := fun hu => cl278 p13 hu
    let p15 := of_not_ne (fun hu => cl162 hu p6 p14)
    cl387 p8 p15
  have cl775 : col 8 = 0 → col 19 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl564 hu a1
    let p1 := of_not_ne (fun hu => cl763 hu)
    let p2 := fun hu => cl252 a0 hu
    let p3 := fun hu => cl258 a0 hu
    let p4 := fun hu => cl774 hu p3
    let p5 := of_not_ne (fun hu => cl114 p2 hu p4)
    let p6 := fun hu => cl319 hu p5
    let p7 := of_not_ne (fun hu => cl662 p1 p6 p2 hu)
    let p8 := fun hu => cl275 hu p7
    let p9 := of_not_ne (fun hu => cl733 p8 hu)
    let p10 := fun hu => cl277 p9 hu
    let p11 := fun hu => cl400 p5 hu
    let p12 := of_not_ne (fun hu => cl437 p1 p2 p11 hu)
    let p13 := fun hu => cl326 p12 hu
    let p14 := of_not_ne (fun hu => cl158 p3 hu p13)
    let p15 := of_not_ne (fun hu => cl546 p1 hu p10 p11 p14)
    let p16 := fun hu => cl13 hu p15
    let p17 := fun hu => cl772 hu
    let p18 := fun hu => cl386 hu p7
    let p19 := of_not_ne (fun hu => cl106 hu p17 p18)
    let p20 := fun hu => cl387 p19 hu
    let p21 := of_not_ne (fun hu => cl162 p20 p10 hu)
    let p22 := fun hu => cl215 hu p21
    let p23 := fun hu => cl185 hu p15
    let p24 := of_not_ne (fun hu => cl440 p0 hu p16 a2 p22 a1 p23)
    let p25 := fun hu => cl767 hu
    let p26 := fun hu => cl368 hu p21
    let p27 := of_not_ne (fun hu => cl460 p14 p25 hu p26)
    cl135 p24 p27
  have cl776 : col 28 = 1 → col 11 ≠ 1 → col 19 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl564 hu a2
    let p1 := fun hu => cl772 hu
    let p2 := fun hu => cl768 hu
    let p3 := fun hu => cl400 a0 hu
    let p4 := of_not_ne (fun hu => cl130 p2 p3 hu)
    let p5 := fun hu => cl386 hu p4
    let p6 := of_not_ne (fun hu => cl106 hu p1 p5)
    let p7 := fun hu => cl387 p6 hu
    let p8 := fun hu => cl275 hu p4
    let p9 := of_not_ne (fun hu => cl733 p8 hu)
    let p10 := fun hu => cl277 p9 hu
    let p11 := of_not_ne (fun hu => cl162 p7 p10 hu)
    let p12 := fun hu => cl368 hu p11
    let p13 := fun hu => cl775 hu a2 a3
    let p14 := fun hu => cl117 a0 hu
    let p15 := fun hu => cl450 hu p13 p14 p0 a1 a2
    let p16 := of_not_ne (fun hu => cl118 hu p15 a3)
    let p17 := fun hu => cl402 p16 hu
    let p18 := fun hu => cl253 hu a0
    let p19 := of_not_ne (fun hu => cl34 p13 p18 hu)
    let p20 := fun hu => cl257 p19 hu
    let p21 := of_not_ne (fun hu => cl126 p17 hu p20)
    let p22 := fun hu => cl283 hu p21
    let p23 := fun hu => cl757 hu p12 p22
    let p24 := fun hu => cl260 p19 hu
    let p25 := of_not_ne (fun hu => cl158 p23 hu p24)
    let p26 := fun hu => cl767 hu
    let p27 := of_not_ne (fun hu => cl460 p25 p26 hu p12)
    let p28 := fun hu => cl135 hu p27
    let p29 := fun hu => cl319 hu a0
    let p30 := of_not_ne (fun hu => cl759 a3 p29 hu)
    let p31 := of_not_ne (fun hu => cl546 p30 hu p10 p3 p25)
    let p32 := fun hu => cl13 hu p31
    let p33 := fun hu => cl215 hu p11
    let p34 := fun hu => cl185 hu p31
    cl440 p0 p28 p32 a3 p33 a2 p34
  have cl777 : col 40 = 2 → col 40 ≠ 1 → col 11 ≠ 1 → col 19 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl564 hu a3
    let p1 := fun hu => cl368 hu a0
    let p2 := fun hu => cl775 hu a3 a4
    let p3 := fun hu => cl767 hu
    let p4 := fun hu => cl278 hu a0
    let p5 := of_not_ne (fun hu => cl733 p4 hu)
    let p6 := fun hu => cl274 p5 hu
    let p7 := fun hu => cl765 hu
    let p8 := fun hu => cl468 hu p3 p6 p7
    let p9 := fun hu => cl450 hu p2 p8 p0 a2 a3
    let p10 := of_not_ne (fun hu => cl118 hu p9 a4)
    let p11 := fun hu => cl402 p10 hu
    let p12 := fun hu => cl249 hu p10
    let p13 := fun hu => cl472 hu p12 p8 a2
    let p14 := of_not_ne (fun hu => cl34 p2 p13 hu)
    let p15 := fun hu => cl257 p14 hu
    let p16 := of_not_ne (fun hu => cl126 p11 hu p15)
    let p17 := fun hu => cl283 hu p16
    let p18 := fun hu => cl757 hu p1 p17
    let p19 := fun hu => cl260 p14 hu
    let p20 := of_not_ne (fun hu => cl158 p18 hu p19)
    let p21 := of_not_ne (fun hu => cl460 p20 p3 hu p1)
    let p22 := fun hu => cl135 hu p21
    let p23 := of_not_ne (fun hu => cl763 hu)
    let p24 := of_not_ne (fun hu => cl546 p23 hu a1 p6 p20)
    let p25 := fun hu => cl13 hu p24
    let p26 := fun hu => cl215 hu a0
    let p27 := fun hu => cl185 hu p24
    cl440 p0 p22 p25 a4 p26 a3 p27
  have cl778 : col 40 = 0 → col 28 ≠ 1 → col 11 ≠ 1 → col 8 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl766 hu
    let p1 := fun hu => cl768 hu
    let p2 := fun hu => cl387 hu a0
    let p3 := fun hu => cl772 hu
    let p4 := of_not_ne (fun hu => cl106 p2 p3 hu)
    let p5 := fun hu => cl386 p4 hu
    let p6 := of_not_ne (fun hu => cl130 p1 hu p5)
    let p7 := fun hu => cl274 hu p6
    let p8 := of_not_ne (fun hu => cl733 hu p7)
    let p9 := fun hu => cl263 p8 hu
    let p10 := fun hu => cl689 hu a3 a1 p9
    let p11 := of_not_ne (fun hu => cl763 hu)
    let p12 := of_not_ne (fun hu => cl46 hu a2 p9)
    let p13 := fun hu => cl291 p12 hu
    let p14 := of_not_ne (fun hu => cl662 p11 hu p13 p5)
    let p15 := fun hu => cl163 a0 hu
    let p16 := of_not_ne (fun hu => cl748 p4 hu p15)
    let p17 := fun hu => cl93 hu p16
    let p18 := of_not_ne (fun hu => cl686 p14 hu p17)
    let p19 := fun hu => cl288 hu p18
    let p20 := fun hu => cl771 hu
    let p21 := fun hu => cl703 p10 p19 a3 hu p20 p2 a4
    let p22 := of_not_ne (fun hu => cl118 p21 hu a4)
    let p23 := fun hu => cl241 hu p22
    let p24 := fun hu => cl213 hu a0
    let p25 := fun hu => cl648 hu p23 p24
    let p26 := fun hu => cl371 hu p4
    let p27 := of_not_ne (fun hu => cl737 hu p26)
    let p28 := fun hu => cl280 hu p27
    let p29 := of_not_ne (fun hu => cl42 p19 p28 hu)
    let p30 := of_not_ne (fun hu => cl510 p29 hu p10 a3 a4)
    let p31 := fun hu => cl417 p30 hu
    let p32 := fun hu => cl646 hu p25 p22 p31
    let p33 := fun hu => cl764 hu
    let p34 := fun hu => cl328 hu p22
    let p35 := fun hu => cl647 hu p33 p34 p31
    cl10 p0 p32 p35
  have cl779 : col 40 ≠ 1 → col 11 ≠ 1 → col 19 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl776 hu a1 a2 a3
    let p1 := fun hu => cl775 hu a2 a3
    let p2 := fun hu => cl778 hu p0 a1 p1 a3
    let p3 := fun hu => cl777 hu a0 a1 a2 a3
    cl162 p2 a0 p3
  have cl780 : col 11 ≠ 1 → col 19 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl766 hu
    let p1 := fun hu => cl764 hu
    let p2 := fun hu => cl775 hu a1 a2
    let p3 := fun hu => cl776 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => cl779 hu a0 a1 a2)
    let p5 := fun hu => cl277 hu p4
    let p6 := of_not_ne (fun hu => cl733 hu p5)
    let p7 := fun hu => cl263 p6 hu
    let p8 := fun hu => cl689 hu p2 p3 p7
    let p9 := of_not_ne (fun hu => cl763 hu)
    let p10 := of_not_ne (fun hu => cl46 hu a0 p7)
    let p11 := fun hu => cl291 p10 hu
    let p12 := fun hu => cl275 p6 hu
    let p13 := of_not_ne (fun hu => cl662 p9 hu p11 p12)
    let p14 := fun hu => cl367 hu p4
    let p15 := of_not_ne (fun hu => cl686 p13 hu p14)
    let p16 := fun hu => cl288 hu p15
    let p17 := fun hu => cl676 hu p8 a2 p2 p16
    let p18 := fun hu => cl363 hu p15
    let p19 := of_not_ne (fun hu => cl90 p18 p14 hu)
    let p20 := fun hu => cl359 p19 hu
    let p21 := of_not_ne (fun hu => cl737 hu p20)
    let p22 := fun hu => cl280 hu p21
    let p23 := of_not_ne (fun hu => cl42 p16 p22 hu)
    let p24 := of_not_ne (fun hu => cl510 p23 hu p8 p2 a2)
    let p25 := fun hu => cl417 p24 hu
    let p26 := fun hu => cl579 hu p17 a2 p25
    let p27 := fun hu => cl647 hu p1 p26 p25
    let p28 := of_not_ne (fun hu => cl10 p0 hu p27)
    let p29 := of_not_ne (fun hu => cl609 p4 a1 hu)
    let p30 := fun hu => cl209 p29 hu
    let p31 := fun hu => cl246 hu p10
    let p32 := of_not_ne (fun hu => cl30 p31 p8 hu)
    let p33 := fun hu => cl245 p32 hu
    let p34 := of_not_ne (fun hu => cl34 p2 hu p33)
    let p35 := fun hu => cl256 p34 hu
    let p36 := fun hu => cl284 p23 hu
    let p37 := of_not_ne (fun hu => cl126 hu p35 p36)
    let p38 := fun hu => cl402 hu p37
    let p39 := of_not_ne (fun hu => cl118 p38 hu a2)
    cl646 p28 p30 p39 p25
  have cl781 : col 39 = 0 → col 40 = 1 → col 19 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl766 hu
    let p1 := fun hu => cl764 hu
    let p2 := of_not_ne (fun hu => cl780 hu a2 a3)
    let p3 := fun hu => cl247 hu p2
    let p4 := fun hu => cl258 hu a0
    let p5 := fun hu => cl288 hu a0
    let p6 := fun hu => cl676 hu p3 a3 p4 p5
    let p7 := fun hu => cl363 hu a0
    let p8 := fun hu => cl367 hu a1
    let p9 := of_not_ne (fun hu => cl90 p7 p8 hu)
    let p10 := fun hu => cl359 p9 hu
    let p11 := of_not_ne (fun hu => cl737 hu p10)
    let p12 := fun hu => cl280 hu p11
    let p13 := of_not_ne (fun hu => cl42 p5 p12 hu)
    let p14 := of_not_ne (fun hu => cl510 p13 hu p3 p4 a3)
    let p15 := fun hu => cl417 p14 hu
    let p16 := fun hu => cl579 hu p6 a3 p15
    let p17 := fun hu => cl647 hu p1 p16 p15
    let p18 := of_not_ne (fun hu => cl10 p0 hu p17)
    let p19 := of_not_ne (fun hu => cl609 a1 a2 hu)
    let p20 := fun hu => cl209 p19 hu
    let p21 := fun hu => cl408 hu p14
    let p22 := of_not_ne (fun hu => cl118 p21 hu a3)
    cl646 p18 p20 p22 p15
  have cl782 : col 40 = 1 → col 19 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl766 hu
    let p1 := of_not_ne (fun hu => cl609 a0 a1 hu)
    let p2 := fun hu => cl209 p1 hu
    let p3 := of_not_ne (fun hu => cl780 hu a1 a2)
    let p4 := fun hu => cl247 hu p3
    let p5 := fun hu => cl775 hu a1 a2
    let p6 := fun hu => cl781 hu a0 a1 a2
    let p7 := fun hu => cl767 hu
    let p8 := fun hu => cl367 hu a0
    let p9 := fun hu => cl686 hu p6 p8
    let p10 := of_not_ne (fun hu => cl58 p7 p9 hu)
    let p11 := fun hu => cl326 p10 hu
    let p12 := of_not_ne (fun hu => cl158 p6 hu p11)
    let p13 := fun hu => cl259 hu p12
    let p14 := of_not_ne (fun hu => cl34 p5 p13 hu)
    let p15 := fun hu => cl245 hu p14
    let p16 := of_not_ne (fun hu => cl30 hu p4 p15)
    let p17 := fun hu => cl249 p16 hu
    let p18 := of_not_ne (fun hu => cl118 p17 hu a2)
    let p19 := fun hu => cl403 p18 hu
    let p20 := fun hu => cl257 p14 hu
    let p21 := of_not_ne (fun hu => cl126 hu p19 p20)
    let p22 := fun hu => cl282 hu p21
    let p23 := fun hu => cl289 hu p12
    let p24 := of_not_ne (fun hu => cl42 p22 p23 hu)
    let p25 := of_not_ne (fun hu => cl510 p24 hu p4 p5 a2)
    let p26 := fun hu => cl417 p25 hu
    let p27 := fun hu => cl646 hu p2 p18 p26
    let p28 := fun hu => cl764 hu
    let p29 := fun hu => cl328 hu p18
    let p30 := fun hu => cl647 hu p28 p29 p26
    cl10 p0 p27 p30
  have cl783 : col 8 = 2 → col 19 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl766 hu
    let p1 := of_not_ne (fun hu => cl780 hu a1 a2)
    let p2 := fun hu => cl247 hu p1
    let p3 := fun hu => cl245 hu a0
    let p4 := of_not_ne (fun hu => cl30 hu p2 p3)
    let p5 := fun hu => cl249 p4 hu
    let p6 := of_not_ne (fun hu => cl118 p5 hu a2)
    let p7 := fun hu => cl241 hu p6
    let p8 := of_not_ne (fun hu => cl721 p1 a1 hu)
    let p9 := fun hu => cl350 hu p8
    let p10 := of_not_ne (fun hu => cl78 hu a1 p9)
    let p11 := fun hu => cl204 hu p10
    let p12 := fun hu => cl648 hu p7 p11
    let p13 := fun hu => cl403 p6 hu
    let p14 := fun hu => cl257 a0 hu
    let p15 := of_not_ne (fun hu => cl126 hu p13 p14)
    let p16 := fun hu => cl282 hu p15
    let p17 := fun hu => cl782 hu a1 a2
    let p18 := fun hu => cl262 hu p1
    let p19 := of_not_ne (fun hu => cl733 hu p18)
    let p20 := fun hu => cl278 p19 hu
    let p21 := of_not_ne (fun hu => cl162 hu p17 p20)
    let p22 := fun hu => cl387 hu p21
    let p23 := fun hu => cl772 hu
    let p24 := of_not_ne (fun hu => cl106 p22 p23 hu)
    let p25 := fun hu => cl371 hu p24
    let p26 := of_not_ne (fun hu => cl737 hu p25)
    let p27 := fun hu => cl280 hu p26
    let p28 := of_not_ne (fun hu => cl42 p16 p27 hu)
    let p29 := fun hu => cl36 hu a0
    let p30 := of_not_ne (fun hu => cl510 p28 hu p2 p29 a2)
    let p31 := fun hu => cl417 p30 hu
    let p32 := fun hu => cl646 hu p12 p6 p31
    let p33 := fun hu => cl764 hu
    let p34 := fun hu => cl328 hu p6
    let p35 := fun hu => cl647 hu p33 p34 p31
    cl10 p0 p32 p35
  have cl784 : col 19 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl766 hu
    let p1 := fun hu => cl775 hu a0 a1
    let p2 := fun hu => cl783 hu a0 a1
    let p3 := of_not_ne (fun hu => cl34 p1 hu p2)
    let p4 := fun hu => cl244 hu p3
    let p5 := fun hu => cl259 p3 hu
    let p6 := fun hu => cl782 hu a0 a1
    let p7 := of_not_ne (fun hu => cl780 hu a0 a1)
    let p8 := fun hu => cl262 hu p7
    let p9 := of_not_ne (fun hu => cl733 hu p8)
    let p10 := fun hu => cl278 p9 hu
    let p11 := of_not_ne (fun hu => cl162 hu p6 p10)
    let p12 := fun hu => cl387 hu p11
    let p13 := fun hu => cl772 hu
    let p14 := of_not_ne (fun hu => cl106 p12 p13 hu)
    let p15 := of_not_ne (fun hu => cl748 p14 hu p6)
    let p16 := fun hu => cl365 p15 hu
    let p17 := of_not_ne (fun hu => cl158 hu p5 p16)
    let p18 := fun hu => cl288 hu p17
    let p19 := fun hu => cl771 hu
    let p20 := fun hu => cl703 p4 p18 p1 hu p19 p12 a1
    let p21 := of_not_ne (fun hu => cl118 p20 hu a1)
    let p22 := fun hu => cl241 hu p21
    let p23 := of_not_ne (fun hu => cl721 p7 a0 hu)
    let p24 := fun hu => cl350 hu p23
    let p25 := of_not_ne (fun hu => cl78 hu a0 p24)
    let p26 := fun hu => cl204 hu p25
    let p27 := fun hu => cl648 hu p22 p26
    let p28 := fun hu => cl371 hu p14
    let p29 := of_not_ne (fun hu => cl737 hu p28)
    let p30 := fun hu => cl280 hu p29
    let p31 := of_not_ne (fun hu => cl42 p18 p30 hu)
    let p32 := of_not_ne (fun hu => cl510 p31 hu p4 p1 a1)
    let p33 := fun hu => cl417 p32 hu
    let p34 := fun hu => cl646 hu p27 p21 p33
    let p35 := fun hu => cl764 hu
    let p36 := fun hu => cl328 hu p21
    let p37 := fun hu => cl647 hu p35 p36 p33
    cl10 p0 p34 p37
  have cl785 : col 22 ≠ 2 → col 22 ≠ 0 → col 40 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl772 hu
    let p1 := of_not_ne (fun hu => cl90 a1 hu a0)
    let p2 := fun hu => cl367 p1 hu
    let p3 := fun hu => cl748 hu a0 p2
    let p4 := of_not_ne (fun hu => cl106 hu p0 p3)
    let p5 := of_not_ne (fun hu => cl162 hu p2 a2)
    cl387 p4 p5
  have cl786 : col 29 = 1 → col 10 ≠ 1 → col 2 = 1 → col 8 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl241 hu a0
    let p1 := fun hu => cl202 a2 hu
    let p2 := of_not_ne (fun hu => cl739 p1 hu)
    let p3 := fun hu => cl210 hu p2
    let p4 := fun hu => cl648 hu p0 p3
    let p5 := of_not_ne (fun hu => cl646 a2 p4 a0 hu)
    let p6 := fun hu => cl417 hu p5
    let p7 := fun hu => cl250 hu a0
    let p8 := fun hu => cl510 hu p6 p7 a3 a4
    let p9 := of_not_ne (fun hu => cl42 hu a1 p8)
    let p10 := fun hu => cl288 p9 hu
    let p11 := fun hu => cl360 hu p2
    let p12 := of_not_ne (fun hu => cl784 hu a4)
    let p13 := fun hu => cl205 hu p12
    let p14 := of_not_ne (fun hu => cl14 p3 p13 hu)
    let p15 := fun hu => cl215 p14 hu
    let p16 := of_not_ne (fun hu => cl785 hu p11 p15)
    let p17 := fun hu => cl365 p16 hu
    let p18 := of_not_ne (fun hu => cl158 p10 hu p17)
    let p19 := fun hu => cl259 hu p18
    let p20 := fun hu => cl282 p9 hu
    let p21 := fun hu => cl403 a0 hu
    let p22 := of_not_ne (fun hu => cl126 p20 p21 hu)
    let p23 := fun hu => cl257 hu p22
    cl34 a3 p19 p23
  have cl787 : col 10 ≠ 1 → col 2 = 1 → col 8 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl786 hu a0 a1 a2 a3
    let p1 := of_not_ne (fun hu => cl118 hu p0 a3)
    let p2 := fun hu => cl408 p1 hu
    let p3 := fun hu => cl768 hu
    let p4 := of_not_ne (fun hu => cl784 hu a3)
    let p5 := fun hu => cl226 hu p4
    let p6 := of_not_ne (fun hu => cl732 p5 hu)
    let p7 := fun hu => cl233 p6 hu
    let p8 := of_not_ne (fun hu => cl741 hu p7)
    let p9 := fun hu => cl375 hu p8
    let p10 := fun hu => cl230 p6 hu
    let p11 := fun hu => cl487 hu p10
    let p12 := fun hu => cl716 hu p11
    let p13 := of_not_ne (fun hu => cl98 p9 hu p12)
    let p14 := fun hu => cl271 hu p13
    let p15 := of_not_ne (fun hu => cl733 hu p14)
    let p16 := fun hu => cl275 p15 hu
    let p17 := of_not_ne (fun hu => cl130 p3 hu p16)
    let p18 := fun hu => cl400 hu p17
    let p19 := fun hu => cl405 p1 hu
    let p20 := fun hu => cl349 p4 hu
    let p21 := of_not_ne (fun hu => cl142 p19 p20 hu)
    let p22 := fun hu => cl296 hu p21
    let p23 := fun hu => cl689 hu a2 p18 p22
    let p24 := fun hu => cl510 hu p2 p23 a2 a3
    let p25 := of_not_ne (fun hu => cl42 hu a0 p24)
    let p26 := fun hu => cl288 p25 hu
    let p27 := fun hu => cl249 hu p1
    let p28 := of_not_ne (fun hu => cl30 p27 p23 hu)
    let p29 := fun hu => cl245 p28 hu
    let p30 := of_not_ne (fun hu => cl34 a2 hu p29)
    let p31 := fun hu => cl259 p30 hu
    let p32 := fun hu => cl202 a1 hu
    let p33 := of_not_ne (fun hu => cl739 p32 hu)
    let p34 := fun hu => cl360 hu p33
    let p35 := fun hu => cl210 hu p33
    let p36 := fun hu => cl205 hu p4
    let p37 := of_not_ne (fun hu => cl14 p35 p36 hu)
    let p38 := fun hu => cl215 p37 hu
    let p39 := of_not_ne (fun hu => cl785 hu p34 p38)
    let p40 := fun hu => cl365 p39 hu
    cl158 p26 p31 p40
  have cl788 : col 2 = 1 → col 8 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl787 hu a0 a1 a2)
    let p1 := fun hu => cl280 p0 hu
    let p2 := of_not_ne (fun hu => cl737 p1 hu)
    let p3 := fun hu => cl359 hu p2
    let p4 := fun hu => cl202 a0 hu
    let p5 := of_not_ne (fun hu => cl739 p4 hu)
    let p6 := fun hu => cl360 hu p5
    let p7 := fun hu => cl210 hu p5
    let p8 := of_not_ne (fun hu => cl784 hu a2)
    let p9 := fun hu => cl205 hu p8
    let p10 := of_not_ne (fun hu => cl14 p7 p9 hu)
    let p11 := fun hu => cl215 p10 hu
    cl785 p3 p6 p11
  have cl789 : col 10 = 1 → col 40 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl767 hu
    let p1 := fun hu => cl280 a0 hu
    let p2 := of_not_ne (fun hu => cl737 p1 hu)
    let p3 := fun hu => cl359 hu p2
    let p4 := of_not_ne (fun hu => cl785 p3 hu a1)
    let p5 := fun hu => cl363 p4 hu
    let p6 := fun hu => cl91 p4 hu
    let p7 := fun hu => cl686 hu p5 p6
    let p8 := of_not_ne (fun hu => cl58 p0 p7 hu)
    let p9 := fun hu => cl289 a0 hu
    let p10 := of_not_ne (fun hu => cl158 p5 p9 hu)
    cl326 p8 p10
  have cl790 : col 8 = 2 → col 8 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl768 hu
    let p1 := of_not_ne (fun hu => cl783 a0 hu a2)
    let p2 := fun hu => cl226 hu p1
    let p3 := of_not_ne (fun hu => cl732 p2 hu)
    let p4 := fun hu => cl233 p3 hu
    let p5 := of_not_ne (fun hu => cl741 hu p4)
    let p6 := fun hu => cl375 hu p5
    let p7 := fun hu => cl230 p3 hu
    let p8 := fun hu => cl487 hu p7
    let p9 := fun hu => cl716 hu p8
    let p10 := of_not_ne (fun hu => cl98 p6 hu p9)
    let p11 := fun hu => cl271 hu p10
    let p12 := of_not_ne (fun hu => cl733 hu p11)
    let p13 := fun hu => cl275 p12 hu
    let p14 := of_not_ne (fun hu => cl130 p0 hu p13)
    let p15 := fun hu => cl400 hu p14
    let p16 := fun hu => cl263 p12 hu
    let p17 := fun hu => cl689 hu a1 p15 p16
    let p18 := fun hu => cl245 hu a0
    let p19 := of_not_ne (fun hu => cl30 hu p17 p18)
    let p20 := fun hu => cl249 p19 hu
    let p21 := of_not_ne (fun hu => cl118 p20 hu a2)
    let p22 := fun hu => cl403 p21 hu
    let p23 := fun hu => cl257 a0 hu
    let p24 := of_not_ne (fun hu => cl126 hu p22 p23)
    let p25 := fun hu => cl282 hu p24
    let p26 := fun hu => cl278 p12 hu
    let p27 := fun hu => cl789 hu p26
    let p28 := fun hu => cl766 hu
    let p29 := fun hu => cl788 hu a1 a2
    let p30 := of_not_ne (fun hu => cl10 p28 p29 hu)
    let p31 := fun hu => cl764 hu
    let p32 := fun hu => cl328 hu p21
    let p33 := of_not_ne (fun hu => cl647 p30 p31 p32 hu)
    let p34 := fun hu => cl417 hu p33
    let p35 := fun hu => cl510 hu p34 p17 a1 a2
    cl42 p25 p27 p35
  have cl791 : col 39 ≠ 0 → col 39 ≠ 1 → col 40 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl767 hu
    let p1 := of_not_ne (fun hu => cl158 a0 a1 hu)
    let p2 := fun hu => cl326 hu p1
    let p3 := of_not_ne (fun hu => cl58 p0 hu p2)
    let p4 := fun hu => cl365 hu p1
    let p5 := of_not_ne (fun hu => cl785 p4 hu a2)
    let p6 := fun hu => cl91 p5 hu
    cl686 p3 a0 p6
  have cl792 : col 8 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl766 hu
    let p1 := fun hu => cl788 hu a0 a1
    let p2 := of_not_ne (fun hu => cl10 p0 p1 hu)
    let p3 := fun hu => cl764 hu
    let p4 := fun hu => cl790 hu a0 a1
    let p5 := of_not_ne (fun hu => cl34 a0 hu p4)
    let p6 := fun hu => cl244 hu p5
    let p7 := fun hu => cl259 p5 hu
    let p8 := of_not_ne (fun hu => cl784 hu a1)
    let p9 := fun hu => cl226 hu p8
    let p10 := of_not_ne (fun hu => cl732 p9 hu)
    let p11 := fun hu => cl233 p10 hu
    let p12 := of_not_ne (fun hu => cl741 hu p11)
    let p13 := fun hu => cl375 hu p12
    let p14 := fun hu => cl230 p10 hu
    let p15 := fun hu => cl487 hu p14
    let p16 := fun hu => cl716 hu p15
    let p17 := of_not_ne (fun hu => cl98 p13 hu p16)
    let p18 := fun hu => cl271 hu p17
    let p19 := of_not_ne (fun hu => cl733 hu p18)
    let p20 := fun hu => cl278 p19 hu
    let p21 := of_not_ne (fun hu => cl791 hu p7 p20)
    let p22 := fun hu => cl288 hu p21
    let p23 := fun hu => cl676 hu p6 a1 a0 p22
    let p24 := fun hu => cl789 hu p20
    let p25 := of_not_ne (fun hu => cl42 p22 p24 hu)
    let p26 := of_not_ne (fun hu => cl510 p25 hu p6 a0 a1)
    let p27 := fun hu => cl417 p26 hu
    let p28 := fun hu => cl579 hu p23 a1 p27
    cl647 p2 p3 p28 p27
  have cl793 : col 29 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl763 hu)
    let p1 := of_not_ne (fun hu => cl792 hu a0)
    let p2 := fun hu => cl252 p1 hu
    let p3 := fun hu => cl258 p1 hu
    let p4 := fun hu => cl774 hu p3
    let p5 := of_not_ne (fun hu => cl114 p2 hu p4)
    let p6 := fun hu => cl319 hu p5
    let p7 := of_not_ne (fun hu => cl662 p0 p6 p2 hu)
    let p8 := fun hu => cl275 hu p7
    let p9 := of_not_ne (fun hu => cl733 p8 hu)
    let p10 := of_not_ne (fun hu => cl784 hu a0)
    let p11 := fun hu => cl226 hu p10
    let p12 := of_not_ne (fun hu => cl732 p11 hu)
    let p13 := fun hu => cl233 p12 hu
    let p14 := of_not_ne (fun hu => cl741 hu p13)
    let p15 := fun hu => cl375 hu p14
    let p16 := fun hu => cl230 p12 hu
    let p17 := fun hu => cl487 hu p16
    let p18 := fun hu => cl716 hu p17
    let p19 := of_not_ne (fun hu => cl98 p15 hu p18)
    cl271 p9 p19
  have cl796 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl242 a0 hu
    cl793 p0
  have cl797 : col 7 = 2 → False := fun a0 =>
    let p0 := fun hu => cl251 a0 hu
    cl793 p0
  have cl799 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl356 a0 hu
    cl793 p0
  have cl800 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl404 hu a0
    cl793 p0
  have cl801 : col 35 = 2 → False := fun a0 =>
    let p0 := fun hu => cl407 hu a0
    cl793 p0
  have cl802 : col 37 = 2 → False := fun a0 =>
    let p0 := fun hu => cl410 hu a0
    cl793 p0
  have cl803 : col 10 = 1 → False := fun a0 =>
    let p0 := fun hu => cl773 hu
    let p1 := fun hu => cl802 hu
    cl747 a0 p0 p1
  have cl804 : col 32 = 2 → col 40 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl772 hu
    let p1 := fun hu => cl386 hu a0
    let p2 := of_not_ne (fun hu => cl106 hu p0 p1)
    let p3 := fun hu => cl387 p2 hu
    let p4 := fun hu => cl275 hu a0
    let p5 := of_not_ne (fun hu => cl733 p4 hu)
    let p6 := fun hu => cl277 p5 hu
    cl162 p3 p6 a1
  have cl805 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl766 hu
    let p1 := fun hu => cl210 a0 hu
    let p2 := of_not_ne (fun hu => cl739 hu p1)
    let p3 := fun hu => cl202 hu p2
    let p4 := fun hu => cl771 hu
    let p5 := fun hu => cl799 hu
    let p6 := fun hu => cl207 a0 hu
    let p7 := fun hu => cl544 hu p4 p5 p6
    cl10 p0 p3 p7
  have cl806 : col 14 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl793 hu)
    let p1 := fun hu => cl767 hu
    let p2 := of_not_ne (fun hu => cl58 p1 a0 hu)
    let p3 := fun hu => cl320 p2 hu
    let p4 := fun hu => cl765 hu
    let p5 := of_not_ne (fun hu => cl761 a0 hu)
    let p6 := of_not_ne (fun hu => cl662 p5 a0 hu a1)
    let p7 := fun hu => cl252 hu p6
    let p8 := fun hu => cl805 hu
    let p9 := fun hu => cl768 hu
    let p10 := of_not_ne (fun hu => cl130 p9 hu a1)
    let p11 := fun hu => cl274 hu p10
    let p12 := of_not_ne (fun hu => cl733 hu p11)
    let p13 := of_not_ne (fun hu => cl669 hu p0 p3 p4 p7 p8 p12)
    let p14 := fun hu => cl400 hu p10
    let p15 := fun hu => cl263 p12 hu
    cl689 p13 p7 p14 p15
  have cl808 : col 40 = 2 → col 22 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl805 hu
    let p1 := fun hu => cl215 hu a0
    let p2 := of_not_ne (fun hu => cl14 p0 hu p1)
    let p3 := fun hu => cl211 p2 hu
    let p4 := fun hu => cl368 hu a0
    let p5 := of_not_ne (fun hu => cl90 hu a1 p4)
    let p6 := fun hu => cl360 p5 hu
    cl739 p3 p6
  have cl809 : col 6 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl766 hu
    let p1 := fun hu => cl771 hu
    let p2 := fun hu => cl799 hu
    let p3 := fun hu => cl796 hu
    let p4 := of_not_ne (fun hu => cl26 hu a0 p3)
    let p5 := fun hu => cl237 p4 hu
    let p6 := fun hu => cl544 hu p1 p2 p5
    let p7 := of_not_ne (fun hu => cl10 p0 hu p6)
    let p8 := fun hu => cl805 hu
    let p9 := fun hu => cl648 hu a0 p8
    let p10 := of_not_ne (fun hu => cl86 p5 hu p9)
    cl196 p7 p10
  have cl811 : col 19 = 1 → False := fun a0 =>
    let p0 := fun hu => cl235 hu a0
    cl809 p0
  have cl813 : col 11 = 1 → False := fun a0 =>
    let p0 := fun hu => cl811 hu
    let p1 := fun hu => cl801 hu
    cl721 a0 p0 p1
  have cl814 : col 40 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl793 hu)
    let p1 := fun hu => cl797 hu
    let p2 := fun hu => cl804 hu a0
    let p3 := of_not_ne (fun hu => cl806 hu p2)
    let p4 := fun hu => cl325 p3 hu
    let p5 := of_not_ne (fun hu => cl791 hu p4 a0)
    let p6 := fun hu => cl258 hu p5
    let p7 := fun hu => cl813 hu
    let p8 := fun hu => cl583 hu p1 p6 p7
    let p9 := fun hu => cl765 hu
    let p10 := fun hu => cl805 hu
    let p11 := fun hu => cl768 hu
    let p12 := of_not_ne (fun hu => cl130 p11 hu p2)
    let p13 := fun hu => cl274 hu p12
    let p14 := of_not_ne (fun hu => cl733 hu p13)
    let p15 := of_not_ne (fun hu => cl669 hu p0 p8 p9 p6 p10 p14)
    let p16 := fun hu => cl319 p3 hu
    let p17 := fun hu => cl263 p14 hu
    cl689 p15 p6 p16 p17
  have cl821 : col 22 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl808 hu a0
    cl814 p0
  have cl824 : col 39 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl821 hu)
    let p1 := fun hu => cl358 p0 hu
    let p2 := fun hu => cl288 hu a0
    let p3 := fun hu => cl803 hu
    let p4 := of_not_ne (fun hu => cl42 p2 p3 hu)
    let p5 := fun hu => cl281 p4 hu
    cl737 p1 p5
  have cl829 : col 39 = 1 → False := fun a0 =>
    let p0 := fun hu => cl364 hu a0
    let p1 := fun hu => cl808 hu p0
    cl814 p1
  have cl832 : col 28 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl774 a0 hu)
    cl824 p0
  have cl836 : col 39 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl824 hu
    let p1 := fun hu => cl829 hu
    cl158 p0 p1 a0
  have cl843 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl326 a0 hu
    cl836 p0
  have cl844 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl836 hu)
    let p1 := fun hu => cl803 hu
    let p2 := fun hu => cl800 hu
    cl551 p0 p1 p2 a0
  have cl848 : col 14 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl767 hu
    let p1 := fun hu => cl843 hu
    cl58 p0 a0 p1
  have cl849 : col 28 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl848 hu)
    let p1 := fun hu => cl832 hu
    let p2 := of_not_ne (fun hu => cl114 a0 hu p1)
    cl319 p0 p2
  have cl853 : False := 
    let p0 := of_not_ne (fun hu => cl844 hu)
    let p1 := of_not_ne (fun hu => cl849 hu)
    cl252 p0 p1
  exact cl853
