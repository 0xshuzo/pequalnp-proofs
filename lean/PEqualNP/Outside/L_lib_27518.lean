import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27518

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

end PEqualNP.Outside.L_lib_27518

open PEqualNP.Outside.L_lib_27518 in
theorem PEqualNP.Outside.L_lib_27518 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 8), (0, 20), (0, 31), (0, 36), (1, 9), (1, 12), (1, 14), (1, 22), (2, 15), (2, 19), (2, 39), (2, 42), (3, 28), (3, 29), (3, 33), (4, 18), (4, 25), (4, 28), (5, 13), (5, 18), (5, 25), (5, 38), (6, 10), (6, 23), (6, 24), (6, 35), (7, 20), (7, 28), (7, 31), (8, 10), (8, 13), (8, 16), (9, 16), (9, 29), (9, 33), (10, 20), (10, 22), (11, 12), (11, 25), (11, 34), (11, 38), (12, 15), (12, 23), (13, 36), (13, 41), (14, 15), (14, 21), (14, 29), (15, 17), (15, 19), (15, 27), (16, 22), (16, 41), (17, 30), (17, 39), (18, 40), (18, 41), (19, 30), (20, 24), (21, 27), (21, 32), (21, 37), (22, 23), (23, 34), (24, 28), (25, 26), (26, 28), (26, 34), (27, 31), (27, 36), (28, 32), (28, 35), (28, 37), (28, 40), (29, 37), (30, 42), (31, 32), (33, 40), (33, 41), (34, 35), (36, 38), (38, 39), (39, 42)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 2) (col0 15) (col0 n)
  have h : ∀ e ∈ [(0, 8), (0, 20), (0, 31), (0, 36), (1, 9), (1, 12), (1, 14), (1, 22), (2, 15), (2, 19), (2, 39), (2, 42), (3, 28), (3, 29), (3, 33), (4, 18), (4, 25), (4, 28), (5, 13), (5, 18), (5, 25), (5, 38), (6, 10), (6, 23), (6, 24), (6, 35), (7, 20), (7, 28), (7, 31), (8, 10), (8, 13), (8, 16), (9, 16), (9, 29), (9, 33), (10, 20), (10, 22), (11, 12), (11, 25), (11, 34), (11, 38), (12, 15), (12, 23), (13, 36), (13, 41), (14, 15), (14, 21), (14, 29), (15, 17), (15, 19), (15, 27), (16, 22), (16, 41), (17, 30), (17, 39), (18, 40), (18, 41), (19, 30), (20, 24), (21, 27), (21, 32), (21, 37), (22, 23), (23, 34), (24, 28), (25, 26), (26, 28), (26, 34), (27, 31), (27, 36), (28, 32), (28, 35), (28, 37), (28, 40), (29, 37), (30, 42), (31, 32), (33, 40), (33, 41), (34, 35), (36, 38), (38, 39), (39, 42)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 2) (col0 15) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 2 = 0 := perm_left (col0 2) (col0 15)
  have cv0 : col 15 = 1 := perm_right (col0 2) (col0 15) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨e7, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have cl0 : col 2 ≠ 0 → False := fun h => h cu0
  have cl1 : col 15 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl3 : col 0 = 0 → col 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl5 : col 0 = 1 → col 0 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl19 : col 4 = 0 → col 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl24 : col 5 = 0 → col 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl28 : col 6 = 0 → col 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl29 : col 6 = 1 → col 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl35 : col 8 = 0 → col 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl36 : col 8 = 0 → col 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl37 : col 8 = 1 → col 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl39 : col 9 = 0 → col 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl41 : col 9 = 1 → col 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl43 : col 10 = 0 → col 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl48 : col 11 = 0 → col 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl68 : col 16 = 0 → col 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl69 : col 16 = 1 → col 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl76 : col 18 = 0 → col 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl84 : col 20 = 0 → col 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl85 : col 20 = 1 → col 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl87 : col 21 = 0 → col 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl88 : col 21 = 0 → col 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl93 : col 22 = 1 → col 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl96 : col 23 = 0 → col 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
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
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl139 : col 34 = 0 → col 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl144 : col 35 = 0 → col 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl165 : col 40 = 1 → col 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl174 : col 0 = 0 → col 8 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl175 : col 0 = 1 → col 8 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl176 : col 0 = 2 → col 8 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl177 : col 0 = 0 → col 20 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl178 : col 0 = 1 → col 20 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl179 : col 0 = 2 → col 20 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl180 : col 0 = 0 → col 31 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl181 : col 0 = 1 → col 31 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl182 : col 0 = 2 → col 31 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl183 : col 0 = 0 → col 36 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl184 : col 0 = 1 → col 36 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl185 : col 0 = 2 → col 36 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl186 : col 1 = 0 → col 9 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl187 : col 1 = 1 → col 9 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl188 : col 1 = 2 → col 9 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl189 : col 1 = 0 → col 12 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl191 : col 1 = 2 → col 12 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl192 : col 1 = 0 → col 14 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl194 : col 1 = 2 → col 14 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl195 : col 1 = 0 → col 22 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl196 : col 1 = 1 → col 22 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl197 : col 1 = 2 → col 22 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl201 : col 2 = 0 → col 19 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl204 : col 2 = 0 → col 39 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl207 : col 2 = 0 → col 42 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl210 : col 3 = 0 → col 28 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl211 : col 3 = 1 → col 28 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl212 : col 3 = 2 → col 28 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl213 : col 3 = 0 → col 29 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl214 : col 3 = 1 → col 29 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl215 : col 3 = 2 → col 29 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl216 : col 3 = 0 → col 33 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl217 : col 3 = 1 → col 33 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl218 : col 3 = 2 → col 33 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl219 : col 4 = 0 → col 18 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl220 : col 4 = 1 → col 18 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl221 : col 4 = 2 → col 18 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl222 : col 4 = 0 → col 25 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl223 : col 4 = 1 → col 25 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl224 : col 4 = 2 → col 25 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl225 : col 4 = 0 → col 28 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl226 : col 4 = 1 → col 28 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl227 : col 4 = 2 → col 28 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl228 : col 5 = 0 → col 13 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl229 : col 5 = 1 → col 13 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl230 : col 5 = 2 → col 13 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl231 : col 5 = 0 → col 18 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl232 : col 5 = 1 → col 18 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl233 : col 5 = 2 → col 18 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl234 : col 5 = 0 → col 25 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl235 : col 5 = 1 → col 25 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl236 : col 5 = 2 → col 25 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl237 : col 5 = 0 → col 38 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl239 : col 5 = 2 → col 38 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl240 : col 6 = 0 → col 10 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl241 : col 6 = 1 → col 10 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl242 : col 6 = 2 → col 10 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl243 : col 6 = 0 → col 23 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl244 : col 6 = 1 → col 23 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl245 : col 6 = 2 → col 23 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl246 : col 6 = 0 → col 24 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl247 : col 6 = 1 → col 24 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl248 : col 6 = 2 → col 24 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl249 : col 6 = 0 → col 35 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl250 : col 6 = 1 → col 35 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl251 : col 6 = 2 → col 35 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl252 : col 7 = 0 → col 20 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl253 : col 7 = 1 → col 20 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl254 : col 7 = 2 → col 20 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl255 : col 7 = 0 → col 28 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl256 : col 7 = 1 → col 28 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl257 : col 7 = 2 → col 28 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl258 : col 7 = 0 → col 31 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl259 : col 7 = 1 → col 31 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl260 : col 7 = 2 → col 31 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl261 : col 8 = 0 → col 10 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl262 : col 8 = 1 → col 10 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl263 : col 8 = 2 → col 10 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl264 : col 8 = 0 → col 13 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl265 : col 8 = 1 → col 13 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl266 : col 8 = 2 → col 13 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl267 : col 8 = 0 → col 16 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl268 : col 8 = 1 → col 16 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl269 : col 8 = 2 → col 16 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl270 : col 9 = 0 → col 16 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl271 : col 9 = 1 → col 16 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl272 : col 9 = 2 → col 16 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl273 : col 9 = 0 → col 29 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl274 : col 9 = 1 → col 29 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl275 : col 9 = 2 → col 29 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl276 : col 9 = 0 → col 33 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl277 : col 9 = 1 → col 33 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl278 : col 9 = 2 → col 33 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl279 : col 10 = 0 → col 20 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl280 : col 10 = 1 → col 20 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl281 : col 10 = 2 → col 20 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl282 : col 10 = 0 → col 22 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl283 : col 10 = 1 → col 22 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl284 : col 10 = 2 → col 22 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl285 : col 11 = 0 → col 12 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl287 : col 11 = 2 → col 12 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl288 : col 11 = 0 → col 25 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl289 : col 11 = 1 → col 25 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl290 : col 11 = 2 → col 25 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl291 : col 11 = 0 → col 34 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl292 : col 11 = 1 → col 34 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl293 : col 11 = 2 → col 34 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl294 : col 11 = 0 → col 38 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl296 : col 11 = 2 → col 38 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl298 : col 12 = 1 → col 15 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl300 : col 12 = 0 → col 23 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl302 : col 12 = 2 → col 23 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl303 : col 13 = 0 → col 36 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl304 : col 13 = 1 → col 36 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl305 : col 13 = 2 → col 36 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl306 : col 13 = 0 → col 41 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl307 : col 13 = 1 → col 41 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl308 : col 13 = 2 → col 41 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl310 : col 14 = 1 → col 15 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl312 : col 14 = 0 → col 21 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl314 : col 14 = 2 → col 21 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl315 : col 14 = 0 → col 29 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl317 : col 14 = 2 → col 29 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl319 : col 15 = 1 → col 17 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl322 : col 15 = 1 → col 19 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl325 : col 15 = 1 → col 27 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl327 : col 16 = 0 → col 22 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl328 : col 16 = 1 → col 22 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl329 : col 16 = 2 → col 22 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl330 : col 16 = 0 → col 41 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl331 : col 16 = 1 → col 41 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl332 : col 16 = 2 → col 41 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl333 : col 17 = 0 → col 30 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl338 : col 17 = 2 → col 39 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl339 : col 18 = 0 → col 40 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl340 : col 18 = 1 → col 40 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl341 : col 18 = 2 → col 40 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl342 : col 18 = 0 → col 41 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl343 : col 18 = 1 → col 41 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl344 : col 18 = 2 → col 41 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl347 : col 19 = 2 → col 30 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl348 : col 20 = 0 → col 24 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl349 : col 20 = 1 → col 24 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl350 : col 20 = 2 → col 24 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl351 : col 21 = 0 → col 27 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl353 : col 21 = 2 → col 27 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl354 : col 21 = 0 → col 32 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl355 : col 21 = 1 → col 32 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl356 : col 21 = 2 → col 32 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl357 : col 21 = 0 → col 37 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl358 : col 21 = 1 → col 37 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl359 : col 21 = 2 → col 37 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl360 : col 22 = 0 → col 23 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl361 : col 22 = 1 → col 23 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl362 : col 22 = 2 → col 23 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl363 : col 23 = 0 → col 34 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl364 : col 23 = 1 → col 34 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl365 : col 23 = 2 → col 34 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl366 : col 24 = 0 → col 28 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl367 : col 24 = 1 → col 28 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl368 : col 24 = 2 → col 28 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl369 : col 25 = 0 → col 26 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl370 : col 25 = 1 → col 26 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl371 : col 25 = 2 → col 26 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl372 : col 26 = 0 → col 28 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl373 : col 26 = 1 → col 28 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl374 : col 26 = 2 → col 28 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl375 : col 26 = 0 → col 34 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl376 : col 26 = 1 → col 34 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl377 : col 26 = 2 → col 34 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl378 : col 27 = 0 → col 31 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl380 : col 27 = 2 → col 31 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl381 : col 27 = 0 → col 36 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl383 : col 27 = 2 → col 36 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl384 : col 28 = 0 → col 32 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl386 : col 28 = 2 → col 32 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl387 : col 28 = 0 → col 35 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl388 : col 28 = 1 → col 35 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl389 : col 28 = 2 → col 35 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl390 : col 28 = 0 → col 37 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl392 : col 28 = 2 → col 37 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl393 : col 28 = 0 → col 40 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl394 : col 28 = 1 → col 40 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl395 : col 28 = 2 → col 40 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl396 : col 29 = 0 → col 37 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl397 : col 29 = 1 → col 37 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl398 : col 29 = 2 → col 37 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl400 : col 30 = 1 → col 42 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl402 : col 31 = 0 → col 32 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl403 : col 31 = 1 → col 32 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl404 : col 31 = 2 → col 32 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl405 : col 33 = 0 → col 40 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl406 : col 33 = 1 → col 40 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl407 : col 33 = 2 → col 40 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl408 : col 33 = 0 → col 41 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl409 : col 33 = 1 → col 41 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl410 : col 33 = 2 → col 41 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl411 : col 34 = 0 → col 35 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl412 : col 34 = 1 → col 35 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl413 : col 34 = 2 → col 35 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl414 : col 36 = 0 → col 38 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl415 : col 36 = 1 → col 38 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl416 : col 36 = 2 → col 38 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl418 : col 38 = 1 → col 39 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl422 : col 39 = 2 → col 42 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl427 : col 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl201 p0 a0
  have cl428 : col 39 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl204 p0 a0
  have cl429 : col 42 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl207 p0 a0
  have cl430 : col 12 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl298 a0 p0
  have cl431 : col 14 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl310 a0 p0
  have cl432 : col 17 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl319 p0 a0
  have cl433 : col 19 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl322 p0 a0
  have cl434 : col 19 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl433 hu
    cl78 p0 p1 a0
  have cl435 : col 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl325 p0 a0
  have cl436 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl347 hu a0
    cl434 p0
  have cl437 : col 34 = 1 → col 4 ≠ 0 → col 25 ≠ 1 → col 11 ≠ 2 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl376 hu a0
    let p1 := fun hu => cl292 hu a0
    let p2 := of_not_ne (fun hu => cl46 hu p1 a3)
    let p3 := fun hu => cl288 p2 hu
    let p4 := of_not_ne (fun hu => cl102 p3 a2 hu)
    let p5 := fun hu => cl371 p4 hu
    let p6 := of_not_ne (fun hu => cl106 hu p0 p5)
    let p7 := fun hu => cl372 p6 hu
    let p8 := fun hu => cl224 hu p4
    let p9 := of_not_ne (fun hu => cl18 a1 hu p8)
    let p10 := fun hu => cl226 p9 hu
    cl114 p7 p10 a4
  have cl438 : col 10 = 1 → col 20 ≠ 2 → col 8 ≠ 0 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := of_not_ne (fun hu => cl82 hu p0 a1)
    let p2 := fun hu => cl177 hu p1
    let p3 := fun hu => cl262 hu a0
    let p4 := of_not_ne (fun hu => cl34 a2 p3 hu)
    let p5 := fun hu => cl176 hu p4
    cl2 p2 a3 p5
  have cl439 : col 23 = 1 → col 10 ≠ 1 → col 6 ≠ 2 → col 8 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl361 hu a0
    let p1 := fun hu => cl244 hu a0
    let p2 := of_not_ne (fun hu => cl26 hu p1 a2)
    let p3 := fun hu => cl240 p2 hu
    let p4 := of_not_ne (fun hu => cl42 p3 a1 hu)
    let p5 := fun hu => cl284 p4 hu
    let p6 := of_not_ne (fun hu => cl90 hu p0 p5)
    let p7 := fun hu => cl327 hu p6
    let p8 := fun hu => cl263 hu p4
    let p9 := of_not_ne (fun hu => cl34 a3 hu p8)
    let p10 := fun hu => cl268 p9 hu
    cl66 p7 p10 a4
  have cl440 : col 16 = 0 → col 23 = 2 → col 9 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl302 hu a1
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl189 hu p2
    let p4 := fun hu => cl327 a0 hu
    let p5 := fun hu => cl362 hu a1
    let p6 := of_not_ne (fun hu => cl90 p4 hu p5)
    let p7 := fun hu => cl196 hu p6
    let p8 := fun hu => cl270 hu a0
    let p9 := of_not_ne (fun hu => cl38 p8 a2 hu)
    let p10 := fun hu => cl188 hu p9
    cl6 p3 p7 p10
  have cl441 : col 10 ≠ 1 → col 9 ≠ 1 → col 23 ≠ 0 → col 6 ≠ 2 → col 8 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl439 hu a0 a3 a4 a5
    let p1 := of_not_ne (fun hu => cl94 a2 p0 hu)
    let p2 := fun hu => cl440 hu p1 a1
    let p3 := of_not_ne (fun hu => cl66 p2 hu a5)
    let p4 := fun hu => cl328 p3 hu
    let p5 := fun hu => cl362 hu p1
    let p6 := of_not_ne (fun hu => cl90 hu p4 p5)
    let p7 := fun hu => cl282 hu p6
    let p8 := fun hu => cl268 hu p3
    let p9 := of_not_ne (fun hu => cl34 a4 p8 hu)
    let p10 := fun hu => cl263 p9 hu
    cl42 p7 a0 p10
  have cl442 : col 31 = 2 → col 32 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl380 hu a0
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl351 hu p2
    let p4 := fun hu => cl404 a0 hu
    let p5 := of_not_ne (fun hu => cl130 a1 hu p4)
    let p6 := fun hu => cl355 hu p5
    cl86 p3 p6 a2
  have cl443 : col 32 = 1 → col 31 ≠ 2 → col 23 ≠ 0 → col 6 ≠ 2 → col 8 ≠ 0 → col 0 ≠ 1 → col 21 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl403 hu a0
    let p1 := of_not_ne (fun hu => cl126 hu p0 a1)
    let p2 := fun hu => cl180 hu p1
    let p3 := of_not_ne (fun hu => cl2 p2 a5 hu)
    let p4 := fun hu => cl179 p3 hu
    let p5 := fun hu => cl438 hu p4 a4 a5
    let p6 := of_not_ne (fun hu => cl441 p5 hu a2 a3 a4 a7)
    let p7 := fun hu => cl187 hu p6
    let p8 := fun hu => cl355 hu a0
    let p9 := of_not_ne (fun hu => cl86 hu p8 a6)
    let p10 := fun hu => cl312 hu p9
    let p11 := fun hu => cl431 hu
    let p12 := of_not_ne (fun hu => cl58 p10 p11 hu)
    let p13 := fun hu => cl194 hu p12
    let p14 := of_not_ne (fun hu => cl6 hu p7 p13)
    let p15 := fun hu => cl430 hu
    let p16 := fun hu => cl439 hu p5 a3 a4 a7
    let p17 := of_not_ne (fun hu => cl94 a2 p16 hu)
    let p18 := fun hu => cl302 hu p17
    let p19 := of_not_ne (fun hu => cl50 hu p15 p18)
    cl189 p14 p19
  have cl444 : col 10 ≠ 1 → col 23 ≠ 0 → col 6 ≠ 2 → col 8 ≠ 0 → col 29 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl439 hu a0 a2 a3 a5
    let p2 := of_not_ne (fun hu => cl94 a1 p1 hu)
    let p3 := fun hu => cl302 hu p2
    let p4 := of_not_ne (fun hu => cl50 hu p0 p3)
    let p5 := fun hu => cl189 hu p4
    let p6 := of_not_ne (fun hu => cl441 a0 hu a1 a2 a3 a5)
    let p7 := fun hu => cl187 hu p6
    let p8 := of_not_ne (fun hu => cl6 p5 p7 hu)
    let p9 := fun hu => cl274 p6 hu
    let p10 := of_not_ne (fun hu => cl118 hu p9 a4)
    let p11 := fun hu => cl315 hu p10
    let p12 := fun hu => cl431 hu
    let p13 := of_not_ne (fun hu => cl58 p11 p12 hu)
    cl194 p8 p13
  have cl445 : col 28 = 0 → col 31 ≠ 0 → col 7 ≠ 2 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl255 hu a0
    let p1 := of_not_ne (fun hu => cl30 p0 hu a2)
    let p2 := fun hu => cl384 a0 hu
    let p3 := fun hu => cl442 hu p2 a3
    let p4 := of_not_ne (fun hu => cl126 a1 hu p3)
    cl259 p1 p4
  have cl446 : col 35 = 2 → col 34 ≠ 1 → col 8 ≠ 0 → col 0 ≠ 1 → col 37 = 2 → col 28 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl413 hu a0
    let p1 := of_not_ne (fun hu => cl138 hu a1 p0)
    let p2 := fun hu => cl363 hu p1
    let p3 := fun hu => cl251 hu a0
    let p4 := fun hu => cl398 hu a4
    let p5 := of_not_ne (fun hu => cl444 hu p2 p3 a2 p4 a6)
    let p6 := fun hu => cl262 hu p5
    let p7 := of_not_ne (fun hu => cl34 a2 p6 hu)
    let p8 := fun hu => cl176 hu p7
    let p9 := of_not_ne (fun hu => cl2 hu a3 p8)
    let p10 := fun hu => cl180 p9 hu
    let p11 := of_not_ne (fun hu => cl438 p5 hu a2 a3)
    let p12 := fun hu => cl254 hu p11
    let p13 := fun hu => cl359 hu a4
    let p14 := fun hu => cl445 hu p10 p12 p13
    let p15 := fun hu => cl241 hu p5
    let p16 := of_not_ne (fun hu => cl26 hu p15 p3)
    let p17 := fun hu => cl246 p16 hu
    let p18 := fun hu => cl350 p11 hu
    let p19 := of_not_ne (fun hu => cl98 p17 hu p18)
    let p20 := fun hu => cl367 p19 hu
    cl114 p14 p20 a5
  have cl447 : col 28 = 1 → col 35 ≠ 2 → col 34 ≠ 1 → col 4 ≠ 0 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl226 hu a0
    let p1 := of_not_ne (fun hu => cl18 a3 p0 hu)
    let p2 := fun hu => cl224 p1 hu
    let p3 := of_not_ne (fun hu => cl102 hu a4 p2)
    let p4 := fun hu => cl369 p3 hu
    let p5 := fun hu => cl373 hu a0
    let p6 := fun hu => cl388 a0 hu
    let p7 := of_not_ne (fun hu => cl142 hu p6 a1)
    let p8 := fun hu => cl411 hu p7
    let p9 := of_not_ne (fun hu => cl138 p8 a2 hu)
    let p10 := fun hu => cl377 hu p9
    cl106 p4 p5 p10
  have cl448 : col 20 = 2 → col 28 = 0 → col 0 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl179 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a2 p0)
    let p2 := fun hu => cl254 hu a0
    let p3 := of_not_ne (fun hu => cl445 a1 hu p2 a3)
    cl180 p1 p3
  have cl449 : col 6 ≠ 2 → col 10 ≠ 1 → col 6 ≠ 1 → col 8 ≠ 0 → col 29 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl26 hu a2 a0)
    let p1 := fun hu => cl243 p0 hu
    cl444 a1 p1 a0 a3 a4 a5
  have cl450 : col 36 = 1 → col 37 = 2 → col 38 = 2 → col 28 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl304 hu a0
    let p1 := fun hu => cl308 hu a4
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl228 hu p2
    let p4 := fun hu => cl239 hu a2
    let p5 := of_not_ne (fun hu => cl22 p3 hu p4)
    let p6 := fun hu => cl232 p5 hu
    let p7 := fun hu => cl344 hu a4
    let p8 := of_not_ne (fun hu => cl74 hu p6 p7)
    let p9 := fun hu => cl219 hu p8
    let p10 := fun hu => cl235 p5 hu
    let p11 := fun hu => cl296 hu a2
    let p12 := fun hu => cl437 hu p9 p10 p11 a3
    let p13 := fun hu => cl264 hu p2
    let p14 := fun hu => cl184 hu a0
    let p15 := fun hu => cl332 hu a4
    let p16 := fun hu => cl446 hu p12 p13 p14 a1 a3 p15
    let p17 := fun hu => cl447 hu p16 p12 p9 p10
    let p18 := of_not_ne (fun hu => cl114 hu p17 a3)
    let p19 := fun hu => cl359 hu a1
    let p20 := fun hu => cl448 hu p18 p14 p19
    let p21 := fun hu => cl438 hu p20 p13 p14
    let p22 := fun hu => cl387 p18 hu
    let p23 := of_not_ne (fun hu => cl142 p22 hu p16)
    let p24 := fun hu => cl250 hu p23
    let p25 := fun hu => cl398 hu a1
    let p26 := of_not_ne (fun hu => cl449 hu p21 p24 p13 p25 p15)
    let p27 := fun hu => cl242 p26 hu
    let p28 := of_not_ne (fun hu => cl42 hu p21 p27)
    let p29 := fun hu => cl279 p28 hu
    let p30 := fun hu => cl366 hu p18
    let p31 := fun hu => cl248 p26 hu
    let p32 := of_not_ne (fun hu => cl98 p30 hu p31)
    let p33 := fun hu => cl349 hu p32
    cl82 p29 p33 p20
  have cl451 : col 35 = 1 → col 4 ≠ 1 → col 25 ≠ 0 → col 11 ≠ 2 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl388 hu a0
    let p1 := of_not_ne (fun hu => cl114 hu p0 a4)
    let p2 := fun hu => cl225 hu p1
    let p3 := of_not_ne (fun hu => cl18 p2 a1 hu)
    let p4 := fun hu => cl224 p3 hu
    let p5 := of_not_ne (fun hu => cl102 a2 hu p4)
    let p6 := fun hu => cl289 hu p5
    let p7 := of_not_ne (fun hu => cl46 hu p6 a3)
    let p8 := fun hu => cl291 p7 hu
    let p9 := fun hu => cl412 hu a0
    let p10 := fun hu => cl372 hu p1
    let p11 := fun hu => cl370 p5 hu
    let p12 := of_not_ne (fun hu => cl106 p10 p11 hu)
    let p13 := fun hu => cl377 p12 hu
    cl138 p8 p9 p13
  have cl452 : col 28 = 0 → col 22 ≠ 1 → col 10 ≠ 0 → col 35 ≠ 1 → col 4 ≠ 1 → col 25 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl225 hu a0
    let p1 := of_not_ne (fun hu => cl18 p0 a4 hu)
    let p2 := fun hu => cl224 p1 hu
    let p3 := of_not_ne (fun hu => cl102 a5 hu p2)
    let p4 := fun hu => cl289 hu p3
    let p5 := of_not_ne (fun hu => cl46 hu p4 a6)
    let p6 := fun hu => cl291 p5 hu
    let p7 := fun hu => cl387 a0 hu
    let p8 := of_not_ne (fun hu => cl142 p7 a3 hu)
    let p9 := fun hu => cl413 hu p8
    let p10 := of_not_ne (fun hu => cl138 p6 hu p9)
    let p11 := fun hu => cl364 hu p10
    let p12 := fun hu => cl285 p5 hu
    let p13 := fun hu => cl430 hu
    let p14 := of_not_ne (fun hu => cl50 p12 p13 hu)
    let p15 := fun hu => cl302 p14 hu
    let p16 := of_not_ne (fun hu => cl94 hu p11 p15)
    let p17 := fun hu => cl243 hu p16
    let p18 := fun hu => cl251 hu p8
    let p19 := of_not_ne (fun hu => cl26 p17 hu p18)
    let p20 := fun hu => cl241 p19 hu
    let p21 := fun hu => cl360 hu p16
    let p22 := of_not_ne (fun hu => cl90 p21 a1 hu)
    let p23 := fun hu => cl284 hu p22
    cl42 a2 p20 p23
  have cl453 : col 23 = 0 → col 24 ≠ 1 → col 22 ≠ 1 → col 10 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl360 hu a0
    let p1 := of_not_ne (fun hu => cl90 p0 a2 hu)
    let p2 := fun hu => cl284 hu p1
    let p3 := of_not_ne (fun hu => cl42 a3 hu p2)
    let p4 := fun hu => cl280 p3 hu
    let p5 := of_not_ne (fun hu => cl82 hu p4 a4)
    let p6 := fun hu => cl348 p5 hu
    let p7 := fun hu => cl243 hu a0
    let p8 := fun hu => cl241 hu p3
    let p9 := of_not_ne (fun hu => cl26 p7 p8 hu)
    let p10 := fun hu => cl248 p9 hu
    cl98 p6 a1 p10
  have cl454 : col 34 = 0 → col 26 ≠ 1 → col 25 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl291 hu a0
    let p1 := of_not_ne (fun hu => cl46 p0 hu a3)
    let p2 := fun hu => cl289 p1 hu
    let p3 := fun hu => cl375 hu a0
    let p4 := of_not_ne (fun hu => cl106 p3 a1 hu)
    let p5 := fun hu => cl371 hu p4
    cl102 a2 p2 p5
  have cl455 : col 34 = 1 → col 23 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl292 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu p0 a2)
    let p2 := fun hu => cl285 p1 hu
    let p3 := fun hu => cl430 hu
    let p4 := fun hu => cl364 hu a0
    let p5 := of_not_ne (fun hu => cl94 a1 p4 hu)
    let p6 := fun hu => cl302 hu p5
    cl50 p2 p3 p6
  have cl456 : col 0 = 2 → col 4 ≠ 1 → col 25 ≠ 0 → col 8 ≠ 1 → col 11 ≠ 2 → col 28 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl176 a0 hu
    let p1 := of_not_ne (fun hu => cl34 hu a3 p0)
    let p2 := fun hu => cl267 p1 hu
    let p3 := of_not_ne (fun hu => cl66 p2 hu a6)
    let p4 := fun hu => cl328 p3 hu
    let p5 := fun hu => cl261 p1 hu
    let p6 := fun hu => cl451 hu a1 a2 a4 a5
    let p7 := fun hu => cl452 hu p4 p5 p6 a1 a2 a4
    let p8 := of_not_ne (fun hu => cl114 p7 hu a5)
    let p9 := fun hu => cl367 hu p8
    let p10 := fun hu => cl373 hu p8
    let p11 := fun hu => cl454 hu p10 a2 a4
    let p12 := fun hu => cl179 a0 hu
    let p13 := fun hu => cl453 hu p9 p4 p5 p12
    let p14 := fun hu => cl455 hu p13 a4
    let p15 := of_not_ne (fun hu => cl138 p11 p14 hu)
    let p16 := fun hu => cl413 p15 hu
    let p17 := of_not_ne (fun hu => cl142 hu p6 p16)
    let p18 := fun hu => cl249 hu p17
    let p19 := fun hu => cl365 hu p15
    let p20 := of_not_ne (fun hu => cl94 p13 hu p19)
    let p21 := fun hu => cl244 hu p20
    let p22 := of_not_ne (fun hu => cl26 p18 p21 hu)
    let p23 := fun hu => cl248 p22 hu
    let p24 := of_not_ne (fun hu => cl98 hu p9 p23)
    let p25 := fun hu => cl348 hu p24
    let p26 := fun hu => cl242 p22 hu
    let p27 := of_not_ne (fun hu => cl42 p5 hu p26)
    let p28 := fun hu => cl280 p27 hu
    cl82 p25 p28 p12
  have cl457 : col 34 = 2 → col 7 ≠ 0 → col 20 ≠ 1 → col 35 ≠ 1 → col 8 ≠ 1 → col 28 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl413 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu a3 p0)
    let p2 := fun hu => cl387 hu p1
    let p3 := of_not_ne (fun hu => cl114 p2 hu a5)
    let p4 := fun hu => cl256 hu p3
    let p5 := of_not_ne (fun hu => cl30 a1 p4 hu)
    let p6 := fun hu => cl254 p5 hu
    let p7 := of_not_ne (fun hu => cl82 hu a2 p6)
    let p8 := fun hu => cl279 hu p7
    let p9 := fun hu => cl249 hu p1
    let p10 := fun hu => cl348 p7 hu
    let p11 := fun hu => cl367 hu p3
    let p12 := of_not_ne (fun hu => cl98 p10 p11 hu)
    let p13 := fun hu => cl248 hu p12
    let p14 := of_not_ne (fun hu => cl26 p9 hu p13)
    let p15 := fun hu => cl241 p14 hu
    let p16 := of_not_ne (fun hu => cl42 p8 p15 hu)
    let p17 := fun hu => cl263 hu p16
    let p18 := of_not_ne (fun hu => cl34 hu a4 p17)
    let p19 := fun hu => cl267 p18 hu
    let p20 := fun hu => cl244 p14 hu
    let p21 := fun hu => cl365 hu a0
    let p22 := of_not_ne (fun hu => cl94 hu p20 p21)
    let p23 := of_not_ne (fun hu => cl453 p22 p11 hu p8 p6)
    let p24 := fun hu => cl328 hu p23
    cl66 p19 p24 a6
  have cl458 : col 26 = 1 → col 4 ≠ 1 → col 25 ≠ 0 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl373 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a3)
    let p2 := fun hu => cl225 hu p1
    let p3 := fun hu => cl370 hu a0
    let p4 := of_not_ne (fun hu => cl102 a2 p3 hu)
    let p5 := fun hu => cl224 hu p4
    cl18 p2 a1 p5
  have cl459 : col 28 = 0 → col 6 ≠ 0 → col 20 ≠ 1 → col 35 ≠ 1 → col 4 ≠ 1 → col 25 ≠ 0 → col 8 ≠ 1 → col 11 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl366 hu a0
    let p1 := fun hu => cl387 a0 hu
    let p2 := of_not_ne (fun hu => cl142 p1 a3 hu)
    let p3 := fun hu => cl251 hu p2
    let p4 := of_not_ne (fun hu => cl26 a1 hu p3)
    let p5 := fun hu => cl247 p4 hu
    let p6 := of_not_ne (fun hu => cl98 p0 p5 hu)
    let p7 := fun hu => cl350 hu p6
    let p8 := of_not_ne (fun hu => cl82 hu a2 p7)
    let p9 := fun hu => cl279 hu p8
    let p10 := fun hu => cl241 p4 hu
    let p11 := of_not_ne (fun hu => cl42 p9 p10 hu)
    let p12 := fun hu => cl263 hu p11
    let p13 := of_not_ne (fun hu => cl34 hu a6 p12)
    let p14 := of_not_ne (fun hu => cl452 a0 hu p9 a3 a4 a5 a7)
    let p15 := fun hu => cl328 hu p14
    let p16 := of_not_ne (fun hu => cl66 hu p15 a8)
    cl267 p13 p16
  have cl460 : col 36 = 0 → col 38 = 2 → col 28 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl303 hu a0
    let p1 := fun hu => cl308 hu a3
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl229 hu p2
    let p4 := fun hu => cl239 hu a1
    let p5 := of_not_ne (fun hu => cl22 hu p3 p4)
    let p6 := fun hu => cl231 p5 hu
    let p7 := fun hu => cl344 hu a3
    let p8 := of_not_ne (fun hu => cl74 p6 hu p7)
    let p9 := fun hu => cl220 hu p8
    let p10 := fun hu => cl234 p5 hu
    let p11 := fun hu => cl458 hu p9 p10 a2
    let p12 := fun hu => cl296 hu a1
    let p13 := fun hu => cl454 hu p11 p10 p12
    let p14 := fun hu => cl183 hu a0
    let p15 := fun hu => cl265 hu p2
    let p16 := fun hu => cl332 hu a3
    let p17 := fun hu => cl456 hu p9 p10 p15 p12 a2 p16
    let p18 := of_not_ne (fun hu => cl2 p14 hu p17)
    let p19 := fun hu => cl181 p18 hu
    let p20 := fun hu => cl381 hu a0
    let p21 := fun hu => cl435 hu
    let p22 := of_not_ne (fun hu => cl110 p20 p21 hu)
    let p23 := fun hu => cl380 p22 hu
    let p24 := of_not_ne (fun hu => cl126 hu p19 p23)
    let p25 := fun hu => cl258 hu p24
    let p26 := fun hu => cl178 p18 hu
    let p27 := fun hu => cl451 hu p9 p10 p12 a2
    let p28 := fun hu => cl457 hu p25 p26 p27 p15 a2 p16
    let p29 := of_not_ne (fun hu => cl138 p13 hu p28)
    let p30 := of_not_ne (fun hu => cl455 p29 hu p12)
    let p31 := fun hu => cl243 hu p30
    let p32 := fun hu => cl459 hu p31 p26 p27 p9 p10 p15 p12 p16
    let p33 := of_not_ne (fun hu => cl114 p32 hu a2)
    let p34 := fun hu => cl367 hu p33
    let p35 := fun hu => cl256 hu p33
    let p36 := of_not_ne (fun hu => cl30 p25 p35 hu)
    let p37 := fun hu => cl254 p36 hu
    let p38 := of_not_ne (fun hu => cl82 hu p26 p37)
    let p39 := fun hu => cl279 hu p38
    let p40 := of_not_ne (fun hu => cl453 p30 p34 hu p39 p37)
    let p41 := fun hu => cl328 hu p40
    let p42 := of_not_ne (fun hu => cl66 hu p41 p16)
    let p43 := fun hu => cl267 hu p42
    let p44 := fun hu => cl283 hu p40
    let p45 := of_not_ne (fun hu => cl42 p39 p44 hu)
    let p46 := fun hu => cl263 hu p45
    cl34 p43 p15 p46
  have cl461 : col 10 ≠ 1 → col 23 ≠ 0 → col 6 ≠ 2 → col 3 ≠ 1 → col 8 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl332 hu a5
    let p1 := of_not_ne (fun hu => cl444 a0 a1 a2 a4 hu p0)
    let p2 := fun hu => cl215 hu p1
    let p3 := of_not_ne (fun hu => cl14 hu a3 p2)
    let p4 := of_not_ne (fun hu => cl441 a0 hu a1 a2 a4 p0)
    let p5 := fun hu => cl277 p4 hu
    let p6 := fun hu => cl410 hu a5
    let p7 := of_not_ne (fun hu => cl134 hu p5 p6)
    cl216 p3 p7
  have cl462 : col 28 = 1 → col 34 ≠ 1 → col 4 ≠ 0 → col 25 ≠ 1 → col 8 ≠ 0 → col 0 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl447 a0 hu a1 a2 a3)
    let p1 := fun hu => cl413 hu p0
    let p2 := of_not_ne (fun hu => cl138 hu a1 p1)
    let p3 := fun hu => cl363 hu p2
    let p4 := fun hu => cl251 hu p0
    let p5 := fun hu => cl211 hu a0
    let p6 := of_not_ne (fun hu => cl461 hu p3 p4 p5 a4 a6)
    let p7 := fun hu => cl241 hu p6
    let p8 := of_not_ne (fun hu => cl26 hu p7 p4)
    let p9 := fun hu => cl246 p8 hu
    let p10 := fun hu => cl367 hu a0
    let p11 := of_not_ne (fun hu => cl438 p6 hu a4 a5)
    let p12 := fun hu => cl350 p11 hu
    cl98 p9 p10 p12
  have cl463 : col 10 = 1 → col 29 ≠ 1 → col 28 = 0 → col 8 ≠ 0 → col 0 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl210 hu a2
    let p1 := fun hu => cl431 hu
    let p2 := of_not_ne (fun hu => cl438 a0 hu a3 a4)
    let p3 := of_not_ne (fun hu => cl448 p2 a2 a4 hu)
    let p4 := fun hu => cl314 hu p3
    let p5 := of_not_ne (fun hu => cl58 hu p1 p4)
    let p6 := fun hu => cl315 p5 hu
    let p7 := of_not_ne (fun hu => cl118 p6 a1 hu)
    let p8 := fun hu => cl215 hu p7
    let p9 := of_not_ne (fun hu => cl14 p0 hu p8)
    let p10 := fun hu => cl217 p9 hu
    let p11 := fun hu => cl410 hu a5
    let p12 := of_not_ne (fun hu => cl134 hu p10 p11)
    let p13 := fun hu => cl276 hu p12
    let p14 := fun hu => cl275 hu p7
    let p15 := of_not_ne (fun hu => cl38 p13 hu p14)
    let p16 := fun hu => cl271 p15 hu
    let p17 := fun hu => cl332 hu a5
    let p18 := of_not_ne (fun hu => cl66 hu p16 p17)
    let p19 := fun hu => cl327 p18 hu
    let p20 := fun hu => cl283 a0 hu
    let p21 := fun hu => cl192 hu p5
    let p22 := fun hu => cl187 hu p15
    let p23 := of_not_ne (fun hu => cl6 p21 p22 hu)
    let p24 := fun hu => cl197 p23 hu
    cl90 p19 p20 p24
  have cl464 : col 20 = 2 → col 9 ≠ 0 → col 23 ≠ 0 → col 10 ≠ 1 → col 29 ≠ 1 → col 28 = 0 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl431 hu
    let p1 := of_not_ne (fun hu => cl448 a0 a5 a6 hu)
    let p2 := fun hu => cl314 hu p1
    let p3 := of_not_ne (fun hu => cl58 hu p0 p2)
    let p4 := fun hu => cl192 hu p3
    let p5 := fun hu => cl315 p3 hu
    let p6 := of_not_ne (fun hu => cl118 p5 a4 hu)
    let p7 := fun hu => cl275 hu p6
    let p8 := of_not_ne (fun hu => cl38 a1 hu p7)
    let p9 := fun hu => cl187 hu p8
    let p10 := fun hu => cl281 hu a0
    let p11 := of_not_ne (fun hu => cl42 hu a3 p10)
    let p12 := fun hu => cl282 p11 hu
    let p13 := fun hu => cl240 hu p11
    let p14 := fun hu => cl366 hu a5
    let p15 := fun hu => cl350 a0 hu
    let p16 := of_not_ne (fun hu => cl98 p14 hu p15)
    let p17 := fun hu => cl247 hu p16
    let p18 := of_not_ne (fun hu => cl26 p13 p17 hu)
    let p19 := fun hu => cl245 p18 hu
    let p20 := of_not_ne (fun hu => cl94 a2 hu p19)
    let p21 := fun hu => cl361 hu p20
    let p22 := of_not_ne (fun hu => cl90 p12 p21 hu)
    let p23 := fun hu => cl197 hu p22
    cl6 p4 p9 p23
  have cl465 : col 29 = 2 → col 22 ≠ 1 → col 9 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl275 hu a0
    let p1 := of_not_ne (fun hu => cl38 a2 hu p0)
    let p2 := fun hu => cl271 p1 hu
    let p3 := of_not_ne (fun hu => cl66 hu p2 a3)
    let p4 := fun hu => cl327 p3 hu
    let p5 := fun hu => cl431 hu
    let p6 := fun hu => cl317 hu a0
    let p7 := of_not_ne (fun hu => cl58 hu p5 p6)
    let p8 := fun hu => cl192 hu p7
    let p9 := fun hu => cl187 hu p1
    let p10 := of_not_ne (fun hu => cl6 p8 p9 hu)
    let p11 := fun hu => cl197 p10 hu
    cl90 p4 a1 p11
  have cl466 : col 6 = 2 → col 20 ≠ 2 → col 10 ≠ 1 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl242 a0 hu
    let p1 := of_not_ne (fun hu => cl42 hu a2 p0)
    let p2 := fun hu => cl279 p1 hu
    let p3 := fun hu => cl248 a0 hu
    let p4 := of_not_ne (fun hu => cl98 a3 hu p3)
    let p5 := fun hu => cl349 hu p4
    cl82 p2 p5 a1
  have cl467 : col 20 ≠ 2 → col 23 ≠ 0 → col 10 ≠ 1 → col 21 ≠ 1 → col 32 ≠ 0 → col 24 ≠ 0 → col 7 ≠ 0 → col 8 ≠ 0 → col 0 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl431 hu
    let p2 := fun hu => cl466 hu a0 a2 a5
    let p3 := of_not_ne (fun hu => cl444 a2 a1 p2 a7 hu a9)
    let p4 := fun hu => cl317 hu p3
    let p5 := of_not_ne (fun hu => cl58 hu p1 p4)
    let p6 := fun hu => cl312 p5 hu
    let p7 := of_not_ne (fun hu => cl86 p6 a3 hu)
    let p8 := fun hu => cl353 p7 hu
    let p9 := of_not_ne (fun hu => cl110 hu p0 p8)
    let p10 := fun hu => cl378 p9 hu
    let p11 := fun hu => cl356 p7 hu
    let p12 := of_not_ne (fun hu => cl130 a4 hu p11)
    let p13 := fun hu => cl403 hu p12
    let p14 := of_not_ne (fun hu => cl126 p10 p13 hu)
    let p15 := fun hu => cl182 hu p14
    let p16 := of_not_ne (fun hu => cl2 hu a8 p15)
    let p17 := fun hu => cl177 p16 hu
    let p18 := fun hu => cl260 hu p14
    let p19 := of_not_ne (fun hu => cl30 a6 hu p18)
    let p20 := fun hu => cl253 p19 hu
    cl82 p17 p20 a0
  have cl468 : col 9 = 0 → col 29 ≠ 1 → col 3 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl276 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a3)
    let p2 := fun hu => cl217 hu p1
    let p3 := fun hu => cl273 a0 hu
    let p4 := of_not_ne (fun hu => cl118 p3 a1 hu)
    let p5 := fun hu => cl215 hu p4
    cl14 a2 p2 p5
  have cl469 : col 23 ≠ 0 → col 9 ≠ 0 → col 10 ≠ 1 → col 29 ≠ 1 → col 21 ≠ 1 → col 28 = 0 → col 8 ≠ 0 → col 0 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl464 hu a1 a0 a2 a3 a5 a7
    let p1 := fun hu => cl384 a5 hu
    let p2 := fun hu => cl366 hu a5
    let p3 := fun hu => cl255 hu a5
    cl467 p0 a0 a2 a4 p1 p2 p3 a6 a7 a8
  have cl470 : col 38 = 2 → col 28 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl460 hu a0 a1 a2
    let p2 := fun hu => cl416 hu a0
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl304 hu p3
    let p5 := fun hu => cl308 hu a2
    let p6 := of_not_ne (fun hu => cl54 hu p4 p5)
    let p7 := fun hu => cl228 hu p6
    let p8 := fun hu => cl239 hu a0
    let p9 := of_not_ne (fun hu => cl22 p7 hu p8)
    let p10 := fun hu => cl232 p9 hu
    let p11 := fun hu => cl344 hu a2
    let p12 := of_not_ne (fun hu => cl74 hu p10 p11)
    let p13 := fun hu => cl219 hu p12
    let p14 := fun hu => cl235 p9 hu
    let p15 := fun hu => cl296 hu a0
    let p16 := fun hu => cl437 hu p13 p14 p15 a1
    let p17 := fun hu => cl264 hu p6
    let p18 := fun hu => cl184 hu p3
    let p19 := fun hu => cl462 hu p16 p13 p14 p17 p18 a2
    let p20 := of_not_ne (fun hu => cl114 hu p19 a1)
    let p21 := fun hu => cl390 p20 hu
    let p22 := fun hu => cl450 p3 hu a0 a1 a2
    let p23 := of_not_ne (fun hu => cl150 p21 hu p22)
    let p24 := fun hu => cl397 hu p23
    let p25 := fun hu => cl210 hu p20
    let p26 := fun hu => cl410 hu a2
    let p27 := fun hu => cl468 hu p24 p25 p26
    let p28 := fun hu => cl463 hu p24 p20 p17 p18 a2
    let p29 := fun hu => cl358 hu p23
    let p30 := fun hu => cl332 hu a2
    let p31 := of_not_ne (fun hu => cl469 hu p27 p28 p24 p29 p20 p17 p18 p30)
    let p32 := fun hu => cl243 hu p31
    let p33 := fun hu => cl387 p20 hu
    let p34 := fun hu => cl363 p31 hu
    let p35 := of_not_ne (fun hu => cl138 p34 p16 hu)
    let p36 := fun hu => cl413 p35 hu
    let p37 := of_not_ne (fun hu => cl142 p33 hu p36)
    let p38 := fun hu => cl250 hu p37
    let p39 := of_not_ne (fun hu => cl26 p32 p38 hu)
    let p40 := fun hu => cl366 hu p20
    let p41 := of_not_ne (fun hu => cl466 p39 hu p28 p40)
    let p42 := of_not_ne (fun hu => cl448 p41 p20 p18 hu)
    let p43 := fun hu => cl314 hu p42
    let p44 := of_not_ne (fun hu => cl58 hu p0 p43)
    let p45 := fun hu => cl315 p44 hu
    let p46 := of_not_ne (fun hu => cl118 p45 p24 hu)
    let p47 := fun hu => cl192 hu p44
    let p48 := fun hu => cl300 hu p31
    let p49 := fun hu => cl430 hu
    let p50 := of_not_ne (fun hu => cl50 p48 p49 hu)
    let p51 := fun hu => cl191 hu p50
    let p52 := of_not_ne (fun hu => cl6 p47 hu p51)
    let p53 := fun hu => cl196 p52 hu
    cl465 p46 p53 p27 p30
  have cl471 : col 28 = 0 → col 0 ≠ 1 → col 20 = 2 → col 10 ≠ 1 → col 9 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl431 hu
    let p1 := of_not_ne (fun hu => cl448 a2 a0 a1 hu)
    let p2 := fun hu => cl314 hu p1
    let p3 := of_not_ne (fun hu => cl58 hu p0 p2)
    let p4 := fun hu => cl192 hu p3
    let p5 := fun hu => cl315 p3 hu
    let p6 := fun hu => cl390 a0 hu
    let p7 := fun hu => cl359 p1 hu
    let p8 := of_not_ne (fun hu => cl150 p6 hu p7)
    let p9 := fun hu => cl397 hu p8
    let p10 := of_not_ne (fun hu => cl118 p5 p9 hu)
    let p11 := fun hu => cl275 hu p10
    let p12 := of_not_ne (fun hu => cl38 a4 hu p11)
    let p13 := fun hu => cl187 hu p12
    let p14 := of_not_ne (fun hu => cl464 a2 a4 hu a3 p9 a0 a1)
    let p15 := fun hu => cl300 hu p14
    let p16 := fun hu => cl430 hu
    let p17 := of_not_ne (fun hu => cl50 p15 p16 hu)
    let p18 := fun hu => cl191 hu p17
    cl6 p4 p13 p18
  have cl472 : col 11 = 1 → col 28 = 1 → col 0 ≠ 1 → col 8 ≠ 0 → col 5 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl292 a0 hu
    let p1 := fun hu => cl289 a0 hu
    let p2 := of_not_ne (fun hu => cl462 a1 p0 hu p1 a3 a2 a5)
    let p3 := fun hu => cl219 p2 hu
    let p4 := fun hu => cl344 hu a5
    let p5 := of_not_ne (fun hu => cl74 p3 hu p4)
    let p6 := fun hu => cl232 hu p5
    let p7 := fun hu => cl222 p2 hu
    let p8 := of_not_ne (fun hu => cl102 p7 p1 hu)
    let p9 := fun hu => cl236 hu p8
    cl22 a4 p6 p9
  have cl473 : col 0 ≠ 1 → col 20 = 2 → col 10 ≠ 1 → col 9 ≠ 0 → col 11 ≠ 0 → col 5 ≠ 0 → col 28 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl332 hu a7
    let p1 := fun hu => cl471 hu a0 a1 a2 a3 p0
    let p2 := of_not_ne (fun hu => cl114 p1 hu a6)
    let p3 := fun hu => cl388 p2 hu
    let p4 := fun hu => cl430 hu
    let p5 := fun hu => cl179 hu a1
    let p6 := of_not_ne (fun hu => cl2 hu a0 p5)
    let p7 := fun hu => cl174 p6 hu
    let p8 := fun hu => cl472 hu p2 a0 p7 a5 a7
    let p9 := of_not_ne (fun hu => cl46 a4 p8 hu)
    let p10 := fun hu => cl287 p9 hu
    let p11 := of_not_ne (fun hu => cl50 hu p4 p10)
    let p12 := fun hu => cl300 p11 hu
    let p13 := fun hu => cl211 hu p2
    let p14 := of_not_ne (fun hu => cl461 a2 p12 hu p13 p7 a7)
    let p15 := fun hu => cl251 p14 hu
    let p16 := of_not_ne (fun hu => cl142 hu p3 p15)
    let p17 := fun hu => cl411 hu p16
    let p18 := fun hu => cl245 p14 hu
    let p19 := of_not_ne (fun hu => cl94 p12 hu p18)
    let p20 := fun hu => cl364 p19 hu
    let p21 := fun hu => cl293 p9 hu
    cl138 p17 p20 p21
  have cl474 : col 11 = 2 → col 28 = 1 → col 8 ≠ 0 → col 10 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl388 a1 hu
    let p1 := fun hu => cl430 hu
    let p2 := fun hu => cl287 a0 hu
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl300 p3 hu
    let p5 := fun hu => cl211 hu a1
    let p6 := of_not_ne (fun hu => cl461 a3 p4 hu p5 a2 a4)
    let p7 := fun hu => cl251 p6 hu
    let p8 := of_not_ne (fun hu => cl142 hu p0 p7)
    let p9 := fun hu => cl411 hu p8
    let p10 := fun hu => cl245 p6 hu
    let p11 := of_not_ne (fun hu => cl94 p4 hu p10)
    let p12 := fun hu => cl364 p11 hu
    let p13 := fun hu => cl293 a0 hu
    cl138 p9 p12 p13
  have cl475 : col 4 = 0 → col 25 ≠ 1 → col 5 ≠ 0 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl219 a0 hu
    let p1 := of_not_ne (fun hu => cl74 p0 hu a3)
    let p2 := fun hu => cl232 hu p1
    let p3 := fun hu => cl222 a0 hu
    let p4 := of_not_ne (fun hu => cl102 p3 a1 hu)
    let p5 := fun hu => cl236 hu p4
    cl22 a2 p2 p5
  have cl476 : col 28 = 1 → col 8 ≠ 0 → col 10 ≠ 1 → col 38 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl294 hu a3
    let p1 := fun hu => cl474 hu a0 a1 a2 a4
    let p2 := of_not_ne (fun hu => cl46 p0 hu p1)
    let p3 := fun hu => cl292 p2 hu
    let p4 := fun hu => cl289 p2 hu
    let p5 := fun hu => cl237 hu a3
    let p6 := fun hu => cl344 hu a4
    let p7 := fun hu => cl475 hu p4 p5 p6
    let p8 := of_not_ne (fun hu => cl447 a0 hu p3 p7 p4)
    let p9 := fun hu => cl251 hu p8
    let p10 := fun hu => cl211 hu a0
    let p11 := of_not_ne (fun hu => cl461 a2 hu p9 p10 a1 a4)
    let p12 := fun hu => cl413 hu p8
    let p13 := of_not_ne (fun hu => cl138 hu p3 p12)
    cl363 p11 p13
  have cl477 : col 20 = 2 → col 10 ≠ 1 → col 9 ≠ 0 → col 38 = 0 → col 28 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl281 hu a0
    let p2 := of_not_ne (fun hu => cl42 hu a1 p1)
    let p3 := fun hu => cl261 hu p2
    let p4 := fun hu => cl476 hu p3 a1 a3 a5
    let p5 := of_not_ne (fun hu => cl114 hu p4 a4)
    let p6 := fun hu => cl435 hu
    let p7 := fun hu => cl414 hu a3
    let p8 := fun hu => cl294 hu a3
    let p9 := fun hu => cl237 hu a3
    let p10 := of_not_ne (fun hu => cl473 hu a0 a1 a2 p8 p9 a4 a5)
    let p11 := fun hu => cl184 p10 hu
    let p12 := of_not_ne (fun hu => cl146 p7 p11 hu)
    let p13 := fun hu => cl383 hu p12
    let p14 := of_not_ne (fun hu => cl110 hu p6 p13)
    let p15 := fun hu => cl378 p14 hu
    let p16 := fun hu => cl254 hu a0
    let p17 := of_not_ne (fun hu => cl445 p5 p15 p16 hu)
    let p18 := fun hu => cl314 hu p17
    let p19 := of_not_ne (fun hu => cl58 hu p0 p18)
    let p20 := fun hu => cl315 p19 hu
    let p21 := fun hu => cl390 p5 hu
    let p22 := fun hu => cl359 p17 hu
    let p23 := of_not_ne (fun hu => cl150 p21 hu p22)
    let p24 := fun hu => cl397 hu p23
    let p25 := of_not_ne (fun hu => cl118 p20 p24 hu)
    let p26 := fun hu => cl332 hu a5
    let p27 := of_not_ne (fun hu => cl465 p25 hu a2 p26)
    let p28 := fun hu => cl361 p27 hu
    let p29 := fun hu => cl240 hu p2
    let p30 := fun hu => cl366 hu p5
    let p31 := fun hu => cl350 a0 hu
    let p32 := of_not_ne (fun hu => cl98 p30 hu p31)
    let p33 := fun hu => cl247 hu p32
    let p34 := of_not_ne (fun hu => cl26 p29 p33 hu)
    let p35 := fun hu => cl245 p34 hu
    let p36 := of_not_ne (fun hu => cl94 hu p28 p35)
    let p37 := fun hu => cl300 hu p36
    let p38 := fun hu => cl430 hu
    let p39 := fun hu => cl192 hu p19
    let p40 := fun hu => cl275 hu p25
    let p41 := of_not_ne (fun hu => cl38 a2 hu p40)
    let p42 := fun hu => cl187 hu p41
    let p43 := of_not_ne (fun hu => cl6 p39 p42 hu)
    let p44 := fun hu => cl191 p43 hu
    cl50 p37 p38 p44
  have cl478 : col 23 = 0 → col 6 ≠ 2 → col 35 ≠ 0 → col 11 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl363 a0 hu
    let p1 := fun hu => cl300 hu a0
    let p2 := fun hu => cl430 hu
    let p3 := of_not_ne (fun hu => cl50 p1 p2 hu)
    let p4 := fun hu => cl287 hu p3
    let p5 := of_not_ne (fun hu => cl46 a3 hu p4)
    let p6 := fun hu => cl292 p5 hu
    let p7 := fun hu => cl243 hu a0
    let p8 := of_not_ne (fun hu => cl26 p7 hu a1)
    let p9 := fun hu => cl250 p8 hu
    let p10 := of_not_ne (fun hu => cl142 a2 p9 hu)
    let p11 := fun hu => cl413 hu p10
    cl138 p0 p6 p11
  have cl479 : col 8 ≠ 0 → col 23 ≠ 0 → col 28 = 0 → col 20 ≠ 2 → col 10 ≠ 1 → col 9 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl390 a2 hu
    let p1 := fun hu => cl366 hu a2
    let p2 := fun hu => cl466 hu a3 a4 p1
    let p3 := fun hu => cl332 hu a6
    let p4 := of_not_ne (fun hu => cl444 a4 a1 p2 a0 hu p3)
    let p5 := fun hu => cl398 p4 hu
    let p6 := of_not_ne (fun hu => cl150 p0 hu p5)
    let p7 := fun hu => cl358 hu p6
    let p8 := fun hu => cl384 a2 hu
    let p9 := fun hu => cl255 hu a2
    let p10 := of_not_ne (fun hu => cl467 a3 a1 a4 p7 p8 p1 p9 a0 hu p3)
    let p11 := fun hu => cl178 p10 hu
    let p12 := of_not_ne (fun hu => cl82 hu p11 a3)
    let p13 := fun hu => cl279 hu p12
    let p14 := fun hu => cl175 p10 hu
    let p15 := of_not_ne (fun hu => cl34 a0 p14 hu)
    let p16 := fun hu => cl263 p15 hu
    cl42 p13 a4 p16
  have cl480 : col 28 = 0 → col 20 ≠ 2 → col 10 ≠ 1 → col 9 ≠ 0 → col 38 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl435 hu
    let p2 := fun hu => cl414 hu a4
    let p3 := fun hu => cl366 hu a0
    let p4 := fun hu => cl466 hu a1 a2 p3
    let p5 := fun hu => cl387 a0 hu
    let p6 := fun hu => cl294 hu a4
    let p7 := fun hu => cl478 hu p4 p5 p6
    let p8 := of_not_ne (fun hu => cl479 hu p7 a0 a1 a2 a3 a5)
    let p9 := fun hu => cl264 p8 hu
    let p10 := fun hu => cl308 hu a5
    let p11 := of_not_ne (fun hu => cl54 p9 hu p10)
    let p12 := fun hu => cl304 p11 hu
    let p13 := of_not_ne (fun hu => cl146 p2 p12 hu)
    let p14 := fun hu => cl383 hu p13
    let p15 := of_not_ne (fun hu => cl110 hu p1 p14)
    let p16 := fun hu => cl378 p15 hu
    let p17 := fun hu => cl174 hu p8
    let p18 := fun hu => cl185 hu p13
    let p19 := of_not_ne (fun hu => cl2 p17 hu p18)
    let p20 := fun hu => cl181 p19 hu
    let p21 := of_not_ne (fun hu => cl126 p16 p20 hu)
    let p22 := fun hu => cl384 a0 hu
    let p23 := of_not_ne (fun hu => cl442 p21 p22 hu)
    let p24 := fun hu => cl314 hu p23
    let p25 := of_not_ne (fun hu => cl58 hu p0 p24)
    let p26 := fun hu => cl315 p25 hu
    let p27 := fun hu => cl390 a0 hu
    let p28 := fun hu => cl359 p23 hu
    let p29 := of_not_ne (fun hu => cl150 p27 hu p28)
    let p30 := fun hu => cl397 hu p29
    let p31 := fun hu => cl267 p8 hu
    let p32 := fun hu => cl332 hu a5
    let p33 := of_not_ne (fun hu => cl66 p31 hu p32)
    let p34 := fun hu => cl328 p33 hu
    let p35 := fun hu => cl465 hu p34 a3 p32
    cl118 p26 p30 p35
  have cl481 : col 10 ≠ 1 → col 9 ≠ 0 → col 38 = 0 → col 28 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl477 hu a0 a1 a2 a3 a4
    let p1 := fun hu => cl480 hu p0 a0 a1 a2 a4
    let p2 := of_not_ne (fun hu => cl114 p1 hu a3)
    let p3 := of_not_ne (fun hu => cl476 p2 hu a0 a2 a4)
    let p4 := fun hu => cl174 hu p3
    let p5 := fun hu => cl414 hu a2
    let p6 := fun hu => cl264 p3 hu
    let p7 := fun hu => cl308 hu a4
    let p8 := of_not_ne (fun hu => cl54 p6 hu p7)
    let p9 := fun hu => cl304 p8 hu
    let p10 := of_not_ne (fun hu => cl146 p5 p9 hu)
    let p11 := fun hu => cl185 hu p10
    let p12 := of_not_ne (fun hu => cl2 p4 hu p11)
    let p13 := fun hu => cl178 p12 hu
    let p14 := of_not_ne (fun hu => cl82 hu p13 p0)
    let p15 := fun hu => cl252 hu p14
    let p16 := fun hu => cl256 hu p2
    let p17 := fun hu => cl435 hu
    let p18 := fun hu => cl383 hu p10
    let p19 := of_not_ne (fun hu => cl110 hu p17 p18)
    let p20 := fun hu => cl378 p19 hu
    let p21 := fun hu => cl181 p12 hu
    let p22 := of_not_ne (fun hu => cl126 p20 p21 hu)
    let p23 := fun hu => cl260 hu p22
    cl30 p15 p16 p23
  have cl482 : col 36 = 2 → col 31 ≠ 2 → col 0 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl383 hu a0
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl378 p2 hu
    let p4 := fun hu => cl185 hu a0
    let p5 := of_not_ne (fun hu => cl2 a2 hu p4)
    let p6 := fun hu => cl181 p5 hu
    cl126 p3 p6 a1
  have cl483 : col 20 ≠ 2 → col 7 ≠ 1 → col 10 = 1 → col 36 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl280 a2 hu
    let p1 := of_not_ne (fun hu => cl82 hu p0 a0)
    let p2 := fun hu => cl252 hu p1
    let p3 := of_not_ne (fun hu => cl30 p2 a1 hu)
    let p4 := fun hu => cl260 p3 hu
    let p5 := fun hu => cl177 hu p1
    let p6 := fun hu => cl482 hu p4 p5
    let p7 := of_not_ne (fun hu => cl146 a3 hu p6)
    let p8 := fun hu => cl184 hu p7
    let p9 := of_not_ne (fun hu => cl438 a2 a0 hu p8)
    let p10 := fun hu => cl304 hu p7
    let p11 := of_not_ne (fun hu => cl54 hu p10 a4)
    cl264 p9 p11
  have cl484 : col 11 = 2 → col 34 ≠ 0 → col 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl287 a0 hu
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl300 p2 hu
    let p4 := fun hu => cl293 a0 hu
    let p5 := of_not_ne (fun hu => cl138 a1 hu p4)
    let p6 := fun hu => cl364 hu p5
    cl94 p3 p6 a2
  have cl485 : col 28 = 1 → col 10 = 1 → col 38 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl367 hu a0
    let p1 := fun hu => cl256 hu a0
    let p2 := fun hu => cl414 hu a2
    let p3 := fun hu => cl308 hu a3
    let p4 := of_not_ne (fun hu => cl483 hu p1 a1 p2 p3)
    let p5 := fun hu => cl350 p4 hu
    let p6 := of_not_ne (fun hu => cl98 hu p0 p5)
    let p7 := fun hu => cl246 hu p6
    let p8 := fun hu => cl241 hu a1
    let p9 := of_not_ne (fun hu => cl26 p7 p8 hu)
    let p10 := fun hu => cl251 p9 hu
    let p11 := fun hu => cl294 hu a2
    let p12 := fun hu => cl388 a0 hu
    let p13 := of_not_ne (fun hu => cl142 hu p12 p10)
    let p14 := fun hu => cl411 hu p13
    let p15 := fun hu => cl245 p9 hu
    let p16 := fun hu => cl484 hu p14 p15
    let p17 := of_not_ne (fun hu => cl46 p11 hu p16)
    let p18 := fun hu => cl292 p17 hu
    let p19 := fun hu => cl289 p17 hu
    let p20 := of_not_ne (fun hu => cl447 a0 p10 p18 hu p19)
    let p21 := fun hu => cl237 hu a2
    let p22 := fun hu => cl344 hu a3
    cl475 p20 p19 p21 p22
  have cl487 : col 21 = 2 → col 37 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl314 hu a0
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl315 p2 hu
    let p4 := fun hu => cl359 a0 hu
    let p5 := of_not_ne (fun hu => cl150 a1 hu p4)
    let p6 := fun hu => cl397 hu p5
    cl118 p3 p6 a2
  have cl488 : col 36 = 1 → col 21 ≠ 2 → col 28 = 0 → col 10 = 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl184 hu a0
    let p1 := fun hu => cl448 hu a2 p0 a1
    let p2 := fun hu => cl304 hu a0
    let p3 := of_not_ne (fun hu => cl54 hu p2 a4)
    let p4 := fun hu => cl264 hu p3
    cl438 a3 p1 p4 p0
  have cl489 : col 9 ≠ 0 → col 38 = 0 → col 28 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl481 hu a0 a1 a2 a3)
    let p1 := fun hu => cl414 hu a1
    let p2 := fun hu => cl485 hu p0 a1 a3
    let p3 := of_not_ne (fun hu => cl114 hu p2 a2)
    let p4 := fun hu => cl390 p3 hu
    let p5 := fun hu => cl283 p0 hu
    let p6 := fun hu => cl332 hu a3
    let p7 := fun hu => cl465 hu p5 a0 p6
    let p8 := fun hu => cl487 hu p4 p7
    let p9 := fun hu => cl308 hu a3
    let p10 := fun hu => cl488 hu p8 p3 p0 p9
    let p11 := of_not_ne (fun hu => cl146 p1 p10 hu)
    let p12 := fun hu => cl384 p3 hu
    let p13 := fun hu => cl442 hu p12 p8
    let p14 := of_not_ne (fun hu => cl482 p11 p13 hu)
    let p15 := fun hu => cl174 p14 hu
    let p16 := fun hu => cl3 p14 hu
    let p17 := of_not_ne (fun hu => cl438 p0 hu p15 p16)
    cl448 p17 p3 p16 p8
  have cl490 : col 10 = 1 → col 21 ≠ 2 → col 28 = 0 → col 36 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl488 hu a1 a2 a0 a4
    let p1 := of_not_ne (fun hu => cl146 a3 p0 hu)
    let p2 := fun hu => cl384 a2 hu
    let p3 := fun hu => cl442 hu p2 a1
    let p4 := of_not_ne (fun hu => cl482 p1 p3 hu)
    let p5 := fun hu => cl174 p4 hu
    let p6 := fun hu => cl3 p4 hu
    let p7 := of_not_ne (fun hu => cl438 a0 hu p5 p6)
    cl448 p7 a2 p6 a1
  have cl491 : col 8 = 0 → col 31 ≠ 2 → col 36 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl264 a0 hu
    let p1 := of_not_ne (fun hu => cl54 p0 hu a3)
    let p2 := fun hu => cl174 hu a0
    let p3 := fun hu => cl482 hu a1 p2
    let p4 := of_not_ne (fun hu => cl146 a2 hu p3)
    cl304 p1 p4
  have cl492 : col 6 ≠ 2 → col 8 ≠ 0 → col 10 ≠ 1 → col 35 ≠ 0 → col 9 ≠ 1 → col 11 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl441 a2 a4 hu a0 a1 a6)
    cl478 p0 a0 a3 a5
  have cl493 : col 28 = 0 → col 9 = 0 → col 36 ≠ 0 → col 11 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl384 a0 hu
    let p1 := fun hu => cl390 a0 hu
    let p2 := fun hu => cl210 hu a0
    let p3 := fun hu => cl410 hu a4
    let p4 := of_not_ne (fun hu => cl468 a1 hu p2 p3)
    let p5 := fun hu => cl121 p4 hu
    let p6 := fun hu => cl487 hu p1 p5
    let p7 := fun hu => cl442 hu p0 p6
    let p8 := fun hu => cl308 hu a4
    let p9 := fun hu => cl491 hu p7 a2 p8
    let p10 := fun hu => cl490 hu p6 a0 a2 p8
    let p11 := fun hu => cl387 a0 hu
    let p12 := fun hu => cl39 a1 hu
    let p13 := fun hu => cl332 hu a4
    let p14 := of_not_ne (fun hu => cl492 hu p9 p10 p11 p12 a3 p13)
    let p15 := fun hu => cl366 hu a0
    let p16 := of_not_ne (fun hu => cl466 p14 hu p10 p15)
    let p17 := of_not_ne (fun hu => cl448 p16 a0 hu p6)
    let p18 := fun hu => cl184 p17 hu
    let p19 := fun hu => cl3 hu p17
    let p20 := fun hu => cl482 hu p7 p19
    cl146 a2 p18 p20
  have cl494 : col 28 ≠ 2 → col 41 = 2 → col 38 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl470 hu a0 a1
    let p1 := of_not_ne (fun hu => cl154 hu a2 p0)
    let p2 := of_not_ne (fun hu => cl489 hu p1 a0 a1)
    let p3 := fun hu => cl414 hu p1
    let p4 := fun hu => cl294 hu p1
    let p5 := fun hu => cl493 hu p2 p3 p4 a1
    let p6 := of_not_ne (fun hu => cl114 p5 hu a0)
    let p7 := fun hu => cl256 hu p6
    let p8 := fun hu => cl485 p6 hu p1 a1
    let p9 := of_not_ne (fun hu => cl476 p6 hu p8 p1 a1)
    let p10 := fun hu => cl308 hu a1
    let p11 := of_not_ne (fun hu => cl491 p9 hu p3 p10)
    let p12 := fun hu => cl260 hu p11
    let p13 := of_not_ne (fun hu => cl30 hu p7 p12)
    let p14 := fun hu => cl252 p13 hu
    let p15 := fun hu => cl174 hu p9
    let p16 := fun hu => cl182 hu p11
    let p17 := of_not_ne (fun hu => cl2 p15 hu p16)
    let p18 := fun hu => cl178 p17 hu
    let p19 := fun hu => cl261 p9 hu
    let p20 := of_not_ne (fun hu => cl42 p19 p8 hu)
    let p21 := fun hu => cl281 p20 hu
    cl82 p14 p18 p21
  have cl495 : col 25 = 1 → col 34 ≠ 1 → col 11 ≠ 0 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl370 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu p0 a3)
    let p2 := fun hu => cl375 p1 hu
    let p3 := fun hu => cl289 hu a0
    let p4 := of_not_ne (fun hu => cl46 a2 p3 hu)
    let p5 := fun hu => cl293 p4 hu
    cl138 p2 a1 p5
  have cl496 : col 8 = 0 → col 10 ≠ 1 → col 38 = 0 → col 40 ≠ 2 → col 37 ≠ 2 → col 35 ≠ 2 → col 26 ≠ 2 → col 24 ≠ 2 → col 4 ≠ 2 → col 3 ≠ 2 → col 33 ≠ 2 → col 18 ≠ 2 → col 16 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl414 hu a2
    let p2 := of_not_ne (fun hu => cl491 a0 hu p1 a13)
    let p3 := fun hu => cl380 hu p2
    let p4 := of_not_ne (fun hu => cl110 hu p0 p3)
    let p5 := fun hu => cl351 hu p4
    let p6 := fun hu => cl174 hu a0
    let p7 := fun hu => cl182 hu p2
    let p8 := of_not_ne (fun hu => cl2 p6 hu p7)
    let p9 := fun hu => cl178 p8 hu
    let p10 := fun hu => cl261 a0 hu
    let p11 := of_not_ne (fun hu => cl42 p10 a1 hu)
    let p12 := fun hu => cl281 p11 hu
    let p13 := of_not_ne (fun hu => cl82 hu p9 p12)
    let p14 := fun hu => cl348 p13 hu
    let p15 := of_not_ne (fun hu => cl98 p14 hu a7)
    let p16 := fun hu => cl247 hu p15
    let p17 := fun hu => cl242 hu p11
    let p18 := of_not_ne (fun hu => cl26 hu p16 p17)
    let p19 := fun hu => cl249 p18 hu
    let p20 := of_not_ne (fun hu => cl142 p19 hu a5)
    let p21 := fun hu => cl412 hu p20
    let p22 := fun hu => cl294 hu a2
    let p23 := fun hu => cl495 hu p21 p22 a6
    let p24 := fun hu => cl237 hu a2
    let p25 := fun hu => cl264 a0 hu
    let p26 := of_not_ne (fun hu => cl54 p25 hu a13)
    let p27 := fun hu => cl229 hu p26
    let p28 := of_not_ne (fun hu => cl22 p24 p27 hu)
    let p29 := fun hu => cl236 p28 hu
    let p30 := of_not_ne (fun hu => cl102 hu p23 p29)
    let p31 := fun hu => cl222 hu p30
    let p32 := of_not_ne (fun hu => cl18 p31 hu a8)
    let p33 := fun hu => cl220 p32 hu
    let p34 := of_not_ne (fun hu => cl74 hu p33 a11)
    let p35 := fun hu => cl339 p34 hu
    let p36 := of_not_ne (fun hu => cl162 p35 hu a3)
    let p37 := fun hu => cl406 hu p36
    let p38 := of_not_ne (fun hu => cl134 hu p37 a10)
    let p39 := fun hu => cl216 hu p38
    let p40 := of_not_ne (fun hu => cl14 p39 hu a9)
    let p41 := fun hu => cl214 p40 hu
    let p42 := fun hu => cl267 a0 hu
    let p43 := of_not_ne (fun hu => cl66 p42 hu a12)
    let p44 := fun hu => cl328 p43 hu
    let p45 := fun hu => cl276 hu p38
    let p46 := fun hu => cl465 hu p44 p45 a12
    let p47 := of_not_ne (fun hu => cl118 hu p41 p46)
    let p48 := fun hu => cl396 p47 hu
    let p49 := fun hu => cl487 hu p48 p46
    let p50 := of_not_ne (fun hu => cl86 p5 hu p49)
    let p51 := of_not_ne (fun hu => cl150 p48 hu a4)
    cl358 p50 p51
  have cl497 : col 0 = 1 → col 20 ≠ 2 → col 8 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl178 a0 hu
    let p1 := of_not_ne (fun hu => cl82 hu p0 a1)
    let p2 := fun hu => cl279 hu p1
    let p3 := fun hu => cl175 a0 hu
    let p4 := of_not_ne (fun hu => cl34 a2 p3 hu)
    let p5 := fun hu => cl263 p4 hu
    cl42 p2 a3 p5
  have cl498 : col 29 = 2 → col 23 ≠ 2 → col 9 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl465 a0 hu a2 a3)
    let p1 := fun hu => cl361 p0 hu
    let p2 := of_not_ne (fun hu => cl94 hu p1 a1)
    let p3 := fun hu => cl300 hu p2
    let p4 := fun hu => cl430 hu
    let p5 := fun hu => cl431 hu
    let p6 := fun hu => cl317 hu a0
    let p7 := of_not_ne (fun hu => cl58 hu p5 p6)
    let p8 := fun hu => cl192 hu p7
    let p9 := fun hu => cl275 hu a0
    let p10 := of_not_ne (fun hu => cl38 a2 hu p9)
    let p11 := fun hu => cl187 hu p10
    let p12 := of_not_ne (fun hu => cl6 p8 p11 hu)
    let p13 := fun hu => cl191 p12 hu
    cl50 p3 p4 p13
  have cl499 : col 29 ≠ 2 → col 21 ≠ 0 → col 29 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl118 hu a2 a0)
    let p1 := fun hu => cl396 p0 hu
    let p2 := fun hu => cl487 hu p1 a0
    let p3 := of_not_ne (fun hu => cl86 a1 hu p2)
    let p4 := of_not_ne (fun hu => cl150 p1 hu a3)
    cl358 p3 p4
  have cl500 : col 31 = 2 → col 6 ≠ 1 → col 29 ≠ 1 → col 9 ≠ 0 → col 8 ≠ 0 → col 10 ≠ 1 → col 37 ≠ 2 → col 24 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl380 hu a0
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl351 hu p2
    let p4 := of_not_ne (fun hu => cl499 hu p3 a2 a6)
    let p5 := of_not_ne (fun hu => cl498 p4 hu a3 a8)
    let p6 := fun hu => cl245 hu p5
    let p7 := of_not_ne (fun hu => cl26 hu a1 p6)
    let p8 := fun hu => cl240 p7 hu
    let p9 := of_not_ne (fun hu => cl42 p8 a5 hu)
    let p10 := fun hu => cl281 p9 hu
    let p11 := fun hu => cl497 hu p10 a4 a5
    let p12 := fun hu => cl182 hu a0
    let p13 := of_not_ne (fun hu => cl2 hu p11 p12)
    let p14 := fun hu => cl246 p7 hu
    let p15 := of_not_ne (fun hu => cl98 p14 hu a7)
    let p16 := fun hu => cl349 hu p15
    let p17 := of_not_ne (fun hu => cl82 hu p16 p10)
    cl177 p13 p17
  have cl501 : col 23 = 2 → col 31 ≠ 2 → col 6 ≠ 1 → col 8 ≠ 0 → col 10 ≠ 1 → col 32 ≠ 2 → col 24 ≠ 2 → col 7 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl245 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu a2 p0)
    let p2 := fun hu => cl240 p1 hu
    let p3 := of_not_ne (fun hu => cl42 p2 a4 hu)
    let p4 := fun hu => cl281 p3 hu
    let p5 := fun hu => cl96 hu a0
    let p6 := fun hu => cl246 p1 hu
    let p7 := of_not_ne (fun hu => cl98 p6 hu a6)
    let p8 := fun hu => cl349 hu p7
    let p9 := of_not_ne (fun hu => cl82 hu p8 p4)
    let p10 := fun hu => cl252 hu p9
    let p11 := of_not_ne (fun hu => cl30 p10 hu a7)
    let p12 := fun hu => cl259 p11 hu
    let p13 := of_not_ne (fun hu => cl126 hu p12 a1)
    let p14 := fun hu => cl402 p13 hu
    let p15 := fun hu => cl497 hu p4 a3 a4
    let p16 := of_not_ne (fun hu => cl467 p4 p5 a4 hu p14 p6 p10 a3 p15 a8)
    let p17 := of_not_ne (fun hu => cl130 p14 hu a5)
    cl355 p16 p17
  have cl502 : col 6 ≠ 1 → col 29 ≠ 1 → col 9 ≠ 0 → col 8 ≠ 0 → col 10 ≠ 1 → col 36 ≠ 0 → col 37 ≠ 2 → col 32 ≠ 2 → col 24 ≠ 2 → col 7 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl500 hu a0 a1 a2 a3 a4 a6 a8 a10
    let p1 := fun hu => cl501 hu p0 a0 a3 a4 a7 a8 a9 a10
    let p2 := fun hu => cl498 hu p1 a2 a10
    let p3 := of_not_ne (fun hu => cl449 hu a4 a0 a3 p2 a10)
    let p4 := fun hu => cl242 p3 hu
    let p5 := of_not_ne (fun hu => cl42 hu a4 p4)
    let p6 := fun hu => cl279 p5 hu
    let p7 := of_not_ne (fun hu => cl499 p2 hu a1 a6)
    let p8 := fun hu => cl354 p7 hu
    let p9 := of_not_ne (fun hu => cl130 p8 hu a7)
    let p10 := fun hu => cl403 hu p9
    let p11 := of_not_ne (fun hu => cl126 hu p10 p0)
    let p12 := fun hu => cl258 hu p11
    let p13 := of_not_ne (fun hu => cl30 p12 hu a9)
    let p14 := fun hu => cl253 p13 hu
    let p15 := fun hu => cl180 hu p11
    let p16 := fun hu => cl351 p7 hu
    let p17 := fun hu => cl435 hu
    let p18 := of_not_ne (fun hu => cl110 p16 p17 hu)
    let p19 := fun hu => cl383 p18 hu
    let p20 := of_not_ne (fun hu => cl146 a5 hu p19)
    let p21 := fun hu => cl184 hu p20
    let p22 := of_not_ne (fun hu => cl2 p15 p21 hu)
    let p23 := fun hu => cl179 p22 hu
    cl82 p6 p14 p23
  have cl503 : col 34 ≠ 1 → col 8 ≠ 0 → col 10 ≠ 1 → col 38 = 0 → col 40 ≠ 2 → col 37 ≠ 2 → col 35 ≠ 2 → col 32 ≠ 2 → col 26 ≠ 2 → col 24 ≠ 2 → col 7 ≠ 2 → col 4 ≠ 2 → col 3 ≠ 2 → col 33 ≠ 2 → col 18 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
    let p0 := fun hu => cl294 hu a3
    let p1 := fun hu => cl495 hu a0 p0 a8
    let p2 := fun hu => cl237 hu a3
    let p3 := fun hu => cl475 hu p1 p2 a14
    let p4 := of_not_ne (fun hu => cl18 p3 hu a11)
    let p5 := fun hu => cl220 p4 hu
    let p6 := of_not_ne (fun hu => cl74 hu p5 a14)
    let p7 := fun hu => cl339 p6 hu
    let p8 := of_not_ne (fun hu => cl162 p7 hu a4)
    let p9 := fun hu => cl406 hu p8
    let p10 := of_not_ne (fun hu => cl134 hu p9 a13)
    let p11 := fun hu => cl216 hu p10
    let p12 := of_not_ne (fun hu => cl14 p11 hu a12)
    let p13 := fun hu => cl214 p12 hu
    let p14 := fun hu => cl276 hu p10
    let p15 := fun hu => cl414 hu a3
    let p16 := of_not_ne (fun hu => cl502 hu p13 p14 a1 a2 p15 a5 a7 a9 a10 a15)
    let p17 := fun hu => cl247 p16 hu
    let p18 := of_not_ne (fun hu => cl98 hu p17 a9)
    let p19 := fun hu => cl348 hu p18
    let p20 := fun hu => cl250 p16 hu
    let p21 := of_not_ne (fun hu => cl142 hu p20 a6)
    let p22 := fun hu => cl411 hu p21
    let p23 := of_not_ne (fun hu => cl138 p22 a0 hu)
    let p24 := fun hu => cl365 hu p23
    let p25 := fun hu => cl498 hu p24 p14 a15
    let p26 := of_not_ne (fun hu => cl499 p25 hu p13 a5)
    let p27 := fun hu => cl354 p26 hu
    let p28 := of_not_ne (fun hu => cl130 p27 hu a7)
    let p29 := fun hu => cl403 hu p28
    let p30 := fun hu => cl88 p26 hu
    let p31 := fun hu => cl442 hu p27 p30
    let p32 := of_not_ne (fun hu => cl126 hu p29 p31)
    let p33 := fun hu => cl258 hu p32
    let p34 := of_not_ne (fun hu => cl30 p33 hu a10)
    let p35 := fun hu => cl253 p34 hu
    let p36 := fun hu => cl180 hu p32
    let p37 := fun hu => cl351 p26 hu
    let p38 := fun hu => cl435 hu
    let p39 := of_not_ne (fun hu => cl110 p37 p38 hu)
    let p40 := fun hu => cl383 p39 hu
    let p41 := of_not_ne (fun hu => cl146 p15 hu p40)
    let p42 := fun hu => cl184 hu p41
    let p43 := of_not_ne (fun hu => cl2 p36 p42 hu)
    let p44 := fun hu => cl179 p43 hu
    cl82 p19 p35 p44
  have cl504 : col 10 ≠ 1 → col 38 = 0 → col 40 ≠ 2 → col 37 ≠ 2 → col 35 ≠ 2 → col 32 ≠ 2 → col 26 ≠ 2 → col 24 ≠ 2 → col 7 ≠ 2 → col 4 ≠ 2 → col 3 ≠ 2 → col 33 ≠ 2 → col 18 ≠ 2 → col 16 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
    let p0 := fun hu => cl294 hu a1
    let p1 := fun hu => cl496 hu a0 a1 a2 a3 a4 a6 a7 a9 a10 a11 a12 a13 a14
    let p2 := of_not_ne (fun hu => cl503 hu p1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)
    let p3 := fun hu => cl292 hu p2
    let p4 := of_not_ne (fun hu => cl46 p0 p3 hu)
    let p5 := fun hu => cl139 hu p2
    let p6 := of_not_ne (fun hu => cl484 p4 p5 hu)
    let p7 := fun hu => cl96 hu p6
    let p8 := fun hu => cl245 hu p6
    let p9 := of_not_ne (fun hu => cl441 a0 hu p7 p8 p1 a13)
    let p10 := fun hu => cl277 p9 hu
    let p11 := of_not_ne (fun hu => cl134 hu p10 a11)
    let p12 := fun hu => cl405 p11 hu
    let p13 := fun hu => cl376 hu p2
    let p14 := of_not_ne (fun hu => cl106 hu p13 a6)
    let p15 := fun hu => cl369 hu p14
    let p16 := fun hu => cl290 p4 hu
    let p17 := of_not_ne (fun hu => cl102 p15 hu p16)
    let p18 := fun hu => cl223 hu p17
    let p19 := of_not_ne (fun hu => cl18 hu p18 a9)
    let p20 := fun hu => cl219 p19 hu
    let p21 := of_not_ne (fun hu => cl74 p20 hu a12)
    let p22 := fun hu => cl340 p21 hu
    cl162 p12 p22 a2
  have cl505 : col 23 = 2 → col 22 ≠ 1 → col 6 ≠ 1 → col 36 ≠ 0 → col 11 ≠ 0 → col 5 ≠ 0 → col 40 ≠ 2 → col 37 ≠ 2 → col 35 ≠ 2 → col 32 ≠ 2 → col 26 ≠ 2 → col 4 ≠ 2 → col 3 ≠ 2 → col 33 ≠ 2 → col 18 ≠ 2 → col 16 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 =>
    let p0 := fun hu => cl245 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu a2 p0)
    let p2 := fun hu => cl249 p1 hu
    let p3 := of_not_ne (fun hu => cl142 p2 hu a8)
    let p4 := fun hu => cl412 hu p3
    let p5 := fun hu => cl495 hu p4 a4 a10
    let p6 := fun hu => cl475 hu p5 a5 a14
    let p7 := of_not_ne (fun hu => cl18 p6 hu a11)
    let p8 := fun hu => cl220 p7 hu
    let p9 := of_not_ne (fun hu => cl74 hu p8 a14)
    let p10 := fun hu => cl339 p9 hu
    let p11 := of_not_ne (fun hu => cl162 p10 hu a6)
    let p12 := fun hu => cl406 hu p11
    let p13 := of_not_ne (fun hu => cl134 hu p12 a13)
    let p14 := fun hu => cl276 hu p13
    let p15 := fun hu => cl465 hu a1 p14 a15
    let p16 := fun hu => cl216 hu p13
    let p17 := of_not_ne (fun hu => cl14 p16 hu a12)
    let p18 := fun hu => cl214 p17 hu
    let p19 := of_not_ne (fun hu => cl499 p15 hu p18 a7)
    let p20 := fun hu => cl354 p19 hu
    let p21 := of_not_ne (fun hu => cl130 p20 hu a9)
    let p22 := fun hu => cl88 p19 hu
    let p23 := fun hu => cl442 hu p20 p22
    let p24 := fun hu => cl96 hu a0
    let p25 := fun hu => cl491 hu p23 a3 a16
    let p26 := of_not_ne (fun hu => cl443 p21 p23 p24 p0 p25 hu p22 a15)
    let p27 := fun hu => cl351 p19 hu
    let p28 := fun hu => cl435 hu
    let p29 := of_not_ne (fun hu => cl110 p27 p28 hu)
    let p30 := fun hu => cl383 p29 hu
    let p31 := of_not_ne (fun hu => cl146 a3 hu p30)
    cl184 p26 p31
  have cl506 : col 21 = 0 → col 0 ≠ 2 → col 36 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl354 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a3)
    let p2 := fun hu => cl403 hu p1
    let p3 := fun hu => cl88 a0 hu
    let p4 := fun hu => cl442 hu p0 p3
    let p5 := of_not_ne (fun hu => cl126 hu p2 p4)
    let p6 := fun hu => cl180 hu p5
    let p7 := fun hu => cl351 a0 hu
    let p8 := fun hu => cl435 hu
    let p9 := of_not_ne (fun hu => cl110 p7 p8 hu)
    let p10 := fun hu => cl383 p9 hu
    let p11 := of_not_ne (fun hu => cl146 a2 hu p10)
    let p12 := fun hu => cl184 hu p11
    cl2 p6 p12 a1
  have cl507 : col 25 = 1 → col 23 ≠ 2 → col 11 ≠ 0 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl289 hu a0
    let p1 := of_not_ne (fun hu => cl46 a2 p0 hu)
    let p2 := of_not_ne (fun hu => cl495 a0 hu a2 a3)
    let p3 := fun hu => cl139 hu p2
    cl484 p1 p3 a1
  have cl508 : col 38 = 0 → col 40 ≠ 2 → col 37 ≠ 2 → col 35 ≠ 2 → col 32 ≠ 2 → col 26 ≠ 2 → col 24 ≠ 2 → col 7 ≠ 2 → col 4 ≠ 2 → col 3 ≠ 2 → col 33 ≠ 2 → col 18 ≠ 2 → col 16 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let p0 := of_not_ne (fun hu => cl504 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)
    let p1 := fun hu => cl283 p0 hu
    let p2 := fun hu => cl241 hu p0
    let p3 := fun hu => cl414 hu a0
    let p4 := fun hu => cl294 hu a0
    let p5 := fun hu => cl237 hu a0
    let p6 := fun hu => cl505 hu p1 p2 p3 p4 p5 a1 a2 a3 a4 a5 a8 a9 a10 a11 a12 a13
    let p7 := fun hu => cl507 hu p6 p4 a5
    let p8 := fun hu => cl475 hu p7 p5 a11
    let p9 := of_not_ne (fun hu => cl18 p8 hu a8)
    let p10 := fun hu => cl220 p9 hu
    let p11 := of_not_ne (fun hu => cl74 hu p10 a11)
    let p12 := fun hu => cl339 p11 hu
    let p13 := of_not_ne (fun hu => cl162 p12 hu a1)
    let p14 := fun hu => cl406 hu p13
    let p15 := of_not_ne (fun hu => cl134 hu p14 a10)
    let p16 := fun hu => cl276 hu p15
    let p17 := fun hu => cl465 hu p1 p16 a12
    let p18 := fun hu => cl216 hu p15
    let p19 := of_not_ne (fun hu => cl14 p18 hu a9)
    let p20 := fun hu => cl214 p19 hu
    let p21 := of_not_ne (fun hu => cl499 p17 hu p20 a2)
    let p22 := of_not_ne (fun hu => cl506 p21 hu p3 a4)
    let p23 := fun hu => cl179 p22 hu
    let p24 := fun hu => cl5 hu p22
    let p25 := of_not_ne (fun hu => cl438 p0 p23 hu p24)
    let p26 := fun hu => cl182 p22 hu
    cl491 p25 p26 p3 a13
  have cl509 : col 21 = 0 → col 29 ≠ 1 → col 9 ≠ 0 → col 8 ≠ 0 → col 0 ≠ 1 → col 36 ≠ 0 → col 37 ≠ 2 → col 32 ≠ 2 → col 24 ≠ 2 → col 7 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl506 a0 hu a5 a7)
    let p1 := fun hu => cl179 p0 hu
    let p2 := fun hu => cl438 hu p1 a3 a4
    let p3 := of_not_ne (fun hu => cl502 hu a1 a2 a3 p2 a5 a6 a7 a8 a9 a10)
    let p4 := fun hu => cl247 p3 hu
    let p5 := of_not_ne (fun hu => cl98 hu p4 a8)
    let p6 := fun hu => cl348 hu p5
    let p7 := fun hu => cl354 a0 hu
    let p8 := of_not_ne (fun hu => cl130 p7 hu a7)
    let p9 := fun hu => cl403 hu p8
    let p10 := fun hu => cl88 a0 hu
    let p11 := fun hu => cl442 hu p7 p10
    let p12 := of_not_ne (fun hu => cl126 hu p9 p11)
    let p13 := fun hu => cl258 hu p12
    let p14 := of_not_ne (fun hu => cl30 p13 hu a9)
    let p15 := fun hu => cl253 p14 hu
    cl82 p6 p15 p1
  have cl510 : col 36 ≠ 0 → col 36 ≠ 2 → col 11 ≠ 2 → col 5 ≠ 2 → col 40 ≠ 2 → col 37 ≠ 2 → col 35 ≠ 2 → col 32 ≠ 2 → col 24 ≠ 2 → col 7 ≠ 2 → col 3 ≠ 2 → col 33 ≠ 2 → col 18 ≠ 2 → col 16 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
    let p0 := of_not_ne (fun hu => cl146 a0 hu a1)
    let p1 := fun hu => cl304 hu p0
    let p2 := of_not_ne (fun hu => cl54 hu p1 a14)
    let p3 := fun hu => cl228 hu p2
    let p4 := of_not_ne (fun hu => cl22 p3 hu a3)
    let p5 := fun hu => cl232 p4 hu
    let p6 := of_not_ne (fun hu => cl74 hu p5 a12)
    let p7 := fun hu => cl339 p6 hu
    let p8 := of_not_ne (fun hu => cl162 p7 hu a4)
    let p9 := fun hu => cl406 hu p8
    let p10 := of_not_ne (fun hu => cl134 hu p9 a11)
    let p11 := fun hu => cl216 hu p10
    let p12 := of_not_ne (fun hu => cl14 p11 hu a10)
    let p13 := fun hu => cl214 p12 hu
    let p14 := fun hu => cl276 hu p10
    let p15 := fun hu => cl264 hu p2
    let p16 := fun hu => cl184 hu p0
    let p17 := fun hu => cl509 hu p13 p14 p15 p16 a0 a5 a7 a8 a9 a13
    let p18 := of_not_ne (fun hu => cl499 hu p17 p13 a5)
    let p19 := of_not_ne (fun hu => cl498 p18 hu p14 a13)
    let p20 := fun hu => cl96 hu p19
    let p21 := fun hu => cl455 hu p20 a2
    let p22 := fun hu => cl365 p19 hu
    let p23 := of_not_ne (fun hu => cl138 hu p21 p22)
    let p24 := fun hu => cl411 p23 hu
    let p25 := of_not_ne (fun hu => cl465 p18 hu p14 a13)
    let p26 := fun hu => cl283 hu p25
    let p27 := of_not_ne (fun hu => cl502 hu p13 p14 p15 p26 a0 a5 a7 a8 a9 a13)
    let p28 := fun hu => cl250 p27 hu
    cl142 p24 p28 a6
  have cl511 : col 23 ≠ 0 → col 34 ≠ 0 → col 23 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl455 hu a0 a3
    let p1 := of_not_ne (fun hu => cl94 a0 a2 hu)
    let p2 := fun hu => cl365 p1 hu
    cl138 a1 p0 p2
  have cl512 : col 21 = 0 → col 29 ≠ 0 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl357 a0 hu
    let p1 := of_not_ne (fun hu => cl150 p0 hu a2)
    let p2 := fun hu => cl397 hu p1
    let p3 := fun hu => cl312 hu a0
    let p4 := fun hu => cl431 hu
    let p5 := of_not_ne (fun hu => cl58 p3 p4 hu)
    let p6 := fun hu => cl317 p5 hu
    cl118 a1 p2 p6
  have cl513 : col 36 ≠ 2 → col 13 ≠ 2 → col 11 ≠ 2 → col 5 ≠ 2 → col 40 ≠ 2 → col 37 ≠ 2 → col 35 ≠ 2 → col 32 ≠ 2 → col 24 ≠ 2 → col 7 ≠ 2 → col 3 ≠ 2 → col 33 ≠ 2 → col 18 ≠ 2 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let p0 := of_not_ne (fun hu => cl510 hu a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a1)
    let p1 := fun hu => cl303 hu p0
    let p2 := of_not_ne (fun hu => cl54 p1 hu a1)
    let p3 := fun hu => cl229 hu p2
    let p4 := of_not_ne (fun hu => cl22 hu p3 a3)
    let p5 := fun hu => cl231 p4 hu
    let p6 := of_not_ne (fun hu => cl74 p5 hu a12)
    let p7 := fun hu => cl340 p6 hu
    let p8 := of_not_ne (fun hu => cl162 hu p7 a4)
    let p9 := fun hu => cl405 hu p8
    let p10 := of_not_ne (fun hu => cl134 p9 hu a11)
    let p11 := fun hu => cl217 hu p10
    let p12 := of_not_ne (fun hu => cl14 hu p11 a10)
    let p13 := fun hu => cl213 p12 hu
    let p14 := fun hu => cl512 hu p13 a5
    let p15 := fun hu => cl381 hu p0
    let p16 := fun hu => cl435 hu
    let p17 := of_not_ne (fun hu => cl110 p15 p16 hu)
    let p18 := fun hu => cl353 hu p17
    let p19 := of_not_ne (fun hu => cl86 p14 hu p18)
    let p20 := fun hu => cl355 p19 hu
    let p21 := of_not_ne (fun hu => cl130 hu p20 a7)
    let p22 := fun hu => cl402 hu p21
    let p23 := fun hu => cl380 p17 hu
    let p24 := of_not_ne (fun hu => cl126 p22 hu p23)
    let p25 := fun hu => cl259 hu p24
    let p26 := of_not_ne (fun hu => cl30 hu p25 a9)
    let p27 := fun hu => cl252 p26 hu
    let p28 := fun hu => cl183 hu p0
    let p29 := fun hu => cl181 hu p24
    let p30 := of_not_ne (fun hu => cl2 p28 p29 hu)
    let p31 := fun hu => cl179 p30 hu
    let p32 := of_not_ne (fun hu => cl82 p27 hu p31)
    let p33 := fun hu => cl349 p32 hu
    let p34 := fun hu => cl265 hu p2
    let p35 := fun hu => cl176 p30 hu
    let p36 := of_not_ne (fun hu => cl34 hu p34 p35)
    let p37 := fun hu => cl267 p36 hu
    let p38 := of_not_ne (fun hu => cl66 p37 hu a13)
    let p39 := fun hu => cl328 p38 hu
    let p40 := fun hu => cl261 p36 hu
    let p41 := fun hu => cl453 hu p33 p39 p40 p31
    let p42 := of_not_ne (fun hu => cl98 hu p33 a8)
    let p43 := fun hu => cl246 hu p42
    let p44 := fun hu => cl280 hu p32
    let p45 := of_not_ne (fun hu => cl42 p40 p44 hu)
    let p46 := fun hu => cl242 hu p45
    let p47 := of_not_ne (fun hu => cl26 p43 hu p46)
    let p48 := fun hu => cl244 p47 hu
    let p49 := of_not_ne (fun hu => cl511 p41 hu p48 a2)
    let p50 := fun hu => cl250 p47 hu
    let p51 := of_not_ne (fun hu => cl142 hu p50 a6)
    cl411 p49 p51
  have cl514 : col 41 = 2 → col 38 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl494 hu a0 a1)
    let p1 := fun hu => cl395 p0 hu
    let p2 := fun hu => cl392 p0 hu
    let p3 := fun hu => cl389 p0 hu
    let p4 := fun hu => cl386 p0 hu
    let p5 := fun hu => cl374 hu p0
    let p6 := fun hu => cl368 hu p0
    let p7 := fun hu => cl257 hu p0
    let p8 := fun hu => cl227 hu p0
    let p9 := fun hu => cl212 hu p0
    let p10 := fun hu => cl410 hu a0
    let p11 := fun hu => cl344 hu a0
    let p12 := fun hu => cl332 hu a0
    let p13 := fun hu => cl308 hu a0
    let p14 := fun hu => cl508 hu p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    let p15 := of_not_ne (fun hu => cl154 p14 a1 hu)
    let p16 := fun hu => cl416 hu p15
    let p17 := fun hu => cl296 hu p15
    let p18 := fun hu => cl239 hu p15
    cl513 p16 p13 p17 p18 p1 p2 p3 p4 p6 p7 p9 p10 p11 p12
  have cl521 : col 13 ≠ 2 → col 16 ≠ 2 → col 21 ≠ 1 → col 21 ≠ 2 → col 28 = 0 → col 38 ≠ 1 → col 13 ≠ 1 → col 0 ≠ 1 → col 36 ≠ 0 → col 35 = 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl54 hu a6 a0)
    let p1 := fun hu => cl228 hu p0
    let p2 := fun hu => cl490 hu a3 a4 a8 a0
    let p3 := fun hu => cl251 hu a9
    let p4 := fun hu => cl264 hu p0
    let p5 := of_not_ne (fun hu => cl86 hu a2 a3)
    let p6 := fun hu => cl312 hu p5
    let p7 := fun hu => cl431 hu
    let p8 := of_not_ne (fun hu => cl58 p6 p7 hu)
    let p9 := fun hu => cl317 p8 hu
    let p10 := of_not_ne (fun hu => cl444 p2 hu p3 p4 p9 a1)
    let p11 := fun hu => cl144 hu a9
    let p12 := of_not_ne (fun hu => cl478 p10 p3 p11 hu)
    let p13 := fun hu => cl294 p12 hu
    let p14 := of_not_ne (fun hu => cl154 p13 a5 hu)
    let p15 := fun hu => cl239 hu p14
    let p16 := of_not_ne (fun hu => cl22 p1 hu p15)
    let p17 := fun hu => cl291 p12 hu
    let p18 := fun hu => cl413 hu a9
    let p19 := of_not_ne (fun hu => cl138 p17 hu p18)
    let p20 := fun hu => cl225 hu a4
    let p21 := fun hu => cl116 a4 hu
    let p22 := of_not_ne (fun hu => cl437 p19 p20 hu a10 p21)
    cl235 p16 p22
  have cl522 : col 8 ≠ 0 → col 10 ≠ 1 → col 5 ≠ 2 → col 16 ≠ 2 → col 8 ≠ 2 → col 4 ≠ 0 → col 18 ≠ 2 → col 41 ≠ 2 → col 29 ≠ 2 → col 35 = 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl34 a0 hu a4)
    let p1 := fun hu => cl268 p0 hu
    let p2 := of_not_ne (fun hu => cl66 hu p1 a3)
    let p3 := fun hu => cl330 p2 hu
    let p4 := of_not_ne (fun hu => cl166 p3 hu a7)
    let p5 := fun hu => cl343 hu p4
    let p6 := of_not_ne (fun hu => cl74 hu p5 a6)
    let p7 := fun hu => cl231 hu p6
    let p8 := fun hu => cl251 hu a9
    let p9 := of_not_ne (fun hu => cl444 a1 hu p8 a0 a8 a3)
    let p10 := fun hu => cl144 hu a9
    let p11 := of_not_ne (fun hu => cl478 p9 p8 p10 hu)
    let p12 := fun hu => cl291 p11 hu
    let p13 := fun hu => cl413 hu a9
    let p14 := of_not_ne (fun hu => cl138 p12 hu p13)
    let p15 := fun hu => cl389 hu a9
    let p16 := of_not_ne (fun hu => cl437 p14 a5 hu a10 p15)
    let p17 := fun hu => cl235 hu p16
    cl22 p7 p17 a2
  have cl523 : col 8 = 0 → col 5 ≠ 2 → col 16 ≠ 2 → col 0 = 2 → col 18 ≠ 2 → col 41 ≠ 2 → col 28 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl267 a0 hu
    let p1 := of_not_ne (fun hu => cl66 p0 hu a2)
    let p2 := fun hu => cl331 p1 hu
    let p3 := of_not_ne (fun hu => cl166 hu p2 a5)
    let p4 := fun hu => cl342 hu p3
    let p5 := of_not_ne (fun hu => cl74 p4 hu a4)
    let p6 := fun hu => cl232 hu p5
    let p7 := of_not_ne (fun hu => cl22 hu p6 a1)
    let p8 := fun hu => cl220 hu p5
    let p9 := fun hu => cl35 a0 hu
    let p10 := of_not_ne (fun hu => cl456 a3 p8 hu p9 a7 a6 a2)
    cl234 p7 p10
  have cl526 : col 5 = 1 → col 33 ≠ 2 → col 18 ≠ 2 → col 4 ≠ 0 → col 16 = 2 → col 29 ≠ 2 → col 41 ≠ 2 → col 35 = 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl235 a0 hu
    let p1 := fun hu => cl389 hu a7
    let p2 := fun hu => cl437 hu a3 p0 a8 p1
    let p3 := fun hu => cl413 hu a7
    let p4 := of_not_ne (fun hu => cl138 hu p2 p3)
    let p5 := fun hu => cl363 hu p4
    let p6 := fun hu => cl232 a0 hu
    let p7 := of_not_ne (fun hu => cl74 hu p6 a2)
    let p8 := fun hu => cl342 p7 hu
    let p9 := of_not_ne (fun hu => cl166 p8 hu a6)
    let p10 := fun hu => cl409 hu p9
    let p11 := of_not_ne (fun hu => cl134 hu p10 a1)
    let p12 := fun hu => cl276 hu p11
    let p13 := fun hu => cl272 hu a4
    let p14 := of_not_ne (fun hu => cl38 p12 hu p13)
    let p15 := fun hu => cl187 hu p14
    let p16 := fun hu => cl274 p14 hu
    let p17 := of_not_ne (fun hu => cl118 hu p16 a5)
    let p18 := fun hu => cl315 hu p17
    let p19 := fun hu => cl431 hu
    let p20 := of_not_ne (fun hu => cl58 p18 p19 hu)
    let p21 := fun hu => cl194 hu p20
    let p22 := of_not_ne (fun hu => cl6 hu p15 p21)
    let p23 := fun hu => cl195 p22 hu
    let p24 := fun hu => cl329 a4 hu
    let p25 := of_not_ne (fun hu => cl90 p23 hu p24)
    let p26 := fun hu => cl361 p25 hu
    let p27 := fun hu => cl189 p22 hu
    let p28 := fun hu => cl430 hu
    let p29 := of_not_ne (fun hu => cl50 p27 p28 hu)
    let p30 := fun hu => cl302 p29 hu
    cl94 p5 p26 p30
  have cl527 : col 33 ≠ 2 → col 28 = 1 → col 18 ≠ 2 → col 4 ≠ 0 → col 5 ≠ 2 → col 16 = 2 → col 29 ≠ 2 → col 41 ≠ 2 → col 35 = 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl373 hu a1
    let p1 := fun hu => cl526 hu a0 a2 a3 a5 a6 a7 a8 a9
    let p2 := of_not_ne (fun hu => cl22 hu p1 a4)
    let p3 := fun hu => cl234 p2 hu
    let p4 := fun hu => cl454 hu p0 p3 a9
    let p5 := fun hu => cl413 hu a8
    let p6 := of_not_ne (fun hu => cl138 p4 hu p5)
    let p7 := of_not_ne (fun hu => cl455 p6 hu a9)
    let p8 := fun hu => cl360 hu p7
    let p9 := fun hu => cl329 a5 hu
    let p10 := of_not_ne (fun hu => cl90 p8 hu p9)
    let p11 := fun hu => cl196 hu p10
    let p12 := fun hu => cl251 hu a8
    let p13 := fun hu => cl144 hu a8
    let p14 := of_not_ne (fun hu => cl478 p7 p12 p13 hu)
    let p15 := fun hu => cl285 p14 hu
    let p16 := fun hu => cl430 hu
    let p17 := of_not_ne (fun hu => cl50 p15 p16 hu)
    let p18 := fun hu => cl191 hu p17
    let p19 := of_not_ne (fun hu => cl6 hu p11 p18)
    let p20 := fun hu => cl231 p2 hu
    let p21 := of_not_ne (fun hu => cl74 p20 hu a2)
    let p22 := fun hu => cl343 p21 hu
    let p23 := of_not_ne (fun hu => cl166 hu p22 a7)
    let p24 := fun hu => cl408 hu p23
    let p25 := of_not_ne (fun hu => cl134 p24 hu a0)
    let p26 := fun hu => cl277 hu p25
    let p27 := fun hu => cl272 hu a5
    let p28 := of_not_ne (fun hu => cl38 hu p26 p27)
    cl186 p19 p28
  have cl528 : col 28 = 1 → col 18 ≠ 2 → col 4 ≠ 0 → col 5 ≠ 2 → col 16 = 2 → col 29 ≠ 2 → col 41 ≠ 2 → col 35 = 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl211 hu a0
    let p1 := of_not_ne (fun hu => cl527 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
    let p2 := fun hu => cl218 hu p1
    let p3 := of_not_ne (fun hu => cl14 hu p0 p2)
    let p4 := fun hu => cl213 p3 hu
    let p5 := of_not_ne (fun hu => cl118 p4 hu a5)
    let p6 := fun hu => cl274 hu p5
    let p7 := fun hu => cl272 hu a4
    let p8 := of_not_ne (fun hu => cl38 hu p6 p7)
    let p9 := fun hu => cl186 hu p8
    let p10 := fun hu => cl373 hu a0
    let p11 := fun hu => cl394 a0 hu
    let p12 := fun hu => cl407 p1 hu
    let p13 := of_not_ne (fun hu => cl162 hu p11 p12)
    let p14 := fun hu => cl339 hu p13
    let p15 := of_not_ne (fun hu => cl74 p14 hu a1)
    let p16 := fun hu => cl232 hu p15
    let p17 := of_not_ne (fun hu => cl22 hu p16 a3)
    let p18 := fun hu => cl234 p17 hu
    let p19 := fun hu => cl454 hu p10 p18 a8
    let p20 := fun hu => cl413 hu a7
    let p21 := of_not_ne (fun hu => cl138 p19 hu p20)
    let p22 := of_not_ne (fun hu => cl455 p21 hu a8)
    let p23 := fun hu => cl360 hu p22
    let p24 := fun hu => cl329 a4 hu
    let p25 := of_not_ne (fun hu => cl90 p23 hu p24)
    let p26 := fun hu => cl196 hu p25
    let p27 := fun hu => cl251 hu a7
    let p28 := fun hu => cl144 hu a7
    let p29 := of_not_ne (fun hu => cl478 p22 p27 p28 hu)
    let p30 := fun hu => cl285 p29 hu
    let p31 := fun hu => cl430 hu
    let p32 := of_not_ne (fun hu => cl50 p30 p31 hu)
    let p33 := fun hu => cl191 hu p32
    cl6 p9 p26 p33
  have cl529 : col 3 = 1 → col 18 ≠ 2 → col 4 ≠ 0 → col 5 ≠ 2 → col 16 = 2 → col 29 ≠ 2 → col 41 ≠ 2 → col 35 = 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl214 a0 hu
    let p1 := of_not_ne (fun hu => cl118 hu p0 a5)
    let p2 := fun hu => cl273 hu p1
    let p3 := fun hu => cl272 hu a4
    let p4 := of_not_ne (fun hu => cl38 p2 hu p3)
    let p5 := fun hu => cl187 hu p4
    let p6 := fun hu => cl315 hu p1
    let p7 := fun hu => cl431 hu
    let p8 := of_not_ne (fun hu => cl58 p6 p7 hu)
    let p9 := fun hu => cl194 hu p8
    let p10 := of_not_ne (fun hu => cl6 hu p5 p9)
    let p11 := fun hu => cl195 p10 hu
    let p12 := fun hu => cl329 a4 hu
    let p13 := of_not_ne (fun hu => cl90 p11 hu p12)
    let p14 := fun hu => cl361 p13 hu
    let p15 := fun hu => cl189 p10 hu
    let p16 := fun hu => cl430 hu
    let p17 := of_not_ne (fun hu => cl50 p15 p16 hu)
    let p18 := fun hu => cl302 p17 hu
    let p19 := of_not_ne (fun hu => cl94 hu p14 p18)
    let p20 := fun hu => cl363 p19 hu
    let p21 := fun hu => cl413 hu a7
    let p22 := of_not_ne (fun hu => cl138 p20 hu p21)
    let p23 := fun hu => cl389 hu a7
    let p24 := of_not_ne (fun hu => cl437 p22 a2 hu a8 p23)
    let p25 := fun hu => cl235 hu p24
    let p26 := of_not_ne (fun hu => cl22 hu p25 a3)
    let p27 := fun hu => cl231 p26 hu
    let p28 := of_not_ne (fun hu => cl74 p27 hu a1)
    let p29 := fun hu => cl343 p28 hu
    let p30 := of_not_ne (fun hu => cl166 hu p29 a6)
    let p31 := fun hu => cl408 hu p30
    let p32 := fun hu => cl217 a0 hu
    let p33 := fun hu => cl211 a0 hu
    let p34 := of_not_ne (fun hu => cl114 hu p33 p23)
    let p35 := fun hu => cl393 p34 hu
    let p36 := fun hu => cl340 p28 hu
    let p37 := of_not_ne (fun hu => cl162 p35 p36 hu)
    let p38 := fun hu => cl407 hu p37
    cl134 p31 p32 p38
  have cl530 : col 18 ≠ 2 → col 4 ≠ 0 → col 5 ≠ 2 → col 16 = 2 → col 29 ≠ 2 → col 41 ≠ 2 → col 35 = 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl528 hu a0 a1 a2 a3 a4 a5 a6 a7
    let p1 := fun hu => cl389 hu a6
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl210 hu p2
    let p4 := fun hu => cl529 hu a0 a1 a2 a3 a4 a5 a6 a7
    let p5 := of_not_ne (fun hu => cl14 p3 p4 hu)
    let p6 := fun hu => cl218 p5 hu
    let p7 := fun hu => cl526 hu p6 a0 a1 a3 a4 a5 a6 a7
    let p8 := of_not_ne (fun hu => cl22 hu p7 a2)
    let p9 := fun hu => cl231 p8 hu
    let p10 := of_not_ne (fun hu => cl74 p9 hu a0)
    let p11 := fun hu => cl343 p10 hu
    let p12 := of_not_ne (fun hu => cl166 hu p11 a5)
    let p13 := fun hu => cl408 hu p12
    let p14 := of_not_ne (fun hu => cl134 p13 hu p6)
    let p15 := fun hu => cl277 hu p14
    let p16 := fun hu => cl272 hu a3
    let p17 := of_not_ne (fun hu => cl38 hu p15 p16)
    let p18 := fun hu => cl186 hu p17
    let p19 := fun hu => cl220 hu p10
    let p20 := fun hu => cl234 p8 hu
    let p21 := fun hu => cl458 hu p19 p20 p1
    let p22 := fun hu => cl454 hu p21 p20 a7
    let p23 := fun hu => cl413 hu a6
    let p24 := of_not_ne (fun hu => cl138 p22 hu p23)
    let p25 := of_not_ne (fun hu => cl455 p24 hu a7)
    let p26 := fun hu => cl360 hu p25
    let p27 := fun hu => cl329 a3 hu
    let p28 := of_not_ne (fun hu => cl90 p26 hu p27)
    let p29 := fun hu => cl196 hu p28
    let p30 := fun hu => cl251 hu a6
    let p31 := fun hu => cl144 hu a6
    let p32 := of_not_ne (fun hu => cl478 p25 p30 p31 hu)
    let p33 := fun hu => cl285 p32 hu
    let p34 := fun hu => cl430 hu
    let p35 := of_not_ne (fun hu => cl50 p33 p34 hu)
    let p36 := fun hu => cl191 hu p35
    cl6 p18 p29 p36
  have cl531 : col 1 = 0 → col 23 ≠ 0 → col 22 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl195 a0 hu
    let p1 := of_not_ne (fun hu => cl90 p0 hu a2)
    let p2 := fun hu => cl361 p1 hu
    let p3 := fun hu => cl189 a0 hu
    let p4 := fun hu => cl430 hu
    let p5 := of_not_ne (fun hu => cl50 p3 p4 hu)
    let p6 := fun hu => cl302 p5 hu
    cl94 a1 p2 p6
  have cl533 : col 4 = 0 → col 28 ≠ 2 → col 11 ≠ 2 → col 34 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl222 a0 hu
    let p1 := of_not_ne (fun hu => cl454 a3 hu p0 a2)
    let p2 := fun hu => cl19 a0 hu
    cl458 p1 p2 p0 a1
  have cl536 : col 41 = 1 → col 33 ≠ 0 → col 40 ≠ 1 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl343 hu a0
    let p1 := of_not_ne (fun hu => cl74 hu p0 a3)
    let p2 := fun hu => cl339 p1 hu
    let p3 := fun hu => cl409 hu a0
    let p4 := of_not_ne (fun hu => cl134 a1 p3 hu)
    let p5 := fun hu => cl407 p4 hu
    cl162 p2 a2 p5
  have cl537 : col 36 ≠ 0 → col 20 ≠ 2 → col 8 = 0 → col 36 ≠ 1 → col 7 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl146 a0 a3 hu)
    let p1 := fun hu => cl174 hu a2
    let p2 := of_not_ne (fun hu => cl482 p0 hu p1)
    let p3 := fun hu => cl260 hu p2
    let p4 := of_not_ne (fun hu => cl30 hu a4 p3)
    let p5 := fun hu => cl185 hu p0
    let p6 := of_not_ne (fun hu => cl2 p1 hu p5)
    let p7 := fun hu => cl178 p6 hu
    let p8 := of_not_ne (fun hu => cl82 hu p7 a1)
    cl252 p4 p8
  have cl538 : col 39 = 2 → False := fun a0 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl338 hu a0
    let p2 := of_not_ne (fun hu => cl70 hu p0 p1)
    let p3 := fun hu => cl333 p2 hu
    let p4 := fun hu => cl429 hu
    let p5 := fun hu => cl422 a0 hu
    let p6 := of_not_ne (fun hu => cl170 p4 hu p5)
    let p7 := fun hu => cl400 hu p6
    let p8 := fun hu => cl436 hu
    cl122 p3 p7 p8
  have cl539 : col 39 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl428 hu
    let p1 := fun hu => cl538 hu
    cl158 p0 a0 p1
  have cl540 : col 38 = 1 → False := fun a0 =>
    let p0 := fun hu => cl418 a0 hu
    cl539 p0
  have cl543 : col 41 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl514 a0 hu)
    cl540 p0
  have cl544 : col 6 = 2 → col 28 = 1 → col 5 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl251 a0 hu
    let p1 := fun hu => cl540 hu
    let p2 := fun hu => cl239 a2 hu
    let p3 := of_not_ne (fun hu => cl154 hu p1 p2)
    let p4 := fun hu => cl294 hu p3
    let p5 := fun hu => cl388 a1 hu
    let p6 := of_not_ne (fun hu => cl142 hu p5 p0)
    let p7 := fun hu => cl411 hu p6
    let p8 := fun hu => cl245 a0 hu
    let p9 := fun hu => cl484 hu p7 p8
    let p10 := of_not_ne (fun hu => cl46 p4 hu p9)
    let p11 := fun hu => cl292 p10 hu
    let p12 := fun hu => cl289 p10 hu
    let p13 := of_not_ne (fun hu => cl447 a1 p0 p11 hu p12)
    let p14 := fun hu => cl24 hu a2
    let p15 := fun hu => cl233 a2 hu
    cl475 p13 p12 p14 p15
  have cl545 : col 11 = 1 → col 35 ≠ 2 → col 28 = 1 → col 5 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl292 a0 hu
    let p1 := fun hu => cl289 a0 hu
    let p2 := of_not_ne (fun hu => cl447 a2 a1 p0 hu p1)
    let p3 := fun hu => cl24 hu a3
    let p4 := fun hu => cl233 a3 hu
    cl475 p2 p1 p3 p4
  have cl546 : col 8 = 0 → col 10 ≠ 1 → col 36 ≠ 1 → col 7 ≠ 1 → col 5 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl540 hu
    let p1 := fun hu => cl239 a4 hu
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl414 hu p2
    let p4 := fun hu => cl261 a0 hu
    let p5 := of_not_ne (fun hu => cl42 p4 a1 hu)
    let p6 := fun hu => cl281 p5 hu
    let p7 := fun hu => cl230 a4 hu
    cl537 p3 p6 a0 a2 a3 p7
  have cl547 : col 35 ≠ 2 → col 13 = 1 → col 28 = 1 → col 5 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl388 a2 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a0)
    let p2 := fun hu => cl249 hu p1
    let p3 := fun hu => cl544 hu a2 a3
    let p4 := of_not_ne (fun hu => cl26 p2 hu p3)
    let p5 := fun hu => cl241 p4 hu
    let p6 := fun hu => cl540 hu
    let p7 := fun hu => cl239 a3 hu
    let p8 := of_not_ne (fun hu => cl154 hu p6 p7)
    let p9 := fun hu => cl294 hu p8
    let p10 := fun hu => cl545 hu a0 a2 a3
    let p11 := of_not_ne (fun hu => cl46 p9 p10 hu)
    let p12 := fun hu => cl411 hu p1
    let p13 := of_not_ne (fun hu => cl484 p11 p12 hu)
    let p14 := fun hu => cl96 hu p13
    let p15 := fun hu => cl304 a1 hu
    let p16 := fun hu => cl256 hu a2
    let p17 := fun hu => cl546 hu p5 p15 p16 a3
    let p18 := fun hu => cl265 hu a1
    let p19 := of_not_ne (fun hu => cl34 p17 p18 hu)
    let p20 := fun hu => cl269 p19 hu
    let p21 := of_not_ne (fun hu => cl441 p5 hu p14 p3 p17 p20)
    let p22 := fun hu => cl307 a1 hu
    let p23 := fun hu => cl543 hu
    let p24 := of_not_ne (fun hu => cl166 hu p22 p23)
    let p25 := fun hu => cl330 hu p24
    let p26 := of_not_ne (fun hu => cl66 p25 hu p20)
    cl271 p21 p26
  have cl548 : col 13 = 1 → col 10 ≠ 1 → col 28 = 1 → col 5 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl544 hu a2 a3
    let p1 := fun hu => cl304 a0 hu
    let p2 := fun hu => cl256 hu a2
    let p3 := fun hu => cl546 hu a1 p1 p2 a3
    let p4 := of_not_ne (fun hu => cl547 hu a0 a2 a3)
    let p5 := fun hu => cl144 hu p4
    let p6 := fun hu => cl540 hu
    let p7 := fun hu => cl239 a3 hu
    let p8 := of_not_ne (fun hu => cl154 hu p6 p7)
    let p9 := fun hu => cl294 hu p8
    let p10 := fun hu => cl265 hu a0
    let p11 := of_not_ne (fun hu => cl34 p3 p10 hu)
    let p12 := fun hu => cl269 p11 hu
    let p13 := of_not_ne (fun hu => cl492 p0 p3 a1 p5 hu p9 p12)
    let p14 := fun hu => cl307 a0 hu
    let p15 := fun hu => cl543 hu
    let p16 := of_not_ne (fun hu => cl166 hu p14 p15)
    let p17 := fun hu => cl330 hu p16
    let p18 := of_not_ne (fun hu => cl66 p17 hu p12)
    cl271 p13 p18
  have cl549 : col 23 = 0 → col 28 = 1 → col 5 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl544 hu a1 a2
    let p1 := fun hu => cl540 hu
    let p2 := fun hu => cl239 a2 hu
    let p3 := of_not_ne (fun hu => cl154 hu p1 p2)
    let p4 := fun hu => cl294 hu p3
    let p5 := of_not_ne (fun hu => cl478 a0 p0 hu p4)
    let p6 := fun hu => cl144 p5 hu
    let p7 := fun hu => cl363 a0 hu
    let p8 := fun hu => cl96 a0 hu
    let p9 := fun hu => cl484 hu p7 p8
    let p10 := of_not_ne (fun hu => cl46 p4 hu p9)
    let p11 := fun hu => cl292 p10 hu
    let p12 := fun hu => cl289 p10 hu
    let p13 := of_not_ne (fun hu => cl447 a1 p6 p11 hu p12)
    let p14 := fun hu => cl24 hu a2
    let p15 := fun hu => cl233 a2 hu
    cl475 p13 p12 p14 p15
  have cl550 : col 6 = 1 → col 28 = 1 → col 5 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl241 a0 hu
    let p1 := fun hu => cl548 hu p0 a1 a2
    let p2 := fun hu => cl230 a2 hu
    let p3 := of_not_ne (fun hu => cl54 hu p1 p2)
    let p4 := fun hu => cl306 p3 hu
    let p5 := fun hu => cl543 hu
    let p6 := of_not_ne (fun hu => cl166 p4 hu p5)
    let p7 := fun hu => cl394 a1 hu
    let p8 := fun hu => cl233 a2 hu
    let p9 := of_not_ne (fun hu => cl536 p6 hu p7 p8)
    let p10 := fun hu => cl276 hu p9
    let p11 := fun hu => cl549 hu a1 a2
    let p12 := fun hu => cl29 a0 hu
    let p13 := fun hu => cl264 hu p3
    let p14 := fun hu => cl216 hu p9
    let p15 := fun hu => cl211 hu a1
    let p16 := of_not_ne (fun hu => cl14 p14 p15 hu)
    let p17 := fun hu => cl215 p16 hu
    let p18 := of_not_ne (fun hu => cl444 p0 p11 p12 p13 p17 hu)
    let p19 := fun hu => cl272 hu p18
    let p20 := of_not_ne (fun hu => cl38 p10 hu p19)
    let p21 := fun hu => cl274 p20 hu
    let p22 := of_not_ne (fun hu => cl118 hu p21 p17)
    let p23 := fun hu => cl315 hu p22
    let p24 := fun hu => cl431 hu
    let p25 := fun hu => cl244 a0 hu
    let p26 := of_not_ne (fun hu => cl94 p11 p25 hu)
    let p27 := fun hu => cl362 hu p26
    let p28 := fun hu => cl531 hu p11 p27
    let p29 := fun hu => cl187 hu p20
    let p30 := of_not_ne (fun hu => cl6 p28 p29 hu)
    let p31 := fun hu => cl194 p30 hu
    cl58 p23 p24 p31
  have cl551 : col 28 = 1 → col 5 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl550 hu a0 a1
    let p1 := fun hu => cl544 hu a0 a1
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl246 p2 hu
    let p4 := fun hu => cl367 hu a0
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    let p6 := fun hu => cl350 hu p5
    let p7 := fun hu => cl256 hu a0
    let p8 := fun hu => cl540 hu
    let p9 := fun hu => cl239 a1 hu
    let p10 := of_not_ne (fun hu => cl154 hu p8 p9)
    let p11 := fun hu => cl414 hu p10
    let p12 := fun hu => cl230 a1 hu
    let p13 := fun hu => cl483 p6 p7 hu p11 p12
    let p14 := fun hu => cl548 hu p13 a0 a1
    let p15 := of_not_ne (fun hu => cl54 hu p14 p12)
    let p16 := fun hu => cl306 p15 hu
    let p17 := fun hu => cl543 hu
    let p18 := of_not_ne (fun hu => cl166 p16 hu p17)
    let p19 := fun hu => cl394 a0 hu
    let p20 := fun hu => cl233 a1 hu
    let p21 := of_not_ne (fun hu => cl536 p18 hu p19 p20)
    let p22 := fun hu => cl276 hu p21
    let p23 := fun hu => cl549 hu a0 a1
    let p24 := fun hu => cl264 hu p15
    let p25 := fun hu => cl216 hu p21
    let p26 := fun hu => cl211 hu a0
    let p27 := of_not_ne (fun hu => cl14 p25 p26 hu)
    let p28 := fun hu => cl215 p27 hu
    let p29 := of_not_ne (fun hu => cl444 p13 p23 p1 p24 p28 hu)
    let p30 := fun hu => cl272 hu p29
    let p31 := of_not_ne (fun hu => cl38 p22 hu p30)
    let p32 := fun hu => cl274 p31 hu
    let p33 := of_not_ne (fun hu => cl118 hu p32 p28)
    let p34 := fun hu => cl315 hu p33
    let p35 := fun hu => cl431 hu
    let p36 := fun hu => cl240 p2 hu
    let p37 := of_not_ne (fun hu => cl42 p36 p13 hu)
    let p38 := fun hu => cl284 p37 hu
    let p39 := fun hu => cl531 hu p23 p38
    let p40 := fun hu => cl187 hu p31
    let p41 := of_not_ne (fun hu => cl6 p39 p40 hu)
    let p42 := fun hu => cl194 p41 hu
    cl58 p34 p35 p42
  have cl552 : col 9 = 1 → col 29 ≠ 2 → col 1 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl274 a0 hu
    let p1 := of_not_ne (fun hu => cl118 hu p0 a1)
    let p2 := fun hu => cl315 hu p1
    let p3 := fun hu => cl431 hu
    let p4 := fun hu => cl187 hu a0
    let p5 := of_not_ne (fun hu => cl6 a2 p4 hu)
    let p6 := fun hu => cl194 p5 hu
    cl58 p2 p3 p6
  have cl553 : col 31 = 0 → col 21 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl402 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a2)
    let p2 := fun hu => cl355 hu p1
    let p3 := fun hu => cl378 hu a0
    let p4 := fun hu => cl435 hu
    let p5 := of_not_ne (fun hu => cl110 p3 p4 hu)
    let p6 := fun hu => cl353 hu p5
    cl86 a1 p2 p6
  have cl554 : col 6 = 1 → col 34 ≠ 1 → col 35 ≠ 2 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl250 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a2)
    let p2 := fun hu => cl411 hu p1
    let p3 := fun hu => cl244 a0 hu
    let p4 := of_not_ne (fun hu => cl94 a3 p3 hu)
    let p5 := fun hu => cl365 p4 hu
    cl138 p2 a1 p5
  have cl555 : col 29 ≠ 2 → col 1 ≠ 0 → col 23 ≠ 0 → col 4 ≠ 0 → col 33 ≠ 1 → col 0 ≠ 1 → col 9 ≠ 2 → col 6 ≠ 2 → col 10 ≠ 1 → col 5 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl552 hu a0 a1
    let p1 := of_not_ne (fun hu => cl38 hu p0 a6)
    let p2 := fun hu => cl273 p1 hu
    let p3 := of_not_ne (fun hu => cl118 p2 hu a0)
    let p4 := fun hu => cl214 hu p3
    let p5 := fun hu => cl276 p1 hu
    let p6 := of_not_ne (fun hu => cl134 p5 a4 hu)
    let p7 := fun hu => cl218 hu p6
    let p8 := of_not_ne (fun hu => cl14 hu p4 p7)
    let p9 := fun hu => cl210 p8 hu
    let p10 := fun hu => cl551 hu a9
    let p11 := of_not_ne (fun hu => cl114 p9 p10 hu)
    let p12 := fun hu => cl392 p11 hu
    let p13 := fun hu => cl512 hu p2 p12
    let p14 := fun hu => cl386 p11 hu
    let p15 := fun hu => cl553 hu p13 p14
    let p16 := fun hu => cl227 hu p11
    let p17 := of_not_ne (fun hu => cl18 a3 hu p16)
    let p18 := fun hu => cl223 p17 hu
    let p19 := fun hu => cl236 a9 hu
    let p20 := of_not_ne (fun hu => cl102 hu p18 p19)
    let p21 := fun hu => cl369 p20 hu
    let p22 := fun hu => cl374 hu p11
    let p23 := of_not_ne (fun hu => cl106 p21 hu p22)
    let p24 := fun hu => cl376 p23 hu
    let p25 := fun hu => cl389 p11 hu
    let p26 := fun hu => cl554 hu p24 p25 a2
    let p27 := of_not_ne (fun hu => cl26 hu p26 a7)
    let p28 := fun hu => cl246 p27 hu
    let p29 := fun hu => cl368 hu p11
    let p30 := of_not_ne (fun hu => cl98 p28 hu p29)
    let p31 := fun hu => cl349 hu p30
    let p32 := fun hu => cl240 p27 hu
    let p33 := of_not_ne (fun hu => cl42 p32 a8 hu)
    let p34 := fun hu => cl281 p33 hu
    let p35 := of_not_ne (fun hu => cl82 hu p31 p34)
    let p36 := fun hu => cl252 hu p35
    let p37 := fun hu => cl257 hu p11
    let p38 := of_not_ne (fun hu => cl30 p36 hu p37)
    let p39 := fun hu => cl259 p38 hu
    let p40 := fun hu => cl177 hu p35
    let p41 := of_not_ne (fun hu => cl2 p40 a5 hu)
    let p42 := fun hu => cl182 p41 hu
    cl126 p15 p39 p42
  have cl556 : col 28 = 2 → col 21 ≠ 0 → col 23 ≠ 0 → col 4 ≠ 0 → col 0 ≠ 1 → col 6 ≠ 2 → col 10 ≠ 1 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl386 a0 hu
    let p1 := fun hu => cl553 hu a1 p0
    let p2 := fun hu => cl227 hu a0
    let p3 := of_not_ne (fun hu => cl18 a3 hu p2)
    let p4 := fun hu => cl223 p3 hu
    let p5 := of_not_ne (fun hu => cl102 hu p4 a7)
    let p6 := fun hu => cl369 p5 hu
    let p7 := fun hu => cl374 hu a0
    let p8 := of_not_ne (fun hu => cl106 p6 hu p7)
    let p9 := fun hu => cl376 p8 hu
    let p10 := fun hu => cl389 a0 hu
    let p11 := fun hu => cl554 hu p9 p10 a2
    let p12 := of_not_ne (fun hu => cl26 hu p11 a5)
    let p13 := fun hu => cl246 p12 hu
    let p14 := fun hu => cl368 hu a0
    let p15 := of_not_ne (fun hu => cl98 p13 hu p14)
    let p16 := fun hu => cl349 hu p15
    let p17 := fun hu => cl240 p12 hu
    let p18 := of_not_ne (fun hu => cl42 p17 a6 hu)
    let p19 := fun hu => cl281 p18 hu
    let p20 := of_not_ne (fun hu => cl82 hu p16 p19)
    let p21 := fun hu => cl252 hu p20
    let p22 := fun hu => cl257 hu a0
    let p23 := of_not_ne (fun hu => cl30 p21 hu p22)
    let p24 := fun hu => cl259 p23 hu
    let p25 := fun hu => cl177 hu p20
    let p26 := of_not_ne (fun hu => cl2 p25 a4 hu)
    let p27 := fun hu => cl182 p26 hu
    cl126 p1 p24 p27
  have cl557 : col 23 ≠ 0 → col 4 ≠ 0 → col 33 ≠ 1 → col 0 ≠ 1 → col 22 ≠ 2 → col 9 ≠ 2 → col 6 ≠ 2 → col 10 ≠ 1 → col 5 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl531 hu a0 a4
    let p1 := of_not_ne (fun hu => cl555 hu p0 a0 a1 a2 a3 a5 a6 a7 a8)
    let p2 := fun hu => cl120 hu p1
    let p3 := fun hu => cl398 p1 hu
    let p4 := fun hu => cl512 hu p2 p3
    let p5 := fun hu => cl551 hu a8
    let p6 := fun hu => cl236 a8 hu
    let p7 := fun hu => cl556 hu p4 a0 a1 a3 a6 a7 p6
    let p8 := of_not_ne (fun hu => cl114 hu p5 p7)
    let p9 := fun hu => cl390 p8 hu
    let p10 := of_not_ne (fun hu => cl150 p9 hu p3)
    let p11 := fun hu => cl358 hu p10
    let p12 := of_not_ne (fun hu => cl86 p4 p11 hu)
    let p13 := fun hu => cl356 p12 hu
    let p14 := fun hu => cl553 hu p4 p13
    let p15 := fun hu => cl384 p8 hu
    let p16 := of_not_ne (fun hu => cl130 p15 hu p13)
    let p17 := fun hu => cl403 hu p16
    let p18 := of_not_ne (fun hu => cl126 p14 p17 hu)
    let p19 := fun hu => cl182 hu p18
    let p20 := of_not_ne (fun hu => cl2 hu a3 p19)
    let p21 := fun hu => cl177 p20 hu
    let p22 := fun hu => cl255 hu p8
    let p23 := fun hu => cl260 hu p18
    let p24 := of_not_ne (fun hu => cl30 p22 hu p23)
    let p25 := fun hu => cl253 p24 hu
    let p26 := of_not_ne (fun hu => cl82 p21 p25 hu)
    let p27 := fun hu => cl281 hu p26
    let p28 := of_not_ne (fun hu => cl42 hu a7 p27)
    let p29 := fun hu => cl240 hu p28
    let p30 := fun hu => cl366 hu p8
    let p31 := fun hu => cl350 p26 hu
    let p32 := of_not_ne (fun hu => cl98 p30 hu p31)
    let p33 := fun hu => cl247 hu p32
    cl26 p29 p33 a6
  have cl558 : col 16 = 2 → col 6 ≠ 2 → col 10 ≠ 1 → col 8 ≠ 0 → col 5 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl269 hu a0
    let p1 := of_not_ne (fun hu => cl34 a3 hu p0)
    let p2 := fun hu => cl265 p1 hu
    let p3 := fun hu => cl230 a4 hu
    let p4 := of_not_ne (fun hu => cl54 hu p2 p3)
    let p5 := fun hu => cl306 p4 hu
    let p6 := fun hu => cl332 a0 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl343 hu p7
    let p9 := fun hu => cl233 a4 hu
    let p10 := of_not_ne (fun hu => cl74 hu p8 p9)
    let p11 := fun hu => cl219 hu p10
    let p12 := fun hu => cl409 hu p7
    let p13 := fun hu => cl175 hu p1
    let p14 := fun hu => cl329 a0 hu
    let p15 := fun hu => cl272 hu a0
    let p16 := of_not_ne (fun hu => cl557 hu p11 p12 p13 p14 p15 a1 a2 a4)
    let p17 := fun hu => cl243 hu p16
    let p18 := of_not_ne (fun hu => cl26 p17 hu a1)
    let p19 := fun hu => cl247 p18 hu
    let p20 := fun hu => cl540 hu
    let p21 := fun hu => cl239 a4 hu
    let p22 := of_not_ne (fun hu => cl154 hu p20 p21)
    let p23 := fun hu => cl294 hu p22
    let p24 := of_not_ne (fun hu => cl478 p16 a1 hu p23)
    let p25 := fun hu => cl387 hu p24
    let p26 := fun hu => cl551 hu a4
    let p27 := of_not_ne (fun hu => cl114 p25 p26 hu)
    let p28 := fun hu => cl368 hu p27
    let p29 := of_not_ne (fun hu => cl98 hu p19 p28)
    let p30 := fun hu => cl348 hu p29
    let p31 := fun hu => cl360 hu p16
    let p32 := of_not_ne (fun hu => cl90 p31 hu p14)
    let p33 := fun hu => cl196 hu p32
    let p34 := fun hu => cl300 hu p16
    let p35 := fun hu => cl430 hu
    let p36 := of_not_ne (fun hu => cl50 p34 p35 hu)
    let p37 := fun hu => cl191 hu p36
    let p38 := of_not_ne (fun hu => cl6 hu p33 p37)
    let p39 := fun hu => cl192 p38 hu
    let p40 := fun hu => cl431 hu
    let p41 := of_not_ne (fun hu => cl58 p39 p40 hu)
    let p42 := fun hu => cl317 p41 hu
    let p43 := fun hu => cl186 p38 hu
    let p44 := of_not_ne (fun hu => cl38 p43 hu p15)
    let p45 := fun hu => cl274 p44 hu
    let p46 := fun hu => cl392 p27 hu
    let p47 := of_not_ne (fun hu => cl499 p42 hu p45 p46)
    let p48 := fun hu => cl414 hu p22
    let p49 := fun hu => cl386 p27 hu
    let p50 := of_not_ne (fun hu => cl506 p47 hu p48 p49)
    let p51 := fun hu => cl179 p50 hu
    let p52 := of_not_ne (fun hu => cl82 p30 hu p51)
    let p53 := fun hu => cl253 hu p52
    let p54 := fun hu => cl257 hu p27
    let p55 := of_not_ne (fun hu => cl30 hu p53 p54)
    let p56 := fun hu => cl354 p47 hu
    let p57 := of_not_ne (fun hu => cl130 p56 hu p49)
    let p58 := fun hu => cl403 hu p57
    let p59 := fun hu => cl182 p50 hu
    let p60 := of_not_ne (fun hu => cl126 hu p58 p59)
    cl258 p55 p60
  have cl559 : col 23 ≠ 2 → col 28 = 2 → col 16 ≠ 2 → col 8 ≠ 0 → col 5 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl540 hu
    let p1 := fun hu => cl239 a4 hu
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl294 hu p2
    let p4 := fun hu => cl374 hu a1
    let p5 := fun hu => cl507 hu a0 p3 p4
    let p6 := fun hu => cl236 a4 hu
    let p7 := of_not_ne (fun hu => cl102 hu p5 p6)
    let p8 := fun hu => cl222 hu p7
    let p9 := fun hu => cl227 hu a1
    let p10 := of_not_ne (fun hu => cl18 p8 hu p9)
    let p11 := fun hu => cl220 p10 hu
    let p12 := fun hu => cl233 a4 hu
    let p13 := of_not_ne (fun hu => cl74 hu p11 p12)
    let p14 := fun hu => cl342 p13 hu
    let p15 := fun hu => cl543 hu
    let p16 := of_not_ne (fun hu => cl166 p14 hu p15)
    let p17 := fun hu => cl331 hu p16
    let p18 := of_not_ne (fun hu => cl66 hu p17 a2)
    let p19 := fun hu => cl270 hu p18
    let p20 := fun hu => cl498 hu a0 p19 a2
    let p21 := fun hu => cl395 a1 hu
    let p22 := fun hu => cl392 a1 hu
    let p23 := fun hu => cl389 a1 hu
    let p24 := fun hu => cl386 a1 hu
    let p25 := fun hu => cl368 hu a1
    let p26 := fun hu => cl257 hu a1
    let p27 := fun hu => cl212 hu a1
    let p28 := fun hu => cl230 a4 hu
    let p29 := of_not_ne (fun hu => cl508 p2 p21 p22 p23 p24 p4 p25 p26 p9 p27 hu p12 a2 p28)
    let p30 := fun hu => cl278 hu p29
    let p31 := of_not_ne (fun hu => cl38 p19 hu p30)
    let p32 := fun hu => cl274 p31 hu
    let p33 := of_not_ne (fun hu => cl499 p20 hu p32 p22)
    let p34 := fun hu => cl414 hu p2
    let p35 := of_not_ne (fun hu => cl509 p33 p32 p19 a3 hu p34 p22 p24 p25 p26 a2)
    let p36 := of_not_ne (fun hu => cl506 p33 hu p34 p24)
    cl5 p35 p36
  have cl560 : col 28 = 2 → col 6 ≠ 2 → col 10 ≠ 1 → col 8 ≠ 0 → col 5 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl558 hu a1 a2 a3 a4
    let p1 := of_not_ne (fun hu => cl559 hu a0 p0 a3 a4)
    let p2 := fun hu => cl96 hu p1
    let p3 := of_not_ne (fun hu => cl441 a2 hu p2 a1 a3 p0)
    let p4 := fun hu => cl271 p3 hu
    let p5 := of_not_ne (fun hu => cl66 hu p4 p0)
    let p6 := fun hu => cl330 p5 hu
    let p7 := fun hu => cl543 hu
    let p8 := of_not_ne (fun hu => cl166 p6 hu p7)
    let p9 := fun hu => cl343 hu p8
    let p10 := fun hu => cl233 a4 hu
    let p11 := of_not_ne (fun hu => cl74 hu p9 p10)
    let p12 := fun hu => cl219 hu p11
    let p13 := of_not_ne (fun hu => cl444 a2 p2 a1 a3 hu p0)
    let p14 := fun hu => cl121 hu p13
    let p15 := fun hu => cl39 hu p3
    let p16 := fun hu => cl540 hu
    let p17 := fun hu => cl239 a4 hu
    let p18 := of_not_ne (fun hu => cl154 hu p16 p17)
    let p19 := fun hu => cl414 hu p18
    let p20 := fun hu => cl392 a0 hu
    let p21 := fun hu => cl386 a0 hu
    let p22 := fun hu => cl368 hu a0
    let p23 := fun hu => cl257 hu a0
    let p24 := of_not_ne (fun hu => cl502 hu p14 p15 a3 a2 p19 p20 p21 p22 p23 p0)
    let p25 := fun hu => cl389 a0 hu
    let p26 := of_not_ne (fun hu => cl554 p24 hu p25 p2)
    let p27 := fun hu => cl376 hu p26
    let p28 := fun hu => cl374 hu a0
    let p29 := of_not_ne (fun hu => cl106 hu p27 p28)
    let p30 := fun hu => cl369 hu p29
    let p31 := fun hu => cl236 a4 hu
    let p32 := of_not_ne (fun hu => cl102 p30 hu p31)
    let p33 := fun hu => cl223 hu p32
    let p34 := fun hu => cl227 hu a0
    cl18 p12 p33 p34
  have cl561 : col 6 ≠ 2 → col 10 ≠ 1 → col 8 ≠ 0 → col 5 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl540 hu
    let p1 := fun hu => cl239 a3 hu
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl414 hu p2
    let p4 := fun hu => cl551 hu a3
    let p5 := fun hu => cl560 hu a0 a1 a2 a3
    let p6 := of_not_ne (fun hu => cl114 hu p4 p5)
    let p7 := fun hu => cl387 p6 hu
    let p8 := fun hu => cl294 hu p2
    let p9 := fun hu => cl478 hu a0 p7 p8
    let p10 := fun hu => cl225 hu p6
    let p11 := fun hu => cl558 hu a0 a1 a2 a3
    let p12 := of_not_ne (fun hu => cl492 a0 a2 a1 p7 hu p8 p11)
    let p13 := fun hu => cl277 p12 hu
    let p14 := fun hu => cl439 hu a1 a0 a2 p11
    let p15 := of_not_ne (fun hu => cl94 p9 p14 hu)
    let p16 := fun hu => cl362 hu p15
    let p17 := fun hu => cl41 p12 hu
    let p18 := of_not_ne (fun hu => cl557 p9 p10 p13 hu p16 p17 a0 a1 a3)
    let p19 := fun hu => cl184 p18 hu
    let p20 := of_not_ne (fun hu => cl146 p3 p19 hu)
    let p21 := fun hu => cl3 hu p18
    let p22 := of_not_ne (fun hu => cl482 p20 hu p21)
    let p23 := fun hu => cl274 p12 hu
    let p24 := fun hu => cl39 hu p12
    let p25 := of_not_ne (fun hu => cl444 a1 p9 a0 a2 hu p11)
    let p26 := fun hu => cl398 p25 hu
    let p27 := of_not_ne (fun hu => cl497 p18 hu a2 a1)
    let p28 := fun hu => cl350 p27 hu
    let p29 := of_not_ne (fun hu => cl500 p22 hu p23 p24 a2 a1 p26 p28 p11)
    let p30 := fun hu => cl366 hu p6
    let p31 := of_not_ne (fun hu => cl98 p30 hu p28)
    cl247 p29 p31
  have cl562 : col 29 = 2 → col 16 ≠ 2 → col 28 = 0 → col 23 ≠ 2 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl498 a0 a3 hu a1)
    let p1 := fun hu => cl270 p0 hu
    let p2 := of_not_ne (fun hu => cl66 p1 hu a1)
    let p3 := fun hu => cl331 p2 hu
    let p4 := fun hu => cl543 hu
    let p5 := of_not_ne (fun hu => cl166 hu p3 p4)
    let p6 := fun hu => cl342 hu p5
    let p7 := fun hu => cl393 a2 hu
    let p8 := fun hu => cl121 hu a0
    let p9 := fun hu => cl210 hu a2
    let p10 := of_not_ne (fun hu => cl468 p0 p8 p9 hu)
    let p11 := fun hu => cl407 p10 hu
    let p12 := of_not_ne (fun hu => cl162 p7 hu p11)
    let p13 := fun hu => cl340 hu p12
    cl74 p6 p13 a4
  have cl563 : col 21 ≠ 2 → col 20 = 2 → col 28 = 0 → col 36 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl448 a1 a2 hu a0)
    let p1 := fun hu => cl184 p0 hu
    let p2 := fun hu => cl384 a2 hu
    let p3 := fun hu => cl442 hu p2 a0
    let p4 := fun hu => cl3 hu p0
    let p5 := fun hu => cl482 hu p3 p4
    cl146 a3 p1 p5
  have cl564 : col 28 = 0 → col 6 = 2 → col 10 ≠ 1 → col 5 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl242 a1 hu
    let p1 := of_not_ne (fun hu => cl42 hu a2 p0)
    let p2 := fun hu => cl282 p1 hu
    let p3 := fun hu => cl366 hu a0
    let p4 := of_not_ne (fun hu => cl466 a1 hu a2 p3)
    let p5 := fun hu => cl540 hu
    let p6 := fun hu => cl239 a3 hu
    let p7 := of_not_ne (fun hu => cl154 hu p5 p6)
    let p8 := fun hu => cl414 hu p7
    let p9 := of_not_ne (fun hu => cl563 hu p4 a0 p8)
    let p10 := fun hu => cl390 a0 hu
    let p11 := of_not_ne (fun hu => cl487 p9 p10 hu)
    let p12 := fun hu => cl245 a1 hu
    let p13 := fun hu => cl233 a3 hu
    let p14 := of_not_ne (fun hu => cl562 p11 hu a0 p12 p13)
    let p15 := fun hu => cl329 p14 hu
    let p16 := of_not_ne (fun hu => cl90 p2 hu p15)
    let p17 := fun hu => cl361 p16 hu
    let p18 := of_not_ne (fun hu => cl94 hu p17 p12)
    let p19 := fun hu => cl300 hu p18
    let p20 := fun hu => cl430 hu
    let p21 := fun hu => cl431 hu
    let p22 := fun hu => cl314 hu p9
    let p23 := of_not_ne (fun hu => cl58 hu p21 p22)
    let p24 := fun hu => cl192 hu p23
    let p25 := fun hu => cl196 hu p16
    let p26 := of_not_ne (fun hu => cl6 p24 p25 hu)
    let p27 := fun hu => cl191 p26 hu
    cl50 p19 p20 p27
  have cl565 : col 10 ≠ 1 → col 8 ≠ 0 → col 5 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl561 hu a0 a1 a2)
    let p1 := fun hu => cl242 p0 hu
    let p2 := of_not_ne (fun hu => cl42 hu a0 p1)
    let p3 := fun hu => cl279 p2 hu
    let p4 := fun hu => cl282 p2 hu
    let p5 := fun hu => cl245 p0 hu
    let p6 := fun hu => cl564 hu p0 a0 a2
    let p7 := fun hu => cl551 hu a2
    let p8 := of_not_ne (fun hu => cl114 p6 p7 hu)
    let p9 := of_not_ne (fun hu => cl559 p5 p8 hu a1 a2)
    let p10 := fun hu => cl329 p9 hu
    let p11 := of_not_ne (fun hu => cl90 p4 hu p10)
    let p12 := fun hu => cl196 hu p11
    let p13 := fun hu => cl361 p11 hu
    let p14 := of_not_ne (fun hu => cl94 hu p13 p5)
    let p15 := fun hu => cl300 hu p14
    let p16 := fun hu => cl430 hu
    let p17 := of_not_ne (fun hu => cl50 p15 p16 hu)
    let p18 := fun hu => cl191 hu p17
    let p19 := of_not_ne (fun hu => cl6 hu p12 p18)
    let p20 := fun hu => cl192 p19 hu
    let p21 := fun hu => cl431 hu
    let p22 := of_not_ne (fun hu => cl58 p20 p21 hu)
    let p23 := fun hu => cl317 p22 hu
    let p24 := fun hu => cl186 p19 hu
    let p25 := fun hu => cl272 hu p9
    let p26 := of_not_ne (fun hu => cl38 p24 hu p25)
    let p27 := fun hu => cl274 p26 hu
    let p28 := fun hu => cl392 p8 hu
    let p29 := of_not_ne (fun hu => cl499 p23 hu p27 p28)
    let p30 := fun hu => cl540 hu
    let p31 := fun hu => cl239 a2 hu
    let p32 := of_not_ne (fun hu => cl154 hu p30 p31)
    let p33 := fun hu => cl414 hu p32
    let p34 := fun hu => cl386 p8 hu
    let p35 := of_not_ne (fun hu => cl506 p29 hu p33 p34)
    let p36 := fun hu => cl179 p35 hu
    let p37 := of_not_ne (fun hu => cl82 p3 hu p36)
    let p38 := fun hu => cl253 hu p37
    let p39 := fun hu => cl257 hu p8
    let p40 := of_not_ne (fun hu => cl30 hu p38 p39)
    let p41 := fun hu => cl354 p29 hu
    let p42 := of_not_ne (fun hu => cl130 p41 hu p34)
    let p43 := fun hu => cl403 hu p42
    let p44 := fun hu => cl182 p35 hu
    let p45 := of_not_ne (fun hu => cl126 hu p43 p44)
    cl258 p40 p45
  have cl566 : col 28 = 2 → col 8 ≠ 0 → col 5 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl565 hu a1 a2)
    let p1 := fun hu => cl241 hu p0
    let p2 := fun hu => cl262 hu p0
    let p3 := of_not_ne (fun hu => cl34 a1 p2 hu)
    let p4 := fun hu => cl269 p3 hu
    let p5 := of_not_ne (fun hu => cl559 hu a0 p4 a1 a2)
    let p6 := fun hu => cl245 hu p5
    let p7 := of_not_ne (fun hu => cl26 hu p1 p6)
    let p8 := fun hu => cl249 p7 hu
    let p9 := fun hu => cl389 a0 hu
    let p10 := of_not_ne (fun hu => cl142 p8 hu p9)
    let p11 := fun hu => cl412 hu p10
    let p12 := fun hu => cl540 hu
    let p13 := fun hu => cl239 a2 hu
    let p14 := of_not_ne (fun hu => cl154 hu p12 p13)
    let p15 := fun hu => cl294 hu p14
    let p16 := fun hu => cl374 hu a0
    let p17 := fun hu => cl495 hu p11 p15 p16
    let p18 := fun hu => cl236 a2 hu
    let p19 := of_not_ne (fun hu => cl102 hu p17 p18)
    let p20 := fun hu => cl222 hu p19
    let p21 := fun hu => cl227 hu a0
    let p22 := of_not_ne (fun hu => cl18 p20 hu p21)
    let p23 := fun hu => cl283 p0 hu
    let p24 := fun hu => cl362 hu p5
    let p25 := of_not_ne (fun hu => cl90 hu p23 p24)
    let p26 := fun hu => cl327 hu p25
    let p27 := of_not_ne (fun hu => cl66 p26 hu p4)
    let p28 := fun hu => cl331 p27 hu
    let p29 := fun hu => cl543 hu
    let p30 := of_not_ne (fun hu => cl166 hu p28 p29)
    let p31 := fun hu => cl342 hu p30
    let p32 := fun hu => cl233 a2 hu
    let p33 := of_not_ne (fun hu => cl74 p31 hu p32)
    cl220 p22 p33
  have cl567 : col 8 ≠ 0 → col 5 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl551 hu a1
    let p1 := fun hu => cl566 hu a0 a1
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl393 p2 hu
    let p4 := of_not_ne (fun hu => cl565 hu a0 a1)
    let p5 := fun hu => cl540 hu
    let p6 := fun hu => cl239 a1 hu
    let p7 := of_not_ne (fun hu => cl154 hu p5 p6)
    let p8 := fun hu => cl414 hu p7
    let p9 := fun hu => cl230 a1 hu
    let p10 := of_not_ne (fun hu => cl490 p4 hu p2 p8 p9)
    let p11 := fun hu => cl390 p2 hu
    let p12 := of_not_ne (fun hu => cl487 p10 p11 hu)
    let p13 := fun hu => cl283 p4 hu
    let p14 := fun hu => cl262 hu p4
    let p15 := of_not_ne (fun hu => cl34 a0 p14 hu)
    let p16 := fun hu => cl269 p15 hu
    let p17 := of_not_ne (fun hu => cl465 p12 p13 hu p16)
    let p18 := fun hu => cl121 hu p12
    let p19 := fun hu => cl210 hu p2
    let p20 := of_not_ne (fun hu => cl468 p17 p18 p19 hu)
    let p21 := fun hu => cl407 p20 hu
    let p22 := of_not_ne (fun hu => cl162 p3 hu p21)
    let p23 := fun hu => cl340 hu p22
    let p24 := fun hu => cl233 a1 hu
    let p25 := of_not_ne (fun hu => cl74 hu p23 p24)
    let p26 := fun hu => cl270 p17 hu
    let p27 := of_not_ne (fun hu => cl66 p26 hu p16)
    let p28 := fun hu => cl331 p27 hu
    let p29 := fun hu => cl543 hu
    let p30 := of_not_ne (fun hu => cl166 hu p28 p29)
    cl342 p25 p30
  have cl568 : col 28 = 0 → col 5 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl567 hu a1)
    let p1 := fun hu => cl264 p0 hu
    let p2 := fun hu => cl230 a1 hu
    let p3 := of_not_ne (fun hu => cl54 p1 hu p2)
    let p4 := fun hu => cl307 p3 hu
    let p5 := fun hu => cl543 hu
    let p6 := of_not_ne (fun hu => cl166 hu p4 p5)
    let p7 := fun hu => cl408 hu p6
    let p8 := fun hu => cl210 hu a0
    let p9 := fun hu => cl540 hu
    let p10 := fun hu => cl239 a1 hu
    let p11 := of_not_ne (fun hu => cl154 hu p9 p10)
    let p12 := fun hu => cl414 hu p11
    let p13 := of_not_ne (fun hu => cl491 p0 hu p12 p2)
    let p14 := fun hu => cl384 a0 hu
    let p15 := of_not_ne (fun hu => cl442 p13 p14 hu)
    let p16 := fun hu => cl390 a0 hu
    let p17 := of_not_ne (fun hu => cl487 p15 p16 hu)
    let p18 := fun hu => cl215 hu p17
    let p19 := of_not_ne (fun hu => cl14 p8 hu p18)
    let p20 := fun hu => cl217 p19 hu
    let p21 := of_not_ne (fun hu => cl134 p7 p20 hu)
    let p22 := fun hu => cl393 a0 hu
    let p23 := fun hu => cl342 hu p6
    let p24 := fun hu => cl233 a1 hu
    let p25 := of_not_ne (fun hu => cl74 p23 hu p24)
    let p26 := fun hu => cl340 p25 hu
    let p27 := of_not_ne (fun hu => cl162 p22 p26 hu)
    cl407 p21 p27
  have cl569 : col 5 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl567 hu a0)
    let p1 := fun hu => cl264 p0 hu
    let p2 := fun hu => cl230 a0 hu
    let p3 := of_not_ne (fun hu => cl54 p1 hu p2)
    let p4 := fun hu => cl307 p3 hu
    let p5 := fun hu => cl543 hu
    let p6 := of_not_ne (fun hu => cl166 hu p4 p5)
    let p7 := fun hu => cl342 hu p6
    let p8 := fun hu => cl233 a0 hu
    let p9 := of_not_ne (fun hu => cl74 p7 hu p8)
    let p10 := fun hu => cl220 hu p9
    let p11 := fun hu => cl568 hu a0
    let p12 := fun hu => cl551 hu a0
    let p13 := of_not_ne (fun hu => cl114 p11 p12 hu)
    let p14 := fun hu => cl227 hu p13
    let p15 := of_not_ne (fun hu => cl18 hu p10 p14)
    let p16 := fun hu => cl24 hu a0
    let p17 := of_not_ne (fun hu => cl475 p15 hu p16 p8)
    let p18 := fun hu => cl540 hu
    let p19 := fun hu => cl239 a0 hu
    let p20 := of_not_ne (fun hu => cl154 hu p18 p19)
    let p21 := fun hu => cl294 hu p20
    let p22 := fun hu => cl374 hu p13
    let p23 := of_not_ne (fun hu => cl495 p17 hu p21 p22)
    let p24 := fun hu => cl412 p23 hu
    let p25 := fun hu => cl389 p13 hu
    let p26 := of_not_ne (fun hu => cl142 hu p24 p25)
    let p27 := fun hu => cl249 hu p26
    let p28 := of_not_ne (fun hu => cl507 p17 hu p21 p22)
    let p29 := fun hu => cl245 hu p28
    let p30 := of_not_ne (fun hu => cl26 p27 hu p29)
    let p31 := fun hu => cl247 p30 hu
    let p32 := fun hu => cl368 hu p13
    let p33 := of_not_ne (fun hu => cl98 hu p31 p32)
    let p34 := fun hu => cl348 hu p33
    let p35 := fun hu => cl174 hu p0
    let p36 := fun hu => cl414 hu p20
    let p37 := of_not_ne (fun hu => cl491 p0 hu p36 p2)
    let p38 := fun hu => cl182 hu p37
    let p39 := of_not_ne (fun hu => cl2 p35 hu p38)
    let p40 := fun hu => cl178 p39 hu
    let p41 := fun hu => cl261 p0 hu
    let p42 := fun hu => cl241 p30 hu
    let p43 := of_not_ne (fun hu => cl42 p41 p42 hu)
    let p44 := fun hu => cl281 p43 hu
    cl82 p34 p40 p44
  have cl571 : col 34 = 1 → col 23 ≠ 0 → col 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl540 hu
    let p1 := of_not_ne (fun hu => cl455 a0 a1 hu)
    let p2 := fun hu => cl296 p1 hu
    let p3 := of_not_ne (fun hu => cl154 hu p0 p2)
    let p4 := fun hu => cl237 hu p3
    let p5 := fun hu => cl376 hu a0
    let p6 := of_not_ne (fun hu => cl106 hu p5 a2)
    let p7 := fun hu => cl369 hu p6
    let p8 := fun hu => cl290 p1 hu
    let p9 := of_not_ne (fun hu => cl102 p7 hu p8)
    let p10 := fun hu => cl235 hu p9
    let p11 := fun hu => cl569 hu
    cl22 p4 p10 p11
  have cl572 : col 20 = 0 → col 0 ≠ 1 → col 31 ≠ 0 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl252 hu a0
    let p1 := of_not_ne (fun hu => cl30 p0 hu a3)
    let p2 := fun hu => cl259 p1 hu
    let p3 := fun hu => cl177 hu a0
    let p4 := of_not_ne (fun hu => cl2 p3 a1 hu)
    let p5 := fun hu => cl182 p4 hu
    cl126 a2 p2 p5
  have cl573 : col 6 = 2 → col 10 ≠ 1 → col 1 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl242 a0 hu
    let p1 := of_not_ne (fun hu => cl42 hu a1 p0)
    let p2 := fun hu => cl282 p1 hu
    let p3 := fun hu => cl197 a2 hu
    let p4 := of_not_ne (fun hu => cl90 p2 hu p3)
    let p5 := fun hu => cl430 hu
    let p6 := fun hu => cl191 a2 hu
    let p7 := of_not_ne (fun hu => cl50 hu p5 p6)
    let p8 := fun hu => cl300 p7 hu
    let p9 := fun hu => cl245 a0 hu
    let p10 := of_not_ne (fun hu => cl94 p8 hu p9)
    cl361 p4 p10
  have cl574 : col 8 = 1 → col 1 = 2 → col 31 ≠ 0 → col 28 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl175 hu a0
    let p1 := fun hu => cl257 hu a3
    let p2 := fun hu => cl572 hu p0 a2 p1
    let p3 := fun hu => cl430 hu
    let p4 := fun hu => cl191 a1 hu
    let p5 := of_not_ne (fun hu => cl50 hu p3 p4)
    let p6 := fun hu => cl300 p5 hu
    let p7 := fun hu => cl374 hu a3
    let p8 := fun hu => cl571 hu p6 p7
    let p9 := fun hu => cl389 a3 hu
    let p10 := fun hu => cl554 hu p8 p9 p6
    let p11 := fun hu => cl262 a0 hu
    let p12 := fun hu => cl573 hu p11 a1
    let p13 := of_not_ne (fun hu => cl26 hu p10 p12)
    let p14 := fun hu => cl246 p13 hu
    let p15 := fun hu => cl368 hu a3
    let p16 := of_not_ne (fun hu => cl98 p14 hu p15)
    let p17 := fun hu => cl349 hu p16
    let p18 := fun hu => cl240 p13 hu
    let p19 := of_not_ne (fun hu => cl42 p18 p11 hu)
    let p20 := fun hu => cl281 p19 hu
    cl82 p2 p17 p20
  have cl576 : col 6 = 0 → col 10 ≠ 1 → col 8 ≠ 1 → col 36 ≠ 0 → col 31 ≠ 0 → col 28 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl540 hu
    let p1 := fun hu => cl246 a0 hu
    let p2 := fun hu => cl368 hu a5
    let p3 := of_not_ne (fun hu => cl98 p1 hu p2)
    let p4 := fun hu => cl349 hu p3
    let p5 := fun hu => cl240 a0 hu
    let p6 := of_not_ne (fun hu => cl42 p5 a1 hu)
    let p7 := fun hu => cl281 p6 hu
    let p8 := of_not_ne (fun hu => cl82 hu p4 p7)
    let p9 := fun hu => cl257 hu a5
    let p10 := of_not_ne (fun hu => cl572 p8 hu a4 p9)
    let p11 := fun hu => cl184 p10 hu
    let p12 := of_not_ne (fun hu => cl146 a3 p11 hu)
    let p13 := fun hu => cl416 p12 hu
    let p14 := of_not_ne (fun hu => cl154 hu p0 p13)
    let p15 := fun hu => cl237 hu p14
    let p16 := fun hu => cl263 hu p6
    let p17 := of_not_ne (fun hu => cl34 hu a2 p16)
    let p18 := fun hu => cl264 p17 hu
    let p19 := fun hu => cl305 hu p12
    let p20 := of_not_ne (fun hu => cl54 p18 hu p19)
    let p21 := fun hu => cl229 hu p20
    let p22 := fun hu => cl569 hu
    cl22 p15 p21 p22
  have cl577 : col 13 = 1 → col 36 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl229 hu a0
    let p1 := fun hu => cl569 hu
    let p2 := of_not_ne (fun hu => cl22 hu p0 p1)
    let p3 := fun hu => cl237 p2 hu
    let p4 := fun hu => cl540 hu
    let p5 := fun hu => cl304 a0 hu
    let p6 := of_not_ne (fun hu => cl146 a1 p5 hu)
    let p7 := fun hu => cl416 p6 hu
    cl154 p3 p4 p7
  have cl578 : col 13 = 0 → col 6 ≠ 1 → col 8 ≠ 1 → col 36 ≠ 0 → col 29 = 2 → col 28 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl121 hu a4
    let p1 := fun hu => cl306 a0 hu
    let p2 := fun hu => cl543 hu
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl331 hu p3
    let p5 := fun hu => cl264 hu a0
    let p6 := of_not_ne (fun hu => cl34 p5 a2 hu)
    let p7 := fun hu => cl269 p6 hu
    let p8 := of_not_ne (fun hu => cl66 hu p4 p7)
    let p9 := fun hu => cl270 hu p8
    let p10 := fun hu => cl392 a5 hu
    let p11 := fun hu => cl386 a5 hu
    let p12 := fun hu => cl368 hu a5
    let p13 := fun hu => cl257 hu a5
    let p14 := of_not_ne (fun hu => cl502 a1 p0 p9 p5 hu a3 p10 p11 p12 p13 p7)
    let p15 := of_not_ne (fun hu => cl465 a4 hu p9 p7)
    cl283 p14 p15
  have cl579 : col 6 ≠ 1 → col 8 ≠ 1 → col 36 ≠ 0 → col 29 = 2 → col 28 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl578 hu a0 a1 a2 a3 a4
    let p1 := fun hu => cl577 hu a2
    let p2 := of_not_ne (fun hu => cl54 p0 p1 hu)
    let p3 := fun hu => cl305 p2 hu
    let p4 := of_not_ne (fun hu => cl146 a2 hu p3)
    let p5 := fun hu => cl184 hu p4
    let p6 := fun hu => cl120 hu a3
    let p7 := fun hu => cl392 a4 hu
    let p8 := fun hu => cl512 hu p6 p7
    let p9 := fun hu => cl386 a4 hu
    let p10 := fun hu => cl553 hu p8 p9
    let p11 := fun hu => cl257 hu a4
    let p12 := fun hu => cl572 hu p5 p10 p11
    let p13 := fun hu => cl266 hu p2
    let p14 := of_not_ne (fun hu => cl34 hu a1 p13)
    let p15 := fun hu => cl174 hu p14
    let p16 := of_not_ne (fun hu => cl2 p15 p5 hu)
    let p17 := fun hu => cl179 p16 hu
    let p18 := of_not_ne (fun hu => cl82 p12 hu p17)
    let p19 := fun hu => cl280 hu p18
    let p20 := fun hu => cl576 hu p19 a1 a2 p10 a4
    let p21 := of_not_ne (fun hu => cl26 p20 a0 hu)
    let p22 := fun hu => cl261 p14 hu
    let p23 := of_not_ne (fun hu => cl42 p22 p19 hu)
    cl242 p21 p23
  have cl580 : col 23 ≠ 0 → col 6 = 1 → col 28 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl389 a2 hu
    let p1 := of_not_ne (fun hu => cl554 a1 hu p0 a0)
    let p2 := fun hu => cl374 hu a2
    cl571 p1 a0 p2
  have cl581 : col 8 ≠ 1 → col 36 ≠ 0 → col 29 = 2 → col 28 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl317 hu a2
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl192 hu p2
    let p4 := of_not_ne (fun hu => cl579 hu a0 a1 a2 a3)
    let p5 := of_not_ne (fun hu => cl580 hu p4 a3)
    let p6 := fun hu => cl300 hu p5
    let p7 := fun hu => cl430 hu
    let p8 := of_not_ne (fun hu => cl50 p6 p7 hu)
    let p9 := fun hu => cl191 hu p8
    let p10 := of_not_ne (fun hu => cl6 p3 hu p9)
    let p11 := fun hu => cl187 p10 hu
    let p12 := fun hu => cl275 hu a2
    let p13 := of_not_ne (fun hu => cl38 hu p11 p12)
    let p14 := fun hu => cl270 p13 hu
    let p15 := fun hu => cl360 hu p5
    let p16 := fun hu => cl196 p10 hu
    let p17 := of_not_ne (fun hu => cl90 p15 p16 hu)
    let p18 := fun hu => cl329 hu p17
    let p19 := of_not_ne (fun hu => cl66 p14 hu p18)
    let p20 := fun hu => cl331 p19 hu
    let p21 := fun hu => cl543 hu
    let p22 := of_not_ne (fun hu => cl166 hu p20 p21)
    let p23 := fun hu => cl306 hu p22
    let p24 := fun hu => cl577 hu a1
    let p25 := fun hu => cl241 p4 hu
    let p26 := fun hu => cl284 hu p17
    let p27 := of_not_ne (fun hu => cl42 hu p25 p26)
    let p28 := fun hu => cl261 hu p27
    let p29 := of_not_ne (fun hu => cl34 p28 a0 hu)
    let p30 := fun hu => cl266 p29 hu
    cl54 p23 p24 p30
  have cl582 : col 8 = 1 → col 29 = 2 → col 28 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl317 hu a1
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl192 hu p2
    let p4 := fun hu => cl120 hu a1
    let p5 := fun hu => cl392 a2 hu
    let p6 := fun hu => cl512 hu p4 p5
    let p7 := fun hu => cl386 a2 hu
    let p8 := fun hu => cl553 hu p6 p7
    let p9 := fun hu => cl574 a0 hu p8 a2
    let p10 := of_not_ne (fun hu => cl6 p3 hu p9)
    let p11 := fun hu => cl196 p10 hu
    let p12 := fun hu => cl187 p10 hu
    let p13 := fun hu => cl275 hu a1
    let p14 := of_not_ne (fun hu => cl38 hu p12 p13)
    let p15 := fun hu => cl270 p14 hu
    let p16 := fun hu => cl268 a0 hu
    let p17 := of_not_ne (fun hu => cl66 p15 p16 hu)
    let p18 := fun hu => cl329 p17 hu
    let p19 := of_not_ne (fun hu => cl90 hu p11 p18)
    let p20 := fun hu => cl360 p19 hu
    let p21 := fun hu => cl580 p20 hu a2
    let p22 := fun hu => cl282 hu p19
    let p23 := fun hu => cl262 a0 hu
    let p24 := of_not_ne (fun hu => cl42 p22 p23 hu)
    let p25 := fun hu => cl242 hu p24
    let p26 := of_not_ne (fun hu => cl26 hu p21 p25)
    let p27 := fun hu => cl246 p26 hu
    let p28 := fun hu => cl175 hu a0
    let p29 := fun hu => cl257 hu a2
    let p30 := fun hu => cl572 hu p28 p8 p29
    let p31 := fun hu => cl281 p24 hu
    let p32 := of_not_ne (fun hu => cl82 p30 hu p31)
    let p33 := fun hu => cl349 p32 hu
    let p34 := fun hu => cl368 hu a2
    cl98 p27 p33 p34
  have cl583 : col 29 = 2 → col 28 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl317 hu a0
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl192 hu p2
    let p4 := fun hu => cl120 hu a0
    let p5 := fun hu => cl392 a1 hu
    let p6 := fun hu => cl512 hu p4 p5
    let p7 := fun hu => cl386 a1 hu
    let p8 := fun hu => cl553 hu p6 p7
    let p9 := fun hu => cl582 hu a0 a1
    let p10 := of_not_ne (fun hu => cl581 p9 hu a0 a1)
    let p11 := fun hu => cl381 hu p10
    let p12 := fun hu => cl435 hu
    let p13 := of_not_ne (fun hu => cl110 p11 p12 hu)
    let p14 := fun hu => cl380 p13 hu
    let p15 := of_not_ne (fun hu => cl126 p8 hu p14)
    let p16 := fun hu => cl181 hu p15
    let p17 := fun hu => cl257 hu a1
    let p18 := fun hu => cl572 hu p16 p8 p17
    let p19 := fun hu => cl183 hu p10
    let p20 := of_not_ne (fun hu => cl2 p19 p16 hu)
    let p21 := fun hu => cl179 p20 hu
    let p22 := of_not_ne (fun hu => cl82 p18 hu p21)
    let p23 := fun hu => cl349 p22 hu
    let p24 := fun hu => cl368 hu a1
    let p25 := of_not_ne (fun hu => cl98 hu p23 p24)
    let p26 := fun hu => cl246 hu p25
    let p27 := fun hu => cl176 p20 hu
    let p28 := of_not_ne (fun hu => cl34 hu p9 p27)
    let p29 := fun hu => cl261 p28 hu
    let p30 := fun hu => cl280 hu p22
    let p31 := of_not_ne (fun hu => cl42 p29 p30 hu)
    let p32 := fun hu => cl242 hu p31
    let p33 := of_not_ne (fun hu => cl26 p26 hu p32)
    let p34 := of_not_ne (fun hu => cl580 hu p33 a1)
    let p35 := of_not_ne (fun hu => cl453 p34 p23 hu p29 p21)
    let p36 := fun hu => cl196 hu p35
    let p37 := fun hu => cl300 hu p34
    let p38 := fun hu => cl430 hu
    let p39 := of_not_ne (fun hu => cl50 p37 p38 hu)
    let p40 := fun hu => cl191 hu p39
    cl6 p3 p36 p40
  have cl584 : col 10 ≠ 0 → col 6 = 1 → col 8 ≠ 1 → col 31 ≠ 2 → col 28 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl583 hu a4
    let p1 := of_not_ne (fun hu => cl580 hu a1 a4)
    let p2 := fun hu => cl247 a1 hu
    let p3 := fun hu => cl241 a1 hu
    let p4 := of_not_ne (fun hu => cl42 a0 p3 hu)
    let p5 := fun hu => cl281 p4 hu
    let p6 := of_not_ne (fun hu => cl453 p1 p2 hu a0 p5)
    let p7 := fun hu => cl196 hu p6
    let p8 := fun hu => cl300 hu p1
    let p9 := fun hu => cl430 hu
    let p10 := of_not_ne (fun hu => cl50 p8 p9 hu)
    let p11 := fun hu => cl191 hu p10
    let p12 := of_not_ne (fun hu => cl6 hu p7 p11)
    let p13 := fun hu => cl186 p12 hu
    let p14 := fun hu => cl263 hu p4
    let p15 := of_not_ne (fun hu => cl34 hu a2 p14)
    let p16 := fun hu => cl267 p15 hu
    let p17 := fun hu => cl328 hu p6
    let p18 := of_not_ne (fun hu => cl66 p16 p17 hu)
    let p19 := fun hu => cl272 hu p18
    let p20 := of_not_ne (fun hu => cl38 p13 hu p19)
    let p21 := fun hu => cl274 p20 hu
    let p22 := fun hu => cl392 a4 hu
    let p23 := of_not_ne (fun hu => cl499 p0 hu p21 p22)
    let p24 := fun hu => cl368 hu a4
    let p25 := of_not_ne (fun hu => cl98 hu p2 p24)
    let p26 := fun hu => cl348 hu p25
    let p27 := of_not_ne (fun hu => cl82 p26 hu p5)
    let p28 := fun hu => cl253 hu p27
    let p29 := fun hu => cl257 hu a4
    let p30 := of_not_ne (fun hu => cl30 hu p28 p29)
    let p31 := fun hu => cl258 p30 hu
    let p32 := of_not_ne (fun hu => cl126 p31 hu a3)
    let p33 := fun hu => cl403 p32 hu
    let p34 := fun hu => cl386 a4 hu
    let p35 := of_not_ne (fun hu => cl130 hu p33 p34)
    cl354 p23 p35
  have cl585 : col 8 = 2 → col 36 = 0 → col 28 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl303 hu a1
    let p1 := fun hu => cl266 a0 hu
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl307 p2 hu
    let p4 := fun hu => cl543 hu
    let p5 := of_not_ne (fun hu => cl166 hu p3 p4)
    let p6 := fun hu => cl408 hu p5
    let p7 := fun hu => cl183 hu a1
    let p8 := fun hu => cl176 hu a0
    let p9 := of_not_ne (fun hu => cl2 p7 hu p8)
    let p10 := fun hu => cl181 p9 hu
    let p11 := fun hu => cl381 hu a1
    let p12 := fun hu => cl435 hu
    let p13 := of_not_ne (fun hu => cl110 p11 p12 hu)
    let p14 := fun hu => cl380 p13 hu
    let p15 := of_not_ne (fun hu => cl126 hu p10 p14)
    let p16 := fun hu => cl386 a2 hu
    let p17 := of_not_ne (fun hu => cl553 p15 hu p16)
    let p18 := fun hu => cl392 a2 hu
    let p19 := of_not_ne (fun hu => cl512 p17 hu p18)
    let p20 := fun hu => cl213 hu p19
    let p21 := fun hu => cl212 hu a2
    let p22 := of_not_ne (fun hu => cl14 p20 hu p21)
    let p23 := fun hu => cl217 p22 hu
    let p24 := fun hu => cl273 hu p19
    let p25 := fun hu => cl330 hu p5
    let p26 := fun hu => cl269 a0 hu
    let p27 := of_not_ne (fun hu => cl66 p25 hu p26)
    let p28 := fun hu => cl271 hu p27
    let p29 := of_not_ne (fun hu => cl38 p24 p28 hu)
    let p30 := fun hu => cl278 p29 hu
    cl134 p6 p23 p30
  have cl586 : col 16 = 1 → col 33 ≠ 1 → col 9 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl331 a0 hu
    let p1 := fun hu => cl543 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl408 hu p2
    let p4 := fun hu => cl271 hu a0
    let p5 := of_not_ne (fun hu => cl38 a2 p4 hu)
    let p6 := fun hu => cl278 p5 hu
    cl134 p3 a1 p6
  have cl587 : col 29 = 0 → col 6 ≠ 1 → col 16 ≠ 0 → col 10 ≠ 0 → col 28 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl273 hu a0
    let p1 := fun hu => cl213 hu a0
    let p2 := fun hu => cl212 hu a4
    let p3 := of_not_ne (fun hu => cl14 p1 hu p2)
    let p4 := fun hu => cl217 p3 hu
    let p5 := fun hu => cl586 hu p4 p0
    let p6 := of_not_ne (fun hu => cl66 a2 p5 hu)
    let p7 := fun hu => cl272 hu p6
    let p8 := of_not_ne (fun hu => cl38 p0 hu p7)
    let p9 := fun hu => cl120 a0 hu
    let p10 := of_not_ne (fun hu => cl552 p8 p9 hu)
    let p11 := fun hu => cl329 p6 hu
    let p12 := of_not_ne (fun hu => cl531 p10 hu p11)
    let p13 := fun hu => cl243 hu p12
    let p14 := of_not_ne (fun hu => cl26 p13 a1 hu)
    let p15 := fun hu => cl195 p10 hu
    let p16 := of_not_ne (fun hu => cl90 p15 hu p11)
    let p17 := fun hu => cl283 hu p16
    let p18 := of_not_ne (fun hu => cl42 a3 p17 hu)
    cl242 p14 p18
  have cl588 : col 8 ≠ 1 → col 36 = 0 → col 28 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl585 hu a1 a2
    let p1 := of_not_ne (fun hu => cl34 hu a0 p0)
    let p2 := fun hu => cl261 p1 hu
    let p3 := fun hu => cl381 hu a1
    let p4 := fun hu => cl435 hu
    let p5 := of_not_ne (fun hu => cl110 p3 p4 hu)
    let p6 := fun hu => cl380 p5 hu
    let p7 := fun hu => cl584 p2 hu a0 p6 a2
    let p8 := fun hu => cl267 p1 hu
    let p9 := fun hu => cl587 hu p7 p8 p2 a2
    let p10 := fun hu => cl392 a2 hu
    let p11 := fun hu => cl512 hu p9 p10
    let p12 := fun hu => cl386 a2 hu
    let p13 := fun hu => cl553 hu p11 p12
    let p14 := of_not_ne (fun hu => cl126 p13 hu p6)
    let p15 := fun hu => cl181 hu p14
    let p16 := fun hu => cl257 hu a2
    let p17 := fun hu => cl572 hu p15 p13 p16
    let p18 := fun hu => cl183 hu a1
    let p19 := of_not_ne (fun hu => cl2 p18 p15 hu)
    let p20 := fun hu => cl179 p19 hu
    let p21 := of_not_ne (fun hu => cl82 p17 hu p20)
    let p22 := fun hu => cl349 p21 hu
    let p23 := fun hu => cl368 hu a2
    let p24 := of_not_ne (fun hu => cl98 hu p22 p23)
    let p25 := fun hu => cl246 hu p24
    let p26 := fun hu => cl280 hu p21
    let p27 := of_not_ne (fun hu => cl42 p2 p26 hu)
    let p28 := fun hu => cl242 hu p27
    cl26 p25 p7 p28
  have cl589 : col 29 ≠ 0 → col 16 = 2 → col 36 = 0 → col 28 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl588 hu a2 a3)
    let p1 := fun hu => cl175 hu p0
    let p2 := fun hu => cl392 a3 hu
    let p3 := fun hu => cl512 hu a0 p2
    let p4 := fun hu => cl386 a3 hu
    let p5 := fun hu => cl553 hu p3 p4
    let p6 := fun hu => cl257 hu a3
    let p7 := fun hu => cl572 hu p1 p5 p6
    let p8 := fun hu => cl183 hu a2
    let p9 := of_not_ne (fun hu => cl2 p8 p1 hu)
    let p10 := fun hu => cl179 p9 hu
    let p11 := of_not_ne (fun hu => cl82 p7 hu p10)
    let p12 := fun hu => cl349 p11 hu
    let p13 := fun hu => cl368 hu a3
    let p14 := of_not_ne (fun hu => cl98 hu p12 p13)
    let p15 := fun hu => cl246 hu p14
    let p16 := fun hu => cl583 hu a3
    let p17 := of_not_ne (fun hu => cl118 a0 hu p16)
    let p18 := fun hu => cl274 hu p17
    let p19 := fun hu => cl272 hu a1
    let p20 := of_not_ne (fun hu => cl38 hu p18 p19)
    let p21 := fun hu => cl186 hu p20
    let p22 := fun hu => cl574 p0 hu p5 a3
    let p23 := of_not_ne (fun hu => cl6 p21 hu p22)
    let p24 := fun hu => cl196 p23 hu
    let p25 := fun hu => cl329 a1 hu
    let p26 := of_not_ne (fun hu => cl90 hu p24 p25)
    let p27 := fun hu => cl360 p26 hu
    let p28 := fun hu => cl414 a2 hu
    let p29 := fun hu => cl540 hu
    let p30 := of_not_ne (fun hu => cl154 p28 p29 hu)
    let p31 := fun hu => cl296 hu p30
    let p32 := fun hu => cl455 hu p27 p31
    let p33 := fun hu => cl389 a3 hu
    let p34 := fun hu => cl554 hu p32 p33 p27
    let p35 := of_not_ne (fun hu => cl26 p15 p34 hu)
    let p36 := fun hu => cl282 hu p26
    let p37 := fun hu => cl262 p0 hu
    let p38 := of_not_ne (fun hu => cl42 p36 p37 hu)
    cl242 p35 p38
  have cl590 : col 16 ≠ 0 → col 36 = 0 → col 28 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl588 hu a1 a2)
    let p1 := fun hu => cl268 p0 hu
    let p2 := of_not_ne (fun hu => cl66 a0 p1 hu)
    let p3 := of_not_ne (fun hu => cl589 hu p2 a1 a2)
    let p4 := fun hu => cl583 hu a2
    let p5 := fun hu => cl119 p3 hu
    let p6 := fun hu => cl392 a2 hu
    let p7 := of_not_ne (fun hu => cl499 p4 hu p5 p6)
    let p8 := fun hu => cl354 p7 hu
    let p9 := fun hu => cl386 a2 hu
    let p10 := of_not_ne (fun hu => cl130 p8 hu p9)
    let p11 := fun hu => cl403 hu p10
    let p12 := fun hu => cl381 hu a1
    let p13 := fun hu => cl435 hu
    let p14 := of_not_ne (fun hu => cl110 p12 p13 hu)
    let p15 := fun hu => cl380 p14 hu
    let p16 := of_not_ne (fun hu => cl126 hu p11 p15)
    let p17 := fun hu => cl258 hu p16
    let p18 := fun hu => cl257 hu a2
    let p19 := of_not_ne (fun hu => cl30 p17 hu p18)
    let p20 := fun hu => cl253 p19 hu
    let p21 := fun hu => cl183 hu a1
    let p22 := fun hu => cl175 hu p0
    let p23 := of_not_ne (fun hu => cl2 p21 p22 hu)
    let p24 := fun hu => cl179 p23 hu
    let p25 := of_not_ne (fun hu => cl82 hu p20 p24)
    let p26 := fun hu => cl279 hu p25
    let p27 := of_not_ne (fun hu => cl587 p3 hu a0 p26 a2)
    let p28 := fun hu => cl348 p25 hu
    let p29 := fun hu => cl368 hu a2
    let p30 := of_not_ne (fun hu => cl98 p28 hu p29)
    cl247 p27 p30
  have cl591 : col 24 ≠ 0 → col 36 = 0 → col 28 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl183 hu a1
    let p1 := of_not_ne (fun hu => cl588 hu a1 a2)
    let p2 := fun hu => cl175 hu p1
    let p3 := of_not_ne (fun hu => cl2 p0 p2 hu)
    let p4 := fun hu => cl262 p1 hu
    let p5 := fun hu => cl368 hu a2
    let p6 := of_not_ne (fun hu => cl98 a0 hu p5)
    let p7 := fun hu => cl247 hu p6
    let p8 := fun hu => cl35 hu p1
    let p9 := fun hu => cl583 hu a2
    let p10 := of_not_ne (fun hu => cl590 hu a1 a2)
    let p11 := fun hu => cl68 p10 hu
    let p12 := of_not_ne (fun hu => cl449 hu p4 p7 p8 p9 p11)
    let p13 := of_not_ne (fun hu => cl466 p12 hu p4 a0)
    cl179 p3 p13
  have cl592 : col 36 = 0 → col 28 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl583 hu a1
    let p1 := of_not_ne (fun hu => cl591 hu a0 a1)
    let p2 := fun hu => cl348 hu p1
    let p3 := fun hu => cl183 hu a0
    let p4 := of_not_ne (fun hu => cl588 hu a0 a1)
    let p5 := fun hu => cl175 hu p4
    let p6 := of_not_ne (fun hu => cl2 p3 p5 hu)
    let p7 := fun hu => cl179 p6 hu
    let p8 := of_not_ne (fun hu => cl82 p2 hu p7)
    let p9 := fun hu => cl253 hu p8
    let p10 := fun hu => cl257 hu a1
    let p11 := of_not_ne (fun hu => cl30 hu p9 p10)
    let p12 := fun hu => cl258 p11 hu
    let p13 := fun hu => cl381 hu a0
    let p14 := fun hu => cl435 hu
    let p15 := of_not_ne (fun hu => cl110 p13 p14 hu)
    let p16 := fun hu => cl380 p15 hu
    let p17 := of_not_ne (fun hu => cl126 p12 hu p16)
    let p18 := fun hu => cl403 p17 hu
    let p19 := fun hu => cl386 a1 hu
    let p20 := of_not_ne (fun hu => cl130 hu p18 p19)
    let p21 := fun hu => cl354 hu p20
    let p22 := fun hu => cl392 a1 hu
    let p23 := of_not_ne (fun hu => cl499 p0 p21 hu p22)
    let p24 := fun hu => cl214 hu p23
    let p25 := fun hu => cl212 hu a1
    let p26 := of_not_ne (fun hu => cl14 hu p24 p25)
    let p27 := fun hu => cl216 p26 hu
    let p28 := of_not_ne (fun hu => cl590 hu a0 a1)
    let p29 := fun hu => cl330 p28 hu
    let p30 := fun hu => cl543 hu
    let p31 := of_not_ne (fun hu => cl166 p29 hu p30)
    let p32 := fun hu => cl409 hu p31
    let p33 := fun hu => cl270 hu p28
    let p34 := fun hu => cl274 hu p23
    let p35 := of_not_ne (fun hu => cl38 p33 p34 hu)
    let p36 := fun hu => cl278 p35 hu
    cl134 p27 p32 p36
  have cl593 : col 29 = 1 → col 16 = 0 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl214 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu p0 a2)
    let p2 := fun hu => cl216 p1 hu
    let p3 := fun hu => cl330 a1 hu
    let p4 := fun hu => cl543 hu
    let p5 := of_not_ne (fun hu => cl166 p3 hu p4)
    let p6 := fun hu => cl409 hu p5
    let p7 := fun hu => cl270 hu a1
    let p8 := fun hu => cl274 hu a0
    let p9 := of_not_ne (fun hu => cl38 p7 p8 hu)
    let p10 := fun hu => cl278 p9 hu
    cl134 p2 p6 p10
  have cl594 : col 16 = 0 → col 0 ≠ 1 → col 28 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl583 hu a2
    let p1 := fun hu => cl212 hu a2
    let p2 := fun hu => cl593 hu a0 p1
    let p3 := fun hu => cl392 a2 hu
    let p4 := of_not_ne (fun hu => cl499 p0 hu p2 p3)
    let p5 := fun hu => cl270 hu a0
    let p6 := fun hu => cl267 hu a0
    let p7 := fun hu => cl592 hu a2
    let p8 := fun hu => cl386 a2 hu
    let p9 := fun hu => cl368 hu a2
    let p10 := fun hu => cl257 hu a2
    let p11 := fun hu => cl68 a0 hu
    cl509 p4 p2 p5 p6 a1 p7 p3 p8 p9 p10 p11
  have cl595 : col 21 = 0 → col 31 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl354 a0 hu
    let p1 := fun hu => cl88 a0 hu
    let p2 := fun hu => cl442 hu p0 p1
    let p3 := of_not_ne (fun hu => cl126 a1 hu p2)
    let p4 := of_not_ne (fun hu => cl130 p0 hu a2)
    cl403 p3 p4
  have cl598 : col 22 = 0 → col 20 = 1 → col 28 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl349 a1 hu
    let p1 := fun hu => cl368 hu a2
    let p2 := of_not_ne (fun hu => cl98 hu p0 p1)
    let p3 := fun hu => cl246 hu p2
    let p4 := fun hu => cl360 a0 hu
    let p5 := fun hu => cl580 p4 hu a2
    let p6 := fun hu => cl282 hu a0
    let p7 := fun hu => cl280 hu a1
    let p8 := of_not_ne (fun hu => cl42 p6 p7 hu)
    let p9 := fun hu => cl242 hu p8
    cl26 p3 p5 p9
  have cl599 : col 16 = 1 → col 8 ≠ 0 → col 13 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl331 a0 hu
    let p1 := fun hu => cl543 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl306 hu p2
    let p4 := fun hu => cl268 hu a0
    let p5 := of_not_ne (fun hu => cl34 a1 p4 hu)
    let p6 := fun hu => cl266 p5 hu
    cl54 p3 a2 p6
  have cl600 : col 6 = 2 → col 22 ≠ 0 → col 9 ≠ 1 → col 16 ≠ 0 → col 10 ≠ 1 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl242 a0 hu
    let p1 := of_not_ne (fun hu => cl42 hu a4 p0)
    let p2 := fun hu => cl261 hu p1
    let p3 := fun hu => cl599 hu p2 a5
    let p4 := of_not_ne (fun hu => cl66 a3 p3 hu)
    let p5 := fun hu => cl272 hu p4
    let p6 := of_not_ne (fun hu => cl38 hu a2 p5)
    let p7 := fun hu => cl186 hu p6
    let p8 := fun hu => cl329 p4 hu
    let p9 := of_not_ne (fun hu => cl90 a1 hu p8)
    let p10 := fun hu => cl196 hu p9
    let p11 := fun hu => cl573 a0 a4 hu
    cl6 p7 p10 p11
  have cl601 : col 16 = 2 → col 1 ≠ 2 → col 22 ≠ 0 → col 9 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl272 hu a0
    let p1 := of_not_ne (fun hu => cl38 hu a3 p0)
    let p2 := fun hu => cl186 hu p1
    let p3 := fun hu => cl329 a0 hu
    let p4 := of_not_ne (fun hu => cl90 a2 hu p3)
    let p5 := fun hu => cl196 hu p4
    cl6 p2 p5 a1
  have cl602 : col 20 = 1 → col 20 ≠ 2 → col 28 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl178 hu a0
    let p1 := fun hu => cl594 hu p0 a2
    let p2 := fun hu => cl349 a0 hu
    let p3 := fun hu => cl368 hu a2
    let p4 := of_not_ne (fun hu => cl98 hu p2 p3)
    let p5 := fun hu => cl246 hu p4
    let p6 := fun hu => cl598 hu a0 a2
    let p7 := fun hu => cl583 hu a2
    let p8 := fun hu => cl253 hu a0
    let p9 := fun hu => cl257 hu a2
    let p10 := of_not_ne (fun hu => cl30 hu p8 p9)
    let p11 := fun hu => cl258 p10 hu
    let p12 := fun hu => cl386 a2 hu
    let p13 := fun hu => cl595 hu p11 p12
    let p14 := fun hu => cl392 a2 hu
    let p15 := of_not_ne (fun hu => cl499 p7 p13 hu p14)
    let p16 := fun hu => cl274 hu p15
    let p17 := fun hu => cl280 hu a0
    let p18 := fun hu => cl592 hu a2
    let p19 := fun hu => cl577 hu p18
    let p20 := fun hu => cl600 hu p6 p16 p1 p17 p19
    let p21 := of_not_ne (fun hu => cl26 p5 hu p20)
    let p22 := of_not_ne (fun hu => cl580 hu p21 a2)
    let p23 := fun hu => cl300 hu p22
    let p24 := fun hu => cl430 hu
    let p25 := of_not_ne (fun hu => cl50 p23 p24 hu)
    let p26 := fun hu => cl191 hu p25
    let p27 := fun hu => cl601 hu p26 p6 p16
    let p28 := of_not_ne (fun hu => cl66 p1 hu p27)
    let p29 := of_not_ne (fun hu => cl599 p28 hu p19)
    let p30 := fun hu => cl328 p28 hu
    let p31 := of_not_ne (fun hu => cl453 p22 p2 p30 hu a1)
    cl261 p29 p31
  have cl603 : col 16 ≠ 0 → col 20 = 0 → col 28 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl592 hu a2
    let p1 := fun hu => cl577 hu p0
    let p2 := fun hu => cl348 a1 hu
    let p3 := fun hu => cl368 hu a2
    let p4 := of_not_ne (fun hu => cl98 p2 hu p3)
    let p5 := fun hu => cl247 hu p4
    let p6 := fun hu => cl279 hu a1
    let p7 := fun hu => cl587 hu p5 a0 p6 a2
    let p8 := fun hu => cl392 a2 hu
    let p9 := fun hu => cl512 hu p7 p8
    let p10 := fun hu => cl386 a2 hu
    let p11 := fun hu => cl553 hu p9 p10
    let p12 := fun hu => cl257 hu a2
    let p13 := of_not_ne (fun hu => cl572 a1 hu p11 p12)
    let p14 := fun hu => cl184 p13 hu
    let p15 := of_not_ne (fun hu => cl146 p0 p14 hu)
    let p16 := fun hu => cl305 hu p15
    let p17 := of_not_ne (fun hu => cl54 hu p1 p16)
    let p18 := fun hu => cl264 hu p17
    let p19 := fun hu => cl175 p13 hu
    let p20 := of_not_ne (fun hu => cl34 p18 p19 hu)
    let p21 := fun hu => cl599 hu p18 p1
    let p22 := of_not_ne (fun hu => cl66 a0 p21 hu)
    cl269 p20 p22
  have cl604 : col 16 = 0 → col 28 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl583 hu a1
    let p1 := fun hu => cl212 hu a1
    let p2 := fun hu => cl593 hu a0 p1
    let p3 := fun hu => cl392 a1 hu
    let p4 := of_not_ne (fun hu => cl499 p0 hu p2 p3)
    let p5 := of_not_ne (fun hu => cl594 a0 hu a1)
    let p6 := fun hu => cl5 p5 hu
    let p7 := fun hu => cl592 hu a1
    let p8 := fun hu => cl386 a1 hu
    cl506 p4 p6 p7 p8
  have cl605 : col 0 = 1 → col 28 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl592 hu a1
    let p1 := fun hu => cl577 hu p0
    let p2 := fun hu => cl184 a0 hu
    let p3 := of_not_ne (fun hu => cl146 p0 p2 hu)
    let p4 := fun hu => cl305 hu p3
    let p5 := of_not_ne (fun hu => cl54 hu p1 p4)
    let p6 := fun hu => cl264 hu p5
    let p7 := fun hu => cl175 a0 hu
    let p8 := of_not_ne (fun hu => cl34 p6 p7 hu)
    let p9 := fun hu => cl604 hu a1
    let p10 := fun hu => cl599 hu p6 p1
    let p11 := of_not_ne (fun hu => cl66 p9 p10 hu)
    cl269 p8 p11
  have cl606 : col 22 = 0 → col 10 ≠ 1 → col 28 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl282 hu a0
    let p1 := of_not_ne (fun hu => cl42 p0 a1 hu)
    let p2 := fun hu => cl327 hu a0
    let p3 := fun hu => cl603 p2 hu a2
    let p4 := fun hu => cl598 a0 hu a2
    let p5 := of_not_ne (fun hu => cl82 p3 p4 hu)
    cl281 p1 p5
  have cl607 : col 21 ≠ 0 → col 8 = 1 → col 16 = 2 → col 28 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl386 a3 hu
    let p1 := fun hu => cl553 hu a0 p0
    let p2 := fun hu => cl574 a1 hu p1 a3
    let p3 := fun hu => cl262 a1 hu
    let p4 := fun hu => cl606 hu p3 a3
    let p5 := of_not_ne (fun hu => cl601 a2 p2 p4 hu)
    let p6 := fun hu => cl583 hu a3
    let p7 := fun hu => cl392 a3 hu
    let p8 := of_not_ne (fun hu => cl499 p6 a0 hu p7)
    cl274 p5 p8
  have cl608 : col 20 ≠ 2 → col 28 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl604 hu a1
    let p1 := fun hu => cl602 hu a0 a1
    let p2 := of_not_ne (fun hu => cl82 hu p1 a0)
    cl603 p0 p2 a1
  have cl609 : col 16 = 2 → col 28 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl605 hu a1
    let p1 := of_not_ne (fun hu => cl608 hu a1)
    let p2 := fun hu => cl179 hu p1
    let p3 := of_not_ne (fun hu => cl2 hu p0 p2)
    let p4 := fun hu => cl592 hu a1
    let p5 := fun hu => cl386 a1 hu
    let p6 := fun hu => cl506 hu p2 p4 p5
    let p7 := fun hu => cl607 p6 hu a0 a1
    let p8 := fun hu => cl269 hu a0
    let p9 := of_not_ne (fun hu => cl34 hu p7 p8)
    cl174 p3 p9
  have cl610 : col 28 = 2 → False := fun a0 =>
    let p0 := fun hu => cl605 hu a0
    let p1 := of_not_ne (fun hu => cl608 hu a0)
    let p2 := fun hu => cl179 hu p1
    let p3 := of_not_ne (fun hu => cl2 hu p0 p2)
    let p4 := fun hu => cl604 hu a0
    let p5 := fun hu => cl609 hu a0
    let p6 := of_not_ne (fun hu => cl66 p4 hu p5)
    let p7 := fun hu => cl592 hu a0
    let p8 := fun hu => cl577 hu p7
    let p9 := of_not_ne (fun hu => cl599 p6 hu p8)
    cl174 p3 p9
  have cl613 : col 34 = 1 → col 4 ≠ 0 → col 25 ≠ 1 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl139 hu a0
    let p1 := fun hu => cl484 hu p0 a3
    let p2 := fun hu => cl610 hu
    cl437 a0 a1 a2 p1 p2
  have cl614 : col 28 = 1 → col 40 ≠ 0 → col 23 ≠ 2 → col 5 ≠ 0 → col 9 ≠ 1 → col 24 ≠ 2 → col 8 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl367 hu a0
    let p1 := of_not_ne (fun hu => cl98 hu p0 a5)
    let p2 := fun hu => cl246 hu p1
    let p3 := fun hu => cl551 a0 hu
    let p4 := of_not_ne (fun hu => cl22 a3 hu p3)
    let p5 := fun hu => cl235 p4 hu
    let p6 := fun hu => cl394 a0 hu
    let p7 := of_not_ne (fun hu => cl162 a1 p6 hu)
    let p8 := fun hu => cl341 hu p7
    let p9 := fun hu => cl475 hu p5 a3 p8
    let p10 := fun hu => cl613 hu p9 p5 a2
    let p11 := of_not_ne (fun hu => cl447 a0 hu p10 p9 p5)
    let p12 := fun hu => cl251 hu p11
    let p13 := of_not_ne (fun hu => cl26 p2 hu p12)
    let p14 := fun hu => cl144 hu p11
    let p15 := fun hu => cl226 hu a0
    let p16 := of_not_ne (fun hu => cl18 p9 p15 hu)
    let p17 := fun hu => cl224 p16 hu
    let p18 := of_not_ne (fun hu => cl102 hu p5 p17)
    let p19 := fun hu => cl288 hu p18
    let p20 := of_not_ne (fun hu => cl492 p12 a6 hu p14 a4 p19 a7)
    cl241 p13 p20
  have cl615 : col 36 ≠ 0 → col 9 ≠ 1 → col 20 = 2 → col 13 ≠ 2 → col 8 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl577 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a3)
    let p2 := fun hu => cl306 p1 hu
    let p3 := fun hu => cl543 hu
    let p4 := of_not_ne (fun hu => cl166 p2 hu p3)
    let p5 := fun hu => cl409 hu p4
    let p6 := fun hu => cl599 hu a4 p0
    let p7 := of_not_ne (fun hu => cl66 hu p6 a5)
    let p8 := fun hu => cl270 hu p7
    let p9 := of_not_ne (fun hu => cl38 p8 a1 hu)
    let p10 := fun hu => cl278 p9 hu
    let p11 := of_not_ne (fun hu => cl134 hu p5 p10)
    let p12 := fun hu => cl405 p11 hu
    let p13 := fun hu => cl440 p7 hu a1
    let p14 := fun hu => cl228 hu p1
    let p15 := fun hu => cl350 a2 hu
    let p16 := fun hu => cl614 hu p12 p13 p14 a1 p15 a4 a5
    let p17 := fun hu => cl610 hu
    let p18 := of_not_ne (fun hu => cl114 hu p16 p17)
    let p19 := fun hu => cl390 p18 hu
    let p20 := fun hu => cl498 hu p13 p8 a5
    let p21 := fun hu => cl487 hu p19 p20
    cl563 p21 a2 p18 a0
  have cl616 : col 4 ≠ 1 → col 28 = 0 → col 22 ≠ 1 → col 25 ≠ 0 → col 11 ≠ 2 → col 20 ≠ 1 → col 8 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl116 a1 hu
    let p1 := fun hu => cl451 hu a0 a3 a4 p0
    let p2 := of_not_ne (fun hu => cl459 a1 hu a5 p1 a0 a3 a6 a4 a7)
    let p3 := of_not_ne (fun hu => cl452 a1 a2 hu p1 a0 a3 a4)
    cl240 p2 p3
  have cl617 : col 36 = 0 → col 7 ≠ 2 → col 20 ≠ 1 → col 21 ≠ 0 → col 8 = 2 → col 8 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl183 hu a0
    let p1 := fun hu => cl176 hu a4
    let p2 := of_not_ne (fun hu => cl2 p0 hu p1)
    let p3 := fun hu => cl181 p2 hu
    let p4 := fun hu => cl381 hu a0
    let p5 := fun hu => cl435 hu
    let p6 := of_not_ne (fun hu => cl110 p4 p5 hu)
    let p7 := fun hu => cl380 p6 hu
    let p8 := of_not_ne (fun hu => cl126 hu p3 p7)
    let p9 := fun hu => cl258 hu p8
    let p10 := of_not_ne (fun hu => cl30 p9 hu a1)
    let p11 := fun hu => cl256 p10 hu
    let p12 := fun hu => cl592 a0 hu
    let p13 := of_not_ne (fun hu => cl114 hu p11 p12)
    let p14 := fun hu => cl210 hu p13
    let p15 := fun hu => cl303 hu a0
    let p16 := fun hu => cl266 a4 hu
    let p17 := of_not_ne (fun hu => cl54 p15 hu p16)
    let p18 := fun hu => cl307 p17 hu
    let p19 := fun hu => cl543 hu
    let p20 := of_not_ne (fun hu => cl166 hu p18 p19)
    let p21 := fun hu => cl408 hu p20
    let p22 := fun hu => cl393 p13 hu
    let p23 := fun hu => cl229 hu p17
    let p24 := fun hu => cl36 hu a4
    let p25 := fun hu => cl567 p24 hu
    let p26 := of_not_ne (fun hu => cl22 hu p23 p25)
    let p27 := fun hu => cl231 p26 hu
    let p28 := fun hu => cl330 hu p20
    let p29 := of_not_ne (fun hu => cl66 p28 hu a6)
    let p30 := fun hu => cl328 p29 hu
    let p31 := fun hu => cl234 p26 hu
    let p32 := fun hu => cl414 a0 hu
    let p33 := fun hu => cl540 hu
    let p34 := of_not_ne (fun hu => cl154 p32 p33 hu)
    let p35 := fun hu => cl296 hu p34
    let p36 := of_not_ne (fun hu => cl616 hu p13 p30 p31 p35 a2 a5 a6)
    let p37 := fun hu => cl220 p36 hu
    let p38 := of_not_ne (fun hu => cl74 p27 p37 hu)
    let p39 := fun hu => cl341 p38 hu
    let p40 := of_not_ne (fun hu => cl162 p22 hu p39)
    let p41 := fun hu => cl406 hu p40
    let p42 := of_not_ne (fun hu => cl134 p21 p41 hu)
    let p43 := fun hu => cl218 hu p42
    let p44 := of_not_ne (fun hu => cl14 p14 hu p43)
    let p45 := of_not_ne (fun hu => cl586 p29 p41 hu)
    let p46 := fun hu => cl273 p45 hu
    let p47 := fun hu => cl390 p13 hu
    let p48 := fun hu => cl353 hu p6
    let p49 := of_not_ne (fun hu => cl86 a3 hu p48)
    let p50 := fun hu => cl358 p49 hu
    let p51 := of_not_ne (fun hu => cl150 p47 p50 hu)
    let p52 := fun hu => cl398 hu p51
    let p53 := of_not_ne (fun hu => cl118 p46 hu p52)
    cl214 p44 p53
  have cl618 : col 28 = 0 → col 29 ≠ 1 → col 9 ≠ 0 → col 36 ≠ 0 → col 20 = 2 → col 8 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl563 hu a4 a0 a3)
    let p1 := fun hu => cl390 a0 hu
    let p2 := of_not_ne (fun hu => cl487 p0 p1 hu)
    let p3 := fun hu => cl366 hu a0
    let p4 := fun hu => cl350 a4 hu
    let p5 := of_not_ne (fun hu => cl98 p3 hu p4)
    let p6 := fun hu => cl247 hu p5
    let p7 := fun hu => cl359 p0 hu
    let p8 := fun hu => cl356 p0 hu
    let p9 := fun hu => cl254 hu a4
    let p10 := of_not_ne (fun hu => cl502 p6 a1 a2 a5 hu a3 p7 p8 p4 p9 a6)
    let p11 := fun hu => cl283 p10 hu
    cl465 p2 p11 a2 a6
  have cl619 : col 29 = 2 → col 23 ≠ 1 → col 40 ≠ 1 → col 4 ≠ 1 → col 3 ≠ 1 → col 25 ≠ 1 → col 41 = 1 → col 9 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl498 a0 hu a7 a8)
    let p1 := fun hu => cl96 hu p0
    let p2 := fun hu => cl215 hu a0
    let p3 := of_not_ne (fun hu => cl14 hu a4 p2)
    let p4 := fun hu => cl210 p3 hu
    let p5 := fun hu => cl583 a0 hu
    let p6 := of_not_ne (fun hu => cl114 p4 hu p5)
    let p7 := fun hu => cl373 hu p6
    let p8 := fun hu => cl216 p3 hu
    let p9 := of_not_ne (fun hu => cl536 a6 p8 a2 hu)
    let p10 := fun hu => cl221 hu p9
    let p11 := of_not_ne (fun hu => cl18 hu a3 p10)
    let p12 := fun hu => cl222 p11 hu
    let p13 := of_not_ne (fun hu => cl102 p12 a5 hu)
    let p14 := fun hu => cl290 hu p13
    let p15 := fun hu => cl454 hu p7 p12 p14
    cl511 p1 p15 a1 p14
  have cl620 : col 22 = 1 → col 28 = 1 → col 41 = 1 → col 5 ≠ 0 → col 9 = 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl361 a0 hu
    let p1 := fun hu => cl394 a1 hu
    let p2 := fun hu => cl226 hu a1
    let p3 := fun hu => cl211 hu a1
    let p4 := fun hu => cl551 a1 hu
    let p5 := of_not_ne (fun hu => cl22 a3 hu p4)
    let p6 := fun hu => cl235 p5 hu
    let p7 := fun hu => cl39 hu a4
    let p8 := fun hu => cl619 hu p0 p1 p2 p3 p6 a2 p7 a5
    let p9 := of_not_ne (fun hu => cl552 a4 p8 hu)
    let p10 := fun hu => cl93 a0 hu
    let p11 := of_not_ne (fun hu => cl531 p9 hu p10)
    let p12 := fun hu => cl363 p11 hu
    let p13 := fun hu => cl277 a4 hu
    let p14 := fun hu => cl274 a4 hu
    let p15 := of_not_ne (fun hu => cl118 hu p14 p8)
    let p16 := fun hu => cl213 hu p15
    let p17 := of_not_ne (fun hu => cl14 p16 p3 hu)
    let p18 := fun hu => cl218 p17 hu
    let p19 := of_not_ne (fun hu => cl134 hu p13 p18)
    let p20 := fun hu => cl405 p19 hu
    let p21 := of_not_ne (fun hu => cl162 p20 p1 hu)
    let p22 := fun hu => cl341 hu p21
    let p23 := fun hu => cl475 hu p6 a3 p22
    let p24 := fun hu => cl96 p11 hu
    let p25 := fun hu => cl613 hu p23 p6 p24
    let p26 := of_not_ne (fun hu => cl138 p12 p25 hu)
    let p27 := fun hu => cl413 p26 hu
    cl447 a1 p27 p25 p23 p6
  have cl621 : col 35 = 2 → col 11 ≠ 0 → col 29 ≠ 2 → col 6 ≠ 0 → col 8 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl251 hu a0
    let p1 := of_not_ne (fun hu => cl26 a3 hu p0)
    let p2 := fun hu => cl241 p1 hu
    let p3 := fun hu => cl144 hu a0
    let p4 := fun hu => cl478 hu p0 p3 a1
    cl444 p2 p4 p0 a4 a2 a5
  have cl622 : col 20 ≠ 1 → col 20 ≠ 0 → col 21 ≠ 0 → col 8 ≠ 0 → col 8 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl82 a1 a0 hu)
    let p1 := fun hu => cl254 hu p0
    let p2 := of_not_ne (fun hu => cl34 a3 a4 hu)
    let p3 := fun hu => cl617 hu p1 a0 a2 p2 a4 a5
    let p4 := fun hu => cl266 p2 hu
    let p5 := of_not_ne (fun hu => cl615 p3 hu p0 p4 a3 a5)
    let p6 := fun hu => cl274 p5 hu
    let p7 := fun hu => cl39 hu p5
    let p8 := fun hu => cl618 hu p6 p7 p3 p0 a3 a5
    let p9 := fun hu => cl610 hu
    let p10 := of_not_ne (fun hu => cl114 p8 hu p9)
    let p11 := fun hu => cl577 hu p3
    let p12 := of_not_ne (fun hu => cl54 hu p11 p4)
    let p13 := fun hu => cl228 hu p12
    let p14 := fun hu => cl567 a3 hu
    let p15 := of_not_ne (fun hu => cl22 p13 hu p14)
    let p16 := fun hu => cl235 p15 hu
    let p17 := fun hu => cl277 p5 hu
    let p18 := fun hu => cl306 p12 hu
    let p19 := fun hu => cl543 hu
    let p20 := of_not_ne (fun hu => cl166 p18 hu p19)
    let p21 := fun hu => cl620 hu p10 p20 p13 p5 a5
    let p22 := fun hu => cl465 hu p21 p7 a5
    let p23 := of_not_ne (fun hu => cl118 hu p6 p22)
    let p24 := fun hu => cl213 hu p23
    let p25 := fun hu => cl211 hu p10
    let p26 := of_not_ne (fun hu => cl14 p24 p25 hu)
    let p27 := fun hu => cl218 p26 hu
    let p28 := of_not_ne (fun hu => cl134 hu p17 p27)
    let p29 := fun hu => cl405 p28 hu
    let p30 := fun hu => cl394 p10 hu
    let p31 := of_not_ne (fun hu => cl162 p29 p30 hu)
    let p32 := fun hu => cl341 hu p31
    let p33 := fun hu => cl475 hu p16 p13 p32
    let p34 := fun hu => cl599 hu a3 p11
    let p35 := of_not_ne (fun hu => cl66 hu p34 a5)
    let p36 := fun hu => cl327 p35 hu
    let p37 := of_not_ne (fun hu => cl90 p36 p21 hu)
    let p38 := fun hu => cl362 p37 hu
    let p39 := fun hu => cl613 hu p33 p16 p38
    let p40 := of_not_ne (fun hu => cl447 p10 hu p39 p33 p16)
    let p41 := fun hu => cl367 hu p10
    let p42 := fun hu => cl350 p0 hu
    let p43 := of_not_ne (fun hu => cl98 hu p41 p42)
    let p44 := fun hu => cl246 hu p43
    let p45 := of_not_ne (fun hu => cl621 p40 hu p22 p44 a3 a5)
    let p46 := fun hu => cl226 hu p10
    let p47 := of_not_ne (fun hu => cl18 p33 p46 hu)
    let p48 := fun hu => cl224 p47 hu
    let p49 := of_not_ne (fun hu => cl102 hu p16 p48)
    cl288 p45 p49
  have cl623 : col 4 ≠ 0 → col 23 ≠ 2 → col 29 ≠ 2 → col 28 = 1 → col 25 ≠ 1 → col 6 ≠ 0 → col 8 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl613 hu a0 a4 a1
    let p1 := of_not_ne (fun hu => cl447 a3 hu p0 a0 a4)
    let p2 := of_not_ne (fun hu => cl621 p1 hu a2 a5 a6 a7)
    let p3 := fun hu => cl226 hu a3
    let p4 := of_not_ne (fun hu => cl18 a0 p3 hu)
    let p5 := fun hu => cl224 p4 hu
    let p6 := of_not_ne (fun hu => cl102 hu a4 p5)
    cl288 p2 p6
  have cl624 : col 22 ≠ 1 → col 28 = 1 → col 33 ≠ 1 → col 5 ≠ 0 → col 16 = 0 → col 22 ≠ 0 → col 6 ≠ 0 → col 8 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl211 hu a1
    let p1 := fun hu => cl394 a1 hu
    let p2 := of_not_ne (fun hu => cl90 a5 a0 hu)
    let p3 := fun hu => cl362 p2 hu
    let p4 := fun hu => cl270 hu a4
    let p5 := fun hu => cl465 hu a0 p4 a8
    let p6 := fun hu => cl551 a1 hu
    let p7 := of_not_ne (fun hu => cl22 a3 hu p6)
    let p8 := fun hu => cl235 p7 hu
    let p9 := of_not_ne (fun hu => cl623 hu p3 p5 a1 p8 a6 a7 a8)
    let p10 := of_not_ne (fun hu => cl475 p9 p8 a3 hu)
    let p11 := fun hu => cl341 p10 hu
    let p12 := of_not_ne (fun hu => cl162 hu p1 p11)
    let p13 := fun hu => cl405 hu p12
    let p14 := of_not_ne (fun hu => cl134 p13 a2 hu)
    let p15 := fun hu => cl218 hu p14
    let p16 := of_not_ne (fun hu => cl14 hu p0 p15)
    let p17 := fun hu => cl593 hu a4 p15
    let p18 := of_not_ne (fun hu => cl118 hu p17 p5)
    cl213 p16 p18
  have cl625 : col 28 = 1 → col 41 = 1 → col 5 ≠ 0 → col 16 = 0 → col 22 ≠ 0 → col 6 ≠ 0 → col 8 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl409 hu a1
    let p1 := of_not_ne (fun hu => cl624 hu a0 p0 a2 a3 a4 a5 a6 a7)
    let p2 := fun hu => cl620 p1 a0 a1 a2 hu a7
    let p3 := fun hu => cl440 a3 hu p2
    let p4 := fun hu => cl361 p1 hu
    let p5 := fun hu => cl394 a0 hu
    let p6 := fun hu => cl226 hu a0
    let p7 := fun hu => cl211 hu a0
    let p8 := fun hu => cl551 a0 hu
    let p9 := of_not_ne (fun hu => cl22 a2 hu p8)
    let p10 := fun hu => cl235 p9 hu
    let p11 := fun hu => cl270 hu a3
    let p12 := fun hu => cl619 hu p4 p5 p6 p7 p10 a1 p11 a7
    let p13 := of_not_ne (fun hu => cl623 hu p3 p12 a0 p10 a5 a6 a7)
    let p14 := of_not_ne (fun hu => cl475 p13 p10 a2 hu)
    let p15 := of_not_ne (fun hu => cl38 p11 p2 hu)
    let p16 := fun hu => cl278 p15 hu
    let p17 := of_not_ne (fun hu => cl134 hu p0 p16)
    let p18 := fun hu => cl405 p17 hu
    let p19 := of_not_ne (fun hu => cl162 p18 p5 hu)
    cl341 p14 p19
  have cl626 : col 20 = 1 → col 21 ≠ 0 → col 13 ≠ 2 → col 10 ≠ 2 → col 0 ≠ 2 → col 8 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl280 hu a0
    let p1 := fun hu => cl85 a0 hu
    let p2 := fun hu => cl178 hu a0
    let p3 := of_not_ne (fun hu => cl2 hu p2 a4)
    let p4 := fun hu => cl183 p3 hu
    let p5 := fun hu => cl577 hu p4
    let p6 := of_not_ne (fun hu => cl54 hu p5 a2)
    let p7 := fun hu => cl306 p6 hu
    let p8 := fun hu => cl543 hu
    let p9 := of_not_ne (fun hu => cl166 p7 hu p8)
    let p10 := fun hu => cl228 hu p6
    let p11 := fun hu => cl599 hu a5 p5
    let p12 := of_not_ne (fun hu => cl66 hu p11 a6)
    let p13 := of_not_ne (fun hu => cl42 hu p0 a3)
    let p14 := fun hu => cl282 p13 hu
    let p15 := fun hu => cl240 hu p13
    let p16 := fun hu => cl625 hu p9 p10 p12 p14 p15 a5 a6
    let p17 := fun hu => cl608 p1 hu
    let p18 := of_not_ne (fun hu => cl114 hu p16 p17)
    let p19 := fun hu => cl366 hu p18
    let p20 := fun hu => cl466 hu p1 p0 p19
    let p21 := fun hu => cl390 p18 hu
    let p22 := fun hu => cl384 p18 hu
    let p23 := fun hu => cl180 p3 hu
    let p24 := fun hu => cl255 hu p18
    let p25 := fun hu => cl253 hu a0
    let p26 := of_not_ne (fun hu => cl30 p24 p25 hu)
    let p27 := fun hu => cl260 p26 hu
    let p28 := of_not_ne (fun hu => cl126 p23 hu p27)
    let p29 := fun hu => cl403 p28 hu
    let p30 := of_not_ne (fun hu => cl130 p22 p29 hu)
    let p31 := fun hu => cl356 hu p30
    let p32 := of_not_ne (fun hu => cl86 a1 hu p31)
    let p33 := fun hu => cl358 p32 hu
    let p34 := of_not_ne (fun hu => cl150 p21 p33 hu)
    let p35 := fun hu => cl398 hu p34
    let p36 := of_not_ne (fun hu => cl444 p0 hu p20 a5 p35 a6)
    let p37 := fun hu => cl387 p18 hu
    let p38 := of_not_ne (fun hu => cl26 p15 hu p20)
    let p39 := fun hu => cl250 p38 hu
    let p40 := of_not_ne (fun hu => cl142 p37 p39 hu)
    let p41 := of_not_ne (fun hu => cl446 p40 hu a5 p2 p34 p17 a6)
    let p42 := fun hu => cl225 hu p18
    let p43 := fun hu => cl567 a5 hu
    let p44 := of_not_ne (fun hu => cl22 p10 hu p43)
    let p45 := fun hu => cl235 p44 hu
    let p46 := of_not_ne (fun hu => cl613 p41 p42 p45 hu)
    cl96 p36 p46
  have cl627 : col 29 ≠ 2 → col 28 = 0 → col 10 = 1 → col 20 ≠ 1 → col 13 ≠ 2 → col 8 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl210 hu a1
    let p1 := fun hu => cl390 a1 hu
    let p2 := fun hu => cl487 hu p1 a0
    let p3 := of_not_ne (fun hu => cl490 a2 p2 a1 hu a4)
    let p4 := fun hu => cl303 hu p3
    let p5 := of_not_ne (fun hu => cl54 p4 hu a4)
    let p6 := fun hu => cl307 p5 hu
    let p7 := fun hu => cl543 hu
    let p8 := of_not_ne (fun hu => cl166 hu p6 p7)
    let p9 := fun hu => cl408 hu p8
    let p10 := fun hu => cl393 a1 hu
    let p11 := fun hu => cl229 hu p5
    let p12 := fun hu => cl568 a1 hu
    let p13 := of_not_ne (fun hu => cl22 hu p11 p12)
    let p14 := fun hu => cl231 p13 hu
    let p15 := fun hu => cl283 a2 hu
    let p16 := fun hu => cl234 p13 hu
    let p17 := fun hu => cl414 p3 hu
    let p18 := fun hu => cl540 hu
    let p19 := of_not_ne (fun hu => cl154 p17 p18 hu)
    let p20 := fun hu => cl296 hu p19
    let p21 := of_not_ne (fun hu => cl616 hu a1 p15 p16 p20 a3 a5 a6)
    let p22 := fun hu => cl220 p21 hu
    let p23 := of_not_ne (fun hu => cl74 p14 p22 hu)
    let p24 := fun hu => cl341 p23 hu
    let p25 := of_not_ne (fun hu => cl162 p10 hu p24)
    let p26 := fun hu => cl406 hu p25
    let p27 := of_not_ne (fun hu => cl134 p9 p26 hu)
    let p28 := fun hu => cl218 hu p27
    let p29 := of_not_ne (fun hu => cl14 p0 hu p28)
    let p30 := fun hu => cl330 hu p8
    let p31 := of_not_ne (fun hu => cl66 p30 hu a6)
    let p32 := of_not_ne (fun hu => cl586 p31 p26 hu)
    let p33 := fun hu => cl273 p32 hu
    let p34 := of_not_ne (fun hu => cl118 p33 hu a0)
    cl214 p29 p34
  have cl628 : col 28 = 0 → col 21 ≠ 0 → col 8 ≠ 0 → col 8 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl34 a2 a3 hu)
    let p1 := fun hu => cl266 p0 hu
    let p2 := fun hu => cl263 p0 hu
    let p3 := fun hu => cl176 hu p0
    let p4 := fun hu => cl626 hu a1 p1 p2 p3 a2 a4
    let p5 := of_not_ne (fun hu => cl622 p4 hu a1 a2 a3 a4)
    let p6 := fun hu => cl279 hu p5
    let p7 := of_not_ne (fun hu => cl42 p6 hu p2)
    let p8 := of_not_ne (fun hu => cl627 hu a0 p7 p4 p1 a3 a4)
    let p9 := fun hu => cl283 p7 hu
    let p10 := of_not_ne (fun hu => cl465 p8 p9 hu a4)
    let p11 := fun hu => cl270 p10 hu
    let p12 := of_not_ne (fun hu => cl66 p11 hu a4)
    let p13 := of_not_ne (fun hu => cl599 p12 a2 hu)
    let p14 := fun hu => cl435 hu
    let p15 := fun hu => cl390 a0 hu
    let p16 := fun hu => cl398 p8 hu
    let p17 := of_not_ne (fun hu => cl150 p15 hu p16)
    let p18 := fun hu => cl358 hu p17
    let p19 := of_not_ne (fun hu => cl86 a1 p18 hu)
    let p20 := fun hu => cl353 p19 hu
    let p21 := of_not_ne (fun hu => cl110 hu p14 p20)
    let p22 := fun hu => cl381 p21 hu
    cl577 p13 p22
  have cl629 : col 21 ≠ 0 → col 8 ≠ 0 → col 8 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl628 hu a0 a1 a2 a3
    let p1 := fun hu => cl610 hu
    let p2 := of_not_ne (fun hu => cl114 p0 hu p1)
    let p3 := fun hu => cl367 hu p2
    let p4 := of_not_ne (fun hu => cl34 a1 a2 hu)
    let p5 := fun hu => cl266 p4 hu
    let p6 := fun hu => cl263 p4 hu
    let p7 := fun hu => cl176 hu p4
    let p8 := fun hu => cl626 hu a0 p5 p6 p7 a1 a3
    let p9 := of_not_ne (fun hu => cl622 p8 hu a0 a1 a2 a3)
    let p10 := fun hu => cl279 hu p9
    let p11 := of_not_ne (fun hu => cl42 p10 hu p6)
    let p12 := fun hu => cl283 p11 hu
    let p13 := fun hu => cl84 p9 hu
    let p14 := fun hu => cl453 hu p3 p12 p10 p13
    let p15 := fun hu => cl256 hu p2
    let p16 := of_not_ne (fun hu => cl483 p13 p15 p11 hu p5)
    let p17 := fun hu => cl414 p16 hu
    let p18 := fun hu => cl540 hu
    let p19 := of_not_ne (fun hu => cl154 p17 p18 hu)
    let p20 := fun hu => cl296 hu p19
    let p21 := fun hu => cl455 hu p14 p20
    let p22 := fun hu => cl252 hu p9
    let p23 := fun hu => cl388 p2 hu
    let p24 := fun hu => cl457 hu p22 p8 p23 a2 p1 a3
    let p25 := of_not_ne (fun hu => cl138 hu p21 p24)
    let p26 := fun hu => cl373 hu p2
    let p27 := fun hu => cl303 hu p16
    let p28 := of_not_ne (fun hu => cl54 p27 hu p5)
    let p29 := fun hu => cl229 hu p28
    let p30 := fun hu => cl567 a1 hu
    let p31 := of_not_ne (fun hu => cl22 hu p29 p30)
    let p32 := fun hu => cl234 p31 hu
    cl454 p25 p26 p32 p20
  have cl630 : col 36 = 0 → col 28 = 1 → col 8 ≠ 0 → col 8 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl373 hu a1
    let p1 := fun hu => cl303 hu a0
    let p2 := of_not_ne (fun hu => cl34 a2 a3 hu)
    let p3 := fun hu => cl266 p2 hu
    let p4 := of_not_ne (fun hu => cl54 p1 hu p3)
    let p5 := fun hu => cl229 hu p4
    let p6 := fun hu => cl551 a1 hu
    let p7 := of_not_ne (fun hu => cl22 hu p5 p6)
    let p8 := fun hu => cl234 p7 hu
    let p9 := fun hu => cl414 a0 hu
    let p10 := fun hu => cl540 hu
    let p11 := of_not_ne (fun hu => cl154 p9 p10 hu)
    let p12 := fun hu => cl296 hu p11
    let p13 := fun hu => cl454 hu p0 p8 p12
    let p14 := fun hu => cl183 hu a0
    let p15 := fun hu => cl176 hu p2
    let p16 := of_not_ne (fun hu => cl2 p14 hu p15)
    let p17 := fun hu => cl181 p16 hu
    let p18 := fun hu => cl381 hu a0
    let p19 := fun hu => cl435 hu
    let p20 := of_not_ne (fun hu => cl110 p18 p19 hu)
    let p21 := fun hu => cl380 p20 hu
    let p22 := of_not_ne (fun hu => cl126 hu p17 p21)
    let p23 := fun hu => cl258 hu p22
    let p24 := fun hu => cl178 p16 hu
    let p25 := fun hu => cl388 a1 hu
    let p26 := fun hu => cl117 a1 hu
    let p27 := fun hu => cl457 hu p23 p24 p25 a3 p26 a4
    let p28 := of_not_ne (fun hu => cl138 p13 hu p27)
    let p29 := of_not_ne (fun hu => cl455 p28 hu p12)
    let p30 := fun hu => cl367 hu a1
    let p31 := fun hu => cl307 p4 hu
    let p32 := fun hu => cl543 hu
    let p33 := of_not_ne (fun hu => cl166 hu p31 p32)
    let p34 := fun hu => cl330 hu p33
    let p35 := of_not_ne (fun hu => cl66 p34 hu a4)
    let p36 := fun hu => cl328 p35 hu
    let p37 := fun hu => cl256 hu a1
    let p38 := of_not_ne (fun hu => cl30 p23 p37 hu)
    let p39 := fun hu => cl254 p38 hu
    let p40 := of_not_ne (fun hu => cl497 p16 p39 a2 hu)
    let p41 := fun hu => cl43 hu p40
    cl453 p29 p30 p36 p41 p39
  have cl631 : col 28 = 1 → col 8 ≠ 0 → col 8 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl256 hu a0
    let p1 := fun hu => cl630 hu a0 a1 a2 a3
    let p2 := fun hu => cl577 hu p1
    let p3 := of_not_ne (fun hu => cl34 a1 a2 hu)
    let p4 := fun hu => cl266 p3 hu
    let p5 := of_not_ne (fun hu => cl54 hu p2 p4)
    let p6 := fun hu => cl306 p5 hu
    let p7 := fun hu => cl543 hu
    let p8 := of_not_ne (fun hu => cl166 p6 hu p7)
    let p9 := fun hu => cl228 hu p5
    let p10 := fun hu => cl599 hu a1 p2
    let p11 := of_not_ne (fun hu => cl66 hu p10 a3)
    let p12 := fun hu => cl327 p11 hu
    let p13 := of_not_ne (fun hu => cl625 a0 p8 p9 p11 p12 hu a1 a3)
    let p14 := fun hu => cl243 p13 hu
    let p15 := fun hu => cl28 p13 hu
    let p16 := of_not_ne (fun hu => cl629 hu a1 a2 a3)
    let p17 := fun hu => cl312 hu p16
    let p18 := fun hu => cl431 hu
    let p19 := of_not_ne (fun hu => cl58 p17 p18 hu)
    let p20 := fun hu => cl317 p19 hu
    let p21 := of_not_ne (fun hu => cl444 hu p14 p15 a1 p20 a3)
    let p22 := of_not_ne (fun hu => cl483 hu p0 p21 p1 p4)
    let p23 := fun hu => cl246 p13 hu
    let p24 := fun hu => cl367 hu a0
    let p25 := of_not_ne (fun hu => cl98 p23 p24 hu)
    cl350 p22 p25
  have cl632 : col 36 ≠ 0 → col 28 = 0 → col 36 ≠ 2 → col 29 ≠ 2 → col 32 ≠ 0 → col 21 ≠ 2 → col 21 ≠ 1 → col 13 ≠ 2 → col 8 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl146 a0 hu a2)
    let p1 := fun hu => cl184 hu p0
    let p2 := fun hu => cl448 hu a1 p1 a5
    let p3 := fun hu => cl488 p0 a5 a1 hu a7
    let p4 := fun hu => cl366 hu a1
    let p5 := fun hu => cl466 hu p2 p3 p4
    let p6 := of_not_ne (fun hu => cl449 p5 p3 hu a8 a3 a9)
    let p7 := fun hu => cl387 a1 hu
    let p8 := fun hu => cl415 p0 hu
    let p9 := fun hu => cl304 hu p0
    let p10 := fun hu => cl255 hu a1
    let p11 := of_not_ne (fun hu => cl467 p2 hu p3 a6 a4 p4 p10 a8 p1 a9)
    let p12 := of_not_ne (fun hu => cl478 p11 p5 p7 hu)
    let p13 := fun hu => cl48 p12 hu
    let p14 := fun hu => cl521 a7 a9 a6 a5 a1 p8 p9 p1 a0 hu p13
    let p15 := of_not_ne (fun hu => cl142 p7 hu p14)
    cl250 p6 p15
  have cl633 : col 8 ≠ 0 → col 8 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl631 hu a0 a1 a2
    let p1 := fun hu => cl610 hu
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl210 hu p2
    let p4 := of_not_ne (fun hu => cl629 hu a0 a1 a2)
    let p5 := fun hu => cl351 p4 hu
    let p6 := fun hu => cl435 hu
    let p7 := of_not_ne (fun hu => cl110 p5 p6 hu)
    let p8 := fun hu => cl383 p7 hu
    let p9 := fun hu => cl312 hu p4
    let p10 := fun hu => cl431 hu
    let p11 := of_not_ne (fun hu => cl58 p9 p10 hu)
    let p12 := fun hu => cl317 p11 hu
    let p13 := fun hu => cl354 p4 hu
    let p14 := fun hu => cl88 p4 hu
    let p15 := fun hu => cl87 p4 hu
    let p16 := of_not_ne (fun hu => cl34 a0 a1 hu)
    let p17 := fun hu => cl266 p16 hu
    let p18 := of_not_ne (fun hu => cl632 hu p2 p8 p12 p13 p14 p15 p17 a0 a2)
    let p19 := fun hu => cl303 hu p18
    let p20 := of_not_ne (fun hu => cl54 p19 hu p17)
    let p21 := fun hu => cl307 p20 hu
    let p22 := fun hu => cl543 hu
    let p23 := of_not_ne (fun hu => cl166 hu p21 p22)
    let p24 := fun hu => cl408 hu p23
    let p25 := fun hu => cl393 p2 hu
    let p26 := fun hu => cl229 hu p20
    let p27 := fun hu => cl567 a0 hu
    let p28 := of_not_ne (fun hu => cl22 hu p26 p27)
    let p29 := fun hu => cl231 p28 hu
    let p30 := fun hu => cl330 hu p23
    let p31 := of_not_ne (fun hu => cl66 p30 hu a2)
    let p32 := fun hu => cl328 p31 hu
    let p33 := fun hu => cl234 p28 hu
    let p34 := fun hu => cl414 p18 hu
    let p35 := fun hu => cl540 hu
    let p36 := of_not_ne (fun hu => cl154 p34 p35 hu)
    let p37 := fun hu => cl296 hu p36
    let p38 := fun hu => cl183 hu p18
    let p39 := fun hu => cl176 hu p16
    let p40 := of_not_ne (fun hu => cl2 p38 hu p39)
    let p41 := fun hu => cl178 p40 hu
    let p42 := of_not_ne (fun hu => cl616 hu p2 p32 p33 p37 p41 a1 a2)
    let p43 := fun hu => cl220 p42 hu
    let p44 := of_not_ne (fun hu => cl74 p29 p43 hu)
    let p45 := fun hu => cl341 p44 hu
    let p46 := of_not_ne (fun hu => cl162 p25 hu p45)
    let p47 := fun hu => cl406 hu p46
    let p48 := of_not_ne (fun hu => cl134 p24 p47 hu)
    let p49 := fun hu => cl218 hu p48
    let p50 := of_not_ne (fun hu => cl14 p3 hu p49)
    let p51 := of_not_ne (fun hu => cl586 p31 p47 hu)
    let p52 := fun hu => cl273 p51 hu
    let p53 := of_not_ne (fun hu => cl118 p52 hu p12)
    cl214 p50 p53
  have cl634 : col 33 ≠ 1 → col 21 ≠ 2 → col 28 = 0 → col 16 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl586 a3 a0 hu)
    let p1 := fun hu => cl273 p0 hu
    let p2 := fun hu => cl210 hu a2
    let p3 := fun hu => cl276 p0 hu
    let p4 := of_not_ne (fun hu => cl134 p3 a0 hu)
    let p5 := fun hu => cl218 hu p4
    let p6 := of_not_ne (fun hu => cl14 p2 hu p5)
    let p7 := fun hu => cl214 p6 hu
    let p8 := of_not_ne (fun hu => cl118 p1 p7 hu)
    let p9 := fun hu => cl398 p8 hu
    let p10 := fun hu => cl512 hu p1 p9
    let p11 := of_not_ne (fun hu => cl86 p10 hu a1)
    let p12 := fun hu => cl390 a2 hu
    let p13 := of_not_ne (fun hu => cl150 p12 hu p9)
    cl358 p11 p13
  have cl636 : col 36 = 0 → col 28 = 0 → col 16 = 1 → col 10 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl331 a2 hu
    let p1 := fun hu => cl543 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl342 hu p2
    let p4 := fun hu => cl393 a1 hu
    let p5 := fun hu => cl381 hu a0
    let p6 := fun hu => cl435 hu
    let p7 := of_not_ne (fun hu => cl110 p5 p6 hu)
    let p8 := fun hu => cl353 hu p7
    let p9 := of_not_ne (fun hu => cl634 hu p8 a1 a2)
    let p10 := fun hu => cl406 p9 hu
    let p11 := of_not_ne (fun hu => cl162 p4 p10 hu)
    let p12 := fun hu => cl341 hu p11
    let p13 := of_not_ne (fun hu => cl74 p3 hu p12)
    let p14 := fun hu => cl232 hu p13
    let p15 := fun hu => cl568 a1 hu
    let p16 := of_not_ne (fun hu => cl22 hu p14 p15)
    let p17 := fun hu => cl220 hu p13
    let p18 := fun hu => cl328 a2 hu
    let p19 := fun hu => cl414 a0 hu
    let p20 := fun hu => cl540 hu
    let p21 := of_not_ne (fun hu => cl154 p19 p20 hu)
    let p22 := fun hu => cl296 hu p21
    let p23 := fun hu => cl183 hu a0
    let p24 := fun hu => cl268 hu a2
    let p25 := fun hu => cl69 a2 hu
    let p26 := of_not_ne (fun hu => cl633 hu p24 p25)
    let p27 := fun hu => cl116 a1 hu
    let p28 := fun hu => cl523 p26 p15 p25 hu p12 p1 p27 p22
    let p29 := of_not_ne (fun hu => cl2 p23 hu p28)
    let p30 := fun hu => cl178 p29 hu
    let p31 := of_not_ne (fun hu => cl616 p17 a1 p18 hu p22 p30 p24 p25)
    cl234 p16 p31
  have cl637 : col 21 = 2 → col 31 ≠ 2 → col 32 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl88 hu a0
    let p1 := fun hu => cl356 a0 hu
    let p2 := fun hu => cl553 hu p0 p1
    let p3 := of_not_ne (fun hu => cl126 p2 hu a1)
    let p4 := of_not_ne (fun hu => cl130 a2 hu p1)
    cl403 p3 p4
  have cl638 : col 28 = 0 → col 8 = 0 → col 16 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl267 a1 hu
    let p1 := of_not_ne (fun hu => cl66 p0 hu a2)
    let p2 := fun hu => cl331 p1 hu
    let p3 := fun hu => cl543 hu
    let p4 := of_not_ne (fun hu => cl166 hu p2 p3)
    let p5 := fun hu => cl342 hu p4
    let p6 := fun hu => cl393 a0 hu
    let p7 := fun hu => cl174 hu a1
    let p8 := fun hu => cl261 a1 hu
    let p9 := fun hu => cl636 hu a0 p1 p8
    let p10 := fun hu => cl264 a1 hu
    let p11 := fun hu => cl577 hu p9
    let p12 := of_not_ne (fun hu => cl54 p10 p11 hu)
    let p13 := fun hu => cl305 p12 hu
    let p14 := of_not_ne (fun hu => cl146 p9 hu p13)
    let p15 := fun hu => cl184 hu p14
    let p16 := of_not_ne (fun hu => cl2 p7 p15 hu)
    let p17 := fun hu => cl182 p16 hu
    let p18 := fun hu => cl384 a0 hu
    let p19 := fun hu => cl637 hu p17 p18
    let p20 := of_not_ne (fun hu => cl634 hu p19 a0 p1)
    let p21 := fun hu => cl406 p20 hu
    let p22 := of_not_ne (fun hu => cl162 p6 p21 hu)
    let p23 := fun hu => cl341 hu p22
    let p24 := of_not_ne (fun hu => cl74 p5 hu p23)
    let p25 := fun hu => cl232 hu p24
    let p26 := fun hu => cl568 a0 hu
    let p27 := of_not_ne (fun hu => cl22 hu p25 p26)
    let p28 := fun hu => cl540 hu
    let p29 := fun hu => cl116 a0 hu
    let p30 := of_not_ne (fun hu => cl523 a1 p26 a2 p16 p23 p3 p29 hu)
    let p31 := fun hu => cl296 p30 hu
    let p32 := of_not_ne (fun hu => cl154 hu p28 p31)
    cl237 p27 p32
  have cl639 : col 11 = 2 → col 4 ≠ 1 → col 18 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl540 hu
    let p1 := fun hu => cl296 a0 hu
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl237 hu p2
    let p4 := fun hu => cl569 hu
    let p5 := of_not_ne (fun hu => cl22 p3 hu p4)
    let p6 := fun hu => cl235 p5 hu
    let p7 := fun hu => cl290 a0 hu
    let p8 := of_not_ne (fun hu => cl102 hu p6 p7)
    let p9 := fun hu => cl222 hu p8
    let p10 := fun hu => cl232 p5 hu
    let p11 := of_not_ne (fun hu => cl74 a2 p10 hu)
    let p12 := fun hu => cl221 hu p11
    cl18 p9 a1 p12
  have cl640 : col 0 = 2 → col 8 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl633 hu a1 a2)
    let p1 := fun hu => cl638 hu p0 a2
    let p2 := fun hu => cl179 a0 hu
    let p3 := fun hu => cl608 p2 hu
    let p4 := of_not_ne (fun hu => cl114 p1 hu p3)
    let p5 := fun hu => cl226 hu p4
    let p6 := fun hu => cl267 p0 hu
    let p7 := of_not_ne (fun hu => cl66 p6 hu a2)
    let p8 := fun hu => cl331 p7 hu
    let p9 := fun hu => cl543 hu
    let p10 := of_not_ne (fun hu => cl166 hu p8 p9)
    let p11 := fun hu => cl342 hu p10
    let p12 := fun hu => cl639 hu p5 p11
    let p13 := of_not_ne (fun hu => cl456 a0 p5 hu a1 p12 p3 a2)
    let p14 := fun hu => cl222 hu p13
    let p15 := fun hu => cl569 hu
    let p16 := of_not_ne (fun hu => cl523 p0 p15 a2 a0 hu p9 p3 p12)
    let p17 := fun hu => cl221 hu p16
    cl18 p14 p5 p17
  have cl641 : col 34 = 0 → col 26 ≠ 1 → col 4 ≠ 1 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl639 hu a2 a3
    let p1 := of_not_ne (fun hu => cl454 a0 a1 hu p0)
    let p2 := fun hu => cl234 hu p1
    let p3 := fun hu => cl569 hu
    let p4 := of_not_ne (fun hu => cl22 p2 hu p3)
    let p5 := fun hu => cl610 hu
    let p6 := fun hu => cl533 hu p5 p0 a0
    let p7 := of_not_ne (fun hu => cl18 p6 a2 hu)
    let p8 := fun hu => cl221 p7 hu
    let p9 := of_not_ne (fun hu => cl74 a3 hu p8)
    cl232 p4 p9
  have cl642 : col 7 ≠ 0 → col 8 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl633 hu a1 a2)
    let p1 := fun hu => cl638 hu p0 a2
    let p2 := fun hu => cl610 hu
    let p3 := of_not_ne (fun hu => cl114 p1 hu p2)
    let p4 := fun hu => cl373 hu p3
    let p5 := fun hu => cl226 hu p3
    let p6 := fun hu => cl267 p0 hu
    let p7 := of_not_ne (fun hu => cl66 p6 hu a2)
    let p8 := fun hu => cl331 p7 hu
    let p9 := fun hu => cl543 hu
    let p10 := of_not_ne (fun hu => cl166 hu p8 p9)
    let p11 := fun hu => cl342 hu p10
    let p12 := fun hu => cl641 hu p4 p5 p11
    let p13 := fun hu => cl174 hu p0
    let p14 := fun hu => cl640 hu a1 a2
    let p15 := of_not_ne (fun hu => cl2 p13 hu p14)
    let p16 := fun hu => cl178 p15 hu
    let p17 := fun hu => cl388 p3 hu
    let p18 := fun hu => cl457 hu a0 p16 p17 a1 p2 a2
    let p19 := of_not_ne (fun hu => cl138 p12 hu p18)
    let p20 := fun hu => cl367 hu p3
    let p21 := fun hu => cl328 p7 hu
    let p22 := fun hu => cl261 p0 hu
    let p23 := fun hu => cl256 hu p3
    let p24 := of_not_ne (fun hu => cl30 a0 p23 hu)
    let p25 := fun hu => cl254 p24 hu
    let p26 := fun hu => cl453 hu p20 p21 p22 p25
    let p27 := fun hu => cl639 hu p5 p11
    cl455 p19 p26 p27
  have cl643 : col 8 ≠ 1 → col 16 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl633 hu a0 a1)
    let p1 := fun hu => cl264 p0 hu
    let p2 := fun hu => cl435 hu
    let p3 := of_not_ne (fun hu => cl642 hu a0 a1)
    let p4 := fun hu => cl258 p3 hu
    let p5 := fun hu => cl174 hu p0
    let p6 := fun hu => cl640 hu a0 a1
    let p7 := of_not_ne (fun hu => cl2 p5 hu p6)
    let p8 := fun hu => cl181 p7 hu
    let p9 := of_not_ne (fun hu => cl126 p4 p8 hu)
    let p10 := fun hu => cl380 hu p9
    let p11 := of_not_ne (fun hu => cl110 hu p2 p10)
    let p12 := fun hu => cl381 p11 hu
    let p13 := fun hu => cl577 hu p12
    let p14 := of_not_ne (fun hu => cl54 p1 p13 hu)
    let p15 := fun hu => cl184 p7 hu
    let p16 := of_not_ne (fun hu => cl146 p12 p15 hu)
    cl305 p14 p16
  have cl644 : col 23 = 0 → col 28 = 1 → col 16 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl211 hu a1
    let p1 := fun hu => cl394 a1 hu
    let p2 := of_not_ne (fun hu => cl643 hu a2)
    let p3 := fun hu => cl268 p2 hu
    let p4 := of_not_ne (fun hu => cl66 hu p3 a2)
    let p5 := fun hu => cl330 p4 hu
    let p6 := fun hu => cl543 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl360 hu a0
    let p9 := fun hu => cl243 hu a0
    let p10 := fun hu => cl35 hu p2
    let p11 := of_not_ne (fun hu => cl625 a1 p7 hu p4 p8 p9 p10 a2)
    let p12 := fun hu => cl231 p11 hu
    let p13 := fun hu => cl343 hu p7
    let p14 := of_not_ne (fun hu => cl74 p12 p13 hu)
    let p15 := fun hu => cl341 p14 hu
    let p16 := of_not_ne (fun hu => cl162 hu p1 p15)
    let p17 := fun hu => cl405 hu p16
    let p18 := fun hu => cl409 hu p7
    let p19 := of_not_ne (fun hu => cl134 p17 p18 hu)
    let p20 := fun hu => cl218 hu p19
    let p21 := of_not_ne (fun hu => cl14 hu p0 p20)
    let p22 := fun hu => cl593 hu p4 p20
    let p23 := fun hu => cl96 a0 hu
    let p24 := fun hu => cl270 hu p4
    let p25 := fun hu => cl498 hu p23 p24 a2
    let p26 := of_not_ne (fun hu => cl118 hu p22 p25)
    cl213 p21 p26
  have cl645 : col 18 = 2 → col 11 ≠ 2 → col 28 = 1 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl211 hu a2
    let p1 := fun hu => cl394 a2 hu
    let p2 := fun hu => cl341 a0 hu
    let p3 := of_not_ne (fun hu => cl162 hu p1 p2)
    let p4 := fun hu => cl405 hu p3
    let p5 := of_not_ne (fun hu => cl643 hu a3)
    let p6 := fun hu => cl268 p5 hu
    let p7 := of_not_ne (fun hu => cl66 hu p6 a3)
    let p8 := fun hu => cl330 p7 hu
    let p9 := fun hu => cl344 a0 hu
    let p10 := of_not_ne (fun hu => cl166 p8 hu p9)
    let p11 := fun hu => cl409 hu p10
    let p12 := of_not_ne (fun hu => cl134 p4 p11 hu)
    let p13 := fun hu => cl218 hu p12
    let p14 := of_not_ne (fun hu => cl14 hu p0 p13)
    let p15 := fun hu => cl593 hu p7 p13
    let p16 := fun hu => cl644 hu a2 a3
    let p17 := fun hu => cl373 hu a2
    let p18 := fun hu => cl226 hu a2
    let p19 := fun hu => cl76 hu a0
    let p20 := fun hu => cl641 hu p17 p18 p19
    let p21 := of_not_ne (fun hu => cl511 p16 p20 hu a1)
    let p22 := fun hu => cl361 hu p21
    let p23 := fun hu => cl270 hu p7
    let p24 := fun hu => cl465 hu p22 p23 a3
    let p25 := of_not_ne (fun hu => cl118 hu p15 p24)
    cl213 p14 p25
  have cl646 : col 18 ≠ 2 → col 28 = 1 → col 16 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl643 hu a2)
    let p1 := fun hu => cl262 p0 hu
    let p2 := fun hu => cl644 hu a1 a2
    let p3 := fun hu => cl268 p0 hu
    let p4 := of_not_ne (fun hu => cl66 hu p3 a2)
    let p5 := fun hu => cl330 p4 hu
    let p6 := fun hu => cl543 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl343 hu p7
    let p9 := of_not_ne (fun hu => cl74 hu p8 a0)
    let p10 := fun hu => cl231 hu p9
    let p11 := fun hu => cl327 p4 hu
    let p12 := fun hu => cl35 hu p0
    let p13 := of_not_ne (fun hu => cl625 a1 p7 p10 p4 p11 hu p12 a2)
    let p14 := fun hu => cl28 p13 hu
    let p15 := fun hu => cl394 a1 hu
    let p16 := of_not_ne (fun hu => cl536 p7 hu p15 a0)
    let p17 := fun hu => cl216 hu p16
    let p18 := fun hu => cl211 hu a1
    let p19 := of_not_ne (fun hu => cl14 p17 p18 hu)
    let p20 := fun hu => cl215 p19 hu
    cl444 p1 p2 p14 p12 p20 a2
  have cl647 : col 28 = 1 → col 16 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl646 hu a0 a1)
    let p1 := fun hu => cl226 hu a0
    let p2 := fun hu => cl76 hu p0
    let p3 := fun hu => cl639 hu p1 p2
    cl645 p0 p3 a0 a1
  have cl648 : col 23 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl643 hu a1)
    let p1 := fun hu => cl262 p0 hu
    let p2 := fun hu => cl647 hu a1
    let p3 := fun hu => cl610 hu
    let p4 := of_not_ne (fun hu => cl114 hu p2 p3)
    let p5 := fun hu => cl175 hu p0
    let p6 := fun hu => cl268 p0 hu
    let p7 := of_not_ne (fun hu => cl66 hu p6 a1)
    let p8 := fun hu => cl270 hu p7
    let p9 := fun hu => cl471 p4 p5 hu p1 p8 a1
    let p10 := fun hu => cl366 hu p4
    let p11 := fun hu => cl466 hu p9 p1 p10
    let p12 := fun hu => cl35 hu p0
    let p13 := of_not_ne (fun hu => cl444 p1 a0 p11 p12 hu a1)
    let p14 := fun hu => cl390 p4 hu
    let p15 := fun hu => cl384 p4 hu
    let p16 := fun hu => cl255 hu p4
    let p17 := of_not_ne (fun hu => cl467 p9 a0 p1 hu p15 p10 p16 p12 p5 a1)
    let p18 := fun hu => cl358 p17 hu
    let p19 := of_not_ne (fun hu => cl150 p14 p18 hu)
    cl398 p13 p19
  have cl649 : col 16 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl647 hu a0
    let p1 := fun hu => cl610 hu
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl225 hu p2
    let p4 := of_not_ne (fun hu => cl643 hu a0)
    let p5 := fun hu => cl35 hu p4
    let p6 := fun hu => cl262 p4 hu
    let p7 := fun hu => cl569 hu
    let p8 := fun hu => cl37 p4 hu
    let p9 := fun hu => cl543 hu
    let p10 := of_not_ne (fun hu => cl648 hu a0)
    let p11 := fun hu => cl96 p10 hu
    let p12 := fun hu => cl268 p4 hu
    let p13 := of_not_ne (fun hu => cl66 hu p12 a0)
    let p14 := fun hu => cl270 hu p13
    let p15 := fun hu => cl498 hu p11 p14 a0
    let p16 := fun hu => cl387 p2 hu
    let p17 := fun hu => cl243 hu p10
    let p18 := fun hu => cl175 hu p4
    let p19 := fun hu => cl471 p2 p18 hu p6 p14 a0
    let p20 := fun hu => cl366 hu p2
    let p21 := fun hu => cl466 hu p19 p6 p20
    let p22 := of_not_ne (fun hu => cl26 p17 hu p21)
    let p23 := fun hu => cl250 p22 hu
    let p24 := of_not_ne (fun hu => cl142 p16 p23 hu)
    let p25 := fun hu => cl363 p10 hu
    let p26 := fun hu => cl484 hu p25 p11
    let p27 := of_not_ne (fun hu => cl522 p5 p6 p7 a0 p8 p3 hu p9 p15 p24 p26)
    let p28 := fun hu => cl221 hu p27
    let p29 := of_not_ne (fun hu => cl18 p3 hu p28)
    let p30 := fun hu => cl413 hu p24
    let p31 := of_not_ne (fun hu => cl138 p25 hu p30)
    let p32 := of_not_ne (fun hu => cl437 p31 p3 hu p26 p1)
    cl223 p29 p32
  have cl650 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl68 a0 hu
    cl649 p0
  have cl652 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl37 hu a0
    let p1 := fun hu => cl269 a0 hu
    cl643 p0 p1
  have cl653 : col 9 = 2 → False := fun a0 =>
    let p0 := fun hu => cl272 a0 hu
    cl649 p0
  have cl654 : col 22 = 2 → False := fun a0 =>
    let p0 := fun hu => cl329 hu a0
    cl649 p0
  have cl655 : col 4 ≠ 0 → col 4 ≠ 2 → col 34 = 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl18 a0 hu a1)
    let p1 := fun hu => cl223 p0 hu
    let p2 := of_not_ne (fun hu => cl437 a2 a0 p1 a3 hu)
    cl610 p2
  have cl656 : col 18 = 2 → col 34 = 1 → col 3 ≠ 0 → col 33 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl221 hu a0
    let p1 := of_not_ne (fun hu => cl655 hu p0 a1 a4)
    let p2 := fun hu => cl225 p1 hu
    let p3 := fun hu => cl610 hu
    let p4 := of_not_ne (fun hu => cl114 p2 hu p3)
    let p5 := fun hu => cl394 p4 hu
    let p6 := fun hu => cl341 a0 hu
    let p7 := of_not_ne (fun hu => cl162 hu p5 p6)
    let p8 := fun hu => cl405 hu p7
    let p9 := fun hu => cl211 hu p4
    let p10 := of_not_ne (fun hu => cl14 a2 p9 hu)
    let p11 := fun hu => cl218 p10 hu
    cl134 p8 a3 p11
  have cl657 : col 35 = 2 → col 23 = 0 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl363 a1 hu
    let p1 := fun hu => cl413 hu a0
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := of_not_ne (fun hu => cl649 hu)
    let p4 := fun hu => cl300 hu a1
    let p5 := fun hu => cl430 hu
    let p6 := of_not_ne (fun hu => cl50 p4 p5 hu)
    let p7 := fun hu => cl191 hu p6
    let p8 := fun hu => cl360 hu a1
    let p9 := of_not_ne (fun hu => cl601 p3 p7 p8 hu)
    let p10 := fun hu => cl274 p9 hu
    let p11 := of_not_ne (fun hu => cl118 hu p10 a2)
    let p12 := fun hu => cl213 hu p11
    let p13 := fun hu => cl277 p9 hu
    let p14 := fun hu => cl96 a1 hu
    let p15 := fun hu => cl484 hu p0 p14
    let p16 := fun hu => cl656 hu p2 p12 p13 p15
    let p17 := fun hu => cl569 hu
    let p18 := fun hu => cl543 hu
    let p19 := of_not_ne (fun hu => cl530 p16 hu p17 p3 a2 p18 a0 p15)
    let p20 := fun hu => cl219 p19 hu
    let p21 := of_not_ne (fun hu => cl74 p20 hu p16)
    let p22 := fun hu => cl343 p21 hu
    let p23 := of_not_ne (fun hu => cl166 hu p22 p18)
    let p24 := fun hu => cl408 hu p23
    let p25 := fun hu => cl225 p19 hu
    let p26 := fun hu => cl389 hu a0
    let p27 := of_not_ne (fun hu => cl114 p25 hu p26)
    let p28 := fun hu => cl211 hu p27
    let p29 := of_not_ne (fun hu => cl14 p12 p28 hu)
    let p30 := fun hu => cl218 p29 hu
    cl134 p24 p13 p30
  have cl658 : col 23 = 0 → col 6 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl243 hu a0
    let p1 := of_not_ne (fun hu => cl26 p0 hu a1)
    let p2 := fun hu => cl250 p1 hu
    let p3 := fun hu => cl657 hu a0 a2
    let p4 := of_not_ne (fun hu => cl142 hu p2 p3)
    let p5 := fun hu => cl387 hu p4
    let p6 := fun hu => cl610 hu
    let p7 := of_not_ne (fun hu => cl114 p5 hu p6)
    let p8 := of_not_ne (fun hu => cl649 hu)
    let p9 := fun hu => cl300 hu a0
    let p10 := fun hu => cl430 hu
    let p11 := of_not_ne (fun hu => cl50 p9 p10 hu)
    let p12 := fun hu => cl191 hu p11
    let p13 := fun hu => cl360 hu a0
    let p14 := of_not_ne (fun hu => cl601 p8 p12 p13 hu)
    let p15 := fun hu => cl277 p14 hu
    let p16 := fun hu => cl274 p14 hu
    let p17 := of_not_ne (fun hu => cl118 hu p16 a2)
    let p18 := fun hu => cl213 hu p17
    let p19 := fun hu => cl211 hu p7
    let p20 := of_not_ne (fun hu => cl14 p18 p19 hu)
    let p21 := fun hu => cl218 p20 hu
    let p22 := of_not_ne (fun hu => cl134 hu p15 p21)
    let p23 := fun hu => cl408 p22 hu
    let p24 := fun hu => cl543 hu
    let p25 := of_not_ne (fun hu => cl166 p23 hu p24)
    let p26 := fun hu => cl343 hu p25
    let p27 := fun hu => cl405 p22 hu
    let p28 := fun hu => cl394 p7 hu
    let p29 := of_not_ne (fun hu => cl162 p27 p28 hu)
    let p30 := fun hu => cl341 hu p29
    let p31 := of_not_ne (fun hu => cl74 hu p26 p30)
    let p32 := fun hu => cl219 hu p31
    let p33 := fun hu => cl231 hu p31
    let p34 := fun hu => cl569 hu
    let p35 := of_not_ne (fun hu => cl22 p33 hu p34)
    let p36 := fun hu => cl235 p35 hu
    let p37 := fun hu => cl363 a0 hu
    let p38 := fun hu => cl96 a0 hu
    let p39 := fun hu => cl484 hu p37 p38
    let p40 := fun hu => cl437 hu p32 p36 p39 p6
    cl447 p7 p3 p40 p32 p36
  have cl659 : col 28 = 1 → col 18 ≠ 2 → col 11 ≠ 2 → col 33 ≠ 0 → col 23 ≠ 0 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl455 hu a4 a2
    let p1 := fun hu => cl373 hu a0
    let p2 := fun hu => cl226 hu a0
    let p3 := fun hu => cl394 a0 hu
    let p4 := fun hu => cl536 hu a3 p3 a1
    let p5 := fun hu => cl543 hu
    let p6 := of_not_ne (fun hu => cl166 hu p4 p5)
    let p7 := fun hu => cl342 hu p6
    let p8 := fun hu => cl641 hu p1 p2 p7
    let p9 := of_not_ne (fun hu => cl138 p8 p0 hu)
    let p10 := fun hu => cl413 p9 hu
    let p11 := fun hu => cl554 hu p0 p10 a4
    let p12 := of_not_ne (fun hu => cl26 hu p11 a5)
    let p13 := fun hu => cl388 a0 hu
    let p14 := of_not_ne (fun hu => cl142 hu p13 p10)
    cl249 p12 p14
  have cl660 : col 18 ≠ 2 → col 11 ≠ 2 → col 6 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl658 hu a2 a3
    let p1 := fun hu => cl654 hu
    let p2 := fun hu => cl531 hu p0 p1
    let p3 := fun hu => cl552 hu a3 p2
    let p4 := fun hu => cl653 hu
    let p5 := of_not_ne (fun hu => cl38 hu p3 p4)
    let p6 := fun hu => cl276 p5 hu
    let p7 := fun hu => cl659 hu a0 a1 p6 p0 a2
    let p8 := fun hu => cl610 hu
    let p9 := of_not_ne (fun hu => cl114 hu p7 p8)
    let p10 := fun hu => cl210 hu p9
    let p11 := fun hu => cl273 p5 hu
    let p12 := of_not_ne (fun hu => cl118 p11 hu a3)
    let p13 := fun hu => cl214 hu p12
    let p14 := of_not_ne (fun hu => cl14 p10 p13 hu)
    let p15 := fun hu => cl218 p14 hu
    let p16 := of_not_ne (fun hu => cl134 p6 hu p15)
    let p17 := fun hu => cl409 p16 hu
    let p18 := fun hu => cl543 hu
    let p19 := of_not_ne (fun hu => cl166 hu p17 p18)
    let p20 := fun hu => cl342 hu p19
    let p21 := of_not_ne (fun hu => cl74 p20 hu a0)
    let p22 := fun hu => cl232 hu p21
    let p23 := fun hu => cl569 hu
    let p24 := of_not_ne (fun hu => cl22 hu p22 p23)
    let p25 := fun hu => cl387 p9 hu
    let p26 := fun hu => cl225 hu p9
    let p27 := of_not_ne (fun hu => cl649 hu)
    let p28 := fun hu => cl530 a0 p26 p23 p27 a3 p18 hu a1
    let p29 := of_not_ne (fun hu => cl142 p25 hu p28)
    let p30 := fun hu => cl220 hu p21
    let p31 := of_not_ne (fun hu => cl451 p29 p30 hu a1 p8)
    cl234 p24 p31
  have cl661 : col 28 = 0 → col 40 ≠ 2 → col 3 ≠ 1 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl393 a0 hu
    let p1 := of_not_ne (fun hu => cl162 p0 hu a1)
    let p2 := fun hu => cl406 hu p1
    let p3 := fun hu => cl210 hu a0
    let p4 := of_not_ne (fun hu => cl14 p3 a2 hu)
    let p5 := fun hu => cl218 p4 hu
    cl134 a3 p2 p5
  have cl662 : col 11 ≠ 2 → col 6 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl658 hu a1 a2
    let p1 := fun hu => cl455 hu p0 a0
    let p2 := of_not_ne (fun hu => cl660 hu a0 a1 a2)
    let p3 := fun hu => cl341 p2 hu
    let p4 := fun hu => cl654 hu
    let p5 := fun hu => cl531 hu p0 p4
    let p6 := fun hu => cl552 hu a2 p5
    let p7 := fun hu => cl653 hu
    let p8 := of_not_ne (fun hu => cl38 hu p6 p7)
    let p9 := fun hu => cl273 p8 hu
    let p10 := of_not_ne (fun hu => cl118 p9 hu a2)
    let p11 := fun hu => cl214 hu p10
    let p12 := fun hu => cl276 p8 hu
    let p13 := fun hu => cl661 hu p3 p11 p12
    let p14 := fun hu => cl610 hu
    let p15 := of_not_ne (fun hu => cl114 p13 hu p14)
    let p16 := fun hu => cl373 hu p15
    let p17 := fun hu => cl226 hu p15
    let p18 := fun hu => cl76 hu p2
    let p19 := fun hu => cl641 hu p16 p17 p18
    let p20 := of_not_ne (fun hu => cl138 p19 p1 hu)
    let p21 := fun hu => cl413 p20 hu
    let p22 := fun hu => cl554 hu p1 p21 p0
    let p23 := of_not_ne (fun hu => cl26 hu p22 a1)
    let p24 := fun hu => cl388 p15 hu
    let p25 := of_not_ne (fun hu => cl142 hu p24 p21)
    cl249 p23 p25
  have cl663 : col 18 = 2 → col 11 = 2 → col 3 ≠ 1 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl76 hu a0
    let p1 := of_not_ne (fun hu => cl639 a1 hu p0)
    let p2 := fun hu => cl341 a0 hu
    let p3 := fun hu => cl661 hu p2 a2 a3
    let p4 := fun hu => cl610 hu
    let p5 := of_not_ne (fun hu => cl114 p3 hu p4)
    cl226 p1 p5
  have cl664 : col 6 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl540 hu
    let p1 := of_not_ne (fun hu => cl662 hu a0 a1)
    let p2 := fun hu => cl296 p1 hu
    let p3 := of_not_ne (fun hu => cl154 hu p0 p2)
    let p4 := fun hu => cl237 hu p3
    let p5 := fun hu => cl569 hu
    let p6 := of_not_ne (fun hu => cl22 p4 hu p5)
    let p7 := fun hu => cl232 p6 hu
    let p8 := fun hu => cl658 hu a0 a1
    let p9 := fun hu => cl654 hu
    let p10 := fun hu => cl531 hu p8 p9
    let p11 := fun hu => cl552 hu a1 p10
    let p12 := fun hu => cl653 hu
    let p13 := of_not_ne (fun hu => cl38 hu p11 p12)
    let p14 := fun hu => cl273 p13 hu
    let p15 := of_not_ne (fun hu => cl118 p14 hu a1)
    let p16 := fun hu => cl214 hu p15
    let p17 := fun hu => cl276 p13 hu
    let p18 := fun hu => cl663 hu p1 p16 p17
    let p19 := of_not_ne (fun hu => cl74 hu p7 p18)
    let p20 := fun hu => cl342 p19 hu
    let p21 := fun hu => cl543 hu
    let p22 := of_not_ne (fun hu => cl166 p20 hu p21)
    let p23 := of_not_ne (fun hu => cl536 p22 p17 hu p18)
    let p24 := fun hu => cl165 p23 hu
    let p25 := fun hu => cl661 hu p24 p16 p17
    let p26 := fun hu => cl394 hu p23
    let p27 := fun hu => cl610 hu
    cl114 p25 p26 p27
  have cl665 : col 28 = 1 → col 18 ≠ 2 → col 11 ≠ 2 → col 3 ≠ 0 → col 33 ≠ 1 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl211 hu a0
    let p1 := of_not_ne (fun hu => cl14 a3 p0 hu)
    let p2 := fun hu => cl218 p1 hu
    let p3 := of_not_ne (fun hu => cl134 hu a4 p2)
    let p4 := fun hu => cl408 p3 hu
    let p5 := fun hu => cl543 hu
    let p6 := of_not_ne (fun hu => cl166 p4 hu p5)
    let p7 := fun hu => cl343 hu p6
    let p8 := of_not_ne (fun hu => cl74 hu p7 a1)
    let p9 := fun hu => cl219 hu p8
    let p10 := fun hu => cl231 hu p8
    let p11 := fun hu => cl551 a0 hu
    let p12 := of_not_ne (fun hu => cl22 p10 hu p11)
    let p13 := fun hu => cl235 p12 hu
    let p14 := fun hu => cl117 a0 hu
    let p15 := fun hu => cl437 hu p9 p13 a2 p14
    cl447 a0 a5 p15 p9 p13
  have cl666 : col 28 = 0 → col 21 ≠ 2 → col 10 ≠ 1 → col 0 ≠ 1 → col 6 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl448 hu a0 a3 a1
    let p1 := fun hu => cl366 hu a0
    cl466 a4 p0 a2 p1
  have cl667 : col 8 = 1 → col 29 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl664 hu a1)
    let p1 := fun hu => cl262 a0 hu
    let p2 := fun hu => cl242 p0 hu
    let p3 := of_not_ne (fun hu => cl42 hu p1 p2)
    let p4 := fun hu => cl282 p3 hu
    let p5 := fun hu => cl650 hu
    let p6 := fun hu => cl265 a0 hu
    let p7 := of_not_ne (fun hu => cl600 p0 p4 hu p5 p1 p6)
    let p8 := fun hu => cl277 p7 hu
    let p9 := fun hu => cl274 p7 hu
    let p10 := of_not_ne (fun hu => cl118 hu p9 a1)
    let p11 := fun hu => cl213 hu p10
    let p12 := fun hu => cl396 p10 hu
    let p13 := fun hu => cl487 hu p12 a1
    let p14 := fun hu => cl175 hu a0
    let p15 := fun hu => cl666 hu p13 p1 p14 p0
    let p16 := fun hu => cl610 hu
    let p17 := of_not_ne (fun hu => cl114 p15 hu p16)
    let p18 := fun hu => cl211 hu p17
    let p19 := of_not_ne (fun hu => cl14 p11 p18 hu)
    let p20 := fun hu => cl218 p19 hu
    let p21 := of_not_ne (fun hu => cl134 hu p8 p20)
    let p22 := fun hu => cl394 p17 hu
    let p23 := fun hu => cl654 hu
    let p24 := of_not_ne (fun hu => cl90 p4 hu p23)
    let p25 := fun hu => cl361 p24 hu
    let p26 := fun hu => cl245 p0 hu
    let p27 := of_not_ne (fun hu => cl94 hu p25 p26)
    let p28 := fun hu => cl363 p27 hu
    let p29 := fun hu => cl484 hu p28 p26
    let p30 := fun hu => cl251 p0 hu
    let p31 := of_not_ne (fun hu => cl665 p17 hu p29 p11 p8 p30)
    let p32 := fun hu => cl341 p31 hu
    let p33 := of_not_ne (fun hu => cl162 hu p22 p32)
    cl405 p21 p33
  have cl668 : col 28 = 1 → col 29 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl667 hu a1
    let p1 := fun hu => cl652 hu
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl264 p2 hu
    let p4 := fun hu => cl435 hu
    let p5 := fun hu => cl256 hu a0
    let p6 := fun hu => cl367 hu a0
    let p7 := of_not_ne (fun hu => cl664 hu a1)
    let p8 := fun hu => cl248 p7 hu
    let p9 := of_not_ne (fun hu => cl98 hu p6 p8)
    let p10 := fun hu => cl348 hu p9
    let p11 := fun hu => cl261 p2 hu
    let p12 := fun hu => cl242 p7 hu
    let p13 := of_not_ne (fun hu => cl42 p11 hu p12)
    let p14 := fun hu => cl280 p13 hu
    let p15 := of_not_ne (fun hu => cl82 p10 p14 hu)
    let p16 := fun hu => cl254 hu p15
    let p17 := of_not_ne (fun hu => cl30 hu p5 p16)
    let p18 := fun hu => cl258 p17 hu
    let p19 := fun hu => cl174 hu p2
    let p20 := fun hu => cl179 hu p15
    let p21 := of_not_ne (fun hu => cl2 p19 hu p20)
    let p22 := fun hu => cl181 p21 hu
    let p23 := of_not_ne (fun hu => cl126 p18 p22 hu)
    let p24 := fun hu => cl380 hu p23
    let p25 := of_not_ne (fun hu => cl110 hu p4 p24)
    let p26 := fun hu => cl381 p25 hu
    let p27 := fun hu => cl577 hu p26
    let p28 := of_not_ne (fun hu => cl54 p3 p27 hu)
    let p29 := fun hu => cl184 p21 hu
    let p30 := of_not_ne (fun hu => cl146 p26 p29 hu)
    cl305 p28 p30
  have cl669 : col 29 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl668 hu a0
    let p1 := fun hu => cl610 hu
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl387 p2 hu
    let p4 := of_not_ne (fun hu => cl664 hu a0)
    let p5 := fun hu => cl251 p4 hu
    let p6 := of_not_ne (fun hu => cl142 p3 hu p5)
    let p7 := fun hu => cl667 hu a0
    let p8 := fun hu => cl652 hu
    let p9 := of_not_ne (fun hu => cl34 hu p7 p8)
    let p10 := fun hu => cl261 p9 hu
    let p11 := fun hu => cl242 p4 hu
    let p12 := of_not_ne (fun hu => cl42 p10 hu p11)
    let p13 := fun hu => cl283 p12 hu
    let p14 := fun hu => cl654 hu
    let p15 := of_not_ne (fun hu => cl90 hu p13 p14)
    let p16 := fun hu => cl195 hu p15
    let p17 := fun hu => cl552 hu a0 p16
    let p18 := fun hu => cl653 hu
    let p19 := of_not_ne (fun hu => cl38 hu p17 p18)
    let p20 := fun hu => cl276 p19 hu
    let p21 := fun hu => cl273 p19 hu
    let p22 := of_not_ne (fun hu => cl118 p21 hu a0)
    let p23 := fun hu => cl214 hu p22
    let p24 := of_not_ne (fun hu => cl661 p2 hu p23 p20)
    let p25 := fun hu => cl165 hu p24
    let p26 := fun hu => cl341 hu p24
    let p27 := fun hu => cl536 hu p20 p25 p26
    let p28 := fun hu => cl543 hu
    let p29 := of_not_ne (fun hu => cl166 hu p27 p28)
    let p30 := fun hu => cl342 hu p29
    let p31 := of_not_ne (fun hu => cl74 p30 hu p26)
    let p32 := fun hu => cl220 hu p31
    let p33 := fun hu => cl232 hu p31
    let p34 := fun hu => cl569 hu
    let p35 := of_not_ne (fun hu => cl22 hu p33 p34)
    let p36 := fun hu => cl234 p35 hu
    let p37 := fun hu => cl639 hu p32 p30
    cl451 p6 p32 p36 p37 p1
  have cl672 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl215 a0 hu
    cl669 p0
  have cl673 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl317 a0 hu
    cl669 p0
  have cl674 : col 37 = 2 → False := fun a0 =>
    let p0 := fun hu => cl398 hu a0
    cl669 p0
  have cl675 : col 14 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl673 hu
    cl58 a0 p0 p1
  have cl676 : col 21 = 0 → False := fun a0 =>
    let p0 := fun hu => cl312 hu a0
    cl675 p0
  have cl677 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl192 a0 hu
    cl675 p0
  have cl678 : col 0 = 1 → col 36 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl175 a0 hu
    let p1 := fun hu => cl652 hu
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl264 p2 hu
    let p4 := fun hu => cl577 hu a1
    let p5 := fun hu => cl184 a0 hu
    let p6 := of_not_ne (fun hu => cl146 a1 p5 hu)
    let p7 := fun hu => cl305 hu p6
    cl54 p3 p4 p7
  have cl679 : col 22 ≠ 0 → col 10 ≠ 1 → col 13 ≠ 1 → col 6 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl677 hu
    let p1 := fun hu => cl573 a3 a1 hu
    let p2 := of_not_ne (fun hu => cl6 p0 hu p1)
    let p3 := fun hu => cl654 hu
    let p4 := of_not_ne (fun hu => cl90 a0 hu p3)
    cl196 p2 p4
  have cl680 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl676 hu
    let p2 := fun hu => cl390 a0 hu
    let p3 := fun hu => cl674 hu
    let p4 := of_not_ne (fun hu => cl150 p2 hu p3)
    let p5 := fun hu => cl358 hu p4
    let p6 := of_not_ne (fun hu => cl86 p1 p5 hu)
    let p7 := fun hu => cl353 p6 hu
    let p8 := of_not_ne (fun hu => cl110 hu p0 p7)
    let p9 := fun hu => cl381 p8 hu
    let p10 := fun hu => cl678 hu p9
    let p11 := fun hu => cl384 a0 hu
    let p12 := of_not_ne (fun hu => cl637 p6 hu p11)
    let p13 := fun hu => cl182 hu p12
    let p14 := of_not_ne (fun hu => cl2 hu p10 p13)
    let p15 := fun hu => cl174 p14 hu
    let p16 := fun hu => cl652 hu
    let p17 := of_not_ne (fun hu => cl34 p15 hu p16)
    let p18 := fun hu => cl262 p17 hu
    let p19 := fun hu => cl177 p14 hu
    let p20 := fun hu => cl255 hu a0
    let p21 := fun hu => cl260 hu p12
    let p22 := of_not_ne (fun hu => cl30 p20 hu p21)
    let p23 := fun hu => cl253 p22 hu
    let p24 := of_not_ne (fun hu => cl82 p19 p23 hu)
    let p25 := fun hu => cl281 hu p24
    let p26 := of_not_ne (fun hu => cl42 hu p18 p25)
    let p27 := fun hu => cl240 hu p26
    let p28 := fun hu => cl366 hu a0
    let p29 := fun hu => cl350 p24 hu
    let p30 := of_not_ne (fun hu => cl98 p28 hu p29)
    let p31 := fun hu => cl247 hu p30
    let p32 := fun hu => cl282 p26 hu
    let p33 := fun hu => cl577 hu p9
    let p34 := fun hu => cl679 p32 p18 p33 hu
    cl26 p27 p31 p34
  have cl681 : col 28 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl680 hu
    let p1 := fun hu => cl610 hu
    cl114 p0 a0 p1
  have cl682 : col 3 = 1 → False := fun a0 =>
    let p0 := fun hu => cl211 a0 hu
    cl681 p0
  have cl683 : col 4 = 1 → False := fun a0 =>
    let p0 := fun hu => cl226 a0 hu
    cl681 p0
  have cl684 : col 7 = 1 → False := fun a0 =>
    let p0 := fun hu => cl256 a0 hu
    cl681 p0
  have cl685 : col 24 = 1 → False := fun a0 =>
    let p0 := fun hu => cl367 a0 hu
    cl681 p0
  have cl686 : col 26 = 1 → False := fun a0 =>
    let p0 := fun hu => cl373 a0 hu
    cl681 p0
  have cl688 : col 35 = 1 → False := fun a0 =>
    let p0 := fun hu => cl388 hu a0
    cl681 p0
  have cl690 : col 40 = 1 → False := fun a0 =>
    let p0 := fun hu => cl394 hu a0
    cl681 p0
  have cl691 : col 3 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl682 hu
    let p1 := fun hu => cl672 hu
    cl14 a0 p0 p1
  have cl693 : col 33 = 0 → False := fun a0 =>
    let p0 := fun hu => cl216 hu a0
    cl691 p0
  have cl694 : col 10 ≠ 1 → col 6 = 2 → col 13 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl242 a1 hu
    let p1 := of_not_ne (fun hu => cl42 hu a0 p0)
    let p2 := of_not_ne (fun hu => cl679 hu a0 a2 a1)
    cl282 p1 p2
  have cl695 : col 6 = 2 → col 13 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl694 hu a0 a1)
    let p1 := fun hu => cl262 hu p0
    let p2 := fun hu => cl652 hu
    let p3 := of_not_ne (fun hu => cl34 hu p1 p2)
    let p4 := fun hu => cl174 hu p3
    let p5 := fun hu => cl685 hu
    let p6 := fun hu => cl248 a0 hu
    let p7 := of_not_ne (fun hu => cl98 hu p5 p6)
    let p8 := fun hu => cl348 hu p7
    let p9 := fun hu => cl280 p0 hu
    let p10 := of_not_ne (fun hu => cl82 p8 p9 hu)
    let p11 := fun hu => cl179 hu p10
    let p12 := of_not_ne (fun hu => cl2 p4 hu p11)
    let p13 := of_not_ne (fun hu => cl678 p12 hu)
    let p14 := fun hu => cl381 hu p13
    let p15 := fun hu => cl435 hu
    let p16 := fun hu => cl684 hu
    let p17 := fun hu => cl254 hu p10
    let p18 := of_not_ne (fun hu => cl30 hu p16 p17)
    let p19 := fun hu => cl258 p18 hu
    let p20 := fun hu => cl181 p12 hu
    let p21 := of_not_ne (fun hu => cl126 p19 p20 hu)
    let p22 := fun hu => cl380 hu p21
    cl110 p14 p15 p22
  have cl696 : col 11 ≠ 2 → col 6 = 0 → col 6 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl243 a1 hu
    let p1 := fun hu => cl455 hu p0 a0
    let p2 := fun hu => cl249 a1 hu
    let p3 := fun hu => cl688 hu
    let p4 := of_not_ne (fun hu => cl142 p2 p3 hu)
    let p5 := fun hu => cl413 hu p4
    let p6 := of_not_ne (fun hu => cl138 hu p1 p5)
    let p7 := fun hu => cl686 hu
    let p8 := fun hu => cl683 hu
    let p9 := of_not_ne (fun hu => cl681 hu)
    let p10 := fun hu => cl693 hu
    let p11 := of_not_ne (fun hu => cl659 p9 hu a0 p10 p0 a2)
    let p12 := fun hu => cl76 hu p11
    cl641 p6 p7 p8 p12
  have cl697 : col 11 = 2 → False := fun a0 =>
    let p0 := fun hu => cl683 hu
    let p1 := of_not_ne (fun hu => cl639 a0 p0 hu)
    let p2 := fun hu => cl342 p1 hu
    let p3 := fun hu => cl693 hu
    let p4 := fun hu => cl690 hu
    let p5 := fun hu => cl682 hu
    let p6 := fun hu => cl663 hu a0 p5 p3
    let p7 := fun hu => cl536 hu p3 p4 p6
    let p8 := fun hu => cl543 hu
    cl166 p2 p7 p8
  have cl698 : col 23 = 0 → False := fun a0 =>
    let p0 := fun hu => cl677 hu
    let p1 := fun hu => cl360 hu a0
    let p2 := fun hu => cl654 hu
    let p3 := of_not_ne (fun hu => cl90 p1 hu p2)
    let p4 := fun hu => cl196 hu p3
    let p5 := fun hu => cl300 hu a0
    let p6 := fun hu => cl430 hu
    let p7 := of_not_ne (fun hu => cl50 p5 p6 hu)
    let p8 := fun hu => cl191 hu p7
    cl6 p0 p4 p8
  have cl700 : col 6 ≠ 0 → col 6 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl698 hu
    let p1 := of_not_ne (fun hu => cl26 a0 hu a1)
    let p2 := fun hu => cl244 p1 hu
    let p3 := fun hu => cl697 hu
    let p4 := of_not_ne (fun hu => cl511 p0 hu p2 p3)
    let p5 := fun hu => cl686 hu
    let p6 := fun hu => cl683 hu
    let p7 := of_not_ne (fun hu => cl641 p4 p5 p6 hu)
    let p8 := of_not_ne (fun hu => cl681 hu)
    let p9 := fun hu => cl693 hu
    let p10 := of_not_ne (fun hu => cl659 p8 hu p3 p9 p0 a1)
    cl76 p7 p10
  have cl701 : col 6 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl697 hu
    let p1 := of_not_ne (fun hu => cl700 hu a0)
    cl696 p0 p1 a0
  have cl704 : col 10 = 2 → False := fun a0 =>
    let p0 := fun hu => cl242 hu a0
    cl701 p0
  have cl706 : col 24 = 2 → False := fun a0 =>
    let p0 := fun hu => cl248 hu a0
    cl701 p0
  have cl710 : col 24 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl685 hu
    let p1 := fun hu => cl706 hu
    cl98 a0 p0 p1
  have cl715 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl265 a0 hu
    let p1 := fun hu => cl695 hu p0
    cl701 p1
  have cl720 : col 20 = 0 → False := fun a0 =>
    let p0 := fun hu => cl348 a0 hu
    cl710 p0
  have cl723 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl715 hu
    let p1 := fun hu => cl652 hu
    cl34 a0 p0 p1
  have cl726 : col 0 = 0 → False := fun a0 =>
    let p0 := fun hu => cl183 a0 hu
    let p1 := fun hu => cl577 hu p0
    let p2 := fun hu => cl695 hu p1
    cl701 p2
  have cl727 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl381 a0 hu
    let p1 := fun hu => cl577 hu p0
    let p2 := fun hu => cl695 hu p1
    cl701 p2
  have cl733 : col 10 = 0 → False := fun a0 =>
    let p0 := fun hu => cl261 hu a0
    cl723 p0
  have cl734 : col 27 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl727 hu
    let p1 := fun hu => cl435 hu
    cl110 p0 p1 a0
  have cl737 : col 10 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl733 hu
    let p1 := fun hu => cl704 hu
    cl42 p0 a0 p1
  have cl739 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl380 hu a0
    cl734 p0
  have cl741 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl280 hu a0
    cl737 p0
  have cl743 : col 20 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl720 hu
    let p1 := fun hu => cl741 hu
    cl82 p0 p1 a0
  have cl744 : col 0 = 2 → False := fun a0 =>
    let p0 := fun hu => cl179 a0 hu
    cl743 p0
  have cl745 : col 7 = 2 → False := fun a0 =>
    let p0 := fun hu => cl254 a0 hu
    cl743 p0
  have cl746 : col 0 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl726 hu
    let p1 := fun hu => cl744 hu
    cl2 p0 a0 p1
  have cl747 : col 7 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl684 hu
    let p1 := fun hu => cl745 hu
    cl30 a0 p0 p1
  have cl748 : col 31 = 1 → False := fun a0 =>
    let p0 := fun hu => cl181 hu a0
    cl746 p0
  have cl749 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl258 hu a0
    cl747 p0
  have cl750 : False := 
    let p0 := fun hu => cl749 hu
    let p1 := fun hu => cl748 hu
    let p2 := fun hu => cl739 hu
    cl126 p0 p1 p2
  exact cl750
