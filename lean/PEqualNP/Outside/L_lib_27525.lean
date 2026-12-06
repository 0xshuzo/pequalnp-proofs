import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27525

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

end PEqualNP.Outside.L_lib_27525

open PEqualNP.Outside.L_lib_27525 in
theorem PEqualNP.Outside.L_lib_27525 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 17), (0, 19), (0, 35), (0, 42), (1, 22), (1, 30), (1, 43), (2, 17), (2, 20), (2, 28), (2, 35), (3, 4), (3, 10), (3, 13), (3, 16), (3, 21), (4, 21), (4, 32), (5, 8), (5, 9), (5, 12), (5, 27), (6, 12), (6, 23), (6, 24), (6, 27), (7, 14), (7, 15), (7, 34), (7, 41), (7, 43), (8, 25), (8, 26), (8, 39), (9, 25), (9, 31), (9, 36), (10, 13), (10, 15), (11, 18), (11, 23), (11, 24), (12, 20), (12, 31), (13, 34), (14, 30), (14, 33), (14, 40), (15, 32), (16, 22), (16, 30), (17, 25), (17, 26), (18, 19), (18, 28), (18, 35), (18, 37), (19, 33), (20, 23), (20, 26), (21, 32), (22, 40), (22, 41), (22, 42), (23, 28), (24, 29), (24, 37), (25, 42), (26, 31), (27, 29), (27, 39), (29, 33), (29, 36), (30, 38), (31, 39), (32, 34), (33, 37), (33, 38), (36, 39), (36, 42), (38, 41), (38, 43), (40, 43)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 4) (col0 21) (col0 n)
  have h : ∀ e ∈ [(0, 17), (0, 19), (0, 35), (0, 42), (1, 22), (1, 30), (1, 43), (2, 17), (2, 20), (2, 28), (2, 35), (3, 4), (3, 10), (3, 13), (3, 16), (3, 21), (4, 21), (4, 32), (5, 8), (5, 9), (5, 12), (5, 27), (6, 12), (6, 23), (6, 24), (6, 27), (7, 14), (7, 15), (7, 34), (7, 41), (7, 43), (8, 25), (8, 26), (8, 39), (9, 25), (9, 31), (9, 36), (10, 13), (10, 15), (11, 18), (11, 23), (11, 24), (12, 20), (12, 31), (13, 34), (14, 30), (14, 33), (14, 40), (15, 32), (16, 22), (16, 30), (17, 25), (17, 26), (18, 19), (18, 28), (18, 35), (18, 37), (19, 33), (20, 23), (20, 26), (21, 32), (22, 40), (22, 41), (22, 42), (23, 28), (24, 29), (24, 37), (25, 42), (26, 31), (27, 29), (27, 39), (29, 33), (29, 36), (30, 38), (31, 39), (32, 34), (33, 37), (33, 38), (36, 39), (36, 42), (38, 41), (38, 43), (40, 43)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 4) (col0 21) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 4 = 0 := perm_left (col0 4) (col0 21)
  have cv0 : col 21 = 1 := perm_right (col0 4) (col0 21) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have cl0 : col 4 ≠ 0 → False := fun h => h cu0
  have cl1 : col 21 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl5 : col 0 = 1 → col 0 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl23 : col 5 = 0 → col 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl24 : col 5 = 0 → col 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl25 : col 5 = 1 → col 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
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
  have cl39 : col 9 = 0 → col 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl40 : col 9 = 0 → col 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl41 : col 9 = 1 → col 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl49 : col 11 = 1 → col 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl51 : col 12 = 0 → col 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl52 : col 12 = 0 → col 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl53 : col 12 = 1 → col 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl71 : col 17 = 0 → col 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl73 : col 17 = 1 → col 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl77 : col 18 = 1 → col 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl80 : col 19 = 0 → col 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl84 : col 20 = 0 → col 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl85 : col 20 = 1 → col 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl95 : col 23 = 0 → col 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl96 : col 23 = 0 → col 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl99 : col 24 = 0 → col 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl100 : col 24 = 0 → col 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl101 : col 24 = 1 → col 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl103 : col 25 = 0 → col 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl105 : col 25 = 1 → col 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl108 : col 26 = 0 → col 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl109 : col 26 = 1 → col 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl111 : col 27 = 0 → col 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl112 : col 27 = 0 → col 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl119 : col 29 = 0 → col 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl120 : col 29 = 0 → col 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl121 : col 29 = 1 → col 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl127 : col 31 = 0 → col 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl129 : col 31 = 1 → col 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl149 : col 36 = 1 → col 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl160 : col 39 = 0 → col 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl172 : col 42 = 0 → col 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl174 : col 43 ≠ 0 → col 43 ≠ 1 → col 43 ≠ 2 → False := fun h0 h1 h2 => fc (col 43) h0 h1 h2
  have cl178 : col 0 = 0 → col 17 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl179 : col 0 = 1 → col 17 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl180 : col 0 = 2 → col 17 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl181 : col 0 = 0 → col 19 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl182 : col 0 = 1 → col 19 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl183 : col 0 = 2 → col 19 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl184 : col 0 = 0 → col 35 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl185 : col 0 = 1 → col 35 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl186 : col 0 = 2 → col 35 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl187 : col 0 = 0 → col 42 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl188 : col 0 = 1 → col 42 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl189 : col 0 = 2 → col 42 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl190 : col 1 = 0 → col 22 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl191 : col 1 = 1 → col 22 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl192 : col 1 = 2 → col 22 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl193 : col 1 = 0 → col 30 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl194 : col 1 = 1 → col 30 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl195 : col 1 = 2 → col 30 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl196 : col 1 = 0 → col 43 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl197 : col 1 = 1 → col 43 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl199 : col 2 = 0 → col 17 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl200 : col 2 = 1 → col 17 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl201 : col 2 = 2 → col 17 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl202 : col 2 = 0 → col 20 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl203 : col 2 = 1 → col 20 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl204 : col 2 = 2 → col 20 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl205 : col 2 = 0 → col 28 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl206 : col 2 = 1 → col 28 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl207 : col 2 = 2 → col 28 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl208 : col 2 = 0 → col 35 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl209 : col 2 = 1 → col 35 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl210 : col 2 = 2 → col 35 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl211 : col 3 = 0 → col 4 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl216 : col 3 = 2 → col 10 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl219 : col 3 = 2 → col 13 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl222 : col 3 = 2 → col 16 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl224 : col 3 = 1 → col 21 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl229 : col 4 = 0 → col 32 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl232 : col 5 = 0 → col 8 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl233 : col 5 = 1 → col 8 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl234 : col 5 = 2 → col 8 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl235 : col 5 = 0 → col 9 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl236 : col 5 = 1 → col 9 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl237 : col 5 = 2 → col 9 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl238 : col 5 = 0 → col 12 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl239 : col 5 = 1 → col 12 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl240 : col 5 = 2 → col 12 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl241 : col 5 = 0 → col 27 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl242 : col 5 = 1 → col 27 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl243 : col 5 = 2 → col 27 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl244 : col 6 = 0 → col 12 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl245 : col 6 = 1 → col 12 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl246 : col 6 = 2 → col 12 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl247 : col 6 = 0 → col 23 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl248 : col 6 = 1 → col 23 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl249 : col 6 = 2 → col 23 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl250 : col 6 = 0 → col 24 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl251 : col 6 = 1 → col 24 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl252 : col 6 = 2 → col 24 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl253 : col 6 = 0 → col 27 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl254 : col 6 = 1 → col 27 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl255 : col 6 = 2 → col 27 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl258 : col 7 = 2 → col 14 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl259 : col 7 = 0 → col 15 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl260 : col 7 = 1 → col 15 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl262 : col 7 = 0 → col 34 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl263 : col 7 = 1 → col 34 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl267 : col 7 = 2 → col 41 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl270 : col 7 = 2 → col 43 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl271 : col 8 = 0 → col 25 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl272 : col 8 = 1 → col 25 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl273 : col 8 = 2 → col 25 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl274 : col 8 = 0 → col 26 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl275 : col 8 = 1 → col 26 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl276 : col 8 = 2 → col 26 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl277 : col 8 = 0 → col 39 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl278 : col 8 = 1 → col 39 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl279 : col 8 = 2 → col 39 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl280 : col 9 = 0 → col 25 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl281 : col 9 = 1 → col 25 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl282 : col 9 = 2 → col 25 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl283 : col 9 = 0 → col 31 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl284 : col 9 = 1 → col 31 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl285 : col 9 = 2 → col 31 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl286 : col 9 = 0 → col 36 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl287 : col 9 = 1 → col 36 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl288 : col 9 = 2 → col 36 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl289 : col 10 = 0 → col 13 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl290 : col 10 = 1 → col 13 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl292 : col 10 = 0 → col 15 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl293 : col 10 = 1 → col 15 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl295 : col 11 = 0 → col 18 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl296 : col 11 = 1 → col 18 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl297 : col 11 = 2 → col 18 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl298 : col 11 = 0 → col 23 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl299 : col 11 = 1 → col 23 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl300 : col 11 = 2 → col 23 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl301 : col 11 = 0 → col 24 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl302 : col 11 = 1 → col 24 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl303 : col 11 = 2 → col 24 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl304 : col 12 = 0 → col 20 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl305 : col 12 = 1 → col 20 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl306 : col 12 = 2 → col 20 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl307 : col 12 = 0 → col 31 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl308 : col 12 = 1 → col 31 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl309 : col 12 = 2 → col 31 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl310 : col 13 = 0 → col 34 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl311 : col 13 = 1 → col 34 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl313 : col 14 = 0 → col 30 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl314 : col 14 = 1 → col 30 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl316 : col 14 = 0 → col 33 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl317 : col 14 = 1 → col 33 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl319 : col 14 = 0 → col 40 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl320 : col 14 = 1 → col 40 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl324 : col 15 = 2 → col 32 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl325 : col 16 = 0 → col 22 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl326 : col 16 = 1 → col 22 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl328 : col 16 = 0 → col 30 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl329 : col 16 = 1 → col 30 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl331 : col 17 = 0 → col 25 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl332 : col 17 = 1 → col 25 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl333 : col 17 = 2 → col 25 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl334 : col 17 = 0 → col 26 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl335 : col 17 = 1 → col 26 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl336 : col 17 = 2 → col 26 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl337 : col 18 = 0 → col 19 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl338 : col 18 = 1 → col 19 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl339 : col 18 = 2 → col 19 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl340 : col 18 = 0 → col 28 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl341 : col 18 = 1 → col 28 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl342 : col 18 = 2 → col 28 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl343 : col 18 = 0 → col 35 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl344 : col 18 = 1 → col 35 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl345 : col 18 = 2 → col 35 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl346 : col 18 = 0 → col 37 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl347 : col 18 = 1 → col 37 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl348 : col 18 = 2 → col 37 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl349 : col 19 = 0 → col 33 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl350 : col 19 = 1 → col 33 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl351 : col 19 = 2 → col 33 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl352 : col 20 = 0 → col 23 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl353 : col 20 = 1 → col 23 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl354 : col 20 = 2 → col 23 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl355 : col 20 = 0 → col 26 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl356 : col 20 = 1 → col 26 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl357 : col 20 = 2 → col 26 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl359 : col 21 = 1 → col 32 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl363 : col 22 = 2 → col 40 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl364 : col 22 = 0 → col 41 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl365 : col 22 = 1 → col 41 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl367 : col 22 = 0 → col 42 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl368 : col 22 = 1 → col 42 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl369 : col 22 = 2 → col 42 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl370 : col 23 = 0 → col 28 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl371 : col 23 = 1 → col 28 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl372 : col 23 = 2 → col 28 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl373 : col 24 = 0 → col 29 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl374 : col 24 = 1 → col 29 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl375 : col 24 = 2 → col 29 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl376 : col 24 = 0 → col 37 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl377 : col 24 = 1 → col 37 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl378 : col 24 = 2 → col 37 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl379 : col 25 = 0 → col 42 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl380 : col 25 = 1 → col 42 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl381 : col 25 = 2 → col 42 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl382 : col 26 = 0 → col 31 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl383 : col 26 = 1 → col 31 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl384 : col 26 = 2 → col 31 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl385 : col 27 = 0 → col 29 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl386 : col 27 = 1 → col 29 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl387 : col 27 = 2 → col 29 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl388 : col 27 = 0 → col 39 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl389 : col 27 = 1 → col 39 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl390 : col 27 = 2 → col 39 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl391 : col 29 = 0 → col 33 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl392 : col 29 = 1 → col 33 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl393 : col 29 = 2 → col 33 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl394 : col 29 = 0 → col 36 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl395 : col 29 = 1 → col 36 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl396 : col 29 = 2 → col 36 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl397 : col 30 = 0 → col 38 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl398 : col 30 = 1 → col 38 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl399 : col 30 = 2 → col 38 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl400 : col 31 = 0 → col 39 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl401 : col 31 = 1 → col 39 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl402 : col 31 = 2 → col 39 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl405 : col 32 = 2 → col 34 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl406 : col 33 = 0 → col 37 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl407 : col 33 = 1 → col 37 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl408 : col 33 = 2 → col 37 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl409 : col 33 = 0 → col 38 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl410 : col 33 = 1 → col 38 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl411 : col 33 = 2 → col 38 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl412 : col 36 = 0 → col 39 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl413 : col 36 = 1 → col 39 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl414 : col 36 = 2 → col 39 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl415 : col 36 = 0 → col 42 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl416 : col 36 = 1 → col 42 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl417 : col 36 = 2 → col 42 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl418 : col 38 = 0 → col 41 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl419 : col 38 = 1 → col 41 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl421 : col 38 = 0 → col 43 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl422 : col 38 = 1 → col 43 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl424 : col 40 = 0 → col 43 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl425 : col 40 = 1 → col 43 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl431 : col 3 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl211 a0 p0
  have cl432 : col 3 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl224 a0 p0
  have cl433 : col 3 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl432 hu
    cl14 p0 p1 a0
  have cl434 : col 10 = 2 → False := fun a0 =>
    let p0 := fun hu => cl216 hu a0
    cl433 p0
  have cl435 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl219 hu a0
    cl433 p0
  have cl436 : col 16 = 2 → False := fun a0 =>
    let p0 := fun hu => cl222 hu a0
    cl433 p0
  have cl437 : col 32 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl229 p0 a0
  have cl438 : col 32 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl359 p0 a0
  have cl439 : col 32 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl438 hu
    cl130 p0 p1 a0
  have cl440 : col 15 = 2 → False := fun a0 =>
    let p0 := fun hu => cl324 a0 hu
    cl439 p0
  have cl441 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl405 hu a0
    cl439 p0
  have cl442 : col 34 = 1 → col 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl311 hu a0
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl289 hu p2
    let p4 := fun hu => cl434 hu
    let p5 := of_not_ne (fun hu => cl42 p3 hu p4)
    let p6 := fun hu => cl263 hu a0
    let p7 := of_not_ne (fun hu => cl30 hu p6 a1)
    let p8 := fun hu => cl259 p7 hu
    let p9 := fun hu => cl440 hu
    let p10 := of_not_ne (fun hu => cl62 p8 hu p9)
    cl293 p5 p10
  have cl443 : col 7 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl442 hu a0
    let p1 := fun hu => cl441 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl310 hu p2
    let p4 := fun hu => cl435 hu
    let p5 := of_not_ne (fun hu => cl54 p3 hu p4)
    let p6 := fun hu => cl290 hu p5
    let p7 := fun hu => cl434 hu
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl262 hu p2
    let p10 := of_not_ne (fun hu => cl30 p9 hu a0)
    let p11 := fun hu => cl260 p10 hu
    let p12 := fun hu => cl440 hu
    let p13 := of_not_ne (fun hu => cl62 hu p11 p12)
    cl292 p8 p13
  have cl446 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl258 hu a0
    cl443 p0
  have cl447 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl267 hu a0
    cl443 p0
  have cl448 : col 43 = 2 → False := fun a0 =>
    let p0 := fun hu => cl270 hu a0
    cl443 p0
  have cl449 : col 25 = 1 → col 26 = 2 → col 5 ≠ 1 → col 12 ≠ 1 → col 2 ≠ 2 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl272 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu p0 a5)
    let p2 := fun hu => cl232 hu p1
    let p3 := of_not_ne (fun hu => cl22 p2 a2 hu)
    let p4 := fun hu => cl240 p3 hu
    let p5 := of_not_ne (fun hu => cl50 hu a3 p4)
    let p6 := fun hu => cl332 hu a0
    let p7 := fun hu => cl336 hu a1
    let p8 := of_not_ne (fun hu => cl70 hu p6 p7)
    let p9 := fun hu => cl199 hu p8
    let p10 := of_not_ne (fun hu => cl10 p9 hu a4)
    let p11 := fun hu => cl203 p10 hu
    let p12 := fun hu => cl357 hu a1
    let p13 := of_not_ne (fun hu => cl82 hu p11 p12)
    cl304 p5 p13
  have cl450 : col 26 = 2 → col 27 = 1 → col 23 ≠ 2 → col 12 ≠ 1 → col 2 ≠ 2 → col 9 ≠ 1 → col 8 ≠ 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl254 hu a1
    let p1 := fun hu => cl242 hu a1
    let p2 := fun hu => cl449 hu a0 p1 a3 a4 a6
    let p3 := of_not_ne (fun hu => cl102 hu p2 a7)
    let p4 := fun hu => cl280 hu p3
    let p5 := of_not_ne (fun hu => cl38 p4 a5 hu)
    let p6 := fun hu => cl237 hu p5
    let p7 := of_not_ne (fun hu => cl22 hu p1 p6)
    let p8 := fun hu => cl238 p7 hu
    let p9 := of_not_ne (fun hu => cl50 p8 a3 hu)
    let p10 := fun hu => cl246 hu p9
    let p11 := of_not_ne (fun hu => cl26 hu p0 p10)
    let p12 := fun hu => cl331 hu p3
    let p13 := fun hu => cl336 hu a0
    let p14 := of_not_ne (fun hu => cl70 p12 hu p13)
    let p15 := fun hu => cl200 hu p14
    let p16 := of_not_ne (fun hu => cl10 hu p15 a4)
    let p17 := fun hu => cl202 p16 hu
    let p18 := fun hu => cl357 hu a0
    let p19 := of_not_ne (fun hu => cl82 p17 hu p18)
    let p20 := fun hu => cl353 p19 hu
    let p21 := of_not_ne (fun hu => cl94 hu p20 a2)
    cl247 p11 p21
  have cl451 : col 27 = 1 → col 23 ≠ 2 → col 31 = 1 → col 2 ≠ 2 → col 9 ≠ 1 → col 8 ≠ 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl254 hu a0
    let p1 := fun hu => cl242 hu a0
    let p2 := fun hu => cl383 hu a2
    let p3 := fun hu => cl308 hu a2
    let p4 := fun hu => cl450 hu a0 a1 p3 a3 a4 a5 a6
    let p5 := of_not_ne (fun hu => cl106 hu p2 p4)
    let p6 := fun hu => cl274 hu p5
    let p7 := of_not_ne (fun hu => cl34 p6 hu a5)
    let p8 := fun hu => cl272 p7 hu
    let p9 := of_not_ne (fun hu => cl102 hu p8 a6)
    let p10 := fun hu => cl280 hu p9
    let p11 := of_not_ne (fun hu => cl38 p10 a4 hu)
    let p12 := fun hu => cl237 hu p11
    let p13 := of_not_ne (fun hu => cl22 hu p1 p12)
    let p14 := fun hu => cl238 p13 hu
    let p15 := of_not_ne (fun hu => cl50 p14 p3 hu)
    let p16 := fun hu => cl246 hu p15
    let p17 := of_not_ne (fun hu => cl26 hu p0 p16)
    let p18 := fun hu => cl247 p17 hu
    let p19 := fun hu => cl355 hu p5
    let p20 := fun hu => cl306 p15 hu
    let p21 := of_not_ne (fun hu => cl82 p19 hu p20)
    let p22 := fun hu => cl353 p21 hu
    cl94 p18 p22 a1
  have cl452 : col 8 = 1 → col 5 ≠ 0 → col 9 ≠ 1 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl272 a0 hu
    let p1 := of_not_ne (fun hu => cl102 hu p0 a3)
    let p2 := fun hu => cl280 hu p1
    let p3 := fun hu => cl233 hu a0
    let p4 := of_not_ne (fun hu => cl22 a1 p3 hu)
    let p5 := fun hu => cl237 p4 hu
    cl38 p2 a2 p5
  have cl453 : col 23 ≠ 2 → col 31 = 1 → col 2 ≠ 2 → col 9 ≠ 1 → col 39 = 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl279 hu a4
    let p1 := fun hu => cl451 hu a0 a1 a2 a3 p0 a5
    let p2 := fun hu => cl390 hu a4
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl253 hu p3
    let p5 := fun hu => cl241 hu p3
    let p6 := fun hu => cl452 hu p5 a3 a5
    let p7 := of_not_ne (fun hu => cl34 hu p6 p0)
    let p8 := fun hu => cl271 p7 hu
    let p9 := of_not_ne (fun hu => cl102 p8 hu a5)
    let p10 := fun hu => cl332 hu p9
    let p11 := fun hu => cl274 p7 hu
    let p12 := fun hu => cl383 hu a1
    let p13 := of_not_ne (fun hu => cl106 p11 p12 hu)
    let p14 := fun hu => cl336 hu p13
    let p15 := of_not_ne (fun hu => cl70 hu p10 p14)
    let p16 := fun hu => cl199 hu p15
    let p17 := of_not_ne (fun hu => cl10 p16 hu a2)
    let p18 := fun hu => cl203 p17 hu
    let p19 := fun hu => cl357 hu p13
    let p20 := of_not_ne (fun hu => cl82 hu p18 p19)
    let p21 := fun hu => cl352 p20 hu
    let p22 := of_not_ne (fun hu => cl94 p21 hu a0)
    let p23 := fun hu => cl248 hu p22
    let p24 := fun hu => cl304 hu p20
    let p25 := fun hu => cl308 hu a1
    let p26 := of_not_ne (fun hu => cl50 p24 p25 hu)
    let p27 := fun hu => cl246 hu p26
    cl26 p4 p23 p27
  have cl454 : col 25 = 1 → col 28 ≠ 2 → col 11 ≠ 2 → col 6 ≠ 2 → col 26 ≠ 1 → col 12 ≠ 1 → col 2 ≠ 2 → col 37 = 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl272 hu a0
    let p1 := fun hu => cl279 hu a8
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl274 p2 hu
    let p4 := of_not_ne (fun hu => cl106 p3 a4 hu)
    let p5 := of_not_ne (fun hu => cl449 a0 p4 hu a5 a6 p1)
    let p6 := fun hu => cl242 p5 hu
    let p7 := fun hu => cl390 hu a8
    let p8 := of_not_ne (fun hu => cl110 hu p6 p7)
    let p9 := fun hu => cl253 hu p8
    let p10 := of_not_ne (fun hu => cl26 p9 hu a3)
    let p11 := fun hu => cl251 p10 hu
    let p12 := fun hu => cl378 hu a7
    let p13 := of_not_ne (fun hu => cl98 hu p11 p12)
    let p14 := fun hu => cl301 hu p13
    let p15 := fun hu => cl332 hu a0
    let p16 := fun hu => cl336 hu p4
    let p17 := of_not_ne (fun hu => cl70 hu p15 p16)
    let p18 := fun hu => cl199 hu p17
    let p19 := of_not_ne (fun hu => cl10 p18 hu a6)
    let p20 := fun hu => cl206 p19 hu
    let p21 := of_not_ne (fun hu => cl114 hu p20 a1)
    let p22 := fun hu => cl340 hu p21
    let p23 := fun hu => cl348 hu a7
    let p24 := of_not_ne (fun hu => cl74 p22 hu p23)
    let p25 := fun hu => cl296 hu p24
    cl46 p14 p25 a2
  have cl455 : col 31 = 1 → col 2 ≠ 2 → col 9 ≠ 1 → col 37 = 2 → col 39 = 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl453 hu a0 a1 a2 a4 a5)
    let p1 := fun hu => cl372 p0 hu
    let p2 := fun hu => cl300 hu p0
    let p3 := fun hu => cl249 hu p0
    let p4 := fun hu => cl383 hu a0
    let p5 := fun hu => cl308 hu a0
    let p6 := fun hu => cl454 hu p1 p2 p3 p4 p5 a1 a3 a4
    let p7 := of_not_ne (fun hu => cl102 hu p6 a5)
    let p8 := fun hu => cl271 hu p7
    let p9 := fun hu => cl279 hu a4
    let p10 := of_not_ne (fun hu => cl34 p8 hu p9)
    let p11 := of_not_ne (fun hu => cl452 p10 hu a2 a5)
    let p12 := fun hu => cl241 p11 hu
    let p13 := fun hu => cl390 hu a4
    let p14 := of_not_ne (fun hu => cl110 p12 hu p13)
    let p15 := fun hu => cl254 hu p14
    let p16 := of_not_ne (fun hu => cl26 hu p15 p3)
    let p17 := fun hu => cl250 p16 hu
    let p18 := fun hu => cl378 hu a3
    let p19 := of_not_ne (fun hu => cl98 p17 hu p18)
    let p20 := fun hu => cl302 hu p19
    let p21 := of_not_ne (fun hu => cl46 hu p20 p2)
    let p22 := fun hu => cl295 p21 hu
    let p23 := fun hu => cl348 hu a3
    let p24 := of_not_ne (fun hu => cl74 p22 hu p23)
    let p25 := fun hu => cl341 p24 hu
    let p26 := of_not_ne (fun hu => cl114 hu p25 p1)
    let p27 := fun hu => cl205 hu p26
    let p28 := of_not_ne (fun hu => cl10 p27 hu a1)
    let p29 := fun hu => cl203 p28 hu
    let p30 := fun hu => cl354 hu p0
    let p31 := of_not_ne (fun hu => cl82 hu p29 p30)
    let p32 := fun hu => cl355 p31 hu
    let p33 := fun hu => cl331 hu p7
    let p34 := fun hu => cl200 p28 hu
    let p35 := of_not_ne (fun hu => cl70 p33 p34 hu)
    let p36 := fun hu => cl336 p35 hu
    cl106 p32 p4 p36
  have cl456 : col 25 = 0 → col 2 ≠ 2 → col 9 ≠ 1 → col 37 = 2 → col 39 = 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl331 hu a0
    let p1 := fun hu => cl455 hu a1 a2 a3 a4 a5
    let p2 := fun hu => cl402 hu a4
    let p3 := of_not_ne (fun hu => cl126 hu p1 p2)
    let p4 := fun hu => cl382 hu p3
    let p5 := fun hu => cl271 hu a0
    let p6 := fun hu => cl279 hu a4
    let p7 := of_not_ne (fun hu => cl34 p5 hu p6)
    let p8 := fun hu => cl275 p7 hu
    let p9 := of_not_ne (fun hu => cl106 p4 p8 hu)
    let p10 := fun hu => cl336 hu p9
    let p11 := of_not_ne (fun hu => cl70 p0 hu p10)
    let p12 := fun hu => cl200 hu p11
    let p13 := of_not_ne (fun hu => cl10 hu p12 a1)
    let p14 := fun hu => cl205 p13 hu
    let p15 := of_not_ne (fun hu => cl452 p7 hu a2 a5)
    let p16 := fun hu => cl241 p15 hu
    let p17 := fun hu => cl390 hu a4
    let p18 := of_not_ne (fun hu => cl110 p16 hu p17)
    let p19 := fun hu => cl202 p13 hu
    let p20 := fun hu => cl357 hu p9
    let p21 := of_not_ne (fun hu => cl82 p19 hu p20)
    let p22 := fun hu => cl305 hu p21
    let p23 := of_not_ne (fun hu => cl450 p9 p18 hu p22 a1 a2 p6 a5)
    let p24 := fun hu => cl372 p23 hu
    let p25 := of_not_ne (fun hu => cl114 p14 hu p24)
    let p26 := fun hu => cl341 hu p25
    let p27 := fun hu => cl348 hu a3
    let p28 := of_not_ne (fun hu => cl74 hu p26 p27)
    let p29 := fun hu => cl295 hu p28
    let p30 := fun hu => cl254 hu p18
    let p31 := fun hu => cl307 hu p3
    let p32 := of_not_ne (fun hu => cl50 p31 p22 hu)
    let p33 := fun hu => cl246 hu p32
    let p34 := of_not_ne (fun hu => cl26 hu p30 p33)
    let p35 := fun hu => cl250 p34 hu
    let p36 := fun hu => cl378 hu a3
    let p37 := of_not_ne (fun hu => cl98 p35 hu p36)
    let p38 := fun hu => cl302 hu p37
    let p39 := fun hu => cl300 hu p23
    cl46 p29 p38 p39
  have cl457 : col 26 = 2 → col 23 ≠ 1 → col 20 ≠ 2 → col 6 ≠ 2 → col 12 ≠ 1 → col 25 = 1 → col 2 ≠ 2 → col 37 = 2 → col 39 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl332 hu a5
    let p1 := fun hu => cl336 hu a0
    let p2 := of_not_ne (fun hu => cl70 hu p0 p1)
    let p3 := fun hu => cl199 hu p2
    let p4 := of_not_ne (fun hu => cl10 p3 hu a6)
    let p5 := fun hu => cl203 p4 hu
    let p6 := of_not_ne (fun hu => cl82 hu p5 a2)
    let p7 := fun hu => cl352 p6 hu
    let p8 := of_not_ne (fun hu => cl94 p7 a1 hu)
    let p9 := fun hu => cl372 p8 hu
    let p10 := fun hu => cl300 hu p8
    let p11 := fun hu => cl109 hu a0
    cl454 a5 p9 p10 a3 p11 a4 a6 a7 a8
  have cl458 : col 2 ≠ 2 → col 9 ≠ 1 → col 37 = 2 → col 39 = 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl455 hu a0 a1 a2 a3 a4
    let p1 := fun hu => cl402 hu a3
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl382 hu p2
    let p4 := fun hu => cl456 hu a0 a1 a2 a3 a4
    let p5 := of_not_ne (fun hu => cl102 p4 hu a4)
    let p6 := fun hu => cl272 hu p5
    let p7 := fun hu => cl279 hu a3
    let p8 := of_not_ne (fun hu => cl34 hu p6 p7)
    let p9 := fun hu => cl232 hu p8
    let p10 := fun hu => cl283 hu p2
    let p11 := of_not_ne (fun hu => cl38 p10 a1 hu)
    let p12 := fun hu => cl237 hu p11
    let p13 := of_not_ne (fun hu => cl22 p9 hu p12)
    let p14 := fun hu => cl242 p13 hu
    let p15 := fun hu => cl390 hu a3
    let p16 := of_not_ne (fun hu => cl110 hu p14 p15)
    let p17 := fun hu => cl253 hu p16
    let p18 := fun hu => cl307 hu p2
    let p19 := fun hu => cl239 p13 hu
    let p20 := of_not_ne (fun hu => cl50 p18 p19 hu)
    let p21 := fun hu => cl246 hu p20
    let p22 := of_not_ne (fun hu => cl26 p17 hu p21)
    let p23 := fun hu => cl248 p22 hu
    let p24 := fun hu => cl306 p20 hu
    let p25 := fun hu => cl457 hu p23 p24 p21 p19 p5 a0 a2 a3
    let p26 := of_not_ne (fun hu => cl106 p3 hu p25)
    let p27 := fun hu => cl356 hu p26
    let p28 := of_not_ne (fun hu => cl82 hu p27 p24)
    let p29 := fun hu => cl202 hu p28
    let p30 := of_not_ne (fun hu => cl10 p29 hu a0)
    let p31 := fun hu => cl206 p30 hu
    let p32 := fun hu => cl352 p28 hu
    let p33 := of_not_ne (fun hu => cl94 p32 p23 hu)
    let p34 := fun hu => cl372 p33 hu
    let p35 := of_not_ne (fun hu => cl114 hu p31 p34)
    let p36 := fun hu => cl340 hu p35
    let p37 := fun hu => cl251 p22 hu
    let p38 := fun hu => cl378 hu a2
    let p39 := of_not_ne (fun hu => cl98 hu p37 p38)
    let p40 := fun hu => cl301 hu p39
    let p41 := fun hu => cl300 hu p33
    let p42 := of_not_ne (fun hu => cl46 p40 hu p41)
    let p43 := fun hu => cl296 p42 hu
    let p44 := fun hu => cl348 hu a2
    cl74 p36 p43 p44
  have cl459 : col 6 = 1 → col 23 ≠ 0 → col 11 ≠ 1 → col 24 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl251 a0 hu
    let p1 := of_not_ne (fun hu => cl98 hu p0 a3)
    let p2 := fun hu => cl301 hu p1
    let p3 := fun hu => cl248 a0 hu
    let p4 := of_not_ne (fun hu => cl94 a1 p3 hu)
    let p5 := fun hu => cl300 hu p4
    cl46 p2 a2 p5
  have cl460 : col 6 = 0 → col 5 ≠ 0 → col 9 ≠ 1 → col 39 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl253 a0 hu
    let p1 := fun hu => cl390 hu a3
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl242 hu p2
    let p4 := of_not_ne (fun hu => cl22 a1 p3 hu)
    let p5 := fun hu => cl237 p4 hu
    let p6 := of_not_ne (fun hu => cl38 hu a2 p5)
    let p7 := fun hu => cl283 p6 hu
    let p8 := fun hu => cl244 a0 hu
    let p9 := fun hu => cl240 p4 hu
    let p10 := of_not_ne (fun hu => cl50 p8 hu p9)
    let p11 := fun hu => cl308 p10 hu
    let p12 := fun hu => cl402 hu a3
    cl126 p7 p11 p12
  have cl461 : col 25 = 1 → col 35 ≠ 2 → col 28 ≠ 2 → col 20 ≠ 2 → col 17 ≠ 2 → col 9 ≠ 1 → col 37 = 2 → col 39 = 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl332 hu a0
    let p1 := of_not_ne (fun hu => cl70 hu p0 a4)
    let p2 := fun hu => cl178 hu p1
    let p3 := of_not_ne (fun hu => cl2 p2 hu a8)
    let p4 := fun hu => cl185 p3 hu
    let p5 := of_not_ne (fun hu => cl142 hu p4 a1)
    let p6 := fun hu => cl343 hu p5
    let p7 := fun hu => cl348 hu a6
    let p8 := of_not_ne (fun hu => cl74 p6 hu p7)
    let p9 := fun hu => cl341 p8 hu
    let p10 := of_not_ne (fun hu => cl114 hu p9 a2)
    let p11 := fun hu => cl370 hu p10
    let p12 := fun hu => cl272 hu a0
    let p13 := fun hu => cl279 hu a7
    let p14 := of_not_ne (fun hu => cl34 hu p12 p13)
    let p15 := fun hu => cl232 hu p14
    let p16 := fun hu => cl460 hu p15 a5 a7
    let p17 := fun hu => cl296 hu p8
    let p18 := fun hu => cl378 hu a6
    let p19 := fun hu => cl459 hu p11 p17 p18
    let p20 := of_not_ne (fun hu => cl26 p16 p19 hu)
    let p21 := fun hu => cl249 p20 hu
    let p22 := of_not_ne (fun hu => cl94 p11 hu p21)
    let p23 := fun hu => cl353 hu p22
    let p24 := of_not_ne (fun hu => cl82 hu p23 a3)
    let p25 := fun hu => cl304 hu p24
    let p26 := fun hu => cl246 p20 hu
    let p27 := of_not_ne (fun hu => cl50 p25 hu p26)
    let p28 := fun hu => cl308 p27 hu
    let p29 := fun hu => cl402 hu a7
    let p30 := of_not_ne (fun hu => cl126 hu p28 p29)
    let p31 := fun hu => cl283 hu p30
    let p32 := fun hu => cl239 hu p27
    let p33 := of_not_ne (fun hu => cl22 p15 p32 hu)
    let p34 := fun hu => cl237 p33 hu
    cl38 p31 a5 p34
  have cl462 : col 6 = 2 → col 23 ≠ 1 → col 12 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl249 a0 hu
    let p1 := of_not_ne (fun hu => cl94 hu a1 p0)
    let p2 := fun hu => cl352 hu p1
    let p3 := fun hu => cl246 a0 hu
    let p4 := of_not_ne (fun hu => cl50 a2 hu p3)
    let p5 := fun hu => cl305 p4 hu
    cl82 p2 p5 a3
  have cl463 : col 9 ≠ 1 → col 37 = 2 → col 39 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl381 hu a3
    let p1 := of_not_ne (fun hu => cl458 hu a0 a1 a2 p0)
    let p2 := fun hu => cl210 p1 hu
    let p3 := fun hu => cl207 p1 hu
    let p4 := fun hu => cl204 p1 hu
    let p5 := fun hu => cl201 p1 hu
    let p6 := fun hu => cl189 hu a3
    let p7 := fun hu => cl461 hu p2 p3 p4 p5 a0 a1 a2 p6
    let p8 := of_not_ne (fun hu => cl102 hu p7 p0)
    let p9 := fun hu => cl331 hu p8
    let p10 := of_not_ne (fun hu => cl70 p9 hu p5)
    let p11 := fun hu => cl179 hu p10
    let p12 := of_not_ne (fun hu => cl2 hu p11 p6)
    let p13 := fun hu => cl184 p12 hu
    let p14 := of_not_ne (fun hu => cl142 p13 hu p2)
    let p15 := fun hu => cl344 hu p14
    let p16 := fun hu => cl348 hu a1
    let p17 := of_not_ne (fun hu => cl74 hu p15 p16)
    let p18 := fun hu => cl295 hu p17
    let p19 := fun hu => cl271 hu p8
    let p20 := fun hu => cl279 hu a2
    let p21 := of_not_ne (fun hu => cl34 p19 hu p20)
    let p22 := of_not_ne (fun hu => cl452 p21 hu a0 p0)
    let p23 := fun hu => cl241 p22 hu
    let p24 := fun hu => cl390 hu a2
    let p25 := of_not_ne (fun hu => cl110 p23 hu p24)
    let p26 := fun hu => cl254 hu p25
    let p27 := fun hu => cl340 p17 hu
    let p28 := of_not_ne (fun hu => cl114 p27 hu p3)
    let p29 := fun hu => cl371 hu p28
    let p30 := fun hu => cl238 p22 hu
    let p31 := fun hu => cl462 hu p29 p30 p4
    let p32 := of_not_ne (fun hu => cl26 hu p26 p31)
    let p33 := fun hu => cl250 p32 hu
    let p34 := fun hu => cl378 hu a1
    let p35 := of_not_ne (fun hu => cl98 p33 hu p34)
    let p36 := fun hu => cl302 hu p35
    let p37 := fun hu => cl247 p32 hu
    let p38 := of_not_ne (fun hu => cl94 p37 p29 hu)
    let p39 := fun hu => cl300 hu p38
    cl46 p18 p36 p39
  have cl464 : col 23 = 2 → col 11 ≠ 1 → col 35 ≠ 0 → col 2 ≠ 1 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl300 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a1 p0)
    let p2 := fun hu => cl295 p1 hu
    let p3 := of_not_ne (fun hu => cl74 p2 hu a4)
    let p4 := fun hu => cl341 p3 hu
    let p5 := fun hu => cl372 a0 hu
    let p6 := of_not_ne (fun hu => cl114 hu p4 p5)
    let p7 := fun hu => cl205 hu p6
    let p8 := fun hu => cl344 p3 hu
    let p9 := of_not_ne (fun hu => cl142 a2 p8 hu)
    let p10 := fun hu => cl210 hu p9
    cl10 p7 a3 p10
  have cl465 : col 23 = 1 → col 35 ≠ 0 → col 2 ≠ 1 → col 20 ≠ 2 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl371 a0 hu
    let p1 := fun hu => cl353 hu a0
    let p2 := of_not_ne (fun hu => cl82 hu p1 a3)
    let p3 := fun hu => cl202 hu p2
    let p4 := of_not_ne (fun hu => cl10 p3 a2 hu)
    let p5 := fun hu => cl207 p4 hu
    let p6 := of_not_ne (fun hu => cl114 hu p0 p5)
    let p7 := fun hu => cl340 hu p6
    let p8 := fun hu => cl210 p4 hu
    let p9 := of_not_ne (fun hu => cl142 a1 hu p8)
    let p10 := fun hu => cl344 hu p9
    cl74 p7 p10 a4
  have cl466 : col 6 = 1 → col 12 ≠ 0 → col 5 ≠ 1 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl254 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu p0 a3)
    let p2 := fun hu => cl241 hu p1
    let p3 := fun hu => cl245 a0 hu
    let p4 := of_not_ne (fun hu => cl50 a1 p3 hu)
    let p5 := fun hu => cl240 hu p4
    cl22 p2 a2 p5
  have cl467 : col 6 = 0 → col 23 ≠ 1 → col 35 ≠ 0 → col 2 ≠ 1 → col 24 ≠ 2 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl247 a0 hu
    let p1 := of_not_ne (fun hu => cl94 p0 a1 hu)
    let p2 := fun hu => cl250 a0 hu
    let p3 := of_not_ne (fun hu => cl98 p2 hu a4)
    let p4 := fun hu => cl302 hu p3
    cl464 p1 p4 a2 a3 a5
  have cl468 : col 37 = 2 → col 39 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl463 hu a0 a1 a2)
    let p1 := fun hu => cl281 p0 hu
    let p2 := fun hu => cl381 hu a2
    let p3 := of_not_ne (fun hu => cl102 hu p1 p2)
    let p4 := fun hu => cl331 hu p3
    let p5 := fun hu => cl284 p0 hu
    let p6 := fun hu => cl402 hu a1
    let p7 := of_not_ne (fun hu => cl126 hu p5 p6)
    let p8 := fun hu => cl382 hu p7
    let p9 := fun hu => cl271 hu p3
    let p10 := fun hu => cl279 hu a1
    let p11 := of_not_ne (fun hu => cl34 p9 hu p10)
    let p12 := fun hu => cl275 p11 hu
    let p13 := of_not_ne (fun hu => cl106 p8 p12 hu)
    let p14 := fun hu => cl336 hu p13
    let p15 := of_not_ne (fun hu => cl70 p4 hu p14)
    let p16 := fun hu => cl179 hu p15
    let p17 := fun hu => cl189 hu a2
    let p18 := of_not_ne (fun hu => cl2 hu p16 p17)
    let p19 := fun hu => cl184 p18 hu
    let p20 := fun hu => cl200 hu p15
    let p21 := fun hu => cl357 hu p13
    let p22 := fun hu => cl348 hu a0
    let p23 := fun hu => cl465 hu p19 p20 p21 p22
    let p24 := fun hu => cl378 hu a0
    let p25 := fun hu => cl467 hu p23 p19 p20 p24 p22
    let p26 := fun hu => cl307 hu p7
    let p27 := fun hu => cl236 hu p0
    let p28 := fun hu => cl390 hu a1
    let p29 := fun hu => cl466 hu p26 p27 p28
    let p30 := of_not_ne (fun hu => cl26 p25 p29 hu)
    cl462 p30 p23 p26 p21
  have cl469 : col 17 = 1 → col 11 ≠ 1 → col 18 ≠ 2 → col 6 = 0 → col 31 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl335 a0 hu
    let p1 := fun hu => cl247 a3 hu
    let p2 := fun hu => cl179 hu a0
    let p3 := of_not_ne (fun hu => cl2 hu p2 a5)
    let p4 := fun hu => cl184 p3 hu
    let p5 := fun hu => cl200 hu a0
    let p6 := fun hu => cl464 hu a1 p4 p5 a2
    let p7 := of_not_ne (fun hu => cl94 p1 hu p6)
    let p8 := of_not_ne (fun hu => cl465 p7 p4 p5 hu a2)
    let p9 := fun hu => cl357 p8 hu
    let p10 := of_not_ne (fun hu => cl106 hu p0 p9)
    let p11 := fun hu => cl382 p10 hu
    let p12 := fun hu => cl244 a3 hu
    let p13 := fun hu => cl306 hu p8
    let p14 := of_not_ne (fun hu => cl50 p12 hu p13)
    let p15 := fun hu => cl308 p14 hu
    cl126 p11 p15 a4
  have cl470 : col 8 = 0 → col 6 = 0 → col 39 = 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl232 hu a0
    let p1 := of_not_ne (fun hu => cl460 a1 p0 hu a2)
    let p2 := fun hu => cl271 a0 hu
    let p3 := of_not_ne (fun hu => cl102 p2 hu a3)
    cl281 p1 p3
  have cl471 : col 26 = 0 → col 2 ≠ 2 → col 35 ≠ 0 → col 11 ≠ 1 → col 18 ≠ 2 → col 39 = 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl355 hu a0
    let p1 := fun hu => cl382 a0 hu
    let p2 := fun hu => cl402 hu a5
    let p3 := of_not_ne (fun hu => cl126 p1 hu p2)
    let p4 := fun hu => cl284 hu p3
    let p5 := of_not_ne (fun hu => cl453 hu p3 a1 p4 a5 a6)
    let p6 := of_not_ne (fun hu => cl464 p5 a3 a2 hu a4)
    let p7 := fun hu => cl203 p6 hu
    let p8 := fun hu => cl354 hu p5
    cl82 p0 p7 p8
  have cl472 : col 18 ≠ 2 → col 6 = 0 → col 18 ≠ 0 → col 39 = 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl381 hu a4
    let p1 := fun hu => cl470 hu a1 a3 p0
    let p2 := fun hu => cl279 hu a3
    let p3 := of_not_ne (fun hu => cl34 p1 hu p2)
    let p4 := fun hu => cl275 p3 hu
    let p5 := fun hu => cl272 p3 hu
    let p6 := of_not_ne (fun hu => cl102 hu p5 p0)
    let p7 := fun hu => cl331 hu p6
    let p8 := of_not_ne (fun hu => cl74 a2 hu a0)
    let p9 := fun hu => cl296 hu p8
    let p10 := fun hu => cl402 hu a3
    let p11 := fun hu => cl189 hu a4
    let p12 := fun hu => cl469 hu p9 a0 a1 p10 p11
    let p13 := of_not_ne (fun hu => cl70 p7 p12 hu)
    let p14 := fun hu => cl336 p13 hu
    let p15 := of_not_ne (fun hu => cl106 hu p4 p14)
    let p16 := fun hu => cl355 hu p15
    let p17 := fun hu => cl201 hu p13
    let p18 := of_not_ne (fun hu => cl471 p15 p17 hu p9 a0 a3 p0)
    let p19 := fun hu => cl208 hu p18
    let p20 := of_not_ne (fun hu => cl10 p19 hu p17)
    let p21 := fun hu => cl203 p20 hu
    let p22 := fun hu => cl244 a1 hu
    let p23 := fun hu => cl382 p15 hu
    let p24 := of_not_ne (fun hu => cl126 p23 hu p10)
    let p25 := fun hu => cl308 hu p24
    let p26 := of_not_ne (fun hu => cl50 p22 p25 hu)
    let p27 := fun hu => cl306 p26 hu
    cl82 p16 p21 p27
  have cl473 : col 6 = 0 → col 18 ≠ 0 → col 39 = 2 → col 19 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl253 a0 hu
    let p1 := fun hu => cl390 hu a2
    let p2 := of_not_ne (fun hu => cl110 p0 hu p1)
    let p3 := fun hu => cl381 hu a4
    let p4 := fun hu => cl470 hu a0 a2 p3
    let p5 := fun hu => cl279 hu a2
    let p6 := of_not_ne (fun hu => cl34 p4 hu p5)
    let p7 := fun hu => cl275 p6 hu
    let p8 := fun hu => cl272 p6 hu
    let p9 := of_not_ne (fun hu => cl102 hu p8 p3)
    let p10 := fun hu => cl331 hu p9
    let p11 := of_not_ne (fun hu => cl472 hu a0 a1 a2 a4)
    let p12 := fun hu => cl339 p11 hu
    let p13 := of_not_ne (fun hu => cl78 hu a3 p12)
    let p14 := fun hu => cl181 hu p13
    let p15 := fun hu => cl189 hu a4
    let p16 := of_not_ne (fun hu => cl2 p14 hu p15)
    let p17 := fun hu => cl179 p16 hu
    let p18 := of_not_ne (fun hu => cl70 p10 p17 hu)
    let p19 := fun hu => cl336 p18 hu
    let p20 := of_not_ne (fun hu => cl106 hu p7 p19)
    let p21 := fun hu => cl355 hu p20
    let p22 := fun hu => cl185 p16 hu
    let p23 := fun hu => cl345 p11 hu
    let p24 := of_not_ne (fun hu => cl142 hu p22 p23)
    let p25 := fun hu => cl208 hu p24
    let p26 := fun hu => cl201 hu p18
    let p27 := of_not_ne (fun hu => cl10 p25 hu p26)
    let p28 := fun hu => cl203 p27 hu
    let p29 := of_not_ne (fun hu => cl82 p21 p28 hu)
    let p30 := fun hu => cl354 p29 hu
    let p31 := fun hu => cl382 p20 hu
    let p32 := fun hu => cl402 hu a2
    let p33 := of_not_ne (fun hu => cl126 p31 hu p32)
    let p34 := fun hu => cl284 hu p33
    cl451 p2 p30 p33 p26 p34 p5 p3
  have cl474 : col 6 = 1 → col 24 ≠ 0 → col 27 ≠ 2 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl254 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu p0 a2)
    let p2 := fun hu => cl385 p1 hu
    let p3 := fun hu => cl251 a0 hu
    let p4 := of_not_ne (fun hu => cl98 a1 p3 hu)
    let p5 := fun hu => cl375 p4 hu
    cl118 p2 a3 p5
  have cl475 : col 31 = 0 → col 9 ≠ 1 → col 5 ≠ 0 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl307 hu a0
    let p1 := of_not_ne (fun hu => cl50 p0 hu a3)
    let p2 := fun hu => cl239 hu p1
    let p3 := fun hu => cl283 hu a0
    let p4 := of_not_ne (fun hu => cl38 p3 a1 hu)
    let p5 := fun hu => cl237 hu p4
    cl22 a2 p2 p5
  have cl476 : col 9 ≠ 1 → col 5 ≠ 0 → col 11 ≠ 1 → col 23 ≠ 2 → col 12 ≠ 2 → col 18 ≠ 0 → col 39 = 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl475 hu a0 a1 a4
    let p1 := fun hu => cl402 hu a6
    let p2 := of_not_ne (fun hu => cl126 p0 hu p1)
    let p3 := fun hu => cl308 hu p2
    let p4 := of_not_ne (fun hu => cl50 hu p3 a4)
    let p5 := fun hu => cl304 p4 hu
    let p6 := of_not_ne (fun hu => cl453 a3 p2 hu a0 a6 a7)
    let p7 := fun hu => cl204 p6 hu
    let p8 := of_not_ne (fun hu => cl82 p5 hu p7)
    let p9 := fun hu => cl353 p8 hu
    let p10 := of_not_ne (fun hu => cl94 hu p9 a3)
    let p11 := fun hu => cl370 p10 hu
    let p12 := fun hu => cl207 p6 hu
    let p13 := of_not_ne (fun hu => cl114 p11 hu p12)
    let p14 := fun hu => cl341 hu p13
    let p15 := fun hu => cl298 hu p10
    let p16 := of_not_ne (fun hu => cl46 p15 a2 hu)
    let p17 := fun hu => cl297 p16 hu
    cl74 a5 p14 p17
  have cl477 : col 9 = 1 → col 6 = 2 → col 31 ≠ 2 → col 8 ≠ 2 → col 19 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl284 a0 hu
    let p1 := of_not_ne (fun hu => cl126 hu p0 a2)
    let p2 := fun hu => cl307 hu p1
    let p3 := fun hu => cl382 hu p1
    let p4 := fun hu => cl281 a0 hu
    let p5 := fun hu => cl381 hu a5
    let p6 := of_not_ne (fun hu => cl102 hu p4 p5)
    let p7 := fun hu => cl271 hu p6
    let p8 := of_not_ne (fun hu => cl34 p7 hu a3)
    let p9 := fun hu => cl275 p8 hu
    let p10 := of_not_ne (fun hu => cl106 p3 p9 hu)
    let p11 := fun hu => cl357 hu p10
    let p12 := of_not_ne (fun hu => cl462 a1 hu p2 p11)
    let p13 := fun hu => cl331 hu p6
    let p14 := fun hu => cl336 hu p10
    let p15 := of_not_ne (fun hu => cl70 p13 hu p14)
    let p16 := fun hu => cl179 hu p15
    let p17 := fun hu => cl189 hu a5
    let p18 := of_not_ne (fun hu => cl2 hu p16 p17)
    let p19 := fun hu => cl184 p18 hu
    let p20 := fun hu => cl200 hu p15
    let p21 := of_not_ne (fun hu => cl465 p12 p19 p20 p11 hu)
    let p22 := fun hu => cl181 p18 hu
    let p23 := of_not_ne (fun hu => cl78 p22 a4 hu)
    cl339 p21 p23
  have cl478 : col 39 = 2 → col 33 = 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl407 a1 hu
    let p1 := fun hu => cl468 hu a0 a2
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := fun hu => cl346 hu p2
    let p4 := fun hu => cl350 hu a1
    let p5 := fun hu => cl473 hu p3 a0 p4 a2
    let p6 := fun hu => cl376 hu p2
    let p7 := fun hu => cl390 hu a0
    let p8 := fun hu => cl392 hu a1
    let p9 := fun hu => cl474 hu p6 p7 p8
    let p10 := of_not_ne (fun hu => cl26 p5 p9 hu)
    let p11 := fun hu => cl402 hu a0
    let p12 := fun hu => cl279 hu a0
    let p13 := fun hu => cl477 hu p10 p11 p12 p4 a2
    let p14 := fun hu => cl252 p10 hu
    let p15 := of_not_ne (fun hu => cl98 p6 hu p14)
    let p16 := fun hu => cl302 hu p15
    let p17 := fun hu => cl249 p10 hu
    let p18 := fun hu => cl246 p10 hu
    let p19 := fun hu => cl381 hu a2
    let p20 := of_not_ne (fun hu => cl476 p13 hu p16 p17 p18 p3 a0 p19)
    let p21 := fun hu => cl238 p20 hu
    let p22 := of_not_ne (fun hu => cl50 p21 hu p18)
    let p23 := fun hu => cl308 p22 hu
    let p24 := of_not_ne (fun hu => cl126 hu p23 p11)
    let p25 := fun hu => cl382 hu p24
    let p26 := fun hu => cl232 p20 hu
    let p27 := of_not_ne (fun hu => cl34 p26 hu p12)
    let p28 := fun hu => cl275 p27 hu
    let p29 := of_not_ne (fun hu => cl106 p25 p28 hu)
    let p30 := fun hu => cl357 hu p29
    let p31 := of_not_ne (fun hu => cl462 p10 hu p21 p30)
    let p32 := fun hu => cl272 p27 hu
    let p33 := of_not_ne (fun hu => cl102 hu p32 p19)
    let p34 := fun hu => cl331 hu p33
    let p35 := fun hu => cl336 hu p29
    let p36 := of_not_ne (fun hu => cl70 p34 hu p35)
    let p37 := fun hu => cl179 hu p36
    let p38 := fun hu => cl189 hu a2
    let p39 := of_not_ne (fun hu => cl2 hu p37 p38)
    let p40 := fun hu => cl184 p39 hu
    let p41 := fun hu => cl200 hu p36
    let p42 := of_not_ne (fun hu => cl465 p31 p40 p41 p30 hu)
    let p43 := fun hu => cl181 p39 hu
    let p44 := of_not_ne (fun hu => cl78 p43 p4 hu)
    cl339 p42 p44
  have cl479 : col 31 = 0 → col 9 ≠ 1 → col 6 = 2 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl246 a2 hu
    let p1 := of_not_ne (fun hu => cl475 a0 a1 hu p0)
    let p2 := fun hu => cl241 p1 hu
    let p3 := fun hu => cl400 a0 hu
    let p4 := of_not_ne (fun hu => cl158 p3 hu a3)
    let p5 := fun hu => cl389 hu p4
    let p6 := fun hu => cl255 a2 hu
    cl110 p2 p5 p6
  have cl480 : col 5 = 0 → col 31 ≠ 0 → col 9 ≠ 1 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl238 a0 hu
    let p1 := of_not_ne (fun hu => cl50 p0 hu a3)
    let p2 := fun hu => cl308 p1 hu
    let p3 := fun hu => cl235 a0 hu
    let p4 := of_not_ne (fun hu => cl38 p3 a2 hu)
    let p5 := fun hu => cl285 p4 hu
    cl126 a1 p2 p5
  have cl481 : col 39 = 0 → col 8 ≠ 1 → col 5 ≠ 0 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl388 hu a0
    let p1 := of_not_ne (fun hu => cl110 p0 hu a3)
    let p2 := fun hu => cl242 hu p1
    let p3 := fun hu => cl277 hu a0
    let p4 := of_not_ne (fun hu => cl34 p3 a1 hu)
    let p5 := fun hu => cl234 hu p4
    cl22 a2 p2 p5
  have cl482 : col 9 ≠ 1 → col 6 = 2 → col 39 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl479 hu a0 a1 a2
    let p1 := fun hu => cl246 a1 hu
    let p2 := fun hu => cl480 hu p0 a0 p1
    let p3 := fun hu => cl381 hu a3
    let p4 := fun hu => cl452 hu p2 a0 p3
    let p5 := fun hu => cl255 a1 hu
    let p6 := fun hu => cl481 hu p4 p2 p5
    let p7 := of_not_ne (fun hu => cl158 p6 hu a2)
    let p8 := fun hu => cl413 hu p7
    let p9 := fun hu => cl417 hu a3
    let p10 := of_not_ne (fun hu => cl146 hu p8 p9)
    let p11 := fun hu => cl286 hu p10
    let p12 := fun hu => cl401 hu p7
    let p13 := of_not_ne (fun hu => cl126 p0 p12 hu)
    let p14 := fun hu => cl285 hu p13
    cl38 p11 a0 p14
  have cl483 : col 6 = 2 → col 39 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl482 hu a0 a1 a2)
    let p1 := fun hu => cl287 p0 hu
    let p2 := fun hu => cl417 hu a2
    let p3 := of_not_ne (fun hu => cl146 hu p1 p2)
    let p4 := fun hu => cl412 p3 hu
    let p5 := of_not_ne (fun hu => cl158 p4 hu a1)
    let p6 := fun hu => cl389 hu p5
    let p7 := fun hu => cl255 a0 hu
    let p8 := of_not_ne (fun hu => cl110 hu p6 p7)
    let p9 := fun hu => cl241 hu p8
    let p10 := fun hu => cl236 hu p0
    let p11 := fun hu => cl281 p0 hu
    let p12 := fun hu => cl381 hu a2
    let p13 := of_not_ne (fun hu => cl102 hu p11 p12)
    let p14 := fun hu => cl271 hu p13
    let p15 := fun hu => cl278 hu p5
    let p16 := of_not_ne (fun hu => cl34 p14 p15 hu)
    let p17 := fun hu => cl234 hu p16
    cl22 p9 p10 p17
  have cl484 : col 9 = 1 → col 33 = 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl287 a0 hu
    let p1 := fun hu => cl417 hu a2
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl412 p2 hu
    let p4 := fun hu => cl478 hu a1 a2
    let p5 := of_not_ne (fun hu => cl158 p3 hu p4)
    let p6 := fun hu => cl389 hu p5
    let p7 := fun hu => cl394 hu p2
    let p8 := fun hu => cl392 hu a1
    let p9 := of_not_ne (fun hu => cl118 p7 p8 hu)
    let p10 := fun hu => cl387 hu p9
    let p11 := of_not_ne (fun hu => cl110 hu p6 p10)
    let p12 := fun hu => cl241 hu p11
    let p13 := fun hu => cl236 hu a0
    let p14 := fun hu => cl281 a0 hu
    let p15 := fun hu => cl381 hu a2
    let p16 := of_not_ne (fun hu => cl102 hu p14 p15)
    let p17 := fun hu => cl271 hu p16
    let p18 := fun hu => cl278 hu p5
    let p19 := of_not_ne (fun hu => cl34 p17 p18 hu)
    let p20 := fun hu => cl234 hu p19
    cl22 p12 p13 p20
  have cl485 : col 26 = 1 → col 20 ≠ 2 → col 18 ≠ 2 → col 24 ≠ 2 → col 6 = 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl335 hu a0
    let p1 := fun hu => cl356 hu a0
    let p2 := of_not_ne (fun hu => cl82 hu p1 a1)
    let p3 := fun hu => cl202 hu p2
    let p4 := fun hu => cl352 p2 hu
    let p5 := of_not_ne (fun hu => cl459 a4 p4 hu a3)
    let p6 := fun hu => cl296 p5 hu
    let p7 := of_not_ne (fun hu => cl74 hu p6 a2)
    let p8 := fun hu => cl340 p7 hu
    let p9 := fun hu => cl248 a4 hu
    let p10 := of_not_ne (fun hu => cl94 p4 p9 hu)
    let p11 := fun hu => cl372 p10 hu
    let p12 := of_not_ne (fun hu => cl114 p8 hu p11)
    let p13 := fun hu => cl206 hu p12
    let p14 := of_not_ne (fun hu => cl10 p3 p13 hu)
    let p15 := fun hu => cl201 p14 hu
    let p16 := of_not_ne (fun hu => cl70 hu p0 p15)
    let p17 := fun hu => cl178 hu p16
    let p18 := fun hu => cl343 p7 hu
    let p19 := fun hu => cl210 p14 hu
    let p20 := of_not_ne (fun hu => cl142 p18 hu p19)
    let p21 := fun hu => cl185 hu p20
    cl2 p17 p21 a5
  have cl486 : col 23 = 2 → col 35 ≠ 1 → col 2 ≠ 0 → col 18 ≠ 2 → col 24 ≠ 2 → col 6 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl96 hu a0
    let p1 := of_not_ne (fun hu => cl459 a5 p0 hu a4)
    let p2 := fun hu => cl296 p1 hu
    let p3 := of_not_ne (fun hu => cl74 hu p2 a3)
    let p4 := fun hu => cl340 p3 hu
    let p5 := fun hu => cl372 a0 hu
    let p6 := of_not_ne (fun hu => cl114 p4 hu p5)
    let p7 := fun hu => cl206 hu p6
    let p8 := fun hu => cl343 p3 hu
    let p9 := of_not_ne (fun hu => cl142 p8 a1 hu)
    let p10 := fun hu => cl210 hu p9
    cl10 a2 p7 p10
  have cl487 : col 27 ≠ 2 → col 5 ≠ 0 → col 33 = 1 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl484 hu a2 a3
    let p1 := fun hu => cl381 hu a3
    let p2 := fun hu => cl452 hu a1 p0 p1
    let p3 := fun hu => cl481 hu p2 a1 a0
    let p4 := fun hu => cl478 hu a2 a3
    let p5 := of_not_ne (fun hu => cl158 p3 hu p4)
    let p6 := fun hu => cl401 hu p5
    let p7 := fun hu => cl413 hu p5
    let p8 := fun hu => cl417 hu a3
    let p9 := of_not_ne (fun hu => cl146 hu p7 p8)
    let p10 := fun hu => cl286 hu p9
    let p11 := of_not_ne (fun hu => cl38 p10 p0 hu)
    let p12 := fun hu => cl285 p11 hu
    let p13 := of_not_ne (fun hu => cl126 hu p6 p12)
    let p14 := fun hu => cl382 hu p13
    let p15 := of_not_ne (fun hu => cl475 p13 p0 a1 hu)
    let p16 := fun hu => cl306 p15 hu
    let p17 := fun hu => cl389 hu p5
    let p18 := of_not_ne (fun hu => cl110 hu p17 a0)
    let p19 := fun hu => cl253 hu p18
    let p20 := fun hu => cl483 hu p4 a3
    let p21 := of_not_ne (fun hu => cl26 p19 hu p20)
    let p22 := fun hu => cl392 hu a2
    let p23 := of_not_ne (fun hu => cl474 p21 hu a0 p22)
    let p24 := fun hu => cl376 p23 hu
    let p25 := fun hu => cl407 a2 hu
    let p26 := of_not_ne (fun hu => cl150 p24 p25 hu)
    let p27 := fun hu => cl348 hu p26
    let p28 := fun hu => cl385 p18 hu
    let p29 := of_not_ne (fun hu => cl118 p28 p22 hu)
    let p30 := fun hu => cl375 hu p29
    let p31 := fun hu => cl189 hu a3
    let p32 := fun hu => cl485 hu p16 p27 p30 p21 p31
    let p33 := of_not_ne (fun hu => cl106 p14 p32 hu)
    let p34 := fun hu => cl276 hu p33
    let p35 := of_not_ne (fun hu => cl34 hu p2 p34)
    let p36 := fun hu => cl271 p35 hu
    let p37 := of_not_ne (fun hu => cl102 p36 hu p1)
    let p38 := fun hu => cl332 hu p37
    let p39 := fun hu => cl336 hu p33
    let p40 := of_not_ne (fun hu => cl70 hu p38 p39)
    let p41 := fun hu => cl178 hu p40
    let p42 := of_not_ne (fun hu => cl2 p41 hu p31)
    let p43 := fun hu => cl185 p42 hu
    let p44 := fun hu => cl199 hu p40
    let p45 := fun hu => cl248 p21 hu
    let p46 := fun hu => cl486 hu p43 p44 p27 p30 p21
    let p47 := of_not_ne (fun hu => cl94 hu p45 p46)
    let p48 := fun hu => cl352 hu p47
    let p49 := of_not_ne (fun hu => cl82 p48 hu p16)
    let p50 := fun hu => cl203 hu p49
    let p51 := of_not_ne (fun hu => cl10 p44 p50 hu)
    let p52 := fun hu => cl210 p51 hu
    let p53 := of_not_ne (fun hu => cl142 hu p43 p52)
    let p54 := fun hu => cl343 hu p53
    let p55 := fun hu => cl370 p47 hu
    let p56 := fun hu => cl207 p51 hu
    let p57 := of_not_ne (fun hu => cl114 p55 hu p56)
    let p58 := fun hu => cl341 hu p57
    cl74 p54 p58 p27
  have cl488 : col 6 = 1 → col 11 ≠ 1 → col 23 ≠ 2 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl248 a0 hu
    let p1 := of_not_ne (fun hu => cl94 hu p0 a2)
    let p2 := fun hu => cl298 hu p1
    let p3 := fun hu => cl251 a0 hu
    let p4 := of_not_ne (fun hu => cl98 a3 p3 hu)
    let p5 := fun hu => cl303 hu p4
    cl46 p2 a1 p5
  have cl489 : col 6 = 0 → col 23 ≠ 2 → col 26 ≠ 2 → col 31 ≠ 0 → col 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl247 a0 hu
    let p1 := of_not_ne (fun hu => cl94 p0 hu a1)
    let p2 := fun hu => cl353 hu p1
    let p3 := fun hu => cl244 a0 hu
    let p4 := of_not_ne (fun hu => cl50 p3 a4 hu)
    let p5 := fun hu => cl306 p4 hu
    let p6 := of_not_ne (fun hu => cl82 hu p2 p5)
    let p7 := fun hu => cl355 p6 hu
    let p8 := fun hu => cl309 p4 hu
    let p9 := of_not_ne (fun hu => cl126 a3 hu p8)
    let p10 := fun hu => cl383 hu p9
    cl106 p7 p10 a2
  have cl490 : col 23 ≠ 2 → col 18 ≠ 2 → col 26 ≠ 2 → col 31 ≠ 0 → col 24 ≠ 0 → col 12 ≠ 1 → col 6 ≠ 2 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl489 hu a0 a2 a3 a5
    let p1 := of_not_ne (fun hu => cl26 p0 hu a6)
    let p2 := of_not_ne (fun hu => cl488 p1 hu a0 a4)
    let p3 := fun hu => cl296 p2 hu
    let p4 := of_not_ne (fun hu => cl74 hu p3 a1)
    let p5 := fun hu => cl251 p1 hu
    let p6 := of_not_ne (fun hu => cl98 a4 p5 hu)
    let p7 := fun hu => cl378 p6 hu
    let p8 := of_not_ne (fun hu => cl150 hu a7 p7)
    cl346 p4 p8
  have cl491 : col 26 = 0 → col 18 = 1 → col 23 = 2 → col 18 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl296 hu a1
    let p1 := fun hu => cl355 hu a0
    let p2 := fun hu => cl354 hu a2
    let p3 := of_not_ne (fun hu => cl82 p1 hu p2)
    let p4 := fun hu => cl203 hu p3
    let p5 := of_not_ne (fun hu => cl464 a2 p0 hu p4 a3)
    let p6 := fun hu => cl184 hu p5
    let p7 := of_not_ne (fun hu => cl2 p6 hu a4)
    let p8 := fun hu => cl334 hu a0
    let p9 := fun hu => cl341 a1 hu
    let p10 := fun hu => cl372 a2 hu
    let p11 := of_not_ne (fun hu => cl114 hu p9 p10)
    let p12 := fun hu => cl205 hu p11
    let p13 := of_not_ne (fun hu => cl10 p12 p4 hu)
    let p14 := fun hu => cl201 p13 hu
    let p15 := of_not_ne (fun hu => cl70 p8 hu p14)
    cl179 p7 p15
  have cl492 : col 26 = 1 → col 20 ≠ 2 → col 31 ≠ 0 → col 12 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl356 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu p0 a1)
    let p2 := fun hu => cl304 hu p1
    let p3 := fun hu => cl383 a0 hu
    let p4 := of_not_ne (fun hu => cl126 a2 p3 hu)
    let p5 := fun hu => cl309 hu p4
    cl50 p2 a3 p5
  have cl493 : col 18 ≠ 2 → col 26 ≠ 2 → col 31 ≠ 0 → col 24 ≠ 0 → col 12 ≠ 1 → col 6 ≠ 2 → col 37 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl490 hu a0 a1 a2 a3 a4 a5 a6)
    let p1 := fun hu => cl354 hu p0
    let p2 := fun hu => cl492 hu p1 a2 a4
    let p3 := of_not_ne (fun hu => cl106 hu p2 a1)
    let p4 := fun hu => cl491 p3 hu p0 a0 a7
    let p5 := of_not_ne (fun hu => cl74 hu p4 a0)
    let p6 := fun hu => cl343 p5 hu
    let p7 := fun hu => cl355 hu p3
    let p8 := of_not_ne (fun hu => cl82 p7 hu p1)
    let p9 := fun hu => cl203 hu p8
    let p10 := of_not_ne (fun hu => cl464 p0 hu p6 p9 a0)
    let p11 := fun hu => cl302 p10 hu
    let p12 := fun hu => cl346 p5 hu
    let p13 := of_not_ne (fun hu => cl150 p12 a6 hu)
    let p14 := fun hu => cl378 hu p13
    cl98 a3 p11 p14
  have cl494 : col 20 ≠ 2 → col 2 ≠ 0 → col 17 ≠ 1 → col 26 ≠ 2 → col 31 ≠ 0 → col 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl492 hu a0 a4 a5
    let p1 := of_not_ne (fun hu => cl106 hu p0 a3)
    let p2 := fun hu => cl355 hu p1
    let p3 := of_not_ne (fun hu => cl82 p2 hu a0)
    let p4 := fun hu => cl203 hu p3
    let p5 := fun hu => cl334 hu p1
    let p6 := of_not_ne (fun hu => cl70 p5 a2 hu)
    let p7 := fun hu => cl201 hu p6
    cl10 a1 p4 p7
  have cl495 : col 5 ≠ 0 → col 33 = 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl350 hu a1
    let p1 := fun hu => cl392 hu a1
    let p2 := of_not_ne (fun hu => cl487 hu a0 a1 a2)
    let p3 := fun hu => cl387 p2 hu
    let p4 := of_not_ne (fun hu => cl118 hu p1 p3)
    let p5 := fun hu => cl394 p4 hu
    let p6 := fun hu => cl417 hu a2
    let p7 := of_not_ne (fun hu => cl146 p5 hu p6)
    let p8 := fun hu => cl413 p7 hu
    let p9 := fun hu => cl478 hu a1 a2
    let p10 := of_not_ne (fun hu => cl158 hu p8 p9)
    let p11 := fun hu => cl277 hu p10
    let p12 := fun hu => cl484 hu a1 a2
    let p13 := fun hu => cl381 hu a2
    let p14 := fun hu => cl452 hu a0 p12 p13
    let p15 := of_not_ne (fun hu => cl34 p11 p14 hu)
    let p16 := fun hu => cl276 p15 hu
    let p17 := fun hu => cl400 hu p10
    let p18 := fun hu => cl373 hu p4
    let p19 := fun hu => cl243 hu p2
    let p20 := of_not_ne (fun hu => cl22 a0 hu p19)
    let p21 := fun hu => cl239 p20 hu
    let p22 := fun hu => cl483 hu p9 a2
    let p23 := fun hu => cl407 a1 hu
    let p24 := fun hu => cl189 hu a2
    let p25 := of_not_ne (fun hu => cl493 hu p16 p17 p18 p21 p22 p23 p24)
    let p26 := fun hu => cl339 p25 hu
    let p27 := of_not_ne (fun hu => cl78 hu p0 p26)
    let p28 := fun hu => cl181 hu p27
    let p29 := of_not_ne (fun hu => cl2 p28 hu p24)
    let p30 := fun hu => cl185 p29 hu
    let p31 := fun hu => cl345 p25 hu
    let p32 := of_not_ne (fun hu => cl142 hu p30 p31)
    let p33 := fun hu => cl208 hu p32
    let p34 := fun hu => cl179 p29 hu
    let p35 := of_not_ne (fun hu => cl494 hu p33 p34 p16 p17 p21)
    let p36 := fun hu => cl354 p35 hu
    let p37 := fun hu => cl489 hu p36 p16 p17 p21
    let p38 := of_not_ne (fun hu => cl26 p37 hu p22)
    let p39 := fun hu => cl248 p38 hu
    let p40 := of_not_ne (fun hu => cl94 hu p39 p36)
    let p41 := fun hu => cl204 hu p35
    let p42 := of_not_ne (fun hu => cl10 p33 hu p41)
    let p43 := fun hu => cl206 p42 hu
    let p44 := fun hu => cl342 p25 hu
    let p45 := of_not_ne (fun hu => cl114 hu p43 p44)
    cl370 p40 p45
  have cl496 : col 31 ≠ 0 → col 26 ≠ 2 → col 23 ≠ 2 → col 5 = 0 → col 9 ≠ 1 → col 6 ≠ 2 → col 37 ≠ 1 → col 29 ≠ 1 → col 19 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl480 a3 a0 a4 hu)
    let p1 := fun hu => cl306 p0 hu
    let p2 := fun hu => cl53 hu p0
    let p3 := fun hu => cl489 hu a2 a1 a0 p2
    let p4 := of_not_ne (fun hu => cl26 p3 hu a5)
    let p5 := fun hu => cl238 a3 hu
    let p6 := fun hu => cl23 a3 hu
    let p7 := of_not_ne (fun hu => cl466 p4 p5 p6 hu)
    let p8 := fun hu => cl387 p7 hu
    let p9 := of_not_ne (fun hu => cl118 hu a7 p8)
    let p10 := fun hu => cl373 hu p9
    let p11 := of_not_ne (fun hu => cl490 a2 hu a1 a0 p10 p2 a5 a6)
    let p12 := fun hu => cl339 p11 hu
    let p13 := of_not_ne (fun hu => cl78 hu a8 p12)
    let p14 := fun hu => cl181 hu p13
    let p15 := of_not_ne (fun hu => cl2 p14 hu a9)
    let p16 := fun hu => cl179 p15 hu
    let p17 := of_not_ne (fun hu => cl494 p1 hu p16 a1 a0 p2)
    let p18 := fun hu => cl185 p15 hu
    let p19 := fun hu => cl345 p11 hu
    let p20 := of_not_ne (fun hu => cl142 hu p18 p19)
    cl208 p17 p20
  have cl497 : col 39 = 1 → col 27 ≠ 0 → col 29 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl413 hu a0
    let p1 := of_not_ne (fun hu => cl146 hu p0 a3)
    let p2 := fun hu => cl394 hu p1
    let p3 := fun hu => cl389 hu a0
    let p4 := of_not_ne (fun hu => cl110 a1 p3 hu)
    let p5 := fun hu => cl387 p4 hu
    cl118 p2 a2 p5
  have cl498 : col 23 ≠ 2 → col 33 = 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl495 hu a1 a2)
    let p1 := fun hu => cl232 p0 hu
    let p2 := fun hu => cl241 p0 hu
    let p3 := fun hu => cl392 hu a1
    let p4 := fun hu => cl417 hu a2
    let p5 := fun hu => cl497 hu p2 p3 p4
    let p6 := fun hu => cl478 hu a1 a2
    let p7 := of_not_ne (fun hu => cl158 hu p5 p6)
    let p8 := fun hu => cl400 hu p7
    let p9 := fun hu => cl484 hu a1 a2
    let p10 := fun hu => cl483 hu p6 a2
    let p11 := fun hu => cl407 a1 hu
    let p12 := fun hu => cl350 hu a1
    let p13 := fun hu => cl189 hu a2
    let p14 := of_not_ne (fun hu => cl496 p8 hu a0 p0 p9 p10 p11 p3 p12 p13)
    let p15 := fun hu => cl276 hu p14
    let p16 := of_not_ne (fun hu => cl34 p1 hu p15)
    let p17 := fun hu => cl272 p16 hu
    let p18 := fun hu => cl381 hu a2
    let p19 := of_not_ne (fun hu => cl102 hu p17 p18)
    let p20 := fun hu => cl331 hu p19
    let p21 := fun hu => cl336 hu p14
    let p22 := of_not_ne (fun hu => cl70 p20 hu p21)
    let p23 := fun hu => cl179 hu p22
    let p24 := of_not_ne (fun hu => cl2 hu p23 p13)
    let p25 := fun hu => cl184 p24 hu
    let p26 := fun hu => cl200 hu p22
    let p27 := of_not_ne (fun hu => cl480 p0 p8 p9 hu)
    let p28 := fun hu => cl306 p27 hu
    let p29 := fun hu => cl181 p24 hu
    let p30 := of_not_ne (fun hu => cl78 p29 p12 hu)
    let p31 := fun hu => cl339 hu p30
    let p32 := fun hu => cl465 hu p25 p26 p28 p31
    let p33 := of_not_ne (fun hu => cl94 hu p32 a0)
    let p34 := fun hu => cl247 hu p33
    let p35 := of_not_ne (fun hu => cl26 p34 hu p10)
    let p36 := fun hu => cl238 p0 hu
    let p37 := fun hu => cl23 p0 hu
    let p38 := of_not_ne (fun hu => cl466 p35 p36 p37 hu)
    let p39 := fun hu => cl387 p38 hu
    let p40 := of_not_ne (fun hu => cl118 hu p3 p39)
    let p41 := fun hu => cl373 hu p40
    let p42 := of_not_ne (fun hu => cl488 p35 hu a0 p41)
    let p43 := fun hu => cl296 p42 hu
    let p44 := of_not_ne (fun hu => cl74 hu p43 p31)
    let p45 := fun hu => cl251 p35 hu
    let p46 := of_not_ne (fun hu => cl98 p41 p45 hu)
    let p47 := fun hu => cl378 p46 hu
    let p48 := of_not_ne (fun hu => cl150 hu p11 p47)
    cl346 p44 p48
  have cl499 : col 17 = 1 → col 24 ≠ 0 → col 23 = 2 → col 37 ≠ 1 → col 19 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl179 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu p0 a5)
    let p2 := fun hu => cl184 p1 hu
    let p3 := fun hu => cl200 hu a0
    let p4 := fun hu => cl181 p1 hu
    let p5 := of_not_ne (fun hu => cl78 p4 a4 hu)
    let p6 := fun hu => cl339 hu p5
    let p7 := of_not_ne (fun hu => cl464 a2 hu p2 p3 p6)
    let p8 := fun hu => cl296 p7 hu
    let p9 := of_not_ne (fun hu => cl74 hu p8 p6)
    let p10 := fun hu => cl346 p9 hu
    let p11 := fun hu => cl302 p7 hu
    let p12 := of_not_ne (fun hu => cl98 a1 p11 hu)
    let p13 := fun hu => cl378 p12 hu
    cl150 p10 a3 p13
  have cl500 : col 0 = 0 → col 17 ≠ 1 → col 24 ≠ 0 → col 12 ≠ 1 → col 31 ≠ 0 → col 6 ≠ 2 → col 37 ≠ 1 → col 19 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl181 a0 hu
    let p1 := of_not_ne (fun hu => cl78 p0 a7 hu)
    let p2 := fun hu => cl339 hu p1
    let p3 := fun hu => cl178 a0 hu
    let p4 := of_not_ne (fun hu => cl70 p3 a1 hu)
    let p5 := fun hu => cl336 p4 hu
    cl493 p2 p5 a4 a2 a3 a5 a6 a8
  have cl501 : col 35 = 2 → col 24 ≠ 0 → col 33 = 1 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl498 hu a2 a3)
    let p1 := fun hu => cl407 a2 hu
    let p2 := fun hu => cl350 hu a2
    let p3 := fun hu => cl186 hu a0
    let p4 := fun hu => cl499 hu a1 p0 p1 p2 p3
    let p5 := fun hu => cl345 hu a0
    let p6 := of_not_ne (fun hu => cl495 hu a2 a3)
    let p7 := fun hu => cl241 p6 hu
    let p8 := fun hu => cl392 hu a2
    let p9 := fun hu => cl417 hu a3
    let p10 := fun hu => cl497 hu p7 p8 p9
    let p11 := fun hu => cl478 hu a2 a3
    let p12 := of_not_ne (fun hu => cl158 hu p10 p11)
    let p13 := fun hu => cl400 hu p12
    let p14 := fun hu => cl484 hu a2 a3
    let p15 := of_not_ne (fun hu => cl480 p6 p13 p14 hu)
    let p16 := fun hu => cl53 hu p15
    let p17 := fun hu => cl483 hu p11 a3
    let p18 := of_not_ne (fun hu => cl493 p5 hu p13 a1 p16 p17 p1 p3)
    let p19 := fun hu => cl336 hu p18
    let p20 := of_not_ne (fun hu => cl70 hu p4 p19)
    let p21 := fun hu => cl23 p6 hu
    let p22 := fun hu => cl210 hu a0
    let p23 := fun hu => cl276 hu p18
    let p24 := fun hu => cl449 hu p18 p21 p16 p22 p23
    let p25 := fun hu => cl381 hu a3
    let p26 := of_not_ne (fun hu => cl102 hu p24 p25)
    cl331 p20 p26
  have cl502 : col 24 ≠ 0 → col 33 = 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl498 hu a1 a2)
    let p1 := fun hu => cl407 a1 hu
    let p2 := fun hu => cl350 hu a1
    let p3 := fun hu => cl189 hu a2
    let p4 := fun hu => cl499 hu a0 p0 p1 p2 p3
    let p5 := fun hu => cl354 hu p0
    let p6 := of_not_ne (fun hu => cl495 hu a1 a2)
    let p7 := fun hu => cl241 p6 hu
    let p8 := fun hu => cl392 hu a1
    let p9 := fun hu => cl417 hu a2
    let p10 := fun hu => cl497 hu p7 p8 p9
    let p11 := fun hu => cl478 hu a1 a2
    let p12 := of_not_ne (fun hu => cl158 hu p10 p11)
    let p13 := fun hu => cl400 hu p12
    let p14 := fun hu => cl484 hu a1 a2
    let p15 := of_not_ne (fun hu => cl480 p6 p13 p14 hu)
    let p16 := fun hu => cl53 hu p15
    let p17 := fun hu => cl483 hu p11 a2
    let p18 := fun hu => cl500 hu p4 a0 p16 p13 p17 p1 p2 p3
    let p19 := of_not_ne (fun hu => cl2 p18 hu p3)
    let p20 := fun hu => cl185 p19 hu
    let p21 := fun hu => cl501 hu a0 a1 a2
    let p22 := of_not_ne (fun hu => cl142 hu p20 p21)
    let p23 := fun hu => cl208 hu p22
    let p24 := of_not_ne (fun hu => cl494 p5 p23 p4 hu p13 p16)
    let p25 := fun hu => cl336 hu p24
    let p26 := of_not_ne (fun hu => cl70 hu p4 p25)
    let p27 := fun hu => cl331 p26 hu
    let p28 := fun hu => cl232 p6 hu
    let p29 := fun hu => cl276 hu p24
    let p30 := of_not_ne (fun hu => cl34 p28 hu p29)
    let p31 := fun hu => cl272 p30 hu
    let p32 := fun hu => cl381 hu a2
    cl102 p27 p31 p32
  have cl503 : col 33 = 1 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl502 hu a0 a1)
    let p1 := fun hu => cl250 hu p0
    let p2 := fun hu => cl478 hu a0 a1
    let p3 := fun hu => cl483 hu p2 a1
    let p4 := of_not_ne (fun hu => cl26 p1 hu p3)
    let p5 := of_not_ne (fun hu => cl495 hu a0 a1)
    let p6 := fun hu => cl238 p5 hu
    let p7 := fun hu => cl23 p5 hu
    let p8 := fun hu => cl373 p0 hu
    let p9 := fun hu => cl392 hu a0
    let p10 := of_not_ne (fun hu => cl118 p8 p9 hu)
    let p11 := fun hu => cl387 hu p10
    cl466 p4 p6 p7 p11
  have cl504 : col 27 ≠ 2 → col 39 ≠ 2 → col 5 ≠ 1 → col 6 = 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl254 a3 hu
    let p1 := of_not_ne (fun hu => cl110 hu p0 a0)
    let p2 := fun hu => cl388 p1 hu
    let p3 := of_not_ne (fun hu => cl158 p2 hu a1)
    let p4 := fun hu => cl413 hu p3
    let p5 := fun hu => cl417 hu a4
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl286 hu p6
    let p8 := of_not_ne (fun hu => cl466 a3 hu a2 a0)
    let p9 := fun hu => cl238 hu p8
    let p10 := of_not_ne (fun hu => cl22 p9 a2 hu)
    let p11 := fun hu => cl237 p10 hu
    let p12 := of_not_ne (fun hu => cl38 p7 hu p11)
    let p13 := fun hu => cl278 hu p3
    let p14 := fun hu => cl234 p10 hu
    let p15 := of_not_ne (fun hu => cl34 hu p13 p14)
    let p16 := fun hu => cl271 p15 hu
    let p17 := fun hu => cl381 hu a4
    let p18 := of_not_ne (fun hu => cl102 p16 hu p17)
    cl281 p12 p18
  have cl505 : col 39 ≠ 2 → col 5 ≠ 1 → col 19 ≠ 0 → col 6 = 1 → col 24 ≠ 2 → col 29 ≠ 0 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl504 hu a0 a1 a3 a6)
    let p1 := fun hu => cl387 p0 hu
    let p2 := of_not_ne (fun hu => cl118 a5 hu p1)
    let p3 := fun hu => cl395 p2 hu
    let p4 := fun hu => cl417 hu a6
    let p5 := of_not_ne (fun hu => cl146 hu p3 p4)
    let p6 := fun hu => cl412 p5 hu
    let p7 := of_not_ne (fun hu => cl158 p6 hu a0)
    let p8 := fun hu => cl401 hu p7
    let p9 := fun hu => cl243 hu p0
    let p10 := of_not_ne (fun hu => cl22 hu a1 p9)
    let p11 := fun hu => cl238 p10 hu
    let p12 := fun hu => cl245 a3 hu
    let p13 := of_not_ne (fun hu => cl50 p11 p12 hu)
    let p14 := fun hu => cl309 p13 hu
    let p15 := of_not_ne (fun hu => cl126 hu p8 p14)
    let p16 := fun hu => cl382 hu p15
    let p17 := fun hu => cl232 p10 hu
    let p18 := fun hu => cl278 hu p7
    let p19 := of_not_ne (fun hu => cl34 p17 p18 hu)
    let p20 := fun hu => cl276 p19 hu
    let p21 := of_not_ne (fun hu => cl106 p16 hu p20)
    let p22 := fun hu => cl356 hu p21
    let p23 := fun hu => cl306 p13 hu
    let p24 := of_not_ne (fun hu => cl82 hu p22 p23)
    let p25 := fun hu => cl202 hu p24
    let p26 := fun hu => cl189 hu a6
    let p27 := of_not_ne (fun hu => cl485 p21 p23 hu a4 a3 p26)
    let p28 := fun hu => cl339 p27 hu
    let p29 := of_not_ne (fun hu => cl78 a2 hu p28)
    let p30 := fun hu => cl182 hu p29
    let p31 := of_not_ne (fun hu => cl2 hu p30 p26)
    let p32 := fun hu => cl184 p31 hu
    let p33 := fun hu => cl345 p27 hu
    let p34 := of_not_ne (fun hu => cl142 p32 hu p33)
    let p35 := fun hu => cl209 hu p34
    let p36 := fun hu => cl178 p31 hu
    let p37 := fun hu => cl335 hu p21
    let p38 := of_not_ne (fun hu => cl70 p36 p37 hu)
    let p39 := fun hu => cl201 hu p38
    cl10 p25 p35 p39
  have cl506 : col 5 ≠ 1 → col 19 ≠ 0 → col 6 = 1 → col 24 = 0 → col 29 ≠ 0 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl100 a3 hu
    let p1 := of_not_ne (fun hu => cl505 hu a0 a1 a2 p0 a4 a5)
    let p2 := fun hu => cl390 hu p1
    let p3 := of_not_ne (fun hu => cl466 a2 hu a0 p2)
    let p4 := fun hu => cl238 hu p3
    let p5 := fun hu => cl307 p3 hu
    let p6 := fun hu => cl402 hu p1
    let p7 := of_not_ne (fun hu => cl126 p5 hu p6)
    let p8 := fun hu => cl284 hu p7
    let p9 := fun hu => cl381 hu a5
    let p10 := fun hu => cl452 hu p4 p8 p9
    let p11 := fun hu => cl279 hu p1
    let p12 := of_not_ne (fun hu => cl34 hu p10 p11)
    let p13 := fun hu => cl271 p12 hu
    let p14 := of_not_ne (fun hu => cl102 p13 hu p9)
    let p15 := fun hu => cl332 hu p14
    let p16 := fun hu => cl274 p12 hu
    let p17 := fun hu => cl383 hu p7
    let p18 := of_not_ne (fun hu => cl106 p16 p17 hu)
    let p19 := fun hu => cl336 hu p18
    let p20 := of_not_ne (fun hu => cl70 hu p15 p19)
    let p21 := fun hu => cl178 hu p20
    let p22 := fun hu => cl189 hu a5
    let p23 := of_not_ne (fun hu => cl2 p21 hu p22)
    let p24 := fun hu => cl185 p23 hu
    let p25 := fun hu => cl245 a2 hu
    let p26 := of_not_ne (fun hu => cl449 p14 p18 a0 p25 hu p11)
    let p27 := fun hu => cl210 p26 hu
    let p28 := of_not_ne (fun hu => cl142 hu p24 p27)
    let p29 := fun hu => cl343 hu p28
    let p30 := fun hu => cl376 a3 hu
    let p31 := fun hu => cl468 hu p1 a5
    let p32 := of_not_ne (fun hu => cl150 p30 hu p31)
    let p33 := fun hu => cl347 hu p32
    let p34 := fun hu => cl182 p23 hu
    let p35 := of_not_ne (fun hu => cl78 a1 p34 hu)
    let p36 := fun hu => cl339 hu p35
    cl74 p29 p33 p36
  have cl507 : col 12 = 0 → col 17 ≠ 1 → col 18 ≠ 1 → col 26 ≠ 0 → col 31 ≠ 2 → col 19 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl307 a0 hu
    let p1 := of_not_ne (fun hu => cl126 p0 hu a4)
    let p2 := fun hu => cl383 hu p1
    let p3 := of_not_ne (fun hu => cl106 a3 p2 hu)
    let p4 := fun hu => cl336 hu p3
    let p5 := of_not_ne (fun hu => cl70 hu a1 p4)
    let p6 := fun hu => cl178 hu p5
    let p7 := of_not_ne (fun hu => cl2 p6 hu a6)
    let p8 := fun hu => cl185 p7 hu
    let p9 := fun hu => cl199 hu p5
    let p10 := fun hu => cl304 a0 hu
    let p11 := fun hu => cl357 hu p3
    let p12 := of_not_ne (fun hu => cl82 p10 hu p11)
    let p13 := fun hu => cl203 hu p12
    let p14 := of_not_ne (fun hu => cl10 p9 p13 hu)
    let p15 := fun hu => cl210 p14 hu
    let p16 := of_not_ne (fun hu => cl142 hu p8 p15)
    let p17 := fun hu => cl343 hu p16
    let p18 := fun hu => cl182 p7 hu
    let p19 := of_not_ne (fun hu => cl78 a5 p18 hu)
    let p20 := fun hu => cl339 hu p19
    cl74 p17 a2 p20
  have cl508 : col 17 = 0 → col 20 ≠ 2 → col 18 ≠ 1 → col 19 ≠ 0 → col 6 = 1 → col 24 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl199 hu a0
    let p1 := fun hu => cl248 a4 hu
    let p2 := fun hu => cl178 hu a0
    let p3 := of_not_ne (fun hu => cl2 p2 hu a6)
    let p4 := fun hu => cl185 p3 hu
    let p5 := fun hu => cl182 p3 hu
    let p6 := of_not_ne (fun hu => cl78 a3 p5 hu)
    let p7 := fun hu => cl339 hu p6
    let p8 := fun hu => cl486 hu p4 p0 p7 a5 a4
    let p9 := of_not_ne (fun hu => cl94 hu p1 p8)
    let p10 := fun hu => cl352 hu p9
    let p11 := of_not_ne (fun hu => cl82 p10 hu a1)
    let p12 := fun hu => cl203 hu p11
    let p13 := of_not_ne (fun hu => cl74 hu a2 p7)
    let p14 := fun hu => cl343 p13 hu
    let p15 := of_not_ne (fun hu => cl142 p14 p4 hu)
    let p16 := fun hu => cl210 hu p15
    cl10 p0 p12 p16
  have cl509 : col 39 = 2 → col 8 ≠ 1 → col 19 ≠ 0 → col 6 = 1 → col 24 = 0 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl279 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu a1 p0)
    let p2 := fun hu => cl274 p1 hu
    let p3 := fun hu => cl271 p1 hu
    let p4 := fun hu => cl381 hu a5
    let p5 := of_not_ne (fun hu => cl102 p3 hu p4)
    let p6 := fun hu => cl332 hu p5
    let p7 := fun hu => cl376 a4 hu
    let p8 := fun hu => cl468 hu a0 a5
    let p9 := of_not_ne (fun hu => cl150 p7 hu p8)
    let p10 := fun hu => cl347 hu p9
    let p11 := fun hu => cl402 hu a0
    let p12 := fun hu => cl189 hu a5
    let p13 := fun hu => cl507 hu p6 p10 p2 p11 a2 p12
    let p14 := fun hu => cl245 a3 hu
    let p15 := of_not_ne (fun hu => cl50 p13 p14 hu)
    let p16 := fun hu => cl306 p15 hu
    let p17 := fun hu => cl100 a4 hu
    let p18 := fun hu => cl508 hu p16 p10 a2 a3 p17 p12
    let p19 := of_not_ne (fun hu => cl70 p18 p6 hu)
    let p20 := fun hu => cl336 p19 hu
    let p21 := of_not_ne (fun hu => cl106 p2 hu p20)
    let p22 := of_not_ne (fun hu => cl485 p21 p16 hu p17 a3 p12)
    let p23 := fun hu => cl339 p22 hu
    let p24 := of_not_ne (fun hu => cl78 a2 hu p23)
    let p25 := fun hu => cl182 hu p24
    let p26 := of_not_ne (fun hu => cl2 hu p25 p12)
    let p27 := fun hu => cl356 hu p21
    let p28 := of_not_ne (fun hu => cl82 hu p27 p16)
    let p29 := fun hu => cl202 hu p28
    let p30 := fun hu => cl201 hu p19
    let p31 := of_not_ne (fun hu => cl10 p29 hu p30)
    let p32 := fun hu => cl209 p31 hu
    let p33 := fun hu => cl345 p22 hu
    let p34 := of_not_ne (fun hu => cl142 hu p32 p33)
    cl184 p26 p34
  have cl510 : col 8 = 0 → col 31 ≠ 0 → col 26 ≠ 2 → col 39 ≠ 2 → col 9 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl277 a0 hu
    let p1 := of_not_ne (fun hu => cl158 p0 hu a3)
    let p2 := fun hu => cl413 hu p1
    let p3 := of_not_ne (fun hu => cl146 hu p2 a5)
    let p4 := fun hu => cl286 hu p3
    let p5 := fun hu => cl274 a0 hu
    let p6 := of_not_ne (fun hu => cl106 p5 hu a2)
    let p7 := fun hu => cl383 p6 hu
    let p8 := of_not_ne (fun hu => cl126 a1 p7 hu)
    let p9 := fun hu => cl285 hu p8
    cl38 p4 a4 p9
  have cl511 : col 36 = 1 → col 39 ≠ 2 → col 8 ≠ 1 → col 5 ≠ 0 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl413 a0 hu
    let p1 := of_not_ne (fun hu => cl158 hu p0 a1)
    let p2 := fun hu => cl395 hu a0
    let p3 := of_not_ne (fun hu => cl118 a4 p2 hu)
    let p4 := fun hu => cl387 hu p3
    cl481 p1 a2 a3 p4
  have cl512 : col 26 = 1 → col 17 ≠ 0 → col 20 ≠ 2 → col 19 ≠ 0 → col 6 = 1 → col 24 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl485 a0 a2 hu a5 a4 a6)
    let p1 := fun hu => cl339 p0 hu
    let p2 := of_not_ne (fun hu => cl78 a3 hu p1)
    let p3 := fun hu => cl182 hu p2
    let p4 := of_not_ne (fun hu => cl2 hu p3 a6)
    let p5 := fun hu => cl356 hu a0
    let p6 := of_not_ne (fun hu => cl82 hu p5 a2)
    let p7 := fun hu => cl202 hu p6
    let p8 := fun hu => cl335 hu a0
    let p9 := of_not_ne (fun hu => cl70 a1 p8 hu)
    let p10 := fun hu => cl201 hu p9
    let p11 := of_not_ne (fun hu => cl10 p7 hu p10)
    let p12 := fun hu => cl209 p11 hu
    let p13 := fun hu => cl345 p0 hu
    let p14 := of_not_ne (fun hu => cl142 hu p12 p13)
    cl184 p4 p14
  have cl513 : col 17 ≠ 0 → col 20 ≠ 2 → col 26 ≠ 0 → col 8 ≠ 1 → col 19 ≠ 0 → col 6 = 1 → col 24 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl189 hu a7
    let p1 := fun hu => cl512 hu a0 a1 a4 a5 a6 p0
    let p2 := of_not_ne (fun hu => cl106 a2 p1 hu)
    let p3 := fun hu => cl276 hu p2
    let p4 := of_not_ne (fun hu => cl34 hu a3 p3)
    let p5 := fun hu => cl271 p4 hu
    let p6 := fun hu => cl336 hu p2
    let p7 := of_not_ne (fun hu => cl70 a0 hu p6)
    let p8 := fun hu => cl332 p7 hu
    let p9 := fun hu => cl381 hu a7
    cl102 p5 p8 p9
  have cl514 : col 19 ≠ 0 → col 6 = 1 → col 24 = 0 → col 29 ≠ 0 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl506 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl233 p0 hu
    let p2 := fun hu => cl509 hu p1 a0 a1 a2 a4
    let p3 := fun hu => cl23 hu p0
    let p4 := fun hu => cl511 hu p2 p1 p3 a3
    let p5 := fun hu => cl417 hu a4
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl412 p6 hu
    let p8 := of_not_ne (fun hu => cl158 p7 hu p2)
    let p9 := fun hu => cl401 hu p8
    let p10 := fun hu => cl286 hu p6
    let p11 := fun hu => cl236 p0 hu
    let p12 := of_not_ne (fun hu => cl38 p10 p11 hu)
    let p13 := fun hu => cl285 p12 hu
    let p14 := of_not_ne (fun hu => cl126 hu p9 p13)
    let p15 := of_not_ne (fun hu => cl475 p14 p11 p3 hu)
    let p16 := fun hu => cl306 p15 hu
    let p17 := fun hu => cl382 hu p14
    let p18 := fun hu => cl100 a2 hu
    let p19 := of_not_ne (fun hu => cl513 hu p16 p17 p1 a0 a1 p18 a4)
    let p20 := fun hu => cl199 hu p19
    let p21 := fun hu => cl189 hu a4
    let p22 := of_not_ne (fun hu => cl508 p19 p16 hu a0 a1 p18 p21)
    let p23 := fun hu => cl296 hu p22
    let p24 := of_not_ne (fun hu => cl459 a1 hu p23 p18)
    let p25 := fun hu => cl352 hu p24
    let p26 := of_not_ne (fun hu => cl82 p25 hu p16)
    let p27 := fun hu => cl203 hu p26
    let p28 := fun hu => cl370 p24 hu
    let p29 := fun hu => cl341 p22 hu
    let p30 := of_not_ne (fun hu => cl114 p28 p29 hu)
    let p31 := fun hu => cl207 hu p30
    cl10 p20 p27 p31
  have cl515 : col 38 = 1 → col 22 ≠ 2 → col 1 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl419 a0 hu
    let p1 := fun hu => cl447 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl364 hu p2
    let p4 := of_not_ne (fun hu => cl90 p3 hu a1)
    let p5 := fun hu => cl326 hu p4
    let p6 := fun hu => cl436 hu
    let p7 := of_not_ne (fun hu => cl66 hu p5 p6)
    let p8 := fun hu => cl328 p7 hu
    let p9 := fun hu => cl398 hu a0
    let p10 := fun hu => cl191 hu p4
    let p11 := of_not_ne (fun hu => cl6 a2 p10 hu)
    let p12 := fun hu => cl195 p11 hu
    cl122 p8 p9 p12
  have cl516 : col 17 = 0 → col 26 ≠ 0 → col 18 ≠ 1 → col 31 ≠ 2 → col 8 ≠ 2 → col 12 ≠ 2 → col 19 ≠ 0 → col 25 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl71 a0 hu
    let p1 := fun hu => cl507 hu p0 a2 a1 a3 a6 a8
    let p2 := of_not_ne (fun hu => cl50 p1 hu a5)
    let p3 := fun hu => cl308 p2 hu
    let p4 := of_not_ne (fun hu => cl126 hu p3 a3)
    let p5 := fun hu => cl331 a0 hu
    let p6 := of_not_ne (fun hu => cl102 p5 hu a7)
    let p7 := fun hu => cl281 hu p6
    let p8 := fun hu => cl272 hu p6
    let p9 := of_not_ne (fun hu => cl34 hu p8 a4)
    let p10 := fun hu => cl232 hu p9
    cl475 p4 p7 p10 a5
  have cl517 : col 8 = 0 → col 26 ≠ 0 → col 18 ≠ 1 → col 31 ≠ 2 → col 12 ≠ 2 → col 19 ≠ 0 → col 25 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl271 a0 hu
    let p1 := of_not_ne (fun hu => cl102 p0 hu a6)
    let p2 := fun hu => cl332 hu p1
    let p3 := fun hu => cl507 hu p2 a2 a1 a3 a5 a7
    let p4 := of_not_ne (fun hu => cl50 p3 hu a4)
    let p5 := fun hu => cl281 hu p1
    let p6 := fun hu => cl232 hu a0
    let p7 := fun hu => cl475 hu p5 p6 a4
    let p8 := of_not_ne (fun hu => cl126 p7 hu a3)
    cl308 p4 p8
  have cl518 : col 31 ≠ 0 → col 8 = 1 → col 31 ≠ 2 → col 12 ≠ 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl126 a0 hu a2)
    let p1 := fun hu => cl284 hu p0
    let p2 := of_not_ne (fun hu => cl452 a1 hu p1 a4)
    cl480 p2 a0 p1 a3
  have cl519 : col 26 ≠ 0 → col 18 ≠ 1 → col 31 ≠ 2 → col 8 ≠ 2 → col 6 = 2 → col 11 ≠ 0 → col 19 ≠ 0 → col 25 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl246 a4 hu
    let p1 := fun hu => cl517 hu a0 a1 a2 p0 a6 a7 a8
    let p2 := of_not_ne (fun hu => cl34 p1 hu a3)
    let p3 := of_not_ne (fun hu => cl518 hu p2 a2 p0 a7)
    let p4 := fun hu => cl307 hu p3
    let p5 := fun hu => cl275 p2 hu
    let p6 := of_not_ne (fun hu => cl106 a0 p5 hu)
    let p7 := fun hu => cl357 hu p6
    let p8 := of_not_ne (fun hu => cl462 a4 hu p4 p7)
    let p9 := fun hu => cl516 hu a0 a1 a2 a3 p0 a6 a7 a8
    let p10 := fun hu => cl336 hu p6
    let p11 := of_not_ne (fun hu => cl70 p9 hu p10)
    let p12 := fun hu => cl179 hu p11
    let p13 := of_not_ne (fun hu => cl2 hu p12 a8)
    let p14 := fun hu => cl184 p13 hu
    let p15 := fun hu => cl200 hu p11
    let p16 := fun hu => cl299 hu p8
    let p17 := of_not_ne (fun hu => cl46 a5 p16 hu)
    let p18 := fun hu => cl297 p17 hu
    cl465 p8 p14 p15 p7 p18
  have cl520 : col 24 = 0 → col 29 ≠ 0 → col 19 ≠ 0 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl376 a0 hu
    let p1 := fun hu => cl250 hu a0
    let p2 := fun hu => cl514 a2 hu a0 a1 a3
    let p3 := of_not_ne (fun hu => cl26 p1 p2 hu)
    let p4 := of_not_ne (fun hu => cl483 p3 hu a3)
    let p5 := fun hu => cl468 hu p4 a3
    let p6 := of_not_ne (fun hu => cl150 p0 hu p5)
    let p7 := fun hu => cl347 hu p6
    let p8 := fun hu => cl402 hu p4
    let p9 := fun hu => cl279 hu p4
    let p10 := fun hu => cl301 hu a0
    let p11 := fun hu => cl381 hu a3
    let p12 := fun hu => cl189 hu a3
    let p13 := of_not_ne (fun hu => cl519 hu p7 p8 p9 p3 p10 a2 p11 p12)
    let p14 := fun hu => cl274 hu p13
    let p15 := fun hu => cl382 p13 hu
    let p16 := fun hu => cl246 p3 hu
    let p17 := fun hu => cl518 p15 hu p8 p16 p11
    cl34 p14 p17 p9
  have cl521 : col 6 = 2 → col 24 ≠ 0 → col 37 ≠ 0 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl252 a0 hu
    let p1 := of_not_ne (fun hu => cl98 a1 hu p0)
    let p2 := fun hu => cl377 p1 hu
    let p3 := of_not_ne (fun hu => cl483 a0 hu a3)
    let p4 := fun hu => cl468 hu p3 a3
    cl150 a2 p2 p4
  have cl522 : col 39 = 2 → col 12 ≠ 2 → col 29 ≠ 0 → col 37 ≠ 0 → col 19 ≠ 0 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl520 hu a2 a4 a5
    let p1 := fun hu => cl468 hu a0 a5
    let p2 := of_not_ne (fun hu => cl150 a3 hu p1)
    let p3 := fun hu => cl377 hu p2
    let p4 := of_not_ne (fun hu => cl98 p0 p3 hu)
    let p5 := fun hu => cl375 p4 hu
    let p6 := of_not_ne (fun hu => cl118 a2 hu p5)
    let p7 := fun hu => cl386 hu p6
    let p8 := fun hu => cl390 hu a0
    let p9 := of_not_ne (fun hu => cl110 hu p7 p8)
    let p10 := fun hu => cl253 hu p9
    let p11 := fun hu => cl521 hu p0 a3 a5
    let p12 := of_not_ne (fun hu => cl26 p10 hu p11)
    let p13 := fun hu => cl245 p12 hu
    let p14 := of_not_ne (fun hu => cl50 hu p13 a1)
    let p15 := fun hu => cl307 p14 hu
    let p16 := fun hu => cl402 hu a0
    let p17 := fun hu => cl381 hu a5
    let p18 := fun hu => cl518 p15 hu p16 a1 p17
    let p19 := fun hu => cl279 hu a0
    let p20 := of_not_ne (fun hu => cl34 hu p18 p19)
    let p21 := fun hu => cl274 p20 hu
    let p22 := fun hu => cl347 hu p2
    let p23 := fun hu => cl189 hu a5
    cl517 p20 p21 p22 p16 a1 a4 p17 p23
  have cl523 : col 23 = 2 → col 2 ≠ 2 → col 20 ≠ 1 → col 18 ≠ 1 → col 19 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl354 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu a2 p0)
    let p2 := fun hu => cl202 hu p1
    let p3 := of_not_ne (fun hu => cl10 p2 hu a1)
    let p4 := fun hu => cl209 p3 hu
    let p5 := fun hu => cl206 p3 hu
    let p6 := fun hu => cl372 a0 hu
    let p7 := of_not_ne (fun hu => cl114 hu p5 p6)
    let p8 := fun hu => cl340 hu p7
    let p9 := of_not_ne (fun hu => cl74 p8 a3 hu)
    let p10 := fun hu => cl345 p9 hu
    let p11 := of_not_ne (fun hu => cl142 hu p4 p10)
    let p12 := fun hu => cl184 hu p11
    let p13 := fun hu => cl339 p9 hu
    let p14 := of_not_ne (fun hu => cl78 a4 hu p13)
    let p15 := fun hu => cl182 hu p14
    cl2 p12 p15 a5
  have cl524 : col 2 ≠ 2 → col 23 ≠ 0 → col 20 ≠ 1 → col 11 ≠ 2 → col 18 ≠ 1 → col 19 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl523 hu a0 a2 a4 a5 a6
    let p1 := of_not_ne (fun hu => cl94 a1 hu p0)
    let p2 := fun hu => cl299 hu p1
    let p3 := of_not_ne (fun hu => cl46 hu p2 a3)
    let p4 := fun hu => cl295 p3 hu
    let p5 := of_not_ne (fun hu => cl74 p4 a4 hu)
    let p6 := fun hu => cl339 p5 hu
    let p7 := of_not_ne (fun hu => cl78 a5 hu p6)
    let p8 := fun hu => cl182 hu p7
    let p9 := of_not_ne (fun hu => cl2 hu p8 a6)
    let p10 := fun hu => cl184 p9 hu
    let p11 := fun hu => cl371 p1 hu
    let p12 := fun hu => cl342 p5 hu
    let p13 := of_not_ne (fun hu => cl114 hu p11 p12)
    let p14 := fun hu => cl205 hu p13
    let p15 := of_not_ne (fun hu => cl10 p14 hu a0)
    let p16 := fun hu => cl209 p15 hu
    let p17 := fun hu => cl345 p5 hu
    cl142 p10 p16 p17
  have cl525 : col 31 = 2 → col 8 ≠ 1 → col 9 ≠ 0 → col 11 ≠ 2 → col 18 ≠ 1 → col 12 ≠ 2 → col 6 ≠ 2 → col 19 ≠ 0 → col 25 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl285 hu a0
    let p1 := of_not_ne (fun hu => cl38 a2 hu p0)
    let p2 := fun hu => cl236 hu p1
    let p3 := fun hu => cl281 p1 hu
    let p4 := of_not_ne (fun hu => cl102 hu p3 a8)
    let p5 := fun hu => cl271 hu p4
    let p6 := of_not_ne (fun hu => cl34 p5 a1 hu)
    let p7 := fun hu => cl234 hu p6
    let p8 := of_not_ne (fun hu => cl22 hu p2 p7)
    let p9 := fun hu => cl238 p8 hu
    let p10 := of_not_ne (fun hu => cl50 p9 hu a5)
    let p11 := fun hu => cl305 p10 hu
    let p12 := fun hu => cl245 hu p10
    let p13 := of_not_ne (fun hu => cl26 hu p12 a6)
    let p14 := fun hu => cl247 p13 hu
    let p15 := of_not_ne (fun hu => cl524 hu p14 p11 a3 a4 a7 a9)
    let p16 := fun hu => cl204 p15 hu
    let p17 := of_not_ne (fun hu => cl82 hu p11 p16)
    let p18 := fun hu => cl355 p17 hu
    let p19 := fun hu => cl331 hu p4
    let p20 := fun hu => cl201 p15 hu
    let p21 := of_not_ne (fun hu => cl70 p19 hu p20)
    let p22 := fun hu => cl335 p21 hu
    let p23 := fun hu => cl384 hu a0
    cl106 p18 p22 p23
  have cl526 : col 37 = 1 → col 39 ≠ 2 → col 12 ≠ 2 → col 6 ≠ 2 → col 24 ≠ 0 → col 29 ≠ 0 → col 19 ≠ 0 → col 36 ≠ 2 → col 25 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl377 hu a0
    let p1 := of_not_ne (fun hu => cl98 a4 p0 hu)
    let p2 := fun hu => cl375 p1 hu
    let p3 := of_not_ne (fun hu => cl118 a5 hu p2)
    let p4 := fun hu => cl395 p3 hu
    let p5 := of_not_ne (fun hu => cl146 hu p4 a7)
    let p6 := fun hu => cl412 p5 hu
    let p7 := of_not_ne (fun hu => cl158 p6 hu a1)
    let p8 := fun hu => cl401 hu p7
    let p9 := fun hu => cl278 hu p7
    let p10 := fun hu => cl286 hu p5
    let p11 := fun hu => cl303 hu p1
    let p12 := fun hu => cl347 hu a0
    let p13 := fun hu => cl525 hu p9 p10 p11 p12 a2 a3 a6 a8 a9
    let p14 := of_not_ne (fun hu => cl126 hu p8 p13)
    let p15 := fun hu => cl382 hu p14
    let p16 := fun hu => cl517 hu p15 p12 p13 a2 a6 a8 a9
    let p17 := of_not_ne (fun hu => cl34 p16 p9 hu)
    let p18 := fun hu => cl276 p17 hu
    let p19 := of_not_ne (fun hu => cl106 p15 hu p18)
    let p20 := fun hu => cl335 hu p19
    let p21 := fun hu => cl307 hu p14
    let p22 := of_not_ne (fun hu => cl50 p21 hu a2)
    let p23 := fun hu => cl245 hu p22
    let p24 := of_not_ne (fun hu => cl26 hu p23 a3)
    let p25 := fun hu => cl247 p24 hu
    let p26 := fun hu => cl305 p22 hu
    let p27 := of_not_ne (fun hu => cl524 hu p25 p26 p11 p12 a6 a9)
    let p28 := fun hu => cl201 p27 hu
    let p29 := of_not_ne (fun hu => cl70 hu p20 p28)
    let p30 := fun hu => cl178 hu p29
    let p31 := of_not_ne (fun hu => cl2 p30 hu a9)
    let p32 := fun hu => cl185 p31 hu
    let p33 := fun hu => cl210 p27 hu
    let p34 := of_not_ne (fun hu => cl142 hu p32 p33)
    let p35 := fun hu => cl343 hu p34
    let p36 := fun hu => cl182 p31 hu
    let p37 := of_not_ne (fun hu => cl78 a6 p36 hu)
    let p38 := fun hu => cl339 hu p37
    cl74 p35 p12 p38
  have cl527 : col 12 ≠ 2 → col 29 ≠ 0 → col 37 ≠ 0 → col 19 ≠ 0 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl520 hu a1 a3 a4
    let p1 := fun hu => cl522 hu a0 a1 a2 a3 a4
    let p2 := fun hu => cl521 hu p0 a2 a4
    let p3 := fun hu => cl417 hu a4
    let p4 := fun hu => cl381 hu a4
    let p5 := fun hu => cl189 hu a4
    let p6 := fun hu => cl526 hu p1 a0 p2 p0 a1 a3 p3 p4 p5
    let p7 := of_not_ne (fun hu => cl150 a2 p6 hu)
    let p8 := fun hu => cl378 hu p7
    let p9 := of_not_ne (fun hu => cl98 p0 hu p8)
    let p10 := fun hu => cl251 hu p9
    let p11 := of_not_ne (fun hu => cl26 hu p10 p2)
    let p12 := fun hu => cl253 p11 hu
    let p13 := fun hu => cl374 p9 hu
    let p14 := fun hu => cl497 hu p12 p13 p3
    let p15 := of_not_ne (fun hu => cl158 hu p14 p1)
    let p16 := fun hu => cl400 hu p15
    let p17 := fun hu => cl412 hu p15
    let p18 := of_not_ne (fun hu => cl146 p17 hu p3)
    let p19 := fun hu => cl287 hu p18
    let p20 := fun hu => cl480 hu p16 p19 a0
    let p21 := of_not_ne (fun hu => cl118 a1 p13 hu)
    let p22 := fun hu => cl387 hu p21
    let p23 := of_not_ne (fun hu => cl481 p15 hu p20 p22)
    cl452 p23 p20 p19 p4
  have cl528 : col 37 ≠ 1 → col 31 ≠ 2 → col 12 ≠ 1 → col 24 ≠ 0 → col 37 ≠ 0 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl150 a4 a0 hu)
    let p1 := fun hu => cl378 hu p0
    let p2 := of_not_ne (fun hu => cl98 a3 hu p1)
    let p3 := fun hu => cl302 hu p2
    let p4 := fun hu => cl348 hu p0
    let p5 := fun hu => cl251 hu p2
    let p6 := fun hu => cl468 p0 hu a5
    let p7 := fun hu => cl483 hu p6 a5
    let p8 := of_not_ne (fun hu => cl26 hu p5 p7)
    let p9 := fun hu => cl189 hu a5
    let p10 := fun hu => cl469 hu p3 p4 p8 a1 p9
    let p11 := fun hu => cl253 p8 hu
    let p12 := fun hu => cl374 p2 hu
    let p13 := fun hu => cl417 hu a5
    let p14 := fun hu => cl497 hu p11 p12 p13
    let p15 := of_not_ne (fun hu => cl158 hu p14 p6)
    let p16 := fun hu => cl400 hu p15
    let p17 := of_not_ne (fun hu => cl493 p4 hu p16 a3 a2 p7 a0 p9)
    let p18 := fun hu => cl336 hu p17
    let p19 := of_not_ne (fun hu => cl70 hu p10 p18)
    let p20 := fun hu => cl331 p19 hu
    let p21 := fun hu => cl277 hu p15
    let p22 := fun hu => cl276 hu p17
    let p23 := of_not_ne (fun hu => cl34 p21 hu p22)
    let p24 := fun hu => cl272 p23 hu
    let p25 := fun hu => cl381 hu a5
    cl102 p20 p24 p25
  have cl529 : col 26 = 1 → col 17 ≠ 2 → col 23 ≠ 0 → col 11 ≠ 2 → col 18 ≠ 1 → col 19 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl335 hu a0
    let p1 := of_not_ne (fun hu => cl70 hu p0 a1)
    let p2 := fun hu => cl178 hu p1
    let p3 := of_not_ne (fun hu => cl2 p2 hu a6)
    let p4 := fun hu => cl185 p3 hu
    let p5 := fun hu => cl356 hu a0
    let p6 := of_not_ne (fun hu => cl524 hu a2 p5 a3 a4 a5 a6)
    let p7 := fun hu => cl210 p6 hu
    let p8 := of_not_ne (fun hu => cl142 hu p4 p7)
    let p9 := fun hu => cl343 hu p8
    let p10 := fun hu => cl182 p3 hu
    let p11 := of_not_ne (fun hu => cl78 a5 p10 hu)
    let p12 := fun hu => cl339 hu p11
    cl74 p9 a4 p12
  have cl530 : col 17 = 0 → col 23 ≠ 0 → col 11 ≠ 2 → col 18 ≠ 1 → col 19 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl199 hu a0
    let p1 := fun hu => cl178 hu a0
    let p2 := of_not_ne (fun hu => cl2 p1 hu a5)
    let p3 := fun hu => cl182 p2 hu
    let p4 := of_not_ne (fun hu => cl78 a4 p3 hu)
    let p5 := fun hu => cl339 hu p4
    let p6 := of_not_ne (fun hu => cl74 hu a3 p5)
    let p7 := fun hu => cl343 p6 hu
    let p8 := fun hu => cl185 p2 hu
    let p9 := of_not_ne (fun hu => cl142 p7 p8 hu)
    let p10 := fun hu => cl210 hu p9
    let p11 := of_not_ne (fun hu => cl10 p0 hu p10)
    let p12 := of_not_ne (fun hu => cl524 p10 a1 hu a2 a3 a4 a5)
    cl203 p11 p12
  have cl531 : col 17 ≠ 2 → col 26 ≠ 0 → col 8 ≠ 1 → col 23 ≠ 0 → col 11 ≠ 2 → col 18 ≠ 1 → col 19 ≠ 0 → col 25 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl529 hu a0 a3 a4 a5 a6 a8
    let p1 := of_not_ne (fun hu => cl106 a1 p0 hu)
    let p2 := fun hu => cl276 hu p1
    let p3 := of_not_ne (fun hu => cl34 hu a2 p2)
    let p4 := fun hu => cl530 hu a3 a4 a5 a6 a8
    let p5 := of_not_ne (fun hu => cl70 p4 hu a0)
    let p6 := fun hu => cl332 p5 hu
    let p7 := of_not_ne (fun hu => cl102 hu p6 a7)
    cl271 p3 p7
  have cl532 : col 26 ≠ 0 → col 8 ≠ 1 → col 0 ≠ 2 → col 23 ≠ 0 → col 11 ≠ 2 → col 18 ≠ 1 → col 19 ≠ 0 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl531 hu a0 a1 a3 a4 a5 a6 a7 a2)
    let p1 := fun hu => cl201 hu p0
    let p2 := of_not_ne (fun hu => cl524 p1 a3 hu a4 a5 a6 a2)
    let p3 := fun hu => cl336 p0 hu
    let p4 := of_not_ne (fun hu => cl106 a0 hu p3)
    cl356 p2 p4
  have cl533 : col 6 = 0 → col 39 ≠ 0 → col 27 ≠ 1 → col 11 ≠ 2 → col 18 ≠ 1 → col 31 ≠ 2 → col 19 ≠ 0 → col 25 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl253 a0 hu
    let p1 := of_not_ne (fun hu => cl110 p0 a2 hu)
    let p2 := fun hu => cl390 p1 hu
    let p3 := of_not_ne (fun hu => cl158 a1 hu p2)
    let p4 := fun hu => cl278 hu p3
    let p5 := fun hu => cl247 a0 hu
    let p6 := of_not_ne (fun hu => cl532 hu p4 a8 p5 a3 a4 a6 a7)
    let p7 := fun hu => cl401 hu p3
    let p8 := of_not_ne (fun hu => cl126 hu p7 a5)
    cl382 p6 p8
  have cl534 : col 8 = 1 → col 6 = 1 → col 39 ≠ 0 → col 12 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl233 hu a0
    let p1 := of_not_ne (fun hu => cl466 a1 a3 p0 hu)
    let p2 := fun hu => cl278 a0 hu
    let p3 := of_not_ne (fun hu => cl158 a2 p2 hu)
    cl390 p1 p3
  have cl535 : col 26 = 0 → col 8 ≠ 1 → col 39 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl382 a0 hu
    let p1 := of_not_ne (fun hu => cl126 p0 hu a3)
    let p2 := fun hu => cl401 p1 hu
    let p3 := fun hu => cl274 hu a0
    let p4 := of_not_ne (fun hu => cl34 p3 a1 hu)
    let p5 := fun hu => cl279 p4 hu
    cl158 a2 p2 p5
  have cl536 : col 29 ≠ 0 → col 37 ≠ 0 → col 19 ≠ 0 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl520 hu a0 a2 a3
    let p1 := of_not_ne (fun hu => cl527 hu a0 a1 a2 a3)
    let p2 := fun hu => cl309 p1 hu
    let p3 := fun hu => cl53 hu p1
    let p4 := of_not_ne (fun hu => cl528 hu p2 p3 p0 a1 a3)
    let p5 := fun hu => cl377 hu p4
    let p6 := of_not_ne (fun hu => cl98 p0 p5 hu)
    let p7 := fun hu => cl375 p6 hu
    let p8 := of_not_ne (fun hu => cl118 a0 hu p7)
    let p9 := fun hu => cl395 p8 hu
    let p10 := fun hu => cl417 hu a3
    let p11 := of_not_ne (fun hu => cl146 hu p9 p10)
    let p12 := fun hu => cl412 p11 hu
    let p13 := fun hu => cl386 hu p8
    let p14 := fun hu => cl303 hu p6
    let p15 := fun hu => cl347 hu p4
    let p16 := fun hu => cl381 hu a3
    let p17 := fun hu => cl189 hu a3
    let p18 := fun hu => cl533 hu p12 p13 p14 p15 p2 a2 p16 p17
    let p19 := fun hu => cl521 hu p0 a1 a3
    let p20 := of_not_ne (fun hu => cl26 p18 hu p19)
    let p21 := fun hu => cl52 hu p1
    let p22 := fun hu => cl534 hu p20 p12 p21
    let p23 := fun hu => cl535 hu p22 p12 p2
    let p24 := of_not_ne (fun hu => cl532 p23 p22 p17 hu p14 p15 a2 p16)
    let p25 := fun hu => cl352 hu p24
    let p26 := fun hu => cl306 p1 hu
    let p27 := of_not_ne (fun hu => cl82 p25 hu p26)
    let p28 := fun hu => cl356 p27 hu
    let p29 := of_not_ne (fun hu => cl106 p23 p28 hu)
    let p30 := fun hu => cl276 hu p29
    let p31 := of_not_ne (fun hu => cl34 hu p22 p30)
    let p32 := fun hu => cl271 p31 hu
    let p33 := of_not_ne (fun hu => cl102 p32 hu p16)
    let p34 := fun hu => cl332 hu p33
    let p35 := fun hu => cl336 hu p29
    let p36 := of_not_ne (fun hu => cl70 hu p34 p35)
    let p37 := fun hu => cl178 hu p36
    let p38 := of_not_ne (fun hu => cl2 p37 hu p17)
    let p39 := fun hu => cl185 p38 hu
    let p40 := fun hu => cl199 hu p36
    let p41 := fun hu => cl203 hu p27
    let p42 := of_not_ne (fun hu => cl10 p40 p41 hu)
    let p43 := fun hu => cl210 p42 hu
    let p44 := of_not_ne (fun hu => cl142 hu p39 p43)
    let p45 := fun hu => cl343 hu p44
    let p46 := fun hu => cl182 p38 hu
    let p47 := of_not_ne (fun hu => cl78 a2 p46 hu)
    let p48 := fun hu => cl339 hu p47
    cl74 p45 p15 p48
  have cl537 : col 42 = 2 → col 43 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl503 hu a0
    let p1 := fun hu => cl421 hu a1
    let p2 := fun hu => cl369 hu a0
    let p3 := fun hu => cl196 hu a1
    let p4 := fun hu => cl515 hu p2 p3
    let p5 := of_not_ne (fun hu => cl154 p1 p4 hu)
    let p6 := fun hu => cl411 hu p5
    let p7 := of_not_ne (fun hu => cl134 hu p0 p6)
    let p8 := fun hu => cl391 hu p7
    let p9 := fun hu => cl406 p7 hu
    let p10 := fun hu => cl349 hu p7
    cl536 p8 p9 p10 a0
  have cl538 : col 6 = 1 → col 12 ≠ 2 → col 17 ≠ 1 → col 9 ≠ 0 → col 25 ≠ 2 → col 8 ≠ 1 → col 26 ≠ 0 → col 11 ≠ 2 → col 18 ≠ 1 → col 0 ≠ 2 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl245 a0 hu
    let p1 := of_not_ne (fun hu => cl50 hu p0 a1)
    let p2 := fun hu => cl29 a0 hu
    let p3 := fun hu => cl525 hu a5 a3 a7 a8 a1 p2 a10 a4 a9
    cl507 p1 a2 a8 a6 p3 a10 a9
  have cl539 : col 9 ≠ 1 → col 6 = 2 → col 31 ≠ 1 → col 39 ≠ 2 → col 9 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl479 hu a0 a1 a3
    let p1 := of_not_ne (fun hu => cl38 a4 a0 hu)
    let p2 := fun hu => cl285 p1 hu
    cl126 p0 a2 p2
  have cl540 : col 25 ≠ 2 → col 8 ≠ 1 → col 26 ≠ 0 → col 11 ≠ 2 → col 23 = 0 → col 18 ≠ 1 → col 0 ≠ 2 → col 36 ≠ 1 → col 25 ≠ 1 → col 29 ≠ 0 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl247 hu a4
    let p1 := fun hu => cl352 hu a4
    let p2 := of_not_ne (fun hu => cl102 hu a8 a0)
    let p3 := fun hu => cl271 hu p2
    let p4 := of_not_ne (fun hu => cl34 p3 a1 hu)
    let p5 := fun hu => cl276 p4 hu
    let p6 := of_not_ne (fun hu => cl106 a2 hu p5)
    let p7 := fun hu => cl356 hu p6
    let p8 := of_not_ne (fun hu => cl82 p1 p7 hu)
    let p9 := fun hu => cl306 hu p8
    let p10 := fun hu => cl335 hu p6
    let p11 := fun hu => cl280 hu p2
    let p12 := fun hu => cl538 hu p9 p10 p11 a0 a1 a2 a3 a5 a6 a10
    let p13 := of_not_ne (fun hu => cl26 p0 p12 hu)
    let p14 := fun hu => cl383 p6 hu
    let p15 := fun hu => cl279 p4 hu
    let p16 := of_not_ne (fun hu => cl539 hu p13 p14 p15 p11)
    let p17 := fun hu => cl236 hu p16
    let p18 := fun hu => cl234 hu p4
    let p19 := of_not_ne (fun hu => cl22 hu p17 p18)
    let p20 := fun hu => cl241 p19 hu
    let p21 := fun hu => cl255 p13 hu
    let p22 := of_not_ne (fun hu => cl110 p20 hu p21)
    let p23 := fun hu => cl389 p22 hu
    let p24 := of_not_ne (fun hu => cl158 hu p23 p15)
    let p25 := fun hu => cl412 hu p24
    let p26 := fun hu => cl386 p22 hu
    let p27 := of_not_ne (fun hu => cl118 a9 p26 hu)
    let p28 := fun hu => cl396 p27 hu
    cl146 p25 a7 p28
  have cl541 : col 31 = 1 → col 39 ≠ 0 → col 9 ≠ 2 → col 36 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl284 hu a0
    let p1 := of_not_ne (fun hu => cl38 hu p0 a2)
    let p2 := fun hu => cl286 p1 hu
    let p3 := fun hu => cl401 a0 hu
    let p4 := of_not_ne (fun hu => cl158 a1 p3 hu)
    let p5 := fun hu => cl414 hu p4
    cl146 p2 a3 p5
  have cl542 : col 8 ≠ 1 → col 26 ≠ 0 → col 11 ≠ 2 → col 23 = 0 → col 18 ≠ 1 → col 17 ≠ 0 → col 0 ≠ 2 → col 36 ≠ 1 → col 25 ≠ 1 → col 29 ≠ 0 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl540 hu a0 a1 a2 a3 a4 a6 a7 a8 a9 a10)
    let p1 := fun hu => cl273 hu p0
    let p2 := of_not_ne (fun hu => cl34 hu a0 p1)
    let p3 := fun hu => cl232 hu p2
    let p4 := fun hu => cl277 p2 hu
    let p5 := fun hu => cl282 hu p0
    let p6 := fun hu => cl541 hu p4 p5 a7
    let p7 := fun hu => cl333 hu p0
    let p8 := of_not_ne (fun hu => cl70 a5 hu p7)
    let p9 := fun hu => cl335 p8 hu
    let p10 := of_not_ne (fun hu => cl106 a1 p9 hu)
    let p11 := fun hu => cl384 p10 hu
    let p12 := of_not_ne (fun hu => cl126 hu p6 p11)
    let p13 := fun hu => cl283 hu p12
    let p14 := of_not_ne (fun hu => cl38 p13 hu p5)
    let p15 := fun hu => cl236 hu p14
    let p16 := fun hu => cl307 hu p12
    let p17 := fun hu => cl352 hu a3
    let p18 := fun hu => cl357 hu p10
    let p19 := of_not_ne (fun hu => cl82 p17 hu p18)
    let p20 := fun hu => cl305 hu p19
    let p21 := of_not_ne (fun hu => cl50 p16 p20 hu)
    let p22 := fun hu => cl240 hu p21
    cl22 p3 p15 p22
  have cl543 : col 31 = 0 → col 20 ≠ 2 → col 8 = 1 → col 23 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl247 hu a3
    let p1 := fun hu => cl400 a0 hu
    let p2 := fun hu => cl307 hu a0
    let p3 := fun hu => cl534 a2 hu p1 p2
    let p4 := fun hu => cl95 a3 hu
    let p5 := fun hu => cl462 hu p4 p2 a1
    cl26 p0 p3 p5
  have cl544 : col 9 = 2 → col 8 = 1 → col 26 ≠ 0 → col 23 = 0 → col 18 ≠ 1 → col 0 ≠ 2 → col 36 ≠ 1 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl247 hu a3
    let p1 := fun hu => cl285 a0 hu
    let p2 := fun hu => cl37 a1 hu
    let p3 := fun hu => cl298 hu a3
    let p4 := fun hu => cl282 a0 hu
    let p5 := fun hu => cl519 a2 a4 p1 p2 hu p3 a7 p4 a5
    let p6 := of_not_ne (fun hu => cl26 p0 hu p5)
    let p7 := fun hu => cl288 a0 hu
    let p8 := of_not_ne (fun hu => cl146 hu a6 p7)
    let p9 := fun hu => cl412 p8 hu
    let p10 := fun hu => cl41 hu a0
    let p11 := of_not_ne (fun hu => cl452 a1 hu p10 p4)
    let p12 := fun hu => cl238 p11 hu
    cl534 a1 p6 p9 p12
  have cl545 : col 26 ≠ 0 → col 11 ≠ 2 → col 19 ≠ 0 → col 23 = 0 → col 18 ≠ 1 → col 17 ≠ 0 → col 0 ≠ 2 → col 36 ≠ 1 → col 25 ≠ 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl542 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a2)
    let p1 := fun hu => cl275 p0 hu
    let p2 := of_not_ne (fun hu => cl106 a0 p1 hu)
    let p3 := fun hu => cl357 hu p2
    let p4 := fun hu => cl543 hu p3 p0 a3
    let p5 := fun hu => cl384 p2 hu
    let p6 := of_not_ne (fun hu => cl126 p4 hu p5)
    let p7 := fun hu => cl544 hu p0 a0 a3 a4 a6 a7 a2
    let p8 := of_not_ne (fun hu => cl541 p6 hu p7 a7)
    let p9 := fun hu => cl388 hu p8
    let p10 := fun hu => cl284 hu p6
    let p11 := of_not_ne (fun hu => cl38 hu p10 p7)
    let p12 := fun hu => cl235 hu p11
    let p13 := fun hu => cl233 hu p0
    let p14 := of_not_ne (fun hu => cl22 p12 p13 hu)
    let p15 := fun hu => cl243 p14 hu
    let p16 := of_not_ne (fun hu => cl110 p9 hu p15)
    let p17 := fun hu => cl286 p11 hu
    let p18 := of_not_ne (fun hu => cl146 p17 a7 hu)
    let p19 := fun hu => cl396 hu p18
    let p20 := of_not_ne (fun hu => cl118 a9 hu p19)
    cl386 p16 p20
  have cl546 : col 9 = 0 → col 5 ≠ 2 → col 8 ≠ 0 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl235 hu a0
    let p1 := of_not_ne (fun hu => cl22 p0 hu a1)
    let p2 := fun hu => cl233 p1 hu
    let p3 := fun hu => cl280 a0 hu
    let p4 := of_not_ne (fun hu => cl102 p3 a3 hu)
    let p5 := fun hu => cl273 hu p4
    cl34 a2 p2 p5
  have cl547 : col 39 = 0 → col 26 = 0 → col 6 ≠ 0 → col 36 ≠ 1 → col 25 ≠ 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl388 hu a0
    let p1 := fun hu => cl412 hu a0
    let p2 := of_not_ne (fun hu => cl146 p1 a3 hu)
    let p3 := fun hu => cl396 hu p2
    let p4 := of_not_ne (fun hu => cl118 a5 hu p3)
    let p5 := fun hu => cl386 hu p4
    let p6 := of_not_ne (fun hu => cl110 p0 p5 hu)
    let p7 := fun hu => cl243 hu p6
    let p8 := fun hu => cl274 hu a1
    let p9 := fun hu => cl546 hu p7 p8 a4
    let p10 := fun hu => cl288 hu p2
    let p11 := of_not_ne (fun hu => cl38 p9 hu p10)
    let p12 := fun hu => cl236 hu p11
    let p13 := of_not_ne (fun hu => cl22 hu p12 p7)
    let p14 := fun hu => cl238 p13 hu
    let p15 := fun hu => cl255 hu p6
    let p16 := of_not_ne (fun hu => cl26 a2 hu p15)
    let p17 := fun hu => cl245 p16 hu
    let p18 := fun hu => cl382 a1 hu
    let p19 := fun hu => cl284 p11 hu
    let p20 := of_not_ne (fun hu => cl126 p18 p19 hu)
    let p21 := fun hu => cl309 hu p20
    cl50 p14 p17 p21
  have cl548 : col 9 = 1 → col 9 ≠ 0 → col 39 ≠ 0 → col 31 ≠ 0 → col 8 ≠ 0 → col 11 ≠ 2 → col 18 ≠ 1 → col 0 ≠ 2 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl236 hu a0
    let p1 := fun hu => cl284 a0 hu
    let p2 := of_not_ne (fun hu => cl126 a3 p1 hu)
    let p3 := fun hu => cl402 p2 hu
    let p4 := of_not_ne (fun hu => cl158 a2 hu p3)
    let p5 := fun hu => cl278 hu p4
    let p6 := of_not_ne (fun hu => cl34 a4 p5 hu)
    let p7 := fun hu => cl234 hu p6
    let p8 := of_not_ne (fun hu => cl22 hu p0 p7)
    let p9 := fun hu => cl241 p8 hu
    let p10 := fun hu => cl389 hu p4
    let p11 := fun hu => cl309 hu p2
    let p12 := fun hu => cl273 p6 hu
    let p13 := of_not_ne (fun hu => cl525 p2 p5 a1 a5 a6 p11 hu a8 p12 a7)
    let p14 := fun hu => cl255 p13 hu
    cl110 p9 p10 p14
  have cl549 : col 9 ≠ 0 → col 39 ≠ 0 → col 26 = 0 → col 11 ≠ 2 → col 6 ≠ 0 → col 18 ≠ 1 → col 0 ≠ 2 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl382 a2 hu
    let p1 := fun hu => cl274 hu a2
    let p2 := fun hu => cl548 hu a0 a1 p0 p1 a3 a5 a6 a7
    let p3 := of_not_ne (fun hu => cl38 a0 p2 hu)
    let p4 := fun hu => cl285 p3 hu
    let p5 := of_not_ne (fun hu => cl535 a2 hu a1 p4)
    let p6 := fun hu => cl282 p3 hu
    let p7 := of_not_ne (fun hu => cl452 p5 hu p2 p6)
    let p8 := of_not_ne (fun hu => cl480 p7 p0 p2 hu)
    let p9 := fun hu => cl52 hu p8
    let p10 := fun hu => cl233 hu p5
    let p11 := fun hu => cl278 p5 hu
    let p12 := of_not_ne (fun hu => cl158 a1 p11 hu)
    let p13 := fun hu => cl390 hu p12
    let p14 := fun hu => cl466 hu p9 p10 p13
    let p15 := fun hu => cl246 hu p8
    cl26 a4 p14 p15
  have cl550 : col 11 ≠ 2 → col 23 = 0 → col 18 ≠ 1 → col 17 ≠ 0 → col 0 ≠ 2 → col 36 ≠ 1 → col 25 ≠ 1 → col 29 ≠ 0 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl545 hu a0 a8 a1 a2 a3 a4 a5 a6 a7)
    let p1 := fun hu => cl274 hu p0
    let p2 := fun hu => cl247 hu a1
    let p3 := fun hu => cl547 hu p0 p2 a5 a6 a7
    let p4 := of_not_ne (fun hu => cl549 hu p3 p0 a0 p2 a2 a4 a8)
    let p5 := of_not_ne (fun hu => cl546 p4 hu p1 a6)
    let p6 := fun hu => cl234 p5 hu
    let p7 := of_not_ne (fun hu => cl34 p1 hu p6)
    let p8 := fun hu => cl283 p4 hu
    let p9 := fun hu => cl40 p4 hu
    let p10 := fun hu => cl541 hu p3 p9 a5
    let p11 := of_not_ne (fun hu => cl126 p8 p10 hu)
    let p12 := fun hu => cl402 p11 hu
    let p13 := of_not_ne (fun hu => cl158 p3 hu p12)
    cl278 p7 p13
  have cl551 : col 9 = 0 → col 39 ≠ 0 → col 8 ≠ 0 → col 42 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl380 hu a3
    let p1 := of_not_ne (fun hu => cl546 a0 hu a2 p0)
    let p2 := fun hu => cl234 p1 hu
    let p3 := of_not_ne (fun hu => cl34 a2 hu p2)
    let p4 := fun hu => cl283 a0 hu
    let p5 := fun hu => cl40 a0 hu
    let p6 := fun hu => cl416 hu a3
    let p7 := fun hu => cl541 hu a1 p5 p6
    let p8 := of_not_ne (fun hu => cl126 p4 p7 hu)
    let p9 := fun hu => cl402 p8 hu
    let p10 := of_not_ne (fun hu => cl158 a1 hu p9)
    cl278 p3 p10
  have cl552 : col 8 = 1 → col 39 ≠ 0 → col 31 ≠ 0 → col 6 ≠ 0 → col 36 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl278 a0 hu
    let p1 := of_not_ne (fun hu => cl158 a1 p0 hu)
    let p2 := fun hu => cl402 hu p1
    let p3 := of_not_ne (fun hu => cl126 a2 hu p2)
    let p4 := fun hu => cl284 hu p3
    let p5 := of_not_ne (fun hu => cl541 p3 a1 hu a4)
    let p6 := fun hu => cl282 p5 hu
    let p7 := of_not_ne (fun hu => cl452 a0 hu p4 p6)
    let p8 := of_not_ne (fun hu => cl480 p7 a2 p4 hu)
    let p9 := fun hu => cl52 hu p8
    let p10 := fun hu => cl233 hu a0
    let p11 := fun hu => cl390 hu p1
    let p12 := fun hu => cl466 hu p9 p10 p11
    let p13 := fun hu => cl246 hu p8
    cl26 a3 p12 p13
  have cl553 : col 26 = 0 → col 6 ≠ 0 → col 42 = 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl416 hu a2
    let p1 := fun hu => cl380 hu a2
    let p2 := fun hu => cl547 hu a0 a1 p0 p1 a3
    let p3 := fun hu => cl274 hu a0
    let p4 := fun hu => cl551 hu p2 p3 a2
    let p5 := fun hu => cl382 a0 hu
    let p6 := fun hu => cl552 hu p2 p5 a1 p0
    let p7 := of_not_ne (fun hu => cl535 a0 p6 p2 hu)
    let p8 := fun hu => cl285 hu p7
    let p9 := of_not_ne (fun hu => cl38 p4 hu p8)
    let p10 := fun hu => cl236 hu p9
    let p11 := of_not_ne (fun hu => cl34 p3 p6 hu)
    let p12 := fun hu => cl234 hu p11
    let p13 := of_not_ne (fun hu => cl22 hu p10 p12)
    let p14 := fun hu => cl238 p13 hu
    let p15 := fun hu => cl309 hu p7
    let p16 := of_not_ne (fun hu => cl50 p14 hu p15)
    let p17 := fun hu => cl245 hu p16
    let p18 := fun hu => cl241 p13 hu
    let p19 := fun hu => cl279 p11 hu
    let p20 := of_not_ne (fun hu => cl158 p2 hu p19)
    let p21 := fun hu => cl389 hu p20
    let p22 := of_not_ne (fun hu => cl110 p18 p21 hu)
    let p23 := fun hu => cl255 hu p22
    cl26 a1 p17 p23
  have cl554 : col 5 = 0 → col 27 ≠ 1 → col 8 ≠ 1 → col 26 ≠ 0 → col 24 ≠ 2 → col 6 ≠ 0 → col 17 ≠ 0 → col 0 ≠ 2 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl238 a0 hu
    let p1 := fun hu => cl241 a0 hu
    let p2 := of_not_ne (fun hu => cl110 p1 a1 hu)
    let p3 := fun hu => cl255 hu p2
    let p4 := of_not_ne (fun hu => cl26 a5 hu p3)
    let p5 := fun hu => cl245 p4 hu
    let p6 := of_not_ne (fun hu => cl50 p0 p5 hu)
    let p7 := fun hu => cl232 a0 hu
    let p8 := of_not_ne (fun hu => cl34 p7 a2 hu)
    let p9 := fun hu => cl276 p8 hu
    let p10 := of_not_ne (fun hu => cl106 a3 hu p9)
    let p11 := of_not_ne (fun hu => cl512 p10 a6 hu a8 p4 a4 a7)
    cl306 p6 p11
  have cl555 : col 12 = 2 → col 6 = 1 → col 9 ≠ 1 → col 31 ≠ 1 → col 8 ≠ 1 → col 26 ≠ 0 → col 24 ≠ 2 → col 18 ≠ 2 → col 0 ≠ 2 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl306 a0 hu
    let p1 := fun hu => cl485 hu p0 a7 a6 a1 a8
    let p2 := of_not_ne (fun hu => cl106 a5 p1 hu)
    let p3 := fun hu => cl276 hu p2
    let p4 := of_not_ne (fun hu => cl34 hu a4 p3)
    let p5 := fun hu => cl271 p4 hu
    let p6 := fun hu => cl309 a0 hu
    let p7 := of_not_ne (fun hu => cl126 hu a3 p6)
    let p8 := fun hu => cl283 hu p7
    let p9 := of_not_ne (fun hu => cl38 p8 a2 hu)
    let p10 := fun hu => cl282 p9 hu
    cl102 p5 a9 p10
  have cl556 : col 31 = 2 → col 9 ≠ 1 → col 26 ≠ 0 → col 17 ≠ 0 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl384 hu a0
    let p1 := of_not_ne (fun hu => cl106 a2 hu p0)
    let p2 := fun hu => cl335 hu p1
    let p3 := of_not_ne (fun hu => cl70 a3 p2 hu)
    let p4 := fun hu => cl285 hu a0
    let p5 := of_not_ne (fun hu => cl38 hu a1 p4)
    let p6 := fun hu => cl280 p5 hu
    let p7 := of_not_ne (fun hu => cl102 p6 a4 hu)
    cl333 p3 p7
  have cl557 : col 39 ≠ 2 → col 5 ≠ 2 → col 8 ≠ 1 → col 39 ≠ 0 → col 26 ≠ 0 → col 24 ≠ 2 → col 18 ≠ 2 → col 6 ≠ 0 → col 17 ≠ 0 → col 0 ≠ 2 → col 25 ≠ 1 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := of_not_ne (fun hu => cl158 a3 hu a0)
    let p1 := fun hu => cl401 hu p0
    let p2 := fun hu => cl389 hu p0
    let p3 := fun hu => cl554 hu p2 a2 a4 a5 a7 a8 a9 a11
    let p4 := of_not_ne (fun hu => cl22 p3 hu a1)
    let p5 := fun hu => cl236 p4 hu
    let p6 := fun hu => cl556 hu p5 a4 a8 a10
    let p7 := of_not_ne (fun hu => cl126 hu p1 p6)
    let p8 := of_not_ne (fun hu => cl475 p7 p5 p3 hu)
    let p9 := fun hu => cl555 p8 hu p5 p1 a2 a4 a5 a6 a9 a10
    let p10 := fun hu => cl479 p7 p5 hu a0
    cl26 a7 p9 p10
  have cl558 : col 5 ≠ 2 → col 8 ≠ 1 → col 39 ≠ 0 → col 26 ≠ 0 → col 24 ≠ 2 → col 18 ≠ 2 → col 6 ≠ 0 → col 0 ≠ 2 → col 42 = 1 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl416 hu a8
    let p1 := fun hu => cl188 hu a8
    let p2 := of_not_ne (fun hu => cl2 hu p1 a7)
    let p3 := fun hu => cl178 p2 hu
    let p4 := fun hu => cl380 hu a8
    let p5 := of_not_ne (fun hu => cl557 hu a0 a1 a2 a3 a4 a5 a6 p3 a7 p4 a9)
    let p6 := fun hu => cl414 hu p5
    let p7 := of_not_ne (fun hu => cl146 hu p0 p6)
    let p8 := fun hu => cl286 hu p7
    let p9 := fun hu => cl279 hu p5
    let p10 := of_not_ne (fun hu => cl34 hu a1 p9)
    let p11 := fun hu => cl232 hu p10
    let p12 := of_not_ne (fun hu => cl22 p11 hu a0)
    let p13 := fun hu => cl236 p12 hu
    let p14 := fun hu => cl271 p10 hu
    let p15 := of_not_ne (fun hu => cl102 p14 p4 hu)
    let p16 := fun hu => cl282 hu p15
    cl38 p8 p13 p16
  have cl559 : col 8 ≠ 1 → col 39 ≠ 0 → col 26 ≠ 0 → col 24 ≠ 2 → col 18 ≠ 2 → col 20 ≠ 0 → col 6 ≠ 0 → col 0 ≠ 2 → col 42 = 1 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl558 hu a0 a1 a2 a3 a4 a6 a7 a8 a9)
    let p1 := fun hu => cl237 p0 hu
    let p2 := fun hu => cl416 hu a8
    let p3 := fun hu => cl541 hu a1 p1 p2
    let p4 := fun hu => cl188 hu a8
    let p5 := of_not_ne (fun hu => cl2 hu p4 a7)
    let p6 := fun hu => cl178 p5 hu
    let p7 := fun hu => cl234 p0 hu
    let p8 := of_not_ne (fun hu => cl34 hu a0 p7)
    let p9 := fun hu => cl271 p8 hu
    let p10 := fun hu => cl380 hu a8
    let p11 := of_not_ne (fun hu => cl102 p9 p10 hu)
    let p12 := fun hu => cl333 hu p11
    let p13 := of_not_ne (fun hu => cl70 p6 hu p12)
    let p14 := fun hu => cl335 p13 hu
    let p15 := of_not_ne (fun hu => cl106 a2 p14 hu)
    let p16 := fun hu => cl384 p15 hu
    let p17 := of_not_ne (fun hu => cl126 hu p3 p16)
    let p18 := fun hu => cl307 hu p17
    let p19 := fun hu => cl25 hu p0
    let p20 := fun hu => cl243 p0 hu
    let p21 := fun hu => cl466 hu p18 p19 p20
    let p22 := fun hu => cl184 p5 hu
    let p23 := fun hu => cl200 hu p13
    let p24 := fun hu => cl357 hu p15
    let p25 := fun hu => cl465 hu p22 p23 p24 a4
    let p26 := fun hu => cl462 hu p25 p18 p24
    cl26 a6 p21 p26
  have cl560 : col 39 ≠ 0 → col 26 ≠ 0 → col 24 ≠ 2 → col 18 ≠ 2 → col 23 = 0 → col 0 ≠ 2 → col 42 = 1 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl352 hu a4
    let p1 := fun hu => cl247 hu a4
    let p2 := of_not_ne (fun hu => cl559 hu a0 a1 a2 a3 p0 p1 a5 a6 a7)
    let p3 := fun hu => cl416 hu a6
    let p4 := of_not_ne (fun hu => cl552 p2 a0 hu p1 p3)
    let p5 := fun hu => cl275 p2 hu
    let p6 := of_not_ne (fun hu => cl106 a1 p5 hu)
    let p7 := fun hu => cl357 hu p6
    cl543 p4 p7 p2 a4
  have cl561 : col 23 = 0 → col 18 ≠ 1 → col 0 ≠ 2 → col 42 = 1 → col 29 ≠ 0 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl247 hu a0
    let p1 := fun hu => cl553 hu p0 a3 a4
    let p2 := fun hu => cl188 hu a3
    let p3 := of_not_ne (fun hu => cl2 hu p2 a2)
    let p4 := fun hu => cl178 p3 hu
    let p5 := fun hu => cl416 hu a3
    let p6 := fun hu => cl380 hu a3
    let p7 := of_not_ne (fun hu => cl550 hu a0 a1 p4 a2 p5 p6 a4 a5)
    let p8 := fun hu => cl303 p7 hu
    let p9 := fun hu => cl297 p7 hu
    let p10 := of_not_ne (fun hu => cl560 hu p1 p8 p9 a0 a2 a3 a5)
    let p11 := fun hu => cl388 hu p10
    let p12 := fun hu => cl412 hu p10
    let p13 := of_not_ne (fun hu => cl146 p12 p5 hu)
    let p14 := fun hu => cl396 hu p13
    let p15 := of_not_ne (fun hu => cl118 a4 hu p14)
    let p16 := fun hu => cl386 hu p15
    let p17 := of_not_ne (fun hu => cl110 p11 p16 hu)
    let p18 := fun hu => cl243 hu p17
    let p19 := fun hu => cl277 hu p10
    let p20 := fun hu => cl546 hu p18 p19 p6
    let p21 := fun hu => cl288 hu p13
    let p22 := of_not_ne (fun hu => cl38 p20 hu p21)
    let p23 := fun hu => cl236 hu p22
    let p24 := of_not_ne (fun hu => cl22 hu p23 p18)
    let p25 := fun hu => cl238 p24 hu
    let p26 := fun hu => cl255 hu p17
    let p27 := of_not_ne (fun hu => cl26 p0 hu p26)
    let p28 := fun hu => cl245 p27 hu
    let p29 := fun hu => cl400 hu p10
    let p30 := fun hu => cl284 p22 hu
    let p31 := of_not_ne (fun hu => cl126 p29 p30 hu)
    let p32 := fun hu => cl309 hu p31
    cl50 p25 p28 p32
  have cl562 : col 39 = 0 → col 27 ≠ 2 → col 36 ≠ 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl388 hu a0
    let p1 := of_not_ne (fun hu => cl110 p0 hu a1)
    let p2 := fun hu => cl386 p1 hu
    let p3 := fun hu => cl412 hu a0
    let p4 := of_not_ne (fun hu => cl146 p3 a2 hu)
    let p5 := fun hu => cl396 hu p4
    cl118 a3 p2 p5
  have cl563 : col 8 ≠ 1 → col 39 ≠ 0 → col 23 = 1 → col 11 = 2 → col 0 ≠ 2 → col 42 = 1 → col 6 ≠ 0 → col 26 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl188 hu a5
    let p1 := of_not_ne (fun hu => cl2 hu p0 a4)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl184 p1 hu
    let p4 := fun hu => cl303 a3 hu
    let p5 := fun hu => cl297 a3 hu
    let p6 := fun hu => cl181 p1 hu
    let p7 := of_not_ne (fun hu => cl559 a0 a1 a7 p4 p5 hu a6 a4 a5 p6)
    let p8 := fun hu => cl84 p7 hu
    let p9 := of_not_ne (fun hu => cl465 a2 p3 hu p8 p5)
    let p10 := fun hu => cl200 p9 hu
    let p11 := of_not_ne (fun hu => cl70 p2 p10 hu)
    let p12 := of_not_ne (fun hu => cl558 hu a0 a1 a7 p4 p5 a6 a4 a5 p6)
    let p13 := fun hu => cl234 p12 hu
    let p14 := of_not_ne (fun hu => cl34 hu a0 p13)
    let p15 := fun hu => cl271 p14 hu
    let p16 := fun hu => cl380 hu a5
    let p17 := of_not_ne (fun hu => cl102 p15 p16 hu)
    cl333 p11 p17
  have cl564 : col 23 ≠ 0 → col 11 = 2 → col 0 ≠ 2 → col 42 = 1 → col 6 ≠ 0 → col 29 ≠ 0 → col 26 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl300 a1 hu
    let p1 := of_not_ne (fun hu => cl94 a0 hu p0)
    let p2 := fun hu => cl188 hu a3
    let p3 := of_not_ne (fun hu => cl2 hu p2 a2)
    let p4 := fun hu => cl184 p3 hu
    let p5 := fun hu => cl49 hu a1
    let p6 := fun hu => cl303 a1 hu
    let p7 := fun hu => cl459 hu a0 p5 p6
    let p8 := of_not_ne (fun hu => cl26 a4 p7 hu)
    let p9 := fun hu => cl255 p8 hu
    let p10 := fun hu => cl416 hu a3
    let p11 := fun hu => cl562 hu p9 p10 a5
    let p12 := of_not_ne (fun hu => cl563 hu p11 p1 a1 a2 a3 a4 a6)
    let p13 := fun hu => cl275 p12 hu
    let p14 := of_not_ne (fun hu => cl106 a6 p13 hu)
    let p15 := fun hu => cl357 hu p14
    let p16 := fun hu => cl297 a1 hu
    let p17 := of_not_ne (fun hu => cl465 p1 p4 hu p15 p16)
    let p18 := fun hu => cl178 p3 hu
    let p19 := fun hu => cl336 hu p14
    let p20 := of_not_ne (fun hu => cl70 p18 hu p19)
    cl200 p17 p20
  have cl565 : col 39 = 0 → col 42 = 1 → col 6 ≠ 0 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl416 hu a1
    let p1 := of_not_ne (fun hu => cl562 a0 hu p0 a3)
    let p2 := fun hu => cl243 hu p1
    let p3 := fun hu => cl277 hu a0
    let p4 := fun hu => cl380 hu a1
    let p5 := fun hu => cl546 hu p2 p3 p4
    let p6 := fun hu => cl412 hu a0
    let p7 := of_not_ne (fun hu => cl146 p6 p0 hu)
    let p8 := fun hu => cl288 hu p7
    let p9 := of_not_ne (fun hu => cl38 p5 hu p8)
    let p10 := fun hu => cl236 hu p9
    let p11 := of_not_ne (fun hu => cl22 hu p10 p2)
    let p12 := fun hu => cl238 p11 hu
    let p13 := fun hu => cl255 hu p1
    let p14 := of_not_ne (fun hu => cl26 a2 hu p13)
    let p15 := fun hu => cl245 p14 hu
    let p16 := fun hu => cl400 hu a0
    let p17 := fun hu => cl284 p9 hu
    let p18 := of_not_ne (fun hu => cl126 p16 p17 hu)
    let p19 := fun hu => cl309 hu p18
    cl50 p12 p15 p19
  have cl567 : col 18 ≠ 1 → col 11 ≠ 2 → col 0 ≠ 2 → col 26 ≠ 0 → col 31 ≠ 1 → col 8 ≠ 1 → col 5 ≠ 2 → col 42 = 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl188 hu a7
    let p1 := of_not_ne (fun hu => cl2 hu p0 a2)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl416 hu a7
    let p4 := fun hu => cl380 hu a7
    let p5 := fun hu => cl181 p1 hu
    let p6 := fun hu => cl550 a1 hu a0 p2 a2 p3 p4 a8 p5
    let p7 := of_not_ne (fun hu => cl532 a3 a5 a2 p6 a1 a0 p5 hu)
    let p8 := fun hu => cl333 hu p7
    let p9 := fun hu => cl529 hu p8 p6 a1 a0 p5 a2
    let p10 := of_not_ne (fun hu => cl106 a3 p9 hu)
    let p11 := fun hu => cl384 p10 hu
    let p12 := of_not_ne (fun hu => cl126 hu a4 p11)
    let p13 := fun hu => cl283 hu p12
    let p14 := fun hu => cl273 hu p7
    let p15 := of_not_ne (fun hu => cl34 hu a5 p14)
    let p16 := fun hu => cl232 hu p15
    let p17 := of_not_ne (fun hu => cl22 p16 hu a6)
    let p18 := fun hu => cl236 p17 hu
    let p19 := fun hu => cl282 hu p7
    cl38 p13 p18 p19
  have cl569 : col 8 = 2 → col 17 ≠ 2 → col 26 ≠ 0 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl273 a0 hu
    let p1 := of_not_ne (fun hu => cl102 hu a3 p0)
    let p2 := fun hu => cl331 hu p1
    let p3 := fun hu => cl276 a0 hu
    let p4 := of_not_ne (fun hu => cl106 a2 hu p3)
    let p5 := fun hu => cl335 hu p4
    cl70 p2 p5 a1
  have cl570 : col 8 = 0 → col 31 ≠ 1 → col 18 ≠ 1 → col 35 ≠ 2 → col 26 ≠ 0 → col 27 = 2 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl232 hu a0
    let p1 := fun hu => cl243 hu a5
    let p2 := of_not_ne (fun hu => cl22 p0 hu p1)
    let p3 := fun hu => cl236 p2 hu
    let p4 := fun hu => cl271 a0 hu
    let p5 := of_not_ne (fun hu => cl102 p4 a6 hu)
    let p6 := fun hu => cl282 hu p5
    let p7 := of_not_ne (fun hu => cl38 hu p3 p6)
    let p8 := fun hu => cl283 p7 hu
    let p9 := of_not_ne (fun hu => cl126 p8 a1 hu)
    let p10 := of_not_ne (fun hu => cl556 p9 p3 a4 hu a6)
    let p11 := fun hu => cl199 hu p10
    let p12 := fun hu => cl384 hu p9
    let p13 := of_not_ne (fun hu => cl106 a4 hu p12)
    let p14 := fun hu => cl239 p2 hu
    let p15 := of_not_ne (fun hu => cl492 p13 hu p8 p14)
    let p16 := fun hu => cl204 hu p15
    let p17 := of_not_ne (fun hu => cl10 p11 hu p16)
    let p18 := fun hu => cl209 p17 hu
    let p19 := of_not_ne (fun hu => cl142 hu p18 a3)
    let p20 := fun hu => cl343 hu p19
    let p21 := fun hu => cl309 hu p9
    let p22 := of_not_ne (fun hu => cl50 hu p14 p21)
    let p23 := fun hu => cl244 hu p22
    let p24 := fun hu => cl255 hu a5
    let p25 := of_not_ne (fun hu => cl26 p23 hu p24)
    let p26 := fun hu => cl248 p25 hu
    let p27 := fun hu => cl354 p15 hu
    let p28 := of_not_ne (fun hu => cl94 hu p26 p27)
    let p29 := fun hu => cl370 p28 hu
    let p30 := fun hu => cl206 p17 hu
    let p31 := of_not_ne (fun hu => cl114 p29 p30 hu)
    let p32 := fun hu => cl342 hu p31
    cl74 p20 a2 p32
  have cl571 : col 31 ≠ 1 → col 18 ≠ 1 → col 0 = 2 → col 26 ≠ 0 → col 27 = 2 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl186 a2 hu
    let p1 := fun hu => cl570 hu a0 a1 p0 a3 a4 a5
    let p2 := fun hu => cl180 a2 hu
    let p3 := fun hu => cl569 hu p2 a3 a5
    let p4 := of_not_ne (fun hu => cl34 p1 hu p3)
    let p5 := fun hu => cl278 p4 hu
    let p6 := fun hu => cl390 a4 hu
    let p7 := of_not_ne (fun hu => cl158 hu p5 p6)
    let p8 := fun hu => cl400 hu p7
    let p9 := fun hu => cl275 p4 hu
    let p10 := of_not_ne (fun hu => cl106 a3 p9 hu)
    let p11 := fun hu => cl384 p10 hu
    cl126 p8 a0 p11
  have cl572 : col 31 = 1 → col 27 = 2 → col 42 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl243 hu a1
    let p1 := fun hu => cl401 a0 hu
    let p2 := fun hu => cl390 a1 hu
    let p3 := of_not_ne (fun hu => cl158 hu p1 p2)
    let p4 := fun hu => cl277 hu p3
    let p5 := fun hu => cl380 hu a2
    let p6 := fun hu => cl546 hu p0 p4 p5
    let p7 := fun hu => cl284 hu a0
    let p8 := of_not_ne (fun hu => cl38 p6 p7 hu)
    let p9 := fun hu => cl412 hu p3
    let p10 := fun hu => cl416 hu a2
    let p11 := of_not_ne (fun hu => cl146 p9 p10 hu)
    cl288 p8 p11
  have cl573 : col 27 = 2 → col 31 ≠ 2 → col 39 ≠ 1 → col 42 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl572 hu a0 a3
    let p1 := of_not_ne (fun hu => cl126 hu p0 a1)
    let p2 := fun hu => cl390 a0 hu
    let p3 := of_not_ne (fun hu => cl158 hu a2 p2)
    cl400 p1 p3
  have cl574 : col 43 = 0 → col 33 = 1 → col 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl317 hu a1
    let p1 := fun hu => cl446 hu
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl313 p2 hu
    let p4 := fun hu => cl421 hu a0
    let p5 := fun hu => cl410 a1 hu
    let p6 := of_not_ne (fun hu => cl154 p4 p5 hu)
    let p7 := fun hu => cl399 hu p6
    let p8 := of_not_ne (fun hu => cl122 p3 hu p7)
    let p9 := fun hu => cl329 hu p8
    let p10 := fun hu => cl436 hu
    let p11 := of_not_ne (fun hu => cl66 hu p9 p10)
    let p12 := fun hu => cl325 p11 hu
    let p13 := fun hu => cl196 hu a0
    let p14 := fun hu => cl194 hu p8
    let p15 := of_not_ne (fun hu => cl6 p13 p14 hu)
    let p16 := fun hu => cl192 p15 hu
    cl90 p12 a2 p16
  have cl575 : col 33 = 1 → col 22 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl317 hu a0
    let p1 := fun hu => cl446 hu
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl313 p2 hu
    let p4 := fun hu => cl319 p2 hu
    let p5 := fun hu => cl574 hu a0 a1
    let p6 := fun hu => cl448 hu
    let p7 := of_not_ne (fun hu => cl174 p5 hu p6)
    let p8 := fun hu => cl425 hu p7
    let p9 := of_not_ne (fun hu => cl162 p4 p8 hu)
    let p10 := fun hu => cl363 hu p9
    let p11 := of_not_ne (fun hu => cl90 hu a1 p10)
    let p12 := fun hu => cl325 hu p11
    let p13 := fun hu => cl436 hu
    let p14 := of_not_ne (fun hu => cl66 p12 hu p13)
    let p15 := fun hu => cl329 p14 hu
    let p16 := fun hu => cl190 hu p11
    let p17 := fun hu => cl197 hu p7
    let p18 := of_not_ne (fun hu => cl6 p16 p17 hu)
    let p19 := fun hu => cl195 p18 hu
    cl122 p3 p15 p19
  have cl576 : col 18 = 1 → col 29 ≠ 0 → col 6 ≠ 1 → col 27 ≠ 2 → col 19 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl338 a0 hu
    let p1 := of_not_ne (fun hu => cl78 hu p0 a4)
    let p2 := fun hu => cl349 p1 hu
    let p3 := of_not_ne (fun hu => cl134 p2 a5 hu)
    let p4 := fun hu => cl393 hu p3
    let p5 := of_not_ne (fun hu => cl118 a1 hu p4)
    let p6 := fun hu => cl386 hu p5
    let p7 := of_not_ne (fun hu => cl110 hu p6 a3)
    let p8 := fun hu => cl253 hu p7
    let p9 := fun hu => cl347 a0 hu
    let p10 := fun hu => cl408 p3 hu
    let p11 := of_not_ne (fun hu => cl150 hu p9 p10)
    let p12 := fun hu => cl376 hu p11
    let p13 := fun hu => cl374 hu p5
    let p14 := of_not_ne (fun hu => cl98 p12 p13 hu)
    let p15 := fun hu => cl252 hu p14
    cl26 p8 a2 p15
  have cl577 : col 5 ≠ 1 → col 18 = 2 → col 26 ≠ 0 → col 6 ≠ 0 → col 5 ≠ 0 → col 24 ≠ 1 → col 39 ≠ 0 → col 17 ≠ 2 → col 31 ≠ 2 → col 27 ≠ 2 → col 36 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl22 a4 a0 hu)
    let p1 := fun hu => cl237 p0 hu
    let p2 := fun hu => cl541 hu a6 p1 a10
    let p3 := of_not_ne (fun hu => cl126 hu p2 a8)
    let p4 := fun hu => cl307 hu p3
    let p5 := fun hu => cl466 hu p4 a0 a9
    let p6 := of_not_ne (fun hu => cl26 a3 p5 hu)
    let p7 := fun hu => cl252 p6 hu
    let p8 := of_not_ne (fun hu => cl98 hu a5 p7)
    let p9 := fun hu => cl301 hu p8
    let p10 := fun hu => cl297 hu a1
    let p11 := of_not_ne (fun hu => cl46 p9 hu p10)
    let p12 := fun hu => cl299 p11 hu
    let p13 := fun hu => cl249 p6 hu
    let p14 := of_not_ne (fun hu => cl94 hu p12 p13)
    let p15 := fun hu => cl370 p14 hu
    let p16 := fun hu => cl342 a1 hu
    let p17 := of_not_ne (fun hu => cl114 p15 hu p16)
    let p18 := fun hu => cl206 hu p17
    let p19 := of_not_ne (fun hu => cl462 p6 p12 p4 hu)
    let p20 := fun hu => cl204 hu p19
    let p21 := of_not_ne (fun hu => cl10 hu p18 p20)
    let p22 := fun hu => cl357 p19 hu
    let p23 := of_not_ne (fun hu => cl106 a2 hu p22)
    let p24 := fun hu => cl335 hu p23
    let p25 := of_not_ne (fun hu => cl70 hu p24 a7)
    cl199 p21 p25
  have cl578 : col 5 = 1 → col 8 ≠ 2 → col 9 ≠ 0 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl233 a0 hu
    let p1 := of_not_ne (fun hu => cl34 hu p0 a1)
    let p2 := fun hu => cl271 p1 hu
    let p3 := fun hu => cl236 a0 hu
    let p4 := of_not_ne (fun hu => cl38 a2 p3 hu)
    let p5 := fun hu => cl282 p4 hu
    cl102 p2 a3 p5
  have cl579 : col 20 ≠ 2 → col 6 = 2 → col 2 ≠ 1 → col 12 ≠ 0 → col 35 ≠ 0 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl462 a1 hu a3 a0)
    cl465 p0 a4 a2 a0 a5
  have cl582 : col 18 = 1 → col 35 ≠ 0 → col 33 ≠ 0 → col 0 ≠ 1 → col 42 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl344 a0 hu
    let p1 := of_not_ne (fun hu => cl142 a1 p0 hu)
    let p2 := fun hu => cl186 hu p1
    let p3 := of_not_ne (fun hu => cl2 hu a3 p2)
    let p4 := fun hu => cl187 p3 hu
    let p5 := of_not_ne (fun hu => cl170 p4 hu a4)
    let p6 := fun hu => cl368 hu p5
    let p7 := fun hu => cl575 hu p6
    let p8 := fun hu => cl181 p3 hu
    let p9 := fun hu => cl338 a0 hu
    let p10 := of_not_ne (fun hu => cl78 p8 p9 hu)
    let p11 := fun hu => cl351 p10 hu
    cl134 a2 p7 p11
  have cl583 : col 18 = 0 → col 33 ≠ 0 → col 0 ≠ 1 → col 42 ≠ 2 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl337 a0 hu
    let p1 := fun hu => cl346 a0 hu
    let p2 := of_not_ne (fun hu => cl150 p1 a4 hu)
    let p3 := fun hu => cl408 hu p2
    let p4 := of_not_ne (fun hu => cl134 a1 hu p3)
    let p5 := fun hu => cl350 hu p4
    let p6 := of_not_ne (fun hu => cl78 p0 p5 hu)
    let p7 := fun hu => cl183 hu p6
    let p8 := of_not_ne (fun hu => cl2 hu a2 p7)
    let p9 := of_not_ne (fun hu => cl575 p4 hu)
    let p10 := fun hu => cl368 p9 hu
    let p11 := of_not_ne (fun hu => cl170 hu p10 a3)
    cl187 p8 p11
  have cl584 : col 18 = 1 → col 33 ≠ 0 → col 17 = 1 → col 20 ≠ 0 → col 42 ≠ 2 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl341 a0 hu
    let p1 := fun hu => cl179 hu a2
    let p2 := of_not_ne (fun hu => cl582 a0 hu a1 p1 a4)
    let p3 := fun hu => cl208 hu p2
    let p4 := fun hu => cl200 hu a2
    let p5 := of_not_ne (fun hu => cl10 p3 p4 hu)
    let p6 := fun hu => cl207 p5 hu
    let p7 := of_not_ne (fun hu => cl114 hu p0 p6)
    let p8 := fun hu => cl370 hu p7
    let p9 := fun hu => cl204 p5 hu
    let p10 := of_not_ne (fun hu => cl82 a3 hu p9)
    let p11 := fun hu => cl353 p10 hu
    cl94 p8 p11 a5
  have cl585 : col 18 = 2 → col 2 ≠ 1 → col 20 ≠ 0 → col 23 ≠ 2 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl297 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a4 p0)
    let p2 := fun hu => cl298 p1 hu
    let p3 := of_not_ne (fun hu => cl94 p2 hu a3)
    let p4 := fun hu => cl371 p3 hu
    let p5 := fun hu => cl342 a0 hu
    let p6 := of_not_ne (fun hu => cl114 hu p4 p5)
    let p7 := fun hu => cl205 hu p6
    let p8 := fun hu => cl353 hu p3
    let p9 := of_not_ne (fun hu => cl82 a2 p8 hu)
    let p10 := fun hu => cl204 hu p9
    cl10 p7 a1 p10
  have cl586 : col 39 = 1 → col 29 ≠ 1 → col 0 = 2 → col 18 = 1 → col 6 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl413 hu a0
    let p1 := fun hu => cl389 hu a0
    let p2 := fun hu => cl255 a4 hu
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl385 p3 hu
    let p5 := of_not_ne (fun hu => cl118 p4 a1 hu)
    let p6 := fun hu => cl396 p5 hu
    let p7 := of_not_ne (fun hu => cl146 hu p0 p6)
    let p8 := fun hu => cl415 p7 hu
    let p9 := fun hu => cl29 hu a4
    let p10 := fun hu => cl183 a2 hu
    let p11 := of_not_ne (fun hu => cl576 a3 p4 p9 p2 p10 hu)
    let p12 := of_not_ne (fun hu => cl575 p11 hu)
    let p13 := fun hu => cl368 p12 hu
    let p14 := fun hu => cl189 a2 hu
    cl170 p8 p13 p14
  have cl587 : col 42 = 0 → col 36 ≠ 2 → col 9 ≠ 0 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl415 hu a0
    let p1 := of_not_ne (fun hu => cl146 p0 hu a1)
    let p2 := fun hu => cl287 hu p1
    let p3 := fun hu => cl379 hu a0
    let p4 := of_not_ne (fun hu => cl102 p3 a3 hu)
    let p5 := fun hu => cl282 hu p4
    cl38 a2 p2 p5
  have cl588 : col 36 ≠ 2 → col 9 ≠ 0 → col 42 ≠ 2 → col 19 ≠ 2 → col 25 ≠ 1 → col 18 = 1 → col 6 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl29 hu a6
    let p1 := fun hu => cl255 a6 hu
    let p2 := fun hu => cl587 hu a0 a1 a4
    let p3 := of_not_ne (fun hu => cl170 p2 hu a2)
    let p4 := fun hu => cl368 hu p3
    let p5 := fun hu => cl575 hu p4
    let p6 := of_not_ne (fun hu => cl576 a5 hu p0 p1 a3 p5)
    let p7 := fun hu => cl416 hu p3
    let p8 := of_not_ne (fun hu => cl146 hu p7 a0)
    cl394 p6 p8
  have cl589 : col 2 = 2 → col 17 = 1 → col 18 = 1 → col 6 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl341 a2 hu
    let p1 := fun hu => cl207 a0 hu
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl370 hu p2
    let p4 := fun hu => cl249 a3 hu
    let p5 := of_not_ne (fun hu => cl94 p3 hu p4)
    let p6 := fun hu => cl353 hu p5
    let p7 := fun hu => cl204 a0 hu
    let p8 := of_not_ne (fun hu => cl82 hu p6 p7)
    let p9 := fun hu => cl304 hu p8
    let p10 := fun hu => cl246 a3 hu
    let p11 := of_not_ne (fun hu => cl50 p9 hu p10)
    let p12 := fun hu => cl308 p11 hu
    let p13 := fun hu => cl355 p8 hu
    let p14 := fun hu => cl335 a1 hu
    let p15 := of_not_ne (fun hu => cl106 p13 p14 hu)
    let p16 := fun hu => cl384 p15 hu
    let p17 := of_not_ne (fun hu => cl126 hu p12 p16)
    let p18 := fun hu => cl400 p17 hu
    let p19 := fun hu => cl283 hu p17
    let p20 := fun hu => cl344 a2 hu
    let p21 := fun hu => cl210 a0 hu
    let p22 := of_not_ne (fun hu => cl142 hu p20 p21)
    let p23 := fun hu => cl184 hu p22
    let p24 := fun hu => cl179 hu a1
    let p25 := of_not_ne (fun hu => cl2 p23 p24 hu)
    let p26 := fun hu => cl189 p25 hu
    let p27 := fun hu => cl183 p25 hu
    let p28 := fun hu => cl332 a1 hu
    let p29 := of_not_ne (fun hu => cl588 hu p19 p26 p27 p28 a2 a3)
    let p30 := fun hu => cl414 p29 hu
    let p31 := of_not_ne (fun hu => cl158 p18 hu p30)
    let p32 := of_not_ne (fun hu => cl586 p31 hu p25 a2 a3)
    let p33 := fun hu => cl119 hu p32
    let p34 := fun hu => cl29 hu a3
    let p35 := fun hu => cl255 a3 hu
    let p36 := fun hu => cl392 p32 hu
    cl576 a2 p33 p34 p35 p27 p36
  have cl590 : col 31 = 0 → col 17 = 1 → col 36 = 2 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl382 hu a0
    let p1 := fun hu => cl335 a1 hu
    let p2 := of_not_ne (fun hu => cl106 p0 p1 hu)
    let p3 := fun hu => cl357 hu p2
    let p4 := fun hu => cl400 a0 hu
    let p5 := of_not_ne (fun hu => cl158 p4 hu a3)
    let p6 := fun hu => cl389 hu p5
    let p7 := fun hu => cl278 hu p5
    let p8 := fun hu => cl73 a1 hu
    let p9 := fun hu => cl332 a1 hu
    let p10 := fun hu => cl569 hu p8 p0 p9
    let p11 := of_not_ne (fun hu => cl34 hu p7 p10)
    let p12 := fun hu => cl232 hu p11
    let p13 := fun hu => cl283 hu a0
    let p14 := fun hu => cl578 hu p10 p13 p9
    let p15 := of_not_ne (fun hu => cl22 p12 p14 hu)
    let p16 := fun hu => cl243 p15 hu
    let p17 := of_not_ne (fun hu => cl110 hu p6 p16)
    let p18 := fun hu => cl253 hu p17
    let p19 := fun hu => cl307 hu a0
    let p20 := fun hu => cl466 hu p19 p14 p16
    let p21 := of_not_ne (fun hu => cl26 p18 p20 hu)
    let p22 := fun hu => cl200 hu a1
    let p23 := fun hu => cl385 p17 hu
    let p24 := fun hu => cl396 hu a2
    let p25 := of_not_ne (fun hu => cl118 p23 hu p24)
    let p26 := fun hu => cl374 hu p25
    let p27 := fun hu => cl128 a0 hu
    let p28 := fun hu => cl149 hu a2
    let p29 := fun hu => cl577 p14 hu p0 p18 p12 p26 p4 p8 p27 p16 p28
    let p30 := of_not_ne (fun hu => cl579 p3 p21 p22 p19 hu p29)
    let p31 := fun hu => cl343 hu p30
    let p32 := fun hu => cl240 p15 hu
    let p33 := of_not_ne (fun hu => cl50 p19 hu p32)
    let p34 := fun hu => cl305 p33 hu
    let p35 := of_not_ne (fun hu => cl82 hu p34 p3)
    let p36 := fun hu => cl202 hu p35
    let p37 := of_not_ne (fun hu => cl10 p36 p22 hu)
    let p38 := fun hu => cl589 p37 a1 hu p21
    cl74 p31 p38 p29
  have cl591 : col 29 ≠ 0 → col 6 = 2 → col 26 = 0 → col 31 ≠ 0 → col 25 ≠ 1 → col 36 ≠ 1 → col 42 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl28 hu a1
    let p1 := fun hu => cl553 a2 p0 hu a0
    let p2 := of_not_ne (fun hu => cl170 hu p1 a6)
    let p3 := fun hu => cl379 hu p2
    let p4 := fun hu => cl274 hu a2
    let p5 := fun hu => cl547 hu a2 p0 a5 a4 a0
    let p6 := fun hu => cl552 hu p5 a3 p0 a5
    let p7 := of_not_ne (fun hu => cl34 p4 p6 hu)
    let p8 := fun hu => cl273 p7 hu
    cl102 p3 a4 p8
  have cl592 : col 6 = 2 → col 18 ≠ 2 → col 26 = 0 → col 31 ≠ 0 → col 17 = 1 → col 36 ≠ 1 → col 42 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl332 a4 hu
    let p1 := of_not_ne (fun hu => cl591 hu a0 a2 a3 p0 a5 a6)
    let p2 := fun hu => cl391 p1 hu
    let p3 := fun hu => cl355 hu a2
    let p4 := fun hu => cl249 a0 hu
    let p5 := fun hu => cl584 hu p2 a4 p3 a6 p4
    let p6 := of_not_ne (fun hu => cl74 hu p5 a1)
    let p7 := fun hu => cl179 hu a4
    let p8 := fun hu => cl373 hu p1
    let p9 := fun hu => cl252 a0 hu
    let p10 := of_not_ne (fun hu => cl98 p8 hu p9)
    let p11 := fun hu => cl377 p10 hu
    cl583 p6 p2 p7 a6 p11
  have cl593 : col 12 = 2 → col 8 ≠ 0 → col 31 ≠ 0 → col 25 ≠ 1 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl240 hu a0
    let p1 := fun hu => cl546 hu p0 a1 a3
    let p2 := of_not_ne (fun hu => cl38 p1 hu a4)
    let p3 := fun hu => cl309 a0 hu
    let p4 := of_not_ne (fun hu => cl126 a2 hu p3)
    cl284 p2 p4
  have cl594 : col 12 = 0 → col 8 ≠ 0 → col 29 = 0 → col 6 ≠ 2 → col 25 ≠ 1 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl238 hu a0
    let p1 := fun hu => cl244 hu a0
    let p2 := of_not_ne (fun hu => cl26 p1 hu a3)
    let p3 := fun hu => cl373 hu a2
    let p4 := fun hu => cl119 a2 hu
    let p5 := of_not_ne (fun hu => cl474 p2 p3 hu p4)
    let p6 := fun hu => cl243 hu p5
    let p7 := of_not_ne (fun hu => cl22 p0 hu p6)
    let p8 := fun hu => cl546 hu p6 a1 a4
    let p9 := of_not_ne (fun hu => cl38 p8 hu a5)
    cl236 p7 p9
  have cl595 : col 18 = 0 → col 11 ≠ 1 → col 29 = 0 → col 0 ≠ 1 → col 42 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl373 hu a2
    let p1 := fun hu => cl391 a2 hu
    let p2 := of_not_ne (fun hu => cl583 a0 p1 a3 a4 hu)
    let p3 := fun hu => cl377 hu p2
    let p4 := fun hu => cl295 hu a0
    let p5 := of_not_ne (fun hu => cl46 p4 a1 hu)
    let p6 := fun hu => cl303 p5 hu
    cl98 p0 p3 p6
  have cl596 : col 26 = 0 → col 29 = 0 → col 6 ≠ 2 → col 31 ≠ 0 → col 17 = 1 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl274 hu a0
    let p1 := fun hu => cl332 a4 hu
    let p2 := fun hu => cl288 hu a5
    let p3 := fun hu => cl594 hu p0 a1 a2 p1 p2
    let p4 := fun hu => cl593 hu p0 a3 p1 p2
    let p5 := of_not_ne (fun hu => cl50 p3 hu p4)
    let p6 := fun hu => cl245 hu p5
    let p7 := of_not_ne (fun hu => cl26 hu p6 a2)
    let p8 := fun hu => cl247 p7 hu
    let p9 := fun hu => cl355 hu a0
    let p10 := fun hu => cl305 p5 hu
    let p11 := of_not_ne (fun hu => cl82 p9 p10 hu)
    let p12 := fun hu => cl354 p11 hu
    let p13 := of_not_ne (fun hu => cl94 p8 hu p12)
    let p14 := fun hu => cl299 hu p13
    let p15 := fun hu => cl179 hu a4
    let p16 := fun hu => cl417 a5 hu
    let p17 := fun hu => cl595 hu p14 a1 p15 p16
    let p18 := fun hu => cl391 a1 hu
    let p19 := fun hu => cl584 hu p18 a4 p9 p16 p12
    let p20 := fun hu => cl200 hu a4
    let p21 := fun hu => cl585 hu p20 p9 p12 p14
    cl74 p17 p19 p21
  have cl597 : col 29 = 0 → col 6 ≠ 2 → col 31 ≠ 0 → col 17 = 1 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl596 hu a0 a1 a2 a3 a4
    let p1 := fun hu => cl335 a3 hu
    let p2 := of_not_ne (fun hu => cl106 p0 p1 hu)
    let p3 := fun hu => cl384 p2 hu
    let p4 := of_not_ne (fun hu => cl126 a2 hu p3)
    let p5 := fun hu => cl288 hu a4
    let p6 := fun hu => cl149 hu a4
    let p7 := of_not_ne (fun hu => cl541 p4 hu p5 p6)
    let p8 := fun hu => cl277 hu p7
    let p9 := fun hu => cl332 a3 hu
    let p10 := fun hu => cl594 hu p8 a0 a1 p9 p5
    let p11 := fun hu => cl308 hu p4
    let p12 := fun hu => cl593 hu p8 a2 p9 p5
    cl50 p10 p11 p12
  have cl598 : col 31 = 1 → col 29 ≠ 0 → col 25 ≠ 1 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl284 hu a0
    let p1 := fun hu => cl288 hu a3
    let p2 := of_not_ne (fun hu => cl38 hu p0 p1)
    let p3 := fun hu => cl149 hu a3
    let p4 := of_not_ne (fun hu => cl541 a0 hu p1 p3)
    let p5 := of_not_ne (fun hu => cl562 p4 hu p3 a1)
    let p6 := fun hu => cl243 hu p5
    let p7 := fun hu => cl277 hu p4
    cl546 p2 p6 p7 a2
  have cl599 : col 6 = 0 → col 20 ≠ 0 → col 12 ≠ 2 → col 24 ≠ 1 → col 17 = 1 → col 42 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl247 a0 hu
    let p1 := fun hu => cl244 a0 hu
    let p2 := of_not_ne (fun hu => cl50 p1 hu a2)
    let p3 := fun hu => cl305 p2 hu
    let p4 := of_not_ne (fun hu => cl82 a1 p3 hu)
    let p5 := fun hu => cl354 p4 hu
    let p6 := of_not_ne (fun hu => cl94 p0 hu p5)
    let p7 := fun hu => cl299 hu p6
    let p8 := fun hu => cl250 a0 hu
    let p9 := of_not_ne (fun hu => cl98 p8 a3 hu)
    let p10 := fun hu => cl303 hu p9
    let p11 := of_not_ne (fun hu => cl46 hu p7 p10)
    let p12 := fun hu => cl295 p11 hu
    let p13 := fun hu => cl200 hu a4
    let p14 := fun hu => cl585 hu p13 a1 p5 p7
    let p15 := of_not_ne (fun hu => cl74 p12 hu p14)
    let p16 := fun hu => cl204 hu p4
    let p17 := of_not_ne (fun hu => cl10 hu p13 p16)
    let p18 := fun hu => cl208 p17 hu
    let p19 := fun hu => cl179 hu a4
    let p20 := of_not_ne (fun hu => cl582 p15 p18 hu p19 a5)
    let p21 := fun hu => cl347 p15 hu
    let p22 := fun hu => cl378 p9 hu
    let p23 := of_not_ne (fun hu => cl150 hu p21 p22)
    cl406 p20 p23
  have cl600 : col 29 ≠ 0 → col 17 = 1 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl335 a1 hu
    let p1 := fun hu => cl414 a2 hu
    let p2 := fun hu => cl590 hu a1 a2 p1
    let p3 := fun hu => cl332 a1 hu
    let p4 := fun hu => cl598 hu a0 p3 a2
    let p5 := of_not_ne (fun hu => cl126 p2 p4 hu)
    let p6 := fun hu => cl384 hu p5
    let p7 := of_not_ne (fun hu => cl106 hu p0 p6)
    let p8 := fun hu => cl355 hu p7
    let p9 := fun hu => cl309 hu p5
    let p10 := fun hu => cl396 hu a2
    let p11 := of_not_ne (fun hu => cl118 a0 hu p10)
    let p12 := fun hu => cl374 hu p11
    let p13 := fun hu => cl417 a2 hu
    let p14 := fun hu => cl599 hu p8 p9 p12 a1 p13
    let p15 := fun hu => cl553 p7 p14 hu a0
    let p16 := of_not_ne (fun hu => cl170 hu p15 p13)
    let p17 := fun hu => cl379 hu p16
    let p18 := fun hu => cl274 hu p7
    let p19 := fun hu => cl149 hu a2
    let p20 := fun hu => cl547 hu p7 p14 p19 p3 a0
    let p21 := fun hu => cl552 hu p20 p2 p14 p19
    let p22 := of_not_ne (fun hu => cl34 p18 p21 hu)
    let p23 := fun hu => cl273 p22 hu
    cl102 p17 p3 p23
  have cl601 : col 26 = 0 → col 17 = 1 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl600 hu a1 a2)
    let p1 := fun hu => cl382 a0 hu
    let p2 := of_not_ne (fun hu => cl597 p0 hu p1 a1 a2)
    let p3 := fun hu => cl149 hu a2
    let p4 := fun hu => cl417 a2 hu
    let p5 := of_not_ne (fun hu => cl592 p2 hu a0 p1 a1 p3 p4)
    let p6 := fun hu => cl200 hu a1
    let p7 := fun hu => cl355 hu a0
    let p8 := fun hu => cl249 p2 hu
    let p9 := fun hu => cl373 hu p0
    let p10 := fun hu => cl252 p2 hu
    let p11 := of_not_ne (fun hu => cl98 p9 hu p10)
    let p12 := fun hu => cl302 hu p11
    cl585 p5 p6 p7 p8 p12
  have cl602 : col 17 = 1 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl600 hu a0 a1)
    let p1 := fun hu => cl391 p0 hu
    let p2 := fun hu => cl179 hu a0
    let p3 := fun hu => cl417 a1 hu
    let p4 := fun hu => cl373 hu p0
    let p5 := fun hu => cl414 a1 hu
    let p6 := fun hu => cl590 hu a0 a1 p5
    let p7 := of_not_ne (fun hu => cl597 p0 hu p6 a0 a1)
    let p8 := fun hu => cl252 p7 hu
    let p9 := of_not_ne (fun hu => cl98 p4 hu p8)
    let p10 := fun hu => cl377 p9 hu
    let p11 := fun hu => cl583 hu p1 p2 p3 p10
    let p12 := fun hu => cl601 hu a0 a1
    let p13 := fun hu => cl335 a0 hu
    let p14 := of_not_ne (fun hu => cl106 p12 p13 hu)
    let p15 := fun hu => cl384 p14 hu
    let p16 := of_not_ne (fun hu => cl126 p6 hu p15)
    let p17 := fun hu => cl308 hu p16
    let p18 := fun hu => cl246 p7 hu
    let p19 := of_not_ne (fun hu => cl50 hu p17 p18)
    let p20 := fun hu => cl304 p19 hu
    let p21 := fun hu => cl249 p7 hu
    let p22 := fun hu => cl584 hu p1 a0 p20 p3 p21
    let p23 := fun hu => cl200 hu a0
    let p24 := fun hu => cl302 hu p9
    let p25 := fun hu => cl585 hu p23 p20 p21 p24
    cl74 p11 p22 p25
  have cl603 : col 26 = 2 → col 31 ≠ 0 → col 20 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl357 hu a0
    let p1 := of_not_ne (fun hu => cl82 a2 hu p0)
    let p2 := fun hu => cl353 p1 hu
    let p3 := fun hu => cl305 hu p1
    let p4 := fun hu => cl384 a0 hu
    let p5 := of_not_ne (fun hu => cl126 a1 hu p4)
    let p6 := fun hu => cl288 hu a3
    let p7 := fun hu => cl149 hu a3
    let p8 := of_not_ne (fun hu => cl541 p5 hu p6 p7)
    let p9 := fun hu => cl277 hu p8
    let p10 := fun hu => cl276 hu a0
    let p11 := of_not_ne (fun hu => cl34 p9 hu p10)
    let p12 := fun hu => cl272 p11 hu
    let p13 := fun hu => cl593 hu p9 a1 p12 p6
    let p14 := of_not_ne (fun hu => cl50 hu p3 p13)
    let p15 := of_not_ne (fun hu => cl598 p5 hu p12 a3)
    let p16 := of_not_ne (fun hu => cl594 p14 p9 p15 hu p12 p6)
    let p17 := fun hu => cl249 p16 hu
    let p18 := of_not_ne (fun hu => cl94 hu p2 p17)
    let p19 := fun hu => cl370 p18 hu
    let p20 := fun hu => cl602 hu a3
    let p21 := fun hu => cl336 hu a0
    let p22 := of_not_ne (fun hu => cl70 hu p20 p21)
    let p23 := fun hu => cl199 hu p22
    let p24 := fun hu => cl203 hu p1
    let p25 := of_not_ne (fun hu => cl10 p23 p24 hu)
    let p26 := fun hu => cl207 p25 hu
    let p27 := of_not_ne (fun hu => cl114 p19 hu p26)
    let p28 := fun hu => cl341 hu p27
    let p29 := fun hu => cl373 hu p15
    let p30 := fun hu => cl252 p16 hu
    let p31 := of_not_ne (fun hu => cl98 p29 hu p30)
    let p32 := fun hu => cl302 hu p31
    let p33 := fun hu => cl585 hu p24 a2 p17 p32
    let p34 := of_not_ne (fun hu => cl74 hu p28 p33)
    let p35 := fun hu => cl391 p15 hu
    let p36 := fun hu => cl417 a3 hu
    let p37 := fun hu => cl377 p31 hu
    let p38 := of_not_ne (fun hu => cl583 p34 p35 hu p36 p37)
    let p39 := fun hu => cl108 hu a0
    let p40 := fun hu => cl337 p34 hu
    let p41 := of_not_ne (fun hu => cl507 p14 p20 p28 p39 p4 p40 hu)
    cl5 p38 p41
  have cl605 : col 22 = 2 → col 33 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl316 hu a1
    let p1 := fun hu => cl446 hu
    let p2 := of_not_ne (fun hu => cl58 p0 hu p1)
    let p3 := fun hu => cl320 p2 hu
    let p4 := fun hu => cl363 a0 hu
    let p5 := of_not_ne (fun hu => cl162 hu p3 p4)
    let p6 := fun hu => cl424 p5 hu
    let p7 := fun hu => cl448 hu
    let p8 := of_not_ne (fun hu => cl174 p6 hu p7)
    let p9 := fun hu => cl197 hu p8
    let p10 := fun hu => cl192 hu a0
    let p11 := of_not_ne (fun hu => cl6 hu p9 p10)
    let p12 := fun hu => cl193 p11 hu
    let p13 := fun hu => cl314 p2 hu
    let p14 := fun hu => cl409 a1 hu
    let p15 := fun hu => cl422 hu p8
    let p16 := of_not_ne (fun hu => cl154 p14 p15 hu)
    let p17 := fun hu => cl399 hu p16
    cl122 p12 p13 p17
  have cl606 : col 19 = 2 → col 33 ≠ 1 → col 39 ≠ 0 → col 24 ≠ 2 → col 6 ≠ 0 → col 0 ≠ 2 → col 18 ≠ 2 → col 8 ≠ 1 → col 20 ≠ 0 → col 26 ≠ 0 → col 42 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl80 hu a0
    let p1 := fun hu => cl559 a7 a2 a9 a3 a6 a8 a4 a5 hu p0
    let p2 := of_not_ne (fun hu => cl170 hu p1 a10)
    let p3 := fun hu => cl367 hu p2
    let p4 := fun hu => cl351 a0 hu
    let p5 := of_not_ne (fun hu => cl134 hu a1 p4)
    let p6 := fun hu => cl605 hu p5
    let p7 := of_not_ne (fun hu => cl90 p3 hu p6)
    let p8 := fun hu => cl191 hu p7
    let p9 := fun hu => cl326 hu p7
    let p10 := fun hu => cl436 hu
    let p11 := of_not_ne (fun hu => cl66 hu p9 p10)
    let p12 := fun hu => cl328 p11 hu
    let p13 := fun hu => cl316 hu p5
    let p14 := fun hu => cl446 hu
    let p15 := of_not_ne (fun hu => cl58 p13 hu p14)
    let p16 := fun hu => cl314 p15 hu
    let p17 := of_not_ne (fun hu => cl122 p12 p16 hu)
    let p18 := fun hu => cl195 hu p17
    let p19 := of_not_ne (fun hu => cl6 hu p8 p18)
    let p20 := fun hu => cl196 p19 hu
    let p21 := fun hu => cl409 p5 hu
    let p22 := fun hu => cl399 p17 hu
    let p23 := of_not_ne (fun hu => cl154 p21 hu p22)
    let p24 := fun hu => cl422 p23 hu
    let p25 := fun hu => cl448 hu
    cl174 p20 p24 p25
  have cl608 : col 0 ≠ 2 → col 26 ≠ 0 → col 24 ≠ 2 → col 20 ≠ 0 → col 6 ≠ 0 → col 0 ≠ 0 → col 8 ≠ 1 → col 39 ≠ 0 → col 19 ≠ 0 → col 18 ≠ 2 → col 42 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := of_not_ne (fun hu => cl2 a5 hu a0)
    let p1 := fun hu => cl182 p0 hu
    let p2 := fun hu => cl606 hu a11 a7 a2 a4 a0 a9 a6 a3 a1 a10
    cl78 a8 p1 p2
  have cl609 : col 31 = 0 → col 6 = 1 → col 27 ≠ 2 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl307 hu a0
    let p1 := of_not_ne (fun hu => cl466 a1 p0 hu a2)
    let p2 := fun hu => cl283 hu a0
    let p3 := of_not_ne (fun hu => cl38 p2 hu a3)
    cl236 p1 p3
  have cl610 : col 33 = 0 → col 22 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl605 hu a0
    let p1 := of_not_ne (fun hu => cl90 a1 hu p0)
    let p2 := fun hu => cl191 hu p1
    let p3 := fun hu => cl326 hu p1
    let p4 := fun hu => cl436 hu
    let p5 := of_not_ne (fun hu => cl66 hu p3 p4)
    let p6 := fun hu => cl328 p5 hu
    let p7 := fun hu => cl316 hu a0
    let p8 := fun hu => cl446 hu
    let p9 := of_not_ne (fun hu => cl58 p7 hu p8)
    let p10 := fun hu => cl314 p9 hu
    let p11 := of_not_ne (fun hu => cl122 p6 p10 hu)
    let p12 := fun hu => cl195 hu p11
    let p13 := of_not_ne (fun hu => cl6 hu p2 p12)
    let p14 := fun hu => cl196 p13 hu
    let p15 := fun hu => cl409 a0 hu
    let p16 := fun hu => cl399 p11 hu
    let p17 := of_not_ne (fun hu => cl154 p15 hu p16)
    let p18 := fun hu => cl422 p17 hu
    let p19 := fun hu => cl448 hu
    cl174 p14 p18 p19
  have cl611 : col 27 ≠ 2 → col 20 ≠ 2 → col 2 ≠ 0 → col 31 ≠ 1 → col 27 ≠ 1 → col 6 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl602 hu a6
    let p1 := of_not_ne (fun hu => cl110 hu a4 a0)
    let p2 := fun hu => cl253 hu p1
    let p3 := of_not_ne (fun hu => cl26 p2 hu a5)
    let p4 := fun hu => cl288 hu a6
    let p5 := fun hu => cl609 hu p3 a0 p4
    let p6 := of_not_ne (fun hu => cl126 p5 a3 hu)
    let p7 := fun hu => cl384 hu p6
    let p8 := fun hu => cl245 p3 hu
    cl494 a1 a2 p0 p7 p5 p8
  have cl612 : col 0 = 2 → col 31 ≠ 1 → col 35 ≠ 0 → col 18 ≠ 1 → col 27 ≠ 1 → col 6 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl602 hu a6
    let p1 := fun hu => cl180 a0 hu
    let p2 := of_not_ne (fun hu => cl70 hu p0 p1)
    let p3 := fun hu => cl199 hu p2
    let p4 := fun hu => cl186 a0 hu
    let p5 := of_not_ne (fun hu => cl142 a2 hu p4)
    let p6 := fun hu => cl209 hu p5
    let p7 := of_not_ne (fun hu => cl10 p3 p6 hu)
    let p8 := fun hu => cl204 p7 hu
    let p9 := fun hu => cl334 p2 hu
    let p10 := of_not_ne (fun hu => cl611 hu p8 p3 a1 a4 a5 a6)
    let p11 := of_not_ne (fun hu => cl571 a1 a3 a0 p9 p10 hu)
    let p12 := fun hu => cl281 hu p11
    let p13 := fun hu => cl288 hu a6
    let p14 := of_not_ne (fun hu => cl38 hu p12 p13)
    let p15 := fun hu => cl283 p14 hu
    let p16 := of_not_ne (fun hu => cl126 p15 a1 hu)
    let p17 := fun hu => cl384 hu p16
    let p18 := fun hu => cl235 hu p14
    let p19 := fun hu => cl243 hu p10
    let p20 := of_not_ne (fun hu => cl22 p18 hu p19)
    let p21 := fun hu => cl239 p20 hu
    cl494 p8 p3 p0 p17 p15 p21
  have cl616 : col 33 = 2 → col 19 ≠ 1 → col 18 ≠ 2 → col 6 = 1 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl351 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu a1 p0)
    let p2 := fun hu => cl337 hu p1
    let p3 := of_not_ne (fun hu => cl74 p2 hu a2)
    let p4 := fun hu => cl296 hu p3
    let p5 := of_not_ne (fun hu => cl488 a3 p4 a4 hu)
    let p6 := fun hu => cl347 p3 hu
    let p7 := fun hu => cl408 a0 hu
    let p8 := of_not_ne (fun hu => cl150 hu p6 p7)
    cl376 p5 p8
  have cl617 : col 17 = 2 → col 18 ≠ 2 → col 25 ≠ 0 → col 23 ≠ 2 → col 12 ≠ 1 → col 26 ≠ 2 → col 31 ≠ 0 → col 6 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl333 a0 hu
    let p1 := of_not_ne (fun hu => cl102 a2 hu p0)
    let p2 := fun hu => cl380 p1 hu
    let p3 := fun hu => cl417 a8 hu
    let p4 := of_not_ne (fun hu => cl170 hu p2 p3)
    let p5 := fun hu => cl367 hu p4
    let p6 := fun hu => cl610 hu p5
    let p7 := fun hu => cl187 hu p4
    let p8 := fun hu => cl180 hu a0
    let p9 := of_not_ne (fun hu => cl2 p7 hu p8)
    let p10 := fun hu => cl182 p9 hu
    let p11 := fun hu => cl489 hu a3 a5 a6 a4
    let p12 := of_not_ne (fun hu => cl26 p11 hu a7)
    let p13 := fun hu => cl616 hu p10 a1 p12 a3
    let p14 := of_not_ne (fun hu => cl134 p6 hu p13)
    let p15 := fun hu => cl407 p14 hu
    let p16 := of_not_ne (fun hu => cl490 a3 a1 a5 a6 hu a4 a7 p15)
    let p17 := fun hu => cl392 hu p14
    let p18 := fun hu => cl396 hu a8
    let p19 := of_not_ne (fun hu => cl118 hu p17 p18)
    cl373 p16 p19
  have cl618 : col 0 = 1 → col 18 ≠ 2 → col 23 ≠ 2 → col 12 ≠ 1 → col 26 ≠ 2 → col 31 ≠ 0 → col 6 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl188 a0 hu
    let p1 := fun hu => cl417 a7 hu
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl367 hu p2
    let p4 := fun hu => cl610 hu p3
    let p5 := fun hu => cl182 a0 hu
    let p6 := fun hu => cl489 hu a2 a4 a5 a3
    let p7 := of_not_ne (fun hu => cl26 p6 hu a6)
    let p8 := fun hu => cl616 hu p5 a1 p7 a2
    let p9 := of_not_ne (fun hu => cl134 p4 hu p8)
    let p10 := fun hu => cl407 p9 hu
    let p11 := of_not_ne (fun hu => cl490 a2 a1 a4 a5 hu a3 a6 p10)
    let p12 := fun hu => cl392 hu p9
    let p13 := fun hu => cl396 hu a7
    let p14 := of_not_ne (fun hu => cl118 hu p12 p13)
    cl373 p11 p14
  have cl619 : col 12 ≠ 1 → col 2 ≠ 0 → col 26 ≠ 2 → col 31 ≠ 0 → col 27 = 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl602 hu a5
    let p1 := of_not_ne (fun hu => cl494 hu a1 p0 a2 a3 a0)
    let p2 := fun hu => cl354 p1 hu
    let p3 := fun hu => cl489 hu p2 a2 a3 a0
    let p4 := fun hu => cl255 hu a4
    let p5 := of_not_ne (fun hu => cl26 p3 hu p4)
    let p6 := fun hu => cl204 hu p1
    let p7 := of_not_ne (fun hu => cl10 a1 hu p6)
    let p8 := fun hu => cl209 p7 hu
    let p9 := fun hu => cl248 p5 hu
    let p10 := of_not_ne (fun hu => cl94 hu p9 p2)
    let p11 := fun hu => cl370 p10 hu
    let p12 := fun hu => cl206 p7 hu
    let p13 := of_not_ne (fun hu => cl114 p11 p12 hu)
    let p14 := fun hu => cl342 hu p13
    let p15 := fun hu => cl306 hu p1
    let p16 := of_not_ne (fun hu => cl50 hu a0 p15)
    let p17 := fun hu => cl238 hu p16
    let p18 := fun hu => cl243 hu a4
    let p19 := of_not_ne (fun hu => cl22 p17 hu p18)
    let p20 := fun hu => cl236 p19 hu
    let p21 := fun hu => cl288 hu a5
    let p22 := of_not_ne (fun hu => cl38 hu p20 p21)
    let p23 := fun hu => cl280 p22 hu
    let p24 := fun hu => cl617 hu p14 p23 p2 a0 a2 a3 p4 a5
    let p25 := of_not_ne (fun hu => cl70 hu p0 p24)
    let p26 := fun hu => cl178 hu p25
    let p27 := fun hu => cl618 hu p14 p2 a0 a2 a3 p4 a5
    let p28 := of_not_ne (fun hu => cl2 p26 p27 hu)
    let p29 := fun hu => cl186 p28 hu
    let p30 := of_not_ne (fun hu => cl142 hu p8 p29)
    let p31 := fun hu => cl343 hu p30
    let p32 := of_not_ne (fun hu => cl74 p31 hu p14)
    let p33 := fun hu => cl296 hu p32
    let p34 := of_not_ne (fun hu => cl488 p5 p33 p2 hu)
    let p35 := fun hu => cl373 p34 hu
    let p36 := fun hu => cl387 a4 hu
    let p37 := of_not_ne (fun hu => cl118 p35 hu p36)
    let p38 := fun hu => cl338 p32 hu
    let p39 := fun hu => cl183 p28 hu
    let p40 := of_not_ne (fun hu => cl78 hu p38 p39)
    let p41 := fun hu => cl349 p40 hu
    let p42 := fun hu => cl616 hu p38 p14 p5 p2
    let p43 := of_not_ne (fun hu => cl134 p41 hu p42)
    cl392 p37 p43
  have cl620 : col 5 = 0 → col 9 ≠ 2 → col 8 ≠ 1 → col 26 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl232 a0 hu
    let p1 := of_not_ne (fun hu => cl34 p0 a2 hu)
    let p2 := fun hu => cl235 a0 hu
    let p3 := of_not_ne (fun hu => cl38 p2 hu a1)
    let p4 := fun hu => cl281 p3 hu
    cl569 p1 a4 a3 p4
  have cl621 : col 36 = 2 → col 8 ≠ 1 → col 26 ≠ 0 → col 17 ≠ 2 → col 5 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl288 hu a0
    let p1 := fun hu => cl620 hu p0 a1 a2 a3
    let p2 := of_not_ne (fun hu => cl22 p1 a4 hu)
    let p3 := fun hu => cl243 p2 hu
    let p4 := of_not_ne (fun hu => cl110 a5 hu p3)
    let p5 := fun hu => cl481 hu a1 p1 p3
    let p6 := fun hu => cl414 a0 hu
    let p7 := of_not_ne (fun hu => cl158 p5 hu p6)
    cl389 p4 p7
  have cl622 : col 5 ≠ 0 → col 9 ≠ 1 → col 36 ≠ 2 → col 8 ≠ 1 → col 20 = 2 → col 6 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl354 a4 hu
    let p1 := fun hu => cl357 a4 hu
    let p2 := fun hu => cl306 hu a4
    let p3 := fun hu => cl475 hu a1 a0 p2
    let p4 := of_not_ne (fun hu => cl489 a5 p0 p1 p3 hu)
    let p5 := fun hu => cl239 hu p4
    let p6 := fun hu => cl460 a5 a0 a1 hu
    let p7 := fun hu => cl510 hu p3 p1 p6 a1 a2
    let p8 := of_not_ne (fun hu => cl34 p7 a3 hu)
    let p9 := fun hu => cl234 hu p8
    cl22 a0 p5 p9
  have cl625 : col 0 = 2 → col 39 ≠ 2 → col 18 ≠ 2 → col 35 ≠ 0 → col 12 ≠ 2 → col 6 = 0 → col 17 = 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl186 a0 hu
    let p1 := of_not_ne (fun hu => cl142 a3 hu p0)
    let p2 := fun hu => cl344 hu p1
    let p3 := of_not_ne (fun hu => cl74 hu p2 a2)
    let p4 := fun hu => cl5 hu a0
    let p5 := fun hu => cl189 a0 hu
    let p6 := of_not_ne (fun hu => cl599 a5 a7 a4 hu a6 p5)
    let p7 := fun hu => cl377 p6 hu
    let p8 := of_not_ne (fun hu => cl583 p3 hu p4 p5 p7)
    let p9 := of_not_ne (fun hu => cl610 p8 hu)
    let p10 := fun hu => cl367 p9 hu
    let p11 := fun hu => cl253 a5 hu
    let p12 := fun hu => cl374 p6 hu
    let p13 := fun hu => cl602 a6 hu
    let p14 := fun hu => cl497 hu p11 p12 p13
    let p15 := of_not_ne (fun hu => cl158 hu p14 a1)
    let p16 := fun hu => cl412 hu p15
    let p17 := of_not_ne (fun hu => cl146 p16 hu p13)
    let p18 := fun hu => cl416 p17 hu
    cl170 p10 p18 p5
  have cl626 : col 36 = 1 → col 42 ≠ 0 → col 20 = 2 → col 6 = 0 → col 36 ≠ 2 → col 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl287 hu a0
    let p1 := fun hu => cl306 hu a2
    let p2 := fun hu => cl480 hu a5 p0 p1
    let p3 := of_not_ne (fun hu => cl622 p2 p0 a4 hu a2 a3)
    let p4 := fun hu => cl416 a0 hu
    let p5 := of_not_ne (fun hu => cl170 a1 p4 hu)
    let p6 := fun hu => cl381 hu p5
    cl452 p3 p2 p0 p6
  have cl627 : col 20 = 2 → col 6 = 0 → col 17 = 1 → col 31 ≠ 0 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl179 hu a2
    let p1 := fun hu => cl354 a0 hu
    let p2 := fun hu => cl357 a0 hu
    let p3 := of_not_ne (fun hu => cl489 a1 p1 p2 a3 hu)
    let p4 := fun hu => cl308 p3 hu
    let p5 := of_not_ne (fun hu => cl126 a3 p4 hu)
    let p6 := fun hu => cl402 p5 hu
    let p7 := fun hu => cl200 hu a2
    let p8 := fun hu => cl247 a1 hu
    let p9 := of_not_ne (fun hu => cl94 p8 hu p1)
    let p10 := fun hu => cl299 hu p9
    let p11 := fun hu => cl585 hu p7 a4 p1 p10
    let p12 := fun hu => cl204 hu a0
    let p13 := of_not_ne (fun hu => cl10 hu p7 p12)
    let p14 := fun hu => cl208 p13 hu
    let p15 := fun hu => cl306 hu a0
    let p16 := fun hu => cl625 hu p6 p11 p14 p15 a1 a2 a4
    let p17 := of_not_ne (fun hu => cl2 hu p0 p16)
    let p18 := fun hu => cl181 p17 hu
    let p19 := fun hu => cl85 hu a0
    let p20 := fun hu => cl250 a1 hu
    let p21 := fun hu => cl187 p17 hu
    let p22 := fun hu => cl602 a2 hu
    let p23 := fun hu => cl626 hu p21 a0 a1 p22 a3
    let p24 := of_not_ne (fun hu => cl146 hu p23 p22)
    let p25 := fun hu => cl412 p24 hu
    let p26 := of_not_ne (fun hu => cl158 p25 hu p6)
    let p27 := fun hu => cl253 a1 hu
    let p28 := of_not_ne (fun hu => cl497 p26 p27 hu p22)
    let p29 := fun hu => cl374 hu p28
    let p30 := of_not_ne (fun hu => cl98 p20 p29 hu)
    let p31 := fun hu => cl303 hu p30
    let p32 := of_not_ne (fun hu => cl524 p12 p8 p19 p31 hu p18 p16)
    let p33 := fun hu => cl338 p32 hu
    let p34 := of_not_ne (fun hu => cl78 p18 p33 hu)
    let p35 := fun hu => cl394 hu p24
    let p36 := of_not_ne (fun hu => cl599 a1 a4 p15 p29 a2 hu)
    let p37 := of_not_ne (fun hu => cl536 p35 hu p18 p36)
    let p38 := fun hu => cl406 hu p37
    let p39 := fun hu => cl392 p28 hu
    let p40 := of_not_ne (fun hu => cl134 p38 p39 hu)
    cl351 p34 p40
  have cl628 : col 42 = 2 → col 29 = 2 → col 31 ≠ 2 → col 12 ≠ 1 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl375 hu a1
    let p1 := of_not_ne (fun hu => cl98 a4 hu p0)
    let p2 := fun hu => cl377 p1 hu
    let p3 := fun hu => cl503 hu a0
    let p4 := fun hu => cl393 a1 hu
    let p5 := of_not_ne (fun hu => cl134 hu p3 p4)
    let p6 := fun hu => cl406 p5 hu
    cl528 p2 a2 a3 a4 p6 a0
  have cl629 : col 36 = 0 → col 42 ≠ 0 → col 12 ≠ 1 → col 6 = 0 → col 26 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl250 a3 hu
    let p1 := fun hu => cl394 hu a0
    let p2 := fun hu => cl253 a3 hu
    let p3 := fun hu => cl412 a0 hu
    let p4 := fun hu => cl244 a3 hu
    let p5 := of_not_ne (fun hu => cl50 p4 a2 hu)
    let p6 := fun hu => cl309 p5 hu
    let p7 := of_not_ne (fun hu => cl535 a4 hu p3 p6)
    let p8 := fun hu => cl278 p7 hu
    let p9 := of_not_ne (fun hu => cl158 p3 p8 hu)
    let p10 := fun hu => cl390 hu p9
    let p11 := of_not_ne (fun hu => cl110 p2 hu p10)
    let p12 := fun hu => cl386 p11 hu
    let p13 := of_not_ne (fun hu => cl118 p1 p12 hu)
    let p14 := fun hu => cl375 hu p13
    let p15 := of_not_ne (fun hu => cl98 p0 hu p14)
    let p16 := fun hu => cl302 hu p15
    let p17 := fun hu => cl108 a4 hu
    let p18 := fun hu => cl382 a4 hu
    let p19 := of_not_ne (fun hu => cl489 a3 hu p17 p18 a2)
    let p20 := fun hu => cl300 hu p19
    let p21 := of_not_ne (fun hu => cl46 hu p16 p20)
    let p22 := fun hu => cl295 p21 hu
    let p23 := fun hu => cl628 hu p13 p6 a2 p0
    let p24 := of_not_ne (fun hu => cl170 a1 hu p23)
    let p25 := fun hu => cl368 hu p24
    let p26 := fun hu => cl575 hu p25
    let p27 := fun hu => cl393 p13 hu
    let p28 := of_not_ne (fun hu => cl134 hu p26 p27)
    let p29 := fun hu => cl406 p28 hu
    let p30 := fun hu => cl377 p15 hu
    let p31 := of_not_ne (fun hu => cl150 p29 p30 hu)
    let p32 := fun hu => cl348 hu p31
    let p33 := of_not_ne (fun hu => cl74 p22 hu p32)
    let p34 := fun hu => cl27 a3 hu
    let p35 := fun hu => cl28 a3 hu
    let p36 := of_not_ne (fun hu => cl493 p32 p17 p18 p0 a2 p35 p30 hu)
    let p37 := fun hu => cl183 p36 hu
    cl576 p33 p1 p34 p10 p37 p26
  have cl630 : col 42 = 1 → col 36 ≠ 0 → col 12 = 2 → col 26 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl274 hu a3
    let p1 := fun hu => cl382 a3 hu
    let p2 := fun hu => cl380 hu a0
    let p3 := of_not_ne (fun hu => cl593 a2 p0 p1 p2 hu)
    let p4 := fun hu => cl416 hu a0
    let p5 := of_not_ne (fun hu => cl146 a1 p4 hu)
    cl288 p3 p5
  have cl631 : col 42 ≠ 0 → col 12 ≠ 1 → col 6 = 0 → col 26 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl629 hu a0 a1 a2 a3
    let p1 := fun hu => cl244 a2 hu
    let p2 := of_not_ne (fun hu => cl50 p1 a1 hu)
    let p3 := fun hu => cl630 hu p0 p2 a3
    let p4 := of_not_ne (fun hu => cl170 a0 p3 hu)
    let p5 := fun hu => cl537 p4 hu
    let p6 := fun hu => cl448 hu
    let p7 := of_not_ne (fun hu => cl174 p5 hu p6)
    let p8 := fun hu => cl422 hu p7
    let p9 := fun hu => cl417 hu p4
    let p10 := of_not_ne (fun hu => cl146 p0 hu p9)
    let p11 := fun hu => cl395 hu p10
    let p12 := fun hu => cl309 p2 hu
    let p13 := fun hu => cl250 a2 hu
    let p14 := fun hu => cl628 p4 hu p12 a1 p13
    let p15 := of_not_ne (fun hu => cl118 hu p11 p14)
    let p16 := fun hu => cl391 p15 hu
    let p17 := fun hu => cl503 hu p4
    let p18 := of_not_ne (fun hu => cl134 p16 p17 hu)
    let p19 := fun hu => cl411 p18 hu
    let p20 := of_not_ne (fun hu => cl154 hu p8 p19)
    let p21 := fun hu => cl397 hu p20
    let p22 := fun hu => cl418 p20 hu
    let p23 := fun hu => cl447 hu
    let p24 := of_not_ne (fun hu => cl166 p22 hu p23)
    let p25 := fun hu => cl365 hu p24
    let p26 := fun hu => cl369 hu p4
    let p27 := of_not_ne (fun hu => cl90 hu p25 p26)
    let p28 := fun hu => cl325 hu p27
    let p29 := fun hu => cl436 hu
    let p30 := of_not_ne (fun hu => cl66 p28 hu p29)
    let p31 := fun hu => cl329 p30 hu
    let p32 := fun hu => cl190 hu p27
    let p33 := fun hu => cl197 hu p7
    let p34 := of_not_ne (fun hu => cl6 p32 p33 hu)
    let p35 := fun hu => cl195 p34 hu
    cl122 p21 p31 p35
  have cl632 : col 17 ≠ 1 → col 19 ≠ 2 → col 0 ≠ 0 → col 28 ≠ 2 → col 20 ≠ 2 → col 12 ≠ 1 → col 26 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl334 hu a6
    let p1 := of_not_ne (fun hu => cl70 p0 a0 hu)
    let p2 := fun hu => cl180 hu p1
    let p3 := of_not_ne (fun hu => cl2 a2 hu p2)
    let p4 := fun hu => cl182 p3 hu
    let p5 := of_not_ne (fun hu => cl78 hu p4 a1)
    let p6 := fun hu => cl337 hu p5
    let p7 := fun hu => cl108 a6 hu
    let p8 := fun hu => cl382 a6 hu
    let p9 := of_not_ne (fun hu => cl494 a4 hu a0 p7 p8 a5)
    let p10 := fun hu => cl205 p9 hu
    let p11 := of_not_ne (fun hu => cl114 p10 hu a3)
    let p12 := fun hu => cl341 hu p11
    let p13 := fun hu => cl208 p9 hu
    let p14 := fun hu => cl185 p3 hu
    let p15 := of_not_ne (fun hu => cl142 p13 p14 hu)
    let p16 := fun hu => cl345 hu p15
    cl74 p6 p12 p16
  have cl633 : col 25 ≠ 1 → col 36 ≠ 2 → col 5 ≠ 2 → col 42 = 0 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl546 hu a2 a4 a0
    cl587 a3 a1 p0 a0
  have cl634 : col 17 ≠ 1 → col 12 ≠ 1 → col 6 = 0 → col 26 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl631 hu a1 a2 a3)
    let p1 := fun hu => cl367 hu p0
    let p2 := fun hu => cl610 hu p1
    let p3 := fun hu => cl187 hu p0
    let p4 := fun hu => cl108 a3 hu
    let p5 := fun hu => cl382 a3 hu
    let p6 := of_not_ne (fun hu => cl489 a2 hu p4 p5 a1)
    let p7 := fun hu => cl372 p6 hu
    let p8 := fun hu => cl244 a2 hu
    let p9 := of_not_ne (fun hu => cl50 p8 a1 hu)
    let p10 := fun hu => cl306 p9 hu
    let p11 := of_not_ne (fun hu => cl632 a0 hu p3 p7 p10 a1 a3)
    let p12 := fun hu => cl351 p11 hu
    let p13 := of_not_ne (fun hu => cl134 p2 hu p12)
    let p14 := fun hu => cl339 hu p11
    let p15 := fun hu => cl250 a2 hu
    let p16 := fun hu => cl28 a2 hu
    let p17 := fun hu => cl334 hu a3
    let p18 := of_not_ne (fun hu => cl70 p17 a0 hu)
    let p19 := fun hu => cl180 hu p18
    let p20 := of_not_ne (fun hu => cl493 p14 p4 p5 p15 a1 p16 hu p19)
    cl407 p13 p20
  have cl635 : col 12 ≠ 1 → col 6 = 0 → col 26 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl634 hu a0 a1 a2)
    let p1 := of_not_ne (fun hu => cl631 hu a0 a1 a2)
    let p2 := fun hu => cl244 a1 hu
    let p3 := of_not_ne (fun hu => cl50 p2 a0 hu)
    let p4 := fun hu => cl240 hu p3
    let p5 := fun hu => cl274 hu a2
    let p6 := fun hu => cl332 p0 hu
    let p7 := fun hu => cl546 hu p4 p5 p6
    let p8 := of_not_ne (fun hu => cl587 p1 hu p7 p6)
    cl602 p0 p8
  have cl636 : col 36 ≠ 2 → col 0 ≠ 1 → col 36 ≠ 1 → col 42 ≠ 2 → col 25 ≠ 2 → col 0 ≠ 2 → col 39 ≠ 2 → col 2 ≠ 2 → col 20 ≠ 1 → col 12 ≠ 2 → col 27 ≠ 0 → col 24 ≠ 0 → col 23 ≠ 0 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let p0 := of_not_ne (fun hu => cl146 hu a2 a0)
    let p1 := fun hu => cl412 p0 hu
    let p2 := of_not_ne (fun hu => cl158 p1 hu a6)
    let p3 := of_not_ne (fun hu => cl497 p2 a10 hu a0)
    let p4 := fun hu => cl374 hu p3
    let p5 := of_not_ne (fun hu => cl98 a11 p4 hu)
    let p6 := fun hu => cl303 hu p5
    let p7 := of_not_ne (fun hu => cl2 hu a1 a5)
    let p8 := fun hu => cl181 p7 hu
    let p9 := of_not_ne (fun hu => cl524 a7 a12 a8 p6 hu p8 a5)
    let p10 := fun hu => cl184 p7 hu
    let p11 := of_not_ne (fun hu => cl582 p9 p10 hu a1 a3)
    let p12 := fun hu => cl394 hu p0
    let p13 := fun hu => cl526 hu a6 a9 a13 a11 p12 p8 a0 a4 a5
    let p14 := fun hu => cl378 p5 hu
    let p15 := of_not_ne (fun hu => cl150 hu p13 p14)
    cl406 p11 p15
  have cl637 : col 33 = 0 → col 29 ≠ 2 → col 19 ≠ 0 → col 0 ≠ 2 → col 2 ≠ 2 → col 20 ≠ 1 → col 24 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl391 hu a0
    let p1 := of_not_ne (fun hu => cl118 p0 hu a1)
    let p2 := fun hu => cl374 hu p1
    let p3 := of_not_ne (fun hu => cl98 a6 p2 hu)
    let p4 := fun hu => cl303 hu p3
    let p5 := of_not_ne (fun hu => cl524 a4 a7 a5 p4 hu a2 a3)
    let p6 := fun hu => cl406 a0 hu
    let p7 := fun hu => cl378 p3 hu
    let p8 := of_not_ne (fun hu => cl150 p6 hu p7)
    cl347 p5 p8
  have cl638 : col 25 = 0 → col 42 ≠ 2 → col 25 ≠ 2 → col 0 ≠ 2 → col 39 ≠ 2 → col 9 ≠ 2 → col 2 ≠ 2 → col 20 ≠ 1 → col 12 ≠ 2 → col 27 ≠ 0 → col 24 ≠ 0 → col 23 ≠ 0 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => cl379 a0 hu
    let p1 := of_not_ne (fun hu => cl170 p0 hu a1)
    let p2 := fun hu => cl188 hu p1
    let p3 := of_not_ne (fun hu => cl2 hu p2 a3)
    let p4 := fun hu => cl184 p3 hu
    let p5 := fun hu => cl280 hu a0
    let p6 := of_not_ne (fun hu => cl38 p5 hu a5)
    let p7 := fun hu => cl287 p6 hu
    let p8 := of_not_ne (fun hu => cl636 hu p2 p7 a1 a2 a3 a4 a6 a7 a8 a9 a10 a11 a12)
    let p9 := fun hu => cl396 hu p8
    let p10 := fun hu => cl181 p3 hu
    let p11 := fun hu => cl637 hu p9 p10 a3 a6 a7 a10 a11
    let p12 := fun hu => cl582 hu p4 p11 p2 a1
    let p13 := of_not_ne (fun hu => cl524 a6 a11 a7 hu p12 p10 a3)
    let p14 := fun hu => cl297 p13 hu
    let p15 := of_not_ne (fun hu => cl74 hu p12 p14)
    let p16 := fun hu => cl303 p13 hu
    let p17 := of_not_ne (fun hu => cl98 a10 hu p16)
    let p18 := fun hu => cl377 p17 hu
    cl583 p15 p11 p2 a1 p18
  have cl639 : col 25 = 1 → col 12 = 1 → col 26 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl382 a2 hu
    let p1 := fun hu => cl281 hu a0
    let p2 := fun hu => cl53 a1 hu
    let p3 := fun hu => cl480 hu p0 p1 p2
    let p4 := fun hu => cl239 hu a1
    let p5 := of_not_ne (fun hu => cl22 p3 p4 hu)
    let p6 := fun hu => cl274 hu a2
    let p7 := fun hu => cl272 hu a0
    let p8 := of_not_ne (fun hu => cl34 p6 p7 hu)
    cl234 p5 p8
  have cl640 : col 38 = 0 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl397 hu a0
    let p1 := fun hu => cl418 a0 hu
    let p2 := fun hu => cl447 hu
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl365 hu p3
    let p5 := fun hu => cl369 hu a1
    let p6 := of_not_ne (fun hu => cl90 hu p4 p5)
    let p7 := fun hu => cl325 hu p6
    let p8 := fun hu => cl436 hu
    let p9 := of_not_ne (fun hu => cl66 p7 hu p8)
    let p10 := fun hu => cl329 p9 hu
    let p11 := fun hu => cl190 hu p6
    let p12 := fun hu => cl421 a0 hu
    let p13 := fun hu => cl448 hu
    let p14 := of_not_ne (fun hu => cl174 p12 hu p13)
    let p15 := fun hu => cl197 hu p14
    let p16 := of_not_ne (fun hu => cl6 p11 p15 hu)
    let p17 := fun hu => cl195 p16 hu
    cl122 p0 p10 p17
  have cl641 : col 6 = 0 → col 26 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl635 hu a0 a1)
    let p1 := fun hu => cl639 hu p0 a1
    let p2 := fun hu => cl334 hu a1
    let p3 := fun hu => cl355 hu a1
    let p4 := fun hu => cl305 p0 hu
    let p5 := of_not_ne (fun hu => cl82 p3 p4 hu)
    let p6 := fun hu => cl382 a1 hu
    let p7 := fun hu => cl627 p5 a0 hu p6 p3
    let p8 := of_not_ne (fun hu => cl70 p2 p7 hu)
    let p9 := fun hu => cl333 p8 hu
    let p10 := of_not_ne (fun hu => cl102 hu p1 p9)
    let p11 := fun hu => cl280 hu p10
    let p12 := fun hu => cl308 p0 hu
    let p13 := of_not_ne (fun hu => cl126 p6 p12 hu)
    let p14 := fun hu => cl285 hu p13
    let p15 := of_not_ne (fun hu => cl38 p11 hu p14)
    let p16 := fun hu => cl287 p15 hu
    let p17 := fun hu => cl180 hu p8
    let p18 := fun hu => cl402 p13 hu
    let p19 := fun hu => cl204 hu p5
    let p20 := fun hu => cl53 p0 hu
    let p21 := fun hu => cl253 a0 hu
    let p22 := fun hu => cl250 a0 hu
    let p23 := fun hu => cl247 a0 hu
    let p24 := fun hu => cl28 a0 hu
    let p25 := of_not_ne (fun hu => cl638 p10 hu p9 p17 p18 p14 p19 p4 p20 p21 p22 p23 p24)
    let p26 := fun hu => cl417 hu p25
    let p27 := of_not_ne (fun hu => cl146 hu p16 p26)
    let p28 := fun hu => cl394 hu p27
    let p29 := fun hu => cl503 hu p25
    let p30 := fun hu => cl640 hu p25
    let p31 := fun hu => cl537 p25 hu
    let p32 := fun hu => cl448 hu
    let p33 := of_not_ne (fun hu => cl174 p31 hu p32)
    let p34 := fun hu => cl422 hu p33
    let p35 := of_not_ne (fun hu => cl154 p30 p34 hu)
    let p36 := fun hu => cl411 hu p35
    let p37 := of_not_ne (fun hu => cl134 hu p29 p36)
    let p38 := fun hu => cl406 p37 hu
    let p39 := fun hu => cl349 hu p37
    cl536 p28 p38 p39 p25
  have cl642 : col 39 = 2 → col 25 ≠ 2 → col 12 ≠ 2 → col 26 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl382 a3 hu
    let p1 := fun hu => cl402 hu a0
    let p2 := fun hu => cl518 p0 hu p1 a2 a1
    let p3 := fun hu => cl160 hu a0
    cl535 a3 p2 p3 p1
  have cl643 : col 23 ≠ 0 → col 20 ≠ 1 → col 0 ≠ 2 → col 42 ≠ 0 → col 39 ≠ 2 → col 26 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl355 hu a5
    let p1 := of_not_ne (fun hu => cl82 p0 a1 hu)
    let p2 := fun hu => cl204 hu p1
    let p3 := fun hu => cl354 p1 hu
    let p4 := of_not_ne (fun hu => cl94 a0 hu p3)
    let p5 := fun hu => cl299 hu p4
    let p6 := fun hu => cl641 hu a5
    let p7 := fun hu => cl248 hu p4
    let p8 := of_not_ne (fun hu => cl26 p6 p7 hu)
    let p9 := fun hu => cl483 p8 a4 hu
    let p10 := of_not_ne (fun hu => cl170 a3 hu p9)
    let p11 := of_not_ne (fun hu => cl553 a5 p6 p10 hu)
    let p12 := fun hu => cl188 hu p10
    let p13 := fun hu => cl595 hu p5 p11 p12 p9
    let p14 := of_not_ne (fun hu => cl2 hu p12 a2)
    let p15 := fun hu => cl184 p14 hu
    let p16 := fun hu => cl391 p11 hu
    let p17 := fun hu => cl582 hu p15 p16 p12 p9
    let p18 := of_not_ne (fun hu => cl74 p13 p17 hu)
    let p19 := fun hu => cl297 hu p18
    let p20 := fun hu => cl181 p14 hu
    cl524 p2 a0 a1 p19 p17 p20 a2
  have cl644 : col 6 = 2 → col 11 ≠ 0 → col 24 ≠ 0 → col 0 ≠ 2 → col 42 ≠ 0 → col 39 ≠ 2 → col 26 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl252 a0 hu
    let p1 := of_not_ne (fun hu => cl98 a2 hu p0)
    let p2 := fun hu => cl302 hu p1
    let p3 := fun hu => cl28 hu a0
    let p4 := fun hu => cl483 a0 a5 hu
    let p5 := of_not_ne (fun hu => cl170 a4 hu p4)
    let p6 := of_not_ne (fun hu => cl553 a6 p3 p5 hu)
    let p7 := fun hu => cl188 hu p5
    let p8 := fun hu => cl595 hu p2 p6 p7 p4
    let p9 := of_not_ne (fun hu => cl2 hu p7 a3)
    let p10 := fun hu => cl184 p9 hu
    let p11 := fun hu => cl391 p6 hu
    let p12 := fun hu => cl582 hu p10 p11 p7 p4
    let p13 := of_not_ne (fun hu => cl46 a1 p2 hu)
    let p14 := fun hu => cl297 p13 hu
    cl74 p8 p12 p14
  have cl645 : col 42 = 1 → col 12 = 0 → col 6 ≠ 2 → col 25 ≠ 1 → col 26 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl244 hu a1
    let p1 := of_not_ne (fun hu => cl26 p0 hu a2)
    let p2 := of_not_ne (fun hu => cl553 a4 p0 a0 hu)
    let p3 := fun hu => cl373 hu p2
    let p4 := fun hu => cl119 p2 hu
    let p5 := of_not_ne (fun hu => cl474 p1 p3 hu p4)
    let p6 := fun hu => cl274 hu a4
    let p7 := of_not_ne (fun hu => cl594 a1 p6 p2 a2 a3 hu)
    let p8 := fun hu => cl285 p7 hu
    let p9 := fun hu => cl385 hu p2
    let p10 := fun hu => cl288 p7 hu
    let p11 := fun hu => cl497 hu p9 p4 p10
    cl573 p5 p8 p11 a0
  have cl646 : col 42 = 2 → False := fun a0 =>
    let p0 := fun hu => cl503 hu a0
    let p1 := fun hu => cl640 hu a0
    let p2 := fun hu => cl537 a0 hu
    let p3 := fun hu => cl448 hu
    let p4 := of_not_ne (fun hu => cl174 p2 hu p3)
    let p5 := fun hu => cl422 hu p4
    let p6 := of_not_ne (fun hu => cl154 p1 p5 hu)
    let p7 := fun hu => cl411 hu p6
    let p8 := of_not_ne (fun hu => cl134 hu p0 p7)
    let p9 := fun hu => cl391 hu p8
    let p10 := fun hu => cl406 p8 hu
    let p11 := fun hu => cl349 hu p8
    cl536 p9 p10 p11 a0
  have cl647 : col 25 = 0 → col 12 = 0 → col 6 ≠ 2 → col 26 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl379 a0 hu
    let p1 := fun hu => cl103 a0 hu
    let p2 := fun hu => cl645 hu a1 a2 p1 a3
    let p3 := fun hu => cl646 hu
    cl170 p0 p2 p3
  have cl648 : col 8 = 1 → col 39 ≠ 2 → col 5 ≠ 0 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl278 a0 hu
    let p1 := of_not_ne (fun hu => cl158 hu p0 a1)
    let p2 := fun hu => cl388 hu p1
    let p3 := fun hu => cl233 hu a0
    let p4 := of_not_ne (fun hu => cl22 a2 p3 hu)
    let p5 := fun hu => cl243 p4 hu
    cl110 p2 a3 p5
  have cl651 : col 18 ≠ 2 → col 24 ≠ 0 → col 42 = 0 → col 0 ≠ 2 → col 6 ≠ 2 → col 26 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl108 a5 hu
    let p1 := fun hu => cl382 a5 hu
    let p2 := fun hu => cl641 hu a5
    let p3 := of_not_ne (fun hu => cl26 p2 hu a4)
    let p4 := fun hu => cl245 p3 hu
    let p5 := of_not_ne (fun hu => cl493 a0 p0 p1 a1 p4 a4 hu a3)
    let p6 := fun hu => cl347 hu p5
    let p7 := of_not_ne (fun hu => cl74 hu p6 a0)
    let p8 := fun hu => cl337 p7 hu
    let p9 := fun hu => cl187 hu a2
    let p10 := of_not_ne (fun hu => cl2 p9 hu a3)
    let p11 := fun hu => cl182 p10 hu
    let p12 := fun hu => cl367 hu a2
    let p13 := fun hu => cl610 hu p12
    let p14 := fun hu => cl407 hu p5
    let p15 := of_not_ne (fun hu => cl134 p13 p14 hu)
    let p16 := fun hu => cl351 hu p15
    cl78 p8 p11 p16
  have cl652 : col 18 = 2 → col 0 ≠ 0 → col 17 ≠ 1 → col 6 = 1 → col 26 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl334 hu a4
    let p1 := of_not_ne (fun hu => cl70 p0 a2 hu)
    let p2 := fun hu => cl180 hu p1
    let p3 := of_not_ne (fun hu => cl2 a1 hu p2)
    let p4 := fun hu => cl185 p3 hu
    let p5 := fun hu => cl345 a0 hu
    let p6 := of_not_ne (fun hu => cl142 hu p4 p5)
    let p7 := fun hu => cl208 hu p6
    let p8 := fun hu => cl248 a3 hu
    let p9 := fun hu => cl339 a0 hu
    let p10 := fun hu => cl342 a0 hu
    let p11 := fun hu => cl245 a3 hu
    let p12 := of_not_ne (fun hu => cl632 a2 p9 a1 p10 hu p11 a4)
    let p13 := fun hu => cl354 p12 hu
    let p14 := of_not_ne (fun hu => cl94 hu p8 p13)
    let p15 := fun hu => cl370 p14 hu
    let p16 := of_not_ne (fun hu => cl114 p15 hu p10)
    let p17 := fun hu => cl206 hu p16
    let p18 := fun hu => cl201 hu p1
    cl10 p7 p17 p18
  have cl653 : col 42 = 0 → col 17 ≠ 1 → col 39 ≠ 2 → col 5 ≠ 0 → col 6 ≠ 2 → col 26 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl187 hu a0
    let p1 := fun hu => cl334 hu a5
    let p2 := of_not_ne (fun hu => cl70 p1 a1 hu)
    let p3 := fun hu => cl641 hu a5
    let p4 := of_not_ne (fun hu => cl26 p3 hu a4)
    let p5 := fun hu => cl652 hu p0 a1 p4 a5
    let p6 := fun hu => cl379 hu a0
    let p7 := fun hu => cl245 p4 hu
    let p8 := fun hu => cl108 a5 hu
    let p9 := fun hu => cl382 a5 hu
    let p10 := fun hu => cl415 hu a0
    let p11 := fun hu => cl254 p4 hu
    let p12 := fun hu => cl648 hu a2 a3 p11
    let p13 := fun hu => cl180 hu p2
    let p14 := of_not_ne (fun hu => cl651 p5 hu a0 p13 a4 a5)
    let p15 := fun hu => cl373 p14 hu
    let p16 := fun hu => cl511 hu a2 p12 a3 p15
    let p17 := of_not_ne (fun hu => cl146 p10 p16 hu)
    let p18 := of_not_ne (fun hu => cl617 p2 p5 p6 hu p7 p8 p9 a4 p17)
    let p19 := fun hu => cl372 p18 hu
    let p20 := fun hu => cl354 hu p18
    let p21 := of_not_ne (fun hu => cl632 a1 hu p0 p19 p20 p7 a5)
    let p22 := fun hu => cl367 hu a0
    let p23 := fun hu => cl610 hu p22
    let p24 := fun hu => cl396 hu p17
    let p25 := of_not_ne (fun hu => cl118 p15 hu p24)
    let p26 := fun hu => cl392 p25 hu
    let p27 := of_not_ne (fun hu => cl134 p23 p26 hu)
    cl351 p21 p27
  have cl654 : col 39 ≠ 2 → col 25 ≠ 0 → col 5 ≠ 0 → col 6 ≠ 2 → col 26 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl274 hu a4
    let p1 := fun hu => cl641 hu a4
    let p2 := of_not_ne (fun hu => cl26 p1 hu a3)
    let p3 := fun hu => cl254 p2 hu
    let p4 := fun hu => cl648 hu a0 a2 p3
    let p5 := of_not_ne (fun hu => cl34 p0 p4 hu)
    let p6 := fun hu => cl273 p5 hu
    let p7 := of_not_ne (fun hu => cl102 a1 hu p6)
    let p8 := fun hu => cl332 hu p7
    let p9 := fun hu => cl653 hu p8 a0 a2 a3 a4
    let p10 := fun hu => cl380 p7 hu
    let p11 := fun hu => cl646 hu
    cl170 p9 p10 p11
  have cl655 : col 6 ≠ 2 → col 12 ≠ 2 → col 26 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl641 hu a2
    let p1 := of_not_ne (fun hu => cl26 p0 hu a0)
    let p2 := fun hu => cl245 p1 hu
    let p3 := of_not_ne (fun hu => cl50 hu p2 a1)
    let p4 := fun hu => cl647 hu p3 a0 a2
    let p5 := fun hu => cl238 hu p3
    let p6 := of_not_ne (fun hu => cl654 hu p4 p5 a0 a2)
    let p7 := fun hu => cl160 hu p6
    let p8 := fun hu => cl402 hu p6
    let p9 := of_not_ne (fun hu => cl535 a2 hu p7 p8)
    let p10 := fun hu => cl382 a2 hu
    let p11 := of_not_ne (fun hu => cl552 p9 p7 p10 p0 hu)
    let p12 := fun hu => cl416 p11 hu
    let p13 := fun hu => cl646 hu
    let p14 := of_not_ne (fun hu => cl170 hu p12 p13)
    let p15 := fun hu => cl367 hu p14
    let p16 := fun hu => cl610 hu p15
    let p17 := fun hu => cl334 hu a2
    let p18 := of_not_ne (fun hu => cl642 p6 hu a1 a2)
    let p19 := fun hu => cl333 hu p18
    let p20 := of_not_ne (fun hu => cl70 p17 hu p19)
    let p21 := fun hu => cl179 hu p20
    let p22 := fun hu => cl254 p1 hu
    let p23 := fun hu => cl390 hu p6
    let p24 := of_not_ne (fun hu => cl110 hu p22 p23)
    let p25 := fun hu => cl385 p24 hu
    let p26 := fun hu => cl395 hu p11
    let p27 := of_not_ne (fun hu => cl118 p25 p26 hu)
    let p28 := fun hu => cl393 p27 hu
    let p29 := of_not_ne (fun hu => cl134 p16 hu p28)
    let p30 := fun hu => cl407 p29 hu
    let p31 := fun hu => cl583 hu p16 p21 p13 p30
    let p32 := of_not_ne (fun hu => cl474 p1 hu p23 p26)
    let p33 := fun hu => cl376 p32 hu
    let p34 := of_not_ne (fun hu => cl150 p33 p30 hu)
    let p35 := fun hu => cl348 hu p34
    let p36 := of_not_ne (fun hu => cl74 p31 hu p35)
    let p37 := fun hu => cl296 hu p36
    let p38 := fun hu => cl100 p32 hu
    let p39 := of_not_ne (fun hu => cl459 p1 hu p37 p38)
    let p40 := fun hu => cl355 hu a2
    let p41 := of_not_ne (fun hu => cl584 p36 p16 p20 p40 p13 hu)
    cl96 p39 p41
  have cl656 : col 37 ≠ 1 → col 17 = 1 → col 33 ≠ 0 → col 6 = 2 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl179 hu a1
    let p1 := fun hu => cl646 hu
    let p2 := fun hu => cl583 hu a2 p0 p1 a0
    let p3 := fun hu => cl249 a3 hu
    let p4 := fun hu => cl584 hu a2 a1 a4 p1 p3
    let p5 := of_not_ne (fun hu => cl74 p2 p4 hu)
    let p6 := fun hu => cl348 p5 hu
    let p7 := of_not_ne (fun hu => cl150 hu a0 p6)
    let p8 := fun hu => cl376 hu p7
    let p9 := fun hu => cl200 hu a1
    let p10 := of_not_ne (fun hu => cl585 p5 p9 a4 p3 hu)
    let p11 := fun hu => cl302 p10 hu
    let p12 := fun hu => cl252 a3 hu
    cl98 p8 p11 p12
  have cl657 : col 17 = 1 → col 42 = 0 → col 6 = 2 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl367 hu a1
    let p1 := fun hu => cl610 hu p0
    let p2 := of_not_ne (fun hu => cl656 hu a0 p1 a2 a3)
    let p3 := fun hu => cl377 hu p2
    let p4 := fun hu => cl252 a2 hu
    let p5 := of_not_ne (fun hu => cl98 hu p3 p4)
    let p6 := fun hu => cl373 p5 hu
    let p7 := fun hu => cl415 hu a1
    let p8 := fun hu => cl602 a0 hu
    let p9 := of_not_ne (fun hu => cl146 p7 hu p8)
    let p10 := fun hu => cl395 hu p9
    let p11 := fun hu => cl407 hu p2
    let p12 := of_not_ne (fun hu => cl134 p1 p11 hu)
    let p13 := fun hu => cl393 hu p12
    cl118 p6 p10 p13
  have cl658 : col 42 = 0 → col 12 ≠ 2 → col 26 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl379 hu a0
    let p1 := fun hu => cl334 hu a2
    let p2 := of_not_ne (fun hu => cl655 hu a1 a2)
    let p3 := fun hu => cl355 hu a2
    let p4 := fun hu => cl657 hu a0 p2 p3
    let p5 := of_not_ne (fun hu => cl70 p1 p4 hu)
    let p6 := fun hu => cl333 p5 hu
    let p7 := of_not_ne (fun hu => cl102 p0 hu p6)
    let p8 := fun hu => cl272 hu p7
    let p9 := fun hu => cl382 a2 hu
    let p10 := fun hu => cl281 hu p7
    let p11 := fun hu => cl480 hu p9 p10 a1
    let p12 := fun hu => cl255 p2 hu
    let p13 := fun hu => cl481 hu p8 p11 p12
    let p14 := fun hu => cl642 hu p6 a1 a2
    let p15 := of_not_ne (fun hu => cl158 p13 hu p14)
    let p16 := fun hu => cl389 hu p15
    let p17 := of_not_ne (fun hu => cl110 hu p16 p12)
    let p18 := fun hu => cl385 p17 hu
    let p19 := fun hu => cl415 hu a0
    let p20 := fun hu => cl413 hu p15
    let p21 := of_not_ne (fun hu => cl146 p19 p20 hu)
    let p22 := fun hu => cl396 hu p21
    let p23 := of_not_ne (fun hu => cl118 p18 hu p22)
    let p24 := fun hu => cl374 hu p23
    let p25 := fun hu => cl252 p2 hu
    let p26 := of_not_ne (fun hu => cl98 hu p24 p25)
    let p27 := fun hu => cl301 hu p26
    let p28 := fun hu => cl187 hu a0
    let p29 := fun hu => cl180 hu p5
    let p30 := of_not_ne (fun hu => cl2 p28 hu p29)
    let p31 := fun hu => cl182 p30 hu
    let p32 := fun hu => cl367 hu a0
    let p33 := fun hu => cl610 hu p32
    let p34 := fun hu => cl392 p23 hu
    let p35 := of_not_ne (fun hu => cl134 p33 p34 hu)
    let p36 := fun hu => cl351 hu p35
    let p37 := of_not_ne (fun hu => cl78 hu p31 p36)
    let p38 := fun hu => cl337 hu p37
    let p39 := fun hu => cl29 hu p2
    let p40 := fun hu => cl576 hu p18 p39 p12 p36 p34
    let p41 := of_not_ne (fun hu => cl74 p38 p40 hu)
    let p42 := fun hu => cl297 hu p41
    let p43 := of_not_ne (fun hu => cl46 p27 hu p42)
    let p44 := fun hu => cl299 p43 hu
    let p45 := fun hu => cl249 p2 hu
    let p46 := of_not_ne (fun hu => cl94 hu p44 p45)
    let p47 := fun hu => cl370 p46 hu
    let p48 := fun hu => cl185 p30 hu
    let p49 := fun hu => cl345 p41 hu
    let p50 := of_not_ne (fun hu => cl142 hu p48 p49)
    let p51 := fun hu => cl208 hu p50
    let p52 := fun hu => cl201 hu p5
    let p53 := of_not_ne (fun hu => cl10 p51 hu p52)
    let p54 := fun hu => cl206 p53 hu
    let p55 := fun hu => cl342 p41 hu
    cl114 p47 p54 p55
  have cl659 : col 12 ≠ 2 → col 26 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl655 hu a0 a1)
    let p1 := fun hu => cl641 hu a1
    let p2 := fun hu => cl658 hu a0 a1
    let p3 := fun hu => cl646 hu
    let p4 := of_not_ne (fun hu => cl170 p2 hu p3)
    let p5 := of_not_ne (fun hu => cl553 a1 p1 p4 hu)
    let p6 := fun hu => cl373 hu p5
    let p7 := fun hu => cl334 hu a1
    let p8 := fun hu => cl394 p5 hu
    let p9 := fun hu => cl416 hu p4
    let p10 := of_not_ne (fun hu => cl146 p8 p9 hu)
    let p11 := fun hu => cl602 hu p10
    let p12 := of_not_ne (fun hu => cl70 p7 p11 hu)
    let p13 := fun hu => cl180 hu p12
    let p14 := fun hu => cl414 p10 hu
    let p15 := of_not_ne (fun hu => cl644 p0 hu p6 p13 p2 p14 a1)
    let p16 := fun hu => cl298 p15 hu
    let p17 := of_not_ne (fun hu => cl643 p16 hu p13 p2 p14 a1)
    let p18 := fun hu => cl249 p0 hu
    let p19 := of_not_ne (fun hu => cl94 p16 hu p18)
    cl353 p17 p19
  have cl660 : col 42 = 1 → col 26 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl641 hu a1
    let p1 := of_not_ne (fun hu => cl553 a1 p0 a0 hu)
    let p2 := of_not_ne (fun hu => cl659 hu a1)
    let p3 := of_not_ne (fun hu => cl630 a0 hu p2 a1)
    cl394 p1 p3
  have cl661 : col 17 ≠ 1 → col 26 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl660 hu a1
    let p1 := fun hu => cl646 hu
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl415 hu p2
    let p4 := fun hu => cl187 hu p2
    let p5 := fun hu => cl641 hu a1
    let p6 := of_not_ne (fun hu => cl659 hu a1)
    let p7 := fun hu => cl246 hu p6
    let p8 := of_not_ne (fun hu => cl26 p5 hu p7)
    let p9 := fun hu => cl652 hu p4 a0 p8 a1
    let p10 := fun hu => cl334 hu a1
    let p11 := of_not_ne (fun hu => cl70 p10 a0 hu)
    let p12 := fun hu => cl180 hu p11
    let p13 := of_not_ne (fun hu => cl651 p9 hu p2 p12 p7 a1)
    let p14 := fun hu => cl373 p13 hu
    let p15 := fun hu => cl379 hu p2
    let p16 := fun hu => cl333 p11 hu
    let p17 := of_not_ne (fun hu => cl102 p15 hu p16)
    let p18 := fun hu => cl272 hu p17
    let p19 := fun hu => cl309 p6 hu
    let p20 := of_not_ne (fun hu => cl535 a1 p18 hu p19)
    let p21 := fun hu => cl388 hu p20
    let p22 := fun hu => cl254 p8 hu
    let p23 := of_not_ne (fun hu => cl110 p21 p22 hu)
    let p24 := fun hu => cl387 p23 hu
    let p25 := of_not_ne (fun hu => cl118 p14 hu p24)
    let p26 := fun hu => cl395 p25 hu
    let p27 := fun hu => cl160 p20 hu
    let p28 := of_not_ne (fun hu => cl653 p2 a0 p27 hu p7 a1)
    let p29 := fun hu => cl235 p28 hu
    let p30 := fun hu => cl281 hu p17
    let p31 := of_not_ne (fun hu => cl38 p29 p30 hu)
    let p32 := fun hu => cl288 p31 hu
    cl146 p3 p26 p32
  have cl662 : col 26 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl661 hu a0)
    let p1 := fun hu => cl660 hu a0
    let p2 := fun hu => cl646 hu
    let p3 := of_not_ne (fun hu => cl170 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl659 hu a0)
    let p5 := fun hu => cl240 hu p4
    let p6 := fun hu => cl274 hu a0
    let p7 := fun hu => cl332 p0 hu
    let p8 := fun hu => cl546 hu p5 p6 p7
    let p9 := of_not_ne (fun hu => cl587 p3 hu p8 p7)
    cl602 p0 p9
  have cl663 : col 24 = 0 → col 37 ≠ 1 → col 24 ≠ 2 → col 17 = 1 → col 6 ≠ 2 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl179 hu a3
    let p1 := fun hu => cl646 hu
    let p2 := fun hu => cl583 hu a5 p0 p1 a1
    let p3 := fun hu => cl376 a0 hu
    let p4 := of_not_ne (fun hu => cl150 p3 a1 hu)
    let p5 := fun hu => cl348 hu p4
    let p6 := of_not_ne (fun hu => cl74 p2 hu p5)
    let p7 := fun hu => cl250 hu a0
    let p8 := of_not_ne (fun hu => cl26 p7 hu a4)
    let p9 := fun hu => cl296 hu p6
    let p10 := of_not_ne (fun hu => cl459 p8 hu p9 a2)
    let p11 := fun hu => cl352 hu p10
    let p12 := fun hu => cl96 p10 hu
    cl584 p6 a5 a3 p11 p1 p12
  have cl664 : col 17 = 1 → col 6 ≠ 2 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl602 a0 hu
    let p1 := fun hu => cl332 a0 hu
    let p2 := of_not_ne (fun hu => cl587 a3 p0 hu p1)
    let p3 := fun hu => cl367 hu a3
    let p4 := fun hu => cl610 hu p3
    let p5 := fun hu => cl415 hu a3
    let p6 := of_not_ne (fun hu => cl146 p5 hu p0)
    let p7 := fun hu => cl395 hu p6
    let p8 := of_not_ne (fun hu => cl118 a2 p7 hu)
    let p9 := fun hu => cl393 p8 hu
    let p10 := of_not_ne (fun hu => cl134 p4 hu p9)
    let p11 := fun hu => cl407 p10 hu
    let p12 := fun hu => cl375 hu p8
    let p13 := fun hu => cl663 hu p11 p12 a0 a1 p4
    let p14 := of_not_ne (fun hu => cl98 p13 hu p12)
    let p15 := fun hu => cl251 hu p14
    let p16 := of_not_ne (fun hu => cl26 hu p15 a1)
    let p17 := fun hu => cl244 p16 hu
    let p18 := fun hu => cl283 p2 hu
    let p19 := fun hu => cl662 hu
    let p20 := fun hu => cl335 a0 hu
    let p21 := of_not_ne (fun hu => cl106 p19 p20 hu)
    let p22 := fun hu => cl384 p21 hu
    let p23 := of_not_ne (fun hu => cl126 p18 hu p22)
    let p24 := fun hu => cl308 hu p23
    let p25 := of_not_ne (fun hu => cl50 p17 p24 hu)
    let p26 := fun hu => cl240 hu p25
    let p27 := fun hu => cl235 hu p2
    let p28 := fun hu => cl287 hu p6
    let p29 := fun hu => cl460 p16 p27 p28 hu
    let p30 := of_not_ne (fun hu => cl511 p6 p29 hu p27 a2)
    let p31 := fun hu => cl35 hu p30
    cl546 p2 p26 p31 p1
  have cl665 : col 25 ≠ 1 → col 39 = 0 → col 12 ≠ 0 → col 36 ≠ 2 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl662 hu
    let p1 := fun hu => cl277 hu a1
    let p2 := of_not_ne (fun hu => cl633 a0 a3 hu a4 p1)
    let p3 := fun hu => cl24 hu p2
    let p4 := fun hu => cl243 p2 hu
    let p5 := of_not_ne (fun hu => cl481 a1 hu p3 p4)
    let p6 := fun hu => cl275 p5 hu
    let p7 := of_not_ne (fun hu => cl106 p0 p6 hu)
    let p8 := fun hu => cl400 hu a1
    let p9 := fun hu => cl240 p2 hu
    let p10 := of_not_ne (fun hu => cl50 a2 hu p9)
    let p11 := fun hu => cl308 p10 hu
    let p12 := of_not_ne (fun hu => cl126 p8 p11 hu)
    cl384 p7 p12
  have cl666 : col 39 ≠ 2 → col 12 ≠ 0 → col 36 ≠ 2 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl662 hu
    let p1 := fun hu => cl415 hu a4
    let p2 := of_not_ne (fun hu => cl146 p1 hu a2)
    let p3 := fun hu => cl413 p2 hu
    let p4 := of_not_ne (fun hu => cl158 hu p3 a0)
    let p5 := fun hu => cl277 hu p4
    let p6 := of_not_ne (fun hu => cl665 hu p4 a1 a2 a4)
    let p7 := fun hu => cl272 hu p6
    let p8 := of_not_ne (fun hu => cl34 p5 p7 hu)
    let p9 := fun hu => cl276 p8 hu
    let p10 := of_not_ne (fun hu => cl106 p0 hu p9)
    let p11 := fun hu => cl395 hu p2
    let p12 := of_not_ne (fun hu => cl118 a3 p11 hu)
    let p13 := fun hu => cl387 hu p12
    let p14 := of_not_ne (fun hu => cl481 p4 p7 hu p13)
    let p15 := fun hu => cl400 hu p4
    let p16 := fun hu => cl287 hu p2
    let p17 := of_not_ne (fun hu => cl480 p14 p15 p16 hu)
    let p18 := fun hu => cl306 p17 hu
    let p19 := fun hu => cl53 hu p17
    cl492 p10 p18 p15 p19
  have cl667 : col 29 = 2 → col 24 ≠ 0 → col 6 ≠ 2 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl387 hu a0
    let p1 := fun hu => cl121 hu a0
    let p2 := fun hu => cl474 hu a1 p0 p1
    let p3 := of_not_ne (fun hu => cl26 hu p2 a2)
    let p4 := fun hu => cl415 hu a4
    let p5 := fun hu => cl396 a0 hu
    let p6 := of_not_ne (fun hu => cl146 p4 hu p5)
    let p7 := fun hu => cl287 hu p6
    let p8 := fun hu => cl244 p3 hu
    let p9 := of_not_ne (fun hu => cl666 hu p8 p5 a3 a4)
    let p10 := of_not_ne (fun hu => cl460 p3 hu p7 p9)
    let p11 := fun hu => cl232 p10 hu
    let p12 := fun hu => cl279 hu p9
    let p13 := of_not_ne (fun hu => cl34 p11 hu p12)
    let p14 := fun hu => cl235 p10 hu
    let p15 := of_not_ne (fun hu => cl587 a4 p5 p14 hu)
    cl272 p13 p15
  have cl668 : col 25 = 1 → col 5 ≠ 2 → col 12 ≠ 0 → col 9 ≠ 2 → col 36 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl272 hu a0
    let p1 := fun hu => cl332 hu a0
    let p2 := fun hu => cl661 p1 hu
    let p3 := fun hu => cl281 hu a0
    let p4 := of_not_ne (fun hu => cl38 hu p3 a3)
    let p5 := fun hu => cl235 hu p4
    let p6 := of_not_ne (fun hu => cl22 p5 hu a1)
    let p7 := fun hu => cl239 p6 hu
    let p8 := of_not_ne (fun hu => cl50 a2 p7 hu)
    let p9 := fun hu => cl306 p8 hu
    let p10 := fun hu => cl283 p4 hu
    let p11 := fun hu => cl492 hu p9 p10 p7
    let p12 := of_not_ne (fun hu => cl106 p2 p11 hu)
    let p13 := fun hu => cl276 hu p12
    let p14 := of_not_ne (fun hu => cl34 hu p0 p13)
    let p15 := fun hu => cl309 p8 hu
    let p16 := of_not_ne (fun hu => cl126 p10 hu p15)
    let p17 := of_not_ne (fun hu => cl541 p16 hu a3 a4)
    cl277 p14 p17
  have cl669 : col 8 = 1 → col 31 ≠ 1 → col 39 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl278 a0 hu
    let p1 := of_not_ne (fun hu => cl158 hu p0 a2)
    let p2 := fun hu => cl400 hu p1
    let p3 := fun hu => cl662 hu
    let p4 := fun hu => cl275 a0 hu
    let p5 := of_not_ne (fun hu => cl106 p3 p4 hu)
    let p6 := fun hu => cl384 p5 hu
    cl126 p2 a1 p6
  have cl670 : col 6 = 0 → col 36 = 2 → col 36 ≠ 1 → col 27 ≠ 1 → col 29 ≠ 0 → col 25 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl253 a0 hu
    let p1 := of_not_ne (fun hu => cl110 p0 a3 hu)
    let p2 := fun hu => cl243 hu p1
    let p3 := fun hu => cl244 a0 hu
    let p4 := fun hu => cl288 hu a1
    let p5 := fun hu => cl668 hu p2 p3 p4 a2
    let p6 := fun hu => cl598 hu a4 p5 a1
    let p7 := fun hu => cl414 a1 hu
    let p8 := fun hu => cl669 hu p6 p7
    let p9 := fun hu => cl641 a0 hu
    let p10 := of_not_ne (fun hu => cl102 a5 p5 hu)
    let p11 := fun hu => cl333 hu p10
    let p12 := of_not_ne (fun hu => cl621 a1 p8 p9 p11 hu p0)
    let p13 := fun hu => cl273 hu p10
    let p14 := of_not_ne (fun hu => cl578 p12 p13 hu p5)
    let p15 := fun hu => cl283 p14 hu
    let p16 := fun hu => cl239 p12 hu
    let p17 := of_not_ne (fun hu => cl50 p3 p16 hu)
    let p18 := fun hu => cl309 p17 hu
    cl126 p15 p6 p18
  have cl671 : col 31 ≠ 0 → col 2 ≠ 0 → col 31 ≠ 1 → col 6 = 1 → col 36 = 2 → col 27 ≠ 1 → col 24 ≠ 0 → col 17 ≠ 1 → col 6 ≠ 2 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl248 a3 hu
    let p1 := of_not_ne (fun hu => cl126 a0 a2 hu)
    let p2 := fun hu => cl384 hu p1
    let p3 := fun hu => cl245 a3 hu
    let p4 := of_not_ne (fun hu => cl494 hu a1 a7 p2 a0 p3)
    let p5 := fun hu => cl354 p4 hu
    let p6 := of_not_ne (fun hu => cl94 hu p0 p5)
    let p7 := fun hu => cl370 p6 hu
    let p8 := fun hu => cl204 hu p4
    let p9 := of_not_ne (fun hu => cl10 a1 hu p8)
    let p10 := fun hu => cl206 p9 hu
    let p11 := of_not_ne (fun hu => cl114 p7 p10 hu)
    let p12 := fun hu => cl342 hu p11
    let p13 := fun hu => cl618 hu p12 p5 p3 p2 a0 a8 a4
    let p14 := of_not_ne (fun hu => cl2 a9 p13 hu)
    let p15 := of_not_ne (fun hu => cl488 a3 hu p5 a6)
    let p16 := fun hu => cl296 p15 hu
    let p17 := of_not_ne (fun hu => cl74 hu p16 p12)
    let p18 := fun hu => cl343 p17 hu
    cl612 p14 a2 p18 p16 a5 a8 a4
  have cl672 : col 25 ≠ 1 → col 24 ≠ 0 → col 6 ≠ 2 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl415 hu a4
    let p1 := fun hu => cl667 hu a1 a2 a3 a4
    let p2 := of_not_ne (fun hu => cl118 a3 hu p1)
    let p3 := fun hu => cl395 p2 hu
    let p4 := of_not_ne (fun hu => cl146 p0 p3 hu)
    let p5 := fun hu => cl598 hu a3 a0 p4
    let p6 := fun hu => cl414 p4 hu
    let p7 := fun hu => cl669 hu p5 p6
    let p8 := fun hu => cl662 hu
    let p9 := fun hu => cl379 hu a4
    let p10 := of_not_ne (fun hu => cl102 p9 a0 hu)
    let p11 := fun hu => cl333 hu p10
    let p12 := fun hu => cl273 hu p10
    let p13 := fun hu => cl664 hu a2 a3 a4
    let p14 := of_not_ne (fun hu => cl70 hu p13 p11)
    let p15 := fun hu => cl199 hu p14
    let p16 := fun hu => cl386 hu p2
    let p17 := fun hu => cl670 hu p4 p3 p16 a3 p9
    let p18 := of_not_ne (fun hu => cl26 p17 hu a2)
    let p19 := fun hu => cl187 hu a4
    let p20 := of_not_ne (fun hu => cl671 hu p15 p5 p18 p4 p16 a1 p13 a2 p19)
    let p21 := fun hu => cl283 hu p20
    let p22 := fun hu => cl578 hu p12 p21 a0
    let p23 := of_not_ne (fun hu => cl621 p4 p7 p8 p11 p22 hu)
    let p24 := fun hu => cl282 hu p10
    let p25 := of_not_ne (fun hu => cl609 p20 p18 hu p24)
    cl112 p23 p25
  have cl673 : col 31 ≠ 1 → col 31 ≠ 0 → col 6 = 1 → col 36 = 2 → col 27 ≠ 1 → col 24 ≠ 0 → col 17 ≠ 1 → col 6 ≠ 2 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl187 hu a8
    let p1 := of_not_ne (fun hu => cl671 a1 hu a0 a2 a3 a4 a5 a6 a7 p0)
    let p2 := fun hu => cl208 p1 hu
    let p3 := fun hu => cl199 p1 hu
    let p4 := of_not_ne (fun hu => cl70 p3 a6 hu)
    let p5 := fun hu => cl180 hu p4
    let p6 := of_not_ne (fun hu => cl2 p0 hu p5)
    let p7 := fun hu => cl185 p6 hu
    let p8 := fun hu => cl379 hu a8
    let p9 := of_not_ne (fun hu => cl126 a1 a0 hu)
    let p10 := fun hu => cl309 hu p9
    let p11 := fun hu => cl659 p10 hu
    let p12 := fun hu => cl384 hu p9
    let p13 := of_not_ne (fun hu => cl106 p11 hu p12)
    let p14 := fun hu => cl245 a2 hu
    let p15 := of_not_ne (fun hu => cl492 p13 hu a1 p14)
    let p16 := fun hu => cl354 p15 hu
    let p17 := of_not_ne (fun hu => cl617 p4 hu p8 p16 p14 p12 a1 a7 a3)
    let p18 := fun hu => cl345 p17 hu
    cl142 p2 p7 p18
  have cl674 : col 24 ≠ 0 → col 6 ≠ 2 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl672 hu a0 a1 a2 a3)
    let p1 := fun hu => cl281 hu p0
    let p2 := fun hu => cl415 hu a3
    let p3 := fun hu => cl667 hu a0 a1 a2 a3
    let p4 := of_not_ne (fun hu => cl118 a2 hu p3)
    let p5 := fun hu => cl395 p4 hu
    let p6 := of_not_ne (fun hu => cl146 p2 p5 hu)
    let p7 := fun hu => cl288 hu p6
    let p8 := of_not_ne (fun hu => cl38 hu p1 p7)
    let p9 := fun hu => cl283 p8 hu
    let p10 := fun hu => cl386 hu p4
    let p11 := fun hu => cl379 hu a3
    let p12 := fun hu => cl670 hu p6 p5 p10 a2 p11
    let p13 := of_not_ne (fun hu => cl26 p12 hu a1)
    let p14 := fun hu => cl664 hu a1 a2 a3
    let p15 := of_not_ne (fun hu => cl673 hu p9 p13 p6 p10 a0 p14 a1 a3)
    let p16 := of_not_ne (fun hu => cl541 p15 hu p7 p5)
    let p17 := fun hu => cl277 hu p16
    let p18 := fun hu => cl272 hu p0
    let p19 := fun hu => cl662 hu
    let p20 := fun hu => cl383 hu p15
    let p21 := of_not_ne (fun hu => cl106 p19 p20 hu)
    let p22 := fun hu => cl276 hu p21
    cl34 p17 p18 p22
  have cl675 : col 31 = 1 → col 36 = 2 → col 29 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl288 hu a1
    let p1 := fun hu => cl149 hu a1
    let p2 := of_not_ne (fun hu => cl541 a0 hu p0 p1)
    let p3 := fun hu => cl277 hu p2
    let p4 := of_not_ne (fun hu => cl598 a0 a2 hu a1)
    let p5 := fun hu => cl272 hu p4
    let p6 := fun hu => cl602 hu a1
    let p7 := fun hu => cl661 p6 hu
    let p8 := fun hu => cl383 hu a0
    let p9 := of_not_ne (fun hu => cl106 p7 p8 hu)
    let p10 := fun hu => cl276 hu p9
    cl34 p3 p5 p10
  have cl676 : col 17 = 2 → col 28 ≠ 0 → col 26 ≠ 2 → col 31 ≠ 0 → col 36 = 2 → col 12 ≠ 1 → col 6 ≠ 2 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl187 hu a7
    let p1 := fun hu => cl180 hu a0
    let p2 := of_not_ne (fun hu => cl2 p0 hu p1)
    let p3 := fun hu => cl185 p2 hu
    let p4 := fun hu => cl379 hu a7
    let p5 := fun hu => cl73 hu a0
    let p6 := fun hu => cl661 p5 hu
    let p7 := of_not_ne (fun hu => cl106 p6 hu a2)
    let p8 := of_not_ne (fun hu => cl492 p7 hu a3 a5)
    let p9 := fun hu => cl354 p8 hu
    let p10 := of_not_ne (fun hu => cl617 a0 hu p4 p9 a5 a2 a3 a6 a4)
    let p11 := fun hu => cl345 p10 hu
    let p12 := of_not_ne (fun hu => cl142 hu p3 p11)
    let p13 := fun hu => cl208 hu p12
    let p14 := fun hu => cl342 p10 hu
    let p15 := of_not_ne (fun hu => cl114 a1 hu p14)
    let p16 := fun hu => cl206 hu p15
    let p17 := fun hu => cl201 hu a0
    cl10 p13 p16 p17
  have cl677 : col 31 ≠ 0 → col 31 ≠ 1 → col 18 ≠ 1 → col 36 = 2 → col 27 ≠ 1 → col 23 ≠ 1 → col 12 ≠ 1 → col 17 ≠ 1 → col 6 ≠ 2 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl187 hu a9
    let p1 := of_not_ne (fun hu => cl126 a0 a1 hu)
    let p2 := fun hu => cl309 hu p1
    let p3 := fun hu => cl659 p2 hu
    let p4 := fun hu => cl384 hu p1
    let p5 := of_not_ne (fun hu => cl106 p3 hu p4)
    let p6 := of_not_ne (fun hu => cl492 p5 hu a0 a6)
    let p7 := fun hu => cl354 p6 hu
    let p8 := of_not_ne (fun hu => cl94 hu a5 p7)
    let p9 := fun hu => cl370 p8 hu
    let p10 := fun hu => cl676 hu p9 p4 a0 a3 a6 a8 a9
    let p11 := of_not_ne (fun hu => cl70 hu a7 p10)
    let p12 := fun hu => cl199 hu p11
    let p13 := fun hu => cl204 hu p6
    let p14 := of_not_ne (fun hu => cl10 p12 hu p13)
    let p15 := fun hu => cl206 p14 hu
    let p16 := of_not_ne (fun hu => cl114 p9 p15 hu)
    let p17 := fun hu => cl342 hu p16
    let p18 := fun hu => cl618 hu p17 p7 a6 p4 a0 a8 a3
    let p19 := of_not_ne (fun hu => cl2 p0 p18 hu)
    let p20 := of_not_ne (fun hu => cl74 hu a2 p17)
    let p21 := fun hu => cl343 p20 hu
    cl612 p19 a1 p21 a2 a4 a8 a3
  have cl678 : col 36 = 2 → col 6 ≠ 2 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl675 hu a0 a2
    let p1 := fun hu => cl414 a0 hu
    let p2 := fun hu => cl669 hu p0 p1
    let p3 := fun hu => cl602 hu a0
    let p4 := fun hu => cl661 p3 hu
    let p5 := of_not_ne (fun hu => cl674 hu a1 a2 a3)
    let p6 := fun hu => cl376 p5 hu
    let p7 := fun hu => cl367 hu a3
    let p8 := fun hu => cl610 hu p7
    let p9 := fun hu => cl396 hu a0
    let p10 := of_not_ne (fun hu => cl118 a2 hu p9)
    let p11 := fun hu => cl392 p10 hu
    let p12 := of_not_ne (fun hu => cl134 p8 p11 hu)
    let p13 := fun hu => cl408 p12 hu
    let p14 := of_not_ne (fun hu => cl150 p6 hu p13)
    let p15 := fun hu => cl347 hu p14
    let p16 := fun hu => cl386 hu p10
    let p17 := fun hu => cl250 hu p5
    let p18 := of_not_ne (fun hu => cl26 p17 hu a1)
    let p19 := fun hu => cl248 p18 hu
    let p20 := fun hu => cl245 p18 hu
    let p21 := of_not_ne (fun hu => cl677 hu p0 p15 a0 p16 p19 p20 p3 a1 a3)
    let p22 := fun hu => cl283 hu p21
    let p23 := fun hu => cl288 hu a0
    let p24 := of_not_ne (fun hu => cl38 p22 hu p23)
    let p25 := fun hu => cl236 hu p24
    let p26 := of_not_ne (fun hu => cl609 p21 p18 hu p23)
    let p27 := fun hu => cl112 hu p26
    let p28 := of_not_ne (fun hu => cl621 a0 p2 p4 hu p25 p27)
    let p29 := fun hu => cl379 hu a3
    let p30 := fun hu => cl281 p24 hu
    let p31 := of_not_ne (fun hu => cl102 p29 p30 hu)
    cl333 p28 p31
  have cl679 : col 31 = 0 → col 37 = 2 → col 37 ≠ 1 → col 27 ≠ 2 → col 36 ≠ 2 → col 6 = 1 → col 24 ≠ 2 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl367 hu a7
    let p1 := fun hu => cl610 hu p0
    let p2 := fun hu => cl283 hu a0
    let p3 := of_not_ne (fun hu => cl587 a7 a4 p2 hu)
    let p4 := of_not_ne (fun hu => cl609 a0 a5 a3 hu)
    let p5 := fun hu => cl41 hu p4
    let p6 := fun hu => cl415 hu a7
    let p7 := of_not_ne (fun hu => cl146 p6 hu a4)
    let p8 := fun hu => cl400 a0 hu
    let p9 := fun hu => cl307 hu a0
    let p10 := fun hu => cl534 hu a5 p8 p9
    let p11 := of_not_ne (fun hu => cl466 a5 p9 hu a3)
    let p12 := fun hu => cl23 hu p11
    let p13 := fun hu => cl251 a5 hu
    let p14 := of_not_ne (fun hu => cl98 hu p13 a6)
    let p15 := fun hu => cl373 p14 hu
    let p16 := of_not_ne (fun hu => cl511 p7 hu p10 p12 p15)
    let p17 := fun hu => cl105 p3 hu
    let p18 := of_not_ne (fun hu => cl458 hu p5 a1 p16 p17)
    let p19 := fun hu => cl210 p18 hu
    let p20 := fun hu => cl207 p18 hu
    let p21 := fun hu => cl245 a5 hu
    let p22 := of_not_ne (fun hu => cl50 p9 p21 hu)
    let p23 := fun hu => cl306 p22 hu
    let p24 := fun hu => cl201 p18 hu
    let p25 := of_not_ne (fun hu => cl461 p3 p19 p20 p23 p24 p5 a1 p16 hu)
    let p26 := fun hu => cl5 hu p25
    let p27 := fun hu => cl172 a7 hu
    let p28 := fun hu => cl583 hu p1 p26 p27 a2
    let p29 := fun hu => cl348 hu a1
    let p30 := of_not_ne (fun hu => cl74 p28 hu p29)
    let p31 := fun hu => cl296 hu p30
    let p32 := of_not_ne (fun hu => cl459 a5 hu p31 a6)
    let p33 := fun hu => cl341 p30 hu
    let p34 := of_not_ne (fun hu => cl114 hu p33 p20)
    cl370 p32 p34
  have cl680 : col 18 = 1 → col 2 ≠ 0 → col 20 ≠ 2 → col 6 = 1 → col 24 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl296 hu a0
    let p1 := of_not_ne (fun hu => cl459 a3 hu p0 a4)
    let p2 := fun hu => cl352 hu p1
    let p3 := of_not_ne (fun hu => cl82 p2 hu a2)
    let p4 := fun hu => cl203 hu p3
    let p5 := fun hu => cl370 p1 hu
    let p6 := fun hu => cl341 a0 hu
    let p7 := of_not_ne (fun hu => cl114 p5 p6 hu)
    let p8 := fun hu => cl207 hu p7
    cl10 a1 p4 p8
  have cl681 : col 6 ≠ 2 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl664 hu a0 a1 a2
    let p1 := fun hu => cl662 hu
    let p2 := of_not_ne (fun hu => cl674 hu a0 a1 a2)
    let p3 := fun hu => cl376 p2 hu
    let p4 := fun hu => cl367 hu a2
    let p5 := fun hu => cl610 hu p4
    let p6 := fun hu => cl415 hu a2
    let p7 := fun hu => cl678 hu a0 a1 a2
    let p8 := of_not_ne (fun hu => cl146 p6 hu p7)
    let p9 := fun hu => cl395 hu p8
    let p10 := of_not_ne (fun hu => cl118 a1 p9 hu)
    let p11 := fun hu => cl393 p10 hu
    let p12 := of_not_ne (fun hu => cl134 p5 hu p11)
    let p13 := fun hu => cl407 p12 hu
    let p14 := of_not_ne (fun hu => cl150 p3 p13 hu)
    let p15 := fun hu => cl387 hu p10
    let p16 := fun hu => cl250 hu p2
    let p17 := of_not_ne (fun hu => cl26 p16 hu a0)
    let p18 := fun hu => cl100 p2 hu
    let p19 := fun hu => cl679 hu p14 p13 p15 p7 p17 p18 a2
    let p20 := fun hu => cl254 p17 hu
    let p21 := of_not_ne (fun hu => cl110 hu p20 p15)
    let p22 := fun hu => cl388 p21 hu
    let p23 := fun hu => cl413 p8 hu
    let p24 := of_not_ne (fun hu => cl158 p22 p23 hu)
    let p25 := fun hu => cl402 hu p24
    let p26 := of_not_ne (fun hu => cl126 p19 hu p25)
    let p27 := fun hu => cl383 hu p26
    let p28 := of_not_ne (fun hu => cl106 p1 p27 hu)
    let p29 := fun hu => cl336 hu p28
    let p30 := of_not_ne (fun hu => cl70 hu p0 p29)
    let p31 := fun hu => cl199 hu p30
    let p32 := fun hu => cl357 hu p28
    let p33 := fun hu => cl680 hu p31 p32 p17 p18
    let p34 := fun hu => cl348 hu p14
    let p35 := of_not_ne (fun hu => cl74 hu p33 p34)
    let p36 := fun hu => cl172 a2 hu
    let p37 := of_not_ne (fun hu => cl583 p35 p5 hu p36 p13)
    let p38 := fun hu => cl337 p35 hu
    let p39 := of_not_ne (fun hu => cl508 p30 p32 p33 p38 p17 p18 hu)
    cl5 p37 p39
  have cl682 : col 36 ≠ 2 → col 17 ≠ 1 → col 26 = 2 → col 24 = 0 → col 18 ≠ 1 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl336 hu a2
    let p1 := of_not_ne (fun hu => cl70 hu a1 p0)
    let p2 := fun hu => cl108 hu a2
    let p3 := fun hu => cl384 a2 hu
    let p4 := fun hu => cl276 hu a2
    let p5 := of_not_ne (fun hu => cl681 hu a5 a6)
    let p6 := fun hu => cl246 p5 hu
    let p7 := fun hu => cl376 a3 hu
    let p8 := fun hu => cl367 hu a6
    let p9 := fun hu => cl610 hu p8
    let p10 := fun hu => cl415 hu a6
    let p11 := of_not_ne (fun hu => cl146 p10 hu a0)
    let p12 := fun hu => cl395 hu p11
    let p13 := of_not_ne (fun hu => cl118 a5 p12 hu)
    let p14 := fun hu => cl393 p13 hu
    let p15 := of_not_ne (fun hu => cl134 p9 hu p14)
    let p16 := fun hu => cl407 p15 hu
    let p17 := of_not_ne (fun hu => cl150 p7 p16 hu)
    let p18 := fun hu => cl348 hu p17
    let p19 := of_not_ne (fun hu => cl74 hu a4 p18)
    let p20 := fun hu => cl337 p19 hu
    let p21 := fun hu => cl172 a6 hu
    let p22 := of_not_ne (fun hu => cl583 p19 p9 hu p21 p16)
    let p23 := fun hu => cl5 p22 hu
    let p24 := of_not_ne (fun hu => cl516 p1 p2 a4 p3 p4 p6 p20 hu p23)
    let p25 := fun hu => cl105 hu p24
    let p26 := of_not_ne (fun hu => cl587 a6 a0 hu p25)
    let p27 := fun hu => cl507 hu a1 a4 p2 p3 p20 p23
    let p28 := of_not_ne (fun hu => cl50 p27 hu p6)
    let p29 := fun hu => cl308 p28 hu
    let p30 := of_not_ne (fun hu => cl126 hu p29 p3)
    cl283 p26 p30
  have cl683 : col 36 = 2 → col 26 = 2 → col 24 ≠ 1 → col 20 ≠ 2 → col 18 ≠ 1 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl187 hu a6
    let p1 := fun hu => cl675 hu a0 a5
    let p2 := fun hu => cl384 a1 hu
    let p3 := of_not_ne (fun hu => cl126 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl681 hu a5 a6)
    let p5 := fun hu => cl414 a0 hu
    let p6 := of_not_ne (fun hu => cl479 p3 hu p4 p5)
    let p7 := fun hu => cl236 hu p6
    let p8 := fun hu => cl108 hu a1
    let p9 := fun hu => cl28 hu p4
    let p10 := fun hu => cl669 hu p1 p5
    let p11 := fun hu => cl276 hu a1
    let p12 := of_not_ne (fun hu => cl34 hu p10 p11)
    let p13 := fun hu => cl232 hu p12
    let p14 := fun hu => cl400 p3 hu
    let p15 := fun hu => cl336 hu a1
    let p16 := fun hu => cl255 p4 hu
    let p17 := fun hu => cl149 hu a0
    let p18 := fun hu => cl577 p7 hu p8 p9 p13 a2 p14 p15 p2 p16 p17
    let p19 := of_not_ne (fun hu => cl74 hu a4 p18)
    let p20 := fun hu => cl337 p19 hu
    let p21 := fun hu => cl367 hu a6
    let p22 := fun hu => cl610 hu p21
    let p23 := fun hu => cl396 hu a0
    let p24 := of_not_ne (fun hu => cl118 a5 hu p23)
    let p25 := fun hu => cl392 p24 hu
    let p26 := of_not_ne (fun hu => cl134 p22 p25 hu)
    let p27 := fun hu => cl351 hu p26
    let p28 := of_not_ne (fun hu => cl78 p20 hu p27)
    let p29 := fun hu => cl182 hu p28
    let p30 := of_not_ne (fun hu => cl2 p0 p29 hu)
    let p31 := fun hu => cl343 p19 hu
    let p32 := fun hu => cl307 hu p3
    let p33 := of_not_ne (fun hu => cl462 p4 hu p32 a3)
    let p34 := of_not_ne (fun hu => cl465 p33 p31 hu a3 p18)
    let p35 := fun hu => cl209 p34 hu
    let p36 := of_not_ne (fun hu => cl142 p31 p35 hu)
    cl186 p30 p36
  have cl684 : col 26 = 2 → col 24 = 0 → col 20 ≠ 2 → col 18 ≠ 1 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl99 a1 hu
    let p1 := fun hu => cl683 hu a0 p0 a2 a3 a4 a5
    let p2 := of_not_ne (fun hu => cl682 p1 hu a0 a1 a3 a4 a5)
    let p3 := of_not_ne (fun hu => cl681 hu a4 a5)
    let p4 := of_not_ne (fun hu => cl657 p2 a5 p3 hu)
    let p5 := fun hu => cl304 hu p4
    let p6 := fun hu => cl246 p3 hu
    let p7 := of_not_ne (fun hu => cl50 p5 hu p6)
    let p8 := fun hu => cl332 p2 hu
    let p9 := of_not_ne (fun hu => cl587 a5 p1 hu p8)
    let p10 := fun hu => cl283 p9 hu
    let p11 := fun hu => cl384 a0 hu
    let p12 := of_not_ne (fun hu => cl126 p10 hu p11)
    cl308 p7 p12
  have cl685 : col 24 = 0 → col 20 ≠ 2 → col 18 ≠ 1 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl662 hu
    let p1 := fun hu => cl684 hu a0 a1 a2 a3 a4
    let p2 := of_not_ne (fun hu => cl106 p0 hu p1)
    let p3 := fun hu => cl383 p2 hu
    let p4 := fun hu => cl356 hu p2
    let p5 := of_not_ne (fun hu => cl82 hu p4 a1)
    let p6 := fun hu => cl304 hu p5
    let p7 := fun hu => cl367 hu a4
    let p8 := fun hu => cl610 hu p7
    let p9 := fun hu => cl301 hu a0
    let p10 := of_not_ne (fun hu => cl681 hu a3 a4)
    let p11 := of_not_ne (fun hu => cl462 p10 hu p6 a1)
    let p12 := fun hu => cl299 hu p11
    let p13 := of_not_ne (fun hu => cl46 p9 p12 hu)
    let p14 := fun hu => cl297 p13 hu
    let p15 := of_not_ne (fun hu => cl74 hu a2 p14)
    let p16 := fun hu => cl337 p15 hu
    let p17 := fun hu => cl187 hu a4
    let p18 := fun hu => cl343 p15 hu
    let p19 := of_not_ne (fun hu => cl465 p11 p18 hu a1 p14)
    let p20 := fun hu => cl209 p19 hu
    let p21 := of_not_ne (fun hu => cl142 p18 p20 hu)
    let p22 := fun hu => cl186 hu p21
    let p23 := of_not_ne (fun hu => cl2 p17 hu p22)
    let p24 := fun hu => cl182 p23 hu
    let p25 := of_not_ne (fun hu => cl78 p16 p24 hu)
    let p26 := fun hu => cl351 p25 hu
    let p27 := of_not_ne (fun hu => cl134 p8 hu p26)
    let p28 := fun hu => cl392 hu p27
    let p29 := of_not_ne (fun hu => cl118 a3 p28 hu)
    let p30 := fun hu => cl396 p29 hu
    let p31 := of_not_ne (fun hu => cl666 hu p6 p30 a3 a4)
    let p32 := fun hu => cl402 hu p31
    let p33 := of_not_ne (fun hu => cl126 hu p3 p32)
    let p34 := fun hu => cl415 hu a4
    let p35 := of_not_ne (fun hu => cl146 p34 hu p30)
    let p36 := fun hu => cl287 hu p35
    let p37 := fun hu => cl275 hu p2
    let p38 := fun hu => cl279 hu p31
    let p39 := of_not_ne (fun hu => cl34 hu p37 p38)
    let p40 := fun hu => cl232 hu p39
    let p41 := fun hu => cl246 p10 hu
    cl475 p33 p36 p40 p41
  have cl686 : col 26 = 1 → col 36 ≠ 2 → col 20 ≠ 2 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl383 a0 hu
    let p1 := fun hu => cl356 hu a0
    let p2 := of_not_ne (fun hu => cl82 hu p1 a2)
    let p3 := fun hu => cl304 hu p2
    let p4 := of_not_ne (fun hu => cl666 hu p3 a1 a3 a4)
    let p5 := fun hu => cl402 hu p4
    let p6 := of_not_ne (fun hu => cl126 hu p0 p5)
    let p7 := fun hu => cl415 hu a4
    let p8 := of_not_ne (fun hu => cl146 p7 hu a1)
    let p9 := fun hu => cl287 hu p8
    let p10 := fun hu => cl275 hu a0
    let p11 := fun hu => cl279 hu p4
    let p12 := of_not_ne (fun hu => cl34 hu p10 p11)
    let p13 := fun hu => cl232 hu p12
    let p14 := of_not_ne (fun hu => cl681 hu a3 a4)
    let p15 := fun hu => cl246 p14 hu
    cl475 p6 p9 p13 p15
  have cl687 : col 31 = 0 → col 8 ≠ 2 → col 36 ≠ 2 → col 12 ≠ 2 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl283 hu a0
    let p1 := of_not_ne (fun hu => cl587 a4 a2 p0 hu)
    let p2 := fun hu => cl281 hu p1
    let p3 := of_not_ne (fun hu => cl475 a0 p2 hu a3)
    let p4 := fun hu => cl272 hu p1
    let p5 := of_not_ne (fun hu => cl34 hu p4 a1)
    cl232 p3 p5
  have cl688 : col 20 ≠ 2 → col 18 ≠ 1 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl662 hu
    let p1 := fun hu => cl685 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => cl681 hu a2 a3)
    let p3 := fun hu => cl252 p2 hu
    let p4 := of_not_ne (fun hu => cl98 p1 hu p3)
    let p5 := fun hu => cl374 p4 hu
    let p6 := of_not_ne (fun hu => cl118 a2 p5 hu)
    let p7 := fun hu => cl396 p6 hu
    let p8 := fun hu => cl686 hu p7 a0 a2 a3
    let p9 := of_not_ne (fun hu => cl106 p0 p8 hu)
    let p10 := fun hu => cl276 hu p9
    let p11 := fun hu => cl246 p2 hu
    let p12 := fun hu => cl687 hu p10 p7 p11 a3
    let p13 := fun hu => cl384 p9 hu
    let p14 := of_not_ne (fun hu => cl126 p12 hu p13)
    let p15 := fun hu => cl308 hu p14
    let p16 := of_not_ne (fun hu => cl50 hu p15 p11)
    let p17 := fun hu => cl304 p16 hu
    let p18 := of_not_ne (fun hu => cl82 p17 hu a0)
    let p19 := fun hu => cl203 hu p18
    let p20 := fun hu => cl249 p2 hu
    let p21 := fun hu => cl302 hu p4
    let p22 := fun hu => cl585 hu p19 p17 p20 p21
    let p23 := of_not_ne (fun hu => cl74 hu a1 p22)
    let p24 := fun hu => cl367 hu a3
    let p25 := fun hu => cl610 hu p24
    let p26 := fun hu => cl172 a3 hu
    let p27 := fun hu => cl377 p4 hu
    let p28 := of_not_ne (fun hu => cl583 p23 p25 hu p26 p27)
    let p29 := fun hu => cl656 p27 hu p25 p2 p17
    let p30 := fun hu => cl337 p23 hu
    let p31 := of_not_ne (fun hu => cl507 p16 p29 a1 p0 p13 p30 hu)
    cl5 p28 p31
  have cl689 : col 31 ≠ 0 → col 36 = 1 → col 26 = 1 → col 12 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl383 a2 hu
    let p1 := of_not_ne (fun hu => cl126 a0 p0 hu)
    let p2 := fun hu => cl275 hu a2
    let p3 := fun hu => cl287 hu a1
    let p4 := fun hu => cl480 hu a0 p3 a3
    let p5 := of_not_ne (fun hu => cl511 a1 hu p2 p4 a4)
    cl402 p1 p5
  have cl690 : col 36 ≠ 2 → col 26 = 1 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl415 hu a3
    let p1 := of_not_ne (fun hu => cl146 p0 hu a0)
    let p2 := of_not_ne (fun hu => cl681 hu a2 a3)
    let p3 := fun hu => cl246 p2 hu
    let p4 := of_not_ne (fun hu => cl689 hu p1 a1 p3 a2)
    let p5 := of_not_ne (fun hu => cl687 p4 hu a0 p3 a3)
    let p6 := fun hu => cl287 hu p1
    let p7 := of_not_ne (fun hu => cl479 p4 p6 p2 hu)
    cl279 p5 p7
  have cl692 : col 18 ≠ 2 → col 35 ≠ 1 → col 33 ≠ 1 → col 39 ≠ 0 → col 8 ≠ 1 → col 20 ≠ 0 → col 18 ≠ 1 → col 6 = 2 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl74 hu a6 a0)
    let p1 := fun hu => cl343 p0 hu
    let p2 := of_not_ne (fun hu => cl142 p1 a1 hu)
    let p3 := fun hu => cl186 hu p2
    let p4 := fun hu => cl246 a7 hu
    let p5 := fun hu => cl659 p4 hu
    let p6 := fun hu => cl252 a7 hu
    let p7 := fun hu => cl28 hu a7
    let p8 := fun hu => cl337 p0 hu
    let p9 := fun hu => cl646 hu
    cl608 p3 p5 p6 a5 p7 a8 a4 a3 p8 a0 p9 a2
  have cl693 : col 2 = 1 → col 11 ≠ 0 → col 33 ≠ 1 → col 39 ≠ 0 → col 8 ≠ 1 → col 20 ≠ 0 → col 18 ≠ 1 → col 6 = 2 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl206 a0 hu
    let p1 := fun hu => cl209 a0 hu
    let p2 := of_not_ne (fun hu => cl692 hu p1 a2 a3 a4 a5 a6 a7 a8)
    let p3 := fun hu => cl342 p2 hu
    let p4 := of_not_ne (fun hu => cl114 hu p0 p3)
    let p5 := fun hu => cl370 hu p4
    let p6 := fun hu => cl297 hu p2
    let p7 := of_not_ne (fun hu => cl46 a1 hu p6)
    let p8 := fun hu => cl299 p7 hu
    let p9 := fun hu => cl249 a7 hu
    cl94 p5 p8 p9
  have cl694 : col 18 ≠ 1 → col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl187 hu a2
    let p1 := fun hu => cl662 hu
    let p2 := of_not_ne (fun hu => cl688 hu a0 a1 a2)
    let p3 := fun hu => cl357 p2 hu
    let p4 := of_not_ne (fun hu => cl106 p1 hu p3)
    let p5 := of_not_ne (fun hu => cl690 hu p4 a1 a2)
    let p6 := fun hu => cl396 hu p5
    let p7 := of_not_ne (fun hu => cl118 a1 hu p6)
    let p8 := fun hu => cl374 hu p7
    let p9 := of_not_ne (fun hu => cl681 hu a1 a2)
    let p10 := fun hu => cl252 p9 hu
    let p11 := of_not_ne (fun hu => cl98 hu p8 p10)
    let p12 := fun hu => cl301 hu p11
    let p13 := fun hu => cl392 p7 hu
    let p14 := fun hu => cl255 p9 hu
    let p15 := fun hu => cl149 hu p5
    let p16 := fun hu => cl562 hu p14 p15 a1
    let p17 := fun hu => cl275 hu p4
    let p18 := fun hu => cl84 hu p2
    let p19 := fun hu => cl693 hu p12 p13 p16 p17 p18 a0 p9 p0
    let p20 := fun hu => cl204 hu p2
    let p21 := of_not_ne (fun hu => cl10 hu p19 p20)
    let p22 := fun hu => cl199 p21 hu
    let p23 := fun hu => cl657 hu a2 p9 p18
    let p24 := of_not_ne (fun hu => cl70 p22 p23 hu)
    let p25 := fun hu => cl180 hu p24
    let p26 := of_not_ne (fun hu => cl2 p0 hu p25)
    let p27 := fun hu => cl185 p26 hu
    let p28 := of_not_ne (fun hu => cl692 hu p27 p13 p16 p17 p18 a0 p9 p0)
    let p29 := fun hu => cl208 p21 hu
    let p30 := of_not_ne (fun hu => cl142 p29 p27 hu)
    cl345 p28 p30
  have cl695 : col 33 ≠ 1 → col 18 = 1 → col 27 ≠ 2 → col 6 ≠ 1 → col 29 ≠ 0 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl134 a5 a0 hu)
    let p1 := fun hu => cl351 hu p0
    cl576 a1 a4 a3 a2 p1 a0
  have cl696 : col 29 ≠ 0 → col 42 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl662 hu
    let p1 := of_not_ne (fun hu => cl694 hu a0 a1)
    let p2 := of_not_ne (fun hu => cl681 hu a0 a1)
    let p3 := fun hu => cl255 p2 hu
    let p4 := fun hu => cl29 hu p2
    let p5 := fun hu => cl367 hu a1
    let p6 := fun hu => cl610 hu p5
    let p7 := of_not_ne (fun hu => cl695 hu p1 p3 p4 a0 p6)
    let p8 := fun hu => cl392 hu p7
    let p9 := of_not_ne (fun hu => cl118 a0 p8 hu)
    let p10 := fun hu => cl396 p9 hu
    let p11 := fun hu => cl690 p10 hu a0 a1
    let p12 := of_not_ne (fun hu => cl106 p0 p11 hu)
    let p13 := fun hu => cl276 hu p12
    let p14 := fun hu => cl246 p2 hu
    let p15 := fun hu => cl687 hu p13 p10 p14 a1
    let p16 := fun hu => cl384 p12 hu
    let p17 := of_not_ne (fun hu => cl126 p15 hu p16)
    let p18 := fun hu => cl308 hu p17
    let p19 := of_not_ne (fun hu => cl50 hu p18 p14)
    let p20 := fun hu => cl304 p19 hu
    let p21 := fun hu => cl357 hu p12
    let p22 := of_not_ne (fun hu => cl82 p20 hu p21)
    let p23 := fun hu => cl353 p22 hu
    let p24 := fun hu => cl249 p2 hu
    let p25 := of_not_ne (fun hu => cl94 hu p23 p24)
    let p26 := fun hu => cl370 p25 hu
    let p27 := fun hu => cl341 p1 hu
    let p28 := fun hu => cl172 a1 hu
    let p29 := fun hu => cl584 p1 p6 hu p20 p28 p24
    let p30 := fun hu => cl336 hu p12
    let p31 := of_not_ne (fun hu => cl70 hu p29 p30)
    let p32 := fun hu => cl199 hu p31
    let p33 := fun hu => cl203 hu p22
    let p34 := of_not_ne (fun hu => cl10 p32 p33 hu)
    let p35 := fun hu => cl207 p34 hu
    cl114 p26 p27 p35
  have cl697 : col 20 ≠ 0 → col 26 = 2 → col 18 = 1 → col 23 ≠ 2 → col 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl646 hu
    let p1 := fun hu => cl584 a2 a4 hu a0 p0 a3
    let p2 := fun hu => cl336 hu a1
    let p3 := of_not_ne (fun hu => cl70 hu p1 p2)
    let p4 := fun hu => cl199 hu p3
    let p5 := fun hu => cl357 hu a1
    let p6 := of_not_ne (fun hu => cl82 a0 hu p5)
    let p7 := fun hu => cl203 hu p6
    let p8 := of_not_ne (fun hu => cl10 p4 p7 hu)
    let p9 := fun hu => cl353 p6 hu
    let p10 := of_not_ne (fun hu => cl94 hu p9 a3)
    let p11 := fun hu => cl370 p10 hu
    let p12 := fun hu => cl341 a2 hu
    let p13 := of_not_ne (fun hu => cl114 p11 p12 hu)
    cl207 p8 p13
  have cl698 : col 26 = 2 → col 18 = 1 → col 6 = 2 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl249 a2 hu
    let p1 := fun hu => cl367 hu a3
    let p2 := fun hu => cl610 hu p1
    let p3 := of_not_ne (fun hu => cl697 hu a0 a1 p0 p2)
    let p4 := fun hu => cl304 hu p3
    let p5 := fun hu => cl246 a2 hu
    let p6 := of_not_ne (fun hu => cl50 p4 hu p5)
    let p7 := fun hu => cl308 p6 hu
    let p8 := fun hu => cl384 a0 hu
    let p9 := of_not_ne (fun hu => cl126 hu p7 p8)
    let p10 := fun hu => cl276 hu a0
    let p11 := of_not_ne (fun hu => cl687 p9 p10 hu p5 a3)
    let p12 := fun hu => cl400 p9 hu
    let p13 := of_not_ne (fun hu => cl696 hu a3)
    let p14 := fun hu => cl385 hu p13
    let p15 := fun hu => cl255 a2 hu
    let p16 := of_not_ne (fun hu => cl110 p14 hu p15)
    let p17 := fun hu => cl389 p16 hu
    let p18 := of_not_ne (fun hu => cl158 p12 p17 hu)
    cl414 p11 p18
  have cl699 : col 36 = 2 → col 8 ≠ 1 → col 6 = 2 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl696 hu a3)
    let p1 := fun hu => cl385 hu p0
    let p2 := fun hu => cl255 a2 hu
    let p3 := of_not_ne (fun hu => cl110 p1 hu p2)
    let p4 := fun hu => cl389 p3 hu
    let p5 := fun hu => cl414 a0 hu
    let p6 := of_not_ne (fun hu => cl158 hu p4 p5)
    let p7 := of_not_ne (fun hu => cl481 p6 a1 hu p2)
    let p8 := fun hu => cl400 hu p6
    let p9 := fun hu => cl379 hu a3
    let p10 := fun hu => cl246 a2 hu
    let p11 := fun hu => cl659 p10 hu
    let p12 := fun hu => cl242 hu p3
    let p13 := of_not_ne (fun hu => cl621 a0 a1 p11 hu p12 p1)
    let p14 := fun hu => cl333 p13 hu
    let p15 := of_not_ne (fun hu => cl102 p9 hu p14)
    let p16 := fun hu => cl281 hu p15
    cl480 p7 p8 p16 p10
  have cl700 : col 31 ≠ 0 → col 9 ≠ 1 → col 31 ≠ 1 → col 8 ≠ 1 → col 39 ≠ 1 → col 27 ≠ 2 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl480 hu a0 a1 a6
    let p1 := fun hu => cl481 hu a3 p0 a5
    let p2 := of_not_ne (fun hu => cl126 a0 a2 hu)
    let p3 := fun hu => cl402 p2 hu
    cl158 p1 a4 p3
  have cl701 : col 26 = 1 → col 6 = 2 → col 42 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl415 hu a2
    let p1 := fun hu => cl275 hu a0
    let p2 := fun hu => cl699 hu p1 a1 a2
    let p3 := of_not_ne (fun hu => cl146 p0 hu p2)
    let p4 := fun hu => cl287 hu p3
    let p5 := fun hu => cl383 a0 hu
    let p6 := fun hu => cl413 p3 hu
    let p7 := fun hu => cl255 a1 hu
    let p8 := fun hu => cl246 a1 hu
    let p9 := of_not_ne (fun hu => cl700 hu p4 p5 p1 p6 p7 p8)
    let p10 := of_not_ne (fun hu => cl687 p9 hu p2 p8 a2)
    let p11 := of_not_ne (fun hu => cl479 p9 p4 a1 hu)
    cl279 p10 p11
  have cl702 : col 31 = 0 → col 6 = 2 → col 42 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl382 hu a0
    let p1 := fun hu => cl701 hu a1 a2
    let p2 := of_not_ne (fun hu => cl106 p0 p1 hu)
    let p3 := fun hu => cl276 hu p2
    let p4 := fun hu => cl246 a1 hu
    let p5 := of_not_ne (fun hu => cl687 a0 p3 hu p4 a2)
    let p6 := of_not_ne (fun hu => cl699 p5 hu a1 a2)
    let p7 := fun hu => cl127 a0 hu
    let p8 := fun hu => cl414 p5 hu
    cl669 p6 p7 p8
  have cl703 : col 6 = 2 → col 42 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl246 a0 hu
    let p1 := fun hu => cl659 p0 hu
    let p2 := fun hu => cl701 hu a0 a1
    let p3 := of_not_ne (fun hu => cl106 p1 p2 hu)
    let p4 := fun hu => cl698 p3 hu a0 a1
    let p5 := fun hu => cl702 hu a0 a1
    let p6 := fun hu => cl384 p3 hu
    let p7 := of_not_ne (fun hu => cl126 p5 hu p6)
    let p8 := fun hu => cl308 hu p7
    let p9 := of_not_ne (fun hu => cl50 hu p8 p0)
    let p10 := fun hu => cl304 p9 hu
    let p11 := fun hu => cl357 hu p3
    let p12 := of_not_ne (fun hu => cl82 p10 hu p11)
    let p13 := fun hu => cl203 hu p12
    let p14 := fun hu => cl249 a0 hu
    let p15 := of_not_ne (fun hu => cl696 hu a1)
    let p16 := fun hu => cl373 hu p15
    let p17 := fun hu => cl252 a0 hu
    let p18 := of_not_ne (fun hu => cl98 p16 hu p17)
    let p19 := fun hu => cl302 hu p18
    let p20 := fun hu => cl585 hu p13 p10 p14 p19
    let p21 := of_not_ne (fun hu => cl74 hu p4 p20)
    let p22 := fun hu => cl367 hu a1
    let p23 := fun hu => cl610 hu p22
    let p24 := fun hu => cl172 a1 hu
    let p25 := fun hu => cl377 p18 hu
    let p26 := of_not_ne (fun hu => cl583 p21 p23 hu p24 p25)
    let p27 := fun hu => cl656 p25 hu p23 a0 p10
    let p28 := fun hu => cl337 p21 hu
    let p29 := of_not_ne (fun hu => cl507 p9 p27 p4 p1 p6 p28 hu)
    cl5 p26 p29
  have cl704 : col 26 = 2 → col 12 ≠ 2 → col 31 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl384 a0 hu
    let p1 := of_not_ne (fun hu => cl126 a2 hu p0)
    let p2 := fun hu => cl308 hu p1
    let p3 := of_not_ne (fun hu => cl50 hu p2 a1)
    let p4 := fun hu => cl244 hu p3
    let p5 := fun hu => cl703 hu a3
    let p6 := of_not_ne (fun hu => cl26 p4 hu p5)
    let p7 := of_not_ne (fun hu => cl696 hu a3)
    let p8 := fun hu => cl373 hu p7
    let p9 := fun hu => cl119 p7 hu
    let p10 := of_not_ne (fun hu => cl474 p6 p8 hu p9)
    let p11 := fun hu => cl390 p10 hu
    let p12 := fun hu => cl284 hu p1
    let p13 := fun hu => cl480 hu a2 p12 a1
    let p14 := fun hu => cl254 p6 hu
    let p15 := fun hu => cl648 hu p11 p13 p14
    let p16 := fun hu => cl276 hu a0
    let p17 := of_not_ne (fun hu => cl34 hu p15 p16)
    let p18 := fun hu => cl401 p1 hu
    let p19 := of_not_ne (fun hu => cl158 hu p18 p11)
    cl277 p17 p19
  have cl705 : col 2 = 0 → col 12 = 0 → col 26 ≠ 2 → col 31 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl367 hu a4
    let p1 := fun hu => cl610 hu p0
    let p2 := fun hu => cl187 hu a4
    let p3 := fun hu => cl199 a0 hu
    let p4 := fun hu => cl52 a1 hu
    let p5 := fun hu => cl659 p4 hu
    let p6 := of_not_ne (fun hu => cl106 p5 hu a2)
    let p7 := fun hu => cl335 hu p6
    let p8 := of_not_ne (fun hu => cl70 p3 p7 hu)
    let p9 := fun hu => cl180 hu p8
    let p10 := of_not_ne (fun hu => cl2 p2 hu p9)
    let p11 := fun hu => cl182 p10 hu
    let p12 := fun hu => cl208 a0 hu
    let p13 := fun hu => cl185 p10 hu
    let p14 := of_not_ne (fun hu => cl142 p12 p13 hu)
    let p15 := fun hu => cl345 hu p14
    let p16 := fun hu => cl244 hu a1
    let p17 := fun hu => cl703 hu a4
    let p18 := of_not_ne (fun hu => cl26 p16 hu p17)
    let p19 := fun hu => cl51 a1 hu
    let p20 := of_not_ne (fun hu => cl492 p6 hu a3 p19)
    let p21 := fun hu => cl354 p20 hu
    let p22 := fun hu => cl616 hu p11 p15 p18 p21
    let p23 := of_not_ne (fun hu => cl134 p1 hu p22)
    let p24 := of_not_ne (fun hu => cl696 hu a4)
    let p25 := fun hu => cl373 hu p24
    let p26 := of_not_ne (fun hu => cl490 p21 p15 a2 a3 p25 p19 p17 hu)
    cl407 p23 p26
  have cl706 : col 12 = 0 → col 26 ≠ 2 → col 31 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl187 hu a3
    let p1 := fun hu => cl244 hu a0
    let p2 := fun hu => cl703 hu a3
    let p3 := of_not_ne (fun hu => cl26 p1 hu p2)
    let p4 := fun hu => cl52 a0 hu
    let p5 := fun hu => cl659 p4 hu
    let p6 := of_not_ne (fun hu => cl106 p5 hu a1)
    let p7 := fun hu => cl51 a0 hu
    let p8 := of_not_ne (fun hu => cl492 p6 hu a2 p7)
    let p9 := fun hu => cl354 p8 hu
    let p10 := of_not_ne (fun hu => cl696 hu a3)
    let p11 := fun hu => cl373 hu p10
    let p12 := of_not_ne (fun hu => cl488 p3 hu p9 p11)
    let p13 := fun hu => cl296 p12 hu
    let p14 := fun hu => cl248 p3 hu
    let p15 := of_not_ne (fun hu => cl94 hu p14 p9)
    let p16 := fun hu => cl370 p15 hu
    let p17 := fun hu => cl705 hu a0 a1 a2 a3
    let p18 := fun hu => cl204 hu p8
    let p19 := of_not_ne (fun hu => cl10 p17 hu p18)
    let p20 := fun hu => cl206 p19 hu
    let p21 := of_not_ne (fun hu => cl114 p16 p20 hu)
    let p22 := fun hu => cl342 hu p21
    let p23 := of_not_ne (fun hu => cl74 hu p13 p22)
    let p24 := fun hu => cl343 p23 hu
    let p25 := fun hu => cl209 p19 hu
    let p26 := of_not_ne (fun hu => cl142 p24 p25 hu)
    let p27 := fun hu => cl186 hu p26
    let p28 := of_not_ne (fun hu => cl2 p0 hu p27)
    let p29 := fun hu => cl367 hu a3
    let p30 := fun hu => cl610 hu p29
    let p31 := of_not_ne (fun hu => cl490 p9 p22 a1 a2 p11 p7 p2 hu)
    let p32 := fun hu => cl407 hu p31
    let p33 := of_not_ne (fun hu => cl134 p30 p32 hu)
    let p34 := of_not_ne (fun hu => cl616 p33 hu p22 p3 p9)
    cl182 p28 p34
  have cl707 : col 9 ≠ 1 → col 5 ≠ 1 → col 31 ≠ 1 → col 8 ≠ 1 → col 12 ≠ 2 → col 31 ≠ 0 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl480 hu a5 a0 a4
    let p1 := of_not_ne (fun hu => cl22 p0 a1 hu)
    let p2 := fun hu => cl243 p1 hu
    let p3 := of_not_ne (fun hu => cl110 a6 hu p2)
    let p4 := of_not_ne (fun hu => cl700 a5 a0 a2 a3 hu p2 a4)
    cl389 p3 p4
  have cl708 : col 12 ≠ 2 → col 31 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl704 hu a0 a1 a2
    let p1 := fun hu => cl706 hu p0 a1 a2
    let p2 := of_not_ne (fun hu => cl50 p1 hu a0)
    let p3 := fun hu => cl239 hu p2
    let p4 := fun hu => cl308 p2 hu
    let p5 := fun hu => cl659 a0 hu
    let p6 := of_not_ne (fun hu => cl106 p5 hu p0)
    let p7 := fun hu => cl275 hu p6
    let p8 := of_not_ne (fun hu => cl696 hu a2)
    let p9 := fun hu => cl385 hu p8
    let p10 := of_not_ne (fun hu => cl707 hu p3 p4 p7 a0 a1 p9)
    let p11 := fun hu => cl39 hu p10
    let p12 := fun hu => cl281 p10 hu
    let p13 := of_not_ne (fun hu => cl587 a2 hu p11 p12)
    let p14 := of_not_ne (fun hu => cl621 p13 p7 p5 hu p3 p9)
    let p15 := fun hu => cl379 hu a2
    let p16 := of_not_ne (fun hu => cl102 p15 p12 hu)
    cl333 p14 p16
  have cl709 : col 8 = 0 → col 39 ≠ 1 → col 5 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl232 hu a0
    let p1 := of_not_ne (fun hu => cl22 p0 hu a2)
    let p2 := fun hu => cl242 p1 hu
    let p3 := fun hu => cl277 a0 hu
    let p4 := of_not_ne (fun hu => cl158 p3 a1 hu)
    let p5 := fun hu => cl390 hu p4
    cl110 a3 p2 p5
  have cl710 : col 31 ≠ 0 → col 42 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl708 hu a0 a1)
    let p1 := fun hu => cl309 p0 hu
    let p2 := of_not_ne (fun hu => cl126 a0 hu p1)
    let p3 := fun hu => cl401 p2 hu
    let p4 := fun hu => cl240 hu p0
    let p5 := of_not_ne (fun hu => cl696 hu a1)
    let p6 := fun hu => cl385 hu p5
    let p7 := fun hu => cl709 hu p3 p4 p6
    let p8 := fun hu => cl662 hu
    let p9 := fun hu => cl306 p0 hu
    let p10 := fun hu => cl53 hu p0
    let p11 := fun hu => cl492 hu p9 a0 p10
    let p12 := of_not_ne (fun hu => cl106 p8 p11 hu)
    let p13 := fun hu => cl276 hu p12
    let p14 := of_not_ne (fun hu => cl34 p7 hu p13)
    let p15 := fun hu => cl272 p14 hu
    let p16 := of_not_ne (fun hu => cl593 p0 p7 a0 p15 hu)
    let p17 := fun hu => cl379 hu a1
    let p18 := of_not_ne (fun hu => cl102 p17 p15 hu)
    cl282 p16 p18
  have cl711 : col 8 = 1 → col 5 ≠ 2 → col 42 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl710 hu a2)
    let p1 := fun hu => cl127 p0 hu
    let p2 := fun hu => cl35 hu a0
    let p3 := fun hu => cl272 a0 hu
    let p4 := fun hu => cl546 hu a1 p2 p3
    let p5 := of_not_ne (fun hu => cl587 a2 hu p4 p3)
    let p6 := fun hu => cl414 p5 hu
    cl669 a0 p1 p6
  have cl712 : col 8 = 2 → col 42 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl710 hu a1)
    let p1 := fun hu => cl400 p0 hu
    let p2 := fun hu => cl279 a0 hu
    let p3 := of_not_ne (fun hu => cl158 p1 hu p2)
    let p4 := of_not_ne (fun hu => cl696 hu a1)
    let p5 := fun hu => cl385 hu p4
    let p6 := fun hu => cl119 p4 hu
    let p7 := fun hu => cl283 hu p0
    let p8 := fun hu => cl379 hu a1
    let p9 := fun hu => cl273 a0 hu
    let p10 := of_not_ne (fun hu => cl102 p8 hu p9)
    let p11 := fun hu => cl281 hu p10
    let p12 := of_not_ne (fun hu => cl38 p7 p11 hu)
    let p13 := fun hu => cl288 p12 hu
    cl497 p3 p5 p6 p13
  have cl713 : col 5 ≠ 2 → col 42 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl711 hu a0 a1
    let p1 := fun hu => cl712 hu a1
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl232 hu p2
    let p4 := of_not_ne (fun hu => cl22 p3 hu a0)
    let p5 := of_not_ne (fun hu => cl710 hu a1)
    let p6 := fun hu => cl283 hu p5
    let p7 := of_not_ne (fun hu => cl578 p4 p1 p6 hu)
    let p8 := fun hu => cl307 hu p5
    let p9 := of_not_ne (fun hu => cl696 hu a1)
    let p10 := fun hu => cl385 hu p9
    let p11 := of_not_ne (fun hu => cl709 p2 hu a0 p10)
    let p12 := fun hu => cl413 hu p11
    let p13 := of_not_ne (fun hu => cl668 p7 a0 p8 hu p12)
    let p14 := fun hu => cl119 p9 hu
    let p15 := of_not_ne (fun hu => cl497 p11 p10 p14 hu)
    cl288 p13 p15
  have cl714 : col 42 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl710 hu a0)
    let p1 := fun hu => cl400 p0 hu
    let p2 := of_not_ne (fun hu => cl696 hu a0)
    let p3 := fun hu => cl385 hu p2
    let p4 := of_not_ne (fun hu => cl713 hu a0)
    let p5 := fun hu => cl243 p4 hu
    let p6 := of_not_ne (fun hu => cl110 p3 hu p5)
    let p7 := fun hu => cl389 p6 hu
    let p8 := fun hu => cl712 hu a0
    let p9 := fun hu => cl240 p4 hu
    let p10 := of_not_ne (fun hu => cl687 p0 p8 hu p9 a0)
    let p11 := fun hu => cl414 p10 hu
    cl158 p1 p7 p11
  have cl715 : col 42 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl714 hu
    let p1 := fun hu => cl646 hu
    cl170 p0 a0 p1
  have cl716 : col 0 = 1 → False := fun a0 =>
    let p0 := fun hu => cl188 a0 hu
    cl715 p0
  have cl717 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl368 a0 hu
    cl715 p0
  have cl718 : col 25 = 1 → False := fun a0 =>
    let p0 := fun hu => cl380 a0 hu
    cl715 p0
  have cl719 : col 36 = 1 → False := fun a0 =>
    let p0 := fun hu => cl416 a0 hu
    cl715 p0
  have cl720 : col 33 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl575 a0 hu)
    cl717 p0
  have cl721 : col 27 ≠ 0 → col 36 = 2 → col 8 = 0 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl274 a2 hu
    let p1 := fun hu => cl271 a2 hu
    let p2 := fun hu => cl718 hu
    let p3 := of_not_ne (fun hu => cl102 p1 p2 hu)
    let p4 := fun hu => cl333 hu p3
    let p5 := of_not_ne (fun hu => cl621 a1 a3 p0 p4 hu a0)
    let p6 := fun hu => cl239 p5 hu
    let p7 := fun hu => cl602 hu a1
    let p8 := of_not_ne (fun hu => cl70 hu p7 p4)
    let p9 := fun hu => cl199 hu p8
    let p10 := fun hu => cl36 a2 hu
    let p11 := of_not_ne (fun hu => cl578 p5 p10 hu p2)
    let p12 := fun hu => cl283 p11 hu
    let p13 := fun hu => cl277 a2 hu
    let p14 := fun hu => cl414 a1 hu
    let p15 := of_not_ne (fun hu => cl158 p13 hu p14)
    let p16 := fun hu => cl389 hu p15
    let p17 := of_not_ne (fun hu => cl110 a0 p16 hu)
    let p18 := of_not_ne (fun hu => cl619 p6 p9 hu p12 p17 a1)
    let p19 := fun hu => cl288 hu a1
    let p20 := fun hu => cl149 hu a1
    let p21 := fun hu => cl541 hu p13 p19 p20
    let p22 := of_not_ne (fun hu => cl126 p12 p21 hu)
    cl384 p18 p22
  have cl722 : col 6 = 1 → col 18 ≠ 0 → col 28 ≠ 1 → col 23 ≠ 2 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl248 a0 hu
    let p1 := of_not_ne (fun hu => cl94 hu p0 a3)
    let p2 := fun hu => cl370 p1 hu
    let p3 := of_not_ne (fun hu => cl114 p2 a2 hu)
    let p4 := fun hu => cl342 hu p3
    let p5 := of_not_ne (fun hu => cl74 a1 hu p4)
    let p6 := fun hu => cl338 p5 hu
    let p7 := of_not_ne (fun hu => cl78 hu p6 a4)
    let p8 := fun hu => cl720 hu
    let p9 := fun hu => cl616 hu p6 p4 a0 a3
    let p10 := of_not_ne (fun hu => cl134 hu p8 p9)
    cl349 p7 p10
  have cl724 : col 20 = 2 → col 24 ≠ 1 → col 29 ≠ 0 → col 6 ≠ 0 → col 27 ≠ 2 → col 2 ≠ 0 → col 0 ≠ 0 → col 39 ≠ 0 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl204 hu a0
    let p1 := of_not_ne (fun hu => cl10 a5 hu p0)
    let p2 := fun hu => cl720 hu
    let p3 := fun hu => cl84 hu a0
    let p4 := fun hu => cl209 p1 hu
    let p5 := fun hu => cl716 hu
    let p6 := of_not_ne (fun hu => cl2 a6 p5 hu)
    let p7 := fun hu => cl186 p6 hu
    let p8 := of_not_ne (fun hu => cl142 hu p4 p7)
    let p9 := fun hu => cl343 hu p8
    let p10 := fun hu => cl206 p1 hu
    let p11 := fun hu => cl354 a0 hu
    let p12 := fun hu => cl183 p6 hu
    let p13 := fun hu => cl722 hu p9 p10 p11 p12
    let p14 := fun hu => cl576 hu a2 p13 a4 p12 p2
    let p15 := of_not_ne (fun hu => cl26 a3 p13 hu)
    let p16 := of_not_ne (fun hu => cl693 p1 hu p2 a7 a8 p3 p14 p15 a6)
    let p17 := fun hu => cl252 p15 hu
    let p18 := of_not_ne (fun hu => cl98 hu a1 p17)
    cl301 p16 p18
  have cl725 : col 12 = 1 → col 11 ≠ 0 → col 6 = 2 → col 20 ≠ 2 → col 29 ≠ 0 → col 27 ≠ 2 → col 35 ≠ 2 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl51 hu a0
    let p1 := of_not_ne (fun hu => cl462 a2 hu p0 a3)
    let p2 := fun hu => cl29 hu a2
    let p3 := fun hu => cl720 hu
    let p4 := fun hu => cl576 hu a4 p2 a5 a7 p3
    let p5 := fun hu => cl299 hu p1
    let p6 := of_not_ne (fun hu => cl46 a1 p5 hu)
    let p7 := fun hu => cl297 p6 hu
    let p8 := of_not_ne (fun hu => cl74 hu p4 p7)
    let p9 := fun hu => cl343 p8 hu
    let p10 := of_not_ne (fun hu => cl465 p1 p9 hu a3 p7)
    let p11 := of_not_ne (fun hu => cl142 p9 hu a6)
    cl209 p10 p11
  have cl726 : col 36 = 2 → col 8 = 0 → col 8 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl721 hu a0 a1 a2)
    let p1 := fun hu => cl385 p0 hu
    let p2 := fun hu => cl396 hu a0
    let p3 := of_not_ne (fun hu => cl118 p1 hu p2)
    let p4 := fun hu => cl374 hu p3
    let p5 := fun hu => cl253 hu p0
    let p6 := fun hu => cl112 p0 hu
    let p7 := fun hu => cl602 hu a0
    let p8 := fun hu => cl271 a1 hu
    let p9 := fun hu => cl718 hu
    let p10 := of_not_ne (fun hu => cl102 p8 p9 hu)
    let p11 := fun hu => cl333 hu p10
    let p12 := of_not_ne (fun hu => cl70 hu p7 p11)
    let p13 := fun hu => cl199 hu p12
    let p14 := fun hu => cl178 hu p12
    let p15 := fun hu => cl277 a1 hu
    let p16 := fun hu => cl724 hu p4 p1 p5 p6 p13 p14 p15 a2
    let p17 := fun hu => cl288 hu a0
    let p18 := fun hu => cl149 hu a0
    let p19 := fun hu => cl541 hu p15 p17 p18
    let p20 := fun hu => cl111 p0 hu
    let p21 := of_not_ne (fun hu => cl611 p6 p16 p13 p19 p20 hu a0)
    let p22 := fun hu => cl252 p21 hu
    let p23 := of_not_ne (fun hu => cl98 hu p4 p22)
    let p24 := fun hu => cl301 hu p23
    let p25 := fun hu => cl716 hu
    let p26 := of_not_ne (fun hu => cl2 p14 p25 hu)
    let p27 := fun hu => cl186 p26 hu
    let p28 := fun hu => cl183 p26 hu
    let p29 := fun hu => cl725 hu p24 p21 p16 p1 p6 p27 p28
    let p30 := fun hu => cl246 p21 hu
    let p31 := of_not_ne (fun hu => cl50 hu p29 p30)
    let p32 := fun hu => cl307 p31 hu
    let p33 := of_not_ne (fun hu => cl494 p16 p13 p7 hu p32 p29)
    let p34 := fun hu => cl304 p31 hu
    cl603 p33 p32 p34 a0
  have cl727 : col 12 ≠ 1 → col 20 ≠ 2 → col 12 ≠ 2 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl659 a2 hu
    let p1 := of_not_ne (fun hu => cl50 hu a0 a2)
    let p2 := fun hu => cl307 p1 hu
    let p3 := fun hu => cl492 hu a1 p2 a0
    let p4 := of_not_ne (fun hu => cl106 p0 p3 hu)
    let p5 := of_not_ne (fun hu => cl126 p2 a3 hu)
    cl384 p4 p5
  have cl728 : col 11 = 0 → col 18 ≠ 1 → col 24 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl301 a0 hu
    let p1 := of_not_ne (fun hu => cl98 p0 hu a2)
    let p2 := fun hu => cl377 p1 hu
    let p3 := fun hu => cl295 a0 hu
    let p4 := of_not_ne (fun hu => cl74 p3 a1 hu)
    let p5 := fun hu => cl348 p4 hu
    let p6 := of_not_ne (fun hu => cl150 hu p2 p5)
    let p7 := fun hu => cl406 hu p6
    let p8 := fun hu => cl720 hu
    let p9 := fun hu => cl374 p1 hu
    let p10 := of_not_ne (fun hu => cl118 a3 p9 hu)
    let p11 := fun hu => cl393 p10 hu
    cl134 p7 p8 p11
  have cl729 : col 19 ≠ 2 → col 6 = 2 → col 12 = 1 → col 20 ≠ 2 → col 27 ≠ 2 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl51 hu a2
    let p1 := of_not_ne (fun hu => cl462 a1 hu p0 a3)
    let p2 := fun hu => cl95 hu p1
    let p3 := fun hu => cl719 hu
    let p4 := of_not_ne (fun hu => cl146 hu p3 a5)
    let p5 := fun hu => cl394 hu p4
    let p6 := fun hu => cl29 hu a1
    let p7 := fun hu => cl720 hu
    let p8 := fun hu => cl576 hu p5 p6 a4 a0 p7
    let p9 := fun hu => cl252 a1 hu
    let p10 := fun hu => cl728 hu p8 p9 p5
    let p11 := fun hu => cl299 hu p1
    let p12 := of_not_ne (fun hu => cl46 p10 p11 hu)
    let p13 := of_not_ne (fun hu => cl715 hu)
    let p14 := fun hu => cl28 hu a1
    let p15 := fun hu => cl53 a2 hu
    let p16 := fun hu => cl659 p15 hu
    let p17 := of_not_ne (fun hu => cl564 p2 p12 hu p13 p14 p5 p16)
    let p18 := of_not_ne (fun hu => cl725 a2 p10 a1 a3 p5 a4 hu a0)
    cl186 p17 p18
  have cl730 : col 6 = 2 → col 12 = 1 → col 20 ≠ 2 → col 27 ≠ 2 → col 36 ≠ 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl51 hu a1
    let p1 := of_not_ne (fun hu => cl462 a0 hu p0 a2)
    let p2 := fun hu => cl716 hu
    let p3 := of_not_ne (fun hu => cl729 hu a0 a1 a2 a3 a4)
    let p4 := fun hu => cl183 hu p3
    let p5 := of_not_ne (fun hu => cl2 hu p2 p4)
    let p6 := fun hu => cl184 p5 hu
    let p7 := fun hu => cl339 hu p3
    let p8 := of_not_ne (fun hu => cl465 p1 p6 hu a2 p7)
    let p9 := fun hu => cl178 p5 hu
    let p10 := of_not_ne (fun hu => cl70 p9 hu a5)
    cl200 p8 p10
  have cl731 : col 0 ≠ 2 → col 18 ≠ 2 → col 11 ≠ 1 → col 31 ≠ 2 → col 6 = 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl716 hu
    let p1 := of_not_ne (fun hu => cl2 hu p0 a0)
    let p2 := fun hu => cl469 hu a2 a1 a4 a3 a0
    let p3 := of_not_ne (fun hu => cl70 hu p2 a5)
    cl178 p1 p3
  have cl732 : col 20 ≠ 2 → col 27 ≠ 2 → col 12 ≠ 2 → col 36 ≠ 2 → col 31 ≠ 1 → col 17 ≠ 2 → col 39 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl727 hu a0 a2 a4)
    let p1 := fun hu => cl245 hu p0
    let p2 := fun hu => cl730 hu p0 a0 a1 a3 a5
    let p3 := of_not_ne (fun hu => cl26 hu p1 p2)
    let p4 := fun hu => cl247 p3 hu
    let p5 := fun hu => cl719 hu
    let p6 := of_not_ne (fun hu => cl146 hu p5 a3)
    let p7 := fun hu => cl394 hu p6
    let p8 := fun hu => cl720 hu
    let p9 := fun hu => cl253 p3 hu
    let p10 := of_not_ne (fun hu => cl110 p9 hu a1)
    let p11 := fun hu => cl386 p10 hu
    let p12 := of_not_ne (fun hu => cl118 p7 p11 hu)
    let p13 := fun hu => cl393 p12 hu
    let p14 := of_not_ne (fun hu => cl134 hu p8 p13)
    let p15 := fun hu => cl406 p14 hu
    let p16 := fun hu => cl250 p3 hu
    let p17 := fun hu => cl375 hu p12
    let p18 := of_not_ne (fun hu => cl98 p16 hu p17)
    let p19 := fun hu => cl377 p18 hu
    let p20 := of_not_ne (fun hu => cl150 p15 p19 hu)
    let p21 := fun hu => cl348 hu p20
    let p22 := fun hu => cl302 hu p18
    let p23 := fun hu => cl389 p10 hu
    let p24 := of_not_ne (fun hu => cl158 a6 p23 hu)
    let p25 := fun hu => cl402 hu p24
    let p26 := of_not_ne (fun hu => cl731 hu p21 p22 p25 p3 a5)
    let p27 := fun hu => cl183 p26 hu
    let p28 := fun hu => cl576 hu p7 p1 a1 p27 p8
    let p29 := fun hu => cl728 hu p28 p17 p7
    let p30 := of_not_ne (fun hu => cl46 p29 p22 hu)
    let p31 := fun hu => cl300 p30 hu
    let p32 := of_not_ne (fun hu => cl94 p4 hu p31)
    let p33 := of_not_ne (fun hu => cl74 hu p28 p21)
    let p34 := fun hu => cl343 p33 hu
    let p35 := fun hu => cl186 p26 hu
    let p36 := of_not_ne (fun hu => cl142 p34 hu p35)
    let p37 := fun hu => cl209 hu p36
    cl465 p32 p34 p37 a0 p21
  have cl733 : col 8 = 0 → col 8 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl232 hu a0
    let p1 := fun hu => cl36 a0 hu
    let p2 := fun hu => cl719 hu
    let p3 := fun hu => cl726 hu a0 a1
    let p4 := of_not_ne (fun hu => cl146 hu p2 p3)
    let p5 := fun hu => cl286 hu p4
    let p6 := fun hu => cl718 hu
    let p7 := fun hu => cl578 hu p1 p5 p6
    let p8 := of_not_ne (fun hu => cl22 p0 p7 hu)
    let p9 := fun hu => cl243 p8 hu
    let p10 := fun hu => cl240 p8 hu
    let p11 := fun hu => cl277 a0 hu
    let p12 := fun hu => cl271 a0 hu
    let p13 := of_not_ne (fun hu => cl102 p12 p6 hu)
    let p14 := fun hu => cl282 hu p13
    let p15 := fun hu => cl541 hu p11 p14 p2
    let p16 := fun hu => cl333 hu p13
    let p17 := of_not_ne (fun hu => cl732 hu p9 p10 p3 p15 p16 p11)
    let p18 := fun hu => cl274 a0 hu
    let p19 := fun hu => cl357 p17 hu
    let p20 := of_not_ne (fun hu => cl106 p18 hu p19)
    let p21 := fun hu => cl335 hu p20
    let p22 := of_not_ne (fun hu => cl70 hu p21 p16)
    let p23 := fun hu => cl199 hu p22
    let p24 := fun hu => cl204 hu p17
    let p25 := of_not_ne (fun hu => cl10 p23 hu p24)
    let p26 := fun hu => cl206 p25 hu
    let p27 := fun hu => cl209 p25 hu
    let p28 := fun hu => cl178 hu p22
    let p29 := fun hu => cl716 hu
    let p30 := of_not_ne (fun hu => cl2 p28 p29 hu)
    let p31 := fun hu => cl186 p30 hu
    let p32 := of_not_ne (fun hu => cl142 hu p27 p31)
    let p33 := fun hu => cl343 hu p32
    let p34 := fun hu => cl394 hu p4
    let p35 := fun hu => cl354 p17 hu
    let p36 := fun hu => cl183 p30 hu
    let p37 := fun hu => cl722 hu p33 p26 p35 p36
    let p38 := fun hu => cl720 hu
    let p39 := fun hu => cl576 hu p34 p37 p9 p36 p38
    let p40 := of_not_ne (fun hu => cl74 p33 p39 hu)
    let p41 := fun hu => cl342 p40 hu
    let p42 := of_not_ne (fun hu => cl114 hu p26 p41)
    let p43 := fun hu => cl370 hu p42
    let p44 := of_not_ne (fun hu => cl94 p43 hu p35)
    let p45 := fun hu => cl299 hu p44
    let p46 := fun hu => cl297 hu p40
    let p47 := of_not_ne (fun hu => cl46 hu p45 p46)
    let p48 := of_not_ne (fun hu => cl728 p47 p39 hu p34)
    let p49 := fun hu => cl101 hu p48
    let p50 := of_not_ne (fun hu => cl724 p17 p49 p34 hu p9 p23 p28 p11 a1)
    let p51 := fun hu => cl253 p50 hu
    let p52 := fun hu => cl375 p48 hu
    let p53 := of_not_ne (fun hu => cl118 p34 hu p52)
    let p54 := fun hu => cl386 hu p53
    cl110 p51 p54 p9
  have cl734 : col 11 ≠ 2 → col 18 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl733 hu a2
    let p1 := of_not_ne (fun hu => cl34 p0 a2 hu)
    let p2 := fun hu => cl662 hu
    let p3 := fun hu => cl718 hu
    let p4 := of_not_ne (fun hu => cl569 p1 hu p2 p3)
    let p5 := fun hu => cl201 hu p4
    let p6 := fun hu => cl276 p1 hu
    let p7 := of_not_ne (fun hu => cl106 p2 hu p6)
    let p8 := fun hu => cl356 hu p7
    let p9 := fun hu => cl716 hu
    let p10 := fun hu => cl180 hu p4
    let p11 := of_not_ne (fun hu => cl2 hu p9 p10)
    let p12 := fun hu => cl181 p11 hu
    let p13 := of_not_ne (fun hu => cl524 p5 hu p8 a0 a1 p12 p10)
    let p14 := fun hu => cl247 hu p13
    let p15 := fun hu => cl352 hu p13
    let p16 := of_not_ne (fun hu => cl82 p15 p8 hu)
    let p17 := fun hu => cl306 hu p16
    let p18 := fun hu => cl73 hu p4
    let p19 := fun hu => cl234 hu p1
    let p20 := fun hu => cl546 hu p19 p0 p3
    let p21 := fun hu => cl273 p1 hu
    let p22 := fun hu => cl538 hu p17 p18 p20 p21 a2 p2 a0 a1 p10 p12
    let p23 := of_not_ne (fun hu => cl26 p14 p22 hu)
    let p24 := fun hu => cl383 p7 hu
    let p25 := of_not_ne (fun hu => cl715 hu)
    let p26 := of_not_ne (fun hu => cl567 a1 a0 p10 p2 p24 a2 p19 p25 hu)
    let p27 := fun hu => cl373 hu p26
    let p28 := fun hu => cl298 hu p13
    let p29 := of_not_ne (fun hu => cl46 p28 hu a0)
    let p30 := fun hu => cl302 p29 hu
    let p31 := of_not_ne (fun hu => cl98 p27 p30 hu)
    cl252 p23 p31
  have cl735 : col 18 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl734 hu a0 a1)
    let p1 := fun hu => cl297 p0 hu
    let p2 := of_not_ne (fun hu => cl74 hu a0 p1)
    let p3 := fun hu => cl716 hu
    let p4 := fun hu => cl646 hu
    let p5 := fun hu => cl733 hu a1
    let p6 := of_not_ne (fun hu => cl34 p5 a1 hu)
    let p7 := fun hu => cl662 hu
    let p8 := fun hu => cl718 hu
    let p9 := of_not_ne (fun hu => cl569 p6 hu p7 p8)
    let p10 := fun hu => cl180 hu p9
    let p11 := of_not_ne (fun hu => cl715 hu)
    let p12 := fun hu => cl49 hu p0
    let p13 := fun hu => cl595 p2 p12 hu p3 p4
    let p14 := fun hu => cl337 p2 hu
    let p15 := fun hu => cl561 hu a0 p10 p11 p13 p14
    let p16 := of_not_ne (fun hu => cl564 p15 p0 p10 p11 hu p13 p7)
    let p17 := fun hu => cl250 p16 hu
    let p18 := fun hu => cl303 p0 hu
    let p19 := of_not_ne (fun hu => cl98 p17 hu p18)
    let p20 := fun hu => cl377 p19 hu
    let p21 := of_not_ne (fun hu => cl583 p2 hu p3 p4 p20)
    let p22 := fun hu => cl201 hu p9
    let p23 := fun hu => cl276 p6 hu
    let p24 := of_not_ne (fun hu => cl106 p7 hu p23)
    let p25 := fun hu => cl356 hu p24
    let p26 := of_not_ne (fun hu => cl637 p21 hu p14 p10 p22 p25 p17 p15)
    let p27 := fun hu => cl387 hu p26
    let p28 := fun hu => cl719 hu
    let p29 := fun hu => cl562 hu p27 p28 p13
    let p30 := fun hu => cl253 p16 hu
    let p31 := fun hu => cl374 p19 hu
    let p32 := fun hu => cl396 p26 hu
    let p33 := fun hu => cl497 hu p30 p31 p32
    let p34 := fun hu => cl279 p6 hu
    cl158 p29 p33 p34
  have cl736 : col 6 = 0 → col 8 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl735 hu a1)
    let p1 := fun hu => cl716 hu
    let p2 := fun hu => cl733 hu a1
    let p3 := of_not_ne (fun hu => cl34 p2 a1 hu)
    let p4 := fun hu => cl641 a0 hu
    let p5 := fun hu => cl718 hu
    let p6 := of_not_ne (fun hu => cl569 p3 hu p4 p5)
    let p7 := fun hu => cl180 hu p6
    let p8 := of_not_ne (fun hu => cl2 hu p1 p7)
    let p9 := fun hu => cl184 p8 hu
    let p10 := fun hu => cl646 hu
    let p11 := of_not_ne (fun hu => cl582 p0 p9 hu p1 p10)
    let p12 := fun hu => cl181 p8 hu
    let p13 := fun hu => cl201 hu p6
    let p14 := fun hu => cl276 p3 hu
    let p15 := of_not_ne (fun hu => cl106 p4 hu p14)
    let p16 := fun hu => cl356 hu p15
    let p17 := fun hu => cl250 a0 hu
    let p18 := fun hu => cl247 a0 hu
    let p19 := of_not_ne (fun hu => cl637 p11 hu p12 p7 p13 p16 p17 p18)
    let p20 := fun hu => cl387 hu p19
    let p21 := fun hu => cl719 hu
    let p22 := fun hu => cl120 hu p19
    let p23 := fun hu => cl562 hu p20 p21 p22
    let p24 := fun hu => cl253 a0 hu
    let p25 := fun hu => cl121 hu p19
    let p26 := fun hu => cl396 p19 hu
    let p27 := fun hu => cl497 hu p24 p25 p26
    let p28 := fun hu => cl279 p3 hu
    cl158 p23 p27 p28
  have cl737 : col 8 ≠ 0 → col 8 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl34 a0 a1 hu)
    let p1 := fun hu => cl279 p0 hu
    let p2 := fun hu => cl234 hu p0
    let p3 := of_not_ne (fun hu => cl715 hu)
    let p4 := fun hu => cl736 hu a1
    let p5 := of_not_ne (fun hu => cl735 hu a1)
    let p6 := fun hu => cl716 hu
    let p7 := fun hu => cl662 hu
    let p8 := fun hu => cl718 hu
    let p9 := of_not_ne (fun hu => cl569 p0 hu p7 p8)
    let p10 := fun hu => cl180 hu p9
    let p11 := of_not_ne (fun hu => cl2 hu p6 p10)
    let p12 := fun hu => cl184 p11 hu
    let p13 := fun hu => cl646 hu
    let p14 := of_not_ne (fun hu => cl582 p5 p12 hu p6 p13)
    let p15 := fun hu => cl391 hu p14
    let p16 := fun hu => cl565 hu p3 p4 p15
    let p17 := fun hu => cl406 p14 hu
    let p18 := fun hu => cl347 p5 hu
    let p19 := of_not_ne (fun hu => cl150 p17 p18 hu)
    let p20 := fun hu => cl378 hu p19
    let p21 := fun hu => cl77 p5 hu
    let p22 := fun hu => cl273 p0 hu
    let p23 := of_not_ne (fun hu => cl102 hu p8 p22)
    let p24 := fun hu => cl331 hu p23
    let p25 := fun hu => cl181 p11 hu
    cl557 p1 p2 a1 p16 p7 p20 p21 p4 p24 p10 p8 p25
  have cl738 : col 8 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl733 hu a0
    cl737 p0 a0
  have cl739 : col 8 = 0 → False := fun a0 =>
    let p0 := fun hu => cl35 a0 hu
    cl733 a0 p0
  have cl741 : col 5 = 1 → False := fun a0 =>
    let p0 := fun hu => cl233 a0 hu
    let p1 := fun hu => cl733 hu p0
    cl737 p1 p0
  have cl742 : col 26 = 1 → False := fun a0 =>
    let p0 := fun hu => cl275 hu a0
    let p1 := fun hu => cl733 hu p0
    cl737 p1 p0
  have cl743 : col 39 = 1 → False := fun a0 =>
    let p0 := fun hu => cl278 hu a0
    let p1 := fun hu => cl733 hu p0
    cl737 p1 p0
  have cl744 : col 26 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl662 hu
    let p1 := fun hu => cl742 hu
    cl106 p0 p1 a0
  have cl745 : col 17 = 2 → False := fun a0 =>
    let p0 := fun hu => cl336 a0 hu
    cl744 p0
  have cl746 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl357 a0 hu
    cl744 p0
  have cl747 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl129 hu a0
    let p1 := fun hu => cl402 a0 hu
    let p2 := fun hu => cl669 hu p0 p1
    let p3 := fun hu => cl733 hu p2
    cl737 p3 p2
  have cl748 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl747 hu
    let p1 := fun hu => cl743 hu
    let p2 := of_not_ne (fun hu => cl715 hu)
    cl573 a0 p0 p1 p2
  have cl749 : col 6 ≠ 0 → col 36 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl738 hu)
    let p1 := fun hu => cl719 hu
    let p2 := of_not_ne (fun hu => cl146 hu p1 a1)
    let p3 := fun hu => cl412 p2 hu
    let p4 := of_not_ne (fun hu => cl552 p0 p3 hu a0 p1)
    let p5 := fun hu => cl307 hu p4
    let p6 := fun hu => cl741 hu
    let p7 := fun hu => cl748 hu
    let p8 := fun hu => cl466 hu p5 p6 p7
    let p9 := of_not_ne (fun hu => cl26 a0 p8 hu)
    let p10 := fun hu => cl746 hu
    let p11 := fun hu => cl127 p4 hu
    let p12 := fun hu => cl745 hu
    let p13 := of_not_ne (fun hu => cl732 p10 p7 hu a1 p11 p12 p3)
    cl246 p9 p13
  have cl750 : col 0 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl716 hu
    let p1 := of_not_ne (fun hu => cl2 hu p0 a0)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl745 hu
    let p4 := of_not_ne (fun hu => cl70 p2 hu p3)
    let p5 := fun hu => cl602 p4 hu
    let p6 := of_not_ne (fun hu => cl749 hu p5)
    let p7 := fun hu => cl250 p6 hu
    let p8 := fun hu => cl719 hu
    let p9 := of_not_ne (fun hu => cl146 hu p8 p5)
    let p10 := fun hu => cl394 hu p9
    let p11 := fun hu => cl253 p6 hu
    let p12 := fun hu => cl748 hu
    let p13 := of_not_ne (fun hu => cl110 p11 hu p12)
    let p14 := fun hu => cl386 p13 hu
    let p15 := of_not_ne (fun hu => cl118 p10 p14 hu)
    let p16 := fun hu => cl375 hu p15
    let p17 := of_not_ne (fun hu => cl98 p7 hu p16)
    let p18 := fun hu => cl302 hu p17
    let p19 := fun hu => cl747 hu
    let p20 := of_not_ne (fun hu => cl469 p4 p18 hu p6 p19 a0)
    let p21 := fun hu => cl720 hu
    let p22 := fun hu => cl393 p15 hu
    let p23 := of_not_ne (fun hu => cl134 hu p21 p22)
    let p24 := fun hu => cl406 p23 hu
    let p25 := fun hu => cl377 p17 hu
    let p26 := of_not_ne (fun hu => cl150 p24 p25 hu)
    cl348 p20 p26
  have cl752 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl183 hu a0
    cl750 p0
  have cl753 : col 35 = 2 → False := fun a0 =>
    let p0 := fun hu => cl186 hu a0
    cl750 p0
  have cl754 : col 23 = 1 → col 18 ≠ 2 → col 35 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl753 hu
    let p1 := of_not_ne (fun hu => cl142 a2 hu p0)
    let p2 := fun hu => cl209 hu p1
    let p3 := fun hu => cl746 hu
    cl465 a0 a2 p2 p3 a1
  have cl755 : col 29 ≠ 0 → col 6 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl247 a1 hu
    let p1 := fun hu => cl27 a1 hu
    let p2 := fun hu => cl748 hu
    let p3 := fun hu => cl752 hu
    let p4 := fun hu => cl720 hu
    let p5 := fun hu => cl576 hu a0 p1 p2 p3 p4
    let p6 := fun hu => cl253 a1 hu
    let p7 := of_not_ne (fun hu => cl110 p6 hu p2)
    let p8 := fun hu => cl386 p7 hu
    let p9 := of_not_ne (fun hu => cl118 a0 p8 hu)
    let p10 := fun hu => cl375 hu p9
    let p11 := fun hu => cl728 hu p5 p10 a0
    let p12 := fun hu => cl250 a1 hu
    let p13 := of_not_ne (fun hu => cl98 p12 hu p10)
    let p14 := fun hu => cl302 hu p13
    let p15 := of_not_ne (fun hu => cl46 p11 p14 hu)
    let p16 := fun hu => cl300 p15 hu
    let p17 := of_not_ne (fun hu => cl94 p0 hu p16)
    let p18 := fun hu => cl297 p15 hu
    let p19 := of_not_ne (fun hu => cl74 hu p5 p18)
    let p20 := fun hu => cl343 p19 hu
    cl754 p17 p18 p20
  have cl756 : col 6 = 0 → False := fun a0 =>
    let p0 := fun hu => cl244 a0 hu
    let p1 := of_not_ne (fun hu => cl736 a0 hu)
    let p2 := of_not_ne (fun hu => cl755 hu a0)
    let p3 := fun hu => cl394 p2 hu
    let p4 := fun hu => cl719 hu
    let p5 := of_not_ne (fun hu => cl146 p3 p4 hu)
    let p6 := fun hu => cl414 p5 hu
    let p7 := of_not_ne (fun hu => cl669 p1 hu p6)
    let p8 := fun hu => cl308 hu p7
    let p9 := fun hu => cl739 hu
    let p10 := fun hu => cl127 hu p7
    let p11 := fun hu => cl718 hu
    let p12 := fun hu => cl288 hu p5
    let p13 := fun hu => cl593 hu p9 p10 p11 p12
    cl50 p0 p8 p13
  have cl757 : col 36 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl749 hu a0)
    cl756 p0
  have cl759 : col 9 = 2 → False := fun a0 =>
    let p0 := fun hu => cl288 a0 hu
    let p1 := of_not_ne (fun hu => cl749 hu p0)
    cl756 p1
  have cl761 : col 39 = 2 → False := fun a0 =>
    let p0 := fun hu => cl414 hu a0
    let p1 := of_not_ne (fun hu => cl749 hu p0)
    cl756 p1
  have cl763 : col 31 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl747 hu
    let p1 := of_not_ne (fun hu => cl126 hu a0 p0)
    let p2 := fun hu => cl743 hu
    let p3 := fun hu => cl761 hu
    let p4 := of_not_ne (fun hu => cl158 hu p2 p3)
    cl400 p1 p4
  have cl766 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl127 a0 hu
    cl763 p0
  have cl767 : col 9 = 1 → False := fun a0 =>
    let p0 := fun hu => cl284 a0 hu
    cl763 p0
  have cl768 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl308 a0 hu
    cl763 p0
  have cl773 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl741 hu
    let p1 := fun hu => cl240 hu a0
    let p2 := of_not_ne (fun hu => cl22 hu p0 p1)
    let p3 := fun hu => cl767 hu
    let p4 := fun hu => cl759 hu
    let p5 := of_not_ne (fun hu => cl38 hu p3 p4)
    cl235 p2 p5
  have cl774 : col 20 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl744 hu)
    let p1 := fun hu => cl766 hu
    let p2 := of_not_ne (fun hu => cl757 hu)
    cl603 p0 p1 a0 p2
  have cl782 : col 12 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl768 hu
    let p1 := fun hu => cl773 hu
    cl50 a0 p0 p1
  have cl785 : False := 
    let p0 := of_not_ne (fun hu => cl782 hu)
    let p1 := of_not_ne (fun hu => cl774 hu)
    cl304 p0 p1
  exact cl785
