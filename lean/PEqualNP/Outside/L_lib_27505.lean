import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27505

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

end PEqualNP.Outside.L_lib_27505

open PEqualNP.Outside.L_lib_27505 in
theorem PEqualNP.Outside.L_lib_27505 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 18), (0, 30), (0, 37), (0, 41), (1, 18), (1, 24), (1, 27), (1, 36), (2, 11), (2, 25), (2, 28), (2, 34), (3, 5), (3, 10), (3, 16), (4, 7), (4, 12), (4, 15), (4, 17), (5, 20), (5, 24), (5, 27), (6, 18), (6, 24), (6, 29), (6, 41), (7, 30), (7, 35), (7, 37), (8, 18), (8, 31), (8, 36), (8, 37), (9, 10), (9, 16), (9, 26), (10, 20), (10, 32), (11, 13), (11, 16), (12, 31), (12, 37), (12, 40), (13, 22), (13, 25), (13, 38), (14, 23), (14, 26), (15, 22), (15, 26), (15, 35), (16, 19), (16, 21), (16, 27), (16, 28), (16, 31), (16, 33), (16, 36), (16, 38), (16, 39), (16, 40), (17, 22), (17, 38), (17, 40), (19, 26), (19, 35), (20, 25), (20, 34), (21, 29), (21, 41), (22, 32), (23, 26), (24, 34), (25, 32), (26, 32), (28, 29), (29, 34), (30, 33), (30, 39), (33, 35), (39, 41)] →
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
  let col : ℕ → Fin 3 := fun n => perm (col0 14) (col0 26) (col0 n)
  have h : ∀ e ∈ [(0, 18), (0, 30), (0, 37), (0, 41), (1, 18), (1, 24), (1, 27), (1, 36), (2, 11), (2, 25), (2, 28), (2, 34), (3, 5), (3, 10), (3, 16), (4, 7), (4, 12), (4, 15), (4, 17), (5, 20), (5, 24), (5, 27), (6, 18), (6, 24), (6, 29), (6, 41), (7, 30), (7, 35), (7, 37), (8, 18), (8, 31), (8, 36), (8, 37), (9, 10), (9, 16), (9, 26), (10, 20), (10, 32), (11, 13), (11, 16), (12, 31), (12, 37), (12, 40), (13, 22), (13, 25), (13, 38), (14, 23), (14, 26), (15, 22), (15, 26), (15, 35), (16, 19), (16, 21), (16, 27), (16, 28), (16, 31), (16, 33), (16, 36), (16, 38), (16, 39), (16, 40), (17, 22), (17, 38), (17, 40), (19, 26), (19, 35), (20, 25), (20, 34), (21, 29), (21, 41), (22, 32), (23, 26), (24, 34), (25, 32), (26, 32), (28, 29), (29, 34), (30, 33), (30, 39), (33, 35), (39, 41)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 14) (col0 26) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 14 = 0 := perm_left (col0 14) (col0 26)
  have cv0 : col 26 = 1 := perm_right (col0 14) (col0 26) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e72, h⟩ := peel h
  have ⟨e73, h⟩ := peel h
  have ⟨e74, h⟩ := peel h
  have ⟨e75, h⟩ := peel h
  have ⟨e76, h⟩ := peel h
  have ⟨e77, h⟩ := peel h
  have ⟨e78, h⟩ := peel h
  have ⟨e79, h⟩ := peel h
  have e80 := (peel h).1
  have cl1 : col 26 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl4 : col 0 = 0 → col 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl8 : col 1 = 0 → col 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl11 : col 2 = 0 → col 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl12 : col 2 = 0 → col 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl13 : col 2 = 1 → col 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl27 : col 6 = 0 → col 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl28 : col 6 = 0 → col 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl29 : col 6 = 1 → col 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl33 : col 7 = 1 → col 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl35 : col 8 = 0 → col 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl36 : col 8 = 0 → col 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl37 : col 8 = 1 → col 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl53 : col 12 = 1 → col 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl55 : col 13 = 0 → col 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl56 : col 13 = 0 → col 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl57 : col 13 = 1 → col 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl67 : col 16 = 0 → col 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl68 : col 16 = 0 → col 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl69 : col 16 = 1 → col 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl73 : col 17 = 1 → col 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl75 : col 18 = 0 → col 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl85 : col 20 = 1 → col 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl92 : col 22 = 0 → col 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl99 : col 24 = 0 → col 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl120 : col 29 = 0 → col 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl141 : col 34 = 1 → col 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl144 : col 35 = 0 → col 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 0 = 0 → col 18 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl171 : col 0 = 1 → col 18 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl172 : col 0 = 2 → col 18 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl173 : col 0 = 0 → col 30 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl174 : col 0 = 1 → col 30 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl175 : col 0 = 2 → col 30 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl176 : col 0 = 0 → col 37 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl177 : col 0 = 1 → col 37 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl178 : col 0 = 2 → col 37 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl179 : col 0 = 0 → col 41 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl180 : col 0 = 1 → col 41 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl181 : col 0 = 2 → col 41 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl182 : col 1 = 0 → col 18 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl183 : col 1 = 1 → col 18 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl184 : col 1 = 2 → col 18 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl185 : col 1 = 0 → col 24 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl186 : col 1 = 1 → col 24 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl187 : col 1 = 2 → col 24 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl188 : col 1 = 0 → col 27 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl189 : col 1 = 1 → col 27 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl190 : col 1 = 2 → col 27 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl191 : col 1 = 0 → col 36 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl192 : col 1 = 1 → col 36 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl193 : col 1 = 2 → col 36 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl194 : col 2 = 0 → col 11 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl195 : col 2 = 1 → col 11 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl196 : col 2 = 2 → col 11 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl197 : col 2 = 0 → col 25 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl198 : col 2 = 1 → col 25 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl199 : col 2 = 2 → col 25 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl200 : col 2 = 0 → col 28 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl201 : col 2 = 1 → col 28 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl202 : col 2 = 2 → col 28 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl203 : col 2 = 0 → col 34 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl204 : col 2 = 1 → col 34 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl205 : col 2 = 2 → col 34 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl206 : col 3 = 0 → col 5 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl207 : col 3 = 1 → col 5 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl208 : col 3 = 2 → col 5 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl209 : col 3 = 0 → col 10 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl210 : col 3 = 1 → col 10 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl211 : col 3 = 2 → col 10 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl212 : col 3 = 0 → col 16 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl213 : col 3 = 1 → col 16 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl214 : col 3 = 2 → col 16 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl215 : col 4 = 0 → col 7 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl216 : col 4 = 1 → col 7 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl217 : col 4 = 2 → col 7 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl218 : col 4 = 0 → col 12 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl219 : col 4 = 1 → col 12 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl220 : col 4 = 2 → col 12 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl221 : col 4 = 0 → col 15 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl223 : col 4 = 2 → col 15 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl224 : col 4 = 0 → col 17 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl225 : col 4 = 1 → col 17 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl226 : col 4 = 2 → col 17 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl227 : col 5 = 0 → col 20 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl228 : col 5 = 1 → col 20 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl229 : col 5 = 2 → col 20 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl230 : col 5 = 0 → col 24 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl231 : col 5 = 1 → col 24 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl232 : col 5 = 2 → col 24 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl233 : col 5 = 0 → col 27 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl234 : col 5 = 1 → col 27 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl235 : col 5 = 2 → col 27 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl236 : col 6 = 0 → col 18 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl237 : col 6 = 1 → col 18 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl238 : col 6 = 2 → col 18 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl239 : col 6 = 0 → col 24 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl240 : col 6 = 1 → col 24 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl241 : col 6 = 2 → col 24 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl242 : col 6 = 0 → col 29 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl243 : col 6 = 1 → col 29 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl244 : col 6 = 2 → col 29 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl245 : col 6 = 0 → col 41 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl246 : col 6 = 1 → col 41 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl247 : col 6 = 2 → col 41 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl248 : col 7 = 0 → col 30 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl249 : col 7 = 1 → col 30 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl250 : col 7 = 2 → col 30 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl251 : col 7 = 0 → col 35 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl252 : col 7 = 1 → col 35 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl253 : col 7 = 2 → col 35 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl254 : col 7 = 0 → col 37 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl255 : col 7 = 1 → col 37 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl256 : col 7 = 2 → col 37 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl257 : col 8 = 0 → col 18 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl258 : col 8 = 1 → col 18 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl259 : col 8 = 2 → col 18 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl260 : col 8 = 0 → col 31 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl261 : col 8 = 1 → col 31 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl262 : col 8 = 2 → col 31 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl263 : col 8 = 0 → col 36 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl264 : col 8 = 1 → col 36 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl265 : col 8 = 2 → col 36 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl266 : col 8 = 0 → col 37 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl267 : col 8 = 1 → col 37 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl268 : col 8 = 2 → col 37 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl269 : col 9 = 0 → col 10 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl271 : col 9 = 2 → col 10 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl272 : col 9 = 0 → col 16 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl274 : col 9 = 2 → col 16 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl276 : col 9 = 1 → col 26 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl278 : col 10 = 0 → col 20 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl279 : col 10 = 1 → col 20 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl280 : col 10 = 2 → col 20 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl281 : col 10 = 0 → col 32 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl283 : col 10 = 2 → col 32 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl284 : col 11 = 0 → col 13 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl285 : col 11 = 1 → col 13 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl286 : col 11 = 2 → col 13 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl287 : col 11 = 0 → col 16 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl288 : col 11 = 1 → col 16 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl289 : col 11 = 2 → col 16 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl290 : col 12 = 0 → col 31 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl291 : col 12 = 1 → col 31 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl292 : col 12 = 2 → col 31 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl293 : col 12 = 0 → col 37 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl294 : col 12 = 1 → col 37 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl295 : col 12 = 2 → col 37 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl296 : col 12 = 0 → col 40 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl297 : col 12 = 1 → col 40 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl298 : col 12 = 2 → col 40 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl299 : col 13 = 0 → col 22 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl300 : col 13 = 1 → col 22 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl301 : col 13 = 2 → col 22 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl302 : col 13 = 0 → col 25 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl303 : col 13 = 1 → col 25 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl304 : col 13 = 2 → col 25 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl305 : col 13 = 0 → col 38 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl306 : col 13 = 1 → col 38 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl307 : col 13 = 2 → col 38 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl314 : col 15 = 0 → col 22 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl316 : col 15 = 2 → col 22 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl318 : col 15 = 1 → col 26 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl320 : col 15 = 0 → col 35 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl322 : col 15 = 2 → col 35 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl323 : col 16 = 0 → col 19 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl325 : col 16 = 2 → col 19 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl326 : col 16 = 0 → col 21 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl327 : col 16 = 1 → col 21 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl328 : col 16 = 2 → col 21 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl329 : col 16 = 0 → col 27 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl330 : col 16 = 1 → col 27 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl331 : col 16 = 2 → col 27 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl332 : col 16 = 0 → col 28 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl333 : col 16 = 1 → col 28 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl334 : col 16 = 2 → col 28 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl335 : col 16 = 0 → col 31 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl336 : col 16 = 1 → col 31 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl337 : col 16 = 2 → col 31 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl338 : col 16 = 0 → col 33 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl339 : col 16 = 1 → col 33 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl340 : col 16 = 2 → col 33 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl341 : col 16 = 0 → col 36 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl342 : col 16 = 1 → col 36 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl343 : col 16 = 2 → col 36 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl344 : col 16 = 0 → col 38 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl345 : col 16 = 1 → col 38 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl346 : col 16 = 2 → col 38 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl347 : col 16 = 0 → col 39 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl348 : col 16 = 1 → col 39 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl349 : col 16 = 2 → col 39 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl350 : col 16 = 0 → col 40 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl351 : col 16 = 1 → col 40 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl352 : col 16 = 2 → col 40 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl353 : col 17 = 0 → col 22 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl354 : col 17 = 1 → col 22 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl355 : col 17 = 2 → col 22 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl356 : col 17 = 0 → col 38 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl357 : col 17 = 1 → col 38 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl358 : col 17 = 2 → col 38 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl359 : col 17 = 0 → col 40 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl360 : col 17 = 1 → col 40 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl361 : col 17 = 2 → col 40 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl363 : col 19 = 1 → col 26 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl365 : col 19 = 0 → col 35 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl367 : col 19 = 2 → col 35 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl368 : col 20 = 0 → col 25 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl369 : col 20 = 1 → col 25 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl370 : col 20 = 2 → col 25 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl371 : col 20 = 0 → col 34 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl372 : col 20 = 1 → col 34 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl373 : col 20 = 2 → col 34 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl374 : col 21 = 0 → col 29 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl375 : col 21 = 1 → col 29 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl376 : col 21 = 2 → col 29 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl377 : col 21 = 0 → col 41 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl378 : col 21 = 1 → col 41 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl379 : col 21 = 2 → col 41 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl380 : col 22 = 0 → col 32 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl382 : col 22 = 2 → col 32 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl386 : col 24 = 0 → col 34 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl387 : col 24 = 1 → col 34 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl388 : col 24 = 2 → col 34 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl389 : col 25 = 0 → col 32 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl391 : col 25 = 2 → col 32 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl393 : col 26 = 1 → col 32 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl395 : col 28 = 0 → col 29 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl396 : col 28 = 1 → col 29 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl397 : col 28 = 2 → col 29 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl398 : col 29 = 0 → col 34 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl399 : col 29 = 1 → col 34 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl400 : col 29 = 2 → col 34 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl401 : col 30 = 0 → col 33 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl402 : col 30 = 1 → col 33 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl403 : col 30 = 2 → col 33 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl404 : col 30 = 0 → col 39 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl405 : col 30 = 1 → col 39 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl406 : col 30 = 2 → col 39 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl407 : col 33 = 0 → col 35 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl408 : col 33 = 1 → col 35 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl409 : col 33 = 2 → col 35 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl410 : col 39 = 0 → col 41 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl411 : col 39 = 1 → col 41 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl412 : col 39 = 2 → col 41 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl417 : col 9 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl276 a0 p0
  have cl419 : col 15 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl318 a0 p0
  have cl420 : col 19 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl363 a0 p0
  have cl423 : col 32 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl393 p0 a0
  have cl424 : col 35 = 1 → col 7 ≠ 2 → col 33 ≠ 0 → col 30 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl252 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu p0 a1)
    let p2 := fun hu => cl248 p1 hu
    let p3 := fun hu => cl408 hu a0
    let p4 := of_not_ne (fun hu => cl134 a2 p3 hu)
    let p5 := fun hu => cl403 hu p4
    cl122 p2 a3 p5
  have cl425 : col 37 = 2 → col 13 ≠ 2 → col 29 ≠ 1 → col 35 ≠ 2 → col 36 ≠ 0 → col 33 ≠ 0 → col 28 ≠ 0 → col 27 ≠ 0 → col 11 ≠ 0 → col 30 ≠ 1 → col 17 ≠ 2 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl256 hu a0
    let p1 := fun hu => cl424 hu p0 a5 a9
    let p2 := of_not_ne (fun hu => cl142 hu p1 a3)
    let p3 := fun hu => cl251 hu p2
    let p4 := of_not_ne (fun hu => cl30 p3 hu p0)
    let p5 := fun hu => cl216 hu p4
    let p6 := fun hu => cl320 hu p2
    let p7 := fun hu => cl419 hu
    let p8 := of_not_ne (fun hu => cl62 p6 p7 hu)
    let p9 := fun hu => cl223 hu p8
    let p10 := of_not_ne (fun hu => cl18 hu p5 p9)
    let p11 := fun hu => cl224 p10 hu
    let p12 := of_not_ne (fun hu => cl70 p11 hu a10)
    let p13 := fun hu => cl354 p12 hu
    let p14 := fun hu => cl316 p8 hu
    let p15 := of_not_ne (fun hu => cl90 hu p13 p14)
    let p16 := fun hu => cl299 hu p15
    let p17 := of_not_ne (fun hu => cl54 p16 hu a1)
    let p18 := fun hu => cl303 p17 hu
    let p19 := fun hu => cl380 p15 hu
    let p20 := fun hu => cl423 hu
    let p21 := of_not_ne (fun hu => cl130 p19 p20 hu)
    let p22 := fun hu => cl391 hu p21
    let p23 := of_not_ne (fun hu => cl102 hu p18 p22)
    let p24 := fun hu => cl197 hu p23
    let p25 := fun hu => cl285 hu p17
    let p26 := of_not_ne (fun hu => cl46 a8 p25 hu)
    let p27 := fun hu => cl196 hu p26
    let p28 := of_not_ne (fun hu => cl10 p24 hu p27)
    let p29 := fun hu => cl201 p28 hu
    let p30 := of_not_ne (fun hu => cl114 a6 p29 hu)
    let p31 := fun hu => cl397 p30 hu
    let p32 := of_not_ne (fun hu => cl118 hu a2 p31)
    let p33 := fun hu => cl242 hu p32
    let p34 := of_not_ne (fun hu => cl26 p33 hu a11)
    let p35 := fun hu => cl237 p34 hu
    let p36 := fun hu => cl240 p34 hu
    let p37 := fun hu => cl398 p32 hu
    let p38 := fun hu => cl204 p28 hu
    let p39 := of_not_ne (fun hu => cl138 p37 p38 hu)
    let p40 := fun hu => cl388 hu p39
    let p41 := of_not_ne (fun hu => cl98 hu p36 p40)
    let p42 := fun hu => cl185 hu p41
    let p43 := fun hu => cl230 hu p41
    let p44 := fun hu => cl368 hu p23
    let p45 := fun hu => cl373 hu p39
    let p46 := of_not_ne (fun hu => cl82 p44 hu p45)
    let p47 := fun hu => cl228 hu p46
    let p48 := of_not_ne (fun hu => cl22 p43 p47 hu)
    let p49 := fun hu => cl235 p48 hu
    let p50 := of_not_ne (fun hu => cl110 a7 hu p49)
    let p51 := fun hu => cl189 hu p50
    let p52 := of_not_ne (fun hu => cl6 p42 p51 hu)
    let p53 := fun hu => cl184 p52 hu
    let p54 := of_not_ne (fun hu => cl74 hu p35 p53)
    let p55 := fun hu => cl257 hu p54
    let p56 := fun hu => cl193 p52 hu
    let p57 := of_not_ne (fun hu => cl146 a4 hu p56)
    let p58 := fun hu => cl264 hu p57
    let p59 := fun hu => cl268 hu a0
    cl34 p55 p58 p59
  have cl426 : col 7 = 1 → col 15 = 2 → col 37 ≠ 2 → col 13 ≠ 2 → col 29 ≠ 1 → col 36 ≠ 0 → col 31 ≠ 0 → col 28 ≠ 0 → col 27 ≠ 0 → col 11 ≠ 0 → col 40 = 2 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl216 hu a0
    let p1 := fun hu => cl223 hu a1
    let p2 := of_not_ne (fun hu => cl18 hu p0 p1)
    let p3 := fun hu => cl224 p2 hu
    let p4 := fun hu => cl361 hu a10
    let p5 := of_not_ne (fun hu => cl70 p3 hu p4)
    let p6 := fun hu => cl354 p5 hu
    let p7 := fun hu => cl316 a1 hu
    let p8 := of_not_ne (fun hu => cl90 hu p6 p7)
    let p9 := fun hu => cl299 hu p8
    let p10 := of_not_ne (fun hu => cl54 p9 hu a3)
    let p11 := fun hu => cl303 p10 hu
    let p12 := fun hu => cl380 p8 hu
    let p13 := fun hu => cl423 hu
    let p14 := of_not_ne (fun hu => cl130 p12 p13 hu)
    let p15 := fun hu => cl391 hu p14
    let p16 := of_not_ne (fun hu => cl102 hu p11 p15)
    let p17 := fun hu => cl197 hu p16
    let p18 := fun hu => cl285 hu p10
    let p19 := of_not_ne (fun hu => cl46 a9 p18 hu)
    let p20 := fun hu => cl196 hu p19
    let p21 := of_not_ne (fun hu => cl10 p17 hu p20)
    let p22 := fun hu => cl201 p21 hu
    let p23 := of_not_ne (fun hu => cl114 a7 p22 hu)
    let p24 := fun hu => cl397 p23 hu
    let p25 := of_not_ne (fun hu => cl118 hu a4 p24)
    let p26 := fun hu => cl242 hu p25
    let p27 := of_not_ne (fun hu => cl26 p26 hu a11)
    let p28 := fun hu => cl240 p27 hu
    let p29 := fun hu => cl398 p25 hu
    let p30 := fun hu => cl204 p21 hu
    let p31 := of_not_ne (fun hu => cl138 p29 p30 hu)
    let p32 := fun hu => cl388 hu p31
    let p33 := of_not_ne (fun hu => cl98 hu p28 p32)
    let p34 := fun hu => cl185 hu p33
    let p35 := fun hu => cl255 a0 hu
    let p36 := of_not_ne (fun hu => cl150 hu p35 a2)
    let p37 := fun hu => cl266 hu p36
    let p38 := fun hu => cl218 p2 hu
    let p39 := fun hu => cl298 hu a10
    let p40 := of_not_ne (fun hu => cl50 p38 hu p39)
    let p41 := fun hu => cl291 p40 hu
    let p42 := of_not_ne (fun hu => cl126 a6 p41 hu)
    let p43 := fun hu => cl262 hu p42
    let p44 := of_not_ne (fun hu => cl34 p37 hu p43)
    let p45 := fun hu => cl264 p44 hu
    let p46 := of_not_ne (fun hu => cl146 a5 p45 hu)
    let p47 := fun hu => cl193 hu p46
    let p48 := of_not_ne (fun hu => cl6 p34 hu p47)
    let p49 := fun hu => cl189 p48 hu
    let p50 := fun hu => cl230 hu p33
    let p51 := fun hu => cl368 hu p16
    let p52 := fun hu => cl373 hu p31
    let p53 := of_not_ne (fun hu => cl82 p51 hu p52)
    let p54 := fun hu => cl228 hu p53
    let p55 := of_not_ne (fun hu => cl22 p50 p54 hu)
    let p56 := fun hu => cl235 p55 hu
    cl110 a8 p49 p56
  have cl427 : col 35 = 0 → col 13 ≠ 2 → col 39 = 1 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl348 hu a2
    let p1 := fun hu => cl352 hu a3
    let p2 := of_not_ne (fun hu => cl66 hu p0 p1)
    let p3 := fun hu => cl329 p2 hu
    let p4 := fun hu => cl326 p2 hu
    let p5 := fun hu => cl379 hu a4
    let p6 := of_not_ne (fun hu => cl86 p4 hu p5)
    let p7 := fun hu => cl375 p6 hu
    let p8 := fun hu => cl332 p2 hu
    let p9 := fun hu => cl405 hu a2
    let p10 := fun hu => cl251 hu a0
    let p11 := fun hu => cl320 hu a0
    let p12 := fun hu => cl419 hu
    let p13 := of_not_ne (fun hu => cl62 p11 p12 hu)
    let p14 := fun hu => cl144 a0 hu
    let p15 := fun hu => cl341 p2 hu
    let p16 := fun hu => cl407 hu a0
    let p17 := fun hu => cl287 hu p2
    let p18 := fun hu => cl361 hu a3
    let p19 := fun hu => cl247 hu a4
    let p20 := fun hu => cl425 hu a1 p7 p14 p15 p16 p8 p3 p17 p9 p18 p19
    let p21 := fun hu => cl335 p2 hu
    let p22 := fun hu => cl426 hu p13 p20 a1 p7 p15 p21 p8 p3 p17 a3 p19
    let p23 := of_not_ne (fun hu => cl30 p10 p22 hu)
    let p24 := fun hu => cl250 p23 hu
    let p25 := of_not_ne (fun hu => cl122 hu p9 p24)
    let p26 := fun hu => cl173 hu p25
    let p27 := fun hu => cl181 hu a4
    let p28 := of_not_ne (fun hu => cl2 p26 hu p27)
    let p29 := fun hu => cl177 p28 hu
    let p30 := of_not_ne (fun hu => cl150 hu p29 p20)
    let p31 := fun hu => cl293 hu p30
    let p32 := fun hu => cl298 hu a3
    let p33 := of_not_ne (fun hu => cl50 p31 hu p32)
    let p34 := fun hu => cl219 hu p33
    let p35 := fun hu => cl223 hu p13
    let p36 := of_not_ne (fun hu => cl18 hu p34 p35)
    let p37 := fun hu => cl224 p36 hu
    let p38 := of_not_ne (fun hu => cl70 p37 hu p18)
    let p39 := fun hu => cl354 p38 hu
    let p40 := fun hu => cl316 p13 hu
    let p41 := of_not_ne (fun hu => cl90 hu p39 p40)
    let p42 := fun hu => cl299 hu p41
    let p43 := of_not_ne (fun hu => cl54 p42 hu a1)
    let p44 := fun hu => cl303 p43 hu
    let p45 := fun hu => cl380 p41 hu
    let p46 := fun hu => cl423 hu
    let p47 := of_not_ne (fun hu => cl130 p45 p46 hu)
    let p48 := fun hu => cl391 hu p47
    let p49 := of_not_ne (fun hu => cl102 hu p44 p48)
    let p50 := fun hu => cl197 hu p49
    let p51 := fun hu => cl285 hu p43
    let p52 := of_not_ne (fun hu => cl46 p17 p51 hu)
    let p53 := fun hu => cl196 hu p52
    let p54 := of_not_ne (fun hu => cl10 p50 hu p53)
    let p55 := fun hu => cl201 p54 hu
    let p56 := of_not_ne (fun hu => cl114 p8 p55 hu)
    let p57 := fun hu => cl397 p56 hu
    let p58 := of_not_ne (fun hu => cl118 hu p7 p57)
    let p59 := fun hu => cl242 hu p58
    let p60 := of_not_ne (fun hu => cl26 p59 hu p19)
    let p61 := fun hu => cl240 p60 hu
    let p62 := fun hu => cl398 p58 hu
    let p63 := fun hu => cl204 p54 hu
    let p64 := of_not_ne (fun hu => cl138 p62 p63 hu)
    let p65 := fun hu => cl388 hu p64
    let p66 := of_not_ne (fun hu => cl98 hu p61 p65)
    let p67 := fun hu => cl185 hu p66
    let p68 := fun hu => cl266 hu p30
    let p69 := fun hu => cl291 p33 hu
    let p70 := of_not_ne (fun hu => cl126 p21 p69 hu)
    let p71 := fun hu => cl262 hu p70
    let p72 := of_not_ne (fun hu => cl34 p68 hu p71)
    let p73 := fun hu => cl264 p72 hu
    let p74 := of_not_ne (fun hu => cl146 p15 p73 hu)
    let p75 := fun hu => cl193 hu p74
    let p76 := of_not_ne (fun hu => cl6 p67 hu p75)
    let p77 := fun hu => cl189 p76 hu
    let p78 := fun hu => cl230 hu p66
    let p79 := fun hu => cl368 hu p49
    let p80 := fun hu => cl373 hu p64
    let p81 := of_not_ne (fun hu => cl82 p79 hu p80)
    let p82 := fun hu => cl228 hu p81
    let p83 := of_not_ne (fun hu => cl22 p78 p82 hu)
    let p84 := fun hu => cl235 p83 hu
    cl110 p3 p77 p84
  have cl428 : col 13 ≠ 2 → col 39 = 1 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl348 hu a1
    let p1 := fun hu => cl352 hu a2
    let p2 := of_not_ne (fun hu => cl66 hu p0 p1)
    let p3 := fun hu => cl329 p2 hu
    let p4 := fun hu => cl326 p2 hu
    let p5 := fun hu => cl379 hu a3
    let p6 := of_not_ne (fun hu => cl86 p4 hu p5)
    let p7 := fun hu => cl375 p6 hu
    let p8 := fun hu => cl332 p2 hu
    let p9 := fun hu => cl405 hu a1
    let p10 := fun hu => cl427 hu a0 a1 a2 a3
    let p11 := fun hu => cl323 p2 hu
    let p12 := fun hu => cl420 hu
    let p13 := of_not_ne (fun hu => cl78 p11 p12 hu)
    let p14 := fun hu => cl367 p13 hu
    let p15 := of_not_ne (fun hu => cl142 p10 hu p14)
    let p16 := fun hu => cl338 p2 hu
    let p17 := of_not_ne (fun hu => cl424 p15 hu p16 p9)
    let p18 := fun hu => cl250 p17 hu
    let p19 := of_not_ne (fun hu => cl122 hu p9 p18)
    let p20 := fun hu => cl173 hu p19
    let p21 := fun hu => cl181 hu a3
    let p22 := of_not_ne (fun hu => cl2 p20 hu p21)
    let p23 := fun hu => cl177 p22 hu
    let p24 := fun hu => cl341 p2 hu
    let p25 := fun hu => cl287 hu p2
    let p26 := fun hu => cl361 hu a2
    let p27 := fun hu => cl247 hu a3
    let p28 := fun hu => cl425 hu a0 p7 p14 p24 p16 p8 p3 p25 p9 p26 p27
    let p29 := of_not_ne (fun hu => cl150 hu p23 p28)
    let p30 := fun hu => cl293 hu p29
    let p31 := fun hu => cl298 hu a2
    let p32 := of_not_ne (fun hu => cl50 p30 hu p31)
    let p33 := fun hu => cl219 hu p32
    let p34 := fun hu => cl217 hu p17
    let p35 := of_not_ne (fun hu => cl18 hu p33 p34)
    let p36 := fun hu => cl224 p35 hu
    let p37 := of_not_ne (fun hu => cl70 p36 hu p26)
    let p38 := fun hu => cl354 p37 hu
    let p39 := fun hu => cl221 p35 hu
    let p40 := fun hu => cl419 hu
    let p41 := of_not_ne (fun hu => cl62 p39 p40 hu)
    let p42 := fun hu => cl316 p41 hu
    let p43 := of_not_ne (fun hu => cl90 hu p38 p42)
    let p44 := fun hu => cl299 hu p43
    let p45 := of_not_ne (fun hu => cl54 p44 hu a0)
    let p46 := fun hu => cl303 p45 hu
    let p47 := fun hu => cl380 p43 hu
    let p48 := fun hu => cl423 hu
    let p49 := of_not_ne (fun hu => cl130 p47 p48 hu)
    let p50 := fun hu => cl391 hu p49
    let p51 := of_not_ne (fun hu => cl102 hu p46 p50)
    let p52 := fun hu => cl197 hu p51
    let p53 := fun hu => cl285 hu p45
    let p54 := of_not_ne (fun hu => cl46 p25 p53 hu)
    let p55 := fun hu => cl196 hu p54
    let p56 := of_not_ne (fun hu => cl10 p52 hu p55)
    let p57 := fun hu => cl201 p56 hu
    let p58 := of_not_ne (fun hu => cl114 p8 p57 hu)
    let p59 := fun hu => cl397 p58 hu
    let p60 := of_not_ne (fun hu => cl118 hu p7 p59)
    let p61 := fun hu => cl242 hu p60
    let p62 := of_not_ne (fun hu => cl26 p61 hu p27)
    let p63 := fun hu => cl240 p62 hu
    let p64 := fun hu => cl398 p60 hu
    let p65 := fun hu => cl204 p56 hu
    let p66 := of_not_ne (fun hu => cl138 p64 p65 hu)
    let p67 := fun hu => cl388 hu p66
    let p68 := of_not_ne (fun hu => cl98 hu p63 p67)
    let p69 := fun hu => cl185 hu p68
    let p70 := fun hu => cl266 hu p29
    let p71 := fun hu => cl335 p2 hu
    let p72 := fun hu => cl291 p32 hu
    let p73 := of_not_ne (fun hu => cl126 p71 p72 hu)
    let p74 := fun hu => cl262 hu p73
    let p75 := of_not_ne (fun hu => cl34 p70 hu p74)
    let p76 := fun hu => cl264 p75 hu
    let p77 := of_not_ne (fun hu => cl146 p24 p76 hu)
    let p78 := fun hu => cl193 hu p77
    let p79 := of_not_ne (fun hu => cl6 p69 hu p78)
    let p80 := fun hu => cl189 p79 hu
    let p81 := fun hu => cl230 hu p68
    let p82 := fun hu => cl368 hu p51
    let p83 := fun hu => cl373 hu p66
    let p84 := of_not_ne (fun hu => cl82 p82 hu p83)
    let p85 := fun hu => cl228 hu p84
    let p86 := of_not_ne (fun hu => cl22 p81 p85 hu)
    let p87 := fun hu => cl235 p86 hu
    cl110 p3 p80 p87
  have cl429 : col 7 = 2 → col 37 ≠ 2 → col 4 ≠ 0 → col 30 ≠ 1 → col 12 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl217 hu a0
    let p1 := of_not_ne (fun hu => cl18 a2 hu p0)
    let p2 := fun hu => cl219 p1 hu
    let p3 := of_not_ne (fun hu => cl50 hu p2 a4)
    let p4 := fun hu => cl293 p3 hu
    let p5 := fun hu => cl250 a0 hu
    let p6 := of_not_ne (fun hu => cl122 hu a3 p5)
    let p7 := fun hu => cl173 hu p6
    let p8 := of_not_ne (fun hu => cl2 p7 hu a5)
    let p9 := fun hu => cl177 p8 hu
    cl150 p4 p9 a1
  have cl430 : col 7 ≠ 2 → col 4 ≠ 0 → col 35 ≠ 2 → col 33 ≠ 0 → col 30 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl424 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl142 hu p0 a2)
    let p2 := fun hu => cl251 hu p1
    let p3 := of_not_ne (fun hu => cl30 p2 hu a0)
    let p4 := fun hu => cl216 hu p3
    let p5 := fun hu => cl320 hu p1
    let p6 := fun hu => cl419 hu
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl223 hu p7
    cl18 a1 p4 p8
  have cl431 : col 39 = 1 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl348 hu a0
    let p1 := fun hu => cl352 hu a1
    let p2 := of_not_ne (fun hu => cl66 hu p0 p1)
    let p3 := fun hu => cl344 p2 hu
    let p4 := of_not_ne (fun hu => cl428 hu a0 a1 a2)
    let p5 := fun hu => cl307 p4 hu
    let p6 := of_not_ne (fun hu => cl154 p3 hu p5)
    let p7 := fun hu => cl357 hu p6
    let p8 := fun hu => cl361 hu a1
    let p9 := of_not_ne (fun hu => cl70 hu p7 p8)
    let p10 := fun hu => cl224 hu p9
    let p11 := fun hu => cl323 p2 hu
    let p12 := fun hu => cl420 hu
    let p13 := of_not_ne (fun hu => cl78 p11 p12 hu)
    let p14 := fun hu => cl367 p13 hu
    let p15 := fun hu => cl338 p2 hu
    let p16 := fun hu => cl405 hu a0
    let p17 := of_not_ne (fun hu => cl430 hu p10 p14 p15 p16)
    let p18 := fun hu => cl256 p17 hu
    let p19 := fun hu => cl298 hu a1
    let p20 := fun hu => cl181 hu a2
    cl429 p17 p18 p10 p16 p19 p20
  have cl432 : col 34 = 2 → col 25 ≠ 0 → col 1 ≠ 2 → col 29 ≠ 0 → col 27 ≠ 1 → col 3 ≠ 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl400 hu a0
    let p1 := of_not_ne (fun hu => cl118 a3 hu p0)
    let p2 := fun hu => cl243 hu p1
    let p3 := of_not_ne (fun hu => cl26 hu p2 a6)
    let p4 := fun hu => cl239 p3 hu
    let p5 := fun hu => cl388 hu a0
    let p6 := of_not_ne (fun hu => cl98 p4 hu p5)
    let p7 := fun hu => cl231 hu p6
    let p8 := fun hu => cl186 hu p6
    let p9 := of_not_ne (fun hu => cl6 hu p8 a2)
    let p10 := fun hu => cl188 p9 hu
    let p11 := of_not_ne (fun hu => cl110 p10 a4 hu)
    let p12 := fun hu => cl235 hu p11
    let p13 := of_not_ne (fun hu => cl22 hu p7 p12)
    let p14 := fun hu => cl227 p13 hu
    let p15 := fun hu => cl373 hu a0
    let p16 := of_not_ne (fun hu => cl82 p14 hu p15)
    let p17 := fun hu => cl279 hu p16
    let p18 := fun hu => cl206 hu p13
    let p19 := of_not_ne (fun hu => cl14 p18 a5 hu)
    let p20 := fun hu => cl211 p19 hu
    let p21 := of_not_ne (fun hu => cl42 hu p17 p20)
    let p22 := fun hu => cl281 p21 hu
    let p23 := fun hu => cl423 hu
    let p24 := fun hu => cl369 p16 hu
    let p25 := of_not_ne (fun hu => cl102 a1 p24 hu)
    let p26 := fun hu => cl391 p25 hu
    cl130 p22 p23 p26
  have cl433 : col 29 = 1 → col 10 ≠ 0 → col 34 ≠ 2 → col 2 ≠ 2 → col 25 ≠ 0 → col 1 ≠ 2 → col 16 = 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl330 a6 hu
    let p1 := fun hu => cl213 hu a6
    let p2 := fun hu => cl399 a0 hu
    let p3 := of_not_ne (fun hu => cl138 hu p2 a2)
    let p4 := fun hu => cl371 hu p3
    let p5 := fun hu => cl203 hu p3
    let p6 := of_not_ne (fun hu => cl10 p5 hu a3)
    let p7 := fun hu => cl198 p6 hu
    let p8 := of_not_ne (fun hu => cl102 a4 p7 hu)
    let p9 := fun hu => cl370 hu p8
    let p10 := of_not_ne (fun hu => cl82 p4 hu p9)
    let p11 := fun hu => cl279 hu p10
    let p12 := of_not_ne (fun hu => cl42 a1 p11 hu)
    let p13 := fun hu => cl211 hu p12
    let p14 := of_not_ne (fun hu => cl14 hu p1 p13)
    let p15 := fun hu => cl206 p14 hu
    let p16 := fun hu => cl228 hu p10
    let p17 := of_not_ne (fun hu => cl22 p15 p16 hu)
    let p18 := fun hu => cl235 p17 hu
    let p19 := of_not_ne (fun hu => cl110 hu p0 p18)
    let p20 := fun hu => cl188 hu p19
    let p21 := fun hu => cl243 hu a0
    let p22 := of_not_ne (fun hu => cl26 hu p21 a7)
    let p23 := fun hu => cl239 p22 hu
    let p24 := fun hu => cl232 p17 hu
    let p25 := of_not_ne (fun hu => cl98 p23 hu p24)
    let p26 := fun hu => cl186 hu p25
    cl6 p20 p26 a5
  have cl434 : col 10 ≠ 0 → col 13 = 0 → col 1 ≠ 2 → col 29 ≠ 0 → col 16 = 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl330 a4 hu
    let p1 := fun hu => cl213 hu a4
    let p2 := fun hu => cl333 a4 hu
    let p3 := fun hu => cl302 a1 hu
    let p4 := fun hu => cl432 hu p3 a2 a3 p0 p1 a5
    let p5 := fun hu => cl284 hu a1
    let p6 := fun hu => cl288 hu a4
    let p7 := of_not_ne (fun hu => cl46 p5 p6 hu)
    let p8 := fun hu => cl196 hu p7
    let p9 := fun hu => cl433 hu a0 p4 p8 p3 a2 a4 a5
    let p10 := of_not_ne (fun hu => cl118 a3 p9 hu)
    let p11 := fun hu => cl397 hu p10
    let p12 := of_not_ne (fun hu => cl114 hu p2 p11)
    let p13 := fun hu => cl200 hu p12
    let p14 := of_not_ne (fun hu => cl10 p13 hu p8)
    let p15 := fun hu => cl204 p14 hu
    let p16 := of_not_ne (fun hu => cl138 hu p15 p4)
    let p17 := fun hu => cl371 hu p16
    let p18 := fun hu => cl198 p14 hu
    let p19 := of_not_ne (fun hu => cl102 p3 p18 hu)
    let p20 := fun hu => cl370 hu p19
    let p21 := of_not_ne (fun hu => cl82 p17 hu p20)
    let p22 := fun hu => cl279 hu p21
    let p23 := of_not_ne (fun hu => cl42 a0 p22 hu)
    let p24 := fun hu => cl211 hu p23
    let p25 := of_not_ne (fun hu => cl14 hu p1 p24)
    let p26 := fun hu => cl206 p25 hu
    let p27 := fun hu => cl228 hu p21
    let p28 := of_not_ne (fun hu => cl22 p26 p27 hu)
    let p29 := fun hu => cl235 p28 hu
    let p30 := of_not_ne (fun hu => cl110 hu p0 p29)
    let p31 := fun hu => cl188 hu p30
    let p32 := fun hu => cl386 hu p16
    let p33 := fun hu => cl232 p28 hu
    let p34 := of_not_ne (fun hu => cl98 p32 hu p33)
    let p35 := fun hu => cl186 hu p34
    cl6 p31 p35 a2
  have cl435 : col 13 = 0 → col 1 ≠ 2 → col 29 ≠ 0 → col 16 = 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl302 a0 hu
    let p1 := of_not_ne (fun hu => cl434 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => cl281 p1 hu
    let p3 := fun hu => cl423 hu
    let p4 := of_not_ne (fun hu => cl130 p2 p3 hu)
    let p5 := fun hu => cl391 hu p4
    let p6 := of_not_ne (fun hu => cl102 p0 hu p5)
    let p7 := fun hu => cl198 hu p6
    let p8 := fun hu => cl284 hu a0
    let p9 := fun hu => cl288 hu a3
    let p10 := of_not_ne (fun hu => cl46 p8 p9 hu)
    let p11 := fun hu => cl196 hu p10
    let p12 := of_not_ne (fun hu => cl10 hu p7 p11)
    let p13 := fun hu => cl203 p12 hu
    let p14 := fun hu => cl330 a3 hu
    let p15 := fun hu => cl213 hu a3
    let p16 := fun hu => cl432 hu p0 a1 a2 p14 p15 a4
    let p17 := of_not_ne (fun hu => cl138 p13 hu p16)
    let p18 := fun hu => cl399 hu p17
    let p19 := fun hu => cl200 p12 hu
    let p20 := fun hu => cl333 a3 hu
    let p21 := of_not_ne (fun hu => cl114 p19 p20 hu)
    let p22 := fun hu => cl397 p21 hu
    cl118 a2 p18 p22
  have cl436 : col 1 ≠ 2 → col 17 = 0 → col 29 ≠ 0 → col 16 = 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl330 a3 hu
    let p1 := fun hu => cl213 hu a3
    let p2 := fun hu => cl423 hu
    let p3 := fun hu => cl353 a1 hu
    let p4 := fun hu => cl435 hu a0 a2 a3 a4
    let p5 := fun hu => cl356 a1 hu
    let p6 := fun hu => cl345 a3 hu
    let p7 := of_not_ne (fun hu => cl154 p5 p6 hu)
    let p8 := fun hu => cl307 hu p7
    let p9 := of_not_ne (fun hu => cl54 p4 hu p8)
    let p10 := fun hu => cl300 p9 hu
    let p11 := of_not_ne (fun hu => cl90 p3 p10 hu)
    let p12 := fun hu => cl382 p11 hu
    let p13 := of_not_ne (fun hu => cl130 hu p2 p12)
    let p14 := fun hu => cl281 hu p13
    let p15 := fun hu => cl333 a3 hu
    let p16 := fun hu => cl389 hu p13
    let p17 := fun hu => cl432 hu p16 a0 a2 p0 p1 a4
    let p18 := fun hu => cl303 p9 hu
    let p19 := of_not_ne (fun hu => cl102 p16 p18 hu)
    let p20 := fun hu => cl199 hu p19
    let p21 := fun hu => cl433 hu p14 p17 p20 p16 a0 a3 a4
    let p22 := of_not_ne (fun hu => cl118 a2 p21 hu)
    let p23 := fun hu => cl397 hu p22
    let p24 := of_not_ne (fun hu => cl114 hu p15 p23)
    let p25 := fun hu => cl200 hu p24
    let p26 := of_not_ne (fun hu => cl10 p25 hu p20)
    let p27 := fun hu => cl204 p26 hu
    let p28 := of_not_ne (fun hu => cl138 hu p27 p17)
    let p29 := fun hu => cl371 hu p28
    let p30 := fun hu => cl370 hu p19
    let p31 := of_not_ne (fun hu => cl82 p29 hu p30)
    let p32 := fun hu => cl279 hu p31
    let p33 := of_not_ne (fun hu => cl42 p14 p32 hu)
    let p34 := fun hu => cl211 hu p33
    let p35 := of_not_ne (fun hu => cl14 hu p1 p34)
    let p36 := fun hu => cl206 p35 hu
    let p37 := fun hu => cl228 hu p31
    let p38 := of_not_ne (fun hu => cl22 p36 p37 hu)
    let p39 := fun hu => cl235 p38 hu
    let p40 := of_not_ne (fun hu => cl110 hu p0 p39)
    let p41 := fun hu => cl188 hu p40
    let p42 := fun hu => cl386 hu p28
    let p43 := fun hu => cl232 p38 hu
    let p44 := of_not_ne (fun hu => cl98 p42 hu p43)
    let p45 := fun hu => cl186 hu p44
    cl6 p41 p45 a0
  have cl437 : col 18 = 1 → col 8 ≠ 0 → col 37 ≠ 2 → col 31 ≠ 1 → col 12 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl258 hu a0
    let p1 := of_not_ne (fun hu => cl34 a1 p0 hu)
    let p2 := fun hu => cl262 p1 hu
    let p3 := of_not_ne (fun hu => cl126 hu a3 p2)
    let p4 := fun hu => cl290 hu p3
    let p5 := fun hu => cl171 hu a0
    let p6 := of_not_ne (fun hu => cl2 hu p5 a5)
    let p7 := fun hu => cl176 p6 hu
    let p8 := of_not_ne (fun hu => cl150 p7 hu a2)
    let p9 := fun hu => cl294 hu p8
    cl50 p4 p9 a4
  have cl438 : col 2 = 2 → col 25 ≠ 0 → col 13 ≠ 2 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl196 a0 hu
    let p1 := of_not_ne (fun hu => cl46 hu a3 p0)
    let p2 := fun hu => cl284 p1 hu
    let p3 := fun hu => cl199 a0 hu
    let p4 := of_not_ne (fun hu => cl102 a1 hu p3)
    let p5 := fun hu => cl303 hu p4
    cl54 p2 p5 a2
  have cl439 : col 25 = 0 → col 13 ≠ 2 → col 22 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl302 hu a0
    let p1 := of_not_ne (fun hu => cl54 p0 hu a1)
    let p2 := fun hu => cl300 p1 hu
    let p3 := fun hu => cl389 a0 hu
    let p4 := fun hu => cl423 hu
    let p5 := of_not_ne (fun hu => cl130 p3 p4 hu)
    let p6 := fun hu => cl382 hu p5
    cl90 a2 p2 p6
  have cl440 : col 17 = 0 → col 37 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl431 hu a2 a3
    let p1 := fun hu => cl412 hu a3
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl347 hu p2
    let p4 := fun hu => cl352 hu a2
    let p5 := of_not_ne (fun hu => cl66 p3 hu p4)
    let p6 := fun hu => cl333 p5 hu
    let p7 := fun hu => cl327 p5 hu
    let p8 := fun hu => cl379 hu a3
    let p9 := of_not_ne (fun hu => cl86 hu p7 p8)
    let p10 := fun hu => cl374 p9 hu
    let p11 := fun hu => cl342 p5 hu
    let p12 := fun hu => cl247 hu a3
    let p13 := of_not_ne (fun hu => cl436 hu a0 p10 p5 p12)
    let p14 := fun hu => cl193 p13 hu
    let p15 := of_not_ne (fun hu => cl146 hu p11 p14)
    let p16 := fun hu => cl263 hu p15
    let p17 := fun hu => cl336 p5 hu
    let p18 := fun hu => cl298 hu a2
    let p19 := fun hu => cl181 hu a3
    let p20 := fun hu => cl437 hu p16 a1 p17 p18 p19
    let p21 := fun hu => cl184 p13 hu
    let p22 := of_not_ne (fun hu => cl74 hu p20 p21)
    let p23 := fun hu => cl236 hu p22
    let p24 := of_not_ne (fun hu => cl26 p23 hu p12)
    let p25 := fun hu => cl243 p24 hu
    let p26 := of_not_ne (fun hu => cl118 p10 p25 hu)
    let p27 := fun hu => cl397 hu p26
    let p28 := of_not_ne (fun hu => cl114 hu p6 p27)
    let p29 := fun hu => cl200 hu p28
    let p30 := fun hu => cl240 p24 hu
    let p31 := fun hu => cl187 p13 hu
    let p32 := of_not_ne (fun hu => cl98 hu p30 p31)
    let p33 := fun hu => cl386 p32 hu
    let p34 := fun hu => cl400 p26 hu
    let p35 := of_not_ne (fun hu => cl138 p33 hu p34)
    let p36 := fun hu => cl204 hu p35
    let p37 := fun hu => cl356 a0 hu
    let p38 := fun hu => cl345 p5 hu
    let p39 := of_not_ne (fun hu => cl154 p37 p38 hu)
    let p40 := fun hu => cl307 hu p39
    let p41 := fun hu => cl353 a0 hu
    let p42 := fun hu => cl439 hu p40 p41
    let p43 := fun hu => cl288 hu p5
    let p44 := fun hu => cl438 hu p42 p40 p43
    cl10 p29 p36 p44
  have cl441 : col 6 = 1 → col 20 ≠ 2 → col 34 ≠ 1 → col 10 ≠ 0 → col 29 ≠ 0 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl243 a0 hu
    let p1 := of_not_ne (fun hu => cl118 a4 p0 hu)
    let p2 := fun hu => cl400 p1 hu
    let p3 := of_not_ne (fun hu => cl138 hu a2 p2)
    let p4 := fun hu => cl371 hu p3
    let p5 := of_not_ne (fun hu => cl82 p4 hu a1)
    let p6 := fun hu => cl228 hu p5
    let p7 := fun hu => cl386 hu p3
    let p8 := fun hu => cl240 a0 hu
    let p9 := of_not_ne (fun hu => cl98 p7 p8 hu)
    let p10 := fun hu => cl232 hu p9
    let p11 := of_not_ne (fun hu => cl22 hu p6 p10)
    let p12 := fun hu => cl206 hu p11
    let p13 := fun hu => cl279 hu p5
    let p14 := of_not_ne (fun hu => cl42 a3 p13 hu)
    let p15 := fun hu => cl211 hu p14
    cl14 p12 a5 p15
  have cl442 : col 36 = 0 → col 2 = 1 → col 10 ≠ 0 → col 25 ≠ 0 → col 37 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl204 a1 hu
    let p1 := fun hu => cl198 a1 hu
    let p2 := of_not_ne (fun hu => cl102 a3 p1 hu)
    let p3 := fun hu => cl370 hu p2
    let p4 := fun hu => cl341 hu a0
    let p5 := fun hu => cl352 hu a5
    let p6 := of_not_ne (fun hu => cl66 p4 hu p5)
    let p7 := fun hu => cl327 p6 hu
    let p8 := fun hu => cl379 hu a6
    let p9 := of_not_ne (fun hu => cl86 hu p7 p8)
    let p10 := fun hu => cl374 p9 hu
    let p11 := fun hu => cl213 hu p6
    let p12 := fun hu => cl441 hu p3 p0 a2 p10 p11
    let p13 := fun hu => cl247 hu a6
    let p14 := of_not_ne (fun hu => cl26 hu p12 p13)
    let p15 := fun hu => cl236 p14 hu
    let p16 := fun hu => cl263 hu a0
    let p17 := fun hu => cl336 p6 hu
    let p18 := fun hu => cl298 hu a5
    let p19 := fun hu => cl181 hu a6
    let p20 := fun hu => cl437 hu p16 a4 p17 p18 p19
    let p21 := of_not_ne (fun hu => cl74 p15 p20 hu)
    let p22 := fun hu => cl184 hu p21
    let p23 := fun hu => cl330 p6 hu
    let p24 := fun hu => cl432 hu a3 p22 p10 p23 p11 p13
    let p25 := of_not_ne (fun hu => cl138 hu p0 p24)
    let p26 := fun hu => cl371 hu p25
    let p27 := of_not_ne (fun hu => cl82 p26 hu p3)
    let p28 := fun hu => cl228 hu p27
    let p29 := fun hu => cl239 p14 hu
    let p30 := fun hu => cl191 hu a0
    let p31 := of_not_ne (fun hu => cl6 p30 hu p22)
    let p32 := fun hu => cl186 p31 hu
    let p33 := of_not_ne (fun hu => cl98 p29 p32 hu)
    let p34 := fun hu => cl232 hu p33
    let p35 := of_not_ne (fun hu => cl22 hu p28 p34)
    let p36 := fun hu => cl206 hu p35
    let p37 := fun hu => cl279 hu p27
    let p38 := of_not_ne (fun hu => cl42 a2 p37 hu)
    let p39 := fun hu => cl211 hu p38
    cl14 p36 p11 p39
  have cl443 : col 2 = 1 → col 10 ≠ 0 → col 25 ≠ 0 → col 37 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl431 hu a4 a5
    let p1 := fun hu => cl412 hu a5
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl347 hu p2
    let p4 := fun hu => cl352 hu a4
    let p5 := of_not_ne (fun hu => cl66 p3 hu p4)
    let p6 := fun hu => cl330 p5 hu
    let p7 := fun hu => cl213 hu p5
    let p8 := fun hu => cl204 a0 hu
    let p9 := fun hu => cl442 hu a0 a1 a2 a3 a4 a5
    let p10 := fun hu => cl342 p5 hu
    let p11 := of_not_ne (fun hu => cl146 p9 p10 hu)
    let p12 := fun hu => cl193 hu p11
    let p13 := fun hu => cl327 p5 hu
    let p14 := fun hu => cl379 hu a5
    let p15 := of_not_ne (fun hu => cl86 hu p13 p14)
    let p16 := fun hu => cl374 p15 hu
    let p17 := fun hu => cl247 hu a5
    let p18 := fun hu => cl432 hu a2 p12 p16 p6 p7 p17
    let p19 := of_not_ne (fun hu => cl138 hu p8 p18)
    let p20 := fun hu => cl371 hu p19
    let p21 := fun hu => cl198 a0 hu
    let p22 := of_not_ne (fun hu => cl102 a2 p21 hu)
    let p23 := fun hu => cl370 hu p22
    let p24 := of_not_ne (fun hu => cl82 p20 hu p23)
    let p25 := fun hu => cl279 hu p24
    let p26 := of_not_ne (fun hu => cl42 a1 p25 hu)
    let p27 := fun hu => cl211 hu p26
    let p28 := of_not_ne (fun hu => cl14 hu p7 p27)
    let p29 := fun hu => cl206 p28 hu
    let p30 := fun hu => cl228 hu p24
    let p31 := of_not_ne (fun hu => cl22 p29 p30 hu)
    let p32 := fun hu => cl235 p31 hu
    let p33 := of_not_ne (fun hu => cl110 hu p6 p32)
    let p34 := fun hu => cl188 hu p33
    let p35 := fun hu => cl441 hu p23 p8 a1 p16 p7
    let p36 := of_not_ne (fun hu => cl26 hu p35 p17)
    let p37 := fun hu => cl239 p36 hu
    let p38 := fun hu => cl232 p31 hu
    let p39 := of_not_ne (fun hu => cl98 p37 hu p38)
    let p40 := fun hu => cl186 hu p39
    cl6 p34 p40 p12
  have cl444 : col 2 = 0 → col 25 ≠ 0 → col 37 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl431 hu a3 a4
    let p1 := fun hu => cl412 hu a4
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl347 hu p2
    let p4 := fun hu => cl352 hu a3
    let p5 := of_not_ne (fun hu => cl66 p3 hu p4)
    let p6 := fun hu => cl327 p5 hu
    let p7 := fun hu => cl379 hu a4
    let p8 := of_not_ne (fun hu => cl86 hu p6 p7)
    let p9 := fun hu => cl374 p8 hu
    let p10 := fun hu => cl200 a0 hu
    let p11 := fun hu => cl333 p5 hu
    let p12 := of_not_ne (fun hu => cl114 p10 p11 hu)
    let p13 := fun hu => cl397 p12 hu
    let p14 := of_not_ne (fun hu => cl118 p9 hu p13)
    let p15 := fun hu => cl243 hu p14
    let p16 := fun hu => cl247 hu a4
    let p17 := of_not_ne (fun hu => cl26 hu p15 p16)
    let p18 := fun hu => cl236 p17 hu
    let p19 := fun hu => cl203 a0 hu
    let p20 := fun hu => cl399 p14 hu
    let p21 := of_not_ne (fun hu => cl138 p19 p20 hu)
    let p22 := fun hu => cl330 p5 hu
    let p23 := fun hu => cl213 hu p5
    let p24 := of_not_ne (fun hu => cl432 p21 a1 hu p9 p22 p23 p16)
    let p25 := fun hu => cl184 p24 hu
    let p26 := of_not_ne (fun hu => cl74 p18 hu p25)
    let p27 := fun hu => cl342 p5 hu
    let p28 := fun hu => cl193 p24 hu
    let p29 := of_not_ne (fun hu => cl146 hu p27 p28)
    let p30 := fun hu => cl263 hu p29
    let p31 := fun hu => cl336 p5 hu
    let p32 := fun hu => cl298 hu a3
    let p33 := fun hu => cl181 hu a4
    cl437 p26 p30 a2 p31 p32 p33
  have cl445 : col 2 = 1 → col 25 ≠ 0 → col 37 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl443 a0 hu a1 a2 a3 a4)
    let p1 := fun hu => cl281 p0 hu
    let p2 := fun hu => cl423 hu
    let p3 := fun hu => cl198 a0 hu
    let p4 := of_not_ne (fun hu => cl102 a1 p3 hu)
    let p5 := fun hu => cl391 p4 hu
    cl130 p1 p2 p5
  have cl446 : col 15 = 2 → col 35 ≠ 0 → col 7 ≠ 2 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl223 hu a0
    let p1 := of_not_ne (fun hu => cl18 hu a3 p0)
    let p2 := fun hu => cl215 p1 hu
    let p3 := fun hu => cl322 a0 hu
    let p4 := of_not_ne (fun hu => cl142 a1 hu p3)
    let p5 := fun hu => cl252 hu p4
    cl30 p2 p5 a2
  have cl447 : col 22 ≠ 0 → col 37 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl440 hu a1 a2 a3
    let p1 := fun hu => cl361 hu a2
    let p2 := of_not_ne (fun hu => cl70 p0 hu p1)
    let p3 := fun hu => cl354 p2 hu
    let p4 := of_not_ne (fun hu => cl90 a0 p3 hu)
    let p5 := fun hu => cl301 hu p4
    let p6 := fun hu => cl439 hu p5 a0
    let p7 := fun hu => cl444 hu p6 a1 a2 a3
    let p8 := fun hu => cl445 hu p6 a1 a2 a3
    let p9 := of_not_ne (fun hu => cl10 p7 p8 hu)
    let p10 := fun hu => cl431 hu a2 a3
    let p11 := fun hu => cl412 hu a3
    let p12 := of_not_ne (fun hu => cl158 hu p10 p11)
    let p13 := fun hu => cl347 hu p12
    let p14 := fun hu => cl352 hu a2
    let p15 := of_not_ne (fun hu => cl66 p13 hu p14)
    let p16 := fun hu => cl288 hu p15
    cl438 p9 p6 p5 p16
  have cl448 : col 37 ≠ 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl431 hu a1 a2
    let p1 := fun hu => cl412 hu a2
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl347 hu p2
    let p4 := fun hu => cl352 hu a1
    let p5 := of_not_ne (fun hu => cl66 p3 hu p4)
    let p6 := fun hu => cl339 p5 hu
    let p7 := fun hu => cl404 hu p2
    let p8 := fun hu => cl440 hu a0 a1 a2
    let p9 := fun hu => cl361 hu a1
    let p10 := of_not_ne (fun hu => cl70 p8 hu p9)
    let p11 := fun hu => cl225 hu p10
    let p12 := of_not_ne (fun hu => cl447 hu a0 a1 a2)
    let p13 := fun hu => cl314 hu p12
    let p14 := fun hu => cl419 hu
    let p15 := of_not_ne (fun hu => cl62 p13 p14 hu)
    let p16 := fun hu => cl223 hu p15
    let p17 := of_not_ne (fun hu => cl18 hu p11 p16)
    let p18 := fun hu => cl218 p17 hu
    let p19 := fun hu => cl298 hu a1
    let p20 := of_not_ne (fun hu => cl50 p18 hu p19)
    let p21 := fun hu => cl294 p20 hu
    let p22 := of_not_ne (fun hu => cl150 hu p21 a0)
    let p23 := fun hu => cl176 hu p22
    let p24 := fun hu => cl181 hu a2
    let p25 := of_not_ne (fun hu => cl2 p23 hu p24)
    let p26 := fun hu => cl174 p25 hu
    let p27 := of_not_ne (fun hu => cl122 p7 p26 hu)
    let p28 := fun hu => cl403 p27 hu
    let p29 := of_not_ne (fun hu => cl134 hu p6 p28)
    let p30 := fun hu => cl250 hu p27
    let p31 := of_not_ne (fun hu => cl446 p15 hu p30 p11)
    cl407 p29 p31
  have cl449 : col 35 = 0 → col 7 ≠ 2 → col 33 ≠ 1 → col 30 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl251 hu a0
    let p1 := of_not_ne (fun hu => cl30 p0 hu a1)
    let p2 := fun hu => cl249 p1 hu
    let p3 := fun hu => cl407 hu a0
    let p4 := of_not_ne (fun hu => cl134 p3 a2 hu)
    let p5 := fun hu => cl403 hu p4
    cl122 a3 p2 p5
  have cl450 : col 17 = 0 → col 8 ≠ 2 → col 29 ≠ 0 → col 16 = 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl333 a3 hu
    let p1 := fun hu => cl342 a3 hu
    let p2 := of_not_ne (fun hu => cl436 hu a0 a2 a3 a4)
    let p3 := fun hu => cl193 p2 hu
    let p4 := of_not_ne (fun hu => cl146 hu p1 p3)
    let p5 := fun hu => cl263 hu p4
    let p6 := of_not_ne (fun hu => cl34 p5 hu a1)
    let p7 := fun hu => cl258 p6 hu
    let p8 := fun hu => cl184 p2 hu
    let p9 := of_not_ne (fun hu => cl74 hu p7 p8)
    let p10 := fun hu => cl236 hu p9
    let p11 := of_not_ne (fun hu => cl26 p10 hu a4)
    let p12 := fun hu => cl243 p11 hu
    let p13 := of_not_ne (fun hu => cl118 a2 p12 hu)
    let p14 := fun hu => cl397 hu p13
    let p15 := of_not_ne (fun hu => cl114 hu p0 p14)
    let p16 := fun hu => cl200 hu p15
    let p17 := fun hu => cl240 p11 hu
    let p18 := fun hu => cl187 p2 hu
    let p19 := of_not_ne (fun hu => cl98 hu p17 p18)
    let p20 := fun hu => cl386 p19 hu
    let p21 := fun hu => cl400 p13 hu
    let p22 := of_not_ne (fun hu => cl138 p20 hu p21)
    let p23 := fun hu => cl204 hu p22
    let p24 := fun hu => cl356 a0 hu
    let p25 := fun hu => cl345 a3 hu
    let p26 := of_not_ne (fun hu => cl154 p24 p25 hu)
    let p27 := fun hu => cl307 hu p26
    let p28 := fun hu => cl353 a0 hu
    let p29 := fun hu => cl439 hu p27 p28
    let p30 := fun hu => cl288 hu a3
    let p31 := fun hu => cl438 hu p29 p27 p30
    cl10 p16 p23 p31
  have cl451 : col 2 = 0 → col 25 ≠ 0 → col 8 ≠ 2 → col 29 ≠ 0 → col 36 ≠ 1 → col 28 ≠ 1 → col 27 ≠ 1 → col 3 ≠ 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl203 a0 hu
    let p1 := fun hu => cl200 a0 hu
    let p2 := of_not_ne (fun hu => cl114 p1 a5 hu)
    let p3 := fun hu => cl397 p2 hu
    let p4 := of_not_ne (fun hu => cl118 a3 hu p3)
    let p5 := fun hu => cl399 p4 hu
    let p6 := of_not_ne (fun hu => cl138 p0 p5 hu)
    let p7 := of_not_ne (fun hu => cl432 p6 a1 hu a3 a6 a7 a8)
    let p8 := fun hu => cl193 p7 hu
    let p9 := of_not_ne (fun hu => cl146 hu a4 p8)
    let p10 := fun hu => cl263 hu p9
    let p11 := fun hu => cl243 hu p4
    let p12 := of_not_ne (fun hu => cl26 hu p11 a8)
    let p13 := fun hu => cl236 p12 hu
    let p14 := fun hu => cl184 p7 hu
    let p15 := of_not_ne (fun hu => cl74 p13 hu p14)
    let p16 := fun hu => cl258 hu p15
    cl34 p10 p16 a2
  have cl452 : col 1 = 2 → col 18 ≠ 0 → col 8 ≠ 2 → col 36 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl193 a0 hu
    let p1 := of_not_ne (fun hu => cl146 hu a3 p0)
    let p2 := fun hu => cl263 hu p1
    let p3 := fun hu => cl184 a0 hu
    let p4 := of_not_ne (fun hu => cl74 a1 hu p3)
    let p5 := fun hu => cl258 hu p4
    cl34 p2 p5 a2
  have cl453 : col 40 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl431 hu a0 a1
    let p1 := fun hu => cl412 hu a1
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl347 hu p2
    let p4 := fun hu => cl352 hu a0
    let p5 := of_not_ne (fun hu => cl66 p3 hu p4)
    let p6 := fun hu => cl330 p5 hu
    let p7 := fun hu => cl213 hu p5
    let p8 := fun hu => cl423 hu
    let p9 := fun hu => cl419 hu
    let p10 := of_not_ne (fun hu => cl448 hu a0 a1)
    let p11 := fun hu => cl256 hu p10
    let p12 := fun hu => cl339 p5 hu
    let p13 := fun hu => cl404 hu p2
    let p14 := fun hu => cl449 hu p11 p12 p13
    let p15 := fun hu => cl268 hu p10
    let p16 := fun hu => cl327 p5 hu
    let p17 := fun hu => cl379 hu a1
    let p18 := of_not_ne (fun hu => cl86 hu p16 p17)
    let p19 := fun hu => cl374 p18 hu
    let p20 := fun hu => cl247 hu a1
    let p21 := fun hu => cl450 hu p15 p19 p5 p20
    let p22 := fun hu => cl361 hu a0
    let p23 := of_not_ne (fun hu => cl70 p21 hu p22)
    let p24 := fun hu => cl225 hu p23
    let p25 := fun hu => cl446 hu p14 p11 p24
    let p26 := of_not_ne (fun hu => cl62 hu p9 p25)
    let p27 := fun hu => cl314 p26 hu
    let p28 := fun hu => cl354 p23 hu
    let p29 := of_not_ne (fun hu => cl90 p27 p28 hu)
    let p30 := fun hu => cl382 p29 hu
    let p31 := of_not_ne (fun hu => cl130 hu p8 p30)
    let p32 := fun hu => cl281 hu p31
    let p33 := fun hu => cl301 hu p29
    let p34 := fun hu => cl439 hu p33 p27
    let p35 := fun hu => cl342 p5 hu
    let p36 := fun hu => cl333 p5 hu
    let p37 := fun hu => cl451 hu p34 p15 p19 p35 p36 p6 p7 p20
    let p38 := fun hu => cl288 hu p5
    let p39 := fun hu => cl438 hu p34 p33 p38
    let p40 := of_not_ne (fun hu => cl10 p37 hu p39)
    let p41 := fun hu => cl204 p40 hu
    let p42 := fun hu => cl198 p40 hu
    let p43 := of_not_ne (fun hu => cl102 p34 p42 hu)
    let p44 := fun hu => cl370 hu p43
    let p45 := fun hu => cl441 hu p44 p41 p32 p19 p7
    let p46 := of_not_ne (fun hu => cl26 hu p45 p20)
    let p47 := fun hu => cl236 p46 hu
    let p48 := fun hu => cl452 hu p47 p15 p35
    let p49 := fun hu => cl432 hu p34 p48 p19 p6 p7 p20
    let p50 := of_not_ne (fun hu => cl138 hu p41 p49)
    let p51 := fun hu => cl371 hu p50
    let p52 := of_not_ne (fun hu => cl82 p51 hu p44)
    let p53 := fun hu => cl279 hu p52
    let p54 := of_not_ne (fun hu => cl42 p32 p53 hu)
    let p55 := fun hu => cl211 hu p54
    let p56 := of_not_ne (fun hu => cl14 hu p7 p55)
    let p57 := fun hu => cl206 p56 hu
    let p58 := fun hu => cl228 hu p52
    let p59 := of_not_ne (fun hu => cl22 p57 p58 hu)
    let p60 := fun hu => cl235 p59 hu
    let p61 := of_not_ne (fun hu => cl110 hu p6 p60)
    let p62 := fun hu => cl188 hu p61
    let p63 := fun hu => cl239 p46 hu
    let p64 := fun hu => cl232 p59 hu
    let p65 := of_not_ne (fun hu => cl98 p63 hu p64)
    let p66 := fun hu => cl186 hu p65
    cl6 p62 p66 p48
  have cl454 : col 16 = 1 → col 37 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl330 a0 hu
    let p1 := fun hu => cl213 hu a0
    let p2 := fun hu => cl423 hu
    let p3 := fun hu => cl419 hu
    let p4 := fun hu => cl256 hu a1
    let p5 := fun hu => cl339 a0 hu
    let p6 := fun hu => cl348 a0 hu
    let p7 := fun hu => cl412 hu a2
    let p8 := of_not_ne (fun hu => cl158 hu p6 p7)
    let p9 := fun hu => cl404 hu p8
    let p10 := fun hu => cl449 hu p4 p5 p9
    let p11 := fun hu => cl351 a0 hu
    let p12 := fun hu => cl453 hu a2
    let p13 := of_not_ne (fun hu => cl162 hu p11 p12)
    let p14 := fun hu => cl296 hu p13
    let p15 := fun hu => cl295 hu a1
    let p16 := of_not_ne (fun hu => cl50 p14 hu p15)
    let p17 := fun hu => cl219 hu p16
    let p18 := fun hu => cl446 hu p10 p4 p17
    let p19 := of_not_ne (fun hu => cl62 hu p3 p18)
    let p20 := fun hu => cl314 p19 hu
    let p21 := fun hu => cl359 hu p13
    let p22 := fun hu => cl221 hu p19
    let p23 := of_not_ne (fun hu => cl18 p22 p17 hu)
    let p24 := fun hu => cl226 p23 hu
    let p25 := of_not_ne (fun hu => cl70 p21 hu p24)
    let p26 := fun hu => cl354 p25 hu
    let p27 := of_not_ne (fun hu => cl90 p20 p26 hu)
    let p28 := fun hu => cl382 p27 hu
    let p29 := of_not_ne (fun hu => cl130 hu p2 p28)
    let p30 := fun hu => cl281 hu p29
    let p31 := fun hu => cl301 hu p27
    let p32 := fun hu => cl439 hu p31 p20
    let p33 := fun hu => cl268 hu a1
    let p34 := fun hu => cl327 a0 hu
    let p35 := fun hu => cl379 hu a2
    let p36 := of_not_ne (fun hu => cl86 hu p34 p35)
    let p37 := fun hu => cl374 p36 hu
    let p38 := fun hu => cl342 a0 hu
    let p39 := fun hu => cl333 a0 hu
    let p40 := fun hu => cl247 hu a2
    let p41 := fun hu => cl451 hu p32 p33 p37 p38 p39 p0 p1 p40
    let p42 := fun hu => cl288 hu a0
    let p43 := fun hu => cl438 hu p32 p31 p42
    let p44 := of_not_ne (fun hu => cl10 p41 hu p43)
    let p45 := fun hu => cl204 p44 hu
    let p46 := fun hu => cl198 p44 hu
    let p47 := of_not_ne (fun hu => cl102 p32 p46 hu)
    let p48 := fun hu => cl370 hu p47
    let p49 := fun hu => cl441 hu p48 p45 p30 p37 p1
    let p50 := of_not_ne (fun hu => cl26 hu p49 p40)
    let p51 := fun hu => cl236 p50 hu
    let p52 := fun hu => cl452 hu p51 p33 p38
    let p53 := fun hu => cl432 hu p32 p52 p37 p0 p1 p40
    let p54 := of_not_ne (fun hu => cl138 hu p45 p53)
    let p55 := fun hu => cl371 hu p54
    let p56 := of_not_ne (fun hu => cl82 p55 hu p48)
    let p57 := fun hu => cl279 hu p56
    let p58 := of_not_ne (fun hu => cl42 p30 p57 hu)
    let p59 := fun hu => cl211 hu p58
    let p60 := of_not_ne (fun hu => cl14 hu p1 p59)
    let p61 := fun hu => cl206 p60 hu
    let p62 := fun hu => cl228 hu p56
    let p63 := of_not_ne (fun hu => cl22 p61 p62 hu)
    let p64 := fun hu => cl235 p63 hu
    let p65 := of_not_ne (fun hu => cl110 hu p0 p64)
    let p66 := fun hu => cl188 hu p65
    let p67 := fun hu => cl239 p50 hu
    let p68 := fun hu => cl232 p63 hu
    let p69 := of_not_ne (fun hu => cl98 p67 hu p68)
    let p70 := fun hu => cl186 hu p69
    cl6 p66 p70 p52
  have cl455 : col 5 = 2 → col 27 ≠ 1 → col 24 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl235 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu a1 p0)
    let p2 := fun hu => cl188 hu p1
    let p3 := fun hu => cl232 a0 hu
    let p4 := of_not_ne (fun hu => cl98 a2 hu p3)
    let p5 := fun hu => cl186 hu p4
    cl6 p2 p5 a3
  have cl456 : col 16 = 0 → col 37 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl256 hu a1
    let p1 := fun hu => cl323 a0 hu
    let p2 := fun hu => cl420 hu
    let p3 := of_not_ne (fun hu => cl78 p1 p2 hu)
    let p4 := fun hu => cl367 p3 hu
    let p5 := fun hu => cl338 a0 hu
    let p6 := fun hu => cl347 a0 hu
    let p7 := fun hu => cl412 hu a2
    let p8 := of_not_ne (fun hu => cl158 p6 hu p7)
    let p9 := fun hu => cl405 hu p8
    let p10 := of_not_ne (fun hu => cl430 p0 hu p4 p5 p9)
    let p11 := fun hu => cl350 a0 hu
    let p12 := fun hu => cl453 hu a2
    let p13 := of_not_ne (fun hu => cl162 p11 hu p12)
    let p14 := fun hu => cl297 hu p13
    let p15 := fun hu => cl295 hu a1
    let p16 := of_not_ne (fun hu => cl50 hu p14 p15)
    cl218 p10 p16
  have cl457 : col 13 ≠ 2 → col 20 ≠ 1 → col 13 ≠ 0 → col 34 ≠ 2 → col 25 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl54 a2 hu a0)
    let p1 := fun hu => cl303 p0 hu
    let p2 := of_not_ne (fun hu => cl102 a4 p1 hu)
    let p3 := fun hu => cl370 hu p2
    let p4 := of_not_ne (fun hu => cl82 hu a1 p3)
    let p5 := fun hu => cl371 p4 hu
    let p6 := fun hu => cl285 hu p0
    let p7 := of_not_ne (fun hu => cl46 hu p6 a5)
    let p8 := fun hu => cl194 hu p7
    let p9 := fun hu => cl438 hu a4 a0 p6
    let p10 := of_not_ne (fun hu => cl10 p8 hu p9)
    let p11 := fun hu => cl204 p10 hu
    cl138 p5 p11 a3
  have cl458 : col 36 = 0 → col 24 ≠ 0 → col 1 ≠ 2 → col 34 ≠ 2 → col 25 ≠ 0 → col 35 ≠ 0 → col 38 ≠ 2 → col 31 ≠ 2 → col 27 ≠ 2 → col 11 ≠ 2 → col 12 ≠ 2 → col 8 ≠ 2 → col 7 ≠ 2 → col 40 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let p0 := fun hu => cl419 hu
    let p1 := fun hu => cl263 hu a0
    let p2 := of_not_ne (fun hu => cl34 p1 hu a11)
    let p3 := fun hu => cl261 p2 hu
    let p4 := of_not_ne (fun hu => cl126 hu p3 a7)
    let p5 := fun hu => cl290 hu p4
    let p6 := of_not_ne (fun hu => cl50 p5 hu a10)
    let p7 := fun hu => cl219 hu p6
    let p8 := fun hu => cl446 hu a5 a12 p7
    let p9 := of_not_ne (fun hu => cl62 hu p0 p8)
    let p10 := fun hu => cl314 p9 hu
    let p11 := fun hu => cl297 p6 hu
    let p12 := of_not_ne (fun hu => cl162 hu p11 a13)
    let p13 := fun hu => cl359 hu p12
    let p14 := fun hu => cl221 hu p9
    let p15 := of_not_ne (fun hu => cl18 p14 p7 hu)
    let p16 := fun hu => cl226 p15 hu
    let p17 := of_not_ne (fun hu => cl70 p13 hu p16)
    let p18 := fun hu => cl354 p17 hu
    let p19 := of_not_ne (fun hu => cl90 p10 p18 hu)
    let p20 := fun hu => cl301 hu p19
    let p21 := fun hu => cl191 hu a0
    let p22 := of_not_ne (fun hu => cl6 p21 hu a2)
    let p23 := fun hu => cl189 p22 hu
    let p24 := of_not_ne (fun hu => cl110 hu p23 a8)
    let p25 := fun hu => cl233 hu p24
    let p26 := fun hu => cl455 hu p23 a1 a2
    let p27 := of_not_ne (fun hu => cl22 p25 hu p26)
    let p28 := fun hu => cl228 p27 hu
    let p29 := fun hu => cl357 p17 hu
    let p30 := of_not_ne (fun hu => cl154 hu p29 a6)
    let p31 := fun hu => cl305 hu p30
    cl457 p20 p28 p31 a3 a4 a9
  have cl459 : col 20 = 1 → col 2 ≠ 1 → col 34 ≠ 2 → col 25 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl372 a0 hu
    let p1 := of_not_ne (fun hu => cl138 hu p0 a2)
    let p2 := fun hu => cl203 hu p1
    let p3 := fun hu => cl369 a0 hu
    let p4 := of_not_ne (fun hu => cl102 a3 p3 hu)
    let p5 := fun hu => cl199 hu p4
    cl10 p2 a1 p5
  have cl460 : col 5 = 0 → col 20 ≠ 1 → col 16 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl274 hu a2
    let p2 := of_not_ne (fun hu => cl38 hu p0 p1)
    let p3 := fun hu => cl269 p2 hu
    let p4 := fun hu => cl206 hu a0
    let p5 := fun hu => cl214 hu a2
    let p6 := of_not_ne (fun hu => cl14 p4 hu p5)
    let p7 := fun hu => cl210 p6 hu
    let p8 := fun hu => cl227 a0 hu
    let p9 := of_not_ne (fun hu => cl82 p8 a1 hu)
    let p10 := fun hu => cl280 hu p9
    cl42 p3 p7 p10
  have cl461 : col 20 ≠ 1 → col 5 ≠ 1 → col 24 ≠ 0 → col 34 ≠ 2 → col 16 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl460 hu a0 a4
    let p1 := of_not_ne (fun hu => cl22 p0 a1 hu)
    let p2 := fun hu => cl229 p1 hu
    let p3 := of_not_ne (fun hu => cl82 hu a0 p2)
    let p4 := fun hu => cl371 p3 hu
    let p5 := fun hu => cl232 p1 hu
    let p6 := of_not_ne (fun hu => cl98 a2 hu p5)
    let p7 := fun hu => cl387 p6 hu
    cl138 p4 p7 a3
  have cl462 : col 13 = 1 → col 22 ≠ 0 → col 17 ≠ 1 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl306 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu p0 a3)
    let p2 := fun hu => cl356 hu p1
    let p3 := fun hu => cl300 a0 hu
    let p4 := of_not_ne (fun hu => cl90 a1 p3 hu)
    let p5 := fun hu => cl355 hu p4
    cl70 p2 a2 p5
  have cl463 : col 24 ≠ 0 → col 1 ≠ 2 → col 34 ≠ 2 → col 25 ≠ 0 → col 16 = 2 → col 12 ≠ 2 → col 8 ≠ 2 → col 7 ≠ 2 → col 40 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl325 a4 hu
    let p2 := of_not_ne (fun hu => cl78 hu p0 p1)
    let p3 := fun hu => cl365 p2 hu
    let p4 := fun hu => cl346 a4 hu
    let p5 := fun hu => cl337 a4 hu
    let p6 := fun hu => cl331 a4 hu
    let p7 := fun hu => cl289 hu a4
    let p8 := fun hu => cl458 hu a0 a1 a2 a3 p3 p4 p5 p6 p7 a5 a6 a7 a8
    let p9 := fun hu => cl343 a4 hu
    let p10 := of_not_ne (fun hu => cl146 p8 hu p9)
    let p11 := fun hu => cl192 hu p10
    let p12 := of_not_ne (fun hu => cl6 hu p11 a1)
    let p13 := fun hu => cl188 p12 hu
    let p14 := of_not_ne (fun hu => cl110 p13 hu p6)
    let p15 := fun hu => cl234 hu p14
    let p16 := of_not_ne (fun hu => cl461 hu p15 a0 a2 a4)
    let p17 := of_not_ne (fun hu => cl459 p16 hu a2 a3)
    let p18 := fun hu => cl195 p17 hu
    let p19 := of_not_ne (fun hu => cl46 hu p18 p7)
    let p20 := fun hu => cl284 p19 hu
    let p21 := fun hu => cl423 hu
    let p22 := fun hu => cl417 hu
    let p23 := fun hu => cl274 hu a4
    let p24 := of_not_ne (fun hu => cl38 hu p22 p23)
    let p25 := fun hu => cl269 p24 hu
    let p26 := fun hu => cl279 hu p16
    let p27 := of_not_ne (fun hu => cl42 p25 p26 hu)
    let p28 := fun hu => cl283 p27 hu
    let p29 := of_not_ne (fun hu => cl130 hu p21 p28)
    let p30 := fun hu => cl380 hu p29
    let p31 := fun hu => cl264 hu p10
    let p32 := of_not_ne (fun hu => cl34 hu p31 a6)
    let p33 := fun hu => cl260 p32 hu
    let p34 := of_not_ne (fun hu => cl126 p33 hu p5)
    let p35 := fun hu => cl291 hu p34
    let p36 := of_not_ne (fun hu => cl50 hu p35 a5)
    let p37 := fun hu => cl296 p36 hu
    let p38 := of_not_ne (fun hu => cl162 p37 hu a8)
    let p39 := fun hu => cl360 hu p38
    let p40 := fun hu => cl462 hu p30 p39 p4
    let p41 := fun hu => cl369 p16 hu
    let p42 := of_not_ne (fun hu => cl102 a3 p41 hu)
    let p43 := fun hu => cl304 hu p42
    cl54 p20 p40 p43
  have cl464 : col 1 ≠ 2 → col 34 ≠ 2 → col 25 ≠ 0 → col 16 = 2 → col 12 ≠ 2 → col 8 ≠ 2 → col 7 ≠ 2 → col 40 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl419 hu
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl325 a3 hu
    let p3 := of_not_ne (fun hu => cl78 hu p1 p2)
    let p4 := fun hu => cl365 p3 hu
    let p5 := of_not_ne (fun hu => cl463 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p6 := fun hu => cl185 hu p5
    let p7 := of_not_ne (fun hu => cl6 p6 hu a0)
    let p8 := fun hu => cl192 p7 hu
    let p9 := fun hu => cl343 a3 hu
    let p10 := of_not_ne (fun hu => cl146 hu p8 p9)
    let p11 := fun hu => cl263 hu p10
    let p12 := of_not_ne (fun hu => cl34 p11 hu a5)
    let p13 := fun hu => cl261 p12 hu
    let p14 := fun hu => cl337 a3 hu
    let p15 := of_not_ne (fun hu => cl126 hu p13 p14)
    let p16 := fun hu => cl290 hu p15
    let p17 := of_not_ne (fun hu => cl50 p16 hu a4)
    let p18 := fun hu => cl219 hu p17
    let p19 := fun hu => cl446 hu p4 a6 p18
    let p20 := of_not_ne (fun hu => cl62 hu p0 p19)
    let p21 := fun hu => cl314 p20 hu
    let p22 := fun hu => cl297 p17 hu
    let p23 := of_not_ne (fun hu => cl162 hu p22 a7)
    let p24 := fun hu => cl359 hu p23
    let p25 := fun hu => cl221 hu p20
    let p26 := of_not_ne (fun hu => cl18 p25 p18 hu)
    let p27 := fun hu => cl226 p26 hu
    let p28 := of_not_ne (fun hu => cl70 p24 hu p27)
    let p29 := fun hu => cl354 p28 hu
    let p30 := of_not_ne (fun hu => cl90 p21 p29 hu)
    let p31 := fun hu => cl301 hu p30
    let p32 := fun hu => cl386 p5 hu
    let p33 := of_not_ne (fun hu => cl138 p32 hu a1)
    let p34 := fun hu => cl372 hu p33
    let p35 := fun hu => cl357 p28 hu
    let p36 := fun hu => cl346 a3 hu
    let p37 := of_not_ne (fun hu => cl154 hu p35 p36)
    let p38 := fun hu => cl305 hu p37
    let p39 := fun hu => cl289 hu a3
    cl457 p31 p34 p38 a1 a2 p39
  have cl465 : col 13 ≠ 0 → col 13 ≠ 2 → col 34 ≠ 2 → col 25 ≠ 0 → col 37 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl54 a0 hu a1)
    let p1 := fun hu => cl423 hu
    let p2 := fun hu => cl303 p0 hu
    let p3 := of_not_ne (fun hu => cl102 a3 p2 hu)
    let p4 := fun hu => cl391 p3 hu
    let p5 := of_not_ne (fun hu => cl130 hu p1 p4)
    let p6 := fun hu => cl380 hu p5
    let p7 := fun hu => cl456 hu a4 a5
    let p8 := fun hu => cl454 hu a4 a5
    let p9 := of_not_ne (fun hu => cl66 p7 p8 hu)
    let p10 := fun hu => cl346 p9 hu
    let p11 := of_not_ne (fun hu => cl462 p0 p6 hu p10)
    let p12 := fun hu => cl360 p11 hu
    let p13 := fun hu => cl453 hu a5
    let p14 := of_not_ne (fun hu => cl162 hu p12 p13)
    let p15 := fun hu => cl296 hu p14
    let p16 := fun hu => cl295 hu a4
    let p17 := of_not_ne (fun hu => cl50 p15 hu p16)
    let p18 := fun hu => cl291 p17 hu
    let p19 := fun hu => cl337 p9 hu
    let p20 := of_not_ne (fun hu => cl126 hu p18 p19)
    let p21 := fun hu => cl260 hu p20
    let p22 := fun hu => cl289 hu p9
    let p23 := of_not_ne (fun hu => cl457 a1 hu a0 a2 a3 p22)
    let p24 := of_not_ne (fun hu => cl459 p23 hu a2 a3)
    let p25 := fun hu => cl204 p24 hu
    let p26 := of_not_ne (fun hu => cl138 hu p25 a2)
    let p27 := fun hu => cl386 hu p26
    let p28 := fun hu => cl268 hu a4
    let p29 := fun hu => cl256 hu a4
    let p30 := of_not_ne (fun hu => cl464 hu a2 a3 p9 p16 p28 p29 p13)
    let p31 := fun hu => cl187 p30 hu
    let p32 := of_not_ne (fun hu => cl98 p27 hu p31)
    let p33 := fun hu => cl240 hu p32
    let p34 := fun hu => cl247 hu a5
    let p35 := of_not_ne (fun hu => cl26 hu p33 p34)
    let p36 := fun hu => cl236 p35 hu
    let p37 := fun hu => cl184 p30 hu
    let p38 := of_not_ne (fun hu => cl74 p36 hu p37)
    let p39 := fun hu => cl258 hu p38
    cl34 p21 p39 p28
  have cl466 : col 40 = 0 → col 17 ≠ 1 → col 35 ≠ 0 → col 12 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl296 hu a0
    let p1 := of_not_ne (fun hu => cl50 p0 hu a3)
    let p2 := fun hu => cl219 hu p1
    let p3 := fun hu => cl359 hu a0
    let p4 := of_not_ne (fun hu => cl70 p3 a1 hu)
    let p5 := fun hu => cl226 hu p4
    let p6 := of_not_ne (fun hu => cl18 hu p2 p5)
    let p7 := fun hu => cl419 hu
    let p8 := fun hu => cl446 hu a2 a4 p2
    let p9 := of_not_ne (fun hu => cl62 hu p7 p8)
    cl221 p6 p9
  have cl467 : col 13 = 0 → col 34 ≠ 2 → col 25 ≠ 0 → col 37 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl284 hu a0
    let p1 := fun hu => cl456 hu a3 a4
    let p2 := fun hu => cl454 hu a3 a4
    let p3 := of_not_ne (fun hu => cl66 p1 p2 hu)
    let p4 := fun hu => cl289 hu p3
    let p5 := of_not_ne (fun hu => cl46 p0 hu p4)
    let p6 := fun hu => cl195 hu p5
    let p7 := fun hu => cl459 hu p6 a1 a2
    let p8 := fun hu => cl305 a0 hu
    let p9 := fun hu => cl346 p3 hu
    let p10 := of_not_ne (fun hu => cl154 p8 hu p9)
    let p11 := fun hu => cl357 hu p10
    let p12 := fun hu => cl420 hu
    let p13 := fun hu => cl325 p3 hu
    let p14 := of_not_ne (fun hu => cl78 hu p12 p13)
    let p15 := fun hu => cl365 p14 hu
    let p16 := fun hu => cl295 hu a3
    let p17 := fun hu => cl256 hu a3
    let p18 := fun hu => cl466 hu p11 p15 p16 p17
    let p19 := fun hu => cl453 hu a4
    let p20 := of_not_ne (fun hu => cl162 p18 hu p19)
    let p21 := fun hu => cl297 hu p20
    let p22 := of_not_ne (fun hu => cl50 hu p21 p16)
    let p23 := fun hu => cl290 p22 hu
    let p24 := fun hu => cl337 p3 hu
    let p25 := of_not_ne (fun hu => cl126 p23 hu p24)
    let p26 := fun hu => cl261 hu p25
    let p27 := fun hu => cl268 hu a3
    let p28 := of_not_ne (fun hu => cl34 hu p26 p27)
    let p29 := fun hu => cl257 p28 hu
    let p30 := of_not_ne (fun hu => cl464 hu a1 a2 p3 p16 p27 p17 p19)
    let p31 := fun hu => cl184 p30 hu
    let p32 := of_not_ne (fun hu => cl74 p29 hu p31)
    let p33 := fun hu => cl237 hu p32
    let p34 := fun hu => cl247 hu a4
    let p35 := of_not_ne (fun hu => cl26 hu p33 p34)
    let p36 := fun hu => cl239 p35 hu
    let p37 := of_not_ne (fun hu => cl461 p7 hu p36 a1 p3)
    let p38 := fun hu => cl187 p30 hu
    let p39 := of_not_ne (fun hu => cl98 p36 hu p38)
    cl231 p37 p39
  have cl468 : col 24 ≠ 0 → col 20 ≠ 1 → col 24 ≠ 2 → col 34 ≠ 2 → col 16 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl98 a0 hu a2)
    let p1 := fun hu => cl231 hu p0
    cl461 a1 p1 a0 a3 a4
  have cl469 : col 34 ≠ 2 → col 25 ≠ 0 → col 37 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl467 hu a0 a1 a2 a3
    let p1 := of_not_ne (fun hu => cl465 p0 hu a0 a1 a2 a3)
    let p2 := fun hu => cl304 p1 hu
    let p3 := of_not_ne (fun hu => cl102 a1 hu p2)
    let p4 := fun hu => cl369 hu p3
    let p5 := fun hu => cl456 hu a2 a3
    let p6 := fun hu => cl454 hu a2 a3
    let p7 := of_not_ne (fun hu => cl66 p5 p6 hu)
    let p8 := fun hu => cl295 hu a2
    let p9 := fun hu => cl268 hu a2
    let p10 := fun hu => cl256 hu a2
    let p11 := fun hu => cl453 hu a3
    let p12 := of_not_ne (fun hu => cl464 hu a0 a1 p7 p8 p9 p10 p11)
    let p13 := fun hu => cl187 p12 hu
    let p14 := of_not_ne (fun hu => cl468 hu p4 p13 a0 p7)
    let p15 := fun hu => cl239 hu p14
    let p16 := fun hu => cl247 hu a3
    let p17 := of_not_ne (fun hu => cl26 p15 hu p16)
    let p18 := fun hu => cl237 p17 hu
    let p19 := fun hu => cl184 p12 hu
    let p20 := of_not_ne (fun hu => cl74 hu p18 p19)
    let p21 := fun hu => cl257 hu p20
    let p22 := of_not_ne (fun hu => cl34 p21 hu p9)
    let p23 := fun hu => cl261 p22 hu
    let p24 := fun hu => cl337 p7 hu
    let p25 := of_not_ne (fun hu => cl126 hu p23 p24)
    let p26 := fun hu => cl290 hu p25
    let p27 := of_not_ne (fun hu => cl50 p26 hu p8)
    let p28 := fun hu => cl297 p27 hu
    let p29 := of_not_ne (fun hu => cl162 hu p28 p11)
    let p30 := fun hu => cl420 hu
    let p31 := fun hu => cl325 p7 hu
    let p32 := of_not_ne (fun hu => cl78 hu p30 p31)
    let p33 := fun hu => cl365 p32 hu
    let p34 := of_not_ne (fun hu => cl466 p29 hu p33 p8 p10)
    let p35 := fun hu => cl419 hu
    let p36 := fun hu => cl219 hu p27
    let p37 := fun hu => cl446 hu p33 p10 p36
    let p38 := of_not_ne (fun hu => cl62 hu p35 p37)
    let p39 := fun hu => cl314 p38 hu
    let p40 := fun hu => cl301 p1 hu
    let p41 := of_not_ne (fun hu => cl90 p39 hu p40)
    cl354 p34 p41
  have cl470 : col 12 = 1 → col 13 ≠ 1 → col 35 ≠ 0 → col 38 ≠ 2 → col 12 ≠ 2 → col 7 ≠ 2 → col 40 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl297 a0 hu
    let p1 := of_not_ne (fun hu => cl162 hu p0 a6)
    let p2 := of_not_ne (fun hu => cl466 p1 hu a2 a4 a5)
    let p3 := fun hu => cl357 p2 hu
    let p4 := of_not_ne (fun hu => cl154 hu p3 a3)
    let p5 := fun hu => cl305 hu p4
    let p6 := fun hu => cl419 hu
    let p7 := fun hu => cl219 hu a0
    let p8 := fun hu => cl446 hu a2 a5 p7
    let p9 := of_not_ne (fun hu => cl62 hu p6 p8)
    let p10 := fun hu => cl314 p9 hu
    let p11 := fun hu => cl354 p2 hu
    let p12 := of_not_ne (fun hu => cl90 p10 p11 hu)
    let p13 := fun hu => cl301 hu p12
    cl54 p5 a1 p13
  have cl471 : col 24 = 0 → col 34 = 2 → col 37 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl185 hu a0
    let p1 := fun hu => cl239 hu a0
    let p2 := fun hu => cl247 hu a3
    let p3 := of_not_ne (fun hu => cl26 p1 hu p2)
    let p4 := fun hu => cl243 p3 hu
    let p5 := fun hu => cl400 hu a1
    let p6 := of_not_ne (fun hu => cl118 hu p4 p5)
    let p7 := fun hu => cl395 hu p6
    let p8 := fun hu => cl456 hu a2 a3
    let p9 := fun hu => cl454 hu a2 a3
    let p10 := of_not_ne (fun hu => cl66 p8 p9 hu)
    let p11 := fun hu => cl334 p10 hu
    let p12 := of_not_ne (fun hu => cl114 p7 hu p11)
    let p13 := fun hu => cl201 hu p12
    let p14 := fun hu => cl205 hu a1
    let p15 := of_not_ne (fun hu => cl10 hu p13 p14)
    let p16 := fun hu => cl194 p15 hu
    let p17 := fun hu => cl289 hu p10
    let p18 := of_not_ne (fun hu => cl46 p16 hu p17)
    let p19 := fun hu => cl285 p18 hu
    let p20 := fun hu => cl420 hu
    let p21 := fun hu => cl325 p10 hu
    let p22 := of_not_ne (fun hu => cl78 hu p20 p21)
    let p23 := fun hu => cl365 p22 hu
    let p24 := fun hu => cl346 p10 hu
    let p25 := fun hu => cl295 hu a2
    let p26 := fun hu => cl256 hu a2
    let p27 := fun hu => cl453 hu a3
    let p28 := fun hu => cl470 hu p19 p23 p24 p25 p26 p27
    let p29 := of_not_ne (fun hu => cl50 hu p28 p25)
    let p30 := fun hu => cl290 p29 hu
    let p31 := fun hu => cl337 p10 hu
    let p32 := of_not_ne (fun hu => cl126 p30 hu p31)
    let p33 := fun hu => cl261 hu p32
    let p34 := fun hu => cl268 hu a2
    let p35 := of_not_ne (fun hu => cl34 hu p33 p34)
    let p36 := fun hu => cl263 p35 hu
    let p37 := fun hu => cl343 p10 hu
    let p38 := of_not_ne (fun hu => cl146 p36 hu p37)
    let p39 := fun hu => cl192 hu p38
    let p40 := fun hu => cl257 p35 hu
    let p41 := fun hu => cl237 p3 hu
    let p42 := of_not_ne (fun hu => cl74 p40 p41 hu)
    let p43 := fun hu => cl184 hu p42
    cl6 p0 p39 p43
  have cl472 : col 25 ≠ 0 → col 37 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl469 hu a0 a1 a2)
    let p1 := fun hu => cl471 hu p0 a1 a2
    let p2 := fun hu => cl388 hu p0
    let p3 := of_not_ne (fun hu => cl98 p1 hu p2)
    let p4 := fun hu => cl186 hu p3
    let p5 := fun hu => cl240 hu p3
    let p6 := fun hu => cl247 hu a2
    let p7 := of_not_ne (fun hu => cl26 hu p5 p6)
    let p8 := fun hu => cl236 p7 hu
    let p9 := fun hu => cl268 hu a1
    let p10 := fun hu => cl242 p7 hu
    let p11 := fun hu => cl400 hu p0
    let p12 := of_not_ne (fun hu => cl118 p10 hu p11)
    let p13 := fun hu => cl396 hu p12
    let p14 := fun hu => cl456 hu a1 a2
    let p15 := fun hu => cl454 hu a1 a2
    let p16 := of_not_ne (fun hu => cl66 p14 p15 hu)
    let p17 := fun hu => cl334 p16 hu
    let p18 := of_not_ne (fun hu => cl114 hu p13 p17)
    let p19 := fun hu => cl200 hu p18
    let p20 := fun hu => cl205 hu p0
    let p21 := of_not_ne (fun hu => cl10 p19 hu p20)
    let p22 := fun hu => cl195 p21 hu
    let p23 := fun hu => cl289 hu p16
    let p24 := of_not_ne (fun hu => cl46 hu p22 p23)
    let p25 := fun hu => cl284 p24 hu
    let p26 := fun hu => cl198 p21 hu
    let p27 := of_not_ne (fun hu => cl102 a0 p26 hu)
    let p28 := fun hu => cl304 hu p27
    let p29 := of_not_ne (fun hu => cl54 p25 hu p28)
    let p30 := fun hu => cl423 hu
    let p31 := fun hu => cl391 p27 hu
    let p32 := of_not_ne (fun hu => cl130 hu p30 p31)
    let p33 := fun hu => cl380 hu p32
    let p34 := fun hu => cl346 p16 hu
    let p35 := of_not_ne (fun hu => cl462 p29 p33 hu p34)
    let p36 := fun hu => cl360 p35 hu
    let p37 := fun hu => cl453 hu a2
    let p38 := of_not_ne (fun hu => cl162 hu p36 p37)
    let p39 := fun hu => cl296 hu p38
    let p40 := fun hu => cl295 hu a1
    let p41 := of_not_ne (fun hu => cl50 p39 hu p40)
    let p42 := fun hu => cl291 p41 hu
    let p43 := fun hu => cl337 p16 hu
    let p44 := of_not_ne (fun hu => cl126 hu p42 p43)
    let p45 := fun hu => cl260 hu p44
    let p46 := of_not_ne (fun hu => cl34 p45 hu p9)
    let p47 := fun hu => cl264 p46 hu
    let p48 := fun hu => cl452 hu p8 p9 p47
    let p49 := of_not_ne (fun hu => cl6 hu p4 p48)
    let p50 := fun hu => cl343 p16 hu
    let p51 := of_not_ne (fun hu => cl146 hu p47 p50)
    cl191 p49 p51
  have cl473 : col 12 = 1 → col 25 = 0 → col 35 ≠ 0 → col 38 ≠ 2 → col 12 ≠ 2 → col 7 ≠ 2 → col 40 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl470 a0 hu a2 a3 a4 a5 a6)
    let p1 := fun hu => cl57 p0 hu
    let p2 := fun hu => cl419 hu
    let p3 := fun hu => cl219 hu a0
    let p4 := fun hu => cl446 hu a2 a5 p3
    let p5 := of_not_ne (fun hu => cl62 hu p2 p4)
    let p6 := fun hu => cl314 p5 hu
    cl439 a1 p1 p6
  have cl474 : col 37 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl456 hu a0 a1
    let p2 := fun hu => cl454 hu a0 a1
    let p3 := of_not_ne (fun hu => cl66 p1 p2 hu)
    let p4 := fun hu => cl274 hu p3
    let p5 := of_not_ne (fun hu => cl38 hu p0 p4)
    let p6 := fun hu => cl269 p5 hu
    let p7 := of_not_ne (fun hu => cl472 hu a0 a1)
    let p8 := fun hu => cl389 p7 hu
    let p9 := fun hu => cl423 hu
    let p10 := of_not_ne (fun hu => cl130 p8 p9 hu)
    let p11 := fun hu => cl283 hu p10
    let p12 := of_not_ne (fun hu => cl42 p6 hu p11)
    let p13 := fun hu => cl279 p12 hu
    let p14 := fun hu => cl460 hu p13 p3
    let p15 := fun hu => cl368 hu p7
    let p16 := of_not_ne (fun hu => cl82 p15 p13 hu)
    let p17 := fun hu => cl229 hu p16
    let p18 := of_not_ne (fun hu => cl22 p14 hu p17)
    let p19 := fun hu => cl234 p18 hu
    let p20 := fun hu => cl331 p3 hu
    let p21 := of_not_ne (fun hu => cl110 hu p19 p20)
    let p22 := fun hu => cl188 hu p21
    let p23 := fun hu => cl420 hu
    let p24 := fun hu => cl325 p3 hu
    let p25 := of_not_ne (fun hu => cl78 hu p23 p24)
    let p26 := fun hu => cl365 p25 hu
    let p27 := fun hu => cl346 p3 hu
    let p28 := fun hu => cl295 hu a0
    let p29 := fun hu => cl256 hu a0
    let p30 := fun hu => cl453 hu a1
    let p31 := fun hu => cl473 hu p7 p26 p27 p28 p29 p30
    let p32 := of_not_ne (fun hu => cl50 hu p31 p28)
    let p33 := fun hu => cl290 p32 hu
    let p34 := fun hu => cl337 p3 hu
    let p35 := of_not_ne (fun hu => cl126 p33 hu p34)
    let p36 := fun hu => cl261 hu p35
    let p37 := fun hu => cl268 hu a0
    let p38 := of_not_ne (fun hu => cl34 hu p36 p37)
    let p39 := fun hu => cl263 p38 hu
    let p40 := fun hu => cl343 p3 hu
    let p41 := of_not_ne (fun hu => cl146 p39 hu p40)
    let p42 := fun hu => cl192 hu p41
    let p43 := of_not_ne (fun hu => cl6 p22 p42 hu)
    let p44 := fun hu => cl187 p43 hu
    let p45 := fun hu => cl373 p16 hu
    let p46 := of_not_ne (fun hu => cl468 hu p13 p44 p45 p3)
    let p47 := fun hu => cl239 hu p46
    let p48 := fun hu => cl257 p38 hu
    let p49 := fun hu => cl184 p43 hu
    let p50 := of_not_ne (fun hu => cl74 p48 hu p49)
    let p51 := fun hu => cl237 hu p50
    let p52 := fun hu => cl247 hu a1
    cl26 p47 p51 p52
  have cl475 : col 18 = 2 → col 1 ≠ 0 → col 36 ≠ 2 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl259 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu a3 p0)
    let p2 := fun hu => cl263 p1 hu
    let p3 := fun hu => cl184 hu a0
    let p4 := of_not_ne (fun hu => cl6 a1 hu p3)
    let p5 := fun hu => cl192 p4 hu
    cl146 p2 p5 a2
  have cl476 : col 16 = 2 → col 25 = 0 → col 18 ≠ 0 → col 8 ≠ 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl274 hu a0
    let p2 := of_not_ne (fun hu => cl38 hu p0 p1)
    let p3 := fun hu => cl269 p2 hu
    let p4 := fun hu => cl389 a1 hu
    let p5 := fun hu => cl423 hu
    let p6 := of_not_ne (fun hu => cl130 p4 p5 hu)
    let p7 := fun hu => cl283 hu p6
    let p8 := of_not_ne (fun hu => cl42 p3 hu p7)
    let p9 := fun hu => cl279 p8 hu
    let p10 := fun hu => cl460 hu p9 a0
    let p11 := fun hu => cl368 hu a1
    let p12 := of_not_ne (fun hu => cl82 p11 p9 hu)
    let p13 := fun hu => cl229 hu p12
    let p14 := of_not_ne (fun hu => cl22 p10 hu p13)
    let p15 := fun hu => cl234 p14 hu
    let p16 := fun hu => cl331 a0 hu
    let p17 := of_not_ne (fun hu => cl110 hu p15 p16)
    let p18 := fun hu => cl188 hu p17
    let p19 := fun hu => cl343 a0 hu
    let p20 := fun hu => cl475 hu p18 p19 a3
    let p21 := of_not_ne (fun hu => cl74 a2 hu p20)
    let p22 := fun hu => cl237 hu p21
    let p23 := of_not_ne (fun hu => cl26 hu p22 a4)
    let p24 := fun hu => cl239 p23 hu
    let p25 := fun hu => cl183 hu p21
    let p26 := of_not_ne (fun hu => cl6 p18 p25 hu)
    let p27 := fun hu => cl187 p26 hu
    let p28 := fun hu => cl373 p12 hu
    cl468 p24 p9 p27 p28 a0
  have cl477 : col 16 = 0 → col 4 ≠ 0 → col 12 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl474 hu a3
    let p1 := fun hu => cl347 a0 hu
    let p2 := fun hu => cl412 hu a3
    let p3 := of_not_ne (fun hu => cl158 p1 hu p2)
    let p4 := fun hu => cl405 hu p3
    let p5 := fun hu => cl181 hu a3
    let p6 := fun hu => cl429 hu p0 a1 p4 a2 p5
    let p7 := fun hu => cl323 a0 hu
    let p8 := fun hu => cl420 hu
    let p9 := of_not_ne (fun hu => cl78 p7 p8 hu)
    let p10 := fun hu => cl367 p9 hu
    let p11 := fun hu => cl338 a0 hu
    cl430 p6 a1 p10 p11 p4
  have cl478 : col 34 ≠ 2 → col 24 ≠ 0 → col 24 ≠ 2 → col 38 ≠ 2 → col 25 ≠ 0 → col 16 = 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl98 a1 hu a2)
    let p1 := fun hu => cl231 hu p0
    let p2 := of_not_ne (fun hu => cl461 hu p1 a1 a0 a5)
    let p3 := of_not_ne (fun hu => cl459 p2 hu a0 a4)
    let p4 := fun hu => cl195 p3 hu
    let p5 := fun hu => cl289 hu a5
    let p6 := of_not_ne (fun hu => cl46 hu p4 p5)
    let p7 := fun hu => cl284 p6 hu
    let p8 := fun hu => cl423 hu
    let p9 := fun hu => cl417 hu
    let p10 := fun hu => cl274 hu a5
    let p11 := of_not_ne (fun hu => cl38 hu p9 p10)
    let p12 := fun hu => cl269 p11 hu
    let p13 := fun hu => cl279 hu p2
    let p14 := of_not_ne (fun hu => cl42 p12 p13 hu)
    let p15 := fun hu => cl283 p14 hu
    let p16 := of_not_ne (fun hu => cl130 hu p8 p15)
    let p17 := fun hu => cl380 hu p16
    let p18 := fun hu => cl462 hu p17 a6 a3
    let p19 := fun hu => cl369 p2 hu
    let p20 := of_not_ne (fun hu => cl102 a4 p19 hu)
    let p21 := fun hu => cl304 hu p20
    cl54 p7 p18 p21
  have cl479 : col 2 = 1 → col 38 ≠ 2 → col 25 ≠ 0 → col 11 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl195 a0 hu
    let p1 := of_not_ne (fun hu => cl46 hu p0 a3)
    let p2 := fun hu => cl284 p1 hu
    let p3 := fun hu => cl198 a0 hu
    let p4 := of_not_ne (fun hu => cl102 a2 p3 hu)
    let p5 := fun hu => cl304 hu p4
    let p6 := of_not_ne (fun hu => cl54 p2 hu p5)
    let p7 := fun hu => cl423 hu
    let p8 := fun hu => cl391 p4 hu
    let p9 := of_not_ne (fun hu => cl130 hu p7 p8)
    let p10 := fun hu => cl380 hu p9
    cl462 p6 p10 a4 a1
  have cl480 : col 1 = 2 → col 29 ≠ 1 → col 38 ≠ 2 → col 25 ≠ 0 → col 16 = 2 → col 18 ≠ 0 → col 17 ≠ 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl184 a0 hu
    let p1 := of_not_ne (fun hu => cl74 a5 hu p0)
    let p2 := fun hu => cl237 hu p1
    let p3 := of_not_ne (fun hu => cl26 hu p2 a7)
    let p4 := fun hu => cl242 p3 hu
    let p5 := of_not_ne (fun hu => cl118 p4 a1 hu)
    let p6 := fun hu => cl239 p3 hu
    let p7 := fun hu => cl187 a0 hu
    let p8 := of_not_ne (fun hu => cl478 hu p6 p7 a2 a3 a4 a6)
    cl400 p5 p8
  have cl481 : col 34 = 2 → col 29 ≠ 1 → col 36 ≠ 2 → col 18 ≠ 0 → col 8 ≠ 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl400 hu a0
    let p1 := of_not_ne (fun hu => cl118 hu a1 p0)
    let p2 := fun hu => cl242 hu p1
    let p3 := of_not_ne (fun hu => cl26 p2 hu a5)
    let p4 := fun hu => cl237 p3 hu
    let p5 := of_not_ne (fun hu => cl74 a3 p4 hu)
    let p6 := fun hu => cl240 p3 hu
    let p7 := fun hu => cl388 hu a0
    let p8 := of_not_ne (fun hu => cl98 hu p6 p7)
    let p9 := fun hu => cl185 hu p8
    cl475 p5 p9 a2 a4
  have cl482 : col 1 ≠ 0 → col 1 ≠ 2 → col 36 ≠ 2 → col 18 ≠ 0 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl6 a0 hu a1)
    let p1 := fun hu => cl183 p0 hu
    let p2 := fun hu => cl475 hu a0 a2 a4
    cl74 a3 p1 p2
  have cl483 : col 29 ≠ 1 → col 38 ≠ 2 → col 16 = 2 → col 18 ≠ 0 → col 17 ≠ 1 → col 8 ≠ 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl476 a2 hu a3 a5 a6
    let p1 := fun hu => cl289 hu a2
    let p2 := fun hu => cl479 hu a1 p0 p1 a4
    let p3 := fun hu => cl343 a2 hu
    let p4 := fun hu => cl481 hu a0 p3 a3 a5 a6
    let p5 := fun hu => cl459 hu p2 p4 p0
    let p6 := fun hu => cl480 hu a0 a1 p0 a2 a3 a4 a6
    let p7 := of_not_ne (fun hu => cl482 hu p6 p3 a3 a5)
    let p8 := fun hu => cl185 p7 hu
    let p9 := of_not_ne (fun hu => cl461 p5 hu p8 p4 a2)
    let p10 := fun hu => cl188 p7 hu
    let p11 := fun hu => cl331 a2 hu
    let p12 := of_not_ne (fun hu => cl110 p10 hu p11)
    cl234 p9 p12
  have cl484 : col 38 ≠ 2 → col 16 = 2 → col 18 ≠ 0 → col 17 ≠ 1 → col 8 ≠ 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl483 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => cl243 hu p0
    let p2 := of_not_ne (fun hu => cl26 hu p1 a5)
    let p3 := fun hu => cl239 p2 hu
    let p4 := fun hu => cl476 a1 hu a2 a4 a5
    let p5 := fun hu => cl289 hu a1
    let p6 := fun hu => cl479 hu a0 p4 p5 a3
    let p7 := fun hu => cl396 hu p0
    let p8 := fun hu => cl334 a1 hu
    let p9 := of_not_ne (fun hu => cl114 hu p7 p8)
    let p10 := fun hu => cl200 hu p9
    let p11 := of_not_ne (fun hu => cl10 p10 p6 hu)
    let p12 := fun hu => cl205 p11 hu
    let p13 := fun hu => cl459 hu p6 p12 p4
    let p14 := of_not_ne (fun hu => cl468 p3 p13 hu p12 a1)
    let p15 := fun hu => cl187 hu p14
    let p16 := fun hu => cl343 a1 hu
    let p17 := of_not_ne (fun hu => cl482 hu p15 p16 a2 a4)
    let p18 := of_not_ne (fun hu => cl461 p13 hu p3 p12 a1)
    let p19 := fun hu => cl234 p18 hu
    let p20 := fun hu => cl331 a1 hu
    let p21 := of_not_ne (fun hu => cl110 hu p19 p20)
    cl188 p17 p21
  have cl485 : col 16 = 2 → col 18 ≠ 0 → col 6 ≠ 2 → col 17 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl346 a0 hu
    cl484 p0 a0 a1 a3 a4 a2
  have cl486 : col 12 = 0 → col 12 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl218 hu a0
    let p1 := fun hu => cl477 hu p0 a1 a2
    let p2 := fun hu => cl296 a0 hu
    let p3 := fun hu => cl453 hu a2
    let p4 := of_not_ne (fun hu => cl162 p2 hu p3)
    let p5 := fun hu => cl351 hu p4
    let p6 := of_not_ne (fun hu => cl66 p1 p5 hu)
    let p7 := fun hu => cl293 a0 hu
    let p8 := fun hu => cl474 hu a2
    let p9 := of_not_ne (fun hu => cl150 p7 hu p8)
    let p10 := fun hu => cl177 hu p9
    let p11 := fun hu => cl181 hu a2
    let p12 := of_not_ne (fun hu => cl2 hu p10 p11)
    let p13 := fun hu => cl170 p12 hu
    let p14 := fun hu => cl247 hu a2
    let p15 := fun hu => cl360 hu p4
    let p16 := fun hu => cl267 hu p9
    cl485 p6 p13 p14 p15 p16
  have cl487 : col 7 = 2 → col 16 = 2 → col 30 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl250 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu a2 p0)
    let p2 := fun hu => cl401 p1 hu
    let p3 := fun hu => cl340 a1 hu
    let p4 := of_not_ne (fun hu => cl134 p2 hu p3)
    let p5 := fun hu => cl420 hu
    let p6 := fun hu => cl325 a1 hu
    let p7 := of_not_ne (fun hu => cl78 hu p5 p6)
    let p8 := fun hu => cl365 p7 hu
    let p9 := fun hu => cl253 a0 hu
    let p10 := of_not_ne (fun hu => cl142 p8 hu p9)
    cl408 p4 p10
  have cl488 : col 18 = 0 → col 29 ≠ 0 → col 34 ≠ 1 → col 20 ≠ 2 → col 10 ≠ 0 → col 27 ≠ 2 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl236 hu a0
    let p1 := of_not_ne (fun hu => cl26 p0 hu a6)
    let p2 := of_not_ne (fun hu => cl441 p1 a3 a2 a4 a1 hu)
    let p3 := fun hu => cl207 p2 hu
    let p4 := fun hu => cl243 p1 hu
    let p5 := of_not_ne (fun hu => cl118 a1 p4 hu)
    let p6 := fun hu => cl400 p5 hu
    let p7 := of_not_ne (fun hu => cl138 hu a2 p6)
    let p8 := fun hu => cl386 hu p7
    let p9 := fun hu => cl240 p1 hu
    let p10 := of_not_ne (fun hu => cl98 p8 p9 hu)
    let p11 := fun hu => cl232 hu p10
    let p12 := of_not_ne (fun hu => cl22 hu p3 p11)
    let p13 := fun hu => cl233 p12 hu
    let p14 := fun hu => cl182 hu a0
    let p15 := fun hu => cl187 hu p10
    let p16 := of_not_ne (fun hu => cl6 p14 hu p15)
    let p17 := fun hu => cl189 p16 hu
    cl110 p13 p17 a5
  have cl489 : col 16 = 2 → col 12 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl486 hu a1 a2
    let p1 := of_not_ne (fun hu => cl50 p0 hu a1)
    let p2 := fun hu => cl420 hu
    let p3 := fun hu => cl325 a0 hu
    let p4 := of_not_ne (fun hu => cl78 hu p2 p3)
    let p5 := fun hu => cl365 p4 hu
    let p6 := fun hu => cl346 a0 hu
    let p7 := fun hu => cl294 p1 hu
    let p8 := fun hu => cl474 hu a2
    let p9 := of_not_ne (fun hu => cl150 hu p7 p8)
    let p10 := fun hu => cl176 hu p9
    let p11 := fun hu => cl181 hu a2
    let p12 := of_not_ne (fun hu => cl2 p10 hu p11)
    let p13 := fun hu => cl174 p12 hu
    let p14 := fun hu => cl487 hu a0 p13
    let p15 := fun hu => cl352 a0 hu
    let p16 := of_not_ne (fun hu => cl470 p1 hu p5 p6 a1 p14 p15)
    let p17 := fun hu => cl285 hu p16
    let p18 := fun hu => cl289 hu a0
    let p19 := of_not_ne (fun hu => cl46 hu p17 p18)
    let p20 := fun hu => cl194 hu p19
    let p21 := fun hu => cl473 p1 hu p5 p6 a1 p14 p15
    let p22 := fun hu => cl57 p16 hu
    let p23 := fun hu => cl438 hu p21 p22 p17
    let p24 := of_not_ne (fun hu => cl10 p20 hu p23)
    let p25 := fun hu => cl201 p24 hu
    let p26 := fun hu => cl334 a0 hu
    let p27 := of_not_ne (fun hu => cl114 hu p25 p26)
    let p28 := fun hu => cl395 p27 hu
    let p29 := fun hu => cl204 p24 hu
    let p30 := fun hu => cl303 p16 hu
    let p31 := of_not_ne (fun hu => cl102 p21 p30 hu)
    let p32 := fun hu => cl370 hu p31
    let p33 := fun hu => cl417 hu
    let p34 := fun hu => cl274 hu a0
    let p35 := of_not_ne (fun hu => cl38 hu p33 p34)
    let p36 := fun hu => cl269 p35 hu
    let p37 := fun hu => cl331 a0 hu
    let p38 := fun hu => cl247 hu a2
    let p39 := fun hu => cl488 hu p28 p29 p32 p36 p37 p38
    let p40 := fun hu => cl291 p1 hu
    let p41 := fun hu => cl337 a0 hu
    let p42 := of_not_ne (fun hu => cl126 hu p40 p41)
    let p43 := fun hu => cl260 hu p42
    let p44 := fun hu => cl437 hu p43 p8 p40 a1 p11
    let p45 := of_not_ne (fun hu => cl74 p39 p44 hu)
    let p46 := fun hu => cl184 hu p45
    let p47 := fun hu => cl259 hu p45
    let p48 := of_not_ne (fun hu => cl464 p46 hu p21 a0 a1 p47 p14 p15)
    let p49 := fun hu => cl400 hu p48
    let p50 := of_not_ne (fun hu => cl118 p28 hu p49)
    let p51 := fun hu => cl243 hu p50
    let p52 := of_not_ne (fun hu => cl26 hu p51 p38)
    let p53 := fun hu => cl239 p52 hu
    let p54 := of_not_ne (fun hu => cl34 p43 hu p47)
    let p55 := fun hu => cl264 p54 hu
    let p56 := fun hu => cl343 a0 hu
    let p57 := of_not_ne (fun hu => cl146 hu p55 p56)
    let p58 := fun hu => cl191 hu p57
    let p59 := of_not_ne (fun hu => cl6 p58 hu p46)
    let p60 := fun hu => cl186 p59 hu
    let p61 := fun hu => cl388 hu p48
    cl98 p53 p60 p61
  have cl490 : col 18 = 2 → col 10 ≠ 0 → col 25 ≠ 0 → col 13 ≠ 2 → col 29 ≠ 0 → col 16 = 1 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl259 hu a0
    let p1 := fun hu => cl342 a5 hu
    let p2 := fun hu => cl333 a5 hu
    let p3 := fun hu => cl330 a5 hu
    let p4 := fun hu => cl213 hu a5
    let p5 := fun hu => cl451 hu a2 p0 a4 p1 p2 p3 p4 a6
    let p6 := fun hu => cl288 hu a5
    let p7 := fun hu => cl438 hu a2 a3 p6
    let p8 := of_not_ne (fun hu => cl10 p5 hu p7)
    let p9 := fun hu => cl204 p8 hu
    let p10 := fun hu => cl184 hu a0
    let p11 := fun hu => cl432 hu a2 p10 a4 p3 p4 a6
    let p12 := of_not_ne (fun hu => cl138 hu p9 p11)
    let p13 := fun hu => cl371 hu p12
    let p14 := fun hu => cl198 p8 hu
    let p15 := of_not_ne (fun hu => cl102 a2 p14 hu)
    let p16 := fun hu => cl370 hu p15
    let p17 := of_not_ne (fun hu => cl82 p13 hu p16)
    let p18 := fun hu => cl228 hu p17
    let p19 := fun hu => cl386 hu p12
    let p20 := fun hu => cl455 hu p3 p19 p10
    let p21 := of_not_ne (fun hu => cl22 hu p18 p20)
    let p22 := fun hu => cl206 hu p21
    let p23 := fun hu => cl279 hu p17
    let p24 := of_not_ne (fun hu => cl42 a1 p23 hu)
    let p25 := fun hu => cl211 hu p24
    cl14 p22 p4 p25
  have cl491 : col 12 ≠ 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl486 hu a0 a1
    let p1 := of_not_ne (fun hu => cl50 p0 hu a0)
    let p2 := fun hu => cl294 p1 hu
    let p3 := fun hu => cl474 hu a1
    let p4 := of_not_ne (fun hu => cl150 hu p2 p3)
    let p5 := fun hu => cl266 hu p4
    let p6 := fun hu => cl291 p1 hu
    let p7 := fun hu => cl181 hu a1
    let p8 := fun hu => cl437 hu p5 p3 p6 a0 p7
    let p9 := fun hu => cl423 hu
    let p10 := fun hu => cl419 hu
    let p11 := fun hu => cl297 p1 hu
    let p12 := fun hu => cl453 hu a1
    let p13 := of_not_ne (fun hu => cl162 hu p11 p12)
    let p14 := fun hu => cl350 hu p13
    let p15 := fun hu => cl489 hu a0 a1
    let p16 := of_not_ne (fun hu => cl66 p14 hu p15)
    let p17 := fun hu => cl348 p16 hu
    let p18 := fun hu => cl412 hu a1
    let p19 := of_not_ne (fun hu => cl158 hu p17 p18)
    let p20 := fun hu => cl404 hu p19
    let p21 := fun hu => cl176 hu p4
    let p22 := of_not_ne (fun hu => cl2 p21 hu p7)
    let p23 := fun hu => cl174 p22 hu
    let p24 := of_not_ne (fun hu => cl122 p20 p23 hu)
    let p25 := fun hu => cl250 hu p24
    let p26 := fun hu => cl339 p16 hu
    let p27 := fun hu => cl449 hu p25 p26 p20
    let p28 := fun hu => cl219 hu p1
    let p29 := fun hu => cl446 hu p27 p25 p28
    let p30 := of_not_ne (fun hu => cl62 hu p10 p29)
    let p31 := fun hu => cl314 p30 hu
    let p32 := of_not_ne (fun hu => cl466 p13 hu p27 a0 p25)
    let p33 := fun hu => cl354 p32 hu
    let p34 := of_not_ne (fun hu => cl90 p31 p33 hu)
    let p35 := fun hu => cl382 p34 hu
    let p36 := of_not_ne (fun hu => cl130 hu p9 p35)
    let p37 := fun hu => cl281 hu p36
    let p38 := fun hu => cl301 hu p34
    let p39 := fun hu => cl439 hu p38 p31
    let p40 := fun hu => cl327 p16 hu
    let p41 := fun hu => cl379 hu a1
    let p42 := of_not_ne (fun hu => cl86 hu p40 p41)
    let p43 := fun hu => cl374 p42 hu
    let p44 := fun hu => cl247 hu a1
    let p45 := fun hu => cl490 hu p37 p39 p38 p43 p16 p44
    let p46 := of_not_ne (fun hu => cl74 hu p8 p45)
    let p47 := fun hu => cl236 hu p46
    let p48 := of_not_ne (fun hu => cl26 p47 hu p44)
    let p49 := fun hu => cl333 p16 hu
    let p50 := fun hu => cl243 p48 hu
    let p51 := of_not_ne (fun hu => cl118 p43 p50 hu)
    let p52 := fun hu => cl397 hu p51
    let p53 := of_not_ne (fun hu => cl114 hu p49 p52)
    let p54 := fun hu => cl200 hu p53
    let p55 := fun hu => cl288 hu p16
    let p56 := fun hu => cl438 hu p39 p38 p55
    let p57 := of_not_ne (fun hu => cl10 p54 hu p56)
    let p58 := fun hu => cl204 p57 hu
    let p59 := fun hu => cl213 hu p16
    let p60 := of_not_ne (fun hu => cl441 p48 hu p58 p37 p43 p59)
    let p61 := fun hu => cl198 p57 hu
    let p62 := of_not_ne (fun hu => cl102 p39 p61 hu)
    cl370 p60 p62
  have cl492 : col 16 = 1 → col 0 = 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl177 a1 hu
    let p1 := fun hu => cl474 hu a2
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := fun hu => cl254 hu p2
    let p4 := fun hu => cl348 a0 hu
    let p5 := fun hu => cl412 hu a2
    let p6 := of_not_ne (fun hu => cl158 hu p4 p5)
    let p7 := fun hu => cl404 hu p6
    let p8 := fun hu => cl174 a1 hu
    let p9 := of_not_ne (fun hu => cl122 p7 p8 hu)
    let p10 := fun hu => cl250 hu p9
    let p11 := of_not_ne (fun hu => cl30 p3 hu p10)
    let p12 := fun hu => cl216 hu p11
    let p13 := of_not_ne (fun hu => cl491 hu a2)
    let p14 := fun hu => cl220 hu p13
    let p15 := of_not_ne (fun hu => cl18 hu p12 p14)
    let p16 := fun hu => cl419 hu
    let p17 := fun hu => cl339 a0 hu
    let p18 := fun hu => cl449 hu p10 p17 p7
    let p19 := fun hu => cl446 hu p18 p10 p12
    let p20 := of_not_ne (fun hu => cl62 hu p16 p19)
    cl221 p15 p20
  have cl493 : col 2 = 1 → col 5 ≠ 1 → col 17 ≠ 1 → col 10 ≠ 2 → col 38 ≠ 0 → col 28 ≠ 0 → col 11 ≠ 0 → col 3 ≠ 0 → col 29 ≠ 1 → col 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl198 a0 hu
    let p1 := fun hu => cl201 a0 hu
    let p2 := of_not_ne (fun hu => cl114 a5 p1 hu)
    let p3 := fun hu => cl397 p2 hu
    let p4 := of_not_ne (fun hu => cl118 hu a8 p3)
    let p5 := fun hu => cl398 p4 hu
    let p6 := fun hu => cl204 a0 hu
    let p7 := of_not_ne (fun hu => cl138 p5 p6 hu)
    let p8 := fun hu => cl388 hu p7
    let p9 := of_not_ne (fun hu => cl98 hu a9 p8)
    let p10 := fun hu => cl230 hu p9
    let p11 := of_not_ne (fun hu => cl22 p10 a1 hu)
    let p12 := fun hu => cl208 hu p11
    let p13 := of_not_ne (fun hu => cl14 a7 hu p12)
    let p14 := fun hu => cl210 p13 hu
    let p15 := of_not_ne (fun hu => cl42 hu p14 a3)
    let p16 := fun hu => cl281 p15 hu
    let p17 := fun hu => cl423 hu
    let p18 := of_not_ne (fun hu => cl130 p16 p17 hu)
    let p19 := fun hu => cl391 hu p18
    let p20 := of_not_ne (fun hu => cl102 hu p0 p19)
    let p21 := fun hu => cl195 a0 hu
    let p22 := of_not_ne (fun hu => cl46 a6 p21 hu)
    let p23 := fun hu => cl286 p22 hu
    let p24 := of_not_ne (fun hu => cl439 p20 p23 hu)
    let p25 := fun hu => cl353 hu p24
    let p26 := of_not_ne (fun hu => cl70 p25 a2 hu)
    let p27 := fun hu => cl302 hu p20
    let p28 := of_not_ne (fun hu => cl54 p27 hu p23)
    let p29 := fun hu => cl306 p28 hu
    let p30 := of_not_ne (fun hu => cl154 a4 p29 hu)
    cl358 p26 p30
  have cl494 : col 18 = 0 → col 16 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl170 hu a0
    let p1 := fun hu => cl181 hu a2
    let p2 := of_not_ne (fun hu => cl2 p0 hu p1)
    let p3 := fun hu => cl492 hu p2 a2
    let p4 := of_not_ne (fun hu => cl66 hu p3 a1)
    let p5 := fun hu => cl212 hu p4
    let p6 := fun hu => cl236 hu a0
    let p7 := fun hu => cl247 hu a2
    let p8 := of_not_ne (fun hu => cl26 p6 hu p7)
    let p9 := fun hu => cl240 p8 hu
    let p10 := fun hu => cl182 hu a0
    let p11 := fun hu => cl341 p4 hu
    let p12 := fun hu => cl257 hu a0
    let p13 := fun hu => cl335 p4 hu
    let p14 := of_not_ne (fun hu => cl491 hu a2)
    let p15 := fun hu => cl292 p14 hu
    let p16 := of_not_ne (fun hu => cl126 p13 hu p15)
    let p17 := fun hu => cl261 hu p16
    let p18 := of_not_ne (fun hu => cl34 p12 p17 hu)
    let p19 := fun hu => cl265 p18 hu
    let p20 := of_not_ne (fun hu => cl146 p11 hu p19)
    let p21 := fun hu => cl192 hu p20
    let p22 := of_not_ne (fun hu => cl6 p10 p21 hu)
    let p23 := fun hu => cl187 p22 hu
    let p24 := of_not_ne (fun hu => cl98 hu p9 p23)
    let p25 := fun hu => cl230 hu p24
    let p26 := fun hu => cl329 p4 hu
    let p27 := fun hu => cl190 p22 hu
    let p28 := of_not_ne (fun hu => cl110 p26 hu p27)
    let p29 := fun hu => cl234 hu p28
    let p30 := of_not_ne (fun hu => cl22 p25 p29 hu)
    let p31 := fun hu => cl208 hu p30
    let p32 := of_not_ne (fun hu => cl14 p5 hu p31)
    let p33 := fun hu => cl210 p32 hu
    let p34 := fun hu => cl272 hu p4
    let p35 := fun hu => cl417 hu
    let p36 := of_not_ne (fun hu => cl38 p34 p35 hu)
    let p37 := fun hu => cl271 p36 hu
    let p38 := of_not_ne (fun hu => cl42 hu p33 p37)
    let p39 := fun hu => cl278 p38 hu
    let p40 := fun hu => cl229 p30 hu
    let p41 := of_not_ne (fun hu => cl82 p39 hu p40)
    let p42 := fun hu => cl369 p41 hu
    let p43 := fun hu => cl281 p38 hu
    let p44 := fun hu => cl423 hu
    let p45 := of_not_ne (fun hu => cl130 p43 p44 hu)
    let p46 := fun hu => cl391 hu p45
    let p47 := of_not_ne (fun hu => cl102 hu p42 p46)
    let p48 := fun hu => cl197 hu p47
    let p49 := fun hu => cl350 p4 hu
    let p50 := fun hu => cl453 hu a2
    let p51 := of_not_ne (fun hu => cl162 p49 hu p50)
    let p52 := fun hu => cl360 hu p51
    let p53 := fun hu => cl344 p4 hu
    let p54 := fun hu => cl332 p4 hu
    let p55 := fun hu => cl287 hu p4
    let p56 := fun hu => cl243 p8 hu
    let p57 := fun hu => cl493 hu p29 p52 p37 p53 p54 p55 p5 p56 p9
    let p58 := fun hu => cl386 p24 hu
    let p59 := fun hu => cl372 p41 hu
    let p60 := of_not_ne (fun hu => cl138 p58 p59 hu)
    let p61 := fun hu => cl205 hu p60
    cl10 p48 p57 p61
  have cl495 : col 37 = 1 → col 30 ≠ 1 → col 35 ≠ 2 → col 33 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl177 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu p0 a4)
    let p2 := fun hu => cl173 p1 hu
    let p3 := of_not_ne (fun hu => cl122 p2 a1 hu)
    let p4 := fun hu => cl250 hu p3
    let p5 := of_not_ne (fun hu => cl430 p4 hu a2 a3 a1)
    let p6 := fun hu => cl255 hu a0
    let p7 := of_not_ne (fun hu => cl30 hu p6 p4)
    cl215 p5 p7
  have cl496 : col 16 = 0 → col 18 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl347 a0 hu
    let p1 := fun hu => cl412 hu a2
    let p2 := of_not_ne (fun hu => cl158 p0 hu p1)
    let p3 := fun hu => cl405 hu p2
    let p4 := fun hu => cl323 a0 hu
    let p5 := fun hu => cl420 hu
    let p6 := of_not_ne (fun hu => cl78 p4 p5 hu)
    let p7 := fun hu => cl367 p6 hu
    let p8 := fun hu => cl338 a0 hu
    let p9 := fun hu => cl181 hu a2
    let p10 := fun hu => cl495 hu p3 p7 p8 p9
    let p11 := fun hu => cl474 hu a2
    let p12 := of_not_ne (fun hu => cl150 hu p10 p11)
    let p13 := fun hu => cl176 hu p12
    let p14 := of_not_ne (fun hu => cl2 p13 hu p9)
    let p15 := fun hu => cl171 p14 hu
    let p16 := fun hu => cl266 hu p12
    let p17 := fun hu => cl335 a0 hu
    let p18 := of_not_ne (fun hu => cl491 hu a2)
    let p19 := fun hu => cl292 p18 hu
    let p20 := of_not_ne (fun hu => cl126 p17 hu p19)
    let p21 := fun hu => cl261 hu p20
    let p22 := of_not_ne (fun hu => cl34 p16 p21 hu)
    let p23 := fun hu => cl259 p22 hu
    cl74 a1 p15 p23
  have cl497 : col 25 = 0 → col 10 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl368 hu a0
    let p1 := of_not_ne (fun hu => cl82 p0 hu a2)
    let p2 := fun hu => cl279 hu p1
    let p3 := fun hu => cl389 a0 hu
    let p4 := fun hu => cl423 hu
    let p5 := of_not_ne (fun hu => cl130 p3 p4 hu)
    let p6 := fun hu => cl283 hu p5
    cl42 a1 p2 p6
  have cl498 : col 25 = 1 → col 2 ≠ 1 → col 13 ≠ 0 → col 20 ≠ 2 → col 34 ≠ 1 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl303 hu a0
    let p1 := of_not_ne (fun hu => cl54 a2 p0 hu)
    let p2 := fun hu => cl286 hu p1
    let p3 := of_not_ne (fun hu => cl46 hu a5 p2)
    let p4 := fun hu => cl194 hu p3
    let p5 := fun hu => cl369 hu a0
    let p6 := of_not_ne (fun hu => cl82 hu p5 a3)
    let p7 := fun hu => cl371 p6 hu
    let p8 := of_not_ne (fun hu => cl138 p7 a4 hu)
    let p9 := fun hu => cl205 hu p8
    cl10 p4 a1 p9
  have cl499 : col 25 = 2 → col 13 ≠ 0 → col 38 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl304 hu a0
    let p1 := of_not_ne (fun hu => cl54 a1 hu p0)
    let p2 := fun hu => cl423 hu
    let p3 := fun hu => cl391 a0 hu
    let p4 := of_not_ne (fun hu => cl130 hu p2 p3)
    let p5 := fun hu => cl380 hu p4
    cl462 p1 p5 a3 a2
  have cl500 : col 17 ≠ 1 → col 25 ≠ 0 → col 20 ≠ 2 → col 34 ≠ 1 → col 17 ≠ 0 → col 38 ≠ 1 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl70 a4 a0 hu)
    let p1 := fun hu => cl358 p0 hu
    let p2 := of_not_ne (fun hu => cl154 hu a5 p1)
    let p3 := fun hu => cl305 hu p2
    let p4 := fun hu => cl499 hu p3 p1 a0
    let p5 := of_not_ne (fun hu => cl102 a1 hu p4)
    let p6 := fun hu => cl198 hu p5
    cl498 p5 p6 p3 a2 a3 a6
  have cl501 : col 16 ≠ 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl494 hu a0 a1
    let p1 := fun hu => cl496 hu p0 a1
    let p2 := of_not_ne (fun hu => cl66 p1 hu a0)
    let p3 := fun hu => cl213 hu p2
    let p4 := fun hu => cl330 p2 hu
    let p5 := fun hu => cl342 p2 hu
    let p6 := fun hu => cl336 p2 hu
    let p7 := of_not_ne (fun hu => cl491 hu a1)
    let p8 := fun hu => cl292 p7 hu
    let p9 := of_not_ne (fun hu => cl126 hu p6 p8)
    let p10 := fun hu => cl260 hu p9
    let p11 := fun hu => cl492 p2 hu a1
    let p12 := fun hu => cl181 hu a1
    let p13 := of_not_ne (fun hu => cl2 hu p11 p12)
    let p14 := fun hu => cl176 p13 hu
    let p15 := fun hu => cl474 hu a1
    let p16 := of_not_ne (fun hu => cl150 p14 hu p15)
    let p17 := fun hu => cl267 hu p16
    let p18 := of_not_ne (fun hu => cl34 p10 p17 hu)
    let p19 := fun hu => cl265 p18 hu
    let p20 := of_not_ne (fun hu => cl146 hu p5 p19)
    let p21 := fun hu => cl191 hu p20
    let p22 := of_not_ne (fun hu => cl482 p21 hu p19 p0 p17)
    let p23 := fun hu => cl190 p22 hu
    let p24 := of_not_ne (fun hu => cl110 hu p4 p23)
    let p25 := fun hu => cl233 hu p24
    let p26 := fun hu => cl259 p18 hu
    let p27 := of_not_ne (fun hu => cl74 p0 hu p26)
    let p28 := fun hu => cl237 hu p27
    let p29 := fun hu => cl247 hu a1
    let p30 := of_not_ne (fun hu => cl26 hu p28 p29)
    let p31 := fun hu => cl239 p30 hu
    let p32 := fun hu => cl187 p22 hu
    let p33 := of_not_ne (fun hu => cl98 p31 hu p32)
    let p34 := fun hu => cl231 hu p33
    let p35 := of_not_ne (fun hu => cl22 p25 p34 hu)
    let p36 := fun hu => cl208 hu p35
    let p37 := of_not_ne (fun hu => cl14 hu p3 p36)
    let p38 := fun hu => cl209 p37 hu
    let p39 := fun hu => cl229 p35 hu
    let p40 := fun hu => cl497 hu p38 p39
    let p41 := fun hu => cl387 p33 hu
    let p42 := fun hu => cl351 p2 hu
    let p43 := fun hu => cl453 hu a1
    let p44 := of_not_ne (fun hu => cl162 hu p42 p43)
    let p45 := fun hu => cl359 hu p44
    let p46 := fun hu => cl345 p2 hu
    let p47 := fun hu => cl288 hu p2
    let p48 := of_not_ne (fun hu => cl500 hu p40 p39 p41 p45 p46 p47)
    let p49 := fun hu => cl354 p48 hu
    let p50 := fun hu => cl225 hu p48
    let p51 := fun hu => cl220 hu p7
    let p52 := of_not_ne (fun hu => cl18 hu p50 p51)
    let p53 := fun hu => cl221 p52 hu
    let p54 := fun hu => cl419 hu
    let p55 := of_not_ne (fun hu => cl62 p53 p54 hu)
    let p56 := fun hu => cl316 p55 hu
    let p57 := of_not_ne (fun hu => cl90 hu p49 p56)
    let p58 := fun hu => cl380 p57 hu
    let p59 := fun hu => cl423 hu
    let p60 := of_not_ne (fun hu => cl130 p58 p59 hu)
    let p61 := fun hu => cl391 hu p60
    let p62 := of_not_ne (fun hu => cl102 p40 hu p61)
    let p63 := fun hu => cl198 hu p62
    let p64 := fun hu => cl299 hu p57
    cl498 p62 p63 p64 p39 p41 p47
  have cl502 : col 34 = 2 → col 0 = 0 → col 2 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl205 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a2 p0)
    let p2 := fun hu => cl200 p1 hu
    let p3 := of_not_ne (fun hu => cl501 hu a3)
    let p4 := fun hu => cl334 p3 hu
    let p5 := of_not_ne (fun hu => cl114 p2 hu p4)
    let p6 := fun hu => cl343 p3 hu
    let p7 := fun hu => cl170 a1 hu
    let p8 := fun hu => cl176 a1 hu
    let p9 := fun hu => cl474 hu a3
    let p10 := of_not_ne (fun hu => cl150 p8 hu p9)
    let p11 := fun hu => cl267 hu p10
    let p12 := fun hu => cl247 hu a3
    let p13 := of_not_ne (fun hu => cl481 a0 hu p6 p7 p11 p12)
    cl396 p5 p13
  have cl503 : col 24 = 0 → col 0 = 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl170 a1 hu
    let p1 := fun hu => cl239 hu a0
    let p2 := fun hu => cl247 hu a2
    let p3 := of_not_ne (fun hu => cl26 p1 hu p2)
    let p4 := fun hu => cl237 p3 hu
    let p5 := fun hu => cl185 hu a0
    let p6 := of_not_ne (fun hu => cl501 hu a2)
    let p7 := fun hu => cl343 p6 hu
    let p8 := fun hu => cl176 a1 hu
    let p9 := fun hu => cl474 hu a2
    let p10 := of_not_ne (fun hu => cl150 p8 hu p9)
    let p11 := fun hu => cl267 hu p10
    let p12 := fun hu => cl475 hu p5 p7 p11
    cl74 p0 p4 p12
  have cl504 : col 0 = 0 → col 25 = 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl503 hu a0 a2
    let p1 := fun hu => cl369 hu a1
    let p2 := fun hu => cl198 hu a1
    let p3 := fun hu => cl502 hu a0 p2 a2
    let p4 := of_not_ne (fun hu => cl501 hu a2)
    let p5 := of_not_ne (fun hu => cl468 p0 p1 hu p3 p4)
    let p6 := fun hu => cl187 hu p5
    let p7 := fun hu => cl343 p4 hu
    let p8 := fun hu => cl170 a0 hu
    let p9 := fun hu => cl176 a0 hu
    let p10 := fun hu => cl474 hu a2
    let p11 := of_not_ne (fun hu => cl150 p9 hu p10)
    let p12 := fun hu => cl267 hu p11
    let p13 := of_not_ne (fun hu => cl482 hu p6 p7 p8 p12)
    let p14 := of_not_ne (fun hu => cl461 p1 hu p0 p3 p4)
    let p15 := fun hu => cl234 p14 hu
    let p16 := fun hu => cl331 p4 hu
    let p17 := of_not_ne (fun hu => cl110 hu p15 p16)
    cl188 p13 p17
  have cl505 : col 0 = 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl177 a0 hu
    let p1 := fun hu => cl474 hu a1
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := fun hu => cl254 hu p2
    let p4 := of_not_ne (fun hu => cl501 hu a1)
    let p5 := fun hu => cl174 a0 hu
    let p6 := fun hu => cl487 hu p4 p5
    let p7 := of_not_ne (fun hu => cl30 p3 hu p6)
    let p8 := fun hu => cl216 hu p7
    let p9 := of_not_ne (fun hu => cl491 hu a1)
    let p10 := fun hu => cl220 hu p9
    let p11 := of_not_ne (fun hu => cl18 hu p8 p10)
    let p12 := fun hu => cl419 hu
    let p13 := fun hu => cl420 hu
    let p14 := fun hu => cl325 p4 hu
    let p15 := of_not_ne (fun hu => cl78 hu p13 p14)
    let p16 := fun hu => cl365 p15 hu
    let p17 := fun hu => cl446 hu p16 p6 p8
    let p18 := of_not_ne (fun hu => cl62 hu p12 p17)
    cl221 p11 p18
  have cl506 : col 41 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl501 hu a0)
    let p1 := fun hu => cl505 hu a0
    let p2 := fun hu => cl181 hu a0
    let p3 := of_not_ne (fun hu => cl2 hu p1 p2)
    let p4 := fun hu => cl170 p3 hu
    let p5 := fun hu => cl247 hu a0
    let p6 := fun hu => cl176 p3 hu
    let p7 := fun hu => cl474 hu a0
    let p8 := of_not_ne (fun hu => cl150 p6 hu p7)
    let p9 := fun hu => cl267 hu p8
    let p10 := of_not_ne (fun hu => cl485 p0 p4 p5 hu p9)
    let p11 := fun hu => cl225 hu p10
    let p12 := of_not_ne (fun hu => cl491 hu a0)
    let p13 := fun hu => cl220 hu p12
    let p14 := of_not_ne (fun hu => cl18 hu p11 p13)
    let p15 := fun hu => cl221 p14 hu
    let p16 := fun hu => cl419 hu
    let p17 := of_not_ne (fun hu => cl62 p15 p16 hu)
    let p18 := fun hu => cl423 hu
    let p19 := fun hu => cl476 p0 hu p4 p9 p5
    let p20 := fun hu => cl504 p3 hu a0
    let p21 := of_not_ne (fun hu => cl102 p19 p20 hu)
    let p22 := fun hu => cl391 p21 hu
    let p23 := of_not_ne (fun hu => cl130 hu p18 p22)
    let p24 := fun hu => cl380 hu p23
    let p25 := fun hu => cl354 p10 hu
    let p26 := of_not_ne (fun hu => cl90 p24 p25 hu)
    cl316 p17 p26
  have cl507 : col 24 = 2 → col 24 ≠ 0 → col 34 ≠ 2 → col 22 ≠ 2 → col 8 ≠ 1 → col 16 = 2 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl274 hu a5
    let p2 := of_not_ne (fun hu => cl38 hu p0 p1)
    let p3 := fun hu => cl269 p2 hu
    let p4 := fun hu => cl187 hu a0
    let p5 := fun hu => cl343 a5 hu
    let p6 := of_not_ne (fun hu => cl482 hu p4 p5 a6 a4)
    let p7 := fun hu => cl188 p6 hu
    let p8 := fun hu => cl331 a5 hu
    let p9 := of_not_ne (fun hu => cl110 p7 hu p8)
    let p10 := fun hu => cl234 hu p9
    let p11 := of_not_ne (fun hu => cl461 hu p10 a1 a2 a5)
    let p12 := fun hu => cl279 hu p11
    let p13 := fun hu => cl241 hu a0
    let p14 := of_not_ne (fun hu => cl485 a5 a6 p13 hu a4)
    let p15 := fun hu => cl354 p14 hu
    let p16 := of_not_ne (fun hu => cl90 hu p15 a3)
    let p17 := fun hu => cl380 p16 hu
    let p18 := fun hu => cl423 hu
    let p19 := of_not_ne (fun hu => cl130 p17 p18 hu)
    let p20 := fun hu => cl283 hu p19
    cl42 p3 p12 p20
  have cl508 : col 24 ≠ 0 → col 34 ≠ 2 → col 22 ≠ 2 → col 8 ≠ 1 → col 16 = 2 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl417 hu
    let p2 := fun hu => cl274 hu a4
    let p3 := of_not_ne (fun hu => cl38 hu p1 p2)
    let p4 := fun hu => cl269 p3 hu
    let p5 := fun hu => cl507 hu a0 a1 a2 a3 a4 a5
    let p6 := of_not_ne (fun hu => cl98 a0 hu p5)
    let p7 := fun hu => cl231 hu p6
    let p8 := of_not_ne (fun hu => cl461 hu p7 a0 a1 a4)
    let p9 := fun hu => cl279 hu p8
    let p10 := of_not_ne (fun hu => cl42 p4 p9 hu)
    let p11 := fun hu => cl283 p10 hu
    let p12 := of_not_ne (fun hu => cl130 hu p0 p11)
    let p13 := fun hu => cl380 hu p12
    let p14 := fun hu => cl346 a4 hu
    let p15 := fun hu => cl85 p8 hu
    let p16 := fun hu => cl497 hu p4 p15
    let p17 := of_not_ne (fun hu => cl478 a1 a0 p5 p14 p16 a4 hu)
    let p18 := fun hu => cl354 p17 hu
    cl90 p13 p18 a2
  have cl509 : col 34 ≠ 2 → col 22 ≠ 2 → col 8 ≠ 1 → col 16 = 2 → col 0 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl179 a4 hu
    let p1 := fun hu => cl506 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl378 hu p2
    let p4 := fun hu => cl328 a3 hu
    let p5 := of_not_ne (fun hu => cl86 hu p3 p4)
    let p6 := fun hu => cl374 p5 hu
    let p7 := fun hu => cl170 a4 hu
    let p8 := of_not_ne (fun hu => cl508 hu a0 a1 a2 a3 p7)
    let p9 := fun hu => cl386 p8 hu
    let p10 := of_not_ne (fun hu => cl138 p9 hu a0)
    let p11 := fun hu => cl399 hu p10
    let p12 := fun hu => cl239 hu p8
    let p13 := fun hu => cl246 hu p2
    let p14 := of_not_ne (fun hu => cl26 p12 p13 hu)
    let p15 := fun hu => cl244 p14 hu
    cl118 p6 p11 p15
  have cl510 : col 22 ≠ 2 → col 8 ≠ 1 → col 16 = 2 → col 0 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl179 a3 hu
    let p1 := fun hu => cl506 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl378 hu p2
    let p4 := fun hu => cl328 a2 hu
    let p5 := of_not_ne (fun hu => cl86 hu p3 p4)
    let p6 := fun hu => cl374 p5 hu
    let p7 := of_not_ne (fun hu => cl509 hu a0 a1 a2 a3)
    let p8 := fun hu => cl400 hu p7
    let p9 := of_not_ne (fun hu => cl118 p6 hu p8)
    let p10 := fun hu => cl396 hu p9
    let p11 := fun hu => cl334 a2 hu
    let p12 := of_not_ne (fun hu => cl114 hu p10 p11)
    let p13 := fun hu => cl200 hu p12
    let p14 := fun hu => cl205 hu p7
    let p15 := of_not_ne (fun hu => cl10 p13 hu p14)
    let p16 := fun hu => cl346 a2 hu
    let p17 := fun hu => cl417 hu
    let p18 := fun hu => cl274 hu a2
    let p19 := of_not_ne (fun hu => cl38 hu p17 p18)
    let p20 := fun hu => cl269 p19 hu
    let p21 := fun hu => cl373 hu p7
    let p22 := fun hu => cl497 hu p20 p21
    let p23 := fun hu => cl289 hu a2
    let p24 := of_not_ne (fun hu => cl479 p15 p16 p22 p23 hu)
    let p25 := fun hu => cl354 p24 hu
    let p26 := of_not_ne (fun hu => cl90 hu p25 a0)
    let p27 := fun hu => cl423 hu
    let p28 := fun hu => cl198 p15 hu
    let p29 := of_not_ne (fun hu => cl102 p22 p28 hu)
    let p30 := fun hu => cl391 p29 hu
    let p31 := of_not_ne (fun hu => cl130 hu p27 p30)
    cl380 p26 p31
  have cl511 : col 17 ≠ 1 → col 25 ≠ 0 → col 8 ≠ 1 → col 29 ≠ 0 → col 16 = 2 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl346 a4 hu
    let p1 := fun hu => cl289 hu a4
    let p2 := fun hu => cl479 hu p0 a1 p1 a0
    let p3 := of_not_ne (fun hu => cl485 a4 a5 hu a0 a2)
    let p4 := fun hu => cl244 p3 hu
    let p5 := of_not_ne (fun hu => cl118 a3 hu p4)
    let p6 := fun hu => cl396 hu p5
    let p7 := fun hu => cl334 a4 hu
    let p8 := of_not_ne (fun hu => cl114 hu p6 p7)
    let p9 := fun hu => cl200 hu p8
    let p10 := of_not_ne (fun hu => cl10 p9 p2 hu)
    let p11 := fun hu => cl205 p10 hu
    let p12 := fun hu => cl459 hu p2 p11 a1
    let p13 := fun hu => cl241 p3 hu
    let p14 := of_not_ne (fun hu => cl468 hu p12 p13 p11 a4)
    let p15 := fun hu => cl399 p5 hu
    let p16 := of_not_ne (fun hu => cl138 hu p15 p11)
    cl386 p14 p16
  have cl512 : col 37 = 1 → col 16 = 2 → col 0 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl267 hu a0
    let p1 := of_not_ne (fun hu => cl510 hu p0 a1 a2)
    let p2 := fun hu => cl301 hu p1
    let p3 := fun hu => cl92 hu p1
    let p4 := fun hu => cl439 hu p2 p3
    let p5 := fun hu => cl179 a2 hu
    let p6 := fun hu => cl506 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl378 hu p7
    let p9 := fun hu => cl328 a1 hu
    let p10 := of_not_ne (fun hu => cl86 hu p8 p9)
    let p11 := fun hu => cl374 p10 hu
    let p12 := fun hu => cl170 a2 hu
    let p13 := of_not_ne (fun hu => cl511 hu p4 p0 p11 a1 p12)
    let p14 := fun hu => cl360 p13 hu
    let p15 := fun hu => cl352 a1 hu
    let p16 := of_not_ne (fun hu => cl162 hu p14 p15)
    let p17 := fun hu => cl296 hu p16
    let p18 := fun hu => cl294 hu a0
    let p19 := fun hu => cl419 hu
    let p20 := fun hu => cl316 hu p1
    let p21 := of_not_ne (fun hu => cl62 hu p19 p20)
    let p22 := fun hu => cl221 hu p21
    let p23 := fun hu => cl225 hu p13
    let p24 := of_not_ne (fun hu => cl18 p22 p23 hu)
    let p25 := fun hu => cl220 p24 hu
    cl50 p17 p18 p25
  have cl513 : col 8 ≠ 1 → col 16 = 2 → col 0 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl176 a2 hu
    let p1 := fun hu => cl512 hu a1 a2
    let p2 := of_not_ne (fun hu => cl150 p0 p1 hu)
    let p3 := fun hu => cl268 hu p2
    let p4 := of_not_ne (fun hu => cl34 hu a0 p3)
    let p5 := fun hu => cl260 p4 hu
    let p6 := fun hu => cl337 a1 hu
    let p7 := of_not_ne (fun hu => cl126 p5 hu p6)
    let p8 := fun hu => cl291 hu p7
    let p9 := fun hu => cl295 hu p2
    let p10 := of_not_ne (fun hu => cl50 hu p8 p9)
    let p11 := of_not_ne (fun hu => cl510 hu a0 a1 a2)
    let p12 := fun hu => cl301 hu p11
    let p13 := fun hu => cl92 hu p11
    let p14 := fun hu => cl439 hu p12 p13
    let p15 := fun hu => cl179 a2 hu
    let p16 := fun hu => cl506 hu
    let p17 := of_not_ne (fun hu => cl166 p15 hu p16)
    let p18 := fun hu => cl378 hu p17
    let p19 := fun hu => cl328 a1 hu
    let p20 := of_not_ne (fun hu => cl86 hu p18 p19)
    let p21 := fun hu => cl374 p20 hu
    let p22 := fun hu => cl170 a2 hu
    let p23 := of_not_ne (fun hu => cl511 hu p14 a0 p21 a1 p22)
    let p24 := fun hu => cl360 p23 hu
    let p25 := fun hu => cl352 a1 hu
    let p26 := of_not_ne (fun hu => cl162 hu p24 p25)
    cl296 p10 p26
  have cl514 : col 16 = 2 → col 0 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl513 hu a0 a1)
    let p1 := fun hu => cl264 p0 hu
    let p2 := fun hu => cl343 a0 hu
    let p3 := of_not_ne (fun hu => cl146 hu p1 p2)
    let p4 := fun hu => cl179 a1 hu
    let p5 := fun hu => cl506 hu
    let p6 := of_not_ne (fun hu => cl166 p4 hu p5)
    let p7 := fun hu => cl246 hu p6
    let p8 := fun hu => cl170 a1 hu
    let p9 := fun hu => cl258 p0 hu
    let p10 := of_not_ne (fun hu => cl74 p8 p9 hu)
    let p11 := fun hu => cl238 hu p10
    let p12 := of_not_ne (fun hu => cl26 hu p7 p11)
    let p13 := fun hu => cl239 p12 hu
    let p14 := fun hu => cl37 p0 hu
    let p15 := fun hu => cl452 hu p8 p14 p1
    let p16 := fun hu => cl191 hu p3
    let p17 := of_not_ne (fun hu => cl6 p16 hu p15)
    let p18 := fun hu => cl186 p17 hu
    let p19 := of_not_ne (fun hu => cl98 p13 p18 hu)
    let p20 := fun hu => cl388 p19 hu
    let p21 := fun hu => cl261 p0 hu
    let p22 := fun hu => cl337 a0 hu
    let p23 := of_not_ne (fun hu => cl126 hu p21 p22)
    let p24 := fun hu => cl290 hu p23
    let p25 := fun hu => cl176 a1 hu
    let p26 := fun hu => cl512 hu a0 a1
    let p27 := of_not_ne (fun hu => cl150 p25 p26 hu)
    let p28 := fun hu => cl295 hu p27
    let p29 := of_not_ne (fun hu => cl50 p24 hu p28)
    let p30 := fun hu => cl420 hu
    let p31 := fun hu => cl325 a0 hu
    let p32 := of_not_ne (fun hu => cl78 hu p30 p31)
    let p33 := fun hu => cl365 p32 hu
    let p34 := fun hu => cl346 a0 hu
    let p35 := fun hu => cl256 hu p27
    let p36 := fun hu => cl352 a0 hu
    let p37 := fun hu => cl473 p29 hu p33 p34 p28 p35 p36
    let p38 := fun hu => cl331 a0 hu
    let p39 := fun hu => cl289 hu a0
    cl458 p3 p13 p15 p20 p37 p33 p34 p22 p38 p39 p28 p14 p35 p36
  have cl515 : col 12 = 1 → col 40 ≠ 2 → col 25 ≠ 0 → col 8 = 1 → col 0 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl170 a4 hu
    let p1 := fun hu => cl258 a3 hu
    let p2 := of_not_ne (fun hu => cl74 p0 p1 hu)
    let p3 := fun hu => cl419 hu
    let p4 := fun hu => cl176 a4 hu
    let p5 := fun hu => cl267 a3 hu
    let p6 := of_not_ne (fun hu => cl150 p4 p5 hu)
    let p7 := fun hu => cl256 hu p6
    let p8 := fun hu => cl297 a0 hu
    let p9 := of_not_ne (fun hu => cl162 hu p8 a1)
    let p10 := fun hu => cl350 hu p9
    let p11 := fun hu => cl514 hu a4
    let p12 := of_not_ne (fun hu => cl66 p10 hu p11)
    let p13 := fun hu => cl339 p12 hu
    let p14 := fun hu => cl173 a4 hu
    let p15 := fun hu => cl449 hu p7 p13 p14
    let p16 := fun hu => cl219 hu a0
    let p17 := fun hu => cl446 hu p15 p7 p16
    let p18 := of_not_ne (fun hu => cl62 hu p3 p17)
    let p19 := fun hu => cl314 p18 hu
    let p20 := fun hu => cl53 a0 hu
    let p21 := of_not_ne (fun hu => cl466 p9 hu p15 p20 p7)
    let p22 := fun hu => cl354 p21 hu
    let p23 := of_not_ne (fun hu => cl90 p19 p22 hu)
    let p24 := fun hu => cl301 hu p23
    let p25 := fun hu => cl179 a4 hu
    let p26 := fun hu => cl491 p20 hu
    let p27 := of_not_ne (fun hu => cl166 p25 hu p26)
    let p28 := fun hu => cl246 hu p27
    let p29 := fun hu => cl238 hu p2
    let p30 := of_not_ne (fun hu => cl26 hu p28 p29)
    let p31 := fun hu => cl242 p30 hu
    let p32 := of_not_ne (fun hu => cl490 p2 hu a2 p24 p31 p12 p29)
    let p33 := fun hu => cl423 hu
    let p34 := fun hu => cl382 p23 hu
    let p35 := of_not_ne (fun hu => cl130 hu p33 p34)
    cl281 p32 p35
  have cl516 : col 34 = 0 → col 20 ≠ 1 → col 2 ≠ 2 → col 25 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl203 hu a0
    let p1 := of_not_ne (fun hu => cl10 p0 hu a2)
    let p2 := fun hu => cl198 p1 hu
    let p3 := fun hu => cl371 hu a0
    let p4 := of_not_ne (fun hu => cl82 p3 a1 hu)
    let p5 := fun hu => cl370 p4 hu
    cl102 a3 p2 p5
  have cl517 : col 10 = 1 → col 2 ≠ 2 → col 34 ≠ 1 → col 3 ≠ 0 → col 25 ≠ 0 → col 29 ≠ 0 → col 6 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl279 a0 hu
    let p1 := fun hu => cl516 hu p0 a1 a4
    let p2 := of_not_ne (fun hu => cl138 p1 a2 hu)
    let p3 := fun hu => cl373 hu p2
    let p4 := of_not_ne (fun hu => cl82 hu p0 p3)
    let p5 := fun hu => cl227 hu p4
    let p6 := fun hu => cl210 hu a0
    let p7 := of_not_ne (fun hu => cl432 p2 a4 a7 a5 hu p6 a6)
    let p8 := fun hu => cl234 hu p7
    let p9 := of_not_ne (fun hu => cl14 a3 p6 hu)
    let p10 := fun hu => cl208 p9 hu
    cl22 p5 p8 p10
  have cl518 : col 16 = 0 → col 25 ≠ 0 → col 29 ≠ 0 → col 6 ≠ 2 → col 1 ≠ 2 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl332 a0 hu
    let p1 := fun hu => cl326 a0 hu
    let p2 := of_not_ne (fun hu => cl86 p1 a5 hu)
    let p3 := fun hu => cl376 p2 hu
    let p4 := of_not_ne (fun hu => cl118 a2 hu p3)
    let p5 := fun hu => cl396 hu p4
    let p6 := of_not_ne (fun hu => cl114 p0 p5 hu)
    let p7 := fun hu => cl202 hu p6
    let p8 := fun hu => cl399 p4 hu
    let p9 := fun hu => cl212 hu a0
    let p10 := fun hu => cl517 hu p7 p8 p9 a1 a2 a3 a4
    let p11 := fun hu => cl272 hu a0
    let p12 := fun hu => cl417 hu
    let p13 := of_not_ne (fun hu => cl38 p11 p12 hu)
    let p14 := fun hu => cl271 p13 hu
    let p15 := of_not_ne (fun hu => cl42 hu p10 p14)
    let p16 := fun hu => cl278 p15 hu
    let p17 := fun hu => cl281 p15 hu
    let p18 := fun hu => cl423 hu
    let p19 := of_not_ne (fun hu => cl130 p17 p18 hu)
    let p20 := fun hu => cl391 hu p19
    let p21 := of_not_ne (fun hu => cl102 a1 hu p20)
    let p22 := fun hu => cl369 hu p21
    let p23 := of_not_ne (fun hu => cl82 p16 p22 hu)
    let p24 := fun hu => cl516 hu p22 p7 a1
    let p25 := of_not_ne (fun hu => cl138 p24 p8 hu)
    cl373 p23 p25
  have cl519 : col 25 = 2 → col 16 = 1 → col 25 ≠ 0 → col 29 ≠ 0 → col 18 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl304 hu a0
    let p1 := fun hu => cl238 hu a4
    let p2 := of_not_ne (fun hu => cl490 a4 hu a2 p0 a3 a1 p1)
    let p3 := fun hu => cl423 hu
    let p4 := fun hu => cl391 a0 hu
    let p5 := of_not_ne (fun hu => cl130 hu p3 p4)
    cl281 p2 p5
  have cl520 : col 40 ≠ 2 → col 25 ≠ 0 → col 8 = 1 → col 0 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl179 a3 hu
    let p1 := fun hu => cl506 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl246 hu p2
    let p4 := fun hu => cl170 a3 hu
    let p5 := fun hu => cl258 a2 hu
    let p6 := of_not_ne (fun hu => cl74 p4 p5 hu)
    let p7 := fun hu => cl238 hu p6
    let p8 := of_not_ne (fun hu => cl26 hu p3 p7)
    let p9 := fun hu => cl242 p8 hu
    let p10 := fun hu => cl37 a2 hu
    let p11 := fun hu => cl264 a2 hu
    let p12 := fun hu => cl452 hu p4 p10 p11
    let p13 := fun hu => cl378 hu p2
    let p14 := fun hu => cl518 hu a1 p9 p7 p12 p13
    let p15 := fun hu => cl514 hu a3
    let p16 := of_not_ne (fun hu => cl66 p14 hu p15)
    let p17 := fun hu => cl515 hu a0 a1 a2 a3
    let p18 := fun hu => cl176 a3 hu
    let p19 := fun hu => cl267 a2 hu
    let p20 := of_not_ne (fun hu => cl150 p18 p19 hu)
    let p21 := fun hu => cl295 hu p20
    let p22 := of_not_ne (fun hu => cl50 hu p17 p21)
    let p23 := fun hu => cl296 p22 hu
    let p24 := of_not_ne (fun hu => cl162 p23 hu a0)
    cl351 p16 p24
  have cl521 : col 25 ≠ 0 → col 8 = 1 → col 0 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl419 hu
    let p1 := fun hu => cl176 a2 hu
    let p2 := fun hu => cl267 a1 hu
    let p3 := of_not_ne (fun hu => cl150 p1 p2 hu)
    let p4 := fun hu => cl256 hu p3
    let p5 := fun hu => cl179 a2 hu
    let p6 := fun hu => cl506 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl246 hu p7
    let p9 := fun hu => cl170 a2 hu
    let p10 := fun hu => cl258 a1 hu
    let p11 := of_not_ne (fun hu => cl74 p9 p10 hu)
    let p12 := fun hu => cl238 hu p11
    let p13 := of_not_ne (fun hu => cl26 hu p8 p12)
    let p14 := fun hu => cl242 p13 hu
    let p15 := fun hu => cl37 a1 hu
    let p16 := fun hu => cl264 a1 hu
    let p17 := fun hu => cl452 hu p9 p15 p16
    let p18 := fun hu => cl378 hu p7
    let p19 := fun hu => cl518 hu a0 p14 p12 p17 p18
    let p20 := fun hu => cl514 hu a2
    let p21 := of_not_ne (fun hu => cl66 p19 hu p20)
    let p22 := fun hu => cl339 p21 hu
    let p23 := fun hu => cl173 a2 hu
    let p24 := fun hu => cl449 hu p4 p22 p23
    let p25 := fun hu => cl436 p17 hu p14 p21 p12
    let p26 := of_not_ne (fun hu => cl520 hu a0 a1 a2)
    let p27 := fun hu => cl361 hu p26
    let p28 := of_not_ne (fun hu => cl70 p25 hu p27)
    let p29 := fun hu => cl225 hu p28
    let p30 := fun hu => cl446 hu p24 p4 p29
    let p31 := of_not_ne (fun hu => cl62 hu p0 p30)
    let p32 := fun hu => cl314 p31 hu
    let p33 := fun hu => cl354 p28 hu
    let p34 := fun hu => cl435 hu p17 p14 p21 p12
    let p35 := fun hu => cl519 hu p21 a0 p14 p11
    let p36 := of_not_ne (fun hu => cl102 a0 hu p35)
    let p37 := fun hu => cl303 hu p36
    let p38 := of_not_ne (fun hu => cl54 p34 p37 hu)
    let p39 := fun hu => cl301 p38 hu
    cl90 p32 p33 p39
  have cl522 : col 16 = 1 → col 17 ≠ 2 → col 22 ≠ 2 → col 29 ≠ 0 → col 7 ≠ 2 → col 6 ≠ 2 → col 8 ≠ 2 → col 30 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl419 hu
    let p1 := fun hu => cl339 a0 hu
    let p2 := fun hu => cl449 hu a4 p1 a7
    let p3 := fun hu => cl450 hu a6 a3 a0 a5
    let p4 := of_not_ne (fun hu => cl70 p3 hu a1)
    let p5 := fun hu => cl225 hu p4
    let p6 := fun hu => cl446 hu p2 a4 p5
    let p7 := of_not_ne (fun hu => cl62 hu p0 p6)
    let p8 := fun hu => cl354 p4 hu
    let p9 := of_not_ne (fun hu => cl90 hu p8 a2)
    cl314 p7 p9
  have cl523 : col 17 ≠ 2 → col 8 = 1 → col 0 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl521 hu a1 a2)
    let p1 := fun hu => cl389 p0 hu
    let p2 := fun hu => cl423 hu
    let p3 := of_not_ne (fun hu => cl130 p1 p2 hu)
    let p4 := fun hu => cl382 hu p3
    let p5 := fun hu => cl179 a2 hu
    let p6 := fun hu => cl506 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl246 hu p7
    let p9 := fun hu => cl170 a2 hu
    let p10 := fun hu => cl258 a1 hu
    let p11 := of_not_ne (fun hu => cl74 p9 p10 hu)
    let p12 := fun hu => cl238 hu p11
    let p13 := of_not_ne (fun hu => cl26 hu p8 p12)
    let p14 := fun hu => cl242 p13 hu
    let p15 := fun hu => cl176 a2 hu
    let p16 := fun hu => cl267 a1 hu
    let p17 := of_not_ne (fun hu => cl150 p15 p16 hu)
    let p18 := fun hu => cl256 hu p17
    let p19 := fun hu => cl37 a1 hu
    let p20 := fun hu => cl173 a2 hu
    let p21 := fun hu => cl522 hu a0 p4 p14 p18 p12 p19 p20
    let p22 := fun hu => cl514 hu a2
    let p23 := of_not_ne (fun hu => cl66 hu p21 p22)
    let p24 := fun hu => cl287 hu p23
    let p25 := fun hu => cl197 hu p0
    let p26 := fun hu => cl332 p23 hu
    let p27 := fun hu => cl326 p23 hu
    let p28 := fun hu => cl378 hu p7
    let p29 := of_not_ne (fun hu => cl86 p27 p28 hu)
    let p30 := fun hu => cl376 p29 hu
    let p31 := of_not_ne (fun hu => cl118 p14 hu p30)
    let p32 := fun hu => cl396 hu p31
    let p33 := of_not_ne (fun hu => cl114 p26 p32 hu)
    let p34 := fun hu => cl202 hu p33
    let p35 := of_not_ne (fun hu => cl10 p25 hu p34)
    let p36 := fun hu => cl195 p35 hu
    let p37 := of_not_ne (fun hu => cl46 p24 p36 hu)
    let p38 := fun hu => cl286 p37 hu
    let p39 := of_not_ne (fun hu => cl439 p0 p38 hu)
    let p40 := fun hu => cl314 hu p39
    let p41 := fun hu => cl419 hu
    let p42 := of_not_ne (fun hu => cl62 p40 p41 hu)
    let p43 := fun hu => cl347 p23 hu
    let p44 := fun hu => cl411 hu p7
    let p45 := of_not_ne (fun hu => cl158 p43 p44 hu)
    let p46 := fun hu => cl406 hu p45
    let p47 := of_not_ne (fun hu => cl122 p20 hu p46)
    let p48 := fun hu => cl402 p47 hu
    let p49 := fun hu => cl449 hu p18 p48 p20
    let p50 := fun hu => cl353 hu p39
    let p51 := of_not_ne (fun hu => cl70 p50 hu a0)
    let p52 := fun hu => cl225 hu p51
    cl446 p42 p49 p18 p52
  have cl524 : col 16 = 0 → col 38 ≠ 2 → col 13 ≠ 0 → col 2 ≠ 0 → col 29 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl287 hu a0
    let p1 := fun hu => cl344 a0 hu
    let p2 := of_not_ne (fun hu => cl154 p1 hu a1)
    let p3 := fun hu => cl306 hu p2
    let p4 := of_not_ne (fun hu => cl54 a2 p3 hu)
    let p5 := fun hu => cl286 hu p4
    let p6 := of_not_ne (fun hu => cl46 p0 hu p5)
    let p7 := fun hu => cl195 hu p6
    let p8 := fun hu => cl332 a0 hu
    let p9 := fun hu => cl326 a0 hu
    let p10 := of_not_ne (fun hu => cl86 p9 a5 hu)
    let p11 := fun hu => cl376 p10 hu
    let p12 := of_not_ne (fun hu => cl118 a4 hu p11)
    let p13 := fun hu => cl396 hu p12
    let p14 := of_not_ne (fun hu => cl114 p8 p13 hu)
    let p15 := fun hu => cl202 hu p14
    cl10 a3 p7 p15
  have cl525 : col 8 = 1 → col 0 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl523 hu a0 a1)
    let p1 := fun hu => cl73 hu p0
    let p2 := fun hu => cl176 a1 hu
    let p3 := fun hu => cl267 a0 hu
    let p4 := of_not_ne (fun hu => cl150 p2 p3 hu)
    let p5 := fun hu => cl256 hu p4
    let p6 := fun hu => cl358 p0 hu
    let p7 := of_not_ne (fun hu => cl521 hu a0 a1)
    let p8 := fun hu => cl302 hu p7
    let p9 := fun hu => cl197 hu p7
    let p10 := fun hu => cl179 a1 hu
    let p11 := fun hu => cl506 hu
    let p12 := of_not_ne (fun hu => cl166 p10 hu p11)
    let p13 := fun hu => cl246 hu p12
    let p14 := fun hu => cl170 a1 hu
    let p15 := fun hu => cl258 a0 hu
    let p16 := of_not_ne (fun hu => cl74 p14 p15 hu)
    let p17 := fun hu => cl238 hu p16
    let p18 := of_not_ne (fun hu => cl26 hu p13 p17)
    let p19 := fun hu => cl242 p18 hu
    let p20 := fun hu => cl378 hu p12
    let p21 := fun hu => cl524 hu p6 p8 p9 p19 p20
    let p22 := fun hu => cl514 hu a1
    let p23 := of_not_ne (fun hu => cl66 p21 hu p22)
    let p24 := fun hu => cl339 p23 hu
    let p25 := fun hu => cl173 a1 hu
    let p26 := fun hu => cl449 hu p5 p24 p25
    let p27 := fun hu => cl295 hu p4
    let p28 := fun hu => cl466 hu p1 p26 p27 p5
    let p29 := fun hu => cl351 p23 hu
    let p30 := fun hu => cl361 p0 hu
    cl162 p28 p29 p30
  have cl526 : col 5 = 2 → col 25 = 0 → col 3 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl208 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu a2 p0)
    let p2 := fun hu => cl229 a0 hu
    let p3 := of_not_ne (fun hu => cl497 a1 hu p2)
    cl209 p1 p3
  have cl527 : col 36 ≠ 2 → col 1 ≠ 2 → col 36 ≠ 1 → col 0 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl146 hu a2 a0)
    let p1 := fun hu => cl191 hu p0
    let p2 := fun hu => cl170 a3 hu
    let p3 := of_not_ne (fun hu => cl482 p1 a1 a0 p2 hu)
    cl525 p3 a3
  have cl528 : col 12 ≠ 2 → col 40 = 0 → col 17 ≠ 1 → col 33 ≠ 1 → col 0 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl176 a4 hu
    let p1 := fun hu => cl296 hu a1
    let p2 := of_not_ne (fun hu => cl50 p1 hu a0)
    let p3 := fun hu => cl294 p2 hu
    let p4 := of_not_ne (fun hu => cl150 p0 p3 hu)
    let p5 := fun hu => cl256 hu p4
    let p6 := fun hu => cl173 a4 hu
    let p7 := fun hu => cl449 hu p5 a3 p6
    cl466 a1 a2 p7 a0 p5
  have cl529 : col 25 = 0 → col 5 ≠ 0 → col 24 ≠ 2 → col 3 ≠ 1 → col 29 ≠ 0 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl526 hu a0 a3
    let p1 := of_not_ne (fun hu => cl22 a1 hu p0)
    let p2 := fun hu => cl231 p1 hu
    let p3 := of_not_ne (fun hu => cl98 hu p2 a2)
    let p4 := fun hu => cl386 p3 hu
    let p5 := fun hu => cl368 hu a0
    let p6 := fun hu => cl228 p1 hu
    let p7 := of_not_ne (fun hu => cl82 p5 p6 hu)
    let p8 := fun hu => cl373 p7 hu
    let p9 := of_not_ne (fun hu => cl138 p4 hu p8)
    let p10 := fun hu => cl399 hu p9
    let p11 := fun hu => cl239 hu p3
    let p12 := of_not_ne (fun hu => cl26 p11 a5 hu)
    let p13 := fun hu => cl244 p12 hu
    cl118 a4 p10 p13
  have cl530 : col 24 = 0 → col 34 ≠ 2 → col 29 ≠ 0 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl386 a0 hu
    let p1 := of_not_ne (fun hu => cl138 p0 hu a1)
    let p2 := fun hu => cl399 hu p1
    let p3 := fun hu => cl239 hu a0
    let p4 := of_not_ne (fun hu => cl26 p3 a3 hu)
    let p5 := fun hu => cl244 p4 hu
    cl118 a2 p2 p5
  have cl531 : col 17 = 2 → col 16 = 1 → col 29 ≠ 0 → col 0 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl330 a1 hu
    let p1 := fun hu => cl336 a1 hu
    let p2 := fun hu => cl351 a1 hu
    let p3 := fun hu => cl361 a0 hu
    let p4 := of_not_ne (fun hu => cl162 hu p2 p3)
    let p5 := fun hu => cl73 hu a0
    let p6 := fun hu => cl339 a1 hu
    let p7 := of_not_ne (fun hu => cl528 hu p4 p5 p6 a3)
    let p8 := fun hu => cl292 p7 hu
    let p9 := of_not_ne (fun hu => cl126 hu p1 p8)
    let p10 := fun hu => cl260 hu p9
    let p11 := fun hu => cl525 hu a3
    let p12 := of_not_ne (fun hu => cl34 p10 p11 hu)
    let p13 := fun hu => cl265 p12 hu
    let p14 := fun hu => cl342 a1 hu
    let p15 := of_not_ne (fun hu => cl527 p13 hu p14 a3)
    let p16 := fun hu => cl190 p15 hu
    let p17 := of_not_ne (fun hu => cl110 hu p0 p16)
    let p18 := fun hu => cl233 hu p17
    let p19 := fun hu => cl288 hu a1
    let p20 := fun hu => cl345 a1 hu
    let p21 := fun hu => cl358 a0 hu
    let p22 := of_not_ne (fun hu => cl154 hu p20 p21)
    let p23 := fun hu => cl305 hu p22
    let p24 := fun hu => cl187 p15 hu
    let p25 := fun hu => cl213 hu a1
    let p26 := fun hu => cl179 a3 hu
    let p27 := fun hu => cl69 a1 hu
    let p28 := fun hu => cl501 p27 hu
    let p29 := of_not_ne (fun hu => cl166 p26 hu p28)
    let p30 := fun hu => cl246 hu p29
    let p31 := fun hu => cl529 hu p18 p24 p25 a2 p30
    let p32 := fun hu => cl499 hu p23 p21 p5
    let p33 := of_not_ne (fun hu => cl102 p31 hu p32)
    let p34 := fun hu => cl303 hu p33
    let p35 := of_not_ne (fun hu => cl54 p23 p34 hu)
    let p36 := fun hu => cl286 hu p35
    let p37 := of_not_ne (fun hu => cl46 hu p19 p36)
    let p38 := fun hu => cl194 hu p37
    let p39 := fun hu => cl198 hu p33
    let p40 := of_not_ne (fun hu => cl10 p38 p39 hu)
    let p41 := fun hu => cl205 p40 hu
    let p42 := fun hu => cl530 hu p41 a2 p30
    let p43 := of_not_ne (fun hu => cl98 p42 hu p24)
    let p44 := fun hu => cl231 hu p43
    let p45 := of_not_ne (fun hu => cl22 p18 p44 hu)
    let p46 := fun hu => cl387 p43 hu
    let p47 := of_not_ne (fun hu => cl498 p33 p39 p23 hu p46 p19)
    cl229 p45 p47
  have cl532 : col 5 ≠ 0 → col 2 = 2 → col 5 ≠ 1 → col 24 ≠ 2 → col 34 ≠ 1 → col 16 = 1 → col 29 ≠ 0 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl22 a0 a2 hu)
    let p1 := fun hu => cl213 hu a5
    let p2 := fun hu => cl526 p0 hu p1
    let p3 := fun hu => cl199 a1 hu
    let p4 := of_not_ne (fun hu => cl102 p2 hu p3)
    let p5 := fun hu => cl13 hu a1
    let p6 := fun hu => cl288 hu a5
    let p7 := fun hu => cl196 a1 hu
    let p8 := of_not_ne (fun hu => cl46 hu p6 p7)
    let p9 := fun hu => cl284 p8 hu
    let p10 := fun hu => cl229 p0 hu
    cl498 p4 p5 p9 p10 a4 p6
  have cl533 : col 13 = 2 → col 12 ≠ 2 → col 17 ≠ 2 → col 38 ≠ 1 → col 33 ≠ 1 → col 0 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl307 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu a3 p0)
    let p2 := fun hu => cl356 hu p1
    let p3 := of_not_ne (fun hu => cl70 p2 hu a2)
    let p4 := fun hu => cl354 p3 hu
    let p5 := fun hu => cl301 a0 hu
    let p6 := of_not_ne (fun hu => cl90 hu p4 p5)
    let p7 := fun hu => cl314 hu p6
    let p8 := fun hu => cl419 hu
    let p9 := of_not_ne (fun hu => cl62 p7 p8 hu)
    let p10 := fun hu => cl176 a5 hu
    let p11 := fun hu => cl225 hu p3
    let p12 := fun hu => cl223 hu p9
    let p13 := of_not_ne (fun hu => cl18 hu p11 p12)
    let p14 := fun hu => cl218 p13 hu
    let p15 := of_not_ne (fun hu => cl50 p14 hu a1)
    let p16 := fun hu => cl294 p15 hu
    let p17 := of_not_ne (fun hu => cl150 p10 p16 hu)
    let p18 := fun hu => cl256 hu p17
    let p19 := of_not_ne (fun hu => cl446 p9 hu p18 p11)
    let p20 := fun hu => cl173 a5 hu
    cl449 p19 p18 a4 p20
  have cl534 : col 2 = 2 → col 5 ≠ 1 → col 24 ≠ 2 → col 34 ≠ 1 → col 16 = 1 → col 29 ≠ 0 → col 0 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl525 hu a6
    let p1 := fun hu => cl179 a6 hu
    let p2 := fun hu => cl69 a4 hu
    let p3 := fun hu => cl501 p2 hu
    let p4 := of_not_ne (fun hu => cl166 p1 hu p3)
    let p5 := fun hu => cl246 hu p4
    let p6 := of_not_ne (fun hu => cl532 hu a0 a1 a2 a3 a4 a5 p5)
    let p7 := fun hu => cl233 p6 hu
    let p8 := fun hu => cl330 a4 hu
    let p9 := of_not_ne (fun hu => cl110 p7 p8 hu)
    let p10 := fun hu => cl190 hu p9
    let p11 := fun hu => cl342 a4 hu
    let p12 := of_not_ne (fun hu => cl527 hu p10 p11 a6)
    let p13 := fun hu => cl265 hu p12
    let p14 := of_not_ne (fun hu => cl34 hu p0 p13)
    let p15 := fun hu => cl260 p14 hu
    let p16 := fun hu => cl336 a4 hu
    let p17 := of_not_ne (fun hu => cl126 p15 p16 hu)
    let p18 := fun hu => cl292 hu p17
    let p19 := fun hu => cl531 hu a4 a5 a6
    let p20 := fun hu => cl345 a4 hu
    let p21 := fun hu => cl339 a4 hu
    let p22 := fun hu => cl533 hu p18 p19 p20 p21 a6
    let p23 := fun hu => cl288 hu a4
    let p24 := of_not_ne (fun hu => cl438 a0 hu p22 p23)
    let p25 := of_not_ne (fun hu => cl439 p24 p22 hu)
    let p26 := fun hu => cl314 hu p25
    let p27 := fun hu => cl419 hu
    let p28 := of_not_ne (fun hu => cl62 p26 p27 hu)
    let p29 := fun hu => cl176 a6 hu
    let p30 := fun hu => cl353 hu p25
    let p31 := of_not_ne (fun hu => cl70 p30 hu p19)
    let p32 := fun hu => cl225 hu p31
    let p33 := fun hu => cl223 hu p28
    let p34 := of_not_ne (fun hu => cl18 hu p32 p33)
    let p35 := fun hu => cl218 p34 hu
    let p36 := of_not_ne (fun hu => cl50 p35 hu p18)
    let p37 := fun hu => cl294 p36 hu
    let p38 := of_not_ne (fun hu => cl150 p29 p37 hu)
    let p39 := fun hu => cl256 hu p38
    let p40 := of_not_ne (fun hu => cl446 p28 hu p39 p32)
    let p41 := fun hu => cl173 a6 hu
    cl449 p40 p39 p21 p41
  have cl535 : col 25 = 0 → col 24 ≠ 2 → col 16 = 1 → col 29 ≠ 0 → col 0 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl525 hu a4
    let p1 := fun hu => cl213 hu a2
    let p2 := fun hu => cl179 a4 hu
    let p3 := fun hu => cl69 a2 hu
    let p4 := fun hu => cl501 p3 hu
    let p5 := of_not_ne (fun hu => cl166 p2 hu p4)
    let p6 := fun hu => cl246 hu p5
    let p7 := of_not_ne (fun hu => cl529 a0 hu a1 p1 a3 p6)
    let p8 := fun hu => cl233 p7 hu
    let p9 := fun hu => cl330 a2 hu
    let p10 := of_not_ne (fun hu => cl110 p8 p9 hu)
    let p11 := fun hu => cl190 hu p10
    let p12 := fun hu => cl342 a2 hu
    let p13 := of_not_ne (fun hu => cl527 hu p11 p12 a4)
    let p14 := fun hu => cl265 hu p13
    let p15 := of_not_ne (fun hu => cl34 hu p0 p14)
    let p16 := fun hu => cl260 p15 hu
    let p17 := fun hu => cl336 a2 hu
    let p18 := of_not_ne (fun hu => cl126 p16 p17 hu)
    let p19 := fun hu => cl292 hu p18
    let p20 := fun hu => cl531 hu a2 a3 a4
    let p21 := fun hu => cl345 a2 hu
    let p22 := fun hu => cl339 a2 hu
    let p23 := fun hu => cl533 hu p19 p20 p21 p22 a4
    let p24 := of_not_ne (fun hu => cl439 a0 p23 hu)
    let p25 := fun hu => cl314 hu p24
    let p26 := fun hu => cl419 hu
    let p27 := of_not_ne (fun hu => cl62 p25 p26 hu)
    let p28 := fun hu => cl176 a4 hu
    let p29 := fun hu => cl353 hu p24
    let p30 := of_not_ne (fun hu => cl70 p29 hu p20)
    let p31 := fun hu => cl225 hu p30
    let p32 := fun hu => cl223 hu p27
    let p33 := of_not_ne (fun hu => cl18 hu p31 p32)
    let p34 := fun hu => cl218 p33 hu
    let p35 := of_not_ne (fun hu => cl50 p34 hu p19)
    let p36 := fun hu => cl294 p35 hu
    let p37 := of_not_ne (fun hu => cl150 p28 p36 hu)
    let p38 := fun hu => cl256 hu p37
    let p39 := of_not_ne (fun hu => cl446 p27 hu p38 p31)
    let p40 := fun hu => cl173 a4 hu
    cl449 p39 p38 p22 p40
  have cl536 : col 24 ≠ 2 → col 34 = 0 → col 34 ≠ 1 → col 24 ≠ 0 → col 16 = 1 → col 29 ≠ 0 → col 0 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl535 hu a0 a4 a5 a6
    let p1 := of_not_ne (fun hu => cl98 a3 hu a0)
    let p2 := fun hu => cl231 hu p1
    let p3 := fun hu => cl534 hu p2 a0 a2 a4 a5 a6
    let p4 := of_not_ne (fun hu => cl516 a1 hu p3 p0)
    let p5 := fun hu => cl85 p4 hu
    let p6 := fun hu => cl351 a4 hu
    let p7 := fun hu => cl170 a6 hu
    let p8 := fun hu => cl203 hu a1
    let p9 := of_not_ne (fun hu => cl10 p8 hu p3)
    let p10 := fun hu => cl198 p9 hu
    let p11 := of_not_ne (fun hu => cl102 p0 p10 hu)
    let p12 := fun hu => cl519 p11 a4 p0 a5 hu
    let p13 := of_not_ne (fun hu => cl74 p7 hu p12)
    let p14 := fun hu => cl213 hu a4
    let p15 := fun hu => cl423 hu
    let p16 := fun hu => cl391 p11 hu
    let p17 := of_not_ne (fun hu => cl130 hu p15 p16)
    let p18 := fun hu => cl281 hu p17
    let p19 := fun hu => cl279 hu p4
    let p20 := of_not_ne (fun hu => cl42 p18 p19 hu)
    let p21 := fun hu => cl211 hu p20
    let p22 := of_not_ne (fun hu => cl14 hu p14 p21)
    let p23 := fun hu => cl206 p22 hu
    let p24 := of_not_ne (fun hu => cl22 p23 p2 hu)
    let p25 := fun hu => cl330 a4 hu
    let p26 := of_not_ne (fun hu => cl455 p24 p25 a3 hu)
    let p27 := fun hu => cl342 a4 hu
    let p28 := of_not_ne (fun hu => cl452 p26 p7 hu p27)
    let p29 := fun hu => cl36 hu p28
    let p30 := fun hu => cl268 p28 hu
    let p31 := fun hu => cl336 a4 hu
    let p32 := fun hu => cl4 a6 hu
    let p33 := of_not_ne (fun hu => cl437 p13 p29 p30 p31 hu p32)
    let p34 := fun hu => cl298 p33 hu
    let p35 := of_not_ne (fun hu => cl162 hu p6 p34)
    let p36 := fun hu => cl359 hu p35
    let p37 := fun hu => cl345 a4 hu
    let p38 := fun hu => cl288 hu a4
    let p39 := of_not_ne (fun hu => cl500 hu p0 p5 a2 p36 p37 p38)
    let p40 := fun hu => cl225 hu p39
    let p41 := fun hu => cl220 hu p33
    let p42 := of_not_ne (fun hu => cl18 hu p40 p41)
    let p43 := fun hu => cl221 p42 hu
    let p44 := fun hu => cl419 hu
    let p45 := fun hu => cl380 hu p17
    let p46 := fun hu => cl354 p39 hu
    let p47 := of_not_ne (fun hu => cl90 p45 p46 hu)
    let p48 := fun hu => cl316 hu p47
    cl62 p43 p44 p48
  have cl537 : col 25 ≠ 0 → col 25 ≠ 1 → col 13 ≠ 2 → col 5 ≠ 2 → col 34 = 0 → col 16 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl102 a0 a1 hu)
    let p1 := fun hu => cl199 hu p0
    let p2 := of_not_ne (fun hu => cl516 a4 hu p1 a0)
    let p3 := fun hu => cl228 hu p2
    let p4 := of_not_ne (fun hu => cl22 hu p3 a3)
    let p5 := fun hu => cl206 hu p4
    let p6 := fun hu => cl213 hu a5
    let p7 := fun hu => cl423 hu
    let p8 := fun hu => cl391 p0 hu
    let p9 := of_not_ne (fun hu => cl130 hu p7 p8)
    let p10 := fun hu => cl281 hu p9
    let p11 := fun hu => cl279 hu p2
    let p12 := of_not_ne (fun hu => cl42 p10 p11 hu)
    let p13 := fun hu => cl211 hu p12
    cl14 p5 p6 p13
  have cl538 : col 34 ≠ 1 → col 34 ≠ 2 → col 16 = 1 → col 29 ≠ 0 → col 0 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl138 hu a0 a1)
    let p1 := fun hu => cl386 hu p0
    let p2 := of_not_ne (fun hu => cl536 hu p0 a0 p1 a2 a3 a4)
    let p3 := fun hu => cl187 hu p2
    let p4 := fun hu => cl241 hu p2
    let p5 := fun hu => cl436 p3 hu a3 a2 p4
    let p6 := fun hu => cl531 hu a2 a3 a4
    let p7 := of_not_ne (fun hu => cl70 p5 hu p6)
    let p8 := fun hu => cl225 hu p7
    let p9 := fun hu => cl435 hu p3 a3 a2 p4
    let p10 := fun hu => cl525 hu a4
    let p11 := fun hu => cl342 a2 hu
    let p12 := of_not_ne (fun hu => cl527 hu p3 p11 a4)
    let p13 := fun hu => cl265 hu p12
    let p14 := of_not_ne (fun hu => cl34 hu p10 p13)
    let p15 := fun hu => cl260 p14 hu
    let p16 := fun hu => cl336 a2 hu
    let p17 := of_not_ne (fun hu => cl126 p15 p16 hu)
    let p18 := fun hu => cl292 hu p17
    let p19 := fun hu => cl345 a2 hu
    let p20 := fun hu => cl339 a2 hu
    let p21 := fun hu => cl533 hu p18 p6 p19 p20 a4
    let p22 := of_not_ne (fun hu => cl54 p9 hu p21)
    let p23 := fun hu => cl303 p22 hu
    let p24 := fun hu => cl232 hu p2
    let p25 := of_not_ne (fun hu => cl537 hu p23 p21 p24 p0 a2)
    let p26 := of_not_ne (fun hu => cl439 p25 p21 hu)
    let p27 := fun hu => cl92 p26 hu
    let p28 := fun hu => cl173 a4 hu
    let p29 := of_not_ne (fun hu => cl522 a2 p6 p27 a3 hu p4 p13 p28)
    let p30 := fun hu => cl217 hu p29
    let p31 := of_not_ne (fun hu => cl18 hu p8 p30)
    let p32 := fun hu => cl218 p31 hu
    let p33 := fun hu => cl176 a4 hu
    let p34 := fun hu => cl256 p29 hu
    let p35 := of_not_ne (fun hu => cl150 p33 hu p34)
    let p36 := fun hu => cl294 hu p35
    cl50 p32 p36 p18
  have cl539 : col 34 ≠ 2 → col 16 = 1 → col 29 ≠ 0 → col 0 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl179 a3 hu
    let p1 := fun hu => cl69 a1 hu
    let p2 := fun hu => cl501 p1 hu
    let p3 := of_not_ne (fun hu => cl166 p0 hu p2)
    let p4 := fun hu => cl246 hu p3
    let p5 := fun hu => cl530 hu a0 a2 p4
    let p6 := of_not_ne (fun hu => cl538 hu a0 a1 a2 a3)
    let p7 := fun hu => cl387 hu p6
    let p8 := of_not_ne (fun hu => cl98 p5 p7 hu)
    let p9 := fun hu => cl187 hu p8
    let p10 := fun hu => cl241 hu p8
    let p11 := fun hu => cl436 p9 hu a2 a1 p10
    let p12 := fun hu => cl531 hu a1 a2 a3
    let p13 := of_not_ne (fun hu => cl70 p11 hu p12)
    let p14 := fun hu => cl225 hu p13
    let p15 := fun hu => cl333 a1 hu
    let p16 := fun hu => cl399 hu p6
    let p17 := of_not_ne (fun hu => cl118 a2 p16 hu)
    let p18 := fun hu => cl397 hu p17
    let p19 := of_not_ne (fun hu => cl114 hu p15 p18)
    let p20 := fun hu => cl200 hu p19
    let p21 := fun hu => cl204 hu p6
    let p22 := of_not_ne (fun hu => cl10 p20 p21 hu)
    let p23 := fun hu => cl525 hu a3
    let p24 := fun hu => cl342 a1 hu
    let p25 := of_not_ne (fun hu => cl527 hu p9 p24 a3)
    let p26 := fun hu => cl265 hu p25
    let p27 := of_not_ne (fun hu => cl34 hu p23 p26)
    let p28 := fun hu => cl260 p27 hu
    let p29 := fun hu => cl336 a1 hu
    let p30 := of_not_ne (fun hu => cl126 p28 p29 hu)
    let p31 := fun hu => cl292 hu p30
    let p32 := fun hu => cl345 a1 hu
    let p33 := fun hu => cl339 a1 hu
    let p34 := fun hu => cl533 hu p31 p12 p32 p33 a3
    let p35 := fun hu => cl288 hu a1
    let p36 := of_not_ne (fun hu => cl438 p22 hu p34 p35)
    let p37 := of_not_ne (fun hu => cl439 p36 p34 hu)
    let p38 := fun hu => cl92 p37 hu
    let p39 := fun hu => cl173 a3 hu
    let p40 := of_not_ne (fun hu => cl522 a1 p12 p38 a2 hu p10 p26 p39)
    let p41 := fun hu => cl217 hu p40
    let p42 := of_not_ne (fun hu => cl18 hu p14 p41)
    let p43 := fun hu => cl218 p42 hu
    let p44 := fun hu => cl176 a3 hu
    let p45 := fun hu => cl256 p40 hu
    let p46 := of_not_ne (fun hu => cl150 p44 hu p45)
    let p47 := fun hu => cl294 hu p46
    cl50 p43 p47 p31
  have cl540 : col 12 = 0 → col 17 = 1 → col 25 ≠ 0 → col 34 = 2 → col 36 ≠ 1 → col 31 ≠ 1 → col 27 ≠ 1 → col 3 ≠ 1 → col 29 ≠ 0 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl419 hu
    let p2 := fun hu => cl218 hu a0
    let p3 := fun hu => cl225 hu a1
    let p4 := of_not_ne (fun hu => cl18 p2 p3 hu)
    let p5 := fun hu => cl223 p4 hu
    let p6 := of_not_ne (fun hu => cl62 hu p1 p5)
    let p7 := fun hu => cl314 p6 hu
    let p8 := fun hu => cl354 a1 hu
    let p9 := of_not_ne (fun hu => cl90 p7 p8 hu)
    let p10 := fun hu => cl382 p9 hu
    let p11 := of_not_ne (fun hu => cl130 hu p0 p10)
    let p12 := fun hu => cl281 hu p11
    let p13 := fun hu => cl290 a0 hu
    let p14 := of_not_ne (fun hu => cl126 p13 a5 hu)
    let p15 := fun hu => cl262 hu p14
    let p16 := fun hu => cl452 hu a9 p15 a4
    let p17 := of_not_ne (fun hu => cl432 a3 a2 p16 a8 a6 a7 hu)
    let p18 := fun hu => cl238 p17 hu
    let p19 := of_not_ne (fun hu => cl74 a9 hu p18)
    let p20 := fun hu => cl183 hu p19
    let p21 := of_not_ne (fun hu => cl6 hu p20 p16)
    let p22 := fun hu => cl185 p21 hu
    let p23 := fun hu => cl388 hu a3
    let p24 := of_not_ne (fun hu => cl98 p22 hu p23)
    let p25 := fun hu => cl231 hu p24
    let p26 := fun hu => cl455 hu a6 p22 p16
    let p27 := of_not_ne (fun hu => cl22 hu p25 p26)
    let p28 := fun hu => cl227 p27 hu
    let p29 := fun hu => cl373 hu a3
    let p30 := of_not_ne (fun hu => cl82 p28 hu p29)
    let p31 := fun hu => cl279 hu p30
    let p32 := fun hu => cl206 hu p27
    let p33 := of_not_ne (fun hu => cl14 p32 a7 hu)
    let p34 := fun hu => cl211 p33 hu
    cl42 p12 p31 p34
  have cl541 : col 17 = 1 → col 12 ≠ 2 → col 16 = 1 → col 29 ≠ 0 → col 0 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl419 hu
    let p2 := fun hu => cl176 a4 hu
    let p3 := of_not_ne (fun hu => cl539 hu a2 a3 a4)
    let p4 := fun hu => cl388 hu p3
    let p5 := fun hu => cl535 hu p4 a2 a3 a4
    let p6 := fun hu => cl342 a2 hu
    let p7 := fun hu => cl336 a2 hu
    let p8 := fun hu => cl330 a2 hu
    let p9 := fun hu => cl213 hu a2
    let p10 := fun hu => cl170 a4 hu
    let p11 := fun hu => cl540 hu a0 p5 p3 p6 p7 p8 p9 a3 p10
    let p12 := of_not_ne (fun hu => cl50 p11 hu a1)
    let p13 := fun hu => cl294 p12 hu
    let p14 := of_not_ne (fun hu => cl150 p2 p13 hu)
    let p15 := fun hu => cl256 hu p14
    let p16 := fun hu => cl339 a2 hu
    let p17 := fun hu => cl173 a4 hu
    let p18 := fun hu => cl449 hu p15 p16 p17
    let p19 := fun hu => cl225 hu a0
    let p20 := fun hu => cl446 hu p18 p15 p19
    let p21 := of_not_ne (fun hu => cl62 hu p1 p20)
    let p22 := fun hu => cl314 p21 hu
    let p23 := fun hu => cl354 a0 hu
    let p24 := of_not_ne (fun hu => cl90 p22 p23 hu)
    let p25 := fun hu => cl382 p24 hu
    let p26 := of_not_ne (fun hu => cl130 hu p0 p25)
    let p27 := fun hu => cl281 hu p26
    let p28 := fun hu => cl268 hu p14
    let p29 := fun hu => cl452 hu p10 p28 p6
    let p30 := of_not_ne (fun hu => cl432 p3 p5 p29 a3 p8 p9 hu)
    let p31 := fun hu => cl238 p30 hu
    let p32 := of_not_ne (fun hu => cl74 p10 hu p31)
    let p33 := fun hu => cl183 hu p32
    let p34 := of_not_ne (fun hu => cl6 hu p33 p29)
    let p35 := fun hu => cl185 p34 hu
    let p36 := of_not_ne (fun hu => cl98 p35 hu p4)
    let p37 := fun hu => cl231 hu p36
    let p38 := fun hu => cl455 hu p8 p35 p29
    let p39 := of_not_ne (fun hu => cl22 hu p37 p38)
    let p40 := fun hu => cl227 p39 hu
    let p41 := fun hu => cl373 hu p3
    let p42 := of_not_ne (fun hu => cl82 p40 hu p41)
    let p43 := fun hu => cl279 hu p42
    let p44 := fun hu => cl206 hu p39
    let p45 := of_not_ne (fun hu => cl14 p44 p9 hu)
    let p46 := fun hu => cl211 p45 hu
    cl42 p27 p43 p46
  have cl542 : col 5 = 0 → col 25 ≠ 0 → col 20 ≠ 2 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl227 a0 hu
    let p1 := of_not_ne (fun hu => cl82 p0 hu a2)
    let p2 := fun hu => cl279 hu p1
    let p3 := fun hu => cl206 hu a0
    let p4 := of_not_ne (fun hu => cl14 p3 a3 hu)
    let p5 := fun hu => cl211 p4 hu
    let p6 := of_not_ne (fun hu => cl42 hu p2 p5)
    let p7 := fun hu => cl281 p6 hu
    let p8 := fun hu => cl423 hu
    let p9 := fun hu => cl369 p1 hu
    let p10 := of_not_ne (fun hu => cl102 a1 p9 hu)
    let p11 := fun hu => cl391 p10 hu
    cl130 p7 p8 p11
  have cl543 : col 20 = 1 → col 12 ≠ 2 → col 16 = 1 → col 29 ≠ 0 → col 0 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl170 a4 hu
    let p1 := fun hu => cl531 hu a2 a3 a4
    let p2 := fun hu => cl345 a2 hu
    let p3 := fun hu => cl339 a2 hu
    let p4 := fun hu => cl533 hu a1 p1 p2 p3 a4
    let p5 := fun hu => cl541 hu a1 a2 a3 a4
    let p6 := of_not_ne (fun hu => cl70 hu p5 p1)
    let p7 := fun hu => cl353 p6 hu
    let p8 := fun hu => cl439 hu p4 p7
    let p9 := fun hu => cl369 a0 hu
    let p10 := of_not_ne (fun hu => cl102 p8 p9 hu)
    let p11 := fun hu => cl519 p10 a2 p8 a3 hu
    let p12 := of_not_ne (fun hu => cl74 p0 hu p11)
    let p13 := fun hu => cl330 a2 hu
    let p14 := fun hu => cl85 a0 hu
    let p15 := fun hu => cl213 hu a2
    let p16 := fun hu => cl542 hu p8 p14 p15
    let p17 := fun hu => cl228 hu a0
    let p18 := of_not_ne (fun hu => cl22 p16 p17 hu)
    let p19 := fun hu => cl235 p18 hu
    let p20 := of_not_ne (fun hu => cl110 hu p13 p19)
    let p21 := fun hu => cl188 hu p20
    let p22 := fun hu => cl183 hu p12
    let p23 := of_not_ne (fun hu => cl6 p21 p22 hu)
    let p24 := fun hu => cl342 a2 hu
    let p25 := of_not_ne (fun hu => cl452 p23 p0 hu p24)
    let p26 := fun hu => cl36 hu p25
    let p27 := fun hu => cl268 p25 hu
    let p28 := fun hu => cl336 a2 hu
    let p29 := fun hu => cl4 a4 hu
    cl437 p12 p26 p27 p28 a1 p29
  have cl544 : col 18 = 1 → col 1 ≠ 0 → col 12 ≠ 2 → col 16 = 1 → col 0 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl183 hu a0
    let p1 := of_not_ne (fun hu => cl6 a1 p0 hu)
    let p2 := fun hu => cl75 hu a0
    let p3 := fun hu => cl342 a3 hu
    let p4 := of_not_ne (fun hu => cl452 p1 p2 hu p3)
    let p5 := fun hu => cl36 hu p4
    let p6 := fun hu => cl268 p4 hu
    let p7 := fun hu => cl336 a3 hu
    let p8 := fun hu => cl4 a4 hu
    cl437 a0 p5 p6 p7 a2 p8
  have cl545 : col 18 = 2 → col 10 ≠ 0 → col 13 ≠ 2 → col 25 ≠ 0 → col 16 = 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl238 hu a0
    cl490 a0 a1 a3 a2 a5 a4 p0
  have cl546 : col 1 = 0 → col 5 ≠ 0 → col 24 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl185 a0 hu
    let p1 := fun hu => cl8 a0 hu
    let p2 := fun hu => cl455 hu a3 p0 p1
    let p3 := of_not_ne (fun hu => cl22 a1 hu p2)
    let p4 := of_not_ne (fun hu => cl98 p0 hu a2)
    cl231 p3 p4
  have cl547 : col 12 ≠ 2 → col 16 = 1 → col 29 ≠ 0 → col 0 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl170 a3 hu
    let p1 := fun hu => cl531 hu a1 a2 a3
    let p2 := fun hu => cl345 a1 hu
    let p3 := fun hu => cl339 a1 hu
    let p4 := fun hu => cl533 hu a0 p1 p2 p3 a3
    let p5 := fun hu => cl541 hu a0 a1 a2 a3
    let p6 := of_not_ne (fun hu => cl70 hu p5 p1)
    let p7 := fun hu => cl353 p6 hu
    let p8 := fun hu => cl439 hu p4 p7
    let p9 := of_not_ne (fun hu => cl539 hu a1 a2 a3)
    let p10 := fun hu => cl373 hu p9
    let p11 := fun hu => cl213 hu a1
    let p12 := fun hu => cl542 hu p8 p10 p11
    let p13 := fun hu => cl388 hu p9
    let p14 := fun hu => cl330 a1 hu
    let p15 := fun hu => cl546 hu p12 p13 p14
    let p16 := fun hu => cl544 hu p15 a0 a1 a3
    let p17 := fun hu => cl543 hu a0 a1 a2 a3
    let p18 := of_not_ne (fun hu => cl82 hu p17 p10)
    let p19 := fun hu => cl278 hu p18
    let p20 := fun hu => cl545 hu p19 p4 p8 a1 a2
    cl74 p0 p16 p20
  have cl548 : col 16 = 1 → col 29 ≠ 0 → col 0 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl539 hu a0 a1 a2)
    let p1 := fun hu => cl388 hu p0
    let p2 := fun hu => cl535 hu p1 a0 a1 a2
    let p3 := fun hu => cl373 hu p0
    let p4 := fun hu => cl141 hu p0
    let p5 := fun hu => cl351 a0 hu
    let p6 := of_not_ne (fun hu => cl547 hu a0 a1 a2)
    let p7 := fun hu => cl298 p6 hu
    let p8 := of_not_ne (fun hu => cl162 hu p5 p7)
    let p9 := fun hu => cl359 hu p8
    let p10 := fun hu => cl345 a0 hu
    let p11 := fun hu => cl288 hu a0
    let p12 := of_not_ne (fun hu => cl500 hu p2 p3 p4 p9 p10 p11)
    let p13 := fun hu => cl354 p12 hu
    let p14 := fun hu => cl225 hu p12
    let p15 := fun hu => cl220 hu p6
    let p16 := of_not_ne (fun hu => cl18 hu p14 p15)
    let p17 := fun hu => cl221 p16 hu
    let p18 := fun hu => cl419 hu
    let p19 := of_not_ne (fun hu => cl62 p17 p18 hu)
    let p20 := fun hu => cl316 p19 hu
    let p21 := of_not_ne (fun hu => cl90 hu p13 p20)
    let p22 := fun hu => cl380 p21 hu
    let p23 := fun hu => cl423 hu
    let p24 := of_not_ne (fun hu => cl130 p22 p23 hu)
    let p25 := fun hu => cl391 hu p24
    let p26 := of_not_ne (fun hu => cl102 p2 hu p25)
    let p27 := fun hu => cl198 hu p26
    let p28 := fun hu => cl299 hu p21
    cl498 p26 p27 p28 p3 p4 p11
  have cl549 : col 20 = 0 → col 24 ≠ 2 → col 16 = 0 → col 0 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl170 a3 hu
    let p1 := fun hu => cl227 hu a0
    let p2 := fun hu => cl212 hu a2
    let p3 := fun hu => cl278 hu a0
    let p4 := fun hu => cl272 hu a2
    let p5 := fun hu => cl417 hu
    let p6 := of_not_ne (fun hu => cl38 p4 p5 hu)
    let p7 := fun hu => cl271 p6 hu
    let p8 := of_not_ne (fun hu => cl42 p3 hu p7)
    let p9 := fun hu => cl210 hu p8
    let p10 := of_not_ne (fun hu => cl14 p2 p9 hu)
    let p11 := fun hu => cl208 p10 hu
    let p12 := of_not_ne (fun hu => cl22 p1 hu p11)
    let p13 := fun hu => cl234 p12 hu
    let p14 := fun hu => cl546 hu p1 a1 p13
    let p15 := fun hu => cl329 a2 hu
    let p16 := of_not_ne (fun hu => cl110 p15 p13 hu)
    let p17 := fun hu => cl190 hu p16
    let p18 := of_not_ne (fun hu => cl6 p14 hu p17)
    let p19 := fun hu => cl183 p18 hu
    let p20 := fun hu => cl231 p12 hu
    let p21 := of_not_ne (fun hu => cl98 hu p20 a1)
    let p22 := fun hu => cl239 hu p21
    let p23 := fun hu => cl179 a3 hu
    let p24 := fun hu => cl496 a2 p0 hu
    let p25 := of_not_ne (fun hu => cl166 p23 hu p24)
    let p26 := fun hu => cl246 hu p25
    let p27 := of_not_ne (fun hu => cl26 p22 p26 hu)
    let p28 := fun hu => cl238 p27 hu
    cl74 p0 p19 p28
  have cl550 : col 20 = 1 → col 25 ≠ 0 → col 10 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl279 hu a0
    let p1 := of_not_ne (fun hu => cl42 hu p0 a2)
    let p2 := fun hu => cl281 p1 hu
    let p3 := fun hu => cl423 hu
    let p4 := fun hu => cl369 a0 hu
    let p5 := of_not_ne (fun hu => cl102 a1 p4 hu)
    let p6 := fun hu => cl391 p5 hu
    cl130 p2 p3 p6
  have cl551 : col 25 ≠ 0 → col 29 ≠ 0 → col 0 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl548 hu a1 a2
    let p1 := fun hu => cl514 hu a2
    let p2 := of_not_ne (fun hu => cl66 hu p0 p1)
    let p3 := fun hu => cl272 hu p2
    let p4 := fun hu => cl417 hu
    let p5 := of_not_ne (fun hu => cl38 p3 p4 hu)
    let p6 := fun hu => cl271 p5 hu
    let p7 := fun hu => cl550 hu a0 p6
    let p8 := fun hu => cl332 p2 hu
    let p9 := fun hu => cl326 p2 hu
    let p10 := fun hu => cl179 a2 hu
    let p11 := fun hu => cl506 hu
    let p12 := of_not_ne (fun hu => cl166 p10 hu p11)
    let p13 := fun hu => cl378 hu p12
    let p14 := of_not_ne (fun hu => cl86 p9 p13 hu)
    let p15 := fun hu => cl376 p14 hu
    let p16 := of_not_ne (fun hu => cl118 a1 hu p15)
    let p17 := fun hu => cl396 hu p16
    let p18 := of_not_ne (fun hu => cl114 p8 p17 hu)
    let p19 := fun hu => cl202 hu p18
    let p20 := fun hu => cl516 hu p7 p19 a0
    let p21 := fun hu => cl399 p16 hu
    let p22 := of_not_ne (fun hu => cl138 p20 p21 hu)
    let p23 := fun hu => cl388 hu p22
    let p24 := fun hu => cl549 hu p23 p2 a2
    let p25 := fun hu => cl373 hu p22
    cl82 p24 p7 p25
  have cl552 : col 29 ≠ 0 → col 0 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl176 a1 hu
    let p1 := of_not_ne (fun hu => cl551 hu a0 a1)
    let p2 := fun hu => cl548 hu a0 a1
    let p3 := fun hu => cl514 hu a1
    let p4 := of_not_ne (fun hu => cl66 hu p2 p3)
    let p5 := fun hu => cl302 hu p1
    let p6 := fun hu => cl197 hu p1
    let p7 := fun hu => cl179 a1 hu
    let p8 := fun hu => cl506 hu
    let p9 := of_not_ne (fun hu => cl166 p7 hu p8)
    let p10 := fun hu => cl378 hu p9
    let p11 := of_not_ne (fun hu => cl524 p4 hu p5 p6 a0 p10)
    let p12 := fun hu => cl307 hu p11
    let p13 := of_not_ne (fun hu => cl439 p1 p12 hu)
    let p14 := fun hu => cl353 hu p13
    let p15 := fun hu => cl358 hu p11
    let p16 := of_not_ne (fun hu => cl70 p14 hu p15)
    let p17 := fun hu => cl225 hu p16
    let p18 := fun hu => cl314 hu p13
    let p19 := fun hu => cl419 hu
    let p20 := of_not_ne (fun hu => cl62 p18 p19 hu)
    let p21 := fun hu => cl223 hu p20
    let p22 := of_not_ne (fun hu => cl18 hu p17 p21)
    let p23 := fun hu => cl218 p22 hu
    let p24 := fun hu => cl350 p4 hu
    let p25 := fun hu => cl360 p16 hu
    let p26 := of_not_ne (fun hu => cl162 p24 p25 hu)
    let p27 := fun hu => cl298 hu p26
    let p28 := of_not_ne (fun hu => cl50 p23 hu p27)
    let p29 := fun hu => cl294 p28 hu
    let p30 := fun hu => cl215 p22 hu
    let p31 := fun hu => cl173 a1 hu
    let p32 := fun hu => cl347 p4 hu
    let p33 := fun hu => cl411 hu p9
    let p34 := of_not_ne (fun hu => cl158 p32 p33 hu)
    let p35 := fun hu => cl406 hu p34
    let p36 := of_not_ne (fun hu => cl122 p31 hu p35)
    let p37 := fun hu => cl249 hu p36
    let p38 := of_not_ne (fun hu => cl30 p30 p37 hu)
    let p39 := fun hu => cl256 p38 hu
    cl150 p0 p29 p39
  have cl553 : col 4 = 0 → col 12 ≠ 2 → col 7 ≠ 1 → col 37 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl218 a0 hu
    let p1 := of_not_ne (fun hu => cl50 p0 hu a1)
    let p2 := fun hu => cl294 p1 hu
    let p3 := fun hu => cl215 a0 hu
    let p4 := of_not_ne (fun hu => cl30 p3 a2 hu)
    let p5 := fun hu => cl256 p4 hu
    cl150 a3 p2 p5
  have cl554 : col 34 = 1 → col 27 ≠ 0 → col 20 ≠ 0 → col 0 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl387 hu a0
    let p1 := of_not_ne (fun hu => cl552 hu a3)
    let p2 := fun hu => cl242 hu p1
    let p3 := fun hu => cl179 a3 hu
    let p4 := fun hu => cl506 hu
    let p5 := of_not_ne (fun hu => cl166 p3 hu p4)
    let p6 := fun hu => cl246 hu p5
    let p7 := of_not_ne (fun hu => cl26 p2 p6 hu)
    let p8 := fun hu => cl241 p7 hu
    let p9 := of_not_ne (fun hu => cl98 hu p0 p8)
    let p10 := fun hu => cl230 hu p9
    let p11 := fun hu => cl372 hu a0
    let p12 := of_not_ne (fun hu => cl82 a2 p11 hu)
    let p13 := fun hu => cl229 hu p12
    let p14 := of_not_ne (fun hu => cl22 p10 hu p13)
    let p15 := fun hu => cl234 p14 hu
    let p16 := fun hu => cl185 hu p9
    let p17 := fun hu => cl170 a3 hu
    let p18 := fun hu => cl238 p7 hu
    let p19 := of_not_ne (fun hu => cl74 p17 hu p18)
    let p20 := fun hu => cl183 hu p19
    let p21 := of_not_ne (fun hu => cl6 p16 p20 hu)
    let p22 := fun hu => cl190 p21 hu
    cl110 a1 p15 p22
  have cl555 : col 16 = 0 → col 25 = 0 → col 0 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl287 hu a0
    let p1 := fun hu => cl197 hu a1
    let p2 := of_not_ne (fun hu => cl552 hu a2)
    let p3 := fun hu => cl398 p2 hu
    let p4 := fun hu => cl329 a0 hu
    let p5 := fun hu => cl368 hu a1
    let p6 := fun hu => cl554 hu p4 p5 a2
    let p7 := of_not_ne (fun hu => cl138 p3 p6 hu)
    let p8 := fun hu => cl205 hu p7
    let p9 := of_not_ne (fun hu => cl10 p1 hu p8)
    let p10 := fun hu => cl195 p9 hu
    let p11 := of_not_ne (fun hu => cl46 p0 p10 hu)
    let p12 := fun hu => cl286 p11 hu
    let p13 := of_not_ne (fun hu => cl439 a1 p12 hu)
    let p14 := fun hu => cl353 hu p13
    let p15 := fun hu => cl344 a0 hu
    let p16 := fun hu => cl302 hu a1
    let p17 := of_not_ne (fun hu => cl54 p16 hu p12)
    let p18 := fun hu => cl306 p17 hu
    let p19 := of_not_ne (fun hu => cl154 p15 p18 hu)
    let p20 := fun hu => cl358 hu p19
    let p21 := of_not_ne (fun hu => cl70 p14 hu p20)
    let p22 := fun hu => cl225 hu p21
    let p23 := fun hu => cl314 hu p13
    let p24 := fun hu => cl419 hu
    let p25 := of_not_ne (fun hu => cl62 p23 p24 hu)
    let p26 := fun hu => cl223 hu p25
    let p27 := of_not_ne (fun hu => cl18 hu p22 p26)
    let p28 := fun hu => cl350 a0 hu
    let p29 := fun hu => cl360 p21 hu
    let p30 := of_not_ne (fun hu => cl162 p28 p29 hu)
    let p31 := fun hu => cl298 hu p30
    let p32 := fun hu => cl173 a2 hu
    let p33 := fun hu => cl347 a0 hu
    let p34 := fun hu => cl179 a2 hu
    let p35 := fun hu => cl170 a2 hu
    let p36 := fun hu => cl496 a0 p35 hu
    let p37 := of_not_ne (fun hu => cl166 p34 hu p36)
    let p38 := fun hu => cl411 hu p37
    let p39 := of_not_ne (fun hu => cl158 p33 p38 hu)
    let p40 := fun hu => cl406 hu p39
    let p41 := of_not_ne (fun hu => cl122 p32 hu p40)
    let p42 := fun hu => cl249 hu p41
    let p43 := fun hu => cl176 a2 hu
    cl553 p27 p31 p42 p43
  have cl556 : col 4 = 0 → col 4 ≠ 1 → col 25 = 0 → col 0 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl221 a0 hu
    let p1 := fun hu => cl419 hu
    let p2 := of_not_ne (fun hu => cl62 p0 p1 hu)
    let p3 := fun hu => cl525 hu a3
    let p4 := fun hu => cl368 hu a2
    let p5 := of_not_ne (fun hu => cl552 hu a3)
    let p6 := fun hu => cl398 p5 hu
    let p7 := fun hu => cl197 hu a2
    let p8 := fun hu => cl395 hu p5
    let p9 := fun hu => cl555 hu a2 a3
    let p10 := fun hu => cl514 hu a3
    let p11 := of_not_ne (fun hu => cl66 p9 hu p10)
    let p12 := fun hu => cl333 p11 hu
    let p13 := of_not_ne (fun hu => cl114 p8 p12 hu)
    let p14 := fun hu => cl202 hu p13
    let p15 := of_not_ne (fun hu => cl10 p7 hu p14)
    let p16 := fun hu => cl204 p15 hu
    let p17 := of_not_ne (fun hu => cl138 p6 p16 hu)
    let p18 := fun hu => cl373 hu p17
    let p19 := of_not_ne (fun hu => cl82 p4 hu p18)
    let p20 := fun hu => cl228 hu p19
    let p21 := fun hu => cl213 hu p11
    let p22 := fun hu => cl526 hu a2 p21
    let p23 := of_not_ne (fun hu => cl22 hu p20 p22)
    let p24 := fun hu => cl233 p23 hu
    let p25 := fun hu => cl330 p11 hu
    let p26 := of_not_ne (fun hu => cl110 p24 p25 hu)
    let p27 := fun hu => cl190 hu p26
    let p28 := fun hu => cl342 p11 hu
    let p29 := of_not_ne (fun hu => cl527 hu p27 p28 a3)
    let p30 := fun hu => cl265 hu p29
    let p31 := of_not_ne (fun hu => cl34 hu p3 p30)
    let p32 := fun hu => cl260 p31 hu
    let p33 := fun hu => cl336 p11 hu
    let p34 := of_not_ne (fun hu => cl126 p32 p33 hu)
    let p35 := fun hu => cl292 hu p34
    let p36 := fun hu => cl176 a3 hu
    let p37 := of_not_ne (fun hu => cl553 a0 p35 hu p36)
    let p38 := fun hu => cl33 p37 hu
    let p39 := of_not_ne (fun hu => cl446 p2 hu p38 a1)
    let p40 := fun hu => cl339 p11 hu
    let p41 := fun hu => cl173 a3 hu
    cl449 p39 p38 p40 p41
  have cl557 : col 4 = 2 → col 25 = 0 → col 0 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl419 hu
    let p1 := fun hu => cl223 a0 hu
    let p2 := of_not_ne (fun hu => cl62 hu p0 p1)
    let p3 := fun hu => cl314 p2 hu
    let p4 := of_not_ne (fun hu => cl439 a1 hu p3)
    let p5 := fun hu => cl220 a0 hu
    let p6 := fun hu => cl226 a0 hu
    let p7 := fun hu => cl555 hu a1 a2
    let p8 := fun hu => cl514 hu a2
    let p9 := of_not_ne (fun hu => cl66 p7 hu p8)
    let p10 := fun hu => cl345 p9 hu
    let p11 := fun hu => cl339 p9 hu
    cl533 p4 p5 p6 p10 p11 a2
  have cl558 : col 4 ≠ 1 → col 25 = 0 → col 0 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl556 hu a0 a1 a2
    let p1 := fun hu => cl557 hu a1 a2
    cl18 p0 a0 p1
  have cl559 : col 25 = 0 → col 0 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl525 hu a1
    let p1 := fun hu => cl368 hu a0
    let p2 := of_not_ne (fun hu => cl552 hu a1)
    let p3 := fun hu => cl398 p2 hu
    let p4 := fun hu => cl197 hu a0
    let p5 := fun hu => cl395 hu p2
    let p6 := fun hu => cl555 hu a0 a1
    let p7 := fun hu => cl514 hu a1
    let p8 := of_not_ne (fun hu => cl66 p6 hu p7)
    let p9 := fun hu => cl333 p8 hu
    let p10 := of_not_ne (fun hu => cl114 p5 p9 hu)
    let p11 := fun hu => cl202 hu p10
    let p12 := of_not_ne (fun hu => cl10 p4 hu p11)
    let p13 := fun hu => cl204 p12 hu
    let p14 := of_not_ne (fun hu => cl138 p3 p13 hu)
    let p15 := fun hu => cl373 hu p14
    let p16 := of_not_ne (fun hu => cl82 p1 hu p15)
    let p17 := fun hu => cl228 hu p16
    let p18 := fun hu => cl213 hu p8
    let p19 := fun hu => cl526 hu a0 p18
    let p20 := of_not_ne (fun hu => cl22 hu p17 p19)
    let p21 := fun hu => cl233 p20 hu
    let p22 := fun hu => cl330 p8 hu
    let p23 := of_not_ne (fun hu => cl110 p21 p22 hu)
    let p24 := fun hu => cl190 hu p23
    let p25 := fun hu => cl342 p8 hu
    let p26 := of_not_ne (fun hu => cl527 hu p24 p25 a1)
    let p27 := fun hu => cl265 hu p26
    let p28 := of_not_ne (fun hu => cl34 hu p0 p27)
    let p29 := fun hu => cl260 p28 hu
    let p30 := fun hu => cl336 p8 hu
    let p31 := of_not_ne (fun hu => cl126 p29 p30 hu)
    let p32 := fun hu => cl292 hu p31
    let p33 := of_not_ne (fun hu => cl558 hu a0 a1)
    let p34 := fun hu => cl225 p33 hu
    let p35 := fun hu => cl339 p8 hu
    let p36 := fun hu => cl528 p32 hu p34 p35 a1
    let p37 := fun hu => cl351 p8 hu
    let p38 := of_not_ne (fun hu => cl162 p36 p37 hu)
    let p39 := fun hu => cl361 hu p38
    let p40 := fun hu => cl345 p8 hu
    let p41 := fun hu => cl533 hu p32 p39 p40 p35 a1
    let p42 := of_not_ne (fun hu => cl70 hu p34 p39)
    let p43 := fun hu => cl353 p42 hu
    cl439 a0 p41 p43
  have cl560 : col 16 = 1 → col 12 ≠ 2 → col 0 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl170 a2 hu
    let p1 := of_not_ne (fun hu => cl552 hu a2)
    let p2 := fun hu => cl242 hu p1
    let p3 := fun hu => cl179 a2 hu
    let p4 := fun hu => cl491 a1 hu
    let p5 := of_not_ne (fun hu => cl166 p3 hu p4)
    let p6 := fun hu => cl246 hu p5
    let p7 := of_not_ne (fun hu => cl26 p2 p6 hu)
    let p8 := fun hu => cl238 p7 hu
    let p9 := of_not_ne (fun hu => cl74 p0 hu p8)
    let p10 := of_not_ne (fun hu => cl544 p9 hu a1 a0 a2)
    let p11 := fun hu => cl241 p7 hu
    let p12 := fun hu => cl330 a0 hu
    let p13 := of_not_ne (fun hu => cl546 p10 hu p11 p12)
    let p14 := fun hu => cl559 hu a2
    let p15 := fun hu => cl213 hu a0
    let p16 := of_not_ne (fun hu => cl542 p13 p14 hu p15)
    let p17 := fun hu => cl398 p1 hu
    let p18 := fun hu => cl188 p10 hu
    let p19 := fun hu => cl227 p13 hu
    let p20 := fun hu => cl554 hu p18 p19 a2
    let p21 := of_not_ne (fun hu => cl138 p17 p20 hu)
    cl373 p16 p21
  have cl561 : col 16 = 0 → col 0 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl552 hu a1)
    let p1 := fun hu => cl242 hu p0
    let p2 := fun hu => cl179 a1 hu
    let p3 := fun hu => cl170 a1 hu
    let p4 := fun hu => cl496 a0 p3 hu
    let p5 := of_not_ne (fun hu => cl166 p2 hu p4)
    let p6 := fun hu => cl246 hu p5
    let p7 := of_not_ne (fun hu => cl26 p1 p6 hu)
    let p8 := fun hu => cl241 p7 hu
    let p9 := fun hu => cl549 hu p8 a0 a1
    let p10 := fun hu => cl559 hu a1
    let p11 := fun hu => cl272 hu a0
    let p12 := fun hu => cl417 hu
    let p13 := of_not_ne (fun hu => cl38 p11 p12 hu)
    let p14 := fun hu => cl271 p13 hu
    let p15 := fun hu => cl550 hu p10 p14
    let p16 := of_not_ne (fun hu => cl82 p9 p15 hu)
    let p17 := fun hu => cl398 p0 hu
    let p18 := fun hu => cl329 a0 hu
    let p19 := fun hu => cl554 hu p18 p9 a1
    let p20 := of_not_ne (fun hu => cl138 p17 p19 hu)
    cl373 p16 p20
  have cl562 : col 17 ≠ 1 → col 0 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl559 hu a1
    let p1 := fun hu => cl561 hu a1
    let p2 := fun hu => cl514 hu a1
    let p3 := of_not_ne (fun hu => cl66 p1 hu p2)
    let p4 := fun hu => cl345 p3 hu
    let p5 := fun hu => cl351 p3 hu
    let p6 := of_not_ne (fun hu => cl560 p3 hu a1)
    let p7 := fun hu => cl298 p6 hu
    let p8 := of_not_ne (fun hu => cl162 hu p5 p7)
    let p9 := fun hu => cl359 hu p8
    let p10 := of_not_ne (fun hu => cl70 p9 a0 hu)
    let p11 := fun hu => cl358 p10 hu
    let p12 := of_not_ne (fun hu => cl154 hu p4 p11)
    let p13 := fun hu => cl305 hu p12
    let p14 := fun hu => cl499 hu p13 p11 a0
    let p15 := of_not_ne (fun hu => cl102 p0 hu p14)
    let p16 := fun hu => cl198 hu p15
    let p17 := of_not_ne (fun hu => cl552 hu a1)
    let p18 := fun hu => cl395 hu p17
    let p19 := fun hu => cl333 p3 hu
    let p20 := of_not_ne (fun hu => cl114 p18 p19 hu)
    let p21 := fun hu => cl202 hu p20
    let p22 := of_not_ne (fun hu => cl10 hu p16 p21)
    let p23 := fun hu => cl194 p22 hu
    let p24 := fun hu => cl288 hu p3
    let p25 := fun hu => cl303 hu p15
    let p26 := of_not_ne (fun hu => cl54 p13 p25 hu)
    let p27 := fun hu => cl286 hu p26
    cl46 p23 p24 p27
  have cl563 : col 0 = 0 → False := fun a0 =>
    let p0 := fun hu => cl559 hu a0
    let p1 := of_not_ne (fun hu => cl562 hu a0)
    let p2 := fun hu => cl354 p1 hu
    let p3 := fun hu => cl225 hu p1
    let p4 := fun hu => cl561 hu a0
    let p5 := fun hu => cl514 hu a0
    let p6 := of_not_ne (fun hu => cl66 p4 hu p5)
    let p7 := of_not_ne (fun hu => cl560 p6 hu a0)
    let p8 := fun hu => cl220 hu p7
    let p9 := of_not_ne (fun hu => cl18 hu p3 p8)
    let p10 := fun hu => cl221 p9 hu
    let p11 := fun hu => cl419 hu
    let p12 := of_not_ne (fun hu => cl62 p10 p11 hu)
    let p13 := fun hu => cl316 p12 hu
    let p14 := of_not_ne (fun hu => cl90 hu p2 p13)
    let p15 := fun hu => cl380 p14 hu
    let p16 := fun hu => cl423 hu
    let p17 := of_not_ne (fun hu => cl130 p15 p16 hu)
    let p18 := fun hu => cl391 hu p17
    let p19 := of_not_ne (fun hu => cl102 p0 hu p18)
    let p20 := fun hu => cl198 hu p19
    let p21 := of_not_ne (fun hu => cl552 hu a0)
    let p22 := fun hu => cl395 hu p21
    let p23 := fun hu => cl333 p6 hu
    let p24 := of_not_ne (fun hu => cl114 p22 p23 hu)
    let p25 := fun hu => cl202 hu p24
    let p26 := of_not_ne (fun hu => cl10 hu p20 p25)
    let p27 := fun hu => cl194 p26 hu
    let p28 := fun hu => cl288 hu p6
    let p29 := fun hu => cl299 hu p14
    let p30 := fun hu => cl303 hu p19
    let p31 := of_not_ne (fun hu => cl54 p29 p30 hu)
    let p32 := fun hu => cl286 hu p31
    cl46 p27 p28 p32
  have cl564 : col 2 = 0 → col 15 = 2 → col 16 ≠ 0 → col 13 = 2 → col 4 ≠ 1 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl194 a0 hu
    let p2 := fun hu => cl286 hu a3
    let p3 := of_not_ne (fun hu => cl46 p1 hu p2)
    let p4 := fun hu => cl288 p3 hu
    let p5 := of_not_ne (fun hu => cl66 a2 p4 hu)
    let p6 := fun hu => cl325 p5 hu
    let p7 := of_not_ne (fun hu => cl78 hu p0 p6)
    let p8 := fun hu => cl365 p7 hu
    let p9 := of_not_ne (fun hu => cl446 a1 p8 hu a4)
    let p10 := of_not_ne (fun hu => cl487 p9 p5 hu)
    let p11 := fun hu => cl405 p10 hu
    let p12 := fun hu => cl349 p5 hu
    let p13 := of_not_ne (fun hu => cl158 hu p11 p12)
    let p14 := fun hu => cl410 p13 hu
    let p15 := fun hu => cl506 hu
    let p16 := of_not_ne (fun hu => cl166 p14 hu p15)
    let p17 := fun hu => cl378 hu p16
    let p18 := fun hu => cl328 p5 hu
    let p19 := of_not_ne (fun hu => cl86 hu p17 p18)
    let p20 := fun hu => cl374 p19 hu
    let p21 := fun hu => cl200 a0 hu
    let p22 := fun hu => cl334 p5 hu
    let p23 := of_not_ne (fun hu => cl114 p21 hu p22)
    let p24 := fun hu => cl396 p23 hu
    let p25 := of_not_ne (fun hu => cl118 p20 p24 hu)
    let p26 := fun hu => cl400 p25 hu
    let p27 := fun hu => cl246 hu p16
    let p28 := fun hu => cl530 hu p26 p20 p27
    let p29 := fun hu => cl301 a3 hu
    let p30 := fun hu => cl244 hu p25
    let p31 := of_not_ne (fun hu => cl26 hu p27 p30)
    let p32 := fun hu => cl236 p31 hu
    let p33 := of_not_ne (fun hu => cl508 p28 p26 p29 hu p5 p32)
    let p34 := of_not_ne (fun hu => cl74 p32 hu a5)
    cl258 p33 p34
  have cl565 : col 16 = 2 → col 34 ≠ 2 → col 15 = 2 → col 20 ≠ 1 → col 22 ≠ 2 → col 4 ≠ 1 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl325 a0 hu
    let p2 := of_not_ne (fun hu => cl78 hu p0 p1)
    let p3 := fun hu => cl365 p2 hu
    let p4 := of_not_ne (fun hu => cl446 a2 p3 hu a5)
    let p5 := of_not_ne (fun hu => cl487 p4 a0 hu)
    let p6 := fun hu => cl405 p5 hu
    let p7 := fun hu => cl349 a0 hu
    let p8 := of_not_ne (fun hu => cl158 hu p6 p7)
    let p9 := fun hu => cl410 p8 hu
    let p10 := fun hu => cl506 hu
    let p11 := of_not_ne (fun hu => cl166 p9 hu p10)
    let p12 := fun hu => cl378 hu p11
    let p13 := fun hu => cl328 a0 hu
    let p14 := of_not_ne (fun hu => cl86 hu p12 p13)
    let p15 := fun hu => cl374 p14 hu
    let p16 := fun hu => cl246 hu p11
    let p17 := fun hu => cl530 hu a1 p15 p16
    let p18 := of_not_ne (fun hu => cl461 a3 hu p17 a1 a0)
    let p19 := fun hu => cl234 p18 hu
    let p20 := fun hu => cl331 a0 hu
    let p21 := of_not_ne (fun hu => cl110 hu p19 p20)
    let p22 := fun hu => cl188 hu p21
    let p23 := of_not_ne (fun hu => cl468 p17 a3 hu a1 a0)
    let p24 := fun hu => cl187 hu p23
    let p25 := of_not_ne (fun hu => cl6 p22 hu p24)
    let p26 := fun hu => cl241 hu p23
    let p27 := of_not_ne (fun hu => cl26 hu p16 p26)
    let p28 := fun hu => cl236 p27 hu
    let p29 := of_not_ne (fun hu => cl74 p28 hu a6)
    cl183 p25 p29
  have cl566 : col 8 = 0 → col 7 ≠ 1 → col 31 ≠ 1 → col 4 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl266 a0 hu
    let p1 := of_not_ne (fun hu => cl553 a3 hu a1 p0)
    let p2 := fun hu => cl260 a0 hu
    let p3 := of_not_ne (fun hu => cl126 p2 a2 hu)
    cl292 p1 p3
  have cl567 : col 1 = 2 → col 6 ≠ 1 → col 24 ≠ 0 → col 16 = 1 → col 2 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl330 a3 hu
    let p1 := fun hu => cl190 a0 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl233 hu p2
    let p4 := fun hu => cl187 a0 hu
    let p5 := of_not_ne (fun hu => cl98 a2 hu p4)
    let p6 := fun hu => cl231 hu p5
    let p7 := fun hu => cl387 p5 hu
    let p8 := fun hu => cl333 a3 hu
    let p9 := fun hu => cl202 a4 hu
    let p10 := of_not_ne (fun hu => cl114 hu p8 p9)
    let p11 := fun hu => cl395 p10 hu
    cl532 p3 a4 p6 p4 p7 a3 p11 a1
  have cl568 : col 8 = 0 → col 31 ≠ 1 → col 4 = 0 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl566 a0 hu a1 a2)
    let p1 := fun hu => cl266 a0 hu
    let p2 := of_not_ne (fun hu => cl150 p1 hu a3)
    cl255 p0 p2
  have cl570 : col 6 ≠ 1 → col 6 ≠ 0 → col 1 ≠ 0 → col 24 ≠ 0 → col 16 = 1 → col 2 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl567 hu a0 a3 a4 a5
    let p1 := of_not_ne (fun hu => cl6 a2 hu p0)
    let p2 := of_not_ne (fun hu => cl26 a1 a0 hu)
    let p3 := fun hu => cl241 p2 hu
    let p4 := of_not_ne (fun hu => cl98 a3 hu p3)
    cl186 p1 p4
  have cl571 : col 6 = 1 → col 29 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl246 a0 hu
    let p1 := fun hu => cl506 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl377 hu p2
    let p4 := fun hu => cl243 a0 hu
    let p5 := of_not_ne (fun hu => cl118 a1 p4 hu)
    let p6 := fun hu => cl376 hu p5
    cl86 p3 a2 p6
  have cl572 : col 1 ≠ 0 → col 24 ≠ 0 → col 16 = 1 → col 2 = 2 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl333 a2 hu
    let p1 := fun hu => cl202 a3 hu
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl395 p2 hu
    let p4 := fun hu => cl327 a2 hu
    let p5 := fun hu => cl571 hu p3 p4
    let p6 := of_not_ne (fun hu => cl570 p5 hu a0 a1 a2 a3)
    let p7 := fun hu => cl236 p6 hu
    let p8 := fun hu => cl567 hu p5 a1 a2 a3
    let p9 := of_not_ne (fun hu => cl6 a0 hu p8)
    let p10 := fun hu => cl183 p9 hu
    cl74 p7 p10 a4
  have cl573 : col 1 = 0 → col 8 ≠ 0 → col 36 ≠ 1 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl182 a0 hu
    let p1 := of_not_ne (fun hu => cl74 p0 hu a3)
    let p2 := fun hu => cl258 hu p1
    let p3 := fun hu => cl191 a0 hu
    let p4 := of_not_ne (fun hu => cl146 p3 a2 hu)
    let p5 := fun hu => cl265 hu p4
    cl34 a1 p2 p5
  have cl574 : col 38 = 0 → col 20 ≠ 1 → col 2 ≠ 1 → col 13 = 2 → col 17 ≠ 2 → col 4 ≠ 1 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl344 hu a0
    let p1 := fun hu => cl356 hu a0
    let p2 := of_not_ne (fun hu => cl70 p1 hu a4)
    let p3 := fun hu => cl354 p2 hu
    let p4 := fun hu => cl301 a3 hu
    let p5 := of_not_ne (fun hu => cl90 hu p3 p4)
    let p6 := fun hu => cl314 hu p5
    let p7 := fun hu => cl419 hu
    let p8 := of_not_ne (fun hu => cl62 p6 p7 hu)
    let p9 := fun hu => cl172 a6 hu
    let p10 := fun hu => cl564 hu p8 p0 a3 a5 p9
    let p11 := of_not_ne (fun hu => cl10 p10 a2 hu)
    let p12 := fun hu => cl205 p11 hu
    let p13 := fun hu => cl565 hu p12 p8 a1 p4 a5 p9
    let p14 := of_not_ne (fun hu => cl66 p0 hu p13)
    let p15 := fun hu => cl336 p14 hu
    let p16 := fun hu => cl223 hu p8
    let p17 := of_not_ne (fun hu => cl18 hu a5 p16)
    let p18 := fun hu => cl178 a6 hu
    let p19 := fun hu => cl568 hu p15 p17 p18
    let p20 := fun hu => cl342 p14 hu
    let p21 := fun hu => cl573 hu p19 p20 p9
    let p22 := of_not_ne (fun hu => cl572 p21 hu p14 p11 p9)
    let p23 := fun hu => cl333 p14 hu
    let p24 := fun hu => cl202 p11 hu
    let p25 := of_not_ne (fun hu => cl114 hu p23 p24)
    let p26 := fun hu => cl395 p25 hu
    let p27 := fun hu => cl327 p14 hu
    let p28 := fun hu => cl571 hu p26 p27
    cl530 p22 p12 p26 p28
  have cl575 : col 16 = 2 → col 31 ≠ 1 → col 35 ≠ 0 → col 12 ≠ 2 → col 7 ≠ 2 → col 38 ≠ 2 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl352 a0 hu
    let p1 := fun hu => cl470 hu a6 a2 a5 a3 a4 p0
    let p2 := of_not_ne (fun hu => cl50 hu p1 a3)
    let p3 := fun hu => cl337 a0 hu
    let p4 := of_not_ne (fun hu => cl126 hu a1 p3)
    cl290 p2 p4
  have cl576 : col 31 ≠ 1 → col 1 ≠ 0 → col 2 = 2 → col 24 ≠ 0 → col 35 ≠ 0 → col 12 ≠ 2 → col 7 ≠ 2 → col 4 ≠ 0 → col 16 ≠ 1 → col 38 ≠ 2 → col 13 ≠ 1 → col 13 ≠ 0 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => cl575 hu a0 a4 a5 a6 a9 a10
    let p1 := of_not_ne (fun hu => cl66 hu a8 p0)
    let p2 := fun hu => cl323 p1 hu
    let p3 := fun hu => cl420 hu
    let p4 := of_not_ne (fun hu => cl78 p2 p3 hu)
    let p5 := fun hu => cl367 p4 hu
    let p6 := fun hu => cl338 p1 hu
    let p7 := of_not_ne (fun hu => cl430 a6 a7 p5 p6 hu)
    let p8 := fun hu => cl249 hu p7
    let p9 := of_not_ne (fun hu => cl30 hu p8 a6)
    let p10 := fun hu => cl254 p9 hu
    let p11 := fun hu => cl178 a12 hu
    let p12 := of_not_ne (fun hu => cl150 p10 hu p11)
    let p13 := fun hu => cl267 hu p12
    let p14 := fun hu => cl335 p1 hu
    let p15 := of_not_ne (fun hu => cl126 p14 a0 hu)
    let p16 := fun hu => cl262 hu p15
    let p17 := of_not_ne (fun hu => cl34 hu p13 p16)
    let p18 := fun hu => cl257 p17 hu
    let p19 := fun hu => cl172 a12 hu
    let p20 := of_not_ne (fun hu => cl74 p18 hu p19)
    let p21 := fun hu => cl237 hu p20
    let p22 := fun hu => cl183 hu p20
    let p23 := of_not_ne (fun hu => cl6 a1 p22 hu)
    let p24 := fun hu => cl187 p23 hu
    let p25 := of_not_ne (fun hu => cl98 a3 hu p24)
    let p26 := fun hu => cl387 p25 hu
    let p27 := fun hu => cl205 a2 hu
    let p28 := of_not_ne (fun hu => cl138 hu p26 p27)
    let p29 := fun hu => cl398 hu p28
    let p30 := fun hu => cl332 p1 hu
    let p31 := fun hu => cl202 a2 hu
    let p32 := of_not_ne (fun hu => cl114 p30 hu p31)
    let p33 := fun hu => cl396 p32 hu
    let p34 := of_not_ne (fun hu => cl118 p29 p33 hu)
    let p35 := fun hu => cl244 hu p34
    let p36 := of_not_ne (fun hu => cl26 hu p21 p35)
    let p37 := fun hu => cl12 hu a2
    let p38 := of_not_ne (fun hu => cl524 p1 a9 a11 p37 p29 hu)
    let p39 := fun hu => cl378 p38 hu
    let p40 := fun hu => cl181 a12 hu
    let p41 := of_not_ne (fun hu => cl166 hu p39 p40)
    cl245 p36 p41
  have cl577 : col 18 = 1 → col 16 = 0 → col 1 ≠ 0 → col 2 = 2 → col 24 ≠ 0 → col 13 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl237 hu a0
    let p1 := fun hu => cl183 hu a0
    let p2 := of_not_ne (fun hu => cl6 a2 p1 hu)
    let p3 := fun hu => cl187 p2 hu
    let p4 := of_not_ne (fun hu => cl98 a4 hu p3)
    let p5 := fun hu => cl387 p4 hu
    let p6 := fun hu => cl205 a3 hu
    let p7 := of_not_ne (fun hu => cl138 hu p5 p6)
    let p8 := fun hu => cl398 hu p7
    let p9 := fun hu => cl332 a1 hu
    let p10 := fun hu => cl202 a3 hu
    let p11 := of_not_ne (fun hu => cl114 p9 hu p10)
    let p12 := fun hu => cl396 p11 hu
    let p13 := of_not_ne (fun hu => cl118 p8 p12 hu)
    let p14 := fun hu => cl244 hu p13
    let p15 := of_not_ne (fun hu => cl26 hu p0 p14)
    let p16 := fun hu => cl307 a5 hu
    let p17 := fun hu => cl56 hu a5
    let p18 := fun hu => cl12 hu a3
    let p19 := of_not_ne (fun hu => cl524 a1 p16 p17 p18 p8 hu)
    let p20 := fun hu => cl378 p19 hu
    let p21 := fun hu => cl75 hu a0
    let p22 := fun hu => cl496 a1 p21 hu
    let p23 := of_not_ne (fun hu => cl166 hu p20 p22)
    cl245 p15 p23
  have cl578 : col 16 = 0 → col 8 ≠ 1 → col 1 ≠ 0 → col 2 = 2 → col 24 ≠ 0 → col 13 = 2 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl341 a0 hu
    let p1 := fun hu => cl577 hu a0 a2 a3 a4 a5
    let p2 := of_not_ne (fun hu => cl74 hu p1 a6)
    let p3 := fun hu => cl257 hu p2
    let p4 := of_not_ne (fun hu => cl34 p3 a1 hu)
    let p5 := fun hu => cl265 p4 hu
    let p6 := of_not_ne (fun hu => cl146 p0 hu p5)
    let p7 := fun hu => cl192 hu p6
    let p8 := of_not_ne (fun hu => cl6 a2 p7 hu)
    let p9 := fun hu => cl187 p8 hu
    let p10 := of_not_ne (fun hu => cl98 a4 hu p9)
    let p11 := fun hu => cl387 p10 hu
    let p12 := fun hu => cl205 a3 hu
    let p13 := of_not_ne (fun hu => cl138 hu p11 p12)
    let p14 := fun hu => cl398 hu p13
    let p15 := fun hu => cl332 a0 hu
    let p16 := fun hu => cl202 a3 hu
    let p17 := of_not_ne (fun hu => cl114 p15 hu p16)
    let p18 := fun hu => cl396 p17 hu
    let p19 := fun hu => cl236 hu p2
    let p20 := fun hu => cl240 hu p10
    let p21 := of_not_ne (fun hu => cl26 p19 p20 hu)
    let p22 := fun hu => cl244 p21 hu
    cl118 p14 p18 p22
  have cl579 : col 1 ≠ 0 → col 2 = 2 → col 24 ≠ 0 → col 35 ≠ 0 → col 12 ≠ 2 → col 7 ≠ 2 → col 4 ≠ 0 → col 17 ≠ 1 → col 16 ≠ 1 → col 13 = 2 → col 25 ≠ 0 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl205 a1 hu
    let p1 := fun hu => cl301 a9 hu
    let p2 := fun hu => cl307 a9 hu
    let p3 := fun hu => cl57 hu a9
    let p4 := fun hu => cl56 hu a9
    let p5 := of_not_ne (fun hu => cl576 hu a0 a1 a2 a3 a4 a5 a6 a8 p2 p3 p4 a11)
    let p6 := fun hu => cl261 hu p5
    let p7 := fun hu => cl172 a11 hu
    let p8 := fun hu => cl578 hu p6 a0 a1 a2 a9 p7
    let p9 := of_not_ne (fun hu => cl66 p8 a8 hu)
    let p10 := of_not_ne (fun hu => cl508 a2 p0 p1 p6 p9 hu)
    let p11 := fun hu => cl236 hu p10
    let p12 := fun hu => cl13 hu a1
    let p13 := fun hu => cl459 hu p12 p0 a10
    let p14 := of_not_ne (fun hu => cl468 a2 p13 hu p0 p9)
    let p15 := fun hu => cl241 hu p14
    let p16 := of_not_ne (fun hu => cl26 p11 hu p15)
    let p17 := fun hu => cl246 p16 hu
    let p18 := fun hu => cl181 a11 hu
    let p19 := of_not_ne (fun hu => cl166 hu p17 p18)
    let p20 := fun hu => cl410 hu p19
    let p21 := fun hu => cl291 hu p5
    let p22 := of_not_ne (fun hu => cl50 hu p21 a4)
    let p23 := fun hu => cl293 p22 hu
    let p24 := fun hu => cl178 a11 hu
    let p25 := of_not_ne (fun hu => cl150 p23 hu p24)
    let p26 := fun hu => cl255 hu p25
    let p27 := of_not_ne (fun hu => cl30 hu p26 a5)
    let p28 := fun hu => cl248 p27 hu
    let p29 := fun hu => cl175 a11 hu
    let p30 := of_not_ne (fun hu => cl122 p28 hu p29)
    let p31 := fun hu => cl405 p30 hu
    let p32 := fun hu => cl349 p9 hu
    cl158 p20 p31 p32
  have cl580 : col 6 = 2 → col 29 ≠ 1 → col 34 ≠ 2 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl244 a0 hu
    let p1 := of_not_ne (fun hu => cl118 hu a1 p0)
    let p2 := fun hu => cl398 p1 hu
    let p3 := fun hu => cl241 a0 hu
    let p4 := of_not_ne (fun hu => cl98 a3 hu p3)
    let p5 := fun hu => cl387 p4 hu
    cl138 p2 p5 a2
  have cl581 : col 2 = 2 → col 24 ≠ 0 → col 35 ≠ 0 → col 12 ≠ 2 → col 7 ≠ 2 → col 4 ≠ 0 → col 17 ≠ 1 → col 16 ≠ 1 → col 13 = 2 → col 25 ≠ 0 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl205 a0 hu
    let p1 := fun hu => cl301 a8 hu
    let p2 := of_not_ne (fun hu => cl579 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)
    let p3 := fun hu => cl182 p2 hu
    let p4 := fun hu => cl172 a10 hu
    let p5 := of_not_ne (fun hu => cl74 p3 hu p4)
    let p6 := fun hu => cl258 hu p5
    let p7 := fun hu => cl508 a1 p0 p1 p6 hu p3
    let p8 := of_not_ne (fun hu => cl66 hu a7 p7)
    let p9 := fun hu => cl237 hu p5
    let p10 := fun hu => cl332 p8 hu
    let p11 := fun hu => cl202 a0 hu
    let p12 := of_not_ne (fun hu => cl114 p10 hu p11)
    let p13 := fun hu => cl396 p12 hu
    let p14 := fun hu => cl580 hu p13 p0 a1
    let p15 := of_not_ne (fun hu => cl26 hu p9 p14)
    let p16 := fun hu => cl242 p15 hu
    let p17 := fun hu => cl8 p2 hu
    let p18 := of_not_ne (fun hu => cl518 p8 a9 p16 p14 p17 hu)
    let p19 := fun hu => cl245 p15 hu
    let p20 := fun hu => cl181 a10 hu
    let p21 := of_not_ne (fun hu => cl166 p19 hu p20)
    cl378 p18 p21
  have cl582 : col 34 ≠ 2 → col 6 ≠ 1 → col 34 ≠ 0 → col 24 ≠ 0 → col 16 ≠ 1 → col 22 ≠ 2 → col 25 ≠ 0 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl138 a2 hu a0)
    let p1 := fun hu => cl399 hu p0
    let p2 := fun hu => cl580 hu p1 a0 a3
    let p3 := of_not_ne (fun hu => cl26 hu a1 p2)
    let p4 := fun hu => cl242 p3 hu
    let p5 := fun hu => cl387 hu p0
    let p6 := of_not_ne (fun hu => cl98 a3 p5 hu)
    let p7 := fun hu => cl187 hu p6
    let p8 := fun hu => cl245 p3 hu
    let p9 := fun hu => cl506 hu
    let p10 := of_not_ne (fun hu => cl166 p8 hu p9)
    let p11 := fun hu => cl378 hu p10
    let p12 := fun hu => cl518 hu a6 p4 p2 p7 p11
    let p13 := fun hu => cl236 p3 hu
    let p14 := of_not_ne (fun hu => cl74 p13 hu a7)
    let p15 := fun hu => cl258 hu p14
    let p16 := fun hu => cl508 a3 a0 a5 p15 hu p13
    cl66 p12 a4 p16
  have cl583 : col 16 = 0 → col 3 ≠ 2 → col 10 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl212 hu a0
    let p1 := of_not_ne (fun hu => cl14 p0 hu a1)
    let p2 := fun hu => cl210 p1 hu
    let p3 := fun hu => cl272 hu a0
    let p4 := fun hu => cl417 hu
    let p5 := of_not_ne (fun hu => cl38 p3 p4 hu)
    let p6 := fun hu => cl271 p5 hu
    cl42 a2 p2 p6
  have cl584 : col 34 = 2 → col 28 ≠ 0 → col 24 ≠ 0 → col 35 ≠ 0 → col 12 ≠ 2 → col 7 ≠ 2 → col 16 ≠ 1 → col 20 ≠ 1 → col 38 ≠ 2 → col 13 ≠ 1 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl373 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu a7 p0)
    let p2 := fun hu => cl227 hu p1
    let p3 := fun hu => cl388 hu a0
    let p4 := of_not_ne (fun hu => cl98 a2 hu p3)
    let p5 := fun hu => cl231 hu p4
    let p6 := of_not_ne (fun hu => cl22 p2 p5 hu)
    let p7 := fun hu => cl208 hu p6
    let p8 := fun hu => cl278 hu p1
    let p9 := fun hu => cl583 hu p7 p8
    let p10 := of_not_ne (fun hu => cl66 p9 a6 hu)
    let p11 := fun hu => cl334 p10 hu
    let p12 := of_not_ne (fun hu => cl114 a1 hu p11)
    let p13 := fun hu => cl396 p12 hu
    let p14 := fun hu => cl400 hu a0
    let p15 := of_not_ne (fun hu => cl118 hu p13 p14)
    let p16 := fun hu => cl374 hu p15
    let p17 := fun hu => cl328 p10 hu
    let p18 := of_not_ne (fun hu => cl86 p16 hu p17)
    let p19 := fun hu => cl378 p18 hu
    let p20 := fun hu => cl181 a10 hu
    let p21 := of_not_ne (fun hu => cl166 hu p19 p20)
    let p22 := fun hu => cl410 hu p21
    let p23 := fun hu => cl352 p10 hu
    let p24 := fun hu => cl470 hu a9 a3 a8 a4 a5 p23
    let p25 := of_not_ne (fun hu => cl50 hu p24 a4)
    let p26 := fun hu => cl293 p25 hu
    let p27 := fun hu => cl178 a10 hu
    let p28 := of_not_ne (fun hu => cl150 p26 hu p27)
    let p29 := fun hu => cl255 hu p28
    let p30 := of_not_ne (fun hu => cl30 hu p29 a5)
    let p31 := fun hu => cl248 p30 hu
    let p32 := fun hu => cl175 a10 hu
    let p33 := of_not_ne (fun hu => cl122 p31 hu p32)
    let p34 := fun hu => cl405 p33 hu
    let p35 := fun hu => cl349 p10 hu
    cl158 p22 p34 p35
  have cl585 : col 16 = 2 → col 39 ≠ 0 → col 35 ≠ 0 → col 12 ≠ 2 → col 7 ≠ 2 → col 38 ≠ 2 → col 13 ≠ 1 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl349 a0 hu
    let p1 := of_not_ne (fun hu => cl158 a1 hu p0)
    let p2 := fun hu => cl405 hu p1
    let p3 := fun hu => cl175 a7 hu
    let p4 := of_not_ne (fun hu => cl122 hu p2 p3)
    let p5 := fun hu => cl248 hu p4
    let p6 := fun hu => cl352 a0 hu
    let p7 := fun hu => cl470 hu a6 a2 a5 a3 a4 p6
    let p8 := of_not_ne (fun hu => cl50 hu p7 a3)
    let p9 := fun hu => cl293 p8 hu
    let p10 := fun hu => cl178 a7 hu
    let p11 := of_not_ne (fun hu => cl150 p9 hu p10)
    let p12 := fun hu => cl255 hu p11
    cl30 p5 p12 a4
  have cl586 : col 24 ≠ 0 → col 35 ≠ 0 → col 12 ≠ 2 → col 7 ≠ 2 → col 4 ≠ 0 → col 17 ≠ 1 → col 16 ≠ 1 → col 13 = 2 → col 25 ≠ 0 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl307 a7 hu
    let p1 := fun hu => cl286 hu a7
    let p2 := fun hu => cl479 hu p0 a8 p1 a5
    let p3 := fun hu => cl581 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    let p4 := of_not_ne (fun hu => cl10 hu p2 p3)
    let p5 := fun hu => cl200 p4 hu
    let p6 := fun hu => cl304 a7 hu
    let p7 := of_not_ne (fun hu => cl102 a8 hu p6)
    let p8 := fun hu => cl369 hu p7
    let p9 := fun hu => cl57 hu a7
    let p10 := fun hu => cl584 hu p5 a0 a1 a2 a3 a6 p8 p0 p9 a9
    let p11 := fun hu => cl203 p4 hu
    let p12 := fun hu => cl301 a7 hu
    let p13 := fun hu => cl172 a9 hu
    let p14 := of_not_ne (fun hu => cl582 p10 hu p11 a0 a6 p12 a8 p13)
    let p15 := fun hu => cl246 p14 hu
    let p16 := fun hu => cl181 a9 hu
    let p17 := of_not_ne (fun hu => cl166 hu p15 p16)
    let p18 := fun hu => cl410 hu p17
    let p19 := fun hu => cl585 hu p18 a1 a2 a3 p0 p9 a9
    let p20 := of_not_ne (fun hu => cl66 hu a6 p19)
    let p21 := fun hu => cl323 p20 hu
    let p22 := fun hu => cl420 hu
    let p23 := of_not_ne (fun hu => cl78 p21 p22 hu)
    let p24 := fun hu => cl367 p23 hu
    let p25 := fun hu => cl338 p20 hu
    let p26 := of_not_ne (fun hu => cl430 a3 a4 p24 p25 hu)
    let p27 := fun hu => cl249 hu p26
    let p28 := of_not_ne (fun hu => cl30 hu p27 a3)
    let p29 := fun hu => cl237 p14 hu
    let p30 := of_not_ne (fun hu => cl74 hu p29 p13)
    let p31 := fun hu => cl257 hu p30
    let p32 := fun hu => cl341 p20 hu
    let p33 := fun hu => cl182 hu p30
    let p34 := of_not_ne (fun hu => cl138 p11 hu p10)
    let p35 := fun hu => cl387 hu p34
    let p36 := of_not_ne (fun hu => cl98 a0 p35 hu)
    let p37 := fun hu => cl187 hu p36
    let p38 := of_not_ne (fun hu => cl6 p33 hu p37)
    let p39 := fun hu => cl192 p38 hu
    let p40 := of_not_ne (fun hu => cl146 p32 p39 hu)
    let p41 := fun hu => cl265 hu p40
    let p42 := of_not_ne (fun hu => cl34 p31 hu p41)
    let p43 := fun hu => cl267 p42 hu
    let p44 := fun hu => cl178 a9 hu
    let p45 := of_not_ne (fun hu => cl150 hu p43 p44)
    cl254 p28 p45
  have cl587 : col 5 = 2 → col 16 = 0 → col 20 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl208 hu a0
    let p1 := of_not_ne (fun hu => cl583 a1 p0 hu)
    let p2 := fun hu => cl229 a0 hu
    let p3 := of_not_ne (fun hu => cl82 hu a2 p2)
    cl278 p1 p3
  have cl588 : col 16 = 0 → col 5 ≠ 0 → col 1 ≠ 0 → col 7 ≠ 2 → col 4 ≠ 0 → col 20 ≠ 1 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl329 a0 hu
    let p1 := fun hu => cl587 hu a0 a5
    let p2 := of_not_ne (fun hu => cl22 a1 hu p1)
    let p3 := fun hu => cl234 p2 hu
    let p4 := of_not_ne (fun hu => cl110 p0 p3 hu)
    let p5 := fun hu => cl190 hu p4
    let p6 := of_not_ne (fun hu => cl6 a2 hu p5)
    let p7 := fun hu => cl183 p6 hu
    let p8 := fun hu => cl172 a6 hu
    let p9 := of_not_ne (fun hu => cl74 hu p7 p8)
    let p10 := fun hu => cl257 hu p9
    let p11 := fun hu => cl323 a0 hu
    let p12 := fun hu => cl420 hu
    let p13 := of_not_ne (fun hu => cl78 p11 p12 hu)
    let p14 := fun hu => cl367 p13 hu
    let p15 := fun hu => cl338 a0 hu
    let p16 := of_not_ne (fun hu => cl430 a3 a4 p14 p15 hu)
    let p17 := fun hu => cl249 hu p16
    let p18 := of_not_ne (fun hu => cl30 hu p17 a3)
    let p19 := fun hu => cl254 p18 hu
    let p20 := fun hu => cl178 a6 hu
    let p21 := of_not_ne (fun hu => cl150 p19 hu p20)
    let p22 := fun hu => cl267 hu p21
    let p23 := fun hu => cl341 a0 hu
    let p24 := fun hu => cl192 p6 hu
    let p25 := of_not_ne (fun hu => cl146 p23 p24 hu)
    let p26 := fun hu => cl265 hu p25
    cl34 p10 p22 p26
  have cl589 : col 13 = 2 → col 17 ≠ 2 → col 4 ≠ 1 → col 25 ≠ 0 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl304 a0 hu
    let p1 := of_not_ne (fun hu => cl102 a3 hu p0)
    let p2 := fun hu => cl198 hu p1
    let p3 := fun hu => cl419 hu
    let p4 := fun hu => cl369 hu p1
    let p5 := fun hu => cl574 hu p4 p2 a0 a1 a2 a4
    let p6 := fun hu => cl307 a0 hu
    let p7 := of_not_ne (fun hu => cl154 p5 hu p6)
    let p8 := fun hu => cl357 hu p7
    let p9 := of_not_ne (fun hu => cl70 hu p8 a1)
    let p10 := fun hu => cl224 hu p9
    let p11 := of_not_ne (fun hu => cl18 p10 a2 hu)
    let p12 := fun hu => cl223 p11 hu
    let p13 := of_not_ne (fun hu => cl62 hu p3 p12)
    let p14 := fun hu => cl320 p13 hu
    let p15 := fun hu => cl220 p11 hu
    let p16 := fun hu => cl217 p11 hu
    let p17 := fun hu => cl345 hu p7
    let p18 := of_not_ne (fun hu => cl586 hu p14 p15 p16 p10 p8 p17 a0 a3 a4)
    let p19 := fun hu => cl230 hu p18
    let p20 := fun hu => cl185 hu p18
    let p21 := fun hu => cl588 hu p19 p20 p16 p10 p4 a4
    let p22 := of_not_ne (fun hu => cl66 p21 p17 hu)
    let p23 := fun hu => cl57 hu a0
    let p24 := of_not_ne (fun hu => cl585 p22 hu p14 p15 p16 p6 p23 a4)
    let p25 := fun hu => cl410 p24 hu
    let p26 := fun hu => cl181 a4 hu
    let p27 := of_not_ne (fun hu => cl166 p25 hu p26)
    let p28 := fun hu => cl378 hu p27
    let p29 := fun hu => cl328 p22 hu
    let p30 := of_not_ne (fun hu => cl86 hu p28 p29)
    let p31 := fun hu => cl374 p30 hu
    let p32 := fun hu => cl246 hu p27
    let p33 := of_not_ne (fun hu => cl530 p18 hu p31 p32)
    let p34 := fun hu => cl205 hu p33
    let p35 := of_not_ne (fun hu => cl10 hu p2 p34)
    let p36 := fun hu => cl239 hu p18
    let p37 := of_not_ne (fun hu => cl26 p36 p32 hu)
    let p38 := fun hu => cl244 p37 hu
    let p39 := of_not_ne (fun hu => cl118 p31 hu p38)
    let p40 := fun hu => cl396 hu p39
    let p41 := fun hu => cl334 p22 hu
    let p42 := of_not_ne (fun hu => cl114 hu p40 p41)
    cl200 p35 p42
  have cl590 : col 16 = 2 → col 24 = 0 → col 4 = 2 → col 25 = 1 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl198 hu a3
    let p1 := fun hu => cl419 hu
    let p2 := fun hu => cl223 a2 hu
    let p3 := of_not_ne (fun hu => cl62 hu p1 p2)
    let p4 := fun hu => cl320 p3 hu
    let p5 := fun hu => cl220 a2 hu
    let p6 := fun hu => cl217 a2 hu
    let p7 := fun hu => cl346 a0 hu
    let p8 := fun hu => cl303 hu a3
    let p9 := of_not_ne (fun hu => cl585 a0 hu p4 p5 p6 p7 p8 a4)
    let p10 := fun hu => cl410 p9 hu
    let p11 := fun hu => cl181 a4 hu
    let p12 := of_not_ne (fun hu => cl166 p10 hu p11)
    let p13 := fun hu => cl378 hu p12
    let p14 := fun hu => cl328 a0 hu
    let p15 := of_not_ne (fun hu => cl86 hu p13 p14)
    let p16 := fun hu => cl374 p15 hu
    let p17 := fun hu => cl246 hu p12
    let p18 := of_not_ne (fun hu => cl530 a1 hu p16 p17)
    let p19 := fun hu => cl205 hu p18
    let p20 := of_not_ne (fun hu => cl10 hu p0 p19)
    let p21 := fun hu => cl239 hu a1
    let p22 := of_not_ne (fun hu => cl26 p21 p17 hu)
    let p23 := fun hu => cl244 p22 hu
    let p24 := of_not_ne (fun hu => cl118 p16 hu p23)
    let p25 := fun hu => cl396 hu p24
    let p26 := fun hu => cl334 a0 hu
    let p27 := of_not_ne (fun hu => cl114 hu p25 p26)
    cl200 p20 p27
  have cl591 : col 37 = 1 → col 36 ≠ 1 → col 31 ≠ 1 → col 1 ≠ 0 → col 12 ≠ 2 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl267 hu a0
    let p1 := fun hu => cl294 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p1 a4)
    let p3 := fun hu => cl290 p2 hu
    let p4 := of_not_ne (fun hu => cl126 p3 a2 hu)
    let p5 := fun hu => cl262 hu p4
    let p6 := of_not_ne (fun hu => cl34 hu p0 p5)
    let p7 := fun hu => cl257 p6 hu
    let p8 := fun hu => cl452 hu p7 p5 a1
    let p9 := of_not_ne (fun hu => cl6 a3 hu p8)
    let p10 := of_not_ne (fun hu => cl74 p7 hu a5)
    cl183 p9 p10
  have cl592 : col 24 = 0 → col 4 = 2 → col 25 = 1 → col 16 ≠ 0 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl590 hu a0 a1 a2 a4
    let p1 := of_not_ne (fun hu => cl66 a3 hu p0)
    let p2 := fun hu => cl342 p1 hu
    let p3 := fun hu => cl336 p1 hu
    let p4 := fun hu => cl185 hu a0
    let p5 := fun hu => cl220 a1 hu
    let p6 := fun hu => cl172 a4 hu
    let p7 := fun hu => cl591 hu p2 p3 p4 p5 p6
    let p8 := fun hu => cl178 a4 hu
    let p9 := of_not_ne (fun hu => cl150 hu p7 p8)
    let p10 := fun hu => cl254 hu p9
    let p11 := fun hu => cl217 a1 hu
    let p12 := of_not_ne (fun hu => cl30 p10 hu p11)
    let p13 := fun hu => cl249 p12 hu
    let p14 := fun hu => cl175 a4 hu
    let p15 := of_not_ne (fun hu => cl122 hu p13 p14)
    let p16 := fun hu => cl401 p15 hu
    let p17 := fun hu => cl339 p1 hu
    let p18 := fun hu => cl419 hu
    let p19 := fun hu => cl223 a1 hu
    let p20 := of_not_ne (fun hu => cl62 hu p18 p19)
    let p21 := fun hu => cl320 p20 hu
    let p22 := fun hu => cl252 p12 hu
    let p23 := of_not_ne (fun hu => cl142 p21 p22 hu)
    let p24 := fun hu => cl409 hu p23
    cl134 p16 p17 p24
  have cl593 : col 7 = 1 → col 33 ≠ 1 → col 35 ≠ 0 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl249 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu p0 a3)
    let p2 := fun hu => cl401 p1 hu
    let p3 := fun hu => cl252 a0 hu
    let p4 := of_not_ne (fun hu => cl142 a2 p3 hu)
    let p5 := fun hu => cl409 hu p4
    cl134 p2 a1 p5
  have cl594 : col 16 = 1 → col 4 = 2 → col 5 ≠ 0 → col 13 = 0 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl339 a0 hu
    let p1 := fun hu => cl419 hu
    let p2 := fun hu => cl223 a1 hu
    let p3 := of_not_ne (fun hu => cl62 hu p1 p2)
    let p4 := fun hu => cl320 p3 hu
    let p5 := fun hu => cl175 a4 hu
    let p6 := fun hu => cl593 hu p0 p4 p5
    let p7 := fun hu => cl217 a1 hu
    let p8 := of_not_ne (fun hu => cl30 hu p6 p7)
    let p9 := fun hu => cl254 p8 hu
    let p10 := fun hu => cl178 a4 hu
    let p11 := of_not_ne (fun hu => cl150 p9 hu p10)
    let p12 := fun hu => cl342 a0 hu
    let p13 := fun hu => cl336 a0 hu
    let p14 := fun hu => cl220 a1 hu
    let p15 := fun hu => cl172 a4 hu
    let p16 := of_not_ne (fun hu => cl591 p11 p12 p13 hu p14 p15)
    let p17 := fun hu => cl182 p16 hu
    let p18 := of_not_ne (fun hu => cl74 p17 hu p15)
    let p19 := fun hu => cl237 hu p18
    let p20 := fun hu => cl330 a0 hu
    let p21 := of_not_ne (fun hu => cl546 p16 a2 hu p20)
    let p22 := fun hu => cl241 hu p21
    let p23 := of_not_ne (fun hu => cl26 hu p19 p22)
    let p24 := fun hu => cl8 p16 hu
    let p25 := of_not_ne (fun hu => cl435 a3 p24 hu a0 p22)
    cl242 p23 p25
  have cl595 : col 4 = 2 → col 5 ≠ 0 → col 13 = 0 → col 25 = 1 → col 20 ≠ 1 → col 16 ≠ 0 → col 25 ≠ 0 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl592 hu a0 a3 a5 a7
    let p1 := fun hu => cl305 a2 hu
    let p2 := fun hu => cl594 hu a0 a1 a2 a7
    let p3 := of_not_ne (fun hu => cl66 a5 p2 hu)
    let p4 := fun hu => cl346 p3 hu
    let p5 := of_not_ne (fun hu => cl154 p1 hu p4)
    let p6 := fun hu => cl357 hu p5
    let p7 := fun hu => cl419 hu
    let p8 := fun hu => cl223 a0 hu
    let p9 := of_not_ne (fun hu => cl62 hu p7 p8)
    let p10 := fun hu => cl320 p9 hu
    let p11 := fun hu => cl220 a0 hu
    let p12 := fun hu => cl217 a0 hu
    let p13 := fun hu => cl55 a2 hu
    let p14 := of_not_ne (fun hu => cl575 p3 hu p10 p11 p12 p4 p13)
    let p15 := fun hu => cl261 hu p14
    let p16 := of_not_ne (fun hu => cl585 p3 hu p10 p11 p12 p4 p13 a7)
    let p17 := fun hu => cl410 p16 hu
    let p18 := fun hu => cl181 a7 hu
    let p19 := of_not_ne (fun hu => cl166 p17 hu p18)
    let p20 := fun hu => cl378 hu p19
    let p21 := fun hu => cl328 p3 hu
    let p22 := of_not_ne (fun hu => cl86 hu p20 p21)
    let p23 := fun hu => cl374 p22 hu
    let p24 := of_not_ne (fun hu => cl511 p6 a6 p15 p23 p3 hu)
    let p25 := fun hu => cl236 hu p24
    let p26 := fun hu => cl246 hu p19
    let p27 := of_not_ne (fun hu => cl26 p25 p26 hu)
    let p28 := fun hu => cl241 p27 hu
    let p29 := of_not_ne (fun hu => cl468 p0 a4 p28 hu p3)
    let p30 := of_not_ne (fun hu => cl584 p29 hu p0 p10 p11 p12 p2 a4 p4 p13 a7)
    let p31 := fun hu => cl200 hu p30
    let p32 := fun hu => cl198 hu a3
    let p33 := fun hu => cl205 hu p29
    cl10 p31 p32 p33
  have cl596 : col 4 = 0 → col 22 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl224 a0 hu
    let p1 := of_not_ne (fun hu => cl70 p0 hu a2)
    let p2 := fun hu => cl354 p1 hu
    let p3 := fun hu => cl221 a0 hu
    let p4 := fun hu => cl419 hu
    let p5 := of_not_ne (fun hu => cl62 p3 p4 hu)
    let p6 := fun hu => cl316 p5 hu
    cl90 a1 p2 p6
  have cl597 : col 25 = 1 → col 20 ≠ 1 → col 16 ≠ 0 → col 17 ≠ 2 → col 4 ≠ 1 → col 25 ≠ 0 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl303 hu a0
    let p1 := fun hu => cl589 hu a3 a4 a5 a6
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl299 p2 hu
    let p4 := fun hu => cl596 hu p3 a3
    let p5 := of_not_ne (fun hu => cl18 p4 a4 hu)
    let p6 := of_not_ne (fun hu => cl595 p5 hu p2 a0 a1 a2 a5 a6)
    let p7 := fun hu => cl233 p6 hu
    let p8 := fun hu => cl460 p6 a1 hu
    let p9 := of_not_ne (fun hu => cl66 a2 hu p8)
    let p10 := fun hu => cl330 p9 hu
    let p11 := of_not_ne (fun hu => cl110 p7 p10 hu)
    let p12 := fun hu => cl190 hu p11
    let p13 := fun hu => cl288 hu p9
    let p14 := fun hu => cl438 hu a5 p1 p13
    let p15 := fun hu => cl516 hu a1 p14 a5
    let p16 := fun hu => cl227 p6 hu
    let p17 := of_not_ne (fun hu => cl82 p16 a1 hu)
    let p18 := fun hu => cl373 p17 hu
    let p19 := of_not_ne (fun hu => cl138 p15 hu p18)
    let p20 := fun hu => cl399 hu p19
    let p21 := fun hu => cl592 hu p5 a0 a2 a6
    let p22 := fun hu => cl580 hu p20 p18 p21
    let p23 := of_not_ne (fun hu => cl435 p2 p12 hu p9 p22)
    let p24 := fun hu => cl242 hu p23
    let p25 := of_not_ne (fun hu => cl26 p24 hu p22)
    let p26 := fun hu => cl339 p9 hu
    let p27 := fun hu => cl419 hu
    let p28 := fun hu => cl223 p5 hu
    let p29 := of_not_ne (fun hu => cl62 hu p27 p28)
    let p30 := fun hu => cl320 p29 hu
    let p31 := fun hu => cl175 a6 hu
    let p32 := fun hu => cl593 hu p26 p30 p31
    let p33 := fun hu => cl217 p5 hu
    let p34 := of_not_ne (fun hu => cl30 hu p32 p33)
    let p35 := fun hu => cl254 p34 hu
    let p36 := fun hu => cl178 a6 hu
    let p37 := of_not_ne (fun hu => cl150 p35 hu p36)
    let p38 := fun hu => cl342 p9 hu
    let p39 := fun hu => cl336 p9 hu
    let p40 := fun hu => cl220 p5 hu
    let p41 := fun hu => cl172 a6 hu
    let p42 := of_not_ne (fun hu => cl591 p37 p38 p39 hu p40 p41)
    let p43 := fun hu => cl182 p42 hu
    let p44 := of_not_ne (fun hu => cl74 p43 hu p41)
    cl237 p25 p44
  have cl604 : col 13 ≠ 2 → col 17 ≠ 1 → col 25 = 0 → col 38 ≠ 0 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl439 a2 a0 hu)
    let p1 := fun hu => cl353 hu p0
    let p2 := of_not_ne (fun hu => cl54 a4 hu a0)
    let p3 := fun hu => cl306 p2 hu
    let p4 := of_not_ne (fun hu => cl154 a3 p3 hu)
    let p5 := fun hu => cl358 hu p4
    cl70 p1 a1 p5
  have cl606 : col 18 ≠ 2 → col 18 ≠ 1 → col 8 ≠ 1 → col 2 = 2 → col 13 = 2 → col 16 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl329 a5 hu
    let p1 := of_not_ne (fun hu => cl74 hu a1 a0)
    let p2 := fun hu => cl182 hu p1
    let p3 := of_not_ne (fun hu => cl578 a5 a2 p2 a3 hu a4 a0)
    let p4 := fun hu => cl230 hu p3
    let p5 := fun hu => cl386 p3 hu
    let p6 := fun hu => cl205 a3 hu
    let p7 := of_not_ne (fun hu => cl138 p5 hu p6)
    let p8 := fun hu => cl372 hu p7
    let p9 := fun hu => cl587 hu a5 p8
    let p10 := of_not_ne (fun hu => cl22 p4 hu p9)
    let p11 := fun hu => cl234 p10 hu
    let p12 := fun hu => cl341 a5 hu
    let p13 := fun hu => cl257 hu p1
    let p14 := of_not_ne (fun hu => cl34 p13 a2 hu)
    let p15 := fun hu => cl265 p14 hu
    let p16 := of_not_ne (fun hu => cl146 p12 hu p15)
    let p17 := fun hu => cl192 hu p16
    let p18 := of_not_ne (fun hu => cl6 p2 p17 hu)
    let p19 := fun hu => cl190 p18 hu
    cl110 p0 p11 p19
  have cl607 : col 18 = 2 → col 8 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl259 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu a1 p0)
    let p2 := fun hu => cl266 p1 hu
    let p3 := fun hu => cl563 hu
    let p4 := fun hu => cl172 hu a0
    let p5 := of_not_ne (fun hu => cl2 p3 hu p4)
    let p6 := fun hu => cl177 p5 hu
    cl150 p2 p6 a2
  have cl608 : col 1 ≠ 0 → col 18 ≠ 2 → col 8 ≠ 1 → col 2 = 2 → col 13 = 2 → col 16 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl578 a5 a2 a0 a3 hu a4 a1)
    let p1 := fun hu => cl230 hu p0
    let p2 := fun hu => cl386 p0 hu
    let p3 := fun hu => cl205 a3 hu
    let p4 := of_not_ne (fun hu => cl138 p2 hu p3)
    let p5 := fun hu => cl372 hu p4
    let p6 := fun hu => cl587 hu a5 p5
    let p7 := of_not_ne (fun hu => cl22 p1 hu p6)
    let p8 := fun hu => cl329 a5 hu
    let p9 := of_not_ne (fun hu => cl606 a1 hu a2 a3 a4 a5)
    let p10 := fun hu => cl183 hu p9
    let p11 := of_not_ne (fun hu => cl6 a0 p10 hu)
    let p12 := fun hu => cl190 p11 hu
    let p13 := of_not_ne (fun hu => cl110 p8 hu p12)
    cl234 p7 p13
  have cl609 : col 6 = 0 → col 38 ≠ 2 → col 2 ≠ 0 → col 16 = 0 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl242 a0 hu
    let p1 := of_not_ne (fun hu => cl524 a3 a1 a4 a2 p0 hu)
    let p2 := fun hu => cl245 a0 hu
    let p3 := fun hu => cl236 a0 hu
    let p4 := fun hu => cl496 a3 p3 hu
    let p5 := of_not_ne (fun hu => cl166 p2 hu p4)
    cl378 p1 p5
  have cl610 : col 0 = 2 → col 12 ≠ 2 → col 20 ≠ 1 → col 37 ≠ 1 → col 5 ≠ 0 → col 1 ≠ 0 → col 17 ≠ 1 → col 16 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl350 a7 hu
    let p1 := fun hu => cl178 a0 hu
    let p2 := of_not_ne (fun hu => cl150 hu a3 p1)
    let p3 := fun hu => cl293 hu p2
    let p4 := of_not_ne (fun hu => cl50 p3 hu a1)
    let p5 := fun hu => cl297 p4 hu
    let p6 := of_not_ne (fun hu => cl162 p0 p5 hu)
    let p7 := fun hu => cl361 hu p6
    let p8 := of_not_ne (fun hu => cl70 hu a6 p7)
    let p9 := fun hu => cl224 hu p8
    let p10 := fun hu => cl219 hu p4
    let p11 := of_not_ne (fun hu => cl18 p9 p10 hu)
    let p12 := of_not_ne (fun hu => cl588 a7 a4 a5 hu p9 a2 a0)
    cl217 p11 p12
  have cl611 : col 37 ≠ 2 → col 0 ≠ 2 → col 12 ≠ 2 → col 37 ≠ 1 → col 17 ≠ 1 → col 16 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl350 a5 hu
    let p1 := of_not_ne (fun hu => cl150 hu a3 a0)
    let p2 := fun hu => cl293 hu p1
    let p3 := of_not_ne (fun hu => cl50 p2 hu a2)
    let p4 := fun hu => cl297 p3 hu
    let p5 := of_not_ne (fun hu => cl162 p0 p4 hu)
    let p6 := fun hu => cl361 hu p5
    let p7 := of_not_ne (fun hu => cl70 hu a4 p6)
    let p8 := fun hu => cl224 hu p7
    let p9 := fun hu => cl176 hu p1
    let p10 := of_not_ne (fun hu => cl2 p9 hu a1)
    let p11 := fun hu => cl174 p10 hu
    let p12 := fun hu => cl429 hu a0 p8 p11 a2 a1
    let p13 := fun hu => cl323 a5 hu
    let p14 := fun hu => cl420 hu
    let p15 := of_not_ne (fun hu => cl78 p13 p14 hu)
    let p16 := fun hu => cl367 p15 hu
    let p17 := fun hu => cl338 a5 hu
    cl430 p12 p8 p16 p17 p11
  have cl612 : col 6 = 2 → col 2 = 2 → col 13 = 2 → col 16 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl350 a3 hu
    let p1 := fun hu => cl335 a3 hu
    let p2 := fun hu => cl332 a3 hu
    let p3 := fun hu => cl202 a1 hu
    let p4 := of_not_ne (fun hu => cl114 p2 hu p3)
    let p5 := fun hu => cl396 p4 hu
    let p6 := fun hu => cl205 a1 hu
    let p7 := of_not_ne (fun hu => cl580 a0 p5 p6 hu)
    let p8 := fun hu => cl185 hu p7
    let p9 := fun hu => cl238 a0 hu
    let p10 := of_not_ne (fun hu => cl608 p8 p9 hu a1 a2 a3)
    let p11 := fun hu => cl261 p10 hu
    let p12 := of_not_ne (fun hu => cl126 p1 p11 hu)
    let p13 := fun hu => cl292 hu p12
    let p14 := fun hu => cl386 p7 hu
    let p15 := of_not_ne (fun hu => cl138 p14 hu p6)
    let p16 := fun hu => cl372 hu p15
    let p17 := fun hu => cl267 p10 hu
    let p18 := fun hu => cl230 hu p7
    let p19 := fun hu => cl344 a3 hu
    let p20 := fun hu => cl307 a2 hu
    let p21 := of_not_ne (fun hu => cl154 p19 hu p20)
    let p22 := fun hu => cl357 hu p21
    let p23 := fun hu => cl610 hu p13 p16 p17 p18 p8 p22 a3
    let p24 := of_not_ne (fun hu => cl611 hu p23 p13 p17 p22 a3)
    let p25 := fun hu => cl256 hu p24
    let p26 := fun hu => cl323 a3 hu
    let p27 := fun hu => cl420 hu
    let p28 := of_not_ne (fun hu => cl78 p26 p27 hu)
    let p29 := fun hu => cl367 p28 hu
    let p30 := fun hu => cl338 a3 hu
    let p31 := fun hu => cl561 a3 hu
    let p32 := of_not_ne (fun hu => cl2 p31 hu p23)
    let p33 := fun hu => cl174 p32 hu
    let p34 := of_not_ne (fun hu => cl430 p25 hu p29 p30 p33)
    let p35 := fun hu => cl218 p34 hu
    let p36 := of_not_ne (fun hu => cl50 p35 hu p13)
    let p37 := fun hu => cl297 p36 hu
    let p38 := fun hu => cl224 p34 hu
    let p39 := of_not_ne (fun hu => cl70 p38 p22 hu)
    let p40 := fun hu => cl361 p39 hu
    cl162 p0 p37 p40
  have cl613 : col 34 = 0 → col 24 ≠ 1 → col 29 ≠ 2 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl398 hu a0
    let p1 := of_not_ne (fun hu => cl118 p0 hu a2)
    let p2 := fun hu => cl243 hu p1
    let p3 := fun hu => cl386 hu a0
    let p4 := of_not_ne (fun hu => cl98 p3 a1 hu)
    let p5 := fun hu => cl241 hu p4
    cl26 a3 p2 p5
  have cl614 : col 1 = 1 → col 29 ≠ 2 → col 34 ≠ 1 → col 20 ≠ 0 → col 6 ≠ 0 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl186 a0 hu
    let p1 := fun hu => cl613 hu p0 a1 a4
    let p2 := of_not_ne (fun hu => cl138 p1 a2 hu)
    let p3 := fun hu => cl388 hu p2
    let p4 := of_not_ne (fun hu => cl98 hu p0 p3)
    let p5 := fun hu => cl230 hu p4
    let p6 := fun hu => cl373 hu p2
    let p7 := of_not_ne (fun hu => cl82 a3 hu p6)
    let p8 := fun hu => cl228 hu p7
    let p9 := fun hu => cl189 a0 hu
    let p10 := of_not_ne (fun hu => cl110 a5 p9 hu)
    let p11 := fun hu => cl235 hu p10
    cl22 p5 p8 p11
  have cl615 : col 37 = 2 → col 8 = 1 → col 16 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl525 a1 hu
    let p1 := fun hu => cl178 hu a0
    let p2 := of_not_ne (fun hu => cl2 p0 hu p1)
    let p3 := fun hu => cl180 p2 hu
    let p4 := fun hu => cl474 a0 hu
    let p5 := of_not_ne (fun hu => cl166 hu p3 p4)
    let p6 := fun hu => cl245 hu p5
    let p7 := fun hu => cl332 a2 hu
    let p8 := fun hu => cl256 hu a0
    let p9 := fun hu => cl323 a2 hu
    let p10 := fun hu => cl420 hu
    let p11 := of_not_ne (fun hu => cl78 p9 p10 hu)
    let p12 := fun hu => cl367 p11 hu
    let p13 := fun hu => cl338 a2 hu
    let p14 := fun hu => cl174 p2 hu
    let p15 := of_not_ne (fun hu => cl430 p8 hu p12 p13 p14)
    let p16 := fun hu => cl350 a2 hu
    let p17 := fun hu => cl218 p15 hu
    let p18 := fun hu => cl295 hu a0
    let p19 := of_not_ne (fun hu => cl50 p17 hu p18)
    let p20 := fun hu => cl297 p19 hu
    let p21 := of_not_ne (fun hu => cl162 p16 p20 hu)
    let p22 := fun hu => cl361 hu p21
    let p23 := of_not_ne (fun hu => cl596 p15 hu p22)
    let p24 := fun hu => cl299 hu p23
    let p25 := fun hu => cl344 a2 hu
    let p26 := fun hu => cl224 p15 hu
    let p27 := of_not_ne (fun hu => cl70 p26 hu p22)
    let p28 := fun hu => cl357 p27 hu
    let p29 := of_not_ne (fun hu => cl154 p25 p28 hu)
    let p30 := fun hu => cl307 hu p29
    let p31 := of_not_ne (fun hu => cl54 p24 hu p30)
    let p32 := fun hu => cl303 p31 hu
    let p33 := fun hu => cl380 p23 hu
    let p34 := fun hu => cl423 hu
    let p35 := of_not_ne (fun hu => cl130 p33 p34 hu)
    let p36 := fun hu => cl391 hu p35
    let p37 := of_not_ne (fun hu => cl102 hu p32 p36)
    let p38 := fun hu => cl197 hu p37
    let p39 := fun hu => cl287 hu a2
    let p40 := fun hu => cl285 hu p31
    let p41 := of_not_ne (fun hu => cl46 p39 p40 hu)
    let p42 := fun hu => cl196 hu p41
    let p43 := of_not_ne (fun hu => cl10 p38 hu p42)
    let p44 := fun hu => cl201 p43 hu
    let p45 := of_not_ne (fun hu => cl114 p7 p44 hu)
    let p46 := fun hu => cl397 p45 hu
    let p47 := fun hu => cl204 p43 hu
    let p48 := fun hu => cl368 hu p37
    let p49 := fun hu => cl329 a2 hu
    let p50 := fun hu => cl614 hu p46 p47 p48 p6 p49
    let p51 := fun hu => cl341 a2 hu
    let p52 := fun hu => cl264 a1 hu
    let p53 := of_not_ne (fun hu => cl146 p51 p52 hu)
    let p54 := fun hu => cl193 hu p53
    let p55 := of_not_ne (fun hu => cl6 hu p50 p54)
    let p56 := fun hu => cl35 hu a1
    let p57 := of_not_ne (fun hu => cl573 p55 p56 p52 hu)
    let p58 := fun hu => cl238 hu p57
    let p59 := of_not_ne (fun hu => cl26 p6 hu p58)
    let p60 := of_not_ne (fun hu => cl425 a0 p30 hu p12 p51 p13 p7 p49 p39 p14 p22 p58)
    cl243 p59 p60
  have cl616 : col 24 ≠ 1 → col 24 ≠ 0 → col 29 ≠ 2 → col 6 ≠ 0 → col 34 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl613 hu a0 a2 a3
    let p1 := of_not_ne (fun hu => cl98 a1 a0 hu)
    let p2 := fun hu => cl388 p1 hu
    cl138 p0 a4 p2
  have cl617 : col 25 = 0 → col 13 ≠ 2 → col 18 = 1 → col 16 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl344 a3 hu
    let p1 := fun hu => cl302 hu a0
    let p2 := of_not_ne (fun hu => cl604 a1 hu a0 p0 p1)
    let p3 := fun hu => cl225 hu p2
    let p4 := of_not_ne (fun hu => cl439 a0 a1 hu)
    let p5 := fun hu => cl314 hu p4
    let p6 := fun hu => cl419 hu
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl223 hu p7
    let p9 := of_not_ne (fun hu => cl18 hu p3 p8)
    let p10 := fun hu => cl218 p9 hu
    let p11 := fun hu => cl350 a3 hu
    let p12 := fun hu => cl360 p2 hu
    let p13 := of_not_ne (fun hu => cl162 p11 p12 hu)
    let p14 := fun hu => cl298 hu p13
    let p15 := of_not_ne (fun hu => cl50 p10 hu p14)
    let p16 := fun hu => cl291 p15 hu
    let p17 := fun hu => cl559 a0 hu
    let p18 := fun hu => cl171 hu a2
    let p19 := of_not_ne (fun hu => cl2 p17 p18 hu)
    let p20 := fun hu => cl178 p19 hu
    let p21 := fun hu => cl568 hu p16 p9 p20
    let p22 := fun hu => cl258 hu a2
    let p23 := of_not_ne (fun hu => cl34 p21 p22 hu)
    let p24 := fun hu => cl335 a3 hu
    let p25 := of_not_ne (fun hu => cl126 p24 p16 hu)
    cl262 p23 p25
  have cl618 : col 2 = 1 → col 18 = 1 → col 5 ≠ 1 → col 16 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl287 hu a3
    let p1 := fun hu => cl195 a0 hu
    let p2 := of_not_ne (fun hu => cl46 p0 p1 hu)
    let p3 := fun hu => cl286 p2 hu
    let p4 := fun hu => cl617 hu p3 a1 a3
    let p5 := fun hu => cl272 hu a3
    let p6 := fun hu => cl417 hu
    let p7 := of_not_ne (fun hu => cl38 p5 p6 hu)
    let p8 := fun hu => cl271 p7 hu
    let p9 := fun hu => cl550 hu p4 p8
    let p10 := fun hu => cl587 hu a3 p9
    let p11 := of_not_ne (fun hu => cl22 hu a2 p10)
    let p12 := fun hu => cl198 a0 hu
    let p13 := of_not_ne (fun hu => cl102 p4 p12 hu)
    let p14 := fun hu => cl370 hu p13
    let p15 := of_not_ne (fun hu => cl82 hu p9 p14)
    cl227 p11 p15
  have cl619 : col 1 = 0 → col 16 = 0 → col 28 = 2 → col 6 ≠ 0 → col 34 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl185 a0 hu
    let p1 := fun hu => cl397 a2 hu
    let p2 := of_not_ne (fun hu => cl616 hu p0 p1 a3 a4)
    let p3 := fun hu => cl231 hu p2
    let p4 := fun hu => cl182 a0 hu
    let p5 := fun hu => cl240 hu p2
    let p6 := of_not_ne (fun hu => cl26 a3 p5 hu)
    let p7 := fun hu => cl238 p6 hu
    let p8 := of_not_ne (fun hu => cl74 p4 hu p7)
    let p9 := fun hu => cl618 hu p8 p3 a1
    let p10 := fun hu => cl202 hu a2
    let p11 := of_not_ne (fun hu => cl10 hu p9 p10)
    let p12 := fun hu => cl197 p11 hu
    let p13 := fun hu => cl272 hu a1
    let p14 := fun hu => cl417 hu
    let p15 := of_not_ne (fun hu => cl38 p13 p14 hu)
    let p16 := fun hu => cl271 p15 hu
    let p17 := fun hu => cl550 hu p12 p16
    let p18 := fun hu => cl587 hu a1 p17
    let p19 := of_not_ne (fun hu => cl22 hu p3 p18)
    let p20 := fun hu => cl227 p19 hu
    let p21 := fun hu => cl203 p11 hu
    let p22 := of_not_ne (fun hu => cl138 p21 a4 hu)
    let p23 := fun hu => cl373 hu p22
    cl82 p20 p17 p23
  have cl620 : col 24 = 1 → col 6 ≠ 1 → col 25 ≠ 0 → col 16 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl326 a3 hu
    let p1 := fun hu => cl387 a0 hu
    let p2 := fun hu => cl231 hu a0
    let p3 := fun hu => cl272 hu a3
    let p4 := fun hu => cl417 hu
    let p5 := of_not_ne (fun hu => cl38 p3 p4 hu)
    let p6 := fun hu => cl271 p5 hu
    let p7 := fun hu => cl550 hu a2 p6
    let p8 := fun hu => cl587 hu a3 p7
    let p9 := of_not_ne (fun hu => cl22 hu p2 p8)
    let p10 := fun hu => cl227 p9 hu
    let p11 := of_not_ne (fun hu => cl82 p10 p7 hu)
    let p12 := fun hu => cl373 p11 hu
    let p13 := of_not_ne (fun hu => cl138 hu p1 p12)
    let p14 := fun hu => cl398 hu p13
    let p15 := fun hu => cl332 a3 hu
    let p16 := of_not_ne (fun hu => cl516 p13 p7 hu a2)
    let p17 := fun hu => cl202 p16 hu
    let p18 := of_not_ne (fun hu => cl114 p15 hu p17)
    let p19 := fun hu => cl396 p18 hu
    let p20 := of_not_ne (fun hu => cl118 p14 p19 hu)
    let p21 := fun hu => cl376 hu p20
    let p22 := of_not_ne (fun hu => cl86 p0 hu p21)
    let p23 := fun hu => cl99 hu a0
    let p24 := fun hu => cl580 hu p19 p12 p23
    let p25 := of_not_ne (fun hu => cl26 hu a1 p24)
    let p26 := fun hu => cl245 p25 hu
    let p27 := fun hu => cl68 a3 hu
    let p28 := fun hu => cl501 p27 hu
    let p29 := of_not_ne (fun hu => cl166 p26 hu p28)
    cl378 p22 p29
  have cl621 : col 24 = 2 → col 6 ≠ 1 → col 25 ≠ 0 → col 16 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl241 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu a1 p0)
    let p2 := fun hu => cl242 p1 hu
    let p3 := fun hu => cl187 hu a0
    let p4 := of_not_ne (fun hu => cl518 a3 a2 p2 p0 p3 hu)
    let p5 := fun hu => cl245 p1 hu
    let p6 := fun hu => cl68 a3 hu
    let p7 := fun hu => cl501 p6 hu
    let p8 := of_not_ne (fun hu => cl166 p5 hu p7)
    cl378 p4 p8
  have cl622 : col 18 = 1 → col 25 ≠ 0 → col 16 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl329 a2 hu
    let p1 := fun hu => cl237 hu a0
    let p2 := fun hu => cl620 hu p1 a1 a2
    let p3 := fun hu => cl621 hu p1 a1 a2
    let p4 := of_not_ne (fun hu => cl98 hu p2 p3)
    let p5 := fun hu => cl230 hu p4
    let p6 := fun hu => cl272 hu a2
    let p7 := fun hu => cl417 hu
    let p8 := of_not_ne (fun hu => cl38 p6 p7 hu)
    let p9 := fun hu => cl271 p8 hu
    let p10 := fun hu => cl550 hu a1 p9
    let p11 := fun hu => cl587 hu a2 p10
    let p12 := of_not_ne (fun hu => cl22 p5 hu p11)
    let p13 := fun hu => cl234 p12 hu
    let p14 := fun hu => cl185 hu p4
    let p15 := fun hu => cl183 hu a0
    let p16 := of_not_ne (fun hu => cl6 p14 p15 hu)
    let p17 := fun hu => cl190 p16 hu
    cl110 p0 p13 p17
  have cl623 : col 4 ≠ 0 → col 0 = 2 → col 4 ≠ 1 → col 5 ≠ 0 → col 1 ≠ 0 → col 20 ≠ 1 → col 16 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl18 a0 a2 hu)
    let p1 := fun hu => cl217 p0 hu
    cl588 a6 a3 a4 p1 a0 a5 a1
  have cl624 : col 0 = 2 → col 17 ≠ 2 → col 4 ≠ 1 → col 5 ≠ 0 → col 1 ≠ 0 → col 25 ≠ 0 → col 16 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl272 hu a6
    let p1 := fun hu => cl417 hu
    let p2 := of_not_ne (fun hu => cl38 p0 p1 hu)
    let p3 := fun hu => cl271 p2 hu
    let p4 := fun hu => cl550 hu a5 p3
    let p5 := of_not_ne (fun hu => cl623 hu a0 a2 a3 a4 p4 a6)
    let p6 := of_not_ne (fun hu => cl596 p5 hu a1)
    let p7 := fun hu => cl299 hu p6
    let p8 := fun hu => cl589 hu a1 a2 a5 a0
    let p9 := of_not_ne (fun hu => cl54 p7 hu p8)
    let p10 := fun hu => cl303 p9 hu
    let p11 := fun hu => cl380 p6 hu
    let p12 := fun hu => cl423 hu
    let p13 := of_not_ne (fun hu => cl130 p11 p12 hu)
    let p14 := fun hu => cl391 hu p13
    cl102 a5 p10 p14
  have cl625 : col 22 = 0 → col 13 ≠ 2 → col 25 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl299 hu a0
    let p1 := of_not_ne (fun hu => cl54 p0 hu a1)
    let p2 := fun hu => cl303 p1 hu
    let p3 := fun hu => cl380 a0 hu
    let p4 := fun hu => cl423 hu
    let p5 := of_not_ne (fun hu => cl130 p3 p4 hu)
    let p6 := fun hu => cl391 hu p5
    cl102 a2 p2 p6
  have cl626 : col 8 = 1 → col 24 = 0 → col 25 ≠ 0 → col 16 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl344 a3 hu
    let p1 := fun hu => cl615 hu a0 a3
    let p2 := fun hu => cl350 a3 hu
    let p3 := fun hu => cl267 a0 hu
    let p4 := of_not_ne (fun hu => cl150 hu p3 p1)
    let p5 := fun hu => cl293 hu p4
    let p6 := fun hu => cl335 a3 hu
    let p7 := fun hu => cl261 a0 hu
    let p8 := of_not_ne (fun hu => cl126 p6 p7 hu)
    let p9 := fun hu => cl292 hu p8
    let p10 := of_not_ne (fun hu => cl50 p5 hu p9)
    let p11 := fun hu => cl297 p10 hu
    let p12 := of_not_ne (fun hu => cl162 p2 p11 hu)
    let p13 := fun hu => cl361 hu p12
    let p14 := fun hu => cl219 hu p10
    let p15 := fun hu => cl230 hu a1
    let p16 := fun hu => cl185 hu a1
    let p17 := fun hu => cl624 hu p13 p14 p15 p16 a2 a3
    let p18 := of_not_ne (fun hu => cl611 p1 p17 p9 p3 hu a3)
    let p19 := fun hu => cl357 p18 hu
    let p20 := of_not_ne (fun hu => cl154 p0 p19 hu)
    let p21 := fun hu => cl307 hu p20
    let p22 := fun hu => cl625 hu p21 a2
    let p23 := fun hu => cl596 hu p22 p13
    let p24 := of_not_ne (fun hu => cl18 p23 p14 hu)
    let p25 := fun hu => cl217 p24 hu
    let p26 := fun hu => cl323 a3 hu
    let p27 := fun hu => cl420 hu
    let p28 := of_not_ne (fun hu => cl78 p26 p27 hu)
    let p29 := fun hu => cl367 p28 hu
    let p30 := fun hu => cl338 a3 hu
    let p31 := fun hu => cl525 a0 hu
    let p32 := of_not_ne (fun hu => cl2 p31 hu p17)
    let p33 := fun hu => cl174 p32 hu
    cl430 p25 p23 p29 p30 p33
  have cl627 : col 24 = 0 → col 25 ≠ 0 → col 16 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl344 a2 hu
    let p1 := fun hu => cl626 hu a0 a1 a2
    let p2 := fun hu => cl341 a2 hu
    let p3 := fun hu => cl185 hu a0
    let p4 := fun hu => cl329 a2 hu
    let p5 := fun hu => cl230 hu a0
    let p6 := fun hu => cl272 hu a2
    let p7 := fun hu => cl417 hu
    let p8 := of_not_ne (fun hu => cl38 p6 p7 hu)
    let p9 := fun hu => cl271 p8 hu
    let p10 := fun hu => cl550 hu a1 p9
    let p11 := fun hu => cl587 hu a2 p10
    let p12 := of_not_ne (fun hu => cl22 p5 hu p11)
    let p13 := fun hu => cl234 p12 hu
    let p14 := of_not_ne (fun hu => cl110 p4 p13 hu)
    let p15 := fun hu => cl190 hu p14
    let p16 := of_not_ne (fun hu => cl6 p3 hu p15)
    let p17 := fun hu => cl192 p16 hu
    let p18 := of_not_ne (fun hu => cl146 p2 p17 hu)
    let p19 := fun hu => cl265 hu p18
    let p20 := of_not_ne (fun hu => cl34 hu p1 p19)
    let p21 := fun hu => cl257 p20 hu
    let p22 := fun hu => cl622 hu a1 a2
    let p23 := of_not_ne (fun hu => cl74 p21 p22 hu)
    let p24 := of_not_ne (fun hu => cl607 p23 p1 hu)
    let p25 := fun hu => cl256 hu p24
    let p26 := fun hu => cl323 a2 hu
    let p27 := fun hu => cl420 hu
    let p28 := of_not_ne (fun hu => cl78 p26 p27 hu)
    let p29 := fun hu => cl367 p28 hu
    let p30 := fun hu => cl338 a2 hu
    let p31 := fun hu => cl561 a2 hu
    let p32 := fun hu => cl172 hu p23
    let p33 := of_not_ne (fun hu => cl2 p31 hu p32)
    let p34 := fun hu => cl174 p33 hu
    let p35 := of_not_ne (fun hu => cl430 p25 hu p29 p30 p34)
    let p36 := fun hu => cl224 p35 hu
    let p37 := fun hu => cl350 a2 hu
    let p38 := fun hu => cl218 p35 hu
    let p39 := fun hu => cl295 hu p24
    let p40 := of_not_ne (fun hu => cl50 p38 hu p39)
    let p41 := fun hu => cl297 p40 hu
    let p42 := of_not_ne (fun hu => cl162 p37 p41 hu)
    let p43 := fun hu => cl361 hu p42
    let p44 := of_not_ne (fun hu => cl70 p36 hu p43)
    let p45 := fun hu => cl357 p44 hu
    let p46 := fun hu => cl239 hu a0
    let p47 := fun hu => cl238 hu p23
    let p48 := of_not_ne (fun hu => cl26 p46 hu p47)
    let p49 := fun hu => cl243 p48 hu
    let p50 := fun hu => cl332 a2 hu
    let p51 := fun hu => cl287 hu a2
    let p52 := of_not_ne (fun hu => cl425 p24 hu p49 p29 p2 p30 p50 p4 p51 p34 p43 p47)
    let p53 := fun hu => cl307 p52 hu
    cl154 p0 p45 p53
  have cl628 : col 17 ≠ 2 → col 4 = 0 → col 25 ≠ 0 → col 38 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl224 a1 hu
    let p1 := of_not_ne (fun hu => cl70 p0 hu a0)
    let p2 := fun hu => cl357 p1 hu
    let p3 := of_not_ne (fun hu => cl596 a1 hu a0)
    let p4 := of_not_ne (fun hu => cl625 p3 hu a2)
    let p5 := fun hu => cl307 p4 hu
    cl154 a3 p2 p5
  have cl629 : col 24 = 1 → col 25 ≠ 0 → col 16 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl240 hu a0
    cl620 a0 p0 a1 a2
  have cl630 : col 12 = 2 → col 25 ≠ 0 → col 16 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl341 a2 hu
    let p1 := fun hu => cl622 hu a1 a2
    let p2 := fun hu => cl335 a2 hu
    let p3 := fun hu => cl292 a0 hu
    let p4 := of_not_ne (fun hu => cl126 p2 hu p3)
    let p5 := fun hu => cl261 hu p4
    let p6 := fun hu => cl295 a0 hu
    let p7 := fun hu => cl607 hu p5 p6
    let p8 := of_not_ne (fun hu => cl74 hu p1 p7)
    let p9 := fun hu => cl182 hu p8
    let p10 := fun hu => cl627 hu a1 a2
    let p11 := fun hu => cl629 hu a1 a2
    let p12 := of_not_ne (fun hu => cl98 p10 p11 hu)
    let p13 := fun hu => cl187 hu p12
    let p14 := of_not_ne (fun hu => cl6 p9 hu p13)
    let p15 := fun hu => cl192 p14 hu
    let p16 := fun hu => cl257 hu p8
    let p17 := of_not_ne (fun hu => cl34 p16 p5 hu)
    let p18 := fun hu => cl265 p17 hu
    cl146 p0 p15 p18
  have cl631 : col 8 ≠ 1 → col 4 ≠ 0 → col 8 ≠ 2 → col 18 ≠ 1 → col 16 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl34 hu a0 a2)
    let p1 := fun hu => cl257 p0 hu
    let p2 := of_not_ne (fun hu => cl74 p1 a3 hu)
    let p3 := of_not_ne (fun hu => cl607 p2 a0 hu)
    let p4 := fun hu => cl256 hu p3
    let p5 := fun hu => cl323 a4 hu
    let p6 := fun hu => cl420 hu
    let p7 := of_not_ne (fun hu => cl78 p5 p6 hu)
    let p8 := fun hu => cl367 p7 hu
    let p9 := fun hu => cl338 a4 hu
    let p10 := fun hu => cl561 a4 hu
    let p11 := fun hu => cl172 hu p2
    let p12 := of_not_ne (fun hu => cl2 p10 hu p11)
    let p13 := fun hu => cl174 p12 hu
    cl430 p4 a1 p8 p9 p13
  have cl632 : col 12 = 0 → col 8 ≠ 2 → col 18 ≠ 1 → col 16 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl293 a0 hu
    let p1 := fun hu => cl218 hu a0
    let p2 := of_not_ne (fun hu => cl631 hu p1 a1 a2 a3)
    let p3 := fun hu => cl267 p2 hu
    let p4 := fun hu => cl615 hu p2 a3
    cl150 p0 p3 p4
  have cl633 : col 8 ≠ 2 → col 25 ≠ 0 → col 16 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl622 hu a1 a2
    let p1 := fun hu => cl632 hu a0 p0 a2
    let p2 := fun hu => cl630 hu a1 a2
    let p3 := of_not_ne (fun hu => cl50 p1 hu p2)
    let p4 := fun hu => cl294 p3 hu
    let p5 := fun hu => cl350 a2 hu
    let p6 := fun hu => cl297 p3 hu
    let p7 := of_not_ne (fun hu => cl162 p5 p6 hu)
    let p8 := fun hu => cl361 hu p7
    let p9 := fun hu => cl344 a2 hu
    let p10 := fun hu => cl628 p8 hu a1 p9
    let p11 := of_not_ne (fun hu => cl631 hu p10 a0 p0 a2)
    let p12 := fun hu => cl615 hu p11 a2
    let p13 := of_not_ne (fun hu => cl150 hu p4 p12)
    let p14 := fun hu => cl254 hu p13
    let p15 := fun hu => cl219 hu p3
    let p16 := of_not_ne (fun hu => cl18 p10 p15 hu)
    let p17 := fun hu => cl217 p16 hu
    let p18 := fun hu => cl323 a2 hu
    let p19 := fun hu => cl420 hu
    let p20 := of_not_ne (fun hu => cl78 p18 p19 hu)
    let p21 := fun hu => cl367 p20 hu
    let p22 := fun hu => cl338 a2 hu
    let p23 := of_not_ne (fun hu => cl430 p17 p10 p21 p22 hu)
    let p24 := fun hu => cl249 hu p23
    cl30 p14 p24 p17
  have cl634 : col 25 ≠ 0 → col 16 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl622 hu a0 a1
    let p1 := of_not_ne (fun hu => cl633 hu a0 a1)
    let p2 := fun hu => cl259 p1 hu
    let p3 := of_not_ne (fun hu => cl74 hu p0 p2)
    let p4 := fun hu => cl182 hu p3
    let p5 := fun hu => cl341 a1 hu
    let p6 := fun hu => cl265 p1 hu
    let p7 := of_not_ne (fun hu => cl146 p5 hu p6)
    let p8 := fun hu => cl192 hu p7
    let p9 := fun hu => cl627 hu a0 a1
    let p10 := fun hu => cl629 hu a0 a1
    let p11 := of_not_ne (fun hu => cl98 p9 p10 hu)
    let p12 := fun hu => cl187 hu p11
    cl6 p4 p8 p12
  have cl635 : col 13 = 2 → col 1 ≠ 0 → col 8 = 2 → col 16 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl634 hu a3)
    let p1 := fun hu => cl197 hu p0
    let p2 := fun hu => cl287 hu a3
    let p3 := fun hu => cl286 hu a0
    let p4 := of_not_ne (fun hu => cl46 p2 hu p3)
    let p5 := fun hu => cl195 hu p4
    let p6 := fun hu => cl259 a2 hu
    let p7 := fun hu => cl37 hu a2
    let p8 := fun hu => cl608 a1 p6 p7 hu a0 a3
    cl10 p1 p5 p8
  have cl636 : col 13 ≠ 2 → col 12 ≠ 1 → col 16 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl634 hu a2)
    let p1 := fun hu => cl344 a2 hu
    let p2 := fun hu => cl302 hu p0
    let p3 := of_not_ne (fun hu => cl604 a0 hu p0 p1 p2)
    let p4 := fun hu => cl225 hu p3
    let p5 := of_not_ne (fun hu => cl439 p0 a0 hu)
    let p6 := fun hu => cl314 hu p5
    let p7 := fun hu => cl419 hu
    let p8 := of_not_ne (fun hu => cl62 p6 p7 hu)
    let p9 := fun hu => cl223 hu p8
    let p10 := of_not_ne (fun hu => cl18 hu p4 p9)
    let p11 := fun hu => cl350 a2 hu
    let p12 := fun hu => cl360 p3 hu
    let p13 := of_not_ne (fun hu => cl162 p11 p12 hu)
    let p14 := fun hu => cl298 hu p13
    let p15 := of_not_ne (fun hu => cl50 hu a1 p14)
    cl218 p10 p15
  have cl637 : col 8 = 2 → col 16 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl335 a1 hu
    let p1 := fun hu => cl262 a0 hu
    let p2 := of_not_ne (fun hu => cl126 p0 hu p1)
    let p3 := fun hu => cl291 hu p2
    let p4 := of_not_ne (fun hu => cl636 hu p3 a1)
    let p5 := fun hu => cl307 p4 hu
    let p6 := of_not_ne (fun hu => cl634 hu a1)
    let p7 := fun hu => cl197 hu p6
    let p8 := fun hu => cl302 hu p6
    let p9 := fun hu => cl609 hu p5 p7 a1 p8
    let p10 := of_not_ne (fun hu => cl635 p4 hu a0 a1)
    let p11 := fun hu => cl182 p10 hu
    let p12 := fun hu => cl259 a0 hu
    let p13 := of_not_ne (fun hu => cl74 p11 hu p12)
    let p14 := fun hu => cl237 hu p13
    let p15 := fun hu => cl287 hu a1
    let p16 := fun hu => cl286 hu p4
    let p17 := of_not_ne (fun hu => cl46 p15 hu p16)
    let p18 := fun hu => cl195 hu p17
    let p19 := of_not_ne (fun hu => cl10 p7 p18 hu)
    let p20 := fun hu => cl612 hu p19 p4 a1
    cl26 p9 p14 p20
  have cl638 : col 12 = 2 → col 18 = 2 → col 31 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl295 a0 hu
    let p1 := of_not_ne (fun hu => cl607 a1 hu p0)
    let p2 := fun hu => cl292 a0 hu
    let p3 := of_not_ne (fun hu => cl126 a2 hu p2)
    cl261 p1 p3
  have cl639 : col 13 = 2 → col 18 ≠ 0 → col 16 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl307 a0 hu
    let p1 := of_not_ne (fun hu => cl634 hu a2)
    let p2 := fun hu => cl197 hu p1
    let p3 := fun hu => cl56 hu a0
    let p4 := fun hu => cl609 hu p0 p2 a2 p3
    let p5 := fun hu => cl287 hu a2
    let p6 := fun hu => cl286 hu a0
    let p7 := of_not_ne (fun hu => cl46 p5 hu p6)
    let p8 := fun hu => cl195 hu p7
    let p9 := of_not_ne (fun hu => cl10 p2 p8 hu)
    let p10 := fun hu => cl612 hu p9 a0 a2
    let p11 := of_not_ne (fun hu => cl26 p4 hu p10)
    let p12 := fun hu => cl237 p11 hu
    let p13 := of_not_ne (fun hu => cl74 a1 p12 hu)
    let p14 := fun hu => cl172 hu p13
    let p15 := fun hu => cl335 a2 hu
    let p16 := fun hu => cl638 hu p13 p15
    let p17 := fun hu => cl561 a2 hu
    let p18 := of_not_ne (fun hu => cl2 p17 hu p14)
    let p19 := fun hu => cl177 p18 hu
    let p20 := fun hu => cl344 a2 hu
    let p21 := of_not_ne (fun hu => cl154 p20 hu p0)
    let p22 := fun hu => cl357 hu p21
    let p23 := of_not_ne (fun hu => cl611 hu p14 p16 p19 p22 a2)
    let p24 := fun hu => cl615 p23 hu a2
    let p25 := fun hu => cl637 hu a2
    let p26 := of_not_ne (fun hu => cl631 p24 hu p25 p12 a2)
    let p27 := fun hu => cl224 p26 hu
    let p28 := fun hu => cl350 a2 hu
    let p29 := fun hu => cl632 hu p25 p12 a2
    let p30 := of_not_ne (fun hu => cl50 p29 hu p16)
    let p31 := fun hu => cl297 p30 hu
    let p32 := of_not_ne (fun hu => cl162 p28 p31 hu)
    let p33 := fun hu => cl361 hu p32
    cl70 p27 p22 p33
  have cl640 : col 1 = 0 → col 16 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl332 a1 hu
    let p1 := of_not_ne (fun hu => cl634 hu a1)
    let p2 := fun hu => cl197 hu p1
    let p3 := fun hu => cl287 hu a1
    let p4 := fun hu => cl302 hu p1
    let p5 := fun hu => cl182 a0 hu
    let p6 := fun hu => cl639 hu p5 a1
    let p7 := of_not_ne (fun hu => cl54 p4 hu p6)
    let p8 := fun hu => cl285 hu p7
    let p9 := of_not_ne (fun hu => cl46 p3 p8 hu)
    let p10 := fun hu => cl196 hu p9
    let p11 := of_not_ne (fun hu => cl10 p2 hu p10)
    let p12 := fun hu => cl201 p11 hu
    let p13 := fun hu => cl561 a1 hu
    let p14 := fun hu => cl617 p1 p6 hu a1
    let p15 := of_not_ne (fun hu => cl74 p5 p14 hu)
    let p16 := fun hu => cl172 hu p15
    let p17 := of_not_ne (fun hu => cl2 p13 hu p16)
    let p18 := fun hu => cl180 p17 hu
    let p19 := fun hu => cl496 a1 p5 hu
    let p20 := of_not_ne (fun hu => cl166 hu p18 p19)
    let p21 := fun hu => cl245 hu p20
    let p22 := fun hu => cl204 p11 hu
    let p23 := fun hu => cl619 a0 a1 hu p21 p22
    cl114 p0 p12 p23
  have cl641 : col 18 ≠ 0 → col 16 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl332 a1 hu
    let p1 := of_not_ne (fun hu => cl634 hu a1)
    let p2 := fun hu => cl197 hu p1
    let p3 := fun hu => cl287 hu a1
    let p4 := fun hu => cl302 hu p1
    let p5 := fun hu => cl639 hu a0 a1
    let p6 := of_not_ne (fun hu => cl54 p4 hu p5)
    let p7 := fun hu => cl285 hu p6
    let p8 := of_not_ne (fun hu => cl46 p3 p7 hu)
    let p9 := fun hu => cl196 hu p8
    let p10 := of_not_ne (fun hu => cl10 p2 hu p9)
    let p11 := fun hu => cl201 p10 hu
    let p12 := of_not_ne (fun hu => cl114 p0 p11 hu)
    let p13 := fun hu => cl640 hu a1
    let p14 := fun hu => cl617 p1 p5 hu a1
    let p15 := of_not_ne (fun hu => cl74 a0 p14 hu)
    let p16 := fun hu => cl184 hu p15
    let p17 := of_not_ne (fun hu => cl6 p13 hu p16)
    let p18 := fun hu => cl204 p10 hu
    let p19 := fun hu => cl368 hu p1
    let p20 := fun hu => cl561 a1 hu
    let p21 := fun hu => cl172 hu p15
    let p22 := of_not_ne (fun hu => cl2 p20 hu p21)
    let p23 := fun hu => cl180 p22 hu
    let p24 := fun hu => cl496 a1 a0 hu
    let p25 := of_not_ne (fun hu => cl166 hu p23 p24)
    let p26 := fun hu => cl245 hu p25
    let p27 := fun hu => cl329 a1 hu
    let p28 := of_not_ne (fun hu => cl614 p17 hu p18 p19 p26 p27)
    cl397 p12 p28
  have cl642 : col 2 = 1 → col 16 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl341 a1 hu
    let p1 := of_not_ne (fun hu => cl641 hu a1)
    let p2 := fun hu => cl257 hu p1
    let p3 := fun hu => cl637 hu a1
    let p4 := of_not_ne (fun hu => cl34 p2 hu p3)
    let p5 := fun hu => cl264 p4 hu
    let p6 := fun hu => cl640 hu a1
    let p7 := fun hu => cl332 a1 hu
    let p8 := fun hu => cl201 a0 hu
    let p9 := of_not_ne (fun hu => cl114 p7 p8 hu)
    let p10 := fun hu => cl397 p9 hu
    let p11 := fun hu => cl204 a0 hu
    let p12 := of_not_ne (fun hu => cl634 hu a1)
    let p13 := fun hu => cl368 hu p12
    let p14 := fun hu => cl236 hu p1
    let p15 := fun hu => cl329 a1 hu
    let p16 := fun hu => cl614 hu p10 p11 p13 p14 p15
    let p17 := of_not_ne (fun hu => cl6 p6 p16 hu)
    let p18 := fun hu => cl193 p17 hu
    cl146 p0 p5 p18
  have cl643 : col 16 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl641 hu a0)
    let p1 := fun hu => cl257 hu p0
    let p2 := fun hu => cl637 hu a0
    let p3 := of_not_ne (fun hu => cl34 p1 hu p2)
    let p4 := fun hu => cl267 p3 hu
    let p5 := fun hu => cl615 hu p3 a0
    let p6 := of_not_ne (fun hu => cl150 hu p4 p5)
    let p7 := fun hu => cl254 hu p6
    let p8 := fun hu => cl344 a0 hu
    let p9 := of_not_ne (fun hu => cl634 hu a0)
    let p10 := fun hu => cl302 hu p9
    let p11 := fun hu => cl287 hu a0
    let p12 := fun hu => cl197 hu p9
    let p13 := fun hu => cl642 hu a0
    let p14 := of_not_ne (fun hu => cl10 p12 p13 hu)
    let p15 := fun hu => cl196 p14 hu
    let p16 := of_not_ne (fun hu => cl46 p11 hu p15)
    let p17 := fun hu => cl285 p16 hu
    let p18 := of_not_ne (fun hu => cl54 p10 p17 hu)
    let p19 := fun hu => cl307 p18 hu
    let p20 := of_not_ne (fun hu => cl154 p8 hu p19)
    let p21 := fun hu => cl357 hu p20
    let p22 := fun hu => cl350 a0 hu
    let p23 := fun hu => cl75 p0 hu
    let p24 := fun hu => cl632 hu p2 p23 a0
    let p25 := fun hu => cl335 a0 hu
    let p26 := fun hu => cl261 p3 hu
    let p27 := of_not_ne (fun hu => cl126 p25 p26 hu)
    let p28 := fun hu => cl292 hu p27
    let p29 := of_not_ne (fun hu => cl50 p24 hu p28)
    let p30 := fun hu => cl297 p29 hu
    let p31 := of_not_ne (fun hu => cl162 p22 p30 hu)
    let p32 := fun hu => cl361 hu p31
    let p33 := of_not_ne (fun hu => cl70 hu p21 p32)
    let p34 := fun hu => cl224 hu p33
    let p35 := fun hu => cl219 hu p29
    let p36 := of_not_ne (fun hu => cl18 p34 p35 hu)
    let p37 := fun hu => cl217 p36 hu
    let p38 := of_not_ne (fun hu => cl30 p7 hu p37)
    let p39 := fun hu => cl323 a0 hu
    let p40 := fun hu => cl420 hu
    let p41 := of_not_ne (fun hu => cl78 p39 p40 hu)
    let p42 := fun hu => cl367 p41 hu
    let p43 := fun hu => cl338 a0 hu
    let p44 := of_not_ne (fun hu => cl430 p37 p34 p42 p43 hu)
    cl249 p38 p44
  have cl644 : col 0 = 2 → col 13 ≠ 1 → col 39 ≠ 0 → col 16 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl349 a3 hu
    let p1 := of_not_ne (fun hu => cl158 a2 hu p0)
    let p2 := fun hu => cl405 hu p1
    let p3 := fun hu => cl175 a0 hu
    let p4 := of_not_ne (fun hu => cl122 hu p2 p3)
    let p5 := fun hu => cl248 hu p4
    let p6 := fun hu => cl487 hu a3 p2
    let p7 := of_not_ne (fun hu => cl30 p5 hu p6)
    let p8 := fun hu => cl216 hu p7
    let p9 := fun hu => cl420 hu
    let p10 := fun hu => cl325 a3 hu
    let p11 := of_not_ne (fun hu => cl78 hu p9 p10)
    let p12 := fun hu => cl365 p11 hu
    let p13 := fun hu => cl346 a3 hu
    let p14 := of_not_ne (fun hu => cl585 a3 a2 p12 hu p6 p13 a1 a0)
    let p15 := fun hu => cl220 hu p14
    let p16 := of_not_ne (fun hu => cl18 hu p8 p15)
    let p17 := fun hu => cl419 hu
    let p18 := fun hu => cl401 p4 hu
    let p19 := fun hu => cl424 hu p6 p18 p2
    let p20 := of_not_ne (fun hu => cl142 p12 p19 hu)
    let p21 := fun hu => cl322 hu p20
    let p22 := of_not_ne (fun hu => cl62 hu p17 p21)
    cl221 p16 p22
  have cl645 : col 12 = 2 → col 37 ≠ 1 → col 7 ≠ 2 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl295 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu a1 p0)
    let p2 := fun hu => cl254 hu p1
    let p3 := of_not_ne (fun hu => cl30 p2 hu a2)
    let p4 := fun hu => cl216 hu p3
    let p5 := fun hu => cl220 hu a0
    let p6 := of_not_ne (fun hu => cl18 hu p4 p5)
    let p7 := fun hu => cl419 hu
    let p8 := fun hu => cl446 hu a3 a2 p4
    let p9 := of_not_ne (fun hu => cl62 hu p7 p8)
    cl221 p6 p9
  have cl646 : col 13 ≠ 1 → col 8 ≠ 0 → col 39 ≠ 0 → col 16 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl325 a3 hu
    let p2 := of_not_ne (fun hu => cl78 hu p0 p1)
    let p3 := fun hu => cl365 p2 hu
    let p4 := fun hu => cl514 a3 hu
    let p5 := fun hu => cl644 hu a0 a2 a3
    let p6 := of_not_ne (fun hu => cl2 p4 hu p5)
    let p7 := fun hu => cl177 p6 hu
    let p8 := fun hu => cl174 p6 hu
    let p9 := fun hu => cl487 hu a3 p8
    let p10 := fun hu => cl645 hu p7 p9 p3
    let p11 := fun hu => cl346 a3 hu
    let p12 := of_not_ne (fun hu => cl575 a3 hu p3 p10 p9 p11 a0)
    let p13 := fun hu => cl261 hu p12
    let p14 := of_not_ne (fun hu => cl34 a1 p13 hu)
    let p15 := fun hu => cl352 a3 hu
    let p16 := fun hu => cl470 hu a0 p3 p11 p10 p9 p15
    let p17 := of_not_ne (fun hu => cl50 hu p16 p10)
    let p18 := fun hu => cl293 p17 hu
    let p19 := of_not_ne (fun hu => cl150 p18 p7 hu)
    cl268 p14 p19
  have cl647 : col 4 = 1 → col 12 ≠ 2 → col 37 ≠ 1 → col 8 ≠ 0 → col 7 ≠ 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl219 a0 hu
    let p1 := of_not_ne (fun hu => cl50 hu p0 a1)
    let p2 := fun hu => cl290 p1 hu
    let p3 := of_not_ne (fun hu => cl126 p2 hu a5)
    let p4 := fun hu => cl261 hu p3
    let p5 := fun hu => cl216 a0 hu
    let p6 := of_not_ne (fun hu => cl30 hu p5 a4)
    let p7 := fun hu => cl254 p6 hu
    let p8 := of_not_ne (fun hu => cl150 p7 a2 hu)
    let p9 := fun hu => cl268 hu p8
    cl34 a3 p4 p9
  have cl648 : col 1 = 1 → col 39 ≠ 0 → col 5 ≠ 2 → col 16 = 2 → col 2 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl192 a0 hu
    let p1 := fun hu => cl343 a3 hu
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl263 hu p2
    let p4 := of_not_ne (fun hu => cl646 hu p3 a1 a3)
    let p5 := fun hu => cl57 p4 hu
    let p6 := fun hu => cl285 hu p4
    let p7 := of_not_ne (fun hu => cl438 a4 hu p5 p6)
    let p8 := of_not_ne (fun hu => cl439 p7 p5 hu)
    let p9 := fun hu => cl314 hu p8
    let p10 := fun hu => cl419 hu
    let p11 := of_not_ne (fun hu => cl62 p9 p10 hu)
    let p12 := fun hu => cl420 hu
    let p13 := fun hu => cl325 a3 hu
    let p14 := of_not_ne (fun hu => cl78 hu p12 p13)
    let p15 := fun hu => cl365 p14 hu
    let p16 := fun hu => cl349 a3 hu
    let p17 := of_not_ne (fun hu => cl158 a1 hu p16)
    let p18 := fun hu => cl405 hu p17
    let p19 := fun hu => cl487 hu a3 p18
    let p20 := of_not_ne (fun hu => cl446 p11 p15 p19 hu)
    let p21 := fun hu => cl514 a3 hu
    let p22 := fun hu => cl216 p20 hu
    let p23 := of_not_ne (fun hu => cl30 hu p22 p19)
    let p24 := fun hu => cl248 p23 hu
    let p25 := of_not_ne (fun hu => cl122 p24 p18 hu)
    let p26 := fun hu => cl175 hu p25
    let p27 := of_not_ne (fun hu => cl2 p21 hu p26)
    let p28 := fun hu => cl177 p27 hu
    let p29 := fun hu => cl645 hu p28 p19 p15
    let p30 := fun hu => cl337 a3 hu
    cl647 p20 p29 p28 p3 p19 p30
  have cl649 : col 24 ≠ 0 → col 28 = 1 → col 6 ≠ 0 → col 2 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl396 a1 hu
    let p1 := fun hu => cl205 a3 hu
    let p2 := fun hu => cl580 hu p0 p1 a0
    let p3 := of_not_ne (fun hu => cl26 a2 hu p2)
    let p4 := fun hu => cl246 p3 hu
    let p5 := fun hu => cl506 hu
    let p6 := of_not_ne (fun hu => cl166 hu p4 p5)
    let p7 := fun hu => cl410 hu p6
    let p8 := fun hu => cl240 p3 hu
    let p9 := of_not_ne (fun hu => cl98 a0 p8 hu)
    let p10 := fun hu => cl232 hu p9
    let p11 := fun hu => cl643 hu
    let p12 := fun hu => cl333 hu a1
    let p13 := of_not_ne (fun hu => cl66 p11 p12 hu)
    let p14 := fun hu => cl648 hu p7 p10 p13 a3
    let p15 := fun hu => cl187 hu p9
    let p16 := of_not_ne (fun hu => cl6 hu p14 p15)
    let p17 := fun hu => cl188 p16 hu
    let p18 := fun hu => cl331 p13 hu
    let p19 := of_not_ne (fun hu => cl110 p17 hu p18)
    let p20 := fun hu => cl234 hu p19
    let p21 := of_not_ne (fun hu => cl461 hu p20 a0 p1 p13)
    let p22 := fun hu => cl182 p16 hu
    let p23 := fun hu => cl191 p16 hu
    let p24 := fun hu => cl343 p13 hu
    let p25 := of_not_ne (fun hu => cl146 p23 hu p24)
    let p26 := fun hu => cl264 hu p25
    let p27 := fun hu => cl476 p13 hu p22 p26 p2
    let p28 := fun hu => cl199 a3 hu
    let p29 := of_not_ne (fun hu => cl102 p27 hu p28)
    cl369 p21 p29
  have cl650 : col 13 ≠ 1 → col 39 ≠ 0 → col 18 ≠ 2 → col 16 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl646 a0 hu a1 a3)
    let p1 := fun hu => cl257 p0 hu
    let p2 := fun hu => cl514 a3 hu
    let p3 := fun hu => cl644 hu a0 a1 a3
    let p4 := of_not_ne (fun hu => cl2 p2 hu p3)
    let p5 := fun hu => cl171 p4 hu
    cl74 p1 p5 a2
  have cl651 : col 39 ≠ 0 → col 18 ≠ 2 → col 20 ≠ 1 → col 16 = 2 → col 2 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl650 hu a0 a1 a3)
    let p1 := fun hu => cl57 p0 hu
    let p2 := fun hu => cl285 hu p0
    let p3 := of_not_ne (fun hu => cl438 a4 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl439 p3 p1 hu)
    let p5 := fun hu => cl314 hu p4
    let p6 := fun hu => cl419 hu
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl420 hu
    let p9 := fun hu => cl325 a3 hu
    let p10 := of_not_ne (fun hu => cl78 hu p8 p9)
    let p11 := fun hu => cl365 p10 hu
    let p12 := fun hu => cl349 a3 hu
    let p13 := of_not_ne (fun hu => cl158 a0 hu p12)
    let p14 := fun hu => cl405 hu p13
    let p15 := fun hu => cl487 hu a3 p14
    let p16 := of_not_ne (fun hu => cl446 p7 p11 p15 hu)
    let p17 := fun hu => cl514 a3 hu
    let p18 := fun hu => cl216 p16 hu
    let p19 := of_not_ne (fun hu => cl30 hu p18 p15)
    let p20 := fun hu => cl248 p19 hu
    let p21 := of_not_ne (fun hu => cl122 p20 p14 hu)
    let p22 := fun hu => cl175 hu p21
    let p23 := of_not_ne (fun hu => cl2 p17 hu p22)
    let p24 := fun hu => cl177 p23 hu
    let p25 := fun hu => cl645 hu p24 p15 p11
    let p26 := fun hu => cl337 a3 hu
    let p27 := of_not_ne (fun hu => cl647 p16 p25 p24 hu p15 p26)
    let p28 := fun hu => cl171 p23 hu
    let p29 := of_not_ne (fun hu => cl74 hu p28 a1)
    cl257 p27 p29
  have cl652 : col 41 = 1 → col 24 = 0 → col 21 ≠ 2 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl378 hu a0
    let p1 := of_not_ne (fun hu => cl86 hu p0 a2)
    let p2 := fun hu => cl246 hu a0
    let p3 := of_not_ne (fun hu => cl530 a1 a3 hu p2)
    cl374 p1 p3
  have cl653 : col 28 = 1 → col 6 ≠ 0 → col 2 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl649 hu a0 a1 a2)
    let p1 := fun hu => cl643 hu
    let p2 := fun hu => cl333 hu a0
    let p3 := of_not_ne (fun hu => cl66 p1 p2 hu)
    let p4 := fun hu => cl328 p3 hu
    let p5 := fun hu => cl205 a2 hu
    let p6 := fun hu => cl652 hu p0 p4 p5
    let p7 := fun hu => cl506 hu
    let p8 := of_not_ne (fun hu => cl166 hu p6 p7)
    let p9 := fun hu => cl410 hu p8
    let p10 := fun hu => cl386 p0 hu
    let p11 := of_not_ne (fun hu => cl138 p10 hu p5)
    let p12 := fun hu => cl372 hu p11
    let p13 := of_not_ne (fun hu => cl651 p9 hu p12 p3 a2)
    let p14 := fun hu => cl185 hu p0
    let p15 := fun hu => cl343 p3 hu
    let p16 := of_not_ne (fun hu => cl475 p13 p14 p15 hu)
    let p17 := fun hu => cl35 hu p16
    let p18 := of_not_ne (fun hu => cl646 hu p17 p9 p3)
    let p19 := fun hu => cl57 p18 hu
    let p20 := fun hu => cl285 hu p18
    let p21 := of_not_ne (fun hu => cl438 a2 hu p19 p20)
    let p22 := fun hu => cl417 hu
    let p23 := fun hu => cl274 hu p3
    let p24 := of_not_ne (fun hu => cl38 hu p22 p23)
    let p25 := fun hu => cl269 p24 hu
    let p26 := fun hu => cl184 hu p13
    let p27 := of_not_ne (fun hu => cl6 p14 hu p26)
    let p28 := of_not_ne (fun hu => cl648 p27 p9 hu p3 a2)
    let p29 := fun hu => cl229 p28 hu
    cl497 p21 p25 p29
  have cl654 : col 24 = 0 → col 39 ≠ 0 → col 16 = 2 → col 2 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl386 a0 hu
    let p1 := fun hu => cl205 a3 hu
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := fun hu => cl372 hu p2
    let p4 := of_not_ne (fun hu => cl651 a1 hu p3 a2 a3)
    let p5 := fun hu => cl185 hu a0
    let p6 := fun hu => cl343 a2 hu
    let p7 := of_not_ne (fun hu => cl475 p4 p5 p6 hu)
    let p8 := fun hu => cl35 hu p7
    let p9 := of_not_ne (fun hu => cl646 hu p8 a1 a2)
    let p10 := fun hu => cl57 p9 hu
    let p11 := fun hu => cl285 hu p9
    let p12 := of_not_ne (fun hu => cl438 a3 hu p10 p11)
    let p13 := fun hu => cl417 hu
    let p14 := fun hu => cl274 hu a2
    let p15 := of_not_ne (fun hu => cl38 hu p13 p14)
    let p16 := fun hu => cl269 p15 hu
    let p17 := fun hu => cl184 hu p4
    let p18 := of_not_ne (fun hu => cl6 p5 hu p17)
    let p19 := of_not_ne (fun hu => cl648 p18 a1 hu a2 a3)
    let p20 := fun hu => cl229 p19 hu
    cl497 p12 p16 p20
  have cl655 : col 41 = 0 → col 16 = 2 → col 6 ≠ 0 → col 2 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl410 hu a0
    let p1 := fun hu => cl654 hu p0 a1 a3
    let p2 := fun hu => cl377 hu a0
    let p3 := fun hu => cl328 a1 hu
    let p4 := of_not_ne (fun hu => cl86 p2 hu p3)
    let p5 := fun hu => cl375 p4 hu
    let p6 := fun hu => cl205 a3 hu
    let p7 := fun hu => cl580 hu p5 p6 p1
    let p8 := of_not_ne (fun hu => cl26 a2 hu p7)
    let p9 := fun hu => cl240 p8 hu
    let p10 := of_not_ne (fun hu => cl98 p1 p9 hu)
    let p11 := fun hu => cl232 hu p10
    let p12 := fun hu => cl648 hu p0 p11 a1 a3
    let p13 := fun hu => cl187 hu p10
    let p14 := of_not_ne (fun hu => cl6 hu p12 p13)
    let p15 := fun hu => cl188 p14 hu
    let p16 := fun hu => cl331 a1 hu
    let p17 := of_not_ne (fun hu => cl110 p15 hu p16)
    let p18 := fun hu => cl234 hu p17
    let p19 := of_not_ne (fun hu => cl461 hu p18 p1 p6 a1)
    let p20 := fun hu => cl182 p14 hu
    let p21 := fun hu => cl191 p14 hu
    let p22 := fun hu => cl343 a1 hu
    let p23 := of_not_ne (fun hu => cl146 p21 hu p22)
    let p24 := fun hu => cl264 hu p23
    let p25 := fun hu => cl476 a1 hu p20 p24 p7
    let p26 := fun hu => cl199 a3 hu
    let p27 := of_not_ne (fun hu => cl102 p25 hu p26)
    cl369 p19 p27
  have cl656 : col 16 = 2 → col 6 ≠ 0 → col 2 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl205 a2 hu
    let p1 := fun hu => cl653 hu a1 a2
    let p2 := fun hu => cl202 a2 hu
    let p3 := of_not_ne (fun hu => cl114 hu p1 p2)
    let p4 := fun hu => cl395 p3 hu
    let p5 := fun hu => cl655 hu a0 a1 a2
    let p6 := fun hu => cl506 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl246 hu p7
    let p9 := fun hu => cl530 hu p0 p4 p8
    let p10 := of_not_ne (fun hu => cl26 a1 p8 hu)
    let p11 := fun hu => cl241 p10 hu
    let p12 := of_not_ne (fun hu => cl468 p9 hu p11 p0 a0)
    let p13 := fun hu => cl13 hu a2
    let p14 := of_not_ne (fun hu => cl459 p12 p13 p0 hu)
    let p15 := fun hu => cl417 hu
    let p16 := fun hu => cl274 hu a0
    let p17 := of_not_ne (fun hu => cl38 hu p15 p16)
    let p18 := fun hu => cl269 p17 hu
    let p19 := fun hu => cl85 p12 hu
    cl497 p14 p18 p19
  have cl657 : col 22 = 0 → col 35 ≠ 0 → col 7 ≠ 2 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl314 hu a0
    let p1 := fun hu => cl419 hu
    let p2 := of_not_ne (fun hu => cl62 p0 p1 hu)
    let p3 := fun hu => cl353 hu a0
    let p4 := of_not_ne (fun hu => cl70 p3 hu a3)
    let p5 := fun hu => cl225 hu p4
    cl446 p2 a1 a2 p5
  have cl658 : col 22 ≠ 0 → col 25 = 0 → col 17 ≠ 2 → col 38 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl439 a1 hu a0)
    let p1 := fun hu => cl307 p0 hu
    let p2 := of_not_ne (fun hu => cl154 hu a3 p1)
    let p3 := fun hu => cl356 hu p2
    let p4 := fun hu => cl301 p0 hu
    let p5 := of_not_ne (fun hu => cl90 a0 hu p4)
    let p6 := fun hu => cl354 hu p5
    cl70 p3 p6 a2
  have cl659 : col 22 = 0 → col 17 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl353 hu a0
    let p1 := of_not_ne (fun hu => cl70 p0 hu a1)
    let p2 := fun hu => cl225 hu p1
    let p3 := fun hu => cl314 hu a0
    let p4 := fun hu => cl419 hu
    let p5 := of_not_ne (fun hu => cl62 p3 p4 hu)
    let p6 := fun hu => cl223 hu p5
    cl18 a2 p2 p6
  have cl660 : col 6 ≠ 0 → col 2 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl653 hu a0 a1
    let p1 := fun hu => cl202 a1 hu
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl395 p2 hu
    let p4 := fun hu => cl643 hu
    let p5 := fun hu => cl656 hu a0 a1
    let p6 := of_not_ne (fun hu => cl66 p4 hu p5)
    let p7 := fun hu => cl327 p6 hu
    let p8 := fun hu => cl571 hu p3 p7
    let p9 := fun hu => cl205 a1 hu
    let p10 := fun hu => cl530 hu p9 p3 p8
    let p11 := of_not_ne (fun hu => cl570 p8 a0 hu p10 p6 a1)
    let p12 := fun hu => cl342 p6 hu
    let p13 := of_not_ne (fun hu => cl26 a0 p8 hu)
    let p14 := fun hu => cl238 p13 hu
    let p15 := of_not_ne (fun hu => cl573 p11 hu p12 p14)
    let p16 := fun hu => cl266 p15 hu
    let p17 := fun hu => cl563 hu
    let p18 := fun hu => cl182 p11 hu
    let p19 := of_not_ne (fun hu => cl74 p18 hu p14)
    let p20 := fun hu => cl171 hu p19
    let p21 := of_not_ne (fun hu => cl2 p17 p20 hu)
    let p22 := fun hu => cl178 p21 hu
    let p23 := of_not_ne (fun hu => cl150 p16 hu p22)
    let p24 := fun hu => cl294 hu p23
    let p25 := fun hu => cl260 p15 hu
    let p26 := fun hu => cl336 p6 hu
    let p27 := of_not_ne (fun hu => cl126 p25 p26 hu)
    let p28 := fun hu => cl292 hu p27
    let p29 := of_not_ne (fun hu => cl50 hu p24 p28)
    let p30 := fun hu => cl296 p29 hu
    let p31 := fun hu => cl351 p6 hu
    let p32 := of_not_ne (fun hu => cl162 p30 p31 hu)
    let p33 := fun hu => cl361 hu p32
    let p34 := fun hu => cl568 p15 p26 hu p22
    let p35 := fun hu => cl659 hu p33 p34
    let p36 := fun hu => cl345 p6 hu
    let p37 := fun hu => cl658 p35 hu p33 p36
    let p38 := fun hu => cl288 hu p6
    let p39 := of_not_ne (fun hu => cl438 a1 p37 hu p38)
    let p40 := of_not_ne (fun hu => cl589 p39 p33 hu p37 p21)
    let p41 := fun hu => cl225 p40 hu
    let p42 := of_not_ne (fun hu => cl70 hu p41 p33)
    let p43 := fun hu => cl307 p39 hu
    let p44 := of_not_ne (fun hu => cl154 hu p36 p43)
    cl356 p42 p44
  have cl661 : col 40 = 2 → col 25 ≠ 0 → col 2 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl634 a1 hu
    let p1 := fun hu => cl352 hu a0
    let p2 := of_not_ne (fun hu => cl66 p0 hu p1)
    let p3 := fun hu => cl345 p2 hu
    let p4 := fun hu => cl288 hu p2
    let p5 := of_not_ne (fun hu => cl438 a2 a1 hu p4)
    let p6 := fun hu => cl307 p5 hu
    let p7 := of_not_ne (fun hu => cl154 hu p3 p6)
    let p8 := fun hu => cl13 hu a2
    let p9 := fun hu => cl205 a2 hu
    let p10 := fun hu => cl459 hu p8 p9 a1
    let p11 := fun hu => cl361 hu a0
    let p12 := of_not_ne (fun hu => cl660 hu a2)
    let p13 := fun hu => cl27 p12 hu
    let p14 := fun hu => cl239 p12 hu
    let p15 := fun hu => cl567 hu p13 p14 p2 a2
    let p16 := fun hu => cl242 p12 hu
    let p17 := fun hu => cl28 p12 hu
    let p18 := fun hu => cl436 p15 hu p16 p2 p17
    let p19 := of_not_ne (fun hu => cl70 p18 hu p11)
    let p20 := fun hu => cl225 hu p19
    let p21 := fun hu => cl563 hu
    let p22 := fun hu => cl245 p12 hu
    let p23 := fun hu => cl453 a0 hu
    let p24 := of_not_ne (fun hu => cl166 p22 hu p23)
    let p25 := fun hu => cl180 hu p24
    let p26 := of_not_ne (fun hu => cl2 p21 p25 hu)
    cl574 p7 p10 p8 p5 p11 p20 p26
  have cl662 : col 17 ≠ 1 → col 25 ≠ 0 → col 2 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl634 a1 hu
    let p1 := of_not_ne (fun hu => cl660 hu a2)
    let p2 := fun hu => cl236 p1 hu
    let p3 := fun hu => cl28 p1 hu
    let p4 := fun hu => cl562 a0 hu
    let p5 := fun hu => cl245 p1 hu
    let p6 := fun hu => cl506 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl180 hu p7
    let p9 := of_not_ne (fun hu => cl2 p4 p8 hu)
    let p10 := fun hu => cl172 p9 hu
    let p11 := of_not_ne (fun hu => cl74 p2 hu p10)
    let p12 := fun hu => cl258 hu p11
    let p13 := fun hu => cl485 hu p2 p3 a0 p12
    let p14 := of_not_ne (fun hu => cl66 p0 hu p13)
    let p15 := fun hu => cl351 p14 hu
    let p16 := fun hu => cl661 hu a1 a2
    let p17 := of_not_ne (fun hu => cl162 hu p15 p16)
    let p18 := fun hu => cl296 hu p17
    let p19 := fun hu => cl239 p1 hu
    let p20 := of_not_ne (fun hu => cl572 hu p19 p14 a2 p10)
    let p21 := fun hu => cl342 p14 hu
    let p22 := of_not_ne (fun hu => cl573 p20 hu p21 p10)
    let p23 := fun hu => cl266 p22 hu
    let p24 := fun hu => cl178 p9 hu
    let p25 := of_not_ne (fun hu => cl150 p23 hu p24)
    let p26 := fun hu => cl294 hu p25
    let p27 := fun hu => cl260 p22 hu
    let p28 := fun hu => cl336 p14 hu
    let p29 := of_not_ne (fun hu => cl126 p27 p28 hu)
    let p30 := fun hu => cl292 hu p29
    cl50 p18 p26 p30
  have cl663 : col 25 ≠ 0 → col 2 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl563 hu
    let p1 := fun hu => cl199 a1 hu
    let p2 := of_not_ne (fun hu => cl102 a0 hu p1)
    let p3 := fun hu => cl13 hu a1
    let p4 := fun hu => cl205 a1 hu
    let p5 := fun hu => cl459 hu p3 p4 a0
    let p6 := fun hu => cl634 a0 hu
    let p7 := of_not_ne (fun hu => cl662 hu a0 a1)
    let p8 := fun hu => cl73 p7 hu
    let p9 := fun hu => cl225 hu p7
    let p10 := fun hu => cl597 p2 p5 p6 p8 p9 a0 hu
    let p11 := of_not_ne (fun hu => cl2 p0 hu p10)
    let p12 := of_not_ne (fun hu => cl660 hu a1)
    let p13 := fun hu => cl245 p12 hu
    let p14 := fun hu => cl506 hu
    let p15 := of_not_ne (fun hu => cl166 p13 hu p14)
    cl180 p11 p15
  have cl664 : col 2 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl663 hu a0)
    let p1 := of_not_ne (fun hu => cl660 hu a0)
    let p2 := fun hu => cl239 p1 hu
    let p3 := fun hu => cl643 hu
    let p4 := fun hu => cl236 p1 hu
    let p5 := fun hu => cl563 hu
    let p6 := fun hu => cl245 p1 hu
    let p7 := fun hu => cl506 hu
    let p8 := of_not_ne (fun hu => cl166 p6 hu p7)
    let p9 := fun hu => cl180 hu p8
    let p10 := of_not_ne (fun hu => cl2 p5 p9 hu)
    let p11 := fun hu => cl172 p10 hu
    let p12 := of_not_ne (fun hu => cl74 p4 hu p11)
    let p13 := fun hu => cl258 hu p12
    let p14 := fun hu => cl28 p1 hu
    let p15 := fun hu => cl476 hu p0 p4 p13 p14
    let p16 := of_not_ne (fun hu => cl66 p3 hu p15)
    let p17 := of_not_ne (fun hu => cl572 hu p2 p16 a0 p11)
    let p18 := fun hu => cl342 p16 hu
    let p19 := of_not_ne (fun hu => cl573 p17 hu p18 p11)
    let p20 := fun hu => cl266 p19 hu
    let p21 := fun hu => cl178 p10 hu
    let p22 := of_not_ne (fun hu => cl150 p20 hu p21)
    let p23 := fun hu => cl294 hu p22
    let p24 := fun hu => cl260 p19 hu
    let p25 := fun hu => cl336 p16 hu
    let p26 := of_not_ne (fun hu => cl126 p24 p25 hu)
    let p27 := fun hu => cl292 hu p26
    let p28 := of_not_ne (fun hu => cl50 hu p23 p27)
    let p29 := fun hu => cl296 p28 hu
    let p30 := fun hu => cl351 p16 hu
    let p31 := of_not_ne (fun hu => cl162 p29 p30 hu)
    let p32 := fun hu => cl361 hu p31
    let p33 := fun hu => cl345 p16 hu
    let p34 := of_not_ne (fun hu => cl658 hu p0 p32 p33)
    let p35 := fun hu => cl568 p19 p25 hu p21
    cl659 p34 p32 p35
  have cl665 : col 1 = 2 → col 16 = 1 → col 29 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl330 a1 hu
    let p1 := fun hu => cl190 a0 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl233 hu p2
    let p4 := fun hu => cl187 a0 hu
    let p5 := fun hu => cl213 hu a1
    let p6 := fun hu => cl327 a1 hu
    let p7 := fun hu => cl571 hu a2 p6
    cl529 a3 p3 p4 p5 a2 p7
  have cl666 : col 0 = 2 → col 20 ≠ 1 → col 17 = 1 → col 25 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl643 hu
    let p1 := fun hu => cl368 hu a3
    let p2 := of_not_ne (fun hu => cl82 p1 a1 hu)
    let p3 := fun hu => cl373 p2 hu
    let p4 := fun hu => cl73 a2 hu
    let p5 := fun hu => cl357 a2 hu
    let p6 := of_not_ne (fun hu => cl658 hu a3 p4 p5)
    let p7 := of_not_ne (fun hu => cl659 p6 p4 hu)
    let p8 := fun hu => cl221 p7 hu
    let p9 := fun hu => cl419 hu
    let p10 := of_not_ne (fun hu => cl62 p8 p9 hu)
    let p11 := fun hu => cl92 p6 hu
    let p12 := fun hu => cl225 hu a2
    let p13 := fun hu => cl172 a0 hu
    let p14 := fun hu => cl565 hu p3 p10 a1 p11 p12 p13
    let p15 := of_not_ne (fun hu => cl66 p0 hu p14)
    let p16 := fun hu => cl336 p15 hu
    let p17 := fun hu => cl178 a0 hu
    let p18 := fun hu => cl568 hu p16 p7 p17
    let p19 := fun hu => cl342 p15 hu
    let p20 := fun hu => cl573 hu p18 p19 p13
    let p21 := fun hu => cl197 hu a3
    let p22 := fun hu => cl664 hu
    let p23 := of_not_ne (fun hu => cl10 p21 hu p22)
    let p24 := fun hu => cl204 p23 hu
    let p25 := of_not_ne (fun hu => cl138 hu p24 p3)
    let p26 := fun hu => cl398 hu p25
    let p27 := fun hu => cl665 hu p15 p26 a3
    let p28 := of_not_ne (fun hu => cl6 p20 hu p27)
    let p29 := fun hu => cl183 p28 hu
    let p30 := of_not_ne (fun hu => cl74 hu p29 p13)
    let p31 := fun hu => cl236 hu p30
    let p32 := fun hu => cl327 p15 hu
    let p33 := fun hu => cl571 hu p26 p32
    let p34 := fun hu => cl386 hu p25
    let p35 := fun hu => cl186 p28 hu
    let p36 := of_not_ne (fun hu => cl98 p34 p35 hu)
    let p37 := fun hu => cl241 hu p36
    cl26 p31 p33 p37
  have cl667 : col 16 = 1 → col 21 ≠ 0 → col 6 ≠ 0 → col 18 ≠ 1 → col 34 = 0 → col 25 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl398 hu a4
    let p1 := fun hu => cl327 a0 hu
    let p2 := fun hu => cl571 hu p0 p1
    let p3 := of_not_ne (fun hu => cl26 a2 p2 hu)
    let p4 := fun hu => cl238 p3 hu
    let p5 := of_not_ne (fun hu => cl74 hu a3 p4)
    let p6 := fun hu => cl182 hu p5
    let p7 := fun hu => cl244 p3 hu
    let p8 := of_not_ne (fun hu => cl613 a4 hu p7 a2)
    let p9 := fun hu => cl186 hu p8
    let p10 := fun hu => cl665 hu a0 p0 a5
    cl6 p6 p9 p10
  have cl668 : col 20 ≠ 1 → col 17 = 1 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl643 hu
    let p2 := fun hu => cl559 a2 hu
    let p3 := fun hu => cl666 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => cl2 p2 hu p3)
    let p5 := fun hu => cl180 p4 hu
    let p6 := fun hu => cl506 hu
    let p7 := of_not_ne (fun hu => cl166 hu p5 p6)
    let p8 := fun hu => cl377 hu p7
    let p9 := fun hu => cl245 hu p7
    let p10 := fun hu => cl171 p4 hu
    let p11 := fun hu => cl197 hu a2
    let p12 := fun hu => cl664 hu
    let p13 := of_not_ne (fun hu => cl10 p11 hu p12)
    let p14 := fun hu => cl204 p13 hu
    let p15 := fun hu => cl368 hu a2
    let p16 := of_not_ne (fun hu => cl82 p15 a0 hu)
    let p17 := fun hu => cl373 p16 hu
    let p18 := of_not_ne (fun hu => cl138 hu p14 p17)
    let p19 := fun hu => cl667 hu p8 p9 p10 p18 a2
    let p20 := of_not_ne (fun hu => cl66 p1 p19 hu)
    let p21 := fun hu => cl325 p20 hu
    let p22 := of_not_ne (fun hu => cl78 hu p0 p21)
    let p23 := fun hu => cl73 a1 hu
    let p24 := fun hu => cl357 a1 hu
    let p25 := of_not_ne (fun hu => cl658 hu a2 p23 p24)
    let p26 := fun hu => cl174 p4 hu
    let p27 := fun hu => cl487 hu p20 p26
    let p28 := of_not_ne (fun hu => cl657 p25 hu p27 p23)
    cl365 p22 p28
  have cl669 : col 6 ≠ 0 → col 6 ≠ 1 → col 17 = 1 → col 25 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl559 a3 hu
    let p1 := of_not_ne (fun hu => cl26 a0 a1 hu)
    let p2 := fun hu => cl244 p1 hu
    let p3 := fun hu => cl197 hu a3
    let p4 := fun hu => cl660 a0 hu
    let p5 := of_not_ne (fun hu => cl10 p3 hu p4)
    let p6 := fun hu => cl204 p5 hu
    let p7 := fun hu => cl368 hu a3
    let p8 := of_not_ne (fun hu => cl668 hu a2 a3)
    let p9 := fun hu => cl228 hu p8
    let p10 := fun hu => cl643 hu
    let p11 := fun hu => cl85 p8 hu
    let p12 := of_not_ne (fun hu => cl497 a3 hu p11)
    let p13 := fun hu => cl269 hu p12
    let p14 := fun hu => cl417 hu
    let p15 := of_not_ne (fun hu => cl38 p13 p14 hu)
    let p16 := fun hu => cl274 p15 hu
    let p17 := of_not_ne (fun hu => cl66 p10 hu p16)
    let p18 := fun hu => cl213 hu p17
    let p19 := fun hu => cl526 hu a3 p18
    let p20 := of_not_ne (fun hu => cl22 hu p9 p19)
    let p21 := fun hu => cl233 p20 hu
    let p22 := fun hu => cl614 hu p2 p6 p7 a0 p21
    let p23 := fun hu => cl330 p17 hu
    let p24 := of_not_ne (fun hu => cl110 p21 p23 hu)
    let p25 := fun hu => cl190 hu p24
    let p26 := of_not_ne (fun hu => cl6 hu p22 p25)
    let p27 := fun hu => cl182 p26 hu
    let p28 := fun hu => cl238 p1 hu
    let p29 := of_not_ne (fun hu => cl74 p27 hu p28)
    let p30 := fun hu => cl171 hu p29
    let p31 := of_not_ne (fun hu => cl2 p0 p30 hu)
    let p32 := fun hu => cl342 p17 hu
    let p33 := of_not_ne (fun hu => cl573 p26 hu p32 p28)
    let p34 := fun hu => cl336 p17 hu
    let p35 := fun hu => cl73 a2 hu
    let p36 := fun hu => cl357 a2 hu
    let p37 := of_not_ne (fun hu => cl658 hu a3 p35 p36)
    let p38 := of_not_ne (fun hu => cl659 p37 p35 hu)
    let p39 := of_not_ne (fun hu => cl568 p33 p34 p38 hu)
    cl178 p31 p39
  have cl670 : col 6 = 0 → col 1 ≠ 2 → col 36 ≠ 1 → col 31 ≠ 1 → col 4 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl242 a0 hu
    let p1 := fun hu => cl552 p0 hu
    let p2 := fun hu => cl245 a0 hu
    let p3 := fun hu => cl506 hu
    let p4 := of_not_ne (fun hu => cl166 p2 hu p3)
    let p5 := fun hu => cl180 hu p4
    let p6 := of_not_ne (fun hu => cl2 p1 p5 hu)
    let p7 := fun hu => cl178 p6 hu
    let p8 := fun hu => cl568 hu a3 a4 p7
    let p9 := fun hu => cl172 p6 hu
    let p10 := fun hu => cl573 hu p8 a2 p9
    let p11 := of_not_ne (fun hu => cl6 p10 hu a1)
    let p12 := fun hu => cl236 a0 hu
    let p13 := of_not_ne (fun hu => cl74 p12 hu p9)
    cl183 p11 p13
  have cl671 : col 17 = 1 → col 25 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl668 hu a0 a1)
    let p1 := fun hu => cl228 hu p0
    let p2 := fun hu => cl643 hu
    let p3 := fun hu => cl85 p0 hu
    let p4 := of_not_ne (fun hu => cl497 a1 hu p3)
    let p5 := fun hu => cl269 hu p4
    let p6 := fun hu => cl417 hu
    let p7 := of_not_ne (fun hu => cl38 p5 p6 hu)
    let p8 := fun hu => cl274 p7 hu
    let p9 := of_not_ne (fun hu => cl66 p2 hu p8)
    let p10 := fun hu => cl213 hu p9
    let p11 := fun hu => cl526 hu a1 p10
    let p12 := of_not_ne (fun hu => cl22 hu p1 p11)
    let p13 := fun hu => cl233 p12 hu
    let p14 := fun hu => cl330 p9 hu
    let p15 := of_not_ne (fun hu => cl110 p13 p14 hu)
    let p16 := fun hu => cl190 hu p15
    let p17 := fun hu => cl342 p9 hu
    let p18 := fun hu => cl336 p9 hu
    let p19 := fun hu => cl73 a0 hu
    let p20 := fun hu => cl357 a0 hu
    let p21 := of_not_ne (fun hu => cl658 hu a1 p19 p20)
    let p22 := of_not_ne (fun hu => cl659 p21 p19 hu)
    let p23 := fun hu => cl670 hu p16 p17 p18 p22
    let p24 := of_not_ne (fun hu => cl669 p23 hu a0 a1)
    let p25 := fun hu => cl327 p9 hu
    let p26 := of_not_ne (fun hu => cl571 p24 hu p25)
    let p27 := fun hu => cl240 p24 hu
    let p28 := fun hu => cl230 p12 hu
    let p29 := fun hu => cl197 hu a1
    let p30 := fun hu => cl664 hu
    let p31 := of_not_ne (fun hu => cl10 p29 hu p30)
    let p32 := fun hu => cl204 p31 hu
    let p33 := of_not_ne (fun hu => cl616 p27 p28 hu p23 p32)
    cl120 p26 p33
  have cl672 : col 16 = 1 → col 6 = 1 → col 6 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl240 a1 hu
    let p1 := fun hu => cl327 a0 hu
    let p2 := of_not_ne (fun hu => cl571 a1 hu p1)
    let p3 := fun hu => cl120 p2 hu
    let p4 := fun hu => cl197 hu a3
    let p5 := fun hu => cl660 a2 hu
    let p6 := of_not_ne (fun hu => cl10 p4 hu p5)
    let p7 := fun hu => cl204 p6 hu
    let p8 := of_not_ne (fun hu => cl616 p0 hu p3 a2 p7)
    let p9 := fun hu => cl230 hu p8
    let p10 := fun hu => cl213 hu a0
    let p11 := fun hu => cl526 hu a3 p10
    let p12 := of_not_ne (fun hu => cl22 p9 hu p11)
    let p13 := fun hu => cl368 hu a3
    let p14 := fun hu => cl398 p2 hu
    let p15 := of_not_ne (fun hu => cl138 p14 p7 hu)
    let p16 := fun hu => cl373 hu p15
    let p17 := of_not_ne (fun hu => cl82 p13 hu p16)
    cl228 p12 p17
  have cl673 : col 31 = 0 → col 16 = 2 → col 39 ≠ 0 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl514 a1 hu
    let p1 := fun hu => cl290 hu a0
    let p2 := fun hu => cl260 hu a0
    let p3 := of_not_ne (fun hu => cl646 hu p2 a2 a1)
    let p4 := fun hu => cl346 a1 hu
    let p5 := of_not_ne (fun hu => cl462 p3 hu a3 p4)
    let p6 := fun hu => cl314 hu p5
    let p7 := fun hu => cl419 hu
    let p8 := of_not_ne (fun hu => cl62 p6 p7 hu)
    let p9 := fun hu => cl420 hu
    let p10 := fun hu => cl325 a1 hu
    let p11 := of_not_ne (fun hu => cl78 hu p9 p10)
    let p12 := fun hu => cl365 p11 hu
    let p13 := fun hu => cl349 a1 hu
    let p14 := of_not_ne (fun hu => cl158 a2 hu p13)
    let p15 := fun hu => cl405 hu p14
    let p16 := fun hu => cl487 hu a1 p15
    let p17 := of_not_ne (fun hu => cl446 p8 p12 p16 hu)
    let p18 := fun hu => cl219 p17 hu
    let p19 := of_not_ne (fun hu => cl50 p1 p18 hu)
    let p20 := of_not_ne (fun hu => cl645 p19 hu p16 p12)
    let p21 := fun hu => cl177 hu p20
    let p22 := fun hu => cl216 p17 hu
    let p23 := of_not_ne (fun hu => cl30 hu p22 p16)
    let p24 := fun hu => cl248 p23 hu
    let p25 := of_not_ne (fun hu => cl122 p24 p15 hu)
    let p26 := fun hu => cl175 hu p25
    cl2 p0 p21 p26
  have cl674 : col 8 ≠ 0 → col 16 = 2 → col 39 ≠ 0 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl514 a1 hu
    let p1 := of_not_ne (fun hu => cl646 hu a0 a2 a1)
    let p2 := fun hu => cl346 a1 hu
    let p3 := of_not_ne (fun hu => cl462 p1 hu a3 p2)
    let p4 := fun hu => cl314 hu p3
    let p5 := fun hu => cl419 hu
    let p6 := of_not_ne (fun hu => cl62 p4 p5 hu)
    let p7 := fun hu => cl420 hu
    let p8 := fun hu => cl325 a1 hu
    let p9 := of_not_ne (fun hu => cl78 hu p7 p8)
    let p10 := fun hu => cl365 p9 hu
    let p11 := fun hu => cl349 a1 hu
    let p12 := of_not_ne (fun hu => cl158 a2 hu p11)
    let p13 := fun hu => cl405 hu p12
    let p14 := fun hu => cl487 hu a1 p13
    let p15 := of_not_ne (fun hu => cl446 p6 p10 p14 hu)
    let p16 := fun hu => cl216 p15 hu
    let p17 := of_not_ne (fun hu => cl30 hu p16 p14)
    let p18 := fun hu => cl254 p17 hu
    let p19 := fun hu => cl673 hu a1 a2 a3
    let p20 := fun hu => cl337 a1 hu
    let p21 := of_not_ne (fun hu => cl126 p19 hu p20)
    let p22 := fun hu => cl261 hu p21
    let p23 := of_not_ne (fun hu => cl34 a0 p22 hu)
    let p24 := fun hu => cl268 p23 hu
    let p25 := of_not_ne (fun hu => cl150 p18 hu p24)
    let p26 := fun hu => cl177 hu p25
    let p27 := fun hu => cl248 p17 hu
    let p28 := of_not_ne (fun hu => cl122 p27 p13 hu)
    let p29 := fun hu => cl175 hu p28
    cl2 p0 p26 p29
  have cl675 : col 6 = 1 → col 6 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl643 hu
    let p1 := fun hu => cl672 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => cl66 p0 p1 hu)
    let p3 := fun hu => cl246 a0 hu
    let p4 := fun hu => cl506 hu
    let p5 := of_not_ne (fun hu => cl166 hu p3 p4)
    let p6 := fun hu => cl410 hu p5
    let p7 := fun hu => cl671 hu a2
    let p8 := of_not_ne (fun hu => cl674 hu p2 p6 p7)
    let p9 := fun hu => cl257 p8 hu
    let p10 := fun hu => cl35 p8 hu
    let p11 := fun hu => cl29 a0 hu
    cl476 p2 a2 p9 p10 p11
  have cl676 : col 16 = 2 → col 6 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl274 hu a0
    let p2 := of_not_ne (fun hu => cl38 hu p0 p1)
    let p3 := fun hu => cl269 p2 hu
    let p4 := of_not_ne (fun hu => cl497 a2 p3 hu)
    let p5 := fun hu => cl85 hu p4
    let p6 := fun hu => cl460 hu p5 a0
    let p7 := fun hu => cl675 hu a1 a2
    let p8 := of_not_ne (fun hu => cl26 a1 p7 hu)
    let p9 := fun hu => cl241 p8 hu
    let p10 := fun hu => cl389 a2 hu
    let p11 := fun hu => cl423 hu
    let p12 := of_not_ne (fun hu => cl130 p10 p11 hu)
    let p13 := fun hu => cl283 hu p12
    let p14 := of_not_ne (fun hu => cl42 p3 hu p13)
    let p15 := fun hu => cl210 hu p14
    let p16 := fun hu => cl197 hu a2
    let p17 := fun hu => cl660 a1 hu
    let p18 := of_not_ne (fun hu => cl10 p16 hu p17)
    let p19 := fun hu => cl201 p18 hu
    let p20 := fun hu => cl334 a0 hu
    let p21 := of_not_ne (fun hu => cl114 hu p19 p20)
    let p22 := fun hu => cl395 p21 hu
    cl529 a2 p6 p9 p15 p22 p7
  have cl677 : col 1 = 0 → col 6 ≠ 0 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl640 a0 hu
    let p1 := fun hu => cl676 hu a1 a2
    let p2 := of_not_ne (fun hu => cl66 p0 hu p1)
    let p3 := fun hu => cl342 p2 hu
    let p4 := fun hu => cl675 hu a1 a2
    let p5 := of_not_ne (fun hu => cl26 a1 p4 hu)
    let p6 := fun hu => cl238 p5 hu
    let p7 := of_not_ne (fun hu => cl573 a0 hu p3 p6)
    let p8 := fun hu => cl266 p7 hu
    let p9 := fun hu => cl559 a2 hu
    let p10 := fun hu => cl182 a0 hu
    let p11 := of_not_ne (fun hu => cl74 p10 hu p6)
    let p12 := fun hu => cl171 hu p11
    let p13 := of_not_ne (fun hu => cl2 p9 p12 hu)
    let p14 := fun hu => cl178 p13 hu
    let p15 := of_not_ne (fun hu => cl150 p8 hu p14)
    let p16 := fun hu => cl294 hu p15
    let p17 := fun hu => cl260 p7 hu
    let p18 := fun hu => cl336 p2 hu
    let p19 := of_not_ne (fun hu => cl126 p17 p18 hu)
    let p20 := fun hu => cl292 hu p19
    let p21 := of_not_ne (fun hu => cl50 hu p16 p20)
    let p22 := fun hu => cl296 p21 hu
    let p23 := fun hu => cl351 p2 hu
    let p24 := of_not_ne (fun hu => cl162 p22 p23 hu)
    let p25 := fun hu => cl361 hu p24
    let p26 := fun hu => cl345 p2 hu
    let p27 := of_not_ne (fun hu => cl658 hu a2 p25 p26)
    let p28 := fun hu => cl568 p7 p18 hu p14
    cl659 p27 p25 p28
  have cl678 : col 8 = 0 → col 1 ≠ 0 → col 36 ≠ 1 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl257 a0 hu
    let p1 := fun hu => cl36 a0 hu
    let p2 := fun hu => cl452 hu p0 p1 a2
    let p3 := of_not_ne (fun hu => cl6 a1 hu p2)
    let p4 := of_not_ne (fun hu => cl74 p0 hu a3)
    cl183 p3 p4
  have cl679 : col 1 = 2 → col 16 = 1 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl368 hu a2
    let p1 := fun hu => cl330 a1 hu
    let p2 := fun hu => cl190 a0 hu
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl233 hu p3
    let p5 := fun hu => cl213 hu a1
    let p6 := fun hu => cl526 hu a2 p5
    let p7 := of_not_ne (fun hu => cl22 p4 hu p6)
    let p8 := fun hu => cl228 p7 hu
    let p9 := of_not_ne (fun hu => cl665 a0 a1 hu a2)
    let p10 := fun hu => cl398 p9 hu
    let p11 := fun hu => cl197 hu a2
    let p12 := fun hu => cl664 hu
    let p13 := of_not_ne (fun hu => cl10 p11 hu p12)
    let p14 := fun hu => cl204 p13 hu
    let p15 := of_not_ne (fun hu => cl138 p10 p14 hu)
    let p16 := fun hu => cl373 hu p15
    cl82 p0 p8 p16
  have cl680 : col 6 ≠ 0 → col 25 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl677 hu a0 a1
    let p1 := fun hu => cl643 hu
    let p2 := fun hu => cl676 hu a0 a1
    let p3 := of_not_ne (fun hu => cl66 p1 hu p2)
    let p4 := fun hu => cl679 hu p3 a1
    let p5 := of_not_ne (fun hu => cl6 p0 hu p4)
    let p6 := fun hu => cl186 p5 hu
    let p7 := fun hu => cl675 hu a0 a1
    let p8 := of_not_ne (fun hu => cl26 a0 p7 hu)
    let p9 := fun hu => cl244 p8 hu
    let p10 := fun hu => cl197 hu a1
    let p11 := fun hu => cl660 a0 hu
    let p12 := of_not_ne (fun hu => cl10 p10 hu p11)
    let p13 := fun hu => cl204 p12 hu
    let p14 := of_not_ne (fun hu => cl616 p6 hu p9 a0 p13)
    let p15 := fun hu => cl230 hu p14
    let p16 := fun hu => cl213 hu p3
    let p17 := fun hu => cl526 hu a1 p16
    let p18 := of_not_ne (fun hu => cl22 p15 hu p17)
    let p19 := fun hu => cl368 hu a1
    let p20 := fun hu => cl613 hu p6 p9 a0
    let p21 := of_not_ne (fun hu => cl138 p20 p13 hu)
    let p22 := fun hu => cl373 hu p21
    let p23 := of_not_ne (fun hu => cl82 p19 hu p22)
    cl228 p18 p23
  have cl681 : col 25 = 0 → False := fun a0 =>
    let p0 := fun hu => cl643 hu
    let p1 := of_not_ne (fun hu => cl680 hu a0)
    let p2 := fun hu => cl236 p1 hu
    let p3 := fun hu => cl559 a0 hu
    let p4 := fun hu => cl245 p1 hu
    let p5 := fun hu => cl506 hu
    let p6 := of_not_ne (fun hu => cl166 p4 hu p5)
    let p7 := fun hu => cl180 hu p6
    let p8 := of_not_ne (fun hu => cl2 p3 p7 hu)
    let p9 := fun hu => cl172 p8 hu
    let p10 := of_not_ne (fun hu => cl74 p2 hu p9)
    let p11 := fun hu => cl258 hu p10
    let p12 := fun hu => cl28 p1 hu
    let p13 := fun hu => cl476 hu a0 p2 p11 p12
    let p14 := of_not_ne (fun hu => cl66 p0 hu p13)
    let p15 := fun hu => cl351 p14 hu
    let p16 := fun hu => cl679 hu p14 a0
    let p17 := fun hu => cl242 p1 hu
    let p18 := fun hu => cl436 p16 hu p17 p14 p12
    let p19 := fun hu => cl671 hu a0
    let p20 := of_not_ne (fun hu => cl70 p18 p19 hu)
    let p21 := fun hu => cl361 p20 hu
    let p22 := of_not_ne (fun hu => cl162 hu p15 p21)
    let p23 := fun hu => cl296 hu p22
    let p24 := fun hu => cl342 p14 hu
    let p25 := fun hu => cl336 p14 hu
    let p26 := fun hu => cl670 p1 p16 p24 p25 hu
    let p27 := fun hu => cl226 hu p20
    let p28 := of_not_ne (fun hu => cl18 p26 hu p27)
    let p29 := fun hu => cl219 p28 hu
    let p30 := fun hu => cl183 hu p10
    let p31 := of_not_ne (fun hu => cl6 hu p30 p16)
    let p32 := of_not_ne (fun hu => cl573 p31 hu p24 p9)
    let p33 := fun hu => cl260 p32 hu
    let p34 := of_not_ne (fun hu => cl126 p33 p25 hu)
    let p35 := fun hu => cl292 hu p34
    cl50 p23 p29 p35
  have cl682 : col 17 = 2 → col 13 ≠ 2 → col 38 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl358 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu a2 p0)
    let p2 := fun hu => cl305 hu p1
    let p3 := of_not_ne (fun hu => cl54 p2 hu a1)
    let p4 := fun hu => cl681 hu
    let p5 := fun hu => cl625 hu a1 p4
    let p6 := fun hu => cl355 a0 hu
    let p7 := of_not_ne (fun hu => cl90 p5 hu p6)
    cl300 p3 p7
  have cl683 : col 24 = 2 → col 34 ≠ 0 → col 16 = 1 → col 1 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl388 a0 hu
    let p1 := of_not_ne (fun hu => cl138 a1 hu p0)
    let p2 := fun hu => cl204 hu p1
    let p3 := fun hu => cl664 hu
    let p4 := of_not_ne (fun hu => cl10 hu p2 p3)
    let p5 := fun hu => cl194 p4 hu
    let p6 := fun hu => cl288 hu a2
    let p7 := of_not_ne (fun hu => cl46 p5 p6 hu)
    let p8 := fun hu => cl286 p7 hu
    let p9 := fun hu => cl681 hu
    let p10 := fun hu => cl625 hu p8 p9
    let p11 := fun hu => cl345 a2 hu
    let p12 := fun hu => cl682 hu p8 p11
    let p13 := fun hu => cl596 hu p10 p12
    let p14 := fun hu => cl563 hu
    let p15 := fun hu => cl182 a3 hu
    let p16 := fun hu => cl191 a3 hu
    let p17 := fun hu => cl342 a2 hu
    let p18 := of_not_ne (fun hu => cl146 p16 p17 hu)
    let p19 := fun hu => cl265 hu p18
    let p20 := fun hu => cl333 a2 hu
    let p21 := fun hu => cl330 a2 hu
    let p22 := fun hu => cl213 hu a2
    let p23 := fun hu => cl241 hu a0
    let p24 := of_not_ne (fun hu => cl451 p4 p9 p19 hu p17 p20 p21 p22 p23)
    let p25 := fun hu => cl242 hu p24
    let p26 := of_not_ne (fun hu => cl26 p25 hu p23)
    let p27 := fun hu => cl237 p26 hu
    let p28 := of_not_ne (fun hu => cl74 p15 p27 hu)
    let p29 := fun hu => cl172 hu p28
    let p30 := of_not_ne (fun hu => cl2 p14 hu p29)
    let p31 := fun hu => cl174 p30 hu
    let p32 := fun hu => cl246 p26 hu
    let p33 := fun hu => cl69 a2 hu
    let p34 := fun hu => cl501 p33 hu
    let p35 := of_not_ne (fun hu => cl166 hu p32 p34)
    let p36 := fun hu => cl410 hu p35
    let p37 := fun hu => cl348 a2 hu
    let p38 := of_not_ne (fun hu => cl158 p36 p37 hu)
    let p39 := fun hu => cl406 hu p38
    let p40 := of_not_ne (fun hu => cl122 hu p31 p39)
    let p41 := fun hu => cl401 p40 hu
    let p42 := fun hu => cl339 a2 hu
    let p43 := of_not_ne (fun hu => cl134 p41 p42 hu)
    let p44 := fun hu => cl409 p43 hu
    let p45 := of_not_ne (fun hu => cl430 hu p13 p44 p41 p31)
    let p46 := fun hu => cl217 hu p45
    let p47 := of_not_ne (fun hu => cl18 p13 hu p46)
    let p48 := fun hu => cl225 p47 hu
    let p49 := of_not_ne (fun hu => cl70 hu p48 p12)
    let p50 := fun hu => cl351 a2 hu
    let p51 := fun hu => cl399 hu p1
    let p52 := fun hu => cl200 p4 hu
    let p53 := fun hu => cl188 a3 hu
    let p54 := fun hu => cl425 hu p8 p51 p44 p16 p41 p52 p53 p5 p31 p12 p23
    let p55 := of_not_ne (fun hu => cl429 p45 p54 p13 p31 hu p29)
    let p56 := fun hu => cl298 p55 hu
    let p57 := of_not_ne (fun hu => cl162 hu p50 p56)
    cl359 p49 p57
  have cl684 : col 34 ≠ 0 → col 16 = 1 → col 1 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl683 hu a0 a1 a2
    let p1 := fun hu => cl330 a1 hu
    let p2 := of_not_ne (fun hu => cl546 a2 hu p0 p1)
    let p3 := fun hu => cl681 hu
    let p4 := fun hu => cl185 a2 hu
    let p5 := of_not_ne (fun hu => cl98 p4 hu p0)
    let p6 := fun hu => cl387 p5 hu
    let p7 := of_not_ne (fun hu => cl138 a0 p6 hu)
    let p8 := fun hu => cl373 hu p7
    let p9 := fun hu => cl213 hu a1
    cl542 p2 p3 p8 p9
  have cl685 : col 16 = 1 → col 1 = 0 → col 1 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl681 hu
    let p1 := of_not_ne (fun hu => cl684 hu a0 a1)
    let p2 := fun hu => cl664 hu
    let p3 := of_not_ne (fun hu => cl516 p1 hu p2 p0)
    let p4 := fun hu => cl85 p3 hu
    let p5 := fun hu => cl213 hu a0
    let p6 := fun hu => cl542 hu p0 p4 p5
    let p7 := fun hu => cl228 hu p3
    let p8 := fun hu => cl330 a0 hu
    let p9 := fun hu => cl185 a1 hu
    let p10 := fun hu => cl455 hu p8 p9 a2
    cl22 p6 p7 p10
  have cl687 : col 17 = 1 → col 4 ≠ 0 → col 0 = 2 → col 29 ≠ 2 → col 5 ≠ 0 → col 13 ≠ 2 → col 16 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl357 a0 hu
    let p1 := fun hu => cl346 a6 hu
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl305 hu p2
    let p4 := of_not_ne (fun hu => cl54 p3 hu a5)
    let p5 := fun hu => cl285 hu p4
    let p6 := fun hu => cl289 hu a6
    let p7 := of_not_ne (fun hu => cl46 hu p5 p6)
    let p8 := fun hu => cl194 hu p7
    let p9 := fun hu => cl664 hu
    let p10 := of_not_ne (fun hu => cl10 p8 hu p9)
    let p11 := fun hu => cl201 p10 hu
    let p12 := fun hu => cl334 a6 hu
    let p13 := of_not_ne (fun hu => cl114 hu p11 p12)
    let p14 := fun hu => cl395 p13 hu
    let p15 := of_not_ne (fun hu => cl118 p14 hu a3)
    let p16 := fun hu => cl375 hu p15
    let p17 := fun hu => cl328 a6 hu
    let p18 := of_not_ne (fun hu => cl86 hu p16 p17)
    let p19 := fun hu => cl360 a0 hu
    let p20 := fun hu => cl352 a6 hu
    let p21 := of_not_ne (fun hu => cl162 hu p19 p20)
    let p22 := fun hu => cl296 hu p21
    let p23 := fun hu => cl225 hu a0
    let p24 := of_not_ne (fun hu => cl18 a1 p23 hu)
    let p25 := fun hu => cl220 p24 hu
    let p26 := of_not_ne (fun hu => cl50 p22 hu p25)
    let p27 := fun hu => cl294 p26 hu
    let p28 := fun hu => cl178 a2 hu
    let p29 := of_not_ne (fun hu => cl150 hu p27 p28)
    let p30 := fun hu => cl254 hu p29
    let p31 := fun hu => cl217 p24 hu
    let p32 := of_not_ne (fun hu => cl30 p30 hu p31)
    let p33 := fun hu => cl249 p32 hu
    let p34 := fun hu => cl175 a2 hu
    let p35 := of_not_ne (fun hu => cl122 hu p33 p34)
    let p36 := fun hu => cl404 p35 hu
    let p37 := fun hu => cl349 a6 hu
    let p38 := of_not_ne (fun hu => cl158 p36 hu p37)
    let p39 := fun hu => cl411 p38 hu
    let p40 := fun hu => cl181 a2 hu
    let p41 := of_not_ne (fun hu => cl166 hu p39 p40)
    cl377 p18 p41
  have cl688 : col 17 ≠ 1 → col 18 ≠ 2 → col 22 ≠ 0 → col 8 ≠ 1 → col 16 = 2 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl681 hu
    let p1 := of_not_ne (fun hu => cl511 a0 p0 a3 hu a4 a5)
    let p2 := fun hu => cl374 hu p1
    let p3 := fun hu => cl346 a4 hu
    let p4 := fun hu => cl462 hu a2 a0 p3
    let p5 := of_not_ne (fun hu => cl650 p4 hu a1 a4)
    let p6 := fun hu => cl410 p5 hu
    let p7 := fun hu => cl506 hu
    let p8 := of_not_ne (fun hu => cl166 p6 hu p7)
    let p9 := fun hu => cl378 hu p8
    let p10 := fun hu => cl328 a4 hu
    cl86 p2 p9 p10
  have cl691 : col 0 = 1 → col 1 = 0 → col 1 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl180 a0 hu
    let p1 := fun hu => cl505 a0 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl245 hu p2
    let p4 := fun hu => cl182 a1 hu
    let p5 := fun hu => cl171 a0 hu
    let p6 := of_not_ne (fun hu => cl74 p4 p5 hu)
    let p7 := fun hu => cl238 hu p6
    let p8 := of_not_ne (fun hu => cl26 p3 hu p7)
    let p9 := fun hu => cl243 p8 hu
    let p10 := fun hu => cl640 a1 hu
    let p11 := fun hu => cl685 hu a1 a2
    let p12 := of_not_ne (fun hu => cl66 p10 p11 hu)
    let p13 := fun hu => cl343 p12 hu
    let p14 := fun hu => cl191 a1 hu
    let p15 := of_not_ne (fun hu => cl146 p14 hu p13)
    let p16 := fun hu => cl264 hu p15
    let p17 := fun hu => cl481 hu p9 p13 p4 p16 p7
    let p18 := fun hu => cl681 hu
    let p19 := fun hu => cl177 a0 hu
    let p20 := fun hu => cl174 a0 hu
    let p21 := fun hu => cl487 hu p12 p20
    let p22 := fun hu => cl420 hu
    let p23 := fun hu => cl325 p12 hu
    let p24 := of_not_ne (fun hu => cl78 hu p22 p23)
    let p25 := fun hu => cl365 p24 hu
    let p26 := fun hu => cl645 hu p19 p21 p25
    let p27 := fun hu => cl259 hu p6
    let p28 := fun hu => cl352 p12 hu
    cl464 a2 p17 p18 p12 p26 p27 p21 p28
  have cl692 : col 13 ≠ 2 → col 37 ≠ 2 → col 30 ≠ 2 → col 18 ≠ 2 → col 8 ≠ 1 → col 16 = 2 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl681 hu
    let p1 := fun hu => cl625 hu a0 p0
    let p2 := of_not_ne (fun hu => cl688 hu a3 p1 a4 a5 a6)
    let p3 := fun hu => cl357 p2 hu
    let p4 := fun hu => cl346 a5 hu
    let p5 := of_not_ne (fun hu => cl154 hu p3 p4)
    let p6 := fun hu => cl305 hu p5
    let p7 := of_not_ne (fun hu => cl54 p6 hu a0)
    let p8 := fun hu => cl285 hu p7
    let p9 := fun hu => cl289 hu a5
    let p10 := of_not_ne (fun hu => cl46 hu p8 p9)
    let p11 := fun hu => cl194 hu p10
    let p12 := fun hu => cl664 hu
    let p13 := of_not_ne (fun hu => cl10 p11 hu p12)
    let p14 := fun hu => cl201 p13 hu
    let p15 := fun hu => cl334 a5 hu
    let p16 := of_not_ne (fun hu => cl114 hu p14 p15)
    let p17 := fun hu => cl395 p16 hu
    let p18 := fun hu => cl360 p2 hu
    let p19 := fun hu => cl352 a5 hu
    let p20 := of_not_ne (fun hu => cl162 hu p18 p19)
    let p21 := fun hu => cl296 hu p20
    let p22 := fun hu => cl73 p2 hu
    let p23 := fun hu => cl596 hu p1 p22
    let p24 := fun hu => cl225 hu p2
    let p25 := of_not_ne (fun hu => cl18 p23 p24 hu)
    let p26 := fun hu => cl220 p25 hu
    let p27 := of_not_ne (fun hu => cl50 p21 hu p26)
    let p28 := fun hu => cl294 p27 hu
    let p29 := of_not_ne (fun hu => cl150 hu p28 a1)
    let p30 := fun hu => cl254 hu p29
    let p31 := fun hu => cl217 p25 hu
    let p32 := of_not_ne (fun hu => cl30 p30 hu p31)
    let p33 := fun hu => cl249 p32 hu
    let p34 := of_not_ne (fun hu => cl122 hu p33 a2)
    let p35 := fun hu => cl404 p34 hu
    let p36 := fun hu => cl349 a5 hu
    let p37 := of_not_ne (fun hu => cl158 p35 hu p36)
    let p38 := fun hu => cl411 p37 hu
    let p39 := fun hu => cl506 hu
    let p40 := of_not_ne (fun hu => cl166 hu p38 p39)
    let p41 := fun hu => cl377 hu p40
    let p42 := fun hu => cl328 a5 hu
    let p43 := of_not_ne (fun hu => cl86 p41 hu p42)
    let p44 := fun hu => cl375 p43 hu
    let p45 := fun hu => cl245 hu p40
    let p46 := of_not_ne (fun hu => cl74 a6 hu a3)
    let p47 := fun hu => cl237 hu p46
    let p48 := of_not_ne (fun hu => cl26 p45 p47 hu)
    let p49 := fun hu => cl244 p48 hu
    cl118 p17 p44 p49
  have cl693 : col 1 = 0 → col 1 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl563 hu
    let p1 := fun hu => cl691 hu a0 a1
    let p2 := of_not_ne (fun hu => cl2 p0 p1 hu)
    let p3 := fun hu => cl178 p2 hu
    let p4 := fun hu => cl175 p2 hu
    let p5 := fun hu => cl172 p2 hu
    let p6 := fun hu => cl182 a0 hu
    let p7 := of_not_ne (fun hu => cl74 p6 hu p5)
    let p8 := fun hu => cl258 hu p7
    let p9 := fun hu => cl640 a0 hu
    let p10 := fun hu => cl685 hu a0 a1
    let p11 := of_not_ne (fun hu => cl66 p9 p10 hu)
    let p12 := of_not_ne (fun hu => cl692 hu p3 p4 p5 p8 p11 p6)
    let p13 := fun hu => cl57 hu p12
    let p14 := of_not_ne (fun hu => cl644 p2 p13 hu p11)
    let p15 := fun hu => cl410 p14 hu
    let p16 := fun hu => cl506 hu
    let p17 := of_not_ne (fun hu => cl166 p15 hu p16)
    let p18 := fun hu => cl378 hu p17
    let p19 := fun hu => cl328 p11 hu
    let p20 := of_not_ne (fun hu => cl86 hu p18 p19)
    let p21 := fun hu => cl374 p20 hu
    let p22 := fun hu => cl681 hu
    let p23 := fun hu => cl304 p12 hu
    let p24 := of_not_ne (fun hu => cl102 p22 hu p23)
    let p25 := fun hu => cl198 hu p24
    let p26 := fun hu => cl664 hu
    let p27 := of_not_ne (fun hu => cl10 hu p25 p26)
    let p28 := fun hu => cl200 p27 hu
    let p29 := fun hu => cl334 p11 hu
    let p30 := of_not_ne (fun hu => cl114 p28 hu p29)
    let p31 := fun hu => cl396 p30 hu
    let p32 := fun hu => cl185 a0 hu
    let p33 := fun hu => cl301 p12 hu
    let p34 := of_not_ne (fun hu => cl508 p32 hu p33 p8 p11 p6)
    let p35 := fun hu => cl400 hu p34
    cl118 p21 p31 p35
  have cl694 : col 41 = 1 → col 5 ≠ 0 → col 16 = 2 → col 6 ≠ 0 → col 0 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl378 hu a0
    let p1 := fun hu => cl328 a2 hu
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl374 p2 hu
    let p4 := fun hu => cl246 hu a0
    let p5 := of_not_ne (fun hu => cl26 a3 p4 hu)
    let p6 := fun hu => cl244 p5 hu
    let p7 := of_not_ne (fun hu => cl118 p3 hu p6)
    let p8 := fun hu => cl396 hu p7
    let p9 := fun hu => cl334 a2 hu
    let p10 := of_not_ne (fun hu => cl114 hu p8 p9)
    let p11 := fun hu => cl200 hu p10
    let p12 := fun hu => cl660 a3 hu
    let p13 := of_not_ne (fun hu => cl10 p11 hu p12)
    let p14 := fun hu => cl346 a2 hu
    let p15 := fun hu => cl680 a3 hu
    let p16 := fun hu => cl289 hu a2
    let p17 := of_not_ne (fun hu => cl479 p13 p14 p15 p16 hu)
    let p18 := fun hu => cl198 p13 hu
    let p19 := of_not_ne (fun hu => cl102 p15 p18 hu)
    let p20 := fun hu => cl304 hu p19
    let p21 := of_not_ne (fun hu => cl687 p17 hu a4 p6 a1 p20 a2)
    let p22 := fun hu => cl625 hu p20 p15
    let p23 := fun hu => cl73 p17 hu
    cl596 p21 p22 p23
  have cl695 : col 16 = 2 → col 8 ≠ 0 → col 18 = 0 → col 0 = 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl331 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu a4 p0)
    let p2 := fun hu => cl233 hu p1
    let p3 := fun hu => cl236 hu a2
    let p4 := fun hu => cl694 hu p2 a0 p3 a3
    let p5 := fun hu => cl181 a3 hu
    let p6 := of_not_ne (fun hu => cl166 hu p4 p5)
    let p7 := fun hu => cl410 hu p6
    let p8 := of_not_ne (fun hu => cl674 a1 a0 p7 hu)
    let p9 := of_not_ne (fun hu => cl644 a3 hu p7 a0)
    let p10 := fun hu => cl57 p9 hu
    let p11 := fun hu => cl680 p3 hu
    let p12 := fun hu => cl625 hu p10 p11
    let p13 := fun hu => cl73 p8 hu
    let p14 := fun hu => cl596 hu p12 p13
    let p15 := of_not_ne (fun hu => cl687 p8 p14 a3 hu p2 p10 a0)
    let p16 := fun hu => cl120 hu p15
    let p17 := fun hu => cl285 hu p9
    let p18 := fun hu => cl289 hu a0
    let p19 := of_not_ne (fun hu => cl46 hu p17 p18)
    let p20 := fun hu => cl194 hu p19
    let p21 := fun hu => cl660 p3 hu
    let p22 := of_not_ne (fun hu => cl10 p20 hu p21)
    let p23 := fun hu => cl204 p22 hu
    let p24 := fun hu => cl303 p9 hu
    let p25 := of_not_ne (fun hu => cl102 p11 p24 hu)
    let p26 := fun hu => cl370 hu p25
    let p27 := fun hu => cl417 hu
    let p28 := fun hu => cl274 hu a0
    let p29 := of_not_ne (fun hu => cl38 hu p27 p28)
    let p30 := fun hu => cl269 p29 hu
    let p31 := fun hu => cl244 hu p15
    cl488 a2 p16 p23 p26 p30 p0 p31
  have cl696 : col 4 = 2 → col 0 = 2 → col 1 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl643 hu
    let p1 := fun hu => cl693 hu a2
    let p2 := of_not_ne (fun hu => cl6 p1 hu a2)
    let p3 := fun hu => cl192 p2 hu
    let p4 := fun hu => cl172 a1 hu
    let p5 := fun hu => cl678 hu p1 p3 p4
    let p6 := fun hu => cl183 p2 hu
    let p7 := of_not_ne (fun hu => cl74 hu p6 p4)
    let p8 := fun hu => cl189 p2 hu
    let p9 := fun hu => cl695 hu p5 p7 a1 p8
    let p10 := of_not_ne (fun hu => cl66 p0 hu p9)
    let p11 := fun hu => cl339 p10 hu
    let p12 := fun hu => cl419 hu
    let p13 := fun hu => cl223 a0 hu
    let p14 := of_not_ne (fun hu => cl62 hu p12 p13)
    let p15 := fun hu => cl320 p14 hu
    let p16 := fun hu => cl175 a1 hu
    let p17 := fun hu => cl593 hu p11 p15 p16
    let p18 := fun hu => cl217 a0 hu
    let p19 := of_not_ne (fun hu => cl30 hu p17 p18)
    let p20 := fun hu => cl336 p10 hu
    let p21 := fun hu => cl220 a0 hu
    let p22 := fun hu => cl591 hu p3 p20 p1 p21 p4
    let p23 := fun hu => cl178 a1 hu
    let p24 := of_not_ne (fun hu => cl150 hu p22 p23)
    cl254 p19 p24
  have cl697 : col 13 ≠ 2 → col 0 = 2 → col 1 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl681 hu
    let p1 := fun hu => cl625 hu a0 p0
    let p2 := fun hu => cl643 hu
    let p3 := fun hu => cl693 hu a2
    let p4 := of_not_ne (fun hu => cl6 p3 hu a2)
    let p5 := fun hu => cl192 p4 hu
    let p6 := fun hu => cl172 a1 hu
    let p7 := fun hu => cl678 hu p3 p5 p6
    let p8 := fun hu => cl183 p4 hu
    let p9 := of_not_ne (fun hu => cl74 hu p8 p6)
    let p10 := fun hu => cl189 p4 hu
    let p11 := fun hu => cl695 hu p7 p9 a1 p10
    let p12 := of_not_ne (fun hu => cl66 p2 hu p11)
    let p13 := fun hu => cl345 p12 hu
    let p14 := fun hu => cl682 hu a0 p13
    let p15 := fun hu => cl596 hu p1 p14
    let p16 := fun hu => cl696 hu a1 a2
    let p17 := of_not_ne (fun hu => cl18 p15 hu p16)
    let p18 := fun hu => cl219 p17 hu
    let p19 := fun hu => cl225 p17 hu
    let p20 := of_not_ne (fun hu => cl70 hu p19 p14)
    let p21 := fun hu => cl359 p20 hu
    let p22 := fun hu => cl351 p12 hu
    let p23 := of_not_ne (fun hu => cl162 p21 p22 hu)
    let p24 := fun hu => cl298 hu p23
    let p25 := of_not_ne (fun hu => cl50 hu p18 p24)
    let p26 := fun hu => cl336 p12 hu
    let p27 := fun hu => cl591 hu p5 p26 p3 p24 p6
    let p28 := fun hu => cl178 a1 hu
    let p29 := of_not_ne (fun hu => cl150 hu p27 p28)
    cl293 p25 p29
  have cl698 : col 0 = 2 → col 1 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl681 hu
    let p1 := of_not_ne (fun hu => cl697 hu a0 a1)
    let p2 := fun hu => cl304 p1 hu
    let p3 := of_not_ne (fun hu => cl102 p0 hu p2)
    let p4 := fun hu => cl198 hu p3
    let p5 := fun hu => cl664 hu
    let p6 := of_not_ne (fun hu => cl10 hu p4 p5)
    let p7 := fun hu => cl194 p6 hu
    let p8 := fun hu => cl643 hu
    let p9 := fun hu => cl693 hu a1
    let p10 := of_not_ne (fun hu => cl6 p9 hu a1)
    let p11 := fun hu => cl192 p10 hu
    let p12 := fun hu => cl172 a0 hu
    let p13 := fun hu => cl678 hu p9 p11 p12
    let p14 := fun hu => cl183 p10 hu
    let p15 := of_not_ne (fun hu => cl74 hu p14 p12)
    let p16 := fun hu => cl189 p10 hu
    let p17 := fun hu => cl695 hu p13 p15 a0 p16
    let p18 := of_not_ne (fun hu => cl66 p8 hu p17)
    let p19 := fun hu => cl288 hu p18
    let p20 := fun hu => cl286 hu p1
    cl46 p7 p19 p20
  have cl699 : col 13 = 2 → col 18 ≠ 2 → col 39 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl681 hu
    let p1 := fun hu => cl304 a0 hu
    let p2 := of_not_ne (fun hu => cl102 p0 hu p1)
    let p3 := fun hu => cl198 hu p2
    let p4 := fun hu => cl664 hu
    let p5 := of_not_ne (fun hu => cl10 hu p3 p4)
    let p6 := fun hu => cl643 hu
    let p7 := fun hu => cl57 hu a0
    let p8 := fun hu => cl650 p7 a2 a1 hu
    let p9 := of_not_ne (fun hu => cl66 p6 hu p8)
    let p10 := fun hu => cl288 hu p9
    let p11 := fun hu => cl286 hu a0
    let p12 := of_not_ne (fun hu => cl46 hu p10 p11)
    cl194 p5 p12
  have cl700 : col 16 = 1 → col 13 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl681 hu
    let p1 := fun hu => cl625 hu a1 p0
    let p2 := fun hu => cl345 a0 hu
    let p3 := fun hu => cl682 hu a1 p2
    let p4 := fun hu => cl596 hu p1 p3
    let p5 := fun hu => cl563 hu
    let p6 := of_not_ne (fun hu => cl2 p5 hu a2)
    let p7 := fun hu => cl174 p6 hu
    let p8 := fun hu => cl180 p6 hu
    let p9 := fun hu => cl69 a0 hu
    let p10 := fun hu => cl501 p9 hu
    let p11 := of_not_ne (fun hu => cl166 hu p8 p10)
    let p12 := fun hu => cl410 hu p11
    let p13 := fun hu => cl348 a0 hu
    let p14 := of_not_ne (fun hu => cl158 p12 p13 hu)
    let p15 := fun hu => cl406 hu p14
    let p16 := of_not_ne (fun hu => cl122 hu p7 p15)
    let p17 := fun hu => cl401 p16 hu
    let p18 := fun hu => cl339 a0 hu
    let p19 := of_not_ne (fun hu => cl134 p17 p18 hu)
    let p20 := fun hu => cl409 p19 hu
    let p21 := of_not_ne (fun hu => cl430 hu p4 p20 p17 p7)
    let p22 := fun hu => cl217 hu p21
    let p23 := of_not_ne (fun hu => cl18 p4 hu p22)
    let p24 := fun hu => cl225 p23 hu
    let p25 := of_not_ne (fun hu => cl70 hu p24 p3)
    let p26 := fun hu => cl351 a0 hu
    let p27 := fun hu => cl256 p21 hu
    let p28 := of_not_ne (fun hu => cl429 p21 p27 p4 p7 hu a2)
    let p29 := fun hu => cl298 p28 hu
    let p30 := of_not_ne (fun hu => cl162 hu p26 p29)
    cl359 p25 p30
  have cl701 : col 18 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl563 hu
    let p1 := fun hu => cl698 hu a1
    let p2 := of_not_ne (fun hu => cl2 p0 hu p1)
    let p3 := fun hu => cl171 p2 hu
    let p4 := of_not_ne (fun hu => cl74 hu p3 a0)
    let p5 := fun hu => cl693 hu a1
    let p6 := of_not_ne (fun hu => cl6 p5 hu a1)
    let p7 := fun hu => cl192 p6 hu
    let p8 := fun hu => cl678 hu p5 p7 a0
    let p9 := fun hu => cl180 p2 hu
    let p10 := fun hu => cl506 hu
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl410 hu p11
    let p13 := fun hu => cl643 hu
    let p14 := fun hu => cl699 hu a0 p12
    let p15 := fun hu => cl700 hu p14 p1
    let p16 := of_not_ne (fun hu => cl66 p13 p15 hu)
    let p17 := of_not_ne (fun hu => cl646 hu p8 p12 p16)
    let p18 := fun hu => cl285 hu p17
    let p19 := fun hu => cl289 hu p16
    let p20 := of_not_ne (fun hu => cl46 hu p18 p19)
    let p21 := fun hu => cl194 hu p20
    let p22 := fun hu => cl664 hu
    let p23 := of_not_ne (fun hu => cl10 p21 hu p22)
    let p24 := fun hu => cl201 p23 hu
    let p25 := fun hu => cl334 p16 hu
    let p26 := of_not_ne (fun hu => cl114 hu p24 p25)
    let p27 := fun hu => cl395 p26 hu
    let p28 := fun hu => cl204 p23 hu
    let p29 := fun hu => cl681 hu
    let p30 := fun hu => cl303 p17 hu
    let p31 := of_not_ne (fun hu => cl102 p29 p30 hu)
    let p32 := fun hu => cl370 hu p31
    let p33 := fun hu => cl417 hu
    let p34 := fun hu => cl274 hu p16
    let p35 := of_not_ne (fun hu => cl38 hu p33 p34)
    let p36 := fun hu => cl269 p35 hu
    let p37 := fun hu => cl331 p16 hu
    let p38 := of_not_ne (fun hu => cl488 p4 p27 p28 p32 p36 p37 hu)
    let p39 := fun hu => cl377 hu p11
    let p40 := fun hu => cl328 p16 hu
    let p41 := of_not_ne (fun hu => cl86 p39 hu p40)
    let p42 := fun hu => cl375 p41 hu
    let p43 := of_not_ne (fun hu => cl118 p27 p42 hu)
    cl244 p38 p43
  have cl702 : col 16 = 2 → col 1 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl701 hu a1)
    let p1 := fun hu => cl693 hu a1
    let p2 := fun hu => cl343 a0 hu
    let p3 := of_not_ne (fun hu => cl475 p0 p1 p2 hu)
    let p4 := fun hu => cl261 p3 hu
    let p5 := fun hu => cl420 hu
    let p6 := fun hu => cl325 a0 hu
    let p7 := of_not_ne (fun hu => cl78 hu p5 p6)
    let p8 := fun hu => cl365 p7 hu
    let p9 := fun hu => cl514 a0 hu
    let p10 := fun hu => cl698 hu a1
    let p11 := of_not_ne (fun hu => cl2 p9 hu p10)
    let p12 := fun hu => cl177 p11 hu
    let p13 := fun hu => cl174 p11 hu
    let p14 := fun hu => cl487 hu a0 p13
    let p15 := fun hu => cl645 hu p12 p14 p8
    let p16 := fun hu => cl346 a0 hu
    let p17 := of_not_ne (fun hu => cl575 a0 p4 p8 p15 p14 p16 hu)
    let p18 := fun hu => cl285 hu p17
    let p19 := fun hu => cl289 hu a0
    let p20 := of_not_ne (fun hu => cl46 hu p18 p19)
    let p21 := fun hu => cl194 hu p20
    let p22 := fun hu => cl664 hu
    let p23 := of_not_ne (fun hu => cl10 p21 hu p22)
    let p24 := fun hu => cl180 p11 hu
    let p25 := fun hu => cl506 hu
    let p26 := of_not_ne (fun hu => cl166 hu p24 p25)
    let p27 := fun hu => cl245 hu p26
    let p28 := fun hu => cl238 hu p0
    let p29 := of_not_ne (fun hu => cl26 p27 hu p28)
    let p30 := fun hu => cl243 p29 hu
    let p31 := fun hu => cl681 hu
    let p32 := fun hu => cl259 hu p0
    let p33 := fun hu => cl352 a0 hu
    let p34 := of_not_ne (fun hu => cl464 a1 hu p31 a0 p15 p32 p14 p33)
    let p35 := fun hu => cl400 hu p34
    let p36 := of_not_ne (fun hu => cl118 hu p30 p35)
    let p37 := fun hu => cl395 hu p36
    let p38 := fun hu => cl334 a0 hu
    let p39 := of_not_ne (fun hu => cl114 p37 hu p38)
    cl201 p23 p39
  have cl703 : col 1 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl643 hu
    let p1 := fun hu => cl702 hu a0
    let p2 := of_not_ne (fun hu => cl66 p0 hu p1)
    let p3 := fun hu => cl288 hu p2
    let p4 := fun hu => cl698 hu a0
    let p5 := of_not_ne (fun hu => cl700 p2 hu p4)
    let p6 := fun hu => cl286 hu p5
    let p7 := of_not_ne (fun hu => cl46 hu p3 p6)
    let p8 := fun hu => cl194 hu p7
    let p9 := fun hu => cl681 hu
    let p10 := fun hu => cl304 p5 hu
    let p11 := of_not_ne (fun hu => cl102 p9 hu p10)
    let p12 := fun hu => cl198 hu p11
    let p13 := fun hu => cl664 hu
    cl10 p8 p12 p13
  have cl704 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl8 a0 hu
    cl693 a0 p0
  have cl706 : col 18 = 2 → False := fun a0 =>
    let p0 := fun hu => cl184 hu a0
    cl703 p0
  have cl707 : col 24 = 2 → False := fun a0 =>
    let p0 := fun hu => cl187 hu a0
    cl703 p0
  have cl708 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl190 hu a0
    cl703 p0
  have cl710 : col 4 = 1 → col 13 ≠ 2 → col 16 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl219 a0 hu
    let p1 := fun hu => cl225 a0 hu
    let p2 := fun hu => cl345 a2 hu
    let p3 := fun hu => cl682 hu a1 p2
    let p4 := of_not_ne (fun hu => cl70 hu p1 p3)
    let p5 := fun hu => cl359 p4 hu
    let p6 := fun hu => cl351 a2 hu
    let p7 := of_not_ne (fun hu => cl162 p5 p6 hu)
    let p8 := fun hu => cl298 hu p7
    let p9 := of_not_ne (fun hu => cl50 hu p0 p8)
    let p10 := fun hu => cl342 a2 hu
    let p11 := fun hu => cl336 a2 hu
    let p12 := fun hu => cl704 hu
    let p13 := fun hu => cl706 hu
    let p14 := fun hu => cl591 hu p10 p11 p12 p8 p13
    let p15 := of_not_ne (fun hu => cl700 a2 a1 hu)
    let p16 := fun hu => cl178 p15 hu
    let p17 := of_not_ne (fun hu => cl150 hu p14 p16)
    cl293 p9 p17
  have cl711 : col 39 ≠ 0 → col 16 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl342 a1 hu
    let p1 := fun hu => cl336 a1 hu
    let p2 := fun hu => cl704 hu
    let p3 := fun hu => cl706 hu
    let p4 := fun hu => cl699 hu p3 a0
    let p5 := fun hu => cl681 hu
    let p6 := fun hu => cl625 hu p4 p5
    let p7 := fun hu => cl345 a1 hu
    let p8 := fun hu => cl682 hu p4 p7
    let p9 := fun hu => cl596 hu p6 p8
    let p10 := fun hu => cl710 hu p4 a1
    let p11 := of_not_ne (fun hu => cl18 p9 p10 hu)
    let p12 := fun hu => cl220 p11 hu
    let p13 := fun hu => cl591 hu p0 p1 p2 p12 p3
    let p14 := of_not_ne (fun hu => cl700 a1 p4 hu)
    let p15 := fun hu => cl178 p14 hu
    let p16 := of_not_ne (fun hu => cl150 hu p13 p15)
    let p17 := fun hu => cl254 hu p16
    let p18 := fun hu => cl339 a1 hu
    let p19 := fun hu => cl419 hu
    let p20 := fun hu => cl223 p11 hu
    let p21 := of_not_ne (fun hu => cl62 hu p19 p20)
    let p22 := fun hu => cl320 p21 hu
    let p23 := fun hu => cl348 a1 hu
    let p24 := of_not_ne (fun hu => cl158 a0 p23 hu)
    let p25 := fun hu => cl406 hu p24
    let p26 := fun hu => cl593 hu p18 p22 p25
    let p27 := fun hu => cl217 p11 hu
    cl30 p17 p26 p27
  have cl712 : col 13 ≠ 2 → col 4 = 0 → col 38 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl682 hu a0 a2
    let p1 := of_not_ne (fun hu => cl596 a1 hu p0)
    let p2 := fun hu => cl681 hu
    cl625 p1 a0 p2
  have cl713 : col 12 ≠ 2 → col 16 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl342 a1 hu
    let p1 := fun hu => cl336 a1 hu
    let p2 := fun hu => cl704 hu
    let p3 := fun hu => cl706 hu
    let p4 := fun hu => cl591 hu p0 p1 p2 a0 p3
    let p5 := fun hu => cl560 a1 a0 hu
    let p6 := of_not_ne (fun hu => cl711 hu a1)
    let p7 := fun hu => cl410 p6 hu
    let p8 := fun hu => cl491 a0 hu
    let p9 := of_not_ne (fun hu => cl166 p7 hu p8)
    let p10 := fun hu => cl180 hu p9
    let p11 := of_not_ne (fun hu => cl2 p5 p10 hu)
    let p12 := fun hu => cl178 p11 hu
    let p13 := of_not_ne (fun hu => cl150 hu p4 p12)
    let p14 := fun hu => cl293 hu p13
    let p15 := of_not_ne (fun hu => cl50 p14 hu a0)
    let p16 := fun hu => cl219 hu p15
    let p17 := fun hu => cl254 hu p13
    let p18 := fun hu => cl404 hu p6
    let p19 := fun hu => cl175 p11 hu
    let p20 := of_not_ne (fun hu => cl122 p18 hu p19)
    let p21 := fun hu => cl249 hu p20
    let p22 := of_not_ne (fun hu => cl30 p17 p21 hu)
    let p23 := fun hu => cl217 hu p22
    let p24 := of_not_ne (fun hu => cl18 hu p16 p23)
    let p25 := fun hu => cl221 p24 hu
    let p26 := fun hu => cl419 hu
    let p27 := of_not_ne (fun hu => cl62 p25 p26 hu)
    let p28 := fun hu => cl67 hu a1
    let p29 := fun hu => cl345 a1 hu
    let p30 := of_not_ne (fun hu => cl712 hu p24 p29)
    let p31 := fun hu => cl564 hu p27 p28 p30 p16 p3
    let p32 := fun hu => cl664 hu
    let p33 := of_not_ne (fun hu => cl10 p31 hu p32)
    let p34 := fun hu => cl681 hu
    let p35 := fun hu => cl304 p30 hu
    let p36 := of_not_ne (fun hu => cl102 p34 hu p35)
    cl198 p33 p36
  have cl714 : col 13 = 2 → col 11 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl286 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a1 p0)
    let p2 := fun hu => cl194 hu p1
    let p3 := fun hu => cl681 hu
    let p4 := fun hu => cl304 a0 hu
    let p5 := of_not_ne (fun hu => cl102 p3 hu p4)
    let p6 := fun hu => cl198 hu p5
    let p7 := fun hu => cl664 hu
    cl10 p2 p6 p7
  have cl715 : col 16 = 1 → False := fun a0 =>
    let p0 := fun hu => cl288 hu a0
    let p1 := fun hu => cl714 hu p0
    let p2 := fun hu => cl345 a0 hu
    let p3 := fun hu => cl712 p1 hu p2
    let p4 := fun hu => cl710 hu p1 a0
    let p5 := of_not_ne (fun hu => cl713 hu a0)
    let p6 := fun hu => cl220 hu p5
    cl18 p3 p4 p6
  have cl716 : col 16 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl643 hu
    let p1 := fun hu => cl715 hu
    cl66 p0 p1 a0
  have cl718 : col 9 = 2 → False := fun a0 =>
    let p0 := fun hu => cl274 a0 hu
    cl716 p0
  have cl719 : col 11 = 2 → False := fun a0 =>
    let p0 := fun hu => cl289 a0 hu
    cl716 p0
  have cl721 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl328 hu a0
    cl716 p0
  have cl722 : col 28 = 2 → False := fun a0 =>
    let p0 := fun hu => cl334 hu a0
    cl716 p0
  have cl725 : col 38 = 2 → False := fun a0 =>
    let p0 := fun hu => cl346 hu a0
    cl716 p0
  have cl728 : col 9 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl718 hu
    cl38 a0 p0 p1
  have cl730 : col 10 = 0 → False := fun a0 =>
    let p0 := fun hu => cl269 hu a0
    cl728 p0
  have cl732 : col 2 = 0 → col 13 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl11 a0 hu
    let p1 := fun hu => cl194 a0 hu
    let p2 := fun hu => cl719 hu
    let p3 := of_not_ne (fun hu => cl46 p1 hu p2)
    let p4 := fun hu => cl285 p3 hu
    let p5 := fun hu => cl706 hu
    let p6 := of_not_ne (fun hu => cl716 hu)
    let p7 := of_not_ne (fun hu => cl650 p4 hu p5 p6)
    let p8 := fun hu => cl410 p7 hu
    let p9 := fun hu => cl506 hu
    let p10 := of_not_ne (fun hu => cl166 p8 hu p9)
    let p11 := fun hu => cl378 hu p10
    let p12 := fun hu => cl721 hu
    let p13 := of_not_ne (fun hu => cl86 hu p11 p12)
    let p14 := fun hu => cl374 p13 hu
    let p15 := fun hu => cl200 a0 hu
    let p16 := fun hu => cl722 hu
    let p17 := of_not_ne (fun hu => cl114 p15 hu p16)
    let p18 := fun hu => cl396 p17 hu
    let p19 := of_not_ne (fun hu => cl118 p14 p18 hu)
    let p20 := fun hu => cl400 p19 hu
    let p21 := fun hu => cl197 a0 hu
    let p22 := fun hu => cl459 hu p0 p20 p21
    let p23 := fun hu => cl707 hu
    let p24 := of_not_ne (fun hu => cl468 hu p22 p23 p20 p6)
    let p25 := fun hu => cl246 hu p10
    cl530 p24 p20 p14 p25
  have cl733 : col 0 ≠ 2 → col 0 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl2 hu a1 a0)
    cl563 p0
  have cl734 : col 2 ≠ 1 → col 2 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl10 a1 a0 hu)
    cl664 p0
  have cl739 : col 18 ≠ 0 → col 18 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl74 a0 a1 hu)
    let p1 := fun hu => cl184 hu p0
    cl703 p1
  have cl740 : col 21 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl86 a0 a1 hu)
    let p1 := fun hu => cl328 hu p0
    cl716 p1
  have cl741 : col 24 ≠ 0 → col 24 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl98 a0 a1 hu)
    let p1 := fun hu => cl187 hu p0
    cl703 p1
  have cl742 : col 25 ≠ 1 → col 25 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl102 hu a0 a1)
    cl681 p0
  have cl744 : col 28 ≠ 0 → col 28 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl114 a0 a1 hu)
    let p1 := fun hu => cl334 hu p0
    cl716 p1
  have cl751 : col 39 ≠ 0 → col 39 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl158 a0 a1 hu)
    let p1 := fun hu => cl349 hu p0
    cl716 p1
  have cl752 : col 40 ≠ 0 → col 40 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl162 a0 a1 hu)
    let p1 := fun hu => cl352 hu p0
    cl716 p1
  have cl753 : col 41 ≠ 0 → col 41 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl166 a0 a1 hu)
    cl506 p0
  have cl760 : col 5 = 0 → col 20 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl460 a0 a1 hu
    cl716 p0
  have cl767 : col 2 = 1 → col 17 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl725 hu
    let p1 := fun hu => cl681 hu
    let p2 := fun hu => cl719 hu
    cl479 a0 p0 p1 p2 a1
  have cl772 : col 18 = 0 → col 6 ≠ 2 → col 29 ≠ 0 → col 20 ≠ 2 → col 34 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl730 hu
    let p1 := fun hu => cl708 hu
    cl488 a0 a2 a4 a3 p0 p1 a1
  have cl798 : col 22 = 0 → col 13 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl625 a0 a1 hu)
    cl681 p0
  have cl814 : col 5 ≠ 0 → col 6 ≠ 0 → col 41 = 1 → col 0 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl694 a2 a0 hu a1 a3
    cl716 p0
  have cl816 : col 13 = 2 → col 39 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl699 a0 hu a1)
    cl706 p0
  have cl817 : col 39 = 0 → col 13 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl404 hu a0
    let p1 := fun hu => cl410 a0 hu
    let p2 := of_not_ne (fun hu => cl753 p1 hu)
    let p3 := fun hu => cl180 hu p2
    let p4 := of_not_ne (fun hu => cl733 hu p3)
    let p5 := fun hu => cl175 p4 hu
    let p6 := of_not_ne (fun hu => cl122 p0 hu p5)
    let p7 := fun hu => cl249 hu p6
    let p8 := fun hu => cl798 hu a1
    let p9 := fun hu => cl732 hu a1
    let p10 := of_not_ne (fun hu => cl734 hu p9)
    let p11 := of_not_ne (fun hu => cl767 p10 hu)
    let p12 := fun hu => cl73 p11 hu
    let p13 := fun hu => cl596 hu p8 p12
    let p14 := fun hu => cl225 hu p11
    let p15 := of_not_ne (fun hu => cl18 p13 p14 hu)
    let p16 := fun hu => cl217 p15 hu
    let p17 := of_not_ne (fun hu => cl30 hu p7 p16)
    let p18 := fun hu => cl360 p11 hu
    let p19 := of_not_ne (fun hu => cl752 hu p18)
    let p20 := fun hu => cl296 hu p19
    let p21 := fun hu => cl220 p15 hu
    let p22 := of_not_ne (fun hu => cl50 p20 hu p21)
    let p23 := fun hu => cl294 p22 hu
    let p24 := fun hu => cl178 p4 hu
    let p25 := of_not_ne (fun hu => cl150 hu p23 p24)
    cl254 p17 p25
  have cl818 : col 13 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl732 hu a0
    let p1 := of_not_ne (fun hu => cl734 hu p0)
    let p2 := fun hu => cl201 p1 hu
    let p3 := of_not_ne (fun hu => cl744 hu p2)
    let p4 := fun hu => cl395 p3 hu
    let p5 := fun hu => cl817 hu a0
    let p6 := of_not_ne (fun hu => cl751 p5 hu)
    let p7 := fun hu => cl411 p6 hu
    let p8 := of_not_ne (fun hu => cl753 hu p7)
    let p9 := fun hu => cl377 hu p8
    let p10 := of_not_ne (fun hu => cl740 p9 hu)
    let p11 := fun hu => cl375 p10 hu
    let p12 := of_not_ne (fun hu => cl118 p4 p11 hu)
    let p13 := fun hu => cl244 hu p12
    let p14 := fun hu => cl198 p1 hu
    let p15 := of_not_ne (fun hu => cl742 p14 hu)
    let p16 := fun hu => cl370 hu p15
    let p17 := fun hu => cl204 p1 hu
    let p18 := fun hu => cl772 hu p13 p4 p16 p17
    let p19 := fun hu => cl245 hu p8
    let p20 := of_not_ne (fun hu => cl26 p19 hu p13)
    let p21 := fun hu => cl237 p20 hu
    cl739 p18 p21
  have cl822 : col 25 = 2 → False := fun a0 =>
    let p0 := fun hu => cl304 hu a0
    cl818 p0
  have cl828 : col 41 = 0 → False := fun a0 =>
    let p0 := fun hu => cl410 hu a0
    let p1 := fun hu => cl816 hu p0
    cl818 p1
  have cl830 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl195 a0 hu
    let p1 := fun hu => cl714 hu p0
    cl818 p1
  have cl831 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl369 a0 hu
    let p1 := of_not_ne (fun hu => cl742 p0 hu)
    cl822 p1
  have cl832 : col 41 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl753 hu a0)
    cl828 p0
  have cl834 : col 34 = 0 → False := fun a0 =>
    let p0 := fun hu => cl203 hu a0
    let p1 := of_not_ne (fun hu => cl734 hu p0)
    cl830 p1
  have cl835 : col 5 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl760 a0 hu)
    cl831 p0
  have cl836 : col 0 = 1 → False := fun a0 =>
    let p0 := fun hu => cl180 a0 hu
    let p1 := of_not_ne (fun hu => cl753 hu p0)
    cl828 p1
  have cl838 : col 21 = 1 → False := fun a0 =>
    let p0 := fun hu => cl378 a0 hu
    let p1 := of_not_ne (fun hu => cl753 hu p0)
    cl828 p1
  have cl839 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl200 hu a0
    let p1 := of_not_ne (fun hu => cl734 hu p0)
    cl830 p1
  have cl840 : col 0 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl733 a0 hu)
    cl836 p0
  have cl845 : col 6 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl835 hu
    let p1 := of_not_ne (fun hu => cl832 hu)
    let p2 := of_not_ne (fun hu => cl840 hu)
    cl814 p0 a0 p1 p2
  have cl846 : col 29 = 0 → False := fun a0 =>
    let p0 := fun hu => cl374 hu a0
    let p1 := of_not_ne (fun hu => cl740 p0 hu)
    cl838 p1
  have cl847 : col 29 = 1 → False := fun a0 =>
    let p0 := fun hu => cl396 hu a0
    let p1 := of_not_ne (fun hu => cl744 hu p0)
    cl839 p1
  have cl851 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl239 hu a0
    cl845 p0
  have cl852 : col 29 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl846 hu
    let p1 := fun hu => cl847 hu
    cl118 p0 p1 a0
  have cl857 : col 24 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl741 hu a0)
    cl851 p0
  have cl858 : col 34 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl857 hu)
    let p1 := fun hu => cl834 hu
    let p2 := of_not_ne (fun hu => cl138 p1 hu a0)
    cl387 p0 p2
  have cl859 : False := 
    let p0 := of_not_ne (fun hu => cl852 hu)
    let p1 := of_not_ne (fun hu => cl858 hu)
    cl400 p0 p1
  exact cl859
