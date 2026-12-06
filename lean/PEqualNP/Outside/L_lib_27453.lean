import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27453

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

end PEqualNP.Outside.L_lib_27453

open PEqualNP.Outside.L_lib_27453 in
theorem PEqualNP.Outside.L_lib_27453 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 18), (0, 26), (0, 29), (1, 8), (1, 13), (1, 20), (1, 25), (2, 3), (2, 23), (2, 27), (3, 6), (3, 10), (3, 20), (3, 25), (3, 29), (3, 30), (3, 31), (3, 34), (4, 8), (4, 13), (4, 24), (4, 27), (5, 18), (5, 22), (5, 29), (5, 30), (5, 33), (6, 11), (6, 24), (7, 24), (7, 27), (7, 28), (8, 9), (8, 36), (9, 10), (9, 12), (9, 20), (10, 11), (11, 12), (11, 32), (12, 21), (12, 36), (13, 32), (13, 37), (14, 16), (14, 33), (14, 35), (15, 26), (15, 28), (15, 29), (16, 17), (16, 22), (16, 35), (17, 22), (17, 33), (18, 28), (18, 31), (19, 26), (19, 28), (19, 35), (21, 23), (21, 32), (21, 37), (22, 35), (23, 34), (23, 36), (24, 32), (25, 37), (26, 30), (26, 31), (27, 36), (34, 37)] →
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
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 16) (col0 22) (col0 n)
  have h : ∀ e ∈ [(0, 18), (0, 26), (0, 29), (1, 8), (1, 13), (1, 20), (1, 25), (2, 3), (2, 23), (2, 27), (3, 6), (3, 10), (3, 20), (3, 25), (3, 29), (3, 30), (3, 31), (3, 34), (4, 8), (4, 13), (4, 24), (4, 27), (5, 18), (5, 22), (5, 29), (5, 30), (5, 33), (6, 11), (6, 24), (7, 24), (7, 27), (7, 28), (8, 9), (8, 36), (9, 10), (9, 12), (9, 20), (10, 11), (11, 12), (11, 32), (12, 21), (12, 36), (13, 32), (13, 37), (14, 16), (14, 33), (14, 35), (15, 26), (15, 28), (15, 29), (16, 17), (16, 22), (16, 35), (17, 22), (17, 33), (18, 28), (18, 31), (19, 26), (19, 28), (19, 35), (21, 23), (21, 32), (21, 37), (22, 35), (23, 34), (23, 36), (24, 32), (25, 37), (26, 30), (26, 31), (27, 36), (34, 37)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 16) (col0 22) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 16 = 0 := perm_left (col0 16) (col0 22)
  have cv0 : col 22 = 1 := perm_right (col0 16) (col0 22) h_uv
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
  have ⟨e47, h⟩ := peel h
  have ⟨e48, h⟩ := peel h
  have ⟨e49, h⟩ := peel h
  have ⟨e50, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e71 := (peel h).1
  have cl0 : col 16 ≠ 0 → False := fun h => h cu0
  have cl1 : col 22 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl7 : col 1 = 0 → col 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl15 : col 3 = 0 → col 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl16 : col 3 = 0 → col 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl19 : col 4 = 0 → col 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl36 : col 8 = 0 → col 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl37 : col 8 = 1 → col 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl40 : col 9 = 0 → col 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl56 : col 13 = 0 → col 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl85 : col 20 = 1 → col 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl88 : col 21 = 0 → col 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl89 : col 21 = 1 → col 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl99 : col 24 = 0 → col 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl105 : col 25 = 1 → col 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl112 : col 27 = 0 → col 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl113 : col 27 = 1 → col 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl131 : col 32 = 0 → col 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl132 : col 32 = 0 → col 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl133 : col 32 = 1 → col 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl140 : col 34 = 0 → col 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl147 : col 36 = 0 → col 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl149 : col 36 = 1 → col 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 0 = 0 → col 18 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl155 : col 0 = 1 → col 18 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl159 : col 0 = 2 → col 26 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl160 : col 0 = 0 → col 29 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl161 : col 0 = 1 → col 29 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl163 : col 1 = 0 → col 8 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl164 : col 1 = 1 → col 8 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl165 : col 1 = 2 → col 8 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl166 : col 1 = 0 → col 13 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl167 : col 1 = 1 → col 13 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl168 : col 1 = 2 → col 13 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl169 : col 1 = 0 → col 20 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl170 : col 1 = 1 → col 20 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl171 : col 1 = 2 → col 20 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl172 : col 1 = 0 → col 25 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl173 : col 1 = 1 → col 25 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl174 : col 1 = 2 → col 25 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl175 : col 2 = 0 → col 3 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl176 : col 2 = 1 → col 3 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl177 : col 2 = 2 → col 3 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl178 : col 2 = 0 → col 23 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl179 : col 2 = 1 → col 23 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl180 : col 2 = 2 → col 23 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl181 : col 2 = 0 → col 27 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl182 : col 2 = 1 → col 27 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl183 : col 2 = 2 → col 27 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl184 : col 3 = 0 → col 6 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl185 : col 3 = 1 → col 6 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl186 : col 3 = 2 → col 6 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl187 : col 3 = 0 → col 10 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl188 : col 3 = 1 → col 10 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl189 : col 3 = 2 → col 10 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl190 : col 3 = 0 → col 20 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl191 : col 3 = 1 → col 20 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl192 : col 3 = 2 → col 20 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl193 : col 3 = 0 → col 25 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl194 : col 3 = 1 → col 25 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl195 : col 3 = 2 → col 25 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl196 : col 3 = 0 → col 29 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl197 : col 3 = 1 → col 29 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl199 : col 3 = 0 → col 30 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl200 : col 3 = 1 → col 30 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl202 : col 3 = 0 → col 31 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl203 : col 3 = 1 → col 31 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl204 : col 3 = 2 → col 31 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl205 : col 3 = 0 → col 34 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl206 : col 3 = 1 → col 34 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl207 : col 3 = 2 → col 34 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl208 : col 4 = 0 → col 8 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl209 : col 4 = 1 → col 8 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl210 : col 4 = 2 → col 8 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl211 : col 4 = 0 → col 13 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl212 : col 4 = 1 → col 13 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl213 : col 4 = 2 → col 13 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl214 : col 4 = 0 → col 24 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl215 : col 4 = 1 → col 24 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl216 : col 4 = 2 → col 24 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl217 : col 4 = 0 → col 27 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl218 : col 4 = 1 → col 27 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl219 : col 4 = 2 → col 27 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl222 : col 5 = 2 → col 18 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl224 : col 5 = 1 → col 22 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl228 : col 5 = 2 → col 29 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl231 : col 5 = 2 → col 30 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl232 : col 5 = 0 → col 33 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl235 : col 6 = 0 → col 11 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl236 : col 6 = 1 → col 11 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl237 : col 6 = 2 → col 11 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl238 : col 6 = 0 → col 24 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl239 : col 6 = 1 → col 24 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl240 : col 6 = 2 → col 24 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl241 : col 7 = 0 → col 24 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl242 : col 7 = 1 → col 24 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl243 : col 7 = 2 → col 24 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl244 : col 7 = 0 → col 27 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl245 : col 7 = 1 → col 27 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl246 : col 7 = 2 → col 27 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl247 : col 7 = 0 → col 28 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl248 : col 7 = 1 → col 28 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl249 : col 7 = 2 → col 28 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl250 : col 8 = 0 → col 9 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl251 : col 8 = 1 → col 9 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl252 : col 8 = 2 → col 9 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl253 : col 8 = 0 → col 36 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl254 : col 8 = 1 → col 36 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl255 : col 8 = 2 → col 36 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl256 : col 9 = 0 → col 10 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl257 : col 9 = 1 → col 10 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl258 : col 9 = 2 → col 10 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl259 : col 9 = 0 → col 12 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl260 : col 9 = 1 → col 12 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl261 : col 9 = 2 → col 12 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl262 : col 9 = 0 → col 20 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl263 : col 9 = 1 → col 20 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl264 : col 9 = 2 → col 20 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl265 : col 10 = 0 → col 11 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl266 : col 10 = 1 → col 11 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl267 : col 10 = 2 → col 11 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl268 : col 11 = 0 → col 12 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl269 : col 11 = 1 → col 12 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl270 : col 11 = 2 → col 12 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl271 : col 11 = 0 → col 32 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl272 : col 11 = 1 → col 32 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl273 : col 11 = 2 → col 32 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl274 : col 12 = 0 → col 21 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl275 : col 12 = 1 → col 21 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl276 : col 12 = 2 → col 21 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl277 : col 12 = 0 → col 36 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl278 : col 12 = 1 → col 36 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl279 : col 12 = 2 → col 36 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl280 : col 13 = 0 → col 32 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl281 : col 13 = 1 → col 32 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl282 : col 13 = 2 → col 32 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl283 : col 13 = 0 → col 37 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl284 : col 13 = 1 → col 37 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl285 : col 13 = 2 → col 37 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl286 : col 14 = 0 → col 16 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl290 : col 14 = 1 → col 33 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl294 : col 14 = 2 → col 35 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl295 : col 15 = 0 → col 26 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl296 : col 15 = 1 → col 26 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl297 : col 15 = 2 → col 26 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl298 : col 15 = 0 → col 28 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl299 : col 15 = 1 → col 28 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl300 : col 15 = 2 → col 28 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl301 : col 15 = 0 → col 29 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl302 : col 15 = 1 → col 29 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl304 : col 16 = 0 → col 17 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl310 : col 16 = 0 → col 35 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl314 : col 17 = 1 → col 22 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl318 : col 17 = 2 → col 33 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl319 : col 18 = 0 → col 28 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl320 : col 18 = 1 → col 28 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl322 : col 18 = 0 → col 31 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl323 : col 18 = 1 → col 31 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl325 : col 19 = 0 → col 26 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl326 : col 19 = 1 → col 26 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl328 : col 19 = 0 → col 28 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl329 : col 19 = 1 → col 28 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl333 : col 19 = 2 → col 35 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl334 : col 21 = 0 → col 23 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl335 : col 21 = 1 → col 23 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl336 : col 21 = 2 → col 23 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl337 : col 21 = 0 → col 32 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl338 : col 21 = 1 → col 32 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl339 : col 21 = 2 → col 32 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl340 : col 21 = 0 → col 37 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl341 : col 21 = 1 → col 37 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl342 : col 21 = 2 → col 37 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl344 : col 22 = 1 → col 35 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl346 : col 23 = 0 → col 34 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl347 : col 23 = 1 → col 34 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl348 : col 23 = 2 → col 34 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl349 : col 23 = 0 → col 36 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl350 : col 23 = 1 → col 36 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl351 : col 23 = 2 → col 36 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl352 : col 24 = 0 → col 32 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl353 : col 24 = 1 → col 32 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl354 : col 24 = 2 → col 32 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl355 : col 25 = 0 → col 37 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl356 : col 25 = 1 → col 37 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl357 : col 25 = 2 → col 37 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl358 : col 26 = 0 → col 30 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl359 : col 26 = 1 → col 30 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl361 : col 26 = 0 → col 31 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl362 : col 26 = 1 → col 31 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl363 : col 26 = 2 → col 31 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl364 : col 27 = 0 → col 36 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl365 : col 27 = 1 → col 36 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl366 : col 27 = 2 → col 36 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl367 : col 34 = 0 → col 37 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl368 : col 34 = 1 → col 37 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl369 : col 34 = 2 → col 37 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl374 : col 5 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl224 a0 p0
  have cl375 : col 14 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl286 a0 p0
  have cl376 : col 17 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl304 p0 a0
  have cl377 : col 35 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl310 p0 a0
  have cl378 : col 17 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl314 a0 p0
  have cl379 : col 17 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl376 hu
    let p1 := fun hu => cl378 hu
    cl70 p0 p1 a0
  have cl380 : col 33 = 2 → False := fun a0 =>
    let p0 := fun hu => cl318 hu a0
    cl379 p0
  have cl381 : col 35 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl344 p0 a0
  have cl382 : col 35 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl377 hu
    let p1 := fun hu => cl381 hu
    cl142 p0 p1 a0
  have cl383 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl294 a0 hu
    cl382 p0
  have cl384 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl333 a0 hu
    cl382 p0
  have cl385 : col 14 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl375 hu
    let p1 := fun hu => cl383 hu
    cl58 p0 a0 p1
  have cl386 : col 33 = 1 → False := fun a0 =>
    let p0 := fun hu => cl290 hu a0
    cl385 p0
  have cl387 : col 33 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl386 hu
    let p1 := fun hu => cl380 hu
    cl134 a0 p0 p1
  have cl388 : col 5 = 0 → False := fun a0 =>
    let p0 := fun hu => cl232 a0 hu
    cl387 p0
  have cl389 : col 5 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl374 hu
    cl22 p0 p1 a0
  have cl390 : col 18 = 2 → False := fun a0 =>
    let p0 := fun hu => cl222 hu a0
    cl389 p0
  have cl391 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl228 hu a0
    cl389 p0
  have cl392 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl231 hu a0
    cl389 p0
  have cl393 : col 3 = 0 → col 10 ≠ 1 → col 9 ≠ 0 → col 8 ≠ 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl187 a0 hu
    let p1 := of_not_ne (fun hu => cl42 p0 a1 hu)
    let p2 := fun hu => cl258 hu p1
    let p3 := of_not_ne (fun hu => cl38 a2 hu p2)
    let p4 := fun hu => cl251 hu p3
    let p5 := of_not_ne (fun hu => cl34 hu p4 a3)
    let p6 := fun hu => cl163 hu p5
    let p7 := fun hu => cl193 a0 hu
    let p8 := of_not_ne (fun hu => cl102 p7 hu a4)
    let p9 := fun hu => cl173 hu p8
    let p10 := fun hu => cl190 a0 hu
    let p11 := fun hu => cl263 p3 hu
    let p12 := of_not_ne (fun hu => cl82 p10 p11 hu)
    let p13 := fun hu => cl171 hu p12
    cl6 p6 p9 p13
  have cl394 : col 31 = 0 → col 28 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl322 hu a0
    let p1 := fun hu => cl390 hu
    let p2 := of_not_ne (fun hu => cl74 p0 hu p1)
    let p3 := fun hu => cl155 hu p2
    let p4 := fun hu => cl361 hu a0
    let p5 := fun hu => cl320 p2 hu
    let p6 := of_not_ne (fun hu => cl114 hu p5 a1)
    let p7 := fun hu => cl328 hu p6
    let p8 := fun hu => cl384 hu
    let p9 := of_not_ne (fun hu => cl78 p7 hu p8)
    let p10 := fun hu => cl326 p9 hu
    let p11 := of_not_ne (fun hu => cl106 p4 p10 hu)
    let p12 := fun hu => cl159 hu p11
    let p13 := of_not_ne (fun hu => cl2 hu p3 p12)
    let p14 := fun hu => cl160 p13 hu
    let p15 := fun hu => cl298 hu p6
    let p16 := fun hu => cl297 hu p11
    let p17 := of_not_ne (fun hu => cl62 p15 hu p16)
    let p18 := fun hu => cl302 p17 hu
    let p19 := fun hu => cl391 hu
    cl118 p14 p18 p19
  have cl395 : col 32 = 2 → col 11 ≠ 0 → col 9 ≠ 0 → col 2 ≠ 0 → col 3 ≠ 1 → col 36 = 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl273 hu a0
    let p1 := of_not_ne (fun hu => cl46 a1 hu p0)
    let p2 := fun hu => cl266 hu p1
    let p3 := fun hu => cl255 hu a5
    let p4 := fun hu => cl393 hu p2 a2 p3 a6
    let p5 := of_not_ne (fun hu => cl14 p4 a4 hu)
    let p6 := fun hu => cl177 hu p5
    let p7 := of_not_ne (fun hu => cl10 a3 hu p6)
    let p8 := fun hu => cl182 p7 hu
    let p9 := fun hu => cl366 hu a5
    let p10 := of_not_ne (fun hu => cl110 hu p8 p9)
    let p11 := fun hu => cl244 hu p10
    let p12 := fun hu => cl236 hu p1
    let p13 := fun hu => cl186 p5 hu
    let p14 := of_not_ne (fun hu => cl26 hu p12 p13)
    let p15 := fun hu => cl238 p14 hu
    let p16 := fun hu => cl354 hu a0
    let p17 := of_not_ne (fun hu => cl98 p15 hu p16)
    let p18 := fun hu => cl242 hu p17
    let p19 := of_not_ne (fun hu => cl30 p11 p18 hu)
    let p20 := fun hu => cl249 p19 hu
    let p21 := fun hu => cl394 hu p20
    let p22 := fun hu => cl204 p5 hu
    let p23 := of_not_ne (fun hu => cl126 p21 hu p22)
    let p24 := fun hu => cl323 hu p23
    let p25 := fun hu => cl390 hu
    let p26 := of_not_ne (fun hu => cl74 hu p24 p25)
    let p27 := fun hu => cl319 p26 hu
    let p28 := of_not_ne (fun hu => cl114 p27 hu p20)
    let p29 := fun hu => cl299 hu p28
    let p30 := fun hu => cl329 hu p28
    let p31 := fun hu => cl384 hu
    let p32 := of_not_ne (fun hu => cl78 hu p30 p31)
    let p33 := fun hu => cl325 p32 hu
    let p34 := fun hu => cl362 hu p23
    let p35 := of_not_ne (fun hu => cl106 p33 p34 hu)
    let p36 := fun hu => cl297 hu p35
    let p37 := of_not_ne (fun hu => cl62 hu p29 p36)
    let p38 := fun hu => cl301 p37 hu
    let p39 := fun hu => cl154 hu p26
    let p40 := fun hu => cl159 hu p35
    let p41 := of_not_ne (fun hu => cl2 p39 hu p40)
    let p42 := fun hu => cl161 p41 hu
    let p43 := fun hu => cl391 hu
    cl118 p38 p42 p43
  have cl396 : col 29 = 0 → col 31 = 1 → col 4 ≠ 1 → col 24 ≠ 0 → col 2 ≠ 0 → col 3 ≠ 1 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl323 hu a1
    let p1 := fun hu => cl390 hu
    let p2 := of_not_ne (fun hu => cl74 hu p0 p1)
    let p3 := fun hu => cl319 p2 hu
    let p4 := fun hu => cl196 hu a0
    let p5 := of_not_ne (fun hu => cl14 p4 a5 hu)
    let p6 := fun hu => cl177 hu p5
    let p7 := of_not_ne (fun hu => cl10 a4 hu p6)
    let p8 := fun hu => cl182 p7 hu
    let p9 := of_not_ne (fun hu => cl110 hu p8 a6)
    let p10 := fun hu => cl244 hu p9
    let p11 := fun hu => cl217 hu p9
    let p12 := of_not_ne (fun hu => cl18 p11 a2 hu)
    let p13 := fun hu => cl216 p12 hu
    let p14 := of_not_ne (fun hu => cl98 a3 hu p13)
    let p15 := fun hu => cl242 hu p14
    let p16 := of_not_ne (fun hu => cl30 p10 p15 hu)
    let p17 := fun hu => cl249 p16 hu
    let p18 := of_not_ne (fun hu => cl114 p3 hu p17)
    let p19 := fun hu => cl329 hu p18
    let p20 := fun hu => cl384 hu
    let p21 := of_not_ne (fun hu => cl78 hu p19 p20)
    let p22 := fun hu => cl325 p21 hu
    let p23 := fun hu => cl362 hu a1
    let p24 := fun hu => cl301 hu a0
    let p25 := fun hu => cl299 hu p18
    let p26 := of_not_ne (fun hu => cl62 p24 p25 hu)
    let p27 := fun hu => cl297 p26 hu
    cl106 p22 p23 p27
  have cl397 : col 31 = 1 → col 4 ≠ 1 → col 24 ≠ 0 → col 2 ≠ 0 → col 3 ≠ 1 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := fun hu => cl390 hu
    let p2 := of_not_ne (fun hu => cl74 hu p0 p1)
    let p3 := fun hu => cl319 p2 hu
    let p4 := fun hu => cl362 hu a0
    let p5 := fun hu => cl154 hu p2
    let p6 := fun hu => cl396 hu a0 a1 a2 a3 a4 a5
    let p7 := fun hu => cl391 hu
    let p8 := of_not_ne (fun hu => cl118 p6 hu p7)
    let p9 := fun hu => cl161 hu p8
    let p10 := of_not_ne (fun hu => cl2 p5 p9 hu)
    let p11 := fun hu => cl159 p10 hu
    let p12 := of_not_ne (fun hu => cl106 hu p4 p11)
    let p13 := fun hu => cl325 hu p12
    let p14 := fun hu => cl384 hu
    let p15 := of_not_ne (fun hu => cl78 p13 hu p14)
    let p16 := fun hu => cl329 p15 hu
    let p17 := fun hu => cl295 hu p12
    let p18 := fun hu => cl302 hu p8
    let p19 := of_not_ne (fun hu => cl62 p17 p18 hu)
    let p20 := fun hu => cl300 p19 hu
    cl114 p3 p16 p20
  have cl398 : col 31 = 0 → col 4 ≠ 1 → col 24 ≠ 0 → col 2 ≠ 0 → col 3 ≠ 1 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl202 hu a0
    let p1 := of_not_ne (fun hu => cl14 p0 a4 hu)
    let p2 := fun hu => cl177 hu p1
    let p3 := of_not_ne (fun hu => cl10 a3 hu p2)
    let p4 := fun hu => cl182 p3 hu
    let p5 := of_not_ne (fun hu => cl110 hu p4 a5)
    let p6 := fun hu => cl244 hu p5
    let p7 := of_not_ne (fun hu => cl394 a0 hu)
    let p8 := fun hu => cl249 hu p7
    let p9 := of_not_ne (fun hu => cl30 p6 hu p8)
    let p10 := fun hu => cl242 p9 hu
    let p11 := fun hu => cl217 hu p5
    let p12 := of_not_ne (fun hu => cl18 p11 a1 hu)
    let p13 := fun hu => cl216 p12 hu
    cl98 a2 p10 p13
  have cl399 : col 34 = 1 → col 36 = 2 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl347 hu a0
    let p1 := fun hu => cl351 hu a1
    let p2 := of_not_ne (fun hu => cl94 hu p0 p1)
    let p3 := fun hu => cl334 hu p2
    let p4 := fun hu => cl342 hu a2
    let p5 := of_not_ne (fun hu => cl86 p3 hu p4)
    let p6 := fun hu => cl338 p5 hu
    let p7 := fun hu => cl275 hu p5
    let p8 := fun hu => cl279 hu a1
    let p9 := of_not_ne (fun hu => cl50 hu p7 p8)
    let p10 := fun hu => cl268 hu p9
    let p11 := fun hu => cl259 hu p9
    let p12 := fun hu => cl178 hu p2
    let p13 := fun hu => cl206 hu a0
    let p14 := fun hu => cl357 hu a2
    let p15 := fun hu => cl395 hu p10 p11 p12 p13 a1 p14
    let p16 := of_not_ne (fun hu => cl130 hu p6 p15)
    let p17 := fun hu => cl280 hu p16
    let p18 := fun hu => cl285 hu a2
    let p19 := of_not_ne (fun hu => cl54 p17 hu p18)
    let p20 := fun hu => cl212 hu p19
    let p21 := fun hu => cl352 hu p16
    let p22 := fun hu => cl366 hu a1
    let p23 := fun hu => cl398 hu p20 p21 p12 p13 p22
    let p24 := fun hu => cl397 hu p20 p21 p12 p13 p22
    let p25 := of_not_ne (fun hu => cl126 p23 p24 hu)
    let p26 := fun hu => cl204 hu p25
    let p27 := of_not_ne (fun hu => cl14 hu p13 p26)
    let p28 := fun hu => cl184 p27 hu
    let p29 := fun hu => cl255 hu a1
    let p30 := of_not_ne (fun hu => cl393 p27 hu p11 p29 p14)
    let p31 := fun hu => cl266 p30 hu
    let p32 := of_not_ne (fun hu => cl46 p10 p31 hu)
    let p33 := fun hu => cl237 hu p32
    let p34 := of_not_ne (fun hu => cl26 p28 hu p33)
    let p35 := fun hu => cl239 p34 hu
    let p36 := of_not_ne (fun hu => cl98 p21 p35 hu)
    let p37 := fun hu => cl216 hu p36
    let p38 := of_not_ne (fun hu => cl18 hu p20 p37)
    let p39 := fun hu => cl217 p38 hu
    let p40 := fun hu => cl199 p27 hu
    let p41 := fun hu => cl392 hu
    let p42 := of_not_ne (fun hu => cl122 p40 hu p41)
    let p43 := fun hu => cl359 hu p42
    let p44 := fun hu => cl363 hu p25
    let p45 := of_not_ne (fun hu => cl106 hu p43 p44)
    let p46 := fun hu => cl325 hu p45
    let p47 := fun hu => cl384 hu
    let p48 := of_not_ne (fun hu => cl78 p46 hu p47)
    let p49 := fun hu => cl329 p48 hu
    let p50 := fun hu => cl295 hu p45
    let p51 := fun hu => cl196 p27 hu
    let p52 := fun hu => cl391 hu
    let p53 := of_not_ne (fun hu => cl118 p51 hu p52)
    let p54 := fun hu => cl302 hu p53
    let p55 := of_not_ne (fun hu => cl62 p50 p54 hu)
    let p56 := fun hu => cl300 p55 hu
    let p57 := of_not_ne (fun hu => cl114 hu p49 p56)
    let p58 := fun hu => cl247 hu p57
    let p59 := fun hu => cl243 hu p36
    let p60 := of_not_ne (fun hu => cl30 p58 hu p59)
    let p61 := fun hu => cl245 p60 hu
    cl110 p39 p61 p22
  have cl400 : col 13 = 1 → col 1 ≠ 0 → col 20 ≠ 1 → col 10 ≠ 1 → col 11 ≠ 1 → col 9 ≠ 1 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl167 hu a0
    let p1 := of_not_ne (fun hu => cl6 a1 p0 hu)
    let p2 := fun hu => cl171 p1 hu
    let p3 := of_not_ne (fun hu => cl82 hu a2 p2)
    let p4 := fun hu => cl262 hu p3
    let p5 := of_not_ne (fun hu => cl38 p4 a5 hu)
    let p6 := fun hu => cl281 a0 hu
    let p7 := of_not_ne (fun hu => cl130 a6 p6 hu)
    let p8 := fun hu => cl273 hu p7
    let p9 := of_not_ne (fun hu => cl46 hu a4 p8)
    let p10 := fun hu => cl265 hu p9
    let p11 := of_not_ne (fun hu => cl42 p10 a3 hu)
    cl258 p5 p11
  have cl401 : col 24 = 2 → col 4 ≠ 0 → col 7 ≠ 1 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl243 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu a2 p0)
    let p2 := fun hu => cl244 p1 hu
    let p3 := fun hu => cl216 hu a0
    let p4 := of_not_ne (fun hu => cl18 a1 hu p3)
    let p5 := fun hu => cl218 p4 hu
    cl110 p2 p5 a3
  have cl402 : col 9 = 0 → col 1 ≠ 0 → col 20 ≠ 1 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl250 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 hu a3)
    let p2 := fun hu => cl164 hu p1
    let p3 := fun hu => cl262 a0 hu
    let p4 := of_not_ne (fun hu => cl82 p3 a2 hu)
    let p5 := fun hu => cl171 hu p4
    cl6 a1 p2 p5
  have cl403 : col 28 ≠ 2 → col 31 ≠ 1 → col 36 = 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl399 hu a2 a3
    let p1 := fun hu => cl369 hu a3
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl205 hu p2
    let p4 := fun hu => cl394 hu a0
    let p5 := of_not_ne (fun hu => cl126 p4 a1 hu)
    let p6 := fun hu => cl204 hu p5
    let p7 := of_not_ne (fun hu => cl14 p3 hu p6)
    let p8 := fun hu => cl185 p7 hu
    let p9 := fun hu => cl188 p7 hu
    let p10 := fun hu => cl194 p7 hu
    let p11 := fun hu => cl357 hu a3
    let p12 := of_not_ne (fun hu => cl102 hu p10 p11)
    let p13 := fun hu => cl172 hu p12
    let p14 := fun hu => cl191 p7 hu
    let p15 := fun hu => cl255 hu a2
    let p16 := fun hu => cl402 hu p13 p14 p15
    let p17 := fun hu => cl346 hu p2
    let p18 := fun hu => cl351 hu a2
    let p19 := of_not_ne (fun hu => cl94 p17 hu p18)
    let p20 := fun hu => cl335 hu p19
    let p21 := fun hu => cl342 hu a3
    let p22 := of_not_ne (fun hu => cl86 hu p20 p21)
    let p23 := fun hu => cl274 hu p22
    let p24 := fun hu => cl279 hu a2
    let p25 := of_not_ne (fun hu => cl50 p23 hu p24)
    let p26 := fun hu => cl260 hu p25
    let p27 := of_not_ne (fun hu => cl38 p16 p26 hu)
    let p28 := fun hu => cl258 p27 hu
    let p29 := of_not_ne (fun hu => cl42 hu p9 p28)
    let p30 := fun hu => cl265 p29 hu
    let p31 := fun hu => cl269 hu p25
    let p32 := of_not_ne (fun hu => cl46 p30 p31 hu)
    let p33 := fun hu => cl237 hu p32
    let p34 := of_not_ne (fun hu => cl26 hu p8 p33)
    let p35 := fun hu => cl238 p34 hu
    let p36 := fun hu => cl337 p22 hu
    let p37 := fun hu => cl273 p32 hu
    let p38 := of_not_ne (fun hu => cl130 p36 hu p37)
    let p39 := fun hu => cl353 hu p38
    let p40 := fun hu => cl400 hu p13 p14 p9 p31 p26 p36
    let p41 := fun hu => cl285 hu a3
    let p42 := of_not_ne (fun hu => cl54 hu p40 p41)
    let p43 := fun hu => cl211 hu p42
    let p44 := fun hu => cl200 p7 hu
    let p45 := fun hu => cl392 hu
    let p46 := of_not_ne (fun hu => cl122 hu p44 p45)
    let p47 := fun hu => cl358 hu p46
    let p48 := fun hu => cl363 hu p5
    let p49 := of_not_ne (fun hu => cl106 p47 hu p48)
    let p50 := fun hu => cl326 hu p49
    let p51 := fun hu => cl384 hu
    let p52 := of_not_ne (fun hu => cl78 hu p50 p51)
    let p53 := fun hu => cl328 p52 hu
    let p54 := of_not_ne (fun hu => cl114 p53 hu a0)
    let p55 := fun hu => cl248 hu p54
    let p56 := fun hu => cl366 hu a2
    let p57 := fun hu => cl401 hu p43 p55 p56
    cl98 p35 p39 p57
  have cl404 : col 3 = 1 → col 15 ≠ 2 → col 31 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl200 a0 hu
    let p1 := fun hu => cl392 hu
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl358 hu p2
    let p4 := fun hu => cl197 a0 hu
    let p5 := fun hu => cl391 hu
    let p6 := of_not_ne (fun hu => cl118 hu p4 p5)
    let p7 := fun hu => cl301 hu p6
    let p8 := of_not_ne (fun hu => cl62 p7 hu a1)
    let p9 := fun hu => cl296 p8 hu
    let p10 := of_not_ne (fun hu => cl106 p3 p9 hu)
    let p11 := fun hu => cl363 p10 hu
    let p12 := of_not_ne (fun hu => cl126 hu a2 p11)
    let p13 := fun hu => cl322 hu p12
    let p14 := fun hu => cl160 hu p6
    let p15 := fun hu => cl159 hu p10
    let p16 := of_not_ne (fun hu => cl2 p14 hu p15)
    let p17 := fun hu => cl155 p16 hu
    let p18 := fun hu => cl390 hu
    cl74 p13 p17 p18
  have cl405 : col 24 = 1 → col 6 ≠ 2 → col 11 ≠ 1 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl239 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu p0 a1)
    let p2 := fun hu => cl235 p1 hu
    let p3 := fun hu => cl353 a0 hu
    let p4 := of_not_ne (fun hu => cl130 a3 p3 hu)
    let p5 := fun hu => cl273 hu p4
    cl46 p2 a2 p5
  have cl406 : col 31 ≠ 1 → col 36 = 2 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl399 hu a1 a2
    let p1 := fun hu => cl369 hu a2
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl346 hu p2
    let p4 := fun hu => cl351 hu a1
    let p5 := of_not_ne (fun hu => cl94 p3 hu p4)
    let p6 := fun hu => cl179 hu p5
    let p7 := fun hu => cl205 hu p2
    let p8 := of_not_ne (fun hu => cl403 hu a0 a1 a2)
    let p9 := fun hu => cl300 hu p8
    let p10 := fun hu => cl404 hu p9 a0
    let p11 := of_not_ne (fun hu => cl14 p7 p10 hu)
    let p12 := fun hu => cl177 hu p11
    let p13 := of_not_ne (fun hu => cl10 hu p6 p12)
    let p14 := fun hu => cl181 p13 hu
    let p15 := fun hu => cl366 hu a1
    let p16 := of_not_ne (fun hu => cl110 p14 hu p15)
    let p17 := fun hu => cl245 hu p16
    let p18 := fun hu => cl249 hu p8
    let p19 := of_not_ne (fun hu => cl30 hu p17 p18)
    let p20 := fun hu => cl241 p19 hu
    let p21 := fun hu => cl186 p11 hu
    let p22 := fun hu => cl335 hu p5
    let p23 := fun hu => cl342 hu a2
    let p24 := of_not_ne (fun hu => cl86 hu p22 p23)
    let p25 := fun hu => cl274 hu p24
    let p26 := fun hu => cl279 hu a1
    let p27 := of_not_ne (fun hu => cl50 p25 hu p26)
    let p28 := fun hu => cl269 hu p27
    let p29 := fun hu => cl337 p24 hu
    let p30 := fun hu => cl405 hu p21 p28 p29
    let p31 := of_not_ne (fun hu => cl98 p20 p30 hu)
    let p32 := of_not_ne (fun hu => cl401 p31 hu p17 p15)
    let p33 := fun hu => cl211 p32 hu
    let p34 := fun hu => cl354 p31 hu
    let p35 := of_not_ne (fun hu => cl130 p29 hu p34)
    let p36 := fun hu => cl281 hu p35
    let p37 := fun hu => cl285 hu a2
    cl54 p33 p36 p37
  have cl407 : col 24 = 2 → col 7 ≠ 1 → col 32 ≠ 0 → col 27 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl401 a0 hu a1 a3)
    let p1 := fun hu => cl211 p0 hu
    let p2 := fun hu => cl354 a0 hu
    let p3 := of_not_ne (fun hu => cl130 a2 hu p2)
    let p4 := fun hu => cl281 hu p3
    cl54 p1 p4 a4
  have cl408 : col 36 = 2 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl406 hu a0 a1)
    let p1 := fun hu => cl323 hu p0
    let p2 := fun hu => cl390 hu
    let p3 := of_not_ne (fun hu => cl74 hu p1 p2)
    let p4 := fun hu => cl319 p3 hu
    let p5 := fun hu => cl399 hu a0 a1
    let p6 := fun hu => cl369 hu a1
    let p7 := of_not_ne (fun hu => cl138 hu p5 p6)
    let p8 := fun hu => cl205 hu p7
    let p9 := fun hu => cl203 hu p0
    let p10 := of_not_ne (fun hu => cl14 p8 p9 hu)
    let p11 := fun hu => cl186 p10 hu
    let p12 := fun hu => cl346 hu p7
    let p13 := fun hu => cl351 hu a0
    let p14 := of_not_ne (fun hu => cl94 p12 hu p13)
    let p15 := fun hu => cl335 hu p14
    let p16 := fun hu => cl342 hu a1
    let p17 := of_not_ne (fun hu => cl86 hu p15 p16)
    let p18 := fun hu => cl274 hu p17
    let p19 := fun hu => cl279 hu a0
    let p20 := of_not_ne (fun hu => cl50 p18 hu p19)
    let p21 := fun hu => cl269 hu p20
    let p22 := fun hu => cl337 p17 hu
    let p23 := fun hu => cl405 hu p11 p21 p22
    let p24 := fun hu => cl179 hu p14
    let p25 := fun hu => cl177 hu p10
    let p26 := of_not_ne (fun hu => cl10 hu p24 p25)
    let p27 := fun hu => cl181 p26 hu
    let p28 := fun hu => cl366 hu a0
    let p29 := of_not_ne (fun hu => cl110 p27 hu p28)
    let p30 := fun hu => cl245 hu p29
    let p31 := fun hu => cl285 hu a1
    let p32 := fun hu => cl407 hu p30 p22 p28 p31
    let p33 := of_not_ne (fun hu => cl98 hu p23 p32)
    let p34 := fun hu => cl241 hu p33
    let p35 := of_not_ne (fun hu => cl30 p34 p30 hu)
    let p36 := fun hu => cl249 p35 hu
    let p37 := of_not_ne (fun hu => cl114 p4 hu p36)
    let p38 := fun hu => cl299 hu p37
    let p39 := fun hu => cl329 hu p37
    let p40 := fun hu => cl384 hu
    let p41 := of_not_ne (fun hu => cl78 hu p39 p40)
    let p42 := fun hu => cl325 p41 hu
    let p43 := fun hu => cl362 hu p0
    let p44 := of_not_ne (fun hu => cl106 p42 p43 hu)
    let p45 := fun hu => cl297 hu p44
    let p46 := of_not_ne (fun hu => cl62 hu p38 p45)
    let p47 := fun hu => cl301 p46 hu
    let p48 := fun hu => cl154 hu p3
    let p49 := fun hu => cl159 hu p44
    let p50 := of_not_ne (fun hu => cl2 p48 hu p49)
    let p51 := fun hu => cl161 p50 hu
    let p52 := fun hu => cl391 hu
    cl118 p47 p51 p52
  have cl409 : col 31 = 1 → col 28 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := fun hu => cl390 hu
    let p2 := of_not_ne (fun hu => cl74 hu p0 p1)
    let p3 := fun hu => cl319 p2 hu
    let p4 := of_not_ne (fun hu => cl114 p3 hu a1)
    let p5 := fun hu => cl299 hu p4
    let p6 := fun hu => cl329 hu p4
    let p7 := fun hu => cl384 hu
    let p8 := of_not_ne (fun hu => cl78 hu p6 p7)
    let p9 := fun hu => cl325 p8 hu
    let p10 := fun hu => cl362 hu a0
    let p11 := of_not_ne (fun hu => cl106 p9 p10 hu)
    let p12 := fun hu => cl297 hu p11
    let p13 := of_not_ne (fun hu => cl62 hu p5 p12)
    let p14 := fun hu => cl301 p13 hu
    let p15 := fun hu => cl154 hu p2
    let p16 := fun hu => cl159 hu p11
    let p17 := of_not_ne (fun hu => cl2 p15 hu p16)
    let p18 := fun hu => cl161 p17 hu
    let p19 := fun hu => cl391 hu
    cl118 p14 p18 p19
  have cl410 : col 3 = 0 → col 23 ≠ 0 → col 2 ≠ 1 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl205 a0 hu
    let p1 := of_not_ne (fun hu => cl138 p0 hu a3)
    let p2 := fun hu => cl347 hu p1
    let p3 := fun hu => cl175 hu a0
    let p4 := of_not_ne (fun hu => cl10 p3 a2 hu)
    let p5 := fun hu => cl180 p4 hu
    cl94 a1 p2 p5
  have cl411 : col 27 = 1 → col 3 ≠ 2 → col 24 = 0 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl365 a0 hu
    let p1 := fun hu => cl408 hu a3
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl349 hu p2
    let p4 := fun hu => cl182 hu a0
    let p5 := fun hu => cl369 hu a3
    let p6 := fun hu => cl410 hu p3 p4 p5
    let p7 := of_not_ne (fun hu => cl14 p6 hu a1)
    let p8 := fun hu => cl188 p7 hu
    let p9 := fun hu => cl194 p7 hu
    let p10 := fun hu => cl357 hu a3
    let p11 := of_not_ne (fun hu => cl102 hu p9 p10)
    let p12 := fun hu => cl172 hu p11
    let p13 := fun hu => cl191 p7 hu
    let p14 := fun hu => cl214 hu a2
    let p15 := fun hu => cl218 hu a0
    let p16 := of_not_ne (fun hu => cl18 p14 p15 hu)
    let p17 := fun hu => cl210 p16 hu
    let p18 := fun hu => cl402 hu p12 p13 p17
    let p19 := fun hu => cl253 hu p2
    let p20 := of_not_ne (fun hu => cl34 p19 hu p17)
    let p21 := fun hu => cl251 p20 hu
    let p22 := of_not_ne (fun hu => cl38 p18 p21 hu)
    let p23 := fun hu => cl258 p22 hu
    let p24 := of_not_ne (fun hu => cl42 hu p8 p23)
    let p25 := fun hu => cl265 p24 hu
    let p26 := fun hu => cl277 hu p2
    let p27 := fun hu => cl261 p22 hu
    let p28 := of_not_ne (fun hu => cl50 p26 hu p27)
    let p29 := fun hu => cl269 hu p28
    let p30 := fun hu => cl238 hu a2
    let p31 := fun hu => cl185 p7 hu
    let p32 := of_not_ne (fun hu => cl26 p30 p31 hu)
    let p33 := fun hu => cl237 p32 hu
    cl46 p25 p29 p33
  have cl412 : col 3 = 1 → col 23 ≠ 1 → col 2 ≠ 0 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl206 a0 hu
    let p1 := of_not_ne (fun hu => cl138 hu p0 a3)
    let p2 := fun hu => cl346 hu p1
    let p3 := fun hu => cl176 hu a0
    let p4 := of_not_ne (fun hu => cl10 a2 p3 hu)
    let p5 := fun hu => cl180 p4 hu
    cl94 p2 a1 p5
  have cl413 : col 8 = 2 → col 1 ≠ 1 → col 4 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl165 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu a1 p0)
    let p2 := fun hu => cl166 p1 hu
    let p3 := fun hu => cl210 hu a0
    let p4 := of_not_ne (fun hu => cl18 a2 hu p3)
    let p5 := fun hu => cl212 p4 hu
    cl54 p2 p5 a3
  have cl414 : col 3 ≠ 2 → col 27 ≠ 2 → col 24 = 0 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl352 a2 hu
    let p1 := fun hu => cl411 hu a0 a2 a3
    let p2 := of_not_ne (fun hu => cl110 hu p1 a1)
    let p3 := fun hu => cl364 p2 hu
    let p4 := fun hu => cl408 hu a3
    let p5 := of_not_ne (fun hu => cl146 p3 hu p4)
    let p6 := fun hu => cl278 hu p5
    let p7 := fun hu => cl254 hu p5
    let p8 := fun hu => cl350 hu p5
    let p9 := fun hu => cl181 hu p2
    let p10 := fun hu => cl369 hu a3
    let p11 := fun hu => cl412 hu p8 p9 p10
    let p12 := of_not_ne (fun hu => cl14 hu p11 a0)
    let p13 := fun hu => cl193 p12 hu
    let p14 := fun hu => cl357 hu a3
    let p15 := of_not_ne (fun hu => cl102 p13 hu p14)
    let p16 := fun hu => cl173 hu p15
    let p17 := fun hu => cl214 hu a2
    let p18 := fun hu => cl285 hu a3
    let p19 := fun hu => cl413 hu p16 p17 p18
    let p20 := of_not_ne (fun hu => cl34 hu p7 p19)
    let p21 := fun hu => cl250 p20 hu
    let p22 := of_not_ne (fun hu => cl393 p12 hu p21 p19 p14)
    let p23 := fun hu => cl257 hu p22
    let p24 := of_not_ne (fun hu => cl38 p21 p23 hu)
    let p25 := fun hu => cl261 p24 hu
    let p26 := of_not_ne (fun hu => cl50 hu p6 p25)
    let p27 := fun hu => cl274 p26 hu
    let p28 := fun hu => cl342 hu a3
    let p29 := of_not_ne (fun hu => cl86 p27 hu p28)
    let p30 := fun hu => cl338 p29 hu
    let p31 := fun hu => cl268 hu p26
    let p32 := fun hu => cl266 p22 hu
    let p33 := of_not_ne (fun hu => cl46 p31 p32 hu)
    let p34 := fun hu => cl273 p33 hu
    cl130 p0 p30 p34
  have cl415 : col 12 = 0 → col 11 ≠ 1 → col 32 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl274 a0 hu
    let p1 := of_not_ne (fun hu => cl86 p0 hu a3)
    let p2 := fun hu => cl338 p1 hu
    let p3 := fun hu => cl268 hu a0
    let p4 := of_not_ne (fun hu => cl46 p3 a1 hu)
    let p5 := fun hu => cl273 p4 hu
    cl130 a2 p2 p5
  have cl416 : col 28 ≠ 2 → col 31 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl394 hu a0
    let p1 := fun hu => cl409 hu a0
    cl126 p0 p1 a1
  have cl417 : col 27 ≠ 2 → col 24 = 0 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl238 hu a1
    let p1 := of_not_ne (fun hu => cl414 hu a0 a1 a2)
    let p2 := fun hu => cl186 p1 hu
    let p3 := of_not_ne (fun hu => cl26 p0 hu p2)
    let p4 := fun hu => cl236 p3 hu
    let p5 := fun hu => cl352 a1 hu
    let p6 := fun hu => cl342 hu a2
    let p7 := fun hu => cl415 hu p4 p5 p6
    let p8 := fun hu => cl241 hu a1
    let p9 := fun hu => cl204 p1 hu
    let p10 := of_not_ne (fun hu => cl416 hu p9)
    let p11 := fun hu => cl249 hu p10
    let p12 := of_not_ne (fun hu => cl30 p8 hu p11)
    let p13 := fun hu => cl245 p12 hu
    let p14 := of_not_ne (fun hu => cl110 hu p13 a0)
    let p15 := fun hu => cl364 p14 hu
    let p16 := fun hu => cl408 hu a2
    let p17 := of_not_ne (fun hu => cl146 p15 hu p16)
    let p18 := fun hu => cl278 hu p17
    let p19 := of_not_ne (fun hu => cl50 p7 p18 hu)
    let p20 := fun hu => cl270 hu p19
    let p21 := of_not_ne (fun hu => cl46 hu p4 p20)
    let p22 := fun hu => cl265 hu p21
    let p23 := fun hu => cl189 p1 hu
    let p24 := of_not_ne (fun hu => cl42 p22 hu p23)
    let p25 := fun hu => cl257 hu p24
    let p26 := fun hu => cl261 hu p19
    let p27 := of_not_ne (fun hu => cl38 hu p25 p26)
    let p28 := fun hu => cl250 hu p27
    let p29 := fun hu => cl254 hu p17
    let p30 := of_not_ne (fun hu => cl34 p28 p29 hu)
    let p31 := fun hu => cl262 p27 hu
    let p32 := fun hu => cl192 p1 hu
    let p33 := of_not_ne (fun hu => cl82 p31 hu p32)
    let p34 := fun hu => cl170 hu p33
    let p35 := fun hu => cl214 hu a1
    let p36 := fun hu => cl285 hu a2
    cl413 p30 p34 p35 p36
  have cl418 : col 9 = 0 → col 20 ≠ 2 → col 8 ≠ 1 → col 4 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl250 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 a2 hu)
    let p2 := fun hu => cl262 a0 hu
    let p3 := of_not_ne (fun hu => cl82 p2 hu a1)
    let p4 := fun hu => cl170 hu p3
    cl413 p1 p4 a3 a4
  have cl419 : col 9 = 1 → col 12 ≠ 0 → col 11 ≠ 1 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl257 a0 hu
    let p1 := of_not_ne (fun hu => cl42 hu p0 a3)
    let p2 := fun hu => cl265 p1 hu
    let p3 := fun hu => cl260 a0 hu
    let p4 := of_not_ne (fun hu => cl50 a1 p3 hu)
    let p5 := fun hu => cl270 hu p4
    cl46 p2 a2 p5
  have cl420 : col 3 = 2 → col 24 = 0 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl214 hu a1
    let p1 := of_not_ne (fun hu => cl417 hu a1 a2)
    let p2 := fun hu => cl219 hu p1
    let p3 := of_not_ne (fun hu => cl18 p0 hu p2)
    let p4 := fun hu => cl209 p3 hu
    let p5 := fun hu => cl192 a0 hu
    let p6 := fun hu => cl285 hu a2
    let p7 := fun hu => cl418 hu p5 p4 p0 p6
    let p8 := fun hu => cl238 hu a1
    let p9 := fun hu => cl186 a0 hu
    let p10 := of_not_ne (fun hu => cl26 p8 hu p9)
    let p11 := fun hu => cl236 p10 hu
    let p12 := fun hu => cl352 a1 hu
    let p13 := fun hu => cl342 hu a2
    let p14 := fun hu => cl415 hu p11 p12 p13
    let p15 := fun hu => cl189 a0 hu
    let p16 := fun hu => cl419 hu p14 p11 p15
    let p17 := of_not_ne (fun hu => cl38 p7 p16 hu)
    let p18 := fun hu => cl252 hu p17
    let p19 := of_not_ne (fun hu => cl34 hu p4 p18)
    let p20 := fun hu => cl253 p19 hu
    let p21 := fun hu => cl261 p17 hu
    let p22 := of_not_ne (fun hu => cl50 p14 hu p21)
    let p23 := fun hu => cl278 p22 hu
    let p24 := fun hu => cl408 hu a2
    cl146 p20 p23 p24
  have cl421 : col 3 = 1 → col 28 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl203 a0 hu
    let p1 := of_not_ne (fun hu => cl404 a0 hu p0)
    let p2 := fun hu => cl300 p1 hu
    let p3 := of_not_ne (fun hu => cl114 hu a1 p2)
    let p4 := fun hu => cl328 hu p3
    let p5 := fun hu => cl200 a0 hu
    let p6 := fun hu => cl392 hu
    let p7 := of_not_ne (fun hu => cl122 hu p5 p6)
    let p8 := fun hu => cl358 hu p7
    let p9 := fun hu => cl297 p1 hu
    let p10 := of_not_ne (fun hu => cl106 p8 hu p9)
    let p11 := fun hu => cl326 hu p10
    let p12 := fun hu => cl384 hu
    cl78 p4 p11 p12
  have cl422 : col 9 ≠ 0 → col 24 = 0 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl241 hu a1
    let p1 := of_not_ne (fun hu => cl417 hu a1 a2)
    let p2 := fun hu => cl246 hu p1
    let p3 := of_not_ne (fun hu => cl30 p0 hu p2)
    let p4 := fun hu => cl248 p3 hu
    let p5 := fun hu => cl421 hu p4
    let p6 := fun hu => cl420 hu a1 a2
    let p7 := of_not_ne (fun hu => cl14 hu p5 p6)
    let p8 := fun hu => cl193 p7 hu
    let p9 := fun hu => cl357 hu a2
    let p10 := of_not_ne (fun hu => cl102 p8 hu p9)
    let p11 := fun hu => cl173 hu p10
    let p12 := fun hu => cl214 hu a1
    let p13 := fun hu => cl285 hu a2
    let p14 := fun hu => cl413 hu p11 p12 p13
    let p15 := of_not_ne (fun hu => cl393 p7 hu a0 p14 p9)
    let p16 := fun hu => cl257 hu p15
    let p17 := of_not_ne (fun hu => cl38 a0 p16 hu)
    let p18 := fun hu => cl266 p15 hu
    let p19 := fun hu => cl352 a1 hu
    let p20 := fun hu => cl342 hu a2
    let p21 := fun hu => cl415 hu p18 p19 p20
    let p22 := fun hu => cl219 hu p1
    let p23 := of_not_ne (fun hu => cl18 p12 hu p22)
    let p24 := fun hu => cl209 p23 hu
    let p25 := of_not_ne (fun hu => cl34 hu p24 p14)
    let p26 := fun hu => cl253 p25 hu
    let p27 := fun hu => cl408 hu a2
    let p28 := of_not_ne (fun hu => cl146 p26 hu p27)
    let p29 := fun hu => cl278 hu p28
    let p30 := of_not_ne (fun hu => cl50 p21 p29 hu)
    cl261 p17 p30
  have cl423 : col 24 = 0 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl422 hu a0 a1)
    let p1 := fun hu => cl250 hu p0
    let p2 := fun hu => cl214 hu a0
    let p3 := of_not_ne (fun hu => cl417 hu a0 a1)
    let p4 := fun hu => cl219 hu p3
    let p5 := of_not_ne (fun hu => cl18 p2 hu p4)
    let p6 := fun hu => cl209 p5 hu
    let p7 := of_not_ne (fun hu => cl34 p1 p6 hu)
    let p8 := fun hu => cl285 hu a1
    let p9 := of_not_ne (fun hu => cl413 p7 hu p2 p8)
    let p10 := fun hu => cl241 hu a0
    let p11 := fun hu => cl246 hu p3
    let p12 := of_not_ne (fun hu => cl30 p10 hu p11)
    let p13 := fun hu => cl248 p12 hu
    let p14 := fun hu => cl421 hu p13
    let p15 := fun hu => cl420 hu a0 a1
    let p16 := of_not_ne (fun hu => cl14 hu p14 p15)
    let p17 := fun hu => cl193 p16 hu
    let p18 := fun hu => cl357 hu a1
    let p19 := of_not_ne (fun hu => cl102 p17 hu p18)
    cl173 p9 p19
  have cl424 : col 24 = 2 → col 32 ≠ 1 → col 12 ≠ 0 → col 6 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl354 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu a1 p0)
    let p2 := fun hu => cl337 hu p1
    let p3 := of_not_ne (fun hu => cl86 p2 hu a4)
    let p4 := fun hu => cl275 hu p3
    let p5 := fun hu => cl271 hu p1
    let p6 := fun hu => cl240 hu a0
    let p7 := of_not_ne (fun hu => cl26 a3 hu p6)
    let p8 := fun hu => cl236 p7 hu
    let p9 := of_not_ne (fun hu => cl46 p5 p8 hu)
    let p10 := fun hu => cl270 p9 hu
    cl50 a2 p4 p10
  have cl425 : col 26 = 2 → col 3 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl196 a1 hu
    let p1 := fun hu => cl391 hu
    let p2 := of_not_ne (fun hu => cl118 p0 hu p1)
    let p3 := fun hu => cl161 hu p2
    let p4 := fun hu => cl159 hu a0
    let p5 := of_not_ne (fun hu => cl2 hu p3 p4)
    let p6 := fun hu => cl202 a1 hu
    let p7 := fun hu => cl363 a0 hu
    let p8 := of_not_ne (fun hu => cl126 p6 hu p7)
    let p9 := fun hu => cl323 hu p8
    let p10 := fun hu => cl390 hu
    let p11 := of_not_ne (fun hu => cl74 hu p9 p10)
    cl154 p5 p11
  have cl426 : col 36 = 0 → col 27 ≠ 2 → col 3 = 0 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl349 hu a0
    let p1 := of_not_ne (fun hu => cl410 a2 p0 hu a3)
    let p2 := fun hu => cl364 hu a0
    let p3 := of_not_ne (fun hu => cl110 p2 hu a1)
    cl182 p1 p3
  have cl427 : col 27 ≠ 2 → col 8 ≠ 0 → col 3 = 0 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl369 hu a3
    let p1 := fun hu => cl426 hu a0 a2 p0
    let p2 := fun hu => cl408 hu a3
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl254 hu p3
    let p5 := of_not_ne (fun hu => cl34 a1 p4 hu)
    let p6 := fun hu => cl193 a2 hu
    let p7 := fun hu => cl357 hu a3
    let p8 := of_not_ne (fun hu => cl102 p6 hu p7)
    let p9 := fun hu => cl173 hu p8
    let p10 := fun hu => cl365 hu p3
    let p11 := of_not_ne (fun hu => cl110 hu p10 a0)
    let p12 := fun hu => cl217 hu p11
    let p13 := fun hu => cl285 hu a3
    cl413 p5 p9 p12 p13
  have cl428 : col 9 = 0 → col 3 = 0 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl423 hu a2
    let p1 := fun hu => cl199 a1 hu
    let p2 := fun hu => cl392 hu
    let p3 := of_not_ne (fun hu => cl122 p1 hu p2)
    let p4 := fun hu => cl359 hu p3
    let p5 := fun hu => cl425 hu a1
    let p6 := of_not_ne (fun hu => cl106 hu p4 p5)
    let p7 := fun hu => cl325 hu p6
    let p8 := fun hu => cl384 hu
    let p9 := of_not_ne (fun hu => cl78 p7 hu p8)
    let p10 := fun hu => cl329 p9 hu
    let p11 := fun hu => cl295 hu p6
    let p12 := fun hu => cl196 a1 hu
    let p13 := fun hu => cl391 hu
    let p14 := of_not_ne (fun hu => cl118 p12 hu p13)
    let p15 := fun hu => cl302 hu p14
    let p16 := of_not_ne (fun hu => cl62 p11 p15 hu)
    let p17 := fun hu => cl300 p16 hu
    let p18 := of_not_ne (fun hu => cl114 hu p10 p17)
    let p19 := fun hu => cl247 hu p18
    let p20 := fun hu => cl250 hu a0
    let p21 := of_not_ne (fun hu => cl427 hu p20 a1 a2)
    let p22 := fun hu => cl246 hu p21
    let p23 := of_not_ne (fun hu => cl30 p19 hu p22)
    let p24 := fun hu => cl242 p23 hu
    let p25 := of_not_ne (fun hu => cl98 p0 p24 hu)
    let p26 := fun hu => cl259 a0 hu
    let p27 := fun hu => cl184 a1 hu
    let p28 := fun hu => cl342 hu a2
    let p29 := of_not_ne (fun hu => cl424 p25 hu p26 p27 p28)
    let p30 := fun hu => cl281 hu p29
    let p31 := fun hu => cl285 hu a2
    let p32 := of_not_ne (fun hu => cl54 hu p30 p31)
    let p33 := fun hu => cl211 hu p32
    let p34 := fun hu => cl219 hu p21
    let p35 := of_not_ne (fun hu => cl18 p33 hu p34)
    let p36 := fun hu => cl193 a1 hu
    let p37 := fun hu => cl357 hu a2
    let p38 := of_not_ne (fun hu => cl102 p36 hu p37)
    let p39 := fun hu => cl173 hu p38
    let p40 := fun hu => cl413 hu p39 p33 p31
    let p41 := of_not_ne (fun hu => cl34 p20 hu p40)
    cl209 p35 p41
  have cl429 : col 4 = 1 → col 12 ≠ 2 → col 8 ≠ 2 → col 11 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl212 a0 hu
    let p1 := fun hu => cl285 hu a4
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl280 p2 hu
    let p4 := fun hu => cl342 hu a4
    let p5 := fun hu => cl415 hu a3 p3 p4
    let p6 := of_not_ne (fun hu => cl50 p5 hu a1)
    let p7 := fun hu => cl209 a0 hu
    let p8 := of_not_ne (fun hu => cl34 hu p7 a2)
    let p9 := fun hu => cl253 p8 hu
    let p10 := fun hu => cl408 hu a4
    let p11 := of_not_ne (fun hu => cl146 p9 hu p10)
    cl278 p6 p11
  have cl430 : col 8 ≠ 2 → col 24 = 2 → col 3 = 0 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl428 hu a2 a3
    let p1 := fun hu => cl357 hu a3
    let p2 := of_not_ne (fun hu => cl393 a2 hu p0 a0 p1)
    let p3 := fun hu => cl257 hu p2
    let p4 := of_not_ne (fun hu => cl38 p0 p3 hu)
    let p5 := fun hu => cl261 p4 hu
    let p6 := fun hu => cl184 a2 hu
    let p7 := fun hu => cl240 hu a1
    let p8 := of_not_ne (fun hu => cl26 p6 hu p7)
    let p9 := fun hu => cl236 p8 hu
    let p10 := fun hu => cl429 hu p5 a0 p9 a3
    let p11 := fun hu => cl216 hu a1
    let p12 := of_not_ne (fun hu => cl18 hu p10 p11)
    let p13 := fun hu => cl211 p12 hu
    let p14 := fun hu => cl285 hu a3
    let p15 := of_not_ne (fun hu => cl54 p13 hu p14)
    let p16 := fun hu => cl281 p15 hu
    let p17 := fun hu => cl342 hu a3
    let p18 := of_not_ne (fun hu => cl424 a1 p16 hu p6 p17)
    let p19 := fun hu => cl208 p12 hu
    let p20 := of_not_ne (fun hu => cl34 p19 hu a0)
    let p21 := fun hu => cl254 p20 hu
    let p22 := fun hu => cl408 hu a3
    let p23 := of_not_ne (fun hu => cl146 hu p21 p22)
    cl277 p18 p23
  have cl431 : col 24 = 2 → col 3 = 0 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl184 a1 hu
    let p1 := fun hu => cl240 hu a0
    let p2 := of_not_ne (fun hu => cl26 p0 hu p1)
    let p3 := fun hu => cl236 p2 hu
    let p4 := fun hu => cl187 a1 hu
    let p5 := fun hu => cl428 hu a1 a2
    let p6 := of_not_ne (fun hu => cl430 hu a0 a1 a2)
    let p7 := fun hu => cl252 p6 hu
    let p8 := of_not_ne (fun hu => cl38 p5 hu p7)
    let p9 := fun hu => cl257 p8 hu
    let p10 := of_not_ne (fun hu => cl42 p4 p9 hu)
    let p11 := fun hu => cl267 p10 hu
    let p12 := of_not_ne (fun hu => cl46 hu p3 p11)
    let p13 := fun hu => cl193 a1 hu
    let p14 := fun hu => cl357 hu a2
    let p15 := of_not_ne (fun hu => cl102 p13 hu p14)
    let p16 := fun hu => cl173 hu p15
    let p17 := fun hu => cl165 hu p6
    let p18 := of_not_ne (fun hu => cl6 hu p16 p17)
    let p19 := fun hu => cl166 p18 hu
    let p20 := fun hu => cl285 hu a2
    let p21 := of_not_ne (fun hu => cl54 p19 hu p20)
    let p22 := fun hu => cl281 p21 hu
    let p23 := fun hu => cl342 hu a2
    let p24 := of_not_ne (fun hu => cl424 a0 p22 hu p0 p23)
    cl268 p12 p24
  have cl432 : col 3 = 0 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl428 hu a0 a1
    let p1 := fun hu => cl199 a0 hu
    let p2 := fun hu => cl392 hu
    let p3 := of_not_ne (fun hu => cl122 p1 hu p2)
    let p4 := fun hu => cl359 hu p3
    let p5 := fun hu => cl425 hu a0
    let p6 := of_not_ne (fun hu => cl106 hu p4 p5)
    let p7 := fun hu => cl325 hu p6
    let p8 := fun hu => cl384 hu
    let p9 := of_not_ne (fun hu => cl78 p7 hu p8)
    let p10 := fun hu => cl329 p9 hu
    let p11 := fun hu => cl295 hu p6
    let p12 := fun hu => cl196 a0 hu
    let p13 := fun hu => cl391 hu
    let p14 := of_not_ne (fun hu => cl118 p12 hu p13)
    let p15 := fun hu => cl302 hu p14
    let p16 := of_not_ne (fun hu => cl62 p11 p15 hu)
    let p17 := fun hu => cl300 p16 hu
    let p18 := of_not_ne (fun hu => cl114 hu p10 p17)
    let p19 := fun hu => cl247 hu p18
    let p20 := fun hu => cl423 hu a1
    let p21 := fun hu => cl431 hu a0 a1
    let p22 := of_not_ne (fun hu => cl98 p20 hu p21)
    let p23 := fun hu => cl242 hu p22
    let p24 := of_not_ne (fun hu => cl30 p19 p23 hu)
    let p25 := fun hu => cl246 p24 hu
    let p26 := of_not_ne (fun hu => cl427 p25 hu a0 a1)
    let p27 := fun hu => cl36 p26 hu
    let p28 := fun hu => cl357 hu a1
    let p29 := of_not_ne (fun hu => cl393 a0 hu p0 p27 p28)
    let p30 := fun hu => cl266 p29 hu
    let p31 := fun hu => cl184 a0 hu
    let p32 := fun hu => cl239 hu p22
    let p33 := of_not_ne (fun hu => cl26 p31 p32 hu)
    let p34 := fun hu => cl237 p33 hu
    let p35 := of_not_ne (fun hu => cl46 hu p30 p34)
    let p36 := fun hu => cl268 p35 hu
    let p37 := fun hu => cl369 hu a1
    let p38 := fun hu => cl426 hu p25 a0 p37
    let p39 := fun hu => cl408 hu a1
    let p40 := of_not_ne (fun hu => cl146 p38 hu p39)
    let p41 := fun hu => cl278 hu p40
    let p42 := fun hu => cl257 hu p29
    let p43 := of_not_ne (fun hu => cl38 p0 p42 hu)
    let p44 := fun hu => cl261 p43 hu
    cl50 p36 p41 p44
  have cl433 : col 6 = 2 → col 10 ≠ 2 → col 11 ≠ 1 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl237 a0 hu
    let p1 := of_not_ne (fun hu => cl46 hu a2 p0)
    let p2 := fun hu => cl265 hu p1
    let p3 := fun hu => cl186 hu a0
    let p4 := of_not_ne (fun hu => cl14 a3 hu p3)
    let p5 := fun hu => cl188 p4 hu
    cl42 p2 p5 a1
  have cl434 : col 9 = 2 → col 11 ≠ 1 → col 12 ≠ 0 → col 8 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl261 a0 hu
    let p1 := fun hu => cl429 hu p0 a3 a1 a4
    let p2 := fun hu => cl423 hu a4
    let p3 := fun hu => cl258 a0 hu
    let p4 := fun hu => cl432 hu a4
    let p5 := fun hu => cl433 hu p3 a1 p4
    let p6 := of_not_ne (fun hu => cl50 a2 hu p0)
    let p7 := fun hu => cl275 p6 hu
    let p8 := fun hu => cl342 hu a4
    let p9 := of_not_ne (fun hu => cl86 hu p7 p8)
    let p10 := fun hu => cl337 p9 hu
    let p11 := fun hu => cl405 hu p5 a1 p10
    let p12 := of_not_ne (fun hu => cl98 p2 p11 hu)
    let p13 := fun hu => cl216 hu p12
    let p14 := of_not_ne (fun hu => cl18 hu p1 p13)
    let p15 := fun hu => cl211 p14 hu
    let p16 := fun hu => cl354 p12 hu
    let p17 := of_not_ne (fun hu => cl130 p10 hu p16)
    let p18 := fun hu => cl281 hu p17
    let p19 := fun hu => cl285 hu a4
    cl54 p15 p18 p19
  have cl435 : col 32 ≠ 1 → col 24 = 2 → col 11 ≠ 1 → col 12 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl354 a1 hu
    let p1 := of_not_ne (fun hu => cl130 hu a0 p0)
    let p2 := fun hu => cl337 hu p1
    let p3 := of_not_ne (fun hu => cl86 p2 hu a4)
    let p4 := fun hu => cl275 hu p3
    let p5 := of_not_ne (fun hu => cl424 a1 a0 a3 hu a4)
    let p6 := fun hu => cl235 p5 hu
    let p7 := of_not_ne (fun hu => cl46 p6 a2 hu)
    let p8 := fun hu => cl270 p7 hu
    cl50 a3 p4 p8
  have cl436 : col 24 = 2 → col 11 ≠ 1 → col 12 ≠ 0 → col 8 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl432 hu a4
    let p1 := fun hu => cl342 hu a4
    let p2 := of_not_ne (fun hu => cl435 hu a0 a1 a2 p1)
    let p3 := fun hu => cl281 hu p2
    let p4 := fun hu => cl285 hu a4
    let p5 := of_not_ne (fun hu => cl54 hu p3 p4)
    let p6 := fun hu => cl211 hu p5
    let p7 := fun hu => cl216 hu a0
    let p8 := of_not_ne (fun hu => cl18 p6 hu p7)
    let p9 := of_not_ne (fun hu => cl429 p8 hu a3 a1 a4)
    let p10 := fun hu => cl270 hu p9
    let p11 := of_not_ne (fun hu => cl46 hu a1 p10)
    let p12 := fun hu => cl235 hu p11
    let p13 := fun hu => cl240 hu a0
    let p14 := of_not_ne (fun hu => cl26 p12 hu p13)
    let p15 := fun hu => cl185 hu p14
    let p16 := fun hu => cl209 p8 hu
    let p17 := of_not_ne (fun hu => cl34 hu p16 a3)
    let p18 := fun hu => cl250 p17 hu
    let p19 := fun hu => cl434 hu a1 a2 a3 a4
    let p20 := of_not_ne (fun hu => cl38 p18 hu p19)
    let p21 := of_not_ne (fun hu => cl419 p20 a2 a1 hu)
    let p22 := fun hu => cl189 hu p21
    cl14 p0 p15 p22
  have cl437 : col 3 = 1 → col 4 ≠ 1 → col 9 ≠ 2 → col 8 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl194 a0 hu
    let p1 := fun hu => cl357 hu a4
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl172 hu p2
    let p4 := fun hu => cl191 a0 hu
    let p5 := fun hu => cl402 hu p3 p4 a3
    let p6 := of_not_ne (fun hu => cl38 p5 hu a2)
    let p7 := fun hu => cl251 hu p6
    let p8 := of_not_ne (fun hu => cl34 hu p7 a3)
    let p9 := fun hu => cl253 p8 hu
    let p10 := fun hu => cl408 hu a4
    let p11 := of_not_ne (fun hu => cl146 p9 hu p10)
    let p12 := fun hu => cl350 hu p11
    let p13 := fun hu => cl369 hu a4
    let p14 := of_not_ne (fun hu => cl412 a0 p12 hu p13)
    let p15 := fun hu => cl365 hu p11
    let p16 := fun hu => cl208 hu p8
    let p17 := of_not_ne (fun hu => cl18 p16 a1 hu)
    let p18 := fun hu => cl219 p17 hu
    let p19 := of_not_ne (fun hu => cl110 hu p15 p18)
    cl181 p14 p19
  have cl438 : col 11 ≠ 1 → col 12 ≠ 0 → col 8 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl423 hu a3
    let p1 := fun hu => cl436 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => cl98 p0 hu p1)
    let p3 := fun hu => cl432 hu a3
    let p4 := fun hu => cl215 hu p2
    let p5 := fun hu => cl434 hu a0 a1 a2 a3
    let p6 := fun hu => cl437 hu p4 p5 a2 a3
    let p7 := of_not_ne (fun hu => cl14 p3 p6 hu)
    let p8 := fun hu => cl186 p7 hu
    let p9 := of_not_ne (fun hu => cl405 p2 p8 a0 hu)
    let p10 := fun hu => cl337 hu p9
    let p11 := fun hu => cl342 hu a3
    let p12 := of_not_ne (fun hu => cl86 p10 hu p11)
    let p13 := fun hu => cl275 hu p12
    let p14 := fun hu => cl239 hu p2
    let p15 := of_not_ne (fun hu => cl26 hu p14 p8)
    let p16 := fun hu => cl235 p15 hu
    let p17 := of_not_ne (fun hu => cl46 p16 a0 hu)
    let p18 := fun hu => cl270 p17 hu
    cl50 a1 p13 p18
  have cl439 : col 24 = 1 → col 12 ≠ 0 → col 8 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl242 hu a0
    let p1 := fun hu => cl432 hu a3
    let p2 := fun hu => cl215 hu a0
    let p3 := of_not_ne (fun hu => cl438 hu a1 a2 a3)
    let p4 := fun hu => cl269 p3 hu
    let p5 := of_not_ne (fun hu => cl50 a1 p4 hu)
    let p6 := fun hu => cl261 hu p5
    let p7 := fun hu => cl437 hu p2 p6 a2 a3
    let p8 := of_not_ne (fun hu => cl14 p1 p7 hu)
    let p9 := fun hu => cl204 p8 hu
    let p10 := of_not_ne (fun hu => cl416 hu p9)
    let p11 := fun hu => cl249 hu p10
    let p12 := of_not_ne (fun hu => cl30 hu p0 p11)
    let p13 := fun hu => cl244 p12 hu
    let p14 := fun hu => cl266 hu p3
    let p15 := fun hu => cl189 p8 hu
    let p16 := of_not_ne (fun hu => cl42 hu p14 p15)
    let p17 := fun hu => cl256 hu p16
    let p18 := of_not_ne (fun hu => cl38 p17 hu p6)
    let p19 := fun hu => cl251 hu p18
    let p20 := of_not_ne (fun hu => cl34 hu p19 a2)
    let p21 := fun hu => cl253 p20 hu
    let p22 := fun hu => cl408 hu a3
    let p23 := of_not_ne (fun hu => cl146 p21 hu p22)
    let p24 := fun hu => cl365 hu p23
    let p25 := fun hu => cl208 hu p20
    let p26 := of_not_ne (fun hu => cl18 p25 p2 hu)
    let p27 := fun hu => cl219 p26 hu
    cl110 p13 p24 p27
  have cl440 : col 12 ≠ 0 → col 8 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl438 hu a0 a1 a2)
    let p1 := fun hu => cl266 hu p0
    let p2 := fun hu => cl432 hu a2
    let p3 := fun hu => cl272 p0 hu
    let p4 := fun hu => cl423 hu a2
    let p5 := fun hu => cl439 hu a0 a1 a2
    let p6 := of_not_ne (fun hu => cl98 p4 p5 hu)
    let p7 := fun hu => cl354 p6 hu
    let p8 := of_not_ne (fun hu => cl130 hu p3 p7)
    let p9 := fun hu => cl280 hu p8
    let p10 := fun hu => cl285 hu a2
    let p11 := of_not_ne (fun hu => cl54 p9 hu p10)
    let p12 := fun hu => cl212 hu p11
    let p13 := fun hu => cl269 p0 hu
    let p14 := of_not_ne (fun hu => cl50 a0 p13 hu)
    let p15 := fun hu => cl261 hu p14
    let p16 := fun hu => cl437 hu p12 p15 a1 a2
    let p17 := of_not_ne (fun hu => cl14 p2 p16 hu)
    let p18 := fun hu => cl189 p17 hu
    let p19 := of_not_ne (fun hu => cl42 hu p1 p18)
    let p20 := fun hu => cl256 hu p19
    let p21 := fun hu => cl216 hu p6
    let p22 := of_not_ne (fun hu => cl18 hu p12 p21)
    let p23 := fun hu => cl208 p22 hu
    let p24 := of_not_ne (fun hu => cl34 p23 hu a1)
    let p25 := fun hu => cl251 p24 hu
    cl38 p20 p25 p15
  have cl441 : col 24 = 2 → col 4 ≠ 0 → col 32 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl354 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu a2 p0)
    let p2 := fun hu => cl280 hu p1
    let p3 := fun hu => cl216 hu a0
    let p4 := of_not_ne (fun hu => cl18 a1 hu p3)
    let p5 := fun hu => cl212 p4 hu
    cl54 p2 p5 a3
  have cl442 : col 8 ≠ 2 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl440 hu a0 a1)
    let p1 := fun hu => cl277 p0 hu
    let p2 := fun hu => cl408 hu a1
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl365 hu p3
    let p5 := fun hu => cl254 hu p3
    let p6 := of_not_ne (fun hu => cl34 hu p5 a0)
    let p7 := fun hu => cl208 hu p6
    let p8 := fun hu => cl423 hu a1
    let p9 := fun hu => cl274 p0 hu
    let p10 := fun hu => cl342 hu a1
    let p11 := of_not_ne (fun hu => cl86 p9 hu p10)
    let p12 := fun hu => cl338 p11 hu
    let p13 := fun hu => cl285 hu a1
    let p14 := fun hu => cl441 hu p7 p12 p13
    let p15 := of_not_ne (fun hu => cl98 p8 hu p14)
    let p16 := fun hu => cl215 hu p15
    let p17 := of_not_ne (fun hu => cl18 p7 p16 hu)
    let p18 := fun hu => cl219 p17 hu
    let p19 := of_not_ne (fun hu => cl110 hu p4 p18)
    let p20 := fun hu => cl244 hu p19
    let p21 := fun hu => cl242 hu p15
    let p22 := of_not_ne (fun hu => cl30 p20 p21 hu)
    let p23 := fun hu => cl249 p22 hu
    let p24 := fun hu => cl432 hu a1
    let p25 := fun hu => cl335 p11 hu
    let p26 := fun hu => cl181 hu p19
    let p27 := fun hu => cl369 hu a1
    let p28 := fun hu => cl412 hu p25 p26 p27
    let p29 := of_not_ne (fun hu => cl14 p24 p28 hu)
    let p30 := fun hu => cl204 p29 hu
    cl416 p23 p30
  have cl443 : col 24 = 1 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl215 hu a0
    let p1 := of_not_ne (fun hu => cl442 hu a1)
    let p2 := fun hu => cl210 hu p1
    let p3 := of_not_ne (fun hu => cl18 hu p0 p2)
    let p4 := fun hu => cl211 p3 hu
    let p5 := fun hu => cl285 hu a1
    let p6 := of_not_ne (fun hu => cl54 p4 hu p5)
    let p7 := fun hu => cl167 hu p6
    let p8 := fun hu => cl165 hu p1
    let p9 := of_not_ne (fun hu => cl6 hu p7 p8)
    let p10 := fun hu => cl169 p9 hu
    let p11 := fun hu => cl432 hu a1
    let p12 := fun hu => cl172 p9 hu
    let p13 := fun hu => cl357 hu a1
    let p14 := of_not_ne (fun hu => cl102 p12 hu p13)
    let p15 := fun hu => cl194 hu p14
    let p16 := of_not_ne (fun hu => cl14 p11 p15 hu)
    let p17 := fun hu => cl192 p16 hu
    let p18 := of_not_ne (fun hu => cl82 p10 hu p17)
    let p19 := fun hu => cl263 hu p18
    let p20 := fun hu => cl252 p1 hu
    let p21 := of_not_ne (fun hu => cl38 hu p19 p20)
    let p22 := fun hu => cl259 p21 hu
    let p23 := fun hu => cl239 hu a0
    let p24 := fun hu => cl186 p16 hu
    let p25 := of_not_ne (fun hu => cl26 hu p23 p24)
    let p26 := fun hu => cl235 p25 hu
    let p27 := fun hu => cl256 p21 hu
    let p28 := fun hu => cl189 p16 hu
    let p29 := of_not_ne (fun hu => cl42 p27 hu p28)
    let p30 := fun hu => cl266 p29 hu
    let p31 := of_not_ne (fun hu => cl46 p26 p30 hu)
    let p32 := fun hu => cl270 p31 hu
    let p33 := of_not_ne (fun hu => cl50 p22 hu p32)
    let p34 := of_not_ne (fun hu => cl405 a0 p24 p30 hu)
    let p35 := fun hu => cl337 hu p34
    let p36 := fun hu => cl342 hu a1
    let p37 := of_not_ne (fun hu => cl86 p35 hu p36)
    cl275 p33 p37
  have cl444 : col 13 = 1 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl167 hu a0
    let p1 := of_not_ne (fun hu => cl442 hu a1)
    let p2 := fun hu => cl165 hu p1
    let p3 := of_not_ne (fun hu => cl6 hu p0 p2)
    let p4 := fun hu => cl169 p3 hu
    let p5 := fun hu => cl432 hu a1
    let p6 := fun hu => cl172 p3 hu
    let p7 := fun hu => cl357 hu a1
    let p8 := of_not_ne (fun hu => cl102 p6 hu p7)
    let p9 := fun hu => cl194 hu p8
    let p10 := of_not_ne (fun hu => cl14 p5 p9 hu)
    let p11 := fun hu => cl192 p10 hu
    let p12 := of_not_ne (fun hu => cl82 p4 hu p11)
    let p13 := fun hu => cl263 hu p12
    let p14 := fun hu => cl252 p1 hu
    let p15 := of_not_ne (fun hu => cl38 hu p13 p14)
    let p16 := fun hu => cl256 p15 hu
    let p17 := fun hu => cl189 p10 hu
    let p18 := of_not_ne (fun hu => cl42 p16 hu p17)
    let p19 := fun hu => cl281 a0 hu
    let p20 := fun hu => cl423 hu a1
    let p21 := fun hu => cl443 hu a1
    let p22 := of_not_ne (fun hu => cl98 p20 p21 hu)
    let p23 := fun hu => cl259 p15 hu
    let p24 := fun hu => cl342 hu a1
    let p25 := of_not_ne (fun hu => cl435 p19 p22 hu p23 p24)
    cl266 p18 p25
  have cl445 : col 3 = 2 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl192 a0 hu
    let p1 := of_not_ne (fun hu => cl442 hu a1)
    let p2 := fun hu => cl37 hu p1
    let p3 := fun hu => cl444 hu a1
    let p4 := fun hu => cl285 hu a1
    let p5 := of_not_ne (fun hu => cl54 hu p3 p4)
    let p6 := fun hu => cl211 hu p5
    let p7 := fun hu => cl418 hu p0 p2 p6 p4
    let p8 := fun hu => cl252 p1 hu
    let p9 := of_not_ne (fun hu => cl38 p7 hu p8)
    let p10 := fun hu => cl423 hu a1
    let p11 := fun hu => cl443 hu a1
    let p12 := of_not_ne (fun hu => cl98 p10 p11 hu)
    let p13 := of_not_ne (fun hu => cl441 p12 p6 hu p4)
    let p14 := fun hu => cl272 hu p13
    let p15 := fun hu => cl280 p5 hu
    let p16 := fun hu => cl342 hu a1
    let p17 := fun hu => cl415 hu p14 p15 p16
    let p18 := fun hu => cl189 a0 hu
    cl419 p9 p17 p14 p18
  have cl446 : col 37 = 2 → False := fun a0 =>
    let p0 := fun hu => cl423 hu a0
    let p1 := fun hu => cl443 hu a0
    let p2 := of_not_ne (fun hu => cl98 p0 p1 hu)
    let p3 := fun hu => cl444 hu a0
    let p4 := fun hu => cl285 hu a0
    let p5 := of_not_ne (fun hu => cl54 hu p3 p4)
    let p6 := fun hu => cl211 hu p5
    let p7 := of_not_ne (fun hu => cl441 p2 p6 hu p4)
    let p8 := fun hu => cl272 hu p7
    let p9 := fun hu => cl280 p5 hu
    let p10 := fun hu => cl342 hu a0
    let p11 := fun hu => cl415 hu p8 p9 p10
    let p12 := fun hu => cl432 hu a0
    let p13 := fun hu => cl445 hu a0
    let p14 := of_not_ne (fun hu => cl14 p12 hu p13)
    let p15 := fun hu => cl185 p14 hu
    let p16 := fun hu => cl240 hu p2
    let p17 := of_not_ne (fun hu => cl26 hu p15 p16)
    let p18 := fun hu => cl235 p17 hu
    let p19 := of_not_ne (fun hu => cl46 p18 p8 hu)
    let p20 := fun hu => cl267 hu p19
    let p21 := fun hu => cl419 hu p11 p8 p20
    let p22 := of_not_ne (fun hu => cl442 hu a0)
    let p23 := fun hu => cl252 p22 hu
    let p24 := of_not_ne (fun hu => cl38 hu p21 p23)
    let p25 := fun hu => cl188 p14 hu
    let p26 := of_not_ne (fun hu => cl42 hu p25 p20)
    cl256 p24 p26
  have cl447 : col 13 = 0 → col 1 ≠ 1 → col 25 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl283 a0 hu
    let p1 := fun hu => cl211 hu a0
    let p2 := fun hu => cl56 a0 hu
    let p3 := fun hu => cl413 hu a1 p1 p2
    let p4 := fun hu => cl442 p3 hu
    let p5 := of_not_ne (fun hu => cl150 p0 hu p4)
    let p6 := fun hu => cl356 hu p5
    let p7 := fun hu => cl166 hu a0
    let p8 := of_not_ne (fun hu => cl6 p7 a1 hu)
    let p9 := fun hu => cl174 p8 hu
    cl102 a2 p6 p9
  have cl448 : col 21 = 1 → col 27 ≠ 2 → col 36 ≠ 1 → col 3 = 0 → col 12 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl275 hu a0
    let p1 := of_not_ne (fun hu => cl50 a4 p0 hu)
    let p2 := fun hu => cl279 p1 hu
    let p3 := of_not_ne (fun hu => cl146 hu a2 p2)
    let p4 := fun hu => cl349 hu p3
    let p5 := fun hu => cl335 a0 hu
    let p6 := of_not_ne (fun hu => cl94 p4 p5 hu)
    let p7 := of_not_ne (fun hu => cl426 p3 a1 a3 hu)
    cl348 p6 p7
  have cl449 : col 4 ≠ 0 → col 20 ≠ 2 → col 3 = 0 → col 11 ≠ 1 → col 9 = 0 → col 12 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl184 a2 hu
    let p1 := of_not_ne (fun hu => cl418 a4 a1 hu a0 a6)
    let p2 := fun hu => cl164 hu p1
    let p3 := fun hu => cl193 a2 hu
    let p4 := fun hu => cl447 hu p2 p3
    let p5 := of_not_ne (fun hu => cl54 p4 hu a6)
    let p6 := fun hu => cl281 p5 hu
    let p7 := fun hu => cl284 p5 hu
    let p8 := fun hu => cl432 a2 hu
    let p9 := of_not_ne (fun hu => cl150 hu p7 p8)
    let p10 := fun hu => cl340 hu p9
    let p11 := fun hu => cl209 hu p1
    let p12 := of_not_ne (fun hu => cl18 a0 p11 hu)
    let p13 := fun hu => cl219 p12 hu
    let p14 := fun hu => cl254 p1 hu
    let p15 := fun hu => cl448 hu p13 p14 a2 a5
    let p16 := of_not_ne (fun hu => cl86 p10 p15 hu)
    let p17 := fun hu => cl339 p16 hu
    let p18 := of_not_ne (fun hu => cl130 hu p6 p17)
    let p19 := fun hu => cl352 hu p18
    let p20 := fun hu => cl216 p12 hu
    let p21 := of_not_ne (fun hu => cl98 p19 hu p20)
    let p22 := fun hu => cl239 hu p21
    let p23 := fun hu => cl271 hu p18
    let p24 := of_not_ne (fun hu => cl46 p23 a3 hu)
    let p25 := fun hu => cl237 hu p24
    cl26 p0 p22 p25
  have cl450 : col 21 = 2 → col 36 ≠ 1 → col 27 ≠ 0 → col 24 ≠ 0 → col 32 ≠ 1 → col 7 ≠ 0 → col 6 ≠ 0 → col 2 ≠ 0 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl339 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu a4 p0)
    let p2 := fun hu => cl271 hu p1
    let p3 := of_not_ne (fun hu => cl46 p2 a8 hu)
    let p4 := fun hu => cl237 hu p3
    let p5 := of_not_ne (fun hu => cl26 a6 hu p4)
    let p6 := fun hu => cl239 p5 hu
    let p7 := of_not_ne (fun hu => cl98 a3 p6 hu)
    let p8 := fun hu => cl243 hu p7
    let p9 := of_not_ne (fun hu => cl30 a5 hu p8)
    let p10 := fun hu => cl245 p9 hu
    let p11 := of_not_ne (fun hu => cl110 a2 p10 hu)
    let p12 := fun hu => cl366 p11 hu
    let p13 := of_not_ne (fun hu => cl146 hu a1 p12)
    let p14 := fun hu => cl349 hu p13
    let p15 := fun hu => cl183 hu p11
    let p16 := of_not_ne (fun hu => cl10 a7 hu p15)
    let p17 := fun hu => cl179 p16 hu
    let p18 := fun hu => cl336 a0 hu
    cl94 p14 p17 p18
  have cl451 : col 36 ≠ 1 → col 27 ≠ 0 → col 24 ≠ 0 → col 21 ≠ 0 → col 32 ≠ 1 → col 3 = 0 → col 11 ≠ 1 → col 12 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl199 a5 hu
    let p1 := fun hu => cl392 hu
    let p2 := of_not_ne (fun hu => cl122 p0 hu p1)
    let p3 := fun hu => cl359 hu p2
    let p4 := fun hu => cl425 hu a5
    let p5 := of_not_ne (fun hu => cl106 hu p3 p4)
    let p6 := fun hu => cl325 hu p5
    let p7 := fun hu => cl384 hu
    let p8 := of_not_ne (fun hu => cl78 p6 hu p7)
    let p9 := fun hu => cl329 p8 hu
    let p10 := fun hu => cl295 hu p5
    let p11 := fun hu => cl196 a5 hu
    let p12 := fun hu => cl391 hu
    let p13 := of_not_ne (fun hu => cl118 p11 hu p12)
    let p14 := fun hu => cl302 hu p13
    let p15 := of_not_ne (fun hu => cl62 p10 p14 hu)
    let p16 := fun hu => cl300 p15 hu
    let p17 := of_not_ne (fun hu => cl114 hu p9 p16)
    let p18 := fun hu => cl247 hu p17
    let p19 := fun hu => cl184 a5 hu
    let p20 := fun hu => cl175 hu a5
    let p21 := fun hu => cl450 hu a0 a1 a2 a4 p18 p19 p20 a6
    let p22 := fun hu => cl424 hu a4 a7 p19 p21
    let p23 := of_not_ne (fun hu => cl98 a2 hu p22)
    let p24 := fun hu => cl242 hu p23
    let p25 := of_not_ne (fun hu => cl86 a3 hu p21)
    let p26 := of_not_ne (fun hu => cl448 p25 hu a0 a5 a7)
    let p27 := fun hu => cl246 hu p26
    cl30 p18 p24 p27
  have cl452 : col 20 ≠ 2 → col 3 = 0 → col 11 ≠ 1 → col 9 = 0 → col 12 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl199 a1 hu
    let p1 := fun hu => cl392 hu
    let p2 := of_not_ne (fun hu => cl122 p0 hu p1)
    let p3 := fun hu => cl359 hu p2
    let p4 := fun hu => cl425 hu a1
    let p5 := of_not_ne (fun hu => cl106 hu p3 p4)
    let p6 := fun hu => cl325 hu p5
    let p7 := fun hu => cl384 hu
    let p8 := of_not_ne (fun hu => cl78 p6 hu p7)
    let p9 := fun hu => cl329 p8 hu
    let p10 := fun hu => cl295 hu p5
    let p11 := fun hu => cl196 a1 hu
    let p12 := fun hu => cl391 hu
    let p13 := of_not_ne (fun hu => cl118 p11 hu p12)
    let p14 := fun hu => cl302 hu p13
    let p15 := of_not_ne (fun hu => cl62 p10 p14 hu)
    let p16 := fun hu => cl300 p15 hu
    let p17 := of_not_ne (fun hu => cl114 hu p9 p16)
    let p18 := fun hu => cl247 hu p17
    let p19 := of_not_ne (fun hu => cl449 hu a0 a1 a2 a3 a4 a5)
    let p20 := fun hu => cl217 p19 hu
    let p21 := fun hu => cl214 p19 hu
    let p22 := fun hu => cl211 p19 hu
    let p23 := of_not_ne (fun hu => cl54 p22 hu a5)
    let p24 := fun hu => cl284 p23 hu
    let p25 := fun hu => cl432 a1 hu
    let p26 := of_not_ne (fun hu => cl150 hu p24 p25)
    let p27 := fun hu => cl340 hu p26
    let p28 := fun hu => cl281 p23 hu
    let p29 := of_not_ne (fun hu => cl451 hu p20 p21 p27 p28 a1 a2 a4)
    let p30 := fun hu => cl365 hu p29
    let p31 := of_not_ne (fun hu => cl110 p20 p30 hu)
    let p32 := fun hu => cl246 hu p31
    let p33 := of_not_ne (fun hu => cl30 p18 hu p32)
    let p34 := fun hu => cl184 a1 hu
    let p35 := fun hu => cl278 hu p29
    let p36 := of_not_ne (fun hu => cl50 a4 p35 hu)
    let p37 := fun hu => cl276 p36 hu
    let p38 := fun hu => cl424 hu p28 a4 p34 p37
    let p39 := of_not_ne (fun hu => cl98 p21 hu p38)
    cl242 p33 p39
  have cl453 : col 4 = 0 → col 24 ≠ 1 → col 21 ≠ 2 → col 11 ≠ 1 → col 12 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl211 a0 hu
    let p1 := of_not_ne (fun hu => cl54 p0 hu a5)
    let p2 := fun hu => cl281 p1 hu
    let p3 := fun hu => cl214 a0 hu
    let p4 := of_not_ne (fun hu => cl98 p3 a1 hu)
    cl435 p2 p4 a3 a4 a2
  have cl454 : col 37 = 1 → col 23 ≠ 1 → col 21 ≠ 2 → col 34 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl341 hu a0
    let p1 := of_not_ne (fun hu => cl86 hu p0 a2)
    let p2 := fun hu => cl334 p1 hu
    let p3 := fun hu => cl368 hu a0
    let p4 := of_not_ne (fun hu => cl138 a3 p3 hu)
    let p5 := fun hu => cl348 hu p4
    cl94 p2 a1 p5
  have cl455 : col 36 = 1 → col 21 ≠ 2 → col 7 ≠ 0 → col 34 ≠ 0 → col 11 ≠ 1 → col 8 ≠ 0 → col 12 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl254 hu a0
    let p1 := of_not_ne (fun hu => cl34 a5 p0 hu)
    let p2 := fun hu => cl350 hu a0
    let p3 := fun hu => cl454 hu p2 a1 a3
    let p4 := fun hu => cl446 hu
    let p5 := of_not_ne (fun hu => cl150 hu p3 p4)
    let p6 := fun hu => cl283 hu p5
    let p7 := of_not_ne (fun hu => cl54 p6 hu a7)
    let p8 := fun hu => cl167 hu p7
    let p9 := of_not_ne (fun hu => cl413 p1 p8 hu a7)
    let p10 := of_not_ne (fun hu => cl453 p9 hu a1 a4 a6 a7)
    let p11 := fun hu => cl242 hu p10
    let p12 := of_not_ne (fun hu => cl30 a2 p11 hu)
    let p13 := fun hu => cl217 p9 hu
    let p14 := fun hu => cl365 hu a0
    let p15 := of_not_ne (fun hu => cl110 p13 p14 hu)
    cl246 p12 p15
  have cl456 : col 37 = 0 → col 36 ≠ 1 → col 21 ≠ 2 → col 3 = 0 → col 11 ≠ 1 → col 12 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl283 hu a0
    let p1 := of_not_ne (fun hu => cl54 p0 hu a6)
    let p2 := fun hu => cl212 hu p1
    let p3 := fun hu => cl340 hu a0
    let p4 := of_not_ne (fun hu => cl86 p3 hu a2)
    let p5 := of_not_ne (fun hu => cl448 p4 hu a1 a3 a5)
    let p6 := fun hu => cl219 hu p5
    let p7 := of_not_ne (fun hu => cl18 hu p2 p6)
    let p8 := fun hu => cl112 hu p5
    let p9 := fun hu => cl281 p1 hu
    let p10 := of_not_ne (fun hu => cl451 a1 p8 hu p3 p9 a3 a4 a5)
    cl214 p7 p10
  have cl457 : col 21 ≠ 2 → col 3 = 0 → col 11 ≠ 1 → col 9 = 0 → col 12 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl199 a1 hu
    let p1 := fun hu => cl392 hu
    let p2 := of_not_ne (fun hu => cl122 p0 hu p1)
    let p3 := fun hu => cl359 hu p2
    let p4 := fun hu => cl425 hu a1
    let p5 := of_not_ne (fun hu => cl106 hu p3 p4)
    let p6 := fun hu => cl325 hu p5
    let p7 := fun hu => cl384 hu
    let p8 := of_not_ne (fun hu => cl78 p6 hu p7)
    let p9 := fun hu => cl329 p8 hu
    let p10 := fun hu => cl295 hu p5
    let p11 := fun hu => cl196 a1 hu
    let p12 := fun hu => cl391 hu
    let p13 := of_not_ne (fun hu => cl118 p11 hu p12)
    let p14 := fun hu => cl302 hu p13
    let p15 := of_not_ne (fun hu => cl62 p10 p14 hu)
    let p16 := fun hu => cl300 p15 hu
    let p17 := of_not_ne (fun hu => cl114 hu p9 p16)
    let p18 := fun hu => cl247 hu p17
    let p19 := fun hu => cl205 a1 hu
    let p20 := fun hu => cl250 hu a3
    let p21 := fun hu => cl455 hu a0 p18 p19 a2 p20 a4 a5
    let p22 := fun hu => cl456 hu p21 a0 a1 a2 a4 a5
    let p23 := fun hu => cl432 a1 hu
    let p24 := of_not_ne (fun hu => cl150 p22 hu p23)
    let p25 := fun hu => cl284 hu p24
    let p26 := of_not_ne (fun hu => cl54 hu p25 a5)
    let p27 := fun hu => cl166 hu p26
    let p28 := of_not_ne (fun hu => cl452 hu a1 a2 a3 a4 a5)
    let p29 := fun hu => cl85 hu p28
    let p30 := of_not_ne (fun hu => cl402 a3 p27 p29 hu)
    let p31 := fun hu => cl255 p30 hu
    let p32 := of_not_ne (fun hu => cl146 hu p21 p31)
    let p33 := fun hu => cl364 hu p32
    let p34 := fun hu => cl211 hu p26
    let p35 := fun hu => cl210 hu p30
    let p36 := of_not_ne (fun hu => cl18 p34 hu p35)
    let p37 := fun hu => cl218 p36 hu
    let p38 := fun hu => cl175 hu a1
    let p39 := of_not_ne (fun hu => cl454 p24 hu a0 p19)
    let p40 := fun hu => cl179 hu p39
    let p41 := of_not_ne (fun hu => cl10 p38 p40 hu)
    let p42 := fun hu => cl183 p41 hu
    cl110 p33 p37 p42
  have cl458 : col 13 = 0 → col 36 ≠ 1 → col 23 ≠ 2 → col 20 ≠ 1 → col 2 ≠ 0 → col 9 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl166 hu a0
    let p1 := of_not_ne (fun hu => cl402 a5 p0 a3 hu)
    let p2 := fun hu => cl255 p1 hu
    let p3 := of_not_ne (fun hu => cl146 hu a1 p2)
    let p4 := fun hu => cl349 hu p3
    let p5 := of_not_ne (fun hu => cl94 p4 hu a2)
    let p6 := fun hu => cl179 hu p5
    let p7 := fun hu => cl364 hu p3
    let p8 := fun hu => cl211 hu a0
    let p9 := fun hu => cl210 hu p1
    let p10 := of_not_ne (fun hu => cl18 p8 hu p9)
    let p11 := fun hu => cl218 p10 hu
    let p12 := of_not_ne (fun hu => cl110 p7 p11 hu)
    let p13 := fun hu => cl183 hu p12
    cl10 a4 p6 p13
  have cl459 : col 10 = 1 → col 9 = 0 → col 3 ≠ 2 → col 12 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl188 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu p0 a2)
    let p2 := fun hu => cl184 p1 hu
    let p3 := fun hu => cl266 a0 hu
    let p4 := of_not_ne (fun hu => cl457 hu p1 p3 a1 a3 a4)
    let p5 := fun hu => cl276 hu p4
    let p6 := of_not_ne (fun hu => cl50 a3 hu p5)
    let p7 := fun hu => cl278 p6 hu
    let p8 := fun hu => cl336 p4 hu
    let p9 := of_not_ne (fun hu => cl452 hu p1 p3 a1 a3 a4)
    let p10 := fun hu => cl85 hu p9
    let p11 := fun hu => cl175 hu p1
    let p12 := fun hu => cl458 hu p7 p8 p10 p11 a1
    let p13 := of_not_ne (fun hu => cl54 p12 hu a4)
    let p14 := fun hu => cl281 p13 hu
    let p15 := fun hu => cl339 p4 hu
    let p16 := of_not_ne (fun hu => cl130 hu p14 p15)
    let p17 := fun hu => cl271 hu p16
    let p18 := of_not_ne (fun hu => cl46 p17 p3 hu)
    let p19 := fun hu => cl237 hu p18
    let p20 := of_not_ne (fun hu => cl26 p2 hu p19)
    let p21 := fun hu => cl352 hu p16
    let p22 := fun hu => cl199 p1 hu
    let p23 := fun hu => cl392 hu
    let p24 := of_not_ne (fun hu => cl122 p22 hu p23)
    let p25 := fun hu => cl359 hu p24
    let p26 := fun hu => cl425 hu p1
    let p27 := of_not_ne (fun hu => cl106 hu p25 p26)
    let p28 := fun hu => cl325 hu p27
    let p29 := fun hu => cl384 hu
    let p30 := of_not_ne (fun hu => cl78 p28 hu p29)
    let p31 := fun hu => cl329 p30 hu
    let p32 := fun hu => cl295 hu p27
    let p33 := fun hu => cl196 p1 hu
    let p34 := fun hu => cl391 hu
    let p35 := of_not_ne (fun hu => cl118 p33 hu p34)
    let p36 := fun hu => cl302 hu p35
    let p37 := of_not_ne (fun hu => cl62 p32 p36 hu)
    let p38 := fun hu => cl300 p37 hu
    let p39 := of_not_ne (fun hu => cl114 hu p31 p38)
    let p40 := fun hu => cl247 hu p39
    let p41 := of_not_ne (fun hu => cl450 p4 p7 hu p21 p14 p40 p2 p11 p3)
    let p42 := fun hu => cl217 hu p41
    let p43 := fun hu => cl441 hu p42 p14 a4
    let p44 := of_not_ne (fun hu => cl98 p21 hu p43)
    cl239 p20 p44
  have cl460 : col 3 = 0 → col 13 = 0 → col 36 ≠ 1 → col 11 ≠ 1 → col 23 ≠ 2 → col 9 = 0 → col 12 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl175 hu a0
    let p1 := of_not_ne (fun hu => cl458 a1 a2 a4 hu p0 a5)
    let p2 := of_not_ne (fun hu => cl452 hu a0 a3 a5 a6 a7)
    cl85 p1 p2
  have cl461 : col 21 = 2 → col 9 = 0 → col 3 ≠ 2 → col 12 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl276 hu a0
    let p1 := of_not_ne (fun hu => cl50 a3 hu p0)
    let p2 := fun hu => cl269 hu p1
    let p3 := fun hu => cl256 a1 hu
    let p4 := fun hu => cl459 hu a1 a2 a3 a4
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl267 p5 hu
    let p7 := of_not_ne (fun hu => cl46 hu p2 p6)
    let p8 := fun hu => cl271 p7 hu
    let p9 := fun hu => cl339 a0 hu
    let p10 := of_not_ne (fun hu => cl130 p8 hu p9)
    let p11 := fun hu => cl353 hu p10
    let p12 := fun hu => cl235 hu p7
    let p13 := fun hu => cl281 hu p10
    let p14 := of_not_ne (fun hu => cl54 hu p13 a4)
    let p15 := fun hu => cl278 p1 hu
    let p16 := fun hu => cl336 a0 hu
    let p17 := fun hu => cl460 hu p14 p15 p2 p16 a1 a3 a4
    let p18 := of_not_ne (fun hu => cl14 p17 hu a2)
    let p19 := fun hu => cl185 p18 hu
    let p20 := of_not_ne (fun hu => cl26 p12 p19 hu)
    let p21 := fun hu => cl240 p20 hu
    let p22 := of_not_ne (fun hu => cl98 hu p11 p21)
    let p23 := fun hu => cl241 hu p22
    let p24 := of_not_ne (fun hu => cl421 p18 hu)
    let p25 := fun hu => cl248 hu p24
    let p26 := of_not_ne (fun hu => cl30 p23 p25 hu)
    let p27 := fun hu => cl191 p18 hu
    let p28 := of_not_ne (fun hu => cl458 p14 p15 p16 p27 hu a1)
    let p29 := fun hu => cl181 p28 hu
    let p30 := fun hu => cl211 hu p14
    let p31 := fun hu => cl166 hu p14
    let p32 := of_not_ne (fun hu => cl402 a1 p31 p27 hu)
    let p33 := fun hu => cl210 hu p32
    let p34 := of_not_ne (fun hu => cl18 p30 hu p33)
    let p35 := fun hu => cl218 p34 hu
    let p36 := of_not_ne (fun hu => cl110 p29 p35 hu)
    cl246 p26 p36
  have cl462 : col 20 ≠ 1 → col 9 = 0 → col 12 ≠ 0 → col 4 ≠ 0 → col 1 ≠ 0 → col 13 ≠ 2 → col 36 ≠ 1 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl262 a1 hu
    let p1 := of_not_ne (fun hu => cl82 p0 a0 hu)
    let p2 := fun hu => cl192 hu p1
    let p3 := of_not_ne (fun hu => cl14 a7 hu p2)
    let p4 := fun hu => cl185 p3 hu
    let p5 := of_not_ne (fun hu => cl421 p3 hu)
    let p6 := fun hu => cl248 hu p5
    let p7 := of_not_ne (fun hu => cl402 a1 a4 a0 hu)
    let p8 := fun hu => cl255 p7 hu
    let p9 := of_not_ne (fun hu => cl146 hu a6 p8)
    let p10 := fun hu => cl364 hu p9
    let p11 := fun hu => cl210 hu p7
    let p12 := of_not_ne (fun hu => cl18 a3 hu p11)
    let p13 := fun hu => cl218 p12 hu
    let p14 := of_not_ne (fun hu => cl110 p10 p13 hu)
    let p15 := fun hu => cl246 hu p14
    let p16 := of_not_ne (fun hu => cl30 hu p6 p15)
    let p17 := fun hu => cl241 p16 hu
    let p18 := fun hu => cl215 p12 hu
    let p19 := of_not_ne (fun hu => cl98 p17 p18 hu)
    let p20 := fun hu => cl240 hu p19
    let p21 := of_not_ne (fun hu => cl26 hu p4 p20)
    let p22 := fun hu => cl235 p21 hu
    let p23 := of_not_ne (fun hu => cl441 p19 a3 hu a5)
    let p24 := fun hu => cl272 hu p23
    let p25 := fun hu => cl256 a1 hu
    let p26 := fun hu => cl459 hu a1 p2 a2 a5
    let p27 := of_not_ne (fun hu => cl42 p25 p26 hu)
    let p28 := fun hu => cl267 p27 hu
    cl46 p22 p24 p28
  have cl463 : col 9 = 0 → col 23 ≠ 0 → col 12 ≠ 0 → col 32 ≠ 0 → col 4 ≠ 0 → col 1 ≠ 0 → col 13 ≠ 2 → col 36 ≠ 1 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl462 hu a0 a2 a4 a5 a6 a7 a8)
    let p1 := fun hu => cl191 hu p0
    let p2 := of_not_ne (fun hu => cl14 a8 p1 hu)
    let p3 := fun hu => cl186 p2 hu
    let p4 := fun hu => cl256 a0 hu
    let p5 := fun hu => cl189 p2 hu
    let p6 := of_not_ne (fun hu => cl42 p4 hu p5)
    let p7 := fun hu => cl266 p6 hu
    let p8 := fun hu => cl405 hu p3 p7 a3
    let p9 := fun hu => cl85 p0 hu
    let p10 := of_not_ne (fun hu => cl418 a0 p9 hu a4 a6)
    let p11 := fun hu => cl209 hu p10
    let p12 := of_not_ne (fun hu => cl18 a4 p11 hu)
    let p13 := fun hu => cl216 p12 hu
    let p14 := of_not_ne (fun hu => cl98 hu p8 p13)
    let p15 := fun hu => cl241 hu p14
    let p16 := fun hu => cl204 p2 hu
    let p17 := of_not_ne (fun hu => cl416 hu p16)
    let p18 := fun hu => cl249 hu p17
    let p19 := of_not_ne (fun hu => cl30 p15 hu p18)
    let p20 := fun hu => cl245 p19 hu
    let p21 := fun hu => cl219 p12 hu
    let p22 := of_not_ne (fun hu => cl110 hu p20 p21)
    let p23 := fun hu => cl181 hu p22
    let p24 := fun hu => cl177 hu p2
    let p25 := of_not_ne (fun hu => cl10 p23 hu p24)
    let p26 := fun hu => cl179 p25 hu
    let p27 := fun hu => cl364 p22 hu
    let p28 := of_not_ne (fun hu => cl146 p27 a7 hu)
    let p29 := fun hu => cl351 hu p28
    cl94 a1 p26 p29
  have cl464 : col 27 = 0 → col 2 ≠ 2 → col 23 ≠ 0 → col 36 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl181 hu a0
    let p1 := of_not_ne (fun hu => cl10 p0 hu a1)
    let p2 := fun hu => cl179 p1 hu
    let p3 := fun hu => cl364 a0 hu
    let p4 := of_not_ne (fun hu => cl146 p3 a3 hu)
    let p5 := fun hu => cl351 hu p4
    cl94 a2 p2 p5
  have cl465 : col 36 = 2 → col 21 = 0 → col 3 = 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl340 a1 hu
    let p1 := fun hu => cl408 a0 hu
    let p2 := of_not_ne (fun hu => cl150 p0 hu p1)
    let p3 := fun hu => cl356 hu p2
    let p4 := fun hu => cl195 a2 hu
    let p5 := of_not_ne (fun hu => cl102 hu p3 p4)
    let p6 := fun hu => cl172 hu p5
    let p7 := fun hu => cl366 hu a0
    let p8 := of_not_ne (fun hu => cl110 a3 hu p7)
    let p9 := fun hu => cl245 hu p8
    let p10 := fun hu => cl204 a2 hu
    let p11 := of_not_ne (fun hu => cl416 hu p10)
    let p12 := fun hu => cl249 hu p11
    let p13 := of_not_ne (fun hu => cl30 hu p9 p12)
    let p14 := fun hu => cl241 p13 hu
    let p15 := fun hu => cl186 a2 hu
    let p16 := fun hu => cl274 hu a1
    let p17 := fun hu => cl279 hu a0
    let p18 := of_not_ne (fun hu => cl50 p16 hu p17)
    let p19 := fun hu => cl269 hu p18
    let p20 := fun hu => cl337 a1 hu
    let p21 := fun hu => cl405 hu p15 p19 p20
    let p22 := of_not_ne (fun hu => cl98 p14 p21 hu)
    let p23 := of_not_ne (fun hu => cl407 p22 p9 p20 p7 hu)
    let p24 := fun hu => cl168 hu p23
    let p25 := of_not_ne (fun hu => cl6 p6 hu p24)
    let p26 := of_not_ne (fun hu => cl401 p22 hu p9 p7)
    let p27 := fun hu => cl208 p26 hu
    let p28 := fun hu => cl255 hu a0
    let p29 := of_not_ne (fun hu => cl34 p27 hu p28)
    cl164 p25 p29
  have cl466 : col 13 = 2 → col 8 ≠ 0 → col 1 ≠ 0 → col 32 ≠ 0 → col 12 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl168 hu a0
    let p1 := of_not_ne (fun hu => cl6 a2 hu p0)
    let p2 := fun hu => cl170 p1 hu
    let p3 := fun hu => cl192 a5 hu
    let p4 := of_not_ne (fun hu => cl82 hu p2 p3)
    let p5 := fun hu => cl262 hu p4
    let p6 := fun hu => cl282 a0 hu
    let p7 := of_not_ne (fun hu => cl130 a3 hu p6)
    let p8 := fun hu => cl272 hu p7
    let p9 := fun hu => cl189 a5 hu
    let p10 := fun hu => cl419 hu a4 p8 p9
    let p11 := fun hu => cl164 p1 hu
    let p12 := of_not_ne (fun hu => cl34 a1 p11 hu)
    let p13 := fun hu => cl252 p12 hu
    cl38 p5 p10 p13
  have cl467 : col 11 ≠ 1 → col 9 ≠ 0 → col 4 ≠ 0 → col 8 ≠ 0 → col 32 ≠ 0 → col 12 ≠ 0 → col 3 = 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl186 a6 hu
    let p1 := fun hu => cl405 hu p0 a0 a4
    let p2 := fun hu => cl189 a6 hu
    let p3 := fun hu => cl419 hu a5 a0 p2
    let p4 := of_not_ne (fun hu => cl38 a1 p3 hu)
    let p5 := fun hu => cl252 hu p4
    let p6 := of_not_ne (fun hu => cl34 a3 hu p5)
    let p7 := fun hu => cl209 hu p6
    let p8 := of_not_ne (fun hu => cl18 a2 p7 hu)
    let p9 := fun hu => cl216 p8 hu
    let p10 := of_not_ne (fun hu => cl98 hu p1 p9)
    let p11 := fun hu => cl241 hu p10
    let p12 := fun hu => cl219 p8 hu
    let p13 := of_not_ne (fun hu => cl110 a7 hu p12)
    let p14 := fun hu => cl245 hu p13
    let p15 := fun hu => cl204 a6 hu
    let p16 := of_not_ne (fun hu => cl416 hu p15)
    let p17 := fun hu => cl249 hu p16
    cl30 p11 p14 p17
  have cl468 : col 21 = 0 → col 3 = 2 → col 27 ≠ 0 → col 36 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl340 a0 hu
    let p1 := fun hu => cl445 a1 hu
    let p2 := of_not_ne (fun hu => cl150 p0 hu p1)
    let p3 := fun hu => cl284 hu p2
    let p4 := fun hu => cl465 hu a0 a1 a2
    let p5 := of_not_ne (fun hu => cl146 hu a3 p4)
    let p6 := fun hu => cl253 hu p5
    let p7 := fun hu => cl356 hu p2
    let p8 := fun hu => cl195 a1 hu
    let p9 := of_not_ne (fun hu => cl102 hu p7 p8)
    let p10 := fun hu => cl172 hu p9
    let p11 := fun hu => cl337 a0 hu
    let p12 := fun hu => cl274 hu a0
    let p13 := fun hu => cl466 hu p6 p10 p11 p12 a1
    let p14 := of_not_ne (fun hu => cl54 hu p3 p13)
    let p15 := fun hu => cl211 hu p14
    let p16 := fun hu => cl334 a0 hu
    let p17 := fun hu => cl16 hu a1
    let p18 := fun hu => cl463 hu p16 p12 p11 p15 p10 p13 a3 p17
    let p19 := of_not_ne (fun hu => cl467 hu p18 p15 p6 p11 p12 a1 a2)
    let p20 := fun hu => cl236 hu p19
    let p21 := fun hu => cl186 a1 hu
    let p22 := of_not_ne (fun hu => cl26 hu p20 p21)
    let p23 := fun hu => cl238 p22 hu
    let p24 := fun hu => cl272 p19 hu
    let p25 := fun hu => cl441 hu p15 p24 p13
    let p26 := of_not_ne (fun hu => cl98 p23 hu p25)
    let p27 := fun hu => cl215 hu p26
    let p28 := of_not_ne (fun hu => cl18 p15 p27 hu)
    let p29 := fun hu => cl269 p19 hu
    let p30 := of_not_ne (fun hu => cl50 p12 p29 hu)
    let p31 := fun hu => cl261 hu p30
    let p32 := of_not_ne (fun hu => cl38 p18 hu p31)
    let p33 := fun hu => cl251 hu p32
    let p34 := of_not_ne (fun hu => cl34 p6 p33 hu)
    cl210 p28 p34
  have cl469 : col 11 = 1 → col 36 = 0 → col 21 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl266 hu a0
    let p1 := fun hu => cl189 a3 hu
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl256 hu p2
    let p4 := fun hu => cl277 hu a1
    let p5 := fun hu => cl269 a0 hu
    let p6 := of_not_ne (fun hu => cl50 p4 p5 hu)
    let p7 := fun hu => cl261 hu p6
    let p8 := of_not_ne (fun hu => cl38 p3 hu p7)
    let p9 := fun hu => cl263 p8 hu
    let p10 := fun hu => cl192 a3 hu
    let p11 := of_not_ne (fun hu => cl82 hu p9 p10)
    let p12 := fun hu => cl169 hu p11
    let p13 := fun hu => cl253 hu a1
    let p14 := fun hu => cl251 hu p8
    let p15 := of_not_ne (fun hu => cl34 p13 p14 hu)
    let p16 := fun hu => cl165 hu p15
    let p17 := of_not_ne (fun hu => cl6 p12 hu p16)
    let p18 := fun hu => cl276 p6 hu
    let p19 := of_not_ne (fun hu => cl86 a2 hu p18)
    let p20 := fun hu => cl341 p19 hu
    let p21 := fun hu => cl445 a3 hu
    let p22 := of_not_ne (fun hu => cl150 hu p20 p21)
    let p23 := fun hu => cl355 hu p22
    let p24 := fun hu => cl195 a3 hu
    let p25 := of_not_ne (fun hu => cl102 p23 hu p24)
    cl173 p17 p25
  have cl470 : col 8 = 2 → col 1 ≠ 0 → col 9 ≠ 1 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl252 a0 hu
    let p1 := of_not_ne (fun hu => cl38 hu a2 p0)
    let p2 := fun hu => cl262 p1 hu
    let p3 := fun hu => cl165 hu a0
    let p4 := of_not_ne (fun hu => cl6 a1 hu p3)
    let p5 := fun hu => cl170 p4 hu
    cl82 p2 p5 a3
  have cl471 : col 21 ≠ 2 → col 9 = 0 → col 1 ≠ 0 → col 13 ≠ 2 → col 36 = 0 → col 21 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl349 hu a4
    let p1 := fun hu => cl259 a1 hu
    let p2 := fun hu => cl469 hu a4 a5 a6
    let p3 := of_not_ne (fun hu => cl86 a5 hu a0)
    let p4 := fun hu => cl275 hu p3
    let p5 := of_not_ne (fun hu => cl50 p1 p4 hu)
    let p6 := fun hu => cl270 hu p5
    let p7 := of_not_ne (fun hu => cl46 hu p2 p6)
    let p8 := fun hu => cl271 p7 hu
    let p9 := fun hu => cl186 a6 hu
    let p10 := fun hu => cl405 hu p9 p2 p8
    let p11 := fun hu => cl453 hu p10 a0 p2 p1 a3
    let p12 := fun hu => cl147 a4 hu
    let p13 := fun hu => cl16 hu a6
    cl463 a1 p0 p1 p8 p11 a2 a3 p12 p13
  have cl472 : col 9 = 0 → col 1 ≠ 0 → col 13 ≠ 2 → col 36 = 0 → col 21 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl349 hu a3
    let p1 := fun hu => cl259 a0 hu
    let p2 := of_not_ne (fun hu => cl471 hu a0 a1 a2 a3 a4 a5)
    let p3 := fun hu => cl336 p2 hu
    let p4 := of_not_ne (fun hu => cl94 p0 hu p3)
    let p5 := fun hu => cl347 p4 hu
    let p6 := fun hu => cl207 a5 hu
    let p7 := of_not_ne (fun hu => cl138 hu p5 p6)
    let p8 := fun hu => cl367 p7 hu
    let p9 := fun hu => cl445 a5 hu
    let p10 := of_not_ne (fun hu => cl150 p8 hu p9)
    let p11 := fun hu => cl284 hu p10
    let p12 := of_not_ne (fun hu => cl54 hu p11 a2)
    let p13 := fun hu => cl280 p12 hu
    let p14 := fun hu => cl211 hu p12
    let p15 := fun hu => cl147 a3 hu
    let p16 := fun hu => cl16 hu a5
    cl463 a0 p0 p1 p13 p14 a1 a2 p15 p16
  have cl473 : col 9 ≠ 0 → col 13 ≠ 2 → col 36 = 0 → col 21 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl469 hu a2 a3 a4
    let p1 := fun hu => cl349 hu a2
    let p2 := fun hu => cl277 hu a2
    let p3 := fun hu => cl189 a4 hu
    let p4 := fun hu => cl419 hu p2 p0 p3
    let p5 := of_not_ne (fun hu => cl38 a0 p4 hu)
    let p6 := fun hu => cl261 p5 hu
    let p7 := of_not_ne (fun hu => cl50 p2 hu p6)
    let p8 := fun hu => cl275 p7 hu
    let p9 := of_not_ne (fun hu => cl86 a3 p8 hu)
    let p10 := fun hu => cl336 p9 hu
    let p11 := of_not_ne (fun hu => cl94 p1 hu p10)
    let p12 := fun hu => cl347 p11 hu
    let p13 := fun hu => cl207 a4 hu
    let p14 := of_not_ne (fun hu => cl138 hu p12 p13)
    let p15 := fun hu => cl367 p14 hu
    let p16 := fun hu => cl445 a4 hu
    let p17 := of_not_ne (fun hu => cl150 p15 hu p16)
    let p18 := fun hu => cl284 hu p17
    let p19 := of_not_ne (fun hu => cl54 hu p18 a1)
    let p20 := fun hu => cl211 hu p19
    let p21 := fun hu => cl253 hu a2
    let p22 := fun hu => cl280 p19 hu
    let p23 := fun hu => cl364 hu a2
    cl467 p0 a0 p20 p21 p22 p2 a4 p23
  have cl474 : col 13 ≠ 2 → col 36 = 0 → col 21 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl186 a3 hu
    let p1 := fun hu => cl469 hu a1 a2 a3
    let p2 := fun hu => cl277 hu a1
    let p3 := fun hu => cl349 hu a1
    let p4 := of_not_ne (fun hu => cl473 hu a0 a1 a2 a3)
    let p5 := of_not_ne (fun hu => cl472 p4 hu a0 a1 a2 a3)
    let p6 := fun hu => cl166 p5 hu
    let p7 := of_not_ne (fun hu => cl54 p6 hu a0)
    let p8 := fun hu => cl284 p7 hu
    let p9 := fun hu => cl445 a3 hu
    let p10 := of_not_ne (fun hu => cl150 hu p8 p9)
    let p11 := fun hu => cl367 hu p10
    let p12 := fun hu => cl207 a3 hu
    let p13 := of_not_ne (fun hu => cl138 p11 hu p12)
    let p14 := fun hu => cl347 hu p13
    let p15 := of_not_ne (fun hu => cl94 p3 p14 hu)
    let p16 := fun hu => cl336 hu p15
    let p17 := of_not_ne (fun hu => cl86 a2 hu p16)
    let p18 := fun hu => cl275 hu p17
    let p19 := of_not_ne (fun hu => cl50 p2 p18 hu)
    let p20 := fun hu => cl270 hu p19
    let p21 := of_not_ne (fun hu => cl46 hu p1 p20)
    let p22 := fun hu => cl271 p21 hu
    let p23 := fun hu => cl405 hu p0 p1 p22
    let p24 := fun hu => cl281 p7 hu
    let p25 := fun hu => cl435 p24 hu p1 p2 p16
    let p26 := of_not_ne (fun hu => cl98 hu p23 p25)
    let p27 := fun hu => cl241 hu p26
    let p28 := fun hu => cl204 a3 hu
    let p29 := of_not_ne (fun hu => cl416 hu p28)
    let p30 := fun hu => cl249 hu p29
    let p31 := of_not_ne (fun hu => cl30 p27 hu p30)
    let p32 := fun hu => cl364 hu a1
    let p33 := fun hu => cl453 hu p23 p16 p1 p2 a0
    let p34 := fun hu => cl212 hu p7
    let p35 := of_not_ne (fun hu => cl18 p33 p34 hu)
    let p36 := fun hu => cl219 p35 hu
    let p37 := of_not_ne (fun hu => cl110 p32 hu p36)
    cl245 p31 p37
  have cl475 : col 36 = 0 → col 11 ≠ 1 → col 37 = 0 → col 12 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl340 hu a2
    let p1 := fun hu => cl349 hu a0
    let p2 := fun hu => cl367 hu a2
    let p3 := fun hu => cl207 a4 hu
    let p4 := of_not_ne (fun hu => cl138 p2 hu p3)
    let p5 := fun hu => cl347 hu p4
    let p6 := of_not_ne (fun hu => cl94 p1 p5 hu)
    let p7 := fun hu => cl336 hu p6
    let p8 := of_not_ne (fun hu => cl86 p0 hu p7)
    let p9 := fun hu => cl338 p8 hu
    let p10 := of_not_ne (fun hu => cl474 hu a0 p0 a4)
    let p11 := fun hu => cl282 p10 hu
    let p12 := of_not_ne (fun hu => cl130 hu p9 p11)
    let p13 := fun hu => cl271 hu p12
    let p14 := fun hu => cl275 hu p8
    let p15 := of_not_ne (fun hu => cl50 a3 p14 hu)
    let p16 := fun hu => cl270 hu p15
    cl46 p13 a1 p16
  have cl476 : col 21 ≠ 2 → col 36 ≠ 0 → col 11 ≠ 1 → col 21 ≠ 0 → col 8 ≠ 0 → col 1 ≠ 1 → col 12 ≠ 0 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl86 a3 hu a0)
    let p1 := fun hu => cl275 hu p0
    let p2 := of_not_ne (fun hu => cl50 a6 p1 hu)
    let p3 := fun hu => cl279 p2 hu
    let p4 := of_not_ne (fun hu => cl146 a1 hu p3)
    let p5 := fun hu => cl254 hu p4
    let p6 := of_not_ne (fun hu => cl34 a4 p5 hu)
    let p7 := fun hu => cl270 hu p2
    let p8 := of_not_ne (fun hu => cl46 hu a2 p7)
    let p9 := fun hu => cl271 p8 hu
    let p10 := fun hu => cl405 hu a7 a2 p9
    let p11 := fun hu => cl338 p0 hu
    let p12 := fun hu => cl435 p11 hu a2 a6 a0
    let p13 := of_not_ne (fun hu => cl98 hu p10 p12)
    let p14 := fun hu => cl214 hu p13
    let p15 := of_not_ne (fun hu => cl130 p9 p11 hu)
    let p16 := fun hu => cl282 hu p15
    cl413 p6 a5 p14 p16
  have cl477 : col 11 ≠ 1 → col 1 = 0 → col 12 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl172 a1 hu
    let p1 := fun hu => cl195 a3 hu
    let p2 := of_not_ne (fun hu => cl102 p0 hu p1)
    let p3 := fun hu => cl356 p2 hu
    let p4 := fun hu => cl445 a3 hu
    let p5 := of_not_ne (fun hu => cl150 hu p3 p4)
    let p6 := fun hu => cl367 hu p5
    let p7 := fun hu => cl207 a3 hu
    let p8 := of_not_ne (fun hu => cl138 p6 hu p7)
    let p9 := fun hu => cl347 hu p8
    let p10 := fun hu => cl475 hu a0 p5 a2 a3
    let p11 := fun hu => cl340 hu p5
    let p12 := fun hu => cl163 a1 hu
    let p13 := fun hu => cl7 a1 hu
    let p14 := fun hu => cl186 a3 hu
    let p15 := of_not_ne (fun hu => cl476 hu p10 a0 p11 p12 p13 a2 p14)
    let p16 := fun hu => cl336 p15 hu
    let p17 := of_not_ne (fun hu => cl94 hu p9 p16)
    let p18 := fun hu => cl178 hu p17
    let p19 := fun hu => cl177 hu a3
    let p20 := of_not_ne (fun hu => cl10 p18 hu p19)
    let p21 := fun hu => cl182 p20 hu
    let p22 := fun hu => cl276 hu p15
    let p23 := of_not_ne (fun hu => cl50 a2 hu p22)
    let p24 := fun hu => cl278 p23 hu
    let p25 := of_not_ne (fun hu => cl146 p10 p24 hu)
    let p26 := fun hu => cl366 hu p25
    let p27 := of_not_ne (fun hu => cl110 hu p21 p26)
    let p28 := fun hu => cl244 hu p27
    let p29 := fun hu => cl204 a3 hu
    let p30 := of_not_ne (fun hu => cl416 hu p29)
    let p31 := fun hu => cl249 hu p30
    let p32 := of_not_ne (fun hu => cl30 p28 hu p31)
    let p33 := fun hu => cl242 p32 hu
    let p34 := fun hu => cl217 hu p27
    let p35 := fun hu => cl255 hu p25
    let p36 := of_not_ne (fun hu => cl34 p12 hu p35)
    let p37 := fun hu => cl209 hu p36
    let p38 := of_not_ne (fun hu => cl18 p34 p37 hu)
    let p39 := fun hu => cl216 p38 hu
    let p40 := of_not_ne (fun hu => cl98 hu p33 p39)
    let p41 := fun hu => cl352 p40 hu
    let p42 := fun hu => cl166 a1 hu
    let p43 := fun hu => cl213 p38 hu
    let p44 := of_not_ne (fun hu => cl54 p42 hu p43)
    let p45 := fun hu => cl281 p44 hu
    let p46 := fun hu => cl339 p15 hu
    cl130 p41 p45 p46
  have cl478 : col 1 = 0 → col 12 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl477 hu a0 a1 a2)
    let p1 := fun hu => cl266 hu p0
    let p2 := fun hu => cl189 a2 hu
    let p3 := of_not_ne (fun hu => cl42 hu p1 p2)
    let p4 := fun hu => cl256 hu p3
    let p5 := fun hu => cl169 a0 hu
    let p6 := fun hu => cl192 a2 hu
    let p7 := of_not_ne (fun hu => cl82 p5 hu p6)
    let p8 := fun hu => cl263 hu p7
    let p9 := fun hu => cl269 p0 hu
    let p10 := of_not_ne (fun hu => cl50 a1 p9 hu)
    let p11 := fun hu => cl261 hu p10
    cl38 p4 p8 p11
  have cl479 : col 21 ≠ 0 → col 8 ≠ 1 → col 36 ≠ 2 → col 21 ≠ 2 → col 11 = 1 → col 1 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl236 hu a4
    let p1 := fun hu => cl186 a6 hu
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl238 p2 hu
    let p4 := of_not_ne (fun hu => cl86 a0 hu a3)
    let p5 := fun hu => cl341 p4 hu
    let p6 := fun hu => cl445 a6 hu
    let p7 := of_not_ne (fun hu => cl150 hu p5 p6)
    let p8 := fun hu => cl355 hu p7
    let p9 := fun hu => cl195 a6 hu
    let p10 := of_not_ne (fun hu => cl102 p8 hu p9)
    let p11 := fun hu => cl173 hu p10
    let p12 := of_not_ne (fun hu => cl6 a5 p11 hu)
    let p13 := fun hu => cl165 p12 hu
    let p14 := of_not_ne (fun hu => cl34 hu a1 p13)
    let p15 := fun hu => cl208 hu p14
    let p16 := fun hu => cl272 a4 hu
    let p17 := fun hu => cl168 p12 hu
    let p18 := fun hu => cl441 hu p15 p16 p17
    let p19 := of_not_ne (fun hu => cl98 p3 hu p18)
    let p20 := fun hu => cl242 hu p19
    let p21 := fun hu => cl204 a6 hu
    let p22 := of_not_ne (fun hu => cl416 hu p21)
    let p23 := fun hu => cl249 hu p22
    let p24 := of_not_ne (fun hu => cl30 hu p20 p23)
    let p25 := fun hu => cl469 a4 hu a0 a6
    let p26 := of_not_ne (fun hu => cl146 p25 hu a2)
    let p27 := fun hu => cl365 hu p26
    let p28 := fun hu => cl283 hu p7
    let p29 := of_not_ne (fun hu => cl54 p28 hu p17)
    let p30 := fun hu => cl212 hu p29
    let p31 := of_not_ne (fun hu => cl18 p15 p30 hu)
    let p32 := fun hu => cl219 p31 hu
    let p33 := of_not_ne (fun hu => cl110 hu p27 p32)
    cl244 p24 p33
  have cl480 : col 11 = 1 → col 12 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl236 hu a0
    let p1 := fun hu => cl186 a2 hu
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl238 p2 hu
    let p4 := fun hu => cl266 hu a0
    let p5 := fun hu => cl189 a2 hu
    let p6 := of_not_ne (fun hu => cl42 hu p4 p5)
    let p7 := fun hu => cl256 hu p6
    let p8 := fun hu => cl269 a0 hu
    let p9 := of_not_ne (fun hu => cl50 a1 p8 hu)
    let p10 := fun hu => cl261 hu p9
    let p11 := of_not_ne (fun hu => cl38 p7 hu p10)
    let p12 := fun hu => cl251 hu p11
    let p13 := fun hu => cl279 p9 hu
    let p14 := fun hu => cl276 p9 hu
    let p15 := fun hu => cl478 hu a1 a2
    let p16 := of_not_ne (fun hu => cl479 hu p12 p13 p14 a0 p15 a2)
    let p17 := fun hu => cl337 p16 hu
    let p18 := fun hu => cl272 a0 hu
    let p19 := of_not_ne (fun hu => cl130 p17 p18 hu)
    let p20 := fun hu => cl354 hu p19
    let p21 := of_not_ne (fun hu => cl98 p3 hu p20)
    let p22 := fun hu => cl242 hu p21
    let p23 := fun hu => cl204 a2 hu
    let p24 := of_not_ne (fun hu => cl416 hu p23)
    let p25 := fun hu => cl249 hu p24
    let p26 := of_not_ne (fun hu => cl30 hu p22 p25)
    let p27 := fun hu => cl244 p26 hu
    let p28 := fun hu => cl340 p16 hu
    let p29 := fun hu => cl445 a2 hu
    let p30 := of_not_ne (fun hu => cl150 p28 hu p29)
    let p31 := fun hu => cl284 hu p30
    let p32 := fun hu => cl282 hu p19
    let p33 := of_not_ne (fun hu => cl54 hu p31 p32)
    let p34 := fun hu => cl211 hu p33
    let p35 := fun hu => cl215 hu p21
    let p36 := of_not_ne (fun hu => cl18 p34 p35 hu)
    let p37 := fun hu => cl219 p36 hu
    let p38 := of_not_ne (fun hu => cl110 p27 hu p37)
    let p39 := of_not_ne (fun hu => cl468 p16 a2 p27 hu)
    cl365 p38 p39
  have cl481 : col 12 = 2 → col 12 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl480 hu a1 a2
    let p1 := fun hu => cl189 a2 hu
    let p2 := fun hu => cl419 hu a1 p0 p1
    let p3 := fun hu => cl261 hu a0
    let p4 := of_not_ne (fun hu => cl38 hu p2 p3)
    let p5 := fun hu => cl270 hu a0
    let p6 := of_not_ne (fun hu => cl46 hu p0 p5)
    let p7 := fun hu => cl271 p6 hu
    let p8 := fun hu => cl186 a2 hu
    let p9 := fun hu => cl405 hu p8 p0 p7
    let p10 := fun hu => cl276 a0 hu
    let p11 := fun hu => cl250 hu p4
    let p12 := fun hu => cl478 hu a1 a2
    let p13 := fun hu => cl466 hu p11 p12 p7 a1 a2
    let p14 := fun hu => cl453 hu p9 p10 p0 a1 p13
    let p15 := fun hu => cl192 a2 hu
    let p16 := fun hu => cl470 hu p12 p2 p15
    let p17 := of_not_ne (fun hu => cl34 p11 hu p16)
    let p18 := fun hu => cl254 p17 hu
    let p19 := fun hu => cl16 hu a2
    let p20 := of_not_ne (fun hu => cl463 p4 hu a1 p7 p14 p12 p13 p18 p19)
    let p21 := fun hu => cl279 a0 hu
    let p22 := of_not_ne (fun hu => cl146 hu p18 p21)
    cl349 p20 p22
  have cl482 : col 21 = 0 → col 36 ≠ 1 → col 3 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl177 hu a2
    let p1 := fun hu => cl334 a0 hu
    let p2 := fun hu => cl464 hu p0 p1 a1
    cl468 a0 a2 p2 a1
  have cl483 : col 13 ≠ 2 → col 23 ≠ 0 → col 12 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl177 hu a3
    let p1 := fun hu => cl481 hu a2 a3
    let p2 := of_not_ne (fun hu => cl50 a2 hu p1)
    let p3 := fun hu => cl278 p2 hu
    let p4 := fun hu => cl464 hu p0 a1 p3
    let p5 := fun hu => cl482 hu p3 a3
    let p6 := fun hu => cl474 a0 hu p5 a3
    let p7 := of_not_ne (fun hu => cl146 p6 p3 hu)
    let p8 := fun hu => cl366 hu p7
    let p9 := of_not_ne (fun hu => cl110 p4 hu p8)
    let p10 := fun hu => cl245 hu p9
    let p11 := fun hu => cl204 a3 hu
    let p12 := of_not_ne (fun hu => cl416 hu p11)
    let p13 := fun hu => cl249 hu p12
    let p14 := of_not_ne (fun hu => cl30 hu p10 p13)
    let p15 := fun hu => cl241 p14 hu
    let p16 := fun hu => cl186 a3 hu
    let p17 := fun hu => cl480 hu a2 a3
    let p18 := fun hu => cl275 p2 hu
    let p19 := of_not_ne (fun hu => cl86 p5 p18 hu)
    let p20 := fun hu => cl336 p19 hu
    let p21 := of_not_ne (fun hu => cl94 a1 hu p20)
    let p22 := fun hu => cl347 p21 hu
    let p23 := fun hu => cl207 a3 hu
    let p24 := of_not_ne (fun hu => cl138 hu p22 p23)
    let p25 := fun hu => cl367 p24 hu
    let p26 := fun hu => cl445 a3 hu
    let p27 := of_not_ne (fun hu => cl150 p25 hu p26)
    let p28 := fun hu => cl284 hu p27
    let p29 := of_not_ne (fun hu => cl54 hu p28 a0)
    let p30 := fun hu => cl280 p29 hu
    let p31 := fun hu => cl405 hu p16 p17 p30
    let p32 := fun hu => cl211 hu p29
    let p33 := fun hu => cl401 hu p32 p10 p8
    cl98 p15 p31 p33
  have cl484 : col 23 ≠ 0 → col 12 ≠ 0 → col 3 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl177 hu a2
    let p1 := fun hu => cl481 hu a1 a2
    let p2 := of_not_ne (fun hu => cl50 a1 hu p1)
    let p3 := fun hu => cl278 p2 hu
    let p4 := fun hu => cl464 hu p0 a0 p3
    let p5 := fun hu => cl478 hu a1 a2
    let p6 := of_not_ne (fun hu => cl483 hu a0 a1 a2)
    let p7 := fun hu => cl168 hu p6
    let p8 := of_not_ne (fun hu => cl6 p5 hu p7)
    let p9 := fun hu => cl164 p8 hu
    let p10 := fun hu => cl260 hu p2
    let p11 := fun hu => cl192 a2 hu
    let p12 := fun hu => cl470 hu p5 p10 p11
    let p13 := of_not_ne (fun hu => cl34 hu p9 p12)
    let p14 := fun hu => cl208 hu p13
    let p15 := fun hu => cl213 hu p6
    let p16 := of_not_ne (fun hu => cl18 p14 hu p15)
    let p17 := fun hu => cl218 p16 hu
    let p18 := fun hu => cl253 p13 hu
    let p19 := of_not_ne (fun hu => cl146 p18 p3 hu)
    let p20 := fun hu => cl366 hu p19
    cl110 p4 p17 p20
  have cl485 : col 12 ≠ 0 → col 3 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl484 hu a0 a1)
    let p1 := fun hu => cl178 hu p0
    let p2 := fun hu => cl177 hu a1
    let p3 := of_not_ne (fun hu => cl10 p1 hu p2)
    let p4 := fun hu => cl182 p3 hu
    let p5 := fun hu => cl349 p0 hu
    let p6 := fun hu => cl481 hu a0 a1
    let p7 := of_not_ne (fun hu => cl50 a0 hu p6)
    let p8 := fun hu => cl278 p7 hu
    let p9 := of_not_ne (fun hu => cl146 p5 p8 hu)
    let p10 := fun hu => cl366 hu p9
    let p11 := of_not_ne (fun hu => cl110 hu p4 p10)
    let p12 := fun hu => cl244 hu p11
    let p13 := fun hu => cl204 a1 hu
    let p14 := of_not_ne (fun hu => cl416 hu p13)
    let p15 := fun hu => cl249 hu p14
    let p16 := of_not_ne (fun hu => cl30 p12 hu p15)
    let p17 := fun hu => cl242 p16 hu
    let p18 := fun hu => cl217 hu p11
    let p19 := fun hu => cl346 p0 hu
    let p20 := fun hu => cl207 a1 hu
    let p21 := of_not_ne (fun hu => cl138 p19 hu p20)
    let p22 := fun hu => cl368 p21 hu
    let p23 := fun hu => cl445 a1 hu
    let p24 := of_not_ne (fun hu => cl150 hu p22 p23)
    let p25 := fun hu => cl283 hu p24
    let p26 := fun hu => cl478 hu a0 a1
    let p27 := fun hu => cl355 hu p24
    let p28 := fun hu => cl195 a1 hu
    let p29 := of_not_ne (fun hu => cl102 p27 hu p28)
    let p30 := fun hu => cl173 hu p29
    let p31 := of_not_ne (fun hu => cl6 p26 p30 hu)
    let p32 := fun hu => cl168 p31 hu
    let p33 := of_not_ne (fun hu => cl54 p25 hu p32)
    let p34 := fun hu => cl281 p33 hu
    let p35 := fun hu => cl441 hu p18 p34 p32
    let p36 := of_not_ne (fun hu => cl98 hu p17 p35)
    let p37 := fun hu => cl334 hu p0
    let p38 := fun hu => cl275 p7 hu
    let p39 := of_not_ne (fun hu => cl86 p37 p38 hu)
    let p40 := fun hu => cl339 p39 hu
    let p41 := of_not_ne (fun hu => cl130 hu p34 p40)
    cl352 p36 p41
  have cl486 : col 13 ≠ 2 → col 24 ≠ 1 → col 13 ≠ 0 → col 4 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl54 a2 hu a0)
    let p1 := fun hu => cl281 p0 hu
    let p2 := fun hu => cl441 hu a3 p1 a0
    let p3 := of_not_ne (fun hu => cl98 hu a1 p2)
    let p4 := of_not_ne (fun hu => cl130 hu p1 a4)
    cl352 p3 p4
  have cl487 : col 23 = 0 → col 36 = 2 → col 3 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl346 a0 hu
    let p1 := fun hu => cl207 a2 hu
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := fun hu => cl368 p2 hu
    let p4 := fun hu => cl408 a1 hu
    let p5 := of_not_ne (fun hu => cl150 hu p3 p4)
    let p6 := fun hu => cl355 hu p5
    let p7 := fun hu => cl195 a2 hu
    let p8 := of_not_ne (fun hu => cl102 p6 hu p7)
    let p9 := fun hu => cl173 hu p8
    let p10 := fun hu => cl178 hu a0
    let p11 := fun hu => cl177 hu a2
    let p12 := of_not_ne (fun hu => cl10 p10 hu p11)
    let p13 := fun hu => cl182 p12 hu
    let p14 := fun hu => cl366 hu a1
    let p15 := of_not_ne (fun hu => cl110 hu p13 p14)
    let p16 := fun hu => cl244 hu p15
    let p17 := fun hu => cl204 a2 hu
    let p18 := of_not_ne (fun hu => cl416 hu p17)
    let p19 := fun hu => cl249 hu p18
    let p20 := of_not_ne (fun hu => cl30 p16 hu p19)
    let p21 := fun hu => cl242 p20 hu
    let p22 := fun hu => cl283 hu p5
    let p23 := fun hu => cl217 hu p15
    let p24 := of_not_ne (fun hu => cl485 hu a2)
    let p25 := fun hu => cl268 hu p24
    let p26 := fun hu => cl259 hu p24
    let p27 := fun hu => cl17 hu a2
    let p28 := fun hu => cl395 hu p25 p26 p10 p27 a1 p7
    let p29 := of_not_ne (fun hu => cl486 hu p21 p22 p23 p28)
    let p30 := fun hu => cl168 hu p29
    let p31 := of_not_ne (fun hu => cl6 hu p9 p30)
    let p32 := fun hu => cl163 p31 hu
    let p33 := fun hu => cl213 hu p29
    let p34 := of_not_ne (fun hu => cl18 p23 hu p33)
    let p35 := fun hu => cl209 p34 hu
    let p36 := fun hu => cl255 hu a1
    cl34 p32 p35 p36
  have cl488 : col 13 = 2 → col 1 ≠ 0 → col 4 ≠ 1 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl213 hu a0
    let p1 := of_not_ne (fun hu => cl18 hu a2 p0)
    let p2 := fun hu => cl208 p1 hu
    let p3 := fun hu => cl168 hu a0
    let p4 := of_not_ne (fun hu => cl6 a1 hu p3)
    let p5 := fun hu => cl164 p4 hu
    cl34 p2 p5 a3
  have cl489 : col 36 ≠ 1 → col 3 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl177 hu a1
    let p1 := of_not_ne (fun hu => cl485 hu a1)
    let p2 := fun hu => cl277 p1 hu
    let p3 := of_not_ne (fun hu => cl146 p2 a0 hu)
    let p4 := fun hu => cl487 hu p3 a1
    let p5 := fun hu => cl464 hu p0 p4 a0
    let p6 := fun hu => cl366 hu p3
    let p7 := of_not_ne (fun hu => cl110 p5 hu p6)
    let p8 := fun hu => cl245 hu p7
    let p9 := fun hu => cl204 a1 hu
    let p10 := of_not_ne (fun hu => cl416 hu p9)
    let p11 := fun hu => cl249 hu p10
    let p12 := of_not_ne (fun hu => cl30 hu p8 p11)
    let p13 := fun hu => cl241 p12 hu
    let p14 := fun hu => cl351 hu p3
    let p15 := of_not_ne (fun hu => cl94 p4 hu p14)
    let p16 := fun hu => cl347 p15 hu
    let p17 := fun hu => cl207 a1 hu
    let p18 := of_not_ne (fun hu => cl138 hu p16 p17)
    let p19 := fun hu => cl367 p18 hu
    let p20 := fun hu => cl445 a1 hu
    let p21 := of_not_ne (fun hu => cl150 p19 hu p20)
    let p22 := fun hu => cl284 hu p21
    let p23 := fun hu => cl356 hu p21
    let p24 := fun hu => cl195 a1 hu
    let p25 := of_not_ne (fun hu => cl102 hu p23 p24)
    let p26 := fun hu => cl172 hu p25
    let p27 := fun hu => cl218 hu p7
    let p28 := fun hu => cl255 hu p3
    let p29 := fun hu => cl488 hu p26 p27 p28
    let p30 := of_not_ne (fun hu => cl54 hu p22 p29)
    let p31 := fun hu => cl211 hu p30
    let p32 := fun hu => cl401 hu p31 p8 p6
    let p33 := of_not_ne (fun hu => cl98 p13 hu p32)
    let p34 := fun hu => cl280 p30 hu
    let p35 := fun hu => cl482 hu a0 a1
    let p36 := fun hu => cl335 hu p15
    let p37 := of_not_ne (fun hu => cl86 p35 p36 hu)
    let p38 := fun hu => cl339 p37 hu
    let p39 := of_not_ne (fun hu => cl130 p34 hu p38)
    cl353 p33 p39
  have cl490 : col 37 = 1 → col 3 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl485 hu a1)
    let p1 := fun hu => cl274 p0 hu
    let p2 := fun hu => cl341 hu a0
    let p3 := of_not_ne (fun hu => cl86 p1 p2 hu)
    let p4 := fun hu => cl368 hu a0
    let p5 := fun hu => cl207 a1 hu
    let p6 := of_not_ne (fun hu => cl138 hu p4 p5)
    let p7 := fun hu => cl346 hu p6
    let p8 := of_not_ne (fun hu => cl489 hu a1)
    let p9 := fun hu => cl350 hu p8
    let p10 := of_not_ne (fun hu => cl94 p7 p9 hu)
    cl336 p3 p10
  have cl491 : col 4 ≠ 0 → col 13 ≠ 2 → col 3 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl485 hu a2)
    let p1 := fun hu => cl274 p0 hu
    let p2 := of_not_ne (fun hu => cl489 hu a2)
    let p3 := fun hu => cl254 hu p2
    let p4 := fun hu => cl149 p2 hu
    let p5 := fun hu => cl365 hu p2
    let p6 := fun hu => cl490 hu a2
    let p7 := fun hu => cl445 a2 hu
    let p8 := of_not_ne (fun hu => cl150 hu p6 p7)
    let p9 := fun hu => cl283 hu p8
    let p10 := of_not_ne (fun hu => cl54 p9 hu a1)
    let p11 := fun hu => cl212 hu p10
    let p12 := of_not_ne (fun hu => cl18 a0 p11 hu)
    let p13 := fun hu => cl219 p12 hu
    let p14 := of_not_ne (fun hu => cl110 hu p5 p13)
    let p15 := fun hu => cl244 hu p14
    let p16 := fun hu => cl204 a2 hu
    let p17 := of_not_ne (fun hu => cl416 hu p16)
    let p18 := fun hu => cl249 hu p17
    let p19 := of_not_ne (fun hu => cl30 p15 hu p18)
    let p20 := fun hu => cl242 p19 hu
    let p21 := of_not_ne (fun hu => cl486 a1 p20 p9 a0 hu)
    let p22 := fun hu => cl339 hu p21
    let p23 := fun hu => cl132 hu p21
    let p24 := of_not_ne (fun hu => cl415 p0 hu p23 p22)
    let p25 := fun hu => cl167 hu p10
    let p26 := fun hu => cl413 hu p25 a0 a1
    let p27 := of_not_ne (fun hu => cl34 hu p3 p26)
    let p28 := fun hu => cl163 hu p27
    cl479 p1 p3 p4 p22 p24 p28 a2
  have cl492 : col 13 ≠ 2 → col 3 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl491 hu a0 a1)
    let p1 := fun hu => cl211 p0 hu
    let p2 := of_not_ne (fun hu => cl54 p1 hu a0)
    let p3 := fun hu => cl167 hu p2
    let p4 := fun hu => cl208 p0 hu
    let p5 := of_not_ne (fun hu => cl489 hu a1)
    let p6 := fun hu => cl254 hu p5
    let p7 := of_not_ne (fun hu => cl34 p4 p6 hu)
    let p8 := fun hu => cl165 hu p7
    let p9 := of_not_ne (fun hu => cl6 hu p3 p8)
    let p10 := fun hu => cl169 p9 hu
    let p11 := of_not_ne (fun hu => cl485 hu a1)
    let p12 := fun hu => cl259 hu p11
    let p13 := fun hu => cl252 p7 hu
    let p14 := of_not_ne (fun hu => cl38 p12 hu p13)
    let p15 := fun hu => cl263 p14 hu
    let p16 := fun hu => cl192 a1 hu
    cl82 p10 p15 p16
  have cl493 : col 3 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl485 hu a0)
    let p1 := fun hu => cl259 hu p0
    let p2 := fun hu => cl490 hu a0
    let p3 := fun hu => cl445 a0 hu
    let p4 := of_not_ne (fun hu => cl150 hu p2 p3)
    let p5 := fun hu => cl355 hu p4
    let p6 := fun hu => cl195 a0 hu
    let p7 := of_not_ne (fun hu => cl102 p5 hu p6)
    let p8 := fun hu => cl173 hu p7
    let p9 := of_not_ne (fun hu => cl492 hu a0)
    let p10 := fun hu => cl168 hu p9
    let p11 := of_not_ne (fun hu => cl6 hu p8 p10)
    let p12 := fun hu => cl169 p11 hu
    let p13 := fun hu => cl192 a0 hu
    let p14 := of_not_ne (fun hu => cl82 p12 hu p13)
    let p15 := fun hu => cl263 hu p14
    let p16 := fun hu => cl163 p11 hu
    let p17 := of_not_ne (fun hu => cl489 hu a0)
    let p18 := fun hu => cl254 hu p17
    let p19 := of_not_ne (fun hu => cl34 p16 p18 hu)
    let p20 := fun hu => cl252 p19 hu
    cl38 p1 p15 p20
  have cl494 : col 3 = 0 → col 6 ≠ 2 → col 11 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl184 a0 hu
    let p1 := of_not_ne (fun hu => cl26 p0 hu a1)
    let p2 := fun hu => cl236 p1 hu
    let p3 := fun hu => cl187 a0 hu
    let p4 := of_not_ne (fun hu => cl42 p3 a3 hu)
    let p5 := fun hu => cl267 p4 hu
    cl46 a2 p2 p5
  have cl495 : col 3 = 1 → col 2 ≠ 2 → col 21 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl176 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a1)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl335 a2 hu
    let p4 := of_not_ne (fun hu => cl94 p2 p3 hu)
    let p5 := fun hu => cl341 a2 hu
    let p6 := fun hu => cl446 hu
    let p7 := of_not_ne (fun hu => cl150 hu p5 p6)
    let p8 := fun hu => cl367 hu p7
    let p9 := fun hu => cl206 a0 hu
    let p10 := of_not_ne (fun hu => cl138 p8 p9 hu)
    cl348 p4 p10
  have cl496 : col 27 = 2 → col 11 ≠ 0 → col 21 = 1 → col 10 ≠ 1 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl183 hu a0
    let p1 := fun hu => cl495 hu p0 a2
    let p2 := fun hu => cl493 hu
    let p3 := of_not_ne (fun hu => cl14 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl494 p3 hu a1 a3)
    let p5 := fun hu => cl240 p4 hu
    let p6 := of_not_ne (fun hu => cl98 a4 hu p5)
    let p7 := fun hu => cl242 hu p6
    let p8 := fun hu => cl246 hu a0
    let p9 := of_not_ne (fun hu => cl30 hu p7 p8)
    let p10 := fun hu => cl247 p9 hu
    let p11 := fun hu => cl199 p3 hu
    let p12 := fun hu => cl392 hu
    let p13 := of_not_ne (fun hu => cl122 p11 hu p12)
    let p14 := fun hu => cl359 hu p13
    let p15 := fun hu => cl425 hu p3
    let p16 := of_not_ne (fun hu => cl106 hu p14 p15)
    let p17 := fun hu => cl325 hu p16
    let p18 := fun hu => cl384 hu
    let p19 := of_not_ne (fun hu => cl78 p17 hu p18)
    let p20 := fun hu => cl329 p19 hu
    let p21 := fun hu => cl295 hu p16
    let p22 := fun hu => cl196 p3 hu
    let p23 := fun hu => cl391 hu
    let p24 := of_not_ne (fun hu => cl118 p22 hu p23)
    let p25 := fun hu => cl302 hu p24
    let p26 := of_not_ne (fun hu => cl62 p21 p25 hu)
    let p27 := fun hu => cl300 p26 hu
    cl114 p10 p20 p27
  have cl497 : col 21 = 1 → col 10 ≠ 1 → col 36 ≠ 2 → col 4 = 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl338 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu p0 a4)
    let p2 := fun hu => cl271 hu p1
    let p3 := fun hu => cl214 a3 hu
    let p4 := fun hu => cl496 hu p2 a0 a1 p3
    let p5 := fun hu => cl217 a3 hu
    let p6 := of_not_ne (fun hu => cl110 p5 hu p4)
    let p7 := fun hu => cl365 p6 hu
    let p8 := of_not_ne (fun hu => cl146 hu p7 a2)
    let p9 := fun hu => cl277 hu p8
    let p10 := fun hu => cl448 a0 p4 p7 hu p9
    let p11 := fun hu => cl493 hu
    let p12 := of_not_ne (fun hu => cl14 p10 hu p11)
    let p13 := fun hu => cl349 hu p8
    let p14 := fun hu => cl335 a0 hu
    let p15 := of_not_ne (fun hu => cl94 p13 p14 hu)
    let p16 := fun hu => cl180 hu p15
    cl495 p12 p16 a0
  have cl498 : col 21 = 2 → col 9 = 1 → col 36 ≠ 2 → col 4 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl214 a3 hu
    let p1 := fun hu => cl260 a1 hu
    let p2 := fun hu => cl276 hu a0
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl277 p3 hu
    let p5 := of_not_ne (fun hu => cl146 p4 hu a2)
    let p6 := fun hu => cl350 hu p5
    let p7 := fun hu => cl336 a0 hu
    let p8 := of_not_ne (fun hu => cl94 hu p6 p7)
    let p9 := fun hu => cl178 hu p8
    let p10 := fun hu => cl217 a3 hu
    let p11 := fun hu => cl365 hu p5
    let p12 := of_not_ne (fun hu => cl110 p10 p11 hu)
    let p13 := fun hu => cl183 hu p12
    let p14 := of_not_ne (fun hu => cl10 p9 hu p13)
    let p15 := fun hu => cl176 p14 hu
    let p16 := fun hu => cl493 hu
    let p17 := of_not_ne (fun hu => cl14 hu p15 p16)
    let p18 := fun hu => cl268 hu p3
    let p19 := fun hu => cl257 a1 hu
    let p20 := of_not_ne (fun hu => cl494 p17 hu p18 p19)
    let p21 := fun hu => cl240 p20 hu
    let p22 := of_not_ne (fun hu => cl98 p0 hu p21)
    let p23 := fun hu => cl242 hu p22
    let p24 := fun hu => cl246 hu p12
    let p25 := of_not_ne (fun hu => cl30 hu p23 p24)
    let p26 := fun hu => cl247 p25 hu
    let p27 := fun hu => cl199 p17 hu
    let p28 := fun hu => cl392 hu
    let p29 := of_not_ne (fun hu => cl122 p27 hu p28)
    let p30 := fun hu => cl359 hu p29
    let p31 := fun hu => cl425 hu p17
    let p32 := of_not_ne (fun hu => cl106 hu p30 p31)
    let p33 := fun hu => cl325 hu p32
    let p34 := fun hu => cl384 hu
    let p35 := of_not_ne (fun hu => cl78 p33 hu p34)
    let p36 := fun hu => cl329 p35 hu
    let p37 := fun hu => cl295 hu p32
    let p38 := fun hu => cl196 p17 hu
    let p39 := fun hu => cl391 hu
    let p40 := of_not_ne (fun hu => cl118 p38 hu p39)
    let p41 := fun hu => cl302 hu p40
    let p42 := of_not_ne (fun hu => cl62 p37 p41 hu)
    let p43 := fun hu => cl300 p42 hu
    cl114 p26 p36 p43
  have cl499 : col 9 = 1 → col 36 ≠ 2 → col 4 = 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl217 a2 hu
    let p1 := fun hu => cl257 a0 hu
    let p2 := fun hu => cl497 hu p1 a1 a2 a3
    let p3 := fun hu => cl498 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => cl86 hu p2 p3)
    let p5 := fun hu => cl337 p4 hu
    let p6 := of_not_ne (fun hu => cl130 p5 hu a3)
    let p7 := fun hu => cl272 hu p6
    let p8 := fun hu => cl274 hu p4
    let p9 := fun hu => cl260 a0 hu
    let p10 := of_not_ne (fun hu => cl50 p8 p9 hu)
    let p11 := fun hu => cl270 hu p10
    let p12 := of_not_ne (fun hu => cl46 hu p7 p11)
    let p13 := fun hu => cl235 hu p12
    let p14 := fun hu => cl214 a2 hu
    let p15 := fun hu => cl353 hu p6
    let p16 := of_not_ne (fun hu => cl98 p14 p15 hu)
    let p17 := fun hu => cl240 hu p16
    let p18 := of_not_ne (fun hu => cl26 p13 hu p17)
    let p19 := fun hu => cl185 hu p18
    let p20 := fun hu => cl493 hu
    let p21 := of_not_ne (fun hu => cl14 hu p19 p20)
    let p22 := fun hu => cl175 hu p21
    let p23 := fun hu => cl340 p4 hu
    let p24 := fun hu => cl446 hu
    let p25 := of_not_ne (fun hu => cl150 p23 hu p24)
    let p26 := fun hu => cl205 p21 hu
    let p27 := of_not_ne (fun hu => cl454 p25 hu p3 p26)
    let p28 := fun hu => cl179 hu p27
    let p29 := of_not_ne (fun hu => cl10 p22 p28 hu)
    let p30 := fun hu => cl183 p29 hu
    let p31 := of_not_ne (fun hu => cl110 p0 hu p30)
    let p32 := fun hu => cl245 hu p31
    let p33 := fun hu => cl243 hu p16
    let p34 := of_not_ne (fun hu => cl30 hu p32 p33)
    let p35 := fun hu => cl199 p21 hu
    let p36 := fun hu => cl392 hu
    let p37 := of_not_ne (fun hu => cl122 p35 hu p36)
    let p38 := fun hu => cl359 hu p37
    let p39 := fun hu => cl425 hu p21
    let p40 := of_not_ne (fun hu => cl106 hu p38 p39)
    let p41 := fun hu => cl325 hu p40
    let p42 := fun hu => cl384 hu
    let p43 := of_not_ne (fun hu => cl78 p41 hu p42)
    let p44 := fun hu => cl329 p43 hu
    let p45 := fun hu => cl295 hu p40
    let p46 := fun hu => cl196 p21 hu
    let p47 := fun hu => cl391 hu
    let p48 := of_not_ne (fun hu => cl118 p46 hu p47)
    let p49 := fun hu => cl302 hu p48
    let p50 := of_not_ne (fun hu => cl62 p45 p49 hu)
    let p51 := fun hu => cl300 p50 hu
    let p52 := of_not_ne (fun hu => cl114 hu p44 p51)
    cl247 p34 p52
  have cl500 : col 21 = 0 → col 3 = 0 → col 4 = 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl199 a1 hu
    let p1 := fun hu => cl392 hu
    let p2 := of_not_ne (fun hu => cl122 p0 hu p1)
    let p3 := fun hu => cl359 hu p2
    let p4 := fun hu => cl425 hu a1
    let p5 := of_not_ne (fun hu => cl106 hu p3 p4)
    let p6 := fun hu => cl325 hu p5
    let p7 := fun hu => cl384 hu
    let p8 := of_not_ne (fun hu => cl78 p6 hu p7)
    let p9 := fun hu => cl329 p8 hu
    let p10 := fun hu => cl295 hu p5
    let p11 := fun hu => cl196 a1 hu
    let p12 := fun hu => cl391 hu
    let p13 := of_not_ne (fun hu => cl118 p11 hu p12)
    let p14 := fun hu => cl302 hu p13
    let p15 := of_not_ne (fun hu => cl62 p10 p14 hu)
    let p16 := fun hu => cl300 p15 hu
    let p17 := of_not_ne (fun hu => cl114 hu p9 p16)
    let p18 := fun hu => cl247 hu p17
    let p19 := fun hu => cl217 a2 hu
    let p20 := fun hu => cl175 hu a1
    let p21 := fun hu => cl340 a0 hu
    let p22 := fun hu => cl432 a1 hu
    let p23 := of_not_ne (fun hu => cl150 p21 hu p22)
    let p24 := fun hu => cl88 a0 hu
    let p25 := fun hu => cl205 a1 hu
    let p26 := of_not_ne (fun hu => cl454 p23 hu p24 p25)
    let p27 := fun hu => cl179 hu p26
    let p28 := of_not_ne (fun hu => cl10 p20 p27 hu)
    let p29 := fun hu => cl183 p28 hu
    let p30 := of_not_ne (fun hu => cl110 p19 hu p29)
    let p31 := fun hu => cl245 hu p30
    let p32 := fun hu => cl214 a2 hu
    let p33 := fun hu => cl337 a0 hu
    let p34 := of_not_ne (fun hu => cl130 p33 hu a3)
    let p35 := fun hu => cl353 hu p34
    let p36 := of_not_ne (fun hu => cl98 p32 p35 hu)
    let p37 := fun hu => cl243 hu p36
    cl30 p18 p31 p37
  have cl501 : col 21 = 1 → col 8 = 2 → col 4 = 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl338 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu p0 a3)
    let p2 := fun hu => cl271 hu p1
    let p3 := fun hu => cl255 a1 hu
    let p4 := of_not_ne (fun hu => cl497 a0 hu p3 a2 a3)
    let p5 := fun hu => cl266 p4 hu
    let p6 := of_not_ne (fun hu => cl46 p2 p5 hu)
    let p7 := fun hu => cl499 hu p3 a2 a3
    let p8 := fun hu => cl252 a1 hu
    let p9 := of_not_ne (fun hu => cl38 hu p7 p8)
    let p10 := fun hu => cl259 p9 hu
    let p11 := fun hu => cl275 hu a0
    let p12 := of_not_ne (fun hu => cl50 p10 p11 hu)
    cl270 p6 p12
  have cl502 : col 3 = 0 → col 8 = 2 → col 4 = 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl217 a2 hu
    let p1 := fun hu => cl199 a0 hu
    let p2 := fun hu => cl392 hu
    let p3 := of_not_ne (fun hu => cl122 p1 hu p2)
    let p4 := fun hu => cl359 hu p3
    let p5 := fun hu => cl425 hu a0
    let p6 := of_not_ne (fun hu => cl106 hu p4 p5)
    let p7 := fun hu => cl325 hu p6
    let p8 := fun hu => cl384 hu
    let p9 := of_not_ne (fun hu => cl78 p7 hu p8)
    let p10 := fun hu => cl329 p9 hu
    let p11 := fun hu => cl295 hu p6
    let p12 := fun hu => cl196 a0 hu
    let p13 := fun hu => cl391 hu
    let p14 := of_not_ne (fun hu => cl118 p12 hu p13)
    let p15 := fun hu => cl302 hu p14
    let p16 := of_not_ne (fun hu => cl62 p11 p15 hu)
    let p17 := fun hu => cl300 p16 hu
    let p18 := of_not_ne (fun hu => cl114 hu p10 p17)
    let p19 := fun hu => cl247 hu p18
    let p20 := fun hu => cl214 a2 hu
    let p21 := fun hu => cl255 a1 hu
    let p22 := fun hu => cl499 hu p21 a2 a3
    let p23 := fun hu => cl252 a1 hu
    let p24 := of_not_ne (fun hu => cl38 hu p22 p23)
    let p25 := fun hu => cl259 p24 hu
    let p26 := fun hu => cl500 hu a0 a2 a3
    let p27 := fun hu => cl501 hu a1 a2 a3
    let p28 := of_not_ne (fun hu => cl86 p26 p27 hu)
    let p29 := fun hu => cl276 hu p28
    let p30 := of_not_ne (fun hu => cl50 p25 hu p29)
    let p31 := fun hu => cl278 p30 hu
    let p32 := fun hu => cl269 hu p30
    let p33 := of_not_ne (fun hu => cl451 p31 p0 p20 p26 hu a0 p32 p25)
    let p34 := fun hu => cl353 hu p33
    let p35 := of_not_ne (fun hu => cl98 p20 p34 hu)
    let p36 := fun hu => cl243 hu p35
    let p37 := of_not_ne (fun hu => cl30 p19 hu p36)
    let p38 := fun hu => cl245 p37 hu
    let p39 := fun hu => cl175 hu a0
    let p40 := of_not_ne (fun hu => cl146 hu p31 p21)
    let p41 := fun hu => cl349 hu p40
    let p42 := fun hu => cl336 p28 hu
    let p43 := of_not_ne (fun hu => cl94 p41 hu p42)
    let p44 := fun hu => cl179 hu p43
    let p45 := of_not_ne (fun hu => cl10 p39 p44 hu)
    let p46 := fun hu => cl183 p45 hu
    cl110 p0 p38 p46
  have cl503 : col 11 = 0 → col 6 ≠ 1 → col 24 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl271 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a3)
    let p2 := fun hu => cl353 hu p1
    let p3 := fun hu => cl235 hu a0
    let p4 := of_not_ne (fun hu => cl26 p3 a1 hu)
    let p5 := fun hu => cl240 p4 hu
    cl98 a2 p2 p5
  have cl504 : col 8 = 2 → col 4 = 0 → col 32 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl502 hu a0 a1 a2
    let p1 := fun hu => cl493 hu
    let p2 := of_not_ne (fun hu => cl14 p0 hu p1)
    let p3 := fun hu => cl185 p2 hu
    let p4 := fun hu => cl214 a1 hu
    let p5 := fun hu => cl503 hu p3 p4 a2
    let p6 := fun hu => cl255 a0 hu
    let p7 := fun hu => cl499 hu p6 a1 a2
    let p8 := fun hu => cl252 a0 hu
    let p9 := of_not_ne (fun hu => cl38 hu p7 p8)
    let p10 := fun hu => cl256 p9 hu
    let p11 := fun hu => cl188 p2 hu
    let p12 := of_not_ne (fun hu => cl42 p10 p11 hu)
    let p13 := fun hu => cl267 p12 hu
    let p14 := of_not_ne (fun hu => cl46 p5 hu p13)
    let p15 := fun hu => cl272 p14 hu
    let p16 := of_not_ne (fun hu => cl130 hu p15 a2)
    let p17 := fun hu => cl337 hu p16
    let p18 := fun hu => cl501 hu a0 a1 a2
    let p19 := fun hu => cl259 p9 hu
    let p20 := fun hu => cl269 p14 hu
    let p21 := of_not_ne (fun hu => cl50 p19 p20 hu)
    let p22 := fun hu => cl276 p21 hu
    cl86 p17 p18 p22
  have cl505 : col 12 = 2 → col 10 ≠ 1 → col 21 ≠ 0 → col 4 = 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl279 a0 hu
    let p1 := fun hu => cl497 hu a1 p0 a3 a4
    let p2 := fun hu => cl276 a0 hu
    cl86 a2 p1 p2
  have cl506 : col 11 = 1 → col 21 ≠ 0 → col 20 ≠ 0 → col 4 = 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl266 hu a0
    let p1 := fun hu => cl269 a0 hu
    let p2 := fun hu => cl505 hu p0 a1 a3 a4
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl259 hu p3
    let p5 := fun hu => cl208 a3 hu
    let p6 := fun hu => cl504 hu a3 a4
    let p7 := of_not_ne (fun hu => cl34 p5 hu p6)
    let p8 := fun hu => cl251 p7 hu
    let p9 := of_not_ne (fun hu => cl38 p4 p8 hu)
    let p10 := fun hu => cl258 p9 hu
    let p11 := of_not_ne (fun hu => cl42 hu p0 p10)
    let p12 := fun hu => cl187 hu p11
    let p13 := fun hu => cl264 p9 hu
    let p14 := of_not_ne (fun hu => cl82 a2 hu p13)
    let p15 := fun hu => cl191 hu p14
    let p16 := fun hu => cl493 hu
    cl14 p12 p15 p16
  have cl507 : col 12 = 0 → col 6 ≠ 2 → col 20 ≠ 0 → col 36 ≠ 1 → col 9 ≠ 1 → col 27 ≠ 0 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl277 a0 hu
    let p1 := of_not_ne (fun hu => cl146 p0 a3 hu)
    let p2 := fun hu => cl366 hu p1
    let p3 := of_not_ne (fun hu => cl110 a5 hu p2)
    let p4 := fun hu => cl245 hu p3
    let p5 := fun hu => cl259 hu a0
    let p6 := of_not_ne (fun hu => cl38 p5 a4 hu)
    let p7 := fun hu => cl264 p6 hu
    let p8 := of_not_ne (fun hu => cl82 a2 hu p7)
    let p9 := fun hu => cl191 hu p8
    let p10 := fun hu => cl489 a3 hu
    let p11 := of_not_ne (fun hu => cl14 hu p9 p10)
    let p12 := fun hu => cl184 p11 hu
    let p13 := of_not_ne (fun hu => cl26 p12 hu a1)
    let p14 := fun hu => cl239 p13 hu
    let p15 := of_not_ne (fun hu => cl98 a6 p14 hu)
    let p16 := fun hu => cl243 hu p15
    let p17 := of_not_ne (fun hu => cl30 hu p4 p16)
    let p18 := fun hu => cl247 p17 hu
    let p19 := fun hu => cl199 p11 hu
    let p20 := fun hu => cl392 hu
    let p21 := of_not_ne (fun hu => cl122 p19 hu p20)
    let p22 := fun hu => cl359 hu p21
    let p23 := fun hu => cl425 hu p11
    let p24 := of_not_ne (fun hu => cl106 hu p22 p23)
    let p25 := fun hu => cl325 hu p24
    let p26 := fun hu => cl384 hu
    let p27 := of_not_ne (fun hu => cl78 p25 hu p26)
    let p28 := fun hu => cl329 p27 hu
    let p29 := fun hu => cl295 hu p24
    let p30 := fun hu => cl196 p11 hu
    let p31 := fun hu => cl391 hu
    let p32 := of_not_ne (fun hu => cl118 p30 hu p31)
    let p33 := fun hu => cl302 hu p32
    let p34 := of_not_ne (fun hu => cl62 p29 p33 hu)
    let p35 := fun hu => cl300 p34 hu
    cl114 p18 p28 p35
  have cl508 : col 32 ≠ 1 → col 20 ≠ 0 → col 4 = 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl208 a2 hu
    let p1 := fun hu => cl504 hu a2 a3
    let p2 := of_not_ne (fun hu => cl34 p0 hu p1)
    let p3 := fun hu => cl254 p2 hu
    let p4 := fun hu => cl217 a2 hu
    let p5 := fun hu => cl214 a2 hu
    let p6 := of_not_ne (fun hu => cl130 hu a0 a3)
    let p7 := fun hu => cl337 hu p6
    let p8 := fun hu => cl506 hu p7 a1 a2 a3
    let p9 := fun hu => cl271 hu p6
    let p10 := of_not_ne (fun hu => cl46 p9 p8 hu)
    let p11 := fun hu => cl237 hu p10
    let p12 := fun hu => cl251 p2 hu
    let p13 := fun hu => cl507 hu p11 a1 p3 p12 p4 p5
    let p14 := fun hu => cl451 p3 p4 p5 p7 a0 hu p8 p13
    let p15 := fun hu => cl493 hu
    let p16 := of_not_ne (fun hu => cl14 p14 hu p15)
    let p17 := fun hu => cl188 p16 hu
    let p18 := fun hu => cl267 hu p10
    let p19 := of_not_ne (fun hu => cl42 hu p17 p18)
    let p20 := fun hu => cl256 hu p19
    let p21 := fun hu => cl191 p16 hu
    let p22 := of_not_ne (fun hu => cl82 a1 p21 hu)
    let p23 := fun hu => cl264 hu p22
    cl38 p20 p12 p23
  have cl509 : col 3 = 1 → col 20 ≠ 0 → col 4 = 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl208 a2 hu
    let p1 := fun hu => cl504 hu a2 a3
    let p2 := of_not_ne (fun hu => cl34 p0 hu p1)
    let p3 := fun hu => cl251 p2 hu
    let p4 := fun hu => cl191 a0 hu
    let p5 := of_not_ne (fun hu => cl82 a1 p4 hu)
    let p6 := fun hu => cl264 hu p5
    let p7 := of_not_ne (fun hu => cl38 hu p3 p6)
    let p8 := fun hu => cl256 p7 hu
    let p9 := fun hu => cl188 a0 hu
    let p10 := fun hu => cl185 a0 hu
    let p11 := fun hu => cl214 a2 hu
    let p12 := fun hu => cl503 hu p10 p11 a3
    let p13 := of_not_ne (fun hu => cl508 hu a1 a2 a3)
    let p14 := fun hu => cl272 hu p13
    let p15 := of_not_ne (fun hu => cl46 p12 p14 hu)
    let p16 := fun hu => cl267 hu p15
    cl42 p8 p9 p16
  have cl510 : col 20 ≠ 0 → col 4 = 0 → col 32 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl208 a1 hu
    let p1 := fun hu => cl504 hu a1 a2
    let p2 := of_not_ne (fun hu => cl34 p0 hu p1)
    let p3 := fun hu => cl254 p2 hu
    let p4 := fun hu => cl217 a1 hu
    let p5 := fun hu => cl509 hu a0 a1 a2
    let p6 := fun hu => cl493 hu
    let p7 := of_not_ne (fun hu => cl14 hu p5 p6)
    let p8 := fun hu => cl199 p7 hu
    let p9 := fun hu => cl392 hu
    let p10 := of_not_ne (fun hu => cl122 p8 hu p9)
    let p11 := fun hu => cl359 hu p10
    let p12 := fun hu => cl425 hu p7
    let p13 := of_not_ne (fun hu => cl106 hu p11 p12)
    let p14 := fun hu => cl325 hu p13
    let p15 := fun hu => cl384 hu
    let p16 := of_not_ne (fun hu => cl78 p14 hu p15)
    let p17 := fun hu => cl329 p16 hu
    let p18 := fun hu => cl295 hu p13
    let p19 := fun hu => cl196 p7 hu
    let p20 := fun hu => cl391 hu
    let p21 := of_not_ne (fun hu => cl118 p19 hu p20)
    let p22 := fun hu => cl302 hu p21
    let p23 := of_not_ne (fun hu => cl62 p18 p22 hu)
    let p24 := fun hu => cl300 p23 hu
    let p25 := of_not_ne (fun hu => cl114 hu p17 p24)
    let p26 := fun hu => cl247 hu p25
    let p27 := fun hu => cl214 a1 hu
    let p28 := of_not_ne (fun hu => cl508 hu a0 a1 a2)
    let p29 := fun hu => cl353 hu p28
    let p30 := of_not_ne (fun hu => cl98 p27 p29 hu)
    let p31 := fun hu => cl243 hu p30
    let p32 := of_not_ne (fun hu => cl30 p26 hu p31)
    let p33 := fun hu => cl245 p32 hu
    let p34 := of_not_ne (fun hu => cl110 p4 p33 hu)
    let p35 := fun hu => cl366 p34 hu
    let p36 := of_not_ne (fun hu => cl146 hu p3 p35)
    let p37 := fun hu => cl349 hu p36
    let p38 := fun hu => cl175 hu p7
    let p39 := fun hu => cl183 hu p34
    let p40 := of_not_ne (fun hu => cl10 p38 hu p39)
    let p41 := fun hu => cl179 p40 hu
    let p42 := fun hu => cl500 hu p7 a1 a2
    let p43 := fun hu => cl338 hu p28
    let p44 := of_not_ne (fun hu => cl86 p42 p43 hu)
    let p45 := fun hu => cl336 p44 hu
    cl94 p37 p41 p45
  have cl511 : col 4 = 0 → col 13 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl282 a1 hu
    let p1 := of_not_ne (fun hu => cl510 hu a0 p0)
    let p2 := fun hu => cl169 hu p1
    let p3 := fun hu => cl19 a0 hu
    let p4 := fun hu => cl504 hu a0 p0
    cl488 a1 p2 p3 p4
  have cl512 : col 36 = 0 → col 23 ≠ 1 → col 24 = 2 → col 3 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl349 hu a0
    let p1 := of_not_ne (fun hu => cl94 p0 a1 hu)
    let p2 := fun hu => cl336 hu p1
    let p3 := fun hu => cl205 a3 hu
    let p4 := fun hu => cl454 hu a1 p2 p3
    let p5 := fun hu => cl432 a3 hu
    let p6 := of_not_ne (fun hu => cl150 hu p4 p5)
    let p7 := fun hu => cl340 hu p6
    let p8 := fun hu => cl277 hu a0
    let p9 := fun hu => cl184 a3 hu
    let p10 := of_not_ne (fun hu => cl424 a2 hu p8 p9 p2)
    let p11 := fun hu => cl338 hu p10
    cl86 p7 p11 p2
  have cl513 : col 21 = 0 → col 23 ≠ 1 → col 34 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl340 a0 hu
    let p1 := fun hu => cl88 a0 hu
    let p2 := fun hu => cl454 hu a1 p1 a2
    let p3 := fun hu => cl446 hu
    cl150 p0 p2 p3
  have cl514 : col 12 = 0 → col 6 ≠ 2 → col 3 = 0 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl259 hu a0
    let p1 := of_not_ne (fun hu => cl38 p0 hu a3)
    let p2 := fun hu => cl268 hu a0
    let p3 := of_not_ne (fun hu => cl494 a2 a1 p2 hu)
    cl257 p1 p3
  have cl515 : col 23 ≠ 1 → col 12 ≠ 0 → col 24 = 2 → col 3 = 0 → col 36 ≠ 2 → col 8 ≠ 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl512 hu a0 a2 a3
    let p1 := of_not_ne (fun hu => cl146 p0 hu a4)
    let p2 := fun hu => cl278 hu p1
    let p3 := of_not_ne (fun hu => cl50 a1 p2 hu)
    let p4 := fun hu => cl184 a3 hu
    let p5 := fun hu => cl240 hu a2
    let p6 := of_not_ne (fun hu => cl26 p4 hu p5)
    let p7 := fun hu => cl236 p6 hu
    let p8 := fun hu => cl205 a3 hu
    let p9 := fun hu => cl513 hu a0 p8
    let p10 := of_not_ne (fun hu => cl476 hu p0 p7 p9 a5 a6 a1 p5)
    cl276 p3 p10
  have cl516 : col 23 = 1 → col 2 ≠ 0 → col 36 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl350 a0 hu
    let p1 := of_not_ne (fun hu => cl146 hu p0 a2)
    let p2 := fun hu => cl364 hu p1
    let p3 := fun hu => cl179 hu a0
    let p4 := of_not_ne (fun hu => cl10 a1 p3 hu)
    let p5 := fun hu => cl183 p4 hu
    cl110 p2 a3 p5
  have cl517 : col 24 = 2 → col 23 ≠ 1 → col 3 = 0 → col 36 ≠ 2 → col 9 ≠ 2 → col 8 ≠ 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl240 hu a0
    let p1 := fun hu => cl514 hu p0 a2 a4
    cl515 a1 p1 a0 a2 a3 a5 a6
  have cl518 : col 3 = 0 → col 1 = 0 → col 13 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl175 hu a0
    let p1 := fun hu => cl163 a1 hu
    let p2 := fun hu => cl169 a1 hu
    let p3 := fun hu => cl282 a2 hu
    let p4 := fun hu => cl510 p2 hu p3
    let p5 := fun hu => cl213 hu a2
    let p6 := of_not_ne (fun hu => cl18 p4 hu p5)
    let p7 := fun hu => cl209 p6 hu
    let p8 := of_not_ne (fun hu => cl34 p1 p7 hu)
    let p9 := fun hu => cl255 p8 hu
    let p10 := fun hu => cl218 p6 hu
    let p11 := fun hu => cl516 hu p0 p9 p10
    let p12 := fun hu => cl205 a0 hu
    let p13 := fun hu => cl513 hu p11 p12
    let p14 := fun hu => cl215 p6 hu
    let p15 := fun hu => cl252 p8 hu
    let p16 := fun hu => cl7 a1 hu
    let p17 := fun hu => cl517 hu p11 a0 p9 p15 p1 p16
    let p18 := of_not_ne (fun hu => cl98 hu p14 p17)
    let p19 := fun hu => cl352 p18 hu
    let p20 := of_not_ne (fun hu => cl130 p19 hu p3)
    let p21 := fun hu => cl338 hu p20
    let p22 := of_not_ne (fun hu => cl86 p13 p21 hu)
    let p23 := fun hu => cl336 p22 hu
    let p24 := of_not_ne (fun hu => cl94 hu p11 p23)
    let p25 := fun hu => cl349 p24 hu
    let p26 := of_not_ne (fun hu => cl146 p25 hu p9)
    let p27 := fun hu => cl278 hu p26
    let p28 := fun hu => cl276 hu p22
    let p29 := of_not_ne (fun hu => cl50 hu p27 p28)
    let p30 := of_not_ne (fun hu => cl514 p29 hu a0 p15)
    let p31 := fun hu => cl268 hu p29
    let p32 := fun hu => cl272 hu p20
    let p33 := of_not_ne (fun hu => cl46 p31 p32 hu)
    cl237 p30 p33
  have cl519 : col 24 = 0 → col 1 = 0 → col 13 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl214 hu a0
    let p1 := fun hu => cl213 hu a2
    let p2 := of_not_ne (fun hu => cl18 p0 hu p1)
    let p3 := fun hu => cl218 p2 hu
    let p4 := fun hu => cl241 hu a0
    let p5 := fun hu => cl518 hu a1 a2
    let p6 := fun hu => cl493 hu
    let p7 := of_not_ne (fun hu => cl14 p5 hu p6)
    let p8 := of_not_ne (fun hu => cl421 p7 hu)
    let p9 := fun hu => cl248 hu p8
    let p10 := of_not_ne (fun hu => cl30 p4 p9 hu)
    let p11 := fun hu => cl246 p10 hu
    let p12 := of_not_ne (fun hu => cl110 hu p3 p11)
    let p13 := fun hu => cl181 hu p12
    let p14 := fun hu => cl163 a1 hu
    let p15 := fun hu => cl209 p2 hu
    let p16 := of_not_ne (fun hu => cl34 p14 p15 hu)
    let p17 := fun hu => cl255 p16 hu
    let p18 := fun hu => cl516 hu p13 p17 p3
    let p19 := fun hu => cl176 hu p7
    let p20 := of_not_ne (fun hu => cl10 p13 p19 hu)
    let p21 := fun hu => cl180 p20 hu
    let p22 := of_not_ne (fun hu => cl94 hu p18 p21)
    let p23 := fun hu => cl334 hu p22
    let p24 := fun hu => cl352 a0 hu
    let p25 := fun hu => cl282 a2 hu
    let p26 := of_not_ne (fun hu => cl130 p24 hu p25)
    let p27 := fun hu => cl338 hu p26
    let p28 := fun hu => cl272 hu p26
    let p29 := fun hu => cl238 hu a0
    let p30 := fun hu => cl185 p7 hu
    let p31 := of_not_ne (fun hu => cl26 p29 p30 hu)
    let p32 := fun hu => cl237 p31 hu
    let p33 := of_not_ne (fun hu => cl46 hu p28 p32)
    let p34 := fun hu => cl268 p33 hu
    let p35 := fun hu => cl364 p12 hu
    let p36 := of_not_ne (fun hu => cl146 p35 hu p17)
    let p37 := fun hu => cl278 hu p36
    let p38 := of_not_ne (fun hu => cl50 p34 p37 hu)
    let p39 := fun hu => cl276 p38 hu
    cl86 p23 p27 p39
  have cl520 : col 11 ≠ 1 → col 12 ≠ 0 → col 11 ≠ 0 → col 10 ≠ 1 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl46 a2 a0 hu)
    let p1 := fun hu => cl267 hu p0
    let p2 := fun hu => cl419 hu a1 a0 p1
    let p3 := of_not_ne (fun hu => cl38 hu p2 a4)
    let p4 := of_not_ne (fun hu => cl42 hu a3 p1)
    cl256 p3 p4
  have cl521 : col 12 ≠ 0 → col 21 ≠ 1 → col 11 ≠ 0 → col 10 ≠ 1 → col 9 ≠ 2 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl520 hu a0 a2 a3 a4)
    let p1 := fun hu => cl272 p0 hu
    let p2 := of_not_ne (fun hu => cl130 hu p1 a5)
    let p3 := fun hu => cl337 hu p2
    let p4 := fun hu => cl269 p0 hu
    let p5 := of_not_ne (fun hu => cl50 a0 p4 hu)
    let p6 := fun hu => cl276 p5 hu
    cl86 p3 a1 p6
  have cl522 : col 1 = 0 → col 13 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl518 hu a0 a1
    let p1 := fun hu => cl493 hu
    let p2 := of_not_ne (fun hu => cl14 p0 hu p1)
    let p3 := fun hu => cl176 hu p2
    let p4 := fun hu => cl519 hu a0 a1
    let p5 := fun hu => cl169 a0 hu
    let p6 := fun hu => cl282 a1 hu
    let p7 := fun hu => cl510 p5 hu p6
    let p8 := fun hu => cl213 hu a1
    let p9 := of_not_ne (fun hu => cl18 p7 hu p8)
    let p10 := fun hu => cl215 p9 hu
    let p11 := of_not_ne (fun hu => cl98 p4 p10 hu)
    let p12 := of_not_ne (fun hu => cl421 p2 hu)
    let p13 := fun hu => cl248 hu p12
    let p14 := of_not_ne (fun hu => cl401 p11 p7 p13 hu)
    let p15 := fun hu => cl183 hu p14
    let p16 := of_not_ne (fun hu => cl10 hu p3 p15)
    let p17 := fun hu => cl178 p16 hu
    let p18 := fun hu => cl185 p2 hu
    let p19 := fun hu => cl503 hu p18 p4 p6
    let p20 := fun hu => cl188 p2 hu
    let p21 := fun hu => cl496 p14 p19 hu p20 p4
    let p22 := fun hu => cl163 a0 hu
    let p23 := fun hu => cl209 p9 hu
    let p24 := of_not_ne (fun hu => cl34 p22 p23 hu)
    let p25 := fun hu => cl252 p24 hu
    let p26 := of_not_ne (fun hu => cl521 hu p21 p19 p20 p25 p6)
    let p27 := fun hu => cl277 p26 hu
    let p28 := fun hu => cl255 p24 hu
    let p29 := of_not_ne (fun hu => cl146 p27 hu p28)
    let p30 := fun hu => cl350 hu p29
    let p31 := fun hu => cl274 p26 hu
    let p32 := of_not_ne (fun hu => cl86 p31 p21 hu)
    let p33 := fun hu => cl336 p32 hu
    cl94 p17 p30 p33
  have cl523 : col 24 ≠ 0 → col 3 = 1 → col 12 = 0 → col 13 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl176 hu a1
    let p1 := fun hu => cl511 hu a3
    let p2 := fun hu => cl213 hu a3
    let p3 := of_not_ne (fun hu => cl18 p1 hu p2)
    let p4 := fun hu => cl215 p3 hu
    let p5 := of_not_ne (fun hu => cl98 a0 p4 hu)
    let p6 := of_not_ne (fun hu => cl421 a1 hu)
    let p7 := fun hu => cl248 hu p6
    let p8 := of_not_ne (fun hu => cl401 p5 p1 p7 hu)
    let p9 := fun hu => cl183 hu p8
    let p10 := of_not_ne (fun hu => cl10 hu p0 p9)
    let p11 := fun hu => cl178 p10 hu
    let p12 := fun hu => cl277 a2 hu
    let p13 := fun hu => cl366 p8 hu
    let p14 := of_not_ne (fun hu => cl146 p12 hu p13)
    let p15 := fun hu => cl350 hu p14
    let p16 := fun hu => cl274 a2 hu
    let p17 := fun hu => cl268 hu a2
    let p18 := fun hu => cl188 a1 hu
    let p19 := fun hu => cl496 p8 p17 hu p18 a0
    let p20 := of_not_ne (fun hu => cl86 p16 p19 hu)
    let p21 := fun hu => cl336 p20 hu
    cl94 p11 p15 p21
  have cl524 : col 3 = 1 → col 12 = 0 → col 13 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl268 hu a1
    let p1 := of_not_ne (fun hu => cl523 hu a0 a1 a2)
    let p2 := fun hu => cl352 p1 hu
    let p3 := fun hu => cl282 a2 hu
    let p4 := of_not_ne (fun hu => cl130 p2 hu p3)
    let p5 := fun hu => cl272 hu p4
    let p6 := fun hu => cl238 hu p1
    let p7 := fun hu => cl185 a0 hu
    let p8 := of_not_ne (fun hu => cl26 p6 p7 hu)
    let p9 := fun hu => cl237 p8 hu
    cl46 p0 p5 p9
  have cl525 : col 12 = 0 → col 13 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl511 hu a1
    let p1 := fun hu => cl213 hu a1
    let p2 := of_not_ne (fun hu => cl18 p0 hu p1)
    let p3 := fun hu => cl215 p2 hu
    let p4 := fun hu => cl524 hu a0 a1
    let p5 := fun hu => cl493 hu
    let p6 := of_not_ne (fun hu => cl14 hu p4 p5)
    let p7 := fun hu => cl190 p6 hu
    let p8 := fun hu => cl522 hu a1
    let p9 := fun hu => cl168 hu a1
    let p10 := of_not_ne (fun hu => cl6 p8 hu p9)
    let p11 := fun hu => cl170 p10 hu
    let p12 := of_not_ne (fun hu => cl82 p7 p11 hu)
    let p13 := fun hu => cl264 hu p12
    let p14 := of_not_ne (fun hu => cl514 a0 hu p6 p13)
    let p15 := fun hu => cl240 p14 hu
    let p16 := of_not_ne (fun hu => cl98 hu p3 p15)
    let p17 := fun hu => cl352 p16 hu
    let p18 := fun hu => cl268 hu a0
    let p19 := fun hu => cl237 p14 hu
    let p20 := of_not_ne (fun hu => cl46 p18 hu p19)
    let p21 := fun hu => cl272 p20 hu
    let p22 := fun hu => cl282 a1 hu
    cl130 p17 p21 p22
  have cl527 : col 36 ≠ 2 → col 21 ≠ 1 → col 3 = 0 → col 13 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl175 hu a2
    let p1 := fun hu => cl190 a2 hu
    let p2 := fun hu => cl282 a3 hu
    let p3 := fun hu => cl510 p1 hu p2
    let p4 := fun hu => cl213 hu a3
    let p5 := of_not_ne (fun hu => cl18 p3 hu p4)
    let p6 := fun hu => cl218 p5 hu
    let p7 := fun hu => cl516 hu p0 a0 p6
    let p8 := fun hu => cl205 a2 hu
    let p9 := fun hu => cl513 hu p7 p8
    let p10 := of_not_ne (fun hu => cl86 p9 a1 hu)
    let p11 := fun hu => cl336 p10 hu
    let p12 := of_not_ne (fun hu => cl94 hu p7 p11)
    let p13 := fun hu => cl349 p12 hu
    let p14 := fun hu => cl525 hu a3
    let p15 := fun hu => cl276 hu p10
    let p16 := of_not_ne (fun hu => cl50 p14 hu p15)
    let p17 := fun hu => cl278 p16 hu
    cl146 p13 p17 a0
  have cl528 : col 36 = 2 → col 9 ≠ 2 → col 13 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl522 hu a2
    let p1 := fun hu => cl168 hu a2
    let p2 := of_not_ne (fun hu => cl6 p0 hu p1)
    let p3 := fun hu => cl170 p2 hu
    let p4 := fun hu => cl255 hu a0
    let p5 := fun hu => cl402 hu p0 p3 p4
    let p6 := fun hu => cl525 hu a2
    let p7 := fun hu => cl279 hu a0
    let p8 := of_not_ne (fun hu => cl50 p6 hu p7)
    let p9 := fun hu => cl260 hu p8
    cl38 p5 p9 a1
  have cl529 : col 3 = 0 → col 13 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl190 a0 hu
    let p1 := fun hu => cl282 a1 hu
    let p2 := fun hu => cl510 p0 hu p1
    let p3 := fun hu => cl213 hu a1
    let p4 := of_not_ne (fun hu => cl18 p2 hu p3)
    let p5 := fun hu => cl215 p4 hu
    let p6 := fun hu => cl522 hu a1
    let p7 := fun hu => cl168 hu a1
    let p8 := of_not_ne (fun hu => cl6 p6 hu p7)
    let p9 := fun hu => cl170 p8 hu
    let p10 := of_not_ne (fun hu => cl82 p0 p9 hu)
    let p11 := fun hu => cl264 hu p10
    let p12 := fun hu => cl528 hu p11 a1
    let p13 := of_not_ne (fun hu => cl527 p12 hu a0 a1)
    let p14 := fun hu => cl338 p13 hu
    let p15 := fun hu => cl525 hu a1
    let p16 := fun hu => cl184 a0 hu
    let p17 := fun hu => cl89 p13 hu
    let p18 := fun hu => cl424 hu p14 p15 p16 p17
    let p19 := of_not_ne (fun hu => cl98 hu p5 p18)
    let p20 := of_not_ne (fun hu => cl130 hu p14 p1)
    cl352 p19 p20
  have cl530 : col 21 = 1 → col 13 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl338 a0 hu
    let p1 := fun hu => cl282 a1 hu
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl352 hu p2
    let p4 := fun hu => cl511 hu a1
    let p5 := fun hu => cl213 hu a1
    let p6 := of_not_ne (fun hu => cl18 p4 hu p5)
    let p7 := fun hu => cl215 p6 hu
    let p8 := of_not_ne (fun hu => cl98 p3 p7 hu)
    let p9 := fun hu => cl529 hu a1
    let p10 := fun hu => cl493 hu
    let p11 := of_not_ne (fun hu => cl14 p9 hu p10)
    let p12 := of_not_ne (fun hu => cl421 p11 hu)
    let p13 := fun hu => cl248 hu p12
    let p14 := fun hu => cl271 hu p2
    let p15 := fun hu => cl188 p11 hu
    let p16 := fun hu => cl496 hu p14 a0 p15 p3
    cl401 p8 p4 p13 p16
  have cl531 : col 32 = 0 → col 13 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl522 hu a1
    let p1 := fun hu => cl168 hu a1
    let p2 := of_not_ne (fun hu => cl6 p0 hu p1)
    let p3 := fun hu => cl164 p2 hu
    let p4 := fun hu => cl525 hu a1
    let p5 := fun hu => cl530 hu a1
    let p6 := fun hu => cl271 hu a0
    let p7 := fun hu => cl529 hu a1
    let p8 := fun hu => cl493 hu
    let p9 := of_not_ne (fun hu => cl14 p7 hu p8)
    let p10 := fun hu => cl188 p9 hu
    let p11 := fun hu => cl132 a0 hu
    let p12 := of_not_ne (fun hu => cl521 p4 p5 p6 p10 hu p11)
    let p13 := fun hu => cl252 hu p12
    let p14 := of_not_ne (fun hu => cl34 hu p3 p13)
    let p15 := fun hu => cl253 p14 hu
    let p16 := fun hu => cl337 hu a0
    let p17 := of_not_ne (fun hu => cl86 p16 p5 hu)
    let p18 := fun hu => cl276 hu p17
    let p19 := of_not_ne (fun hu => cl50 p4 hu p18)
    let p20 := fun hu => cl278 p19 hu
    let p21 := fun hu => cl352 hu a0
    let p22 := fun hu => cl511 hu a1
    let p23 := fun hu => cl213 hu a1
    let p24 := of_not_ne (fun hu => cl18 p22 hu p23)
    let p25 := fun hu => cl215 p24 hu
    let p26 := of_not_ne (fun hu => cl98 p21 p25 hu)
    let p27 := of_not_ne (fun hu => cl421 p9 hu)
    let p28 := fun hu => cl248 hu p27
    let p29 := of_not_ne (fun hu => cl401 p26 p22 p28 hu)
    let p30 := fun hu => cl366 p29 hu
    cl146 p15 p20 p30
  have cl532 : col 24 ≠ 0 → col 13 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl522 hu a1
    let p1 := fun hu => cl168 hu a1
    let p2 := of_not_ne (fun hu => cl6 p0 hu p1)
    let p3 := fun hu => cl164 p2 hu
    let p4 := fun hu => cl531 hu a1
    let p5 := fun hu => cl282 a1 hu
    let p6 := of_not_ne (fun hu => cl130 p4 hu p5)
    let p7 := fun hu => cl272 hu p6
    let p8 := fun hu => cl525 hu a1
    let p9 := fun hu => cl529 hu a1
    let p10 := fun hu => cl493 hu
    let p11 := of_not_ne (fun hu => cl14 p9 hu p10)
    let p12 := fun hu => cl185 p11 hu
    let p13 := fun hu => cl503 hu p12 a0 p5
    let p14 := fun hu => cl188 p11 hu
    let p15 := of_not_ne (fun hu => cl520 p7 p8 p13 p14 hu)
    let p16 := fun hu => cl252 hu p15
    let p17 := of_not_ne (fun hu => cl34 hu p3 p16)
    let p18 := fun hu => cl253 p17 hu
    let p19 := fun hu => cl261 p15 hu
    let p20 := of_not_ne (fun hu => cl50 p8 hu p19)
    let p21 := fun hu => cl278 p20 hu
    let p22 := fun hu => cl511 hu a1
    let p23 := fun hu => cl213 hu a1
    let p24 := of_not_ne (fun hu => cl18 p22 hu p23)
    let p25 := fun hu => cl215 p24 hu
    let p26 := of_not_ne (fun hu => cl98 a0 p25 hu)
    let p27 := of_not_ne (fun hu => cl421 p11 hu)
    let p28 := fun hu => cl248 hu p27
    let p29 := of_not_ne (fun hu => cl401 p26 p22 p28 hu)
    let p30 := fun hu => cl366 p29 hu
    cl146 p18 p21 p30
  have cl533 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl511 hu a0
    let p1 := fun hu => cl213 hu a0
    let p2 := of_not_ne (fun hu => cl18 p0 hu p1)
    let p3 := fun hu => cl218 p2 hu
    let p4 := of_not_ne (fun hu => cl532 hu a0)
    let p5 := fun hu => cl241 hu p4
    let p6 := fun hu => cl529 hu a0
    let p7 := fun hu => cl493 hu
    let p8 := of_not_ne (fun hu => cl14 p6 hu p7)
    let p9 := of_not_ne (fun hu => cl421 p8 hu)
    let p10 := fun hu => cl248 hu p9
    let p11 := of_not_ne (fun hu => cl30 p5 p10 hu)
    let p12 := fun hu => cl246 p11 hu
    let p13 := of_not_ne (fun hu => cl110 hu p3 p12)
    let p14 := fun hu => cl181 hu p13
    let p15 := fun hu => cl238 hu p4
    let p16 := fun hu => cl185 p8 hu
    let p17 := of_not_ne (fun hu => cl26 p15 p16 hu)
    let p18 := fun hu => cl531 hu a0
    let p19 := fun hu => cl282 a0 hu
    let p20 := of_not_ne (fun hu => cl130 p18 hu p19)
    let p21 := fun hu => cl272 hu p20
    let p22 := of_not_ne (fun hu => cl433 p17 hu p21 p6)
    let p23 := fun hu => cl258 hu p22
    let p24 := fun hu => cl528 hu p23 a0
    let p25 := fun hu => cl516 hu p14 p24 p3
    let p26 := fun hu => cl176 hu p8
    let p27 := of_not_ne (fun hu => cl10 p14 p26 hu)
    let p28 := fun hu => cl180 p27 hu
    let p29 := of_not_ne (fun hu => cl94 hu p25 p28)
    let p30 := fun hu => cl334 hu p29
    let p31 := fun hu => cl530 hu a0
    let p32 := fun hu => cl525 hu a0
    let p33 := fun hu => cl364 p13 hu
    let p34 := of_not_ne (fun hu => cl146 p33 hu p24)
    let p35 := fun hu => cl278 hu p34
    let p36 := of_not_ne (fun hu => cl50 p32 p35 hu)
    let p37 := fun hu => cl276 p36 hu
    cl86 p30 p31 p37
  have cl534 : col 36 = 1 → col 21 ≠ 2 → col 27 ≠ 2 → col 37 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl350 hu a0
    let p1 := of_not_ne (fun hu => cl454 a3 p0 a1 hu)
    let p2 := fun hu => cl205 hu p1
    let p3 := fun hu => cl365 hu a0
    let p4 := of_not_ne (fun hu => cl110 hu p3 a2)
    let p5 := fun hu => cl181 hu p4
    let p6 := fun hu => cl140 p1 hu
    let p7 := fun hu => cl412 hu p0 p5 p6
    let p8 := fun hu => cl490 a3 hu
    cl14 p2 p7 p8
  have cl535 : col 21 ≠ 2 → col 8 ≠ 2 → col 9 ≠ 2 → col 36 ≠ 2 → col 12 ≠ 0 → col 27 ≠ 2 → col 13 = 0 → col 32 ≠ 0 → col 4 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl283 a6 hu
    let p1 := fun hu => cl442 a1 hu
    let p2 := of_not_ne (fun hu => cl150 p0 hu p1)
    let p3 := fun hu => cl534 hu a0 a5 p2
    let p4 := of_not_ne (fun hu => cl146 hu p3 a3)
    let p5 := fun hu => cl253 hu p4
    let p6 := of_not_ne (fun hu => cl34 p5 hu a1)
    let p7 := fun hu => cl251 p6 hu
    let p8 := of_not_ne (fun hu => cl38 hu p7 a2)
    let p9 := of_not_ne (fun hu => cl86 hu a9 a0)
    let p10 := fun hu => cl334 p9 hu
    let p11 := fun hu => cl166 hu a6
    let p12 := fun hu => cl56 a6 hu
    let p13 := fun hu => cl164 hu p6
    let p14 := of_not_ne (fun hu => cl447 a6 p13 hu)
    let p15 := fun hu => cl193 hu p14
    cl463 p8 p10 a4 a7 a8 p11 p12 p3 p15
  have cl536 : col 21 = 2 → col 9 ≠ 2 → col 12 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl485 a2 hu
    let p1 := fun hu => cl533 hu
    let p2 := fun hu => cl461 a0 hu p0 a2 p1
    let p3 := fun hu => cl276 hu a0
    let p4 := of_not_ne (fun hu => cl50 a2 hu p3)
    let p5 := fun hu => cl260 hu p4
    cl38 p2 p5 a1
  have cl537 : col 9 ≠ 2 → col 36 ≠ 2 → col 12 ≠ 0 → col 27 ≠ 2 → col 13 = 0 → col 32 ≠ 0 → col 4 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl536 hu a0 a2
    let p1 := of_not_ne (fun hu => cl535 p0 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p2 := fun hu => cl210 hu p1
    let p3 := of_not_ne (fun hu => cl18 a6 hu p2)
    let p4 := fun hu => cl283 a4 hu
    let p5 := fun hu => cl446 hu
    let p6 := of_not_ne (fun hu => cl150 p4 hu p5)
    let p7 := fun hu => cl534 hu p0 a3 p6
    let p8 := of_not_ne (fun hu => cl146 hu p7 a1)
    let p9 := fun hu => cl364 hu p8
    let p10 := of_not_ne (fun hu => cl110 p9 hu a3)
    cl218 p3 p10
  have cl538 : col 36 ≠ 2 → col 12 ≠ 0 → col 27 ≠ 2 → col 11 ≠ 1 → col 13 = 0 → col 32 ≠ 0 → col 6 ≠ 0 → col 4 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl537 hu a0 a1 a2 a4 a5 a7 a8)
    let p1 := fun hu => cl261 p0 hu
    let p2 := of_not_ne (fun hu => cl50 a1 hu p1)
    let p3 := fun hu => cl278 p2 hu
    let p4 := of_not_ne (fun hu => cl146 hu p3 a0)
    let p5 := fun hu => cl253 hu p4
    let p6 := fun hu => cl252 hu p0
    let p7 := of_not_ne (fun hu => cl34 p5 hu p6)
    let p8 := fun hu => cl164 hu p7
    let p9 := of_not_ne (fun hu => cl447 a4 p8 hu)
    let p10 := fun hu => cl193 hu p9
    let p11 := fun hu => cl485 a1 hu
    let p12 := of_not_ne (fun hu => cl14 p10 hu p11)
    let p13 := fun hu => cl258 p0 hu
    let p14 := fun hu => cl433 hu p13 a3 p10
    let p15 := of_not_ne (fun hu => cl26 a6 hu p14)
    cl185 p12 p15
  have cl539 : col 3 ≠ 0 → col 10 ≠ 2 → col 11 ≠ 1 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl493 hu
    let p1 := of_not_ne (fun hu => cl14 a0 hu p0)
    let p2 := fun hu => cl433 hu a1 a2 a0
    let p3 := of_not_ne (fun hu => cl26 a3 hu p2)
    cl185 p1 p3
  have cl540 : col 9 = 2 → col 11 ≠ 1 → col 13 = 0 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl258 a0 hu
    let p1 := of_not_ne (fun hu => cl539 hu p0 a1 a3)
    let p2 := fun hu => cl193 p1 hu
    let p3 := of_not_ne (fun hu => cl447 a2 hu p2)
    let p4 := fun hu => cl190 p1 hu
    let p5 := fun hu => cl264 a0 hu
    let p6 := of_not_ne (fun hu => cl82 p4 hu p5)
    cl170 p3 p6
  have cl541 : col 12 ≠ 0 → col 27 ≠ 2 → col 11 ≠ 1 → col 13 = 0 → col 32 ≠ 0 → col 6 ≠ 0 → col 4 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl538 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p1 := fun hu => cl279 hu p0
    let p2 := of_not_ne (fun hu => cl50 a0 hu p1)
    let p3 := fun hu => cl260 hu p2
    let p4 := fun hu => cl540 hu a2 a3 a5
    let p5 := of_not_ne (fun hu => cl38 hu p3 p4)
    let p6 := fun hu => cl536 hu p4 a0
    let p7 := of_not_ne (fun hu => cl86 hu a7 p6)
    let p8 := fun hu => cl334 p7 hu
    let p9 := fun hu => cl166 hu a3
    let p10 := fun hu => cl56 a3 hu
    let p11 := fun hu => cl149 hu p0
    let p12 := fun hu => cl457 p6 hu a2 p5 a0 p10
    cl463 p5 p8 a0 a4 a6 p9 p10 p11 p12
  have cl542 : col 12 = 0 → col 9 ≠ 2 → col 11 ≠ 1 → col 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl268 hu a0
    let p1 := of_not_ne (fun hu => cl46 p0 a2 hu)
    let p2 := fun hu => cl237 hu p1
    let p3 := fun hu => cl259 hu a0
    let p4 := of_not_ne (fun hu => cl38 p3 hu a1)
    let p5 := fun hu => cl257 p4 hu
    let p6 := fun hu => cl494 hu p2 p0 p5
    let p7 := fun hu => cl267 hu p1
    cl539 p6 p7 a2 a3
  have cl543 : col 24 = 0 → col 32 ≠ 2 → col 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl533 hu
    let p1 := fun hu => cl99 a0 hu
    let p2 := fun hu => cl214 hu a0
    let p3 := of_not_ne (fun hu => cl486 p0 p1 hu p2 a1)
    let p4 := fun hu => cl283 p3 hu
    let p5 := fun hu => cl423 a0 hu
    let p6 := of_not_ne (fun hu => cl150 p4 hu p5)
    let p7 := fun hu => cl352 a0 hu
    let p8 := of_not_ne (fun hu => cl130 p7 hu a1)
    let p9 := fun hu => cl272 hu p8
    let p10 := fun hu => cl238 hu a0
    let p11 := fun hu => cl540 hu p9 p3 p10
    let p12 := fun hu => cl542 hu p11 p9 p10
    let p13 := fun hu => cl536 hu p11 p12
    let p14 := fun hu => cl241 hu a0
    let p15 := of_not_ne (fun hu => cl541 p12 hu p9 p3 p7 p10 p2 a2)
    let p16 := fun hu => cl246 hu p15
    let p17 := of_not_ne (fun hu => cl30 p14 hu p16)
    let p18 := fun hu => cl248 p17 hu
    let p19 := fun hu => cl421 hu p18
    let p20 := fun hu => cl493 hu
    let p21 := of_not_ne (fun hu => cl14 hu p19 p20)
    let p22 := fun hu => cl205 p21 hu
    let p23 := of_not_ne (fun hu => cl454 p6 hu p13 p22)
    let p24 := fun hu => cl175 hu p21
    let p25 := fun hu => cl366 p15 hu
    let p26 := fun hu => cl113 hu p15
    cl516 p23 p24 p25 p26
  have cl544 : col 32 = 1 → col 4 ≠ 0 → col 34 ≠ 0 → col 6 ≠ 0 → col 2 ≠ 0 → col 9 ≠ 2 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl281 hu a0
    let p1 := fun hu => cl533 hu
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl283 p2 hu
    let p4 := fun hu => cl446 hu
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    let p6 := fun hu => cl272 hu a0
    let p7 := fun hu => cl542 hu a5 p6 a3
    let p8 := fun hu => cl536 hu a5 p7
    let p9 := of_not_ne (fun hu => cl454 p5 hu p8 a2)
    let p10 := fun hu => cl131 hu a0
    let p11 := of_not_ne (fun hu => cl541 p7 hu p6 p2 p10 a3 a1 a6)
    let p12 := fun hu => cl366 p11 hu
    let p13 := fun hu => cl113 hu p11
    cl516 p9 a4 p12 p13
  have cl545 : col 3 = 0 → col 9 ≠ 2 → col 32 ≠ 2 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl190 a0 hu
    let p1 := fun hu => cl510 p0 hu a2
    let p2 := fun hu => cl205 a0 hu
    let p3 := fun hu => cl184 a0 hu
    let p4 := fun hu => cl175 hu a0
    let p5 := fun hu => cl544 hu p1 p2 p3 p4 a1 a3
    let p6 := of_not_ne (fun hu => cl130 hu p5 a2)
    let p7 := fun hu => cl280 hu p6
    let p8 := fun hu => cl529 a0 hu
    let p9 := of_not_ne (fun hu => cl54 p7 hu p8)
    let p10 := fun hu => cl167 hu p9
    let p11 := fun hu => cl337 hu p6
    let p12 := of_not_ne (fun hu => cl86 p11 a3 hu)
    let p13 := of_not_ne (fun hu => cl536 p12 a1 hu)
    let p14 := of_not_ne (fun hu => cl542 p13 a1 hu p3)
    let p15 := fun hu => cl266 hu p14
    let p16 := fun hu => cl259 hu p13
    let p17 := fun hu => cl413 hu p10 p1 p8
    let p18 := of_not_ne (fun hu => cl393 a0 p15 p16 p17 hu)
    let p19 := fun hu => cl174 hu p18
    let p20 := of_not_ne (fun hu => cl6 hu p10 p19)
    let p21 := of_not_ne (fun hu => cl38 p16 hu a1)
    let p22 := fun hu => cl251 hu p21
    let p23 := of_not_ne (fun hu => cl34 hu p22 p17)
    cl163 p20 p23
  have cl546 : col 13 = 1 → col 8 ≠ 1 → col 25 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl167 hu a0
    let p1 := fun hu => cl284 a0 hu
    let p2 := fun hu => cl444 a0 hu
    let p3 := of_not_ne (fun hu => cl150 hu p1 p2)
    let p4 := fun hu => cl355 hu p3
    let p5 := of_not_ne (fun hu => cl102 p4 a2 hu)
    let p6 := fun hu => cl174 hu p5
    let p7 := of_not_ne (fun hu => cl6 hu p0 p6)
    let p8 := fun hu => cl169 p7 hu
    let p9 := fun hu => cl510 p8 hu a3
    let p10 := fun hu => cl212 hu a0
    let p11 := of_not_ne (fun hu => cl18 p9 p10 hu)
    let p12 := fun hu => cl163 p7 hu
    let p13 := of_not_ne (fun hu => cl34 p12 a1 hu)
    cl210 p11 p13
  have cl547 : col 9 ≠ 2 → col 32 ≠ 2 → col 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl545 hu a0 a1 a2
    let p1 := fun hu => cl493 hu
    let p2 := of_not_ne (fun hu => cl14 p0 hu p1)
    let p3 := fun hu => cl176 hu p2
    let p4 := fun hu => cl543 hu a1 a2
    let p5 := fun hu => cl185 p2 hu
    let p6 := fun hu => cl503 hu p5 p4 a1
    let p7 := fun hu => cl188 p2 hu
    let p8 := of_not_ne (fun hu => cl521 hu a2 p6 p7 a0 a1)
    let p9 := fun hu => cl259 hu p8
    let p10 := of_not_ne (fun hu => cl38 p9 hu a0)
    let p11 := fun hu => cl251 hu p10
    let p12 := fun hu => cl194 p2 hu
    let p13 := fun hu => cl546 hu p11 p12 a1
    let p14 := fun hu => cl533 hu
    let p15 := of_not_ne (fun hu => cl54 hu p13 p14)
    let p16 := fun hu => cl280 p15 hu
    let p17 := of_not_ne (fun hu => cl130 p16 hu a1)
    let p18 := fun hu => cl353 hu p17
    let p19 := of_not_ne (fun hu => cl98 p4 p18 hu)
    let p20 := fun hu => cl211 hu p15
    let p21 := of_not_ne (fun hu => cl421 p2 hu)
    let p22 := fun hu => cl248 hu p21
    let p23 := of_not_ne (fun hu => cl401 p19 p20 p22 hu)
    let p24 := fun hu => cl183 hu p23
    let p25 := of_not_ne (fun hu => cl10 hu p3 p24)
    let p26 := fun hu => cl178 p25 hu
    let p27 := fun hu => cl277 p8 hu
    let p28 := fun hu => cl366 p23 hu
    let p29 := of_not_ne (fun hu => cl146 p27 hu p28)
    let p30 := fun hu => cl350 hu p29
    let p31 := fun hu => cl274 p8 hu
    let p32 := of_not_ne (fun hu => cl86 p31 a2 hu)
    let p33 := fun hu => cl336 p32 hu
    cl94 p26 p30 p33
  have cl548 : col 13 = 0 → col 4 ≠ 0 → col 9 = 2 → col 24 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a4)
    let p2 := fun hu => cl353 hu p1
    let p3 := of_not_ne (fun hu => cl98 a3 p2 hu)
    let p4 := fun hu => cl216 hu p3
    let p5 := of_not_ne (fun hu => cl18 a1 hu p4)
    let p6 := fun hu => cl209 p5 hu
    let p7 := fun hu => cl252 hu a2
    let p8 := of_not_ne (fun hu => cl34 hu p6 p7)
    let p9 := fun hu => cl253 p8 hu
    let p10 := fun hu => cl272 hu p1
    let p11 := of_not_ne (fun hu => cl540 a2 p10 a0 hu)
    let p12 := fun hu => cl184 hu p11
    let p13 := fun hu => cl56 a0 hu
    let p14 := fun hu => cl492 p13 hu
    let p15 := of_not_ne (fun hu => cl14 p12 hu p14)
    let p16 := of_not_ne (fun hu => cl421 p15 hu)
    let p17 := fun hu => cl248 hu p16
    let p18 := of_not_ne (fun hu => cl401 p3 a1 p17 hu)
    let p19 := fun hu => cl366 p18 hu
    let p20 := of_not_ne (fun hu => cl146 p9 hu p19)
    let p21 := fun hu => cl278 hu p20
    let p22 := fun hu => cl261 a2 hu
    let p23 := of_not_ne (fun hu => cl50 hu p21 p22)
    let p24 := fun hu => cl176 hu p15
    let p25 := fun hu => cl183 hu p18
    let p26 := of_not_ne (fun hu => cl10 hu p24 p25)
    let p27 := fun hu => cl178 p26 hu
    let p28 := fun hu => cl350 hu p20
    let p29 := of_not_ne (fun hu => cl94 p27 p28 hu)
    let p30 := fun hu => cl336 hu p29
    cl415 p23 p10 p0 p30
  have cl549 : col 25 = 1 → col 11 ≠ 0 → col 6 ≠ 1 → col 9 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl194 hu a0
    let p1 := fun hu => cl493 hu
    let p2 := of_not_ne (fun hu => cl14 hu p0 p1)
    let p3 := fun hu => cl40 hu a3
    let p4 := fun hu => cl252 hu a3
    let p5 := fun hu => cl105 a0 hu
    let p6 := of_not_ne (fun hu => cl393 p2 hu p3 p4 p5)
    let p7 := fun hu => cl266 p6 hu
    let p8 := fun hu => cl184 p2 hu
    let p9 := of_not_ne (fun hu => cl26 p8 a2 hu)
    let p10 := fun hu => cl237 p9 hu
    cl46 a1 p7 p10
  have cl550 : col 4 ≠ 0 → col 9 = 2 → col 24 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl548 hu a0 a1 a2 a3
    let p1 := fun hu => cl532 a2 hu
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl281 p2 hu
    let p4 := of_not_ne (fun hu => cl130 hu p3 a3)
    let p5 := fun hu => cl271 hu p4
    let p6 := fun hu => cl167 hu p2
    let p7 := fun hu => cl284 p2 hu
    let p8 := fun hu => cl252 hu a1
    let p9 := fun hu => cl442 p8 hu
    let p10 := of_not_ne (fun hu => cl150 hu p7 p9)
    let p11 := fun hu => cl355 hu p10
    let p12 := of_not_ne (fun hu => cl486 p1 hu p0 a0 a3)
    let p13 := fun hu => cl239 hu p12
    let p14 := fun hu => cl549 hu p5 p13 a1
    let p15 := of_not_ne (fun hu => cl102 p11 p14 hu)
    let p16 := fun hu => cl174 hu p15
    let p17 := of_not_ne (fun hu => cl6 hu p6 p16)
    let p18 := fun hu => cl169 p17 hu
    let p19 := fun hu => cl264 a1 hu
    let p20 := of_not_ne (fun hu => cl82 p18 hu p19)
    let p21 := fun hu => cl191 hu p20
    let p22 := fun hu => cl493 hu
    let p23 := of_not_ne (fun hu => cl14 hu p21 p22)
    let p24 := fun hu => cl187 p23 hu
    let p25 := fun hu => cl258 a1 hu
    let p26 := of_not_ne (fun hu => cl42 p24 hu p25)
    let p27 := fun hu => cl266 p26 hu
    let p28 := fun hu => cl184 p23 hu
    let p29 := of_not_ne (fun hu => cl26 p28 p13 hu)
    let p30 := fun hu => cl237 p29 hu
    cl46 p5 p27 p30
  have cl551 : col 32 ≠ 2 → col 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl547 hu a0 a1)
    let p1 := fun hu => cl543 hu a0 a1
    let p2 := of_not_ne (fun hu => cl550 hu p0 p1 a0)
    let p3 := fun hu => cl211 p2 hu
    let p4 := fun hu => cl533 hu
    let p5 := of_not_ne (fun hu => cl54 p3 hu p4)
    let p6 := fun hu => cl284 p5 hu
    let p7 := fun hu => cl446 hu
    let p8 := of_not_ne (fun hu => cl150 hu p6 p7)
    let p9 := fun hu => cl355 hu p8
    let p10 := of_not_ne (fun hu => cl510 hu p2 a0)
    let p11 := fun hu => cl190 hu p10
    let p12 := fun hu => cl493 hu
    let p13 := of_not_ne (fun hu => cl14 p11 hu p12)
    let p14 := fun hu => cl194 p13 hu
    let p15 := fun hu => cl169 hu p10
    let p16 := fun hu => cl208 p2 hu
    let p17 := fun hu => cl252 hu p0
    let p18 := of_not_ne (fun hu => cl34 p16 hu p17)
    let p19 := fun hu => cl164 hu p18
    let p20 := of_not_ne (fun hu => cl6 p15 p19 hu)
    let p21 := fun hu => cl174 p20 hu
    cl102 p9 p14 p21
  have cl552 : col 9 = 2 → col 10 ≠ 1 → col 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl551 hu a2)
    let p1 := fun hu => cl339 hu p0
    let p2 := of_not_ne (fun hu => cl86 hu a2 p1)
    let p3 := fun hu => cl274 hu p2
    let p4 := fun hu => cl258 a0 hu
    let p5 := of_not_ne (fun hu => cl42 hu a1 p4)
    let p6 := fun hu => cl265 p5 hu
    let p7 := fun hu => cl273 hu p0
    let p8 := of_not_ne (fun hu => cl46 p6 hu p7)
    let p9 := fun hu => cl269 p8 hu
    let p10 := fun hu => cl261 a0 hu
    cl50 p3 p9 p10
  have cl553 : col 27 = 2 → col 7 ≠ 1 → col 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl246 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu a1 p0)
    let p2 := fun hu => cl241 p1 hu
    let p3 := of_not_ne (fun hu => cl551 hu a2)
    let p4 := fun hu => cl354 hu p3
    let p5 := of_not_ne (fun hu => cl98 p2 hu p4)
    let p6 := fun hu => cl215 hu p5
    let p7 := fun hu => cl219 hu a0
    let p8 := of_not_ne (fun hu => cl18 hu p6 p7)
    let p9 := fun hu => cl211 p8 hu
    let p10 := fun hu => cl339 hu p3
    let p11 := of_not_ne (fun hu => cl86 hu a2 p10)
    let p12 := fun hu => cl340 p11 hu
    let p13 := fun hu => cl446 hu
    let p14 := of_not_ne (fun hu => cl150 p12 hu p13)
    let p15 := fun hu => cl284 hu p14
    let p16 := fun hu => cl533 hu
    cl54 p9 p15 p16
  have cl554 : col 3 = 1 → col 21 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl551 hu a1)
    let p1 := fun hu => cl339 hu p0
    let p2 := of_not_ne (fun hu => cl86 hu a1 p1)
    let p3 := fun hu => cl274 hu p2
    let p4 := fun hu => cl191 a0 hu
    let p5 := fun hu => cl340 p2 hu
    let p6 := fun hu => cl446 hu
    let p7 := of_not_ne (fun hu => cl150 p5 hu p6)
    let p8 := fun hu => cl284 hu p7
    let p9 := fun hu => cl533 hu
    let p10 := of_not_ne (fun hu => cl54 hu p8 p9)
    let p11 := fun hu => cl211 hu p10
    let p12 := fun hu => cl166 hu p10
    let p13 := of_not_ne (fun hu => cl421 a0 hu)
    let p14 := fun hu => cl248 hu p13
    let p15 := fun hu => cl553 hu p14 a1
    let p16 := fun hu => cl534 hu p1 p15 p7
    let p17 := fun hu => cl15 hu a0
    let p18 := fun hu => cl462 p4 hu p3 p11 p12 p9 p16 p17
    let p19 := fun hu => cl188 a0 hu
    let p20 := fun hu => cl552 hu p19 a1
    let p21 := of_not_ne (fun hu => cl38 p18 hu p20)
    let p22 := fun hu => cl260 p21 hu
    let p23 := fun hu => cl132 hu p0
    let p24 := of_not_ne (fun hu => cl537 p20 hu p3 p15 p10 p23 p11 a1)
    let p25 := fun hu => cl279 hu p24
    cl50 p3 p22 p25
  have cl555 : col 21 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl551 hu a0)
    let p1 := fun hu => cl339 hu p0
    let p2 := of_not_ne (fun hu => cl86 hu a0 p1)
    let p3 := fun hu => cl274 hu p2
    let p4 := fun hu => cl554 hu a0
    let p5 := fun hu => cl493 hu
    let p6 := of_not_ne (fun hu => cl14 hu p4 p5)
    let p7 := fun hu => cl175 hu p6
    let p8 := fun hu => cl205 p6 hu
    let p9 := of_not_ne (fun hu => cl513 p2 hu p8)
    let p10 := fun hu => cl179 hu p9
    let p11 := of_not_ne (fun hu => cl10 p7 p10 hu)
    let p12 := fun hu => cl183 p11 hu
    let p13 := fun hu => cl340 p2 hu
    let p14 := fun hu => cl446 hu
    let p15 := of_not_ne (fun hu => cl150 p13 hu p14)
    let p16 := fun hu => cl284 hu p15
    let p17 := fun hu => cl533 hu
    let p18 := of_not_ne (fun hu => cl54 hu p16 p17)
    let p19 := fun hu => cl132 hu p0
    let p20 := fun hu => cl184 p6 hu
    let p21 := fun hu => cl211 hu p18
    let p22 := of_not_ne (fun hu => cl541 p3 p12 hu p18 p19 p20 p21 a0)
    let p23 := fun hu => cl266 hu p22
    let p24 := fun hu => cl552 hu p23 a0
    let p25 := fun hu => cl269 p22 hu
    let p26 := of_not_ne (fun hu => cl50 p3 p25 hu)
    let p27 := fun hu => cl279 p26 hu
    cl537 p24 p27 p3 p12 p18 p19 p21 a0
  have cl557 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl339 a0 hu
    let p1 := fun hu => cl89 hu a0
    cl551 p0 p1
  have cl558 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl275 a0 hu
    cl555 p0
  have cl559 : col 23 = 1 → False := fun a0 =>
    let p0 := fun hu => cl335 hu a0
    cl555 p0
  have cl560 : col 32 = 1 → False := fun a0 =>
    let p0 := fun hu => cl133 a0 hu
    let p1 := fun hu => cl338 hu a0
    cl551 p0 p1
  have cl561 : col 37 = 1 → False := fun a0 =>
    let p0 := fun hu => cl341 hu a0
    cl555 p0
  have cl562 : col 37 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl561 hu
    let p1 := fun hu => cl446 hu
    cl150 a0 p0 p1
  have cl563 : col 13 = 0 → False := fun a0 =>
    let p0 := fun hu => cl283 a0 hu
    cl562 p0
  have cl564 : col 25 = 0 → False := fun a0 =>
    let p0 := fun hu => cl355 a0 hu
    cl562 p0
  have cl566 : col 13 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl563 hu
    let p1 := fun hu => cl533 hu
    cl54 p0 a0 p1
  have cl567 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl167 a0 hu
    cl566 p0
  have cl568 : col 4 = 1 → False := fun a0 =>
    let p0 := fun hu => cl212 a0 hu
    cl566 p0
  have cl569 : col 3 = 0 → col 4 ≠ 0 → col 12 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl555 hu)
    let p1 := fun hu => cl568 hu
    let p2 := of_not_ne (fun hu => cl18 a1 p1 hu)
    let p3 := fun hu => cl219 p2 hu
    let p4 := of_not_ne (fun hu => cl448 p0 p3 hu a0 a2)
    let p5 := fun hu => cl254 hu p4
    let p6 := fun hu => cl210 p2 hu
    let p7 := of_not_ne (fun hu => cl34 hu p5 p6)
    let p8 := fun hu => cl250 p7 hu
    let p9 := fun hu => cl558 hu
    let p10 := of_not_ne (fun hu => cl50 a2 p9 hu)
    let p11 := fun hu => cl261 hu p10
    let p12 := of_not_ne (fun hu => cl38 p8 hu p11)
    let p13 := fun hu => cl257 p12 hu
    let p14 := fun hu => cl163 hu p7
    let p15 := fun hu => cl567 hu
    let p16 := of_not_ne (fun hu => cl6 p14 p15 hu)
    let p17 := fun hu => cl174 p16 hu
    cl393 a0 p13 p8 p6 p17
  have cl570 : col 4 ≠ 0 → col 12 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl567 hu
    let p1 := fun hu => cl564 hu
    let p2 := fun hu => cl569 hu a0 a1
    let p3 := fun hu => cl485 a1 hu
    let p4 := of_not_ne (fun hu => cl14 p2 hu p3)
    let p5 := fun hu => cl194 p4 hu
    let p6 := of_not_ne (fun hu => cl102 p1 p5 hu)
    let p7 := fun hu => cl174 hu p6
    let p8 := of_not_ne (fun hu => cl6 hu p0 p7)
    let p9 := fun hu => cl163 p8 hu
    let p10 := fun hu => cl568 hu
    let p11 := of_not_ne (fun hu => cl18 a0 p10 hu)
    let p12 := fun hu => cl210 p11 hu
    let p13 := of_not_ne (fun hu => cl34 p9 hu p12)
    let p14 := fun hu => cl559 hu
    let p15 := of_not_ne (fun hu => cl555 hu)
    let p16 := of_not_ne (fun hu => cl495 p4 hu p15)
    let p17 := fun hu => cl180 p16 hu
    let p18 := of_not_ne (fun hu => cl94 hu p14 p17)
    let p19 := fun hu => cl349 p18 hu
    let p20 := fun hu => cl558 hu
    let p21 := of_not_ne (fun hu => cl50 a1 p20 hu)
    let p22 := fun hu => cl279 p21 hu
    let p23 := of_not_ne (fun hu => cl146 p19 hu p22)
    cl254 p13 p23
  have cl571 : col 2 = 2 → col 12 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl570 hu a1)
    let p1 := fun hu => cl217 p0 hu
    let p2 := fun hu => cl183 a0 hu
    let p3 := of_not_ne (fun hu => cl110 p1 hu p2)
    let p4 := fun hu => cl559 hu
    let p5 := fun hu => cl180 a0 hu
    let p6 := of_not_ne (fun hu => cl94 hu p4 p5)
    let p7 := fun hu => cl349 p6 hu
    let p8 := fun hu => cl558 hu
    let p9 := of_not_ne (fun hu => cl50 a1 p8 hu)
    let p10 := fun hu => cl279 p9 hu
    let p11 := of_not_ne (fun hu => cl146 p7 hu p10)
    cl365 p3 p11
  have cl572 : col 12 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl570 hu a0)
    let p1 := fun hu => cl214 p0 hu
    let p2 := fun hu => cl560 hu
    let p3 := fun hu => cl571 hu a0
    let p4 := of_not_ne (fun hu => cl555 hu)
    let p5 := fun hu => cl495 hu p3 p4
    let p6 := fun hu => cl485 a0 hu
    let p7 := of_not_ne (fun hu => cl14 hu p5 p6)
    let p8 := fun hu => cl184 p7 hu
    let p9 := fun hu => cl557 hu
    let p10 := fun hu => cl424 hu p2 a0 p8 p9
    let p11 := of_not_ne (fun hu => cl98 p1 hu p10)
    let p12 := fun hu => cl242 hu p11
    let p13 := fun hu => cl217 p0 hu
    let p14 := fun hu => cl175 hu p7
    let p15 := of_not_ne (fun hu => cl10 p14 hu p3)
    let p16 := fun hu => cl182 p15 hu
    let p17 := of_not_ne (fun hu => cl110 p13 p16 hu)
    let p18 := fun hu => cl246 hu p17
    let p19 := of_not_ne (fun hu => cl30 hu p12 p18)
    let p20 := fun hu => cl247 p19 hu
    let p21 := fun hu => cl199 p7 hu
    let p22 := fun hu => cl392 hu
    let p23 := of_not_ne (fun hu => cl122 p21 hu p22)
    let p24 := fun hu => cl359 hu p23
    let p25 := fun hu => cl425 hu p7
    let p26 := of_not_ne (fun hu => cl106 hu p24 p25)
    let p27 := fun hu => cl325 hu p26
    let p28 := fun hu => cl384 hu
    let p29 := of_not_ne (fun hu => cl78 p27 hu p28)
    let p30 := fun hu => cl329 p29 hu
    let p31 := fun hu => cl295 hu p26
    let p32 := fun hu => cl196 p7 hu
    let p33 := fun hu => cl391 hu
    let p34 := of_not_ne (fun hu => cl118 p32 hu p33)
    let p35 := fun hu => cl302 hu p34
    let p36 := of_not_ne (fun hu => cl62 p31 p35 hu)
    let p37 := fun hu => cl300 p36 hu
    cl114 p20 p30 p37
  have cl574 : col 9 = 0 → False := fun a0 =>
    let p0 := fun hu => cl259 a0 hu
    cl572 p0
  have cl575 : col 11 = 0 → False := fun a0 =>
    let p0 := fun hu => cl268 a0 hu
    cl572 p0
  have cl576 : col 36 = 0 → False := fun a0 =>
    let p0 := fun hu => cl277 hu a0
    cl572 p0
  have cl577 : col 9 = 2 → col 4 ≠ 0 → col 10 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl570 a1 hu)
    let p1 := fun hu => cl258 a0 hu
    let p2 := of_not_ne (fun hu => cl42 a2 hu p1)
    let p3 := fun hu => cl266 p2 hu
    let p4 := fun hu => cl557 hu
    let p5 := of_not_ne (fun hu => cl415 p0 p3 hu p4)
    let p6 := fun hu => cl352 hu p5
    let p7 := fun hu => cl132 p5 hu
    cl550 a1 a0 p6 p7
  have cl578 : col 9 = 1 → col 8 ≠ 2 → col 3 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl251 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu p0 a1)
    let p2 := fun hu => cl163 hu p1
    let p3 := fun hu => cl567 hu
    let p4 := fun hu => cl190 a2 hu
    let p5 := fun hu => cl263 a0 hu
    let p6 := of_not_ne (fun hu => cl82 p4 p5 hu)
    let p7 := fun hu => cl171 hu p6
    cl6 p2 p3 p7
  have cl579 : col 9 = 2 → col 3 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl572 hu)
    let p1 := fun hu => cl187 a1 hu
    let p2 := fun hu => cl258 a0 hu
    let p3 := of_not_ne (fun hu => cl42 p1 hu p2)
    let p4 := fun hu => cl266 p3 hu
    let p5 := fun hu => cl557 hu
    let p6 := of_not_ne (fun hu => cl415 p0 p4 hu p5)
    let p7 := fun hu => cl190 a1 hu
    let p8 := of_not_ne (fun hu => cl577 a0 hu p1)
    let p9 := of_not_ne (fun hu => cl510 p7 p8 hu)
    cl132 p6 p9
  have cl580 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl574 hu
    let p1 := fun hu => cl579 hu a0
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := of_not_ne (fun hu => cl578 p2 hu a0)
    let p4 := fun hu => cl567 hu
    let p5 := fun hu => cl529 a0 hu
    let p6 := of_not_ne (fun hu => cl413 p3 p4 hu p5)
    let p7 := fun hu => cl217 p6 hu
    let p8 := fun hu => cl576 hu
    let p9 := fun hu => cl255 p3 hu
    let p10 := of_not_ne (fun hu => cl146 p8 hu p9)
    let p11 := fun hu => cl365 hu p10
    let p12 := fun hu => cl575 hu
    let p13 := of_not_ne (fun hu => cl555 hu)
    let p14 := fun hu => cl257 p2 hu
    let p15 := fun hu => cl214 p6 hu
    let p16 := fun hu => cl496 hu p12 p13 p14 p15
    cl110 p7 p11 p16
  have cl581 : col 3 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl580 hu
    let p1 := fun hu => cl493 hu
    cl14 p0 a0 p1
  have cl585 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl191 hu a0
    cl581 p0
  have cl586 : col 25 = 1 → False := fun a0 =>
    let p0 := fun hu => cl194 hu a0
    cl581 p0
  have cl593 : col 2 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl581 hu)
    let p1 := of_not_ne (fun hu => cl555 hu)
    cl495 p0 a0 p1
  have cl594 : col 25 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl564 hu
    let p1 := fun hu => cl586 hu
    cl102 p0 p1 a0
  have cl608 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl183 hu a0
    cl593 p0
  have cl609 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl174 a0 hu
    cl594 p0
  have cl617 : col 1 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl567 hu
    let p1 := fun hu => cl609 hu
    cl6 a0 p0 p1
  have cl619 : col 8 = 0 → False := fun a0 =>
    let p0 := fun hu => cl163 hu a0
    cl617 p0
  have cl620 : col 20 = 0 → False := fun a0 =>
    let p0 := fun hu => cl169 hu a0
    cl617 p0
  have cl622 : col 20 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl620 hu
    let p1 := fun hu => cl585 hu
    cl82 p0 p1 a0
  have cl624 : col 9 = 2 → False := fun a0 =>
    let p0 := fun hu => cl264 a0 hu
    cl622 p0
  have cl625 : col 9 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl574 hu
    let p1 := fun hu => cl624 hu
    cl38 p0 a0 p1
  have cl626 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl251 a0 hu
    cl625 p0
  have cl627 : col 8 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl619 hu
    let p1 := fun hu => cl626 hu
    cl34 p0 p1 a0
  have cl629 : col 4 = 2 → False := fun a0 =>
    let p0 := fun hu => cl210 a0 hu
    cl627 p0
  have cl630 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl255 hu a0
    cl627 p0
  have cl631 : col 4 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl568 hu
    let p1 := fun hu => cl629 hu
    cl18 a0 p0 p1
  have cl635 : col 36 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl576 hu
    let p1 := fun hu => cl630 hu
    cl146 p0 a0 p1
  have cl637 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl217 hu a0
    cl631 p0
  have cl639 : col 27 = 1 → False := fun a0 =>
    let p0 := fun hu => cl365 a0 hu
    cl635 p0
  have cl641 : False := 
    let p0 := fun hu => cl637 hu
    let p1 := fun hu => cl639 hu
    let p2 := fun hu => cl608 hu
    cl110 p0 p1 p2
  exact cl641
