import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27510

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

end PEqualNP.Outside.L_lib_27510

open PEqualNP.Outside.L_lib_27510 in
theorem PEqualNP.Outside.L_lib_27510 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 10), (0, 14), (0, 32), (1, 5), (1, 21), (1, 34), (1, 40), (2, 8), (2, 13), (2, 31), (2, 33), (3, 7), (3, 21), (3, 40), (3, 41), (4, 6), (4, 18), (4, 23), (5, 12), (5, 30), (5, 37), (6, 18), (6, 24), (6, 39), (7, 9), (7, 27), (7, 36), (8, 20), (8, 40), (8, 41), (9, 10), (9, 21), (10, 17), (10, 27), (10, 28), (10, 29), (10, 35), (11, 17), (11, 19), (11, 22), (11, 28), (12, 20), (12, 38), (12, 40), (13, 15), (13, 20), (13, 22), (14, 15), (14, 30), (14, 35), (15, 32), (15, 33), (16, 19), (16, 31), (16, 36), (16, 38), (17, 25), (18, 20), (18, 39), (19, 25), (19, 26), (20, 23), (21, 29), (22, 26), (22, 32), (23, 24), (24, 39), (25, 27), (25, 36), (26, 38), (26, 39), (28, 32), (29, 34), (30, 33), (30, 34), (31, 37), (31, 41), (33, 37), (34, 35), (36, 41), (37, 38)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 6) (col0 18) (col0 n)
  have h : ∀ e ∈ [(0, 10), (0, 14), (0, 32), (1, 5), (1, 21), (1, 34), (1, 40), (2, 8), (2, 13), (2, 31), (2, 33), (3, 7), (3, 21), (3, 40), (3, 41), (4, 6), (4, 18), (4, 23), (5, 12), (5, 30), (5, 37), (6, 18), (6, 24), (6, 39), (7, 9), (7, 27), (7, 36), (8, 20), (8, 40), (8, 41), (9, 10), (9, 21), (10, 17), (10, 27), (10, 28), (10, 29), (10, 35), (11, 17), (11, 19), (11, 22), (11, 28), (12, 20), (12, 38), (12, 40), (13, 15), (13, 20), (13, 22), (14, 15), (14, 30), (14, 35), (15, 32), (15, 33), (16, 19), (16, 31), (16, 36), (16, 38), (17, 25), (18, 20), (18, 39), (19, 25), (19, 26), (20, 23), (21, 29), (22, 26), (22, 32), (23, 24), (24, 39), (25, 27), (25, 36), (26, 38), (26, 39), (28, 32), (29, 34), (30, 33), (30, 34), (31, 37), (31, 41), (33, 37), (34, 35), (36, 41), (37, 38)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 6) (col0 18) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 6 = 0 := perm_left (col0 6) (col0 18)
  have cv0 : col 18 = 1 := perm_right (col0 6) (col0 18) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e80 := (peel h).1
  have cl0 : col 6 ≠ 0 → False := fun h => h cu0
  have cl1 : col 18 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl9 : col 1 = 1 → col 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl11 : col 2 = 0 → col 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl12 : col 2 = 0 → col 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl13 : col 2 = 1 → col 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl16 : col 3 = 0 → col 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl23 : col 5 = 0 → col 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl25 : col 5 = 1 → col 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl31 : col 7 = 0 → col 7 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl32 : col 7 = 0 → col 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl43 : col 10 = 0 → col 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl44 : col 10 = 0 → col 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl45 : col 10 = 1 → col 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl49 : col 11 = 1 → col 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl60 : col 14 = 0 → col 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl68 : col 16 = 0 → col 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl69 : col 16 = 1 → col 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl103 : col 25 = 0 → col 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl104 : col 25 = 0 → col 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl124 : col 30 = 0 → col 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl127 : col 31 = 0 → col 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl135 : col 33 = 0 → col 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl148 : col 36 = 0 → col 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl151 : col 37 = 0 → col 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl152 : col 37 = 0 → col 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl155 : col 38 = 0 → col 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl164 : col 40 = 0 → col 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 0 = 0 → col 10 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl171 : col 0 = 1 → col 10 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl172 : col 0 = 2 → col 10 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl173 : col 0 = 0 → col 14 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl174 : col 0 = 1 → col 14 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl175 : col 0 = 2 → col 14 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl176 : col 0 = 0 → col 32 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl177 : col 0 = 1 → col 32 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl178 : col 0 = 2 → col 32 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl179 : col 1 = 0 → col 5 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl180 : col 1 = 1 → col 5 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl181 : col 1 = 2 → col 5 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl182 : col 1 = 0 → col 21 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl183 : col 1 = 1 → col 21 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl184 : col 1 = 2 → col 21 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl185 : col 1 = 0 → col 34 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl186 : col 1 = 1 → col 34 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl187 : col 1 = 2 → col 34 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl188 : col 1 = 0 → col 40 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl189 : col 1 = 1 → col 40 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl190 : col 1 = 2 → col 40 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl191 : col 2 = 0 → col 8 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl192 : col 2 = 1 → col 8 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl193 : col 2 = 2 → col 8 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl194 : col 2 = 0 → col 13 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl195 : col 2 = 1 → col 13 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl196 : col 2 = 2 → col 13 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl197 : col 2 = 0 → col 31 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl198 : col 2 = 1 → col 31 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl199 : col 2 = 2 → col 31 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl200 : col 2 = 0 → col 33 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl201 : col 2 = 1 → col 33 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl202 : col 2 = 2 → col 33 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl203 : col 3 = 0 → col 7 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl204 : col 3 = 1 → col 7 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl205 : col 3 = 2 → col 7 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl206 : col 3 = 0 → col 21 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl207 : col 3 = 1 → col 21 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl208 : col 3 = 2 → col 21 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl209 : col 3 = 0 → col 40 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl210 : col 3 = 1 → col 40 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl211 : col 3 = 2 → col 40 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl212 : col 3 = 0 → col 41 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl213 : col 3 = 1 → col 41 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl214 : col 3 = 2 → col 41 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl215 : col 4 = 0 → col 6 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl219 : col 4 = 1 → col 18 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl223 : col 4 = 2 → col 23 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl224 : col 5 = 0 → col 12 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl225 : col 5 = 1 → col 12 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl226 : col 5 = 2 → col 12 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl227 : col 5 = 0 → col 30 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl228 : col 5 = 1 → col 30 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl229 : col 5 = 2 → col 30 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl230 : col 5 = 0 → col 37 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl231 : col 5 = 1 → col 37 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl232 : col 5 = 2 → col 37 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl236 : col 6 = 0 → col 24 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl239 : col 6 = 0 → col 39 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl242 : col 7 = 0 → col 9 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl243 : col 7 = 1 → col 9 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl244 : col 7 = 2 → col 9 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl245 : col 7 = 0 → col 27 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl246 : col 7 = 1 → col 27 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl247 : col 7 = 2 → col 27 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl248 : col 7 = 0 → col 36 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl249 : col 7 = 1 → col 36 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl250 : col 7 = 2 → col 36 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl253 : col 8 = 2 → col 20 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl254 : col 8 = 0 → col 40 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl255 : col 8 = 1 → col 40 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl257 : col 8 = 0 → col 41 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl258 : col 8 = 1 → col 41 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl259 : col 8 = 2 → col 41 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl260 : col 9 = 0 → col 10 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl261 : col 9 = 1 → col 10 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl262 : col 9 = 2 → col 10 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl263 : col 9 = 0 → col 21 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl264 : col 9 = 1 → col 21 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl265 : col 9 = 2 → col 21 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl266 : col 10 = 0 → col 17 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl267 : col 10 = 1 → col 17 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl268 : col 10 = 2 → col 17 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl269 : col 10 = 0 → col 27 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl270 : col 10 = 1 → col 27 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl271 : col 10 = 2 → col 27 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl272 : col 10 = 0 → col 28 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl273 : col 10 = 1 → col 28 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl274 : col 10 = 2 → col 28 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl275 : col 10 = 0 → col 29 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl276 : col 10 = 1 → col 29 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl277 : col 10 = 2 → col 29 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl278 : col 10 = 0 → col 35 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl279 : col 10 = 1 → col 35 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl280 : col 10 = 2 → col 35 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl281 : col 11 = 0 → col 17 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl282 : col 11 = 1 → col 17 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl283 : col 11 = 2 → col 17 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl284 : col 11 = 0 → col 19 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl285 : col 11 = 1 → col 19 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl286 : col 11 = 2 → col 19 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl287 : col 11 = 0 → col 22 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl288 : col 11 = 1 → col 22 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl289 : col 11 = 2 → col 22 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl290 : col 11 = 0 → col 28 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl291 : col 11 = 1 → col 28 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl292 : col 11 = 2 → col 28 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl295 : col 12 = 2 → col 20 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl296 : col 12 = 0 → col 38 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl297 : col 12 = 1 → col 38 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl299 : col 12 = 0 → col 40 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl300 : col 12 = 1 → col 40 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl302 : col 13 = 0 → col 15 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl303 : col 13 = 1 → col 15 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl307 : col 13 = 2 → col 20 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl308 : col 13 = 0 → col 22 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl309 : col 13 = 1 → col 22 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl311 : col 14 = 0 → col 15 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl312 : col 14 = 1 → col 15 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl313 : col 14 = 2 → col 15 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl314 : col 14 = 0 → col 30 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl315 : col 14 = 1 → col 30 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl316 : col 14 = 2 → col 30 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl317 : col 14 = 0 → col 35 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl318 : col 14 = 1 → col 35 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl319 : col 14 = 2 → col 35 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl320 : col 15 = 0 → col 32 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl321 : col 15 = 1 → col 32 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl322 : col 15 = 2 → col 32 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl323 : col 15 = 0 → col 33 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl324 : col 15 = 1 → col 33 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl325 : col 15 = 2 → col 33 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl326 : col 16 = 0 → col 19 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl327 : col 16 = 1 → col 19 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl328 : col 16 = 2 → col 19 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl329 : col 16 = 0 → col 31 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl330 : col 16 = 1 → col 31 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl331 : col 16 = 2 → col 31 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl332 : col 16 = 0 → col 36 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl333 : col 16 = 1 → col 36 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl334 : col 16 = 2 → col 36 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl335 : col 16 = 0 → col 38 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl336 : col 16 = 1 → col 38 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl337 : col 16 = 2 → col 38 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl338 : col 17 = 0 → col 25 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl339 : col 17 = 1 → col 25 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl340 : col 17 = 2 → col 25 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl342 : col 18 = 1 → col 20 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl345 : col 18 = 1 → col 39 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl347 : col 19 = 0 → col 25 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl348 : col 19 = 1 → col 25 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl349 : col 19 = 2 → col 25 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl350 : col 19 = 0 → col 26 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl351 : col 19 = 1 → col 26 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl353 : col 20 = 0 → col 23 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl356 : col 21 = 0 → col 29 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl357 : col 21 = 1 → col 29 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl358 : col 21 = 2 → col 29 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl359 : col 22 = 0 → col 26 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl360 : col 22 = 1 → col 26 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl362 : col 22 = 0 → col 32 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl363 : col 22 = 1 → col 32 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl364 : col 22 = 2 → col 32 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl366 : col 23 = 1 → col 24 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl370 : col 24 = 2 → col 39 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl371 : col 25 = 0 → col 27 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl372 : col 25 = 1 → col 27 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl373 : col 25 = 2 → col 27 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl374 : col 25 = 0 → col 36 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl375 : col 25 = 1 → col 36 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl376 : col 25 = 2 → col 36 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl377 : col 26 = 0 → col 38 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl378 : col 26 = 1 → col 38 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl379 : col 26 = 2 → col 38 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl382 : col 26 = 2 → col 39 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl383 : col 28 = 0 → col 32 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl384 : col 28 = 1 → col 32 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl385 : col 28 = 2 → col 32 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl386 : col 29 = 0 → col 34 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl387 : col 29 = 1 → col 34 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl388 : col 29 = 2 → col 34 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl389 : col 30 = 0 → col 33 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl390 : col 30 = 1 → col 33 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl391 : col 30 = 2 → col 33 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl392 : col 30 = 0 → col 34 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl393 : col 30 = 1 → col 34 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl394 : col 30 = 2 → col 34 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl395 : col 31 = 0 → col 37 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl396 : col 31 = 1 → col 37 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl397 : col 31 = 2 → col 37 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl398 : col 31 = 0 → col 41 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl399 : col 31 = 1 → col 41 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl400 : col 31 = 2 → col 41 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl401 : col 33 = 0 → col 37 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl402 : col 33 = 1 → col 37 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl403 : col 33 = 2 → col 37 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl404 : col 34 = 0 → col 35 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl405 : col 34 = 1 → col 35 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl406 : col 34 = 2 → col 35 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl407 : col 36 = 0 → col 41 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl408 : col 36 = 1 → col 41 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl409 : col 36 = 2 → col 41 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl410 : col 37 = 0 → col 38 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl411 : col 37 = 1 → col 38 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl412 : col 37 = 2 → col 38 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl417 : col 4 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl215 a0 p0
  have cl418 : col 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl219 a0 p0
  have cl419 : col 4 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl418 hu
    cl18 p0 p1 a0
  have cl420 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl223 hu a0
    cl419 p0
  have cl421 : col 24 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl236 p0 a0
  have cl422 : col 39 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl239 p0 a0
  have cl423 : col 20 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl342 p0 a0
  have cl424 : col 39 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl345 p0 a0
  have cl425 : col 39 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl422 hu
    let p1 := fun hu => cl424 hu
    cl158 p0 p1 a0
  have cl426 : col 24 = 2 → False := fun a0 =>
    let p0 := fun hu => cl370 a0 hu
    cl425 p0
  have cl427 : col 24 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl421 hu
    let p1 := fun hu => cl426 hu
    cl98 p0 a0 p1
  have cl428 : col 23 = 1 → False := fun a0 =>
    let p0 := fun hu => cl366 a0 hu
    cl427 p0
  have cl429 : col 23 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl428 hu
    let p1 := fun hu => cl420 hu
    cl94 a0 p0 p1
  have cl430 : col 20 = 0 → False := fun a0 =>
    let p0 := fun hu => cl353 a0 hu
    cl429 p0
  have cl431 : col 20 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl423 hu
    cl82 p0 p1 a0
  have cl432 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl253 a0 hu
    cl431 p0
  have cl433 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl295 a0 hu
    cl431 p0
  have cl434 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl307 a0 hu
    cl431 p0
  have cl435 : col 26 = 2 → False := fun a0 =>
    let p0 := fun hu => cl382 a0 hu
    cl425 p0
  have cl436 : col 30 = 0 → col 14 ≠ 2 → col 2 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl314 hu a0
    let p1 := of_not_ne (fun hu => cl58 p0 hu a1)
    let p2 := fun hu => cl312 p1 hu
    let p3 := fun hu => cl389 a0 hu
    let p4 := of_not_ne (fun hu => cl134 p3 a3 hu)
    let p5 := fun hu => cl325 hu p4
    let p6 := of_not_ne (fun hu => cl62 hu p2 p5)
    let p7 := fun hu => cl302 hu p6
    let p8 := fun hu => cl202 hu p4
    let p9 := of_not_ne (fun hu => cl10 a2 hu p8)
    let p10 := fun hu => cl195 p9 hu
    let p11 := fun hu => cl434 hu
    cl54 p7 p10 p11
  have cl438 : col 7 = 1 → col 21 ≠ 1 → col 29 ≠ 0 → col 10 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl243 a0 hu
    let p1 := fun hu => cl204 hu a0
    let p2 := of_not_ne (fun hu => cl14 hu p1 a4)
    let p3 := fun hu => cl206 p2 hu
    let p4 := of_not_ne (fun hu => cl86 p3 a1 hu)
    let p5 := fun hu => cl265 hu p4
    let p6 := of_not_ne (fun hu => cl38 hu p0 p5)
    let p7 := fun hu => cl260 p6 hu
    let p8 := fun hu => cl358 p4 hu
    let p9 := of_not_ne (fun hu => cl118 a2 hu p8)
    let p10 := fun hu => cl276 hu p9
    cl42 p7 p10 a3
  have cl439 : col 10 = 0 → col 27 ≠ 2 → col 22 ≠ 0 → col 25 ≠ 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl269 a0 hu
    let p1 := of_not_ne (fun hu => cl110 p0 hu a1)
    let p2 := fun hu => cl372 hu p1
    let p3 := of_not_ne (fun hu => cl102 a3 p2 hu)
    let p4 := fun hu => cl349 hu p3
    let p5 := of_not_ne (fun hu => cl78 hu a4 p4)
    let p6 := fun hu => cl350 p5 hu
    let p7 := fun hu => cl435 hu
    let p8 := of_not_ne (fun hu => cl106 p6 hu p7)
    let p9 := fun hu => cl360 hu p8
    let p10 := fun hu => cl284 hu p5
    let p11 := fun hu => cl266 a0 hu
    let p12 := fun hu => cl340 hu p3
    let p13 := of_not_ne (fun hu => cl70 p11 hu p12)
    let p14 := fun hu => cl282 hu p13
    let p15 := of_not_ne (fun hu => cl46 p10 p14 hu)
    let p16 := fun hu => cl289 p15 hu
    cl90 a2 p9 p16
  have cl440 : col 33 = 2 → col 30 ≠ 0 → col 34 ≠ 2 → col 10 ≠ 2 → col 25 ≠ 0 → col 7 ≠ 0 → col 19 ≠ 1 → col 2 ≠ 0 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl391 hu a0
    let p1 := of_not_ne (fun hu => cl122 a1 hu p0)
    let p2 := fun hu => cl393 p1 hu
    let p3 := of_not_ne (fun hu => cl138 hu p2 a2)
    let p4 := fun hu => cl185 hu p3
    let p5 := of_not_ne (fun hu => cl6 p4 hu a8)
    let p6 := fun hu => cl183 p5 hu
    let p7 := fun hu => cl386 hu p3
    let p8 := fun hu => cl438 hu p6 p7 a3 a9
    let p9 := of_not_ne (fun hu => cl30 a5 p8 hu)
    let p10 := fun hu => cl247 p9 hu
    let p11 := fun hu => cl202 hu a0
    let p12 := of_not_ne (fun hu => cl10 a7 hu p11)
    let p13 := fun hu => cl195 p12 hu
    let p14 := fun hu => cl434 hu
    let p15 := of_not_ne (fun hu => cl54 hu p13 p14)
    let p16 := fun hu => cl308 p15 hu
    let p17 := fun hu => cl439 hu p10 p16 a4 a6
    let p18 := of_not_ne (fun hu => cl42 p17 hu a3)
    let p19 := fun hu => cl261 hu p18
    let p20 := fun hu => cl244 p9 hu
    let p21 := of_not_ne (fun hu => cl38 hu p19 p20)
    let p22 := fun hu => cl263 p21 hu
    let p23 := fun hu => cl276 p18 hu
    let p24 := of_not_ne (fun hu => cl118 p7 p23 hu)
    let p25 := fun hu => cl358 hu p24
    cl86 p22 p6 p25
  have cl441 : col 1 = 0 → col 30 ≠ 0 → col 34 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl185 a0 hu
    let p1 := of_not_ne (fun hu => cl138 p0 hu a2)
    let p2 := fun hu => cl393 hu p1
    let p3 := fun hu => cl179 a0 hu
    let p4 := of_not_ne (fun hu => cl22 p3 a3 hu)
    let p5 := fun hu => cl229 p4 hu
    cl122 a1 p2 p5
  have cl442 : col 10 = 1 → col 9 ≠ 2 → col 29 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl261 hu a0
    let p1 := of_not_ne (fun hu => cl38 hu p0 a1)
    let p2 := fun hu => cl263 p1 hu
    let p3 := fun hu => cl276 a0 hu
    let p4 := of_not_ne (fun hu => cl118 a2 p3 hu)
    let p5 := fun hu => cl358 hu p4
    cl86 p2 a3 p5
  have cl443 : col 35 = 2 → col 25 ≠ 0 → col 7 ≠ 0 → col 19 ≠ 1 → col 2 ≠ 0 → col 33 ≠ 1 → col 5 ≠ 1 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl319 hu a0
    let p1 := fun hu => cl436 hu p0 a4 a5
    let p2 := fun hu => cl406 hu a0
    let p3 := fun hu => cl441 hu p1 p2 a6
    let p4 := of_not_ne (fun hu => cl6 p3 hu a7)
    let p5 := fun hu => cl183 p4 hu
    let p6 := fun hu => cl186 p4 hu
    let p7 := of_not_ne (fun hu => cl138 hu p6 p2)
    let p8 := fun hu => cl386 hu p7
    let p9 := fun hu => cl280 hu a0
    let p10 := fun hu => cl438 hu p5 p8 p9 a8
    let p11 := of_not_ne (fun hu => cl30 a2 p10 hu)
    let p12 := fun hu => cl244 p11 hu
    let p13 := fun hu => cl442 hu p12 p8 p5
    let p14 := of_not_ne (fun hu => cl42 hu p13 p9)
    let p15 := fun hu => cl272 p14 hu
    let p16 := fun hu => cl247 p11 hu
    let p17 := of_not_ne (fun hu => cl439 p14 p16 hu a1 a3)
    let p18 := fun hu => cl362 p17 hu
    let p19 := fun hu => cl440 hu p1 p2 p9 a1 a2 a3 a4 a7 a8
    let p20 := of_not_ne (fun hu => cl134 hu a5 p19)
    let p21 := fun hu => cl323 hu p20
    let p22 := fun hu => cl308 hu p17
    let p23 := fun hu => cl434 hu
    let p24 := of_not_ne (fun hu => cl54 p22 hu p23)
    let p25 := fun hu => cl303 p24 hu
    let p26 := of_not_ne (fun hu => cl62 p21 p25 hu)
    let p27 := fun hu => cl322 p26 hu
    let p28 := of_not_ne (fun hu => cl130 p18 hu p27)
    let p29 := fun hu => cl384 hu p28
    let p30 := fun hu => cl287 hu p17
    let p31 := fun hu => cl266 p14 hu
    let p32 := fun hu => cl269 p14 hu
    let p33 := of_not_ne (fun hu => cl110 p32 hu p16)
    let p34 := fun hu => cl372 hu p33
    let p35 := of_not_ne (fun hu => cl102 a1 p34 hu)
    let p36 := fun hu => cl340 hu p35
    let p37 := of_not_ne (fun hu => cl70 p31 hu p36)
    let p38 := fun hu => cl282 hu p37
    let p39 := of_not_ne (fun hu => cl46 p30 p38 hu)
    let p40 := fun hu => cl292 p39 hu
    cl114 p15 p29 p40
  have cl444 : col 10 = 0 → col 15 ≠ 0 → col 27 ≠ 2 → col 25 ≠ 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl272 a0 hu
    let p1 := of_not_ne (fun hu => cl439 a0 a2 hu a3 a4)
    let p2 := fun hu => cl362 p1 hu
    let p3 := fun hu => cl308 hu p1
    let p4 := fun hu => cl434 hu
    let p5 := of_not_ne (fun hu => cl54 p3 hu p4)
    let p6 := fun hu => cl303 p5 hu
    let p7 := of_not_ne (fun hu => cl62 a1 p6 hu)
    let p8 := fun hu => cl322 p7 hu
    let p9 := of_not_ne (fun hu => cl130 p2 hu p8)
    let p10 := fun hu => cl384 hu p9
    let p11 := fun hu => cl287 hu p1
    let p12 := fun hu => cl266 a0 hu
    let p13 := fun hu => cl269 a0 hu
    let p14 := of_not_ne (fun hu => cl110 p13 hu a2)
    let p15 := fun hu => cl372 hu p14
    let p16 := of_not_ne (fun hu => cl102 a3 p15 hu)
    let p17 := fun hu => cl340 hu p16
    let p18 := of_not_ne (fun hu => cl70 p12 hu p17)
    let p19 := fun hu => cl282 hu p18
    let p20 := of_not_ne (fun hu => cl46 p11 p19 hu)
    let p21 := fun hu => cl292 p20 hu
    cl114 p0 p10 p21
  have cl445 : col 11 = 0 → col 17 ≠ 2 → col 25 ≠ 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl281 a0 hu
    let p1 := of_not_ne (fun hu => cl70 p0 hu a1)
    let p2 := fun hu => cl339 p1 hu
    let p3 := fun hu => cl284 a0 hu
    let p4 := of_not_ne (fun hu => cl78 p3 a3 hu)
    let p5 := fun hu => cl349 p4 hu
    cl102 a2 p2 p5
  have cl446 : col 11 = 1 → col 32 ≠ 1 → col 28 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl288 a0 hu
    let p1 := fun hu => cl291 a0 hu
    let p2 := of_not_ne (fun hu => cl114 hu p1 a2)
    let p3 := fun hu => cl383 p2 hu
    let p4 := of_not_ne (fun hu => cl130 p3 a1 hu)
    let p5 := fun hu => cl364 hu p4
    let p6 := of_not_ne (fun hu => cl90 hu p0 p5)
    let p7 := fun hu => cl308 hu p6
    let p8 := fun hu => cl322 hu p4
    let p9 := of_not_ne (fun hu => cl62 a3 hu p8)
    let p10 := fun hu => cl303 hu p9
    let p11 := fun hu => cl434 hu
    cl54 p7 p10 p11
  have cl447 : col 14 = 0 → col 27 ≠ 2 → col 10 ≠ 1 → col 25 ≠ 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl311 a0 hu
    let p1 := fun hu => cl444 hu p0 a1 a3 a4
    let p2 := of_not_ne (fun hu => cl42 p1 a2 hu)
    let p3 := fun hu => cl268 p2 hu
    let p4 := fun hu => cl445 hu p3 a3 a4
    let p5 := fun hu => cl173 hu a0
    let p6 := fun hu => cl172 hu p2
    let p7 := of_not_ne (fun hu => cl2 p5 hu p6)
    let p8 := fun hu => cl177 p7 hu
    let p9 := fun hu => cl274 p2 hu
    let p10 := fun hu => cl446 hu p8 p9 p0
    let p11 := of_not_ne (fun hu => cl46 p4 p10 hu)
    let p12 := fun hu => cl286 p11 hu
    let p13 := of_not_ne (fun hu => cl78 hu a4 p12)
    let p14 := fun hu => cl350 p13 hu
    let p15 := fun hu => cl435 hu
    let p16 := of_not_ne (fun hu => cl106 p14 hu p15)
    let p17 := fun hu => cl360 hu p16
    let p18 := fun hu => cl289 p11 hu
    let p19 := of_not_ne (fun hu => cl90 hu p17 p18)
    let p20 := fun hu => cl308 hu p19
    let p21 := fun hu => cl434 hu
    let p22 := of_not_ne (fun hu => cl54 p20 hu p21)
    let p23 := fun hu => cl303 p22 hu
    let p24 := fun hu => cl362 p19 hu
    let p25 := of_not_ne (fun hu => cl130 p24 p8 hu)
    let p26 := fun hu => cl322 hu p25
    cl62 p0 p23 p26
  have cl448 : col 13 = 1 → col 15 ≠ 2 → col 2 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl303 a0 hu
    let p1 := of_not_ne (fun hu => cl62 hu p0 a1)
    let p2 := fun hu => cl323 p1 hu
    let p3 := fun hu => cl195 hu a0
    let p4 := of_not_ne (fun hu => cl10 a2 p3 hu)
    let p5 := fun hu => cl202 p4 hu
    cl134 p2 a3 p5
  have cl449 : col 11 = 2 → col 22 ≠ 0 → col 19 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl286 a0 hu
    let p1 := of_not_ne (fun hu => cl78 hu a2 p0)
    let p2 := fun hu => cl350 p1 hu
    let p3 := fun hu => cl289 a0 hu
    let p4 := of_not_ne (fun hu => cl90 a1 hu p3)
    let p5 := fun hu => cl360 p4 hu
    let p6 := fun hu => cl435 hu
    cl106 p2 p5 p6
  have cl450 : col 27 ≠ 2 → col 35 = 1 → col 25 ≠ 0 → col 19 ≠ 1 → col 2 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl279 hu a1
    let p1 := fun hu => cl447 hu a0 p0 a2 a3
    let p2 := fun hu => cl318 hu a1
    let p3 := of_not_ne (fun hu => cl58 p1 p2 hu)
    let p4 := fun hu => cl313 p3 hu
    let p5 := fun hu => cl448 hu p4 a4 a5
    let p6 := fun hu => cl434 hu
    let p7 := of_not_ne (fun hu => cl54 hu p5 p6)
    let p8 := fun hu => cl308 p7 hu
    let p9 := fun hu => cl439 hu a0 p8 a2 a3
    let p10 := of_not_ne (fun hu => cl42 p9 p0 hu)
    let p11 := fun hu => cl268 p10 hu
    let p12 := fun hu => cl445 hu p11 a2 a3
    let p13 := fun hu => cl302 p7 hu
    let p14 := of_not_ne (fun hu => cl62 p13 hu p4)
    let p15 := fun hu => cl321 p14 hu
    let p16 := fun hu => cl274 p10 hu
    let p17 := fun hu => cl446 hu p15 p16 p13
    let p18 := fun hu => cl449 hu p8 a3
    cl46 p12 p17 p18
  have cl451 : col 34 = 0 → col 21 ≠ 1 → col 35 ≠ 2 → col 25 ≠ 0 → col 7 ≠ 0 → col 19 ≠ 1 → col 2 ≠ 0 → col 33 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl386 hu a0
    let p1 := fun hu => cl404 a0 hu
    let p2 := of_not_ne (fun hu => cl142 p1 hu a2)
    let p3 := of_not_ne (fun hu => cl450 hu p2 a3 a5 a6 a7)
    let p4 := fun hu => cl271 hu p3
    let p5 := fun hu => cl438 hu a1 p0 p4 a8
    let p6 := fun hu => cl247 hu p3
    cl30 a4 p5 p6
  have cl452 : col 15 = 1 → col 32 ≠ 2 → col 14 ≠ 0 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl321 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu p0 a1)
    let p2 := fun hu => cl176 hu p1
    let p3 := fun hu => cl312 hu a0
    let p4 := of_not_ne (fun hu => cl58 a2 p3 hu)
    let p5 := fun hu => cl175 hu p4
    cl2 p2 a3 p5
  have cl453 : col 14 ≠ 2 → col 14 ≠ 0 → col 30 ≠ 2 → col 2 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl436 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl58 a1 hu a0)
    let p2 := fun hu => cl315 p1 hu
    cl122 p0 p2 a2
  have cl454 : col 13 = 0 → col 15 ≠ 2 → col 14 ≠ 0 → col 28 ≠ 1 → col 0 ≠ 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl302 a0 hu
    let p1 := of_not_ne (fun hu => cl62 p0 hu a1)
    let p2 := fun hu => cl321 p1 hu
    let p3 := of_not_ne (fun hu => cl452 p1 hu a2 a4)
    let p4 := fun hu => cl385 hu p3
    let p5 := fun hu => cl446 hu p2 p4 p0
    let p6 := fun hu => cl308 a0 hu
    let p7 := fun hu => cl449 hu p6 a5
    let p8 := of_not_ne (fun hu => cl46 hu p5 p7)
    let p9 := of_not_ne (fun hu => cl114 hu a3 p4)
    cl290 p8 p9
  have cl455 : col 10 = 1 → col 30 ≠ 2 → col 35 ≠ 2 → col 19 ≠ 1 → col 2 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl279 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a2)
    let p2 := fun hu => cl317 hu p1
    let p3 := of_not_ne (fun hu => cl453 hu p2 a1 a4 a5)
    let p4 := fun hu => cl313 p3 hu
    let p5 := fun hu => cl273 a0 hu
    let p6 := fun hu => cl171 hu a0
    let p7 := fun hu => cl454 hu p4 p2 p5 p6 a3
    let p8 := fun hu => cl448 hu p4 a4 a5
    let p9 := fun hu => cl434 hu
    cl54 p7 p8 p9
  have cl456 : col 10 ≠ 2 → col 1 = 1 → col 35 ≠ 2 → col 25 ≠ 0 → col 7 ≠ 0 → col 19 ≠ 1 → col 2 ≠ 0 → col 33 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl183 a1 hu
    let p1 := fun hu => cl451 hu p0 a2 a3 a4 a5 a6 a7 a8
    let p2 := fun hu => cl186 a1 hu
    let p3 := of_not_ne (fun hu => cl138 p1 p2 hu)
    let p4 := fun hu => cl394 hu p3
    let p5 := fun hu => cl455 hu p4 a2 a5 a6 a7
    let p6 := of_not_ne (fun hu => cl42 hu p5 a0)
    let p7 := fun hu => cl275 p6 hu
    let p8 := fun hu => cl438 hu p0 p7 a0 a8
    let p9 := of_not_ne (fun hu => cl30 a4 p8 hu)
    let p10 := fun hu => cl247 p9 hu
    let p11 := fun hu => cl278 p6 hu
    let p12 := of_not_ne (fun hu => cl142 p11 hu a2)
    cl450 p10 p12 a3 a5 a6 a7
  have cl457 : col 1 = 1 → col 35 ≠ 2 → col 25 ≠ 0 → col 7 ≠ 0 → col 19 ≠ 1 → col 2 ≠ 0 → col 33 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl456 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p1 := fun hu => cl268 p0 hu
    let p2 := fun hu => cl445 hu p1 a2 a4
    let p3 := fun hu => cl271 p0 hu
    let p4 := fun hu => cl45 hu p0
    let p5 := fun hu => cl447 hu p3 p4 a2 a4
    let p6 := fun hu => cl183 a0 hu
    let p7 := fun hu => cl451 hu p6 a1 a2 a3 a4 a5 a6 a7
    let p8 := fun hu => cl186 a0 hu
    let p9 := of_not_ne (fun hu => cl138 p7 p8 hu)
    let p10 := fun hu => cl394 hu p9
    let p11 := of_not_ne (fun hu => cl453 hu p5 p10 a5 a6)
    let p12 := fun hu => cl313 p11 hu
    let p13 := fun hu => cl448 hu p12 a5 a6
    let p14 := fun hu => cl434 hu
    let p15 := of_not_ne (fun hu => cl54 hu p13 p14)
    let p16 := fun hu => cl308 p15 hu
    let p17 := fun hu => cl449 hu p16 a4
    let p18 := of_not_ne (fun hu => cl46 p2 hu p17)
    let p19 := fun hu => cl302 p15 hu
    let p20 := of_not_ne (fun hu => cl62 p19 hu p12)
    let p21 := fun hu => cl321 p20 hu
    let p22 := fun hu => cl274 p0 hu
    cl446 p18 p21 p22 p19
  have cl458 : col 10 = 2 → col 10 ≠ 1 → col 30 ≠ 2 → col 25 ≠ 0 → col 19 ≠ 1 → col 2 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl268 a0 hu
    let p1 := fun hu => cl445 hu p0 a3 a4
    let p2 := fun hu => cl271 a0 hu
    let p3 := fun hu => cl447 hu p2 a1 a3 a4
    let p4 := of_not_ne (fun hu => cl453 hu p3 a2 a5 a6)
    let p5 := fun hu => cl313 p4 hu
    let p6 := fun hu => cl448 hu p5 a5 a6
    let p7 := fun hu => cl434 hu
    let p8 := of_not_ne (fun hu => cl54 hu p6 p7)
    let p9 := fun hu => cl308 p8 hu
    let p10 := fun hu => cl449 hu p9 a4
    let p11 := of_not_ne (fun hu => cl46 p1 hu p10)
    let p12 := fun hu => cl302 p8 hu
    let p13 := of_not_ne (fun hu => cl62 p12 hu p5)
    let p14 := fun hu => cl321 p13 hu
    let p15 := fun hu => cl274 a0 hu
    cl446 p11 p14 p15 p12
  have cl459 : col 25 ≠ 0 → col 7 ≠ 0 → col 3 ≠ 2 → col 19 ≠ 1 → col 2 ≠ 0 → col 33 ≠ 1 → col 5 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl443 hu a0 a1 a3 a4 a5 a6 a7 a2
    let p1 := fun hu => cl457 hu p0 a0 a1 a3 a4 a5 a2
    let p2 := of_not_ne (fun hu => cl6 hu p1 a7)
    let p3 := fun hu => cl179 p2 hu
    let p4 := of_not_ne (fun hu => cl22 p3 a6 hu)
    let p5 := fun hu => cl229 p4 hu
    let p6 := fun hu => cl455 hu p5 p0 a3 a4 a5
    let p7 := fun hu => cl458 hu p6 p5 a0 a3 a4 a5
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl278 p8 hu
    let p10 := of_not_ne (fun hu => cl142 p9 hu p0)
    let p11 := of_not_ne (fun hu => cl450 hu p10 a0 a3 a4 a5)
    let p12 := fun hu => cl247 hu p11
    let p13 := of_not_ne (fun hu => cl30 a1 hu p12)
    let p14 := fun hu => cl275 p8 hu
    let p15 := fun hu => cl185 p2 hu
    let p16 := fun hu => cl405 hu p10
    let p17 := of_not_ne (fun hu => cl138 p15 p16 hu)
    let p18 := fun hu => cl388 hu p17
    let p19 := of_not_ne (fun hu => cl118 p14 hu p18)
    let p20 := fun hu => cl357 hu p19
    cl438 p13 p20 p14 p7 a2
  have cl460 : col 37 = 1 → col 16 ≠ 2 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl396 hu a0
    let p1 := fun hu => cl400 hu a3
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl329 hu p2
    let p4 := of_not_ne (fun hu => cl66 p3 hu a1)
    let p5 := fun hu => cl333 p4 hu
    let p6 := fun hu => cl409 hu a3
    let p7 := of_not_ne (fun hu => cl146 hu p5 p6)
    let p8 := fun hu => cl374 hu p7
    let p9 := fun hu => cl248 hu p7
    let p10 := fun hu => cl214 hu a3
    let p11 := fun hu => cl327 p4 hu
    let p12 := fun hu => cl197 hu p2
    let p13 := fun hu => cl402 hu a0
    let p14 := fun hu => cl231 hu a0
    cl459 p8 p9 p10 p11 p12 p13 p14 a2
  have cl461 : col 32 = 2 → col 28 ≠ 0 → col 22 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl364 hu a0
    let p1 := of_not_ne (fun hu => cl90 hu a2 p0)
    let p2 := fun hu => cl287 hu p1
    let p3 := fun hu => cl385 hu a0
    let p4 := of_not_ne (fun hu => cl114 a1 hu p3)
    let p5 := fun hu => cl291 hu p4
    cl46 p2 p5 a3
  have cl462 : col 10 = 0 → col 9 ≠ 2 → col 32 ≠ 0 → col 14 ≠ 0 → col 22 ≠ 1 → col 30 ≠ 2 → col 11 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl170 hu a0
    let p1 := fun hu => cl272 a0 hu
    let p2 := fun hu => cl461 hu p1 a4 a6
    let p3 := of_not_ne (fun hu => cl130 a2 hu p2)
    let p4 := fun hu => cl177 hu p3
    let p5 := of_not_ne (fun hu => cl2 p0 p4 hu)
    let p6 := fun hu => cl175 p5 hu
    let p7 := of_not_ne (fun hu => cl58 a3 hu p6)
    let p8 := fun hu => cl315 p7 hu
    let p9 := of_not_ne (fun hu => cl122 hu p8 a5)
    let p10 := fun hu => cl392 p9 hu
    let p11 := fun hu => cl278 a0 hu
    let p12 := fun hu => cl318 p7 hu
    let p13 := of_not_ne (fun hu => cl142 p11 p12 hu)
    let p14 := fun hu => cl406 hu p13
    let p15 := of_not_ne (fun hu => cl138 p10 hu p14)
    let p16 := fun hu => cl186 hu p15
    let p17 := of_not_ne (fun hu => cl6 hu p16 a7)
    let p18 := fun hu => cl182 p17 hu
    let p19 := fun hu => cl260 hu a0
    let p20 := of_not_ne (fun hu => cl38 p19 hu a1)
    let p21 := fun hu => cl264 p20 hu
    let p22 := fun hu => cl275 a0 hu
    let p23 := fun hu => cl387 hu p15
    let p24 := of_not_ne (fun hu => cl118 p22 p23 hu)
    let p25 := fun hu => cl358 hu p24
    cl86 p18 p21 p25
  have cl463 : col 10 = 2 → col 32 ≠ 0 → col 22 ≠ 1 → col 17 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl268 a0 hu
    let p1 := of_not_ne (fun hu => cl70 a3 hu p0)
    let p2 := fun hu => cl282 hu p1
    let p3 := of_not_ne (fun hu => cl46 hu p2 a4)
    let p4 := fun hu => cl290 p3 hu
    let p5 := fun hu => cl274 a0 hu
    let p6 := of_not_ne (fun hu => cl114 p4 hu p5)
    let p7 := fun hu => cl461 hu p4 a2 a4
    let p8 := of_not_ne (fun hu => cl130 a1 hu p7)
    cl384 p6 p8
  have cl464 : col 10 = 1 → col 14 ≠ 0 → col 30 ≠ 2 → col 27 ≠ 0 → col 7 ≠ 1 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl270 a0 hu
    let p1 := of_not_ne (fun hu => cl110 a3 p0 hu)
    let p2 := fun hu => cl247 hu p1
    let p3 := of_not_ne (fun hu => cl30 hu a4 p2)
    let p4 := fun hu => cl203 hu p3
    let p5 := of_not_ne (fun hu => cl14 p4 hu a6)
    let p6 := fun hu => cl207 p5 hu
    let p7 := fun hu => cl242 p3 hu
    let p8 := fun hu => cl261 hu a0
    let p9 := of_not_ne (fun hu => cl38 p7 p8 hu)
    let p10 := fun hu => cl265 p9 hu
    let p11 := of_not_ne (fun hu => cl86 hu p6 p10)
    let p12 := fun hu => cl182 hu p11
    let p13 := of_not_ne (fun hu => cl6 p12 hu a5)
    let p14 := fun hu => cl186 p13 hu
    let p15 := fun hu => cl356 p11 hu
    let p16 := fun hu => cl276 a0 hu
    let p17 := of_not_ne (fun hu => cl118 p15 p16 hu)
    let p18 := fun hu => cl388 p17 hu
    let p19 := of_not_ne (fun hu => cl138 hu p14 p18)
    let p20 := fun hu => cl392 hu p19
    let p21 := of_not_ne (fun hu => cl122 p20 hu a2)
    let p22 := fun hu => cl315 hu p21
    let p23 := fun hu => cl404 p19 hu
    let p24 := fun hu => cl279 a0 hu
    let p25 := of_not_ne (fun hu => cl142 p23 p24 hu)
    let p26 := fun hu => cl319 hu p25
    cl58 a1 p22 p26
  have cl465 : col 33 = 2 → col 27 ≠ 0 → col 17 ≠ 0 → col 11 ≠ 2 → col 7 ≠ 1 → col 2 ≠ 1 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl202 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a5 p0)
    let p2 := fun hu => cl194 p1 hu
    let p3 := fun hu => cl434 hu
    let p4 := of_not_ne (fun hu => cl54 p2 hu p3)
    let p5 := fun hu => cl303 p4 hu
    let p6 := fun hu => cl325 hu a0
    let p7 := of_not_ne (fun hu => cl62 hu p5 p6)
    let p8 := fun hu => cl311 hu p7
    let p9 := fun hu => cl391 hu a0
    let p10 := fun hu => cl464 hu p8 p9 a1 a4 a6 a7
    let p11 := fun hu => cl320 p7 hu
    let p12 := fun hu => cl309 p4 hu
    let p13 := fun hu => cl463 hu p11 p12 a2 a3
    let p14 := of_not_ne (fun hu => cl42 hu p10 p13)
    let p15 := of_not_ne (fun hu => cl462 p14 hu p11 p8 p12 p9 a3 a6)
    let p16 := fun hu => cl244 hu p15
    let p17 := of_not_ne (fun hu => cl30 hu a4 p16)
    let p18 := fun hu => cl203 hu p17
    let p19 := of_not_ne (fun hu => cl14 p18 hu a7)
    let p20 := fun hu => cl207 p19 hu
    let p21 := fun hu => cl265 p15 hu
    let p22 := of_not_ne (fun hu => cl86 hu p20 p21)
    let p23 := fun hu => cl182 hu p22
    let p24 := of_not_ne (fun hu => cl6 p23 hu a6)
    let p25 := fun hu => cl170 hu p14
    let p26 := fun hu => cl272 p14 hu
    let p27 := fun hu => cl461 hu p26 p12 a3
    let p28 := of_not_ne (fun hu => cl130 p11 hu p27)
    let p29 := fun hu => cl177 hu p28
    let p30 := of_not_ne (fun hu => cl2 p25 p29 hu)
    let p31 := fun hu => cl175 p30 hu
    let p32 := of_not_ne (fun hu => cl58 p8 hu p31)
    let p33 := fun hu => cl315 p32 hu
    let p34 := of_not_ne (fun hu => cl122 hu p33 p9)
    let p35 := fun hu => cl392 p34 hu
    let p36 := fun hu => cl278 p14 hu
    let p37 := fun hu => cl318 p32 hu
    let p38 := of_not_ne (fun hu => cl142 p36 p37 hu)
    let p39 := fun hu => cl406 hu p38
    let p40 := of_not_ne (fun hu => cl138 p35 hu p39)
    cl186 p24 p40
  have cl466 : col 30 ≠ 2 → col 15 = 0 → col 10 = 0 → col 30 ≠ 1 → col 11 ≠ 2 → col 7 ≠ 1 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl320 a1 hu
    let p1 := fun hu => cl311 hu a1
    let p2 := fun hu => cl302 hu a1
    let p3 := fun hu => cl434 hu
    let p4 := of_not_ne (fun hu => cl54 p2 hu p3)
    let p5 := fun hu => cl309 p4 hu
    let p6 := of_not_ne (fun hu => cl462 a2 hu p0 p1 p5 a0 a4 a6)
    let p7 := fun hu => cl244 hu p6
    let p8 := of_not_ne (fun hu => cl30 hu a5 p7)
    let p9 := fun hu => cl203 hu p8
    let p10 := of_not_ne (fun hu => cl14 p9 hu a7)
    let p11 := fun hu => cl207 p10 hu
    let p12 := fun hu => cl265 p6 hu
    let p13 := of_not_ne (fun hu => cl86 hu p11 p12)
    let p14 := fun hu => cl182 hu p13
    let p15 := of_not_ne (fun hu => cl6 p14 hu a6)
    let p16 := of_not_ne (fun hu => cl122 hu a3 a0)
    let p17 := fun hu => cl392 p16 hu
    let p18 := fun hu => cl278 a2 hu
    let p19 := fun hu => cl170 hu a2
    let p20 := fun hu => cl272 a2 hu
    let p21 := fun hu => cl461 hu p20 p5 a4
    let p22 := of_not_ne (fun hu => cl130 p0 hu p21)
    let p23 := fun hu => cl177 hu p22
    let p24 := of_not_ne (fun hu => cl2 p19 p23 hu)
    let p25 := fun hu => cl175 p24 hu
    let p26 := of_not_ne (fun hu => cl58 p1 hu p25)
    let p27 := fun hu => cl318 p26 hu
    let p28 := of_not_ne (fun hu => cl142 p18 p27 hu)
    let p29 := fun hu => cl406 hu p28
    let p30 := of_not_ne (fun hu => cl138 p17 hu p29)
    cl186 p15 p30
  have cl467 : col 21 = 1 → col 9 ≠ 0 → col 7 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl207 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu p0 a3)
    let p2 := fun hu => cl203 p1 hu
    let p3 := fun hu => cl264 hu a0
    let p4 := of_not_ne (fun hu => cl38 a1 p3 hu)
    let p5 := fun hu => cl244 hu p4
    cl30 p2 a2 p5
  have cl468 : col 1 = 1 → col 10 = 0 → col 30 ≠ 1 → col 15 ≠ 1 → col 11 ≠ 2 → col 7 ≠ 1 → col 5 ≠ 0 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl278 a1 hu
    let p1 := fun hu => cl180 a0 hu
    let p2 := of_not_ne (fun hu => cl22 a6 p1 hu)
    let p3 := fun hu => cl229 p2 hu
    let p4 := of_not_ne (fun hu => cl122 hu a2 p3)
    let p5 := fun hu => cl314 hu p4
    let p6 := fun hu => cl466 p3 hu a1 a2 a4 a5 a7 a8
    let p7 := of_not_ne (fun hu => cl62 p6 a3 hu)
    let p8 := fun hu => cl313 hu p7
    let p9 := of_not_ne (fun hu => cl58 p5 hu p8)
    let p10 := fun hu => cl318 p9 hu
    let p11 := fun hu => cl392 p4 hu
    let p12 := fun hu => cl186 a0 hu
    let p13 := of_not_ne (fun hu => cl138 p11 p12 hu)
    let p14 := fun hu => cl406 p13 hu
    cl142 p0 p10 p14
  have cl469 : col 10 = 0 → col 30 ≠ 1 → col 15 ≠ 1 → col 11 ≠ 2 → col 7 ≠ 1 → col 5 ≠ 0 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl468 hu a0 a1 a2 a3 a4 a5 a6 a7
    let p1 := of_not_ne (fun hu => cl6 hu p0 a6)
    let p2 := fun hu => cl185 p1 hu
    let p3 := fun hu => cl275 a0 hu
    let p4 := fun hu => cl182 p1 hu
    let p5 := fun hu => cl260 hu a0
    let p6 := fun hu => cl467 hu p5 a4 a7
    let p7 := of_not_ne (fun hu => cl86 p4 p6 hu)
    let p8 := fun hu => cl358 p7 hu
    let p9 := of_not_ne (fun hu => cl118 p3 hu p8)
    let p10 := fun hu => cl387 p9 hu
    let p11 := of_not_ne (fun hu => cl138 p2 p10 hu)
    let p12 := fun hu => cl394 hu p11
    let p13 := of_not_ne (fun hu => cl122 hu a1 p12)
    let p14 := fun hu => cl314 hu p13
    let p15 := fun hu => cl278 a0 hu
    let p16 := fun hu => cl406 p11 hu
    let p17 := of_not_ne (fun hu => cl142 p15 hu p16)
    let p18 := fun hu => cl318 hu p17
    let p19 := fun hu => cl466 p12 hu a0 a1 a3 a4 a6 a7
    let p20 := of_not_ne (fun hu => cl62 p19 a2 hu)
    let p21 := fun hu => cl313 hu p20
    cl58 p14 p18 p21
  have cl470 : col 30 ≠ 2 → col 15 = 2 → col 10 ≠ 0 → col 30 ≠ 1 → col 27 ≠ 0 → col 17 ≠ 0 → col 11 ≠ 2 → col 7 ≠ 1 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl122 hu a3 a0)
    let p1 := fun hu => cl314 hu p0
    let p2 := fun hu => cl464 hu p1 a0 a4 a7 a8 a9
    let p3 := of_not_ne (fun hu => cl42 a2 p2 hu)
    let p4 := fun hu => cl313 hu a1
    let p5 := of_not_ne (fun hu => cl58 p1 hu p4)
    let p6 := fun hu => cl174 hu p5
    let p7 := fun hu => cl172 hu p3
    let p8 := of_not_ne (fun hu => cl2 hu p6 p7)
    let p9 := fun hu => cl176 p8 hu
    let p10 := of_not_ne (fun hu => cl463 p3 p9 hu a5 a6)
    let p11 := fun hu => cl322 a1 hu
    let p12 := of_not_ne (fun hu => cl130 p9 hu p11)
    cl363 p10 p12
  have cl471 : col 10 = 1 → col 21 ≠ 0 → col 27 ≠ 0 → col 7 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl270 a0 hu
    let p1 := of_not_ne (fun hu => cl110 a2 p0 hu)
    let p2 := fun hu => cl247 hu p1
    let p3 := of_not_ne (fun hu => cl30 hu a3 p2)
    let p4 := fun hu => cl242 p3 hu
    let p5 := fun hu => cl261 hu a0
    let p6 := of_not_ne (fun hu => cl38 p4 p5 hu)
    let p7 := fun hu => cl467 hu p4 a3 a4
    let p8 := of_not_ne (fun hu => cl86 a1 p7 hu)
    cl265 p6 p8
  have cl472 : col 32 ≠ 0 → col 10 = 2 → col 32 ≠ 2 → col 17 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl130 a0 hu a2)
    let p1 := fun hu => cl363 hu p0
    cl463 a1 a0 p1 a3 a4
  have cl473 : col 15 = 2 → col 10 ≠ 0 → col 30 ≠ 1 → col 27 ≠ 0 → col 17 ≠ 0 → col 11 ≠ 2 → col 7 ≠ 1 → col 5 ≠ 0 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => cl470 hu a0 a1 a2 a3 a4 a5 a6 a8 a9)
    let p1 := fun hu => cl229 hu p0
    let p2 := of_not_ne (fun hu => cl22 a7 hu p1)
    let p3 := fun hu => cl180 hu p2
    let p4 := of_not_ne (fun hu => cl6 hu p3 a8)
    let p5 := fun hu => cl182 p4 hu
    let p6 := fun hu => cl471 hu p5 a3 a6 a9
    let p7 := of_not_ne (fun hu => cl42 a1 p6 hu)
    let p8 := fun hu => cl322 a0 hu
    let p9 := of_not_ne (fun hu => cl472 hu p7 p8 a4 a5)
    let p10 := fun hu => cl176 hu p9
    let p11 := fun hu => cl172 hu p7
    let p12 := of_not_ne (fun hu => cl2 p10 hu p11)
    let p13 := fun hu => cl185 p4 hu
    let p14 := fun hu => cl394 p0 hu
    let p15 := of_not_ne (fun hu => cl138 p13 hu p14)
    let p16 := fun hu => cl405 p15 hu
    let p17 := fun hu => cl280 p7 hu
    let p18 := of_not_ne (fun hu => cl142 hu p16 p17)
    let p19 := fun hu => cl317 hu p18
    let p20 := fun hu => cl313 hu a0
    let p21 := of_not_ne (fun hu => cl58 p19 hu p20)
    cl174 p12 p21
  have cl474 : col 19 = 2 → col 25 ≠ 1 → col 7 ≠ 1 → col 2 ≠ 1 → col 33 ≠ 0 → col 5 ≠ 0 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl349 a0 hu
    let p1 := of_not_ne (fun hu => cl102 hu a1 p0)
    let p2 := fun hu => cl371 p1 hu
    let p3 := fun hu => cl338 hu p1
    let p4 := fun hu => cl286 hu a0
    let p5 := fun hu => cl465 hu p2 p3 p4 a2 a3 a6 a7
    let p6 := of_not_ne (fun hu => cl134 a4 hu p5)
    let p7 := fun hu => cl390 hu p6
    let p8 := fun hu => cl324 hu p6
    let p9 := fun hu => cl469 hu p7 p8 p4 a2 a5 a6 a7
    let p10 := fun hu => cl473 hu p9 p7 p2 p3 p4 a2 a5 a6 a7
    let p11 := of_not_ne (fun hu => cl62 hu p8 p10)
    let p12 := fun hu => cl320 p11 hu
    let p13 := fun hu => cl302 hu p11
    let p14 := fun hu => cl434 hu
    let p15 := of_not_ne (fun hu => cl54 p13 hu p14)
    let p16 := fun hu => cl309 p15 hu
    let p17 := fun hu => cl463 hu p12 p16 p3 p4
    let p18 := of_not_ne (fun hu => cl42 p9 hu p17)
    let p19 := of_not_ne (fun hu => cl471 p18 hu p2 a2 a7)
    let p20 := fun hu => cl182 hu p19
    let p21 := of_not_ne (fun hu => cl6 p20 hu a6)
    let p22 := fun hu => cl311 hu p11
    let p23 := of_not_ne (fun hu => cl464 p18 p22 hu p2 a2 a6 a7)
    let p24 := fun hu => cl229 hu p23
    let p25 := of_not_ne (fun hu => cl22 a5 hu p24)
    cl180 p21 p25
  have cl475 : col 25 = 0 → col 10 = 1 → col 7 ≠ 1 → col 2 ≠ 1 → col 33 ≠ 0 → col 5 ≠ 0 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl371 a0 hu
    let p1 := fun hu => cl338 hu a0
    let p2 := fun hu => cl267 a1 hu
    let p3 := of_not_ne (fun hu => cl70 p1 p2 hu)
    let p4 := fun hu => cl283 hu p3
    let p5 := fun hu => cl465 hu p0 p1 p4 a2 a3 a6 a7
    let p6 := of_not_ne (fun hu => cl134 a4 hu p5)
    let p7 := fun hu => cl324 hu p6
    let p8 := fun hu => cl43 hu a1
    let p9 := fun hu => cl390 hu p6
    let p10 := fun hu => cl473 hu p8 p9 p0 p1 p4 a2 a5 a6 a7
    let p11 := of_not_ne (fun hu => cl62 hu p7 p10)
    let p12 := fun hu => cl311 hu p11
    let p13 := of_not_ne (fun hu => cl471 a1 hu p0 a2 a7)
    let p14 := fun hu => cl182 hu p13
    let p15 := of_not_ne (fun hu => cl6 p14 hu a6)
    let p16 := fun hu => cl180 p15 hu
    let p17 := of_not_ne (fun hu => cl22 a5 p16 hu)
    let p18 := fun hu => cl229 p17 hu
    cl464 a1 p12 p18 p0 a2 a6 a7
  have cl476 : col 10 = 1 → col 22 ≠ 0 → col 11 ≠ 1 → col 25 ≠ 1 → col 7 ≠ 1 → col 2 ≠ 1 → col 33 ≠ 0 → col 5 ≠ 0 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl267 a0 hu
    let p1 := fun hu => cl475 hu a0 a4 a5 a6 a7 a8 a9
    let p2 := of_not_ne (fun hu => cl102 p1 a3 hu)
    let p3 := fun hu => cl340 hu p2
    let p4 := of_not_ne (fun hu => cl70 hu p0 p3)
    let p5 := fun hu => cl281 hu p4
    let p6 := of_not_ne (fun hu => cl46 p5 a2 hu)
    let p7 := fun hu => cl289 p6 hu
    let p8 := of_not_ne (fun hu => cl90 a1 hu p7)
    let p9 := fun hu => cl309 hu p8
    let p10 := fun hu => cl434 hu
    let p11 := of_not_ne (fun hu => cl54 hu p9 p10)
    let p12 := fun hu => cl302 p11 hu
    let p13 := fun hu => cl273 a0 hu
    let p14 := fun hu => cl292 p6 hu
    let p15 := of_not_ne (fun hu => cl114 hu p13 p14)
    let p16 := fun hu => cl383 p15 hu
    let p17 := fun hu => cl363 p8 hu
    let p18 := of_not_ne (fun hu => cl130 p16 p17 hu)
    let p19 := fun hu => cl322 hu p18
    let p20 := of_not_ne (fun hu => cl62 p12 hu p19)
    let p21 := fun hu => cl324 p20 hu
    let p22 := fun hu => cl194 hu p11
    let p23 := of_not_ne (fun hu => cl10 p22 a5 hu)
    let p24 := fun hu => cl202 p23 hu
    cl134 a6 p21 p24
  have cl477 : col 22 = 1 → col 10 = 2 → col 2 ≠ 1 → col 33 ≠ 0 → col 5 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl363 a0 hu
    let p1 := fun hu => cl309 hu a0
    let p2 := fun hu => cl434 hu
    let p3 := of_not_ne (fun hu => cl54 hu p1 p2)
    let p4 := fun hu => cl302 p3 hu
    let p5 := fun hu => cl194 hu p3
    let p6 := of_not_ne (fun hu => cl10 p5 a2 hu)
    let p7 := fun hu => cl202 p6 hu
    let p8 := of_not_ne (fun hu => cl134 a3 hu p7)
    let p9 := fun hu => cl324 hu p8
    let p10 := of_not_ne (fun hu => cl62 p4 p9 hu)
    let p11 := fun hu => cl322 p10 hu
    let p12 := of_not_ne (fun hu => cl130 hu p0 p11)
    let p13 := fun hu => cl176 hu p12
    let p14 := fun hu => cl172 hu a1
    let p15 := of_not_ne (fun hu => cl2 p13 hu p14)
    let p16 := fun hu => cl174 p15 hu
    let p17 := fun hu => cl313 hu p10
    let p18 := of_not_ne (fun hu => cl58 hu p16 p17)
    let p19 := fun hu => cl317 p18 hu
    let p20 := fun hu => cl280 a1 hu
    let p21 := of_not_ne (fun hu => cl142 p19 hu p20)
    let p22 := fun hu => cl405 hu p21
    let p23 := fun hu => cl314 p18 hu
    let p24 := fun hu => cl390 hu p8
    let p25 := of_not_ne (fun hu => cl122 p23 p24 hu)
    let p26 := fun hu => cl394 p25 hu
    let p27 := of_not_ne (fun hu => cl138 hu p22 p26)
    let p28 := fun hu => cl185 hu p27
    let p29 := fun hu => cl229 hu p25
    let p30 := of_not_ne (fun hu => cl22 a4 hu p29)
    let p31 := fun hu => cl180 hu p30
    cl6 p28 p31 a5
  have cl478 : col 33 = 1 → col 14 ≠ 1 → col 15 ≠ 0 → col 35 ≠ 2 → col 5 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl324 hu a0
    let p1 := of_not_ne (fun hu => cl62 a2 p0 hu)
    let p2 := fun hu => cl313 hu p1
    let p3 := of_not_ne (fun hu => cl58 hu a1 p2)
    let p4 := fun hu => cl317 p3 hu
    let p5 := of_not_ne (fun hu => cl142 p4 hu a3)
    let p6 := fun hu => cl405 hu p5
    let p7 := fun hu => cl314 p3 hu
    let p8 := fun hu => cl390 hu a0
    let p9 := of_not_ne (fun hu => cl122 p7 p8 hu)
    let p10 := fun hu => cl394 p9 hu
    let p11 := of_not_ne (fun hu => cl138 hu p6 p10)
    let p12 := fun hu => cl185 hu p11
    let p13 := fun hu => cl229 hu p9
    let p14 := of_not_ne (fun hu => cl22 a4 hu p13)
    let p15 := fun hu => cl180 hu p14
    cl6 p12 p15 a5
  have cl479 : col 10 = 2 → col 22 ≠ 0 → col 11 ≠ 1 → col 2 ≠ 1 → col 33 ≠ 0 → col 5 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl477 hu a0 a3 a4 a5 a6
    let p1 := of_not_ne (fun hu => cl90 a1 p0 hu)
    let p2 := fun hu => cl289 hu p1
    let p3 := of_not_ne (fun hu => cl46 hu a2 p2)
    let p4 := fun hu => cl281 p3 hu
    let p5 := of_not_ne (fun hu => cl463 a0 hu p0 p4 p2)
    let p6 := fun hu => cl176 hu p5
    let p7 := fun hu => cl172 hu a0
    let p8 := of_not_ne (fun hu => cl2 p6 hu p7)
    let p9 := fun hu => cl174 p8 hu
    let p10 := fun hu => cl320 hu p5
    let p11 := fun hu => cl280 a0 hu
    let p12 := fun hu => cl478 hu p9 p10 p11 a5 a6
    let p13 := of_not_ne (fun hu => cl134 a4 p12 hu)
    let p14 := fun hu => cl202 hu p13
    let p15 := of_not_ne (fun hu => cl10 hu a3 p14)
    let p16 := fun hu => cl194 p15 hu
    let p17 := fun hu => cl325 hu p13
    let p18 := of_not_ne (fun hu => cl62 p10 hu p17)
    let p19 := fun hu => cl303 hu p18
    let p20 := fun hu => cl434 hu
    cl54 p16 p19 p20
  have cl480 : col 33 = 2 → col 27 ≠ 0 → col 17 ≠ 0 → col 22 ≠ 0 → col 7 ≠ 1 → col 2 ≠ 1 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl202 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu a5 p0)
    let p2 := fun hu => cl194 p1 hu
    let p3 := fun hu => cl434 hu
    let p4 := of_not_ne (fun hu => cl54 p2 hu p3)
    let p5 := of_not_ne (fun hu => cl465 a0 a1 a2 hu a4 a5 a6 a7)
    let p6 := fun hu => cl289 p5 hu
    let p7 := of_not_ne (fun hu => cl90 a3 hu p6)
    cl309 p4 p7
  have cl481 : col 14 ≠ 1 → col 15 ≠ 0 → col 33 = 1 → col 21 ≠ 1 → col 29 ≠ 0 → col 5 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl324 hu a2
    let p1 := of_not_ne (fun hu => cl62 a1 p0 hu)
    let p2 := fun hu => cl313 hu p1
    let p3 := of_not_ne (fun hu => cl58 hu a0 p2)
    let p4 := fun hu => cl314 p3 hu
    let p5 := fun hu => cl390 hu a2
    let p6 := of_not_ne (fun hu => cl122 p4 p5 hu)
    let p7 := fun hu => cl229 hu p6
    let p8 := of_not_ne (fun hu => cl22 a5 hu p7)
    let p9 := fun hu => cl180 hu p8
    let p10 := of_not_ne (fun hu => cl6 hu p9 a6)
    let p11 := fun hu => cl185 p10 hu
    let p12 := of_not_ne (fun hu => cl478 a2 a0 a1 hu a5 a6)
    let p13 := fun hu => cl406 hu p12
    let p14 := of_not_ne (fun hu => cl138 p11 hu p13)
    let p15 := fun hu => cl387 hu p14
    let p16 := fun hu => cl182 p10 hu
    let p17 := of_not_ne (fun hu => cl86 p16 a3 hu)
    let p18 := fun hu => cl358 p17 hu
    cl118 a4 p15 p18
  have cl482 : col 1 = 0 → col 34 ≠ 2 → col 21 ≠ 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl185 a0 hu
    let p1 := of_not_ne (fun hu => cl138 p0 hu a1)
    let p2 := fun hu => cl387 hu p1
    let p3 := fun hu => cl182 a0 hu
    let p4 := of_not_ne (fun hu => cl86 p3 a2 hu)
    let p5 := fun hu => cl358 p4 hu
    cl118 a3 p2 p5
  have cl483 : col 22 ≠ 0 → col 11 ≠ 1 → col 3 ≠ 2 → col 25 ≠ 1 → col 7 ≠ 1 → col 2 ≠ 1 → col 33 ≠ 0 → col 5 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl476 hu a0 a1 a3 a4 a5 a6 a7 a8 a2
    let p1 := fun hu => cl479 hu a0 a1 a5 a6 a7 a8
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl278 p2 hu
    let p4 := fun hu => cl269 p2 hu
    let p5 := fun hu => cl266 p2 hu
    let p6 := fun hu => cl480 hu p4 p5 a0 a4 a5 a8 a2
    let p7 := of_not_ne (fun hu => cl134 a6 hu p6)
    let p8 := fun hu => cl390 hu p7
    let p9 := fun hu => cl324 hu p7
    let p10 := of_not_ne (fun hu => cl469 p2 p8 p9 hu a4 a7 a8 a2)
    let p11 := fun hu => cl289 p10 hu
    let p12 := of_not_ne (fun hu => cl90 a0 hu p11)
    let p13 := fun hu => cl309 hu p12
    let p14 := fun hu => cl434 hu
    let p15 := of_not_ne (fun hu => cl54 hu p13 p14)
    let p16 := fun hu => cl302 p15 hu
    let p17 := fun hu => cl260 hu p2
    let p18 := fun hu => cl467 hu p17 a4 a2
    let p19 := fun hu => cl275 p2 hu
    let p20 := of_not_ne (fun hu => cl481 hu p16 p7 p18 p19 a7 a8)
    let p21 := fun hu => cl318 p20 hu
    let p22 := of_not_ne (fun hu => cl142 p3 p21 hu)
    let p23 := fun hu => cl406 hu p22
    let p24 := fun hu => cl482 hu p23 p18 p19
    let p25 := of_not_ne (fun hu => cl6 p24 hu a8)
    let p26 := fun hu => cl186 p25 hu
    let p27 := of_not_ne (fun hu => cl138 hu p26 p23)
    let p28 := fun hu => cl392 hu p27
    let p29 := fun hu => cl180 p25 hu
    let p30 := of_not_ne (fun hu => cl22 a7 p29 hu)
    let p31 := fun hu => cl229 p30 hu
    cl122 p28 p8 p31
  have cl484 : col 38 = 2 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl337 hu a0
    let p1 := fun hu => cl460 hu p0 a1 a2
    let p2 := fun hu => cl412 hu a0
    let p3 := of_not_ne (fun hu => cl150 hu p1 p2)
    let p4 := fun hu => cl395 hu p3
    let p5 := fun hu => cl400 hu a2
    let p6 := of_not_ne (fun hu => cl126 p4 hu p5)
    let p7 := fun hu => cl330 hu p6
    let p8 := of_not_ne (fun hu => cl66 hu p7 p0)
    let p9 := fun hu => cl326 p8 hu
    let p10 := fun hu => cl332 p8 hu
    let p11 := fun hu => cl409 hu a2
    let p12 := of_not_ne (fun hu => cl146 p10 hu p11)
    let p13 := fun hu => cl375 hu p12
    let p14 := fun hu => cl249 hu p12
    let p15 := fun hu => cl198 hu p6
    let p16 := fun hu => cl401 hu p3
    let p17 := fun hu => cl230 hu p3
    let p18 := fun hu => cl214 hu a2
    let p19 := fun hu => cl474 hu p13 p14 p15 p16 p17 a1 p18
    let p20 := of_not_ne (fun hu => cl78 p9 hu p19)
    let p21 := fun hu => cl285 hu p20
    let p22 := of_not_ne (fun hu => cl483 hu p21 p18 p13 p14 p15 p16 p17 a1)
    let p23 := fun hu => cl351 p20 hu
    let p24 := fun hu => cl379 hu a0
    let p25 := of_not_ne (fun hu => cl106 hu p23 p24)
    cl359 p22 p25
  have cl485 : col 11 ≠ 1 → col 22 ≠ 0 → col 2 ≠ 1 → col 5 ≠ 0 → col 33 ≠ 0 → col 7 ≠ 1 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl214 hu a7
    let p1 := of_not_ne (fun hu => cl483 a1 a0 p0 hu a5 a2 a4 a3 a6)
    let p2 := fun hu => cl375 p1 hu
    let p3 := fun hu => cl409 hu a7
    let p4 := of_not_ne (fun hu => cl146 hu p2 p3)
    let p5 := fun hu => cl332 hu p4
    let p6 := fun hu => cl348 hu p1
    let p7 := fun hu => cl449 hu a1 p6
    let p8 := of_not_ne (fun hu => cl46 hu a0 p7)
    let p9 := fun hu => cl284 p8 hu
    let p10 := of_not_ne (fun hu => cl78 p9 p6 hu)
    let p11 := fun hu => cl328 hu p10
    let p12 := of_not_ne (fun hu => cl66 p5 hu p11)
    let p13 := fun hu => cl336 p12 hu
    let p14 := fun hu => cl484 hu a6 a7
    let p15 := of_not_ne (fun hu => cl154 hu p13 p14)
    let p16 := fun hu => cl296 hu p15
    let p17 := fun hu => cl433 hu
    let p18 := of_not_ne (fun hu => cl50 p16 hu p17)
    let p19 := fun hu => cl225 hu p18
    let p20 := fun hu => cl330 p12 hu
    let p21 := fun hu => cl400 hu a7
    let p22 := of_not_ne (fun hu => cl126 hu p20 p21)
    let p23 := fun hu => cl395 p22 hu
    let p24 := fun hu => cl460 hu p11 a6 a7
    let p25 := of_not_ne (fun hu => cl150 p23 p24 hu)
    let p26 := fun hu => cl232 hu p25
    cl22 a3 p19 p26
  have cl486 : col 38 = 1 → col 16 ≠ 0 → col 19 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl378 hu a0
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl106 hu p0 p1)
    let p3 := fun hu => cl350 hu p2
    let p4 := fun hu => cl336 hu a0
    let p5 := of_not_ne (fun hu => cl66 a1 p4 hu)
    let p6 := fun hu => cl328 p5 hu
    cl78 p3 a2 p6
  have cl487 : col 37 = 1 → col 25 = 1 → col 19 ≠ 1 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl103 hu a1
    let p1 := fun hu => cl375 a1 hu
    let p2 := fun hu => cl409 hu a4
    let p3 := of_not_ne (fun hu => cl146 hu p1 p2)
    let p4 := fun hu => cl248 hu p3
    let p5 := fun hu => cl214 hu a4
    let p6 := fun hu => cl396 hu a0
    let p7 := fun hu => cl400 hu a4
    let p8 := of_not_ne (fun hu => cl126 hu p6 p7)
    let p9 := fun hu => cl197 hu p8
    let p10 := fun hu => cl402 hu a0
    let p11 := fun hu => cl231 hu a0
    cl459 p0 p4 p5 a2 p9 p10 p11 a3
  have cl488 : col 25 = 1 → col 19 ≠ 1 → col 5 ≠ 0 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl375 a0 hu
    let p1 := fun hu => cl409 hu a4
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl332 hu p2
    let p4 := fun hu => cl486 hu p3 a1
    let p5 := fun hu => cl484 hu a3 a4
    let p6 := of_not_ne (fun hu => cl154 hu p4 p5)
    let p7 := fun hu => cl296 hu p6
    let p8 := fun hu => cl433 hu
    let p9 := of_not_ne (fun hu => cl50 p7 hu p8)
    let p10 := fun hu => cl225 hu p9
    let p11 := fun hu => cl410 hu p6
    let p12 := fun hu => cl487 hu a0 a1 a3 a4
    let p13 := of_not_ne (fun hu => cl150 p11 p12 hu)
    let p14 := fun hu => cl232 hu p13
    cl22 a2 p10 p14
  have cl489 : col 37 = 1 → col 2 ≠ 1 → col 33 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl396 hu a0
    let p1 := of_not_ne (fun hu => cl126 hu p0 a3)
    let p2 := fun hu => cl197 hu p1
    let p3 := fun hu => cl402 hu a0
    let p4 := of_not_ne (fun hu => cl134 a2 p3 hu)
    let p5 := fun hu => cl202 hu p4
    cl10 p2 a1 p5
  have cl490 : col 26 = 0 → col 2 ≠ 1 → col 5 ≠ 0 → col 33 ≠ 0 → col 7 ≠ 1 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl350 hu a0
    let p1 := fun hu => cl359 hu a0
    let p2 := of_not_ne (fun hu => cl485 hu p1 a1 a2 a3 a4 a5 a6)
    let p3 := fun hu => cl285 p2 hu
    let p4 := of_not_ne (fun hu => cl78 p0 p3 hu)
    let p5 := fun hu => cl488 hu p3 a2 a5 a6
    let p6 := fun hu => cl214 hu a6
    cl474 p4 p5 a4 a1 a3 a2 a5 p6
  have cl491 : col 2 ≠ 1 → col 5 ≠ 0 → col 33 ≠ 0 → col 7 ≠ 1 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl490 hu a0 a1 a2 a3 a4 a5
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl106 p0 hu p1)
    let p3 := fun hu => cl378 p2 hu
    let p4 := fun hu => cl484 hu a4 a5
    let p5 := of_not_ne (fun hu => cl154 hu p3 p4)
    let p6 := fun hu => cl296 hu p5
    let p7 := fun hu => cl433 hu
    let p8 := of_not_ne (fun hu => cl50 p6 hu p7)
    let p9 := fun hu => cl225 hu p8
    let p10 := fun hu => cl410 hu p5
    let p11 := fun hu => cl400 hu a5
    let p12 := fun hu => cl489 hu a0 a2 p11
    let p13 := of_not_ne (fun hu => cl150 p10 p12 hu)
    let p14 := fun hu => cl232 hu p13
    cl22 a1 p9 p14
  have cl492 : col 5 ≠ 0 → col 33 ≠ 0 → col 7 ≠ 1 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl491 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl198 p0 hu
    let p2 := fun hu => cl400 hu a4
    let p3 := of_not_ne (fun hu => cl126 hu p1 p2)
    let p4 := fun hu => cl395 p3 hu
    let p5 := fun hu => cl201 p0 hu
    let p6 := of_not_ne (fun hu => cl134 a1 p5 hu)
    let p7 := fun hu => cl403 p6 hu
    let p8 := of_not_ne (fun hu => cl150 p4 hu p7)
    let p9 := fun hu => cl411 p8 hu
    let p10 := fun hu => cl484 hu a3 a4
    let p11 := of_not_ne (fun hu => cl154 hu p9 p10)
    let p12 := fun hu => cl377 hu p11
    let p13 := fun hu => cl435 hu
    let p14 := of_not_ne (fun hu => cl106 p12 hu p13)
    let p15 := fun hu => cl351 hu p14
    let p16 := of_not_ne (fun hu => cl460 p8 hu a3 a4)
    let p17 := fun hu => cl328 p16 hu
    let p18 := of_not_ne (fun hu => cl78 hu p15 p17)
    let p19 := fun hu => cl347 p18 hu
    let p20 := fun hu => cl487 p8 hu p15 a3 a4
    let p21 := of_not_ne (fun hu => cl102 p19 p20 hu)
    let p22 := fun hu => cl373 p21 hu
    let p23 := fun hu => cl195 p0 hu
    let p24 := fun hu => cl434 hu
    let p25 := of_not_ne (fun hu => cl54 hu p23 p24)
    let p26 := fun hu => cl308 p25 hu
    let p27 := fun hu => cl439 hu p22 p26 p19 p15
    let p28 := fun hu => cl214 hu a4
    let p29 := fun hu => cl11 hu p0
    let p30 := fun hu => cl231 hu p8
    let p31 := of_not_ne (fun hu => cl459 p19 hu p28 p15 p29 p5 p30 a3)
    let p32 := fun hu => cl245 p31 hu
    let p33 := of_not_ne (fun hu => cl110 p32 hu p22)
    let p34 := fun hu => cl270 hu p33
    let p35 := fun hu => cl284 hu p18
    let p36 := fun hu => cl449 hu p26 p15
    let p37 := of_not_ne (fun hu => cl46 p35 hu p36)
    let p38 := fun hu => cl302 p25 hu
    let p39 := fun hu => cl325 hu p6
    let p40 := of_not_ne (fun hu => cl62 p38 hu p39)
    let p41 := fun hu => cl321 p40 hu
    let p42 := of_not_ne (fun hu => cl446 p37 p41 hu p38)
    let p43 := fun hu => cl274 hu p42
    cl42 p27 p34 p43
  have cl493 : col 2 = 1 → col 19 ≠ 1 → col 37 ≠ 0 → col 5 ≠ 1 → col 33 ≠ 0 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl201 a0 hu
    let p1 := of_not_ne (fun hu => cl134 a4 p0 hu)
    let p2 := fun hu => cl403 p1 hu
    let p3 := of_not_ne (fun hu => cl150 a2 hu p2)
    let p4 := of_not_ne (fun hu => cl460 p3 hu a5 a6)
    let p5 := fun hu => cl328 p4 hu
    let p6 := of_not_ne (fun hu => cl78 hu a1 p5)
    let p7 := fun hu => cl347 p6 hu
    let p8 := fun hu => cl487 p3 hu a1 a5 a6
    let p9 := of_not_ne (fun hu => cl102 p7 p8 hu)
    let p10 := fun hu => cl373 p9 hu
    let p11 := fun hu => cl195 a0 hu
    let p12 := fun hu => cl434 hu
    let p13 := of_not_ne (fun hu => cl54 hu p11 p12)
    let p14 := fun hu => cl308 p13 hu
    let p15 := fun hu => cl439 hu p10 p14 p7 a1
    let p16 := fun hu => cl214 hu a6
    let p17 := fun hu => cl11 hu a0
    let p18 := of_not_ne (fun hu => cl459 p7 hu p16 a1 p17 p0 a3 a5)
    let p19 := fun hu => cl245 p18 hu
    let p20 := of_not_ne (fun hu => cl110 p19 hu p10)
    let p21 := fun hu => cl270 hu p20
    let p22 := fun hu => cl284 hu p6
    let p23 := fun hu => cl449 hu p14 a1
    let p24 := of_not_ne (fun hu => cl46 p22 hu p23)
    let p25 := fun hu => cl302 p13 hu
    let p26 := fun hu => cl325 hu p1
    let p27 := of_not_ne (fun hu => cl62 p25 hu p26)
    let p28 := fun hu => cl321 p27 hu
    let p29 := of_not_ne (fun hu => cl446 p24 p28 hu p25)
    let p30 := fun hu => cl274 hu p29
    cl42 p15 p21 p30
  have cl494 : col 10 ≠ 1 → col 10 ≠ 0 → col 27 ≠ 2 → col 25 ≠ 0 → col 35 ≠ 0 → col 14 ≠ 2 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl447 hu a2 a0 a3 a6
    let p1 := of_not_ne (fun hu => cl58 p0 hu a5)
    let p2 := of_not_ne (fun hu => cl42 a1 a0 hu)
    let p3 := fun hu => cl280 p2 hu
    let p4 := of_not_ne (fun hu => cl142 a4 hu p3)
    cl318 p1 p4
  have cl495 : col 25 ≠ 0 → col 25 ≠ 1 → col 17 ≠ 1 → col 35 ≠ 0 → col 29 ≠ 0 → col 14 ≠ 2 → col 19 ≠ 1 → col 21 ≠ 1 → col 7 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl102 a0 a1 hu)
    let p1 := fun hu => cl340 hu p0
    let p2 := of_not_ne (fun hu => cl70 hu a2 p1)
    let p3 := fun hu => cl266 hu p2
    let p4 := fun hu => cl373 p0 hu
    let p5 := of_not_ne (fun hu => cl494 hu p3 p4 a0 a3 a5 a6)
    let p6 := fun hu => cl270 p5 hu
    let p7 := of_not_ne (fun hu => cl110 hu p6 p4)
    let p8 := fun hu => cl245 hu p7
    let p9 := of_not_ne (fun hu => cl442 p5 hu a4 a7)
    let p10 := fun hu => cl244 hu p9
    cl30 p8 a8 p10
  have cl496 : col 25 = 0 → col 38 = 0 → col 36 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl335 hu a1
    let p1 := fun hu => cl374 a0 hu
    let p2 := of_not_ne (fun hu => cl146 p1 hu a2)
    let p3 := fun hu => cl333 hu p2
    let p4 := of_not_ne (fun hu => cl66 p0 p3 hu)
    let p5 := fun hu => cl347 hu a0
    let p6 := fun hu => cl377 hu a1
    let p7 := fun hu => cl435 hu
    let p8 := of_not_ne (fun hu => cl106 p6 hu p7)
    let p9 := fun hu => cl351 hu p8
    let p10 := of_not_ne (fun hu => cl78 p5 p9 hu)
    cl328 p4 p10
  have cl497 : col 25 = 1 → col 25 ≠ 0 → col 35 ≠ 0 → col 29 ≠ 0 → col 14 ≠ 2 → col 19 ≠ 1 → col 21 ≠ 1 → col 7 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl375 a0 hu
    let p1 := of_not_ne (fun hu => cl146 hu p0 a8)
    let p2 := fun hu => cl248 hu p1
    let p3 := of_not_ne (fun hu => cl30 p2 a7 hu)
    let p4 := fun hu => cl244 p3 hu
    let p5 := fun hu => cl442 hu p4 a3 a6
    let p6 := fun hu => cl247 p3 hu
    let p7 := of_not_ne (fun hu => cl494 p5 hu p6 a1 a2 a4 a5)
    let p8 := fun hu => cl372 a0 hu
    let p9 := of_not_ne (fun hu => cl110 hu p8 p6)
    cl269 p7 p9
  have cl498 : col 25 ≠ 1 → col 25 ≠ 0 → col 7 ≠ 1 → col 35 ≠ 0 → col 29 ≠ 0 → col 14 ≠ 2 → col 19 ≠ 1 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl495 a1 a0 hu a3 a4 a5 a6 a7 a2)
    let p1 := fun hu => cl267 hu p0
    let p2 := of_not_ne (fun hu => cl102 a1 a0 hu)
    let p3 := fun hu => cl373 p2 hu
    let p4 := of_not_ne (fun hu => cl494 p1 hu p3 a1 a3 a5 a6)
    let p5 := of_not_ne (fun hu => cl444 p4 hu p3 a1 a6)
    let p6 := fun hu => cl320 p5 hu
    let p7 := fun hu => cl272 p4 hu
    let p8 := fun hu => cl340 hu p2
    let p9 := fun hu => cl445 hu p8 a1 a6
    let p10 := fun hu => cl282 hu p0
    let p11 := of_not_ne (fun hu => cl46 p9 p10 hu)
    let p12 := fun hu => cl292 p11 hu
    let p13 := of_not_ne (fun hu => cl114 p7 hu p12)
    let p14 := fun hu => cl384 p13 hu
    let p15 := fun hu => cl170 hu p4
    let p16 := fun hu => cl447 hu p3 p1 a1 a6
    let p17 := of_not_ne (fun hu => cl58 p16 hu a5)
    let p18 := fun hu => cl174 hu p17
    let p19 := of_not_ne (fun hu => cl2 p15 p18 hu)
    let p20 := fun hu => cl178 p19 hu
    cl130 p6 p14 p20
  have cl499 : col 25 ≠ 0 → col 35 ≠ 0 → col 36 ≠ 2 → col 29 ≠ 0 → col 14 ≠ 2 → col 19 ≠ 1 → col 21 ≠ 1 → col 7 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl497 hu a0 a1 a3 a4 a5 a6 a7 a2
    cl498 p0 a0 a7 a1 a3 a4 a5 a6
  have cl500 : col 33 ≠ 0 → col 7 ≠ 1 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl492 hu a0 a1 a2 a3)
    let p1 := fun hu => cl224 p0 hu
    let p2 := fun hu => cl433 hu
    let p3 := of_not_ne (fun hu => cl50 p1 hu p2)
    let p4 := fun hu => cl297 p3 hu
    let p5 := fun hu => cl484 hu a2 a3
    let p6 := of_not_ne (fun hu => cl154 hu p4 p5)
    let p7 := fun hu => cl409 hu a3
    let p8 := fun hu => cl496 hu p6 p7
    let p9 := fun hu => cl179 hu p0
    let p10 := of_not_ne (fun hu => cl6 p9 hu a2)
    let p11 := fun hu => cl186 p10 hu
    let p12 := fun hu => cl227 p0 hu
    let p13 := fun hu => cl230 p0 hu
    let p14 := fun hu => cl377 hu p6
    let p15 := fun hu => cl435 hu
    let p16 := of_not_ne (fun hu => cl106 p14 hu p15)
    let p17 := fun hu => cl351 hu p16
    let p18 := fun hu => cl23 p0 hu
    let p19 := fun hu => cl493 hu p17 p13 p18 a0 a2 a3
    let p20 := fun hu => cl400 hu a3
    let p21 := fun hu => cl489 hu p19 a0 p20
    let p22 := of_not_ne (fun hu => cl150 p13 p21 hu)
    let p23 := fun hu => cl403 hu p22
    let p24 := of_not_ne (fun hu => cl134 a0 hu p23)
    let p25 := fun hu => cl390 hu p24
    let p26 := of_not_ne (fun hu => cl122 p12 p25 hu)
    let p27 := fun hu => cl394 p26 hu
    let p28 := of_not_ne (fun hu => cl138 hu p11 p27)
    let p29 := fun hu => cl404 p28 hu
    let p30 := fun hu => cl386 hu p28
    let p31 := fun hu => cl316 hu p26
    let p32 := fun hu => cl183 p10 hu
    cl499 p8 p29 p7 p30 p31 p17 p32 a1
  have cl502 : col 38 = 1 → col 25 ≠ 0 → col 19 ≠ 1 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl486 a0 hu a2)
    let p1 := fun hu => cl326 p0 hu
    let p2 := of_not_ne (fun hu => cl78 p1 a2 hu)
    let p3 := fun hu => cl297 hu a0
    let p4 := fun hu => cl433 hu
    let p5 := of_not_ne (fun hu => cl50 hu p3 p4)
    let p6 := fun hu => cl224 hu p5
    let p7 := fun hu => cl488 hu a2 p6 a3 a4
    let p8 := of_not_ne (fun hu => cl102 a1 p7 hu)
    cl349 p2 p8
  have cl503 : col 10 ≠ 1 → col 10 ≠ 0 → col 19 ≠ 1 → col 25 ≠ 0 → col 35 ≠ 0 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl42 a1 a0 hu)
    let p1 := fun hu => cl271 p0 hu
    cl494 a0 a1 p1 a3 a4 a5 a2
  have cl505 : col 25 ≠ 0 → col 19 ≠ 1 → col 33 = 0 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl389 hu a2
    let p1 := fun hu => cl323 hu a2
    let p2 := fun hu => cl214 hu a4
    let p3 := fun hu => cl200 hu a2
    let p4 := fun hu => cl135 a2 hu
    let p5 := fun hu => cl502 hu a0 a1 a3 a4
    let p6 := fun hu => cl484 hu a3 a4
    let p7 := of_not_ne (fun hu => cl154 hu p5 p6)
    let p8 := fun hu => cl296 hu p7
    let p9 := fun hu => cl433 hu
    let p10 := of_not_ne (fun hu => cl50 p8 hu p9)
    let p11 := fun hu => cl225 hu p10
    let p12 := of_not_ne (fun hu => cl459 a0 hu p2 a1 p3 p4 p11 a3)
    let p13 := fun hu => cl248 p12 hu
    let p14 := fun hu => cl409 hu a4
    let p15 := of_not_ne (fun hu => cl146 p13 hu p14)
    let p16 := fun hu => cl375 hu p15
    let p17 := of_not_ne (fun hu => cl102 a0 p16 hu)
    let p18 := fun hu => cl373 p17 hu
    let p19 := fun hu => cl444 hu p1 p18 a0 a1
    let p20 := fun hu => cl245 p12 hu
    let p21 := of_not_ne (fun hu => cl110 p20 hu p18)
    let p22 := fun hu => cl270 hu p21
    let p23 := of_not_ne (fun hu => cl42 p19 p22 hu)
    let p24 := of_not_ne (fun hu => cl458 p23 p22 hu a0 a1 p3 p4)
    let p25 := fun hu => cl394 p24 hu
    let p26 := fun hu => cl441 hu p0 p25 p11
    let p27 := of_not_ne (fun hu => cl6 p26 hu a3)
    let p28 := fun hu => cl450 p18 hu a0 a1 p3 p4
    let p29 := fun hu => cl280 p23 hu
    let p30 := of_not_ne (fun hu => cl142 hu p28 p29)
    let p31 := fun hu => cl404 hu p30
    let p32 := of_not_ne (fun hu => cl138 p31 hu p25)
    cl186 p27 p32
  have cl506 : col 35 = 0 → col 14 ≠ 2 → col 30 ≠ 1 → col 5 ≠ 0 → col 11 ≠ 2 → col 27 ≠ 0 → col 17 ≠ 0 → col 15 ≠ 0 → col 7 ≠ 1 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl317 hu a0
    let p1 := of_not_ne (fun hu => cl58 p0 hu a1)
    let p2 := fun hu => cl278 hu a0
    let p3 := fun hu => cl473 hu p2 a2 a5 a6 a4 a8 a3 a9 a10
    let p4 := of_not_ne (fun hu => cl62 a7 hu p3)
    cl312 p1 p4
  have cl507 : col 19 ≠ 1 → col 7 ≠ 1 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl500 hu a1 a2 a3)
    let p1 := of_not_ne (fun hu => cl505 hu a0 p0 a2 a3)
    let p2 := fun hu => cl409 hu a3
    let p3 := fun hu => cl496 p1 hu p2
    let p4 := fun hu => cl484 hu a2 a3
    let p5 := of_not_ne (fun hu => cl154 p3 hu p4)
    let p6 := fun hu => cl297 hu p5
    let p7 := fun hu => cl433 hu
    let p8 := of_not_ne (fun hu => cl50 hu p6 p7)
    let p9 := fun hu => cl224 hu p8
    let p10 := fun hu => cl401 p0 hu
    let p11 := fun hu => cl411 hu p5
    let p12 := of_not_ne (fun hu => cl150 p10 p11 hu)
    let p13 := fun hu => cl232 hu p12
    let p14 := of_not_ne (fun hu => cl22 p9 hu p13)
    let p15 := fun hu => cl180 hu p14
    let p16 := of_not_ne (fun hu => cl6 hu p15 a2)
    let p17 := fun hu => cl389 hu p0
    let p18 := fun hu => cl228 p14 hu
    let p19 := of_not_ne (fun hu => cl122 p17 p18 hu)
    let p20 := fun hu => cl394 p19 hu
    let p21 := fun hu => cl182 p16 hu
    let p22 := fun hu => cl371 p1 hu
    let p23 := fun hu => cl214 hu a3
    let p24 := fun hu => cl471 hu p21 p22 a1 p23
    let p25 := fun hu => cl316 hu p19
    let p26 := fun hu => cl347 hu p1
    let p27 := of_not_ne (fun hu => cl78 p26 a0 hu)
    let p28 := fun hu => cl286 hu p27
    let p29 := fun hu => cl338 hu p1
    let p30 := fun hu => cl323 hu p0
    let p31 := fun hu => cl506 hu p25 p18 p9 p28 p22 p29 p30 a1 a2 p23
    let p32 := fun hu => cl185 p16 hu
    let p33 := of_not_ne (fun hu => cl138 p32 hu p20)
    let p34 := fun hu => cl405 p33 hu
    let p35 := of_not_ne (fun hu => cl142 p31 p34 hu)
    let p36 := fun hu => cl280 hu p35
    let p37 := of_not_ne (fun hu => cl42 hu p24 p36)
    let p38 := fun hu => cl260 hu p37
    let p39 := fun hu => cl467 hu p38 a1 p23
    let p40 := fun hu => cl275 p37 hu
    cl482 p16 p20 p39 p40
  have cl508 : col 10 = 0 → col 34 ≠ 2 → col 1 = 0 → col 7 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl260 hu a0
    let p1 := fun hu => cl467 hu p0 a3 a4
    let p2 := fun hu => cl275 a0 hu
    cl482 a2 a1 p1 p2
  have cl509 : col 25 = 0 → col 10 ≠ 0 → col 35 ≠ 1 → col 14 ≠ 2 → col 21 ≠ 0 → col 30 ≠ 1 → col 5 ≠ 0 → col 22 ≠ 0 → col 15 ≠ 0 → col 7 ≠ 1 → col 1 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => cl371 a0 hu
    let p1 := fun hu => cl471 hu a4 p0 a9 a11
    let p2 := of_not_ne (fun hu => cl42 a1 p1 hu)
    let p3 := fun hu => cl280 p2 hu
    let p4 := of_not_ne (fun hu => cl142 hu a2 p3)
    let p5 := fun hu => cl317 hu p4
    let p6 := of_not_ne (fun hu => cl58 p5 hu a3)
    let p7 := fun hu => cl174 hu p6
    let p8 := fun hu => cl172 hu p2
    let p9 := of_not_ne (fun hu => cl2 hu p7 p8)
    let p10 := fun hu => cl176 p9 hu
    let p11 := fun hu => cl338 hu a0
    let p12 := of_not_ne (fun hu => cl506 p4 a3 a5 a6 hu p0 p11 a8 a9 a10 a11)
    let p13 := fun hu => cl289 p12 hu
    let p14 := of_not_ne (fun hu => cl90 a7 hu p13)
    let p15 := fun hu => cl363 p14 hu
    let p16 := fun hu => cl312 p6 hu
    let p17 := of_not_ne (fun hu => cl62 a8 p16 hu)
    let p18 := fun hu => cl322 p17 hu
    cl130 p10 p15 p18
  have cl510 : col 10 = 2 → col 35 ≠ 1 → col 14 ≠ 2 → col 22 ≠ 0 → col 11 ≠ 1 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu a1 p0)
    let p2 := fun hu => cl317 hu p1
    let p3 := of_not_ne (fun hu => cl58 p2 hu a2)
    let p4 := fun hu => cl174 hu p3
    let p5 := fun hu => cl172 hu a0
    let p6 := of_not_ne (fun hu => cl2 hu p4 p5)
    let p7 := fun hu => cl176 p6 hu
    let p8 := fun hu => cl312 p3 hu
    let p9 := of_not_ne (fun hu => cl62 a5 p8 hu)
    let p10 := fun hu => cl322 p9 hu
    let p11 := of_not_ne (fun hu => cl130 p7 hu p10)
    let p12 := fun hu => cl384 hu p11
    let p13 := fun hu => cl274 a0 hu
    let p14 := of_not_ne (fun hu => cl114 hu p12 p13)
    let p15 := fun hu => cl290 hu p14
    let p16 := fun hu => cl363 hu p11
    let p17 := of_not_ne (fun hu => cl90 a3 p16 hu)
    let p18 := fun hu => cl289 hu p17
    cl46 p15 a4 p18
  have cl511 : col 7 ≠ 1 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl500 hu a0 a1 a2)
    let p1 := fun hu => cl389 hu p0
    let p2 := of_not_ne (fun hu => cl507 hu a0 a1 a2)
    let p3 := fun hu => cl351 p2 hu
    let p4 := fun hu => cl435 hu
    let p5 := of_not_ne (fun hu => cl106 hu p3 p4)
    let p6 := fun hu => cl377 p5 hu
    let p7 := fun hu => cl484 hu a1 a2
    let p8 := of_not_ne (fun hu => cl154 p6 hu p7)
    let p9 := fun hu => cl297 hu p8
    let p10 := fun hu => cl433 hu
    let p11 := of_not_ne (fun hu => cl50 hu p9 p10)
    let p12 := fun hu => cl224 hu p11
    let p13 := fun hu => cl401 p0 hu
    let p14 := fun hu => cl411 hu p8
    let p15 := of_not_ne (fun hu => cl150 p13 p14 hu)
    let p16 := fun hu => cl232 hu p15
    let p17 := of_not_ne (fun hu => cl22 p12 hu p16)
    let p18 := fun hu => cl228 p17 hu
    let p19 := of_not_ne (fun hu => cl122 p1 p18 hu)
    let p20 := fun hu => cl394 p19 hu
    let p21 := fun hu => cl180 hu p17
    let p22 := of_not_ne (fun hu => cl6 hu p21 a1)
    let p23 := fun hu => cl214 hu a2
    let p24 := fun hu => cl508 hu p20 p22 a0 p23
    let p25 := fun hu => cl185 p22 hu
    let p26 := of_not_ne (fun hu => cl138 p25 hu p20)
    let p27 := fun hu => cl405 p26 hu
    let p28 := fun hu => cl316 hu p19
    let p29 := fun hu => cl359 hu p5
    let p30 := fun hu => cl285 hu p2
    let p31 := fun hu => cl323 hu p0
    let p32 := fun hu => cl510 hu p27 p28 p29 p30 p31
    let p33 := of_not_ne (fun hu => cl42 p24 hu p32)
    let p34 := fun hu => cl171 hu p33
    let p35 := fun hu => cl273 p33 hu
    let p36 := fun hu => cl267 p33 hu
    let p37 := fun hu => cl182 p22 hu
    let p38 := fun hu => cl509 hu p24 p27 p28 p37 p18 p12 p29 p31 a0 a1 p23
    let p39 := fun hu => cl348 p2 hu
    let p40 := of_not_ne (fun hu => cl102 p38 p39 hu)
    let p41 := fun hu => cl340 hu p40
    let p42 := of_not_ne (fun hu => cl70 hu p36 p41)
    let p43 := fun hu => cl281 hu p42
    let p44 := of_not_ne (fun hu => cl46 p43 p30 hu)
    let p45 := fun hu => cl292 p44 hu
    let p46 := of_not_ne (fun hu => cl114 hu p35 p45)
    let p47 := fun hu => cl383 p46 hu
    let p48 := fun hu => cl289 p44 hu
    let p49 := of_not_ne (fun hu => cl90 p29 hu p48)
    let p50 := fun hu => cl363 p49 hu
    let p51 := of_not_ne (fun hu => cl130 p47 p50 hu)
    let p52 := fun hu => cl178 hu p51
    let p53 := of_not_ne (fun hu => cl2 hu p34 p52)
    let p54 := fun hu => cl173 p53 hu
    let p55 := fun hu => cl322 hu p51
    let p56 := of_not_ne (fun hu => cl62 p31 hu p55)
    let p57 := fun hu => cl312 hu p56
    cl58 p54 p57 p28
  have cl512 : col 33 = 0 → col 10 = 1 → col 14 ≠ 2 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl171 hu a1
    let p1 := fun hu => cl273 a1 hu
    let p2 := fun hu => cl267 a1 hu
    let p3 := of_not_ne (fun hu => cl511 hu a3 a4)
    let p4 := fun hu => cl249 p3 hu
    let p5 := fun hu => cl409 hu a4
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl374 hu p6
    let p8 := of_not_ne (fun hu => cl505 p7 hu a0 a3 a4)
    let p9 := fun hu => cl348 p8 hu
    let p10 := of_not_ne (fun hu => cl102 p7 p9 hu)
    let p11 := fun hu => cl340 hu p10
    let p12 := of_not_ne (fun hu => cl70 hu p2 p11)
    let p13 := fun hu => cl281 hu p12
    let p14 := fun hu => cl285 hu p8
    let p15 := of_not_ne (fun hu => cl46 p13 p14 hu)
    let p16 := fun hu => cl292 p15 hu
    let p17 := of_not_ne (fun hu => cl114 hu p1 p16)
    let p18 := fun hu => cl383 p17 hu
    let p19 := fun hu => cl351 p8 hu
    let p20 := fun hu => cl435 hu
    let p21 := of_not_ne (fun hu => cl106 hu p19 p20)
    let p22 := fun hu => cl359 hu p21
    let p23 := fun hu => cl289 p15 hu
    let p24 := of_not_ne (fun hu => cl90 p22 hu p23)
    let p25 := fun hu => cl363 p24 hu
    let p26 := of_not_ne (fun hu => cl130 p18 p25 hu)
    let p27 := fun hu => cl178 hu p26
    let p28 := of_not_ne (fun hu => cl2 hu p0 p27)
    let p29 := fun hu => cl173 p28 hu
    let p30 := fun hu => cl323 hu a0
    let p31 := fun hu => cl322 hu p26
    let p32 := of_not_ne (fun hu => cl62 p30 hu p31)
    let p33 := fun hu => cl312 hu p32
    cl58 p29 p33 a2
  have cl513 : col 1 = 1 → col 10 ≠ 2 → col 34 ≠ 2 → col 7 = 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl183 a0 hu
    let p1 := of_not_ne (fun hu => cl438 a3 p0 hu a1 a4)
    let p2 := fun hu => cl186 a0 hu
    let p3 := of_not_ne (fun hu => cl138 hu p2 a2)
    cl386 p1 p3
  have cl514 : col 10 = 1 → col 30 = 2 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl45 a0 hu
    let p1 := fun hu => cl394 a1 hu
    let p2 := of_not_ne (fun hu => cl511 hu a2 a3)
    let p3 := fun hu => cl214 hu a3
    let p4 := fun hu => cl513 hu p0 p1 p2 p3
    let p5 := of_not_ne (fun hu => cl6 hu p4 a2)
    let p6 := fun hu => cl124 hu a1
    let p7 := of_not_ne (fun hu => cl441 p5 p6 p1 hu)
    let p8 := fun hu => cl225 p7 hu
    let p9 := fun hu => cl433 hu
    let p10 := of_not_ne (fun hu => cl50 hu p8 p9)
    let p11 := fun hu => cl296 p10 hu
    let p12 := fun hu => cl484 hu a2 a3
    let p13 := of_not_ne (fun hu => cl154 p11 hu p12)
    let p14 := fun hu => cl378 hu p13
    let p15 := fun hu => cl435 hu
    let p16 := of_not_ne (fun hu => cl106 hu p14 p15)
    let p17 := fun hu => cl359 hu p16
    let p18 := fun hu => cl267 a0 hu
    let p19 := fun hu => cl249 p2 hu
    let p20 := fun hu => cl409 hu a3
    let p21 := of_not_ne (fun hu => cl146 hu p19 p20)
    let p22 := fun hu => cl374 hu p21
    let p23 := fun hu => cl332 hu p21
    let p24 := of_not_ne (fun hu => cl486 p13 p23 hu)
    let p25 := fun hu => cl348 p24 hu
    let p26 := of_not_ne (fun hu => cl102 p22 p25 hu)
    let p27 := fun hu => cl340 hu p26
    let p28 := of_not_ne (fun hu => cl70 hu p18 p27)
    let p29 := fun hu => cl281 hu p28
    let p30 := fun hu => cl285 hu p24
    let p31 := of_not_ne (fun hu => cl46 p29 p30 hu)
    let p32 := fun hu => cl289 p31 hu
    let p33 := of_not_ne (fun hu => cl90 p17 hu p32)
    let p34 := fun hu => cl309 hu p33
    let p35 := fun hu => cl434 hu
    let p36 := of_not_ne (fun hu => cl54 hu p34 p35)
    let p37 := fun hu => cl302 p36 hu
    let p38 := fun hu => cl316 hu a1
    let p39 := fun hu => cl512 hu a0 p38 a2 a3
    let p40 := fun hu => cl391 a1 hu
    let p41 := of_not_ne (fun hu => cl134 p39 hu p40)
    let p42 := fun hu => cl324 hu p41
    let p43 := fun hu => cl273 a0 hu
    let p44 := fun hu => cl292 p31 hu
    let p45 := of_not_ne (fun hu => cl114 hu p43 p44)
    let p46 := fun hu => cl383 p45 hu
    let p47 := fun hu => cl363 p33 hu
    let p48 := of_not_ne (fun hu => cl130 p46 p47 hu)
    let p49 := fun hu => cl322 hu p48
    cl62 p37 p42 p49
  have cl515 : col 1 = 0 → col 10 = 2 → col 34 ≠ 2 → col 14 ≠ 2 → col 30 ≠ 0 → col 16 ≠ 0 → col 38 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl441 a0 a4 a2 hu)
    let p1 := fun hu => cl225 p0 hu
    let p2 := fun hu => cl433 hu
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl296 p3 hu
    let p5 := of_not_ne (fun hu => cl154 p4 hu a6)
    let p6 := fun hu => cl378 hu p5
    let p7 := fun hu => cl435 hu
    let p8 := of_not_ne (fun hu => cl106 hu p6 p7)
    let p9 := fun hu => cl359 hu p8
    let p10 := of_not_ne (fun hu => cl486 p5 a5 hu)
    let p11 := fun hu => cl285 hu p10
    let p12 := fun hu => cl185 a0 hu
    let p13 := of_not_ne (fun hu => cl138 p12 hu a2)
    let p14 := fun hu => cl405 p13 hu
    let p15 := of_not_ne (fun hu => cl510 a1 p14 a3 p9 p11 hu)
    let p16 := fun hu => cl323 p15 hu
    let p17 := fun hu => cl179 a0 hu
    let p18 := of_not_ne (fun hu => cl479 a1 p9 p11 hu p16 p17 a7)
    let p19 := fun hu => cl302 hu p15
    let p20 := fun hu => cl434 hu
    let p21 := of_not_ne (fun hu => cl54 p19 hu p20)
    cl195 p18 p21
  have cl516 : col 30 = 2 → col 10 ≠ 0 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl514 hu a0 a2 a3
    let p1 := of_not_ne (fun hu => cl511 hu a2 a3)
    let p2 := fun hu => cl246 p1 hu
    let p3 := of_not_ne (fun hu => cl42 a1 p0 hu)
    let p4 := fun hu => cl271 p3 hu
    let p5 := of_not_ne (fun hu => cl110 hu p2 p4)
    let p6 := fun hu => cl371 hu p5
    let p7 := fun hu => cl394 a0 hu
    let p8 := fun hu => cl316 hu a0
    let p9 := fun hu => cl124 hu a0
    let p10 := fun hu => cl249 p1 hu
    let p11 := fun hu => cl409 hu a3
    let p12 := of_not_ne (fun hu => cl146 hu p10 p11)
    let p13 := fun hu => cl332 hu p12
    let p14 := fun hu => cl484 hu a2 a3
    let p15 := fun hu => cl515 hu p3 p7 p8 p9 p13 p14 a2
    let p16 := of_not_ne (fun hu => cl6 p15 hu a2)
    let p17 := fun hu => cl186 p16 hu
    let p18 := of_not_ne (fun hu => cl138 hu p17 p7)
    let p19 := fun hu => cl404 p18 hu
    let p20 := of_not_ne (fun hu => cl503 p0 a1 hu p6 p19 p8)
    let p21 := fun hu => cl351 p20 hu
    let p22 := fun hu => cl435 hu
    let p23 := of_not_ne (fun hu => cl106 hu p21 p22)
    let p24 := fun hu => cl180 p16 hu
    let p25 := fun hu => cl229 hu a0
    let p26 := of_not_ne (fun hu => cl22 hu p24 p25)
    let p27 := fun hu => cl224 p26 hu
    let p28 := fun hu => cl433 hu
    let p29 := of_not_ne (fun hu => cl50 p27 hu p28)
    let p30 := fun hu => cl297 p29 hu
    let p31 := of_not_ne (fun hu => cl154 hu p30 p14)
    cl377 p23 p31
  have cl517 : col 19 = 1 → col 5 ≠ 1 → col 10 = 2 → col 38 ≠ 2 → col 1 ≠ 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl351 a0 hu
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl106 hu p0 p1)
    let p3 := fun hu => cl359 hu p2
    let p4 := fun hu => cl285 hu a0
    let p5 := fun hu => cl377 p2 hu
    let p6 := of_not_ne (fun hu => cl154 p5 hu a3)
    let p7 := fun hu => cl411 hu p6
    let p8 := fun hu => cl297 hu p6
    let p9 := fun hu => cl433 hu
    let p10 := of_not_ne (fun hu => cl50 hu p8 p9)
    let p11 := fun hu => cl224 hu p10
    let p12 := of_not_ne (fun hu => cl22 p11 a1 hu)
    let p13 := fun hu => cl232 p12 hu
    let p14 := of_not_ne (fun hu => cl150 hu p7 p13)
    let p15 := fun hu => cl401 hu p14
    let p16 := of_not_ne (fun hu => cl479 a2 p3 p4 hu p15 p11 a4)
    let p17 := fun hu => cl395 hu p14
    let p18 := of_not_ne (fun hu => cl126 p17 hu a5)
    cl198 p16 p18
  have cl518 : col 33 ≠ 1 → col 19 ≠ 1 → col 5 ≠ 1 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl511 hu a3 a4)
    let p1 := fun hu => cl249 p0 hu
    let p2 := fun hu => cl409 hu a4
    let p3 := of_not_ne (fun hu => cl146 hu p1 p2)
    let p4 := fun hu => cl332 hu p3
    let p5 := fun hu => cl486 hu p4 a1
    let p6 := fun hu => cl484 hu a3 a4
    let p7 := of_not_ne (fun hu => cl154 hu p5 p6)
    let p8 := fun hu => cl410 hu p7
    let p9 := fun hu => cl374 hu p3
    let p10 := fun hu => cl31 hu p0
    let p11 := fun hu => cl214 hu a4
    let p12 := of_not_ne (fun hu => cl459 p9 p10 p11 a1 hu a0 a2 a3)
    let p13 := fun hu => cl11 p12 hu
    let p14 := fun hu => cl505 p9 a1 hu a3 a4
    let p15 := fun hu => cl400 hu a4
    let p16 := fun hu => cl489 hu p13 p14 p15
    let p17 := of_not_ne (fun hu => cl134 p14 a0 hu)
    let p18 := fun hu => cl403 p17 hu
    cl150 p8 p16 p18
  have cl519 : col 5 ≠ 1 → col 10 = 2 → col 30 ≠ 2 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl511 hu a3 a4)
    let p1 := fun hu => cl249 p0 hu
    let p2 := fun hu => cl409 hu a4
    let p3 := of_not_ne (fun hu => cl146 hu p1 p2)
    let p4 := fun hu => cl332 hu p3
    let p5 := fun hu => cl484 hu a3 a4
    let p6 := fun hu => cl400 hu a4
    let p7 := fun hu => cl517 hu a0 a1 p5 a3 p6
    let p8 := fun hu => cl486 hu p4 p7
    let p9 := of_not_ne (fun hu => cl154 hu p8 p5)
    let p10 := fun hu => cl410 hu p9
    let p11 := of_not_ne (fun hu => cl518 hu p7 a0 a3 a4)
    let p12 := fun hu => cl402 p11 hu
    let p13 := fun hu => cl390 hu p11
    let p14 := of_not_ne (fun hu => cl122 hu p13 a2)
    let p15 := fun hu => cl227 hu p14
    let p16 := of_not_ne (fun hu => cl22 p15 a0 hu)
    let p17 := fun hu => cl232 p16 hu
    cl150 p10 p12 p17
  have cl520 : col 10 = 2 → col 30 ≠ 2 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl519 hu a0 a1 a2 a3)
    let p1 := fun hu => cl225 p0 hu
    let p2 := fun hu => cl433 hu
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl296 p3 hu
    let p5 := fun hu => cl484 hu a2 a3
    let p6 := of_not_ne (fun hu => cl154 p4 hu p5)
    let p7 := fun hu => cl378 hu p6
    let p8 := fun hu => cl435 hu
    let p9 := of_not_ne (fun hu => cl106 hu p7 p8)
    let p10 := fun hu => cl359 hu p9
    let p11 := of_not_ne (fun hu => cl511 hu a2 a3)
    let p12 := fun hu => cl249 p11 hu
    let p13 := fun hu => cl409 hu a3
    let p14 := of_not_ne (fun hu => cl146 hu p12 p13)
    let p15 := fun hu => cl332 hu p14
    let p16 := of_not_ne (fun hu => cl486 p6 p15 hu)
    let p17 := fun hu => cl285 hu p16
    let p18 := fun hu => cl228 p0 hu
    let p19 := of_not_ne (fun hu => cl122 hu p18 a1)
    let p20 := fun hu => cl389 p19 hu
    let p21 := fun hu => cl23 hu p0
    let p22 := of_not_ne (fun hu => cl479 a0 p10 p17 hu p20 p21 a2)
    let p23 := fun hu => cl198 p22 hu
    let p24 := fun hu => cl400 hu a3
    let p25 := of_not_ne (fun hu => cl126 hu p23 p24)
    let p26 := fun hu => cl395 p25 hu
    let p27 := fun hu => cl231 p0 hu
    let p28 := fun hu => cl201 p22 hu
    let p29 := of_not_ne (fun hu => cl134 p20 p28 hu)
    let p30 := fun hu => cl403 p29 hu
    cl150 p26 p27 p30
  have cl521 : col 33 = 2 → col 2 ≠ 0 → col 37 ≠ 1 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl403 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu a2 p0)
    let p2 := fun hu => cl395 hu p1
    let p3 := fun hu => cl202 hu a0
    let p4 := of_not_ne (fun hu => cl10 a1 hu p3)
    let p5 := fun hu => cl198 p4 hu
    cl126 p2 p5 a3
  have cl522 : col 19 = 1 → col 28 ≠ 1 → col 17 ≠ 1 → col 30 ≠ 2 → col 25 ≠ 0 → col 38 ≠ 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl351 a0 hu
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl106 hu p0 p1)
    let p3 := fun hu => cl377 p2 hu
    let p4 := of_not_ne (fun hu => cl154 p3 hu a5)
    let p5 := fun hu => cl297 hu p4
    let p6 := fun hu => cl433 hu
    let p7 := of_not_ne (fun hu => cl50 hu p5 p6)
    let p8 := fun hu => cl224 hu p7
    let p9 := fun hu => cl359 hu p2
    let p10 := fun hu => cl348 a0 hu
    let p11 := of_not_ne (fun hu => cl102 a4 p10 hu)
    let p12 := fun hu => cl340 hu p11
    let p13 := of_not_ne (fun hu => cl70 hu a2 p12)
    let p14 := fun hu => cl281 hu p13
    let p15 := fun hu => cl285 hu a0
    let p16 := of_not_ne (fun hu => cl46 p14 p15 hu)
    let p17 := fun hu => cl289 p16 hu
    let p18 := of_not_ne (fun hu => cl90 p9 hu p17)
    let p19 := fun hu => cl309 hu p18
    let p20 := fun hu => cl434 hu
    let p21 := of_not_ne (fun hu => cl54 hu p19 p20)
    let p22 := fun hu => cl302 p21 hu
    let p23 := fun hu => cl292 p16 hu
    let p24 := of_not_ne (fun hu => cl114 hu a1 p23)
    let p25 := fun hu => cl383 p24 hu
    let p26 := fun hu => cl363 p18 hu
    let p27 := of_not_ne (fun hu => cl130 p25 p26 hu)
    let p28 := fun hu => cl322 hu p27
    let p29 := of_not_ne (fun hu => cl62 p22 hu p28)
    let p30 := fun hu => cl324 p29 hu
    let p31 := fun hu => cl194 hu p21
    let p32 := fun hu => cl411 hu p4
    let p33 := fun hu => cl521 hu p31 p32 a6
    let p34 := of_not_ne (fun hu => cl134 hu p30 p33)
    let p35 := fun hu => cl389 hu p34
    let p36 := of_not_ne (fun hu => cl122 p35 hu a3)
    let p37 := fun hu => cl228 hu p36
    let p38 := fun hu => cl401 p34 hu
    let p39 := of_not_ne (fun hu => cl150 p38 p32 hu)
    let p40 := fun hu => cl232 hu p39
    cl22 p8 p37 p40
  have cl523 : col 10 ≠ 0 → col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl516 hu a0 a1 a2
    let p1 := fun hu => cl520 hu p0 a1 a2
    let p2 := of_not_ne (fun hu => cl42 a0 hu p1)
    let p3 := fun hu => cl273 p2 hu
    let p4 := fun hu => cl267 p2 hu
    let p5 := of_not_ne (fun hu => cl511 hu a1 a2)
    let p6 := fun hu => cl249 p5 hu
    let p7 := fun hu => cl409 hu a2
    let p8 := of_not_ne (fun hu => cl146 hu p6 p7)
    let p9 := fun hu => cl374 hu p8
    let p10 := fun hu => cl484 hu a1 a2
    let p11 := fun hu => cl400 hu a2
    let p12 := fun hu => cl522 hu p3 p4 p0 p9 p10 p11
    let p13 := fun hu => cl332 hu p8
    let p14 := fun hu => cl486 hu p13 p12
    let p15 := of_not_ne (fun hu => cl154 hu p14 p10)
    let p16 := fun hu => cl296 hu p15
    let p17 := fun hu => cl433 hu
    let p18 := of_not_ne (fun hu => cl50 p16 hu p17)
    let p19 := fun hu => cl225 hu p18
    let p20 := of_not_ne (fun hu => cl518 hu p12 p19 a1 a2)
    let p21 := fun hu => cl390 hu p20
    let p22 := of_not_ne (fun hu => cl122 hu p21 p0)
    let p23 := fun hu => cl227 hu p22
    let p24 := fun hu => cl410 hu p15
    let p25 := fun hu => cl402 p20 hu
    let p26 := of_not_ne (fun hu => cl150 p24 p25 hu)
    let p27 := fun hu => cl232 hu p26
    cl22 p23 p19 p27
  have cl524 : col 1 ≠ 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl511 hu a0 a1)
    let p1 := fun hu => cl249 p0 hu
    let p2 := fun hu => cl409 hu a1
    let p3 := of_not_ne (fun hu => cl146 hu p1 p2)
    let p4 := fun hu => cl374 hu p3
    let p5 := of_not_ne (fun hu => cl523 hu a0 a1)
    let p6 := fun hu => cl269 p5 hu
    let p7 := fun hu => cl246 p0 hu
    let p8 := of_not_ne (fun hu => cl110 p6 p7 hu)
    let p9 := fun hu => cl373 hu p8
    let p10 := of_not_ne (fun hu => cl102 p4 hu p9)
    let p11 := fun hu => cl348 hu p10
    let p12 := fun hu => cl275 p5 hu
    let p13 := fun hu => cl44 p5 hu
    let p14 := fun hu => cl214 hu a1
    let p15 := of_not_ne (fun hu => cl438 p0 hu p12 p13 p14)
    let p16 := fun hu => cl183 hu p15
    let p17 := of_not_ne (fun hu => cl6 hu p16 a0)
    let p18 := fun hu => cl179 p17 hu
    cl488 p10 p11 p18 a0 a1
  have cl525 : col 33 ≠ 0 → col 33 ≠ 1 → col 2 ≠ 1 → col 37 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl489 hu a2 a0 a4
    let p1 := of_not_ne (fun hu => cl134 a0 a1 hu)
    let p2 := fun hu => cl403 p1 hu
    cl150 a3 p0 p2
  have cl526 : col 25 ≠ 0 → col 5 = 0 → col 10 = 0 → col 19 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl227 a1 hu
    let p1 := fun hu => cl278 a2 hu
    let p2 := fun hu => cl409 hu a4
    let p3 := fun hu => cl275 a2 hu
    let p4 := fun hu => cl224 a1 hu
    let p5 := fun hu => cl433 hu
    let p6 := of_not_ne (fun hu => cl50 p4 hu p5)
    let p7 := fun hu => cl300 p6 hu
    let p8 := of_not_ne (fun hu => cl524 hu a4)
    let p9 := fun hu => cl190 p8 hu
    let p10 := of_not_ne (fun hu => cl162 hu p7 p9)
    let p11 := fun hu => cl209 hu p10
    let p12 := fun hu => cl214 hu a4
    let p13 := of_not_ne (fun hu => cl14 p11 hu p12)
    let p14 := fun hu => cl207 p13 hu
    let p15 := fun hu => cl204 p13 hu
    let p16 := of_not_ne (fun hu => cl499 a0 p1 p2 p3 hu a3 p14 p15)
    let p17 := fun hu => cl316 p16 hu
    let p18 := of_not_ne (fun hu => cl122 p0 hu p17)
    let p19 := fun hu => cl390 p18 hu
    let p20 := fun hu => cl254 hu p10
    let p21 := fun hu => cl259 hu a4
    let p22 := of_not_ne (fun hu => cl34 p20 hu p21)
    let p23 := fun hu => cl192 hu p22
    let p24 := fun hu => cl230 a1 hu
    let p25 := fun hu => cl400 hu a4
    let p26 := of_not_ne (fun hu => cl525 hu p19 p23 p24 p25)
    let p27 := fun hu => cl323 hu p26
    let p28 := of_not_ne (fun hu => cl444 a2 p27 hu a0 a3)
    let p29 := fun hu => cl373 hu p28
    let p30 := of_not_ne (fun hu => cl102 a0 hu p29)
    let p31 := fun hu => cl393 p18 hu
    let p32 := fun hu => cl187 p8 hu
    let p33 := of_not_ne (fun hu => cl138 hu p31 p32)
    let p34 := fun hu => cl319 p16 hu
    let p35 := fun hu => cl200 hu p26
    let p36 := of_not_ne (fun hu => cl451 p33 p14 p34 a0 hu a3 p35 p19 p12)
    let p37 := fun hu => cl248 p36 hu
    let p38 := of_not_ne (fun hu => cl146 p37 hu p2)
    cl375 p30 p38
  have cl527 : col 5 = 0 → col 10 = 0 → col 19 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl526 hu a0 a1 a2 a3)
    let p1 := fun hu => cl374 p0 hu
    let p2 := fun hu => cl409 hu a3
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl333 hu p3
    let p5 := fun hu => cl347 hu p0
    let p6 := of_not_ne (fun hu => cl78 p5 a2 hu)
    let p7 := fun hu => cl328 hu p6
    let p8 := of_not_ne (fun hu => cl66 hu p4 p7)
    let p9 := fun hu => cl329 p8 hu
    let p10 := fun hu => cl230 a0 hu
    let p11 := fun hu => cl496 p0 hu p2
    let p12 := fun hu => cl224 a0 hu
    let p13 := fun hu => cl433 hu
    let p14 := of_not_ne (fun hu => cl50 p12 hu p13)
    let p15 := fun hu => cl297 p14 hu
    let p16 := of_not_ne (fun hu => cl154 p11 p15 hu)
    let p17 := fun hu => cl412 hu p16
    let p18 := of_not_ne (fun hu => cl150 p10 hu p17)
    let p19 := fun hu => cl396 hu p18
    let p20 := fun hu => cl400 hu a3
    cl126 p9 p19 p20
  have cl528 : col 10 = 0 → col 19 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl527 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl524 hu a2)
    let p2 := fun hu => cl181 p1 hu
    let p3 := of_not_ne (fun hu => cl22 p0 hu p2)
    let p4 := fun hu => cl231 p3 hu
    let p5 := fun hu => cl225 p3 hu
    let p6 := fun hu => cl433 hu
    let p7 := of_not_ne (fun hu => cl50 hu p5 p6)
    let p8 := fun hu => cl296 p7 hu
    let p9 := fun hu => cl299 p7 hu
    let p10 := fun hu => cl190 p1 hu
    let p11 := of_not_ne (fun hu => cl162 p9 hu p10)
    let p12 := fun hu => cl210 hu p11
    let p13 := fun hu => cl214 hu a2
    let p14 := of_not_ne (fun hu => cl14 hu p12 p13)
    let p15 := fun hu => cl206 p14 hu
    let p16 := fun hu => cl184 p1 hu
    let p17 := of_not_ne (fun hu => cl86 p15 hu p16)
    let p18 := fun hu => cl260 hu a0
    let p19 := of_not_ne (fun hu => cl467 p17 p18 hu p13)
    let p20 := fun hu => cl249 p19 hu
    let p21 := fun hu => cl409 hu a2
    let p22 := of_not_ne (fun hu => cl146 hu p20 p21)
    let p23 := fun hu => cl332 hu p22
    let p24 := fun hu => cl486 hu p23 a1
    let p25 := of_not_ne (fun hu => cl154 p8 p24 hu)
    let p26 := fun hu => cl412 hu p25
    let p27 := of_not_ne (fun hu => cl150 hu p4 p26)
    let p28 := fun hu => cl395 hu p27
    let p29 := fun hu => cl337 hu p25
    let p30 := of_not_ne (fun hu => cl66 p23 hu p29)
    let p31 := fun hu => cl330 p30 hu
    let p32 := fun hu => cl400 hu a2
    cl126 p28 p31 p32
  have cl529 : col 16 ≠ 0 → col 16 ≠ 1 → col 38 ≠ 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl486 hu a0 a3
    let p1 := of_not_ne (fun hu => cl66 a0 a1 hu)
    let p2 := fun hu => cl337 p1 hu
    cl154 a2 p0 p2
  have cl530 : col 15 = 0 → col 10 = 2 → col 17 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl302 hu a0
    let p1 := fun hu => cl434 hu
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl320 a0 hu
    let p4 := of_not_ne (fun hu => cl463 a1 p3 hu a2 a3)
    cl309 p2 p4
  have cl531 : col 37 = 0 → col 5 = 1 → col 19 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl528 hu a2 a3
    let p1 := fun hu => cl225 a1 hu
    let p2 := fun hu => cl433 hu
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl299 p3 hu
    let p5 := of_not_ne (fun hu => cl524 hu a3)
    let p6 := fun hu => cl190 p5 hu
    let p7 := of_not_ne (fun hu => cl162 p4 hu p6)
    let p8 := fun hu => cl210 hu p7
    let p9 := fun hu => cl214 hu a3
    let p10 := of_not_ne (fun hu => cl14 hu p8 p9)
    let p11 := fun hu => cl206 p10 hu
    let p12 := fun hu => cl395 hu a0
    let p13 := fun hu => cl400 hu a3
    let p14 := of_not_ne (fun hu => cl126 p12 hu p13)
    let p15 := fun hu => cl330 hu p14
    let p16 := fun hu => cl410 a0 hu
    let p17 := of_not_ne (fun hu => cl529 hu p15 p16 a2)
    let p18 := fun hu => cl332 p17 hu
    let p19 := fun hu => cl409 hu a3
    let p20 := of_not_ne (fun hu => cl146 p18 hu p19)
    let p21 := fun hu => cl375 hu p20
    let p22 := fun hu => cl326 p17 hu
    let p23 := of_not_ne (fun hu => cl78 p22 a2 hu)
    let p24 := fun hu => cl349 p23 hu
    let p25 := of_not_ne (fun hu => cl102 hu p21 p24)
    let p26 := fun hu => cl371 p25 hu
    let p27 := fun hu => cl249 hu p20
    let p28 := fun hu => cl471 hu p11 p26 p27 p9
    let p29 := of_not_ne (fun hu => cl42 p0 p28 hu)
    let p30 := fun hu => cl184 p5 hu
    let p31 := of_not_ne (fun hu => cl86 p11 hu p30)
    let p32 := fun hu => cl357 p31 hu
    let p33 := fun hu => cl277 p29 hu
    let p34 := of_not_ne (fun hu => cl118 hu p32 p33)
    let p35 := fun hu => cl386 p34 hu
    let p36 := fun hu => cl187 p5 hu
    let p37 := of_not_ne (fun hu => cl138 p35 hu p36)
    let p38 := fun hu => cl405 p37 hu
    let p39 := fun hu => cl338 hu p25
    let p40 := fun hu => cl286 hu p23
    let p41 := fun hu => cl530 hu p29 p39 p40
    let p42 := fun hu => cl401 hu a0
    let p43 := fun hu => cl255 hu p7
    let p44 := fun hu => cl259 hu a3
    let p45 := of_not_ne (fun hu => cl34 hu p43 p44)
    let p46 := fun hu => cl191 hu p45
    let p47 := fun hu => cl151 a0 hu
    let p48 := fun hu => cl521 hu p46 p47 p13
    let p49 := of_not_ne (fun hu => cl134 p42 hu p48)
    let p50 := fun hu => cl324 hu p49
    let p51 := of_not_ne (fun hu => cl62 p41 p50 hu)
    let p52 := fun hu => cl313 hu p51
    let p53 := fun hu => cl268 p29 hu
    let p54 := of_not_ne (fun hu => cl70 p39 hu p53)
    let p55 := fun hu => cl282 hu p54
    let p56 := of_not_ne (fun hu => cl46 hu p55 p40)
    let p57 := fun hu => cl287 p56 hu
    cl510 p29 p38 p52 p57 p55 p41
  have cl532 : col 5 = 1 → col 19 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl228 a0 hu
    let p1 := fun hu => cl528 hu a1 a2
    let p2 := fun hu => cl225 a0 hu
    let p3 := fun hu => cl433 hu
    let p4 := of_not_ne (fun hu => cl50 hu p2 p3)
    let p5 := fun hu => cl299 p4 hu
    let p6 := of_not_ne (fun hu => cl524 hu a2)
    let p7 := fun hu => cl190 p6 hu
    let p8 := of_not_ne (fun hu => cl162 p5 hu p7)
    let p9 := fun hu => cl210 hu p8
    let p10 := fun hu => cl214 hu a2
    let p11 := of_not_ne (fun hu => cl14 hu p9 p10)
    let p12 := fun hu => cl206 p11 hu
    let p13 := fun hu => cl296 p4 hu
    let p14 := fun hu => cl531 hu a0 a1 a2
    let p15 := fun hu => cl231 a0 hu
    let p16 := of_not_ne (fun hu => cl150 p14 p15 hu)
    let p17 := fun hu => cl412 p16 hu
    let p18 := of_not_ne (fun hu => cl154 p13 hu p17)
    let p19 := of_not_ne (fun hu => cl486 p18 hu a1)
    let p20 := fun hu => cl332 p19 hu
    let p21 := fun hu => cl409 hu a2
    let p22 := of_not_ne (fun hu => cl146 p20 hu p21)
    let p23 := fun hu => cl375 hu p22
    let p24 := fun hu => cl326 p19 hu
    let p25 := of_not_ne (fun hu => cl78 p24 a1 hu)
    let p26 := fun hu => cl349 p25 hu
    let p27 := of_not_ne (fun hu => cl102 hu p23 p26)
    let p28 := fun hu => cl371 p27 hu
    let p29 := fun hu => cl249 hu p22
    let p30 := fun hu => cl471 hu p12 p28 p29 p10
    let p31 := of_not_ne (fun hu => cl42 p1 p30 hu)
    let p32 := fun hu => cl184 p6 hu
    let p33 := of_not_ne (fun hu => cl86 p12 hu p32)
    let p34 := fun hu => cl357 p33 hu
    let p35 := fun hu => cl277 p31 hu
    let p36 := of_not_ne (fun hu => cl118 hu p34 p35)
    let p37 := fun hu => cl386 p36 hu
    let p38 := fun hu => cl187 p6 hu
    let p39 := of_not_ne (fun hu => cl138 p37 hu p38)
    let p40 := fun hu => cl405 p39 hu
    let p41 := fun hu => cl378 hu p18
    let p42 := fun hu => cl435 hu
    let p43 := of_not_ne (fun hu => cl106 hu p41 p42)
    let p44 := fun hu => cl359 hu p43
    let p45 := fun hu => cl338 hu p27
    let p46 := fun hu => cl268 p31 hu
    let p47 := of_not_ne (fun hu => cl70 p45 hu p46)
    let p48 := fun hu => cl282 hu p47
    let p49 := fun hu => cl449 hu p44 a1
    let p50 := fun hu => cl530 hu p31 p45 p49
    let p51 := of_not_ne (fun hu => cl510 p31 p40 hu p44 p48 p50)
    let p52 := fun hu => cl316 p51 hu
    let p53 := of_not_ne (fun hu => cl122 hu p0 p52)
    let p54 := fun hu => cl389 p53 hu
    let p55 := fun hu => cl313 p51 hu
    let p56 := of_not_ne (fun hu => cl62 p50 hu p55)
    let p57 := fun hu => cl324 p56 hu
    let p58 := fun hu => cl329 p19 hu
    let p59 := fun hu => cl400 hu a2
    let p60 := of_not_ne (fun hu => cl126 p58 hu p59)
    let p61 := fun hu => cl198 hu p60
    cl525 p54 p57 p61 p14 p59
  have cl533 : col 25 = 0 → col 19 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl532 hu a1 a2
    let p1 := of_not_ne (fun hu => cl524 hu a2)
    let p2 := fun hu => cl181 p1 hu
    let p3 := of_not_ne (fun hu => cl22 hu p0 p2)
    let p4 := fun hu => cl230 p3 hu
    let p5 := fun hu => cl374 a0 hu
    let p6 := fun hu => cl409 hu a2
    let p7 := of_not_ne (fun hu => cl146 p5 hu p6)
    let p8 := fun hu => cl333 hu p7
    let p9 := fun hu => cl496 a0 hu p6
    let p10 := of_not_ne (fun hu => cl529 hu p8 p9 a1)
    let p11 := fun hu => cl329 p10 hu
    let p12 := fun hu => cl400 hu a2
    let p13 := of_not_ne (fun hu => cl126 p11 hu p12)
    let p14 := fun hu => cl396 p13 hu
    let p15 := of_not_ne (fun hu => cl150 p4 p14 hu)
    let p16 := fun hu => cl224 p3 hu
    let p17 := fun hu => cl433 hu
    let p18 := of_not_ne (fun hu => cl50 p16 hu p17)
    let p19 := fun hu => cl297 p18 hu
    let p20 := of_not_ne (fun hu => cl154 p9 p19 hu)
    cl412 p15 p20
  have cl535 : col 10 ≠ 1 → col 19 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl528 hu a1 a2
    let p1 := of_not_ne (fun hu => cl42 p0 a0 hu)
    let p2 := fun hu => cl271 p1 hu
    let p3 := fun hu => cl532 hu a1 a2
    let p4 := of_not_ne (fun hu => cl524 hu a2)
    let p5 := fun hu => cl181 p4 hu
    let p6 := of_not_ne (fun hu => cl22 hu p3 p5)
    let p7 := fun hu => cl224 p6 hu
    let p8 := fun hu => cl433 hu
    let p9 := of_not_ne (fun hu => cl50 p7 hu p8)
    let p10 := fun hu => cl300 p9 hu
    let p11 := fun hu => cl190 p4 hu
    let p12 := of_not_ne (fun hu => cl162 hu p10 p11)
    let p13 := fun hu => cl209 hu p12
    let p14 := fun hu => cl214 hu a2
    let p15 := of_not_ne (fun hu => cl14 p13 hu p14)
    let p16 := fun hu => cl207 p15 hu
    let p17 := fun hu => cl184 p4 hu
    let p18 := of_not_ne (fun hu => cl86 hu p16 p17)
    let p19 := fun hu => cl356 p18 hu
    let p20 := fun hu => cl277 p1 hu
    let p21 := of_not_ne (fun hu => cl118 p19 hu p20)
    let p22 := fun hu => cl387 p21 hu
    let p23 := fun hu => cl187 p4 hu
    let p24 := of_not_ne (fun hu => cl138 hu p22 p23)
    let p25 := fun hu => cl404 p24 hu
    let p26 := fun hu => cl280 p1 hu
    let p27 := of_not_ne (fun hu => cl142 p25 hu p26)
    let p28 := fun hu => cl533 hu a1 a2
    let p29 := fun hu => cl227 p6 hu
    let p30 := fun hu => cl409 hu a2
    let p31 := fun hu => cl204 p15 hu
    let p32 := of_not_ne (fun hu => cl499 p28 p25 p30 p19 hu a1 p16 p31)
    let p33 := fun hu => cl316 p32 hu
    let p34 := of_not_ne (fun hu => cl122 p29 hu p33)
    let p35 := fun hu => cl390 p34 hu
    let p36 := of_not_ne (fun hu => cl450 p2 p27 p28 a1 hu p35)
    let p37 := fun hu => cl254 hu p12
    let p38 := fun hu => cl259 hu a2
    let p39 := of_not_ne (fun hu => cl34 p37 hu p38)
    let p40 := fun hu => cl192 hu p39
    let p41 := fun hu => cl230 p6 hu
    let p42 := fun hu => cl400 hu a2
    let p43 := of_not_ne (fun hu => cl525 hu p35 p40 p41 p42)
    cl200 p36 p43
  have cl536 : col 19 ≠ 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl533 hu a0 a1
    let p1 := fun hu => cl532 hu a0 a1
    let p2 := of_not_ne (fun hu => cl524 hu a1)
    let p3 := fun hu => cl181 p2 hu
    let p4 := of_not_ne (fun hu => cl22 hu p1 p3)
    let p5 := fun hu => cl224 p4 hu
    let p6 := fun hu => cl433 hu
    let p7 := of_not_ne (fun hu => cl50 p5 hu p6)
    let p8 := fun hu => cl300 p7 hu
    let p9 := fun hu => cl190 p2 hu
    let p10 := of_not_ne (fun hu => cl162 hu p8 p9)
    let p11 := fun hu => cl209 hu p10
    let p12 := fun hu => cl214 hu a1
    let p13 := of_not_ne (fun hu => cl14 p11 hu p12)
    let p14 := fun hu => cl204 p13 hu
    let p15 := of_not_ne (fun hu => cl535 hu a0 a1)
    let p16 := fun hu => cl207 p13 hu
    let p17 := fun hu => cl184 p2 hu
    let p18 := of_not_ne (fun hu => cl86 hu p16 p17)
    let p19 := fun hu => cl356 p18 hu
    let p20 := of_not_ne (fun hu => cl442 p15 hu p19 p16)
    let p21 := fun hu => cl244 hu p20
    let p22 := of_not_ne (fun hu => cl30 hu p14 p21)
    let p23 := fun hu => cl248 p22 hu
    let p24 := fun hu => cl409 hu a1
    let p25 := of_not_ne (fun hu => cl146 p23 hu p24)
    let p26 := fun hu => cl375 hu p25
    let p27 := fun hu => cl245 p22 hu
    let p28 := fun hu => cl270 p15 hu
    let p29 := of_not_ne (fun hu => cl110 p27 p28 hu)
    let p30 := fun hu => cl373 hu p29
    cl102 p0 p26 p30
  have cl537 : col 10 = 1 → col 25 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl279 a0 hu
    let p1 := fun hu => cl171 hu a0
    let p2 := fun hu => cl273 a0 hu
    let p3 := fun hu => cl267 a0 hu
    let p4 := of_not_ne (fun hu => cl536 hu a2)
    let p5 := fun hu => cl348 p4 hu
    let p6 := of_not_ne (fun hu => cl102 a1 p5 hu)
    let p7 := fun hu => cl340 hu p6
    let p8 := of_not_ne (fun hu => cl70 hu p3 p7)
    let p9 := fun hu => cl281 hu p8
    let p10 := fun hu => cl285 hu p4
    let p11 := of_not_ne (fun hu => cl46 p9 p10 hu)
    let p12 := fun hu => cl292 p11 hu
    let p13 := of_not_ne (fun hu => cl114 hu p2 p12)
    let p14 := fun hu => cl383 p13 hu
    let p15 := fun hu => cl351 p4 hu
    let p16 := fun hu => cl435 hu
    let p17 := of_not_ne (fun hu => cl106 hu p15 p16)
    let p18 := fun hu => cl359 hu p17
    let p19 := fun hu => cl289 p11 hu
    let p20 := of_not_ne (fun hu => cl90 p18 hu p19)
    let p21 := fun hu => cl363 p20 hu
    let p22 := of_not_ne (fun hu => cl130 p14 p21 hu)
    let p23 := fun hu => cl178 hu p22
    let p24 := of_not_ne (fun hu => cl2 hu p1 p23)
    let p25 := fun hu => cl173 p24 hu
    let p26 := fun hu => cl309 hu p20
    let p27 := fun hu => cl434 hu
    let p28 := of_not_ne (fun hu => cl54 hu p26 p27)
    let p29 := fun hu => cl302 p28 hu
    let p30 := fun hu => cl322 hu p22
    let p31 := of_not_ne (fun hu => cl62 p29 hu p30)
    let p32 := fun hu => cl312 hu p31
    let p33 := of_not_ne (fun hu => cl58 p25 p32 hu)
    let p34 := fun hu => cl319 p33 hu
    let p35 := of_not_ne (fun hu => cl142 hu p0 p34)
    let p36 := fun hu => cl404 hu p35
    let p37 := of_not_ne (fun hu => cl524 hu a2)
    let p38 := fun hu => cl187 p37 hu
    let p39 := of_not_ne (fun hu => cl138 p36 hu p38)
    let p40 := fun hu => cl393 hu p39
    let p41 := fun hu => cl316 p33 hu
    let p42 := of_not_ne (fun hu => cl122 hu p40 p41)
    let p43 := fun hu => cl389 p42 hu
    let p44 := fun hu => cl324 p31 hu
    let p45 := fun hu => cl194 hu p28
    let p46 := fun hu => cl327 hu p4
    let p47 := fun hu => cl400 hu a2
    let p48 := of_not_ne (fun hu => cl522 p4 p2 p3 p41 a1 hu p47)
    let p49 := fun hu => cl337 hu p48
    let p50 := of_not_ne (fun hu => cl66 hu p46 p49)
    let p51 := fun hu => cl329 p50 hu
    let p52 := of_not_ne (fun hu => cl126 p51 hu p47)
    let p53 := fun hu => cl396 p52 hu
    let p54 := fun hu => cl521 hu p45 p53 p47
    cl134 p43 p44 p54
  have cl538 : col 30 = 0 → col 33 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl389 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 a1 hu)
    let p2 := fun hu => cl227 hu a0
    let p3 := of_not_ne (fun hu => cl524 hu a2)
    let p4 := fun hu => cl181 p3 hu
    let p5 := of_not_ne (fun hu => cl22 p2 hu p4)
    let p6 := fun hu => cl231 p5 hu
    let p7 := fun hu => cl400 hu a2
    let p8 := of_not_ne (fun hu => cl521 p1 hu p6 p7)
    let p9 := fun hu => cl191 p8 hu
    let p10 := fun hu => cl259 hu a2
    let p11 := of_not_ne (fun hu => cl34 p9 hu p10)
    let p12 := fun hu => cl225 p5 hu
    let p13 := fun hu => cl433 hu
    let p14 := of_not_ne (fun hu => cl50 hu p12 p13)
    let p15 := fun hu => cl299 p14 hu
    let p16 := fun hu => cl190 p3 hu
    let p17 := of_not_ne (fun hu => cl162 p15 hu p16)
    cl255 p11 p17
  have cl539 : col 5 = 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl536 hu a1)
    let p1 := fun hu => cl327 hu p0
    let p2 := fun hu => cl351 p0 hu
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl106 hu p2 p3)
    let p5 := fun hu => cl377 p4 hu
    let p6 := fun hu => cl224 a0 hu
    let p7 := fun hu => cl433 hu
    let p8 := of_not_ne (fun hu => cl50 p6 hu p7)
    let p9 := fun hu => cl297 p8 hu
    let p10 := of_not_ne (fun hu => cl154 p5 p9 hu)
    let p11 := fun hu => cl337 hu p10
    let p12 := of_not_ne (fun hu => cl66 hu p1 p11)
    let p13 := fun hu => cl329 p12 hu
    let p14 := fun hu => cl230 a0 hu
    let p15 := fun hu => cl412 hu p10
    let p16 := of_not_ne (fun hu => cl150 p14 hu p15)
    let p17 := fun hu => cl396 hu p16
    let p18 := fun hu => cl400 hu a1
    cl126 p13 p17 p18
  have cl540 : col 10 = 2 → col 33 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl538 hu a1 a2
    let p1 := fun hu => cl539 hu a2
    let p2 := of_not_ne (fun hu => cl524 hu a2)
    let p3 := fun hu => cl181 p2 hu
    let p4 := of_not_ne (fun hu => cl22 p1 hu p3)
    let p5 := fun hu => cl228 p4 hu
    let p6 := of_not_ne (fun hu => cl122 p0 p5 hu)
    let p7 := fun hu => cl316 hu p6
    let p8 := of_not_ne (fun hu => cl536 hu a2)
    let p9 := fun hu => cl351 p8 hu
    let p10 := fun hu => cl435 hu
    let p11 := of_not_ne (fun hu => cl106 hu p9 p10)
    let p12 := fun hu => cl359 hu p11
    let p13 := fun hu => cl285 hu p8
    let p14 := fun hu => cl391 p6 hu
    let p15 := of_not_ne (fun hu => cl134 hu a1 p14)
    let p16 := fun hu => cl323 hu p15
    let p17 := of_not_ne (fun hu => cl510 a0 hu p7 p12 p13 p16)
    let p18 := fun hu => cl405 hu p17
    let p19 := fun hu => cl187 p2 hu
    let p20 := of_not_ne (fun hu => cl138 hu p18 p19)
    let p21 := fun hu => cl386 hu p20
    let p22 := fun hu => cl225 p4 hu
    let p23 := fun hu => cl433 hu
    let p24 := of_not_ne (fun hu => cl50 hu p22 p23)
    let p25 := fun hu => cl299 p24 hu
    let p26 := fun hu => cl190 p2 hu
    let p27 := of_not_ne (fun hu => cl162 p25 hu p26)
    let p28 := fun hu => cl210 hu p27
    let p29 := fun hu => cl214 hu a2
    let p30 := of_not_ne (fun hu => cl14 hu p28 p29)
    let p31 := fun hu => cl206 p30 hu
    let p32 := fun hu => cl184 p2 hu
    let p33 := of_not_ne (fun hu => cl86 p31 hu p32)
    let p34 := fun hu => cl357 p33 hu
    let p35 := fun hu => cl277 a0 hu
    cl118 p21 p34 p35
  have cl541 : col 10 = 0 → col 27 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl539 hu a2
    let p1 := of_not_ne (fun hu => cl524 hu a2)
    let p2 := fun hu => cl181 p1 hu
    let p3 := of_not_ne (fun hu => cl22 p0 hu p2)
    let p4 := fun hu => cl225 p3 hu
    let p5 := fun hu => cl433 hu
    let p6 := of_not_ne (fun hu => cl50 hu p4 p5)
    let p7 := fun hu => cl299 p6 hu
    let p8 := fun hu => cl260 hu a0
    let p9 := fun hu => cl269 a0 hu
    let p10 := of_not_ne (fun hu => cl110 p9 hu a1)
    let p11 := fun hu => cl246 hu p10
    let p12 := fun hu => cl214 hu a2
    let p13 := fun hu => cl467 hu p8 p11 p12
    let p14 := fun hu => cl184 p1 hu
    let p15 := of_not_ne (fun hu => cl86 hu p13 p14)
    let p16 := fun hu => cl206 hu p15
    let p17 := of_not_ne (fun hu => cl14 p16 hu p12)
    let p18 := fun hu => cl210 p17 hu
    let p19 := fun hu => cl190 p1 hu
    cl162 p7 p18 p19
  have cl542 : col 15 = 0 → col 10 = 2 → col 19 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl285 hu a2
    let p1 := fun hu => cl351 a2 hu
    let p2 := fun hu => cl435 hu
    let p3 := of_not_ne (fun hu => cl106 hu p1 p2)
    let p4 := fun hu => cl359 hu p3
    let p5 := fun hu => cl302 hu a0
    let p6 := fun hu => cl434 hu
    let p7 := of_not_ne (fun hu => cl54 p5 hu p6)
    let p8 := fun hu => cl309 p7 hu
    let p9 := of_not_ne (fun hu => cl90 p4 p8 hu)
    let p10 := fun hu => cl289 hu p9
    let p11 := of_not_ne (fun hu => cl46 hu p0 p10)
    let p12 := fun hu => cl320 a0 hu
    let p13 := of_not_ne (fun hu => cl463 a1 p12 p8 hu p10)
    cl281 p11 p13
  have cl543 : col 10 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl539 hu a1
    let p1 := of_not_ne (fun hu => cl524 hu a1)
    let p2 := fun hu => cl181 p1 hu
    let p3 := of_not_ne (fun hu => cl22 p0 hu p2)
    let p4 := fun hu => cl225 p3 hu
    let p5 := fun hu => cl433 hu
    let p6 := of_not_ne (fun hu => cl50 hu p4 p5)
    let p7 := fun hu => cl299 p6 hu
    let p8 := fun hu => cl190 p1 hu
    let p9 := of_not_ne (fun hu => cl162 p7 hu p8)
    let p10 := fun hu => cl210 hu p9
    let p11 := fun hu => cl214 hu a1
    let p12 := of_not_ne (fun hu => cl14 hu p10 p11)
    let p13 := fun hu => cl206 p12 hu
    let p14 := of_not_ne (fun hu => cl536 hu a1)
    let p15 := fun hu => cl542 hu a0 p14
    let p16 := of_not_ne (fun hu => cl540 a0 hu a1)
    let p17 := fun hu => cl324 hu p16
    let p18 := of_not_ne (fun hu => cl62 p15 p17 hu)
    let p19 := fun hu => cl313 hu p18
    let p20 := fun hu => cl351 p14 hu
    let p21 := fun hu => cl435 hu
    let p22 := of_not_ne (fun hu => cl106 hu p20 p21)
    let p23 := fun hu => cl359 hu p22
    let p24 := fun hu => cl285 hu p14
    let p25 := of_not_ne (fun hu => cl510 a0 hu p19 p23 p24 p15)
    let p26 := fun hu => cl405 hu p25
    let p27 := fun hu => cl187 p1 hu
    let p28 := of_not_ne (fun hu => cl138 hu p26 p27)
    let p29 := fun hu => cl386 hu p28
    let p30 := fun hu => cl277 a0 hu
    let p31 := of_not_ne (fun hu => cl118 p29 hu p30)
    let p32 := fun hu => cl357 hu p31
    let p33 := fun hu => cl184 p1 hu
    cl86 p13 p32 p33
  have cl544 : col 10 = 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl536 hu a1)
    let p1 := fun hu => cl348 p0 hu
    let p2 := of_not_ne (fun hu => cl541 a0 hu a1)
    let p3 := fun hu => cl373 hu p2
    let p4 := of_not_ne (fun hu => cl102 hu p1 p3)
    let p5 := fun hu => cl374 p4 hu
    let p6 := fun hu => cl409 hu a1
    let p7 := of_not_ne (fun hu => cl146 p5 hu p6)
    let p8 := fun hu => cl249 hu p7
    let p9 := fun hu => cl247 hu p2
    let p10 := of_not_ne (fun hu => cl30 hu p8 p9)
    let p11 := fun hu => cl203 hu p10
    let p12 := fun hu => cl539 hu a1
    let p13 := of_not_ne (fun hu => cl524 hu a1)
    let p14 := fun hu => cl181 p13 hu
    let p15 := of_not_ne (fun hu => cl22 p12 hu p14)
    let p16 := fun hu => cl225 p15 hu
    let p17 := fun hu => cl433 hu
    let p18 := of_not_ne (fun hu => cl50 hu p16 p17)
    let p19 := fun hu => cl299 p18 hu
    let p20 := fun hu => cl190 p13 hu
    let p21 := of_not_ne (fun hu => cl162 p19 hu p20)
    let p22 := fun hu => cl210 hu p21
    let p23 := fun hu => cl214 hu a1
    cl14 p11 p22 p23
  have cl545 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl544 hu a0
    let p1 := fun hu => cl543 hu a0
    let p2 := of_not_ne (fun hu => cl42 p0 hu p1)
    let p3 := of_not_ne (fun hu => cl537 p2 hu a0)
    let p4 := fun hu => cl374 p3 hu
    let p5 := fun hu => cl409 hu a0
    let p6 := of_not_ne (fun hu => cl146 p4 hu p5)
    let p7 := fun hu => cl249 hu p6
    let p8 := fun hu => cl371 p3 hu
    let p9 := fun hu => cl270 p2 hu
    let p10 := of_not_ne (fun hu => cl110 p8 p9 hu)
    let p11 := fun hu => cl247 hu p10
    let p12 := of_not_ne (fun hu => cl30 hu p7 p11)
    let p13 := fun hu => cl203 hu p12
    let p14 := fun hu => cl539 hu a0
    let p15 := of_not_ne (fun hu => cl524 hu a0)
    let p16 := fun hu => cl181 p15 hu
    let p17 := of_not_ne (fun hu => cl22 p14 hu p16)
    let p18 := fun hu => cl225 p17 hu
    let p19 := fun hu => cl433 hu
    let p20 := of_not_ne (fun hu => cl50 hu p18 p19)
    let p21 := fun hu => cl299 p20 hu
    let p22 := fun hu => cl190 p15 hu
    let p23 := of_not_ne (fun hu => cl162 p21 hu p22)
    let p24 := fun hu => cl210 hu p23
    let p25 := fun hu => cl214 hu a0
    cl14 p13 p24 p25
  have cl546 : col 15 = 1 → col 14 = 2 → col 11 ≠ 2 → col 2 ≠ 0 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl316 a1 hu
    let p1 := fun hu => cl319 a1 hu
    let p2 := fun hu => cl324 a0 hu
    let p3 := of_not_ne (fun hu => cl455 a4 p0 p1 hu a3 p2)
    let p4 := fun hu => cl285 hu p3
    let p5 := of_not_ne (fun hu => cl46 hu p4 a2)
    let p6 := fun hu => cl273 a4 hu
    let p7 := fun hu => cl60 hu a1
    let p8 := fun hu => cl171 hu a4
    let p9 := of_not_ne (fun hu => cl452 a0 hu p7 p8)
    let p10 := fun hu => cl385 hu p9
    let p11 := of_not_ne (fun hu => cl114 hu p6 p10)
    cl290 p5 p11
  have cl547 : col 14 = 2 → col 25 = 0 → col 41 = 1 → col 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl399 hu a2
    let p1 := fun hu => cl258 hu a2
    let p2 := fun hu => cl432 hu
    let p3 := of_not_ne (fun hu => cl34 hu p1 p2)
    let p4 := fun hu => cl191 hu p3
    let p5 := fun hu => cl338 hu a1
    let p6 := fun hu => cl267 a3 hu
    let p7 := of_not_ne (fun hu => cl70 p5 p6 hu)
    let p8 := fun hu => cl283 hu p7
    let p9 := fun hu => cl546 hu a0 p8 p4 a3
    let p10 := fun hu => cl313 a0 hu
    let p11 := of_not_ne (fun hu => cl62 hu p9 p10)
    let p12 := fun hu => cl302 hu p11
    let p13 := fun hu => cl434 hu
    let p14 := of_not_ne (fun hu => cl54 p12 hu p13)
    let p15 := fun hu => cl195 hu p14
    let p16 := of_not_ne (fun hu => cl10 p4 p15 hu)
    let p17 := fun hu => cl199 p16 hu
    let p18 := of_not_ne (fun hu => cl126 hu p0 p17)
    let p19 := fun hu => cl329 hu p18
    let p20 := fun hu => cl374 a1 hu
    let p21 := fun hu => cl408 hu a2
    let p22 := of_not_ne (fun hu => cl146 p20 p21 hu)
    let p23 := fun hu => cl334 hu p22
    let p24 := of_not_ne (fun hu => cl66 p19 hu p23)
    let p25 := fun hu => cl336 p24 hu
    let p26 := fun hu => cl395 p18 hu
    let p27 := of_not_ne (fun hu => cl448 p14 p10 p4 hu)
    let p28 := fun hu => cl402 p27 hu
    let p29 := of_not_ne (fun hu => cl150 p26 p28 hu)
    let p30 := fun hu => cl412 p29 hu
    let p31 := of_not_ne (fun hu => cl154 hu p25 p30)
    let p32 := fun hu => cl296 hu p31
    let p33 := fun hu => cl390 hu p27
    let p34 := fun hu => cl316 a0 hu
    let p35 := of_not_ne (fun hu => cl122 hu p33 p34)
    let p36 := fun hu => cl227 hu p35
    let p37 := fun hu => cl232 hu p29
    let p38 := of_not_ne (fun hu => cl22 p36 hu p37)
    let p39 := fun hu => cl225 p38 hu
    let p40 := fun hu => cl433 hu
    cl50 p32 p39 p40
  have cl549 : col 33 = 1 → col 16 ≠ 2 → col 3 = 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl212 a2 hu
    let p1 := fun hu => cl545 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl399 hu p2
    let p4 := fun hu => cl258 hu p2
    let p5 := fun hu => cl432 hu
    let p6 := of_not_ne (fun hu => cl34 hu p4 p5)
    let p7 := fun hu => cl191 hu p6
    let p8 := fun hu => cl201 hu a0
    let p9 := of_not_ne (fun hu => cl10 p7 p8 hu)
    let p10 := fun hu => cl199 p9 hu
    let p11 := of_not_ne (fun hu => cl126 hu p3 p10)
    let p12 := fun hu => cl329 hu p11
    let p13 := of_not_ne (fun hu => cl66 p12 hu a1)
    let p14 := fun hu => cl336 p13 hu
    let p15 := fun hu => cl395 p11 hu
    let p16 := fun hu => cl402 a0 hu
    let p17 := of_not_ne (fun hu => cl150 p15 p16 hu)
    let p18 := fun hu => cl412 p17 hu
    let p19 := of_not_ne (fun hu => cl154 hu p14 p18)
    let p20 := fun hu => cl296 hu p19
    let p21 := fun hu => cl433 hu
    let p22 := of_not_ne (fun hu => cl50 p20 hu p21)
    let p23 := fun hu => cl225 hu p22
    let p24 := fun hu => cl232 hu p17
    let p25 := of_not_ne (fun hu => cl22 hu p23 p24)
    let p26 := fun hu => cl179 hu p25
    let p27 := fun hu => cl209 a2 hu
    let p28 := fun hu => cl300 p22 hu
    let p29 := of_not_ne (fun hu => cl162 p27 p28 hu)
    let p30 := fun hu => cl190 hu p29
    cl6 p26 a3 p30
  have cl550 : col 37 = 2 → col 38 ≠ 1 → col 40 ≠ 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl412 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu a1 p0)
    let p2 := fun hu => cl296 hu p1
    let p3 := fun hu => cl433 hu
    let p4 := of_not_ne (fun hu => cl50 p2 hu p3)
    let p5 := fun hu => cl225 hu p4
    let p6 := fun hu => cl232 hu a0
    let p7 := of_not_ne (fun hu => cl22 hu p5 p6)
    let p8 := fun hu => cl179 hu p7
    let p9 := fun hu => cl300 p4 hu
    let p10 := of_not_ne (fun hu => cl162 a2 p9 hu)
    let p11 := fun hu => cl190 hu p10
    cl6 p8 a3 p11
  have cl551 : col 5 = 0 → col 40 ≠ 0 → col 1 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl224 a0 hu
    let p1 := fun hu => cl433 hu
    let p2 := of_not_ne (fun hu => cl50 p0 hu p1)
    let p3 := fun hu => cl300 p2 hu
    let p4 := fun hu => cl179 hu a0
    let p5 := of_not_ne (fun hu => cl6 p4 a2 hu)
    let p6 := fun hu => cl190 p5 hu
    cl162 a1 p3 p6
  have cl552 : col 31 = 0 → col 25 = 0 → col 3 = 0 → col 1 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl209 a2 hu
    let p1 := fun hu => cl551 hu p0 a3
    let p2 := fun hu => cl395 a0 hu
    let p3 := fun hu => cl329 hu a0
    let p4 := fun hu => cl374 a1 hu
    let p5 := fun hu => cl206 a2 hu
    let p6 := fun hu => cl371 a1 hu
    let p7 := fun hu => cl16 a2 hu
    let p8 := of_not_ne (fun hu => cl471 a4 p5 p6 hu p7)
    let p9 := fun hu => cl249 p8 hu
    let p10 := of_not_ne (fun hu => cl146 p4 p9 hu)
    let p11 := fun hu => cl334 hu p10
    let p12 := of_not_ne (fun hu => cl66 p3 hu p11)
    let p13 := fun hu => cl336 p12 hu
    let p14 := fun hu => cl550 hu p13 p0 a3
    let p15 := of_not_ne (fun hu => cl150 p2 hu p14)
    let p16 := fun hu => cl231 hu p15
    let p17 := of_not_ne (fun hu => cl22 p1 p16 hu)
    let p18 := fun hu => cl181 hu p17
    let p19 := of_not_ne (fun hu => cl6 hu a3 p18)
    let p20 := fun hu => cl212 a2 hu
    let p21 := fun hu => cl545 hu
    let p22 := of_not_ne (fun hu => cl166 p20 hu p21)
    let p23 := fun hu => cl547 hu a1 p22 a4
    let p24 := fun hu => cl197 hu a0
    let p25 := fun hu => cl549 hu p11 a2 a3
    let p26 := fun hu => cl436 hu p23 p24 p25
    let p27 := fun hu => cl229 p17 hu
    let p28 := fun hu => cl327 p12 hu
    let p29 := of_not_ne (fun hu => cl455 a4 p27 hu p28 p24 p25)
    let p30 := fun hu => cl406 hu p29
    cl441 p19 p26 p30 p16
  have cl553 : col 5 ≠ 1 → col 1 = 0 → col 33 ≠ 1 → col 14 ≠ 2 → col 5 ≠ 0 → col 2 ≠ 0 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl22 a4 a0 hu)
    let p1 := fun hu => cl229 p0 hu
    let p2 := of_not_ne (fun hu => cl453 a3 hu p1 a5 a2)
    let p3 := fun hu => cl317 p2 hu
    let p4 := fun hu => cl436 hu a3 a5 a2
    let p5 := of_not_ne (fun hu => cl441 a1 p4 hu a0)
    let p6 := fun hu => cl406 p5 hu
    cl142 p3 a6 p6
  have cl554 : col 5 = 1 → col 37 ≠ 2 → col 30 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl231 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu p0 a1)
    let p2 := fun hu => cl401 hu p1
    let p3 := fun hu => cl228 a0 hu
    let p4 := of_not_ne (fun hu => cl122 a2 p3 hu)
    let p5 := fun hu => cl391 p4 hu
    cl134 p2 a3 p5
  have cl555 : col 25 = 0 → col 3 = 0 → col 1 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl552 hu a0 a1 a2 a3
    let p1 := fun hu => cl212 a1 hu
    let p2 := fun hu => cl545 hu
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl399 hu p3
    let p5 := of_not_ne (fun hu => cl126 p0 p4 hu)
    let p6 := fun hu => cl397 p5 hu
    let p7 := fun hu => cl547 hu a0 p3 a3
    let p8 := fun hu => cl258 hu p3
    let p9 := fun hu => cl432 hu
    let p10 := of_not_ne (fun hu => cl34 hu p8 p9)
    let p11 := fun hu => cl191 hu p10
    let p12 := fun hu => cl331 hu p5
    let p13 := fun hu => cl549 hu p12 a1 a2
    let p14 := fun hu => cl436 hu p7 p11 p13
    let p15 := fun hu => cl554 hu p6 p14 p13
    let p16 := fun hu => cl209 a1 hu
    let p17 := fun hu => cl551 hu p16 a2
    let p18 := fun hu => cl279 a3 hu
    let p19 := fun hu => cl553 p15 hu p13 p7 p17 p11 p18
    let p20 := of_not_ne (fun hu => cl22 p17 p15 hu)
    let p21 := fun hu => cl181 hu p20
    cl6 p19 a2 p21
  have cl556 : col 37 = 2 → col 19 ≠ 1 → col 3 = 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl209 a2 hu
    let p1 := of_not_ne (fun hu => cl550 a0 hu p0 a3)
    let p2 := of_not_ne (fun hu => cl486 p1 hu a1)
    let p3 := fun hu => cl212 a2 hu
    let p4 := fun hu => cl536 a1 hu
    let p5 := of_not_ne (fun hu => cl166 p3 hu p4)
    let p6 := fun hu => cl399 hu p5
    let p7 := fun hu => cl397 hu a0
    let p8 := of_not_ne (fun hu => cl126 hu p6 p7)
    cl329 p2 p8
  have cl557 : col 5 = 1 → col 19 ≠ 1 → col 3 = 0 → col 1 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl231 a0 hu
    let p1 := fun hu => cl556 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := fun hu => cl401 hu p2
    let p4 := fun hu => cl395 hu p2
    let p5 := fun hu => cl212 a2 hu
    let p6 := fun hu => cl536 a1 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl399 hu p7
    let p9 := of_not_ne (fun hu => cl126 p4 p8 hu)
    let p10 := fun hu => cl331 hu p9
    let p11 := fun hu => cl549 hu p10 a2 a3
    let p12 := of_not_ne (fun hu => cl134 p3 p11 hu)
    let p13 := fun hu => cl325 hu p12
    let p14 := of_not_ne (fun hu => cl554 a0 p1 hu p11)
    let p15 := fun hu => cl314 hu p14
    let p16 := fun hu => cl273 a4 hu
    let p17 := fun hu => cl171 hu a4
    let p18 := fun hu => cl454 hu p13 p15 p16 p17 a1
    let p19 := fun hu => cl258 hu p7
    let p20 := fun hu => cl432 hu
    let p21 := of_not_ne (fun hu => cl34 hu p19 p20)
    let p22 := fun hu => cl191 hu p21
    let p23 := fun hu => cl199 hu p9
    let p24 := of_not_ne (fun hu => cl10 p22 hu p23)
    let p25 := fun hu => cl195 p24 hu
    let p26 := fun hu => cl434 hu
    cl54 p18 p25 p26
  have cl558 : col 19 ≠ 1 → col 3 = 0 → col 3 ≠ 2 → col 1 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl212 a1 hu
    let p1 := fun hu => cl536 a0 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl399 hu p2
    let p4 := fun hu => cl555 hu a1 a3 a4
    let p5 := fun hu => cl203 a1 hu
    let p6 := fun hu => cl258 hu p2
    let p7 := fun hu => cl432 hu
    let p8 := of_not_ne (fun hu => cl34 hu p6 p7)
    let p9 := fun hu => cl191 hu p8
    let p10 := fun hu => cl557 hu a0 a1 a3 a4
    let p11 := fun hu => cl209 a1 hu
    let p12 := fun hu => cl551 hu p11 a3
    let p13 := of_not_ne (fun hu => cl22 p12 p10 hu)
    let p14 := fun hu => cl181 hu p13
    let p15 := of_not_ne (fun hu => cl459 p4 p5 a2 a0 p9 hu p10 p14)
    let p16 := of_not_ne (fun hu => cl549 p15 hu a1 a3)
    let p17 := fun hu => cl331 p16 hu
    let p18 := of_not_ne (fun hu => cl126 hu p3 p17)
    let p19 := fun hu => cl402 p15 hu
    let p20 := fun hu => cl556 hu a0 a1 a3
    let p21 := of_not_ne (fun hu => cl150 hu p19 p20)
    cl395 p18 p21
  have cl559 : col 3 ≠ 2 → col 21 = 1 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl171 hu a2
    let p1 := fun hu => cl273 a2 hu
    let p2 := fun hu => cl267 a2 hu
    let p3 := fun hu => cl207 hu a1
    let p4 := of_not_ne (fun hu => cl14 hu p3 a0)
    let p5 := fun hu => cl183 hu a1
    let p6 := fun hu => cl555 hu p4 p5 a2
    let p7 := of_not_ne (fun hu => cl558 hu p4 a0 p5 a2)
    let p8 := fun hu => cl348 p7 hu
    let p9 := of_not_ne (fun hu => cl102 p6 p8 hu)
    let p10 := fun hu => cl340 hu p9
    let p11 := of_not_ne (fun hu => cl70 hu p2 p10)
    let p12 := fun hu => cl281 hu p11
    let p13 := fun hu => cl285 hu p7
    let p14 := of_not_ne (fun hu => cl46 p12 p13 hu)
    let p15 := fun hu => cl292 p14 hu
    let p16 := of_not_ne (fun hu => cl114 hu p1 p15)
    let p17 := fun hu => cl383 p16 hu
    let p18 := fun hu => cl351 p7 hu
    let p19 := fun hu => cl435 hu
    let p20 := of_not_ne (fun hu => cl106 hu p18 p19)
    let p21 := fun hu => cl359 hu p20
    let p22 := fun hu => cl289 p14 hu
    let p23 := of_not_ne (fun hu => cl90 p21 hu p22)
    let p24 := fun hu => cl363 p23 hu
    let p25 := of_not_ne (fun hu => cl130 p17 p24 hu)
    let p26 := fun hu => cl178 hu p25
    let p27 := of_not_ne (fun hu => cl2 hu p0 p26)
    let p28 := fun hu => cl173 p27 hu
    let p29 := fun hu => cl309 hu p23
    let p30 := fun hu => cl434 hu
    let p31 := of_not_ne (fun hu => cl54 hu p29 p30)
    let p32 := fun hu => cl302 p31 hu
    let p33 := fun hu => cl322 hu p25
    let p34 := of_not_ne (fun hu => cl62 p32 hu p33)
    let p35 := fun hu => cl312 hu p34
    let p36 := fun hu => cl212 p4 hu
    let p37 := fun hu => cl545 hu
    let p38 := of_not_ne (fun hu => cl166 p36 hu p37)
    let p39 := fun hu => cl408 hu p38
    let p40 := fun hu => cl376 p9 hu
    let p41 := of_not_ne (fun hu => cl146 hu p39 p40)
    let p42 := fun hu => cl332 hu p41
    let p43 := fun hu => cl327 hu p7
    let p44 := of_not_ne (fun hu => cl66 p42 p43 hu)
    let p45 := fun hu => cl337 p44 hu
    let p46 := fun hu => cl331 p44 hu
    let p47 := of_not_ne (fun hu => cl522 p7 p1 p2 hu p6 p45 p46)
    let p48 := fun hu => cl316 hu p47
    cl58 p28 p35 p48
  have cl560 : col 16 = 2 → col 19 = 1 → col 40 ≠ 2 → col 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl171 hu a3
    let p1 := fun hu => cl273 a3 hu
    let p2 := fun hu => cl267 a3 hu
    let p3 := fun hu => cl351 a1 hu
    let p4 := fun hu => cl435 hu
    let p5 := of_not_ne (fun hu => cl106 hu p3 p4)
    let p6 := fun hu => cl377 p5 hu
    let p7 := fun hu => cl337 a0 hu
    let p8 := of_not_ne (fun hu => cl154 p6 hu p7)
    let p9 := fun hu => cl297 hu p8
    let p10 := fun hu => cl433 hu
    let p11 := of_not_ne (fun hu => cl50 hu p9 p10)
    let p12 := fun hu => cl299 p11 hu
    let p13 := of_not_ne (fun hu => cl162 p12 hu a2)
    let p14 := fun hu => cl255 hu p13
    let p15 := fun hu => cl432 hu
    let p16 := of_not_ne (fun hu => cl34 hu p14 p15)
    let p17 := fun hu => cl257 p16 hu
    let p18 := fun hu => cl545 hu
    let p19 := of_not_ne (fun hu => cl166 p17 hu p18)
    let p20 := fun hu => cl408 hu p19
    let p21 := fun hu => cl334 a0 hu
    let p22 := of_not_ne (fun hu => cl146 hu p20 p21)
    let p23 := fun hu => cl374 hu p22
    let p24 := fun hu => cl348 a1 hu
    let p25 := of_not_ne (fun hu => cl102 p23 p24 hu)
    let p26 := fun hu => cl340 hu p25
    let p27 := of_not_ne (fun hu => cl70 hu p2 p26)
    let p28 := fun hu => cl281 hu p27
    let p29 := fun hu => cl285 hu a1
    let p30 := of_not_ne (fun hu => cl46 p28 p29 hu)
    let p31 := fun hu => cl292 p30 hu
    let p32 := of_not_ne (fun hu => cl114 hu p1 p31)
    let p33 := fun hu => cl383 p32 hu
    let p34 := fun hu => cl359 hu p5
    let p35 := fun hu => cl289 p30 hu
    let p36 := of_not_ne (fun hu => cl90 p34 hu p35)
    let p37 := fun hu => cl363 p36 hu
    let p38 := of_not_ne (fun hu => cl130 p33 p37 hu)
    let p39 := fun hu => cl178 hu p38
    let p40 := of_not_ne (fun hu => cl2 hu p0 p39)
    let p41 := fun hu => cl173 p40 hu
    let p42 := fun hu => cl309 hu p36
    let p43 := fun hu => cl434 hu
    let p44 := of_not_ne (fun hu => cl54 hu p42 p43)
    let p45 := fun hu => cl302 p44 hu
    let p46 := fun hu => cl322 hu p38
    let p47 := of_not_ne (fun hu => cl62 p45 hu p46)
    let p48 := fun hu => cl312 hu p47
    let p49 := fun hu => cl331 a0 hu
    let p50 := of_not_ne (fun hu => cl522 a1 p1 p2 hu p23 p7 p49)
    let p51 := fun hu => cl316 hu p50
    cl58 p41 p48 p51
  have cl561 : col 25 = 2 → col 36 ≠ 0 → col 7 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl373 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu a3 p0)
    let p2 := fun hu => cl245 hu p1
    let p3 := fun hu => cl376 a0 hu
    let p4 := of_not_ne (fun hu => cl146 a1 hu p3)
    let p5 := fun hu => cl249 hu p4
    cl30 p2 p5 a2
  have cl562 : col 8 = 1 → col 31 ≠ 0 → col 38 ≠ 0 → col 40 ≠ 2 → col 1 ≠ 1 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl255 a0 hu
    let p1 := of_not_ne (fun hu => cl162 hu p0 a3)
    let p2 := fun hu => cl299 hu p1
    let p3 := fun hu => cl433 hu
    let p4 := of_not_ne (fun hu => cl50 p2 hu p3)
    let p5 := fun hu => cl225 hu p4
    let p6 := fun hu => cl188 hu p1
    let p7 := of_not_ne (fun hu => cl6 p6 a4 hu)
    let p8 := fun hu => cl181 p7 hu
    let p9 := of_not_ne (fun hu => cl22 hu p5 p8)
    let p10 := fun hu => cl227 p9 hu
    let p11 := fun hu => cl192 hu a0
    let p12 := fun hu => cl230 p9 hu
    let p13 := fun hu => cl297 p4 hu
    let p14 := of_not_ne (fun hu => cl154 a2 p13 hu)
    let p15 := fun hu => cl412 hu p14
    let p16 := of_not_ne (fun hu => cl150 p12 hu p15)
    let p17 := fun hu => cl396 hu p16
    let p18 := of_not_ne (fun hu => cl126 a1 p17 hu)
    let p19 := fun hu => cl199 hu p18
    let p20 := of_not_ne (fun hu => cl10 hu p11 p19)
    let p21 := fun hu => cl200 p20 hu
    let p22 := fun hu => cl402 hu p16
    let p23 := of_not_ne (fun hu => cl134 p21 p22 hu)
    let p24 := fun hu => cl391 hu p23
    let p25 := of_not_ne (fun hu => cl122 p10 hu p24)
    let p26 := fun hu => cl393 p25 hu
    let p27 := fun hu => cl187 p7 hu
    let p28 := of_not_ne (fun hu => cl138 hu p26 p27)
    let p29 := fun hu => cl404 p28 hu
    let p30 := fun hu => cl194 p20 hu
    let p31 := fun hu => cl434 hu
    let p32 := of_not_ne (fun hu => cl54 p30 hu p31)
    let p33 := fun hu => cl303 p32 hu
    let p34 := fun hu => cl325 hu p23
    let p35 := of_not_ne (fun hu => cl62 hu p33 p34)
    let p36 := fun hu => cl311 hu p35
    let p37 := fun hu => cl315 hu p25
    let p38 := of_not_ne (fun hu => cl58 p36 p37 hu)
    let p39 := fun hu => cl319 p38 hu
    cl142 p29 a5 p39
  have cl563 : col 19 = 1 → col 21 = 1 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl327 hu a0
    let p1 := of_not_ne (fun hu => cl559 hu a1 a2)
    let p2 := fun hu => cl211 p1 hu
    let p3 := fun hu => cl560 hu a0 p2 a2
    let p4 := of_not_ne (fun hu => cl66 hu p0 p3)
    let p5 := fun hu => cl329 p4 hu
    let p6 := fun hu => cl351 a0 hu
    let p7 := fun hu => cl435 hu
    let p8 := of_not_ne (fun hu => cl106 hu p6 p7)
    let p9 := fun hu => cl377 p8 hu
    let p10 := fun hu => cl183 hu a1
    let p11 := fun hu => cl279 a2 hu
    let p12 := fun hu => cl562 hu p5 p9 p2 p10 p11
    let p13 := fun hu => cl432 hu
    let p14 := of_not_ne (fun hu => cl34 hu p12 p13)
    let p15 := fun hu => cl257 p14 hu
    let p16 := fun hu => cl545 hu
    let p17 := of_not_ne (fun hu => cl166 p15 hu p16)
    let p18 := fun hu => cl399 hu p17
    let p19 := of_not_ne (fun hu => cl126 p5 p18 hu)
    let p20 := fun hu => cl397 p19 hu
    let p21 := fun hu => cl348 a0 hu
    let p22 := fun hu => cl332 p4 hu
    let p23 := fun hu => cl205 p1 hu
    let p24 := fun hu => cl270 a2 hu
    let p25 := fun hu => cl561 hu p22 p23 p24
    let p26 := of_not_ne (fun hu => cl102 hu p21 p25)
    let p27 := fun hu => cl547 hu p26 p17 a2
    let p28 := fun hu => cl191 hu p14
    let p29 := fun hu => cl199 hu p19
    let p30 := of_not_ne (fun hu => cl10 p28 hu p29)
    let p31 := fun hu => cl201 p30 hu
    let p32 := fun hu => cl436 hu p27 p28 p31
    let p33 := fun hu => cl554 hu p20 p32 p31
    let p34 := fun hu => cl254 p14 hu
    let p35 := fun hu => cl551 hu p34 p10
    let p36 := fun hu => cl553 p33 hu p31 p27 p35 p28 p11
    let p37 := of_not_ne (fun hu => cl22 p35 p33 hu)
    let p38 := fun hu => cl181 hu p37
    cl6 p36 p10 p38
  have cl564 : col 14 ≠ 2 → col 33 ≠ 1 → col 37 ≠ 2 → col 5 ≠ 0 → col 2 ≠ 0 → col 1 ≠ 1 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl436 hu a0 a4 a1
    let p1 := fun hu => cl554 hu a2 p0 a1
    let p2 := fun hu => cl553 p1 hu a1 a0 a3 a4 a6
    let p3 := of_not_ne (fun hu => cl22 a3 p1 hu)
    let p4 := fun hu => cl181 hu p3
    cl6 p2 a5 p4
  have cl565 : col 16 = 0 → col 21 = 1 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl329 a0 hu
    let p1 := fun hu => cl335 a0 hu
    let p2 := of_not_ne (fun hu => cl559 hu a1 a2)
    let p3 := fun hu => cl211 p2 hu
    let p4 := fun hu => cl183 hu a1
    let p5 := fun hu => cl279 a2 hu
    let p6 := fun hu => cl562 hu p0 p1 p3 p4 p5
    let p7 := fun hu => cl432 hu
    let p8 := of_not_ne (fun hu => cl34 hu p6 p7)
    let p9 := fun hu => cl191 hu p8
    let p10 := fun hu => cl257 p8 hu
    let p11 := fun hu => cl545 hu
    let p12 := of_not_ne (fun hu => cl166 p10 hu p11)
    let p13 := fun hu => cl399 hu p12
    let p14 := of_not_ne (fun hu => cl126 p0 p13 hu)
    let p15 := fun hu => cl199 hu p14
    let p16 := of_not_ne (fun hu => cl10 p9 hu p15)
    let p17 := fun hu => cl195 p16 hu
    let p18 := fun hu => cl434 hu
    let p19 := of_not_ne (fun hu => cl54 hu p17 p18)
    let p20 := fun hu => cl201 p16 hu
    let p21 := fun hu => cl397 p14 hu
    let p22 := fun hu => cl254 p8 hu
    let p23 := fun hu => cl551 hu p22 p4
    let p24 := of_not_ne (fun hu => cl564 hu p20 p21 p23 p9 p4 p5)
    let p25 := fun hu => cl313 p24 hu
    let p26 := fun hu => cl60 hu p24
    let p27 := fun hu => cl273 a2 hu
    let p28 := fun hu => cl171 hu a2
    let p29 := fun hu => cl563 hu a1 a2
    cl454 p19 p25 p26 p27 p28 p29
  have cl566 : col 14 = 2 → col 31 = 2 → col 21 = 1 → col 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl313 a0 hu
    let p1 := fun hu => cl60 hu a0
    let p2 := fun hu => cl273 a3 hu
    let p3 := fun hu => cl171 hu a3
    let p4 := fun hu => cl563 hu a2 a3
    let p5 := fun hu => cl454 hu p0 p1 p2 p3 p4
    let p6 := fun hu => cl434 hu
    let p7 := of_not_ne (fun hu => cl54 p5 hu p6)
    let p8 := fun hu => cl195 hu p7
    let p9 := fun hu => cl199 hu a1
    let p10 := of_not_ne (fun hu => cl10 hu p8 p9)
    let p11 := fun hu => cl191 p10 hu
    let p12 := fun hu => cl432 hu
    let p13 := of_not_ne (fun hu => cl34 p11 hu p12)
    let p14 := fun hu => cl128 hu a1
    let p15 := of_not_ne (fun hu => cl559 hu a2 a3)
    let p16 := fun hu => cl211 p15 hu
    let p17 := fun hu => cl183 hu a2
    let p18 := fun hu => cl279 a3 hu
    let p19 := of_not_ne (fun hu => cl562 p13 p14 hu p16 p17 p18)
    let p20 := fun hu => cl296 hu p19
    let p21 := fun hu => cl433 hu
    let p22 := of_not_ne (fun hu => cl50 p20 hu p21)
    let p23 := fun hu => cl225 hu p22
    let p24 := fun hu => cl255 p13 hu
    let p25 := of_not_ne (fun hu => cl162 hu p24 p16)
    let p26 := fun hu => cl188 hu p25
    let p27 := of_not_ne (fun hu => cl6 p26 p17 hu)
    let p28 := fun hu => cl181 p27 hu
    let p29 := of_not_ne (fun hu => cl22 hu p23 p28)
    let p30 := fun hu => cl227 p29 hu
    let p31 := fun hu => cl319 a0 hu
    let p32 := of_not_ne (fun hu => cl142 hu p18 p31)
    let p33 := fun hu => cl404 hu p32
    let p34 := fun hu => cl187 p27 hu
    let p35 := of_not_ne (fun hu => cl138 p33 hu p34)
    let p36 := fun hu => cl393 hu p35
    let p37 := fun hu => cl316 a0 hu
    cl122 p30 p36 p37
  have cl567 : col 40 = 0 → col 14 ≠ 2 → col 37 ≠ 2 → col 2 ≠ 2 → col 31 ≠ 0 → col 40 ≠ 2 → col 1 ≠ 1 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl254 hu a0
    let p1 := fun hu => cl432 hu
    let p2 := of_not_ne (fun hu => cl34 p0 hu p1)
    let p3 := fun hu => cl192 hu p2
    let p4 := of_not_ne (fun hu => cl10 hu p3 a3)
    let p5 := fun hu => cl194 p4 hu
    let p6 := fun hu => cl434 hu
    let p7 := of_not_ne (fun hu => cl54 p5 hu p6)
    let p8 := fun hu => cl303 p7 hu
    let p9 := fun hu => cl200 p4 hu
    let p10 := fun hu => cl299 hu a0
    let p11 := fun hu => cl433 hu
    let p12 := of_not_ne (fun hu => cl50 p10 hu p11)
    let p13 := fun hu => cl225 hu p12
    let p14 := fun hu => cl188 hu a0
    let p15 := of_not_ne (fun hu => cl6 p14 a6 hu)
    let p16 := fun hu => cl181 p15 hu
    let p17 := of_not_ne (fun hu => cl22 hu p13 p16)
    let p18 := fun hu => cl230 p17 hu
    let p19 := of_not_ne (fun hu => cl150 p18 hu a2)
    let p20 := fun hu => cl402 hu p19
    let p21 := of_not_ne (fun hu => cl134 p9 p20 hu)
    let p22 := fun hu => cl325 hu p21
    let p23 := of_not_ne (fun hu => cl62 hu p8 p22)
    let p24 := fun hu => cl311 hu p23
    let p25 := fun hu => cl227 p17 hu
    let p26 := fun hu => cl391 hu p21
    let p27 := of_not_ne (fun hu => cl122 p25 hu p26)
    let p28 := fun hu => cl315 hu p27
    cl58 p24 p28 a1
  have cl568 : col 14 ≠ 2 → col 37 ≠ 2 → col 35 ≠ 1 → col 2 ≠ 2 → col 31 ≠ 0 → col 40 ≠ 2 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl567 hu a0 a1 a3 a4 a5 a6 a2
    let p1 := of_not_ne (fun hu => cl162 p0 hu a5)
    let p2 := fun hu => cl255 hu p1
    let p3 := fun hu => cl432 hu
    let p4 := of_not_ne (fun hu => cl34 hu p2 p3)
    let p5 := fun hu => cl191 hu p4
    let p6 := of_not_ne (fun hu => cl10 p5 hu a3)
    let p7 := fun hu => cl551 hu p0 a6
    let p8 := of_not_ne (fun hu => cl564 a0 hu a1 p7 p5 a6 a2)
    cl201 p6 p8
  have cl569 : col 31 = 2 → col 21 = 1 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl559 hu a1 a2)
    let p1 := fun hu => cl566 hu a0 a1 a2
    let p2 := fun hu => cl397 a0 hu
    let p3 := fun hu => cl279 a2 hu
    let p4 := fun hu => cl199 hu a0
    let p5 := fun hu => cl128 hu a0
    let p6 := fun hu => cl183 hu a1
    let p7 := of_not_ne (fun hu => cl568 p1 p2 p3 p4 p5 hu p6)
    cl211 p0 p7
  have cl570 : col 31 = 1 → col 16 ≠ 0 → col 19 ≠ 1 → col 7 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl330 hu a0
    let p1 := of_not_ne (fun hu => cl529 a1 p0 hu a2)
    let p2 := of_not_ne (fun hu => cl66 a1 p0 hu)
    let p3 := fun hu => cl334 p2 hu
    let p4 := fun hu => cl496 hu p1 p3
    let p5 := fun hu => cl399 a0 hu
    let p6 := fun hu => cl536 a2 hu
    let p7 := of_not_ne (fun hu => cl166 hu p5 p6)
    let p8 := fun hu => cl407 hu p7
    let p9 := fun hu => cl561 hu p8 a3 a4
    let p10 := of_not_ne (fun hu => cl102 p4 hu p9)
    let p11 := of_not_ne (fun hu => cl146 p8 hu p3)
    cl375 p10 p11
  have cl571 : col 21 = 1 → col 10 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl565 hu a0 a1
    let p1 := fun hu => cl563 hu a0 a1
    let p2 := of_not_ne (fun hu => cl559 hu a0 a1)
    let p3 := fun hu => cl205 p2 hu
    let p4 := fun hu => cl270 a1 hu
    let p5 := fun hu => cl570 hu p0 p1 p3 p4
    let p6 := fun hu => cl569 hu a0 a1
    let p7 := of_not_ne (fun hu => cl126 hu p5 p6)
    let p8 := fun hu => cl398 p7 hu
    let p9 := fun hu => cl545 hu
    let p10 := of_not_ne (fun hu => cl166 p8 hu p9)
    let p11 := fun hu => cl258 hu p10
    let p12 := fun hu => cl432 hu
    let p13 := of_not_ne (fun hu => cl34 hu p11 p12)
    let p14 := fun hu => cl254 p13 hu
    let p15 := fun hu => cl183 hu a0
    let p16 := fun hu => cl551 hu p14 p15
    let p17 := fun hu => cl395 p7 hu
    let p18 := fun hu => cl486 hu p0 p1
    let p19 := fun hu => cl550 hu p18 p14 p15
    let p20 := of_not_ne (fun hu => cl150 p17 hu p19)
    let p21 := fun hu => cl231 hu p20
    let p22 := of_not_ne (fun hu => cl22 p16 p21 hu)
    let p23 := fun hu => cl229 p22 hu
    let p24 := fun hu => cl402 hu p20
    let p25 := fun hu => cl197 hu p7
    let p26 := fun hu => cl279 a1 hu
    let p27 := of_not_ne (fun hu => cl564 hu p24 p19 p16 p25 p15 p26)
    let p28 := fun hu => cl319 p27 hu
    cl455 a1 p23 p28 p1 p25 p24
  have cl572 : col 3 = 2 → col 31 = 0 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl329 hu a1
    let p1 := fun hu => cl395 a1 hu
    let p2 := fun hu => cl398 a1 hu
    let p3 := fun hu => cl214 a0 hu
    let p4 := of_not_ne (fun hu => cl166 p2 hu p3)
    let p5 := fun hu => cl258 hu p4
    let p6 := fun hu => cl432 hu
    let p7 := of_not_ne (fun hu => cl34 hu p5 p6)
    let p8 := fun hu => cl254 p7 hu
    let p9 := fun hu => cl211 a0 hu
    let p10 := of_not_ne (fun hu => cl162 p8 hu p9)
    let p11 := fun hu => cl189 hu p10
    let p12 := fun hu => cl551 hu p8 p11
    let p13 := fun hu => cl571 hu a2
    let p14 := fun hu => cl208 a0 hu
    let p15 := of_not_ne (fun hu => cl86 hu p13 p14)
    let p16 := fun hu => cl182 hu p15
    let p17 := of_not_ne (fun hu => cl6 p16 p11 hu)
    let p18 := fun hu => cl181 p17 hu
    let p19 := of_not_ne (fun hu => cl22 p12 hu p18)
    let p20 := fun hu => cl231 p19 hu
    let p21 := of_not_ne (fun hu => cl150 p1 p20 hu)
    let p22 := of_not_ne (fun hu => cl550 p21 hu p8 p11)
    let p23 := fun hu => cl336 hu p22
    let p24 := of_not_ne (fun hu => cl486 p22 p0 hu)
    let p25 := fun hu => cl560 hu p24 p9 a2
    cl66 p0 p23 p25
  have cl573 : col 19 = 1 → col 31 = 0 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl171 hu a2
    let p1 := fun hu => cl273 a2 hu
    let p2 := fun hu => cl267 a2 hu
    let p3 := fun hu => cl398 a1 hu
    let p4 := fun hu => cl545 hu
    let p5 := of_not_ne (fun hu => cl166 p3 hu p4)
    let p6 := fun hu => cl408 hu p5
    let p7 := fun hu => cl329 hu a1
    let p8 := fun hu => cl327 hu a0
    let p9 := of_not_ne (fun hu => cl66 p7 p8 hu)
    let p10 := fun hu => cl334 p9 hu
    let p11 := of_not_ne (fun hu => cl146 hu p6 p10)
    let p12 := fun hu => cl374 hu p11
    let p13 := fun hu => cl348 a0 hu
    let p14 := of_not_ne (fun hu => cl102 p12 p13 hu)
    let p15 := fun hu => cl340 hu p14
    let p16 := of_not_ne (fun hu => cl70 hu p2 p15)
    let p17 := fun hu => cl281 hu p16
    let p18 := fun hu => cl285 hu a0
    let p19 := of_not_ne (fun hu => cl46 p17 p18 hu)
    let p20 := fun hu => cl292 p19 hu
    let p21 := of_not_ne (fun hu => cl114 hu p1 p20)
    let p22 := fun hu => cl383 p21 hu
    let p23 := fun hu => cl351 a0 hu
    let p24 := fun hu => cl435 hu
    let p25 := of_not_ne (fun hu => cl106 hu p23 p24)
    let p26 := fun hu => cl359 hu p25
    let p27 := fun hu => cl289 p19 hu
    let p28 := of_not_ne (fun hu => cl90 p26 hu p27)
    let p29 := fun hu => cl363 p28 hu
    let p30 := of_not_ne (fun hu => cl130 p22 p29 hu)
    let p31 := fun hu => cl178 hu p30
    let p32 := of_not_ne (fun hu => cl2 hu p0 p31)
    let p33 := fun hu => cl173 p32 hu
    let p34 := fun hu => cl309 hu p28
    let p35 := fun hu => cl434 hu
    let p36 := of_not_ne (fun hu => cl54 hu p34 p35)
    let p37 := fun hu => cl302 p36 hu
    let p38 := fun hu => cl322 hu p30
    let p39 := of_not_ne (fun hu => cl62 p37 hu p38)
    let p40 := fun hu => cl312 hu p39
    let p41 := fun hu => cl337 p9 hu
    let p42 := fun hu => cl128 a1 hu
    let p43 := of_not_ne (fun hu => cl522 a0 p1 p2 hu p12 p41 p42)
    let p44 := fun hu => cl316 hu p43
    cl58 p33 p40 p44
  have cl574 : col 31 = 0 → col 10 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl398 a0 hu
    let p1 := fun hu => cl545 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl213 hu p2
    let p4 := fun hu => cl572 hu a0 a1
    let p5 := of_not_ne (fun hu => cl14 hu p3 p4)
    let p6 := fun hu => cl206 p5 hu
    let p7 := fun hu => cl571 hu a1
    let p8 := of_not_ne (fun hu => cl86 p6 p7 hu)
    let p9 := fun hu => cl265 hu p8
    let p10 := of_not_ne (fun hu => cl442 a1 p9 hu p7)
    let p11 := fun hu => cl386 p10 hu
    let p12 := fun hu => cl573 hu a0 a1
    let p13 := of_not_ne (fun hu => cl558 p12 p5 p4 hu a1)
    let p14 := fun hu => cl186 p13 hu
    let p15 := of_not_ne (fun hu => cl138 p11 p14 hu)
    let p16 := fun hu => cl394 hu p15
    let p17 := fun hu => cl406 p15 hu
    let p18 := fun hu => cl197 hu a0
    let p19 := of_not_ne (fun hu => cl455 a1 p16 p17 p12 p18 hu)
    let p20 := fun hu => cl390 hu p19
    let p21 := of_not_ne (fun hu => cl122 hu p20 p16)
    let p22 := fun hu => cl227 hu p21
    let p23 := fun hu => cl180 p13 hu
    let p24 := fun hu => cl395 a0 hu
    let p25 := fun hu => cl402 p19 hu
    let p26 := of_not_ne (fun hu => cl150 p24 p25 hu)
    let p27 := fun hu => cl232 hu p26
    cl22 p22 p23 p27
  have cl575 : col 37 = 2 → col 1 = 1 → col 3 ≠ 2 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl574 hu a5
    let p1 := fun hu => cl397 hu a0
    let p2 := of_not_ne (fun hu => cl126 p0 hu p1)
    let p3 := fun hu => cl180 a1 hu
    let p4 := fun hu => cl232 hu a0
    let p5 := of_not_ne (fun hu => cl22 hu p3 p4)
    let p6 := fun hu => cl224 p5 hu
    let p7 := fun hu => cl433 hu
    let p8 := of_not_ne (fun hu => cl50 p6 hu p7)
    let p9 := fun hu => cl297 p8 hu
    let p10 := fun hu => cl412 a0 hu
    let p11 := of_not_ne (fun hu => cl154 hu p9 p10)
    let p12 := fun hu => cl335 hu p11
    let p13 := fun hu => cl270 a5 hu
    let p14 := of_not_ne (fun hu => cl570 p2 p12 a4 hu p13)
    let p15 := fun hu => cl32 hu p14
    let p16 := fun hu => cl227 p5 hu
    let p17 := of_not_ne (fun hu => cl122 p16 hu a3)
    let p18 := fun hu => cl390 p17 hu
    let p19 := fun hu => cl198 hu p2
    let p20 := fun hu => cl152 hu a0
    let p21 := of_not_ne (fun hu => cl525 hu p18 p19 p20 p1)
    let p22 := fun hu => cl200 hu p21
    let p23 := fun hu => cl9 a1 hu
    let p24 := of_not_ne (fun hu => cl459 hu p15 a2 a4 p22 p18 p3 p23)
    let p25 := fun hu => cl250 p14 hu
    cl496 p24 p11 p25
  have cl576 : col 2 ≠ 0 → col 2 ≠ 2 → col 33 ≠ 1 → col 34 ≠ 1 → col 3 ≠ 2 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl10 a0 hu a1)
    let p1 := fun hu => cl192 p0 hu
    let p2 := fun hu => cl432 hu
    let p3 := of_not_ne (fun hu => cl34 hu p1 p2)
    let p4 := fun hu => cl257 p3 hu
    let p5 := fun hu => cl536 a6 hu
    let p6 := of_not_ne (fun hu => cl166 p4 hu p5)
    let p7 := fun hu => cl213 hu p6
    let p8 := of_not_ne (fun hu => cl14 hu p7 a4)
    let p9 := fun hu => cl203 p8 hu
    let p10 := fun hu => cl571 hu a7
    let p11 := of_not_ne (fun hu => cl455 a7 a5 hu a6 a0 a2)
    let p12 := fun hu => cl406 hu p11
    let p13 := of_not_ne (fun hu => cl138 hu a3 p12)
    let p14 := fun hu => cl386 hu p13
    let p15 := fun hu => cl45 a7 hu
    let p16 := fun hu => cl438 hu p10 p14 p15 a4
    let p17 := of_not_ne (fun hu => cl442 a7 hu p14 p10)
    let p18 := fun hu => cl244 hu p17
    cl30 p9 p16 p18
  have cl577 : col 5 = 0 → col 1 = 1 → col 3 ≠ 2 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl574 hu a5
    let p1 := fun hu => cl230 a0 hu
    let p2 := fun hu => cl575 hu a1 a2 a3 a4 a5
    let p3 := of_not_ne (fun hu => cl150 p1 hu p2)
    let p4 := fun hu => cl396 hu p3
    let p5 := of_not_ne (fun hu => cl126 p0 p4 hu)
    let p6 := fun hu => cl199 hu p5
    let p7 := fun hu => cl227 a0 hu
    let p8 := of_not_ne (fun hu => cl122 p7 hu a3)
    let p9 := fun hu => cl390 p8 hu
    let p10 := fun hu => cl186 a1 hu
    let p11 := of_not_ne (fun hu => cl576 hu p6 p9 p10 a2 a3 a4 a5)
    let p12 := fun hu => cl191 p11 hu
    let p13 := fun hu => cl432 hu
    let p14 := of_not_ne (fun hu => cl34 p12 hu p13)
    let p15 := fun hu => cl258 p14 hu
    let p16 := fun hu => cl9 a1 hu
    let p17 := fun hu => cl524 p16 hu
    let p18 := of_not_ne (fun hu => cl166 hu p15 p17)
    let p19 := fun hu => cl407 hu p18
    let p20 := fun hu => cl194 p11 hu
    let p21 := fun hu => cl434 hu
    let p22 := of_not_ne (fun hu => cl54 p20 hu p21)
    let p23 := fun hu => cl303 p22 hu
    let p24 := fun hu => cl200 p11 hu
    let p25 := of_not_ne (fun hu => cl134 p24 p9 hu)
    let p26 := fun hu => cl325 hu p25
    let p27 := of_not_ne (fun hu => cl62 hu p23 p26)
    let p28 := fun hu => cl311 hu p27
    let p29 := fun hu => cl212 hu p18
    let p30 := of_not_ne (fun hu => cl14 p29 hu a2)
    let p31 := fun hu => cl204 p30 hu
    let p32 := of_not_ne (fun hu => cl464 a5 p28 a3 hu p31 p16 a2)
    let p33 := fun hu => cl245 hu p32
    let p34 := of_not_ne (fun hu => cl30 p33 p31 hu)
    let p35 := fun hu => cl250 p34 hu
    let p36 := of_not_ne (fun hu => cl146 p19 hu p35)
    let p37 := fun hu => cl333 hu p36
    let p38 := fun hu => cl331 hu p5
    let p39 := of_not_ne (fun hu => cl66 hu p37 p38)
    let p40 := fun hu => cl326 p39 hu
    let p41 := fun hu => cl371 hu p32
    let p42 := fun hu => cl375 hu p36
    let p43 := of_not_ne (fun hu => cl102 p41 p42 hu)
    let p44 := fun hu => cl349 hu p43
    cl78 p40 a4 p44
  have cl578 : col 33 ≠ 1 → col 2 = 0 → col 1 = 1 → col 3 ≠ 2 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl200 a1 hu
    let p1 := fun hu => cl11 a1 hu
    let p2 := fun hu => cl191 a1 hu
    let p3 := fun hu => cl432 hu
    let p4 := of_not_ne (fun hu => cl34 p2 hu p3)
    let p5 := fun hu => cl258 p4 hu
    let p6 := fun hu => cl9 a2 hu
    let p7 := fun hu => cl524 p6 hu
    let p8 := of_not_ne (fun hu => cl166 hu p5 p7)
    let p9 := fun hu => cl407 hu p8
    let p10 := fun hu => cl194 a1 hu
    let p11 := fun hu => cl434 hu
    let p12 := of_not_ne (fun hu => cl54 p10 hu p11)
    let p13 := fun hu => cl303 p12 hu
    let p14 := of_not_ne (fun hu => cl134 p0 a0 hu)
    let p15 := fun hu => cl325 hu p14
    let p16 := of_not_ne (fun hu => cl62 hu p13 p15)
    let p17 := fun hu => cl311 hu p16
    let p18 := fun hu => cl212 hu p8
    let p19 := of_not_ne (fun hu => cl14 p18 hu a3)
    let p20 := fun hu => cl204 p19 hu
    let p21 := of_not_ne (fun hu => cl464 a6 p17 a4 hu p20 p6 a3)
    let p22 := fun hu => cl245 hu p21
    let p23 := of_not_ne (fun hu => cl30 p22 p20 hu)
    let p24 := fun hu => cl250 p23 hu
    let p25 := of_not_ne (fun hu => cl146 p9 hu p24)
    let p26 := fun hu => cl375 hu p25
    let p27 := fun hu => cl577 hu a2 a3 a4 a5 a6
    let p28 := fun hu => cl474 hu p26 p20 p1 p0 p27 p6 a3
    let p29 := of_not_ne (fun hu => cl78 hu a5 p28)
    let p30 := fun hu => cl326 hu p29
    let p31 := fun hu => cl333 hu p25
    let p32 := of_not_ne (fun hu => cl529 p30 p31 hu a5)
    let p33 := fun hu => cl410 hu p32
    let p34 := of_not_ne (fun hu => cl66 p30 p31 hu)
    let p35 := fun hu => cl331 p34 hu
    cl525 p0 a0 p1 p33 p35
  have cl579 : col 2 = 0 → col 1 = 1 → col 3 ≠ 2 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl191 a0 hu
    let p1 := fun hu => cl432 hu
    let p2 := of_not_ne (fun hu => cl34 p0 hu p1)
    let p3 := fun hu => cl258 p2 hu
    let p4 := fun hu => cl9 a1 hu
    let p5 := fun hu => cl524 p4 hu
    let p6 := of_not_ne (fun hu => cl166 hu p3 p5)
    let p7 := fun hu => cl407 hu p6
    let p8 := of_not_ne (fun hu => cl578 hu a0 a1 a2 a3 a4 a5)
    let p9 := fun hu => cl390 hu p8
    let p10 := of_not_ne (fun hu => cl122 hu p9 a3)
    let p11 := fun hu => cl314 hu p10
    let p12 := fun hu => cl212 hu p6
    let p13 := of_not_ne (fun hu => cl14 p12 hu a2)
    let p14 := fun hu => cl204 p13 hu
    let p15 := of_not_ne (fun hu => cl464 a5 p11 a3 hu p14 p4 a2)
    let p16 := fun hu => cl245 hu p15
    let p17 := of_not_ne (fun hu => cl30 p16 p14 hu)
    let p18 := fun hu => cl250 p17 hu
    let p19 := of_not_ne (fun hu => cl146 p7 hu p18)
    let p20 := fun hu => cl333 hu p19
    let p21 := fun hu => cl402 p8 hu
    let p22 := fun hu => cl575 hu a1 a2 a3 a4 a5
    let p23 := of_not_ne (fun hu => cl150 hu p21 p22)
    let p24 := fun hu => cl410 p23 hu
    let p25 := of_not_ne (fun hu => cl529 hu p20 p24 a4)
    let p26 := fun hu => cl375 hu p19
    let p27 := fun hu => cl11 a0 hu
    let p28 := fun hu => cl200 a0 hu
    let p29 := fun hu => cl577 hu a1 a2 a3 a4 a5
    let p30 := fun hu => cl474 hu p26 p14 p27 p28 p29 p4 a2
    let p31 := of_not_ne (fun hu => cl78 hu a4 p30)
    cl326 p25 p31
  have cl580 : col 33 = 1 → col 1 = 1 → col 3 ≠ 2 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl261 hu a5
    let p1 := fun hu => cl276 a5 hu
    let p2 := fun hu => cl390 hu a0
    let p3 := of_not_ne (fun hu => cl122 hu p2 a3)
    let p4 := fun hu => cl392 p3 hu
    let p5 := fun hu => cl186 a1 hu
    let p6 := of_not_ne (fun hu => cl138 p4 p5 hu)
    let p7 := fun hu => cl388 hu p6
    let p8 := of_not_ne (fun hu => cl118 hu p1 p7)
    let p9 := fun hu => cl356 hu p8
    let p10 := fun hu => cl183 a1 hu
    let p11 := of_not_ne (fun hu => cl86 p9 p10 hu)
    let p12 := fun hu => cl265 hu p11
    let p13 := of_not_ne (fun hu => cl38 hu p0 p12)
    let p14 := fun hu => cl242 hu p13
    let p15 := fun hu => cl574 hu a5
    let p16 := fun hu => cl579 hu a1 a2 a3 a4 a5
    let p17 := fun hu => cl201 hu a0
    let p18 := of_not_ne (fun hu => cl10 p16 p17 hu)
    let p19 := fun hu => cl199 p18 hu
    let p20 := of_not_ne (fun hu => cl126 p15 hu p19)
    let p21 := fun hu => cl399 p20 hu
    let p22 := fun hu => cl9 a1 hu
    let p23 := fun hu => cl524 p22 hu
    let p24 := of_not_ne (fun hu => cl166 hu p21 p23)
    let p25 := fun hu => cl212 hu p24
    let p26 := of_not_ne (fun hu => cl14 p25 hu a2)
    let p27 := fun hu => cl204 p26 hu
    let p28 := of_not_ne (fun hu => cl30 p14 p27 hu)
    let p29 := fun hu => cl330 hu p20
    let p30 := fun hu => cl402 a0 hu
    let p31 := fun hu => cl575 hu a1 a2 a3 a4 a5
    let p32 := of_not_ne (fun hu => cl150 hu p30 p31)
    let p33 := fun hu => cl410 p32 hu
    let p34 := of_not_ne (fun hu => cl529 hu p29 p33 a4)
    let p35 := fun hu => cl332 p34 hu
    let p36 := fun hu => cl326 p34 hu
    let p37 := of_not_ne (fun hu => cl78 p36 a4 hu)
    let p38 := fun hu => cl135 hu a0
    let p39 := fun hu => cl577 hu a1 a2 a3 a4 a5
    let p40 := of_not_ne (fun hu => cl474 p37 hu p27 p17 p38 p39 p22 a2)
    let p41 := fun hu => cl375 p40 hu
    let p42 := of_not_ne (fun hu => cl146 p35 p41 hu)
    cl250 p28 p42
  have cl581 : col 1 = 1 → col 3 ≠ 2 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl580 hu a0 a1 a2 a3 a4
    let p1 := fun hu => cl579 hu a0 a1 a2 a3 a4
    let p2 := fun hu => cl186 a0 hu
    let p3 := of_not_ne (fun hu => cl576 p1 hu p0 p2 a1 a2 a3 a4)
    let p4 := fun hu => cl202 p3 hu
    let p5 := of_not_ne (fun hu => cl134 hu p0 p4)
    let p6 := fun hu => cl401 p5 hu
    let p7 := fun hu => cl574 hu a4
    let p8 := fun hu => cl199 p3 hu
    let p9 := of_not_ne (fun hu => cl126 p7 hu p8)
    let p10 := fun hu => cl396 p9 hu
    let p11 := fun hu => cl575 hu a0 a1 a2 a3 a4
    cl150 p6 p10 p11
  have cl582 : col 33 ≠ 1 → col 2 ≠ 0 → col 3 ≠ 2 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl574 hu a5
    let p1 := of_not_ne (fun hu => cl455 a5 a3 hu a4 a1 a0)
    let p2 := fun hu => cl319 hu p1
    let p3 := fun hu => cl436 hu p2 a1 a0
    let p4 := of_not_ne (fun hu => cl122 p3 hu a3)
    let p5 := fun hu => cl393 p4 hu
    let p6 := of_not_ne (fun hu => cl576 a1 hu a0 p5 a2 a3 a4 a5)
    let p7 := fun hu => cl199 p6 hu
    let p8 := of_not_ne (fun hu => cl126 p0 hu p7)
    let p9 := fun hu => cl406 hu p1
    let p10 := of_not_ne (fun hu => cl138 hu p5 p9)
    let p11 := fun hu => cl386 hu p10
    let p12 := fun hu => cl571 hu a5
    let p13 := of_not_ne (fun hu => cl442 a5 hu p11 p12)
    let p14 := fun hu => cl244 hu p13
    let p15 := fun hu => cl270 a5 hu
    let p16 := of_not_ne (fun hu => cl570 p8 hu a4 p14 p15)
    let p17 := fun hu => cl581 hu a2 a3 a4 a5
    let p18 := fun hu => cl558 a4 hu a2 p17 a5
    let p19 := of_not_ne (fun hu => cl14 p18 hu a2)
    let p20 := fun hu => cl213 p19 hu
    let p21 := fun hu => cl536 a4 hu
    let p22 := of_not_ne (fun hu => cl166 hu p20 p21)
    let p23 := fun hu => cl257 hu p22
    let p24 := fun hu => cl432 hu
    let p25 := of_not_ne (fun hu => cl34 p23 hu p24)
    let p26 := fun hu => cl228 hu p4
    let p27 := fun hu => cl441 hu p3 p9 p26
    let p28 := of_not_ne (fun hu => cl6 p27 p17 hu)
    let p29 := fun hu => cl190 p28 hu
    let p30 := fun hu => cl279 a5 hu
    let p31 := of_not_ne (fun hu => cl562 p25 p0 hu p29 p17 p30)
    cl335 p16 p31
  have cl583 : col 1 ≠ 2 → col 2 ≠ 0 → col 3 ≠ 2 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl582 hu a1 a2 a3 a4 a5)
    let p1 := fun hu => cl402 p0 hu
    let p2 := fun hu => cl581 hu a2 a3 a4 a5
    let p3 := fun hu => cl558 a4 hu a2 p2 a5
    let p4 := of_not_ne (fun hu => cl14 p3 hu a2)
    let p5 := fun hu => cl213 p4 hu
    let p6 := fun hu => cl524 a0 hu
    let p7 := of_not_ne (fun hu => cl166 hu p5 p6)
    let p8 := fun hu => cl407 hu p7
    let p9 := fun hu => cl261 hu a5
    let p10 := of_not_ne (fun hu => cl6 hu p2 a0)
    let p11 := fun hu => cl182 p10 hu
    let p12 := fun hu => cl571 hu a5
    let p13 := of_not_ne (fun hu => cl86 p11 p12 hu)
    let p14 := fun hu => cl265 hu p13
    let p15 := of_not_ne (fun hu => cl38 hu p9 p14)
    let p16 := fun hu => cl242 hu p15
    let p17 := fun hu => cl204 p4 hu
    let p18 := of_not_ne (fun hu => cl30 p16 p17 hu)
    let p19 := fun hu => cl250 p18 hu
    let p20 := of_not_ne (fun hu => cl146 p8 hu p19)
    let p21 := fun hu => cl375 hu p20
    let p22 := fun hu => cl201 hu p0
    let p23 := fun hu => cl135 hu p0
    let p24 := fun hu => cl179 p10 hu
    let p25 := fun hu => cl474 hu p21 p17 p22 p23 p24 a0 a2
    let p26 := of_not_ne (fun hu => cl78 hu a4 p25)
    let p27 := fun hu => cl326 hu p26
    let p28 := fun hu => cl486 hu p27 a4
    let p29 := fun hu => cl188 p10 hu
    let p30 := fun hu => cl550 hu p28 p29 p2
    let p31 := of_not_ne (fun hu => cl150 hu p1 p30)
    let p32 := fun hu => cl574 hu a5
    let p33 := of_not_ne (fun hu => cl10 a1 p22 hu)
    let p34 := fun hu => cl199 p33 hu
    let p35 := of_not_ne (fun hu => cl126 p32 hu p34)
    let p36 := fun hu => cl330 hu p35
    let p37 := of_not_ne (fun hu => cl529 p27 p36 hu a4)
    cl410 p31 p37
  have cl584 : col 2 ≠ 0 → col 3 ≠ 2 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl581 hu a1 a2 a3 a4
    let p1 := fun hu => cl558 a3 hu a1 p0 a4
    let p2 := of_not_ne (fun hu => cl14 p1 hu a1)
    let p3 := fun hu => cl210 p2 hu
    let p4 := of_not_ne (fun hu => cl583 hu a0 a1 a2 a3 a4)
    let p5 := fun hu => cl190 p4 hu
    let p6 := of_not_ne (fun hu => cl162 hu p3 p5)
    let p7 := fun hu => cl299 hu p6
    let p8 := of_not_ne (fun hu => cl582 hu a0 a1 a2 a3 a4)
    let p9 := fun hu => cl390 hu p8
    let p10 := of_not_ne (fun hu => cl122 hu p9 a2)
    let p11 := fun hu => cl227 hu p10
    let p12 := fun hu => cl181 p4 hu
    let p13 := of_not_ne (fun hu => cl22 p11 hu p12)
    let p14 := fun hu => cl225 p13 hu
    let p15 := fun hu => cl433 hu
    cl50 p7 p14 p15
  have cl585 : col 1 = 2 → col 3 ≠ 2 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl9 hu a0
    let p1 := fun hu => cl558 a3 hu a1 p0 a4
    let p2 := of_not_ne (fun hu => cl14 p1 hu a1)
    let p3 := fun hu => cl210 p2 hu
    let p4 := fun hu => cl190 a0 hu
    let p5 := of_not_ne (fun hu => cl162 hu p3 p4)
    let p6 := fun hu => cl299 hu p5
    let p7 := fun hu => cl433 hu
    let p8 := of_not_ne (fun hu => cl50 p6 hu p7)
    let p9 := fun hu => cl225 hu p8
    let p10 := fun hu => cl181 a0 hu
    let p11 := of_not_ne (fun hu => cl22 hu p9 p10)
    let p12 := fun hu => cl227 p11 hu
    let p13 := of_not_ne (fun hu => cl122 p12 hu a2)
    let p14 := fun hu => cl393 p13 hu
    let p15 := fun hu => cl187 a0 hu
    let p16 := of_not_ne (fun hu => cl138 hu p14 p15)
    let p17 := fun hu => cl279 a4 hu
    let p18 := fun hu => cl574 hu a4
    let p19 := of_not_ne (fun hu => cl584 hu a1 a2 a3 a4)
    let p20 := fun hu => cl191 p19 hu
    let p21 := fun hu => cl432 hu
    let p22 := of_not_ne (fun hu => cl34 p20 hu p21)
    let p23 := of_not_ne (fun hu => cl562 p22 p18 hu p4 p0 p17)
    let p24 := fun hu => cl335 hu p23
    let p25 := fun hu => cl571 hu a4
    let p26 := fun hu => cl184 a0 hu
    let p27 := of_not_ne (fun hu => cl86 hu p25 p26)
    let p28 := fun hu => cl356 p27 hu
    let p29 := of_not_ne (fun hu => cl442 a4 hu p28 p25)
    let p30 := fun hu => cl244 hu p29
    let p31 := fun hu => cl270 a4 hu
    let p32 := fun hu => cl570 hu p24 a3 p30 p31
    let p33 := of_not_ne (fun hu => cl126 p18 p32 hu)
    let p34 := fun hu => cl397 p33 hu
    let p35 := fun hu => cl12 p19 hu
    let p36 := of_not_ne (fun hu => cl568 hu p34 p17 p35 p18 p4 p0)
    let p37 := fun hu => cl319 p36 hu
    let p38 := of_not_ne (fun hu => cl142 hu p17 p37)
    cl404 p16 p38
  have cl586 : col 3 ≠ 2 → col 30 ≠ 2 → col 10 = 1 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl581 hu a0 a1 a3 a2
    let p1 := fun hu => cl558 a3 hu a0 p0 a2
    let p2 := of_not_ne (fun hu => cl14 p1 hu a0)
    let p3 := fun hu => cl213 p2 hu
    let p4 := fun hu => cl536 a3 hu
    let p5 := of_not_ne (fun hu => cl166 hu p3 p4)
    let p6 := fun hu => cl407 hu p5
    let p7 := fun hu => cl261 hu a2
    let p8 := fun hu => cl585 hu a0 a1 a3 a2
    let p9 := of_not_ne (fun hu => cl6 hu p0 p8)
    let p10 := fun hu => cl182 p9 hu
    let p11 := fun hu => cl571 hu a2
    let p12 := of_not_ne (fun hu => cl86 p10 p11 hu)
    let p13 := fun hu => cl265 hu p12
    let p14 := of_not_ne (fun hu => cl38 hu p7 p13)
    let p15 := fun hu => cl242 hu p14
    let p16 := fun hu => cl204 p2 hu
    let p17 := of_not_ne (fun hu => cl30 p15 p16 hu)
    let p18 := fun hu => cl250 p17 hu
    let p19 := of_not_ne (fun hu => cl146 p6 hu p18)
    let p20 := fun hu => cl375 hu p19
    let p21 := of_not_ne (fun hu => cl584 hu a0 a1 a3 a2)
    let p22 := fun hu => cl11 p21 hu
    let p23 := fun hu => cl200 p21 hu
    let p24 := fun hu => cl179 p9 hu
    let p25 := fun hu => cl474 hu p20 p16 p22 p23 p24 p8 a0
    let p26 := of_not_ne (fun hu => cl78 hu a3 p25)
    let p27 := fun hu => cl326 hu p26
    let p28 := fun hu => cl333 hu p19
    let p29 := of_not_ne (fun hu => cl529 p27 p28 hu a3)
    let p30 := fun hu => cl410 hu p29
    let p31 := of_not_ne (fun hu => cl66 p27 p28 hu)
    let p32 := fun hu => cl331 p31 hu
    let p33 := fun hu => cl489 hu p22 p23 p32
    let p34 := fun hu => cl486 hu p27 a3
    let p35 := fun hu => cl188 p9 hu
    let p36 := fun hu => cl550 hu p34 p35 p0
    cl150 p30 p33 p36
  have cl587 : col 2 = 0 → col 15 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl194 a0 hu
    let p1 := fun hu => cl434 hu
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl303 p2 hu
    let p4 := fun hu => cl200 a0 hu
    let p5 := of_not_ne (fun hu => cl134 p4 a2 hu)
    let p6 := fun hu => cl325 hu p5
    cl62 a1 p3 p6
  have cl588 : col 1 = 1 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl574 hu a3
    let p1 := fun hu => cl186 a0 hu
    let p2 := fun hu => cl183 a0 hu
    let p3 := of_not_ne (fun hu => cl586 hu a1 a3 a2)
    let p4 := fun hu => cl208 p3 hu
    let p5 := of_not_ne (fun hu => cl86 hu p2 p4)
    let p6 := fun hu => cl356 p5 hu
    let p7 := fun hu => cl276 a3 hu
    let p8 := of_not_ne (fun hu => cl118 p6 p7 hu)
    let p9 := fun hu => cl388 p8 hu
    let p10 := of_not_ne (fun hu => cl138 hu p1 p9)
    let p11 := fun hu => cl392 hu p10
    let p12 := of_not_ne (fun hu => cl122 p11 hu a1)
    let p13 := fun hu => cl315 hu p12
    let p14 := fun hu => cl404 p10 hu
    let p15 := fun hu => cl279 a3 hu
    let p16 := of_not_ne (fun hu => cl142 p14 p15 hu)
    let p17 := fun hu => cl319 hu p16
    let p18 := of_not_ne (fun hu => cl58 hu p13 p17)
    let p19 := fun hu => cl311 p18 hu
    let p20 := fun hu => cl390 p12 hu
    let p21 := fun hu => cl587 hu p19 p20
    let p22 := fun hu => cl189 a0 hu
    let p23 := fun hu => cl211 p3 hu
    let p24 := of_not_ne (fun hu => cl162 hu p22 p23)
    let p25 := fun hu => cl254 hu p24
    let p26 := fun hu => cl432 hu
    let p27 := of_not_ne (fun hu => cl34 p25 hu p26)
    let p28 := fun hu => cl192 hu p27
    let p29 := of_not_ne (fun hu => cl10 p21 p28 hu)
    let p30 := fun hu => cl199 p29 hu
    let p31 := of_not_ne (fun hu => cl126 p0 hu p30)
    let p32 := fun hu => cl205 p3 hu
    let p33 := fun hu => cl270 a3 hu
    let p34 := of_not_ne (fun hu => cl570 p31 hu a2 p32 p33)
    let p35 := fun hu => cl335 p34 hu
    let p36 := fun hu => cl299 hu p24
    let p37 := fun hu => cl433 hu
    let p38 := of_not_ne (fun hu => cl50 p36 hu p37)
    let p39 := fun hu => cl297 p38 hu
    let p40 := fun hu => cl202 p29 hu
    let p41 := of_not_ne (fun hu => cl134 hu p20 p40)
    let p42 := fun hu => cl401 p41 hu
    let p43 := fun hu => cl396 p31 hu
    let p44 := of_not_ne (fun hu => cl150 p42 p43 hu)
    let p45 := fun hu => cl412 p44 hu
    cl154 p35 p39 p45
  have cl589 : col 8 = 1 → col 2 ≠ 0 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl574 hu a4
    let p1 := fun hu => cl192 hu a0
    let p2 := of_not_ne (fun hu => cl10 a1 p1 hu)
    let p3 := fun hu => cl199 p2 hu
    let p4 := of_not_ne (fun hu => cl126 p0 hu p3)
    let p5 := of_not_ne (fun hu => cl584 a1 hu a2 a3 a4)
    let p6 := fun hu => cl211 p5 hu
    let p7 := fun hu => cl588 hu a2 a3 a4
    let p8 := fun hu => cl279 a4 hu
    let p9 := of_not_ne (fun hu => cl562 a0 p0 hu p6 p7 p8)
    let p10 := fun hu => cl335 hu p9
    let p11 := fun hu => cl205 p5 hu
    let p12 := fun hu => cl270 a4 hu
    cl570 p4 p10 a3 p11 p12
  have cl590 : col 2 ≠ 0 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl574 hu a3
    let p1 := fun hu => cl589 hu a0 a1 a2 a3
    let p2 := fun hu => cl432 hu
    let p3 := of_not_ne (fun hu => cl34 hu p1 p2)
    let p4 := fun hu => cl257 p3 hu
    let p5 := fun hu => cl536 a2 hu
    let p6 := of_not_ne (fun hu => cl166 p4 hu p5)
    let p7 := fun hu => cl399 hu p6
    let p8 := of_not_ne (fun hu => cl126 p0 p7 hu)
    let p9 := fun hu => cl397 p8 hu
    let p10 := fun hu => cl279 a3 hu
    let p11 := fun hu => cl199 hu p8
    let p12 := of_not_ne (fun hu => cl584 a0 hu a1 a2 a3)
    let p13 := fun hu => cl211 p12 hu
    let p14 := fun hu => cl588 hu a1 a2 a3
    let p15 := of_not_ne (fun hu => cl568 hu p9 p10 p11 p0 p13 p14)
    let p16 := fun hu => cl319 p15 hu
    let p17 := of_not_ne (fun hu => cl10 a0 hu p11)
    let p18 := fun hu => cl201 p17 hu
    cl455 a3 a1 p16 a2 a0 p18
  have cl591 : col 30 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl279 a2 hu
    let p1 := fun hu => cl574 hu a2
    let p2 := of_not_ne (fun hu => cl590 hu a0 a1 a2)
    let p3 := fun hu => cl191 p2 hu
    let p4 := fun hu => cl432 hu
    let p5 := of_not_ne (fun hu => cl34 p3 hu p4)
    let p6 := of_not_ne (fun hu => cl586 hu a0 a2 a1)
    let p7 := fun hu => cl211 p6 hu
    let p8 := fun hu => cl588 hu a0 a1 a2
    let p9 := of_not_ne (fun hu => cl562 p5 p1 hu p7 p8 p0)
    let p10 := fun hu => cl335 hu p9
    let p11 := fun hu => cl205 p6 hu
    let p12 := fun hu => cl270 a2 hu
    let p13 := fun hu => cl570 hu p10 a1 p11 p12
    let p14 := of_not_ne (fun hu => cl126 p1 p13 hu)
    let p15 := fun hu => cl397 p14 hu
    let p16 := fun hu => cl12 p2 hu
    let p17 := of_not_ne (fun hu => cl568 hu p15 p0 p16 p1 p7 p8)
    let p18 := fun hu => cl319 p17 hu
    let p19 := of_not_ne (fun hu => cl142 hu p0 p18)
    let p20 := fun hu => cl404 hu p19
    let p21 := fun hu => cl296 hu p9
    let p22 := fun hu => cl433 hu
    let p23 := of_not_ne (fun hu => cl50 p21 hu p22)
    let p24 := fun hu => cl225 hu p23
    let p25 := fun hu => cl571 hu a2
    let p26 := fun hu => cl208 p6 hu
    let p27 := of_not_ne (fun hu => cl86 hu p25 p26)
    let p28 := fun hu => cl182 hu p27
    let p29 := of_not_ne (fun hu => cl6 p28 p8 hu)
    let p30 := fun hu => cl181 p29 hu
    let p31 := of_not_ne (fun hu => cl22 hu p24 p30)
    let p32 := fun hu => cl227 p31 hu
    let p33 := of_not_ne (fun hu => cl122 p32 hu a0)
    let p34 := fun hu => cl393 p33 hu
    let p35 := fun hu => cl187 p29 hu
    cl138 p20 p34 p35
  have cl592 : col 37 ≠ 2 → col 1 ≠ 1 → col 2 = 0 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl191 a2 hu
    let p1 := fun hu => cl432 hu
    let p2 := of_not_ne (fun hu => cl34 p0 hu p1)
    let p3 := fun hu => cl258 p2 hu
    let p4 := fun hu => cl536 a3 hu
    let p5 := of_not_ne (fun hu => cl166 hu p3 p4)
    let p6 := fun hu => cl407 hu p5
    let p7 := of_not_ne (fun hu => cl591 hu a3 a4)
    let p8 := fun hu => cl316 hu p7
    let p9 := fun hu => cl279 a4 hu
    let p10 := fun hu => cl12 a2 hu
    let p11 := fun hu => cl197 a2 hu
    let p12 := of_not_ne (fun hu => cl568 p8 a0 p9 p10 p11 hu a1)
    let p13 := fun hu => cl190 hu p12
    let p14 := of_not_ne (fun hu => cl6 hu a1 p13)
    let p15 := fun hu => cl182 p14 hu
    let p16 := fun hu => cl212 hu p5
    let p17 := fun hu => cl211 hu p12
    let p18 := of_not_ne (fun hu => cl14 p16 hu p17)
    let p19 := fun hu => cl204 p18 hu
    let p20 := of_not_ne (fun hu => cl471 a4 p15 hu p19 p17)
    let p21 := fun hu => cl245 hu p20
    let p22 := of_not_ne (fun hu => cl30 p21 p19 hu)
    let p23 := fun hu => cl250 p22 hu
    let p24 := of_not_ne (fun hu => cl146 p6 hu p23)
    let p25 := fun hu => cl333 hu p24
    let p26 := fun hu => cl200 a2 hu
    let p27 := fun hu => cl391 p7 hu
    let p28 := of_not_ne (fun hu => cl134 p26 hu p27)
    let p29 := fun hu => cl402 p28 hu
    let p30 := of_not_ne (fun hu => cl150 hu p29 a0)
    let p31 := fun hu => cl410 p30 hu
    let p32 := of_not_ne (fun hu => cl529 hu p25 p31 a3)
    let p33 := fun hu => cl375 hu p24
    let p34 := fun hu => cl11 a2 hu
    let p35 := fun hu => cl164 hu p12
    let p36 := fun hu => cl551 hu p35 a1
    let p37 := fun hu => cl474 hu p33 p19 p34 p26 p36 p13 p17
    let p38 := of_not_ne (fun hu => cl78 hu a3 p37)
    cl326 p32 p38
  have cl593 : col 40 = 2 → col 1 ≠ 1 → col 2 = 0 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl592 hu a1 a2 a3 a4)
    let p1 := fun hu => cl164 hu a0
    let p2 := of_not_ne (fun hu => cl550 p0 hu p1 a1)
    let p3 := of_not_ne (fun hu => cl486 p2 hu a3)
    let p4 := fun hu => cl326 p3 hu
    let p5 := of_not_ne (fun hu => cl78 p4 a3 hu)
    let p6 := fun hu => cl211 hu a0
    let p7 := fun hu => cl558 a3 hu p6 a1 a4
    let p8 := of_not_ne (fun hu => cl14 p7 hu p6)
    let p9 := fun hu => cl213 p8 hu
    let p10 := fun hu => cl190 hu a0
    let p11 := fun hu => cl524 p10 hu
    let p12 := of_not_ne (fun hu => cl166 hu p9 p11)
    let p13 := fun hu => cl407 hu p12
    let p14 := of_not_ne (fun hu => cl6 hu a1 p10)
    let p15 := fun hu => cl182 p14 hu
    let p16 := fun hu => cl204 p8 hu
    let p17 := of_not_ne (fun hu => cl471 a4 p15 hu p16 p6)
    let p18 := fun hu => cl245 hu p17
    let p19 := of_not_ne (fun hu => cl30 p18 p16 hu)
    let p20 := fun hu => cl250 p19 hu
    let p21 := of_not_ne (fun hu => cl146 p13 hu p20)
    let p22 := fun hu => cl375 hu p21
    let p23 := fun hu => cl11 a2 hu
    let p24 := fun hu => cl200 a2 hu
    let p25 := fun hu => cl551 hu p1 a1
    cl474 p5 p22 p16 p23 p24 p25 p10 p6
  have cl594 : col 1 ≠ 1 → col 2 = 0 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl261 hu a3
    let p1 := fun hu => cl197 a1 hu
    let p2 := of_not_ne (fun hu => cl592 hu a0 a1 a2 a3)
    let p3 := fun hu => cl397 hu p2
    let p4 := of_not_ne (fun hu => cl126 p1 hu p3)
    let p5 := fun hu => cl191 a1 hu
    let p6 := fun hu => cl432 hu
    let p7 := of_not_ne (fun hu => cl34 p5 hu p6)
    let p8 := fun hu => cl593 hu a0 a1 a2 a3
    let p9 := fun hu => cl279 a3 hu
    let p10 := of_not_ne (fun hu => cl562 p7 p1 hu p8 a0 p9)
    let p11 := fun hu => cl335 hu p10
    let p12 := fun hu => cl270 a3 hu
    let p13 := of_not_ne (fun hu => cl570 p4 p11 a2 hu p12)
    let p14 := fun hu => cl244 p13 hu
    let p15 := of_not_ne (fun hu => cl38 hu p0 p14)
    let p16 := fun hu => cl571 hu a3
    let p17 := fun hu => cl255 p7 hu
    let p18 := of_not_ne (fun hu => cl162 hu p17 p8)
    let p19 := fun hu => cl188 hu p18
    let p20 := of_not_ne (fun hu => cl6 p19 a0 hu)
    let p21 := fun hu => cl184 p20 hu
    let p22 := of_not_ne (fun hu => cl86 hu p16 p21)
    cl263 p15 p22
  have cl595 : col 2 = 0 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl197 a0 hu
    let p1 := of_not_ne (fun hu => cl594 hu a0 a1 a2)
    let p2 := fun hu => cl180 p1 hu
    let p3 := of_not_ne (fun hu => cl591 hu a1 a2)
    let p4 := fun hu => cl229 hu p3
    let p5 := of_not_ne (fun hu => cl22 hu p2 p4)
    let p6 := fun hu => cl230 p5 hu
    let p7 := fun hu => cl200 a0 hu
    let p8 := fun hu => cl391 p3 hu
    let p9 := of_not_ne (fun hu => cl134 p7 hu p8)
    let p10 := fun hu => cl402 p9 hu
    let p11 := of_not_ne (fun hu => cl150 p6 p10 hu)
    let p12 := fun hu => cl397 hu p11
    let p13 := of_not_ne (fun hu => cl126 p0 hu p12)
    let p14 := fun hu => cl224 p5 hu
    let p15 := fun hu => cl433 hu
    let p16 := of_not_ne (fun hu => cl50 p14 hu p15)
    let p17 := fun hu => cl297 p16 hu
    let p18 := fun hu => cl412 p11 hu
    let p19 := of_not_ne (fun hu => cl154 hu p17 p18)
    let p20 := fun hu => cl335 hu p19
    let p21 := fun hu => cl186 p1 hu
    let p22 := fun hu => cl394 p3 hu
    let p23 := of_not_ne (fun hu => cl138 hu p21 p22)
    let p24 := fun hu => cl386 hu p23
    let p25 := fun hu => cl571 hu a2
    let p26 := of_not_ne (fun hu => cl442 a2 hu p24 p25)
    let p27 := fun hu => cl244 hu p26
    let p28 := fun hu => cl270 a2 hu
    cl570 p13 p20 a1 p27 p28
  have cl596 : col 37 = 2 → col 1 = 1 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl574 hu a3
    let p1 := fun hu => cl397 hu a0
    let p2 := of_not_ne (fun hu => cl126 p0 hu p1)
    let p3 := fun hu => cl180 a1 hu
    let p4 := fun hu => cl232 hu a0
    let p5 := of_not_ne (fun hu => cl22 hu p3 p4)
    let p6 := fun hu => cl224 p5 hu
    let p7 := fun hu => cl433 hu
    let p8 := of_not_ne (fun hu => cl50 p6 hu p7)
    let p9 := fun hu => cl297 p8 hu
    let p10 := fun hu => cl412 a0 hu
    let p11 := of_not_ne (fun hu => cl154 hu p9 p10)
    let p12 := fun hu => cl335 hu p11
    let p13 := fun hu => cl186 a1 hu
    let p14 := of_not_ne (fun hu => cl591 hu a2 a3)
    let p15 := fun hu => cl394 p14 hu
    let p16 := of_not_ne (fun hu => cl138 hu p13 p15)
    let p17 := fun hu => cl386 hu p16
    let p18 := fun hu => cl183 a1 hu
    let p19 := of_not_ne (fun hu => cl442 a3 hu p17 p18)
    let p20 := fun hu => cl244 hu p19
    let p21 := fun hu => cl270 a3 hu
    cl570 p2 p12 a2 p20 p21
  have cl597 : col 1 = 1 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl183 a0 hu
    let p1 := fun hu => cl186 a0 hu
    let p2 := of_not_ne (fun hu => cl591 hu a1 a2)
    let p3 := fun hu => cl394 p2 hu
    let p4 := of_not_ne (fun hu => cl138 hu p1 p3)
    let p5 := fun hu => cl386 hu p4
    let p6 := of_not_ne (fun hu => cl442 a2 hu p5 p0)
    let p7 := fun hu => cl265 p6 hu
    let p8 := of_not_ne (fun hu => cl86 hu p0 p7)
    let p9 := fun hu => cl206 hu p8
    let p10 := fun hu => cl595 hu a1 a2
    let p11 := fun hu => cl574 hu a2
    let p12 := fun hu => cl180 a0 hu
    let p13 := fun hu => cl229 hu p2
    let p14 := of_not_ne (fun hu => cl22 hu p12 p13)
    let p15 := fun hu => cl230 p14 hu
    let p16 := fun hu => cl596 hu a0 a1 a2
    let p17 := of_not_ne (fun hu => cl150 p15 hu p16)
    let p18 := fun hu => cl396 hu p17
    let p19 := of_not_ne (fun hu => cl126 p11 p18 hu)
    let p20 := fun hu => cl199 hu p19
    let p21 := of_not_ne (fun hu => cl10 p10 hu p20)
    let p22 := fun hu => cl192 p21 hu
    let p23 := fun hu => cl432 hu
    let p24 := of_not_ne (fun hu => cl34 hu p22 p23)
    let p25 := fun hu => cl257 p24 hu
    let p26 := fun hu => cl9 a0 hu
    let p27 := fun hu => cl524 p26 hu
    let p28 := of_not_ne (fun hu => cl166 p25 hu p27)
    let p29 := fun hu => cl213 hu p28
    let p30 := fun hu => cl254 p24 hu
    let p31 := fun hu => cl189 a0 hu
    let p32 := of_not_ne (fun hu => cl162 p30 p31 hu)
    let p33 := fun hu => cl211 hu p32
    cl14 p9 p29 p33
  have cl598 : col 2 ≠ 2 → col 37 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl591 hu a2 a3)
    let p1 := fun hu => cl316 hu p0
    let p2 := fun hu => cl595 hu a2 a3
    let p3 := of_not_ne (fun hu => cl10 p2 hu a0)
    let p4 := fun hu => cl201 p3 hu
    let p5 := fun hu => cl597 hu a2 a3
    let p6 := fun hu => cl279 a3 hu
    let p7 := of_not_ne (fun hu => cl564 p1 p4 a1 hu p2 p5 p6)
    let p8 := fun hu => cl574 hu a3
    let p9 := of_not_ne (fun hu => cl568 p1 a1 p6 a0 p8 hu p5)
    let p10 := fun hu => cl164 hu p9
    cl551 p7 p10 p5
  have cl599 : col 37 ≠ 2 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl597 hu a1 a2
    let p1 := fun hu => cl574 hu a2
    let p2 := of_not_ne (fun hu => cl598 hu a0 a1 a2)
    let p3 := fun hu => cl199 p2 hu
    let p4 := of_not_ne (fun hu => cl126 p1 hu p3)
    let p5 := fun hu => cl399 p4 hu
    let p6 := fun hu => cl536 a1 hu
    let p7 := of_not_ne (fun hu => cl166 hu p5 p6)
    let p8 := fun hu => cl257 hu p7
    let p9 := fun hu => cl432 hu
    let p10 := of_not_ne (fun hu => cl34 p8 hu p9)
    let p11 := fun hu => cl396 p4 hu
    let p12 := of_not_ne (fun hu => cl150 hu p11 a0)
    let p13 := fun hu => cl410 p12 hu
    let p14 := fun hu => cl279 a2 hu
    let p15 := of_not_ne (fun hu => cl562 p10 p1 p13 hu p0 p14)
    let p16 := fun hu => cl190 hu p15
    let p17 := of_not_ne (fun hu => cl6 hu p0 p16)
    let p18 := fun hu => cl182 p17 hu
    let p19 := fun hu => cl212 hu p7
    let p20 := fun hu => cl211 hu p15
    let p21 := of_not_ne (fun hu => cl14 p19 hu p20)
    let p22 := fun hu => cl204 p21 hu
    let p23 := of_not_ne (fun hu => cl471 a2 p18 hu p22 p20)
    let p24 := fun hu => cl245 hu p23
    let p25 := of_not_ne (fun hu => cl30 p24 p22 hu)
    let p26 := fun hu => cl407 hu p7
    let p27 := fun hu => cl330 hu p4
    let p28 := of_not_ne (fun hu => cl529 hu p27 p13 a1)
    let p29 := fun hu => cl326 p28 hu
    let p30 := of_not_ne (fun hu => cl78 p29 a1 hu)
    let p31 := fun hu => cl13 hu p2
    let p32 := fun hu => cl401 hu p12
    let p33 := fun hu => cl230 hu p12
    let p34 := of_not_ne (fun hu => cl474 p30 hu p22 p31 p32 p33 p16 p20)
    let p35 := fun hu => cl375 p34 hu
    let p36 := of_not_ne (fun hu => cl146 p26 p35 hu)
    cl250 p25 p36
  have cl600 : col 38 ≠ 0 → col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl599 hu a1 a2)
    let p1 := fun hu => cl412 p0 hu
    let p2 := of_not_ne (fun hu => cl154 a0 hu p1)
    let p3 := of_not_ne (fun hu => cl486 p2 hu a1)
    let p4 := fun hu => cl332 p3 hu
    let p5 := fun hu => cl597 hu a1 a2
    let p6 := fun hu => cl574 hu a2
    let p7 := fun hu => cl397 hu p0
    let p8 := of_not_ne (fun hu => cl126 p6 hu p7)
    let p9 := fun hu => cl399 p8 hu
    let p10 := fun hu => cl536 a1 hu
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl257 hu p11
    let p13 := fun hu => cl432 hu
    let p14 := of_not_ne (fun hu => cl34 p12 hu p13)
    let p15 := fun hu => cl279 a2 hu
    let p16 := of_not_ne (fun hu => cl562 p14 p6 a0 hu p5 p15)
    let p17 := fun hu => cl190 hu p16
    let p18 := of_not_ne (fun hu => cl6 hu p5 p17)
    let p19 := fun hu => cl182 p18 hu
    let p20 := fun hu => cl556 p0 a1 hu p5
    let p21 := fun hu => cl211 hu p16
    let p22 := of_not_ne (fun hu => cl14 p20 hu p21)
    let p23 := fun hu => cl204 p22 hu
    let p24 := of_not_ne (fun hu => cl471 a2 p19 hu p23 p21)
    let p25 := fun hu => cl371 hu p24
    let p26 := fun hu => cl326 p3 hu
    let p27 := of_not_ne (fun hu => cl78 p26 a1 hu)
    let p28 := fun hu => cl349 p27 hu
    let p29 := of_not_ne (fun hu => cl102 p25 hu p28)
    let p30 := fun hu => cl375 p29 hu
    let p31 := fun hu => cl245 hu p24
    let p32 := of_not_ne (fun hu => cl30 p31 p23 hu)
    let p33 := fun hu => cl250 p32 hu
    cl146 p4 p30 p33
  have cl601 : col 19 ≠ 1 → col 10 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl261 hu a1
    let p1 := fun hu => cl574 hu a1
    let p2 := of_not_ne (fun hu => cl599 hu a0 a1)
    let p3 := fun hu => cl397 hu p2
    let p4 := of_not_ne (fun hu => cl126 p1 hu p3)
    let p5 := of_not_ne (fun hu => cl600 hu a0 a1)
    let p6 := fun hu => cl335 hu p5
    let p7 := fun hu => cl270 a1 hu
    let p8 := of_not_ne (fun hu => cl570 p4 p6 a0 hu p7)
    let p9 := fun hu => cl244 p8 hu
    let p10 := of_not_ne (fun hu => cl38 hu p0 p9)
    let p11 := fun hu => cl571 hu a1
    let p12 := fun hu => cl155 p5 hu
    let p13 := fun hu => cl597 hu a0 a1
    let p14 := of_not_ne (fun hu => cl550 p2 p12 hu p13)
    let p15 := fun hu => cl188 hu p14
    let p16 := of_not_ne (fun hu => cl6 p15 p13 hu)
    let p17 := fun hu => cl184 p16 hu
    let p18 := of_not_ne (fun hu => cl86 hu p11 p17)
    cl263 p10 p18
  have cl602 : col 16 = 2 → col 5 ≠ 0 → col 21 ≠ 0 → col 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl171 hu a3
    let p1 := fun hu => cl273 a3 hu
    let p2 := fun hu => cl267 a3 hu
    let p3 := fun hu => cl574 hu a3
    let p4 := fun hu => cl331 a0 hu
    let p5 := of_not_ne (fun hu => cl126 p3 hu p4)
    let p6 := fun hu => cl399 p5 hu
    let p7 := fun hu => cl545 hu
    let p8 := of_not_ne (fun hu => cl166 hu p6 p7)
    let p9 := fun hu => cl212 hu p8
    let p10 := fun hu => cl571 hu a3
    let p11 := of_not_ne (fun hu => cl86 a2 p10 hu)
    let p12 := fun hu => cl208 hu p11
    let p13 := of_not_ne (fun hu => cl14 p9 hu p12)
    let p14 := fun hu => cl204 p13 hu
    let p15 := of_not_ne (fun hu => cl471 a3 a2 hu p14 p12)
    let p16 := fun hu => cl371 hu p15
    let p17 := of_not_ne (fun hu => cl601 hu a3)
    let p18 := fun hu => cl348 p17 hu
    let p19 := of_not_ne (fun hu => cl102 p16 p18 hu)
    let p20 := fun hu => cl340 hu p19
    let p21 := of_not_ne (fun hu => cl70 hu p2 p20)
    let p22 := fun hu => cl281 hu p21
    let p23 := fun hu => cl285 hu p17
    let p24 := of_not_ne (fun hu => cl46 p22 p23 hu)
    let p25 := fun hu => cl292 p24 hu
    let p26 := of_not_ne (fun hu => cl114 hu p1 p25)
    let p27 := fun hu => cl383 p26 hu
    let p28 := fun hu => cl351 p17 hu
    let p29 := fun hu => cl435 hu
    let p30 := of_not_ne (fun hu => cl106 hu p28 p29)
    let p31 := fun hu => cl359 hu p30
    let p32 := fun hu => cl289 p24 hu
    let p33 := of_not_ne (fun hu => cl90 p31 hu p32)
    let p34 := fun hu => cl363 p33 hu
    let p35 := of_not_ne (fun hu => cl130 p27 p34 hu)
    let p36 := fun hu => cl178 hu p35
    let p37 := of_not_ne (fun hu => cl2 hu p0 p36)
    let p38 := fun hu => cl173 p37 hu
    let p39 := fun hu => cl198 hu p5
    let p40 := fun hu => cl184 hu p11
    let p41 := of_not_ne (fun hu => cl483 p31 p23 p12 p18 p14 p39 hu a1 p40)
    let p42 := fun hu => cl323 hu p41
    let p43 := fun hu => cl322 hu p35
    let p44 := of_not_ne (fun hu => cl62 p42 hu p43)
    let p45 := fun hu => cl312 hu p44
    let p46 := fun hu => cl337 a0 hu
    let p47 := of_not_ne (fun hu => cl522 p17 p1 p2 hu p16 p46 p4)
    let p48 := fun hu => cl316 hu p47
    cl58 p38 p45 p48
  have cl603 : col 31 ≠ 2 → col 5 ≠ 0 → col 21 ≠ 0 → col 10 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl171 hu a3
    let p1 := fun hu => cl273 a3 hu
    let p2 := fun hu => cl267 a3 hu
    let p3 := fun hu => cl574 hu a3
    let p4 := of_not_ne (fun hu => cl126 p3 hu a0)
    let p5 := fun hu => cl399 p4 hu
    let p6 := fun hu => cl545 hu
    let p7 := of_not_ne (fun hu => cl166 hu p5 p6)
    let p8 := fun hu => cl212 hu p7
    let p9 := fun hu => cl571 hu a3
    let p10 := of_not_ne (fun hu => cl86 a2 p9 hu)
    let p11 := fun hu => cl208 hu p10
    let p12 := of_not_ne (fun hu => cl14 p8 hu p11)
    let p13 := fun hu => cl204 p12 hu
    let p14 := of_not_ne (fun hu => cl471 a3 a2 hu p13 p11)
    let p15 := fun hu => cl371 hu p14
    let p16 := of_not_ne (fun hu => cl601 hu a3)
    let p17 := fun hu => cl348 p16 hu
    let p18 := of_not_ne (fun hu => cl102 p15 p17 hu)
    let p19 := fun hu => cl340 hu p18
    let p20 := of_not_ne (fun hu => cl70 hu p2 p19)
    let p21 := fun hu => cl281 hu p20
    let p22 := fun hu => cl285 hu p16
    let p23 := of_not_ne (fun hu => cl46 p21 p22 hu)
    let p24 := fun hu => cl292 p23 hu
    let p25 := of_not_ne (fun hu => cl114 hu p1 p24)
    let p26 := fun hu => cl383 p25 hu
    let p27 := fun hu => cl351 p16 hu
    let p28 := fun hu => cl435 hu
    let p29 := of_not_ne (fun hu => cl106 hu p27 p28)
    let p30 := fun hu => cl359 hu p29
    let p31 := fun hu => cl289 p23 hu
    let p32 := of_not_ne (fun hu => cl90 p30 hu p31)
    let p33 := fun hu => cl363 p32 hu
    let p34 := of_not_ne (fun hu => cl130 p26 p33 hu)
    let p35 := fun hu => cl178 hu p34
    let p36 := of_not_ne (fun hu => cl2 hu p0 p35)
    let p37 := fun hu => cl173 p36 hu
    let p38 := fun hu => cl198 hu p4
    let p39 := fun hu => cl184 hu p10
    let p40 := of_not_ne (fun hu => cl483 p30 p22 p11 p17 p13 p38 hu a1 p39)
    let p41 := fun hu => cl323 hu p40
    let p42 := fun hu => cl322 hu p34
    let p43 := of_not_ne (fun hu => cl62 p41 hu p42)
    let p44 := fun hu => cl312 hu p43
    let p45 := fun hu => cl401 p40 hu
    let p46 := fun hu => cl396 p4 hu
    let p47 := of_not_ne (fun hu => cl150 p45 p46 hu)
    let p48 := fun hu => cl412 p47 hu
    let p49 := of_not_ne (fun hu => cl522 p16 p1 p2 hu p15 p48 a0)
    let p50 := fun hu => cl316 hu p49
    cl58 p37 p44 p50
  have cl604 : col 3 = 1 → col 2 ≠ 2 → col 5 ≠ 0 → col 3 ≠ 2 → col 1 ≠ 2 → col 19 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl213 a0 hu
    let p1 := fun hu => cl524 a4 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl257 hu p2
    let p4 := fun hu => cl432 hu
    let p5 := of_not_ne (fun hu => cl34 p3 hu p4)
    let p6 := fun hu => cl192 hu p5
    let p7 := of_not_ne (fun hu => cl10 hu p6 a1)
    let p8 := fun hu => cl351 a5 hu
    let p9 := fun hu => cl435 hu
    let p10 := of_not_ne (fun hu => cl106 hu p8 p9)
    let p11 := fun hu => cl359 hu p10
    let p12 := fun hu => cl285 hu a5
    let p13 := fun hu => cl348 a5 hu
    let p14 := fun hu => cl204 a0 hu
    let p15 := of_not_ne (fun hu => cl483 p11 p12 a3 p13 p14 p6 hu a2 a4)
    cl200 p7 p15
  have cl605 : col 21 ≠ 0 → col 1 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl601 hu a2)
    let p1 := fun hu => cl327 hu p0
    let p2 := fun hu => cl571 hu a2
    let p3 := of_not_ne (fun hu => cl86 a0 p2 hu)
    let p4 := fun hu => cl184 hu p3
    let p5 := of_not_ne (fun hu => cl6 hu a1 p4)
    let p6 := fun hu => cl179 p5 hu
    let p7 := fun hu => cl602 hu p6 a0 a2
    let p8 := of_not_ne (fun hu => cl66 hu p1 p7)
    let p9 := fun hu => cl332 p8 hu
    let p10 := of_not_ne (fun hu => cl603 hu p6 a0 a2)
    let p11 := fun hu => cl199 hu p10
    let p12 := fun hu => cl208 hu p3
    let p13 := fun hu => cl604 hu p11 p6 p12 p4 p0
    let p14 := of_not_ne (fun hu => cl14 hu p13 p12)
    let p15 := fun hu => cl212 p14 hu
    let p16 := fun hu => cl545 hu
    let p17 := of_not_ne (fun hu => cl166 p15 hu p16)
    let p18 := fun hu => cl408 hu p17
    let p19 := fun hu => cl555 hu p14 a1 a2
    let p20 := fun hu => cl348 p0 hu
    let p21 := of_not_ne (fun hu => cl102 p19 p20 hu)
    let p22 := fun hu => cl376 p21 hu
    cl146 p9 p18 p22
  have cl606 : col 1 ≠ 1 → col 10 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl601 hu a1)
    let p1 := fun hu => cl348 p0 hu
    let p2 := fun hu => cl327 hu p0
    let p3 := of_not_ne (fun hu => cl605 hu a0 a1)
    let p4 := fun hu => cl182 hu p3
    let p5 := of_not_ne (fun hu => cl6 p4 a0 hu)
    let p6 := fun hu => cl190 p5 hu
    let p7 := fun hu => cl560 hu p0 p6 a1
    let p8 := of_not_ne (fun hu => cl66 hu p2 p7)
    let p9 := fun hu => cl332 p8 hu
    let p10 := fun hu => cl356 p3 hu
    let p11 := fun hu => cl571 hu a1
    let p12 := of_not_ne (fun hu => cl442 a1 hu p10 p11)
    let p13 := fun hu => cl244 hu p12
    let p14 := fun hu => cl270 a1 hu
    let p15 := fun hu => cl561 hu p9 p13 p14
    let p16 := of_not_ne (fun hu => cl102 hu p1 p15)
    let p17 := fun hu => cl574 hu a1
    let p18 := fun hu => cl351 p0 hu
    let p19 := fun hu => cl435 hu
    let p20 := of_not_ne (fun hu => cl106 hu p18 p19)
    let p21 := fun hu => cl377 p20 hu
    let p22 := fun hu => cl279 a1 hu
    let p23 := fun hu => cl562 hu p17 p21 p6 a0 p22
    let p24 := fun hu => cl432 hu
    let p25 := of_not_ne (fun hu => cl34 hu p23 p24)
    let p26 := fun hu => cl257 p25 hu
    let p27 := fun hu => cl545 hu
    let p28 := of_not_ne (fun hu => cl166 p26 hu p27)
    let p29 := fun hu => cl547 hu p16 p28 a1
    let p30 := fun hu => cl399 hu p28
    let p31 := of_not_ne (fun hu => cl126 p17 p30 hu)
    let p32 := fun hu => cl397 p31 hu
    let p33 := fun hu => cl199 hu p31
    cl568 p29 p32 p22 p33 p17 p6 a0
  have cl607 : col 41 = 1 → col 31 = 2 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl601 hu a2)
    let p1 := fun hu => cl348 p0 hu
    let p2 := fun hu => cl327 hu p0
    let p3 := fun hu => cl331 hu a1
    let p4 := of_not_ne (fun hu => cl66 hu p2 p3)
    let p5 := fun hu => cl332 p4 hu
    let p6 := fun hu => cl408 hu a0
    let p7 := of_not_ne (fun hu => cl146 p5 p6 hu)
    let p8 := fun hu => cl376 hu p7
    let p9 := of_not_ne (fun hu => cl102 hu p1 p8)
    let p10 := fun hu => cl547 hu p9 a0 a2
    let p11 := of_not_ne (fun hu => cl606 hu a2)
    let p12 := fun hu => cl45 a2 hu
    let p13 := fun hu => cl213 hu a0
    let p14 := fun hu => cl258 hu a0
    let p15 := fun hu => cl432 hu
    let p16 := of_not_ne (fun hu => cl34 hu p14 p15)
    let p17 := fun hu => cl254 p16 hu
    let p18 := fun hu => cl189 p11 hu
    let p19 := of_not_ne (fun hu => cl162 p17 p18 hu)
    let p20 := fun hu => cl211 hu p19
    let p21 := of_not_ne (fun hu => cl14 hu p13 p20)
    let p22 := fun hu => cl203 p21 hu
    let p23 := fun hu => cl250 hu p7
    let p24 := of_not_ne (fun hu => cl30 p22 hu p23)
    let p25 := of_not_ne (fun hu => cl513 p11 p12 hu p24 p20)
    let p26 := fun hu => cl394 hu p25
    let p27 := fun hu => cl191 hu p16
    let p28 := fun hu => cl199 hu a1
    let p29 := of_not_ne (fun hu => cl10 p27 hu p28)
    let p30 := fun hu => cl201 p29 hu
    let p31 := of_not_ne (fun hu => cl453 p10 hu p26 p27 p30)
    let p32 := fun hu => cl279 a2 hu
    let p33 := fun hu => cl406 p25 hu
    let p34 := of_not_ne (fun hu => cl142 hu p32 p33)
    cl317 p31 p34
  have cl608 : col 3 ≠ 2 → col 31 = 2 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl601 hu a2)
    let p1 := fun hu => cl285 hu p0
    let p2 := fun hu => cl351 p0 hu
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl106 hu p2 p3)
    let p5 := fun hu => cl359 hu p4
    let p6 := fun hu => cl607 hu a1 a2
    let p7 := fun hu => cl400 a1 hu
    let p8 := of_not_ne (fun hu => cl166 hu p6 p7)
    let p9 := fun hu => cl257 hu p8
    let p10 := fun hu => cl432 hu
    let p11 := of_not_ne (fun hu => cl34 p9 hu p10)
    let p12 := fun hu => cl192 hu p11
    let p13 := fun hu => cl199 hu a1
    let p14 := of_not_ne (fun hu => cl10 hu p12 p13)
    let p15 := fun hu => cl194 p14 hu
    let p16 := fun hu => cl434 hu
    let p17 := of_not_ne (fun hu => cl54 p15 hu p16)
    let p18 := fun hu => cl309 p17 hu
    let p19 := of_not_ne (fun hu => cl90 p5 p18 hu)
    let p20 := fun hu => cl289 hu p19
    let p21 := of_not_ne (fun hu => cl46 hu p1 p20)
    let p22 := fun hu => cl281 p21 hu
    let p23 := fun hu => cl267 a2 hu
    let p24 := of_not_ne (fun hu => cl70 p22 p23 hu)
    let p25 := fun hu => cl212 hu p8
    let p26 := of_not_ne (fun hu => cl14 p25 hu a0)
    let p27 := of_not_ne (fun hu => cl606 hu a2)
    let p28 := fun hu => cl9 p27 hu
    let p29 := of_not_ne (fun hu => cl604 p26 p13 hu a0 p28 p0)
    let p30 := fun hu => cl230 p29 hu
    let p31 := fun hu => cl397 a1 hu
    let p32 := of_not_ne (fun hu => cl150 p30 hu p31)
    let p33 := fun hu => cl402 hu p32
    let p34 := of_not_ne (fun hu => cl587 p14 hu p33)
    let p35 := fun hu => cl311 hu p34
    let p36 := fun hu => cl200 p14 hu
    let p37 := of_not_ne (fun hu => cl134 p36 p33 hu)
    let p38 := fun hu => cl391 hu p37
    let p39 := fun hu => cl204 p26 hu
    let p40 := of_not_ne (fun hu => cl464 a2 p35 p38 hu p39 p28 a0)
    let p41 := fun hu => cl371 hu p40
    let p42 := fun hu => cl348 p0 hu
    let p43 := of_not_ne (fun hu => cl102 p41 p42 hu)
    cl340 p24 p43
  have cl609 : col 33 = 1 → col 30 ≠ 0 → col 37 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl402 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu p0 a2)
    let p2 := fun hu => cl230 hu p1
    let p3 := fun hu => cl390 hu a0
    let p4 := of_not_ne (fun hu => cl122 a1 p3 hu)
    let p5 := fun hu => cl229 hu p4
    cl22 p2 a3 p5
  have cl610 : col 31 = 2 → col 10 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl607 hu a0 a1
    let p1 := fun hu => cl400 a0 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl257 hu p2
    let p4 := fun hu => cl432 hu
    let p5 := of_not_ne (fun hu => cl34 p3 hu p4)
    let p6 := fun hu => cl192 hu p5
    let p7 := fun hu => cl199 hu a0
    let p8 := of_not_ne (fun hu => cl10 hu p6 p7)
    let p9 := of_not_ne (fun hu => cl606 hu a1)
    let p10 := fun hu => cl186 p9 hu
    let p11 := fun hu => cl571 hu a1
    let p12 := of_not_ne (fun hu => cl608 hu a0 a1)
    let p13 := fun hu => cl208 p12 hu
    let p14 := of_not_ne (fun hu => cl86 hu p11 p13)
    let p15 := fun hu => cl356 p14 hu
    let p16 := fun hu => cl276 a1 hu
    let p17 := of_not_ne (fun hu => cl118 p15 p16 hu)
    let p18 := fun hu => cl388 p17 hu
    let p19 := of_not_ne (fun hu => cl138 hu p10 p18)
    let p20 := fun hu => cl392 hu p19
    let p21 := fun hu => cl397 a0 hu
    let p22 := fun hu => cl180 p9 hu
    let p23 := fun hu => cl609 hu p20 p21 p22
    let p24 := of_not_ne (fun hu => cl587 p8 hu p23)
    let p25 := fun hu => cl311 hu p24
    let p26 := fun hu => cl200 p8 hu
    let p27 := of_not_ne (fun hu => cl134 p26 p23 hu)
    let p28 := fun hu => cl391 hu p27
    let p29 := of_not_ne (fun hu => cl122 p20 hu p28)
    let p30 := fun hu => cl315 hu p29
    let p31 := fun hu => cl404 p19 hu
    let p32 := fun hu => cl279 a1 hu
    let p33 := of_not_ne (fun hu => cl142 p31 p32 hu)
    let p34 := fun hu => cl319 hu p33
    cl58 p25 p30 p34
  have cl611 : col 37 = 0 → col 33 ≠ 1 → col 10 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl401 hu a0
    let p1 := of_not_ne (fun hu => cl134 p0 a1 hu)
    let p2 := fun hu => cl151 a0 hu
    let p3 := fun hu => cl610 hu a2
    let p4 := of_not_ne (fun hu => cl521 p1 hu p2 p3)
    let p5 := of_not_ne (fun hu => cl587 p4 hu a1)
    let p6 := fun hu => cl311 hu p5
    let p7 := of_not_ne (fun hu => cl606 hu a2)
    let p8 := fun hu => cl186 p7 hu
    let p9 := fun hu => cl230 hu a0
    let p10 := of_not_ne (fun hu => cl603 p3 p9 hu a2)
    let p11 := fun hu => cl356 p10 hu
    let p12 := fun hu => cl276 a2 hu
    let p13 := of_not_ne (fun hu => cl118 p11 p12 hu)
    let p14 := fun hu => cl388 p13 hu
    let p15 := of_not_ne (fun hu => cl138 hu p8 p14)
    let p16 := fun hu => cl392 hu p15
    let p17 := fun hu => cl391 hu p1
    let p18 := of_not_ne (fun hu => cl122 p16 hu p17)
    let p19 := fun hu => cl315 hu p18
    let p20 := fun hu => cl404 p15 hu
    let p21 := fun hu => cl279 a2 hu
    let p22 := of_not_ne (fun hu => cl142 p20 p21 hu)
    let p23 := fun hu => cl319 hu p22
    cl58 p6 p19 p23
  have cl612 : col 37 = 2 → col 10 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl606 hu a1)
    let p1 := fun hu => cl180 p0 hu
    let p2 := fun hu => cl232 hu a0
    let p3 := of_not_ne (fun hu => cl22 hu p1 p2)
    let p4 := fun hu => cl224 p3 hu
    let p5 := fun hu => cl433 hu
    let p6 := of_not_ne (fun hu => cl50 p4 hu p5)
    let p7 := of_not_ne (fun hu => cl601 hu a1)
    let p8 := fun hu => cl351 p7 hu
    let p9 := fun hu => cl435 hu
    let p10 := of_not_ne (fun hu => cl106 hu p8 p9)
    let p11 := fun hu => cl377 p10 hu
    let p12 := fun hu => cl412 a0 hu
    let p13 := of_not_ne (fun hu => cl154 p11 hu p12)
    cl297 p6 p13
  have cl613 : col 10 = 1 → False := fun a0 =>
    let p0 := fun hu => cl574 hu a0
    let p1 := fun hu => cl610 hu a0
    let p2 := of_not_ne (fun hu => cl126 p0 hu p1)
    let p3 := fun hu => cl396 p2 hu
    let p4 := fun hu => cl612 hu a0
    let p5 := of_not_ne (fun hu => cl150 hu p3 p4)
    let p6 := of_not_ne (fun hu => cl611 p5 hu a0)
    let p7 := of_not_ne (fun hu => cl606 hu a0)
    let p8 := fun hu => cl180 p7 hu
    let p9 := of_not_ne (fun hu => cl609 p6 hu p4 p8)
    let p10 := fun hu => cl392 p9 hu
    let p11 := fun hu => cl186 p7 hu
    let p12 := fun hu => cl230 hu p5
    let p13 := of_not_ne (fun hu => cl603 p1 p12 hu a0)
    let p14 := fun hu => cl356 p13 hu
    let p15 := fun hu => cl276 a0 hu
    let p16 := of_not_ne (fun hu => cl118 p14 p15 hu)
    let p17 := fun hu => cl388 p16 hu
    cl138 p10 p11 p17
  have cl614 : col 10 = 2 → col 7 ≠ 1 → col 3 ≠ 2 → col 36 ≠ 0 → col 2 ≠ 1 → col 31 ≠ 2 → col 19 ≠ 0 → col 38 ≠ 2 → col 33 ≠ 0 → col 5 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl22 a9 a10 hu)
    let p1 := fun hu => cl181 hu p0
    let p2 := fun hu => cl517 hu a10 a0 a7 p1 a5
    let p3 := of_not_ne (fun hu => cl78 a6 p2 hu)
    let p4 := of_not_ne (fun hu => cl474 p3 hu a1 a4 a8 a9 p1 a2)
    let p5 := fun hu => cl372 p4 hu
    let p6 := fun hu => cl271 a0 hu
    let p7 := of_not_ne (fun hu => cl110 hu p5 p6)
    let p8 := fun hu => cl245 hu p7
    let p9 := fun hu => cl375 p4 hu
    let p10 := of_not_ne (fun hu => cl146 a3 p9 hu)
    let p11 := fun hu => cl250 hu p10
    cl30 p8 a1 p11
  have cl615 : col 11 = 2 → col 7 ≠ 1 → col 3 ≠ 2 → col 2 ≠ 1 → col 22 ≠ 0 → col 33 ≠ 0 → col 1 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl449 a0 a4 hu)
    let p1 := fun hu => cl49 hu a0
    let p2 := of_not_ne (fun hu => cl483 a4 p1 a2 hu a1 a3 a5 a7 a6)
    cl348 p0 p2
  have cl616 : col 31 ≠ 2 → col 38 ≠ 2 → col 37 = 0 → col 5 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl613 hu
    let p1 := fun hu => cl395 hu a2
    let p2 := of_not_ne (fun hu => cl126 p1 hu a0)
    let p3 := fun hu => cl399 p2 hu
    let p4 := of_not_ne (fun hu => cl22 a3 a4 hu)
    let p5 := fun hu => cl181 hu p4
    let p6 := fun hu => cl524 p5 hu
    let p7 := of_not_ne (fun hu => cl166 hu p3 p6)
    let p8 := fun hu => cl212 hu p7
    let p9 := fun hu => cl410 a2 hu
    let p10 := of_not_ne (fun hu => cl154 p9 hu a1)
    let p11 := fun hu => cl297 hu p10
    let p12 := fun hu => cl226 p4 hu
    let p13 := of_not_ne (fun hu => cl50 hu p11 p12)
    let p14 := fun hu => cl299 p13 hu
    let p15 := fun hu => cl257 hu p7
    let p16 := fun hu => cl432 hu
    let p17 := of_not_ne (fun hu => cl34 p15 hu p16)
    let p18 := fun hu => cl255 p17 hu
    let p19 := of_not_ne (fun hu => cl162 p14 p18 hu)
    let p20 := fun hu => cl211 hu p19
    let p21 := of_not_ne (fun hu => cl14 p8 hu p20)
    let p22 := fun hu => cl204 p21 hu
    let p23 := fun hu => cl407 hu p7
    let p24 := fun hu => cl198 hu p2
    let p25 := fun hu => cl378 hu p10
    let p26 := fun hu => cl435 hu
    let p27 := of_not_ne (fun hu => cl106 hu p25 p26)
    let p28 := fun hu => cl350 hu p27
    let p29 := fun hu => cl401 hu a2
    let p30 := fun hu => cl614 hu p22 p20 p23 p24 a0 p28 a1 p29 a3 a4
    let p31 := of_not_ne (fun hu => cl42 hu p0 p30)
    let p32 := fun hu => cl269 p31 hu
    let p33 := fun hu => cl266 p31 hu
    let p34 := fun hu => cl359 hu p27
    let p35 := fun hu => cl615 hu p22 p20 p24 p34 p29 p5 a3
    let p36 := fun hu => cl465 hu p32 p33 p35 p22 p24 p5 p20
    let p37 := of_not_ne (fun hu => cl134 p29 hu p36)
    let p38 := fun hu => cl390 hu p37
    let p39 := fun hu => cl324 hu p37
    cl469 p31 p38 p39 p35 p22 a3 p5 p20
  have cl617 : col 2 ≠ 1 → col 3 ≠ 2 → col 36 ≠ 0 → col 2 ≠ 2 → col 22 ≠ 0 → col 19 ≠ 0 → col 33 ≠ 0 → col 1 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl613 hu
    let p1 := of_not_ne (fun hu => cl10 hu a0 a3)
    let p2 := fun hu => cl191 p1 hu
    let p3 := fun hu => cl432 hu
    let p4 := of_not_ne (fun hu => cl34 p2 hu p3)
    let p5 := fun hu => cl258 p4 hu
    let p6 := fun hu => cl524 a7 hu
    let p7 := of_not_ne (fun hu => cl166 hu p5 p6)
    let p8 := fun hu => cl212 hu p7
    let p9 := of_not_ne (fun hu => cl14 p8 hu a1)
    let p10 := fun hu => cl204 p9 hu
    let p11 := fun hu => cl604 p9 a3 a8 a1 a7 hu
    let p12 := of_not_ne (fun hu => cl78 a5 p11 hu)
    let p13 := of_not_ne (fun hu => cl474 p12 hu p10 a0 a6 a8 a7 a1)
    let p14 := fun hu => cl375 p13 hu
    let p15 := of_not_ne (fun hu => cl146 a2 p14 hu)
    let p16 := fun hu => cl250 hu p15
    let p17 := of_not_ne (fun hu => cl30 hu p10 p16)
    let p18 := fun hu => cl245 p17 hu
    let p19 := fun hu => cl372 p13 hu
    let p20 := of_not_ne (fun hu => cl110 p18 p19 hu)
    let p21 := fun hu => cl271 hu p20
    let p22 := of_not_ne (fun hu => cl42 hu p0 p21)
    let p23 := fun hu => cl194 p1 hu
    let p24 := fun hu => cl434 hu
    let p25 := of_not_ne (fun hu => cl54 p23 hu p24)
    let p26 := fun hu => cl303 p25 hu
    let p27 := fun hu => cl309 p25 hu
    let p28 := of_not_ne (fun hu => cl90 a4 p27 hu)
    let p29 := fun hu => cl289 hu p28
    let p30 := of_not_ne (fun hu => cl469 p22 hu p26 p29 p10 a8 a7 a1)
    let p31 := fun hu => cl266 p22 hu
    let p32 := fun hu => cl465 hu p18 p31 p29 p10 a0 a7 a1
    let p33 := of_not_ne (fun hu => cl134 a6 hu p32)
    cl390 p30 p33
  have cl618 : col 10 = 0 → col 7 = 1 → col 33 ≠ 1 → col 2 ≠ 0 → col 3 ≠ 2 → col 1 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl275 a0 hu
    let p1 := fun hu => cl44 a0 hu
    let p2 := of_not_ne (fun hu => cl438 a1 hu p0 p1 a4)
    let p3 := fun hu => cl183 hu p2
    let p4 := of_not_ne (fun hu => cl6 hu p3 a5)
    let p5 := fun hu => cl357 p2 hu
    let p6 := of_not_ne (fun hu => cl118 p0 p5 hu)
    let p7 := fun hu => cl388 p6 hu
    let p8 := of_not_ne (fun hu => cl441 p4 hu p7 a6)
    let p9 := of_not_ne (fun hu => cl436 p8 hu a3 a2)
    let p10 := fun hu => cl278 a0 hu
    let p11 := fun hu => cl185 p4 hu
    let p12 := of_not_ne (fun hu => cl138 p11 hu p7)
    let p13 := fun hu => cl405 p12 hu
    let p14 := of_not_ne (fun hu => cl142 p10 p13 hu)
    cl319 p9 p14
  have cl619 : col 3 ≠ 2 → col 36 ≠ 0 → col 2 ≠ 2 → col 22 ≠ 0 → col 19 ≠ 0 → col 33 ≠ 0 → col 5 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl22 a6 a7 hu)
    let p1 := fun hu => cl181 hu p0
    let p2 := of_not_ne (fun hu => cl617 hu a0 a1 a2 a3 a4 a5 p1 a6)
    let p3 := fun hu => cl192 p2 hu
    let p4 := fun hu => cl432 hu
    let p5 := of_not_ne (fun hu => cl34 hu p3 p4)
    let p6 := fun hu => cl257 p5 hu
    let p7 := fun hu => cl524 p1 hu
    let p8 := of_not_ne (fun hu => cl166 p6 hu p7)
    let p9 := fun hu => cl213 hu p8
    let p10 := of_not_ne (fun hu => cl14 hu p9 a0)
    let p11 := fun hu => cl203 p10 hu
    let p12 := fun hu => cl408 hu p8
    let p13 := of_not_ne (fun hu => cl146 a1 p12 hu)
    let p14 := fun hu => cl250 hu p13
    let p15 := of_not_ne (fun hu => cl30 p11 hu p14)
    let p16 := fun hu => cl201 p2 hu
    let p17 := fun hu => cl11 hu p2
    let p18 := fun hu => cl618 hu p15 p16 p17 a0 p1 a7
    let p19 := fun hu => cl613 hu
    let p20 := of_not_ne (fun hu => cl42 p18 p19 hu)
    let p21 := fun hu => cl229 p0 hu
    let p22 := fun hu => cl246 p15 hu
    let p23 := fun hu => cl271 p20 hu
    let p24 := of_not_ne (fun hu => cl110 hu p22 p23)
    let p25 := fun hu => cl371 hu p24
    let p26 := of_not_ne (fun hu => cl458 p20 p19 p21 p25 hu p17 p16)
    let p27 := fun hu => cl376 hu p13
    let p28 := of_not_ne (fun hu => cl102 p25 hu p27)
    cl348 p26 p28
  have cl620 : col 10 = 2 → col 27 ≠ 1 → col 25 ≠ 2 → col 33 ≠ 1 → col 2 ≠ 0 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl45 hu a0
    let p1 := fun hu => cl271 a0 hu
    let p2 := of_not_ne (fun hu => cl110 hu a1 p1)
    let p3 := fun hu => cl371 hu p2
    let p4 := of_not_ne (fun hu => cl458 a0 p0 a5 p3 hu a4 a3)
    let p5 := of_not_ne (fun hu => cl102 p3 hu a2)
    cl348 p4 p5
  have cl621 : col 10 = 0 → col 33 ≠ 1 → col 29 ≠ 1 → col 2 ≠ 0 → col 1 = 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl275 a0 hu
    let p1 := of_not_ne (fun hu => cl118 p0 a2 hu)
    let p2 := fun hu => cl388 p1 hu
    let p3 := of_not_ne (fun hu => cl441 a4 hu p2 a5)
    let p4 := of_not_ne (fun hu => cl436 p3 hu a3 a1)
    let p5 := fun hu => cl278 a0 hu
    let p6 := fun hu => cl185 a4 hu
    let p7 := of_not_ne (fun hu => cl138 p6 hu p2)
    let p8 := fun hu => cl405 p7 hu
    let p9 := of_not_ne (fun hu => cl142 p5 p8 hu)
    cl319 p4 p9
  have cl622 : col 38 ≠ 2 → col 37 = 0 → col 5 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl410 a1 hu
    let p1 := of_not_ne (fun hu => cl154 p0 hu a0)
    let p2 := fun hu => cl297 hu p1
    let p3 := of_not_ne (fun hu => cl22 a2 a3 hu)
    let p4 := fun hu => cl226 p3 hu
    let p5 := of_not_ne (fun hu => cl50 hu p2 p4)
    let p6 := fun hu => cl299 p5 hu
    let p7 := fun hu => cl336 hu p1
    let p8 := of_not_ne (fun hu => cl616 hu a0 a1 a2 a3)
    let p9 := fun hu => cl331 hu p8
    let p10 := of_not_ne (fun hu => cl66 hu p7 p9)
    let p11 := fun hu => cl332 p10 hu
    let p12 := fun hu => cl199 hu p8
    let p13 := fun hu => cl378 hu p1
    let p14 := fun hu => cl435 hu
    let p15 := of_not_ne (fun hu => cl106 hu p13 p14)
    let p16 := fun hu => cl359 hu p15
    let p17 := fun hu => cl326 p10 hu
    let p18 := fun hu => cl401 hu a1
    let p19 := of_not_ne (fun hu => cl619 hu p11 p12 p16 p17 p18 a2 a3)
    let p20 := fun hu => cl211 p19 hu
    let p21 := of_not_ne (fun hu => cl162 p6 hu p20)
    let p22 := fun hu => cl189 hu p21
    let p23 := fun hu => cl181 hu p3
    let p24 := of_not_ne (fun hu => cl6 hu p22 p23)
    let p25 := fun hu => cl182 p24 hu
    let p26 := fun hu => cl208 p19 hu
    let p27 := of_not_ne (fun hu => cl86 p25 hu p26)
    let p28 := fun hu => cl264 hu p27
    let p29 := fun hu => cl255 hu p21
    let p30 := fun hu => cl432 hu
    let p31 := of_not_ne (fun hu => cl34 hu p29 p30)
    let p32 := fun hu => cl191 hu p31
    let p33 := of_not_ne (fun hu => cl10 p32 hu p12)
    let p34 := fun hu => cl201 p33 hu
    let p35 := fun hu => cl357 p27 hu
    let p36 := fun hu => cl621 hu p34 p35 p32 p24 a3
    let p37 := fun hu => cl613 hu
    let p38 := of_not_ne (fun hu => cl42 p36 p37 hu)
    let p39 := fun hu => cl262 hu p38
    let p40 := of_not_ne (fun hu => cl38 hu p28 p39)
    let p41 := fun hu => cl242 hu p40
    let p42 := fun hu => cl257 p31 hu
    let p43 := fun hu => cl524 p23 hu
    let p44 := of_not_ne (fun hu => cl166 p42 hu p43)
    let p45 := fun hu => cl408 hu p44
    let p46 := of_not_ne (fun hu => cl146 p11 p45 hu)
    let p47 := fun hu => cl376 hu p46
    let p48 := fun hu => cl229 p3 hu
    let p49 := of_not_ne (fun hu => cl620 p38 hu p47 p34 p32 p48)
    let p50 := fun hu => cl246 hu p49
    let p51 := fun hu => cl205 p19 hu
    cl30 p41 p50 p51
  have cl623 : col 7 = 2 → col 7 ≠ 0 → col 2 = 1 → col 16 ≠ 2 → col 1 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl192 a2 hu
    let p1 := fun hu => cl432 hu
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl257 p2 hu
    let p4 := fun hu => cl524 a4 hu
    let p5 := of_not_ne (fun hu => cl166 p3 hu p4)
    let p6 := fun hu => cl408 hu p5
    let p7 := fun hu => cl250 a0 hu
    let p8 := of_not_ne (fun hu => cl146 hu p6 p7)
    let p9 := fun hu => cl332 hu p8
    let p10 := of_not_ne (fun hu => cl66 p9 hu a3)
    let p11 := fun hu => cl374 hu p8
    let p12 := fun hu => cl205 hu a0
    let p13 := fun hu => cl11 hu a2
    let p14 := fun hu => cl201 a2 hu
    let p15 := of_not_ne (fun hu => cl459 p11 a1 p12 hu p13 p14 a5 a4)
    cl327 p10 p15
  have cl624 : col 7 ≠ 0 → col 10 = 2 → col 2 = 1 → col 16 ≠ 2 → col 5 = 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl181 hu a4
    let p1 := fun hu => cl623 hu a0 a2 a3 p0 a5
    let p2 := of_not_ne (fun hu => cl30 a0 hu p1)
    let p3 := fun hu => cl246 p2 hu
    let p4 := fun hu => cl201 a2 hu
    let p5 := fun hu => cl11 hu a2
    let p6 := fun hu => cl229 a4 hu
    let p7 := of_not_ne (fun hu => cl620 a1 p3 hu p4 p5 p6)
    let p8 := of_not_ne (fun hu => cl561 p7 hu p1 p3)
    let p9 := fun hu => cl332 hu p8
    let p10 := fun hu => cl45 hu a1
    let p11 := fun hu => cl104 hu p7
    let p12 := of_not_ne (fun hu => cl458 a1 p10 p6 p11 hu p5 p4)
    let p13 := fun hu => cl327 hu p12
    cl66 p9 p13 a3
  have cl625 : col 10 = 2 → col 2 = 1 → col 16 ≠ 2 → col 5 = 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl624 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl242 p0 hu
    let p2 := fun hu => cl262 hu a0
    let p3 := of_not_ne (fun hu => cl38 p1 hu p2)
    let p4 := fun hu => cl264 p3 hu
    let p5 := fun hu => cl203 hu p0
    let p6 := fun hu => cl192 a1 hu
    let p7 := fun hu => cl432 hu
    let p8 := of_not_ne (fun hu => cl34 hu p6 p7)
    let p9 := fun hu => cl257 p8 hu
    let p10 := fun hu => cl181 hu a3
    let p11 := fun hu => cl524 p10 hu
    let p12 := of_not_ne (fun hu => cl166 p9 hu p11)
    let p13 := fun hu => cl213 hu p12
    let p14 := of_not_ne (fun hu => cl14 p5 p13 hu)
    let p15 := fun hu => cl208 p14 hu
    let p16 := of_not_ne (fun hu => cl86 hu p4 p15)
    let p17 := fun hu => cl182 hu p16
    let p18 := fun hu => cl254 p8 hu
    let p19 := fun hu => cl211 p14 hu
    let p20 := of_not_ne (fun hu => cl162 p18 hu p19)
    let p21 := fun hu => cl189 hu p20
    cl6 p17 p21 p10
  have cl626 : col 3 = 2 → col 10 = 0 → col 40 ≠ 0 → col 33 ≠ 1 → col 2 ≠ 0 → col 1 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl211 a0 hu
    let p1 := of_not_ne (fun hu => cl162 a2 hu p0)
    let p2 := fun hu => cl189 hu p1
    let p3 := of_not_ne (fun hu => cl6 hu p2 a5)
    let p4 := fun hu => cl182 p3 hu
    let p5 := fun hu => cl208 a0 hu
    let p6 := of_not_ne (fun hu => cl86 p4 hu p5)
    let p7 := of_not_ne (fun hu => cl621 a1 a3 hu a4 p3 a6)
    cl357 p6 p7
  have cl627 : col 2 = 1 → col 16 ≠ 2 → col 5 = 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl192 a0 hu
    let p1 := fun hu => cl432 hu
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl257 p2 hu
    let p4 := fun hu => cl181 hu a2
    let p5 := fun hu => cl524 p4 hu
    let p6 := of_not_ne (fun hu => cl166 p3 hu p5)
    let p7 := fun hu => cl213 hu p6
    let p8 := fun hu => cl613 hu
    let p9 := fun hu => cl625 hu a0 a1 a2 a3
    let p10 := of_not_ne (fun hu => cl42 hu p8 p9)
    let p11 := fun hu => cl254 p2 hu
    let p12 := fun hu => cl201 a0 hu
    let p13 := fun hu => cl11 hu a0
    let p14 := fun hu => cl626 hu p10 p11 p12 p13 p4 a3
    let p15 := of_not_ne (fun hu => cl14 hu p7 p14)
    let p16 := fun hu => cl203 p15 hu
    let p17 := fun hu => cl618 p10 hu p12 p13 p14 p4 a3
    let p18 := fun hu => cl623 hu p16 a0 a1 p4 a3
    cl30 p16 p17 p18
  have cl628 : col 41 = 1 → col 2 ≠ 1 → col 31 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl258 hu a0
    let p1 := fun hu => cl432 hu
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl191 hu p2
    let p4 := fun hu => cl399 hu a0
    let p5 := of_not_ne (fun hu => cl126 a2 p4 hu)
    let p6 := fun hu => cl199 hu p5
    cl10 p3 a1 p6
  have cl629 : col 2 = 2 → col 3 ≠ 2 → col 10 = 0 → col 2 ≠ 1 → col 16 ≠ 2 → col 33 ≠ 0 → col 31 ≠ 0 → col 1 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl199 a0 hu
    let p1 := of_not_ne (fun hu => cl126 a6 hu p0)
    let p2 := fun hu => cl330 hu p1
    let p3 := of_not_ne (fun hu => cl66 hu p2 a4)
    let p4 := fun hu => cl326 p3 hu
    let p5 := fun hu => cl202 a0 hu
    let p6 := of_not_ne (fun hu => cl134 a5 hu p5)
    let p7 := fun hu => cl390 hu p6
    let p8 := fun hu => cl324 hu p6
    let p9 := fun hu => cl628 hu a3 a6
    let p10 := fun hu => cl524 a7 hu
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl212 hu p11
    let p13 := of_not_ne (fun hu => cl14 p12 hu a1)
    let p14 := fun hu => cl204 p13 hu
    let p15 := of_not_ne (fun hu => cl469 a2 p7 p8 hu p14 a8 a7 a1)
    let p16 := fun hu => cl286 p15 hu
    let p17 := of_not_ne (fun hu => cl78 p4 hu p16)
    let p18 := of_not_ne (fun hu => cl615 p15 p14 a1 a3 hu a5 a7 a8)
    let p19 := fun hu => cl359 p18 hu
    let p20 := fun hu => cl435 hu
    let p21 := of_not_ne (fun hu => cl106 p19 hu p20)
    cl351 p17 p21
  have cl630 : col 11 ≠ 2 → col 15 ≠ 1 → col 7 ≠ 1 → col 3 ≠ 2 → col 10 = 0 → col 2 ≠ 1 → col 33 ≠ 0 → col 1 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl469 a4 hu a1 a0 a2 a8 a7 a3)
    let p1 := fun hu => cl269 a4 hu
    let p2 := fun hu => cl266 a4 hu
    let p3 := fun hu => cl465 hu p1 p2 a0 a2 a5 a7 a3
    let p4 := of_not_ne (fun hu => cl134 a6 hu p3)
    cl390 p0 p4
  have cl631 : col 3 ≠ 2 → col 10 = 0 → col 2 ≠ 1 → col 16 ≠ 2 → col 33 ≠ 0 → col 31 ≠ 0 → col 1 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl628 hu a2 a5
    let p1 := fun hu => cl524 a6 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl407 hu p2
    let p4 := fun hu => cl212 hu p2
    let p5 := of_not_ne (fun hu => cl14 p4 hu a0)
    let p6 := fun hu => cl629 hu a0 a1 a2 a3 a4 a5 a6 a7
    let p7 := fun hu => cl604 p5 p6 a7 a0 a6 hu
    let p8 := of_not_ne (fun hu => cl10 hu a2 p6)
    let p9 := fun hu => cl194 p8 hu
    let p10 := fun hu => cl434 hu
    let p11 := of_not_ne (fun hu => cl54 p9 hu p10)
    let p12 := fun hu => cl303 p11 hu
    let p13 := fun hu => cl204 p5 hu
    let p14 := of_not_ne (fun hu => cl630 hu p12 p13 a0 a1 a2 a4 a6 a7)
    let p15 := fun hu => cl286 p14 hu
    let p16 := of_not_ne (fun hu => cl78 hu p7 p15)
    let p17 := fun hu => cl326 hu p16
    let p18 := of_not_ne (fun hu => cl66 p17 hu a3)
    let p19 := fun hu => cl333 p18 hu
    let p20 := fun hu => cl347 p16 hu
    let p21 := fun hu => cl266 a1 hu
    let p22 := fun hu => cl283 p14 hu
    let p23 := of_not_ne (fun hu => cl70 p21 hu p22)
    let p24 := fun hu => cl339 p23 hu
    let p25 := of_not_ne (fun hu => cl102 p20 p24 hu)
    let p26 := fun hu => cl376 p25 hu
    cl146 p3 p19 p26
  have cl632 : col 19 = 0 → col 25 ≠ 1 → col 36 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl326 hu a0
    let p1 := of_not_ne (fun hu => cl66 p0 hu a3)
    let p2 := fun hu => cl333 p1 hu
    let p3 := fun hu => cl347 a0 hu
    let p4 := of_not_ne (fun hu => cl102 p3 a1 hu)
    let p5 := fun hu => cl376 p4 hu
    cl146 a2 p2 p5
  have cl633 : col 13 = 0 → col 10 = 0 → col 37 = 0 → col 5 ≠ 0 → col 5 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl401 hu a2
    let p1 := fun hu => cl194 hu a0
    let p2 := of_not_ne (fun hu => cl622 hu a2 a3 a4)
    let p3 := fun hu => cl337 hu p2
    let p4 := of_not_ne (fun hu => cl22 a3 a4 hu)
    let p5 := fun hu => cl627 hu p3 p4 a4
    let p6 := of_not_ne (fun hu => cl10 p1 p5 hu)
    let p7 := fun hu => cl202 p6 hu
    let p8 := of_not_ne (fun hu => cl134 p0 hu p7)
    let p9 := of_not_ne (fun hu => cl609 p8 hu a5 a4)
    let p10 := fun hu => cl392 p9 hu
    let p11 := fun hu => cl395 hu a2
    let p12 := fun hu => cl628 hu p5 p11
    let p13 := fun hu => cl181 hu p4
    let p14 := fun hu => cl524 p13 hu
    let p15 := of_not_ne (fun hu => cl166 hu p12 p14)
    let p16 := fun hu => cl257 hu p15
    let p17 := fun hu => cl432 hu
    let p18 := of_not_ne (fun hu => cl34 p16 hu p17)
    let p19 := fun hu => cl255 p18 hu
    let p20 := of_not_ne (fun hu => cl631 hu a1 p5 p3 p0 p11 p13 a3)
    let p21 := fun hu => cl211 p20 hu
    let p22 := of_not_ne (fun hu => cl162 hu p19 p21)
    let p23 := fun hu => cl188 hu p22
    let p24 := of_not_ne (fun hu => cl6 p23 hu p13)
    let p25 := fun hu => cl186 p24 hu
    let p26 := of_not_ne (fun hu => cl138 p10 p25 hu)
    let p27 := fun hu => cl278 a1 hu
    let p28 := fun hu => cl314 hu p9
    let p29 := fun hu => cl302 a0 hu
    let p30 := fun hu => cl324 hu p8
    let p31 := of_not_ne (fun hu => cl62 p29 p30 hu)
    let p32 := fun hu => cl313 hu p31
    let p33 := of_not_ne (fun hu => cl58 p28 hu p32)
    let p34 := fun hu => cl318 p33 hu
    let p35 := of_not_ne (fun hu => cl142 p27 p34 hu)
    cl406 p26 p35
  have cl634 : col 2 = 2 → col 10 = 0 → col 37 = 0 → col 5 ≠ 0 → col 5 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl395 hu a2
    let p1 := fun hu => cl199 a0 hu
    let p2 := of_not_ne (fun hu => cl126 p0 hu p1)
    let p3 := fun hu => cl330 hu p2
    let p4 := of_not_ne (fun hu => cl622 hu a2 a3 a4)
    let p5 := fun hu => cl337 hu p4
    let p6 := of_not_ne (fun hu => cl66 hu p3 p5)
    let p7 := fun hu => cl326 p6 hu
    let p8 := fun hu => cl401 hu a2
    let p9 := fun hu => cl202 a0 hu
    let p10 := of_not_ne (fun hu => cl134 p8 hu p9)
    let p11 := fun hu => cl278 a1 hu
    let p12 := of_not_ne (fun hu => cl609 p10 hu a5 a4)
    let p13 := fun hu => cl392 p12 hu
    let p14 := fun hu => cl13 hu a0
    let p15 := fun hu => cl628 hu p14 p0
    let p16 := of_not_ne (fun hu => cl22 a3 a4 hu)
    let p17 := fun hu => cl181 hu p16
    let p18 := fun hu => cl524 p17 hu
    let p19 := of_not_ne (fun hu => cl166 hu p15 p18)
    let p20 := fun hu => cl257 hu p19
    let p21 := fun hu => cl193 a0 hu
    let p22 := of_not_ne (fun hu => cl34 p20 hu p21)
    let p23 := fun hu => cl255 p22 hu
    let p24 := of_not_ne (fun hu => cl631 hu a1 p14 p5 p8 p0 p17 a3)
    let p25 := fun hu => cl211 p24 hu
    let p26 := of_not_ne (fun hu => cl162 hu p23 p25)
    let p27 := fun hu => cl188 hu p26
    let p28 := of_not_ne (fun hu => cl6 p27 hu p17)
    let p29 := fun hu => cl186 p28 hu
    let p30 := of_not_ne (fun hu => cl138 p13 p29 hu)
    let p31 := fun hu => cl406 p30 hu
    let p32 := of_not_ne (fun hu => cl142 p11 hu p31)
    let p33 := fun hu => cl318 hu p32
    let p34 := of_not_ne (fun hu => cl478 p10 p33 hu p31 a3 p17)
    let p35 := fun hu => cl320 p34 hu
    let p36 := fun hu => cl170 hu a1
    let p37 := fun hu => cl314 hu p12
    let p38 := of_not_ne (fun hu => cl58 p37 p33 hu)
    let p39 := fun hu => cl175 hu p38
    let p40 := of_not_ne (fun hu => cl2 p36 hu p39)
    let p41 := fun hu => cl177 p40 hu
    let p42 := of_not_ne (fun hu => cl130 p35 p41 hu)
    let p43 := fun hu => cl272 a1 hu
    let p44 := fun hu => cl633 hu a1 a2 a3 a4 a5
    let p45 := fun hu => cl196 a0 hu
    let p46 := of_not_ne (fun hu => cl54 p44 hu p45)
    let p47 := fun hu => cl309 p46 hu
    let p48 := of_not_ne (fun hu => cl461 p42 p43 p47 hu)
    let p49 := fun hu => cl286 p48 hu
    let p50 := of_not_ne (fun hu => cl78 p7 hu p49)
    let p51 := fun hu => cl364 hu p42
    let p52 := of_not_ne (fun hu => cl90 hu p47 p51)
    let p53 := fun hu => cl359 p52 hu
    let p54 := fun hu => cl435 hu
    let p55 := of_not_ne (fun hu => cl106 p53 hu p54)
    cl351 p50 p55
  have cl635 : col 32 = 2 → col 22 ≠ 1 → col 28 ≠ 0 → col 17 ≠ 0 → col 36 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl461 a0 a2 a1 hu)
    let p1 := fun hu => cl283 p0 hu
    let p2 := of_not_ne (fun hu => cl70 a3 hu p1)
    let p3 := fun hu => cl339 p2 hu
    let p4 := fun hu => cl632 hu p3 a4 a5
    let p5 := fun hu => cl364 hu a0
    let p6 := of_not_ne (fun hu => cl90 hu a1 p5)
    let p7 := fun hu => cl359 p6 hu
    let p8 := fun hu => cl435 hu
    let p9 := of_not_ne (fun hu => cl106 p7 hu p8)
    let p10 := fun hu => cl351 hu p9
    let p11 := fun hu => cl286 p0 hu
    cl78 p4 p10 p11
  have cl636 : col 30 = 0 → col 14 ≠ 2 → col 34 ≠ 1 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl314 hu a0
    let p1 := of_not_ne (fun hu => cl58 p0 hu a1)
    let p2 := fun hu => cl318 p1 hu
    let p3 := fun hu => cl392 a0 hu
    let p4 := of_not_ne (fun hu => cl138 p3 a2 hu)
    let p5 := fun hu => cl406 p4 hu
    cl142 a3 p2 p5
  have cl637 : col 14 ≠ 2 → col 2 = 0 → col 34 ≠ 1 → col 35 ≠ 0 → col 30 ≠ 2 → col 5 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl636 hu a0 a2 a3
    let p1 := of_not_ne (fun hu => cl122 p0 hu a4)
    let p2 := fun hu => cl315 hu p1
    let p3 := of_not_ne (fun hu => cl58 hu p2 a0)
    let p4 := fun hu => cl390 p1 hu
    let p5 := of_not_ne (fun hu => cl587 a1 hu p4)
    cl311 p3 p5
  have cl638 : col 10 = 0 → col 37 = 0 → col 5 ≠ 0 → col 5 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl633 hu a0 a1 a2 a3 a4
    let p1 := fun hu => cl434 hu
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl303 p2 hu
    let p4 := fun hu => cl195 hu p2
    let p5 := fun hu => cl634 hu a0 a1 a2 a3 a4
    let p6 := of_not_ne (fun hu => cl10 hu p4 p5)
    let p7 := fun hu => cl191 p6 hu
    let p8 := fun hu => cl432 hu
    let p9 := of_not_ne (fun hu => cl34 p7 hu p8)
    let p10 := fun hu => cl255 p9 hu
    let p11 := of_not_ne (fun hu => cl622 hu a1 a2 a3)
    let p12 := fun hu => cl337 hu p11
    let p13 := fun hu => cl401 hu a1
    let p14 := fun hu => cl395 hu a1
    let p15 := of_not_ne (fun hu => cl22 a2 a3 hu)
    let p16 := fun hu => cl181 hu p15
    let p17 := of_not_ne (fun hu => cl631 hu a0 p4 p12 p13 p14 p16 a2)
    let p18 := fun hu => cl211 p17 hu
    let p19 := of_not_ne (fun hu => cl162 hu p10 p18)
    let p20 := fun hu => cl188 hu p19
    let p21 := of_not_ne (fun hu => cl6 p20 hu p16)
    let p22 := fun hu => cl186 p21 hu
    let p23 := fun hu => cl278 a0 hu
    let p24 := fun hu => cl229 p15 hu
    let p25 := of_not_ne (fun hu => cl637 hu p6 p22 p23 p24 a3 a4)
    let p26 := fun hu => cl313 p25 hu
    let p27 := of_not_ne (fun hu => cl62 hu p3 p26)
    let p28 := fun hu => cl320 p27 hu
    let p29 := fun hu => cl170 hu a0
    let p30 := fun hu => cl175 hu p25
    let p31 := of_not_ne (fun hu => cl2 p29 hu p30)
    let p32 := fun hu => cl177 p31 hu
    let p33 := fun hu => cl309 p2 hu
    let p34 := fun hu => cl272 a0 hu
    let p35 := fun hu => cl266 a0 hu
    let p36 := fun hu => cl628 hu p4 p14
    let p37 := fun hu => cl524 p16 hu
    let p38 := of_not_ne (fun hu => cl166 hu p36 p37)
    let p39 := fun hu => cl407 hu p38
    let p40 := fun hu => cl635 hu p33 p34 p35 p39 p12
    cl130 p28 p32 p40
  have cl639 : col 17 ≠ 0 → col 15 = 0 → col 10 = 2 → col 36 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl268 a2 hu
    let p1 := of_not_ne (fun hu => cl70 a0 hu p0)
    let p2 := fun hu => cl339 p1 hu
    let p3 := fun hu => cl632 hu p2 a3 a4
    let p4 := fun hu => cl542 a1 a2 hu
    let p5 := of_not_ne (fun hu => cl530 a1 a2 a0 hu)
    let p6 := fun hu => cl286 p5 hu
    cl78 p3 p4 p6
  have cl640 : col 7 = 1 → col 21 ≠ 1 → col 9 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl243 a0 hu
    let p1 := of_not_ne (fun hu => cl38 hu p0 a2)
    let p2 := fun hu => cl263 p1 hu
    let p3 := fun hu => cl204 hu a0
    let p4 := of_not_ne (fun hu => cl14 a3 p3 hu)
    let p5 := fun hu => cl208 p4 hu
    cl86 p2 a1 p5
  have cl641 : col 25 ≠ 1 → col 25 ≠ 0 → col 19 ≠ 1 → col 36 ≠ 0 → col 16 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl632 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl102 a1 a0 hu)
    let p2 := fun hu => cl349 hu p1
    cl78 p0 a2 p2
  have cl642 : col 25 = 1 → col 7 ≠ 1 → col 27 ≠ 2 → col 36 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl372 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu p0 a2)
    let p2 := fun hu => cl245 hu p1
    let p3 := fun hu => cl375 a0 hu
    let p4 := of_not_ne (fun hu => cl146 a3 p3 hu)
    let p5 := fun hu => cl250 hu p4
    cl30 p2 a1 p5
  have cl643 : col 19 ≠ 1 → col 25 ≠ 1 → col 10 = 2 → col 36 ≠ 0 → col 2 ≠ 1 → col 16 ≠ 2 → col 33 ≠ 0 → col 1 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl477 hu a2 a4 a6 a8 a7
    let p1 := of_not_ne (fun hu => cl641 a1 hu a0 a3 a5)
    let p2 := fun hu => cl338 hu p1
    let p3 := fun hu => cl632 hu a1 a3 a5
    let p4 := of_not_ne (fun hu => cl78 p3 a0 hu)
    let p5 := fun hu => cl286 hu p4
    let p6 := of_not_ne (fun hu => cl463 a2 hu p0 p2 p5)
    let p7 := fun hu => cl362 hu p6
    let p8 := fun hu => cl268 a2 hu
    let p9 := of_not_ne (fun hu => cl70 p2 hu p8)
    let p10 := fun hu => cl282 hu p9
    cl479 a2 p7 p10 a4 a6 a8 a7
  have cl644 : col 19 = 1 → col 10 = 2 → col 2 ≠ 1 → col 33 ≠ 0 → col 1 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl285 hu a0
    let p1 := of_not_ne (fun hu => cl479 a1 hu p0 a2 a3 a5 a4)
    let p2 := fun hu => cl351 a0 hu
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl106 hu p2 p3)
    cl359 p1 p4
  have cl645 : col 37 = 0 → col 5 ≠ 0 → col 5 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl638 hu a0 a1 a2 a3
    let p1 := fun hu => cl613 hu
    let p2 := of_not_ne (fun hu => cl42 p0 p1 hu)
    let p3 := of_not_ne (fun hu => cl622 hu a0 a1 a2)
    let p4 := fun hu => cl337 hu p3
    let p5 := of_not_ne (fun hu => cl22 a1 a2 hu)
    let p6 := fun hu => cl627 hu p4 p5 a2
    let p7 := fun hu => cl401 hu a0
    let p8 := fun hu => cl181 hu p5
    let p9 := fun hu => cl644 hu p2 p6 p7 p8 a1
    let p10 := fun hu => cl395 hu a0
    let p11 := fun hu => cl628 hu p6 p10
    let p12 := fun hu => cl524 p8 hu
    let p13 := of_not_ne (fun hu => cl166 hu p11 p12)
    let p14 := fun hu => cl407 hu p13
    let p15 := of_not_ne (fun hu => cl643 p9 hu p2 p14 p6 p4 p7 p8 a1)
    let p16 := fun hu => cl271 p2 hu
    let p17 := of_not_ne (fun hu => cl642 p15 hu p16 p14)
    let p18 := fun hu => cl262 hu p2
    let p19 := fun hu => cl212 hu p13
    let p20 := of_not_ne (fun hu => cl640 p17 hu p18 p19)
    let p21 := fun hu => cl183 hu p20
    let p22 := of_not_ne (fun hu => cl6 hu p21 p8)
    let p23 := fun hu => cl257 hu p13
    let p24 := fun hu => cl432 hu
    let p25 := of_not_ne (fun hu => cl34 p23 hu p24)
    let p26 := fun hu => cl255 p25 hu
    let p27 := fun hu => cl204 hu p17
    let p28 := of_not_ne (fun hu => cl14 p19 p27 hu)
    let p29 := fun hu => cl211 p28 hu
    let p30 := of_not_ne (fun hu => cl162 hu p26 p29)
    cl188 p22 p30
  have cl646 : col 25 = 1 → col 19 ≠ 1 → col 36 ≠ 0 → col 2 ≠ 1 → col 10 = 2 → col 33 ≠ 1 → col 30 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl271 a4 hu
    let p1 := of_not_ne (fun hu => cl642 a0 hu p0 a2)
    let p2 := fun hu => cl262 hu a4
    let p3 := fun hu => cl45 hu a4
    let p4 := fun hu => cl103 hu a0
    let p5 := of_not_ne (fun hu => cl458 a4 p3 a6 p4 a1 hu a5)
    let p6 := fun hu => cl197 p5 hu
    let p7 := fun hu => cl628 hu a3 p6
    let p8 := fun hu => cl524 a7 hu
    let p9 := of_not_ne (fun hu => cl166 hu p7 p8)
    let p10 := fun hu => cl212 hu p9
    let p11 := of_not_ne (fun hu => cl640 p1 hu p2 p10)
    let p12 := fun hu => cl183 hu p11
    let p13 := of_not_ne (fun hu => cl6 hu p12 a7)
    let p14 := fun hu => cl191 p5 hu
    let p15 := fun hu => cl432 hu
    let p16 := of_not_ne (fun hu => cl34 p14 hu p15)
    let p17 := fun hu => cl255 p16 hu
    let p18 := fun hu => cl204 hu p1
    let p19 := of_not_ne (fun hu => cl14 p10 p18 hu)
    let p20 := fun hu => cl211 p19 hu
    let p21 := of_not_ne (fun hu => cl162 hu p17 p20)
    cl188 p13 p21
  have cl647 : col 19 ≠ 1 → col 36 ≠ 0 → col 2 ≠ 1 → col 16 ≠ 2 → col 10 = 2 → col 33 ≠ 1 → col 31 ≠ 1 → col 30 ≠ 2 → col 1 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl646 hu a0 a1 a2 a4 a5 a7 a8
    let p1 := of_not_ne (fun hu => cl641 p0 hu a0 a1 a3)
    let p2 := fun hu => cl104 p1 hu
    let p3 := of_not_ne (fun hu => cl643 a0 p0 a4 a1 a2 a3 hu a8 a9)
    let p4 := fun hu => cl200 hu p3
    let p5 := of_not_ne (fun hu => cl620 a4 hu p2 a5 p4 a7)
    let p6 := fun hu => cl246 hu p5
    let p7 := of_not_ne (fun hu => cl10 p4 a2 hu)
    let p8 := fun hu => cl199 p7 hu
    let p9 := of_not_ne (fun hu => cl126 hu a6 p8)
    let p10 := fun hu => cl329 hu p9
    let p11 := of_not_ne (fun hu => cl66 p10 hu a3)
    let p12 := fun hu => cl333 p11 hu
    let p13 := of_not_ne (fun hu => cl146 a1 p12 hu)
    let p14 := fun hu => cl250 hu p13
    let p15 := of_not_ne (fun hu => cl30 hu p6 p14)
    let p16 := fun hu => cl242 p15 hu
    let p17 := fun hu => cl262 hu a4
    let p18 := of_not_ne (fun hu => cl38 p16 hu p17)
    let p19 := fun hu => cl264 p18 hu
    let p20 := fun hu => cl203 hu p15
    let p21 := fun hu => cl398 p9 hu
    let p22 := fun hu => cl524 a8 hu
    let p23 := of_not_ne (fun hu => cl166 p21 hu p22)
    let p24 := fun hu => cl213 hu p23
    let p25 := of_not_ne (fun hu => cl14 p20 p24 hu)
    let p26 := fun hu => cl208 p25 hu
    let p27 := of_not_ne (fun hu => cl86 hu p19 p26)
    let p28 := fun hu => cl182 hu p27
    let p29 := fun hu => cl258 hu p23
    let p30 := fun hu => cl432 hu
    let p31 := of_not_ne (fun hu => cl34 hu p29 p30)
    let p32 := fun hu => cl254 p31 hu
    let p33 := fun hu => cl211 p25 hu
    let p34 := of_not_ne (fun hu => cl162 p32 hu p33)
    let p35 := fun hu => cl189 hu p34
    cl6 p28 p35 a8
  have cl648 : col 19 = 1 → col 2 ≠ 1 → col 16 ≠ 2 → col 10 = 2 → col 37 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl327 hu a0
    let p1 := of_not_ne (fun hu => cl66 hu p0 a2)
    let p2 := fun hu => cl329 p1 hu
    let p3 := fun hu => cl396 hu a4
    let p4 := fun hu => cl542 hu a3 a0
    let p5 := fun hu => cl402 hu a4
    let p6 := fun hu => cl587 hu p4 p5
    let p7 := of_not_ne (fun hu => cl10 p6 a1 hu)
    let p8 := fun hu => cl199 p7 hu
    cl126 p2 p3 p8
  have cl649 : col 19 ≠ 1 → col 2 ≠ 1 → col 5 ≠ 0 → col 16 ≠ 2 → col 10 = 2 → col 33 ≠ 1 → col 31 ≠ 1 → col 30 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl647 a0 hu a1 a3 a4 a5 a6 a7 a8 a2)
    let p1 := fun hu => cl407 p0 hu
    let p2 := fun hu => cl524 a8 hu
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl45 hu a4
    let p5 := fun hu => cl374 hu p0
    let p6 := of_not_ne (fun hu => cl458 a4 p4 a7 p5 a0 hu a5)
    let p7 := fun hu => cl197 p6 hu
    cl628 p3 a1 p7
  have cl650 : col 16 ≠ 2 → col 10 = 2 → col 37 = 1 → col 5 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl22 a3 a4 hu)
    let p1 := fun hu => cl627 hu a0 p0 a4
    let p2 := fun hu => cl648 hu p1 a0 a1 a2
    let p3 := fun hu => cl402 hu a2
    let p4 := fun hu => cl396 hu a2
    let p5 := fun hu => cl229 p0 hu
    let p6 := fun hu => cl181 hu p0
    cl649 p2 p1 a3 a0 a1 p3 p4 p5 p6
  have cl651 : col 10 = 2 → col 37 = 1 → col 5 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl45 hu a0
    let p1 := of_not_ne (fun hu => cl22 a2 a3 hu)
    let p2 := fun hu => cl229 p1 hu
    let p3 := of_not_ne (fun hu => cl650 hu a0 a1 a2 a3)
    let p4 := fun hu => cl337 p3 hu
    let p5 := fun hu => cl181 hu p1
    let p6 := fun hu => cl331 p3 hu
    let p7 := fun hu => cl517 hu a3 a0 p4 p5 p6
    let p8 := fun hu => cl328 p3 hu
    let p9 := of_not_ne (fun hu => cl78 hu p7 p8)
    let p10 := fun hu => cl347 p9 hu
    let p11 := fun hu => cl396 hu a1
    let p12 := of_not_ne (fun hu => cl126 hu p11 p6)
    let p13 := fun hu => cl197 hu p12
    let p14 := fun hu => cl402 hu a1
    cl458 a0 p0 p2 p10 p7 p13 p14
  have cl652 : col 16 = 2 → col 10 = 0 → col 38 ≠ 1 → col 33 ≠ 1 → col 31 ≠ 1 → col 1 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl337 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu a2 p0)
    let p2 := fun hu => cl334 a0 hu
    let p3 := fun hu => cl496 hu p1 p2
    let p4 := fun hu => cl331 a0 hu
    let p5 := of_not_ne (fun hu => cl126 hu a4 p4)
    let p6 := fun hu => cl398 p5 hu
    let p7 := fun hu => cl524 a5 hu
    let p8 := of_not_ne (fun hu => cl166 p6 hu p7)
    let p9 := fun hu => cl408 hu p8
    let p10 := of_not_ne (fun hu => cl146 hu p9 p2)
    let p11 := fun hu => cl248 hu p10
    let p12 := fun hu => cl377 hu p1
    let p13 := fun hu => cl435 hu
    let p14 := of_not_ne (fun hu => cl106 p12 hu p13)
    let p15 := fun hu => cl351 hu p14
    let p16 := fun hu => cl197 hu p5
    let p17 := of_not_ne (fun hu => cl459 p3 p11 hu p15 p16 a3 a6 a5)
    let p18 := fun hu => cl258 hu p8
    let p19 := fun hu => cl432 hu
    let p20 := of_not_ne (fun hu => cl34 hu p18 p19)
    let p21 := fun hu => cl254 p20 hu
    cl626 p17 a1 p21 a3 p16 a5 a6
  have cl653 : col 31 = 0 → col 19 ≠ 1 → col 16 ≠ 2 → col 10 = 0 → col 33 ≠ 1 → col 1 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl398 a0 hu
    let p1 := fun hu => cl524 a5 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl213 hu p2
    let p4 := fun hu => cl258 hu p2
    let p5 := fun hu => cl432 hu
    let p6 := of_not_ne (fun hu => cl34 hu p4 p5)
    let p7 := fun hu => cl254 p6 hu
    let p8 := fun hu => cl197 hu a0
    let p9 := fun hu => cl626 hu a3 p7 a4 p8 a5 a6
    let p10 := of_not_ne (fun hu => cl14 hu p3 p9)
    let p11 := fun hu => cl203 p10 hu
    let p12 := of_not_ne (fun hu => cl459 hu p11 p9 a1 p8 a4 a6 a5)
    let p13 := fun hu => cl374 p12 hu
    let p14 := fun hu => cl329 hu a0
    let p15 := of_not_ne (fun hu => cl66 p14 hu a2)
    let p16 := fun hu => cl333 p15 hu
    let p17 := fun hu => cl618 a3 hu a4 p8 p9 a5 a6
    let p18 := of_not_ne (fun hu => cl30 p11 p17 hu)
    let p19 := fun hu => cl250 p18 hu
    cl146 p13 p16 p19
  have cl654 : col 31 ≠ 0 → col 5 ≠ 0 → col 5 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl613 hu
    let p1 := fun hu => cl645 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => cl150 p1 hu a3)
    let p3 := fun hu => cl651 hu p2 a1 a2
    let p4 := of_not_ne (fun hu => cl42 hu p0 p3)
    let p5 := fun hu => cl170 hu p4
    let p6 := fun hu => cl396 hu p2
    let p7 := of_not_ne (fun hu => cl126 a0 p6 hu)
    let p8 := fun hu => cl331 hu p7
    let p9 := of_not_ne (fun hu => cl22 a1 a2 hu)
    let p10 := fun hu => cl627 hu p8 p9 a2
    let p11 := fun hu => cl199 hu p7
    let p12 := of_not_ne (fun hu => cl10 hu p10 p11)
    let p13 := fun hu => cl402 hu p2
    let p14 := of_not_ne (fun hu => cl587 p12 hu p13)
    let p15 := fun hu => cl320 p14 hu
    let p16 := fun hu => cl194 p12 hu
    let p17 := fun hu => cl434 hu
    let p18 := of_not_ne (fun hu => cl54 p16 hu p17)
    let p19 := fun hu => cl309 p18 hu
    let p20 := fun hu => cl272 p4 hu
    let p21 := fun hu => cl266 p4 hu
    let p22 := fun hu => cl628 hu p10 a0
    let p23 := fun hu => cl181 hu p9
    let p24 := fun hu => cl524 p23 hu
    let p25 := of_not_ne (fun hu => cl166 hu p22 p24)
    let p26 := fun hu => cl407 hu p25
    let p27 := fun hu => cl635 hu p19 p20 p21 p26 p8
    let p28 := of_not_ne (fun hu => cl130 p15 hu p27)
    let p29 := fun hu => cl177 hu p28
    let p30 := of_not_ne (fun hu => cl2 p5 p29 hu)
    let p31 := fun hu => cl175 p30 hu
    let p32 := fun hu => cl191 p12 hu
    let p33 := fun hu => cl432 hu
    let p34 := of_not_ne (fun hu => cl34 p32 hu p33)
    let p35 := fun hu => cl255 p34 hu
    let p36 := fun hu => cl200 p12 hu
    let p37 := of_not_ne (fun hu => cl631 hu p4 p10 p8 p36 a0 p23 a1)
    let p38 := fun hu => cl211 p37 hu
    let p39 := of_not_ne (fun hu => cl162 hu p35 p38)
    let p40 := fun hu => cl188 hu p39
    let p41 := of_not_ne (fun hu => cl6 p40 hu p23)
    let p42 := fun hu => cl186 p41 hu
    let p43 := fun hu => cl278 p4 hu
    let p44 := fun hu => cl229 p9 hu
    cl637 p31 p12 p42 p43 p44 a2 a3
  have cl655 : col 5 ≠ 0 → col 5 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl654 hu a0 a1 a2)
    let p1 := fun hu => cl329 hu p0
    let p2 := fun hu => cl613 hu
    let p3 := fun hu => cl645 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => cl150 p3 hu a2)
    let p5 := fun hu => cl651 hu p4 a0 a1
    let p6 := of_not_ne (fun hu => cl42 hu p2 p5)
    let p7 := fun hu => cl411 p4 hu
    let p8 := fun hu => cl402 hu p4
    let p9 := fun hu => cl127 p0 hu
    let p10 := of_not_ne (fun hu => cl22 a0 a1 hu)
    let p11 := fun hu => cl181 hu p10
    let p12 := fun hu => cl652 hu p6 p7 p8 p9 p11 a1
    let p13 := of_not_ne (fun hu => cl66 p1 hu p12)
    let p14 := of_not_ne (fun hu => cl653 p0 hu p12 p6 p8 p11 a1)
    cl327 p13 p14
  have cl656 : col 2 ≠ 0 → col 10 = 0 → col 1 ≠ 2 → col 2 ≠ 2 → col 36 ≠ 0 → col 33 ≠ 1 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl10 a0 hu a3)
    let p1 := fun hu => cl192 p0 hu
    let p2 := fun hu => cl432 hu
    let p3 := of_not_ne (fun hu => cl34 hu p1 p2)
    let p4 := fun hu => cl257 p3 hu
    let p5 := fun hu => cl524 a2 hu
    let p6 := of_not_ne (fun hu => cl166 p4 hu p5)
    let p7 := fun hu => cl213 hu p6
    let p8 := fun hu => cl254 p3 hu
    let p9 := fun hu => cl626 hu a1 p8 a5 a0 a2 a6
    let p10 := of_not_ne (fun hu => cl14 hu p7 p9)
    let p11 := fun hu => cl203 p10 hu
    let p12 := fun hu => cl618 a1 hu a5 a0 p9 a2 a6
    let p13 := fun hu => cl408 hu p6
    let p14 := of_not_ne (fun hu => cl146 a4 p13 hu)
    let p15 := fun hu => cl250 hu p14
    cl30 p11 p12 p15
  have cl657 : col 10 = 0 → col 1 ≠ 2 → col 16 = 0 → col 16 ≠ 2 → col 5 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl170 hu a0
    let p1 := fun hu => cl329 a2 hu
    let p2 := of_not_ne (fun hu => cl655 hu a4 a5)
    let p3 := fun hu => cl230 p2 hu
    let p4 := of_not_ne (fun hu => cl150 p3 hu a5)
    let p5 := fun hu => cl396 hu p4
    let p6 := of_not_ne (fun hu => cl126 p1 p5 hu)
    let p7 := fun hu => cl199 hu p6
    let p8 := fun hu => cl332 a2 hu
    let p9 := fun hu => cl227 p2 hu
    let p10 := fun hu => cl609 hu p9 a5 a4
    let p11 := of_not_ne (fun hu => cl656 hu a0 a1 p7 p8 p10 a4)
    let p12 := of_not_ne (fun hu => cl587 p11 hu p10)
    let p13 := fun hu => cl320 p12 hu
    let p14 := fun hu => cl194 p11 hu
    let p15 := fun hu => cl434 hu
    let p16 := of_not_ne (fun hu => cl54 p14 hu p15)
    let p17 := fun hu => cl309 p16 hu
    let p18 := fun hu => cl272 a0 hu
    let p19 := fun hu => cl266 a0 hu
    let p20 := fun hu => cl635 hu p17 p18 p19 p8 a3
    let p21 := of_not_ne (fun hu => cl130 p13 hu p20)
    let p22 := fun hu => cl177 hu p21
    let p23 := fun hu => cl179 hu p2
    let p24 := of_not_ne (fun hu => cl6 p23 hu a1)
    let p25 := fun hu => cl186 p24 hu
    let p26 := fun hu => cl278 a0 hu
    let p27 := fun hu => cl200 p11 hu
    let p28 := of_not_ne (fun hu => cl134 p27 p10 hu)
    let p29 := fun hu => cl391 hu p28
    let p30 := of_not_ne (fun hu => cl637 hu p11 p25 p26 p29 a4 a5)
    let p31 := fun hu => cl175 hu p30
    cl2 p0 p22 p31
  have cl658 : col 10 = 2 → col 19 = 1 → col 16 ≠ 2 → col 40 ≠ 1 → col 37 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl348 a1 hu
    let p1 := fun hu => cl327 hu a1
    let p2 := of_not_ne (fun hu => cl66 hu p1 a2)
    let p3 := fun hu => cl332 p2 hu
    let p4 := of_not_ne (fun hu => cl648 a1 hu a2 a0 a4)
    let p5 := fun hu => cl192 p4 hu
    let p6 := fun hu => cl432 hu
    let p7 := of_not_ne (fun hu => cl34 hu p5 p6)
    let p8 := fun hu => cl257 p7 hu
    let p9 := fun hu => cl543 a0 hu
    let p10 := of_not_ne (fun hu => cl166 p8 hu p9)
    let p11 := fun hu => cl408 hu p10
    let p12 := of_not_ne (fun hu => cl146 p3 p11 hu)
    let p13 := fun hu => cl376 hu p12
    let p14 := of_not_ne (fun hu => cl102 hu p0 p13)
    let p15 := fun hu => cl371 p14 hu
    let p16 := fun hu => cl213 hu p10
    let p17 := fun hu => cl254 p7 hu
    let p18 := of_not_ne (fun hu => cl162 p17 a3 hu)
    let p19 := fun hu => cl211 hu p18
    let p20 := of_not_ne (fun hu => cl14 hu p16 p19)
    let p21 := fun hu => cl203 p20 hu
    let p22 := fun hu => cl250 hu p12
    let p23 := of_not_ne (fun hu => cl30 p21 hu p22)
    let p24 := fun hu => cl246 p23 hu
    let p25 := fun hu => cl271 a0 hu
    cl110 p15 p24 p25
  have cl659 : col 19 = 1 → col 16 ≠ 2 → col 5 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl613 hu
    let p1 := of_not_ne (fun hu => cl655 hu a2 a3)
    let p2 := fun hu => cl224 p1 hu
    let p3 := fun hu => cl433 hu
    let p4 := of_not_ne (fun hu => cl50 p2 hu p3)
    let p5 := fun hu => cl300 p4 hu
    let p6 := fun hu => cl230 p1 hu
    let p7 := of_not_ne (fun hu => cl150 p6 hu a3)
    let p8 := fun hu => cl658 hu a0 a1 p5 p7
    let p9 := of_not_ne (fun hu => cl42 hu p0 p8)
    let p10 := fun hu => cl170 hu p9
    let p11 := fun hu => cl327 hu a0
    let p12 := of_not_ne (fun hu => cl66 hu p11 a1)
    let p13 := of_not_ne (fun hu => cl657 p9 hu p12 a1 a2 a3)
    let p14 := fun hu => cl9 hu p13
    let p15 := of_not_ne (fun hu => cl551 p1 hu p14)
    let p16 := fun hu => cl254 hu p15
    let p17 := fun hu => cl432 hu
    let p18 := of_not_ne (fun hu => cl34 p16 hu p17)
    let p19 := fun hu => cl192 hu p18
    let p20 := fun hu => cl329 p12 hu
    let p21 := fun hu => cl396 hu p7
    let p22 := of_not_ne (fun hu => cl126 p20 p21 hu)
    let p23 := fun hu => cl199 hu p22
    let p24 := of_not_ne (fun hu => cl10 hu p19 p23)
    let p25 := fun hu => cl227 p1 hu
    let p26 := fun hu => cl609 hu p25 a3 a2
    let p27 := of_not_ne (fun hu => cl587 p24 hu p26)
    let p28 := fun hu => cl320 p27 hu
    let p29 := fun hu => cl194 p24 hu
    let p30 := fun hu => cl434 hu
    let p31 := of_not_ne (fun hu => cl54 p29 hu p30)
    let p32 := fun hu => cl309 p31 hu
    let p33 := fun hu => cl272 p9 hu
    let p34 := fun hu => cl266 p9 hu
    let p35 := fun hu => cl332 p12 hu
    let p36 := fun hu => cl635 hu p32 p33 p34 p35 a1
    let p37 := of_not_ne (fun hu => cl130 p28 hu p36)
    let p38 := fun hu => cl177 hu p37
    let p39 := fun hu => cl335 p12 hu
    let p40 := fun hu => cl190 p13 hu
    let p41 := of_not_ne (fun hu => cl562 p18 p20 p39 p40 p14 hu)
    let p42 := fun hu => cl405 hu p41
    let p43 := fun hu => cl278 p9 hu
    let p44 := fun hu => cl200 p24 hu
    let p45 := of_not_ne (fun hu => cl134 p44 p26 hu)
    let p46 := fun hu => cl391 hu p45
    let p47 := of_not_ne (fun hu => cl637 hu p24 p42 p43 p46 a2 a3)
    let p48 := fun hu => cl175 hu p47
    cl2 p10 p38 p48
  have cl660 : col 2 = 0 → col 36 ≠ 0 → col 10 = 0 → col 16 ≠ 2 → col 33 ≠ 1 → col 30 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl170 hu a2
    let p1 := of_not_ne (fun hu => cl587 a0 hu a4)
    let p2 := fun hu => cl320 p1 hu
    let p3 := fun hu => cl194 a0 hu
    let p4 := fun hu => cl434 hu
    let p5 := of_not_ne (fun hu => cl54 p3 hu p4)
    let p6 := fun hu => cl309 p5 hu
    let p7 := fun hu => cl272 a2 hu
    let p8 := fun hu => cl266 a2 hu
    let p9 := fun hu => cl635 hu p6 p7 p8 a1 a3
    let p10 := of_not_ne (fun hu => cl130 p2 hu p9)
    let p11 := fun hu => cl177 hu p10
    let p12 := of_not_ne (fun hu => cl2 p0 p11 hu)
    let p13 := fun hu => cl200 a0 hu
    let p14 := of_not_ne (fun hu => cl134 p13 a4 hu)
    let p15 := fun hu => cl391 hu p14
    let p16 := of_not_ne (fun hu => cl122 a5 hu p15)
    let p17 := fun hu => cl393 p16 hu
    let p18 := fun hu => cl278 a2 hu
    let p19 := fun hu => cl403 p14 hu
    let p20 := fun hu => cl554 hu p19 a5 a4
    let p21 := of_not_ne (fun hu => cl637 hu a0 p17 p18 p15 p20 p19)
    cl175 p12 p21
  have cl661 : col 31 = 0 → col 10 = 0 → col 19 ≠ 1 → col 16 ≠ 2 → col 33 ≠ 1 → col 5 = 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl398 a0 hu
    let p1 := fun hu => cl536 a2 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl258 hu p2
    let p4 := fun hu => cl432 hu
    let p5 := of_not_ne (fun hu => cl34 hu p3 p4)
    let p6 := of_not_ne (fun hu => cl653 a0 a2 a3 a1 a4 hu a6)
    let p7 := fun hu => cl9 hu p6
    let p8 := of_not_ne (fun hu => cl551 a5 hu p7)
    cl254 p5 p8
  have cl662 : col 36 ≠ 0 → col 2 ≠ 2 → col 10 = 0 → col 16 ≠ 2 → col 33 ≠ 1 → col 5 = 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl227 a5 hu
    let p1 := fun hu => cl660 hu a0 a2 a3 a4 p0
    let p2 := of_not_ne (fun hu => cl10 p1 hu a1)
    let p3 := fun hu => cl192 p2 hu
    let p4 := fun hu => cl432 hu
    let p5 := of_not_ne (fun hu => cl34 hu p3 p4)
    let p6 := fun hu => cl254 p5 hu
    let p7 := of_not_ne (fun hu => cl656 p1 a2 hu a1 a0 a4 a6)
    let p8 := fun hu => cl9 hu p7
    cl551 a5 p6 p8
  have cl663 : col 10 = 0 → col 19 ≠ 1 → col 16 ≠ 2 → col 31 ≠ 1 → col 33 ≠ 1 → col 5 = 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl661 hu a0 a1 a2 a4 a5 a6
    let p1 := of_not_ne (fun hu => cl126 p0 a3 hu)
    let p2 := fun hu => cl199 hu p1
    let p3 := of_not_ne (fun hu => cl662 hu p2 a0 a2 a4 a5 a6)
    let p4 := fun hu => cl374 hu p3
    let p5 := fun hu => cl248 hu p3
    let p6 := fun hu => cl407 p3 hu
    let p7 := fun hu => cl536 a1 hu
    let p8 := of_not_ne (fun hu => cl166 p6 hu p7)
    let p9 := fun hu => cl258 hu p8
    let p10 := fun hu => cl432 hu
    let p11 := of_not_ne (fun hu => cl34 hu p9 p10)
    let p12 := fun hu => cl254 p11 hu
    let p13 := fun hu => cl224 a5 hu
    let p14 := fun hu => cl433 hu
    let p15 := of_not_ne (fun hu => cl50 p13 hu p14)
    let p16 := fun hu => cl300 p15 hu
    let p17 := of_not_ne (fun hu => cl162 p12 p16 hu)
    let p18 := fun hu => cl211 hu p17
    let p19 := of_not_ne (fun hu => cl628 p8 hu p0)
    let p20 := fun hu => cl11 hu p19
    let p21 := of_not_ne (fun hu => cl551 a5 p12 hu)
    let p22 := fun hu => cl9 p21 hu
    cl459 p4 p5 p18 a1 p20 a4 a6 p22
  have cl664 : col 8 = 0 → col 3 ≠ 2 → col 1 = 1 → col 35 ≠ 2 → col 27 ≠ 2 → col 19 ≠ 1 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl257 a0 hu
    let p1 := fun hu => cl9 a2 hu
    let p2 := fun hu => cl524 p1 hu
    let p3 := of_not_ne (fun hu => cl166 p0 hu p2)
    let p4 := fun hu => cl213 hu p3
    let p5 := of_not_ne (fun hu => cl14 hu p4 a1)
    let p6 := fun hu => cl203 p5 hu
    let p7 := fun hu => cl191 hu a0
    let p8 := of_not_ne (fun hu => cl457 a2 a3 hu p6 a5 p7 a6 a1)
    let p9 := fun hu => cl371 p8 hu
    let p10 := of_not_ne (fun hu => cl110 p9 hu a4)
    let p11 := fun hu => cl246 hu p10
    let p12 := fun hu => cl374 p8 hu
    let p13 := fun hu => cl408 hu p3
    let p14 := of_not_ne (fun hu => cl146 p12 p13 hu)
    let p15 := fun hu => cl250 hu p14
    cl30 p6 p11 p15
  have cl665 : col 40 ≠ 0 → col 10 = 2 → col 19 ≠ 1 → col 16 ≠ 2 → col 31 ≠ 1 → col 33 ≠ 1 → col 5 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl551 a6 a0 hu)
    let p1 := fun hu => cl189 p0 hu
    let p2 := of_not_ne (fun hu => cl162 a0 p1 hu)
    let p3 := fun hu => cl211 hu p2
    let p4 := fun hu => cl280 a1 hu
    let p5 := fun hu => cl271 a1 hu
    let p6 := fun hu => cl664 hu p3 p0 p4 p5 a2 a5
    let p7 := fun hu => cl432 hu
    let p8 := of_not_ne (fun hu => cl34 p6 hu p7)
    let p9 := fun hu => cl192 hu p8
    let p10 := fun hu => cl258 p8 hu
    let p11 := fun hu => cl536 a2 hu
    let p12 := of_not_ne (fun hu => cl166 hu p10 p11)
    let p13 := fun hu => cl398 hu p12
    let p14 := of_not_ne (fun hu => cl126 p13 a4 hu)
    let p15 := fun hu => cl199 hu p14
    let p16 := of_not_ne (fun hu => cl10 hu p9 p15)
    let p17 := fun hu => cl183 p0 hu
    let p18 := fun hu => cl262 hu a1
    let p19 := fun hu => cl212 hu p12
    let p20 := fun hu => cl640 hu p17 p18 p19
    let p21 := fun hu => cl407 hu p12
    let p22 := fun hu => cl642 hu p20 p5 p21
    let p23 := of_not_ne (fun hu => cl641 p22 hu a2 p21 a3)
    let p24 := fun hu => cl338 hu p23
    let p25 := fun hu => cl632 hu p22 p21 a3
    let p26 := of_not_ne (fun hu => cl78 p25 a2 hu)
    let p27 := fun hu => cl286 hu p26
    let p28 := fun hu => cl530 hu a1 p24 p27
    cl587 p16 p28 a5
  have cl666 : col 16 ≠ 2 → col 5 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl655 hu a1 a2)
    let p1 := fun hu => cl227 p0 hu
    let p2 := fun hu => cl659 hu a0 a1 a2
    let p3 := fun hu => cl230 p0 hu
    let p4 := of_not_ne (fun hu => cl150 p3 hu a2)
    let p5 := fun hu => cl396 hu p4
    let p6 := fun hu => cl609 hu p1 a2 a1
    let p7 := fun hu => cl663 hu p2 a0 p5 p6 p0 a1
    let p8 := fun hu => cl613 hu
    let p9 := of_not_ne (fun hu => cl42 p7 p8 hu)
    let p10 := of_not_ne (fun hu => cl665 hu p9 p2 a0 p5 p6 p0)
    let p11 := fun hu => cl254 hu p10
    let p12 := fun hu => cl432 hu
    let p13 := of_not_ne (fun hu => cl34 p11 hu p12)
    let p14 := fun hu => cl192 hu p13
    let p15 := fun hu => cl258 p13 hu
    let p16 := fun hu => cl545 hu
    let p17 := of_not_ne (fun hu => cl166 hu p15 p16)
    let p18 := fun hu => cl398 hu p17
    let p19 := of_not_ne (fun hu => cl126 p18 p5 hu)
    let p20 := fun hu => cl199 hu p19
    let p21 := of_not_ne (fun hu => cl10 hu p14 p20)
    let p22 := fun hu => cl200 p21 hu
    let p23 := of_not_ne (fun hu => cl134 p22 p6 hu)
    let p24 := fun hu => cl391 hu p23
    let p25 := of_not_ne (fun hu => cl122 p1 hu p24)
    let p26 := fun hu => cl393 p25 hu
    let p27 := of_not_ne (fun hu => cl587 p21 hu p6)
    let p28 := fun hu => cl407 hu p17
    let p29 := of_not_ne (fun hu => cl639 hu p27 p9 p28 a0)
    let p30 := fun hu => cl338 p29 hu
    let p31 := of_not_ne (fun hu => cl641 hu p30 p2 p28 a0)
    let p32 := of_not_ne (fun hu => cl646 p31 p2 p28 p14 p9 p6 p24 hu)
    let p33 := fun hu => cl187 p32 hu
    let p34 := of_not_ne (fun hu => cl138 hu p26 p33)
    let p35 := fun hu => cl386 hu p34
    let p36 := fun hu => cl271 p9 hu
    let p37 := of_not_ne (fun hu => cl642 p31 hu p36 p28)
    let p38 := fun hu => cl262 hu p9
    let p39 := fun hu => cl209 hu p10
    let p40 := of_not_ne (fun hu => cl640 p37 hu p38 p39)
    let p41 := fun hu => cl357 p40 hu
    let p42 := fun hu => cl277 p9 hu
    cl118 p35 p41 p42
  have cl667 : col 5 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl655 hu a0 a1)
    let p1 := fun hu => cl224 p0 hu
    let p2 := fun hu => cl433 hu
    let p3 := of_not_ne (fun hu => cl50 p1 hu p2)
    let p4 := fun hu => cl297 p3 hu
    let p5 := of_not_ne (fun hu => cl666 hu a0 a1)
    let p6 := fun hu => cl337 p5 hu
    let p7 := of_not_ne (fun hu => cl154 hu p4 p6)
    let p8 := fun hu => cl334 p5 hu
    let p9 := fun hu => cl496 hu p7 p8
    let p10 := fun hu => cl230 p0 hu
    let p11 := of_not_ne (fun hu => cl150 p10 hu a1)
    let p12 := fun hu => cl396 hu p11
    let p13 := fun hu => cl331 p5 hu
    let p14 := of_not_ne (fun hu => cl126 hu p12 p13)
    let p15 := fun hu => cl398 p14 hu
    let p16 := fun hu => cl545 hu
    let p17 := of_not_ne (fun hu => cl166 p15 hu p16)
    let p18 := fun hu => cl408 hu p17
    let p19 := of_not_ne (fun hu => cl146 hu p18 p8)
    let p20 := fun hu => cl248 hu p19
    let p21 := fun hu => cl258 hu p17
    let p22 := fun hu => cl432 hu
    let p23 := of_not_ne (fun hu => cl34 hu p21 p22)
    let p24 := fun hu => cl254 p23 hu
    let p25 := fun hu => cl300 p3 hu
    let p26 := of_not_ne (fun hu => cl162 p24 p25 hu)
    let p27 := fun hu => cl211 hu p26
    let p28 := fun hu => cl377 hu p7
    let p29 := fun hu => cl435 hu
    let p30 := of_not_ne (fun hu => cl106 p28 hu p29)
    let p31 := fun hu => cl351 hu p30
    let p32 := fun hu => cl197 hu p14
    let p33 := fun hu => cl227 p0 hu
    let p34 := fun hu => cl609 hu p33 a1 a0
    let p35 := of_not_ne (fun hu => cl551 p0 p24 hu)
    let p36 := fun hu => cl9 p35 hu
    cl459 p9 p20 p27 p31 p32 p34 a0 p36
  have cl668 : col 16 = 2 → col 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl68 hu a0
    let p1 := fun hu => cl69 hu a0
    let p2 := of_not_ne (fun hu => cl667 hu a1)
    let p3 := fun hu => cl225 p2 hu
    let p4 := fun hu => cl433 hu
    let p5 := of_not_ne (fun hu => cl50 hu p3 p4)
    let p6 := fun hu => cl296 p5 hu
    let p7 := of_not_ne (fun hu => cl529 p0 p1 p6 hu)
    let p8 := fun hu => cl351 p7 hu
    let p9 := fun hu => cl435 hu
    let p10 := of_not_ne (fun hu => cl106 hu p8 p9)
    let p11 := fun hu => cl359 hu p10
    let p12 := fun hu => cl285 hu p7
    let p13 := fun hu => cl299 p5 hu
    let p14 := fun hu => cl231 p2 hu
    let p15 := of_not_ne (fun hu => cl150 hu p14 a1)
    let p16 := fun hu => cl395 hu p15
    let p17 := fun hu => cl331 a0 hu
    let p18 := of_not_ne (fun hu => cl126 p16 hu p17)
    let p19 := fun hu => cl399 p18 hu
    let p20 := fun hu => cl545 hu
    let p21 := of_not_ne (fun hu => cl166 hu p19 p20)
    let p22 := fun hu => cl257 hu p21
    let p23 := fun hu => cl432 hu
    let p24 := of_not_ne (fun hu => cl34 p22 hu p23)
    let p25 := fun hu => cl255 p24 hu
    let p26 := of_not_ne (fun hu => cl162 p13 p25 hu)
    let p27 := fun hu => cl211 hu p26
    let p28 := fun hu => cl348 p7 hu
    let p29 := fun hu => cl407 hu p21
    let p30 := fun hu => cl334 a0 hu
    let p31 := of_not_ne (fun hu => cl146 p29 hu p30)
    let p32 := fun hu => cl249 hu p31
    let p33 := fun hu => cl198 hu p18
    let p34 := fun hu => cl401 hu p15
    let p35 := fun hu => cl23 hu p2
    let p36 := fun hu => cl190 hu p26
    cl483 p11 p12 p27 p28 p32 p33 p34 p35 p36
  have cl669 : col 8 = 1 → col 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl258 a0 hu
    let p1 := fun hu => cl545 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl212 hu p2
    let p4 := of_not_ne (fun hu => cl667 hu a1)
    let p5 := fun hu => cl225 p4 hu
    let p6 := fun hu => cl433 hu
    let p7 := of_not_ne (fun hu => cl50 hu p5 p6)
    let p8 := fun hu => cl299 p7 hu
    let p9 := fun hu => cl255 a0 hu
    let p10 := of_not_ne (fun hu => cl162 p8 p9 hu)
    let p11 := fun hu => cl211 hu p10
    let p12 := of_not_ne (fun hu => cl14 p3 hu p11)
    let p13 := fun hu => cl204 p12 hu
    let p14 := fun hu => cl192 hu a0
    let p15 := fun hu => cl668 hu a1
    let p16 := fun hu => cl231 p4 hu
    let p17 := of_not_ne (fun hu => cl150 hu p16 a1)
    let p18 := fun hu => cl401 hu p17
    let p19 := fun hu => cl398 hu p2
    let p20 := fun hu => cl190 hu p10
    let p21 := fun hu => cl23 hu p4
    let p22 := fun hu => cl631 p11 hu p14 p15 p18 p19 p20 p21
    let p23 := fun hu => cl613 hu
    let p24 := of_not_ne (fun hu => cl42 p22 p23 hu)
    let p25 := fun hu => cl271 p24 hu
    let p26 := fun hu => cl407 hu p2
    let p27 := fun hu => cl642 hu p13 p25 p26
    let p28 := of_not_ne (fun hu => cl643 hu p27 p24 p26 p14 p15 p18 p20 p21)
    cl644 p28 p24 p14 p18 p20 p21
  have cl670 : col 3 ≠ 2 → col 36 = 2 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl613 hu
    let p1 := fun hu => cl669 hu a2
    let p2 := fun hu => cl432 hu
    let p3 := of_not_ne (fun hu => cl34 hu p1 p2)
    let p4 := fun hu => cl257 p3 hu
    let p5 := fun hu => cl409 a1 hu
    let p6 := of_not_ne (fun hu => cl166 p4 hu p5)
    let p7 := fun hu => cl213 hu p6
    let p8 := of_not_ne (fun hu => cl14 hu p7 a0)
    let p9 := fun hu => cl203 p8 hu
    let p10 := fun hu => cl250 hu a1
    let p11 := of_not_ne (fun hu => cl30 p9 hu p10)
    let p12 := fun hu => cl246 p11 hu
    let p13 := fun hu => cl376 hu a1
    let p14 := fun hu => cl334 hu a1
    let p15 := of_not_ne (fun hu => cl666 p14 hu a2)
    let p16 := fun hu => cl231 p15 hu
    let p17 := of_not_ne (fun hu => cl150 hu p16 a2)
    let p18 := fun hu => cl395 hu p17
    let p19 := of_not_ne (fun hu => cl628 p6 hu p18)
    let p20 := fun hu => cl201 p19 hu
    let p21 := fun hu => cl191 hu p3
    let p22 := of_not_ne (fun hu => cl554 p15 a2 hu p20)
    let p23 := fun hu => cl124 p22 hu
    let p24 := fun hu => cl620 hu p12 p13 p20 p21 p23
    let p25 := of_not_ne (fun hu => cl42 hu p0 p24)
    let p26 := fun hu => cl275 p25 hu
    let p27 := of_not_ne (fun hu => cl438 p11 hu p26 p24 a0)
    let p28 := fun hu => cl357 p27 hu
    let p29 := of_not_ne (fun hu => cl118 p26 p28 hu)
    let p30 := fun hu => cl392 p22 hu
    let p31 := fun hu => cl278 p25 hu
    let p32 := of_not_ne (fun hu => cl436 p22 hu p21 p20)
    let p33 := fun hu => cl319 p32 hu
    let p34 := of_not_ne (fun hu => cl142 p31 hu p33)
    let p35 := fun hu => cl405 hu p34
    let p36 := of_not_ne (fun hu => cl138 p30 p35 hu)
    cl388 p29 p36
  have cl671 : col 10 = 0 → col 29 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl278 a0 hu
    let p1 := of_not_ne (fun hu => cl667 hu a2)
    let p2 := fun hu => cl669 hu a2
    let p3 := fun hu => cl432 hu
    let p4 := of_not_ne (fun hu => cl34 hu p2 p3)
    let p5 := fun hu => cl257 p4 hu
    let p6 := fun hu => cl544 a0 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl231 p1 hu
    let p9 := of_not_ne (fun hu => cl150 hu p8 a2)
    let p10 := fun hu => cl395 hu p9
    let p11 := of_not_ne (fun hu => cl628 p7 hu p10)
    let p12 := fun hu => cl201 p11 hu
    let p13 := of_not_ne (fun hu => cl554 p1 a2 hu p12)
    let p14 := fun hu => cl392 p13 hu
    let p15 := fun hu => cl275 a0 hu
    let p16 := of_not_ne (fun hu => cl118 p15 a1 hu)
    let p17 := fun hu => cl388 p16 hu
    let p18 := of_not_ne (fun hu => cl138 p14 hu p17)
    let p19 := fun hu => cl405 p18 hu
    let p20 := fun hu => cl191 hu p4
    let p21 := of_not_ne (fun hu => cl436 p13 hu p20 p12)
    let p22 := fun hu => cl319 p21 hu
    cl142 p0 p19 p22
  have cl672 : col 21 = 1 → col 36 = 2 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl334 hu a1
    let p1 := of_not_ne (fun hu => cl666 p0 hu a2)
    let p2 := fun hu => cl669 hu a2
    let p3 := fun hu => cl432 hu
    let p4 := of_not_ne (fun hu => cl34 hu p2 p3)
    let p5 := fun hu => cl257 p4 hu
    let p6 := fun hu => cl409 a1 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl231 p1 hu
    let p9 := of_not_ne (fun hu => cl150 hu p8 a2)
    let p10 := fun hu => cl395 hu p9
    let p11 := of_not_ne (fun hu => cl628 p7 hu p10)
    let p12 := fun hu => cl201 p11 hu
    let p13 := of_not_ne (fun hu => cl554 p1 a2 hu p12)
    let p14 := fun hu => cl357 a0 hu
    let p15 := fun hu => cl671 hu p14 a2
    let p16 := fun hu => cl571 a0 hu
    let p17 := of_not_ne (fun hu => cl42 p15 p16 hu)
    let p18 := fun hu => cl264 hu a0
    let p19 := fun hu => cl262 hu p17
    let p20 := of_not_ne (fun hu => cl38 hu p18 p19)
    let p21 := fun hu => cl242 hu p20
    let p22 := fun hu => cl250 hu a1
    let p23 := of_not_ne (fun hu => cl30 p21 hu p22)
    let p24 := fun hu => cl246 p23 hu
    let p25 := fun hu => cl376 hu a1
    let p26 := fun hu => cl191 hu p4
    let p27 := of_not_ne (fun hu => cl620 p17 p24 p25 p12 p26 hu)
    cl124 p13 p27
  have cl673 : col 21 = 0 → col 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl667 hu a1)
    let p1 := fun hu => cl669 hu a1
    let p2 := fun hu => cl432 hu
    let p3 := of_not_ne (fun hu => cl34 hu p1 p2)
    let p4 := fun hu => cl257 p3 hu
    let p5 := fun hu => cl545 hu
    let p6 := of_not_ne (fun hu => cl166 p4 hu p5)
    let p7 := fun hu => cl231 p0 hu
    let p8 := of_not_ne (fun hu => cl150 hu p7 a1)
    let p9 := fun hu => cl395 hu p8
    let p10 := of_not_ne (fun hu => cl628 p6 hu p9)
    let p11 := fun hu => cl201 p10 hu
    let p12 := of_not_ne (fun hu => cl554 p0 a1 hu p11)
    let p13 := fun hu => cl392 p12 hu
    let p14 := fun hu => cl182 hu a0
    let p15 := fun hu => cl180 hu p0
    let p16 := of_not_ne (fun hu => cl6 p14 p15 hu)
    let p17 := fun hu => cl187 p16 hu
    let p18 := of_not_ne (fun hu => cl138 p13 hu p17)
    let p19 := fun hu => cl387 hu p18
    let p20 := fun hu => cl671 hu p19 a1
    let p21 := fun hu => cl613 hu
    let p22 := of_not_ne (fun hu => cl42 p20 p21 hu)
    let p23 := fun hu => cl356 a0 hu
    let p24 := of_not_ne (fun hu => cl118 p23 p19 hu)
    cl277 p22 p24
  have cl674 : col 36 = 0 → col 10 = 2 → col 37 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl667 hu a2)
    let p1 := fun hu => cl407 a0 hu
    let p2 := fun hu => cl543 a1 hu
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl231 p0 hu
    let p5 := of_not_ne (fun hu => cl150 hu p4 a2)
    let p6 := fun hu => cl395 hu p5
    let p7 := of_not_ne (fun hu => cl628 p3 hu p6)
    let p8 := fun hu => cl201 p7 hu
    let p9 := of_not_ne (fun hu => cl554 p0 a2 hu p8)
    let p10 := fun hu => cl45 hu a1
    let p11 := fun hu => cl374 hu a0
    let p12 := fun hu => cl332 hu a0
    let p13 := fun hu => cl668 hu a2
    let p14 := of_not_ne (fun hu => cl66 p12 hu p13)
    let p15 := fun hu => cl327 p14 hu
    let p16 := fun hu => cl669 hu a2
    let p17 := fun hu => cl432 hu
    let p18 := of_not_ne (fun hu => cl34 hu p16 p17)
    let p19 := fun hu => cl191 hu p18
    let p20 := of_not_ne (fun hu => cl458 a1 p10 hu p11 p15 p19 p8)
    cl124 p9 p20
  have cl675 : col 36 = 2 → col 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl670 hu a0 a1)
    let p1 := fun hu => cl673 hu a1
    let p2 := fun hu => cl672 hu a0 a1
    let p3 := of_not_ne (fun hu => cl86 p1 p2 hu)
    cl208 p0 p3
  have cl676 : col 37 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl669 hu a1
    let p1 := fun hu => cl432 hu
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl257 p2 hu
    let p4 := fun hu => cl545 hu
    let p5 := of_not_ne (fun hu => cl166 p3 hu p4)
    let p6 := fun hu => cl408 hu p5
    let p7 := fun hu => cl675 hu a1
    let p8 := of_not_ne (fun hu => cl146 hu p6 p7)
    let p9 := fun hu => cl248 hu p8
    let p10 := fun hu => cl613 hu
    let p11 := fun hu => cl674 p8 hu a1
    let p12 := of_not_ne (fun hu => cl42 hu p10 p11)
    let p13 := of_not_ne (fun hu => cl150 hu a0 a1)
    let p14 := fun hu => cl395 hu p13
    let p15 := of_not_ne (fun hu => cl628 p5 hu p14)
    let p16 := fun hu => cl195 p15 hu
    let p17 := fun hu => cl434 hu
    let p18 := of_not_ne (fun hu => cl54 hu p16 p17)
    let p19 := fun hu => cl308 p18 hu
    let p20 := fun hu => cl374 hu p8
    let p21 := fun hu => cl332 hu p8
    let p22 := fun hu => cl668 hu a1
    let p23 := of_not_ne (fun hu => cl66 p21 hu p22)
    let p24 := fun hu => cl327 p23 hu
    let p25 := of_not_ne (fun hu => cl439 p12 hu p19 p20 p24)
    let p26 := fun hu => cl247 hu p25
    let p27 := of_not_ne (fun hu => cl30 p9 hu p26)
    let p28 := of_not_ne (fun hu => cl671 p12 hu a1)
    let p29 := fun hu => cl357 hu p28
    let p30 := fun hu => cl275 p12 hu
    let p31 := fun hu => cl673 hu a1
    let p32 := of_not_ne (fun hu => cl86 p31 p29 hu)
    let p33 := fun hu => cl208 hu p32
    cl438 p27 p29 p30 p11 p33
  have cl677 : col 37 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl667 hu a0)
    let p1 := of_not_ne (fun hu => cl676 hu a0)
    cl231 p0 p1
  have cl678 : col 37 = 0 → False := fun a0 =>
    let p0 := fun hu => cl151 a0 hu
    let p1 := fun hu => cl152 a0 hu
    cl676 p0 p1
  have cl680 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl25 hu a0
    let p1 := fun hu => cl232 a0 hu
    cl667 p0 p1
  have cl681 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl397 a0 hu
    cl677 p0
  have cl682 : col 33 = 2 → False := fun a0 =>
    let p0 := fun hu => cl403 a0 hu
    cl677 p0
  have cl683 : col 38 = 2 → False := fun a0 =>
    let p0 := fun hu => cl412 hu a0
    cl677 p0
  have cl684 : col 19 ≠ 1 → col 10 ≠ 2 → col 21 = 2 → col 21 ≠ 1 → col 36 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl332 hu a4
    let p1 := fun hu => cl486 hu p0 a0
    let p2 := fun hu => cl683 hu
    let p3 := of_not_ne (fun hu => cl154 hu p1 p2)
    let p4 := fun hu => cl296 hu p3
    let p5 := fun hu => cl433 hu
    let p6 := of_not_ne (fun hu => cl50 p4 hu p5)
    let p7 := fun hu => cl225 hu p6
    let p8 := fun hu => cl680 hu
    let p9 := of_not_ne (fun hu => cl22 hu p7 p8)
    let p10 := fun hu => cl227 p9 hu
    let p11 := fun hu => cl374 hu a4
    let p12 := fun hu => cl248 hu a4
    let p13 := fun hu => cl208 hu a2
    let p14 := fun hu => cl407 a4 hu
    let p15 := fun hu => cl184 hu a2
    let p16 := fun hu => cl524 p15 hu
    let p17 := of_not_ne (fun hu => cl166 p14 hu p16)
    let p18 := fun hu => cl258 hu p17
    let p19 := fun hu => cl432 hu
    let p20 := of_not_ne (fun hu => cl34 hu p18 p19)
    let p21 := fun hu => cl191 hu p20
    let p22 := of_not_ne (fun hu => cl459 p11 p12 p13 a0 p21 hu p7 p15)
    let p23 := fun hu => cl390 hu p22
    let p24 := fun hu => cl601 a0 hu
    let p25 := of_not_ne (fun hu => cl42 hu p24 a1)
    let p26 := fun hu => cl278 p25 hu
    let p27 := fun hu => cl148 a4 hu
    let p28 := fun hu => cl275 p25 hu
    let p29 := fun hu => cl438 hu a3 p28 a1 p13
    let p30 := of_not_ne (fun hu => cl499 p11 p26 p27 p28 hu a0 a3 p29)
    let p31 := fun hu => cl316 p30 hu
    cl122 p10 p23 p31
  have cl685 : col 10 ≠ 2 → col 21 = 2 → col 21 ≠ 1 → col 36 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl684 hu a0 a1 a2 a3)
    let p1 := fun hu => cl351 p0 hu
    let p2 := fun hu => cl435 hu
    let p3 := of_not_ne (fun hu => cl106 hu p1 p2)
    let p4 := fun hu => cl359 hu p3
    let p5 := fun hu => cl285 hu p0
    let p6 := fun hu => cl208 hu a1
    let p7 := fun hu => cl348 p0 hu
    let p8 := fun hu => cl613 hu
    let p9 := of_not_ne (fun hu => cl42 hu p8 a0)
    let p10 := fun hu => cl275 p9 hu
    let p11 := fun hu => cl438 hu a2 p10 a0 p6
    let p12 := fun hu => cl377 p3 hu
    let p13 := fun hu => cl683 hu
    let p14 := of_not_ne (fun hu => cl154 p12 hu p13)
    let p15 := fun hu => cl297 hu p14
    let p16 := fun hu => cl433 hu
    let p17 := of_not_ne (fun hu => cl50 hu p15 p16)
    let p18 := fun hu => cl224 hu p17
    let p19 := fun hu => cl680 hu
    let p20 := of_not_ne (fun hu => cl22 p18 hu p19)
    let p21 := fun hu => cl228 p20 hu
    let p22 := fun hu => cl180 hu p20
    let p23 := fun hu => cl184 hu a1
    let p24 := of_not_ne (fun hu => cl6 hu p22 p23)
    let p25 := of_not_ne (fun hu => cl482 p24 hu a2 p10)
    let p26 := fun hu => cl394 hu p25
    let p27 := of_not_ne (fun hu => cl122 hu p21 p26)
    let p28 := fun hu => cl389 p27 hu
    let p29 := of_not_ne (fun hu => cl483 p4 p5 p6 p7 p11 hu p28 p18 p23)
    let p30 := fun hu => cl682 hu
    let p31 := of_not_ne (fun hu => cl134 p28 hu p30)
    cl201 p29 p31
  have cl686 : col 33 ≠ 0 → col 19 = 1 → col 10 = 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl351 a1 hu
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl106 hu p0 p1)
    let p3 := fun hu => cl359 hu p2
    let p4 := fun hu => cl285 hu a1
    let p5 := fun hu => cl682 hu
    let p6 := of_not_ne (fun hu => cl134 a0 hu p5)
    let p7 := fun hu => cl201 hu p6
    let p8 := of_not_ne (fun hu => cl479 a2 p3 p4 p7 a0 hu a3)
    let p9 := fun hu => cl683 hu
    let p10 := fun hu => cl681 hu
    let p11 := of_not_ne (fun hu => cl517 a1 hu a2 p9 a3 p10)
    cl23 p8 p11
  have cl687 : col 19 = 1 → col 10 = 2 → col 1 ≠ 2 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl683 hu
    let p1 := fun hu => cl681 hu
    let p2 := of_not_ne (fun hu => cl517 a0 hu a1 p0 a2 p1)
    let p3 := fun hu => cl180 hu p2
    let p4 := of_not_ne (fun hu => cl6 hu p3 a2)
    let p5 := of_not_ne (fun hu => cl686 hu a0 a1 a2)
    let p6 := fun hu => cl389 hu p5
    let p7 := fun hu => cl228 p2 hu
    let p8 := of_not_ne (fun hu => cl122 p6 p7 hu)
    let p9 := fun hu => cl394 p8 hu
    let p10 := fun hu => cl316 hu p8
    cl515 p4 a1 p9 p10 p6 a3 p0 a2
  have cl688 : col 21 = 2 → col 21 ≠ 1 → col 36 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl677 hu)
    let p1 := fun hu => cl332 hu a2
    let p2 := of_not_ne (fun hu => cl685 hu a0 a1 a2)
    let p3 := fun hu => cl184 hu a0
    let p4 := fun hu => cl687 hu p2 p3 p1
    let p5 := fun hu => cl486 hu p1 p4
    let p6 := fun hu => cl407 a2 hu
    let p7 := fun hu => cl524 p3 hu
    let p8 := of_not_ne (fun hu => cl166 p6 hu p7)
    let p9 := fun hu => cl213 hu p8
    let p10 := fun hu => cl208 hu a0
    let p11 := of_not_ne (fun hu => cl14 hu p9 p10)
    let p12 := fun hu => cl209 p11 hu
    let p13 := of_not_ne (fun hu => cl550 p0 p5 p12 hu)
    let p14 := fun hu => cl186 p13 hu
    let p15 := fun hu => cl180 p13 hu
    let p16 := fun hu => cl680 hu
    let p17 := of_not_ne (fun hu => cl22 hu p15 p16)
    let p18 := fun hu => cl227 p17 hu
    let p19 := fun hu => cl258 hu p8
    let p20 := fun hu => cl432 hu
    let p21 := of_not_ne (fun hu => cl34 hu p19 p20)
    let p22 := fun hu => cl280 p2 hu
    let p23 := fun hu => cl271 p2 hu
    let p24 := of_not_ne (fun hu => cl664 p21 p10 p13 p22 p23 p4 hu)
    let p25 := fun hu => cl390 hu p24
    let p26 := of_not_ne (fun hu => cl122 p18 p25 hu)
    let p27 := fun hu => cl394 p26 hu
    let p28 := of_not_ne (fun hu => cl138 hu p14 p27)
    let p29 := fun hu => cl613 hu
    let p30 := fun hu => cl44 hu p2
    let p31 := fun hu => cl374 hu a2
    let p32 := fun hu => cl316 hu p26
    let p33 := of_not_ne (fun hu => cl503 p29 p30 p4 p31 hu p32)
    cl404 p28 p33
  have cl689 : col 21 ≠ 1 → col 36 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl374 hu a1
    let p1 := of_not_ne (fun hu => cl677 hu)
    let p2 := fun hu => cl407 a1 hu
    let p3 := fun hu => cl545 hu
    let p4 := of_not_ne (fun hu => cl166 p2 hu p3)
    let p5 := fun hu => cl258 hu p4
    let p6 := fun hu => cl432 hu
    let p7 := of_not_ne (fun hu => cl34 hu p5 p6)
    let p8 := fun hu => cl254 p7 hu
    let p9 := fun hu => cl688 hu a0 a1
    let p10 := of_not_ne (fun hu => cl86 hu a0 p9)
    let p11 := fun hu => cl206 hu p10
    let p12 := fun hu => cl213 hu p4
    let p13 := of_not_ne (fun hu => cl14 p11 p12 hu)
    let p14 := fun hu => cl211 p13 hu
    let p15 := of_not_ne (fun hu => cl162 p8 hu p14)
    let p16 := fun hu => cl189 hu p15
    let p17 := of_not_ne (fun hu => cl550 p1 hu p8 p16)
    let p18 := fun hu => cl332 hu a1
    let p19 := of_not_ne (fun hu => cl486 p17 p18 hu)
    let p20 := fun hu => cl348 p19 hu
    let p21 := of_not_ne (fun hu => cl102 p0 p20 hu)
    let p22 := fun hu => cl613 hu
    let p23 := fun hu => cl248 hu a1
    let p24 := fun hu => cl205 p13 hu
    let p25 := of_not_ne (fun hu => cl30 p23 hu p24)
    let p26 := of_not_ne (fun hu => cl640 p25 a0 hu p11)
    let p27 := fun hu => cl262 p26 hu
    let p28 := of_not_ne (fun hu => cl42 hu p22 p27)
    let p29 := fun hu => cl269 p28 hu
    let p30 := fun hu => cl246 p25 hu
    let p31 := of_not_ne (fun hu => cl110 p29 p30 hu)
    cl373 p21 p31
  have cl690 : col 10 = 0 → col 36 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl374 hu a1
    let p1 := of_not_ne (fun hu => cl677 hu)
    let p2 := fun hu => cl407 a1 hu
    let p3 := fun hu => cl544 a0 hu
    let p4 := of_not_ne (fun hu => cl166 p2 hu p3)
    let p5 := fun hu => cl258 hu p4
    let p6 := fun hu => cl432 hu
    let p7 := of_not_ne (fun hu => cl34 hu p5 p6)
    let p8 := fun hu => cl254 p7 hu
    let p9 := of_not_ne (fun hu => cl689 hu a1)
    let p10 := fun hu => cl183 hu p9
    let p11 := of_not_ne (fun hu => cl550 p1 hu p8 p10)
    let p12 := fun hu => cl332 hu a1
    let p13 := of_not_ne (fun hu => cl486 p11 p12 hu)
    let p14 := fun hu => cl348 p13 hu
    let p15 := fun hu => cl269 a0 hu
    let p16 := fun hu => cl248 hu a1
    let p17 := fun hu => cl260 hu a0
    let p18 := fun hu => cl264 hu p9
    let p19 := of_not_ne (fun hu => cl38 p17 p18 hu)
    let p20 := fun hu => cl244 hu p19
    let p21 := of_not_ne (fun hu => cl30 p16 hu p20)
    let p22 := fun hu => cl246 p21 hu
    let p23 := of_not_ne (fun hu => cl110 p15 p22 hu)
    let p24 := fun hu => cl373 hu p23
    cl102 p0 p14 p24
  have cl691 : col 36 = 0 → False := fun a0 =>
    let p0 := fun hu => cl407 a0 hu
    let p1 := fun hu => cl545 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl258 hu p2
    let p4 := fun hu => cl432 hu
    let p5 := of_not_ne (fun hu => cl34 hu p3 p4)
    let p6 := fun hu => cl254 p5 hu
    let p7 := of_not_ne (fun hu => cl689 hu a0)
    let p8 := fun hu => cl183 hu p7
    let p9 := fun hu => cl551 hu p6 p8
    let p10 := fun hu => cl680 hu
    let p11 := of_not_ne (fun hu => cl22 p9 hu p10)
    let p12 := fun hu => cl228 p11 hu
    let p13 := fun hu => cl690 hu a0
    let p14 := fun hu => cl613 hu
    let p15 := of_not_ne (fun hu => cl42 p13 p14 hu)
    let p16 := fun hu => cl357 p7 hu
    let p17 := fun hu => cl277 p15 hu
    let p18 := of_not_ne (fun hu => cl118 hu p16 p17)
    let p19 := fun hu => cl386 p18 hu
    let p20 := of_not_ne (fun hu => cl677 hu)
    let p21 := of_not_ne (fun hu => cl550 p20 hu p6 p8)
    let p22 := fun hu => cl332 hu a0
    let p23 := of_not_ne (fun hu => cl486 p21 p22 hu)
    let p24 := of_not_ne (fun hu => cl687 p23 p15 hu p22)
    let p25 := fun hu => cl187 p24 hu
    let p26 := of_not_ne (fun hu => cl138 p19 hu p25)
    let p27 := fun hu => cl405 p26 hu
    let p28 := fun hu => cl378 hu p21
    let p29 := fun hu => cl435 hu
    let p30 := of_not_ne (fun hu => cl106 hu p28 p29)
    let p31 := fun hu => cl359 hu p30
    let p32 := fun hu => cl285 hu p23
    let p33 := fun hu => cl542 hu p15 p23
    let p34 := of_not_ne (fun hu => cl510 p15 p27 hu p31 p32 p33)
    let p35 := fun hu => cl316 p34 hu
    let p36 := of_not_ne (fun hu => cl122 hu p12 p35)
    let p37 := fun hu => cl389 p36 hu
    let p38 := fun hu => cl313 p34 hu
    let p39 := of_not_ne (fun hu => cl62 p33 hu p38)
    let p40 := fun hu => cl324 p39 hu
    let p41 := fun hu => cl682 hu
    cl134 p37 p40 p41
  have cl692 : col 19 = 1 → col 1 ≠ 2 → col 10 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl683 hu
    let p1 := fun hu => cl681 hu
    let p2 := of_not_ne (fun hu => cl517 a0 hu a2 p0 a1 p1)
    let p3 := fun hu => cl180 hu p2
    let p4 := of_not_ne (fun hu => cl6 hu p3 a1)
    let p5 := fun hu => cl185 p4 hu
    let p6 := of_not_ne (fun hu => cl686 hu a0 a2 a1)
    let p7 := fun hu => cl389 hu p6
    let p8 := fun hu => cl228 p2 hu
    let p9 := of_not_ne (fun hu => cl122 p7 p8 hu)
    let p10 := fun hu => cl394 p9 hu
    let p11 := of_not_ne (fun hu => cl138 p5 hu p10)
    let p12 := fun hu => cl316 hu p9
    let p13 := fun hu => cl351 a0 hu
    let p14 := fun hu => cl435 hu
    let p15 := of_not_ne (fun hu => cl106 hu p13 p14)
    let p16 := fun hu => cl359 hu p15
    let p17 := fun hu => cl285 hu a0
    let p18 := fun hu => cl542 hu a2 a0
    let p19 := of_not_ne (fun hu => cl510 a2 hu p12 p16 p17 p18)
    cl405 p11 p19
  have cl693 : col 1 ≠ 1 → col 1 ≠ 2 → col 2 ≠ 1 → col 25 ≠ 1 → col 10 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl6 hu a0 a1)
    let p1 := fun hu => cl185 p0 hu
    let p2 := fun hu => cl692 hu a1 a4
    let p3 := fun hu => cl691 hu
    let p4 := of_not_ne (fun hu => cl677 hu)
    let p5 := fun hu => cl188 p0 hu
    let p6 := of_not_ne (fun hu => cl550 p4 hu p5 a0)
    let p7 := of_not_ne (fun hu => cl486 p6 hu p2)
    let p8 := fun hu => cl68 p7 hu
    let p9 := fun hu => cl179 p0 hu
    let p10 := of_not_ne (fun hu => cl643 p2 a3 a4 p3 a2 p8 hu a1 p9)
    let p11 := fun hu => cl389 hu p10
    let p12 := fun hu => cl680 hu
    let p13 := of_not_ne (fun hu => cl22 p9 hu p12)
    let p14 := fun hu => cl228 p13 hu
    let p15 := of_not_ne (fun hu => cl122 p11 p14 hu)
    let p16 := fun hu => cl394 p15 hu
    let p17 := of_not_ne (fun hu => cl138 p1 hu p16)
    let p18 := fun hu => cl316 hu p15
    let p19 := fun hu => cl378 hu p6
    let p20 := fun hu => cl435 hu
    let p21 := of_not_ne (fun hu => cl106 hu p19 p20)
    let p22 := fun hu => cl359 hu p21
    let p23 := of_not_ne (fun hu => cl641 a3 hu p2 p3 p8)
    let p24 := fun hu => cl338 hu p23
    let p25 := fun hu => cl268 a4 hu
    let p26 := of_not_ne (fun hu => cl70 p24 hu p25)
    let p27 := fun hu => cl282 hu p26
    let p28 := fun hu => cl323 hu p10
    let p29 := of_not_ne (fun hu => cl510 a4 hu p18 p22 p27 p28)
    cl405 p17 p29
  have cl694 : col 30 = 2 → col 25 ≠ 0 → col 34 ≠ 1 → col 19 ≠ 1 → col 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl601 a3 hu
    let p1 := fun hu => cl394 a0 hu
    let p2 := of_not_ne (fun hu => cl138 hu a2 p1)
    let p3 := fun hu => cl404 p2 hu
    let p4 := fun hu => cl316 hu a0
    cl503 p0 a4 a3 a1 p3 p4
  have cl695 : col 1 ≠ 2 → col 36 ≠ 2 → col 3 ≠ 2 → col 7 ≠ 0 → col 25 ≠ 1 → col 10 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl691 hu
    let p1 := of_not_ne (fun hu => cl146 p0 hu a1)
    let p2 := fun hu => cl408 p1 hu
    let p3 := fun hu => cl524 a0 hu
    let p4 := of_not_ne (fun hu => cl166 hu p2 p3)
    let p5 := fun hu => cl257 hu p4
    let p6 := fun hu => cl432 hu
    let p7 := of_not_ne (fun hu => cl34 p5 hu p6)
    let p8 := fun hu => cl192 hu p7
    let p9 := of_not_ne (fun hu => cl693 hu a0 p8 a4 a5)
    let p10 := fun hu => cl280 a5 hu
    let p11 := fun hu => cl180 p9 hu
    let p12 := fun hu => cl680 hu
    let p13 := of_not_ne (fun hu => cl22 hu p11 p12)
    let p14 := fun hu => cl224 p13 hu
    let p15 := fun hu => cl433 hu
    let p16 := of_not_ne (fun hu => cl50 p14 hu p15)
    let p17 := fun hu => cl297 p16 hu
    let p18 := fun hu => cl683 hu
    let p19 := of_not_ne (fun hu => cl154 hu p17 p18)
    let p20 := fun hu => cl496 hu p19 a1
    let p21 := fun hu => cl692 hu a0 a5
    let p22 := fun hu => cl227 p13 hu
    let p23 := fun hu => cl186 p9 hu
    let p24 := fun hu => cl44 hu a5
    let p25 := fun hu => cl694 hu p20 p23 p21 p24
    let p26 := of_not_ne (fun hu => cl122 p22 hu p25)
    let p27 := fun hu => cl390 p26 hu
    let p28 := of_not_ne (fun hu => cl457 p9 p10 p20 a3 p21 hu p27 a2)
    let p29 := fun hu => cl678 hu
    let p30 := fun hu => cl681 hu
    let p31 := of_not_ne (fun hu => cl525 hu p27 p8 p29 p30)
    cl200 p28 p31
  have cl696 : col 7 ≠ 0 → col 7 ≠ 1 → col 10 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl30 a0 a1 hu)
    let p1 := fun hu => cl247 p0 hu
    let p2 := fun hu => cl691 hu
    let p3 := fun hu => cl250 p0 hu
    let p4 := of_not_ne (fun hu => cl146 p2 hu p3)
    let p5 := fun hu => cl408 p4 hu
    let p6 := fun hu => cl543 a2 hu
    let p7 := of_not_ne (fun hu => cl166 hu p5 p6)
    let p8 := fun hu => cl212 hu p7
    let p9 := fun hu => cl205 hu p0
    let p10 := of_not_ne (fun hu => cl14 p8 hu p9)
    let p11 := fun hu => cl207 p10 hu
    let p12 := fun hu => cl375 hu p4
    let p13 := of_not_ne (fun hu => cl695 hu p3 p9 a0 p12 a2)
    let p14 := fun hu => cl184 p13 hu
    let p15 := of_not_ne (fun hu => cl86 hu p11 p14)
    let p16 := fun hu => cl356 p15 hu
    let p17 := fun hu => cl277 a2 hu
    let p18 := of_not_ne (fun hu => cl118 p16 hu p17)
    let p19 := fun hu => cl387 p18 hu
    let p20 := fun hu => cl187 p13 hu
    let p21 := of_not_ne (fun hu => cl138 hu p19 p20)
    let p22 := fun hu => cl404 p21 hu
    let p23 := fun hu => cl280 a2 hu
    let p24 := of_not_ne (fun hu => cl142 p22 hu p23)
    let p25 := fun hu => cl210 p10 hu
    let p26 := fun hu => cl190 p13 hu
    let p27 := of_not_ne (fun hu => cl162 hu p25 p26)
    let p28 := fun hu => cl299 hu p27
    let p29 := fun hu => cl433 hu
    let p30 := of_not_ne (fun hu => cl50 p28 hu p29)
    let p31 := fun hu => cl297 p30 hu
    let p32 := fun hu => cl683 hu
    let p33 := of_not_ne (fun hu => cl154 hu p31 p32)
    let p34 := fun hu => cl496 hu p33 p3
    let p35 := fun hu => cl377 hu p33
    let p36 := fun hu => cl435 hu
    let p37 := of_not_ne (fun hu => cl106 p35 hu p36)
    let p38 := fun hu => cl351 hu p37
    let p39 := fun hu => cl225 hu p30
    let p40 := fun hu => cl680 hu
    let p41 := of_not_ne (fun hu => cl22 hu p39 p40)
    let p42 := fun hu => cl227 p41 hu
    let p43 := fun hu => cl44 hu a2
    let p44 := fun hu => cl694 hu p34 p19 p38 p43
    let p45 := of_not_ne (fun hu => cl122 p42 hu p44)
    let p46 := fun hu => cl390 p45 hu
    let p47 := of_not_ne (fun hu => cl450 p1 p24 p34 p38 hu p46)
    let p48 := fun hu => cl257 hu p7
    let p49 := fun hu => cl432 hu
    let p50 := of_not_ne (fun hu => cl34 p48 hu p49)
    let p51 := fun hu => cl192 hu p50
    let p52 := fun hu => cl678 hu
    let p53 := fun hu => cl681 hu
    let p54 := of_not_ne (fun hu => cl525 hu p46 p51 p52 p53)
    cl200 p47 p54
  have cl697 : col 30 ≠ 2 → col 30 ≠ 0 → col 1 ≠ 1 → col 19 ≠ 1 → col 10 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl122 a1 hu a0)
    let p1 := fun hu => cl228 hu p0
    let p2 := fun hu => cl680 hu
    let p3 := of_not_ne (fun hu => cl22 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl551 p3 hu a2)
    let p5 := fun hu => cl254 hu p4
    let p6 := fun hu => cl432 hu
    let p7 := of_not_ne (fun hu => cl34 p5 hu p6)
    let p8 := fun hu => cl258 p7 hu
    let p9 := fun hu => cl536 a3 hu
    let p10 := of_not_ne (fun hu => cl166 hu p8 p9)
    let p11 := fun hu => cl398 hu p10
    let p12 := fun hu => cl224 p3 hu
    let p13 := fun hu => cl433 hu
    let p14 := of_not_ne (fun hu => cl50 p12 hu p13)
    let p15 := fun hu => cl297 p14 hu
    let p16 := fun hu => cl683 hu
    let p17 := of_not_ne (fun hu => cl154 hu p15 p16)
    let p18 := fun hu => cl335 hu p17
    let p19 := fun hu => cl45 hu a4
    let p20 := fun hu => cl390 p0 hu
    let p21 := fun hu => cl682 hu
    let p22 := of_not_ne (fun hu => cl134 hu p20 p21)
    let p23 := fun hu => cl200 hu p22
    let p24 := of_not_ne (fun hu => cl458 a4 p19 a0 hu a3 p23 p20)
    let p25 := fun hu => cl347 hu p24
    let p26 := of_not_ne (fun hu => cl78 p25 a3 hu)
    let p27 := fun hu => cl328 hu p26
    let p28 := of_not_ne (fun hu => cl66 p18 hu p27)
    let p29 := fun hu => cl330 p28 hu
    let p30 := fun hu => cl681 hu
    cl126 p11 p29 p30
  have cl698 : col 38 = 0 → col 16 ≠ 2 → col 1 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl677 hu)
    let p1 := fun hu => cl155 a0 hu
    let p2 := of_not_ne (fun hu => cl550 p0 p1 hu a2)
    let p3 := fun hu => cl254 hu p2
    let p4 := fun hu => cl432 hu
    let p5 := of_not_ne (fun hu => cl34 p3 hu p4)
    let p6 := fun hu => cl335 hu a0
    let p7 := of_not_ne (fun hu => cl66 p6 hu a1)
    let p8 := fun hu => cl330 p7 hu
    let p9 := fun hu => cl681 hu
    let p10 := of_not_ne (fun hu => cl126 hu p8 p9)
    let p11 := fun hu => cl398 p10 hu
    let p12 := fun hu => cl545 hu
    let p13 := of_not_ne (fun hu => cl166 p11 hu p12)
    cl258 p5 p13
  have cl699 : col 1 = 2 → col 19 ≠ 1 → col 21 ≠ 1 → col 10 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl262 hu a3
    let p1 := fun hu => cl184 a0 hu
    let p2 := of_not_ne (fun hu => cl86 hu a2 p1)
    let p3 := fun hu => cl206 hu p2
    let p4 := fun hu => cl640 hu a2 p0 p3
    let p5 := fun hu => cl271 a3 hu
    let p6 := fun hu => cl689 a2 hu
    let p7 := fun hu => cl642 hu p4 p5 p6
    let p8 := fun hu => cl356 p2 hu
    let p9 := fun hu => cl277 a3 hu
    let p10 := of_not_ne (fun hu => cl118 p8 hu p9)
    let p11 := fun hu => cl387 p10 hu
    let p12 := fun hu => cl187 a0 hu
    let p13 := of_not_ne (fun hu => cl138 hu p11 p12)
    let p14 := fun hu => cl404 p13 hu
    let p15 := fun hu => cl392 hu p13
    let p16 := fun hu => cl9 hu a0
    let p17 := of_not_ne (fun hu => cl697 hu p15 p16 a1 a3)
    let p18 := fun hu => cl316 hu p17
    let p19 := of_not_ne (fun hu => cl498 p7 hu p4 p14 p8 p18 a1 a2)
    let p20 := fun hu => cl347 hu p19
    let p21 := of_not_ne (fun hu => cl78 p20 a1 hu)
    let p22 := fun hu => cl328 hu p21
    let p23 := fun hu => cl698 hu p22 p16
    let p24 := fun hu => cl683 hu
    let p25 := of_not_ne (fun hu => cl154 p23 hu p24)
    let p26 := fun hu => cl297 hu p25
    let p27 := fun hu => cl433 hu
    let p28 := of_not_ne (fun hu => cl50 hu p26 p27)
    let p29 := fun hu => cl299 p28 hu
    let p30 := fun hu => cl190 a0 hu
    let p31 := of_not_ne (fun hu => cl162 p29 hu p30)
    let p32 := fun hu => cl255 hu p31
    let p33 := fun hu => cl432 hu
    let p34 := of_not_ne (fun hu => cl34 hu p32 p33)
    let p35 := of_not_ne (fun hu => cl486 p25 hu a1)
    let p36 := fun hu => cl329 p35 hu
    let p37 := fun hu => cl681 hu
    let p38 := of_not_ne (fun hu => cl126 p36 hu p37)
    let p39 := fun hu => cl399 p38 hu
    let p40 := fun hu => cl536 a1 hu
    let p41 := of_not_ne (fun hu => cl166 hu p39 p40)
    cl257 p34 p41
  have cl700 : col 38 = 1 → col 1 ≠ 2 → col 19 ≠ 1 → col 25 ≠ 1 → col 10 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl297 hu a0
    let p1 := fun hu => cl433 hu
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl224 hu p2
    let p4 := fun hu => cl680 hu
    let p5 := of_not_ne (fun hu => cl22 p3 hu p4)
    let p6 := fun hu => cl180 hu p5
    let p7 := of_not_ne (fun hu => cl486 a0 hu a2)
    let p8 := fun hu => cl329 p7 hu
    let p9 := fun hu => cl681 hu
    let p10 := of_not_ne (fun hu => cl126 p8 hu p9)
    let p11 := fun hu => cl198 hu p10
    cl693 p6 a1 p11 a3 a4
  have cl701 : col 25 ≠ 0 → col 34 ≠ 1 → col 30 ≠ 0 → col 19 ≠ 1 → col 10 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl45 hu a4
    let p1 := fun hu => cl44 hu a4
    let p2 := fun hu => cl694 hu a0 a1 a3 p1
    let p3 := of_not_ne (fun hu => cl122 a2 hu p2)
    let p4 := fun hu => cl390 p3 hu
    let p5 := of_not_ne (fun hu => cl458 a4 p0 p2 a0 a3 hu p4)
    let p6 := fun hu => cl682 hu
    let p7 := of_not_ne (fun hu => cl134 hu p4 p6)
    cl200 p5 p7
  have cl702 : col 19 ≠ 1 → col 7 ≠ 1 → col 10 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl696 hu a1 a2)
    let p1 := fun hu => cl242 p0 hu
    let p2 := fun hu => cl262 hu a2
    let p3 := of_not_ne (fun hu => cl38 p1 hu p2)
    let p4 := fun hu => cl264 p3 hu
    let p5 := fun hu => cl699 hu a0 p4 a2
    let p6 := fun hu => cl271 a2 hu
    let p7 := fun hu => cl691 hu
    let p8 := fun hu => cl642 hu a1 p6 p7
    let p9 := fun hu => cl700 hu p5 a0 p8 a2
    let p10 := fun hu => cl683 hu
    let p11 := of_not_ne (fun hu => cl154 hu p9 p10)
    let p12 := fun hu => cl335 hu p11
    let p13 := fun hu => cl296 hu p11
    let p14 := fun hu => cl433 hu
    let p15 := of_not_ne (fun hu => cl50 p13 hu p14)
    let p16 := fun hu => cl225 hu p15
    let p17 := fun hu => cl680 hu
    let p18 := of_not_ne (fun hu => cl22 hu p16 p17)
    let p19 := fun hu => cl179 hu p18
    let p20 := of_not_ne (fun hu => cl6 p19 hu p5)
    let p21 := fun hu => cl186 p20 hu
    let p22 := fun hu => cl227 p18 hu
    let p23 := of_not_ne (fun hu => cl701 hu p21 p22 a0 a2)
    let p24 := fun hu => cl347 hu p23
    let p25 := of_not_ne (fun hu => cl78 p24 a0 hu)
    let p26 := fun hu => cl328 hu p25
    let p27 := of_not_ne (fun hu => cl66 p12 hu p26)
    let p28 := fun hu => cl330 p27 hu
    let p29 := fun hu => cl681 hu
    let p30 := of_not_ne (fun hu => cl126 hu p28 p29)
    let p31 := fun hu => cl398 p30 hu
    let p32 := fun hu => cl536 a0 hu
    let p33 := of_not_ne (fun hu => cl166 p31 hu p32)
    let p34 := fun hu => cl258 hu p33
    let p35 := fun hu => cl432 hu
    let p36 := of_not_ne (fun hu => cl34 hu p34 p35)
    let p37 := fun hu => cl254 p36 hu
    let p38 := fun hu => cl300 p15 hu
    let p39 := fun hu => cl203 hu p0
    let p40 := fun hu => cl213 hu p33
    let p41 := of_not_ne (fun hu => cl14 p39 p40 hu)
    let p42 := fun hu => cl211 p41 hu
    cl162 p37 p38 p42
  have cl703 : col 19 = 1 → col 10 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl351 a0 hu
    let p1 := fun hu => cl435 hu
    let p2 := of_not_ne (fun hu => cl106 hu p0 p1)
    let p3 := fun hu => cl377 p2 hu
    let p4 := fun hu => cl683 hu
    let p5 := of_not_ne (fun hu => cl154 p3 hu p4)
    let p6 := fun hu => cl297 hu p5
    let p7 := fun hu => cl433 hu
    let p8 := of_not_ne (fun hu => cl50 hu p6 p7)
    let p9 := fun hu => cl299 p8 hu
    let p10 := of_not_ne (fun hu => cl692 a0 hu a1)
    let p11 := fun hu => cl190 p10 hu
    let p12 := of_not_ne (fun hu => cl162 p9 hu p11)
    let p13 := fun hu => cl255 hu p12
    let p14 := fun hu => cl432 hu
    let p15 := of_not_ne (fun hu => cl34 hu p13 p14)
    let p16 := fun hu => cl257 p15 hu
    let p17 := fun hu => cl543 a1 hu
    let p18 := of_not_ne (fun hu => cl166 p16 hu p17)
    let p19 := fun hu => cl399 hu p18
    let p20 := fun hu => cl681 hu
    let p21 := of_not_ne (fun hu => cl126 hu p19 p20)
    let p22 := fun hu => cl329 hu p21
    let p23 := fun hu => cl327 hu a0
    let p24 := fun hu => cl691 hu
    let p25 := fun hu => cl408 hu p18
    let p26 := of_not_ne (fun hu => cl146 p24 p25 hu)
    let p27 := fun hu => cl334 hu p26
    cl66 p22 p23 p27
  have cl704 : col 38 = 1 → col 10 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl703 hu a1
    let p1 := of_not_ne (fun hu => cl486 a0 hu p0)
    let p2 := fun hu => cl329 p1 hu
    let p3 := fun hu => cl681 hu
    let p4 := of_not_ne (fun hu => cl126 p2 hu p3)
    let p5 := fun hu => cl399 p4 hu
    let p6 := fun hu => cl543 a1 hu
    let p7 := of_not_ne (fun hu => cl166 hu p5 p6)
    let p8 := fun hu => cl257 hu p7
    let p9 := fun hu => cl297 hu a0
    let p10 := fun hu => cl433 hu
    let p11 := of_not_ne (fun hu => cl50 hu p9 p10)
    let p12 := fun hu => cl299 p11 hu
    let p13 := fun hu => cl411 hu a0
    let p14 := of_not_ne (fun hu => cl676 p13 hu)
    let p15 := fun hu => cl224 hu p11
    let p16 := fun hu => cl680 hu
    let p17 := of_not_ne (fun hu => cl22 p15 hu p16)
    let p18 := fun hu => cl180 hu p17
    let p19 := fun hu => cl556 p14 p0 hu p18
    let p20 := of_not_ne (fun hu => cl702 p0 hu a1)
    let p21 := fun hu => cl204 hu p20
    let p22 := of_not_ne (fun hu => cl14 p19 p21 hu)
    let p23 := fun hu => cl211 p22 hu
    let p24 := of_not_ne (fun hu => cl162 p12 hu p23)
    let p25 := fun hu => cl255 hu p24
    let p26 := fun hu => cl432 hu
    cl34 p8 p25 p26
  have cl705 : col 10 = 2 → False := fun a0 =>
    let p0 := fun hu => cl704 hu a0
    let p1 := fun hu => cl683 hu
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl691 hu
    let p4 := fun hu => cl703 hu a0
    let p5 := of_not_ne (fun hu => cl702 p4 hu a0)
    let p6 := fun hu => cl249 p5 hu
    let p7 := of_not_ne (fun hu => cl146 p3 p6 hu)
    let p8 := fun hu => cl334 hu p7
    let p9 := of_not_ne (fun hu => cl698 p2 p8 hu)
    let p10 := fun hu => cl246 p5 hu
    let p11 := fun hu => cl271 a0 hu
    let p12 := of_not_ne (fun hu => cl110 hu p10 p11)
    let p13 := fun hu => cl371 hu p12
    let p14 := fun hu => cl296 hu p2
    let p15 := fun hu => cl433 hu
    let p16 := of_not_ne (fun hu => cl50 p14 hu p15)
    let p17 := fun hu => cl225 hu p16
    let p18 := fun hu => cl680 hu
    let p19 := of_not_ne (fun hu => cl22 hu p17 p18)
    let p20 := fun hu => cl227 p19 hu
    let p21 := of_not_ne (fun hu => cl701 p13 hu p20 p4 a0)
    cl186 p9 p21
  have cl706 : col 10 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl613 hu
    let p1 := fun hu => cl705 hu
    cl42 a0 p0 p1
  have cl707 : col 0 = 0 → False := fun a0 =>
    let p0 := fun hu => cl170 a0 hu
    cl706 p0
  have cl709 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl266 hu a0
    cl706 p0
  have cl711 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl272 hu a0
    cl706 p0
  have cl712 : col 29 = 0 → False := fun a0 =>
    let p0 := fun hu => cl275 hu a0
    cl706 p0
  have cl714 : col 41 = 1 → col 38 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl213 hu a0
    let p1 := fun hu => cl258 hu a0
    let p2 := fun hu => cl432 hu
    let p3 := of_not_ne (fun hu => cl34 hu p1 p2)
    let p4 := fun hu => cl254 p3 hu
    let p5 := fun hu => cl296 hu a1
    let p6 := fun hu => cl433 hu
    let p7 := of_not_ne (fun hu => cl50 p5 hu p6)
    let p8 := fun hu => cl300 p7 hu
    let p9 := of_not_ne (fun hu => cl162 p4 p8 hu)
    let p10 := fun hu => cl211 hu p9
    let p11 := of_not_ne (fun hu => cl14 hu p0 p10)
    let p12 := of_not_ne (fun hu => cl677 hu)
    let p13 := fun hu => cl155 a1 hu
    let p14 := of_not_ne (fun hu => cl550 p12 p13 p4 hu)
    let p15 := fun hu => cl183 p14 hu
    let p16 := fun hu => cl712 hu
    let p17 := fun hu => cl705 hu
    let p18 := fun hu => cl438 hu p15 p16 p17 p10
    let p19 := fun hu => cl691 hu
    let p20 := fun hu => cl408 hu a0
    let p21 := of_not_ne (fun hu => cl146 p19 p20 hu)
    let p22 := fun hu => cl250 hu p21
    let p23 := of_not_ne (fun hu => cl30 hu p18 p22)
    cl203 p11 p23
  have cl715 : col 38 = 0 → False := fun a0 =>
    let p0 := fun hu => cl707 hu
    let p1 := fun hu => cl335 hu a0
    let p2 := fun hu => cl714 hu a0
    let p3 := fun hu => cl545 hu
    let p4 := of_not_ne (fun hu => cl166 hu p2 p3)
    let p5 := fun hu => cl398 hu p4
    let p6 := fun hu => cl681 hu
    let p7 := of_not_ne (fun hu => cl126 p5 hu p6)
    let p8 := fun hu => cl330 hu p7
    let p9 := of_not_ne (fun hu => cl66 p1 p8 hu)
    let p10 := fun hu => cl334 p9 hu
    let p11 := fun hu => cl496 hu a0 p10
    let p12 := fun hu => cl691 hu
    let p13 := of_not_ne (fun hu => cl146 p12 hu p10)
    let p14 := fun hu => cl375 hu p13
    let p15 := of_not_ne (fun hu => cl102 p11 p14 hu)
    let p16 := fun hu => cl373 p15 hu
    let p17 := fun hu => cl613 hu
    let p18 := fun hu => cl377 hu a0
    let p19 := fun hu => cl435 hu
    let p20 := of_not_ne (fun hu => cl106 p18 hu p19)
    let p21 := fun hu => cl351 hu p20
    let p22 := fun hu => cl447 hu p16 p17 p11 p21
    let p23 := fun hu => cl296 hu a0
    let p24 := fun hu => cl433 hu
    let p25 := of_not_ne (fun hu => cl50 p23 hu p24)
    let p26 := fun hu => cl225 hu p25
    let p27 := fun hu => cl680 hu
    let p28 := of_not_ne (fun hu => cl22 hu p26 p27)
    let p29 := fun hu => cl227 p28 hu
    let p30 := of_not_ne (fun hu => cl706 hu)
    let p31 := of_not_ne (fun hu => cl444 p30 hu p16 p11 p21)
    let p32 := fun hu => cl323 p31 hu
    let p33 := fun hu => cl257 hu p4
    let p34 := fun hu => cl432 hu
    let p35 := of_not_ne (fun hu => cl34 p33 hu p34)
    let p36 := fun hu => cl192 hu p35
    let p37 := fun hu => cl410 hu a0
    let p38 := of_not_ne (fun hu => cl525 p32 hu p36 p37 p6)
    let p39 := fun hu => cl390 hu p38
    let p40 := of_not_ne (fun hu => cl122 p29 p39 hu)
    let p41 := fun hu => cl316 hu p40
    let p42 := of_not_ne (fun hu => cl58 p22 hu p41)
    let p43 := fun hu => cl174 hu p42
    let p44 := fun hu => cl320 p31 hu
    let p45 := fun hu => cl711 hu
    let p46 := fun hu => cl328 p9 hu
    let p47 := of_not_ne (fun hu => cl78 hu p21 p46)
    let p48 := fun hu => cl284 hu p47
    let p49 := fun hu => cl709 hu
    let p50 := fun hu => cl340 hu p15
    let p51 := of_not_ne (fun hu => cl70 p49 hu p50)
    let p52 := fun hu => cl282 hu p51
    let p53 := of_not_ne (fun hu => cl46 p48 p52 hu)
    let p54 := fun hu => cl292 p53 hu
    let p55 := of_not_ne (fun hu => cl114 p45 hu p54)
    let p56 := fun hu => cl384 p55 hu
    let p57 := of_not_ne (fun hu => cl130 p44 p56 hu)
    let p58 := fun hu => cl178 hu p57
    cl2 p0 p43 p58
  have cl716 : col 38 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl715 hu
    let p1 := fun hu => cl683 hu
    cl154 p0 a0 p1
  have cl717 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl297 a0 hu
    cl716 p0
  have cl718 : col 16 = 1 → False := fun a0 =>
    let p0 := fun hu => cl336 a0 hu
    cl716 p0
  have cl719 : col 26 = 1 → False := fun a0 =>
    let p0 := fun hu => cl378 a0 hu
    cl716 p0
  have cl720 : col 12 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl717 hu
    let p1 := fun hu => cl433 hu
    cl50 a0 p0 p1
  have cl721 : col 26 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl719 hu
    let p1 := fun hu => cl435 hu
    cl106 a0 p0 p1
  have cl722 : col 5 = 0 → False := fun a0 =>
    let p0 := fun hu => cl224 a0 hu
    cl720 p0
  have cl723 : col 40 = 0 → False := fun a0 =>
    let p0 := fun hu => cl299 hu a0
    cl720 p0
  have cl725 : col 22 = 0 → False := fun a0 =>
    let p0 := fun hu => cl359 a0 hu
    cl721 p0
  have cl726 : col 5 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl722 hu
    let p1 := fun hu => cl680 hu
    cl22 p0 a0 p1
  have cl727 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl180 a0 hu
    cl726 p0
  have cl728 : col 30 = 1 → False := fun a0 =>
    let p0 := fun hu => cl228 hu a0
    cl726 p0
  have cl729 : col 41 = 0 → False := fun a0 =>
    let p0 := fun hu => cl212 hu a0
    let p1 := fun hu => cl723 hu
    let p2 := fun hu => cl257 hu a0
    let p3 := fun hu => cl432 hu
    let p4 := of_not_ne (fun hu => cl34 p2 hu p3)
    let p5 := fun hu => cl255 p4 hu
    let p6 := of_not_ne (fun hu => cl162 p1 p5 hu)
    let p7 := fun hu => cl211 hu p6
    let p8 := of_not_ne (fun hu => cl14 p0 hu p7)
    let p9 := fun hu => cl204 p8 hu
    let p10 := fun hu => cl192 hu p4
    let p11 := fun hu => cl725 hu
    let p12 := fun hu => cl728 hu
    let p13 := fun hu => cl727 hu
    let p14 := fun hu => cl190 hu p6
    let p15 := of_not_ne (fun hu => cl6 hu p13 p14)
    let p16 := fun hu => cl207 p8 hu
    let p17 := fun hu => cl712 hu
    let p18 := of_not_ne (fun hu => cl482 p15 hu p16 p17)
    let p19 := fun hu => cl394 hu p18
    let p20 := of_not_ne (fun hu => cl122 hu p12 p19)
    let p21 := fun hu => cl389 p20 hu
    let p22 := fun hu => cl722 hu
    let p23 := fun hu => cl615 hu p9 p7 p10 p11 p21 p14 p22
    let p24 := of_not_ne (fun hu => cl706 hu)
    let p25 := of_not_ne (fun hu => cl630 p23 hu p9 p7 p24 p10 p21 p14 p22)
    let p26 := fun hu => cl678 hu
    let p27 := fun hu => cl681 hu
    let p28 := of_not_ne (fun hu => cl525 p21 hu p10 p26 p27)
    cl324 p25 p28
  have cl730 : col 41 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl729 hu
    let p1 := fun hu => cl545 hu
    cl166 p0 a0 p1
  have cl733 : col 31 = 1 → False := fun a0 =>
    let p0 := fun hu => cl399 a0 hu
    cl730 p0
  have cl734 : col 36 = 1 → False := fun a0 =>
    let p0 := fun hu => cl408 a0 hu
    cl730 p0
  have cl736 : col 31 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl733 hu
    let p1 := fun hu => cl681 hu
    cl126 a0 p0 p1
  have cl737 : col 36 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl691 hu
    let p1 := fun hu => cl734 hu
    cl146 p0 p1 a0
  have cl739 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl329 a0 hu
    cl736 p0
  have cl741 : col 16 = 2 → False := fun a0 =>
    let p0 := fun hu => cl334 a0 hu
    cl737 p0
  have cl744 : False := 
    let p0 := fun hu => cl739 hu
    let p1 := fun hu => cl718 hu
    let p2 := fun hu => cl741 hu
    cl66 p0 p1 p2
  exact cl744
