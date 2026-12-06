import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27508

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

end PEqualNP.Outside.L_lib_27508

open PEqualNP.Outside.L_lib_27508 in
theorem PEqualNP.Outside.L_lib_27508 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 4), (0, 12), (0, 13), (1, 15), (1, 16), (1, 35), (1, 39), (1, 40), (2, 5), (2, 14), (2, 17), (3, 28), (3, 30), (3, 38), (4, 10), (4, 17), (4, 33), (5, 7), (5, 19), (5, 41), (6, 11), (6, 23), (6, 28), (7, 17), (7, 27), (7, 39), (8, 12), (8, 13), (8, 15), (8, 18), (9, 10), (9, 19), (9, 20), (9, 29), (9, 32), (9, 33), (9, 36), (9, 37), (9, 41), (10, 21), (11, 30), (11, 35), (11, 40), (12, 32), (12, 33), (13, 14), (13, 25), (14, 19), (14, 37), (15, 22), (15, 32), (16, 28), (16, 38), (17, 21), (18, 22), (18, 25), (18, 34), (20, 25), (20, 34), (21, 27), (21, 36), (22, 27), (22, 39), (23, 30), (23, 31), (23, 38), (24, 28), (24, 30), (24, 35), (25, 37), (26, 28), (26, 29), (26, 35), (27, 34), (28, 31), (28, 40), (29, 31), (29, 38), (34, 36), (39, 41)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 9) (col0 29) (col0 n)
  have h : ∀ e ∈ [(0, 2), (0, 4), (0, 12), (0, 13), (1, 15), (1, 16), (1, 35), (1, 39), (1, 40), (2, 5), (2, 14), (2, 17), (3, 28), (3, 30), (3, 38), (4, 10), (4, 17), (4, 33), (5, 7), (5, 19), (5, 41), (6, 11), (6, 23), (6, 28), (7, 17), (7, 27), (7, 39), (8, 12), (8, 13), (8, 15), (8, 18), (9, 10), (9, 19), (9, 20), (9, 29), (9, 32), (9, 33), (9, 36), (9, 37), (9, 41), (10, 21), (11, 30), (11, 35), (11, 40), (12, 32), (12, 33), (13, 14), (13, 25), (14, 19), (14, 37), (15, 22), (15, 32), (16, 28), (16, 38), (17, 21), (18, 22), (18, 25), (18, 34), (20, 25), (20, 34), (21, 27), (21, 36), (22, 27), (22, 39), (23, 30), (23, 31), (23, 38), (24, 28), (24, 30), (24, 35), (25, 37), (26, 28), (26, 29), (26, 35), (27, 34), (28, 31), (28, 40), (29, 31), (29, 38), (34, 36), (39, 41)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 9) (col0 29) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 9 = 0 := perm_left (col0 9) (col0 29)
  have cv0 : col 29 = 1 := perm_right (col0 9) (col0 29) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have cl0 : col 9 ≠ 0 → False := fun h => h cu0
  have cl1 : col 29 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl3 : col 0 = 0 → col 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl33 : col 7 = 1 → col 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl61 : col 14 = 1 → col 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl71 : col 17 = 0 → col 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl91 : col 22 = 0 → col 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl93 : col 22 = 1 → col 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl111 : col 27 = 0 → col 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 0 = 0 → col 2 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl171 : col 0 = 1 → col 2 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl172 : col 0 = 2 → col 2 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl173 : col 0 = 0 → col 4 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl174 : col 0 = 1 → col 4 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl175 : col 0 = 2 → col 4 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl176 : col 0 = 0 → col 12 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl177 : col 0 = 1 → col 12 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl178 : col 0 = 2 → col 12 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl179 : col 0 = 0 → col 13 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl180 : col 0 = 1 → col 13 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl181 : col 0 = 2 → col 13 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl183 : col 1 = 1 → col 15 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl184 : col 1 = 2 → col 15 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl185 : col 1 = 0 → col 16 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl188 : col 1 = 0 → col 35 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl191 : col 1 = 0 → col 39 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl192 : col 1 = 1 → col 39 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl193 : col 1 = 2 → col 39 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl194 : col 1 = 0 → col 40 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl197 : col 2 = 0 → col 5 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl198 : col 2 = 1 → col 5 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl199 : col 2 = 2 → col 5 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl200 : col 2 = 0 → col 14 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl201 : col 2 = 1 → col 14 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl202 : col 2 = 2 → col 14 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl203 : col 2 = 0 → col 17 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl204 : col 2 = 1 → col 17 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl205 : col 2 = 2 → col 17 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl206 : col 3 = 0 → col 28 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl207 : col 3 = 1 → col 28 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl208 : col 3 = 2 → col 28 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl210 : col 3 = 1 → col 30 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl211 : col 3 = 2 → col 30 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl212 : col 3 = 0 → col 38 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl214 : col 3 = 2 → col 38 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl216 : col 4 = 1 → col 10 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl217 : col 4 = 2 → col 10 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl218 : col 4 = 0 → col 17 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl219 : col 4 = 1 → col 17 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl220 : col 4 = 2 → col 17 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl222 : col 4 = 1 → col 33 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl223 : col 4 = 2 → col 33 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl224 : col 5 = 0 → col 7 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl225 : col 5 = 1 → col 7 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl226 : col 5 = 2 → col 7 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl228 : col 5 = 1 → col 19 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl229 : col 5 = 2 → col 19 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl231 : col 5 = 1 → col 41 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl232 : col 5 = 2 → col 41 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl233 : col 6 = 0 → col 11 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl235 : col 6 = 2 → col 11 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl237 : col 6 = 1 → col 23 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl238 : col 6 = 2 → col 23 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl239 : col 6 = 0 → col 28 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl240 : col 6 = 1 → col 28 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl241 : col 6 = 2 → col 28 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl242 : col 7 = 0 → col 17 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl243 : col 7 = 1 → col 17 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl244 : col 7 = 2 → col 17 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl245 : col 7 = 0 → col 27 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl246 : col 7 = 1 → col 27 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl247 : col 7 = 2 → col 27 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl248 : col 7 = 0 → col 39 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl249 : col 7 = 1 → col 39 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl250 : col 7 = 2 → col 39 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl251 : col 8 = 0 → col 12 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl252 : col 8 = 1 → col 12 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl253 : col 8 = 2 → col 12 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl254 : col 8 = 0 → col 13 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl255 : col 8 = 1 → col 13 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl256 : col 8 = 2 → col 13 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl257 : col 8 = 0 → col 15 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl258 : col 8 = 1 → col 15 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl259 : col 8 = 2 → col 15 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl260 : col 8 = 0 → col 18 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl261 : col 8 = 1 → col 18 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl262 : col 8 = 2 → col 18 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl263 : col 9 = 0 → col 10 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl266 : col 9 = 0 → col 19 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl269 : col 9 = 0 → col 20 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl275 : col 9 = 0 → col 32 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl278 : col 9 = 0 → col 33 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl281 : col 9 = 0 → col 36 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl284 : col 9 = 0 → col 37 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl287 : col 9 = 0 → col 41 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl291 : col 10 = 1 → col 21 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl292 : col 10 = 2 → col 21 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl293 : col 11 = 0 → col 30 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl294 : col 11 = 1 → col 30 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl295 : col 11 = 2 → col 30 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl297 : col 11 = 1 → col 35 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl298 : col 11 = 2 → col 35 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl300 : col 11 = 1 → col 40 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl301 : col 11 = 2 → col 40 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl303 : col 12 = 1 → col 32 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl304 : col 12 = 2 → col 32 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl306 : col 12 = 1 → col 33 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl307 : col 12 = 2 → col 33 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl308 : col 13 = 0 → col 14 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl309 : col 13 = 1 → col 14 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl310 : col 13 = 2 → col 14 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl311 : col 13 = 0 → col 25 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl312 : col 13 = 1 → col 25 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl313 : col 13 = 2 → col 25 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl315 : col 14 = 1 → col 19 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl316 : col 14 = 2 → col 19 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl318 : col 14 = 1 → col 37 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl319 : col 14 = 2 → col 37 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl320 : col 15 = 0 → col 22 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl321 : col 15 = 1 → col 22 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl322 : col 15 = 2 → col 22 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl324 : col 15 = 1 → col 32 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl325 : col 15 = 2 → col 32 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl327 : col 16 = 1 → col 28 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl331 : col 16 = 2 → col 38 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl332 : col 17 = 0 → col 21 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl333 : col 17 = 1 → col 21 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl334 : col 17 = 2 → col 21 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl335 : col 18 = 0 → col 22 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl336 : col 18 = 1 → col 22 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl337 : col 18 = 2 → col 22 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl338 : col 18 = 0 → col 25 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl339 : col 18 = 1 → col 25 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl340 : col 18 = 2 → col 25 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl341 : col 18 = 0 → col 34 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl342 : col 18 = 1 → col 34 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl343 : col 18 = 2 → col 34 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl345 : col 20 = 1 → col 25 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl346 : col 20 = 2 → col 25 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl348 : col 20 = 1 → col 34 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl349 : col 20 = 2 → col 34 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl350 : col 21 = 0 → col 27 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl351 : col 21 = 1 → col 27 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl352 : col 21 = 2 → col 27 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl354 : col 21 = 1 → col 36 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl355 : col 21 = 2 → col 36 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl356 : col 22 = 0 → col 27 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl357 : col 22 = 1 → col 27 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl358 : col 22 = 2 → col 27 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl359 : col 22 = 0 → col 39 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl360 : col 22 = 1 → col 39 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl361 : col 22 = 2 → col 39 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl362 : col 23 = 0 → col 30 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl363 : col 23 = 1 → col 30 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl364 : col 23 = 2 → col 30 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl365 : col 23 = 0 → col 31 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl367 : col 23 = 2 → col 31 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl368 : col 23 = 0 → col 38 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl370 : col 23 = 2 → col 38 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl371 : col 24 = 0 → col 28 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl372 : col 24 = 1 → col 28 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl373 : col 24 = 2 → col 28 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl374 : col 24 = 0 → col 30 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl376 : col 24 = 2 → col 30 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl378 : col 24 = 1 → col 35 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl379 : col 24 = 2 → col 35 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl381 : col 25 = 1 → col 37 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl382 : col 25 = 2 → col 37 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl383 : col 26 = 0 → col 28 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl387 : col 26 = 1 → col 29 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl391 : col 26 = 2 → col 35 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl392 : col 27 = 0 → col 34 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl393 : col 27 = 1 → col 34 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl394 : col 27 = 2 → col 34 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl395 : col 28 = 0 → col 31 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl397 : col 28 = 2 → col 31 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl399 : col 28 = 1 → col 40 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl400 : col 28 = 2 → col 40 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl402 : col 29 = 1 → col 31 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl405 : col 29 = 1 → col 38 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl408 : col 34 = 1 → col 36 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl409 : col 34 = 2 → col 36 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl411 : col 39 = 1 → col 41 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl412 : col 39 = 2 → col 41 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl417 : col 10 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl263 p0 a0
  have cl418 : col 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl266 p0 a0
  have cl419 : col 20 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl269 p0 a0
  have cl420 : col 32 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl275 p0 a0
  have cl421 : col 33 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl278 p0 a0
  have cl422 : col 36 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl281 p0 a0
  have cl423 : col 37 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl284 p0 a0
  have cl424 : col 41 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl287 p0 a0
  have cl425 : col 26 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl387 a0 p0
  have cl426 : col 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl402 p0 a0
  have cl427 : col 38 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl405 p0 a0
  have cl428 : col 38 = 2 → col 1 = 0 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl188 a1 hu
    let p1 := fun hu => cl185 a1 hu
    let p2 := fun hu => cl331 hu a0
    let p3 := of_not_ne (fun hu => cl66 p1 hu p2)
    let p4 := fun hu => cl327 p3 hu
    let p5 := fun hu => cl400 hu a2
    let p6 := of_not_ne (fun hu => cl114 hu p4 p5)
    let p7 := fun hu => cl383 hu p6
    let p8 := fun hu => cl425 hu
    let p9 := of_not_ne (fun hu => cl106 p7 p8 hu)
    let p10 := fun hu => cl391 p9 hu
    let p11 := of_not_ne (fun hu => cl142 p0 hu p10)
    let p12 := fun hu => cl297 hu p11
    let p13 := fun hu => cl301 hu a2
    let p14 := of_not_ne (fun hu => cl46 hu p12 p13)
    let p15 := fun hu => cl293 p14 hu
    let p16 := fun hu => cl206 hu p6
    let p17 := fun hu => cl214 hu a0
    let p18 := of_not_ne (fun hu => cl14 p16 hu p17)
    let p19 := fun hu => cl210 p18 hu
    let p20 := fun hu => cl371 hu p6
    let p21 := fun hu => cl378 hu p11
    let p22 := of_not_ne (fun hu => cl98 p20 p21 hu)
    let p23 := fun hu => cl376 p22 hu
    cl122 p15 p19 p23
  have cl429 : col 23 = 2 → col 6 ≠ 0 → col 28 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl426 hu
    let p1 := fun hu => cl367 a0 hu
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl395 hu p2
    let p4 := fun hu => cl238 hu a0
    let p5 := of_not_ne (fun hu => cl26 a1 hu p4)
    let p6 := fun hu => cl240 p5 hu
    cl114 p3 p6 a2
  have cl430 : col 35 = 1 → col 38 = 0 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl378 hu a0
    let p1 := fun hu => cl297 hu a0
    let p2 := fun hu => cl301 hu a2
    let p3 := of_not_ne (fun hu => cl46 hu p1 p2)
    let p4 := fun hu => cl293 p3 hu
    let p5 := fun hu => cl368 hu a1
    let p6 := fun hu => cl233 hu p3
    let p7 := fun hu => cl400 hu a2
    let p8 := fun hu => cl429 hu p6 p7
    let p9 := of_not_ne (fun hu => cl94 p5 hu p8)
    let p10 := fun hu => cl363 p9 hu
    let p11 := of_not_ne (fun hu => cl122 p4 p10 hu)
    let p12 := fun hu => cl376 hu p11
    let p13 := of_not_ne (fun hu => cl98 hu p0 p12)
    let p14 := fun hu => cl371 p13 hu
    let p15 := fun hu => cl212 hu a1
    let p16 := fun hu => cl211 hu p11
    let p17 := of_not_ne (fun hu => cl14 p15 hu p16)
    let p18 := fun hu => cl207 p17 hu
    cl114 p14 p18 p7
  have cl431 : col 1 = 0 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl428 hu a0 a1
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl368 hu p2
    let p4 := fun hu => cl425 hu
    let p5 := fun hu => cl188 a0 hu
    let p6 := fun hu => cl430 hu p2 a1
    let p7 := of_not_ne (fun hu => cl142 p5 p6 hu)
    let p8 := fun hu => cl391 hu p7
    let p9 := of_not_ne (fun hu => cl106 hu p4 p8)
    let p10 := fun hu => cl383 p9 hu
    let p11 := fun hu => cl400 hu a1
    let p12 := of_not_ne (fun hu => cl114 p10 hu p11)
    let p13 := fun hu => cl372 hu p12
    let p14 := fun hu => cl379 hu p7
    let p15 := of_not_ne (fun hu => cl98 hu p13 p14)
    let p16 := fun hu => cl374 p15 hu
    let p17 := fun hu => cl212 hu p2
    let p18 := fun hu => cl207 hu p12
    let p19 := of_not_ne (fun hu => cl14 p17 p18 hu)
    let p20 := fun hu => cl211 p19 hu
    let p21 := of_not_ne (fun hu => cl122 p16 hu p20)
    let p22 := fun hu => cl363 hu p21
    let p23 := of_not_ne (fun hu => cl94 p3 p22 hu)
    let p24 := fun hu => cl294 hu p21
    let p25 := fun hu => cl301 hu a1
    let p26 := of_not_ne (fun hu => cl46 hu p24 p25)
    let p27 := fun hu => cl233 hu p26
    cl429 p23 p27 p11
  have cl432 : col 2 = 1 → col 0 ≠ 0 → col 13 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl201 a0 hu
    let p1 := of_not_ne (fun hu => cl58 hu p0 a3)
    let p2 := fun hu => cl308 hu p1
    let p3 := fun hu => cl171 hu a0
    let p4 := of_not_ne (fun hu => cl2 a1 p3 hu)
    let p5 := fun hu => cl181 p4 hu
    cl54 p2 a2 p5
  have cl433 : col 0 ≠ 0 → col 13 ≠ 1 → col 2 ≠ 0 → col 17 ≠ 1 → col 4 ≠ 2 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl432 hu a0 a1 a5
    let p1 := of_not_ne (fun hu => cl10 a2 p0 hu)
    let p2 := fun hu => cl205 p1 hu
    let p3 := of_not_ne (fun hu => cl70 hu a3 p2)
    let p4 := fun hu => cl218 hu p3
    let p5 := fun hu => cl172 hu p1
    let p6 := of_not_ne (fun hu => cl2 a0 hu p5)
    let p7 := fun hu => cl174 p6 hu
    cl18 p4 p7 a4
  have cl434 : col 13 ≠ 1 → col 2 ≠ 0 → col 17 ≠ 1 → col 8 ≠ 0 → col 33 = 2 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl223 hu a4
    let p1 := of_not_ne (fun hu => cl433 hu a0 a1 a2 p0 a5)
    let p2 := fun hu => cl176 p1 hu
    let p3 := fun hu => cl307 hu a4
    let p4 := of_not_ne (fun hu => cl50 p2 hu p3)
    let p5 := fun hu => cl252 hu p4
    let p6 := fun hu => cl179 p1 hu
    let p7 := of_not_ne (fun hu => cl54 p6 a0 hu)
    let p8 := fun hu => cl256 hu p7
    cl34 a3 p5 p8
  have cl435 : col 13 = 1 → col 8 ≠ 0 → col 18 ≠ 1 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl312 a0 hu
    let p1 := of_not_ne (fun hu => cl102 hu p0 a3)
    let p2 := fun hu => cl338 hu p1
    let p3 := fun hu => cl255 hu a0
    let p4 := of_not_ne (fun hu => cl34 a1 p3 hu)
    let p5 := fun hu => cl262 p4 hu
    cl74 p2 a2 p5
  have cl436 : col 17 = 1 → col 27 ≠ 1 → col 21 ≠ 2 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl333 a0 hu
    let p1 := of_not_ne (fun hu => cl86 hu p0 a2)
    let p2 := fun hu => cl350 p1 hu
    let p3 := fun hu => cl243 hu a0
    let p4 := of_not_ne (fun hu => cl30 a3 p3 hu)
    let p5 := fun hu => cl247 p4 hu
    cl110 p2 a1 p5
  have cl437 : col 2 = 0 → col 17 ≠ 1 → col 7 ≠ 0 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl197 a0 hu
    let p1 := of_not_ne (fun hu => cl22 p0 hu a3)
    let p2 := fun hu => cl225 p1 hu
    let p3 := fun hu => cl203 a0 hu
    let p4 := of_not_ne (fun hu => cl70 p3 a1 hu)
    let p5 := fun hu => cl244 hu p4
    cl30 a2 p2 p5
  have cl438 : col 8 = 0 → col 12 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl251 a0 hu
    let p2 := of_not_ne (fun hu => cl50 p1 hu a1)
    let p3 := fun hu => cl303 p2 hu
    let p4 := fun hu => cl257 a0 hu
    let p5 := of_not_ne (fun hu => cl62 p4 a2 hu)
    let p6 := fun hu => cl325 p5 hu
    cl130 p0 p3 p6
  have cl439 : col 33 = 2 → col 2 ≠ 0 → col 17 ≠ 1 → col 18 ≠ 1 → col 37 = 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl307 hu a0
    let p1 := fun hu => cl438 hu p0 a5
    let p2 := fun hu => cl319 hu a4
    let p3 := of_not_ne (fun hu => cl434 hu a1 a2 p1 a0 p2)
    let p4 := fun hu => cl382 hu a4
    cl435 p3 p1 a3 p4
  have cl440 : col 4 = 2 → col 17 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl220 a0 hu
    let p1 := of_not_ne (fun hu => cl70 hu a1 p0)
    let p2 := fun hu => cl332 p1 hu
    let p3 := fun hu => cl417 hu
    let p4 := fun hu => cl217 a0 hu
    let p5 := of_not_ne (fun hu => cl42 p3 hu p4)
    let p6 := fun hu => cl291 p5 hu
    cl86 p2 p6 a2
  have cl441 : col 34 = 1 → col 21 ≠ 2 → col 37 = 2 → col 7 ≠ 0 → col 15 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl421 hu
    let p1 := fun hu => cl393 hu a0
    let p2 := fun hu => cl436 hu p1 a1 a3
    let p3 := fun hu => cl437 hu p2 a3 a5
    let p4 := fun hu => cl342 hu a0
    let p5 := fun hu => cl439 hu p3 p2 p4 a2 a4
    let p6 := of_not_ne (fun hu => cl134 p0 hu p5)
    let p7 := fun hu => cl222 hu p6
    let p8 := fun hu => cl440 hu p2 a1
    let p9 := of_not_ne (fun hu => cl18 hu p7 p8)
    let p10 := fun hu => cl173 hu p9
    let p11 := fun hu => cl319 hu a2
    let p12 := of_not_ne (fun hu => cl433 p10 hu p3 p2 p8 p11)
    let p13 := fun hu => cl180 hu p12
    let p14 := fun hu => cl382 hu a2
    let p15 := of_not_ne (fun hu => cl435 p12 hu p4 p14)
    let p16 := of_not_ne (fun hu => cl438 p15 hu a4)
    let p17 := fun hu => cl178 hu p16
    cl2 p10 p13 p17
  have cl442 : col 18 ≠ 1 → col 4 ≠ 2 → col 17 ≠ 1 → col 13 = 1 → col 37 = 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl180 hu a3
    let p1 := fun hu => cl382 hu a4
    let p2 := of_not_ne (fun hu => cl435 a3 hu a0 p1)
    let p3 := of_not_ne (fun hu => cl438 p2 hu a5)
    let p4 := fun hu => cl178 hu p3
    let p5 := of_not_ne (fun hu => cl2 hu p0 p4)
    let p6 := fun hu => cl173 p5 hu
    let p7 := fun hu => cl421 hu
    let p8 := fun hu => cl307 p3 hu
    let p9 := of_not_ne (fun hu => cl134 p7 hu p8)
    let p10 := fun hu => cl222 hu p9
    cl18 p6 p10 a1
  have cl443 : col 17 ≠ 1 → col 13 = 1 → col 27 ≠ 0 → col 21 ≠ 2 → col 37 = 2 → col 22 ≠ 0 → col 7 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl440 hu a0 a3
    let p1 := of_not_ne (fun hu => cl442 hu p0 a0 a1 a4 a7)
    let p2 := fun hu => cl336 p1 hu
    let p3 := of_not_ne (fun hu => cl90 a5 p2 hu)
    let p4 := fun hu => cl358 p3 hu
    let p5 := of_not_ne (fun hu => cl110 a2 hu p4)
    let p6 := fun hu => cl351 hu p5
    let p7 := of_not_ne (fun hu => cl86 hu p6 a3)
    let p8 := fun hu => cl332 hu p7
    let p9 := fun hu => cl246 hu p5
    let p10 := of_not_ne (fun hu => cl30 a6 p9 hu)
    let p11 := fun hu => cl244 p10 hu
    cl70 p8 a0 p11
  have cl444 : col 13 = 1 → col 27 ≠ 0 → col 21 ≠ 2 → col 37 = 2 → col 22 ≠ 0 → col 7 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl180 hu a0
    let p1 := fun hu => cl309 a0 hu
    let p2 := fun hu => cl319 hu a3
    let p3 := of_not_ne (fun hu => cl58 hu p1 p2)
    let p4 := fun hu => cl200 hu p3
    let p5 := of_not_ne (fun hu => cl443 hu a0 a1 a2 a3 a4 a5 a6)
    let p6 := fun hu => cl204 hu p5
    let p7 := of_not_ne (fun hu => cl10 p4 p6 hu)
    let p8 := fun hu => cl172 hu p7
    let p9 := of_not_ne (fun hu => cl2 hu p0 p8)
    let p10 := fun hu => cl176 p9 hu
    let p11 := fun hu => cl421 hu
    let p12 := fun hu => cl173 p9 hu
    let p13 := fun hu => cl219 hu p5
    let p14 := of_not_ne (fun hu => cl18 p12 p13 hu)
    let p15 := fun hu => cl223 p14 hu
    let p16 := of_not_ne (fun hu => cl134 p11 hu p15)
    let p17 := fun hu => cl306 hu p16
    let p18 := of_not_ne (fun hu => cl436 p5 hu a2 a5)
    let p19 := fun hu => cl357 hu p18
    let p20 := of_not_ne (fun hu => cl90 a4 p19 hu)
    let p21 := fun hu => cl322 hu p20
    let p22 := of_not_ne (fun hu => cl62 hu a6 p21)
    let p23 := fun hu => cl257 hu p22
    let p24 := fun hu => cl255 hu a0
    let p25 := of_not_ne (fun hu => cl34 p23 p24 hu)
    let p26 := fun hu => cl253 p25 hu
    cl50 p10 p17 p26
  have cl445 : col 22 = 2 → col 13 ≠ 1 → col 18 ≠ 0 → col 25 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl337 hu a0
    let p1 := of_not_ne (fun hu => cl74 a2 hu p0)
    let p2 := fun hu => cl339 p1 hu
    let p3 := of_not_ne (fun hu => cl102 hu p2 a3)
    let p4 := fun hu => cl311 hu p3
    let p5 := fun hu => cl322 hu a0
    let p6 := of_not_ne (fun hu => cl62 hu a4 p5)
    let p7 := fun hu => cl257 hu p6
    let p8 := fun hu => cl261 hu p1
    let p9 := of_not_ne (fun hu => cl34 p7 p8 hu)
    let p10 := fun hu => cl256 p9 hu
    cl54 p4 a1 p10
  have cl446 : col 36 = 2 → col 37 = 2 → col 22 ≠ 0 → col 7 ≠ 0 → col 15 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl355 hu a0
    let p1 := fun hu => cl441 hu p0 a1 a3 a4 a5
    let p2 := fun hu => cl409 hu a0
    let p3 := of_not_ne (fun hu => cl138 hu p1 p2)
    let p4 := fun hu => cl392 hu p3
    let p5 := fun hu => cl444 hu p4 p0 a1 a2 a3 a4
    let p6 := fun hu => cl341 hu p3
    let p7 := fun hu => cl382 hu a1
    let p8 := fun hu => cl445 hu p5 p6 p7 a4
    let p9 := of_not_ne (fun hu => cl90 a2 hu p8)
    let p10 := fun hu => cl357 p9 hu
    let p11 := fun hu => cl436 hu p10 p0 a3
    let p12 := fun hu => cl437 hu p11 a3 a5
    let p13 := fun hu => cl440 hu p11 p0
    let p14 := fun hu => cl319 hu a1
    let p15 := of_not_ne (fun hu => cl433 hu p5 p12 p11 p13 p14)
    let p16 := fun hu => cl421 hu
    let p17 := fun hu => cl336 hu p9
    let p18 := fun hu => cl439 hu p12 p11 p17 a1 a4
    let p19 := of_not_ne (fun hu => cl134 p16 hu p18)
    let p20 := fun hu => cl222 hu p19
    let p21 := of_not_ne (fun hu => cl18 hu p20 p13)
    cl173 p15 p21
  have cl447 : col 22 = 1 → col 21 ≠ 2 → col 13 ≠ 1 → col 37 = 2 → col 7 ≠ 0 → col 15 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl357 a0 hu
    let p1 := fun hu => cl436 hu p0 a1 a4
    let p2 := fun hu => cl437 hu p1 a4 a6
    let p3 := fun hu => cl440 hu p1 a1
    let p4 := fun hu => cl319 hu a3
    let p5 := of_not_ne (fun hu => cl433 hu a2 p2 p1 p3 p4)
    let p6 := fun hu => cl421 hu
    let p7 := fun hu => cl336 hu a0
    let p8 := fun hu => cl439 hu p2 p1 p7 a3 a5
    let p9 := of_not_ne (fun hu => cl134 p6 hu p8)
    let p10 := fun hu => cl222 hu p9
    let p11 := of_not_ne (fun hu => cl18 hu p10 p3)
    cl173 p5 p11
  have cl448 : col 18 = 0 → col 34 ≠ 1 → col 25 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl419 hu
    let p1 := fun hu => cl338 a0 hu
    let p2 := of_not_ne (fun hu => cl102 p1 hu a2)
    let p3 := fun hu => cl345 hu p2
    let p4 := fun hu => cl341 a0 hu
    let p5 := of_not_ne (fun hu => cl138 p4 a1 hu)
    let p6 := fun hu => cl349 hu p5
    cl82 p0 p3 p6
  have cl449 : col 13 ≠ 1 → col 37 = 2 → col 22 ≠ 0 → col 7 ≠ 0 → col 15 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl422 hu
    let p1 := fun hu => cl446 hu a1 a2 a3 a4 a5
    let p2 := of_not_ne (fun hu => cl146 p0 hu p1)
    let p3 := fun hu => cl408 hu p2
    let p4 := fun hu => cl382 hu a1
    let p5 := fun hu => cl448 hu p3 p4
    let p6 := fun hu => cl445 hu a0 p5 p4 a4
    let p7 := of_not_ne (fun hu => cl90 a2 hu p6)
    let p8 := fun hu => cl357 p7 hu
    let p9 := of_not_ne (fun hu => cl447 p7 hu a0 a1 a3 a4 a5)
    let p10 := fun hu => cl352 p9 hu
    let p11 := of_not_ne (fun hu => cl110 hu p8 p10)
    let p12 := fun hu => cl336 hu p7
    let p13 := of_not_ne (fun hu => cl74 p5 p12 hu)
    let p14 := fun hu => cl343 p13 hu
    let p15 := of_not_ne (fun hu => cl138 hu p3 p14)
    cl392 p11 p15
  have cl450 : col 4 = 2 → col 12 ≠ 2 → col 0 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl175 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a2 p0)
    let p2 := fun hu => cl176 p1 hu
    let p3 := fun hu => cl421 hu
    let p4 := fun hu => cl223 a0 hu
    let p5 := of_not_ne (fun hu => cl134 p3 hu p4)
    let p6 := fun hu => cl306 hu p5
    cl50 p2 p6 a1
  have cl451 : col 27 ≠ 0 → col 13 = 1 → col 37 = 2 → col 22 ≠ 0 → col 7 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl309 a1 hu
    let p1 := fun hu => cl319 hu a2
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl200 hu p2
    let p4 := fun hu => cl417 hu
    let p5 := of_not_ne (fun hu => cl444 a1 a0 hu a2 a3 a4 a5)
    let p6 := fun hu => cl292 hu p5
    let p7 := of_not_ne (fun hu => cl42 p4 hu p6)
    let p8 := fun hu => cl216 hu p7
    let p9 := fun hu => cl352 p5 hu
    let p10 := of_not_ne (fun hu => cl110 a0 hu p9)
    let p11 := fun hu => cl357 hu p10
    let p12 := of_not_ne (fun hu => cl90 a3 p11 hu)
    let p13 := fun hu => cl322 hu p12
    let p14 := of_not_ne (fun hu => cl62 hu a5 p13)
    let p15 := fun hu => cl257 hu p14
    let p16 := fun hu => cl255 hu a1
    let p17 := of_not_ne (fun hu => cl34 p15 p16 hu)
    let p18 := fun hu => cl253 p17 hu
    let p19 := fun hu => cl180 hu a1
    let p20 := fun hu => cl450 hu p18 p19
    let p21 := of_not_ne (fun hu => cl18 hu p8 p20)
    let p22 := fun hu => cl218 p21 hu
    let p23 := fun hu => cl334 hu p5
    let p24 := of_not_ne (fun hu => cl70 p22 hu p23)
    let p25 := fun hu => cl204 hu p24
    let p26 := fun hu => cl173 hu p21
    let p27 := of_not_ne (fun hu => cl2 p26 p19 hu)
    let p28 := fun hu => cl172 p27 hu
    cl10 p3 p25 p28
  have cl452 : col 37 = 2 → col 22 ≠ 0 → col 7 ≠ 0 → col 15 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl449 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl309 p0 hu
    let p2 := fun hu => cl319 hu a0
    let p3 := of_not_ne (fun hu => cl58 hu p1 p2)
    let p4 := fun hu => cl200 hu p3
    let p5 := fun hu => cl417 hu
    let p6 := of_not_ne (fun hu => cl451 hu p0 a0 a1 a2 a3)
    let p7 := fun hu => cl350 hu p6
    let p8 := fun hu => cl422 hu
    let p9 := fun hu => cl446 hu a0 a1 a2 a3 a4
    let p10 := of_not_ne (fun hu => cl146 p8 hu p9)
    let p11 := fun hu => cl354 hu p10
    let p12 := of_not_ne (fun hu => cl86 p7 p11 hu)
    let p13 := fun hu => cl292 hu p12
    let p14 := of_not_ne (fun hu => cl42 p5 hu p13)
    let p15 := fun hu => cl216 hu p14
    let p16 := fun hu => cl408 hu p10
    let p17 := fun hu => cl382 hu a0
    let p18 := fun hu => cl448 hu p16 p17
    let p19 := fun hu => cl392 p6 hu
    let p20 := of_not_ne (fun hu => cl138 p19 p16 hu)
    let p21 := fun hu => cl343 hu p20
    let p22 := of_not_ne (fun hu => cl74 p18 hu p21)
    let p23 := fun hu => cl336 p22 hu
    let p24 := of_not_ne (fun hu => cl90 a1 p23 hu)
    let p25 := fun hu => cl322 hu p24
    let p26 := of_not_ne (fun hu => cl62 hu a3 p25)
    let p27 := fun hu => cl257 hu p26
    let p28 := fun hu => cl255 hu p0
    let p29 := of_not_ne (fun hu => cl34 p27 p28 hu)
    let p30 := fun hu => cl253 p29 hu
    let p31 := fun hu => cl180 hu p0
    let p32 := fun hu => cl450 hu p30 p31
    let p33 := of_not_ne (fun hu => cl18 hu p15 p32)
    let p34 := fun hu => cl218 p33 hu
    let p35 := fun hu => cl334 hu p12
    let p36 := of_not_ne (fun hu => cl70 p34 hu p35)
    let p37 := fun hu => cl204 hu p36
    let p38 := fun hu => cl173 hu p33
    let p39 := of_not_ne (fun hu => cl2 p38 p31 hu)
    let p40 := fun hu => cl172 p39 hu
    cl10 p4 p37 p40
  have cl453 : col 2 = 0 → col 14 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl197 a0 hu
    let p2 := of_not_ne (fun hu => cl22 p1 hu a2)
    let p3 := fun hu => cl228 p2 hu
    let p4 := fun hu => cl200 a0 hu
    let p5 := of_not_ne (fun hu => cl58 p4 a1 hu)
    let p6 := fun hu => cl316 p5 hu
    cl78 p0 p3 p6
  have cl454 : col 34 = 1 → col 8 ≠ 0 → col 13 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl419 hu
    let p1 := fun hu => cl348 hu a0
    let p2 := of_not_ne (fun hu => cl82 p0 p1 hu)
    let p3 := fun hu => cl342 hu a0
    let p4 := of_not_ne (fun hu => cl435 a2 a1 p3 hu)
    cl346 p2 p4
  have cl455 : col 34 = 2 → col 27 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl394 hu a0
    let p1 := of_not_ne (fun hu => cl110 hu a1 p0)
    let p2 := fun hu => cl350 hu p1
    let p3 := fun hu => cl422 hu
    let p4 := fun hu => cl409 a0 hu
    let p5 := of_not_ne (fun hu => cl146 p3 hu p4)
    let p6 := fun hu => cl354 hu p5
    cl86 p2 p6 a2
  have cl456 : col 17 = 2 → col 34 ≠ 1 → col 18 ≠ 2 → col 39 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl359 hu a3
    let p1 := fun hu => cl248 hu a3
    let p2 := fun hu => cl244 hu a0
    let p3 := of_not_ne (fun hu => cl30 p1 hu p2)
    let p4 := fun hu => cl246 p3 hu
    let p5 := fun hu => cl334 a0 hu
    let p6 := fun hu => cl455 hu p4 p5
    let p7 := of_not_ne (fun hu => cl138 hu a1 p6)
    let p8 := fun hu => cl341 hu p7
    let p9 := of_not_ne (fun hu => cl74 p8 hu a2)
    let p10 := fun hu => cl336 p9 hu
    let p11 := fun hu => cl392 hu p7
    let p12 := of_not_ne (fun hu => cl110 p11 p4 hu)
    let p13 := fun hu => cl358 hu p12
    cl90 p0 p10 p13
  have cl457 : col 0 = 2 → col 4 ≠ 2 → col 13 = 1 → col 2 ≠ 0 → col 39 = 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl359 hu a4
    let p1 := fun hu => cl178 a0 hu
    let p2 := fun hu => cl438 hu p1 a5
    let p3 := fun hu => cl454 hu p2 a2
    let p4 := fun hu => cl172 a0 hu
    let p5 := of_not_ne (fun hu => cl10 a3 hu p4)
    let p6 := fun hu => cl204 p5 hu
    let p7 := fun hu => cl255 hu a2
    let p8 := of_not_ne (fun hu => cl34 p2 p7 hu)
    let p9 := fun hu => cl262 p8 hu
    let p10 := fun hu => cl456 hu p3 p9 a4
    let p11 := of_not_ne (fun hu => cl70 hu p6 p10)
    let p12 := fun hu => cl332 p11 hu
    let p13 := fun hu => cl417 hu
    let p14 := fun hu => cl218 hu p11
    let p15 := of_not_ne (fun hu => cl18 p14 hu a1)
    let p16 := fun hu => cl216 p15 hu
    let p17 := of_not_ne (fun hu => cl42 p13 p16 hu)
    let p18 := fun hu => cl292 p17 hu
    let p19 := of_not_ne (fun hu => cl86 p12 hu p18)
    let p20 := fun hu => cl351 p19 hu
    let p21 := fun hu => cl455 hu p20 p18
    let p22 := of_not_ne (fun hu => cl138 hu p3 p21)
    let p23 := fun hu => cl341 hu p22
    let p24 := of_not_ne (fun hu => cl74 p23 hu p9)
    let p25 := fun hu => cl336 p24 hu
    let p26 := fun hu => cl392 hu p22
    let p27 := of_not_ne (fun hu => cl110 p26 p20 hu)
    let p28 := fun hu => cl358 hu p27
    cl90 p0 p25 p28
  have cl458 : col 4 = 1 → col 13 = 1 → col 39 = 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl359 hu a2
    let p1 := fun hu => cl421 hu
    let p2 := fun hu => cl222 a0 hu
    let p3 := of_not_ne (fun hu => cl134 p1 p2 hu)
    let p4 := fun hu => cl307 hu p3
    let p5 := fun hu => cl438 hu p4 a3
    let p6 := fun hu => cl454 hu p5 a1
    let p7 := fun hu => cl219 a0 hu
    let p8 := fun hu => cl255 hu a1
    let p9 := of_not_ne (fun hu => cl34 p5 p8 hu)
    let p10 := fun hu => cl262 p9 hu
    let p11 := fun hu => cl456 hu p6 p10 a2
    let p12 := of_not_ne (fun hu => cl70 hu p7 p11)
    let p13 := fun hu => cl332 p12 hu
    let p14 := fun hu => cl417 hu
    let p15 := fun hu => cl216 a0 hu
    let p16 := of_not_ne (fun hu => cl42 p14 p15 hu)
    let p17 := fun hu => cl292 p16 hu
    let p18 := of_not_ne (fun hu => cl86 p13 hu p17)
    let p19 := fun hu => cl351 p18 hu
    let p20 := fun hu => cl455 hu p19 p17
    let p21 := of_not_ne (fun hu => cl138 hu p6 p20)
    let p22 := fun hu => cl341 hu p21
    let p23 := of_not_ne (fun hu => cl74 p22 hu p10)
    let p24 := fun hu => cl336 p23 hu
    let p25 := fun hu => cl392 hu p21
    let p26 := of_not_ne (fun hu => cl110 p25 p19 hu)
    let p27 := fun hu => cl358 hu p26
    cl90 p0 p24 p27
  have cl459 : col 17 ≠ 1 → col 17 ≠ 2 → col 21 ≠ 2 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl70 hu a0 a1)
    let p1 := fun hu => cl218 hu p0
    let p2 := fun hu => cl440 hu a0 a2
    cl18 p1 a3 p2
  have cl460 : col 17 = 1 → col 21 ≠ 2 → col 4 ≠ 1 → col 8 ≠ 1 → col 0 ≠ 1 → col 2 ≠ 0 → col 22 ≠ 0 → col 7 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl436 a0 hu a1 a7)
    let p1 := fun hu => cl357 hu p0
    let p2 := of_not_ne (fun hu => cl90 a6 p1 hu)
    let p3 := fun hu => cl322 hu p2
    let p4 := of_not_ne (fun hu => cl62 hu a8 p3)
    let p5 := fun hu => cl257 hu p4
    let p6 := of_not_ne (fun hu => cl34 p5 a3 hu)
    let p7 := fun hu => cl204 hu a0
    let p8 := of_not_ne (fun hu => cl10 a5 p7 hu)
    let p9 := fun hu => cl172 hu p8
    let p10 := of_not_ne (fun hu => cl2 hu a4 p9)
    let p11 := fun hu => cl173 p10 hu
    let p12 := of_not_ne (fun hu => cl18 p11 a2 hu)
    let p13 := of_not_ne (fun hu => cl450 p12 hu a4)
    cl253 p6 p13
  have cl461 : col 4 ≠ 2 → col 13 = 1 → col 2 ≠ 0 → col 39 = 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl180 hu a1
    let p1 := fun hu => cl457 hu a0 a1 a2 a3 a4
    let p2 := of_not_ne (fun hu => cl2 hu p0 p1)
    let p3 := fun hu => cl458 hu a1 a3 a4
    let p4 := of_not_ne (fun hu => cl18 hu p3 a0)
    cl173 p2 p4
  have cl462 : col 21 ≠ 2 → col 4 = 2 → col 4 ≠ 1 → col 8 ≠ 1 → col 0 ≠ 1 → col 2 ≠ 0 → col 22 ≠ 0 → col 7 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl440 a1 hu a0)
    cl460 p0 a0 a2 a3 a4 a5 a6 a7 a8
  have cl463 : col 13 = 1 → col 2 ≠ 0 → col 39 = 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl359 hu a2
    let p1 := fun hu => cl255 hu a0
    let p2 := of_not_ne (fun hu => cl461 hu a0 a1 a2 a3)
    let p3 := fun hu => cl180 hu a0
    let p4 := of_not_ne (fun hu => cl450 p2 hu p3)
    let p5 := fun hu => cl253 hu p4
    let p6 := of_not_ne (fun hu => cl34 hu p1 p5)
    let p7 := fun hu => cl257 p6 hu
    let p8 := of_not_ne (fun hu => cl62 p7 a3 hu)
    let p9 := fun hu => cl322 p8 hu
    let p10 := of_not_ne (fun hu => cl90 p0 hu p9)
    let p11 := fun hu => cl357 p10 hu
    let p12 := fun hu => cl458 hu a0 a2 a3
    let p13 := fun hu => cl248 hu a2
    let p14 := of_not_ne (fun hu => cl462 hu p2 p12 p1 p3 a1 p0 p13 a3)
    let p15 := fun hu => cl352 p14 hu
    let p16 := of_not_ne (fun hu => cl110 hu p11 p15)
    let p17 := fun hu => cl392 p16 hu
    let p18 := fun hu => cl422 hu
    let p19 := fun hu => cl355 p14 hu
    let p20 := of_not_ne (fun hu => cl146 p18 hu p19)
    let p21 := fun hu => cl408 hu p20
    let p22 := fun hu => cl260 p6 hu
    let p23 := fun hu => cl336 hu p10
    let p24 := of_not_ne (fun hu => cl74 p22 p23 hu)
    let p25 := fun hu => cl343 p24 hu
    cl138 p17 p21 p25
  have cl464 : col 25 ≠ 2 → col 21 = 2 → col 13 ≠ 1 → col 22 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl422 hu
    let p1 := fun hu => cl355 a1 hu
    let p2 := of_not_ne (fun hu => cl146 p0 hu p1)
    let p3 := fun hu => cl408 hu p2
    let p4 := fun hu => cl448 hu p3 a0
    let p5 := fun hu => cl445 hu a2 p4 a0 a4
    let p6 := of_not_ne (fun hu => cl90 a3 hu p5)
    let p7 := fun hu => cl357 p6 hu
    let p8 := fun hu => cl352 a1 hu
    let p9 := of_not_ne (fun hu => cl110 hu p7 p8)
    let p10 := fun hu => cl392 p9 hu
    let p11 := fun hu => cl336 hu p6
    let p12 := of_not_ne (fun hu => cl74 p4 p11 hu)
    let p13 := fun hu => cl343 p12 hu
    cl138 p10 p3 p13
  have cl465 : col 21 = 2 → col 13 ≠ 1 → col 2 ≠ 0 → col 14 ≠ 1 → col 22 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl464 hu a0 a1 a4 a5)
    let p1 := fun hu => cl313 hu p0
    let p2 := of_not_ne (fun hu => cl54 hu a1 p1)
    let p3 := fun hu => cl308 p2 hu
    let p4 := of_not_ne (fun hu => cl58 p3 a3 hu)
    let p5 := fun hu => cl202 hu p4
    let p6 := of_not_ne (fun hu => cl10 a2 hu p5)
    let p7 := fun hu => cl204 p6 hu
    let p8 := fun hu => cl334 hu a0
    let p9 := of_not_ne (fun hu => cl70 hu p7 p8)
    let p10 := fun hu => cl218 hu p9
    let p11 := fun hu => cl417 hu
    let p12 := fun hu => cl292 hu a0
    let p13 := of_not_ne (fun hu => cl42 p11 hu p12)
    let p14 := fun hu => cl216 hu p13
    let p15 := fun hu => cl179 hu p2
    let p16 := fun hu => cl171 hu p6
    let p17 := of_not_ne (fun hu => cl2 p15 p16 hu)
    let p18 := fun hu => cl175 p17 hu
    cl18 p10 p14 p18
  have cl466 : col 25 = 2 → col 21 ≠ 2 → col 13 ≠ 1 → col 2 ≠ 0 → col 14 ≠ 1 → col 39 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl359 hu a5
    let p1 := fun hu => cl419 hu
    let p2 := fun hu => cl346 hu a0
    let p3 := of_not_ne (fun hu => cl82 p1 hu p2)
    let p4 := fun hu => cl348 p3 hu
    let p5 := fun hu => cl313 hu a0
    let p6 := of_not_ne (fun hu => cl54 hu a2 p5)
    let p7 := fun hu => cl308 p6 hu
    let p8 := of_not_ne (fun hu => cl58 p7 a4 hu)
    let p9 := fun hu => cl202 hu p8
    let p10 := of_not_ne (fun hu => cl10 a3 hu p9)
    let p11 := fun hu => cl204 p10 hu
    let p12 := fun hu => cl340 hu a0
    let p13 := fun hu => cl456 hu p4 p12 a5
    let p14 := of_not_ne (fun hu => cl70 hu p11 p13)
    let p15 := fun hu => cl332 p14 hu
    let p16 := of_not_ne (fun hu => cl86 p15 hu a1)
    let p17 := fun hu => cl351 p16 hu
    let p18 := fun hu => cl455 hu p17 a1
    let p19 := of_not_ne (fun hu => cl138 hu p4 p18)
    let p20 := fun hu => cl341 hu p19
    let p21 := of_not_ne (fun hu => cl74 p20 hu p12)
    let p22 := fun hu => cl336 p21 hu
    let p23 := fun hu => cl392 hu p19
    let p24 := of_not_ne (fun hu => cl110 p23 p17 hu)
    let p25 := fun hu => cl358 hu p24
    cl90 p0 p22 p25
  have cl467 : col 1 = 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl192 a0 hu
    let p2 := fun hu => cl412 hu a1
    let p3 := of_not_ne (fun hu => cl158 hu p1 p2)
    let p4 := fun hu => cl359 hu p3
    let p5 := fun hu => cl248 hu p3
    let p6 := fun hu => cl183 a0 hu
    let p7 := fun hu => cl232 hu a1
    let p8 := fun hu => cl452 hu p4 p5 p6 p7
    let p9 := of_not_ne (fun hu => cl150 p0 hu p8)
    let p10 := fun hu => cl318 hu p9
    let p11 := fun hu => cl453 hu p10 p7
    let p12 := fun hu => cl463 hu p11 p3 p6
    let p13 := fun hu => cl381 hu p9
    let p14 := fun hu => cl465 hu p12 p11 p10 p4 p6
    let p15 := fun hu => cl466 hu p14 p12 p11 p10 p3
    let p16 := of_not_ne (fun hu => cl102 hu p13 p15)
    let p17 := fun hu => cl338 hu p16
    let p18 := fun hu => cl445 hu p12 p17 p15 p6
    let p19 := of_not_ne (fun hu => cl90 p4 hu p18)
    let p20 := fun hu => cl357 p19 hu
    let p21 := fun hu => cl436 hu p20 p14 p5
    let p22 := fun hu => cl421 hu
    let p23 := fun hu => cl440 hu p21 p14
    let p24 := fun hu => cl311 hu p16
    let p25 := of_not_ne (fun hu => cl54 p24 p12 hu)
    let p26 := fun hu => cl310 p25 hu
    let p27 := of_not_ne (fun hu => cl433 hu p12 p11 p21 p23 p26)
    let p28 := fun hu => cl173 p27 hu
    let p29 := of_not_ne (fun hu => cl18 p28 hu p23)
    let p30 := fun hu => cl222 p29 hu
    let p31 := of_not_ne (fun hu => cl134 p22 p30 hu)
    let p32 := of_not_ne (fun hu => cl434 p12 p11 p21 hu p31 p26)
    let p33 := fun hu => cl307 hu p31
    cl438 p32 p33 p6
  have cl468 : col 15 ≠ 1 → col 15 ≠ 2 → col 39 = 0 → col 13 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl423 hu
    let p1 := of_not_ne (fun hu => cl62 hu a0 a1)
    let p2 := fun hu => cl320 p1 hu
    let p3 := fun hu => cl248 hu a2
    let p4 := fun hu => cl452 hu p2 p3 a0 a5
    let p5 := of_not_ne (fun hu => cl150 p0 hu p4)
    let p6 := fun hu => cl318 hu p5
    let p7 := fun hu => cl453 hu p6 a5
    let p8 := fun hu => cl381 hu p5
    let p9 := fun hu => cl466 hu a4 a3 p7 p6 a2
    let p10 := of_not_ne (fun hu => cl102 hu p8 p9)
    let p11 := fun hu => cl338 hu p10
    let p12 := fun hu => cl445 hu a3 p11 p9 a0
    let p13 := of_not_ne (fun hu => cl90 p2 hu p12)
    let p14 := fun hu => cl357 p13 hu
    let p15 := fun hu => cl436 hu p14 a4 p3
    let p16 := fun hu => cl440 hu p15 a4
    let p17 := fun hu => cl311 hu p10
    let p18 := of_not_ne (fun hu => cl54 p17 a3 hu)
    let p19 := fun hu => cl310 p18 hu
    let p20 := of_not_ne (fun hu => cl433 hu a3 p7 p15 p16 p19)
    let p21 := fun hu => cl173 p20 hu
    let p22 := fun hu => cl421 hu
    let p23 := fun hu => cl257 hu p1
    let p24 := fun hu => cl434 a3 p7 p15 p23 hu p19
    let p25 := of_not_ne (fun hu => cl134 p22 hu p24)
    let p26 := fun hu => cl222 hu p25
    cl18 p21 p26 p16
  have cl469 : col 13 = 2 → col 12 ≠ 2 → col 27 ≠ 2 → col 18 ≠ 2 → col 8 ≠ 1 → col 39 = 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl256 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu a4 p0)
    let p2 := fun hu => cl251 p1 hu
    let p3 := of_not_ne (fun hu => cl50 p2 hu a1)
    let p4 := fun hu => cl177 hu p3
    let p5 := fun hu => cl181 hu a0
    let p6 := of_not_ne (fun hu => cl2 hu p4 p5)
    let p7 := fun hu => cl173 p6 hu
    let p8 := fun hu => cl450 hu a1 p4
    let p9 := of_not_ne (fun hu => cl18 p7 hu p8)
    let p10 := fun hu => cl219 p9 hu
    let p11 := fun hu => cl260 p1 hu
    let p12 := of_not_ne (fun hu => cl74 p11 hu a3)
    let p13 := fun hu => cl342 p12 hu
    let p14 := fun hu => cl456 hu p13 a3 a5
    let p15 := of_not_ne (fun hu => cl70 hu p10 p14)
    let p16 := fun hu => cl332 p15 hu
    let p17 := of_not_ne (fun hu => cl86 p16 hu a6)
    let p18 := fun hu => cl351 p17 hu
    let p19 := of_not_ne (fun hu => cl110 hu p18 a2)
    let p20 := fun hu => cl455 hu p18 a6
    let p21 := of_not_ne (fun hu => cl138 hu p13 p20)
    cl392 p19 p21
  have cl470 : col 25 ≠ 2 → col 2 ≠ 0 → col 25 ≠ 0 → col 0 ≠ 0 → col 18 ≠ 2 → col 7 ≠ 0 → col 13 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl423 hu
    let p1 := of_not_ne (fun hu => cl102 a2 hu a0)
    let p2 := fun hu => cl381 p1 hu
    let p3 := of_not_ne (fun hu => cl150 p0 p2 hu)
    let p4 := fun hu => cl319 hu p3
    let p5 := fun hu => cl432 hu a3 a6 p4
    let p6 := of_not_ne (fun hu => cl10 a1 p5 hu)
    let p7 := fun hu => cl172 hu p6
    let p8 := of_not_ne (fun hu => cl2 a3 hu p7)
    let p9 := fun hu => cl339 hu p1
    let p10 := of_not_ne (fun hu => cl74 hu p9 a4)
    let p11 := of_not_ne (fun hu => cl448 p10 hu a0)
    let p12 := fun hu => cl393 hu p11
    let p13 := fun hu => cl436 hu p12 a7 a5
    let p14 := fun hu => cl205 p6 hu
    let p15 := of_not_ne (fun hu => cl459 p13 p14 a7 hu)
    cl174 p8 p15
  have cl471 : col 2 ≠ 0 → col 25 ≠ 0 → col 0 ≠ 0 → col 18 ≠ 2 → col 39 = 0 → col 13 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl248 hu a4
    let p1 := of_not_ne (fun hu => cl470 hu a0 a1 a2 a3 p0 a5 a6)
    let p2 := of_not_ne (fun hu => cl466 p1 a6 a5 a0 hu a4)
    let p3 := fun hu => cl423 hu
    let p4 := fun hu => cl382 p1 hu
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    cl318 p2 p5
  have cl472 : col 39 = 0 → col 13 ≠ 1 → col 21 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl191 hu a0
    let p2 := fun hu => cl467 hu a3
    let p3 := of_not_ne (fun hu => cl6 p1 p2 hu)
    let p4 := fun hu => cl184 p3 hu
    let p5 := fun hu => cl232 hu a3
    let p6 := of_not_ne (fun hu => cl468 hu p4 a0 a1 a2 p5)
    let p7 := fun hu => cl324 p6 hu
    let p8 := of_not_ne (fun hu => cl130 p0 p7 hu)
    let p9 := fun hu => cl304 hu p8
    let p10 := fun hu => cl359 hu a0
    let p11 := fun hu => cl321 p6 hu
    let p12 := of_not_ne (fun hu => cl90 p10 p11 hu)
    let p13 := fun hu => cl358 p12 hu
    let p14 := fun hu => cl337 hu p12
    let p15 := fun hu => cl258 hu p6
    let p16 := fun hu => cl469 hu p9 p13 p14 p15 a0 a2
    let p17 := of_not_ne (fun hu => cl54 hu a1 p16)
    let p18 := fun hu => cl311 p17 hu
    let p19 := fun hu => cl179 hu p17
    let p20 := of_not_ne (fun hu => cl471 hu p18 p19 p14 a0 a1 a2)
    let p21 := fun hu => cl248 hu a0
    let p22 := of_not_ne (fun hu => cl437 p20 hu p21 p5)
    let p23 := of_not_ne (fun hu => cl436 p22 hu a2 p21)
    let p24 := fun hu => cl393 p23 hu
    let p25 := fun hu => cl423 hu
    let p26 := of_not_ne (fun hu => cl453 p20 hu p5)
    let p27 := fun hu => cl318 p26 hu
    let p28 := of_not_ne (fun hu => cl150 p25 p27 hu)
    let p29 := fun hu => cl382 hu p28
    let p30 := fun hu => cl448 hu p24 p29
    let p31 := of_not_ne (fun hu => cl74 p30 hu p14)
    let p32 := of_not_ne (fun hu => cl102 p18 hu p29)
    cl339 p31 p32
  have cl473 : col 27 ≠ 1 → col 2 = 0 → col 27 ≠ 2 → col 21 ≠ 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl110 hu a0 a2)
    let p1 := fun hu => cl245 hu p0
    let p2 := fun hu => cl436 hu a0 a3 p1
    cl437 a1 p2 p1 a4
  have cl474 : col 2 = 0 → col 0 ≠ 0 → col 22 = 2 → col 13 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl358 a2 hu
    let p1 := of_not_ne (fun hu => cl473 hu a0 p0 a4 a5)
    let p2 := fun hu => cl393 p1 hu
    let p3 := fun hu => cl423 hu
    let p4 := of_not_ne (fun hu => cl453 a0 hu a5)
    let p5 := fun hu => cl318 p4 hu
    let p6 := of_not_ne (fun hu => cl150 p3 p5 hu)
    let p7 := fun hu => cl382 hu p6
    let p8 := fun hu => cl448 hu p2 p7
    let p9 := fun hu => cl337 hu a2
    let p10 := of_not_ne (fun hu => cl74 p8 hu p9)
    let p11 := fun hu => cl261 hu p10
    let p12 := fun hu => cl339 p10 hu
    let p13 := of_not_ne (fun hu => cl102 hu p12 p7)
    let p14 := fun hu => cl311 hu p13
    let p15 := of_not_ne (fun hu => cl54 p14 a3 hu)
    let p16 := fun hu => cl256 hu p15
    let p17 := of_not_ne (fun hu => cl34 hu p11 p16)
    let p18 := fun hu => cl251 p17 hu
    let p19 := fun hu => cl181 hu p15
    let p20 := of_not_ne (fun hu => cl2 a1 hu p19)
    let p21 := fun hu => cl177 p20 hu
    let p22 := fun hu => cl420 hu
    let p23 := of_not_ne (fun hu => cl445 a2 a3 p8 p7 hu)
    let p24 := fun hu => cl324 p23 hu
    let p25 := of_not_ne (fun hu => cl130 p22 p24 hu)
    let p26 := fun hu => cl304 hu p25
    cl50 p18 p21 p26
  have cl475 : col 25 ≠ 2 → col 34 ≠ 1 → col 0 ≠ 0 → col 22 = 2 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl448 hu a1 a0
    let p1 := fun hu => cl337 hu a3
    let p2 := of_not_ne (fun hu => cl74 p0 hu p1)
    let p3 := fun hu => cl261 hu p2
    let p4 := fun hu => cl339 p2 hu
    let p5 := of_not_ne (fun hu => cl102 hu p4 a0)
    let p6 := fun hu => cl311 hu p5
    let p7 := of_not_ne (fun hu => cl54 p6 a4 hu)
    let p8 := fun hu => cl256 hu p7
    let p9 := of_not_ne (fun hu => cl34 hu p3 p8)
    let p10 := fun hu => cl251 p9 hu
    let p11 := fun hu => cl181 hu p7
    let p12 := of_not_ne (fun hu => cl2 a2 hu p11)
    let p13 := fun hu => cl177 p12 hu
    let p14 := fun hu => cl420 hu
    let p15 := of_not_ne (fun hu => cl445 a3 a4 p0 a0 hu)
    let p16 := fun hu => cl324 p15 hu
    let p17 := of_not_ne (fun hu => cl130 p14 p16 hu)
    let p18 := fun hu => cl304 hu p17
    cl50 p10 p13 p18
  have cl476 : col 27 = 1 → col 0 ≠ 0 → col 22 = 2 → col 7 ≠ 1 → col 13 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl474 hu a1 a2 a4 a5 a6
    let p1 := fun hu => cl393 a0 hu
    let p2 := of_not_ne (fun hu => cl475 hu p1 a1 a2 a4)
    let p3 := fun hu => cl313 hu p2
    let p4 := of_not_ne (fun hu => cl54 hu a4 p3)
    let p5 := fun hu => cl308 p4 hu
    let p6 := fun hu => cl423 hu
    let p7 := fun hu => cl382 p2 hu
    let p8 := of_not_ne (fun hu => cl150 p6 hu p7)
    let p9 := fun hu => cl318 hu p8
    let p10 := of_not_ne (fun hu => cl58 p5 p9 hu)
    let p11 := fun hu => cl202 hu p10
    let p12 := of_not_ne (fun hu => cl10 p0 hu p11)
    let p13 := fun hu => cl198 p12 hu
    let p14 := of_not_ne (fun hu => cl22 hu p13 a6)
    let p15 := fun hu => cl224 p14 hu
    let p16 := fun hu => cl351 hu a0
    let p17 := of_not_ne (fun hu => cl86 hu p16 a5)
    let p18 := fun hu => cl332 hu p17
    let p19 := fun hu => cl204 p12 hu
    let p20 := of_not_ne (fun hu => cl70 p18 p19 hu)
    let p21 := fun hu => cl244 hu p20
    cl30 p15 a3 p21
  have cl477 : col 0 ≠ 0 → col 22 = 2 → col 7 ≠ 1 → col 13 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl419 hu
    let p1 := fun hu => cl476 hu a0 a1 a2 a3 a4 a5
    let p2 := fun hu => cl358 a1 hu
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl392 p3 hu
    let p5 := fun hu => cl455 hu p1 a4
    let p6 := of_not_ne (fun hu => cl138 p4 hu p5)
    let p7 := fun hu => cl348 hu p6
    let p8 := of_not_ne (fun hu => cl82 p0 p7 hu)
    let p9 := fun hu => cl346 p8 hu
    let p10 := fun hu => cl474 hu a0 a1 a3 a4 a5
    let p11 := fun hu => cl342 hu p6
    let p12 := fun hu => cl337 hu a1
    let p13 := of_not_ne (fun hu => cl74 hu p11 p12)
    let p14 := fun hu => cl338 p13 hu
    let p15 := fun hu => cl245 hu p3
    cl470 p9 p10 p14 a0 p12 p15 a3 a4
  have cl478 : col 27 ≠ 1 → col 14 ≠ 2 → col 2 ≠ 0 → col 27 ≠ 2 → col 18 ≠ 2 → col 7 ≠ 1 → col 13 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl421 hu
    let p1 := of_not_ne (fun hu => cl110 hu a0 a3)
    let p2 := fun hu => cl245 hu p1
    let p3 := fun hu => cl436 hu a0 a7 p2
    let p4 := of_not_ne (fun hu => cl30 p2 a5 hu)
    let p5 := fun hu => cl244 p4 hu
    let p6 := of_not_ne (fun hu => cl459 p3 p5 a7 hu)
    let p7 := fun hu => cl222 p6 hu
    let p8 := fun hu => cl392 p1 hu
    let p9 := fun hu => cl455 hu a0 a7
    let p10 := of_not_ne (fun hu => cl138 p8 hu p9)
    let p11 := fun hu => cl342 hu p10
    let p12 := of_not_ne (fun hu => cl74 hu p11 a4)
    let p13 := fun hu => cl260 hu p12
    let p14 := fun hu => cl434 a6 a2 p3 p13 hu a1
    cl134 p0 p7 p14
  have cl479 : col 22 = 2 → col 7 ≠ 1 → col 13 ≠ 1 → col 21 ≠ 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl477 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl179 p0 hu
    let p2 := of_not_ne (fun hu => cl54 p1 a2 hu)
    let p3 := fun hu => cl310 p2 hu
    let p4 := fun hu => cl170 p0 hu
    let p5 := fun hu => cl358 a0 hu
    let p6 := fun hu => cl337 hu a0
    let p7 := of_not_ne (fun hu => cl478 hu p3 p4 p5 p6 a1 a2 a3)
    let p8 := fun hu => cl351 hu p7
    let p9 := of_not_ne (fun hu => cl86 hu p8 a3)
    let p10 := fun hu => cl332 hu p9
    let p11 := fun hu => cl173 p0 hu
    let p12 := fun hu => cl420 hu
    let p13 := fun hu => cl393 p7 hu
    let p14 := fun hu => cl313 p2 hu
    let p15 := fun hu => cl448 hu p13 p14
    let p16 := of_not_ne (fun hu => cl445 a0 a2 p15 p14 hu)
    let p17 := fun hu => cl324 p16 hu
    let p18 := of_not_ne (fun hu => cl130 p12 p17 hu)
    let p19 := fun hu => cl304 hu p18
    let p20 := fun hu => cl3 p0 hu
    let p21 := fun hu => cl450 hu p19 p20
    let p22 := of_not_ne (fun hu => cl18 p11 hu p21)
    let p23 := fun hu => cl219 p22 hu
    let p24 := of_not_ne (fun hu => cl70 p10 p23 hu)
    let p25 := fun hu => cl244 hu p24
    let p26 := of_not_ne (fun hu => cl30 hu a1 p25)
    let p27 := fun hu => cl224 hu p26
    let p28 := fun hu => cl205 hu p24
    let p29 := of_not_ne (fun hu => cl10 p4 hu p28)
    let p30 := fun hu => cl198 p29 hu
    cl22 p27 p30 a4
  have cl480 : col 30 = 1 → col 23 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl363 hu a0
    let p1 := of_not_ne (fun hu => cl94 hu p0 a1)
    let p2 := fun hu => cl368 p1 hu
    let p3 := fun hu => cl427 hu
    let p4 := fun hu => cl210 hu a0
    let p5 := of_not_ne (fun hu => cl14 a2 p4 hu)
    let p6 := fun hu => cl214 p5 hu
    cl154 p2 p3 p6
  have cl481 : col 28 ≠ 2 → col 1 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl194 a1 hu
    let p1 := fun hu => cl431 a1 hu
    let p2 := of_not_ne (fun hu => cl162 p0 hu p1)
    let p3 := fun hu => cl399 hu p2
    let p4 := of_not_ne (fun hu => cl114 hu p3 a0)
    let p5 := fun hu => cl239 hu p4
    let p6 := fun hu => cl429 hu p5 a0
    let p7 := fun hu => cl206 hu p4
    let p8 := fun hu => cl480 hu p6 p7
    let p9 := fun hu => cl371 hu p4
    let p10 := fun hu => cl188 a1 hu
    let p11 := fun hu => cl383 hu p4
    let p12 := fun hu => cl425 hu
    let p13 := of_not_ne (fun hu => cl106 p11 p12 hu)
    let p14 := fun hu => cl391 p13 hu
    let p15 := of_not_ne (fun hu => cl142 p10 hu p14)
    let p16 := fun hu => cl378 hu p15
    let p17 := of_not_ne (fun hu => cl98 p9 p16 hu)
    let p18 := fun hu => cl376 p17 hu
    let p19 := of_not_ne (fun hu => cl122 hu p8 p18)
    let p20 := fun hu => cl362 hu p19
    let p21 := of_not_ne (fun hu => cl94 p20 hu p6)
    let p22 := fun hu => cl237 hu p21
    let p23 := fun hu => cl293 hu p19
    let p24 := fun hu => cl300 hu p2
    let p25 := of_not_ne (fun hu => cl46 p23 p24 hu)
    let p26 := fun hu => cl235 hu p25
    cl26 p5 p22 p26
  have cl482 : col 23 = 1 → col 1 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl363 a0 hu
    let p1 := fun hu => cl237 hu a0
    let p2 := of_not_ne (fun hu => cl481 hu a1)
    let p3 := fun hu => cl241 hu p2
    let p4 := of_not_ne (fun hu => cl26 hu p1 p3)
    let p5 := fun hu => cl233 p4 hu
    let p6 := fun hu => cl194 a1 hu
    let p7 := fun hu => cl431 a1 hu
    let p8 := of_not_ne (fun hu => cl162 p6 hu p7)
    let p9 := fun hu => cl300 hu p8
    let p10 := of_not_ne (fun hu => cl46 p5 p9 hu)
    let p11 := fun hu => cl295 p10 hu
    let p12 := of_not_ne (fun hu => cl122 hu p0 p11)
    let p13 := fun hu => cl374 hu p12
    let p14 := fun hu => cl188 a1 hu
    let p15 := fun hu => cl298 p10 hu
    let p16 := of_not_ne (fun hu => cl142 p14 hu p15)
    let p17 := fun hu => cl378 hu p16
    let p18 := fun hu => cl373 hu p2
    cl98 p13 p17 p18
  have cl483 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl188 a0 hu
    let p1 := fun hu => cl427 hu
    let p2 := fun hu => cl426 hu
    let p3 := of_not_ne (fun hu => cl481 hu a0)
    let p4 := fun hu => cl397 p3 hu
    let p5 := of_not_ne (fun hu => cl126 hu p2 p4)
    let p6 := fun hu => cl365 hu p5
    let p7 := fun hu => cl482 hu a0
    let p8 := of_not_ne (fun hu => cl94 p6 p7 hu)
    let p9 := fun hu => cl370 p8 hu
    let p10 := of_not_ne (fun hu => cl154 hu p1 p9)
    let p11 := fun hu => cl212 hu p10
    let p12 := fun hu => cl208 hu p3
    let p13 := of_not_ne (fun hu => cl14 p11 hu p12)
    let p14 := fun hu => cl210 p13 hu
    let p15 := fun hu => cl364 p8 hu
    let p16 := of_not_ne (fun hu => cl122 hu p14 p15)
    let p17 := fun hu => cl374 hu p16
    let p18 := fun hu => cl373 hu p3
    let p19 := of_not_ne (fun hu => cl98 p17 hu p18)
    let p20 := fun hu => cl378 p19 hu
    let p21 := fun hu => cl293 hu p16
    let p22 := fun hu => cl194 a0 hu
    let p23 := fun hu => cl431 a0 hu
    let p24 := of_not_ne (fun hu => cl162 p22 hu p23)
    let p25 := fun hu => cl300 hu p24
    let p26 := of_not_ne (fun hu => cl46 p21 p25 hu)
    let p27 := fun hu => cl298 p26 hu
    cl142 p0 p20 p27
  have cl484 : col 0 = 0 → col 17 ≠ 0 → col 12 ≠ 2 → col 7 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl173 a0 hu
    let p1 := fun hu => cl3 a0 hu
    let p2 := fun hu => cl450 hu a2 p1
    let p3 := of_not_ne (fun hu => cl18 p0 hu p2)
    let p4 := fun hu => cl219 p3 hu
    let p5 := of_not_ne (fun hu => cl70 a1 p4 hu)
    let p6 := fun hu => cl244 hu p5
    let p7 := of_not_ne (fun hu => cl30 hu a3 p6)
    let p8 := fun hu => cl224 hu p7
    let p9 := fun hu => cl170 a0 hu
    let p10 := fun hu => cl205 hu p5
    let p11 := of_not_ne (fun hu => cl10 p9 hu p10)
    let p12 := fun hu => cl198 p11 hu
    cl22 p8 p12 a4
  have cl485 : col 2 = 2 → col 0 ≠ 0 → col 12 ≠ 2 → col 8 ≠ 1 → col 18 ≠ 0 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl172 hu a0
    let p2 := of_not_ne (fun hu => cl2 a1 hu p1)
    let p3 := fun hu => cl177 p2 hu
    let p4 := of_not_ne (fun hu => cl50 hu p3 a2)
    let p5 := fun hu => cl251 hu p4
    let p6 := of_not_ne (fun hu => cl34 p5 a3 hu)
    let p7 := fun hu => cl256 p6 hu
    let p8 := of_not_ne (fun hu => cl54 hu a5 p7)
    let p9 := fun hu => cl308 p8 hu
    let p10 := fun hu => cl202 a0 hu
    let p11 := of_not_ne (fun hu => cl58 p9 hu p10)
    let p12 := fun hu => cl318 p11 hu
    let p13 := fun hu => cl311 p8 hu
    let p14 := fun hu => cl262 p6 hu
    let p15 := of_not_ne (fun hu => cl74 a4 hu p14)
    let p16 := fun hu => cl339 p15 hu
    let p17 := of_not_ne (fun hu => cl102 p13 p16 hu)
    let p18 := fun hu => cl382 p17 hu
    cl150 p0 p12 p18
  have cl486 : col 2 = 1 → col 17 ≠ 0 → col 7 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl198 a0 hu
    let p1 := of_not_ne (fun hu => cl22 hu p0 a3)
    let p2 := fun hu => cl224 p1 hu
    let p3 := fun hu => cl204 a0 hu
    let p4 := of_not_ne (fun hu => cl70 a1 p3 hu)
    let p5 := fun hu => cl244 hu p4
    cl30 p2 a2 p5
  have cl487 : col 13 = 0 → col 25 ≠ 2 → col 8 ≠ 1 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl311 a0 hu
    let p1 := of_not_ne (fun hu => cl102 p0 hu a1)
    let p2 := fun hu => cl339 hu p1
    let p3 := fun hu => cl254 hu a0
    let p4 := of_not_ne (fun hu => cl34 p3 a2 hu)
    let p5 := fun hu => cl262 p4 hu
    cl74 a3 p2 p5
  have cl488 : col 17 ≠ 0 → col 12 ≠ 2 → col 8 ≠ 1 → col 18 ≠ 0 → col 7 ≠ 1 → col 13 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl486 hu a0 a4 a6
    let p2 := fun hu => cl484 hu a0 a1 a4 a6
    let p3 := fun hu => cl485 hu p2 a1 a2 a3 a5
    let p4 := of_not_ne (fun hu => cl10 hu p1 p3)
    let p5 := of_not_ne (fun hu => cl453 p4 hu a6)
    let p6 := fun hu => cl318 p5 hu
    let p7 := of_not_ne (fun hu => cl150 p0 p6 hu)
    let p8 := fun hu => cl382 hu p7
    let p9 := fun hu => cl487 hu p8 a2 a3
    let p10 := of_not_ne (fun hu => cl54 p9 a5 hu)
    let p11 := fun hu => cl256 hu p10
    let p12 := of_not_ne (fun hu => cl34 hu a2 p11)
    let p13 := fun hu => cl251 p12 hu
    let p14 := fun hu => cl181 hu p10
    let p15 := of_not_ne (fun hu => cl2 p2 hu p14)
    let p16 := fun hu => cl177 p15 hu
    cl50 p13 p16 a1
  have cl489 : col 13 ≠ 1 → col 21 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl472 hu a0 a1 a2
    let p1 := fun hu => cl412 hu a2
    let p2 := of_not_ne (fun hu => cl158 p0 hu p1)
    let p3 := fun hu => cl360 hu p2
    let p4 := fun hu => cl249 hu p2
    let p5 := fun hu => cl232 hu a2
    let p6 := fun hu => cl479 hu p4 a0 a1 p5
    let p7 := of_not_ne (fun hu => cl90 hu p3 p6)
    let p8 := fun hu => cl356 p7 hu
    let p9 := fun hu => cl420 hu
    let p10 := fun hu => cl320 hu p7
    let p11 := fun hu => cl483 hu
    let p12 := fun hu => cl467 hu a2
    let p13 := of_not_ne (fun hu => cl6 p11 p12 hu)
    let p14 := fun hu => cl184 p13 hu
    let p15 := of_not_ne (fun hu => cl62 p10 hu p14)
    let p16 := fun hu => cl324 p15 hu
    let p17 := of_not_ne (fun hu => cl130 p9 p16 hu)
    let p18 := fun hu => cl304 hu p17
    let p19 := fun hu => cl258 hu p15
    let p20 := fun hu => cl335 hu p7
    let p21 := of_not_ne (fun hu => cl488 hu p18 p19 p20 p4 a0 p5)
    let p22 := fun hu => cl332 p21 hu
    let p23 := of_not_ne (fun hu => cl86 p22 hu a1)
    let p24 := fun hu => cl351 p23 hu
    let p25 := fun hu => cl242 hu p21
    let p26 := of_not_ne (fun hu => cl30 p25 p4 hu)
    let p27 := fun hu => cl247 p26 hu
    cl110 p8 p24 p27
  have cl490 : col 17 = 0 → col 7 ≠ 1 → col 27 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl332 a0 hu
    let p1 := of_not_ne (fun hu => cl86 p0 hu a3)
    let p2 := fun hu => cl351 p1 hu
    let p3 := fun hu => cl242 hu a0
    let p4 := of_not_ne (fun hu => cl30 p3 a1 hu)
    let p5 := fun hu => cl247 p4 hu
    cl110 a2 p2 p5
  have cl491 : col 22 = 0 → col 12 ≠ 2 → col 21 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl359 a0 hu
    let p1 := fun hu => cl412 hu a3
    let p2 := of_not_ne (fun hu => cl158 p0 hu p1)
    let p3 := fun hu => cl249 hu p2
    let p4 := fun hu => cl356 a0 hu
    let p5 := fun hu => cl490 hu p3 p4 a2
    let p6 := fun hu => cl232 hu a3
    let p7 := fun hu => cl484 hu p5 a1 p3 p6
    let p8 := of_not_ne (fun hu => cl489 hu a2 a3)
    let p9 := fun hu => cl180 hu p8
    let p10 := of_not_ne (fun hu => cl2 p7 p9 hu)
    let p11 := fun hu => cl309 p8 hu
    let p12 := fun hu => cl453 hu p11 p6
    let p13 := fun hu => cl486 hu p5 p3 p6
    let p14 := of_not_ne (fun hu => cl10 p12 p13 hu)
    cl172 p10 p14
  have cl492 : col 17 ≠ 0 → col 7 ≠ 1 → col 12 ≠ 2 → col 13 = 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl484 hu a0 a2 a1 a4
    let p1 := fun hu => cl180 hu a3
    let p2 := of_not_ne (fun hu => cl2 p0 p1 hu)
    let p3 := fun hu => cl309 a3 hu
    let p4 := fun hu => cl453 hu p3 a4
    let p5 := fun hu => cl486 hu a0 a1 a4
    let p6 := of_not_ne (fun hu => cl10 p4 p5 hu)
    cl172 p2 p6
  have cl493 : col 27 = 0 → col 34 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl392 a0 hu
    let p1 := fun hu => cl111 a0 hu
    let p2 := fun hu => cl455 hu p1 a2
    cl138 p0 a1 p2
  have cl494 : col 15 = 1 → col 18 ≠ 0 → col 21 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl324 a0 hu
    let p2 := of_not_ne (fun hu => cl130 p0 p1 hu)
    let p3 := fun hu => cl304 hu p2
    let p4 := fun hu => cl491 hu p3 a2 a3
    let p5 := fun hu => cl321 a0 hu
    let p6 := of_not_ne (fun hu => cl90 p4 p5 hu)
    let p7 := fun hu => cl337 hu p6
    let p8 := of_not_ne (fun hu => cl74 a1 hu p7)
    let p9 := fun hu => cl342 p8 hu
    let p10 := fun hu => cl493 hu p9 a2
    let p11 := fun hu => cl358 p6 hu
    let p12 := of_not_ne (fun hu => cl110 p10 hu p11)
    let p13 := fun hu => cl246 hu p12
    let p14 := fun hu => cl490 hu p13 p10 a2
    let p15 := of_not_ne (fun hu => cl489 hu a2 a3)
    let p16 := fun hu => cl232 hu a3
    cl492 p14 p13 p3 p15 p16
  have cl495 : col 15 ≠ 1 → col 21 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl489 hu a1 a2)
    let p1 := fun hu => cl309 p0 hu
    let p2 := fun hu => cl232 hu a2
    let p3 := fun hu => cl453 hu p1 p2
    let p4 := fun hu => cl463 p0 p3 hu a0
    let p5 := fun hu => cl412 hu a2
    let p6 := of_not_ne (fun hu => cl158 p4 hu p5)
    let p7 := fun hu => cl249 hu p6
    let p8 := fun hu => cl483 hu
    let p9 := fun hu => cl467 hu a2
    let p10 := of_not_ne (fun hu => cl6 p8 p9 hu)
    let p11 := fun hu => cl184 p10 hu
    let p12 := of_not_ne (fun hu => cl62 hu a0 p11)
    let p13 := fun hu => cl257 hu p12
    let p14 := fun hu => cl454 hu p13 p0
    let p15 := fun hu => cl493 hu p14 a1
    let p16 := fun hu => cl490 hu p7 p15 a1
    let p17 := fun hu => cl255 hu p0
    let p18 := of_not_ne (fun hu => cl34 p13 p17 hu)
    let p19 := fun hu => cl253 p18 hu
    cl492 p16 p7 p19 p0 p2
  have cl496 : col 21 ≠ 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl495 hu a0 a1)
    let p1 := of_not_ne (fun hu => cl494 p0 hu a0 a1)
    let p2 := fun hu => cl341 p1 hu
    let p3 := fun hu => cl260 hu p1
    let p4 := of_not_ne (fun hu => cl489 hu a0 a1)
    let p5 := fun hu => cl454 hu p3 p4
    let p6 := of_not_ne (fun hu => cl138 p2 p5 hu)
    let p7 := of_not_ne (fun hu => cl455 p6 hu a0)
    let p8 := fun hu => cl246 hu p7
    let p9 := fun hu => cl493 hu p5 a0
    let p10 := fun hu => cl490 hu p8 p9 a0
    let p11 := fun hu => cl420 hu
    let p12 := fun hu => cl324 p0 hu
    let p13 := of_not_ne (fun hu => cl130 p11 p12 hu)
    let p14 := fun hu => cl304 hu p13
    let p15 := fun hu => cl232 hu a1
    cl492 p10 p8 p14 p4 p15
  have cl497 : col 25 = 2 → col 14 ≠ 2 → col 13 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl313 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu a2 p0)
    let p2 := fun hu => cl308 p1 hu
    let p3 := fun hu => cl423 hu
    let p4 := fun hu => cl382 a0 hu
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    let p6 := fun hu => cl318 hu p5
    cl58 p2 p6 a1
  have cl498 : col 12 ≠ 2 → col 22 ≠ 1 → col 17 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl203 hu a2
    let p1 := fun hu => cl218 hu a2
    let p2 := fun hu => cl417 hu
    let p3 := of_not_ne (fun hu => cl496 hu a3)
    let p4 := fun hu => cl292 hu p3
    let p5 := of_not_ne (fun hu => cl42 p2 hu p4)
    let p6 := fun hu => cl216 hu p5
    let p7 := of_not_ne (fun hu => cl18 p1 p6 hu)
    let p8 := of_not_ne (fun hu => cl450 p7 a0 hu)
    let p9 := fun hu => cl171 p8 hu
    let p10 := of_not_ne (fun hu => cl10 p0 p9 hu)
    let p11 := fun hu => cl202 p10 hu
    let p12 := fun hu => cl180 p8 hu
    let p13 := fun hu => cl497 hu p11 p12
    let p14 := fun hu => cl422 hu
    let p15 := fun hu => cl355 p3 hu
    let p16 := of_not_ne (fun hu => cl146 p14 hu p15)
    let p17 := fun hu => cl408 hu p16
    let p18 := fun hu => cl3 hu p8
    let p19 := fun hu => cl475 p13 p17 p18 hu p12
    let p20 := of_not_ne (fun hu => cl90 hu a1 p19)
    let p21 := fun hu => cl320 hu p20
    let p22 := fun hu => cl448 hu p17 p13
    let p23 := of_not_ne (fun hu => cl485 p10 p18 a0 hu p22 p12)
    let p24 := fun hu => cl258 p23 hu
    let p25 := fun hu => cl483 hu
    let p26 := fun hu => cl467 hu a3
    let p27 := of_not_ne (fun hu => cl6 p25 p26 hu)
    let p28 := fun hu => cl184 p27 hu
    cl62 p21 p24 p28
  have cl499 : col 12 = 2 → col 17 = 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl496 hu a2)
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl304 a0 hu
    let p3 := of_not_ne (fun hu => cl130 p1 hu p2)
    let p4 := fun hu => cl324 hu p3
    let p5 := fun hu => cl483 hu
    let p6 := fun hu => cl467 hu a2
    let p7 := of_not_ne (fun hu => cl6 p5 p6 hu)
    let p8 := fun hu => cl184 p7 hu
    let p9 := of_not_ne (fun hu => cl62 hu p4 p8)
    let p10 := fun hu => cl257 hu p9
    let p11 := fun hu => cl253 hu a0
    let p12 := of_not_ne (fun hu => cl34 p10 hu p11)
    let p13 := fun hu => cl255 p12 hu
    let p14 := fun hu => cl203 hu a1
    let p15 := fun hu => cl423 hu
    let p16 := fun hu => cl320 p9 hu
    let p17 := fun hu => cl242 hu a1
    let p18 := fun hu => cl232 hu a2
    let p19 := fun hu => cl452 hu p16 p17 p4 p18
    let p20 := of_not_ne (fun hu => cl150 p15 hu p19)
    let p21 := fun hu => cl318 hu p20
    cl465 p0 p13 p14 p21 p16 p4
  have cl500 : col 17 = 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl496 hu a1)
    let p1 := fun hu => cl203 hu a0
    let p2 := fun hu => cl499 hu a0 a1
    let p3 := of_not_ne (fun hu => cl498 p2 hu a0 a1)
    let p4 := fun hu => cl360 p3 hu
    let p5 := fun hu => cl412 hu a1
    let p6 := of_not_ne (fun hu => cl158 hu p4 p5)
    let p7 := fun hu => cl321 hu p3
    let p8 := fun hu => cl463 hu p1 p6 p7
    let p9 := fun hu => cl423 hu
    let p10 := fun hu => cl91 hu p3
    let p11 := fun hu => cl242 hu a0
    let p12 := fun hu => cl232 hu a1
    let p13 := fun hu => cl452 hu p10 p11 p7 p12
    let p14 := of_not_ne (fun hu => cl150 p9 hu p13)
    let p15 := fun hu => cl318 hu p14
    cl465 p0 p8 p1 p15 p10 p7
  have cl501 : col 15 ≠ 1 → col 13 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl496 hu a2)
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl467 hu a2
    let p3 := of_not_ne (fun hu => cl6 p1 p2 hu)
    let p4 := fun hu => cl184 p3 hu
    let p5 := of_not_ne (fun hu => cl62 hu a0 p4)
    let p6 := fun hu => cl320 p5 hu
    let p7 := of_not_ne (fun hu => cl464 hu p0 a1 p6 a0)
    let p8 := of_not_ne (fun hu => cl497 p7 hu a1)
    let p9 := fun hu => cl61 hu p8
    let p10 := fun hu => cl232 hu a2
    let p11 := fun hu => cl453 hu p9 p10
    cl465 p0 a1 p11 p9 p6 a0
  have cl502 : col 14 = 2 → col 2 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl61 hu a0
    let p1 := fun hu => cl453 hu p0 a2
    let p2 := fun hu => cl202 hu a0
    cl10 p1 a1 p2
  have cl503 : col 13 ≠ 1 → col 7 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl500 hu a2
    let p1 := fun hu => cl420 hu
    let p2 := of_not_ne (fun hu => cl501 hu a0 a2)
    let p3 := fun hu => cl324 p2 hu
    let p4 := of_not_ne (fun hu => cl130 p1 p3 hu)
    let p5 := fun hu => cl304 hu p4
    let p6 := fun hu => cl258 hu p2
    let p7 := fun hu => cl232 hu a2
    let p8 := of_not_ne (fun hu => cl488 p0 p5 p6 hu a1 a0 p7)
    let p9 := fun hu => cl422 hu
    let p10 := of_not_ne (fun hu => cl496 hu a2)
    let p11 := fun hu => cl355 p10 hu
    let p12 := of_not_ne (fun hu => cl146 p9 hu p11)
    let p13 := fun hu => cl408 hu p12
    let p14 := fun hu => cl486 hu p0 a1 p7
    let p15 := fun hu => cl502 hu p14 p7
    let p16 := fun hu => cl497 hu p15 a0
    cl448 p8 p13 p16
  have cl504 : col 7 ≠ 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl503 hu a0 a1)
    let p1 := fun hu => cl255 hu p0
    let p2 := fun hu => cl500 hu a1
    let p3 := fun hu => cl232 hu a1
    let p4 := of_not_ne (fun hu => cl492 p2 a0 hu p0 p3)
    let p5 := fun hu => cl253 hu p4
    let p6 := of_not_ne (fun hu => cl34 hu p1 p5)
    let p7 := fun hu => cl257 p6 hu
    let p8 := fun hu => cl420 hu
    let p9 := fun hu => cl304 p4 hu
    let p10 := of_not_ne (fun hu => cl130 p8 hu p9)
    let p11 := fun hu => cl324 hu p10
    let p12 := fun hu => cl483 hu
    let p13 := fun hu => cl467 hu a1
    let p14 := of_not_ne (fun hu => cl6 p12 p13 hu)
    let p15 := fun hu => cl184 p14 hu
    cl62 p7 p11 p15
  have cl505 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl500 hu a0
    let p1 := of_not_ne (fun hu => cl504 hu a0)
    let p2 := fun hu => cl243 p1 hu
    let p3 := of_not_ne (fun hu => cl496 hu a0)
    let p4 := fun hu => cl334 hu p3
    cl70 p0 p2 p4
  have cl506 : col 41 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl424 hu
    let p1 := fun hu => cl505 hu
    cl166 p0 a0 p1
  have cl507 : col 5 = 1 → False := fun a0 =>
    let p0 := fun hu => cl231 a0 hu
    cl506 p0
  have cl508 : col 39 = 1 → False := fun a0 =>
    let p0 := fun hu => cl411 a0 hu
    cl506 p0
  have cl509 : col 12 = 2 → col 4 ≠ 2 → col 0 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl178 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a2 p0)
    let p2 := fun hu => cl173 p1 hu
    let p3 := fun hu => cl421 hu
    let p4 := fun hu => cl307 a0 hu
    let p5 := of_not_ne (fun hu => cl134 p3 hu p4)
    let p6 := fun hu => cl222 hu p5
    cl18 p2 p6 a1
  have cl510 : col 15 ≠ 1 → col 12 ≠ 2 → col 34 ≠ 2 → col 2 ≠ 0 → col 13 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl438 hu a1 a0
    let p1 := fun hu => cl255 hu a4
    let p2 := of_not_ne (fun hu => cl34 p0 p1 hu)
    let p3 := fun hu => cl259 p2 hu
    let p4 := of_not_ne (fun hu => cl62 hu a0 p3)
    let p5 := fun hu => cl320 p4 hu
    let p6 := fun hu => cl454 hu p0 a4
    let p7 := of_not_ne (fun hu => cl138 hu p6 a2)
    let p8 := fun hu => cl341 hu p7
    let p9 := fun hu => cl262 p2 hu
    let p10 := of_not_ne (fun hu => cl74 p8 hu p9)
    let p11 := fun hu => cl336 p10 hu
    let p12 := fun hu => cl463 a4 a3 hu a0
    let p13 := fun hu => cl508 hu
    let p14 := of_not_ne (fun hu => cl158 p12 p13 hu)
    let p15 := fun hu => cl361 hu p14
    cl90 p5 p11 p15
  have cl511 : col 7 = 1 → col 17 ≠ 0 → col 2 ≠ 0 → col 13 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl243 a0 hu
    let p1 := of_not_ne (fun hu => cl70 a1 p0 hu)
    let p2 := fun hu => cl249 a0 hu
    let p3 := fun hu => cl483 hu
    let p4 := fun hu => cl220 hu p1
    let p5 := fun hu => cl180 hu a3
    let p6 := fun hu => cl509 hu p4 p5
    let p7 := fun hu => cl246 a0 hu
    let p8 := fun hu => cl334 p1 hu
    let p9 := fun hu => cl455 hu p7 p8
    let p10 := of_not_ne (fun hu => cl510 hu p6 p9 a2 a3)
    let p11 := fun hu => cl183 hu p10
    let p12 := of_not_ne (fun hu => cl6 p3 p11 hu)
    let p13 := fun hu => cl193 p12 hu
    let p14 := of_not_ne (fun hu => cl158 hu p2 p13)
    let p15 := fun hu => cl359 hu p14
    let p16 := fun hu => cl321 p10 hu
    let p17 := of_not_ne (fun hu => cl90 p15 p16 hu)
    let p18 := fun hu => cl337 hu p17
    let p19 := of_not_ne (fun hu => cl456 p1 hu p18 p14)
    let p20 := of_not_ne (fun hu => cl454 p19 hu a3)
    let p21 := fun hu => cl342 hu p19
    let p22 := of_not_ne (fun hu => cl74 hu p21 p18)
    cl260 p20 p22
  have cl512 : col 17 ≠ 0 → col 5 ≠ 2 → col 13 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl309 a2 hu
    let p1 := fun hu => cl453 hu p0 a1
    let p2 := fun hu => cl508 hu
    let p3 := fun hu => cl507 hu
    let p4 := of_not_ne (fun hu => cl22 hu p3 a1)
    let p5 := fun hu => cl224 p4 hu
    let p6 := fun hu => cl511 hu a0 p1 a2
    let p7 := of_not_ne (fun hu => cl30 p5 p6 hu)
    let p8 := fun hu => cl250 p7 hu
    let p9 := of_not_ne (fun hu => cl158 hu p2 p8)
    let p10 := fun hu => cl420 hu
    let p11 := of_not_ne (fun hu => cl492 a0 p6 hu a2 a1)
    let p12 := fun hu => cl304 p11 hu
    let p13 := of_not_ne (fun hu => cl130 p10 hu p12)
    let p14 := fun hu => cl324 hu p13
    cl463 a2 p1 p9 p14
  have cl513 : col 12 = 2 → col 5 ≠ 2 → col 13 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl255 hu a2
    let p1 := fun hu => cl253 hu a0
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl260 p2 hu
    let p4 := fun hu => cl507 hu
    let p5 := of_not_ne (fun hu => cl22 hu p4 a1)
    let p6 := fun hu => cl224 p5 hu
    let p7 := fun hu => cl309 a2 hu
    let p8 := fun hu => cl453 hu p7 a1
    let p9 := fun hu => cl420 hu
    let p10 := fun hu => cl304 a0 hu
    let p11 := of_not_ne (fun hu => cl130 p9 hu p10)
    let p12 := fun hu => cl324 hu p11
    let p13 := fun hu => cl463 a2 p8 hu p12
    let p14 := fun hu => cl508 hu
    let p15 := of_not_ne (fun hu => cl158 p13 p14 hu)
    let p16 := fun hu => cl250 hu p15
    let p17 := of_not_ne (fun hu => cl30 p6 hu p16)
    let p18 := fun hu => cl246 p17 hu
    let p19 := fun hu => cl180 hu a2
    let p20 := of_not_ne (fun hu => cl509 a0 hu p19)
    let p21 := of_not_ne (fun hu => cl512 hu a1 a2)
    let p22 := fun hu => cl71 p21 hu
    let p23 := of_not_ne (fun hu => cl440 p20 p22 hu)
    let p24 := fun hu => cl352 p23 hu
    let p25 := of_not_ne (fun hu => cl110 hu p18 p24)
    let p26 := fun hu => cl356 hu p25
    let p27 := fun hu => cl257 p2 hu
    let p28 := of_not_ne (fun hu => cl62 p27 p12 hu)
    let p29 := fun hu => cl322 p28 hu
    let p30 := of_not_ne (fun hu => cl90 p26 hu p29)
    let p31 := fun hu => cl336 hu p30
    let p32 := fun hu => cl392 p25 hu
    let p33 := fun hu => cl422 hu
    let p34 := fun hu => cl355 p23 hu
    let p35 := of_not_ne (fun hu => cl146 p33 hu p34)
    let p36 := fun hu => cl408 hu p35
    let p37 := of_not_ne (fun hu => cl138 p32 p36 hu)
    let p38 := fun hu => cl343 hu p37
    cl74 p3 p31 p38
  have cl514 : col 5 ≠ 2 → col 13 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl512 hu a0 a1)
    let p1 := fun hu => cl332 p0 hu
    let p2 := fun hu => cl417 hu
    let p3 := fun hu => cl218 hu p0
    let p4 := fun hu => cl513 hu a0 a1
    let p5 := fun hu => cl180 hu a1
    let p6 := fun hu => cl450 hu p4 p5
    let p7 := of_not_ne (fun hu => cl18 p3 hu p6)
    let p8 := fun hu => cl216 p7 hu
    let p9 := of_not_ne (fun hu => cl42 p2 p8 hu)
    let p10 := fun hu => cl292 p9 hu
    let p11 := of_not_ne (fun hu => cl86 p1 hu p10)
    let p12 := fun hu => cl351 p11 hu
    let p13 := fun hu => cl508 hu
    let p14 := fun hu => cl483 hu
    let p15 := fun hu => cl455 hu p12 p10
    let p16 := fun hu => cl309 a1 hu
    let p17 := fun hu => cl453 hu p16 a0
    let p18 := of_not_ne (fun hu => cl510 hu p4 p15 p17 a1)
    let p19 := fun hu => cl183 hu p18
    let p20 := of_not_ne (fun hu => cl6 p14 p19 hu)
    let p21 := fun hu => cl193 p20 hu
    let p22 := of_not_ne (fun hu => cl158 hu p13 p21)
    let p23 := fun hu => cl359 hu p22
    let p24 := fun hu => cl321 p18 hu
    let p25 := of_not_ne (fun hu => cl90 p23 p24 hu)
    let p26 := fun hu => cl358 p25 hu
    let p27 := of_not_ne (fun hu => cl110 hu p12 p26)
    let p28 := of_not_ne (fun hu => cl493 p27 hu p10)
    let p29 := of_not_ne (fun hu => cl454 p28 hu a1)
    let p30 := fun hu => cl342 hu p28
    let p31 := fun hu => cl337 hu p25
    let p32 := of_not_ne (fun hu => cl74 hu p30 p31)
    cl260 p29 p32
  have cl515 : col 34 = 1 → col 18 ≠ 2 → col 13 = 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl454 a0 hu a2)
    let p1 := fun hu => cl342 hu a0
    let p2 := of_not_ne (fun hu => cl74 hu p1 a1)
    cl260 p0 p2
  have cl516 : col 15 = 1 → col 4 ≠ 2 → col 13 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl508 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl183 hu a0
    let p3 := of_not_ne (fun hu => cl6 p1 p2 hu)
    let p4 := fun hu => cl193 p3 hu
    let p5 := of_not_ne (fun hu => cl158 hu p0 p4)
    let p6 := fun hu => cl248 hu p5
    let p7 := of_not_ne (fun hu => cl514 hu a2)
    let p8 := fun hu => cl226 p7 hu
    let p9 := of_not_ne (fun hu => cl30 p6 hu p8)
    let p10 := fun hu => cl243 p9 hu
    let p11 := fun hu => cl359 hu p5
    let p12 := fun hu => cl321 a0 hu
    let p13 := of_not_ne (fun hu => cl90 p11 p12 hu)
    let p14 := fun hu => cl337 hu p13
    let p15 := fun hu => cl515 hu p14 a2
    let p16 := fun hu => cl456 hu p15 p14 p5
    let p17 := of_not_ne (fun hu => cl70 hu p10 p16)
    let p18 := fun hu => cl218 hu p17
    let p19 := of_not_ne (fun hu => cl18 p18 hu a1)
    let p20 := fun hu => cl417 hu
    let p21 := fun hu => cl246 p9 hu
    let p22 := fun hu => cl358 p13 hu
    let p23 := of_not_ne (fun hu => cl110 hu p21 p22)
    let p24 := of_not_ne (fun hu => cl493 p23 p15 hu)
    let p25 := fun hu => cl292 hu p24
    let p26 := of_not_ne (fun hu => cl42 p20 hu p25)
    cl216 p19 p26
  have cl517 : col 21 = 2 → col 22 ≠ 0 → col 4 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl292 hu a0
    let p2 := of_not_ne (fun hu => cl42 p0 hu p1)
    let p3 := fun hu => cl216 hu p2
    let p4 := of_not_ne (fun hu => cl18 hu p3 a2)
    let p5 := fun hu => cl218 p4 hu
    let p6 := fun hu => cl334 hu a0
    let p7 := of_not_ne (fun hu => cl70 p5 hu p6)
    let p8 := fun hu => cl243 hu p7
    let p9 := of_not_ne (fun hu => cl30 hu p8 a3)
    let p10 := fun hu => cl245 p9 hu
    let p11 := fun hu => cl352 a0 hu
    let p12 := of_not_ne (fun hu => cl110 p10 hu p11)
    let p13 := fun hu => cl357 hu p12
    let p14 := fun hu => cl248 p9 hu
    let p15 := fun hu => cl508 hu
    let p16 := of_not_ne (fun hu => cl158 p14 p15 hu)
    let p17 := fun hu => cl361 hu p16
    cl90 a1 p13 p17
  have cl518 : col 22 = 1 → col 21 ≠ 2 → col 18 ≠ 2 → col 34 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl336 hu a0
    let p1 := of_not_ne (fun hu => cl74 hu p0 a2)
    let p2 := fun hu => cl357 a0 hu
    let p3 := fun hu => cl455 hu p2 a1
    let p4 := of_not_ne (fun hu => cl138 hu a3 p3)
    cl341 p1 p4
  have cl519 : col 12 ≠ 2 → col 13 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl508 hu
    let p1 := fun hu => cl180 hu a1
    let p2 := fun hu => cl450 hu a0 p1
    let p3 := fun hu => cl516 hu p2 a1
    let p4 := fun hu => cl438 hu a0 p3
    let p5 := fun hu => cl255 hu a1
    let p6 := of_not_ne (fun hu => cl34 p4 p5 hu)
    let p7 := fun hu => cl259 p6 hu
    let p8 := of_not_ne (fun hu => cl62 hu p3 p7)
    let p9 := fun hu => cl320 p8 hu
    let p10 := of_not_ne (fun hu => cl514 hu a1)
    let p11 := fun hu => cl226 p10 hu
    let p12 := fun hu => cl517 hu p9 p2 p11
    let p13 := fun hu => cl262 p6 hu
    let p14 := fun hu => cl454 hu p4 a1
    let p15 := fun hu => cl518 hu p12 p13 p14
    let p16 := of_not_ne (fun hu => cl90 p9 p15 hu)
    let p17 := fun hu => cl361 p16 hu
    let p18 := of_not_ne (fun hu => cl158 hu p0 p17)
    let p19 := fun hu => cl248 hu p18
    let p20 := fun hu => cl493 hu p14 p12
    let p21 := fun hu => cl358 p16 hu
    let p22 := of_not_ne (fun hu => cl110 p20 hu p21)
    let p23 := fun hu => cl246 hu p22
    cl30 p19 p23 p11
  have cl520 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl255 hu a0
    let p1 := of_not_ne (fun hu => cl519 hu a0)
    let p2 := fun hu => cl253 hu p1
    let p3 := of_not_ne (fun hu => cl34 hu p0 p2)
    let p4 := fun hu => cl260 p3 hu
    let p5 := fun hu => cl180 hu a0
    let p6 := fun hu => cl178 hu p1
    let p7 := of_not_ne (fun hu => cl2 hu p5 p6)
    let p8 := fun hu => cl170 p7 hu
    let p9 := of_not_ne (fun hu => cl514 hu a0)
    let p10 := fun hu => cl199 hu p9
    let p11 := of_not_ne (fun hu => cl10 p8 hu p10)
    let p12 := fun hu => cl204 p11 hu
    let p13 := of_not_ne (fun hu => cl509 p1 hu p5)
    let p14 := fun hu => cl220 p13 hu
    let p15 := of_not_ne (fun hu => cl70 hu p12 p14)
    let p16 := fun hu => cl242 hu p15
    let p17 := fun hu => cl226 p9 hu
    let p18 := of_not_ne (fun hu => cl30 p16 hu p17)
    let p19 := fun hu => cl246 p18 hu
    let p20 := of_not_ne (fun hu => cl440 p13 p12 hu)
    let p21 := fun hu => cl352 p20 hu
    let p22 := of_not_ne (fun hu => cl110 hu p19 p21)
    let p23 := fun hu => cl356 hu p22
    let p24 := fun hu => cl257 p3 hu
    let p25 := fun hu => cl420 hu
    let p26 := fun hu => cl304 p1 hu
    let p27 := of_not_ne (fun hu => cl130 p25 hu p26)
    let p28 := fun hu => cl324 hu p27
    let p29 := of_not_ne (fun hu => cl62 p24 p28 hu)
    let p30 := fun hu => cl322 p29 hu
    let p31 := of_not_ne (fun hu => cl90 p23 hu p30)
    let p32 := fun hu => cl336 hu p31
    let p33 := fun hu => cl392 p22 hu
    let p34 := fun hu => cl422 hu
    let p35 := fun hu => cl355 p20 hu
    let p36 := of_not_ne (fun hu => cl146 p34 hu p35)
    let p37 := fun hu => cl408 hu p36
    let p38 := of_not_ne (fun hu => cl138 p33 p37 hu)
    let p39 := fun hu => cl343 hu p38
    cl74 p4 p32 p39
  have cl521 : col 22 ≠ 0 → col 22 ≠ 2 → col 21 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl90 a0 hu a1)
    let p1 := fun hu => cl357 p0 hu
    let p2 := fun hu => cl352 a2 hu
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl245 hu p3
    let p5 := fun hu => cl520 hu
    let p6 := fun hu => cl321 hu p0
    let p7 := of_not_ne (fun hu => cl464 hu a2 p5 a0 p6)
    let p8 := of_not_ne (fun hu => cl497 p7 hu p5)
    let p9 := fun hu => cl61 hu p8
    let p10 := of_not_ne (fun hu => cl465 a2 p5 hu p9 a0 p6)
    let p11 := fun hu => cl203 p10 hu
    let p12 := fun hu => cl334 hu a2
    let p13 := of_not_ne (fun hu => cl70 p11 hu p12)
    let p14 := fun hu => cl243 hu p13
    let p15 := of_not_ne (fun hu => cl453 p10 p9 hu)
    let p16 := fun hu => cl226 p15 hu
    cl30 p4 p14 p16
  have cl522 : col 22 = 0 → col 21 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl335 hu a0
    let p1 := fun hu => cl520 hu
    let p2 := fun hu => cl356 a0 hu
    let p3 := fun hu => cl352 a1 hu
    let p4 := of_not_ne (fun hu => cl110 p2 hu p3)
    let p5 := fun hu => cl246 hu p4
    let p6 := fun hu => cl359 a0 hu
    let p7 := fun hu => cl508 hu
    let p8 := of_not_ne (fun hu => cl158 p6 p7 hu)
    let p9 := fun hu => cl250 hu p8
    let p10 := of_not_ne (fun hu => cl30 hu p5 p9)
    let p11 := fun hu => cl242 p10 hu
    let p12 := fun hu => cl334 hu a1
    let p13 := of_not_ne (fun hu => cl70 p11 hu p12)
    let p14 := fun hu => cl204 hu p13
    let p15 := fun hu => cl224 hu p10
    let p16 := fun hu => cl507 hu
    let p17 := of_not_ne (fun hu => cl22 p15 p16 hu)
    let p18 := fun hu => cl199 hu p17
    let p19 := of_not_ne (fun hu => cl10 hu p14 p18)
    let p20 := fun hu => cl200 p19 hu
    let p21 := fun hu => cl418 hu
    let p22 := fun hu => cl229 p17 hu
    let p23 := of_not_ne (fun hu => cl78 p21 hu p22)
    let p24 := fun hu => cl315 hu p23
    let p25 := of_not_ne (fun hu => cl58 p20 p24 hu)
    let p26 := fun hu => cl310 hu p25
    let p27 := of_not_ne (fun hu => cl54 hu p1 p26)
    let p28 := fun hu => cl254 hu p27
    let p29 := fun hu => cl320 hu a0
    let p30 := fun hu => cl483 hu
    let p31 := fun hu => cl193 hu p8
    let p32 := of_not_ne (fun hu => cl6 p30 hu p31)
    let p33 := fun hu => cl183 p32 hu
    let p34 := of_not_ne (fun hu => cl62 p29 p33 hu)
    let p35 := fun hu => cl259 hu p34
    let p36 := of_not_ne (fun hu => cl34 p28 hu p35)
    let p37 := fun hu => cl261 p36 hu
    let p38 := fun hu => cl311 p27 hu
    let p39 := fun hu => cl423 hu
    let p40 := fun hu => cl319 p25 hu
    let p41 := of_not_ne (fun hu => cl150 p39 hu p40)
    let p42 := fun hu => cl381 hu p41
    let p43 := of_not_ne (fun hu => cl102 p38 p42 hu)
    let p44 := fun hu => cl340 hu p43
    cl74 p0 p37 p44
  have cl523 : col 15 ≠ 1 → col 5 ≠ 2 → col 21 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl514 a1 hu
    let p1 := fun hu => cl507 hu
    let p2 := of_not_ne (fun hu => cl22 hu p1 a1)
    let p3 := fun hu => cl197 hu p2
    let p4 := fun hu => cl522 hu a2
    let p5 := of_not_ne (fun hu => cl465 a2 p0 p3 hu p4 a0)
    let p6 := of_not_ne (fun hu => cl464 hu a2 p0 p4 a0)
    let p7 := of_not_ne (fun hu => cl497 p6 hu p0)
    cl61 p5 p7
  have cl524 : col 0 = 0 → col 12 ≠ 2 → col 4 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl173 a0 hu
    let p1 := fun hu => cl3 a0 hu
    let p2 := fun hu => cl450 hu a1 p1
    cl18 p0 a2 p2
  have cl525 : col 7 ≠ 1 → col 21 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl292 hu a1
    let p2 := of_not_ne (fun hu => cl42 p0 hu p1)
    let p3 := fun hu => cl216 hu p2
    let p4 := fun hu => cl420 hu
    let p5 := fun hu => cl508 hu
    let p6 := fun hu => cl522 hu a1
    let p7 := of_not_ne (fun hu => cl521 p6 hu a1)
    let p8 := fun hu => cl361 p7 hu
    let p9 := of_not_ne (fun hu => cl158 hu p5 p8)
    let p10 := fun hu => cl248 hu p9
    let p11 := of_not_ne (fun hu => cl30 p10 a0 hu)
    let p12 := fun hu => cl226 hu p11
    let p13 := of_not_ne (fun hu => cl523 hu p12 a1)
    let p14 := fun hu => cl324 p13 hu
    let p15 := of_not_ne (fun hu => cl130 p4 p14 hu)
    let p16 := fun hu => cl304 hu p15
    let p17 := fun hu => cl422 hu
    let p18 := fun hu => cl355 a1 hu
    let p19 := of_not_ne (fun hu => cl146 p17 hu p18)
    let p20 := fun hu => cl408 hu p19
    let p21 := fun hu => cl524 hu p16 p3
    let p22 := fun hu => cl520 hu
    let p23 := of_not_ne (fun hu => cl475 hu p20 p21 p7 p22)
    let p24 := of_not_ne (fun hu => cl497 p23 hu p22)
    let p25 := of_not_ne (fun hu => cl502 p24 hu p12)
    let p26 := fun hu => cl171 hu p25
    let p27 := fun hu => cl450 hu p16 p26
    let p28 := of_not_ne (fun hu => cl18 hu p3 p27)
    let p29 := of_not_ne (fun hu => cl486 p25 hu a0 p12)
    cl218 p28 p29
  have cl526 : col 25 = 2 → col 21 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl520 hu
    let p1 := fun hu => cl313 hu a0
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl179 hu p2
    let p4 := fun hu => cl522 hu a1
    let p5 := of_not_ne (fun hu => cl525 hu a1)
    let p6 := fun hu => cl33 p5 hu
    let p7 := of_not_ne (fun hu => cl517 a1 p4 hu p6)
    let p8 := fun hu => cl175 hu p7
    let p9 := of_not_ne (fun hu => cl2 p3 hu p8)
    let p10 := fun hu => cl243 p5 hu
    let p11 := fun hu => cl334 hu a1
    let p12 := of_not_ne (fun hu => cl70 hu p10 p11)
    let p13 := fun hu => cl203 hu p12
    let p14 := of_not_ne (fun hu => cl497 a0 hu p0)
    let p15 := fun hu => cl202 hu p14
    let p16 := of_not_ne (fun hu => cl10 p13 hu p15)
    cl171 p9 p16
  have cl527 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl526 hu a0
    let p1 := fun hu => cl422 hu
    let p2 := fun hu => cl355 a0 hu
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl408 hu p3
    let p5 := fun hu => cl522 hu a0
    let p6 := of_not_ne (fun hu => cl521 p5 hu a0)
    let p7 := fun hu => cl520 hu
    let p8 := of_not_ne (fun hu => cl475 p0 p4 hu p6 p7)
    let p9 := fun hu => cl417 hu
    let p10 := fun hu => cl292 hu a0
    let p11 := of_not_ne (fun hu => cl42 p9 hu p10)
    let p12 := fun hu => cl216 hu p11
    let p13 := of_not_ne (fun hu => cl524 p8 hu p12)
    let p14 := fun hu => cl420 hu
    let p15 := of_not_ne (fun hu => cl464 p0 a0 p7 p5 hu)
    let p16 := fun hu => cl324 p15 hu
    let p17 := of_not_ne (fun hu => cl130 p14 p16 hu)
    cl304 p13 p17
  have cl528 : col 12 ≠ 2 → col 0 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl179 a1 hu
    let p1 := fun hu => cl519 a0 hu
    let p2 := of_not_ne (fun hu => cl54 p0 p1 hu)
    let p3 := fun hu => cl508 hu
    let p4 := fun hu => cl483 hu
    let p5 := fun hu => cl176 a1 hu
    let p6 := of_not_ne (fun hu => cl50 p5 hu a0)
    let p7 := fun hu => cl252 hu p6
    let p8 := fun hu => cl256 hu p2
    let p9 := of_not_ne (fun hu => cl34 hu p7 p8)
    let p10 := of_not_ne (fun hu => cl438 p9 a0 hu)
    let p11 := fun hu => cl183 hu p10
    let p12 := of_not_ne (fun hu => cl6 p4 p11 hu)
    let p13 := fun hu => cl193 p12 hu
    let p14 := of_not_ne (fun hu => cl158 hu p3 p13)
    let p15 := fun hu => cl359 hu p14
    let p16 := fun hu => cl321 p10 hu
    let p17 := of_not_ne (fun hu => cl90 p15 p16 hu)
    let p18 := fun hu => cl358 p17 hu
    let p19 := fun hu => cl337 hu p17
    let p20 := fun hu => cl527 hu
    cl469 p2 a0 p18 p19 p7 p14 p20
  have cl529 : col 0 = 0 → col 0 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl528 hu a0)
    let p1 := of_not_ne (fun hu => cl509 p0 hu a1)
    let p2 := fun hu => cl527 hu
    let p3 := of_not_ne (fun hu => cl440 p1 hu p2)
    let p4 := fun hu => cl507 hu
    let p5 := fun hu => cl170 a0 hu
    let p6 := fun hu => cl204 hu p3
    let p7 := of_not_ne (fun hu => cl10 p5 p6 hu)
    let p8 := fun hu => cl199 p7 hu
    let p9 := of_not_ne (fun hu => cl22 hu p4 p8)
    let p10 := fun hu => cl224 p9 hu
    let p11 := of_not_ne (fun hu => cl436 p3 hu p2 p10)
    let p12 := fun hu => cl357 hu p11
    let p13 := fun hu => cl243 hu p3
    let p14 := fun hu => cl520 hu
    let p15 := fun hu => cl479 hu p13 p14 p2 p8
    let p16 := of_not_ne (fun hu => cl90 hu p12 p15)
    let p17 := fun hu => cl508 hu
    let p18 := of_not_ne (fun hu => cl30 p10 p13 hu)
    let p19 := fun hu => cl250 p18 hu
    let p20 := of_not_ne (fun hu => cl158 hu p17 p19)
    cl359 p16 p20
  have cl530 : col 0 ≠ 1 → col 25 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl529 hu a0
    let p1 := fun hu => cl520 hu
    let p2 := fun hu => cl423 hu
    let p3 := of_not_ne (fun hu => cl2 p0 a0 hu)
    let p4 := fun hu => cl181 p3 hu
    let p5 := of_not_ne (fun hu => cl54 hu p1 p4)
    let p6 := fun hu => cl311 p5 hu
    let p7 := of_not_ne (fun hu => cl102 p6 hu a1)
    let p8 := fun hu => cl381 p7 hu
    let p9 := of_not_ne (fun hu => cl150 p2 p8 hu)
    let p10 := fun hu => cl319 hu p9
    let p11 := fun hu => cl432 hu p0 p1 p10
    let p12 := fun hu => cl172 p3 hu
    let p13 := of_not_ne (fun hu => cl10 hu p11 p12)
    let p14 := fun hu => cl197 p13 hu
    let p15 := fun hu => cl507 hu
    let p16 := of_not_ne (fun hu => cl22 p14 p15 hu)
    let p17 := fun hu => cl418 hu
    let p18 := fun hu => cl308 p5 hu
    let p19 := of_not_ne (fun hu => cl58 p18 hu p10)
    let p20 := fun hu => cl315 p19 hu
    let p21 := of_not_ne (fun hu => cl78 p17 p20 hu)
    cl229 p16 p21
  have cl531 : col 14 = 2 → col 25 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl520 hu
    let p1 := fun hu => cl310 hu a0
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl311 p2 hu
    let p4 := fun hu => cl423 hu
    let p5 := fun hu => cl319 a0 hu
    let p6 := of_not_ne (fun hu => cl150 p4 hu p5)
    let p7 := fun hu => cl381 hu p6
    cl102 p3 p7 a1
  have cl533 : col 5 ≠ 2 → col 0 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl507 hu
    let p1 := of_not_ne (fun hu => cl22 hu p0 a0)
    let p2 := fun hu => cl197 hu p1
    let p3 := fun hu => cl171 a1 hu
    let p4 := of_not_ne (fun hu => cl10 p2 p3 hu)
    let p5 := fun hu => cl205 p4 hu
    let p6 := fun hu => cl527 hu
    let p7 := fun hu => cl174 a1 hu
    let p8 := of_not_ne (fun hu => cl459 hu p5 p6 p7)
    let p9 := fun hu => cl224 p1 hu
    let p10 := of_not_ne (fun hu => cl436 p8 hu p6 p9)
    let p11 := fun hu => cl357 hu p10
    let p12 := fun hu => cl243 hu p8
    let p13 := fun hu => cl180 a1 hu
    let p14 := fun hu => cl479 hu p12 p13 p6 a0
    let p15 := of_not_ne (fun hu => cl90 hu p11 p14)
    let p16 := fun hu => cl508 hu
    let p17 := of_not_ne (fun hu => cl30 p9 p12 hu)
    let p18 := fun hu => cl250 p17 hu
    let p19 := of_not_ne (fun hu => cl158 hu p16 p18)
    cl359 p15 p19
  have cl534 : col 25 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl530 hu a0)
    let p1 := fun hu => cl171 p0 hu
    let p2 := of_not_ne (fun hu => cl533 hu p0)
    let p3 := fun hu => cl199 hu p2
    let p4 := of_not_ne (fun hu => cl10 hu p1 p3)
    let p5 := fun hu => cl200 p4 hu
    let p6 := fun hu => cl418 hu
    let p7 := fun hu => cl229 p2 hu
    let p8 := of_not_ne (fun hu => cl78 p6 hu p7)
    let p9 := fun hu => cl315 hu p8
    let p10 := fun hu => cl531 hu a0
    cl58 p5 p9 p10
  have cl537 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl313 a0 hu
    cl534 p0
  have cl538 : col 18 = 2 → False := fun a0 =>
    let p0 := fun hu => cl340 a0 hu
    cl534 p0
  have cl539 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl346 a0 hu
    cl534 p0
  have cl542 : col 13 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl520 hu
    let p1 := fun hu => cl537 hu
    cl54 a0 p0 p1
  have cl543 : col 20 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl419 hu
    let p1 := fun hu => cl539 hu
    cl82 p0 a0 p1
  have cl546 : col 14 = 1 → False := fun a0 =>
    let p0 := fun hu => cl61 a0 hu
    let p1 := fun hu => cl309 hu a0
    let p2 := fun hu => cl497 hu p0 p1
    cl534 p2
  have cl550 : col 8 = 0 → False := fun a0 =>
    let p0 := fun hu => cl254 a0 hu
    cl542 p0
  have cl551 : col 34 = 1 → False := fun a0 =>
    let p0 := fun hu => cl348 hu a0
    cl543 p0
  have cl553 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl392 a0 hu
    let p1 := fun hu => cl551 hu
    let p2 := of_not_ne (fun hu => cl138 p0 p1 hu)
    let p3 := fun hu => cl111 a0 hu
    let p4 := fun hu => cl527 hu
    cl455 p2 p3 p4
  have cl554 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl91 hu a0
    let p1 := fun hu => cl93 a0 hu
    let p2 := fun hu => cl521 p0 p1 hu
    let p3 := fun hu => cl538 hu
    let p4 := fun hu => cl551 hu
    cl518 a0 p2 p3 p4
  have cl555 : col 22 = 0 → False := fun a0 =>
    let p0 := fun hu => cl320 hu a0
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl359 a0 hu
    let p3 := fun hu => cl508 hu
    let p4 := of_not_ne (fun hu => cl158 p2 p3 hu)
    let p5 := fun hu => cl193 hu p4
    let p6 := of_not_ne (fun hu => cl6 p1 hu p5)
    let p7 := fun hu => cl183 p6 hu
    let p8 := fun hu => cl550 hu
    let p9 := fun hu => cl335 hu a0
    let p10 := fun hu => cl538 hu
    let p11 := of_not_ne (fun hu => cl74 p9 hu p10)
    let p12 := fun hu => cl261 hu p11
    let p13 := of_not_ne (fun hu => cl34 p8 p12 hu)
    let p14 := fun hu => cl259 p13 hu
    cl62 p0 p7 p14
  have cl556 : col 22 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl554 hu
    cl90 p0 p1 a0
  have cl558 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl358 hu a0
    cl556 p0
  have cl559 : col 39 = 2 → False := fun a0 =>
    let p0 := fun hu => cl361 hu a0
    cl556 p0
  have cl560 : col 27 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl553 hu
    let p1 := fun hu => cl558 hu
    cl110 p0 a0 p1
  have cl561 : col 39 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl508 hu
    let p1 := fun hu => cl559 hu
    cl158 a0 p0 p1
  have cl562 : col 7 = 1 → False := fun a0 =>
    let p0 := fun hu => cl246 a0 hu
    cl560 p0
  have cl564 : col 7 = 0 → False := fun a0 =>
    let p0 := fun hu => cl248 a0 hu
    cl561 p0
  have cl566 : col 7 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl564 hu
    let p1 := fun hu => cl562 hu
    cl30 p0 p1 a0
  have cl567 : col 2 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl534 hu)
    let p1 := fun hu => cl527 hu
    let p2 := fun hu => cl520 hu
    let p3 := fun hu => cl546 hu
    let p4 := of_not_ne (fun hu => cl561 hu)
    cl466 p0 p1 p2 a0 p3 p4
  have cl569 : col 5 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl567 hu)
    let p1 := fun hu => cl507 hu
    let p2 := of_not_ne (fun hu => cl22 hu p1 a0)
    cl197 p0 p2
  have cl572 : False := 
    let p0 := of_not_ne (fun hu => cl569 hu)
    let p1 := of_not_ne (fun hu => cl566 hu)
    cl226 p0 p1
  exact cl572
