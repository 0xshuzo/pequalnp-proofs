import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27496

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

end PEqualNP.Outside.L_lib_27496

open PEqualNP.Outside.L_lib_27496 in
theorem PEqualNP.Outside.L_lib_27496 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 10), (0, 14), (0, 22), (0, 23), (0, 26), (1, 5), (1, 18), (1, 21), (1, 34), (2, 3), (2, 18), (2, 21), (2, 22), (2, 39), (3, 4), (3, 30), (3, 32), (4, 8), (4, 20), (4, 39), (5, 6), (5, 33), (6, 8), (6, 9), (6, 10), (6, 15), (6, 18), (6, 26), (6, 27), (6, 28), (6, 31), (6, 35), (6, 37), (6, 39), (7, 9), (7, 28), (7, 30), (7, 32), (8, 17), (9, 40), (10, 17), (11, 21), (11, 25), (11, 29), (11, 34), (12, 13), (12, 15), (12, 31), (12, 38), (13, 16), (13, 22), (13, 23), (13, 33), (14, 17), (14, 36), (14, 38), (15, 24), (16, 19), (16, 25), (16, 34), (17, 20), (19, 23), (19, 26), (19, 35), (20, 32), (20, 36), (21, 30), (23, 38), (24, 36), (24, 37), (24, 38), (25, 27), (25, 35), (27, 29), (28, 29), (29, 30), (31, 33), (32, 40), (33, 34), (36, 40), (37, 40)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 5) (col0 6) (col0 n)
  have h : ∀ e ∈ [(0, 10), (0, 14), (0, 22), (0, 23), (0, 26), (1, 5), (1, 18), (1, 21), (1, 34), (2, 3), (2, 18), (2, 21), (2, 22), (2, 39), (3, 4), (3, 30), (3, 32), (4, 8), (4, 20), (4, 39), (5, 6), (5, 33), (6, 8), (6, 9), (6, 10), (6, 15), (6, 18), (6, 26), (6, 27), (6, 28), (6, 31), (6, 35), (6, 37), (6, 39), (7, 9), (7, 28), (7, 30), (7, 32), (8, 17), (9, 40), (10, 17), (11, 21), (11, 25), (11, 29), (11, 34), (12, 13), (12, 15), (12, 31), (12, 38), (13, 16), (13, 22), (13, 23), (13, 33), (14, 17), (14, 36), (14, 38), (15, 24), (16, 19), (16, 25), (16, 34), (17, 20), (19, 23), (19, 26), (19, 35), (20, 32), (20, 36), (21, 30), (23, 38), (24, 36), (24, 37), (24, 38), (25, 27), (25, 35), (27, 29), (28, 29), (29, 30), (31, 33), (32, 40), (33, 34), (36, 40), (37, 40)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 5) (col0 6) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 5 = 0 := perm_left (col0 5) (col0 6)
  have cv0 : col 6 = 1 := perm_right (col0 5) (col0 6) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e80 := (peel h).1
  have cl0 : col 5 ≠ 0 → False := fun h => h cu0
  have cl1 : col 6 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl20 : col 4 = 0 → col 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl57 : col 13 = 1 → col 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl85 : col 20 = 1 → col 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl104 : col 25 = 0 → col 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl131 : col 32 = 0 → col 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl132 : col 32 = 0 → col 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 0 = 0 → col 10 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl168 : col 0 = 2 → col 10 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl169 : col 0 = 0 → col 14 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl170 : col 0 = 1 → col 14 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl171 : col 0 = 2 → col 14 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl172 : col 0 = 0 → col 22 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl173 : col 0 = 1 → col 22 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl175 : col 0 = 0 → col 23 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl176 : col 0 = 1 → col 23 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl177 : col 0 = 2 → col 23 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl178 : col 0 = 0 → col 26 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl180 : col 0 = 2 → col 26 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl181 : col 1 = 0 → col 5 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl186 : col 1 = 2 → col 18 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl188 : col 1 = 1 → col 21 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl189 : col 1 = 2 → col 21 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl191 : col 1 = 1 → col 34 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl192 : col 1 = 2 → col 34 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl194 : col 2 = 1 → col 3 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl195 : col 2 = 2 → col 3 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl196 : col 2 = 0 → col 18 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl199 : col 2 = 0 → col 21 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl200 : col 2 = 1 → col 21 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl201 : col 2 = 2 → col 21 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl202 : col 2 = 0 → col 22 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl203 : col 2 = 1 → col 22 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl205 : col 2 = 0 → col 39 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl207 : col 2 = 2 → col 39 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl208 : col 3 = 0 → col 4 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl209 : col 3 = 1 → col 4 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl210 : col 3 = 2 → col 4 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl211 : col 3 = 0 → col 30 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl212 : col 3 = 1 → col 30 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl213 : col 3 = 2 → col 30 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl214 : col 3 = 0 → col 32 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl215 : col 3 = 1 → col 32 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl216 : col 3 = 2 → col 32 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl217 : col 4 = 0 → col 8 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl219 : col 4 = 2 → col 8 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl220 : col 4 = 0 → col 20 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl221 : col 4 = 1 → col 20 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl222 : col 4 = 2 → col 20 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl223 : col 4 = 0 → col 39 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl225 : col 4 = 2 → col 39 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl229 : col 5 = 0 → col 33 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl233 : col 6 = 1 → col 8 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl236 : col 6 = 1 → col 9 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl239 : col 6 = 1 → col 10 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl242 : col 6 = 1 → col 15 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl245 : col 6 = 1 → col 18 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl248 : col 6 = 1 → col 26 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl251 : col 6 = 1 → col 27 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl254 : col 6 = 1 → col 28 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl257 : col 6 = 1 → col 31 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl260 : col 6 = 1 → col 35 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl263 : col 6 = 1 → col 37 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl266 : col 6 = 1 → col 39 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl268 : col 7 = 0 → col 9 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl270 : col 7 = 2 → col 9 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl271 : col 7 = 0 → col 28 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl273 : col 7 = 2 → col 28 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl274 : col 7 = 0 → col 30 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl275 : col 7 = 1 → col 30 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl276 : col 7 = 2 → col 30 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl277 : col 7 = 0 → col 32 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl278 : col 7 = 1 → col 32 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl279 : col 7 = 2 → col 32 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl280 : col 8 = 0 → col 17 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl282 : col 8 = 2 → col 17 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl283 : col 9 = 0 → col 40 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl285 : col 9 = 2 → col 40 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl286 : col 10 = 0 → col 17 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl288 : col 10 = 2 → col 17 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl289 : col 11 = 0 → col 21 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl290 : col 11 = 1 → col 21 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl291 : col 11 = 2 → col 21 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl292 : col 11 = 0 → col 25 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl293 : col 11 = 1 → col 25 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl294 : col 11 = 2 → col 25 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl295 : col 11 = 0 → col 29 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl296 : col 11 = 1 → col 29 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl297 : col 11 = 2 → col 29 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl298 : col 11 = 0 → col 34 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl299 : col 11 = 1 → col 34 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl300 : col 11 = 2 → col 34 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl301 : col 12 = 0 → col 13 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl302 : col 12 = 1 → col 13 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl303 : col 12 = 2 → col 13 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl304 : col 12 = 0 → col 15 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl306 : col 12 = 2 → col 15 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl307 : col 12 = 0 → col 31 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl311 : col 12 = 1 → col 38 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl312 : col 12 = 2 → col 38 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl313 : col 13 = 0 → col 16 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl314 : col 13 = 1 → col 16 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl315 : col 13 = 2 → col 16 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl318 : col 13 = 2 → col 22 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl319 : col 13 = 0 → col 23 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl320 : col 13 = 1 → col 23 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl321 : col 13 = 2 → col 23 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl323 : col 13 = 1 → col 33 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl324 : col 13 = 2 → col 33 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl325 : col 14 = 0 → col 17 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl326 : col 14 = 1 → col 17 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl327 : col 14 = 2 → col 17 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl328 : col 14 = 0 → col 36 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl329 : col 14 = 1 → col 36 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl330 : col 14 = 2 → col 36 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl331 : col 14 = 0 → col 38 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl332 : col 14 = 1 → col 38 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl333 : col 14 = 2 → col 38 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl334 : col 15 = 0 → col 24 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl336 : col 15 = 2 → col 24 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl337 : col 16 = 0 → col 19 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl338 : col 16 = 1 → col 19 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl339 : col 16 = 2 → col 19 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl340 : col 16 = 0 → col 25 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl341 : col 16 = 1 → col 25 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl342 : col 16 = 2 → col 25 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl343 : col 16 = 0 → col 34 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl344 : col 16 = 1 → col 34 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl345 : col 16 = 2 → col 34 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl346 : col 17 = 0 → col 20 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl347 : col 17 = 1 → col 20 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl348 : col 17 = 2 → col 20 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl349 : col 19 = 0 → col 23 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl350 : col 19 = 1 → col 23 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl351 : col 19 = 2 → col 23 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl352 : col 19 = 0 → col 26 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl354 : col 19 = 2 → col 26 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl355 : col 19 = 0 → col 35 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl357 : col 19 = 2 → col 35 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl358 : col 20 = 0 → col 32 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl359 : col 20 = 1 → col 32 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl360 : col 20 = 2 → col 32 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl361 : col 20 = 0 → col 36 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl362 : col 20 = 1 → col 36 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl363 : col 20 = 2 → col 36 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl364 : col 21 = 0 → col 30 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl365 : col 21 = 1 → col 30 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl366 : col 21 = 2 → col 30 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl367 : col 23 = 0 → col 38 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl368 : col 23 = 1 → col 38 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl369 : col 23 = 2 → col 38 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl370 : col 24 = 0 → col 36 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl371 : col 24 = 1 → col 36 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl372 : col 24 = 2 → col 36 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl373 : col 24 = 0 → col 37 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl375 : col 24 = 2 → col 37 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl376 : col 24 = 0 → col 38 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl377 : col 24 = 1 → col 38 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl378 : col 24 = 2 → col 38 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl379 : col 25 = 0 → col 27 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl381 : col 25 = 2 → col 27 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl382 : col 25 = 0 → col 35 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl384 : col 25 = 2 → col 35 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl385 : col 27 = 0 → col 29 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl387 : col 27 = 2 → col 29 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl388 : col 28 = 0 → col 29 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl390 : col 28 = 2 → col 29 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl391 : col 29 = 0 → col 30 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl392 : col 29 = 1 → col 30 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl393 : col 29 = 2 → col 30 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl396 : col 31 = 2 → col 33 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl397 : col 32 = 0 → col 40 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl398 : col 32 = 1 → col 40 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl399 : col 32 = 2 → col 40 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl401 : col 33 = 1 → col 34 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl402 : col 33 = 2 → col 34 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl403 : col 36 = 0 → col 40 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl404 : col 36 = 1 → col 40 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl405 : col 36 = 2 → col 40 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl406 : col 37 = 0 → col 40 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl408 : col 37 = 2 → col 40 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl413 : col 1 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl181 a0 p0
  have cl414 : col 33 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl229 p0 a0
  have cl415 : col 8 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl233 p0 a0
  have cl416 : col 9 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl236 p0 a0
  have cl417 : col 10 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl239 p0 a0
  have cl418 : col 15 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl242 p0 a0
  have cl419 : col 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl245 p0 a0
  have cl420 : col 26 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl248 p0 a0
  have cl421 : col 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl251 p0 a0
  have cl422 : col 28 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl254 p0 a0
  have cl423 : col 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl257 p0 a0
  have cl424 : col 35 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl260 p0 a0
  have cl425 : col 37 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl263 p0 a0
  have cl426 : col 39 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl266 p0 a0
  have cl427 : col 32 = 1 → col 34 = 2 → col 35 = 2 → col 17 ≠ 1 → col 0 ≠ 1 → col 20 ≠ 0 → col 23 ≠ 2 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl422 hu
    let p1 := fun hu => cl278 hu a0
    let p2 := of_not_ne (fun hu => cl30 a7 p1 hu)
    let p3 := fun hu => cl273 p2 hu
    let p4 := of_not_ne (fun hu => cl114 hu p0 p3)
    let p5 := fun hu => cl388 p4 hu
    let p6 := fun hu => cl359 hu a0
    let p7 := of_not_ne (fun hu => cl82 a5 p6 hu)
    let p8 := fun hu => cl348 hu p7
    let p9 := of_not_ne (fun hu => cl70 hu a3 p8)
    let p10 := fun hu => cl286 hu p9
    let p11 := fun hu => cl417 hu
    let p12 := of_not_ne (fun hu => cl42 p10 p11 hu)
    let p13 := fun hu => cl168 hu p12
    let p14 := of_not_ne (fun hu => cl2 hu a4 p13)
    let p15 := fun hu => cl175 p14 hu
    let p16 := of_not_ne (fun hu => cl94 p15 hu a6)
    let p17 := fun hu => cl350 hu p16
    let p18 := fun hu => cl357 hu a2
    let p19 := of_not_ne (fun hu => cl78 hu p17 p18)
    let p20 := fun hu => cl337 hu p19
    let p21 := fun hu => cl345 hu a1
    let p22 := of_not_ne (fun hu => cl66 p20 hu p21)
    let p23 := fun hu => cl341 p22 hu
    let p24 := fun hu => cl384 hu a2
    let p25 := of_not_ne (fun hu => cl102 hu p23 p24)
    let p26 := fun hu => cl292 hu p25
    let p27 := fun hu => cl300 hu a1
    let p28 := of_not_ne (fun hu => cl46 p26 hu p27)
    let p29 := fun hu => cl296 p28 hu
    let p30 := fun hu => cl379 p25 hu
    let p31 := fun hu => cl421 hu
    let p32 := of_not_ne (fun hu => cl110 p30 p31 hu)
    let p33 := fun hu => cl387 p32 hu
    cl118 p5 p29 p33
  have cl428 : col 30 = 2 → col 3 ≠ 0 → col 21 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl366 hu a0
    let p1 := of_not_ne (fun hu => cl86 hu a2 p0)
    let p2 := fun hu => cl199 hu p1
    let p3 := fun hu => cl213 hu a0
    let p4 := of_not_ne (fun hu => cl14 a1 hu p3)
    let p5 := fun hu => cl194 hu p4
    cl10 p2 p5 a3
  have cl429 : col 17 = 2 → col 20 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl415 hu
    let p1 := fun hu => cl282 hu a0
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl217 hu p2
    let p4 := fun hu => cl348 a0 hu
    let p5 := of_not_ne (fun hu => cl82 a1 hu p4)
    let p6 := fun hu => cl221 hu p5
    cl18 p3 p6 a2
  have cl430 : col 29 = 0 → col 30 ≠ 2 → col 7 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl391 a0 hu
    let p1 := of_not_ne (fun hu => cl122 p0 hu a1)
    let p2 := fun hu => cl275 hu p1
    let p3 := fun hu => cl388 hu a0
    let p4 := fun hu => cl422 hu
    let p5 := of_not_ne (fun hu => cl114 p3 p4 hu)
    let p6 := fun hu => cl273 hu p5
    cl30 a2 p2 p6
  have cl431 : col 34 = 2 → col 16 ≠ 0 → col 35 = 2 → col 38 = 2 → col 2 ≠ 2 → col 40 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl345 hu a0
    let p1 := of_not_ne (fun hu => cl66 a1 hu p0)
    let p2 := fun hu => cl341 p1 hu
    let p3 := fun hu => cl384 hu a2
    let p4 := of_not_ne (fun hu => cl102 hu p2 p3)
    let p5 := fun hu => cl292 hu p4
    let p6 := fun hu => cl300 hu a0
    let p7 := of_not_ne (fun hu => cl46 p5 hu p6)
    let p8 := fun hu => cl296 p7 hu
    let p9 := fun hu => cl379 p4 hu
    let p10 := fun hu => cl421 hu
    let p11 := of_not_ne (fun hu => cl110 p9 p10 hu)
    let p12 := fun hu => cl387 p11 hu
    let p13 := of_not_ne (fun hu => cl118 hu p8 p12)
    let p14 := fun hu => cl416 hu
    let p15 := fun hu => cl285 hu a5
    let p16 := of_not_ne (fun hu => cl38 hu p14 p15)
    let p17 := fun hu => cl268 hu p16
    let p18 := of_not_ne (fun hu => cl430 p13 hu p17)
    let p19 := fun hu => cl425 hu
    let p20 := fun hu => cl408 hu a5
    let p21 := of_not_ne (fun hu => cl150 hu p19 p20)
    let p22 := fun hu => cl373 hu p21
    let p23 := fun hu => cl378 hu a3
    let p24 := of_not_ne (fun hu => cl98 p22 hu p23)
    let p25 := fun hu => cl371 p24 hu
    let p26 := fun hu => cl405 hu a5
    let p27 := of_not_ne (fun hu => cl146 hu p25 p26)
    let p28 := fun hu => cl328 hu p27
    let p29 := fun hu => cl333 hu a3
    let p30 := of_not_ne (fun hu => cl58 p28 hu p29)
    let p31 := fun hu => cl326 p30 hu
    let p32 := fun hu => cl338 p1 hu
    let p33 := fun hu => cl357 hu a2
    let p34 := of_not_ne (fun hu => cl78 hu p32 p33)
    let p35 := fun hu => cl349 p34 hu
    let p36 := fun hu => cl369 hu a3
    let p37 := of_not_ne (fun hu => cl94 p35 hu p36)
    let p38 := fun hu => cl176 hu p37
    let p39 := fun hu => cl361 hu p27
    let p40 := fun hu => cl427 hu a0 a2 p31 p38 p39 p36 p17
    let p41 := fun hu => cl399 hu a5
    let p42 := of_not_ne (fun hu => cl130 hu p40 p41)
    let p43 := fun hu => cl214 hu p42
    let p44 := fun hu => cl413 hu
    let p45 := fun hu => cl192 hu a0
    let p46 := of_not_ne (fun hu => cl6 p44 hu p45)
    let p47 := fun hu => cl188 p46 hu
    cl428 p18 p43 p47 a4
  have cl432 : col 29 = 1 → col 21 ≠ 1 → col 30 ≠ 2 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl296 hu a0
    let p1 := fun hu => cl392 a0 hu
    let p2 := of_not_ne (fun hu => cl122 hu p1 a2)
    let p3 := fun hu => cl364 hu p2
    let p4 := of_not_ne (fun hu => cl86 p3 a1 hu)
    let p5 := fun hu => cl291 hu p4
    let p6 := of_not_ne (fun hu => cl46 hu p0 p5)
    let p7 := fun hu => cl298 p6 hu
    let p8 := fun hu => cl413 hu
    let p9 := fun hu => cl189 hu p4
    let p10 := of_not_ne (fun hu => cl6 p8 hu p9)
    let p11 := fun hu => cl191 p10 hu
    cl138 p7 p11 a3
  have cl433 : col 21 ≠ 1 → col 29 ≠ 0 → col 30 ≠ 2 → col 34 ≠ 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl413 hu
    let p1 := fun hu => cl421 hu
    let p2 := fun hu => cl432 hu a0 a2 a3
    let p3 := of_not_ne (fun hu => cl118 a1 p2 hu)
    let p4 := fun hu => cl387 hu p3
    let p5 := of_not_ne (fun hu => cl110 hu p1 p4)
    let p6 := fun hu => cl379 hu p5
    let p7 := of_not_ne (fun hu => cl102 p6 hu a4)
    let p8 := fun hu => cl293 hu p7
    let p9 := fun hu => cl297 hu p3
    let p10 := of_not_ne (fun hu => cl46 hu p8 p9)
    let p11 := fun hu => cl298 p10 hu
    let p12 := of_not_ne (fun hu => cl138 p11 hu a3)
    let p13 := fun hu => cl191 hu p12
    let p14 := fun hu => cl289 p10 hu
    let p15 := of_not_ne (fun hu => cl86 p14 a0 hu)
    let p16 := fun hu => cl189 hu p15
    cl6 p0 p13 p16
  have cl434 : col 21 = 1 → col 2 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl200 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a1)
    let p2 := fun hu => cl196 p1 hu
    let p3 := fun hu => cl419 hu
    let p4 := fun hu => cl413 hu
    let p5 := fun hu => cl188 hu a0
    let p6 := of_not_ne (fun hu => cl6 p4 p5 hu)
    let p7 := fun hu => cl186 p6 hu
    cl74 p2 p3 p7
  have cl436 : col 30 = 2 → col 2 ≠ 2 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl434 hu a1
    let p1 := of_not_ne (fun hu => cl428 a0 hu p0 a1)
    let p2 := fun hu => cl214 p1 hu
    let p3 := fun hu => cl416 hu
    let p4 := fun hu => cl285 hu a2
    let p5 := of_not_ne (fun hu => cl38 hu p3 p4)
    let p6 := fun hu => cl268 hu p5
    let p7 := fun hu => cl276 hu a0
    let p8 := of_not_ne (fun hu => cl30 p6 hu p7)
    let p9 := fun hu => cl278 p8 hu
    let p10 := fun hu => cl399 hu a2
    cl130 p2 p9 p10
  have cl437 : col 38 = 2 → col 39 = 2 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl207 hu a1
    let p1 := fun hu => cl434 hu p0
    let p2 := fun hu => cl436 hu p0 a2
    let p3 := fun hu => cl416 hu
    let p4 := fun hu => cl285 hu a2
    let p5 := of_not_ne (fun hu => cl38 hu p3 p4)
    let p6 := fun hu => cl268 hu p5
    let p7 := fun hu => cl430 hu p2 p6
    let p8 := fun hu => cl425 hu
    let p9 := fun hu => cl408 hu a2
    let p10 := of_not_ne (fun hu => cl150 hu p8 p9)
    let p11 := fun hu => cl373 hu p10
    let p12 := fun hu => cl378 hu a0
    let p13 := of_not_ne (fun hu => cl98 p11 hu p12)
    let p14 := fun hu => cl371 p13 hu
    let p15 := fun hu => cl405 hu a2
    let p16 := of_not_ne (fun hu => cl146 hu p14 p15)
    let p17 := fun hu => cl328 hu p16
    let p18 := fun hu => cl333 hu a0
    let p19 := of_not_ne (fun hu => cl58 p17 hu p18)
    let p20 := fun hu => cl170 hu p19
    let p21 := fun hu => cl326 p19 hu
    let p22 := fun hu => cl361 hu p16
    let p23 := fun hu => cl225 hu a1
    let p24 := fun hu => cl429 hu p22 p23
    let p25 := of_not_ne (fun hu => cl70 hu p21 p24)
    let p26 := fun hu => cl286 hu p25
    let p27 := fun hu => cl417 hu
    let p28 := of_not_ne (fun hu => cl42 p26 p27 hu)
    let p29 := fun hu => cl168 hu p28
    let p30 := of_not_ne (fun hu => cl2 hu p20 p29)
    let p31 := fun hu => cl175 p30 hu
    let p32 := fun hu => cl369 hu a0
    let p33 := of_not_ne (fun hu => cl94 p31 hu p32)
    let p34 := fun hu => cl350 hu p33
    let p35 := fun hu => cl178 p30 hu
    let p36 := fun hu => cl420 hu
    let p37 := of_not_ne (fun hu => cl106 p35 p36 hu)
    let p38 := fun hu => cl354 hu p37
    let p39 := of_not_ne (fun hu => cl78 hu p34 p38)
    let p40 := fun hu => cl337 hu p39
    let p41 := fun hu => cl355 p39 hu
    let p42 := fun hu => cl424 hu
    let p43 := of_not_ne (fun hu => cl142 p41 p42 hu)
    let p44 := fun hu => cl431 hu p40 p43 a0 p0 a2
    let p45 := fun hu => cl384 hu p43
    cl433 p1 p7 p2 p44 p45
  have cl438 : col 23 = 0 → col 13 ≠ 1 → col 38 ≠ 2 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl367 a0 hu
    let p1 := of_not_ne (fun hu => cl154 p0 hu a2)
    let p2 := fun hu => cl311 hu p1
    let p3 := fun hu => cl319 hu a0
    let p4 := of_not_ne (fun hu => cl54 p3 a1 hu)
    let p5 := fun hu => cl303 hu p4
    let p6 := of_not_ne (fun hu => cl50 hu p2 p5)
    let p7 := fun hu => cl304 p6 hu
    let p8 := fun hu => cl418 hu
    let p9 := fun hu => cl377 hu p1
    let p10 := of_not_ne (fun hu => cl98 a3 p9 hu)
    let p11 := fun hu => cl336 hu p10
    cl62 p7 p8 p11
  have cl439 : col 16 = 1 → col 19 ≠ 0 → col 39 = 2 → col 40 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl338 a0 hu
    let p3 := of_not_ne (fun hu => cl78 a1 p2 hu)
    let p4 := fun hu => cl354 p3 hu
    let p5 := of_not_ne (fun hu => cl106 hu p1 p4)
    let p6 := fun hu => cl178 hu p5
    let p7 := fun hu => cl314 hu a0
    let p8 := fun hu => cl437 hu a2 a3
    let p9 := fun hu => cl425 hu
    let p10 := fun hu => cl408 hu a3
    let p11 := of_not_ne (fun hu => cl150 hu p9 p10)
    let p12 := fun hu => cl373 hu p11
    let p13 := fun hu => cl438 hu p7 p8 p12
    let p14 := fun hu => cl351 p3 hu
    let p15 := of_not_ne (fun hu => cl94 p13 hu p14)
    let p16 := fun hu => cl176 hu p15
    let p17 := of_not_ne (fun hu => cl2 p6 p16 hu)
    let p18 := fun hu => cl168 p17 hu
    let p19 := of_not_ne (fun hu => cl42 hu p0 p18)
    let p20 := fun hu => cl286 p19 hu
    let p21 := fun hu => cl368 p15 hu
    let p22 := of_not_ne (fun hu => cl154 hu p21 p8)
    let p23 := fun hu => cl331 hu p22
    let p24 := fun hu => cl171 p17 hu
    let p25 := of_not_ne (fun hu => cl58 p23 hu p24)
    let p26 := fun hu => cl326 p25 hu
    let p27 := of_not_ne (fun hu => cl70 p20 p26 hu)
    let p28 := fun hu => cl329 p25 hu
    let p29 := fun hu => cl405 hu a3
    let p30 := of_not_ne (fun hu => cl146 hu p28 p29)
    let p31 := fun hu => cl361 hu p30
    let p32 := fun hu => cl225 hu a2
    cl429 p27 p31 p32
  have cl440 : col 34 ≠ 2 → col 39 = 2 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl424 hu
    let p1 := fun hu => cl207 hu a1
    let p2 := fun hu => cl434 hu p1
    let p3 := fun hu => cl436 hu p1 a2
    let p4 := fun hu => cl416 hu
    let p5 := fun hu => cl285 hu a2
    let p6 := of_not_ne (fun hu => cl38 hu p4 p5)
    let p7 := fun hu => cl268 hu p6
    let p8 := fun hu => cl430 hu p3 p7
    let p9 := of_not_ne (fun hu => cl433 p2 p8 p3 a0 hu)
    let p10 := fun hu => cl384 p9 hu
    let p11 := of_not_ne (fun hu => cl142 hu p0 p10)
    let p12 := fun hu => cl355 hu p11
    let p13 := fun hu => cl439 hu p12 a1 a2
    let p14 := fun hu => cl342 hu p9
    let p15 := of_not_ne (fun hu => cl66 hu p13 p14)
    let p16 := fun hu => cl343 p15 hu
    let p17 := of_not_ne (fun hu => cl138 p16 hu a0)
    let p18 := fun hu => cl299 hu p17
    let p19 := fun hu => cl294 hu p9
    let p20 := of_not_ne (fun hu => cl46 hu p18 p19)
    let p21 := fun hu => cl289 p20 hu
    let p22 := fun hu => cl413 hu
    let p23 := fun hu => cl191 hu p17
    let p24 := of_not_ne (fun hu => cl6 p22 p23 hu)
    let p25 := fun hu => cl189 p24 hu
    cl86 p21 p2 p25
  have cl441 : col 16 = 0 → col 23 ≠ 0 → col 13 ≠ 1 → col 38 ≠ 2 → col 4 ≠ 2 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl337 a0 hu
    let p3 := fun hu => cl313 hu a0
    let p4 := of_not_ne (fun hu => cl54 p3 a2 hu)
    let p5 := fun hu => cl321 p4 hu
    let p6 := of_not_ne (fun hu => cl94 a1 hu p5)
    let p7 := fun hu => cl350 hu p6
    let p8 := of_not_ne (fun hu => cl78 p2 p7 hu)
    let p9 := fun hu => cl354 p8 hu
    let p10 := of_not_ne (fun hu => cl106 hu p1 p9)
    let p11 := fun hu => cl178 hu p10
    let p12 := fun hu => cl176 hu p6
    let p13 := of_not_ne (fun hu => cl2 p11 p12 hu)
    let p14 := fun hu => cl168 p13 hu
    let p15 := of_not_ne (fun hu => cl42 hu p0 p14)
    let p16 := fun hu => cl286 p15 hu
    let p17 := fun hu => cl368 p6 hu
    let p18 := of_not_ne (fun hu => cl154 hu p17 a3)
    let p19 := fun hu => cl331 hu p18
    let p20 := fun hu => cl171 p13 hu
    let p21 := of_not_ne (fun hu => cl58 p19 hu p20)
    let p22 := fun hu => cl326 p21 hu
    let p23 := of_not_ne (fun hu => cl70 p16 p22 hu)
    let p24 := fun hu => cl329 p21 hu
    let p25 := of_not_ne (fun hu => cl146 hu p24 a5)
    let p26 := fun hu => cl361 hu p25
    cl429 p23 p26 a4
  have cl442 : col 39 = 2 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl207 hu a0
    let p1 := fun hu => cl436 hu p0 a1
    let p2 := fun hu => cl416 hu
    let p3 := fun hu => cl285 hu a1
    let p4 := of_not_ne (fun hu => cl38 hu p2 p3)
    let p5 := fun hu => cl268 hu p4
    let p6 := fun hu => cl430 hu p1 p5
    let p7 := fun hu => cl414 hu
    let p8 := of_not_ne (fun hu => cl440 hu a0 a1)
    let p9 := fun hu => cl402 hu p8
    let p10 := of_not_ne (fun hu => cl134 p7 hu p9)
    let p11 := fun hu => cl323 hu p10
    let p12 := fun hu => cl437 hu a0 a1
    let p13 := fun hu => cl425 hu
    let p14 := fun hu => cl408 hu a1
    let p15 := of_not_ne (fun hu => cl150 hu p13 p14)
    let p16 := fun hu => cl373 hu p15
    let p17 := fun hu => cl438 hu p11 p12 p16
    let p18 := fun hu => cl225 hu a0
    let p19 := fun hu => cl405 hu a1
    let p20 := fun hu => cl441 hu p17 p11 p12 p18 p19
    let p21 := fun hu => cl345 hu p8
    let p22 := of_not_ne (fun hu => cl66 p20 hu p21)
    let p23 := fun hu => cl341 p22 hu
    let p24 := of_not_ne (fun hu => cl439 p22 hu a0 a1)
    let p25 := fun hu => cl355 p24 hu
    let p26 := fun hu => cl424 hu
    let p27 := of_not_ne (fun hu => cl142 p25 p26 hu)
    let p28 := fun hu => cl384 hu p27
    let p29 := of_not_ne (fun hu => cl102 hu p23 p28)
    let p30 := fun hu => cl292 hu p29
    let p31 := fun hu => cl300 hu p8
    let p32 := of_not_ne (fun hu => cl46 p30 hu p31)
    let p33 := fun hu => cl296 p32 hu
    let p34 := fun hu => cl379 p29 hu
    let p35 := fun hu => cl421 hu
    let p36 := of_not_ne (fun hu => cl110 p34 p35 hu)
    let p37 := fun hu => cl387 p36 hu
    cl118 p6 p33 p37
  have cl443 : col 30 ≠ 2 → col 3 ≠ 1 → col 29 ≠ 2 → col 11 ≠ 0 → col 25 ≠ 2 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl430 hu a0 a5
    let p1 := of_not_ne (fun hu => cl118 p0 hu a2)
    let p2 := fun hu => cl296 hu p1
    let p3 := of_not_ne (fun hu => cl46 a3 p2 hu)
    let p4 := fun hu => cl300 p3 hu
    let p5 := of_not_ne (fun hu => cl432 p1 hu a0 p4)
    let p6 := of_not_ne (fun hu => cl434 p5 hu)
    let p7 := fun hu => cl392 p1 hu
    let p8 := of_not_ne (fun hu => cl122 hu p7 a0)
    let p9 := fun hu => cl211 hu p8
    let p10 := of_not_ne (fun hu => cl14 p9 a1 hu)
    cl195 p6 p10
  have cl444 : col 3 ≠ 1 → col 29 ≠ 2 → col 11 ≠ 0 → col 25 ≠ 2 → col 40 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl416 hu
    let p1 := fun hu => cl285 hu a4
    let p2 := of_not_ne (fun hu => cl38 hu p0 p1)
    let p3 := fun hu => cl268 hu p2
    let p4 := of_not_ne (fun hu => cl443 hu a0 a1 a2 a3 p3)
    let p5 := fun hu => cl213 hu p4
    let p6 := of_not_ne (fun hu => cl14 hu a0 p5)
    let p7 := fun hu => cl214 p6 hu
    let p8 := fun hu => cl276 hu p4
    let p9 := of_not_ne (fun hu => cl30 p3 hu p8)
    let p10 := fun hu => cl278 p9 hu
    let p11 := fun hu => cl399 hu a4
    cl130 p7 p10 p11
  have cl445 : col 19 = 0 → col 25 ≠ 1 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl415 hu
    let p2 := fun hu => cl426 hu
    let p3 := fun hu => cl442 hu a2
    let p4 := of_not_ne (fun hu => cl158 hu p2 p3)
    let p5 := fun hu => cl223 hu p4
    let p6 := fun hu => cl355 a0 hu
    let p7 := fun hu => cl424 hu
    let p8 := of_not_ne (fun hu => cl142 p6 p7 hu)
    let p9 := fun hu => cl384 hu p8
    let p10 := of_not_ne (fun hu => cl102 hu a1 p9)
    let p11 := fun hu => cl379 p10 hu
    let p12 := fun hu => cl421 hu
    let p13 := of_not_ne (fun hu => cl110 p11 p12 hu)
    let p14 := fun hu => cl387 p13 hu
    let p15 := fun hu => cl292 hu p10
    let p16 := of_not_ne (fun hu => cl444 hu p14 p15 p9 a2)
    let p17 := fun hu => cl209 p16 hu
    let p18 := of_not_ne (fun hu => cl18 p5 p17 hu)
    let p19 := fun hu => cl219 p18 hu
    let p20 := of_not_ne (fun hu => cl34 hu p1 p19)
    let p21 := fun hu => cl280 p20 hu
    let p22 := fun hu => cl215 p16 hu
    let p23 := fun hu => cl399 hu a2
    let p24 := of_not_ne (fun hu => cl130 hu p22 p23)
    let p25 := fun hu => cl358 hu p24
    let p26 := fun hu => cl222 p18 hu
    let p27 := of_not_ne (fun hu => cl82 p25 hu p26)
    let p28 := fun hu => cl347 hu p27
    let p29 := of_not_ne (fun hu => cl70 p21 p28 hu)
    let p30 := fun hu => cl288 hu p29
    let p31 := of_not_ne (fun hu => cl42 hu p0 p30)
    let p32 := fun hu => cl166 hu p31
    let p33 := fun hu => cl362 p27 hu
    let p34 := fun hu => cl405 hu a2
    let p35 := of_not_ne (fun hu => cl146 hu p33 p34)
    let p36 := fun hu => cl328 hu p35
    let p37 := fun hu => cl327 hu p29
    let p38 := of_not_ne (fun hu => cl58 p36 hu p37)
    let p39 := fun hu => cl170 hu p38
    let p40 := fun hu => cl352 a0 hu
    let p41 := fun hu => cl420 hu
    let p42 := of_not_ne (fun hu => cl106 p40 p41 hu)
    let p43 := fun hu => cl180 hu p42
    cl2 p32 p39 p43
  have cl446 : col 3 = 1 → col 30 ≠ 2 → col 21 ≠ 1 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl212 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu p0 a1)
    let p2 := fun hu => cl364 hu p1
    let p3 := fun hu => cl194 hu a0
    let p4 := of_not_ne (fun hu => cl10 a3 p3 hu)
    let p5 := fun hu => cl201 p4 hu
    cl86 p2 a2 p5
  have cl447 : col 36 = 1 → col 0 ≠ 0 → col 23 ≠ 2 → col 13 ≠ 1 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl371 hu a0
    let p1 := of_not_ne (fun hu => cl98 a4 p0 hu)
    let p2 := fun hu => cl378 p1 hu
    let p3 := fun hu => cl438 hu a3 p2 a4
    let p4 := of_not_ne (fun hu => cl94 p3 hu a2)
    let p5 := fun hu => cl368 p4 hu
    let p6 := of_not_ne (fun hu => cl154 hu p5 p2)
    let p7 := fun hu => cl331 hu p6
    let p8 := fun hu => cl329 hu a0
    let p9 := fun hu => cl176 hu p4
    let p10 := of_not_ne (fun hu => cl2 a1 p9 hu)
    let p11 := fun hu => cl171 p10 hu
    cl58 p7 p8 p11
  have cl448 : col 17 = 2 → col 3 ≠ 1 → col 20 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl429 a0 a2 hu)
    let p1 := fun hu => cl210 hu p0
    let p2 := of_not_ne (fun hu => cl14 hu a1 p1)
    let p3 := fun hu => cl348 a0 hu
    let p4 := of_not_ne (fun hu => cl82 a2 hu p3)
    let p5 := fun hu => cl359 p4 hu
    let p6 := of_not_ne (fun hu => cl130 hu p5 a3)
    cl214 p2 p6
  have cl449 : col 0 = 1 → col 14 ≠ 0 → col 23 ≠ 2 → col 13 ≠ 1 → col 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl176 a0 hu
    let p1 := of_not_ne (fun hu => cl94 hu p0 a2)
    let p2 := fun hu => cl170 a0 hu
    let p3 := of_not_ne (fun hu => cl58 a1 p2 hu)
    let p4 := fun hu => cl333 p3 hu
    cl438 p1 a3 p4 a4
  have cl450 : col 21 = 1 → col 11 ≠ 2 → col 34 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl290 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu p0 a1)
    let p2 := fun hu => cl298 p1 hu
    let p3 := fun hu => cl413 hu
    let p4 := fun hu => cl188 hu a0
    let p5 := of_not_ne (fun hu => cl6 p3 p4 hu)
    let p6 := fun hu => cl192 p5 hu
    cl138 p2 a2 p6
  have cl451 : col 16 = 1 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl424 hu
    let p1 := fun hu => cl341 a0 hu
    let p2 := fun hu => cl445 hu p1 a1
    let p3 := fun hu => cl338 a0 hu
    let p4 := of_not_ne (fun hu => cl78 p2 p3 hu)
    let p5 := fun hu => cl357 p4 hu
    let p6 := of_not_ne (fun hu => cl142 hu p0 p5)
    let p7 := fun hu => cl382 hu p6
    let p8 := of_not_ne (fun hu => cl102 p7 p1 hu)
    let p9 := fun hu => cl294 hu p8
    let p10 := fun hu => cl344 a0 hu
    let p11 := fun hu => cl450 hu p9 p10
    let p12 := fun hu => cl426 hu
    let p13 := fun hu => cl442 hu a1
    let p14 := of_not_ne (fun hu => cl158 hu p12 p13)
    let p15 := fun hu => cl205 hu p14
    let p16 := fun hu => cl417 hu
    let p17 := fun hu => cl420 hu
    let p18 := fun hu => cl354 p4 hu
    let p19 := of_not_ne (fun hu => cl106 hu p17 p18)
    let p20 := fun hu => cl178 hu p19
    let p21 := fun hu => cl351 p4 hu
    let p22 := fun hu => cl314 hu a0
    let p23 := fun hu => cl425 hu
    let p24 := fun hu => cl408 hu a1
    let p25 := of_not_ne (fun hu => cl150 hu p23 p24)
    let p26 := fun hu => cl373 hu p25
    let p27 := fun hu => cl447 hu p20 p21 p22 p26
    let p28 := fun hu => cl405 hu a1
    let p29 := of_not_ne (fun hu => cl146 hu p27 p28)
    let p30 := fun hu => cl328 hu p29
    let p31 := fun hu => cl449 hu p30 p21 p22 p26
    let p32 := of_not_ne (fun hu => cl2 p20 p31 hu)
    let p33 := fun hu => cl168 p32 hu
    let p34 := of_not_ne (fun hu => cl42 hu p16 p33)
    let p35 := fun hu => cl286 p34 hu
    let p36 := fun hu => cl171 p32 hu
    let p37 := of_not_ne (fun hu => cl58 p30 hu p36)
    let p38 := fun hu => cl326 p37 hu
    let p39 := of_not_ne (fun hu => cl70 p35 p38 hu)
    let p40 := fun hu => cl361 hu p29
    let p41 := fun hu => cl399 hu a1
    let p42 := of_not_ne (fun hu => cl448 p39 hu p40 p41)
    let p43 := fun hu => cl194 hu p42
    let p44 := of_not_ne (fun hu => cl10 p15 p43 hu)
    let p45 := fun hu => cl201 p44 hu
    let p46 := of_not_ne (fun hu => cl86 hu p11 p45)
    let p47 := fun hu => cl289 hu p46
    let p48 := fun hu => cl421 hu
    let p49 := fun hu => cl381 p8 hu
    let p50 := of_not_ne (fun hu => cl110 hu p48 p49)
    let p51 := fun hu => cl385 p50 hu
    let p52 := of_not_ne (fun hu => cl446 p42 hu p11 p15)
    let p53 := fun hu => cl393 hu p52
    let p54 := of_not_ne (fun hu => cl118 p51 hu p53)
    let p55 := fun hu => cl296 hu p54
    cl46 p47 p55 p9
  have cl452 : col 16 = 2 → col 19 ≠ 0 → col 23 ≠ 2 → col 38 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl339 a0 hu
    let p1 := of_not_ne (fun hu => cl78 a1 hu p0)
    let p2 := fun hu => cl350 p1 hu
    let p3 := of_not_ne (fun hu => cl94 hu p2 a2)
    let p4 := fun hu => cl319 hu p3
    let p5 := fun hu => cl315 hu a0
    let p6 := of_not_ne (fun hu => cl54 p4 hu p5)
    let p7 := fun hu => cl302 hu p6
    let p8 := fun hu => cl367 p3 hu
    let p9 := of_not_ne (fun hu => cl154 p8 a3 hu)
    let p10 := fun hu => cl312 hu p9
    let p11 := of_not_ne (fun hu => cl50 hu p7 p10)
    let p12 := fun hu => cl307 p11 hu
    let p13 := fun hu => cl423 hu
    let p14 := fun hu => cl414 hu
    let p15 := fun hu => cl323 p6 hu
    let p16 := of_not_ne (fun hu => cl134 p14 p15 hu)
    let p17 := fun hu => cl396 hu p16
    cl126 p12 p13 p17
  have cl453 : col 13 = 1 → col 23 ≠ 2 → col 38 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl414 hu
    let p2 := fun hu => cl323 a0 hu
    let p3 := of_not_ne (fun hu => cl134 p1 p2 hu)
    let p4 := fun hu => cl396 hu p3
    let p5 := of_not_ne (fun hu => cl126 hu p0 p4)
    let p6 := fun hu => cl307 hu p5
    let p7 := fun hu => cl302 hu a0
    let p8 := fun hu => cl320 a0 hu
    let p9 := of_not_ne (fun hu => cl94 hu p8 a1)
    let p10 := fun hu => cl367 p9 hu
    let p11 := of_not_ne (fun hu => cl154 p10 a2 hu)
    let p12 := fun hu => cl312 hu p11
    cl50 p6 p7 p12
  have cl454 : col 11 = 1 → col 29 ≠ 2 → col 25 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl296 a0 hu
    let p1 := of_not_ne (fun hu => cl118 hu p0 a1)
    let p2 := fun hu => cl385 hu p1
    let p3 := fun hu => cl421 hu
    let p4 := fun hu => cl293 a0 hu
    let p5 := of_not_ne (fun hu => cl102 a2 p4 hu)
    let p6 := fun hu => cl381 p5 hu
    cl110 p2 p3 p6
  have cl455 : col 3 = 1 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl451 hu a1
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl417 hu
    let p3 := fun hu => cl415 hu
    let p4 := fun hu => cl426 hu
    let p5 := fun hu => cl442 hu a1
    let p6 := of_not_ne (fun hu => cl158 hu p4 p5)
    let p7 := fun hu => cl223 hu p6
    let p8 := fun hu => cl209 a0 hu
    let p9 := of_not_ne (fun hu => cl18 p7 p8 hu)
    let p10 := fun hu => cl219 p9 hu
    let p11 := of_not_ne (fun hu => cl34 hu p3 p10)
    let p12 := fun hu => cl280 p11 hu
    let p13 := fun hu => cl215 a0 hu
    let p14 := fun hu => cl399 hu a1
    let p15 := of_not_ne (fun hu => cl130 hu p13 p14)
    let p16 := fun hu => cl358 hu p15
    let p17 := fun hu => cl222 p9 hu
    let p18 := of_not_ne (fun hu => cl82 p16 hu p17)
    let p19 := fun hu => cl347 hu p18
    let p20 := of_not_ne (fun hu => cl70 p12 p19 hu)
    let p21 := fun hu => cl288 hu p20
    let p22 := of_not_ne (fun hu => cl42 hu p2 p21)
    let p23 := fun hu => cl166 hu p22
    let p24 := fun hu => cl362 p18 hu
    let p25 := fun hu => cl405 hu a1
    let p26 := of_not_ne (fun hu => cl146 hu p24 p25)
    let p27 := fun hu => cl328 hu p26
    let p28 := fun hu => cl327 hu p20
    let p29 := of_not_ne (fun hu => cl58 p27 hu p28)
    let p30 := fun hu => cl170 hu p29
    let p31 := of_not_ne (fun hu => cl2 p23 p30 hu)
    let p32 := fun hu => cl180 p31 hu
    let p33 := of_not_ne (fun hu => cl106 hu p1 p32)
    let p34 := fun hu => cl352 hu p33
    let p35 := fun hu => cl177 p31 hu
    let p36 := fun hu => cl332 p29 hu
    let p37 := fun hu => cl452 hu p34 p35 p36
    let p38 := of_not_ne (fun hu => cl66 hu p0 p37)
    let p39 := fun hu => cl343 p38 hu
    let p40 := fun hu => cl414 hu
    let p41 := fun hu => cl313 hu p38
    let p42 := fun hu => cl453 hu p35 p36
    let p43 := of_not_ne (fun hu => cl54 p41 p42 hu)
    let p44 := fun hu => cl324 p43 hu
    let p45 := of_not_ne (fun hu => cl134 p40 hu p44)
    let p46 := fun hu => cl401 p45 hu
    let p47 := of_not_ne (fun hu => cl138 p39 p46 hu)
    let p48 := fun hu => cl300 hu p47
    let p49 := fun hu => cl450 hu p48 p46
    let p50 := fun hu => cl205 hu p6
    let p51 := fun hu => cl194 hu a0
    let p52 := of_not_ne (fun hu => cl10 p50 p51 hu)
    let p53 := fun hu => cl201 p52 hu
    let p54 := of_not_ne (fun hu => cl86 hu p49 p53)
    let p55 := fun hu => cl289 hu p54
    let p56 := of_not_ne (fun hu => cl46 p55 hu p48)
    let p57 := of_not_ne (fun hu => cl446 a0 hu p49 p50)
    let p58 := fun hu => cl393 hu p57
    let p59 := fun hu => cl340 p38 hu
    cl454 p56 p58 p59
  have cl456 : col 30 = 2 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl416 hu
    let p1 := fun hu => cl285 hu a1
    let p2 := of_not_ne (fun hu => cl38 hu p0 p1)
    let p3 := fun hu => cl268 hu p2
    let p4 := fun hu => cl276 hu a0
    let p5 := of_not_ne (fun hu => cl30 p3 hu p4)
    let p6 := fun hu => cl455 hu a1
    let p7 := fun hu => cl213 hu a0
    let p8 := of_not_ne (fun hu => cl14 hu p6 p7)
    let p9 := fun hu => cl214 p8 hu
    let p10 := fun hu => cl399 hu a1
    let p11 := of_not_ne (fun hu => cl130 p9 hu p10)
    cl278 p5 p11
  have cl457 : col 21 = 2 → col 16 = 0 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl426 hu
    let p2 := fun hu => cl442 hu a2
    let p3 := of_not_ne (fun hu => cl158 hu p1 p2)
    let p4 := fun hu => cl205 hu p3
    let p5 := fun hu => cl201 hu a0
    let p6 := of_not_ne (fun hu => cl10 p4 hu p5)
    let p7 := fun hu => cl203 p6 hu
    let p8 := fun hu => cl313 hu a1
    let p9 := fun hu => cl414 hu
    let p10 := fun hu => cl343 a1 hu
    let p11 := fun hu => cl413 hu
    let p12 := fun hu => cl189 hu a0
    let p13 := of_not_ne (fun hu => cl6 p11 hu p12)
    let p14 := fun hu => cl191 p13 hu
    let p15 := of_not_ne (fun hu => cl138 p10 p14 hu)
    let p16 := fun hu => cl402 hu p15
    let p17 := of_not_ne (fun hu => cl134 p9 hu p16)
    let p18 := fun hu => cl323 hu p17
    let p19 := of_not_ne (fun hu => cl54 p8 p18 hu)
    let p20 := fun hu => cl318 p19 hu
    let p21 := of_not_ne (fun hu => cl90 hu p7 p20)
    let p22 := fun hu => cl172 hu p21
    let p23 := fun hu => cl321 p19 hu
    let p24 := fun hu => cl425 hu
    let p25 := fun hu => cl408 hu a2
    let p26 := of_not_ne (fun hu => cl150 hu p24 p25)
    let p27 := fun hu => cl373 hu p26
    let p28 := fun hu => cl447 hu p22 p23 p18 p27
    let p29 := fun hu => cl405 hu a2
    let p30 := of_not_ne (fun hu => cl146 hu p28 p29)
    let p31 := fun hu => cl328 hu p30
    let p32 := fun hu => cl449 hu p31 p23 p18 p27
    let p33 := of_not_ne (fun hu => cl2 p22 p32 hu)
    let p34 := fun hu => cl168 p33 hu
    let p35 := of_not_ne (fun hu => cl42 hu p0 p34)
    let p36 := fun hu => cl286 p35 hu
    let p37 := fun hu => cl171 p33 hu
    let p38 := of_not_ne (fun hu => cl58 p31 hu p37)
    let p39 := fun hu => cl326 p38 hu
    let p40 := fun hu => cl455 hu a2
    let p41 := fun hu => cl361 hu p30
    let p42 := fun hu => cl399 hu a2
    let p43 := fun hu => cl448 hu p40 p41 p42
    cl70 p36 p39 p43
  have cl458 : col 0 = 0 → col 23 ≠ 2 → col 19 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl175 a0 hu
    let p1 := of_not_ne (fun hu => cl94 p0 hu a1)
    let p2 := fun hu => cl350 hu p1
    let p3 := fun hu => cl178 a0 hu
    let p4 := fun hu => cl420 hu
    let p5 := of_not_ne (fun hu => cl106 p3 p4 hu)
    let p6 := fun hu => cl354 hu p5
    cl78 a2 p2 p6
  have cl459 : col 13 ≠ 1 → col 16 = 0 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl313 hu a1
    let p2 := of_not_ne (fun hu => cl54 p1 a0 hu)
    let p3 := fun hu => cl321 p2 hu
    let p4 := fun hu => cl337 a1 hu
    let p5 := fun hu => cl458 hu p3 p4
    let p6 := fun hu => cl425 hu
    let p7 := fun hu => cl408 hu a2
    let p8 := of_not_ne (fun hu => cl150 hu p6 p7)
    let p9 := fun hu => cl373 hu p8
    let p10 := fun hu => cl447 hu p5 p3 a0 p9
    let p11 := fun hu => cl405 hu a2
    let p12 := of_not_ne (fun hu => cl146 hu p10 p11)
    let p13 := fun hu => cl328 hu p12
    let p14 := fun hu => cl449 hu p13 p3 a0 p9
    let p15 := of_not_ne (fun hu => cl2 p5 p14 hu)
    let p16 := fun hu => cl168 p15 hu
    let p17 := of_not_ne (fun hu => cl42 hu p0 p16)
    let p18 := fun hu => cl286 p17 hu
    let p19 := fun hu => cl171 p15 hu
    let p20 := of_not_ne (fun hu => cl58 p13 hu p19)
    let p21 := fun hu => cl326 p20 hu
    let p22 := fun hu => cl455 hu a2
    let p23 := fun hu => cl361 hu p12
    let p24 := fun hu => cl399 hu a2
    let p25 := fun hu => cl448 hu p22 p23 p24
    cl70 p18 p21 p25
  have cl460 : col 21 ≠ 1 → col 16 = 0 → col 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl457 hu a1 a2
    let p1 := of_not_ne (fun hu => cl86 hu a0 p0)
    let p2 := fun hu => cl289 hu p1
    let p3 := fun hu => cl343 a1 hu
    let p4 := fun hu => cl414 hu
    let p5 := of_not_ne (fun hu => cl459 hu a1 a2)
    let p6 := fun hu => cl323 p5 hu
    let p7 := of_not_ne (fun hu => cl134 p4 p6 hu)
    let p8 := fun hu => cl402 p7 hu
    let p9 := of_not_ne (fun hu => cl138 p3 hu p8)
    let p10 := fun hu => cl299 hu p9
    let p11 := fun hu => cl456 hu a2
    let p12 := fun hu => cl416 hu
    let p13 := fun hu => cl285 hu a2
    let p14 := of_not_ne (fun hu => cl38 hu p12 p13)
    let p15 := fun hu => cl268 hu p14
    let p16 := fun hu => cl430 hu p11 p15
    let p17 := of_not_ne (fun hu => cl433 a0 p16 p11 p8 hu)
    let p18 := fun hu => cl294 hu p17
    cl46 p2 p10 p18
  have cl461 : col 21 = 1 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl365 a0 hu
    let p1 := fun hu => cl456 hu a1
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl211 hu p2
    let p4 := fun hu => cl455 hu a1
    let p5 := of_not_ne (fun hu => cl434 a0 hu)
    let p6 := fun hu => cl195 p5 hu
    cl14 p3 p4 p6
  have cl462 : col 40 = 2 → False := fun a0 =>
    let p0 := fun hu => cl461 hu a0
    let p1 := fun hu => cl456 hu a0
    let p2 := fun hu => cl416 hu
    let p3 := fun hu => cl285 hu a0
    let p4 := of_not_ne (fun hu => cl38 hu p2 p3)
    let p5 := fun hu => cl268 hu p4
    let p6 := fun hu => cl430 hu p1 p5
    let p7 := fun hu => cl460 p0 hu a0
    let p8 := fun hu => cl451 hu a0
    let p9 := of_not_ne (fun hu => cl66 p7 p8 hu)
    let p10 := fun hu => cl345 p9 hu
    let p11 := fun hu => cl342 p9 hu
    cl433 p0 p6 p1 p10 p11
  have cl463 : col 7 = 2 → col 32 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl416 hu
    let p1 := fun hu => cl270 a0 hu
    let p2 := of_not_ne (fun hu => cl38 hu p0 p1)
    let p3 := fun hu => cl283 p2 hu
    let p4 := fun hu => cl279 a0 hu
    let p5 := of_not_ne (fun hu => cl130 a1 hu p4)
    let p6 := fun hu => cl398 p5 hu
    let p7 := fun hu => cl462 hu
    cl162 p3 p6 p7
  have cl464 : col 0 = 2 → col 19 ≠ 2 → col 24 ≠ 2 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl414 hu
    let p2 := fun hu => cl420 hu
    let p3 := fun hu => cl180 a0 hu
    let p4 := of_not_ne (fun hu => cl106 hu p2 p3)
    let p5 := fun hu => cl352 hu p4
    let p6 := of_not_ne (fun hu => cl78 p5 hu a1)
    let p7 := fun hu => cl350 p6 hu
    let p8 := fun hu => cl177 a0 hu
    let p9 := of_not_ne (fun hu => cl94 hu p7 p8)
    let p10 := fun hu => cl319 hu p9
    let p11 := fun hu => cl338 hu p6
    let p12 := of_not_ne (fun hu => cl66 a3 p11 hu)
    let p13 := fun hu => cl315 hu p12
    let p14 := of_not_ne (fun hu => cl54 p10 hu p13)
    let p15 := fun hu => cl323 p14 hu
    let p16 := of_not_ne (fun hu => cl134 p1 p15 hu)
    let p17 := fun hu => cl396 hu p16
    let p18 := of_not_ne (fun hu => cl126 hu p0 p17)
    let p19 := fun hu => cl307 hu p18
    let p20 := fun hu => cl302 hu p14
    let p21 := of_not_ne (fun hu => cl452 p12 p5 p8 hu)
    let p22 := fun hu => cl377 hu p21
    let p23 := of_not_ne (fun hu => cl98 hu p22 a2)
    let p24 := fun hu => cl334 hu p23
    let p25 := fun hu => cl418 hu
    let p26 := of_not_ne (fun hu => cl62 p24 p25 hu)
    let p27 := fun hu => cl306 hu p26
    cl50 p19 p20 p27
  have cl465 : col 19 ≠ 0 → col 13 ≠ 2 → col 23 ≠ 2 → col 19 ≠ 2 → col 24 ≠ 2 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl414 hu
    let p2 := of_not_ne (fun hu => cl78 a0 hu a3)
    let p3 := fun hu => cl350 p2 hu
    let p4 := of_not_ne (fun hu => cl94 hu p3 a2)
    let p5 := fun hu => cl319 hu p4
    let p6 := of_not_ne (fun hu => cl54 p5 hu a1)
    let p7 := fun hu => cl323 p6 hu
    let p8 := of_not_ne (fun hu => cl134 p1 p7 hu)
    let p9 := fun hu => cl396 hu p8
    let p10 := of_not_ne (fun hu => cl126 hu p0 p9)
    let p11 := fun hu => cl307 hu p10
    let p12 := fun hu => cl302 hu p6
    let p13 := fun hu => cl338 hu p2
    let p14 := of_not_ne (fun hu => cl66 a5 p13 hu)
    let p15 := of_not_ne (fun hu => cl452 p14 a0 a2 hu)
    let p16 := fun hu => cl377 hu p15
    let p17 := of_not_ne (fun hu => cl98 hu p16 a4)
    let p18 := fun hu => cl334 hu p17
    let p19 := fun hu => cl418 hu
    let p20 := of_not_ne (fun hu => cl62 p18 p19 hu)
    let p21 := fun hu => cl306 hu p20
    cl50 p11 p12 p21
  have cl466 : col 14 = 1 → col 17 ≠ 2 → col 32 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl326 a0 hu
    let p1 := of_not_ne (fun hu => cl70 hu p0 a1)
    let p2 := fun hu => cl346 p1 hu
    let p3 := fun hu => cl359 hu a2
    let p4 := of_not_ne (fun hu => cl82 p2 p3 hu)
    let p5 := fun hu => cl398 a2 hu
    let p6 := fun hu => cl462 hu
    let p7 := of_not_ne (fun hu => cl162 hu p5 p6)
    let p8 := fun hu => cl403 hu p7
    let p9 := fun hu => cl329 a0 hu
    let p10 := of_not_ne (fun hu => cl146 p8 p9 hu)
    cl363 p4 p10
  have cl467 : col 23 = 1 → col 0 ≠ 2 → col 32 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl368 a0 hu
    let p1 := fun hu => cl176 hu a0
    let p2 := of_not_ne (fun hu => cl2 hu p1 a1)
    let p3 := fun hu => cl169 p2 hu
    let p4 := fun hu => cl166 p2 hu
    let p5 := fun hu => cl417 hu
    let p6 := of_not_ne (fun hu => cl42 p4 p5 hu)
    let p7 := fun hu => cl288 p6 hu
    let p8 := fun hu => cl466 hu p7 a2
    let p9 := of_not_ne (fun hu => cl58 p3 p8 hu)
    let p10 := fun hu => cl333 p9 hu
    let p11 := of_not_ne (fun hu => cl154 hu p0 p10)
    let p12 := fun hu => cl376 hu p11
    let p13 := fun hu => cl398 a2 hu
    let p14 := fun hu => cl462 hu
    let p15 := of_not_ne (fun hu => cl162 hu p13 p14)
    let p16 := fun hu => cl403 hu p15
    let p17 := fun hu => cl330 p9 hu
    let p18 := of_not_ne (fun hu => cl146 p16 hu p17)
    let p19 := fun hu => cl371 hu p18
    let p20 := fun hu => cl406 hu p15
    let p21 := fun hu => cl425 hu
    let p22 := of_not_ne (fun hu => cl150 p20 p21 hu)
    let p23 := fun hu => cl375 hu p22
    cl98 p12 p19 p23
  have cl468 : col 23 ≠ 2 → col 23 ≠ 1 → col 19 ≠ 2 → col 24 ≠ 2 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl94 hu a1 a0)
    let p1 := fun hu => cl349 hu p0
    let p2 := of_not_ne (fun hu => cl78 p1 hu a2)
    let p3 := fun hu => cl338 hu p2
    let p4 := of_not_ne (fun hu => cl465 p1 hu a0 a2 a3 a4)
    let p5 := fun hu => cl315 p4 hu
    cl66 a4 p3 p5
  have cl469 : col 12 = 0 → col 13 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl301 a0 hu
    let p2 := of_not_ne (fun hu => cl54 p1 hu a1)
    let p3 := fun hu => cl323 p2 hu
    let p4 := fun hu => cl307 a0 hu
    let p5 := fun hu => cl423 hu
    let p6 := of_not_ne (fun hu => cl126 p4 p5 hu)
    let p7 := fun hu => cl396 p6 hu
    cl134 p0 p3 p7
  have cl470 : col 24 = 1 → col 14 ≠ 1 → col 38 ≠ 2 → col 36 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl377 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu p0 a2)
    let p2 := fun hu => cl331 hu p1
    let p3 := fun hu => cl371 a0 hu
    let p4 := of_not_ne (fun hu => cl146 a3 p3 hu)
    let p5 := fun hu => cl330 hu p4
    cl58 p2 a1 p5
  have cl471 : col 24 = 0 → col 23 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl321 hu a1
    let p1 := fun hu => cl469 hu p0
    let p2 := fun hu => cl376 a0 hu
    let p3 := fun hu => cl369 a1 hu
    let p4 := of_not_ne (fun hu => cl154 p2 hu p3)
    let p5 := fun hu => cl311 hu p4
    let p6 := fun hu => cl334 hu a0
    let p7 := fun hu => cl418 hu
    let p8 := of_not_ne (fun hu => cl62 p6 p7 hu)
    let p9 := fun hu => cl306 hu p8
    cl50 p1 p5 p9
  have cl472 : col 19 ≠ 2 → col 32 = 1 → col 16 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl398 a1 hu
    let p1 := fun hu => cl462 hu
    let p2 := of_not_ne (fun hu => cl162 hu p0 p1)
    let p3 := fun hu => cl406 hu p2
    let p4 := fun hu => cl425 hu
    let p5 := of_not_ne (fun hu => cl150 p3 p4 hu)
    let p6 := fun hu => cl375 hu p5
    let p7 := fun hu => cl464 hu a0 p6 a2
    let p8 := fun hu => cl467 hu p7 a1
    let p9 := of_not_ne (fun hu => cl468 hu p8 a0 p6 a2)
    let p10 := fun hu => cl471 hu p9
    let p11 := of_not_ne (fun hu => cl98 p10 hu p6)
    let p12 := fun hu => cl369 p9 hu
    let p13 := fun hu => cl403 hu p2
    let p14 := of_not_ne (fun hu => cl470 p11 hu p12 p13)
    let p15 := fun hu => cl170 hu p14
    let p16 := of_not_ne (fun hu => cl2 hu p15 p7)
    let p17 := fun hu => cl166 p16 hu
    let p18 := fun hu => cl417 hu
    let p19 := of_not_ne (fun hu => cl466 p14 hu a1)
    let p20 := fun hu => cl288 hu p19
    cl42 p17 p18 p20
  have cl473 : col 19 = 2 → col 25 ≠ 2 → col 16 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl424 hu
    let p1 := fun hu => cl357 a0 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl382 hu p2
    let p4 := fun hu => cl339 hu a0
    let p5 := of_not_ne (fun hu => cl66 a2 hu p4)
    let p6 := fun hu => cl341 p5 hu
    cl102 p3 p6 a1
  have cl474 : col 23 ≠ 2 → col 19 ≠ 0 → col 20 ≠ 2 → col 19 ≠ 2 → col 4 ≠ 0 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl425 hu
    let p1 := of_not_ne (fun hu => cl78 a1 hu a3)
    let p2 := fun hu => cl350 p1 hu
    let p3 := of_not_ne (fun hu => cl468 a0 p2 a3 hu a5)
    let p4 := fun hu => cl375 p3 hu
    let p5 := of_not_ne (fun hu => cl150 hu p0 p4)
    let p6 := fun hu => cl406 p5 hu
    let p7 := fun hu => cl462 hu
    let p8 := of_not_ne (fun hu => cl162 p6 hu p7)
    let p9 := fun hu => cl404 hu p8
    let p10 := fun hu => cl372 p3 hu
    let p11 := of_not_ne (fun hu => cl146 hu p9 p10)
    let p12 := fun hu => cl361 hu p11
    let p13 := of_not_ne (fun hu => cl82 p12 hu a2)
    let p14 := fun hu => cl347 hu p13
    let p15 := fun hu => cl328 hu p11
    let p16 := fun hu => cl338 hu p1
    let p17 := of_not_ne (fun hu => cl66 a5 p16 hu)
    let p18 := of_not_ne (fun hu => cl452 p17 a1 a0 hu)
    let p19 := fun hu => cl332 hu p18
    let p20 := of_not_ne (fun hu => cl58 p15 p19 hu)
    let p21 := fun hu => cl327 p20 hu
    let p22 := of_not_ne (fun hu => cl70 hu p14 p21)
    let p23 := fun hu => cl280 hu p22
    let p24 := fun hu => cl415 hu
    let p25 := fun hu => cl221 hu p13
    let p26 := of_not_ne (fun hu => cl18 a4 p25 hu)
    let p27 := fun hu => cl219 p26 hu
    cl34 p23 p24 p27
  have cl475 : col 36 = 0 → col 0 ≠ 2 → col 20 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl415 hu
    let p2 := fun hu => cl361 hu a0
    let p3 := of_not_ne (fun hu => cl82 p2 hu a2)
    let p4 := fun hu => cl221 hu p3
    let p5 := of_not_ne (fun hu => cl18 a3 p4 hu)
    let p6 := fun hu => cl219 p5 hu
    let p7 := of_not_ne (fun hu => cl34 hu p1 p6)
    let p8 := fun hu => cl280 p7 hu
    let p9 := fun hu => cl347 hu p3
    let p10 := of_not_ne (fun hu => cl70 p8 p9 hu)
    let p11 := fun hu => cl288 hu p10
    let p12 := of_not_ne (fun hu => cl42 hu p0 p11)
    let p13 := fun hu => cl166 hu p12
    let p14 := fun hu => cl328 hu a0
    let p15 := fun hu => cl327 hu p10
    let p16 := of_not_ne (fun hu => cl58 p14 hu p15)
    let p17 := fun hu => cl170 hu p16
    cl2 p13 p17 a1
  have cl476 : col 17 = 0 → col 20 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl346 a0 hu
    let p1 := of_not_ne (fun hu => cl82 p0 hu a1)
    let p2 := fun hu => cl221 hu p1
    let p3 := fun hu => cl280 hu a0
    let p4 := fun hu => cl415 hu
    let p5 := of_not_ne (fun hu => cl34 p3 p4 hu)
    let p6 := fun hu => cl219 hu p5
    cl18 a2 p2 p6
  have cl477 : col 24 = 2 → col 36 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl375 a0 hu
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := fun hu => cl406 p2 hu
    let p4 := fun hu => cl372 a0 hu
    let p5 := of_not_ne (fun hu => cl146 a1 hu p4)
    let p6 := fun hu => cl404 p5 hu
    let p7 := fun hu => cl462 hu
    cl162 p3 p6 p7
  have cl478 : col 24 = 0 → col 24 ≠ 2 → col 14 ≠ 1 → col 19 ≠ 2 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl471 a0 hu
    let p1 := of_not_ne (fun hu => cl468 p0 hu a3 a1 a4)
    let p2 := fun hu => cl176 hu p1
    let p3 := fun hu => cl464 hu a3 a1 a4
    let p4 := of_not_ne (fun hu => cl2 hu p2 p3)
    let p5 := fun hu => cl169 p4 hu
    let p6 := fun hu => cl376 a0 hu
    let p7 := fun hu => cl368 p1 hu
    let p8 := of_not_ne (fun hu => cl154 p6 p7 hu)
    let p9 := fun hu => cl333 hu p8
    cl58 p5 a2 p9
  have cl479 : col 17 = 1 → col 20 ≠ 2 → col 19 ≠ 2 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl326 hu a0
    let p1 := fun hu => cl347 a0 hu
    let p2 := of_not_ne (fun hu => cl82 hu p1 a1)
    let p3 := fun hu => cl361 p2 hu
    let p4 := fun hu => cl477 hu p3
    let p5 := fun hu => cl478 hu p4 p0 a2 a3
    let p6 := of_not_ne (fun hu => cl98 p5 hu p4)
    let p7 := fun hu => cl371 p6 hu
    let p8 := of_not_ne (fun hu => cl146 p3 p7 hu)
    let p9 := fun hu => cl330 hu p8
    let p10 := of_not_ne (fun hu => cl58 hu p0 p9)
    let p11 := fun hu => cl169 hu p10
    let p12 := of_not_ne (fun hu => cl470 p6 p0 hu p3)
    let p13 := fun hu => cl369 hu p12
    let p14 := of_not_ne (fun hu => cl468 p13 hu a2 p4 a3)
    let p15 := fun hu => cl176 hu p14
    let p16 := fun hu => cl464 hu a2 p4 a3
    cl2 p11 p15 p16
  have cl480 : col 36 ≠ 0 → col 0 ≠ 0 → col 19 ≠ 2 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl477 hu a0
    let p1 := fun hu => cl464 hu a2 p0 a3
    let p2 := of_not_ne (fun hu => cl2 a1 hu p1)
    let p3 := fun hu => cl176 p2 hu
    let p4 := of_not_ne (fun hu => cl468 hu p3 a2 p0 a3)
    let p5 := fun hu => cl471 hu p4
    let p6 := of_not_ne (fun hu => cl98 p5 hu p0)
    let p7 := fun hu => cl170 p2 hu
    let p8 := fun hu => cl369 p4 hu
    cl470 p6 p7 p8 a0
  have cl481 : col 3 = 0 → col 30 ≠ 2 → col 16 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl214 a0 hu
    let p2 := fun hu => cl211 a0 hu
    let p3 := of_not_ne (fun hu => cl122 p2 hu a1)
    let p4 := fun hu => cl392 hu p3
    let p5 := fun hu => cl275 hu p3
    let p6 := fun hu => cl463 hu p1
    let p7 := of_not_ne (fun hu => cl30 hu p5 p6)
    let p8 := fun hu => cl271 p7 hu
    let p9 := fun hu => cl422 hu
    let p10 := of_not_ne (fun hu => cl114 p8 p9 hu)
    let p11 := fun hu => cl390 p10 hu
    let p12 := of_not_ne (fun hu => cl118 hu p4 p11)
    let p13 := fun hu => cl385 hu p12
    let p14 := fun hu => cl421 hu
    let p15 := of_not_ne (fun hu => cl110 p13 p14 hu)
    let p16 := fun hu => cl381 hu p15
    let p17 := fun hu => cl473 hu p16 a2
    let p18 := fun hu => cl472 p17 hu a2
    let p19 := of_not_ne (fun hu => cl130 p1 p18 hu)
    let p20 := fun hu => cl360 hu p19
    let p21 := fun hu => cl208 a0 hu
    let p22 := fun hu => cl476 hu p20 p21
    let p23 := fun hu => cl479 hu p20 p17 a2
    let p24 := of_not_ne (fun hu => cl70 p22 p23 hu)
    let p25 := fun hu => cl288 hu p24
    let p26 := of_not_ne (fun hu => cl42 hu p0 p25)
    let p27 := fun hu => cl166 hu p26
    let p28 := of_not_ne (fun hu => cl480 hu p27 p17 a2)
    let p29 := of_not_ne (fun hu => cl475 p28 hu p20 p21)
    let p30 := fun hu => cl177 p29 hu
    let p31 := of_not_ne (fun hu => cl474 p30 hu p20 p17 p21 a2)
    let p32 := fun hu => cl420 hu
    let p33 := fun hu => cl180 p29 hu
    let p34 := of_not_ne (fun hu => cl106 hu p32 p33)
    cl352 p31 p34
  have cl482 : col 0 = 2 → col 17 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl168 a0 hu
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl286 p2 hu
    let p4 := fun hu => cl171 a0 hu
    let p5 := of_not_ne (fun hu => cl58 a2 hu p4)
    let p6 := fun hu => cl326 p5 hu
    cl70 p3 p6 a1
  have cl483 : col 16 = 2 → col 7 ≠ 0 → col 30 ≠ 2 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl430 hu a2 a1
    let p1 := fun hu => cl345 a0 hu
    let p2 := fun hu => cl342 a0 hu
    cl433 a3 p0 a2 p1 p2
  have cl484 : col 25 ≠ 2 → col 25 ≠ 1 → col 7 ≠ 0 → col 3 ≠ 1 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl102 hu a1 a0)
    let p1 := fun hu => cl379 p0 hu
    let p2 := fun hu => cl421 hu
    let p3 := of_not_ne (fun hu => cl110 p1 p2 hu)
    let p4 := fun hu => cl292 hu p0
    let p5 := of_not_ne (fun hu => cl443 a4 a3 hu p4 a0 a2)
    cl387 p3 p5
  have cl485 : col 36 = 0 → col 3 ≠ 1 → col 30 ≠ 2 → col 21 ≠ 1 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl424 hu
    let p1 := fun hu => cl403 a0 hu
    let p2 := fun hu => cl462 hu
    let p3 := of_not_ne (fun hu => cl162 p1 hu p2)
    let p4 := fun hu => cl398 hu p3
    let p5 := fun hu => cl481 hu a2 a4
    let p6 := of_not_ne (fun hu => cl14 p5 a1 hu)
    let p7 := fun hu => cl216 p6 hu
    let p8 := of_not_ne (fun hu => cl130 hu p4 p7)
    let p9 := fun hu => cl277 hu p8
    let p10 := fun hu => cl483 hu p9 a2 a3
    let p11 := of_not_ne (fun hu => cl66 a4 hu p10)
    let p12 := fun hu => cl341 p11 hu
    let p13 := of_not_ne (fun hu => cl484 hu p12 p9 a1 a2)
    let p14 := fun hu => cl384 p13 hu
    let p15 := of_not_ne (fun hu => cl142 hu p0 p14)
    let p16 := fun hu => cl355 hu p15
    let p17 := fun hu => cl338 p11 hu
    let p18 := of_not_ne (fun hu => cl78 p16 p17 hu)
    let p19 := fun hu => cl351 p18 hu
    let p20 := fun hu => cl458 hu p19 p16
    let p21 := fun hu => cl328 hu a0
    let p22 := fun hu => cl314 hu p11
    let p23 := fun hu => cl370 hu a0
    let p24 := fun hu => cl449 hu p21 p19 p22 p23
    let p25 := fun hu => cl361 hu a0
    let p26 := fun hu => cl210 p6 hu
    let p27 := fun hu => cl429 hu p25 p26
    let p28 := fun hu => cl482 hu p27 p21
    cl2 p20 p24 p28
  have cl486 : col 32 = 0 → col 0 ≠ 0 → col 36 ≠ 0 → col 32 ≠ 2 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl358 hu a0
    let p1 := fun hu => cl448 hu a4 p0 a3
    let p2 := fun hu => cl397 a0 hu
    let p3 := fun hu => cl462 hu
    let p4 := of_not_ne (fun hu => cl162 p2 hu p3)
    let p5 := fun hu => cl404 hu p4
    let p6 := of_not_ne (fun hu => cl146 a2 p5 hu)
    let p7 := fun hu => cl363 hu p6
    let p8 := of_not_ne (fun hu => cl82 p0 hu p7)
    let p9 := fun hu => cl347 hu p8
    let p10 := of_not_ne (fun hu => cl70 hu p9 p1)
    let p11 := fun hu => cl325 hu p10
    let p12 := fun hu => cl482 hu p1 p11
    let p13 := of_not_ne (fun hu => cl2 a1 hu p12)
    let p14 := fun hu => cl330 hu p6
    let p15 := of_not_ne (fun hu => cl58 p11 hu p14)
    cl170 p13 p15
  have cl487 : col 25 = 2 → col 36 ≠ 0 → col 3 ≠ 1 → col 30 ≠ 2 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl421 hu
    let p1 := fun hu => cl381 a0 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl385 p2 hu
    let p4 := fun hu => cl424 hu
    let p5 := fun hu => cl384 a0 hu
    let p6 := of_not_ne (fun hu => cl142 hu p4 p5)
    let p7 := fun hu => cl355 hu p6
    let p8 := fun hu => cl342 hu a0
    let p9 := of_not_ne (fun hu => cl66 a4 hu p8)
    let p10 := fun hu => cl338 p9 hu
    let p11 := of_not_ne (fun hu => cl78 p7 p10 hu)
    let p12 := fun hu => cl351 p11 hu
    let p13 := fun hu => cl458 hu p12 p7
    let p14 := fun hu => cl481 hu a3 a4
    let p15 := of_not_ne (fun hu => cl14 p14 a2 hu)
    let p16 := fun hu => cl216 p15 hu
    let p17 := fun hu => cl486 hu p13 a1 p16 a2
    let p18 := of_not_ne (fun hu => cl130 p17 hu p16)
    let p19 := fun hu => cl278 hu p18
    let p20 := fun hu => cl463 hu p17
    let p21 := of_not_ne (fun hu => cl30 hu p19 p20)
    let p22 := fun hu => cl274 p21 hu
    let p23 := of_not_ne (fun hu => cl122 p22 hu a3)
    let p24 := fun hu => cl392 hu p23
    let p25 := fun hu => cl271 p21 hu
    let p26 := fun hu => cl422 hu
    let p27 := of_not_ne (fun hu => cl114 p25 p26 hu)
    let p28 := fun hu => cl390 p27 hu
    cl118 p3 p24 p28
  have cl488 : col 3 ≠ 1 → col 30 ≠ 2 → col 21 ≠ 1 → col 16 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl485 hu a0 a1 a2 a3
    let p1 := fun hu => cl487 hu p0 a0 a1 a3
    let p2 := fun hu => cl473 hu p1 a3
    let p3 := fun hu => cl472 p2 hu a3
    let p4 := fun hu => cl481 hu a1 a3
    let p5 := of_not_ne (fun hu => cl14 p4 a0 hu)
    let p6 := fun hu => cl216 p5 hu
    let p7 := of_not_ne (fun hu => cl130 hu p3 p6)
    let p8 := fun hu => cl277 hu p7
    let p9 := fun hu => cl483 hu p8 a1 a2
    let p10 := of_not_ne (fun hu => cl66 a3 hu p9)
    let p11 := of_not_ne (fun hu => cl484 p1 hu p8 a0 a1)
    cl341 p10 p11
  have cl489 : col 25 = 0 → col 11 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl292 hu a0
    let p1 := of_not_ne (fun hu => cl46 p0 hu a1)
    let p2 := fun hu => cl296 p1 hu
    let p3 := fun hu => cl379 a0 hu
    let p4 := fun hu => cl421 hu
    let p5 := of_not_ne (fun hu => cl110 p3 p4 hu)
    let p6 := fun hu => cl387 p5 hu
    cl118 a2 p2 p6
  have cl490 : col 36 = 2 → col 0 ≠ 0 → col 17 ≠ 2 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl363 hu a0
    let p1 := of_not_ne (fun hu => cl82 a3 hu p0)
    let p2 := fun hu => cl347 hu p1
    let p3 := of_not_ne (fun hu => cl70 hu p2 a2)
    let p4 := fun hu => cl325 hu p3
    let p5 := fun hu => cl482 hu a2 p4
    let p6 := of_not_ne (fun hu => cl2 a1 hu p5)
    let p7 := fun hu => cl330 hu a0
    let p8 := of_not_ne (fun hu => cl58 p4 hu p7)
    cl170 p6 p8
  have cl491 : col 36 = 0 → col 0 ≠ 0 → col 23 ≠ 2 → col 17 ≠ 2 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl328 hu a0
    let p1 := fun hu => cl370 hu a0
    let p2 := fun hu => cl449 hu p0 a2 a4 p1
    let p3 := fun hu => cl482 hu a3 p0
    cl2 a1 p2 p3
  have cl492 : col 30 ≠ 2 → col 21 ≠ 1 → col 16 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl424 hu
    let p1 := of_not_ne (fun hu => cl488 hu a0 a1 a2)
    let p2 := of_not_ne (fun hu => cl446 p1 a0 a1 hu)
    let p3 := fun hu => cl199 p2 hu
    let p4 := of_not_ne (fun hu => cl86 p3 a1 hu)
    let p5 := fun hu => cl291 hu p4
    let p6 := fun hu => cl212 p1 hu
    let p7 := of_not_ne (fun hu => cl122 hu p6 a0)
    let p8 := fun hu => cl391 hu p7
    let p9 := fun hu => cl489 hu p5 p8
    let p10 := fun hu => cl274 hu p7
    let p11 := fun hu => cl483 hu p10 a0 a1
    let p12 := of_not_ne (fun hu => cl66 a2 hu p11)
    let p13 := fun hu => cl341 p12 hu
    let p14 := of_not_ne (fun hu => cl102 p9 p13 hu)
    let p15 := fun hu => cl384 p14 hu
    let p16 := of_not_ne (fun hu => cl142 hu p0 p15)
    let p17 := fun hu => cl355 hu p16
    let p18 := fun hu => cl338 p12 hu
    let p19 := of_not_ne (fun hu => cl78 p17 p18 hu)
    let p20 := fun hu => cl351 p19 hu
    let p21 := fun hu => cl458 hu p20 p17
    let p22 := fun hu => cl209 p1 hu
    let p23 := fun hu => cl205 p2 hu
    let p24 := fun hu => cl426 hu
    let p25 := of_not_ne (fun hu => cl158 p23 p24 hu)
    let p26 := fun hu => cl225 hu p25
    let p27 := of_not_ne (fun hu => cl18 hu p22 p26)
    let p28 := fun hu => cl220 p27 hu
    let p29 := fun hu => cl429 hu p28 p26
    let p30 := fun hu => cl314 hu p12
    let p31 := fun hu => cl491 hu p21 p20 p29 p30
    let p32 := fun hu => cl490 hu p21 p29 p28
    let p33 := of_not_ne (fun hu => cl146 p31 hu p32)
    let p34 := fun hu => cl404 p33 hu
    let p35 := fun hu => cl462 hu
    let p36 := of_not_ne (fun hu => cl162 hu p34 p35)
    let p37 := fun hu => cl397 hu p36
    let p38 := fun hu => cl215 p1 hu
    let p39 := fun hu => cl362 hu p33
    let p40 := of_not_ne (fun hu => cl82 p28 p39 hu)
    let p41 := fun hu => cl360 p40 hu
    cl130 p37 p38 p41
  have cl493 : col 25 = 2 → col 11 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl104 hu a0
    let p1 := fun hu => cl454 hu a2 p0
    let p2 := fun hu => cl294 hu a0
    cl46 a1 p1 p2
  have cl495 : col 4 = 0 → col 30 = 2 → col 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl208 hu a0
    let p1 := of_not_ne (fun hu => cl428 a1 p0 a2 hu)
    let p2 := fun hu => cl223 a0 hu
    let p3 := fun hu => cl426 hu
    let p4 := of_not_ne (fun hu => cl158 p2 p3 hu)
    cl207 p1 p4
  have cl496 : col 20 ≠ 2 → col 21 ≠ 1 → col 16 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu
    let p1 := of_not_ne (fun hu => cl492 hu a1 a2)
    let p2 := fun hu => cl495 hu p1 a1
    let p3 := fun hu => cl476 hu a0 p2
    let p4 := fun hu => cl366 hu p1
    let p5 := of_not_ne (fun hu => cl86 hu a1 p4)
    let p6 := fun hu => cl289 hu p5
    let p7 := fun hu => cl393 hu p1
    let p8 := fun hu => cl493 hu p6 p7
    let p9 := fun hu => cl473 hu p8 a2
    let p10 := fun hu => cl479 hu a0 p9 a2
    let p11 := of_not_ne (fun hu => cl70 p3 p10 hu)
    let p12 := fun hu => cl288 hu p11
    let p13 := of_not_ne (fun hu => cl42 hu p0 p12)
    let p14 := fun hu => cl166 hu p13
    let p15 := of_not_ne (fun hu => cl480 hu p14 p9 a2)
    let p16 := of_not_ne (fun hu => cl475 p15 hu a0 p2)
    let p17 := fun hu => cl177 p16 hu
    let p18 := of_not_ne (fun hu => cl474 p17 hu a0 p9 p2 a2)
    let p19 := fun hu => cl420 hu
    let p20 := fun hu => cl180 p16 hu
    let p21 := of_not_ne (fun hu => cl106 hu p19 p20)
    cl352 p18 p21
  have cl497 : col 21 ≠ 1 → col 16 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl492 hu a0 a1)
    let p1 := fun hu => cl366 hu p0
    let p2 := of_not_ne (fun hu => cl86 hu a0 p1)
    let p3 := fun hu => cl289 hu p2
    let p4 := fun hu => cl393 hu p0
    let p5 := fun hu => cl493 hu p3 p4
    let p6 := fun hu => cl473 hu p5 a1
    let p7 := fun hu => cl495 hu p0 a0
    let p8 := of_not_ne (fun hu => cl496 hu a0 a1)
    let p9 := fun hu => cl222 hu p8
    let p10 := of_not_ne (fun hu => cl18 p7 hu p9)
    let p11 := fun hu => cl209 hu p10
    let p12 := fun hu => cl213 hu p0
    let p13 := of_not_ne (fun hu => cl14 hu p11 p12)
    let p14 := fun hu => cl214 p13 hu
    let p15 := fun hu => cl360 p8 hu
    let p16 := of_not_ne (fun hu => cl130 p14 hu p15)
    cl472 p6 p16 a1
  have cl498 : col 19 = 2 → col 16 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl497 hu a1)
    let p1 := of_not_ne (fun hu => cl473 a0 hu a1)
    let p2 := fun hu => cl294 hu p1
    let p3 := fun hu => cl339 hu a0
    let p4 := of_not_ne (fun hu => cl66 a1 hu p3)
    let p5 := fun hu => cl344 p4 hu
    cl450 p0 p2 p5
  have cl500 : col 20 = 2 → col 16 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl426 hu
    let p1 := of_not_ne (fun hu => cl497 hu a1)
    let p2 := of_not_ne (fun hu => cl434 p1 hu)
    let p3 := fun hu => cl207 p2 hu
    let p4 := of_not_ne (fun hu => cl158 hu p0 p3)
    let p5 := fun hu => cl223 hu p4
    let p6 := fun hu => cl498 hu a1
    let p7 := fun hu => cl472 p6 hu a1
    let p8 := fun hu => cl360 a0 hu
    let p9 := of_not_ne (fun hu => cl130 hu p7 p8)
    let p10 := fun hu => cl214 hu p9
    let p11 := fun hu => cl195 p2 hu
    let p12 := of_not_ne (fun hu => cl14 p10 hu p11)
    let p13 := fun hu => cl209 p12 hu
    let p14 := fun hu => cl222 hu a0
    cl18 p5 p13 p14
  have cl501 : col 16 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl500 hu a0
    let p2 := fun hu => cl426 hu
    let p3 := of_not_ne (fun hu => cl497 hu a0)
    let p4 := of_not_ne (fun hu => cl434 p3 hu)
    let p5 := fun hu => cl207 p4 hu
    let p6 := of_not_ne (fun hu => cl158 hu p2 p5)
    let p7 := fun hu => cl223 hu p6
    let p8 := fun hu => cl476 hu p1 p7
    let p9 := fun hu => cl498 hu a0
    let p10 := fun hu => cl479 hu p1 p9 a0
    let p11 := of_not_ne (fun hu => cl70 p8 p10 hu)
    let p12 := fun hu => cl288 hu p11
    let p13 := of_not_ne (fun hu => cl42 hu p0 p12)
    let p14 := fun hu => cl166 hu p13
    let p15 := of_not_ne (fun hu => cl480 hu p14 p9 a0)
    let p16 := of_not_ne (fun hu => cl475 p15 hu p1 p7)
    let p17 := fun hu => cl177 p16 hu
    let p18 := of_not_ne (fun hu => cl474 p17 hu p1 p9 p7 a0)
    let p19 := fun hu => cl420 hu
    let p20 := fun hu => cl180 p16 hu
    let p21 := of_not_ne (fun hu => cl106 hu p19 p20)
    cl352 p18 p21
  have cl504 : col 13 = 0 → False := fun a0 =>
    let p0 := fun hu => cl313 a0 hu
    cl501 p0
  have cl505 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl337 hu a0
    cl501 p0
  have cl506 : col 25 = 0 → False := fun a0 =>
    let p0 := fun hu => cl340 hu a0
    cl501 p0
  have cl507 : col 34 = 0 → False := fun a0 =>
    let p0 := fun hu => cl343 hu a0
    cl501 p0
  have cl508 : col 36 = 0 → col 13 = 1 → col 14 ≠ 2 → col 4 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl475 a0 hu a4 a3)
    let p1 := fun hu => cl177 p0 hu
    let p2 := fun hu => cl328 hu a0
    let p3 := of_not_ne (fun hu => cl58 p2 hu a2)
    let p4 := fun hu => cl332 p3 hu
    cl453 a1 p1 p4
  have cl509 : col 13 ≠ 2 → col 17 = 2 → col 4 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl288 hu a1
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl166 hu p2
    let p4 := fun hu => cl418 hu
    let p5 := fun hu => cl469 hu a0
    let p6 := fun hu => cl504 hu
    let p7 := of_not_ne (fun hu => cl54 p6 hu a0)
    let p8 := fun hu => cl302 hu p7
    let p9 := of_not_ne (fun hu => cl50 p5 p8 hu)
    let p10 := fun hu => cl306 p9 hu
    let p11 := of_not_ne (fun hu => cl62 hu p4 p10)
    let p12 := fun hu => cl334 p11 hu
    let p13 := fun hu => cl327 hu a1
    let p14 := fun hu => cl508 hu p7 p13 a2 a3
    let p15 := fun hu => cl477 hu p14
    let p16 := of_not_ne (fun hu => cl98 p12 hu p15)
    let p17 := fun hu => cl312 p9 hu
    let p18 := of_not_ne (fun hu => cl470 p16 hu p17 p14)
    let p19 := fun hu => cl170 hu p18
    let p20 := fun hu => cl377 p16 hu
    let p21 := of_not_ne (fun hu => cl453 p7 hu p20)
    let p22 := fun hu => cl177 hu p21
    cl2 p3 p19 p22
  have cl510 : col 34 ≠ 1 → col 2 ≠ 0 → col 3 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl507 hu
    let p1 := of_not_ne (fun hu => cl138 p0 a0 hu)
    let p2 := fun hu => cl300 hu p1
    let p3 := fun hu => cl450 hu p2 a0
    let p4 := fun hu => cl194 hu a2
    let p5 := of_not_ne (fun hu => cl10 a1 p4 hu)
    let p6 := fun hu => cl201 p5 hu
    let p7 := of_not_ne (fun hu => cl86 hu p3 p6)
    let p8 := fun hu => cl289 hu p7
    let p9 := of_not_ne (fun hu => cl46 p8 hu p2)
    let p10 := of_not_ne (fun hu => cl446 a2 hu p3 a1)
    let p11 := fun hu => cl393 hu p10
    let p12 := fun hu => cl506 hu
    cl454 p9 p11 p12
  have cl511 : col 13 ≠ 2 → col 4 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl469 hu a0
    let p2 := fun hu => cl504 hu
    let p3 := of_not_ne (fun hu => cl54 p2 hu a0)
    let p4 := fun hu => cl302 hu p3
    let p5 := of_not_ne (fun hu => cl50 p1 p4 hu)
    let p6 := fun hu => cl306 p5 hu
    let p7 := of_not_ne (fun hu => cl62 hu p0 p6)
    let p8 := fun hu => cl476 hu a2 a1
    let p9 := fun hu => cl509 a0 hu a1 a2
    let p10 := of_not_ne (fun hu => cl70 p8 hu p9)
    let p11 := fun hu => cl326 hu p10
    let p12 := fun hu => cl312 p5 hu
    let p13 := fun hu => cl347 p10 hu
    let p14 := of_not_ne (fun hu => cl82 hu p13 a2)
    let p15 := fun hu => cl361 p14 hu
    let p16 := fun hu => cl470 hu p11 p12 p15
    let p17 := fun hu => cl477 hu p15
    let p18 := of_not_ne (fun hu => cl98 hu p16 p17)
    cl334 p7 p18
  have cl512 : col 3 = 1 → col 34 ≠ 1 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl510 a1 hu a0)
    let p1 := fun hu => cl205 p0 hu
    let p2 := fun hu => cl426 hu
    let p3 := fun hu => cl209 a0 hu
    let p4 := of_not_ne (fun hu => cl18 a2 p3 hu)
    let p5 := fun hu => cl225 p4 hu
    cl158 p1 p2 p5
  have cl513 : col 3 = 2 → col 4 ≠ 0 → col 20 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl216 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu a3 p0)
    let p2 := of_not_ne (fun hu => cl511 hu a1 a2)
    let p3 := fun hu => cl321 p2 hu
    let p4 := fun hu => cl505 hu
    let p5 := fun hu => cl458 hu p3 p4
    let p6 := fun hu => cl17 hu a0
    let p7 := of_not_ne (fun hu => cl486 p1 p5 hu p0 p6)
    let p8 := fun hu => cl358 hu p1
    let p9 := fun hu => cl210 a0 hu
    let p10 := fun hu => cl429 hu p8 p9
    let p11 := fun hu => cl57 hu p2
    cl491 p7 p5 p3 p10 p11
  have cl514 : col 30 = 1 → col 7 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl275 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu p0 a1)
    let p2 := fun hu => cl271 p1 hu
    let p3 := fun hu => cl422 hu
    let p4 := of_not_ne (fun hu => cl114 p2 p3 hu)
    let p5 := fun hu => cl390 p4 hu
    let p6 := fun hu => cl506 hu
    let p7 := fun hu => cl454 hu p5 p6
    let p8 := of_not_ne (fun hu => cl46 hu p7 a2)
    let p9 := fun hu => cl392 hu a0
    let p10 := of_not_ne (fun hu => cl118 hu p9 p5)
    cl295 p8 p10
  have cl515 : col 4 ≠ 0 → col 20 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl414 hu
    let p1 := of_not_ne (fun hu => cl511 hu a0 a1)
    let p2 := fun hu => cl324 p1 hu
    let p3 := of_not_ne (fun hu => cl134 p0 hu p2)
    let p4 := fun hu => cl401 p3 hu
    let p5 := fun hu => cl512 hu p4 a0
    let p6 := fun hu => cl513 hu a0 a1 a2
    let p7 := of_not_ne (fun hu => cl14 hu p5 p6)
    let p8 := fun hu => cl211 p7 hu
    let p9 := fun hu => cl214 p7 hu
    let p10 := fun hu => cl463 hu p9
    let p11 := fun hu => cl507 hu
    let p12 := of_not_ne (fun hu => cl138 p11 p4 hu)
    let p13 := fun hu => cl300 hu p12
    let p14 := fun hu => cl514 hu p10 p13
    let p15 := of_not_ne (fun hu => cl122 p8 p14 hu)
    let p16 := fun hu => cl393 hu p15
    let p17 := fun hu => cl506 hu
    let p18 := fun hu => cl454 hu p16 p17
    let p19 := of_not_ne (fun hu => cl46 hu p18 p13)
    let p20 := fun hu => cl450 hu p13 p4
    let p21 := fun hu => cl366 hu p15
    let p22 := of_not_ne (fun hu => cl86 hu p20 p21)
    cl289 p19 p22
  have cl516 : col 2 = 0 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl504 hu
    let p1 := fun hu => cl414 hu
    let p2 := fun hu => cl507 hu
    let p3 := fun hu => cl413 hu
    let p4 := fun hu => cl196 a0 hu
    let p5 := fun hu => cl419 hu
    let p6 := of_not_ne (fun hu => cl74 p4 p5 hu)
    let p7 := fun hu => cl186 hu p6
    let p8 := of_not_ne (fun hu => cl6 p3 hu p7)
    let p9 := fun hu => cl191 p8 hu
    let p10 := of_not_ne (fun hu => cl138 p2 p9 hu)
    let p11 := fun hu => cl402 hu p10
    let p12 := of_not_ne (fun hu => cl134 p1 hu p11)
    let p13 := fun hu => cl323 hu p12
    let p14 := of_not_ne (fun hu => cl54 p0 p13 hu)
    let p15 := fun hu => cl321 p14 hu
    let p16 := fun hu => cl505 hu
    let p17 := fun hu => cl458 hu p15 p16
    let p18 := of_not_ne (fun hu => cl2 p17 hu a1)
    let p19 := fun hu => cl202 a0 hu
    let p20 := fun hu => cl318 p14 hu
    let p21 := of_not_ne (fun hu => cl90 p19 hu p20)
    cl173 p18 p21
  have cl517 : col 13 ≠ 1 → col 32 = 0 → col 32 ≠ 2 → col 3 ≠ 1 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl504 hu
    let p1 := of_not_ne (fun hu => cl54 p0 a0 hu)
    let p2 := fun hu => cl321 p1 hu
    let p3 := fun hu => cl505 hu
    let p4 := fun hu => cl458 hu p2 p3
    let p5 := of_not_ne (fun hu => cl486 a1 p4 hu a2 a3)
    cl491 p5 p4 p2 a4 a0
  have cl518 : col 20 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl507 hu
    let p1 := fun hu => cl414 hu
    let p2 := of_not_ne (fun hu => cl515 hu a0 a1)
    let p3 := fun hu => cl208 hu p2
    let p4 := fun hu => cl220 p2 hu
    let p5 := fun hu => cl20 p2 hu
    let p6 := fun hu => cl429 hu p4 p5
    let p7 := of_not_ne (fun hu => cl82 p4 hu a0)
    let p8 := fun hu => cl347 hu p7
    let p9 := of_not_ne (fun hu => cl70 hu p8 p6)
    let p10 := fun hu => cl325 hu p9
    let p11 := fun hu => cl482 hu p6 p10
    let p12 := fun hu => cl516 hu p11
    let p13 := fun hu => cl223 p2 hu
    let p14 := fun hu => cl426 hu
    let p15 := of_not_ne (fun hu => cl158 p13 p14 hu)
    let p16 := fun hu => cl207 hu p15
    let p17 := of_not_ne (fun hu => cl10 p12 hu p16)
    let p18 := fun hu => cl194 p17 hu
    let p19 := of_not_ne (fun hu => cl14 p3 p18 hu)
    let p20 := fun hu => cl216 p19 hu
    let p21 := of_not_ne (fun hu => cl130 hu a1 p20)
    let p22 := of_not_ne (fun hu => cl517 hu p21 p20 p18 p6)
    let p23 := fun hu => cl323 p22 hu
    let p24 := of_not_ne (fun hu => cl134 p1 p23 hu)
    let p25 := fun hu => cl402 p24 hu
    let p26 := of_not_ne (fun hu => cl138 p0 hu p25)
    let p27 := fun hu => cl299 hu p26
    let p28 := fun hu => cl434 hu p16
    let p29 := fun hu => cl495 p2 hu p28
    let p30 := fun hu => cl277 hu p21
    let p31 := fun hu => cl430 hu p29 p30
    let p32 := of_not_ne (fun hu => cl433 p28 p31 p29 p25 hu)
    let p33 := fun hu => cl294 hu p32
    let p34 := of_not_ne (fun hu => cl46 hu p27 p33)
    let p35 := fun hu => cl289 p34 hu
    let p36 := fun hu => cl413 hu
    let p37 := fun hu => cl191 hu p26
    let p38 := of_not_ne (fun hu => cl6 p36 p37 hu)
    let p39 := fun hu => cl189 p38 hu
    cl86 p35 p28 p39
  have cl519 : col 3 ≠ 1 → col 30 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl507 hu
    let p1 := fun hu => cl414 hu
    let p2 := of_not_ne (fun hu => cl518 hu a2)
    let p3 := fun hu => cl360 p2 hu
    let p4 := of_not_ne (fun hu => cl130 hu a2 p3)
    let p5 := fun hu => cl348 hu p2
    let p6 := of_not_ne (fun hu => cl517 hu p4 p3 a0 p5)
    let p7 := fun hu => cl323 p6 hu
    let p8 := of_not_ne (fun hu => cl134 p1 p7 hu)
    let p9 := fun hu => cl402 p8 hu
    let p10 := of_not_ne (fun hu => cl138 p0 hu p9)
    let p11 := fun hu => cl299 hu p10
    let p12 := fun hu => cl214 hu p4
    let p13 := of_not_ne (fun hu => cl14 p12 a0 hu)
    let p14 := fun hu => cl195 hu p13
    let p15 := fun hu => cl434 hu p14
    let p16 := fun hu => cl277 hu p4
    let p17 := fun hu => cl430 hu a1 p16
    let p18 := of_not_ne (fun hu => cl433 p15 p17 a1 p9 hu)
    let p19 := fun hu => cl294 hu p18
    let p20 := of_not_ne (fun hu => cl46 hu p11 p19)
    let p21 := fun hu => cl289 p20 hu
    let p22 := fun hu => cl413 hu
    let p23 := fun hu => cl191 hu p10
    let p24 := of_not_ne (fun hu => cl6 p22 p23 hu)
    let p25 := fun hu => cl189 p24 hu
    cl86 p21 p15 p25
  have cl520 : col 3 = 1 → col 32 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl194 hu a0
    let p1 := fun hu => cl209 a0 hu
    let p2 := of_not_ne (fun hu => cl518 hu a1)
    let p3 := fun hu => cl222 hu p2
    let p4 := of_not_ne (fun hu => cl18 hu p1 p3)
    let p5 := fun hu => cl223 p4 hu
    let p6 := fun hu => cl426 hu
    let p7 := of_not_ne (fun hu => cl158 p5 p6 hu)
    let p8 := fun hu => cl207 hu p7
    let p9 := of_not_ne (fun hu => cl10 hu p0 p8)
    let p10 := fun hu => cl348 hu p2
    let p11 := fun hu => cl360 p2 hu
    let p12 := of_not_ne (fun hu => cl130 hu a1 p11)
    let p13 := fun hu => cl397 p12 hu
    let p14 := fun hu => cl455 a0 hu
    let p15 := of_not_ne (fun hu => cl162 p13 hu p14)
    let p16 := fun hu => cl404 hu p15
    let p17 := fun hu => cl363 p2 hu
    let p18 := of_not_ne (fun hu => cl146 hu p16 p17)
    let p19 := fun hu => cl328 hu p18
    let p20 := fun hu => cl482 hu p10 p19
    cl516 p9 p20
  have cl521 : col 32 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl520 hu a1
    let p1 := of_not_ne (fun hu => cl130 hu a1 a0)
    let p2 := fun hu => cl214 hu p1
    let p3 := of_not_ne (fun hu => cl14 p2 p0 hu)
    let p4 := fun hu => cl213 p3 hu
    cl519 p0 p4 a1
  have cl522 : col 32 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl518 hu a0)
    let p1 := of_not_ne (fun hu => cl521 hu a0)
    cl360 p0 p1
  have cl523 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl132 a0 hu
    let p1 := fun hu => cl131 a0 hu
    cl521 p0 p1
  have cl525 : col 3 = 1 → False := fun a0 =>
    let p0 := fun hu => cl215 a0 hu
    cl520 a0 p0
  have cl526 : col 7 = 1 → False := fun a0 =>
    let p0 := fun hu => cl278 a0 hu
    cl522 p0
  have cl527 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl85 a0 hu
    let p1 := fun hu => cl359 a0 hu
    cl518 p0 p1
  have cl528 : col 40 = 1 → False := fun a0 =>
    let p0 := fun hu => cl398 hu a0
    cl522 p0
  have cl529 : col 7 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl463 a0 hu)
    cl523 p0
  have cl530 : col 40 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl528 hu
    let p1 := fun hu => cl462 hu
    cl162 a0 p0 p1
  have cl531 : col 7 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl526 hu
    let p1 := fun hu => cl529 hu
    cl30 a0 p0 p1
  have cl533 : col 36 = 0 → False := fun a0 =>
    let p0 := fun hu => cl403 a0 hu
    cl530 p0
  have cl535 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl271 hu a0
    cl531 p0
  have cl536 : col 30 = 0 → False := fun a0 =>
    let p0 := fun hu => cl274 hu a0
    cl531 p0
  have cl538 : col 24 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl477 a0 hu)
    cl533 p0
  have cl540 : col 28 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl535 hu
    let p1 := fun hu => cl422 hu
    cl114 p0 p1 a0
  have cl541 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl390 hu a0
    cl540 p0
  have cl542 : col 11 = 1 → False := fun a0 =>
    let p0 := fun hu => cl541 hu
    let p1 := fun hu => cl506 hu
    cl454 a0 p0 p1
  have cl543 : col 13 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl469 hu a0
    let p2 := fun hu => cl504 hu
    let p3 := of_not_ne (fun hu => cl54 p2 hu a0)
    let p4 := fun hu => cl302 hu p3
    let p5 := of_not_ne (fun hu => cl50 p1 p4 hu)
    let p6 := fun hu => cl306 p5 hu
    let p7 := of_not_ne (fun hu => cl62 hu p0 p6)
    let p8 := fun hu => cl533 hu
    let p9 := of_not_ne (fun hu => cl511 a0 a1 hu)
    let p10 := fun hu => cl363 p9 hu
    let p11 := of_not_ne (fun hu => cl146 p8 hu p10)
    let p12 := fun hu => cl371 hu p11
    let p13 := fun hu => cl538 hu
    let p14 := of_not_ne (fun hu => cl98 hu p12 p13)
    cl334 p7 p14
  have cl544 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl542 hu
    let p1 := fun hu => cl507 hu
    let p2 := fun hu => cl414 hu
    let p3 := fun hu => cl525 hu
    let p4 := fun hu => cl213 hu a0
    let p5 := of_not_ne (fun hu => cl14 hu p3 p4)
    let p6 := fun hu => cl208 p5 hu
    let p7 := of_not_ne (fun hu => cl543 hu p6)
    let p8 := fun hu => cl324 p7 hu
    let p9 := of_not_ne (fun hu => cl134 p2 hu p8)
    let p10 := fun hu => cl401 p9 hu
    let p11 := of_not_ne (fun hu => cl138 p1 p10 hu)
    let p12 := fun hu => cl300 hu p11
    let p13 := of_not_ne (fun hu => cl46 hu p0 p12)
    let p14 := fun hu => cl450 hu p12 p10
    let p15 := fun hu => cl366 hu a0
    let p16 := of_not_ne (fun hu => cl86 hu p14 p15)
    cl289 p13 p16
  have cl545 : col 30 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl536 hu
    let p1 := fun hu => cl544 hu
    cl122 p0 a0 p1
  have cl547 : col 29 = 1 → False := fun a0 =>
    let p0 := fun hu => cl392 a0 hu
    cl545 p0
  have cl548 : col 11 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl542 hu
    let p1 := of_not_ne (fun hu => cl46 hu p0 a0)
    let p2 := fun hu => cl547 hu
    let p3 := fun hu => cl541 hu
    let p4 := of_not_ne (fun hu => cl118 hu p2 p3)
    cl295 p1 p4
  have cl553 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl300 hu a0
    cl548 p0
  have cl557 : col 34 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl507 hu
    let p1 := fun hu => cl553 hu
    cl138 p0 a0 p1
  have cl561 : col 33 = 1 → False := fun a0 =>
    let p0 := fun hu => cl401 a0 hu
    cl557 p0
  have cl563 : col 33 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl561 hu
    cl134 p0 p1 a0
  have cl565 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl324 a0 hu
    cl563 p0
  have cl568 : col 12 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl469 a0 hu)
    cl565 p0
  have cl569 : col 13 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl504 hu
    let p1 := fun hu => cl565 hu
    cl54 p0 a0 p1
  have cl572 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl302 a0 hu
    cl569 p0
  have cl579 : col 20 = 0 → False := fun a0 =>
    let p0 := fun hu => cl220 hu a0
    let p1 := of_not_ne (fun hu => cl543 hu p0)
    cl565 p1
  have cl581 : col 12 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl568 hu
    let p1 := fun hu => cl572 hu
    cl50 p0 p1 a0
  have cl585 : col 20 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl579 hu
    let p1 := fun hu => cl527 hu
    cl82 p0 p1 a0
  have cl587 : col 15 = 2 → False := fun a0 =>
    let p0 := fun hu => cl306 hu a0
    cl581 p0
  have cl591 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl363 hu a0
    cl585 p0
  have cl592 : col 15 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl587 hu
    cl62 a0 p0 p1
  have cl594 : col 24 = 1 → False := fun a0 =>
    let p0 := fun hu => cl533 hu
    let p1 := fun hu => cl371 a0 hu
    let p2 := fun hu => cl591 hu
    cl146 p0 p1 p2
  have cl596 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl334 hu a0
    cl592 p0
  have cl597 : False := 
    let p0 := fun hu => cl596 hu
    let p1 := fun hu => cl594 hu
    let p2 := fun hu => cl538 hu
    cl98 p0 p1 p2
  exact cl597
