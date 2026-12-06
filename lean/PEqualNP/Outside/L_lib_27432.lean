import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27432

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

end PEqualNP.Outside.L_lib_27432

open PEqualNP.Outside.L_lib_27432 in
theorem PEqualNP.Outside.L_lib_27432 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 5), (0, 7), (0, 11), (0, 29), (1, 2), (1, 5), (1, 11), (1, 24), (2, 12), (2, 22), (2, 34), (3, 9), (3, 19), (3, 23), (4, 10), (4, 23), (4, 27), (5, 6), (5, 12), (6, 10), (6, 29), (7, 10), (7, 30), (8, 10), (8, 27), (8, 35), (9, 18), (9, 23), (10, 11), (10, 13), (10, 15), (10, 16), (10, 17), (10, 18), (10, 19), (10, 21), (10, 24), (10, 27), (10, 31), (10, 32), (10, 34), (10, 35), (12, 23), (13, 25), (13, 29), (14, 20), (14, 28), (14, 31), (14, 32), (15, 20), (15, 30), (16, 22), (16, 26), (17, 20), (17, 28), (18, 23), (19, 35), (20, 25), (21, 28), (21, 33), (22, 24), (22, 33), (25, 30), (25, 32), (26, 28), (26, 31), (26, 33), (29, 30), (33, 34)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 8) (col0 10) (col0 n)
  have h : ∀ e ∈ [(0, 5), (0, 7), (0, 11), (0, 29), (1, 2), (1, 5), (1, 11), (1, 24), (2, 12), (2, 22), (2, 34), (3, 9), (3, 19), (3, 23), (4, 10), (4, 23), (4, 27), (5, 6), (5, 12), (6, 10), (6, 29), (7, 10), (7, 30), (8, 10), (8, 27), (8, 35), (9, 18), (9, 23), (10, 11), (10, 13), (10, 15), (10, 16), (10, 17), (10, 18), (10, 19), (10, 21), (10, 24), (10, 27), (10, 31), (10, 32), (10, 34), (10, 35), (12, 23), (13, 25), (13, 29), (14, 20), (14, 28), (14, 31), (14, 32), (15, 20), (15, 30), (16, 22), (16, 26), (17, 20), (17, 28), (18, 23), (19, 35), (20, 25), (21, 28), (21, 33), (22, 24), (22, 33), (25, 30), (25, 32), (26, 28), (26, 31), (26, 33), (29, 30), (33, 34)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 8) (col0 10) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 8 = 0 := perm_left (col0 8) (col0 10)
  have cv0 : col 10 = 1 := perm_right (col0 8) (col0 10) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e68 := (peel h).1
  have cl0 : col 8 ≠ 0 → False := fun h => h cu0
  have cl1 : col 10 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl84 : col 20 = 0 → col 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl124 : col 30 = 0 → col 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 0 = 0 → col 5 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl147 : col 0 = 1 → col 5 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl148 : col 0 = 2 → col 5 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl149 : col 0 = 0 → col 7 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl151 : col 0 = 2 → col 7 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl152 : col 0 = 0 → col 11 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl154 : col 0 = 2 → col 11 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl155 : col 0 = 0 → col 29 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl156 : col 0 = 1 → col 29 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl157 : col 0 = 2 → col 29 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl158 : col 1 = 0 → col 2 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl159 : col 1 = 1 → col 2 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl160 : col 1 = 2 → col 2 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl161 : col 1 = 0 → col 5 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl162 : col 1 = 1 → col 5 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl163 : col 1 = 2 → col 5 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl164 : col 1 = 0 → col 11 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl166 : col 1 = 2 → col 11 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl167 : col 1 = 0 → col 24 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl169 : col 1 = 2 → col 24 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl170 : col 2 = 0 → col 12 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl172 : col 2 = 2 → col 12 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl173 : col 2 = 0 → col 22 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl174 : col 2 = 1 → col 22 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl175 : col 2 = 2 → col 22 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl176 : col 2 = 0 → col 34 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl178 : col 2 = 2 → col 34 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl180 : col 3 = 1 → col 9 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl182 : col 3 = 0 → col 19 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl187 : col 3 = 2 → col 23 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl189 : col 4 = 1 → col 10 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl191 : col 4 = 0 → col 23 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl196 : col 4 = 2 → col 27 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl197 : col 5 = 0 → col 6 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl199 : col 5 = 2 → col 6 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl200 : col 5 = 0 → col 12 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl202 : col 5 = 2 → col 12 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl204 : col 6 = 1 → col 10 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl206 : col 6 = 0 → col 29 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl208 : col 6 = 2 → col 29 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl210 : col 7 = 1 → col 10 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl212 : col 7 = 0 → col 30 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl214 : col 7 = 2 → col 30 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl218 : col 8 = 0 → col 27 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl221 : col 8 = 0 → col 35 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl224 : col 9 = 0 → col 18 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl229 : col 9 = 2 → col 23 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl231 : col 10 = 1 → col 11 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl234 : col 10 = 1 → col 13 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl237 : col 10 = 1 → col 15 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl240 : col 10 = 1 → col 16 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl243 : col 10 = 1 → col 17 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl246 : col 10 = 1 → col 18 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl249 : col 10 = 1 → col 19 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl252 : col 10 = 1 → col 21 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl255 : col 10 = 1 → col 24 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl258 : col 10 = 1 → col 27 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl261 : col 10 = 1 → col 31 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl264 : col 10 = 1 → col 32 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl267 : col 10 = 1 → col 34 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl270 : col 10 = 1 → col 35 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl273 : col 12 = 1 → col 23 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl275 : col 13 = 0 → col 25 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl277 : col 13 = 2 → col 25 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl278 : col 13 = 0 → col 29 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl280 : col 13 = 2 → col 29 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl281 : col 14 = 0 → col 20 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl282 : col 14 = 1 → col 20 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl283 : col 14 = 2 → col 20 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl284 : col 14 = 0 → col 28 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl285 : col 14 = 1 → col 28 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl286 : col 14 = 2 → col 28 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl287 : col 14 = 0 → col 31 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl289 : col 14 = 2 → col 31 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl290 : col 14 = 0 → col 32 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl292 : col 14 = 2 → col 32 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl293 : col 15 = 0 → col 20 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl295 : col 15 = 2 → col 20 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl296 : col 15 = 0 → col 30 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl298 : col 15 = 2 → col 30 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl299 : col 16 = 0 → col 22 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl301 : col 16 = 2 → col 22 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl302 : col 16 = 0 → col 26 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl304 : col 16 = 2 → col 26 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl305 : col 17 = 0 → col 20 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl307 : col 17 = 2 → col 20 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl308 : col 17 = 0 → col 28 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl310 : col 17 = 2 → col 28 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl313 : col 18 = 2 → col 23 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl316 : col 19 = 2 → col 35 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl317 : col 20 = 0 → col 25 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl318 : col 20 = 1 → col 25 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl319 : col 20 = 2 → col 25 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl320 : col 21 = 0 → col 28 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl322 : col 21 = 2 → col 28 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl323 : col 21 = 0 → col 33 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl325 : col 21 = 2 → col 33 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl326 : col 22 = 0 → col 24 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl328 : col 22 = 2 → col 24 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl329 : col 22 = 0 → col 33 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl330 : col 22 = 1 → col 33 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl331 : col 22 = 2 → col 33 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl332 : col 25 = 0 → col 30 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl333 : col 25 = 1 → col 30 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl334 : col 25 = 2 → col 30 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl335 : col 25 = 0 → col 32 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl337 : col 25 = 2 → col 32 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl338 : col 26 = 0 → col 28 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl339 : col 26 = 1 → col 28 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl340 : col 26 = 2 → col 28 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl341 : col 26 = 0 → col 31 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl343 : col 26 = 2 → col 31 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl344 : col 26 = 0 → col 33 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl345 : col 26 = 1 → col 33 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl346 : col 26 = 2 → col 33 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl347 : col 29 = 0 → col 30 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl348 : col 29 = 1 → col 30 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl349 : col 29 = 2 → col 30 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl350 : col 33 = 0 → col 34 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl352 : col 33 = 2 → col 34 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl357 : col 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl189 a0 p0
  have cl358 : col 6 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl204 a0 p0
  have cl359 : col 7 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl210 a0 p0
  have cl360 : col 27 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl218 p0 a0
  have cl361 : col 35 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl221 p0 a0
  have cl362 : col 11 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl231 p0 a0
  have cl363 : col 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl234 p0 a0
  have cl364 : col 15 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl237 p0 a0
  have cl365 : col 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl240 p0 a0
  have cl366 : col 17 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl243 p0 a0
  have cl367 : col 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl246 p0 a0
  have cl368 : col 19 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl249 p0 a0
  have cl369 : col 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl252 p0 a0
  have cl370 : col 24 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl255 p0 a0
  have cl371 : col 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl258 p0 a0
  have cl372 : col 27 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl360 hu
    let p1 := fun hu => cl371 hu
    cl110 p0 p1 a0
  have cl373 : col 4 = 2 → False := fun a0 =>
    let p0 := fun hu => cl196 a0 hu
    cl372 p0
  have cl374 : col 4 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl357 hu
    let p1 := fun hu => cl373 hu
    cl18 a0 p0 p1
  have cl375 : col 23 = 0 → False := fun a0 =>
    let p0 := fun hu => cl191 hu a0
    cl374 p0
  have cl376 : col 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl261 p0 a0
  have cl377 : col 32 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl264 p0 a0
  have cl378 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl267 p0 a0
  have cl379 : col 35 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl270 p0 a0
  have cl380 : col 35 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl361 hu
    let p1 := fun hu => cl379 hu
    cl142 p0 p1 a0
  have cl381 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl316 a0 hu
    cl380 p0
  have cl382 : col 19 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl368 hu
    let p1 := fun hu => cl381 hu
    cl78 a0 p0 p1
  have cl383 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl182 a0 hu
    cl382 p0
  have cl384 : col 30 = 2 → col 1 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl359 hu
    let p1 := fun hu => cl214 hu a0
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl149 hu p2
    let p4 := fun hu => cl164 a1 hu
    let p5 := fun hu => cl362 hu
    let p6 := of_not_ne (fun hu => cl46 p4 p5 hu)
    let p7 := fun hu => cl154 hu p6
    let p8 := of_not_ne (fun hu => cl2 p3 hu p7)
    let p9 := fun hu => cl156 p8 hu
    let p10 := fun hu => cl349 hu a0
    let p11 := of_not_ne (fun hu => cl118 hu p9 p10)
    let p12 := fun hu => cl206 hu p11
    let p13 := fun hu => cl358 hu
    let p14 := fun hu => cl161 a1 hu
    let p15 := fun hu => cl147 p8 hu
    let p16 := of_not_ne (fun hu => cl22 p14 p15 hu)
    let p17 := fun hu => cl199 p16 hu
    cl26 p12 p13 p17
  have cl385 : col 29 = 0 → col 1 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl155 hu a0
    let p1 := fun hu => cl164 a1 hu
    let p2 := fun hu => cl362 hu
    let p3 := of_not_ne (fun hu => cl46 p1 p2 hu)
    let p4 := fun hu => cl154 hu p3
    let p5 := of_not_ne (fun hu => cl2 p0 hu p4)
    let p6 := fun hu => cl161 a1 hu
    let p7 := fun hu => cl206 hu a0
    let p8 := fun hu => cl358 hu
    let p9 := of_not_ne (fun hu => cl26 p7 p8 hu)
    let p10 := fun hu => cl199 hu p9
    let p11 := of_not_ne (fun hu => cl22 p6 hu p10)
    cl147 p5 p11
  have cl386 : col 20 = 0 → col 28 ≠ 0 → col 14 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl281 hu a0
    let p1 := of_not_ne (fun hu => cl58 p0 hu a2)
    let p2 := fun hu => cl285 p1 hu
    let p3 := fun hu => cl305 hu a0
    let p4 := fun hu => cl366 hu
    let p5 := of_not_ne (fun hu => cl70 p3 p4 hu)
    let p6 := fun hu => cl310 p5 hu
    cl114 a1 p2 p6
  have cl387 : col 25 = 0 → col 1 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl385 hu a1
    let p1 := fun hu => cl332 a0 hu
    let p2 := fun hu => cl384 hu a1
    let p3 := of_not_ne (fun hu => cl122 p1 hu p2)
    let p4 := fun hu => cl348 hu p3
    let p5 := fun hu => cl275 hu a0
    let p6 := fun hu => cl363 hu
    let p7 := of_not_ne (fun hu => cl54 p5 p6 hu)
    let p8 := fun hu => cl280 p7 hu
    cl118 p0 p4 p8
  have cl388 : col 26 = 0 → col 32 = 2 → col 22 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl302 hu a0
    let p1 := fun hu => cl365 hu
    let p2 := of_not_ne (fun hu => cl66 p0 p1 hu)
    let p3 := fun hu => cl301 p2 hu
    let p4 := of_not_ne (fun hu => cl90 hu a2 p3)
    let p5 := fun hu => cl173 hu p4
    let p6 := of_not_ne (fun hu => cl10 p5 hu a3)
    let p7 := fun hu => cl159 hu p6
    let p8 := fun hu => cl326 p4 hu
    let p9 := fun hu => cl370 hu
    let p10 := of_not_ne (fun hu => cl98 p8 p9 hu)
    let p11 := fun hu => cl169 hu p10
    let p12 := of_not_ne (fun hu => cl6 hu p7 p11)
    let p13 := fun hu => cl387 hu p12
    let p14 := fun hu => cl337 hu a1
    let p15 := of_not_ne (fun hu => cl102 p13 hu p14)
    let p16 := fun hu => cl333 p15 hu
    let p17 := fun hu => cl384 hu p12
    let p18 := of_not_ne (fun hu => cl122 hu p16 p17)
    let p19 := fun hu => cl296 hu p18
    let p20 := fun hu => cl364 hu
    let p21 := fun hu => cl338 a0 hu
    let p22 := fun hu => cl292 hu a1
    let p23 := fun hu => cl386 hu p21 p22
    let p24 := fun hu => cl318 hu p15
    let p25 := of_not_ne (fun hu => cl82 p23 p24 hu)
    let p26 := fun hu => cl295 hu p25
    cl62 p19 p20 p26
  have cl389 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl367 hu
    let p1 := fun hu => cl313 hu a0
    let p2 := of_not_ne (fun hu => cl74 hu p0 p1)
    let p3 := fun hu => cl224 hu p2
    let p4 := fun hu => cl383 hu
    let p5 := fun hu => cl187 hu a0
    let p6 := of_not_ne (fun hu => cl14 p4 hu p5)
    let p7 := fun hu => cl180 p6 hu
    let p8 := fun hu => cl229 hu a0
    cl38 p3 p7 p8
  have cl390 : col 23 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl375 hu
    let p1 := fun hu => cl389 hu
    cl94 p0 a0 p1
  have cl393 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl273 a0 hu
    cl390 p0
  have cl399 : col 5 = 0 → col 30 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl146 hu a0
    let p1 := fun hu => cl212 hu a1
    let p2 := fun hu => cl359 hu
    let p3 := of_not_ne (fun hu => cl30 p1 p2 hu)
    let p4 := fun hu => cl151 hu p3
    let p5 := of_not_ne (fun hu => cl2 p0 hu p4)
    let p6 := fun hu => cl347 hu a1
    let p7 := fun hu => cl197 a0 hu
    let p8 := fun hu => cl358 hu
    let p9 := of_not_ne (fun hu => cl26 p7 p8 hu)
    let p10 := fun hu => cl208 p9 hu
    let p11 := of_not_ne (fun hu => cl118 p6 hu p10)
    cl156 p5 p11
  have cl400 : col 1 = 1 → col 5 ≠ 0 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl159 a0 hu
    let p1 := of_not_ne (fun hu => cl10 hu p0 a2)
    let p2 := fun hu => cl170 p1 hu
    let p3 := fun hu => cl393 hu
    let p4 := fun hu => cl162 a0 hu
    let p5 := of_not_ne (fun hu => cl22 a1 p4 hu)
    let p6 := fun hu => cl202 p5 hu
    cl50 p2 p3 p6
  have cl401 : col 32 = 2 → col 33 = 1 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl362 hu
    let p1 := fun hu => cl370 hu
    let p2 := fun hu => cl365 hu
    let p3 := fun hu => cl330 hu a1
    let p4 := fun hu => cl388 hu a0 p3 a2
    let p5 := fun hu => cl345 hu a1
    let p6 := of_not_ne (fun hu => cl106 p4 p5 hu)
    let p7 := fun hu => cl304 hu p6
    let p8 := of_not_ne (fun hu => cl66 hu p2 p7)
    let p9 := fun hu => cl299 p8 hu
    let p10 := of_not_ne (fun hu => cl90 p9 p3 hu)
    let p11 := fun hu => cl328 p10 hu
    let p12 := of_not_ne (fun hu => cl98 hu p1 p11)
    let p13 := fun hu => cl167 hu p12
    let p14 := fun hu => cl376 hu
    let p15 := fun hu => cl343 p6 hu
    let p16 := of_not_ne (fun hu => cl126 hu p14 p15)
    let p17 := fun hu => cl287 hu p16
    let p18 := fun hu => cl292 hu a0
    let p19 := of_not_ne (fun hu => cl58 p17 hu p18)
    let p20 := fun hu => cl282 p19 hu
    let p21 := fun hu => cl285 p19 hu
    let p22 := fun hu => cl340 p6 hu
    let p23 := of_not_ne (fun hu => cl114 hu p21 p22)
    let p24 := fun hu => cl308 hu p23
    let p25 := fun hu => cl366 hu
    let p26 := of_not_ne (fun hu => cl70 p24 p25 hu)
    let p27 := fun hu => cl307 p26 hu
    let p28 := of_not_ne (fun hu => cl82 hu p20 p27)
    let p29 := fun hu => cl317 p28 hu
    let p30 := fun hu => cl337 hu a0
    let p31 := of_not_ne (fun hu => cl102 p29 hu p30)
    let p32 := fun hu => cl333 p31 hu
    let p33 := fun hu => cl293 hu p28
    let p34 := fun hu => cl364 hu
    let p35 := of_not_ne (fun hu => cl62 p33 p34 hu)
    let p36 := fun hu => cl298 p35 hu
    let p37 := of_not_ne (fun hu => cl122 hu p32 p36)
    let p38 := fun hu => cl399 hu p37
    let p39 := fun hu => cl400 hu p38 a2
    let p40 := of_not_ne (fun hu => cl6 p13 p39 hu)
    let p41 := fun hu => cl166 p40 hu
    let p42 := of_not_ne (fun hu => cl46 hu p0 p41)
    let p43 := fun hu => cl152 hu p42
    let p44 := fun hu => cl163 p40 hu
    let p45 := of_not_ne (fun hu => cl22 p38 hu p44)
    let p46 := fun hu => cl147 hu p45
    let p47 := fun hu => cl212 hu p37
    let p48 := fun hu => cl359 hu
    let p49 := of_not_ne (fun hu => cl30 p47 p48 hu)
    let p50 := fun hu => cl151 hu p49
    cl2 p43 p46 p50
  have cl402 : col 26 = 0 → col 20 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl341 a0 hu
    let p1 := fun hu => cl376 hu
    let p2 := of_not_ne (fun hu => cl126 p0 p1 hu)
    let p3 := fun hu => cl289 hu p2
    let p4 := of_not_ne (fun hu => cl58 a2 hu p3)
    let p5 := fun hu => cl338 a0 hu
    let p6 := fun hu => cl386 hu p5 p3
    let p7 := of_not_ne (fun hu => cl82 p6 hu a1)
    cl282 p4 p7
  have cl403 : col 30 = 0 → col 33 = 1 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl362 hu
    let p1 := fun hu => cl370 hu
    let p2 := fun hu => cl365 hu
    let p3 := fun hu => cl296 hu a0
    let p4 := fun hu => cl364 hu
    let p5 := of_not_ne (fun hu => cl62 p3 p4 hu)
    let p6 := fun hu => cl295 p5 hu
    let p7 := fun hu => cl377 hu
    let p8 := fun hu => cl401 hu a1 a2
    let p9 := of_not_ne (fun hu => cl130 hu p7 p8)
    let p10 := fun hu => cl290 hu p9
    let p11 := fun hu => cl402 hu p6 p10
    let p12 := fun hu => cl345 hu a1
    let p13 := of_not_ne (fun hu => cl106 p11 p12 hu)
    let p14 := fun hu => cl304 hu p13
    let p15 := of_not_ne (fun hu => cl66 hu p2 p14)
    let p16 := fun hu => cl299 p15 hu
    let p17 := fun hu => cl330 hu a1
    let p18 := of_not_ne (fun hu => cl90 p16 p17 hu)
    let p19 := fun hu => cl328 p18 hu
    let p20 := of_not_ne (fun hu => cl98 hu p1 p19)
    let p21 := fun hu => cl167 hu p20
    let p22 := fun hu => cl399 hu a0
    let p23 := fun hu => cl400 hu p22 a2
    let p24 := of_not_ne (fun hu => cl6 p21 p23 hu)
    let p25 := fun hu => cl166 p24 hu
    let p26 := of_not_ne (fun hu => cl46 hu p0 p25)
    let p27 := fun hu => cl152 hu p26
    let p28 := fun hu => cl163 p24 hu
    let p29 := of_not_ne (fun hu => cl22 p22 hu p28)
    let p30 := fun hu => cl147 hu p29
    let p31 := fun hu => cl212 hu a0
    let p32 := fun hu => cl359 hu
    let p33 := of_not_ne (fun hu => cl30 p31 p32 hu)
    let p34 := fun hu => cl151 hu p33
    cl2 p27 p30 p34
  have cl404 : col 29 = 2 → col 1 ≠ 0 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl362 hu
    let p1 := fun hu => cl358 hu
    let p2 := fun hu => cl208 hu a0
    let p3 := of_not_ne (fun hu => cl26 hu p1 p2)
    let p4 := fun hu => cl197 hu p3
    let p5 := fun hu => cl400 hu p4 a2
    let p6 := of_not_ne (fun hu => cl6 a1 p5 hu)
    let p7 := fun hu => cl166 p6 hu
    let p8 := of_not_ne (fun hu => cl46 hu p0 p7)
    let p9 := fun hu => cl152 hu p8
    let p10 := fun hu => cl163 p6 hu
    let p11 := of_not_ne (fun hu => cl22 p4 hu p10)
    let p12 := fun hu => cl147 hu p11
    let p13 := fun hu => cl157 hu a0
    cl2 p9 p12 p13
  have cl405 : col 25 = 1 → col 20 ≠ 2 → col 30 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl318 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu p0 a1)
    let p2 := fun hu => cl293 hu p1
    let p3 := fun hu => cl364 hu
    let p4 := fun hu => cl333 a0 hu
    let p5 := of_not_ne (fun hu => cl122 a2 p4 hu)
    let p6 := fun hu => cl298 hu p5
    cl62 p2 p3 p6
  have cl406 : col 25 = 2 → col 29 ≠ 2 → col 30 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl363 hu
    let p1 := fun hu => cl277 hu a0
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl278 p2 hu
    let p4 := fun hu => cl334 a0 hu
    let p5 := of_not_ne (fun hu => cl122 a2 hu p4)
    let p6 := fun hu => cl348 hu p5
    cl118 p3 p6 a1
  have cl407 : col 26 = 2 → col 33 = 1 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl366 hu
    let p1 := fun hu => cl377 hu
    let p2 := fun hu => cl401 hu a1 a2
    let p3 := of_not_ne (fun hu => cl130 hu p1 p2)
    let p4 := fun hu => cl335 hu p3
    let p5 := fun hu => cl370 hu
    let p6 := fun hu => cl365 hu
    let p7 := fun hu => cl304 hu a0
    let p8 := of_not_ne (fun hu => cl66 hu p6 p7)
    let p9 := fun hu => cl299 p8 hu
    let p10 := fun hu => cl330 hu a1
    let p11 := of_not_ne (fun hu => cl90 p9 p10 hu)
    let p12 := fun hu => cl328 p11 hu
    let p13 := of_not_ne (fun hu => cl98 hu p5 p12)
    let p14 := fun hu => cl167 hu p13
    let p15 := fun hu => cl404 hu p14 a2
    let p16 := fun hu => cl403 hu a1 a2
    let p17 := fun hu => cl406 hu p15 p16
    let p18 := of_not_ne (fun hu => cl102 p4 hu p17)
    let p19 := of_not_ne (fun hu => cl405 p18 hu p16)
    let p20 := fun hu => cl307 hu p19
    let p21 := of_not_ne (fun hu => cl70 hu p0 p20)
    let p22 := fun hu => cl308 p21 hu
    let p23 := fun hu => cl376 hu
    let p24 := fun hu => cl343 a0 hu
    let p25 := of_not_ne (fun hu => cl126 hu p23 p24)
    let p26 := fun hu => cl287 hu p25
    let p27 := fun hu => cl283 hu p19
    let p28 := of_not_ne (fun hu => cl58 p26 hu p27)
    let p29 := fun hu => cl285 p28 hu
    let p30 := fun hu => cl340 a0 hu
    cl114 p22 p29 p30
  have cl408 : col 33 = 1 → col 2 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl403 hu a0 a1
    let p1 := fun hu => cl377 hu
    let p2 := fun hu => cl401 hu a0 a1
    let p3 := of_not_ne (fun hu => cl130 hu p1 p2)
    let p4 := fun hu => cl335 hu p3
    let p5 := fun hu => cl345 hu a0
    let p6 := fun hu => cl407 hu a0 a1
    let p7 := of_not_ne (fun hu => cl106 hu p5 p6)
    let p8 := fun hu => cl290 hu p3
    let p9 := of_not_ne (fun hu => cl402 p7 hu p8)
    let p10 := fun hu => cl319 p9 hu
    let p11 := of_not_ne (fun hu => cl102 p4 hu p10)
    let p12 := fun hu => cl333 p11 hu
    let p13 := of_not_ne (fun hu => cl122 p0 p12 hu)
    let p14 := fun hu => cl384 p13 hu
    let p15 := fun hu => cl330 hu a0
    let p16 := fun hu => cl302 hu p7
    let p17 := fun hu => cl365 hu
    let p18 := of_not_ne (fun hu => cl66 p16 p17 hu)
    let p19 := fun hu => cl301 p18 hu
    let p20 := of_not_ne (fun hu => cl90 hu p15 p19)
    let p21 := fun hu => cl173 hu p20
    let p22 := of_not_ne (fun hu => cl10 p21 hu a1)
    let p23 := fun hu => cl159 hu p22
    let p24 := fun hu => cl326 p20 hu
    let p25 := fun hu => cl370 hu
    let p26 := of_not_ne (fun hu => cl98 p24 p25 hu)
    let p27 := fun hu => cl169 hu p26
    cl6 p14 p23 p27
  have cl409 : col 20 = 2 → col 33 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl366 hu
    let p1 := fun hu => cl307 hu a0
    let p2 := of_not_ne (fun hu => cl70 hu p0 p1)
    let p3 := fun hu => cl308 p2 hu
    let p4 := fun hu => cl323 hu a1
    let p5 := fun hu => cl369 hu
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl322 p6 hu
    let p8 := of_not_ne (fun hu => cl114 p3 hu p7)
    let p9 := fun hu => cl285 hu p8
    let p10 := fun hu => cl283 hu a0
    let p11 := of_not_ne (fun hu => cl58 hu p9 p10)
    let p12 := fun hu => cl287 p11 hu
    let p13 := fun hu => cl376 hu
    let p14 := fun hu => cl344 hu a1
    let p15 := fun hu => cl339 hu p8
    let p16 := of_not_ne (fun hu => cl106 p14 p15 hu)
    let p17 := fun hu => cl343 p16 hu
    cl126 p12 p13 p17
  have cl410 : col 1 = 0 → col 34 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl178 hu a1
    let p1 := fun hu => cl408 hu p0
    let p2 := fun hu => cl352 hu a1
    let p3 := of_not_ne (fun hu => cl134 hu p1 p2)
    let p4 := fun hu => cl329 hu p3
    let p5 := fun hu => cl158 a0 hu
    let p6 := of_not_ne (fun hu => cl10 p5 hu p0)
    let p7 := fun hu => cl174 p6 hu
    let p8 := fun hu => cl167 a0 hu
    let p9 := fun hu => cl370 hu
    let p10 := of_not_ne (fun hu => cl98 p8 p9 hu)
    let p11 := fun hu => cl328 hu p10
    cl90 p4 p7 p11
  have cl411 : col 14 = 0 → col 33 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl344 hu a1
    let p1 := fun hu => cl287 a0 hu
    let p2 := fun hu => cl376 hu
    let p3 := of_not_ne (fun hu => cl126 p1 p2 hu)
    let p4 := fun hu => cl343 hu p3
    let p5 := of_not_ne (fun hu => cl106 p0 hu p4)
    let p6 := fun hu => cl284 a0 hu
    let p7 := fun hu => cl323 hu a1
    let p8 := fun hu => cl369 hu
    let p9 := of_not_ne (fun hu => cl86 p7 p8 hu)
    let p10 := fun hu => cl322 p9 hu
    let p11 := of_not_ne (fun hu => cl114 p6 hu p10)
    cl339 p5 p11
  have cl412 : col 30 ≠ 0 → col 25 ≠ 0 → col 34 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl410 hu a2
    let p1 := fun hu => cl178 hu a2
    let p2 := fun hu => cl404 hu p0 p1
    let p3 := fun hu => cl406 hu p2 a0
    let p4 := of_not_ne (fun hu => cl102 a1 hu p3)
    let p5 := fun hu => cl408 hu p1
    let p6 := fun hu => cl352 hu a2
    let p7 := of_not_ne (fun hu => cl134 hu p5 p6)
    let p8 := fun hu => cl409 hu p7
    cl405 p4 p8 a0
  have cl413 : col 30 = 0 → col 34 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl362 hu
    let p1 := fun hu => cl410 hu a1
    let p2 := fun hu => cl399 hu a0
    let p3 := fun hu => cl178 hu a1
    let p4 := fun hu => cl400 hu p2 p3
    let p5 := of_not_ne (fun hu => cl6 p1 p4 hu)
    let p6 := fun hu => cl166 p5 hu
    let p7 := of_not_ne (fun hu => cl46 hu p0 p6)
    let p8 := fun hu => cl152 hu p7
    let p9 := fun hu => cl163 p5 hu
    let p10 := of_not_ne (fun hu => cl22 p2 hu p9)
    let p11 := fun hu => cl147 hu p10
    let p12 := fun hu => cl212 hu a0
    let p13 := fun hu => cl359 hu
    let p14 := of_not_ne (fun hu => cl30 p12 p13 hu)
    let p15 := fun hu => cl151 hu p14
    cl2 p8 p11 p15
  have cl414 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl178 hu a0
    let p1 := fun hu => cl408 hu p0
    let p2 := fun hu => cl352 hu a0
    let p3 := of_not_ne (fun hu => cl134 hu p1 p2)
    let p4 := fun hu => cl411 hu p3
    let p5 := fun hu => cl413 hu a0
    let p6 := of_not_ne (fun hu => cl412 p5 hu a0)
    let p7 := fun hu => cl317 hu p6
    let p8 := fun hu => cl409 hu p3
    let p9 := of_not_ne (fun hu => cl82 p7 hu p8)
    let p10 := fun hu => cl282 hu p9
    let p11 := fun hu => cl335 p6 hu
    let p12 := fun hu => cl377 hu
    let p13 := of_not_ne (fun hu => cl130 p11 p12 hu)
    let p14 := fun hu => cl292 hu p13
    cl58 p4 p10 p14
  have cl415 : col 34 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl378 hu
    let p1 := fun hu => cl414 hu
    cl138 a0 p0 p1
  have cl416 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl176 a0 hu
    cl415 p0
  have cl417 : col 33 = 0 → False := fun a0 =>
    let p0 := fun hu => cl350 a0 hu
    cl415 p0
  have cl418 : col 2 ≠ 2 → col 5 ≠ 0 → col 1 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl416 hu
    let p1 := of_not_ne (fun hu => cl10 p0 hu a0)
    let p2 := fun hu => cl174 p1 hu
    let p3 := fun hu => cl417 hu
    let p4 := fun hu => cl408 hu a0
    let p5 := of_not_ne (fun hu => cl134 p3 p4 hu)
    let p6 := fun hu => cl331 hu p5
    let p7 := of_not_ne (fun hu => cl90 hu p2 p6)
    let p8 := fun hu => cl370 hu
    let p9 := fun hu => cl400 hu a1 a0
    let p10 := of_not_ne (fun hu => cl6 a2 p9 hu)
    let p11 := fun hu => cl169 p10 hu
    let p12 := of_not_ne (fun hu => cl98 hu p8 p11)
    cl326 p7 p12
  have cl419 : col 5 = 2 → col 30 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl358 hu
    let p1 := fun hu => cl199 a0 hu
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl206 p2 hu
    let p4 := of_not_ne (fun hu => cl118 p3 hu a2)
    let p5 := fun hu => cl156 hu p4
    let p6 := fun hu => cl148 hu a0
    let p7 := of_not_ne (fun hu => cl2 hu p5 p6)
    let p8 := fun hu => cl149 p7 hu
    let p9 := fun hu => cl359 hu
    let p10 := fun hu => cl348 p4 hu
    let p11 := of_not_ne (fun hu => cl122 a1 p10 hu)
    let p12 := fun hu => cl214 hu p11
    cl30 p8 p9 p12
  have cl420 : col 5 ≠ 0 → col 1 ≠ 0 → col 5 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl22 a0 hu a2)
    let p1 := fun hu => cl162 hu p0
    let p2 := of_not_ne (fun hu => cl6 a1 p1 hu)
    let p3 := of_not_ne (fun hu => cl418 hu a0 a1)
    cl160 p2 p3
  have cl421 : col 1 ≠ 0 → col 5 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl416 hu
    let p1 := of_not_ne (fun hu => cl420 hu a0 a1)
    let p2 := fun hu => cl200 p1 hu
    let p3 := fun hu => cl393 hu
    let p4 := of_not_ne (fun hu => cl50 p2 p3 hu)
    let p5 := fun hu => cl172 hu p4
    let p6 := of_not_ne (fun hu => cl10 p0 hu p5)
    let p7 := fun hu => cl174 p6 hu
    let p8 := fun hu => cl417 hu
    let p9 := fun hu => cl408 hu p5
    let p10 := of_not_ne (fun hu => cl134 p8 p9 hu)
    let p11 := fun hu => cl331 hu p10
    let p12 := of_not_ne (fun hu => cl90 hu p7 p11)
    let p13 := fun hu => cl326 p12 hu
    let p14 := fun hu => cl370 hu
    let p15 := fun hu => cl159 hu p6
    let p16 := of_not_ne (fun hu => cl6 a0 p15 hu)
    let p17 := fun hu => cl169 p16 hu
    cl98 p13 p14 p17
  have cl422 : col 30 ≠ 0 → col 29 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl419 hu a0 a1
    let p1 := of_not_ne (fun hu => cl421 hu p0)
    let p2 := fun hu => cl387 hu p1
    let p3 := fun hu => cl406 hu a1 a0
    let p4 := of_not_ne (fun hu => cl102 p2 hu p3)
    let p5 := fun hu => cl384 hu p1
    let p6 := of_not_ne (fun hu => cl122 a0 hu p5)
    cl333 p4 p6
  have cl423 : col 20 = 0 → col 33 = 2 → col 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl369 hu
    let p1 := fun hu => cl325 hu a1
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl320 p2 hu
    let p4 := fun hu => cl281 hu a0
    let p5 := fun hu => cl402 hu a2 p4
    let p6 := fun hu => cl346 hu a1
    let p7 := of_not_ne (fun hu => cl106 p5 hu p6)
    let p8 := fun hu => cl339 p7 hu
    let p9 := fun hu => cl305 hu a0
    let p10 := fun hu => cl366 hu
    let p11 := of_not_ne (fun hu => cl70 p9 p10 hu)
    let p12 := fun hu => cl310 p11 hu
    cl114 p3 p8 p12
  have cl424 : col 33 = 2 → col 30 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl369 hu
    let p1 := fun hu => cl325 hu a0
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl320 p2 hu
    let p4 := fun hu => cl296 hu a1
    let p5 := fun hu => cl364 hu
    let p6 := of_not_ne (fun hu => cl62 p4 p5 hu)
    let p7 := fun hu => cl295 p6 hu
    let p8 := fun hu => cl377 hu
    let p9 := fun hu => cl332 hu a1
    let p10 := fun hu => cl423 hu a0 p7
    let p11 := of_not_ne (fun hu => cl82 p10 hu p7)
    let p12 := fun hu => cl318 p11 hu
    let p13 := of_not_ne (fun hu => cl102 p9 p12 hu)
    let p14 := fun hu => cl337 p13 hu
    let p15 := of_not_ne (fun hu => cl130 hu p8 p14)
    let p16 := fun hu => cl290 hu p15
    let p17 := fun hu => cl402 hu p7 p16
    let p18 := fun hu => cl346 hu a0
    let p19 := of_not_ne (fun hu => cl106 p17 hu p18)
    let p20 := fun hu => cl339 p19 hu
    let p21 := fun hu => cl282 hu p11
    let p22 := of_not_ne (fun hu => cl58 p16 p21 hu)
    let p23 := fun hu => cl286 p22 hu
    cl114 p3 p20 p23
  have cl425 : col 14 = 0 → col 30 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl281 a0 hu
    let p1 := fun hu => cl296 hu a1
    let p2 := fun hu => cl364 hu
    let p3 := of_not_ne (fun hu => cl62 p1 p2 hu)
    let p4 := fun hu => cl295 p3 hu
    let p5 := of_not_ne (fun hu => cl82 p0 hu p4)
    let p6 := fun hu => cl332 hu a1
    let p7 := fun hu => cl290 a0 hu
    let p8 := fun hu => cl377 hu
    let p9 := of_not_ne (fun hu => cl130 p7 p8 hu)
    let p10 := fun hu => cl337 hu p9
    let p11 := of_not_ne (fun hu => cl102 p6 hu p10)
    cl318 p5 p11
  have cl426 : col 30 = 0 → False := fun a0 =>
    let p0 := fun hu => cl365 hu
    let p1 := fun hu => cl296 hu a0
    let p2 := fun hu => cl364 hu
    let p3 := of_not_ne (fun hu => cl62 p1 p2 hu)
    let p4 := fun hu => cl295 p3 hu
    let p5 := fun hu => cl425 hu a0
    let p6 := fun hu => cl402 hu p4 p5
    let p7 := fun hu => cl417 hu
    let p8 := fun hu => cl424 hu a0
    let p9 := of_not_ne (fun hu => cl134 p7 hu p8)
    let p10 := fun hu => cl345 hu p9
    let p11 := of_not_ne (fun hu => cl106 p6 p10 hu)
    let p12 := fun hu => cl304 hu p11
    let p13 := of_not_ne (fun hu => cl66 hu p0 p12)
    let p14 := fun hu => cl330 hu p9
    let p15 := of_not_ne (fun hu => cl408 p9 hu)
    let p16 := fun hu => cl175 p15 hu
    let p17 := of_not_ne (fun hu => cl90 hu p14 p16)
    cl299 p13 p17
  have cl432 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := of_not_ne (fun hu => cl422 hu p0)
    cl426 p1
  have cl433 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl124 hu a0
    let p1 := fun hu => cl349 hu a0
    cl422 p0 p1
  have cl435 : col 13 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl363 hu
    let p1 := fun hu => cl432 hu
    cl54 a0 p0 p1
  have cl436 : col 30 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl426 hu
    let p1 := fun hu => cl433 hu
    cl122 p0 a0 p1
  have cl438 : col 25 = 0 → False := fun a0 =>
    let p0 := fun hu => cl275 hu a0
    cl435 p0
  have cl439 : col 25 = 1 → False := fun a0 =>
    let p0 := fun hu => cl333 a0 hu
    cl436 p0
  have cl440 : col 25 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl439 hu
    cl102 p0 p1 a0
  have cl441 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl319 a0 hu
    cl440 p0
  have cl442 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl337 hu a0
    cl440 p0
  have cl443 : col 32 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl377 hu
    let p1 := fun hu => cl442 hu
    cl130 a0 p0 p1
  have cl444 : col 14 = 0 → False := fun a0 =>
    let p0 := fun hu => cl290 a0 hu
    cl443 p0
  have cl445 : col 26 = 0 → False := fun a0 =>
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl444 hu
    cl402 a0 p0 p1
  have cl446 : col 33 = 1 → False := fun a0 =>
    let p0 := fun hu => cl365 hu
    let p1 := fun hu => cl445 hu
    let p2 := fun hu => cl345 hu a0
    let p3 := of_not_ne (fun hu => cl106 p1 p2 hu)
    let p4 := fun hu => cl304 hu p3
    let p5 := of_not_ne (fun hu => cl66 hu p0 p4)
    let p6 := fun hu => cl330 hu a0
    let p7 := of_not_ne (fun hu => cl408 a0 hu)
    let p8 := fun hu => cl175 p7 hu
    let p9 := of_not_ne (fun hu => cl90 hu p6 p8)
    cl299 p5 p9
  have cl447 : col 33 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl446 hu
    cl134 p0 p1 a0
  have cl448 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl325 a0 hu
    cl447 p0
  have cl450 : col 26 = 2 → False := fun a0 =>
    let p0 := fun hu => cl346 a0 hu
    cl447 p0
  have cl451 : col 21 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl369 hu
    let p1 := fun hu => cl448 hu
    cl86 a0 p0 p1
  have cl452 : col 26 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl450 hu
    cl106 p0 a0 p1
  have cl453 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl320 hu a0
    cl451 p0
  have cl454 : col 28 = 1 → False := fun a0 =>
    let p0 := fun hu => cl339 hu a0
    cl452 p0
  have cl455 : col 28 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl453 hu
    let p1 := fun hu => cl454 hu
    cl114 p0 p1 a0
  have cl456 : col 20 = 0 → False := fun a0 =>
    let p0 := fun hu => cl84 a0 hu
    let p1 := fun hu => cl423 a0 hu p0
    cl447 p1
  have cl457 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl286 a0 hu
    cl455 p0
  have cl459 : col 20 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl456 hu
    let p1 := fun hu => cl441 hu
    cl82 p0 a0 p1
  have cl460 : col 14 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl444 hu
    let p1 := fun hu => cl457 hu
    cl58 p0 a0 p1
  have cl462 : False := 
    let p0 := of_not_ne (fun hu => cl460 hu)
    let p1 := of_not_ne (fun hu => cl459 hu)
    cl282 p0 p1
  exact cl462
