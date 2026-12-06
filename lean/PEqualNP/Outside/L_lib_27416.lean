import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27416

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

end PEqualNP.Outside.L_lib_27416

open PEqualNP.Outside.L_lib_27416 in
theorem PEqualNP.Outside.L_lib_27416 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 7), (0, 22), (0, 23), (0, 26), (1, 10), (1, 23), (1, 28), (1, 32), (2, 13), (2, 22), (2, 24), (2, 29), (3, 19), (3, 20), (3, 25), (3, 32), (4, 8), (4, 18), (4, 28), (5, 8), (5, 27), (5, 28), (6, 13), (6, 19), (6, 24), (6, 25), (7, 14), (7, 19), (7, 28), (8, 30), (8, 34), (9, 28), (9, 30), (9, 34), (10, 12), (10, 17), (11, 15), (11, 20), (11, 21), (11, 27), (12, 13), (12, 25), (12, 29), (12, 32), (14, 16), (14, 22), (14, 24), (15, 18), (15, 31), (15, 33), (16, 23), (16, 26), (16, 28), (17, 22), (17, 23), (17, 29), (18, 20), (18, 34), (19, 26), (21, 28), (21, 30), (24, 26), (27, 30), (27, 33), (28, 31), (28, 33), (31, 34)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 1) (col0 28) (col0 n)
  have h : ∀ e ∈ [(0, 7), (0, 22), (0, 23), (0, 26), (1, 10), (1, 23), (1, 28), (1, 32), (2, 13), (2, 22), (2, 24), (2, 29), (3, 19), (3, 20), (3, 25), (3, 32), (4, 8), (4, 18), (4, 28), (5, 8), (5, 27), (5, 28), (6, 13), (6, 19), (6, 24), (6, 25), (7, 14), (7, 19), (7, 28), (8, 30), (8, 34), (9, 28), (9, 30), (9, 34), (10, 12), (10, 17), (11, 15), (11, 20), (11, 21), (11, 27), (12, 13), (12, 25), (12, 29), (12, 32), (14, 16), (14, 22), (14, 24), (15, 18), (15, 31), (15, 33), (16, 23), (16, 26), (16, 28), (17, 22), (17, 23), (17, 29), (18, 20), (18, 34), (19, 26), (21, 28), (21, 30), (24, 26), (27, 30), (27, 33), (28, 31), (28, 33), (31, 34)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 1) (col0 28) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 1 = 0 := perm_left (col0 1) (col0 28)
  have cv0 : col 28 = 1 := perm_right (col0 1) (col0 28) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e66 := (peel h).1
  have cl0 : col 1 ≠ 0 → False := fun h => h cu0
  have cl1 : col 28 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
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
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl124 : col 30 = 0 → col 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 0 = 0 → col 7 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl144 : col 0 = 2 → col 7 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl145 : col 0 = 0 → col 22 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl146 : col 0 = 1 → col 22 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl147 : col 0 = 2 → col 22 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl149 : col 0 = 1 → col 23 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl150 : col 0 = 2 → col 23 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl151 : col 0 = 0 → col 26 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl152 : col 0 = 1 → col 26 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl153 : col 0 = 2 → col 26 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl154 : col 1 = 0 → col 10 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl157 : col 1 = 0 → col 23 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl163 : col 1 = 0 → col 32 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl166 : col 2 = 0 → col 13 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl167 : col 2 = 1 → col 13 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl168 : col 2 = 2 → col 13 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl169 : col 2 = 0 → col 22 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl170 : col 2 = 1 → col 22 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl171 : col 2 = 2 → col 22 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl172 : col 2 = 0 → col 24 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl173 : col 2 = 1 → col 24 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl174 : col 2 = 2 → col 24 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl175 : col 2 = 0 → col 29 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl176 : col 2 = 1 → col 29 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl177 : col 2 = 2 → col 29 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl178 : col 3 = 0 → col 19 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl180 : col 3 = 2 → col 19 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl182 : col 3 = 1 → col 20 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl184 : col 3 = 0 → col 25 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl186 : col 3 = 2 → col 25 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl189 : col 3 = 2 → col 32 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl190 : col 4 = 0 → col 8 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl192 : col 4 = 2 → col 8 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl193 : col 4 = 0 → col 18 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl195 : col 4 = 2 → col 18 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl197 : col 4 = 1 → col 28 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl199 : col 5 = 0 → col 8 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl201 : col 5 = 2 → col 8 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl202 : col 5 = 0 → col 27 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl204 : col 5 = 2 → col 27 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl206 : col 5 = 1 → col 28 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl208 : col 6 = 0 → col 13 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl209 : col 6 = 1 → col 13 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl210 : col 6 = 2 → col 13 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl211 : col 6 = 0 → col 19 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl212 : col 6 = 1 → col 19 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl213 : col 6 = 2 → col 19 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl214 : col 6 = 0 → col 24 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl216 : col 6 = 2 → col 24 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl218 : col 6 = 1 → col 25 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl219 : col 6 = 2 → col 25 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl220 : col 7 = 0 → col 14 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl222 : col 7 = 2 → col 14 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl223 : col 7 = 0 → col 19 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl225 : col 7 = 2 → col 19 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl227 : col 7 = 1 → col 28 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl229 : col 8 = 0 → col 30 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl230 : col 8 = 1 → col 30 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl231 : col 8 = 2 → col 30 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl232 : col 8 = 0 → col 34 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl233 : col 8 = 1 → col 34 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl234 : col 8 = 2 → col 34 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl236 : col 9 = 1 → col 28 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl238 : col 9 = 0 → col 30 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl240 : col 9 = 2 → col 30 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl241 : col 9 = 0 → col 34 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl243 : col 9 = 2 → col 34 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl245 : col 10 = 1 → col 12 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl246 : col 10 = 2 → col 12 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl248 : col 10 = 1 → col 17 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl249 : col 10 = 2 → col 17 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl250 : col 11 = 0 → col 15 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl251 : col 11 = 1 → col 15 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl252 : col 11 = 2 → col 15 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl253 : col 11 = 0 → col 20 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl255 : col 11 = 2 → col 20 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl256 : col 11 = 0 → col 21 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl258 : col 11 = 2 → col 21 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl259 : col 11 = 0 → col 27 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl260 : col 11 = 1 → col 27 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl261 : col 11 = 2 → col 27 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl262 : col 12 = 0 → col 13 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl263 : col 12 = 1 → col 13 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl264 : col 12 = 2 → col 13 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl265 : col 12 = 0 → col 25 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl266 : col 12 = 1 → col 25 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl267 : col 12 = 2 → col 25 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl268 : col 12 = 0 → col 29 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl269 : col 12 = 1 → col 29 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl270 : col 12 = 2 → col 29 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl272 : col 12 = 1 → col 32 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl274 : col 14 = 0 → col 16 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl276 : col 14 = 2 → col 16 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl278 : col 14 = 1 → col 22 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl279 : col 14 = 2 → col 22 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl280 : col 14 = 0 → col 24 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl281 : col 14 = 1 → col 24 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl282 : col 14 = 2 → col 24 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl283 : col 15 = 0 → col 18 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl284 : col 15 = 1 → col 18 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl285 : col 15 = 2 → col 18 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl286 : col 15 = 0 → col 31 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl288 : col 15 = 2 → col 31 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl289 : col 15 = 0 → col 33 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl291 : col 15 = 2 → col 33 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl294 : col 16 = 2 → col 23 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl295 : col 16 = 0 → col 26 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl297 : col 16 = 2 → col 26 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl299 : col 16 = 1 → col 28 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl301 : col 17 = 0 → col 22 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl303 : col 17 = 2 → col 22 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl305 : col 17 = 1 → col 23 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl306 : col 17 = 2 → col 23 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl307 : col 17 = 0 → col 29 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl308 : col 17 = 1 → col 29 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl309 : col 17 = 2 → col 29 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl310 : col 18 = 0 → col 20 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl312 : col 18 = 2 → col 20 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl313 : col 18 = 0 → col 34 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl314 : col 18 = 1 → col 34 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl315 : col 18 = 2 → col 34 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl317 : col 19 = 1 → col 26 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl318 : col 19 = 2 → col 26 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl320 : col 21 = 1 → col 28 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl322 : col 21 = 0 → col 30 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl324 : col 21 = 2 → col 30 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl325 : col 24 = 0 → col 26 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl326 : col 24 = 1 → col 26 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl327 : col 24 = 2 → col 26 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl328 : col 27 = 0 → col 30 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl329 : col 27 = 1 → col 30 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl330 : col 27 = 2 → col 30 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl331 : col 27 = 0 → col 33 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl333 : col 27 = 2 → col 33 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl335 : col 28 = 1 → col 31 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl338 : col 28 = 1 → col 33 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl340 : col 31 = 0 → col 34 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl342 : col 31 = 2 → col 34 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl347 : col 10 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl154 p0 a0
  have cl348 : col 23 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl157 p0 a0
  have cl349 : col 32 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl163 p0 a0
  have cl350 : col 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl197 a0 p0
  have cl351 : col 5 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl206 a0 p0
  have cl352 : col 7 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl227 a0 p0
  have cl353 : col 9 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl236 a0 p0
  have cl354 : col 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl299 a0 p0
  have cl355 : col 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl320 a0 p0
  have cl356 : col 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl335 p0 a0
  have cl357 : col 33 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl338 p0 a0
  have cl358 : col 24 = 1 → col 26 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl352 hu
    let p1 := fun hu => cl354 hu
    let p2 := fun hu => cl297 hu a1
    let p3 := of_not_ne (fun hu => cl66 hu p1 p2)
    let p4 := fun hu => cl274 hu p3
    let p5 := fun hu => cl281 hu a0
    let p6 := of_not_ne (fun hu => cl58 p4 p5 hu)
    let p7 := fun hu => cl222 hu p6
    let p8 := of_not_ne (fun hu => cl30 hu p0 p7)
    let p9 := fun hu => cl142 hu p8
    let p10 := fun hu => cl173 hu a0
    let p11 := of_not_ne (fun hu => cl10 hu p10 a2)
    let p12 := fun hu => cl169 p11 hu
    let p13 := fun hu => cl279 p6 hu
    let p14 := of_not_ne (fun hu => cl90 p12 hu p13)
    let p15 := fun hu => cl146 hu p14
    let p16 := fun hu => cl153 hu a1
    cl2 p9 p15 p16
  have cl359 : col 26 = 2 → col 2 ≠ 2 → col 3 = 0 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl358 hu a0 a1
    let p1 := fun hu => cl327 hu a0
    let p2 := of_not_ne (fun hu => cl98 hu p0 p1)
    let p3 := fun hu => cl172 hu p2
    let p4 := of_not_ne (fun hu => cl10 p3 hu a1)
    let p5 := fun hu => cl167 p4 hu
    let p6 := fun hu => cl214 hu p2
    let p7 := fun hu => cl178 a2 hu
    let p8 := fun hu => cl318 hu a0
    let p9 := of_not_ne (fun hu => cl78 p7 hu p8)
    let p10 := fun hu => cl212 hu p9
    let p11 := of_not_ne (fun hu => cl26 p6 p10 hu)
    let p12 := fun hu => cl210 p11 hu
    let p13 := of_not_ne (fun hu => cl54 hu p5 p12)
    let p14 := fun hu => cl262 hu p13
    let p15 := fun hu => cl184 a2 hu
    let p16 := fun hu => cl219 p11 hu
    let p17 := of_not_ne (fun hu => cl102 p15 hu p16)
    let p18 := fun hu => cl266 hu p17
    cl50 p14 p18 a3
  have cl360 : col 24 = 0 → col 26 ≠ 2 → col 17 ≠ 2 → col 2 ≠ 2 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl172 hu a0
    let p1 := of_not_ne (fun hu => cl10 p0 hu a3)
    let p2 := fun hu => cl170 p1 hu
    let p3 := fun hu => cl352 hu
    let p4 := fun hu => cl325 a0 hu
    let p5 := of_not_ne (fun hu => cl106 p4 hu a1)
    let p6 := fun hu => cl317 hu p5
    let p7 := of_not_ne (fun hu => cl78 a4 p6 hu)
    let p8 := fun hu => cl225 hu p7
    let p9 := of_not_ne (fun hu => cl30 hu p3 p8)
    let p10 := fun hu => cl142 hu p9
    let p11 := fun hu => cl152 hu p5
    let p12 := of_not_ne (fun hu => cl2 p10 p11 hu)
    let p13 := fun hu => cl147 p12 hu
    let p14 := of_not_ne (fun hu => cl90 hu p2 p13)
    let p15 := fun hu => cl301 hu p14
    let p16 := fun hu => cl348 hu
    let p17 := fun hu => cl150 p12 hu
    let p18 := of_not_ne (fun hu => cl94 p16 hu p17)
    let p19 := fun hu => cl305 hu p18
    cl70 p15 p19 a2
  have cl361 : col 24 = 1 → col 26 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl326 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu p0 a1)
    let p2 := fun hu => cl151 hu p1
    let p3 := fun hu => cl348 hu
    let p4 := fun hu => cl295 hu p1
    let p5 := fun hu => cl354 hu
    let p6 := of_not_ne (fun hu => cl66 p4 p5 hu)
    let p7 := fun hu => cl294 p6 hu
    let p8 := of_not_ne (fun hu => cl94 p3 hu p7)
    let p9 := fun hu => cl149 hu p8
    let p10 := of_not_ne (fun hu => cl2 p2 p9 hu)
    let p11 := fun hu => cl281 hu a0
    let p12 := fun hu => cl276 hu p6
    let p13 := of_not_ne (fun hu => cl58 hu p11 p12)
    let p14 := fun hu => cl220 hu p13
    let p15 := fun hu => cl352 hu
    let p16 := of_not_ne (fun hu => cl30 p14 p15 hu)
    cl144 p10 p16
  have cl362 : col 7 = 2 → col 26 ≠ 2 → col 19 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl348 hu
    let p1 := fun hu => cl225 a0 hu
    let p2 := of_not_ne (fun hu => cl78 a2 hu p1)
    let p3 := fun hu => cl317 p2 hu
    let p4 := of_not_ne (fun hu => cl106 hu p3 a1)
    let p5 := fun hu => cl151 hu p4
    let p6 := fun hu => cl144 hu a0
    let p7 := of_not_ne (fun hu => cl2 p5 hu p6)
    let p8 := fun hu => cl149 p7 hu
    let p9 := fun hu => cl295 hu p4
    let p10 := fun hu => cl354 hu
    let p11 := of_not_ne (fun hu => cl66 p9 p10 hu)
    let p12 := fun hu => cl294 p11 hu
    cl94 p0 p8 p12
  have cl363 : col 0 = 1 → col 26 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl152 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu p0 a1)
    let p2 := fun hu => cl295 hu p1
    let p3 := fun hu => cl354 hu
    let p4 := fun hu => cl348 hu
    let p5 := fun hu => cl149 a0 hu
    let p6 := of_not_ne (fun hu => cl94 p4 p5 hu)
    let p7 := fun hu => cl294 hu p6
    cl66 p2 p3 p7
  have cl364 : col 26 ≠ 2 → col 17 ≠ 2 → col 19 ≠ 0 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl352 hu
    let p1 := fun hu => cl362 hu a0 a2
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl220 p2 hu
    let p4 := fun hu => cl360 hu a0 a1 a3 a2
    let p5 := fun hu => cl361 hu a0
    let p6 := of_not_ne (fun hu => cl98 p4 p5 hu)
    let p7 := fun hu => cl282 hu p6
    let p8 := of_not_ne (fun hu => cl58 p3 hu p7)
    let p9 := fun hu => cl278 p8 hu
    let p10 := fun hu => cl142 hu p2
    let p11 := fun hu => cl363 hu a0
    let p12 := of_not_ne (fun hu => cl2 p10 p11 hu)
    let p13 := fun hu => cl147 p12 hu
    let p14 := of_not_ne (fun hu => cl90 hu p9 p13)
    let p15 := fun hu => cl301 hu p14
    let p16 := fun hu => cl348 hu
    let p17 := fun hu => cl150 p12 hu
    let p18 := of_not_ne (fun hu => cl94 p16 hu p17)
    let p19 := fun hu => cl305 hu p18
    cl70 p15 p19 a1
  have cl365 : col 29 = 2 → col 3 = 0 → col 12 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl177 hu a0
    let p1 := fun hu => cl359 hu p0 a1 a2
    let p2 := fun hu => cl309 hu a0
    let p3 := fun hu => cl178 a1 hu
    cl364 p1 p2 p3 p0
  have cl366 : col 2 = 0 → col 22 ≠ 2 → col 14 ≠ 0 → col 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl169 a0 hu
    let p1 := of_not_ne (fun hu => cl90 p0 hu a1)
    let p2 := fun hu => cl278 hu p1
    let p3 := fun hu => cl172 a0 hu
    let p4 := of_not_ne (fun hu => cl98 p3 a3 hu)
    let p5 := fun hu => cl282 hu p4
    cl58 a2 p2 p5
  have cl367 : col 2 ≠ 2 → col 26 ≠ 2 → col 3 = 0 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl347 hu
    let p1 := fun hu => cl178 a2 hu
    let p2 := of_not_ne (fun hu => cl364 a1 hu p1 a0)
    let p3 := fun hu => cl249 hu p2
    let p4 := of_not_ne (fun hu => cl42 p0 hu p3)
    let p5 := fun hu => cl245 p4 hu
    let p6 := of_not_ne (fun hu => cl50 hu p5 a3)
    let p7 := fun hu => cl303 p2 hu
    let p8 := fun hu => cl352 hu
    let p9 := fun hu => cl362 hu a1 p1
    let p10 := of_not_ne (fun hu => cl30 hu p8 p9)
    let p11 := fun hu => cl220 p10 hu
    let p12 := fun hu => cl361 hu a1
    let p13 := fun hu => cl366 hu p7 p11 p12
    let p14 := of_not_ne (fun hu => cl10 p13 hu a0)
    let p15 := fun hu => cl176 p14 hu
    let p16 := fun hu => cl365 hu a2 a3
    let p17 := of_not_ne (fun hu => cl118 hu p15 p16)
    cl268 p6 p17
  have cl368 : col 26 ≠ 2 → col 3 = 0 → col 12 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl361 hu a0
    let p1 := of_not_ne (fun hu => cl367 hu a0 a1 a2)
    let p2 := fun hu => cl174 p1 hu
    let p3 := of_not_ne (fun hu => cl98 hu p0 p2)
    let p4 := fun hu => cl214 hu p3
    let p5 := fun hu => cl178 a1 hu
    let p6 := fun hu => cl325 p3 hu
    let p7 := of_not_ne (fun hu => cl106 p6 hu a0)
    let p8 := fun hu => cl317 hu p7
    let p9 := of_not_ne (fun hu => cl78 p5 p8 hu)
    let p10 := fun hu => cl213 hu p9
    let p11 := of_not_ne (fun hu => cl26 p4 hu p10)
    let p12 := fun hu => cl209 p11 hu
    let p13 := fun hu => cl168 p1 hu
    let p14 := of_not_ne (fun hu => cl54 hu p12 p13)
    let p15 := fun hu => cl262 hu p14
    let p16 := of_not_ne (fun hu => cl50 p15 hu a2)
    let p17 := fun hu => cl269 p16 hu
    let p18 := fun hu => cl365 hu a1 a2
    let p19 := of_not_ne (fun hu => cl118 hu p17 p18)
    let p20 := fun hu => cl307 hu p19
    let p21 := fun hu => cl348 hu
    let p22 := fun hu => cl352 hu
    let p23 := fun hu => cl362 hu a0 p5
    let p24 := of_not_ne (fun hu => cl30 hu p22 p23)
    let p25 := fun hu => cl142 hu p24
    let p26 := fun hu => cl363 hu a0
    let p27 := of_not_ne (fun hu => cl2 p25 p26 hu)
    let p28 := fun hu => cl150 p27 hu
    let p29 := of_not_ne (fun hu => cl94 p21 hu p28)
    let p30 := fun hu => cl305 hu p29
    let p31 := fun hu => cl347 hu
    let p32 := fun hu => cl245 hu p16
    let p33 := of_not_ne (fun hu => cl42 p31 p32 hu)
    let p34 := fun hu => cl249 p33 hu
    cl70 p20 p30 p34
  have cl369 : col 12 = 1 → col 6 ≠ 1 → col 13 ≠ 2 → col 25 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl263 a0 hu
    let p1 := of_not_ne (fun hu => cl54 hu p0 a2)
    let p2 := fun hu => cl208 hu p1
    let p3 := fun hu => cl266 a0 hu
    let p4 := of_not_ne (fun hu => cl102 a3 p3 hu)
    let p5 := fun hu => cl219 hu p4
    cl26 p2 a1 p5
  have cl370 : col 22 = 1 → col 26 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl146 hu a0
    let p1 := fun hu => cl153 hu a1
    let p2 := of_not_ne (fun hu => cl2 hu p0 p1)
    let p3 := fun hu => cl142 p2 hu
    let p4 := fun hu => cl352 hu
    let p5 := of_not_ne (fun hu => cl30 p3 p4 hu)
    let p6 := fun hu => cl354 hu
    let p7 := fun hu => cl297 hu a1
    let p8 := of_not_ne (fun hu => cl66 hu p6 p7)
    let p9 := fun hu => cl274 hu p8
    let p10 := fun hu => cl278 hu a0
    let p11 := of_not_ne (fun hu => cl58 p9 p10 hu)
    cl222 p5 p11
  have cl371 : col 3 = 0 → col 12 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl368 hu a0 a1)
    let p1 := fun hu => cl370 hu p0
    let p2 := of_not_ne (fun hu => cl359 p0 hu a0 a1)
    let p3 := fun hu => cl171 p2 hu
    let p4 := of_not_ne (fun hu => cl90 hu p1 p3)
    let p5 := fun hu => cl301 hu p4
    let p6 := fun hu => cl178 a0 hu
    let p7 := fun hu => cl318 hu p0
    let p8 := of_not_ne (fun hu => cl78 p6 hu p7)
    let p9 := fun hu => cl212 hu p8
    let p10 := fun hu => cl168 p2 hu
    let p11 := fun hu => cl184 a0 hu
    let p12 := fun hu => cl369 hu p9 p10 p11
    let p13 := of_not_ne (fun hu => cl50 hu p12 a1)
    let p14 := fun hu => cl268 p13 hu
    let p15 := fun hu => cl365 hu a0 a1
    let p16 := of_not_ne (fun hu => cl118 p14 hu p15)
    let p17 := fun hu => cl308 hu p16
    let p18 := of_not_ne (fun hu => cl70 p5 p17 hu)
    let p19 := fun hu => cl348 hu
    let p20 := fun hu => cl145 hu p4
    let p21 := fun hu => cl153 hu p0
    let p22 := of_not_ne (fun hu => cl2 p20 hu p21)
    let p23 := fun hu => cl149 p22 hu
    let p24 := of_not_ne (fun hu => cl94 p19 p23 hu)
    cl306 p18 p24
  have cl372 : col 11 = 0 → col 27 ≠ 2 → col 30 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl259 a0 hu
    let p1 := of_not_ne (fun hu => cl110 p0 hu a1)
    let p2 := fun hu => cl329 p1 hu
    let p3 := fun hu => cl256 a0 hu
    let p4 := fun hu => cl355 hu
    let p5 := of_not_ne (fun hu => cl86 p3 p4 hu)
    let p6 := fun hu => cl324 p5 hu
    cl122 a2 p2 p6
  have cl373 : col 22 = 0 → col 17 ≠ 2 → col 6 ≠ 1 → col 29 ≠ 0 → col 13 ≠ 0 → col 26 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl301 hu a0
    let p1 := of_not_ne (fun hu => cl70 p0 hu a1)
    let p2 := fun hu => cl308 p1 hu
    let p3 := of_not_ne (fun hu => cl118 a3 p2 hu)
    let p4 := fun hu => cl177 hu p3
    let p5 := fun hu => cl358 hu a5 p4
    let p6 := fun hu => cl327 hu a5
    let p7 := of_not_ne (fun hu => cl98 hu p5 p6)
    let p8 := fun hu => cl214 hu p7
    let p9 := of_not_ne (fun hu => cl26 p8 a2 hu)
    let p10 := fun hu => cl169 hu a0
    let p11 := of_not_ne (fun hu => cl10 p10 hu p4)
    let p12 := fun hu => cl167 p11 hu
    let p13 := of_not_ne (fun hu => cl54 a4 p12 hu)
    cl210 p9 p13
  have cl374 : col 2 ≠ 2 → col 6 ≠ 1 → col 13 ≠ 0 → col 26 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl358 hu a3 a0
    let p1 := fun hu => cl327 hu a3
    let p2 := of_not_ne (fun hu => cl98 hu p0 p1)
    let p3 := fun hu => cl172 hu p2
    let p4 := of_not_ne (fun hu => cl10 p3 hu a0)
    let p5 := fun hu => cl167 p4 hu
    let p6 := fun hu => cl214 hu p2
    let p7 := of_not_ne (fun hu => cl26 p6 a1 hu)
    let p8 := fun hu => cl210 p7 hu
    cl54 a2 p5 p8
  have cl375 : col 12 = 0 → col 26 = 2 → col 25 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl348 hu
    let p1 := fun hu => cl370 hu a1
    let p2 := fun hu => cl265 a0 hu
    let p3 := of_not_ne (fun hu => cl102 p2 hu a2)
    let p4 := fun hu => cl218 hu p3
    let p5 := fun hu => cl262 a0 hu
    let p6 := of_not_ne (fun hu => cl374 hu p4 p5 a1)
    let p7 := fun hu => cl171 p6 hu
    let p8 := of_not_ne (fun hu => cl90 hu p1 p7)
    let p9 := fun hu => cl145 hu p8
    let p10 := fun hu => cl153 hu a1
    let p11 := of_not_ne (fun hu => cl2 p9 hu p10)
    let p12 := fun hu => cl149 p11 hu
    let p13 := fun hu => cl268 a0 hu
    let p14 := of_not_ne (fun hu => cl373 p8 hu p4 p13 p5 a1)
    let p15 := fun hu => cl306 p14 hu
    cl94 p0 p12 p15
  have cl376 : col 22 = 0 → col 17 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl348 hu
    let p1 := fun hu => cl145 hu a0
    let p2 := of_not_ne (fun hu => cl2 p1 hu a2)
    let p3 := fun hu => cl149 p2 hu
    let p4 := fun hu => cl301 hu a0
    let p5 := of_not_ne (fun hu => cl70 p4 a1 hu)
    let p6 := fun hu => cl306 p5 hu
    cl94 p0 p3 p6
  have cl377 : col 26 = 2 → col 3 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl347 hu
    let p1 := fun hu => cl186 a1 hu
    let p2 := fun hu => cl375 hu a0 p1
    let p3 := fun hu => cl349 hu
    let p4 := fun hu => cl189 a1 hu
    let p5 := of_not_ne (fun hu => cl130 p3 hu p4)
    let p6 := fun hu => cl272 hu p5
    let p7 := of_not_ne (fun hu => cl50 p2 p6 hu)
    let p8 := fun hu => cl246 hu p7
    let p9 := of_not_ne (fun hu => cl42 p0 hu p8)
    let p10 := fun hu => cl248 p9 hu
    let p11 := fun hu => cl153 hu a0
    let p12 := fun hu => cl376 hu p10 p11
    let p13 := fun hu => cl370 hu a0
    let p14 := of_not_ne (fun hu => cl90 p12 p13 hu)
    let p15 := fun hu => cl171 hu p14
    let p16 := fun hu => cl358 hu a0 p15
    let p17 := fun hu => cl327 hu a0
    let p18 := of_not_ne (fun hu => cl98 hu p16 p17)
    let p19 := fun hu => cl172 hu p18
    let p20 := of_not_ne (fun hu => cl10 p19 hu p15)
    let p21 := fun hu => cl303 hu p14
    let p22 := of_not_ne (fun hu => cl70 hu p10 p21)
    let p23 := fun hu => cl307 p22 hu
    let p24 := fun hu => cl270 p7 hu
    let p25 := of_not_ne (fun hu => cl118 p23 hu p24)
    cl176 p20 p25
  have cl378 : col 12 = 2 → col 29 ≠ 0 → col 6 ≠ 0 → col 2 ≠ 2 → col 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl270 a0 hu
    let p1 := of_not_ne (fun hu => cl118 a1 hu p0)
    let p2 := fun hu => cl176 hu p1
    let p3 := of_not_ne (fun hu => cl10 hu p2 a3)
    let p4 := fun hu => cl166 p3 hu
    let p5 := fun hu => cl264 a0 hu
    let p6 := of_not_ne (fun hu => cl54 p4 hu p5)
    let p7 := fun hu => cl209 hu p6
    let p8 := fun hu => cl172 p3 hu
    let p9 := of_not_ne (fun hu => cl98 p8 a4 hu)
    let p10 := fun hu => cl216 hu p9
    cl26 a2 p7 p10
  have cl379 : col 12 = 0 → col 22 = 2 → col 3 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl186 a2 hu
    let p1 := fun hu => cl375 a0 hu p0
    let p2 := fun hu => cl361 hu p1
    let p3 := fun hu => cl303 hu a1
    let p4 := fun hu => cl171 hu a1
    let p5 := of_not_ne (fun hu => cl364 p1 p3 hu p4)
    let p6 := fun hu => cl211 hu p5
    let p7 := fun hu => cl265 a0 hu
    let p8 := of_not_ne (fun hu => cl102 p7 hu p0)
    let p9 := fun hu => cl218 hu p8
    let p10 := of_not_ne (fun hu => cl26 p6 p9 hu)
    let p11 := fun hu => cl216 p10 hu
    let p12 := of_not_ne (fun hu => cl98 hu p2 p11)
    let p13 := fun hu => cl172 hu p12
    let p14 := fun hu => cl262 a0 hu
    let p15 := fun hu => cl210 p10 hu
    let p16 := of_not_ne (fun hu => cl54 p14 hu p15)
    let p17 := fun hu => cl167 hu p16
    cl10 p13 p17 p4
  have cl380 : col 22 = 2 → col 3 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl379 hu a0 a1
    let p1 := fun hu => cl349 hu
    let p2 := fun hu => cl189 a1 hu
    let p3 := of_not_ne (fun hu => cl130 p1 hu p2)
    let p4 := fun hu => cl272 hu p3
    let p5 := of_not_ne (fun hu => cl50 p0 p4 hu)
    let p6 := fun hu => cl377 hu a1
    let p7 := fun hu => cl303 hu a0
    let p8 := fun hu => cl171 hu a0
    let p9 := of_not_ne (fun hu => cl364 p6 p7 hu p8)
    let p10 := fun hu => cl211 hu p9
    let p11 := fun hu => cl361 hu p6
    let p12 := of_not_ne (fun hu => cl378 p5 hu p10 p8 p11)
    let p13 := fun hu => cl307 hu p12
    let p14 := fun hu => cl347 hu
    let p15 := fun hu => cl246 hu p5
    let p16 := of_not_ne (fun hu => cl42 p14 hu p15)
    let p17 := fun hu => cl248 p16 hu
    cl70 p13 p17 p7
  have cl381 : col 6 ≠ 0 → col 12 = 2 → col 2 ≠ 2 → col 3 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl352 hu
    let p1 := fun hu => cl377 hu a3
    let p2 := fun hu => cl361 hu p1
    let p3 := of_not_ne (fun hu => cl378 a1 hu a0 a2 p2)
    let p4 := fun hu => cl175 hu p3
    let p5 := of_not_ne (fun hu => cl10 p4 hu a2)
    let p6 := fun hu => cl170 p5 hu
    let p7 := fun hu => cl380 hu a3
    let p8 := of_not_ne (fun hu => cl90 hu p6 p7)
    let p9 := fun hu => cl347 hu
    let p10 := fun hu => cl246 hu a1
    let p11 := of_not_ne (fun hu => cl42 p9 hu p10)
    let p12 := fun hu => cl248 p11 hu
    let p13 := of_not_ne (fun hu => cl376 p8 p12 hu)
    let p14 := fun hu => cl144 p13 hu
    let p15 := of_not_ne (fun hu => cl30 hu p0 p14)
    let p16 := fun hu => cl223 p15 hu
    let p17 := fun hu => cl180 a3 hu
    let p18 := of_not_ne (fun hu => cl78 p16 hu p17)
    let p19 := fun hu => cl317 p18 hu
    let p20 := of_not_ne (fun hu => cl106 hu p19 p1)
    let p21 := fun hu => cl325 hu p20
    let p22 := fun hu => cl212 hu p18
    let p23 := of_not_ne (fun hu => cl26 a0 p22 hu)
    let p24 := fun hu => cl216 p23 hu
    cl98 p21 p2 p24
  have cl382 : col 12 = 2 → col 2 ≠ 2 → col 3 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl380 hu a2
    let p1 := fun hu => cl352 hu
    let p2 := fun hu => cl377 hu a2
    let p3 := of_not_ne (fun hu => cl381 hu a0 a1 a2)
    let p4 := fun hu => cl211 p3 hu
    let p5 := fun hu => cl362 hu p2 p4
    let p6 := of_not_ne (fun hu => cl30 hu p1 p5)
    let p7 := fun hu => cl220 p6 hu
    let p8 := fun hu => cl361 hu p2
    let p9 := fun hu => cl366 hu p0 p7 p8
    let p10 := fun hu => cl208 p3 hu
    let p11 := fun hu => cl264 a0 hu
    let p12 := of_not_ne (fun hu => cl54 p10 hu p11)
    let p13 := fun hu => cl167 hu p12
    cl10 p9 p13 a1
  have cl383 : col 19 ≠ 0 → col 2 ≠ 2 → col 3 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl380 hu a2
    let p1 := fun hu => cl352 hu
    let p2 := fun hu => cl377 hu a2
    let p3 := fun hu => cl362 hu p2 a0
    let p4 := of_not_ne (fun hu => cl30 hu p1 p3)
    let p5 := fun hu => cl220 p4 hu
    let p6 := fun hu => cl361 hu p2
    let p7 := fun hu => cl366 hu p0 p5 p6
    let p8 := of_not_ne (fun hu => cl10 p7 hu a1)
    let p9 := fun hu => cl349 hu
    let p10 := fun hu => cl189 a2 hu
    let p11 := of_not_ne (fun hu => cl130 p9 hu p10)
    let p12 := fun hu => cl272 hu p11
    let p13 := fun hu => cl382 hu a1 a2
    let p14 := of_not_ne (fun hu => cl50 hu p12 p13)
    let p15 := fun hu => cl268 p14 hu
    let p16 := of_not_ne (fun hu => cl364 p2 hu a0 a1)
    let p17 := fun hu => cl309 p16 hu
    let p18 := of_not_ne (fun hu => cl118 p15 hu p17)
    cl176 p8 p18
  have cl384 : col 2 ≠ 2 → col 3 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl377 hu a1
    let p1 := fun hu => cl363 hu p0
    let p2 := of_not_ne (fun hu => cl383 hu a0 a1)
    let p3 := fun hu => cl223 hu p2
    let p4 := fun hu => cl352 hu
    let p5 := of_not_ne (fun hu => cl30 p3 p4 hu)
    let p6 := fun hu => cl144 hu p5
    let p7 := of_not_ne (fun hu => cl2 hu p1 p6)
    let p8 := fun hu => cl145 p7 hu
    let p9 := fun hu => cl380 hu a1
    let p10 := of_not_ne (fun hu => cl90 p8 hu p9)
    let p11 := fun hu => cl170 hu p10
    let p12 := of_not_ne (fun hu => cl10 hu p11 a0)
    let p13 := fun hu => cl361 hu p0
    let p14 := fun hu => cl211 hu p2
    let p15 := fun hu => cl349 hu
    let p16 := fun hu => cl189 a1 hu
    let p17 := of_not_ne (fun hu => cl130 p15 hu p16)
    let p18 := fun hu => cl272 hu p17
    let p19 := fun hu => cl382 hu a0 a1
    let p20 := of_not_ne (fun hu => cl50 hu p18 p19)
    let p21 := fun hu => cl265 p20 hu
    let p22 := fun hu => cl186 a1 hu
    let p23 := of_not_ne (fun hu => cl102 p21 hu p22)
    let p24 := fun hu => cl218 hu p23
    let p25 := of_not_ne (fun hu => cl26 p14 p24 hu)
    let p26 := fun hu => cl216 p25 hu
    let p27 := of_not_ne (fun hu => cl98 hu p13 p26)
    cl172 p12 p27
  have cl385 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl377 hu a0
    let p1 := fun hu => cl363 hu p0
    let p2 := fun hu => cl361 hu p0
    let p3 := of_not_ne (fun hu => cl384 hu a0)
    let p4 := fun hu => cl174 p3 hu
    let p5 := of_not_ne (fun hu => cl98 hu p2 p4)
    let p6 := fun hu => cl325 p5 hu
    let p7 := of_not_ne (fun hu => cl106 p6 hu p0)
    let p8 := fun hu => cl317 hu p7
    let p9 := fun hu => cl180 a0 hu
    let p10 := of_not_ne (fun hu => cl78 hu p8 p9)
    let p11 := fun hu => cl223 hu p10
    let p12 := fun hu => cl352 hu
    let p13 := of_not_ne (fun hu => cl30 p11 p12 hu)
    let p14 := fun hu => cl144 hu p13
    let p15 := of_not_ne (fun hu => cl2 hu p1 p14)
    let p16 := fun hu => cl145 p15 hu
    let p17 := fun hu => cl280 hu p5
    let p18 := fun hu => cl222 p13 hu
    let p19 := of_not_ne (fun hu => cl58 p17 hu p18)
    let p20 := fun hu => cl278 p19 hu
    let p21 := fun hu => cl380 hu a0
    cl90 p16 p20 p21
  have cl386 : col 26 = 2 → col 22 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl153 hu a0
    let p1 := fun hu => cl376 hu a2 p0
    let p2 := fun hu => cl370 hu a0
    cl90 p1 p2 a1
  have cl387 : col 2 = 2 → col 3 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl178 a1 hu
    let p1 := fun hu => cl171 a0 hu
    let p2 := fun hu => cl347 hu
    let p3 := of_not_ne (fun hu => cl371 a1 hu)
    let p4 := fun hu => cl246 hu p3
    let p5 := of_not_ne (fun hu => cl42 p2 hu p4)
    let p6 := fun hu => cl248 p5 hu
    let p7 := fun hu => cl386 hu p1 p6
    let p8 := fun hu => cl361 hu p7
    let p9 := fun hu => cl174 a0 hu
    let p10 := of_not_ne (fun hu => cl98 hu p8 p9)
    let p11 := fun hu => cl325 p10 hu
    let p12 := of_not_ne (fun hu => cl106 p11 hu p7)
    let p13 := fun hu => cl317 hu p12
    let p14 := fun hu => cl214 hu p10
    let p15 := fun hu => cl184 a1 hu
    let p16 := fun hu => cl267 p3 hu
    let p17 := of_not_ne (fun hu => cl102 p15 hu p16)
    let p18 := fun hu => cl218 hu p17
    let p19 := of_not_ne (fun hu => cl26 p14 p18 hu)
    let p20 := fun hu => cl213 p19 hu
    cl78 p0 p13 p20
  have cl388 : col 22 ≠ 2 → col 3 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl347 hu
    let p1 := of_not_ne (fun hu => cl371 a1 hu)
    let p2 := fun hu => cl246 hu p1
    let p3 := of_not_ne (fun hu => cl42 p0 hu p2)
    let p4 := fun hu => cl248 p3 hu
    let p5 := fun hu => cl386 hu a0 p4
    let p6 := fun hu => cl361 hu p5
    let p7 := fun hu => cl352 hu
    let p8 := fun hu => cl178 a1 hu
    let p9 := fun hu => cl362 hu p5 p8
    let p10 := of_not_ne (fun hu => cl30 hu p7 p9)
    let p11 := fun hu => cl220 p10 hu
    let p12 := fun hu => cl366 hu a0 p11 p6
    let p13 := fun hu => cl387 hu a1
    let p14 := of_not_ne (fun hu => cl10 p12 hu p13)
    let p15 := fun hu => cl167 p14 hu
    let p16 := fun hu => cl264 p1 hu
    let p17 := of_not_ne (fun hu => cl54 hu p15 p16)
    let p18 := fun hu => cl208 hu p17
    let p19 := fun hu => cl184 a1 hu
    let p20 := fun hu => cl267 p1 hu
    let p21 := of_not_ne (fun hu => cl102 p19 hu p20)
    let p22 := fun hu => cl218 hu p21
    let p23 := of_not_ne (fun hu => cl26 p18 p22 hu)
    let p24 := fun hu => cl216 p23 hu
    let p25 := of_not_ne (fun hu => cl98 hu p6 p24)
    let p26 := fun hu => cl325 p25 hu
    let p27 := fun hu => cl213 p23 hu
    let p28 := of_not_ne (fun hu => cl78 p8 hu p27)
    let p29 := fun hu => cl317 p28 hu
    cl106 p26 p29 p5
  have cl389 : col 3 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl371 a0 hu)
    let p1 := fun hu => cl347 hu
    let p2 := fun hu => cl246 hu p0
    let p3 := of_not_ne (fun hu => cl42 p1 hu p2)
    let p4 := fun hu => cl248 p3 hu
    let p5 := of_not_ne (fun hu => cl388 hu a0)
    let p6 := fun hu => cl303 hu p5
    let p7 := of_not_ne (fun hu => cl70 hu p4 p6)
    let p8 := fun hu => cl307 p7 hu
    let p9 := fun hu => cl387 hu a0
    let p10 := fun hu => cl184 a0 hu
    let p11 := fun hu => cl267 p0 hu
    let p12 := of_not_ne (fun hu => cl102 p10 hu p11)
    let p13 := fun hu => cl218 hu p12
    let p14 := fun hu => cl178 a0 hu
    let p15 := of_not_ne (fun hu => cl364 hu p6 p14 p9)
    let p16 := of_not_ne (fun hu => cl374 p9 p13 hu p15)
    let p17 := fun hu => cl208 hu p16
    let p18 := fun hu => cl358 hu p15 p9
    cl378 p0 p8 p17 p9 p18
  have cl390 : col 3 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl389 hu
    let p1 := fun hu => cl385 hu
    cl14 p0 a0 p1
  have cl392 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl182 hu a0
    cl390 p0
  have cl397 : col 33 = 2 → col 34 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl356 hu
    let p1 := fun hu => cl342 hu a1
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl286 hu p2
    let p4 := fun hu => cl291 hu a0
    let p5 := of_not_ne (fun hu => cl62 p3 hu p4)
    let p6 := fun hu => cl284 p5 hu
    let p7 := fun hu => cl315 hu a1
    let p8 := of_not_ne (fun hu => cl74 hu p6 p7)
    let p9 := fun hu => cl310 p8 hu
    let p10 := fun hu => cl392 hu
    let p11 := fun hu => cl333 hu a0
    let p12 := fun hu => cl353 hu
    let p13 := fun hu => cl243 hu a1
    let p14 := of_not_ne (fun hu => cl38 hu p12 p13)
    let p15 := fun hu => cl238 p14 hu
    let p16 := fun hu => cl372 hu p11 p15
    let p17 := fun hu => cl251 hu p5
    let p18 := of_not_ne (fun hu => cl46 p16 p17 hu)
    let p19 := fun hu => cl255 p18 hu
    cl82 p9 p10 p19
  have cl398 : col 11 = 2 → col 34 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl356 hu
    let p1 := fun hu => cl342 hu a1
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl286 hu p2
    let p4 := fun hu => cl252 a0 hu
    let p5 := of_not_ne (fun hu => cl62 p3 hu p4)
    let p6 := fun hu => cl392 hu
    let p7 := fun hu => cl255 a0 hu
    let p8 := of_not_ne (fun hu => cl82 hu p6 p7)
    let p9 := fun hu => cl310 hu p8
    let p10 := fun hu => cl315 hu a1
    let p11 := of_not_ne (fun hu => cl74 p9 hu p10)
    cl284 p5 p11
  have cl399 : col 27 = 2 → col 34 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl351 hu
    let p1 := fun hu => cl204 hu a0
    let p2 := of_not_ne (fun hu => cl22 hu p0 p1)
    let p3 := fun hu => cl199 p2 hu
    let p4 := fun hu => cl234 hu a1
    let p5 := of_not_ne (fun hu => cl34 p3 hu p4)
    let p6 := fun hu => cl353 hu
    let p7 := fun hu => cl243 hu a1
    let p8 := of_not_ne (fun hu => cl38 hu p6 p7)
    let p9 := fun hu => cl238 p8 hu
    let p10 := fun hu => cl330 a0 hu
    let p11 := of_not_ne (fun hu => cl122 p9 hu p10)
    cl230 p5 p11
  have cl400 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl399 hu a0
    let p1 := fun hu => cl353 hu
    let p2 := fun hu => cl243 hu a0
    let p3 := of_not_ne (fun hu => cl38 hu p1 p2)
    let p4 := fun hu => cl238 p3 hu
    let p5 := fun hu => cl372 hu p0 p4
    let p6 := fun hu => cl398 hu a0
    let p7 := of_not_ne (fun hu => cl46 p5 hu p6)
    let p8 := fun hu => cl357 hu
    let p9 := fun hu => cl397 hu a0
    let p10 := of_not_ne (fun hu => cl134 hu p8 p9)
    let p11 := fun hu => cl331 hu p10
    let p12 := of_not_ne (fun hu => cl110 p11 hu p0)
    cl260 p7 p12
  have cl401 : col 30 = 1 → col 27 ≠ 2 → col 11 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl230 hu a0
    let p1 := fun hu => cl329 hu a0
    let p2 := of_not_ne (fun hu => cl110 hu p1 a1)
    let p3 := fun hu => cl202 hu p2
    let p4 := fun hu => cl351 hu
    let p5 := of_not_ne (fun hu => cl22 p3 p4 hu)
    let p6 := fun hu => cl201 p5 hu
    let p7 := of_not_ne (fun hu => cl34 hu p0 p6)
    let p8 := fun hu => cl232 p7 hu
    let p9 := fun hu => cl400 hu
    let p10 := of_not_ne (fun hu => cl138 p8 hu p9)
    let p11 := fun hu => cl314 hu p10
    let p12 := fun hu => cl190 hu p7
    let p13 := fun hu => cl350 hu
    let p14 := of_not_ne (fun hu => cl18 p12 p13 hu)
    let p15 := fun hu => cl195 p14 hu
    let p16 := of_not_ne (fun hu => cl74 hu p11 p15)
    let p17 := fun hu => cl283 hu p16
    let p18 := fun hu => cl331 p2 hu
    let p19 := fun hu => cl357 hu
    let p20 := of_not_ne (fun hu => cl134 p18 p19 hu)
    let p21 := fun hu => cl291 hu p20
    let p22 := of_not_ne (fun hu => cl62 p17 hu p21)
    let p23 := fun hu => cl251 hu p22
    let p24 := fun hu => cl310 p16 hu
    let p25 := fun hu => cl392 hu
    let p26 := of_not_ne (fun hu => cl82 p24 p25 hu)
    let p27 := fun hu => cl255 hu p26
    cl46 a2 p23 p27
  have cl402 : col 27 ≠ 2 → col 30 ≠ 0 → col 11 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl353 hu
    let p1 := fun hu => cl401 hu a0 a2
    let p2 := of_not_ne (fun hu => cl122 a1 p1 hu)
    let p3 := fun hu => cl240 hu p2
    let p4 := of_not_ne (fun hu => cl38 hu p0 p3)
    let p5 := fun hu => cl241 p4 hu
    let p6 := fun hu => cl400 hu
    let p7 := of_not_ne (fun hu => cl138 p5 hu p6)
    let p8 := fun hu => cl314 hu p7
    let p9 := fun hu => cl233 hu p7
    let p10 := fun hu => cl231 hu p2
    let p11 := of_not_ne (fun hu => cl34 hu p9 p10)
    let p12 := fun hu => cl190 hu p11
    let p13 := fun hu => cl350 hu
    let p14 := of_not_ne (fun hu => cl18 p12 p13 hu)
    let p15 := fun hu => cl195 p14 hu
    let p16 := of_not_ne (fun hu => cl74 hu p8 p15)
    let p17 := fun hu => cl310 p16 hu
    let p18 := fun hu => cl392 hu
    let p19 := of_not_ne (fun hu => cl82 p17 p18 hu)
    let p20 := fun hu => cl255 hu p19
    let p21 := of_not_ne (fun hu => cl46 a2 hu p20)
    let p22 := fun hu => cl260 p21 hu
    let p23 := of_not_ne (fun hu => cl110 hu p22 a0)
    let p24 := fun hu => cl331 p23 hu
    let p25 := fun hu => cl357 hu
    let p26 := fun hu => cl283 hu p16
    let p27 := fun hu => cl251 p21 hu
    let p28 := of_not_ne (fun hu => cl62 p26 p27 hu)
    let p29 := fun hu => cl291 p28 hu
    cl134 p24 p25 p29
  have cl403 : col 30 ≠ 0 → col 11 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl350 hu
    let p1 := fun hu => cl351 hu
    let p2 := of_not_ne (fun hu => cl402 hu a0 a1)
    let p3 := fun hu => cl204 hu p2
    let p4 := of_not_ne (fun hu => cl22 hu p1 p3)
    let p5 := fun hu => cl199 p4 hu
    let p6 := fun hu => cl330 p2 hu
    let p7 := of_not_ne (fun hu => cl122 a0 hu p6)
    let p8 := fun hu => cl230 hu p7
    let p9 := of_not_ne (fun hu => cl34 p5 p8 hu)
    let p10 := fun hu => cl192 hu p9
    let p11 := of_not_ne (fun hu => cl18 hu p0 p10)
    let p12 := fun hu => cl193 p11 hu
    let p13 := fun hu => cl357 hu
    let p14 := fun hu => cl333 p2 hu
    let p15 := of_not_ne (fun hu => cl134 hu p13 p14)
    let p16 := fun hu => cl289 hu p15
    let p17 := fun hu => cl261 hu p2
    let p18 := of_not_ne (fun hu => cl46 a1 hu p17)
    let p19 := fun hu => cl251 p18 hu
    let p20 := of_not_ne (fun hu => cl62 p16 p19 hu)
    let p21 := fun hu => cl285 p20 hu
    let p22 := of_not_ne (fun hu => cl74 p12 hu p21)
    let p23 := fun hu => cl356 hu
    let p24 := fun hu => cl288 p20 hu
    let p25 := of_not_ne (fun hu => cl126 hu p23 p24)
    let p26 := fun hu => cl340 p25 hu
    let p27 := fun hu => cl400 hu
    let p28 := of_not_ne (fun hu => cl138 p26 hu p27)
    cl314 p22 p28
  have cl404 : col 11 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl356 hu
    let p1 := fun hu => cl357 hu
    let p2 := of_not_ne (fun hu => cl403 hu a0)
    let p3 := fun hu => cl328 hu p2
    let p4 := fun hu => cl322 hu p2
    let p5 := fun hu => cl355 hu
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl258 hu p6
    let p8 := of_not_ne (fun hu => cl46 a0 hu p7)
    let p9 := fun hu => cl260 p8 hu
    let p10 := of_not_ne (fun hu => cl110 p3 p9 hu)
    let p11 := fun hu => cl333 p10 hu
    let p12 := of_not_ne (fun hu => cl134 hu p1 p11)
    let p13 := fun hu => cl289 hu p12
    let p14 := fun hu => cl251 p8 hu
    let p15 := of_not_ne (fun hu => cl62 p13 p14 hu)
    let p16 := fun hu => cl288 p15 hu
    let p17 := of_not_ne (fun hu => cl126 hu p0 p16)
    let p18 := fun hu => cl340 p17 hu
    let p19 := fun hu => cl400 hu
    let p20 := of_not_ne (fun hu => cl138 p18 hu p19)
    let p21 := fun hu => cl314 hu p20
    let p22 := fun hu => cl285 p15 hu
    let p23 := of_not_ne (fun hu => cl74 hu p21 p22)
    let p24 := fun hu => cl193 hu p23
    let p25 := fun hu => cl350 hu
    let p26 := fun hu => cl229 hu p2
    let p27 := fun hu => cl233 hu p20
    let p28 := of_not_ne (fun hu => cl34 p26 p27 hu)
    let p29 := fun hu => cl192 hu p28
    cl18 p24 p25 p29
  have cl407 : col 15 = 0 → False := fun a0 =>
    let p0 := fun hu => cl250 hu a0
    cl404 p0
  have cl408 : col 20 = 0 → False := fun a0 =>
    let p0 := fun hu => cl253 hu a0
    cl404 p0
  have cl410 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl328 a0 hu
    let p1 := fun hu => cl259 hu a0
    cl403 p0 p1
  have cl411 : col 20 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl408 hu
    let p1 := fun hu => cl392 hu
    cl82 p0 p1 a0
  have cl413 : col 18 = 2 → False := fun a0 =>
    let p0 := fun hu => cl312 a0 hu
    cl411 p0
  have cl414 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl124 hu a0
    let p1 := fun hu => cl330 hu a0
    let p2 := fun hu => cl372 hu p1 p0
    cl403 p0 p2
  have cl415 : col 18 = 1 → False := fun a0 =>
    let p0 := fun hu => cl314 a0 hu
    let p1 := fun hu => cl400 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl340 hu p2
    let p4 := fun hu => cl356 hu
    let p5 := fun hu => cl407 hu
    let p6 := fun hu => cl284 hu a0
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl288 p7 hu
    cl126 p3 p4 p8
  have cl416 : col 18 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl415 hu
    let p1 := fun hu => cl413 hu
    cl74 a0 p0 p1
  have cl417 : col 4 = 0 → False := fun a0 =>
    let p0 := fun hu => cl193 a0 hu
    cl416 p0
  have cl418 : col 34 = 0 → False := fun a0 =>
    let p0 := fun hu => cl313 hu a0
    cl416 p0
  have cl419 : col 4 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl350 hu
    cl18 p0 p1 a0
  have cl420 : col 34 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl400 hu
    cl138 p0 a0 p1
  have cl421 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl192 hu a0
    cl419 p0
  have cl422 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl233 a0 hu
    cl420 p0
  have cl423 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl422 hu
    let p1 := fun hu => cl421 hu
    cl34 a0 p0 p1
  have cl424 : col 5 = 0 → False := fun a0 =>
    let p0 := fun hu => cl199 a0 hu
    cl423 p0
  have cl425 : col 30 = 0 → False := fun a0 =>
    let p0 := fun hu => cl229 hu a0
    cl423 p0
  have cl426 : col 5 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl424 hu
    let p1 := fun hu => cl351 hu
    cl22 p0 p1 a0
  have cl427 : col 27 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl410 hu
    let p1 := of_not_ne (fun hu => cl110 p0 hu a0)
    let p2 := fun hu => cl425 hu
    let p3 := fun hu => cl414 hu
    let p4 := of_not_ne (fun hu => cl122 p2 hu p3)
    cl329 p1 p4
  have cl429 : False := 
    let p0 := of_not_ne (fun hu => cl426 hu)
    let p1 := of_not_ne (fun hu => cl427 hu)
    cl204 p0 p1
  exact cl429
