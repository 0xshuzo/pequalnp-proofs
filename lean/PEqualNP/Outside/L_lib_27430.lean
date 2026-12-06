import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27430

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

end PEqualNP.Outside.L_lib_27430

open PEqualNP.Outside.L_lib_27430 in
theorem PEqualNP.Outside.L_lib_27430 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 6), (0, 7), (0, 19), (0, 23), (1, 8), (1, 11), (1, 18), (1, 22), (1, 26), (1, 27), (1, 34), (2, 7), (2, 26), (2, 27), (2, 31), (3, 5), (3, 28), (3, 29), (3, 35), (4, 9), (4, 12), (4, 19), (4, 21), (5, 17), (5, 25), (6, 16), (6, 17), (7, 15), (7, 30), (8, 14), (8, 24), (9, 14), (9, 28), (9, 30), (9, 32), (9, 35), (10, 17), (10, 25), (10, 32), (11, 23), (11, 24), (12, 18), (12, 27), (12, 31), (13, 17), (13, 32), (13, 35), (14, 21), (14, 34), (15, 23), (15, 24), (15, 31), (16, 20), (16, 25), (16, 32), (17, 20), (17, 28), (17, 33), (18, 19), (19, 22), (20, 29), (21, 24), (21, 31), (22, 23), (25, 29), (26, 30), (29, 33), (30, 34), (33, 35)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 1) (col0 8) (col0 n)
  have h : ∀ e ∈ [(0, 6), (0, 7), (0, 19), (0, 23), (1, 8), (1, 11), (1, 18), (1, 22), (1, 26), (1, 27), (1, 34), (2, 7), (2, 26), (2, 27), (2, 31), (3, 5), (3, 28), (3, 29), (3, 35), (4, 9), (4, 12), (4, 19), (4, 21), (5, 17), (5, 25), (6, 16), (6, 17), (7, 15), (7, 30), (8, 14), (8, 24), (9, 14), (9, 28), (9, 30), (9, 32), (9, 35), (10, 17), (10, 25), (10, 32), (11, 23), (11, 24), (12, 18), (12, 27), (12, 31), (13, 17), (13, 32), (13, 35), (14, 21), (14, 34), (15, 23), (15, 24), (15, 31), (16, 20), (16, 25), (16, 32), (17, 20), (17, 28), (17, 33), (18, 19), (19, 22), (20, 29), (21, 24), (21, 31), (22, 23), (25, 29), (26, 30), (29, 33), (30, 34), (33, 35)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 1) (col0 8) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 1 = 0 := perm_left (col0 1) (col0 8)
  have cv0 : col 8 = 1 := perm_right (col0 1) (col0 8) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e68 := (peel h).1
  have cl0 : col 1 ≠ 0 → False := fun h => h cu0
  have cl1 : col 8 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl64 : col 15 = 0 → col 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl73 : col 17 = 1 → col 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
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
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 0 = 0 → col 6 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl147 : col 0 = 1 → col 6 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl148 : col 0 = 2 → col 6 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl149 : col 0 = 0 → col 7 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl150 : col 0 = 1 → col 7 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl151 : col 0 = 2 → col 7 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl152 : col 0 = 0 → col 19 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl153 : col 0 = 1 → col 19 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl154 : col 0 = 2 → col 19 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl155 : col 0 = 0 → col 23 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl157 : col 0 = 2 → col 23 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl161 : col 1 = 0 → col 11 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl164 : col 1 = 0 → col 18 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl167 : col 1 = 0 → col 22 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl170 : col 1 = 0 → col 26 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl173 : col 1 = 0 → col 27 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl176 : col 1 = 0 → col 34 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl179 : col 2 = 0 → col 7 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl180 : col 2 = 1 → col 7 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl181 : col 2 = 2 → col 7 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl183 : col 2 = 1 → col 26 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl184 : col 2 = 2 → col 26 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl186 : col 2 = 1 → col 27 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl187 : col 2 = 2 → col 27 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl188 : col 2 = 0 → col 31 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl189 : col 2 = 1 → col 31 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl190 : col 2 = 2 → col 31 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl191 : col 3 = 0 → col 5 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl192 : col 3 = 1 → col 5 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl193 : col 3 = 2 → col 5 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl194 : col 3 = 0 → col 28 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl195 : col 3 = 1 → col 28 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl196 : col 3 = 2 → col 28 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl197 : col 3 = 0 → col 29 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl198 : col 3 = 1 → col 29 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl199 : col 3 = 2 → col 29 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl200 : col 3 = 0 → col 35 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl201 : col 3 = 1 → col 35 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl202 : col 3 = 2 → col 35 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl203 : col 4 = 0 → col 9 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl204 : col 4 = 1 → col 9 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl205 : col 4 = 2 → col 9 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl206 : col 4 = 0 → col 12 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl207 : col 4 = 1 → col 12 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl208 : col 4 = 2 → col 12 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl209 : col 4 = 0 → col 19 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl210 : col 4 = 1 → col 19 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl211 : col 4 = 2 → col 19 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl212 : col 4 = 0 → col 21 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl213 : col 4 = 1 → col 21 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl214 : col 4 = 2 → col 21 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl215 : col 5 = 0 → col 17 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl216 : col 5 = 1 → col 17 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl217 : col 5 = 2 → col 17 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl218 : col 5 = 0 → col 25 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl219 : col 5 = 1 → col 25 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl220 : col 5 = 2 → col 25 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl221 : col 6 = 0 → col 16 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl222 : col 6 = 1 → col 16 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl223 : col 6 = 2 → col 16 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl224 : col 6 = 0 → col 17 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl225 : col 6 = 1 → col 17 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl226 : col 6 = 2 → col 17 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl227 : col 7 = 0 → col 15 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl228 : col 7 = 1 → col 15 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl229 : col 7 = 2 → col 15 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl230 : col 7 = 0 → col 30 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl232 : col 7 = 2 → col 30 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl234 : col 8 = 1 → col 14 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl237 : col 8 = 1 → col 24 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl239 : col 9 = 0 → col 14 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl241 : col 9 = 2 → col 14 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl242 : col 9 = 0 → col 28 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl243 : col 9 = 1 → col 28 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl244 : col 9 = 2 → col 28 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl245 : col 9 = 0 → col 30 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl246 : col 9 = 1 → col 30 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl247 : col 9 = 2 → col 30 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl248 : col 9 = 0 → col 32 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl249 : col 9 = 1 → col 32 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl250 : col 9 = 2 → col 32 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl251 : col 9 = 0 → col 35 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl252 : col 9 = 1 → col 35 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl253 : col 9 = 2 → col 35 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl254 : col 10 = 0 → col 17 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl255 : col 10 = 1 → col 17 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl256 : col 10 = 2 → col 17 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl257 : col 10 = 0 → col 25 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl258 : col 10 = 1 → col 25 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl259 : col 10 = 2 → col 25 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl260 : col 10 = 0 → col 32 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl261 : col 10 = 1 → col 32 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl262 : col 10 = 2 → col 32 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl264 : col 11 = 1 → col 23 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl268 : col 11 = 2 → col 24 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl270 : col 12 = 1 → col 18 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl271 : col 12 = 2 → col 18 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl273 : col 12 = 1 → col 27 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl274 : col 12 = 2 → col 27 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl275 : col 12 = 0 → col 31 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl276 : col 12 = 1 → col 31 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl277 : col 12 = 2 → col 31 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl278 : col 13 = 0 → col 17 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl279 : col 13 = 1 → col 17 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl280 : col 13 = 2 → col 17 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl281 : col 13 = 0 → col 32 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl282 : col 13 = 1 → col 32 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl283 : col 13 = 2 → col 32 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl284 : col 13 = 0 → col 35 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl285 : col 13 = 1 → col 35 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl286 : col 13 = 2 → col 35 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl287 : col 14 = 0 → col 21 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl289 : col 14 = 2 → col 21 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl292 : col 14 = 2 → col 34 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl293 : col 15 = 0 → col 23 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl294 : col 15 = 1 → col 23 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl295 : col 15 = 2 → col 23 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl296 : col 15 = 0 → col 24 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl298 : col 15 = 2 → col 24 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl299 : col 15 = 0 → col 31 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl300 : col 15 = 1 → col 31 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl301 : col 15 = 2 → col 31 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl302 : col 16 = 0 → col 20 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl303 : col 16 = 1 → col 20 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl304 : col 16 = 2 → col 20 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl305 : col 16 = 0 → col 25 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl306 : col 16 = 1 → col 25 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl307 : col 16 = 2 → col 25 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl308 : col 16 = 0 → col 32 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl309 : col 16 = 1 → col 32 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl310 : col 16 = 2 → col 32 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl311 : col 17 = 0 → col 20 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl312 : col 17 = 1 → col 20 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl313 : col 17 = 2 → col 20 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl314 : col 17 = 0 → col 28 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl315 : col 17 = 1 → col 28 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl316 : col 17 = 2 → col 28 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl317 : col 17 = 0 → col 33 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl318 : col 17 = 1 → col 33 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl319 : col 17 = 2 → col 33 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl321 : col 18 = 1 → col 19 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl322 : col 18 = 2 → col 19 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl324 : col 19 = 1 → col 22 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl325 : col 19 = 2 → col 22 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl326 : col 20 = 0 → col 29 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl327 : col 20 = 1 → col 29 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl328 : col 20 = 2 → col 29 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl329 : col 21 = 0 → col 24 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl331 : col 21 = 2 → col 24 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl332 : col 21 = 0 → col 31 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl333 : col 21 = 1 → col 31 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl334 : col 21 = 2 → col 31 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl336 : col 22 = 1 → col 23 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl337 : col 22 = 2 → col 23 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl338 : col 25 = 0 → col 29 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl339 : col 25 = 1 → col 29 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl340 : col 25 = 2 → col 29 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl342 : col 26 = 1 → col 30 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl343 : col 26 = 2 → col 30 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl344 : col 29 = 0 → col 33 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl345 : col 29 = 1 → col 33 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl346 : col 29 = 2 → col 33 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl348 : col 30 = 1 → col 34 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl349 : col 30 = 2 → col 34 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl350 : col 33 = 0 → col 35 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl351 : col 33 = 1 → col 35 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl352 : col 33 = 2 → col 35 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl357 : col 11 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl161 p0 a0
  have cl358 : col 18 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl164 p0 a0
  have cl359 : col 22 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl167 p0 a0
  have cl360 : col 26 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl170 p0 a0
  have cl361 : col 27 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl173 p0 a0
  have cl362 : col 34 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl176 p0 a0
  have cl363 : col 14 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl234 p0 a0
  have cl364 : col 24 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl237 p0 a0
  have cl365 : col 17 = 0 → col 29 = 2 → col 32 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl311 a0 hu
    let p1 := fun hu => cl328 hu a1
    let p2 := of_not_ne (fun hu => cl82 p0 hu p1)
    let p3 := fun hu => cl303 hu p2
    let p4 := fun hu => cl310 hu a2
    let p5 := of_not_ne (fun hu => cl66 hu p3 p4)
    let p6 := fun hu => cl254 hu a0
    let p7 := fun hu => cl262 hu a2
    let p8 := of_not_ne (fun hu => cl42 p6 hu p7)
    let p9 := fun hu => cl258 p8 hu
    let p10 := fun hu => cl340 hu a1
    let p11 := of_not_ne (fun hu => cl102 hu p9 p10)
    cl305 p5 p11
  have cl366 : col 19 = 2 → col 12 ≠ 2 → col 4 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl211 hu a0
    let p1 := of_not_ne (fun hu => cl18 hu a2 p0)
    let p2 := fun hu => cl206 p1 hu
    let p3 := fun hu => cl358 hu
    let p4 := fun hu => cl322 hu a0
    let p5 := of_not_ne (fun hu => cl74 p3 hu p4)
    let p6 := fun hu => cl270 hu p5
    cl50 p2 p6 a1
  have cl367 : col 0 = 2 → col 23 ≠ 1 → col 15 ≠ 2 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl157 a0 hu
    let p1 := of_not_ne (fun hu => cl94 hu a1 p0)
    let p2 := fun hu => cl293 hu p1
    let p3 := fun hu => cl151 a0 hu
    let p4 := of_not_ne (fun hu => cl30 a3 hu p3)
    let p5 := fun hu => cl228 p4 hu
    cl62 p2 p5 a2
  have cl368 : col 23 ≠ 1 → col 0 ≠ 1 → col 19 ≠ 2 → col 15 ≠ 2 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl359 hu
    let p1 := fun hu => cl367 hu a0 a3 a4
    let p2 := of_not_ne (fun hu => cl2 hu a1 p1)
    let p3 := fun hu => cl152 p2 hu
    let p4 := of_not_ne (fun hu => cl78 p3 hu a2)
    let p5 := fun hu => cl324 p4 hu
    let p6 := fun hu => cl155 p2 hu
    let p7 := of_not_ne (fun hu => cl94 p6 a0 hu)
    let p8 := fun hu => cl337 hu p7
    cl90 p0 p5 p8
  have cl369 : col 23 = 1 → col 15 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl294 hu a0
    let p1 := of_not_ne (fun hu => cl62 hu p0 a1)
    let p2 := fun hu => cl296 p1 hu
    let p3 := fun hu => cl364 hu
    let p4 := fun hu => cl357 hu
    let p5 := fun hu => cl264 hu a0
    let p6 := of_not_ne (fun hu => cl46 p4 p5 hu)
    let p7 := fun hu => cl268 p6 hu
    cl98 p2 p3 p7
  have cl370 : col 29 = 2 → col 6 ≠ 1 → col 32 = 2 → col 17 ≠ 1 → col 28 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl365 hu a0 a2
    let p1 := of_not_ne (fun hu => cl70 p0 a3 hu)
    let p2 := fun hu => cl316 p1 hu
    let p3 := of_not_ne (fun hu => cl114 hu a4 p2)
    let p4 := fun hu => cl194 hu p3
    let p5 := of_not_ne (fun hu => cl14 p4 hu a5)
    let p6 := fun hu => cl192 p5 hu
    let p7 := fun hu => cl217 hu p1
    let p8 := of_not_ne (fun hu => cl22 hu p6 p7)
    let p9 := fun hu => cl226 hu p1
    let p10 := of_not_ne (fun hu => cl26 hu a1 p9)
    let p11 := fun hu => cl221 p10 hu
    let p12 := fun hu => cl310 hu a2
    let p13 := of_not_ne (fun hu => cl66 p11 hu p12)
    let p14 := fun hu => cl306 p13 hu
    let p15 := fun hu => cl340 hu a0
    let p16 := of_not_ne (fun hu => cl102 hu p14 p15)
    cl218 p8 p16
  have cl371 : col 25 = 1 → col 6 ≠ 1 → col 32 = 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl306 hu a0
    let p1 := fun hu => cl310 hu a2
    let p2 := of_not_ne (fun hu => cl66 hu p0 p1)
    let p3 := fun hu => cl221 hu p2
    let p4 := of_not_ne (fun hu => cl26 p3 a1 hu)
    let p5 := fun hu => cl258 hu a0
    let p6 := fun hu => cl262 hu a2
    let p7 := of_not_ne (fun hu => cl42 hu p5 p6)
    let p8 := fun hu => cl254 p7 hu
    let p9 := of_not_ne (fun hu => cl70 p8 a3 hu)
    cl226 p4 p9
  have cl372 : col 6 ≠ 1 → col 32 = 2 → col 33 = 1 → col 28 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl345 hu a2
    let p1 := fun hu => cl318 hu a2
    let p2 := fun hu => cl370 hu a0 a1 p1 a3 a4
    let p3 := of_not_ne (fun hu => cl118 hu p0 p2)
    let p4 := fun hu => cl197 hu p3
    let p5 := of_not_ne (fun hu => cl14 p4 hu a4)
    let p6 := fun hu => cl192 p5 hu
    let p7 := fun hu => cl338 hu p3
    let p8 := fun hu => cl371 hu a0 a1 p1
    let p9 := of_not_ne (fun hu => cl102 p7 p8 hu)
    let p10 := fun hu => cl220 hu p9
    let p11 := of_not_ne (fun hu => cl22 hu p6 p10)
    let p12 := fun hu => cl215 p11 hu
    let p13 := of_not_ne (fun hu => cl70 p12 p1 hu)
    let p14 := fun hu => cl226 hu p13
    let p15 := of_not_ne (fun hu => cl26 hu a0 p14)
    let p16 := fun hu => cl221 p15 hu
    let p17 := fun hu => cl326 hu p3
    let p18 := fun hu => cl313 p13 hu
    let p19 := of_not_ne (fun hu => cl82 p17 hu p18)
    let p20 := fun hu => cl303 hu p19
    let p21 := fun hu => cl310 hu a1
    cl66 p16 p20 p21
  have cl373 : col 31 = 2 → col 0 ≠ 1 → col 7 ≠ 0 → col 4 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl277 hu a0
    let p1 := fun hu => cl366 hu p0 a3
    let p2 := fun hu => cl301 hu a0
    let p3 := of_not_ne (fun hu => cl368 hu a1 p1 p2 a2)
    cl369 p3 p2
  have cl374 : col 15 = 1 → col 2 ≠ 1 → col 31 ≠ 2 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl300 a0 hu
    let p1 := of_not_ne (fun hu => cl126 hu p0 a2)
    let p2 := fun hu => cl188 hu p1
    let p3 := fun hu => cl228 hu a0
    let p4 := of_not_ne (fun hu => cl30 a3 p3 hu)
    let p5 := fun hu => cl181 hu p4
    cl10 p2 a1 p5
  have cl375 : col 15 = 0 → col 31 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl299 a0 hu
    let p1 := of_not_ne (fun hu => cl126 p0 hu a1)
    let p2 := fun hu => cl333 hu p1
    let p3 := fun hu => cl296 a0 hu
    let p4 := fun hu => cl364 hu
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    let p6 := fun hu => cl331 hu p5
    cl86 a2 p2 p6
  have cl376 : col 19 = 2 → col 23 ≠ 2 → col 0 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl154 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a2 p0)
    let p2 := fun hu => cl155 p1 hu
    let p3 := fun hu => cl359 hu
    let p4 := fun hu => cl325 a0 hu
    let p5 := of_not_ne (fun hu => cl90 p3 hu p4)
    let p6 := fun hu => cl336 p5 hu
    cl94 p2 p6 a1
  have cl377 : col 4 = 2 → col 2 ≠ 1 → col 31 ≠ 2 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl361 hu
    let p1 := fun hu => cl214 a0 hu
    let p2 := of_not_ne (fun hu => cl86 a3 hu p1)
    let p3 := fun hu => cl333 p2 hu
    let p4 := of_not_ne (fun hu => cl126 hu p3 a2)
    let p5 := fun hu => cl275 hu p4
    let p6 := fun hu => cl208 a0 hu
    let p7 := of_not_ne (fun hu => cl50 p5 hu p6)
    let p8 := fun hu => cl273 p7 hu
    let p9 := fun hu => cl188 hu p4
    let p10 := of_not_ne (fun hu => cl10 p9 a1 hu)
    let p11 := fun hu => cl187 p10 hu
    cl110 p0 p8 p11
  have cl378 : col 15 = 2 → col 0 ≠ 1 → col 7 ≠ 0 → col 4 ≠ 1 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl229 hu a0
    let p1 := of_not_ne (fun hu => cl30 a2 hu p0)
    let p2 := fun hu => cl180 hu p1
    let p3 := fun hu => cl301 a0 hu
    let p4 := fun hu => cl377 hu p2 p3 a4
    let p5 := of_not_ne (fun hu => cl18 hu a3 p4)
    let p6 := fun hu => cl206 p5 hu
    let p7 := fun hu => cl358 hu
    let p8 := fun hu => cl209 p5 hu
    let p9 := fun hu => cl295 a0 hu
    let p10 := fun hu => cl376 hu p9 a1
    let p11 := of_not_ne (fun hu => cl78 p8 hu p10)
    let p12 := fun hu => cl321 hu p11
    let p13 := of_not_ne (fun hu => cl74 p7 p12 hu)
    let p14 := fun hu => cl271 hu p13
    let p15 := of_not_ne (fun hu => cl50 p6 hu p14)
    let p16 := fun hu => cl276 p15 hu
    let p17 := of_not_ne (fun hu => cl126 hu p16 p3)
    let p18 := fun hu => cl188 hu p17
    let p19 := fun hu => cl361 hu
    let p20 := fun hu => cl273 p15 hu
    let p21 := of_not_ne (fun hu => cl110 p19 p20 hu)
    let p22 := fun hu => cl187 hu p21
    cl10 p18 p2 p22
  have cl379 : col 0 ≠ 1 → col 7 ≠ 0 → col 4 ≠ 1 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl373 hu a0 a1 a2
    let p1 := fun hu => cl375 hu p0 a3
    let p2 := fun hu => cl378 hu a0 a1 a2 a3
    let p3 := of_not_ne (fun hu => cl62 p1 hu p2)
    let p4 := fun hu => cl294 p3 hu
    let p5 := of_not_ne (fun hu => cl368 p4 a0 hu p2 a1)
    let p6 := of_not_ne (fun hu => cl366 p5 hu a2)
    let p7 := fun hu => cl361 hu
    let p8 := of_not_ne (fun hu => cl374 p3 hu p0 a1)
    let p9 := fun hu => cl186 p8 hu
    let p10 := of_not_ne (fun hu => cl110 p7 p9 hu)
    cl274 p6 p10
  have cl380 : col 25 = 2 → col 16 ≠ 0 → col 29 ≠ 1 → col 17 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl340 a0 hu
    let p1 := of_not_ne (fun hu => cl118 hu a2 p0)
    let p2 := fun hu => cl197 hu p1
    let p3 := of_not_ne (fun hu => cl14 p2 hu a4)
    let p4 := fun hu => cl192 p3 hu
    let p5 := fun hu => cl220 hu a0
    let p6 := of_not_ne (fun hu => cl22 hu p4 p5)
    let p7 := fun hu => cl326 hu p1
    let p8 := fun hu => cl307 hu a0
    let p9 := of_not_ne (fun hu => cl66 a1 hu p8)
    let p10 := fun hu => cl303 p9 hu
    let p11 := of_not_ne (fun hu => cl82 p7 p10 hu)
    let p12 := fun hu => cl313 hu p11
    let p13 := of_not_ne (fun hu => cl70 hu a3 p12)
    cl215 p6 p13
  have cl381 : col 17 = 0 → col 25 ≠ 2 → col 16 ≠ 0 → col 29 ≠ 1 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl224 hu a0
    let p1 := of_not_ne (fun hu => cl26 p0 a4 hu)
    let p2 := fun hu => cl223 p1 hu
    let p3 := of_not_ne (fun hu => cl66 a2 hu p2)
    let p4 := fun hu => cl306 p3 hu
    let p5 := of_not_ne (fun hu => cl102 hu p4 a1)
    let p6 := fun hu => cl338 p5 hu
    let p7 := fun hu => cl311 a0 hu
    let p8 := fun hu => cl303 p3 hu
    let p9 := of_not_ne (fun hu => cl82 p7 p8 hu)
    let p10 := fun hu => cl328 p9 hu
    cl118 p6 a3 p10
  have cl382 : col 33 = 1 → col 6 ≠ 1 → col 32 ≠ 1 → col 28 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl372 a1 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl130 hu a2 p0)
    let p2 := fun hu => cl260 hu p1
    let p3 := fun hu => cl308 hu p1
    let p4 := fun hu => cl345 hu a0
    let p5 := fun hu => cl318 hu a0
    let p6 := fun hu => cl380 hu p3 p4 p5 a4
    let p7 := fun hu => cl381 hu p6 p3 p4 a1
    let p8 := of_not_ne (fun hu => cl70 p7 p5 hu)
    let p9 := fun hu => cl256 hu p8
    let p10 := of_not_ne (fun hu => cl42 p2 hu p9)
    let p11 := fun hu => cl258 p10 hu
    let p12 := of_not_ne (fun hu => cl102 hu p11 p6)
    let p13 := fun hu => cl218 hu p12
    let p14 := fun hu => cl316 p8 hu
    let p15 := of_not_ne (fun hu => cl114 hu a3 p14)
    let p16 := fun hu => cl194 hu p15
    let p17 := of_not_ne (fun hu => cl14 p16 hu a4)
    let p18 := fun hu => cl192 p17 hu
    let p19 := fun hu => cl217 hu p8
    cl22 p13 p18 p19
  have cl383 : col 17 = 2 → col 25 ≠ 2 → col 29 ≠ 0 → col 6 ≠ 1 → col 32 ≠ 1 → col 28 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl316 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu a5 p0)
    let p2 := fun hu => cl194 hu p1
    let p3 := of_not_ne (fun hu => cl14 p2 hu a6)
    let p4 := fun hu => cl198 p3 hu
    let p5 := of_not_ne (fun hu => cl118 a2 p4 hu)
    let p6 := fun hu => cl73 hu a0
    let p7 := fun hu => cl370 p5 a3 hu p6 a5 a6
    let p8 := of_not_ne (fun hu => cl130 hu a4 p7)
    let p9 := fun hu => cl260 hu p8
    let p10 := fun hu => cl192 p3 hu
    let p11 := fun hu => cl217 hu a0
    let p12 := of_not_ne (fun hu => cl22 hu p10 p11)
    let p13 := fun hu => cl218 p12 hu
    let p14 := of_not_ne (fun hu => cl102 p13 hu a1)
    let p15 := fun hu => cl258 hu p14
    let p16 := fun hu => cl256 hu a0
    cl42 p9 p15 p16
  have cl384 : col 25 ≠ 2 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl363 hu
    let p1 := fun hu => cl292 hu a1
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl239 hu p2
    let p4 := fun hu => cl253 hu a2
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl246 p5 hu
    let p7 := fun hu => cl349 hu a1
    let p8 := of_not_ne (fun hu => cl122 hu p6 p7)
    let p9 := fun hu => cl230 hu p8
    let p10 := fun hu => cl204 hu p5
    let p11 := fun hu => cl287 p2 hu
    let p12 := of_not_ne (fun hu => cl379 hu p9 p10 p11)
    let p13 := fun hu => cl147 p12 hu
    let p14 := fun hu => cl249 p5 hu
    let p15 := fun hu => cl243 p5 hu
    let p16 := fun hu => cl202 hu a2
    let p17 := fun hu => cl382 hu p13 p14 p15 p16
    let p18 := fun hu => cl352 hu a2
    let p19 := of_not_ne (fun hu => cl134 hu p17 p18)
    let p20 := fun hu => cl317 hu p19
    let p21 := fun hu => cl344 hu p19
    let p22 := fun hu => cl383 hu a0 p21 p13 p14 p15 p16
    let p23 := of_not_ne (fun hu => cl70 p20 hu p22)
    let p24 := fun hu => cl255 hu p23
    let p25 := fun hu => cl279 hu p23
    let p26 := fun hu => cl286 hu a2
    let p27 := of_not_ne (fun hu => cl54 hu p25 p26)
    let p28 := fun hu => cl281 p27 hu
    let p29 := of_not_ne (fun hu => cl130 p28 p14 hu)
    let p30 := fun hu => cl262 hu p29
    let p31 := of_not_ne (fun hu => cl42 hu p24 p30)
    let p32 := fun hu => cl257 p31 hu
    let p33 := of_not_ne (fun hu => cl102 p32 hu a0)
    let p34 := fun hu => cl306 hu p33
    let p35 := fun hu => cl310 hu p29
    let p36 := of_not_ne (fun hu => cl66 hu p34 p35)
    let p37 := fun hu => cl302 p36 hu
    let p38 := fun hu => cl312 p23 hu
    let p39 := fun hu => cl339 p33 hu
    let p40 := of_not_ne (fun hu => cl118 p21 p39 hu)
    let p41 := fun hu => cl328 hu p40
    cl82 p37 p38 p41
  have cl385 : col 34 = 2 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl363 hu
    let p1 := fun hu => cl292 hu a0
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl239 hu p2
    let p4 := fun hu => cl253 hu a1
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl246 p5 hu
    let p7 := fun hu => cl349 hu a0
    let p8 := of_not_ne (fun hu => cl122 hu p6 p7)
    let p9 := fun hu => cl230 hu p8
    let p10 := fun hu => cl204 hu p5
    let p11 := fun hu => cl287 p2 hu
    let p12 := of_not_ne (fun hu => cl379 hu p9 p10 p11)
    let p13 := fun hu => cl147 p12 hu
    let p14 := fun hu => cl249 p5 hu
    let p15 := fun hu => cl243 p5 hu
    let p16 := fun hu => cl202 hu a1
    let p17 := fun hu => cl382 hu p13 p14 p15 p16
    let p18 := fun hu => cl352 hu a1
    let p19 := of_not_ne (fun hu => cl134 hu p17 p18)
    let p20 := fun hu => cl317 hu p19
    let p21 := fun hu => cl344 hu p19
    let p22 := of_not_ne (fun hu => cl384 hu a0 a1)
    let p23 := fun hu => cl340 p22 hu
    let p24 := of_not_ne (fun hu => cl118 p21 hu p23)
    let p25 := fun hu => cl198 hu p24
    let p26 := of_not_ne (fun hu => cl14 hu p25 p16)
    let p27 := fun hu => cl191 p26 hu
    let p28 := fun hu => cl220 hu p22
    let p29 := of_not_ne (fun hu => cl22 p27 hu p28)
    let p30 := fun hu => cl216 p29 hu
    let p31 := fun hu => cl194 p26 hu
    let p32 := of_not_ne (fun hu => cl114 p31 p15 hu)
    let p33 := fun hu => cl316 hu p32
    cl70 p20 p30 p33
  have cl386 : col 17 = 0 → col 25 = 2 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl215 hu a0
    let p1 := fun hu => cl220 hu a1
    let p2 := of_not_ne (fun hu => cl22 p0 hu p1)
    let p3 := fun hu => cl192 hu p2
    let p4 := fun hu => cl202 hu a2
    let p5 := of_not_ne (fun hu => cl14 hu p3 p4)
    let p6 := fun hu => cl317 a0 hu
    let p7 := fun hu => cl352 hu a2
    let p8 := of_not_ne (fun hu => cl134 p6 hu p7)
    let p9 := fun hu => cl345 hu p8
    let p10 := fun hu => cl340 a1 hu
    let p11 := of_not_ne (fun hu => cl118 hu p9 p10)
    cl197 p5 p11
  have cl387 : col 17 = 1 → col 25 = 2 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl216 hu a0
    let p1 := fun hu => cl220 hu a1
    let p2 := of_not_ne (fun hu => cl22 hu p0 p1)
    let p3 := fun hu => cl191 hu p2
    let p4 := fun hu => cl202 hu a2
    let p5 := of_not_ne (fun hu => cl14 p3 hu p4)
    let p6 := fun hu => cl318 a0 hu
    let p7 := fun hu => cl352 hu a2
    let p8 := of_not_ne (fun hu => cl134 hu p6 p7)
    let p9 := fun hu => cl344 hu p8
    let p10 := fun hu => cl340 a1 hu
    let p11 := of_not_ne (fun hu => cl118 p9 hu p10)
    cl198 p5 p11
  have cl388 : col 21 = 0 → col 31 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl332 a0 hu
    let p1 := of_not_ne (fun hu => cl126 p0 hu a1)
    let p2 := fun hu => cl300 hu p1
    let p3 := fun hu => cl329 a0 hu
    let p4 := fun hu => cl364 hu
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    let p6 := fun hu => cl298 hu p5
    cl62 a2 p2 p6
  have cl389 : col 7 = 0 → col 2 ≠ 1 → col 21 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl179 hu a0
    let p1 := of_not_ne (fun hu => cl10 p0 a1 hu)
    let p2 := fun hu => cl190 p1 hu
    let p3 := fun hu => cl227 a0 hu
    let p4 := fun hu => cl388 hu p2 p3
    let p5 := of_not_ne (fun hu => cl86 p4 hu a2)
    let p6 := fun hu => cl213 hu p5
    let p7 := fun hu => cl377 hu a1 p2 p4
    cl18 a3 p6 p7
  have cl390 : col 21 ≠ 0 → col 0 ≠ 1 → col 7 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl86 a0 hu a3)
    let p1 := fun hu => cl213 hu p0
    cl379 a1 a2 p1 a0
  have cl391 : col 29 = 1 → col 25 = 2 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl327 hu a0
    let p1 := fun hu => cl386 hu a1 a2
    let p2 := fun hu => cl387 hu a1 a2
    let p3 := of_not_ne (fun hu => cl70 p1 p2 hu)
    let p4 := fun hu => cl313 p3 hu
    let p5 := of_not_ne (fun hu => cl82 hu p0 p4)
    let p6 := fun hu => cl302 hu p5
    let p7 := fun hu => cl307 hu a1
    let p8 := of_not_ne (fun hu => cl66 p6 hu p7)
    let p9 := fun hu => cl222 hu p8
    let p10 := fun hu => cl226 hu p3
    let p11 := of_not_ne (fun hu => cl26 hu p9 p10)
    let p12 := fun hu => cl146 hu p11
    let p13 := fun hu => cl360 hu
    let p14 := fun hu => cl198 hu a0
    let p15 := fun hu => cl202 hu a2
    let p16 := of_not_ne (fun hu => cl14 hu p14 p15)
    let p17 := fun hu => cl194 p16 hu
    let p18 := fun hu => cl316 p3 hu
    let p19 := of_not_ne (fun hu => cl114 p17 hu p18)
    let p20 := fun hu => cl243 hu p19
    let p21 := fun hu => cl253 hu a2
    let p22 := of_not_ne (fun hu => cl38 hu p20 p21)
    let p23 := fun hu => cl245 p22 hu
    let p24 := fun hu => cl362 hu
    let p25 := fun hu => cl385 hu a2
    let p26 := of_not_ne (fun hu => cl138 p24 hu p25)
    let p27 := fun hu => cl348 hu p26
    let p28 := of_not_ne (fun hu => cl122 p23 p27 hu)
    let p29 := fun hu => cl343 hu p28
    let p30 := of_not_ne (fun hu => cl106 p13 hu p29)
    let p31 := fun hu => cl183 hu p30
    let p32 := fun hu => cl239 p22 hu
    let p33 := fun hu => cl363 hu
    let p34 := of_not_ne (fun hu => cl58 p32 p33 hu)
    let p35 := fun hu => cl289 p34 hu
    let p36 := fun hu => cl203 hu p22
    let p37 := fun hu => cl389 hu p31 p35 p36
    let p38 := fun hu => cl232 hu p28
    let p39 := of_not_ne (fun hu => cl30 p37 hu p38)
    let p40 := fun hu => cl150 hu p39
    let p41 := of_not_ne (fun hu => cl2 p12 p40 hu)
    let p42 := of_not_ne (fun hu => cl390 hu p40 p37 p35)
    let p43 := fun hu => cl329 p42 hu
    let p44 := fun hu => cl364 hu
    let p45 := of_not_ne (fun hu => cl98 p43 p44 hu)
    let p46 := fun hu => cl298 hu p45
    let p47 := of_not_ne (fun hu => cl367 p41 hu p46 p37)
    cl369 p47 p46
  have cl392 : col 7 ≠ 0 → col 0 ≠ 1 → col 4 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl379 a1 a0 a2 hu)
    let p1 := fun hu => cl373 hu a1 a0 a2
    let p2 := of_not_ne (fun hu => cl388 p0 p1 hu)
    let p3 := fun hu => cl64 p2 hu
    let p4 := fun hu => cl369 hu p3
    let p5 := fun hu => cl212 hu p0
    let p6 := of_not_ne (fun hu => cl18 p5 a2 hu)
    let p7 := fun hu => cl211 p6 hu
    cl368 p4 a1 p7 p3 a0
  have cl393 : col 25 = 2 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl358 hu
    let p1 := fun hu => cl391 hu a0 a1
    let p2 := fun hu => cl340 a0 hu
    let p3 := of_not_ne (fun hu => cl118 hu p1 p2)
    let p4 := fun hu => cl197 hu p3
    let p5 := fun hu => cl202 hu a1
    let p6 := of_not_ne (fun hu => cl14 p4 hu p5)
    let p7 := fun hu => cl195 p6 hu
    let p8 := fun hu => cl386 hu a0 a1
    let p9 := fun hu => cl387 hu a0 a1
    let p10 := of_not_ne (fun hu => cl70 p8 p9 hu)
    let p11 := fun hu => cl316 p10 hu
    let p12 := of_not_ne (fun hu => cl114 hu p7 p11)
    let p13 := fun hu => cl242 hu p12
    let p14 := fun hu => cl253 hu a1
    let p15 := of_not_ne (fun hu => cl38 p13 hu p14)
    let p16 := fun hu => cl204 hu p15
    let p17 := fun hu => cl360 hu
    let p18 := of_not_ne (fun hu => cl380 a0 hu p1 p9 p5)
    let p19 := fun hu => cl221 hu p18
    let p20 := fun hu => cl226 hu p10
    let p21 := of_not_ne (fun hu => cl26 p19 hu p20)
    let p22 := fun hu => cl147 hu p21
    let p23 := of_not_ne (fun hu => cl392 hu p22 p16)
    let p24 := fun hu => cl230 p23 hu
    let p25 := fun hu => cl362 hu
    let p26 := fun hu => cl385 hu a1
    let p27 := of_not_ne (fun hu => cl138 p25 hu p26)
    let p28 := fun hu => cl348 hu p27
    let p29 := of_not_ne (fun hu => cl122 p24 p28 hu)
    let p30 := fun hu => cl343 hu p29
    let p31 := of_not_ne (fun hu => cl106 p17 hu p30)
    let p32 := fun hu => cl183 hu p31
    let p33 := fun hu => cl179 hu p23
    let p34 := of_not_ne (fun hu => cl10 p33 p32 hu)
    let p35 := fun hu => cl190 p34 hu
    let p36 := fun hu => cl227 p23 hu
    let p37 := fun hu => cl388 hu p35 p36
    let p38 := fun hu => cl377 hu p32 p35 p37
    let p39 := of_not_ne (fun hu => cl18 hu p16 p38)
    let p40 := fun hu => cl209 p39 hu
    let p41 := fun hu => cl149 hu p23
    let p42 := of_not_ne (fun hu => cl2 p41 p22 hu)
    let p43 := fun hu => cl154 p42 hu
    let p44 := of_not_ne (fun hu => cl78 p40 hu p43)
    let p45 := fun hu => cl321 hu p44
    let p46 := fun hu => cl206 p39 hu
    let p47 := fun hu => cl361 hu
    let p48 := fun hu => cl187 p34 hu
    let p49 := of_not_ne (fun hu => cl110 p47 hu p48)
    let p50 := fun hu => cl273 hu p49
    let p51 := of_not_ne (fun hu => cl50 p46 p50 hu)
    let p52 := fun hu => cl271 p51 hu
    cl74 p0 p45 p52
  have cl394 : col 4 = 0 → col 7 = 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl149 hu a1
    let p1 := fun hu => cl209 a0 hu
    let p2 := fun hu => cl358 hu
    let p3 := fun hu => cl206 a0 hu
    let p4 := fun hu => cl361 hu
    let p5 := fun hu => cl179 hu a1
    let p6 := fun hu => cl360 hu
    let p7 := fun hu => cl230 a1 hu
    let p8 := fun hu => cl203 a0 hu
    let p9 := fun hu => cl253 hu a2
    let p10 := of_not_ne (fun hu => cl38 p8 hu p9)
    let p11 := fun hu => cl246 p10 hu
    let p12 := of_not_ne (fun hu => cl122 p7 p11 hu)
    let p13 := fun hu => cl343 hu p12
    let p14 := of_not_ne (fun hu => cl106 p6 hu p13)
    let p15 := fun hu => cl183 hu p14
    let p16 := of_not_ne (fun hu => cl10 p5 p15 hu)
    let p17 := fun hu => cl187 p16 hu
    let p18 := of_not_ne (fun hu => cl110 p4 hu p17)
    let p19 := fun hu => cl273 hu p18
    let p20 := of_not_ne (fun hu => cl50 p3 p19 hu)
    let p21 := fun hu => cl271 p20 hu
    let p22 := of_not_ne (fun hu => cl74 p2 hu p21)
    let p23 := fun hu => cl321 p22 hu
    let p24 := of_not_ne (fun hu => cl78 p1 p23 hu)
    let p25 := fun hu => cl154 hu p24
    let p26 := of_not_ne (fun hu => cl2 p0 hu p25)
    let p27 := fun hu => cl147 p26 hu
    let p28 := fun hu => cl249 p10 hu
    let p29 := fun hu => cl243 p10 hu
    let p30 := fun hu => cl202 hu a2
    let p31 := fun hu => cl382 hu p27 p28 p29 p30
    let p32 := fun hu => cl352 hu a2
    let p33 := of_not_ne (fun hu => cl134 hu p31 p32)
    let p34 := fun hu => cl317 hu p33
    let p35 := fun hu => cl393 hu a2
    let p36 := fun hu => cl344 hu p33
    let p37 := fun hu => cl383 hu p35 p36 p27 p28 p29 p30
    let p38 := of_not_ne (fun hu => cl70 p34 hu p37)
    let p39 := fun hu => cl255 hu p38
    let p40 := fun hu => cl279 hu p38
    let p41 := fun hu => cl286 hu a2
    let p42 := of_not_ne (fun hu => cl54 hu p40 p41)
    let p43 := fun hu => cl281 p42 hu
    let p44 := of_not_ne (fun hu => cl130 p43 p28 hu)
    let p45 := fun hu => cl262 hu p44
    let p46 := of_not_ne (fun hu => cl42 hu p39 p45)
    let p47 := fun hu => cl257 p46 hu
    let p48 := of_not_ne (fun hu => cl102 p47 hu p35)
    let p49 := fun hu => cl306 hu p48
    let p50 := fun hu => cl310 hu p44
    let p51 := of_not_ne (fun hu => cl66 hu p49 p50)
    let p52 := fun hu => cl302 p51 hu
    let p53 := fun hu => cl312 p38 hu
    let p54 := fun hu => cl339 p48 hu
    let p55 := of_not_ne (fun hu => cl118 p36 p54 hu)
    let p56 := fun hu => cl328 hu p55
    cl82 p52 p53 p56
  have cl395 : col 7 = 0 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl363 hu
    let p1 := fun hu => cl360 hu
    let p2 := fun hu => cl230 a0 hu
    let p3 := fun hu => cl362 hu
    let p4 := fun hu => cl385 hu a1
    let p5 := of_not_ne (fun hu => cl138 p3 hu p4)
    let p6 := fun hu => cl348 hu p5
    let p7 := of_not_ne (fun hu => cl122 p2 p6 hu)
    let p8 := fun hu => cl343 hu p7
    let p9 := of_not_ne (fun hu => cl106 p1 hu p8)
    let p10 := fun hu => cl183 hu p9
    let p11 := fun hu => cl394 hu a0 a1
    let p12 := of_not_ne (fun hu => cl389 a0 p10 hu p11)
    let p13 := fun hu => cl289 hu p12
    let p14 := of_not_ne (fun hu => cl58 hu p0 p13)
    let p15 := fun hu => cl239 hu p14
    let p16 := fun hu => cl214 hu p12
    let p17 := of_not_ne (fun hu => cl18 p11 hu p16)
    let p18 := fun hu => cl204 p17 hu
    let p19 := fun hu => cl253 hu a1
    cl38 p15 p18 p19
  have cl396 : col 17 = 1 → col 20 ≠ 0 → col 29 ≠ 1 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl318 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu p0 a3)
    let p2 := fun hu => cl344 hu p1
    let p3 := fun hu => cl312 a0 hu
    let p4 := of_not_ne (fun hu => cl82 a1 p3 hu)
    let p5 := fun hu => cl328 p4 hu
    cl118 p2 a2 p5
  have cl397 : col 16 = 0 → col 29 ≠ 1 → col 17 ≠ 2 → col 6 ≠ 1 → col 32 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl302 a0 hu
    let p1 := fun hu => cl352 hu a5
    let p2 := fun hu => cl396 hu p0 a1 p1
    let p3 := of_not_ne (fun hu => cl70 hu p2 a2)
    let p4 := fun hu => cl278 hu p3
    let p5 := fun hu => cl286 hu a5
    let p6 := of_not_ne (fun hu => cl54 p4 hu p5)
    let p7 := fun hu => cl305 a0 hu
    let p8 := fun hu => cl393 hu a5
    let p9 := of_not_ne (fun hu => cl102 p7 hu p8)
    let p10 := fun hu => cl371 p9 a3 hu p2
    let p11 := of_not_ne (fun hu => cl130 a4 hu p10)
    cl282 p6 p11
  have cl398 : col 29 ≠ 1 → col 17 ≠ 2 → col 16 ≠ 2 → col 6 ≠ 1 → col 32 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl397 hu a0 a1 a3 a4 a5
    let p1 := of_not_ne (fun hu => cl66 p0 hu a2)
    let p2 := fun hu => cl306 p1 hu
    let p3 := fun hu => cl393 hu a5
    let p4 := of_not_ne (fun hu => cl102 hu p2 p3)
    let p5 := fun hu => cl257 hu p4
    let p6 := fun hu => cl381 hu p3 p0 a0 a3
    let p7 := of_not_ne (fun hu => cl70 p6 hu a1)
    let p8 := fun hu => cl255 hu p7
    let p9 := fun hu => cl309 p1 hu
    let p10 := of_not_ne (fun hu => cl130 a4 p9 hu)
    let p11 := fun hu => cl262 hu p10
    cl42 p5 p8 p11
  have cl399 : col 6 ≠ 1 → col 9 = 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl395 hu a2
    let p1 := fun hu => cl245 a1 hu
    let p2 := fun hu => cl362 hu
    let p3 := fun hu => cl385 hu a2
    let p4 := of_not_ne (fun hu => cl138 p2 hu p3)
    let p5 := fun hu => cl348 hu p4
    let p6 := of_not_ne (fun hu => cl122 p1 p5 hu)
    let p7 := fun hu => cl232 hu p6
    let p8 := of_not_ne (fun hu => cl30 p0 hu p7)
    let p9 := fun hu => cl150 hu p8
    let p10 := fun hu => cl239 a1 hu
    let p11 := fun hu => cl363 hu
    let p12 := of_not_ne (fun hu => cl58 p10 p11 hu)
    let p13 := fun hu => cl289 p12 hu
    let p14 := of_not_ne (fun hu => cl390 hu p9 p0 p13)
    let p15 := fun hu => cl329 p14 hu
    let p16 := fun hu => cl364 hu
    let p17 := of_not_ne (fun hu => cl98 p15 p16 hu)
    let p18 := fun hu => cl298 hu p17
    let p19 := fun hu => cl369 hu p18
    let p20 := fun hu => cl367 hu p19 p18 p0
    let p21 := of_not_ne (fun hu => cl2 hu p9 p20)
    let p22 := fun hu => cl146 p21 hu
    let p23 := of_not_ne (fun hu => cl26 p22 a0 hu)
    let p24 := fun hu => cl226 p23 hu
    let p25 := fun hu => cl223 p23 hu
    let p26 := fun hu => cl248 a1 hu
    let p27 := of_not_ne (fun hu => cl398 hu p24 p25 a0 p26 a2)
    let p28 := fun hu => cl339 hu p27
    let p29 := fun hu => cl393 hu a2
    let p30 := of_not_ne (fun hu => cl102 hu p28 p29)
    let p31 := fun hu => cl257 hu p30
    let p32 := fun hu => cl345 p27 hu
    let p33 := fun hu => cl352 hu a2
    let p34 := of_not_ne (fun hu => cl134 hu p32 p33)
    let p35 := fun hu => cl317 hu p34
    let p36 := of_not_ne (fun hu => cl70 p35 hu p24)
    let p37 := fun hu => cl255 hu p36
    let p38 := of_not_ne (fun hu => cl42 p31 p37 hu)
    let p39 := fun hu => cl305 hu p30
    let p40 := of_not_ne (fun hu => cl66 p39 hu p25)
    let p41 := fun hu => cl309 p40 hu
    let p42 := of_not_ne (fun hu => cl130 p26 p41 hu)
    cl262 p38 p42
  have cl401 : col 32 = 1 → col 9 = 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl242 a1 hu
    let p1 := fun hu => cl282 hu a0
    let p2 := fun hu => cl286 hu a2
    let p3 := of_not_ne (fun hu => cl54 hu p1 p2)
    let p4 := fun hu => cl278 p3 hu
    let p5 := of_not_ne (fun hu => cl399 hu a1 a2)
    let p6 := fun hu => cl225 p5 hu
    let p7 := of_not_ne (fun hu => cl70 p4 p6 hu)
    let p8 := fun hu => cl316 p7 hu
    let p9 := of_not_ne (fun hu => cl114 p0 hu p8)
    let p10 := fun hu => cl195 hu p9
    let p11 := fun hu => cl202 hu a2
    let p12 := of_not_ne (fun hu => cl14 hu p10 p11)
    let p13 := fun hu => cl191 p12 hu
    let p14 := fun hu => cl261 hu a0
    let p15 := fun hu => cl256 hu p7
    let p16 := of_not_ne (fun hu => cl42 hu p14 p15)
    let p17 := fun hu => cl257 p16 hu
    let p18 := fun hu => cl393 hu a2
    let p19 := of_not_ne (fun hu => cl102 p17 hu p18)
    let p20 := fun hu => cl219 hu p19
    let p21 := fun hu => cl217 hu p7
    cl22 p13 p20 p21
  have cl402 : col 9 = 0 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl399 hu a0 a1)
    let p1 := fun hu => cl222 p0 hu
    let p2 := fun hu => cl248 a0 hu
    let p3 := fun hu => cl401 hu a0 a1
    let p4 := of_not_ne (fun hu => cl130 p2 p3 hu)
    let p5 := fun hu => cl310 hu p4
    let p6 := of_not_ne (fun hu => cl66 hu p1 p5)
    let p7 := fun hu => cl305 p6 hu
    let p8 := fun hu => cl393 hu a1
    let p9 := of_not_ne (fun hu => cl102 p7 hu p8)
    let p10 := fun hu => cl219 hu p9
    let p11 := fun hu => cl258 hu p9
    let p12 := fun hu => cl262 hu p4
    let p13 := of_not_ne (fun hu => cl42 hu p11 p12)
    let p14 := fun hu => cl254 p13 hu
    let p15 := fun hu => cl225 p0 hu
    let p16 := of_not_ne (fun hu => cl70 p14 p15 hu)
    let p17 := fun hu => cl217 hu p16
    let p18 := of_not_ne (fun hu => cl22 hu p10 p17)
    let p19 := fun hu => cl191 hu p18
    let p20 := fun hu => cl242 a0 hu
    let p21 := fun hu => cl316 p16 hu
    let p22 := of_not_ne (fun hu => cl114 p20 hu p21)
    let p23 := fun hu => cl195 hu p22
    let p24 := fun hu => cl202 hu a1
    cl14 p19 p23 p24
  have cl403 : col 35 = 2 → False := fun a0 =>
    let p0 := fun hu => cl395 hu a0
    let p1 := fun hu => cl402 hu a0
    let p2 := fun hu => cl253 hu a0
    let p3 := of_not_ne (fun hu => cl38 p1 hu p2)
    let p4 := fun hu => cl204 hu p3
    let p5 := of_not_ne (fun hu => cl392 p0 hu p4)
    let p6 := fun hu => cl147 p5 hu
    let p7 := fun hu => cl249 p3 hu
    let p8 := fun hu => cl243 p3 hu
    let p9 := fun hu => cl202 hu a0
    let p10 := fun hu => cl382 hu p6 p7 p8 p9
    let p11 := fun hu => cl352 hu a0
    let p12 := of_not_ne (fun hu => cl134 hu p10 p11)
    let p13 := fun hu => cl317 hu p12
    let p14 := fun hu => cl393 hu a0
    let p15 := fun hu => cl344 hu p12
    let p16 := fun hu => cl383 hu p14 p15 p6 p7 p8 p9
    let p17 := of_not_ne (fun hu => cl70 p13 hu p16)
    let p18 := fun hu => cl255 hu p17
    let p19 := fun hu => cl279 hu p17
    let p20 := fun hu => cl286 hu a0
    let p21 := of_not_ne (fun hu => cl54 hu p19 p20)
    let p22 := fun hu => cl281 p21 hu
    let p23 := of_not_ne (fun hu => cl130 p22 p7 hu)
    let p24 := fun hu => cl262 hu p23
    let p25 := of_not_ne (fun hu => cl42 hu p18 p24)
    let p26 := fun hu => cl257 p25 hu
    let p27 := fun hu => cl310 hu p23
    let p28 := of_not_ne (fun hu => cl398 hu p16 p27 p6 p22 a0)
    let p29 := fun hu => cl339 hu p28
    cl102 p26 p29 p14
  have cl404 : col 32 = 2 → col 9 ≠ 0 → col 13 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl283 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu a2 p0)
    let p2 := fun hu => cl284 p1 hu
    let p3 := fun hu => cl250 hu a0
    let p4 := of_not_ne (fun hu => cl38 a1 hu p3)
    let p5 := fun hu => cl252 p4 hu
    let p6 := fun hu => cl403 hu
    cl142 p2 p5 p6
  have cl405 : col 25 = 0 → col 29 ≠ 2 → col 3 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl338 a0 hu
    let p1 := of_not_ne (fun hu => cl118 p0 hu a1)
    let p2 := fun hu => cl198 hu p1
    let p3 := fun hu => cl218 hu a0
    let p4 := of_not_ne (fun hu => cl22 p3 a3 hu)
    let p5 := fun hu => cl193 hu p4
    cl14 a2 p2 p5
  have cl406 : col 35 = 0 → col 16 ≠ 0 → col 25 ≠ 2 → col 17 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl350 hu a0
    let p1 := fun hu => cl318 a3 hu
    let p2 := of_not_ne (fun hu => cl134 p0 p1 hu)
    let p3 := fun hu => cl346 hu p2
    let p4 := fun hu => cl200 hu a0
    let p5 := fun hu => cl216 hu a3
    let p6 := fun hu => cl405 hu p3 p4 p5
    let p7 := of_not_ne (fun hu => cl102 p6 hu a2)
    let p8 := fun hu => cl339 p7 hu
    let p9 := of_not_ne (fun hu => cl118 hu p8 p3)
    let p10 := fun hu => cl326 hu p9
    let p11 := fun hu => cl312 a3 hu
    let p12 := fun hu => cl306 hu p7
    let p13 := of_not_ne (fun hu => cl66 a1 p12 hu)
    let p14 := fun hu => cl304 p13 hu
    cl82 p10 p11 p14
  have cl407 : col 16 ≠ 0 → col 25 ≠ 2 → col 9 ≠ 0 → col 17 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl315 a3 hu
    let p1 := fun hu => cl406 hu a0 a1 a3
    let p2 := fun hu => cl403 hu
    let p3 := of_not_ne (fun hu => cl142 p1 hu p2)
    let p4 := fun hu => cl252 hu p3
    let p5 := of_not_ne (fun hu => cl38 a2 p4 hu)
    let p6 := fun hu => cl244 p5 hu
    let p7 := of_not_ne (fun hu => cl114 hu p0 p6)
    let p8 := fun hu => cl194 hu p7
    let p9 := fun hu => cl201 hu p3
    let p10 := of_not_ne (fun hu => cl14 p8 p9 hu)
    let p11 := fun hu => cl199 p10 hu
    let p12 := fun hu => cl216 hu a3
    let p13 := fun hu => cl405 hu p11 p8 p12
    let p14 := of_not_ne (fun hu => cl102 p13 hu a1)
    let p15 := fun hu => cl339 p14 hu
    let p16 := of_not_ne (fun hu => cl118 hu p15 p11)
    let p17 := fun hu => cl326 hu p16
    let p18 := fun hu => cl312 a3 hu
    let p19 := fun hu => cl306 hu p14
    let p20 := of_not_ne (fun hu => cl66 a0 p19 hu)
    let p21 := fun hu => cl304 p20 hu
    cl82 p17 p18 p21
  have cl408 : col 15 = 2 → col 19 ≠ 1 → col 7 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl229 hu a0
    let p1 := of_not_ne (fun hu => cl30 a2 hu p0)
    let p2 := fun hu => cl150 hu p1
    let p3 := of_not_ne (fun hu => cl2 hu p2 a3)
    let p4 := fun hu => cl295 a0 hu
    let p5 := fun hu => cl376 hu p4 p2
    let p6 := of_not_ne (fun hu => cl78 hu a1 p5)
    cl152 p3 p6
  have cl409 : col 4 = 1 → col 7 ≠ 0 → col 21 ≠ 0 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl213 a0 hu
    let p1 := of_not_ne (fun hu => cl86 a2 p0 hu)
    let p2 := fun hu => cl334 p1 hu
    let p3 := fun hu => cl375 hu p2 a2
    let p4 := fun hu => cl210 a0 hu
    let p5 := fun hu => cl408 hu p4 a1 a3
    let p6 := of_not_ne (fun hu => cl62 p3 hu p5)
    let p7 := fun hu => cl300 p6 hu
    let p8 := of_not_ne (fun hu => cl126 hu p7 p2)
    let p9 := fun hu => cl275 hu p8
    let p10 := fun hu => cl207 a0 hu
    let p11 := of_not_ne (fun hu => cl50 p9 p10 hu)
    let p12 := fun hu => cl361 hu
    let p13 := of_not_ne (fun hu => cl374 p6 hu p2 a1)
    let p14 := fun hu => cl186 p13 hu
    let p15 := of_not_ne (fun hu => cl110 p12 p14 hu)
    cl274 p11 p15
  have cl410 : col 7 ≠ 0 → col 21 ≠ 0 → col 4 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl409 hu a0 a1 a3
    let p1 := of_not_ne (fun hu => cl18 hu p0 a2)
    let p2 := fun hu => cl209 p1 hu
    let p3 := of_not_ne (fun hu => cl392 a0 hu p0)
    let p4 := fun hu => cl153 p3 hu
    let p5 := of_not_ne (fun hu => cl78 p2 p4 hu)
    let p6 := of_not_ne (fun hu => cl366 p5 hu p0)
    let p7 := fun hu => cl277 p6 hu
    let p8 := fun hu => cl375 hu p7 a1
    let p9 := fun hu => cl408 hu p4 a0 a3
    let p10 := of_not_ne (fun hu => cl62 p8 hu p9)
    let p11 := fun hu => cl361 hu
    let p12 := fun hu => cl274 p6 hu
    let p13 := of_not_ne (fun hu => cl110 p11 hu p12)
    let p14 := fun hu => cl186 hu p13
    cl374 p10 p14 p7 a0
  have cl411 : col 4 ≠ 1 → col 12 ≠ 2 → col 19 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl18 hu a0 a3)
    let p1 := fun hu => cl209 p0 hu
    let p2 := fun hu => cl366 hu a1 a0
    cl78 p1 a2 p2
  have cl412 : col 16 = 0 → col 32 ≠ 2 → col 9 ≠ 0 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl361 hu
    let p1 := fun hu => cl363 hu
    let p2 := fun hu => cl308 a0 hu
    let p3 := of_not_ne (fun hu => cl130 p2 hu a1)
    let p4 := fun hu => cl249 hu p3
    let p5 := of_not_ne (fun hu => cl38 a2 p4 hu)
    let p6 := fun hu => cl241 p5 hu
    let p7 := of_not_ne (fun hu => cl58 hu p1 p6)
    let p8 := fun hu => cl287 p7 hu
    let p9 := fun hu => cl205 hu p5
    let p10 := fun hu => cl221 hu a0
    let p11 := of_not_ne (fun hu => cl26 p10 a3 hu)
    let p12 := fun hu => cl148 hu p11
    let p13 := of_not_ne (fun hu => cl410 hu p8 p9 p12)
    let p14 := fun hu => cl179 hu p13
    let p15 := fun hu => cl360 hu
    let p16 := fun hu => cl230 p13 hu
    let p17 := fun hu => cl247 p5 hu
    let p18 := of_not_ne (fun hu => cl122 p16 hu p17)
    let p19 := fun hu => cl342 hu p18
    let p20 := of_not_ne (fun hu => cl106 p15 p19 hu)
    let p21 := fun hu => cl184 hu p20
    let p22 := of_not_ne (fun hu => cl10 p14 hu p21)
    let p23 := fun hu => cl186 p22 hu
    let p24 := of_not_ne (fun hu => cl110 p0 p23 hu)
    let p25 := fun hu => cl274 hu p24
    let p26 := fun hu => cl149 hu p13
    let p27 := of_not_ne (fun hu => cl2 p26 hu p12)
    let p28 := fun hu => cl153 p27 hu
    let p29 := of_not_ne (fun hu => cl411 hu p25 p28 p9)
    let p30 := fun hu => cl207 p29 hu
    let p31 := of_not_ne (fun hu => cl50 hu p30 p25)
    let p32 := fun hu => cl275 p31 hu
    let p33 := fun hu => cl189 p22 hu
    let p34 := fun hu => cl213 p29 hu
    let p35 := of_not_ne (fun hu => cl86 p8 p34 hu)
    let p36 := fun hu => cl334 p35 hu
    cl126 p32 p33 p36
  have cl413 : col 9 ≠ 0 → col 17 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl255 hu a1
    let p1 := fun hu => cl279 hu a1
    let p2 := fun hu => cl404 hu a0 p1
    let p3 := fun hu => cl225 hu a1
    let p4 := fun hu => cl412 hu p2 a0 p3
    let p5 := of_not_ne (fun hu => cl407 p4 hu a0 a1)
    let p6 := fun hu => cl259 hu p5
    let p7 := of_not_ne (fun hu => cl42 hu p0 p6)
    let p8 := fun hu => cl260 p7 hu
    let p9 := fun hu => cl307 hu p5
    let p10 := of_not_ne (fun hu => cl66 p4 hu p9)
    let p11 := fun hu => cl309 p10 hu
    cl130 p8 p11 p2
  have cl414 : col 16 = 1 → col 17 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl413 hu a1)
    let p1 := fun hu => cl251 p0 hu
    let p2 := fun hu => cl403 hu
    let p3 := of_not_ne (fun hu => cl142 p1 hu p2)
    let p4 := fun hu => cl201 hu p3
    let p5 := fun hu => cl242 p0 hu
    let p6 := fun hu => cl315 a1 hu
    let p7 := of_not_ne (fun hu => cl114 p5 p6 hu)
    let p8 := fun hu => cl196 hu p7
    let p9 := of_not_ne (fun hu => cl14 hu p4 p8)
    let p10 := fun hu => cl191 p9 hu
    let p11 := fun hu => cl216 hu a1
    let p12 := of_not_ne (fun hu => cl22 p10 p11 hu)
    let p13 := fun hu => cl255 hu a1
    let p14 := fun hu => cl248 p0 hu
    let p15 := fun hu => cl309 a0 hu
    let p16 := of_not_ne (fun hu => cl130 p14 p15 hu)
    let p17 := fun hu => cl262 hu p16
    let p18 := of_not_ne (fun hu => cl42 hu p13 p17)
    let p19 := fun hu => cl257 p18 hu
    let p20 := fun hu => cl306 a0 hu
    let p21 := of_not_ne (fun hu => cl102 p19 p20 hu)
    cl220 p12 p21
  have cl415 : col 17 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl413 hu a0)
    let p1 := fun hu => cl251 p0 hu
    let p2 := fun hu => cl403 hu
    let p3 := of_not_ne (fun hu => cl142 p1 hu p2)
    let p4 := fun hu => cl201 hu p3
    let p5 := fun hu => cl242 p0 hu
    let p6 := fun hu => cl315 a0 hu
    let p7 := of_not_ne (fun hu => cl114 p5 p6 hu)
    let p8 := fun hu => cl196 hu p7
    let p9 := of_not_ne (fun hu => cl14 hu p4 p8)
    let p10 := fun hu => cl197 p9 hu
    let p11 := fun hu => cl414 hu a0
    let p12 := fun hu => cl360 hu
    let p13 := fun hu => cl245 p0 hu
    let p14 := fun hu => cl362 hu
    let p15 := fun hu => cl239 p0 hu
    let p16 := fun hu => cl363 hu
    let p17 := of_not_ne (fun hu => cl58 p15 p16 hu)
    let p18 := fun hu => cl292 p17 hu
    let p19 := of_not_ne (fun hu => cl138 p14 hu p18)
    let p20 := fun hu => cl348 hu p19
    let p21 := of_not_ne (fun hu => cl122 p13 p20 hu)
    let p22 := fun hu => cl343 hu p21
    let p23 := of_not_ne (fun hu => cl106 p12 hu p22)
    let p24 := fun hu => cl183 hu p23
    let p25 := fun hu => cl289 p17 hu
    let p26 := fun hu => cl203 hu p0
    let p27 := fun hu => cl389 hu p24 p25 p26
    let p28 := fun hu => cl232 hu p21
    let p29 := of_not_ne (fun hu => cl30 p27 hu p28)
    let p30 := fun hu => cl150 hu p29
    let p31 := of_not_ne (fun hu => cl390 hu p30 p27 p25)
    let p32 := fun hu => cl329 p31 hu
    let p33 := fun hu => cl364 hu
    let p34 := of_not_ne (fun hu => cl98 p32 p33 hu)
    let p35 := fun hu => cl298 hu p34
    let p36 := fun hu => cl369 hu p35
    let p37 := fun hu => cl367 hu p36 p35 p27
    let p38 := of_not_ne (fun hu => cl2 hu p30 p37)
    let p39 := fun hu => cl146 p38 hu
    let p40 := fun hu => cl225 hu a0
    let p41 := of_not_ne (fun hu => cl26 p39 p40 hu)
    let p42 := fun hu => cl223 p41 hu
    let p43 := of_not_ne (fun hu => cl66 hu p11 p42)
    let p44 := fun hu => cl305 p43 hu
    let p45 := fun hu => cl191 p9 hu
    let p46 := fun hu => cl216 hu a0
    let p47 := of_not_ne (fun hu => cl22 p45 p46 hu)
    let p48 := fun hu => cl220 p47 hu
    let p49 := of_not_ne (fun hu => cl102 p44 hu p48)
    let p50 := fun hu => cl339 p49 hu
    let p51 := fun hu => cl302 p43 hu
    let p52 := fun hu => cl312 a0 hu
    let p53 := of_not_ne (fun hu => cl82 p51 p52 hu)
    let p54 := fun hu => cl328 p53 hu
    cl118 p10 p50 p54
  have cl416 : col 9 = 0 → col 3 ≠ 0 → col 33 ≠ 2 → col 28 ≠ 2 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl251 a0 hu
    let p1 := fun hu => cl402 a0 hu
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl351 hu p2
    let p4 := of_not_ne (fun hu => cl134 hu p3 a2)
    let p5 := fun hu => cl344 hu p4
    let p6 := fun hu => cl242 a0 hu
    let p7 := of_not_ne (fun hu => cl114 p6 hu a3)
    let p8 := fun hu => cl195 hu p7
    let p9 := of_not_ne (fun hu => cl14 a1 p8 hu)
    let p10 := fun hu => cl199 p9 hu
    cl118 p5 a4 p10
  have cl417 : col 32 = 2 → col 25 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl358 hu
    let p1 := fun hu => cl219 hu a1
    let p2 := fun hu => cl258 hu a1
    let p3 := fun hu => cl262 hu a0
    let p4 := of_not_ne (fun hu => cl42 hu p2 p3)
    let p5 := fun hu => cl254 p4 hu
    let p6 := fun hu => cl415 hu
    let p7 := of_not_ne (fun hu => cl70 p5 p6 hu)
    let p8 := fun hu => cl217 hu p7
    let p9 := of_not_ne (fun hu => cl22 hu p1 p8)
    let p10 := fun hu => cl191 hu p9
    let p11 := fun hu => cl319 p7 hu
    let p12 := fun hu => cl316 p7 hu
    let p13 := fun hu => cl339 a1 hu
    let p14 := fun hu => cl416 hu p10 p11 p12 p13
    let p15 := fun hu => cl250 hu a0
    let p16 := of_not_ne (fun hu => cl38 p14 hu p15)
    let p17 := fun hu => cl204 hu p16
    let p18 := fun hu => cl360 hu
    let p19 := of_not_ne (fun hu => cl371 a1 hu a0 p6)
    let p20 := fun hu => cl147 hu p19
    let p21 := of_not_ne (fun hu => cl392 hu p20 p17)
    let p22 := fun hu => cl230 p21 hu
    let p23 := fun hu => cl246 p16 hu
    let p24 := of_not_ne (fun hu => cl122 p22 p23 hu)
    let p25 := fun hu => cl343 hu p24
    let p26 := of_not_ne (fun hu => cl106 p18 hu p25)
    let p27 := fun hu => cl183 hu p26
    let p28 := fun hu => cl179 hu p21
    let p29 := of_not_ne (fun hu => cl10 p28 p27 hu)
    let p30 := fun hu => cl190 p29 hu
    let p31 := fun hu => cl227 p21 hu
    let p32 := fun hu => cl388 hu p30 p31
    let p33 := fun hu => cl377 hu p27 p30 p32
    let p34 := of_not_ne (fun hu => cl18 hu p17 p33)
    let p35 := fun hu => cl209 p34 hu
    let p36 := fun hu => cl149 hu p21
    let p37 := of_not_ne (fun hu => cl2 p36 p20 hu)
    let p38 := fun hu => cl154 p37 hu
    let p39 := of_not_ne (fun hu => cl78 p35 hu p38)
    let p40 := fun hu => cl321 hu p39
    let p41 := fun hu => cl206 p34 hu
    let p42 := fun hu => cl361 hu
    let p43 := fun hu => cl187 p29 hu
    let p44 := of_not_ne (fun hu => cl110 p42 hu p43)
    let p45 := fun hu => cl273 hu p44
    let p46 := of_not_ne (fun hu => cl50 p41 p45 hu)
    let p47 := fun hu => cl271 p46 hu
    cl74 p0 p40 p47
  have cl418 : col 35 = 1 → col 33 ≠ 2 → col 3 ≠ 0 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl351 hu a0
    let p1 := of_not_ne (fun hu => cl134 hu p0 a1)
    let p2 := fun hu => cl344 hu p1
    let p3 := fun hu => cl201 hu a0
    let p4 := of_not_ne (fun hu => cl14 a2 p3 hu)
    let p5 := fun hu => cl199 p4 hu
    cl118 p2 a3 p5
  have cl419 : col 17 = 0 → col 3 ≠ 0 → col 28 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl314 a0 hu
    let p1 := of_not_ne (fun hu => cl114 p0 hu a2)
    let p2 := fun hu => cl195 hu p1
    let p3 := fun hu => cl215 hu a0
    let p4 := of_not_ne (fun hu => cl22 p3 a3 hu)
    let p5 := fun hu => cl193 hu p4
    cl14 a1 p2 p5
  have cl420 : col 3 ≠ 0 → col 28 ≠ 2 → col 13 ≠ 1 → col 29 ≠ 1 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl419 hu a0 a1 a4
    let p1 := fun hu => cl415 hu
    let p2 := of_not_ne (fun hu => cl70 p0 p1 hu)
    let p3 := fun hu => cl280 hu p2
    let p4 := of_not_ne (fun hu => cl54 hu a2 p3)
    let p5 := fun hu => cl319 p2 hu
    let p6 := fun hu => cl418 hu p5 a0 a3
    let p7 := fun hu => cl403 hu
    let p8 := of_not_ne (fun hu => cl142 hu p6 p7)
    cl284 p4 p8
  have cl421 : col 3 = 0 → col 25 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl415 hu
    let p1 := fun hu => cl191 a0 hu
    let p2 := fun hu => cl219 hu a1
    let p3 := of_not_ne (fun hu => cl22 p1 p2 hu)
    let p4 := fun hu => cl217 p3 hu
    let p5 := of_not_ne (fun hu => cl70 hu p0 p4)
    let p6 := fun hu => cl200 a0 hu
    let p7 := fun hu => cl403 hu
    let p8 := of_not_ne (fun hu => cl142 p6 hu p7)
    let p9 := fun hu => cl351 hu p8
    let p10 := fun hu => cl197 a0 hu
    let p11 := fun hu => cl339 a1 hu
    let p12 := of_not_ne (fun hu => cl118 p10 p11 hu)
    let p13 := fun hu => cl346 p12 hu
    let p14 := of_not_ne (fun hu => cl134 hu p9 p13)
    cl317 p5 p14
  have cl422 : col 25 = 1 → col 32 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl417 hu a0
    let p1 := of_not_ne (fun hu => cl130 a1 hu p0)
    let p2 := fun hu => cl249 hu p1
    let p3 := fun hu => cl421 hu a0
    let p4 := fun hu => cl282 hu p1
    let p5 := fun hu => cl339 a0 hu
    let p6 := fun hu => cl219 hu a0
    let p7 := of_not_ne (fun hu => cl420 p3 hu p4 p5 p6)
    let p8 := fun hu => cl244 hu p7
    let p9 := of_not_ne (fun hu => cl38 hu p2 p8)
    let p10 := fun hu => cl251 p9 hu
    let p11 := fun hu => cl196 hu p7
    let p12 := of_not_ne (fun hu => cl14 p3 hu p11)
    let p13 := fun hu => cl201 p12 hu
    let p14 := fun hu => cl403 hu
    cl142 p10 p13 p14
  have cl423 : col 28 = 2 → col 3 ≠ 0 → col 25 = 0 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl196 hu a0
    let p1 := of_not_ne (fun hu => cl14 a1 hu p0)
    let p2 := fun hu => cl201 p1 hu
    let p3 := fun hu => cl403 hu
    let p4 := of_not_ne (fun hu => cl142 hu p2 p3)
    let p5 := fun hu => cl251 hu p4
    let p6 := fun hu => cl244 hu a0
    let p7 := of_not_ne (fun hu => cl38 p5 hu p6)
    let p8 := fun hu => cl415 hu
    let p9 := fun hu => cl316 hu a0
    let p10 := of_not_ne (fun hu => cl70 hu p8 p9)
    let p11 := fun hu => cl192 p1 hu
    let p12 := of_not_ne (fun hu => cl405 a2 hu a1 p11)
    let p13 := fun hu => cl365 p10 p12 hu
    let p14 := of_not_ne (fun hu => cl130 a3 hu p13)
    cl249 p7 p14
  have cl424 : col 5 ≠ 1 → col 28 ≠ 2 → col 3 ≠ 0 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl419 hu a2 a1 a0
    let p1 := fun hu => cl415 hu
    let p2 := of_not_ne (fun hu => cl22 a3 a0 hu)
    let p3 := fun hu => cl217 p2 hu
    cl70 p0 p1 p3
  have cl425 : col 17 = 0 → col 20 ≠ 1 → col 28 ≠ 2 → col 16 ≠ 0 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl314 a0 hu
    let p1 := of_not_ne (fun hu => cl114 p0 hu a2)
    let p2 := fun hu => cl243 hu p1
    let p3 := fun hu => cl311 a0 hu
    let p4 := of_not_ne (fun hu => cl82 p3 a1 hu)
    let p5 := fun hu => cl304 hu p4
    let p6 := of_not_ne (fun hu => cl66 a3 hu p5)
    let p7 := fun hu => cl309 p6 hu
    let p8 := of_not_ne (fun hu => cl130 a4 p7 hu)
    let p9 := fun hu => cl250 hu p8
    let p10 := of_not_ne (fun hu => cl38 hu p2 p9)
    let p11 := fun hu => cl251 p10 hu
    let p12 := fun hu => cl278 hu a0
    let p13 := fun hu => cl283 hu p8
    let p14 := of_not_ne (fun hu => cl54 p12 hu p13)
    let p15 := fun hu => cl285 p14 hu
    let p16 := fun hu => cl403 hu
    cl142 p11 p15 p16
  have cl426 : col 3 ≠ 0 → col 25 = 0 → col 32 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl305 hu a1
    let p1 := fun hu => cl257 hu a1
    let p2 := fun hu => cl338 a1 hu
    let p3 := fun hu => cl423 hu a0 a1 a2
    let p4 := fun hu => cl218 hu a1
    let p5 := of_not_ne (fun hu => cl424 hu p3 a0 p4)
    let p6 := fun hu => cl192 hu p5
    let p7 := of_not_ne (fun hu => cl14 a0 p6 hu)
    let p8 := fun hu => cl199 p7 hu
    let p9 := of_not_ne (fun hu => cl118 p2 hu p8)
    let p10 := fun hu => cl327 hu p9
    let p11 := fun hu => cl425 hu p10 p3 p0 a2
    let p12 := fun hu => cl415 hu
    let p13 := of_not_ne (fun hu => cl70 p11 p12 hu)
    let p14 := fun hu => cl256 hu p13
    let p15 := of_not_ne (fun hu => cl42 p1 hu p14)
    let p16 := fun hu => cl261 p15 hu
    let p17 := of_not_ne (fun hu => cl130 a2 p16 hu)
    let p18 := fun hu => cl310 hu p17
    let p19 := of_not_ne (fun hu => cl66 p0 hu p18)
    let p20 := fun hu => cl222 hu p19
    let p21 := fun hu => cl226 hu p13
    let p22 := of_not_ne (fun hu => cl26 hu p20 p21)
    let p23 := fun hu => cl146 hu p22
    let p24 := fun hu => cl360 hu
    let p25 := fun hu => cl345 p9 hu
    let p26 := fun hu => cl319 p13 hu
    let p27 := of_not_ne (fun hu => cl134 hu p25 p26)
    let p28 := fun hu => cl350 p27 hu
    let p29 := fun hu => cl403 hu
    let p30 := of_not_ne (fun hu => cl142 p28 hu p29)
    let p31 := fun hu => cl285 hu p30
    let p32 := of_not_ne (fun hu => cl404 p17 hu p31)
    let p33 := fun hu => cl245 p32 hu
    let p34 := fun hu => cl362 hu
    let p35 := fun hu => cl239 p32 hu
    let p36 := fun hu => cl363 hu
    let p37 := of_not_ne (fun hu => cl58 p35 p36 hu)
    let p38 := fun hu => cl292 p37 hu
    let p39 := of_not_ne (fun hu => cl138 p34 hu p38)
    let p40 := fun hu => cl348 hu p39
    let p41 := of_not_ne (fun hu => cl122 p33 p40 hu)
    let p42 := fun hu => cl343 hu p41
    let p43 := of_not_ne (fun hu => cl106 p24 hu p42)
    let p44 := fun hu => cl183 hu p43
    let p45 := fun hu => cl289 p37 hu
    let p46 := fun hu => cl203 hu p32
    let p47 := fun hu => cl389 hu p44 p45 p46
    let p48 := fun hu => cl232 hu p41
    let p49 := of_not_ne (fun hu => cl30 p47 hu p48)
    let p50 := fun hu => cl150 hu p49
    let p51 := of_not_ne (fun hu => cl2 p23 p50 hu)
    let p52 := of_not_ne (fun hu => cl390 hu p50 p47 p45)
    let p53 := fun hu => cl329 p52 hu
    let p54 := fun hu => cl364 hu
    let p55 := of_not_ne (fun hu => cl98 p53 p54 hu)
    let p56 := fun hu => cl298 hu p55
    let p57 := of_not_ne (fun hu => cl367 p51 hu p56 p47)
    cl369 p57 p56
  have cl427 : col 17 = 2 → col 13 ≠ 1 → col 16 ≠ 0 → col 10 ≠ 0 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl256 hu a0
    let p1 := of_not_ne (fun hu => cl42 a3 hu p0)
    let p2 := fun hu => cl261 p1 hu
    let p3 := of_not_ne (fun hu => cl130 a4 p2 hu)
    let p4 := fun hu => cl310 hu p3
    let p5 := of_not_ne (fun hu => cl66 a2 hu p4)
    let p6 := fun hu => cl222 hu p5
    let p7 := fun hu => cl226 hu a0
    let p8 := of_not_ne (fun hu => cl26 hu p6 p7)
    let p9 := fun hu => cl146 hu p8
    let p10 := fun hu => cl360 hu
    let p11 := of_not_ne (fun hu => cl404 p3 hu a1)
    let p12 := fun hu => cl245 p11 hu
    let p13 := fun hu => cl362 hu
    let p14 := fun hu => cl239 p11 hu
    let p15 := fun hu => cl363 hu
    let p16 := of_not_ne (fun hu => cl58 p14 p15 hu)
    let p17 := fun hu => cl292 p16 hu
    let p18 := of_not_ne (fun hu => cl138 p13 hu p17)
    let p19 := fun hu => cl348 hu p18
    let p20 := of_not_ne (fun hu => cl122 p12 p19 hu)
    let p21 := fun hu => cl343 hu p20
    let p22 := of_not_ne (fun hu => cl106 p10 hu p21)
    let p23 := fun hu => cl183 hu p22
    let p24 := fun hu => cl289 p16 hu
    let p25 := fun hu => cl203 hu p11
    let p26 := fun hu => cl389 hu p23 p24 p25
    let p27 := fun hu => cl232 hu p20
    let p28 := of_not_ne (fun hu => cl30 p26 hu p27)
    let p29 := fun hu => cl150 hu p28
    let p30 := of_not_ne (fun hu => cl2 p9 p29 hu)
    let p31 := of_not_ne (fun hu => cl390 hu p29 p26 p24)
    let p32 := fun hu => cl329 p31 hu
    let p33 := fun hu => cl364 hu
    let p34 := of_not_ne (fun hu => cl98 p32 p33 hu)
    let p35 := fun hu => cl298 hu p34
    let p36 := of_not_ne (fun hu => cl367 p30 hu p35 p26)
    cl369 p36 p35
  have cl428 : col 32 ≠ 0 → col 25 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl422 hu a0
    let p1 := of_not_ne (fun hu => cl102 hu p0 a1)
    let p2 := fun hu => cl305 hu p1
    let p3 := fun hu => cl415 hu
    let p4 := of_not_ne (fun hu => cl426 hu p1 a0)
    let p5 := fun hu => cl200 p4 hu
    let p6 := fun hu => cl403 hu
    let p7 := of_not_ne (fun hu => cl142 p5 hu p6)
    let p8 := fun hu => cl285 hu p7
    let p9 := fun hu => cl257 hu p1
    let p10 := fun hu => cl427 hu p8 p2 p9 a0
    let p11 := of_not_ne (fun hu => cl70 hu p3 p10)
    let p12 := fun hu => cl278 hu p11
    let p13 := of_not_ne (fun hu => cl54 p12 p8 hu)
    let p14 := fun hu => cl283 p13 hu
    let p15 := of_not_ne (fun hu => cl130 a0 hu p14)
    let p16 := fun hu => cl309 hu p15
    let p17 := of_not_ne (fun hu => cl66 p2 p16 hu)
    let p18 := fun hu => cl311 p11 hu
    let p19 := fun hu => cl338 p1 hu
    let p20 := fun hu => cl317 p11 hu
    let p21 := fun hu => cl351 hu p7
    let p22 := of_not_ne (fun hu => cl134 p20 p21 hu)
    let p23 := fun hu => cl346 hu p22
    let p24 := of_not_ne (fun hu => cl118 p19 hu p23)
    let p25 := fun hu => cl327 hu p24
    let p26 := of_not_ne (fun hu => cl82 p18 p25 hu)
    cl304 p17 p26
  have cl429 : col 35 = 1 → col 17 = 0 → col 29 ≠ 0 → col 32 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl361 hu
    let p1 := fun hu => cl363 hu
    let p2 := fun hu => cl248 hu a3
    let p3 := fun hu => cl252 hu a0
    let p4 := of_not_ne (fun hu => cl38 p2 p3 hu)
    let p5 := fun hu => cl241 p4 hu
    let p6 := of_not_ne (fun hu => cl58 hu p1 p5)
    let p7 := fun hu => cl287 p6 hu
    let p8 := fun hu => cl205 hu p4
    let p9 := fun hu => cl224 hu a1
    let p10 := fun hu => cl308 hu a3
    let p11 := fun hu => cl311 a1 hu
    let p12 := fun hu => cl317 a1 hu
    let p13 := fun hu => cl351 hu a0
    let p14 := of_not_ne (fun hu => cl134 p12 p13 hu)
    let p15 := fun hu => cl346 hu p14
    let p16 := of_not_ne (fun hu => cl118 a2 hu p15)
    let p17 := fun hu => cl327 hu p16
    let p18 := of_not_ne (fun hu => cl82 p11 p17 hu)
    let p19 := fun hu => cl304 hu p18
    let p20 := of_not_ne (fun hu => cl66 p10 hu p19)
    let p21 := fun hu => cl222 hu p20
    let p22 := of_not_ne (fun hu => cl26 p9 p21 hu)
    let p23 := fun hu => cl148 hu p22
    let p24 := of_not_ne (fun hu => cl410 hu p7 p8 p23)
    let p25 := fun hu => cl179 hu p24
    let p26 := fun hu => cl360 hu
    let p27 := fun hu => cl230 p24 hu
    let p28 := fun hu => cl247 p4 hu
    let p29 := of_not_ne (fun hu => cl122 p27 hu p28)
    let p30 := fun hu => cl342 hu p29
    let p31 := of_not_ne (fun hu => cl106 p26 p30 hu)
    let p32 := fun hu => cl184 hu p31
    let p33 := of_not_ne (fun hu => cl10 p25 hu p32)
    let p34 := fun hu => cl186 p33 hu
    let p35 := of_not_ne (fun hu => cl110 p0 p34 hu)
    let p36 := fun hu => cl274 hu p35
    let p37 := fun hu => cl149 hu p24
    let p38 := of_not_ne (fun hu => cl2 p37 hu p23)
    let p39 := fun hu => cl153 p38 hu
    let p40 := of_not_ne (fun hu => cl411 hu p36 p39 p8)
    let p41 := fun hu => cl207 p40 hu
    let p42 := of_not_ne (fun hu => cl50 hu p41 p36)
    let p43 := fun hu => cl275 p42 hu
    let p44 := fun hu => cl189 p33 hu
    let p45 := fun hu => cl213 p40 hu
    let p46 := of_not_ne (fun hu => cl86 p7 p45 hu)
    let p47 := fun hu => cl334 p46 hu
    cl126 p43 p44 p47
  have cl430 : col 6 ≠ 1 → col 3 ≠ 0 → col 17 = 0 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl361 hu
    let p1 := fun hu => cl363 hu
    let p2 := of_not_ne (fun hu => cl428 hu a3)
    let p3 := fun hu => cl248 hu p2
    let p4 := fun hu => cl314 a2 hu
    let p5 := fun hu => cl308 hu p2
    let p6 := of_not_ne (fun hu => cl381 a2 a3 p5 hu a0)
    let p7 := fun hu => cl198 hu p6
    let p8 := of_not_ne (fun hu => cl14 a1 p7 hu)
    let p9 := fun hu => cl196 p8 hu
    let p10 := of_not_ne (fun hu => cl114 p4 hu p9)
    let p11 := fun hu => cl243 hu p10
    let p12 := of_not_ne (fun hu => cl38 p3 p11 hu)
    let p13 := fun hu => cl241 p12 hu
    let p14 := of_not_ne (fun hu => cl58 hu p1 p13)
    let p15 := fun hu => cl287 p14 hu
    let p16 := fun hu => cl205 hu p12
    let p17 := fun hu => cl224 hu a2
    let p18 := of_not_ne (fun hu => cl26 p17 a0 hu)
    let p19 := fun hu => cl148 hu p18
    let p20 := of_not_ne (fun hu => cl410 hu p15 p16 p19)
    let p21 := fun hu => cl179 hu p20
    let p22 := fun hu => cl360 hu
    let p23 := fun hu => cl230 p20 hu
    let p24 := fun hu => cl247 p12 hu
    let p25 := of_not_ne (fun hu => cl122 p23 hu p24)
    let p26 := fun hu => cl342 hu p25
    let p27 := of_not_ne (fun hu => cl106 p22 p26 hu)
    let p28 := fun hu => cl184 hu p27
    let p29 := of_not_ne (fun hu => cl10 p21 hu p28)
    let p30 := fun hu => cl186 p29 hu
    let p31 := of_not_ne (fun hu => cl110 p0 p30 hu)
    let p32 := fun hu => cl274 hu p31
    let p33 := fun hu => cl149 hu p20
    let p34 := of_not_ne (fun hu => cl2 p33 hu p19)
    let p35 := fun hu => cl153 p34 hu
    let p36 := of_not_ne (fun hu => cl411 hu p32 p35 p16)
    let p37 := fun hu => cl207 p36 hu
    let p38 := of_not_ne (fun hu => cl50 hu p37 p32)
    let p39 := fun hu => cl275 p38 hu
    let p40 := fun hu => cl189 p29 hu
    let p41 := fun hu => cl213 p36 hu
    let p42 := of_not_ne (fun hu => cl86 p15 p41 hu)
    let p43 := fun hu => cl334 p42 hu
    cl126 p39 p40 p43
  have cl431 : col 17 = 0 → col 29 ≠ 0 → col 25 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl358 hu
    let p1 := of_not_ne (fun hu => cl428 hu a2)
    let p2 := fun hu => cl248 hu p1
    let p3 := fun hu => cl429 hu a0 a1 p1
    let p4 := fun hu => cl403 hu
    let p5 := of_not_ne (fun hu => cl142 hu p3 p4)
    let p6 := fun hu => cl200 hu p5
    let p7 := fun hu => cl311 a0 hu
    let p8 := fun hu => cl308 hu p1
    let p9 := of_not_ne (fun hu => cl430 hu p6 a0 a2)
    let p10 := fun hu => cl222 p9 hu
    let p11 := of_not_ne (fun hu => cl66 p8 p10 hu)
    let p12 := fun hu => cl304 p11 hu
    let p13 := of_not_ne (fun hu => cl82 p7 hu p12)
    let p14 := fun hu => cl327 p13 hu
    let p15 := of_not_ne (fun hu => cl118 a1 p14 hu)
    let p16 := fun hu => cl199 hu p15
    let p17 := of_not_ne (fun hu => cl14 p6 hu p16)
    let p18 := fun hu => cl192 p17 hu
    let p19 := of_not_ne (fun hu => cl419 a0 p6 hu p18)
    let p20 := fun hu => cl244 hu p19
    let p21 := of_not_ne (fun hu => cl38 p2 hu p20)
    let p22 := fun hu => cl204 hu p21
    let p23 := fun hu => cl360 hu
    let p24 := fun hu => cl147 hu p9
    let p25 := of_not_ne (fun hu => cl392 hu p24 p22)
    let p26 := fun hu => cl230 p25 hu
    let p27 := fun hu => cl246 p21 hu
    let p28 := of_not_ne (fun hu => cl122 p26 p27 hu)
    let p29 := fun hu => cl343 hu p28
    let p30 := of_not_ne (fun hu => cl106 p23 hu p29)
    let p31 := fun hu => cl183 hu p30
    let p32 := fun hu => cl179 hu p25
    let p33 := of_not_ne (fun hu => cl10 p32 p31 hu)
    let p34 := fun hu => cl190 p33 hu
    let p35 := fun hu => cl227 p25 hu
    let p36 := fun hu => cl388 hu p34 p35
    let p37 := fun hu => cl377 hu p31 p34 p36
    let p38 := of_not_ne (fun hu => cl18 hu p22 p37)
    let p39 := fun hu => cl209 p38 hu
    let p40 := fun hu => cl149 hu p25
    let p41 := of_not_ne (fun hu => cl2 p40 p24 hu)
    let p42 := fun hu => cl154 p41 hu
    let p43 := of_not_ne (fun hu => cl78 p39 hu p42)
    let p44 := fun hu => cl321 hu p43
    let p45 := fun hu => cl206 p38 hu
    let p46 := fun hu => cl361 hu
    let p47 := fun hu => cl187 p33 hu
    let p48 := of_not_ne (fun hu => cl110 p46 hu p47)
    let p49 := fun hu => cl273 hu p48
    let p50 := of_not_ne (fun hu => cl50 p45 p49 hu)
    let p51 := fun hu => cl271 p50 hu
    cl74 p0 p44 p51
  have cl432 : col 25 = 0 → col 25 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl338 a0 hu
    let p1 := of_not_ne (fun hu => cl428 hu a1)
    let p2 := fun hu => cl281 hu p1
    let p3 := fun hu => cl431 hu p0 a1
    let p4 := fun hu => cl415 hu
    let p5 := of_not_ne (fun hu => cl70 p3 p4 hu)
    let p6 := fun hu => cl280 hu p5
    let p7 := of_not_ne (fun hu => cl54 p2 hu p6)
    let p8 := fun hu => cl285 p7 hu
    let p9 := fun hu => cl403 hu
    let p10 := of_not_ne (fun hu => cl142 hu p8 p9)
    let p11 := fun hu => cl350 hu p10
    let p12 := fun hu => cl319 p5 hu
    let p13 := of_not_ne (fun hu => cl134 p11 hu p12)
    let p14 := fun hu => cl345 hu p13
    let p15 := fun hu => cl200 hu p10
    let p16 := fun hu => cl218 hu a0
    let p17 := fun hu => cl217 hu p5
    let p18 := of_not_ne (fun hu => cl22 p16 hu p17)
    let p19 := fun hu => cl192 hu p18
    let p20 := of_not_ne (fun hu => cl14 p15 p19 hu)
    let p21 := fun hu => cl199 p20 hu
    cl118 p0 p14 p21
  have cl433 : col 25 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl358 hu
    let p1 := of_not_ne (fun hu => cl428 hu a0)
    let p2 := fun hu => cl248 hu p1
    let p3 := fun hu => cl415 hu
    let p4 := fun hu => cl260 hu p1
    let p5 := fun hu => cl432 hu a0
    let p6 := of_not_ne (fun hu => cl102 p5 hu a0)
    let p7 := fun hu => cl258 hu p6
    let p8 := of_not_ne (fun hu => cl42 p4 p7 hu)
    let p9 := fun hu => cl256 p8 hu
    let p10 := of_not_ne (fun hu => cl70 hu p3 p9)
    let p11 := fun hu => cl421 hu p6
    let p12 := fun hu => cl219 hu p6
    let p13 := of_not_ne (fun hu => cl419 p10 p11 hu p12)
    let p14 := fun hu => cl244 hu p13
    let p15 := of_not_ne (fun hu => cl38 p2 hu p14)
    let p16 := fun hu => cl204 hu p15
    let p17 := fun hu => cl360 hu
    let p18 := fun hu => cl308 hu p1
    let p19 := fun hu => cl339 p6 hu
    let p20 := of_not_ne (fun hu => cl381 p10 a0 p18 p19 hu)
    let p21 := fun hu => cl147 hu p20
    let p22 := of_not_ne (fun hu => cl392 hu p21 p16)
    let p23 := fun hu => cl230 p22 hu
    let p24 := fun hu => cl246 p15 hu
    let p25 := of_not_ne (fun hu => cl122 p23 p24 hu)
    let p26 := fun hu => cl343 hu p25
    let p27 := of_not_ne (fun hu => cl106 p17 hu p26)
    let p28 := fun hu => cl183 hu p27
    let p29 := fun hu => cl179 hu p22
    let p30 := of_not_ne (fun hu => cl10 p29 p28 hu)
    let p31 := fun hu => cl190 p30 hu
    let p32 := fun hu => cl227 p22 hu
    let p33 := fun hu => cl388 hu p31 p32
    let p34 := fun hu => cl377 hu p28 p31 p33
    let p35 := of_not_ne (fun hu => cl18 hu p16 p34)
    let p36 := fun hu => cl209 p35 hu
    let p37 := fun hu => cl149 hu p22
    let p38 := of_not_ne (fun hu => cl2 p37 p21 hu)
    let p39 := fun hu => cl154 p38 hu
    let p40 := of_not_ne (fun hu => cl78 p36 hu p39)
    let p41 := fun hu => cl321 hu p40
    let p42 := fun hu => cl206 p35 hu
    let p43 := fun hu => cl361 hu
    let p44 := fun hu => cl187 p30 hu
    let p45 := of_not_ne (fun hu => cl110 p43 hu p44)
    let p46 := fun hu => cl273 hu p45
    let p47 := of_not_ne (fun hu => cl50 p42 p46 hu)
    let p48 := fun hu => cl271 p47 hu
    cl74 p0 p41 p48
  have cl436 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl220 a0 hu
    cl433 p0
  have cl437 : col 10 = 2 → False := fun a0 =>
    let p0 := fun hu => cl259 a0 hu
    cl433 p0
  have cl438 : col 16 = 2 → False := fun a0 =>
    let p0 := fun hu => cl307 a0 hu
    cl433 p0
  have cl439 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl340 hu a0
    cl433 p0
  have cl440 : col 9 = 2 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl361 hu
    let p1 := fun hu => cl363 hu
    let p2 := fun hu => cl241 a0 hu
    let p3 := of_not_ne (fun hu => cl58 hu p1 p2)
    let p4 := fun hu => cl287 p3 hu
    let p5 := fun hu => cl205 hu a0
    let p6 := fun hu => cl224 hu a1
    let p7 := fun hu => cl254 hu a1
    let p8 := fun hu => cl437 hu
    let p9 := of_not_ne (fun hu => cl42 p7 hu p8)
    let p10 := fun hu => cl261 p9 hu
    let p11 := fun hu => cl250 a0 hu
    let p12 := of_not_ne (fun hu => cl130 hu p10 p11)
    let p13 := fun hu => cl308 hu p12
    let p14 := fun hu => cl438 hu
    let p15 := of_not_ne (fun hu => cl66 p13 hu p14)
    let p16 := fun hu => cl222 hu p15
    let p17 := of_not_ne (fun hu => cl26 p6 p16 hu)
    let p18 := fun hu => cl148 hu p17
    let p19 := of_not_ne (fun hu => cl410 hu p4 p5 p18)
    let p20 := fun hu => cl179 hu p19
    let p21 := fun hu => cl360 hu
    let p22 := fun hu => cl230 p19 hu
    let p23 := fun hu => cl247 a0 hu
    let p24 := of_not_ne (fun hu => cl122 p22 hu p23)
    let p25 := fun hu => cl342 hu p24
    let p26 := of_not_ne (fun hu => cl106 p21 p25 hu)
    let p27 := fun hu => cl184 hu p26
    let p28 := of_not_ne (fun hu => cl10 p20 hu p27)
    let p29 := fun hu => cl186 p28 hu
    let p30 := of_not_ne (fun hu => cl110 p0 p29 hu)
    let p31 := fun hu => cl274 hu p30
    let p32 := fun hu => cl149 hu p19
    let p33 := of_not_ne (fun hu => cl2 p32 hu p18)
    let p34 := fun hu => cl153 p33 hu
    let p35 := of_not_ne (fun hu => cl411 hu p31 p34 p5)
    let p36 := fun hu => cl207 p35 hu
    let p37 := of_not_ne (fun hu => cl50 hu p36 p31)
    let p38 := fun hu => cl275 p37 hu
    let p39 := fun hu => cl189 p28 hu
    let p40 := fun hu => cl213 p35 hu
    let p41 := of_not_ne (fun hu => cl86 p4 p40 hu)
    let p42 := fun hu => cl334 p41 hu
    cl126 p38 p39 p42
  have cl441 : col 9 = 0 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl278 hu a1
    let p1 := fun hu => cl251 a0 hu
    let p2 := fun hu => cl402 a0 hu
    let p3 := of_not_ne (fun hu => cl142 p1 hu p2)
    let p4 := fun hu => cl285 hu p3
    let p5 := of_not_ne (fun hu => cl54 p0 p4 hu)
    let p6 := fun hu => cl248 a0 hu
    let p7 := fun hu => cl254 hu a1
    let p8 := fun hu => cl437 hu
    let p9 := of_not_ne (fun hu => cl42 p7 hu p8)
    let p10 := fun hu => cl261 p9 hu
    let p11 := of_not_ne (fun hu => cl130 p6 p10 hu)
    cl283 p5 p11
  have cl442 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl441 hu a0
    let p1 := fun hu => cl440 hu a0
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl252 p2 hu
    let p4 := fun hu => cl403 hu
    let p5 := of_not_ne (fun hu => cl142 hu p3 p4)
    let p6 := fun hu => cl200 hu p5
    let p7 := fun hu => cl215 hu a0
    let p8 := fun hu => cl436 hu
    let p9 := of_not_ne (fun hu => cl22 p7 hu p8)
    let p10 := fun hu => cl192 hu p9
    let p11 := fun hu => cl314 a0 hu
    let p12 := fun hu => cl243 p2 hu
    let p13 := of_not_ne (fun hu => cl114 p11 p12 hu)
    let p14 := fun hu => cl196 hu p13
    cl14 p6 p10 p14
  have cl443 : col 17 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl442 hu
    let p1 := fun hu => cl415 hu
    cl70 p0 p1 a0
  have cl444 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl226 a0 hu
    cl443 p0
  have cl445 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl280 a0 hu
    cl443 p0
  have cl446 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl313 hu a0
    cl443 p0
  have cl448 : col 33 = 2 → False := fun a0 =>
    let p0 := fun hu => cl319 hu a0
    cl443 p0
  have cl449 : col 9 = 1 → False := fun a0 =>
    let p0 := fun hu => cl358 hu
    let p1 := fun hu => cl204 hu a0
    let p2 := fun hu => cl360 hu
    let p3 := fun hu => cl252 a0 hu
    let p4 := fun hu => cl403 hu
    let p5 := of_not_ne (fun hu => cl142 hu p3 p4)
    let p6 := fun hu => cl350 hu p5
    let p7 := fun hu => cl448 hu
    let p8 := of_not_ne (fun hu => cl134 p6 hu p7)
    let p9 := fun hu => cl345 hu p8
    let p10 := fun hu => cl439 hu
    let p11 := of_not_ne (fun hu => cl118 hu p9 p10)
    let p12 := fun hu => cl326 hu p11
    let p13 := fun hu => cl446 hu
    let p14 := of_not_ne (fun hu => cl82 p12 hu p13)
    let p15 := fun hu => cl303 hu p14
    let p16 := fun hu => cl438 hu
    let p17 := of_not_ne (fun hu => cl66 hu p15 p16)
    let p18 := fun hu => cl221 hu p17
    let p19 := fun hu => cl444 hu
    let p20 := of_not_ne (fun hu => cl26 p18 hu p19)
    let p21 := fun hu => cl147 hu p20
    let p22 := of_not_ne (fun hu => cl392 hu p21 p1)
    let p23 := fun hu => cl230 p22 hu
    let p24 := fun hu => cl246 a0 hu
    let p25 := of_not_ne (fun hu => cl122 p23 p24 hu)
    let p26 := fun hu => cl343 hu p25
    let p27 := of_not_ne (fun hu => cl106 p2 hu p26)
    let p28 := fun hu => cl183 hu p27
    let p29 := fun hu => cl179 hu p22
    let p30 := of_not_ne (fun hu => cl10 p29 p28 hu)
    let p31 := fun hu => cl190 p30 hu
    let p32 := fun hu => cl227 p22 hu
    let p33 := fun hu => cl388 hu p31 p32
    let p34 := fun hu => cl377 hu p28 p31 p33
    let p35 := of_not_ne (fun hu => cl18 hu p1 p34)
    let p36 := fun hu => cl209 p35 hu
    let p37 := fun hu => cl149 hu p22
    let p38 := of_not_ne (fun hu => cl2 p37 p21 hu)
    let p39 := fun hu => cl154 p38 hu
    let p40 := of_not_ne (fun hu => cl78 p36 hu p39)
    let p41 := fun hu => cl321 hu p40
    let p42 := fun hu => cl206 p35 hu
    let p43 := fun hu => cl361 hu
    let p44 := fun hu => cl187 p30 hu
    let p45 := of_not_ne (fun hu => cl110 p43 hu p44)
    let p46 := fun hu => cl273 hu p45
    let p47 := of_not_ne (fun hu => cl50 p42 p46 hu)
    let p48 := fun hu => cl271 p47 hu
    cl74 p0 p41 p48
  have cl450 : col 32 = 1 → False := fun a0 =>
    let p0 := fun hu => cl282 hu a0
    let p1 := fun hu => cl445 hu
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl284 p2 hu
    let p4 := fun hu => cl403 hu
    let p5 := of_not_ne (fun hu => cl142 p3 hu p4)
    let p6 := fun hu => cl448 hu
    let p7 := fun hu => cl309 hu a0
    let p8 := fun hu => cl438 hu
    let p9 := of_not_ne (fun hu => cl66 hu p7 p8)
    let p10 := fun hu => cl302 p9 hu
    let p11 := fun hu => cl446 hu
    let p12 := of_not_ne (fun hu => cl82 p10 hu p11)
    let p13 := fun hu => cl327 p12 hu
    let p14 := of_not_ne (fun hu => cl418 p5 p6 hu p13)
    let p15 := fun hu => cl439 hu
    let p16 := of_not_ne (fun hu => cl118 hu p13 p15)
    cl197 p14 p16
  have cl451 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl308 hu a0
    let p1 := fun hu => cl438 hu
    let p2 := of_not_ne (fun hu => cl66 p0 hu p1)
    let p3 := fun hu => cl303 p2 hu
    let p4 := fun hu => cl446 hu
    let p5 := of_not_ne (fun hu => cl82 hu p3 p4)
    let p6 := fun hu => cl326 p5 hu
    let p7 := fun hu => cl439 hu
    let p8 := of_not_ne (fun hu => cl118 p6 hu p7)
    let p9 := fun hu => cl281 hu a0
    let p10 := fun hu => cl445 hu
    let p11 := of_not_ne (fun hu => cl54 p9 hu p10)
    let p12 := fun hu => cl285 p11 hu
    let p13 := fun hu => cl403 hu
    let p14 := of_not_ne (fun hu => cl142 hu p12 p13)
    let p15 := fun hu => cl350 hu p14
    let p16 := fun hu => cl448 hu
    let p17 := of_not_ne (fun hu => cl134 p15 hu p16)
    cl345 p8 p17
  have cl452 : col 32 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl450 hu
    cl130 p0 p1 a0
  have cl453 : col 9 = 2 → False := fun a0 =>
    let p0 := fun hu => cl250 a0 hu
    cl452 p0
  have cl454 : col 9 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl449 hu
    let p1 := fun hu => cl453 hu
    cl38 a0 p0 p1
  have cl455 : col 4 = 0 → False := fun a0 =>
    let p0 := fun hu => cl203 a0 hu
    cl454 p0
  have cl456 : col 14 = 0 → False := fun a0 =>
    let p0 := fun hu => cl239 hu a0
    cl454 p0
  have cl458 : col 30 = 0 → False := fun a0 =>
    let p0 := fun hu => cl245 hu a0
    cl454 p0
  have cl459 : col 35 = 0 → False := fun a0 =>
    let p0 := fun hu => cl251 hu a0
    cl454 p0
  have cl460 : col 14 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl456 hu
    let p1 := fun hu => cl363 hu
    cl58 p0 p1 a0
  have cl462 : col 35 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl459 hu
    let p1 := fun hu => cl403 hu
    cl142 p0 a0 p1
  have cl463 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl289 hu a0
    cl460 p0
  have cl464 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl292 hu a0
    cl460 p0
  have cl467 : col 33 = 1 → False := fun a0 =>
    let p0 := fun hu => cl351 a0 hu
    cl462 p0
  have cl468 : col 34 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl362 hu
    let p1 := fun hu => cl464 hu
    cl138 p0 a0 p1
  have cl470 : col 33 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl467 hu
    let p1 := fun hu => cl448 hu
    cl134 a0 p0 p1
  have cl471 : col 30 = 1 → False := fun a0 =>
    let p0 := fun hu => cl348 a0 hu
    cl468 p0
  have cl472 : col 29 = 0 → False := fun a0 =>
    let p0 := fun hu => cl344 a0 hu
    cl470 p0
  have cl473 : col 30 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl458 hu
    let p1 := fun hu => cl471 hu
    cl122 p0 p1 a0
  have cl474 : col 29 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl472 hu
    let p1 := fun hu => cl439 hu
    cl118 p0 a0 p1
  have cl475 : col 7 = 2 → False := fun a0 =>
    let p0 := fun hu => cl232 a0 hu
    cl473 p0
  have cl476 : col 26 = 2 → False := fun a0 =>
    let p0 := fun hu => cl343 a0 hu
    cl473 p0
  have cl477 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl327 a0 hu
    cl474 p0
  have cl478 : col 26 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl360 hu
    let p1 := fun hu => cl476 hu
    cl106 p0 a0 p1
  have cl479 : col 20 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl477 hu
    let p1 := fun hu => cl446 hu
    cl82 a0 p0 p1
  have cl480 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl183 a0 hu
    cl478 p0
  have cl481 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl302 a0 hu
    cl479 p0
  have cl482 : col 7 = 0 → False := fun a0 =>
    let p0 := fun hu => cl480 hu
    let p1 := fun hu => cl463 hu
    let p2 := fun hu => cl455 hu
    cl389 a0 p0 p1 p2
  have cl483 : col 16 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl481 hu
    let p1 := fun hu => cl438 hu
    cl66 p0 a0 p1
  have cl485 : col 7 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl482 hu
    let p1 := fun hu => cl475 hu
    cl30 p0 a0 p1
  have cl486 : col 6 = 1 → False := fun a0 =>
    let p0 := fun hu => cl222 a0 hu
    cl483 p0
  have cl488 : col 0 = 1 → False := fun a0 =>
    let p0 := fun hu => cl150 a0 hu
    cl485 p0
  have cl489 : col 15 = 1 → False := fun a0 =>
    let p0 := fun hu => cl228 hu a0
    cl485 p0
  have cl490 : col 6 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl486 hu
    let p1 := fun hu => cl444 hu
    cl26 a0 p0 p1
  have cl491 : col 21 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl488 hu
    let p1 := fun hu => cl482 hu
    let p2 := fun hu => cl463 hu
    cl390 a0 p0 p1 p2
  have cl493 : col 0 = 0 → False := fun a0 =>
    let p0 := fun hu => cl146 a0 hu
    cl490 p0
  have cl500 : col 0 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl493 hu
    let p1 := fun hu => cl488 hu
    cl2 p0 p1 a0
  have cl503 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl157 hu a0
    cl500 p0
  have cl505 : col 15 = 2 → False := fun a0 =>
    let p0 := fun hu => cl301 a0 hu
    let p1 := fun hu => cl64 hu a0
    let p2 := fun hu => cl388 hu p0 p1
    cl491 p2
  have cl508 : col 23 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl369 a0 hu)
    cl505 p0
  have cl509 : col 15 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl489 hu
    let p1 := fun hu => cl505 hu
    cl62 a0 p0 p1
  have cl510 : False := 
    let p0 := of_not_ne (fun hu => cl509 hu)
    let p1 := fun hu => cl508 hu
    let p2 := fun hu => cl503 hu
    let p3 := of_not_ne (fun hu => cl94 hu p1 p2)
    cl293 p0 p3
  exact cl510
