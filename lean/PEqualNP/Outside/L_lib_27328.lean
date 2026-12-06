import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27328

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

end PEqualNP.Outside.L_lib_27328

open PEqualNP.Outside.L_lib_27328 in
theorem PEqualNP.Outside.L_lib_27328 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 13), (0, 14), (0, 23), (1, 3), (1, 23), (1, 24), (1, 25), (2, 5), (2, 7), (2, 14), (2, 25), (3, 14), (3, 26), (4, 6), (4, 17), (4, 18), (4, 21), (5, 21), (5, 24), (6, 7), (6, 14), (7, 8), (7, 18), (8, 20), (8, 24), (8, 25), (9, 14), (9, 22), (9, 26), (10, 14), (10, 18), (10, 21), (11, 14), (11, 16), (11, 21), (12, 16), (12, 17), (12, 21), (12, 27), (13, 15), (13, 22), (13, 26), (14, 15), (14, 17), (14, 19), (14, 20), (14, 24), (14, 27), (15, 16), (16, 22), (18, 20), (19, 23), (19, 25), (22, 27), (23, 26)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 2) (col0 14) (col0 n)
  have h : ∀ e ∈ [(0, 13), (0, 14), (0, 23), (1, 3), (1, 23), (1, 24), (1, 25), (2, 5), (2, 7), (2, 14), (2, 25), (3, 14), (3, 26), (4, 6), (4, 17), (4, 18), (4, 21), (5, 21), (5, 24), (6, 7), (6, 14), (7, 8), (7, 18), (8, 20), (8, 24), (8, 25), (9, 14), (9, 22), (9, 26), (10, 14), (10, 18), (10, 21), (11, 14), (11, 16), (11, 21), (12, 16), (12, 17), (12, 21), (12, 27), (13, 15), (13, 22), (13, 26), (14, 15), (14, 17), (14, 19), (14, 20), (14, 24), (14, 27), (15, 16), (16, 22), (18, 20), (19, 23), (19, 25), (22, 27), (23, 26)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 2) (col0 14) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 2 = 0 := perm_left (col0 2) (col0 14)
  have cv0 : col 14 = 1 := perm_right (col0 2) (col0 14) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨e7, h⟩ := peel h
  have ⟨e8, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e54 := (peel h).1
  have cl0 : col 2 ≠ 0 → False := fun h => h cu0
  have cl1 : col 14 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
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
  have cl114 : col 0 = 0 → col 13 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl116 : col 0 = 2 → col 13 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl118 : col 0 = 1 → col 14 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl120 : col 0 = 0 → col 23 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl122 : col 0 = 2 → col 23 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl123 : col 1 = 0 → col 3 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl125 : col 1 = 2 → col 3 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl126 : col 1 = 0 → col 23 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl127 : col 1 = 1 → col 23 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl128 : col 1 = 2 → col 23 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl129 : col 1 = 0 → col 24 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl131 : col 1 = 2 → col 24 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl133 : col 1 = 1 → col 25 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl134 : col 1 = 2 → col 25 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl135 : col 2 = 0 → col 5 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl138 : col 2 = 0 → col 7 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl144 : col 2 = 0 → col 25 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl148 : col 3 = 1 → col 14 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl150 : col 3 = 0 → col 26 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl152 : col 3 = 2 → col 26 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl153 : col 4 = 0 → col 6 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl156 : col 4 = 0 → col 17 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl158 : col 4 = 2 → col 17 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl160 : col 4 = 1 → col 18 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl161 : col 4 = 2 → col 18 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl163 : col 4 = 1 → col 21 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl164 : col 4 = 2 → col 21 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl166 : col 5 = 1 → col 21 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl170 : col 5 = 2 → col 24 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl173 : col 6 = 2 → col 7 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl175 : col 6 = 1 → col 14 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl178 : col 7 = 1 → col 8 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl179 : col 7 = 2 → col 8 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl181 : col 7 = 1 → col 18 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl182 : col 7 = 2 → col 18 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl183 : col 8 = 0 → col 20 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl185 : col 8 = 2 → col 20 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl186 : col 8 = 0 → col 24 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl188 : col 8 = 2 → col 24 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl190 : col 8 = 1 → col 25 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl191 : col 8 = 2 → col 25 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl193 : col 9 = 1 → col 14 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl195 : col 9 = 0 → col 22 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl197 : col 9 = 2 → col 22 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl198 : col 9 = 0 → col 26 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl200 : col 9 = 2 → col 26 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl202 : col 10 = 1 → col 14 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl204 : col 10 = 0 → col 18 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl206 : col 10 = 2 → col 18 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl207 : col 10 = 0 → col 21 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl209 : col 10 = 2 → col 21 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl211 : col 11 = 1 → col 14 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl213 : col 11 = 0 → col 16 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl215 : col 11 = 2 → col 16 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl216 : col 11 = 0 → col 21 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl218 : col 11 = 2 → col 21 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl219 : col 12 = 0 → col 16 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl220 : col 12 = 1 → col 16 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl221 : col 12 = 2 → col 16 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl222 : col 12 = 0 → col 17 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl224 : col 12 = 2 → col 17 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl225 : col 12 = 0 → col 21 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl226 : col 12 = 1 → col 21 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl227 : col 12 = 2 → col 21 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl228 : col 12 = 0 → col 27 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl230 : col 12 = 2 → col 27 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl231 : col 13 = 0 → col 15 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl233 : col 13 = 2 → col 15 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl234 : col 13 = 0 → col 22 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl235 : col 13 = 1 → col 22 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl236 : col 13 = 2 → col 22 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl237 : col 13 = 0 → col 26 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl238 : col 13 = 1 → col 26 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl239 : col 13 = 2 → col 26 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl241 : col 14 = 1 → col 15 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl244 : col 14 = 1 → col 17 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl247 : col 14 = 1 → col 19 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl250 : col 14 = 1 → col 20 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl253 : col 14 = 1 → col 24 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl256 : col 14 = 1 → col 27 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl258 : col 15 = 0 → col 16 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl260 : col 15 = 2 → col 16 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl261 : col 16 = 0 → col 22 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl262 : col 16 = 1 → col 22 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl263 : col 16 = 2 → col 22 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl264 : col 18 = 0 → col 20 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl266 : col 18 = 2 → col 20 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl267 : col 19 = 0 → col 23 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl272 : col 19 = 2 → col 25 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl273 : col 22 = 0 → col 27 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl275 : col 22 = 2 → col 27 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl277 : col 23 = 1 → col 26 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl278 : col 23 = 2 → col 26 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl283 : col 0 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl118 a0 p0
  have cl284 : col 5 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl135 p0 a0
  have cl285 : col 7 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl138 p0 a0
  have cl286 : col 25 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl144 p0 a0
  have cl287 : col 3 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl148 a0 p0
  have cl288 : col 6 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl175 a0 p0
  have cl289 : col 9 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl193 a0 p0
  have cl290 : col 10 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl202 a0 p0
  have cl291 : col 11 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl211 a0 p0
  have cl292 : col 15 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl241 p0 a0
  have cl293 : col 17 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl244 p0 a0
  have cl294 : col 19 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl247 p0 a0
  have cl295 : col 20 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl250 p0 a0
  have cl296 : col 24 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl253 p0 a0
  have cl297 : col 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl256 p0 a0
  have cl298 : col 25 = 2 → col 26 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl287 hu
    let p1 := fun hu => cl152 hu a1
    let p2 := of_not_ne (fun hu => cl14 hu p0 p1)
    let p3 := fun hu => cl123 hu p2
    let p4 := fun hu => cl134 hu a0
    let p5 := of_not_ne (fun hu => cl6 p3 hu p4)
    let p6 := fun hu => cl294 hu
    let p7 := fun hu => cl272 hu a0
    let p8 := of_not_ne (fun hu => cl78 hu p6 p7)
    let p9 := fun hu => cl267 p8 hu
    let p10 := fun hu => cl278 hu a1
    let p11 := of_not_ne (fun hu => cl94 p9 hu p10)
    cl127 p5 p11
  have cl299 : col 26 = 2 → col 27 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl290 hu
    let p1 := fun hu => cl295 hu
    let p2 := fun hu => cl296 hu
    let p3 := fun hu => cl287 hu
    let p4 := fun hu => cl152 hu a0
    let p5 := of_not_ne (fun hu => cl14 hu p3 p4)
    let p6 := fun hu => cl123 hu p5
    let p7 := fun hu => cl286 hu
    let p8 := fun hu => cl298 hu a0
    let p9 := of_not_ne (fun hu => cl102 p7 hu p8)
    let p10 := fun hu => cl133 hu p9
    let p11 := of_not_ne (fun hu => cl6 p6 p10 hu)
    let p12 := fun hu => cl131 p11 hu
    let p13 := of_not_ne (fun hu => cl98 hu p2 p12)
    let p14 := fun hu => cl186 hu p13
    let p15 := fun hu => cl190 hu p9
    let p16 := of_not_ne (fun hu => cl34 p14 p15 hu)
    let p17 := fun hu => cl185 p16 hu
    let p18 := of_not_ne (fun hu => cl82 hu p1 p17)
    let p19 := fun hu => cl264 hu p18
    let p20 := fun hu => cl285 hu
    let p21 := fun hu => cl179 hu p16
    let p22 := of_not_ne (fun hu => cl30 p20 hu p21)
    let p23 := fun hu => cl181 p22 hu
    let p24 := of_not_ne (fun hu => cl74 p19 p23 hu)
    let p25 := fun hu => cl206 hu p24
    let p26 := of_not_ne (fun hu => cl42 hu p0 p25)
    let p27 := fun hu => cl289 hu
    let p28 := fun hu => cl200 hu a0
    let p29 := of_not_ne (fun hu => cl38 hu p27 p28)
    let p30 := fun hu => cl195 p29 hu
    let p31 := fun hu => cl275 hu a1
    let p32 := of_not_ne (fun hu => cl90 p30 hu p31)
    let p33 := fun hu => cl262 hu p32
    let p34 := fun hu => cl235 hu p32
    let p35 := fun hu => cl239 hu a0
    let p36 := of_not_ne (fun hu => cl54 hu p34 p35)
    let p37 := fun hu => cl231 p36 hu
    let p38 := fun hu => cl292 hu
    let p39 := of_not_ne (fun hu => cl62 p37 p38 hu)
    let p40 := fun hu => cl260 p39 hu
    let p41 := of_not_ne (fun hu => cl66 hu p33 p40)
    let p42 := fun hu => cl219 hu p41
    let p43 := fun hu => cl230 hu a1
    let p44 := of_not_ne (fun hu => cl50 p42 hu p43)
    let p45 := fun hu => cl226 p44 hu
    let p46 := fun hu => cl213 hu p41
    let p47 := fun hu => cl291 hu
    let p48 := of_not_ne (fun hu => cl46 p46 p47 hu)
    let p49 := fun hu => cl218 p48 hu
    let p50 := of_not_ne (fun hu => cl86 hu p45 p49)
    cl207 p26 p50
  have cl300 : col 1 = 2 → col 8 ≠ 1 → col 27 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl290 hu
    let p1 := fun hu => cl295 hu
    let p2 := fun hu => cl296 hu
    let p3 := fun hu => cl131 a0 hu
    let p4 := of_not_ne (fun hu => cl98 hu p2 p3)
    let p5 := fun hu => cl186 hu p4
    let p6 := of_not_ne (fun hu => cl34 p5 a1 hu)
    let p7 := fun hu => cl185 p6 hu
    let p8 := of_not_ne (fun hu => cl82 hu p1 p7)
    let p9 := fun hu => cl264 hu p8
    let p10 := fun hu => cl285 hu
    let p11 := fun hu => cl179 hu p6
    let p12 := of_not_ne (fun hu => cl30 p10 hu p11)
    let p13 := fun hu => cl181 p12 hu
    let p14 := of_not_ne (fun hu => cl74 p9 p13 hu)
    let p15 := fun hu => cl206 hu p14
    let p16 := of_not_ne (fun hu => cl42 hu p0 p15)
    let p17 := fun hu => cl207 p16 hu
    let p18 := fun hu => cl287 hu
    let p19 := fun hu => cl125 a0 hu
    let p20 := of_not_ne (fun hu => cl14 hu p18 p19)
    let p21 := fun hu => cl150 p20 hu
    let p22 := fun hu => cl299 hu a2
    let p23 := of_not_ne (fun hu => cl106 p21 hu p22)
    let p24 := fun hu => cl238 hu p23
    let p25 := fun hu => cl277 hu p23
    let p26 := fun hu => cl128 a0 hu
    let p27 := of_not_ne (fun hu => cl94 hu p25 p26)
    let p28 := fun hu => cl120 hu p27
    let p29 := fun hu => cl283 hu
    let p30 := of_not_ne (fun hu => cl2 p28 p29 hu)
    let p31 := fun hu => cl116 p30 hu
    let p32 := of_not_ne (fun hu => cl54 hu p24 p31)
    let p33 := fun hu => cl234 p32 hu
    let p34 := fun hu => cl275 hu a2
    let p35 := of_not_ne (fun hu => cl90 p33 hu p34)
    let p36 := fun hu => cl262 hu p35
    let p37 := fun hu => cl231 p32 hu
    let p38 := fun hu => cl292 hu
    let p39 := of_not_ne (fun hu => cl62 p37 p38 hu)
    let p40 := fun hu => cl260 p39 hu
    let p41 := of_not_ne (fun hu => cl66 hu p36 p40)
    let p42 := fun hu => cl219 hu p41
    let p43 := fun hu => cl230 hu a2
    let p44 := of_not_ne (fun hu => cl50 p42 hu p43)
    let p45 := fun hu => cl226 p44 hu
    let p46 := fun hu => cl213 hu p41
    let p47 := fun hu => cl291 hu
    let p48 := of_not_ne (fun hu => cl46 p46 p47 hu)
    let p49 := fun hu => cl218 p48 hu
    cl86 p17 p45 p49
  have cl301 : col 13 = 0 → col 23 ≠ 0 → col 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl237 a0 hu
    let p1 := of_not_ne (fun hu => cl106 p0 hu a2)
    let p2 := fun hu => cl277 hu p1
    let p3 := fun hu => cl114 hu a0
    let p4 := fun hu => cl283 hu
    let p5 := of_not_ne (fun hu => cl2 p3 p4 hu)
    let p6 := fun hu => cl122 p5 hu
    cl94 a1 p2 p6
  have cl302 : col 21 = 2 → col 18 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl290 hu
    let p1 := fun hu => cl209 hu a0
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl204 p2 hu
    let p4 := of_not_ne (fun hu => cl74 p3 hu a1)
    let p5 := fun hu => cl160 hu p4
    let p6 := fun hu => cl164 hu a0
    let p7 := of_not_ne (fun hu => cl18 hu p5 p6)
    let p8 := fun hu => cl153 p7 hu
    let p9 := fun hu => cl288 hu
    let p10 := fun hu => cl285 hu
    let p11 := fun hu => cl181 hu p4
    let p12 := of_not_ne (fun hu => cl30 p10 p11 hu)
    let p13 := fun hu => cl173 hu p12
    cl26 p8 p9 p13
  have cl303 : col 25 = 1 → col 27 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl133 hu a0
    let p1 := fun hu => cl190 hu a0
    let p2 := fun hu => cl300 hu p1 a1
    let p3 := of_not_ne (fun hu => cl6 hu p0 p2)
    let p4 := fun hu => cl126 p3 hu
    let p5 := fun hu => cl299 hu a1
    let p6 := fun hu => cl301 hu p4 p5
    let p7 := fun hu => cl284 hu
    let p8 := fun hu => cl129 p3 hu
    let p9 := fun hu => cl296 hu
    let p10 := of_not_ne (fun hu => cl98 p8 p9 hu)
    let p11 := fun hu => cl170 hu p10
    let p12 := of_not_ne (fun hu => cl22 p7 hu p11)
    let p13 := fun hu => cl166 p12 hu
    let p14 := fun hu => cl188 hu p10
    let p15 := of_not_ne (fun hu => cl34 hu p1 p14)
    let p16 := fun hu => cl183 p15 hu
    let p17 := fun hu => cl295 hu
    let p18 := of_not_ne (fun hu => cl82 p16 p17 hu)
    let p19 := fun hu => cl266 hu p18
    let p20 := fun hu => cl302 hu p19
    let p21 := of_not_ne (fun hu => cl86 hu p13 p20)
    let p22 := fun hu => cl225 hu p21
    let p23 := fun hu => cl230 hu a1
    let p24 := of_not_ne (fun hu => cl50 p22 hu p23)
    let p25 := fun hu => cl220 p24 hu
    let p26 := fun hu => cl216 hu p21
    let p27 := fun hu => cl291 hu
    let p28 := of_not_ne (fun hu => cl46 p26 p27 hu)
    let p29 := fun hu => cl215 p28 hu
    let p30 := of_not_ne (fun hu => cl66 hu p25 p29)
    let p31 := fun hu => cl261 p30 hu
    let p32 := fun hu => cl275 hu a1
    let p33 := of_not_ne (fun hu => cl90 p31 hu p32)
    let p34 := fun hu => cl235 hu p33
    let p35 := fun hu => cl258 hu p30
    let p36 := fun hu => cl292 hu
    let p37 := of_not_ne (fun hu => cl62 p35 p36 hu)
    let p38 := fun hu => cl233 hu p37
    cl54 p6 p34 p38
  have cl304 : col 16 = 0 → col 27 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl261 a0 hu
    let p1 := fun hu => cl275 hu a1
    let p2 := of_not_ne (fun hu => cl90 p0 hu p1)
    let p3 := fun hu => cl235 hu p2
    let p4 := fun hu => cl258 hu a0
    let p5 := fun hu => cl292 hu
    let p6 := of_not_ne (fun hu => cl62 p4 p5 hu)
    let p7 := fun hu => cl233 hu p6
    let p8 := of_not_ne (fun hu => cl54 hu p3 p7)
    let p9 := fun hu => cl294 hu
    let p10 := fun hu => cl286 hu
    let p11 := fun hu => cl303 hu a1
    let p12 := of_not_ne (fun hu => cl102 p10 p11 hu)
    let p13 := fun hu => cl272 hu p12
    let p14 := of_not_ne (fun hu => cl78 hu p9 p13)
    let p15 := fun hu => cl267 p14 hu
    let p16 := fun hu => cl299 hu a1
    cl301 p8 p15 p16
  have cl305 : col 12 = 0 → col 21 ≠ 2 → col 8 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl285 hu
    let p1 := fun hu => cl225 a0 hu
    let p2 := of_not_ne (fun hu => cl86 p1 hu a1)
    let p3 := fun hu => cl163 hu p2
    let p4 := fun hu => cl222 a0 hu
    let p5 := fun hu => cl293 hu
    let p6 := of_not_ne (fun hu => cl70 p4 p5 hu)
    let p7 := fun hu => cl158 hu p6
    let p8 := of_not_ne (fun hu => cl18 hu p3 p7)
    let p9 := fun hu => cl153 p8 hu
    let p10 := fun hu => cl288 hu
    let p11 := of_not_ne (fun hu => cl26 p9 p10 hu)
    let p12 := fun hu => cl173 p11 hu
    let p13 := of_not_ne (fun hu => cl30 p0 hu p12)
    let p14 := fun hu => cl296 hu
    let p15 := fun hu => cl284 hu
    let p16 := fun hu => cl166 hu p2
    let p17 := of_not_ne (fun hu => cl22 p15 p16 hu)
    let p18 := fun hu => cl170 p17 hu
    let p19 := of_not_ne (fun hu => cl98 hu p14 p18)
    let p20 := fun hu => cl186 hu p19
    let p21 := of_not_ne (fun hu => cl34 p20 hu a2)
    cl178 p13 p21
  have cl306 : col 21 ≠ 2 → col 27 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl286 hu
    let p1 := fun hu => cl303 hu a1
    let p2 := of_not_ne (fun hu => cl102 p0 p1 hu)
    let p3 := fun hu => cl191 hu p2
    let p4 := fun hu => cl305 hu a0 p3
    let p5 := fun hu => cl230 hu a1
    let p6 := of_not_ne (fun hu => cl50 p4 hu p5)
    let p7 := fun hu => cl226 p6 hu
    let p8 := of_not_ne (fun hu => cl86 hu p7 a0)
    let p9 := fun hu => cl216 hu p8
    let p10 := fun hu => cl291 hu
    let p11 := fun hu => cl304 hu a1
    let p12 := fun hu => cl220 p6 hu
    let p13 := of_not_ne (fun hu => cl66 p11 p12 hu)
    let p14 := fun hu => cl215 hu p13
    cl46 p9 p10 p14
  have cl307 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl295 hu
    let p1 := of_not_ne (fun hu => cl306 hu a0)
    let p2 := of_not_ne (fun hu => cl302 p1 hu)
    let p3 := fun hu => cl266 p2 hu
    let p4 := of_not_ne (fun hu => cl82 hu p0 p3)
    let p5 := fun hu => cl183 hu p4
    let p6 := fun hu => cl285 hu
    let p7 := fun hu => cl182 hu p2
    let p8 := of_not_ne (fun hu => cl30 p6 hu p7)
    let p9 := fun hu => cl178 p8 hu
    let p10 := fun hu => cl286 hu
    let p11 := fun hu => cl303 hu a0
    let p12 := of_not_ne (fun hu => cl102 p10 p11 hu)
    let p13 := fun hu => cl191 hu p12
    cl34 p5 p9 p13
  have cl308 : col 27 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl297 hu
    let p1 := fun hu => cl307 hu
    cl110 a0 p0 p1
  have cl309 : col 12 = 0 → False := fun a0 =>
    let p0 := fun hu => cl228 a0 hu
    cl308 p0
  have cl310 : col 22 = 0 → False := fun a0 =>
    let p0 := fun hu => cl273 a0 hu
    cl308 p0
  have cl311 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl287 hu
    let p1 := fun hu => cl296 hu
    let p2 := fun hu => cl295 hu
    let p3 := of_not_ne (fun hu => cl302 a0 hu)
    let p4 := fun hu => cl266 p3 hu
    let p5 := of_not_ne (fun hu => cl82 hu p2 p4)
    let p6 := fun hu => cl183 hu p5
    let p7 := fun hu => cl285 hu
    let p8 := fun hu => cl182 hu p3
    let p9 := of_not_ne (fun hu => cl30 p7 hu p8)
    let p10 := fun hu => cl178 p9 hu
    let p11 := of_not_ne (fun hu => cl34 p6 p10 hu)
    let p12 := fun hu => cl188 p11 hu
    let p13 := of_not_ne (fun hu => cl98 hu p1 p12)
    let p14 := fun hu => cl129 hu p13
    let p15 := fun hu => cl286 hu
    let p16 := fun hu => cl191 p11 hu
    let p17 := of_not_ne (fun hu => cl102 p15 hu p16)
    let p18 := fun hu => cl133 hu p17
    let p19 := of_not_ne (fun hu => cl6 p14 p18 hu)
    let p20 := fun hu => cl125 p19 hu
    let p21 := of_not_ne (fun hu => cl14 hu p0 p20)
    let p22 := fun hu => cl150 p21 hu
    let p23 := fun hu => cl283 hu
    let p24 := fun hu => cl292 hu
    let p25 := fun hu => cl291 hu
    let p26 := fun hu => cl218 hu a0
    let p27 := of_not_ne (fun hu => cl46 hu p25 p26)
    let p28 := fun hu => cl213 p27 hu
    let p29 := fun hu => cl309 hu
    let p30 := fun hu => cl227 hu a0
    let p31 := of_not_ne (fun hu => cl50 p29 hu p30)
    let p32 := fun hu => cl220 p31 hu
    let p33 := of_not_ne (fun hu => cl66 p28 p32 hu)
    let p34 := fun hu => cl260 hu p33
    let p35 := of_not_ne (fun hu => cl62 hu p24 p34)
    let p36 := fun hu => cl231 hu p35
    let p37 := fun hu => cl310 hu
    let p38 := fun hu => cl263 p33 hu
    let p39 := of_not_ne (fun hu => cl90 p37 hu p38)
    let p40 := fun hu => cl235 hu p39
    let p41 := of_not_ne (fun hu => cl54 p36 p40 hu)
    let p42 := fun hu => cl116 hu p41
    let p43 := of_not_ne (fun hu => cl2 hu p23 p42)
    let p44 := fun hu => cl120 p43 hu
    let p45 := fun hu => cl128 p19 hu
    let p46 := of_not_ne (fun hu => cl94 p44 hu p45)
    let p47 := fun hu => cl277 p46 hu
    let p48 := fun hu => cl239 p41 hu
    cl106 p22 p47 p48
  have cl312 : col 8 = 2 → col 18 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl295 hu
    let p1 := fun hu => cl185 a0 hu
    let p2 := of_not_ne (fun hu => cl82 hu p0 p1)
    let p3 := fun hu => cl264 hu p2
    let p4 := fun hu => cl285 hu
    let p5 := fun hu => cl179 hu a0
    let p6 := of_not_ne (fun hu => cl30 p4 hu p5)
    let p7 := fun hu => cl181 p6 hu
    cl74 p3 p7 a1
  have cl313 : col 1 = 0 → col 13 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl126 a0 hu
    let p1 := fun hu => cl123 a0 hu
    let p2 := fun hu => cl287 hu
    let p3 := of_not_ne (fun hu => cl14 p1 p2 hu)
    let p4 := fun hu => cl152 p3 hu
    let p5 := fun hu => cl301 hu p0 p4
    let p6 := of_not_ne (fun hu => cl54 p5 hu a1)
    let p7 := fun hu => cl238 p6 hu
    let p8 := of_not_ne (fun hu => cl106 hu p7 p4)
    let p9 := fun hu => cl198 hu p8
    let p10 := fun hu => cl289 hu
    let p11 := fun hu => cl310 hu
    let p12 := fun hu => cl235 p6 hu
    let p13 := of_not_ne (fun hu => cl90 p11 p12 hu)
    let p14 := fun hu => cl197 hu p13
    cl38 p9 p10 p14
  have cl314 : col 25 = 2 → col 13 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl294 hu
    let p1 := fun hu => cl272 hu a0
    let p2 := of_not_ne (fun hu => cl78 hu p0 p1)
    let p3 := fun hu => cl267 p2 hu
    let p4 := fun hu => cl298 a0 hu
    let p5 := fun hu => cl301 hu p3 p4
    let p6 := of_not_ne (fun hu => cl54 p5 hu a1)
    let p7 := fun hu => cl238 p6 hu
    let p8 := of_not_ne (fun hu => cl106 hu p7 p4)
    let p9 := fun hu => cl198 hu p8
    let p10 := fun hu => cl289 hu
    let p11 := fun hu => cl310 hu
    let p12 := fun hu => cl235 p6 hu
    let p13 := of_not_ne (fun hu => cl90 p11 p12 hu)
    let p14 := fun hu => cl197 hu p13
    cl38 p9 p10 p14
  have cl315 : col 13 ≠ 2 → col 8 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl286 hu
    let p1 := fun hu => cl314 hu a0
    let p2 := of_not_ne (fun hu => cl102 p0 hu p1)
    let p3 := fun hu => cl190 hu p2
    let p4 := of_not_ne (fun hu => cl34 hu p3 a1)
    let p5 := fun hu => cl186 p4 hu
    let p6 := fun hu => cl296 hu
    let p7 := fun hu => cl313 hu a0
    let p8 := fun hu => cl133 hu p2
    let p9 := of_not_ne (fun hu => cl6 p7 p8 hu)
    let p10 := fun hu => cl131 p9 hu
    cl98 p5 p6 p10
  have cl316 : col 21 = 0 → False := fun a0 =>
    let p0 := fun hu => cl292 hu
    let p1 := fun hu => cl207 hu a0
    let p2 := fun hu => cl290 hu
    let p3 := of_not_ne (fun hu => cl42 p1 p2 hu)
    let p4 := fun hu => cl206 p3 hu
    let p5 := fun hu => cl312 hu p4
    let p6 := of_not_ne (fun hu => cl315 hu p5)
    let p7 := fun hu => cl233 p6 hu
    let p8 := of_not_ne (fun hu => cl62 hu p0 p7)
    let p9 := fun hu => cl258 p8 hu
    let p10 := fun hu => cl310 hu
    let p11 := fun hu => cl236 p6 hu
    let p12 := of_not_ne (fun hu => cl90 p10 hu p11)
    let p13 := fun hu => cl262 hu p12
    let p14 := fun hu => cl216 hu a0
    let p15 := fun hu => cl291 hu
    let p16 := of_not_ne (fun hu => cl46 p14 p15 hu)
    let p17 := fun hu => cl215 p16 hu
    cl66 p9 p13 p17
  have cl317 : col 21 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl316 hu
    let p1 := fun hu => cl311 hu
    cl86 p0 a0 p1
  have cl318 : col 4 = 1 → False := fun a0 =>
    let p0 := fun hu => cl163 a0 hu
    cl317 p0
  have cl320 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl226 a0 hu
    cl317 p0
  have cl322 : col 12 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl309 hu
    let p1 := fun hu => cl320 hu
    cl50 p0 p1 a0
  have cl324 : col 16 = 2 → False := fun a0 =>
    let p0 := fun hu => cl221 hu a0
    cl322 p0
  have cl325 : col 17 = 2 → False := fun a0 =>
    let p0 := fun hu => cl224 hu a0
    cl322 p0
  have cl327 : col 17 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl293 hu
    let p1 := fun hu => cl325 hu
    cl70 a0 p0 p1
  have cl330 : col 4 = 0 → False := fun a0 =>
    let p0 := fun hu => cl156 a0 hu
    cl327 p0
  have cl331 : col 4 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl330 hu
    let p1 := fun hu => cl318 hu
    cl18 p0 p1 a0
  have cl333 : col 18 = 2 → False := fun a0 =>
    let p0 := fun hu => cl161 hu a0
    cl331 p0
  have cl335 : col 8 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl312 a0 hu)
    cl333 p0
  have cl341 : col 15 = 2 → False := fun a0 =>
    let p0 := fun hu => cl233 hu a0
    let p1 := of_not_ne (fun hu => cl315 p0 hu)
    cl335 p1
  have cl342 : col 22 = 2 → False := fun a0 =>
    let p0 := fun hu => cl236 hu a0
    let p1 := of_not_ne (fun hu => cl315 p0 hu)
    cl335 p1
  have cl347 : col 15 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl292 hu
    let p1 := fun hu => cl341 hu
    cl62 a0 p0 p1
  have cl348 : col 22 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl310 hu
    let p1 := fun hu => cl342 hu
    cl90 p0 a0 p1
  have cl352 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl258 hu a0
    cl347 p0
  have cl353 : col 16 = 1 → False := fun a0 =>
    let p0 := fun hu => cl262 a0 hu
    cl348 p0
  have cl356 : False := 
    let p0 := fun hu => cl352 hu
    let p1 := fun hu => cl353 hu
    let p2 := fun hu => cl324 hu
    cl66 p0 p1 p2
  exact cl356
