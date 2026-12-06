import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27383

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

end PEqualNP.Outside.L_lib_27383

open PEqualNP.Outside.L_lib_27383 in
theorem PEqualNP.Outside.L_lib_27383 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 5), (0, 9), (0, 26), (1, 12), (1, 15), (1, 21), (1, 29), (2, 16), (2, 17), (2, 18), (2, 23), (3, 11), (3, 14), (3, 26), (4, 14), (4, 26), (4, 29), (5, 17), (5, 18), (5, 30), (6, 17), (6, 26), (6, 30), (7, 11), (7, 12), (7, 31), (8, 14), (8, 15), (8, 28), (8, 29), (9, 13), (9, 30), (9, 31), (10, 21), (10, 26), (10, 31), (11, 16), (11, 23), (11, 24), (12, 19), (12, 26), (13, 19), (13, 26), (14, 24), (15, 26), (16, 26), (17, 20), (18, 26), (19, 21), (19, 31), (20, 23), (20, 26), (21, 27), (22, 23), (22, 24), (22, 26), (24, 28), (25, 26), (25, 30), (25, 31), (26, 27), (26, 28), (27, 29)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 12) (col0 26) (col0 n)
  have h : ∀ e ∈ [(0, 5), (0, 9), (0, 26), (1, 12), (1, 15), (1, 21), (1, 29), (2, 16), (2, 17), (2, 18), (2, 23), (3, 11), (3, 14), (3, 26), (4, 14), (4, 26), (4, 29), (5, 17), (5, 18), (5, 30), (6, 17), (6, 26), (6, 30), (7, 11), (7, 12), (7, 31), (8, 14), (8, 15), (8, 28), (8, 29), (9, 13), (9, 30), (9, 31), (10, 21), (10, 26), (10, 31), (11, 16), (11, 23), (11, 24), (12, 19), (12, 26), (13, 19), (13, 26), (14, 24), (15, 26), (16, 26), (17, 20), (18, 26), (19, 21), (19, 31), (20, 23), (20, 26), (21, 27), (22, 23), (22, 24), (22, 26), (24, 28), (25, 26), (25, 30), (25, 31), (26, 27), (26, 28), (27, 29)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 12) (col0 26) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 12 = 0 := perm_left (col0 12) (col0 26)
  have cv0 : col 26 = 1 := perm_right (col0 12) (col0 26) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e62 := (peel h).1
  have cl0 : col 12 ≠ 0 → False := fun h => h cu0
  have cl1 : col 26 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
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
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 0 = 0 → col 5 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl132 : col 0 = 2 → col 5 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl133 : col 0 = 0 → col 9 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl135 : col 0 = 2 → col 9 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl137 : col 0 = 1 → col 26 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl139 : col 1 = 0 → col 12 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl144 : col 1 = 2 → col 15 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl146 : col 1 = 1 → col 21 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl147 : col 1 = 2 → col 21 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl149 : col 1 = 1 → col 29 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl150 : col 1 = 2 → col 29 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl151 : col 2 = 0 → col 16 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl153 : col 2 = 2 → col 16 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl154 : col 2 = 0 → col 17 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl155 : col 2 = 1 → col 17 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl156 : col 2 = 2 → col 17 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl157 : col 2 = 0 → col 18 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl159 : col 2 = 2 → col 18 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl161 : col 2 = 1 → col 23 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl162 : col 2 = 2 → col 23 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl163 : col 3 = 0 → col 11 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl165 : col 3 = 2 → col 11 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl166 : col 3 = 0 → col 14 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl168 : col 3 = 2 → col 14 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl170 : col 3 = 1 → col 26 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl172 : col 4 = 0 → col 14 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl174 : col 4 = 2 → col 14 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl176 : col 4 = 1 → col 26 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl178 : col 4 = 0 → col 29 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl180 : col 4 = 2 → col 29 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl181 : col 5 = 0 → col 17 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl182 : col 5 = 1 → col 17 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl183 : col 5 = 2 → col 17 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl184 : col 5 = 0 → col 18 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl186 : col 5 = 2 → col 18 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl187 : col 5 = 0 → col 30 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl188 : col 5 = 1 → col 30 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl189 : col 5 = 2 → col 30 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl190 : col 6 = 0 → col 17 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl192 : col 6 = 2 → col 17 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl194 : col 6 = 1 → col 26 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl196 : col 6 = 0 → col 30 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl198 : col 6 = 2 → col 30 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl200 : col 7 = 1 → col 11 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl201 : col 7 = 2 → col 11 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl202 : col 7 = 0 → col 12 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl206 : col 7 = 1 → col 31 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl207 : col 7 = 2 → col 31 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl209 : col 8 = 1 → col 14 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl210 : col 8 = 2 → col 14 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl211 : col 8 = 0 → col 15 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl214 : col 8 = 0 → col 28 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl216 : col 8 = 2 → col 28 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl217 : col 8 = 0 → col 29 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl218 : col 8 = 1 → col 29 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl219 : col 8 = 2 → col 29 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl220 : col 9 = 0 → col 13 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl224 : col 9 = 1 → col 30 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl225 : col 9 = 2 → col 30 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl226 : col 9 = 0 → col 31 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl227 : col 9 = 1 → col 31 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl228 : col 9 = 2 → col 31 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl229 : col 10 = 0 → col 21 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl231 : col 10 = 2 → col 21 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl233 : col 10 = 1 → col 26 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl235 : col 10 = 0 → col 31 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl237 : col 10 = 2 → col 31 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl238 : col 11 = 0 → col 16 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl240 : col 11 = 2 → col 16 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl241 : col 11 = 0 → col 23 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl242 : col 11 = 1 → col 23 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl243 : col 11 = 2 → col 23 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl244 : col 11 = 0 → col 24 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl245 : col 11 = 1 → col 24 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl246 : col 11 = 2 → col 24 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl247 : col 12 = 0 → col 19 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl255 : col 13 = 2 → col 19 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl257 : col 13 = 1 → col 26 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl259 : col 14 = 0 → col 24 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl260 : col 14 = 1 → col 24 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl263 : col 15 = 1 → col 26 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl266 : col 16 = 1 → col 26 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl268 : col 17 = 0 → col 20 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl270 : col 17 = 2 → col 20 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl272 : col 18 = 1 → col 26 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl275 : col 19 = 1 → col 21 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl276 : col 19 = 2 → col 21 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl278 : col 19 = 1 → col 31 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl279 : col 19 = 2 → col 31 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl280 : col 20 = 0 → col 23 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl282 : col 20 = 2 → col 23 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl284 : col 20 = 1 → col 26 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl286 : col 21 = 0 → col 27 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl288 : col 21 = 2 → col 27 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl289 : col 22 = 0 → col 23 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl294 : col 22 = 2 → col 24 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl296 : col 22 = 1 → col 26 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl298 : col 24 = 0 → col 28 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl300 : col 24 = 2 → col 28 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl302 : col 25 = 1 → col 26 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl304 : col 25 = 0 → col 30 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl306 : col 25 = 2 → col 30 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl307 : col 25 = 0 → col 31 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl309 : col 25 = 2 → col 31 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl311 : col 26 = 1 → col 27 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl314 : col 26 = 1 → col 28 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl316 : col 27 = 0 → col 29 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl318 : col 27 = 2 → col 29 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl323 : col 0 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl137 a0 p0
  have cl324 : col 1 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl139 a0 p0
  have cl325 : col 3 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl170 a0 p0
  have cl326 : col 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl176 a0 p0
  have cl327 : col 6 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl194 a0 p0
  have cl328 : col 7 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl202 a0 p0
  have cl329 : col 10 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl233 a0 p0
  have cl330 : col 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl247 p0 a0
  have cl331 : col 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl257 a0 p0
  have cl332 : col 15 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl263 a0 p0
  have cl333 : col 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl266 a0 p0
  have cl334 : col 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl272 a0 p0
  have cl335 : col 20 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl284 a0 p0
  have cl336 : col 22 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl296 a0 p0
  have cl337 : col 25 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl302 a0 p0
  have cl338 : col 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl311 p0 a0
  have cl339 : col 28 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl314 p0 a0
  have cl340 : col 2 = 2 → col 30 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl334 hu
    let p1 := fun hu => cl159 a0 hu
    let p2 := of_not_ne (fun hu => cl74 hu p0 p1)
    let p3 := fun hu => cl184 hu p2
    let p4 := fun hu => cl189 hu a1
    let p5 := of_not_ne (fun hu => cl22 p3 hu p4)
    let p6 := fun hu => cl327 hu
    let p7 := fun hu => cl198 hu a1
    let p8 := of_not_ne (fun hu => cl26 hu p6 p7)
    let p9 := fun hu => cl190 p8 hu
    let p10 := fun hu => cl156 a0 hu
    let p11 := of_not_ne (fun hu => cl70 p9 hu p10)
    cl182 p5 p11
  have cl341 : col 11 = 2 → col 30 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl333 hu
    let p1 := fun hu => cl240 a0 hu
    let p2 := of_not_ne (fun hu => cl66 hu p0 p1)
    let p3 := fun hu => cl151 hu p2
    let p4 := fun hu => cl340 hu a1
    let p5 := of_not_ne (fun hu => cl10 p3 hu p4)
    let p6 := fun hu => cl161 p5 hu
    let p7 := fun hu => cl243 a0 hu
    let p8 := of_not_ne (fun hu => cl94 hu p6 p7)
    let p9 := fun hu => cl280 hu p8
    let p10 := fun hu => cl335 hu
    let p11 := fun hu => cl327 hu
    let p12 := fun hu => cl198 hu a1
    let p13 := of_not_ne (fun hu => cl26 hu p11 p12)
    let p14 := fun hu => cl190 p13 hu
    let p15 := fun hu => cl155 p5 hu
    let p16 := of_not_ne (fun hu => cl70 p14 p15 hu)
    let p17 := fun hu => cl270 p16 hu
    cl82 p9 p10 p17
  have cl342 : col 11 = 0 → col 29 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl326 hu
    let p1 := fun hu => cl180 hu a1
    let p2 := of_not_ne (fun hu => cl18 hu p0 p1)
    let p3 := fun hu => cl172 p2 hu
    let p4 := fun hu => cl163 hu a0
    let p5 := fun hu => cl325 hu
    let p6 := of_not_ne (fun hu => cl14 p4 p5 hu)
    let p7 := fun hu => cl168 p6 hu
    let p8 := of_not_ne (fun hu => cl58 p3 hu p7)
    let p9 := fun hu => cl209 hu p8
    let p10 := fun hu => cl219 hu a1
    let p11 := of_not_ne (fun hu => cl34 hu p9 p10)
    let p12 := fun hu => cl214 p11 hu
    let p13 := fun hu => cl339 hu
    let p14 := fun hu => cl244 a0 hu
    let p15 := fun hu => cl260 p8 hu
    let p16 := of_not_ne (fun hu => cl98 p14 p15 hu)
    let p17 := fun hu => cl300 p16 hu
    cl114 p12 p13 p17
  have cl343 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl333 hu
    let p1 := fun hu => cl338 hu
    let p2 := fun hu => cl329 hu
    let p3 := fun hu => cl237 hu a0
    let p4 := of_not_ne (fun hu => cl42 hu p2 p3)
    let p5 := fun hu => cl229 p4 hu
    let p6 := fun hu => cl330 hu
    let p7 := fun hu => cl279 hu a0
    let p8 := of_not_ne (fun hu => cl78 p6 hu p7)
    let p9 := fun hu => cl275 p8 hu
    let p10 := of_not_ne (fun hu => cl86 p5 p9 hu)
    let p11 := fun hu => cl288 p10 hu
    let p12 := of_not_ne (fun hu => cl110 hu p1 p11)
    let p13 := fun hu => cl316 p12 hu
    let p14 := fun hu => cl324 hu
    let p15 := fun hu => cl147 hu p10
    let p16 := of_not_ne (fun hu => cl6 p14 hu p15)
    let p17 := fun hu => cl149 p16 hu
    let p18 := of_not_ne (fun hu => cl118 p13 p17 hu)
    let p19 := fun hu => cl342 hu p18
    let p20 := fun hu => cl328 hu
    let p21 := fun hu => cl207 hu a0
    let p22 := of_not_ne (fun hu => cl30 p20 hu p21)
    let p23 := fun hu => cl200 p22 hu
    let p24 := of_not_ne (fun hu => cl46 p19 p23 hu)
    let p25 := fun hu => cl240 p24 hu
    let p26 := of_not_ne (fun hu => cl66 hu p0 p25)
    let p27 := fun hu => cl151 hu p26
    let p28 := fun hu => cl337 hu
    let p29 := fun hu => cl309 hu a0
    let p30 := of_not_ne (fun hu => cl102 hu p28 p29)
    let p31 := fun hu => cl304 p30 hu
    let p32 := fun hu => cl341 p24 hu
    let p33 := of_not_ne (fun hu => cl122 p31 hu p32)
    let p34 := fun hu => cl188 hu p33
    let p35 := fun hu => cl224 hu p33
    let p36 := fun hu => cl228 hu a0
    let p37 := of_not_ne (fun hu => cl38 hu p35 p36)
    let p38 := fun hu => cl133 hu p37
    let p39 := fun hu => cl323 hu
    let p40 := of_not_ne (fun hu => cl2 p38 p39 hu)
    let p41 := fun hu => cl132 p40 hu
    let p42 := of_not_ne (fun hu => cl22 hu p34 p41)
    let p43 := fun hu => cl184 p42 hu
    let p44 := fun hu => cl334 hu
    let p45 := of_not_ne (fun hu => cl74 p43 p44 hu)
    let p46 := fun hu => cl159 hu p45
    let p47 := of_not_ne (fun hu => cl10 p27 hu p46)
    let p48 := fun hu => cl161 p47 hu
    let p49 := fun hu => cl243 p24 hu
    let p50 := of_not_ne (fun hu => cl94 hu p48 p49)
    let p51 := fun hu => cl280 hu p50
    let p52 := fun hu => cl335 hu
    let p53 := fun hu => cl181 p42 hu
    let p54 := fun hu => cl155 p47 hu
    let p55 := of_not_ne (fun hu => cl70 p53 p54 hu)
    let p56 := fun hu => cl270 p55 hu
    cl82 p51 p52 p56
  have cl344 : col 29 = 2 → col 21 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl338 hu
    let p1 := fun hu => cl318 hu a0
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl286 hu p2
    let p4 := fun hu => cl324 hu
    let p5 := fun hu => cl150 hu a0
    let p6 := of_not_ne (fun hu => cl6 p4 hu p5)
    let p7 := fun hu => cl146 p6 hu
    cl86 p3 p7 a1
  have cl345 : col 8 = 2 → col 11 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl325 hu
    let p1 := fun hu => cl165 hu a1
    let p2 := of_not_ne (fun hu => cl14 hu p0 p1)
    let p3 := fun hu => cl166 p2 hu
    let p4 := fun hu => cl210 a0 hu
    let p5 := of_not_ne (fun hu => cl58 p3 hu p4)
    let p6 := fun hu => cl339 hu
    let p7 := fun hu => cl216 a0 hu
    let p8 := of_not_ne (fun hu => cl114 hu p6 p7)
    let p9 := fun hu => cl298 hu p8
    let p10 := fun hu => cl246 a1 hu
    let p11 := of_not_ne (fun hu => cl98 p9 hu p10)
    cl260 p5 p11
  have cl346 : col 8 = 1 → col 11 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl326 hu
    let p1 := fun hu => cl325 hu
    let p2 := fun hu => cl165 hu a1
    let p3 := of_not_ne (fun hu => cl14 hu p1 p2)
    let p4 := fun hu => cl166 p3 hu
    let p5 := fun hu => cl209 a0 hu
    let p6 := of_not_ne (fun hu => cl58 p4 p5 hu)
    let p7 := fun hu => cl174 hu p6
    let p8 := of_not_ne (fun hu => cl18 hu p0 p7)
    let p9 := fun hu => cl178 p8 hu
    let p10 := fun hu => cl218 a0 hu
    let p11 := fun hu => cl328 hu
    let p12 := fun hu => cl201 hu a1
    let p13 := of_not_ne (fun hu => cl30 p11 hu p12)
    let p14 := fun hu => cl206 p13 hu
    let p15 := fun hu => cl343 hu
    let p16 := of_not_ne (fun hu => cl126 hu p14 p15)
    let p17 := fun hu => cl235 hu p16
    let p18 := fun hu => cl329 hu
    let p19 := of_not_ne (fun hu => cl42 p17 p18 hu)
    let p20 := fun hu => cl231 p19 hu
    let p21 := fun hu => cl344 hu p20
    cl118 p9 p10 p21
  have cl347 : col 11 = 2 → False := fun a0 =>
    let p0 := fun hu => cl346 hu a0
    let p1 := fun hu => cl345 hu a0
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl217 p2 hu
    let p4 := fun hu => cl324 hu
    let p5 := fun hu => cl211 p2 hu
    let p6 := fun hu => cl332 hu
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl144 hu p7
    let p9 := of_not_ne (fun hu => cl6 p4 hu p8)
    let p10 := fun hu => cl149 p9 hu
    let p11 := fun hu => cl328 hu
    let p12 := fun hu => cl201 hu a0
    let p13 := of_not_ne (fun hu => cl30 p11 hu p12)
    let p14 := fun hu => cl206 p13 hu
    let p15 := fun hu => cl343 hu
    let p16 := of_not_ne (fun hu => cl126 hu p14 p15)
    let p17 := fun hu => cl235 hu p16
    let p18 := fun hu => cl329 hu
    let p19 := of_not_ne (fun hu => cl42 p17 p18 hu)
    let p20 := fun hu => cl231 p19 hu
    let p21 := fun hu => cl344 hu p20
    cl118 p3 p10 p21
  have cl348 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl329 hu
    let p1 := fun hu => cl231 hu a0
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl235 p2 hu
    let p4 := fun hu => cl330 hu
    let p5 := fun hu => cl276 hu a0
    let p6 := of_not_ne (fun hu => cl78 p4 hu p5)
    let p7 := fun hu => cl278 p6 hu
    let p8 := fun hu => cl343 hu
    cl126 p3 p7 p8
  have cl349 : col 29 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl344 a0 hu)
    cl348 p0
  have cl350 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl326 hu
    let p1 := fun hu => cl174 hu a0
    let p2 := of_not_ne (fun hu => cl18 hu p0 p1)
    let p3 := fun hu => cl178 p2 hu
    let p4 := fun hu => cl349 hu
    let p5 := of_not_ne (fun hu => cl118 p3 hu p4)
    let p6 := fun hu => cl218 hu p5
    let p7 := fun hu => cl210 hu a0
    let p8 := of_not_ne (fun hu => cl34 hu p6 p7)
    let p9 := fun hu => cl211 p8 hu
    let p10 := fun hu => cl332 hu
    let p11 := fun hu => cl324 hu
    let p12 := fun hu => cl149 hu p5
    let p13 := of_not_ne (fun hu => cl6 p11 p12 hu)
    let p14 := fun hu => cl144 p13 hu
    cl62 p9 p10 p14
  have cl351 : col 17 = 0 → col 11 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl154 hu a0
    let p1 := fun hu => cl238 a1 hu
    let p2 := fun hu => cl333 hu
    let p3 := of_not_ne (fun hu => cl66 p1 p2 hu)
    let p4 := fun hu => cl153 hu p3
    let p5 := of_not_ne (fun hu => cl10 p0 hu p4)
    let p6 := fun hu => cl241 a1 hu
    let p7 := fun hu => cl268 a0 hu
    let p8 := fun hu => cl335 hu
    let p9 := of_not_ne (fun hu => cl82 p7 p8 hu)
    let p10 := fun hu => cl282 p9 hu
    let p11 := of_not_ne (fun hu => cl94 p6 hu p10)
    cl161 p5 p11
  have cl352 : col 9 = 0 → False := fun a0 =>
    let p0 := fun hu => cl330 hu
    let p1 := fun hu => cl226 a0 hu
    let p2 := fun hu => cl343 hu
    let p3 := of_not_ne (fun hu => cl126 p1 hu p2)
    let p4 := fun hu => cl278 hu p3
    let p5 := fun hu => cl220 a0 hu
    let p6 := fun hu => cl331 hu
    let p7 := of_not_ne (fun hu => cl54 p5 p6 hu)
    let p8 := fun hu => cl255 p7 hu
    cl78 p0 p4 p8
  have cl353 : col 5 = 0 → False := fun a0 =>
    let p0 := fun hu => cl352 hu
    let p1 := fun hu => cl130 hu a0
    let p2 := fun hu => cl323 hu
    let p3 := of_not_ne (fun hu => cl2 p1 p2 hu)
    let p4 := fun hu => cl135 p3 hu
    let p5 := of_not_ne (fun hu => cl38 p0 hu p4)
    let p6 := fun hu => cl227 p5 hu
    let p7 := fun hu => cl343 hu
    let p8 := of_not_ne (fun hu => cl126 hu p6 p7)
    let p9 := fun hu => cl307 hu p8
    let p10 := fun hu => cl337 hu
    let p11 := fun hu => cl187 a0 hu
    let p12 := fun hu => cl224 p5 hu
    let p13 := of_not_ne (fun hu => cl122 p11 p12 hu)
    let p14 := fun hu => cl306 hu p13
    cl102 p9 p10 p14
  have cl354 : col 17 = 1 → col 2 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl155 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a1)
    let p2 := fun hu => cl157 p1 hu
    let p3 := fun hu => cl334 hu
    let p4 := fun hu => cl353 hu
    let p5 := fun hu => cl182 hu a0
    let p6 := of_not_ne (fun hu => cl22 p4 p5 hu)
    let p7 := fun hu => cl186 p6 hu
    cl74 p2 p3 p7
  have cl355 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl337 hu
    let p1 := fun hu => cl306 hu a0
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl307 p2 hu
    let p4 := fun hu => cl352 hu
    let p5 := fun hu => cl225 hu a0
    let p6 := of_not_ne (fun hu => cl38 p4 hu p5)
    let p7 := fun hu => cl227 p6 hu
    let p8 := fun hu => cl343 hu
    cl126 p3 p7 p8
  have cl356 : col 17 = 2 → False := fun a0 =>
    let p0 := fun hu => cl327 hu
    let p1 := fun hu => cl192 hu a0
    let p2 := of_not_ne (fun hu => cl26 hu p0 p1)
    let p3 := fun hu => cl196 p2 hu
    let p4 := fun hu => cl353 hu
    let p5 := fun hu => cl183 hu a0
    let p6 := of_not_ne (fun hu => cl22 p4 hu p5)
    let p7 := fun hu => cl188 p6 hu
    let p8 := fun hu => cl355 hu
    cl122 p3 p7 p8
  have cl357 : col 17 = 0 → col 24 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl351 a0 hu
    let p1 := fun hu => cl347 hu
    let p2 := of_not_ne (fun hu => cl46 p0 hu p1)
    let p3 := fun hu => cl242 p2 hu
    let p4 := fun hu => cl268 a0 hu
    let p5 := fun hu => cl335 hu
    let p6 := of_not_ne (fun hu => cl82 p4 p5 hu)
    let p7 := fun hu => cl282 p6 hu
    let p8 := of_not_ne (fun hu => cl94 hu p3 p7)
    let p9 := fun hu => cl289 hu p8
    let p10 := fun hu => cl336 hu
    let p11 := fun hu => cl245 p2 hu
    let p12 := of_not_ne (fun hu => cl98 a1 p11 hu)
    let p13 := fun hu => cl294 hu p12
    cl90 p9 p10 p13
  have cl358 : col 24 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl333 hu
    let p1 := fun hu => cl357 hu a0
    let p2 := fun hu => cl356 hu
    let p3 := of_not_ne (fun hu => cl70 p1 hu p2)
    let p4 := of_not_ne (fun hu => cl354 p3 hu)
    let p5 := fun hu => cl153 p4 hu
    let p6 := of_not_ne (fun hu => cl66 hu p0 p5)
    let p7 := fun hu => cl238 hu p6
    let p8 := fun hu => cl347 hu
    let p9 := of_not_ne (fun hu => cl46 p7 hu p8)
    let p10 := fun hu => cl242 p9 hu
    let p11 := fun hu => cl162 p4 hu
    let p12 := of_not_ne (fun hu => cl94 hu p10 p11)
    let p13 := fun hu => cl289 hu p12
    let p14 := fun hu => cl336 hu
    let p15 := fun hu => cl245 p9 hu
    let p16 := of_not_ne (fun hu => cl98 a0 p15 hu)
    let p17 := fun hu => cl294 hu p16
    cl90 p13 p14 p17
  have cl362 : col 14 = 0 → False := fun a0 =>
    let p0 := fun hu => cl259 a0 hu
    cl358 p0
  have cl364 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl298 hu a0
    cl358 p0
  have cl366 : col 14 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl362 hu
    let p1 := fun hu => cl350 hu
    cl58 p0 a0 p1
  have cl368 : col 28 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl364 hu
    let p1 := fun hu => cl339 hu
    cl114 p0 p1 a0
  have cl371 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl209 a0 hu
    cl366 p0
  have cl373 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl216 a0 hu
    cl368 p0
  have cl376 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl371 hu
    let p1 := fun hu => cl373 hu
    cl34 a0 p0 p1
  have cl379 : col 15 = 0 → False := fun a0 =>
    let p0 := fun hu => cl211 hu a0
    cl376 p0
  have cl380 : col 29 = 0 → False := fun a0 =>
    let p0 := fun hu => cl217 hu a0
    cl376 p0
  have cl382 : col 15 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl379 hu
    let p1 := fun hu => cl332 hu
    cl62 p0 p1 a0
  have cl383 : col 29 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl380 hu
    let p1 := fun hu => cl349 hu
    cl118 p0 a0 p1
  have cl384 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl144 a0 hu
    cl382 p0
  have cl385 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl149 a0 hu
    cl383 p0
  have cl386 : False := 
    let p0 := fun hu => cl324 hu
    let p1 := fun hu => cl385 hu
    let p2 := fun hu => cl384 hu
    cl6 p0 p1 p2
  exact cl386
