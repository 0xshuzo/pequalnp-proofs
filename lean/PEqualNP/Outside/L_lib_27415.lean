import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27415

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

end PEqualNP.Outside.L_lib_27415

open PEqualNP.Outside.L_lib_27415 in
theorem PEqualNP.Outside.L_lib_27415 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 5), (0, 10), (0, 14), (0, 25), (1, 2), (1, 7), (1, 12), (1, 13), (1, 15), (1, 19), (1, 20), (1, 31), (1, 33), (2, 9), (2, 21), (3, 10), (3, 14), (3, 16), (3, 22), (4, 17), (4, 22), (4, 24), (4, 26), (5, 6), (5, 16), (6, 14), (6, 28), (6, 30), (6, 32), (7, 8), (7, 18), (8, 11), (8, 28), (8, 33), (9, 12), (9, 23), (9, 27), (10, 30), (10, 32), (11, 13), (11, 15), (11, 18), (12, 29), (13, 28), (15, 29), (16, 25), (16, 32), (17, 22), (17, 24), (17, 34), (18, 29), (18, 31), (19, 23), (19, 26), (20, 23), (20, 27), (21, 23), (21, 28), (21, 33), (22, 25), (24, 26), (24, 34), (25, 30), (27, 29), (27, 31), (28, 34)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 4) (col0 17) (col0 n)
  have h : ∀ e ∈ [(0, 5), (0, 10), (0, 14), (0, 25), (1, 2), (1, 7), (1, 12), (1, 13), (1, 15), (1, 19), (1, 20), (1, 31), (1, 33), (2, 9), (2, 21), (3, 10), (3, 14), (3, 16), (3, 22), (4, 17), (4, 22), (4, 24), (4, 26), (5, 6), (5, 16), (6, 14), (6, 28), (6, 30), (6, 32), (7, 8), (7, 18), (8, 11), (8, 28), (8, 33), (9, 12), (9, 23), (9, 27), (10, 30), (10, 32), (11, 13), (11, 15), (11, 18), (12, 29), (13, 28), (15, 29), (16, 25), (16, 32), (17, 22), (17, 24), (17, 34), (18, 29), (18, 31), (19, 23), (19, 26), (20, 23), (20, 27), (21, 23), (21, 28), (21, 33), (22, 25), (24, 26), (24, 34), (25, 30), (27, 29), (27, 31), (28, 34)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 4) (col0 17) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 4 = 0 := perm_left (col0 4) (col0 17)
  have cv0 : col 17 = 1 := perm_right (col0 4) (col0 17) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e65 := (peel h).1
  have cl0 : col 4 ≠ 0 → False := fun h => h cu0
  have cl1 : col 17 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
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
  have cl142 : col 0 = 0 → col 5 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl143 : col 0 = 1 → col 5 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl144 : col 0 = 2 → col 5 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl145 : col 0 = 0 → col 10 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl146 : col 0 = 1 → col 10 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl147 : col 0 = 2 → col 10 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl148 : col 0 = 0 → col 14 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl149 : col 0 = 1 → col 14 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl150 : col 0 = 2 → col 14 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl151 : col 0 = 0 → col 25 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl152 : col 0 = 1 → col 25 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl154 : col 1 = 0 → col 2 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl155 : col 1 = 1 → col 2 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl156 : col 1 = 2 → col 2 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl157 : col 1 = 0 → col 7 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl158 : col 1 = 1 → col 7 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl159 : col 1 = 2 → col 7 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl160 : col 1 = 0 → col 12 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl161 : col 1 = 1 → col 12 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl162 : col 1 = 2 → col 12 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl163 : col 1 = 0 → col 13 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl165 : col 1 = 2 → col 13 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl166 : col 1 = 0 → col 15 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl167 : col 1 = 1 → col 15 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl168 : col 1 = 2 → col 15 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl169 : col 1 = 0 → col 19 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl171 : col 1 = 2 → col 19 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl172 : col 1 = 0 → col 20 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl173 : col 1 = 1 → col 20 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl174 : col 1 = 2 → col 20 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl175 : col 1 = 0 → col 31 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl176 : col 1 = 1 → col 31 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl177 : col 1 = 2 → col 31 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl179 : col 1 = 1 → col 33 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl180 : col 1 = 2 → col 33 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl181 : col 2 = 0 → col 9 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl182 : col 2 = 1 → col 9 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl183 : col 2 = 2 → col 9 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl184 : col 2 = 0 → col 21 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl186 : col 2 = 2 → col 21 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl187 : col 3 = 0 → col 10 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl188 : col 3 = 1 → col 10 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl190 : col 3 = 0 → col 14 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl191 : col 3 = 1 → col 14 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl193 : col 3 = 0 → col 16 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl194 : col 3 = 1 → col 16 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl198 : col 3 = 2 → col 22 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl202 : col 4 = 0 → col 22 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl205 : col 4 = 0 → col 24 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl208 : col 4 = 0 → col 26 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl211 : col 5 = 0 → col 6 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl212 : col 5 = 1 → col 6 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl214 : col 5 = 0 → col 16 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl215 : col 5 = 1 → col 16 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl216 : col 5 = 2 → col 16 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl217 : col 6 = 0 → col 14 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl218 : col 6 = 1 → col 14 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl219 : col 6 = 2 → col 14 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl222 : col 6 = 2 → col 28 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl223 : col 6 = 0 → col 30 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl224 : col 6 = 1 → col 30 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl225 : col 6 = 2 → col 30 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl226 : col 6 = 0 → col 32 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl227 : col 6 = 1 → col 32 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl228 : col 6 = 2 → col 32 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl229 : col 7 = 0 → col 8 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl231 : col 7 = 2 → col 8 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl232 : col 7 = 0 → col 18 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl233 : col 7 = 1 → col 18 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl234 : col 7 = 2 → col 18 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl235 : col 8 = 0 → col 11 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl237 : col 8 = 2 → col 11 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl239 : col 8 = 1 → col 28 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl241 : col 8 = 0 → col 33 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl243 : col 8 = 2 → col 33 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl244 : col 9 = 0 → col 12 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl245 : col 9 = 1 → col 12 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl246 : col 9 = 2 → col 12 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl247 : col 9 = 0 → col 23 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl248 : col 9 = 1 → col 23 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl249 : col 9 = 2 → col 23 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl250 : col 9 = 0 → col 27 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl251 : col 9 = 1 → col 27 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl252 : col 9 = 2 → col 27 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl254 : col 10 = 1 → col 30 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl255 : col 10 = 2 → col 30 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl256 : col 10 = 0 → col 32 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl257 : col 10 = 1 → col 32 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl258 : col 10 = 2 → col 32 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl259 : col 11 = 0 → col 13 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl261 : col 11 = 2 → col 13 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl262 : col 11 = 0 → col 15 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl263 : col 11 = 1 → col 15 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl264 : col 11 = 2 → col 15 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl265 : col 11 = 0 → col 18 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl266 : col 11 = 1 → col 18 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl267 : col 11 = 2 → col 18 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl268 : col 12 = 0 → col 29 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl269 : col 12 = 1 → col 29 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl270 : col 12 = 2 → col 29 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl272 : col 13 = 1 → col 28 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl274 : col 15 = 0 → col 29 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl276 : col 15 = 2 → col 29 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl277 : col 16 = 0 → col 25 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl278 : col 16 = 1 → col 25 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl280 : col 16 = 0 → col 32 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl281 : col 16 = 1 → col 32 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl282 : col 16 = 2 → col 32 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl284 : col 17 = 1 → col 22 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl287 : col 17 = 1 → col 24 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl290 : col 17 = 1 → col 34 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl292 : col 18 = 0 → col 29 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl293 : col 18 = 1 → col 29 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl294 : col 18 = 2 → col 29 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl295 : col 18 = 0 → col 31 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl296 : col 18 = 1 → col 31 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl297 : col 18 = 2 → col 31 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl298 : col 19 = 0 → col 23 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl300 : col 19 = 2 → col 23 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl302 : col 19 = 1 → col 26 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl304 : col 20 = 0 → col 23 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl305 : col 20 = 1 → col 23 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl306 : col 20 = 2 → col 23 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl307 : col 20 = 0 → col 27 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl309 : col 20 = 2 → col 27 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl310 : col 21 = 0 → col 23 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl312 : col 21 = 2 → col 23 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl314 : col 21 = 1 → col 28 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl316 : col 21 = 0 → col 33 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl318 : col 21 = 2 → col 33 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl321 : col 22 = 2 → col 25 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl324 : col 24 = 2 → col 26 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl327 : col 24 = 2 → col 34 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl328 : col 25 = 0 → col 30 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl329 : col 25 = 1 → col 30 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl331 : col 27 = 0 → col 29 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl332 : col 27 = 1 → col 29 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl333 : col 27 = 2 → col 29 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl334 : col 27 = 0 → col 31 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl335 : col 27 = 1 → col 31 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl336 : col 27 = 2 → col 31 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl337 : col 28 = 0 → col 34 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl344 : col 22 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl202 p0 a0
  have cl345 : col 24 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl205 p0 a0
  have cl346 : col 26 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl208 p0 a0
  have cl347 : col 22 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl284 p0 a0
  have cl348 : col 22 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl344 hu
    let p1 := fun hu => cl347 hu
    cl90 p0 p1 a0
  have cl349 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl198 a0 hu
    cl348 p0
  have cl350 : col 24 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl287 p0 a0
  have cl351 : col 24 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl345 hu
    let p1 := fun hu => cl350 hu
    cl98 p0 p1 a0
  have cl352 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl290 p0 a0
  have cl353 : col 25 = 2 → False := fun a0 =>
    let p0 := fun hu => cl321 hu a0
    cl348 p0
  have cl354 : col 26 = 2 → False := fun a0 =>
    let p0 := fun hu => cl324 hu a0
    cl351 p0
  have cl355 : col 26 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl346 hu
    let p1 := fun hu => cl354 hu
    cl106 p0 a0 p1
  have cl356 : col 19 = 1 → False := fun a0 =>
    let p0 := fun hu => cl302 a0 hu
    cl355 p0
  have cl357 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl327 hu a0
    cl351 p0
  have cl358 : col 34 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl352 hu
    let p1 := fun hu => cl357 hu
    cl138 a0 p0 p1
  have cl359 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl337 a0 hu
    cl358 p0
  have cl360 : col 25 = 1 → col 32 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl278 hu a0
    let p1 := fun hu => cl282 hu a1
    let p2 := of_not_ne (fun hu => cl66 hu p0 p1)
    let p3 := fun hu => cl193 hu p2
    let p4 := fun hu => cl349 hu
    let p5 := of_not_ne (fun hu => cl14 p3 hu p4)
    let p6 := fun hu => cl191 p5 hu
    let p7 := fun hu => cl188 p5 hu
    let p8 := fun hu => cl258 hu a1
    let p9 := of_not_ne (fun hu => cl42 hu p7 p8)
    let p10 := fun hu => cl145 hu p9
    let p11 := fun hu => cl152 hu a0
    let p12 := of_not_ne (fun hu => cl2 p10 p11 hu)
    let p13 := fun hu => cl150 p12 hu
    let p14 := of_not_ne (fun hu => cl58 hu p6 p13)
    let p15 := fun hu => cl217 hu p14
    let p16 := fun hu => cl214 hu p2
    let p17 := fun hu => cl144 p12 hu
    let p18 := of_not_ne (fun hu => cl22 p16 hu p17)
    let p19 := fun hu => cl212 p18 hu
    let p20 := fun hu => cl228 hu a1
    cl26 p15 p19 p20
  have cl361 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl360 hu a0
    let p1 := fun hu => cl353 hu
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl277 hu p2
    let p4 := fun hu => cl282 hu a0
    let p5 := of_not_ne (fun hu => cl66 p3 hu p4)
    let p6 := fun hu => cl215 hu p5
    let p7 := fun hu => cl151 hu p2
    let p8 := fun hu => cl194 hu p5
    let p9 := fun hu => cl349 hu
    let p10 := of_not_ne (fun hu => cl14 hu p8 p9)
    let p11 := fun hu => cl187 p10 hu
    let p12 := fun hu => cl258 hu a0
    let p13 := of_not_ne (fun hu => cl42 p11 hu p12)
    let p14 := fun hu => cl146 hu p13
    let p15 := of_not_ne (fun hu => cl2 p7 p14 hu)
    let p16 := fun hu => cl144 p15 hu
    let p17 := of_not_ne (fun hu => cl22 hu p6 p16)
    let p18 := fun hu => cl211 p17 hu
    let p19 := fun hu => cl190 p10 hu
    let p20 := fun hu => cl150 p15 hu
    let p21 := of_not_ne (fun hu => cl58 p19 hu p20)
    let p22 := fun hu => cl218 hu p21
    let p23 := fun hu => cl228 hu a0
    cl26 p18 p22 p23
  have cl362 : col 14 = 1 → col 16 = 1 → col 25 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl328 a2 hu
    let p1 := fun hu => cl191 hu a0
    let p2 := fun hu => cl349 hu
    let p3 := of_not_ne (fun hu => cl14 hu p1 p2)
    let p4 := fun hu => cl187 p3 hu
    let p5 := fun hu => cl151 hu a2
    let p6 := fun hu => cl149 hu a0
    let p7 := of_not_ne (fun hu => cl2 p5 p6 hu)
    let p8 := fun hu => cl147 p7 hu
    let p9 := of_not_ne (fun hu => cl42 p4 hu p8)
    let p10 := fun hu => cl254 p9 hu
    let p11 := fun hu => cl281 a1 hu
    let p12 := fun hu => cl361 hu
    let p13 := of_not_ne (fun hu => cl130 hu p11 p12)
    let p14 := fun hu => cl226 hu p13
    let p15 := fun hu => cl218 hu a0
    let p16 := of_not_ne (fun hu => cl26 p14 p15 hu)
    let p17 := fun hu => cl225 p16 hu
    cl122 p0 p10 p17
  have cl363 : col 16 = 1 → col 25 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl194 hu a0
    let p1 := fun hu => cl349 hu
    let p2 := of_not_ne (fun hu => cl14 hu p0 p1)
    let p3 := fun hu => cl187 p2 hu
    let p4 := fun hu => cl151 hu a1
    let p5 := fun hu => cl190 p2 hu
    let p6 := fun hu => cl362 hu a0 a1
    let p7 := of_not_ne (fun hu => cl58 p5 p6 hu)
    let p8 := fun hu => cl150 hu p7
    let p9 := of_not_ne (fun hu => cl2 p4 hu p8)
    let p10 := fun hu => cl146 p9 hu
    let p11 := of_not_ne (fun hu => cl42 p3 p10 hu)
    let p12 := fun hu => cl328 a1 hu
    let p13 := fun hu => cl281 a0 hu
    let p14 := fun hu => cl361 hu
    let p15 := of_not_ne (fun hu => cl130 hu p13 p14)
    let p16 := fun hu => cl226 hu p15
    let p17 := fun hu => cl219 hu p7
    let p18 := of_not_ne (fun hu => cl26 p16 hu p17)
    let p19 := fun hu => cl224 p18 hu
    let p20 := of_not_ne (fun hu => cl122 p12 p19 hu)
    cl255 p11 p20
  have cl364 : col 14 = 2 → col 25 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl151 hu a1
    let p1 := fun hu => cl150 hu a0
    let p2 := of_not_ne (fun hu => cl2 p0 hu p1)
    let p3 := fun hu => cl143 p2 hu
    let p4 := fun hu => cl277 hu a1
    let p5 := fun hu => cl363 hu a1
    let p6 := of_not_ne (fun hu => cl66 p4 p5 hu)
    let p7 := fun hu => cl216 hu p6
    let p8 := of_not_ne (fun hu => cl22 hu p3 p7)
    let p9 := fun hu => cl211 p8 hu
    let p10 := fun hu => cl219 hu a0
    let p11 := of_not_ne (fun hu => cl26 p9 hu p10)
    let p12 := fun hu => cl227 p11 hu
    let p13 := fun hu => cl361 hu
    let p14 := of_not_ne (fun hu => cl130 hu p12 p13)
    let p15 := fun hu => cl256 hu p14
    let p16 := fun hu => cl146 p2 hu
    let p17 := fun hu => cl328 a1 hu
    let p18 := fun hu => cl224 p11 hu
    let p19 := of_not_ne (fun hu => cl122 p17 p18 hu)
    let p20 := fun hu => cl255 hu p19
    cl42 p15 p16 p20
  have cl366 : col 1 = 1 → col 9 ≠ 1 → col 12 ≠ 2 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl161 a0 hu
    let p1 := of_not_ne (fun hu => cl50 hu p0 a2)
    let p2 := fun hu => cl244 hu p1
    let p3 := fun hu => cl155 a0 hu
    let p4 := of_not_ne (fun hu => cl10 a3 p3 hu)
    let p5 := fun hu => cl183 p4 hu
    cl38 p2 a1 p5
  have cl367 : col 1 = 0 → col 15 ≠ 2 → col 11 ≠ 0 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl166 a0 hu
    let p1 := of_not_ne (fun hu => cl62 p0 hu a1)
    let p2 := fun hu => cl263 hu p1
    let p3 := fun hu => cl163 a0 hu
    let p4 := of_not_ne (fun hu => cl54 p3 a3 hu)
    let p5 := fun hu => cl261 hu p4
    cl46 a2 p2 p5
  have cl368 : col 29 = 2 → col 27 ≠ 2 → col 23 ≠ 0 → col 2 ≠ 0 → col 11 ≠ 0 → col 13 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl276 hu a0
    let p1 := fun hu => cl367 hu p0 a4 a5
    let p2 := of_not_ne (fun hu => cl6 p1 hu a6)
    let p3 := fun hu => cl270 hu a0
    let p4 := of_not_ne (fun hu => cl366 p2 hu p3 a3)
    let p5 := fun hu => cl251 p4 hu
    let p6 := of_not_ne (fun hu => cl110 hu p5 a1)
    let p7 := fun hu => cl307 hu p6
    let p8 := fun hu => cl173 p2 hu
    let p9 := fun hu => cl248 p4 hu
    let p10 := of_not_ne (fun hu => cl94 a2 p9 hu)
    let p11 := fun hu => cl306 hu p10
    cl82 p7 p8 p11
  have cl369 : col 27 = 0 → col 9 ≠ 2 → col 20 ≠ 1 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl250 hu a0
    let p1 := of_not_ne (fun hu => cl38 p0 hu a1)
    let p2 := fun hu => cl248 p1 hu
    let p3 := fun hu => cl307 hu a0
    let p4 := of_not_ne (fun hu => cl82 p3 a2 hu)
    let p5 := fun hu => cl306 p4 hu
    cl94 a3 p2 p5
  have cl370 : col 1 = 1 → col 29 ≠ 2 → col 27 ≠ 2 → col 18 ≠ 2 → col 23 ≠ 0 → col 2 ≠ 0 → col 11 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl155 a0 hu
    let p1 := of_not_ne (fun hu => cl10 a5 p0 hu)
    let p2 := fun hu => cl183 p1 hu
    let p3 := fun hu => cl173 a0 hu
    let p4 := fun hu => cl369 hu p2 p3 a4
    let p5 := of_not_ne (fun hu => cl110 p4 hu a2)
    let p6 := fun hu => cl332 p5 hu
    let p7 := of_not_ne (fun hu => cl118 hu p6 a1)
    let p8 := fun hu => cl292 hu p7
    let p9 := of_not_ne (fun hu => cl74 p8 hu a3)
    let p10 := fun hu => cl266 hu p9
    let p11 := fun hu => cl274 hu p7
    let p12 := fun hu => cl167 a0 hu
    let p13 := of_not_ne (fun hu => cl62 p11 p12 hu)
    let p14 := fun hu => cl264 hu p13
    cl46 a6 p10 p14
  have cl371 : col 31 = 2 → col 23 ≠ 0 → col 2 ≠ 0 → col 11 ≠ 0 → col 13 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl336 hu a0
    let p1 := fun hu => cl368 hu p0 a1 a2 a3 a4 a5
    let p2 := fun hu => cl297 hu a0
    let p3 := fun hu => cl370 hu p1 p0 p2 a1 a2 a3
    let p4 := of_not_ne (fun hu => cl6 hu p3 a5)
    let p5 := fun hu => cl163 p4 hu
    let p6 := of_not_ne (fun hu => cl54 p5 a4 hu)
    let p7 := fun hu => cl261 hu p6
    let p8 := of_not_ne (fun hu => cl46 a3 hu p7)
    let p9 := fun hu => cl266 p8 hu
    let p10 := of_not_ne (fun hu => cl74 hu p9 p2)
    let p11 := fun hu => cl292 p10 hu
    let p12 := of_not_ne (fun hu => cl118 p11 hu p1)
    let p13 := fun hu => cl332 hu p12
    let p14 := of_not_ne (fun hu => cl110 hu p13 p0)
    let p15 := fun hu => cl160 p4 hu
    let p16 := fun hu => cl269 hu p12
    let p17 := of_not_ne (fun hu => cl50 p15 p16 hu)
    let p18 := fun hu => cl246 hu p17
    let p19 := fun hu => cl169 p4 hu
    let p20 := fun hu => cl356 hu
    let p21 := of_not_ne (fun hu => cl78 p19 p20 hu)
    let p22 := fun hu => cl300 p21 hu
    let p23 := of_not_ne (fun hu => cl94 a1 hu p22)
    let p24 := fun hu => cl305 hu p23
    cl369 p14 p18 p24 a1
  have cl372 : col 1 = 0 → col 31 ≠ 2 → col 23 ≠ 0 → col 11 ≠ 0 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl160 a0 hu
    let p1 := fun hu => cl175 a0 hu
    let p2 := of_not_ne (fun hu => cl126 p1 hu a1)
    let p3 := fun hu => cl335 hu p2
    let p4 := fun hu => cl172 a0 hu
    let p5 := fun hu => cl169 a0 hu
    let p6 := fun hu => cl356 hu
    let p7 := of_not_ne (fun hu => cl78 p5 p6 hu)
    let p8 := fun hu => cl300 p7 hu
    let p9 := of_not_ne (fun hu => cl94 a2 hu p8)
    let p10 := fun hu => cl305 hu p9
    let p11 := of_not_ne (fun hu => cl82 p4 p10 hu)
    let p12 := fun hu => cl309 p11 hu
    let p13 := of_not_ne (fun hu => cl110 hu p3 p12)
    let p14 := fun hu => cl331 p13 hu
    let p15 := of_not_ne (fun hu => cl367 a0 hu a3 a4)
    let p16 := fun hu => cl276 p15 hu
    let p17 := of_not_ne (fun hu => cl118 p14 hu p16)
    let p18 := fun hu => cl269 hu p17
    let p19 := of_not_ne (fun hu => cl369 p13 hu p10 a2)
    let p20 := fun hu => cl246 p19 hu
    cl50 p0 p18 p20
  have cl373 : col 28 = 1 → col 33 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl314 hu a0
    let p1 := fun hu => cl318 hu a1
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl310 p2 hu
    let p4 := fun hu => cl184 hu p2
    let p5 := fun hu => cl239 hu a0
    let p6 := fun hu => cl243 hu a1
    let p7 := of_not_ne (fun hu => cl34 hu p5 p6)
    let p8 := fun hu => cl235 p7 hu
    let p9 := fun hu => cl272 hu a0
    let p10 := fun hu => cl180 hu a1
    let p11 := fun hu => cl371 hu p3 p4 p8 p9 p10
    let p12 := fun hu => cl372 hu p11 p3 p8 p9
    let p13 := of_not_ne (fun hu => cl6 p12 hu p10)
    let p14 := fun hu => cl167 p13 hu
    let p15 := fun hu => cl176 p13 hu
    let p16 := of_not_ne (fun hu => cl126 hu p15 p11)
    let p17 := fun hu => cl295 hu p16
    let p18 := fun hu => cl229 hu p7
    let p19 := fun hu => cl158 p13 hu
    let p20 := of_not_ne (fun hu => cl30 p18 p19 hu)
    let p21 := fun hu => cl234 p20 hu
    let p22 := of_not_ne (fun hu => cl74 p17 hu p21)
    let p23 := fun hu => cl266 hu p22
    let p24 := of_not_ne (fun hu => cl46 p8 p23 hu)
    let p25 := fun hu => cl264 p24 hu
    let p26 := of_not_ne (fun hu => cl62 hu p14 p25)
    let p27 := fun hu => cl274 p26 hu
    let p28 := fun hu => cl293 p22 hu
    let p29 := of_not_ne (fun hu => cl118 p27 p28 hu)
    let p30 := fun hu => cl333 hu p29
    cl368 p29 p30 p3 p4 p8 p9 p10
  have cl377 : col 10 = 0 → col 14 ≠ 2 → col 6 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl256 a0 hu
    let p1 := fun hu => cl361 hu
    let p2 := of_not_ne (fun hu => cl130 p0 hu p1)
    let p3 := fun hu => cl227 hu p2
    let p4 := of_not_ne (fun hu => cl26 hu p3 a2)
    let p5 := fun hu => cl187 hu a0
    let p6 := fun hu => cl349 hu
    let p7 := of_not_ne (fun hu => cl14 p5 hu p6)
    let p8 := fun hu => cl191 p7 hu
    let p9 := of_not_ne (fun hu => cl58 hu p8 a1)
    cl217 p4 p9
  have cl378 : col 10 = 1 → col 14 ≠ 2 → col 6 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl257 a0 hu
    let p1 := fun hu => cl361 hu
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl226 hu p2
    let p4 := of_not_ne (fun hu => cl26 p3 hu a2)
    let p5 := fun hu => cl188 hu a0
    let p6 := fun hu => cl349 hu
    let p7 := of_not_ne (fun hu => cl14 hu p5 p6)
    let p8 := fun hu => cl190 p7 hu
    let p9 := of_not_ne (fun hu => cl58 p8 hu a1)
    cl218 p4 p9
  have cl379 : col 25 = 0 → col 6 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl151 hu a0
    let p1 := fun hu => cl364 hu a0
    let p2 := fun hu => cl377 hu p1 a1
    let p3 := fun hu => cl378 hu p1 a1
    let p4 := of_not_ne (fun hu => cl42 p2 p3 hu)
    let p5 := fun hu => cl147 hu p4
    let p6 := of_not_ne (fun hu => cl2 p0 hu p5)
    let p7 := fun hu => cl143 p6 hu
    let p8 := fun hu => cl277 hu a0
    let p9 := fun hu => cl363 hu a0
    let p10 := of_not_ne (fun hu => cl66 p8 p9 hu)
    let p11 := fun hu => cl216 hu p10
    let p12 := of_not_ne (fun hu => cl22 hu p7 p11)
    let p13 := fun hu => cl328 a0 hu
    let p14 := fun hu => cl255 p4 hu
    let p15 := of_not_ne (fun hu => cl122 p13 hu p14)
    let p16 := fun hu => cl224 hu p15
    let p17 := of_not_ne (fun hu => cl26 hu p16 a1)
    cl211 p12 p17
  have cl380 : col 14 ≠ 2 → col 6 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl379 hu a1
    let p1 := fun hu => cl353 hu
    let p2 := of_not_ne (fun hu => cl102 p0 hu p1)
    let p3 := fun hu => cl329 p2 hu
    let p4 := fun hu => cl377 hu a0 a1
    let p5 := fun hu => cl378 hu a0 a1
    let p6 := of_not_ne (fun hu => cl42 p4 p5 hu)
    let p7 := fun hu => cl255 p6 hu
    let p8 := of_not_ne (fun hu => cl122 hu p3 p7)
    let p9 := fun hu => cl223 hu p8
    let p10 := of_not_ne (fun hu => cl26 p9 hu a1)
    let p11 := fun hu => cl152 hu p2
    let p12 := fun hu => cl147 hu p6
    let p13 := of_not_ne (fun hu => cl2 hu p11 p12)
    let p14 := fun hu => cl148 p13 hu
    let p15 := of_not_ne (fun hu => cl58 p14 hu a0)
    cl218 p10 p15
  have cl381 : col 6 = 1 → col 6 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl379 hu a1
    let p1 := fun hu => cl353 hu
    let p2 := of_not_ne (fun hu => cl102 p0 hu p1)
    let p3 := fun hu => cl152 hu p2
    let p4 := of_not_ne (fun hu => cl380 hu a1)
    let p5 := fun hu => cl150 hu p4
    let p6 := of_not_ne (fun hu => cl2 hu p3 p5)
    let p7 := fun hu => cl142 p6 hu
    let p8 := fun hu => cl212 hu a0
    let p9 := fun hu => cl227 a0 hu
    let p10 := fun hu => cl361 hu
    let p11 := of_not_ne (fun hu => cl130 hu p9 p10)
    let p12 := fun hu => cl280 hu p11
    let p13 := fun hu => cl278 hu p2
    let p14 := of_not_ne (fun hu => cl66 p12 p13 hu)
    let p15 := fun hu => cl216 hu p14
    cl22 p7 p8 p15
  have cl382 : col 6 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl379 hu a0
    let p1 := fun hu => cl353 hu
    let p2 := of_not_ne (fun hu => cl102 p0 hu p1)
    let p3 := fun hu => cl152 hu p2
    let p4 := of_not_ne (fun hu => cl380 hu a0)
    let p5 := fun hu => cl150 hu p4
    let p6 := of_not_ne (fun hu => cl2 hu p3 p5)
    let p7 := fun hu => cl145 p6 hu
    let p8 := fun hu => cl381 hu a0
    let p9 := of_not_ne (fun hu => cl26 hu p8 a0)
    let p10 := fun hu => cl226 p9 hu
    let p11 := fun hu => cl361 hu
    let p12 := of_not_ne (fun hu => cl130 p10 hu p11)
    let p13 := fun hu => cl257 hu p12
    let p14 := fun hu => cl223 p9 hu
    let p15 := fun hu => cl329 p2 hu
    let p16 := of_not_ne (fun hu => cl122 p14 p15 hu)
    let p17 := fun hu => cl255 hu p16
    cl42 p7 p13 p17
  have cl387 : col 28 = 2 → False := fun a0 =>
    let p0 := fun hu => cl222 hu a0
    cl382 p0
  have cl389 : col 28 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl359 hu
    let p1 := fun hu => cl387 hu
    cl114 p0 a0 p1
  have cl390 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl239 a0 hu
    cl389 p0
  have cl391 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl272 a0 hu
    cl389 p0
  have cl392 : col 21 = 1 → False := fun a0 =>
    let p0 := fun hu => cl314 a0 hu
    cl389 p0
  have cl393 : col 33 = 2 → False := fun a0 =>
    let p0 := fun hu => cl373 hu a0
    cl389 p0
  have cl395 : col 27 = 1 → col 29 ≠ 2 → col 1 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl155 a2 hu
    let p1 := fun hu => cl179 a2 hu
    let p2 := fun hu => cl393 hu
    let p3 := of_not_ne (fun hu => cl134 hu p1 p2)
    let p4 := fun hu => cl316 hu p3
    let p5 := fun hu => cl392 hu
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl186 hu p6
    let p8 := of_not_ne (fun hu => cl10 hu p0 p7)
    let p9 := fun hu => cl251 hu a0
    let p10 := fun hu => cl332 a0 hu
    let p11 := of_not_ne (fun hu => cl118 hu p10 a1)
    let p12 := fun hu => cl268 hu p11
    let p13 := fun hu => cl161 a2 hu
    let p14 := of_not_ne (fun hu => cl50 p12 p13 hu)
    let p15 := fun hu => cl246 hu p14
    let p16 := of_not_ne (fun hu => cl38 hu p9 p15)
    cl181 p8 p16
  have cl396 : col 29 ≠ 2 → col 27 ≠ 2 → col 1 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl158 a2 hu
    let p1 := fun hu => cl179 a2 hu
    let p2 := fun hu => cl393 hu
    let p3 := of_not_ne (fun hu => cl134 hu p1 p2)
    let p4 := fun hu => cl241 hu p3
    let p5 := fun hu => cl390 hu
    let p6 := of_not_ne (fun hu => cl34 p4 p5 hu)
    let p7 := fun hu => cl231 hu p6
    let p8 := of_not_ne (fun hu => cl30 hu p0 p7)
    let p9 := fun hu => cl395 hu a0 a2
    let p10 := of_not_ne (fun hu => cl110 hu p9 a1)
    let p11 := fun hu => cl331 p10 hu
    let p12 := of_not_ne (fun hu => cl118 p11 hu a0)
    let p13 := fun hu => cl293 hu p12
    let p14 := fun hu => cl334 p10 hu
    let p15 := fun hu => cl176 a2 hu
    let p16 := of_not_ne (fun hu => cl126 p14 p15 hu)
    let p17 := fun hu => cl297 hu p16
    let p18 := of_not_ne (fun hu => cl74 hu p13 p17)
    cl232 p8 p18
  have cl397 : col 29 = 2 → col 1 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl158 a1 hu
    let p1 := fun hu => cl179 a1 hu
    let p2 := fun hu => cl393 hu
    let p3 := of_not_ne (fun hu => cl134 hu p1 p2)
    let p4 := fun hu => cl241 hu p3
    let p5 := fun hu => cl390 hu
    let p6 := of_not_ne (fun hu => cl34 p4 p5 hu)
    let p7 := fun hu => cl231 hu p6
    let p8 := of_not_ne (fun hu => cl30 hu p0 p7)
    let p9 := fun hu => cl232 p8 hu
    let p10 := fun hu => cl167 a1 hu
    let p11 := fun hu => cl276 hu a0
    let p12 := of_not_ne (fun hu => cl62 hu p10 p11)
    let p13 := fun hu => cl262 hu p12
    let p14 := fun hu => cl237 p6 hu
    let p15 := of_not_ne (fun hu => cl46 p13 hu p14)
    let p16 := fun hu => cl266 p15 hu
    let p17 := fun hu => cl294 hu a0
    cl74 p9 p16 p17
  have cl398 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl155 a0 hu
    let p1 := fun hu => cl179 a0 hu
    let p2 := fun hu => cl393 hu
    let p3 := of_not_ne (fun hu => cl134 hu p1 p2)
    let p4 := fun hu => cl316 hu p3
    let p5 := fun hu => cl392 hu
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl186 hu p6
    let p8 := of_not_ne (fun hu => cl10 hu p0 p7)
    let p9 := fun hu => cl181 p8 hu
    let p10 := fun hu => cl397 hu a0
    let p11 := of_not_ne (fun hu => cl396 p10 hu a0)
    let p12 := fun hu => cl252 hu p11
    let p13 := of_not_ne (fun hu => cl38 p9 hu p12)
    let p14 := fun hu => cl173 a0 hu
    let p15 := fun hu => cl309 hu p11
    let p16 := of_not_ne (fun hu => cl82 hu p14 p15)
    let p17 := fun hu => cl304 p16 hu
    let p18 := fun hu => cl312 p6 hu
    let p19 := of_not_ne (fun hu => cl94 p17 hu p18)
    cl248 p13 p19
  have cl399 : col 18 = 1 → col 31 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl233 hu a0
    let p1 := fun hu => cl296 a0 hu
    let p2 := of_not_ne (fun hu => cl126 hu p1 a1)
    let p3 := fun hu => cl175 hu p2
    let p4 := fun hu => cl398 hu
    let p5 := of_not_ne (fun hu => cl6 p3 p4 hu)
    let p6 := fun hu => cl159 p5 hu
    let p7 := of_not_ne (fun hu => cl30 hu p0 p6)
    let p8 := fun hu => cl229 p7 hu
    let p9 := fun hu => cl390 hu
    let p10 := of_not_ne (fun hu => cl34 p8 p9 hu)
    let p11 := fun hu => cl391 hu
    let p12 := fun hu => cl165 p5 hu
    let p13 := of_not_ne (fun hu => cl54 hu p11 p12)
    let p14 := fun hu => cl259 hu p13
    let p15 := fun hu => cl266 hu a0
    let p16 := of_not_ne (fun hu => cl46 p14 p15 hu)
    cl237 p10 p16
  have cl400 : col 1 = 2 → col 12 ≠ 1 → col 9 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl162 a0 hu
    let p1 := of_not_ne (fun hu => cl50 hu a1 p0)
    let p2 := fun hu => cl244 hu p1
    let p3 := of_not_ne (fun hu => cl38 p2 hu a2)
    let p4 := fun hu => cl182 hu p3
    let p5 := fun hu => cl156 a0 hu
    let p6 := of_not_ne (fun hu => cl10 hu p4 p5)
    let p7 := fun hu => cl184 p6 hu
    let p8 := fun hu => cl392 hu
    let p9 := fun hu => cl356 hu
    let p10 := fun hu => cl171 a0 hu
    let p11 := of_not_ne (fun hu => cl78 hu p9 p10)
    let p12 := fun hu => cl298 p11 hu
    let p13 := fun hu => cl248 p3 hu
    let p14 := of_not_ne (fun hu => cl94 p12 p13 hu)
    let p15 := fun hu => cl312 hu p14
    cl86 p7 p8 p15
  have cl401 : col 18 = 0 → col 27 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl398 hu
    let p1 := fun hu => cl292 a0 hu
    let p2 := fun hu => cl333 a1 hu
    let p3 := of_not_ne (fun hu => cl118 p1 hu p2)
    let p4 := fun hu => cl269 hu p3
    let p5 := fun hu => cl252 hu a1
    let p6 := fun hu => cl400 hu p4 p5
    let p7 := of_not_ne (fun hu => cl6 hu p0 p6)
    let p8 := fun hu => cl154 p7 hu
    let p9 := fun hu => cl336 a1 hu
    let p10 := fun hu => cl265 hu a0
    let p11 := fun hu => cl391 hu
    let p12 := of_not_ne (fun hu => cl372 p7 p9 hu p10 p11)
    let p13 := fun hu => cl247 hu p12
    let p14 := of_not_ne (fun hu => cl38 p13 hu p5)
    let p15 := fun hu => cl182 hu p14
    let p16 := fun hu => cl310 hu p12
    let p17 := fun hu => cl392 hu
    let p18 := of_not_ne (fun hu => cl86 p16 p17 hu)
    let p19 := fun hu => cl186 hu p18
    cl10 p8 p15 p19
  have cl402 : col 1 = 0 → col 27 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl154 a0 hu
    let p1 := fun hu => cl172 a0 hu
    let p2 := fun hu => cl309 hu a1
    let p3 := of_not_ne (fun hu => cl82 p1 hu p2)
    let p4 := fun hu => cl305 p3 hu
    let p5 := fun hu => cl169 a0 hu
    let p6 := fun hu => cl356 hu
    let p7 := of_not_ne (fun hu => cl78 p5 p6 hu)
    let p8 := fun hu => cl300 p7 hu
    let p9 := of_not_ne (fun hu => cl94 hu p4 p8)
    let p10 := fun hu => cl247 hu p9
    let p11 := fun hu => cl252 hu a1
    let p12 := of_not_ne (fun hu => cl38 p10 hu p11)
    let p13 := fun hu => cl182 hu p12
    let p14 := fun hu => cl310 hu p9
    let p15 := fun hu => cl392 hu
    let p16 := of_not_ne (fun hu => cl86 p14 p15 hu)
    let p17 := fun hu => cl186 hu p16
    cl10 p0 p13 p17
  have cl403 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl402 hu a0
    let p1 := fun hu => cl398 hu
    let p2 := of_not_ne (fun hu => cl6 p0 p1 hu)
    let p3 := fun hu => cl252 hu a0
    let p4 := of_not_ne (fun hu => cl400 p2 hu p3)
    let p5 := fun hu => cl269 p4 hu
    let p6 := fun hu => cl333 a0 hu
    let p7 := of_not_ne (fun hu => cl118 hu p5 p6)
    let p8 := fun hu => cl274 hu p7
    let p9 := fun hu => cl391 hu
    let p10 := fun hu => cl165 p2 hu
    let p11 := of_not_ne (fun hu => cl54 hu p9 p10)
    let p12 := fun hu => cl259 hu p11
    let p13 := fun hu => cl401 hu a0
    let p14 := fun hu => cl336 a0 hu
    let p15 := fun hu => cl399 hu p14
    let p16 := of_not_ne (fun hu => cl74 p13 p15 hu)
    let p17 := fun hu => cl267 hu p16
    let p18 := of_not_ne (fun hu => cl46 p12 hu p17)
    let p19 := fun hu => cl263 p18 hu
    let p20 := fun hu => cl168 p2 hu
    cl62 p8 p19 p20
  have cl404 : col 9 ≠ 2 → col 1 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl400 a1 hu a0)
    let p1 := fun hu => cl269 p0 hu
    let p2 := fun hu => cl245 hu p0
    let p3 := of_not_ne (fun hu => cl38 hu p2 a0)
    let p4 := fun hu => cl250 p3 hu
    let p5 := fun hu => cl403 hu
    let p6 := of_not_ne (fun hu => cl110 p4 hu p5)
    let p7 := fun hu => cl335 p6 hu
    let p8 := fun hu => cl177 a1 hu
    let p9 := of_not_ne (fun hu => cl126 hu p7 p8)
    let p10 := fun hu => cl295 hu p9
    let p11 := fun hu => cl399 hu p8
    let p12 := of_not_ne (fun hu => cl74 p10 p11 hu)
    let p13 := fun hu => cl294 p12 hu
    let p14 := of_not_ne (fun hu => cl118 hu p1 p13)
    let p15 := fun hu => cl274 hu p14
    let p16 := fun hu => cl391 hu
    let p17 := fun hu => cl165 a1 hu
    let p18 := of_not_ne (fun hu => cl54 hu p16 p17)
    let p19 := fun hu => cl259 hu p18
    let p20 := fun hu => cl267 hu p12
    let p21 := of_not_ne (fun hu => cl46 p19 hu p20)
    let p22 := fun hu => cl263 p21 hu
    let p23 := fun hu => cl168 a1 hu
    cl62 p15 p22 p23
  have cl405 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl356 hu
    let p1 := fun hu => cl171 a0 hu
    let p2 := of_not_ne (fun hu => cl78 hu p0 p1)
    let p3 := fun hu => cl298 p2 hu
    let p4 := of_not_ne (fun hu => cl404 hu a0)
    let p5 := fun hu => cl249 p4 hu
    let p6 := of_not_ne (fun hu => cl94 p3 hu p5)
    let p7 := fun hu => cl305 hu p6
    let p8 := fun hu => cl174 a0 hu
    let p9 := of_not_ne (fun hu => cl82 hu p7 p8)
    let p10 := fun hu => cl307 p9 hu
    let p11 := fun hu => cl403 hu
    let p12 := of_not_ne (fun hu => cl110 p10 hu p11)
    let p13 := fun hu => cl332 p12 hu
    let p14 := fun hu => cl335 p12 hu
    let p15 := fun hu => cl177 a0 hu
    let p16 := of_not_ne (fun hu => cl126 hu p14 p15)
    let p17 := fun hu => cl295 hu p16
    let p18 := fun hu => cl399 hu p15
    let p19 := of_not_ne (fun hu => cl74 p17 p18 hu)
    let p20 := fun hu => cl294 p19 hu
    let p21 := of_not_ne (fun hu => cl118 hu p13 p20)
    let p22 := fun hu => cl274 hu p21
    let p23 := fun hu => cl391 hu
    let p24 := fun hu => cl165 a0 hu
    let p25 := of_not_ne (fun hu => cl54 hu p23 p24)
    let p26 := fun hu => cl259 hu p25
    let p27 := fun hu => cl267 hu p19
    let p28 := of_not_ne (fun hu => cl46 p26 hu p27)
    let p29 := fun hu => cl263 p28 hu
    let p30 := fun hu => cl168 a0 hu
    cl62 p22 p29 p30
  have cl406 : col 1 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl398 hu
    let p1 := fun hu => cl405 hu
    cl6 a0 p0 p1
  have cl407 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl154 hu a0
    cl406 p0
  have cl408 : col 7 = 0 → False := fun a0 =>
    let p0 := fun hu => cl157 hu a0
    cl406 p0
  have cl409 : col 12 = 0 → False := fun a0 =>
    let p0 := fun hu => cl160 hu a0
    cl406 p0
  have cl410 : col 13 = 0 → False := fun a0 =>
    let p0 := fun hu => cl163 hu a0
    cl406 p0
  have cl412 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl169 hu a0
    cl406 p0
  have cl414 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl175 hu a0
    cl406 p0
  have cl416 : col 13 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl410 hu
    let p1 := fun hu => cl391 hu
    cl54 p0 p1 a0
  have cl417 : col 19 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl412 hu
    let p1 := fun hu => cl356 hu
    cl78 p0 p1 a0
  have cl419 : col 11 = 2 → False := fun a0 =>
    let p0 := fun hu => cl261 a0 hu
    cl416 p0
  have cl420 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl300 hu a0
    cl417 p0
  have cl421 : col 29 = 0 → col 18 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl331 hu a0
    let p2 := fun hu => cl403 hu
    let p3 := of_not_ne (fun hu => cl110 p1 hu p2)
    let p4 := fun hu => cl335 p3 hu
    let p5 := fun hu => cl292 hu a0
    let p6 := of_not_ne (fun hu => cl74 p5 a1 hu)
    let p7 := fun hu => cl297 p6 hu
    cl126 p0 p4 p7
  have cl422 : col 18 ≠ 1 → col 29 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl406 hu)
    let p1 := fun hu => cl421 hu a0
    let p2 := of_not_ne (fun hu => cl118 p1 a1 hu)
    let p3 := fun hu => cl276 hu p2
    let p4 := fun hu => cl391 hu
    let p5 := of_not_ne (fun hu => cl367 p0 p3 hu p4)
    let p6 := fun hu => cl294 hu p2
    let p7 := of_not_ne (fun hu => cl74 hu a0 p6)
    cl265 p5 p7
  have cl423 : col 18 = 1 → False := fun a0 =>
    let p0 := fun hu => cl266 hu a0
    let p1 := fun hu => cl419 hu
    let p2 := of_not_ne (fun hu => cl46 hu p0 p1)
    let p3 := fun hu => cl235 hu p2
    let p4 := fun hu => cl390 hu
    let p5 := fun hu => cl408 hu
    let p6 := fun hu => cl233 hu a0
    let p7 := of_not_ne (fun hu => cl30 p5 p6 hu)
    let p8 := fun hu => cl231 p7 hu
    cl34 p3 p4 p8
  have cl427 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl269 a0 hu
    let p1 := of_not_ne (fun hu => cl422 hu p0)
    cl423 p1
  have cl429 : col 27 = 1 → False := fun a0 =>
    let p0 := fun hu => cl332 a0 hu
    let p1 := of_not_ne (fun hu => cl422 hu p0)
    cl423 p1
  have cl430 : col 12 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl409 hu
    let p1 := fun hu => cl427 hu
    cl50 p0 p1 a0
  have cl432 : col 27 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl429 hu
    let p1 := fun hu => cl403 hu
    cl110 a0 p0 p1
  have cl433 : col 9 = 2 → False := fun a0 =>
    let p0 := fun hu => cl246 a0 hu
    cl430 p0
  have cl434 : col 9 = 0 → False := fun a0 =>
    let p0 := fun hu => cl250 a0 hu
    cl432 p0
  have cl435 : col 9 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl433 hu
    cl38 p0 a0 p1
  have cl436 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl182 a0 hu
    cl435 p0
  have cl437 : col 23 = 1 → False := fun a0 =>
    let p0 := fun hu => cl248 hu a0
    cl435 p0
  have cl438 : col 2 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl407 hu
    let p1 := fun hu => cl436 hu
    cl10 p0 p1 a0
  have cl439 : col 23 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl420 hu
    cl94 a0 p0 p1
  have cl440 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl186 hu a0
    cl438 p0
  have cl441 : col 21 = 0 → False := fun a0 =>
    let p0 := fun hu => cl310 a0 hu
    cl439 p0
  have cl442 : False := 
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl392 hu
    let p2 := fun hu => cl440 hu
    cl86 p0 p1 p2
  exact cl442
