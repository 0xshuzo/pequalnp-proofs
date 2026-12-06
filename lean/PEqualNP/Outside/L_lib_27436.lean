import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27436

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

end PEqualNP.Outside.L_lib_27436

open PEqualNP.Outside.L_lib_27436 in
theorem PEqualNP.Outside.L_lib_27436 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 6), (0, 23), (0, 24), (1, 8), (1, 10), (1, 14), (1, 33), (2, 8), (2, 9), (2, 14), (2, 34), (3, 7), (3, 11), (3, 22), (3, 26), (4, 15), (4, 32), (4, 35), (5, 6), (5, 21), (5, 32), (5, 35), (6, 13), (6, 25), (6, 32), (7, 16), (7, 17), (7, 30), (8, 10), (8, 11), (8, 22), (9, 19), (9, 22), (9, 27), (9, 35), (10, 12), (10, 21), (10, 35), (11, 20), (11, 33), (12, 17), (12, 23), (12, 24), (12, 29), (13, 19), (13, 23), (13, 27), (14, 21), (14, 28), (15, 21), (15, 23), (15, 25), (15, 28), (15, 32), (16, 18), (16, 31), (16, 34), (17, 26), (17, 31), (18, 25), (18, 28), (18, 29), (18, 30), (19, 31), (19, 34), (20, 26), (20, 35), (22, 28), (22, 30), (23, 31), (24, 35), (25, 26), (25, 27), (26, 29), (27, 30), (28, 34), (29, 35), (33, 35)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 4) (col0 15) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 6), (0, 23), (0, 24), (1, 8), (1, 10), (1, 14), (1, 33), (2, 8), (2, 9), (2, 14), (2, 34), (3, 7), (3, 11), (3, 22), (3, 26), (4, 15), (4, 32), (4, 35), (5, 6), (5, 21), (5, 32), (5, 35), (6, 13), (6, 25), (6, 32), (7, 16), (7, 17), (7, 30), (8, 10), (8, 11), (8, 22), (9, 19), (9, 22), (9, 27), (9, 35), (10, 12), (10, 21), (10, 35), (11, 20), (11, 33), (12, 17), (12, 23), (12, 24), (12, 29), (13, 19), (13, 23), (13, 27), (14, 21), (14, 28), (15, 21), (15, 23), (15, 25), (15, 28), (15, 32), (16, 18), (16, 31), (16, 34), (17, 26), (17, 31), (18, 25), (18, 28), (18, 29), (18, 30), (19, 31), (19, 34), (20, 26), (20, 35), (22, 28), (22, 30), (23, 31), (24, 35), (25, 26), (25, 27), (26, 29), (27, 30), (28, 34), (29, 35), (33, 35)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 4) (col0 15) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 4 = 0 := perm_left (col0 4) (col0 15)
  have cv0 : col 15 = 1 := perm_right (col0 4) (col0 15) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e78 := (peel h).1
  have cl0 : col 4 ≠ 0 → False := fun h => h cu0
  have cl1 : col 15 ≠ 1 → False := fun h => h cv0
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
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 0 = 0 → col 4 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl150 : col 0 = 1 → col 6 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl154 : col 0 = 2 → col 23 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl156 : col 0 = 1 → col 24 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl158 : col 1 = 0 → col 8 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl159 : col 1 = 1 → col 8 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl160 : col 1 = 2 → col 8 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl161 : col 1 = 0 → col 10 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl162 : col 1 = 1 → col 10 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl164 : col 1 = 0 → col 14 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl165 : col 1 = 1 → col 14 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl166 : col 1 = 2 → col 14 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl167 : col 1 = 0 → col 33 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl168 : col 1 = 1 → col 33 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl169 : col 1 = 2 → col 33 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl170 : col 2 = 0 → col 8 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl171 : col 2 = 1 → col 8 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl172 : col 2 = 2 → col 8 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl173 : col 2 = 0 → col 9 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl174 : col 2 = 1 → col 9 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl175 : col 2 = 2 → col 9 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl176 : col 2 = 0 → col 14 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl177 : col 2 = 1 → col 14 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl180 : col 2 = 1 → col 34 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl181 : col 2 = 2 → col 34 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl182 : col 3 = 0 → col 7 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl183 : col 3 = 1 → col 7 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl184 : col 3 = 2 → col 7 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl185 : col 3 = 0 → col 11 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl187 : col 3 = 2 → col 11 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl188 : col 3 = 0 → col 22 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl189 : col 3 = 1 → col 22 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl192 : col 3 = 1 → col 26 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl193 : col 3 = 2 → col 26 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl197 : col 4 = 0 → col 32 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl200 : col 4 = 0 → col 35 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl203 : col 5 = 0 → col 6 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl206 : col 5 = 0 → col 21 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl211 : col 5 = 2 → col 32 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl213 : col 5 = 1 → col 35 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl215 : col 6 = 0 → col 13 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl216 : col 6 = 1 → col 13 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl218 : col 6 = 0 → col 25 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl223 : col 6 = 2 → col 32 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl224 : col 7 = 0 → col 16 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl225 : col 7 = 1 → col 16 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl226 : col 7 = 2 → col 16 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl227 : col 7 = 0 → col 17 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl228 : col 7 = 1 → col 17 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl229 : col 7 = 2 → col 17 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl230 : col 7 = 0 → col 30 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl232 : col 7 = 2 → col 30 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl233 : col 8 = 0 → col 10 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl236 : col 8 = 0 → col 11 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl237 : col 8 = 1 → col 11 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl238 : col 8 = 2 → col 11 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl239 : col 8 = 0 → col 22 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl240 : col 8 = 1 → col 22 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl241 : col 8 = 2 → col 22 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl242 : col 9 = 0 → col 19 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl243 : col 9 = 1 → col 19 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl245 : col 9 = 0 → col 22 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl246 : col 9 = 1 → col 22 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl247 : col 9 = 2 → col 22 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl248 : col 9 = 0 → col 27 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl249 : col 9 = 1 → col 27 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl252 : col 9 = 1 → col 35 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl253 : col 9 = 2 → col 35 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl254 : col 10 = 0 → col 12 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl257 : col 10 = 0 → col 21 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl259 : col 10 = 2 → col 21 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl261 : col 10 = 1 → col 35 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl262 : col 10 = 2 → col 35 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl263 : col 11 = 0 → col 20 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl264 : col 11 = 1 → col 20 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl265 : col 11 = 2 → col 20 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl266 : col 11 = 0 → col 33 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl267 : col 11 = 1 → col 33 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl270 : col 12 = 1 → col 17 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl271 : col 12 = 2 → col 17 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl272 : col 12 = 0 → col 23 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl274 : col 12 = 2 → col 23 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl275 : col 12 = 0 → col 24 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl279 : col 12 = 1 → col 29 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl280 : col 12 = 2 → col 29 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl283 : col 13 = 2 → col 19 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl284 : col 13 = 0 → col 23 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl286 : col 13 = 2 → col 23 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl288 : col 13 = 1 → col 27 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl289 : col 13 = 2 → col 27 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl292 : col 14 = 2 → col 21 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl293 : col 14 = 0 → col 28 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl295 : col 14 = 2 → col 28 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl297 : col 15 = 1 → col 21 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl300 : col 15 = 1 → col 23 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl303 : col 15 = 1 → col 25 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl306 : col 15 = 1 → col 28 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl309 : col 15 = 1 → col 32 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl311 : col 16 = 0 → col 18 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl312 : col 16 = 1 → col 18 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl315 : col 16 = 1 → col 31 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl316 : col 16 = 2 → col 31 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl317 : col 16 = 0 → col 34 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl318 : col 16 = 1 → col 34 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl319 : col 16 = 2 → col 34 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl320 : col 17 = 0 → col 26 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl322 : col 17 = 2 → col 26 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl324 : col 17 = 1 → col 31 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl325 : col 17 = 2 → col 31 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl326 : col 18 = 0 → col 25 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl328 : col 18 = 2 → col 25 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl329 : col 18 = 0 → col 28 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl331 : col 18 = 2 → col 28 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl332 : col 18 = 0 → col 29 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl333 : col 18 = 1 → col 29 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl335 : col 18 = 0 → col 30 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl336 : col 18 = 1 → col 30 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl337 : col 18 = 2 → col 30 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl339 : col 19 = 1 → col 31 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl340 : col 19 = 2 → col 31 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl341 : col 19 = 0 → col 34 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl342 : col 19 = 1 → col 34 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl343 : col 19 = 2 → col 34 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl344 : col 20 = 0 → col 26 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl345 : col 20 = 1 → col 26 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl348 : col 20 = 1 → col 35 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl349 : col 20 = 2 → col 35 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl350 : col 22 = 0 → col 28 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl352 : col 22 = 2 → col 28 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl353 : col 22 = 0 → col 30 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl354 : col 22 = 1 → col 30 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl355 : col 22 = 2 → col 30 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl356 : col 23 = 0 → col 31 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl358 : col 23 = 2 → col 31 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl361 : col 24 = 2 → col 35 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl364 : col 25 = 2 → col 26 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl365 : col 25 = 0 → col 27 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl367 : col 25 = 2 → col 27 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl368 : col 26 = 0 → col 29 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl369 : col 26 = 1 → col 29 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl371 : col 27 = 0 → col 30 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl372 : col 27 = 1 → col 30 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl374 : col 28 = 0 → col 34 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl376 : col 28 = 2 → col 34 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl378 : col 29 = 1 → col 35 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl379 : col 29 = 2 → col 35 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl381 : col 33 = 1 → col 35 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl382 : col 33 = 2 → col 35 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl387 : col 0 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl146 a0 p0
  have cl388 : col 32 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl197 p0 a0
  have cl389 : col 35 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl200 p0 a0
  have cl390 : col 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl297 p0 a0
  have cl391 : col 23 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl300 p0 a0
  have cl392 : col 25 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl303 p0 a0
  have cl393 : col 28 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl306 p0 a0
  have cl394 : col 32 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl309 p0 a0
  have cl395 : col 32 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl394 hu
    cl130 p0 p1 a0
  have cl396 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl211 a0 hu
    cl395 p0
  have cl397 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl223 a0 hu
    cl395 p0
  have cl398 : col 30 = 2 → col 33 = 1 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl393 hu
    let p1 := fun hu => cl376 hu a2
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl329 hu p2
    let p4 := fun hu => cl337 hu a0
    let p5 := of_not_ne (fun hu => cl74 p3 hu p4)
    let p6 := fun hu => cl333 p5 hu
    let p7 := fun hu => cl379 hu a3
    let p8 := of_not_ne (fun hu => cl118 hu p6 p7)
    let p9 := fun hu => cl368 hu p8
    let p10 := fun hu => cl267 hu a1
    let p11 := fun hu => cl168 hu a1
    let p12 := fun hu => cl293 hu p2
    let p13 := fun hu => cl350 hu p2
    let p14 := fun hu => cl355 hu a0
    let p15 := of_not_ne (fun hu => cl90 p13 hu p14)
    let p16 := fun hu => cl246 hu p15
    let p17 := fun hu => cl253 hu a3
    let p18 := of_not_ne (fun hu => cl38 hu p16 p17)
    let p19 := fun hu => cl173 hu p18
    let p20 := fun hu => cl181 hu a2
    let p21 := of_not_ne (fun hu => cl10 p19 hu p20)
    let p22 := fun hu => cl177 p21 hu
    let p23 := of_not_ne (fun hu => cl58 p12 p22 hu)
    let p24 := fun hu => cl166 hu p23
    let p25 := of_not_ne (fun hu => cl6 hu p11 p24)
    let p26 := fun hu => cl158 p25 hu
    let p27 := fun hu => cl240 hu p15
    let p28 := of_not_ne (fun hu => cl34 p26 p27 hu)
    let p29 := fun hu => cl238 p28 hu
    let p30 := of_not_ne (fun hu => cl46 hu p10 p29)
    let p31 := fun hu => cl263 p30 hu
    let p32 := fun hu => cl349 hu a3
    let p33 := of_not_ne (fun hu => cl82 p31 hu p32)
    let p34 := fun hu => cl345 p33 hu
    let p35 := fun hu => cl185 hu p30
    let p36 := fun hu => cl189 hu p15
    let p37 := of_not_ne (fun hu => cl14 p35 p36 hu)
    let p38 := fun hu => cl193 p37 hu
    cl106 p9 p34 p38
  have cl399 : col 8 = 0 → col 1 ≠ 1 → col 34 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl393 hu
    let p1 := fun hu => cl376 hu a2
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl293 hu p2
    let p4 := fun hu => cl170 hu a0
    let p5 := fun hu => cl181 hu a2
    let p6 := of_not_ne (fun hu => cl10 p4 hu p5)
    let p7 := fun hu => cl177 p6 hu
    let p8 := fun hu => cl158 hu a0
    let p9 := of_not_ne (fun hu => cl6 p8 a1 hu)
    let p10 := fun hu => cl166 p9 hu
    cl58 p3 p7 p10
  have cl400 : col 27 = 2 → col 13 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl392 hu
    let p1 := fun hu => cl367 hu a0
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl218 hu p2
    let p4 := fun hu => cl289 hu a0
    let p5 := of_not_ne (fun hu => cl54 a1 hu p4)
    let p6 := fun hu => cl216 hu p5
    let p7 := fun hu => cl397 hu
    cl26 p3 p6 p7
  have cl401 : col 27 = 0 → col 30 ≠ 2 → col 18 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl371 a0 hu
    let p1 := of_not_ne (fun hu => cl122 p0 hu a1)
    let p2 := fun hu => cl336 hu p1
    let p3 := fun hu => cl365 hu a0
    let p4 := fun hu => cl392 hu
    let p5 := of_not_ne (fun hu => cl102 p3 p4 hu)
    let p6 := fun hu => cl328 hu p5
    cl74 a2 p2 p6
  have cl402 : col 31 = 2 → col 33 = 1 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl267 hu a1
    let p1 := fun hu => cl168 hu a1
    let p2 := fun hu => cl399 hu p1 a2
    let p3 := fun hu => cl398 hu a1 a2 a3
    let p4 := fun hu => cl393 hu
    let p5 := fun hu => cl376 hu a2
    let p6 := of_not_ne (fun hu => cl114 hu p4 p5)
    let p7 := fun hu => cl329 hu p6
    let p8 := fun hu => cl401 hu p3 p7
    let p9 := fun hu => cl391 hu
    let p10 := fun hu => cl358 hu a0
    let p11 := of_not_ne (fun hu => cl94 hu p9 p10)
    let p12 := fun hu => cl284 hu p11
    let p13 := fun hu => cl400 hu p12
    let p14 := of_not_ne (fun hu => cl110 p8 hu p13)
    let p15 := fun hu => cl249 hu p14
    let p16 := fun hu => cl253 hu a3
    let p17 := of_not_ne (fun hu => cl38 hu p15 p16)
    let p18 := fun hu => cl173 hu p17
    let p19 := fun hu => cl181 hu a2
    let p20 := of_not_ne (fun hu => cl10 p18 hu p19)
    let p21 := fun hu => cl171 p20 hu
    let p22 := of_not_ne (fun hu => cl34 p2 p21 hu)
    let p23 := fun hu => cl238 p22 hu
    let p24 := of_not_ne (fun hu => cl46 hu p0 p23)
    let p25 := fun hu => cl263 p24 hu
    let p26 := fun hu => cl349 hu a3
    let p27 := of_not_ne (fun hu => cl82 p25 hu p26)
    let p28 := fun hu => cl345 p27 hu
    let p29 := fun hu => cl185 hu p24
    let p30 := fun hu => cl350 hu p6
    let p31 := fun hu => cl241 p22 hu
    let p32 := of_not_ne (fun hu => cl90 p30 hu p31)
    let p33 := fun hu => cl189 hu p32
    let p34 := of_not_ne (fun hu => cl14 p29 p33 hu)
    let p35 := fun hu => cl193 p34 hu
    let p36 := of_not_ne (fun hu => cl106 hu p28 p35)
    let p37 := fun hu => cl320 hu p36
    let p38 := fun hu => cl372 p14 hu
    let p39 := of_not_ne (fun hu => cl122 hu p38 p3)
    let p40 := fun hu => cl230 hu p39
    let p41 := fun hu => cl184 p34 hu
    let p42 := of_not_ne (fun hu => cl30 p40 hu p41)
    let p43 := fun hu => cl228 p42 hu
    let p44 := fun hu => cl325 hu a0
    cl70 p37 p43 p44
  have cl404 : col 13 = 0 → False := fun a0 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl215 hu a0
    let p2 := fun hu => cl397 hu
    let p3 := of_not_ne (fun hu => cl26 p1 hu p2)
    let p4 := fun hu => cl150 hu p3
    let p5 := fun hu => cl284 a0 hu
    let p6 := fun hu => cl391 hu
    let p7 := of_not_ne (fun hu => cl94 p5 p6 hu)
    let p8 := fun hu => cl154 hu p7
    cl2 p0 p4 p8
  have cl405 : col 27 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl400 a0 hu)
    cl404 p0
  have cl406 : col 27 = 0 → col 28 = 0 → col 9 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl350 hu a1
    let p1 := fun hu => cl248 hu a0
    let p2 := of_not_ne (fun hu => cl38 p1 hu a2)
    let p3 := fun hu => cl246 p2 hu
    let p4 := fun hu => cl329 hu a1
    let p5 := of_not_ne (fun hu => cl401 a0 hu p4)
    let p6 := fun hu => cl355 hu p5
    cl90 p0 p3 p6
  have cl407 : col 34 = 2 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl391 hu
    let p1 := fun hu => cl404 hu
    let p2 := fun hu => cl393 hu
    let p3 := fun hu => cl376 hu a0
    let p4 := of_not_ne (fun hu => cl114 hu p2 p3)
    let p5 := fun hu => cl253 hu a1
    let p6 := fun hu => cl406 hu p4 p5
    let p7 := fun hu => cl405 hu
    let p8 := of_not_ne (fun hu => cl110 p6 hu p7)
    let p9 := fun hu => cl288 hu p8
    let p10 := of_not_ne (fun hu => cl54 p1 p9 hu)
    let p11 := fun hu => cl286 p10 hu
    let p12 := of_not_ne (fun hu => cl94 hu p0 p11)
    let p13 := fun hu => cl356 p12 hu
    let p14 := fun hu => cl249 hu p8
    let p15 := of_not_ne (fun hu => cl38 hu p14 p5)
    let p16 := fun hu => cl242 p15 hu
    let p17 := fun hu => cl343 hu a0
    let p18 := of_not_ne (fun hu => cl78 p16 hu p17)
    let p19 := fun hu => cl339 p18 hu
    let p20 := of_not_ne (fun hu => cl126 p13 p19 hu)
    let p21 := fun hu => cl402 p20 hu a0 a1
    let p22 := fun hu => cl382 hu a1
    let p23 := of_not_ne (fun hu => cl134 hu p21 p22)
    let p24 := fun hu => cl167 hu p23
    let p25 := fun hu => cl293 hu p4
    let p26 := fun hu => cl173 hu p15
    let p27 := fun hu => cl181 hu a0
    let p28 := of_not_ne (fun hu => cl10 p26 hu p27)
    let p29 := fun hu => cl177 p28 hu
    let p30 := of_not_ne (fun hu => cl58 p25 p29 hu)
    let p31 := fun hu => cl166 hu p30
    let p32 := of_not_ne (fun hu => cl6 p24 hu p31)
    let p33 := fun hu => cl390 hu
    let p34 := fun hu => cl292 p30 hu
    let p35 := of_not_ne (fun hu => cl86 hu p33 p34)
    let p36 := fun hu => cl257 hu p35
    let p37 := fun hu => cl262 hu a1
    let p38 := of_not_ne (fun hu => cl42 p36 hu p37)
    cl162 p32 p38
  have cl408 : col 27 = 1 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl249 hu a0
    let p1 := fun hu => cl253 hu a1
    let p2 := of_not_ne (fun hu => cl38 hu p0 p1)
    let p3 := fun hu => cl242 p2 hu
    let p4 := fun hu => cl404 hu
    let p5 := fun hu => cl288 hu a0
    let p6 := of_not_ne (fun hu => cl54 p4 p5 hu)
    let p7 := fun hu => cl283 p6 hu
    let p8 := of_not_ne (fun hu => cl78 p3 hu p7)
    let p9 := fun hu => cl342 p8 hu
    let p10 := fun hu => cl407 hu a1
    let p11 := of_not_ne (fun hu => cl138 hu p9 p10)
    let p12 := fun hu => cl317 hu p11
    let p13 := fun hu => cl391 hu
    let p14 := fun hu => cl286 p6 hu
    let p15 := of_not_ne (fun hu => cl94 hu p13 p14)
    let p16 := fun hu => cl356 p15 hu
    let p17 := fun hu => cl339 p8 hu
    let p18 := of_not_ne (fun hu => cl126 p16 p17 hu)
    let p19 := fun hu => cl316 hu p18
    let p20 := of_not_ne (fun hu => cl66 p12 hu p19)
    let p21 := fun hu => cl312 p20 hu
    let p22 := fun hu => cl374 hu p11
    let p23 := fun hu => cl393 hu
    let p24 := of_not_ne (fun hu => cl114 p22 p23 hu)
    let p25 := fun hu => cl331 hu p24
    let p26 := of_not_ne (fun hu => cl74 hu p21 p25)
    let p27 := fun hu => cl332 p26 hu
    let p28 := fun hu => cl379 hu a1
    let p29 := of_not_ne (fun hu => cl118 p27 hu p28)
    let p30 := fun hu => cl369 hu p29
    let p31 := fun hu => cl326 p26 hu
    let p32 := fun hu => cl392 hu
    let p33 := of_not_ne (fun hu => cl102 p31 p32 hu)
    let p34 := fun hu => cl364 p33 hu
    let p35 := of_not_ne (fun hu => cl106 hu p30 p34)
    let p36 := fun hu => cl344 hu p35
    let p37 := fun hu => cl349 hu a1
    let p38 := of_not_ne (fun hu => cl82 p36 hu p37)
    let p39 := fun hu => cl264 hu p38
    let p40 := fun hu => cl225 hu p20
    let p41 := fun hu => cl335 p26 hu
    let p42 := fun hu => cl372 a0 hu
    let p43 := of_not_ne (fun hu => cl122 p41 p42 hu)
    let p44 := fun hu => cl232 hu p43
    let p45 := of_not_ne (fun hu => cl30 hu p40 p44)
    let p46 := fun hu => cl182 hu p45
    let p47 := fun hu => cl245 p2 hu
    let p48 := fun hu => cl352 hu p24
    let p49 := of_not_ne (fun hu => cl90 p47 hu p48)
    let p50 := fun hu => cl189 hu p49
    let p51 := of_not_ne (fun hu => cl14 p46 p50 hu)
    let p52 := fun hu => cl187 p51 hu
    let p53 := of_not_ne (fun hu => cl46 hu p39 p52)
    let p54 := fun hu => cl266 p53 hu
    let p55 := fun hu => cl382 hu a1
    let p56 := of_not_ne (fun hu => cl134 p54 hu p55)
    let p57 := fun hu => cl168 hu p56
    let p58 := fun hu => cl236 hu p53
    let p59 := fun hu => cl240 hu p49
    let p60 := of_not_ne (fun hu => cl34 p58 p59 hu)
    let p61 := fun hu => cl160 hu p60
    let p62 := of_not_ne (fun hu => cl6 hu p57 p61)
    let p63 := fun hu => cl164 p62 hu
    let p64 := fun hu => cl173 hu p2
    let p65 := fun hu => cl172 hu p60
    let p66 := of_not_ne (fun hu => cl10 p64 hu p65)
    let p67 := fun hu => cl177 p66 hu
    let p68 := fun hu => cl295 hu p24
    cl58 p63 p67 p68
  have cl409 : col 16 = 0 → col 11 ≠ 1 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl408 hu a2
    let p1 := fun hu => cl405 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl248 hu p2
    let p4 := fun hu => cl253 hu a2
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl246 p5 hu
    let p7 := fun hu => cl406 p2 hu p4
    let p8 := fun hu => cl393 hu
    let p9 := of_not_ne (fun hu => cl114 p7 p8 hu)
    let p10 := fun hu => cl352 hu p9
    let p11 := of_not_ne (fun hu => cl90 hu p6 p10)
    let p12 := fun hu => cl188 hu p11
    let p13 := fun hu => cl224 hu a0
    let p14 := fun hu => cl311 a0 hu
    let p15 := of_not_ne (fun hu => cl401 p2 hu p14)
    let p16 := fun hu => cl232 hu p15
    let p17 := of_not_ne (fun hu => cl30 p13 hu p16)
    let p18 := fun hu => cl183 hu p17
    let p19 := of_not_ne (fun hu => cl14 p12 p18 hu)
    let p20 := fun hu => cl187 p19 hu
    let p21 := of_not_ne (fun hu => cl46 hu a1 p20)
    let p22 := fun hu => cl263 p21 hu
    let p23 := fun hu => cl365 hu p2
    let p24 := fun hu => cl392 hu
    let p25 := of_not_ne (fun hu => cl102 p23 p24 hu)
    let p26 := fun hu => cl328 hu p25
    let p27 := of_not_ne (fun hu => cl74 p14 hu p26)
    let p28 := fun hu => cl333 p27 hu
    let p29 := fun hu => cl379 hu a2
    let p30 := of_not_ne (fun hu => cl118 hu p28 p29)
    let p31 := fun hu => cl368 hu p30
    let p32 := fun hu => cl364 p25 hu
    let p33 := of_not_ne (fun hu => cl106 p31 hu p32)
    let p34 := fun hu => cl345 hu p33
    let p35 := fun hu => cl349 hu a2
    cl82 p22 p34 p35
  have cl410 : col 26 = 1 → col 11 ≠ 1 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl192 hu a0
    let p1 := fun hu => cl345 hu a0
    let p2 := fun hu => cl349 hu a2
    let p3 := of_not_ne (fun hu => cl82 hu p1 p2)
    let p4 := fun hu => cl263 hu p3
    let p5 := of_not_ne (fun hu => cl46 p4 a1 hu)
    let p6 := fun hu => cl187 hu p5
    let p7 := of_not_ne (fun hu => cl14 hu p0 p6)
    let p8 := fun hu => cl408 hu a2
    let p9 := fun hu => cl405 hu
    let p10 := of_not_ne (fun hu => cl110 hu p8 p9)
    let p11 := fun hu => cl248 hu p10
    let p12 := fun hu => cl253 hu a2
    let p13 := of_not_ne (fun hu => cl38 p11 hu p12)
    let p14 := fun hu => cl246 p13 hu
    let p15 := fun hu => cl406 p10 hu p12
    let p16 := fun hu => cl393 hu
    let p17 := of_not_ne (fun hu => cl114 p15 p16 hu)
    let p18 := fun hu => cl352 hu p17
    let p19 := of_not_ne (fun hu => cl90 hu p14 p18)
    cl188 p7 p19
  have cl411 : col 12 = 0 → col 24 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl275 a0 hu
    let p2 := of_not_ne (fun hu => cl98 p1 hu a1)
    let p3 := fun hu => cl156 hu p2
    let p4 := fun hu => cl272 a0 hu
    let p5 := fun hu => cl391 hu
    let p6 := of_not_ne (fun hu => cl94 p4 p5 hu)
    let p7 := fun hu => cl154 hu p6
    cl2 p0 p3 p7
  have cl412 : col 11 ≠ 1 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl408 hu a1
    let p1 := fun hu => cl405 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl248 hu p2
    let p4 := fun hu => cl253 hu a1
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl243 p5 hu
    let p7 := fun hu => cl391 hu
    let p8 := fun hu => cl361 hu a1
    let p9 := fun hu => cl411 hu p8
    let p10 := fun hu => cl410 hu a0 a1
    let p11 := fun hu => cl365 hu p2
    let p12 := fun hu => cl392 hu
    let p13 := of_not_ne (fun hu => cl102 p11 p12 hu)
    let p14 := fun hu => cl364 p13 hu
    let p15 := of_not_ne (fun hu => cl106 hu p10 p14)
    let p16 := fun hu => cl368 p15 hu
    let p17 := fun hu => cl379 hu a1
    let p18 := of_not_ne (fun hu => cl118 p16 hu p17)
    let p19 := fun hu => cl279 hu p18
    let p20 := of_not_ne (fun hu => cl50 p9 p19 hu)
    let p21 := fun hu => cl274 p20 hu
    let p22 := of_not_ne (fun hu => cl94 hu p7 p21)
    let p23 := fun hu => cl356 p22 hu
    let p24 := fun hu => cl320 hu p15
    let p25 := fun hu => cl271 p20 hu
    let p26 := of_not_ne (fun hu => cl70 p24 hu p25)
    let p27 := fun hu => cl324 p26 hu
    let p28 := of_not_ne (fun hu => cl126 p23 p27 hu)
    let p29 := fun hu => cl340 hu p28
    let p30 := of_not_ne (fun hu => cl78 hu p6 p29)
    let p31 := fun hu => cl341 p30 hu
    let p32 := fun hu => cl409 hu a0 a1
    let p33 := fun hu => cl316 hu p28
    let p34 := of_not_ne (fun hu => cl66 p32 hu p33)
    let p35 := fun hu => cl318 p34 hu
    let p36 := fun hu => cl407 hu a1
    cl138 p31 p35 p36
  have cl413 : col 35 = 2 → False := fun a0 =>
    let p0 := fun hu => cl408 hu a0
    let p1 := fun hu => cl405 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl248 hu p2
    let p4 := fun hu => cl253 hu a0
    let p5 := of_not_ne (fun hu => cl38 p3 hu p4)
    let p6 := fun hu => cl174 hu p5
    let p7 := fun hu => cl246 p5 hu
    let p8 := fun hu => cl406 p2 hu p4
    let p9 := fun hu => cl393 hu
    let p10 := of_not_ne (fun hu => cl114 p8 p9 hu)
    let p11 := fun hu => cl352 hu p10
    let p12 := of_not_ne (fun hu => cl90 hu p7 p11)
    let p13 := fun hu => cl239 hu p12
    let p14 := of_not_ne (fun hu => cl412 hu a0)
    let p15 := fun hu => cl237 hu p14
    let p16 := of_not_ne (fun hu => cl34 p13 p15 hu)
    let p17 := fun hu => cl172 hu p16
    let p18 := of_not_ne (fun hu => cl10 hu p6 p17)
    let p19 := fun hu => cl176 p18 hu
    let p20 := fun hu => cl267 p14 hu
    let p21 := fun hu => cl382 hu a0
    let p22 := of_not_ne (fun hu => cl134 hu p20 p21)
    let p23 := fun hu => cl167 hu p22
    let p24 := fun hu => cl160 hu p16
    let p25 := of_not_ne (fun hu => cl6 p23 hu p24)
    let p26 := fun hu => cl165 p25 hu
    let p27 := fun hu => cl295 hu p10
    cl58 p19 p26 p27
  have cl414 : col 35 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl389 hu
    let p1 := fun hu => cl413 hu
    cl142 p0 a0 p1
  have cl415 : col 5 = 1 → False := fun a0 =>
    let p0 := fun hu => cl213 a0 hu
    cl414 p0
  have cl416 : col 9 = 1 → False := fun a0 =>
    let p0 := fun hu => cl252 a0 hu
    cl414 p0
  have cl417 : col 10 = 1 → False := fun a0 =>
    let p0 := fun hu => cl261 a0 hu
    cl414 p0
  have cl418 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl348 a0 hu
    cl414 p0
  have cl420 : col 29 = 1 → False := fun a0 =>
    let p0 := fun hu => cl378 a0 hu
    cl414 p0
  have cl421 : col 33 = 1 → False := fun a0 =>
    let p0 := fun hu => cl381 a0 hu
    cl414 p0
  have cl422 : col 5 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl415 hu
    let p1 := fun hu => cl396 hu
    cl22 a0 p0 p1
  have cl423 : col 6 = 0 → False := fun a0 =>
    let p0 := fun hu => cl203 hu a0
    cl422 p0
  have cl424 : col 21 = 0 → False := fun a0 =>
    let p0 := fun hu => cl206 hu a0
    cl422 p0
  have cl425 : col 6 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl397 hu
    cl26 p0 a0 p1
  have cl426 : col 21 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl424 hu
    let p1 := fun hu => cl390 hu
    cl86 p0 p1 a0
  have cl427 : col 0 = 1 → False := fun a0 =>
    let p0 := fun hu => cl150 a0 hu
    cl425 p0
  have cl428 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl216 hu a0
    cl425 p0
  have cl429 : col 10 = 2 → False := fun a0 =>
    let p0 := fun hu => cl259 a0 hu
    cl426 p0
  have cl430 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl292 a0 hu
    cl426 p0
  have cl431 : col 0 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl427 hu
    cl2 p0 p1 a0
  have cl432 : col 13 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl404 hu
    let p1 := fun hu => cl428 hu
    cl54 p0 p1 a0
  have cl433 : col 10 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl429 hu
    cl42 a0 p0 p1
  have cl434 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl154 hu a0
    cl431 p0
  have cl436 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl283 hu a0
    cl432 p0
  have cl437 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl161 a0 hu
    cl433 p0
  have cl438 : col 8 = 0 → False := fun a0 =>
    let p0 := fun hu => cl233 a0 hu
    cl433 p0
  have cl439 : col 12 = 0 → False := fun a0 =>
    let p0 := fun hu => cl254 hu a0
    cl433 p0
  have cl440 : col 23 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl391 hu
    let p1 := fun hu => cl434 hu
    cl94 a0 p0 p1
  have cl442 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl356 hu a0
    cl440 p0
  have cl443 : col 8 = 2 → col 18 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl442 hu
    let p1 := fun hu => cl437 hu
    let p2 := fun hu => cl160 hu a0
    let p3 := of_not_ne (fun hu => cl6 p1 hu p2)
    let p4 := fun hu => cl165 p3 hu
    let p5 := fun hu => cl430 hu
    let p6 := of_not_ne (fun hu => cl58 hu p4 p5)
    let p7 := fun hu => cl176 hu p6
    let p8 := fun hu => cl172 hu a0
    let p9 := of_not_ne (fun hu => cl10 p7 hu p8)
    let p10 := fun hu => cl180 p9 hu
    let p11 := fun hu => cl293 p6 hu
    let p12 := fun hu => cl393 hu
    let p13 := of_not_ne (fun hu => cl114 p11 p12 hu)
    let p14 := fun hu => cl376 p13 hu
    let p15 := of_not_ne (fun hu => cl138 hu p10 p14)
    let p16 := fun hu => cl341 hu p15
    let p17 := fun hu => cl436 hu
    let p18 := of_not_ne (fun hu => cl78 p16 hu p17)
    let p19 := fun hu => cl339 p18 hu
    let p20 := fun hu => cl317 hu p15
    let p21 := fun hu => cl331 hu p13
    let p22 := of_not_ne (fun hu => cl74 a1 hu p21)
    let p23 := fun hu => cl312 hu p22
    let p24 := of_not_ne (fun hu => cl66 p20 p23 hu)
    let p25 := fun hu => cl316 p24 hu
    cl126 p0 p19 p25
  have cl444 : col 16 = 2 → col 12 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl280 a1 hu
    let p3 := of_not_ne (fun hu => cl118 hu p1 p2)
    let p4 := fun hu => cl332 hu p3
    let p5 := fun hu => cl443 hu p4
    let p6 := of_not_ne (fun hu => cl34 p0 hu p5)
    let p7 := fun hu => cl240 p6 hu
    let p8 := fun hu => cl442 hu
    let p9 := fun hu => cl316 a0 hu
    let p10 := of_not_ne (fun hu => cl126 p8 hu p9)
    let p11 := fun hu => cl339 hu p10
    let p12 := fun hu => cl436 hu
    let p13 := of_not_ne (fun hu => cl78 hu p11 p12)
    let p14 := fun hu => cl242 hu p13
    let p15 := fun hu => cl416 hu
    let p16 := of_not_ne (fun hu => cl38 p14 p15 hu)
    let p17 := fun hu => cl247 p16 hu
    let p18 := of_not_ne (fun hu => cl90 hu p7 p17)
    let p19 := fun hu => cl188 hu p18
    let p20 := fun hu => cl324 hu p10
    let p21 := fun hu => cl271 a1 hu
    let p22 := of_not_ne (fun hu => cl70 hu p20 p21)
    let p23 := fun hu => cl227 hu p22
    let p24 := fun hu => cl226 hu a0
    let p25 := of_not_ne (fun hu => cl30 p23 hu p24)
    let p26 := fun hu => cl183 hu p25
    let p27 := of_not_ne (fun hu => cl14 p19 p26 hu)
    let p28 := fun hu => cl421 hu
    let p29 := fun hu => cl437 hu
    let p30 := fun hu => cl159 hu p6
    let p31 := of_not_ne (fun hu => cl6 p29 p30 hu)
    let p32 := fun hu => cl169 p31 hu
    let p33 := of_not_ne (fun hu => cl134 hu p28 p32)
    let p34 := fun hu => cl266 hu p33
    let p35 := fun hu => cl237 p6 hu
    let p36 := of_not_ne (fun hu => cl46 p34 p35 hu)
    cl187 p27 p36
  have cl446 : col 22 = 0 → col 12 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl188 hu a0
    let p1 := fun hu => cl420 hu
    let p2 := fun hu => cl280 a1 hu
    let p3 := of_not_ne (fun hu => cl118 hu p1 p2)
    let p4 := fun hu => cl332 hu p3
    let p5 := fun hu => cl350 a0 hu
    let p6 := fun hu => cl393 hu
    let p7 := of_not_ne (fun hu => cl114 p5 p6 hu)
    let p8 := fun hu => cl331 hu p7
    let p9 := of_not_ne (fun hu => cl74 p4 hu p8)
    let p10 := fun hu => cl312 hu p9
    let p11 := fun hu => cl444 hu a1
    let p12 := of_not_ne (fun hu => cl66 hu p10 p11)
    let p13 := fun hu => cl224 hu p12
    let p14 := fun hu => cl353 a0 hu
    let p15 := fun hu => cl336 p9 hu
    let p16 := of_not_ne (fun hu => cl122 p14 p15 hu)
    let p17 := fun hu => cl232 hu p16
    let p18 := of_not_ne (fun hu => cl30 p13 hu p17)
    let p19 := fun hu => cl183 hu p18
    let p20 := of_not_ne (fun hu => cl14 p0 p19 hu)
    let p21 := fun hu => cl421 hu
    let p22 := fun hu => cl437 hu
    let p23 := fun hu => cl239 hu a0
    let p24 := fun hu => cl443 hu p4
    let p25 := of_not_ne (fun hu => cl34 p23 hu p24)
    let p26 := fun hu => cl159 hu p25
    let p27 := of_not_ne (fun hu => cl6 p22 p26 hu)
    let p28 := fun hu => cl169 p27 hu
    let p29 := of_not_ne (fun hu => cl134 hu p21 p28)
    let p30 := fun hu => cl266 hu p29
    let p31 := fun hu => cl237 p25 hu
    let p32 := of_not_ne (fun hu => cl46 p30 p31 hu)
    cl187 p20 p32
  have cl447 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl393 hu
    let p1 := fun hu => cl446 hu a0
    let p2 := fun hu => cl438 hu
    let p3 := fun hu => cl420 hu
    let p4 := fun hu => cl280 a0 hu
    let p5 := of_not_ne (fun hu => cl118 hu p3 p4)
    let p6 := fun hu => cl332 hu p5
    let p7 := fun hu => cl443 hu p6
    let p8 := of_not_ne (fun hu => cl34 p2 hu p7)
    let p9 := fun hu => cl240 p8 hu
    let p10 := of_not_ne (fun hu => cl90 p1 p9 hu)
    let p11 := fun hu => cl352 p10 hu
    let p12 := of_not_ne (fun hu => cl114 hu p0 p11)
    let p13 := fun hu => cl374 p12 hu
    let p14 := fun hu => cl416 hu
    let p15 := fun hu => cl247 hu p10
    let p16 := of_not_ne (fun hu => cl38 hu p14 p15)
    let p17 := fun hu => cl242 p16 hu
    let p18 := fun hu => cl436 hu
    let p19 := of_not_ne (fun hu => cl78 p17 hu p18)
    let p20 := fun hu => cl342 p19 hu
    let p21 := fun hu => cl173 hu p16
    let p22 := fun hu => cl171 hu p8
    let p23 := of_not_ne (fun hu => cl10 p21 p22 hu)
    let p24 := fun hu => cl181 p23 hu
    cl138 p13 p20 p24
  have cl448 : col 12 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl447 hu
    cl50 p0 a0 p1
  have cl449 : col 17 = 1 → False := fun a0 =>
    let p0 := fun hu => cl270 hu a0
    cl448 p0
  have cl450 : col 7 = 0 → col 16 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl442 hu
    let p1 := fun hu => cl224 a0 hu
    let p2 := of_not_ne (fun hu => cl66 p1 hu a1)
    let p3 := fun hu => cl315 p2 hu
    let p4 := fun hu => cl227 a0 hu
    let p5 := fun hu => cl449 hu
    let p6 := of_not_ne (fun hu => cl70 p4 p5 hu)
    let p7 := fun hu => cl325 p6 hu
    cl126 p0 p3 p7
  have cl451 : col 3 = 1 → col 7 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl393 hu
    let p1 := fun hu => cl392 hu
    let p2 := fun hu => cl449 hu
    let p3 := fun hu => cl183 a0 hu
    let p4 := of_not_ne (fun hu => cl30 a1 p3 hu)
    let p5 := fun hu => cl229 p4 hu
    let p6 := of_not_ne (fun hu => cl70 hu p2 p5)
    let p7 := fun hu => cl320 p6 hu
    let p8 := fun hu => cl192 a0 hu
    let p9 := of_not_ne (fun hu => cl106 p7 p8 hu)
    let p10 := fun hu => cl364 hu p9
    let p11 := of_not_ne (fun hu => cl102 hu p1 p10)
    let p12 := fun hu => cl365 p11 hu
    let p13 := fun hu => cl405 hu
    let p14 := of_not_ne (fun hu => cl110 p12 hu p13)
    let p15 := fun hu => cl372 p14 hu
    let p16 := fun hu => cl232 p4 hu
    let p17 := of_not_ne (fun hu => cl122 hu p15 p16)
    let p18 := fun hu => cl353 hu p17
    let p19 := fun hu => cl189 a0 hu
    let p20 := of_not_ne (fun hu => cl90 p18 p19 hu)
    let p21 := fun hu => cl352 p20 hu
    let p22 := of_not_ne (fun hu => cl114 hu p0 p21)
    let p23 := fun hu => cl374 p22 hu
    let p24 := fun hu => cl416 hu
    let p25 := fun hu => cl247 hu p20
    let p26 := of_not_ne (fun hu => cl38 hu p24 p25)
    let p27 := fun hu => cl242 p26 hu
    let p28 := fun hu => cl436 hu
    let p29 := of_not_ne (fun hu => cl78 p27 hu p28)
    let p30 := fun hu => cl342 p29 hu
    let p31 := fun hu => cl173 hu p26
    let p32 := fun hu => cl438 hu
    let p33 := fun hu => cl326 hu p11
    let p34 := fun hu => cl443 hu p33
    let p35 := of_not_ne (fun hu => cl34 p32 hu p34)
    let p36 := fun hu => cl171 hu p35
    let p37 := of_not_ne (fun hu => cl10 p31 p36 hu)
    let p38 := fun hu => cl181 p37 hu
    cl138 p23 p30 p38
  have cl452 : col 22 = 2 → False := fun a0 =>
    let p0 := fun hu => cl393 hu
    let p1 := fun hu => cl352 a0 hu
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl374 p2 hu
    let p4 := fun hu => cl416 hu
    let p5 := fun hu => cl247 hu a0
    let p6 := of_not_ne (fun hu => cl38 hu p4 p5)
    let p7 := fun hu => cl242 p6 hu
    let p8 := fun hu => cl436 hu
    let p9 := of_not_ne (fun hu => cl78 p7 hu p8)
    let p10 := fun hu => cl342 p9 hu
    let p11 := fun hu => cl173 hu p6
    let p12 := fun hu => cl438 hu
    let p13 := fun hu => cl241 hu a0
    let p14 := of_not_ne (fun hu => cl34 p12 hu p13)
    let p15 := fun hu => cl171 hu p14
    let p16 := of_not_ne (fun hu => cl10 p11 p15 hu)
    let p17 := fun hu => cl181 p16 hu
    cl138 p3 p10 p17
  have cl453 : col 7 = 2 → col 3 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl184 hu a0
    let p2 := of_not_ne (fun hu => cl14 hu a1 p1)
    let p3 := fun hu => cl188 p2 hu
    let p4 := fun hu => cl452 hu
    let p5 := of_not_ne (fun hu => cl90 p3 hu p4)
    let p6 := fun hu => cl240 hu p5
    let p7 := of_not_ne (fun hu => cl34 p0 p6 hu)
    let p8 := fun hu => cl354 p5 hu
    let p9 := fun hu => cl232 a0 hu
    let p10 := of_not_ne (fun hu => cl122 hu p8 p9)
    let p11 := fun hu => cl335 hu p10
    cl443 p7 p11
  have cl454 : col 16 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl421 hu
    let p1 := fun hu => cl437 hu
    let p2 := fun hu => cl438 hu
    let p3 := fun hu => cl450 hu a0
    let p4 := fun hu => cl451 hu p3
    let p5 := fun hu => cl453 hu p4
    let p6 := of_not_ne (fun hu => cl30 p3 hu p5)
    let p7 := fun hu => cl225 p6 hu
    let p8 := of_not_ne (fun hu => cl66 hu p7 a0)
    let p9 := fun hu => cl311 p8 hu
    let p10 := fun hu => cl443 hu p9
    let p11 := of_not_ne (fun hu => cl34 p2 hu p10)
    let p12 := fun hu => cl159 hu p11
    let p13 := of_not_ne (fun hu => cl6 p1 p12 hu)
    let p14 := fun hu => cl169 p13 hu
    let p15 := of_not_ne (fun hu => cl134 hu p0 p14)
    let p16 := fun hu => cl266 hu p15
    let p17 := fun hu => cl237 p11 hu
    let p18 := fun hu => cl240 p11 hu
    let p19 := fun hu => cl452 hu
    let p20 := of_not_ne (fun hu => cl90 hu p18 p19)
    let p21 := fun hu => cl188 hu p20
    let p22 := of_not_ne (fun hu => cl14 p21 p4 hu)
    let p23 := fun hu => cl187 p22 hu
    cl46 p16 p17 p23
  have cl459 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl316 hu a0
    cl454 p0
  have cl460 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl319 hu a0
    cl454 p0
  have cl461 : col 31 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl442 hu
    let p1 := fun hu => cl459 hu
    cl126 p0 a0 p1
  have cl462 : col 19 = 1 → False := fun a0 =>
    let p0 := fun hu => cl339 a0 hu
    cl461 p0
  have cl463 : col 19 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl462 hu
    let p1 := fun hu => cl436 hu
    cl78 a0 p0 p1
  have cl464 : col 9 = 0 → False := fun a0 =>
    let p0 := fun hu => cl242 a0 hu
    cl463 p0
  have cl465 : col 34 = 0 → False := fun a0 =>
    let p0 := fun hu => cl341 hu a0
    cl463 p0
  have cl466 : col 9 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl464 hu
    let p1 := fun hu => cl416 hu
    cl38 p0 p1 a0
  have cl467 : col 34 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl465 hu
    let p1 := fun hu => cl460 hu
    cl138 p0 a0 p1
  have cl468 : col 2 = 2 → False := fun a0 =>
    let p0 := fun hu => cl175 a0 hu
    cl466 p0
  have cl469 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl180 a0 hu
    cl467 p0
  have cl470 : col 2 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl469 hu
    let p1 := fun hu => cl468 hu
    cl10 a0 p0 p1
  have cl471 : col 14 = 0 → False := fun a0 =>
    let p0 := fun hu => cl176 hu a0
    cl470 p0
  have cl472 : col 14 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl471 hu
    let p1 := fun hu => cl430 hu
    cl58 p0 a0 p1
  have cl473 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl165 a0 hu
    cl472 p0
  have cl474 : col 1 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl473 hu
    cl6 p0 p1 a0
  have cl475 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl160 hu a0
    cl474 p0
  have cl476 : col 33 = 2 → False := fun a0 =>
    let p0 := fun hu => cl169 hu a0
    cl474 p0
  have cl477 : col 8 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl475 hu
    cl34 p0 a0 p1
  have cl478 : col 33 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl421 hu
    let p1 := fun hu => cl476 hu
    cl134 a0 p0 p1
  have cl479 : col 11 = 1 → False := fun a0 =>
    let p0 := fun hu => cl237 hu a0
    cl477 p0
  have cl480 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl240 hu a0
    cl477 p0
  have cl481 : col 11 = 0 → False := fun a0 =>
    let p0 := fun hu => cl266 a0 hu
    cl478 p0
  have cl482 : col 22 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl480 hu
    let p1 := fun hu => cl452 hu
    cl90 a0 p0 p1
  have cl483 : col 11 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl481 hu
    let p1 := fun hu => cl479 hu
    cl46 p0 p1 a0
  have cl484 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl188 a0 hu
    cl482 p0
  have cl487 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl187 a0 hu
    cl483 p0
  have cl488 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl265 hu a0
    cl483 p0
  have cl490 : col 3 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl484 hu
    let p1 := fun hu => cl487 hu
    cl14 p0 a0 p1
  have cl491 : col 20 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl488 hu
    cl82 a0 p0 p1
  have cl493 : col 26 = 1 → False := fun a0 =>
    let p0 := fun hu => cl192 hu a0
    cl490 p0
  have cl495 : col 26 = 0 → False := fun a0 =>
    let p0 := fun hu => cl344 hu a0
    cl491 p0
  have cl496 : col 26 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl495 hu
    let p1 := fun hu => cl493 hu
    cl106 p0 p1 a0
  have cl497 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl227 hu a0
    let p1 := fun hu => cl451 hu p0
    cl490 p1
  have cl498 : col 17 = 2 → False := fun a0 =>
    let p0 := fun hu => cl322 a0 hu
    cl496 p0
  have cl501 : False := 
    let p0 := fun hu => cl497 hu
    let p1 := fun hu => cl449 hu
    let p2 := fun hu => cl498 hu
    cl70 p0 p1 p2
  exact cl501
