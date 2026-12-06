import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27438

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

end PEqualNP.Outside.L_lib_27438

open PEqualNP.Outside.L_lib_27438 in
theorem PEqualNP.Outside.L_lib_27438 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 17), (0, 21), (0, 28), (0, 31), (1, 8), (1, 14), (1, 25), (2, 4), (2, 12), (2, 30), (3, 9), (3, 26), (3, 36), (4, 8), (4, 16), (4, 30), (5, 19), (5, 23), (5, 28), (6, 19), (6, 27), (6, 31), (7, 9), (7, 10), (7, 36), (8, 11), (8, 13), (8, 14), (8, 23), (8, 30), (9, 35), (10, 24), (10, 34), (10, 35), (11, 18), (11, 20), (11, 21), (12, 17), (12, 25), (13, 22), (13, 27), (13, 31), (14, 17), (15, 19), (15, 28), (15, 31), (16, 25), (16, 30), (18, 19), (18, 27), (19, 26), (20, 23), (20, 32), (20, 33), (20, 36), (21, 22), (21, 27), (22, 23), (22, 28), (24, 29), (24, 32), (24, 36), (26, 34), (26, 35), (29, 32), (29, 33), (29, 34), (32, 33), (33, 34)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 4) (col0 30) (col0 n)
  have h : ∀ e ∈ [(0, 17), (0, 21), (0, 28), (0, 31), (1, 8), (1, 14), (1, 25), (2, 4), (2, 12), (2, 30), (3, 9), (3, 26), (3, 36), (4, 8), (4, 16), (4, 30), (5, 19), (5, 23), (5, 28), (6, 19), (6, 27), (6, 31), (7, 9), (7, 10), (7, 36), (8, 11), (8, 13), (8, 14), (8, 23), (8, 30), (9, 35), (10, 24), (10, 34), (10, 35), (11, 18), (11, 20), (11, 21), (12, 17), (12, 25), (13, 22), (13, 27), (13, 31), (14, 17), (15, 19), (15, 28), (15, 31), (16, 25), (16, 30), (18, 19), (18, 27), (19, 26), (20, 23), (20, 32), (20, 33), (20, 36), (21, 22), (21, 27), (22, 23), (22, 28), (24, 29), (24, 32), (24, 36), (26, 34), (26, 35), (29, 32), (29, 33), (29, 34), (32, 33), (33, 34)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 4) (col0 30) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 4 = 0 := perm_left (col0 4) (col0 30)
  have cv0 : col 30 = 1 := perm_right (col0 4) (col0 30) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have cl0 : col 4 ≠ 0 → False := fun h => h cu0
  have cl1 : col 30 ≠ 1 → False := fun h => h cv0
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
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl87 : col 21 = 0 → col 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl111 : col 27 = 0 → col 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl152 : col 0 = 2 → col 17 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl153 : col 0 = 0 → col 21 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl154 : col 0 = 1 → col 21 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl156 : col 0 = 0 → col 28 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl157 : col 0 = 1 → col 28 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl159 : col 0 = 0 → col 31 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl160 : col 0 = 1 → col 31 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl161 : col 0 = 2 → col 31 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl164 : col 1 = 2 → col 8 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl165 : col 1 = 0 → col 14 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl166 : col 1 = 1 → col 14 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl168 : col 1 = 0 → col 25 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl169 : col 1 = 1 → col 25 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl171 : col 2 = 0 → col 4 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl176 : col 2 = 2 → col 12 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl178 : col 2 = 1 → col 30 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl182 : col 3 = 2 → col 9 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl183 : col 3 = 0 → col 26 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl184 : col 3 = 1 → col 26 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl186 : col 3 = 0 → col 36 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl187 : col 3 = 1 → col 36 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl189 : col 4 = 0 → col 8 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl192 : col 4 = 0 → col 16 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl198 : col 5 = 0 → col 19 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl199 : col 5 = 1 → col 19 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl200 : col 5 = 2 → col 19 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl201 : col 5 = 0 → col 23 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl202 : col 5 = 1 → col 23 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl204 : col 5 = 0 → col 28 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl205 : col 5 = 1 → col 28 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl206 : col 5 = 2 → col 28 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl207 : col 6 = 0 → col 19 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl208 : col 6 = 1 → col 19 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl209 : col 6 = 2 → col 19 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl210 : col 6 = 0 → col 27 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl211 : col 6 = 1 → col 27 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl212 : col 6 = 2 → col 27 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl213 : col 6 = 0 → col 31 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl214 : col 6 = 1 → col 31 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl215 : col 6 = 2 → col 31 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl216 : col 7 = 0 → col 9 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl217 : col 7 = 1 → col 9 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl221 : col 7 = 2 → col 10 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl222 : col 7 = 0 → col 36 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl223 : col 7 = 1 → col 36 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl227 : col 8 = 2 → col 11 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl230 : col 8 = 2 → col 13 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl233 : col 8 = 2 → col 14 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl236 : col 8 = 2 → col 23 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl238 : col 8 = 1 → col 30 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl240 : col 9 = 0 → col 35 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl241 : col 9 = 1 → col 35 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl243 : col 10 = 0 → col 24 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl244 : col 10 = 1 → col 24 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl246 : col 10 = 0 → col 34 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl247 : col 10 = 1 → col 34 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl251 : col 10 = 2 → col 35 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl252 : col 11 = 0 → col 18 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl253 : col 11 = 1 → col 18 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl255 : col 11 = 0 → col 20 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl256 : col 11 = 1 → col 20 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl258 : col 11 = 0 → col 21 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl259 : col 11 = 1 → col 21 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl261 : col 12 = 0 → col 17 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl262 : col 12 = 1 → col 17 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl264 : col 12 = 0 → col 25 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl265 : col 12 = 1 → col 25 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl267 : col 13 = 0 → col 22 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl268 : col 13 = 1 → col 22 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl270 : col 13 = 0 → col 27 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl271 : col 13 = 1 → col 27 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl273 : col 13 = 0 → col 31 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl274 : col 13 = 1 → col 31 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl276 : col 14 = 0 → col 17 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl277 : col 14 = 1 → col 17 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl279 : col 15 = 0 → col 19 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl280 : col 15 = 1 → col 19 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl282 : col 15 = 0 → col 28 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl283 : col 15 = 1 → col 28 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl284 : col 15 = 2 → col 28 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl285 : col 15 = 0 → col 31 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl286 : col 15 = 1 → col 31 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl287 : col 15 = 2 → col 31 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl290 : col 16 = 2 → col 25 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl292 : col 16 = 1 → col 30 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl294 : col 18 = 0 → col 19 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl295 : col 18 = 1 → col 19 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl296 : col 18 = 2 → col 19 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl297 : col 18 = 0 → col 27 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl298 : col 18 = 1 → col 27 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl299 : col 18 = 2 → col 27 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl302 : col 19 = 2 → col 26 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl303 : col 20 = 0 → col 23 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl304 : col 20 = 1 → col 23 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl308 : col 20 = 2 → col 32 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl311 : col 20 = 2 → col 33 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl314 : col 20 = 2 → col 36 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl315 : col 21 = 0 → col 22 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl316 : col 21 = 1 → col 22 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl317 : col 21 = 2 → col 22 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl318 : col 21 = 0 → col 27 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl319 : col 21 = 1 → col 27 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl320 : col 21 = 2 → col 27 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl321 : col 22 = 0 → col 23 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl322 : col 22 = 1 → col 23 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl324 : col 22 = 0 → col 28 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl325 : col 22 = 1 → col 28 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl326 : col 22 = 2 → col 28 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl329 : col 24 = 2 → col 29 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl330 : col 24 = 0 → col 32 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl331 : col 24 = 1 → col 32 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl333 : col 24 = 0 → col 36 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl334 : col 24 = 1 → col 36 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl336 : col 26 = 0 → col 34 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl337 : col 26 = 1 → col 34 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl339 : col 26 = 0 → col 35 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl340 : col 26 = 1 → col 35 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl342 : col 29 = 0 → col 32 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl343 : col 29 = 1 → col 32 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl345 : col 29 = 0 → col 33 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl346 : col 29 = 1 → col 33 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl349 : col 29 = 1 → col 34 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl350 : col 29 = 2 → col 34 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl351 : col 32 = 0 → col 33 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl352 : col 32 = 1 → col 33 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl354 : col 33 = 0 → col 34 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl355 : col 33 = 1 → col 34 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl361 : col 2 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl171 a0 p0
  have cl362 : col 2 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl178 a0 p0
  have cl363 : col 2 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl361 hu
    let p1 := fun hu => cl362 hu
    cl10 p0 p1 a0
  have cl364 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl176 hu a0
    cl363 p0
  have cl365 : col 8 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl189 p0 a0
  have cl366 : col 16 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl192 p0 a0
  have cl367 : col 8 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl238 a0 p0
  have cl368 : col 8 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl365 hu
    let p1 := fun hu => cl367 hu
    cl34 p0 p1 a0
  have cl369 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl164 a0 hu
    cl368 p0
  have cl370 : col 11 = 2 → False := fun a0 =>
    let p0 := fun hu => cl227 hu a0
    cl368 p0
  have cl371 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl230 hu a0
    cl368 p0
  have cl372 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl233 hu a0
    cl368 p0
  have cl373 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl236 hu a0
    cl368 p0
  have cl374 : col 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl292 a0 p0
  have cl375 : col 16 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl366 hu
    let p1 := fun hu => cl374 hu
    cl66 p0 p1 a0
  have cl376 : col 25 = 2 → False := fun a0 =>
    let p0 := fun hu => cl290 hu a0
    cl375 p0
  have cl377 : col 27 = 0 → col 6 ≠ 2 → col 19 ≠ 0 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl210 hu a0
    let p1 := of_not_ne (fun hu => cl26 p0 hu a1)
    let p2 := fun hu => cl208 p1 hu
    let p3 := fun hu => cl297 hu a0
    let p4 := of_not_ne (fun hu => cl74 p3 a3 hu)
    let p5 := fun hu => cl296 p4 hu
    cl78 a2 p2 p5
  have cl378 : col 28 = 0 → col 15 ≠ 2 → col 19 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl282 hu a0
    let p1 := of_not_ne (fun hu => cl62 p0 hu a1)
    let p2 := fun hu => cl280 p1 hu
    let p3 := fun hu => cl204 hu a0
    let p4 := of_not_ne (fun hu => cl22 p3 a3 hu)
    let p5 := fun hu => cl200 p4 hu
    cl78 a2 p2 p5
  have cl379 : col 21 = 2 → col 27 ≠ 0 → col 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl317 a0 hu
    let p1 := of_not_ne (fun hu => cl90 hu a2 p0)
    let p2 := fun hu => cl267 hu p1
    let p3 := fun hu => cl320 a0 hu
    let p4 := of_not_ne (fun hu => cl110 a1 hu p3)
    let p5 := fun hu => cl271 hu p4
    let p6 := fun hu => cl371 hu
    cl54 p2 p5 p6
  have cl380 : col 31 = 2 → col 19 ≠ 0 → col 22 ≠ 1 → col 5 ≠ 1 → col 21 ≠ 1 → col 18 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl287 hu a0
    let p1 := fun hu => cl378 hu p0 a1 a3
    let p2 := fun hu => cl215 hu a0
    let p3 := fun hu => cl377 hu p2 a1 a5
    let p4 := fun hu => cl379 hu p3 a2
    let p5 := of_not_ne (fun hu => cl86 hu a4 p4)
    let p6 := fun hu => cl153 hu p5
    let p7 := fun hu => cl161 hu a0
    let p8 := of_not_ne (fun hu => cl2 p6 hu p7)
    let p9 := fun hu => cl157 p8 hu
    let p10 := fun hu => cl315 p5 hu
    let p11 := of_not_ne (fun hu => cl90 p10 a2 hu)
    let p12 := fun hu => cl326 p11 hu
    cl114 p1 p9 p12
  have cl381 : col 25 = 1 → col 17 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl169 hu a0
    let p1 := fun hu => cl369 hu
    let p2 := of_not_ne (fun hu => cl6 hu p0 p1)
    let p3 := fun hu => cl165 p2 hu
    let p4 := fun hu => cl372 hu
    let p5 := of_not_ne (fun hu => cl58 p3 hu p4)
    let p6 := fun hu => cl265 hu a0
    let p7 := fun hu => cl364 hu
    let p8 := of_not_ne (fun hu => cl50 hu p6 p7)
    let p9 := fun hu => cl261 p8 hu
    let p10 := of_not_ne (fun hu => cl70 p9 hu a1)
    cl277 p5 p10
  have cl382 : col 17 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl381 hu a0
    let p1 := fun hu => cl376 hu
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl168 hu p2
    let p4 := fun hu => cl369 hu
    let p5 := of_not_ne (fun hu => cl6 p3 hu p4)
    let p6 := fun hu => cl166 p5 hu
    let p7 := fun hu => cl372 hu
    let p8 := of_not_ne (fun hu => cl58 hu p6 p7)
    let p9 := fun hu => cl264 hu p2
    let p10 := fun hu => cl364 hu
    let p11 := of_not_ne (fun hu => cl50 p9 hu p10)
    let p12 := fun hu => cl262 p11 hu
    let p13 := of_not_ne (fun hu => cl70 hu p12 a0)
    cl276 p8 p13
  have cl385 : col 0 = 2 → False := fun a0 =>
    let p0 := fun hu => cl152 a0 hu
    cl382 p0
  have cl386 : col 27 ≠ 0 → col 31 ≠ 2 → col 19 ≠ 0 → col 22 ≠ 1 → col 5 ≠ 1 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl379 hu a0 a3
    let p1 := of_not_ne (fun hu => cl86 hu a5 p0)
    let p2 := fun hu => cl153 hu p1
    let p3 := fun hu => cl385 hu
    let p4 := of_not_ne (fun hu => cl2 p2 hu p3)
    let p5 := fun hu => cl160 p4 hu
    let p6 := of_not_ne (fun hu => cl126 hu p5 a1)
    let p7 := fun hu => cl213 hu p6
    let p8 := fun hu => cl157 p4 hu
    let p9 := fun hu => cl315 p1 hu
    let p10 := of_not_ne (fun hu => cl90 p9 a3 hu)
    let p11 := fun hu => cl326 p10 hu
    let p12 := of_not_ne (fun hu => cl114 hu p8 p11)
    let p13 := fun hu => cl204 hu p12
    let p14 := of_not_ne (fun hu => cl22 p13 a4 hu)
    let p15 := fun hu => cl200 p14 hu
    let p16 := of_not_ne (fun hu => cl78 a2 hu p15)
    let p17 := fun hu => cl208 hu p16
    let p18 := fun hu => cl273 hu p6
    let p19 := fun hu => cl371 hu
    let p20 := of_not_ne (fun hu => cl54 p18 hu p19)
    let p21 := fun hu => cl271 p20 hu
    let p22 := of_not_ne (fun hu => cl110 a0 p21 hu)
    let p23 := fun hu => cl212 hu p22
    cl26 p7 p17 p23
  have cl387 : col 19 ≠ 0 → col 18 ≠ 1 → col 22 ≠ 1 → col 5 ≠ 1 → col 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl380 hu a0 a2 a3 a4 a1
    let p1 := of_not_ne (fun hu => cl386 hu p0 a0 a2 a3 a4)
    let p2 := fun hu => cl318 hu p1
    let p3 := of_not_ne (fun hu => cl86 p2 a4 hu)
    let p4 := fun hu => cl317 p3 hu
    let p5 := of_not_ne (fun hu => cl90 hu a2 p4)
    let p6 := fun hu => cl324 p5 hu
    let p7 := fun hu => cl270 hu p1
    let p8 := fun hu => cl371 hu
    let p9 := of_not_ne (fun hu => cl54 p7 hu p8)
    let p10 := fun hu => cl274 p9 hu
    let p11 := of_not_ne (fun hu => cl126 hu p10 p0)
    let p12 := fun hu => cl159 hu p11
    let p13 := fun hu => cl385 hu
    let p14 := of_not_ne (fun hu => cl2 p12 hu p13)
    let p15 := fun hu => cl157 p14 hu
    let p16 := fun hu => cl285 hu p11
    let p17 := of_not_ne (fun hu => cl377 p1 hu a0 a1)
    let p18 := fun hu => cl209 p17 hu
    let p19 := of_not_ne (fun hu => cl78 a0 hu p18)
    let p20 := fun hu => cl280 hu p19
    let p21 := of_not_ne (fun hu => cl62 p16 p20 hu)
    let p22 := fun hu => cl284 p21 hu
    cl114 p6 p15 p22
  have cl389 : col 22 = 2 → col 28 ≠ 1 → col 21 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl326 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu a1 p0)
    let p2 := fun hu => cl156 hu p1
    let p3 := fun hu => cl317 hu a0
    let p4 := of_not_ne (fun hu => cl86 a2 hu p3)
    let p5 := fun hu => cl154 hu p4
    let p6 := fun hu => cl385 hu
    cl2 p2 p5 p6
  have cl390 : col 19 = 2 → col 20 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl304 a1 hu
    let p1 := fun hu => cl373 hu
    let p2 := of_not_ne (fun hu => cl94 hu p0 p1)
    let p3 := fun hu => cl321 hu p2
    let p4 := fun hu => cl201 hu p2
    let p5 := fun hu => cl200 hu a0
    let p6 := of_not_ne (fun hu => cl22 p4 hu p5)
    let p7 := fun hu => cl205 p6 hu
    let p8 := fun hu => cl256 hu a1
    let p9 := fun hu => cl370 hu
    let p10 := of_not_ne (fun hu => cl46 hu p8 p9)
    let p11 := fun hu => cl258 p10 hu
    let p12 := fun hu => cl389 hu p7 p11
    let p13 := of_not_ne (fun hu => cl90 p3 hu p12)
    let p14 := fun hu => cl268 hu p13
    let p15 := fun hu => cl371 hu
    let p16 := of_not_ne (fun hu => cl54 hu p14 p15)
    let p17 := fun hu => cl270 p16 hu
    let p18 := fun hu => cl252 p10 hu
    let p19 := fun hu => cl296 hu a0
    let p20 := of_not_ne (fun hu => cl74 p18 hu p19)
    let p21 := fun hu => cl298 p20 hu
    let p22 := fun hu => cl316 hu p13
    let p23 := of_not_ne (fun hu => cl86 p11 p22 hu)
    let p24 := fun hu => cl320 p23 hu
    cl110 p17 p21 p24
  have cl391 : col 22 = 1 → col 15 ≠ 0 → col 6 ≠ 0 → col 21 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl268 hu a0
    let p1 := fun hu => cl371 hu
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl273 p2 hu
    let p4 := fun hu => cl270 p2 hu
    let p5 := fun hu => cl316 hu a0
    let p6 := of_not_ne (fun hu => cl86 a3 p5 hu)
    let p7 := fun hu => cl320 p6 hu
    let p8 := of_not_ne (fun hu => cl110 p4 hu p7)
    let p9 := fun hu => cl211 hu p8
    let p10 := of_not_ne (fun hu => cl26 a2 p9 hu)
    let p11 := fun hu => cl215 p10 hu
    let p12 := of_not_ne (fun hu => cl126 p3 hu p11)
    let p13 := fun hu => cl160 hu p12
    let p14 := fun hu => cl385 hu
    let p15 := of_not_ne (fun hu => cl2 hu p13 p14)
    let p16 := fun hu => cl156 p15 hu
    let p17 := fun hu => cl325 a0 hu
    let p18 := fun hu => cl286 hu p12
    let p19 := of_not_ne (fun hu => cl62 a1 p18 hu)
    let p20 := fun hu => cl284 p19 hu
    cl114 p16 p17 p20
  have cl393 : col 19 = 0 → col 15 ≠ 1 → col 31 ≠ 0 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl279 hu a0
    let p1 := of_not_ne (fun hu => cl62 p0 a1 hu)
    let p2 := fun hu => cl287 p1 hu
    let p3 := of_not_ne (fun hu => cl126 a2 hu p2)
    let p4 := fun hu => cl274 hu p3
    let p5 := fun hu => cl371 hu
    let p6 := of_not_ne (fun hu => cl54 hu p4 p5)
    let p7 := fun hu => cl270 p6 hu
    let p8 := fun hu => cl207 hu a0
    let p9 := fun hu => cl214 hu p3
    let p10 := of_not_ne (fun hu => cl26 p8 p9 hu)
    let p11 := fun hu => cl212 p10 hu
    cl110 p7 a3 p11
  have cl394 : col 21 = 1 → col 22 ≠ 1 → col 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl154 hu a0
    let p1 := fun hu => cl385 hu
    let p2 := of_not_ne (fun hu => cl2 hu p0 p1)
    let p3 := fun hu => cl159 p2 hu
    let p4 := fun hu => cl319 a0 hu
    let p5 := fun hu => cl259 hu a0
    let p6 := fun hu => cl370 hu
    let p7 := of_not_ne (fun hu => cl46 hu p5 p6)
    let p8 := fun hu => cl252 p7 hu
    let p9 := fun hu => cl255 p7 hu
    let p10 := of_not_ne (fun hu => cl82 p9 hu a2)
    let p11 := fun hu => cl304 p10 hu
    let p12 := fun hu => cl373 hu
    let p13 := of_not_ne (fun hu => cl94 hu p11 p12)
    let p14 := fun hu => cl321 hu p13
    let p15 := of_not_ne (fun hu => cl90 p14 a1 hu)
    let p16 := fun hu => cl87 hu a0
    let p17 := of_not_ne (fun hu => cl389 p15 hu p16)
    let p18 := fun hu => cl283 hu p17
    let p19 := fun hu => cl393 hu p18 p3 p4
    let p20 := fun hu => cl390 hu p10
    let p21 := of_not_ne (fun hu => cl78 p19 hu p20)
    let p22 := fun hu => cl295 hu p21
    let p23 := of_not_ne (fun hu => cl74 p8 p22 hu)
    let p24 := fun hu => cl299 p23 hu
    let p25 := of_not_ne (fun hu => cl110 hu p4 p24)
    let p26 := fun hu => cl270 hu p25
    let p27 := fun hu => cl371 hu
    let p28 := of_not_ne (fun hu => cl54 p26 hu p27)
    let p29 := fun hu => cl274 p28 hu
    let p30 := of_not_ne (fun hu => cl377 p25 hu p19 p22)
    let p31 := fun hu => cl215 p30 hu
    cl126 p3 p29 p31
  have cl395 : col 28 = 1 → col 22 ≠ 1 → col 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl157 hu a0
    let p1 := fun hu => cl385 hu
    let p2 := of_not_ne (fun hu => cl2 hu p0 p1)
    let p3 := fun hu => cl153 p2 hu
    let p4 := fun hu => cl394 hu a1 a2
    let p5 := of_not_ne (fun hu => cl86 p3 p4 hu)
    let p6 := fun hu => cl317 p5 hu
    let p7 := of_not_ne (fun hu => cl90 hu a1 p6)
    let p8 := fun hu => cl321 p7 hu
    let p9 := fun hu => cl373 hu
    let p10 := of_not_ne (fun hu => cl94 p8 hu p9)
    let p11 := fun hu => cl304 hu p10
    let p12 := of_not_ne (fun hu => cl82 hu p11 a2)
    let p13 := fun hu => cl255 hu p12
    let p14 := fun hu => cl283 hu a0
    let p15 := fun hu => cl159 p2 hu
    let p16 := of_not_ne (fun hu => cl379 p5 hu a1)
    let p17 := fun hu => cl111 p16 hu
    let p18 := fun hu => cl393 hu p14 p15 p17
    let p19 := fun hu => cl205 hu a0
    let p20 := of_not_ne (fun hu => cl387 p18 hu a1 p19 p4)
    let p21 := fun hu => cl253 hu p20
    let p22 := fun hu => cl370 hu
    cl46 p13 p21 p22
  have cl396 : col 23 = 1 → col 19 ≠ 0 → col 22 ≠ 1 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl304 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu p0 a3)
    let p2 := fun hu => cl255 hu p1
    let p3 := fun hu => cl370 hu
    let p4 := of_not_ne (fun hu => cl46 p2 hu p3)
    let p5 := fun hu => cl202 hu a0
    let p6 := fun hu => cl394 hu a2 a3
    let p7 := of_not_ne (fun hu => cl387 a1 hu a2 p5 p6)
    cl253 p4 p7
  have cl397 : col 23 = 0 → col 22 ≠ 1 → col 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl303 hu a0
    let p1 := of_not_ne (fun hu => cl82 p0 hu a2)
    let p2 := fun hu => cl256 hu p1
    let p3 := fun hu => cl370 hu
    let p4 := of_not_ne (fun hu => cl46 hu p2 p3)
    let p5 := fun hu => cl321 hu a0
    let p6 := of_not_ne (fun hu => cl90 p5 a1 hu)
    let p7 := fun hu => cl395 hu a1 a2
    let p8 := of_not_ne (fun hu => cl389 p6 p7 hu)
    cl258 p4 p8
  have cl398 : col 22 ≠ 1 → col 20 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl395 hu a0 a1
    let p1 := fun hu => cl397 hu a0 a1
    let p2 := fun hu => cl373 hu
    let p3 := of_not_ne (fun hu => cl94 p1 hu p2)
    let p4 := of_not_ne (fun hu => cl396 p3 hu a0 a1)
    let p5 := fun hu => cl198 hu p4
    let p6 := fun hu => cl202 hu p3
    let p7 := of_not_ne (fun hu => cl22 p5 p6 hu)
    let p8 := fun hu => cl206 p7 hu
    let p9 := of_not_ne (fun hu => cl114 hu p0 p8)
    let p10 := fun hu => cl324 hu p9
    let p11 := of_not_ne (fun hu => cl90 p10 a0 hu)
    let p12 := of_not_ne (fun hu => cl389 p11 p0 hu)
    let p13 := fun hu => cl318 p12 hu
    let p14 := fun hu => cl294 hu p4
    let p15 := fun hu => cl304 hu p3
    let p16 := of_not_ne (fun hu => cl82 hu p15 a1)
    let p17 := fun hu => cl255 hu p16
    let p18 := fun hu => cl370 hu
    let p19 := of_not_ne (fun hu => cl46 p17 hu p18)
    let p20 := fun hu => cl253 p19 hu
    let p21 := of_not_ne (fun hu => cl74 p14 p20 hu)
    let p22 := fun hu => cl299 p21 hu
    let p23 := of_not_ne (fun hu => cl110 p13 hu p22)
    let p24 := fun hu => cl271 hu p23
    let p25 := fun hu => cl371 hu
    let p26 := of_not_ne (fun hu => cl54 hu p24 p25)
    let p27 := fun hu => cl273 p26 hu
    let p28 := fun hu => cl156 hu p9
    let p29 := fun hu => cl385 hu
    let p30 := of_not_ne (fun hu => cl2 p28 hu p29)
    let p31 := fun hu => cl160 p30 hu
    let p32 := fun hu => cl207 hu p4
    let p33 := fun hu => cl211 hu p23
    let p34 := of_not_ne (fun hu => cl26 p32 p33 hu)
    let p35 := fun hu => cl215 p34 hu
    cl126 p27 p31 p35
  have cl399 : col 19 = 0 → col 20 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl398 hu a1)
    let p1 := fun hu => cl279 hu a0
    let p2 := fun hu => cl207 hu a0
    let p3 := of_not_ne (fun hu => cl391 p0 p1 p2 hu)
    let p4 := fun hu => cl258 hu p3
    let p5 := fun hu => cl370 hu
    let p6 := of_not_ne (fun hu => cl46 p4 hu p5)
    let p7 := fun hu => cl322 p0 hu
    let p8 := fun hu => cl373 hu
    let p9 := of_not_ne (fun hu => cl94 hu p7 p8)
    let p10 := fun hu => cl303 hu p9
    let p11 := of_not_ne (fun hu => cl82 p10 hu a1)
    cl256 p6 p11
  have cl400 : col 20 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl398 hu a0)
    let p1 := fun hu => cl268 hu p0
    let p2 := fun hu => cl371 hu
    let p3 := of_not_ne (fun hu => cl54 hu p1 p2)
    let p4 := fun hu => cl273 p3 hu
    let p5 := fun hu => cl325 p0 hu
    let p6 := fun hu => cl322 p0 hu
    let p7 := fun hu => cl373 hu
    let p8 := of_not_ne (fun hu => cl94 hu p6 p7)
    let p9 := fun hu => cl201 hu p8
    let p10 := fun hu => cl399 hu a0
    let p11 := fun hu => cl303 hu p8
    let p12 := of_not_ne (fun hu => cl82 p11 hu a0)
    let p13 := fun hu => cl390 hu p12
    let p14 := of_not_ne (fun hu => cl78 p10 hu p13)
    let p15 := fun hu => cl199 hu p14
    let p16 := of_not_ne (fun hu => cl22 p9 p15 hu)
    let p17 := fun hu => cl206 p16 hu
    let p18 := of_not_ne (fun hu => cl114 hu p5 p17)
    let p19 := fun hu => cl156 hu p18
    let p20 := fun hu => cl385 hu
    let p21 := of_not_ne (fun hu => cl2 p19 hu p20)
    let p22 := fun hu => cl160 p21 hu
    let p23 := of_not_ne (fun hu => cl378 p18 hu p10 p15)
    let p24 := fun hu => cl287 p23 hu
    cl126 p4 p22 p24
  have cl403 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl308 hu a0
    cl400 p0
  have cl404 : col 33 = 2 → False := fun a0 =>
    let p0 := fun hu => cl311 hu a0
    cl400 p0
  have cl405 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl314 hu a0
    cl400 p0
  have cl406 : col 19 = 1 → col 15 ≠ 0 → col 22 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl325 a2 hu
    let p1 := fun hu => cl280 hu a0
    let p2 := of_not_ne (fun hu => cl62 a1 p1 hu)
    let p3 := fun hu => cl284 p2 hu
    let p4 := of_not_ne (fun hu => cl114 hu p0 p3)
    let p5 := fun hu => cl156 hu p4
    let p6 := fun hu => cl268 hu a2
    let p7 := fun hu => cl371 hu
    let p8 := of_not_ne (fun hu => cl54 hu p6 p7)
    let p9 := fun hu => cl273 p8 hu
    let p10 := fun hu => cl287 p2 hu
    let p11 := of_not_ne (fun hu => cl126 p9 hu p10)
    let p12 := fun hu => cl160 hu p11
    let p13 := fun hu => cl385 hu
    cl2 p5 p12 p13
  have cl407 : col 34 = 1 → col 10 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl247 hu a0
    let p1 := of_not_ne (fun hu => cl42 hu p0 a1)
    let p2 := fun hu => cl243 p1 hu
    let p3 := fun hu => cl355 hu a0
    let p4 := fun hu => cl404 hu
    let p5 := of_not_ne (fun hu => cl134 hu p3 p4)
    let p6 := fun hu => cl351 hu p5
    let p7 := fun hu => cl403 hu
    let p8 := of_not_ne (fun hu => cl130 p6 hu p7)
    let p9 := fun hu => cl331 hu p8
    let p10 := fun hu => cl345 hu p5
    let p11 := fun hu => cl349 hu a0
    let p12 := of_not_ne (fun hu => cl118 p10 p11 hu)
    let p13 := fun hu => cl329 hu p12
    cl98 p2 p9 p13
  have cl408 : col 33 = 0 → col 29 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl345 hu a0
    let p1 := of_not_ne (fun hu => cl118 p0 hu a1)
    let p2 := fun hu => cl351 hu a0
    let p3 := fun hu => cl403 hu
    let p4 := of_not_ne (fun hu => cl130 p2 hu p3)
    cl343 p1 p4
  have cl409 : col 29 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl408 hu a0
    let p1 := fun hu => cl404 hu
    let p2 := of_not_ne (fun hu => cl134 p0 hu p1)
    let p3 := fun hu => cl346 hu p2
    let p4 := of_not_ne (fun hu => cl118 hu p3 a0)
    let p5 := fun hu => cl352 hu p2
    let p6 := fun hu => cl403 hu
    let p7 := of_not_ne (fun hu => cl130 hu p5 p6)
    cl342 p4 p7
  have cl412 : col 24 = 2 → False := fun a0 =>
    let p0 := fun hu => cl329 a0 hu
    cl409 p0
  have cl413 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl350 hu a0
    cl409 p0
  have cl414 : col 26 = 0 → False := fun a0 =>
    let p0 := fun hu => cl336 a0 hu
    let p1 := fun hu => cl413 hu
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := fun hu => cl355 hu p2
    let p4 := fun hu => cl404 hu
    let p5 := of_not_ne (fun hu => cl134 hu p3 p4)
    let p6 := fun hu => cl351 hu p5
    let p7 := fun hu => cl403 hu
    let p8 := of_not_ne (fun hu => cl130 p6 hu p7)
    let p9 := fun hu => cl331 hu p8
    let p10 := fun hu => cl412 hu
    let p11 := of_not_ne (fun hu => cl98 hu p9 p10)
    let p12 := fun hu => cl333 p11 hu
    let p13 := fun hu => cl405 hu
    let p14 := of_not_ne (fun hu => cl146 p12 hu p13)
    let p15 := fun hu => cl223 hu p14
    let p16 := of_not_ne (fun hu => cl407 p2 hu)
    let p17 := fun hu => cl221 hu p16
    let p18 := of_not_ne (fun hu => cl30 hu p15 p17)
    let p19 := fun hu => cl216 p18 hu
    let p20 := fun hu => cl339 a0 hu
    let p21 := fun hu => cl251 p16 hu
    let p22 := of_not_ne (fun hu => cl142 p20 hu p21)
    let p23 := fun hu => cl241 hu p22
    let p24 := fun hu => cl183 hu a0
    let p25 := fun hu => cl187 hu p14
    let p26 := of_not_ne (fun hu => cl14 p24 p25 hu)
    let p27 := fun hu => cl182 p26 hu
    cl38 p19 p23 p27
  have cl415 : col 26 = 1 → False := fun a0 =>
    let p0 := fun hu => cl340 a0 hu
    let p1 := fun hu => cl337 a0 hu
    let p2 := fun hu => cl413 hu
    let p3 := of_not_ne (fun hu => cl138 hu p1 p2)
    let p4 := fun hu => cl246 hu p3
    let p5 := fun hu => cl354 hu p3
    let p6 := fun hu => cl404 hu
    let p7 := of_not_ne (fun hu => cl134 p5 hu p6)
    let p8 := fun hu => cl352 hu p7
    let p9 := fun hu => cl403 hu
    let p10 := of_not_ne (fun hu => cl130 hu p8 p9)
    let p11 := fun hu => cl330 hu p10
    let p12 := fun hu => cl412 hu
    let p13 := of_not_ne (fun hu => cl98 p11 hu p12)
    let p14 := fun hu => cl244 hu p13
    let p15 := of_not_ne (fun hu => cl42 p4 p14 hu)
    let p16 := fun hu => cl251 p15 hu
    let p17 := of_not_ne (fun hu => cl142 hu p0 p16)
    let p18 := fun hu => cl240 hu p17
    let p19 := fun hu => cl334 p13 hu
    let p20 := fun hu => cl405 hu
    let p21 := of_not_ne (fun hu => cl146 hu p19 p20)
    let p22 := fun hu => cl222 hu p21
    let p23 := fun hu => cl221 hu p15
    let p24 := of_not_ne (fun hu => cl30 p22 hu p23)
    let p25 := fun hu => cl217 p24 hu
    let p26 := fun hu => cl186 hu p21
    let p27 := fun hu => cl184 hu a0
    let p28 := of_not_ne (fun hu => cl14 p26 p27 hu)
    let p29 := fun hu => cl182 p28 hu
    cl38 p18 p25 p29
  have cl416 : col 26 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl414 hu
    let p1 := fun hu => cl415 hu
    cl106 p0 p1 a0
  have cl418 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl302 a0 hu
    cl416 p0
  have cl420 : col 19 = 1 → col 22 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl322 a1 hu
    let p1 := fun hu => cl373 hu
    let p2 := of_not_ne (fun hu => cl94 hu p0 p1)
    let p3 := fun hu => cl201 hu p2
    let p4 := fun hu => cl199 hu a0
    let p5 := of_not_ne (fun hu => cl22 p3 p4 hu)
    let p6 := of_not_ne (fun hu => cl406 a0 hu a1)
    let p7 := fun hu => cl282 p6 hu
    let p8 := fun hu => cl325 a1 hu
    let p9 := of_not_ne (fun hu => cl114 p7 p8 hu)
    cl206 p5 p9
  have cl421 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl420 hu a0
    let p1 := fun hu => cl418 hu
    let p2 := of_not_ne (fun hu => cl78 hu p0 p1)
    let p3 := fun hu => cl207 hu p2
    let p4 := fun hu => cl268 hu a0
    let p5 := fun hu => cl371 hu
    let p6 := of_not_ne (fun hu => cl54 hu p4 p5)
    let p7 := fun hu => cl273 p6 hu
    let p8 := fun hu => cl279 hu p2
    let p9 := of_not_ne (fun hu => cl391 a0 p8 p3 hu)
    let p10 := fun hu => cl153 hu p9
    let p11 := fun hu => cl385 hu
    let p12 := of_not_ne (fun hu => cl2 p10 hu p11)
    let p13 := fun hu => cl160 p12 hu
    let p14 := of_not_ne (fun hu => cl126 p7 p13 hu)
    let p15 := fun hu => cl215 hu p14
    let p16 := of_not_ne (fun hu => cl26 p3 hu p15)
    let p17 := fun hu => cl270 p6 hu
    let p18 := fun hu => cl294 hu p2
    let p19 := fun hu => cl258 hu p9
    let p20 := fun hu => cl370 hu
    let p21 := of_not_ne (fun hu => cl46 p19 hu p20)
    let p22 := fun hu => cl253 p21 hu
    let p23 := of_not_ne (fun hu => cl74 p18 p22 hu)
    let p24 := fun hu => cl299 p23 hu
    let p25 := of_not_ne (fun hu => cl110 p17 hu p24)
    cl211 p16 p25
  have cl422 : col 28 = 0 → col 28 ≠ 1 → col 19 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl324 hu a0
    let p1 := fun hu => cl421 hu
    let p2 := of_not_ne (fun hu => cl90 p0 p1 hu)
    let p3 := of_not_ne (fun hu => cl389 p2 a1 hu)
    let p4 := fun hu => cl318 p3 hu
    let p5 := fun hu => cl294 hu a2
    let p6 := fun hu => cl258 hu p3
    let p7 := fun hu => cl370 hu
    let p8 := of_not_ne (fun hu => cl46 p6 hu p7)
    let p9 := fun hu => cl253 p8 hu
    let p10 := of_not_ne (fun hu => cl74 p5 p9 hu)
    let p11 := fun hu => cl299 p10 hu
    let p12 := of_not_ne (fun hu => cl110 p4 hu p11)
    let p13 := fun hu => cl271 hu p12
    let p14 := fun hu => cl371 hu
    let p15 := of_not_ne (fun hu => cl54 hu p13 p14)
    let p16 := fun hu => cl273 p15 hu
    let p17 := fun hu => cl156 hu a0
    let p18 := fun hu => cl385 hu
    let p19 := of_not_ne (fun hu => cl2 p17 hu p18)
    let p20 := fun hu => cl160 p19 hu
    let p21 := fun hu => cl207 hu a2
    let p22 := fun hu => cl211 hu p12
    let p23 := of_not_ne (fun hu => cl26 p21 p22 hu)
    let p24 := fun hu => cl215 p23 hu
    cl126 p16 p20 p24
  have cl423 : col 28 = 2 → col 5 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl421 hu
    let p1 := fun hu => cl326 hu a0
    let p2 := of_not_ne (fun hu => cl90 hu p0 p1)
    let p3 := fun hu => cl321 p2 hu
    let p4 := fun hu => cl206 hu a0
    let p5 := of_not_ne (fun hu => cl22 a1 hu p4)
    let p6 := fun hu => cl202 p5 hu
    let p7 := fun hu => cl373 hu
    cl94 p3 p6 p7
  have cl424 : col 28 ≠ 1 → col 19 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl422 hu a0 a1
    let p1 := fun hu => cl198 hu a1
    let p2 := fun hu => cl423 hu p1
    cl114 p0 a0 p2
  have cl425 : col 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl424 hu a0)
    let p1 := fun hu => cl157 hu p0
    let p2 := fun hu => cl385 hu
    let p3 := of_not_ne (fun hu => cl2 hu p1 p2)
    let p4 := fun hu => cl153 p3 hu
    let p5 := fun hu => cl283 hu p0
    let p6 := fun hu => cl159 p3 hu
    let p7 := of_not_ne (fun hu => cl393 a0 p5 p6 hu)
    let p8 := fun hu => cl319 hu p7
    let p9 := fun hu => cl111 hu p7
    let p10 := fun hu => cl421 hu
    let p11 := fun hu => cl379 hu p9 p10
    cl86 p4 p8 p11
  have cl426 : col 19 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl418 hu
    cl78 p0 a0 p1
  have cl427 : col 5 = 1 → False := fun a0 =>
    let p0 := fun hu => cl199 a0 hu
    cl426 p0
  have cl428 : col 6 = 1 → False := fun a0 =>
    let p0 := fun hu => cl208 a0 hu
    cl426 p0
  have cl430 : col 18 = 1 → False := fun a0 =>
    let p0 := fun hu => cl295 a0 hu
    cl426 p0
  have cl431 : col 21 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl430 hu
    let p2 := fun hu => cl421 hu
    let p3 := fun hu => cl427 hu
    cl387 p0 p1 p2 p3 a0
  have cl434 : col 0 = 1 → False := fun a0 =>
    let p0 := fun hu => cl154 a0 hu
    cl431 p0
  have cl435 : col 11 = 1 → False := fun a0 =>
    let p0 := fun hu => cl259 a0 hu
    cl431 p0
  have cl436 : col 27 = 1 → False := fun a0 =>
    let p0 := fun hu => cl319 hu a0
    cl431 p0
  have cl437 : col 0 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl385 hu
    cl2 a0 p0 p1
  have cl438 : col 11 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl370 hu
    cl46 a0 p0 p1
  have cl440 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl159 hu a0
    cl437 p0
  have cl441 : col 18 = 0 → False := fun a0 =>
    let p0 := fun hu => cl252 hu a0
    cl438 p0
  have cl442 : col 18 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl430 hu
    cl74 p0 p1 a0
  have cl443 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl299 hu a0
    cl442 p0
  have cl444 : col 27 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl436 hu
    let p1 := fun hu => cl443 hu
    cl110 a0 p0 p1
  have cl445 : col 6 = 0 → False := fun a0 =>
    let p0 := fun hu => cl210 a0 hu
    cl444 p0
  have cl446 : col 13 = 0 → False := fun a0 =>
    let p0 := fun hu => cl270 a0 hu
    cl444 p0
  have cl447 : col 6 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl428 hu
    cl26 p0 p1 a0
  have cl448 : col 13 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl446 hu
    let p1 := fun hu => cl371 hu
    cl54 p0 a0 p1
  have cl449 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl215 hu a0
    cl447 p0
  have cl450 : col 31 = 1 → False := fun a0 =>
    let p0 := fun hu => cl274 hu a0
    cl448 p0
  have cl451 : False := 
    let p0 := fun hu => cl440 hu
    let p1 := fun hu => cl450 hu
    let p2 := fun hu => cl449 hu
    cl126 p0 p1 p2
  exact cl451
