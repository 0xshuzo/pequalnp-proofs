import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27471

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

end PEqualNP.Outside.L_lib_27471

open PEqualNP.Outside.L_lib_27471 in
theorem PEqualNP.Outside.L_lib_27471 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 7), (0, 25), (0, 31), (0, 33), (1, 2), (1, 16), (1, 24), (2, 13), (2, 15), (2, 35), (3, 8), (3, 19), (3, 26), (3, 31), (3, 33), (4, 10), (4, 18), (4, 32), (4, 34), (5, 6), (5, 11), (5, 22), (5, 28), (6, 20), (6, 30), (6, 34), (7, 8), (7, 10), (7, 36), (8, 25), (9, 10), (9, 25), (9, 33), (9, 36), (10, 37), (10, 38), (11, 14), (11, 24), (12, 24), (12, 37), (12, 38), (13, 24), (13, 38), (14, 22), (14, 27), (14, 32), (15, 16), (15, 17), (15, 18), (16, 21), (16, 23), (17, 20), (17, 29), (17, 35), (18, 23), (18, 29), (19, 25), (19, 36), (20, 22), (20, 26), (21, 24), (21, 30), (22, 29), (23, 30), (23, 34), (24, 27), (24, 28), (26, 34), (26, 35), (27, 37), (28, 30), (29, 32), (31, 36), (32, 37), (35, 38)] →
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
  let col : ℕ → Fin 3 := fun n => perm (col0 1) (col0 24) (col0 n)
  have h : ∀ e ∈ [(0, 7), (0, 25), (0, 31), (0, 33), (1, 2), (1, 16), (1, 24), (2, 13), (2, 15), (2, 35), (3, 8), (3, 19), (3, 26), (3, 31), (3, 33), (4, 10), (4, 18), (4, 32), (4, 34), (5, 6), (5, 11), (5, 22), (5, 28), (6, 20), (6, 30), (6, 34), (7, 8), (7, 10), (7, 36), (8, 25), (9, 10), (9, 25), (9, 33), (9, 36), (10, 37), (10, 38), (11, 14), (11, 24), (12, 24), (12, 37), (12, 38), (13, 24), (13, 38), (14, 22), (14, 27), (14, 32), (15, 16), (15, 17), (15, 18), (16, 21), (16, 23), (17, 20), (17, 29), (17, 35), (18, 23), (18, 29), (19, 25), (19, 36), (20, 22), (20, 26), (21, 24), (21, 30), (22, 29), (23, 30), (23, 34), (24, 27), (24, 28), (26, 34), (26, 35), (27, 37), (28, 30), (29, 32), (31, 36), (32, 37), (35, 38)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 1) (col0 24) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 1 = 0 := perm_left (col0 1) (col0 24)
  have cv0 : col 24 = 1 := perm_right (col0 1) (col0 24) h_uv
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
  have ⟨e66, h⟩ := peel h
  have ⟨e67, h⟩ := peel h
  have ⟨e68, h⟩ := peel h
  have ⟨e69, h⟩ := peel h
  have ⟨e70, h⟩ := peel h
  have ⟨e71, h⟩ := peel h
  have ⟨e72, h⟩ := peel h
  have ⟨e73, h⟩ := peel h
  have e74 := (peel h).1
  have cl0 : col 1 ≠ 0 → False := fun h => h cu0
  have cl1 : col 24 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl4 : col 0 = 0 → col 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl16 : col 3 = 0 → col 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl20 : col 4 = 0 → col 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl37 : col 8 = 1 → col 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl39 : col 9 = 0 → col 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl45 : col 10 = 1 → col 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl71 : col 17 = 0 → col 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl107 : col 26 = 0 → col 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl108 : col 26 = 0 → col 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl119 : col 29 = 0 → col 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl120 : col 29 = 0 → col 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl139 : col 34 = 0 → col 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl141 : col 34 = 1 → col 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 0 = 0 → col 7 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl159 : col 0 = 1 → col 7 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl160 : col 0 = 2 → col 7 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl161 : col 0 = 0 → col 25 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl162 : col 0 = 1 → col 25 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl163 : col 0 = 2 → col 25 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl164 : col 0 = 0 → col 31 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl165 : col 0 = 1 → col 31 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl166 : col 0 = 2 → col 31 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl167 : col 0 = 0 → col 33 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl168 : col 0 = 1 → col 33 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl169 : col 0 = 2 → col 33 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl170 : col 1 = 0 → col 2 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl173 : col 1 = 0 → col 16 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl181 : col 2 = 2 → col 13 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl183 : col 2 = 1 → col 15 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl184 : col 2 = 2 → col 15 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl186 : col 2 = 1 → col 35 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl187 : col 2 = 2 → col 35 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl188 : col 3 = 0 → col 8 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl189 : col 3 = 1 → col 8 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl190 : col 3 = 2 → col 8 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl191 : col 3 = 0 → col 19 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl192 : col 3 = 1 → col 19 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl193 : col 3 = 2 → col 19 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl194 : col 3 = 0 → col 26 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl195 : col 3 = 1 → col 26 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl196 : col 3 = 2 → col 26 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl197 : col 3 = 0 → col 31 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl198 : col 3 = 1 → col 31 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl199 : col 3 = 2 → col 31 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl200 : col 3 = 0 → col 33 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl201 : col 3 = 1 → col 33 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl202 : col 3 = 2 → col 33 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl203 : col 4 = 0 → col 10 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl204 : col 4 = 1 → col 10 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl205 : col 4 = 2 → col 10 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl206 : col 4 = 0 → col 18 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl207 : col 4 = 1 → col 18 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl208 : col 4 = 2 → col 18 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl209 : col 4 = 0 → col 32 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl210 : col 4 = 1 → col 32 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl211 : col 4 = 2 → col 32 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl212 : col 4 = 0 → col 34 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl213 : col 4 = 1 → col 34 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl214 : col 4 = 2 → col 34 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl215 : col 5 = 0 → col 6 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl216 : col 5 = 1 → col 6 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl217 : col 5 = 2 → col 6 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl218 : col 5 = 0 → col 11 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl220 : col 5 = 2 → col 11 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl221 : col 5 = 0 → col 22 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl222 : col 5 = 1 → col 22 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl223 : col 5 = 2 → col 22 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl224 : col 5 = 0 → col 28 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl226 : col 5 = 2 → col 28 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl227 : col 6 = 0 → col 20 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl228 : col 6 = 1 → col 20 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl229 : col 6 = 2 → col 20 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl231 : col 6 = 1 → col 30 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl232 : col 6 = 2 → col 30 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl233 : col 6 = 0 → col 34 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl234 : col 6 = 1 → col 34 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl235 : col 6 = 2 → col 34 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl236 : col 7 = 0 → col 8 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl237 : col 7 = 1 → col 8 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl238 : col 7 = 2 → col 8 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl239 : col 7 = 0 → col 10 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl240 : col 7 = 1 → col 10 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl241 : col 7 = 2 → col 10 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl242 : col 7 = 0 → col 36 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl243 : col 7 = 1 → col 36 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl244 : col 7 = 2 → col 36 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl245 : col 8 = 0 → col 25 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl246 : col 8 = 1 → col 25 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl247 : col 8 = 2 → col 25 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl248 : col 9 = 0 → col 10 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl249 : col 9 = 1 → col 10 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl250 : col 9 = 2 → col 10 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl251 : col 9 = 0 → col 25 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl252 : col 9 = 1 → col 25 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl253 : col 9 = 2 → col 25 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl254 : col 9 = 0 → col 33 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl255 : col 9 = 1 → col 33 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl256 : col 9 = 2 → col 33 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl257 : col 9 = 0 → col 36 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl258 : col 9 = 1 → col 36 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl259 : col 9 = 2 → col 36 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl260 : col 10 = 0 → col 37 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl261 : col 10 = 1 → col 37 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl262 : col 10 = 2 → col 37 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl264 : col 10 = 1 → col 38 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl265 : col 10 = 2 → col 38 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl266 : col 11 = 0 → col 14 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl268 : col 11 = 2 → col 14 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl270 : col 11 = 1 → col 24 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl273 : col 12 = 1 → col 24 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl275 : col 12 = 0 → col 37 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl277 : col 12 = 2 → col 37 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl278 : col 12 = 0 → col 38 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl280 : col 12 = 2 → col 38 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl282 : col 13 = 1 → col 24 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl284 : col 13 = 0 → col 38 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl287 : col 14 = 0 → col 22 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl288 : col 14 = 1 → col 22 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl289 : col 14 = 2 → col 22 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl290 : col 14 = 0 → col 27 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl292 : col 14 = 2 → col 27 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl293 : col 14 = 0 → col 32 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl294 : col 14 = 1 → col 32 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl295 : col 14 = 2 → col 32 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl297 : col 15 = 1 → col 16 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl298 : col 15 = 2 → col 16 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl299 : col 15 = 0 → col 17 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl300 : col 15 = 1 → col 17 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl301 : col 15 = 2 → col 17 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl302 : col 15 = 0 → col 18 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl303 : col 15 = 1 → col 18 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl304 : col 15 = 2 → col 18 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl307 : col 16 = 2 → col 21 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl309 : col 16 = 1 → col 23 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl310 : col 16 = 2 → col 23 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl311 : col 17 = 0 → col 20 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl312 : col 17 = 1 → col 20 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl313 : col 17 = 2 → col 20 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl314 : col 17 = 0 → col 29 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl315 : col 17 = 1 → col 29 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl316 : col 17 = 2 → col 29 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl317 : col 17 = 0 → col 35 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl318 : col 17 = 1 → col 35 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl319 : col 17 = 2 → col 35 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl320 : col 18 = 0 → col 23 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl321 : col 18 = 1 → col 23 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl322 : col 18 = 2 → col 23 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl323 : col 18 = 0 → col 29 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl324 : col 18 = 1 → col 29 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl325 : col 18 = 2 → col 29 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl326 : col 19 = 0 → col 25 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl327 : col 19 = 1 → col 25 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl328 : col 19 = 2 → col 25 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl329 : col 19 = 0 → col 36 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl330 : col 19 = 1 → col 36 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl331 : col 19 = 2 → col 36 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl332 : col 20 = 0 → col 22 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl333 : col 20 = 1 → col 22 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl334 : col 20 = 2 → col 22 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl335 : col 20 = 0 → col 26 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl336 : col 20 = 1 → col 26 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl337 : col 20 = 2 → col 26 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl339 : col 21 = 1 → col 24 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl341 : col 21 = 0 → col 30 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl344 : col 22 = 0 → col 29 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl345 : col 22 = 1 → col 29 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl346 : col 22 = 2 → col 29 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl347 : col 23 = 0 → col 30 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl348 : col 23 = 1 → col 30 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl349 : col 23 = 2 → col 30 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl350 : col 23 = 0 → col 34 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl351 : col 23 = 1 → col 34 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl352 : col 23 = 2 → col 34 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl354 : col 24 = 1 → col 27 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl357 : col 24 = 1 → col 28 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl359 : col 26 = 0 → col 34 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl360 : col 26 = 1 → col 34 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl361 : col 26 = 2 → col 34 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl362 : col 26 = 0 → col 35 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl363 : col 26 = 1 → col 35 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl364 : col 26 = 2 → col 35 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl365 : col 27 = 0 → col 37 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl367 : col 27 = 2 → col 37 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl368 : col 28 = 0 → col 30 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl370 : col 28 = 2 → col 30 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl371 : col 29 = 0 → col 32 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl372 : col 29 = 1 → col 32 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl373 : col 29 = 2 → col 32 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl374 : col 31 = 0 → col 36 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl375 : col 31 = 1 → col 36 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl376 : col 31 = 2 → col 36 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl377 : col 32 = 0 → col 37 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl378 : col 32 = 1 → col 37 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl379 : col 32 = 2 → col 37 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl380 : col 35 = 0 → col 38 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl381 : col 35 = 1 → col 38 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl382 : col 35 = 2 → col 38 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl387 : col 2 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl170 p0 a0
  have cl388 : col 16 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl173 p0 a0
  have cl389 : col 11 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl270 a0 p0
  have cl390 : col 12 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl273 a0 p0
  have cl391 : col 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl282 a0 p0
  have cl392 : col 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl339 a0 p0
  have cl393 : col 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl354 p0 a0
  have cl394 : col 28 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl357 p0 a0
  have cl395 : col 33 = 2 → col 3 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl202 hu a0
    let p1 := of_not_ne (fun hu => cl14 a1 hu p0)
    let p2 := fun hu => cl198 p1 hu
    let p3 := fun hu => cl376 hu a2
    let p4 := of_not_ne (fun hu => cl126 hu p2 p3)
    let p5 := fun hu => cl164 hu p4
    let p6 := fun hu => cl169 hu a0
    let p7 := of_not_ne (fun hu => cl2 p5 hu p6)
    let p8 := fun hu => cl159 p7 hu
    let p9 := fun hu => cl244 hu a2
    let p10 := of_not_ne (fun hu => cl30 hu p8 p9)
    let p11 := fun hu => cl236 p10 hu
    let p12 := fun hu => cl189 p1 hu
    let p13 := fun hu => cl192 p1 hu
    let p14 := fun hu => cl331 hu a2
    let p15 := of_not_ne (fun hu => cl78 hu p13 p14)
    let p16 := fun hu => cl326 p15 hu
    let p17 := fun hu => cl162 p7 hu
    let p18 := of_not_ne (fun hu => cl102 p16 p17 hu)
    let p19 := fun hu => cl247 hu p18
    cl34 p11 p12 p19
  have cl396 : col 0 = 1 → col 33 ≠ 2 → col 36 = 2 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl168 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu p0 a1)
    let p2 := fun hu => cl254 hu p1
    let p3 := fun hu => cl259 hu a2
    let p4 := of_not_ne (fun hu => cl38 p2 hu p3)
    let p5 := fun hu => cl159 a0 hu
    let p6 := fun hu => cl244 hu a2
    let p7 := of_not_ne (fun hu => cl30 hu p5 p6)
    let p8 := fun hu => cl239 p7 hu
    let p9 := of_not_ne (fun hu => cl42 p8 hu a3)
    cl249 p4 p9
  have cl397 : col 7 = 0 → col 25 ≠ 2 → col 33 ≠ 2 → col 3 ≠ 0 → col 9 ≠ 2 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl239 a0 hu
    let p1 := of_not_ne (fun hu => cl42 p0 hu a5)
    let p2 := fun hu => cl249 hu p1
    let p3 := of_not_ne (fun hu => cl38 hu p2 a4)
    let p4 := fun hu => cl254 p3 hu
    let p5 := of_not_ne (fun hu => cl134 p4 hu a2)
    let p6 := fun hu => cl201 hu p5
    let p7 := of_not_ne (fun hu => cl14 a3 p6 hu)
    let p8 := fun hu => cl236 a0 hu
    let p9 := fun hu => cl251 p3 hu
    let p10 := of_not_ne (fun hu => cl102 p9 hu a1)
    let p11 := fun hu => cl246 hu p10
    let p12 := of_not_ne (fun hu => cl34 p8 p11 hu)
    cl190 p7 p12
  have cl398 : col 25 ≠ 2 → col 3 ≠ 0 → col 36 = 2 → col 10 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl395 hu a1 a2
    let p1 := fun hu => cl259 hu a2
    let p2 := fun hu => cl397 hu a0 p0 a1 p1 a3
    let p3 := fun hu => cl244 hu a2
    let p4 := of_not_ne (fun hu => cl30 p2 hu p3)
    let p5 := fun hu => cl240 p4 hu
    let p6 := of_not_ne (fun hu => cl42 hu p5 a3)
    let p7 := fun hu => cl248 hu p6
    let p8 := of_not_ne (fun hu => cl38 p7 hu p1)
    let p9 := fun hu => cl252 p8 hu
    let p10 := of_not_ne (fun hu => cl102 hu p9 a0)
    let p11 := fun hu => cl326 hu p10
    let p12 := fun hu => cl331 hu a2
    let p13 := of_not_ne (fun hu => cl78 p11 hu p12)
    let p14 := fun hu => cl192 hu p13
    let p15 := fun hu => cl245 hu p10
    let p16 := fun hu => cl237 p4 hu
    let p17 := of_not_ne (fun hu => cl34 p15 p16 hu)
    let p18 := fun hu => cl190 hu p17
    cl14 a1 p14 p18
  have cl399 : col 3 ≠ 0 → col 36 = 2 → col 10 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl395 hu a0 a1
    let p1 := fun hu => cl396 hu p0 a1 a2
    let p2 := of_not_ne (fun hu => cl398 hu a0 a1 a2)
    let p3 := fun hu => cl163 hu p2
    let p4 := of_not_ne (fun hu => cl2 hu p1 p3)
    let p5 := fun hu => cl167 p4 hu
    let p6 := of_not_ne (fun hu => cl134 p5 hu p0)
    let p7 := fun hu => cl255 hu p6
    let p8 := fun hu => cl259 hu a1
    let p9 := of_not_ne (fun hu => cl38 hu p7 p8)
    let p10 := fun hu => cl158 p4 hu
    let p11 := fun hu => cl244 hu a1
    let p12 := of_not_ne (fun hu => cl30 p10 hu p11)
    let p13 := fun hu => cl240 p12 hu
    let p14 := of_not_ne (fun hu => cl42 hu p13 a2)
    cl248 p9 p14
  have cl400 : col 9 = 0 → col 36 = 2 → col 10 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl248 a0 hu
    let p1 := of_not_ne (fun hu => cl42 p0 hu a2)
    let p2 := fun hu => cl240 hu p1
    let p3 := fun hu => cl244 hu a1
    let p4 := of_not_ne (fun hu => cl30 hu p2 p3)
    let p5 := fun hu => cl158 hu p4
    let p6 := of_not_ne (fun hu => cl399 hu a1 a2)
    let p7 := fun hu => cl197 p6 hu
    let p8 := fun hu => cl376 hu a1
    let p9 := of_not_ne (fun hu => cl126 p7 hu p8)
    let p10 := fun hu => cl165 hu p9
    let p11 := of_not_ne (fun hu => cl2 p5 p10 hu)
    let p12 := fun hu => cl251 a0 hu
    let p13 := fun hu => cl191 p6 hu
    let p14 := fun hu => cl331 hu a1
    let p15 := of_not_ne (fun hu => cl78 p13 hu p14)
    let p16 := fun hu => cl327 p15 hu
    let p17 := of_not_ne (fun hu => cl102 p12 p16 hu)
    cl163 p11 p17
  have cl401 : col 36 = 2 → col 10 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl399 hu a0 a1)
    let p1 := fun hu => cl188 p0 hu
    let p2 := fun hu => cl400 hu a0 a1
    let p3 := fun hu => cl259 hu a0
    let p4 := of_not_ne (fun hu => cl38 p2 hu p3)
    let p5 := fun hu => cl249 p4 hu
    let p6 := of_not_ne (fun hu => cl42 hu p5 a1)
    let p7 := fun hu => cl239 hu p6
    let p8 := fun hu => cl244 hu a0
    let p9 := of_not_ne (fun hu => cl30 p7 hu p8)
    let p10 := fun hu => cl237 p9 hu
    let p11 := of_not_ne (fun hu => cl34 p1 p10 hu)
    let p12 := fun hu => cl197 p0 hu
    let p13 := fun hu => cl376 hu a0
    let p14 := of_not_ne (fun hu => cl126 p12 hu p13)
    let p15 := fun hu => cl165 hu p14
    let p16 := fun hu => cl200 p0 hu
    let p17 := fun hu => cl255 p4 hu
    let p18 := of_not_ne (fun hu => cl134 p16 p17 hu)
    let p19 := fun hu => cl169 hu p18
    let p20 := of_not_ne (fun hu => cl2 hu p15 p19)
    let p21 := fun hu => cl161 p20 hu
    let p22 := fun hu => cl252 p4 hu
    let p23 := of_not_ne (fun hu => cl102 p21 p22 hu)
    cl247 p11 p23
  have cl402 : col 9 = 1 → col 0 = 0 → col 19 ≠ 0 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl161 a1 hu
    let p1 := fun hu => cl252 a0 hu
    let p2 := of_not_ne (fun hu => cl102 p0 p1 hu)
    let p3 := fun hu => cl247 hu p2
    let p4 := of_not_ne (fun hu => cl34 hu a3 p3)
    let p5 := fun hu => cl188 hu p4
    let p6 := fun hu => cl328 hu p2
    let p7 := of_not_ne (fun hu => cl78 a2 hu p6)
    let p8 := fun hu => cl192 hu p7
    let p9 := fun hu => cl167 a1 hu
    let p10 := fun hu => cl255 a0 hu
    let p11 := of_not_ne (fun hu => cl134 p9 p10 hu)
    let p12 := fun hu => cl202 hu p11
    cl14 p5 p8 p12
  have cl403 : col 30 = 2 → col 29 ≠ 0 → col 6 ≠ 0 → col 20 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl232 hu a0
    let p1 := of_not_ne (fun hu => cl26 a2 hu p0)
    let p2 := fun hu => cl228 p1 hu
    let p3 := of_not_ne (fun hu => cl82 hu p2 a3)
    let p4 := fun hu => cl332 p3 hu
    let p5 := fun hu => cl394 hu
    let p6 := fun hu => cl370 hu a0
    let p7 := of_not_ne (fun hu => cl114 hu p5 p6)
    let p8 := fun hu => cl224 hu p7
    let p9 := fun hu => cl216 hu p1
    let p10 := of_not_ne (fun hu => cl22 p8 p9 hu)
    let p11 := fun hu => cl223 p10 hu
    let p12 := of_not_ne (fun hu => cl90 p4 hu p11)
    let p13 := fun hu => cl345 p12 hu
    let p14 := fun hu => cl311 hu p3
    let p15 := of_not_ne (fun hu => cl70 p14 a4 hu)
    let p16 := fun hu => cl316 p15 hu
    cl118 a1 p13 p16
  have cl404 : col 23 = 2 → col 18 ≠ 1 → col 15 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl322 hu a0
    let p1 := of_not_ne (fun hu => cl74 hu a1 p0)
    let p2 := fun hu => cl302 hu p1
    let p3 := fun hu => cl388 hu
    let p4 := fun hu => cl310 hu a0
    let p5 := of_not_ne (fun hu => cl66 p3 hu p4)
    let p6 := fun hu => cl297 hu p5
    cl62 p2 p6 a2
  have cl405 : col 23 = 1 → col 30 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl348 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu p0 a1)
    let p2 := fun hu => cl341 hu p1
    let p3 := fun hu => cl392 hu
    let p4 := fun hu => cl388 hu
    let p5 := fun hu => cl309 hu a0
    let p6 := of_not_ne (fun hu => cl66 p4 p5 hu)
    let p7 := fun hu => cl307 p6 hu
    cl86 p2 p3 p7
  have cl406 : col 29 ≠ 0 → col 34 = 0 → col 20 ≠ 2 → col 15 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl350 hu a1
    let p2 := fun hu => cl233 hu a1
    let p3 := fun hu => cl403 hu a0 p2 a2 a4
    let p4 := fun hu => cl405 hu p3
    let p5 := of_not_ne (fun hu => cl94 p1 p4 hu)
    let p6 := fun hu => cl310 hu p5
    let p7 := of_not_ne (fun hu => cl66 p0 hu p6)
    let p8 := fun hu => cl297 hu p7
    let p9 := of_not_ne (fun hu => cl62 hu p8 a3)
    let p10 := fun hu => cl299 p9 hu
    let p11 := of_not_ne (fun hu => cl404 p5 hu a3)
    let p12 := fun hu => cl324 p11 hu
    let p13 := of_not_ne (fun hu => cl118 a0 p12 hu)
    let p14 := fun hu => cl316 hu p13
    cl70 p10 a4 p14
  have cl407 : col 34 = 0 → col 20 ≠ 2 → col 15 ≠ 2 → col 17 ≠ 1 → col 4 ≠ 0 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl389 hu
    let p2 := fun hu => cl393 hu
    let p3 := fun hu => cl367 hu a5
    let p4 := of_not_ne (fun hu => cl110 hu p2 p3)
    let p5 := fun hu => cl290 hu p4
    let p6 := of_not_ne (fun hu => cl406 hu a0 a1 a2 a3)
    let p7 := fun hu => cl371 p6 hu
    let p8 := fun hu => cl379 hu a5
    let p9 := of_not_ne (fun hu => cl130 p7 hu p8)
    let p10 := fun hu => cl294 hu p9
    let p11 := of_not_ne (fun hu => cl58 p5 p10 hu)
    let p12 := fun hu => cl268 hu p11
    let p13 := of_not_ne (fun hu => cl46 hu p1 p12)
    let p14 := fun hu => cl218 hu p13
    let p15 := fun hu => cl344 hu p6
    let p16 := fun hu => cl289 p11 hu
    let p17 := of_not_ne (fun hu => cl90 p15 hu p16)
    let p18 := fun hu => cl222 hu p17
    let p19 := of_not_ne (fun hu => cl22 p14 p18 hu)
    let p20 := fun hu => cl226 p19 hu
    let p21 := of_not_ne (fun hu => cl114 hu p0 p20)
    let p22 := fun hu => cl368 p21 hu
    let p23 := fun hu => cl233 hu a0
    let p24 := fun hu => cl217 p19 hu
    let p25 := of_not_ne (fun hu => cl26 p23 hu p24)
    let p26 := fun hu => cl231 p25 hu
    let p27 := fun hu => cl350 hu a0
    let p28 := fun hu => cl323 hu p6
    let p29 := fun hu => cl210 hu p9
    let p30 := of_not_ne (fun hu => cl18 a4 p29 hu)
    let p31 := fun hu => cl208 p30 hu
    let p32 := of_not_ne (fun hu => cl74 p28 hu p31)
    let p33 := fun hu => cl321 p32 hu
    let p34 := of_not_ne (fun hu => cl94 p27 p33 hu)
    let p35 := fun hu => cl349 p34 hu
    cl122 p22 p26 p35
  have cl408 : col 29 = 0 → col 6 ≠ 1 → col 20 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl344 hu a0
    let p1 := fun hu => cl393 hu
    let p2 := fun hu => cl367 hu a3
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl290 hu p3
    let p5 := fun hu => cl371 a0 hu
    let p6 := fun hu => cl379 hu a3
    let p7 := of_not_ne (fun hu => cl130 p5 hu p6)
    let p8 := fun hu => cl294 hu p7
    let p9 := of_not_ne (fun hu => cl58 p4 p8 hu)
    let p10 := fun hu => cl289 p9 hu
    let p11 := of_not_ne (fun hu => cl90 p0 hu p10)
    let p12 := fun hu => cl333 hu p11
    let p13 := of_not_ne (fun hu => cl82 hu p12 a2)
    let p14 := fun hu => cl227 hu p13
    let p15 := fun hu => cl389 hu
    let p16 := fun hu => cl268 hu p9
    let p17 := of_not_ne (fun hu => cl46 hu p15 p16)
    let p18 := fun hu => cl218 hu p17
    let p19 := fun hu => cl222 hu p11
    let p20 := of_not_ne (fun hu => cl22 p18 p19 hu)
    let p21 := fun hu => cl217 p20 hu
    cl26 p14 a1 p21
  have cl409 : col 18 ≠ 1 → col 18 ≠ 2 → col 23 ≠ 1 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl74 hu a0 a1)
    let p1 := fun hu => cl320 p0 hu
    let p2 := fun hu => cl404 hu a0 a3
    cl94 p1 a2 p2
  have cl410 : col 35 = 1 → col 26 ≠ 0 → col 4 ≠ 0 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl363 hu a0
    let p1 := of_not_ne (fun hu => cl106 a1 p0 hu)
    let p2 := fun hu => cl337 hu p1
    let p3 := fun hu => cl387 hu
    let p4 := fun hu => cl186 hu a0
    let p5 := of_not_ne (fun hu => cl10 p3 p4 hu)
    let p6 := fun hu => cl184 p5 hu
    let p7 := fun hu => cl318 hu a0
    let p8 := fun hu => cl407 hu p2 p6 p7 a2 a3
    let p9 := fun hu => cl361 p1 hu
    let p10 := of_not_ne (fun hu => cl138 p8 hu p9)
    let p11 := fun hu => cl213 hu p10
    let p12 := of_not_ne (fun hu => cl18 a2 p11 hu)
    let p13 := fun hu => cl208 p12 hu
    let p14 := fun hu => cl351 hu p10
    let p15 := of_not_ne (fun hu => cl409 hu p13 p14 p6)
    let p16 := fun hu => cl303 hu p15
    let p17 := of_not_ne (fun hu => cl62 hu p16 p6)
    let p18 := fun hu => cl299 p17 hu
    let p19 := fun hu => cl234 hu p10
    let p20 := fun hu => cl408 hu p19 p2 a3
    let p21 := fun hu => cl324 p15 hu
    let p22 := of_not_ne (fun hu => cl118 p20 p21 hu)
    let p23 := fun hu => cl316 hu p22
    cl70 p18 p7 p23
  have cl411 : col 29 = 2 → col 20 ≠ 2 → col 6 ≠ 1 → col 17 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl316 hu a0
    let p1 := of_not_ne (fun hu => cl70 a3 hu p0)
    let p2 := fun hu => cl312 p1 hu
    let p3 := of_not_ne (fun hu => cl82 hu p2 a1)
    let p4 := fun hu => cl332 p3 hu
    let p5 := fun hu => cl346 hu a0
    let p6 := of_not_ne (fun hu => cl90 p4 hu p5)
    let p7 := fun hu => cl222 hu p6
    let p8 := fun hu => cl227 hu p3
    let p9 := of_not_ne (fun hu => cl26 p8 a2 hu)
    let p10 := fun hu => cl217 hu p9
    let p11 := of_not_ne (fun hu => cl22 hu p7 p10)
    let p12 := fun hu => cl218 p11 hu
    let p13 := fun hu => cl389 hu
    let p14 := fun hu => cl288 hu p6
    let p15 := of_not_ne (fun hu => cl58 a4 p14 hu)
    let p16 := fun hu => cl268 hu p15
    cl46 p12 p13 p16
  have cl412 : col 34 = 1 → col 17 ≠ 0 → col 26 ≠ 0 → col 4 ≠ 0 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl234 hu a0
    let p1 := fun hu => cl360 hu a0
    let p2 := of_not_ne (fun hu => cl106 a2 p1 hu)
    let p3 := fun hu => cl337 hu p2
    let p4 := fun hu => cl408 hu p0 p3 a4
    let p5 := fun hu => cl393 hu
    let p6 := fun hu => cl367 hu a4
    let p7 := of_not_ne (fun hu => cl110 hu p5 p6)
    let p8 := fun hu => cl290 hu p7
    let p9 := fun hu => cl411 hu p3 p0 a1 p8
    let p10 := of_not_ne (fun hu => cl118 p4 hu p9)
    let p11 := fun hu => cl324 hu p10
    let p12 := fun hu => cl213 hu a0
    let p13 := of_not_ne (fun hu => cl18 a3 p12 hu)
    let p14 := fun hu => cl208 p13 hu
    let p15 := fun hu => cl351 hu a0
    let p16 := of_not_ne (fun hu => cl409 p11 p14 p15 hu)
    let p17 := fun hu => cl315 hu p10
    let p18 := of_not_ne (fun hu => cl70 a1 p17 hu)
    cl301 p16 p18
  have cl413 : col 17 ≠ 1 → col 34 = 0 → col 20 ≠ 2 → col 29 ≠ 0 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl70 a4 a0 hu)
    let p1 := fun hu => cl301 hu p0
    cl406 a3 a1 a2 p1 a0
  have cl414 : col 34 = 0 → col 20 ≠ 2 → col 29 ≠ 0 → col 17 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl350 hu a0
    let p1 := fun hu => cl394 hu
    let p2 := fun hu => cl389 hu
    let p3 := of_not_ne (fun hu => cl413 hu a0 a1 a2 a3)
    let p4 := fun hu => cl312 p3 hu
    let p5 := of_not_ne (fun hu => cl82 hu p4 a1)
    let p6 := fun hu => cl332 p5 hu
    let p7 := fun hu => cl315 p3 hu
    let p8 := of_not_ne (fun hu => cl118 a2 p7 hu)
    let p9 := fun hu => cl346 hu p8
    let p10 := of_not_ne (fun hu => cl90 p6 hu p9)
    let p11 := fun hu => cl288 hu p10
    let p12 := of_not_ne (fun hu => cl58 a4 p11 hu)
    let p13 := fun hu => cl268 hu p12
    let p14 := of_not_ne (fun hu => cl46 hu p2 p13)
    let p15 := fun hu => cl218 hu p14
    let p16 := of_not_ne (fun hu => cl411 p8 a1 hu a3 a4)
    let p17 := fun hu => cl216 hu p16
    let p18 := of_not_ne (fun hu => cl22 p15 p17 hu)
    let p19 := fun hu => cl226 p18 hu
    let p20 := of_not_ne (fun hu => cl114 hu p1 p19)
    let p21 := fun hu => cl368 p20 hu
    let p22 := fun hu => cl231 p16 hu
    let p23 := of_not_ne (fun hu => cl122 p21 p22 hu)
    let p24 := fun hu => cl349 hu p23
    let p25 := of_not_ne (fun hu => cl94 p0 hu p24)
    let p26 := fun hu => cl321 hu p25
    let p27 := fun hu => cl325 hu p8
    let p28 := of_not_ne (fun hu => cl74 hu p26 p27)
    let p29 := fun hu => cl302 hu p28
    let p30 := fun hu => cl300 hu p3
    let p31 := fun hu => cl388 hu
    let p32 := fun hu => cl309 hu p25
    let p33 := of_not_ne (fun hu => cl66 p31 p32 hu)
    let p34 := fun hu => cl298 hu p33
    cl62 p29 p30 p34
  have cl415 : col 29 = 2 → col 18 ≠ 1 → col 23 ≠ 2 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl325 hu a0
    let p2 := of_not_ne (fun hu => cl74 hu a1 p1)
    let p3 := fun hu => cl320 p2 hu
    let p4 := of_not_ne (fun hu => cl94 p3 hu a2)
    let p5 := fun hu => cl309 hu p4
    let p6 := fun hu => cl302 hu p2
    let p7 := fun hu => cl316 hu a0
    let p8 := of_not_ne (fun hu => cl70 a3 hu p7)
    let p9 := fun hu => cl300 hu p8
    let p10 := of_not_ne (fun hu => cl62 p6 p9 hu)
    let p11 := fun hu => cl298 p10 hu
    cl66 p0 p5 p11
  have cl416 : col 20 ≠ 2 → col 29 ≠ 0 → col 34 ≠ 1 → col 17 ≠ 0 → col 26 ≠ 0 → col 4 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl414 hu a0 a1 a3 a6
    let p1 := of_not_ne (fun hu => cl138 p0 a2 hu)
    let p2 := fun hu => cl361 hu p1
    let p3 := of_not_ne (fun hu => cl106 a4 hu p2)
    let p4 := fun hu => cl336 hu p3
    let p5 := of_not_ne (fun hu => cl82 hu p4 a0)
    let p6 := fun hu => cl227 hu p5
    let p7 := fun hu => cl214 hu p1
    let p8 := of_not_ne (fun hu => cl18 a5 hu p7)
    let p9 := fun hu => cl207 p8 hu
    let p10 := fun hu => cl352 hu p1
    let p11 := fun hu => cl415 hu p9 p10 a3
    let p12 := of_not_ne (fun hu => cl118 a1 hu p11)
    let p13 := fun hu => cl315 hu p12
    let p14 := fun hu => cl403 hu a1 p6 a0 p13
    let p15 := fun hu => cl405 hu p14
    let p16 := of_not_ne (fun hu => cl94 hu p15 p10)
    let p17 := fun hu => cl347 p16 hu
    let p18 := fun hu => cl235 hu p1
    let p19 := of_not_ne (fun hu => cl26 p6 hu p18)
    let p20 := fun hu => cl231 p19 hu
    cl122 p17 p20 p14
  have cl417 : col 34 = 2 → col 29 = 2 → col 17 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl214 hu a0
    let p1 := of_not_ne (fun hu => cl18 a3 hu p0)
    let p2 := fun hu => cl352 hu a0
    let p3 := of_not_ne (fun hu => cl415 a1 hu p2 a2)
    cl207 p1 p3
  have cl418 : col 5 = 0 → col 22 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl221 a0 hu
    let p1 := of_not_ne (fun hu => cl90 p0 hu a1)
    let p2 := fun hu => cl288 hu p1
    let p3 := fun hu => cl218 a0 hu
    let p4 := fun hu => cl389 hu
    let p5 := of_not_ne (fun hu => cl46 p3 p4 hu)
    let p6 := fun hu => cl268 p5 hu
    cl58 a2 p2 p6
  have cl419 : col 29 ≠ 0 → col 34 ≠ 1 → col 14 ≠ 0 → col 17 ≠ 0 → col 26 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl416 hu a0 a1 a3 a4 a5 a2)
    let p1 := fun hu => cl313 hu p0
    let p2 := of_not_ne (fun hu => cl70 a3 hu p1)
    let p3 := fun hu => cl315 p2 hu
    let p4 := of_not_ne (fun hu => cl118 a0 p3 hu)
    let p5 := fun hu => cl394 hu
    let p6 := fun hu => cl334 p0 hu
    let p7 := fun hu => cl418 hu p6 a2
    let p8 := fun hu => cl417 hu p4 a3 a5
    let p9 := of_not_ne (fun hu => cl138 hu a1 p8)
    let p10 := fun hu => cl233 hu p9
    let p11 := fun hu => cl229 hu p0
    let p12 := of_not_ne (fun hu => cl26 p10 hu p11)
    let p13 := fun hu => cl216 hu p12
    let p14 := of_not_ne (fun hu => cl22 p7 p13 hu)
    let p15 := fun hu => cl226 p14 hu
    let p16 := of_not_ne (fun hu => cl114 hu p5 p15)
    let p17 := fun hu => cl368 p16 hu
    let p18 := fun hu => cl231 p12 hu
    let p19 := of_not_ne (fun hu => cl122 p17 p18 hu)
    let p20 := fun hu => cl349 hu p19
    let p21 := of_not_ne (fun hu => cl415 p4 hu p20 a3)
    let p22 := fun hu => cl350 hu p9
    let p23 := of_not_ne (fun hu => cl94 p22 hu p20)
    cl321 p21 p23
  have cl420 : col 26 ≠ 0 → col 4 ≠ 0 → col 37 = 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl393 hu
    let p2 := fun hu => cl367 hu a2
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl290 hu p3
    let p5 := fun hu => cl410 hu a0 a1 a2
    let p6 := of_not_ne (fun hu => cl142 hu p5 a3)
    let p7 := fun hu => cl317 hu p6
    let p8 := fun hu => cl412 hu p7 a0 a1 a2
    let p9 := of_not_ne (fun hu => cl419 hu p8 p4 p7 a0 a1)
    let p10 := fun hu => cl371 p9 hu
    let p11 := fun hu => cl379 hu a2
    let p12 := of_not_ne (fun hu => cl130 p10 hu p11)
    let p13 := fun hu => cl294 hu p12
    let p14 := of_not_ne (fun hu => cl58 p4 p13 hu)
    let p15 := fun hu => cl289 p14 hu
    let p16 := fun hu => cl418 hu p15 p4
    let p17 := fun hu => cl344 hu p9
    let p18 := of_not_ne (fun hu => cl90 p17 hu p15)
    let p19 := fun hu => cl222 hu p18
    let p20 := of_not_ne (fun hu => cl22 p16 p19 hu)
    let p21 := fun hu => cl226 p20 hu
    let p22 := of_not_ne (fun hu => cl114 hu p0 p21)
    let p23 := fun hu => cl368 p22 hu
    let p24 := fun hu => cl210 hu p12
    let p25 := of_not_ne (fun hu => cl18 a1 p24 hu)
    let p26 := fun hu => cl214 p25 hu
    let p27 := of_not_ne (fun hu => cl138 hu p8 p26)
    let p28 := fun hu => cl233 hu p27
    let p29 := fun hu => cl217 p20 hu
    let p30 := of_not_ne (fun hu => cl26 p28 hu p29)
    let p31 := fun hu => cl231 p30 hu
    let p32 := fun hu => cl350 hu p27
    let p33 := fun hu => cl323 hu p9
    let p34 := fun hu => cl208 p25 hu
    let p35 := of_not_ne (fun hu => cl74 p33 hu p34)
    let p36 := fun hu => cl321 p35 hu
    let p37 := of_not_ne (fun hu => cl94 p32 p36 hu)
    let p38 := fun hu => cl349 p37 hu
    cl122 p23 p31 p38
  have cl421 : col 29 = 0 → col 22 ≠ 2 → col 17 ≠ 1 → col 20 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl344 hu a0
    let p1 := of_not_ne (fun hu => cl90 p0 hu a1)
    let p2 := fun hu => cl333 hu p1
    let p3 := fun hu => cl314 hu a0
    let p4 := of_not_ne (fun hu => cl70 p3 a2 hu)
    let p5 := fun hu => cl313 p4 hu
    cl82 a3 p2 p5
  have cl422 : col 34 = 1 → col 18 ≠ 1 → col 15 ≠ 2 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl213 hu a0
    let p1 := of_not_ne (fun hu => cl18 a3 p0 hu)
    let p2 := fun hu => cl351 hu a0
    let p3 := of_not_ne (fun hu => cl409 a1 hu p2 a2)
    cl208 p1 p3
  have cl423 : col 0 = 0 → col 3 ≠ 0 → col 19 ≠ 0 → col 9 ≠ 0 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl167 a0 hu
    let p1 := fun hu => cl402 hu a0 a2 a4
    let p2 := of_not_ne (fun hu => cl38 a3 p1 hu)
    let p3 := fun hu => cl256 p2 hu
    let p4 := of_not_ne (fun hu => cl134 p0 hu p3)
    let p5 := fun hu => cl201 hu p4
    let p6 := of_not_ne (fun hu => cl14 a1 p5 hu)
    let p7 := fun hu => cl161 a0 hu
    let p8 := fun hu => cl253 p2 hu
    let p9 := of_not_ne (fun hu => cl102 p7 hu p8)
    let p10 := fun hu => cl327 hu p9
    let p11 := of_not_ne (fun hu => cl78 a2 p10 hu)
    cl193 p6 p11
  have cl424 : col 7 = 1 → col 37 = 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl237 a0 hu
    let p1 := fun hu => cl240 a0 hu
    let p2 := fun hu => cl262 hu a1
    let p3 := of_not_ne (fun hu => cl42 hu p1 p2)
    let p4 := fun hu => cl203 hu p3
    let p5 := fun hu => cl382 hu a2
    let p6 := of_not_ne (fun hu => cl420 hu p4 a1 p5)
    let p7 := fun hu => cl194 hu p6
    let p8 := fun hu => cl243 a0 hu
    let p9 := fun hu => cl401 hu p2
    let p10 := of_not_ne (fun hu => cl146 hu p8 p9)
    let p11 := fun hu => cl374 hu p10
    let p12 := fun hu => cl329 hu p10
    let p13 := fun hu => cl248 hu p3
    let p14 := fun hu => cl423 hu p7 p12 p13 p0
    let p15 := fun hu => cl159 hu a0
    let p16 := of_not_ne (fun hu => cl2 p14 p15 hu)
    let p17 := fun hu => cl166 p16 hu
    let p18 := of_not_ne (fun hu => cl126 p11 hu p17)
    let p19 := fun hu => cl198 hu p18
    let p20 := of_not_ne (fun hu => cl14 p7 p19 hu)
    let p21 := fun hu => cl190 p20 hu
    let p22 := of_not_ne (fun hu => cl34 hu p0 p21)
    let p23 := fun hu => cl245 p22 hu
    let p24 := fun hu => cl193 p20 hu
    let p25 := of_not_ne (fun hu => cl78 p12 hu p24)
    let p26 := fun hu => cl327 p25 hu
    let p27 := fun hu => cl163 p16 hu
    cl102 p23 p26 p27
  have cl425 : col 4 ≠ 0 → col 15 ≠ 2 → col 17 ≠ 1 → col 34 ≠ 0 → col 4 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl18 a0 a4 hu)
    let p1 := fun hu => cl214 p0 hu
    let p2 := of_not_ne (fun hu => cl138 a3 hu p1)
    let p3 := fun hu => cl234 hu p2
    let p4 := fun hu => cl208 p0 hu
    let p5 := fun hu => cl351 hu p2
    let p6 := of_not_ne (fun hu => cl409 hu p4 p5 a1)
    let p7 := fun hu => cl303 hu p6
    let p8 := of_not_ne (fun hu => cl62 hu p7 a1)
    let p9 := fun hu => cl299 p8 hu
    let p10 := of_not_ne (fun hu => cl70 p9 a2 hu)
    let p11 := fun hu => cl313 p10 hu
    let p12 := fun hu => cl408 hu p3 p11 a5
    let p13 := fun hu => cl324 p6 hu
    let p14 := fun hu => cl316 p10 hu
    cl118 p12 p13 p14
  have cl426 : col 26 = 0 → col 4 ≠ 1 → col 37 = 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl362 a0 hu
    let p1 := of_not_ne (fun hu => cl142 p0 hu a3)
    let p2 := fun hu => cl318 hu p1
    let p3 := fun hu => cl393 hu
    let p4 := fun hu => cl367 hu a2
    let p5 := of_not_ne (fun hu => cl110 hu p3 p4)
    let p6 := fun hu => cl290 hu p5
    let p7 := fun hu => cl387 hu
    let p8 := fun hu => cl186 hu p1
    let p9 := of_not_ne (fun hu => cl10 p7 p8 hu)
    let p10 := fun hu => cl184 p9 hu
    let p11 := fun hu => cl359 a0 hu
    let p12 := of_not_ne (fun hu => cl425 hu p10 p2 p11 a1 a2)
    let p13 := fun hu => cl209 p12 hu
    let p14 := fun hu => cl379 hu a2
    let p15 := of_not_ne (fun hu => cl130 p13 hu p14)
    let p16 := fun hu => cl294 hu p15
    let p17 := of_not_ne (fun hu => cl58 p6 p16 hu)
    let p18 := fun hu => cl289 p17 hu
    let p19 := fun hu => cl335 hu a0
    let p20 := fun hu => cl421 hu p18 p2 p19
    let p21 := fun hu => cl372 hu p15
    let p22 := of_not_ne (fun hu => cl118 p20 p21 hu)
    let p23 := fun hu => cl316 hu p22
    let p24 := of_not_ne (fun hu => cl70 hu p2 p23)
    let p25 := fun hu => cl299 hu p24
    let p26 := fun hu => cl206 p12 hu
    let p27 := fun hu => cl325 hu p22
    let p28 := of_not_ne (fun hu => cl74 p26 hu p27)
    let p29 := fun hu => cl303 hu p28
    cl62 p25 p29 p10
  have cl427 : col 3 = 2 → col 19 ≠ 1 → col 9 ≠ 1 → col 8 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl193 a0 hu
    let p1 := of_not_ne (fun hu => cl78 hu a1 p0)
    let p2 := fun hu => cl326 p1 hu
    let p3 := fun hu => cl190 a0 hu
    let p4 := of_not_ne (fun hu => cl34 a3 hu p3)
    let p5 := fun hu => cl246 p4 hu
    let p6 := of_not_ne (fun hu => cl102 p2 p5 hu)
    let p7 := fun hu => cl253 hu p6
    let p8 := of_not_ne (fun hu => cl38 hu a2 p7)
    let p9 := fun hu => cl254 p8 hu
    let p10 := fun hu => cl163 hu p6
    let p11 := of_not_ne (fun hu => cl2 a4 hu p10)
    let p12 := fun hu => cl168 p11 hu
    let p13 := fun hu => cl202 a0 hu
    cl134 p9 p12 p13
  have cl428 : col 3 = 0 → col 31 ≠ 1 → col 19 ≠ 1 → col 9 ≠ 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl197 a0 hu
    let p1 := of_not_ne (fun hu => cl126 p0 a1 hu)
    let p2 := fun hu => cl166 hu p1
    let p3 := of_not_ne (fun hu => cl2 a4 hu p2)
    let p4 := fun hu => cl162 p3 hu
    let p5 := fun hu => cl191 a0 hu
    let p6 := of_not_ne (fun hu => cl78 p5 a2 hu)
    let p7 := fun hu => cl328 p6 hu
    let p8 := of_not_ne (fun hu => cl102 hu p4 p7)
    let p9 := fun hu => cl251 hu p8
    let p10 := fun hu => cl200 a0 hu
    let p11 := fun hu => cl168 p3 hu
    let p12 := of_not_ne (fun hu => cl134 p10 p11 hu)
    let p13 := fun hu => cl256 hu p12
    cl38 p9 a3 p13
  have cl429 : col 7 = 0 → col 37 = 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl239 a0 hu
    let p2 := fun hu => cl262 hu a1
    let p3 := of_not_ne (fun hu => cl42 p1 hu p2)
    let p4 := fun hu => cl204 hu p3
    let p5 := fun hu => cl382 hu a2
    let p6 := fun hu => cl426 hu p4 a1 p5
    let p7 := of_not_ne (fun hu => cl420 p6 hu a1 p5)
    let p8 := fun hu => cl212 p7 hu
    let p9 := fun hu => cl242 a0 hu
    let p10 := fun hu => cl401 hu p2
    let p11 := of_not_ne (fun hu => cl146 p9 hu p10)
    let p12 := fun hu => cl375 hu p11
    let p13 := fun hu => cl330 hu p11
    let p14 := fun hu => cl249 hu p3
    let p15 := fun hu => cl158 hu a0
    let p16 := fun hu => cl428 hu p12 p13 p14 p15
    let p17 := fun hu => cl236 a0 hu
    let p18 := fun hu => cl427 hu p13 p14 p17 p15
    let p19 := of_not_ne (fun hu => cl14 p16 hu p18)
    let p20 := fun hu => cl195 p19 hu
    let p21 := of_not_ne (fun hu => cl106 p6 p20 hu)
    let p22 := fun hu => cl361 p21 hu
    let p23 := of_not_ne (fun hu => cl138 p8 hu p22)
    let p24 := fun hu => cl234 hu p23
    let p25 := fun hu => cl337 hu p21
    let p26 := fun hu => cl408 hu p24 p25 a1
    let p27 := fun hu => cl209 p7 hu
    let p28 := fun hu => cl379 hu a1
    let p29 := of_not_ne (fun hu => cl130 p27 hu p28)
    let p30 := fun hu => cl372 hu p29
    let p31 := of_not_ne (fun hu => cl118 p26 p30 hu)
    let p32 := fun hu => cl393 hu
    let p33 := fun hu => cl367 hu a1
    let p34 := of_not_ne (fun hu => cl110 hu p32 p33)
    let p35 := fun hu => cl290 hu p34
    let p36 := of_not_ne (fun hu => cl411 p31 p25 p24 hu p35)
    let p37 := fun hu => cl317 p36 hu
    let p38 := of_not_ne (fun hu => cl142 p37 hu p5)
    let p39 := fun hu => cl186 hu p38
    let p40 := fun hu => cl299 hu p36
    let p41 := fun hu => cl206 p7 hu
    let p42 := fun hu => cl325 hu p31
    let p43 := of_not_ne (fun hu => cl74 p41 hu p42)
    let p44 := fun hu => cl303 hu p43
    let p45 := of_not_ne (fun hu => cl62 p40 p44 hu)
    let p46 := fun hu => cl184 hu p45
    cl10 p0 p39 p46
  have cl430 : col 26 = 2 → col 4 = 0 → col 37 = 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl212 a1 hu
    let p2 := fun hu => cl361 a0 hu
    let p3 := of_not_ne (fun hu => cl138 p1 hu p2)
    let p4 := fun hu => cl234 hu p3
    let p5 := fun hu => cl337 hu a0
    let p6 := fun hu => cl408 hu p4 p5 a2
    let p7 := fun hu => cl209 a1 hu
    let p8 := fun hu => cl379 hu a2
    let p9 := of_not_ne (fun hu => cl130 p7 hu p8)
    let p10 := fun hu => cl372 hu p9
    let p11 := of_not_ne (fun hu => cl118 p6 p10 hu)
    let p12 := fun hu => cl393 hu
    let p13 := fun hu => cl367 hu a2
    let p14 := of_not_ne (fun hu => cl110 hu p12 p13)
    let p15 := fun hu => cl290 hu p14
    let p16 := of_not_ne (fun hu => cl411 p11 p5 p4 hu p15)
    let p17 := fun hu => cl317 p16 hu
    let p18 := of_not_ne (fun hu => cl142 p17 hu a3)
    let p19 := fun hu => cl186 hu p18
    let p20 := fun hu => cl299 hu p16
    let p21 := fun hu => cl206 a1 hu
    let p22 := fun hu => cl325 hu p11
    let p23 := of_not_ne (fun hu => cl74 p21 hu p22)
    let p24 := fun hu => cl303 hu p23
    let p25 := of_not_ne (fun hu => cl62 p20 p24 hu)
    let p26 := fun hu => cl184 hu p25
    cl10 p0 p19 p26
  have cl431 : col 0 ≠ 0 → col 3 = 2 → col 9 ≠ 1 → col 0 ≠ 2 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl2 a0 hu a3)
    let p1 := fun hu => cl165 p0 hu
    let p2 := fun hu => cl199 a1 hu
    let p3 := of_not_ne (fun hu => cl126 hu p1 p2)
    let p4 := fun hu => cl374 p3 hu
    let p5 := of_not_ne (fun hu => cl146 p4 hu a4)
    let p6 := fun hu => cl330 hu p5
    let p7 := of_not_ne (fun hu => cl427 a1 p6 a2 hu a0)
    let p8 := fun hu => cl162 p0 hu
    let p9 := fun hu => cl168 p0 hu
    let p10 := fun hu => cl202 a1 hu
    let p11 := of_not_ne (fun hu => cl134 hu p9 p10)
    let p12 := fun hu => cl254 hu p11
    let p13 := of_not_ne (fun hu => cl38 p12 a2 hu)
    let p14 := fun hu => cl253 p13 hu
    let p15 := of_not_ne (fun hu => cl102 hu p8 p14)
    cl245 p7 p15
  have cl432 : col 3 = 2 → col 9 ≠ 1 → col 0 ≠ 2 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl431 hu a0 a1 a2 a3)
    let p1 := fun hu => cl161 p0 hu
    let p2 := fun hu => cl16 hu a0
    let p3 := fun hu => cl164 p0 hu
    let p4 := fun hu => cl199 a0 hu
    let p5 := of_not_ne (fun hu => cl126 p3 hu p4)
    let p6 := fun hu => cl375 p5 hu
    let p7 := of_not_ne (fun hu => cl146 hu p6 a3)
    let p8 := fun hu => cl329 hu p7
    let p9 := fun hu => cl257 hu p7
    let p10 := of_not_ne (fun hu => cl423 p0 p2 p8 p9 hu)
    let p11 := fun hu => cl246 p10 hu
    let p12 := of_not_ne (fun hu => cl38 p9 a1 hu)
    let p13 := fun hu => cl253 p12 hu
    cl102 p1 p11 p13
  have cl433 : col 25 = 2 → col 19 ≠ 0 → col 9 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl253 hu a0
    let p1 := of_not_ne (fun hu => cl38 hu a2 p0)
    let p2 := fun hu => cl257 p1 hu
    let p3 := fun hu => cl328 hu a0
    let p4 := of_not_ne (fun hu => cl78 a1 hu p3)
    let p5 := fun hu => cl330 p4 hu
    cl146 p2 p5 a3
  have cl434 : col 10 = 1 → col 37 = 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl204 hu a0
    let p1 := fun hu => cl382 hu a2
    let p2 := fun hu => cl426 hu p0 a1 p1
    let p3 := of_not_ne (fun hu => cl420 p2 hu a1 p1)
    let p4 := fun hu => cl430 hu p3 a1 p1
    let p5 := of_not_ne (fun hu => cl106 p2 hu p4)
    let p6 := fun hu => cl195 hu p5
    let p7 := fun hu => cl249 hu a0
    let p8 := fun hu => cl429 hu a1 a2
    let p9 := fun hu => cl240 hu a0
    let p10 := of_not_ne (fun hu => cl30 p8 p9 hu)
    let p11 := fun hu => cl160 hu p10
    let p12 := fun hu => cl45 a0 hu
    let p13 := fun hu => cl401 hu p12
    let p14 := fun hu => cl432 hu p7 p11 p13
    let p15 := of_not_ne (fun hu => cl14 hu p6 p14)
    let p16 := fun hu => cl200 p15 hu
    let p17 := fun hu => cl188 p15 hu
    let p18 := fun hu => cl238 p10 hu
    let p19 := of_not_ne (fun hu => cl34 p17 hu p18)
    let p20 := fun hu => cl246 p19 hu
    let p21 := fun hu => cl191 p15 hu
    let p22 := fun hu => cl433 hu p21 p7 p13
    let p23 := of_not_ne (fun hu => cl102 hu p20 p22)
    let p24 := fun hu => cl161 hu p23
    let p25 := of_not_ne (fun hu => cl2 p24 hu p11)
    let p26 := fun hu => cl168 p25 hu
    let p27 := fun hu => cl251 hu p23
    let p28 := of_not_ne (fun hu => cl38 p27 p7 hu)
    let p29 := fun hu => cl256 p28 hu
    cl134 p16 p26 p29
  have cl435 : col 9 ≠ 1 → col 3 ≠ 0 → col 9 ≠ 0 → col 8 ≠ 2 → col 0 ≠ 2 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl432 hu a0 a4 a5
    let p1 := of_not_ne (fun hu => cl14 a1 hu p0)
    let p2 := fun hu => cl201 p1 hu
    let p3 := of_not_ne (fun hu => cl38 a2 a0 hu)
    let p4 := fun hu => cl256 p3 hu
    let p5 := of_not_ne (fun hu => cl134 hu p2 p4)
    let p6 := fun hu => cl167 hu p5
    let p7 := of_not_ne (fun hu => cl2 p6 hu a4)
    let p8 := fun hu => cl189 p1 hu
    let p9 := of_not_ne (fun hu => cl34 hu p8 a3)
    let p10 := fun hu => cl245 p9 hu
    let p11 := fun hu => cl253 p3 hu
    let p12 := of_not_ne (fun hu => cl102 p10 hu p11)
    cl162 p7 p12
  have cl436 : col 25 = 0 → col 31 ≠ 0 → col 3 ≠ 0 → col 8 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl245 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 hu a3)
    let p2 := fun hu => cl189 hu p1
    let p3 := of_not_ne (fun hu => cl14 a2 p2 hu)
    let p4 := fun hu => cl161 hu a0
    let p5 := of_not_ne (fun hu => cl2 p4 hu a4)
    let p6 := fun hu => cl165 p5 hu
    let p7 := of_not_ne (fun hu => cl126 a1 p6 hu)
    cl199 p3 p7
  have cl437 : col 3 ≠ 0 → col 9 ≠ 0 → col 36 ≠ 2 → col 8 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl435 hu a0 a1 a3 a4 a2)
    let p1 := fun hu => cl255 p0 hu
    let p2 := fun hu => cl258 p0 hu
    let p3 := of_not_ne (fun hu => cl146 hu p2 a2)
    let p4 := fun hu => cl329 hu p3
    let p5 := fun hu => cl374 hu p3
    let p6 := fun hu => cl436 hu p5 a0 a3 a4
    let p7 := fun hu => cl252 p0 hu
    let p8 := of_not_ne (fun hu => cl102 p6 p7 hu)
    let p9 := fun hu => cl328 hu p8
    let p10 := of_not_ne (fun hu => cl78 p4 hu p9)
    let p11 := fun hu => cl192 hu p10
    let p12 := of_not_ne (fun hu => cl14 a0 p11 hu)
    let p13 := fun hu => cl202 p12 hu
    let p14 := of_not_ne (fun hu => cl134 hu p1 p13)
    let p15 := fun hu => cl167 hu p14
    let p16 := fun hu => cl199 p12 hu
    let p17 := of_not_ne (fun hu => cl126 p5 hu p16)
    let p18 := fun hu => cl165 hu p17
    cl2 p15 p18 a4
  have cl438 : col 37 = 2 → col 38 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl434 hu a0 a1
    let p1 := fun hu => cl262 hu a0
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl248 hu p2
    let p4 := fun hu => cl401 hu p1
    let p5 := fun hu => cl429 hu a0 a1
    let p6 := fun hu => cl424 hu a0 a1
    let p7 := of_not_ne (fun hu => cl30 p5 p6 hu)
    let p8 := fun hu => cl238 p7 hu
    let p9 := fun hu => cl160 hu p7
    let p10 := of_not_ne (fun hu => cl437 hu p3 p4 p8 p9)
    let p11 := fun hu => cl203 hu p2
    let p12 := fun hu => cl382 hu a1
    let p13 := of_not_ne (fun hu => cl420 hu p11 a0 p12)
    cl194 p10 p13
  have cl439 : col 0 ≠ 2 → col 3 ≠ 0 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl280 hu a2
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl275 p2 hu
    let p4 := fun hu => cl438 hu a2
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    let p6 := fun hu => cl261 hu p5
    let p7 := fun hu => cl265 hu a2
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl239 hu p8
    let p10 := fun hu => cl248 hu p8
    let p11 := fun hu => cl401 hu p7
    let p12 := of_not_ne (fun hu => cl437 a1 p10 p11 hu a0)
    let p13 := fun hu => cl238 hu p12
    let p14 := of_not_ne (fun hu => cl30 p9 hu p13)
    let p15 := fun hu => cl159 hu p14
    let p16 := of_not_ne (fun hu => cl2 hu p15 a0)
    let p17 := fun hu => cl243 p14 hu
    let p18 := of_not_ne (fun hu => cl146 hu p17 p11)
    let p19 := fun hu => cl329 hu p18
    let p20 := fun hu => cl37 hu p12
    cl423 p16 a1 p19 p10 p20
  have cl440 : col 3 ≠ 0 → col 38 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl280 hu a1
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl275 p2 hu
    let p4 := fun hu => cl438 hu a1
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    let p6 := fun hu => cl261 hu p5
    let p7 := fun hu => cl265 hu a1
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl239 hu p8
    let p10 := of_not_ne (fun hu => cl439 hu a0 a1)
    let p11 := fun hu => cl160 p10 hu
    let p12 := of_not_ne (fun hu => cl30 p9 hu p11)
    let p13 := fun hu => cl237 p12 hu
    let p14 := fun hu => cl243 p12 hu
    let p15 := fun hu => cl401 hu p7
    let p16 := of_not_ne (fun hu => cl146 hu p14 p15)
    let p17 := fun hu => cl374 hu p16
    let p18 := fun hu => cl166 p10 hu
    let p19 := of_not_ne (fun hu => cl126 p17 hu p18)
    let p20 := fun hu => cl198 hu p19
    let p21 := of_not_ne (fun hu => cl14 a0 p20 hu)
    let p22 := fun hu => cl190 p21 hu
    let p23 := of_not_ne (fun hu => cl34 hu p13 p22)
    let p24 := fun hu => cl245 p23 hu
    let p25 := fun hu => cl329 hu p16
    let p26 := fun hu => cl193 p21 hu
    let p27 := of_not_ne (fun hu => cl78 p25 hu p26)
    let p28 := fun hu => cl327 p27 hu
    let p29 := fun hu => cl163 p10 hu
    cl102 p24 p28 p29
  have cl441 : col 22 = 2 → col 34 = 2 → col 20 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl334 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu a2 p0)
    let p2 := fun hu => cl227 hu p1
    let p3 := fun hu => cl235 hu a1
    let p4 := of_not_ne (fun hu => cl26 p2 hu p3)
    let p5 := fun hu => cl216 hu p4
    let p6 := fun hu => cl223 hu a0
    let p7 := of_not_ne (fun hu => cl22 hu p5 p6)
    let p8 := fun hu => cl224 p7 hu
    let p9 := fun hu => cl394 hu
    let p10 := of_not_ne (fun hu => cl114 p8 p9 hu)
    let p11 := fun hu => cl370 p10 hu
    let p12 := fun hu => cl405 hu p11
    let p13 := fun hu => cl352 hu a1
    let p14 := of_not_ne (fun hu => cl94 hu p12 p13)
    let p15 := fun hu => cl231 p4 hu
    let p16 := of_not_ne (fun hu => cl122 hu p15 p11)
    cl347 p14 p16
  have cl442 : col 5 = 0 → col 34 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl224 a0 hu
    let p1 := fun hu => cl394 hu
    let p2 := of_not_ne (fun hu => cl114 p0 p1 hu)
    let p3 := fun hu => cl370 p2 hu
    let p4 := fun hu => cl405 hu p3
    let p5 := fun hu => cl352 hu a1
    let p6 := of_not_ne (fun hu => cl94 hu p4 p5)
    let p7 := fun hu => cl215 a0 hu
    let p8 := fun hu => cl235 hu a1
    let p9 := of_not_ne (fun hu => cl26 p7 hu p8)
    let p10 := fun hu => cl231 p9 hu
    let p11 := of_not_ne (fun hu => cl122 hu p10 p3)
    cl347 p6 p11
  have cl443 : col 14 ≠ 0 → col 22 ≠ 2 → col 26 = 1 → col 38 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl360 a2 hu
    let p1 := fun hu => cl363 a2 hu
    let p2 := fun hu => cl382 hu a3
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := fun hu => cl317 hu p3
    let p5 := fun hu => cl107 hu a2
    let p6 := fun hu => cl390 hu
    let p7 := fun hu => cl280 hu a3
    let p8 := of_not_ne (fun hu => cl50 hu p6 p7)
    let p9 := fun hu => cl275 p8 hu
    let p10 := fun hu => cl438 hu a3
    let p11 := of_not_ne (fun hu => cl150 p9 hu p10)
    let p12 := fun hu => cl261 hu p11
    let p13 := fun hu => cl265 hu a3
    let p14 := of_not_ne (fun hu => cl42 hu p12 p13)
    let p15 := fun hu => cl203 hu p14
    let p16 := of_not_ne (fun hu => cl419 hu p0 a0 p4 p5 p15)
    let p17 := fun hu => cl344 hu p16
    let p18 := of_not_ne (fun hu => cl90 p17 hu a1)
    let p19 := fun hu => cl288 hu p18
    let p20 := fun hu => cl371 p16 hu
    let p21 := fun hu => cl378 hu p11
    let p22 := of_not_ne (fun hu => cl130 p20 p21 hu)
    let p23 := fun hu => cl295 hu p22
    cl58 a0 p19 p23
  have cl444 : col 34 = 2 → col 26 = 1 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl442 hu a0
    let p1 := fun hu => cl336 hu a1
    let p2 := fun hu => cl441 hu a0 p1
    let p3 := of_not_ne (fun hu => cl443 hu p2 a1 a2)
    let p4 := fun hu => cl287 p3 hu
    let p5 := of_not_ne (fun hu => cl90 p4 hu p2)
    let p6 := fun hu => cl222 hu p5
    let p7 := fun hu => cl266 hu p3
    let p8 := fun hu => cl389 hu
    let p9 := of_not_ne (fun hu => cl46 p7 p8 hu)
    let p10 := fun hu => cl220 hu p9
    cl22 p0 p6 p10
  have cl445 : col 22 ≠ 2 → col 18 ≠ 1 → col 26 = 1 → col 38 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl443 hu a0 a2 a3)
    let p1 := fun hu => cl287 p0 hu
    let p2 := of_not_ne (fun hu => cl90 p1 hu a0)
    let p3 := fun hu => cl345 p2 hu
    let p4 := fun hu => cl293 p0 hu
    let p5 := fun hu => cl390 hu
    let p6 := fun hu => cl280 hu a3
    let p7 := of_not_ne (fun hu => cl50 hu p5 p6)
    let p8 := fun hu => cl275 p7 hu
    let p9 := fun hu => cl438 hu a3
    let p10 := of_not_ne (fun hu => cl150 p8 hu p9)
    let p11 := fun hu => cl378 hu p10
    let p12 := of_not_ne (fun hu => cl130 p4 p11 hu)
    let p13 := fun hu => cl373 hu p12
    let p14 := of_not_ne (fun hu => cl118 hu p3 p13)
    let p15 := fun hu => cl323 hu p14
    let p16 := of_not_ne (fun hu => cl74 p15 a1 hu)
    let p17 := fun hu => cl360 a2 hu
    let p18 := fun hu => cl444 hu a2 a3
    let p19 := of_not_ne (fun hu => cl138 hu p17 p18)
    let p20 := fun hu => cl350 hu p19
    let p21 := fun hu => cl222 hu p2
    let p22 := fun hu => cl266 hu p0
    let p23 := fun hu => cl389 hu
    let p24 := of_not_ne (fun hu => cl46 p22 p23 hu)
    let p25 := fun hu => cl220 hu p24
    let p26 := of_not_ne (fun hu => cl22 hu p21 p25)
    let p27 := fun hu => cl224 p26 hu
    let p28 := fun hu => cl394 hu
    let p29 := of_not_ne (fun hu => cl114 p27 p28 hu)
    let p30 := fun hu => cl370 p29 hu
    let p31 := fun hu => cl405 hu p30
    let p32 := of_not_ne (fun hu => cl94 p20 p31 hu)
    cl322 p16 p32
  have cl446 : col 23 = 2 → col 29 ≠ 2 → col 18 ≠ 1 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl404 a0 a2 hu)
    let p1 := fun hu => cl301 p0 hu
    let p2 := of_not_ne (fun hu => cl70 a3 hu p1)
    let p3 := fun hu => cl322 hu a0
    let p4 := of_not_ne (fun hu => cl74 hu a2 p3)
    let p5 := fun hu => cl323 p4 hu
    let p6 := of_not_ne (fun hu => cl118 p5 hu a1)
    cl315 p2 p6
  have cl447 : col 18 ≠ 1 → col 26 = 1 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl360 a1 hu
    let p2 := fun hu => cl444 hu a1 a2
    let p3 := of_not_ne (fun hu => cl138 hu p1 p2)
    let p4 := fun hu => cl350 hu p3
    let p5 := of_not_ne (fun hu => cl445 hu a0 a1 a2)
    let p6 := fun hu => cl346 p5 hu
    let p7 := fun hu => cl363 a1 hu
    let p8 := fun hu => cl382 hu a2
    let p9 := of_not_ne (fun hu => cl142 hu p7 p8)
    let p10 := fun hu => cl317 hu p9
    let p11 := fun hu => cl446 hu p6 a0 p10
    let p12 := of_not_ne (fun hu => cl94 p4 hu p11)
    let p13 := of_not_ne (fun hu => cl405 p12 hu)
    let p14 := fun hu => cl370 hu p13
    let p15 := of_not_ne (fun hu => cl114 hu p0 p14)
    let p16 := fun hu => cl224 hu p15
    let p17 := fun hu => cl233 hu p3
    let p18 := fun hu => cl232 hu p13
    let p19 := of_not_ne (fun hu => cl26 p17 hu p18)
    let p20 := fun hu => cl216 hu p19
    let p21 := fun hu => cl223 hu p5
    cl22 p16 p20 p21
  have cl448 : col 26 = 1 → col 38 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl280 hu a1
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl275 p2 hu
    let p4 := fun hu => cl438 hu a1
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    let p6 := fun hu => cl378 hu p5
    let p7 := fun hu => cl360 a0 hu
    let p8 := fun hu => cl444 hu a0 a1
    let p9 := of_not_ne (fun hu => cl138 hu p7 p8)
    let p10 := fun hu => cl212 hu p9
    let p11 := of_not_ne (fun hu => cl447 hu a0 a1)
    let p12 := fun hu => cl207 hu p11
    let p13 := of_not_ne (fun hu => cl18 p10 p12 hu)
    let p14 := fun hu => cl211 p13 hu
    let p15 := of_not_ne (fun hu => cl130 hu p6 p14)
    let p16 := fun hu => cl371 hu p15
    let p17 := fun hu => cl293 hu p15
    let p18 := fun hu => cl363 a0 hu
    let p19 := fun hu => cl382 hu a1
    let p20 := of_not_ne (fun hu => cl142 hu p18 p19)
    let p21 := fun hu => cl317 hu p20
    let p22 := fun hu => cl107 hu a0
    cl419 p16 p7 p17 p21 p22 p10
  have cl449 : col 17 ≠ 0 → col 29 = 2 → col 32 = 0 → col 38 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl440 hu a3)
    let p1 := fun hu => cl194 p0 hu
    let p2 := fun hu => cl448 hu a3
    let p3 := of_not_ne (fun hu => cl106 p1 p2 hu)
    let p4 := fun hu => cl337 hu p3
    let p5 := fun hu => cl120 hu a1
    let p6 := fun hu => cl293 hu a2
    let p7 := fun hu => cl209 hu a2
    let p8 := of_not_ne (fun hu => cl419 p5 hu p6 a0 p1 p7)
    let p9 := fun hu => cl234 hu p8
    cl411 a1 p4 p9 a0 p6
  have cl450 : col 18 = 1 → col 32 = 0 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl371 hu a1
    let p2 := fun hu => cl324 a0 hu
    let p3 := of_not_ne (fun hu => cl118 p1 p2 hu)
    let p4 := of_not_ne (fun hu => cl449 hu p3 a1 a2)
    let p5 := fun hu => cl317 p4 hu
    let p6 := fun hu => cl382 hu a2
    let p7 := of_not_ne (fun hu => cl142 p5 hu p6)
    let p8 := fun hu => cl186 hu p7
    let p9 := fun hu => cl299 hu p4
    let p10 := fun hu => cl303 hu a0
    let p11 := of_not_ne (fun hu => cl62 p9 p10 hu)
    let p12 := fun hu => cl184 hu p11
    cl10 p0 p8 p12
  have cl451 : col 17 = 0 → col 32 = 0 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl314 a0 hu
    let p1 := of_not_ne (fun hu => cl440 hu a2)
    let p2 := fun hu => cl194 p1 hu
    let p3 := fun hu => cl448 hu a2
    let p4 := of_not_ne (fun hu => cl106 p2 p3 hu)
    let p5 := fun hu => cl337 hu p4
    let p6 := fun hu => cl387 hu
    let p7 := fun hu => cl317 a0 hu
    let p8 := fun hu => cl382 hu a2
    let p9 := of_not_ne (fun hu => cl142 p7 hu p8)
    let p10 := fun hu => cl186 hu p9
    let p11 := of_not_ne (fun hu => cl10 p6 p10 hu)
    let p12 := fun hu => cl184 p11 hu
    let p13 := fun hu => cl71 a0 hu
    let p14 := fun hu => cl406 p0 hu p5 p12 p13
    let p15 := fun hu => cl450 hu a1 a2
    let p16 := fun hu => cl209 hu a1
    let p17 := fun hu => cl422 hu p15 p12 p16
    let p18 := fun hu => cl361 p4 hu
    cl138 p14 p17 p18
  have cl452 : col 4 = 2 → col 38 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl280 hu a1
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl275 p2 hu
    let p4 := fun hu => cl438 hu a1
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    let p6 := fun hu => cl378 hu p5
    let p7 := fun hu => cl211 a0 hu
    let p8 := of_not_ne (fun hu => cl130 hu p6 p7)
    let p9 := fun hu => cl451 hu p8 a1
    let p10 := fun hu => cl371 hu p8
    let p11 := fun hu => cl449 p9 hu p8 a1
    let p12 := of_not_ne (fun hu => cl118 p10 hu p11)
    let p13 := fun hu => cl315 hu p12
    let p14 := fun hu => cl293 hu p8
    let p15 := of_not_ne (fun hu => cl440 hu a1)
    let p16 := fun hu => cl194 p15 hu
    let p17 := fun hu => cl20 hu a0
    let p18 := of_not_ne (fun hu => cl419 p10 hu p14 p9 p16 p17)
    let p19 := fun hu => cl450 hu p8 a1
    let p20 := of_not_ne (fun hu => cl422 p18 p19 hu p17)
    let p21 := fun hu => cl301 p20 hu
    cl70 p9 p13 p21
  have cl453 : col 29 ≠ 0 → col 17 ≠ 0 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl280 hu a2
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl275 p2 hu
    let p4 := fun hu => cl438 hu a2
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    let p6 := fun hu => cl261 hu p5
    let p7 := fun hu => cl265 hu a2
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl203 hu p8
    let p10 := fun hu => cl452 hu a2
    let p11 := of_not_ne (fun hu => cl18 p9 hu p10)
    let p12 := fun hu => cl213 p11 hu
    let p13 := of_not_ne (fun hu => cl440 hu a2)
    let p14 := fun hu => cl194 p13 hu
    let p15 := fun hu => cl448 hu a2
    let p16 := of_not_ne (fun hu => cl106 p14 p15 hu)
    let p17 := fun hu => cl361 p16 hu
    let p18 := of_not_ne (fun hu => cl138 hu p12 p17)
    let p19 := fun hu => cl337 hu p16
    let p20 := of_not_ne (fun hu => cl413 hu p18 p19 a0 a1)
    let p21 := fun hu => cl315 p20 hu
    let p22 := of_not_ne (fun hu => cl419 a0 p12 hu a1 p14 p9)
    let p23 := fun hu => cl293 p22 hu
    let p24 := fun hu => cl378 hu p5
    let p25 := of_not_ne (fun hu => cl130 p23 p24 hu)
    let p26 := fun hu => cl373 hu p25
    cl118 a0 p21 p26
  have cl454 : col 17 ≠ 0 → col 38 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl389 hu
    let p1 := fun hu => cl394 hu
    let p2 := fun hu => cl390 hu
    let p3 := fun hu => cl280 hu a1
    let p4 := of_not_ne (fun hu => cl50 hu p2 p3)
    let p5 := fun hu => cl275 p4 hu
    let p6 := fun hu => cl438 hu a1
    let p7 := of_not_ne (fun hu => cl150 p5 hu p6)
    let p8 := fun hu => cl261 hu p7
    let p9 := fun hu => cl265 hu a1
    let p10 := of_not_ne (fun hu => cl42 hu p8 p9)
    let p11 := fun hu => cl203 hu p10
    let p12 := fun hu => cl452 hu a1
    let p13 := of_not_ne (fun hu => cl18 p11 hu p12)
    let p14 := fun hu => cl213 p13 hu
    let p15 := of_not_ne (fun hu => cl440 hu a1)
    let p16 := fun hu => cl194 p15 hu
    let p17 := fun hu => cl448 hu a1
    let p18 := of_not_ne (fun hu => cl106 p16 p17 hu)
    let p19 := fun hu => cl361 p18 hu
    let p20 := of_not_ne (fun hu => cl138 hu p14 p19)
    let p21 := fun hu => cl350 hu p20
    let p22 := of_not_ne (fun hu => cl453 hu a0 a1)
    let p23 := fun hu => cl120 p22 hu
    let p24 := fun hu => cl207 p13 hu
    let p25 := fun hu => cl446 hu p23 p24 a0
    let p26 := of_not_ne (fun hu => cl94 p21 hu p25)
    let p27 := of_not_ne (fun hu => cl405 p26 hu)
    let p28 := fun hu => cl370 hu p27
    let p29 := of_not_ne (fun hu => cl114 hu p1 p28)
    let p30 := fun hu => cl224 hu p29
    let p31 := fun hu => cl233 hu p20
    let p32 := fun hu => cl232 hu p27
    let p33 := of_not_ne (fun hu => cl26 p31 hu p32)
    let p34 := fun hu => cl216 hu p33
    let p35 := of_not_ne (fun hu => cl22 p30 p34 hu)
    let p36 := fun hu => cl220 p35 hu
    let p37 := of_not_ne (fun hu => cl46 hu p0 p36)
    let p38 := fun hu => cl266 p37 hu
    let p39 := fun hu => cl344 hu p22
    let p40 := fun hu => cl223 p35 hu
    let p41 := of_not_ne (fun hu => cl90 p39 hu p40)
    let p42 := fun hu => cl288 hu p41
    let p43 := fun hu => cl371 p22 hu
    let p44 := fun hu => cl378 hu p7
    let p45 := of_not_ne (fun hu => cl130 p43 p44 hu)
    let p46 := fun hu => cl295 hu p45
    cl58 p38 p42 p46
  have cl455 : col 38 = 2 → False := fun a0 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl280 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl275 p2 hu
    let p4 := fun hu => cl438 hu a0
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    let p6 := fun hu => cl261 hu p5
    let p7 := fun hu => cl265 hu a0
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl203 hu p8
    let p10 := fun hu => cl452 hu a0
    let p11 := of_not_ne (fun hu => cl18 p9 hu p10)
    let p12 := of_not_ne (fun hu => cl454 hu a0)
    let p13 := fun hu => cl314 p12 hu
    let p14 := of_not_ne (fun hu => cl440 hu a0)
    let p15 := fun hu => cl194 p14 hu
    let p16 := fun hu => cl448 hu a0
    let p17 := of_not_ne (fun hu => cl106 p15 p16 hu)
    let p18 := fun hu => cl337 hu p17
    let p19 := fun hu => cl387 hu
    let p20 := fun hu => cl317 p12 hu
    let p21 := fun hu => cl382 hu a0
    let p22 := of_not_ne (fun hu => cl142 p20 hu p21)
    let p23 := fun hu => cl186 hu p22
    let p24 := of_not_ne (fun hu => cl10 p19 p23 hu)
    let p25 := fun hu => cl184 p24 hu
    let p26 := fun hu => cl71 p12 hu
    let p27 := fun hu => cl406 p13 hu p18 p25 p26
    let p28 := fun hu => cl361 p17 hu
    let p29 := of_not_ne (fun hu => cl138 p27 hu p28)
    cl213 p11 p29
  have cl456 : col 2 = 2 → col 35 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl391 hu
    let p1 := fun hu => cl181 a0 hu
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl284 p2 hu
    let p4 := fun hu => cl187 a0 hu
    let p5 := of_not_ne (fun hu => cl142 a1 hu p4)
    let p6 := fun hu => cl381 p5 hu
    let p7 := fun hu => cl455 hu
    cl154 p3 p6 p7
  have cl457 : col 23 = 2 → col 14 ≠ 0 → col 34 ≠ 1 → col 17 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl352 a0 hu
    let p1 := of_not_ne (fun hu => cl138 hu a2 p0)
    let p2 := fun hu => cl233 hu p1
    let p3 := fun hu => cl311 a3 hu
    let p4 := fun hu => cl359 hu p1
    let p5 := fun hu => cl317 a3 hu
    let p6 := fun hu => cl387 hu
    let p7 := fun hu => cl456 hu p5
    let p8 := of_not_ne (fun hu => cl10 p6 hu p7)
    let p9 := fun hu => cl186 p8 hu
    let p10 := of_not_ne (fun hu => cl142 p5 p9 hu)
    let p11 := fun hu => cl364 hu p10
    let p12 := of_not_ne (fun hu => cl106 p4 hu p11)
    let p13 := fun hu => cl336 hu p12
    let p14 := of_not_ne (fun hu => cl82 p3 p13 hu)
    let p15 := fun hu => cl229 hu p14
    let p16 := of_not_ne (fun hu => cl26 p2 hu p15)
    let p17 := fun hu => cl231 p16 hu
    let p18 := fun hu => cl349 a0 hu
    let p19 := of_not_ne (fun hu => cl122 hu p17 p18)
    let p20 := fun hu => cl368 hu p19
    let p21 := fun hu => cl394 hu
    let p22 := fun hu => cl334 p14 hu
    let p23 := fun hu => cl418 hu p22 a1
    let p24 := fun hu => cl216 hu p16
    let p25 := of_not_ne (fun hu => cl22 p23 p24 hu)
    let p26 := fun hu => cl226 p25 hu
    cl114 p20 p21 p26
  have cl458 : col 32 = 2 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl311 a1 hu
    let p1 := fun hu => cl314 a1 hu
    let p2 := fun hu => cl373 hu a0
    let p3 := of_not_ne (fun hu => cl118 p1 hu p2)
    let p4 := fun hu => cl324 hu p3
    let p5 := fun hu => cl299 hu a1
    let p6 := fun hu => cl387 hu
    let p7 := fun hu => cl317 a1 hu
    let p8 := fun hu => cl456 hu p7
    let p9 := of_not_ne (fun hu => cl10 p6 hu p8)
    let p10 := fun hu => cl183 p9 hu
    let p11 := of_not_ne (fun hu => cl62 p5 p10 hu)
    let p12 := fun hu => cl304 p11 hu
    let p13 := of_not_ne (fun hu => cl74 hu p4 p12)
    let p14 := fun hu => cl206 hu p13
    let p15 := fun hu => cl211 hu a0
    let p16 := of_not_ne (fun hu => cl18 p14 hu p15)
    let p17 := fun hu => cl213 p16 hu
    let p18 := fun hu => cl320 p13 hu
    let p19 := fun hu => cl388 hu
    let p20 := fun hu => cl298 p11 hu
    let p21 := of_not_ne (fun hu => cl66 p19 hu p20)
    let p22 := fun hu => cl309 p21 hu
    let p23 := of_not_ne (fun hu => cl94 p18 p22 hu)
    let p24 := fun hu => cl352 p23 hu
    let p25 := of_not_ne (fun hu => cl138 hu p17 p24)
    let p26 := fun hu => cl359 hu p25
    let p27 := fun hu => cl186 p9 hu
    let p28 := of_not_ne (fun hu => cl142 p7 p27 hu)
    let p29 := fun hu => cl364 hu p28
    let p30 := of_not_ne (fun hu => cl106 p26 hu p29)
    let p31 := fun hu => cl336 hu p30
    let p32 := of_not_ne (fun hu => cl457 p23 hu p17 a1)
    let p33 := fun hu => cl287 p32 hu
    let p34 := fun hu => cl345 hu p3
    let p35 := of_not_ne (fun hu => cl90 p33 p34 hu)
    let p36 := fun hu => cl334 hu p35
    cl82 p0 p31 p36
  have cl459 : col 0 = 2 → col 31 ≠ 0 → col 7 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl160 a0 hu
    let p1 := of_not_ne (fun hu => cl30 hu a2 p0)
    let p2 := fun hu => cl242 p1 hu
    let p3 := fun hu => cl166 a0 hu
    let p4 := of_not_ne (fun hu => cl126 a1 hu p3)
    let p5 := fun hu => cl375 p4 hu
    cl146 p2 p5 a3
  have cl460 : col 7 = 0 → col 0 ≠ 2 → col 3 = 0 → col 9 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl158 hu a0
    let p1 := of_not_ne (fun hu => cl2 p0 hu a1)
    let p2 := fun hu => cl165 p1 hu
    let p3 := fun hu => cl242 a0 hu
    let p4 := of_not_ne (fun hu => cl146 p3 hu a4)
    let p5 := fun hu => cl330 hu p4
    cl428 a2 p2 p5 a3 p0
  have cl461 : col 3 = 0 → col 9 ≠ 1 → col 7 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl200 a0 hu
    let p1 := fun hu => cl188 a0 hu
    let p2 := fun hu => cl197 a0 hu
    let p3 := fun hu => cl459 hu p2 a2 a3
    let p4 := fun hu => cl460 hu p3 a0 a1 a3
    let p5 := of_not_ne (fun hu => cl30 p4 a2 hu)
    let p6 := fun hu => cl238 p5 hu
    let p7 := of_not_ne (fun hu => cl34 p1 hu p6)
    let p8 := fun hu => cl246 p7 hu
    let p9 := fun hu => cl191 a0 hu
    let p10 := fun hu => cl433 hu p9 a1 a3
    let p11 := of_not_ne (fun hu => cl102 hu p8 p10)
    let p12 := fun hu => cl161 hu p11
    let p13 := of_not_ne (fun hu => cl2 p12 hu p3)
    let p14 := fun hu => cl168 p13 hu
    let p15 := fun hu => cl251 hu p11
    let p16 := of_not_ne (fun hu => cl38 p15 a1 hu)
    let p17 := fun hu => cl256 p16 hu
    cl134 p0 p14 p17
  have cl462 : col 14 = 0 → col 32 = 1 → col 17 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl378 a1 hu
    let p1 := fun hu => cl290 a0 hu
    let p2 := fun hu => cl393 hu
    let p3 := of_not_ne (fun hu => cl110 p1 p2 hu)
    let p4 := fun hu => cl367 p3 hu
    let p5 := of_not_ne (fun hu => cl150 hu p0 p4)
    let p6 := fun hu => cl260 hu p5
    let p7 := fun hu => cl287 a0 hu
    let p8 := fun hu => cl314 a2 hu
    let p9 := fun hu => cl372 hu a1
    let p10 := of_not_ne (fun hu => cl118 p8 p9 hu)
    let p11 := fun hu => cl346 hu p10
    let p12 := of_not_ne (fun hu => cl90 p7 hu p11)
    let p13 := fun hu => cl222 hu p12
    let p14 := fun hu => cl266 hu a0
    let p15 := fun hu => cl389 hu
    let p16 := of_not_ne (fun hu => cl46 p14 p15 hu)
    let p17 := fun hu => cl220 hu p16
    let p18 := of_not_ne (fun hu => cl22 hu p13 p17)
    let p19 := fun hu => cl215 p18 hu
    let p20 := fun hu => cl311 a2 hu
    let p21 := fun hu => cl333 hu p12
    let p22 := of_not_ne (fun hu => cl82 p20 p21 hu)
    let p23 := fun hu => cl229 hu p22
    let p24 := of_not_ne (fun hu => cl26 p19 hu p23)
    let p25 := fun hu => cl234 p24 hu
    let p26 := fun hu => cl442 p18 hu
    let p27 := of_not_ne (fun hu => cl138 hu p25 p26)
    let p28 := fun hu => cl212 hu p27
    let p29 := fun hu => cl210 hu a1
    let p30 := of_not_ne (fun hu => cl18 p28 p29 hu)
    let p31 := fun hu => cl205 p30 hu
    let p32 := of_not_ne (fun hu => cl42 p6 hu p31)
    let p33 := fun hu => cl249 hu p32
    let p34 := fun hu => cl240 hu p32
    let p35 := fun hu => cl401 hu p31
    let p36 := fun hu => cl461 hu p33 p34 p35
    let p37 := fun hu => cl359 hu p27
    let p38 := fun hu => cl317 a2 hu
    let p39 := fun hu => cl387 hu
    let p40 := fun hu => cl456 hu p38
    let p41 := of_not_ne (fun hu => cl10 p39 hu p40)
    let p42 := fun hu => cl186 p41 hu
    let p43 := of_not_ne (fun hu => cl142 p38 p42 hu)
    let p44 := fun hu => cl364 hu p43
    let p45 := of_not_ne (fun hu => cl106 p37 hu p44)
    let p46 := fun hu => cl195 hu p45
    let p47 := of_not_ne (fun hu => cl14 p36 p46 hu)
    let p48 := of_not_ne (fun hu => cl432 p47 p33 hu p35)
    let p49 := of_not_ne (fun hu => cl459 p48 hu p34 p35)
    let p50 := fun hu => cl374 p49 hu
    let p51 := of_not_ne (fun hu => cl146 p50 hu p35)
    let p52 := fun hu => cl330 hu p51
    let p53 := fun hu => cl160 p48 hu
    let p54 := of_not_ne (fun hu => cl30 hu p34 p53)
    let p55 := fun hu => cl236 p54 hu
    let p56 := fun hu => cl4 hu p48
    cl427 p47 p52 p33 p55 p56
  have cl463 : col 0 = 2 → col 3 ≠ 0 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl277 hu a2
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl278 p2 hu
    let p4 := fun hu => cl438 a2 hu
    let p5 := of_not_ne (fun hu => cl154 p3 hu p4)
    let p6 := fun hu => cl264 hu p5
    let p7 := fun hu => cl262 hu a2
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl239 hu p8
    let p10 := fun hu => cl160 a0 hu
    let p11 := of_not_ne (fun hu => cl30 p9 hu p10)
    let p12 := fun hu => cl237 p11 hu
    let p13 := fun hu => cl243 p11 hu
    let p14 := fun hu => cl401 hu p7
    let p15 := of_not_ne (fun hu => cl146 hu p13 p14)
    let p16 := fun hu => cl374 hu p15
    let p17 := fun hu => cl166 a0 hu
    let p18 := of_not_ne (fun hu => cl126 p16 hu p17)
    let p19 := fun hu => cl198 hu p18
    let p20 := of_not_ne (fun hu => cl14 a1 p19 hu)
    let p21 := fun hu => cl190 p20 hu
    let p22 := of_not_ne (fun hu => cl34 hu p12 p21)
    let p23 := fun hu => cl245 p22 hu
    let p24 := fun hu => cl329 hu p15
    let p25 := fun hu => cl193 p20 hu
    let p26 := of_not_ne (fun hu => cl78 p24 hu p25)
    let p27 := fun hu => cl327 p26 hu
    let p28 := fun hu => cl163 a0 hu
    cl102 p23 p27 p28
  have cl464 : col 3 ≠ 0 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl277 hu a1
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl278 p2 hu
    let p4 := fun hu => cl438 a1 hu
    let p5 := of_not_ne (fun hu => cl154 p3 hu p4)
    let p6 := fun hu => cl264 hu p5
    let p7 := fun hu => cl262 hu a1
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl239 hu p8
    let p10 := fun hu => cl248 hu p8
    let p11 := fun hu => cl401 hu p7
    let p12 := fun hu => cl463 hu a0 a1
    let p13 := of_not_ne (fun hu => cl437 a0 p10 p11 hu p12)
    let p14 := fun hu => cl238 hu p13
    let p15 := of_not_ne (fun hu => cl30 p9 hu p14)
    let p16 := fun hu => cl159 hu p15
    let p17 := of_not_ne (fun hu => cl2 hu p16 p12)
    let p18 := fun hu => cl243 p15 hu
    let p19 := of_not_ne (fun hu => cl146 hu p18 p11)
    let p20 := fun hu => cl329 hu p19
    let p21 := fun hu => cl37 hu p13
    cl423 p17 a0 p20 p10 p21
  have cl465 : col 32 = 1 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl393 hu
    let p2 := fun hu => cl462 hu a0 a1
    let p3 := fun hu => cl294 hu a0
    let p4 := of_not_ne (fun hu => cl58 p2 p3 hu)
    let p5 := fun hu => cl292 p4 hu
    let p6 := of_not_ne (fun hu => cl110 hu p1 p5)
    let p7 := fun hu => cl365 p6 hu
    let p8 := fun hu => cl378 a0 hu
    let p9 := of_not_ne (fun hu => cl150 p7 p8 hu)
    let p10 := fun hu => cl277 hu p9
    let p11 := of_not_ne (fun hu => cl50 hu p0 p10)
    let p12 := fun hu => cl278 p11 hu
    let p13 := fun hu => cl455 hu
    let p14 := of_not_ne (fun hu => cl154 p12 hu p13)
    let p15 := fun hu => cl264 hu p14
    let p16 := fun hu => cl262 hu p9
    let p17 := of_not_ne (fun hu => cl42 hu p15 p16)
    let p18 := fun hu => cl203 hu p17
    let p19 := fun hu => cl210 hu a0
    let p20 := of_not_ne (fun hu => cl18 p18 p19 hu)
    let p21 := fun hu => cl388 hu
    let p22 := fun hu => cl299 hu a1
    let p23 := fun hu => cl387 hu
    let p24 := fun hu => cl317 a1 hu
    let p25 := fun hu => cl456 hu p24
    let p26 := of_not_ne (fun hu => cl10 p23 hu p25)
    let p27 := fun hu => cl183 p26 hu
    let p28 := of_not_ne (fun hu => cl62 p22 p27 hu)
    let p29 := fun hu => cl298 p28 hu
    let p30 := of_not_ne (fun hu => cl66 p21 hu p29)
    let p31 := fun hu => cl309 p30 hu
    let p32 := of_not_ne (fun hu => cl464 hu p9)
    let p33 := fun hu => cl194 p32 hu
    let p34 := fun hu => cl186 p26 hu
    let p35 := of_not_ne (fun hu => cl142 p24 p34 hu)
    let p36 := fun hu => cl364 hu p35
    let p37 := of_not_ne (fun hu => cl106 p33 hu p36)
    let p38 := fun hu => cl360 p37 hu
    let p39 := fun hu => cl457 hu p2 p38 a1
    let p40 := of_not_ne (fun hu => cl94 hu p31 p39)
    let p41 := fun hu => cl350 p40 hu
    let p42 := of_not_ne (fun hu => cl138 p41 p38 hu)
    cl214 p20 p42
  have cl466 : col 34 ≠ 1 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl465 hu a1
    let p1 := fun hu => cl458 hu a1
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl209 hu p2
    let p4 := fun hu => cl388 hu
    let p5 := fun hu => cl299 hu a1
    let p6 := fun hu => cl387 hu
    let p7 := fun hu => cl317 a1 hu
    let p8 := fun hu => cl456 hu p7
    let p9 := of_not_ne (fun hu => cl10 p6 hu p8)
    let p10 := fun hu => cl183 p9 hu
    let p11 := of_not_ne (fun hu => cl62 p5 p10 hu)
    let p12 := fun hu => cl298 p11 hu
    let p13 := of_not_ne (fun hu => cl66 p4 hu p12)
    let p14 := fun hu => cl309 p13 hu
    let p15 := fun hu => cl293 hu p2
    let p16 := fun hu => cl457 hu p15 a0 a1
    let p17 := of_not_ne (fun hu => cl94 hu p14 p16)
    let p18 := fun hu => cl320 hu p17
    let p19 := fun hu => cl304 p11 hu
    let p20 := of_not_ne (fun hu => cl74 p18 hu p19)
    let p21 := fun hu => cl207 hu p20
    let p22 := fun hu => cl350 p17 hu
    let p23 := of_not_ne (fun hu => cl138 p22 a0 hu)
    let p24 := fun hu => cl214 hu p23
    cl18 p3 p21 p24
  have cl467 : col 0 ≠ 2 → col 17 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl465 hu a1
    let p1 := fun hu => cl458 hu a1
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl377 p2 hu
    let p4 := of_not_ne (fun hu => cl466 hu a1)
    let p5 := fun hu => cl360 hu p4
    let p6 := fun hu => cl317 a1 hu
    let p7 := fun hu => cl387 hu
    let p8 := fun hu => cl456 hu p6
    let p9 := of_not_ne (fun hu => cl10 p7 hu p8)
    let p10 := fun hu => cl186 p9 hu
    let p11 := of_not_ne (fun hu => cl142 p6 p10 hu)
    let p12 := fun hu => cl364 hu p11
    let p13 := of_not_ne (fun hu => cl106 hu p5 p12)
    let p14 := fun hu => cl194 hu p13
    let p15 := fun hu => cl464 p14 hu
    let p16 := of_not_ne (fun hu => cl150 p3 hu p15)
    let p17 := fun hu => cl261 hu p16
    let p18 := fun hu => cl209 hu p2
    let p19 := fun hu => cl213 hu p4
    let p20 := of_not_ne (fun hu => cl18 p18 p19 hu)
    let p21 := fun hu => cl205 p20 hu
    let p22 := of_not_ne (fun hu => cl42 hu p17 p21)
    let p23 := fun hu => cl239 hu p22
    let p24 := fun hu => cl248 hu p22
    let p25 := fun hu => cl401 hu p21
    let p26 := of_not_ne (fun hu => cl437 p14 p24 p25 hu a0)
    let p27 := fun hu => cl238 hu p26
    let p28 := of_not_ne (fun hu => cl30 p23 hu p27)
    let p29 := fun hu => cl159 hu p28
    let p30 := of_not_ne (fun hu => cl2 hu p29 a0)
    let p31 := fun hu => cl243 p28 hu
    let p32 := of_not_ne (fun hu => cl146 hu p31 p25)
    let p33 := fun hu => cl329 hu p32
    let p34 := fun hu => cl37 hu p26
    cl423 p30 p14 p33 p24 p34
  have cl468 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl465 hu a0
    let p1 := fun hu => cl458 hu a0
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl377 p2 hu
    let p4 := of_not_ne (fun hu => cl466 hu a0)
    let p5 := fun hu => cl360 hu p4
    let p6 := fun hu => cl317 a0 hu
    let p7 := fun hu => cl387 hu
    let p8 := fun hu => cl456 hu p6
    let p9 := of_not_ne (fun hu => cl10 p7 hu p8)
    let p10 := fun hu => cl186 p9 hu
    let p11 := of_not_ne (fun hu => cl142 p6 p10 hu)
    let p12 := fun hu => cl364 hu p11
    let p13 := of_not_ne (fun hu => cl106 hu p5 p12)
    let p14 := fun hu => cl194 hu p13
    let p15 := fun hu => cl464 p14 hu
    let p16 := of_not_ne (fun hu => cl150 p3 hu p15)
    let p17 := fun hu => cl261 hu p16
    let p18 := fun hu => cl209 hu p2
    let p19 := fun hu => cl213 hu p4
    let p20 := of_not_ne (fun hu => cl18 p18 p19 hu)
    let p21 := fun hu => cl205 p20 hu
    let p22 := of_not_ne (fun hu => cl42 hu p17 p21)
    let p23 := fun hu => cl239 hu p22
    let p24 := of_not_ne (fun hu => cl467 hu a0)
    let p25 := fun hu => cl160 p24 hu
    let p26 := of_not_ne (fun hu => cl30 p23 hu p25)
    let p27 := fun hu => cl237 p26 hu
    let p28 := fun hu => cl243 p26 hu
    let p29 := fun hu => cl401 hu p21
    let p30 := of_not_ne (fun hu => cl146 hu p28 p29)
    let p31 := fun hu => cl374 hu p30
    let p32 := fun hu => cl166 p24 hu
    let p33 := of_not_ne (fun hu => cl126 p31 hu p32)
    let p34 := fun hu => cl198 hu p33
    let p35 := of_not_ne (fun hu => cl14 p14 p34 hu)
    let p36 := fun hu => cl190 p35 hu
    let p37 := of_not_ne (fun hu => cl34 hu p27 p36)
    let p38 := fun hu => cl245 p37 hu
    let p39 := fun hu => cl329 hu p30
    let p40 := fun hu => cl193 p35 hu
    let p41 := of_not_ne (fun hu => cl78 p39 hu p40)
    let p42 := fun hu => cl327 p41 hu
    let p43 := fun hu => cl163 p24 hu
    cl102 p38 p42 p43
  have cl469 : col 7 = 1 → col 36 ≠ 2 → col 0 = 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl237 a0 hu
    let p1 := fun hu => cl243 a0 hu
    let p2 := of_not_ne (fun hu => cl146 hu p1 a1)
    let p3 := fun hu => cl374 hu p2
    let p4 := fun hu => cl166 a2 hu
    let p5 := of_not_ne (fun hu => cl126 p3 hu p4)
    let p6 := fun hu => cl198 hu p5
    let p7 := of_not_ne (fun hu => cl14 a3 p6 hu)
    let p8 := fun hu => cl190 p7 hu
    let p9 := of_not_ne (fun hu => cl34 hu p0 p8)
    let p10 := fun hu => cl245 p9 hu
    let p11 := fun hu => cl329 hu p2
    let p12 := fun hu => cl193 p7 hu
    let p13 := of_not_ne (fun hu => cl78 p11 hu p12)
    let p14 := fun hu => cl327 p13 hu
    let p15 := fun hu => cl163 a2 hu
    cl102 p10 p14 p15
  have cl470 : col 14 = 1 → col 22 ≠ 2 → col 29 ≠ 1 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl288 a0 hu
    let p1 := of_not_ne (fun hu => cl90 hu p0 a1)
    let p2 := fun hu => cl344 p1 hu
    let p3 := fun hu => cl294 a0 hu
    let p4 := of_not_ne (fun hu => cl130 a3 p3 hu)
    let p5 := fun hu => cl373 hu p4
    cl118 p2 a2 p5
  have cl471 : col 36 ≠ 2 → col 0 = 2 → col 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl469 hu a0 a1 a2
    let p1 := fun hu => cl160 a1 hu
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl242 p2 hu
    let p4 := of_not_ne (fun hu => cl146 p3 hu a0)
    let p5 := fun hu => cl330 hu p4
    let p6 := fun hu => cl258 hu p4
    let p7 := fun hu => cl236 p2 hu
    let p8 := fun hu => cl4 hu a1
    let p9 := fun hu => cl427 hu p5 p6 p7 p8
    let p10 := of_not_ne (fun hu => cl14 a2 hu p9)
    let p11 := fun hu => cl195 p10 hu
    let p12 := fun hu => cl239 p2 hu
    let p13 := fun hu => cl201 p10 hu
    let p14 := fun hu => cl169 a1 hu
    let p15 := of_not_ne (fun hu => cl134 hu p13 p14)
    let p16 := fun hu => cl254 hu p15
    let p17 := of_not_ne (fun hu => cl38 p16 p6 hu)
    let p18 := fun hu => cl250 p17 hu
    let p19 := of_not_ne (fun hu => cl42 p12 hu p18)
    let p20 := fun hu => cl264 p19 hu
    let p21 := fun hu => cl440 a2 hu
    let p22 := of_not_ne (fun hu => cl154 hu p20 p21)
    let p23 := fun hu => cl380 hu p22
    let p24 := fun hu => cl387 hu
    let p25 := fun hu => cl456 hu p23
    let p26 := of_not_ne (fun hu => cl10 p24 hu p25)
    let p27 := fun hu => cl186 p26 hu
    let p28 := of_not_ne (fun hu => cl142 p23 p27 hu)
    let p29 := fun hu => cl364 hu p28
    let p30 := of_not_ne (fun hu => cl106 hu p11 p29)
    let p31 := fun hu => cl335 hu p30
    let p32 := fun hu => cl468 hu
    let p33 := fun hu => cl319 hu p28
    let p34 := of_not_ne (fun hu => cl70 p32 hu p33)
    let p35 := fun hu => cl312 p34 hu
    let p36 := of_not_ne (fun hu => cl82 p31 p35 hu)
    let p37 := fun hu => cl334 p36 hu
    let p38 := fun hu => cl315 p34 hu
    let p39 := fun hu => cl261 p19 hu
    let p40 := fun hu => cl464 a2 hu
    let p41 := of_not_ne (fun hu => cl150 hu p39 p40)
    let p42 := fun hu => cl377 hu p41
    let p43 := fun hu => cl470 hu p37 p38 p42
    let p44 := fun hu => cl365 hu p41
    let p45 := fun hu => cl393 hu
    let p46 := of_not_ne (fun hu => cl110 p44 p45 hu)
    let p47 := fun hu => cl292 hu p46
    let p48 := of_not_ne (fun hu => cl58 hu p43 p47)
    let p49 := fun hu => cl287 p48 hu
    let p50 := of_not_ne (fun hu => cl90 p49 hu p37)
    let p51 := fun hu => cl222 hu p50
    let p52 := fun hu => cl266 hu p48
    let p53 := fun hu => cl389 hu
    let p54 := of_not_ne (fun hu => cl46 p52 p53 hu)
    let p55 := fun hu => cl220 hu p54
    let p56 := of_not_ne (fun hu => cl22 hu p51 p55)
    let p57 := fun hu => cl215 p56 hu
    let p58 := fun hu => cl229 hu p36
    let p59 := of_not_ne (fun hu => cl26 p57 hu p58)
    let p60 := fun hu => cl359 p30 hu
    let p61 := fun hu => cl442 p56 hu
    let p62 := of_not_ne (fun hu => cl138 p60 hu p61)
    cl234 p59 p62
  have cl472 : col 6 = 1 → col 5 = 0 → col 32 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl234 a0 hu
    let p1 := fun hu => cl442 a1 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl350 hu p2
    let p4 := fun hu => cl224 a1 hu
    let p5 := fun hu => cl394 hu
    let p6 := of_not_ne (fun hu => cl114 p4 p5 hu)
    let p7 := fun hu => cl370 p6 hu
    let p8 := fun hu => cl405 hu p7
    let p9 := of_not_ne (fun hu => cl94 p3 p8 hu)
    let p10 := fun hu => cl212 hu p2
    let p11 := of_not_ne (fun hu => cl18 p10 hu a3)
    let p12 := fun hu => cl207 p11 hu
    let p13 := fun hu => cl466 p0 hu
    let p14 := of_not_ne (fun hu => cl446 p9 hu p12 p13)
    let p15 := fun hu => cl210 p11 hu
    let p16 := of_not_ne (fun hu => cl130 a2 p15 hu)
    cl373 p14 p16
  have cl473 : col 34 = 0 → col 23 ≠ 1 → col 32 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl350 hu a0
    let p1 := of_not_ne (fun hu => cl94 p0 a1 hu)
    let p2 := fun hu => cl212 hu a0
    let p3 := of_not_ne (fun hu => cl18 p2 hu a3)
    let p4 := fun hu => cl207 p3 hu
    let p5 := fun hu => cl139 a0 hu
    let p6 := fun hu => cl466 p5 hu
    let p7 := of_not_ne (fun hu => cl446 p1 hu p4 p6)
    let p8 := fun hu => cl210 p3 hu
    let p9 := of_not_ne (fun hu => cl130 a2 p8 hu)
    cl373 p7 p9
  have cl474 : col 3 = 1 → col 19 ≠ 2 → col 9 ≠ 2 → col 33 ≠ 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl201 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu p0 a3)
    let p2 := fun hu => cl254 hu p1
    let p3 := of_not_ne (fun hu => cl38 p2 hu a2)
    let p4 := fun hu => cl192 a0 hu
    let p5 := of_not_ne (fun hu => cl78 hu p4 a1)
    let p6 := fun hu => cl326 p5 hu
    let p7 := of_not_ne (fun hu => cl102 p6 hu a4)
    cl252 p3 p7
  have cl475 : col 34 = 1 → col 14 = 0 → col 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl234 hu a0
    let p1 := fun hu => cl360 hu a0
    let p2 := of_not_ne (fun hu => cl106 hu p1 a2)
    let p3 := fun hu => cl335 hu p2
    let p4 := fun hu => cl468 hu
    let p5 := fun hu => cl362 p2 hu
    let p6 := fun hu => cl387 hu
    let p7 := fun hu => cl456 hu p5
    let p8 := of_not_ne (fun hu => cl10 p6 hu p7)
    let p9 := fun hu => cl186 p8 hu
    let p10 := of_not_ne (fun hu => cl142 p5 p9 hu)
    let p11 := fun hu => cl319 hu p10
    let p12 := of_not_ne (fun hu => cl70 p4 hu p11)
    let p13 := fun hu => cl312 p12 hu
    let p14 := of_not_ne (fun hu => cl82 p3 p13 hu)
    let p15 := fun hu => cl229 hu p14
    let p16 := of_not_ne (fun hu => cl26 hu p0 p15)
    let p17 := fun hu => cl215 hu p16
    let p18 := fun hu => cl287 a1 hu
    let p19 := fun hu => cl334 p14 hu
    let p20 := of_not_ne (fun hu => cl90 p18 hu p19)
    let p21 := fun hu => cl222 hu p20
    let p22 := fun hu => cl266 hu a1
    let p23 := fun hu => cl389 hu
    let p24 := of_not_ne (fun hu => cl46 p22 p23 hu)
    let p25 := fun hu => cl220 hu p24
    cl22 p17 p21 p25
  have cl477 : col 6 = 2 → col 34 ≠ 1 → col 32 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl232 a0 hu
    let p1 := fun hu => cl405 hu p0
    let p2 := fun hu => cl473 hu p1 a2 a3
    let p3 := fun hu => cl235 a0 hu
    cl138 p2 a1 p3
  have cl478 : col 35 ≠ 2 → col 35 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl387 hu
    let p1 := of_not_ne (fun hu => cl142 a1 hu a0)
    let p2 := fun hu => cl186 hu p1
    let p3 := fun hu => cl456 hu a1
    cl10 p0 p2 p3
  have cl479 : col 20 = 1 → col 26 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl468 hu
    let p1 := fun hu => cl312 hu a0
    let p2 := of_not_ne (fun hu => cl70 p0 p1 hu)
    let p3 := fun hu => cl319 p2 hu
    let p4 := fun hu => cl336 a0 hu
    let p5 := of_not_ne (fun hu => cl106 hu p4 a1)
    let p6 := fun hu => cl362 p5 hu
    cl478 p3 p6
  have cl480 : col 34 = 2 → col 14 = 0 → col 20 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl442 hu a0
    let p1 := fun hu => cl287 a1 hu
    let p2 := fun hu => cl441 hu a0 a2
    let p3 := of_not_ne (fun hu => cl90 p1 hu p2)
    let p4 := fun hu => cl222 hu p3
    let p5 := fun hu => cl266 hu a1
    let p6 := fun hu => cl389 hu
    let p7 := of_not_ne (fun hu => cl46 p5 p6 hu)
    let p8 := fun hu => cl220 hu p7
    cl22 p0 p4 p8
  have cl481 : col 14 = 0 → col 26 ≠ 2 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl475 hu a0 a1
    let p1 := fun hu => cl479 hu a1
    let p2 := fun hu => cl480 hu a0 p1
    let p3 := of_not_ne (fun hu => cl138 hu p0 p2)
    let p4 := fun hu => cl233 hu p3
    let p5 := fun hu => cl293 a0 hu
    let p6 := fun hu => cl477 hu p0 p5 a2
    let p7 := of_not_ne (fun hu => cl26 p4 hu p6)
    let p8 := fun hu => cl472 p7 hu p5 a2
    let p9 := fun hu => cl216 hu p7
    let p10 := fun hu => cl266 hu a0
    let p11 := fun hu => cl389 hu
    let p12 := of_not_ne (fun hu => cl46 p10 p11 hu)
    let p13 := fun hu => cl220 hu p12
    cl22 p8 p9 p13
  have cl482 : col 5 = 0 → col 34 ≠ 2 → col 26 ≠ 2 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl479 hu a2
    let p1 := fun hu => cl481 hu a2 a3
    let p2 := of_not_ne (fun hu => cl418 a0 hu p1)
    let p3 := fun hu => cl334 hu p2
    let p4 := of_not_ne (fun hu => cl82 hu p0 p3)
    let p5 := fun hu => cl335 p4 hu
    let p6 := of_not_ne (fun hu => cl106 p5 hu a2)
    let p7 := fun hu => cl360 p6 hu
    let p8 := of_not_ne (fun hu => cl138 hu p7 a1)
    let p9 := fun hu => cl468 hu
    let p10 := of_not_ne (fun hu => cl414 p8 p3 hu p9 p1)
    let p11 := fun hu => cl224 a0 hu
    let p12 := fun hu => cl394 hu
    let p13 := of_not_ne (fun hu => cl114 p11 p12 hu)
    let p14 := fun hu => cl370 p13 hu
    let p15 := fun hu => cl405 hu p14
    let p16 := of_not_ne (fun hu => cl473 p8 p15 hu a3)
    cl371 p10 p16
  have cl483 : col 34 ≠ 1 → col 6 ≠ 1 → col 34 ≠ 2 → col 14 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl138 hu a0 a2)
    let p1 := fun hu => cl350 hu p0
    let p2 := fun hu => cl233 hu p0
    let p3 := of_not_ne (fun hu => cl26 p2 a1 hu)
    let p4 := fun hu => cl232 p3 hu
    let p5 := fun hu => cl405 hu p4
    let p6 := fun hu => cl229 p3 hu
    let p7 := fun hu => cl466 a0 hu
    let p8 := fun hu => cl411 hu p6 a1 p7 a3
    let p9 := fun hu => cl212 hu p0
    let p10 := of_not_ne (fun hu => cl18 p9 hu a4)
    let p11 := fun hu => cl207 p10 hu
    let p12 := fun hu => cl446 hu p8 p11 p7
    cl94 p1 p5 p12
  have cl484 : col 5 = 1 → col 34 ≠ 2 → col 26 ≠ 2 → col 4 ≠ 2 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl393 hu
    let p1 := fun hu => cl481 hu a2 a3
    let p2 := fun hu => cl216 a0 hu
    let p3 := of_not_ne (fun hu => cl483 hu p2 a1 p1 a3)
    let p4 := fun hu => cl360 hu p3
    let p5 := of_not_ne (fun hu => cl106 hu p4 a2)
    let p6 := fun hu => cl335 hu p5
    let p7 := fun hu => cl479 hu a2
    let p8 := of_not_ne (fun hu => cl82 p6 p7 hu)
    let p9 := fun hu => cl334 p8 hu
    let p10 := fun hu => cl468 hu
    let p11 := fun hu => cl313 hu p8
    let p12 := of_not_ne (fun hu => cl70 p10 hu p11)
    let p13 := fun hu => cl315 p12 hu
    let p14 := fun hu => cl213 hu p3
    let p15 := of_not_ne (fun hu => cl18 hu p14 a3)
    let p16 := fun hu => cl209 p15 hu
    let p17 := fun hu => cl470 hu p9 p13 p16
    let p18 := of_not_ne (fun hu => cl58 p1 p17 hu)
    let p19 := fun hu => cl292 p18 hu
    let p20 := of_not_ne (fun hu => cl110 hu p0 p19)
    let p21 := fun hu => cl365 p20 hu
    let p22 := fun hu => cl295 p18 hu
    let p23 := of_not_ne (fun hu => cl130 p16 hu p22)
    let p24 := fun hu => cl378 p23 hu
    cl150 p21 p24 a4
  have cl485 : col 34 = 1 → col 5 = 2 → col 14 ≠ 0 → col 20 ≠ 1 → col 4 ≠ 2 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl393 hu
    let p1 := fun hu => cl223 a1 hu
    let p2 := fun hu => cl468 hu
    let p3 := fun hu => cl234 hu a0
    let p4 := fun hu => cl217 a1 hu
    let p5 := of_not_ne (fun hu => cl26 hu p3 p4)
    let p6 := fun hu => cl227 p5 hu
    let p7 := of_not_ne (fun hu => cl82 p6 a3 hu)
    let p8 := fun hu => cl313 hu p7
    let p9 := of_not_ne (fun hu => cl70 p2 hu p8)
    let p10 := fun hu => cl315 p9 hu
    let p11 := fun hu => cl213 hu a0
    let p12 := of_not_ne (fun hu => cl18 hu p11 a4)
    let p13 := fun hu => cl209 p12 hu
    let p14 := fun hu => cl470 hu p1 p10 p13
    let p15 := of_not_ne (fun hu => cl58 a2 p14 hu)
    let p16 := fun hu => cl292 p15 hu
    let p17 := of_not_ne (fun hu => cl110 hu p0 p16)
    let p18 := fun hu => cl365 p17 hu
    let p19 := fun hu => cl295 p15 hu
    let p20 := of_not_ne (fun hu => cl130 p13 hu p19)
    let p21 := fun hu => cl378 p20 hu
    cl150 p18 p21 a5
  have cl486 : col 34 ≠ 2 → col 26 ≠ 2 → col 4 ≠ 2 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl481 hu a1 a2
    let p1 := fun hu => cl482 hu a0 a1 a2
    let p2 := fun hu => cl484 hu a0 a1 a2 a3
    let p3 := of_not_ne (fun hu => cl22 p1 p2 hu)
    let p4 := fun hu => cl223 p3 hu
    let p5 := fun hu => cl479 hu a1
    let p6 := fun hu => cl485 hu p3 p0 p5 a2 a3
    let p7 := fun hu => cl468 hu
    let p8 := of_not_ne (fun hu => cl138 hu p6 a0)
    let p9 := fun hu => cl359 hu p8
    let p10 := fun hu => cl212 hu p8
    let p11 := of_not_ne (fun hu => cl419 hu p6 p0 p7 p9 p10)
    let p12 := fun hu => cl119 p11 hu
    let p13 := fun hu => cl371 p11 hu
    let p14 := fun hu => cl470 hu p4 p12 p13
    let p15 := of_not_ne (fun hu => cl58 p0 p14 hu)
    let p16 := of_not_ne (fun hu => cl18 p10 hu a2)
    let p17 := fun hu => cl210 p16 hu
    let p18 := of_not_ne (fun hu => cl130 p13 p17 hu)
    cl295 p15 p18
  have cl487 : col 14 = 1 → col 32 ≠ 0 → col 22 ≠ 2 → col 20 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl468 hu
    let p1 := of_not_ne (fun hu => cl470 a0 a2 hu a1)
    let p2 := fun hu => cl315 hu p1
    let p3 := of_not_ne (fun hu => cl70 p0 p2 hu)
    let p4 := fun hu => cl288 a0 hu
    let p5 := of_not_ne (fun hu => cl90 hu p4 a2)
    let p6 := fun hu => cl332 hu p5
    let p7 := of_not_ne (fun hu => cl82 p6 a3 hu)
    cl313 p3 p7
  have cl488 : col 32 ≠ 0 → col 22 ≠ 2 → col 14 ≠ 0 → col 20 ≠ 1 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl393 hu
    let p1 := fun hu => cl487 hu a0 a1 a3
    let p2 := of_not_ne (fun hu => cl58 a2 p1 hu)
    let p3 := fun hu => cl292 p2 hu
    let p4 := of_not_ne (fun hu => cl110 hu p0 p3)
    let p5 := fun hu => cl365 p4 hu
    let p6 := fun hu => cl295 p2 hu
    let p7 := of_not_ne (fun hu => cl130 a0 hu p6)
    let p8 := fun hu => cl378 p7 hu
    cl150 p5 p8 a4
  have cl489 : col 0 = 2 → col 3 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl468 hu
    let p1 := of_not_ne (fun hu => cl471 hu a0 a1)
    let p2 := fun hu => cl331 hu p1
    let p3 := fun hu => cl259 hu p1
    let p4 := fun hu => cl169 a0 hu
    let p5 := fun hu => cl163 a0 hu
    let p6 := fun hu => cl474 hu p2 p3 p4 p5
    let p7 := of_not_ne (fun hu => cl14 a1 p6 hu)
    let p8 := fun hu => cl196 p7 hu
    let p9 := of_not_ne (fun hu => cl401 p1 hu)
    let p10 := fun hu => cl205 hu p9
    let p11 := fun hu => cl464 a1 hu
    let p12 := of_not_ne (fun hu => cl486 hu p8 p10 p11)
    let p13 := fun hu => cl479 hu p8
    let p14 := fun hu => cl441 hu p12 p13
    let p15 := fun hu => cl481 hu p8 p10
    let p16 := of_not_ne (fun hu => cl488 hu p14 p15 p13 p11)
    let p17 := fun hu => cl371 hu p16
    let p18 := fun hu => cl209 hu p16
    let p19 := fun hu => cl417 p12 hu p0 p18
    let p20 := of_not_ne (fun hu => cl118 p17 hu p19)
    let p21 := fun hu => cl315 hu p20
    let p22 := of_not_ne (fun hu => cl70 p0 p21 hu)
    let p23 := fun hu => cl141 hu p12
    let p24 := of_not_ne (fun hu => cl419 p17 p23 p15 p0 hu p18)
    let p25 := fun hu => cl335 hu p24
    let p26 := of_not_ne (fun hu => cl82 p25 p13 hu)
    cl313 p22 p26
  have cl490 : col 34 = 2 → col 32 = 0 → col 14 ≠ 0 → col 20 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl141 hu a0
    let p1 := fun hu => cl466 p0 hu
    let p2 := fun hu => cl371 hu a1
    let p3 := fun hu => cl209 hu a1
    let p4 := fun hu => cl214 hu a0
    let p5 := of_not_ne (fun hu => cl18 p3 hu p4)
    let p6 := fun hu => cl207 p5 hu
    let p7 := fun hu => cl352 hu a0
    let p8 := fun hu => cl415 hu p6 p7 p1
    let p9 := of_not_ne (fun hu => cl118 p2 hu p8)
    let p10 := fun hu => cl315 hu p9
    let p11 := of_not_ne (fun hu => cl70 p1 p10 hu)
    let p12 := of_not_ne (fun hu => cl419 p2 p0 a2 p1 hu p3)
    let p13 := fun hu => cl335 hu p12
    let p14 := of_not_ne (fun hu => cl82 p13 a3 hu)
    cl313 p11 p14
  have cl491 : col 32 = 0 → col 14 ≠ 0 → col 26 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl377 a0 hu
    let p1 := fun hu => cl464 a3 hu
    let p2 := of_not_ne (fun hu => cl150 p0 hu p1)
    let p3 := fun hu => cl261 hu p2
    let p4 := fun hu => cl479 hu a2
    let p5 := fun hu => cl490 hu a0 a1 p4
    let p6 := of_not_ne (fun hu => cl486 p5 a2 hu p1)
    let p7 := fun hu => cl205 p6 hu
    let p8 := of_not_ne (fun hu => cl42 hu p3 p7)
    let p9 := fun hu => cl239 hu p8
    let p10 := fun hu => cl248 hu p8
    let p11 := fun hu => cl401 hu p7
    let p12 := fun hu => cl489 hu a3
    let p13 := of_not_ne (fun hu => cl437 a3 p10 p11 hu p12)
    let p14 := fun hu => cl238 hu p13
    let p15 := of_not_ne (fun hu => cl30 p9 hu p14)
    let p16 := fun hu => cl159 hu p15
    let p17 := of_not_ne (fun hu => cl2 hu p16 p12)
    let p18 := fun hu => cl243 p15 hu
    let p19 := of_not_ne (fun hu => cl146 hu p18 p11)
    let p20 := fun hu => cl329 hu p19
    let p21 := fun hu => cl37 hu p13
    cl423 p17 a3 p20 p10 p21
  have cl492 : col 14 ≠ 0 → col 26 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl491 hu a0 a1 a2
    let p1 := fun hu => cl479 hu a1
    let p2 := fun hu => cl464 a2 hu
    let p3 := of_not_ne (fun hu => cl488 p0 hu a0 p1 p2)
    let p4 := fun hu => cl289 hu p3
    let p5 := of_not_ne (fun hu => cl58 a0 hu p4)
    let p6 := fun hu => cl294 p5 hu
    let p7 := fun hu => cl441 p3 hu p1
    let p8 := of_not_ne (fun hu => cl486 p7 a1 hu p2)
    let p9 := fun hu => cl211 p8 hu
    cl130 p0 p6 p9
  have cl493 : col 26 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl492 hu a0 a1)
    let p1 := of_not_ne (fun hu => cl481 p0 a0 hu)
    let p2 := fun hu => cl205 p1 hu
    let p3 := fun hu => cl401 hu p2
    let p4 := fun hu => cl475 hu p0 a0
    let p5 := fun hu => cl479 hu a0
    let p6 := fun hu => cl480 hu p0 p5
    let p7 := of_not_ne (fun hu => cl138 hu p4 p6)
    let p8 := fun hu => cl359 hu p7
    let p9 := of_not_ne (fun hu => cl106 p8 hu a0)
    let p10 := fun hu => cl195 hu p9
    let p11 := of_not_ne (fun hu => cl14 a1 p10 hu)
    let p12 := fun hu => cl190 p11 hu
    let p13 := fun hu => cl489 hu a1
    let p14 := of_not_ne (fun hu => cl437 a1 hu p3 p12 p13)
    let p15 := of_not_ne (fun hu => cl432 p11 hu p13 p3)
    cl39 p14 p15
  have cl495 : col 9 = 1 → col 36 ≠ 2 → col 7 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl258 a0 hu
    let p1 := of_not_ne (fun hu => cl146 hu p0 a1)
    let p2 := fun hu => cl329 hu p1
    let p3 := fun hu => cl39 hu a0
    let p4 := fun hu => cl489 hu a3
    let p5 := of_not_ne (fun hu => cl437 a3 p3 a1 hu p4)
    let p6 := fun hu => cl37 hu p5
    let p7 := fun hu => cl402 a0 hu p2 p6
    let p8 := fun hu => cl242 hu p1
    let p9 := of_not_ne (fun hu => cl30 p8 hu a2)
    let p10 := fun hu => cl159 hu p9
    cl2 p7 p10 p4
  have cl496 : col 36 ≠ 2 → col 10 = 2 → col 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl241 hu a1
    let p1 := fun hu => cl495 hu a0 p0 a2
    let p2 := fun hu => cl250 hu a1
    let p3 := of_not_ne (fun hu => cl38 hu p1 p2)
    let p4 := fun hu => cl251 p3 hu
    let p5 := fun hu => cl257 p3 hu
    let p6 := of_not_ne (fun hu => cl146 p5 hu a0)
    let p7 := fun hu => cl243 hu p6
    let p8 := of_not_ne (fun hu => cl30 hu p7 p0)
    let p9 := fun hu => cl158 hu p8
    let p10 := fun hu => cl489 hu a2
    let p11 := of_not_ne (fun hu => cl2 p9 hu p10)
    let p12 := fun hu => cl162 p11 hu
    let p13 := fun hu => cl236 p8 hu
    let p14 := of_not_ne (fun hu => cl493 hu a2)
    let p15 := fun hu => cl196 hu p14
    let p16 := of_not_ne (fun hu => cl14 a2 hu p15)
    let p17 := fun hu => cl189 p16 hu
    let p18 := of_not_ne (fun hu => cl34 p13 p17 hu)
    let p19 := fun hu => cl247 p18 hu
    cl102 p4 p12 p19
  have cl497 : col 10 = 2 → col 3 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl493 hu a1)
    let p1 := fun hu => cl196 hu p0
    let p2 := of_not_ne (fun hu => cl14 a1 hu p1)
    let p3 := fun hu => cl189 p2 hu
    let p4 := of_not_ne (fun hu => cl496 hu a0 a1)
    let p5 := fun hu => cl331 hu p4
    let p6 := fun hu => cl250 hu a0
    let p7 := fun hu => cl395 hu a1 p4
    let p8 := of_not_ne (fun hu => cl474 p2 p5 p6 p7 hu)
    let p9 := fun hu => cl247 hu p8
    let p10 := of_not_ne (fun hu => cl34 hu p3 p9)
    let p11 := fun hu => cl236 hu p10
    let p12 := fun hu => cl198 p2 hu
    let p13 := fun hu => cl376 hu p4
    let p14 := of_not_ne (fun hu => cl126 hu p12 p13)
    let p15 := fun hu => cl164 hu p14
    let p16 := fun hu => cl489 hu a1
    let p17 := of_not_ne (fun hu => cl2 p15 hu p16)
    let p18 := fun hu => cl159 p17 hu
    let p19 := fun hu => cl241 hu a0
    cl30 p11 p18 p19
  have cl498 : col 6 = 1 → col 4 ≠ 2 → col 5 ≠ 2 → col 32 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl472 a0 hu a3 a1
    let p1 := fun hu => cl216 hu a0
    cl22 p0 p1 a2
  have cl500 : col 3 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl493 hu a0)
    let p1 := fun hu => cl364 p0 hu
    let p2 := of_not_ne (fun hu => cl478 p1 hu)
    let p3 := fun hu => cl380 p2 hu
    let p4 := fun hu => cl440 a0 hu
    let p5 := of_not_ne (fun hu => cl154 p3 hu p4)
    let p6 := fun hu => cl264 hu p5
    let p7 := fun hu => cl497 hu a0
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl239 hu p8
    let p10 := fun hu => cl248 hu p8
    let p11 := fun hu => cl401 hu p7
    let p12 := fun hu => cl489 hu a0
    let p13 := of_not_ne (fun hu => cl437 a0 p10 p11 hu p12)
    let p14 := fun hu => cl238 hu p13
    let p15 := of_not_ne (fun hu => cl30 p9 hu p14)
    let p16 := fun hu => cl159 hu p15
    let p17 := of_not_ne (fun hu => cl2 hu p16 p12)
    let p18 := fun hu => cl196 hu p0
    let p19 := of_not_ne (fun hu => cl14 a0 hu p18)
    let p20 := fun hu => cl201 p19 hu
    let p21 := fun hu => cl495 hu p11 p14 a0
    let p22 := of_not_ne (fun hu => cl38 p10 p21 hu)
    let p23 := fun hu => cl256 p22 hu
    let p24 := of_not_ne (fun hu => cl134 hu p20 p23)
    cl167 p17 p24
  have cl503 : col 8 = 0 → False := fun a0 =>
    let p0 := fun hu => cl188 hu a0
    cl500 p0
  have cl504 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl191 hu a0
    cl500 p0
  have cl505 : col 26 = 0 → False := fun a0 =>
    let p0 := fun hu => cl108 a0 hu
    let p1 := fun hu => cl194 hu a0
    cl493 p0 p1
  have cl506 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl197 hu a0
    cl500 p0
  have cl507 : col 33 = 0 → False := fun a0 =>
    let p0 := fun hu => cl200 hu a0
    cl500 p0
  have cl508 : col 7 = 1 → col 36 ≠ 2 → col 0 ≠ 2 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl243 a0 hu
    let p1 := of_not_ne (fun hu => cl146 hu p0 a1)
    let p2 := fun hu => cl257 hu p1
    let p3 := fun hu => cl159 hu a0
    let p4 := of_not_ne (fun hu => cl2 hu p3 a2)
    let p5 := fun hu => cl504 hu
    let p6 := fun hu => cl237 a0 hu
    let p7 := fun hu => cl402 hu p4 p5 p6
    cl38 p2 p7 a3
  have cl509 : col 36 ≠ 2 → col 0 ≠ 2 → col 10 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl250 hu a2
    let p1 := fun hu => cl508 hu a0 a1 p0
    let p2 := fun hu => cl241 hu a2
    let p3 := of_not_ne (fun hu => cl30 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl497 a2 hu)
    let p5 := of_not_ne (fun hu => cl460 p3 a1 p4 hu a0)
    let p6 := fun hu => cl242 p3 hu
    let p7 := of_not_ne (fun hu => cl146 p6 hu a0)
    cl258 p5 p7
  have cl510 : col 0 ≠ 2 → col 10 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl503 hu
    let p1 := fun hu => cl506 hu
    let p2 := of_not_ne (fun hu => cl509 hu a0 a1)
    let p3 := fun hu => cl376 hu p2
    let p4 := of_not_ne (fun hu => cl126 p1 hu p3)
    let p5 := fun hu => cl165 hu p4
    let p6 := of_not_ne (fun hu => cl2 hu p5 a0)
    let p7 := fun hu => cl158 p6 hu
    let p8 := fun hu => cl241 hu a1
    let p9 := of_not_ne (fun hu => cl30 p7 hu p8)
    let p10 := fun hu => cl237 p9 hu
    let p11 := fun hu => cl161 p6 hu
    let p12 := fun hu => cl504 hu
    let p13 := fun hu => cl331 hu p2
    let p14 := of_not_ne (fun hu => cl78 p12 hu p13)
    let p15 := fun hu => cl327 p14 hu
    let p16 := of_not_ne (fun hu => cl102 p11 p15 hu)
    let p17 := fun hu => cl247 hu p16
    cl34 p0 p10 p17
  have cl511 : col 10 = 2 → False := fun a0 =>
    let p0 := fun hu => cl504 hu
    let p1 := fun hu => cl507 hu
    let p2 := of_not_ne (fun hu => cl510 hu a0)
    let p3 := fun hu => cl169 p2 hu
    let p4 := of_not_ne (fun hu => cl134 p1 hu p3)
    let p5 := fun hu => cl255 hu p4
    let p6 := fun hu => cl250 hu a0
    let p7 := of_not_ne (fun hu => cl38 hu p5 p6)
    let p8 := fun hu => cl251 p7 hu
    let p9 := fun hu => cl163 p2 hu
    let p10 := of_not_ne (fun hu => cl102 p8 hu p9)
    let p11 := fun hu => cl327 hu p10
    let p12 := fun hu => cl257 p7 hu
    let p13 := fun hu => cl506 hu
    let p14 := fun hu => cl166 p2 hu
    let p15 := of_not_ne (fun hu => cl126 p13 hu p14)
    let p16 := fun hu => cl375 p15 hu
    let p17 := of_not_ne (fun hu => cl146 p12 p16 hu)
    let p18 := fun hu => cl331 hu p17
    cl78 p0 p11 p18
  have cl513 : col 4 ≠ 0 → col 6 ≠ 1 → col 4 ≠ 2 → col 32 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl18 a0 hu a2)
    let p1 := fun hu => cl213 p0 hu
    let p2 := fun hu => cl477 hu p1 a3 a2
    let p3 := of_not_ne (fun hu => cl26 hu a1 p2)
    let p4 := fun hu => cl227 p3 hu
    let p5 := of_not_ne (fun hu => cl483 p1 a1 hu a4 a2)
    let p6 := fun hu => cl361 hu p5
    let p7 := fun hu => cl479 hu p6
    let p8 := of_not_ne (fun hu => cl82 p4 p7 hu)
    let p9 := fun hu => cl210 p0 hu
    let p10 := of_not_ne (fun hu => cl130 a3 p9 hu)
    let p11 := fun hu => cl379 p10 hu
    let p12 := of_not_ne (fun hu => cl488 a3 hu a4 p7 p11)
    cl334 p8 p12
  have cl514 : col 10 = 1 → False := fun a0 =>
    let p0 := fun hu => cl249 hu a0
    let p1 := fun hu => cl240 hu a0
    let p2 := fun hu => cl45 a0 hu
    let p3 := fun hu => cl401 hu p2
    let p4 := fun hu => cl461 hu p0 p1 p3
    cl500 p4
  have cl515 : col 10 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl514 hu
    let p1 := fun hu => cl511 hu
    cl42 a0 p0 p1
  have cl516 : col 4 = 0 → False := fun a0 =>
    let p0 := fun hu => cl203 a0 hu
    cl515 p0
  have cl519 : col 37 = 0 → False := fun a0 =>
    let p0 := fun hu => cl260 hu a0
    cl515 p0
  have cl523 : col 4 ≠ 2 → col 32 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl516 hu
    let p1 := of_not_ne (fun hu => cl513 p0 hu a0 a1 a2)
    let p2 := of_not_ne (fun hu => cl498 p1 a0 hu a1)
    let p3 := fun hu => cl228 p1 hu
    let p4 := of_not_ne (fun hu => cl18 p0 hu a0)
    let p5 := fun hu => cl210 p4 hu
    let p6 := of_not_ne (fun hu => cl130 a1 p5 hu)
    let p7 := fun hu => cl379 p6 hu
    let p8 := of_not_ne (fun hu => cl488 a1 hu a2 p3 p7)
    cl223 p2 p8
  have cl524 : col 32 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl394 hu
    let p1 := of_not_ne (fun hu => cl523 hu a0 a1)
    let p2 := fun hu => cl211 p1 hu
    let p3 := of_not_ne (fun hu => cl130 a0 hu p2)
    let p4 := fun hu => cl294 hu p3
    let p5 := of_not_ne (fun hu => cl58 a1 p4 hu)
    let p6 := fun hu => cl289 p5 hu
    let p7 := fun hu => cl418 hu p6 a1
    let p8 := fun hu => cl468 hu
    let p9 := fun hu => cl505 hu
    let p10 := fun hu => cl516 hu
    let p11 := fun hu => cl519 hu
    let p12 := fun hu => cl378 p3 hu
    let p13 := of_not_ne (fun hu => cl150 p11 p12 hu)
    let p14 := fun hu => cl412 hu p8 p9 p10 p13
    let p15 := of_not_ne (fun hu => cl419 hu p14 a1 p8 p9 p10)
    let p16 := fun hu => cl344 hu p15
    let p17 := of_not_ne (fun hu => cl90 p16 hu p6)
    let p18 := fun hu => cl222 hu p17
    let p19 := of_not_ne (fun hu => cl22 p7 p18 hu)
    let p20 := fun hu => cl226 p19 hu
    let p21 := of_not_ne (fun hu => cl114 hu p0 p20)
    let p22 := fun hu => cl368 p21 hu
    let p23 := fun hu => cl214 p1 hu
    let p24 := of_not_ne (fun hu => cl138 hu p14 p23)
    let p25 := fun hu => cl233 hu p24
    let p26 := fun hu => cl217 p19 hu
    let p27 := of_not_ne (fun hu => cl26 p25 hu p26)
    let p28 := fun hu => cl231 p27 hu
    let p29 := fun hu => cl350 hu p24
    let p30 := fun hu => cl323 hu p15
    let p31 := fun hu => cl208 p1 hu
    let p32 := of_not_ne (fun hu => cl74 p30 hu p31)
    let p33 := fun hu => cl321 p32 hu
    let p34 := of_not_ne (fun hu => cl94 p29 p33 hu)
    let p35 := fun hu => cl349 p34 hu
    cl122 p22 p28 p35
  have cl525 : col 29 ≠ 0 → col 14 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl505 hu
    let p1 := fun hu => cl468 hu
    let p2 := fun hu => cl516 hu
    let p3 := of_not_ne (fun hu => cl419 a0 hu a1 p1 p0 p2)
    let p4 := fun hu => cl360 hu p3
    let p5 := of_not_ne (fun hu => cl106 p0 p4 hu)
    let p6 := fun hu => cl337 hu p5
    let p7 := fun hu => cl234 hu p3
    let p8 := fun hu => cl411 hu p6 p7 p1 a1
    let p9 := of_not_ne (fun hu => cl118 a0 hu p8)
    let p10 := fun hu => cl324 hu p9
    let p11 := fun hu => cl213 hu p3
    let p12 := of_not_ne (fun hu => cl18 p2 p11 hu)
    let p13 := fun hu => cl208 p12 hu
    let p14 := fun hu => cl351 hu p3
    let p15 := of_not_ne (fun hu => cl409 p10 p13 p14 hu)
    let p16 := fun hu => cl315 hu p9
    let p17 := of_not_ne (fun hu => cl70 p1 p16 hu)
    cl301 p15 p17
  have cl526 : col 14 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl525 hu a0)
    let p1 := of_not_ne (fun hu => cl524 hu a0)
    cl371 p0 p1
  have cl529 : col 11 = 0 → False := fun a0 =>
    let p0 := fun hu => cl266 a0 hu
    cl526 p0
  have cl531 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl290 hu a0
    cl526 p0
  have cl532 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl371 hu a0
    let p1 := fun hu => cl293 hu a0
    cl525 p0 p1
  have cl533 : col 11 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl529 hu
    let p1 := fun hu => cl389 hu
    cl46 p0 p1 a0
  have cl534 : col 27 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl531 hu
    let p1 := fun hu => cl393 hu
    cl110 p0 p1 a0
  have cl535 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl220 a0 hu
    cl533 p0
  have cl536 : col 37 = 2 → False := fun a0 =>
    let p0 := fun hu => cl367 hu a0
    cl534 p0
  have cl537 : col 37 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl519 hu
    let p1 := fun hu => cl536 hu
    cl150 p0 a0 p1
  have cl538 : col 32 = 1 → False := fun a0 =>
    let p0 := fun hu => cl378 a0 hu
    cl537 p0
  have cl539 : col 32 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl532 hu
    let p1 := fun hu => cl538 hu
    cl130 p0 p1 a0
  have cl540 : col 4 = 2 → False := fun a0 =>
    let p0 := fun hu => cl211 a0 hu
    cl539 p0
  have cl541 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl373 a0 hu
    cl539 p0
  have cl543 : col 4 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl516 hu
    let p1 := fun hu => cl540 hu
    cl18 p0 a0 p1
  have cl544 : col 6 = 1 → False := fun a0 =>
    let p0 := fun hu => cl216 hu a0
    let p1 := fun hu => cl535 hu
    let p2 := of_not_ne (fun hu => cl22 hu p0 p1)
    let p3 := fun hu => cl532 hu
    let p4 := fun hu => cl540 hu
    cl472 a0 p2 p3 p4
  have cl547 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl361 hu a0
    let p1 := fun hu => cl479 hu p0
    let p2 := fun hu => cl480 a0 hu p1
    let p3 := fun hu => cl490 a0 hu p2 p1
    cl524 p3 p2
  have cl549 : col 18 = 1 → False := fun a0 =>
    let p0 := fun hu => cl207 hu a0
    cl543 p0
  have cl550 : col 34 = 1 → False := fun a0 =>
    let p0 := fun hu => cl213 hu a0
    cl543 p0
  have cl552 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl541 hu
    let p1 := fun hu => cl549 hu
    let p2 := fun hu => cl468 hu
    cl446 a0 p0 p1 p2
  have cl553 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl232 a0 hu
    let p1 := fun hu => cl405 hu p0
    let p2 := fun hu => cl552 hu
    let p3 := of_not_ne (fun hu => cl94 hu p1 p2)
    let p4 := fun hu => cl550 hu
    let p5 := fun hu => cl235 a0 hu
    let p6 := of_not_ne (fun hu => cl138 hu p4 p5)
    cl350 p3 p6
  have cl555 : col 34 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl550 hu
    let p1 := fun hu => cl547 hu
    cl138 a0 p0 p1
  have cl556 : col 6 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl544 hu
    let p1 := fun hu => cl553 hu
    cl26 a0 p0 p1
  have cl559 : False := 
    let p0 := of_not_ne (fun hu => cl556 hu)
    let p1 := of_not_ne (fun hu => cl555 hu)
    cl233 p0 p1
  exact cl559
