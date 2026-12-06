import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27521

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

end PEqualNP.Outside.L_lib_27521

open PEqualNP.Outside.L_lib_27521 in
theorem PEqualNP.Outside.L_lib_27521 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 28), (0, 29), (0, 31), (0, 39), (1, 3), (1, 5), (1, 32), (1, 34), (2, 9), (2, 16), (2, 24), (2, 42), (3, 13), (3, 16), (3, 24), (4, 9), (4, 15), (4, 24), (5, 15), (5, 35), (6, 20), (6, 29), (6, 33), (7, 10), (7, 18), (7, 33), (7, 38), (8, 12), (8, 14), (8, 20), (8, 30), (9, 28), (9, 31), (10, 27), (10, 29), (11, 22), (11, 25), (11, 34), (11, 42), (12, 16), (12, 22), (12, 38), (13, 22), (13, 34), (13, 40), (14, 18), (14, 26), (14, 38), (15, 23), (15, 31), (15, 32), (15, 36), (15, 39), (16, 17), (16, 40), (17, 21), (17, 25), (17, 42), (18, 29), (19, 21), (19, 23), (19, 25), (19, 36), (20, 26), (20, 27), (21, 37), (21, 40), (22, 28), (23, 35), (24, 32), (25, 35), (26, 29), (27, 30), (27, 33), (28, 42), (29, 30), (29, 37), (29, 40), (29, 41), (33, 41), (34, 35), (36, 37), (37, 39), (38, 41)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 0) (col0 29) (col0 n)
  have h : ∀ e ∈ [(0, 28), (0, 29), (0, 31), (0, 39), (1, 3), (1, 5), (1, 32), (1, 34), (2, 9), (2, 16), (2, 24), (2, 42), (3, 13), (3, 16), (3, 24), (4, 9), (4, 15), (4, 24), (5, 15), (5, 35), (6, 20), (6, 29), (6, 33), (7, 10), (7, 18), (7, 33), (7, 38), (8, 12), (8, 14), (8, 20), (8, 30), (9, 28), (9, 31), (10, 27), (10, 29), (11, 22), (11, 25), (11, 34), (11, 42), (12, 16), (12, 22), (12, 38), (13, 22), (13, 34), (13, 40), (14, 18), (14, 26), (14, 38), (15, 23), (15, 31), (15, 32), (15, 36), (15, 39), (16, 17), (16, 40), (17, 21), (17, 25), (17, 42), (18, 29), (19, 21), (19, 23), (19, 25), (19, 36), (20, 26), (20, 27), (21, 37), (21, 40), (22, 28), (23, 35), (24, 32), (25, 35), (26, 29), (27, 30), (27, 33), (28, 42), (29, 30), (29, 37), (29, 40), (29, 41), (33, 41), (34, 35), (36, 37), (37, 39), (38, 41)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 29) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 0 = 0 := perm_left (col0 0) (col0 29)
  have cv0 : col 29 = 1 := perm_right (col0 0) (col0 29) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨e80, h⟩ := peel h
  have ⟨e81, h⟩ := peel h
  have ⟨e82, h⟩ := peel h
  have e83 := (peel h).1
  have cl0 : col 0 ≠ 0 → False := fun h => h cu0
  have cl1 : col 29 ≠ 1 → False := fun h => h cv0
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
  have cl49 : col 11 = 1 → col 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl59 : col 14 = 0 → col 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl65 : col 15 = 1 → col 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl79 : col 19 = 0 → col 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl80 : col 19 = 0 → col 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl81 : col 19 = 1 → col 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl88 : col 21 = 0 → col 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl99 : col 24 = 0 → col 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl105 : col 25 = 1 → col 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl174 : col 0 = 0 → col 28 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl180 : col 0 = 0 → col 31 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl183 : col 0 = 0 → col 39 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl186 : col 1 = 0 → col 3 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl187 : col 1 = 1 → col 3 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl188 : col 1 = 2 → col 3 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl189 : col 1 = 0 → col 5 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl190 : col 1 = 1 → col 5 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl191 : col 1 = 2 → col 5 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl192 : col 1 = 0 → col 32 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl193 : col 1 = 1 → col 32 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl194 : col 1 = 2 → col 32 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl195 : col 1 = 0 → col 34 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl196 : col 1 = 1 → col 34 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl197 : col 1 = 2 → col 34 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl198 : col 2 = 0 → col 9 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl199 : col 2 = 1 → col 9 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl200 : col 2 = 2 → col 9 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl201 : col 2 = 0 → col 16 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl202 : col 2 = 1 → col 16 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl203 : col 2 = 2 → col 16 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl204 : col 2 = 0 → col 24 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl205 : col 2 = 1 → col 24 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl207 : col 2 = 0 → col 42 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl208 : col 2 = 1 → col 42 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl209 : col 2 = 2 → col 42 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl210 : col 3 = 0 → col 13 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl211 : col 3 = 1 → col 13 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl213 : col 3 = 0 → col 16 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl214 : col 3 = 1 → col 16 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl215 : col 3 = 2 → col 16 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl216 : col 3 = 0 → col 24 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl217 : col 3 = 1 → col 24 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl218 : col 3 = 2 → col 24 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl219 : col 4 = 0 → col 9 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl220 : col 4 = 1 → col 9 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl221 : col 4 = 2 → col 9 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl222 : col 4 = 0 → col 15 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl223 : col 4 = 1 → col 15 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl224 : col 4 = 2 → col 15 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl226 : col 4 = 1 → col 24 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl227 : col 4 = 2 → col 24 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl228 : col 5 = 0 → col 15 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl229 : col 5 = 1 → col 15 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl230 : col 5 = 2 → col 15 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl231 : col 5 = 0 → col 35 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl232 : col 5 = 1 → col 35 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl233 : col 5 = 2 → col 35 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl234 : col 6 = 0 → col 20 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl236 : col 6 = 2 → col 20 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl238 : col 6 = 1 → col 29 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl240 : col 6 = 0 → col 33 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl242 : col 6 = 2 → col 33 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl243 : col 7 = 0 → col 10 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl245 : col 7 = 2 → col 10 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl246 : col 7 = 0 → col 18 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl248 : col 7 = 2 → col 18 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl249 : col 7 = 0 → col 33 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl250 : col 7 = 1 → col 33 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl251 : col 7 = 2 → col 33 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl252 : col 7 = 0 → col 38 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl253 : col 7 = 1 → col 38 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl254 : col 7 = 2 → col 38 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl255 : col 8 = 0 → col 12 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl257 : col 8 = 2 → col 12 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl258 : col 8 = 0 → col 14 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl259 : col 8 = 1 → col 14 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl260 : col 8 = 2 → col 14 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl261 : col 8 = 0 → col 20 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl262 : col 8 = 1 → col 20 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl263 : col 8 = 2 → col 20 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl264 : col 8 = 0 → col 30 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl266 : col 8 = 2 → col 30 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl268 : col 9 = 1 → col 28 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl269 : col 9 = 2 → col 28 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl271 : col 9 = 1 → col 31 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl272 : col 9 = 2 → col 31 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl273 : col 10 = 0 → col 27 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl275 : col 10 = 2 → col 27 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl277 : col 10 = 1 → col 29 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl279 : col 11 = 0 → col 22 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl281 : col 11 = 2 → col 22 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl282 : col 11 = 0 → col 25 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl283 : col 11 = 1 → col 25 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl284 : col 11 = 2 → col 25 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl285 : col 11 = 0 → col 34 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl286 : col 11 = 1 → col 34 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl287 : col 11 = 2 → col 34 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl288 : col 11 = 0 → col 42 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl289 : col 11 = 1 → col 42 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl290 : col 11 = 2 → col 42 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl291 : col 12 = 0 → col 16 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl292 : col 12 = 1 → col 16 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl295 : col 12 = 1 → col 22 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl297 : col 12 = 0 → col 38 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl299 : col 12 = 2 → col 38 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl300 : col 13 = 0 → col 22 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl301 : col 13 = 1 → col 22 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl302 : col 13 = 2 → col 22 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl303 : col 13 = 0 → col 34 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl304 : col 13 = 1 → col 34 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl305 : col 13 = 2 → col 34 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl306 : col 13 = 0 → col 40 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl308 : col 13 = 2 → col 40 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl309 : col 14 = 0 → col 18 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl311 : col 14 = 2 → col 18 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl312 : col 14 = 0 → col 26 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl314 : col 14 = 2 → col 26 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl315 : col 14 = 0 → col 38 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl316 : col 14 = 1 → col 38 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl317 : col 14 = 2 → col 38 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl318 : col 15 = 0 → col 23 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl319 : col 15 = 1 → col 23 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl320 : col 15 = 2 → col 23 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl322 : col 15 = 1 → col 31 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl323 : col 15 = 2 → col 31 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl324 : col 15 = 0 → col 32 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl325 : col 15 = 1 → col 32 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl326 : col 15 = 2 → col 32 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl327 : col 15 = 0 → col 36 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl328 : col 15 = 1 → col 36 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl329 : col 15 = 2 → col 36 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl331 : col 15 = 1 → col 39 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl332 : col 15 = 2 → col 39 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl333 : col 16 = 0 → col 17 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl334 : col 16 = 1 → col 17 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl335 : col 16 = 2 → col 17 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl336 : col 16 = 0 → col 40 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl338 : col 16 = 2 → col 40 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl339 : col 17 = 0 → col 21 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl340 : col 17 = 1 → col 21 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl341 : col 17 = 2 → col 21 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl342 : col 17 = 0 → col 25 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl343 : col 17 = 1 → col 25 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl344 : col 17 = 2 → col 25 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl345 : col 17 = 0 → col 42 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl346 : col 17 = 1 → col 42 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl347 : col 17 = 2 → col 42 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl349 : col 18 = 1 → col 29 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl351 : col 19 = 0 → col 21 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl352 : col 19 = 1 → col 21 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl353 : col 19 = 2 → col 21 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl354 : col 19 = 0 → col 23 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl355 : col 19 = 1 → col 23 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl356 : col 19 = 2 → col 23 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl357 : col 19 = 0 → col 25 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl358 : col 19 = 1 → col 25 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl359 : col 19 = 2 → col 25 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl361 : col 19 = 1 → col 36 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl362 : col 19 = 2 → col 36 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl363 : col 20 = 0 → col 26 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl365 : col 20 = 2 → col 26 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl366 : col 20 = 0 → col 27 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl367 : col 20 = 1 → col 27 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl368 : col 20 = 2 → col 27 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl369 : col 21 = 0 → col 37 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl370 : col 21 = 1 → col 37 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl371 : col 21 = 2 → col 37 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl372 : col 21 = 0 → col 40 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl374 : col 21 = 2 → col 40 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl376 : col 22 = 1 → col 28 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl377 : col 22 = 2 → col 28 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl378 : col 23 = 0 → col 35 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl379 : col 23 = 1 → col 35 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl380 : col 23 = 2 → col 35 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl381 : col 24 = 0 → col 32 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl382 : col 24 = 1 → col 32 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl383 : col 24 = 2 → col 32 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl384 : col 25 = 0 → col 35 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl385 : col 25 = 1 → col 35 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl386 : col 25 = 2 → col 35 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl388 : col 26 = 1 → col 29 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl390 : col 27 = 0 → col 30 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl392 : col 27 = 2 → col 30 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl393 : col 27 = 0 → col 33 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl394 : col 27 = 1 → col 33 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl395 : col 27 = 2 → col 33 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl397 : col 28 = 1 → col 42 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl398 : col 28 = 2 → col 42 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl400 : col 29 = 1 → col 30 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl403 : col 29 = 1 → col 37 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl406 : col 29 = 1 → col 40 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl409 : col 29 = 1 → col 41 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl411 : col 33 = 0 → col 41 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl413 : col 33 = 2 → col 41 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl414 : col 34 = 0 → col 35 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl415 : col 34 = 1 → col 35 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl416 : col 34 = 2 → col 35 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl417 : col 36 = 0 → col 37 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl419 : col 36 = 2 → col 37 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl422 : col 37 = 2 → col 39 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl423 : col 38 = 0 → col 41 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl425 : col 38 = 2 → col 41 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl430 : col 28 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl174 p0 a0
  have cl431 : col 31 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl180 p0 a0
  have cl432 : col 39 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl183 p0 a0
  have cl433 : col 6 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl238 a0 p0
  have cl434 : col 10 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl277 a0 p0
  have cl435 : col 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl349 a0 p0
  have cl436 : col 26 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl388 a0 p0
  have cl437 : col 30 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl400 p0 a0
  have cl438 : col 37 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl403 p0 a0
  have cl439 : col 40 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl406 p0 a0
  have cl440 : col 41 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl409 p0 a0
  have cl441 : col 39 = 2 → col 40 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl422 hu a0
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := fun hu => cl369 hu p2
    let p4 := fun hu => cl374 hu a1
    let p5 := of_not_ne (fun hu => cl86 p3 hu p4)
    let p6 := fun hu => cl340 hu p5
    let p7 := fun hu => cl347 hu a2
    let p8 := of_not_ne (fun hu => cl70 hu p6 p7)
    let p9 := fun hu => cl342 p8 hu
    let p10 := fun hu => cl333 hu p8
    let p11 := fun hu => cl338 hu a1
    let p12 := of_not_ne (fun hu => cl66 p10 hu p11)
    let p13 := fun hu => cl214 hu p12
    let p14 := fun hu => cl202 hu p12
    let p15 := fun hu => cl209 hu a2
    let p16 := of_not_ne (fun hu => cl10 hu p14 p15)
    let p17 := fun hu => cl204 p16 hu
    let p18 := fun hu => cl431 hu
    let p19 := fun hu => cl198 p16 hu
    let p20 := fun hu => cl430 hu
    let p21 := fun hu => cl398 hu a2
    let p22 := of_not_ne (fun hu => cl114 p20 hu p21)
    let p23 := fun hu => cl268 hu p22
    let p24 := of_not_ne (fun hu => cl38 p19 p23 hu)
    let p25 := fun hu => cl272 p24 hu
    let p26 := of_not_ne (fun hu => cl126 p18 hu p25)
    let p27 := fun hu => cl322 hu p26
    let p28 := fun hu => cl332 hu a0
    let p29 := of_not_ne (fun hu => cl62 hu p27 p28)
    let p30 := fun hu => cl222 hu p29
    let p31 := fun hu => cl221 hu p24
    let p32 := of_not_ne (fun hu => cl18 p30 hu p31)
    let p33 := fun hu => cl226 p32 hu
    let p34 := of_not_ne (fun hu => cl98 p17 p33 hu)
    let p35 := fun hu => cl218 hu p34
    let p36 := of_not_ne (fun hu => cl14 hu p13 p35)
    let p37 := fun hu => cl210 p36 hu
    let p38 := fun hu => cl308 hu a1
    let p39 := of_not_ne (fun hu => cl54 p37 hu p38)
    let p40 := fun hu => cl304 p39 hu
    let p41 := fun hu => cl186 hu p36
    let p42 := fun hu => cl324 p29 hu
    let p43 := fun hu => cl383 p34 hu
    let p44 := of_not_ne (fun hu => cl130 p42 hu p43)
    let p45 := fun hu => cl193 hu p44
    let p46 := of_not_ne (fun hu => cl6 p41 p45 hu)
    let p47 := fun hu => cl197 p46 hu
    let p48 := of_not_ne (fun hu => cl138 hu p40 p47)
    let p49 := fun hu => cl285 hu p48
    let p50 := fun hu => cl290 hu a2
    let p51 := of_not_ne (fun hu => cl46 p49 hu p50)
    let p52 := fun hu => cl283 p51 hu
    let p53 := fun hu => cl414 p48 hu
    let p54 := fun hu => cl228 hu p29
    let p55 := fun hu => cl191 p46 hu
    let p56 := of_not_ne (fun hu => cl22 p54 hu p55)
    let p57 := fun hu => cl232 p56 hu
    let p58 := of_not_ne (fun hu => cl142 p53 p57 hu)
    let p59 := fun hu => cl386 hu p58
    cl102 p9 p52 p59
  have cl442 : col 34 = 1 → col 4 ≠ 2 → col 24 ≠ 0 → col 3 ≠ 1 → col 15 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl304 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a5)
    let p2 := fun hu => cl210 hu p1
    let p3 := of_not_ne (fun hu => cl14 p2 a3 hu)
    let p4 := fun hu => cl218 p3 hu
    let p5 := of_not_ne (fun hu => cl98 a2 hu p4)
    let p6 := fun hu => cl226 hu p5
    let p7 := of_not_ne (fun hu => cl18 hu p6 a1)
    let p8 := fun hu => cl222 p7 hu
    let p9 := fun hu => cl196 hu a0
    let p10 := fun hu => cl188 hu p3
    let p11 := of_not_ne (fun hu => cl6 hu p9 p10)
    let p12 := fun hu => cl192 p11 hu
    let p13 := fun hu => cl382 p5 hu
    let p14 := of_not_ne (fun hu => cl130 p12 p13 hu)
    let p15 := fun hu => cl326 hu p14
    cl62 p8 a4 p15
  have cl443 : col 34 = 0 → col 4 ≠ 2 → col 24 ≠ 0 → col 25 ≠ 0 → col 19 ≠ 1 → col 15 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl285 hu a0
    let p1 := of_not_ne (fun hu => cl46 p0 hu a6)
    let p2 := fun hu => cl283 p1 hu
    let p3 := of_not_ne (fun hu => cl102 a3 p2 hu)
    let p4 := fun hu => cl359 hu p3
    let p5 := of_not_ne (fun hu => cl78 hu a4 p4)
    let p6 := fun hu => cl354 p5 hu
    let p7 := fun hu => cl414 a0 hu
    let p8 := fun hu => cl386 p3 hu
    let p9 := of_not_ne (fun hu => cl142 p7 hu p8)
    let p10 := fun hu => cl379 hu p9
    let p11 := of_not_ne (fun hu => cl94 p6 p10 hu)
    let p12 := fun hu => cl320 hu p11
    let p13 := of_not_ne (fun hu => cl62 hu a5 p12)
    let p14 := fun hu => cl324 p13 hu
    let p15 := fun hu => cl195 hu a0
    let p16 := fun hu => cl228 hu p13
    let p17 := fun hu => cl232 hu p9
    let p18 := of_not_ne (fun hu => cl22 p16 p17 hu)
    let p19 := fun hu => cl191 hu p18
    let p20 := of_not_ne (fun hu => cl6 p15 hu p19)
    let p21 := fun hu => cl193 p20 hu
    let p22 := fun hu => cl222 hu p13
    let p23 := of_not_ne (fun hu => cl18 p22 hu a1)
    let p24 := fun hu => cl226 p23 hu
    let p25 := of_not_ne (fun hu => cl98 a2 p24 hu)
    let p26 := fun hu => cl383 p25 hu
    cl130 p14 p21 p26
  have cl444 : col 32 = 0 → col 35 ≠ 2 → col 1 ≠ 2 → col 25 ≠ 0 → col 19 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl192 hu a0
    let p1 := of_not_ne (fun hu => cl6 p0 hu a2)
    let p2 := fun hu => cl190 p1 hu
    let p3 := fun hu => cl324 hu a0
    let p4 := of_not_ne (fun hu => cl62 p3 a5 hu)
    let p5 := fun hu => cl230 hu p4
    let p6 := of_not_ne (fun hu => cl22 hu p2 p5)
    let p7 := fun hu => cl231 p6 hu
    let p8 := of_not_ne (fun hu => cl142 p7 hu a1)
    let p9 := fun hu => cl379 hu p8
    let p10 := fun hu => cl320 p4 hu
    let p11 := of_not_ne (fun hu => cl94 hu p9 p10)
    let p12 := fun hu => cl354 hu p11
    let p13 := fun hu => cl385 hu p8
    let p14 := of_not_ne (fun hu => cl102 a3 p13 hu)
    let p15 := fun hu => cl359 hu p14
    cl78 p12 a4 p15
  have cl445 : col 32 = 1 → col 1 ≠ 2 → col 24 ≠ 0 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl193 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu p0 a1)
    let p2 := fun hu => cl186 p1 hu
    let p3 := fun hu => cl382 hu a0
    let p4 := of_not_ne (fun hu => cl98 a2 p3 hu)
    let p5 := fun hu => cl218 hu p4
    cl14 p2 a3 p5
  have cl446 : col 21 = 1 → col 40 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl441 hu a1 a2
    let p2 := of_not_ne (fun hu => cl158 p0 hu p1)
    let p3 := fun hu => cl331 hu p2
    let p4 := fun hu => cl340 hu a0
    let p5 := fun hu => cl347 hu a2
    let p6 := of_not_ne (fun hu => cl70 hu p4 p5)
    let p7 := fun hu => cl333 hu p6
    let p8 := fun hu => cl338 hu a1
    let p9 := of_not_ne (fun hu => cl66 p7 hu p8)
    let p10 := fun hu => cl202 hu p9
    let p11 := fun hu => cl209 hu a2
    let p12 := of_not_ne (fun hu => cl10 hu p10 p11)
    let p13 := fun hu => cl198 p12 hu
    let p14 := fun hu => cl430 hu
    let p15 := fun hu => cl398 hu a2
    let p16 := of_not_ne (fun hu => cl114 p14 hu p15)
    let p17 := fun hu => cl268 hu p16
    let p18 := of_not_ne (fun hu => cl38 p13 p17 hu)
    let p19 := fun hu => cl221 hu p18
    let p20 := fun hu => cl204 p12 hu
    let p21 := fun hu => cl342 p6 hu
    let p22 := fun hu => cl352 hu a0
    let p23 := fun hu => cl290 hu a2
    let p24 := fun hu => cl443 hu p19 p20 p21 p22 p3 p23
    let p25 := fun hu => cl214 hu p9
    let p26 := fun hu => cl308 hu a1
    let p27 := fun hu => cl442 hu p19 p20 p25 p3 p26
    let p28 := of_not_ne (fun hu => cl138 p24 p27 hu)
    let p29 := fun hu => cl416 p28 hu
    let p30 := fun hu => cl197 hu p28
    let p31 := fun hu => cl444 hu p29 p30 p21 p22 p3
    let p32 := fun hu => cl445 hu p30 p20 p25
    let p33 := of_not_ne (fun hu => cl130 p31 p32 hu)
    let p34 := fun hu => cl326 hu p33
    let p35 := of_not_ne (fun hu => cl62 hu p3 p34)
    let p36 := fun hu => cl222 hu p35
    let p37 := fun hu => cl383 hu p33
    let p38 := of_not_ne (fun hu => cl98 p20 hu p37)
    let p39 := fun hu => cl226 hu p38
    cl18 p36 p39 p19
  have cl447 : col 15 = 0 → col 35 ≠ 2 → col 36 ≠ 2 → col 25 ≠ 1 → col 19 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl327 a0 hu
    let p1 := of_not_ne (fun hu => cl146 p0 hu a2)
    let p2 := fun hu => cl361 hu p1
    let p3 := of_not_ne (fun hu => cl78 a4 p2 hu)
    let p4 := fun hu => cl359 p3 hu
    let p5 := of_not_ne (fun hu => cl102 hu a3 p4)
    let p6 := fun hu => cl384 p5 hu
    let p7 := fun hu => cl318 a0 hu
    let p8 := fun hu => cl356 p3 hu
    let p9 := of_not_ne (fun hu => cl94 p7 hu p8)
    let p10 := fun hu => cl379 p9 hu
    cl142 p6 p10 a1
  have cl448 : col 1 = 1 → col 32 ≠ 2 → col 24 ≠ 1 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl193 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu p0 a1)
    let p2 := fun hu => cl381 hu p1
    let p3 := fun hu => cl187 a0 hu
    let p4 := of_not_ne (fun hu => cl14 a3 p3 hu)
    let p5 := fun hu => cl218 p4 hu
    cl98 p2 a2 p5
  have cl449 : col 34 = 2 → col 24 ≠ 1 → col 3 ≠ 0 → col 36 ≠ 2 → col 25 ≠ 1 → col 19 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl416 a0 hu
    let p1 := fun hu => cl447 hu p0 a3 a4 a5
    let p2 := of_not_ne (fun hu => cl62 p1 a6 hu)
    let p3 := fun hu => cl326 p2 hu
    let p4 := fun hu => cl448 hu p3 a1 a2
    let p5 := fun hu => cl197 hu a0
    let p6 := of_not_ne (fun hu => cl6 hu p4 p5)
    let p7 := fun hu => cl189 p6 hu
    let p8 := fun hu => cl230 hu p2
    let p9 := of_not_ne (fun hu => cl22 p7 hu p8)
    let p10 := fun hu => cl232 p9 hu
    let p11 := of_not_ne (fun hu => cl142 hu p10 p0)
    let p12 := fun hu => cl378 hu p11
    let p13 := fun hu => cl320 p2 hu
    let p14 := of_not_ne (fun hu => cl94 p12 hu p13)
    let p15 := fun hu => cl355 hu p14
    let p16 := fun hu => cl384 hu p11
    let p17 := of_not_ne (fun hu => cl102 p16 a4 hu)
    let p18 := fun hu => cl359 hu p17
    cl78 a5 p15 p18
  have cl450 : col 1 = 0 → col 15 = 2 → col 34 ≠ 2 → col 25 ≠ 1 → col 19 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl189 a0 hu
    let p1 := fun hu => cl230 hu a1
    let p2 := of_not_ne (fun hu => cl22 p0 hu p1)
    let p3 := fun hu => cl232 p2 hu
    let p4 := fun hu => cl195 a0 hu
    let p5 := of_not_ne (fun hu => cl138 p4 hu a2)
    let p6 := fun hu => cl286 hu p5
    let p7 := of_not_ne (fun hu => cl46 hu p6 a5)
    let p8 := fun hu => cl282 p7 hu
    let p9 := of_not_ne (fun hu => cl102 p8 a3 hu)
    let p10 := fun hu => cl386 p9 hu
    let p11 := of_not_ne (fun hu => cl142 hu p3 p10)
    let p12 := fun hu => cl378 hu p11
    let p13 := fun hu => cl359 hu p9
    let p14 := of_not_ne (fun hu => cl78 a4 hu p13)
    let p15 := fun hu => cl355 p14 hu
    let p16 := fun hu => cl320 a1 hu
    cl94 p12 p15 p16
  have cl451 : col 15 = 2 → col 34 ≠ 2 → col 24 ≠ 1 → col 3 ≠ 0 → col 25 ≠ 1 → col 19 ≠ 0 → col 13 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl450 hu a0 a1 a4 a5 a7
    let p1 := fun hu => cl326 a0 hu
    let p2 := fun hu => cl448 hu p1 a2 a3
    let p3 := of_not_ne (fun hu => cl6 p0 p2 hu)
    let p4 := fun hu => cl188 p3 hu
    let p5 := of_not_ne (fun hu => cl14 a3 hu p4)
    let p6 := fun hu => cl211 p5 hu
    let p7 := of_not_ne (fun hu => cl54 hu p6 a6)
    let p8 := fun hu => cl303 p7 hu
    let p9 := of_not_ne (fun hu => cl138 p8 hu a1)
    let p10 := fun hu => cl415 p9 hu
    let p11 := fun hu => cl286 hu p9
    let p12 := of_not_ne (fun hu => cl46 hu p11 a7)
    let p13 := fun hu => cl282 p12 hu
    let p14 := of_not_ne (fun hu => cl102 p13 a4 hu)
    let p15 := fun hu => cl386 p14 hu
    let p16 := of_not_ne (fun hu => cl142 hu p10 p15)
    let p17 := fun hu => cl378 hu p16
    let p18 := fun hu => cl359 hu p14
    let p19 := of_not_ne (fun hu => cl78 a5 hu p18)
    let p20 := fun hu => cl355 p19 hu
    let p21 := fun hu => cl320 a0 hu
    cl94 p17 p20 p21
  have cl452 : col 40 = 2 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl446 hu a0 a1
    let p1 := fun hu => cl374 hu a0
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl339 hu p2
    let p4 := fun hu => cl347 hu a1
    let p5 := of_not_ne (fun hu => cl70 p3 hu p4)
    let p6 := fun hu => cl334 hu p5
    let p7 := fun hu => cl338 hu a0
    let p8 := of_not_ne (fun hu => cl66 hu p6 p7)
    let p9 := fun hu => cl213 hu p8
    let p10 := fun hu => cl343 p5 hu
    let p11 := fun hu => cl432 hu
    let p12 := fun hu => cl441 hu a0 a1
    let p13 := of_not_ne (fun hu => cl158 p11 hu p12)
    let p14 := fun hu => cl331 hu p13
    let p15 := fun hu => cl201 hu p8
    let p16 := fun hu => cl209 hu a1
    let p17 := of_not_ne (fun hu => cl10 p15 hu p16)
    let p18 := fun hu => cl205 p17 hu
    let p19 := fun hu => cl369 p2 hu
    let p20 := fun hu => cl438 hu
    let p21 := of_not_ne (fun hu => cl150 p19 p20 hu)
    let p22 := fun hu => cl419 hu p21
    let p23 := fun hu => cl351 hu p2
    let p24 := fun hu => cl449 hu p18 p9 p22 p10 p23 p14
    let p25 := fun hu => cl308 hu a0
    let p26 := fun hu => cl290 hu a1
    let p27 := fun hu => cl451 hu p24 p18 p9 p10 p23 p25 p26
    let p28 := of_not_ne (fun hu => cl62 hu p14 p27)
    let p29 := of_not_ne (fun hu => cl447 p28 hu p22 p10 p23)
    let p30 := fun hu => cl386 hu p29
    let p31 := of_not_ne (fun hu => cl102 hu p10 p30)
    let p32 := fun hu => cl282 hu p31
    let p33 := of_not_ne (fun hu => cl46 p32 hu p26)
    let p34 := fun hu => cl286 p33 hu
    let p35 := of_not_ne (fun hu => cl138 hu p34 p24)
    let p36 := fun hu => cl303 hu p35
    let p37 := of_not_ne (fun hu => cl54 p36 hu p25)
    let p38 := fun hu => cl211 hu p37
    let p39 := fun hu => cl195 hu p35
    let p40 := fun hu => cl228 hu p28
    let p41 := fun hu => cl233 hu p29
    let p42 := of_not_ne (fun hu => cl22 p40 hu p41)
    let p43 := fun hu => cl190 hu p42
    let p44 := of_not_ne (fun hu => cl6 p39 p43 hu)
    let p45 := fun hu => cl188 p44 hu
    cl14 p9 p38 p45
  have cl453 : col 15 = 0 → col 35 ≠ 0 → col 25 ≠ 1 → col 5 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl452 hu a4
    let p2 := of_not_ne (fun hu => cl162 hu p0 p1)
    let p3 := fun hu => cl372 hu p2
    let p4 := fun hu => cl228 hu a0
    let p5 := of_not_ne (fun hu => cl22 p4 hu a3)
    let p6 := fun hu => cl232 p5 hu
    let p7 := of_not_ne (fun hu => cl142 a1 p6 hu)
    let p8 := fun hu => cl386 hu p7
    let p9 := of_not_ne (fun hu => cl102 hu a2 p8)
    let p10 := fun hu => cl342 hu p9
    let p11 := fun hu => cl347 hu a4
    let p12 := of_not_ne (fun hu => cl70 p10 hu p11)
    let p13 := fun hu => cl340 p12 hu
    let p14 := fun hu => cl357 hu p9
    let p15 := fun hu => cl318 a0 hu
    let p16 := fun hu => cl380 hu p7
    let p17 := of_not_ne (fun hu => cl94 p15 hu p16)
    let p18 := fun hu => cl355 hu p17
    let p19 := of_not_ne (fun hu => cl78 p14 p18 hu)
    let p20 := fun hu => cl353 p19 hu
    cl86 p3 p13 p20
  have cl454 : col 15 = 1 → col 24 ≠ 1 → col 32 ≠ 2 → col 9 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl322 a0 hu
    let p2 := of_not_ne (fun hu => cl126 p0 p1 hu)
    let p3 := fun hu => cl272 hu p2
    let p4 := of_not_ne (fun hu => cl38 hu a3 p3)
    let p5 := fun hu => cl219 hu p4
    let p6 := fun hu => cl223 hu a0
    let p7 := fun hu => cl325 a0 hu
    let p8 := of_not_ne (fun hu => cl130 hu p7 a2)
    let p9 := fun hu => cl381 hu p8
    let p10 := of_not_ne (fun hu => cl98 p9 a1 hu)
    let p11 := fun hu => cl227 hu p10
    cl18 p5 p6 p11
  have cl456 : col 34 = 1 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl452 hu a1
    let p2 := of_not_ne (fun hu => cl162 hu p0 p1)
    let p3 := fun hu => cl306 hu p2
    let p4 := fun hu => cl304 hu a0
    let p5 := of_not_ne (fun hu => cl54 p3 p4 hu)
    let p6 := fun hu => cl286 hu a0
    let p7 := fun hu => cl290 hu a1
    let p8 := of_not_ne (fun hu => cl46 hu p6 p7)
    let p9 := fun hu => cl279 p8 hu
    let p10 := fun hu => cl430 hu
    let p11 := fun hu => cl398 hu a1
    let p12 := of_not_ne (fun hu => cl114 p10 hu p11)
    let p13 := fun hu => cl376 hu p12
    let p14 := of_not_ne (fun hu => cl90 p9 p13 hu)
    cl302 p5 p14
  have cl457 : col 1 = 2 → col 15 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl456 hu a2
    let p1 := fun hu => cl197 a0 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl414 p2 hu
    let p4 := fun hu => cl285 hu p2
    let p5 := fun hu => cl290 hu a2
    let p6 := of_not_ne (fun hu => cl46 p4 hu p5)
    let p7 := fun hu => cl283 p6 hu
    let p8 := fun hu => cl191 a0 hu
    let p9 := fun hu => cl453 hu p3 p7 p8 a2
    let p10 := of_not_ne (fun hu => cl62 p9 hu a1)
    let p11 := fun hu => cl194 a0 hu
    let p12 := fun hu => cl430 hu
    let p13 := fun hu => cl398 hu a2
    let p14 := of_not_ne (fun hu => cl114 p12 hu p13)
    let p15 := fun hu => cl268 hu p14
    let p16 := of_not_ne (fun hu => cl454 p10 hu p11 p15)
    let p17 := fun hu => cl205 hu p16
    let p18 := fun hu => cl209 hu a2
    let p19 := of_not_ne (fun hu => cl10 hu p17 p18)
    let p20 := fun hu => cl431 hu
    let p21 := fun hu => cl322 p10 hu
    let p22 := of_not_ne (fun hu => cl126 p20 p21 hu)
    let p23 := fun hu => cl272 hu p22
    let p24 := of_not_ne (fun hu => cl38 hu p15 p23)
    cl198 p19 p24
  have cl458 : col 15 = 1 → col 3 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl398 hu a2
    let p2 := of_not_ne (fun hu => cl114 p0 hu p1)
    let p3 := fun hu => cl268 hu p2
    let p4 := fun hu => cl431 hu
    let p5 := fun hu => cl322 a0 hu
    let p6 := of_not_ne (fun hu => cl126 p4 p5 hu)
    let p7 := fun hu => cl272 hu p6
    let p8 := of_not_ne (fun hu => cl38 hu p3 p7)
    let p9 := fun hu => cl198 hu p8
    let p10 := fun hu => cl209 hu a2
    let p11 := of_not_ne (fun hu => cl10 p9 hu p10)
    let p12 := fun hu => cl205 p11 hu
    let p13 := fun hu => cl219 hu p8
    let p14 := fun hu => cl223 hu a0
    let p15 := of_not_ne (fun hu => cl18 p13 p14 hu)
    let p16 := fun hu => cl227 p15 hu
    let p17 := of_not_ne (fun hu => cl98 hu p12 p16)
    let p18 := fun hu => cl216 hu p17
    let p19 := fun hu => cl439 hu
    let p20 := fun hu => cl452 hu a2
    let p21 := of_not_ne (fun hu => cl162 hu p19 p20)
    let p22 := fun hu => cl336 hu p21
    let p23 := fun hu => cl202 p11 hu
    let p24 := of_not_ne (fun hu => cl66 p22 p23 hu)
    let p25 := fun hu => cl215 hu p24
    cl14 p18 a1 p25
  have cl459 : col 24 = 0 → col 3 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl452 hu a2
    let p2 := of_not_ne (fun hu => cl162 hu p0 p1)
    let p3 := fun hu => cl336 hu p2
    let p4 := fun hu => cl204 hu a0
    let p5 := fun hu => cl209 hu a2
    let p6 := of_not_ne (fun hu => cl10 p4 hu p5)
    let p7 := fun hu => cl202 p6 hu
    let p8 := fun hu => cl216 hu a0
    let p9 := of_not_ne (fun hu => cl14 p8 a1 hu)
    let p10 := fun hu => cl215 p9 hu
    cl66 p3 p7 p10
  have cl460 : col 1 = 1 → col 15 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl187 a0 hu
    let p1 := fun hu => cl459 hu p0 a2
    let p2 := fun hu => cl458 hu p0 a2
    let p3 := of_not_ne (fun hu => cl62 hu p2 a1)
    let p4 := fun hu => cl324 p3 hu
    let p5 := fun hu => cl193 a0 hu
    let p6 := of_not_ne (fun hu => cl130 p4 p5 hu)
    let p7 := fun hu => cl383 hu p6
    let p8 := of_not_ne (fun hu => cl98 p1 hu p7)
    let p9 := fun hu => cl205 hu p8
    let p10 := fun hu => cl209 hu a2
    let p11 := of_not_ne (fun hu => cl10 hu p9 p10)
    let p12 := fun hu => cl198 p11 hu
    let p13 := fun hu => cl430 hu
    let p14 := fun hu => cl398 hu a2
    let p15 := of_not_ne (fun hu => cl114 p13 hu p14)
    let p16 := fun hu => cl268 hu p15
    let p17 := fun hu => cl222 hu p3
    let p18 := fun hu => cl226 hu p8
    let p19 := of_not_ne (fun hu => cl18 p17 p18 hu)
    let p20 := fun hu => cl221 p19 hu
    cl38 p12 p16 p20
  have cl461 : col 15 ≠ 2 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl452 hu a1
    let p2 := of_not_ne (fun hu => cl162 hu p0 p1)
    let p3 := fun hu => cl336 hu p2
    let p4 := fun hu => cl460 hu a0 a1
    let p5 := fun hu => cl457 hu a0 a1
    let p6 := of_not_ne (fun hu => cl6 hu p4 p5)
    let p7 := fun hu => cl186 p6 hu
    let p8 := fun hu => cl306 hu p2
    let p9 := fun hu => cl195 p6 hu
    let p10 := fun hu => cl456 hu a1
    let p11 := of_not_ne (fun hu => cl138 p9 p10 hu)
    let p12 := fun hu => cl305 hu p11
    let p13 := of_not_ne (fun hu => cl54 p8 hu p12)
    let p14 := fun hu => cl211 hu p13
    let p15 := of_not_ne (fun hu => cl14 p7 p14 hu)
    let p16 := fun hu => cl215 p15 hu
    let p17 := of_not_ne (fun hu => cl66 p3 hu p16)
    let p18 := fun hu => cl202 hu p17
    let p19 := fun hu => cl209 hu a1
    let p20 := of_not_ne (fun hu => cl10 hu p18 p19)
    let p21 := fun hu => cl198 p20 hu
    let p22 := fun hu => cl430 hu
    let p23 := fun hu => cl398 hu a1
    let p24 := of_not_ne (fun hu => cl114 p22 hu p23)
    let p25 := fun hu => cl268 hu p24
    let p26 := fun hu => cl458 hu p14 a1
    let p27 := of_not_ne (fun hu => cl62 hu p26 a0)
    let p28 := fun hu => cl222 hu p27
    let p29 := fun hu => cl459 hu p14 a1
    let p30 := fun hu => cl218 p15 hu
    let p31 := of_not_ne (fun hu => cl98 p29 hu p30)
    let p32 := fun hu => cl226 hu p31
    let p33 := of_not_ne (fun hu => cl18 p28 p32 hu)
    let p34 := fun hu => cl221 p33 hu
    cl38 p21 p25 p34
  have cl462 : col 19 = 1 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl361 a0 hu
    let p1 := of_not_ne (fun hu => cl461 hu a1)
    let p2 := fun hu => cl329 p1 hu
    let p3 := of_not_ne (fun hu => cl146 hu p0 p2)
    let p4 := fun hu => cl417 p3 hu
    let p5 := fun hu => cl438 hu
    let p6 := fun hu => cl439 hu
    let p7 := fun hu => cl452 hu a1
    let p8 := of_not_ne (fun hu => cl162 hu p6 p7)
    let p9 := fun hu => cl372 hu p8
    let p10 := fun hu => cl352 a0 hu
    let p11 := of_not_ne (fun hu => cl86 p9 p10 hu)
    let p12 := fun hu => cl371 p11 hu
    cl150 p4 p5 p12
  have cl463 : col 25 = 0 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl452 hu a1
    let p2 := of_not_ne (fun hu => cl162 hu p0 p1)
    let p3 := fun hu => cl372 hu p2
    let p4 := fun hu => cl342 hu a0
    let p5 := fun hu => cl347 hu a1
    let p6 := of_not_ne (fun hu => cl70 p4 hu p5)
    let p7 := fun hu => cl340 p6 hu
    let p8 := fun hu => cl357 hu a0
    let p9 := fun hu => cl462 hu a1
    let p10 := of_not_ne (fun hu => cl78 p8 p9 hu)
    let p11 := fun hu => cl353 p10 hu
    cl86 p3 p7 p11
  have cl465 : col 24 ≠ 0 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl461 hu a1)
    let p1 := fun hu => cl224 hu p0
    let p2 := fun hu => cl463 hu a1
    let p3 := fun hu => cl462 hu a1
    let p4 := fun hu => cl65 hu p0
    let p5 := fun hu => cl290 hu a1
    let p6 := fun hu => cl443 hu p1 a0 p2 p3 p4 p5
    let p7 := fun hu => cl456 hu a1
    let p8 := of_not_ne (fun hu => cl138 p6 p7 hu)
    let p9 := fun hu => cl416 p8 hu
    let p10 := fun hu => cl197 hu p8
    let p11 := fun hu => cl444 hu p9 p10 p2 p3 p4
    let p12 := fun hu => cl326 p0 hu
    let p13 := of_not_ne (fun hu => cl130 p11 hu p12)
    let p14 := fun hu => cl439 hu
    let p15 := fun hu => cl452 hu a1
    let p16 := of_not_ne (fun hu => cl162 hu p14 p15)
    let p17 := fun hu => cl306 hu p16
    let p18 := fun hu => cl305 hu p8
    let p19 := of_not_ne (fun hu => cl54 p17 hu p18)
    let p20 := fun hu => cl211 hu p19
    cl445 p13 p10 a0 p20
  have cl466 : col 42 = 2 → False := fun a0 =>
    let p0 := fun hu => cl462 hu a0
    let p1 := fun hu => cl463 hu a0
    let p2 := fun hu => cl430 hu
    let p3 := fun hu => cl398 hu a0
    let p4 := of_not_ne (fun hu => cl114 p2 hu p3)
    let p5 := fun hu => cl376 hu p4
    let p6 := fun hu => cl439 hu
    let p7 := fun hu => cl452 hu a0
    let p8 := of_not_ne (fun hu => cl162 hu p6 p7)
    let p9 := fun hu => cl306 hu p8
    let p10 := of_not_ne (fun hu => cl465 hu a0)
    let p11 := of_not_ne (fun hu => cl459 p10 hu a0)
    let p12 := fun hu => cl211 p11 hu
    let p13 := of_not_ne (fun hu => cl54 p9 p12 hu)
    let p14 := fun hu => cl302 p13 hu
    let p15 := of_not_ne (fun hu => cl90 hu p5 p14)
    let p16 := fun hu => cl279 hu p15
    let p17 := fun hu => cl290 hu a0
    let p18 := of_not_ne (fun hu => cl46 p16 hu p17)
    let p19 := fun hu => cl283 p18 hu
    let p20 := of_not_ne (fun hu => cl102 p1 p19 hu)
    let p21 := fun hu => cl359 hu p20
    let p22 := of_not_ne (fun hu => cl78 hu p0 p21)
    let p23 := fun hu => cl354 p22 hu
    let p24 := fun hu => cl456 hu a0
    let p25 := fun hu => cl305 p13 hu
    let p26 := of_not_ne (fun hu => cl138 hu p24 p25)
    let p27 := fun hu => cl414 p26 hu
    let p28 := fun hu => cl386 p20 hu
    let p29 := of_not_ne (fun hu => cl142 p27 hu p28)
    let p30 := fun hu => cl379 hu p29
    let p31 := of_not_ne (fun hu => cl461 hu a0)
    let p32 := fun hu => cl320 p31 hu
    cl94 p23 p30 p32
  have cl467 : col 19 = 0 → col 23 ≠ 1 → col 5 ≠ 1 → col 21 ≠ 1 → col 16 ≠ 1 → col 1 ≠ 0 → col 15 ≠ 1 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl354 a0 hu
    let p1 := of_not_ne (fun hu => cl94 p0 a1 hu)
    let p2 := fun hu => cl320 hu p1
    let p3 := of_not_ne (fun hu => cl62 hu a6 p2)
    let p4 := fun hu => cl228 hu p3
    let p5 := of_not_ne (fun hu => cl22 p4 a2 hu)
    let p6 := fun hu => cl191 hu p5
    let p7 := of_not_ne (fun hu => cl6 a5 hu p6)
    let p8 := fun hu => cl439 hu
    let p9 := fun hu => cl351 a0 hu
    let p10 := of_not_ne (fun hu => cl86 p9 a3 hu)
    let p11 := fun hu => cl374 p10 hu
    let p12 := of_not_ne (fun hu => cl162 hu p8 p11)
    let p13 := fun hu => cl336 hu p12
    let p14 := of_not_ne (fun hu => cl66 p13 a4 hu)
    let p15 := fun hu => cl215 hu p14
    let p16 := of_not_ne (fun hu => cl14 a7 hu p15)
    cl187 p7 p16
  have cl468 : col 1 = 1 → col 19 ≠ 0 → col 21 ≠ 1 → col 16 ≠ 1 → col 35 ≠ 2 → col 25 ≠ 1 → col 15 ≠ 1 → col 24 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl216 hu a7
    let p1 := fun hu => cl187 a0 hu
    let p2 := of_not_ne (fun hu => cl14 p0 p1 hu)
    let p3 := fun hu => cl215 p2 hu
    let p4 := of_not_ne (fun hu => cl66 hu a3 p3)
    let p5 := fun hu => cl336 p4 hu
    let p6 := fun hu => cl439 hu
    let p7 := of_not_ne (fun hu => cl162 p5 p6 hu)
    let p8 := fun hu => cl374 hu p7
    let p9 := of_not_ne (fun hu => cl86 hu a2 p8)
    let p10 := fun hu => cl438 hu
    let p11 := fun hu => cl99 a7 hu
    let p12 := of_not_ne (fun hu => cl448 a0 hu p11 p0)
    let p13 := fun hu => cl326 hu p12
    let p14 := of_not_ne (fun hu => cl62 hu a6 p13)
    let p15 := of_not_ne (fun hu => cl447 p14 a4 hu a5 a1)
    let p16 := fun hu => cl419 p15 hu
    let p17 := of_not_ne (fun hu => cl150 hu p10 p16)
    cl369 p9 p17
  have cl469 : col 25 = 2 → col 11 = 1 → col 34 = 0 → col 15 ≠ 1 → col 24 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl303 hu a2
    let p2 := fun hu => cl216 hu a4
    let p3 := fun hu => cl195 hu a2
    let p4 := fun hu => cl414 a2 hu
    let p5 := fun hu => cl386 a0 hu
    let p6 := of_not_ne (fun hu => cl142 p4 hu p5)
    let p7 := fun hu => cl379 hu p6
    let p8 := fun hu => cl232 hu p6
    let p9 := fun hu => cl289 a1 hu
    let p10 := fun hu => cl466 hu
    let p11 := of_not_ne (fun hu => cl170 hu p9 p10)
    let p12 := fun hu => cl345 hu p11
    let p13 := fun hu => cl344 hu a0
    let p14 := of_not_ne (fun hu => cl70 p12 hu p13)
    let p15 := fun hu => cl340 p14 hu
    let p16 := fun hu => cl334 hu p14
    let p17 := fun hu => cl467 hu p7 p8 p15 p16 p3 a3 p2
    let p18 := fun hu => cl105 hu a0
    let p19 := fun hu => cl468 hu p17 p15 p16 p5 p18 a3 a4
    let p20 := of_not_ne (fun hu => cl6 p3 p19 hu)
    let p21 := fun hu => cl188 p20 hu
    let p22 := of_not_ne (fun hu => cl14 p2 hu p21)
    let p23 := fun hu => cl211 p22 hu
    let p24 := of_not_ne (fun hu => cl54 p1 p23 hu)
    let p25 := fun hu => cl308 p24 hu
    let p26 := of_not_ne (fun hu => cl162 hu p0 p25)
    let p27 := fun hu => cl372 hu p26
    let p28 := of_not_ne (fun hu => cl86 p27 p15 hu)
    let p29 := fun hu => cl359 hu a0
    let p30 := of_not_ne (fun hu => cl78 p17 hu p29)
    let p31 := fun hu => cl361 p30 hu
    let p32 := fun hu => cl191 p20 hu
    let p33 := of_not_ne (fun hu => cl22 hu p8 p32)
    let p34 := fun hu => cl228 p33 hu
    let p35 := of_not_ne (fun hu => cl62 p34 a3 hu)
    let p36 := fun hu => cl329 p35 hu
    let p37 := of_not_ne (fun hu => cl146 hu p31 p36)
    let p38 := fun hu => cl417 p37 hu
    let p39 := fun hu => cl438 hu
    let p40 := of_not_ne (fun hu => cl150 p38 p39 hu)
    cl371 p28 p40
  have cl470 : col 1 = 2 → col 19 ≠ 0 → col 17 ≠ 0 → col 34 = 0 → col 15 ≠ 1 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl414 a3 hu
    let p1 := fun hu => cl438 hu
    let p2 := fun hu => cl439 hu
    let p3 := fun hu => cl303 hu a3
    let p4 := fun hu => cl188 a0 hu
    let p5 := of_not_ne (fun hu => cl14 a5 hu p4)
    let p6 := fun hu => cl211 p5 hu
    let p7 := of_not_ne (fun hu => cl54 p3 p6 hu)
    let p8 := fun hu => cl308 p7 hu
    let p9 := of_not_ne (fun hu => cl162 hu p2 p8)
    let p10 := fun hu => cl372 hu p9
    let p11 := fun hu => cl336 hu p9
    let p12 := fun hu => cl214 p5 hu
    let p13 := of_not_ne (fun hu => cl66 p11 p12 hu)
    let p14 := fun hu => cl335 p13 hu
    let p15 := of_not_ne (fun hu => cl70 a2 hu p14)
    let p16 := fun hu => cl340 p15 hu
    let p17 := of_not_ne (fun hu => cl86 p10 p16 hu)
    let p18 := fun hu => cl371 p17 hu
    let p19 := of_not_ne (fun hu => cl150 hu p1 p18)
    let p20 := fun hu => cl417 hu p19
    let p21 := fun hu => cl353 hu p17
    let p22 := of_not_ne (fun hu => cl78 a1 hu p21)
    let p23 := fun hu => cl361 p22 hu
    let p24 := of_not_ne (fun hu => cl146 p20 p23 hu)
    let p25 := fun hu => cl329 hu p24
    let p26 := of_not_ne (fun hu => cl62 hu a4 p25)
    let p27 := fun hu => cl228 hu p26
    let p28 := fun hu => cl191 a0 hu
    let p29 := of_not_ne (fun hu => cl22 p27 hu p28)
    let p30 := fun hu => cl232 p29 hu
    let p31 := fun hu => cl318 p26 hu
    let p32 := fun hu => cl355 p22 hu
    let p33 := of_not_ne (fun hu => cl94 p31 p32 hu)
    let p34 := fun hu => cl380 p33 hu
    cl142 p0 p30 p34
  have cl471 : col 11 = 1 → col 34 = 0 → col 15 ≠ 1 → col 24 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl283 a0 hu
    let p1 := fun hu => cl469 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl342 hu p2
    let p4 := fun hu => cl195 hu a1
    let p5 := fun hu => cl357 hu p2
    let p6 := fun hu => cl216 hu a3
    let p7 := fun hu => cl470 hu p5 p3 a1 a2 p6
    let p8 := of_not_ne (fun hu => cl6 p4 hu p7)
    let p9 := fun hu => cl99 a3 hu
    let p10 := of_not_ne (fun hu => cl448 p8 hu p9 p6)
    let p11 := fun hu => cl326 hu p10
    let p12 := of_not_ne (fun hu => cl62 hu a2 p11)
    let p13 := fun hu => cl228 hu p12
    let p14 := fun hu => cl190 p8 hu
    let p15 := of_not_ne (fun hu => cl22 p13 p14 hu)
    let p16 := fun hu => cl233 p15 hu
    let p17 := of_not_ne (fun hu => cl447 p12 p16 hu p0 p5)
    let p18 := fun hu => cl362 hu p17
    let p19 := of_not_ne (fun hu => cl78 p5 hu p18)
    let p20 := fun hu => cl352 p19 hu
    let p21 := of_not_ne (fun hu => cl468 p8 p5 p20 hu p16 p0 a2 a3)
    let p22 := fun hu => cl334 p21 hu
    let p23 := fun hu => cl438 hu
    let p24 := fun hu => cl419 p17 hu
    let p25 := of_not_ne (fun hu => cl150 hu p23 p24)
    let p26 := fun hu => cl369 hu p25
    let p27 := of_not_ne (fun hu => cl86 p26 p20 hu)
    let p28 := fun hu => cl341 hu p27
    cl70 p3 p22 p28
  have cl472 : col 1 = 1 → col 34 = 0 → col 15 ≠ 1 → col 24 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl414 a1 hu
    let p1 := fun hu => cl99 a3 hu
    let p2 := fun hu => cl216 hu a3
    let p3 := of_not_ne (fun hu => cl448 a0 hu p1 p2)
    let p4 := fun hu => cl326 hu p3
    let p5 := of_not_ne (fun hu => cl62 hu a2 p4)
    let p6 := fun hu => cl228 hu p5
    let p7 := fun hu => cl190 a0 hu
    let p8 := of_not_ne (fun hu => cl22 p6 p7 hu)
    let p9 := fun hu => cl233 p8 hu
    let p10 := of_not_ne (fun hu => cl142 p0 hu p9)
    let p11 := fun hu => cl385 hu p10
    let p12 := fun hu => cl285 hu a1
    let p13 := fun hu => cl471 hu a1 a2 a3
    let p14 := of_not_ne (fun hu => cl46 p12 p13 hu)
    let p15 := fun hu => cl284 p14 hu
    let p16 := of_not_ne (fun hu => cl102 hu p11 p15)
    let p17 := fun hu => cl342 hu p16
    let p18 := fun hu => cl357 hu p16
    let p19 := fun hu => cl318 p5 hu
    let p20 := fun hu => cl379 hu p10
    let p21 := of_not_ne (fun hu => cl94 p19 p20 hu)
    let p22 := fun hu => cl356 hu p21
    let p23 := of_not_ne (fun hu => cl78 p18 hu p22)
    let p24 := fun hu => cl352 p23 hu
    let p25 := of_not_ne (fun hu => cl468 a0 p18 p24 hu p9 p11 a2 a3)
    let p26 := fun hu => cl334 p25 hu
    let p27 := of_not_ne (fun hu => cl70 p17 p26 hu)
    let p28 := fun hu => cl438 hu
    let p29 := of_not_ne (fun hu => cl447 p5 p9 hu p11 p18)
    let p30 := fun hu => cl419 p29 hu
    let p31 := of_not_ne (fun hu => cl150 hu p28 p30)
    let p32 := fun hu => cl369 hu p31
    let p33 := of_not_ne (fun hu => cl86 p32 p24 hu)
    cl341 p27 p33
  have cl473 : col 34 = 0 → col 15 ≠ 1 → col 24 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl195 hu a0
    let p1 := fun hu => cl472 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => cl6 p0 p1 hu)
    let p3 := fun hu => cl204 hu a2
    let p4 := fun hu => cl439 hu
    let p5 := fun hu => cl303 hu a0
    let p6 := fun hu => cl216 hu a2
    let p7 := fun hu => cl188 p2 hu
    let p8 := of_not_ne (fun hu => cl14 p6 hu p7)
    let p9 := fun hu => cl211 p8 hu
    let p10 := of_not_ne (fun hu => cl54 p5 p9 hu)
    let p11 := fun hu => cl308 p10 hu
    let p12 := of_not_ne (fun hu => cl162 hu p4 p11)
    let p13 := fun hu => cl336 hu p12
    let p14 := fun hu => cl214 p8 hu
    let p15 := of_not_ne (fun hu => cl66 p13 p14 hu)
    let p16 := fun hu => cl203 hu p15
    let p17 := of_not_ne (fun hu => cl10 p3 hu p16)
    let p18 := fun hu => cl208 p17 hu
    let p19 := fun hu => cl466 hu
    let p20 := of_not_ne (fun hu => cl170 hu p18 p19)
    let p21 := fun hu => cl345 hu p20
    let p22 := of_not_ne (fun hu => cl470 p2 hu p21 a0 a1 p6)
    let p23 := fun hu => cl357 p22 hu
    let p24 := fun hu => cl335 p15 hu
    let p25 := of_not_ne (fun hu => cl70 p21 hu p24)
    let p26 := fun hu => cl343 p25 hu
    let p27 := fun hu => cl285 hu a0
    let p28 := fun hu => cl471 hu a0 a1 a2
    let p29 := of_not_ne (fun hu => cl46 p27 p28 hu)
    let p30 := fun hu => cl284 p29 hu
    cl102 p23 p26 p30
  have cl474 : col 21 = 2 → col 23 ≠ 2 → col 19 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl353 hu a0
    let p1 := of_not_ne (fun hu => cl78 a2 hu p0)
    let p2 := fun hu => cl355 p1 hu
    let p3 := of_not_ne (fun hu => cl94 hu p2 a1)
    let p4 := fun hu => cl318 hu p3
    let p5 := fun hu => cl438 hu
    let p6 := fun hu => cl371 a0 hu
    let p7 := of_not_ne (fun hu => cl150 hu p5 p6)
    let p8 := fun hu => cl417 hu p7
    let p9 := fun hu => cl361 p1 hu
    let p10 := of_not_ne (fun hu => cl146 p8 p9 hu)
    let p11 := fun hu => cl329 hu p10
    cl62 p4 a3 p11
  have cl475 : col 27 = 2 → col 14 ≠ 0 → col 8 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl392 a0 hu
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl264 hu p2
    let p4 := of_not_ne (fun hu => cl34 p3 hu a2)
    let p5 := fun hu => cl262 p4 hu
    let p6 := fun hu => cl368 hu a0
    let p7 := of_not_ne (fun hu => cl82 hu p5 p6)
    let p8 := fun hu => cl363 p7 hu
    let p9 := fun hu => cl436 hu
    let p10 := fun hu => cl259 p4 hu
    let p11 := of_not_ne (fun hu => cl58 a1 p10 hu)
    let p12 := fun hu => cl314 p11 hu
    cl106 p8 p9 p12
  have cl477 : col 20 = 0 → col 14 ≠ 0 → col 8 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl261 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 hu a2)
    let p2 := fun hu => cl259 p1 hu
    let p3 := fun hu => cl363 a0 hu
    let p4 := fun hu => cl436 hu
    let p5 := of_not_ne (fun hu => cl106 p3 p4 hu)
    let p6 := fun hu => cl314 hu p5
    cl58 a1 p2 p6
  have cl478 : col 27 = 0 → col 7 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl393 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a2)
    let p2 := fun hu => cl250 hu p1
    let p3 := fun hu => cl273 hu a0
    let p4 := fun hu => cl434 hu
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl245 hu p5
    cl30 a1 p2 p6
  have cl479 : col 38 = 0 → col 33 ≠ 2 → col 8 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl252 hu a0
    let p1 := fun hu => cl478 hu p0 a1
    let p2 := fun hu => cl315 hu a0
    let p3 := fun hu => cl475 hu p2 a2
    let p4 := of_not_ne (fun hu => cl110 p1 hu p3)
    let p5 := fun hu => cl394 p4 hu
    let p6 := of_not_ne (fun hu => cl134 hu p5 a1)
    let p7 := fun hu => cl240 hu p6
    let p8 := fun hu => cl433 hu
    let p9 := fun hu => cl477 hu p2 a2
    let p10 := fun hu => cl367 hu p4
    let p11 := of_not_ne (fun hu => cl82 p9 p10 hu)
    let p12 := fun hu => cl236 hu p11
    cl26 p7 p8 p12
  have cl480 : col 27 = 1 → col 7 ≠ 1 → col 33 ≠ 2 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl367 hu a0
    let p1 := fun hu => cl394 a0 hu
    let p2 := of_not_ne (fun hu => cl134 hu p1 a2)
    let p3 := fun hu => cl240 hu p2
    let p4 := fun hu => cl433 hu
    let p5 := of_not_ne (fun hu => cl26 p3 p4 hu)
    let p6 := fun hu => cl236 p5 hu
    let p7 := of_not_ne (fun hu => cl82 hu p0 p6)
    let p8 := fun hu => cl435 hu
    let p9 := fun hu => cl249 hu p2
    let p10 := of_not_ne (fun hu => cl30 p9 a1 hu)
    let p11 := fun hu => cl248 p10 hu
    let p12 := of_not_ne (fun hu => cl74 hu p8 p11)
    let p13 := fun hu => cl309 hu p12
    cl477 p7 p13 a3
  have cl481 : col 27 = 0 → col 14 ≠ 1 → col 33 ≠ 2 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl366 hu a0
    let p1 := of_not_ne (fun hu => cl478 a0 hu a2)
    let p2 := fun hu => cl246 p1 hu
    let p3 := fun hu => cl435 hu
    let p4 := of_not_ne (fun hu => cl74 p2 p3 hu)
    let p5 := fun hu => cl311 hu p4
    let p6 := of_not_ne (fun hu => cl58 hu a1 p5)
    let p7 := fun hu => cl258 hu p6
    let p8 := of_not_ne (fun hu => cl34 p7 hu a3)
    let p9 := fun hu => cl262 p8 hu
    let p10 := fun hu => cl312 p6 hu
    let p11 := fun hu => cl436 hu
    let p12 := of_not_ne (fun hu => cl106 p10 p11 hu)
    let p13 := fun hu => cl365 hu p12
    cl82 p0 p9 p13
  have cl482 : col 33 ≠ 2 → col 12 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl257 hu a1
    let p2 := fun hu => cl479 hu a0 p1
    let p3 := fun hu => cl299 a1 hu
    let p4 := of_not_ne (fun hu => cl154 p2 hu p3)
    let p5 := fun hu => cl316 hu p4
    let p6 := fun hu => cl481 hu p5 a0 p1
    let p7 := fun hu => cl253 hu p4
    let p8 := fun hu => cl480 hu p7 a0 p1
    let p9 := of_not_ne (fun hu => cl110 p6 p8 hu)
    let p10 := fun hu => cl275 hu p9
    let p11 := of_not_ne (fun hu => cl42 hu p0 p10)
    let p12 := fun hu => cl243 hu p11
    let p13 := of_not_ne (fun hu => cl30 p12 p7 hu)
    let p14 := of_not_ne (fun hu => cl475 p9 hu p1)
    let p15 := fun hu => cl309 p14 hu
    let p16 := fun hu => cl435 hu
    let p17 := of_not_ne (fun hu => cl74 p15 p16 hu)
    cl248 p13 p17
  have cl483 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl433 hu
    let p1 := of_not_ne (fun hu => cl482 hu a0)
    let p2 := fun hu => cl242 hu p1
    let p3 := of_not_ne (fun hu => cl26 hu p0 p2)
    let p4 := fun hu => cl234 p3 hu
    let p5 := fun hu => cl440 hu
    let p6 := fun hu => cl413 p1 hu
    let p7 := of_not_ne (fun hu => cl166 hu p5 p6)
    let p8 := fun hu => cl423 hu p7
    let p9 := fun hu => cl299 a0 hu
    let p10 := of_not_ne (fun hu => cl154 p8 hu p9)
    let p11 := fun hu => cl316 hu p10
    let p12 := fun hu => cl253 hu p10
    let p13 := fun hu => cl251 hu p1
    let p14 := of_not_ne (fun hu => cl30 hu p12 p13)
    let p15 := fun hu => cl246 p14 hu
    let p16 := fun hu => cl435 hu
    let p17 := of_not_ne (fun hu => cl74 p15 p16 hu)
    let p18 := fun hu => cl311 hu p17
    let p19 := of_not_ne (fun hu => cl58 hu p11 p18)
    let p20 := fun hu => cl258 hu p19
    let p21 := fun hu => cl257 hu a0
    let p22 := of_not_ne (fun hu => cl34 p20 hu p21)
    let p23 := fun hu => cl262 p22 hu
    let p24 := fun hu => cl312 p19 hu
    let p25 := fun hu => cl436 hu
    let p26 := of_not_ne (fun hu => cl106 p24 p25 hu)
    let p27 := fun hu => cl365 hu p26
    cl82 p4 p23 p27
  have cl484 : col 14 = 0 → col 8 ≠ 2 → col 20 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl258 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 hu a1)
    let p2 := fun hu => cl262 p1 hu
    let p3 := fun hu => cl312 a0 hu
    let p4 := fun hu => cl436 hu
    let p5 := of_not_ne (fun hu => cl106 p3 p4 hu)
    let p6 := fun hu => cl365 hu p5
    cl82 a2 p2 p6
  have cl485 : col 25 = 0 → col 19 ≠ 0 → col 22 ≠ 1 → col 35 ≠ 1 → col 11 ≠ 1 → col 16 ≠ 1 → col 13 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl342 hu a0
    let p1 := fun hu => cl439 hu
    let p2 := fun hu => cl282 hu a0
    let p3 := of_not_ne (fun hu => cl46 p2 a4 hu)
    let p4 := fun hu => cl281 p3 hu
    let p5 := of_not_ne (fun hu => cl90 hu a2 p4)
    let p6 := fun hu => cl300 hu p5
    let p7 := of_not_ne (fun hu => cl54 p6 a6 hu)
    let p8 := fun hu => cl308 p7 hu
    let p9 := of_not_ne (fun hu => cl162 hu p1 p8)
    let p10 := fun hu => cl372 hu p9
    let p11 := fun hu => cl384 a0 hu
    let p12 := of_not_ne (fun hu => cl142 p11 a3 hu)
    let p13 := fun hu => cl380 hu p12
    let p14 := fun hu => cl474 hu p13 a1 a7
    let p15 := of_not_ne (fun hu => cl86 p10 hu p14)
    let p16 := fun hu => cl340 hu p15
    let p17 := fun hu => cl336 hu p9
    let p18 := of_not_ne (fun hu => cl66 p17 a5 hu)
    let p19 := fun hu => cl335 p18 hu
    cl70 p0 p16 p19
  have cl486 : col 22 = 2 → col 11 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl281 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a1 p0)
    let p2 := fun hu => cl288 p1 hu
    let p3 := fun hu => cl430 hu
    let p4 := fun hu => cl377 a0 hu
    let p5 := of_not_ne (fun hu => cl114 p3 hu p4)
    let p6 := fun hu => cl397 p5 hu
    let p7 := fun hu => cl466 hu
    cl170 p2 p6 p7
  have cl487 : col 22 ≠ 1 → col 35 ≠ 1 → col 11 ≠ 1 → col 16 ≠ 1 → col 13 ≠ 1 → col 15 ≠ 1 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl486 hu a2
    let p2 := of_not_ne (fun hu => cl90 hu a0 p1)
    let p3 := fun hu => cl300 hu p2
    let p4 := of_not_ne (fun hu => cl54 p3 a4 hu)
    let p5 := fun hu => cl308 p4 hu
    let p6 := of_not_ne (fun hu => cl162 hu p0 p5)
    let p7 := fun hu => cl336 hu p6
    let p8 := of_not_ne (fun hu => cl66 p7 a3 hu)
    let p9 := fun hu => cl203 hu p8
    let p10 := of_not_ne (fun hu => cl10 a6 hu p9)
    let p11 := fun hu => cl208 p10 hu
    let p12 := fun hu => cl466 hu
    let p13 := of_not_ne (fun hu => cl170 hu p11 p12)
    let p14 := fun hu => cl345 hu p13
    let p15 := fun hu => cl335 p8 hu
    let p16 := of_not_ne (fun hu => cl70 p14 hu p15)
    let p17 := fun hu => cl343 p16 hu
    let p18 := fun hu => cl279 hu p2
    let p19 := of_not_ne (fun hu => cl46 p18 a2 hu)
    let p20 := fun hu => cl284 p19 hu
    let p21 := of_not_ne (fun hu => cl102 hu p17 p20)
    let p22 := fun hu => cl357 hu p21
    cl485 p21 p22 a0 a1 a2 a3 a4 a5
  have cl488 : col 33 = 2 → col 38 ≠ 0 → col 27 ≠ 1 → col 8 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl395 hu a0
    let p2 := of_not_ne (fun hu => cl110 hu a2 p1)
    let p3 := fun hu => cl390 p2 hu
    let p4 := fun hu => cl437 hu
    let p5 := of_not_ne (fun hu => cl122 p3 p4 hu)
    let p6 := fun hu => cl266 hu p5
    let p7 := fun hu => cl433 hu
    let p8 := fun hu => cl242 hu a0
    let p9 := of_not_ne (fun hu => cl26 hu p7 p8)
    let p10 := fun hu => cl234 p9 hu
    let p11 := fun hu => cl484 hu p6 p10
    let p12 := of_not_ne (fun hu => cl34 a3 hu p6)
    let p13 := fun hu => cl259 p12 hu
    let p14 := of_not_ne (fun hu => cl58 p11 p13 hu)
    let p15 := fun hu => cl311 p14 hu
    let p16 := of_not_ne (fun hu => cl74 hu p0 p15)
    let p17 := fun hu => cl246 hu p16
    let p18 := fun hu => cl317 p14 hu
    let p19 := of_not_ne (fun hu => cl154 a1 hu p18)
    let p20 := fun hu => cl253 hu p19
    let p21 := fun hu => cl251 hu a0
    cl30 p17 p20 p21
  have cl489 : col 35 ≠ 1 → col 11 ≠ 1 → col 2 ≠ 0 → col 16 ≠ 1 → col 13 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl439 hu
    let p1 := of_not_ne (fun hu => cl487 hu a0 a1 a3 a4 a5 a2)
    let p2 := fun hu => cl295 hu p1
    let p3 := fun hu => cl483 hu
    let p4 := of_not_ne (fun hu => cl50 hu p2 p3)
    let p5 := fun hu => cl291 p4 hu
    let p6 := of_not_ne (fun hu => cl66 p5 a3 hu)
    let p7 := fun hu => cl338 p6 hu
    let p8 := of_not_ne (fun hu => cl162 hu p0 p7)
    let p9 := fun hu => cl372 hu p8
    let p10 := fun hu => cl203 hu p6
    let p11 := of_not_ne (fun hu => cl10 a2 hu p10)
    let p12 := fun hu => cl208 p11 hu
    let p13 := fun hu => cl466 hu
    let p14 := of_not_ne (fun hu => cl170 hu p12 p13)
    let p15 := fun hu => cl345 hu p14
    let p16 := fun hu => cl335 p6 hu
    let p17 := of_not_ne (fun hu => cl70 p15 hu p16)
    let p18 := fun hu => cl340 p17 hu
    let p19 := of_not_ne (fun hu => cl86 p9 p18 hu)
    let p20 := fun hu => cl343 p17 hu
    let p21 := fun hu => cl288 hu p14
    let p22 := of_not_ne (fun hu => cl46 p21 a1 hu)
    let p23 := fun hu => cl284 p22 hu
    let p24 := of_not_ne (fun hu => cl102 hu p20 p23)
    let p25 := fun hu => cl357 hu p24
    let p26 := of_not_ne (fun hu => cl474 p19 hu p25 a5)
    let p27 := fun hu => cl384 p24 hu
    let p28 := of_not_ne (fun hu => cl142 p27 a0 hu)
    cl380 p26 p28
  have cl491 : col 13 ≠ 1 → col 16 ≠ 1 → col 11 ≠ 1 → col 34 ≠ 0 → col 15 ≠ 1 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl489 hu a2 a5 a1 a0 a4)
    let p1 := fun hu => cl415 hu p0
    let p2 := of_not_ne (fun hu => cl138 a3 p1 hu)
    let p3 := fun hu => cl287 hu p2
    let p4 := of_not_ne (fun hu => cl46 hu a2 p3)
    let p5 := fun hu => cl279 p4 hu
    let p6 := fun hu => cl486 hu a2
    let p7 := of_not_ne (fun hu => cl90 p5 hu p6)
    let p8 := fun hu => cl295 hu p7
    let p9 := fun hu => cl483 hu
    let p10 := of_not_ne (fun hu => cl50 hu p8 p9)
    let p11 := fun hu => cl305 hu p2
    let p12 := of_not_ne (fun hu => cl54 hu a0 p11)
    let p13 := fun hu => cl306 p12 hu
    let p14 := fun hu => cl439 hu
    let p15 := of_not_ne (fun hu => cl162 p13 p14 hu)
    let p16 := fun hu => cl338 hu p15
    let p17 := of_not_ne (fun hu => cl66 hu a1 p16)
    cl291 p10 p17
  have cl492 : col 13 = 1 → col 11 ≠ 1 → col 34 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl301 a0 hu
    let p1 := fun hu => cl486 hu a1
    let p2 := of_not_ne (fun hu => cl90 hu p0 p1)
    let p3 := fun hu => cl279 hu p2
    let p4 := fun hu => cl304 a0 hu
    let p5 := of_not_ne (fun hu => cl138 a2 p4 hu)
    let p6 := fun hu => cl287 hu p5
    cl46 p3 a1 p6
  have cl493 : col 8 ≠ 2 → col 14 ≠ 0 → col 12 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl255 hu a2
    let p2 := of_not_ne (fun hu => cl34 p1 hu a0)
    let p3 := fun hu => cl259 p2 hu
    let p4 := of_not_ne (fun hu => cl58 a1 p3 hu)
    let p5 := fun hu => cl311 p4 hu
    let p6 := of_not_ne (fun hu => cl74 hu p0 p5)
    let p7 := fun hu => cl246 hu p6
    let p8 := fun hu => cl297 a2 hu
    let p9 := fun hu => cl317 p4 hu
    let p10 := of_not_ne (fun hu => cl154 p8 hu p9)
    let p11 := fun hu => cl253 hu p10
    let p12 := of_not_ne (fun hu => cl30 p7 p11 hu)
    let p13 := fun hu => cl251 p12 hu
    let p14 := fun hu => cl478 hu p7 p13
    let p15 := fun hu => cl480 hu p11 p13 a0
    let p16 := fun hu => cl475 hu a1 a0
    cl110 p14 p15 p16
  have cl494 : col 27 ≠ 1 → col 14 ≠ 0 → col 12 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl434 hu
    let p1 := fun hu => cl437 hu
    let p2 := of_not_ne (fun hu => cl493 hu a1 a2)
    let p3 := fun hu => cl266 p2 hu
    let p4 := of_not_ne (fun hu => cl122 hu p1 p3)
    let p5 := fun hu => cl390 hu p4
    let p6 := of_not_ne (fun hu => cl110 p5 a0 hu)
    let p7 := fun hu => cl275 hu p6
    let p8 := of_not_ne (fun hu => cl42 hu p0 p7)
    let p9 := fun hu => cl243 hu p8
    let p10 := fun hu => cl297 a2 hu
    let p11 := fun hu => cl260 p2 hu
    let p12 := of_not_ne (fun hu => cl58 a1 hu p11)
    let p13 := fun hu => cl316 p12 hu
    let p14 := of_not_ne (fun hu => cl154 p10 p13 hu)
    let p15 := fun hu => cl254 hu p14
    let p16 := of_not_ne (fun hu => cl30 p9 hu p15)
    let p17 := fun hu => cl440 hu
    let p18 := fun hu => cl425 p14 hu
    let p19 := of_not_ne (fun hu => cl166 hu p17 p18)
    let p20 := fun hu => cl411 hu p19
    let p21 := fun hu => cl255 hu a2
    let p22 := fun hu => cl488 hu p10 a0 p21
    let p23 := of_not_ne (fun hu => cl134 p20 hu p22)
    cl250 p16 p23
  have cl495 : col 14 ≠ 0 → col 12 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl494 hu a0 a1)
    let p1 := fun hu => cl394 p0 hu
    let p2 := fun hu => cl367 hu p0
    let p3 := of_not_ne (fun hu => cl493 hu a0 a1)
    let p4 := fun hu => cl263 p3 hu
    let p5 := of_not_ne (fun hu => cl82 hu p2 p4)
    let p6 := fun hu => cl234 hu p5
    let p7 := fun hu => cl433 hu
    let p8 := of_not_ne (fun hu => cl26 p6 p7 hu)
    let p9 := fun hu => cl242 p8 hu
    let p10 := of_not_ne (fun hu => cl134 hu p1 p9)
    let p11 := fun hu => cl440 hu
    let p12 := fun hu => cl297 a1 hu
    let p13 := fun hu => cl260 p3 hu
    let p14 := of_not_ne (fun hu => cl58 a0 hu p13)
    let p15 := fun hu => cl316 p14 hu
    let p16 := of_not_ne (fun hu => cl154 p12 p15 hu)
    let p17 := fun hu => cl425 p16 hu
    let p18 := of_not_ne (fun hu => cl166 hu p11 p17)
    cl411 p10 p18
  have cl496 : col 33 = 0 → col 12 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl249 hu a0
    let p1 := fun hu => cl297 a1 hu
    let p2 := fun hu => cl411 a0 hu
    let p3 := fun hu => cl440 hu
    let p4 := of_not_ne (fun hu => cl166 p2 p3 hu)
    let p5 := fun hu => cl425 hu p4
    let p6 := of_not_ne (fun hu => cl154 p1 hu p5)
    let p7 := fun hu => cl253 hu p6
    let p8 := of_not_ne (fun hu => cl495 hu a1)
    let p9 := fun hu => cl309 p8 hu
    let p10 := fun hu => cl435 hu
    let p11 := of_not_ne (fun hu => cl74 p9 p10 hu)
    let p12 := fun hu => cl248 hu p11
    cl30 p0 p7 p12
  have cl497 : col 33 ≠ 2 → col 12 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl496 hu a1
    let p1 := of_not_ne (fun hu => cl134 p0 hu a0)
    let p2 := fun hu => cl394 hu p1
    let p3 := fun hu => cl250 hu p1
    let p4 := of_not_ne (fun hu => cl495 hu a1)
    let p5 := fun hu => cl309 p4 hu
    let p6 := fun hu => cl435 hu
    let p7 := of_not_ne (fun hu => cl74 p5 p6 hu)
    let p8 := fun hu => cl248 hu p7
    let p9 := of_not_ne (fun hu => cl30 hu p3 p8)
    let p10 := fun hu => cl243 p9 hu
    let p11 := fun hu => cl434 hu
    let p12 := of_not_ne (fun hu => cl42 p10 p11 hu)
    let p13 := fun hu => cl275 p12 hu
    let p14 := of_not_ne (fun hu => cl110 hu p2 p13)
    let p15 := fun hu => cl59 p4 hu
    let p16 := of_not_ne (fun hu => cl481 p14 p15 a0 hu)
    let p17 := fun hu => cl390 p14 hu
    let p18 := fun hu => cl437 hu
    let p19 := of_not_ne (fun hu => cl122 p17 p18 hu)
    cl266 p16 p19
  have cl498 : col 12 = 0 → False := fun a0 =>
    let p0 := fun hu => cl433 hu
    let p1 := of_not_ne (fun hu => cl497 hu a0)
    let p2 := fun hu => cl242 hu p1
    let p3 := of_not_ne (fun hu => cl26 hu p0 p2)
    let p4 := fun hu => cl234 p3 hu
    let p5 := fun hu => cl297 a0 hu
    let p6 := fun hu => cl255 hu a0
    let p7 := of_not_ne (fun hu => cl488 p1 p5 hu p6)
    let p8 := fun hu => cl367 hu p7
    let p9 := of_not_ne (fun hu => cl495 hu a0)
    let p10 := fun hu => cl312 p9 hu
    let p11 := fun hu => cl436 hu
    let p12 := of_not_ne (fun hu => cl106 p10 p11 hu)
    let p13 := fun hu => cl365 hu p12
    cl82 p4 p8 p13
  have cl499 : col 12 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl498 hu
    let p1 := fun hu => cl483 hu
    cl50 p0 a0 p1
  have cl501 : col 16 = 1 → False := fun a0 =>
    let p0 := fun hu => cl292 hu a0
    cl499 p0
  have cl502 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl295 hu a0
    cl499 p0
  have cl504 : col 11 ≠ 1 → col 34 ≠ 0 → col 15 ≠ 1 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl492 hu a0 a1
    let p1 := fun hu => cl501 hu
    cl491 p0 p1 a0 a1 a2 a3
  have cl505 : col 19 = 0 → col 21 ≠ 2 → col 11 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl289 a2 hu
    let p1 := fun hu => cl466 hu
    let p2 := of_not_ne (fun hu => cl170 hu p0 p1)
    let p3 := fun hu => cl345 hu p2
    let p4 := fun hu => cl351 a0 hu
    let p5 := of_not_ne (fun hu => cl86 p4 hu a1)
    let p6 := fun hu => cl340 hu p5
    let p7 := fun hu => cl357 a0 hu
    let p8 := fun hu => cl283 a2 hu
    let p9 := of_not_ne (fun hu => cl102 p7 p8 hu)
    let p10 := fun hu => cl344 hu p9
    cl70 p3 p6 p10
  have cl506 : col 21 ≠ 2 → col 15 ≠ 1 → col 24 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl473 hu a1 a2
    let p2 := fun hu => cl204 hu a2
    let p3 := of_not_ne (fun hu => cl504 hu p1 a1 p2)
    let p4 := fun hu => cl286 p3 hu
    let p5 := of_not_ne (fun hu => cl138 p1 p4 hu)
    let p6 := fun hu => cl99 a2 hu
    let p7 := fun hu => cl216 hu a2
    let p8 := fun hu => cl283 p3 hu
    let p9 := fun hu => cl505 hu a0 p3
    let p10 := of_not_ne (fun hu => cl449 p5 p6 p7 hu p8 p9 a1)
    let p11 := fun hu => cl419 p10 hu
    let p12 := of_not_ne (fun hu => cl150 hu p0 p11)
    let p13 := fun hu => cl369 hu p12
    let p14 := fun hu => cl362 hu p10
    let p15 := of_not_ne (fun hu => cl78 p9 hu p14)
    let p16 := fun hu => cl352 p15 hu
    cl86 p13 p16 a0
  have cl507 : col 15 ≠ 1 → col 24 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl216 hu a1
    let p1 := fun hu => cl439 hu
    let p2 := of_not_ne (fun hu => cl506 hu a0 a1)
    let p3 := fun hu => cl374 p2 hu
    let p4 := of_not_ne (fun hu => cl162 hu p1 p3)
    let p5 := fun hu => cl306 hu p4
    let p6 := fun hu => cl473 hu a0 a1
    let p7 := fun hu => cl204 hu a1
    let p8 := of_not_ne (fun hu => cl504 hu p6 a0 p7)
    let p9 := fun hu => cl286 p8 hu
    let p10 := of_not_ne (fun hu => cl138 p6 p9 hu)
    let p11 := fun hu => cl305 hu p10
    let p12 := of_not_ne (fun hu => cl54 p5 hu p11)
    let p13 := fun hu => cl211 hu p12
    let p14 := fun hu => cl336 hu p4
    let p15 := fun hu => cl501 hu
    let p16 := of_not_ne (fun hu => cl66 p14 p15 hu)
    let p17 := fun hu => cl215 hu p16
    cl14 p0 p13 p17
  have cl508 : col 40 = 0 → col 34 ≠ 1 → col 24 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl216 hu a2
    let p1 := fun hu => cl336 hu a0
    let p2 := fun hu => cl501 hu
    let p3 := of_not_ne (fun hu => cl66 p1 p2 hu)
    let p4 := fun hu => cl215 hu p3
    let p5 := of_not_ne (fun hu => cl14 p0 hu p4)
    let p6 := fun hu => cl187 hu p5
    let p7 := fun hu => cl381 a2 hu
    let p8 := of_not_ne (fun hu => cl507 hu a2)
    let p9 := fun hu => cl325 p8 hu
    let p10 := of_not_ne (fun hu => cl130 p7 p9 hu)
    let p11 := fun hu => cl194 hu p10
    let p12 := of_not_ne (fun hu => cl6 hu p6 p11)
    let p13 := fun hu => cl195 p12 hu
    let p14 := fun hu => cl306 hu a0
    let p15 := fun hu => cl211 p5 hu
    let p16 := of_not_ne (fun hu => cl54 p14 p15 hu)
    let p17 := fun hu => cl305 p16 hu
    cl138 p13 a1 p17
  have cl509 : col 11 = 1 → col 24 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl286 a0 hu
    let p1 := fun hu => cl508 hu p0 a1
    let p2 := fun hu => cl439 hu
    let p3 := of_not_ne (fun hu => cl162 p1 p2 hu)
    let p4 := fun hu => cl374 hu p3
    let p5 := fun hu => cl505 hu p4 a0
    let p6 := fun hu => cl438 hu
    let p7 := fun hu => cl432 hu
    let p8 := of_not_ne (fun hu => cl507 hu a1)
    let p9 := fun hu => cl331 p8 hu
    let p10 := of_not_ne (fun hu => cl158 p7 p9 hu)
    let p11 := fun hu => cl422 hu p10
    let p12 := of_not_ne (fun hu => cl150 hu p6 p11)
    let p13 := fun hu => cl369 hu p12
    let p14 := of_not_ne (fun hu => cl86 p13 hu p4)
    let p15 := fun hu => cl352 hu p14
    let p16 := fun hu => cl417 hu p12
    let p17 := fun hu => cl328 p8 hu
    let p18 := of_not_ne (fun hu => cl146 p16 p17 hu)
    let p19 := fun hu => cl362 hu p18
    cl78 p5 p15 p19
  have cl510 : col 40 = 2 → col 24 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl502 hu
    let p1 := fun hu => cl509 hu a1
    let p2 := fun hu => cl486 hu p1
    let p3 := of_not_ne (fun hu => cl90 hu p0 p2)
    let p4 := fun hu => cl300 hu p3
    let p5 := fun hu => cl308 hu a0
    let p6 := of_not_ne (fun hu => cl54 p4 hu p5)
    let p7 := of_not_ne (fun hu => cl492 p6 p1 hu)
    let p8 := fun hu => cl414 p7 hu
    let p9 := fun hu => cl438 hu
    let p10 := fun hu => cl432 hu
    let p11 := of_not_ne (fun hu => cl507 hu a1)
    let p12 := fun hu => cl331 p11 hu
    let p13 := of_not_ne (fun hu => cl158 p10 p12 hu)
    let p14 := fun hu => cl422 hu p13
    let p15 := of_not_ne (fun hu => cl150 hu p9 p14)
    let p16 := fun hu => cl369 hu p15
    let p17 := fun hu => cl374 hu a0
    let p18 := of_not_ne (fun hu => cl86 p16 hu p17)
    let p19 := fun hu => cl352 hu p18
    let p20 := fun hu => cl417 hu p15
    let p21 := fun hu => cl328 p11 hu
    let p22 := of_not_ne (fun hu => cl146 p20 p21 hu)
    let p23 := fun hu => cl362 hu p22
    let p24 := of_not_ne (fun hu => cl78 hu p19 p23)
    let p25 := fun hu => cl357 p24 hu
    let p26 := fun hu => cl279 hu p3
    let p27 := of_not_ne (fun hu => cl46 p26 p1 hu)
    let p28 := fun hu => cl284 p27 hu
    let p29 := of_not_ne (fun hu => cl102 p25 hu p28)
    let p30 := fun hu => cl385 p29 hu
    let p31 := fun hu => cl354 p24 hu
    let p32 := fun hu => cl319 p11 hu
    let p33 := of_not_ne (fun hu => cl94 p31 p32 hu)
    let p34 := fun hu => cl380 p33 hu
    cl142 p8 p30 p34
  have cl511 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl510 hu a0
    let p2 := of_not_ne (fun hu => cl162 hu p0 p1)
    let p3 := of_not_ne (fun hu => cl508 p2 hu a0)
    let p4 := fun hu => cl415 p3 hu
    let p5 := fun hu => cl196 hu p3
    let p6 := fun hu => cl381 a0 hu
    let p7 := of_not_ne (fun hu => cl507 hu a0)
    let p8 := fun hu => cl325 p7 hu
    let p9 := of_not_ne (fun hu => cl130 p6 p8 hu)
    let p10 := fun hu => cl194 hu p9
    let p11 := of_not_ne (fun hu => cl6 hu p5 p10)
    let p12 := fun hu => cl189 p11 hu
    let p13 := fun hu => cl229 hu p7
    let p14 := of_not_ne (fun hu => cl22 p12 p13 hu)
    let p15 := fun hu => cl233 p14 hu
    let p16 := of_not_ne (fun hu => cl142 hu p4 p15)
    let p17 := fun hu => cl384 hu p16
    let p18 := fun hu => cl204 hu a0
    let p19 := fun hu => cl336 hu p2
    let p20 := fun hu => cl501 hu
    let p21 := of_not_ne (fun hu => cl66 p19 p20 hu)
    let p22 := fun hu => cl203 hu p21
    let p23 := of_not_ne (fun hu => cl10 p18 hu p22)
    let p24 := fun hu => cl208 p23 hu
    let p25 := fun hu => cl466 hu
    let p26 := of_not_ne (fun hu => cl170 hu p24 p25)
    let p27 := fun hu => cl345 hu p26
    let p28 := fun hu => cl335 p21 hu
    let p29 := of_not_ne (fun hu => cl70 p27 hu p28)
    let p30 := fun hu => cl343 p29 hu
    let p31 := fun hu => cl502 hu
    let p32 := fun hu => cl509 hu a0
    let p33 := fun hu => cl486 hu p32
    let p34 := of_not_ne (fun hu => cl90 hu p31 p33)
    let p35 := fun hu => cl279 hu p34
    let p36 := of_not_ne (fun hu => cl46 p35 p32 hu)
    let p37 := fun hu => cl284 p36 hu
    cl102 p17 p30 p37
  have cl512 : col 24 = 2 → col 5 ≠ 0 → col 1 ≠ 1 → col 9 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl220 hu a3
    let p1 := fun hu => cl227 hu a0
    let p2 := of_not_ne (fun hu => cl18 hu p0 p1)
    let p3 := fun hu => cl222 p2 hu
    let p4 := fun hu => cl431 hu
    let p5 := fun hu => cl271 a3 hu
    let p6 := of_not_ne (fun hu => cl126 p4 p5 hu)
    let p7 := fun hu => cl323 hu p6
    let p8 := of_not_ne (fun hu => cl62 p3 hu p7)
    let p9 := fun hu => cl325 p8 hu
    let p10 := fun hu => cl383 a0 hu
    let p11 := of_not_ne (fun hu => cl130 hu p9 p10)
    let p12 := fun hu => cl192 hu p11
    let p13 := fun hu => cl229 hu p8
    let p14 := of_not_ne (fun hu => cl22 a1 p13 hu)
    let p15 := fun hu => cl191 hu p14
    cl6 p12 a2 p15
  have cl513 : col 5 ≠ 0 → col 1 ≠ 1 → col 9 = 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl511 hu
    let p1 := fun hu => cl512 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => cl98 p0 hu p1)
    let p3 := fun hu => cl382 p2 hu
    let p4 := fun hu => cl217 hu p2
    let p5 := of_not_ne (fun hu => cl14 hu p4 a3)
    let p6 := fun hu => cl186 hu p5
    let p7 := of_not_ne (fun hu => cl6 p6 a1 hu)
    let p8 := fun hu => cl194 p7 hu
    let p9 := of_not_ne (fun hu => cl130 hu p3 p8)
    let p10 := fun hu => cl324 hu p9
    let p11 := fun hu => cl191 p7 hu
    let p12 := of_not_ne (fun hu => cl22 a0 hu p11)
    let p13 := fun hu => cl229 p12 hu
    let p14 := fun hu => cl431 hu
    let p15 := fun hu => cl271 a2 hu
    let p16 := of_not_ne (fun hu => cl126 p14 p15 hu)
    let p17 := fun hu => cl323 hu p16
    cl62 p10 p13 p17
  have cl514 : col 5 = 0 → col 23 ≠ 0 → col 15 ≠ 2 → col 35 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl228 a0 hu
    let p1 := of_not_ne (fun hu => cl62 p0 hu a2)
    let p2 := fun hu => cl319 p1 hu
    let p3 := fun hu => cl231 a0 hu
    let p4 := of_not_ne (fun hu => cl142 p3 a3 hu)
    let p5 := fun hu => cl380 hu p4
    cl94 a1 p2 p5
  have cl515 : col 5 ≠ 0 → col 9 = 1 → col 35 ≠ 1 → col 3 ≠ 2 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl513 a0 hu a1 a3)
    let p1 := fun hu => cl196 p0 hu
    let p2 := of_not_ne (fun hu => cl138 hu p1 a4)
    let p3 := fun hu => cl414 p2 hu
    let p4 := fun hu => cl190 p0 hu
    let p5 := of_not_ne (fun hu => cl22 a0 p4 hu)
    let p6 := fun hu => cl233 p5 hu
    cl142 p3 a2 p6
  have cl516 : col 21 = 1 → col 16 = 2 → col 11 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl340 hu a0
    let p1 := fun hu => cl335 a1 hu
    let p2 := of_not_ne (fun hu => cl70 hu p0 p1)
    let p3 := fun hu => cl345 p2 hu
    let p4 := fun hu => cl290 a2 hu
    let p5 := of_not_ne (fun hu => cl170 p3 hu p4)
    let p6 := fun hu => cl208 hu p5
    let p7 := fun hu => cl203 hu a1
    let p8 := of_not_ne (fun hu => cl10 hu p6 p7)
    let p9 := fun hu => cl198 p8 hu
    let p10 := fun hu => cl430 hu
    let p11 := fun hu => cl397 hu p5
    let p12 := of_not_ne (fun hu => cl114 p10 p11 hu)
    let p13 := fun hu => cl269 hu p12
    let p14 := of_not_ne (fun hu => cl38 p9 hu p13)
    let p15 := fun hu => cl342 p2 hu
    let p16 := fun hu => cl284 a2 hu
    let p17 := of_not_ne (fun hu => cl102 p15 hu p16)
    let p18 := fun hu => cl385 p17 hu
    let p19 := fun hu => cl215 hu a1
    let p20 := fun hu => cl287 a2 hu
    let p21 := of_not_ne (fun hu => cl515 hu p14 p18 p19 p20)
    let p22 := fun hu => cl228 p21 hu
    let p23 := fun hu => cl431 hu
    let p24 := fun hu => cl271 p14 hu
    let p25 := of_not_ne (fun hu => cl126 p23 p24 hu)
    let p26 := fun hu => cl323 hu p25
    let p27 := of_not_ne (fun hu => cl62 p22 hu p26)
    let p28 := fun hu => cl328 p27 hu
    let p29 := of_not_ne (fun hu => cl514 p21 hu p26 p18)
    let p30 := fun hu => cl354 hu p29
    let p31 := fun hu => cl352 hu a0
    let p32 := of_not_ne (fun hu => cl78 p30 p31 hu)
    let p33 := fun hu => cl362 p32 hu
    let p34 := of_not_ne (fun hu => cl146 hu p28 p33)
    let p35 := fun hu => cl370 a0 hu
    let p36 := fun hu => cl432 hu
    let p37 := fun hu => cl331 p27 hu
    let p38 := of_not_ne (fun hu => cl158 p36 p37 hu)
    let p39 := fun hu => cl422 hu p38
    let p40 := of_not_ne (fun hu => cl150 hu p35 p39)
    cl417 p34 p40
  have cl517 : col 25 = 1 → col 5 = 0 → col 15 ≠ 2 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl358 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu p0 a3)
    let p2 := fun hu => cl385 a0 hu
    let p3 := of_not_ne (fun hu => cl514 a1 hu a2 p2)
    cl354 p1 p3
  have cl518 : col 9 ≠ 1 → col 15 = 1 → col 24 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl511 hu
    let p1 := of_not_ne (fun hu => cl98 p0 a2 hu)
    let p2 := of_not_ne (fun hu => cl454 a1 a2 hu a0)
    cl383 p1 p2
  have cl519 : col 5 = 0 → col 15 ≠ 2 → col 19 ≠ 2 → col 17 ≠ 2 → col 2 ≠ 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl517 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl102 hu p0 a5)
    let p2 := fun hu => cl342 hu p1
    let p3 := of_not_ne (fun hu => cl70 p2 hu a3)
    let p4 := fun hu => cl346 p3 hu
    let p5 := fun hu => cl461 a1 hu
    let p6 := of_not_ne (fun hu => cl170 hu p4 p5)
    let p7 := fun hu => cl207 hu p6
    let p8 := of_not_ne (fun hu => cl10 p7 hu a4)
    let p9 := fun hu => cl199 p8 hu
    let p10 := fun hu => cl228 a0 hu
    let p11 := of_not_ne (fun hu => cl62 p10 hu a1)
    let p12 := fun hu => cl205 p8 hu
    cl518 p9 p11 p12
  have cl520 : col 15 = 1 → col 9 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl518 a1 a0 hu)
    let p1 := fun hu => cl205 hu p0
    let p2 := of_not_ne (fun hu => cl10 hu p1 a2)
    let p3 := fun hu => cl431 hu
    let p4 := fun hu => cl322 a0 hu
    let p5 := of_not_ne (fun hu => cl126 p3 p4 hu)
    let p6 := fun hu => cl272 hu p5
    let p7 := of_not_ne (fun hu => cl38 hu a1 p6)
    cl198 p2 p7
  have cl522 : col 2 = 0 → col 9 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl207 a0 hu
    let p2 := fun hu => cl204 a0 hu
    let p3 := fun hu => cl465 p2 hu
    let p4 := of_not_ne (fun hu => cl170 p1 hu p3)
    let p5 := fun hu => cl397 hu p4
    let p6 := fun hu => cl198 a0 hu
    let p7 := of_not_ne (fun hu => cl38 p6 a1 hu)
    let p8 := fun hu => cl269 p7 hu
    cl114 p0 p5 p8
  have cl523 : col 9 ≠ 1 → col 15 ≠ 2 → col 40 = 0 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl336 hu a2
    let p1 := fun hu => cl501 hu
    let p2 := of_not_ne (fun hu => cl66 p0 p1 hu)
    let p3 := fun hu => cl203 hu p2
    let p4 := fun hu => cl520 hu a0 p3
    let p5 := fun hu => cl522 hu a0
    let p6 := of_not_ne (fun hu => cl504 a3 hu p4 p5)
    let p7 := fun hu => cl414 p6 hu
    let p8 := of_not_ne (fun hu => cl62 hu p4 a1)
    let p9 := fun hu => cl228 hu p8
    let p10 := fun hu => cl195 hu p6
    let p11 := fun hu => cl324 p8 hu
    let p12 := fun hu => cl511 hu
    let p13 := of_not_ne (fun hu => cl10 p5 hu p3)
    let p14 := fun hu => cl205 p13 hu
    let p15 := of_not_ne (fun hu => cl98 p12 p14 hu)
    let p16 := fun hu => cl383 p15 hu
    let p17 := of_not_ne (fun hu => cl130 p11 hu p16)
    let p18 := fun hu => cl193 hu p17
    let p19 := of_not_ne (fun hu => cl6 p10 p18 hu)
    let p20 := fun hu => cl191 p19 hu
    let p21 := of_not_ne (fun hu => cl22 p9 hu p20)
    let p22 := fun hu => cl232 p21 hu
    let p23 := fun hu => cl372 hu a2
    let p24 := fun hu => cl502 hu
    let p25 := fun hu => cl486 hu a3
    let p26 := of_not_ne (fun hu => cl90 hu p24 p25)
    let p27 := fun hu => cl279 hu p26
    let p28 := of_not_ne (fun hu => cl46 p27 a3 hu)
    let p29 := fun hu => cl516 hu p2 p28
    let p30 := of_not_ne (fun hu => cl86 p23 p29 hu)
    let p31 := fun hu => cl208 p13 hu
    let p32 := fun hu => cl461 a1 hu
    let p33 := of_not_ne (fun hu => cl170 hu p31 p32)
    let p34 := fun hu => cl345 hu p33
    let p35 := fun hu => cl335 p2 hu
    let p36 := of_not_ne (fun hu => cl70 p34 hu p35)
    let p37 := fun hu => cl343 p36 hu
    let p38 := fun hu => cl284 p28 hu
    let p39 := of_not_ne (fun hu => cl102 hu p37 p38)
    let p40 := fun hu => cl357 hu p39
    let p41 := of_not_ne (fun hu => cl474 p30 hu p40 p4)
    let p42 := fun hu => cl380 p41 hu
    cl142 p7 p22 p42
  have cl524 : col 15 ≠ 2 → col 40 = 0 → col 11 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl523 hu a0 a1 a2)
    let p1 := fun hu => cl199 hu p0
    let p2 := fun hu => cl336 hu a1
    let p3 := fun hu => cl501 hu
    let p4 := of_not_ne (fun hu => cl66 p2 p3 hu)
    let p5 := fun hu => cl203 hu p4
    let p6 := of_not_ne (fun hu => cl10 hu p1 p5)
    let p7 := fun hu => cl207 p6 hu
    let p8 := fun hu => cl461 a0 hu
    let p9 := of_not_ne (fun hu => cl170 p7 hu p8)
    let p10 := fun hu => cl346 hu p9
    let p11 := fun hu => cl335 p4 hu
    let p12 := of_not_ne (fun hu => cl70 hu p10 p11)
    let p13 := fun hu => cl342 p12 hu
    let p14 := fun hu => cl502 hu
    let p15 := fun hu => cl486 hu a2
    let p16 := of_not_ne (fun hu => cl90 hu p14 p15)
    let p17 := fun hu => cl279 hu p16
    let p18 := of_not_ne (fun hu => cl46 p17 a2 hu)
    let p19 := fun hu => cl284 p18 hu
    let p20 := of_not_ne (fun hu => cl102 p13 hu p19)
    let p21 := fun hu => cl372 hu a1
    let p22 := fun hu => cl516 hu p4 p18
    let p23 := of_not_ne (fun hu => cl86 p21 p22 hu)
    let p24 := fun hu => cl353 hu p23
    let p25 := fun hu => cl519 hu a0 p24 p11 p5 p19
    let p26 := fun hu => cl215 hu p4
    let p27 := fun hu => cl287 p18 hu
    let p28 := of_not_ne (fun hu => cl515 p25 p0 hu p26 p27)
    cl385 p20 p28
  have cl525 : col 40 = 0 → col 11 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl431 hu
    let p1 := of_not_ne (fun hu => cl524 hu a0 a1)
    let p2 := fun hu => cl323 p1 hu
    let p3 := of_not_ne (fun hu => cl126 p0 hu p2)
    let p4 := fun hu => cl271 hu p3
    let p5 := fun hu => cl522 hu p4
    let p6 := fun hu => cl336 hu a0
    let p7 := fun hu => cl501 hu
    let p8 := of_not_ne (fun hu => cl66 p6 p7 hu)
    let p9 := fun hu => cl203 hu p8
    let p10 := of_not_ne (fun hu => cl10 p5 hu p9)
    let p11 := fun hu => cl208 p10 hu
    let p12 := fun hu => cl466 hu
    let p13 := of_not_ne (fun hu => cl170 hu p11 p12)
    let p14 := fun hu => cl345 hu p13
    let p15 := fun hu => cl335 p8 hu
    let p16 := of_not_ne (fun hu => cl70 p14 hu p15)
    let p17 := fun hu => cl372 hu a0
    let p18 := fun hu => cl502 hu
    let p19 := fun hu => cl486 hu a1
    let p20 := of_not_ne (fun hu => cl90 hu p18 p19)
    let p21 := fun hu => cl279 hu p20
    let p22 := of_not_ne (fun hu => cl46 p21 a1 hu)
    let p23 := fun hu => cl516 hu p8 p22
    let p24 := of_not_ne (fun hu => cl86 p17 p23 hu)
    let p25 := fun hu => cl320 p1 hu
    let p26 := fun hu => cl65 hu p1
    let p27 := of_not_ne (fun hu => cl474 p24 p25 hu p26)
    let p28 := fun hu => cl357 p27 hu
    let p29 := fun hu => cl284 p22 hu
    let p30 := of_not_ne (fun hu => cl102 p28 hu p29)
    cl343 p16 p30
  have cl526 : col 25 = 1 → col 15 ≠ 2 → col 11 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl502 hu
    let p1 := fun hu => cl486 hu a2
    let p2 := of_not_ne (fun hu => cl90 hu p0 p1)
    let p3 := fun hu => cl300 hu p2
    let p4 := fun hu => cl525 hu a2
    let p5 := fun hu => cl439 hu
    let p6 := of_not_ne (fun hu => cl162 p4 p5 hu)
    let p7 := fun hu => cl308 hu p6
    let p8 := of_not_ne (fun hu => cl54 p3 hu p7)
    let p9 := of_not_ne (fun hu => cl492 p8 a2 hu)
    let p10 := fun hu => cl195 hu p9
    let p11 := fun hu => cl501 hu
    let p12 := fun hu => cl338 hu p6
    let p13 := of_not_ne (fun hu => cl66 hu p11 p12)
    let p14 := fun hu => cl213 hu p13
    let p15 := fun hu => cl211 hu p8
    let p16 := of_not_ne (fun hu => cl14 p14 p15 hu)
    let p17 := fun hu => cl188 hu p16
    let p18 := of_not_ne (fun hu => cl6 p10 hu p17)
    let p19 := fun hu => cl190 p18 hu
    let p20 := fun hu => cl414 p9 hu
    let p21 := fun hu => cl385 a0 hu
    let p22 := of_not_ne (fun hu => cl142 p20 p21 hu)
    let p23 := fun hu => cl233 hu p22
    let p24 := of_not_ne (fun hu => cl22 hu p19 p23)
    let p25 := fun hu => cl228 p24 hu
    let p26 := of_not_ne (fun hu => cl62 p25 hu a1)
    let p27 := fun hu => cl328 p26 hu
    let p28 := of_not_ne (fun hu => cl517 a0 p24 a1 hu)
    let p29 := fun hu => cl362 p28 hu
    let p30 := of_not_ne (fun hu => cl146 hu p27 p29)
    let p31 := fun hu => cl417 p30 hu
    let p32 := fun hu => cl438 hu
    let p33 := fun hu => cl432 hu
    let p34 := fun hu => cl331 p26 hu
    let p35 := of_not_ne (fun hu => cl158 p33 p34 hu)
    let p36 := fun hu => cl422 hu p35
    cl150 p31 p32 p36
  have cl527 : col 15 = 1 → col 19 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl432 hu
    let p2 := fun hu => cl331 a0 hu
    let p3 := of_not_ne (fun hu => cl158 p1 p2 hu)
    let p4 := fun hu => cl422 hu p3
    let p5 := of_not_ne (fun hu => cl150 hu p0 p4)
    let p6 := fun hu => cl369 hu p5
    let p7 := of_not_ne (fun hu => cl86 p6 hu a2)
    let p8 := fun hu => cl352 hu p7
    let p9 := fun hu => cl417 hu p5
    let p10 := fun hu => cl328 a0 hu
    let p11 := of_not_ne (fun hu => cl146 p9 p10 hu)
    let p12 := fun hu => cl362 hu p11
    cl78 a1 p8 p12
  have cl528 : col 15 ≠ 2 → col 11 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl526 hu a0 a1
    let p2 := fun hu => cl502 hu
    let p3 := fun hu => cl486 hu a1
    let p4 := of_not_ne (fun hu => cl90 hu p2 p3)
    let p5 := fun hu => cl279 hu p4
    let p6 := of_not_ne (fun hu => cl46 p5 a1 hu)
    let p7 := fun hu => cl284 p6 hu
    let p8 := of_not_ne (fun hu => cl102 hu p1 p7)
    let p9 := fun hu => cl357 hu p8
    let p10 := fun hu => cl525 hu a1
    let p11 := fun hu => cl439 hu
    let p12 := of_not_ne (fun hu => cl162 p10 p11 hu)
    let p13 := fun hu => cl374 hu p12
    let p14 := fun hu => cl527 hu p9 p13
    let p15 := of_not_ne (fun hu => cl62 hu p14 a0)
    let p16 := fun hu => cl228 hu p15
    let p17 := fun hu => cl300 hu p4
    let p18 := fun hu => cl308 hu p12
    let p19 := of_not_ne (fun hu => cl54 p17 hu p18)
    let p20 := of_not_ne (fun hu => cl492 p19 a1 hu)
    let p21 := fun hu => cl195 hu p20
    let p22 := fun hu => cl501 hu
    let p23 := fun hu => cl338 hu p12
    let p24 := of_not_ne (fun hu => cl66 hu p22 p23)
    let p25 := fun hu => cl213 hu p24
    let p26 := fun hu => cl211 hu p19
    let p27 := of_not_ne (fun hu => cl14 p25 p26 hu)
    let p28 := fun hu => cl188 hu p27
    let p29 := of_not_ne (fun hu => cl6 p21 hu p28)
    let p30 := fun hu => cl190 p29 hu
    let p31 := of_not_ne (fun hu => cl22 p16 p30 hu)
    let p32 := fun hu => cl233 p31 hu
    let p33 := of_not_ne (fun hu => cl447 p15 p32 hu p1 p9)
    let p34 := fun hu => cl419 p33 hu
    let p35 := of_not_ne (fun hu => cl150 hu p0 p34)
    let p36 := fun hu => cl369 hu p35
    let p37 := fun hu => cl362 hu p33
    let p38 := of_not_ne (fun hu => cl78 p9 hu p37)
    let p39 := fun hu => cl352 p38 hu
    cl86 p36 p39 p13
  have cl529 : col 11 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl511 hu
    let p1 := fun hu => cl501 hu
    let p2 := fun hu => cl525 hu a0
    let p3 := fun hu => cl439 hu
    let p4 := of_not_ne (fun hu => cl162 p2 p3 hu)
    let p5 := fun hu => cl338 hu p4
    let p6 := of_not_ne (fun hu => cl66 hu p1 p5)
    let p7 := fun hu => cl213 hu p6
    let p8 := fun hu => cl502 hu
    let p9 := fun hu => cl486 hu a0
    let p10 := of_not_ne (fun hu => cl90 hu p8 p9)
    let p11 := fun hu => cl300 hu p10
    let p12 := fun hu => cl308 hu p4
    let p13 := of_not_ne (fun hu => cl54 p11 hu p12)
    let p14 := fun hu => cl211 hu p13
    let p15 := of_not_ne (fun hu => cl14 p7 p14 hu)
    let p16 := fun hu => cl218 p15 hu
    let p17 := of_not_ne (fun hu => cl98 p0 hu p16)
    let p18 := fun hu => cl226 hu p17
    let p19 := of_not_ne (fun hu => cl528 hu a0)
    let p20 := fun hu => cl224 hu p19
    let p21 := of_not_ne (fun hu => cl18 hu p18 p20)
    let p22 := fun hu => cl219 p21 hu
    let p23 := fun hu => cl431 hu
    let p24 := fun hu => cl323 p19 hu
    let p25 := of_not_ne (fun hu => cl126 p23 hu p24)
    let p26 := fun hu => cl271 hu p25
    let p27 := fun hu => cl201 hu p6
    let p28 := fun hu => cl205 hu p17
    let p29 := of_not_ne (fun hu => cl10 p27 p28 hu)
    let p30 := fun hu => cl200 p29 hu
    cl38 p22 p26 p30
  have cl531 : col 11 = 2 → False := fun a0 =>
    let p0 := fun hu => cl49 hu a0
    cl529 p0
  have cl532 : col 25 = 1 → False := fun a0 =>
    let p0 := fun hu => cl283 hu a0
    cl529 p0
  have cl533 : col 34 = 1 → False := fun a0 =>
    let p0 := fun hu => cl286 hu a0
    cl529 p0
  have cl534 : col 42 = 1 → False := fun a0 =>
    let p0 := fun hu => cl289 hu a0
    cl529 p0
  have cl535 : col 42 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl534 hu
    let p1 := fun hu => cl466 hu
    cl170 a0 p0 p1
  have cl536 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl207 a0 hu
    cl535 p0
  have cl537 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl345 a0 hu
    cl535 p0
  have cl538 : col 19 ≠ 1 → col 19 ≠ 2 → col 15 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl78 hu a0 a1)
    let p1 := fun hu => cl357 p0 hu
    let p2 := fun hu => cl532 hu
    let p3 := of_not_ne (fun hu => cl102 p1 p2 hu)
    let p4 := fun hu => cl386 p3 hu
    let p5 := fun hu => cl507 a2 hu
    let p6 := fun hu => cl536 hu
    let p7 := fun hu => cl439 hu
    let p8 := of_not_ne (fun hu => cl529 hu)
    let p9 := of_not_ne (fun hu => cl505 p0 hu p8)
    let p10 := fun hu => cl374 p9 hu
    let p11 := of_not_ne (fun hu => cl162 hu p7 p10)
    let p12 := fun hu => cl336 hu p11
    let p13 := fun hu => cl501 hu
    let p14 := of_not_ne (fun hu => cl66 p12 p13 hu)
    let p15 := fun hu => cl203 hu p14
    let p16 := of_not_ne (fun hu => cl10 p6 hu p15)
    let p17 := fun hu => cl205 p16 hu
    let p18 := of_not_ne (fun hu => cl98 p5 p17 hu)
    let p19 := fun hu => cl227 hu p18
    let p20 := fun hu => cl531 hu
    let p21 := fun hu => cl443 hu p19 p5 p1 a0 a2 p20
    let p22 := fun hu => cl533 hu
    let p23 := of_not_ne (fun hu => cl138 p21 p22 hu)
    let p24 := fun hu => cl197 hu p23
    let p25 := fun hu => cl444 hu p4 p24 p1 a0 a2
    let p26 := fun hu => cl383 p18 hu
    let p27 := of_not_ne (fun hu => cl130 p25 hu p26)
    let p28 := fun hu => cl306 hu p11
    let p29 := fun hu => cl305 hu p23
    let p30 := of_not_ne (fun hu => cl54 p28 hu p29)
    let p31 := fun hu => cl211 hu p30
    cl445 p27 p24 p5 p31
  have cl539 : col 24 ≠ 1 → col 3 ≠ 0 → col 13 ≠ 2 → col 15 = 2 → col 36 ≠ 2 → col 19 ≠ 0 → col 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl532 hu
    let p1 := fun hu => cl449 hu a0 a1 a4 p0 a5 a6
    let p2 := fun hu => cl531 hu
    cl451 a3 p1 a0 a1 p0 a5 a2 p2
  have cl540 : col 36 ≠ 2 → col 19 = 1 → col 15 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl501 hu
    let p1 := fun hu => cl352 a1 hu
    let p2 := fun hu => cl361 a1 hu
    let p3 := of_not_ne (fun hu => cl146 hu p2 a0)
    let p4 := fun hu => cl417 p3 hu
    let p5 := fun hu => cl438 hu
    let p6 := of_not_ne (fun hu => cl150 p4 p5 hu)
    let p7 := fun hu => cl371 hu p6
    let p8 := of_not_ne (fun hu => cl86 hu p1 p7)
    let p9 := fun hu => cl372 p8 hu
    let p10 := fun hu => cl439 hu
    let p11 := of_not_ne (fun hu => cl162 p9 p10 hu)
    let p12 := fun hu => cl338 hu p11
    let p13 := of_not_ne (fun hu => cl66 hu p0 p12)
    let p14 := fun hu => cl213 hu p13
    let p15 := fun hu => cl308 hu p11
    let p16 := fun hu => cl327 hu p3
    let p17 := of_not_ne (fun hu => cl62 p16 a2 hu)
    let p18 := fun hu => cl79 hu a1
    let p19 := of_not_ne (fun hu => cl539 hu p14 p15 p17 a0 p18 a2)
    let p20 := fun hu => cl226 hu p19
    let p21 := fun hu => cl224 hu p17
    let p22 := of_not_ne (fun hu => cl18 hu p20 p21)
    let p23 := fun hu => cl219 p22 hu
    let p24 := fun hu => cl431 hu
    let p25 := fun hu => cl323 p17 hu
    let p26 := of_not_ne (fun hu => cl126 p24 hu p25)
    let p27 := fun hu => cl271 hu p26
    let p28 := fun hu => cl536 hu
    let p29 := fun hu => cl205 hu p19
    let p30 := of_not_ne (fun hu => cl10 p28 p29 hu)
    let p31 := fun hu => cl200 p30 hu
    cl38 p23 p27 p31
  have cl541 : col 1 = 2 → col 35 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl533 hu
    let p1 := fun hu => cl197 a0 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl414 p2 hu
    let p4 := fun hu => cl191 a0 hu
    let p5 := of_not_ne (fun hu => cl22 a2 hu p4)
    let p6 := fun hu => cl232 p5 hu
    cl142 p3 p6 a1
  have cl542 : col 19 = 1 → col 15 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl438 hu
    let p2 := of_not_ne (fun hu => cl540 hu a0 a1)
    let p3 := fun hu => cl419 p2 hu
    let p4 := of_not_ne (fun hu => cl150 hu p1 p3)
    let p5 := fun hu => cl369 hu p4
    let p6 := fun hu => cl352 a0 hu
    let p7 := of_not_ne (fun hu => cl86 p5 p6 hu)
    let p8 := fun hu => cl374 p7 hu
    let p9 := of_not_ne (fun hu => cl162 hu p0 p8)
    let p10 := fun hu => cl306 hu p9
    let p11 := fun hu => cl329 hu p2
    let p12 := of_not_ne (fun hu => cl62 hu a1 p11)
    let p13 := fun hu => cl324 p12 hu
    let p14 := fun hu => cl507 a1 hu
    let p15 := fun hu => cl536 hu
    let p16 := fun hu => cl336 hu p9
    let p17 := fun hu => cl501 hu
    let p18 := of_not_ne (fun hu => cl66 p16 p17 hu)
    let p19 := fun hu => cl203 hu p18
    let p20 := of_not_ne (fun hu => cl10 p15 hu p19)
    let p21 := fun hu => cl205 p20 hu
    let p22 := of_not_ne (fun hu => cl98 p14 p21 hu)
    let p23 := fun hu => cl383 p22 hu
    let p24 := of_not_ne (fun hu => cl130 p13 hu p23)
    let p25 := fun hu => cl318 p12 hu
    let p26 := fun hu => cl355 a0 hu
    let p27 := of_not_ne (fun hu => cl94 p25 p26 hu)
    let p28 := fun hu => cl380 p27 hu
    let p29 := fun hu => cl228 hu p12
    let p30 := fun hu => cl541 hu p28 p29
    let p31 := of_not_ne (fun hu => cl445 p24 p30 p14 hu)
    let p32 := fun hu => cl211 p31 hu
    let p33 := of_not_ne (fun hu => cl54 p10 p32 hu)
    let p34 := fun hu => cl193 hu p24
    let p35 := of_not_ne (fun hu => cl6 hu p34 p30)
    let p36 := fun hu => cl195 p35 hu
    let p37 := fun hu => cl533 hu
    let p38 := of_not_ne (fun hu => cl138 p36 p37 hu)
    cl305 p33 p38
  have cl543 : col 16 = 2 → col 21 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl338 a0 hu
    let p2 := of_not_ne (fun hu => cl162 hu p0 p1)
    let p3 := fun hu => cl372 hu p2
    let p4 := fun hu => cl537 hu
    let p5 := fun hu => cl335 a0 hu
    let p6 := of_not_ne (fun hu => cl70 p4 hu p5)
    let p7 := fun hu => cl340 p6 hu
    cl86 p3 p7 a1
  have cl544 : col 15 = 0 → col 15 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl533 hu
    let p1 := fun hu => cl542 hu a1
    let p2 := of_not_ne (fun hu => cl538 p1 hu a1)
    let p3 := fun hu => cl362 p2 hu
    let p4 := fun hu => cl532 hu
    let p5 := fun hu => cl80 hu p2
    let p6 := of_not_ne (fun hu => cl447 a0 hu p3 p4 p5)
    let p7 := fun hu => cl416 hu p6
    let p8 := of_not_ne (fun hu => cl138 hu p0 p7)
    let p9 := fun hu => cl195 hu p8
    let p10 := fun hu => cl228 hu a0
    let p11 := fun hu => cl233 hu p6
    let p12 := of_not_ne (fun hu => cl22 p10 hu p11)
    let p13 := fun hu => cl190 hu p12
    let p14 := fun hu => cl537 hu
    let p15 := fun hu => cl501 hu
    let p16 := fun hu => cl353 p2 hu
    let p17 := fun hu => cl543 hu p16
    let p18 := of_not_ne (fun hu => cl66 hu p15 p17)
    let p19 := fun hu => cl213 hu p18
    let p20 := fun hu => cl470 hu p5 p14 p8 a1 p19
    cl6 p9 p13 p20
  have cl545 : col 19 ≠ 1 → col 15 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl501 hu
    let p1 := of_not_ne (fun hu => cl538 a0 hu a1)
    let p2 := fun hu => cl353 p1 hu
    let p3 := fun hu => cl543 hu p2
    let p4 := of_not_ne (fun hu => cl66 hu p0 p3)
    let p5 := fun hu => cl213 hu p4
    let p6 := fun hu => cl336 p4 hu
    let p7 := fun hu => cl439 hu
    let p8 := of_not_ne (fun hu => cl162 p6 p7 hu)
    let p9 := fun hu => cl308 hu p8
    let p10 := fun hu => cl544 hu a1
    let p11 := of_not_ne (fun hu => cl62 p10 a1 hu)
    let p12 := fun hu => cl329 p11 hu
    let p13 := fun hu => cl80 hu p1
    let p14 := of_not_ne (fun hu => cl539 hu p5 p9 p11 p12 p13 a1)
    let p15 := fun hu => cl226 hu p14
    let p16 := fun hu => cl224 hu p11
    let p17 := of_not_ne (fun hu => cl18 hu p15 p16)
    let p18 := fun hu => cl219 p17 hu
    let p19 := fun hu => cl431 hu
    let p20 := fun hu => cl323 p11 hu
    let p21 := of_not_ne (fun hu => cl126 p19 hu p20)
    let p22 := fun hu => cl271 hu p21
    let p23 := fun hu => cl536 hu
    let p24 := fun hu => cl205 hu p14
    let p25 := of_not_ne (fun hu => cl10 p23 p24 hu)
    let p26 := fun hu => cl200 p25 hu
    cl38 p18 p22 p26
  have cl546 : col 15 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl542 hu a0
    cl545 p0 a0
  have cl561 : col 21 = 0 → False := fun a0 =>
    let p0 := fun hu => cl351 hu a0
    let p1 := fun hu => cl88 a0 hu
    let p2 := fun hu => cl527 hu p0 p1
    let p3 := fun hu => cl542 hu p2
    cl545 p3 p2
  have cl564 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl81 hu a0
    let p1 := fun hu => cl80 hu a0
    let p2 := fun hu => cl353 a0 hu
    let p3 := fun hu => cl527 hu p1 p2
    cl545 p0 p3
  have cl565 : col 2 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl536 hu
    let p1 := of_not_ne (fun hu => cl10 p0 hu a0)
    let p2 := fun hu => cl199 p1 hu
    let p3 := of_not_ne (fun hu => cl546 hu)
    let p4 := fun hu => cl205 p1 hu
    cl518 p2 p3 p4
  have cl567 : col 16 = 2 → False := fun a0 =>
    let p0 := fun hu => cl203 hu a0
    cl565 p0
  have cl569 : col 16 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl501 hu
    let p1 := fun hu => cl567 hu
    cl66 a0 p0 p1
  have cl572 : col 40 = 0 → False := fun a0 =>
    let p0 := fun hu => cl336 hu a0
    cl569 p0
  have cl574 : col 40 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl572 hu
    let p1 := fun hu => cl439 hu
    cl162 p0 p1 a0
  have cl577 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl374 a0 hu
    cl574 p0
  have cl579 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl577 hu
    let p1 := of_not_ne (fun hu => cl529 hu)
    cl505 a0 p0 p1
  have cl580 : False := 
    let p0 := fun hu => cl579 hu
    let p1 := fun hu => cl564 hu
    let p2 := of_not_ne (fun hu => cl78 p0 hu p1)
    let p3 := fun hu => cl561 hu
    let p4 := fun hu => cl577 hu
    let p5 := of_not_ne (fun hu => cl86 p3 hu p4)
    cl352 p2 p5
  exact cl580
