import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27514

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

end PEqualNP.Outside.L_lib_27514

open PEqualNP.Outside.L_lib_27514 in
theorem PEqualNP.Outside.L_lib_27514 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 8), (0, 25), (0, 31), (1, 21), (1, 29), (1, 40), (2, 7), (2, 10), (2, 21), (2, 26), (3, 11), (3, 16), (3, 31), (4, 12), (4, 20), (4, 25), (4, 38), (5, 19), (5, 36), (5, 37), (5, 41), (6, 19), (6, 31), (6, 41), (7, 10), (7, 26), (7, 40), (8, 15), (8, 22), (8, 27), (9, 12), (9, 24), (9, 38), (10, 21), (10, 40), (11, 28), (11, 36), (11, 37), (12, 25), (13, 16), (13, 20), (13, 31), (14, 18), (14, 26), (14, 27), (14, 33), (15, 31), (15, 41), (16, 32), (16, 37), (17, 27), (17, 32), (17, 33), (17, 35), (18, 28), (18, 34), (18, 36), (19, 23), (19, 39), (20, 24), (20, 27), (20, 32), (20, 38), (21, 30), (22, 29), (22, 40), (23, 31), (23, 35), (24, 25), (26, 30), (26, 36), (26, 41), (28, 31), (29, 30), (31, 34), (31, 42), (32, 39), (33, 34), (33, 42), (35, 39), (35, 42), (37, 39)] →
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
  let col : ℕ → Fin 3 := fun n => perm (col0 2) (col0 7) (col0 n)
  have h : ∀ e ∈ [(0, 8), (0, 25), (0, 31), (1, 21), (1, 29), (1, 40), (2, 7), (2, 10), (2, 21), (2, 26), (3, 11), (3, 16), (3, 31), (4, 12), (4, 20), (4, 25), (4, 38), (5, 19), (5, 36), (5, 37), (5, 41), (6, 19), (6, 31), (6, 41), (7, 10), (7, 26), (7, 40), (8, 15), (8, 22), (8, 27), (9, 12), (9, 24), (9, 38), (10, 21), (10, 40), (11, 28), (11, 36), (11, 37), (12, 25), (13, 16), (13, 20), (13, 31), (14, 18), (14, 26), (14, 27), (14, 33), (15, 31), (15, 41), (16, 32), (16, 37), (17, 27), (17, 32), (17, 33), (17, 35), (18, 28), (18, 34), (18, 36), (19, 23), (19, 39), (20, 24), (20, 27), (20, 32), (20, 38), (21, 30), (22, 29), (22, 40), (23, 31), (23, 35), (24, 25), (26, 30), (26, 36), (26, 41), (28, 31), (29, 30), (31, 34), (31, 42), (32, 39), (33, 34), (33, 42), (35, 39), (35, 42), (37, 39)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 2) (col0 7) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 2 = 0 := perm_left (col0 2) (col0 7)
  have cv0 : col 7 = 1 := perm_right (col0 2) (col0 7) h_uv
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
  have ⟨e74, h⟩ := peel h
  have ⟨e75, h⟩ := peel h
  have ⟨e76, h⟩ := peel h
  have ⟨e77, h⟩ := peel h
  have ⟨e78, h⟩ := peel h
  have ⟨e79, h⟩ := peel h
  have ⟨e80, h⟩ := peel h
  have e81 := (peel h).1
  have cl0 : col 2 ≠ 0 → False := fun h => h cu0
  have cl1 : col 7 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl5 : col 0 = 1 → col 0 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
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
  have cl83 : col 20 = 0 → col 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl85 : col 20 = 1 → col 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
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
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl152 : col 37 = 0 → col 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl174 : col 0 = 0 → col 8 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl175 : col 0 = 1 → col 8 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl177 : col 0 = 0 → col 25 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl178 : col 0 = 1 → col 25 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl179 : col 0 = 2 → col 25 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl180 : col 0 = 0 → col 31 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl181 : col 0 = 1 → col 31 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl182 : col 0 = 2 → col 31 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl184 : col 1 = 1 → col 21 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl188 : col 1 = 2 → col 29 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl189 : col 1 = 0 → col 40 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl195 : col 2 = 0 → col 10 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl198 : col 2 = 0 → col 21 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl201 : col 2 = 0 → col 26 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl204 : col 3 = 0 → col 11 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl205 : col 3 = 1 → col 11 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl206 : col 3 = 2 → col 11 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl207 : col 3 = 0 → col 16 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl208 : col 3 = 1 → col 16 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl209 : col 3 = 2 → col 16 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl210 : col 3 = 0 → col 31 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl211 : col 3 = 1 → col 31 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl212 : col 3 = 2 → col 31 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl213 : col 4 = 0 → col 12 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl214 : col 4 = 1 → col 12 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl215 : col 4 = 2 → col 12 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl216 : col 4 = 0 → col 20 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl217 : col 4 = 1 → col 20 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl218 : col 4 = 2 → col 20 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl219 : col 4 = 0 → col 25 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl220 : col 4 = 1 → col 25 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl221 : col 4 = 2 → col 25 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl222 : col 4 = 0 → col 38 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl223 : col 4 = 1 → col 38 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl224 : col 4 = 2 → col 38 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl225 : col 5 = 0 → col 19 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl226 : col 5 = 1 → col 19 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl227 : col 5 = 2 → col 19 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl228 : col 5 = 0 → col 36 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl229 : col 5 = 1 → col 36 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl231 : col 5 = 0 → col 37 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl232 : col 5 = 1 → col 37 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl233 : col 5 = 2 → col 37 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl234 : col 5 = 0 → col 41 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl235 : col 5 = 1 → col 41 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl237 : col 6 = 0 → col 19 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl238 : col 6 = 1 → col 19 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl239 : col 6 = 2 → col 19 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl240 : col 6 = 0 → col 31 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl241 : col 6 = 1 → col 31 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl242 : col 6 = 2 → col 31 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl243 : col 6 = 0 → col 41 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl244 : col 6 = 1 → col 41 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl247 : col 7 = 1 → col 10 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl250 : col 7 = 1 → col 26 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl253 : col 7 = 1 → col 40 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl255 : col 8 = 0 → col 15 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl256 : col 8 = 1 → col 15 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl260 : col 8 = 2 → col 22 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl261 : col 8 = 0 → col 27 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl262 : col 8 = 1 → col 27 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl264 : col 9 = 0 → col 12 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl265 : col 9 = 1 → col 12 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl266 : col 9 = 2 → col 12 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl267 : col 9 = 0 → col 24 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl268 : col 9 = 1 → col 24 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl269 : col 9 = 2 → col 24 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl270 : col 9 = 0 → col 38 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl271 : col 9 = 1 → col 38 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl272 : col 9 = 2 → col 38 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl275 : col 10 = 2 → col 21 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl278 : col 10 = 2 → col 40 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl279 : col 11 = 0 → col 28 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl280 : col 11 = 1 → col 28 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl281 : col 11 = 2 → col 28 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl282 : col 11 = 0 → col 36 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl283 : col 11 = 1 → col 36 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl285 : col 11 = 0 → col 37 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl286 : col 11 = 1 → col 37 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl287 : col 11 = 2 → col 37 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl288 : col 12 = 0 → col 25 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl289 : col 12 = 1 → col 25 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl290 : col 12 = 2 → col 25 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl291 : col 13 = 0 → col 16 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl292 : col 13 = 1 → col 16 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl293 : col 13 = 2 → col 16 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl294 : col 13 = 0 → col 20 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl295 : col 13 = 1 → col 20 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl296 : col 13 = 2 → col 20 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl297 : col 13 = 0 → col 31 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl298 : col 13 = 1 → col 31 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl299 : col 13 = 2 → col 31 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl300 : col 14 = 0 → col 18 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl301 : col 14 = 1 → col 18 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl305 : col 14 = 2 → col 26 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl306 : col 14 = 0 → col 27 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl307 : col 14 = 1 → col 27 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl309 : col 14 = 0 → col 33 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl310 : col 14 = 1 → col 33 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl314 : col 15 = 2 → col 31 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl315 : col 15 = 0 → col 41 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl316 : col 15 = 1 → col 41 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl318 : col 16 = 0 → col 32 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl319 : col 16 = 1 → col 32 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl320 : col 16 = 2 → col 32 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl321 : col 16 = 0 → col 37 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl322 : col 16 = 1 → col 37 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl323 : col 16 = 2 → col 37 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl324 : col 17 = 0 → col 27 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl325 : col 17 = 1 → col 27 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl326 : col 17 = 2 → col 27 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl327 : col 17 = 0 → col 32 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl328 : col 17 = 1 → col 32 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl329 : col 17 = 2 → col 32 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl330 : col 17 = 0 → col 33 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl331 : col 17 = 1 → col 33 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl332 : col 17 = 2 → col 33 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl333 : col 17 = 0 → col 35 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl334 : col 17 = 1 → col 35 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl335 : col 17 = 2 → col 35 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl336 : col 18 = 0 → col 28 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl337 : col 18 = 1 → col 28 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl338 : col 18 = 2 → col 28 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl339 : col 18 = 0 → col 34 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl340 : col 18 = 1 → col 34 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl341 : col 18 = 2 → col 34 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl342 : col 18 = 0 → col 36 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl343 : col 18 = 1 → col 36 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl345 : col 19 = 0 → col 23 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl346 : col 19 = 1 → col 23 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl347 : col 19 = 2 → col 23 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl348 : col 19 = 0 → col 39 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl349 : col 19 = 1 → col 39 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl350 : col 19 = 2 → col 39 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl351 : col 20 = 0 → col 24 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl352 : col 20 = 1 → col 24 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl353 : col 20 = 2 → col 24 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl354 : col 20 = 0 → col 27 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl355 : col 20 = 1 → col 27 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl356 : col 20 = 2 → col 27 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl357 : col 20 = 0 → col 32 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl358 : col 20 = 1 → col 32 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl359 : col 20 = 2 → col 32 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl360 : col 20 = 0 → col 38 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl361 : col 20 = 1 → col 38 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl362 : col 20 = 2 → col 38 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl364 : col 21 = 1 → col 30 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl367 : col 22 = 1 → col 29 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl369 : col 22 = 0 → col 40 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl372 : col 23 = 0 → col 31 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl373 : col 23 = 1 → col 31 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl374 : col 23 = 2 → col 31 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl375 : col 23 = 0 → col 35 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl376 : col 23 = 1 → col 35 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl377 : col 23 = 2 → col 35 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl378 : col 24 = 0 → col 25 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl379 : col 24 = 1 → col 25 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl380 : col 24 = 2 → col 25 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl383 : col 26 = 2 → col 30 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl386 : col 26 = 2 → col 36 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl389 : col 26 = 2 → col 41 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl390 : col 28 = 0 → col 31 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl391 : col 28 = 1 → col 31 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl393 : col 29 = 0 → col 30 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl396 : col 31 = 0 → col 34 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl397 : col 31 = 1 → col 34 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl398 : col 31 = 2 → col 34 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl399 : col 31 = 0 → col 42 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl400 : col 31 = 1 → col 42 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl401 : col 31 = 2 → col 42 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl402 : col 32 = 0 → col 39 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl403 : col 32 = 1 → col 39 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl404 : col 32 = 2 → col 39 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl405 : col 33 = 0 → col 34 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl406 : col 33 = 1 → col 34 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl407 : col 33 = 2 → col 34 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl408 : col 33 = 0 → col 42 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl409 : col 33 = 1 → col 42 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl410 : col 33 = 2 → col 42 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl411 : col 35 = 0 → col 39 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl412 : col 35 = 1 → col 39 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl413 : col 35 = 2 → col 39 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl414 : col 35 = 0 → col 42 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl415 : col 35 = 1 → col 42 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl416 : col 35 = 2 → col 42 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl417 : col 37 = 0 → col 39 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl418 : col 37 = 1 → col 39 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl419 : col 37 = 2 → col 39 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl424 : col 10 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl195 p0 a0
  have cl425 : col 21 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl198 p0 a0
  have cl426 : col 26 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl201 p0 a0
  have cl427 : col 10 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl247 p0 a0
  have cl428 : col 10 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl424 hu
    let p1 := fun hu => cl427 hu
    cl42 p0 p1 a0
  have cl429 : col 26 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl250 p0 a0
  have cl430 : col 26 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl426 hu
    let p1 := fun hu => cl429 hu
    cl106 p0 p1 a0
  have cl431 : col 40 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl253 p0 a0
  have cl432 : col 21 = 2 → False := fun a0 =>
    let p0 := fun hu => cl275 hu a0
    cl428 p0
  have cl433 : col 21 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl432 hu
    cl86 p0 a0 p1
  have cl434 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl184 a0 hu
    cl433 p0
  have cl435 : col 40 = 2 → False := fun a0 =>
    let p0 := fun hu => cl278 hu a0
    cl428 p0
  have cl436 : col 40 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl435 hu
    cl162 a0 p0 p1
  have cl437 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl189 a0 hu
    cl436 p0
  have cl438 : col 1 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl434 hu
    cl6 p0 p1 a0
  have cl439 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl188 hu a0
    cl438 p0
  have cl440 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl305 a0 hu
    cl430 p0
  have cl441 : col 30 = 1 → False := fun a0 =>
    let p0 := fun hu => cl364 hu a0
    cl433 p0
  have cl442 : col 22 = 0 → False := fun a0 =>
    let p0 := fun hu => cl369 a0 hu
    cl436 p0
  have cl443 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl383 hu a0
    cl430 p0
  have cl444 : col 30 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl443 hu
    cl122 a0 p0 p1
  have cl445 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl386 hu a0
    cl430 p0
  have cl446 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl389 hu a0
    cl430 p0
  have cl447 : col 29 = 0 → False := fun a0 =>
    let p0 := fun hu => cl393 a0 hu
    cl444 p0
  have cl448 : col 29 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl447 hu
    let p1 := fun hu => cl439 hu
    cl118 p0 a0 p1
  have cl449 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl367 a0 hu
    cl448 p0
  have cl450 : col 22 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl442 hu
    let p1 := fun hu => cl449 hu
    cl90 p0 p1 a0
  have cl451 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl260 a0 hu
    cl450 p0
  have cl452 : col 18 = 0 → col 17 ≠ 1 → col 37 = 1 → col 20 ≠ 2 → col 32 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl300 hu a0
    let p1 := fun hu => cl440 hu
    let p2 := of_not_ne (fun hu => cl58 p0 hu p1)
    let p3 := fun hu => cl307 p2 hu
    let p4 := fun hu => cl310 p2 hu
    let p5 := fun hu => cl410 hu a5
    let p6 := of_not_ne (fun hu => cl134 hu p4 p5)
    let p7 := fun hu => cl330 hu p6
    let p8 := of_not_ne (fun hu => cl70 p7 a1 hu)
    let p9 := fun hu => cl326 p8 hu
    let p10 := of_not_ne (fun hu => cl110 hu p3 p9)
    let p11 := fun hu => cl354 hu p10
    let p12 := of_not_ne (fun hu => cl82 p11 hu a3)
    let p13 := fun hu => cl295 hu p12
    let p14 := fun hu => cl358 p12 hu
    let p15 := of_not_ne (fun hu => cl130 hu p14 a4)
    let p16 := fun hu => cl318 hu p15
    let p17 := fun hu => cl322 hu a2
    let p18 := of_not_ne (fun hu => cl66 p16 p17 hu)
    let p19 := fun hu => cl293 hu p18
    let p20 := of_not_ne (fun hu => cl54 hu p13 p19)
    let p21 := fun hu => cl297 p20 hu
    let p22 := fun hu => cl401 hu a5
    let p23 := of_not_ne (fun hu => cl126 p21 hu p22)
    let p24 := fun hu => cl211 hu p23
    let p25 := fun hu => cl209 hu p18
    let p26 := of_not_ne (fun hu => cl14 hu p24 p25)
    let p27 := fun hu => cl204 p26 hu
    let p28 := fun hu => cl286 hu a2
    let p29 := fun hu => cl336 a0 hu
    let p30 := fun hu => cl391 hu p23
    let p31 := of_not_ne (fun hu => cl114 p29 p30 hu)
    let p32 := fun hu => cl281 hu p31
    cl46 p27 p28 p32
  have cl453 : col 33 = 0 → col 34 ≠ 2 → col 17 ≠ 1 → col 16 ≠ 1 → col 20 ≠ 2 → col 32 ≠ 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl309 hu a0
    let p1 := fun hu => cl440 hu
    let p2 := of_not_ne (fun hu => cl58 p0 hu p1)
    let p3 := fun hu => cl307 p2 hu
    let p4 := fun hu => cl330 hu a0
    let p5 := of_not_ne (fun hu => cl70 p4 a2 hu)
    let p6 := fun hu => cl326 p5 hu
    let p7 := of_not_ne (fun hu => cl110 hu p3 p6)
    let p8 := fun hu => cl354 hu p7
    let p9 := of_not_ne (fun hu => cl82 p8 hu a4)
    let p10 := fun hu => cl358 p9 hu
    let p11 := of_not_ne (fun hu => cl130 hu p10 a5)
    let p12 := fun hu => cl318 hu p11
    let p13 := fun hu => cl405 a0 hu
    let p14 := of_not_ne (fun hu => cl138 p13 hu a1)
    let p15 := fun hu => cl397 hu p14
    let p16 := of_not_ne (fun hu => cl126 hu p15 a6)
    let p17 := fun hu => cl297 hu p16
    let p18 := fun hu => cl295 hu p9
    let p19 := of_not_ne (fun hu => cl54 p17 p18 hu)
    let p20 := fun hu => cl293 p19 hu
    cl66 p12 a3 p20
  have cl454 : col 17 ≠ 1 → col 18 ≠ 1 → col 37 = 1 → col 20 ≠ 2 → col 32 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl452 hu a0 a2 a3 a4 a5
    let p1 := of_not_ne (fun hu => cl74 p0 a1 hu)
    let p2 := fun hu => cl341 p1 hu
    let p3 := fun hu => cl322 hu a2
    let p4 := fun hu => cl401 hu a5
    let p5 := fun hu => cl453 hu p2 a0 p3 a3 a4 p4
    let p6 := fun hu => cl410 hu a5
    let p7 := of_not_ne (fun hu => cl134 p5 hu p6)
    let p8 := fun hu => cl406 p7 hu
    let p9 := of_not_ne (fun hu => cl138 hu p8 p2)
    let p10 := fun hu => cl396 hu p9
    let p11 := of_not_ne (fun hu => cl126 p10 hu p4)
    let p12 := fun hu => cl298 hu p11
    let p13 := fun hu => cl211 hu p11
    let p14 := fun hu => cl391 hu p11
    let p15 := fun hu => cl338 p1 hu
    let p16 := of_not_ne (fun hu => cl114 hu p14 p15)
    let p17 := fun hu => cl279 hu p16
    let p18 := fun hu => cl286 hu a2
    let p19 := of_not_ne (fun hu => cl46 p17 p18 hu)
    let p20 := fun hu => cl206 hu p19
    let p21 := of_not_ne (fun hu => cl14 hu p13 p20)
    let p22 := fun hu => cl207 p21 hu
    let p23 := of_not_ne (fun hu => cl66 p22 p3 hu)
    let p24 := fun hu => cl293 hu p23
    let p25 := of_not_ne (fun hu => cl54 hu p12 p24)
    let p26 := fun hu => cl294 p25 hu
    let p27 := of_not_ne (fun hu => cl82 p26 hu a3)
    let p28 := fun hu => cl358 p27 hu
    let p29 := of_not_ne (fun hu => cl130 hu p28 a4)
    let p30 := fun hu => cl327 hu p29
    let p31 := fun hu => cl310 hu p7
    let p32 := fun hu => cl440 hu
    let p33 := of_not_ne (fun hu => cl58 hu p31 p32)
    let p34 := fun hu => cl306 p33 hu
    let p35 := fun hu => cl355 p27 hu
    let p36 := of_not_ne (fun hu => cl110 p34 p35 hu)
    let p37 := fun hu => cl326 hu p36
    cl70 p30 a0 p37
  have cl455 : col 18 ≠ 1 → col 37 = 1 → col 20 ≠ 2 → col 32 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl454 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl331 p0 hu
    let p2 := fun hu => cl410 hu a4
    let p3 := of_not_ne (fun hu => cl134 hu p1 p2)
    let p4 := fun hu => cl405 p3 hu
    let p5 := fun hu => cl328 p0 hu
    let p6 := of_not_ne (fun hu => cl130 hu p5 a3)
    let p7 := fun hu => cl357 hu p6
    let p8 := of_not_ne (fun hu => cl82 p7 hu a2)
    let p9 := fun hu => cl295 hu p8
    let p10 := fun hu => cl318 hu p6
    let p11 := fun hu => cl322 hu a1
    let p12 := of_not_ne (fun hu => cl66 p10 p11 hu)
    let p13 := fun hu => cl293 hu p12
    let p14 := of_not_ne (fun hu => cl54 hu p9 p13)
    let p15 := fun hu => cl297 p14 hu
    let p16 := fun hu => cl401 hu a4
    let p17 := of_not_ne (fun hu => cl126 p15 hu p16)
    let p18 := fun hu => cl397 p17 hu
    let p19 := of_not_ne (fun hu => cl138 p4 p18 hu)
    let p20 := fun hu => cl341 hu p19
    let p21 := of_not_ne (fun hu => cl74 hu a0 p20)
    let p22 := fun hu => cl336 p21 hu
    let p23 := fun hu => cl391 hu p17
    let p24 := fun hu => cl211 hu p17
    let p25 := fun hu => cl209 hu p12
    let p26 := of_not_ne (fun hu => cl14 hu p24 p25)
    let p27 := fun hu => cl204 p26 hu
    let p28 := fun hu => cl286 hu a1
    let p29 := of_not_ne (fun hu => cl46 p27 p28 hu)
    let p30 := fun hu => cl281 p29 hu
    cl114 p22 p23 p30
  have cl456 : col 37 = 1 → col 20 ≠ 2 → col 32 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl455 hu a0 a1 a2 a3)
    let p1 := fun hu => cl337 p0 hu
    let p2 := fun hu => cl343 p0 hu
    let p3 := fun hu => cl445 hu
    let p4 := of_not_ne (fun hu => cl146 hu p2 p3)
    let p5 := fun hu => cl282 hu p4
    let p6 := fun hu => cl286 hu a0
    let p7 := of_not_ne (fun hu => cl46 p5 p6 hu)
    let p8 := fun hu => cl281 p7 hu
    let p9 := of_not_ne (fun hu => cl114 hu p1 p8)
    let p10 := fun hu => cl390 p9 hu
    let p11 := fun hu => cl401 hu a3
    let p12 := of_not_ne (fun hu => cl126 p10 hu p11)
    let p13 := fun hu => cl298 hu p12
    let p14 := fun hu => cl211 hu p12
    let p15 := fun hu => cl206 hu p7
    let p16 := of_not_ne (fun hu => cl14 hu p14 p15)
    let p17 := fun hu => cl207 p16 hu
    let p18 := fun hu => cl322 hu a0
    let p19 := of_not_ne (fun hu => cl66 p17 p18 hu)
    let p20 := fun hu => cl293 hu p19
    let p21 := of_not_ne (fun hu => cl54 hu p13 p20)
    let p22 := fun hu => cl294 p21 hu
    let p23 := of_not_ne (fun hu => cl82 p22 hu a1)
    let p24 := fun hu => cl358 p23 hu
    let p25 := of_not_ne (fun hu => cl130 hu p24 a2)
    let p26 := fun hu => cl327 hu p25
    let p27 := fun hu => cl301 hu p0
    let p28 := fun hu => cl440 hu
    let p29 := of_not_ne (fun hu => cl58 hu p27 p28)
    let p30 := fun hu => cl309 p29 hu
    let p31 := fun hu => cl410 hu a3
    let p32 := of_not_ne (fun hu => cl134 p30 hu p31)
    let p33 := fun hu => cl331 hu p32
    let p34 := fun hu => cl306 p29 hu
    let p35 := fun hu => cl355 p23 hu
    let p36 := of_not_ne (fun hu => cl110 p34 p35 hu)
    let p37 := fun hu => cl326 hu p36
    cl70 p26 p33 p37
  have cl457 : col 32 = 0 → col 33 = 1 → col 20 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl310 hu a1
    let p1 := fun hu => cl440 hu
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl306 p2 hu
    let p4 := fun hu => cl357 hu a0
    let p5 := of_not_ne (fun hu => cl82 p4 hu a2)
    let p6 := fun hu => cl355 p5 hu
    let p7 := fun hu => cl327 hu a0
    let p8 := fun hu => cl331 hu a1
    let p9 := of_not_ne (fun hu => cl70 p7 p8 hu)
    let p10 := fun hu => cl326 p9 hu
    cl110 p3 p6 p10
  have cl458 : col 33 = 1 → col 16 ≠ 0 → col 11 ≠ 0 → col 20 ≠ 2 → col 32 ≠ 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl457 hu a0 a3
    let p1 := of_not_ne (fun hu => cl130 p0 hu a4)
    let p2 := fun hu => cl358 hu p1
    let p3 := of_not_ne (fun hu => cl82 hu p2 a3)
    let p4 := fun hu => cl294 hu p3
    let p5 := fun hu => cl319 hu p1
    let p6 := of_not_ne (fun hu => cl66 a1 p5 hu)
    let p7 := fun hu => cl293 hu p6
    let p8 := of_not_ne (fun hu => cl54 p4 hu p7)
    let p9 := fun hu => cl298 p8 hu
    let p10 := of_not_ne (fun hu => cl126 hu p9 a5)
    let p11 := fun hu => cl390 hu p10
    let p12 := fun hu => cl310 hu a0
    let p13 := fun hu => cl440 hu
    let p14 := of_not_ne (fun hu => cl58 hu p12 p13)
    let p15 := fun hu => cl300 p14 hu
    let p16 := fun hu => cl396 p10 hu
    let p17 := fun hu => cl406 a0 hu
    let p18 := of_not_ne (fun hu => cl138 p16 p17 hu)
    let p19 := fun hu => cl341 hu p18
    let p20 := of_not_ne (fun hu => cl74 p15 hu p19)
    let p21 := fun hu => cl337 p20 hu
    let p22 := fun hu => cl210 hu p10
    let p23 := fun hu => cl209 hu p6
    let p24 := of_not_ne (fun hu => cl14 p22 hu p23)
    let p25 := fun hu => cl205 p24 hu
    let p26 := of_not_ne (fun hu => cl46 a2 p25 hu)
    let p27 := fun hu => cl281 p26 hu
    cl114 p11 p21 p27
  have cl459 : col 32 = 1 → col 27 ≠ 1 → col 17 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl358 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu p0 a3)
    let p2 := fun hu => cl354 p1 hu
    let p3 := fun hu => cl328 hu a0
    let p4 := of_not_ne (fun hu => cl70 a2 p3 hu)
    let p5 := fun hu => cl326 p4 hu
    cl110 p2 a1 p5
  have cl460 : col 31 = 0 → col 13 ≠ 1 → col 18 ≠ 1 → col 16 ≠ 0 → col 11 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl210 hu a0
    let p1 := fun hu => cl297 hu a0
    let p2 := of_not_ne (fun hu => cl54 p1 a1 hu)
    let p3 := fun hu => cl293 p2 hu
    let p4 := of_not_ne (fun hu => cl66 a3 hu p3)
    let p5 := fun hu => cl208 hu p4
    let p6 := of_not_ne (fun hu => cl14 p0 p5 hu)
    let p7 := fun hu => cl206 p6 hu
    let p8 := of_not_ne (fun hu => cl46 a4 hu p7)
    let p9 := fun hu => cl283 p8 hu
    let p10 := fun hu => cl445 hu
    let p11 := of_not_ne (fun hu => cl146 hu p9 p10)
    let p12 := fun hu => cl342 hu p11
    let p13 := fun hu => cl390 hu a0
    let p14 := fun hu => cl280 p8 hu
    let p15 := of_not_ne (fun hu => cl114 p13 p14 hu)
    let p16 := fun hu => cl338 hu p15
    cl74 p12 a2 p16
  have cl461 : col 20 ≠ 2 → col 39 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl404 hu a1
    let p1 := fun hu => cl456 hu a0 p0 a2
    let p2 := fun hu => cl419 hu a1
    let p3 := of_not_ne (fun hu => cl150 hu p1 p2)
    let p4 := fun hu => cl285 hu p3
    let p5 := fun hu => cl321 hu p3
    let p6 := fun hu => cl401 hu a2
    let p7 := fun hu => cl458 hu p5 p4 a0 p0 p6
    let p8 := fun hu => cl410 hu a2
    let p9 := of_not_ne (fun hu => cl134 hu p7 p8)
    let p10 := fun hu => cl309 hu p9
    let p11 := fun hu => cl440 hu
    let p12 := of_not_ne (fun hu => cl58 p10 hu p11)
    let p13 := fun hu => cl301 p12 hu
    let p14 := fun hu => cl405 p9 hu
    let p15 := fun hu => cl307 p12 hu
    let p16 := fun hu => cl330 hu p9
    let p17 := fun hu => cl459 hu p15 p16 a0
    let p18 := of_not_ne (fun hu => cl130 hu p17 p0)
    let p19 := fun hu => cl357 hu p18
    let p20 := of_not_ne (fun hu => cl82 p19 hu a0)
    let p21 := fun hu => cl295 hu p20
    let p22 := fun hu => cl460 hu p21 p13 p5 p4
    let p23 := of_not_ne (fun hu => cl126 p22 hu p6)
    let p24 := fun hu => cl397 p23 hu
    let p25 := of_not_ne (fun hu => cl138 p14 p24 hu)
    let p26 := fun hu => cl341 hu p25
    let p27 := of_not_ne (fun hu => cl74 hu p13 p26)
    let p28 := fun hu => cl342 p27 hu
    let p29 := fun hu => cl445 hu
    let p30 := of_not_ne (fun hu => cl146 p28 hu p29)
    let p31 := fun hu => cl283 hu p30
    let p32 := fun hu => cl336 p27 hu
    let p33 := fun hu => cl391 hu p23
    let p34 := of_not_ne (fun hu => cl114 p32 p33 hu)
    let p35 := fun hu => cl281 hu p34
    cl46 p4 p31 p35
  have cl462 : col 31 = 1 → col 34 ≠ 0 → col 18 ≠ 1 → col 13 ≠ 2 → col 37 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl298 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a3)
    let p2 := fun hu => cl291 p1 hu
    let p3 := fun hu => cl397 a0 hu
    let p4 := of_not_ne (fun hu => cl138 a1 p3 hu)
    let p5 := fun hu => cl341 hu p4
    let p6 := of_not_ne (fun hu => cl74 hu a2 p5)
    let p7 := fun hu => cl342 p6 hu
    let p8 := fun hu => cl445 hu
    let p9 := of_not_ne (fun hu => cl146 p7 hu p8)
    let p10 := fun hu => cl283 hu p9
    let p11 := fun hu => cl336 p6 hu
    let p12 := fun hu => cl391 hu a0
    let p13 := of_not_ne (fun hu => cl114 p11 p12 hu)
    let p14 := fun hu => cl281 hu p13
    let p15 := of_not_ne (fun hu => cl46 hu p10 p14)
    let p16 := fun hu => cl285 p15 hu
    let p17 := of_not_ne (fun hu => cl150 p16 hu a4)
    let p18 := fun hu => cl322 hu p17
    let p19 := fun hu => cl204 hu p15
    let p20 := fun hu => cl211 hu a0
    let p21 := of_not_ne (fun hu => cl14 p19 p20 hu)
    let p22 := fun hu => cl209 p21 hu
    cl66 p2 p18 p22
  have cl463 : col 38 = 0 → col 25 ≠ 2 → col 20 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl270 hu a0
    let p1 := fun hu => cl222 hu a0
    let p2 := fun hu => cl218 hu a2
    let p3 := of_not_ne (fun hu => cl18 p1 hu p2)
    let p4 := fun hu => cl220 p3 hu
    let p5 := of_not_ne (fun hu => cl102 hu p4 a1)
    let p6 := fun hu => cl378 hu p5
    let p7 := fun hu => cl353 a2 hu
    let p8 := of_not_ne (fun hu => cl98 p6 hu p7)
    let p9 := fun hu => cl268 hu p8
    let p10 := fun hu => cl288 hu p5
    let p11 := fun hu => cl214 p3 hu
    let p12 := of_not_ne (fun hu => cl50 p10 p11 hu)
    let p13 := fun hu => cl266 hu p12
    cl38 p0 p9 p13
  have cl464 : col 25 ≠ 2 → col 20 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl463 hu a0 a1
    let p1 := fun hu => cl362 a1 hu
    let p2 := of_not_ne (fun hu => cl154 p0 hu p1)
    let p3 := fun hu => cl223 hu p2
    let p4 := fun hu => cl218 hu a1
    let p5 := of_not_ne (fun hu => cl18 hu p3 p4)
    let p6 := fun hu => cl219 p5 hu
    let p7 := of_not_ne (fun hu => cl102 p6 hu a0)
    let p8 := fun hu => cl379 hu p7
    let p9 := fun hu => cl353 a1 hu
    let p10 := of_not_ne (fun hu => cl98 hu p8 p9)
    let p11 := fun hu => cl267 hu p10
    let p12 := fun hu => cl271 hu p2
    let p13 := fun hu => cl213 p5 hu
    let p14 := fun hu => cl289 hu p7
    let p15 := of_not_ne (fun hu => cl50 p13 p14 hu)
    let p16 := fun hu => cl266 hu p15
    cl38 p11 p12 p16
  have cl465 : col 14 = 1 → col 39 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl310 a0 hu
    let p1 := fun hu => cl410 hu a2
    let p2 := of_not_ne (fun hu => cl134 hu p0 p1)
    let p3 := fun hu => cl405 p2 hu
    let p4 := fun hu => cl301 a0 hu
    let p5 := of_not_ne (fun hu => cl461 hu a1 a2)
    let p6 := fun hu => cl296 hu p5
    let p7 := fun hu => cl419 hu a1
    let p8 := fun hu => cl462 hu p3 p4 p6 p7
    let p9 := fun hu => cl401 hu a2
    let p10 := of_not_ne (fun hu => cl126 hu p8 p9)
    let p11 := fun hu => cl180 hu p10
    let p12 := of_not_ne (fun hu => cl464 hu p5)
    let p13 := fun hu => cl179 hu p12
    let p14 := of_not_ne (fun hu => cl2 p11 hu p13)
    let p15 := fun hu => cl307 a0 hu
    let p16 := fun hu => cl356 p5 hu
    let p17 := of_not_ne (fun hu => cl110 hu p15 p16)
    let p18 := fun hu => cl261 hu p17
    let p19 := fun hu => cl451 hu
    let p20 := of_not_ne (fun hu => cl34 p18 hu p19)
    cl175 p14 p20
  have cl466 : col 39 = 2 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl465 hu a0 a1
    let p1 := fun hu => cl440 hu
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl300 p2 hu
    let p4 := fun hu => cl306 p2 hu
    let p5 := of_not_ne (fun hu => cl461 hu a0 a1)
    let p6 := fun hu => cl356 p5 hu
    let p7 := of_not_ne (fun hu => cl110 p4 hu p6)
    let p8 := fun hu => cl262 hu p7
    let p9 := fun hu => cl451 hu
    let p10 := of_not_ne (fun hu => cl34 hu p8 p9)
    let p11 := fun hu => cl174 hu p10
    let p12 := of_not_ne (fun hu => cl464 hu p5)
    let p13 := fun hu => cl179 hu p12
    let p14 := of_not_ne (fun hu => cl2 p11 hu p13)
    let p15 := fun hu => cl181 p14 hu
    let p16 := fun hu => cl401 hu a1
    let p17 := of_not_ne (fun hu => cl126 hu p15 p16)
    let p18 := fun hu => cl396 p17 hu
    let p19 := fun hu => cl309 p2 hu
    let p20 := fun hu => cl410 hu a1
    let p21 := of_not_ne (fun hu => cl134 p19 hu p20)
    let p22 := fun hu => cl406 p21 hu
    let p23 := of_not_ne (fun hu => cl138 p18 p22 hu)
    let p24 := fun hu => cl341 hu p23
    let p25 := of_not_ne (fun hu => cl74 p3 hu p24)
    let p26 := fun hu => cl343 p25 hu
    let p27 := fun hu => cl445 hu
    let p28 := of_not_ne (fun hu => cl146 hu p26 p27)
    let p29 := fun hu => cl282 hu p28
    let p30 := fun hu => cl390 hu p17
    let p31 := fun hu => cl337 p25 hu
    let p32 := of_not_ne (fun hu => cl114 p30 p31 hu)
    let p33 := fun hu => cl281 hu p32
    let p34 := of_not_ne (fun hu => cl46 p29 hu p33)
    let p35 := fun hu => cl286 p34 hu
    let p36 := fun hu => cl419 hu a0
    let p37 := of_not_ne (fun hu => cl150 hu p35 p36)
    let p38 := fun hu => cl321 hu p37
    let p39 := fun hu => cl297 hu p17
    let p40 := fun hu => cl296 hu p5
    let p41 := of_not_ne (fun hu => cl54 p39 hu p40)
    let p42 := fun hu => cl292 p41 hu
    let p43 := fun hu => cl210 hu p17
    let p44 := fun hu => cl205 hu p34
    let p45 := of_not_ne (fun hu => cl14 p43 p44 hu)
    let p46 := fun hu => cl209 p45 hu
    cl66 p38 p42 p46
  have cl467 : col 31 = 0 → col 14 = 0 → col 5 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl300 a1 hu
    let p1 := fun hu => cl396 a0 hu
    let p2 := fun hu => cl309 a1 hu
    let p3 := fun hu => cl410 hu a3
    let p4 := of_not_ne (fun hu => cl134 p2 hu p3)
    let p5 := fun hu => cl406 p4 hu
    let p6 := of_not_ne (fun hu => cl138 p1 p5 hu)
    let p7 := fun hu => cl341 hu p6
    let p8 := of_not_ne (fun hu => cl74 p0 hu p7)
    let p9 := fun hu => cl343 p8 hu
    let p10 := fun hu => cl445 hu
    let p11 := of_not_ne (fun hu => cl146 hu p9 p10)
    let p12 := fun hu => cl282 hu p11
    let p13 := fun hu => cl390 hu a0
    let p14 := fun hu => cl337 p8 hu
    let p15 := of_not_ne (fun hu => cl114 p13 p14 hu)
    let p16 := fun hu => cl281 hu p15
    let p17 := of_not_ne (fun hu => cl46 p12 hu p16)
    let p18 := fun hu => cl286 p17 hu
    let p19 := fun hu => cl228 hu p11
    let p20 := of_not_ne (fun hu => cl22 p19 a2 hu)
    let p21 := fun hu => cl233 p20 hu
    let p22 := of_not_ne (fun hu => cl150 hu p18 p21)
    let p23 := fun hu => cl417 p22 hu
    let p24 := fun hu => cl466 hu a3
    let p25 := of_not_ne (fun hu => cl158 p23 hu p24)
    let p26 := fun hu => cl412 hu p25
    let p27 := fun hu => cl416 hu a3
    let p28 := of_not_ne (fun hu => cl142 hu p26 p27)
    let p29 := fun hu => cl333 hu p28
    let p30 := fun hu => cl331 hu p4
    let p31 := of_not_ne (fun hu => cl70 p29 p30 hu)
    let p32 := fun hu => cl321 hu p22
    let p33 := fun hu => cl297 hu a0
    let p34 := fun hu => cl210 hu a0
    let p35 := fun hu => cl205 hu p17
    let p36 := of_not_ne (fun hu => cl14 p34 p35 hu)
    let p37 := fun hu => cl209 p36 hu
    let p38 := of_not_ne (fun hu => cl66 p32 hu p37)
    let p39 := fun hu => cl292 hu p38
    let p40 := of_not_ne (fun hu => cl54 p33 p39 hu)
    let p41 := fun hu => cl296 p40 hu
    let p42 := fun hu => cl128 a0 hu
    let p43 := of_not_ne (fun hu => cl458 p4 p32 p12 p41 hu p42)
    cl329 p31 p43
  have cl468 : col 36 = 0 → col 37 ≠ 0 → col 20 ≠ 2 → col 3 ≠ 1 → col 5 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl282 hu a0
    let p1 := fun hu => cl228 hu a0
    let p2 := of_not_ne (fun hu => cl22 p1 a4 hu)
    let p3 := fun hu => cl233 p2 hu
    let p4 := of_not_ne (fun hu => cl150 a1 hu p3)
    let p5 := fun hu => cl286 hu p4
    let p6 := of_not_ne (fun hu => cl46 p0 p5 hu)
    let p7 := fun hu => cl206 hu p6
    let p8 := of_not_ne (fun hu => cl14 hu a3 p7)
    let p9 := fun hu => cl322 hu p4
    let p10 := of_not_ne (fun hu => cl456 p4 a2 hu a5)
    let p11 := fun hu => cl320 hu p10
    let p12 := of_not_ne (fun hu => cl66 hu p9 p11)
    cl207 p8 p12
  have cl469 : col 14 = 0 → col 0 ≠ 2 → col 5 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl467 hu a0 a2 a3
    let p1 := fun hu => cl401 hu a3
    let p2 := of_not_ne (fun hu => cl126 p0 hu p1)
    let p3 := fun hu => cl211 hu p2
    let p4 := fun hu => cl391 hu p2
    let p5 := fun hu => cl300 a0 hu
    let p6 := fun hu => cl309 a0 hu
    let p7 := fun hu => cl410 hu a3
    let p8 := of_not_ne (fun hu => cl134 p6 hu p7)
    let p9 := fun hu => cl331 hu p8
    let p10 := fun hu => cl306 a0 hu
    let p11 := fun hu => cl181 hu p2
    let p12 := of_not_ne (fun hu => cl2 hu p11 a1)
    let p13 := fun hu => cl174 p12 hu
    let p14 := fun hu => cl451 hu
    let p15 := of_not_ne (fun hu => cl34 p13 hu p14)
    let p16 := fun hu => cl262 p15 hu
    let p17 := of_not_ne (fun hu => cl110 p10 p16 hu)
    let p18 := fun hu => cl326 hu p17
    let p19 := of_not_ne (fun hu => cl70 hu p9 p18)
    let p20 := fun hu => cl333 p19 hu
    let p21 := fun hu => cl416 hu a3
    let p22 := of_not_ne (fun hu => cl142 p20 hu p21)
    let p23 := fun hu => cl412 p22 hu
    let p24 := fun hu => cl466 hu a3
    let p25 := of_not_ne (fun hu => cl158 hu p23 p24)
    let p26 := fun hu => cl417 hu p25
    let p27 := fun hu => cl356 hu p17
    let p28 := fun hu => cl468 hu p26 p27 p3 a2 a3
    let p29 := fun hu => cl445 hu
    let p30 := of_not_ne (fun hu => cl146 p28 hu p29)
    let p31 := fun hu => cl343 hu p30
    let p32 := of_not_ne (fun hu => cl74 p5 p31 hu)
    let p33 := fun hu => cl338 p32 hu
    let p34 := of_not_ne (fun hu => cl114 hu p4 p33)
    let p35 := fun hu => cl279 hu p34
    let p36 := fun hu => cl283 hu p30
    let p37 := of_not_ne (fun hu => cl46 p35 p36 hu)
    let p38 := fun hu => cl206 hu p37
    let p39 := of_not_ne (fun hu => cl14 hu p3 p38)
    let p40 := fun hu => cl207 p39 hu
    let p41 := fun hu => cl287 p37 hu
    let p42 := of_not_ne (fun hu => cl150 p26 hu p41)
    let p43 := fun hu => cl322 hu p42
    let p44 := of_not_ne (fun hu => cl66 p40 p43 hu)
    let p45 := of_not_ne (fun hu => cl456 p42 p27 hu a3)
    cl320 p44 p45
  have cl470 : col 37 ≠ 2 → col 31 = 1 → col 14 = 1 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl310 a2 hu
    let p1 := fun hu => cl410 hu a3
    let p2 := of_not_ne (fun hu => cl134 hu p0 p1)
    let p3 := fun hu => cl330 hu p2
    let p4 := fun hu => cl301 a2 hu
    let p5 := fun hu => cl405 p2 hu
    let p6 := fun hu => cl397 a1 hu
    let p7 := of_not_ne (fun hu => cl138 p5 p6 hu)
    let p8 := fun hu => cl341 hu p7
    let p9 := of_not_ne (fun hu => cl74 hu p4 p8)
    let p10 := fun hu => cl342 p9 hu
    let p11 := fun hu => cl445 hu
    let p12 := of_not_ne (fun hu => cl146 p10 hu p11)
    let p13 := fun hu => cl283 hu p12
    let p14 := fun hu => cl336 p9 hu
    let p15 := fun hu => cl391 hu a1
    let p16 := of_not_ne (fun hu => cl114 p14 p15 hu)
    let p17 := fun hu => cl281 hu p16
    let p18 := of_not_ne (fun hu => cl46 hu p13 p17)
    let p19 := fun hu => cl285 p18 hu
    let p20 := of_not_ne (fun hu => cl150 p19 hu a0)
    let p21 := of_not_ne (fun hu => cl462 a1 p5 p4 hu a0)
    let p22 := fun hu => cl296 p21 hu
    let p23 := of_not_ne (fun hu => cl456 p20 p22 hu a3)
    let p24 := fun hu => cl329 hu p23
    let p25 := of_not_ne (fun hu => cl70 p3 hu p24)
    let p26 := fun hu => cl418 p20 hu
    let p27 := fun hu => cl466 hu a3
    let p28 := of_not_ne (fun hu => cl158 hu p26 p27)
    let p29 := fun hu => cl411 hu p28
    let p30 := fun hu => cl416 hu a3
    let p31 := of_not_ne (fun hu => cl142 p29 hu p30)
    cl334 p25 p31
  have cl471 : col 35 = 0 → col 19 ≠ 0 → col 23 ≠ 1 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl411 a0 hu
    let p1 := of_not_ne (fun hu => cl158 p0 hu a3)
    let p2 := fun hu => cl349 hu p1
    let p3 := fun hu => cl375 hu a0
    let p4 := of_not_ne (fun hu => cl94 p3 a2 hu)
    let p5 := fun hu => cl347 hu p4
    cl78 a1 p2 p5
  have cl472 : col 31 = 1 → col 14 = 1 → col 5 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl470 hu a0 a1 a3)
    let p1 := fun hu => cl233 hu p0
    let p2 := of_not_ne (fun hu => cl22 hu a2 p1)
    let p3 := fun hu => cl225 p2 hu
    let p4 := fun hu => cl373 hu a0
    let p5 := fun hu => cl466 hu a3
    let p6 := fun hu => cl471 hu p3 p4 p5
    let p7 := fun hu => cl416 hu a3
    let p8 := of_not_ne (fun hu => cl142 p6 hu p7)
    let p9 := fun hu => cl412 p8 hu
    let p10 := of_not_ne (fun hu => cl158 hu p9 p5)
    let p11 := fun hu => cl402 hu p10
    let p12 := fun hu => cl310 a1 hu
    let p13 := fun hu => cl410 hu a3
    let p14 := of_not_ne (fun hu => cl134 hu p12 p13)
    let p15 := fun hu => cl330 hu p14
    let p16 := fun hu => cl334 hu p8
    let p17 := of_not_ne (fun hu => cl70 p15 p16 hu)
    let p18 := fun hu => cl329 p17 hu
    let p19 := of_not_ne (fun hu => cl130 p11 hu p18)
    let p20 := fun hu => cl319 hu p19
    let p21 := fun hu => cl323 hu p0
    let p22 := of_not_ne (fun hu => cl66 hu p20 p21)
    let p23 := fun hu => cl291 hu p22
    let p24 := fun hu => cl298 hu a0
    let p25 := fun hu => cl307 a1 hu
    let p26 := of_not_ne (fun hu => cl459 p19 p25 p15 hu)
    let p27 := fun hu => cl296 hu p26
    cl54 p23 p24 p27
  have cl473 : col 0 ≠ 2 → col 41 = 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl235 hu a1
    let p1 := fun hu => cl469 hu a0 p0 a2
    let p2 := fun hu => cl440 hu
    let p3 := of_not_ne (fun hu => cl58 p1 hu p2)
    let p4 := fun hu => cl472 hu p3 p0 a2
    let p5 := fun hu => cl401 hu a2
    let p6 := of_not_ne (fun hu => cl126 hu p4 p5)
    let p7 := fun hu => cl301 p3 hu
    let p8 := fun hu => cl310 p3 hu
    let p9 := fun hu => cl410 hu a2
    let p10 := of_not_ne (fun hu => cl134 hu p8 p9)
    let p11 := fun hu => cl330 hu p10
    let p12 := fun hu => cl180 hu p6
    let p13 := of_not_ne (fun hu => cl2 p12 hu a0)
    let p14 := fun hu => cl175 p13 hu
    let p15 := fun hu => cl451 hu
    let p16 := of_not_ne (fun hu => cl34 hu p14 p15)
    let p17 := fun hu => cl261 p16 hu
    let p18 := fun hu => cl307 p3 hu
    let p19 := of_not_ne (fun hu => cl110 p17 p18 hu)
    let p20 := fun hu => cl326 hu p19
    let p21 := of_not_ne (fun hu => cl70 p11 hu p20)
    let p22 := fun hu => cl334 p21 hu
    let p23 := fun hu => cl416 hu a2
    let p24 := of_not_ne (fun hu => cl142 hu p22 p23)
    let p25 := fun hu => cl411 p24 hu
    let p26 := fun hu => cl466 hu a2
    let p27 := of_not_ne (fun hu => cl158 p25 hu p26)
    let p28 := fun hu => cl418 hu p27
    let p29 := fun hu => cl349 hu p27
    let p30 := fun hu => cl240 hu p6
    let p31 := fun hu => cl244 hu a1
    let p32 := of_not_ne (fun hu => cl26 p30 p31 hu)
    let p33 := fun hu => cl239 p32 hu
    let p34 := of_not_ne (fun hu => cl78 hu p29 p33)
    let p35 := fun hu => cl225 hu p34
    let p36 := of_not_ne (fun hu => cl22 p35 p0 hu)
    let p37 := fun hu => cl233 p36 hu
    let p38 := of_not_ne (fun hu => cl150 hu p28 p37)
    let p39 := fun hu => cl321 hu p38
    let p40 := fun hu => cl285 hu p38
    let p41 := of_not_ne (fun hu => cl460 p6 hu p7 p39 p40)
    let p42 := fun hu => cl295 p41 hu
    let p43 := fun hu => cl356 hu p19
    let p44 := of_not_ne (fun hu => cl82 hu p42 p43)
    let p45 := fun hu => cl357 p44 hu
    let p46 := fun hu => cl459 hu p18 p11 p43
    let p47 := fun hu => cl292 p41 hu
    let p48 := of_not_ne (fun hu => cl66 p39 p47 hu)
    let p49 := fun hu => cl320 p48 hu
    cl130 p45 p46 p49
  have cl474 : col 37 = 0 → col 32 ≠ 1 → col 18 ≠ 1 → col 31 = 0 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl321 hu a0
    let p1 := fun hu => cl285 hu a0
    let p2 := of_not_ne (fun hu => cl460 a3 hu a2 p0 p1)
    let p3 := fun hu => cl295 p2 hu
    let p4 := of_not_ne (fun hu => cl82 hu p3 a4)
    let p5 := fun hu => cl357 p4 hu
    let p6 := fun hu => cl292 p2 hu
    let p7 := of_not_ne (fun hu => cl66 p0 p6 hu)
    let p8 := fun hu => cl320 p7 hu
    cl130 p5 a1 p8
  have cl475 : col 37 = 1 → col 17 ≠ 0 → col 20 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl456 a0 a2 hu a3)
    let p1 := fun hu => cl329 hu p0
    let p2 := of_not_ne (fun hu => cl70 a1 hu p1)
    let p3 := fun hu => cl418 a0 hu
    let p4 := fun hu => cl466 hu a3
    let p5 := of_not_ne (fun hu => cl158 hu p3 p4)
    let p6 := fun hu => cl411 hu p5
    let p7 := fun hu => cl416 hu a3
    let p8 := of_not_ne (fun hu => cl142 p6 hu p7)
    cl334 p2 p8
  have cl476 : col 31 = 0 → col 41 = 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl235 hu a1
    let p1 := fun hu => cl467 a0 hu p0 a2
    let p2 := fun hu => cl440 hu
    let p3 := of_not_ne (fun hu => cl58 p1 hu p2)
    let p4 := fun hu => cl310 p3 hu
    let p5 := fun hu => cl410 hu a2
    let p6 := of_not_ne (fun hu => cl134 hu p4 p5)
    let p7 := fun hu => cl330 hu p6
    let p8 := fun hu => cl307 p3 hu
    let p9 := of_not_ne (fun hu => cl473 hu a1 a2)
    let p10 := fun hu => cl179 p9 hu
    let p11 := fun hu => cl464 p10 hu
    let p12 := fun hu => cl459 hu p8 p7 p11
    let p13 := fun hu => cl301 p3 hu
    let p14 := fun hu => cl474 hu p12 p13 a0 p11
    let p15 := fun hu => cl475 hu p7 p11 a2
    let p16 := of_not_ne (fun hu => cl150 p14 p15 hu)
    let p17 := fun hu => cl233 hu p16
    let p18 := of_not_ne (fun hu => cl22 hu p0 p17)
    let p19 := fun hu => cl225 p18 hu
    let p20 := fun hu => cl240 hu a0
    let p21 := fun hu => cl244 hu a1
    let p22 := of_not_ne (fun hu => cl26 p20 p21 hu)
    let p23 := fun hu => cl239 p22 hu
    let p24 := of_not_ne (fun hu => cl78 p19 hu p23)
    let p25 := fun hu => cl346 p24 hu
    let p26 := fun hu => cl466 hu a2
    let p27 := fun hu => cl471 hu p19 p25 p26
    let p28 := fun hu => cl416 hu a2
    let p29 := of_not_ne (fun hu => cl142 p27 hu p28)
    let p30 := fun hu => cl334 hu p29
    let p31 := of_not_ne (fun hu => cl70 p7 p30 hu)
    let p32 := fun hu => cl349 p24 hu
    let p33 := of_not_ne (fun hu => cl158 hu p32 p26)
    let p34 := fun hu => cl402 hu p33
    let p35 := of_not_ne (fun hu => cl130 p34 p12 hu)
    cl329 p31 p35
  have cl477 : col 37 = 2 → col 41 = 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl235 hu a1
    let p1 := fun hu => cl233 hu a0
    let p2 := of_not_ne (fun hu => cl22 hu p0 p1)
    let p3 := fun hu => cl228 p2 hu
    let p4 := fun hu => cl445 hu
    let p5 := of_not_ne (fun hu => cl146 p3 hu p4)
    let p6 := fun hu => cl283 hu p5
    let p7 := fun hu => cl287 hu a0
    let p8 := of_not_ne (fun hu => cl46 hu p6 p7)
    let p9 := fun hu => cl279 p8 hu
    let p10 := fun hu => cl476 hu a1 a2
    let p11 := fun hu => cl401 hu a2
    let p12 := of_not_ne (fun hu => cl126 p10 hu p11)
    let p13 := fun hu => cl391 hu p12
    let p14 := fun hu => cl472 p12 hu p0 a2
    let p15 := fun hu => cl440 hu
    let p16 := of_not_ne (fun hu => cl58 hu p14 p15)
    let p17 := fun hu => cl300 p16 hu
    let p18 := fun hu => cl343 hu p5
    let p19 := of_not_ne (fun hu => cl74 p17 p18 hu)
    let p20 := fun hu => cl338 p19 hu
    cl114 p9 p13 p20
  have cl478 : col 37 ≠ 0 → col 41 = 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl477 hu a1 a2
    let p1 := of_not_ne (fun hu => cl150 a0 hu p0)
    let p2 := fun hu => cl322 hu p1
    let p3 := of_not_ne (fun hu => cl473 hu a1 a2)
    let p4 := fun hu => cl179 p3 hu
    let p5 := fun hu => cl464 p4 hu
    let p6 := of_not_ne (fun hu => cl456 p1 p5 hu a2)
    let p7 := fun hu => cl320 hu p6
    let p8 := of_not_ne (fun hu => cl66 hu p2 p7)
    let p9 := fun hu => cl207 hu p8
    let p10 := fun hu => cl476 hu a1 a2
    let p11 := fun hu => cl401 hu a2
    let p12 := of_not_ne (fun hu => cl126 p10 hu p11)
    let p13 := fun hu => cl211 hu p12
    let p14 := of_not_ne (fun hu => cl14 p9 p13 hu)
    let p15 := fun hu => cl391 hu p12
    let p16 := fun hu => cl470 p0 p12 hu a2
    let p17 := fun hu => cl440 hu
    let p18 := of_not_ne (fun hu => cl58 hu p16 p17)
    let p19 := fun hu => cl300 p18 hu
    let p20 := fun hu => cl235 hu a1
    let p21 := fun hu => cl468 hu a0 p5 p13 p20 a2
    let p22 := fun hu => cl445 hu
    let p23 := of_not_ne (fun hu => cl146 p21 hu p22)
    let p24 := fun hu => cl343 hu p23
    let p25 := of_not_ne (fun hu => cl74 p19 p24 hu)
    let p26 := fun hu => cl338 p25 hu
    let p27 := of_not_ne (fun hu => cl114 hu p15 p26)
    let p28 := fun hu => cl279 hu p27
    let p29 := fun hu => cl286 hu p1
    let p30 := of_not_ne (fun hu => cl46 p28 p29 hu)
    cl206 p14 p30
  have cl479 : col 41 = 1 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl478 hu a0 a1)
    let p1 := fun hu => cl417 p0 hu
    let p2 := fun hu => cl466 hu a1
    let p3 := of_not_ne (fun hu => cl158 p1 hu p2)
    let p4 := fun hu => cl412 hu p3
    let p5 := fun hu => cl416 hu a1
    let p6 := of_not_ne (fun hu => cl142 hu p4 p5)
    let p7 := fun hu => cl333 hu p6
    let p8 := fun hu => cl477 hu a0 a1
    let p9 := fun hu => cl476 hu a0 a1
    let p10 := fun hu => cl401 hu a1
    let p11 := of_not_ne (fun hu => cl126 p9 hu p10)
    let p12 := fun hu => cl470 p8 p11 hu a1
    let p13 := fun hu => cl440 hu
    let p14 := of_not_ne (fun hu => cl58 hu p12 p13)
    let p15 := fun hu => cl309 p14 hu
    let p16 := fun hu => cl410 hu a1
    let p17 := of_not_ne (fun hu => cl134 p15 hu p16)
    let p18 := fun hu => cl331 hu p17
    let p19 := of_not_ne (fun hu => cl70 p7 p18 hu)
    let p20 := fun hu => cl321 hu p0
    let p21 := fun hu => cl285 hu p0
    let p22 := of_not_ne (fun hu => cl473 hu a0 a1)
    let p23 := fun hu => cl179 p22 hu
    let p24 := fun hu => cl464 p23 hu
    let p25 := of_not_ne (fun hu => cl458 p17 p20 p21 p24 hu p10)
    cl329 p19 p25
  have cl481 : col 33 = 1 → col 17 ≠ 0 → col 16 ≠ 0 → col 11 ≠ 0 → col 20 ≠ 2 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl331 hu a0
    let p1 := of_not_ne (fun hu => cl70 a1 p0 hu)
    let p2 := of_not_ne (fun hu => cl458 a0 a2 a3 a4 hu a5)
    cl329 p1 p2
  have cl482 : col 37 = 0 → col 20 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 a0 hu
    let p1 := fun hu => cl466 hu a2
    let p2 := of_not_ne (fun hu => cl158 p0 hu p1)
    let p3 := fun hu => cl403 hu p2
    let p4 := fun hu => cl412 hu p2
    let p5 := fun hu => cl416 hu a2
    let p6 := of_not_ne (fun hu => cl142 hu p4 p5)
    let p7 := fun hu => cl333 hu p6
    let p8 := fun hu => cl321 hu a0
    let p9 := fun hu => cl285 hu a0
    let p10 := fun hu => cl401 hu a2
    let p11 := fun hu => cl481 hu p7 p8 p9 a1 p10
    let p12 := fun hu => cl410 hu a2
    let p13 := of_not_ne (fun hu => cl134 hu p11 p12)
    let p14 := fun hu => cl309 hu p13
    let p15 := fun hu => cl440 hu
    let p16 := of_not_ne (fun hu => cl58 p14 hu p15)
    let p17 := fun hu => cl301 p16 hu
    let p18 := fun hu => cl474 a0 p3 p17 hu a1
    let p19 := fun hu => cl152 a0 hu
    let p20 := fun hu => cl470 p19 hu p16 a2
    cl126 p18 p20 p10
  have cl483 : col 17 ≠ 0 → col 16 ≠ 0 → col 11 ≠ 0 → col 20 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl479 hu a4
    let p1 := fun hu => cl446 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl234 hu p2
    let p4 := fun hu => cl482 hu a3 a4
    let p5 := fun hu => cl475 hu a0 a3 a4
    let p6 := of_not_ne (fun hu => cl150 p4 p5 hu)
    let p7 := fun hu => cl233 hu p6
    let p8 := of_not_ne (fun hu => cl22 p3 hu p7)
    let p9 := fun hu => cl229 p8 hu
    let p10 := fun hu => cl445 hu
    let p11 := of_not_ne (fun hu => cl146 hu p9 p10)
    let p12 := fun hu => cl342 hu p11
    let p13 := fun hu => cl401 hu a4
    let p14 := fun hu => cl481 hu a0 a1 a2 a3 p13
    let p15 := fun hu => cl410 hu a4
    let p16 := of_not_ne (fun hu => cl134 hu p14 p15)
    let p17 := fun hu => cl309 hu p16
    let p18 := fun hu => cl440 hu
    let p19 := of_not_ne (fun hu => cl58 p17 hu p18)
    let p20 := fun hu => cl301 p19 hu
    let p21 := of_not_ne (fun hu => cl74 p12 p20 hu)
    let p22 := fun hu => cl405 p16 hu
    let p23 := fun hu => cl323 hu p6
    let p24 := of_not_ne (fun hu => cl66 a1 hu p23)
    let p25 := fun hu => cl292 hu p24
    let p26 := fun hu => cl460 hu p25 p20 a1 a2
    let p27 := of_not_ne (fun hu => cl126 p26 hu p13)
    let p28 := fun hu => cl397 p27 hu
    let p29 := of_not_ne (fun hu => cl138 p22 p28 hu)
    cl341 p21 p29
  have cl484 : col 16 ≠ 0 → col 11 ≠ 0 → col 20 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl483 hu a0 a1 a2 a3)
    let p1 := fun hu => cl333 p0 hu
    let p2 := fun hu => cl416 hu a3
    let p3 := of_not_ne (fun hu => cl142 p1 hu p2)
    let p4 := fun hu => cl376 hu p3
    let p5 := fun hu => cl412 p3 hu
    let p6 := fun hu => cl466 hu a3
    let p7 := of_not_ne (fun hu => cl158 hu p5 p6)
    let p8 := fun hu => cl348 hu p7
    let p9 := fun hu => cl479 hu a3
    let p10 := fun hu => cl446 hu
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl234 hu p11
    let p13 := fun hu => cl482 hu a2 a3
    let p14 := fun hu => cl330 p0 hu
    let p15 := fun hu => cl410 hu a3
    let p16 := of_not_ne (fun hu => cl134 p14 hu p15)
    let p17 := fun hu => cl401 hu a3
    let p18 := of_not_ne (fun hu => cl458 p16 a0 a1 a2 hu p17)
    let p19 := fun hu => cl320 hu p18
    let p20 := of_not_ne (fun hu => cl66 a0 hu p19)
    let p21 := fun hu => cl322 p20 hu
    let p22 := of_not_ne (fun hu => cl150 p13 p21 hu)
    let p23 := fun hu => cl233 hu p22
    let p24 := of_not_ne (fun hu => cl22 p12 hu p23)
    let p25 := fun hu => cl226 p24 hu
    let p26 := of_not_ne (fun hu => cl78 p8 p25 hu)
    let p27 := fun hu => cl347 p26 hu
    let p28 := of_not_ne (fun hu => cl94 hu p4 p27)
    let p29 := fun hu => cl372 p28 hu
    let p30 := fun hu => cl243 hu p11
    let p31 := fun hu => cl239 hu p26
    let p32 := of_not_ne (fun hu => cl26 p30 hu p31)
    let p33 := fun hu => cl241 p32 hu
    cl126 p29 p33 p17
  have cl485 : col 31 = 0 → col 17 = 0 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl330 a1 hu
    let p1 := fun hu => cl410 hu a2
    let p2 := of_not_ne (fun hu => cl134 p0 hu p1)
    let p3 := fun hu => cl310 hu p2
    let p4 := fun hu => cl440 hu
    let p5 := of_not_ne (fun hu => cl58 hu p3 p4)
    let p6 := of_not_ne (fun hu => cl467 a0 p5 hu a2)
    let p7 := fun hu => cl333 a1 hu
    let p8 := fun hu => cl416 hu a2
    let p9 := of_not_ne (fun hu => cl142 p7 hu p8)
    let p10 := fun hu => cl412 p9 hu
    let p11 := fun hu => cl466 hu a2
    let p12 := of_not_ne (fun hu => cl158 hu p10 p11)
    let p13 := fun hu => cl348 hu p12
    let p14 := fun hu => cl372 hu a0
    let p15 := fun hu => cl376 hu p9
    let p16 := of_not_ne (fun hu => cl94 p14 p15 hu)
    let p17 := fun hu => cl347 hu p16
    let p18 := of_not_ne (fun hu => cl78 p13 hu p17)
    cl226 p6 p18
  have cl486 : col 17 = 0 → col 11 ≠ 0 → col 20 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl482 hu a2 a3
    let p1 := fun hu => cl485 hu a0 a3
    let p2 := fun hu => cl401 hu a3
    let p3 := of_not_ne (fun hu => cl126 p1 hu p2)
    let p4 := fun hu => cl211 hu p3
    let p5 := fun hu => cl333 a0 hu
    let p6 := fun hu => cl416 hu a3
    let p7 := of_not_ne (fun hu => cl142 p5 hu p6)
    let p8 := fun hu => cl412 p7 hu
    let p9 := fun hu => cl466 hu a3
    let p10 := of_not_ne (fun hu => cl158 hu p8 p9)
    let p11 := fun hu => cl348 hu p10
    let p12 := fun hu => cl479 hu a3
    let p13 := fun hu => cl446 hu
    let p14 := of_not_ne (fun hu => cl166 hu p12 p13)
    let p15 := fun hu => cl243 hu p14
    let p16 := fun hu => cl241 hu p3
    let p17 := of_not_ne (fun hu => cl26 p15 p16 hu)
    let p18 := fun hu => cl239 p17 hu
    let p19 := of_not_ne (fun hu => cl78 p11 hu p18)
    let p20 := fun hu => cl226 hu p19
    let p21 := fun hu => cl468 hu p0 a2 p4 p20 a3
    let p22 := of_not_ne (fun hu => cl484 hu a1 a2 a3)
    let p23 := fun hu => cl207 hu p22
    let p24 := of_not_ne (fun hu => cl14 p23 p4 hu)
    let p25 := fun hu => cl206 p24 hu
    let p26 := of_not_ne (fun hu => cl46 a1 hu p25)
    let p27 := fun hu => cl283 p26 hu
    let p28 := fun hu => cl445 hu
    cl146 p21 p27 p28
  have cl487 : col 31 = 1 → col 18 ≠ 0 → col 19 ≠ 1 → col 17 ≠ 0 → col 32 ≠ 0 → col 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl479 hu a5
    let p1 := fun hu => cl446 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl243 hu p2
    let p4 := fun hu => cl241 hu a0
    let p5 := of_not_ne (fun hu => cl26 p3 p4 hu)
    let p6 := fun hu => cl239 p5 hu
    let p7 := of_not_ne (fun hu => cl78 hu a2 p6)
    let p8 := fun hu => cl348 p7 hu
    let p9 := fun hu => cl466 hu a5
    let p10 := of_not_ne (fun hu => cl158 p8 hu p9)
    let p11 := fun hu => cl403 hu p10
    let p12 := of_not_ne (fun hu => cl130 a4 p11 hu)
    let p13 := fun hu => cl329 hu p12
    let p14 := of_not_ne (fun hu => cl70 a3 hu p13)
    let p15 := fun hu => cl331 p14 hu
    let p16 := fun hu => cl410 hu a5
    let p17 := of_not_ne (fun hu => cl134 hu p15 p16)
    let p18 := fun hu => cl309 hu p17
    let p19 := fun hu => cl440 hu
    let p20 := of_not_ne (fun hu => cl58 p18 hu p19)
    let p21 := fun hu => cl301 p20 hu
    let p22 := fun hu => cl405 p17 hu
    let p23 := fun hu => cl397 a0 hu
    let p24 := of_not_ne (fun hu => cl138 p22 p23 hu)
    let p25 := fun hu => cl341 hu p24
    cl74 a1 p21 p25
  have cl488 : col 11 ≠ 0 → col 20 ≠ 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl479 hu a2
    let p1 := fun hu => cl446 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl234 hu p2
    let p4 := fun hu => cl482 hu a1 a2
    let p5 := fun hu => cl486 hu a0 a1 a2
    let p6 := fun hu => cl475 hu p5 a1 a2
    let p7 := of_not_ne (fun hu => cl150 p4 p6 hu)
    let p8 := fun hu => cl233 hu p7
    let p9 := of_not_ne (fun hu => cl22 p3 hu p8)
    let p10 := fun hu => cl229 p9 hu
    let p11 := fun hu => cl445 hu
    let p12 := of_not_ne (fun hu => cl146 hu p10 p11)
    let p13 := fun hu => cl342 hu p12
    let p14 := fun hu => cl226 p9 hu
    let p15 := of_not_ne (fun hu => cl484 hu a0 a1 a2)
    let p16 := fun hu => cl318 p15 hu
    let p17 := fun hu => cl487 hu p13 p14 p5 p16 a2
    let p18 := fun hu => cl401 hu a2
    let p19 := of_not_ne (fun hu => cl126 hu p17 p18)
    let p20 := fun hu => cl372 hu p19
    let p21 := fun hu => cl390 hu p19
    let p22 := fun hu => cl287 hu p7
    let p23 := of_not_ne (fun hu => cl46 a0 hu p22)
    let p24 := fun hu => cl280 p23 hu
    let p25 := of_not_ne (fun hu => cl114 p21 p24 hu)
    let p26 := fun hu => cl338 hu p25
    let p27 := of_not_ne (fun hu => cl74 p13 hu p26)
    let p28 := fun hu => cl301 hu p27
    let p29 := fun hu => cl440 hu
    let p30 := of_not_ne (fun hu => cl58 hu p28 p29)
    let p31 := fun hu => cl309 p30 hu
    let p32 := fun hu => cl410 hu a2
    let p33 := of_not_ne (fun hu => cl134 p31 hu p32)
    let p34 := fun hu => cl331 hu p33
    let p35 := of_not_ne (fun hu => cl70 p5 p34 hu)
    let p36 := fun hu => cl329 p35 hu
    let p37 := of_not_ne (fun hu => cl130 p16 hu p36)
    let p38 := fun hu => cl403 p37 hu
    let p39 := fun hu => cl466 hu a2
    let p40 := of_not_ne (fun hu => cl158 hu p38 p39)
    let p41 := fun hu => cl411 hu p40
    let p42 := fun hu => cl416 hu a2
    let p43 := of_not_ne (fun hu => cl142 p41 hu p42)
    let p44 := fun hu => cl376 hu p43
    let p45 := fun hu => cl348 hu p40
    let p46 := of_not_ne (fun hu => cl78 p45 p14 hu)
    let p47 := fun hu => cl347 p46 hu
    cl94 p20 p44 p47
  have cl489 : col 20 ≠ 2 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl479 hu a1
    let p1 := fun hu => cl446 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl234 hu p2
    let p4 := of_not_ne (fun hu => cl488 hu a0 a1)
    let p5 := fun hu => cl282 p4 hu
    let p6 := fun hu => cl445 hu
    let p7 := of_not_ne (fun hu => cl146 p5 hu p6)
    let p8 := fun hu => cl229 hu p7
    let p9 := of_not_ne (fun hu => cl22 p3 p8 hu)
    let p10 := fun hu => cl233 p9 hu
    let p11 := fun hu => cl482 hu a0 a1
    let p12 := of_not_ne (fun hu => cl150 p11 hu p10)
    let p13 := of_not_ne (fun hu => cl475 p12 hu a0 a1)
    let p14 := fun hu => cl485 hu p13 a1
    let p15 := fun hu => cl401 hu a1
    let p16 := of_not_ne (fun hu => cl126 p14 hu p15)
    let p17 := fun hu => cl470 p10 p16 hu a1
    let p18 := fun hu => cl440 hu
    let p19 := of_not_ne (fun hu => cl58 hu p17 p18)
    let p20 := fun hu => cl300 p19 hu
    let p21 := fun hu => cl343 hu p7
    let p22 := fun hu => cl279 p4 hu
    let p23 := fun hu => cl391 hu p16
    let p24 := of_not_ne (fun hu => cl114 p22 p23 hu)
    let p25 := fun hu => cl338 hu p24
    cl74 p20 p21 p25
  have cl491 : col 31 = 1 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl181 hu a0
    let p1 := of_not_ne (fun hu => cl489 hu a1)
    let p2 := of_not_ne (fun hu => cl464 hu p1)
    let p3 := fun hu => cl179 hu p2
    let p4 := of_not_ne (fun hu => cl2 hu p0 p3)
    let p5 := fun hu => cl174 p4 hu
    let p6 := fun hu => cl451 hu
    let p7 := of_not_ne (fun hu => cl34 p5 hu p6)
    let p8 := fun hu => cl262 p7 hu
    let p9 := fun hu => cl356 p1 hu
    let p10 := of_not_ne (fun hu => cl110 hu p8 p9)
    let p11 := fun hu => cl306 hu p10
    let p12 := fun hu => cl440 hu
    let p13 := of_not_ne (fun hu => cl58 p11 hu p12)
    let p14 := of_not_ne (fun hu => cl472 a0 p13 hu a1)
    let p15 := fun hu => cl229 p14 hu
    let p16 := fun hu => cl445 hu
    let p17 := of_not_ne (fun hu => cl146 hu p15 p16)
    let p18 := fun hu => cl342 hu p17
    let p19 := fun hu => cl301 p13 hu
    let p20 := fun hu => cl310 p13 hu
    let p21 := fun hu => cl410 hu a1
    let p22 := of_not_ne (fun hu => cl134 hu p20 p21)
    let p23 := fun hu => cl405 p22 hu
    let p24 := fun hu => cl397 a0 hu
    let p25 := of_not_ne (fun hu => cl138 p23 p24 hu)
    let p26 := fun hu => cl341 hu p25
    cl74 p18 p19 p26
  have cl492 : col 42 = 2 → False := fun a0 =>
    let p0 := fun hu => cl491 hu a0
    let p1 := fun hu => cl401 hu a0
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl372 hu p2
    let p4 := fun hu => cl297 hu p2
    let p5 := of_not_ne (fun hu => cl489 hu a0)
    let p6 := fun hu => cl296 hu p5
    let p7 := of_not_ne (fun hu => cl54 p4 hu p6)
    let p8 := fun hu => cl292 p7 hu
    let p9 := fun hu => cl210 hu p2
    let p10 := fun hu => cl180 hu p2
    let p11 := of_not_ne (fun hu => cl464 hu p5)
    let p12 := fun hu => cl179 hu p11
    let p13 := of_not_ne (fun hu => cl2 p10 hu p12)
    let p14 := fun hu => cl175 p13 hu
    let p15 := fun hu => cl451 hu
    let p16 := of_not_ne (fun hu => cl34 hu p14 p15)
    let p17 := fun hu => cl261 p16 hu
    let p18 := fun hu => cl356 p5 hu
    let p19 := of_not_ne (fun hu => cl110 p17 hu p18)
    let p20 := fun hu => cl307 hu p19
    let p21 := fun hu => cl440 hu
    let p22 := of_not_ne (fun hu => cl58 hu p20 p21)
    let p23 := of_not_ne (fun hu => cl467 p2 p22 hu a0)
    let p24 := fun hu => cl229 p23 hu
    let p25 := fun hu => cl445 hu
    let p26 := of_not_ne (fun hu => cl146 hu p24 p25)
    let p27 := fun hu => cl282 hu p26
    let p28 := fun hu => cl390 hu p2
    let p29 := fun hu => cl300 p22 hu
    let p30 := fun hu => cl396 p2 hu
    let p31 := fun hu => cl309 p22 hu
    let p32 := fun hu => cl410 hu a0
    let p33 := of_not_ne (fun hu => cl134 p31 hu p32)
    let p34 := fun hu => cl406 p33 hu
    let p35 := of_not_ne (fun hu => cl138 p30 p34 hu)
    let p36 := fun hu => cl341 hu p35
    let p37 := of_not_ne (fun hu => cl74 p29 hu p36)
    let p38 := fun hu => cl337 p37 hu
    let p39 := of_not_ne (fun hu => cl114 p28 p38 hu)
    let p40 := fun hu => cl281 hu p39
    let p41 := of_not_ne (fun hu => cl46 p27 hu p40)
    let p42 := fun hu => cl205 hu p41
    let p43 := of_not_ne (fun hu => cl14 p9 p42 hu)
    let p44 := fun hu => cl209 p43 hu
    let p45 := of_not_ne (fun hu => cl66 hu p8 p44)
    let p46 := fun hu => cl318 p45 hu
    let p47 := fun hu => cl359 p5 hu
    let p48 := of_not_ne (fun hu => cl130 p46 hu p47)
    let p49 := fun hu => cl403 p48 hu
    let p50 := fun hu => cl466 hu a0
    let p51 := of_not_ne (fun hu => cl158 hu p49 p50)
    let p52 := fun hu => cl411 hu p51
    let p53 := fun hu => cl416 hu a0
    let p54 := of_not_ne (fun hu => cl142 p52 hu p53)
    let p55 := fun hu => cl376 hu p54
    let p56 := fun hu => cl348 hu p51
    let p57 := fun hu => cl226 p23 hu
    let p58 := of_not_ne (fun hu => cl78 p56 p57 hu)
    let p59 := fun hu => cl347 p58 hu
    cl94 p3 p55 p59
  have cl493 : col 17 = 2 → col 23 ≠ 2 → col 3 ≠ 2 → col 35 ≠ 0 → col 5 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl335 a0 hu
    let p1 := of_not_ne (fun hu => cl142 a3 hu p0)
    let p2 := fun hu => cl412 p1 hu
    let p3 := fun hu => cl376 hu p1
    let p4 := of_not_ne (fun hu => cl94 hu p3 a1)
    let p5 := fun hu => cl345 hu p4
    let p6 := fun hu => cl226 a4 hu
    let p7 := of_not_ne (fun hu => cl78 p5 p6 hu)
    let p8 := fun hu => cl350 p7 hu
    let p9 := of_not_ne (fun hu => cl158 hu p2 p8)
    let p10 := fun hu => cl402 hu p9
    let p11 := fun hu => cl329 a0 hu
    let p12 := of_not_ne (fun hu => cl130 p10 hu p11)
    let p13 := fun hu => cl319 hu p12
    let p14 := fun hu => cl417 hu p9
    let p15 := fun hu => cl232 a4 hu
    let p16 := of_not_ne (fun hu => cl150 p14 p15 hu)
    let p17 := fun hu => cl323 hu p16
    let p18 := of_not_ne (fun hu => cl66 hu p13 p17)
    let p19 := fun hu => cl207 hu p18
    let p20 := fun hu => cl229 a4 hu
    let p21 := fun hu => cl445 hu
    let p22 := of_not_ne (fun hu => cl146 hu p20 p21)
    let p23 := fun hu => cl282 hu p22
    let p24 := fun hu => cl287 hu p16
    let p25 := of_not_ne (fun hu => cl46 p23 hu p24)
    let p26 := fun hu => cl205 hu p25
    cl14 p19 p26 a2
  have cl494 : col 16 = 1 → col 32 ≠ 0 → col 13 ≠ 2 → col 20 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl292 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a2)
    let p2 := fun hu => cl294 p1 hu
    let p3 := fun hu => cl319 a0 hu
    let p4 := of_not_ne (fun hu => cl130 a1 p3 hu)
    let p5 := fun hu => cl359 hu p4
    cl82 p2 a3 p5
  have cl495 : col 39 = 2 → col 23 ≠ 2 → col 35 ≠ 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl350 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu a3 p0)
    let p2 := fun hu => cl345 p1 hu
    let p3 := fun hu => cl413 hu a0
    let p4 := of_not_ne (fun hu => cl142 a2 hu p3)
    let p5 := fun hu => cl376 hu p4
    cl94 p2 p5 a1
  have cl496 : col 16 = 0 → col 3 ≠ 2 → col 5 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl229 a2 hu
    let p1 := fun hu => cl445 hu
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl282 hu p2
    let p4 := fun hu => cl207 hu a0
    let p5 := of_not_ne (fun hu => cl14 p4 hu a1)
    let p6 := fun hu => cl205 p5 hu
    let p7 := fun hu => cl321 a0 hu
    let p8 := fun hu => cl232 a2 hu
    let p9 := of_not_ne (fun hu => cl150 p7 p8 hu)
    let p10 := fun hu => cl287 hu p9
    cl46 p3 p6 p10
  have cl497 : col 42 = 0 → col 5 = 1 → col 27 = 1 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl232 a1 hu
    let p1 := fun hu => cl399 hu a0
    let p2 := of_not_ne (fun hu => cl126 p1 a3 hu)
    let p3 := fun hu => cl212 hu p2
    let p4 := fun hu => cl496 hu p3 a1
    let p5 := fun hu => cl325 hu a2
    let p6 := fun hu => cl374 hu p2
    let p7 := fun hu => cl414 hu a0
    let p8 := fun hu => cl493 hu p6 p3 p7 a1
    let p9 := of_not_ne (fun hu => cl70 hu p5 p8)
    let p10 := fun hu => cl327 p9 hu
    let p11 := fun hu => cl299 hu p2
    let p12 := fun hu => cl355 hu a2
    let p13 := fun hu => cl494 hu p10 p11 p12
    let p14 := of_not_ne (fun hu => cl66 p4 p13 hu)
    let p15 := fun hu => cl323 p14 hu
    let p16 := of_not_ne (fun hu => cl150 hu p0 p15)
    let p17 := fun hu => cl417 p16 hu
    let p18 := fun hu => cl320 p14 hu
    let p19 := of_not_ne (fun hu => cl130 p10 hu p18)
    let p20 := fun hu => cl403 p19 hu
    let p21 := fun hu => cl226 a1 hu
    let p22 := fun hu => cl495 hu p6 p7 p21
    cl158 p17 p20 p22
  have cl498 : col 16 = 2 → col 39 ≠ 2 → col 32 ≠ 0 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl323 a0 hu
    let p1 := of_not_ne (fun hu => cl150 hu a3 p0)
    let p2 := fun hu => cl417 p1 hu
    let p3 := fun hu => cl320 a0 hu
    let p4 := of_not_ne (fun hu => cl130 a2 hu p3)
    let p5 := fun hu => cl403 p4 hu
    cl158 p2 p5 a1
  have cl499 : col 16 ≠ 0 → col 16 ≠ 2 → col 32 ≠ 0 → col 34 ≠ 2 → col 11 ≠ 0 → col 20 ≠ 1 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl66 a0 hu a1)
    let p1 := of_not_ne (fun hu => cl494 p0 a2 hu a5)
    let p2 := fun hu => cl299 p1 hu
    let p3 := of_not_ne (fun hu => cl126 hu a6 p2)
    let p4 := fun hu => cl292 hu p0
    let p5 := of_not_ne (fun hu => cl460 p3 p4 hu a0 a4)
    let p6 := fun hu => cl396 p3 hu
    let p7 := of_not_ne (fun hu => cl138 p6 hu a3)
    cl340 p5 p7
  have cl500 : col 5 = 1 → col 27 = 1 → col 31 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl307 hu a1
    let p1 := fun hu => cl440 hu
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl300 p2 hu
    let p4 := fun hu => cl325 hu a1
    let p5 := fun hu => cl309 p2 hu
    let p6 := fun hu => cl497 hu a0 a1 a2
    let p7 := fun hu => cl492 hu
    let p8 := of_not_ne (fun hu => cl170 p6 hu p7)
    let p9 := fun hu => cl409 hu p8
    let p10 := of_not_ne (fun hu => cl134 p5 p9 hu)
    let p11 := fun hu => cl332 hu p10
    let p12 := of_not_ne (fun hu => cl70 hu p4 p11)
    let p13 := fun hu => cl333 p12 hu
    let p14 := fun hu => cl415 hu p8
    let p15 := of_not_ne (fun hu => cl142 p13 p14 hu)
    let p16 := fun hu => cl413 p15 hu
    let p17 := fun hu => cl327 p12 hu
    let p18 := fun hu => cl232 a0 hu
    let p19 := fun hu => cl498 hu p16 p17 p18
    let p20 := fun hu => cl407 p10 hu
    let p21 := fun hu => cl229 a0 hu
    let p22 := fun hu => cl445 hu
    let p23 := of_not_ne (fun hu => cl146 hu p21 p22)
    let p24 := fun hu => cl282 hu p23
    let p25 := fun hu => cl355 hu a1
    let p26 := of_not_ne (fun hu => cl499 hu p19 p17 p20 p24 p25 a2)
    let p27 := of_not_ne (fun hu => cl496 p26 hu a0)
    let p28 := fun hu => cl212 p27 hu
    let p29 := of_not_ne (fun hu => cl126 hu a2 p28)
    let p30 := fun hu => cl396 p29 hu
    let p31 := of_not_ne (fun hu => cl138 p30 hu p20)
    let p32 := fun hu => cl340 hu p31
    let p33 := fun hu => cl390 hu p29
    let p34 := fun hu => cl206 p27 hu
    let p35 := of_not_ne (fun hu => cl46 p24 hu p34)
    let p36 := fun hu => cl280 p35 hu
    let p37 := of_not_ne (fun hu => cl114 p33 p36 hu)
    let p38 := fun hu => cl338 hu p37
    cl74 p3 p32 p38
  have cl501 : col 37 = 2 → col 27 = 1 → col 31 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl262 hu a1
    let p1 := fun hu => cl451 hu
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl255 p2 hu
    let p4 := fun hu => cl500 hu a1 a2
    let p5 := fun hu => cl233 hu a0
    let p6 := of_not_ne (fun hu => cl22 hu p4 p5)
    let p7 := fun hu => cl234 p6 hu
    let p8 := fun hu => cl446 hu
    let p9 := of_not_ne (fun hu => cl166 p7 hu p8)
    let p10 := fun hu => cl316 hu p9
    let p11 := of_not_ne (fun hu => cl62 p3 p10 hu)
    let p12 := fun hu => cl314 p11 hu
    let p13 := of_not_ne (fun hu => cl126 hu a2 p12)
    let p14 := fun hu => cl372 hu p13
    let p15 := fun hu => cl225 p6 hu
    let p16 := fun hu => cl240 hu p13
    let p17 := fun hu => cl244 hu p9
    let p18 := of_not_ne (fun hu => cl26 p16 p17 hu)
    let p19 := fun hu => cl239 p18 hu
    let p20 := of_not_ne (fun hu => cl78 p15 hu p19)
    let p21 := fun hu => cl346 p20 hu
    let p22 := of_not_ne (fun hu => cl94 p14 p21 hu)
    let p23 := fun hu => cl419 a0 hu
    let p24 := fun hu => cl471 hu p15 p21 p23
    let p25 := fun hu => cl399 p13 hu
    let p26 := fun hu => cl492 hu
    let p27 := of_not_ne (fun hu => cl170 p25 hu p26)
    let p28 := fun hu => cl415 hu p27
    let p29 := of_not_ne (fun hu => cl142 p24 p28 hu)
    cl377 p22 p29
  have cl502 : col 31 = 0 → col 39 = 0 → col 5 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl348 hu a1
    let p1 := fun hu => cl372 hu a0
    let p2 := fun hu => cl411 hu a1
    let p3 := fun hu => cl399 a0 hu
    let p4 := fun hu => cl492 hu
    let p5 := of_not_ne (fun hu => cl170 p3 hu p4)
    let p6 := fun hu => cl415 hu p5
    let p7 := of_not_ne (fun hu => cl142 p2 p6 hu)
    let p8 := fun hu => cl377 hu p7
    let p9 := of_not_ne (fun hu => cl94 p1 hu p8)
    let p10 := fun hu => cl346 hu p9
    let p11 := of_not_ne (fun hu => cl78 p0 p10 hu)
    let p12 := fun hu => cl227 hu p11
    let p13 := of_not_ne (fun hu => cl22 hu a2 p12)
    let p14 := fun hu => cl234 p13 hu
    let p15 := fun hu => cl240 hu a0
    let p16 := fun hu => cl239 hu p11
    let p17 := of_not_ne (fun hu => cl26 p15 hu p16)
    let p18 := fun hu => cl244 p17 hu
    let p19 := fun hu => cl446 hu
    cl166 p14 p18 p19
  have cl503 : col 39 = 0 → col 27 = 1 → col 31 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl348 hu a0
    let p1 := fun hu => cl262 hu a1
    let p2 := fun hu => cl451 hu
    let p3 := of_not_ne (fun hu => cl34 hu p1 p2)
    let p4 := fun hu => cl255 p3 hu
    let p5 := fun hu => cl500 hu a1 a2
    let p6 := fun hu => cl502 hu a0 p5
    let p7 := of_not_ne (fun hu => cl126 p6 a2 hu)
    let p8 := fun hu => cl314 hu p7
    let p9 := of_not_ne (fun hu => cl62 p4 hu p8)
    let p10 := fun hu => cl316 p9 hu
    let p11 := fun hu => cl446 hu
    let p12 := of_not_ne (fun hu => cl166 hu p10 p11)
    let p13 := fun hu => cl243 hu p12
    let p14 := fun hu => cl242 hu p7
    let p15 := of_not_ne (fun hu => cl26 p13 hu p14)
    let p16 := fun hu => cl238 p15 hu
    let p17 := fun hu => cl234 hu p12
    let p18 := of_not_ne (fun hu => cl22 p17 p5 hu)
    let p19 := fun hu => cl227 p18 hu
    cl78 p0 p16 p19
  have cl504 : col 35 = 0 → col 27 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl307 hu a1
    let p1 := fun hu => cl440 hu
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl309 p2 hu
    let p4 := fun hu => cl414 a0 hu
    let p5 := fun hu => cl492 hu
    let p6 := of_not_ne (fun hu => cl170 p4 hu p5)
    let p7 := fun hu => cl409 hu p6
    let p8 := fun hu => cl333 hu a0
    let p9 := fun hu => cl325 hu a1
    let p10 := of_not_ne (fun hu => cl70 p8 p9 hu)
    let p11 := fun hu => cl332 p10 hu
    cl134 p3 p7 p11
  have cl505 : col 39 = 2 → col 27 = 1 → col 31 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl504 hu a1
    let p1 := fun hu => cl413 hu a0
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl415 p2 hu
    let p4 := fun hu => cl466 a0 hu
    let p5 := of_not_ne (fun hu => cl170 hu p3 p4)
    let p6 := fun hu => cl399 hu p5
    let p7 := of_not_ne (fun hu => cl126 p6 a2 hu)
    let p8 := fun hu => cl374 hu p7
    let p9 := of_not_ne (fun hu => cl495 a0 p8 p0 hu)
    let p10 := fun hu => cl238 hu p9
    let p11 := fun hu => cl242 hu p7
    let p12 := of_not_ne (fun hu => cl26 hu p10 p11)
    let p13 := fun hu => cl262 hu a1
    let p14 := fun hu => cl451 hu
    let p15 := of_not_ne (fun hu => cl34 hu p13 p14)
    let p16 := fun hu => cl255 p15 hu
    let p17 := fun hu => cl314 hu p7
    let p18 := of_not_ne (fun hu => cl62 p16 hu p17)
    let p19 := fun hu => cl316 p18 hu
    let p20 := fun hu => cl446 hu
    let p21 := of_not_ne (fun hu => cl166 hu p19 p20)
    cl243 p12 p21
  have cl506 : col 27 = 1 → col 31 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl503 hu a0 a1
    let p1 := fun hu => cl505 hu a0 a1
    let p2 := of_not_ne (fun hu => cl158 p0 hu p1)
    let p3 := fun hu => cl418 hu p2
    let p4 := fun hu => cl501 hu a0 a1
    let p5 := of_not_ne (fun hu => cl150 hu p3 p4)
    let p6 := fun hu => cl321 hu p5
    let p7 := fun hu => cl325 hu a0
    let p8 := fun hu => cl504 hu a0
    let p9 := fun hu => cl412 hu p2
    let p10 := of_not_ne (fun hu => cl142 p8 p9 hu)
    let p11 := fun hu => cl335 hu p10
    let p12 := of_not_ne (fun hu => cl70 hu p7 p11)
    let p13 := fun hu => cl327 p12 hu
    let p14 := fun hu => cl498 hu p1 p13 p3
    let p15 := fun hu => cl285 hu p5
    let p16 := fun hu => cl355 hu a0
    let p17 := of_not_ne (fun hu => cl499 p6 p14 p13 hu p15 p16 a1)
    let p18 := fun hu => cl398 hu p17
    let p19 := of_not_ne (fun hu => cl126 hu a1 p18)
    let p20 := fun hu => cl399 p19 hu
    let p21 := fun hu => cl307 hu a0
    let p22 := fun hu => cl440 hu
    let p23 := of_not_ne (fun hu => cl58 hu p21 p22)
    let p24 := fun hu => cl309 p23 hu
    let p25 := fun hu => cl407 hu p17
    let p26 := of_not_ne (fun hu => cl134 p24 hu p25)
    let p27 := fun hu => cl409 p26 hu
    let p28 := fun hu => cl492 hu
    cl170 p20 p27 p28
  have cl507 : col 5 = 0 → col 19 ≠ 1 → col 6 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl234 a0 hu
    let p1 := fun hu => cl446 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl244 hu p2
    let p4 := fun hu => cl225 a0 hu
    let p5 := of_not_ne (fun hu => cl78 p4 a1 hu)
    let p6 := fun hu => cl239 hu p5
    cl26 a2 p3 p6
  have cl508 : col 18 ≠ 1 → col 39 = 1 → col 5 ≠ 0 → col 20 ≠ 2 → col 31 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl390 hu a4
    let p1 := fun hu => cl403 hu a1
    let p2 := fun hu => cl474 hu p1 a0 a4 a3
    let p3 := fun hu => cl418 hu a1
    let p4 := of_not_ne (fun hu => cl150 p2 p3 hu)
    let p5 := fun hu => cl233 hu p4
    let p6 := of_not_ne (fun hu => cl22 a2 hu p5)
    let p7 := fun hu => cl229 p6 hu
    let p8 := fun hu => cl445 hu
    let p9 := of_not_ne (fun hu => cl146 hu p7 p8)
    let p10 := fun hu => cl282 hu p9
    let p11 := fun hu => cl287 hu p4
    let p12 := of_not_ne (fun hu => cl46 p10 hu p11)
    let p13 := fun hu => cl280 p12 hu
    let p14 := fun hu => cl342 hu p9
    let p15 := of_not_ne (fun hu => cl74 p14 a0 hu)
    let p16 := fun hu => cl338 p15 hu
    cl114 p0 p13 p16
  have cl509 : col 18 = 1 → col 34 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl301 hu a0
    let p1 := fun hu => cl440 hu
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl309 p2 hu
    let p4 := fun hu => cl340 a0 hu
    let p5 := of_not_ne (fun hu => cl138 a1 p4 hu)
    let p6 := fun hu => cl407 hu p5
    cl134 p3 a2 p6
  have cl510 : col 31 = 0 → col 23 ≠ 2 → col 33 ≠ 1 → col 39 ≠ 2 → col 0 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl390 hu a0
    let p1 := fun hu => cl396 a0 hu
    let p2 := fun hu => cl509 hu p1 a2
    let p3 := fun hu => cl372 hu a0
    let p4 := of_not_ne (fun hu => cl94 p3 hu a1)
    let p5 := fun hu => cl346 hu p4
    let p6 := fun hu => cl240 hu a0
    let p7 := fun hu => cl507 hu p5 p6
    let p8 := fun hu => cl180 hu a0
    let p9 := of_not_ne (fun hu => cl2 p8 hu a4)
    let p10 := fun hu => cl175 p9 hu
    let p11 := fun hu => cl451 hu
    let p12 := of_not_ne (fun hu => cl34 hu p10 p11)
    let p13 := fun hu => cl261 p12 hu
    let p14 := of_not_ne (fun hu => cl110 p13 a5 hu)
    let p15 := fun hu => cl356 hu p14
    let p16 := fun hu => cl508 p2 hu p7 p15 a0
    let p17 := of_not_ne (fun hu => cl158 hu p16 a3)
    let p18 := of_not_ne (fun hu => cl502 a0 p17 hu)
    let p19 := fun hu => cl229 p18 hu
    let p20 := fun hu => cl445 hu
    let p21 := of_not_ne (fun hu => cl146 hu p19 p20)
    let p22 := fun hu => cl282 hu p21
    let p23 := fun hu => cl417 hu p17
    let p24 := fun hu => cl232 p18 hu
    let p25 := of_not_ne (fun hu => cl150 p23 p24 hu)
    let p26 := fun hu => cl287 hu p25
    let p27 := of_not_ne (fun hu => cl46 p22 hu p26)
    let p28 := fun hu => cl280 p27 hu
    let p29 := fun hu => cl342 hu p21
    let p30 := of_not_ne (fun hu => cl74 p29 p2 hu)
    let p31 := fun hu => cl338 p30 hu
    cl114 p0 p28 p31
  have cl511 : col 25 = 2 → col 20 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl352 a1 hu
    let p1 := fun hu => cl380 hu a0
    let p2 := of_not_ne (fun hu => cl98 hu p0 p1)
    let p3 := fun hu => cl267 hu p2
    let p4 := fun hu => cl217 hu a1
    let p5 := fun hu => cl221 hu a0
    let p6 := of_not_ne (fun hu => cl18 hu p4 p5)
    let p7 := fun hu => cl213 p6 hu
    let p8 := fun hu => cl290 hu a0
    let p9 := of_not_ne (fun hu => cl50 p7 hu p8)
    let p10 := fun hu => cl265 hu p9
    let p11 := fun hu => cl222 p6 hu
    let p12 := fun hu => cl361 a1 hu
    let p13 := of_not_ne (fun hu => cl154 p11 p12 hu)
    let p14 := fun hu => cl272 hu p13
    cl38 p3 p10 p14
  have cl512 : col 5 = 1 → col 32 ≠ 0 → col 31 = 2 → col 39 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl212 hu a2
    let p1 := fun hu => cl496 hu p0 a0
    let p2 := fun hu => cl232 a0 hu
    let p3 := fun hu => cl498 hu a3 a1 p2
    let p4 := of_not_ne (fun hu => cl66 p1 hu p3)
    let p5 := fun hu => cl299 hu a2
    let p6 := of_not_ne (fun hu => cl494 p4 a1 p5 hu)
    let p7 := fun hu => cl361 p6 hu
    let p8 := fun hu => cl235 a0 hu
    let p9 := fun hu => cl446 hu
    let p10 := of_not_ne (fun hu => cl166 hu p8 p9)
    let p11 := fun hu => cl315 hu p10
    let p12 := fun hu => cl314 hu a2
    let p13 := of_not_ne (fun hu => cl62 p11 hu p12)
    let p14 := fun hu => cl256 hu p13
    let p15 := fun hu => cl451 hu
    let p16 := of_not_ne (fun hu => cl34 hu p14 p15)
    let p17 := fun hu => cl174 hu p16
    let p18 := of_not_ne (fun hu => cl2 p17 hu a4)
    let p19 := fun hu => cl178 p18 hu
    let p20 := fun hu => cl511 hu p6
    let p21 := of_not_ne (fun hu => cl102 hu p19 p20)
    let p22 := fun hu => cl219 hu p21
    let p23 := fun hu => cl217 hu p6
    let p24 := of_not_ne (fun hu => cl18 p22 p23 hu)
    let p25 := fun hu => cl224 p24 hu
    let p26 := of_not_ne (fun hu => cl154 hu p7 p25)
    let p27 := fun hu => cl270 hu p26
    let p28 := fun hu => cl288 hu p21
    let p29 := fun hu => cl215 p24 hu
    let p30 := of_not_ne (fun hu => cl50 p28 hu p29)
    let p31 := fun hu => cl265 hu p30
    let p32 := fun hu => cl378 hu p21
    let p33 := fun hu => cl352 p6 hu
    let p34 := of_not_ne (fun hu => cl98 p32 p33 hu)
    let p35 := fun hu => cl269 hu p34
    cl38 p27 p31 p35
  have cl513 : col 20 = 1 → col 16 ≠ 1 → col 32 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl295 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a3)
    let p2 := fun hu => cl291 p1 hu
    let p3 := fun hu => cl358 a0 hu
    let p4 := of_not_ne (fun hu => cl130 a2 p3 hu)
    let p5 := fun hu => cl320 hu p4
    cl66 p2 a1 p5
  have cl514 : col 25 = 1 → col 20 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl289 hu a0
    let p1 := fun hu => cl216 hu a1
    let p2 := fun hu => cl220 hu a0
    let p3 := of_not_ne (fun hu => cl18 p1 p2 hu)
    let p4 := fun hu => cl215 p3 hu
    let p5 := of_not_ne (fun hu => cl50 hu p0 p4)
    let p6 := fun hu => cl264 hu p5
    let p7 := fun hu => cl360 a1 hu
    let p8 := fun hu => cl224 p3 hu
    let p9 := of_not_ne (fun hu => cl154 p7 hu p8)
    let p10 := fun hu => cl271 hu p9
    let p11 := fun hu => cl351 a1 hu
    let p12 := fun hu => cl379 hu a0
    let p13 := of_not_ne (fun hu => cl98 p11 p12 hu)
    let p14 := fun hu => cl269 hu p13
    cl38 p6 p10 p14
  have cl515 : col 20 = 0 → col 25 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl216 hu a0
    let p1 := fun hu => cl514 hu a0
    let p2 := of_not_ne (fun hu => cl102 a1 p1 hu)
    let p3 := fun hu => cl221 hu p2
    let p4 := of_not_ne (fun hu => cl18 p0 hu p3)
    let p5 := fun hu => cl214 p4 hu
    let p6 := fun hu => cl290 hu p2
    let p7 := of_not_ne (fun hu => cl50 hu p5 p6)
    let p8 := fun hu => cl264 hu p7
    let p9 := fun hu => cl351 a0 hu
    let p10 := fun hu => cl380 hu p2
    let p11 := of_not_ne (fun hu => cl98 p9 hu p10)
    let p12 := fun hu => cl268 hu p11
    let p13 := fun hu => cl360 a0 hu
    let p14 := fun hu => cl223 p4 hu
    let p15 := of_not_ne (fun hu => cl154 p13 p14 hu)
    let p16 := fun hu => cl272 hu p15
    cl38 p8 p12 p16
  have cl516 : col 39 = 0 → col 5 ≠ 0 → col 31 = 2 → col 17 ≠ 2 → col 39 ≠ 2 → col 0 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl348 hu a0
    let p1 := fun hu => cl402 hu a0
    let p2 := fun hu => cl512 hu p1 a2 a4 a5
    let p3 := of_not_ne (fun hu => cl22 a1 p2 hu)
    let p4 := fun hu => cl227 p3 hu
    let p5 := of_not_ne (fun hu => cl78 p0 hu p4)
    let p6 := fun hu => cl238 hu p5
    let p7 := fun hu => cl242 hu a2
    let p8 := of_not_ne (fun hu => cl26 hu p6 p7)
    let p9 := fun hu => cl243 p8 hu
    let p10 := fun hu => cl446 hu
    let p11 := of_not_ne (fun hu => cl166 p9 hu p10)
    let p12 := fun hu => cl316 hu p11
    let p13 := fun hu => cl314 hu a2
    let p14 := of_not_ne (fun hu => cl62 hu p12 p13)
    let p15 := fun hu => cl255 hu p14
    let p16 := fun hu => cl451 hu
    let p17 := of_not_ne (fun hu => cl34 p15 hu p16)
    let p18 := fun hu => cl175 hu p17
    let p19 := of_not_ne (fun hu => cl2 hu p18 a5)
    let p20 := fun hu => cl177 p19 hu
    let p21 := fun hu => cl515 hu p20
    let p22 := fun hu => cl417 hu a0
    let p23 := fun hu => cl233 p3 hu
    let p24 := of_not_ne (fun hu => cl150 p22 hu p23)
    let p25 := fun hu => cl322 hu p24
    let p26 := fun hu => cl299 hu a2
    let p27 := fun hu => cl513 hu p25 p1 p26
    let p28 := of_not_ne (fun hu => cl82 p21 p27 hu)
    let p29 := fun hu => cl356 p28 hu
    let p30 := of_not_ne (fun hu => cl110 hu a6 p29)
    let p31 := fun hu => cl324 hu p30
    let p32 := fun hu => cl359 p28 hu
    let p33 := of_not_ne (fun hu => cl130 p1 hu p32)
    let p34 := fun hu => cl328 hu p33
    cl70 p31 p34 a3
  have cl517 : col 41 = 1 → col 19 ≠ 1 → col 5 ≠ 0 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl244 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu p0 a3)
    let p2 := fun hu => cl237 p1 hu
    let p3 := fun hu => cl235 hu a0
    let p4 := of_not_ne (fun hu => cl22 a2 p3 hu)
    let p5 := fun hu => cl227 p4 hu
    cl78 p2 a1 p5
  have cl518 : col 20 ≠ 1 → col 20 ≠ 2 → col 37 ≠ 1 → col 5 ≠ 0 → col 31 = 2 → col 39 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl82 hu a0 a1)
    let p1 := fun hu => cl357 p0 hu
    let p2 := fun hu => cl299 hu a4
    let p3 := fun hu => cl494 hu p1 p2 a0
    let p4 := fun hu => cl498 hu a5 p1 a2
    let p5 := of_not_ne (fun hu => cl66 hu p3 p4)
    let p6 := fun hu => cl321 p5 hu
    let p7 := fun hu => cl512 hu p1 a4 a5 a6
    let p8 := of_not_ne (fun hu => cl22 a3 p7 hu)
    let p9 := fun hu => cl233 p8 hu
    cl150 p6 a2 p9
  have cl519 : col 5 ≠ 0 → col 31 = 2 → col 17 ≠ 2 → col 39 ≠ 2 → col 0 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl516 hu a0 a1 a2 a3 a4 a5
    let p1 := of_not_ne (fun hu => cl158 p0 hu a3)
    let p2 := fun hu => cl349 hu p1
    let p3 := fun hu => cl242 hu a1
    let p4 := fun hu => cl517 hu p2 a0 p3
    let p5 := fun hu => cl446 hu
    let p6 := of_not_ne (fun hu => cl166 hu p4 p5)
    let p7 := fun hu => cl315 hu p6
    let p8 := fun hu => cl314 hu a1
    let p9 := of_not_ne (fun hu => cl62 p7 hu p8)
    let p10 := fun hu => cl256 hu p9
    let p11 := fun hu => cl451 hu
    let p12 := of_not_ne (fun hu => cl34 hu p10 p11)
    let p13 := fun hu => cl261 p12 hu
    let p14 := of_not_ne (fun hu => cl110 p13 a5 hu)
    let p15 := fun hu => cl356 hu p14
    let p16 := fun hu => cl418 hu p1
    let p17 := of_not_ne (fun hu => cl518 hu p15 p16 a0 a1 a3 a4)
    let p18 := fun hu => cl361 p17 hu
    let p19 := fun hu => cl174 hu p12
    let p20 := of_not_ne (fun hu => cl2 p19 hu a4)
    let p21 := fun hu => cl178 p20 hu
    let p22 := fun hu => cl511 hu p17
    let p23 := of_not_ne (fun hu => cl102 hu p21 p22)
    let p24 := fun hu => cl219 hu p23
    let p25 := fun hu => cl217 hu p17
    let p26 := of_not_ne (fun hu => cl18 p24 p25 hu)
    let p27 := fun hu => cl224 p26 hu
    let p28 := of_not_ne (fun hu => cl154 hu p18 p27)
    let p29 := fun hu => cl270 hu p28
    let p30 := fun hu => cl288 hu p23
    let p31 := fun hu => cl215 p26 hu
    let p32 := of_not_ne (fun hu => cl50 p30 hu p31)
    let p33 := fun hu => cl265 hu p32
    let p34 := fun hu => cl378 hu p23
    let p35 := fun hu => cl352 p17 hu
    let p36 := of_not_ne (fun hu => cl98 p34 p35 hu)
    let p37 := fun hu => cl269 hu p36
    cl38 p29 p33 p37
  have cl520 : col 39 = 1 → col 20 ≠ 0 → col 11 ≠ 1 → col 37 ≠ 0 → col 13 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl418 hu a0
    let p1 := of_not_ne (fun hu => cl150 a3 p0 hu)
    let p2 := fun hu => cl287 hu p1
    let p3 := of_not_ne (fun hu => cl46 hu a2 p2)
    let p4 := fun hu => cl204 hu p3
    let p5 := of_not_ne (fun hu => cl14 p4 hu a5)
    let p6 := fun hu => cl208 p5 hu
    let p7 := fun hu => cl323 hu p1
    let p8 := of_not_ne (fun hu => cl66 hu p6 p7)
    let p9 := fun hu => cl318 p8 hu
    let p10 := fun hu => cl513 hu p6 p9 a4
    let p11 := of_not_ne (fun hu => cl82 a1 p10 hu)
    let p12 := fun hu => cl403 hu a0
    let p13 := of_not_ne (fun hu => cl130 p9 p12 hu)
    cl359 p11 p13
  have cl521 : col 20 = 2 → col 32 ≠ 0 → col 17 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl356 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu a3 p0)
    let p2 := fun hu => cl324 hu p1
    let p3 := fun hu => cl359 a0 hu
    let p4 := of_not_ne (fun hu => cl130 a1 hu p3)
    let p5 := fun hu => cl328 hu p4
    cl70 p2 p5 a2
  have cl522 : col 42 = 1 → col 35 ≠ 0 → col 39 ≠ 2 → col 0 ≠ 2 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl415 hu a0
    let p1 := of_not_ne (fun hu => cl142 a1 p0 hu)
    let p2 := fun hu => cl377 hu p1
    let p3 := fun hu => cl409 hu a0
    let p4 := fun hu => cl506 hu a4
    let p5 := fun hu => cl510 hu p2 p3 a2 a3 p4
    let p6 := of_not_ne (fun hu => cl126 p5 a4 hu)
    let p7 := fun hu => cl335 hu p1
    let p8 := of_not_ne (fun hu => cl519 hu p6 p7 a2 a3 p4)
    let p9 := fun hu => cl234 p8 hu
    let p10 := fun hu => cl446 hu
    let p11 := of_not_ne (fun hu => cl166 p9 hu p10)
    let p12 := fun hu => cl316 hu p11
    let p13 := fun hu => cl314 hu p6
    let p14 := of_not_ne (fun hu => cl62 hu p12 p13)
    let p15 := fun hu => cl255 hu p14
    let p16 := fun hu => cl451 hu
    let p17 := of_not_ne (fun hu => cl34 p15 hu p16)
    let p18 := fun hu => cl175 hu p17
    let p19 := of_not_ne (fun hu => cl2 hu p18 a3)
    let p20 := fun hu => cl177 p19 hu
    let p21 := fun hu => cl515 hu p20
    let p22 := fun hu => cl228 p8 hu
    let p23 := fun hu => cl445 hu
    let p24 := of_not_ne (fun hu => cl146 p22 hu p23)
    let p25 := fun hu => cl283 hu p24
    let p26 := fun hu => cl231 p8 hu
    let p27 := fun hu => cl299 hu p6
    let p28 := fun hu => cl212 hu p6
    let p29 := fun hu => cl520 hu p21 p25 p26 p27 p28
    let p30 := of_not_ne (fun hu => cl158 hu p29 a2)
    let p31 := fun hu => cl402 hu p30
    let p32 := fun hu => cl521 hu p31 p7 p4
    let p33 := of_not_ne (fun hu => cl82 p21 hu p32)
    let p34 := of_not_ne (fun hu => cl513 p33 hu p31 p27)
    let p35 := fun hu => cl208 hu p34
    let p36 := of_not_ne (fun hu => cl14 hu p35 p28)
    let p37 := fun hu => cl204 p36 hu
    let p38 := fun hu => cl322 p34 hu
    let p39 := of_not_ne (fun hu => cl150 p26 p38 hu)
    let p40 := fun hu => cl287 hu p39
    cl46 p37 p25 p40
  have cl523 : col 32 ≠ 0 → col 20 = 1 → col 31 = 2 → col 39 ≠ 2 → col 0 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl299 hu a2
    let p1 := of_not_ne (fun hu => cl513 a1 hu a0 p0)
    let p2 := fun hu => cl208 hu p1
    let p3 := fun hu => cl212 hu a2
    let p4 := of_not_ne (fun hu => cl14 hu p2 p3)
    let p5 := fun hu => cl204 p4 hu
    let p6 := fun hu => cl358 a1 hu
    let p7 := of_not_ne (fun hu => cl130 a0 p6 hu)
    let p8 := fun hu => cl329 hu p7
    let p9 := of_not_ne (fun hu => cl519 hu a2 p8 a3 a4 a5)
    let p10 := fun hu => cl228 p9 hu
    let p11 := fun hu => cl445 hu
    let p12 := of_not_ne (fun hu => cl146 p10 hu p11)
    let p13 := fun hu => cl283 hu p12
    let p14 := fun hu => cl231 p9 hu
    let p15 := fun hu => cl322 p1 hu
    let p16 := of_not_ne (fun hu => cl150 p14 p15 hu)
    let p17 := fun hu => cl287 hu p16
    cl46 p5 p13 p17
  have cl524 : col 20 = 1 → col 31 = 2 → col 33 ≠ 0 → col 39 ≠ 2 → col 0 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl523 hu a0 a1 a3 a4 a5)
    let p1 := fun hu => cl402 p0 hu
    let p2 := of_not_ne (fun hu => cl158 p1 hu a3)
    let p3 := fun hu => cl83 hu a0
    let p4 := fun hu => cl85 a0 hu
    let p5 := fun hu => cl457 p0 hu p4
    let p6 := of_not_ne (fun hu => cl134 a2 p5 hu)
    let p7 := fun hu => cl332 hu p6
    let p8 := of_not_ne (fun hu => cl519 hu a1 p7 a3 a4 a5)
    let p9 := fun hu => cl231 p8 hu
    let p10 := fun hu => cl299 hu a1
    let p11 := fun hu => cl212 hu a1
    let p12 := of_not_ne (fun hu => cl520 p2 p3 hu p9 p10 p11)
    let p13 := fun hu => cl228 p8 hu
    let p14 := fun hu => cl445 hu
    let p15 := of_not_ne (fun hu => cl146 p13 hu p14)
    cl283 p12 p15
  have cl525 : col 32 = 0 → col 31 = 2 → col 35 ≠ 0 → col 39 ≠ 2 → col 0 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl402 a0 hu
    let p1 := of_not_ne (fun hu => cl158 p0 hu a3)
    let p2 := fun hu => cl357 hu a0
    let p3 := fun hu => cl412 hu p1
    let p4 := of_not_ne (fun hu => cl142 a2 p3 hu)
    let p5 := fun hu => cl335 hu p4
    let p6 := of_not_ne (fun hu => cl519 hu a1 p5 a3 a4 a5)
    let p7 := fun hu => cl231 p6 hu
    let p8 := fun hu => cl299 hu a1
    let p9 := fun hu => cl212 hu a1
    let p10 := of_not_ne (fun hu => cl520 p1 p2 hu p7 p8 p9)
    let p11 := fun hu => cl228 p6 hu
    let p12 := fun hu => cl445 hu
    let p13 := of_not_ne (fun hu => cl146 p11 hu p12)
    cl283 p10 p13
  have cl526 : col 17 ≠ 2 → col 32 ≠ 0 → col 20 ≠ 1 → col 31 = 2 → col 39 ≠ 2 → col 0 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl519 hu a3 a0 a4 a5 a6)
    let p1 := fun hu => cl234 p0 hu
    let p2 := fun hu => cl446 hu
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl316 hu p3
    let p5 := fun hu => cl314 hu a3
    let p6 := of_not_ne (fun hu => cl62 hu p4 p5)
    let p7 := fun hu => cl255 hu p6
    let p8 := fun hu => cl521 hu a1 a0 a6
    let p9 := of_not_ne (fun hu => cl82 hu a2 p8)
    let p10 := of_not_ne (fun hu => cl515 p9 hu)
    let p11 := fun hu => cl177 hu p10
    let p12 := of_not_ne (fun hu => cl2 p11 hu a5)
    let p13 := fun hu => cl175 p12 hu
    let p14 := fun hu => cl451 hu
    cl34 p7 p13 p14
  have cl527 : col 35 ≠ 0 → col 39 ≠ 2 → col 0 ≠ 2 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl506 hu a3
    let p1 := fun hu => cl522 hu a0 a1 a2 a3
    let p2 := fun hu => cl492 hu
    let p3 := of_not_ne (fun hu => cl170 hu p1 p2)
    let p4 := fun hu => cl399 hu p3
    let p5 := of_not_ne (fun hu => cl126 p4 a3 hu)
    let p6 := fun hu => cl525 hu p5 a0 a1 a2 p0
    let p7 := fun hu => cl408 hu p3
    let p8 := fun hu => cl524 hu p5 p7 a1 a2 p0
    let p9 := of_not_ne (fun hu => cl526 hu p6 p8 p5 a1 a2 p0)
    let p10 := fun hu => cl326 p9 hu
    let p11 := of_not_ne (fun hu => cl110 hu p0 p10)
    let p12 := fun hu => cl306 hu p11
    let p13 := fun hu => cl332 p9 hu
    let p14 := of_not_ne (fun hu => cl134 p7 hu p13)
    let p15 := fun hu => cl310 hu p14
    let p16 := fun hu => cl440 hu
    cl58 p12 p15 p16
  have cl528 : col 31 = 2 → col 17 ≠ 2 → col 32 ≠ 0 → col 39 ≠ 2 → col 0 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl523 a2 hu a0 a3 a4 a5
    cl526 a1 a2 p0 a0 a3 a4 a5
  have cl529 : col 32 ≠ 0 → col 39 ≠ 2 → col 0 ≠ 2 → col 31 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl527 hu a1 a2 a3)
    let p1 := fun hu => cl411 p0 hu
    let p2 := of_not_ne (fun hu => cl158 p1 hu a1)
    let p3 := fun hu => cl349 hu p2
    let p4 := fun hu => cl403 hu p2
    let p5 := of_not_ne (fun hu => cl130 a0 p4 hu)
    let p6 := fun hu => cl329 hu p5
    let p7 := fun hu => cl506 hu a3
    let p8 := fun hu => cl528 hu p6 a0 a1 a2 p7
    let p9 := of_not_ne (fun hu => cl126 hu a3 p8)
    let p10 := fun hu => cl240 hu p9
    let p11 := fun hu => cl507 hu p3 p10
    let p12 := fun hu => cl359 hu p5
    let p13 := of_not_ne (fun hu => cl508 hu p2 p11 p12 p9)
    let p14 := fun hu => cl396 p9 hu
    let p15 := fun hu => cl414 p0 hu
    let p16 := fun hu => cl492 hu
    let p17 := of_not_ne (fun hu => cl170 p15 hu p16)
    let p18 := fun hu => cl409 hu p17
    cl509 p13 p14 p18
  have cl530 : col 31 = 0 → col 33 ≠ 1 → col 39 = 1 → col 0 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl180 hu a0
    let p1 := of_not_ne (fun hu => cl2 p0 hu a3)
    let p2 := fun hu => cl175 p1 hu
    let p3 := fun hu => cl451 hu
    let p4 := of_not_ne (fun hu => cl34 hu p2 p3)
    let p5 := fun hu => cl261 p4 hu
    let p6 := fun hu => cl396 a0 hu
    let p7 := fun hu => cl509 hu p6 a1
    let p8 := fun hu => cl349 hu a2
    let p9 := fun hu => cl240 hu a0
    let p10 := fun hu => cl507 hu p8 p9
    let p11 := of_not_ne (fun hu => cl508 p7 a2 p10 hu a0)
    let p12 := fun hu => cl356 p11 hu
    cl110 p5 a4 p12
  have cl531 : col 5 = 0 → col 13 ≠ 2 → col 3 ≠ 2 → col 20 ≠ 0 → col 39 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl231 a0 hu
    let p1 := of_not_ne (fun hu => cl520 a4 a3 hu p0 a1 a2)
    let p2 := fun hu => cl228 a0 hu
    let p3 := fun hu => cl445 hu
    let p4 := of_not_ne (fun hu => cl146 p2 hu p3)
    cl283 p1 p4
  have cl532 : col 39 ≠ 2 → col 0 ≠ 2 → col 31 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl506 hu a2
    let p1 := of_not_ne (fun hu => cl527 hu a0 a1 a2)
    let p2 := fun hu => cl414 p1 hu
    let p3 := fun hu => cl492 hu
    let p4 := of_not_ne (fun hu => cl170 p2 hu p3)
    let p5 := fun hu => cl409 hu p4
    let p6 := of_not_ne (fun hu => cl529 hu a0 a1 a2)
    let p7 := fun hu => cl402 p6 hu
    let p8 := of_not_ne (fun hu => cl158 p7 hu a0)
    let p9 := fun hu => cl530 hu p5 p8 a1 p0
    let p10 := of_not_ne (fun hu => cl126 p9 a2 hu)
    let p11 := fun hu => cl299 hu p10
    let p12 := fun hu => cl212 hu p10
    let p13 := fun hu => cl357 hu p6
    let p14 := fun hu => cl531 hu p11 p12 p13 p8
    let p15 := of_not_ne (fun hu => cl519 p14 p10 hu a0 a1 p0)
    let p16 := fun hu => cl326 p15 hu
    let p17 := of_not_ne (fun hu => cl110 hu p0 p16)
    let p18 := fun hu => cl261 hu p17
    let p19 := fun hu => cl349 hu p8
    let p20 := fun hu => cl242 hu p10
    let p21 := fun hu => cl517 hu p19 p14 p20
    let p22 := fun hu => cl446 hu
    let p23 := of_not_ne (fun hu => cl166 hu p21 p22)
    let p24 := fun hu => cl315 hu p23
    let p25 := fun hu => cl314 hu p10
    let p26 := of_not_ne (fun hu => cl62 p24 hu p25)
    let p27 := fun hu => cl256 hu p26
    let p28 := fun hu => cl451 hu
    cl34 p18 p27 p28
  have cl533 : col 17 = 2 → col 5 ≠ 0 → col 31 = 2 → col 35 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl326 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu a4 p0)
    let p2 := fun hu => cl306 hu p1
    let p3 := fun hu => cl440 hu
    let p4 := of_not_ne (fun hu => cl58 p2 hu p3)
    let p5 := fun hu => cl310 p4 hu
    let p6 := fun hu => cl332 a0 hu
    let p7 := of_not_ne (fun hu => cl134 hu p5 p6)
    let p8 := fun hu => cl408 p7 hu
    let p9 := fun hu => cl401 a2 hu
    let p10 := of_not_ne (fun hu => cl170 p8 hu p9)
    let p11 := fun hu => cl415 hu p10
    let p12 := of_not_ne (fun hu => cl142 hu p11 a3)
    let p13 := fun hu => cl375 hu p12
    let p14 := fun hu => cl261 hu p1
    let p15 := fun hu => cl451 hu
    let p16 := of_not_ne (fun hu => cl34 p14 hu p15)
    let p17 := fun hu => cl256 p16 hu
    let p18 := fun hu => cl314 hu a2
    let p19 := of_not_ne (fun hu => cl62 hu p17 p18)
    let p20 := fun hu => cl315 p19 hu
    let p21 := fun hu => cl446 hu
    let p22 := of_not_ne (fun hu => cl166 p20 hu p21)
    let p23 := fun hu => cl242 hu a2
    let p24 := of_not_ne (fun hu => cl517 p22 hu a1 p23)
    let p25 := fun hu => cl346 p24 hu
    let p26 := fun hu => cl374 hu a2
    cl94 p13 p25 p26
  have cl534 : col 32 = 0 → col 5 ≠ 0 → col 31 = 2 → col 35 ≠ 2 → col 0 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl357 hu a0
    let p1 := fun hu => cl327 hu a0
    let p2 := fun hu => cl533 hu a1 a2 a3 a5
    let p3 := of_not_ne (fun hu => cl70 p1 hu p2)
    let p4 := fun hu => cl334 p3 hu
    let p5 := of_not_ne (fun hu => cl142 hu p4 a3)
    let p6 := fun hu => cl375 hu p5
    let p7 := fun hu => cl374 hu a2
    let p8 := of_not_ne (fun hu => cl94 p6 hu p7)
    let p9 := fun hu => cl346 hu p8
    let p10 := fun hu => cl242 hu a2
    let p11 := fun hu => cl517 hu p9 a1 p10
    let p12 := fun hu => cl446 hu
    let p13 := of_not_ne (fun hu => cl166 hu p11 p12)
    let p14 := fun hu => cl315 hu p13
    let p15 := fun hu => cl314 hu a2
    let p16 := of_not_ne (fun hu => cl62 p14 hu p15)
    let p17 := fun hu => cl256 hu p16
    let p18 := fun hu => cl451 hu
    let p19 := of_not_ne (fun hu => cl34 hu p17 p18)
    let p20 := fun hu => cl261 p19 hu
    let p21 := of_not_ne (fun hu => cl110 p20 a5 hu)
    let p22 := fun hu => cl356 hu p21
    let p23 := of_not_ne (fun hu => cl82 p0 hu p22)
    let p24 := fun hu => cl361 p23 hu
    let p25 := fun hu => cl174 hu p19
    let p26 := of_not_ne (fun hu => cl2 p25 hu a4)
    let p27 := fun hu => cl178 p26 hu
    let p28 := fun hu => cl511 hu p23
    let p29 := of_not_ne (fun hu => cl102 hu p27 p28)
    let p30 := fun hu => cl219 hu p29
    let p31 := fun hu => cl217 hu p23
    let p32 := of_not_ne (fun hu => cl18 p30 p31 hu)
    let p33 := fun hu => cl224 p32 hu
    let p34 := of_not_ne (fun hu => cl154 hu p24 p33)
    let p35 := fun hu => cl270 hu p34
    let p36 := fun hu => cl288 hu p29
    let p37 := fun hu => cl215 p32 hu
    let p38 := of_not_ne (fun hu => cl50 p36 hu p37)
    let p39 := fun hu => cl265 hu p38
    let p40 := fun hu => cl378 hu p29
    let p41 := fun hu => cl352 p23 hu
    let p42 := of_not_ne (fun hu => cl98 p40 p41 hu)
    let p43 := fun hu => cl269 hu p42
    cl38 p35 p39 p43
  have cl535 : col 5 ≠ 0 → col 31 = 2 → col 39 = 2 → col 0 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl413 hu a2
    let p1 := fun hu => cl534 hu a0 a1 p0 a3 a4
    let p2 := fun hu => cl404 hu a2
    let p3 := of_not_ne (fun hu => cl130 p1 hu p2)
    let p4 := fun hu => cl358 hu p3
    let p5 := fun hu => cl533 hu a0 a1 p0 a4
    let p6 := fun hu => cl521 hu p1 p5 a4
    let p7 := of_not_ne (fun hu => cl82 hu p4 p6)
    let p8 := of_not_ne (fun hu => cl515 p7 hu)
    let p9 := fun hu => cl177 hu p8
    let p10 := of_not_ne (fun hu => cl2 p9 hu a3)
    let p11 := fun hu => cl175 p10 hu
    let p12 := fun hu => cl451 hu
    let p13 := of_not_ne (fun hu => cl34 hu p11 p12)
    let p14 := fun hu => cl255 p13 hu
    let p15 := fun hu => cl374 hu a1
    let p16 := fun hu => cl328 hu p3
    let p17 := of_not_ne (fun hu => cl70 hu p16 p5)
    let p18 := fun hu => cl333 p17 hu
    let p19 := of_not_ne (fun hu => cl495 a2 p15 p18 hu)
    let p20 := fun hu => cl238 hu p19
    let p21 := fun hu => cl242 hu a1
    let p22 := of_not_ne (fun hu => cl26 hu p20 p21)
    let p23 := fun hu => cl243 p22 hu
    let p24 := fun hu => cl446 hu
    let p25 := of_not_ne (fun hu => cl166 p23 hu p24)
    let p26 := fun hu => cl316 hu p25
    let p27 := fun hu => cl314 hu a1
    cl62 p14 p26 p27
  have cl536 : col 17 ≠ 2 → col 20 ≠ 0 → col 17 ≠ 1 → col 16 ≠ 1 → col 13 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl70 hu a2 a0)
    let p1 := fun hu => cl327 p0 hu
    let p2 := fun hu => cl513 hu a3 p1 a4
    let p3 := fun hu => cl521 hu p1 a0 a5
    cl82 a1 p2 p3
  have cl537 : col 31 = 2 → col 39 = 2 → col 0 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl535 hu a0 a1 a2 a3)
    let p1 := fun hu => cl234 p0 hu
    let p2 := fun hu => cl446 hu
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl316 hu p3
    let p5 := fun hu => cl314 hu a0
    let p6 := of_not_ne (fun hu => cl62 hu p4 p5)
    let p7 := fun hu => cl255 hu p6
    let p8 := fun hu => cl451 hu
    let p9 := of_not_ne (fun hu => cl34 p7 hu p8)
    let p10 := fun hu => cl175 hu p9
    let p11 := of_not_ne (fun hu => cl2 hu p10 a2)
    let p12 := fun hu => cl177 p11 hu
    let p13 := fun hu => cl515 hu p12
    let p14 := fun hu => cl225 p0 hu
    let p15 := fun hu => cl350 hu a1
    let p16 := of_not_ne (fun hu => cl78 p14 hu p15)
    let p17 := fun hu => cl346 p16 hu
    let p18 := fun hu => cl374 hu a0
    let p19 := of_not_ne (fun hu => cl94 hu p17 p18)
    let p20 := fun hu => cl375 p19 hu
    let p21 := fun hu => cl413 hu a1
    let p22 := of_not_ne (fun hu => cl142 p20 hu p21)
    let p23 := fun hu => cl334 hu p22
    let p24 := fun hu => cl231 p0 hu
    let p25 := fun hu => cl419 hu a1
    let p26 := of_not_ne (fun hu => cl150 p24 hu p25)
    let p27 := fun hu => cl322 hu p26
    let p28 := fun hu => cl299 hu a0
    let p29 := of_not_ne (fun hu => cl536 hu p13 p23 p27 p28 a3)
    let p30 := fun hu => cl326 p29 hu
    let p31 := of_not_ne (fun hu => cl110 hu a3 p30)
    let p32 := fun hu => cl306 hu p31
    let p33 := fun hu => cl415 p22 hu
    let p34 := fun hu => cl401 a0 hu
    let p35 := of_not_ne (fun hu => cl170 hu p33 p34)
    let p36 := fun hu => cl408 hu p35
    let p37 := fun hu => cl332 p29 hu
    let p38 := of_not_ne (fun hu => cl134 p36 hu p37)
    let p39 := fun hu => cl310 hu p38
    let p40 := fun hu => cl440 hu
    cl58 p32 p39 p40
  have cl538 : col 0 ≠ 2 → col 31 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl532 hu a0 a1)
    let p1 := fun hu => cl506 hu a1
    let p2 := fun hu => cl537 hu p0 a0 p1
    let p3 := of_not_ne (fun hu => cl126 hu a1 p2)
    let p4 := fun hu => cl297 hu p3
    let p5 := fun hu => cl399 p3 hu
    let p6 := fun hu => cl492 hu
    let p7 := of_not_ne (fun hu => cl170 p5 hu p6)
    let p8 := fun hu => cl415 hu p7
    let p9 := fun hu => cl413 hu p0
    let p10 := of_not_ne (fun hu => cl142 hu p8 p9)
    let p11 := fun hu => cl333 hu p10
    let p12 := fun hu => cl180 hu p3
    let p13 := of_not_ne (fun hu => cl2 p12 hu a0)
    let p14 := fun hu => cl175 p13 hu
    let p15 := fun hu => cl451 hu
    let p16 := of_not_ne (fun hu => cl34 hu p14 p15)
    let p17 := fun hu => cl261 p16 hu
    let p18 := of_not_ne (fun hu => cl110 p17 p1 hu)
    let p19 := fun hu => cl356 hu p18
    let p20 := fun hu => cl459 hu p1 p11 p19
    let p21 := fun hu => cl404 hu p0
    let p22 := of_not_ne (fun hu => cl130 hu p20 p21)
    let p23 := fun hu => cl357 hu p22
    let p24 := of_not_ne (fun hu => cl82 p23 hu p19)
    let p25 := fun hu => cl295 hu p24
    let p26 := fun hu => cl318 hu p22
    let p27 := fun hu => cl396 p3 hu
    let p28 := fun hu => cl409 hu p7
    let p29 := fun hu => cl509 hu p27 p28
    let p30 := fun hu => cl474 hu p20 p29 p3 p19
    let p31 := fun hu => cl419 hu p0
    let p32 := of_not_ne (fun hu => cl150 p30 hu p31)
    let p33 := fun hu => cl322 hu p32
    let p34 := of_not_ne (fun hu => cl66 p26 p33 hu)
    let p35 := fun hu => cl293 hu p34
    cl54 p4 p25 p35
  have cl539 : col 37 = 1 → col 20 = 1 → col 31 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl322 hu a0
    let p1 := fun hu => cl297 hu a2
    let p2 := fun hu => cl295 hu a1
    let p3 := of_not_ne (fun hu => cl54 p1 p2 hu)
    let p4 := fun hu => cl293 p3 hu
    let p5 := of_not_ne (fun hu => cl66 hu p0 p4)
    let p6 := fun hu => cl358 a1 hu
    let p7 := fun hu => cl232 hu a0
    let p8 := fun hu => cl502 a2 hu p7
    let p9 := fun hu => cl418 a0 hu
    let p10 := of_not_ne (fun hu => cl158 p8 p9 hu)
    let p11 := fun hu => cl404 hu p10
    let p12 := of_not_ne (fun hu => cl130 hu p6 p11)
    cl318 p5 p12
  have cl540 : col 36 = 0 → col 11 ≠ 2 → col 31 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl342 hu a0
    let p1 := fun hu => cl396 a2 hu
    let p2 := fun hu => cl399 a2 hu
    let p3 := fun hu => cl492 hu
    let p4 := of_not_ne (fun hu => cl170 p2 hu p3)
    let p5 := fun hu => cl409 hu p4
    let p6 := fun hu => cl509 hu p1 p5
    let p7 := of_not_ne (fun hu => cl74 p0 p6 hu)
    let p8 := fun hu => cl390 hu a2
    let p9 := fun hu => cl282 hu a0
    let p10 := of_not_ne (fun hu => cl46 p9 hu a1)
    let p11 := fun hu => cl280 p10 hu
    let p12 := of_not_ne (fun hu => cl114 p8 p11 hu)
    cl338 p7 p12
  have cl541 : col 37 = 2 → col 31 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl287 hu a0
    let p1 := fun hu => cl540 hu p0 a1
    let p2 := fun hu => cl445 hu
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl229 hu p3
    let p5 := fun hu => cl233 hu a0
    let p6 := of_not_ne (fun hu => cl22 hu p4 p5)
    let p7 := fun hu => cl502 a1 hu p4
    let p8 := fun hu => cl419 a0 hu
    let p9 := of_not_ne (fun hu => cl158 p7 hu p8)
    let p10 := fun hu => cl349 hu p9
    let p11 := fun hu => cl240 hu a1
    cl507 p6 p10 p11
  have cl542 : col 37 = 1 → col 39 ≠ 0 → col 31 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl538 hu a2)
    let p1 := fun hu => cl182 p0 hu
    let p2 := of_not_ne (fun hu => cl126 hu a2 p1)
    let p3 := fun hu => cl539 a0 hu p2
    let p4 := fun hu => cl179 p0 hu
    let p5 := fun hu => cl464 p4 hu
    let p6 := of_not_ne (fun hu => cl82 hu p3 p5)
    let p7 := fun hu => cl357 p6 hu
    let p8 := fun hu => cl418 a0 hu
    let p9 := of_not_ne (fun hu => cl158 a1 p8 hu)
    let p10 := fun hu => cl404 hu p9
    let p11 := of_not_ne (fun hu => cl130 p7 hu p10)
    let p12 := fun hu => cl506 hu a2
    let p13 := fun hu => cl399 p2 hu
    let p14 := fun hu => cl492 hu
    let p15 := of_not_ne (fun hu => cl170 p13 hu p14)
    let p16 := fun hu => cl415 hu p15
    let p17 := fun hu => cl413 hu p9
    let p18 := of_not_ne (fun hu => cl142 hu p16 p17)
    let p19 := fun hu => cl333 hu p18
    cl459 p11 p12 p19 p5
  have cl543 : col 39 ≠ 0 → col 31 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl542 hu a0 a1
    let p1 := of_not_ne (fun hu => cl538 hu a1)
    let p2 := fun hu => cl182 p1 hu
    let p3 := of_not_ne (fun hu => cl126 hu a1 p2)
    let p4 := fun hu => cl541 hu p3
    let p5 := of_not_ne (fun hu => cl150 hu p0 p4)
    let p6 := fun hu => cl396 p3 hu
    let p7 := fun hu => cl399 p3 hu
    let p8 := fun hu => cl492 hu
    let p9 := of_not_ne (fun hu => cl170 p7 hu p8)
    let p10 := fun hu => cl409 hu p9
    let p11 := fun hu => cl509 hu p6 p10
    let p12 := fun hu => cl179 p1 hu
    let p13 := fun hu => cl464 p12 hu
    let p14 := of_not_ne (fun hu => cl474 p5 hu p11 p3 p13)
    let p15 := fun hu => cl506 hu a1
    let p16 := of_not_ne (fun hu => cl459 p14 p15 hu p13)
    let p17 := fun hu => cl415 hu p9
    let p18 := fun hu => cl231 hu p5
    let p19 := fun hu => cl508 p11 hu p18 p13 p3
    let p20 := of_not_ne (fun hu => cl158 a0 p19 hu)
    let p21 := fun hu => cl413 hu p20
    let p22 := of_not_ne (fun hu => cl142 hu p17 p21)
    cl333 p16 p22
  have cl544 : col 31 ≠ 2 → col 31 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl126 hu a1 a0)
    let p1 := of_not_ne (fun hu => cl543 hu a1)
    let p2 := of_not_ne (fun hu => cl502 p0 p1 hu)
    let p3 := fun hu => cl417 hu p1
    let p4 := fun hu => cl541 hu p0
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    cl232 p2 p5
  have cl545 : col 31 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl538 hu a0)
    let p1 := of_not_ne (fun hu => cl544 hu a0)
    cl182 p0 p1
  have cl548 : col 0 = 1 → False := fun a0 =>
    let p0 := fun hu => cl5 a0 hu
    let p1 := fun hu => cl181 a0 hu
    cl538 p0 p1
  have cl549 : col 3 = 1 → False := fun a0 =>
    let p0 := fun hu => cl211 a0 hu
    cl545 p0
  have cl550 : col 6 = 1 → False := fun a0 =>
    let p0 := fun hu => cl241 a0 hu
    cl545 p0
  have cl551 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl298 a0 hu
    cl545 p0
  have cl553 : col 23 = 1 → False := fun a0 =>
    let p0 := fun hu => cl373 a0 hu
    cl545 p0
  have cl554 : col 28 = 1 → False := fun a0 =>
    let p0 := fun hu => cl391 a0 hu
    cl545 p0
  have cl555 : col 34 = 1 → False := fun a0 =>
    let p0 := fun hu => cl397 hu a0
    cl545 p0
  have cl556 : col 42 = 1 → False := fun a0 =>
    let p0 := fun hu => cl400 hu a0
    cl545 p0
  have cl557 : col 42 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl556 hu
    let p1 := fun hu => cl492 hu
    cl170 a0 p0 p1
  have cl558 : col 33 = 0 → False := fun a0 =>
    let p0 := fun hu => cl408 a0 hu
    cl557 p0
  have cl559 : col 35 = 0 → False := fun a0 =>
    let p0 := fun hu => cl414 a0 hu
    cl557 p0
  have cl560 : col 18 = 0 → False := fun a0 =>
    let p0 := fun hu => cl558 hu
    let p1 := fun hu => cl300 hu a0
    let p2 := fun hu => cl440 hu
    let p3 := of_not_ne (fun hu => cl58 p1 hu p2)
    let p4 := fun hu => cl310 p3 hu
    let p5 := fun hu => cl339 a0 hu
    let p6 := fun hu => cl555 hu
    let p7 := of_not_ne (fun hu => cl138 p5 p6 hu)
    let p8 := fun hu => cl407 hu p7
    cl134 p0 p4 p8
  have cl561 : col 11 = 0 → False := fun a0 =>
    let p0 := fun hu => cl560 hu
    let p1 := fun hu => cl282 a0 hu
    let p2 := fun hu => cl445 hu
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl343 hu p3
    let p5 := fun hu => cl279 a0 hu
    let p6 := fun hu => cl554 hu
    let p7 := of_not_ne (fun hu => cl114 p5 p6 hu)
    let p8 := fun hu => cl338 hu p7
    cl74 p0 p4 p8
  have cl562 : col 32 ≠ 0 → col 37 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl548 hu
    let p1 := fun hu => cl551 hu
    let p2 := fun hu => cl549 hu
    let p3 := fun hu => cl561 hu
    let p4 := fun hu => cl286 hu a1
    let p5 := of_not_ne (fun hu => cl46 p3 p4 hu)
    let p6 := fun hu => cl206 hu p5
    let p7 := of_not_ne (fun hu => cl14 hu p2 p6)
    let p8 := fun hu => cl207 p7 hu
    let p9 := fun hu => cl322 hu a1
    let p10 := of_not_ne (fun hu => cl66 p8 p9 hu)
    let p11 := fun hu => cl293 hu p10
    let p12 := of_not_ne (fun hu => cl54 hu p1 p11)
    let p13 := fun hu => cl294 p12 hu
    let p14 := fun hu => cl513 hu p9 a0 p11
    let p15 := of_not_ne (fun hu => cl82 p13 p14 hu)
    let p16 := of_not_ne (fun hu => cl464 hu p15)
    let p17 := fun hu => cl179 hu p16
    let p18 := of_not_ne (fun hu => cl2 hu p0 p17)
    let p19 := fun hu => cl174 p18 hu
    let p20 := fun hu => cl451 hu
    let p21 := of_not_ne (fun hu => cl34 p19 hu p20)
    let p22 := fun hu => cl262 p21 hu
    let p23 := fun hu => cl356 p15 hu
    let p24 := of_not_ne (fun hu => cl110 hu p22 p23)
    let p25 := fun hu => cl306 hu p24
    let p26 := fun hu => cl440 hu
    let p27 := of_not_ne (fun hu => cl58 p25 hu p26)
    let p28 := fun hu => cl558 hu
    let p29 := of_not_ne (fun hu => cl521 p15 a0 hu p22)
    let p30 := fun hu => cl332 p29 hu
    let p31 := of_not_ne (fun hu => cl134 p28 hu p30)
    cl310 p27 p31
  have cl563 : col 37 = 1 → False := fun a0 =>
    let p0 := fun hu => cl548 hu
    let p1 := of_not_ne (fun hu => cl562 hu a0)
    let p2 := fun hu => cl558 hu
    let p3 := fun hu => cl327 hu p1
    let p4 := fun hu => cl559 hu
    let p5 := fun hu => cl402 p1 hu
    let p6 := fun hu => cl418 a0 hu
    let p7 := of_not_ne (fun hu => cl158 p5 p6 hu)
    let p8 := fun hu => cl413 hu p7
    let p9 := of_not_ne (fun hu => cl142 p4 hu p8)
    let p10 := fun hu => cl334 hu p9
    let p11 := of_not_ne (fun hu => cl70 p3 p10 hu)
    let p12 := fun hu => cl332 p11 hu
    let p13 := of_not_ne (fun hu => cl134 p2 hu p12)
    let p14 := of_not_ne (fun hu => cl457 p1 p13 hu)
    let p15 := of_not_ne (fun hu => cl464 hu p14)
    let p16 := fun hu => cl179 hu p15
    let p17 := of_not_ne (fun hu => cl2 hu p0 p16)
    let p18 := fun hu => cl174 p17 hu
    let p19 := fun hu => cl310 hu p13
    let p20 := fun hu => cl440 hu
    let p21 := of_not_ne (fun hu => cl58 hu p19 p20)
    let p22 := fun hu => cl306 p21 hu
    let p23 := fun hu => cl326 p11 hu
    let p24 := of_not_ne (fun hu => cl110 p22 hu p23)
    let p25 := fun hu => cl262 hu p24
    let p26 := fun hu => cl451 hu
    cl34 p18 p25 p26
  have cl564 : col 35 = 2 → col 37 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl550 hu
    let p1 := fun hu => cl553 hu
    let p2 := fun hu => cl377 hu a0
    let p3 := of_not_ne (fun hu => cl94 hu p1 p2)
    let p4 := fun hu => cl345 hu p3
    let p5 := fun hu => cl417 a1 hu
    let p6 := fun hu => cl413 a0 hu
    let p7 := of_not_ne (fun hu => cl158 p5 hu p6)
    let p8 := fun hu => cl349 hu p7
    let p9 := of_not_ne (fun hu => cl78 p4 p8 hu)
    let p10 := fun hu => cl239 hu p9
    let p11 := of_not_ne (fun hu => cl26 hu p0 p10)
    let p12 := fun hu => cl231 hu a1
    let p13 := fun hu => cl517 hu p8 p12 p10
    let p14 := fun hu => cl446 hu
    let p15 := of_not_ne (fun hu => cl166 hu p13 p14)
    cl243 p11 p15
  have cl565 : col 27 = 0 → col 17 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl558 hu
    let p1 := fun hu => cl306 hu a0
    let p2 := fun hu => cl440 hu
    let p3 := of_not_ne (fun hu => cl58 p1 hu p2)
    let p4 := fun hu => cl310 p3 hu
    let p5 := fun hu => cl324 hu a0
    let p6 := of_not_ne (fun hu => cl70 p5 a1 hu)
    let p7 := fun hu => cl332 p6 hu
    cl134 p0 p4 p7
  have cl566 : col 27 = 2 → col 37 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl559 hu
    let p1 := fun hu => cl564 hu a1
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl334 hu p2
    let p4 := fun hu => cl326 hu a0
    let p5 := of_not_ne (fun hu => cl70 hu p3 p4)
    let p6 := fun hu => cl327 p5 hu
    let p7 := fun hu => cl417 a1 hu
    let p8 := fun hu => cl412 p2 hu
    let p9 := of_not_ne (fun hu => cl158 p7 p8 hu)
    let p10 := fun hu => cl404 hu p9
    let p11 := of_not_ne (fun hu => cl130 p6 hu p10)
    let p12 := fun hu => cl358 hu p11
    let p13 := fun hu => cl356 hu a0
    let p14 := of_not_ne (fun hu => cl82 hu p12 p13)
    let p15 := fun hu => cl294 hu p14
    let p16 := fun hu => cl551 hu
    let p17 := fun hu => cl321 hu a1
    let p18 := fun hu => cl319 hu p11
    let p19 := of_not_ne (fun hu => cl66 p17 p18 hu)
    let p20 := fun hu => cl293 hu p19
    cl54 p15 p16 p20
  have cl567 : col 37 = 0 → False := fun a0 =>
    let p0 := fun hu => cl321 hu a0
    let p1 := fun hu => cl559 hu
    let p2 := fun hu => cl564 hu a0
    let p3 := of_not_ne (fun hu => cl142 p1 hu p2)
    let p4 := fun hu => cl334 hu p3
    let p5 := fun hu => cl565 hu p4
    let p6 := fun hu => cl566 hu a0
    let p7 := of_not_ne (fun hu => cl110 p5 hu p6)
    let p8 := fun hu => cl355 hu p7
    let p9 := fun hu => cl262 hu p7
    let p10 := fun hu => cl451 hu
    let p11 := of_not_ne (fun hu => cl34 hu p9 p10)
    let p12 := fun hu => cl174 hu p11
    let p13 := fun hu => cl548 hu
    let p14 := of_not_ne (fun hu => cl2 p12 p13 hu)
    let p15 := fun hu => cl179 p14 hu
    let p16 := fun hu => cl464 p15 hu
    let p17 := of_not_ne (fun hu => cl82 hu p8 p16)
    let p18 := fun hu => cl357 p17 hu
    let p19 := fun hu => cl417 a0 hu
    let p20 := fun hu => cl412 p3 hu
    let p21 := of_not_ne (fun hu => cl158 p19 p20 hu)
    let p22 := fun hu => cl404 hu p21
    let p23 := of_not_ne (fun hu => cl130 p18 hu p22)
    let p24 := fun hu => cl319 hu p23
    let p25 := fun hu => cl294 hu p17
    let p26 := fun hu => cl551 hu
    let p27 := of_not_ne (fun hu => cl54 p25 p26 hu)
    let p28 := fun hu => cl293 p27 hu
    cl66 p0 p24 p28
  have cl568 : col 37 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl567 hu
    let p1 := fun hu => cl563 hu
    cl150 p0 p1 a0
  have cl569 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl233 a0 hu
    cl568 p0
  have cl570 : col 11 = 2 → False := fun a0 =>
    let p0 := fun hu => cl287 a0 hu
    cl568 p0
  have cl572 : col 39 = 2 → False := fun a0 =>
    let p0 := fun hu => cl419 hu a0
    cl568 p0
  have cl573 : col 11 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl561 hu
    let p1 := fun hu => cl570 hu
    cl46 p0 a0 p1
  have cl574 : col 36 = 1 → False := fun a0 =>
    let p0 := fun hu => cl283 hu a0
    cl573 p0
  have cl575 : col 36 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl574 hu
    let p1 := fun hu => cl445 hu
    cl146 a0 p0 p1
  have cl576 : col 5 = 0 → False := fun a0 =>
    let p0 := fun hu => cl228 a0 hu
    cl575 p0
  have cl577 : col 5 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl576 hu
    let p1 := fun hu => cl569 hu
    cl22 p0 a0 p1
  have cl578 : col 19 = 1 → False := fun a0 =>
    let p0 := fun hu => cl226 hu a0
    cl577 p0
  have cl579 : col 41 = 1 → False := fun a0 =>
    let p0 := fun hu => cl235 hu a0
    cl577 p0
  have cl580 : col 41 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl579 hu
    let p1 := fun hu => cl446 hu
    cl166 a0 p0 p1
  have cl581 : col 6 = 0 → False := fun a0 =>
    let p0 := fun hu => cl243 a0 hu
    cl580 p0
  have cl583 : col 6 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl581 hu
    let p1 := fun hu => cl550 hu
    cl26 p0 p1 a0
  have cl585 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl239 hu a0
    cl583 p0
  have cl586 : col 19 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl578 hu
    let p1 := fun hu => cl585 hu
    cl78 a0 p0 p1
  have cl587 : col 23 = 0 → False := fun a0 =>
    let p0 := fun hu => cl345 hu a0
    cl586 p0
  have cl588 : col 39 = 0 → False := fun a0 =>
    let p0 := fun hu => cl348 hu a0
    cl586 p0
  have cl589 : col 23 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl587 hu
    let p1 := fun hu => cl553 hu
    cl94 p0 p1 a0
  have cl590 : col 39 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl588 hu
    let p1 := fun hu => cl572 hu
    cl158 p0 a0 p1
  have cl591 : col 35 = 2 → False := fun a0 =>
    let p0 := fun hu => cl377 hu a0
    cl589 p0
  have cl593 : col 35 = 1 → False := fun a0 =>
    let p0 := fun hu => cl412 a0 hu
    cl590 p0
  have cl594 : False := 
    let p0 := fun hu => cl559 hu
    let p1 := fun hu => cl593 hu
    let p2 := fun hu => cl591 hu
    cl142 p0 p1 p2
  exact cl594
