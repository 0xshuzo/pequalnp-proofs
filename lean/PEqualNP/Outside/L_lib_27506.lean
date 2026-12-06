import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27506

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

end PEqualNP.Outside.L_lib_27506

open PEqualNP.Outside.L_lib_27506 in
theorem PEqualNP.Outside.L_lib_27506 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 15), (0, 21), (0, 22), (0, 29), (1, 4), (1, 14), (1, 33), (2, 5), (2, 9), (2, 25), (3, 13), (3, 18), (3, 19), (4, 11), (4, 28), (4, 41), (5, 7), (5, 12), (5, 16), (5, 20), (5, 21), (5, 22), (5, 23), (5, 34), (5, 36), (5, 37), (5, 38), (5, 40), (6, 10), (6, 16), (6, 30), (6, 37), (7, 8), (7, 35), (8, 9), (8, 36), (8, 39), (9, 26), (9, 40), (10, 23), (10, 25), (10, 34), (11, 13), (11, 17), (11, 31), (12, 15), (12, 39), (13, 29), (13, 41), (14, 19), (14, 24), (14, 27), (14, 28), (15, 20), (15, 35), (16, 25), (17, 18), (17, 29), (17, 33), (18, 31), (18, 41), (19, 31), (20, 24), (21, 35), (22, 32), (23, 30), (24, 32), (24, 38), (25, 26), (26, 34), (26, 36), (27, 29), (27, 33), (28, 31), (30, 32), (30, 38), (32, 37), (33, 41), (35, 39), (39, 40)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 2) (col0 5) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 15), (0, 21), (0, 22), (0, 29), (1, 4), (1, 14), (1, 33), (2, 5), (2, 9), (2, 25), (3, 13), (3, 18), (3, 19), (4, 11), (4, 28), (4, 41), (5, 7), (5, 12), (5, 16), (5, 20), (5, 21), (5, 22), (5, 23), (5, 34), (5, 36), (5, 37), (5, 38), (5, 40), (6, 10), (6, 16), (6, 30), (6, 37), (7, 8), (7, 35), (8, 9), (8, 36), (8, 39), (9, 26), (9, 40), (10, 23), (10, 25), (10, 34), (11, 13), (11, 17), (11, 31), (12, 15), (12, 39), (13, 29), (13, 41), (14, 19), (14, 24), (14, 27), (14, 28), (15, 20), (15, 35), (16, 25), (17, 18), (17, 29), (17, 33), (18, 31), (18, 41), (19, 31), (20, 24), (21, 35), (22, 32), (23, 30), (24, 32), (24, 38), (25, 26), (26, 34), (26, 36), (27, 29), (27, 33), (28, 31), (30, 32), (30, 38), (32, 37), (33, 41), (35, 39), (39, 40)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 2) (col0 5) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 2 = 0 := perm_left (col0 2) (col0 5)
  have cv0 : col 5 = 1 := perm_right (col0 2) (col0 5) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨e7, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e80 := (peel h).1
  have cl0 : col 2 ≠ 0 → False := fun h => h cu0
  have cl1 : col 5 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl48 : col 11 = 0 → col 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl59 : col 14 = 0 → col 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl61 : col 14 = 1 → col 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl71 : col 17 = 0 → col 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl72 : col 17 = 0 → col 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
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
  have cl120 : col 29 = 0 → col 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl124 : col 30 = 0 → col 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl143 : col 35 = 0 → col 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 0 = 0 → col 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl171 : col 0 = 1 → col 3 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl172 : col 0 = 2 → col 3 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl173 : col 0 = 0 → col 15 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl174 : col 0 = 1 → col 15 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl175 : col 0 = 2 → col 15 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl176 : col 0 = 0 → col 21 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl178 : col 0 = 2 → col 21 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl179 : col 0 = 0 → col 22 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl181 : col 0 = 2 → col 22 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl182 : col 0 = 0 → col 29 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl183 : col 0 = 1 → col 29 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl184 : col 0 = 2 → col 29 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl185 : col 1 = 0 → col 4 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl186 : col 1 = 1 → col 4 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl187 : col 1 = 2 → col 4 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl188 : col 1 = 0 → col 14 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl189 : col 1 = 1 → col 14 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl190 : col 1 = 2 → col 14 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl191 : col 1 = 0 → col 33 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl192 : col 1 = 1 → col 33 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl193 : col 1 = 2 → col 33 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl197 : col 2 = 0 → col 9 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl200 : col 2 = 0 → col 25 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl203 : col 3 = 0 → col 13 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl204 : col 3 = 1 → col 13 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl205 : col 3 = 2 → col 13 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl206 : col 3 = 0 → col 18 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl207 : col 3 = 1 → col 18 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl208 : col 3 = 2 → col 18 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl209 : col 3 = 0 → col 19 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl210 : col 3 = 1 → col 19 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl211 : col 3 = 2 → col 19 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl212 : col 4 = 0 → col 11 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl213 : col 4 = 1 → col 11 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl214 : col 4 = 2 → col 11 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl215 : col 4 = 0 → col 28 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl216 : col 4 = 1 → col 28 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl217 : col 4 = 2 → col 28 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl218 : col 4 = 0 → col 41 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl219 : col 4 = 1 → col 41 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl220 : col 4 = 2 → col 41 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl222 : col 5 = 1 → col 7 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl225 : col 5 = 1 → col 12 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl228 : col 5 = 1 → col 16 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl231 : col 5 = 1 → col 20 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl234 : col 5 = 1 → col 21 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl237 : col 5 = 1 → col 22 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl240 : col 5 = 1 → col 23 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl243 : col 5 = 1 → col 34 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl246 : col 5 = 1 → col 36 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl249 : col 5 = 1 → col 37 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl252 : col 5 = 1 → col 38 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl255 : col 5 = 1 → col 40 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl257 : col 6 = 0 → col 10 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl258 : col 6 = 1 → col 10 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl259 : col 6 = 2 → col 10 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl260 : col 6 = 0 → col 16 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl263 : col 6 = 0 → col 30 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl264 : col 6 = 1 → col 30 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl265 : col 6 = 2 → col 30 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl266 : col 6 = 0 → col 37 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl268 : col 6 = 2 → col 37 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl269 : col 7 = 0 → col 8 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl271 : col 7 = 2 → col 8 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl272 : col 7 = 0 → col 35 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl274 : col 7 = 2 → col 35 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl276 : col 8 = 1 → col 9 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl277 : col 8 = 2 → col 9 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl278 : col 8 = 0 → col 36 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl280 : col 8 = 2 → col 36 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl281 : col 8 = 0 → col 39 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl282 : col 8 = 1 → col 39 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl283 : col 8 = 2 → col 39 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl285 : col 9 = 1 → col 26 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl286 : col 9 = 2 → col 26 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl289 : col 9 = 2 → col 40 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl290 : col 10 = 0 → col 23 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl292 : col 10 = 2 → col 23 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl294 : col 10 = 1 → col 25 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl295 : col 10 = 2 → col 25 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl296 : col 10 = 0 → col 34 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl298 : col 10 = 2 → col 34 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl299 : col 11 = 0 → col 13 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl300 : col 11 = 1 → col 13 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl301 : col 11 = 2 → col 13 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl302 : col 11 = 0 → col 17 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl303 : col 11 = 1 → col 17 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl304 : col 11 = 2 → col 17 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl305 : col 11 = 0 → col 31 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl306 : col 11 = 1 → col 31 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl307 : col 11 = 2 → col 31 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl308 : col 12 = 0 → col 15 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl310 : col 12 = 2 → col 15 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl311 : col 12 = 0 → col 39 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl313 : col 12 = 2 → col 39 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl314 : col 13 = 0 → col 29 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl315 : col 13 = 1 → col 29 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl316 : col 13 = 2 → col 29 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl317 : col 13 = 0 → col 41 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl318 : col 13 = 1 → col 41 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl319 : col 13 = 2 → col 41 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl320 : col 14 = 0 → col 19 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl321 : col 14 = 1 → col 19 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl322 : col 14 = 2 → col 19 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl323 : col 14 = 0 → col 24 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl324 : col 14 = 1 → col 24 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl325 : col 14 = 2 → col 24 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl326 : col 14 = 0 → col 27 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl327 : col 14 = 1 → col 27 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl328 : col 14 = 2 → col 27 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl329 : col 14 = 0 → col 28 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl330 : col 14 = 1 → col 28 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl331 : col 14 = 2 → col 28 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl332 : col 15 = 0 → col 20 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl334 : col 15 = 2 → col 20 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl335 : col 15 = 0 → col 35 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl336 : col 15 = 1 → col 35 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl337 : col 15 = 2 → col 35 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl340 : col 16 = 2 → col 25 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl341 : col 17 = 0 → col 18 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl342 : col 17 = 1 → col 18 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl343 : col 17 = 2 → col 18 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl344 : col 17 = 0 → col 29 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl345 : col 17 = 1 → col 29 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl346 : col 17 = 2 → col 29 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl347 : col 17 = 0 → col 33 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl348 : col 17 = 1 → col 33 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl349 : col 17 = 2 → col 33 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl350 : col 18 = 0 → col 31 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl351 : col 18 = 1 → col 31 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl352 : col 18 = 2 → col 31 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl353 : col 18 = 0 → col 41 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl354 : col 18 = 1 → col 41 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl355 : col 18 = 2 → col 41 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl356 : col 19 = 0 → col 31 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl357 : col 19 = 1 → col 31 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl358 : col 19 = 2 → col 31 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl359 : col 20 = 0 → col 24 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl361 : col 20 = 2 → col 24 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl362 : col 21 = 0 → col 35 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl364 : col 21 = 2 → col 35 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl365 : col 22 = 0 → col 32 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl367 : col 22 = 2 → col 32 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl368 : col 23 = 0 → col 30 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl370 : col 23 = 2 → col 30 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl371 : col 24 = 0 → col 32 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl372 : col 24 = 1 → col 32 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl373 : col 24 = 2 → col 32 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl374 : col 24 = 0 → col 38 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl376 : col 24 = 2 → col 38 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl378 : col 25 = 1 → col 26 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl379 : col 25 = 2 → col 26 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl380 : col 26 = 0 → col 34 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl382 : col 26 = 2 → col 34 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl383 : col 26 = 0 → col 36 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl385 : col 26 = 2 → col 36 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl386 : col 27 = 0 → col 29 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl387 : col 27 = 1 → col 29 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl388 : col 27 = 2 → col 29 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl389 : col 27 = 0 → col 33 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl390 : col 27 = 1 → col 33 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl391 : col 27 = 2 → col 33 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl392 : col 28 = 0 → col 31 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl393 : col 28 = 1 → col 31 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl394 : col 28 = 2 → col 31 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl395 : col 30 = 0 → col 32 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl396 : col 30 = 1 → col 32 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl397 : col 30 = 2 → col 32 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl398 : col 30 = 0 → col 38 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl400 : col 30 = 2 → col 38 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl401 : col 32 = 0 → col 37 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl403 : col 32 = 2 → col 37 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl404 : col 33 = 0 → col 41 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl405 : col 33 = 1 → col 41 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl406 : col 33 = 2 → col 41 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl408 : col 35 = 1 → col 39 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl409 : col 35 = 2 → col 39 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl410 : col 39 = 0 → col 40 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl412 : col 39 = 2 → col 40 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl417 : col 9 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl197 p0 a0
  have cl418 : col 25 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl200 p0 a0
  have cl419 : col 7 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl222 p0 a0
  have cl420 : col 12 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl225 p0 a0
  have cl421 : col 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl228 p0 a0
  have cl422 : col 20 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl231 p0 a0
  have cl423 : col 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl234 p0 a0
  have cl424 : col 22 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl237 p0 a0
  have cl425 : col 23 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl240 p0 a0
  have cl426 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl243 p0 a0
  have cl427 : col 36 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl246 p0 a0
  have cl428 : col 37 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl249 p0 a0
  have cl429 : col 38 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl252 p0 a0
  have cl430 : col 40 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl255 p0 a0
  have cl431 : col 4 = 0 → col 28 ≠ 2 → col 14 ≠ 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl215 a0 hu
    let p1 := of_not_ne (fun hu => cl114 p0 hu a1)
    let p2 := fun hu => cl330 hu p1
    let p3 := fun hu => cl185 hu a0
    let p4 := of_not_ne (fun hu => cl6 p3 a3 hu)
    let p5 := fun hu => cl190 p4 hu
    cl58 a2 p2 p5
  have cl432 : col 11 = 0 → col 29 ≠ 0 → col 17 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl299 a0 hu
    let p1 := of_not_ne (fun hu => cl54 p0 hu a3)
    let p2 := fun hu => cl315 p1 hu
    let p3 := fun hu => cl302 a0 hu
    let p4 := of_not_ne (fun hu => cl70 p3 a2 hu)
    let p5 := fun hu => cl346 p4 hu
    cl118 a1 p2 p5
  have cl433 : col 11 = 1 → col 3 ≠ 0 → col 14 ≠ 0 → col 1 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl306 a0 hu
    let p1 := fun hu => cl213 hu a0
    let p2 := fun hu => cl220 hu a4
    let p3 := of_not_ne (fun hu => cl18 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl431 p3 hu a2 a3)
    let p5 := fun hu => cl394 p4 hu
    let p6 := of_not_ne (fun hu => cl126 hu p0 p5)
    let p7 := fun hu => cl350 hu p6
    let p8 := fun hu => cl355 hu a4
    let p9 := of_not_ne (fun hu => cl74 p7 hu p8)
    let p10 := fun hu => cl207 hu p9
    let p11 := fun hu => cl356 hu p6
    let p12 := fun hu => cl185 hu p3
    let p13 := of_not_ne (fun hu => cl6 p12 a3 hu)
    let p14 := fun hu => cl190 p13 hu
    let p15 := of_not_ne (fun hu => cl58 a2 hu p14)
    let p16 := fun hu => cl321 p15 hu
    let p17 := of_not_ne (fun hu => cl78 p11 p16 hu)
    let p18 := fun hu => cl211 hu p17
    cl14 a1 p10 p18
  have cl434 : col 24 = 0 → col 33 = 1 → col 35 = 0 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := fun hu => cl348 hu a1
    let p2 := fun hu => cl335 hu a2
    let p3 := fun hu => cl359 hu a0
    let p4 := fun hu => cl422 hu
    let p5 := of_not_ne (fun hu => cl82 p3 p4 hu)
    let p6 := fun hu => cl334 hu p5
    let p7 := of_not_ne (fun hu => cl62 p2 hu p6)
    let p8 := fun hu => cl174 hu p7
    let p9 := fun hu => cl362 hu a2
    let p10 := fun hu => cl423 hu
    let p11 := of_not_ne (fun hu => cl86 p9 p10 hu)
    let p12 := fun hu => cl178 hu p11
    let p13 := of_not_ne (fun hu => cl2 hu p8 p12)
    let p14 := fun hu => cl182 p13 hu
    let p15 := fun hu => cl319 hu a3
    let p16 := fun hu => cl432 hu p14 p1 p15
    let p17 := fun hu => cl170 p13 hu
    let p18 := fun hu => cl192 hu a1
    let p19 := fun hu => cl433 hu p17 p0 p18 a3
    let p20 := of_not_ne (fun hu => cl46 p16 p19 hu)
    let p21 := fun hu => cl304 p20 hu
    let p22 := of_not_ne (fun hu => cl70 hu p1 p21)
    let p23 := fun hu => cl341 p22 hu
    let p24 := fun hu => cl355 hu a3
    let p25 := of_not_ne (fun hu => cl74 p23 hu p24)
    let p26 := fun hu => cl351 p25 hu
    let p27 := fun hu => cl307 p20 hu
    let p28 := of_not_ne (fun hu => cl126 hu p26 p27)
    let p29 := fun hu => cl356 hu p28
    let p30 := fun hu => cl207 hu p25
    let p31 := of_not_ne (fun hu => cl14 p17 p30 hu)
    let p32 := fun hu => cl211 p31 hu
    let p33 := of_not_ne (fun hu => cl78 p29 hu p32)
    let p34 := fun hu => cl321 hu p33
    let p35 := of_not_ne (fun hu => cl58 p0 p34 hu)
    let p36 := fun hu => cl331 p35 hu
    let p37 := fun hu => cl431 hu p36 p0 p18
    let p38 := fun hu => cl220 hu a3
    let p39 := of_not_ne (fun hu => cl18 p37 hu p38)
    let p40 := fun hu => cl392 hu p28
    let p41 := of_not_ne (fun hu => cl114 p40 hu p36)
    cl216 p39 p41
  have cl435 : col 6 = 0 → col 10 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl257 a0 hu
    let p2 := of_not_ne (fun hu => cl42 p1 hu a1)
    let p3 := fun hu => cl294 p2 hu
    let p4 := fun hu => cl260 a0 hu
    let p5 := fun hu => cl421 hu
    let p6 := of_not_ne (fun hu => cl66 p4 p5 hu)
    let p7 := fun hu => cl340 p6 hu
    cl102 p0 p3 p7
  have cl436 : col 11 = 2 → col 29 ≠ 0 → col 27 ≠ 0 → col 17 ≠ 0 → col 1 ≠ 0 → col 14 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl304 a0 hu
    let p1 := of_not_ne (fun hu => cl70 a3 hu p0)
    let p2 := fun hu => cl342 p1 hu
    let p3 := fun hu => cl355 hu a6
    let p4 := of_not_ne (fun hu => cl74 hu p2 p3)
    let p5 := fun hu => cl350 p4 hu
    let p6 := fun hu => cl307 a0 hu
    let p7 := of_not_ne (fun hu => cl126 p5 hu p6)
    let p8 := fun hu => cl393 hu p7
    let p9 := fun hu => cl345 p1 hu
    let p10 := of_not_ne (fun hu => cl118 a1 p9 hu)
    let p11 := fun hu => cl388 hu p10
    let p12 := of_not_ne (fun hu => cl110 a2 hu p11)
    let p13 := fun hu => cl327 hu p12
    let p14 := of_not_ne (fun hu => cl58 a5 p13 hu)
    let p15 := fun hu => cl331 p14 hu
    let p16 := of_not_ne (fun hu => cl114 hu p8 p15)
    let p17 := fun hu => cl215 hu p16
    let p18 := fun hu => cl190 hu p14
    let p19 := of_not_ne (fun hu => cl6 a4 hu p18)
    let p20 := fun hu => cl186 p19 hu
    let p21 := fun hu => cl214 hu a0
    cl18 p17 p20 p21
  have cl437 : col 14 = 2 → col 11 ≠ 2 → col 29 ≠ 0 → col 27 ≠ 0 → col 17 ≠ 0 → col 1 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl190 hu a0
    let p1 := of_not_ne (fun hu => cl6 a5 hu p0)
    let p2 := fun hu => cl186 p1 hu
    let p3 := of_not_ne (fun hu => cl18 hu p2 a6)
    let p4 := fun hu => cl212 p3 hu
    let p5 := of_not_ne (fun hu => cl46 p4 hu a1)
    let p6 := fun hu => cl328 a0 hu
    let p7 := of_not_ne (fun hu => cl110 a3 hu p6)
    let p8 := fun hu => cl387 p7 hu
    let p9 := of_not_ne (fun hu => cl118 a2 p8 hu)
    let p10 := fun hu => cl346 hu p9
    let p11 := of_not_ne (fun hu => cl70 a4 hu p10)
    cl303 p5 p11
  have cl438 : col 36 = 2 → col 37 = 2 → col 38 = 2 → col 35 ≠ 1 → col 9 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl276 hu a4
    let p1 := fun hu => cl280 hu a0
    let p2 := of_not_ne (fun hu => cl34 hu p0 p1)
    let p3 := fun hu => cl269 hu p2
    let p4 := fun hu => cl419 hu
    let p5 := of_not_ne (fun hu => cl30 p3 p4 hu)
    let p6 := fun hu => cl274 p5 hu
    let p7 := of_not_ne (fun hu => cl142 hu a3 p6)
    let p8 := fun hu => cl335 hu p7
    let p9 := fun hu => cl285 a4 hu
    let p10 := fun hu => cl385 hu a0
    let p11 := of_not_ne (fun hu => cl106 hu p9 p10)
    let p12 := fun hu => cl380 p11 hu
    let p13 := fun hu => cl426 hu
    let p14 := of_not_ne (fun hu => cl138 p12 p13 hu)
    let p15 := fun hu => cl298 hu p14
    let p16 := fun hu => cl435 hu p15
    let p17 := fun hu => cl268 hu a1
    let p18 := of_not_ne (fun hu => cl26 p16 hu p17)
    let p19 := fun hu => cl264 p18 hu
    let p20 := fun hu => cl400 hu a2
    let p21 := of_not_ne (fun hu => cl122 hu p19 p20)
    let p22 := fun hu => cl395 p21 hu
    let p23 := fun hu => cl403 hu a1
    let p24 := of_not_ne (fun hu => cl130 p22 hu p23)
    let p25 := fun hu => cl372 hu p24
    let p26 := fun hu => cl376 hu a2
    let p27 := of_not_ne (fun hu => cl98 hu p25 p26)
    let p28 := fun hu => cl359 hu p27
    let p29 := fun hu => cl422 hu
    let p30 := of_not_ne (fun hu => cl82 p28 p29 hu)
    let p31 := fun hu => cl334 hu p30
    let p32 := of_not_ne (fun hu => cl62 p8 hu p31)
    let p33 := fun hu => cl174 hu p32
    let p34 := fun hu => cl362 hu p7
    let p35 := fun hu => cl423 hu
    let p36 := of_not_ne (fun hu => cl86 p34 p35 hu)
    let p37 := fun hu => cl178 hu p36
    let p38 := of_not_ne (fun hu => cl2 hu p33 p37)
    let p39 := fun hu => cl170 p38 hu
    let p40 := fun hu => cl323 hu p27
    let p41 := fun hu => cl182 p38 hu
    let p42 := fun hu => cl434 p27 hu p7 a5
    let p43 := fun hu => cl406 hu a5
    let p44 := of_not_ne (fun hu => cl134 hu p42 p43)
    let p45 := fun hu => cl389 hu p44
    let p46 := fun hu => cl347 hu p44
    let p47 := fun hu => cl191 hu p44
    let p48 := fun hu => cl436 hu p41 p45 p46 p47 p40 a5
    let p49 := fun hu => cl220 hu a5
    let p50 := fun hu => cl437 hu p48 p41 p45 p46 p47 p49
    let p51 := of_not_ne (fun hu => cl58 p40 hu p50)
    let p52 := fun hu => cl189 hu p51
    let p53 := fun hu => cl433 hu p39 p40 p52 a5
    let p54 := of_not_ne (fun hu => cl46 hu p53 p48)
    let p55 := fun hu => cl299 p54 hu
    let p56 := fun hu => cl319 hu a5
    let p57 := of_not_ne (fun hu => cl54 p55 hu p56)
    let p58 := fun hu => cl327 p51 hu
    let p59 := of_not_ne (fun hu => cl110 p45 p58 hu)
    let p60 := fun hu => cl388 p59 hu
    let p61 := of_not_ne (fun hu => cl118 p41 hu p60)
    cl315 p57 p61
  have cl439 : col 17 = 1 → col 14 = 0 → col 11 ≠ 2 → col 3 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl303 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu p0 a2)
    let p2 := fun hu => cl305 p1 hu
    let p3 := fun hu => cl320 a1 hu
    let p4 := fun hu => cl342 a0 hu
    let p5 := fun hu => cl355 hu a4
    let p6 := of_not_ne (fun hu => cl74 hu p4 p5)
    let p7 := fun hu => cl206 hu p6
    let p8 := of_not_ne (fun hu => cl14 p7 a3 hu)
    let p9 := fun hu => cl211 p8 hu
    let p10 := of_not_ne (fun hu => cl78 p3 hu p9)
    let p11 := fun hu => cl357 p10 hu
    let p12 := fun hu => cl329 a1 hu
    let p13 := fun hu => cl212 hu p1
    let p14 := fun hu => cl220 hu a4
    let p15 := of_not_ne (fun hu => cl18 p13 hu p14)
    let p16 := fun hu => cl216 p15 hu
    let p17 := of_not_ne (fun hu => cl114 p12 p16 hu)
    let p18 := fun hu => cl394 p17 hu
    cl126 p2 p11 p18
  have cl440 : col 31 = 1 → col 19 ≠ 0 → col 3 ≠ 1 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl351 hu a0
    let p1 := of_not_ne (fun hu => cl74 hu p0 a3)
    let p2 := fun hu => cl206 hu p1
    let p3 := fun hu => cl357 hu a0
    let p4 := of_not_ne (fun hu => cl78 a1 p3 hu)
    let p5 := fun hu => cl211 hu p4
    cl14 p2 a2 p5
  have cl441 : col 29 = 2 → col 17 ≠ 1 → col 27 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl346 hu a0
    let p1 := of_not_ne (fun hu => cl70 hu a1 p0)
    let p2 := fun hu => cl347 p1 hu
    let p3 := fun hu => cl388 hu a0
    let p4 := of_not_ne (fun hu => cl110 a2 hu p3)
    let p5 := fun hu => cl390 p4 hu
    cl134 p2 p5 a3
  have cl442 : col 14 = 0 → col 11 ≠ 2 → col 0 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl329 a0 hu
    let p1 := fun hu => cl183 a2 hu
    let p2 := fun hu => cl171 a2 hu
    let p3 := fun hu => cl439 hu a0 a1 p2 a3
    let p4 := fun hu => cl326 a0 hu
    let p5 := fun hu => cl406 hu a3
    let p6 := fun hu => cl441 hu p3 p4 p5
    let p7 := of_not_ne (fun hu => cl118 hu p1 p6)
    let p8 := fun hu => cl314 hu p7
    let p9 := fun hu => cl319 hu a3
    let p10 := of_not_ne (fun hu => cl54 p8 hu p9)
    let p11 := fun hu => cl300 hu p10
    let p12 := of_not_ne (fun hu => cl46 hu p11 a1)
    let p13 := fun hu => cl212 hu p12
    let p14 := fun hu => cl220 hu a3
    let p15 := of_not_ne (fun hu => cl18 p13 hu p14)
    let p16 := fun hu => cl216 p15 hu
    let p17 := fun hu => cl305 p12 hu
    let p18 := fun hu => cl320 a0 hu
    let p19 := fun hu => cl355 hu a3
    let p20 := fun hu => cl440 hu p18 p2 p19
    let p21 := of_not_ne (fun hu => cl126 p17 p20 hu)
    let p22 := fun hu => cl394 hu p21
    cl114 p0 p16 p22
  have cl443 : col 29 = 0 → col 27 ≠ 2 → col 1 ≠ 2 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl386 hu a0
    let p1 := of_not_ne (fun hu => cl110 p0 hu a1)
    let p2 := fun hu => cl390 p1 hu
    let p3 := fun hu => cl406 hu a4
    let p4 := of_not_ne (fun hu => cl134 hu p2 p3)
    let p5 := fun hu => cl191 hu p4
    let p6 := of_not_ne (fun hu => cl6 p5 hu a2)
    let p7 := fun hu => cl314 hu a0
    let p8 := fun hu => cl319 hu a4
    let p9 := of_not_ne (fun hu => cl54 p7 hu p8)
    let p10 := fun hu => cl300 hu p9
    let p11 := of_not_ne (fun hu => cl46 hu p10 a3)
    let p12 := fun hu => cl212 hu p11
    let p13 := fun hu => cl220 hu a4
    let p14 := of_not_ne (fun hu => cl18 p12 hu p13)
    cl186 p6 p14
  have cl444 : col 17 ≠ 1 → col 29 = 2 → col 29 ≠ 0 → col 28 ≠ 2 → col 14 ≠ 0 → col 11 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl316 hu a1
    let p1 := fun hu => cl432 hu a2 a0 p0
    let p2 := of_not_ne (fun hu => cl46 p1 hu a5)
    let p3 := fun hu => cl213 hu p2
    let p4 := fun hu => cl220 hu a6
    let p5 := of_not_ne (fun hu => cl18 hu p3 p4)
    let p6 := fun hu => cl346 hu a1
    let p7 := of_not_ne (fun hu => cl70 hu a0 p6)
    let p8 := fun hu => cl347 p7 hu
    let p9 := fun hu => cl406 hu a6
    let p10 := of_not_ne (fun hu => cl134 p8 hu p9)
    let p11 := fun hu => cl192 hu p10
    cl431 p5 a3 a4 p11
  have cl445 : col 11 ≠ 2 → col 0 = 1 → col 14 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl442 hu a0 a1 a3
    let p1 := of_not_ne (fun hu => cl58 p0 a2 hu)
    let p2 := fun hu => cl328 p1 hu
    let p3 := fun hu => cl190 hu p1
    let p4 := fun hu => cl443 hu p2 p3 a0 a3
    let p5 := fun hu => cl183 a1 hu
    let p6 := of_not_ne (fun hu => cl118 p4 p5 hu)
    let p7 := fun hu => cl331 p1 hu
    let p8 := of_not_ne (fun hu => cl444 hu p6 p4 p7 p0 a0 a3)
    let p9 := fun hu => cl348 p8 hu
    let p10 := fun hu => cl406 hu a3
    let p11 := of_not_ne (fun hu => cl134 hu p9 p10)
    let p12 := fun hu => cl389 hu p11
    let p13 := fun hu => cl71 hu p8
    let p14 := fun hu => cl191 hu p11
    let p15 := fun hu => cl220 hu a3
    cl437 p1 a0 p4 p12 p13 p14 p15
  have cl446 : col 27 ≠ 0 → col 29 = 2 → col 29 ≠ 0 → col 11 = 2 → col 3 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl406 hu a5
    let p1 := of_not_ne (fun hu => cl441 a1 hu a0 p0)
    let p2 := fun hu => cl342 p1 hu
    let p3 := fun hu => cl355 hu a5
    let p4 := of_not_ne (fun hu => cl74 hu p2 p3)
    let p5 := fun hu => cl350 p4 hu
    let p6 := fun hu => cl307 a3 hu
    let p7 := of_not_ne (fun hu => cl126 p5 hu p6)
    let p8 := fun hu => cl71 hu p1
    let p9 := fun hu => cl348 p1 hu
    let p10 := of_not_ne (fun hu => cl134 hu p9 p0)
    let p11 := fun hu => cl191 hu p10
    let p12 := of_not_ne (fun hu => cl436 a3 a2 a0 p8 p11 hu a5)
    let p13 := fun hu => cl320 p12 hu
    cl440 p7 p13 a4 p3
  have cl447 : col 27 = 0 → col 31 ≠ 2 → col 17 ≠ 2 → col 14 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl326 hu a0
    let p1 := of_not_ne (fun hu => cl58 p0 a3 hu)
    let p2 := fun hu => cl331 p1 hu
    let p3 := fun hu => cl389 a0 hu
    let p4 := fun hu => cl406 hu a4
    let p5 := of_not_ne (fun hu => cl134 p3 hu p4)
    let p6 := fun hu => cl192 hu p5
    let p7 := fun hu => cl431 hu p2 p0 p6
    let p8 := fun hu => cl220 hu a4
    let p9 := of_not_ne (fun hu => cl18 p7 hu p8)
    let p10 := fun hu => cl216 p9 hu
    let p11 := of_not_ne (fun hu => cl114 hu p10 p2)
    let p12 := fun hu => cl392 p11 hu
    let p13 := fun hu => cl348 hu p5
    let p14 := of_not_ne (fun hu => cl70 hu p13 a2)
    let p15 := fun hu => cl341 p14 hu
    let p16 := fun hu => cl355 hu a4
    let p17 := of_not_ne (fun hu => cl74 p15 hu p16)
    let p18 := fun hu => cl351 p17 hu
    cl126 p12 p18 a1
  have cl448 : col 29 ≠ 0 → col 27 ≠ 0 → col 11 = 2 → col 29 ≠ 1 → col 3 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl118 a0 a3 hu)
    cl446 a1 p0 a0 a2 a4 a5
  have cl449 : col 37 = 2 → col 38 = 2 → col 35 ≠ 1 → col 9 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl419 hu
    let p2 := fun hu => cl427 hu
    let p3 := fun hu => cl438 hu a0 a1 a2 a3 a4
    let p4 := of_not_ne (fun hu => cl146 hu p2 p3)
    let p5 := fun hu => cl278 hu p4
    let p6 := fun hu => cl276 hu a3
    let p7 := of_not_ne (fun hu => cl34 p5 p6 hu)
    let p8 := fun hu => cl271 hu p7
    let p9 := of_not_ne (fun hu => cl30 hu p1 p8)
    let p10 := fun hu => cl272 p9 hu
    let p11 := of_not_ne (fun hu => cl142 p10 a2 hu)
    let p12 := fun hu => cl364 hu p11
    let p13 := of_not_ne (fun hu => cl86 hu p0 p12)
    let p14 := fun hu => cl176 hu p13
    let p15 := fun hu => cl425 hu
    let p16 := fun hu => cl426 hu
    let p17 := fun hu => cl383 hu p4
    let p18 := fun hu => cl285 a3 hu
    let p19 := of_not_ne (fun hu => cl106 p17 p18 hu)
    let p20 := fun hu => cl382 p19 hu
    let p21 := of_not_ne (fun hu => cl138 hu p16 p20)
    let p22 := fun hu => cl296 hu p21
    let p23 := fun hu => cl418 hu
    let p24 := fun hu => cl379 hu p19
    let p25 := of_not_ne (fun hu => cl102 p23 hu p24)
    let p26 := fun hu => cl294 hu p25
    let p27 := of_not_ne (fun hu => cl42 p22 p26 hu)
    let p28 := fun hu => cl292 p27 hu
    let p29 := of_not_ne (fun hu => cl94 hu p15 p28)
    let p30 := fun hu => cl368 p29 hu
    let p31 := fun hu => cl400 hu a1
    let p32 := of_not_ne (fun hu => cl122 p30 hu p31)
    let p33 := fun hu => cl396 p32 hu
    let p34 := fun hu => cl403 hu a0
    let p35 := of_not_ne (fun hu => cl130 hu p33 p34)
    let p36 := fun hu => cl365 hu p35
    let p37 := fun hu => cl424 hu
    let p38 := of_not_ne (fun hu => cl90 p36 p37 hu)
    let p39 := fun hu => cl181 hu p38
    let p40 := of_not_ne (fun hu => cl2 p14 hu p39)
    let p41 := fun hu => cl371 hu p35
    let p42 := fun hu => cl376 hu a1
    let p43 := of_not_ne (fun hu => cl98 p41 hu p42)
    let p44 := fun hu => cl324 hu p43
    let p45 := of_not_ne (fun hu => cl445 hu p40 p44 a4)
    let p46 := fun hu => cl307 p45 hu
    let p47 := fun hu => cl304 p45 hu
    let p48 := fun hu => cl447 hu p46 p47 p44 a4
    let p49 := fun hu => cl183 p40 hu
    let p50 := fun hu => cl171 p40 hu
    let p51 := of_not_ne (fun hu => cl448 hu p48 p45 p49 p50 a4)
    let p52 := fun hu => cl344 hu p51
    let p53 := of_not_ne (fun hu => cl70 p52 hu p47)
    let p54 := fun hu => cl342 p53 hu
    let p55 := fun hu => cl355 hu a4
    let p56 := of_not_ne (fun hu => cl74 hu p54 p55)
    let p57 := fun hu => cl350 p56 hu
    let p58 := of_not_ne (fun hu => cl126 p57 hu p46)
    let p59 := fun hu => cl393 hu p58
    let p60 := of_not_ne (fun hu => cl440 p58 hu p50 p55)
    let p61 := fun hu => cl320 hu p60
    let p62 := of_not_ne (fun hu => cl58 p61 p44 hu)
    let p63 := fun hu => cl331 p62 hu
    let p64 := of_not_ne (fun hu => cl114 hu p59 p63)
    let p65 := fun hu => cl215 hu p64
    let p66 := fun hu => cl348 p53 hu
    let p67 := fun hu => cl406 hu a4
    let p68 := of_not_ne (fun hu => cl134 hu p66 p67)
    let p69 := fun hu => cl191 hu p68
    let p70 := fun hu => cl190 hu p62
    let p71 := of_not_ne (fun hu => cl6 p69 hu p70)
    let p72 := fun hu => cl186 p71 hu
    let p73 := fun hu => cl220 hu a4
    cl18 p65 p72 p73
  have cl450 : col 14 = 2 → col 28 ≠ 1 → col 1 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl331 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu a1 p0)
    let p2 := fun hu => cl215 hu p1
    let p3 := fun hu => cl190 hu a0
    let p4 := of_not_ne (fun hu => cl6 a2 hu p3)
    let p5 := fun hu => cl186 p4 hu
    cl18 p2 p5 a3
  have cl451 : col 10 = 2 → col 6 ≠ 0 → col 30 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl292 a0 hu
    let p2 := of_not_ne (fun hu => cl94 hu p0 p1)
    let p3 := fun hu => cl368 p2 hu
    let p4 := fun hu => cl259 hu a0
    let p5 := of_not_ne (fun hu => cl26 a1 hu p4)
    let p6 := fun hu => cl264 p5 hu
    cl122 p3 p6 a2
  have cl452 : col 14 = 1 → col 35 = 0 → col 11 = 2 → col 24 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl324 a0 hu
    let p1 := of_not_ne (fun hu => cl98 hu p0 a3)
    let p2 := fun hu => cl434 p1 hu a1 a4
    let p3 := fun hu => cl406 hu a4
    let p4 := of_not_ne (fun hu => cl134 hu p2 p3)
    let p5 := fun hu => cl389 hu p4
    let p6 := fun hu => cl347 hu p4
    let p7 := fun hu => cl191 hu p4
    let p8 := fun hu => cl59 hu a0
    let p9 := of_not_ne (fun hu => cl436 a2 hu p5 p6 p7 p8 a4)
    let p10 := fun hu => cl182 hu p9
    let p11 := fun hu => cl335 hu a1
    let p12 := fun hu => cl359 hu p1
    let p13 := fun hu => cl422 hu
    let p14 := of_not_ne (fun hu => cl82 p12 p13 hu)
    let p15 := fun hu => cl334 hu p14
    let p16 := of_not_ne (fun hu => cl62 p11 hu p15)
    let p17 := fun hu => cl174 hu p16
    let p18 := fun hu => cl362 hu a1
    let p19 := fun hu => cl423 hu
    let p20 := of_not_ne (fun hu => cl86 p18 p19 hu)
    let p21 := fun hu => cl178 hu p20
    cl2 p10 p17 p21
  have cl453 : col 33 = 0 → col 35 = 0 → col 11 = 2 → col 32 ≠ 0 → col 24 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl347 hu a0
    let p1 := fun hu => cl304 a2 hu
    let p2 := of_not_ne (fun hu => cl70 p0 hu p1)
    let p3 := fun hu => cl342 p2 hu
    let p4 := fun hu => cl355 hu a5
    let p5 := of_not_ne (fun hu => cl74 hu p3 p4)
    let p6 := fun hu => cl350 p5 hu
    let p7 := fun hu => cl307 a2 hu
    let p8 := of_not_ne (fun hu => cl126 p6 hu p7)
    let p9 := fun hu => cl452 hu a1 a2 a4 a5
    let p10 := fun hu => cl393 hu p8
    let p11 := fun hu => cl191 hu a0
    let p12 := fun hu => cl214 hu a2
    let p13 := fun hu => cl450 hu p10 p11 p12
    let p14 := of_not_ne (fun hu => cl58 hu p9 p13)
    let p15 := fun hu => cl320 p14 hu
    let p16 := of_not_ne (fun hu => cl440 p8 p15 hu p4)
    let p17 := fun hu => cl171 hu p16
    let p18 := fun hu => cl362 hu a1
    let p19 := fun hu => cl423 hu
    let p20 := of_not_ne (fun hu => cl86 p18 p19 hu)
    let p21 := fun hu => cl178 hu p20
    let p22 := of_not_ne (fun hu => cl2 hu p17 p21)
    let p23 := fun hu => cl179 p22 hu
    let p24 := fun hu => cl424 hu
    let p25 := fun hu => cl323 p14 hu
    let p26 := of_not_ne (fun hu => cl98 p25 hu a4)
    let p27 := fun hu => cl372 p26 hu
    let p28 := of_not_ne (fun hu => cl130 a3 p27 hu)
    let p29 := fun hu => cl367 hu p28
    cl90 p23 p24 p29
  have cl454 : col 35 = 0 → col 11 = 2 → col 32 ≠ 0 → col 24 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl453 hu a0 a1 a2 a3 a4
    let p1 := fun hu => cl406 hu a4
    let p2 := of_not_ne (fun hu => cl134 p0 hu p1)
    let p3 := fun hu => cl348 hu p2
    let p4 := fun hu => cl304 a1 hu
    let p5 := of_not_ne (fun hu => cl70 hu p3 p4)
    let p6 := fun hu => cl344 p5 hu
    let p7 := fun hu => cl307 a1 hu
    let p8 := fun hu => cl452 hu a0 a1 a3 a4
    let p9 := fun hu => cl447 hu p7 p4 p8 a4
    let p10 := fun hu => cl390 hu p2
    let p11 := of_not_ne (fun hu => cl110 p9 p10 hu)
    let p12 := fun hu => cl388 p11 hu
    let p13 := of_not_ne (fun hu => cl118 p6 hu p12)
    let p14 := fun hu => cl183 hu p13
    let p15 := fun hu => cl362 hu a0
    let p16 := fun hu => cl423 hu
    let p17 := of_not_ne (fun hu => cl86 p15 p16 hu)
    let p18 := fun hu => cl178 hu p17
    let p19 := of_not_ne (fun hu => cl2 hu p14 p18)
    let p20 := fun hu => cl424 hu
    let p21 := fun hu => cl434 hu p2 a0 a4
    let p22 := of_not_ne (fun hu => cl98 p21 hu a3)
    let p23 := fun hu => cl372 p22 hu
    let p24 := of_not_ne (fun hu => cl130 a2 p23 hu)
    let p25 := fun hu => cl367 hu p24
    let p26 := of_not_ne (fun hu => cl90 hu p20 p25)
    cl179 p19 p26
  have cl455 : col 26 = 2 → col 10 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl426 hu
    let p1 := fun hu => cl382 a0 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl296 hu p2
    let p4 := fun hu => cl418 hu
    let p5 := fun hu => cl379 hu a0
    let p6 := of_not_ne (fun hu => cl102 p4 hu p5)
    let p7 := fun hu => cl294 hu p6
    cl42 p3 p7 a1
  have cl456 : col 14 ≠ 1 → col 35 = 0 → col 32 ≠ 0 → col 24 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl454 a1 hu a2 a3 a4
    let p1 := fun hu => cl445 p0 hu a0 a4
    let p2 := fun hu => cl362 hu a1
    let p3 := fun hu => cl423 hu
    let p4 := of_not_ne (fun hu => cl86 p2 p3 hu)
    let p5 := fun hu => cl178 hu p4
    let p6 := of_not_ne (fun hu => cl2 hu p1 p5)
    let p7 := fun hu => cl179 p6 hu
    let p8 := fun hu => cl424 hu
    let p9 := of_not_ne (fun hu => cl90 p7 p8 hu)
    let p10 := fun hu => cl367 p9 hu
    let p11 := of_not_ne (fun hu => cl130 a2 hu p10)
    let p12 := fun hu => cl372 hu p11
    let p13 := of_not_ne (fun hu => cl98 hu p12 a3)
    let p14 := fun hu => cl323 hu p13
    let p15 := of_not_ne (fun hu => cl58 p14 a0 hu)
    let p16 := fun hu => cl182 p6 hu
    let p17 := fun hu => cl434 p13 hu a1 a4
    let p18 := fun hu => cl406 hu a4
    let p19 := of_not_ne (fun hu => cl134 hu p17 p18)
    let p20 := fun hu => cl389 hu p19
    let p21 := fun hu => cl347 hu p19
    let p22 := fun hu => cl191 hu p19
    let p23 := fun hu => cl220 hu a4
    cl437 p15 p0 p16 p20 p21 p22 p23
  have cl457 : col 38 = 2 → col 35 ≠ 1 → col 9 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl276 hu a2
    let p1 := fun hu => cl285 a2 hu
    let p2 := fun hu => cl428 hu
    let p3 := fun hu => cl449 hu a0 a1 a2 a3
    let p4 := of_not_ne (fun hu => cl150 hu p2 p3)
    let p5 := fun hu => cl266 hu p4
    let p6 := fun hu => cl400 hu a0
    let p7 := fun hu => cl451 hu p5 p6
    let p8 := fun hu => cl455 hu p7
    let p9 := of_not_ne (fun hu => cl106 hu p1 p8)
    let p10 := fun hu => cl383 p9 hu
    let p11 := fun hu => cl427 hu
    let p12 := of_not_ne (fun hu => cl146 p10 p11 hu)
    let p13 := fun hu => cl280 hu p12
    let p14 := of_not_ne (fun hu => cl34 hu p0 p13)
    let p15 := fun hu => cl269 hu p14
    let p16 := fun hu => cl419 hu
    let p17 := of_not_ne (fun hu => cl30 p15 p16 hu)
    let p18 := fun hu => cl274 p17 hu
    let p19 := of_not_ne (fun hu => cl142 hu a1 p18)
    let p20 := fun hu => cl335 hu p19
    let p21 := fun hu => cl401 hu p4
    let p22 := fun hu => cl376 hu a0
    let p23 := of_not_ne (fun hu => cl456 hu p19 p21 p22 a3)
    let p24 := fun hu => cl324 p23 hu
    let p25 := of_not_ne (fun hu => cl98 hu p24 p22)
    let p26 := fun hu => cl359 hu p25
    let p27 := fun hu => cl422 hu
    let p28 := of_not_ne (fun hu => cl82 p26 p27 hu)
    let p29 := fun hu => cl334 hu p28
    let p30 := of_not_ne (fun hu => cl62 p20 hu p29)
    let p31 := fun hu => cl174 hu p30
    let p32 := fun hu => cl362 hu p19
    let p33 := fun hu => cl423 hu
    let p34 := of_not_ne (fun hu => cl86 p32 p33 hu)
    let p35 := fun hu => cl178 hu p34
    let p36 := of_not_ne (fun hu => cl2 hu p31 p35)
    let p37 := fun hu => cl170 p36 hu
    let p38 := fun hu => cl59 hu p23
    let p39 := fun hu => cl189 hu p23
    let p40 := fun hu => cl433 hu p37 p38 p39 a3
    let p41 := fun hu => cl454 p19 hu p21 p22 a3
    let p42 := of_not_ne (fun hu => cl46 hu p40 p41)
    let p43 := fun hu => cl182 p36 hu
    let p44 := fun hu => cl434 p25 hu p19 a3
    let p45 := fun hu => cl406 hu a3
    let p46 := of_not_ne (fun hu => cl134 hu p44 p45)
    let p47 := fun hu => cl389 hu p46
    let p48 := fun hu => cl327 p23 hu
    let p49 := of_not_ne (fun hu => cl110 p47 p48 hu)
    let p50 := fun hu => cl388 p49 hu
    let p51 := of_not_ne (fun hu => cl118 p43 hu p50)
    let p52 := fun hu => cl345 hu p51
    let p53 := fun hu => cl319 hu a3
    cl432 p42 p43 p52 p53
  have cl458 : col 0 = 0 → col 11 ≠ 2 → col 29 ≠ 2 → col 14 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl170 a0 hu
    let p1 := fun hu => cl59 hu a3
    let p2 := fun hu => cl189 hu a3
    let p3 := fun hu => cl433 hu p0 p1 p2 a4
    let p4 := of_not_ne (fun hu => cl46 hu p3 a1)
    let p5 := fun hu => cl182 a0 hu
    let p6 := of_not_ne (fun hu => cl118 p5 hu a2)
    let p7 := fun hu => cl345 hu p6
    let p8 := fun hu => cl319 hu a4
    cl432 p4 p5 p7 p8
  have cl460 : col 19 ≠ 0 → col 31 ≠ 0 → col 3 ≠ 1 → col 19 ≠ 1 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl440 hu a0 a2 a4
    let p1 := of_not_ne (fun hu => cl78 a0 a3 hu)
    let p2 := fun hu => cl358 p1 hu
    cl126 a1 p0 p2
  have cl461 : col 30 = 2 → col 10 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl370 hu a0
    let p2 := of_not_ne (fun hu => cl94 hu p0 p1)
    let p3 := fun hu => cl290 hu p2
    let p4 := fun hu => cl435 hu a1
    let p5 := fun hu => cl265 hu a0
    let p6 := of_not_ne (fun hu => cl26 p4 hu p5)
    let p7 := fun hu => cl258 p6 hu
    cl42 p3 p7 a1
  have cl462 : col 10 ≠ 2 → col 32 ≠ 2 → col 30 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl461 hu a0
    let p1 := of_not_ne (fun hu => cl122 a2 hu p0)
    let p2 := fun hu => cl396 p1 hu
    let p3 := of_not_ne (fun hu => cl130 hu p2 a1)
    let p4 := fun hu => cl401 p3 hu
    let p5 := fun hu => cl428 hu
    let p6 := fun hu => cl435 hu a0
    let p7 := fun hu => cl264 hu p1
    let p8 := of_not_ne (fun hu => cl26 p6 p7 hu)
    let p9 := fun hu => cl268 p8 hu
    cl150 p4 p5 p9
  have cl463 : col 11 = 0 → col 3 ≠ 2 → col 19 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl299 a0 hu
    let p1 := fun hu => cl319 hu a3
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl204 hu p2
    let p4 := of_not_ne (fun hu => cl14 hu p3 a1)
    let p5 := fun hu => cl305 a0 hu
    let p6 := fun hu => cl355 hu a3
    let p7 := of_not_ne (fun hu => cl460 hu p5 p3 a2 p6)
    cl209 p4 p7
  have cl464 : col 3 = 0 → col 17 ≠ 0 → col 11 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl203 a0 hu
    let p1 := fun hu => cl319 hu a3
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl300 hu p2
    let p4 := of_not_ne (fun hu => cl46 a2 p3 hu)
    let p5 := fun hu => cl206 a0 hu
    let p6 := fun hu => cl355 hu a3
    let p7 := of_not_ne (fun hu => cl74 p5 hu p6)
    let p8 := fun hu => cl342 hu p7
    let p9 := of_not_ne (fun hu => cl70 a1 p8 hu)
    cl304 p4 p9
  have cl465 : col 33 = 0 → col 11 ≠ 0 → col 3 ≠ 2 → col 1 ≠ 1 → col 14 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl347 hu a0
    let p1 := fun hu => cl464 hu p0 a1 a5
    let p2 := fun hu => cl433 hu p1 a4 a3 a5
    let p3 := of_not_ne (fun hu => cl46 a1 p2 hu)
    let p4 := of_not_ne (fun hu => cl14 p1 hu a2)
    let p5 := fun hu => cl204 p4 hu
    let p6 := fun hu => cl319 hu a5
    let p7 := of_not_ne (fun hu => cl54 hu p5 p6)
    let p8 := fun hu => cl314 p7 hu
    let p9 := fun hu => cl389 hu a0
    let p10 := fun hu => cl191 hu a0
    cl436 p3 p8 p9 p0 p10 a4 a5
  have cl466 : col 3 ≠ 0 → col 11 ≠ 0 → col 3 ≠ 2 → col 1 ≠ 1 → col 14 ≠ 0 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl14 a0 hu a2)
    let p1 := fun hu => cl207 p0 hu
    let p2 := fun hu => cl355 hu a5
    let p3 := of_not_ne (fun hu => cl74 hu p1 p2)
    let p4 := fun hu => cl341 hu p3
    let p5 := fun hu => cl465 hu a1 a2 a3 a4 a5
    let p6 := fun hu => cl406 hu a5
    let p7 := of_not_ne (fun hu => cl134 p5 hu p6)
    let p8 := fun hu => cl348 hu p7
    let p9 := fun hu => cl433 hu a0 a4 a3 a5
    let p10 := of_not_ne (fun hu => cl46 a1 p9 hu)
    let p11 := fun hu => cl304 p10 hu
    cl70 p4 p8 p11
  have cl467 : col 14 = 1 → col 35 ≠ 1 → col 9 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl419 hu
    let p2 := fun hu => cl427 hu
    let p3 := fun hu => cl426 hu
    let p4 := fun hu => cl429 hu
    let p5 := fun hu => cl457 hu a1 a2 a3
    let p6 := of_not_ne (fun hu => cl154 hu p4 p5)
    let p7 := fun hu => cl374 hu p6
    let p8 := fun hu => cl324 a0 hu
    let p9 := of_not_ne (fun hu => cl98 p7 p8 hu)
    let p10 := fun hu => cl373 p9 hu
    let p11 := fun hu => cl398 hu p6
    let p12 := of_not_ne (fun hu => cl462 hu p10 p11)
    let p13 := fun hu => cl298 p12 hu
    let p14 := of_not_ne (fun hu => cl138 hu p3 p13)
    let p15 := fun hu => cl380 hu p14
    let p16 := fun hu => cl285 a2 hu
    let p17 := of_not_ne (fun hu => cl106 p15 p16 hu)
    let p18 := fun hu => cl385 p17 hu
    let p19 := of_not_ne (fun hu => cl146 hu p2 p18)
    let p20 := fun hu => cl278 hu p19
    let p21 := fun hu => cl276 hu a2
    let p22 := of_not_ne (fun hu => cl34 p20 p21 hu)
    let p23 := fun hu => cl271 hu p22
    let p24 := of_not_ne (fun hu => cl30 hu p1 p23)
    let p25 := fun hu => cl272 p24 hu
    let p26 := of_not_ne (fun hu => cl142 p25 a1 hu)
    let p27 := fun hu => cl364 hu p26
    let p28 := of_not_ne (fun hu => cl86 hu p0 p27)
    let p29 := fun hu => cl176 hu p28
    let p30 := fun hu => cl422 hu
    let p31 := fun hu => cl361 hu p9
    let p32 := of_not_ne (fun hu => cl82 hu p30 p31)
    let p33 := fun hu => cl332 hu p32
    let p34 := fun hu => cl337 hu p26
    let p35 := of_not_ne (fun hu => cl62 p33 hu p34)
    let p36 := fun hu => cl174 hu p35
    let p37 := of_not_ne (fun hu => cl2 p29 p36 hu)
    let p38 := fun hu => cl172 p37 hu
    let p39 := fun hu => cl321 a0 hu
    let p40 := fun hu => cl463 hu p38 p39 a3
    let p41 := fun hu => cl189 hu a0
    let p42 := fun hu => cl59 hu a0
    let p43 := of_not_ne (fun hu => cl466 hu p40 p38 p41 p42 a3)
    let p44 := of_not_ne (fun hu => cl464 p43 hu p40 a3)
    let p45 := fun hu => cl344 p44 hu
    let p46 := fun hu => cl203 p43 hu
    let p47 := fun hu => cl319 hu a3
    let p48 := of_not_ne (fun hu => cl54 p46 hu p47)
    let p49 := fun hu => cl315 p48 hu
    let p50 := fun hu => cl184 p37 hu
    cl118 p45 p49 p50
  have cl468 : col 3 = 0 → col 11 ≠ 0 → col 14 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl464 a0 hu a1 a3)
    let p1 := fun hu => cl344 p0 hu
    let p2 := fun hu => cl203 a0 hu
    let p3 := fun hu => cl319 hu a3
    let p4 := of_not_ne (fun hu => cl54 p2 hu p3)
    let p5 := fun hu => cl315 p4 hu
    let p6 := of_not_ne (fun hu => cl118 p1 p5 hu)
    let p7 := fun hu => cl71 p0 hu
    let p8 := fun hu => cl406 hu a3
    let p9 := of_not_ne (fun hu => cl441 p6 p7 hu p8)
    let p10 := fun hu => cl300 hu p4
    let p11 := of_not_ne (fun hu => cl46 a1 p10 hu)
    let p12 := fun hu => cl307 p11 hu
    let p13 := fun hu => cl72 p0 hu
    cl447 p9 p12 p13 a2 a3
  have cl471 : col 0 = 0 → col 30 ≠ 0 → col 35 ≠ 1 → col 9 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl276 hu a3
    let p1 := fun hu => cl176 a0 hu
    let p2 := fun hu => cl423 hu
    let p3 := of_not_ne (fun hu => cl86 p1 p2 hu)
    let p4 := fun hu => cl364 p3 hu
    let p5 := of_not_ne (fun hu => cl142 hu a2 p4)
    let p6 := fun hu => cl272 hu p5
    let p7 := fun hu => cl419 hu
    let p8 := of_not_ne (fun hu => cl30 p6 p7 hu)
    let p9 := fun hu => cl271 p8 hu
    let p10 := of_not_ne (fun hu => cl34 hu p0 p9)
    let p11 := fun hu => cl278 p10 hu
    let p12 := fun hu => cl427 hu
    let p13 := fun hu => cl426 hu
    let p14 := fun hu => cl179 a0 hu
    let p15 := fun hu => cl424 hu
    let p16 := of_not_ne (fun hu => cl90 p14 p15 hu)
    let p17 := fun hu => cl367 p16 hu
    let p18 := of_not_ne (fun hu => cl462 hu p17 a1)
    let p19 := fun hu => cl298 p18 hu
    let p20 := of_not_ne (fun hu => cl138 hu p13 p19)
    let p21 := fun hu => cl380 hu p20
    let p22 := fun hu => cl285 a3 hu
    let p23 := of_not_ne (fun hu => cl106 p21 p22 hu)
    let p24 := fun hu => cl385 p23 hu
    cl146 p11 p12 p24
  have cl472 : col 0 = 1 → col 14 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl445 hu a0 a1 a2)
    let p1 := fun hu => cl307 p0 hu
    let p2 := fun hu => cl304 p0 hu
    let p3 := fun hu => cl447 hu p1 p2 a1 a2
    let p4 := fun hu => cl183 a0 hu
    let p5 := fun hu => cl171 a0 hu
    let p6 := of_not_ne (fun hu => cl448 hu p3 p0 p4 p5 a2)
    let p7 := fun hu => cl344 hu p6
    let p8 := of_not_ne (fun hu => cl70 p7 hu p2)
    let p9 := fun hu => cl342 p8 hu
    let p10 := fun hu => cl355 hu a2
    let p11 := of_not_ne (fun hu => cl74 hu p9 p10)
    let p12 := fun hu => cl350 p11 hu
    let p13 := of_not_ne (fun hu => cl126 p12 hu p1)
    let p14 := fun hu => cl393 hu p13
    let p15 := fun hu => cl348 p8 hu
    let p16 := fun hu => cl406 hu a2
    let p17 := of_not_ne (fun hu => cl134 hu p15 p16)
    let p18 := fun hu => cl191 hu p17
    let p19 := fun hu => cl220 hu a2
    let p20 := fun hu => cl450 hu p14 p18 p19
    let p21 := of_not_ne (fun hu => cl58 hu a1 p20)
    let p22 := of_not_ne (fun hu => cl440 p13 hu p5 p10)
    cl320 p21 p22
  have cl473 : col 11 ≠ 0 → col 29 ≠ 2 → col 3 ≠ 2 → col 14 ≠ 1 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl468 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl14 p0 hu a2)
    let p2 := fun hu => cl210 p1 hu
    let p3 := fun hu => cl207 p1 hu
    let p4 := fun hu => cl355 hu a4
    let p5 := of_not_ne (fun hu => cl74 hu p3 p4)
    let p6 := fun hu => cl350 p5 hu
    let p7 := fun hu => cl341 hu p5
    let p8 := fun hu => cl204 p1 hu
    let p9 := fun hu => cl319 hu a4
    let p10 := of_not_ne (fun hu => cl54 hu p8 p9)
    let p11 := fun hu => cl314 p10 hu
    let p12 := of_not_ne (fun hu => cl118 p11 hu a1)
    let p13 := fun hu => cl345 hu p12
    let p14 := of_not_ne (fun hu => cl70 p7 p13 hu)
    let p15 := fun hu => cl304 hu p14
    let p16 := of_not_ne (fun hu => cl46 a0 hu p15)
    let p17 := fun hu => cl306 p16 hu
    let p18 := of_not_ne (fun hu => cl126 p6 p17 hu)
    let p19 := fun hu => cl358 hu p18
    let p20 := of_not_ne (fun hu => cl78 hu p2 p19)
    let p21 := fun hu => cl320 hu p20
    let p22 := of_not_ne (fun hu => cl58 p21 a3 hu)
    let p23 := fun hu => cl213 hu p16
    let p24 := fun hu => cl220 hu a4
    let p25 := of_not_ne (fun hu => cl18 hu p23 p24)
    let p26 := fun hu => cl185 hu p25
    let p27 := of_not_ne (fun hu => cl437 p22 p15 p11 hu p7 p26 p24)
    let p28 := fun hu => cl394 hu p18
    let p29 := of_not_ne (fun hu => cl431 p25 p28 p21 hu)
    let p30 := fun hu => cl192 p29 hu
    let p31 := fun hu => cl406 hu a4
    let p32 := of_not_ne (fun hu => cl134 hu p30 p31)
    cl389 p27 p32
  have cl474 : col 35 ≠ 1 → col 9 = 1 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl429 hu
    let p1 := fun hu => cl457 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => cl154 hu p0 p1)
    let p3 := fun hu => cl398 hu p2
    let p4 := fun hu => cl471 hu p3 a0 a1
    let p5 := fun hu => cl467 hu a0 a1 a2
    let p6 := fun hu => cl472 hu p5 a2
    let p7 := of_not_ne (fun hu => cl2 p4 p6 hu)
    let p8 := fun hu => cl184 p7 hu
    let p9 := fun hu => cl172 p7 hu
    let p10 := of_not_ne (fun hu => cl473 hu p8 p9 p5 a2)
    let p11 := fun hu => cl299 p10 hu
    let p12 := fun hu => cl319 hu a2
    let p13 := of_not_ne (fun hu => cl54 p11 hu p12)
    let p14 := fun hu => cl315 p13 hu
    let p15 := of_not_ne (fun hu => cl118 hu p14 p8)
    let p16 := fun hu => cl212 hu p10
    let p17 := fun hu => cl220 hu a2
    let p18 := of_not_ne (fun hu => cl18 p16 hu p17)
    let p19 := fun hu => cl216 p18 hu
    let p20 := fun hu => cl305 p10 hu
    let p21 := of_not_ne (fun hu => cl463 p10 p9 hu a2)
    let p22 := fun hu => cl357 p21 hu
    let p23 := of_not_ne (fun hu => cl126 p20 p22 hu)
    let p24 := fun hu => cl394 hu p23
    let p25 := of_not_ne (fun hu => cl114 hu p19 p24)
    let p26 := fun hu => cl329 hu p25
    let p27 := of_not_ne (fun hu => cl58 p26 p5 hu)
    let p28 := fun hu => cl328 p27 hu
    let p29 := fun hu => cl190 hu p27
    let p30 := fun hu => cl48 p10 hu
    cl443 p15 p28 p29 p30 a2
  have cl475 : col 14 ≠ 1 → col 0 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl184 a1 hu
    let p1 := fun hu => cl172 a1 hu
    let p2 := of_not_ne (fun hu => cl473 hu p0 p1 a0 a2)
    let p3 := fun hu => cl299 p2 hu
    let p4 := fun hu => cl319 hu a2
    let p5 := of_not_ne (fun hu => cl54 p3 hu p4)
    let p6 := fun hu => cl315 p5 hu
    let p7 := of_not_ne (fun hu => cl118 hu p6 p0)
    let p8 := fun hu => cl212 hu p2
    let p9 := fun hu => cl220 hu a2
    let p10 := of_not_ne (fun hu => cl18 p8 hu p9)
    let p11 := fun hu => cl216 p10 hu
    let p12 := fun hu => cl305 p2 hu
    let p13 := of_not_ne (fun hu => cl463 p2 p1 hu a2)
    let p14 := fun hu => cl357 p13 hu
    let p15 := of_not_ne (fun hu => cl126 p12 p14 hu)
    let p16 := fun hu => cl394 hu p15
    let p17 := of_not_ne (fun hu => cl114 hu p11 p16)
    let p18 := fun hu => cl329 hu p17
    let p19 := of_not_ne (fun hu => cl58 p18 a0 hu)
    let p20 := fun hu => cl328 p19 hu
    let p21 := fun hu => cl190 hu p19
    let p22 := fun hu => cl48 p2 hu
    cl443 p7 p20 p21 p22 a2
  have cl476 : col 0 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl172 a0 hu
    let p1 := of_not_ne (fun hu => cl475 hu a0 a1)
    let p2 := fun hu => cl321 p1 hu
    let p3 := fun hu => cl463 hu p0 p2 a1
    let p4 := fun hu => cl189 hu p1
    let p5 := fun hu => cl59 hu p1
    let p6 := of_not_ne (fun hu => cl466 hu p3 p0 p4 p5 a1)
    let p7 := of_not_ne (fun hu => cl464 p6 hu p3 a1)
    let p8 := fun hu => cl344 p7 hu
    let p9 := fun hu => cl203 p6 hu
    let p10 := fun hu => cl319 hu a1
    let p11 := of_not_ne (fun hu => cl54 p9 hu p10)
    let p12 := fun hu => cl315 p11 hu
    let p13 := fun hu => cl184 a0 hu
    cl118 p8 p12 p13
  have cl477 : col 40 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl289 hu a0
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := of_not_ne (fun hu => cl474 hu p2 a1)
    let p4 := fun hu => cl336 hu p3
    let p5 := fun hu => cl408 p3 hu
    let p6 := fun hu => cl412 hu a0
    let p7 := of_not_ne (fun hu => cl158 hu p5 p6)
    let p8 := fun hu => cl311 hu p7
    let p9 := fun hu => cl420 hu
    let p10 := of_not_ne (fun hu => cl50 p8 p9 hu)
    let p11 := fun hu => cl310 p10 hu
    let p12 := of_not_ne (fun hu => cl62 hu p4 p11)
    let p13 := fun hu => cl173 hu p12
    let p14 := fun hu => cl476 hu a1
    let p15 := of_not_ne (fun hu => cl2 p13 hu p14)
    let p16 := of_not_ne (fun hu => cl472 p15 hu a1)
    let p17 := fun hu => cl324 p16 hu
    let p18 := fun hu => cl332 p12 hu
    let p19 := fun hu => cl422 hu
    let p20 := of_not_ne (fun hu => cl82 p18 p19 hu)
    let p21 := fun hu => cl361 p20 hu
    let p22 := of_not_ne (fun hu => cl98 hu p17 p21)
    let p23 := fun hu => cl371 p22 hu
    let p24 := fun hu => cl425 hu
    let p25 := fun hu => cl427 hu
    let p26 := fun hu => cl281 hu p7
    let p27 := fun hu => cl276 hu p2
    let p28 := of_not_ne (fun hu => cl34 p26 p27 hu)
    let p29 := fun hu => cl280 p28 hu
    let p30 := of_not_ne (fun hu => cl146 hu p25 p29)
    let p31 := fun hu => cl383 hu p30
    let p32 := fun hu => cl285 p2 hu
    let p33 := of_not_ne (fun hu => cl106 p31 p32 hu)
    let p34 := of_not_ne (fun hu => cl455 p33 hu)
    let p35 := fun hu => cl292 p34 hu
    let p36 := of_not_ne (fun hu => cl94 hu p24 p35)
    let p37 := fun hu => cl368 p36 hu
    let p38 := fun hu => cl374 p22 hu
    let p39 := fun hu => cl429 hu
    let p40 := of_not_ne (fun hu => cl154 p38 p39 hu)
    let p41 := fun hu => cl400 hu p40
    let p42 := of_not_ne (fun hu => cl122 p37 hu p41)
    let p43 := fun hu => cl396 p42 hu
    let p44 := of_not_ne (fun hu => cl130 p23 p43 hu)
    let p45 := of_not_ne (fun hu => cl451 p34 hu p41)
    let p46 := fun hu => cl266 p45 hu
    let p47 := fun hu => cl428 hu
    let p48 := of_not_ne (fun hu => cl150 p46 p47 hu)
    cl403 p44 p48
  have cl478 : col 35 = 1 → col 24 ≠ 1 → col 39 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl426 hu
    let p2 := fun hu => cl422 hu
    let p3 := fun hu => cl420 hu
    let p4 := fun hu => cl408 a0 hu
    let p5 := of_not_ne (fun hu => cl158 a2 p4 hu)
    let p6 := fun hu => cl313 hu p5
    let p7 := of_not_ne (fun hu => cl50 hu p3 p6)
    let p8 := fun hu => cl308 p7 hu
    let p9 := fun hu => cl336 hu a0
    let p10 := of_not_ne (fun hu => cl62 p8 p9 hu)
    let p11 := fun hu => cl334 p10 hu
    let p12 := of_not_ne (fun hu => cl82 hu p2 p11)
    let p13 := fun hu => cl359 p12 hu
    let p14 := of_not_ne (fun hu => cl98 p13 a1 hu)
    let p15 := fun hu => cl373 p14 hu
    let p16 := fun hu => cl429 hu
    let p17 := fun hu => cl376 p14 hu
    let p18 := of_not_ne (fun hu => cl154 hu p16 p17)
    let p19 := fun hu => cl398 hu p18
    let p20 := of_not_ne (fun hu => cl462 hu p15 p19)
    let p21 := fun hu => cl298 p20 hu
    let p22 := of_not_ne (fun hu => cl138 hu p1 p21)
    let p23 := fun hu => cl380 hu p22
    let p24 := fun hu => cl418 hu
    let p25 := fun hu => cl295 p20 hu
    let p26 := of_not_ne (fun hu => cl102 p24 hu p25)
    let p27 := fun hu => cl378 p26 hu
    let p28 := of_not_ne (fun hu => cl106 p23 p27 hu)
    let p29 := fun hu => cl385 p28 hu
    let p30 := of_not_ne (fun hu => cl146 hu p0 p29)
    let p31 := fun hu => cl278 hu p30
    let p32 := fun hu => cl417 hu
    let p33 := fun hu => cl286 hu p28
    let p34 := of_not_ne (fun hu => cl38 p32 hu p33)
    let p35 := fun hu => cl276 hu p34
    let p36 := fun hu => cl283 hu p5
    cl34 p31 p35 p36
  have cl479 : col 10 = 2 → col 26 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl426 hu
    let p1 := fun hu => cl298 a0 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl380 hu p2
    let p4 := fun hu => cl418 hu
    let p5 := fun hu => cl295 a0 hu
    let p6 := of_not_ne (fun hu => cl102 p4 hu p5)
    let p7 := fun hu => cl378 p6 hu
    cl106 p3 p7 a1
  have cl480 : col 15 = 0 → col 8 ≠ 2 → col 35 ≠ 1 → col 39 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl419 hu
    let p1 := fun hu => cl335 a0 hu
    let p2 := of_not_ne (fun hu => cl142 p1 a2 hu)
    let p3 := fun hu => cl274 hu p2
    let p4 := of_not_ne (fun hu => cl30 hu p0 p3)
    let p5 := fun hu => cl269 p4 hu
    let p6 := fun hu => cl308 hu a0
    let p7 := fun hu => cl420 hu
    let p8 := of_not_ne (fun hu => cl50 p6 p7 hu)
    let p9 := fun hu => cl313 p8 hu
    let p10 := of_not_ne (fun hu => cl158 a3 hu p9)
    let p11 := fun hu => cl282 hu p10
    cl34 p5 p11 a1
  have cl481 : col 0 = 0 → col 35 = 0 → col 14 = 1 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl327 a2 hu
    let p1 := fun hu => cl417 hu
    let p2 := fun hu => cl143 a1 hu
    let p3 := fun hu => cl474 p2 hu a3
    let p4 := of_not_ne (fun hu => cl38 p1 p3 hu)
    let p5 := fun hu => cl286 p4 hu
    let p6 := fun hu => cl479 hu p5
    let p7 := fun hu => cl179 a0 hu
    let p8 := fun hu => cl424 hu
    let p9 := of_not_ne (fun hu => cl90 p7 p8 hu)
    let p10 := fun hu => cl367 p9 hu
    let p11 := of_not_ne (fun hu => cl462 p6 p10 hu)
    let p12 := fun hu => cl398 p11 hu
    let p13 := fun hu => cl429 hu
    let p14 := of_not_ne (fun hu => cl154 p12 p13 hu)
    let p15 := fun hu => cl376 hu p14
    let p16 := fun hu => cl452 a2 a1 hu p15 a3
    let p17 := of_not_ne (fun hu => cl458 a0 p16 hu a2 a3)
    let p18 := fun hu => cl388 hu p17
    let p19 := of_not_ne (fun hu => cl110 hu p0 p18)
    let p20 := fun hu => cl324 a2 hu
    let p21 := of_not_ne (fun hu => cl98 hu p20 p15)
    let p22 := fun hu => cl434 p21 hu a1 a3
    let p23 := fun hu => cl406 hu a3
    let p24 := of_not_ne (fun hu => cl134 hu p22 p23)
    cl389 p19 p24
  have cl482 : col 24 = 2 → col 10 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl373 a0 hu
    let p1 := of_not_ne (fun hu => cl462 a1 p0 hu)
    let p2 := fun hu => cl429 hu
    let p3 := fun hu => cl376 a0 hu
    let p4 := of_not_ne (fun hu => cl154 hu p2 p3)
    cl398 p1 p4
  have cl483 : col 14 = 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl324 a0 hu
    let p2 := fun hu => cl430 hu
    let p3 := fun hu => cl477 hu a1
    let p4 := of_not_ne (fun hu => cl162 hu p2 p3)
    let p5 := fun hu => cl410 hu p4
    let p6 := fun hu => cl478 hu p1 p5
    let p7 := fun hu => cl474 p6 hu a1
    let p8 := of_not_ne (fun hu => cl38 p0 p7 hu)
    let p9 := fun hu => cl277 hu p8
    let p10 := fun hu => cl480 hu p9 p6 p5
    let p11 := fun hu => cl286 p8 hu
    let p12 := fun hu => cl479 hu p11
    let p13 := fun hu => cl482 hu p12
    let p14 := of_not_ne (fun hu => cl98 hu p1 p13)
    let p15 := fun hu => cl359 hu p14
    let p16 := fun hu => cl422 hu
    let p17 := of_not_ne (fun hu => cl82 p15 p16 hu)
    let p18 := fun hu => cl334 hu p17
    let p19 := of_not_ne (fun hu => cl62 p10 hu p18)
    let p20 := fun hu => cl174 hu p19
    let p21 := fun hu => cl476 hu a1
    let p22 := of_not_ne (fun hu => cl2 hu p20 p21)
    let p23 := fun hu => cl176 p22 hu
    let p24 := fun hu => cl423 hu
    let p25 := of_not_ne (fun hu => cl86 p23 p24 hu)
    let p26 := fun hu => cl481 p22 hu a0 a1
    let p27 := of_not_ne (fun hu => cl142 p26 p6 hu)
    cl364 p25 p27
  have cl484 : col 35 ≠ 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl483 hu a1
    let p1 := fun hu => cl472 hu p0 a1
    let p2 := fun hu => cl476 hu a1
    let p3 := of_not_ne (fun hu => cl2 hu p1 p2)
    let p4 := fun hu => cl176 p3 hu
    let p5 := fun hu => cl423 hu
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl364 p6 hu
    let p8 := of_not_ne (fun hu => cl142 hu a0 p7)
    let p9 := fun hu => cl417 hu
    let p10 := fun hu => cl474 a0 hu a1
    let p11 := of_not_ne (fun hu => cl38 p9 p10 hu)
    let p12 := fun hu => cl286 p11 hu
    let p13 := fun hu => cl479 hu p12
    let p14 := fun hu => cl179 p3 hu
    let p15 := fun hu => cl424 hu
    let p16 := of_not_ne (fun hu => cl90 p14 p15 hu)
    let p17 := fun hu => cl367 p16 hu
    let p18 := of_not_ne (fun hu => cl462 p13 p17 hu)
    let p19 := fun hu => cl395 p18 hu
    let p20 := fun hu => cl482 hu p13
    cl456 p0 p8 p19 p20 a1
  have cl485 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl483 hu a0
    let p2 := fun hu => cl472 hu p1 a0
    let p3 := fun hu => cl476 hu a0
    let p4 := of_not_ne (fun hu => cl2 hu p2 p3)
    let p5 := fun hu => cl179 p4 hu
    let p6 := fun hu => cl424 hu
    let p7 := of_not_ne (fun hu => cl90 p5 p6 hu)
    let p8 := fun hu => cl367 p7 hu
    let p9 := of_not_ne (fun hu => cl484 hu a0)
    let p10 := fun hu => cl430 hu
    let p11 := fun hu => cl477 hu a0
    let p12 := of_not_ne (fun hu => cl162 hu p10 p11)
    let p13 := fun hu => cl410 hu p12
    let p14 := of_not_ne (fun hu => cl478 p9 hu p13)
    let p15 := fun hu => cl372 p14 hu
    let p16 := of_not_ne (fun hu => cl130 hu p15 p8)
    let p17 := fun hu => cl395 hu p16
    let p18 := of_not_ne (fun hu => cl462 hu p8 p17)
    let p19 := of_not_ne (fun hu => cl479 p18 hu)
    let p20 := fun hu => cl385 p19 hu
    let p21 := of_not_ne (fun hu => cl146 hu p0 p20)
    let p22 := fun hu => cl278 hu p21
    let p23 := fun hu => cl417 hu
    let p24 := fun hu => cl286 hu p19
    let p25 := of_not_ne (fun hu => cl38 p23 hu p24)
    let p26 := fun hu => cl276 hu p25
    let p27 := fun hu => cl408 p9 hu
    let p28 := of_not_ne (fun hu => cl158 p13 p27 hu)
    let p29 := fun hu => cl283 hu p28
    cl34 p22 p26 p29
  have cl486 : col 33 ≠ 2 → col 27 ≠ 0 → col 11 ≠ 2 → col 29 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl441 a3 hu a1 a0)
    let p1 := fun hu => cl303 hu p0
    let p2 := of_not_ne (fun hu => cl46 hu p1 a2)
    let p3 := fun hu => cl299 p2 hu
    let p4 := fun hu => cl316 hu a3
    let p5 := of_not_ne (fun hu => cl54 p3 hu p4)
    let p6 := fun hu => cl348 p0 hu
    let p7 := of_not_ne (fun hu => cl134 hu p6 a0)
    let p8 := fun hu => cl404 p7 hu
    let p9 := fun hu => cl485 hu
    let p10 := of_not_ne (fun hu => cl166 p8 hu p9)
    cl318 p5 p10
  have cl487 : col 11 = 0 → col 1 ≠ 2 → col 29 = 2 → col 3 ≠ 1 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl212 hu a0
    let p1 := fun hu => cl299 a0 hu
    let p2 := fun hu => cl316 hu a2
    let p3 := of_not_ne (fun hu => cl54 p1 hu p2)
    let p4 := fun hu => cl318 p3 hu
    let p5 := fun hu => cl485 hu
    let p6 := of_not_ne (fun hu => cl166 hu p4 p5)
    let p7 := fun hu => cl353 hu p6
    let p8 := fun hu => cl120 hu a2
    let p9 := of_not_ne (fun hu => cl432 a0 p8 hu p2)
    let p10 := fun hu => cl342 p9 hu
    let p11 := of_not_ne (fun hu => cl74 p7 p10 hu)
    let p12 := fun hu => cl208 hu p11
    let p13 := of_not_ne (fun hu => cl14 hu a3 p12)
    let p14 := fun hu => cl209 p13 hu
    let p15 := fun hu => cl305 a0 hu
    let p16 := fun hu => cl352 p11 hu
    let p17 := of_not_ne (fun hu => cl126 p15 hu p16)
    let p18 := fun hu => cl357 hu p17
    let p19 := of_not_ne (fun hu => cl78 p14 p18 hu)
    let p20 := fun hu => cl322 hu p19
    let p21 := of_not_ne (fun hu => cl58 hu a4 p20)
    let p22 := fun hu => cl188 hu p21
    let p23 := of_not_ne (fun hu => cl6 p22 hu a1)
    let p24 := fun hu => cl186 p23 hu
    let p25 := fun hu => cl329 p21 hu
    let p26 := fun hu => cl393 hu p17
    let p27 := of_not_ne (fun hu => cl114 p25 p26 hu)
    let p28 := fun hu => cl217 hu p27
    cl18 p0 p24 p28
  have cl488 : col 11 = 1 → col 29 = 2 → col 3 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl303 a0 hu
    let p1 := fun hu => cl346 hu a1
    let p2 := of_not_ne (fun hu => cl70 hu p0 p1)
    let p3 := fun hu => cl341 p2 hu
    let p4 := fun hu => cl300 a0 hu
    let p5 := fun hu => cl316 hu a1
    let p6 := of_not_ne (fun hu => cl54 hu p4 p5)
    let p7 := fun hu => cl317 p6 hu
    let p8 := fun hu => cl485 hu
    let p9 := of_not_ne (fun hu => cl166 p7 hu p8)
    let p10 := fun hu => cl354 hu p9
    let p11 := fun hu => cl203 hu p6
    let p12 := of_not_ne (fun hu => cl14 p11 a2 hu)
    let p13 := fun hu => cl208 p12 hu
    cl74 p3 p10 p13
  have cl489 : col 11 ≠ 2 → col 29 = 2 → col 3 ≠ 1 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl488 hu a1 a2
    let p1 := of_not_ne (fun hu => cl46 hu p0 a0)
    let p2 := of_not_ne (fun hu => cl487 p1 hu a1 a2 a3)
    let p3 := fun hu => cl190 p2 hu
    let p4 := of_not_ne (fun hu => cl58 hu a3 p3)
    let p5 := fun hu => cl193 p2 hu
    let p6 := of_not_ne (fun hu => cl486 p5 hu a0 a1)
    cl326 p4 p6
  have cl490 : col 14 = 0 → col 33 ≠ 2 → col 31 ≠ 2 → col 29 = 2 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl326 a0 hu
    let p1 := of_not_ne (fun hu => cl441 a3 hu p0 a1)
    let p2 := fun hu => cl342 p1 hu
    let p3 := fun hu => cl348 p1 hu
    let p4 := of_not_ne (fun hu => cl134 hu p3 a1)
    let p5 := fun hu => cl404 p4 hu
    let p6 := fun hu => cl485 hu
    let p7 := of_not_ne (fun hu => cl166 p5 hu p6)
    let p8 := fun hu => cl318 hu p7
    let p9 := fun hu => cl316 hu a3
    let p10 := of_not_ne (fun hu => cl54 hu p8 p9)
    let p11 := fun hu => cl203 hu p10
    let p12 := of_not_ne (fun hu => cl14 p11 a4 hu)
    let p13 := fun hu => cl208 p12 hu
    let p14 := of_not_ne (fun hu => cl74 hu p2 p13)
    let p15 := fun hu => cl320 a0 hu
    let p16 := fun hu => cl440 hu p15 a4 p13
    let p17 := of_not_ne (fun hu => cl126 hu p16 a2)
    cl350 p14 p17
  have cl491 : col 27 ≠ 0 → col 14 = 2 → col 33 ≠ 2 → col 31 ≠ 2 → col 4 ≠ 2 → col 29 = 2 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl441 a5 hu a0 a2)
    let p1 := fun hu => cl348 p0 hu
    let p2 := of_not_ne (fun hu => cl134 hu p1 a2)
    let p3 := fun hu => cl404 p2 hu
    let p4 := fun hu => cl485 hu
    let p5 := of_not_ne (fun hu => cl166 p3 hu p4)
    let p6 := fun hu => cl318 hu p5
    let p7 := fun hu => cl316 hu a5
    let p8 := of_not_ne (fun hu => cl54 hu p6 p7)
    let p9 := fun hu => cl203 hu p8
    let p10 := of_not_ne (fun hu => cl14 p9 a6 hu)
    let p11 := fun hu => cl191 hu p2
    let p12 := of_not_ne (fun hu => cl450 a1 hu p11 a4)
    let p13 := fun hu => cl393 p12 hu
    let p14 := of_not_ne (fun hu => cl126 hu p13 a3)
    let p15 := fun hu => cl350 hu p14
    let p16 := fun hu => cl342 p0 hu
    let p17 := of_not_ne (fun hu => cl74 p15 p16 hu)
    cl208 p10 p17
  have cl492 : col 33 ≠ 2 → col 29 = 2 → col 3 ≠ 1 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl489 hu a1 a2 a3)
    let p1 := fun hu => cl307 p0 hu
    let p2 := fun hu => cl490 hu a0 p1 a1 a2
    let p3 := of_not_ne (fun hu => cl58 p2 a3 hu)
    let p4 := fun hu => cl331 p3 hu
    let p5 := fun hu => cl214 hu p0
    let p6 := of_not_ne (fun hu => cl491 hu p3 a0 p1 p5 a1 a2)
    let p7 := fun hu => cl389 p6 hu
    let p8 := of_not_ne (fun hu => cl134 p7 hu a0)
    let p9 := fun hu => cl192 hu p8
    let p10 := fun hu => cl431 hu p4 p2 p9
    let p11 := of_not_ne (fun hu => cl18 p10 hu p5)
    let p12 := fun hu => cl216 p11 hu
    let p13 := of_not_ne (fun hu => cl114 hu p12 p4)
    let p14 := fun hu => cl392 p13 hu
    let p15 := of_not_ne (fun hu => cl126 p14 hu p1)
    let p16 := fun hu => cl357 hu p15
    let p17 := fun hu => cl322 p3 hu
    let p18 := of_not_ne (fun hu => cl78 hu p16 p17)
    let p19 := fun hu => cl209 hu p18
    let p20 := fun hu => cl348 hu p8
    let p21 := fun hu => cl346 hu a1
    let p22 := of_not_ne (fun hu => cl70 hu p20 p21)
    let p23 := fun hu => cl341 p22 hu
    let p24 := fun hu => cl351 hu p15
    let p25 := of_not_ne (fun hu => cl74 p23 p24 hu)
    let p26 := fun hu => cl208 hu p25
    cl14 p19 a2 p26
  have cl493 : col 3 = 0 → col 14 = 2 → col 31 ≠ 2 → col 4 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl203 a0 hu
    let p1 := of_not_ne (fun hu => cl54 p0 hu a4)
    let p2 := fun hu => cl318 p1 hu
    let p3 := fun hu => cl485 hu
    let p4 := of_not_ne (fun hu => cl166 hu p2 p3)
    let p5 := fun hu => cl218 hu p4
    let p6 := of_not_ne (fun hu => cl18 p5 hu a3)
    let p7 := fun hu => cl209 a0 hu
    let p8 := fun hu => cl322 a1 hu
    let p9 := of_not_ne (fun hu => cl78 p7 hu p8)
    let p10 := fun hu => cl357 p9 hu
    let p11 := of_not_ne (fun hu => cl126 hu p10 a2)
    let p12 := fun hu => cl392 hu p11
    let p13 := fun hu => cl331 a1 hu
    let p14 := of_not_ne (fun hu => cl114 p12 hu p13)
    cl216 p6 p14
  have cl494 : col 18 = 1 → col 28 ≠ 2 → col 11 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl354 a0 hu
    let p1 := fun hu => cl485 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl218 hu p2
    let p4 := fun hu => cl214 hu a2
    let p5 := of_not_ne (fun hu => cl18 p3 hu p4)
    let p6 := fun hu => cl351 a0 hu
    let p7 := fun hu => cl307 a2 hu
    let p8 := of_not_ne (fun hu => cl126 hu p6 p7)
    let p9 := fun hu => cl392 hu p8
    let p10 := of_not_ne (fun hu => cl114 p9 hu a1)
    cl216 p5 p10
  have cl495 : col 14 = 2 → col 11 = 2 → col 13 ≠ 2 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl331 a0 hu
    let p1 := fun hu => cl494 hu p0 a1
    let p2 := fun hu => cl307 a1 hu
    let p3 := fun hu => cl214 hu a1
    let p4 := fun hu => cl493 hu a0 p2 p3 a2
    let p5 := of_not_ne (fun hu => cl14 p4 a3 hu)
    let p6 := fun hu => cl208 p5 hu
    let p7 := of_not_ne (fun hu => cl74 hu p1 p6)
    let p8 := fun hu => cl350 p7 hu
    let p9 := of_not_ne (fun hu => cl126 p8 hu p2)
    let p10 := fun hu => cl393 hu p9
    let p11 := of_not_ne (fun hu => cl450 a0 p10 hu p3)
    let p12 := fun hu => cl353 p7 hu
    let p13 := fun hu => cl485 hu
    let p14 := of_not_ne (fun hu => cl166 p12 hu p13)
    let p15 := fun hu => cl219 hu p14
    let p16 := of_not_ne (fun hu => cl18 hu p15 p3)
    cl185 p11 p16
  have cl496 : col 29 = 2 → col 3 ≠ 1 → col 14 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl489 hu a0 a1 a2)
    let p1 := fun hu => cl316 hu a0
    let p2 := fun hu => cl495 hu p0 p1 a1
    let p3 := of_not_ne (fun hu => cl58 hu a2 p2)
    let p4 := fun hu => cl188 hu p3
    let p5 := of_not_ne (fun hu => cl492 hu a0 a1 a2)
    let p6 := fun hu => cl193 hu p5
    let p7 := of_not_ne (fun hu => cl6 p4 hu p6)
    let p8 := fun hu => cl186 p7 hu
    let p9 := fun hu => cl214 hu p0
    let p10 := of_not_ne (fun hu => cl18 hu p8 p9)
    let p11 := fun hu => cl218 p10 hu
    let p12 := fun hu => cl485 hu
    let p13 := of_not_ne (fun hu => cl166 p11 hu p12)
    let p14 := fun hu => cl354 hu p13
    let p15 := fun hu => cl318 hu p13
    let p16 := of_not_ne (fun hu => cl54 hu p15 p1)
    let p17 := fun hu => cl203 hu p16
    let p18 := of_not_ne (fun hu => cl14 p17 a1 hu)
    let p19 := fun hu => cl208 p18 hu
    let p20 := of_not_ne (fun hu => cl74 hu p14 p19)
    let p21 := fun hu => cl320 p3 hu
    let p22 := fun hu => cl440 hu p21 a1 p19
    let p23 := fun hu => cl307 p0 hu
    let p24 := of_not_ne (fun hu => cl126 hu p22 p23)
    cl350 p20 p24
  have cl497 : col 41 = 1 → col 31 = 0 → col 29 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl305 hu a1
    let p1 := fun hu => cl314 hu a2
    let p2 := fun hu => cl318 hu a0
    let p3 := of_not_ne (fun hu => cl54 p1 p2 hu)
    let p4 := fun hu => cl301 hu p3
    let p5 := of_not_ne (fun hu => cl46 p0 hu p4)
    let p6 := fun hu => cl344 hu a2
    let p7 := fun hu => cl350 hu a1
    let p8 := fun hu => cl354 hu a0
    let p9 := of_not_ne (fun hu => cl74 p7 p8 hu)
    let p10 := fun hu => cl343 hu p9
    let p11 := of_not_ne (fun hu => cl70 p6 hu p10)
    cl303 p5 p11
  have cl498 : col 4 = 1 → col 1 ≠ 0 → col 33 ≠ 0 → col 11 ≠ 0 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl213 a0 hu
    let p1 := of_not_ne (fun hu => cl46 a3 p0 hu)
    let p2 := fun hu => cl304 p1 hu
    let p3 := of_not_ne (fun hu => cl70 a4 hu p2)
    let p4 := fun hu => cl186 hu a0
    let p5 := of_not_ne (fun hu => cl6 a1 p4 hu)
    let p6 := fun hu => cl193 p5 hu
    let p7 := of_not_ne (fun hu => cl134 a2 hu p6)
    cl348 p3 p7
  have cl499 : col 1 ≠ 0 → col 33 ≠ 0 → col 4 ≠ 0 → col 11 ≠ 0 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl498 hu a0 a1 a3 a4
    let p1 := of_not_ne (fun hu => cl18 a2 p0 hu)
    let p2 := fun hu => cl214 p1 hu
    let p3 := of_not_ne (fun hu => cl46 a3 hu p2)
    let p4 := fun hu => cl303 p3 hu
    let p5 := of_not_ne (fun hu => cl70 a4 p4 hu)
    let p6 := fun hu => cl187 hu p1
    let p7 := of_not_ne (fun hu => cl6 a0 hu p6)
    let p8 := fun hu => cl192 p7 hu
    let p9 := of_not_ne (fun hu => cl134 a1 p8 hu)
    cl349 p5 p9
  have cl500 : col 31 = 0 → col 29 = 0 → col 14 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl305 hu a0
    let p1 := fun hu => cl497 hu a0 a1
    let p2 := fun hu => cl485 hu
    let p3 := of_not_ne (fun hu => cl166 hu p1 p2)
    let p4 := fun hu => cl218 hu p3
    let p5 := fun hu => cl392 hu a0
    let p6 := fun hu => cl404 hu p3
    let p7 := fun hu => cl344 hu a1
    let p8 := of_not_ne (fun hu => cl499 hu p6 p4 p0 p7)
    let p9 := fun hu => cl188 p8 hu
    let p10 := of_not_ne (fun hu => cl58 p9 a2 hu)
    let p11 := fun hu => cl331 p10 hu
    let p12 := of_not_ne (fun hu => cl114 p5 hu p11)
    let p13 := fun hu => cl216 hu p12
    let p14 := of_not_ne (fun hu => cl18 p4 p13 hu)
    let p15 := fun hu => cl214 p14 hu
    let p16 := of_not_ne (fun hu => cl46 p0 hu p15)
    let p17 := fun hu => cl386 hu a1
    let p18 := fun hu => cl328 p10 hu
    let p19 := of_not_ne (fun hu => cl110 p17 hu p18)
    let p20 := fun hu => cl390 p19 hu
    let p21 := of_not_ne (fun hu => cl134 p6 p20 hu)
    let p22 := fun hu => cl349 hu p21
    let p23 := of_not_ne (fun hu => cl70 p7 hu p22)
    cl303 p16 p23
  have cl501 : col 41 = 0 → col 4 ≠ 0 → col 31 = 1 → col 0 = 1 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl171 a3 hu
    let p1 := fun hu => cl353 hu a0
    let p2 := fun hu => cl351 hu a2
    let p3 := of_not_ne (fun hu => cl74 p1 p2 hu)
    let p4 := fun hu => cl208 hu p3
    let p5 := of_not_ne (fun hu => cl14 hu p0 p4)
    let p6 := fun hu => cl209 p5 hu
    let p7 := fun hu => cl357 hu a2
    let p8 := of_not_ne (fun hu => cl78 p6 p7 hu)
    let p9 := fun hu => cl322 hu p8
    let p10 := of_not_ne (fun hu => cl58 hu a4 p9)
    let p11 := fun hu => cl188 hu p10
    let p12 := fun hu => cl404 hu a0
    let p13 := fun hu => cl183 a3 hu
    let p14 := fun hu => cl496 hu p0 a4
    let p15 := of_not_ne (fun hu => cl118 hu p13 p14)
    let p16 := fun hu => cl344 hu p15
    let p17 := fun hu => cl343 hu p3
    let p18 := of_not_ne (fun hu => cl70 p16 hu p17)
    let p19 := fun hu => cl348 p18 hu
    let p20 := of_not_ne (fun hu => cl134 p12 p19 hu)
    let p21 := fun hu => cl193 hu p20
    let p22 := of_not_ne (fun hu => cl6 p11 hu p21)
    let p23 := fun hu => cl186 p22 hu
    let p24 := fun hu => cl329 p10 hu
    let p25 := fun hu => cl393 hu a2
    let p26 := of_not_ne (fun hu => cl114 p24 p25 hu)
    let p27 := fun hu => cl217 hu p26
    cl18 a1 p23 p27
  have cl502 : col 4 ≠ 0 → col 31 = 1 → col 0 = 1 → col 14 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl393 hu a1
    let p1 := fun hu => cl501 hu a0 a1 a2 a3
    let p2 := fun hu => cl472 a2 a3 hu
    let p3 := of_not_ne (fun hu => cl166 p1 hu p2)
    let p4 := fun hu => cl219 hu p3
    let p5 := of_not_ne (fun hu => cl18 a0 p4 hu)
    let p6 := fun hu => cl217 p5 hu
    let p7 := of_not_ne (fun hu => cl114 hu p0 p6)
    let p8 := fun hu => cl329 hu p7
    let p9 := of_not_ne (fun hu => cl58 p8 a3 hu)
    let p10 := fun hu => cl171 a2 hu
    let p11 := fun hu => cl183 a2 hu
    let p12 := fun hu => cl496 hu p10 a3
    let p13 := of_not_ne (fun hu => cl118 hu p11 p12)
    let p14 := fun hu => cl314 hu p13
    let p15 := fun hu => cl318 hu p3
    let p16 := of_not_ne (fun hu => cl54 p14 p15 hu)
    let p17 := fun hu => cl205 hu p16
    let p18 := of_not_ne (fun hu => cl14 hu p10 p17)
    let p19 := fun hu => cl209 p18 hu
    let p20 := fun hu => cl357 hu a1
    let p21 := of_not_ne (fun hu => cl78 p19 p20 hu)
    cl322 p9 p21
  have cl503 : col 31 = 1 → col 0 = 1 → col 14 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl183 a1 hu
    let p1 := fun hu => cl171 a1 hu
    let p2 := fun hu => cl496 hu p1 a2
    let p3 := of_not_ne (fun hu => cl118 hu p0 p2)
    let p4 := fun hu => cl314 hu p3
    let p5 := of_not_ne (fun hu => cl502 hu a0 a1 a2)
    let p6 := fun hu => cl218 p5 hu
    let p7 := fun hu => cl472 a1 a2 hu
    let p8 := of_not_ne (fun hu => cl166 p6 hu p7)
    let p9 := fun hu => cl318 hu p8
    let p10 := fun hu => cl212 p5 hu
    let p11 := fun hu => cl306 hu a0
    let p12 := of_not_ne (fun hu => cl46 p10 p11 hu)
    let p13 := fun hu => cl301 p12 hu
    cl54 p4 p9 p13
  have cl504 : col 41 = 1 → col 18 ≠ 2 → col 13 ≠ 0 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl354 hu a0
    let p1 := of_not_ne (fun hu => cl74 hu p0 a1)
    let p2 := fun hu => cl206 hu p1
    let p3 := fun hu => cl318 hu a0
    let p4 := of_not_ne (fun hu => cl54 a2 p3 hu)
    let p5 := fun hu => cl205 hu p4
    cl14 p2 a3 p5
  have cl505 : col 0 = 1 → col 14 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl183 a0 hu
    let p1 := fun hu => cl171 a0 hu
    let p2 := fun hu => cl496 hu p1 a1
    let p3 := of_not_ne (fun hu => cl118 hu p0 p2)
    let p4 := fun hu => cl500 hu p3 a1
    let p5 := fun hu => cl503 hu a0 a1
    let p6 := of_not_ne (fun hu => cl126 p4 p5 hu)
    let p7 := fun hu => cl352 hu p6
    let p8 := fun hu => cl314 hu p3
    let p9 := fun hu => cl504 hu p7 p8 p1
    let p10 := fun hu => cl472 a0 a1 hu
    let p11 := of_not_ne (fun hu => cl166 hu p9 p10)
    let p12 := fun hu => cl218 hu p11
    let p13 := fun hu => cl386 hu p3
    let p14 := fun hu => cl404 hu p11
    let p15 := fun hu => cl344 hu p3
    let p16 := fun hu => cl353 hu p11
    let p17 := of_not_ne (fun hu => cl74 p16 hu p7)
    let p18 := fun hu => cl342 hu p17
    let p19 := of_not_ne (fun hu => cl70 p15 p18 hu)
    let p20 := fun hu => cl349 p19 hu
    let p21 := of_not_ne (fun hu => cl134 p14 hu p20)
    let p22 := fun hu => cl390 hu p21
    let p23 := of_not_ne (fun hu => cl110 p13 p22 hu)
    let p24 := fun hu => cl328 hu p23
    let p25 := of_not_ne (fun hu => cl58 hu a1 p24)
    let p26 := fun hu => cl329 p25 hu
    let p27 := fun hu => cl394 hu p6
    let p28 := of_not_ne (fun hu => cl114 p26 hu p27)
    let p29 := fun hu => cl216 hu p28
    let p30 := fun hu => cl188 hu p25
    let p31 := fun hu => cl192 hu p21
    let p32 := of_not_ne (fun hu => cl6 p30 p31 hu)
    let p33 := fun hu => cl187 p32 hu
    cl18 p12 p29 p33
  have cl506 : col 32 = 2 → col 10 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl397 hu a0
    let p1 := of_not_ne (fun hu => cl451 a1 hu p0)
    let p2 := fun hu => cl428 hu
    let p3 := fun hu => cl403 a0 hu
    let p4 := of_not_ne (fun hu => cl150 hu p2 p3)
    cl266 p1 p4
  have cl507 : col 10 = 2 → col 24 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl324 hu a1
    let p1 := fun hu => cl505 hu p0
    let p2 := fun hu => cl372 a1 hu
    let p3 := fun hu => cl506 hu a0
    let p4 := of_not_ne (fun hu => cl130 hu p2 p3)
    let p5 := fun hu => cl365 hu p4
    let p6 := fun hu => cl424 hu
    let p7 := of_not_ne (fun hu => cl90 p5 p6 hu)
    let p8 := fun hu => cl181 hu p7
    let p9 := of_not_ne (fun hu => cl2 hu p1 p8)
    let p10 := fun hu => cl425 hu
    let p11 := fun hu => cl292 a0 hu
    let p12 := of_not_ne (fun hu => cl94 hu p10 p11)
    let p13 := fun hu => cl368 p12 hu
    let p14 := fun hu => cl417 hu
    let p15 := of_not_ne (fun hu => cl479 a0 hu)
    let p16 := fun hu => cl286 hu p15
    let p17 := of_not_ne (fun hu => cl38 p14 hu p16)
    let p18 := of_not_ne (fun hu => cl471 p9 p13 hu p17)
    let p19 := fun hu => cl408 p18 hu
    let p20 := fun hu => cl427 hu
    let p21 := fun hu => cl385 p15 hu
    let p22 := of_not_ne (fun hu => cl146 hu p20 p21)
    let p23 := fun hu => cl278 hu p22
    let p24 := fun hu => cl276 hu p17
    let p25 := of_not_ne (fun hu => cl34 p23 p24 hu)
    let p26 := fun hu => cl283 p25 hu
    let p27 := of_not_ne (fun hu => cl158 hu p19 p26)
    let p28 := fun hu => cl311 hu p27
    let p29 := fun hu => cl420 hu
    let p30 := fun hu => cl173 p9 hu
    let p31 := fun hu => cl336 hu p18
    let p32 := of_not_ne (fun hu => cl62 p30 p31 hu)
    let p33 := fun hu => cl310 hu p32
    cl50 p28 p29 p33
  have cl508 : col 32 ≠ 2 → col 24 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl507 hu a1
    let p1 := fun hu => cl372 a1 hu
    let p2 := of_not_ne (fun hu => cl130 hu p1 a0)
    let p3 := fun hu => cl395 hu p2
    cl462 p0 a0 p3
  have cl509 : col 39 = 0 → col 26 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl410 a0 hu
    let p2 := fun hu => cl430 hu
    let p3 := of_not_ne (fun hu => cl162 p1 p2 hu)
    let p4 := fun hu => cl289 hu p3
    let p5 := of_not_ne (fun hu => cl38 p0 hu p4)
    let p6 := fun hu => cl285 p5 hu
    let p7 := of_not_ne (fun hu => cl106 hu p6 a1)
    let p8 := fun hu => cl383 p7 hu
    let p9 := fun hu => cl427 hu
    let p10 := fun hu => cl281 hu a0
    let p11 := fun hu => cl276 hu p5
    let p12 := of_not_ne (fun hu => cl34 p10 p11 hu)
    let p13 := fun hu => cl280 p12 hu
    cl146 p8 p9 p13
  have cl510 : col 35 = 1 → col 24 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl507 hu a1
    let p2 := fun hu => cl455 hu p1
    let p3 := fun hu => cl509 hu p2
    let p4 := fun hu => cl408 a0 hu
    let p5 := of_not_ne (fun hu => cl158 p3 p4 hu)
    let p6 := fun hu => cl313 hu p5
    let p7 := of_not_ne (fun hu => cl50 hu p0 p6)
    let p8 := fun hu => cl308 p7 hu
    let p9 := fun hu => cl336 hu a0
    let p10 := fun hu => cl424 hu
    let p11 := of_not_ne (fun hu => cl508 hu a1)
    let p12 := fun hu => cl367 hu p11
    let p13 := of_not_ne (fun hu => cl90 hu p10 p12)
    let p14 := fun hu => cl179 hu p13
    let p15 := fun hu => cl324 hu a1
    let p16 := fun hu => cl505 hu p15
    let p17 := of_not_ne (fun hu => cl2 p14 p16 hu)
    let p18 := fun hu => cl175 p17 hu
    cl62 p8 p9 p18
  have cl511 : col 24 = 1 → False := fun a0 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl419 hu
    let p2 := fun hu => cl423 hu
    let p3 := fun hu => cl424 hu
    let p4 := of_not_ne (fun hu => cl508 hu a0)
    let p5 := fun hu => cl367 hu p4
    let p6 := of_not_ne (fun hu => cl90 hu p3 p5)
    let p7 := fun hu => cl179 hu p6
    let p8 := fun hu => cl324 hu a0
    let p9 := fun hu => cl505 hu p8
    let p10 := of_not_ne (fun hu => cl2 p7 p9 hu)
    let p11 := fun hu => cl178 p10 hu
    let p12 := of_not_ne (fun hu => cl86 hu p2 p11)
    let p13 := fun hu => cl362 p12 hu
    let p14 := fun hu => cl510 hu a0
    let p15 := of_not_ne (fun hu => cl142 p13 p14 hu)
    let p16 := fun hu => cl274 hu p15
    let p17 := of_not_ne (fun hu => cl30 hu p1 p16)
    let p18 := fun hu => cl269 p17 hu
    let p19 := fun hu => cl507 hu a0
    let p20 := fun hu => cl455 hu p19
    let p21 := fun hu => cl509 hu p20
    let p22 := fun hu => cl409 p15 hu
    let p23 := of_not_ne (fun hu => cl158 p21 hu p22)
    let p24 := fun hu => cl282 hu p23
    let p25 := of_not_ne (fun hu => cl34 p18 p24 hu)
    let p26 := fun hu => cl280 p25 hu
    let p27 := of_not_ne (fun hu => cl146 hu p0 p26)
    let p28 := fun hu => cl383 hu p27
    let p29 := fun hu => cl417 hu
    let p30 := fun hu => cl277 p25 hu
    let p31 := of_not_ne (fun hu => cl38 p29 hu p30)
    let p32 := fun hu => cl285 p31 hu
    cl106 p28 p32 p20
  have cl512 : col 15 = 0 → col 39 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl511 hu
    let p2 := fun hu => cl478 hu p1 a1
    let p3 := of_not_ne (fun hu => cl480 a0 hu p2 a1)
    let p4 := fun hu => cl280 p3 hu
    let p5 := of_not_ne (fun hu => cl146 hu p0 p4)
    let p6 := fun hu => cl383 hu p5
    let p7 := fun hu => cl417 hu
    let p8 := fun hu => cl277 p3 hu
    let p9 := of_not_ne (fun hu => cl38 p7 hu p8)
    let p10 := fun hu => cl285 p9 hu
    let p11 := of_not_ne (fun hu => cl106 p6 p10 hu)
    let p12 := of_not_ne (fun hu => cl455 p11 hu)
    let p13 := fun hu => cl332 a0 hu
    let p14 := fun hu => cl422 hu
    let p15 := of_not_ne (fun hu => cl82 p13 p14 hu)
    let p16 := fun hu => cl361 p15 hu
    let p17 := of_not_ne (fun hu => cl98 hu p1 p16)
    let p18 := fun hu => cl374 p17 hu
    let p19 := fun hu => cl429 hu
    let p20 := of_not_ne (fun hu => cl154 p18 p19 hu)
    let p21 := fun hu => cl400 hu p20
    let p22 := of_not_ne (fun hu => cl451 p12 hu p21)
    let p23 := fun hu => cl371 p17 hu
    let p24 := fun hu => cl506 hu p12
    let p25 := of_not_ne (fun hu => cl130 p23 hu p24)
    let p26 := fun hu => cl396 hu p25
    let p27 := of_not_ne (fun hu => cl122 hu p26 p21)
    cl263 p22 p27
  have cl513 : col 31 = 2 → col 41 = 0 → col 14 ≠ 2 → col 29 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl353 hu a1
    let p1 := fun hu => cl352 hu a0
    let p2 := of_not_ne (fun hu => cl74 p0 hu p1)
    let p3 := fun hu => cl342 hu p2
    let p4 := fun hu => cl404 hu a1
    let p5 := fun hu => cl207 hu p2
    let p6 := of_not_ne (fun hu => cl14 hu p5 a4)
    let p7 := fun hu => cl209 p6 hu
    let p8 := fun hu => cl128 hu a0
    let p9 := of_not_ne (fun hu => cl460 p7 p8 p5 hu p1)
    let p10 := fun hu => cl321 hu p9
    let p11 := of_not_ne (fun hu => cl58 hu p10 a2)
    let p12 := fun hu => cl188 hu p11
    let p13 := fun hu => cl218 hu a1
    let p14 := fun hu => cl329 p11 hu
    let p15 := fun hu => cl394 hu a0
    let p16 := of_not_ne (fun hu => cl114 p14 hu p15)
    let p17 := fun hu => cl216 hu p16
    let p18 := of_not_ne (fun hu => cl18 p13 p17 hu)
    let p19 := fun hu => cl187 hu p18
    let p20 := of_not_ne (fun hu => cl6 p12 hu p19)
    let p21 := fun hu => cl192 p20 hu
    let p22 := of_not_ne (fun hu => cl134 p4 p21 hu)
    let p23 := fun hu => cl349 hu p22
    let p24 := of_not_ne (fun hu => cl70 hu p3 p23)
    let p25 := fun hu => cl344 p24 hu
    let p26 := fun hu => cl326 p11 hu
    let p27 := fun hu => cl391 hu p22
    let p28 := of_not_ne (fun hu => cl110 p26 hu p27)
    let p29 := fun hu => cl387 p28 hu
    cl118 p25 p29 a3
  have cl514 : col 29 = 1 → col 31 = 0 → col 41 = 0 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl404 hu a2
    let p1 := fun hu => cl392 hu a1
    let p2 := fun hu => cl218 hu a2
    let p3 := fun hu => cl305 hu a1
    let p4 := fun hu => cl317 hu a2
    let p5 := fun hu => cl315 hu a0
    let p6 := of_not_ne (fun hu => cl54 p4 p5 hu)
    let p7 := fun hu => cl301 hu p6
    let p8 := of_not_ne (fun hu => cl46 p3 hu p7)
    let p9 := fun hu => cl213 hu p8
    let p10 := of_not_ne (fun hu => cl18 p2 p9 hu)
    let p11 := fun hu => cl217 p10 hu
    let p12 := of_not_ne (fun hu => cl114 p1 hu p11)
    let p13 := fun hu => cl330 hu p12
    let p14 := of_not_ne (fun hu => cl58 hu p13 a3)
    let p15 := fun hu => cl188 hu p14
    let p16 := fun hu => cl187 hu p10
    let p17 := of_not_ne (fun hu => cl6 p15 hu p16)
    let p18 := fun hu => cl192 p17 hu
    let p19 := fun hu => cl326 p14 hu
    let p20 := fun hu => cl387 hu a0
    let p21 := of_not_ne (fun hu => cl110 p19 p20 hu)
    let p22 := fun hu => cl391 p21 hu
    cl134 p0 p18 p22
  have cl515 : col 18 ≠ 2 → col 19 ≠ 0 → col 3 ≠ 1 → col 31 ≠ 2 → col 41 = 0 → col 14 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl218 hu a4
    let p1 := fun hu => cl440 hu a1 a2 a0
    let p2 := of_not_ne (fun hu => cl126 hu p1 a3)
    let p3 := fun hu => cl305 hu p2
    let p4 := fun hu => cl514 hu p2 a4 a5
    let p5 := of_not_ne (fun hu => cl118 hu p4 a6)
    let p6 := fun hu => cl344 hu p5
    let p7 := fun hu => cl353 hu a4
    let p8 := of_not_ne (fun hu => cl74 p7 hu a0)
    let p9 := fun hu => cl342 hu p8
    let p10 := of_not_ne (fun hu => cl70 p6 p9 hu)
    let p11 := fun hu => cl304 hu p10
    let p12 := of_not_ne (fun hu => cl46 p3 hu p11)
    let p13 := fun hu => cl213 hu p12
    let p14 := fun hu => cl392 hu p2
    let p15 := of_not_ne (fun hu => cl500 p2 p5 hu)
    let p16 := fun hu => cl330 p15 hu
    let p17 := of_not_ne (fun hu => cl114 p14 p16 hu)
    let p18 := fun hu => cl217 hu p17
    cl18 p0 p13 p18
  have cl516 : col 29 = 0 → col 17 ≠ 2 → col 31 ≠ 2 → col 33 ≠ 0 → col 4 ≠ 0 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl386 hu a0
    let p1 := fun hu => cl344 hu a0
    let p2 := of_not_ne (fun hu => cl70 p1 hu a1)
    let p3 := fun hu => cl348 p2 hu
    let p4 := of_not_ne (fun hu => cl134 a3 p3 hu)
    let p5 := fun hu => cl391 hu p4
    let p6 := of_not_ne (fun hu => cl110 p0 hu p5)
    let p7 := fun hu => cl327 hu p6
    let p8 := of_not_ne (fun hu => cl58 hu p7 a5)
    let p9 := fun hu => cl188 hu p8
    let p10 := fun hu => cl193 hu p4
    let p11 := of_not_ne (fun hu => cl6 p9 hu p10)
    let p12 := fun hu => cl186 p11 hu
    let p13 := fun hu => cl329 p8 hu
    let p14 := fun hu => cl500 hu a0 p7
    let p15 := of_not_ne (fun hu => cl126 p14 hu a2)
    let p16 := fun hu => cl393 hu p15
    let p17 := of_not_ne (fun hu => cl114 p13 p16 hu)
    let p18 := fun hu => cl217 hu p17
    cl18 a4 p12 p18
  have cl517 : col 17 ≠ 2 → col 31 ≠ 2 → col 41 = 0 → col 14 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl404 hu a2
    let p1 := fun hu => cl218 hu a2
    let p2 := fun hu => cl516 hu a0 a1 p0 p1 a3
    let p3 := of_not_ne (fun hu => cl118 p2 hu a4)
    let p4 := fun hu => cl345 hu p3
    let p5 := of_not_ne (fun hu => cl70 hu p4 a0)
    let p6 := fun hu => cl302 hu p5
    let p7 := fun hu => cl514 p3 hu a2 a3
    let p8 := of_not_ne (fun hu => cl126 p7 hu a1)
    let p9 := fun hu => cl306 hu p8
    let p10 := fun hu => cl317 hu a2
    let p11 := fun hu => cl315 hu p3
    let p12 := of_not_ne (fun hu => cl54 p10 p11 hu)
    let p13 := fun hu => cl301 hu p12
    cl46 p6 p9 p13
  have cl518 : col 41 = 0 → col 14 ≠ 2 → col 29 ≠ 2 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl353 hu a0
    let p1 := fun hu => cl513 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => cl517 hu p1 a0 a1 a2)
    let p3 := fun hu => cl343 p2 hu
    let p4 := of_not_ne (fun hu => cl74 p0 hu p3)
    let p5 := fun hu => cl207 hu p4
    let p6 := of_not_ne (fun hu => cl14 hu p5 a3)
    let p7 := of_not_ne (fun hu => cl515 p3 hu p5 p1 a0 a1 a2)
    cl209 p6 p7
  have cl519 : col 17 = 2 → col 31 = 1 → col 33 ≠ 1 → col 4 ≠ 1 → col 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl393 hu a1
    let p1 := fun hu => cl306 hu a1
    let p2 := fun hu => cl304 hu a0
    let p3 := of_not_ne (fun hu => cl46 hu p1 p2)
    let p4 := fun hu => cl212 hu p3
    let p5 := of_not_ne (fun hu => cl18 p4 a3 hu)
    let p6 := fun hu => cl217 p5 hu
    let p7 := of_not_ne (fun hu => cl114 hu p0 p6)
    let p8 := fun hu => cl329 hu p7
    let p9 := fun hu => cl349 a0 hu
    let p10 := of_not_ne (fun hu => cl134 hu a2 p9)
    let p11 := fun hu => cl191 hu p10
    let p12 := fun hu => cl187 hu p5
    let p13 := of_not_ne (fun hu => cl6 p11 hu p12)
    let p14 := fun hu => cl189 p13 hu
    cl58 p8 p14 a4
  have cl520 : col 18 = 0 → col 31 ≠ 2 → col 33 ≠ 1 → col 13 ≠ 1 → col 4 ≠ 1 → col 14 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl350 a0 hu
    let p1 := of_not_ne (fun hu => cl126 p0 hu a1)
    let p2 := fun hu => cl393 hu p1
    let p3 := fun hu => cl306 hu p1
    let p4 := fun hu => cl341 hu a0
    let p5 := fun hu => cl519 hu p1 a2 a4 a5
    let p6 := of_not_ne (fun hu => cl70 p4 hu p5)
    let p7 := fun hu => cl345 p6 hu
    let p8 := of_not_ne (fun hu => cl118 hu p7 a6)
    let p9 := fun hu => cl314 hu p8
    let p10 := of_not_ne (fun hu => cl54 p9 a3 hu)
    let p11 := fun hu => cl301 hu p10
    let p12 := of_not_ne (fun hu => cl46 hu p3 p11)
    let p13 := fun hu => cl212 hu p12
    let p14 := of_not_ne (fun hu => cl18 p13 a4 hu)
    let p15 := fun hu => cl217 p14 hu
    let p16 := of_not_ne (fun hu => cl114 hu p2 p15)
    let p17 := fun hu => cl329 hu p16
    let p18 := of_not_ne (fun hu => cl516 p8 p5 a1 hu p13 a5)
    let p19 := fun hu => cl191 hu p18
    let p20 := fun hu => cl187 hu p14
    let p21 := of_not_ne (fun hu => cl6 p19 hu p20)
    let p22 := fun hu => cl189 p21 hu
    cl58 p17 p22 a5
  have cl521 : col 4 ≠ 0 → col 31 = 1 → col 17 ≠ 2 → col 31 ≠ 2 → col 4 ≠ 1 → col 14 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl306 hu a1
    let p1 := of_not_ne (fun hu => cl18 a0 a4 hu)
    let p2 := fun hu => cl214 p1 hu
    let p3 := of_not_ne (fun hu => cl46 hu p0 p2)
    let p4 := fun hu => cl302 p3 hu
    let p5 := of_not_ne (fun hu => cl70 p4 hu a2)
    let p6 := fun hu => cl345 p5 hu
    let p7 := of_not_ne (fun hu => cl118 hu p6 a6)
    let p8 := fun hu => cl393 hu a1
    let p9 := fun hu => cl217 p1 hu
    let p10 := of_not_ne (fun hu => cl114 hu p8 p9)
    let p11 := fun hu => cl329 hu p10
    let p12 := of_not_ne (fun hu => cl58 p11 hu a5)
    let p13 := fun hu => cl189 hu p12
    let p14 := fun hu => cl187 hu p1
    let p15 := of_not_ne (fun hu => cl6 hu p13 p14)
    let p16 := fun hu => cl191 p15 hu
    cl516 p7 a2 a3 p16 a0 a5
  have cl522 : col 31 = 1 → col 17 ≠ 2 → col 31 ≠ 2 → col 33 ≠ 1 → col 13 ≠ 1 → col 4 ≠ 1 → col 14 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl521 hu a0 a1 a2 a5 a6 a7)
    let p1 := fun hu => cl212 p0 hu
    let p2 := fun hu => cl306 hu a0
    let p3 := of_not_ne (fun hu => cl46 p1 p2 hu)
    let p4 := fun hu => cl301 p3 hu
    let p5 := of_not_ne (fun hu => cl54 hu a4 p4)
    let p6 := fun hu => cl314 p5 hu
    let p7 := of_not_ne (fun hu => cl118 p6 hu a7)
    let p8 := fun hu => cl387 hu p7
    let p9 := fun hu => cl345 hu p7
    let p10 := of_not_ne (fun hu => cl70 hu p9 a1)
    let p11 := fun hu => cl347 p10 hu
    let p12 := of_not_ne (fun hu => cl134 p11 a3 hu)
    let p13 := fun hu => cl391 hu p12
    let p14 := of_not_ne (fun hu => cl110 hu p8 p13)
    let p15 := fun hu => cl326 hu p14
    let p16 := fun hu => cl185 hu p0
    let p17 := fun hu => cl193 hu p12
    let p18 := of_not_ne (fun hu => cl6 p16 hu p17)
    let p19 := fun hu => cl189 p18 hu
    cl58 p15 p19 a6
  have cl523 : col 31 ≠ 2 → col 41 = 1 → col 14 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl405 hu a1
    let p1 := fun hu => cl318 hu a1
    let p2 := fun hu => cl219 hu a1
    let p3 := fun hu => cl520 hu a0 p0 p1 p2 a2 a3
    let p4 := fun hu => cl354 hu a1
    let p5 := of_not_ne (fun hu => cl74 p3 p4 hu)
    let p6 := fun hu => cl343 hu p5
    let p7 := fun hu => cl522 hu p6 a0 p0 p1 p2 a2 a3
    let p8 := of_not_ne (fun hu => cl126 hu p7 a0)
    let p9 := fun hu => cl497 a1 p8 hu
    let p10 := of_not_ne (fun hu => cl118 p9 hu a3)
    let p11 := fun hu => cl387 hu p10
    let p12 := fun hu => cl345 hu p10
    let p13 := of_not_ne (fun hu => cl70 hu p12 p6)
    let p14 := fun hu => cl347 p13 hu
    let p15 := of_not_ne (fun hu => cl134 p14 p0 hu)
    let p16 := fun hu => cl391 hu p15
    let p17 := of_not_ne (fun hu => cl110 hu p11 p16)
    let p18 := fun hu => cl326 hu p17
    let p19 := of_not_ne (fun hu => cl58 p18 hu a2)
    let p20 := fun hu => cl189 hu p19
    let p21 := fun hu => cl193 hu p15
    let p22 := of_not_ne (fun hu => cl6 hu p20 p21)
    let p23 := fun hu => cl185 p22 hu
    let p24 := fun hu => cl392 hu p8
    let p25 := fun hu => cl330 p19 hu
    let p26 := of_not_ne (fun hu => cl114 p24 p25 hu)
    let p27 := fun hu => cl217 hu p26
    cl18 p23 p2 p27
  have cl524 : col 14 ≠ 2 → col 3 ≠ 2 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl518 hu a0 a2 a1
    let p1 := fun hu => cl485 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl354 hu p2
    let p4 := of_not_ne (fun hu => cl523 hu p2 a0 a2)
    let p5 := fun hu => cl352 hu p4
    let p6 := of_not_ne (fun hu => cl74 hu p3 p5)
    let p7 := fun hu => cl206 hu p6
    let p8 := of_not_ne (fun hu => cl14 p7 hu a1)
    let p9 := fun hu => cl210 p8 hu
    let p10 := fun hu => cl358 hu p4
    let p11 := of_not_ne (fun hu => cl78 hu p9 p10)
    let p12 := fun hu => cl320 hu p11
    let p13 := of_not_ne (fun hu => cl58 p12 hu a0)
    let p14 := fun hu => cl327 p13 hu
    let p15 := fun hu => cl189 hu p13
    let p16 := fun hu => cl394 hu p4
    let p17 := fun hu => cl431 hu p16 p12 p15
    let p18 := fun hu => cl219 hu p2
    let p19 := of_not_ne (fun hu => cl18 p17 p18 hu)
    let p20 := fun hu => cl187 hu p19
    let p21 := of_not_ne (fun hu => cl6 hu p15 p20)
    let p22 := fun hu => cl191 p21 hu
    let p23 := fun hu => cl405 hu p2
    let p24 := of_not_ne (fun hu => cl134 p22 p23 hu)
    let p25 := fun hu => cl391 hu p24
    let p26 := of_not_ne (fun hu => cl110 hu p14 p25)
    let p27 := fun hu => cl386 p26 hu
    let p28 := fun hu => cl341 hu p6
    let p29 := fun hu => cl349 hu p24
    let p30 := of_not_ne (fun hu => cl70 p28 hu p29)
    let p31 := fun hu => cl345 p30 hu
    cl118 p27 p31 a2
  have cl525 : col 10 = 2 → col 0 ≠ 1 → col 35 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl292 a0 hu
    let p2 := of_not_ne (fun hu => cl94 hu p0 p1)
    let p3 := fun hu => cl368 p2 hu
    let p4 := fun hu => cl424 hu
    let p5 := fun hu => cl417 hu
    let p6 := of_not_ne (fun hu => cl479 a0 hu)
    let p7 := fun hu => cl286 hu p6
    let p8 := of_not_ne (fun hu => cl38 p5 hu p7)
    let p9 := fun hu => cl471 hu p3 a2 p8
    let p10 := of_not_ne (fun hu => cl2 p9 a1 hu)
    let p11 := fun hu => cl181 p10 hu
    let p12 := of_not_ne (fun hu => cl90 hu p4 p11)
    let p13 := fun hu => cl365 p12 hu
    let p14 := fun hu => cl506 hu a0
    let p15 := of_not_ne (fun hu => cl130 p13 hu p14)
    let p16 := fun hu => cl396 hu p15
    let p17 := of_not_ne (fun hu => cl122 p3 p16 hu)
    let p18 := fun hu => cl507 a0 hu
    let p19 := fun hu => cl172 p10 hu
    let p20 := fun hu => cl184 p10 hu
    let p21 := of_not_ne (fun hu => cl524 hu p19 p20)
    let p22 := fun hu => cl325 p21 hu
    let p23 := of_not_ne (fun hu => cl98 hu p18 p22)
    let p24 := fun hu => cl374 p23 hu
    let p25 := fun hu => cl429 hu
    let p26 := of_not_ne (fun hu => cl154 p24 p25 hu)
    cl400 p17 p26
  have cl526 : col 29 ≠ 2 → col 14 ≠ 2 → col 14 ≠ 0 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl58 a2 hu a1)
    let p1 := fun hu => cl189 hu p0
    let p2 := of_not_ne (fun hu => cl524 a1 hu a0)
    let p3 := fun hu => cl172 hu p2
    let p4 := of_not_ne (fun hu => cl2 hu a3 p3)
    let p5 := fun hu => cl182 p4 hu
    let p6 := of_not_ne (fun hu => cl118 p5 hu a0)
    let p7 := fun hu => cl315 hu p6
    let p8 := fun hu => cl205 p2 hu
    let p9 := of_not_ne (fun hu => cl54 hu p7 p8)
    let p10 := fun hu => cl317 p9 hu
    let p11 := fun hu => cl483 p0 hu
    let p12 := of_not_ne (fun hu => cl166 p10 hu p11)
    let p13 := of_not_ne (fun hu => cl523 hu p12 a1 a0)
    let p14 := fun hu => cl394 hu p13
    let p15 := fun hu => cl431 hu p14 a2 p1
    let p16 := fun hu => cl219 hu p12
    let p17 := of_not_ne (fun hu => cl18 p15 p16 hu)
    let p18 := fun hu => cl187 hu p17
    let p19 := of_not_ne (fun hu => cl6 hu p1 p18)
    let p20 := fun hu => cl405 hu p12
    let p21 := fun hu => cl354 hu p12
    let p22 := fun hu => cl208 p2 hu
    let p23 := of_not_ne (fun hu => cl74 hu p21 p22)
    let p24 := fun hu => cl341 hu p23
    let p25 := fun hu => cl345 hu p6
    let p26 := of_not_ne (fun hu => cl70 p24 p25 hu)
    let p27 := fun hu => cl349 p26 hu
    let p28 := of_not_ne (fun hu => cl134 hu p20 p27)
    cl191 p19 p28
  have cl527 : col 11 = 0 → col 3 = 2 → col 29 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl208 a1 hu
    let p1 := fun hu => cl299 a0 hu
    let p2 := fun hu => cl17 hu a1
    let p3 := fun hu => cl504 hu p0 p1 p2
    let p4 := fun hu => cl485 hu
    let p5 := of_not_ne (fun hu => cl166 hu p3 p4)
    let p6 := fun hu => cl353 hu p5
    let p7 := fun hu => cl120 hu a2
    let p8 := fun hu => cl205 a1 hu
    let p9 := of_not_ne (fun hu => cl432 a0 p7 hu p8)
    let p10 := fun hu => cl342 p9 hu
    cl74 p6 p10 p0
  have cl528 : col 3 = 2 → col 33 ≠ 0 → col 29 = 2 → col 19 ≠ 1 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl211 a0 hu
    let p1 := of_not_ne (fun hu => cl78 hu a3 p0)
    let p2 := fun hu => cl356 p1 hu
    let p3 := fun hu => cl527 hu a0 a2
    let p4 := fun hu => cl17 hu a0
    let p5 := fun hu => cl488 hu a2 p4
    let p6 := of_not_ne (fun hu => cl46 p3 p5 hu)
    let p7 := fun hu => cl307 p6 hu
    let p8 := of_not_ne (fun hu => cl126 p2 hu p7)
    let p9 := fun hu => cl351 hu p8
    let p10 := fun hu => cl208 a0 hu
    let p11 := of_not_ne (fun hu => cl74 hu p9 p10)
    let p12 := fun hu => cl353 p11 hu
    let p13 := fun hu => cl485 hu
    let p14 := of_not_ne (fun hu => cl166 p12 hu p13)
    let p15 := fun hu => cl219 hu p14
    let p16 := fun hu => cl214 hu p6
    let p17 := of_not_ne (fun hu => cl18 hu p15 p16)
    let p18 := fun hu => cl185 hu p17
    let p19 := fun hu => cl341 hu p11
    let p20 := fun hu => cl346 hu a2
    let p21 := of_not_ne (fun hu => cl70 p19 hu p20)
    let p22 := fun hu => cl348 p21 hu
    let p23 := of_not_ne (fun hu => cl134 a1 p22 hu)
    let p24 := fun hu => cl193 hu p23
    cl6 p18 a4 p24
  have cl529 : col 14 ≠ 2 → col 14 ≠ 0 → col 0 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl526 hu a0 a1 a2)
    let p1 := fun hu => cl184 hu p0
    let p2 := of_not_ne (fun hu => cl2 hu a2 p1)
    let p3 := fun hu => cl170 p2 hu
    let p4 := of_not_ne (fun hu => cl58 a1 hu a0)
    let p5 := fun hu => cl327 p4 hu
    let p6 := fun hu => cl388 hu p0
    let p7 := of_not_ne (fun hu => cl110 hu p5 p6)
    let p8 := fun hu => cl389 p7 hu
    let p9 := fun hu => cl321 p4 hu
    let p10 := fun hu => cl189 hu p4
    let p11 := fun hu => cl528 hu p8 p0 p9 p10
    let p12 := of_not_ne (fun hu => cl14 p3 hu p11)
    let p13 := fun hu => cl204 p12 hu
    let p14 := fun hu => cl316 hu p0
    let p15 := of_not_ne (fun hu => cl54 hu p13 p14)
    let p16 := fun hu => cl299 hu p15
    let p17 := fun hu => cl317 p15 hu
    let p18 := fun hu => cl483 p4 hu
    let p19 := of_not_ne (fun hu => cl166 p17 hu p18)
    let p20 := fun hu => cl405 hu p19
    let p21 := of_not_ne (fun hu => cl134 p8 p20 hu)
    let p22 := fun hu => cl193 hu p21
    let p23 := of_not_ne (fun hu => cl6 hu p10 p22)
    let p24 := fun hu => cl185 p23 hu
    let p25 := fun hu => cl219 hu p19
    let p26 := of_not_ne (fun hu => cl18 p24 p25 hu)
    let p27 := fun hu => cl214 p26 hu
    let p28 := of_not_ne (fun hu => cl46 p16 hu p27)
    let p29 := fun hu => cl303 p28 hu
    let p30 := fun hu => cl346 hu p0
    let p31 := of_not_ne (fun hu => cl70 hu p29 p30)
    let p32 := fun hu => cl341 p31 hu
    let p33 := fun hu => cl207 p12 hu
    let p34 := fun hu => cl330 p4 hu
    let p35 := fun hu => cl217 p26 hu
    let p36 := of_not_ne (fun hu => cl114 hu p34 p35)
    let p37 := fun hu => cl392 p36 hu
    let p38 := fun hu => cl306 p28 hu
    let p39 := of_not_ne (fun hu => cl126 p37 p38 hu)
    let p40 := fun hu => cl352 hu p39
    cl74 p32 p33 p40
  have cl530 : col 11 = 2 → col 29 = 2 → col 14 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl301 a0 hu
    let p1 := of_not_ne (fun hu => cl495 a2 a0 p0 hu)
    let p2 := fun hu => cl210 p1 hu
    let p3 := fun hu => cl322 a2 hu
    let p4 := of_not_ne (fun hu => cl78 hu p2 p3)
    let p5 := fun hu => cl356 p4 hu
    let p6 := fun hu => cl307 a0 hu
    let p7 := of_not_ne (fun hu => cl126 p5 hu p6)
    let p8 := fun hu => cl393 hu p7
    let p9 := fun hu => cl214 hu a0
    let p10 := of_not_ne (fun hu => cl450 a2 p8 hu p9)
    let p11 := fun hu => cl204 p1 hu
    let p12 := of_not_ne (fun hu => cl54 hu p11 p0)
    let p13 := fun hu => cl317 p12 hu
    let p14 := fun hu => cl485 hu
    let p15 := of_not_ne (fun hu => cl166 p13 hu p14)
    let p16 := fun hu => cl219 hu p15
    let p17 := of_not_ne (fun hu => cl18 hu p16 p9)
    cl185 p10 p17
  have cl531 : col 29 = 2 → col 14 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl61 hu a1
    let p1 := of_not_ne (fun hu => cl496 a0 hu p0)
    let p2 := fun hu => cl204 p1 hu
    let p3 := fun hu => cl316 hu a0
    let p4 := of_not_ne (fun hu => cl54 hu p2 p3)
    let p5 := fun hu => cl299 hu p4
    let p6 := fun hu => cl530 hu a0 a1
    let p7 := of_not_ne (fun hu => cl46 p5 hu p6)
    let p8 := fun hu => cl303 p7 hu
    let p9 := fun hu => cl346 hu a0
    let p10 := of_not_ne (fun hu => cl70 hu p8 p9)
    let p11 := fun hu => cl341 p10 hu
    let p12 := fun hu => cl207 p1 hu
    let p13 := fun hu => cl210 p1 hu
    let p14 := fun hu => cl322 a1 hu
    let p15 := of_not_ne (fun hu => cl78 hu p13 p14)
    let p16 := fun hu => cl356 p15 hu
    let p17 := fun hu => cl306 p7 hu
    let p18 := of_not_ne (fun hu => cl126 p16 p17 hu)
    let p19 := fun hu => cl352 hu p18
    cl74 p11 p12 p19
  have cl532 : col 8 = 2 → col 26 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl280 a0 hu
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl383 hu p2
    let p4 := fun hu => cl417 hu
    let p5 := fun hu => cl277 a0 hu
    let p6 := of_not_ne (fun hu => cl38 p4 hu p5)
    let p7 := fun hu => cl285 p6 hu
    cl106 p3 p7 a1
  have cl533 : col 18 = 0 → col 17 ≠ 1 → col 33 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl353 a0 hu
    let p1 := fun hu => cl485 hu
    let p2 := of_not_ne (fun hu => cl166 p0 hu p1)
    let p3 := fun hu => cl405 hu p2
    let p4 := fun hu => cl341 hu a0
    let p5 := of_not_ne (fun hu => cl70 p4 a1 hu)
    let p6 := fun hu => cl349 p5 hu
    cl134 a2 p3 p6
  have cl534 : col 18 = 1 → col 13 ≠ 1 → col 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl354 a0 hu
    let p1 := fun hu => cl485 hu
    let p2 := of_not_ne (fun hu => cl166 hu p0 p1)
    let p3 := fun hu => cl317 hu p2
    let p4 := fun hu => cl207 hu a0
    let p5 := of_not_ne (fun hu => cl14 a2 p4 hu)
    let p6 := fun hu => cl205 p5 hu
    cl54 p3 a1 p6
  have cl535 : col 11 = 1 → col 33 ≠ 0 → col 3 ≠ 0 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl306 a0 hu
    let p1 := fun hu => cl303 a0 hu
    let p2 := fun hu => cl533 hu p1 a1
    let p3 := fun hu => cl300 a0 hu
    let p4 := fun hu => cl534 hu p3 a2
    let p5 := of_not_ne (fun hu => cl74 p2 p4 hu)
    let p6 := fun hu => cl352 p5 hu
    let p7 := of_not_ne (fun hu => cl126 hu p0 p6)
    let p8 := fun hu => cl356 hu p7
    let p9 := fun hu => cl208 hu p5
    let p10 := of_not_ne (fun hu => cl14 a2 hu p9)
    let p11 := fun hu => cl210 p10 hu
    cl78 p8 p11 a3
  have cl536 : col 11 = 2 → col 13 ≠ 1 → col 14 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl301 a0 hu
    let p1 := of_not_ne (fun hu => cl495 a2 a0 p0 hu)
    let p2 := fun hu => cl210 p1 hu
    let p3 := fun hu => cl322 a2 hu
    let p4 := of_not_ne (fun hu => cl78 hu p2 p3)
    let p5 := fun hu => cl356 p4 hu
    let p6 := fun hu => cl307 a0 hu
    let p7 := of_not_ne (fun hu => cl126 p5 hu p6)
    let p8 := fun hu => cl393 hu p7
    let p9 := of_not_ne (fun hu => cl54 hu a1 p0)
    let p10 := fun hu => cl317 p9 hu
    let p11 := fun hu => cl485 hu
    let p12 := of_not_ne (fun hu => cl166 p10 hu p11)
    let p13 := fun hu => cl219 hu p12
    let p14 := fun hu => cl214 hu a0
    let p15 := of_not_ne (fun hu => cl18 hu p13 p14)
    let p16 := fun hu => cl185 hu p15
    cl450 a2 p8 p16 p14
  have cl537 : col 0 ≠ 1 → col 8 ≠ 1 → col 35 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl525 hu a0 a2
    let p1 := fun hu => cl455 hu p0
    let p2 := fun hu => cl532 hu p1
    let p3 := of_not_ne (fun hu => cl34 hu a1 p2)
    let p4 := fun hu => cl269 hu p3
    let p5 := fun hu => cl419 hu
    let p6 := of_not_ne (fun hu => cl30 p4 p5 hu)
    let p7 := fun hu => cl274 p6 hu
    let p8 := of_not_ne (fun hu => cl142 hu a2 p7)
    let p9 := fun hu => cl362 hu p8
    let p10 := fun hu => cl423 hu
    let p11 := of_not_ne (fun hu => cl86 p9 p10 hu)
    let p12 := fun hu => cl178 hu p11
    let p13 := of_not_ne (fun hu => cl2 hu a0 p12)
    let p14 := fun hu => cl182 p13 hu
    let p15 := fun hu => cl511 hu
    let p16 := fun hu => cl482 hu p0
    let p17 := of_not_ne (fun hu => cl98 hu p15 p16)
    let p18 := fun hu => cl323 hu p17
    let p19 := of_not_ne (fun hu => cl529 hu p18 a0)
    let p20 := fun hu => cl531 hu p19
    let p21 := of_not_ne (fun hu => cl118 p14 hu p20)
    let p22 := fun hu => cl387 hu p21
    let p23 := fun hu => cl328 p19 hu
    let p24 := of_not_ne (fun hu => cl110 hu p22 p23)
    let p25 := fun hu => cl389 p24 hu
    let p26 := fun hu => cl170 p13 hu
    let p27 := fun hu => cl322 p19 hu
    let p28 := fun hu => cl535 hu p25 p26 p27
    let p29 := fun hu => cl315 hu p21
    let p30 := fun hu => cl536 hu p29 p19
    let p31 := of_not_ne (fun hu => cl46 hu p28 p30)
    let p32 := fun hu => cl302 p31 hu
    let p33 := fun hu => cl345 hu p21
    let p34 := fun hu => cl533 hu p33 p25
    let p35 := fun hu => cl534 hu p29 p26
    let p36 := of_not_ne (fun hu => cl74 p34 p35 hu)
    let p37 := fun hu => cl343 hu p36
    cl70 p32 p33 p37
  have cl538 : col 8 ≠ 1 → col 39 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl422 hu
    let p1 := fun hu => cl512 hu a1
    let p2 := fun hu => cl511 hu
    let p3 := fun hu => cl478 hu p2 a1
    let p4 := of_not_ne (fun hu => cl537 hu a0 p3)
    let p5 := fun hu => cl174 p4 hu
    let p6 := of_not_ne (fun hu => cl62 p1 p5 hu)
    let p7 := fun hu => cl334 p6 hu
    let p8 := of_not_ne (fun hu => cl82 hu p0 p7)
    let p9 := fun hu => cl359 p8 hu
    let p10 := of_not_ne (fun hu => cl98 p9 p2 hu)
    let p11 := of_not_ne (fun hu => cl482 p10 hu)
    let p12 := of_not_ne (fun hu => cl479 p11 hu)
    let p13 := fun hu => cl337 p6 hu
    let p14 := of_not_ne (fun hu => cl142 hu p3 p13)
    let p15 := fun hu => cl272 hu p14
    let p16 := fun hu => cl419 hu
    let p17 := of_not_ne (fun hu => cl30 p15 p16 hu)
    let p18 := fun hu => cl271 p17 hu
    let p19 := of_not_ne (fun hu => cl34 hu a0 p18)
    let p20 := fun hu => cl278 p19 hu
    let p21 := fun hu => cl427 hu
    let p22 := of_not_ne (fun hu => cl146 p20 p21 hu)
    cl385 p12 p22
  have cl539 : col 39 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl512 hu a0
    let p1 := fun hu => cl511 hu
    let p2 := fun hu => cl417 hu
    let p3 := of_not_ne (fun hu => cl538 hu a0)
    let p4 := fun hu => cl276 p3 hu
    let p5 := of_not_ne (fun hu => cl38 p2 p4 hu)
    let p6 := fun hu => cl286 p5 hu
    let p7 := fun hu => cl479 hu p6
    let p8 := fun hu => cl482 hu p7
    let p9 := of_not_ne (fun hu => cl98 hu p1 p8)
    let p10 := fun hu => cl359 hu p9
    let p11 := fun hu => cl422 hu
    let p12 := of_not_ne (fun hu => cl82 p10 p11 hu)
    let p13 := fun hu => cl334 hu p12
    let p14 := of_not_ne (fun hu => cl62 p0 hu p13)
    let p15 := fun hu => cl174 hu p14
    let p16 := fun hu => cl478 hu p1 a0
    let p17 := fun hu => cl282 p3 hu
    let p18 := of_not_ne (fun hu => cl158 a0 p17 hu)
    let p19 := fun hu => cl409 hu p18
    let p20 := of_not_ne (fun hu => cl142 hu p16 p19)
    let p21 := fun hu => cl362 hu p20
    let p22 := fun hu => cl423 hu
    let p23 := of_not_ne (fun hu => cl86 p21 p22 hu)
    let p24 := fun hu => cl178 hu p23
    let p25 := of_not_ne (fun hu => cl2 hu p15 p24)
    let p26 := fun hu => cl182 p25 hu
    let p27 := fun hu => cl323 hu p9
    let p28 := of_not_ne (fun hu => cl529 hu p27 p15)
    let p29 := fun hu => cl531 hu p28
    let p30 := of_not_ne (fun hu => cl118 p26 hu p29)
    let p31 := fun hu => cl387 hu p30
    let p32 := fun hu => cl328 p28 hu
    let p33 := of_not_ne (fun hu => cl110 hu p31 p32)
    let p34 := fun hu => cl389 p33 hu
    let p35 := fun hu => cl170 p25 hu
    let p36 := fun hu => cl322 p28 hu
    let p37 := fun hu => cl535 hu p34 p35 p36
    let p38 := fun hu => cl315 hu p30
    let p39 := fun hu => cl536 hu p38 p28
    let p40 := of_not_ne (fun hu => cl46 hu p37 p39)
    let p41 := fun hu => cl302 p40 hu
    let p42 := fun hu => cl345 hu p30
    let p43 := fun hu => cl533 hu p42 p34
    let p44 := fun hu => cl534 hu p38 p35
    let p45 := of_not_ne (fun hu => cl74 p43 p44 hu)
    let p46 := fun hu => cl343 hu p45
    cl70 p41 p42 p46
  have cl543 : col 12 = 0 → False := fun a0 =>
    let p0 := fun hu => cl311 a0 hu
    cl539 p0
  have cl547 : col 12 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl543 hu
    let p1 := fun hu => cl420 hu
    cl50 p0 p1 a0
  have cl555 : col 10 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl455 hu a0
    let p1 := fun hu => cl509 hu p0
    cl539 p1
  have cl556 : col 15 = 2 → False := fun a0 =>
    let p0 := fun hu => cl310 hu a0
    cl547 p0
  have cl565 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl506 a0 hu
    cl555 p0
  have cl569 : col 30 = 0 → False := fun a0 =>
    let p0 := fun hu => cl263 hu a0
    let p1 := fun hu => cl124 a0 hu
    let p2 := fun hu => cl451 hu p0 p1
    let p3 := fun hu => cl455 hu p2
    let p4 := fun hu => cl509 hu p3
    cl539 p4
  have cl576 : col 15 = 1 → False := fun a0 =>
    let p0 := fun hu => cl174 hu a0
    let p1 := fun hu => cl336 a0 hu
    let p2 := fun hu => cl525 hu p0 p1
    cl555 p2
  have cl579 : col 15 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl576 hu
    let p1 := fun hu => cl556 hu
    cl62 a0 p0 p1
  have cl586 : col 20 = 0 → False := fun a0 =>
    let p0 := fun hu => cl332 hu a0
    cl579 p0
  have cl587 : col 20 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl586 hu
    let p1 := fun hu => cl422 hu
    cl82 p0 p1 a0
  have cl588 : col 24 = 2 → False := fun a0 =>
    let p0 := fun hu => cl361 hu a0
    cl587 p0
  have cl589 : col 24 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl511 hu
    let p1 := fun hu => cl588 hu
    cl98 a0 p0 p1
  have cl590 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl371 hu a0
    cl589 p0
  have cl591 : col 38 = 0 → False := fun a0 =>
    let p0 := fun hu => cl374 hu a0
    cl589 p0
  have cl592 : col 32 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl590 hu
    let p1 := fun hu => cl565 hu
    cl130 p0 a0 p1
  have cl593 : col 38 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl591 hu
    let p1 := fun hu => cl429 hu
    cl154 p0 p1 a0
  have cl594 : col 30 = 1 → False := fun a0 =>
    let p0 := fun hu => cl396 a0 hu
    cl592 p0
  have cl595 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl400 a0 hu
    cl593 p0
  have cl596 : False := 
    let p0 := fun hu => cl569 hu
    let p1 := fun hu => cl594 hu
    let p2 := fun hu => cl595 hu
    cl122 p0 p1 p2
  exact cl596
