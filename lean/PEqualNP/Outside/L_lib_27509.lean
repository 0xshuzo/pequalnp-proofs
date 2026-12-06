import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27509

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

end PEqualNP.Outside.L_lib_27509

open PEqualNP.Outside.L_lib_27509 in
theorem PEqualNP.Outside.L_lib_27509 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 24), (0, 33), (0, 35), (1, 9), (1, 28), (1, 37), (2, 9), (2, 19), (2, 21), (2, 28), (3, 10), (3, 16), (3, 24), (4, 7), (4, 13), (4, 19), (4, 30), (5, 8), (5, 14), (5, 15), (5, 16), (6, 8), (6, 12), (6, 15), (6, 23), (7, 9), (7, 37), (8, 24), (9, 13), (10, 11), (10, 33), (10, 38), (11, 24), (11, 27), (12, 25), (12, 34), (12, 40), (13, 20), (13, 21), (14, 24), (14, 38), (15, 18), (15, 25), (16, 18), (16, 38), (17, 20), (17, 21), (17, 26), (17, 32), (18, 24), (19, 20), (19, 39), (20, 24), (20, 41), (21, 39), (22, 29), (22, 34), (22, 40), (22, 41), (23, 24), (23, 40), (24, 25), (24, 29), (24, 31), (24, 34), (24, 36), (26, 37), (26, 39), (27, 28), (27, 33), (27, 35), (28, 32), (29, 35), (30, 37), (30, 39), (31, 40), (31, 41), (32, 37), (33, 36), (35, 41), (36, 38)] →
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
  let col : ℕ → Fin 3 := fun n => perm (col0 20) (col0 24) (col0 n)
  have h : ∀ e ∈ [(0, 24), (0, 33), (0, 35), (1, 9), (1, 28), (1, 37), (2, 9), (2, 19), (2, 21), (2, 28), (3, 10), (3, 16), (3, 24), (4, 7), (4, 13), (4, 19), (4, 30), (5, 8), (5, 14), (5, 15), (5, 16), (6, 8), (6, 12), (6, 15), (6, 23), (7, 9), (7, 37), (8, 24), (9, 13), (10, 11), (10, 33), (10, 38), (11, 24), (11, 27), (12, 25), (12, 34), (12, 40), (13, 20), (13, 21), (14, 24), (14, 38), (15, 18), (15, 25), (16, 18), (16, 38), (17, 20), (17, 21), (17, 26), (17, 32), (18, 24), (19, 20), (19, 39), (20, 24), (20, 41), (21, 39), (22, 29), (22, 34), (22, 40), (22, 41), (23, 24), (23, 40), (24, 25), (24, 29), (24, 31), (24, 34), (24, 36), (26, 37), (26, 39), (27, 28), (27, 33), (27, 35), (28, 32), (29, 35), (30, 37), (30, 39), (31, 40), (31, 41), (32, 37), (33, 36), (35, 41), (36, 38)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 20) (col0 24) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 20 = 0 := perm_left (col0 20) (col0 24)
  have cv0 : col 24 = 1 := perm_right (col0 20) (col0 24) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have cl0 : col 20 ≠ 0 → False := fun h => h cu0
  have cl1 : col 24 ≠ 1 → False := fun h => h cv0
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
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl136 : col 33 = 0 → col 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl171 : col 0 = 1 → col 24 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl173 : col 0 = 0 → col 33 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl175 : col 0 = 2 → col 33 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl176 : col 0 = 0 → col 35 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl178 : col 0 = 2 → col 35 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl179 : col 1 = 0 → col 9 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl180 : col 1 = 1 → col 9 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl181 : col 1 = 2 → col 9 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl183 : col 1 = 1 → col 28 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl184 : col 1 = 2 → col 28 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl185 : col 1 = 0 → col 37 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl186 : col 1 = 1 → col 37 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl187 : col 1 = 2 → col 37 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl188 : col 2 = 0 → col 9 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl189 : col 2 = 1 → col 9 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl190 : col 2 = 2 → col 9 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl191 : col 2 = 0 → col 19 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl192 : col 2 = 1 → col 19 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl193 : col 2 = 2 → col 19 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl194 : col 2 = 0 → col 21 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl195 : col 2 = 1 → col 21 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl196 : col 2 = 2 → col 21 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl198 : col 2 = 1 → col 28 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl199 : col 2 = 2 → col 28 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl200 : col 3 = 0 → col 10 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl202 : col 3 = 2 → col 10 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl203 : col 3 = 0 → col 16 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl205 : col 3 = 2 → col 16 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl207 : col 3 = 1 → col 24 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl209 : col 4 = 0 → col 7 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl210 : col 4 = 1 → col 7 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl211 : col 4 = 2 → col 7 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl213 : col 4 = 1 → col 13 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl214 : col 4 = 2 → col 13 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl216 : col 4 = 1 → col 19 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl217 : col 4 = 2 → col 19 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl218 : col 4 = 0 → col 30 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl219 : col 4 = 1 → col 30 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl220 : col 4 = 2 → col 30 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl221 : col 5 = 0 → col 8 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl223 : col 5 = 2 → col 8 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl224 : col 5 = 0 → col 14 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl226 : col 5 = 2 → col 14 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl227 : col 5 = 0 → col 15 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl228 : col 5 = 1 → col 15 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl229 : col 5 = 2 → col 15 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl230 : col 5 = 0 → col 16 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl231 : col 5 = 1 → col 16 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl232 : col 5 = 2 → col 16 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl233 : col 6 = 0 → col 8 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl235 : col 6 = 2 → col 8 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl236 : col 6 = 0 → col 12 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl237 : col 6 = 1 → col 12 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl238 : col 6 = 2 → col 12 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl239 : col 6 = 0 → col 15 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl240 : col 6 = 1 → col 15 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl241 : col 6 = 2 → col 15 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl242 : col 6 = 0 → col 23 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl244 : col 6 = 2 → col 23 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl245 : col 7 = 0 → col 9 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl246 : col 7 = 1 → col 9 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl247 : col 7 = 2 → col 9 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl249 : col 7 = 1 → col 37 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl250 : col 7 = 2 → col 37 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl252 : col 8 = 1 → col 24 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl255 : col 9 = 1 → col 13 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl256 : col 9 = 2 → col 13 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl257 : col 10 = 0 → col 11 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl260 : col 10 = 0 → col 33 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl261 : col 10 = 1 → col 33 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl262 : col 10 = 2 → col 33 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl264 : col 10 = 1 → col 38 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl265 : col 10 = 2 → col 38 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl267 : col 11 = 1 → col 24 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl271 : col 11 = 2 → col 27 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl272 : col 12 = 0 → col 25 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl274 : col 12 = 2 → col 25 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl275 : col 12 = 0 → col 34 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl277 : col 12 = 2 → col 34 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl279 : col 12 = 1 → col 40 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl280 : col 12 = 2 → col 40 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl281 : col 13 = 0 → col 20 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl285 : col 13 = 1 → col 21 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl286 : col 13 = 2 → col 21 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl288 : col 14 = 1 → col 24 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl290 : col 14 = 0 → col 38 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl292 : col 14 = 2 → col 38 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl293 : col 15 = 0 → col 18 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl295 : col 15 = 2 → col 18 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl296 : col 15 = 0 → col 25 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl298 : col 15 = 2 → col 25 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl299 : col 16 = 0 → col 18 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl301 : col 16 = 2 → col 18 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl302 : col 16 = 0 → col 38 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl303 : col 16 = 1 → col 38 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl304 : col 16 = 2 → col 38 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl305 : col 17 = 0 → col 20 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl309 : col 17 = 1 → col 21 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl310 : col 17 = 2 → col 21 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl312 : col 17 = 1 → col 26 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl313 : col 17 = 2 → col 26 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl315 : col 17 = 1 → col 32 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl316 : col 17 = 2 → col 32 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl318 : col 18 = 1 → col 24 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl320 : col 19 = 0 → col 20 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl324 : col 19 = 1 → col 39 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl325 : col 19 = 2 → col 39 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl329 : col 20 = 0 → col 41 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl332 : col 21 = 0 → col 39 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl333 : col 21 = 1 → col 39 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl334 : col 21 = 2 → col 39 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl335 : col 22 = 0 → col 29 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl337 : col 22 = 2 → col 29 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl338 : col 22 = 0 → col 34 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl340 : col 22 = 2 → col 34 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl341 : col 22 = 0 → col 40 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl342 : col 22 = 1 → col 40 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl343 : col 22 = 2 → col 40 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl345 : col 22 = 1 → col 41 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl346 : col 22 = 2 → col 41 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl348 : col 23 = 1 → col 24 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl350 : col 23 = 0 → col 40 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl352 : col 23 = 2 → col 40 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl354 : col 24 = 1 → col 25 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl357 : col 24 = 1 → col 29 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl360 : col 24 = 1 → col 31 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl363 : col 24 = 1 → col 34 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl366 : col 24 = 1 → col 36 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl368 : col 26 = 0 → col 37 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl369 : col 26 = 1 → col 37 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl370 : col 26 = 2 → col 37 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl371 : col 26 = 0 → col 39 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl372 : col 26 = 1 → col 39 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl373 : col 26 = 2 → col 39 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl374 : col 27 = 0 → col 28 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl378 : col 27 = 1 → col 33 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl379 : col 27 = 2 → col 33 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl381 : col 27 = 1 → col 35 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl382 : col 27 = 2 → col 35 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl384 : col 28 = 1 → col 32 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl385 : col 28 = 2 → col 32 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl386 : col 29 = 0 → col 35 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl388 : col 29 = 2 → col 35 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl390 : col 30 = 1 → col 37 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl391 : col 30 = 2 → col 37 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl392 : col 30 = 0 → col 39 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl393 : col 30 = 1 → col 39 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl394 : col 30 = 2 → col 39 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl395 : col 31 = 0 → col 40 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl400 : col 31 = 2 → col 41 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl401 : col 32 = 0 → col 37 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl404 : col 33 = 0 → col 36 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl406 : col 33 = 2 → col 36 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl408 : col 35 = 1 → col 41 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl409 : col 35 = 2 → col 41 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl410 : col 36 = 0 → col 38 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl412 : col 36 = 2 → col 38 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl417 : col 0 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl171 a0 p0
  have cl418 : col 3 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl207 a0 p0
  have cl419 : col 8 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl252 a0 p0
  have cl420 : col 11 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl267 a0 p0
  have cl421 : col 13 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl281 a0 p0
  have cl422 : col 14 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl288 a0 p0
  have cl423 : col 17 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl305 a0 p0
  have cl424 : col 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl318 a0 p0
  have cl425 : col 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl320 a0 p0
  have cl426 : col 41 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl329 p0 a0
  have cl427 : col 23 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl348 a0 p0
  have cl428 : col 25 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl354 p0 a0
  have cl429 : col 29 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl357 p0 a0
  have cl430 : col 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl360 p0 a0
  have cl431 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl363 p0 a0
  have cl432 : col 36 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl366 p0 a0
  have cl433 : col 2 = 0 → col 7 ≠ 2 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl191 a0 hu
    let p1 := fun hu => cl325 hu a2
    let p2 := of_not_ne (fun hu => cl78 p0 hu p1)
    let p3 := fun hu => cl216 hu p2
    let p4 := fun hu => cl421 hu
    let p5 := fun hu => cl194 a0 hu
    let p6 := fun hu => cl334 hu a2
    let p7 := of_not_ne (fun hu => cl86 p5 hu p6)
    let p8 := fun hu => cl285 hu p7
    let p9 := of_not_ne (fun hu => cl54 p4 p8 hu)
    let p10 := fun hu => cl214 hu p9
    let p11 := of_not_ne (fun hu => cl18 hu p3 p10)
    let p12 := fun hu => cl209 p11 hu
    let p13 := fun hu => cl188 a0 hu
    let p14 := fun hu => cl256 hu p9
    let p15 := of_not_ne (fun hu => cl38 p13 hu p14)
    let p16 := fun hu => cl246 hu p15
    cl30 p12 p16 a1
  have cl434 : col 9 = 1 → col 7 ≠ 2 → col 4 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl246 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu p0 a1)
    let p2 := fun hu => cl209 hu p1
    let p3 := fun hu => cl421 hu
    let p4 := fun hu => cl255 a0 hu
    let p5 := of_not_ne (fun hu => cl54 p3 p4 hu)
    let p6 := fun hu => cl214 hu p5
    cl18 p2 a2 p6
  have cl435 : col 27 = 2 → col 38 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl420 hu
    let p1 := fun hu => cl271 hu a0
    let p2 := of_not_ne (fun hu => cl46 hu p0 p1)
    let p3 := fun hu => cl257 hu p2
    let p4 := fun hu => cl265 hu a1
    let p5 := of_not_ne (fun hu => cl42 p3 hu p4)
    let p6 := fun hu => cl432 hu
    let p7 := fun hu => cl412 hu a1
    let p8 := of_not_ne (fun hu => cl146 hu p6 p7)
    let p9 := fun hu => cl404 hu p8
    let p10 := fun hu => cl379 a0 hu
    let p11 := of_not_ne (fun hu => cl134 p9 hu p10)
    cl261 p5 p11
  have cl436 : col 27 = 1 → col 33 ≠ 0 → col 35 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl381 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a2)
    let p2 := fun hu => cl176 hu p1
    let p3 := fun hu => cl417 hu
    let p4 := fun hu => cl378 a0 hu
    let p5 := of_not_ne (fun hu => cl134 a1 p4 hu)
    let p6 := fun hu => cl175 hu p5
    cl2 p2 p3 p6
  have cl437 : col 37 = 2 → col 28 ≠ 0 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl250 hu a0
    let p1 := fun hu => cl425 hu
    let p2 := fun hu => cl325 hu a2
    let p3 := of_not_ne (fun hu => cl78 p1 hu p2)
    let p4 := fun hu => cl216 hu p3
    let p5 := fun hu => cl434 hu p0 p4
    let p6 := fun hu => cl433 hu p0 a2
    let p7 := fun hu => cl192 hu p3
    let p8 := of_not_ne (fun hu => cl10 p6 p7 hu)
    let p9 := fun hu => cl190 p8 hu
    let p10 := of_not_ne (fun hu => cl38 hu p5 p9)
    let p11 := fun hu => cl179 hu p10
    let p12 := fun hu => cl199 p8 hu
    let p13 := of_not_ne (fun hu => cl114 a1 hu p12)
    let p14 := fun hu => cl183 hu p13
    let p15 := fun hu => cl187 hu a0
    cl6 p11 p14 p15
  have cl438 : col 37 = 0 → col 32 ≠ 1 → col 26 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl368 hu a0
    let p2 := of_not_ne (fun hu => cl106 p1 hu a2)
    let p3 := fun hu => cl312 hu p2
    let p4 := fun hu => cl401 hu a0
    let p5 := of_not_ne (fun hu => cl130 p4 a1 hu)
    let p6 := fun hu => cl316 hu p5
    cl70 p0 p3 p6
  have cl439 : col 9 = 0 → col 28 ≠ 0 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl188 hu a0
    let p1 := fun hu => cl425 hu
    let p2 := fun hu => cl325 hu a2
    let p3 := of_not_ne (fun hu => cl78 p1 hu p2)
    let p4 := fun hu => cl192 hu p3
    let p5 := of_not_ne (fun hu => cl10 p0 p4 hu)
    let p6 := fun hu => cl199 p5 hu
    let p7 := of_not_ne (fun hu => cl114 a1 hu p6)
    let p8 := fun hu => cl384 p7 hu
    let p9 := fun hu => cl373 hu a2
    let p10 := fun hu => cl438 hu p8 p9
    let p11 := fun hu => cl437 hu a1 a2
    let p12 := of_not_ne (fun hu => cl150 p10 hu p11)
    let p13 := fun hu => cl390 hu p12
    let p14 := fun hu => cl394 hu a2
    let p15 := of_not_ne (fun hu => cl122 hu p13 p14)
    let p16 := fun hu => cl218 hu p15
    let p17 := fun hu => cl216 hu p3
    let p18 := fun hu => cl245 hu a0
    let p19 := fun hu => cl249 hu p12
    let p20 := of_not_ne (fun hu => cl30 p18 p19 hu)
    let p21 := fun hu => cl211 hu p20
    cl18 p16 p17 p21
  have cl440 : col 7 ≠ 2 → col 9 ≠ 0 → col 39 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl433 hu a0 a2
    let p1 := fun hu => cl425 hu
    let p2 := fun hu => cl325 hu a2
    let p3 := of_not_ne (fun hu => cl78 p1 hu p2)
    let p4 := fun hu => cl192 hu p3
    let p5 := of_not_ne (fun hu => cl10 p0 p4 hu)
    let p6 := fun hu => cl216 hu p3
    let p7 := fun hu => cl434 hu a0 p6
    let p8 := of_not_ne (fun hu => cl38 a1 p7 hu)
    cl190 p5 p8
  have cl441 : col 28 ≠ 0 → col 39 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl325 hu a1
    let p2 := of_not_ne (fun hu => cl78 p0 hu p1)
    let p3 := fun hu => cl216 hu p2
    let p4 := fun hu => cl439 hu a0 a1
    let p5 := of_not_ne (fun hu => cl440 hu p4 a1)
    let p6 := fun hu => cl211 hu p5
    let p7 := of_not_ne (fun hu => cl18 hu p3 p6)
    let p8 := fun hu => cl218 p7 hu
    let p9 := fun hu => cl394 hu a1
    let p10 := of_not_ne (fun hu => cl122 p8 hu p9)
    let p11 := fun hu => cl390 p10 hu
    let p12 := fun hu => cl437 hu a0 a1
    let p13 := of_not_ne (fun hu => cl150 hu p11 p12)
    let p14 := fun hu => cl373 hu a1
    let p15 := of_not_ne (fun hu => cl438 p13 hu p14)
    let p16 := fun hu => cl384 hu p15
    let p17 := fun hu => cl185 hu p13
    let p18 := fun hu => cl247 p5 hu
    let p19 := of_not_ne (fun hu => cl38 p4 hu p18)
    let p20 := fun hu => cl180 hu p19
    let p21 := of_not_ne (fun hu => cl6 p17 p20 hu)
    let p22 := fun hu => cl184 p21 hu
    cl114 a0 p16 p22
  have cl442 : col 33 = 2 → col 27 ≠ 0 → col 35 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl136 hu a0
    let p1 := fun hu => cl436 hu p0 a2
    let p2 := fun hu => cl379 hu a0
    cl110 a1 p1 p2
  have cl443 : col 15 = 1 → col 5 ≠ 2 → col 6 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl228 hu a0
    let p1 := of_not_ne (fun hu => cl22 hu p0 a1)
    let p2 := fun hu => cl221 p1 hu
    let p3 := fun hu => cl419 hu
    let p4 := fun hu => cl240 hu a0
    let p5 := of_not_ne (fun hu => cl26 a2 p4 hu)
    let p6 := fun hu => cl235 p5 hu
    cl34 p2 p3 p6
  have cl444 : col 15 = 2 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl352 hu a1
    let p2 := of_not_ne (fun hu => cl94 hu p0 p1)
    let p3 := fun hu => cl242 hu p2
    let p4 := fun hu => cl241 hu a0
    let p5 := of_not_ne (fun hu => cl26 p3 hu p4)
    let p6 := fun hu => cl428 hu
    let p7 := fun hu => cl298 a0 hu
    let p8 := of_not_ne (fun hu => cl102 hu p6 p7)
    let p9 := fun hu => cl272 hu p8
    let p10 := fun hu => cl280 hu a1
    let p11 := of_not_ne (fun hu => cl50 p9 hu p10)
    cl237 p5 p11
  have cl445 : col 15 = 0 → col 16 ≠ 0 → col 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl293 a0 hu
    let p1 := fun hu => cl424 hu
    let p2 := of_not_ne (fun hu => cl74 p0 p1 hu)
    let p3 := fun hu => cl301 hu p2
    let p4 := of_not_ne (fun hu => cl66 a1 hu p3)
    let p5 := fun hu => cl303 p4 hu
    let p6 := of_not_ne (fun hu => cl154 hu p5 a2)
    let p7 := fun hu => cl290 hu p6
    let p8 := fun hu => cl422 hu
    let p9 := fun hu => cl227 hu a0
    let p10 := fun hu => cl231 hu p4
    let p11 := of_not_ne (fun hu => cl22 p9 p10 hu)
    let p12 := fun hu => cl226 p11 hu
    cl58 p7 p8 p12
  have cl446 : col 33 ≠ 0 → col 27 ≠ 0 → col 40 = 2 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl422 hu
    let p1 := fun hu => cl418 hu
    let p2 := fun hu => cl420 hu
    let p3 := fun hu => cl436 hu a0 a3
    let p4 := of_not_ne (fun hu => cl110 a1 p3 hu)
    let p5 := fun hu => cl271 hu p4
    let p6 := of_not_ne (fun hu => cl46 hu p2 p5)
    let p7 := fun hu => cl257 hu p6
    let p8 := fun hu => cl442 hu a1 a3
    let p9 := of_not_ne (fun hu => cl134 a0 hu p8)
    let p10 := fun hu => cl261 hu p9
    let p11 := of_not_ne (fun hu => cl42 p7 p10 hu)
    let p12 := fun hu => cl202 hu p11
    let p13 := of_not_ne (fun hu => cl14 hu p1 p12)
    let p14 := fun hu => cl203 p13 hu
    let p15 := fun hu => cl435 p4 hu
    let p16 := fun hu => cl445 hu p14 p15
    let p17 := fun hu => cl444 hu a2
    let p18 := of_not_ne (fun hu => cl62 p16 hu p17)
    let p19 := fun hu => cl427 hu
    let p20 := fun hu => cl352 hu a2
    let p21 := of_not_ne (fun hu => cl94 hu p19 p20)
    let p22 := fun hu => cl242 hu p21
    let p23 := of_not_ne (fun hu => cl443 p18 hu p22)
    let p24 := fun hu => cl226 p23 hu
    let p25 := of_not_ne (fun hu => cl58 hu p0 p24)
    let p26 := fun hu => cl290 p25 hu
    let p27 := fun hu => cl232 p23 hu
    let p28 := of_not_ne (fun hu => cl66 p14 hu p27)
    let p29 := fun hu => cl303 p28 hu
    cl154 p26 p29 p15
  have cl447 : col 5 = 2 → col 33 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl422 hu
    let p1 := fun hu => cl226 a0 hu
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl290 p2 hu
    let p4 := fun hu => cl404 a1 hu
    let p5 := fun hu => cl432 hu
    let p6 := of_not_ne (fun hu => cl146 p4 p5 hu)
    let p7 := fun hu => cl412 p6 hu
    let p8 := of_not_ne (fun hu => cl154 p3 hu p7)
    let p9 := fun hu => cl303 hu p8
    let p10 := fun hu => cl232 a0 hu
    let p11 := of_not_ne (fun hu => cl66 hu p9 p10)
    let p12 := fun hu => cl203 hu p11
    let p13 := fun hu => cl418 hu
    let p14 := fun hu => cl260 hu a1
    let p15 := fun hu => cl264 hu p8
    let p16 := of_not_ne (fun hu => cl42 p14 p15 hu)
    let p17 := fun hu => cl202 hu p16
    cl14 p12 p13 p17
  have cl448 : col 33 = 0 → col 40 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl260 hu a0
    let p1 := fun hu => cl447 hu a0
    let p2 := fun hu => cl427 hu
    let p3 := fun hu => cl352 hu a1
    let p4 := of_not_ne (fun hu => cl94 hu p2 p3)
    let p5 := fun hu => cl242 hu p4
    let p6 := fun hu => cl443 hu p1 p5
    let p7 := fun hu => cl444 hu a1
    let p8 := of_not_ne (fun hu => cl62 hu p6 p7)
    let p9 := fun hu => cl404 a0 hu
    let p10 := fun hu => cl432 hu
    let p11 := of_not_ne (fun hu => cl146 p9 p10 hu)
    let p12 := fun hu => cl412 p11 hu
    let p13 := of_not_ne (fun hu => cl445 p8 hu p12)
    let p14 := fun hu => cl302 p13 hu
    let p15 := of_not_ne (fun hu => cl154 p14 hu p12)
    let p16 := fun hu => cl264 hu p15
    let p17 := fun hu => cl203 hu p13
    let p18 := fun hu => cl418 hu
    let p19 := of_not_ne (fun hu => cl14 p17 p18 hu)
    let p20 := fun hu => cl202 p19 hu
    cl42 p0 p16 p20
  have cl449 : col 28 = 2 → col 37 ≠ 2 → col 9 = 1 → col 39 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl189 hu a2
    let p1 := fun hu => cl199 hu a0
    let p2 := of_not_ne (fun hu => cl10 hu p0 p1)
    let p3 := fun hu => cl194 p2 hu
    let p4 := fun hu => cl421 hu
    let p5 := fun hu => cl255 a2 hu
    let p6 := of_not_ne (fun hu => cl54 p4 p5 hu)
    let p7 := fun hu => cl286 p6 hu
    let p8 := of_not_ne (fun hu => cl86 p3 hu p7)
    let p9 := fun hu => cl333 p8 hu
    let p10 := of_not_ne (fun hu => cl158 hu p9 a3)
    let p11 := fun hu => cl371 hu p10
    let p12 := fun hu => cl180 hu a2
    let p13 := fun hu => cl184 hu a0
    let p14 := of_not_ne (fun hu => cl6 hu p12 p13)
    let p15 := fun hu => cl185 p14 hu
    let p16 := of_not_ne (fun hu => cl150 p15 hu a1)
    let p17 := fun hu => cl369 hu p16
    let p18 := fun hu => cl423 hu
    let p19 := fun hu => cl309 hu p8
    let p20 := of_not_ne (fun hu => cl70 p18 p19 hu)
    let p21 := fun hu => cl313 p20 hu
    cl106 p11 p17 p21
  have cl450 : col 39 = 1 → col 9 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl189 hu a1
    let p1 := fun hu => cl425 hu
    let p2 := fun hu => cl324 hu a0
    let p3 := of_not_ne (fun hu => cl78 p1 p2 hu)
    let p4 := fun hu => cl193 hu p3
    let p5 := of_not_ne (fun hu => cl10 hu p0 p4)
    let p6 := fun hu => cl333 hu a0
    let p7 := fun hu => cl421 hu
    let p8 := fun hu => cl255 a1 hu
    let p9 := of_not_ne (fun hu => cl54 p7 p8 hu)
    let p10 := fun hu => cl286 p9 hu
    let p11 := of_not_ne (fun hu => cl86 hu p6 p10)
    cl194 p5 p11
  have cl451 : col 37 ≠ 2 → col 9 = 1 → col 28 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl450 hu a1
    let p1 := fun hu => cl441 a2 hu
    let p2 := of_not_ne (fun hu => cl158 hu p0 p1)
    let p3 := fun hu => cl371 hu p2
    let p4 := fun hu => cl423 hu
    let p5 := fun hu => cl332 hu p2
    let p6 := fun hu => cl421 hu
    let p7 := fun hu => cl255 a1 hu
    let p8 := of_not_ne (fun hu => cl54 p6 p7 hu)
    let p9 := fun hu => cl286 p8 hu
    let p10 := of_not_ne (fun hu => cl86 p5 hu p9)
    let p11 := fun hu => cl309 hu p10
    let p12 := of_not_ne (fun hu => cl70 p4 p11 hu)
    let p13 := fun hu => cl313 p12 hu
    let p14 := of_not_ne (fun hu => cl106 p3 hu p13)
    let p15 := fun hu => cl449 hu a0 a1 p1
    let p16 := of_not_ne (fun hu => cl114 a2 hu p15)
    let p17 := fun hu => cl384 p16 hu
    let p18 := fun hu => cl438 hu p17 p13
    let p19 := of_not_ne (fun hu => cl150 p18 hu a0)
    cl369 p14 p19
  have cl452 : col 9 = 1 → col 28 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl451 hu a0 a1)
    let p1 := fun hu => cl250 hu p0
    let p2 := of_not_ne (fun hu => cl434 a0 p1 hu)
    let p3 := fun hu => cl450 hu a0
    let p4 := fun hu => cl441 a1 hu
    let p5 := of_not_ne (fun hu => cl158 hu p3 p4)
    let p6 := fun hu => cl392 hu p5
    let p7 := fun hu => cl391 hu p0
    let p8 := of_not_ne (fun hu => cl122 p6 hu p7)
    cl219 p2 p8
  have cl453 : col 37 = 2 → col 4 ≠ 1 → col 9 = 0 → col 28 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl425 hu
    let p2 := fun hu => cl188 hu a2
    let p3 := fun hu => cl179 hu a2
    let p4 := fun hu => cl187 hu a0
    let p5 := of_not_ne (fun hu => cl6 p3 hu p4)
    let p6 := fun hu => cl183 p5 hu
    let p7 := of_not_ne (fun hu => cl114 a3 p6 hu)
    let p8 := fun hu => cl199 hu p7
    let p9 := of_not_ne (fun hu => cl10 p2 hu p8)
    let p10 := fun hu => cl192 p9 hu
    let p11 := of_not_ne (fun hu => cl78 p1 p10 hu)
    let p12 := fun hu => cl217 hu p11
    let p13 := of_not_ne (fun hu => cl18 hu a1 p12)
    let p14 := fun hu => cl218 p13 hu
    let p15 := fun hu => cl391 hu a0
    let p16 := of_not_ne (fun hu => cl122 p14 hu p15)
    let p17 := fun hu => cl393 p16 hu
    let p18 := fun hu => cl441 a3 hu
    let p19 := of_not_ne (fun hu => cl158 hu p17 p18)
    let p20 := fun hu => cl371 hu p19
    let p21 := fun hu => cl370 hu a0
    let p22 := of_not_ne (fun hu => cl106 p20 hu p21)
    let p23 := fun hu => cl312 hu p22
    let p24 := fun hu => cl332 hu p19
    let p25 := fun hu => cl195 p9 hu
    let p26 := of_not_ne (fun hu => cl86 p24 p25 hu)
    let p27 := fun hu => cl310 hu p26
    cl70 p0 p23 p27
  have cl454 : col 28 = 2 → col 21 ≠ 0 → col 32 ≠ 0 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl385 a0 hu
    let p2 := of_not_ne (fun hu => cl130 a2 hu p1)
    let p3 := fun hu => cl315 hu p2
    let p4 := of_not_ne (fun hu => cl70 p0 p3 hu)
    let p5 := fun hu => cl199 hu a0
    let p6 := of_not_ne (fun hu => cl10 a3 hu p5)
    let p7 := fun hu => cl195 p6 hu
    let p8 := of_not_ne (fun hu => cl86 a1 p7 hu)
    cl310 p4 p8
  have cl455 : col 21 ≠ 0 → col 37 = 0 → col 2 ≠ 0 → col 28 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl401 hu a1
    let p2 := fun hu => cl454 hu a0 p1 a2
    let p3 := of_not_ne (fun hu => cl114 a3 hu p2)
    let p4 := fun hu => cl384 p3 hu
    let p5 := of_not_ne (fun hu => cl438 a1 p4 hu)
    let p6 := fun hu => cl313 hu p5
    let p7 := of_not_ne (fun hu => cl70 p0 hu p6)
    let p8 := fun hu => cl198 hu p3
    let p9 := of_not_ne (fun hu => cl10 a2 p8 hu)
    let p10 := fun hu => cl196 p9 hu
    let p11 := of_not_ne (fun hu => cl86 a0 hu p10)
    cl309 p7 p11
  have cl456 : col 37 = 0 → col 2 ≠ 0 → col 28 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl425 hu
    let p1 := of_not_ne (fun hu => cl455 hu a0 a1 a2)
    let p2 := fun hu => cl332 p1 hu
    let p3 := fun hu => cl441 a2 hu
    let p4 := of_not_ne (fun hu => cl158 p2 hu p3)
    let p5 := fun hu => cl324 hu p4
    let p6 := of_not_ne (fun hu => cl78 p0 p5 hu)
    let p7 := fun hu => cl193 hu p6
    let p8 := of_not_ne (fun hu => cl10 a1 hu p7)
    let p9 := fun hu => cl198 p8 hu
    let p10 := of_not_ne (fun hu => cl114 a2 p9 hu)
    let p11 := fun hu => cl401 hu a0
    let p12 := fun hu => cl423 hu
    let p13 := fun hu => cl368 hu a0
    let p14 := fun hu => cl372 hu p4
    let p15 := of_not_ne (fun hu => cl106 p13 p14 hu)
    let p16 := fun hu => cl313 hu p15
    let p17 := of_not_ne (fun hu => cl70 p12 hu p16)
    let p18 := fun hu => cl315 p17 hu
    let p19 := of_not_ne (fun hu => cl130 p11 p18 hu)
    cl385 p10 p19
  have cl457 : col 37 = 2 → col 9 = 0 → col 28 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl453 a0 hu a1 a2)
    let p1 := fun hu => cl245 hu a1
    let p2 := fun hu => cl250 hu a0
    let p3 := of_not_ne (fun hu => cl30 p1 hu p2)
    cl210 p0 p3
  have cl458 : col 9 = 0 → col 28 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl425 hu
    let p2 := fun hu => cl188 hu a0
    let p3 := fun hu => cl179 hu a0
    let p4 := fun hu => cl456 hu p2 a1
    let p5 := fun hu => cl457 hu a0 a1
    let p6 := of_not_ne (fun hu => cl150 p4 hu p5)
    let p7 := fun hu => cl186 hu p6
    let p8 := of_not_ne (fun hu => cl6 p3 p7 hu)
    let p9 := fun hu => cl184 p8 hu
    let p10 := of_not_ne (fun hu => cl114 a1 hu p9)
    let p11 := fun hu => cl198 hu p10
    let p12 := of_not_ne (fun hu => cl10 p2 p11 hu)
    let p13 := fun hu => cl193 p12 hu
    let p14 := of_not_ne (fun hu => cl78 p1 hu p13)
    let p15 := fun hu => cl324 p14 hu
    let p16 := fun hu => cl441 a1 hu
    let p17 := of_not_ne (fun hu => cl158 hu p15 p16)
    let p18 := fun hu => cl332 hu p17
    let p19 := fun hu => cl196 p12 hu
    let p20 := of_not_ne (fun hu => cl86 p18 hu p19)
    let p21 := fun hu => cl309 hu p20
    let p22 := fun hu => cl371 hu p17
    let p23 := fun hu => cl369 hu p6
    let p24 := of_not_ne (fun hu => cl106 p22 p23 hu)
    let p25 := fun hu => cl313 hu p24
    cl70 p0 p21 p25
  have cl459 : col 37 = 1 → col 28 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl390 hu a0
    let p1 := fun hu => cl249 hu a0
    let p2 := fun hu => cl458 hu a1
    let p3 := fun hu => cl452 hu a1
    let p4 := of_not_ne (fun hu => cl38 p2 p3 hu)
    let p5 := fun hu => cl247 hu p4
    let p6 := of_not_ne (fun hu => cl30 hu p1 p5)
    let p7 := fun hu => cl209 hu p6
    let p8 := fun hu => cl421 hu
    let p9 := fun hu => cl256 p4 hu
    let p10 := of_not_ne (fun hu => cl54 p8 hu p9)
    let p11 := fun hu => cl213 hu p10
    let p12 := of_not_ne (fun hu => cl18 p7 p11 hu)
    let p13 := fun hu => cl220 p12 hu
    let p14 := of_not_ne (fun hu => cl122 hu p0 p13)
    let p15 := fun hu => cl392 p14 hu
    let p16 := fun hu => cl425 hu
    let p17 := fun hu => cl217 p12 hu
    let p18 := of_not_ne (fun hu => cl78 p16 hu p17)
    let p19 := fun hu => cl324 p18 hu
    let p20 := fun hu => cl441 a1 hu
    cl158 p15 p19 p20
  have cl460 : col 39 = 1 → col 30 ≠ 2 → col 4 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl393 hu a0
    let p1 := of_not_ne (fun hu => cl122 hu p0 a1)
    let p2 := fun hu => cl218 hu p1
    let p3 := fun hu => cl425 hu
    let p4 := fun hu => cl324 hu a0
    let p5 := of_not_ne (fun hu => cl78 p3 p4 hu)
    let p6 := fun hu => cl217 hu p5
    cl18 p2 a2 p6
  have cl461 : col 37 = 2 → col 28 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl391 hu a0
    let p2 := fun hu => cl421 hu
    let p3 := fun hu => cl458 hu a1
    let p4 := fun hu => cl452 hu a1
    let p5 := of_not_ne (fun hu => cl38 p3 p4 hu)
    let p6 := fun hu => cl256 p5 hu
    let p7 := of_not_ne (fun hu => cl54 p2 hu p6)
    let p8 := fun hu => cl213 hu p7
    let p9 := fun hu => cl460 hu p1 p8
    let p10 := fun hu => cl441 a1 hu
    let p11 := of_not_ne (fun hu => cl158 hu p9 p10)
    let p12 := fun hu => cl371 hu p11
    let p13 := fun hu => cl370 hu a0
    let p14 := of_not_ne (fun hu => cl106 p12 hu p13)
    let p15 := fun hu => cl312 hu p14
    let p16 := fun hu => cl332 hu p11
    let p17 := fun hu => cl285 p7 hu
    let p18 := of_not_ne (fun hu => cl86 p16 p17 hu)
    let p19 := fun hu => cl310 hu p18
    cl70 p0 p15 p19
  have cl462 : col 28 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl423 hu
    let p1 := fun hu => cl459 hu a0
    let p2 := fun hu => cl461 hu a0
    let p3 := of_not_ne (fun hu => cl150 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl456 p3 hu a0)
    let p5 := fun hu => cl194 p4 hu
    let p6 := fun hu => cl421 hu
    let p7 := fun hu => cl458 hu a0
    let p8 := fun hu => cl452 hu a0
    let p9 := of_not_ne (fun hu => cl38 p7 p8 hu)
    let p10 := fun hu => cl256 p9 hu
    let p11 := of_not_ne (fun hu => cl54 p6 hu p10)
    let p12 := fun hu => cl285 p11 hu
    let p13 := of_not_ne (fun hu => cl86 p5 p12 hu)
    let p14 := fun hu => cl310 hu p13
    let p15 := of_not_ne (fun hu => cl70 p0 hu p14)
    let p16 := fun hu => cl401 hu p3
    let p17 := fun hu => cl185 hu p3
    let p18 := fun hu => cl181 hu p9
    let p19 := of_not_ne (fun hu => cl6 p17 hu p18)
    let p20 := fun hu => cl183 p19 hu
    let p21 := of_not_ne (fun hu => cl114 a0 p20 hu)
    let p22 := fun hu => cl385 p21 hu
    let p23 := of_not_ne (fun hu => cl130 p16 hu p22)
    cl315 p15 p23
  have cl467 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl374 a0 hu
    cl462 p0
  have cl469 : col 10 = 0 → col 35 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl257 a0 hu
    let p1 := fun hu => cl420 hu
    let p2 := of_not_ne (fun hu => cl46 p0 p1 hu)
    let p3 := fun hu => cl467 hu
    let p4 := fun hu => cl260 a0 hu
    let p5 := fun hu => cl436 hu p4 a1
    let p6 := of_not_ne (fun hu => cl110 p3 p5 hu)
    cl271 p2 p6
  have cl470 : col 15 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl400 hu a1
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl395 p2 hu
    let p4 := fun hu => cl444 a0 hu
    let p5 := of_not_ne (fun hu => cl162 p3 hu p4)
    let p6 := fun hu => cl342 hu p5
    let p7 := fun hu => cl346 hu a1
    let p8 := of_not_ne (fun hu => cl90 hu p6 p7)
    let p9 := fun hu => cl338 p8 hu
    let p10 := fun hu => cl431 hu
    let p11 := fun hu => cl428 hu
    let p12 := fun hu => cl298 a0 hu
    let p13 := of_not_ne (fun hu => cl102 hu p11 p12)
    let p14 := fun hu => cl272 hu p13
    let p15 := fun hu => cl279 hu p5
    let p16 := of_not_ne (fun hu => cl50 p14 p15 hu)
    let p17 := fun hu => cl277 p16 hu
    cl138 p9 p10 p17
  have cl471 : col 33 ≠ 0 → col 15 = 0 → col 35 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl467 hu
    let p1 := fun hu => cl436 hu a0 a2
    let p2 := of_not_ne (fun hu => cl110 p0 p1 hu)
    let p3 := fun hu => cl435 p2 hu
    let p4 := of_not_ne (fun hu => cl445 a1 hu p3)
    let p5 := fun hu => cl203 hu p4
    let p6 := fun hu => cl418 hu
    let p7 := of_not_ne (fun hu => cl14 p5 p6 hu)
    let p8 := fun hu => cl469 hu a2
    let p9 := fun hu => cl379 p2 hu
    let p10 := of_not_ne (fun hu => cl134 a0 hu p9)
    let p11 := fun hu => cl261 hu p10
    let p12 := of_not_ne (fun hu => cl42 p8 p11 hu)
    cl202 p7 p12
  have cl472 : col 15 = 0 → col 35 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl469 hu a1
    let p1 := of_not_ne (fun hu => cl471 hu a0 a1)
    let p2 := fun hu => cl404 p1 hu
    let p3 := fun hu => cl432 hu
    let p4 := of_not_ne (fun hu => cl146 p2 p3 hu)
    let p5 := fun hu => cl412 p4 hu
    let p6 := of_not_ne (fun hu => cl445 a0 hu p5)
    let p7 := fun hu => cl302 p6 hu
    let p8 := of_not_ne (fun hu => cl154 p7 hu p5)
    let p9 := fun hu => cl264 hu p8
    let p10 := fun hu => cl203 hu p6
    let p11 := fun hu => cl418 hu
    let p12 := of_not_ne (fun hu => cl14 p10 p11 hu)
    let p13 := fun hu => cl202 p12 hu
    cl42 p0 p9 p13
  have cl473 : col 33 = 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl430 hu
    let p1 := fun hu => cl400 hu a1
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl395 p2 hu
    let p4 := fun hu => cl448 a0 hu
    let p5 := of_not_ne (fun hu => cl162 p3 hu p4)
    let p6 := fun hu => cl342 hu p5
    let p7 := fun hu => cl346 hu a1
    let p8 := of_not_ne (fun hu => cl90 hu p6 p7)
    let p9 := fun hu => cl338 p8 hu
    let p10 := fun hu => cl431 hu
    let p11 := fun hu => cl409 hu a1
    let p12 := fun hu => cl472 hu p11
    let p13 := fun hu => cl470 hu a1
    let p14 := of_not_ne (fun hu => cl62 p12 hu p13)
    let p15 := fun hu => cl447 hu a0
    let p16 := of_not_ne (fun hu => cl443 p14 p15 hu)
    let p17 := fun hu => cl236 p16 hu
    let p18 := fun hu => cl279 hu p5
    let p19 := of_not_ne (fun hu => cl50 p17 p18 hu)
    let p20 := fun hu => cl277 p19 hu
    cl138 p9 p10 p20
  have cl474 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl422 hu
    let p1 := fun hu => cl409 hu a0
    let p2 := fun hu => cl472 hu p1
    let p3 := fun hu => cl470 hu a0
    let p4 := of_not_ne (fun hu => cl62 p2 hu p3)
    let p5 := fun hu => cl430 hu
    let p6 := fun hu => cl400 hu a0
    let p7 := of_not_ne (fun hu => cl126 hu p5 p6)
    let p8 := fun hu => cl395 p7 hu
    let p9 := fun hu => cl473 hu a0
    let p10 := fun hu => cl467 hu
    let p11 := fun hu => cl446 p9 p10 hu p1
    let p12 := of_not_ne (fun hu => cl162 p8 hu p11)
    let p13 := fun hu => cl279 hu p12
    let p14 := fun hu => cl342 hu p12
    let p15 := fun hu => cl346 hu a0
    let p16 := of_not_ne (fun hu => cl90 hu p14 p15)
    let p17 := fun hu => cl338 p16 hu
    let p18 := fun hu => cl431 hu
    let p19 := of_not_ne (fun hu => cl138 p17 p18 hu)
    let p20 := fun hu => cl277 hu p19
    let p21 := of_not_ne (fun hu => cl50 hu p13 p20)
    let p22 := fun hu => cl236 hu p21
    let p23 := of_not_ne (fun hu => cl443 p4 hu p22)
    let p24 := fun hu => cl226 p23 hu
    let p25 := of_not_ne (fun hu => cl58 hu p0 p24)
    let p26 := fun hu => cl290 p25 hu
    let p27 := fun hu => cl418 hu
    let p28 := fun hu => cl469 hu p1
    let p29 := fun hu => cl442 hu p10 p1
    let p30 := of_not_ne (fun hu => cl134 p9 hu p29)
    let p31 := fun hu => cl261 hu p30
    let p32 := of_not_ne (fun hu => cl42 p28 p31 hu)
    let p33 := fun hu => cl202 hu p32
    let p34 := of_not_ne (fun hu => cl14 hu p27 p33)
    let p35 := fun hu => cl203 p34 hu
    let p36 := fun hu => cl232 p23 hu
    let p37 := of_not_ne (fun hu => cl66 p35 hu p36)
    let p38 := fun hu => cl303 p37 hu
    let p39 := fun hu => cl436 hu p9 p1
    let p40 := of_not_ne (fun hu => cl110 p10 p39 hu)
    let p41 := fun hu => cl435 p40 hu
    cl154 p26 p38 p41
  have cl475 : col 41 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl426 hu
    let p1 := fun hu => cl474 hu
    cl166 p0 a0 p1
  have cl476 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl345 a0 hu
    cl475 p0
  have cl477 : col 35 = 1 → False := fun a0 =>
    let p0 := fun hu => cl408 a0 hu
    cl475 p0
  have cl478 : col 12 = 0 → col 33 ≠ 0 → col 15 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl476 hu
    let p2 := fun hu => cl275 a0 hu
    let p3 := fun hu => cl431 hu
    let p4 := of_not_ne (fun hu => cl138 p2 p3 hu)
    let p5 := fun hu => cl340 hu p4
    let p6 := of_not_ne (fun hu => cl90 hu p1 p5)
    let p7 := fun hu => cl335 p6 hu
    let p8 := fun hu => cl429 hu
    let p9 := of_not_ne (fun hu => cl118 p7 p8 hu)
    let p10 := fun hu => cl388 p9 hu
    let p11 := fun hu => cl469 hu p10
    let p12 := fun hu => cl467 hu
    let p13 := fun hu => cl442 hu p12 p10
    let p14 := of_not_ne (fun hu => cl134 a1 hu p13)
    let p15 := fun hu => cl261 hu p14
    let p16 := of_not_ne (fun hu => cl42 p11 p15 hu)
    let p17 := fun hu => cl202 hu p16
    let p18 := of_not_ne (fun hu => cl14 hu p0 p17)
    let p19 := fun hu => cl422 hu
    let p20 := fun hu => cl236 hu a0
    let p21 := of_not_ne (fun hu => cl443 a2 hu p20)
    let p22 := fun hu => cl226 p21 hu
    let p23 := of_not_ne (fun hu => cl58 hu p19 p22)
    let p24 := fun hu => cl290 p23 hu
    let p25 := fun hu => cl436 hu a1 p10
    let p26 := of_not_ne (fun hu => cl110 p12 p25 hu)
    let p27 := fun hu => cl435 p26 hu
    let p28 := of_not_ne (fun hu => cl154 p24 hu p27)
    let p29 := fun hu => cl303 hu p28
    let p30 := fun hu => cl232 p21 hu
    let p31 := of_not_ne (fun hu => cl66 hu p29 p30)
    cl203 p18 p31
  have cl479 : col 40 = 0 → col 33 ≠ 0 → col 15 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl467 hu
    let p2 := fun hu => cl429 hu
    let p3 := fun hu => cl341 hu a0
    let p4 := fun hu => cl476 hu
    let p5 := of_not_ne (fun hu => cl90 p3 p4 hu)
    let p6 := fun hu => cl337 p5 hu
    let p7 := of_not_ne (fun hu => cl118 hu p2 p6)
    let p8 := fun hu => cl386 p7 hu
    let p9 := fun hu => cl477 hu
    let p10 := of_not_ne (fun hu => cl142 p8 p9 hu)
    let p11 := fun hu => cl382 hu p10
    let p12 := of_not_ne (fun hu => cl110 p1 hu p11)
    let p13 := fun hu => cl378 p12 hu
    let p14 := of_not_ne (fun hu => cl134 a1 p13 hu)
    let p15 := fun hu => cl406 p14 hu
    let p16 := of_not_ne (fun hu => cl146 hu p0 p15)
    let p17 := fun hu => cl410 p16 hu
    let p18 := fun hu => cl228 hu a2
    let p19 := fun hu => cl240 hu a2
    let p20 := fun hu => cl350 hu a0
    let p21 := fun hu => cl427 hu
    let p22 := of_not_ne (fun hu => cl94 p20 p21 hu)
    let p23 := fun hu => cl244 hu p22
    let p24 := of_not_ne (fun hu => cl26 hu p19 p23)
    let p25 := fun hu => cl233 p24 hu
    let p26 := fun hu => cl419 hu
    let p27 := of_not_ne (fun hu => cl34 p25 p26 hu)
    let p28 := fun hu => cl223 hu p27
    let p29 := of_not_ne (fun hu => cl22 hu p18 p28)
    let p30 := fun hu => cl224 p29 hu
    let p31 := fun hu => cl422 hu
    let p32 := of_not_ne (fun hu => cl58 p30 p31 hu)
    let p33 := fun hu => cl292 p32 hu
    let p34 := of_not_ne (fun hu => cl154 p17 hu p33)
    let p35 := fun hu => cl264 hu p34
    let p36 := fun hu => cl262 hu p14
    let p37 := of_not_ne (fun hu => cl42 hu p35 p36)
    let p38 := fun hu => cl200 hu p37
    let p39 := fun hu => cl418 hu
    let p40 := fun hu => cl230 p29 hu
    let p41 := fun hu => cl303 hu p34
    let p42 := of_not_ne (fun hu => cl66 p40 p41 hu)
    let p43 := fun hu => cl205 hu p42
    cl14 p38 p39 p43
  have cl480 : col 12 = 2 → col 33 ≠ 0 → col 15 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl467 hu
    let p2 := fun hu => cl429 hu
    let p3 := fun hu => cl431 hu
    let p4 := fun hu => cl277 a0 hu
    let p5 := of_not_ne (fun hu => cl138 hu p3 p4)
    let p6 := fun hu => cl338 hu p5
    let p7 := fun hu => cl476 hu
    let p8 := of_not_ne (fun hu => cl90 p6 p7 hu)
    let p9 := fun hu => cl337 p8 hu
    let p10 := of_not_ne (fun hu => cl118 hu p2 p9)
    let p11 := fun hu => cl386 p10 hu
    let p12 := fun hu => cl477 hu
    let p13 := of_not_ne (fun hu => cl142 p11 p12 hu)
    let p14 := fun hu => cl382 hu p13
    let p15 := of_not_ne (fun hu => cl110 p1 hu p14)
    let p16 := fun hu => cl378 p15 hu
    let p17 := of_not_ne (fun hu => cl134 a1 p16 hu)
    let p18 := fun hu => cl406 p17 hu
    let p19 := of_not_ne (fun hu => cl146 hu p0 p18)
    let p20 := fun hu => cl410 p19 hu
    let p21 := fun hu => cl228 hu a2
    let p22 := fun hu => cl240 hu a2
    let p23 := fun hu => cl238 hu a0
    let p24 := of_not_ne (fun hu => cl26 hu p22 p23)
    let p25 := fun hu => cl233 p24 hu
    let p26 := fun hu => cl419 hu
    let p27 := of_not_ne (fun hu => cl34 p25 p26 hu)
    let p28 := fun hu => cl223 hu p27
    let p29 := of_not_ne (fun hu => cl22 hu p21 p28)
    let p30 := fun hu => cl224 p29 hu
    let p31 := fun hu => cl422 hu
    let p32 := of_not_ne (fun hu => cl58 p30 p31 hu)
    let p33 := fun hu => cl292 p32 hu
    let p34 := of_not_ne (fun hu => cl154 p20 hu p33)
    let p35 := fun hu => cl264 hu p34
    let p36 := fun hu => cl262 hu p17
    let p37 := of_not_ne (fun hu => cl42 hu p35 p36)
    let p38 := fun hu => cl200 hu p37
    let p39 := fun hu => cl418 hu
    let p40 := fun hu => cl230 p29 hu
    let p41 := fun hu => cl303 hu p34
    let p42 := of_not_ne (fun hu => cl66 p40 p41 hu)
    let p43 := fun hu => cl205 hu p42
    cl14 p38 p39 p43
  have cl481 : col 33 ≠ 0 → col 15 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl476 hu
    let p1 := fun hu => cl479 hu a0 a1
    let p2 := fun hu => cl478 hu a0 a1
    let p3 := fun hu => cl480 hu a0 a1
    let p4 := of_not_ne (fun hu => cl50 p2 hu p3)
    let p5 := fun hu => cl279 p4 hu
    let p6 := of_not_ne (fun hu => cl162 p1 p5 hu)
    let p7 := fun hu => cl343 hu p6
    let p8 := of_not_ne (fun hu => cl90 hu p0 p7)
    let p9 := fun hu => cl335 p8 hu
    let p10 := fun hu => cl429 hu
    let p11 := fun hu => cl467 hu
    let p12 := of_not_ne (fun hu => cl446 a0 p11 p6 hu)
    let p13 := fun hu => cl388 hu p12
    cl118 p9 p10 p13
  have cl482 : col 15 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl481 hu a0)
    let p1 := fun hu => cl447 hu p0
    let p2 := of_not_ne (fun hu => cl443 a0 p1 hu)
    let p3 := fun hu => cl236 p2 hu
    let p4 := fun hu => cl476 hu
    let p5 := fun hu => cl477 hu
    let p6 := fun hu => cl173 hu p0
    let p7 := fun hu => cl417 hu
    let p8 := of_not_ne (fun hu => cl2 p6 p7 hu)
    let p9 := fun hu => cl178 p8 hu
    let p10 := of_not_ne (fun hu => cl142 hu p5 p9)
    let p11 := fun hu => cl386 hu p10
    let p12 := fun hu => cl429 hu
    let p13 := of_not_ne (fun hu => cl118 p11 p12 hu)
    let p14 := fun hu => cl337 hu p13
    let p15 := of_not_ne (fun hu => cl90 hu p4 p14)
    let p16 := fun hu => cl341 p15 hu
    let p17 := fun hu => cl448 p0 hu
    let p18 := of_not_ne (fun hu => cl162 p16 hu p17)
    let p19 := fun hu => cl279 hu p18
    let p20 := fun hu => cl338 p15 hu
    let p21 := fun hu => cl431 hu
    let p22 := of_not_ne (fun hu => cl138 p20 p21 hu)
    let p23 := fun hu => cl277 hu p22
    cl50 p3 p19 p23
  have cl483 : col 33 = 0 → False := fun a0 =>
    let p0 := fun hu => cl428 hu
    let p1 := fun hu => cl173 hu a0
    let p2 := fun hu => cl417 hu
    let p3 := of_not_ne (fun hu => cl2 p1 p2 hu)
    let p4 := fun hu => cl178 p3 hu
    let p5 := fun hu => cl472 hu p4
    let p6 := fun hu => cl482 hu
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl298 p7 hu
    let p9 := of_not_ne (fun hu => cl102 hu p0 p8)
    let p10 := fun hu => cl272 hu p9
    let p11 := fun hu => cl476 hu
    let p12 := fun hu => cl477 hu
    let p13 := of_not_ne (fun hu => cl142 hu p12 p4)
    let p14 := fun hu => cl386 hu p13
    let p15 := fun hu => cl429 hu
    let p16 := of_not_ne (fun hu => cl118 p14 p15 hu)
    let p17 := fun hu => cl337 hu p16
    let p18 := of_not_ne (fun hu => cl90 hu p11 p17)
    let p19 := fun hu => cl341 p18 hu
    let p20 := fun hu => cl448 a0 hu
    let p21 := of_not_ne (fun hu => cl162 p19 hu p20)
    let p22 := fun hu => cl279 hu p21
    let p23 := fun hu => cl338 p18 hu
    let p24 := fun hu => cl431 hu
    let p25 := of_not_ne (fun hu => cl138 p23 p24 hu)
    let p26 := fun hu => cl277 hu p25
    cl50 p10 p22 p26
  have cl484 : col 22 = 0 → False := fun a0 =>
    let p0 := fun hu => cl341 a0 hu
    let p1 := fun hu => cl483 hu
    let p2 := fun hu => cl467 hu
    let p3 := fun hu => cl335 a0 hu
    let p4 := fun hu => cl429 hu
    let p5 := of_not_ne (fun hu => cl118 p3 p4 hu)
    let p6 := fun hu => cl388 p5 hu
    let p7 := fun hu => cl446 p1 p2 hu p6
    let p8 := of_not_ne (fun hu => cl162 p0 hu p7)
    let p9 := fun hu => cl279 hu p8
    let p10 := fun hu => cl338 a0 hu
    let p11 := fun hu => cl431 hu
    let p12 := of_not_ne (fun hu => cl138 p10 p11 hu)
    let p13 := fun hu => cl277 hu p12
    let p14 := of_not_ne (fun hu => cl50 hu p9 p13)
    let p15 := fun hu => cl428 hu
    let p16 := fun hu => cl472 hu p6
    let p17 := fun hu => cl482 hu
    let p18 := of_not_ne (fun hu => cl62 p16 p17 hu)
    let p19 := fun hu => cl298 p18 hu
    let p20 := of_not_ne (fun hu => cl102 hu p15 p19)
    cl272 p14 p20
  have cl485 : col 22 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl484 hu
    let p1 := fun hu => cl476 hu
    cl90 p0 p1 a0
  have cl486 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl337 hu a0
    cl485 p0
  have cl487 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl340 hu a0
    cl485 p0
  have cl488 : col 40 = 2 → False := fun a0 =>
    let p0 := fun hu => cl343 hu a0
    cl485 p0
  have cl489 : col 29 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl429 hu
    let p1 := fun hu => cl486 hu
    cl118 a0 p0 p1
  have cl490 : col 34 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl487 hu
    cl138 a0 p0 p1
  have cl491 : col 35 = 0 → False := fun a0 =>
    let p0 := fun hu => cl386 hu a0
    cl489 p0
  have cl492 : col 12 = 0 → False := fun a0 =>
    let p0 := fun hu => cl275 a0 hu
    cl490 p0
  have cl493 : col 35 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl491 hu
    let p1 := fun hu => cl477 hu
    cl142 p0 p1 a0
  have cl495 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl382 a0 hu
    cl493 p0
  have cl497 : col 27 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl467 hu
    let p1 := fun hu => cl495 hu
    cl110 p0 a0 p1
  have cl498 : col 33 = 1 → False := fun a0 =>
    let p0 := fun hu => cl378 hu a0
    cl497 p0
  have cl499 : col 33 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl483 hu
    let p1 := fun hu => cl498 hu
    cl134 p0 p1 a0
  have cl500 : col 10 = 2 → False := fun a0 =>
    let p0 := fun hu => cl262 a0 hu
    cl499 p0
  have cl501 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl406 hu a0
    cl499 p0
  have cl502 : col 36 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl432 hu
    let p1 := fun hu => cl501 hu
    cl146 a0 p0 p1
  have cl503 : col 38 = 0 → False := fun a0 =>
    let p0 := fun hu => cl410 hu a0
    cl502 p0
  have cl504 : col 16 = 1 → col 5 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl231 hu a0
    let p1 := of_not_ne (fun hu => cl22 hu p0 a1)
    let p2 := fun hu => cl224 p1 hu
    let p3 := fun hu => cl422 hu
    let p4 := fun hu => cl503 hu
    let p5 := fun hu => cl303 a0 hu
    let p6 := of_not_ne (fun hu => cl154 p4 p5 hu)
    let p7 := fun hu => cl292 hu p6
    cl58 p2 p3 p7
  have cl505 : col 16 = 2 → False := fun a0 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl205 hu a0
    let p2 := of_not_ne (fun hu => cl14 hu p0 p1)
    let p3 := fun hu => cl200 p2 hu
    let p4 := fun hu => cl503 hu
    let p5 := fun hu => cl304 a0 hu
    let p6 := of_not_ne (fun hu => cl154 p4 hu p5)
    let p7 := fun hu => cl264 hu p6
    let p8 := fun hu => cl500 hu
    cl42 p3 p7 p8
  have cl506 : col 15 = 0 → False := fun a0 =>
    let p0 := fun hu => cl492 hu
    let p1 := fun hu => cl296 a0 hu
    let p2 := fun hu => cl428 hu
    let p3 := of_not_ne (fun hu => cl102 p1 p2 hu)
    let p4 := fun hu => cl274 hu p3
    let p5 := of_not_ne (fun hu => cl50 p0 hu p4)
    let p6 := fun hu => cl279 p5 hu
    let p7 := fun hu => cl488 hu
    let p8 := of_not_ne (fun hu => cl162 hu p6 p7)
    let p9 := fun hu => cl350 hu p8
    let p10 := fun hu => cl427 hu
    let p11 := fun hu => cl239 hu a0
    let p12 := fun hu => cl237 hu p5
    let p13 := of_not_ne (fun hu => cl26 p11 p12 hu)
    let p14 := fun hu => cl244 p13 hu
    cl94 p9 p10 p14
  have cl507 : col 15 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl506 hu
    let p1 := fun hu => cl482 hu
    cl62 p0 p1 a0
  have cl508 : col 5 = 2 → False := fun a0 =>
    let p0 := fun hu => cl229 a0 hu
    cl507 p0
  have cl510 : col 18 = 2 → False := fun a0 =>
    let p0 := fun hu => cl295 hu a0
    cl507 p0
  have cl512 : col 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl504 a0 hu)
    cl508 p0
  have cl513 : col 18 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl424 hu
    let p1 := fun hu => cl510 hu
    cl74 a0 p0 p1
  have cl515 : col 16 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl512 hu
    let p1 := fun hu => cl505 hu
    cl66 a0 p0 p1
  have cl516 : False := 
    let p0 := of_not_ne (fun hu => cl515 hu)
    let p1 := of_not_ne (fun hu => cl513 hu)
    cl299 p0 p1
  exact cl516
