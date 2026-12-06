import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27462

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

end PEqualNP.Outside.L_lib_27462

open PEqualNP.Outside.L_lib_27462 in
theorem PEqualNP.Outside.L_lib_27462 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 7), (0, 19), (0, 25), (1, 8), (1, 30), (1, 36), (2, 8), (2, 14), (2, 33), (2, 36), (3, 4), (3, 5), (3, 9), (3, 32), (4, 25), (4, 29), (4, 35), (5, 7), (5, 22), (5, 25), (6, 18), (6, 25), (6, 35), (7, 23), (8, 25), (8, 35), (9, 22), (9, 28), (9, 31), (10, 23), (10, 27), (10, 37), (11, 16), (11, 18), (11, 20), (11, 29), (12, 18), (12, 23), (12, 37), (13, 14), (13, 20), (13, 28), (13, 36), (14, 15), (14, 27), (15, 28), (15, 31), (15, 34), (16, 17), (16, 21), (16, 24), (17, 20), (17, 30), (17, 36), (18, 21), (18, 26), (19, 23), (19, 30), (20, 32), (21, 23), (22, 23), (23, 24), (23, 31), (23, 34), (24, 30), (26, 29), (26, 35), (26, 37), (27, 33), (27, 34), (28, 32), (29, 32), (33, 35), (33, 37)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 7) (col0 23) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 7), (0, 19), (0, 25), (1, 8), (1, 30), (1, 36), (2, 8), (2, 14), (2, 33), (2, 36), (3, 4), (3, 5), (3, 9), (3, 32), (4, 25), (4, 29), (4, 35), (5, 7), (5, 22), (5, 25), (6, 18), (6, 25), (6, 35), (7, 23), (8, 25), (8, 35), (9, 22), (9, 28), (9, 31), (10, 23), (10, 27), (10, 37), (11, 16), (11, 18), (11, 20), (11, 29), (12, 18), (12, 23), (12, 37), (13, 14), (13, 20), (13, 28), (13, 36), (14, 15), (14, 27), (15, 28), (15, 31), (15, 34), (16, 17), (16, 21), (16, 24), (17, 20), (17, 30), (17, 36), (18, 21), (18, 26), (19, 23), (19, 30), (20, 32), (21, 23), (22, 23), (23, 24), (23, 31), (23, 34), (24, 30), (26, 29), (26, 35), (26, 37), (27, 33), (27, 34), (28, 32), (29, 32), (33, 35), (33, 37)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 7) (col0 23) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 7 = 0 := perm_left (col0 7) (col0 23)
  have cv0 : col 23 = 1 := perm_right (col0 7) (col0 23) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have cl0 : col 7 ≠ 0 → False := fun h => h cu0
  have cl1 : col 23 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl9 : col 1 = 1 → col 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl15 : col 3 = 0 → col 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl16 : col 3 = 0 → col 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl57 : col 13 = 1 → col 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl59 : col 14 = 0 → col 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl64 : col 15 = 0 → col 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl76 : col 18 = 0 → col 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl84 : col 20 = 0 → col 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl85 : col 20 = 1 → col 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl105 : col 25 = 1 → col 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl112 : col 27 = 0 → col 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl115 : col 28 = 0 → col 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl117 : col 28 = 1 → col 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl119 : col 29 = 0 → col 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl124 : col 30 = 0 → col 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl132 : col 32 = 0 → col 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl155 : col 0 = 1 → col 1 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl156 : col 0 = 2 → col 1 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl157 : col 0 = 0 → col 7 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl162 : col 0 = 2 → col 19 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl164 : col 0 = 1 → col 25 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl165 : col 0 = 2 → col 25 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl166 : col 1 = 0 → col 8 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl167 : col 1 = 1 → col 8 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl168 : col 1 = 2 → col 8 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl169 : col 1 = 0 → col 30 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl170 : col 1 = 1 → col 30 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl171 : col 1 = 2 → col 30 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl172 : col 1 = 0 → col 36 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl173 : col 1 = 1 → col 36 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl174 : col 1 = 2 → col 36 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl175 : col 2 = 0 → col 8 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl176 : col 2 = 1 → col 8 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl177 : col 2 = 2 → col 8 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl178 : col 2 = 0 → col 14 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl179 : col 2 = 1 → col 14 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl180 : col 2 = 2 → col 14 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl181 : col 2 = 0 → col 33 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl182 : col 2 = 1 → col 33 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl183 : col 2 = 2 → col 33 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl184 : col 2 = 0 → col 36 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl185 : col 2 = 1 → col 36 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl186 : col 2 = 2 → col 36 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl187 : col 3 = 0 → col 4 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl188 : col 3 = 1 → col 4 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl189 : col 3 = 2 → col 4 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl191 : col 3 = 1 → col 5 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl192 : col 3 = 2 → col 5 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl193 : col 3 = 0 → col 9 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl194 : col 3 = 1 → col 9 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl195 : col 3 = 2 → col 9 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl196 : col 3 = 0 → col 32 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl197 : col 3 = 1 → col 32 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl198 : col 3 = 2 → col 32 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl199 : col 4 = 0 → col 25 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl200 : col 4 = 1 → col 25 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl201 : col 4 = 2 → col 25 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl202 : col 4 = 0 → col 29 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl203 : col 4 = 1 → col 29 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl204 : col 4 = 2 → col 29 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl205 : col 4 = 0 → col 35 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl206 : col 4 = 1 → col 35 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl207 : col 4 = 2 → col 35 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl208 : col 5 = 0 → col 7 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl213 : col 5 = 2 → col 22 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl215 : col 5 = 1 → col 25 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl216 : col 5 = 2 → col 25 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl229 : col 8 = 0 → col 25 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl230 : col 8 = 1 → col 25 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl231 : col 8 = 2 → col 25 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl232 : col 8 = 0 → col 35 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl233 : col 8 = 1 → col 35 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl234 : col 8 = 2 → col 35 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl235 : col 9 = 0 → col 22 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl238 : col 9 = 0 → col 28 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl239 : col 9 = 1 → col 28 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl240 : col 9 = 2 → col 28 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl241 : col 9 = 0 → col 31 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl243 : col 9 = 2 → col 31 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl245 : col 10 = 1 → col 23 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl247 : col 10 = 0 → col 27 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl249 : col 10 = 2 → col 27 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl250 : col 10 = 0 → col 37 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl252 : col 10 = 2 → col 37 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl253 : col 11 = 0 → col 16 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl254 : col 11 = 1 → col 16 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl255 : col 11 = 2 → col 16 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl256 : col 11 = 0 → col 18 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl257 : col 11 = 1 → col 18 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl258 : col 11 = 2 → col 18 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl259 : col 11 = 0 → col 20 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl260 : col 11 = 1 → col 20 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl261 : col 11 = 2 → col 20 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl262 : col 11 = 0 → col 29 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl263 : col 11 = 1 → col 29 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl264 : col 11 = 2 → col 29 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl265 : col 12 = 0 → col 18 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl267 : col 12 = 2 → col 18 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl269 : col 12 = 1 → col 23 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl271 : col 12 = 0 → col 37 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl273 : col 12 = 2 → col 37 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl274 : col 13 = 0 → col 14 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl275 : col 13 = 1 → col 14 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl276 : col 13 = 2 → col 14 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl277 : col 13 = 0 → col 20 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl278 : col 13 = 1 → col 20 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl279 : col 13 = 2 → col 20 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl280 : col 13 = 0 → col 28 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl281 : col 13 = 1 → col 28 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl282 : col 13 = 2 → col 28 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl283 : col 13 = 0 → col 36 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl284 : col 13 = 1 → col 36 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl285 : col 13 = 2 → col 36 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl286 : col 14 = 0 → col 15 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl287 : col 14 = 1 → col 15 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl288 : col 14 = 2 → col 15 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl289 : col 14 = 0 → col 27 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl290 : col 14 = 1 → col 27 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl291 : col 14 = 2 → col 27 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl292 : col 15 = 0 → col 28 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl293 : col 15 = 1 → col 28 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl294 : col 15 = 2 → col 28 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl295 : col 15 = 0 → col 31 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl297 : col 15 = 2 → col 31 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl298 : col 15 = 0 → col 34 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl300 : col 15 = 2 → col 34 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl301 : col 16 = 0 → col 17 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl302 : col 16 = 1 → col 17 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl303 : col 16 = 2 → col 17 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl304 : col 16 = 0 → col 21 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl306 : col 16 = 2 → col 21 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl307 : col 16 = 0 → col 24 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl309 : col 16 = 2 → col 24 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl310 : col 17 = 0 → col 20 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl311 : col 17 = 1 → col 20 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl312 : col 17 = 2 → col 20 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl314 : col 17 = 1 → col 30 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl315 : col 17 = 2 → col 30 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl316 : col 17 = 0 → col 36 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl317 : col 17 = 1 → col 36 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl318 : col 17 = 2 → col 36 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl319 : col 18 = 0 → col 21 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl321 : col 18 = 2 → col 21 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl322 : col 18 = 0 → col 26 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl323 : col 18 = 1 → col 26 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl324 : col 18 = 2 → col 26 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl326 : col 19 = 1 → col 23 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl328 : col 19 = 0 → col 30 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl331 : col 20 = 0 → col 32 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl332 : col 20 = 1 → col 32 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl333 : col 20 = 2 → col 32 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl335 : col 21 = 1 → col 23 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl338 : col 22 = 1 → col 23 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl341 : col 23 = 1 → col 24 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl344 : col 23 = 1 → col 31 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl347 : col 23 = 1 → col 34 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl349 : col 24 = 0 → col 30 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl351 : col 24 = 2 → col 30 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl352 : col 26 = 0 → col 29 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl353 : col 26 = 1 → col 29 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl354 : col 26 = 2 → col 29 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl355 : col 26 = 0 → col 35 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl356 : col 26 = 1 → col 35 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl357 : col 26 = 2 → col 35 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl358 : col 26 = 0 → col 37 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl359 : col 26 = 1 → col 37 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl360 : col 26 = 2 → col 37 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl361 : col 27 = 0 → col 33 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl362 : col 27 = 1 → col 33 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl363 : col 27 = 2 → col 33 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl364 : col 27 = 0 → col 34 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl366 : col 27 = 2 → col 34 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl367 : col 28 = 0 → col 32 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl368 : col 28 = 1 → col 32 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl369 : col 28 = 2 → col 32 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl370 : col 29 = 0 → col 32 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl371 : col 29 = 1 → col 32 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl372 : col 29 = 2 → col 32 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl373 : col 33 = 0 → col 35 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl374 : col 33 = 1 → col 35 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl375 : col 33 = 2 → col 35 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl376 : col 33 = 0 → col 37 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl377 : col 33 = 1 → col 37 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl378 : col 33 = 2 → col 37 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl383 : col 0 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl157 a0 p0
  have cl384 : col 5 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl208 a0 p0
  have cl385 : col 10 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl245 a0 p0
  have cl386 : col 12 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl269 a0 p0
  have cl387 : col 19 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl326 a0 p0
  have cl388 : col 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl335 a0 p0
  have cl389 : col 22 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl338 a0 p0
  have cl390 : col 24 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl341 p0 a0
  have cl391 : col 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl344 p0 a0
  have cl392 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl347 p0 a0
  have cl393 : col 34 = 2 → col 35 = 2 → col 36 = 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl387 hu
    let p2 := fun hu => cl383 hu
    let p3 := fun hu => cl385 hu
    let p4 := fun hu => cl252 hu a3
    let p5 := of_not_ne (fun hu => cl42 hu p3 p4)
    let p6 := fun hu => cl247 p5 hu
    let p7 := fun hu => cl366 hu a0
    let p8 := of_not_ne (fun hu => cl110 p6 hu p7)
    let p9 := fun hu => cl362 p8 hu
    let p10 := fun hu => cl375 hu a1
    let p11 := of_not_ne (fun hu => cl134 hu p9 p10)
    let p12 := fun hu => cl181 hu p11
    let p13 := fun hu => cl186 hu a2
    let p14 := of_not_ne (fun hu => cl10 p12 hu p13)
    let p15 := fun hu => cl176 p14 hu
    let p16 := fun hu => cl234 hu a1
    let p17 := of_not_ne (fun hu => cl34 hu p15 p16)
    let p18 := fun hu => cl166 hu p17
    let p19 := fun hu => cl174 hu a2
    let p20 := of_not_ne (fun hu => cl6 p18 hu p19)
    let p21 := fun hu => cl155 hu p20
    let p22 := of_not_ne (fun hu => cl2 p2 p21 hu)
    let p23 := fun hu => cl162 p22 hu
    let p24 := of_not_ne (fun hu => cl78 hu p1 p23)
    let p25 := fun hu => cl328 p24 hu
    let p26 := fun hu => cl170 p20 hu
    let p27 := of_not_ne (fun hu => cl122 p25 p26 hu)
    let p28 := fun hu => cl351 hu p27
    let p29 := of_not_ne (fun hu => cl98 hu p0 p28)
    let p30 := fun hu => cl307 hu p29
    let p31 := fun hu => cl391 hu
    let p32 := fun hu => cl389 hu
    let p33 := fun hu => cl384 hu
    let p34 := fun hu => cl229 p17 hu
    let p35 := fun hu => cl165 p22 hu
    let p36 := of_not_ne (fun hu => cl102 p34 hu p35)
    let p37 := fun hu => cl215 hu p36
    let p38 := of_not_ne (fun hu => cl22 p33 p37 hu)
    let p39 := fun hu => cl213 p38 hu
    let p40 := of_not_ne (fun hu => cl90 hu p32 p39)
    let p41 := fun hu => cl235 hu p40
    let p42 := fun hu => cl200 hu p36
    let p43 := fun hu => cl207 hu a1
    let p44 := of_not_ne (fun hu => cl18 hu p42 p43)
    let p45 := fun hu => cl187 hu p44
    let p46 := fun hu => cl192 hu p38
    let p47 := of_not_ne (fun hu => cl14 p45 hu p46)
    let p48 := fun hu => cl194 p47 hu
    let p49 := of_not_ne (fun hu => cl38 p41 p48 hu)
    let p50 := fun hu => cl243 p49 hu
    let p51 := of_not_ne (fun hu => cl126 hu p31 p50)
    let p52 := fun hu => cl295 hu p51
    let p53 := fun hu => cl300 hu a0
    let p54 := of_not_ne (fun hu => cl62 p52 hu p53)
    let p55 := fun hu => cl293 p54 hu
    let p56 := fun hu => cl240 p49 hu
    let p57 := of_not_ne (fun hu => cl114 hu p55 p56)
    let p58 := fun hu => cl280 hu p57
    let p59 := fun hu => cl285 hu a2
    let p60 := of_not_ne (fun hu => cl54 p58 hu p59)
    let p61 := fun hu => cl278 p60 hu
    let p62 := fun hu => cl367 p57 hu
    let p63 := fun hu => cl197 p47 hu
    let p64 := of_not_ne (fun hu => cl130 p62 p63 hu)
    let p65 := fun hu => cl333 hu p64
    let p66 := of_not_ne (fun hu => cl82 hu p61 p65)
    let p67 := fun hu => cl310 hu p66
    let p68 := fun hu => cl318 hu a2
    let p69 := of_not_ne (fun hu => cl70 p67 hu p68)
    let p70 := fun hu => cl302 hu p69
    let p71 := fun hu => cl259 hu p66
    let p72 := fun hu => cl202 p44 hu
    let p73 := fun hu => cl372 hu p64
    let p74 := of_not_ne (fun hu => cl118 p72 hu p73)
    let p75 := fun hu => cl263 hu p74
    let p76 := of_not_ne (fun hu => cl46 p71 p75 hu)
    let p77 := fun hu => cl255 p76 hu
    cl66 p30 p70 p77
  have cl394 : col 20 = 0 → col 11 ≠ 1 → col 16 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl310 hu a0
    let p1 := of_not_ne (fun hu => cl70 p0 hu a3)
    let p2 := fun hu => cl302 hu p1
    let p3 := fun hu => cl259 hu a0
    let p4 := of_not_ne (fun hu => cl46 p3 a1 hu)
    let p5 := fun hu => cl255 p4 hu
    cl66 a2 p2 p5
  have cl395 : col 13 = 0 → col 28 ≠ 2 → col 14 ≠ 1 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := of_not_ne (fun hu => cl114 p0 hu a1)
    let p2 := fun hu => cl293 hu p1
    let p3 := fun hu => cl274 a0 hu
    let p4 := of_not_ne (fun hu => cl58 p3 a2 hu)
    let p5 := fun hu => cl288 p4 hu
    cl62 a3 p2 p5
  have cl396 : col 2 = 1 → col 15 ≠ 0 → col 8 ≠ 2 → col 4 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl389 hu
    let p1 := fun hu => cl384 hu
    let p2 := fun hu => cl176 a0 hu
    let p3 := of_not_ne (fun hu => cl34 hu p2 a2)
    let p4 := fun hu => cl229 p3 hu
    let p5 := fun hu => cl383 hu
    let p6 := fun hu => cl166 hu p3
    let p7 := fun hu => cl174 hu a4
    let p8 := of_not_ne (fun hu => cl6 p6 hu p7)
    let p9 := fun hu => cl155 hu p8
    let p10 := of_not_ne (fun hu => cl2 p5 p9 hu)
    let p11 := fun hu => cl165 p10 hu
    let p12 := of_not_ne (fun hu => cl102 p4 hu p11)
    let p13 := fun hu => cl215 hu p12
    let p14 := of_not_ne (fun hu => cl22 p1 p13 hu)
    let p15 := fun hu => cl213 p14 hu
    let p16 := of_not_ne (fun hu => cl90 hu p0 p15)
    let p17 := fun hu => cl235 hu p16
    let p18 := fun hu => cl200 hu p12
    let p19 := of_not_ne (fun hu => cl18 hu p18 a3)
    let p20 := fun hu => cl187 hu p19
    let p21 := fun hu => cl192 hu p14
    let p22 := of_not_ne (fun hu => cl14 p20 hu p21)
    let p23 := fun hu => cl194 p22 hu
    let p24 := of_not_ne (fun hu => cl38 p17 p23 hu)
    let p25 := fun hu => cl240 p24 hu
    let p26 := fun hu => cl179 a0 hu
    let p27 := fun hu => cl395 hu p25 p26 a1
    let p28 := fun hu => cl285 hu a4
    let p29 := of_not_ne (fun hu => cl54 p27 hu p28)
    let p30 := fun hu => cl278 p29 hu
    let p31 := fun hu => cl281 p29 hu
    let p32 := of_not_ne (fun hu => cl114 hu p31 p25)
    let p33 := fun hu => cl367 p32 hu
    let p34 := fun hu => cl197 p22 hu
    let p35 := of_not_ne (fun hu => cl130 p33 p34 hu)
    let p36 := fun hu => cl333 hu p35
    let p37 := of_not_ne (fun hu => cl82 hu p30 p36)
    let p38 := fun hu => cl202 p19 hu
    let p39 := fun hu => cl372 hu p35
    let p40 := of_not_ne (fun hu => cl118 p38 hu p39)
    let p41 := fun hu => cl263 hu p40
    let p42 := fun hu => cl390 hu
    let p43 := fun hu => cl387 hu
    let p44 := fun hu => cl162 p10 hu
    let p45 := of_not_ne (fun hu => cl78 hu p43 p44)
    let p46 := fun hu => cl328 p45 hu
    let p47 := fun hu => cl170 p8 hu
    let p48 := of_not_ne (fun hu => cl122 p46 p47 hu)
    let p49 := fun hu => cl351 hu p48
    let p50 := of_not_ne (fun hu => cl98 hu p42 p49)
    let p51 := fun hu => cl307 hu p50
    let p52 := fun hu => cl318 hu a4
    cl394 p37 p41 p51 p52
  have cl397 : col 4 = 0 → col 3 ≠ 2 → col 25 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl384 hu
    let p1 := fun hu => cl187 hu a0
    let p2 := of_not_ne (fun hu => cl14 p1 hu a1)
    let p3 := fun hu => cl191 p2 hu
    let p4 := fun hu => cl199 a0 hu
    let p5 := of_not_ne (fun hu => cl102 p4 a2 hu)
    let p6 := fun hu => cl216 hu p5
    cl22 p0 p3 p6
  have cl398 : col 35 = 2 → col 36 = 2 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl386 hu
    let p1 := fun hu => cl273 hu a2
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl265 p2 hu
    let p4 := fun hu => cl391 hu
    let p5 := fun hu => cl392 hu
    let p6 := fun hu => cl393 hu a0 a1 a2
    let p7 := of_not_ne (fun hu => cl138 hu p5 p6)
    let p8 := fun hu => cl298 hu p7
    let p9 := fun hu => cl234 hu a0
    let p10 := fun hu => cl207 hu a0
    let p11 := fun hu => cl396 hu p8 p9 p10 a1
    let p12 := fun hu => cl186 hu a1
    let p13 := of_not_ne (fun hu => cl10 hu p11 p12)
    let p14 := fun hu => cl178 p13 hu
    let p15 := fun hu => cl385 hu
    let p16 := fun hu => cl252 hu a2
    let p17 := of_not_ne (fun hu => cl42 hu p15 p16)
    let p18 := fun hu => cl247 p17 hu
    let p19 := fun hu => cl181 p13 hu
    let p20 := fun hu => cl375 hu a0
    let p21 := of_not_ne (fun hu => cl134 p19 hu p20)
    let p22 := fun hu => cl362 hu p21
    let p23 := of_not_ne (fun hu => cl110 p18 p22 hu)
    let p24 := fun hu => cl291 hu p23
    let p25 := of_not_ne (fun hu => cl58 p14 hu p24)
    let p26 := fun hu => cl287 p25 hu
    let p27 := of_not_ne (fun hu => cl62 p8 p26 hu)
    let p28 := fun hu => cl297 p27 hu
    let p29 := of_not_ne (fun hu => cl126 hu p4 p28)
    let p30 := fun hu => cl241 hu p29
    let p31 := fun hu => cl275 hu p25
    let p32 := fun hu => cl285 hu a1
    let p33 := of_not_ne (fun hu => cl54 hu p31 p32)
    let p34 := fun hu => cl280 p33 hu
    let p35 := fun hu => cl294 p27 hu
    let p36 := of_not_ne (fun hu => cl114 p34 hu p35)
    let p37 := fun hu => cl239 hu p36
    let p38 := of_not_ne (fun hu => cl38 p30 p37 hu)
    let p39 := fun hu => cl195 hu p38
    let p40 := fun hu => cl175 p13 hu
    let p41 := of_not_ne (fun hu => cl34 p40 hu p9)
    let p42 := fun hu => cl230 p41 hu
    let p43 := fun hu => cl397 hu p39 p42
    let p44 := of_not_ne (fun hu => cl18 p43 hu p10)
    let p45 := fun hu => cl203 p44 hu
    let p46 := fun hu => cl188 hu p44
    let p47 := of_not_ne (fun hu => cl14 hu p46 p39)
    let p48 := fun hu => cl196 p47 hu
    let p49 := fun hu => cl368 p36 hu
    let p50 := of_not_ne (fun hu => cl130 p48 p49 hu)
    let p51 := fun hu => cl372 hu p50
    let p52 := of_not_ne (fun hu => cl118 hu p45 p51)
    let p53 := fun hu => cl352 hu p52
    let p54 := fun hu => cl357 hu a0
    let p55 := of_not_ne (fun hu => cl106 p53 hu p54)
    let p56 := fun hu => cl323 hu p55
    let p57 := fun hu => cl262 hu p52
    let p58 := fun hu => cl277 p33 hu
    let p59 := fun hu => cl333 hu p50
    let p60 := of_not_ne (fun hu => cl82 p58 hu p59)
    let p61 := fun hu => cl260 hu p60
    let p62 := of_not_ne (fun hu => cl46 p57 p61 hu)
    let p63 := fun hu => cl258 p62 hu
    cl74 p3 p56 p63
  have cl399 : col 32 = 2 → col 20 ≠ 0 → col 11 ≠ 2 → col 29 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl372 hu a0
    let p1 := of_not_ne (fun hu => cl118 hu a3 p0)
    let p2 := fun hu => cl262 hu p1
    let p3 := fun hu => cl333 hu a0
    let p4 := of_not_ne (fun hu => cl82 a1 hu p3)
    let p5 := fun hu => cl260 hu p4
    cl46 p2 p5 a2
  have cl401 : col 13 = 0 → col 4 ≠ 0 → col 9 = 2 → col 36 = 2 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := fun hu => cl240 a2 hu
    let p2 := of_not_ne (fun hu => cl114 p0 hu p1)
    let p3 := fun hu => cl368 p2 hu
    let p4 := fun hu => cl277 a0 hu
    let p5 := fun hu => cl386 hu
    let p6 := fun hu => cl273 hu a4
    let p7 := of_not_ne (fun hu => cl50 hu p5 p6)
    let p8 := fun hu => cl265 p7 hu
    let p9 := fun hu => cl391 hu
    let p10 := fun hu => cl243 a2 hu
    let p11 := of_not_ne (fun hu => cl126 hu p9 p10)
    let p12 := fun hu => cl295 hu p11
    let p13 := of_not_ne (fun hu => cl395 a0 p1 hu p12)
    let p14 := fun hu => cl179 hu p13
    let p15 := fun hu => cl186 hu a3
    let p16 := of_not_ne (fun hu => cl10 hu p14 p15)
    let p17 := fun hu => cl181 p16 hu
    let p18 := fun hu => cl378 hu a4
    let p19 := of_not_ne (fun hu => cl134 p17 hu p18)
    let p20 := fun hu => cl374 p19 hu
    let p21 := fun hu => cl398 hu a3 a4
    let p22 := of_not_ne (fun hu => cl142 hu p20 p21)
    let p23 := fun hu => cl355 hu p22
    let p24 := fun hu => cl360 hu a4
    let p25 := of_not_ne (fun hu => cl106 p23 hu p24)
    let p26 := fun hu => cl323 hu p25
    let p27 := of_not_ne (fun hu => cl74 p8 p26 hu)
    let p28 := fun hu => cl258 hu p27
    let p29 := fun hu => cl353 p25 hu
    let p30 := fun hu => cl399 hu p4 p28 p29
    let p31 := of_not_ne (fun hu => cl130 hu p3 p30)
    let p32 := fun hu => cl196 hu p31
    let p33 := fun hu => cl195 hu a2
    let p34 := of_not_ne (fun hu => cl14 p32 hu p33)
    let p35 := fun hu => cl188 p34 hu
    let p36 := fun hu => cl370 hu p31
    let p37 := of_not_ne (fun hu => cl118 p36 p29 hu)
    let p38 := fun hu => cl204 hu p37
    cl18 a1 p35 p38
  have cl402 : col 33 = 1 → col 14 ≠ 1 → col 2 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl182 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a2)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl362 hu a0
    let p4 := of_not_ne (fun hu => cl110 a3 p3 hu)
    let p5 := fun hu => cl291 hu p4
    cl58 p2 a1 p5
  have cl403 : col 30 = 0 → col 1 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl383 hu
    let p1 := fun hu => cl169 hu a0
    let p2 := of_not_ne (fun hu => cl6 p1 hu a1)
    let p3 := fun hu => cl155 hu p2
    let p4 := fun hu => cl328 hu a0
    let p5 := fun hu => cl387 hu
    let p6 := of_not_ne (fun hu => cl78 p4 p5 hu)
    let p7 := fun hu => cl162 hu p6
    cl2 p0 p3 p7
  have cl404 : col 4 ≠ 0 → col 20 ≠ 0 → col 9 = 2 → col 36 = 2 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl401 hu a0 a2 a3 a4
    let p1 := fun hu => cl285 hu a3
    let p2 := of_not_ne (fun hu => cl54 p0 hu p1)
    let p3 := fun hu => cl275 p2 hu
    let p4 := fun hu => cl186 hu a3
    let p5 := fun hu => cl385 hu
    let p6 := fun hu => cl252 hu a4
    let p7 := of_not_ne (fun hu => cl42 hu p5 p6)
    let p8 := fun hu => cl247 p7 hu
    let p9 := fun hu => cl402 hu p3 p4 p8
    let p10 := fun hu => cl378 hu a4
    let p11 := of_not_ne (fun hu => cl134 hu p9 p10)
    let p12 := fun hu => cl373 p11 hu
    let p13 := fun hu => cl398 hu a3 a4
    let p14 := of_not_ne (fun hu => cl142 p12 hu p13)
    let p15 := fun hu => cl356 hu p14
    let p16 := fun hu => cl360 hu a4
    let p17 := of_not_ne (fun hu => cl106 hu p15 p16)
    let p18 := fun hu => cl352 p17 hu
    let p19 := fun hu => cl281 p2 hu
    let p20 := fun hu => cl240 a2 hu
    let p21 := of_not_ne (fun hu => cl114 hu p19 p20)
    let p22 := fun hu => cl367 p21 hu
    let p23 := fun hu => cl278 p2 hu
    let p24 := of_not_ne (fun hu => cl82 a1 p23 hu)
    let p25 := fun hu => cl333 p24 hu
    let p26 := of_not_ne (fun hu => cl130 p22 hu p25)
    let p27 := fun hu => cl371 hu p26
    let p28 := fun hu => cl206 hu p14
    let p29 := of_not_ne (fun hu => cl18 a0 p28 hu)
    let p30 := fun hu => cl204 p29 hu
    cl118 p18 p27 p30
  have cl405 : col 20 ≠ 0 → col 9 = 2 → col 36 = 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl240 a1 hu
    let p1 := of_not_ne (fun hu => cl404 hu a0 a1 a2 a3)
    let p2 := fun hu => cl205 p1 hu
    let p3 := fun hu => cl398 hu a2 a3
    let p4 := of_not_ne (fun hu => cl142 p2 hu p3)
    let p5 := fun hu => cl374 hu p4
    let p6 := fun hu => cl378 hu a3
    let p7 := of_not_ne (fun hu => cl134 hu p5 p6)
    let p8 := fun hu => cl181 hu p7
    let p9 := fun hu => cl186 hu a2
    let p10 := of_not_ne (fun hu => cl10 p8 hu p9)
    let p11 := fun hu => cl179 p10 hu
    let p12 := fun hu => cl391 hu
    let p13 := fun hu => cl243 a1 hu
    let p14 := of_not_ne (fun hu => cl126 hu p12 p13)
    let p15 := fun hu => cl295 hu p14
    let p16 := fun hu => cl395 hu p0 p11 p15
    let p17 := fun hu => cl285 hu a2
    let p18 := of_not_ne (fun hu => cl54 p16 hu p17)
    let p19 := fun hu => cl281 p18 hu
    let p20 := of_not_ne (fun hu => cl114 hu p19 p0)
    let p21 := fun hu => cl367 p20 hu
    let p22 := fun hu => cl187 hu p1
    let p23 := fun hu => cl195 hu a1
    let p24 := of_not_ne (fun hu => cl14 p22 hu p23)
    let p25 := fun hu => cl197 p24 hu
    let p26 := fun hu => cl278 p18 hu
    let p27 := of_not_ne (fun hu => cl82 a0 p26 hu)
    let p28 := fun hu => cl333 p27 hu
    cl130 p21 p25 p28
  have cl406 : col 9 = 2 → col 36 = 2 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl405 hu a0 a1 a2)
    let p1 := fun hu => cl277 hu p0
    let p2 := fun hu => cl285 hu a1
    let p3 := of_not_ne (fun hu => cl54 p1 hu p2)
    let p4 := fun hu => cl275 p3 hu
    let p5 := fun hu => cl186 hu a1
    let p6 := fun hu => cl385 hu
    let p7 := fun hu => cl252 hu a2
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl247 p8 hu
    let p10 := fun hu => cl402 hu p4 p5 p9
    let p11 := fun hu => cl378 hu a2
    let p12 := of_not_ne (fun hu => cl134 hu p10 p11)
    let p13 := fun hu => cl373 p12 hu
    let p14 := fun hu => cl398 hu a1 a2
    let p15 := of_not_ne (fun hu => cl142 p13 hu p14)
    let p16 := fun hu => cl206 hu p15
    let p17 := fun hu => cl356 hu p15
    let p18 := fun hu => cl360 hu a2
    let p19 := of_not_ne (fun hu => cl106 hu p17 p18)
    let p20 := fun hu => cl352 p19 hu
    let p21 := fun hu => cl390 hu
    let p22 := fun hu => cl174 hu a1
    let p23 := fun hu => cl403 hu p22
    let p24 := fun hu => cl310 hu p0
    let p25 := fun hu => cl318 hu a1
    let p26 := of_not_ne (fun hu => cl70 p24 hu p25)
    let p27 := fun hu => cl314 p26 hu
    let p28 := of_not_ne (fun hu => cl122 p23 p27 hu)
    let p29 := fun hu => cl351 hu p28
    let p30 := of_not_ne (fun hu => cl98 hu p21 p29)
    let p31 := fun hu => cl307 hu p30
    let p32 := of_not_ne (fun hu => cl394 p0 hu p31 p25)
    let p33 := fun hu => cl263 p32 hu
    let p34 := of_not_ne (fun hu => cl118 p20 p33 hu)
    let p35 := fun hu => cl204 hu p34
    let p36 := of_not_ne (fun hu => cl18 hu p16 p35)
    let p37 := fun hu => cl187 hu p36
    let p38 := fun hu => cl331 p0 hu
    let p39 := fun hu => cl372 p34 hu
    let p40 := of_not_ne (fun hu => cl130 p38 hu p39)
    let p41 := fun hu => cl197 hu p40
    let p42 := fun hu => cl195 hu a0
    cl14 p37 p41 p42
  have cl407 : col 25 = 2 → col 8 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl231 hu a0
    let p1 := of_not_ne (fun hu => cl34 hu a1 p0)
    let p2 := fun hu => cl166 hu p1
    let p3 := fun hu => cl383 hu
    let p4 := fun hu => cl165 hu a0
    let p5 := of_not_ne (fun hu => cl2 p3 hu p4)
    let p6 := fun hu => cl155 p5 hu
    cl6 p2 p6 a2
  have cl408 : col 20 = 0 → col 11 ≠ 1 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl318 hu a2
    let p1 := of_not_ne (fun hu => cl394 a0 a1 hu p0)
    let p2 := fun hu => cl307 p1 hu
    let p3 := fun hu => cl390 hu
    let p4 := of_not_ne (fun hu => cl98 p2 p3 hu)
    let p5 := fun hu => cl174 hu a2
    let p6 := fun hu => cl403 hu p5
    let p7 := fun hu => cl310 hu a0
    let p8 := of_not_ne (fun hu => cl70 p7 hu p0)
    let p9 := fun hu => cl314 p8 hu
    let p10 := of_not_ne (fun hu => cl122 p6 p9 hu)
    cl351 p4 p10
  have cl409 : col 3 = 1 → col 9 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl194 a0 hu
    let p1 := of_not_ne (fun hu => cl38 hu p0 a1)
    let p2 := fun hu => cl235 p1 hu
    let p3 := fun hu => cl389 hu
    let p4 := fun hu => cl384 hu
    let p5 := fun hu => cl191 a0 hu
    let p6 := of_not_ne (fun hu => cl22 p4 p5 hu)
    let p7 := fun hu => cl213 p6 hu
    cl90 p2 p3 p7
  have cl410 : col 3 = 0 → col 20 ≠ 1 → col 29 ≠ 0 → col 4 ≠ 1 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl187 a0 hu
    let p1 := of_not_ne (fun hu => cl18 p0 a3 hu)
    let p2 := fun hu => cl204 p1 hu
    let p3 := of_not_ne (fun hu => cl118 a2 hu p2)
    let p4 := fun hu => cl263 hu p3
    let p5 := fun hu => cl408 hu p4 a4
    let p6 := of_not_ne (fun hu => cl82 p5 a1 hu)
    let p7 := fun hu => cl196 a0 hu
    let p8 := fun hu => cl371 p3 hu
    let p9 := of_not_ne (fun hu => cl130 p7 p8 hu)
    cl333 p6 p9
  have cl411 : col 3 = 2 → col 25 ≠ 2 → col 4 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl189 a0 hu
    let p1 := of_not_ne (fun hu => cl18 hu a2 p0)
    let p2 := fun hu => cl199 p1 hu
    let p3 := fun hu => cl384 hu
    let p4 := fun hu => cl192 a0 hu
    let p5 := of_not_ne (fun hu => cl22 p3 hu p4)
    let p6 := fun hu => cl215 p5 hu
    cl102 p2 p6 a1
  have cl412 : col 33 = 0 → col 9 ≠ 2 → col 35 ≠ 2 → col 36 = 2 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl409 hu a1
    let p1 := fun hu => cl181 hu a0
    let p2 := fun hu => cl186 hu a3
    let p3 := of_not_ne (fun hu => cl10 p1 hu p2)
    let p4 := fun hu => cl176 p3 hu
    let p5 := fun hu => cl174 hu a3
    let p6 := fun hu => cl407 hu p4 p5
    let p7 := fun hu => cl373 a0 hu
    let p8 := of_not_ne (fun hu => cl142 p7 hu a2)
    let p9 := fun hu => cl206 hu p8
    let p10 := fun hu => cl411 hu p6 p9
    let p11 := of_not_ne (fun hu => cl14 hu p0 p10)
    let p12 := fun hu => cl356 hu p8
    let p13 := of_not_ne (fun hu => cl106 hu p12 a4)
    let p14 := fun hu => cl352 p13 hu
    let p15 := of_not_ne (fun hu => cl410 p11 hu p14 p9 a3)
    let p16 := fun hu => cl278 hu p15
    let p17 := fun hu => cl285 hu a3
    let p18 := of_not_ne (fun hu => cl54 hu p16 p17)
    let p19 := fun hu => cl280 p18 hu
    let p20 := fun hu => cl193 p11 hu
    let p21 := of_not_ne (fun hu => cl38 p20 hu a1)
    let p22 := fun hu => cl239 p21 hu
    let p23 := fun hu => cl196 p11 hu
    let p24 := fun hu => cl332 p15 hu
    let p25 := of_not_ne (fun hu => cl130 p23 p24 hu)
    let p26 := fun hu => cl369 hu p25
    cl114 p19 p22 p26
  have cl413 : col 36 = 2 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl391 hu
    let p1 := fun hu => cl392 hu
    let p2 := fun hu => cl385 hu
    let p3 := fun hu => cl252 hu a1
    let p4 := of_not_ne (fun hu => cl42 hu p2 p3)
    let p5 := fun hu => cl247 p4 hu
    let p6 := fun hu => cl406 hu a0 a1
    let p7 := fun hu => cl398 hu a0 a1
    let p8 := fun hu => cl360 hu a1
    let p9 := fun hu => cl412 hu p6 p7 a0 p8
    let p10 := fun hu => cl378 hu a1
    let p11 := of_not_ne (fun hu => cl134 p9 hu p10)
    let p12 := fun hu => cl362 hu p11
    let p13 := of_not_ne (fun hu => cl110 p5 p12 hu)
    let p14 := fun hu => cl366 p13 hu
    let p15 := of_not_ne (fun hu => cl138 hu p1 p14)
    let p16 := fun hu => cl298 hu p15
    let p17 := fun hu => cl186 hu a0
    let p18 := of_not_ne (fun hu => cl402 p11 hu p17 p5)
    let p19 := fun hu => cl287 p18 hu
    let p20 := of_not_ne (fun hu => cl62 p16 p19 hu)
    let p21 := fun hu => cl297 p20 hu
    let p22 := of_not_ne (fun hu => cl126 hu p0 p21)
    let p23 := fun hu => cl241 hu p22
    let p24 := fun hu => cl275 hu p18
    let p25 := fun hu => cl285 hu a0
    let p26 := of_not_ne (fun hu => cl54 hu p24 p25)
    let p27 := fun hu => cl280 p26 hu
    let p28 := fun hu => cl294 p20 hu
    let p29 := of_not_ne (fun hu => cl114 p27 hu p28)
    let p30 := fun hu => cl239 hu p29
    cl38 p23 p30 p6
  have cl414 : col 33 = 1 → col 2 ≠ 2 → col 15 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl402 a0 hu a1 a3)
    let p1 := fun hu => cl287 p0 hu
    let p2 := of_not_ne (fun hu => cl62 hu p1 a2)
    let p3 := fun hu => cl392 hu
    let p4 := fun hu => cl362 hu a0
    let p5 := of_not_ne (fun hu => cl110 a3 p4 hu)
    let p6 := fun hu => cl366 p5 hu
    let p7 := of_not_ne (fun hu => cl138 hu p3 p6)
    cl298 p2 p7
  have cl415 : col 2 = 1 → col 9 = 0 → col 13 ≠ 1 → col 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl179 a0 hu
    let p1 := fun hu => cl185 a0 hu
    let p2 := of_not_ne (fun hu => cl146 hu p1 a3)
    let p3 := fun hu => cl283 hu p2
    let p4 := of_not_ne (fun hu => cl54 p3 a2 hu)
    let p5 := fun hu => cl276 p4 hu
    let p6 := of_not_ne (fun hu => cl58 hu p0 p5)
    let p7 := fun hu => cl286 p6 hu
    let p8 := fun hu => cl238 a1 hu
    let p9 := fun hu => cl282 p4 hu
    let p10 := of_not_ne (fun hu => cl114 p8 hu p9)
    let p11 := fun hu => cl293 hu p10
    let p12 := fun hu => cl241 a1 hu
    let p13 := fun hu => cl391 hu
    let p14 := of_not_ne (fun hu => cl126 p12 p13 hu)
    let p15 := fun hu => cl297 hu p14
    cl62 p7 p11 p15
  have cl416 : col 2 ≠ 2 → col 2 ≠ 1 → col 15 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl10 hu a1 a0)
    let p1 := fun hu => cl181 p0 hu
    let p2 := fun hu => cl378 hu a3
    let p3 := of_not_ne (fun hu => cl134 p1 hu p2)
    let p4 := fun hu => cl385 hu
    let p5 := fun hu => cl252 hu a3
    let p6 := of_not_ne (fun hu => cl42 hu p4 p5)
    let p7 := fun hu => cl247 p6 hu
    cl414 p3 a0 a2 p7
  have cl417 : col 14 = 0 → col 9 = 0 → col 13 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl286 a0 hu
    let p1 := fun hu => cl241 a1 hu
    let p2 := fun hu => cl391 hu
    let p3 := of_not_ne (fun hu => cl126 p1 p2 hu)
    let p4 := fun hu => cl297 hu p3
    let p5 := of_not_ne (fun hu => cl62 p0 hu p4)
    let p6 := fun hu => cl238 a1 hu
    let p7 := fun hu => cl274 hu a0
    let p8 := of_not_ne (fun hu => cl54 p7 a2 hu)
    let p9 := fun hu => cl282 p8 hu
    let p10 := of_not_ne (fun hu => cl114 p6 hu p9)
    cl293 p5 p10
  have cl418 : col 9 = 0 → col 13 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl417 hu a0 a1
    let p1 := fun hu => cl413 hu a2
    let p2 := fun hu => cl415 hu a0 a1 p1
    let p3 := fun hu => cl241 a0 hu
    let p4 := fun hu => cl391 hu
    let p5 := of_not_ne (fun hu => cl126 p3 p4 hu)
    let p6 := fun hu => cl297 hu p5
    let p7 := of_not_ne (fun hu => cl416 hu p2 p6 a2)
    let p8 := fun hu => cl180 p7 hu
    let p9 := of_not_ne (fun hu => cl58 p0 hu p8)
    let p10 := fun hu => cl287 p9 hu
    let p11 := of_not_ne (fun hu => cl62 hu p10 p6)
    let p12 := fun hu => cl298 p11 hu
    let p13 := fun hu => cl392 hu
    let p14 := fun hu => cl385 hu
    let p15 := fun hu => cl252 hu a2
    let p16 := of_not_ne (fun hu => cl42 hu p14 p15)
    let p17 := fun hu => cl247 p16 hu
    let p18 := fun hu => cl290 p9 hu
    let p19 := of_not_ne (fun hu => cl110 p17 p18 hu)
    let p20 := fun hu => cl366 p19 hu
    cl138 p12 p13 p20
  have cl419 : col 14 = 1 → col 15 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl287 a0 hu
    let p1 := of_not_ne (fun hu => cl62 hu p0 a1)
    let p2 := fun hu => cl298 p1 hu
    let p3 := fun hu => cl392 hu
    let p4 := fun hu => cl290 a0 hu
    let p5 := of_not_ne (fun hu => cl110 a2 p4 hu)
    let p6 := fun hu => cl366 p5 hu
    cl138 p2 p3 p6
  have cl420 : col 14 = 2 → col 15 ≠ 2 → col 13 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl276 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu a2 p0)
    let p2 := fun hu => cl283 p1 hu
    let p3 := fun hu => cl180 hu a0
    let p4 := of_not_ne (fun hu => cl416 p3 hu a1 a3)
    let p5 := fun hu => cl185 p4 hu
    let p6 := fun hu => cl413 hu a3
    cl146 p2 p5 p6
  have cl421 : col 3 = 2 → col 29 ≠ 0 → col 4 ≠ 1 → col 17 ≠ 0 → col 8 ≠ 1 → col 32 ≠ 0 → col 20 ≠ 2 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl388 hu
    let p2 := fun hu => cl198 a0 hu
    let p3 := of_not_ne (fun hu => cl130 a5 hu p2)
    let p4 := fun hu => cl332 hu p3
    let p5 := of_not_ne (fun hu => cl82 hu p4 a6)
    let p6 := fun hu => cl259 hu p5
    let p7 := fun hu => cl371 hu p3
    let p8 := of_not_ne (fun hu => cl118 a1 p7 hu)
    let p9 := fun hu => cl264 hu p8
    let p10 := of_not_ne (fun hu => cl46 p6 hu p9)
    let p11 := fun hu => cl257 p10 hu
    let p12 := of_not_ne (fun hu => cl74 a7 p11 hu)
    let p13 := fun hu => cl321 p12 hu
    let p14 := of_not_ne (fun hu => cl86 hu p1 p13)
    let p15 := fun hu => cl304 hu p14
    let p16 := fun hu => cl254 p10 hu
    let p17 := of_not_ne (fun hu => cl66 p15 p16 hu)
    let p18 := fun hu => cl309 p17 hu
    let p19 := of_not_ne (fun hu => cl98 hu p0 p18)
    let p20 := fun hu => cl349 p19 hu
    let p21 := fun hu => cl303 p17 hu
    let p22 := of_not_ne (fun hu => cl70 a3 hu p21)
    let p23 := fun hu => cl314 p22 hu
    let p24 := of_not_ne (fun hu => cl411 a0 hu a2)
    let p25 := of_not_ne (fun hu => cl407 p24 a4 hu)
    let p26 := fun hu => cl171 p25 hu
    cl122 p20 p23 p26
  have cl422 : col 1 = 2 → col 25 ≠ 2 → col 8 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl168 a0 hu
    let p1 := of_not_ne (fun hu => cl34 hu a2 p0)
    let p2 := fun hu => cl229 p1 hu
    let p3 := fun hu => cl383 hu
    let p4 := fun hu => cl156 hu a0
    let p5 := of_not_ne (fun hu => cl2 p3 hu p4)
    let p6 := fun hu => cl164 p5 hu
    cl102 p2 p6 a1
  have cl423 : col 35 = 1 → col 2 = 1 → col 32 ≠ 0 → col 20 ≠ 2 → col 3 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl356 hu a0
    let p1 := fun hu => cl360 hu a5
    let p2 := of_not_ne (fun hu => cl106 hu p0 p1)
    let p3 := fun hu => cl352 p2 hu
    let p4 := fun hu => cl206 hu a0
    let p5 := fun hu => cl185 a1 hu
    let p6 := fun hu => cl413 hu a5
    let p7 := of_not_ne (fun hu => cl146 hu p5 p6)
    let p8 := fun hu => cl316 hu p7
    let p9 := fun hu => cl176 a1 hu
    let p10 := fun hu => cl386 hu
    let p11 := fun hu => cl273 hu a5
    let p12 := of_not_ne (fun hu => cl50 hu p10 p11)
    let p13 := fun hu => cl265 p12 hu
    let p14 := fun hu => cl421 hu p3 p4 p8 p9 a2 a3 p13
    let p15 := of_not_ne (fun hu => cl14 hu a4 p14)
    let p16 := fun hu => cl187 p15 hu
    let p17 := of_not_ne (fun hu => cl18 p16 p4 hu)
    let p18 := fun hu => cl204 p17 hu
    let p19 := of_not_ne (fun hu => cl118 p3 hu p18)
    let p20 := fun hu => cl263 hu p19
    let p21 := fun hu => cl390 hu
    let p22 := fun hu => cl201 p17 hu
    let p23 := fun hu => cl422 hu p22 p9
    let p24 := fun hu => cl403 hu p23
    let p25 := fun hu => cl172 hu p7
    let p26 := of_not_ne (fun hu => cl6 p25 hu p23)
    let p27 := fun hu => cl170 p26 hu
    let p28 := of_not_ne (fun hu => cl122 p24 p27 hu)
    let p29 := fun hu => cl351 hu p28
    let p30 := of_not_ne (fun hu => cl98 hu p21 p29)
    let p31 := fun hu => cl307 hu p30
    let p32 := fun hu => cl315 hu p28
    let p33 := fun hu => cl394 hu p20 p31 p32
    let p34 := of_not_ne (fun hu => cl70 p8 hu p32)
    let p35 := fun hu => cl311 p34 hu
    cl82 p33 p35 a3
  have cl424 : col 25 ≠ 2 → col 25 ≠ 0 → col 4 ≠ 2 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl102 a1 hu a0)
    let p1 := fun hu => cl200 hu p0
    let p2 := fun hu => cl411 hu a0 p1
    let p3 := of_not_ne (fun hu => cl14 hu a3 p2)
    let p4 := of_not_ne (fun hu => cl18 hu p1 a2)
    cl187 p3 p4
  have cl425 : col 16 = 2 → col 30 ≠ 2 → col 17 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl309 a0 hu
    let p2 := of_not_ne (fun hu => cl98 hu p0 p1)
    let p3 := fun hu => cl349 p2 hu
    let p4 := fun hu => cl303 a0 hu
    let p5 := of_not_ne (fun hu => cl70 a2 hu p4)
    let p6 := fun hu => cl314 p5 hu
    cl122 p3 p6 a1
  have cl426 : col 16 = 0 → col 25 ≠ 1 → col 4 ≠ 2 → col 17 ≠ 0 → col 8 ≠ 1 → col 32 ≠ 0 → col 20 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl386 hu
    let p1 := fun hu => cl273 hu a7
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl265 p2 hu
    let p4 := fun hu => cl304 a0 hu
    let p5 := fun hu => cl388 hu
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl321 hu p6
    let p8 := of_not_ne (fun hu => cl74 p3 hu p7)
    let p9 := fun hu => cl323 p8 hu
    let p10 := fun hu => cl360 hu a7
    let p11 := of_not_ne (fun hu => cl106 hu p9 p10)
    let p12 := fun hu => cl352 p11 hu
    let p13 := fun hu => cl253 hu a0
    let p14 := fun hu => cl257 hu p8
    let p15 := of_not_ne (fun hu => cl46 p13 p14 hu)
    let p16 := fun hu => cl264 p15 hu
    let p17 := of_not_ne (fun hu => cl118 p12 hu p16)
    let p18 := fun hu => cl203 hu p17
    let p19 := of_not_ne (fun hu => cl18 hu p18 a2)
    let p20 := fun hu => cl421 hu p12 p18 a3 a4 a5 a6 p3
    cl397 p19 p20 a1
  have cl427 : col 29 = 2 → col 11 ≠ 1 → col 32 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl264 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a1 p0)
    let p2 := fun hu => cl259 p1 hu
    let p3 := fun hu => cl372 a0 hu
    let p4 := of_not_ne (fun hu => cl130 a2 hu p3)
    let p5 := fun hu => cl332 hu p4
    cl82 p2 p5 a3
  have cl428 : col 29 ≠ 0 → col 29 ≠ 2 → col 25 ≠ 1 → col 4 ≠ 2 → col 17 ≠ 0 → col 8 ≠ 1 → col 32 ≠ 0 → col 20 ≠ 2 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl118 a0 hu a1)
    let p1 := fun hu => cl203 hu p0
    let p2 := of_not_ne (fun hu => cl18 hu p1 a3)
    let p3 := fun hu => cl421 hu a0 p1 a4 a5 a6 a7 a8
    cl397 p2 p3 a2
  have cl429 : col 2 ≠ 2 → col 32 ≠ 0 → col 20 ≠ 2 → col 15 ≠ 2 → col 3 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl386 hu
    let p1 := fun hu => cl273 hu a5
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl265 p2 hu
    let p4 := of_not_ne (fun hu => cl416 a0 hu a3 a5)
    let p5 := fun hu => cl176 p4 hu
    let p6 := fun hu => cl182 p4 hu
    let p7 := fun hu => cl378 hu a5
    let p8 := of_not_ne (fun hu => cl134 hu p6 p7)
    let p9 := fun hu => cl373 p8 hu
    let p10 := fun hu => cl423 hu p4 a1 a2 a4 a5
    let p11 := of_not_ne (fun hu => cl142 p9 p10 hu)
    let p12 := fun hu => cl234 hu p11
    let p13 := of_not_ne (fun hu => cl34 hu p5 p12)
    let p14 := fun hu => cl229 p13 hu
    let p15 := fun hu => cl207 hu p11
    let p16 := of_not_ne (fun hu => cl424 hu p14 p15 a4)
    let p17 := fun hu => cl105 hu p16
    let p18 := fun hu => cl185 p4 hu
    let p19 := fun hu => cl413 hu a5
    let p20 := of_not_ne (fun hu => cl146 hu p18 p19)
    let p21 := fun hu => cl316 hu p20
    let p22 := fun hu => cl426 hu p17 p15 p21 p5 a1 a2 a5
    let p23 := of_not_ne (fun hu => cl407 p16 p5 hu)
    let p24 := fun hu => cl171 p23 hu
    let p25 := fun hu => cl425 hu p24 p21
    let p26 := of_not_ne (fun hu => cl66 p22 hu p25)
    let p27 := fun hu => cl254 hu p26
    let p28 := fun hu => cl427 hu p27 a1 a2
    let p29 := of_not_ne (fun hu => cl428 hu p28 p17 p15 p21 p5 a1 a2 p3)
    let p30 := fun hu => cl352 hu p29
    let p31 := fun hu => cl360 hu a5
    let p32 := of_not_ne (fun hu => cl106 p30 hu p31)
    let p33 := fun hu => cl323 hu p32
    let p34 := fun hu => cl262 hu p29
    let p35 := of_not_ne (fun hu => cl46 p34 p27 hu)
    let p36 := fun hu => cl258 p35 hu
    cl74 p3 p33 p36
  have cl430 : col 29 = 0 → col 8 ≠ 2 → col 20 ≠ 2 → col 3 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl262 hu a0
    let p1 := fun hu => cl386 hu
    let p2 := fun hu => cl273 hu a4
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl265 p3 hu
    let p5 := fun hu => cl352 hu a0
    let p6 := fun hu => cl360 hu a4
    let p7 := of_not_ne (fun hu => cl106 p5 hu p6)
    let p8 := fun hu => cl323 hu p7
    let p9 := of_not_ne (fun hu => cl74 p4 p8 hu)
    let p10 := fun hu => cl258 hu p9
    let p11 := of_not_ne (fun hu => cl46 p0 hu p10)
    let p12 := fun hu => cl260 p11 hu
    let p13 := of_not_ne (fun hu => cl82 hu p12 a2)
    let p14 := fun hu => cl310 hu p13
    let p15 := fun hu => cl388 hu
    let p16 := fun hu => cl321 p9 hu
    let p17 := of_not_ne (fun hu => cl86 hu p15 p16)
    let p18 := fun hu => cl304 hu p17
    let p19 := fun hu => cl254 p11 hu
    let p20 := of_not_ne (fun hu => cl66 p18 p19 hu)
    let p21 := fun hu => cl303 p20 hu
    let p22 := of_not_ne (fun hu => cl70 p14 hu p21)
    let p23 := fun hu => cl317 p22 hu
    let p24 := fun hu => cl413 hu a4
    let p25 := of_not_ne (fun hu => cl146 hu p23 p24)
    let p26 := fun hu => cl172 hu p25
    let p27 := of_not_ne (fun hu => cl425 p20 hu p14)
    let p28 := fun hu => cl171 hu p27
    let p29 := of_not_ne (fun hu => cl6 p26 hu p28)
    let p30 := fun hu => cl167 p29 hu
    let p31 := fun hu => cl407 hu p30 p28
    let p32 := of_not_ne (fun hu => cl34 hu p30 a1)
    let p33 := fun hu => cl229 p32 hu
    let p34 := of_not_ne (fun hu => cl424 p31 p33 hu a3)
    let p35 := fun hu => cl232 p32 hu
    let p36 := fun hu => cl356 p7 hu
    let p37 := of_not_ne (fun hu => cl142 p35 p36 hu)
    cl207 p34 p37
  have cl431 : col 11 = 1 → col 8 ≠ 2 → col 20 ≠ 2 → col 3 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl260 a0 hu
    let p1 := of_not_ne (fun hu => cl82 hu p0 a2)
    let p2 := fun hu => cl310 hu p1
    let p3 := fun hu => cl388 hu
    let p4 := fun hu => cl386 hu
    let p5 := fun hu => cl273 hu a4
    let p6 := of_not_ne (fun hu => cl50 hu p4 p5)
    let p7 := fun hu => cl265 p6 hu
    let p8 := fun hu => cl257 a0 hu
    let p9 := of_not_ne (fun hu => cl74 p7 p8 hu)
    let p10 := fun hu => cl321 p9 hu
    let p11 := of_not_ne (fun hu => cl86 hu p3 p10)
    let p12 := fun hu => cl304 hu p11
    let p13 := fun hu => cl254 a0 hu
    let p14 := of_not_ne (fun hu => cl66 p12 p13 hu)
    let p15 := fun hu => cl303 p14 hu
    let p16 := of_not_ne (fun hu => cl70 p2 hu p15)
    let p17 := fun hu => cl317 p16 hu
    let p18 := fun hu => cl413 hu a4
    let p19 := of_not_ne (fun hu => cl146 hu p17 p18)
    let p20 := fun hu => cl172 hu p19
    let p21 := of_not_ne (fun hu => cl425 p14 hu p2)
    let p22 := fun hu => cl171 hu p21
    let p23 := of_not_ne (fun hu => cl6 p20 hu p22)
    let p24 := fun hu => cl167 p23 hu
    let p25 := of_not_ne (fun hu => cl34 hu p24 a1)
    let p26 := fun hu => cl407 hu p24 p22
    let p27 := fun hu => cl430 hu a1 a2 a3 a4
    let p28 := fun hu => cl263 a0 hu
    let p29 := of_not_ne (fun hu => cl118 p27 p28 hu)
    let p30 := fun hu => cl204 hu p29
    let p31 := of_not_ne (fun hu => cl424 p26 hu p30 a3)
    cl229 p25 p31
  have cl432 : col 15 ≠ 2 → col 9 ≠ 2 → col 13 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl418 hu a2 a3
    let p1 := of_not_ne (fun hu => cl38 p0 hu a1)
    let p2 := fun hu => cl239 p1 hu
    let p3 := fun hu => cl385 hu
    let p4 := fun hu => cl252 hu a3
    let p5 := of_not_ne (fun hu => cl42 hu p3 p4)
    let p6 := fun hu => cl247 p5 hu
    let p7 := fun hu => cl419 hu a0 p6
    let p8 := fun hu => cl420 hu a0 a2 a3
    let p9 := of_not_ne (fun hu => cl58 hu p7 p8)
    let p10 := fun hu => cl274 hu p9
    let p11 := of_not_ne (fun hu => cl54 p10 a2 hu)
    let p12 := fun hu => cl282 p11 hu
    let p13 := of_not_ne (fun hu => cl114 hu p2 p12)
    let p14 := fun hu => cl367 p13 hu
    let p15 := fun hu => cl279 p11 hu
    let p16 := fun hu => cl409 hu a1
    let p17 := of_not_ne (fun hu => cl429 hu p14 p15 a0 p16 a3)
    let p18 := fun hu => cl177 p17 hu
    let p19 := fun hu => cl431 hu p18 p15 p16 a3
    let p20 := fun hu => cl390 hu
    let p21 := fun hu => cl430 hu p18 p15 p16 a3
    let p22 := fun hu => cl427 hu p19 p14 p15
    let p23 := of_not_ne (fun hu => cl118 p21 hu p22)
    let p24 := fun hu => cl371 p23 hu
    let p25 := of_not_ne (fun hu => cl130 p14 p24 hu)
    let p26 := fun hu => cl198 hu p25
    let p27 := of_not_ne (fun hu => cl14 hu p16 p26)
    let p28 := fun hu => cl187 p27 hu
    let p29 := fun hu => cl203 hu p23
    let p30 := of_not_ne (fun hu => cl18 p28 p29 hu)
    let p31 := fun hu => cl201 p30 hu
    let p32 := fun hu => cl353 hu p23
    let p33 := fun hu => cl360 hu a3
    let p34 := of_not_ne (fun hu => cl106 hu p32 p33)
    let p35 := fun hu => cl355 p34 hu
    let p36 := fun hu => cl207 p30 hu
    let p37 := of_not_ne (fun hu => cl142 p35 hu p36)
    let p38 := fun hu => cl233 hu p37
    let p39 := fun hu => cl422 hu p31 p38
    let p40 := fun hu => cl403 hu p39
    let p41 := of_not_ne (fun hu => cl34 hu p38 p18)
    let p42 := fun hu => cl166 hu p41
    let p43 := of_not_ne (fun hu => cl6 p42 hu p39)
    let p44 := fun hu => cl170 p43 hu
    let p45 := of_not_ne (fun hu => cl122 p40 p44 hu)
    let p46 := fun hu => cl351 hu p45
    let p47 := of_not_ne (fun hu => cl98 hu p20 p46)
    let p48 := fun hu => cl307 hu p47
    let p49 := fun hu => cl315 hu p45
    let p50 := fun hu => cl394 hu p19 p48 p49
    let p51 := fun hu => cl173 p43 hu
    let p52 := fun hu => cl413 hu a3
    let p53 := of_not_ne (fun hu => cl146 hu p51 p52)
    let p54 := fun hu => cl316 hu p53
    let p55 := of_not_ne (fun hu => cl70 p54 hu p49)
    let p56 := fun hu => cl311 p55 hu
    cl82 p50 p56 p15
  have cl433 : col 11 ≠ 1 → col 29 ≠ 0 → col 20 ≠ 2 → col 32 ≠ 0 → col 3 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl427 hu a0 a3 a2
    let p2 := of_not_ne (fun hu => cl118 a1 hu p1)
    let p3 := fun hu => cl371 p2 hu
    let p4 := of_not_ne (fun hu => cl130 a3 p3 hu)
    let p5 := fun hu => cl198 hu p4
    let p6 := of_not_ne (fun hu => cl14 hu a4 p5)
    let p7 := fun hu => cl187 p6 hu
    let p8 := fun hu => cl203 hu p2
    let p9 := of_not_ne (fun hu => cl18 p7 p8 hu)
    let p10 := fun hu => cl201 p9 hu
    let p11 := fun hu => cl353 hu p2
    let p12 := fun hu => cl360 hu a5
    let p13 := of_not_ne (fun hu => cl106 hu p11 p12)
    let p14 := fun hu => cl355 p13 hu
    let p15 := fun hu => cl207 p9 hu
    let p16 := of_not_ne (fun hu => cl142 p14 hu p15)
    let p17 := fun hu => cl233 hu p16
    let p18 := fun hu => cl422 hu p10 p17
    let p19 := fun hu => cl403 hu p18
    let p20 := fun hu => cl374 hu p16
    let p21 := fun hu => cl378 hu a5
    let p22 := of_not_ne (fun hu => cl134 hu p20 p21)
    let p23 := fun hu => cl181 hu p22
    let p24 := fun hu => cl423 p16 hu a3 a2 a4 a5
    let p25 := of_not_ne (fun hu => cl10 p23 p24 hu)
    let p26 := fun hu => cl177 p25 hu
    let p27 := of_not_ne (fun hu => cl34 hu p17 p26)
    let p28 := fun hu => cl166 hu p27
    let p29 := of_not_ne (fun hu => cl6 p28 hu p18)
    let p30 := fun hu => cl170 p29 hu
    let p31 := of_not_ne (fun hu => cl122 p19 p30 hu)
    let p32 := fun hu => cl351 hu p31
    let p33 := of_not_ne (fun hu => cl98 hu p0 p32)
    let p34 := fun hu => cl307 hu p33
    let p35 := fun hu => cl315 hu p31
    let p36 := fun hu => cl394 hu a0 p34 p35
    let p37 := fun hu => cl173 p29 hu
    let p38 := fun hu => cl413 hu a5
    let p39 := of_not_ne (fun hu => cl146 hu p37 p38)
    let p40 := fun hu => cl316 hu p39
    let p41 := of_not_ne (fun hu => cl70 p40 hu p35)
    let p42 := fun hu => cl311 p41 hu
    cl82 p36 p42 a2
  have cl434 : col 29 ≠ 0 → col 20 ≠ 2 → col 32 ≠ 0 → col 3 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl433 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl260 p0 hu
    let p2 := of_not_ne (fun hu => cl82 hu p1 a1)
    let p3 := fun hu => cl310 hu p2
    let p4 := fun hu => cl388 hu
    let p5 := fun hu => cl386 hu
    let p6 := fun hu => cl273 hu a4
    let p7 := of_not_ne (fun hu => cl50 hu p5 p6)
    let p8 := fun hu => cl265 p7 hu
    let p9 := fun hu => cl257 p0 hu
    let p10 := of_not_ne (fun hu => cl74 p8 p9 hu)
    let p11 := fun hu => cl321 p10 hu
    let p12 := of_not_ne (fun hu => cl86 hu p4 p11)
    let p13 := fun hu => cl304 hu p12
    let p14 := fun hu => cl254 p0 hu
    let p15 := of_not_ne (fun hu => cl66 p13 p14 hu)
    let p16 := fun hu => cl303 p15 hu
    let p17 := of_not_ne (fun hu => cl70 p3 hu p16)
    let p18 := fun hu => cl317 p17 hu
    let p19 := fun hu => cl413 hu a4
    let p20 := of_not_ne (fun hu => cl146 hu p18 p19)
    let p21 := fun hu => cl184 hu p20
    let p22 := of_not_ne (fun hu => cl431 p0 hu a1 a3 a4)
    let p23 := fun hu => cl231 p22 hu
    let p24 := fun hu => cl263 p0 hu
    let p25 := of_not_ne (fun hu => cl118 a0 p24 hu)
    let p26 := fun hu => cl204 hu p25
    let p27 := of_not_ne (fun hu => cl424 p23 hu p26 a3)
    let p28 := fun hu => cl199 hu p27
    let p29 := of_not_ne (fun hu => cl18 p28 hu p26)
    let p30 := fun hu => cl206 p29 hu
    let p31 := fun hu => cl234 p22 hu
    let p32 := of_not_ne (fun hu => cl142 hu p30 p31)
    let p33 := fun hu => cl373 hu p32
    let p34 := fun hu => cl378 hu a4
    let p35 := of_not_ne (fun hu => cl134 p33 hu p34)
    let p36 := fun hu => cl182 hu p35
    let p37 := fun hu => cl177 hu p22
    cl10 p21 p36 p37
  have cl435 : col 9 ≠ 2 → col 13 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl418 hu a1 a2
    let p1 := of_not_ne (fun hu => cl38 p0 hu a0)
    let p2 := fun hu => cl239 p1 hu
    let p3 := of_not_ne (fun hu => cl432 hu a0 a1 a2)
    let p4 := fun hu => cl294 p3 hu
    let p5 := of_not_ne (fun hu => cl114 hu p2 p4)
    let p6 := fun hu => cl280 hu p5
    let p7 := of_not_ne (fun hu => cl54 p6 a1 hu)
    let p8 := fun hu => cl279 p7 hu
    let p9 := fun hu => cl367 p5 hu
    let p10 := fun hu => cl409 hu a0
    let p11 := of_not_ne (fun hu => cl434 hu p8 p9 p10 a2)
    let p12 := fun hu => cl262 hu p11
    let p13 := fun hu => cl386 hu
    let p14 := fun hu => cl273 hu a2
    let p15 := of_not_ne (fun hu => cl50 hu p13 p14)
    let p16 := fun hu => cl265 p15 hu
    let p17 := fun hu => cl352 hu p11
    let p18 := fun hu => cl360 hu a2
    let p19 := of_not_ne (fun hu => cl106 p17 hu p18)
    let p20 := fun hu => cl323 hu p19
    let p21 := of_not_ne (fun hu => cl74 p16 p20 hu)
    let p22 := fun hu => cl258 hu p21
    let p23 := of_not_ne (fun hu => cl46 p12 hu p22)
    let p24 := fun hu => cl260 p23 hu
    let p25 := of_not_ne (fun hu => cl82 hu p24 p8)
    let p26 := fun hu => cl310 hu p25
    let p27 := fun hu => cl388 hu
    let p28 := fun hu => cl321 p21 hu
    let p29 := of_not_ne (fun hu => cl86 hu p27 p28)
    let p30 := fun hu => cl304 hu p29
    let p31 := fun hu => cl254 p23 hu
    let p32 := of_not_ne (fun hu => cl66 p30 p31 hu)
    let p33 := fun hu => cl303 p32 hu
    let p34 := of_not_ne (fun hu => cl70 p26 hu p33)
    let p35 := fun hu => cl356 p19 hu
    let p36 := of_not_ne (fun hu => cl430 p11 hu p8 p10 a2)
    let p37 := fun hu => cl234 p36 hu
    let p38 := of_not_ne (fun hu => cl142 hu p35 p37)
    let p39 := fun hu => cl373 hu p38
    let p40 := fun hu => cl378 hu a2
    let p41 := of_not_ne (fun hu => cl134 p39 hu p40)
    let p42 := fun hu => cl182 hu p41
    let p43 := fun hu => cl177 hu p36
    let p44 := of_not_ne (fun hu => cl10 hu p42 p43)
    let p45 := fun hu => cl184 p44 hu
    let p46 := fun hu => cl413 hu a2
    let p47 := of_not_ne (fun hu => cl146 p45 hu p46)
    cl317 p34 p47
  have cl436 : col 8 = 2 → col 2 ≠ 0 → col 35 ≠ 1 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl234 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu a2 p0)
    let p2 := fun hu => cl373 hu p1
    let p3 := fun hu => cl177 hu a0
    let p4 := of_not_ne (fun hu => cl10 a1 hu p3)
    let p5 := fun hu => cl182 p4 hu
    cl134 p2 p5 a3
  have cl437 : col 29 = 0 → col 20 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl202 hu a0
    let p1 := fun hu => cl262 hu a0
    let p2 := fun hu => cl386 hu
    let p3 := fun hu => cl273 hu a2
    let p4 := of_not_ne (fun hu => cl50 hu p2 p3)
    let p5 := fun hu => cl265 p4 hu
    let p6 := fun hu => cl352 hu a0
    let p7 := fun hu => cl360 hu a2
    let p8 := of_not_ne (fun hu => cl106 p6 hu p7)
    let p9 := fun hu => cl323 hu p8
    let p10 := of_not_ne (fun hu => cl74 p5 p9 hu)
    let p11 := fun hu => cl258 hu p10
    let p12 := of_not_ne (fun hu => cl46 p1 hu p11)
    let p13 := fun hu => cl260 p12 hu
    let p14 := of_not_ne (fun hu => cl82 hu p13 a1)
    let p15 := fun hu => cl310 hu p14
    let p16 := fun hu => cl388 hu
    let p17 := fun hu => cl321 p10 hu
    let p18 := of_not_ne (fun hu => cl86 hu p16 p17)
    let p19 := fun hu => cl304 hu p18
    let p20 := fun hu => cl254 p12 hu
    let p21 := of_not_ne (fun hu => cl66 p19 p20 hu)
    let p22 := fun hu => cl303 p21 hu
    let p23 := of_not_ne (fun hu => cl70 p15 hu p22)
    let p24 := fun hu => cl317 p23 hu
    let p25 := fun hu => cl413 hu a2
    let p26 := of_not_ne (fun hu => cl146 hu p24 p25)
    let p27 := fun hu => cl184 hu p26
    let p28 := fun hu => cl356 p8 hu
    let p29 := fun hu => cl378 hu a2
    let p30 := fun hu => cl436 hu p27 p28 p29
    let p31 := of_not_ne (fun hu => cl430 a0 p30 a1 hu a2)
    let p32 := fun hu => cl188 p31 hu
    let p33 := of_not_ne (fun hu => cl18 p0 p32 hu)
    let p34 := fun hu => cl172 hu p26
    let p35 := of_not_ne (fun hu => cl425 p21 hu p15)
    let p36 := fun hu => cl171 hu p35
    let p37 := of_not_ne (fun hu => cl6 p34 hu p36)
    let p38 := fun hu => cl167 p37 hu
    let p39 := of_not_ne (fun hu => cl34 hu p38 p30)
    let p40 := fun hu => cl232 p39 hu
    let p41 := of_not_ne (fun hu => cl142 p40 p28 hu)
    cl207 p33 p41
  have cl438 : col 30 = 2 → col 32 ≠ 1 → col 17 ≠ 0 → col 29 ≠ 0 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl315 hu a0
    let p1 := of_not_ne (fun hu => cl70 a2 hu p0)
    let p2 := fun hu => cl311 p1 hu
    let p3 := of_not_ne (fun hu => cl82 hu p2 a4)
    let p4 := fun hu => cl390 hu
    let p5 := fun hu => cl351 hu a0
    let p6 := of_not_ne (fun hu => cl98 hu p4 p5)
    let p7 := fun hu => cl307 hu p6
    let p8 := of_not_ne (fun hu => cl394 p3 hu p7 p0)
    let p9 := fun hu => cl263 p8 hu
    let p10 := fun hu => cl331 p3 hu
    let p11 := of_not_ne (fun hu => cl130 p10 a1 hu)
    let p12 := fun hu => cl372 hu p11
    cl118 a3 p9 p12
  have cl439 : col 11 = 1 → col 16 ≠ 2 → col 18 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl254 a0 hu
    let p1 := of_not_ne (fun hu => cl66 hu p0 a1)
    let p2 := fun hu => cl304 p1 hu
    let p3 := fun hu => cl388 hu
    let p4 := fun hu => cl257 a0 hu
    let p5 := of_not_ne (fun hu => cl74 a2 p4 hu)
    let p6 := fun hu => cl321 p5 hu
    cl86 p2 p3 p6
  have cl440 : col 8 = 1 → col 35 ≠ 0 → col 4 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl230 a0 hu
    let p1 := fun hu => cl397 hu a3 p0
    let p2 := of_not_ne (fun hu => cl18 p1 a2 hu)
    let p3 := fun hu => cl233 a0 hu
    let p4 := of_not_ne (fun hu => cl142 a1 p3 hu)
    cl207 p2 p4
  have cl441 : col 1 ≠ 2 → col 30 ≠ 2 → col 1 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl403 hu a0
    let p1 := of_not_ne (fun hu => cl6 a2 hu a0)
    let p2 := fun hu => cl170 p1 hu
    cl122 p0 p2 a1
  have cl442 : col 3 = 1 → col 36 = 0 → col 29 ≠ 0 → col 20 ≠ 2 → col 3 ≠ 2 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl197 a0 hu
    let p1 := fun hu => cl316 hu a1
    let p2 := fun hu => cl438 hu p0 p1 a2 a3
    let p3 := fun hu => cl172 hu a1
    let p4 := of_not_ne (fun hu => cl441 hu p2 p3)
    let p5 := fun hu => cl384 hu
    let p6 := fun hu => cl191 a0 hu
    let p7 := of_not_ne (fun hu => cl22 p5 p6 hu)
    let p8 := fun hu => cl216 p7 hu
    let p9 := of_not_ne (fun hu => cl422 p4 p8 hu)
    let p10 := fun hu => cl188 a0 hu
    let p11 := of_not_ne (fun hu => cl440 p9 hu p10 a4)
    let p12 := fun hu => cl355 hu p11
    let p13 := of_not_ne (fun hu => cl106 p12 hu a5)
    let p14 := fun hu => cl353 p13 hu
    let p15 := fun hu => cl205 hu p11
    let p16 := of_not_ne (fun hu => cl18 p15 p10 hu)
    let p17 := fun hu => cl204 p16 hu
    cl118 a2 p14 p17
  have cl443 : col 3 ≠ 1 → col 20 ≠ 2 → col 3 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl14 hu a0 a2)
    let p1 := fun hu => cl196 p0 hu
    let p2 := of_not_ne (fun hu => cl434 hu a1 p1 a0 a3)
    cl437 p2 a1 a3
  have cl444 : col 8 = 1 → col 4 ≠ 1 → col 29 ≠ 0 → col 3 ≠ 2 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl440 a0 hu a1 a3)
    let p1 := fun hu => cl355 hu p0
    let p2 := of_not_ne (fun hu => cl106 p1 hu a4)
    let p3 := fun hu => cl230 a0 hu
    let p4 := fun hu => cl397 hu a3 p3
    let p5 := of_not_ne (fun hu => cl18 p4 a1 hu)
    let p6 := fun hu => cl204 p5 hu
    let p7 := of_not_ne (fun hu => cl118 a2 hu p6)
    cl353 p2 p7
  have cl445 : col 20 ≠ 2 → col 3 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl437 hu a0 a2
    let p1 := of_not_ne (fun hu => cl443 hu a0 a1 a2)
    let p2 := fun hu => cl360 hu a2
    let p3 := fun hu => cl442 p1 hu p0 a0 a1 p2
    let p4 := fun hu => cl413 hu a2
    let p5 := of_not_ne (fun hu => cl146 p3 hu p4)
    let p6 := fun hu => cl185 hu p5
    let p7 := fun hu => cl173 hu p5
    let p8 := fun hu => cl384 hu
    let p9 := fun hu => cl191 p1 hu
    let p10 := of_not_ne (fun hu => cl22 p8 p9 hu)
    let p11 := fun hu => cl216 p10 hu
    let p12 := fun hu => cl188 p1 hu
    let p13 := fun hu => cl444 hu p12 p0 a1 p2
    let p14 := fun hu => cl422 hu p11 p13
    let p15 := of_not_ne (fun hu => cl6 hu p7 p14)
    let p16 := fun hu => cl166 p15 hu
    let p17 := of_not_ne (fun hu => cl34 p16 p13 hu)
    let p18 := fun hu => cl177 hu p17
    let p19 := of_not_ne (fun hu => cl10 hu p6 p18)
    let p20 := fun hu => cl181 p19 hu
    let p21 := fun hu => cl378 hu a2
    let p22 := of_not_ne (fun hu => cl134 p20 hu p21)
    let p23 := fun hu => cl374 p22 hu
    let p24 := fun hu => cl234 p17 hu
    let p25 := of_not_ne (fun hu => cl142 hu p23 p24)
    let p26 := fun hu => cl355 hu p25
    let p27 := of_not_ne (fun hu => cl106 p26 hu p2)
    let p28 := fun hu => cl353 p27 hu
    let p29 := fun hu => cl205 hu p25
    let p30 := of_not_ne (fun hu => cl18 p29 p12 hu)
    let p31 := fun hu => cl204 p30 hu
    cl118 p0 p28 p31
  have cl446 : col 13 ≠ 1 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl435 hu a0 a1)
    let p1 := fun hu => cl195 hu p0
    let p2 := of_not_ne (fun hu => cl445 hu p1 a1)
    let p3 := fun hu => cl279 hu p2
    let p4 := of_not_ne (fun hu => cl54 hu a0 p3)
    let p5 := fun hu => cl280 p4 hu
    let p6 := fun hu => cl240 p0 hu
    let p7 := of_not_ne (fun hu => cl114 p5 hu p6)
    let p8 := fun hu => cl368 p7 hu
    let p9 := fun hu => cl333 p2 hu
    let p10 := of_not_ne (fun hu => cl130 hu p8 p9)
    let p11 := fun hu => cl370 hu p10
    let p12 := fun hu => cl391 hu
    let p13 := fun hu => cl243 p0 hu
    let p14 := of_not_ne (fun hu => cl126 hu p12 p13)
    let p15 := fun hu => cl295 hu p14
    let p16 := of_not_ne (fun hu => cl395 p4 p6 hu p15)
    let p17 := fun hu => cl179 hu p16
    let p18 := fun hu => cl283 p4 hu
    let p19 := fun hu => cl413 hu a1
    let p20 := of_not_ne (fun hu => cl146 p18 hu p19)
    let p21 := fun hu => cl173 hu p20
    let p22 := fun hu => cl384 hu
    let p23 := fun hu => cl196 hu p10
    let p24 := of_not_ne (fun hu => cl14 p23 hu p1)
    let p25 := fun hu => cl191 p24 hu
    let p26 := of_not_ne (fun hu => cl22 p22 p25 hu)
    let p27 := fun hu => cl216 p26 hu
    let p28 := fun hu => cl188 p24 hu
    let p29 := fun hu => cl360 hu a1
    let p30 := fun hu => cl444 hu p28 p11 p1 p29
    let p31 := fun hu => cl422 hu p27 p30
    let p32 := of_not_ne (fun hu => cl6 hu p21 p31)
    let p33 := fun hu => cl166 p32 hu
    let p34 := of_not_ne (fun hu => cl34 p33 p30 hu)
    let p35 := fun hu => cl177 hu p34
    let p36 := of_not_ne (fun hu => cl10 hu p17 p35)
    let p37 := fun hu => cl181 p36 hu
    let p38 := fun hu => cl378 hu a1
    let p39 := of_not_ne (fun hu => cl134 p37 hu p38)
    let p40 := fun hu => cl374 p39 hu
    let p41 := fun hu => cl234 p34 hu
    let p42 := of_not_ne (fun hu => cl142 hu p40 p41)
    let p43 := fun hu => cl355 hu p42
    let p44 := of_not_ne (fun hu => cl106 p43 hu p29)
    let p45 := fun hu => cl353 p44 hu
    let p46 := fun hu => cl205 hu p42
    let p47 := of_not_ne (fun hu => cl18 p46 p28 hu)
    let p48 := fun hu => cl204 p47 hu
    cl118 p11 p45 p48
  have cl447 : col 3 = 1 → col 32 ≠ 2 → col 28 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl197 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu p0 a1)
    let p2 := fun hu => cl367 hu p1
    let p3 := of_not_ne (fun hu => cl409 a0 hu)
    let p4 := fun hu => cl240 p3 hu
    cl114 p2 a2 p4
  have cl448 : col 16 ≠ 2 → col 16 ≠ 1 → col 11 ≠ 2 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl66 hu a1 a0)
    let p1 := fun hu => cl253 hu p0
    let p2 := fun hu => cl439 hu a0 a3
    cl46 p1 p2 a2
  have cl449 : col 3 = 0 → col 20 = 2 → col 29 ≠ 0 → col 37 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl446 hu a3)
    let p1 := fun hu => cl284 p0 hu
    let p2 := fun hu => cl413 hu a3
    let p3 := of_not_ne (fun hu => cl146 hu p1 p2)
    let p4 := fun hu => cl172 hu p3
    let p5 := fun hu => cl316 hu p3
    let p6 := fun hu => cl312 hu a1
    let p7 := of_not_ne (fun hu => cl70 p5 hu p6)
    let p8 := fun hu => cl302 hu p7
    let p9 := fun hu => cl261 hu a1
    let p10 := fun hu => cl386 hu
    let p11 := fun hu => cl273 hu a3
    let p12 := of_not_ne (fun hu => cl50 hu p10 p11)
    let p13 := fun hu => cl265 p12 hu
    let p14 := of_not_ne (fun hu => cl448 hu p8 p9 p13)
    let p15 := of_not_ne (fun hu => cl425 p14 hu p5)
    let p16 := fun hu => cl171 hu p15
    let p17 := of_not_ne (fun hu => cl6 p4 hu p16)
    let p18 := fun hu => cl167 p17 hu
    let p19 := fun hu => cl184 hu p3
    let p20 := fun hu => cl187 a0 hu
    let p21 := fun hu => cl196 a0 hu
    let p22 := fun hu => cl333 a1 hu
    let p23 := of_not_ne (fun hu => cl130 p21 hu p22)
    let p24 := fun hu => cl371 hu p23
    let p25 := of_not_ne (fun hu => cl118 a2 p24 hu)
    let p26 := fun hu => cl204 hu p25
    let p27 := of_not_ne (fun hu => cl18 p20 hu p26)
    let p28 := fun hu => cl206 p27 hu
    let p29 := fun hu => cl378 hu a3
    let p30 := fun hu => cl436 hu p19 p28 p29
    let p31 := of_not_ne (fun hu => cl34 hu p18 p30)
    let p32 := fun hu => cl407 hu p18 p16
    let p33 := fun hu => cl15 a0 hu
    let p34 := of_not_ne (fun hu => cl424 p32 hu p26 p33)
    cl229 p31 p34
  have cl450 : col 20 = 2 → col 29 ≠ 0 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl446 hu a2)
    let p1 := fun hu => cl284 p0 hu
    let p2 := fun hu => cl413 hu a2
    let p3 := of_not_ne (fun hu => cl146 hu p1 p2)
    let p4 := fun hu => cl172 hu p3
    let p5 := fun hu => cl316 hu p3
    let p6 := fun hu => cl312 hu a0
    let p7 := of_not_ne (fun hu => cl70 p5 hu p6)
    let p8 := fun hu => cl302 hu p7
    let p9 := fun hu => cl261 hu a0
    let p10 := fun hu => cl386 hu
    let p11 := fun hu => cl273 hu a2
    let p12 := of_not_ne (fun hu => cl50 hu p10 p11)
    let p13 := fun hu => cl265 p12 hu
    let p14 := of_not_ne (fun hu => cl448 hu p8 p9 p13)
    let p15 := of_not_ne (fun hu => cl425 p14 hu p5)
    let p16 := fun hu => cl171 hu p15
    let p17 := of_not_ne (fun hu => cl6 p4 hu p16)
    let p18 := fun hu => cl167 p17 hu
    let p19 := fun hu => cl407 hu p18 p16
    let p20 := fun hu => cl449 hu a0 a1 a2
    let p21 := fun hu => cl333 a0 hu
    let p22 := fun hu => cl281 p0 hu
    let p23 := fun hu => cl447 hu p21 p22
    let p24 := of_not_ne (fun hu => cl14 p20 p23 hu)
    let p25 := fun hu => cl189 p24 hu
    let p26 := of_not_ne (fun hu => cl424 p19 hu p25 p23)
    let p27 := fun hu => cl229 hu p26
    let p28 := fun hu => cl184 hu p3
    let p29 := of_not_ne (fun hu => cl411 p24 p19 hu)
    let p30 := fun hu => cl206 p29 hu
    let p31 := fun hu => cl378 hu a2
    let p32 := fun hu => cl436 hu p28 p30 p31
    cl34 p27 p18 p32
  have cl451 : col 29 ≠ 0 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl450 hu a0 a1
    let p1 := of_not_ne (fun hu => cl446 hu a1)
    let p2 := fun hu => cl278 p1 hu
    let p3 := of_not_ne (fun hu => cl82 hu p2 p0)
    let p4 := fun hu => cl331 p3 hu
    let p5 := of_not_ne (fun hu => cl445 p0 hu a1)
    let p6 := fun hu => cl17 hu p5
    cl434 a0 p0 p4 p6 a1
  have cl452 : col 37 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl446 hu a0)
    let p1 := fun hu => cl284 p0 hu
    let p2 := fun hu => cl413 hu a0
    let p3 := of_not_ne (fun hu => cl146 hu p1 p2)
    let p4 := fun hu => cl172 hu p3
    let p5 := of_not_ne (fun hu => cl451 hu a0)
    let p6 := fun hu => cl262 hu p5
    let p7 := of_not_ne (fun hu => cl437 p5 hu a0)
    let p8 := fun hu => cl261 hu p7
    let p9 := of_not_ne (fun hu => cl46 p6 hu p8)
    let p10 := fun hu => cl386 hu
    let p11 := fun hu => cl273 hu a0
    let p12 := of_not_ne (fun hu => cl50 hu p10 p11)
    let p13 := fun hu => cl265 p12 hu
    let p14 := of_not_ne (fun hu => cl439 p9 hu p13)
    let p15 := fun hu => cl316 hu p3
    let p16 := of_not_ne (fun hu => cl425 p14 hu p15)
    let p17 := fun hu => cl171 hu p16
    let p18 := of_not_ne (fun hu => cl6 p4 hu p17)
    let p19 := fun hu => cl167 p18 hu
    let p20 := fun hu => cl407 hu p19 p17
    let p21 := fun hu => cl184 hu p3
    let p22 := fun hu => cl352 hu p5
    let p23 := fun hu => cl360 hu a0
    let p24 := of_not_ne (fun hu => cl106 p22 hu p23)
    let p25 := fun hu => cl356 p24 hu
    let p26 := fun hu => cl378 hu a0
    let p27 := fun hu => cl436 hu p21 p25 p26
    let p28 := of_not_ne (fun hu => cl34 hu p19 p27)
    let p29 := fun hu => cl229 p28 hu
    let p30 := fun hu => cl333 p7 hu
    let p31 := fun hu => cl281 p0 hu
    let p32 := fun hu => cl447 hu p30 p31
    let p33 := of_not_ne (fun hu => cl424 p20 p29 hu p32)
    let p34 := fun hu => cl232 p28 hu
    let p35 := of_not_ne (fun hu => cl142 p34 p25 hu)
    cl207 p33 p35
  have cl453 : col 16 = 0 → col 30 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl301 a0 hu
    let p1 := of_not_ne (fun hu => cl70 p0 hu a2)
    let p2 := fun hu => cl314 p1 hu
    let p3 := fun hu => cl307 a0 hu
    let p4 := fun hu => cl390 hu
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    let p6 := fun hu => cl351 p5 hu
    cl122 a1 p2 p6
  have cl454 : col 18 = 2 → col 26 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl386 hu
    let p1 := fun hu => cl267 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl271 p2 hu
    let p4 := fun hu => cl324 a0 hu
    let p5 := of_not_ne (fun hu => cl106 a1 hu p4)
    let p6 := fun hu => cl359 p5 hu
    let p7 := fun hu => cl452 hu
    cl150 p3 p6 p7
  have cl455 : col 8 ≠ 1 → col 14 ≠ 1 → col 1 = 2 → col 26 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl168 a2 hu
    let p1 := of_not_ne (fun hu => cl34 hu a0 p0)
    let p2 := fun hu => cl232 p1 hu
    let p3 := of_not_ne (fun hu => cl422 a2 hu a0)
    let p4 := fun hu => cl201 hu p3
    let p5 := of_not_ne (fun hu => cl18 a4 hu p4)
    let p6 := fun hu => cl206 p5 hu
    let p7 := of_not_ne (fun hu => cl142 p2 p6 hu)
    let p8 := fun hu => cl357 hu p7
    let p9 := of_not_ne (fun hu => cl106 a3 hu p8)
    let p10 := fun hu => cl359 p9 hu
    let p11 := fun hu => cl452 hu
    let p12 := of_not_ne (fun hu => cl150 hu p10 p11)
    let p13 := fun hu => cl376 hu p12
    let p14 := fun hu => cl375 hu p7
    let p15 := of_not_ne (fun hu => cl134 p13 hu p14)
    let p16 := fun hu => cl362 hu p15
    let p17 := fun hu => cl250 hu p12
    let p18 := fun hu => cl385 hu
    let p19 := of_not_ne (fun hu => cl42 p17 p18 hu)
    let p20 := fun hu => cl249 p19 hu
    let p21 := of_not_ne (fun hu => cl110 hu p16 p20)
    let p22 := fun hu => cl289 hu p21
    let p23 := fun hu => cl175 hu p1
    let p24 := fun hu => cl182 hu p15
    let p25 := of_not_ne (fun hu => cl10 p23 p24 hu)
    let p26 := fun hu => cl180 p25 hu
    cl58 p22 a1 p26
  have cl456 : col 37 = 0 → col 27 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl376 hu a0
    let p1 := of_not_ne (fun hu => cl134 p0 hu a2)
    let p2 := fun hu => cl362 hu p1
    let p3 := fun hu => cl250 hu a0
    let p4 := fun hu => cl385 hu
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl249 p5 hu
    cl110 a1 p2 p6
  have cl457 : col 29 = 0 → col 20 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl262 hu a0
    let p1 := fun hu => cl261 hu a1
    let p2 := of_not_ne (fun hu => cl46 p0 hu p1)
    let p3 := fun hu => cl254 p2 hu
    let p4 := fun hu => cl257 p2 hu
    let p5 := fun hu => cl352 hu a0
    let p6 := fun hu => cl454 hu p5
    let p7 := of_not_ne (fun hu => cl74 hu p4 p6)
    let p8 := fun hu => cl319 p7 hu
    let p9 := fun hu => cl388 hu
    let p10 := of_not_ne (fun hu => cl86 p8 p9 hu)
    let p11 := fun hu => cl306 hu p10
    let p12 := of_not_ne (fun hu => cl66 hu p3 p11)
    let p13 := fun hu => cl301 p12 hu
    let p14 := fun hu => cl312 hu a1
    let p15 := of_not_ne (fun hu => cl70 p13 hu p14)
    let p16 := fun hu => cl317 p15 hu
    let p17 := of_not_ne (fun hu => cl453 p12 hu p14)
    let p18 := of_not_ne (fun hu => cl403 p17 hu)
    let p19 := fun hu => cl174 p18 hu
    let p20 := of_not_ne (fun hu => cl146 hu p16 p19)
    let p21 := fun hu => cl283 hu p20
    let p22 := fun hu => cl279 hu a1
    let p23 := of_not_ne (fun hu => cl54 p21 hu p22)
    let p24 := fun hu => cl275 p23 hu
    let p25 := fun hu => cl184 hu p20
    let p26 := fun hu => cl202 hu a0
    let p27 := of_not_ne (fun hu => cl455 hu p24 p18 p5 p26)
    let p28 := fun hu => cl176 hu p27
    let p29 := of_not_ne (fun hu => cl10 p25 p28 hu)
    let p30 := fun hu => cl180 p29 hu
    let p31 := of_not_ne (fun hu => cl58 hu p24 p30)
    let p32 := fun hu => cl289 p31 hu
    let p33 := fun hu => cl183 p29 hu
    let p34 := fun hu => cl456 hu p32 p33
    let p35 := fun hu => cl452 hu
    let p36 := of_not_ne (fun hu => cl150 p34 hu p35)
    let p37 := fun hu => cl377 hu p36
    let p38 := of_not_ne (fun hu => cl134 hu p37 p33)
    let p39 := fun hu => cl373 p38 hu
    let p40 := fun hu => cl233 p27 hu
    let p41 := fun hu => cl359 hu p36
    let p42 := of_not_ne (fun hu => cl106 p5 p41 hu)
    let p43 := fun hu => cl357 p42 hu
    cl142 p39 p40 p43
  have cl458 : col 26 = 2 → col 17 ≠ 0 → col 35 ≠ 0 → col 3 ≠ 1 → col 20 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl457 hu a4
    let p1 := fun hu => cl354 a0 hu
    let p2 := of_not_ne (fun hu => cl118 p0 hu p1)
    let p3 := fun hu => cl371 p2 hu
    let p4 := fun hu => cl333 a4 hu
    let p5 := of_not_ne (fun hu => cl130 hu p3 p4)
    let p6 := fun hu => cl196 hu p5
    let p7 := of_not_ne (fun hu => cl14 p6 a3 hu)
    let p8 := fun hu => cl203 hu p2
    let p9 := of_not_ne (fun hu => cl411 p7 hu p8)
    let p10 := fun hu => cl357 a0 hu
    let p11 := of_not_ne (fun hu => cl142 a2 hu p10)
    let p12 := fun hu => cl233 hu p11
    let p13 := fun hu => cl312 hu a4
    let p14 := of_not_ne (fun hu => cl70 a1 hu p13)
    let p15 := fun hu => cl302 hu p14
    let p16 := fun hu => cl261 hu a4
    let p17 := fun hu => cl263 hu p2
    let p18 := of_not_ne (fun hu => cl46 hu p17 p16)
    let p19 := fun hu => cl256 p18 hu
    let p20 := of_not_ne (fun hu => cl448 hu p15 p16 p19)
    let p21 := of_not_ne (fun hu => cl425 p20 hu a1)
    let p22 := fun hu => cl171 hu p21
    cl407 p9 p12 p22
  have cl459 : col 4 = 2 → col 3 ≠ 1 → col 20 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl189 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu a1 p0)
    let p2 := fun hu => cl196 p1 hu
    let p3 := fun hu => cl457 hu a2
    let p4 := fun hu => cl204 a0 hu
    let p5 := of_not_ne (fun hu => cl118 p3 hu p4)
    let p6 := fun hu => cl371 p5 hu
    let p7 := fun hu => cl333 a2 hu
    cl130 p2 p6 p7
  have cl460 : col 13 = 0 → col 28 ≠ 1 → col 14 ≠ 2 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl274 a0 hu
    let p1 := of_not_ne (fun hu => cl58 p0 hu a2)
    let p2 := fun hu => cl280 a0 hu
    let p3 := of_not_ne (fun hu => cl114 p2 a1 hu)
    let p4 := fun hu => cl294 hu p3
    cl419 p1 p4 a3
  have cl461 : col 36 = 0 → col 18 ≠ 0 → col 1 ≠ 1 → col 20 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl172 hu a0
    let p1 := of_not_ne (fun hu => cl6 p0 a2 hu)
    let p2 := fun hu => cl171 p1 hu
    let p3 := fun hu => cl316 hu a0
    let p4 := fun hu => cl425 hu p2 p3
    let p5 := fun hu => cl312 hu a3
    let p6 := of_not_ne (fun hu => cl70 p3 hu p5)
    let p7 := fun hu => cl302 hu p6
    let p8 := fun hu => cl261 hu a3
    cl448 p4 p7 p8 a1
  have cl462 : col 13 = 0 → col 14 ≠ 2 → col 27 ≠ 0 → col 3 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl391 hu
    let p1 := fun hu => cl274 a0 hu
    let p2 := of_not_ne (fun hu => cl58 p1 hu a1)
    let p3 := of_not_ne (fun hu => cl419 p2 hu a2)
    let p4 := fun hu => cl297 p3 hu
    let p5 := of_not_ne (fun hu => cl126 hu p0 p4)
    let p6 := fun hu => cl241 hu p5
    let p7 := of_not_ne (fun hu => cl460 a0 hu a1 a2)
    let p8 := fun hu => cl239 hu p7
    let p9 := fun hu => cl368 p7 hu
    let p10 := of_not_ne (fun hu => cl130 hu p9 a4)
    let p11 := fun hu => cl196 hu p10
    let p12 := of_not_ne (fun hu => cl14 p11 a3 hu)
    let p13 := fun hu => cl195 p12 hu
    cl38 p6 p8 p13
  have cl463 : col 2 = 2 → col 33 = 0 → col 26 ≠ 1 → col 3 ≠ 1 → col 20 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl180 a0 hu
    let p1 := fun hu => cl361 hu a1
    let p2 := fun hu => cl333 a4 hu
    let p3 := fun hu => cl462 hu p0 p1 a3 p2
    let p4 := fun hu => cl279 hu a4
    let p5 := of_not_ne (fun hu => cl54 p3 hu p4)
    let p6 := fun hu => cl284 p5 hu
    let p7 := fun hu => cl186 a0 hu
    let p8 := of_not_ne (fun hu => cl146 hu p6 p7)
    let p9 := fun hu => cl316 hu p8
    let p10 := fun hu => cl373 a1 hu
    let p11 := fun hu => cl458 hu p9 p10 a3 a4
    let p12 := of_not_ne (fun hu => cl106 hu a2 p11)
    let p13 := fun hu => cl322 hu p12
    let p14 := of_not_ne (fun hu => cl461 p8 p13 hu a4)
    let p15 := fun hu => cl167 p14 hu
    let p16 := fun hu => cl177 a0 hu
    let p17 := of_not_ne (fun hu => cl34 hu p15 p16)
    let p18 := fun hu => cl9 p14 hu
    let p19 := fun hu => cl407 hu p15 p18
    let p20 := fun hu => cl459 hu a3 a4
    let p21 := of_not_ne (fun hu => cl424 p19 hu p20 a3)
    cl229 p17 p21
  have cl464 : col 25 = 0 → col 8 ≠ 1 → col 2 ≠ 0 → col 33 ≠ 2 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl229 hu a0
    let p1 := of_not_ne (fun hu => cl34 p0 a1 hu)
    let p2 := fun hu => cl199 hu a0
    let p3 := of_not_ne (fun hu => cl18 p2 hu a4)
    let p4 := fun hu => cl206 p3 hu
    cl436 p1 a2 p4 a3
  have cl465 : col 36 = 0 → col 1 ≠ 1 → col 35 ≠ 0 → col 26 ≠ 1 → col 3 ≠ 1 → col 20 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl461 a0 hu a1 a5)
    let p1 := fun hu => cl316 hu a0
    let p2 := fun hu => cl458 hu p1 a2 a4 a5
    let p3 := of_not_ne (fun hu => cl106 hu a3 p2)
    cl322 p0 p3
  have cl466 : col 33 ≠ 2 → col 37 = 1 → col 3 ≠ 1 → col 20 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl377 hu a1
    let p1 := of_not_ne (fun hu => cl134 hu p0 a0)
    let p2 := fun hu => cl181 hu p1
    let p3 := fun hu => cl359 hu a1
    let p4 := fun hu => cl463 hu p1 p3 a2 a3
    let p5 := of_not_ne (fun hu => cl10 p2 hu p4)
    let p6 := fun hu => cl176 p5 hu
    let p7 := fun hu => cl459 hu a2 a3
    let p8 := fun hu => cl464 hu p6 p2 a0 p7
    let p9 := of_not_ne (fun hu => cl424 hu p8 p7 a2)
    let p10 := of_not_ne (fun hu => cl407 p9 p6 hu)
    let p11 := fun hu => cl9 hu p10
    let p12 := fun hu => cl373 p1 hu
    let p13 := fun hu => cl465 hu p11 p12 p3 a2 a3
    let p14 := fun hu => cl185 p5 hu
    let p15 := fun hu => cl174 p10 hu
    cl146 p13 p14 p15
  have cl467 : col 35 = 0 → col 26 ≠ 1 → col 4 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl205 hu a0
    let p1 := of_not_ne (fun hu => cl18 p0 hu a2)
    let p2 := fun hu => cl203 p1 hu
    let p3 := fun hu => cl355 hu a0
    let p4 := of_not_ne (fun hu => cl106 p3 a1 hu)
    let p5 := fun hu => cl354 p4 hu
    cl118 a3 p2 p5
  have cl468 : col 1 = 2 → col 37 = 1 → col 3 ≠ 1 → col 20 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl9 hu a0
    let p1 := fun hu => cl359 hu a1
    let p2 := fun hu => cl459 hu a2 a3
    let p3 := fun hu => cl457 hu a3
    let p4 := fun hu => cl467 hu p1 p2 p3
    let p5 := fun hu => cl465 hu p0 p4 p1 a2 a3
    let p6 := fun hu => cl174 a0 hu
    let p7 := of_not_ne (fun hu => cl146 p5 hu p6)
    let p8 := fun hu => cl185 hu p7
    let p9 := of_not_ne (fun hu => cl466 hu a1 a2 a3)
    let p10 := fun hu => cl183 hu p9
    let p11 := of_not_ne (fun hu => cl10 hu p8 p10)
    let p12 := fun hu => cl375 p9 hu
    let p13 := of_not_ne (fun hu => cl142 p4 hu p12)
    let p14 := fun hu => cl233 hu p13
    let p15 := fun hu => cl168 a0 hu
    let p16 := of_not_ne (fun hu => cl34 hu p14 p15)
    cl175 p11 p16
  have cl469 : col 37 = 1 → col 3 ≠ 1 → col 20 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl359 hu a0
    let p1 := fun hu => cl459 hu a1 a2
    let p2 := fun hu => cl457 hu a2
    let p3 := fun hu => cl467 hu p0 p1 p2
    let p4 := of_not_ne (fun hu => cl466 hu a0 a1 a2)
    let p5 := fun hu => cl375 p4 hu
    let p6 := of_not_ne (fun hu => cl142 p3 hu p5)
    let p7 := fun hu => cl233 hu p6
    let p8 := fun hu => cl468 hu a0 a1 a2
    let p9 := fun hu => cl407 hu p7 p8
    let p10 := fun hu => cl206 hu p6
    let p11 := fun hu => cl411 hu p9 p10
    let p12 := of_not_ne (fun hu => cl14 hu a1 p11)
    let p13 := of_not_ne (fun hu => cl18 hu p10 p1)
    cl187 p12 p13
  have cl470 : col 26 = 2 → col 35 ≠ 0 → col 3 ≠ 1 → col 20 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl357 a0 hu
    let p1 := of_not_ne (fun hu => cl142 a1 hu p0)
    let p2 := fun hu => cl233 hu p1
    let p3 := fun hu => cl457 hu a3
    let p4 := fun hu => cl354 a0 hu
    let p5 := of_not_ne (fun hu => cl118 p3 hu p4)
    let p6 := fun hu => cl203 hu p5
    let p7 := fun hu => cl459 hu a2 a3
    let p8 := of_not_ne (fun hu => cl18 hu p6 p7)
    let p9 := fun hu => cl199 p8 hu
    let p10 := of_not_ne (fun hu => cl424 hu p9 p7 a2)
    let p11 := fun hu => cl231 hu p10
    let p12 := of_not_ne (fun hu => cl34 hu p2 p11)
    let p13 := fun hu => cl175 hu p12
    let p14 := fun hu => cl469 hu a2 a3
    let p15 := fun hu => cl360 a0 hu
    let p16 := of_not_ne (fun hu => cl150 hu p14 p15)
    let p17 := fun hu => cl376 hu p16
    let p18 := fun hu => cl374 hu p1
    let p19 := of_not_ne (fun hu => cl134 p17 p18 hu)
    let p20 := fun hu => cl183 hu p19
    let p21 := of_not_ne (fun hu => cl10 p13 hu p20)
    let p22 := of_not_ne (fun hu => cl458 a0 hu a1 a2 a3)
    let p23 := fun hu => cl316 p22 hu
    let p24 := of_not_ne (fun hu => cl407 p10 p2 hu)
    let p25 := fun hu => cl174 p24 hu
    let p26 := of_not_ne (fun hu => cl146 p23 hu p25)
    cl185 p21 p26
  have cl471 : col 35 ≠ 0 → col 3 ≠ 1 → col 20 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl469 hu a1 a2
    let p1 := fun hu => cl452 hu
    let p2 := of_not_ne (fun hu => cl150 hu p0 p1)
    let p3 := fun hu => cl358 hu p2
    let p4 := fun hu => cl470 hu a0 a1 a2
    let p5 := of_not_ne (fun hu => cl106 p3 hu p4)
    let p6 := fun hu => cl356 p5 hu
    let p7 := of_not_ne (fun hu => cl142 a0 p6 hu)
    let p8 := fun hu => cl375 hu p7
    let p9 := of_not_ne (fun hu => cl456 p2 hu p8)
    let p10 := fun hu => cl289 hu p9
    let p11 := fun hu => cl323 hu p5
    let p12 := fun hu => cl454 hu p3
    let p13 := of_not_ne (fun hu => cl74 hu p11 p12)
    let p14 := fun hu => cl256 hu p13
    let p15 := fun hu => cl261 hu a2
    let p16 := of_not_ne (fun hu => cl46 p14 hu p15)
    let p17 := fun hu => cl254 p16 hu
    let p18 := fun hu => cl319 p13 hu
    let p19 := fun hu => cl388 hu
    let p20 := of_not_ne (fun hu => cl86 p18 p19 hu)
    let p21 := fun hu => cl306 hu p20
    let p22 := of_not_ne (fun hu => cl66 hu p17 p21)
    let p23 := fun hu => cl301 p22 hu
    let p24 := fun hu => cl312 hu a2
    let p25 := of_not_ne (fun hu => cl70 p23 hu p24)
    let p26 := fun hu => cl317 p25 hu
    let p27 := of_not_ne (fun hu => cl453 p22 hu p24)
    let p28 := of_not_ne (fun hu => cl403 p27 hu)
    let p29 := fun hu => cl174 p28 hu
    let p30 := of_not_ne (fun hu => cl146 hu p26 p29)
    let p31 := fun hu => cl283 hu p30
    let p32 := fun hu => cl279 hu a2
    let p33 := of_not_ne (fun hu => cl54 p31 hu p32)
    let p34 := fun hu => cl275 p33 hu
    let p35 := fun hu => cl184 hu p30
    let p36 := fun hu => cl376 hu p2
    let p37 := of_not_ne (fun hu => cl134 p36 hu p8)
    let p38 := fun hu => cl182 hu p37
    let p39 := of_not_ne (fun hu => cl10 p35 p38 hu)
    let p40 := fun hu => cl180 p39 hu
    cl58 p10 p34 p40
  have cl472 : col 3 ≠ 1 → col 20 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl471 hu a0 a1)
    let p1 := fun hu => cl459 hu a0 a1
    let p2 := fun hu => cl457 hu a1
    let p3 := of_not_ne (fun hu => cl467 p0 hu p1 p2)
    let p4 := fun hu => cl323 hu p3
    let p5 := fun hu => cl355 hu p0
    let p6 := fun hu => cl454 hu p5
    let p7 := of_not_ne (fun hu => cl74 hu p4 p6)
    let p8 := fun hu => cl256 hu p7
    let p9 := fun hu => cl261 hu a1
    let p10 := of_not_ne (fun hu => cl46 p8 hu p9)
    let p11 := fun hu => cl254 p10 hu
    let p12 := fun hu => cl319 p7 hu
    let p13 := fun hu => cl388 hu
    let p14 := of_not_ne (fun hu => cl86 p12 p13 hu)
    let p15 := fun hu => cl306 hu p14
    let p16 := of_not_ne (fun hu => cl66 hu p11 p15)
    let p17 := fun hu => cl301 p16 hu
    let p18 := fun hu => cl312 hu a1
    let p19 := of_not_ne (fun hu => cl70 p17 hu p18)
    let p20 := fun hu => cl317 p19 hu
    let p21 := of_not_ne (fun hu => cl453 p16 hu p18)
    let p22 := of_not_ne (fun hu => cl403 p21 hu)
    let p23 := fun hu => cl174 p22 hu
    let p24 := of_not_ne (fun hu => cl146 hu p20 p23)
    let p25 := fun hu => cl283 hu p24
    let p26 := fun hu => cl279 hu a1
    let p27 := of_not_ne (fun hu => cl54 p25 hu p26)
    let p28 := fun hu => cl275 p27 hu
    let p29 := fun hu => cl184 hu p24
    let p30 := fun hu => cl232 hu p0
    let p31 := fun hu => cl168 p22 hu
    let p32 := of_not_ne (fun hu => cl34 p30 hu p31)
    let p33 := fun hu => cl176 hu p32
    let p34 := of_not_ne (fun hu => cl10 p29 p33 hu)
    let p35 := fun hu => cl180 p34 hu
    let p36 := of_not_ne (fun hu => cl58 hu p28 p35)
    let p37 := fun hu => cl469 hu a0 a1
    let p38 := fun hu => cl452 hu
    let p39 := of_not_ne (fun hu => cl150 hu p37 p38)
    let p40 := fun hu => cl183 p34 hu
    let p41 := of_not_ne (fun hu => cl456 p39 hu p40)
    cl289 p36 p41
  have cl473 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl392 hu
    let p1 := fun hu => cl391 hu
    let p2 := of_not_ne (fun hu => cl472 hu a0)
    let p3 := of_not_ne (fun hu => cl409 p2 hu)
    let p4 := fun hu => cl243 p3 hu
    let p5 := of_not_ne (fun hu => cl126 hu p1 p4)
    let p6 := fun hu => cl295 hu p5
    let p7 := fun hu => cl333 a0 hu
    let p8 := of_not_ne (fun hu => cl447 p2 p7 hu)
    let p9 := fun hu => cl293 hu p8
    let p10 := of_not_ne (fun hu => cl62 p6 p9 hu)
    let p11 := fun hu => cl300 p10 hu
    let p12 := of_not_ne (fun hu => cl138 hu p0 p11)
    let p13 := fun hu => cl364 hu p12
    let p14 := fun hu => cl281 hu p8
    let p15 := fun hu => cl279 hu a0
    let p16 := of_not_ne (fun hu => cl54 hu p14 p15)
    let p17 := fun hu => cl117 p8 hu
    let p18 := of_not_ne (fun hu => cl395 p16 p17 hu p6)
    let p19 := fun hu => cl290 p18 hu
    let p20 := of_not_ne (fun hu => cl110 p13 p19 hu)
    let p21 := fun hu => cl363 p20 hu
    let p22 := fun hu => cl456 hu p13 p21
    let p23 := fun hu => cl452 hu
    let p24 := of_not_ne (fun hu => cl150 p22 hu p23)
    let p25 := fun hu => cl377 hu p24
    let p26 := of_not_ne (fun hu => cl134 hu p25 p21)
    let p27 := fun hu => cl373 p26 hu
    let p28 := fun hu => cl188 p2 hu
    let p29 := fun hu => cl17 p2 hu
    let p30 := fun hu => cl440 hu p27 p28 p29
    let p31 := fun hu => cl181 hu p26
    let p32 := fun hu => cl179 hu p18
    let p33 := of_not_ne (fun hu => cl10 p31 p32 hu)
    let p34 := fun hu => cl177 p33 hu
    let p35 := of_not_ne (fun hu => cl34 hu p30 p34)
    let p36 := fun hu => cl166 hu p35
    let p37 := fun hu => cl283 p16 hu
    let p38 := fun hu => cl186 p33 hu
    let p39 := of_not_ne (fun hu => cl146 p37 hu p38)
    let p40 := fun hu => cl173 hu p39
    let p41 := fun hu => cl384 hu
    let p42 := fun hu => cl191 p2 hu
    let p43 := of_not_ne (fun hu => cl22 p41 p42 hu)
    let p44 := fun hu => cl216 p43 hu
    let p45 := fun hu => cl422 hu p44 p30
    cl6 p36 p40 p45
  have cl474 : col 36 = 1 → col 33 ≠ 2 → col 1 ≠ 2 → col 8 ≠ 1 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl185 hu a0
    let p1 := fun hu => cl173 hu a0
    let p2 := of_not_ne (fun hu => cl6 hu p1 a2)
    let p3 := fun hu => cl166 p2 hu
    let p4 := of_not_ne (fun hu => cl34 p3 a3 hu)
    let p5 := fun hu => cl177 hu p4
    let p6 := of_not_ne (fun hu => cl10 hu p0 p5)
    let p7 := fun hu => cl181 p6 hu
    let p8 := fun hu => cl234 p4 hu
    let p9 := of_not_ne (fun hu => cl142 a4 hu p8)
    let p10 := fun hu => cl374 hu p9
    cl134 p7 p10 a1
  have cl475 : col 2 = 0 → col 33 ≠ 2 → col 8 ≠ 1 → col 35 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl181 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a1)
    let p2 := fun hu => cl374 p1 hu
    let p3 := fun hu => cl175 a0 hu
    let p4 := of_not_ne (fun hu => cl34 p3 a2 hu)
    let p5 := fun hu => cl234 p4 hu
    cl142 a3 p2 p5
  have cl476 : col 36 = 2 → col 2 ≠ 0 → col 30 ≠ 0 → col 3 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl409 a3 hu)
    let p1 := fun hu => cl240 p0 hu
    let p2 := fun hu => cl186 hu a0
    let p3 := of_not_ne (fun hu => cl10 a1 hu p2)
    let p4 := fun hu => cl179 p3 hu
    let p5 := fun hu => cl391 hu
    let p6 := fun hu => cl243 p0 hu
    let p7 := of_not_ne (fun hu => cl126 hu p5 p6)
    let p8 := fun hu => cl295 hu p7
    let p9 := fun hu => cl395 hu p1 p4 p8
    let p10 := fun hu => cl285 hu a0
    let p11 := of_not_ne (fun hu => cl54 p9 hu p10)
    let p12 := fun hu => cl278 p11 hu
    let p13 := fun hu => cl473 hu
    let p14 := of_not_ne (fun hu => cl82 hu p12 p13)
    let p15 := fun hu => cl318 hu a0
    let p16 := fun hu => cl453 hu a2 p15
    let p17 := of_not_ne (fun hu => cl394 p14 hu p16 p15)
    let p18 := fun hu => cl257 p17 hu
    let p19 := fun hu => cl263 p17 hu
    let p20 := fun hu => cl281 p11 hu
    let p21 := of_not_ne (fun hu => cl447 a3 hu p20)
    let p22 := fun hu => cl372 hu p21
    let p23 := of_not_ne (fun hu => cl118 hu p19 p22)
    let p24 := fun hu => cl352 hu p23
    let p25 := fun hu => cl454 hu p24
    let p26 := of_not_ne (fun hu => cl74 hu p18 p25)
    let p27 := fun hu => cl388 hu
    let p28 := fun hu => cl254 p17 hu
    let p29 := of_not_ne (fun hu => cl66 p16 p28 hu)
    let p30 := fun hu => cl306 p29 hu
    let p31 := of_not_ne (fun hu => cl86 hu p27 p30)
    cl319 p26 p31
  have cl477 : col 36 = 0 → col 1 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl403 hu a1
    let p2 := fun hu => cl172 hu a0
    let p3 := of_not_ne (fun hu => cl441 a1 hu p2)
    let p4 := fun hu => cl315 hu p3
    let p5 := fun hu => cl453 hu p1 p4
    let p6 := fun hu => cl316 hu a0
    let p7 := of_not_ne (fun hu => cl70 p6 hu p4)
    let p8 := fun hu => cl302 hu p7
    let p9 := of_not_ne (fun hu => cl66 p5 p8 hu)
    let p10 := fun hu => cl306 p9 hu
    let p11 := of_not_ne (fun hu => cl86 hu p0 p10)
    let p12 := fun hu => cl319 hu p11
    let p13 := fun hu => cl311 p7 hu
    let p14 := fun hu => cl473 hu
    let p15 := of_not_ne (fun hu => cl82 hu p13 p14)
    let p16 := of_not_ne (fun hu => cl394 p15 hu p5 p4)
    let p17 := fun hu => cl257 p16 hu
    let p18 := of_not_ne (fun hu => cl438 p3 a2 p6 hu p14)
    let p19 := fun hu => cl352 hu p18
    let p20 := fun hu => cl454 hu p19
    cl74 p12 p17 p20
  have cl478 : col 14 = 1 → col 27 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl290 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu p0 a1)
    let p2 := fun hu => cl364 p1 hu
    let p3 := fun hu => cl392 hu
    let p4 := fun hu => cl287 a0 hu
    let p5 := of_not_ne (fun hu => cl62 a2 p4 hu)
    let p6 := fun hu => cl300 p5 hu
    cl138 p2 p3 p6
  have cl479 : col 36 = 1 → col 1 ≠ 2 → col 8 ≠ 1 → col 35 ≠ 0 → col 9 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl240 a4 hu
    let p1 := of_not_ne (fun hu => cl474 a0 hu a1 a2 a3)
    let p2 := fun hu => cl363 hu p1
    let p3 := fun hu => cl391 hu
    let p4 := fun hu => cl243 a4 hu
    let p5 := of_not_ne (fun hu => cl126 hu p3 p4)
    let p6 := fun hu => cl295 hu p5
    let p7 := fun hu => cl478 hu p2 p6
    let p8 := fun hu => cl395 hu p0 p7 p6
    let p9 := fun hu => cl284 hu a0
    let p10 := of_not_ne (fun hu => cl54 p8 p9 hu)
    let p11 := fun hu => cl185 hu a0
    let p12 := fun hu => cl183 hu p1
    let p13 := of_not_ne (fun hu => cl10 hu p11 p12)
    let p14 := fun hu => cl178 p13 hu
    let p15 := of_not_ne (fun hu => cl58 p14 p7 hu)
    cl276 p10 p15
  have cl480 : col 35 ≠ 0 → col 3 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl409 a1 hu)
    let p1 := fun hu => cl240 p0 hu
    let p2 := fun hu => cl384 hu
    let p3 := fun hu => cl191 a1 hu
    let p4 := of_not_ne (fun hu => cl22 p2 p3 hu)
    let p5 := fun hu => cl216 p4 hu
    let p6 := fun hu => cl188 a1 hu
    let p7 := fun hu => cl17 a1 hu
    let p8 := fun hu => cl440 hu a0 p6 p7
    let p9 := fun hu => cl422 hu p5 p8
    let p10 := fun hu => cl197 a1 hu
    let p11 := fun hu => cl477 hu p9 p10
    let p12 := fun hu => cl479 hu p9 p8 a0 p0
    let p13 := of_not_ne (fun hu => cl146 p11 p12 hu)
    let p14 := fun hu => cl403 hu p9
    let p15 := of_not_ne (fun hu => cl476 p13 hu p14 a1)
    let p16 := of_not_ne (fun hu => cl475 p15 hu p8 a0)
    let p17 := fun hu => cl363 hu p16
    let p18 := fun hu => cl391 hu
    let p19 := fun hu => cl243 p0 hu
    let p20 := of_not_ne (fun hu => cl126 hu p18 p19)
    let p21 := fun hu => cl295 hu p20
    let p22 := fun hu => cl478 hu p17 p21
    let p23 := fun hu => cl395 hu p1 p22 p21
    let p24 := fun hu => cl285 hu p13
    let p25 := of_not_ne (fun hu => cl54 p23 hu p24)
    let p26 := fun hu => cl278 p25 hu
    let p27 := fun hu => cl473 hu
    let p28 := of_not_ne (fun hu => cl82 hu p26 p27)
    let p29 := fun hu => cl318 hu p13
    let p30 := fun hu => cl453 hu p14 p29
    let p31 := of_not_ne (fun hu => cl394 p28 hu p30 p29)
    let p32 := fun hu => cl257 p31 hu
    let p33 := fun hu => cl263 p31 hu
    let p34 := fun hu => cl281 p25 hu
    let p35 := of_not_ne (fun hu => cl447 a1 hu p34)
    let p36 := fun hu => cl372 hu p35
    let p37 := of_not_ne (fun hu => cl118 hu p33 p36)
    let p38 := fun hu => cl352 hu p37
    let p39 := fun hu => cl454 hu p38
    let p40 := of_not_ne (fun hu => cl74 hu p32 p39)
    let p41 := fun hu => cl388 hu
    let p42 := fun hu => cl254 p31 hu
    let p43 := of_not_ne (fun hu => cl66 p30 p42 hu)
    let p44 := fun hu => cl306 p43 hu
    let p45 := of_not_ne (fun hu => cl86 hu p41 p44)
    cl319 p40 p45
  have cl481 : col 36 = 2 → col 30 ≠ 0 → col 13 ≠ 0 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl285 hu a0
    let p1 := of_not_ne (fun hu => cl54 a2 hu p0)
    let p2 := fun hu => cl278 p1 hu
    let p3 := fun hu => cl473 hu
    let p4 := of_not_ne (fun hu => cl82 hu p2 p3)
    let p5 := fun hu => cl318 hu a0
    let p6 := fun hu => cl453 hu a1 p5
    let p7 := of_not_ne (fun hu => cl394 p4 hu p6 p5)
    let p8 := fun hu => cl257 p7 hu
    let p9 := of_not_ne (fun hu => cl74 hu p8 a3)
    let p10 := fun hu => cl319 p9 hu
    let p11 := fun hu => cl388 hu
    let p12 := fun hu => cl254 p7 hu
    let p13 := of_not_ne (fun hu => cl66 p6 p12 hu)
    let p14 := fun hu => cl306 p13 hu
    cl86 p10 p11 p14
  have cl482 : col 36 = 1 → col 13 ≠ 0 → col 14 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl185 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a3)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl284 hu a0
    let p4 := of_not_ne (fun hu => cl54 a1 p3 hu)
    let p5 := fun hu => cl276 p4 hu
    cl58 p2 a2 p5
  have cl483 : col 36 = 0 → col 2 ≠ 2 → col 3 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl197 a2 hu
    let p1 := of_not_ne (fun hu => cl477 a0 hu p0)
    let p2 := fun hu => cl384 hu
    let p3 := fun hu => cl191 a2 hu
    let p4 := of_not_ne (fun hu => cl22 p2 p3 hu)
    let p5 := fun hu => cl216 p4 hu
    let p6 := fun hu => cl184 hu a0
    let p7 := of_not_ne (fun hu => cl10 p6 hu a1)
    let p8 := fun hu => cl176 p7 hu
    cl422 p1 p5 p8
  have cl484 : col 33 = 2 → col 3 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl183 hu a0
    let p1 := fun hu => cl483 hu p0 a1
    let p2 := of_not_ne (fun hu => cl409 a1 hu)
    let p3 := fun hu => cl240 p2 hu
    let p4 := fun hu => cl363 hu a0
    let p5 := fun hu => cl391 hu
    let p6 := fun hu => cl243 p2 hu
    let p7 := of_not_ne (fun hu => cl126 hu p5 p6)
    let p8 := fun hu => cl295 hu p7
    let p9 := fun hu => cl478 hu p4 p8
    let p10 := fun hu => cl395 hu p3 p9 p8
    let p11 := fun hu => cl482 hu p10 p9 p0
    let p12 := of_not_ne (fun hu => cl146 p1 p11 hu)
    let p13 := fun hu => cl174 hu p12
    let p14 := fun hu => cl403 hu p13
    let p15 := of_not_ne (fun hu => cl480 hu a1)
    let p16 := fun hu => cl355 hu p15
    let p17 := fun hu => cl454 hu p16
    cl481 p12 p14 p10 p17
  have cl485 : col 3 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl480 hu a0)
    let p1 := fun hu => cl373 hu p0
    let p2 := fun hu => cl484 hu a0
    let p3 := of_not_ne (fun hu => cl134 p1 hu p2)
    let p4 := fun hu => cl377 p3 hu
    let p5 := fun hu => cl452 hu
    let p6 := of_not_ne (fun hu => cl150 hu p4 p5)
    let p7 := of_not_ne (fun hu => cl456 p6 hu p2)
    let p8 := fun hu => cl289 hu p7
    let p9 := fun hu => cl112 p7 hu
    let p10 := fun hu => cl391 hu
    let p11 := of_not_ne (fun hu => cl409 a0 hu)
    let p12 := fun hu => cl243 p11 hu
    let p13 := of_not_ne (fun hu => cl126 hu p10 p12)
    let p14 := fun hu => cl295 hu p13
    let p15 := fun hu => cl478 hu p9 p14
    let p16 := of_not_ne (fun hu => cl58 p8 p15 hu)
    let p17 := fun hu => cl180 hu p16
    let p18 := fun hu => cl483 hu p17 a0
    let p19 := fun hu => cl240 p11 hu
    let p20 := fun hu => cl395 hu p19 p15 p14
    let p21 := fun hu => cl482 hu p20 p15 p17
    let p22 := of_not_ne (fun hu => cl146 p18 p21 hu)
    let p23 := fun hu => cl174 hu p22
    let p24 := fun hu => cl403 hu p23
    let p25 := fun hu => cl355 hu p0
    let p26 := fun hu => cl454 hu p25
    cl481 p22 p24 p20 p26
  have cl486 : col 13 ≠ 0 → col 33 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl386 hu
    let p1 := fun hu => cl174 hu a2
    let p2 := fun hu => cl403 hu p1
    let p3 := of_not_ne (fun hu => cl481 a2 p2 a0 hu)
    let p4 := fun hu => cl267 hu p3
    let p5 := of_not_ne (fun hu => cl50 hu p0 p4)
    let p6 := fun hu => cl271 p5 hu
    let p7 := fun hu => cl413 a2 hu
    let p8 := of_not_ne (fun hu => cl150 p6 hu p7)
    let p9 := fun hu => cl377 hu p8
    let p10 := of_not_ne (fun hu => cl134 hu p9 a1)
    let p11 := fun hu => cl181 hu p10
    let p12 := fun hu => cl186 hu a2
    let p13 := of_not_ne (fun hu => cl10 p11 hu p12)
    let p14 := fun hu => cl176 p13 hu
    let p15 := fun hu => cl407 hu p14 p1
    let p16 := of_not_ne (fun hu => cl454 p3 hu)
    let p17 := fun hu => cl352 p16 hu
    let p18 := fun hu => cl285 hu a2
    let p19 := of_not_ne (fun hu => cl54 a0 hu p18)
    let p20 := fun hu => cl278 p19 hu
    let p21 := fun hu => cl473 hu
    let p22 := of_not_ne (fun hu => cl82 hu p20 p21)
    let p23 := fun hu => cl318 hu a2
    let p24 := fun hu => cl453 hu p2 p23
    let p25 := of_not_ne (fun hu => cl394 p22 hu p24 p23)
    let p26 := fun hu => cl263 p25 hu
    let p27 := of_not_ne (fun hu => cl118 p17 p26 hu)
    let p28 := fun hu => cl204 hu p27
    let p29 := fun hu => cl485 hu
    let p30 := of_not_ne (fun hu => cl424 p15 hu p28 p29)
    cl464 p30 p14 p11 a1 p28
  have cl487 : col 4 ≠ 2 → col 25 ≠ 2 → col 8 ≠ 1 → col 2 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl464 hu a2 a3 a4 a0
    let p1 := fun hu => cl485 hu
    cl424 a1 p0 a0 p1
  have cl488 : col 18 = 2 → col 33 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl486 hu a1 a2)
    let p1 := fun hu => cl386 hu
    let p2 := fun hu => cl267 hu a0
    let p3 := of_not_ne (fun hu => cl50 hu p1 p2)
    let p4 := fun hu => cl271 p3 hu
    let p5 := fun hu => cl413 a2 hu
    let p6 := of_not_ne (fun hu => cl150 p4 hu p5)
    let p7 := fun hu => cl377 hu p6
    let p8 := of_not_ne (fun hu => cl134 hu p7 a1)
    let p9 := fun hu => cl181 hu p8
    let p10 := fun hu => cl186 hu a2
    let p11 := of_not_ne (fun hu => cl10 p9 hu p10)
    let p12 := fun hu => cl176 p11 hu
    let p13 := fun hu => cl174 hu a2
    let p14 := fun hu => cl407 hu p12 p13
    let p15 := of_not_ne (fun hu => cl487 hu p14 p12 p9 a1)
    let p16 := fun hu => cl207 p15 hu
    let p17 := fun hu => cl324 a0 hu
    let p18 := of_not_ne (fun hu => cl412 p8 hu p16 a2 p17)
    let p19 := fun hu => cl240 p18 hu
    let p20 := fun hu => cl179 p11 hu
    let p21 := of_not_ne (fun hu => cl395 p0 p19 p20 hu)
    let p22 := fun hu => cl391 hu
    let p23 := fun hu => cl243 p18 hu
    let p24 := of_not_ne (fun hu => cl126 hu p22 p23)
    cl295 p21 p24
  have cl489 : col 2 ≠ 0 → col 33 ≠ 2 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl174 hu a2
    let p1 := fun hu => cl403 hu p0
    let p2 := fun hu => cl476 a2 a0 p1 hu
    let p3 := fun hu => cl186 hu a2
    let p4 := of_not_ne (fun hu => cl10 a0 hu p3)
    let p5 := fun hu => cl176 p4 hu
    let p6 := fun hu => cl407 hu p5 p0
    let p7 := of_not_ne (fun hu => cl487 hu p6 p5 a0 a1)
    let p8 := fun hu => cl189 hu p7
    let p9 := of_not_ne (fun hu => cl14 hu p2 p8)
    let p10 := fun hu => cl193 p9 hu
    let p11 := of_not_ne (fun hu => cl486 hu a1 a2)
    let p12 := fun hu => cl280 p11 hu
    let p13 := fun hu => cl196 p9 hu
    let p14 := fun hu => cl277 p11 hu
    let p15 := fun hu => cl473 hu
    let p16 := of_not_ne (fun hu => cl82 p14 hu p15)
    let p17 := fun hu => cl332 p16 hu
    let p18 := of_not_ne (fun hu => cl130 p13 p17 hu)
    let p19 := fun hu => cl369 hu p18
    let p20 := of_not_ne (fun hu => cl114 p12 hu p19)
    let p21 := fun hu => cl239 hu p20
    let p22 := of_not_ne (fun hu => cl38 p10 p21 hu)
    let p23 := fun hu => cl179 p4 hu
    let p24 := of_not_ne (fun hu => cl395 p11 p19 p23 hu)
    let p25 := fun hu => cl295 p24 hu
    let p26 := fun hu => cl391 hu
    let p27 := of_not_ne (fun hu => cl126 p25 p26 hu)
    cl243 p22 p27
  have cl490 : col 3 = 0 → col 15 ≠ 2 → col 32 ≠ 1 → col 28 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl196 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 a2 hu)
    let p2 := fun hu => cl369 hu p1
    let p3 := of_not_ne (fun hu => cl114 a3 hu p2)
    let p4 := fun hu => cl293 hu p3
    let p5 := of_not_ne (fun hu => cl62 hu p4 a1)
    let p6 := fun hu => cl295 p5 hu
    let p7 := fun hu => cl391 hu
    let p8 := fun hu => cl193 a0 hu
    let p9 := fun hu => cl239 hu p3
    let p10 := of_not_ne (fun hu => cl38 p8 p9 hu)
    let p11 := fun hu => cl243 p10 hu
    cl126 p6 p7 p11
  have cl492 : col 29 = 2 → col 26 ≠ 0 → col 18 ≠ 2 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl264 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a3 p0)
    let p2 := fun hu => cl256 p1 hu
    let p3 := fun hu => cl354 hu a0
    let p4 := of_not_ne (fun hu => cl106 a1 hu p3)
    let p5 := fun hu => cl323 hu p4
    cl74 p2 p5 a2
  have cl493 : col 33 ≠ 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl489 hu a0 a1)
    let p1 := fun hu => cl181 p0 hu
    let p2 := of_not_ne (fun hu => cl134 p1 hu a0)
    let p3 := fun hu => cl377 p2 hu
    let p4 := fun hu => cl413 a1 hu
    let p5 := of_not_ne (fun hu => cl150 hu p3 p4)
    let p6 := fun hu => cl358 hu p5
    let p7 := of_not_ne (fun hu => cl486 hu a0 a1)
    let p8 := fun hu => cl277 p7 hu
    let p9 := fun hu => cl473 hu
    let p10 := of_not_ne (fun hu => cl82 p8 hu p9)
    let p11 := fun hu => cl332 p10 hu
    let p12 := of_not_ne (fun hu => cl456 p5 hu a0)
    let p13 := fun hu => cl364 p12 hu
    let p14 := fun hu => cl392 hu
    let p15 := of_not_ne (fun hu => cl138 p13 p14 hu)
    let p16 := fun hu => cl300 hu p15
    let p17 := fun hu => cl280 p7 hu
    let p18 := fun hu => cl490 hu p16 p11 p17
    let p19 := fun hu => cl485 hu
    let p20 := of_not_ne (fun hu => cl14 p18 p19 hu)
    let p21 := fun hu => cl198 p20 hu
    let p22 := of_not_ne (fun hu => cl130 hu p11 p21)
    let p23 := fun hu => cl370 hu p22
    let p24 := fun hu => cl488 hu a0 a1
    let p25 := fun hu => cl260 hu p10
    let p26 := fun hu => cl492 hu p6 p24 p25
    let p27 := of_not_ne (fun hu => cl118 p23 hu p26)
    let p28 := fun hu => cl353 hu p27
    let p29 := of_not_ne (fun hu => cl106 p6 p28 hu)
    let p30 := fun hu => cl189 p20 hu
    let p31 := fun hu => cl467 hu p28 p30 p23
    let p32 := fun hu => cl374 p2 hu
    let p33 := of_not_ne (fun hu => cl142 p31 p32 hu)
    cl357 p29 p33
  have cl494 : col 3 = 2 → col 26 ≠ 1 → col 4 ≠ 1 → col 29 ≠ 0 → col 36 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl411 a0 hu a2)
    let p1 := fun hu => cl174 hu a4
    let p2 := of_not_ne (fun hu => cl407 p0 hu p1)
    let p3 := fun hu => cl189 a0 hu
    let p4 := fun hu => cl467 hu a1 p3 a3
    let p5 := of_not_ne (fun hu => cl493 hu a4)
    let p6 := fun hu => cl375 p5 hu
    let p7 := of_not_ne (fun hu => cl142 p4 hu p6)
    cl233 p2 p7
  have cl495 : col 15 = 2 → col 13 = 0 → col 27 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl294 a0 hu
    let p1 := fun hu => cl64 hu a0
    let p2 := of_not_ne (fun hu => cl395 a1 p0 hu p1)
    cl478 p2 a2 p1
  have cl496 : col 29 = 1 → col 20 = 1 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl485 hu
    let p1 := fun hu => cl353 hu a0
    let p2 := fun hu => cl203 hu a0
    let p3 := fun hu => cl119 hu a0
    let p4 := fun hu => cl494 hu p1 p2 p3 a2
    let p5 := of_not_ne (fun hu => cl14 hu p0 p4)
    let p6 := fun hu => cl332 a1 hu
    let p7 := fun hu => cl278 hu a1
    let p8 := fun hu => cl285 hu a2
    let p9 := of_not_ne (fun hu => cl54 hu p7 p8)
    let p10 := fun hu => cl280 p9 hu
    let p11 := of_not_ne (fun hu => cl490 p5 hu p6 p10)
    let p12 := of_not_ne (fun hu => cl493 hu a2)
    let p13 := fun hu => cl363 hu p12
    cl495 p11 p9 p13
  have cl497 : col 26 = 0 → col 20 = 1 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl352 a0 hu
    let p1 := fun hu => cl496 hu a1 a2
    let p2 := of_not_ne (fun hu => cl118 p0 p1 hu)
    let p3 := fun hu => cl260 hu a1
    let p4 := fun hu => cl85 a1 hu
    let p5 := of_not_ne (fun hu => cl427 p2 p3 hu p4)
    let p6 := fun hu => cl196 hu p5
    let p7 := fun hu => cl355 a0 hu
    let p8 := fun hu => cl480 p7 hu
    let p9 := of_not_ne (fun hu => cl493 hu a2)
    let p10 := fun hu => cl375 p9 hu
    let p11 := of_not_ne (fun hu => cl142 p7 hu p10)
    let p12 := fun hu => cl233 hu p11
    let p13 := fun hu => cl174 hu a2
    let p14 := fun hu => cl407 hu p12 p13
    let p15 := fun hu => cl206 hu p11
    let p16 := fun hu => cl411 hu p14 p15
    cl14 p6 p8 p16
  have cl498 : col 20 = 1 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl278 hu a0
    let p1 := fun hu => cl285 hu a1
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := of_not_ne (fun hu => cl493 hu a1)
    let p4 := fun hu => cl363 hu p3
    let p5 := fun hu => cl495 hu p2 p4
    let p6 := fun hu => cl332 a0 hu
    let p7 := fun hu => cl280 p2 hu
    let p8 := fun hu => cl490 hu p5 p6 p7
    let p9 := fun hu => cl485 hu
    let p10 := of_not_ne (fun hu => cl14 p8 p9 hu)
    let p11 := fun hu => cl496 hu a0 a1
    let p12 := fun hu => cl497 hu a0 a1
    let p13 := fun hu => cl454 hu p12
    let p14 := fun hu => cl260 hu a0
    let p15 := fun hu => cl492 hu p12 p13 p14
    let p16 := of_not_ne (fun hu => cl118 hu p11 p15)
    let p17 := fun hu => cl370 p16 hu
    let p18 := of_not_ne (fun hu => cl130 p17 p6 hu)
    cl198 p10 p18
  have cl499 : col 36 = 2 → False := fun a0 =>
    let p0 := fun hu => cl498 hu a0
    let p1 := fun hu => cl174 hu a0
    let p2 := fun hu => cl403 hu p1
    let p3 := fun hu => cl473 hu
    let p4 := of_not_ne (fun hu => cl82 hu p0 p3)
    let p5 := fun hu => cl277 hu p4
    let p6 := of_not_ne (fun hu => cl481 a0 p2 p5 hu)
    let p7 := of_not_ne (fun hu => cl454 p6 hu)
    let p8 := fun hu => cl352 p7 hu
    let p9 := fun hu => cl355 p7 hu
    let p10 := of_not_ne (fun hu => cl493 hu a0)
    let p11 := fun hu => cl375 p10 hu
    let p12 := of_not_ne (fun hu => cl142 p9 hu p11)
    let p13 := fun hu => cl206 hu p12
    let p14 := fun hu => cl410 hu p0 p8 p13 a0
    let p15 := fun hu => cl485 hu
    let p16 := fun hu => cl233 hu p12
    let p17 := fun hu => cl407 hu p16 p1
    let p18 := fun hu => cl411 hu p17 p13
    cl14 p14 p15 p18
  have cl500 : col 18 = 2 → col 35 ≠ 1 → col 11 = 1 → col 4 ≠ 2 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl76 hu a0
    let p1 := of_not_ne (fun hu => cl439 a2 hu p0)
    let p2 := fun hu => cl303 p1 hu
    let p3 := of_not_ne (fun hu => cl70 a4 hu p2)
    let p4 := fun hu => cl317 p3 hu
    let p5 := fun hu => cl499 hu
    let p6 := of_not_ne (fun hu => cl146 hu p4 p5)
    let p7 := fun hu => cl172 hu p6
    let p8 := of_not_ne (fun hu => cl425 p1 hu a4)
    let p9 := fun hu => cl171 hu p8
    let p10 := of_not_ne (fun hu => cl6 p7 hu p9)
    let p11 := fun hu => cl167 p10 hu
    let p12 := fun hu => cl407 hu p11 p9
    let p13 := fun hu => cl485 hu
    let p14 := of_not_ne (fun hu => cl424 p12 hu a3 p13)
    let p15 := fun hu => cl386 hu
    let p16 := fun hu => cl267 hu a0
    let p17 := of_not_ne (fun hu => cl50 hu p15 p16)
    let p18 := fun hu => cl271 p17 hu
    let p19 := fun hu => cl452 hu
    let p20 := of_not_ne (fun hu => cl150 p18 hu p19)
    let p21 := fun hu => cl377 hu p20
    let p22 := of_not_ne (fun hu => cl454 a0 hu)
    let p23 := fun hu => cl355 p22 hu
    let p24 := of_not_ne (fun hu => cl142 p23 a1 hu)
    let p25 := fun hu => cl375 hu p24
    let p26 := of_not_ne (fun hu => cl134 hu p21 p25)
    let p27 := fun hu => cl181 hu p26
    cl464 p14 p11 p27 p25 a3
  have cl501 : col 13 = 2 → col 14 ≠ 0 → col 27 ≠ 2 → col 28 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl276 a0 hu
    let p1 := of_not_ne (fun hu => cl58 a1 hu p0)
    let p2 := fun hu => cl282 a0 hu
    let p3 := of_not_ne (fun hu => cl114 hu a3 p2)
    let p4 := fun hu => cl292 hu p3
    cl478 p1 a2 p4
  have cl502 : col 33 ≠ 2 → col 37 = 0 → col 28 ≠ 1 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl456 a1 hu a0)
    let p1 := fun hu => cl289 hu p0
    let p2 := fun hu => cl112 p0 hu
    let p3 := fun hu => cl501 hu p1 p2 a2
    let p4 := of_not_ne (fun hu => cl54 a3 hu p3)
    let p5 := fun hu => cl284 p4 hu
    let p6 := fun hu => cl493 a0 hu
    let p7 := of_not_ne (fun hu => cl146 hu p5 p6)
    let p8 := fun hu => cl184 hu p7
    let p9 := fun hu => cl376 hu a1
    let p10 := of_not_ne (fun hu => cl134 p9 hu a0)
    let p11 := fun hu => cl182 hu p10
    let p12 := fun hu => cl275 p4 hu
    let p13 := of_not_ne (fun hu => cl58 p1 p12 hu)
    let p14 := fun hu => cl180 hu p13
    cl10 p8 p11 p14
  have cl503 : col 13 = 1 → col 2 ≠ 2 → col 30 ≠ 2 → col 26 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl284 a0 hu
    let p1 := fun hu => cl499 hu
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl184 hu p2
    let p4 := of_not_ne (fun hu => cl10 p3 hu a1)
    let p5 := fun hu => cl275 a0 hu
    let p6 := fun hu => cl172 hu p2
    let p7 := of_not_ne (fun hu => cl441 hu a2 p6)
    let p8 := of_not_ne (fun hu => cl455 hu p5 p7 a3 a4)
    cl176 p4 p8
  have cl504 : col 29 = 2 → col 20 = 0 → col 3 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl277 hu a1
    let p1 := fun hu => cl196 a2 hu
    let p2 := fun hu => cl84 a1 hu
    let p3 := of_not_ne (fun hu => cl427 a0 hu p1 p2)
    let p4 := fun hu => cl257 p3 hu
    let p5 := fun hu => cl187 a2 hu
    let p6 := fun hu => cl204 hu a0
    let p7 := of_not_ne (fun hu => cl18 p5 hu p6)
    let p8 := fun hu => cl206 p7 hu
    let p9 := fun hu => cl310 hu a1
    let p10 := fun hu => cl500 hu p8 p3 p6 p9
    let p11 := of_not_ne (fun hu => cl74 hu p4 p10)
    let p12 := fun hu => cl322 p11 hu
    let p13 := fun hu => cl354 hu a0
    let p14 := of_not_ne (fun hu => cl106 p12 hu p13)
    let p15 := fun hu => cl359 p14 hu
    let p16 := fun hu => cl16 a2 hu
    let p17 := fun hu => cl445 p2 p16 hu
    let p18 := of_not_ne (fun hu => cl150 hu p15 p17)
    let p19 := fun hu => cl372 a0 hu
    let p20 := of_not_ne (fun hu => cl130 p1 hu p19)
    let p21 := fun hu => cl368 hu p20
    let p22 := of_not_ne (fun hu => cl502 hu p18 p21 p0)
    let p23 := fun hu => cl183 hu p22
    let p24 := fun hu => cl254 p3 hu
    let p25 := fun hu => cl319 p11 hu
    let p26 := fun hu => cl388 hu
    let p27 := of_not_ne (fun hu => cl86 p25 p26 hu)
    let p28 := fun hu => cl306 hu p27
    let p29 := of_not_ne (fun hu => cl66 hu p24 p28)
    let p30 := fun hu => cl307 p29 hu
    let p31 := fun hu => cl390 hu
    let p32 := of_not_ne (fun hu => cl98 p30 p31 hu)
    let p33 := fun hu => cl351 p32 hu
    let p34 := fun hu => cl503 hu p23 p33 p12 p5
    let p35 := of_not_ne (fun hu => cl54 p0 p34 hu)
    let p36 := fun hu => cl250 hu p18
    let p37 := fun hu => cl385 hu
    let p38 := of_not_ne (fun hu => cl42 p36 p37 hu)
    let p39 := fun hu => cl249 p38 hu
    let p40 := of_not_ne (fun hu => cl501 p35 hu p39 p21)
    let p41 := fun hu => cl178 hu p40
    let p42 := of_not_ne (fun hu => cl10 p41 hu p23)
    let p43 := fun hu => cl176 p42 hu
    let p44 := fun hu => cl59 p40 hu
    let p45 := fun hu => cl482 hu p0 p44 p23
    let p46 := fun hu => cl499 hu
    let p47 := of_not_ne (fun hu => cl146 hu p45 p46)
    let p48 := fun hu => cl172 hu p47
    let p49 := of_not_ne (fun hu => cl441 hu p33 p48)
    cl455 p43 p44 p49 p12 p5
  have cl505 : col 2 ≠ 2 → col 2 ≠ 0 → col 14 ≠ 1 → col 25 ≠ 2 → col 32 ≠ 1 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl10 a1 hu a0)
    let p1 := fun hu => cl176 p0 hu
    let p2 := fun hu => cl422 hu a3 p1
    let p3 := fun hu => cl477 hu p2 a4
    let p4 := fun hu => cl185 p0 hu
    let p5 := fun hu => cl499 hu
    cl146 p3 p4 p5
  have cl506 : col 14 ≠ 1 → col 14 ≠ 2 → col 30 ≠ 2 → col 32 ≠ 1 → col 4 ≠ 1 → col 13 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl485 hu
    let p1 := of_not_ne (fun hu => cl14 hu p0 a6)
    let p2 := fun hu => cl187 p1 hu
    let p3 := of_not_ne (fun hu => cl18 p2 a4 hu)
    let p4 := fun hu => cl201 p3 hu
    let p5 := of_not_ne (fun hu => cl58 hu a0 a1)
    let p6 := fun hu => cl289 p5 hu
    let p7 := fun hu => cl178 hu p5
    let p8 := of_not_ne (fun hu => cl505 hu p7 a0 p4 a3 a5)
    let p9 := fun hu => cl183 p8 hu
    let p10 := fun hu => cl456 hu p6 p9
    let p11 := fun hu => cl452 hu
    let p12 := of_not_ne (fun hu => cl150 p10 hu p11)
    let p13 := fun hu => cl377 hu p12
    let p14 := of_not_ne (fun hu => cl134 hu p13 p9)
    let p15 := fun hu => cl373 p14 hu
    let p16 := fun hu => cl440 hu p15 a4 a6
    let p17 := fun hu => cl422 hu p4 p16
    let p18 := fun hu => cl177 p8 hu
    let p19 := of_not_ne (fun hu => cl34 hu p16 p18)
    let p20 := fun hu => cl166 hu p19
    cl441 p17 a2 p20
  have cl507 : col 37 = 0 → col 33 ≠ 2 → col 32 ≠ 1 → col 13 ≠ 0 → col 3 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl502 a1 a0 hu a3)
    let p1 := fun hu => cl115 hu p0
    let p2 := of_not_ne (fun hu => cl490 a4 hu a2 p1)
    let p3 := of_not_ne (fun hu => cl456 a0 hu a1)
    let p4 := fun hu => cl364 p3 hu
    let p5 := fun hu => cl392 hu
    let p6 := of_not_ne (fun hu => cl138 p4 p5 hu)
    cl300 p2 p6
  have cl508 : col 33 ≠ 2 → col 32 ≠ 1 → col 4 ≠ 1 → col 13 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl485 hu
    let p1 := of_not_ne (fun hu => cl14 hu p0 a4)
    let p2 := fun hu => cl187 p1 hu
    let p3 := of_not_ne (fun hu => cl18 p2 a2 hu)
    let p4 := fun hu => cl201 p3 hu
    let p5 := fun hu => cl507 hu a0 a1 a3 p1
    let p6 := fun hu => cl452 hu
    let p7 := of_not_ne (fun hu => cl150 p5 hu p6)
    let p8 := fun hu => cl377 hu p7
    let p9 := of_not_ne (fun hu => cl134 hu p8 a0)
    let p10 := fun hu => cl373 p9 hu
    let p11 := fun hu => cl440 hu p10 a2 a4
    let p12 := fun hu => cl422 hu p4 p11
    let p13 := fun hu => cl477 hu p12 a1
    let p14 := fun hu => cl474 hu a0 p12 p11 p10
    let p15 := fun hu => cl493 a0 hu
    cl146 p13 p14 p15
  have cl509 : col 13 = 2 → col 30 ≠ 2 → col 32 ≠ 1 → col 4 ≠ 1 → col 13 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl485 hu
    let p1 := of_not_ne (fun hu => cl14 hu p0 a5)
    let p2 := fun hu => cl276 a0 hu
    let p3 := of_not_ne (fun hu => cl506 hu p2 a1 a2 a3 a4 a5)
    let p4 := of_not_ne (fun hu => cl508 hu a2 a3 a4 a5)
    let p5 := fun hu => cl363 hu p4
    let p6 := of_not_ne (fun hu => cl478 p3 p5 hu)
    let p7 := fun hu => cl64 p6 hu
    let p8 := fun hu => cl59 hu p3
    let p9 := of_not_ne (fun hu => cl501 a0 p8 p5 hu)
    let p10 := fun hu => cl115 hu p9
    cl490 p1 p7 a2 p10
  have cl510 : col 20 = 0 → col 3 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl485 hu
    let p1 := of_not_ne (fun hu => cl14 hu p0 a1)
    let p2 := fun hu => cl504 hu a0 p1
    let p3 := of_not_ne (fun hu => cl118 a2 hu p2)
    let p4 := fun hu => cl371 p3 hu
    let p5 := fun hu => cl203 hu p3
    let p6 := fun hu => cl277 hu a0
    let p7 := of_not_ne (fun hu => cl508 hu p4 p5 p6 a1)
    let p8 := fun hu => cl183 hu p7
    let p9 := fun hu => cl310 hu a0
    let p10 := fun hu => cl84 a0 hu
    let p11 := fun hu => cl438 hu p4 p9 a2 p10
    let p12 := fun hu => cl509 hu p11 p4 p5 p6 a1
    let p13 := of_not_ne (fun hu => cl54 p6 hu p12)
    let p14 := fun hu => cl275 p13 hu
    let p15 := fun hu => cl187 p1 hu
    let p16 := of_not_ne (fun hu => cl18 p15 p5 hu)
    let p17 := fun hu => cl201 p16 hu
    let p18 := of_not_ne (fun hu => cl505 p8 hu p14 p17 p4 p6)
    let p19 := fun hu => cl284 p13 hu
    let p20 := fun hu => cl499 hu
    let p21 := of_not_ne (fun hu => cl146 hu p19 p20)
    cl184 p18 p21
  have cl511 : col 15 = 0 → col 32 ≠ 1 → col 3 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl64 a0 hu
    let p1 := fun hu => cl292 a0 hu
    cl490 a2 p0 a1 p1
  have cl512 : col 27 = 2 → col 4 ≠ 1 → col 32 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl363 a0 hu
    let p1 := of_not_ne (fun hu => cl508 p0 a2 a1 hu a3)
    let p2 := fun hu => cl283 p1 hu
    let p3 := fun hu => cl493 p0 hu
    let p4 := of_not_ne (fun hu => cl146 p2 hu p3)
    let p5 := fun hu => cl112 hu a0
    let p6 := fun hu => cl456 hu p5 p0
    let p7 := fun hu => cl452 hu
    let p8 := of_not_ne (fun hu => cl150 p6 hu p7)
    let p9 := fun hu => cl377 hu p8
    let p10 := of_not_ne (fun hu => cl134 hu p9 p0)
    let p11 := fun hu => cl373 p10 hu
    let p12 := fun hu => cl440 hu p11 a1 a3
    let p13 := of_not_ne (fun hu => cl474 p4 p0 hu p12 p11)
    let p14 := fun hu => cl485 hu
    let p15 := of_not_ne (fun hu => cl14 hu p14 a3)
    let p16 := fun hu => cl187 p15 hu
    let p17 := of_not_ne (fun hu => cl18 p16 a1 hu)
    let p18 := fun hu => cl201 p17 hu
    cl422 p13 p18 p12
  have cl513 : col 3 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl510 hu a0 a1
    let p1 := fun hu => cl473 hu
    let p2 := of_not_ne (fun hu => cl82 p0 hu p1)
    let p3 := fun hu => cl332 p2 hu
    let p4 := fun hu => cl260 hu p2
    let p5 := fun hu => cl485 hu
    let p6 := of_not_ne (fun hu => cl14 hu p5 a0)
    let p7 := fun hu => cl196 p6 hu
    let p8 := fun hu => cl427 hu p4 p7 p1
    let p9 := of_not_ne (fun hu => cl118 a1 hu p8)
    let p10 := fun hu => cl203 hu p9
    let p11 := of_not_ne (fun hu => cl130 p7 p3 hu)
    let p12 := fun hu => cl369 hu p11
    let p13 := fun hu => cl512 hu p10 p3 a0
    let p14 := fun hu => cl511 hu p3 p6
    let p15 := fun hu => cl478 hu p13 p14
    let p16 := fun hu => cl395 hu p12 p15 p14
    let p17 := of_not_ne (fun hu => cl508 hu p3 p10 p16 a0)
    let p18 := fun hu => cl183 hu p17
    let p19 := fun hu => cl187 p6 hu
    let p20 := of_not_ne (fun hu => cl18 p19 p10 hu)
    let p21 := fun hu => cl201 p20 hu
    let p22 := of_not_ne (fun hu => cl505 p18 hu p15 p21 p3 p16)
    let p23 := fun hu => cl278 hu p2
    let p24 := of_not_ne (fun hu => cl54 p16 p23 hu)
    let p25 := fun hu => cl276 p24 hu
    let p26 := of_not_ne (fun hu => cl58 hu p15 p25)
    cl178 p22 p26
  have cl514 : col 13 = 2 → col 14 ≠ 1 → col 32 = 0 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl276 a0 hu
    let p1 := of_not_ne (fun hu => cl58 hu a1 p0)
    let p2 := fun hu => cl57 hu a0
    let p3 := fun hu => cl417 p1 hu p2
    let p4 := fun hu => cl367 hu a2
    let p5 := fun hu => cl282 a0 hu
    let p6 := of_not_ne (fun hu => cl114 p4 hu p5)
    let p7 := fun hu => cl239 hu p6
    cl38 p3 p7 a3
  have cl515 : col 29 = 1 → col 2 = 0 → col 29 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl353 hu a0
    let p1 := of_not_ne (fun hu => cl513 hu a2)
    let p2 := fun hu => cl189 p1 hu
    let p3 := fun hu => cl467 hu p0 p2 a2
    let p4 := fun hu => cl175 a1 hu
    let p5 := fun hu => cl203 hu a0
    let p6 := of_not_ne (fun hu => cl411 p1 hu p5)
    let p7 := fun hu => cl231 hu p6
    let p8 := of_not_ne (fun hu => cl34 p4 hu p7)
    let p9 := fun hu => cl233 p8 hu
    let p10 := of_not_ne (fun hu => cl142 p3 p9 hu)
    let p11 := fun hu => cl357 hu p10
    let p12 := of_not_ne (fun hu => cl106 hu p0 p11)
    let p13 := fun hu => cl358 p12 hu
    let p14 := fun hu => cl181 a1 hu
    let p15 := fun hu => cl375 hu p10
    let p16 := of_not_ne (fun hu => cl134 p14 hu p15)
    let p17 := fun hu => cl377 p16 hu
    let p18 := fun hu => cl451 a2 hu
    cl150 p13 p17 p18
  have cl516 : col 26 ≠ 0 → col 29 = 2 → col 11 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl454 hu a0
    cl492 a1 a0 p0 a2
  have cl517 : col 2 = 0 → col 11 ≠ 1 → col 29 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl175 a0 hu
    let p1 := fun hu => cl515 hu a0 a2
    let p2 := of_not_ne (fun hu => cl118 a2 p1 hu)
    let p3 := of_not_ne (fun hu => cl516 hu p2 a1)
    let p4 := fun hu => cl355 p3 hu
    let p5 := fun hu => cl181 a0 hu
    let p6 := fun hu => cl358 p3 hu
    let p7 := fun hu => cl451 a2 hu
    let p8 := of_not_ne (fun hu => cl150 p6 hu p7)
    let p9 := fun hu => cl377 hu p8
    let p10 := of_not_ne (fun hu => cl134 p5 p9 hu)
    let p11 := fun hu => cl375 p10 hu
    let p12 := of_not_ne (fun hu => cl142 p4 hu p11)
    let p13 := fun hu => cl233 hu p12
    let p14 := of_not_ne (fun hu => cl34 p0 p13 hu)
    let p15 := of_not_ne (fun hu => cl513 hu a2)
    let p16 := fun hu => cl206 hu p12
    let p17 := of_not_ne (fun hu => cl411 p15 hu p16)
    cl231 p14 p17
  have cl518 : col 2 = 1 → col 32 = 0 → col 9 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl185 a0 hu
    let p1 := fun hu => cl499 hu
    let p2 := of_not_ne (fun hu => cl146 hu p0 p1)
    let p3 := fun hu => cl283 hu p2
    let p4 := fun hu => cl331 hu a1
    let p5 := fun hu => cl409 hu a2
    let p6 := fun hu => cl472 p5 hu
    let p7 := of_not_ne (fun hu => cl82 p4 hu p6)
    let p8 := fun hu => cl278 hu p7
    let p9 := fun hu => cl179 a0 hu
    let p10 := fun hu => cl514 hu p9 a1 a2
    cl54 p3 p8 p10
  have cl519 : col 27 ≠ 0 → col 14 ≠ 2 → col 32 = 0 → col 3 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl367 hu a2
    let p1 := fun hu => cl17 hu a3
    let p2 := fun hu => cl132 a2 hu
    let p3 := fun hu => cl462 hu a1 a0 p1 p2
    let p4 := fun hu => cl331 hu a2
    let p5 := fun hu => cl472 p1 hu
    let p6 := of_not_ne (fun hu => cl82 p4 hu p5)
    let p7 := fun hu => cl278 hu p6
    let p8 := of_not_ne (fun hu => cl54 p3 p7 hu)
    let p9 := fun hu => cl282 p8 hu
    let p10 := of_not_ne (fun hu => cl114 p0 hu p9)
    let p11 := fun hu => cl239 hu p10
    let p12 := fun hu => cl195 a3 hu
    let p13 := of_not_ne (fun hu => cl38 hu p11 p12)
    let p14 := fun hu => cl241 p13 hu
    let p15 := fun hu => cl391 hu
    let p16 := of_not_ne (fun hu => cl514 p8 hu a2 p12)
    let p17 := of_not_ne (fun hu => cl419 p16 hu a0)
    let p18 := fun hu => cl297 p17 hu
    cl126 p14 p15 p18
  have cl520 : col 32 = 0 → col 29 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl331 hu a0
    let p1 := fun hu => cl473 hu
    let p2 := of_not_ne (fun hu => cl82 p0 hu p1)
    let p3 := fun hu => cl260 hu p2
    let p4 := fun hu => cl517 hu p3 a1
    let p5 := of_not_ne (fun hu => cl513 hu a1)
    let p6 := fun hu => cl195 p5 hu
    let p7 := fun hu => cl518 hu a0 p6
    let p8 := of_not_ne (fun hu => cl10 p4 p7 hu)
    let p9 := fun hu => cl180 p8 hu
    let p10 := of_not_ne (fun hu => cl519 hu p9 a0 p5)
    let p11 := fun hu => cl361 p10 hu
    let p12 := fun hu => cl183 p8 hu
    let p13 := of_not_ne (fun hu => cl134 p11 hu p12)
    let p14 := fun hu => cl377 p13 hu
    let p15 := fun hu => cl451 a1 hu
    let p16 := of_not_ne (fun hu => cl150 hu p14 p15)
    let p17 := fun hu => cl358 hu p16
    let p18 := fun hu => cl454 hu p17
    let p19 := fun hu => cl492 hu p17 p18 p3
    let p20 := of_not_ne (fun hu => cl118 a1 hu p19)
    let p21 := fun hu => cl353 hu p20
    let p22 := of_not_ne (fun hu => cl106 p17 p21 hu)
    let p23 := fun hu => cl189 p5 hu
    let p24 := fun hu => cl467 hu p21 p23 a1
    let p25 := fun hu => cl374 p13 hu
    let p26 := of_not_ne (fun hu => cl142 p24 p25 hu)
    cl357 p22 p26
  have cl521 : col 18 ≠ 0 → col 29 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl513 hu a1)
    let p1 := fun hu => cl520 hu a1
    let p2 := fun hu => cl198 p0 hu
    let p3 := of_not_ne (fun hu => cl130 p1 hu p2)
    let p4 := fun hu => cl371 hu p3
    let p5 := of_not_ne (fun hu => cl118 a1 p4 hu)
    let p6 := fun hu => cl473 hu
    let p7 := of_not_ne (fun hu => cl427 p5 hu p1 p6)
    let p8 := fun hu => cl257 p7 hu
    let p9 := of_not_ne (fun hu => cl74 a0 p8 hu)
    let p10 := fun hu => cl189 p0 hu
    let p11 := fun hu => cl332 hu p3
    let p12 := of_not_ne (fun hu => cl82 hu p11 p6)
    let p13 := fun hu => cl310 hu p12
    let p14 := of_not_ne (fun hu => cl500 p9 hu p7 p10 p13)
    let p15 := fun hu => cl233 hu p14
    let p16 := of_not_ne (fun hu => cl439 p7 hu a0)
    let p17 := of_not_ne (fun hu => cl425 p16 hu p13)
    let p18 := fun hu => cl171 hu p17
    let p19 := fun hu => cl407 hu p15 p18
    let p20 := fun hu => cl206 hu p14
    cl411 p0 p19 p20
  have cl522 : col 29 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl520 hu a0
    let p1 := of_not_ne (fun hu => cl513 hu a0)
    let p2 := fun hu => cl198 p1 hu
    let p3 := of_not_ne (fun hu => cl130 p0 hu p2)
    let p4 := fun hu => cl332 hu p3
    let p5 := fun hu => cl473 hu
    let p6 := of_not_ne (fun hu => cl82 hu p4 p5)
    let p7 := fun hu => cl277 hu p6
    let p8 := of_not_ne (fun hu => cl521 hu a0)
    let p9 := fun hu => cl322 p8 hu
    let p10 := fun hu => cl371 hu p3
    let p11 := of_not_ne (fun hu => cl118 a0 p10 hu)
    let p12 := fun hu => cl354 hu p11
    let p13 := of_not_ne (fun hu => cl106 p9 hu p12)
    let p14 := fun hu => cl359 p13 hu
    let p15 := fun hu => cl451 a0 hu
    let p16 := of_not_ne (fun hu => cl150 hu p14 p15)
    let p17 := fun hu => cl368 hu p3
    let p18 := of_not_ne (fun hu => cl502 hu p16 p17 p7)
    let p19 := fun hu => cl183 hu p18
    let p20 := of_not_ne (fun hu => cl427 p11 hu p0 p5)
    let p21 := fun hu => cl254 p20 hu
    let p22 := fun hu => cl319 p8 hu
    let p23 := fun hu => cl388 hu
    let p24 := of_not_ne (fun hu => cl86 p22 p23 hu)
    let p25 := fun hu => cl306 hu p24
    let p26 := of_not_ne (fun hu => cl66 hu p21 p25)
    let p27 := fun hu => cl307 p26 hu
    let p28 := fun hu => cl390 hu
    let p29 := of_not_ne (fun hu => cl98 p27 p28 hu)
    let p30 := fun hu => cl351 p29 hu
    let p31 := fun hu => cl356 p13 hu
    let p32 := fun hu => cl375 p18 hu
    let p33 := of_not_ne (fun hu => cl142 hu p31 p32)
    let p34 := fun hu => cl205 hu p33
    let p35 := fun hu => cl503 hu p19 p30 p9 p34
    let p36 := of_not_ne (fun hu => cl54 p7 p35 hu)
    let p37 := fun hu => cl250 hu p16
    let p38 := fun hu => cl385 hu
    let p39 := of_not_ne (fun hu => cl42 p37 p38 hu)
    let p40 := fun hu => cl249 p39 hu
    let p41 := of_not_ne (fun hu => cl501 p36 hu p40 p17)
    let p42 := fun hu => cl178 hu p41
    let p43 := of_not_ne (fun hu => cl10 p42 hu p19)
    let p44 := fun hu => cl176 p43 hu
    let p45 := fun hu => cl59 p41 hu
    let p46 := fun hu => cl482 hu p7 p45 p19
    let p47 := fun hu => cl499 hu
    let p48 := of_not_ne (fun hu => cl146 hu p46 p47)
    let p49 := fun hu => cl172 hu p48
    let p50 := of_not_ne (fun hu => cl441 hu p30 p49)
    cl455 p44 p45 p50 p9 p34
  have cl525 : col 4 = 0 → False := fun a0 =>
    let p0 := fun hu => cl202 a0 hu
    cl522 p0
  have cl527 : col 26 = 0 → False := fun a0 =>
    let p0 := fun hu => cl322 hu a0
    let p1 := fun hu => cl352 a0 hu
    cl521 p0 p1
  have cl528 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl370 hu a0
    cl520 a0 p0
  have cl529 : col 18 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl454 a0 hu)
    cl527 p0
  have cl530 : col 2 = 1 → col 8 ≠ 1 → col 30 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl179 a0 hu
    let p1 := fun hu => cl185 a0 hu
    let p2 := fun hu => cl499 hu
    let p3 := of_not_ne (fun hu => cl146 hu p1 p2)
    let p4 := fun hu => cl172 hu p3
    let p5 := of_not_ne (fun hu => cl441 hu a2 p4)
    let p6 := fun hu => cl527 hu
    let p7 := fun hu => cl525 hu
    cl455 a1 p0 p5 p6 p7
  have cl533 : col 33 ≠ 2 → col 3 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl528 hu
    let p1 := fun hu => cl198 a1 hu
    let p2 := of_not_ne (fun hu => cl130 p0 hu p1)
    let p3 := fun hu => cl368 hu p2
    let p4 := fun hu => cl332 hu p2
    let p5 := fun hu => cl17 hu a1
    let p6 := fun hu => cl472 p5 hu
    let p7 := of_not_ne (fun hu => cl82 hu p4 p6)
    let p8 := fun hu => cl277 hu p7
    let p9 := fun hu => cl502 a0 hu p3 p8
    let p10 := fun hu => cl452 hu
    let p11 := of_not_ne (fun hu => cl150 p9 hu p10)
    let p12 := fun hu => cl377 hu p11
    let p13 := of_not_ne (fun hu => cl134 hu p12 a0)
    let p14 := fun hu => cl373 p13 hu
    let p15 := fun hu => cl525 hu
    let p16 := fun hu => cl189 a1 hu
    let p17 := of_not_ne (fun hu => cl18 p15 hu p16)
    let p18 := fun hu => cl206 p17 hu
    let p19 := fun hu => cl527 hu
    let p20 := fun hu => cl359 hu p11
    let p21 := of_not_ne (fun hu => cl106 p19 p20 hu)
    let p22 := fun hu => cl357 p21 hu
    cl142 p14 p18 p22
  have cl534 : col 2 ≠ 1 → col 3 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl528 hu
    let p1 := fun hu => cl198 a1 hu
    let p2 := of_not_ne (fun hu => cl130 p0 hu p1)
    let p3 := fun hu => cl332 hu p2
    let p4 := fun hu => cl17 hu a1
    let p5 := fun hu => cl472 p4 hu
    let p6 := of_not_ne (fun hu => cl82 hu p3 p5)
    let p7 := fun hu => cl277 hu p6
    let p8 := of_not_ne (fun hu => cl533 hu a1)
    let p9 := fun hu => cl183 hu p8
    let p10 := of_not_ne (fun hu => cl10 hu a0 p9)
    let p11 := fun hu => cl178 p10 hu
    let p12 := fun hu => cl363 hu p8
    let p13 := fun hu => cl368 hu p2
    let p14 := fun hu => cl501 hu p11 p12 p13
    let p15 := of_not_ne (fun hu => cl54 p7 hu p14)
    let p16 := fun hu => cl184 p10 hu
    let p17 := fun hu => cl499 hu
    let p18 := of_not_ne (fun hu => cl146 p16 hu p17)
    cl284 p15 p18
  have cl535 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl528 hu
    let p1 := fun hu => cl198 a0 hu
    let p2 := of_not_ne (fun hu => cl130 p0 hu p1)
    let p3 := fun hu => cl332 hu p2
    let p4 := fun hu => cl17 hu a0
    let p5 := fun hu => cl472 p4 hu
    let p6 := of_not_ne (fun hu => cl82 hu p3 p5)
    let p7 := of_not_ne (fun hu => cl534 hu a0)
    let p8 := fun hu => cl176 p7 hu
    let p9 := of_not_ne (fun hu => cl530 p7 p8 hu)
    let p10 := fun hu => cl124 hu p9
    let p11 := fun hu => cl315 hu p9
    let p12 := fun hu => cl453 hu p10 p11
    let p13 := of_not_ne (fun hu => cl394 p6 hu p12 p11)
    let p14 := fun hu => cl257 p13 hu
    let p15 := fun hu => cl529 hu
    let p16 := of_not_ne (fun hu => cl74 hu p14 p15)
    let p17 := fun hu => cl388 hu
    let p18 := fun hu => cl310 hu p6
    let p19 := of_not_ne (fun hu => cl70 p18 hu p11)
    let p20 := fun hu => cl302 hu p19
    let p21 := of_not_ne (fun hu => cl66 p12 p20 hu)
    let p22 := fun hu => cl306 p21 hu
    let p23 := of_not_ne (fun hu => cl86 hu p17 p22)
    cl319 p16 p23
  have cl536 : col 3 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl485 hu
    let p1 := fun hu => cl535 hu
    cl14 a0 p0 p1
  have cl538 : col 2 = 1 → col 8 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl388 hu
    let p1 := of_not_ne (fun hu => cl530 a0 a1 hu)
    let p2 := fun hu => cl124 hu p1
    let p3 := fun hu => cl315 hu p1
    let p4 := fun hu => cl453 hu p2 p3
    let p5 := fun hu => cl185 a0 hu
    let p6 := fun hu => cl499 hu
    let p7 := of_not_ne (fun hu => cl146 hu p5 p6)
    let p8 := fun hu => cl316 hu p7
    let p9 := of_not_ne (fun hu => cl70 p8 hu p3)
    let p10 := fun hu => cl302 hu p9
    let p11 := of_not_ne (fun hu => cl66 p4 p10 hu)
    let p12 := fun hu => cl306 p11 hu
    let p13 := of_not_ne (fun hu => cl86 hu p0 p12)
    let p14 := fun hu => cl319 hu p13
    let p15 := fun hu => cl311 p9 hu
    let p16 := fun hu => cl473 hu
    let p17 := of_not_ne (fun hu => cl82 hu p15 p16)
    let p18 := of_not_ne (fun hu => cl394 p17 hu p4 p3)
    let p19 := fun hu => cl257 p18 hu
    let p20 := fun hu => cl529 hu
    cl74 p14 p19 p20
  have cl539 : col 14 ≠ 1 → col 32 ≠ 1 → col 36 = 1 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl482 a2 hu a0 a3)
    let p1 := fun hu => cl528 hu
    let p2 := of_not_ne (fun hu => cl130 p1 a1 hu)
    let p3 := fun hu => cl369 hu p2
    let p4 := of_not_ne (fun hu => cl395 p0 p3 a0 hu)
    let p5 := of_not_ne (fun hu => cl536 hu)
    cl511 p4 a1 p5
  have cl540 : col 27 = 2 → col 33 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl363 a0 hu
    let p1 := of_not_ne (fun hu => cl134 a1 hu p0)
    let p2 := fun hu => cl112 hu a0
    let p3 := fun hu => cl456 hu p2 p0
    let p4 := fun hu => cl452 hu
    let p5 := of_not_ne (fun hu => cl150 p3 hu p4)
    cl377 p1 p5
  have cl541 : col 32 = 1 → col 2 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl332 hu a0
    let p1 := fun hu => cl197 hu a0
    let p2 := fun hu => cl472 p1 hu
    let p3 := of_not_ne (fun hu => cl82 hu p0 p2)
    let p4 := fun hu => cl277 hu p3
    let p5 := fun hu => cl184 a1 hu
    let p6 := fun hu => cl499 hu
    let p7 := of_not_ne (fun hu => cl146 p5 hu p6)
    let p8 := fun hu => cl284 hu p7
    let p9 := fun hu => cl178 a1 hu
    let p10 := fun hu => cl181 a1 hu
    let p11 := fun hu => cl540 hu p10
    let p12 := fun hu => cl368 hu a0
    let p13 := fun hu => cl501 hu p9 p11 p12
    cl54 p4 p8 p13
  have cl542 : col 2 = 0 → col 2 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl541 hu a0
    let p1 := fun hu => cl184 a0 hu
    let p2 := fun hu => cl499 hu
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := of_not_ne (fun hu => cl539 hu p0 p3 a1)
    let p5 := fun hu => cl181 a0 hu
    let p6 := fun hu => cl540 hu p5
    let p7 := of_not_ne (fun hu => cl536 hu)
    let p8 := fun hu => cl511 hu p0 p7
    cl478 p4 p6 p8
  have cl543 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl176 a0 hu
    cl538 a0 p0
  have cl544 : col 27 ≠ 2 → col 2 = 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl183 a1 hu
    let p1 := fun hu => cl478 hu a0 a2
    let p2 := fun hu => cl180 a1 hu
    let p3 := of_not_ne (fun hu => cl58 hu p1 p2)
    let p4 := fun hu => cl289 p3 hu
    let p5 := of_not_ne (fun hu => cl110 p4 hu a0)
    let p6 := fun hu => cl362 p5 hu
    let p7 := of_not_ne (fun hu => cl134 hu p6 p0)
    let p8 := fun hu => cl373 p7 hu
    let p9 := fun hu => cl527 hu
    let p10 := fun hu => cl456 hu p4 p0
    let p11 := fun hu => cl452 hu
    let p12 := of_not_ne (fun hu => cl150 p10 hu p11)
    let p13 := fun hu => cl359 hu p12
    let p14 := of_not_ne (fun hu => cl106 p9 p13 hu)
    let p15 := fun hu => cl357 p14 hu
    let p16 := of_not_ne (fun hu => cl142 p8 hu p15)
    let p17 := fun hu => cl206 hu p16
    let p18 := fun hu => cl274 hu p3
    let p19 := fun hu => cl533 p0 hu
    let p20 := of_not_ne (fun hu => cl508 p0 hu p17 p18 p19)
    let p21 := fun hu => cl332 hu p20
    let p22 := fun hu => cl473 hu
    let p23 := of_not_ne (fun hu => cl82 hu p21 p22)
    let p24 := fun hu => cl233 hu p16
    let p25 := fun hu => cl525 hu
    let p26 := fun hu => cl455 p24 p1 hu p9 p25
    let p27 := fun hu => cl403 hu p26
    let p28 := fun hu => cl177 a1 hu
    let p29 := of_not_ne (fun hu => cl34 hu p24 p28)
    let p30 := fun hu => cl166 hu p29
    let p31 := of_not_ne (fun hu => cl441 p26 hu p30)
    let p32 := fun hu => cl315 hu p31
    let p33 := fun hu => cl453 hu p27 p32
    let p34 := of_not_ne (fun hu => cl394 p23 hu p33 p32)
    let p35 := fun hu => cl257 p34 hu
    let p36 := fun hu => cl529 hu
    let p37 := of_not_ne (fun hu => cl74 hu p35 p36)
    let p38 := fun hu => cl388 hu
    let p39 := fun hu => cl474 hu p0 p26 p24 p8
    let p40 := fun hu => cl186 a1 hu
    let p41 := of_not_ne (fun hu => cl146 hu p39 p40)
    let p42 := fun hu => cl316 hu p41
    let p43 := of_not_ne (fun hu => cl70 p42 hu p32)
    let p44 := fun hu => cl302 hu p43
    let p45 := of_not_ne (fun hu => cl66 p33 p44 hu)
    let p46 := fun hu => cl306 p45 hu
    let p47 := of_not_ne (fun hu => cl86 hu p38 p46)
    cl319 p37 p47
  have cl545 : col 2 = 2 → col 15 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl544 hu a0 a1)
    let p1 := of_not_ne (fun hu => cl540 p0 hu)
    let p2 := fun hu => cl373 p1 hu
    let p3 := fun hu => cl527 hu
    let p4 := fun hu => cl112 hu p0
    let p5 := fun hu => cl183 a0 hu
    let p6 := fun hu => cl456 hu p4 p5
    let p7 := fun hu => cl452 hu
    let p8 := of_not_ne (fun hu => cl150 p6 hu p7)
    let p9 := fun hu => cl359 hu p8
    let p10 := of_not_ne (fun hu => cl106 p3 p9 hu)
    let p11 := fun hu => cl357 p10 hu
    let p12 := of_not_ne (fun hu => cl142 p2 hu p11)
    let p13 := fun hu => cl206 hu p12
    let p14 := fun hu => cl533 p5 hu
    let p15 := of_not_ne (fun hu => cl512 p0 p13 hu p14)
    let p16 := fun hu => cl332 hu p15
    let p17 := fun hu => cl473 hu
    let p18 := of_not_ne (fun hu => cl82 hu p16 p17)
    let p19 := fun hu => cl525 hu
    let p20 := of_not_ne (fun hu => cl18 p19 p13 hu)
    let p21 := fun hu => cl201 p20 hu
    let p22 := fun hu => cl233 hu p12
    let p23 := fun hu => cl422 hu p21 p22
    let p24 := fun hu => cl177 a0 hu
    let p25 := of_not_ne (fun hu => cl34 hu p22 p24)
    let p26 := fun hu => cl166 hu p25
    let p27 := of_not_ne (fun hu => cl441 p23 hu p26)
    let p28 := fun hu => cl124 hu p27
    let p29 := fun hu => cl315 hu p27
    let p30 := fun hu => cl453 hu p28 p29
    let p31 := of_not_ne (fun hu => cl394 p18 hu p30 p29)
    let p32 := fun hu => cl257 p31 hu
    let p33 := fun hu => cl529 hu
    let p34 := of_not_ne (fun hu => cl74 hu p32 p33)
    let p35 := fun hu => cl388 hu
    let p36 := fun hu => cl310 hu p18
    let p37 := of_not_ne (fun hu => cl70 p36 hu p29)
    let p38 := fun hu => cl302 hu p37
    let p39 := of_not_ne (fun hu => cl66 p30 p38 hu)
    let p40 := fun hu => cl306 p39 hu
    let p41 := of_not_ne (fun hu => cl86 hu p35 p40)
    cl319 p34 p41
  have cl546 : col 2 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl542 hu a0
    let p1 := fun hu => cl543 hu
    cl10 p0 p1 a0
  have cl549 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl180 hu a0
    cl546 p0
  have cl553 : col 15 = 2 → False := fun a0 =>
    let p0 := fun hu => cl64 hu a0
    let p1 := fun hu => cl545 hu p0
    cl546 p1
  have cl554 : col 14 = 0 → False := fun a0 =>
    let p0 := fun hu => cl286 a0 hu
    let p1 := fun hu => cl545 hu p0
    cl546 p1
  have cl555 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl292 hu a0
    let p1 := fun hu => cl545 hu p0
    cl546 p1
  have cl558 : col 32 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl536 hu)
    let p1 := fun hu => cl553 hu
    let p2 := fun hu => cl555 hu
    cl490 p0 p1 a0 p2
  have cl559 : col 14 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl554 hu
    let p1 := fun hu => cl549 hu
    cl58 p0 a0 p1
  have cl563 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl332 a0 hu
    cl558 p0
  have cl564 : col 28 = 1 → False := fun a0 =>
    let p0 := fun hu => cl368 a0 hu
    cl558 p0
  have cl565 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl275 a0 hu
    cl559 p0
  have cl570 : col 20 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl563 hu
    let p1 := fun hu => cl473 hu
    cl82 a0 p0 p1
  have cl571 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl564 hu
    let p2 := fun hu => cl282 a0 hu
    cl114 p0 p1 p2
  have cl576 : col 13 = 0 → False := fun a0 =>
    let p0 := fun hu => cl277 a0 hu
    cl570 p0
  have cl578 : False := 
    let p0 := fun hu => cl576 hu
    let p1 := fun hu => cl565 hu
    let p2 := fun hu => cl571 hu
    cl54 p0 p1 p2
  exact cl578
