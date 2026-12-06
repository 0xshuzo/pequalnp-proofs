import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27447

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

end PEqualNP.Outside.L_lib_27447

open PEqualNP.Outside.L_lib_27447 in
theorem PEqualNP.Outside.L_lib_27447 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 5), (0, 17), (0, 27), (1, 3), (1, 17), (1, 18), (1, 27), (2, 6), (2, 16), (2, 36), (3, 9), (3, 15), (3, 26), (4, 14), (4, 16), (4, 33), (5, 10), (5, 14), (5, 19), (6, 9), (6, 11), (6, 34), (7, 10), (7, 19), (7, 20), (7, 29), (7, 35), (8, 22), (8, 29), (8, 36), (9, 12), (9, 23), (10, 24), (10, 25), (11, 16), (11, 20), (11, 23), (11, 33), (12, 15), (12, 31), (12, 34), (13, 17), (13, 18), (13, 28), (13, 35), (14, 25), (14, 30), (15, 18), (15, 22), (16, 30), (17, 33), (18, 32), (19, 21), (19, 27), (20, 27), (21, 26), (21, 28), (21, 35), (22, 31), (22, 32), (23, 26), (23, 28), (24, 29), (24, 36), (25, 36), (26, 27), (28, 33), (29, 32), (30, 36), (31, 36), (32, 35), (34, 36)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 2) (col0 36) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 5), (0, 17), (0, 27), (1, 3), (1, 17), (1, 18), (1, 27), (2, 6), (2, 16), (2, 36), (3, 9), (3, 15), (3, 26), (4, 14), (4, 16), (4, 33), (5, 10), (5, 14), (5, 19), (6, 9), (6, 11), (6, 34), (7, 10), (7, 19), (7, 20), (7, 29), (7, 35), (8, 22), (8, 29), (8, 36), (9, 12), (9, 23), (10, 24), (10, 25), (11, 16), (11, 20), (11, 23), (11, 33), (12, 15), (12, 31), (12, 34), (13, 17), (13, 18), (13, 28), (13, 35), (14, 25), (14, 30), (15, 18), (15, 22), (16, 30), (17, 33), (18, 32), (19, 21), (19, 27), (20, 27), (21, 26), (21, 28), (21, 35), (22, 31), (22, 32), (23, 26), (23, 28), (24, 29), (24, 36), (25, 36), (26, 27), (28, 33), (29, 32), (30, 36), (31, 36), (32, 35), (34, 36)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 2) (col0 36) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 2 = 0 := perm_left (col0 2) (col0 36)
  have cv0 : col 36 = 1 := perm_right (col0 2) (col0 36) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e72 := (peel h).1
  have cl0 : col 2 ≠ 0 → False := fun h => h cu0
  have cl1 : col 36 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl4 : col 0 = 0 → col 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl8 : col 1 = 0 → col 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl9 : col 1 = 1 → col 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl15 : col 3 = 0 → col 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl17 : col 3 = 1 → col 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl24 : col 5 = 0 → col 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl33 : col 7 = 1 → col 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl41 : col 9 = 1 → col 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl53 : col 12 = 1 → col 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl56 : col 13 = 0 → col 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl57 : col 13 = 1 → col 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl63 : col 15 = 0 → col 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl72 : col 17 = 0 → col 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl73 : col 17 = 1 → col 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl75 : col 18 = 0 → col 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl79 : col 19 = 0 → col 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl89 : col 21 = 1 → col 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl92 : col 22 = 0 → col 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl96 : col 23 = 0 → col 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl107 : col 26 = 0 → col 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl108 : col 26 = 0 → col 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl112 : col 27 = 0 → col 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl113 : col 27 = 1 → col 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl120 : col 29 = 0 → col 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl132 : col 32 = 0 → col 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl137 : col 33 = 1 → col 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl150 : col 0 = 0 → col 4 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl151 : col 0 = 1 → col 4 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl152 : col 0 = 2 → col 4 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl153 : col 0 = 0 → col 5 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl154 : col 0 = 1 → col 5 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl155 : col 0 = 2 → col 5 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl156 : col 0 = 0 → col 17 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl157 : col 0 = 1 → col 17 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl158 : col 0 = 2 → col 17 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl159 : col 0 = 0 → col 27 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl160 : col 0 = 1 → col 27 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl161 : col 0 = 2 → col 27 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl162 : col 1 = 0 → col 3 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl163 : col 1 = 1 → col 3 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl164 : col 1 = 2 → col 3 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl165 : col 1 = 0 → col 17 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl166 : col 1 = 1 → col 17 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl167 : col 1 = 2 → col 17 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl168 : col 1 = 0 → col 18 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl169 : col 1 = 1 → col 18 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl170 : col 1 = 2 → col 18 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl171 : col 1 = 0 → col 27 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl172 : col 1 = 1 → col 27 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl173 : col 1 = 2 → col 27 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl174 : col 2 = 0 → col 6 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl177 : col 2 = 0 → col 16 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl183 : col 3 = 0 → col 9 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl184 : col 3 = 1 → col 9 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl185 : col 3 = 2 → col 9 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl186 : col 3 = 0 → col 15 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl187 : col 3 = 1 → col 15 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl188 : col 3 = 2 → col 15 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl189 : col 3 = 0 → col 26 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl190 : col 3 = 1 → col 26 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl191 : col 3 = 2 → col 26 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl192 : col 4 = 0 → col 14 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl193 : col 4 = 1 → col 14 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl194 : col 4 = 2 → col 14 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl196 : col 4 = 1 → col 16 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl197 : col 4 = 2 → col 16 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl198 : col 4 = 0 → col 33 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl199 : col 4 = 1 → col 33 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl200 : col 4 = 2 → col 33 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl201 : col 5 = 0 → col 10 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl202 : col 5 = 1 → col 10 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl203 : col 5 = 2 → col 10 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl205 : col 5 = 1 → col 14 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl206 : col 5 = 2 → col 14 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl207 : col 5 = 0 → col 19 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl208 : col 5 = 1 → col 19 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl209 : col 5 = 2 → col 19 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl211 : col 6 = 1 → col 9 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl212 : col 6 = 2 → col 9 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl214 : col 6 = 1 → col 11 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl215 : col 6 = 2 → col 11 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl218 : col 6 = 2 → col 34 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl219 : col 7 = 0 → col 10 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl220 : col 7 = 1 → col 10 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl221 : col 7 = 2 → col 10 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl222 : col 7 = 0 → col 19 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl223 : col 7 = 1 → col 19 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl224 : col 7 = 2 → col 19 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl225 : col 7 = 0 → col 20 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl226 : col 7 = 1 → col 20 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl227 : col 7 = 2 → col 20 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl228 : col 7 = 0 → col 29 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl229 : col 7 = 1 → col 29 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl230 : col 7 = 2 → col 29 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl231 : col 7 = 0 → col 35 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl232 : col 7 = 1 → col 35 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl233 : col 7 = 2 → col 35 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl234 : col 8 = 0 → col 22 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl236 : col 8 = 2 → col 22 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl237 : col 8 = 0 → col 29 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl239 : col 8 = 2 → col 29 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl241 : col 8 = 1 → col 36 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl243 : col 9 = 0 → col 12 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl244 : col 9 = 1 → col 12 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl245 : col 9 = 2 → col 12 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl246 : col 9 = 0 → col 23 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl247 : col 9 = 1 → col 23 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl248 : col 9 = 2 → col 23 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl249 : col 10 = 0 → col 24 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl251 : col 10 = 2 → col 24 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl252 : col 10 = 0 → col 25 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl254 : col 10 = 2 → col 25 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl256 : col 11 = 1 → col 16 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl257 : col 11 = 2 → col 16 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl258 : col 11 = 0 → col 20 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl259 : col 11 = 1 → col 20 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl260 : col 11 = 2 → col 20 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl261 : col 11 = 0 → col 23 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl262 : col 11 = 1 → col 23 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl263 : col 11 = 2 → col 23 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl264 : col 11 = 0 → col 33 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl265 : col 11 = 1 → col 33 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl266 : col 11 = 2 → col 33 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl267 : col 12 = 0 → col 15 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl268 : col 12 = 1 → col 15 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl269 : col 12 = 2 → col 15 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl270 : col 12 = 0 → col 31 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl272 : col 12 = 2 → col 31 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl273 : col 12 = 0 → col 34 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl275 : col 12 = 2 → col 34 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl276 : col 13 = 0 → col 17 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl277 : col 13 = 1 → col 17 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl278 : col 13 = 2 → col 17 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl279 : col 13 = 0 → col 18 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl280 : col 13 = 1 → col 18 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl281 : col 13 = 2 → col 18 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl282 : col 13 = 0 → col 28 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl283 : col 13 = 1 → col 28 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl284 : col 13 = 2 → col 28 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl285 : col 13 = 0 → col 35 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl286 : col 13 = 1 → col 35 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl287 : col 13 = 2 → col 35 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl288 : col 14 = 0 → col 25 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl290 : col 14 = 2 → col 25 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl291 : col 14 = 0 → col 30 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl294 : col 15 = 0 → col 18 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl295 : col 15 = 1 → col 18 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl296 : col 15 = 2 → col 18 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl297 : col 15 = 0 → col 22 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl298 : col 15 = 1 → col 22 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl299 : col 15 = 2 → col 22 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl302 : col 16 = 2 → col 30 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl303 : col 17 = 0 → col 33 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl304 : col 17 = 1 → col 33 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl305 : col 17 = 2 → col 33 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl306 : col 18 = 0 → col 32 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl307 : col 18 = 1 → col 32 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl308 : col 18 = 2 → col 32 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl309 : col 19 = 0 → col 21 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl310 : col 19 = 1 → col 21 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl311 : col 19 = 2 → col 21 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl312 : col 19 = 0 → col 27 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl313 : col 19 = 1 → col 27 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl314 : col 19 = 2 → col 27 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl315 : col 20 = 0 → col 27 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl316 : col 20 = 1 → col 27 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl317 : col 20 = 2 → col 27 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl318 : col 21 = 0 → col 26 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl319 : col 21 = 1 → col 26 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl320 : col 21 = 2 → col 26 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl321 : col 21 = 0 → col 28 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl322 : col 21 = 1 → col 28 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl323 : col 21 = 2 → col 28 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl324 : col 21 = 0 → col 35 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl325 : col 21 = 1 → col 35 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl326 : col 21 = 2 → col 35 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl327 : col 22 = 0 → col 31 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl329 : col 22 = 2 → col 31 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl330 : col 22 = 0 → col 32 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl331 : col 22 = 1 → col 32 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl332 : col 22 = 2 → col 32 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl333 : col 23 = 0 → col 26 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl334 : col 23 = 1 → col 26 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl335 : col 23 = 2 → col 26 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl336 : col 23 = 0 → col 28 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl337 : col 23 = 1 → col 28 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl338 : col 23 = 2 → col 28 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl339 : col 24 = 0 → col 29 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl341 : col 24 = 2 → col 29 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl343 : col 24 = 1 → col 36 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl346 : col 25 = 1 → col 36 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl348 : col 26 = 0 → col 27 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl349 : col 26 = 1 → col 27 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl350 : col 26 = 2 → col 27 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl351 : col 28 = 0 → col 33 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl352 : col 28 = 1 → col 33 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl353 : col 28 = 2 → col 33 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl354 : col 29 = 0 → col 32 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl355 : col 29 = 1 → col 32 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl356 : col 29 = 2 → col 32 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl358 : col 30 = 1 → col 36 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl361 : col 31 = 1 → col 36 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl363 : col 32 = 0 → col 35 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl364 : col 32 = 1 → col 35 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl365 : col 32 = 2 → col 35 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl367 : col 34 = 1 → col 36 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl373 : col 6 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl174 p0 a0
  have cl374 : col 16 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl177 p0 a0
  have cl375 : col 8 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl241 a0 p0
  have cl376 : col 24 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl343 a0 p0
  have cl377 : col 25 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl346 a0 p0
  have cl378 : col 30 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl358 a0 p0
  have cl379 : col 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl361 a0 p0
  have cl380 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl367 a0 p0
  have cl381 : col 4 = 0 → col 14 ≠ 2 → col 5 ≠ 0 → col 27 ≠ 2 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl192 a0 hu
    let p1 := of_not_ne (fun hu => cl58 p0 hu a1)
    let p2 := fun hu => cl205 hu p1
    let p3 := of_not_ne (fun hu => cl22 a2 p2 hu)
    let p4 := fun hu => cl209 p3 hu
    let p5 := of_not_ne (fun hu => cl78 hu a4 p4)
    let p6 := fun hu => cl312 p5 hu
    let p7 := fun hu => cl150 hu a0
    let p8 := fun hu => cl155 hu p3
    let p9 := of_not_ne (fun hu => cl2 p7 hu p8)
    let p10 := fun hu => cl160 p9 hu
    cl110 p6 p10 a3
  have cl382 : col 29 = 0 → col 20 ≠ 0 → col 4 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl228 hu a0
    let p1 := of_not_ne (fun hu => cl30 p0 hu a3)
    let p2 := fun hu => cl220 p1 hu
    let p3 := fun hu => cl339 hu a0
    let p4 := fun hu => cl376 hu
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    let p6 := fun hu => cl251 hu p5
    let p7 := of_not_ne (fun hu => cl42 hu p2 p6)
    let p8 := fun hu => cl252 p7 hu
    let p9 := fun hu => cl377 hu
    let p10 := of_not_ne (fun hu => cl102 p8 p9 hu)
    let p11 := fun hu => cl290 hu p10
    let p12 := fun hu => cl201 hu p7
    let p13 := fun hu => cl226 p1 hu
    let p14 := of_not_ne (fun hu => cl82 a1 p13 hu)
    let p15 := fun hu => cl317 p14 hu
    let p16 := fun hu => cl223 p1 hu
    let p17 := fun hu => cl381 hu p11 p12 p15 p16
    let p18 := of_not_ne (fun hu => cl18 p17 hu a2)
    let p19 := fun hu => cl193 p18 hu
    let p20 := of_not_ne (fun hu => cl58 hu p19 p11)
    let p21 := fun hu => cl291 p20 hu
    let p22 := fun hu => cl378 hu
    let p23 := fun hu => cl374 hu
    let p24 := fun hu => cl196 p18 hu
    let p25 := of_not_ne (fun hu => cl66 p23 p24 hu)
    let p26 := fun hu => cl302 p25 hu
    cl122 p21 p22 p26
  have cl383 : col 27 = 0 → col 1 ≠ 2 → col 3 ≠ 0 → col 33 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl348 hu a0
    let p1 := fun hu => cl171 hu a0
    let p2 := of_not_ne (fun hu => cl6 p1 hu a1)
    let p3 := fun hu => cl163 p2 hu
    let p4 := of_not_ne (fun hu => cl14 a2 p3 hu)
    let p5 := fun hu => cl191 p4 hu
    let p6 := of_not_ne (fun hu => cl106 p0 hu p5)
    let p7 := fun hu => cl319 hu p6
    let p8 := fun hu => cl326 hu a4
    let p9 := of_not_ne (fun hu => cl86 hu p7 p8)
    let p10 := fun hu => cl166 p2 hu
    let p11 := fun hu => cl305 hu a3
    let p12 := of_not_ne (fun hu => cl70 hu p10 p11)
    let p13 := fun hu => cl276 hu p12
    let p14 := fun hu => cl287 hu a4
    let p15 := of_not_ne (fun hu => cl54 p13 hu p14)
    let p16 := fun hu => cl283 p15 hu
    let p17 := fun hu => cl353 hu a3
    let p18 := of_not_ne (fun hu => cl114 hu p16 p17)
    cl321 p9 p18
  have cl384 : col 27 = 1 → col 1 ≠ 2 → col 23 ≠ 0 → col 28 ≠ 2 → col 17 ≠ 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl172 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu p0 a1)
    let p2 := fun hu => cl165 p1 hu
    let p3 := of_not_ne (fun hu => cl70 p2 hu a4)
    let p4 := fun hu => cl277 hu p3
    let p5 := fun hu => cl287 hu a5
    let p6 := of_not_ne (fun hu => cl54 hu p4 p5)
    let p7 := fun hu => cl282 p6 hu
    let p8 := of_not_ne (fun hu => cl114 p7 hu a3)
    let p9 := fun hu => cl322 hu p8
    let p10 := fun hu => cl326 hu a5
    let p11 := of_not_ne (fun hu => cl86 hu p9 p10)
    let p12 := fun hu => cl318 p11 hu
    let p13 := fun hu => cl349 hu a0
    let p14 := fun hu => cl337 hu p8
    let p15 := of_not_ne (fun hu => cl94 a2 p14 hu)
    let p16 := fun hu => cl335 p15 hu
    cl106 p12 p13 p16
  have cl385 : col 27 = 2 → col 20 ≠ 0 → col 28 ≠ 2 → col 17 ≠ 2 → col 4 ≠ 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl317 hu a0
    let p1 := of_not_ne (fun hu => cl82 a1 hu p0)
    let p2 := fun hu => cl226 hu p1
    let p3 := fun hu => cl233 hu a5
    let p4 := of_not_ne (fun hu => cl30 hu p2 p3)
    let p5 := fun hu => cl222 p4 hu
    let p6 := fun hu => cl314 hu a0
    let p7 := of_not_ne (fun hu => cl78 p5 hu p6)
    let p8 := fun hu => cl310 p7 hu
    let p9 := fun hu => cl326 hu a5
    let p10 := of_not_ne (fun hu => cl86 hu p8 p9)
    let p11 := fun hu => cl321 p10 hu
    let p12 := of_not_ne (fun hu => cl114 p11 hu a2)
    let p13 := fun hu => cl283 hu p12
    let p14 := fun hu => cl287 hu a5
    let p15 := of_not_ne (fun hu => cl54 hu p13 p14)
    let p16 := fun hu => cl276 p15 hu
    let p17 := of_not_ne (fun hu => cl70 p16 hu a3)
    let p18 := fun hu => cl157 hu p17
    let p19 := fun hu => cl161 hu a0
    let p20 := of_not_ne (fun hu => cl2 hu p18 p19)
    let p21 := fun hu => cl150 p20 hu
    let p22 := of_not_ne (fun hu => cl18 p21 hu a4)
    let p23 := fun hu => cl193 p22 hu
    let p24 := fun hu => cl153 p20 hu
    let p25 := fun hu => cl208 hu p7
    let p26 := of_not_ne (fun hu => cl22 p24 p25 hu)
    let p27 := fun hu => cl206 p26 hu
    let p28 := of_not_ne (fun hu => cl58 hu p23 p27)
    let p29 := fun hu => cl291 p28 hu
    let p30 := fun hu => cl378 hu
    let p31 := fun hu => cl374 hu
    let p32 := fun hu => cl196 p22 hu
    let p33 := of_not_ne (fun hu => cl66 p31 p32 hu)
    let p34 := fun hu => cl302 p33 hu
    cl122 p29 p30 p34
  have cl386 : col 28 = 1 → col 27 = 0 → col 23 ≠ 0 → col 17 ≠ 2 → col 9 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl171 hu a1
    let p1 := fun hu => cl283 hu a0
    let p2 := of_not_ne (fun hu => cl54 hu p1 a5)
    let p3 := fun hu => cl276 p2 hu
    let p4 := of_not_ne (fun hu => cl70 p3 hu a3)
    let p5 := fun hu => cl166 hu p4
    let p6 := of_not_ne (fun hu => cl6 p0 p5 hu)
    let p7 := fun hu => cl337 hu a0
    let p8 := of_not_ne (fun hu => cl94 a2 p7 hu)
    let p9 := fun hu => cl248 hu p8
    let p10 := of_not_ne (fun hu => cl38 hu a4 p9)
    let p11 := fun hu => cl183 hu p10
    let p12 := fun hu => cl348 hu a1
    let p13 := fun hu => cl335 p8 hu
    let p14 := of_not_ne (fun hu => cl106 p12 hu p13)
    let p15 := fun hu => cl190 hu p14
    let p16 := of_not_ne (fun hu => cl14 p11 p15 hu)
    cl164 p6 p16
  have cl387 : col 18 = 0 → col 29 ≠ 0 → col 12 ≠ 2 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl379 hu
    let p1 := fun hu => cl375 hu
    let p2 := fun hu => cl306 a0 hu
    let p3 := of_not_ne (fun hu => cl130 p2 hu a3)
    let p4 := fun hu => cl355 hu p3
    let p5 := of_not_ne (fun hu => cl118 a1 p4 hu)
    let p6 := fun hu => cl239 hu p5
    let p7 := of_not_ne (fun hu => cl34 hu p1 p6)
    let p8 := fun hu => cl234 p7 hu
    let p9 := fun hu => cl331 hu p3
    let p10 := of_not_ne (fun hu => cl90 p8 p9 hu)
    let p11 := fun hu => cl329 p10 hu
    let p12 := of_not_ne (fun hu => cl126 hu p0 p11)
    let p13 := fun hu => cl270 hu p12
    let p14 := fun hu => cl294 hu a0
    let p15 := fun hu => cl299 hu p10
    let p16 := of_not_ne (fun hu => cl62 p14 hu p15)
    let p17 := fun hu => cl268 hu p16
    cl50 p13 p17 a2
  have cl388 : col 22 = 0 → col 29 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl330 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a2)
    let p2 := fun hu => cl355 hu p1
    let p3 := fun hu => cl234 hu a0
    let p4 := fun hu => cl375 hu
    let p5 := of_not_ne (fun hu => cl34 p3 p4 hu)
    let p6 := fun hu => cl239 p5 hu
    cl118 a1 p2 p6
  have cl389 : col 18 = 2 → col 15 ≠ 1 → col 27 ≠ 2 → col 23 ≠ 0 → col 33 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl170 hu a0
    let p1 := fun hu => cl353 hu a4
    let p2 := fun hu => cl305 hu a4
    let p3 := fun hu => cl384 hu p0 a3 p1 p2 a5
    let p4 := of_not_ne (fun hu => cl110 hu p3 a2)
    let p5 := fun hu => cl296 hu a0
    let p6 := of_not_ne (fun hu => cl62 hu a1 p5)
    let p7 := fun hu => cl186 hu p6
    cl383 p4 p0 p7 a4 a5
  have cl390 : col 28 = 1 → col 27 ≠ 2 → col 23 ≠ 0 → col 17 ≠ 2 → col 9 ≠ 1 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl322 hu a0
    let p1 := fun hu => cl326 hu a5
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl318 p2 hu
    let p4 := fun hu => cl287 hu a5
    let p5 := fun hu => cl386 a0 hu a2 a3 a4 p4
    let p6 := of_not_ne (fun hu => cl110 p5 hu a1)
    let p7 := fun hu => cl349 hu p6
    let p8 := fun hu => cl337 hu a0
    let p9 := of_not_ne (fun hu => cl94 a2 p8 hu)
    let p10 := fun hu => cl335 p9 hu
    cl106 p3 p7 p10
  have cl391 : col 33 = 2 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl218 hu a1
    let p2 := of_not_ne (fun hu => cl26 p0 hu p1)
    let p3 := fun hu => cl214 p2 hu
    let p4 := fun hu => cl266 hu a0
    let p5 := of_not_ne (fun hu => cl46 hu p3 p4)
    let p6 := fun hu => cl258 p5 hu
    let p7 := fun hu => cl200 hu a0
    let p8 := fun hu => cl233 hu a2
    let p9 := fun hu => cl382 hu p6 p7 p8
    let p10 := fun hu => cl275 hu a1
    let p11 := fun hu => cl365 hu a2
    let p12 := fun hu => cl387 hu p9 p10 p11
    let p13 := fun hu => cl353 hu a0
    let p14 := fun hu => cl305 hu a0
    let p15 := fun hu => cl385 hu p6 p13 p14 p7 a2
    let p16 := fun hu => cl261 p5 hu
    let p17 := fun hu => cl211 p2 hu
    let p18 := fun hu => cl390 hu p15 p16 p14 p17 a2
    let p19 := of_not_ne (fun hu => cl114 hu p18 p13)
    let p20 := fun hu => cl282 hu p19
    let p21 := fun hu => cl287 hu a2
    let p22 := of_not_ne (fun hu => cl54 p20 hu p21)
    let p23 := fun hu => cl280 p22 hu
    let p24 := of_not_ne (fun hu => cl74 p12 p23 hu)
    let p25 := of_not_ne (fun hu => cl389 p24 hu p15 p16 a0 a2)
    let p26 := fun hu => cl268 hu p25
    let p27 := of_not_ne (fun hu => cl50 hu p26 p10)
    let p28 := fun hu => cl270 p27 hu
    let p29 := fun hu => cl379 hu
    let p30 := fun hu => cl388 hu p9 p11
    let p31 := fun hu => cl298 p25 hu
    let p32 := of_not_ne (fun hu => cl90 p30 p31 hu)
    let p33 := fun hu => cl329 p32 hu
    cl126 p28 p29 p33
  have cl392 : col 15 = 1 → col 22 ≠ 0 → col 12 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl268 hu a0
    let p1 := of_not_ne (fun hu => cl50 hu p0 a2)
    let p2 := fun hu => cl270 p1 hu
    let p3 := fun hu => cl379 hu
    let p4 := fun hu => cl298 a0 hu
    let p5 := of_not_ne (fun hu => cl90 a1 p4 hu)
    let p6 := fun hu => cl329 p5 hu
    cl126 p2 p3 p6
  have cl393 : col 11 = 0 → col 17 ≠ 2 → col 27 ≠ 2 → col 29 ≠ 0 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl264 a0 hu
    let p1 := fun hu => cl391 hu a4 a5
    let p2 := of_not_ne (fun hu => cl134 p0 hu p1)
    let p3 := fun hu => cl304 hu p2
    let p4 := of_not_ne (fun hu => cl70 hu p3 a1)
    let p5 := fun hu => cl165 hu p4
    let p6 := fun hu => cl275 hu a4
    let p7 := fun hu => cl365 hu a5
    let p8 := fun hu => cl387 hu a3 p6 p7
    let p9 := fun hu => cl276 hu p4
    let p10 := fun hu => cl287 hu a5
    let p11 := of_not_ne (fun hu => cl54 p9 hu p10)
    let p12 := fun hu => cl280 p11 hu
    let p13 := of_not_ne (fun hu => cl74 p8 p12 hu)
    let p14 := fun hu => cl170 hu p13
    let p15 := of_not_ne (fun hu => cl6 p5 hu p14)
    let p16 := fun hu => cl172 p15 hu
    let p17 := of_not_ne (fun hu => cl110 hu p16 a2)
    let p18 := fun hu => cl348 hu p17
    let p19 := fun hu => cl388 hu a3 p7
    let p20 := fun hu => cl392 hu p19 p6
    let p21 := fun hu => cl296 hu p13
    let p22 := of_not_ne (fun hu => cl62 hu p20 p21)
    let p23 := fun hu => cl186 hu p22
    let p24 := fun hu => cl163 p15 hu
    let p25 := of_not_ne (fun hu => cl14 p23 p24 hu)
    let p26 := fun hu => cl191 p25 hu
    let p27 := of_not_ne (fun hu => cl106 p18 hu p26)
    let p28 := fun hu => cl319 hu p27
    let p29 := fun hu => cl326 hu a5
    let p30 := of_not_ne (fun hu => cl86 hu p28 p29)
    let p31 := fun hu => cl321 p30 hu
    let p32 := fun hu => cl352 hu p2
    let p33 := fun hu => cl261 a0 hu
    let p34 := fun hu => cl334 hu p27
    let p35 := of_not_ne (fun hu => cl94 p33 p34 hu)
    let p36 := fun hu => cl338 p35 hu
    cl114 p31 p32 p36
  have cl394 : col 17 ≠ 2 → col 27 ≠ 2 → col 20 ≠ 0 → col 4 ≠ 2 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl218 hu a4
    let p2 := of_not_ne (fun hu => cl26 p0 hu p1)
    let p3 := fun hu => cl211 p2 hu
    let p4 := fun hu => cl233 hu a5
    let p5 := fun hu => cl382 hu a2 a3 p4
    let p6 := fun hu => cl365 hu a5
    let p7 := fun hu => cl388 hu p5 p6
    let p8 := fun hu => cl275 hu a4
    let p9 := fun hu => cl392 hu p7 p8
    let p10 := fun hu => cl387 hu p5 p8 p6
    let p11 := fun hu => cl374 hu
    let p12 := fun hu => cl393 hu a0 a1 p5 a4 a5
    let p13 := fun hu => cl214 p2 hu
    let p14 := of_not_ne (fun hu => cl46 p12 p13 hu)
    let p15 := fun hu => cl257 p14 hu
    let p16 := of_not_ne (fun hu => cl66 p11 hu p15)
    let p17 := fun hu => cl196 hu p16
    let p18 := of_not_ne (fun hu => cl18 hu p17 a3)
    let p19 := fun hu => cl198 p18 hu
    let p20 := fun hu => cl391 hu a4 a5
    let p21 := of_not_ne (fun hu => cl134 p19 hu p20)
    let p22 := fun hu => cl304 hu p21
    let p23 := of_not_ne (fun hu => cl70 hu p22 a0)
    let p24 := fun hu => cl276 hu p23
    let p25 := fun hu => cl287 hu a5
    let p26 := of_not_ne (fun hu => cl54 p24 hu p25)
    let p27 := fun hu => cl280 p26 hu
    let p28 := of_not_ne (fun hu => cl74 p10 p27 hu)
    let p29 := fun hu => cl296 hu p28
    let p30 := of_not_ne (fun hu => cl62 hu p9 p29)
    let p31 := fun hu => cl186 hu p30
    let p32 := fun hu => cl260 p14 hu
    let p33 := of_not_ne (fun hu => cl82 a2 hu p32)
    let p34 := fun hu => cl316 p33 hu
    let p35 := of_not_ne (fun hu => cl110 hu p34 a1)
    let p36 := fun hu => cl171 hu p35
    let p37 := fun hu => cl170 hu p28
    let p38 := of_not_ne (fun hu => cl6 p36 hu p37)
    let p39 := fun hu => cl163 p38 hu
    let p40 := of_not_ne (fun hu => cl14 p31 p39 hu)
    let p41 := fun hu => cl185 p40 hu
    let p42 := of_not_ne (fun hu => cl38 hu p3 p41)
    let p43 := fun hu => cl246 p42 hu
    let p44 := fun hu => cl348 hu p35
    let p45 := fun hu => cl191 p40 hu
    let p46 := of_not_ne (fun hu => cl106 p44 hu p45)
    let p47 := fun hu => cl334 hu p46
    let p48 := fun hu => cl263 p14 hu
    cl94 p43 p47 p48
  have cl395 : col 11 = 2 → col 3 ≠ 0 → col 1 ≠ 2 → col 27 ≠ 2 → col 20 ≠ 0 → col 9 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl260 a0 hu
    let p1 := of_not_ne (fun hu => cl82 a4 hu p0)
    let p2 := fun hu => cl316 p1 hu
    let p3 := of_not_ne (fun hu => cl110 hu p2 a3)
    let p4 := fun hu => cl171 hu p3
    let p5 := of_not_ne (fun hu => cl6 p4 hu a2)
    let p6 := fun hu => cl163 p5 hu
    let p7 := of_not_ne (fun hu => cl14 a1 p6 hu)
    let p8 := fun hu => cl185 p7 hu
    let p9 := of_not_ne (fun hu => cl38 hu a5 p8)
    let p10 := fun hu => cl246 p9 hu
    let p11 := fun hu => cl348 hu p3
    let p12 := fun hu => cl191 p7 hu
    let p13 := of_not_ne (fun hu => cl106 p11 hu p12)
    let p14 := fun hu => cl334 hu p13
    let p15 := fun hu => cl263 a0 hu
    cl94 p10 p14 p15
  have cl396 : col 3 ≠ 0 → col 1 ≠ 2 → col 0 ≠ 2 → col 27 ≠ 2 → col 20 ≠ 0 → col 4 ≠ 2 → col 33 ≠ 2 → col 11 ≠ 1 → col 9 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl395 hu a0 a1 a3 a4 a8
    let p1 := of_not_ne (fun hu => cl46 hu a7 p0)
    let p2 := fun hu => cl264 p1 hu
    let p3 := of_not_ne (fun hu => cl134 p2 hu a6)
    let p4 := fun hu => cl199 hu p3
    let p5 := of_not_ne (fun hu => cl18 hu p4 a5)
    let p6 := fun hu => cl150 hu p5
    let p7 := of_not_ne (fun hu => cl2 p6 hu a2)
    let p8 := fun hu => cl160 p7 hu
    let p9 := of_not_ne (fun hu => cl110 hu p8 a3)
    let p10 := fun hu => cl348 hu p9
    let p11 := fun hu => cl171 hu p9
    let p12 := of_not_ne (fun hu => cl6 p11 hu a1)
    let p13 := fun hu => cl163 p12 hu
    let p14 := of_not_ne (fun hu => cl14 a0 p13 hu)
    let p15 := fun hu => cl191 p14 hu
    let p16 := of_not_ne (fun hu => cl106 p10 hu p15)
    let p17 := fun hu => cl319 hu p16
    let p18 := of_not_ne (fun hu => cl86 hu p17 a9)
    let p19 := fun hu => cl321 p18 hu
    let p20 := fun hu => cl352 hu p3
    let p21 := fun hu => cl261 p1 hu
    let p22 := fun hu => cl334 hu p16
    let p23 := of_not_ne (fun hu => cl94 p21 p22 hu)
    let p24 := fun hu => cl338 p23 hu
    cl114 p19 p20 p24
  have cl397 : col 27 ≠ 2 → col 20 ≠ 0 → col 4 ≠ 2 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl233 hu a4
    let p1 := fun hu => cl382 hu a1 a2 p0
    let p2 := fun hu => cl275 hu a3
    let p3 := fun hu => cl365 hu a4
    let p4 := fun hu => cl387 hu p1 p2 p3
    let p5 := of_not_ne (fun hu => cl394 hu a0 a1 a2 a3 a4)
    let p6 := fun hu => cl167 hu p5
    let p7 := fun hu => cl158 hu p5
    let p8 := fun hu => cl391 hu a3 a4
    let p9 := fun hu => cl373 hu
    let p10 := fun hu => cl218 hu a3
    let p11 := of_not_ne (fun hu => cl26 p9 hu p10)
    let p12 := fun hu => cl214 p11 hu
    let p13 := fun hu => cl211 p11 hu
    let p14 := fun hu => cl326 hu a4
    let p15 := of_not_ne (fun hu => cl396 hu p6 p7 a0 a1 a2 p8 p12 p13 p14)
    let p16 := fun hu => cl162 hu p15
    let p17 := of_not_ne (fun hu => cl6 p16 hu p6)
    let p18 := fun hu => cl169 p17 hu
    let p19 := fun hu => cl186 p15 hu
    let p20 := fun hu => cl388 hu p1 p3
    let p21 := fun hu => cl392 hu p20 p2
    let p22 := of_not_ne (fun hu => cl62 p19 p21 hu)
    let p23 := fun hu => cl296 p22 hu
    cl74 p4 p18 p23
  have cl398 : col 15 = 2 → col 3 ≠ 1 → col 1 ≠ 2 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl188 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu a1 p0)
    let p2 := fun hu => cl162 hu p1
    let p3 := fun hu => cl296 a0 hu
    let p4 := of_not_ne (fun hu => cl74 a3 hu p3)
    let p5 := fun hu => cl169 hu p4
    cl6 p2 p5 a2
  have cl399 : col 20 ≠ 0 → col 4 ≠ 2 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl218 hu a2
    let p2 := of_not_ne (fun hu => cl26 p0 hu p1)
    let p3 := fun hu => cl214 p2 hu
    let p4 := fun hu => cl211 p2 hu
    let p5 := fun hu => cl233 hu a3
    let p6 := fun hu => cl382 hu a0 a1 p5
    let p7 := fun hu => cl365 hu a3
    let p8 := fun hu => cl388 hu p6 p7
    let p9 := fun hu => cl275 hu a2
    let p10 := fun hu => cl392 hu p8 p9
    let p11 := of_not_ne (fun hu => cl397 hu a0 a1 a2 a3)
    let p12 := fun hu => cl317 hu p11
    let p13 := of_not_ne (fun hu => cl82 a0 hu p12)
    let p14 := fun hu => cl226 hu p13
    let p15 := of_not_ne (fun hu => cl30 hu p14 p5)
    let p16 := fun hu => cl222 p15 hu
    let p17 := fun hu => cl314 hu p11
    let p18 := of_not_ne (fun hu => cl78 p16 hu p17)
    let p19 := fun hu => cl310 p18 hu
    let p20 := fun hu => cl326 hu a3
    let p21 := of_not_ne (fun hu => cl86 hu p19 p20)
    let p22 := fun hu => cl318 p21 hu
    let p23 := fun hu => cl350 hu p11
    let p24 := of_not_ne (fun hu => cl106 p22 hu p23)
    let p25 := fun hu => cl190 hu p24
    let p26 := fun hu => cl173 hu p11
    let p27 := fun hu => cl387 hu p6 p9 p7
    let p28 := fun hu => cl398 hu p25 p26 p27
    let p29 := of_not_ne (fun hu => cl62 hu p10 p28)
    let p30 := fun hu => cl186 hu p29
    let p31 := of_not_ne (fun hu => cl14 p30 p25 hu)
    let p32 := fun hu => cl185 p31 hu
    let p33 := of_not_ne (fun hu => cl38 hu p4 p32)
    let p34 := fun hu => cl246 p33 hu
    let p35 := fun hu => cl334 hu p24
    let p36 := of_not_ne (fun hu => cl94 p34 p35 hu)
    let p37 := fun hu => cl263 hu p36
    let p38 := of_not_ne (fun hu => cl46 hu p3 p37)
    let p39 := fun hu => cl264 p38 hu
    let p40 := fun hu => cl321 p21 hu
    let p41 := fun hu => cl338 p36 hu
    let p42 := of_not_ne (fun hu => cl114 p40 hu p41)
    let p43 := fun hu => cl352 p42 hu
    let p44 := fun hu => cl391 hu a2 a3
    cl134 p39 p43 p44
  have cl400 : col 29 = 0 → col 22 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl354 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a2)
    let p2 := fun hu => cl331 hu p1
    let p3 := fun hu => cl237 hu a0
    let p4 := fun hu => cl375 hu
    let p5 := of_not_ne (fun hu => cl34 p3 p4 hu)
    let p6 := fun hu => cl236 p5 hu
    cl90 a1 p2 p6
  have cl401 : col 27 = 2 → col 5 ≠ 2 → col 0 ≠ 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl314 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu a3 p0)
    let p2 := fun hu => cl207 hu p1
    let p3 := fun hu => cl161 hu a0
    let p4 := of_not_ne (fun hu => cl2 a2 hu p3)
    let p5 := fun hu => cl154 p4 hu
    cl22 p2 p5 a1
  have cl402 : col 15 = 0 → col 17 ≠ 1 → col 0 ≠ 0 → col 29 ≠ 1 → col 19 ≠ 1 → col 10 ≠ 1 → col 27 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl294 a0 hu
    let p1 := fun hu => cl376 hu
    let p2 := fun hu => cl297 a0 hu
    let p3 := fun hu => cl365 hu a7
    let p4 := fun hu => cl400 hu p2 p3
    let p5 := of_not_ne (fun hu => cl118 p4 a3 hu)
    let p6 := fun hu => cl341 hu p5
    let p7 := of_not_ne (fun hu => cl98 hu p1 p6)
    let p8 := fun hu => cl249 hu p7
    let p9 := of_not_ne (fun hu => cl42 p8 a5 hu)
    let p10 := fun hu => cl203 hu p9
    let p11 := fun hu => cl401 hu p10 a2 a4
    let p12 := of_not_ne (fun hu => cl110 a6 hu p11)
    let p13 := fun hu => cl160 hu p12
    let p14 := of_not_ne (fun hu => cl2 a2 p13 hu)
    let p15 := fun hu => cl158 p14 hu
    let p16 := of_not_ne (fun hu => cl70 hu a1 p15)
    let p17 := fun hu => cl276 hu p16
    let p18 := fun hu => cl287 hu a7
    let p19 := of_not_ne (fun hu => cl54 p17 hu p18)
    let p20 := fun hu => cl280 p19 hu
    let p21 := fun hu => cl165 hu p16
    let p22 := fun hu => cl172 hu p12
    let p23 := of_not_ne (fun hu => cl6 p21 p22 hu)
    let p24 := fun hu => cl170 p23 hu
    cl74 p0 p20 p24
  have cl403 : col 27 ≠ 2 → col 17 ≠ 1 → col 4 = 0 → col 19 ≠ 1 → col 10 ≠ 1 → col 27 ≠ 0 → col 12 ≠ 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl150 hu a2
    let p1 := of_not_ne (fun hu => cl110 a5 hu a0)
    let p2 := fun hu => cl160 hu p1
    let p3 := of_not_ne (fun hu => cl2 p0 p2 hu)
    let p4 := fun hu => cl158 p3 hu
    let p5 := of_not_ne (fun hu => cl70 hu a1 p4)
    let p6 := fun hu => cl276 hu p5
    let p7 := fun hu => cl287 hu a7
    let p8 := of_not_ne (fun hu => cl54 p6 hu p7)
    let p9 := fun hu => cl280 p8 hu
    let p10 := fun hu => cl165 hu p5
    let p11 := fun hu => cl172 hu p1
    let p12 := of_not_ne (fun hu => cl6 p10 p11 hu)
    let p13 := fun hu => cl170 p12 hu
    let p14 := of_not_ne (fun hu => cl74 hu p9 p13)
    let p15 := fun hu => cl365 hu a7
    let p16 := of_not_ne (fun hu => cl387 p14 hu a6 p15)
    let p17 := fun hu => cl339 hu p16
    let p18 := fun hu => cl376 hu
    let p19 := of_not_ne (fun hu => cl98 p17 p18 hu)
    let p20 := fun hu => cl251 hu p19
    let p21 := of_not_ne (fun hu => cl42 hu a4 p20)
    let p22 := fun hu => cl201 hu p21
    let p23 := of_not_ne (fun hu => cl381 a2 hu p22 a0 a3)
    let p24 := fun hu => cl252 p21 hu
    let p25 := fun hu => cl377 hu
    let p26 := of_not_ne (fun hu => cl102 p24 p25 hu)
    cl290 p23 p26
  have cl404 : col 3 = 2 → col 15 ≠ 0 → col 34 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl218 hu a2
    let p2 := of_not_ne (fun hu => cl26 p0 hu p1)
    let p3 := fun hu => cl211 p2 hu
    let p4 := fun hu => cl185 a0 hu
    let p5 := of_not_ne (fun hu => cl38 hu p3 p4)
    let p6 := fun hu => cl188 a0 hu
    let p7 := of_not_ne (fun hu => cl62 a1 hu p6)
    let p8 := fun hu => cl268 hu p7
    let p9 := fun hu => cl275 hu a2
    let p10 := of_not_ne (fun hu => cl50 hu p8 p9)
    cl243 p5 p10
  have cl405 : col 4 ≠ 2 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl399 hu a0 a1 a2)
    let p1 := fun hu => cl225 hu p0
    let p2 := fun hu => cl233 hu a2
    let p3 := of_not_ne (fun hu => cl30 p1 hu p2)
    let p4 := fun hu => cl223 p3 hu
    let p5 := fun hu => cl374 hu
    let p6 := fun hu => cl258 hu p0
    let p7 := fun hu => cl373 hu
    let p8 := fun hu => cl218 hu a1
    let p9 := of_not_ne (fun hu => cl26 p7 hu p8)
    let p10 := fun hu => cl214 p9 hu
    let p11 := of_not_ne (fun hu => cl46 p6 p10 hu)
    let p12 := fun hu => cl257 p11 hu
    let p13 := of_not_ne (fun hu => cl66 p5 hu p12)
    let p14 := fun hu => cl196 hu p13
    let p15 := of_not_ne (fun hu => cl18 hu p14 a0)
    let p16 := fun hu => cl198 p15 hu
    let p17 := fun hu => cl391 hu a1 a2
    let p18 := of_not_ne (fun hu => cl134 p16 hu p17)
    let p19 := fun hu => cl304 hu p18
    let p20 := fun hu => cl220 p3 hu
    let p21 := fun hu => cl315 p0 hu
    let p22 := fun hu => cl275 hu a1
    let p23 := of_not_ne (fun hu => cl403 hu p19 p15 p4 p20 p21 p22 a2)
    let p24 := fun hu => cl314 hu p23
    let p25 := of_not_ne (fun hu => cl78 hu p4 p24)
    let p26 := fun hu => cl309 p25 hu
    let p27 := fun hu => cl326 hu a2
    let p28 := of_not_ne (fun hu => cl86 p26 hu p27)
    let p29 := fun hu => cl319 p28 hu
    let p30 := fun hu => cl350 hu p23
    let p31 := of_not_ne (fun hu => cl106 hu p29 p30)
    let p32 := fun hu => cl189 hu p31
    let p33 := fun hu => cl150 hu p15
    let p34 := fun hu => cl229 p3 hu
    let p35 := fun hu => cl402 hu p19 p33 p34 p4 p20 p21 a2
    let p36 := fun hu => cl404 hu p35 a1
    let p37 := of_not_ne (fun hu => cl14 p32 hu p36)
    let p38 := fun hu => cl163 hu p37
    let p39 := fun hu => cl173 hu p23
    let p40 := of_not_ne (fun hu => cl6 hu p38 p39)
    let p41 := fun hu => cl168 p40 hu
    let p42 := of_not_ne (fun hu => cl401 p23 hu p33 p4)
    let p43 := fun hu => cl203 p42 hu
    let p44 := of_not_ne (fun hu => cl42 hu p20 p43)
    let p45 := fun hu => cl249 p44 hu
    let p46 := fun hu => cl376 hu
    let p47 := of_not_ne (fun hu => cl98 p45 p46 hu)
    let p48 := fun hu => cl341 p47 hu
    let p49 := of_not_ne (fun hu => cl118 hu p34 p48)
    let p50 := fun hu => cl354 p49 hu
    let p51 := fun hu => cl365 hu a2
    let p52 := of_not_ne (fun hu => cl130 p50 hu p51)
    let p53 := fun hu => cl307 hu p52
    let p54 := fun hu => cl187 p37 hu
    let p55 := of_not_ne (fun hu => cl62 p35 p54 hu)
    let p56 := fun hu => cl296 p55 hu
    cl74 p41 p53 p56
  have cl406 : col 27 ≠ 0 → col 0 ≠ 0 → col 19 ≠ 1 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl405 hu a3 a4)
    let p1 := fun hu => cl152 hu p0
    let p2 := of_not_ne (fun hu => cl2 a1 hu p1)
    let p3 := fun hu => cl160 p2 hu
    let p4 := of_not_ne (fun hu => cl110 a0 p3 hu)
    let p5 := fun hu => cl314 hu p4
    let p6 := of_not_ne (fun hu => cl78 hu a2 p5)
    let p7 := fun hu => cl309 p6 hu
    let p8 := fun hu => cl326 hu a4
    let p9 := of_not_ne (fun hu => cl86 p7 hu p8)
    let p10 := fun hu => cl319 p9 hu
    let p11 := fun hu => cl350 hu p4
    let p12 := of_not_ne (fun hu => cl106 hu p10 p11)
    let p13 := fun hu => cl189 hu p12
    let p14 := fun hu => cl157 p2 hu
    let p15 := fun hu => cl222 hu p6
    let p16 := fun hu => cl233 hu a4
    let p17 := of_not_ne (fun hu => cl30 p15 hu p16)
    let p18 := fun hu => cl229 p17 hu
    let p19 := fun hu => cl220 p17 hu
    let p20 := fun hu => cl402 hu p14 a1 p18 a2 p19 a0 a4
    let p21 := fun hu => cl404 hu p20 a3
    let p22 := of_not_ne (fun hu => cl14 p13 hu p21)
    let p23 := fun hu => cl163 hu p22
    let p24 := fun hu => cl173 hu p4
    let p25 := of_not_ne (fun hu => cl6 hu p23 p24)
    let p26 := fun hu => cl168 p25 hu
    let p27 := fun hu => cl187 p22 hu
    let p28 := of_not_ne (fun hu => cl62 p20 p27 hu)
    let p29 := fun hu => cl296 p28 hu
    let p30 := of_not_ne (fun hu => cl74 p26 hu p29)
    let p31 := of_not_ne (fun hu => cl401 p4 hu a1 a2)
    let p32 := fun hu => cl203 p31 hu
    let p33 := of_not_ne (fun hu => cl42 hu p19 p32)
    let p34 := fun hu => cl249 p33 hu
    let p35 := fun hu => cl376 hu
    let p36 := of_not_ne (fun hu => cl98 p34 p35 hu)
    let p37 := fun hu => cl341 p36 hu
    let p38 := of_not_ne (fun hu => cl118 hu p18 p37)
    let p39 := fun hu => cl354 p38 hu
    let p40 := fun hu => cl365 hu a4
    let p41 := of_not_ne (fun hu => cl130 p39 hu p40)
    cl307 p30 p41
  have cl407 : col 18 = 1 → col 1 ≠ 0 → col 17 ≠ 1 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl280 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a3)
    let p2 := fun hu => cl276 p1 hu
    let p3 := fun hu => cl169 hu a0
    let p4 := of_not_ne (fun hu => cl6 a1 p3 hu)
    let p5 := fun hu => cl167 p4 hu
    cl70 p2 a2 p5
  have cl408 : col 29 ≠ 0 → col 18 ≠ 1 → col 26 ≠ 0 → col 20 ≠ 0 → col 1 ≠ 0 → col 27 ≠ 2 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl365 hu a7
    let p1 := fun hu => cl388 hu a0 p0
    let p2 := fun hu => cl275 hu a6
    let p3 := fun hu => cl392 hu p1 p2
    let p4 := fun hu => cl387 hu a0 p2 p0
    let p5 := of_not_ne (fun hu => cl74 p4 a1 hu)
    let p6 := fun hu => cl296 hu p5
    let p7 := of_not_ne (fun hu => cl62 hu p3 p6)
    let p8 := fun hu => cl186 hu p7
    let p9 := fun hu => cl170 hu p5
    let p10 := of_not_ne (fun hu => cl6 a4 hu p9)
    let p11 := fun hu => cl163 p10 hu
    let p12 := of_not_ne (fun hu => cl14 p8 p11 hu)
    let p13 := fun hu => cl191 p12 hu
    let p14 := of_not_ne (fun hu => cl106 a2 hu p13)
    let p15 := fun hu => cl319 hu p14
    let p16 := fun hu => cl326 hu a7
    let p17 := of_not_ne (fun hu => cl86 hu p15 p16)
    let p18 := fun hu => cl321 p17 hu
    let p19 := fun hu => cl373 hu
    let p20 := fun hu => cl218 hu a6
    let p21 := of_not_ne (fun hu => cl26 p19 hu p20)
    let p22 := fun hu => cl214 p21 hu
    let p23 := fun hu => cl211 p21 hu
    let p24 := fun hu => cl395 hu p8 p9 a5 a3 p23
    let p25 := of_not_ne (fun hu => cl46 hu p22 p24)
    let p26 := fun hu => cl264 p25 hu
    let p27 := fun hu => cl391 hu a6 a7
    let p28 := of_not_ne (fun hu => cl134 p26 hu p27)
    let p29 := fun hu => cl352 hu p28
    let p30 := fun hu => cl261 p25 hu
    let p31 := fun hu => cl334 hu p14
    let p32 := of_not_ne (fun hu => cl94 p30 p31 hu)
    let p33 := fun hu => cl338 p32 hu
    cl114 p18 p29 p33
  have cl409 : col 0 ≠ 0 → col 19 ≠ 1 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl405 hu a2 a3)
    let p1 := fun hu => cl152 hu p0
    let p2 := of_not_ne (fun hu => cl2 a0 hu p1)
    let p3 := fun hu => cl154 p2 hu
    let p4 := of_not_ne (fun hu => cl406 hu a0 a1 a2 a3)
    let p5 := fun hu => cl312 hu p4
    let p6 := of_not_ne (fun hu => cl78 p5 a1 hu)
    let p7 := fun hu => cl209 hu p6
    let p8 := of_not_ne (fun hu => cl22 hu p3 p7)
    let p9 := fun hu => cl201 p8 hu
    let p10 := fun hu => cl171 hu p4
    let p11 := fun hu => cl157 p2 hu
    let p12 := fun hu => cl287 hu a3
    let p13 := fun hu => cl407 hu p10 p11 p12
    let p14 := fun hu => cl348 hu p4
    let p15 := fun hu => cl315 hu p4
    let p16 := fun hu => cl112 p4 hu
    let p17 := of_not_ne (fun hu => cl408 hu p13 p14 p15 p10 p16 a2 a3)
    let p18 := fun hu => cl228 hu p17
    let p19 := fun hu => cl233 hu a3
    let p20 := of_not_ne (fun hu => cl30 p18 hu p19)
    let p21 := fun hu => cl220 p20 hu
    let p22 := fun hu => cl339 hu p17
    let p23 := fun hu => cl376 hu
    let p24 := of_not_ne (fun hu => cl98 p22 p23 hu)
    let p25 := fun hu => cl251 hu p24
    cl42 p9 p21 p25
  have cl410 : col 10 = 2 → col 5 ≠ 0 → col 14 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl377 hu
    let p1 := fun hu => cl254 a0 hu
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl288 hu p2
    let p4 := fun hu => cl203 hu a0
    let p5 := of_not_ne (fun hu => cl22 a1 hu p4)
    let p6 := fun hu => cl205 p5 hu
    cl58 p3 p6 a2
  have cl411 : col 1 = 1 → col 3 ≠ 2 → col 27 ≠ 0 → col 19 ≠ 1 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl172 a0 hu
    let p1 := of_not_ne (fun hu => cl110 a2 p0 hu)
    let p2 := fun hu => cl314 hu p1
    let p3 := of_not_ne (fun hu => cl78 hu a3 p2)
    let p4 := fun hu => cl309 p3 hu
    let p5 := fun hu => cl163 a0 hu
    let p6 := of_not_ne (fun hu => cl14 hu p5 a1)
    let p7 := fun hu => cl189 p6 hu
    let p8 := fun hu => cl350 hu p1
    let p9 := of_not_ne (fun hu => cl106 p7 hu p8)
    let p10 := fun hu => cl319 hu p9
    cl86 p4 p10 a4
  have cl412 : col 29 = 0 → col 1 ≠ 2 → col 19 ≠ 1 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl365 hu a4
    let p1 := of_not_ne (fun hu => cl400 a0 hu p0)
    let p2 := fun hu => cl297 hu p1
    let p3 := fun hu => cl404 hu p2 a3
    let p4 := of_not_ne (fun hu => cl409 hu a2 a3 a4)
    let p5 := fun hu => cl159 p4 hu
    let p6 := fun hu => cl326 hu a4
    let p7 := fun hu => cl411 hu p3 p5 a2 p6
    let p8 := of_not_ne (fun hu => cl6 hu p7 a1)
    let p9 := fun hu => cl162 p8 hu
    let p10 := of_not_ne (fun hu => cl14 p9 hu p3)
    let p11 := fun hu => cl187 p10 hu
    let p12 := fun hu => cl168 p8 hu
    let p13 := fun hu => cl354 a0 hu
    let p14 := of_not_ne (fun hu => cl130 p13 hu p0)
    let p15 := fun hu => cl307 hu p14
    let p16 := of_not_ne (fun hu => cl74 p12 p15 hu)
    let p17 := fun hu => cl296 hu p16
    cl62 p2 p11 p17
  have cl413 : col 10 = 1 → col 5 ≠ 0 → col 19 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl220 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu p0 a3)
    let p2 := fun hu => cl222 p1 hu
    let p3 := fun hu => cl202 hu a0
    let p4 := of_not_ne (fun hu => cl22 a1 p3 hu)
    let p5 := fun hu => cl209 p4 hu
    cl78 p2 a2 p5
  have cl414 : col 19 ≠ 1 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl409 hu a0 a1 a2)
    let p1 := fun hu => cl153 p0 hu
    let p2 := fun hu => cl233 hu a2
    let p3 := fun hu => cl413 hu p1 a0 p2
    let p4 := of_not_ne (fun hu => cl405 hu a1 a2)
    let p5 := fun hu => cl194 p4 hu
    let p6 := fun hu => cl410 hu p1 p5
    let p7 := of_not_ne (fun hu => cl42 hu p3 p6)
    let p8 := fun hu => cl219 hu p7
    let p9 := of_not_ne (fun hu => cl30 p8 hu p2)
    let p10 := fun hu => cl229 p9 hu
    let p11 := fun hu => cl249 p7 hu
    let p12 := fun hu => cl376 hu
    let p13 := of_not_ne (fun hu => cl98 p11 p12 hu)
    let p14 := fun hu => cl341 p13 hu
    let p15 := of_not_ne (fun hu => cl118 hu p10 p14)
    let p16 := fun hu => cl354 p15 hu
    let p17 := fun hu => cl365 hu a2
    let p18 := of_not_ne (fun hu => cl130 p16 hu p17)
    let p19 := fun hu => cl307 hu p18
    let p20 := of_not_ne (fun hu => cl412 p15 hu a0 a1 a2)
    let p21 := fun hu => cl170 p20 hu
    let p22 := of_not_ne (fun hu => cl74 hu p19 p21)
    let p23 := fun hu => cl279 hu p22
    let p24 := fun hu => cl156 p0 hu
    let p25 := fun hu => cl167 p20 hu
    let p26 := of_not_ne (fun hu => cl70 p24 hu p25)
    let p27 := fun hu => cl277 hu p26
    let p28 := fun hu => cl287 hu a2
    cl54 p23 p27 p28
  have cl415 : col 23 = 2 → col 28 ≠ 0 → col 33 ≠ 2 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl263 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu a3 p0)
    let p2 := fun hu => cl264 p1 hu
    let p3 := fun hu => cl338 a0 hu
    let p4 := of_not_ne (fun hu => cl114 a1 hu p3)
    let p5 := fun hu => cl352 p4 hu
    cl134 p2 p5 a2
  have cl416 : col 27 ≠ 2 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl414 hu a1 a2)
    let p1 := fun hu => cl223 hu p0
    let p2 := fun hu => cl233 hu a2
    let p3 := of_not_ne (fun hu => cl30 hu p1 p2)
    let p4 := fun hu => cl228 p3 hu
    let p5 := fun hu => cl310 p0 hu
    let p6 := fun hu => cl326 hu a2
    let p7 := of_not_ne (fun hu => cl86 hu p5 p6)
    let p8 := fun hu => cl318 p7 hu
    let p9 := fun hu => cl225 p3 hu
    let p10 := fun hu => cl313 p0 hu
    let p11 := of_not_ne (fun hu => cl110 hu p10 a0)
    let p12 := fun hu => cl171 hu p11
    let p13 := of_not_ne (fun hu => cl408 p4 hu p8 p9 p12 a0 a1 a2)
    let p14 := fun hu => cl159 hu p11
    let p15 := of_not_ne (fun hu => cl405 hu a1 a2)
    let p16 := fun hu => cl152 hu p15
    let p17 := of_not_ne (fun hu => cl2 p14 hu p16)
    let p18 := fun hu => cl157 p17 hu
    let p19 := fun hu => cl287 hu a2
    cl407 p13 p12 p18 p19
  have cl417 : col 34 = 2 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl414 hu a0 a1)
    let p1 := fun hu => cl223 hu p0
    let p2 := fun hu => cl233 hu a1
    let p3 := of_not_ne (fun hu => cl30 hu p1 p2)
    let p4 := fun hu => cl228 p3 hu
    let p5 := fun hu => cl365 hu a1
    let p6 := fun hu => cl388 hu p4 p5
    let p7 := fun hu => cl275 hu a0
    let p8 := fun hu => cl392 hu p6 p7
    let p9 := fun hu => cl310 p0 hu
    let p10 := fun hu => cl326 hu a1
    let p11 := of_not_ne (fun hu => cl86 hu p9 p10)
    let p12 := fun hu => cl318 p11 hu
    let p13 := of_not_ne (fun hu => cl416 hu a0 a1)
    let p14 := fun hu => cl350 hu p13
    let p15 := of_not_ne (fun hu => cl106 p12 hu p14)
    let p16 := fun hu => cl190 hu p15
    let p17 := fun hu => cl173 hu p13
    let p18 := fun hu => cl387 hu p4 p7 p5
    let p19 := fun hu => cl398 hu p16 p17 p18
    let p20 := of_not_ne (fun hu => cl62 hu p8 p19)
    let p21 := fun hu => cl186 hu p20
    let p22 := of_not_ne (fun hu => cl14 p21 p16 hu)
    let p23 := fun hu => cl334 hu p15
    let p24 := fun hu => cl321 p11 hu
    let p25 := fun hu => cl391 hu a0 a1
    let p26 := fun hu => cl373 hu
    let p27 := fun hu => cl218 hu a0
    let p28 := of_not_ne (fun hu => cl26 p26 hu p27)
    let p29 := fun hu => cl214 p28 hu
    let p30 := fun hu => cl415 hu p24 p25 p29
    let p31 := of_not_ne (fun hu => cl94 hu p23 p30)
    let p32 := fun hu => cl246 hu p31
    let p33 := fun hu => cl211 p28 hu
    let p34 := of_not_ne (fun hu => cl38 p32 p33 hu)
    cl185 p22 p34
  have cl418 : col 9 = 2 → col 3 ≠ 1 → col 1 ≠ 2 → col 29 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl185 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu a1 p0)
    let p2 := fun hu => cl388 hu a3 a4
    let p3 := fun hu => cl245 a0 hu
    let p4 := fun hu => cl392 hu p2 p3
    let p5 := fun hu => cl387 hu a3 p3 a4
    let p6 := fun hu => cl398 hu a1 a2 p5
    let p7 := of_not_ne (fun hu => cl62 hu p4 p6)
    cl186 p1 p7
  have cl419 : col 23 = 2 → col 21 = 0 → col 27 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl309 hu a1
    let p1 := fun hu => cl314 hu a2
    let p2 := of_not_ne (fun hu => cl78 p0 hu p1)
    let p3 := fun hu => cl223 hu p2
    let p4 := fun hu => cl233 hu a3
    let p5 := of_not_ne (fun hu => cl30 hu p3 p4)
    let p6 := fun hu => cl225 p5 hu
    let p7 := fun hu => cl338 a0 hu
    let p8 := fun hu => cl321 a1 hu
    let p9 := fun hu => cl317 hu a2
    let p10 := of_not_ne (fun hu => cl82 p6 hu p9)
    let p11 := fun hu => cl259 hu p10
    let p12 := of_not_ne (fun hu => cl415 a0 p8 hu p11)
    let p13 := fun hu => cl305 hu p12
    let p14 := fun hu => cl200 hu p12
    cl385 a2 p6 p7 p13 p14 a3
  have cl420 : col 26 = 1 → col 27 = 2 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl334 hu a0
    let p1 := fun hu => cl319 hu a0
    let p2 := fun hu => cl326 hu a3
    let p3 := of_not_ne (fun hu => cl86 hu p1 p2)
    let p4 := fun hu => cl419 hu p3 a1 a3
    let p5 := of_not_ne (fun hu => cl94 hu p0 p4)
    let p6 := fun hu => cl261 hu p5
    let p7 := fun hu => cl309 hu p3
    let p8 := fun hu => cl314 hu a1
    let p9 := of_not_ne (fun hu => cl78 p7 hu p8)
    let p10 := fun hu => cl223 hu p9
    let p11 := fun hu => cl233 hu a3
    let p12 := of_not_ne (fun hu => cl30 hu p10 p11)
    let p13 := fun hu => cl225 p12 hu
    let p14 := fun hu => cl317 hu a1
    let p15 := of_not_ne (fun hu => cl82 p13 hu p14)
    let p16 := fun hu => cl259 hu p15
    let p17 := fun hu => cl373 hu
    let p18 := fun hu => cl246 hu p5
    let p19 := fun hu => cl190 hu a0
    let p20 := fun hu => cl173 hu a1
    let p21 := fun hu => cl365 hu a3
    let p22 := fun hu => cl418 hu p19 p20 a2 p21
    let p23 := of_not_ne (fun hu => cl38 p18 hu p22)
    let p24 := fun hu => cl211 hu p23
    let p25 := of_not_ne (fun hu => cl26 p17 p24 hu)
    let p26 := fun hu => cl215 p25 hu
    cl46 p6 p16 p26
  have cl421 : col 27 = 2 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl376 hu
    let p1 := fun hu => cl420 hu a0 a1 a2
    let p2 := fun hu => cl350 hu a0
    let p3 := of_not_ne (fun hu => cl106 hu p1 p2)
    let p4 := fun hu => cl318 hu p3
    let p5 := fun hu => cl326 hu a2
    let p6 := of_not_ne (fun hu => cl86 p4 hu p5)
    let p7 := fun hu => cl310 hu p6
    let p8 := fun hu => cl314 hu a0
    let p9 := of_not_ne (fun hu => cl78 hu p7 p8)
    let p10 := fun hu => cl222 hu p9
    let p11 := fun hu => cl233 hu a2
    let p12 := of_not_ne (fun hu => cl30 p10 hu p11)
    let p13 := fun hu => cl229 p12 hu
    let p14 := of_not_ne (fun hu => cl118 a1 p13 hu)
    let p15 := fun hu => cl341 hu p14
    let p16 := of_not_ne (fun hu => cl98 hu p0 p15)
    let p17 := fun hu => cl249 hu p16
    let p18 := fun hu => cl207 hu p9
    let p19 := fun hu => cl413 hu p18 p7 p11
    let p20 := of_not_ne (fun hu => cl42 p17 p19 hu)
    let p21 := fun hu => cl203 hu p20
    let p22 := of_not_ne (fun hu => cl401 a0 p21 hu p7)
    let p23 := fun hu => cl156 p22 hu
    let p24 := fun hu => cl322 p6 hu
    let p25 := fun hu => cl333 hu p3
    let p26 := fun hu => cl226 p12 hu
    let p27 := fun hu => cl317 hu a0
    let p28 := of_not_ne (fun hu => cl82 hu p26 p27)
    let p29 := fun hu => cl258 hu p28
    let p30 := fun hu => cl374 hu
    let p31 := fun hu => cl150 p22 hu
    let p32 := of_not_ne (fun hu => cl410 p20 p18 hu)
    let p33 := fun hu => cl194 hu p32
    let p34 := of_not_ne (fun hu => cl18 p31 hu p33)
    let p35 := fun hu => cl196 p34 hu
    let p36 := of_not_ne (fun hu => cl66 p30 p35 hu)
    let p37 := fun hu => cl257 hu p36
    let p38 := of_not_ne (fun hu => cl46 p29 hu p37)
    let p39 := fun hu => cl262 p38 hu
    let p40 := of_not_ne (fun hu => cl94 p25 p39 hu)
    let p41 := fun hu => cl338 p40 hu
    let p42 := of_not_ne (fun hu => cl114 hu p24 p41)
    let p43 := fun hu => cl282 hu p42
    let p44 := fun hu => cl287 hu a2
    let p45 := of_not_ne (fun hu => cl54 p43 hu p44)
    let p46 := fun hu => cl277 p45 hu
    let p47 := fun hu => cl351 p42 hu
    let p48 := fun hu => cl199 p34 hu
    let p49 := of_not_ne (fun hu => cl134 p47 p48 hu)
    let p50 := fun hu => cl305 hu p49
    cl70 p23 p46 p50
  have cl422 : col 23 ≠ 0 → col 11 = 1 → col 21 = 1 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl322 a2 hu
    let p1 := fun hu => cl262 a1 hu
    let p2 := of_not_ne (fun hu => cl94 a0 p1 hu)
    let p3 := fun hu => cl338 p2 hu
    let p4 := of_not_ne (fun hu => cl114 hu p0 p3)
    let p5 := fun hu => cl282 hu p4
    let p6 := fun hu => cl287 hu a4
    let p7 := of_not_ne (fun hu => cl54 p5 hu p6)
    let p8 := fun hu => cl280 p7 hu
    let p9 := fun hu => cl319 a2 hu
    let p10 := fun hu => cl335 p2 hu
    let p11 := of_not_ne (fun hu => cl106 hu p9 p10)
    let p12 := fun hu => cl348 p11 hu
    let p13 := fun hu => cl421 hu a3 a4
    let p14 := of_not_ne (fun hu => cl110 p12 hu p13)
    let p15 := fun hu => cl351 p4 hu
    let p16 := fun hu => cl265 a1 hu
    let p17 := of_not_ne (fun hu => cl134 p15 p16 hu)
    let p18 := fun hu => cl305 hu p17
    let p19 := of_not_ne (fun hu => cl384 p14 hu a0 p3 p18 a4)
    let p20 := fun hu => cl170 p19 hu
    let p21 := of_not_ne (fun hu => cl74 hu p8 p20)
    let p22 := fun hu => cl365 hu a4
    let p23 := of_not_ne (fun hu => cl387 p21 a3 hu p22)
    let p24 := fun hu => cl294 hu p21
    let p25 := fun hu => cl189 hu p11
    let p26 := fun hu => cl164 p19 hu
    let p27 := of_not_ne (fun hu => cl14 p25 hu p26)
    let p28 := fun hu => cl187 p27 hu
    let p29 := of_not_ne (fun hu => cl62 p24 p28 hu)
    cl269 p23 p29
  have cl423 : col 17 = 1 → col 18 ≠ 1 → col 1 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl277 hu a0
    let p1 := of_not_ne (fun hu => cl54 hu p0 a3)
    let p2 := fun hu => cl279 p1 hu
    let p3 := fun hu => cl166 hu a0
    let p4 := of_not_ne (fun hu => cl6 a2 p3 hu)
    let p5 := fun hu => cl170 p4 hu
    cl74 p2 a1 p5
  have cl424 : col 11 = 1 → col 21 = 1 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl422 hu a0 a1 a2 a3)
    let p1 := fun hu => cl246 hu p0
    let p2 := fun hu => cl373 hu
    let p3 := fun hu => cl214 hu a0
    let p4 := of_not_ne (fun hu => cl26 p2 p3 hu)
    let p5 := fun hu => cl212 p4 hu
    let p6 := of_not_ne (fun hu => cl38 p1 hu p5)
    let p7 := fun hu => cl184 hu p6
    let p8 := fun hu => cl333 p0 hu
    let p9 := fun hu => cl319 a1 hu
    let p10 := of_not_ne (fun hu => cl106 p8 p9 hu)
    let p11 := fun hu => cl191 hu p10
    let p12 := of_not_ne (fun hu => cl14 hu p7 p11)
    let p13 := fun hu => cl162 hu p12
    let p14 := fun hu => cl265 a0 hu
    let p15 := fun hu => cl336 p0 hu
    let p16 := fun hu => cl322 a1 hu
    let p17 := of_not_ne (fun hu => cl114 p15 p16 hu)
    let p18 := fun hu => cl353 p17 hu
    let p19 := of_not_ne (fun hu => cl134 hu p14 p18)
    let p20 := fun hu => cl303 hu p19
    let p21 := fun hu => cl186 p12 hu
    let p22 := fun hu => cl380 hu
    let p23 := fun hu => cl417 hu a3
    let p24 := of_not_ne (fun hu => cl138 hu p22 p23)
    let p25 := fun hu => cl273 hu p24
    let p26 := fun hu => cl244 p6 hu
    let p27 := of_not_ne (fun hu => cl50 p25 p26 hu)
    let p28 := fun hu => cl269 p27 hu
    let p29 := of_not_ne (fun hu => cl62 p21 hu p28)
    let p30 := fun hu => cl295 p29 hu
    let p31 := fun hu => cl287 hu a3
    let p32 := fun hu => cl423 hu p30 p13 p31
    let p33 := of_not_ne (fun hu => cl70 p20 p32 hu)
    let p34 := fun hu => cl167 hu p33
    let p35 := of_not_ne (fun hu => cl6 p13 hu p34)
    let p36 := fun hu => cl198 hu p19
    let p37 := fun hu => cl374 hu
    let p38 := fun hu => cl256 a0 hu
    let p39 := of_not_ne (fun hu => cl66 p37 p38 hu)
    let p40 := fun hu => cl197 hu p39
    let p41 := of_not_ne (fun hu => cl18 p36 hu p40)
    let p42 := fun hu => cl151 hu p41
    let p43 := fun hu => cl158 hu p33
    let p44 := of_not_ne (fun hu => cl2 hu p42 p43)
    let p45 := fun hu => cl159 p44 hu
    let p46 := fun hu => cl310 hu a1
    let p47 := fun hu => cl89 a1 hu
    cl411 p35 p11 p45 p46 p47
  have cl425 : col 3 = 0 → col 1 ≠ 2 → col 11 ≠ 1 → col 26 ≠ 1 → col 29 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl183 a0 hu
    let p1 := fun hu => cl15 a0 hu
    let p2 := fun hu => cl418 hu p1 a1 a4 a5
    let p3 := of_not_ne (fun hu => cl38 p0 hu p2)
    let p4 := fun hu => cl247 p3 hu
    let p5 := fun hu => cl189 a0 hu
    let p6 := of_not_ne (fun hu => cl106 p5 a3 hu)
    let p7 := fun hu => cl335 hu p6
    let p8 := of_not_ne (fun hu => cl94 hu p4 p7)
    let p9 := fun hu => cl261 hu p8
    let p10 := fun hu => cl373 hu
    let p11 := fun hu => cl211 hu p3
    let p12 := of_not_ne (fun hu => cl26 p10 p11 hu)
    let p13 := fun hu => cl215 p12 hu
    cl46 p9 a2 p13
  have cl427 : col 11 = 2 → col 10 ≠ 1 → col 5 ≠ 0 → col 4 ≠ 0 → col 9 ≠ 1 → col 3 ≠ 0 → col 1 ≠ 2 → col 27 ≠ 2 → col 29 ≠ 0 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl374 hu
    let p1 := fun hu => cl257 a0 hu
    let p2 := of_not_ne (fun hu => cl66 p0 hu p1)
    let p3 := fun hu => cl196 hu p2
    let p4 := of_not_ne (fun hu => cl18 a3 p3 hu)
    let p5 := fun hu => cl194 p4 hu
    let p6 := fun hu => cl410 hu a2 p5
    let p7 := of_not_ne (fun hu => cl42 hu a1 p6)
    let p8 := fun hu => cl249 p7 hu
    let p9 := fun hu => cl376 hu
    let p10 := of_not_ne (fun hu => cl395 a0 a5 a6 a7 hu a4)
    let p11 := fun hu => cl225 hu p10
    let p12 := of_not_ne (fun hu => cl30 p11 hu a9)
    let p13 := fun hu => cl229 p12 hu
    let p14 := of_not_ne (fun hu => cl118 a8 p13 hu)
    let p15 := fun hu => cl341 hu p14
    cl98 p8 p9 p15
  have cl428 : col 10 = 0 → col 29 ≠ 0 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl219 hu a0
    let p1 := of_not_ne (fun hu => cl30 p0 hu a2)
    let p2 := fun hu => cl229 p1 hu
    let p3 := fun hu => cl249 a0 hu
    let p4 := fun hu => cl376 hu
    let p5 := of_not_ne (fun hu => cl98 p3 p4 hu)
    let p6 := fun hu => cl341 p5 hu
    cl118 a1 p2 p6
  have cl429 : col 27 = 0 → col 3 ≠ 0 → col 1 ≠ 2 → col 26 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl171 hu a0
    let p1 := of_not_ne (fun hu => cl6 p0 hu a2)
    let p2 := fun hu => cl163 p1 hu
    let p3 := fun hu => cl348 hu a0
    let p4 := of_not_ne (fun hu => cl106 p3 a3 hu)
    let p5 := fun hu => cl191 hu p4
    cl14 a1 p2 p5
  have cl430 : col 10 ≠ 1 → col 9 ≠ 1 → col 5 ≠ 0 → col 4 ≠ 0 → col 3 ≠ 0 → col 33 ≠ 2 → col 1 ≠ 2 → col 0 ≠ 2 → col 11 ≠ 1 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl421 hu a9 a10
    let p1 := fun hu => cl233 hu a10
    let p2 := fun hu => cl427 hu a0 a2 a3 a1 a4 a6 p0 a9 p1
    let p3 := of_not_ne (fun hu => cl46 hu a8 p2)
    let p4 := fun hu => cl258 p3 hu
    let p5 := fun hu => cl326 hu a10
    let p6 := of_not_ne (fun hu => cl396 a4 a6 a7 p0 p4 hu a5 a8 a1 p5)
    let p7 := fun hu => cl428 hu a9 p1
    let p8 := of_not_ne (fun hu => cl42 p7 a0 hu)
    let p9 := of_not_ne (fun hu => cl410 p8 a2 hu)
    cl194 p6 p9
  have cl431 : col 17 = 2 → col 21 = 1 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl424 hu a1 a2 a3
    let p1 := fun hu => cl373 hu
    let p2 := fun hu => cl167 hu a0
    let p3 := fun hu => cl319 a1 hu
    let p4 := fun hu => cl365 hu a3
    let p5 := fun hu => cl425 hu p2 p0 p3 a2 p4
    let p6 := fun hu => cl429 hu p5 p2 p3
    let p7 := fun hu => cl421 hu a2 a3
    let p8 := of_not_ne (fun hu => cl110 p6 hu p7)
    let p9 := fun hu => cl160 hu p8
    let p10 := fun hu => cl158 hu a0
    let p11 := of_not_ne (fun hu => cl2 hu p9 p10)
    let p12 := fun hu => cl153 p11 hu
    let p13 := fun hu => cl310 hu a1
    let p14 := fun hu => cl233 hu a3
    let p15 := fun hu => cl413 hu p12 p13 p14
    let p16 := fun hu => cl150 p11 hu
    let p17 := fun hu => cl305 a0 hu
    let p18 := of_not_ne (fun hu => cl430 p15 hu p12 p16 p5 p17 p2 p10 p0 a2 a3)
    let p19 := fun hu => cl211 hu p18
    let p20 := of_not_ne (fun hu => cl26 p1 p19 hu)
    let p21 := fun hu => cl215 p20 hu
    let p22 := of_not_ne (fun hu => cl46 hu p0 p21)
    let p23 := fun hu => cl264 p22 hu
    let p24 := fun hu => cl428 hu a2 p14
    let p25 := of_not_ne (fun hu => cl42 p24 p15 hu)
    let p26 := of_not_ne (fun hu => cl410 p25 p12 hu)
    let p27 := fun hu => cl194 hu p26
    let p28 := of_not_ne (fun hu => cl18 p16 hu p27)
    let p29 := fun hu => cl199 p28 hu
    cl134 p23 p29 p17
  have cl432 : col 1 ≠ 2 → col 21 = 1 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl424 hu a1 a2 a3
    let p1 := fun hu => cl319 a1 hu
    let p2 := fun hu => cl365 hu a3
    let p3 := fun hu => cl425 hu a0 p0 p1 a2 p2
    let p4 := fun hu => cl429 hu p3 a0 p1
    let p5 := fun hu => cl421 hu a2 a3
    let p6 := of_not_ne (fun hu => cl110 p4 hu p5)
    let p7 := fun hu => cl160 hu p6
    let p8 := fun hu => cl172 hu p6
    let p9 := of_not_ne (fun hu => cl6 hu p8 a0)
    let p10 := fun hu => cl165 p9 hu
    let p11 := fun hu => cl431 hu a1 a2 a3
    let p12 := of_not_ne (fun hu => cl70 p10 hu p11)
    let p13 := fun hu => cl304 p12 hu
    let p14 := fun hu => cl277 hu p12
    let p15 := fun hu => cl287 hu a3
    let p16 := of_not_ne (fun hu => cl54 hu p14 p15)
    let p17 := fun hu => cl282 p16 hu
    let p18 := fun hu => cl322 a1 hu
    let p19 := of_not_ne (fun hu => cl114 p17 p18 hu)
    let p20 := fun hu => cl353 p19 hu
    let p21 := of_not_ne (fun hu => cl134 hu p13 p20)
    let p22 := fun hu => cl198 hu p21
    let p23 := fun hu => cl374 hu
    let p24 := fun hu => cl264 hu p21
    let p25 := of_not_ne (fun hu => cl46 p24 p0 hu)
    let p26 := fun hu => cl257 p25 hu
    let p27 := of_not_ne (fun hu => cl66 p23 hu p26)
    let p28 := fun hu => cl196 hu p27
    let p29 := of_not_ne (fun hu => cl18 p22 p28 hu)
    let p30 := fun hu => cl152 hu p29
    let p31 := of_not_ne (fun hu => cl2 hu p7 p30)
    let p32 := fun hu => cl316 hu p6
    let p33 := fun hu => cl260 p25 hu
    let p34 := of_not_ne (fun hu => cl82 hu p32 p33)
    let p35 := fun hu => cl225 hu p34
    let p36 := fun hu => cl233 hu a3
    let p37 := of_not_ne (fun hu => cl30 p35 hu p36)
    let p38 := fun hu => cl220 p37 hu
    let p39 := fun hu => cl373 hu
    let p40 := fun hu => cl215 hu p25
    let p41 := of_not_ne (fun hu => cl26 p39 hu p40)
    let p42 := fun hu => cl211 p41 hu
    let p43 := of_not_ne (fun hu => cl427 p25 p38 hu p22 p42 p3 a0 p5 a2 p36)
    cl153 p31 p43
  have cl433 : col 18 = 0 → col 15 ≠ 1 → col 29 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl387 a0 a2 hu a3)
    let p1 := fun hu => cl294 hu a0
    let p2 := of_not_ne (fun hu => cl62 p1 a1 hu)
    cl269 p0 p2
  have cl434 : col 18 = 1 → col 1 ≠ 0 → col 11 ≠ 1 → col 28 ≠ 1 → col 19 ≠ 1 → col 10 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl287 hu a6
    let p1 := of_not_ne (fun hu => cl407 a0 a1 hu p0)
    let p2 := fun hu => cl157 hu p1
    let p3 := fun hu => cl304 p1 hu
    let p4 := fun hu => cl280 hu a0
    let p5 := of_not_ne (fun hu => cl54 hu p4 p0)
    let p6 := fun hu => cl282 p5 hu
    let p7 := of_not_ne (fun hu => cl114 p6 a3 hu)
    let p8 := fun hu => cl353 p7 hu
    let p9 := of_not_ne (fun hu => cl134 hu p3 p8)
    let p10 := fun hu => cl198 hu p9
    let p11 := fun hu => cl374 hu
    let p12 := fun hu => cl264 hu p9
    let p13 := of_not_ne (fun hu => cl46 p12 a2 hu)
    let p14 := fun hu => cl257 p13 hu
    let p15 := of_not_ne (fun hu => cl66 p11 hu p14)
    let p16 := fun hu => cl196 hu p15
    let p17 := of_not_ne (fun hu => cl18 p10 p16 hu)
    let p18 := fun hu => cl152 hu p17
    let p19 := of_not_ne (fun hu => cl2 hu p2 p18)
    let p20 := fun hu => cl153 p19 hu
    let p21 := fun hu => cl233 hu a6
    let p22 := fun hu => cl413 hu p20 a4 p21
    let p23 := fun hu => cl194 p17 hu
    let p24 := fun hu => cl410 hu p20 p23
    cl42 a5 p22 p24
  have cl435 : col 21 = 1 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl432 hu a0 a1 a2)
    let p1 := fun hu => cl8 hu p0
    let p2 := fun hu => cl424 hu a0 a1 a2
    let p3 := fun hu => cl322 a0 hu
    let p4 := fun hu => cl310 hu a0
    let p5 := fun hu => cl233 hu a2
    let p6 := fun hu => cl428 hu a1 p5
    let p7 := fun hu => cl434 hu p1 p2 p3 p4 p6 a2
    let p8 := fun hu => cl170 p0 hu
    let p9 := of_not_ne (fun hu => cl74 hu p7 p8)
    let p10 := fun hu => cl365 hu a2
    let p11 := of_not_ne (fun hu => cl433 p9 hu a1 p10)
    let p12 := fun hu => cl187 hu p11
    let p13 := fun hu => cl164 p0 hu
    let p14 := of_not_ne (fun hu => cl14 hu p12 p13)
    let p15 := fun hu => cl183 p14 hu
    let p16 := of_not_ne (fun hu => cl387 p9 a1 hu p10)
    let p17 := fun hu => cl245 hu p16
    let p18 := of_not_ne (fun hu => cl38 p15 hu p17)
    let p19 := fun hu => cl247 p18 hu
    let p20 := fun hu => cl189 p14 hu
    let p21 := fun hu => cl319 a0 hu
    let p22 := of_not_ne (fun hu => cl106 p20 p21 hu)
    let p23 := fun hu => cl335 hu p22
    let p24 := of_not_ne (fun hu => cl94 hu p19 p23)
    let p25 := fun hu => cl261 hu p24
    let p26 := fun hu => cl373 hu
    let p27 := fun hu => cl211 hu p18
    let p28 := of_not_ne (fun hu => cl26 p26 p27 hu)
    let p29 := fun hu => cl215 p28 hu
    cl46 p25 p2 p29
  have cl436 : col 1 = 2 → col 33 ≠ 2 → col 23 ≠ 2 → col 3 ≠ 1 → col 9 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl164 a0 hu
    let p1 := of_not_ne (fun hu => cl14 hu a3 p0)
    let p2 := fun hu => cl183 p1 hu
    let p3 := of_not_ne (fun hu => cl38 p2 hu a4)
    let p4 := fun hu => cl247 p3 hu
    let p5 := of_not_ne (fun hu => cl94 hu p4 a2)
    let p6 := fun hu => cl261 hu p5
    let p7 := fun hu => cl167 a0 hu
    let p8 := of_not_ne (fun hu => cl70 hu a5 p7)
    let p9 := fun hu => cl303 p8 hu
    let p10 := of_not_ne (fun hu => cl134 p9 hu a1)
    let p11 := fun hu => cl265 hu p10
    let p12 := fun hu => cl373 hu
    let p13 := fun hu => cl211 hu p3
    let p14 := of_not_ne (fun hu => cl26 p12 p13 hu)
    let p15 := fun hu => cl215 p14 hu
    cl46 p6 p11 p15
  have cl437 : col 11 = 2 → col 20 ≠ 0 → col 1 ≠ 2 → col 9 ≠ 2 → col 27 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl215 hu a0
    let p2 := of_not_ne (fun hu => cl26 p0 hu p1)
    let p3 := fun hu => cl211 p2 hu
    let p4 := of_not_ne (fun hu => cl395 a0 hu a2 a4 a1 p3)
    let p5 := of_not_ne (fun hu => cl38 hu p3 a3)
    cl183 p4 p5
  have cl438 : col 11 ≠ 1 → col 11 ≠ 2 → col 27 = 0 → col 1 ≠ 2 → col 23 ≠ 2 → col 29 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl46 hu a0 a1)
    let p1 := fun hu => cl261 p0 hu
    let p2 := of_not_ne (fun hu => cl94 p1 hu a4)
    let p3 := fun hu => cl334 p2 hu
    let p4 := fun hu => cl425 hu a3 a0 p3 a5 a6
    cl429 a2 p4 a3 p3
  have cl439 : col 18 = 0 → col 18 ≠ 1 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl168 hu a0
    let p1 := fun hu => cl435 hu a2 a3
    let p2 := fun hu => cl326 hu a3
    let p3 := of_not_ne (fun hu => cl86 hu p1 p2)
    let p4 := fun hu => cl321 p3 hu
    let p5 := fun hu => cl279 hu a0
    let p6 := fun hu => cl287 hu a3
    let p7 := of_not_ne (fun hu => cl54 p5 hu p6)
    let p8 := fun hu => cl283 p7 hu
    let p9 := of_not_ne (fun hu => cl114 p4 p8 hu)
    let p10 := fun hu => cl353 p9 hu
    let p11 := fun hu => cl338 hu p9
    let p12 := fun hu => cl365 hu a3
    let p13 := of_not_ne (fun hu => cl433 a0 hu a2 p12)
    let p14 := fun hu => cl187 hu p13
    let p15 := of_not_ne (fun hu => cl387 a0 a2 hu p12)
    let p16 := fun hu => cl245 hu p15
    let p17 := fun hu => cl423 hu a1 p0 p6
    let p18 := fun hu => cl436 hu p10 p11 p14 p16 p17
    let p19 := of_not_ne (fun hu => cl6 p0 hu p18)
    let p20 := fun hu => cl172 p19 hu
    let p21 := fun hu => cl421 hu a2 a3
    let p22 := of_not_ne (fun hu => cl110 hu p20 p21)
    let p23 := fun hu => cl159 hu p22
    let p24 := fun hu => cl315 hu p22
    let p25 := fun hu => cl437 hu p24 p18 p16 p21
    let p26 := of_not_ne (fun hu => cl438 hu p25 p22 p18 p11 a2 p12)
    let p27 := fun hu => cl265 p26 hu
    let p28 := of_not_ne (fun hu => cl134 hu p27 p10)
    let p29 := fun hu => cl198 hu p28
    let p30 := fun hu => cl374 hu
    let p31 := fun hu => cl256 p26 hu
    let p32 := of_not_ne (fun hu => cl66 p30 p31 hu)
    let p33 := fun hu => cl197 hu p32
    let p34 := of_not_ne (fun hu => cl18 p29 hu p33)
    let p35 := fun hu => cl151 hu p34
    let p36 := fun hu => cl303 hu p28
    let p37 := of_not_ne (fun hu => cl70 p36 p17 hu)
    let p38 := fun hu => cl158 hu p37
    cl2 p23 p35 p38
  have cl440 : col 27 = 1 → col 3 ≠ 1 → col 1 ≠ 2 → col 26 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl172 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu p0 a2)
    let p2 := fun hu => cl162 p1 hu
    let p3 := fun hu => cl349 hu a0
    let p4 := of_not_ne (fun hu => cl106 a3 p3 hu)
    let p5 := fun hu => cl191 hu p4
    cl14 p2 a1 p5
  have cl441 : col 33 = 0 → col 17 ≠ 1 → col 0 ≠ 0 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl198 hu a0
    let p1 := of_not_ne (fun hu => cl18 p0 hu a3)
    let p2 := fun hu => cl151 hu p1
    let p3 := fun hu => cl303 hu a0
    let p4 := of_not_ne (fun hu => cl70 p3 a1 hu)
    let p5 := fun hu => cl158 hu p4
    cl2 a2 p2 p5
  have cl442 : col 27 = 0 → col 11 = 1 → col 18 ≠ 1 → col 28 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl171 hu a0
    let p1 := fun hu => cl423 hu a2 p0 a4
    let p2 := fun hu => cl159 hu a0
    let p3 := fun hu => cl374 hu
    let p4 := fun hu => cl256 a1 hu
    let p5 := of_not_ne (fun hu => cl66 p3 p4 hu)
    let p6 := fun hu => cl197 hu p5
    let p7 := fun hu => cl441 hu p1 p2 p6
    let p8 := fun hu => cl265 a1 hu
    let p9 := of_not_ne (fun hu => cl134 p7 p8 hu)
    let p10 := fun hu => cl305 hu p9
    let p11 := of_not_ne (fun hu => cl70 hu p1 p10)
    let p12 := fun hu => cl276 hu p11
    let p13 := fun hu => cl353 hu p9
    let p14 := of_not_ne (fun hu => cl114 a3 hu p13)
    let p15 := fun hu => cl283 hu p14
    cl54 p12 p15 a4
  have cl443 : col 11 = 1 → col 1 ≠ 2 → col 18 ≠ 1 → col 28 ≠ 0 → col 26 ≠ 0 → col 27 ≠ 2 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl442 hu a0 a2 a3 a6
    let p1 := of_not_ne (fun hu => cl110 p0 hu a5)
    let p2 := of_not_ne (fun hu => cl440 p1 hu a1 a4)
    let p3 := fun hu => cl184 p2 hu
    let p4 := fun hu => cl373 hu
    let p5 := fun hu => cl214 hu a0
    let p6 := of_not_ne (fun hu => cl26 p4 p5 hu)
    let p7 := fun hu => cl212 p6 hu
    let p8 := of_not_ne (fun hu => cl38 hu p3 p7)
    let p9 := fun hu => cl262 a0 hu
    let p10 := fun hu => cl349 hu p1
    let p11 := of_not_ne (fun hu => cl106 a4 p10 hu)
    let p12 := fun hu => cl335 hu p11
    let p13 := of_not_ne (fun hu => cl94 hu p9 p12)
    cl246 p8 p13
  have cl444 : col 0 ≠ 2 → col 33 ≠ 2 → col 27 = 1 → col 18 ≠ 1 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl160 hu a2
    let p1 := of_not_ne (fun hu => cl2 hu p0 a0)
    let p2 := fun hu => cl153 p1 hu
    let p3 := fun hu => cl313 hu a2
    let p4 := fun hu => cl233 hu a5
    let p5 := fun hu => cl413 hu p2 p3 p4
    let p6 := fun hu => cl439 hu a3 a4 a5
    let p7 := of_not_ne (fun hu => cl74 p6 a3 hu)
    let p8 := fun hu => cl170 hu p7
    let p9 := fun hu => cl435 hu a4 a5
    let p10 := fun hu => cl326 hu a5
    let p11 := of_not_ne (fun hu => cl86 hu p9 p10)
    let p12 := fun hu => cl318 p11 hu
    let p13 := of_not_ne (fun hu => cl440 a2 hu p8 p12)
    let p14 := fun hu => cl184 p13 hu
    let p15 := fun hu => cl150 p1 hu
    let p16 := fun hu => cl15 hu p13
    let p17 := fun hu => cl321 p11 hu
    let p18 := fun hu => cl113 a2 hu
    let p19 := fun hu => cl287 hu a5
    let p20 := fun hu => cl443 hu p8 a3 p17 p12 p18 p19
    cl430 p5 p14 p2 p15 p16 a1 p8 a0 p20 a4 a5
  have cl445 : col 33 ≠ 2 → col 27 = 1 → col 18 ≠ 1 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl374 hu
    let p1 := fun hu => cl172 hu a1
    let p2 := fun hu => cl439 hu a2 a3 a4
    let p3 := of_not_ne (fun hu => cl74 p2 a2 hu)
    let p4 := fun hu => cl170 hu p3
    let p5 := of_not_ne (fun hu => cl6 hu p1 p4)
    let p6 := fun hu => cl165 p5 hu
    let p7 := of_not_ne (fun hu => cl444 hu a0 a1 a2 a3 a4)
    let p8 := fun hu => cl158 p7 hu
    let p9 := of_not_ne (fun hu => cl70 p6 hu p8)
    let p10 := fun hu => cl304 p9 hu
    let p11 := of_not_ne (fun hu => cl134 hu p10 a0)
    let p12 := fun hu => cl198 hu p11
    let p13 := fun hu => cl152 p7 hu
    let p14 := of_not_ne (fun hu => cl18 p12 hu p13)
    let p15 := fun hu => cl196 p14 hu
    let p16 := fun hu => cl264 hu p11
    let p17 := fun hu => cl435 hu a3 a4
    let p18 := fun hu => cl326 hu a4
    let p19 := of_not_ne (fun hu => cl86 hu p17 p18)
    let p20 := fun hu => cl321 p19 hu
    let p21 := fun hu => cl318 p19 hu
    let p22 := fun hu => cl113 a1 hu
    let p23 := fun hu => cl287 hu a4
    let p24 := fun hu => cl443 hu p4 a2 p20 p21 p22 p23
    let p25 := of_not_ne (fun hu => cl46 p16 p24 hu)
    let p26 := fun hu => cl257 p25 hu
    cl66 p0 p15 p26
  have cl446 : col 27 = 1 → col 18 ≠ 1 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl439 hu a1 a2 a3
    let p1 := of_not_ne (fun hu => cl74 p0 a1 hu)
    let p2 := fun hu => cl170 hu p1
    let p3 := fun hu => cl435 hu a2 a3
    let p4 := fun hu => cl326 hu a3
    let p5 := of_not_ne (fun hu => cl86 hu p3 p4)
    let p6 := fun hu => cl321 p5 hu
    let p7 := fun hu => cl318 p5 hu
    let p8 := fun hu => cl113 a0 hu
    let p9 := fun hu => cl287 hu a3
    let p10 := fun hu => cl443 hu p2 a1 p6 p7 p8 p9
    let p11 := of_not_ne (fun hu => cl445 hu a0 a1 a2 a3)
    let p12 := fun hu => cl266 hu p11
    let p13 := of_not_ne (fun hu => cl46 hu p10 p12)
    let p14 := fun hu => cl353 hu p11
    let p15 := fun hu => cl305 hu p11
    let p16 := of_not_ne (fun hu => cl384 a0 p2 hu p14 p15 a3)
    cl261 p13 p16
  have cl447 : col 18 ≠ 1 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl435 hu a1 a2
    let p1 := fun hu => cl326 hu a2
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl321 p2 hu
    let p4 := fun hu => cl446 hu a0 a1 a2
    let p5 := fun hu => cl421 hu a1 a2
    let p6 := of_not_ne (fun hu => cl110 hu p4 p5)
    let p7 := fun hu => cl287 hu a2
    let p8 := fun hu => cl442 p6 hu a0 p3 p7
    let p9 := fun hu => cl315 hu p6
    let p10 := fun hu => cl439 hu a0 a1 a2
    let p11 := of_not_ne (fun hu => cl74 p10 a0 hu)
    let p12 := fun hu => cl170 hu p11
    let p13 := fun hu => cl171 hu p6
    let p14 := of_not_ne (fun hu => cl6 p13 hu p12)
    let p15 := fun hu => cl163 p14 hu
    let p16 := fun hu => cl365 hu a2
    let p17 := fun hu => cl418 hu p15 p12 a1 p16
    let p18 := fun hu => cl437 hu p9 p12 p17 p5
    let p19 := of_not_ne (fun hu => cl438 p8 p18 p6 p12 hu a1 p16)
    let p20 := fun hu => cl338 p19 hu
    let p21 := of_not_ne (fun hu => cl114 p3 hu p20)
    let p22 := fun hu => cl283 hu p21
    let p23 := of_not_ne (fun hu => cl54 hu p22 p7)
    let p24 := fun hu => cl423 hu a0 p13 p7
    let p25 := of_not_ne (fun hu => cl415 p19 p3 hu p8)
    let p26 := fun hu => cl305 hu p25
    let p27 := of_not_ne (fun hu => cl70 hu p24 p26)
    cl276 p23 p27
  have cl448 : col 9 = 1 → col 3 ≠ 2 → col 15 ≠ 1 → col 12 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl184 hu a0
    let p1 := of_not_ne (fun hu => cl14 hu p0 a1)
    let p2 := fun hu => cl186 p1 hu
    let p3 := fun hu => cl244 a0 hu
    let p4 := of_not_ne (fun hu => cl50 a3 p3 hu)
    let p5 := fun hu => cl269 p4 hu
    cl62 p2 a2 p5
  have cl449 : col 11 = 2 → col 4 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl266 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu a2 p0)
    let p2 := fun hu => cl198 hu p1
    let p3 := fun hu => cl374 hu
    let p4 := fun hu => cl257 a0 hu
    let p5 := of_not_ne (fun hu => cl66 p3 hu p4)
    let p6 := fun hu => cl196 hu p5
    cl18 p2 p6 a1
  have cl450 : col 11 = 0 → col 9 ≠ 1 → col 33 ≠ 1 → col 17 ≠ 2 → col 27 = 0 → col 28 ≠ 0 → col 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl261 a0 hu
    let p1 := fun hu => cl386 hu a4 p0 a3 a1 a6
    let p2 := of_not_ne (fun hu => cl114 a5 p1 hu)
    let p3 := fun hu => cl264 a0 hu
    let p4 := of_not_ne (fun hu => cl134 p3 a2 hu)
    cl353 p2 p4
  have cl451 : col 27 = 0 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl171 hu a0
    let p1 := of_not_ne (fun hu => cl447 hu a1 a2)
    let p2 := fun hu => cl169 hu p1
    let p3 := of_not_ne (fun hu => cl6 p0 p2 hu)
    let p4 := fun hu => cl164 p3 hu
    let p5 := fun hu => cl295 hu p1
    let p6 := fun hu => cl380 hu
    let p7 := fun hu => cl417 hu a2
    let p8 := of_not_ne (fun hu => cl138 hu p6 p7)
    let p9 := fun hu => cl273 hu p8
    let p10 := fun hu => cl448 hu p4 p5 p9
    let p11 := fun hu => cl373 hu
    let p12 := fun hu => cl287 hu a2
    let p13 := of_not_ne (fun hu => cl407 p1 p0 hu p12)
    let p14 := fun hu => cl304 p13 hu
    let p15 := fun hu => cl73 p13 hu
    let p16 := fun hu => cl435 hu a1 a2
    let p17 := fun hu => cl326 hu a2
    let p18 := of_not_ne (fun hu => cl86 hu p16 p17)
    let p19 := fun hu => cl321 p18 hu
    let p20 := fun hu => cl450 hu p10 p14 p15 a0 p19 p12
    let p21 := fun hu => cl159 hu a0
    let p22 := fun hu => cl157 hu p13
    let p23 := of_not_ne (fun hu => cl2 p21 p22 hu)
    let p24 := fun hu => cl152 p23 hu
    let p25 := fun hu => cl449 hu p24 p14
    let p26 := of_not_ne (fun hu => cl46 p20 hu p25)
    let p27 := fun hu => cl214 hu p26
    let p28 := of_not_ne (fun hu => cl26 p11 p27 hu)
    let p29 := fun hu => cl212 p28 hu
    let p30 := of_not_ne (fun hu => cl38 hu p10 p29)
    let p31 := fun hu => cl246 p30 hu
    let p32 := fun hu => cl262 p26 hu
    let p33 := of_not_ne (fun hu => cl94 p31 p32 hu)
    let p34 := fun hu => cl386 hu a0 p31 p15 p10 p12
    let p35 := of_not_ne (fun hu => cl114 p19 p34 hu)
    cl338 p33 p35
  have cl452 : col 11 = 1 → col 9 ≠ 1 → col 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl262 a0 hu
    let p1 := of_not_ne (fun hu => cl94 hu p0 a2)
    let p2 := fun hu => cl246 hu p1
    let p3 := fun hu => cl373 hu
    let p4 := fun hu => cl214 hu a0
    let p5 := of_not_ne (fun hu => cl26 p3 p4 hu)
    let p6 := fun hu => cl212 p5 hu
    cl38 p2 a1 p6
  have cl453 : col 4 = 2 → col 10 = 2 → col 0 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl152 hu a0
    let p1 := of_not_ne (fun hu => cl2 hu a2 p0)
    let p2 := fun hu => cl194 a0 hu
    let p3 := of_not_ne (fun hu => cl410 a1 hu p2)
    cl153 p1 p3
  have cl454 : col 23 = 0 → col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl421 hu a1 a2
    let p1 := fun hu => cl374 hu
    let p2 := fun hu => cl261 hu a0
    let p3 := fun hu => cl333 a0 hu
    let p4 := fun hu => cl451 hu a1 a2
    let p5 := of_not_ne (fun hu => cl110 p4 hu p0)
    let p6 := fun hu => cl349 hu p5
    let p7 := of_not_ne (fun hu => cl106 p3 p6 hu)
    let p8 := fun hu => cl191 hu p7
    let p9 := of_not_ne (fun hu => cl447 hu a1 a2)
    let p10 := fun hu => cl295 hu p9
    let p11 := fun hu => cl380 hu
    let p12 := fun hu => cl417 hu a2
    let p13 := of_not_ne (fun hu => cl138 hu p11 p12)
    let p14 := fun hu => cl273 hu p13
    let p15 := fun hu => cl448 hu p8 p10 p14
    let p16 := fun hu => cl96 a0 hu
    let p17 := fun hu => cl452 hu p15 p16
    let p18 := of_not_ne (fun hu => cl46 p2 p17 hu)
    let p19 := fun hu => cl257 p18 hu
    let p20 := of_not_ne (fun hu => cl66 p1 hu p19)
    let p21 := fun hu => cl196 hu p20
    let p22 := fun hu => cl233 hu a2
    let p23 := fun hu => cl428 hu a1 p22
    let p24 := fun hu => cl316 hu p5
    let p25 := fun hu => cl260 p18 hu
    let p26 := of_not_ne (fun hu => cl82 hu p24 p25)
    let p27 := fun hu => cl225 hu p26
    let p28 := of_not_ne (fun hu => cl30 p27 hu p22)
    let p29 := fun hu => cl220 p28 hu
    let p30 := of_not_ne (fun hu => cl42 p23 p29 hu)
    let p31 := fun hu => cl160 hu p5
    let p32 := fun hu => cl453 hu p30 p31
    let p33 := of_not_ne (fun hu => cl18 hu p21 p32)
    let p34 := fun hu => cl313 hu p5
    let p35 := fun hu => cl246 hu a0
    let p36 := of_not_ne (fun hu => cl38 p35 p15 hu)
    let p37 := fun hu => cl245 p36 hu
    let p38 := of_not_ne (fun hu => cl403 p0 hu p33 p34 p29 p4 p37 a2)
    let p39 := of_not_ne (fun hu => cl449 p18 p32 hu)
    cl304 p38 p39
  have cl455 : col 11 = 2 → col 3 ≠ 0 → col 1 ≠ 2 → col 9 ≠ 1 → col 0 ≠ 1 → col 17 ≠ 0 → col 10 ≠ 0 → col 27 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl395 a0 a1 a2 a7 hu a3)
    let p1 := fun hu => cl225 hu p0
    let p2 := of_not_ne (fun hu => cl30 p1 hu a8)
    let p3 := fun hu => cl220 p2 hu
    let p4 := of_not_ne (fun hu => cl42 a6 p3 hu)
    let p5 := fun hu => cl453 hu p4 a4
    let p6 := of_not_ne (fun hu => cl449 a0 p5 hu)
    let p7 := fun hu => cl304 hu p6
    let p8 := fun hu => cl374 hu
    let p9 := fun hu => cl257 a0 hu
    let p10 := of_not_ne (fun hu => cl66 p8 hu p9)
    let p11 := fun hu => cl196 hu p10
    let p12 := of_not_ne (fun hu => cl18 hu p11 p5)
    let p13 := fun hu => cl150 hu p12
    let p14 := of_not_ne (fun hu => cl2 p13 a4 hu)
    let p15 := fun hu => cl158 p14 hu
    cl70 a5 p7 p15
  have cl456 : col 29 ≠ 0 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl233 hu a1
    let p1 := fun hu => cl428 hu a0 p0
    let p2 := of_not_ne (fun hu => cl447 hu a0 a1)
    let p3 := fun hu => cl435 hu a0 a1
    let p4 := fun hu => cl326 hu a1
    let p5 := of_not_ne (fun hu => cl86 hu p3 p4)
    let p6 := fun hu => cl318 p5 hu
    let p7 := fun hu => cl451 hu a0 a1
    let p8 := fun hu => cl421 hu a0 a1
    let p9 := of_not_ne (fun hu => cl110 p7 hu p8)
    let p10 := fun hu => cl349 hu p9
    let p11 := of_not_ne (fun hu => cl106 p6 p10 hu)
    let p12 := fun hu => cl191 hu p11
    let p13 := fun hu => cl295 hu p2
    let p14 := fun hu => cl380 hu
    let p15 := fun hu => cl417 hu a1
    let p16 := of_not_ne (fun hu => cl138 hu p14 p15)
    let p17 := fun hu => cl273 hu p16
    let p18 := fun hu => cl448 hu p12 p13 p17
    let p19 := fun hu => cl335 hu p11
    let p20 := fun hu => cl452 hu p18 p19
    let p21 := fun hu => cl454 hu a0 a1
    let p22 := of_not_ne (fun hu => cl94 p21 hu p19)
    let p23 := fun hu => cl337 p22 hu
    let p24 := fun hu => cl313 hu p9
    let p25 := of_not_ne (fun hu => cl434 p2 hu p20 p23 p24 p1 a1)
    let p26 := fun hu => cl162 p25 hu
    let p27 := fun hu => cl8 p25 hu
    let p28 := fun hu => cl280 hu p2
    let p29 := fun hu => cl287 hu a1
    let p30 := of_not_ne (fun hu => cl54 hu p28 p29)
    let p31 := fun hu => cl276 p30 hu
    let p32 := fun hu => cl160 hu p9
    let p33 := fun hu => cl455 hu p26 p27 p18 p32 p31 p1 p8 p0
    let p34 := of_not_ne (fun hu => cl46 hu p20 p33)
    let p35 := fun hu => cl264 p34 hu
    let p36 := fun hu => cl321 p5 hu
    let p37 := of_not_ne (fun hu => cl114 p36 p23 hu)
    let p38 := fun hu => cl353 p37 hu
    let p39 := of_not_ne (fun hu => cl134 p35 hu p38)
    let p40 := fun hu => cl304 hu p39
    let p41 := of_not_ne (fun hu => cl70 p31 p40 hu)
    let p42 := fun hu => cl158 hu p41
    let p43 := fun hu => cl258 p34 hu
    let p44 := of_not_ne (fun hu => cl396 p26 p27 p42 p8 p43 hu p38 p20 p18 p4)
    let p45 := fun hu => cl453 p44 hu p32
    let p46 := of_not_ne (fun hu => cl42 p1 hu p45)
    let p47 := of_not_ne (fun hu => cl2 hu p32 p42)
    let p48 := fun hu => cl153 p47 hu
    cl413 p46 p48 p24 p0
  have cl457 : col 0 = 0 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl456 hu a1)
    let p1 := fun hu => cl354 p0 hu
    let p2 := fun hu => cl365 hu a1
    let p3 := of_not_ne (fun hu => cl130 p1 hu p2)
    let p4 := fun hu => cl307 hu p3
    let p5 := of_not_ne (fun hu => cl400 p0 hu p2)
    let p6 := fun hu => cl297 hu p5
    let p7 := fun hu => cl380 hu
    let p8 := fun hu => cl417 hu a1
    let p9 := of_not_ne (fun hu => cl138 hu p7 p8)
    let p10 := fun hu => cl273 hu p9
    let p11 := fun hu => cl327 p5 hu
    let p12 := fun hu => cl379 hu
    let p13 := of_not_ne (fun hu => cl126 p11 p12 hu)
    let p14 := fun hu => cl272 hu p13
    let p15 := of_not_ne (fun hu => cl50 p10 hu p14)
    let p16 := fun hu => cl268 p15 hu
    let p17 := of_not_ne (fun hu => cl62 p6 p16 hu)
    let p18 := fun hu => cl296 p17 hu
    let p19 := of_not_ne (fun hu => cl74 hu p4 p18)
    let p20 := fun hu => cl168 hu p19
    let p21 := fun hu => cl188 hu p17
    let p22 := fun hu => cl159 a0 hu
    let p23 := fun hu => cl228 hu p0
    let p24 := fun hu => cl233 hu a1
    let p25 := of_not_ne (fun hu => cl30 p23 hu p24)
    let p26 := fun hu => cl223 p25 hu
    let p27 := fun hu => cl326 hu a1
    let p28 := fun hu => cl411 hu p21 p22 p26 p27
    let p29 := of_not_ne (fun hu => cl6 p20 p28 hu)
    let p30 := fun hu => cl156 a0 hu
    let p31 := fun hu => cl287 hu a1
    let p32 := fun hu => cl423 hu p4 p20 p31
    let p33 := of_not_ne (fun hu => cl70 p30 p32 hu)
    cl167 p29 p33
  have cl458 : col 20 ≠ 0 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl457 hu a1
    let p1 := of_not_ne (fun hu => cl456 hu a1)
    let p2 := fun hu => cl233 hu a1
    let p3 := of_not_ne (fun hu => cl382 p1 a0 hu p2)
    let p4 := fun hu => cl152 hu p3
    let p5 := of_not_ne (fun hu => cl2 p0 hu p4)
    let p6 := fun hu => cl160 p5 hu
    let p7 := fun hu => cl228 hu p1
    let p8 := of_not_ne (fun hu => cl30 p7 hu p2)
    let p9 := fun hu => cl226 p8 hu
    let p10 := of_not_ne (fun hu => cl82 a0 p9 hu)
    let p11 := fun hu => cl317 p10 hu
    let p12 := of_not_ne (fun hu => cl110 hu p6 p11)
    let p13 := fun hu => cl312 hu p12
    let p14 := fun hu => cl223 p8 hu
    let p15 := fun hu => cl220 p8 hu
    let p16 := fun hu => cl339 hu p1
    let p17 := fun hu => cl376 hu
    let p18 := of_not_ne (fun hu => cl98 p16 p17 hu)
    let p19 := fun hu => cl251 hu p18
    let p20 := of_not_ne (fun hu => cl42 hu p15 p19)
    let p21 := fun hu => cl201 hu p20
    let p22 := fun hu => cl154 p5 hu
    let p23 := of_not_ne (fun hu => cl22 p21 p22 hu)
    let p24 := fun hu => cl209 p23 hu
    cl78 p13 p14 p24
  have cl459 : col 16 = 2 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl456 hu a1)
    let p1 := fun hu => cl354 p0 hu
    let p2 := fun hu => cl365 hu a1
    let p3 := of_not_ne (fun hu => cl130 p1 hu p2)
    let p4 := fun hu => cl307 hu p3
    let p5 := of_not_ne (fun hu => cl400 p0 hu p2)
    let p6 := fun hu => cl297 hu p5
    let p7 := fun hu => cl380 hu
    let p8 := fun hu => cl417 hu a1
    let p9 := of_not_ne (fun hu => cl138 hu p7 p8)
    let p10 := fun hu => cl273 hu p9
    let p11 := fun hu => cl327 p5 hu
    let p12 := fun hu => cl379 hu
    let p13 := of_not_ne (fun hu => cl126 p11 p12 hu)
    let p14 := fun hu => cl272 hu p13
    let p15 := of_not_ne (fun hu => cl50 p10 hu p14)
    let p16 := fun hu => cl268 p15 hu
    let p17 := of_not_ne (fun hu => cl62 p6 p16 hu)
    let p18 := fun hu => cl296 p17 hu
    let p19 := of_not_ne (fun hu => cl74 hu p4 p18)
    let p20 := fun hu => cl168 hu p19
    let p21 := fun hu => cl188 hu p17
    let p22 := of_not_ne (fun hu => cl458 hu a1)
    let p23 := fun hu => cl315 p22 hu
    let p24 := fun hu => cl225 hu p22
    let p25 := fun hu => cl233 hu a1
    let p26 := of_not_ne (fun hu => cl30 p24 hu p25)
    let p27 := fun hu => cl223 p26 hu
    let p28 := fun hu => cl326 hu a1
    let p29 := fun hu => cl411 hu p21 p23 p27 p28
    let p30 := of_not_ne (fun hu => cl6 p20 p29 hu)
    let p31 := fun hu => cl378 hu
    let p32 := fun hu => cl302 a0 hu
    let p33 := of_not_ne (fun hu => cl122 hu p31 p32)
    let p34 := fun hu => cl291 hu p33
    let p35 := fun hu => cl220 p26 hu
    let p36 := fun hu => cl339 hu p0
    let p37 := fun hu => cl376 hu
    let p38 := of_not_ne (fun hu => cl98 p36 p37 hu)
    let p39 := fun hu => cl251 hu p38
    let p40 := of_not_ne (fun hu => cl42 hu p35 p39)
    let p41 := fun hu => cl252 p40 hu
    let p42 := fun hu => cl377 hu
    let p43 := of_not_ne (fun hu => cl102 p41 p42 hu)
    let p44 := fun hu => cl290 hu p43
    let p45 := of_not_ne (fun hu => cl58 p34 hu p44)
    let p46 := fun hu => cl193 hu p45
    let p47 := fun hu => cl197 hu a0
    let p48 := of_not_ne (fun hu => cl18 hu p46 p47)
    let p49 := fun hu => cl201 hu p40
    let p50 := of_not_ne (fun hu => cl381 p48 p44 p49 hu p27)
    cl173 p30 p50
  have cl460 : col 35 = 2 → False := fun a0 =>
    let p0 := fun hu => cl457 hu a0
    let p1 := of_not_ne (fun hu => cl458 hu a0)
    let p2 := fun hu => cl315 p1 hu
    let p3 := of_not_ne (fun hu => cl456 hu a0)
    let p4 := fun hu => cl354 p3 hu
    let p5 := fun hu => cl365 hu a0
    let p6 := of_not_ne (fun hu => cl130 p4 hu p5)
    let p7 := fun hu => cl307 hu p6
    let p8 := of_not_ne (fun hu => cl400 p3 hu p5)
    let p9 := fun hu => cl297 hu p8
    let p10 := fun hu => cl380 hu
    let p11 := fun hu => cl417 hu a0
    let p12 := of_not_ne (fun hu => cl138 hu p10 p11)
    let p13 := fun hu => cl273 hu p12
    let p14 := fun hu => cl327 p8 hu
    let p15 := fun hu => cl379 hu
    let p16 := of_not_ne (fun hu => cl126 p14 p15 hu)
    let p17 := fun hu => cl272 hu p16
    let p18 := of_not_ne (fun hu => cl50 p13 hu p17)
    let p19 := fun hu => cl268 p18 hu
    let p20 := of_not_ne (fun hu => cl62 p9 p19 hu)
    let p21 := fun hu => cl296 p20 hu
    let p22 := of_not_ne (fun hu => cl74 hu p7 p21)
    let p23 := fun hu => cl168 hu p22
    let p24 := fun hu => cl188 hu p20
    let p25 := fun hu => cl225 hu p1
    let p26 := fun hu => cl233 hu a0
    let p27 := of_not_ne (fun hu => cl30 p25 hu p26)
    let p28 := fun hu => cl223 p27 hu
    let p29 := fun hu => cl326 hu a0
    let p30 := fun hu => cl411 hu p24 p2 p28 p29
    let p31 := of_not_ne (fun hu => cl6 p23 p30 hu)
    let p32 := fun hu => cl173 p31 hu
    let p33 := of_not_ne (fun hu => cl110 p2 hu p32)
    let p34 := fun hu => cl160 hu p33
    let p35 := fun hu => cl220 p27 hu
    let p36 := fun hu => cl339 hu p3
    let p37 := fun hu => cl376 hu
    let p38 := of_not_ne (fun hu => cl98 p36 p37 hu)
    let p39 := fun hu => cl251 hu p38
    let p40 := of_not_ne (fun hu => cl42 hu p35 p39)
    let p41 := fun hu => cl252 p40 hu
    let p42 := fun hu => cl377 hu
    let p43 := of_not_ne (fun hu => cl102 p41 p42 hu)
    let p44 := fun hu => cl290 hu p43
    let p45 := fun hu => cl201 hu p40
    let p46 := fun hu => cl381 hu p44 p45 p32 p28
    let p47 := fun hu => cl374 hu
    let p48 := fun hu => cl459 hu a0
    let p49 := of_not_ne (fun hu => cl66 p47 hu p48)
    let p50 := fun hu => cl196 hu p49
    let p51 := of_not_ne (fun hu => cl18 p46 p50 hu)
    let p52 := fun hu => cl152 hu p51
    cl2 p0 p34 p52
  have cl461 : col 29 = 0 → col 19 ≠ 1 → col 14 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl377 hu
    let p1 := fun hu => cl290 a2 hu
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl252 hu p2
    let p4 := fun hu => cl339 hu a0
    let p5 := fun hu => cl376 hu
    let p6 := of_not_ne (fun hu => cl98 p4 p5 hu)
    let p7 := fun hu => cl251 hu p6
    let p8 := of_not_ne (fun hu => cl42 p3 hu p7)
    let p9 := fun hu => cl202 hu p8
    let p10 := fun hu => cl206 hu a2
    let p11 := of_not_ne (fun hu => cl22 hu p9 p10)
    let p12 := fun hu => cl207 p11 hu
    let p13 := fun hu => cl228 hu a0
    let p14 := fun hu => cl220 hu p8
    let p15 := of_not_ne (fun hu => cl30 p13 p14 hu)
    let p16 := fun hu => cl224 p15 hu
    cl78 p12 a1 p16
  have cl462 : col 7 = 2 → col 19 ≠ 1 → col 14 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl224 a0 hu
    let p1 := of_not_ne (fun hu => cl78 hu a1 p0)
    let p2 := fun hu => cl207 hu p1
    let p3 := fun hu => cl206 hu a2
    let p4 := of_not_ne (fun hu => cl22 p2 hu p3)
    let p5 := fun hu => cl377 hu
    let p6 := fun hu => cl290 a2 hu
    let p7 := of_not_ne (fun hu => cl102 hu p5 p6)
    let p8 := fun hu => cl252 hu p7
    let p9 := fun hu => cl221 a0 hu
    let p10 := of_not_ne (fun hu => cl42 p8 hu p9)
    cl202 p4 p10
  have cl463 : col 17 ≠ 1 → col 23 ≠ 1 → col 18 ≠ 1 → col 32 ≠ 2 → col 21 ≠ 0 → col 29 ≠ 0 → col 26 ≠ 1 → col 1 ≠ 1 → col 0 = 2 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl158 a8 hu
    let p1 := of_not_ne (fun hu => cl70 hu a0 p0)
    let p2 := fun hu => cl165 hu p1
    let p3 := of_not_ne (fun hu => cl6 p2 a7 hu)
    let p4 := fun hu => cl170 p3 hu
    let p5 := of_not_ne (fun hu => cl74 hu a2 p4)
    let p6 := of_not_ne (fun hu => cl433 p5 hu a5 a3)
    let p7 := fun hu => cl187 hu p6
    let p8 := fun hu => cl164 p3 hu
    let p9 := of_not_ne (fun hu => cl14 hu p7 p8)
    let p10 := fun hu => cl189 p9 hu
    let p11 := of_not_ne (fun hu => cl106 p10 a6 hu)
    let p12 := fun hu => cl335 hu p11
    let p13 := of_not_ne (fun hu => cl94 hu a1 p12)
    let p14 := fun hu => cl336 p13 hu
    let p15 := fun hu => cl320 hu p11
    let p16 := of_not_ne (fun hu => cl86 a4 hu p15)
    let p17 := fun hu => cl322 p16 hu
    let p18 := fun hu => cl4 hu a8
    let p19 := fun hu => cl441 hu a0 p18 a10
    let p20 := of_not_ne (fun hu => cl134 p19 a9 hu)
    let p21 := fun hu => cl353 hu p20
    cl114 p14 p17 p21
  have cl464 : col 23 ≠ 1 → col 18 ≠ 1 → col 13 ≠ 0 → col 32 ≠ 2 → col 21 ≠ 0 → col 29 ≠ 0 → col 26 ≠ 1 → col 1 ≠ 1 → col 0 = 2 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl463 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a10)
    let p1 := fun hu => cl277 hu p0
    let p2 := of_not_ne (fun hu => cl54 a2 p1 hu)
    let p3 := fun hu => cl281 p2 hu
    let p4 := of_not_ne (fun hu => cl74 hu a1 p3)
    let p5 := of_not_ne (fun hu => cl433 p4 hu a5 a3)
    let p6 := fun hu => cl187 hu p5
    let p7 := fun hu => cl168 hu p4
    let p8 := of_not_ne (fun hu => cl6 p7 a7 hu)
    let p9 := fun hu => cl164 p8 hu
    let p10 := of_not_ne (fun hu => cl14 hu p6 p9)
    let p11 := fun hu => cl189 p10 hu
    let p12 := of_not_ne (fun hu => cl106 p11 a6 hu)
    let p13 := fun hu => cl335 hu p12
    let p14 := of_not_ne (fun hu => cl94 hu a0 p13)
    let p15 := fun hu => cl336 p14 hu
    let p16 := fun hu => cl320 hu p12
    let p17 := of_not_ne (fun hu => cl86 a4 hu p16)
    let p18 := fun hu => cl322 p17 hu
    let p19 := fun hu => cl284 p2 hu
    cl114 p15 p18 p19
  have cl465 : col 18 = 0 → col 9 ≠ 1 → col 32 ≠ 2 → col 29 ≠ 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl433 a0 hu a3 a2)
    let p1 := fun hu => cl187 hu p0
    let p2 := fun hu => cl168 hu a0
    let p3 := of_not_ne (fun hu => cl6 p2 a4 hu)
    let p4 := fun hu => cl164 p3 hu
    let p5 := of_not_ne (fun hu => cl14 hu p1 p4)
    let p6 := of_not_ne (fun hu => cl387 a0 a3 hu a2)
    let p7 := fun hu => cl245 hu p6
    let p8 := of_not_ne (fun hu => cl38 hu a1 p7)
    cl183 p5 p8
  have cl466 : col 19 = 0 → col 7 ≠ 2 → col 29 ≠ 0 → col 26 ≠ 1 → col 1 ≠ 1 → col 0 = 2 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl222 hu a0
    let p1 := of_not_ne (fun hu => cl30 p0 hu a1)
    let p2 := fun hu => cl232 p1 hu
    let p3 := fun hu => cl456 a2 hu
    let p4 := of_not_ne (fun hu => cl142 hu p2 p3)
    let p5 := fun hu => cl363 hu p4
    let p6 := fun hu => cl229 p1 hu
    let p7 := of_not_ne (fun hu => cl118 a2 p6 hu)
    let p8 := fun hu => cl356 p7 hu
    let p9 := of_not_ne (fun hu => cl130 p5 hu p8)
    let p10 := fun hu => cl307 hu p9
    let p11 := fun hu => cl285 hu p4
    let p12 := fun hu => cl309 a0 hu
    let p13 := of_not_ne (fun hu => cl464 hu p10 p11 p8 p12 a2 a3 a4 a5 a6 a7)
    let p14 := fun hu => cl247 hu p13
    let p15 := fun hu => cl465 hu p14 p8 a2 a4
    let p16 := of_not_ne (fun hu => cl74 p15 p10 hu)
    let p17 := fun hu => cl170 hu p16
    let p18 := of_not_ne (fun hu => cl6 hu a4 p17)
    let p19 := fun hu => cl165 p18 hu
    let p20 := fun hu => cl281 hu p16
    let p21 := of_not_ne (fun hu => cl54 p11 hu p20)
    let p22 := fun hu => cl277 p21 hu
    let p23 := fun hu => cl158 a5 hu
    cl70 p19 p22 p23
  have cl467 : col 28 = 0 → col 13 ≠ 1 → col 18 ≠ 0 → col 21 ≠ 2 → col 7 ≠ 2 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl321 hu a0
    let p1 := of_not_ne (fun hu => cl86 p0 hu a3)
    let p2 := fun hu => cl325 p1 hu
    let p3 := fun hu => cl456 a5 hu
    let p4 := of_not_ne (fun hu => cl142 hu p2 p3)
    let p5 := fun hu => cl231 hu p4
    let p6 := of_not_ne (fun hu => cl30 p5 hu a4)
    let p7 := fun hu => cl229 p6 hu
    let p8 := fun hu => cl363 hu p4
    let p9 := fun hu => cl282 hu a0
    let p10 := of_not_ne (fun hu => cl54 p9 a1 hu)
    let p11 := fun hu => cl281 p10 hu
    let p12 := of_not_ne (fun hu => cl74 a2 hu p11)
    let p13 := fun hu => cl307 p12 hu
    let p14 := of_not_ne (fun hu => cl130 p8 p13 hu)
    let p15 := fun hu => cl356 hu p14
    cl118 a5 p7 p15
  have cl468 : col 26 ≠ 0 → col 28 ≠ 0 → col 1 ≠ 2 → col 27 = 1 → col 11 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl440 a3 hu a2 a0)
    let p1 := fun hu => cl184 p0 hu
    let p2 := fun hu => cl349 hu a3
    let p3 := of_not_ne (fun hu => cl106 a0 p2 hu)
    let p4 := fun hu => cl335 hu p3
    let p5 := fun hu => cl452 hu p1 p4
    let p6 := of_not_ne (fun hu => cl46 hu p5 a4)
    let p7 := fun hu => cl261 p6 hu
    let p8 := of_not_ne (fun hu => cl94 p7 hu p4)
    let p9 := fun hu => cl337 p8 hu
    let p10 := fun hu => cl264 p6 hu
    let p11 := of_not_ne (fun hu => cl134 p10 a5 hu)
    let p12 := fun hu => cl353 hu p11
    cl114 a1 p9 p12
  have cl469 : col 1 ≠ 2 → col 21 ≠ 2 → col 7 ≠ 2 → col 29 ≠ 0 → col 27 = 1 → col 17 ≠ 2 → col 11 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl172 hu a4
    let p1 := of_not_ne (fun hu => cl6 hu p0 a0)
    let p2 := fun hu => cl165 p1 hu
    let p3 := of_not_ne (fun hu => cl70 p2 hu a5)
    let p4 := fun hu => cl277 hu p3
    let p5 := fun hu => cl168 p1 hu
    let p6 := fun hu => cl467 hu p4 p5 a1 a2 a3
    let p7 := of_not_ne (fun hu => cl468 hu p6 a0 a4 a6 a7)
    let p8 := fun hu => cl318 hu p7
    let p9 := of_not_ne (fun hu => cl86 p8 hu a1)
    let p10 := fun hu => cl325 p9 hu
    let p11 := fun hu => cl456 a3 hu
    let p12 := of_not_ne (fun hu => cl142 hu p10 p11)
    let p13 := fun hu => cl285 hu p12
    let p14 := fun hu => cl322 p9 hu
    let p15 := of_not_ne (fun hu => cl114 p6 p14 hu)
    let p16 := fun hu => cl284 hu p15
    cl54 p13 p4 p16
  have cl470 : col 21 = 1 → col 28 ≠ 0 → col 13 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl325 a0 hu
    let p1 := fun hu => cl460 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl285 hu p2
    let p4 := fun hu => cl322 a0 hu
    let p5 := of_not_ne (fun hu => cl114 a1 p4 hu)
    let p6 := fun hu => cl284 hu p5
    cl54 p3 a2 p6
  have cl471 : col 11 = 1 → col 23 ≠ 2 → col 15 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl452 a0 hu a1)
    let p1 := of_not_ne (fun hu => cl448 p0 a3 a2 hu)
    let p2 := fun hu => cl380 hu
    let p3 := fun hu => cl373 hu
    let p4 := fun hu => cl214 hu a0
    let p5 := of_not_ne (fun hu => cl26 p3 p4 hu)
    let p6 := fun hu => cl218 p5 hu
    let p7 := of_not_ne (fun hu => cl138 hu p2 p6)
    cl273 p1 p7
  have cl472 : col 18 ≠ 0 → col 18 ≠ 2 → col 3 ≠ 2 → col 21 ≠ 2 → col 7 ≠ 2 → col 29 ≠ 0 → col 26 ≠ 1 → col 11 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl74 a0 hu a1)
    let p1 := fun hu => cl280 hu p0
    let p2 := fun hu => cl467 hu p1 a0 a3 a4 a5
    let p3 := fun hu => cl470 hu p2 p1
    let p4 := of_not_ne (fun hu => cl86 hu p3 a3)
    let p5 := fun hu => cl318 p4 hu
    let p6 := of_not_ne (fun hu => cl106 p5 a6 hu)
    let p7 := fun hu => cl335 hu p6
    let p8 := fun hu => cl295 hu p0
    let p9 := fun hu => cl471 hu p7 p8 a2
    let p10 := of_not_ne (fun hu => cl46 hu p9 a7)
    let p11 := fun hu => cl261 p10 hu
    let p12 := of_not_ne (fun hu => cl94 p11 hu p7)
    let p13 := fun hu => cl337 p12 hu
    let p14 := fun hu => cl264 p10 hu
    let p15 := of_not_ne (fun hu => cl134 p14 a8 hu)
    let p16 := fun hu => cl353 hu p15
    cl114 p2 p13 p16
  have cl473 : col 23 = 1 → col 28 ≠ 2 → col 18 = 0 → col 21 ≠ 2 → col 7 ≠ 2 → col 29 ≠ 0 → col 1 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl247 hu a0
    let p1 := of_not_ne (fun hu => cl465 a2 p0 hu a5 a6)
    let p2 := fun hu => cl356 hu p1
    let p3 := of_not_ne (fun hu => cl118 a5 hu p2)
    let p4 := fun hu => cl229 hu p3
    let p5 := of_not_ne (fun hu => cl30 hu p4 a4)
    let p6 := fun hu => cl337 a0 hu
    let p7 := of_not_ne (fun hu => cl114 hu p6 a1)
    let p8 := fun hu => cl321 hu p7
    let p9 := of_not_ne (fun hu => cl86 p8 hu a3)
    let p10 := fun hu => cl325 p9 hu
    let p11 := fun hu => cl456 a5 hu
    let p12 := of_not_ne (fun hu => cl142 hu p10 p11)
    cl231 p5 p12
  have cl474 : col 11 = 0 → col 18 = 0 → col 21 ≠ 2 → col 7 ≠ 2 → col 29 ≠ 0 → col 26 ≠ 1 → col 1 ≠ 1 → col 0 = 2 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl261 a0 hu
    let p1 := fun hu => cl264 a0 hu
    let p2 := of_not_ne (fun hu => cl134 p1 a8 hu)
    let p3 := fun hu => cl353 hu p2
    let p4 := fun hu => cl473 hu p3 a1 a2 a3 a4 a6
    let p5 := of_not_ne (fun hu => cl94 p0 p4 hu)
    let p6 := fun hu => cl335 p5 hu
    let p7 := of_not_ne (fun hu => cl106 hu a5 p6)
    let p8 := fun hu => cl318 hu p7
    let p9 := of_not_ne (fun hu => cl86 p8 hu a2)
    let p10 := fun hu => cl325 p9 hu
    let p11 := fun hu => cl456 a4 hu
    let p12 := of_not_ne (fun hu => cl142 hu p10 p11)
    let p13 := fun hu => cl231 hu p12
    let p14 := fun hu => cl75 a1 hu
    let p15 := fun hu => cl279 hu a1
    let p16 := of_not_ne (fun hu => cl464 p4 p14 p15 hu p8 a4 a5 a6 a7 a8 a9)
    let p17 := fun hu => cl356 hu p16
    let p18 := of_not_ne (fun hu => cl118 a4 hu p17)
    let p19 := fun hu => cl229 hu p18
    cl30 p13 p19 a3
  have cl475 : col 21 ≠ 0 → col 23 ≠ 1 → col 13 ≠ 0 → col 18 ≠ 1 → col 21 ≠ 2 → col 7 ≠ 2 → col 29 ≠ 0 → col 26 ≠ 1 → col 1 ≠ 1 → col 0 = 2 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := of_not_ne (fun hu => cl86 a0 hu a4)
    let p1 := fun hu => cl325 p0 hu
    let p2 := fun hu => cl435 p0 a6 hu
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := fun hu => cl231 hu p3
    let p5 := of_not_ne (fun hu => cl30 p4 hu a5)
    let p6 := of_not_ne (fun hu => cl464 a1 a3 a2 hu a0 a6 a7 a8 a9 a10 a11)
    let p7 := fun hu => cl356 hu p6
    let p8 := of_not_ne (fun hu => cl118 a6 hu p7)
    cl229 p5 p8
  have cl476 : col 27 = 1 → col 0 = 2 → col 4 = 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl313 hu a0
    let p1 := fun hu => cl378 hu
    let p2 := fun hu => cl374 hu
    let p3 := fun hu => cl196 a2 hu
    let p4 := of_not_ne (fun hu => cl66 p2 p3 hu)
    let p5 := fun hu => cl302 p4 hu
    let p6 := of_not_ne (fun hu => cl122 hu p1 p5)
    let p7 := fun hu => cl291 hu p6
    let p8 := fun hu => cl193 a2 hu
    let p9 := of_not_ne (fun hu => cl58 p7 p8 hu)
    let p10 := fun hu => cl462 hu p0 p9
    let p11 := fun hu => cl461 hu p0 p9
    let p12 := fun hu => cl349 hu a0
    let p13 := fun hu => cl172 hu a0
    let p14 := fun hu => cl199 a2 hu
    let p15 := fun hu => cl466 hu p10 p11 p12 p13 a1 p14 a3
    let p16 := of_not_ne (fun hu => cl78 p15 p0 hu)
    let p17 := fun hu => cl311 p16 hu
    let p18 := fun hu => cl158 a1 hu
    let p19 := fun hu => cl449 hu a3 p14
    let p20 := of_not_ne (fun hu => cl469 hu p17 p10 p11 a0 p18 p19 p14)
    let p21 := fun hu => cl170 p20 hu
    let p22 := fun hu => cl164 p20 hu
    let p23 := of_not_ne (fun hu => cl472 hu p21 p22 p17 p10 p11 p12 p19 p14)
    let p24 := fun hu => cl474 hu p23 p17 p10 p11 p12 p13 a1 p14 a3
    let p25 := of_not_ne (fun hu => cl46 p24 hu p19)
    let p26 := fun hu => cl262 p25 hu
    let p27 := fun hu => cl279 hu p23
    let p28 := fun hu => cl75 p23 hu
    let p29 := of_not_ne (fun hu => cl475 hu p26 p27 p28 p17 p10 p11 p12 p13 a1 p14 a3)
    let p30 := fun hu => cl318 p29 hu
    let p31 := of_not_ne (fun hu => cl106 p30 p12 hu)
    let p32 := fun hu => cl335 hu p31
    let p33 := of_not_ne (fun hu => cl471 p25 p32 hu p22)
    let p34 := fun hu => cl298 p33 hu
    let p35 := fun hu => cl306 p23 hu
    let p36 := fun hu => cl324 p29 hu
    let p37 := fun hu => cl460 hu
    let p38 := of_not_ne (fun hu => cl142 p36 hu p37)
    let p39 := fun hu => cl364 hu p38
    let p40 := of_not_ne (fun hu => cl130 p35 p39 hu)
    let p41 := fun hu => cl332 hu p40
    let p42 := of_not_ne (fun hu => cl90 hu p34 p41)
    let p43 := fun hu => cl327 p42 hu
    let p44 := fun hu => cl379 hu
    let p45 := fun hu => cl380 hu
    let p46 := fun hu => cl373 hu
    let p47 := fun hu => cl214 hu p25
    let p48 := of_not_ne (fun hu => cl26 p46 p47 hu)
    let p49 := fun hu => cl218 p48 hu
    let p50 := of_not_ne (fun hu => cl138 hu p45 p49)
    let p51 := fun hu => cl273 hu p50
    let p52 := of_not_ne (fun hu => cl452 p25 hu p32)
    let p53 := fun hu => cl244 p52 hu
    let p54 := of_not_ne (fun hu => cl50 p51 p53 hu)
    let p55 := fun hu => cl272 p54 hu
    cl126 p43 p44 p55
  have cl477 : col 26 = 2 → col 23 ≠ 1 → col 22 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl380 hu
    let p1 := fun hu => cl373 hu
    let p2 := fun hu => cl335 hu a0
    let p3 := of_not_ne (fun hu => cl94 hu a1 p2)
    let p4 := fun hu => cl261 hu p3
    let p5 := of_not_ne (fun hu => cl46 p4 hu a3)
    let p6 := fun hu => cl214 hu p5
    let p7 := of_not_ne (fun hu => cl26 p1 p6 hu)
    let p8 := fun hu => cl218 p7 hu
    let p9 := of_not_ne (fun hu => cl138 hu p0 p8)
    let p10 := fun hu => cl273 hu p9
    let p11 := of_not_ne (fun hu => cl452 p5 hu p2)
    let p12 := fun hu => cl244 p11 hu
    let p13 := of_not_ne (fun hu => cl50 p10 p12 hu)
    let p14 := fun hu => cl191 hu a0
    let p15 := of_not_ne (fun hu => cl471 p5 p2 hu p14)
    let p16 := fun hu => cl298 p15 hu
    let p17 := of_not_ne (fun hu => cl90 hu p16 a2)
    let p18 := fun hu => cl327 p17 hu
    let p19 := fun hu => cl379 hu
    let p20 := of_not_ne (fun hu => cl126 p18 p19 hu)
    cl272 p13 p20
  have cl478 : col 12 = 2 → col 22 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl379 hu
    let p1 := fun hu => cl272 a0 hu
    let p2 := of_not_ne (fun hu => cl126 hu p0 p1)
    let p3 := fun hu => cl327 hu p2
    let p4 := fun hu => cl269 a0 hu
    let p5 := of_not_ne (fun hu => cl62 a2 hu p4)
    let p6 := fun hu => cl298 p5 hu
    cl90 p3 p6 a1
  have cl479 : col 6 = 2 → col 12 ≠ 2 → col 3 ≠ 1 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl380 hu
    let p1 := fun hu => cl218 a0 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl273 hu p2
    let p4 := of_not_ne (fun hu => cl50 p3 hu a1)
    let p5 := fun hu => cl244 hu p4
    let p6 := fun hu => cl212 a0 hu
    let p7 := of_not_ne (fun hu => cl38 hu p5 p6)
    let p8 := fun hu => cl183 hu p7
    let p9 := fun hu => cl268 p4 hu
    let p10 := of_not_ne (fun hu => cl62 a3 p9 hu)
    let p11 := fun hu => cl188 hu p10
    cl14 p8 a2 p11
  have cl480 : col 21 = 0 → col 18 = 0 → col 26 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl294 hu a1
    let p1 := fun hu => cl373 hu
    let p2 := fun hu => cl306 a1 hu
    let p3 := fun hu => cl324 a0 hu
    let p4 := fun hu => cl460 hu
    let p5 := of_not_ne (fun hu => cl142 p3 hu p4)
    let p6 := fun hu => cl364 hu p5
    let p7 := of_not_ne (fun hu => cl130 p2 p6 hu)
    let p8 := fun hu => cl332 hu p7
    let p9 := fun hu => cl478 hu p8 p0
    let p10 := fun hu => cl321 a0 hu
    let p11 := fun hu => cl279 hu a1
    let p12 := fun hu => cl286 hu p5
    let p13 := of_not_ne (fun hu => cl54 p11 p12 hu)
    let p14 := fun hu => cl284 p13 hu
    let p15 := of_not_ne (fun hu => cl114 p10 hu p14)
    let p16 := fun hu => cl337 hu p15
    let p17 := fun hu => cl477 hu p16 p8 a3
    let p18 := of_not_ne (fun hu => cl106 a2 hu p17)
    let p19 := fun hu => cl190 hu p18
    let p20 := fun hu => cl479 hu p9 p19 p0
    let p21 := of_not_ne (fun hu => cl26 p1 hu p20)
    let p22 := fun hu => cl211 p21 hu
    let p23 := fun hu => cl214 p21 hu
    let p24 := of_not_ne (fun hu => cl46 hu p23 a3)
    let p25 := fun hu => cl261 p24 hu
    let p26 := of_not_ne (fun hu => cl94 p25 p16 hu)
    let p27 := fun hu => cl248 hu p26
    let p28 := of_not_ne (fun hu => cl38 hu p22 p27)
    let p29 := fun hu => cl243 p28 hu
    let p30 := of_not_ne (fun hu => cl50 p29 hu p9)
    let p31 := fun hu => cl268 p30 hu
    let p32 := fun hu => cl183 hu p28
    let p33 := of_not_ne (fun hu => cl14 p32 p19 hu)
    let p34 := fun hu => cl188 p33 hu
    cl62 p0 p31 p34
  have cl481 : col 26 = 1 → col 9 ≠ 1 → col 15 = 2 → col 15 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl269 hu a2
    let p2 := fun hu => cl190 hu a0
    let p3 := fun hu => cl479 hu p1 p2 a3
    let p4 := of_not_ne (fun hu => cl26 p0 hu p3)
    let p5 := fun hu => cl214 p4 hu
    let p6 := of_not_ne (fun hu => cl46 hu p5 a4)
    let p7 := fun hu => cl261 p6 hu
    let p8 := fun hu => cl334 hu a0
    let p9 := fun hu => cl188 hu a2
    let p10 := of_not_ne (fun hu => cl14 hu p2 p9)
    let p11 := fun hu => cl183 p10 hu
    let p12 := of_not_ne (fun hu => cl38 p11 a1 hu)
    let p13 := fun hu => cl248 p12 hu
    cl94 p7 p8 p13
  have cl482 : col 21 = 1 → col 7 ≠ 1 → col 14 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl310 hu a0
    let p1 := fun hu => cl462 hu p0 a2
    let p2 := of_not_ne (fun hu => cl30 hu a1 p1)
    let p3 := fun hu => cl325 a0 hu
    let p4 := fun hu => cl460 hu
    let p5 := of_not_ne (fun hu => cl142 hu p3 p4)
    cl231 p2 p5
  have cl483 : col 15 ≠ 1 → col 18 = 0 → col 29 ≠ 0 → col 26 ≠ 0 → col 14 = 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl294 hu a1
    let p2 := of_not_ne (fun hu => cl62 p1 a0 hu)
    let p3 := fun hu => cl269 hu p2
    let p4 := fun hu => cl480 hu a1 a3 a5
    let p5 := of_not_ne (fun hu => cl433 a1 a0 a2 hu)
    let p6 := fun hu => cl356 hu p5
    let p7 := of_not_ne (fun hu => cl118 a2 hu p6)
    let p8 := fun hu => cl229 hu p7
    let p9 := fun hu => cl482 hu p8 a4
    let p10 := of_not_ne (fun hu => cl86 p4 p9 hu)
    let p11 := fun hu => cl320 p10 hu
    let p12 := of_not_ne (fun hu => cl106 a3 hu p11)
    let p13 := fun hu => cl190 hu p12
    let p14 := fun hu => cl479 hu p3 p13 p1
    let p15 := of_not_ne (fun hu => cl26 p0 hu p14)
    let p16 := of_not_ne (fun hu => cl481 p12 hu p2 p1 a5)
    cl211 p15 p16
  have cl484 : col 12 ≠ 2 → col 23 ≠ 1 → col 12 ≠ 1 → col 3 ≠ 1 → col 15 ≠ 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl479 hu a0 a3 a4
    let p2 := of_not_ne (fun hu => cl26 p0 hu p1)
    let p3 := fun hu => cl214 p2 hu
    let p4 := of_not_ne (fun hu => cl46 hu p3 a5)
    let p5 := fun hu => cl261 p4 hu
    let p6 := of_not_ne (fun hu => cl50 hu a2 a0)
    let p7 := fun hu => cl243 hu p6
    let p8 := fun hu => cl211 p2 hu
    let p9 := of_not_ne (fun hu => cl38 p7 p8 hu)
    let p10 := fun hu => cl248 p9 hu
    cl94 p5 a1 p10
  have cl485 : col 21 = 2 → col 12 ≠ 1 → col 3 ≠ 1 → col 32 ≠ 0 → col 15 ≠ 0 → col 29 ≠ 0 → col 27 = 0 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl348 hu a6
    let p1 := fun hu => cl320 a0 hu
    let p2 := of_not_ne (fun hu => cl106 p0 hu p1)
    let p3 := fun hu => cl334 hu p2
    let p4 := of_not_ne (fun hu => cl484 hu p3 a1 a2 a4 a7)
    let p5 := of_not_ne (fun hu => cl478 p4 hu a4)
    let p6 := fun hu => cl332 p5 hu
    let p7 := of_not_ne (fun hu => cl130 a3 hu p6)
    let p8 := fun hu => cl364 p7 hu
    let p9 := fun hu => cl326 a0 hu
    let p10 := of_not_ne (fun hu => cl142 hu p8 p9)
    let p11 := fun hu => cl231 hu p10
    let p12 := fun hu => cl312 hu a6
    let p13 := fun hu => cl311 hu a0
    let p14 := of_not_ne (fun hu => cl78 p12 hu p13)
    let p15 := fun hu => cl223 hu p14
    let p16 := fun hu => cl355 hu p7
    let p17 := of_not_ne (fun hu => cl118 a5 p16 hu)
    let p18 := fun hu => cl230 hu p17
    cl30 p11 p15 p18
  have cl486 : col 18 = 0 → col 29 ≠ 0 → col 0 = 2 → col 4 = 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl476 hu a2 a3 a4
    let p1 := fun hu => cl161 a2 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl348 hu p2
    let p4 := fun hu => cl199 a3 hu
    let p5 := fun hu => cl449 hu a4 p4
    let p6 := fun hu => cl480 hu a0 p3 p5
    let p7 := fun hu => cl378 hu
    let p8 := fun hu => cl374 hu
    let p9 := fun hu => cl196 a3 hu
    let p10 := of_not_ne (fun hu => cl66 p8 p9 hu)
    let p11 := fun hu => cl302 p10 hu
    let p12 := of_not_ne (fun hu => cl122 hu p7 p11)
    let p13 := fun hu => cl291 hu p12
    let p14 := fun hu => cl193 a3 hu
    let p15 := of_not_ne (fun hu => cl58 p13 p14 hu)
    let p16 := of_not_ne (fun hu => cl483 hu a0 a1 p3 p15 p5)
    let p17 := fun hu => cl268 hu p16
    let p18 := fun hu => cl187 hu p16
    let p19 := fun hu => cl306 a0 hu
    let p20 := fun hu => cl294 hu a0
    let p21 := fun hu => cl485 hu p17 p18 p19 p20 a1 p2 p5
    let p22 := of_not_ne (fun hu => cl86 p6 hu p21)
    let p23 := fun hu => cl319 p22 hu
    let p24 := of_not_ne (fun hu => cl106 p3 p23 hu)
    let p25 := fun hu => cl191 hu p24
    let p26 := of_not_ne (fun hu => cl14 hu p18 p25)
    let p27 := fun hu => cl183 p26 hu
    let p28 := of_not_ne (fun hu => cl482 p22 hu p15)
    let p29 := fun hu => cl229 p28 hu
    let p30 := of_not_ne (fun hu => cl118 a1 p29 hu)
    let p31 := fun hu => cl356 p30 hu
    let p32 := of_not_ne (fun hu => cl387 a0 a1 hu p31)
    let p33 := fun hu => cl245 hu p32
    let p34 := of_not_ne (fun hu => cl38 p27 hu p33)
    let p35 := fun hu => cl247 p34 hu
    let p36 := fun hu => cl335 hu p24
    let p37 := of_not_ne (fun hu => cl94 hu p35 p36)
    let p38 := fun hu => cl336 p37 hu
    let p39 := of_not_ne (fun hu => cl470 p22 p38 hu)
    let p40 := fun hu => cl75 a0 hu
    let p41 := fun hu => cl279 hu a0
    let p42 := of_not_ne (fun hu => cl464 p35 p40 p41 p31 p6 a1 p23 hu a2 p4 a4)
    let p43 := fun hu => cl9 p42 hu
    let p44 := of_not_ne (fun hu => cl425 p26 p43 hu p23 a1 p31)
    let p45 := of_not_ne (fun hu => cl442 p2 p44 p40 p38 hu)
    cl57 p39 p45
  have cl487 : col 15 = 1 → col 18 ≠ 0 → col 29 ≠ 0 → col 27 = 0 → col 17 ≠ 2 → col 0 ≠ 0 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl295 a0 hu
    let p1 := of_not_ne (fun hu => cl74 a1 p0 hu)
    let p2 := fun hu => cl170 hu p1
    let p3 := fun hu => cl171 hu a3
    let p4 := fun hu => cl281 hu p1
    let p5 := fun hu => cl423 hu p0 p3 p4
    let p6 := of_not_ne (fun hu => cl70 hu p5 a4)
    let p7 := fun hu => cl276 hu p6
    let p8 := of_not_ne (fun hu => cl54 p7 hu p4)
    let p9 := fun hu => cl283 p8 hu
    let p10 := fun hu => cl441 hu p5 a5 a7
    let p11 := of_not_ne (fun hu => cl134 p10 a6 hu)
    let p12 := fun hu => cl353 hu p11
    let p13 := of_not_ne (fun hu => cl114 hu p9 p12)
    let p14 := fun hu => cl321 hu p13
    let p15 := fun hu => cl268 hu a0
    let p16 := fun hu => cl187 hu a0
    let p17 := fun hu => cl286 p8 hu
    let p18 := fun hu => cl456 a2 hu
    let p19 := of_not_ne (fun hu => cl142 hu p17 p18)
    let p20 := fun hu => cl363 hu p19
    let p21 := fun hu => cl63 hu a0
    let p22 := fun hu => cl449 hu a7 a6
    let p23 := fun hu => cl485 hu p15 p16 p20 p21 a2 a3 p22
    let p24 := of_not_ne (fun hu => cl86 p14 hu p23)
    let p25 := fun hu => cl319 p24 hu
    let p26 := of_not_ne (fun hu => cl429 a3 hu p2 p25)
    let p27 := fun hu => cl308 p1 hu
    let p28 := of_not_ne (fun hu => cl425 p26 p2 hu p25 a2 p27)
    let p29 := fun hu => cl348 hu a3
    let p30 := of_not_ne (fun hu => cl106 p29 p25 hu)
    let p31 := fun hu => cl335 hu p30
    let p32 := of_not_ne (fun hu => cl452 p28 hu p31)
    let p33 := fun hu => cl336 hu p13
    let p34 := of_not_ne (fun hu => cl94 p33 hu p31)
    cl247 p32 p34
  have cl488 : col 26 ≠ 1 → col 15 = 2 → col 15 ≠ 1 → col 18 ≠ 0 → col 29 ≠ 0 → col 26 ≠ 0 → col 14 = 2 → col 11 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl296 a1 hu
    let p1 := fun hu => cl188 hu a1
    let p2 := of_not_ne (fun hu => cl106 a5 a0 hu)
    let p3 := fun hu => cl320 hu p2
    let p4 := of_not_ne (fun hu => cl472 a3 p0 p1 p3 hu a4 a0 a7 a8)
    let p5 := fun hu => cl33 hu p4
    let p6 := fun hu => cl482 hu p5 a6
    let p7 := of_not_ne (fun hu => cl86 hu p6 p3)
    let p8 := fun hu => cl321 p7 hu
    let p9 := fun hu => cl299 a1 hu
    let p10 := of_not_ne (fun hu => cl477 p2 hu p9 a7)
    let p11 := fun hu => cl337 p10 hu
    let p12 := fun hu => cl335 hu p2
    let p13 := fun hu => cl471 hu p12 a2 p1
    let p14 := of_not_ne (fun hu => cl46 hu p13 a7)
    let p15 := fun hu => cl264 p14 hu
    let p16 := of_not_ne (fun hu => cl134 p15 a8 hu)
    let p17 := fun hu => cl353 hu p16
    cl114 p8 p11 p17
  have cl489 : col 15 ≠ 0 → col 15 ≠ 1 → col 18 ≠ 0 → col 29 ≠ 0 → col 26 ≠ 0 → col 14 = 2 → col 11 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl373 hu
    let p1 := of_not_ne (fun hu => cl62 a0 a1 hu)
    let p2 := fun hu => cl269 hu p1
    let p3 := of_not_ne (fun hu => cl488 hu p1 a1 a2 a3 a4 a5 a6 a7)
    let p4 := fun hu => cl190 hu p3
    let p5 := fun hu => cl479 hu p2 p4 a0
    let p6 := of_not_ne (fun hu => cl26 p0 hu p5)
    let p7 := of_not_ne (fun hu => cl481 p3 hu p1 a0 a6)
    cl211 p6 p7
  have cl490 : col 26 = 1 → col 3 ≠ 0 → col 18 ≠ 0 → col 29 ≠ 0 → col 19 ≠ 0 → col 1 ≠ 0 → col 17 ≠ 2 → col 0 ≠ 0 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl190 hu a0
    let p1 := of_not_ne (fun hu => cl14 a1 p0 hu)
    let p2 := fun hu => cl164 hu p1
    let p3 := of_not_ne (fun hu => cl6 a5 hu p2)
    let p4 := fun hu => cl166 p3 hu
    let p5 := of_not_ne (fun hu => cl70 hu p4 a6)
    let p6 := fun hu => cl276 hu p5
    let p7 := fun hu => cl169 p3 hu
    let p8 := of_not_ne (fun hu => cl74 a2 p7 hu)
    let p9 := fun hu => cl281 hu p8
    let p10 := of_not_ne (fun hu => cl54 p6 hu p9)
    let p11 := fun hu => cl286 p10 hu
    let p12 := fun hu => cl456 a3 hu
    let p13 := of_not_ne (fun hu => cl142 hu p11 p12)
    let p14 := fun hu => cl231 hu p13
    let p15 := fun hu => cl283 p10 hu
    let p16 := fun hu => cl441 hu p4 a7 a9
    let p17 := of_not_ne (fun hu => cl134 p16 a8 hu)
    let p18 := fun hu => cl353 hu p17
    let p19 := of_not_ne (fun hu => cl114 hu p15 p18)
    let p20 := fun hu => cl321 hu p19
    let p21 := fun hu => cl319 hu a0
    let p22 := of_not_ne (fun hu => cl86 p20 p21 hu)
    let p23 := fun hu => cl311 hu p22
    let p24 := of_not_ne (fun hu => cl78 a4 hu p23)
    let p25 := fun hu => cl223 hu p24
    let p26 := fun hu => cl363 hu p13
    let p27 := fun hu => cl308 p8 hu
    let p28 := of_not_ne (fun hu => cl130 p26 hu p27)
    let p29 := fun hu => cl355 hu p28
    let p30 := of_not_ne (fun hu => cl118 a3 p29 hu)
    let p31 := fun hu => cl230 hu p30
    cl30 p14 p25 p31
  have cl491 : col 29 ≠ 0 → col 0 = 2 → col 4 = 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl486 hu a0 a1 a2 a3
    let p1 := fun hu => cl476 hu a1 a2 a3
    let p2 := fun hu => cl161 a1 hu
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl158 a1 hu
    let p5 := fun hu => cl4 hu a1
    let p6 := fun hu => cl199 a2 hu
    let p7 := fun hu => cl487 hu p0 a0 p3 p4 p5 p6 a3
    let p8 := fun hu => cl348 hu p3
    let p9 := fun hu => cl378 hu
    let p10 := fun hu => cl374 hu
    let p11 := fun hu => cl196 a2 hu
    let p12 := of_not_ne (fun hu => cl66 p10 p11 hu)
    let p13 := fun hu => cl302 p12 hu
    let p14 := of_not_ne (fun hu => cl122 hu p9 p13)
    let p15 := fun hu => cl291 hu p14
    let p16 := fun hu => cl193 a2 hu
    let p17 := of_not_ne (fun hu => cl58 p15 p16 hu)
    let p18 := fun hu => cl449 hu a3 p6
    let p19 := of_not_ne (fun hu => cl489 hu p7 p0 a0 p8 p17 p18 p6)
    let p20 := fun hu => cl186 hu p19
    let p21 := fun hu => cl312 hu p3
    let p22 := fun hu => cl171 hu p3
    let p23 := fun hu => cl490 hu p20 p0 a0 p21 p22 p4 p5 p6 a3
    let p24 := of_not_ne (fun hu => cl429 p3 p20 hu p23)
    let p25 := fun hu => cl170 p24 hu
    let p26 := of_not_ne (fun hu => cl106 p8 p23 hu)
    let p27 := fun hu => cl191 hu p26
    let p28 := fun hu => cl320 hu p26
    let p29 := of_not_ne (fun hu => cl472 p0 p25 p27 p28 hu a0 p23 p18 p6)
    let p30 := fun hu => cl33 hu p29
    let p31 := fun hu => cl482 hu p30 p17
    let p32 := of_not_ne (fun hu => cl86 hu p31 p28)
    let p33 := fun hu => cl267 hu p19
    let p34 := fun hu => cl448 hu p27 p7 p33
    let p35 := fun hu => cl335 hu p26
    let p36 := fun hu => cl452 hu p34 p35
    let p37 := of_not_ne (fun hu => cl46 hu p36 p18)
    let p38 := fun hu => cl261 p37 hu
    let p39 := of_not_ne (fun hu => cl94 p38 hu p35)
    let p40 := fun hu => cl337 p39 hu
    let p41 := fun hu => cl264 p37 hu
    let p42 := of_not_ne (fun hu => cl134 p41 p6 hu)
    let p43 := fun hu => cl353 hu p42
    let p44 := of_not_ne (fun hu => cl114 hu p40 p43)
    cl321 p32 p44
  have cl492 : col 26 = 2 → col 28 ≠ 2 → col 22 ≠ 2 → col 21 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl320 hu a0
    let p1 := of_not_ne (fun hu => cl86 hu a3 p0)
    let p2 := fun hu => cl321 p1 hu
    let p3 := of_not_ne (fun hu => cl477 a0 hu a2 a4)
    let p4 := fun hu => cl337 p3 hu
    cl114 p2 p4 a1
  have cl493 : col 3 = 0 → col 9 ≠ 2 → col 23 ≠ 1 → col 3 ≠ 1 → col 22 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl186 a0 hu
    let p2 := fun hu => cl478 hu a4 p1
    let p3 := fun hu => cl479 hu p2 a3 p1
    let p4 := of_not_ne (fun hu => cl26 p0 hu p3)
    let p5 := fun hu => cl183 a0 hu
    let p6 := of_not_ne (fun hu => cl38 p5 hu a1)
    cl211 p4 p6
  have cl494 : col 15 ≠ 0 → col 15 ≠ 2 → col 23 ≠ 1 → col 3 ≠ 1 → col 22 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl478 hu a4 a0
    let p1 := of_not_ne (fun hu => cl62 a0 hu a1)
    let p2 := fun hu => cl268 hu p1
    cl484 p0 a2 p2 a3 a0 a5
  have cl495 : col 0 = 2 → col 4 = 1 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl476 hu a0 a1 a2
    let p1 := fun hu => cl161 a0 hu
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl315 hu p2
    let p4 := of_not_ne (fun hu => cl491 hu a0 a1 a2)
    let p5 := of_not_ne (fun hu => cl382 p4 p3 a2 hu)
    let p6 := fun hu => cl227 p5 hu
    let p7 := of_not_ne (fun hu => cl82 p3 hu p6)
    let p8 := fun hu => cl259 hu p7
    let p9 := fun hu => cl199 a1 hu
    let p10 := fun hu => cl449 hu a2 p9
    let p11 := of_not_ne (fun hu => cl46 hu p8 p10)
    let p12 := fun hu => cl261 p11 hu
    let p13 := fun hu => cl348 hu p2
    let p14 := fun hu => cl264 p11 hu
    let p15 := of_not_ne (fun hu => cl134 p14 p9 hu)
    let p16 := fun hu => cl353 hu p15
    let p17 := fun hu => cl237 hu p4
    let p18 := fun hu => cl375 hu
    let p19 := of_not_ne (fun hu => cl34 p17 p18 hu)
    let p20 := fun hu => cl236 p19 hu
    let p21 := fun hu => cl312 hu p2
    let p22 := fun hu => cl224 p5 hu
    let p23 := of_not_ne (fun hu => cl78 p21 hu p22)
    let p24 := fun hu => cl310 p23 hu
    let p25 := fun hu => cl492 hu p16 p20 p24 p10
    let p26 := of_not_ne (fun hu => cl106 p13 hu p25)
    let p27 := fun hu => cl334 hu p26
    let p28 := of_not_ne (fun hu => cl94 p12 p27 hu)
    let p29 := fun hu => cl248 hu p28
    let p30 := fun hu => cl190 hu p26
    let p31 := fun hu => cl493 hu p29 p27 p30 p20 p10
    let p32 := of_not_ne (fun hu => cl14 p31 p30 hu)
    let p33 := fun hu => cl188 p32 hu
    let p34 := of_not_ne (fun hu => cl494 hu p33 p27 p30 p20 p10)
    let p35 := fun hu => cl294 p34 hu
    let p36 := fun hu => cl171 hu p2
    let p37 := fun hu => cl164 hu p32
    let p38 := of_not_ne (fun hu => cl6 p36 hu p37)
    let p39 := fun hu => cl169 p38 hu
    let p40 := of_not_ne (fun hu => cl74 p35 p39 hu)
    let p41 := fun hu => cl297 p34 hu
    let p42 := of_not_ne (fun hu => cl400 p4 p41 hu)
    cl308 p40 p42
  have cl496 : col 13 = 1 → col 28 ≠ 2 → col 17 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl283 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a1)
    let p2 := fun hu => cl351 p1 hu
    let p3 := fun hu => cl277 a0 hu
    let p4 := of_not_ne (fun hu => cl70 a2 p3 hu)
    let p5 := fun hu => cl305 p4 hu
    cl134 p2 a3 p5
  have cl497 : col 26 = 1 → col 7 ≠ 2 → col 29 ≠ 0 → col 19 ≠ 1 → col 27 ≠ 0 → col 17 ≠ 0 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl349 a0 hu
    let p1 := of_not_ne (fun hu => cl110 a4 p0 hu)
    let p2 := fun hu => cl314 hu p1
    let p3 := of_not_ne (fun hu => cl78 hu a3 p2)
    let p4 := fun hu => cl222 hu p3
    let p5 := of_not_ne (fun hu => cl30 p4 hu a1)
    let p6 := fun hu => cl232 p5 hu
    let p7 := fun hu => cl456 a2 hu
    let p8 := of_not_ne (fun hu => cl142 hu p6 p7)
    let p9 := fun hu => cl363 hu p8
    let p10 := fun hu => cl229 p5 hu
    let p11 := of_not_ne (fun hu => cl118 a2 p10 hu)
    let p12 := fun hu => cl356 p11 hu
    let p13 := of_not_ne (fun hu => cl130 p9 hu p12)
    let p14 := fun hu => cl307 hu p13
    let p15 := fun hu => cl285 hu p8
    let p16 := fun hu => cl309 p3 hu
    let p17 := fun hu => cl319 hu a0
    let p18 := of_not_ne (fun hu => cl86 p16 p17 hu)
    let p19 := fun hu => cl323 p18 hu
    let p20 := fun hu => cl496 hu p19 a5 a6
    let p21 := of_not_ne (fun hu => cl54 p15 p20 hu)
    let p22 := fun hu => cl281 p21 hu
    let p23 := of_not_ne (fun hu => cl74 hu p14 p22)
    let p24 := fun hu => cl168 hu p23
    let p25 := fun hu => cl278 p21 hu
    let p26 := of_not_ne (fun hu => cl70 a5 hu p25)
    let p27 := fun hu => cl166 hu p26
    let p28 := fun hu => cl173 hu p1
    cl6 p24 p27 p28
  have cl498 : col 21 = 2 → col 13 ≠ 1 → col 26 ≠ 1 → col 7 ≠ 2 → col 29 ≠ 0 → col 19 ≠ 1 → col 17 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl320 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu a2 p0)
    let p2 := fun hu => cl189 hu p1
    let p3 := fun hu => cl311 hu a0
    let p4 := of_not_ne (fun hu => cl78 hu a5 p3)
    let p5 := fun hu => cl222 hu p4
    let p6 := of_not_ne (fun hu => cl30 p5 hu a3)
    let p7 := fun hu => cl232 p6 hu
    let p8 := fun hu => cl326 a0 hu
    let p9 := of_not_ne (fun hu => cl142 hu p7 p8)
    let p10 := fun hu => cl363 hu p9
    let p11 := fun hu => cl229 p6 hu
    let p12 := of_not_ne (fun hu => cl118 a4 p11 hu)
    let p13 := fun hu => cl356 p12 hu
    let p14 := of_not_ne (fun hu => cl130 p10 hu p13)
    let p15 := fun hu => cl307 hu p14
    let p16 := fun hu => cl285 hu p9
    let p17 := of_not_ne (fun hu => cl54 p16 a1 hu)
    let p18 := fun hu => cl281 p17 hu
    let p19 := of_not_ne (fun hu => cl74 hu p15 p18)
    let p20 := fun hu => cl278 p17 hu
    let p21 := of_not_ne (fun hu => cl70 a6 hu p20)
    let p22 := fun hu => cl166 hu p21
    let p23 := of_not_ne (fun hu => cl465 p19 hu p13 a4 p22)
    let p24 := fun hu => cl184 hu p23
    let p25 := fun hu => cl168 hu p19
    let p26 := of_not_ne (fun hu => cl6 p25 p22 hu)
    let p27 := fun hu => cl164 p26 hu
    cl14 p2 p24 p27
  have cl499 : col 32 ≠ 2 → col 3 ≠ 2 → col 23 ≠ 1 → col 18 = 0 → col 21 ≠ 2 → col 13 ≠ 1 → col 26 ≠ 1 → col 29 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl433 a3 hu a7 a0)
    let p1 := fun hu => cl187 hu p0
    let p2 := of_not_ne (fun hu => cl14 hu p1 a1)
    let p3 := fun hu => cl189 p2 hu
    let p4 := of_not_ne (fun hu => cl106 p3 a6 hu)
    let p5 := fun hu => cl335 hu p4
    let p6 := of_not_ne (fun hu => cl94 hu a2 p5)
    let p7 := fun hu => cl306 a3 hu
    let p8 := of_not_ne (fun hu => cl130 p7 hu a0)
    let p9 := fun hu => cl364 p8 hu
    let p10 := fun hu => cl456 a7 hu
    let p11 := of_not_ne (fun hu => cl142 hu p9 p10)
    let p12 := fun hu => cl324 hu p11
    let p13 := of_not_ne (fun hu => cl86 p12 hu a4)
    let p14 := of_not_ne (fun hu => cl470 p13 hu a5)
    cl336 p6 p14
  have cl500 : col 18 = 0 → col 1 ≠ 1 → col 21 ≠ 2 → col 13 ≠ 1 → col 28 ≠ 2 → col 26 ≠ 1 → col 7 ≠ 2 → col 29 ≠ 0 → col 14 = 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl473 hu a4 a0 a2 a6 a7 a1
    let p1 := fun hu => cl168 hu a0
    let p2 := of_not_ne (fun hu => cl6 p1 a1 hu)
    let p3 := fun hu => cl164 p2 hu
    let p4 := of_not_ne (fun hu => cl499 hu p3 p0 a0 a2 a3 a5 a7)
    let p5 := fun hu => cl332 hu p4
    let p6 := fun hu => cl477 hu p0 p5 a9
    let p7 := of_not_ne (fun hu => cl106 hu a5 p6)
    let p8 := fun hu => cl318 hu p7
    let p9 := fun hu => cl356 hu p4
    let p10 := of_not_ne (fun hu => cl118 a7 hu p9)
    let p11 := fun hu => cl229 hu p10
    let p12 := fun hu => cl482 hu p11 a8
    cl86 p8 p12 a2
  have cl501 : col 17 ≠ 2 → col 21 ≠ 2 → col 28 ≠ 2 → col 26 ≠ 1 → col 7 ≠ 2 → col 29 ≠ 0 → col 27 ≠ 0 → col 17 ≠ 0 → col 14 = 2 → col 11 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => cl70 a7 hu a0)
    let p1 := fun hu => cl277 hu p0
    let p2 := fun hu => cl166 hu p0
    let p3 := fun hu => cl500 hu p2 a1 p1 a2 a3 a4 a5 a8 a9
    let p4 := fun hu => cl467 hu p1 p3 a1 a4 a5
    let p5 := fun hu => cl470 hu p4 p1
    let p6 := of_not_ne (fun hu => cl86 hu p5 a1)
    let p7 := fun hu => cl318 p6 hu
    let p8 := of_not_ne (fun hu => cl106 p7 a3 hu)
    let p9 := fun hu => cl191 hu p8
    let p10 := of_not_ne (fun hu => cl472 p3 hu p9 a1 a4 a5 a3 a9 a10)
    let p11 := fun hu => cl170 hu p10
    let p12 := fun hu => cl350 p8 hu
    let p13 := of_not_ne (fun hu => cl110 a6 hu p12)
    cl468 p7 p4 p11 p13 a9 a10
  have cl502 : col 28 ≠ 2 → col 19 ≠ 1 → col 27 ≠ 0 → col 17 ≠ 0 → col 14 = 2 → col 11 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl496 hu a0 a3 a6
    let p1 := fun hu => cl462 hu a1 a4
    let p2 := fun hu => cl461 hu a1 a4
    let p3 := fun hu => cl497 hu p1 p2 a1 a2 a3 a6
    let p4 := fun hu => cl498 hu p0 p3 p1 p2 a1 a3
    let p5 := of_not_ne (fun hu => cl501 hu p4 a0 p3 p1 p2 a2 a3 a4 a5 a6)
    let p6 := fun hu => cl278 hu p5
    let p7 := of_not_ne (fun hu => cl54 hu p0 p6)
    let p8 := fun hu => cl282 p7 hu
    let p9 := fun hu => cl470 hu p8 p0
    let p10 := of_not_ne (fun hu => cl86 hu p9 p4)
    let p11 := fun hu => cl309 hu p10
    let p12 := of_not_ne (fun hu => cl78 p11 a1 hu)
    let p13 := fun hu => cl318 p10 hu
    let p14 := fun hu => cl167 hu p5
    let p15 := fun hu => cl468 p13 p8 p14 hu a5 a6
    let p16 := of_not_ne (fun hu => cl110 a2 p15 hu)
    cl314 p12 p16
  have cl503 : col 4 = 1 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl151 hu a0
    let p1 := fun hu => cl495 hu a0 a1
    let p2 := of_not_ne (fun hu => cl2 hu p0 p1)
    let p3 := fun hu => cl159 p2 hu
    let p4 := fun hu => cl199 a0 hu
    let p5 := fun hu => cl153 p2 hu
    let p6 := fun hu => cl378 hu
    let p7 := fun hu => cl374 hu
    let p8 := fun hu => cl196 a0 hu
    let p9 := of_not_ne (fun hu => cl66 p7 p8 hu)
    let p10 := fun hu => cl302 p9 hu
    let p11 := of_not_ne (fun hu => cl122 hu p6 p10)
    let p12 := fun hu => cl291 hu p11
    let p13 := fun hu => cl193 a0 hu
    let p14 := of_not_ne (fun hu => cl58 p12 p13 hu)
    let p15 := fun hu => cl206 hu p14
    let p16 := of_not_ne (fun hu => cl22 p5 hu p15)
    let p17 := fun hu => cl208 p16 hu
    let p18 := fun hu => cl156 p2 hu
    let p19 := fun hu => cl449 hu a1 p4
    let p20 := of_not_ne (fun hu => cl502 hu p17 p3 p18 p14 p19 p4)
    let p21 := fun hu => cl353 p20 hu
    let p22 := of_not_ne (fun hu => cl134 hu p4 p21)
    let p23 := fun hu => cl264 hu p22
    let p24 := of_not_ne (fun hu => cl46 p23 hu p19)
    let p25 := fun hu => cl262 p24 hu
    let p26 := fun hu => cl338 hu p20
    let p27 := of_not_ne (fun hu => cl94 hu p25 p26)
    let p28 := fun hu => cl333 p27 hu
    let p29 := fun hu => cl462 hu p17 p14
    let p30 := fun hu => cl461 hu p17 p14
    let p31 := fun hu => cl497 hu p29 p30 p17 p3 p18 p4
    let p32 := of_not_ne (fun hu => cl106 p28 p31 hu)
    let p33 := fun hu => cl350 p32 hu
    let p34 := of_not_ne (fun hu => cl110 p3 hu p33)
    let p35 := of_not_ne (fun hu => cl452 p24 hu p26)
    let p36 := fun hu => cl184 hu p35
    let p37 := fun hu => cl41 p35 hu
    let p38 := fun hu => cl191 hu p32
    let p39 := fun hu => cl380 hu
    let p40 := fun hu => cl373 hu
    let p41 := fun hu => cl214 hu p24
    let p42 := of_not_ne (fun hu => cl26 p40 p41 hu)
    let p43 := fun hu => cl218 p42 hu
    let p44 := of_not_ne (fun hu => cl138 hu p39 p43)
    let p45 := fun hu => cl273 hu p44
    let p46 := of_not_ne (fun hu => cl448 p35 p38 hu p45)
    let p47 := fun hu => cl295 p46 hu
    let p48 := of_not_ne (fun hu => cl14 hu p36 p38)
    let p49 := fun hu => cl162 hu p48
    let p50 := fun hu => cl284 hu p20
    let p51 := fun hu => cl423 hu p47 p49 p50
    let p52 := fun hu => cl436 hu p21 p26 p36 p37 p51
    cl440 p34 p36 p52 p28
  have cl504 : col 29 ≠ 0 → col 21 ≠ 2 → col 7 ≠ 2 → col 27 = 1 → col 26 ≠ 1 → col 17 = 1 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl503 hu a7
    let p1 := of_not_ne (fun hu => cl18 hu p0 a7)
    let p2 := fun hu => cl198 p1 hu
    let p3 := of_not_ne (fun hu => cl134 p2 a6 hu)
    let p4 := fun hu => cl353 hu p3
    let p5 := fun hu => cl73 a5 hu
    let p6 := fun hu => cl449 hu a7 a6
    let p7 := of_not_ne (fun hu => cl469 hu a1 a2 a0 a3 p5 p6 a6)
    let p8 := fun hu => cl170 p7 hu
    let p9 := fun hu => cl164 p7 hu
    let p10 := of_not_ne (fun hu => cl472 hu p8 p9 a1 a2 a0 a4 p6 a6)
    let p11 := fun hu => cl166 hu a5
    let p12 := fun hu => cl473 hu p4 p10 a1 a2 a0 p11
    let p13 := fun hu => cl279 hu p10
    let p14 := fun hu => cl75 p10 hu
    let p15 := fun hu => cl150 hu p1
    let p16 := fun hu => cl157 hu a5
    let p17 := of_not_ne (fun hu => cl2 p15 p16 hu)
    let p18 := of_not_ne (fun hu => cl475 hu p12 p13 p14 a1 a2 a0 a4 p11 p17 a6 a7)
    let p19 := of_not_ne (fun hu => cl480 p18 p10 hu p6)
    cl318 p18 p19
  have cl505 : col 27 ≠ 0 → col 19 ≠ 1 → col 26 ≠ 1 → col 17 ≠ 0 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl503 hu a5
    let p1 := of_not_ne (fun hu => cl18 hu p0 a5)
    let p2 := fun hu => cl198 p1 hu
    let p3 := of_not_ne (fun hu => cl134 p2 a4 hu)
    let p4 := fun hu => cl353 hu p3
    let p5 := fun hu => cl449 hu a5 a4
    let p6 := fun hu => cl502 p4 a1 a0 a3 hu p5 a4
    let p7 := fun hu => cl150 hu p1
    let p8 := fun hu => cl305 hu p3
    let p9 := of_not_ne (fun hu => cl70 a3 hu p8)
    let p10 := fun hu => cl157 hu p9
    let p11 := of_not_ne (fun hu => cl2 p7 p10 hu)
    let p12 := fun hu => cl161 p11 hu
    let p13 := of_not_ne (fun hu => cl381 p1 p6 hu p12 a1)
    let p14 := fun hu => cl201 p13 hu
    let p15 := fun hu => cl207 p13 hu
    let p16 := of_not_ne (fun hu => cl78 p15 a1 hu)
    let p17 := fun hu => cl311 p16 hu
    let p18 := fun hu => cl224 hu p16
    let p19 := of_not_ne (fun hu => cl110 a0 hu p12)
    let p20 := of_not_ne (fun hu => cl504 hu p17 p18 p19 a2 p9 a4 a5)
    let p21 := fun hu => cl228 hu p20
    let p22 := of_not_ne (fun hu => cl30 p21 hu p18)
    let p23 := fun hu => cl220 p22 hu
    let p24 := fun hu => cl339 hu p20
    let p25 := fun hu => cl376 hu
    let p26 := of_not_ne (fun hu => cl98 p24 p25 hu)
    let p27 := fun hu => cl251 hu p26
    cl42 p14 p23 p27
  have cl506 : col 19 ≠ 1 → col 26 ≠ 1 → col 17 ≠ 0 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl505 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl348 hu p0
    let p2 := of_not_ne (fun hu => cl106 p1 a1 hu)
    let p3 := fun hu => cl503 hu a4
    let p4 := of_not_ne (fun hu => cl18 hu p3 a4)
    let p5 := fun hu => cl198 p4 hu
    let p6 := of_not_ne (fun hu => cl134 p5 a3 hu)
    let p7 := fun hu => cl353 hu p6
    let p8 := fun hu => cl171 hu p0
    let p9 := fun hu => cl305 hu p6
    let p10 := of_not_ne (fun hu => cl70 a2 hu p9)
    let p11 := fun hu => cl166 hu p10
    let p12 := of_not_ne (fun hu => cl6 p8 p11 hu)
    let p13 := fun hu => cl170 p12 hu
    let p14 := fun hu => cl191 hu p2
    let p15 := fun hu => cl312 hu p0
    let p16 := of_not_ne (fun hu => cl78 p15 a0 hu)
    let p17 := fun hu => cl311 p16 hu
    let p18 := fun hu => cl224 hu p16
    let p19 := fun hu => cl315 hu p0
    let p20 := fun hu => cl382 hu p19 a4 p18
    let p21 := fun hu => cl449 hu a4 a3
    let p22 := of_not_ne (fun hu => cl472 hu p13 p14 p17 p18 p20 a1 p21 a3)
    let p23 := fun hu => cl473 hu p7 p22 p17 p18 p20 p11
    let p24 := of_not_ne (fun hu => cl477 p2 p23 hu p21)
    let p25 := fun hu => cl496 hu p7 a2 a3
    let p26 := of_not_ne (fun hu => cl499 hu p14 p23 p22 p17 p25 a1 p20)
    cl332 p24 p26
  have cl507 : col 26 ≠ 1 → col 17 ≠ 0 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl506 hu a0 a1 a2 a3)
    let p1 := fun hu => cl313 p0 hu
    let p2 := fun hu => cl503 hu a3
    let p3 := of_not_ne (fun hu => cl18 hu p2 a3)
    let p4 := fun hu => cl150 hu p3
    let p5 := fun hu => cl198 p3 hu
    let p6 := of_not_ne (fun hu => cl134 p5 a2 hu)
    let p7 := fun hu => cl305 hu p6
    let p8 := of_not_ne (fun hu => cl70 a1 hu p7)
    let p9 := fun hu => cl157 hu p8
    let p10 := of_not_ne (fun hu => cl2 p4 p9 hu)
    let p11 := fun hu => cl161 p10 hu
    let p12 := of_not_ne (fun hu => cl110 hu p1 p11)
    let p13 := fun hu => cl171 hu p12
    let p14 := fun hu => cl166 hu p8
    let p15 := of_not_ne (fun hu => cl6 p13 p14 hu)
    let p16 := fun hu => cl164 p15 hu
    let p17 := fun hu => cl310 p0 hu
    let p18 := fun hu => cl348 hu p12
    let p19 := of_not_ne (fun hu => cl106 p18 a0 hu)
    let p20 := fun hu => cl320 hu p19
    let p21 := of_not_ne (fun hu => cl86 hu p17 p20)
    let p22 := fun hu => cl449 hu a3 a2
    let p23 := fun hu => cl480 p21 hu p18 p22
    let p24 := fun hu => cl353 hu p6
    let p25 := of_not_ne (fun hu => cl492 p19 p24 hu p17 p22)
    let p26 := fun hu => cl92 hu p25
    let p27 := fun hu => cl332 p25 hu
    let p28 := fun hu => cl400 hu p26 p27
    let p29 := fun hu => cl487 hu p23 p28 p12 p7 p4 a2 a3
    let p30 := fun hu => cl299 hu p25
    let p31 := of_not_ne (fun hu => cl62 hu p29 p30)
    let p32 := fun hu => cl267 hu p31
    let p33 := fun hu => cl448 hu p16 p29 p32
    let p34 := fun hu => cl335 hu p19
    let p35 := fun hu => cl452 hu p33 p34
    let p36 := of_not_ne (fun hu => cl46 hu p35 p22)
    let p37 := fun hu => cl321 p21 hu
    let p38 := of_not_ne (fun hu => cl114 p37 hu p24)
    let p39 := fun hu => cl337 hu p38
    let p40 := of_not_ne (fun hu => cl94 hu p39 p34)
    cl261 p36 p40
  have cl508 : col 15 = 2 → col 15 ≠ 0 → col 26 = 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl269 hu a0
    let p2 := fun hu => cl190 hu a2
    let p3 := fun hu => cl479 hu p1 p2 a1
    let p4 := of_not_ne (fun hu => cl26 p0 hu p3)
    let p5 := of_not_ne (fun hu => cl481 a2 hu a0 a1 a3)
    cl211 p4 p5
  have cl509 : col 29 ≠ 0 → col 17 ≠ 0 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl507 hu a1 a2 a3)
    let p1 := fun hu => cl190 hu p0
    let p2 := fun hu => cl349 p0 hu
    let p3 := fun hu => cl503 hu a3
    let p4 := of_not_ne (fun hu => cl18 hu p3 a3)
    let p5 := fun hu => cl150 hu p4
    let p6 := fun hu => cl198 p4 hu
    let p7 := of_not_ne (fun hu => cl134 p6 a2 hu)
    let p8 := fun hu => cl305 hu p7
    let p9 := of_not_ne (fun hu => cl70 a1 hu p8)
    let p10 := fun hu => cl157 hu p9
    let p11 := of_not_ne (fun hu => cl2 p5 p10 hu)
    let p12 := fun hu => cl161 p11 hu
    let p13 := of_not_ne (fun hu => cl110 hu p2 p12)
    let p14 := fun hu => cl171 hu p13
    let p15 := fun hu => cl166 hu p9
    let p16 := of_not_ne (fun hu => cl6 p14 p15 hu)
    let p17 := fun hu => cl164 p16 hu
    let p18 := of_not_ne (fun hu => cl14 hu p1 p17)
    let p19 := fun hu => cl186 p18 hu
    let p20 := fun hu => cl449 hu a3 a2
    let p21 := fun hu => cl508 hu p19 p0 p20
    let p22 := of_not_ne (fun hu => cl62 p19 hu p21)
    let p23 := of_not_ne (fun hu => cl487 p22 hu a0 p13 p8 p5 a2 a3)
    let p24 := fun hu => cl107 hu p0
    let p25 := fun hu => cl480 hu p23 p24 p20
    let p26 := fun hu => cl319 hu p0
    let p27 := fun hu => cl268 hu p22
    let p28 := fun hu => cl306 p23 hu
    let p29 := fun hu => cl485 hu p27 p1 p28 p19 a0 p13 p20
    cl86 p25 p26 p29
  have cl510 : col 17 ≠ 0 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl507 hu a0 a1 a2)
    let p1 := fun hu => cl190 hu p0
    let p2 := fun hu => cl349 p0 hu
    let p3 := fun hu => cl503 hu a2
    let p4 := of_not_ne (fun hu => cl18 hu p3 a2)
    let p5 := fun hu => cl150 hu p4
    let p6 := fun hu => cl198 p4 hu
    let p7 := of_not_ne (fun hu => cl134 p6 a1 hu)
    let p8 := fun hu => cl305 hu p7
    let p9 := of_not_ne (fun hu => cl70 a0 hu p8)
    let p10 := fun hu => cl157 hu p9
    let p11 := of_not_ne (fun hu => cl2 p5 p10 hu)
    let p12 := fun hu => cl161 p11 hu
    let p13 := of_not_ne (fun hu => cl110 hu p2 p12)
    let p14 := fun hu => cl171 hu p13
    let p15 := fun hu => cl166 hu p9
    let p16 := of_not_ne (fun hu => cl6 p14 p15 hu)
    let p17 := fun hu => cl164 p16 hu
    let p18 := of_not_ne (fun hu => cl14 hu p1 p17)
    let p19 := fun hu => cl186 p18 hu
    let p20 := fun hu => cl334 hu p0
    let p21 := of_not_ne (fun hu => cl509 hu a0 a1 a2)
    let p22 := fun hu => cl237 hu p21
    let p23 := fun hu => cl375 hu
    let p24 := of_not_ne (fun hu => cl34 p22 p23 hu)
    let p25 := fun hu => cl236 p24 hu
    let p26 := fun hu => cl449 hu a2 a1
    let p27 := of_not_ne (fun hu => cl494 p19 hu p20 p1 p25 p26)
    cl508 p27 p19 p0 p26
  have cl511 : col 29 = 0 → col 27 = 0 → col 15 ≠ 0 → col 3 ≠ 1 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl348 hu a1
    let p1 := fun hu => cl503 hu a5
    let p2 := of_not_ne (fun hu => cl18 hu p1 a5)
    let p3 := fun hu => cl198 p2 hu
    let p4 := of_not_ne (fun hu => cl134 p3 a4 hu)
    let p5 := fun hu => cl353 hu p4
    let p6 := fun hu => cl237 hu a0
    let p7 := fun hu => cl375 hu
    let p8 := of_not_ne (fun hu => cl34 p6 p7 hu)
    let p9 := fun hu => cl236 p8 hu
    let p10 := fun hu => cl312 hu a1
    let p11 := fun hu => cl315 hu a1
    let p12 := of_not_ne (fun hu => cl382 a0 p11 a5 hu)
    let p13 := fun hu => cl224 p12 hu
    let p14 := of_not_ne (fun hu => cl78 p10 hu p13)
    let p15 := fun hu => cl310 p14 hu
    let p16 := fun hu => cl449 hu a5 a4
    let p17 := fun hu => cl492 hu p5 p9 p15 p16
    let p18 := of_not_ne (fun hu => cl106 p0 hu p17)
    let p19 := fun hu => cl373 hu
    let p20 := fun hu => cl478 hu p9 a2
    let p21 := fun hu => cl479 hu p20 a3 a2
    let p22 := of_not_ne (fun hu => cl26 p19 hu p21)
    let p23 := fun hu => cl211 p22 hu
    let p24 := fun hu => cl481 p18 p23 hu a2 p16
    let p25 := fun hu => cl334 hu p18
    cl494 a2 p24 p25 a3 p9 p16
  have cl512 : col 26 = 1 → col 27 = 0 → col 15 ≠ 0 → col 3 ≠ 1 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl449 hu a5 a4
    let p1 := fun hu => cl508 hu a2 a0 p0
    let p2 := of_not_ne (fun hu => cl62 a2 hu p1)
    let p3 := fun hu => cl511 hu a1 a2 a3 a4 a5
    let p4 := of_not_ne (fun hu => cl510 hu a4 a5)
    let p5 := fun hu => cl72 p4 hu
    let p6 := fun hu => cl159 hu a1
    let p7 := of_not_ne (fun hu => cl487 p2 hu p3 a1 p5 p6 a4 a5)
    let p8 := fun hu => cl107 hu a0
    let p9 := fun hu => cl480 hu p7 p8 p0
    let p10 := fun hu => cl319 hu a0
    let p11 := fun hu => cl268 hu p2
    let p12 := fun hu => cl306 p7 hu
    let p13 := fun hu => cl485 hu p11 a3 p12 a2 p3 a1 p0
    cl86 p9 p10 p13
  have cl513 : col 18 = 0 → col 23 ≠ 2 → col 21 ≠ 2 → col 29 ≠ 0 → col 27 = 0 → col 28 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl348 hu a4
    let p1 := fun hu => cl480 hu a0 p0 a6
    let p2 := of_not_ne (fun hu => cl86 p1 hu a2)
    let p3 := fun hu => cl322 p2 hu
    let p4 := of_not_ne (fun hu => cl114 hu p3 a5)
    let p5 := fun hu => cl336 hu p4
    let p6 := of_not_ne (fun hu => cl94 p5 hu a1)
    let p7 := fun hu => cl312 hu a4
    let p8 := fun hu => cl310 hu p2
    let p9 := of_not_ne (fun hu => cl78 p7 p8 hu)
    let p10 := fun hu => cl224 hu p9
    let p11 := of_not_ne (fun hu => cl473 p6 a5 a0 a2 p10 a3 hu)
    let p12 := fun hu => cl9 p11 hu
    let p13 := fun hu => cl262 hu p6
    let p14 := fun hu => cl319 p2 hu
    let p15 := fun hu => cl325 p2 hu
    let p16 := fun hu => cl456 a3 hu
    let p17 := of_not_ne (fun hu => cl142 hu p15 p16)
    let p18 := fun hu => cl231 hu p17
    let p19 := of_not_ne (fun hu => cl30 p18 hu p10)
    let p20 := fun hu => cl229 p19 hu
    let p21 := of_not_ne (fun hu => cl118 a3 p20 hu)
    let p22 := fun hu => cl356 p21 hu
    let p23 := fun hu => cl425 hu p12 p13 p14 a3 p22
    cl429 a4 p23 p12 p14
  have cl514 : col 27 = 0 → col 15 ≠ 0 → col 3 ≠ 1 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl312 hu a0
    let p1 := fun hu => cl348 hu a0
    let p2 := fun hu => cl512 hu a0 a1 a2 a3 a4
    let p3 := of_not_ne (fun hu => cl106 p1 p2 hu)
    let p4 := fun hu => cl503 hu a4
    let p5 := of_not_ne (fun hu => cl18 hu p4 a4)
    let p6 := fun hu => cl198 p5 hu
    let p7 := of_not_ne (fun hu => cl134 p6 a3 hu)
    let p8 := fun hu => cl353 hu p7
    let p9 := fun hu => cl335 hu p3
    let p10 := fun hu => cl320 hu p3
    let p11 := fun hu => cl511 hu a0 a1 a2 a3 a4
    let p12 := fun hu => cl449 hu a4 a3
    let p13 := fun hu => cl513 hu p9 p10 p11 a0 p8 p12
    let p14 := of_not_ne (fun hu => cl510 hu a3 a4)
    let p15 := fun hu => cl72 p14 hu
    let p16 := fun hu => cl159 hu a0
    let p17 := fun hu => cl487 hu p13 p11 a0 p15 p16 a3 a4
    let p18 := of_not_ne (fun hu => cl62 a1 p17 hu)
    let p19 := fun hu => cl299 p18 hu
    let p20 := of_not_ne (fun hu => cl492 p3 p8 p19 hu p12)
    let p21 := fun hu => cl310 hu p20
    let p22 := fun hu => cl296 p18 hu
    let p23 := fun hu => cl191 hu p3
    let p24 := of_not_ne (fun hu => cl472 p13 p22 p23 p10 hu p11 p2 p12 a3)
    let p25 := fun hu => cl224 p24 hu
    cl78 p0 p21 p25
  have cl515 : col 21 = 1 → col 26 ≠ 0 → col 29 ≠ 0 → col 27 ≠ 0 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl322 a0 hu
    let p1 := fun hu => cl503 hu a5
    let p2 := of_not_ne (fun hu => cl18 hu p1 a5)
    let p3 := fun hu => cl198 p2 hu
    let p4 := of_not_ne (fun hu => cl134 p3 a4 hu)
    let p5 := fun hu => cl353 hu p4
    let p6 := of_not_ne (fun hu => cl114 hu p0 p5)
    let p7 := fun hu => cl336 hu p6
    let p8 := fun hu => cl319 a0 hu
    let p9 := of_not_ne (fun hu => cl106 a1 p8 hu)
    let p10 := fun hu => cl335 hu p9
    let p11 := of_not_ne (fun hu => cl94 p7 hu p10)
    let p12 := of_not_ne (fun hu => cl510 hu a4 a5)
    let p13 := fun hu => cl165 hu p12
    let p14 := fun hu => cl191 hu p9
    let p15 := fun hu => cl310 hu a0
    let p16 := fun hu => cl89 a0 hu
    let p17 := fun hu => cl411 hu p14 a3 p15 p16
    let p18 := of_not_ne (fun hu => cl6 p13 p17 hu)
    let p19 := fun hu => cl170 p18 hu
    let p20 := fun hu => cl262 hu p11
    let p21 := fun hu => cl449 hu a5 a4
    let p22 := of_not_ne (fun hu => cl46 hu p20 p21)
    let p23 := fun hu => cl258 p22 hu
    let p24 := fun hu => cl350 p9 hu
    let p25 := of_not_ne (fun hu => cl110 a3 hu p24)
    let p26 := fun hu => cl316 hu p25
    let p27 := of_not_ne (fun hu => cl82 p23 p26 hu)
    let p28 := fun hu => cl227 hu p27
    let p29 := of_not_ne (fun hu => cl472 hu p19 p14 p16 p28 a2 p8 p21 a4)
    cl473 p11 p5 p29 p16 p28 a2 p17
  have cl516 : col 15 = 2 → col 21 ≠ 1 → col 26 ≠ 0 → col 15 ≠ 0 → col 28 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl508 a0 a3 hu a5
    let p1 := fun hu => cl299 a0 hu
    let p2 := fun hu => cl492 hu a4 p1 a1 a5
    cl106 a2 p0 p2
  have cl517 : col 21 = 0 → col 18 ≠ 1 → col 26 ≠ 0 → col 13 ≠ 0 → col 28 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl321 a0 hu
    let p1 := of_not_ne (fun hu => cl114 p0 hu a4)
    let p2 := fun hu => cl283 hu p1
    let p3 := fun hu => cl480 a0 hu a2 a5
    let p4 := of_not_ne (fun hu => cl74 p3 a1 hu)
    let p5 := fun hu => cl281 hu p4
    cl54 a3 p2 p5
  have cl518 : col 35 = 0 → col 32 ≠ 2 → col 27 = 2 → col 29 ≠ 0 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl231 hu a0
    let p1 := fun hu => cl363 hu a0
    let p2 := of_not_ne (fun hu => cl130 p1 hu a1)
    let p3 := fun hu => cl355 hu p2
    let p4 := of_not_ne (fun hu => cl118 a3 p3 hu)
    let p5 := fun hu => cl230 hu p4
    let p6 := of_not_ne (fun hu => cl30 p0 hu p5)
    let p7 := fun hu => cl223 p6 hu
    let p8 := of_not_ne (fun hu => cl401 a2 hu a4 p7)
    let p9 := fun hu => cl428 hu a3 p5
    let p10 := fun hu => cl220 p6 hu
    let p11 := of_not_ne (fun hu => cl42 p9 p10 hu)
    cl203 p8 p11
  have cl519 : col 26 = 1 → col 15 ≠ 2 → col 29 ≠ 0 → col 27 ≠ 0 → col 15 ≠ 0 → col 3 ≠ 1 → col 13 ≠ 0 → col 11 ≠ 2 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl334 hu a0
    let p1 := of_not_ne (fun hu => cl494 a4 a1 p0 a5 hu a7)
    let p2 := fun hu => cl332 p1 hu
    let p3 := fun hu => cl349 a0 hu
    let p4 := of_not_ne (fun hu => cl110 a3 p3 hu)
    let p5 := fun hu => cl518 hu p2 p4 a2 a8
    let p6 := fun hu => cl456 a2 hu
    let p7 := of_not_ne (fun hu => cl142 p5 hu p6)
    let p8 := fun hu => cl364 hu p7
    let p9 := of_not_ne (fun hu => cl130 hu p8 p2)
    let p10 := fun hu => cl306 hu p9
    let p11 := of_not_ne (fun hu => cl62 a4 hu a1)
    let p12 := fun hu => cl295 p11 hu
    let p13 := fun hu => cl286 hu p7
    let p14 := of_not_ne (fun hu => cl54 a6 p13 hu)
    let p15 := fun hu => cl281 p14 hu
    cl74 p10 p12 p15
  have cl520 : col 26 ≠ 0 → col 29 ≠ 0 → col 15 ≠ 0 → col 3 ≠ 1 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl514 hu a2 a3 a4 a5
    let p1 := fun hu => cl515 hu a0 a1 p0 a4 a5
    let p2 := fun hu => cl503 hu a5
    let p3 := of_not_ne (fun hu => cl18 hu p2 a5)
    let p4 := fun hu => cl198 p3 hu
    let p5 := of_not_ne (fun hu => cl134 p4 a4 hu)
    let p6 := fun hu => cl353 hu p5
    let p7 := fun hu => cl449 hu a5 a4
    let p8 := fun hu => cl516 hu p1 a0 a2 p6 p7
    let p9 := of_not_ne (fun hu => cl62 a2 hu p8)
    let p10 := fun hu => cl295 p9 hu
    let p11 := of_not_ne (fun hu => cl510 hu a4 a5)
    let p12 := fun hu => cl276 hu p11
    let p13 := fun hu => cl517 hu p10 a0 p12 p6 p7
    let p14 := fun hu => cl150 hu p3
    let p15 := fun hu => cl519 hu p8 a1 p0 a2 a3 p12 p7 p14
    let p16 := of_not_ne (fun hu => cl106 a0 p15 hu)
    let p17 := fun hu => cl320 hu p16
    cl86 p13 p1 p17
  have cl521 : col 29 ≠ 0 → col 15 ≠ 0 → col 3 ≠ 1 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl380 hu
    let p1 := of_not_ne (fun hu => cl520 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => cl189 hu p1
    let p3 := of_not_ne (fun hu => cl14 p2 a2 hu)
    let p4 := fun hu => cl404 p3 a1 hu
    let p5 := of_not_ne (fun hu => cl138 hu p0 p4)
    let p6 := fun hu => cl273 hu p5
    let p7 := fun hu => cl188 p3 hu
    let p8 := of_not_ne (fun hu => cl62 a1 hu p7)
    let p9 := fun hu => cl268 hu p8
    let p10 := of_not_ne (fun hu => cl50 p6 p9 hu)
    let p11 := of_not_ne (fun hu => cl478 p10 hu a1)
    let p12 := fun hu => cl332 p11 hu
    let p13 := fun hu => cl514 hu a1 a2 a3 a4
    let p14 := of_not_ne (fun hu => cl510 hu a3 a4)
    let p15 := fun hu => cl165 hu p14
    let p16 := fun hu => cl164 hu p3
    let p17 := of_not_ne (fun hu => cl6 p15 hu p16)
    let p18 := fun hu => cl172 p17 hu
    let p19 := of_not_ne (fun hu => cl110 p13 p18 hu)
    let p20 := fun hu => cl503 hu a4
    let p21 := of_not_ne (fun hu => cl18 hu p20 a4)
    let p22 := fun hu => cl150 hu p21
    let p23 := fun hu => cl518 hu p12 p19 a0 p22
    let p24 := fun hu => cl456 a0 hu
    let p25 := of_not_ne (fun hu => cl142 p23 hu p24)
    let p26 := fun hu => cl364 hu p25
    let p27 := of_not_ne (fun hu => cl130 hu p26 p12)
    let p28 := fun hu => cl306 hu p27
    let p29 := fun hu => cl169 p17 hu
    let p30 := fun hu => cl276 hu p14
    let p31 := fun hu => cl286 hu p25
    let p32 := of_not_ne (fun hu => cl54 p30 p31 hu)
    let p33 := fun hu => cl281 p32 hu
    cl74 p28 p29 p33
  have cl522 : col 3 = 2 → col 9 ≠ 1 → col 12 ≠ 2 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl185 a0 hu
    let p1 := of_not_ne (fun hu => cl38 hu a1 p0)
    let p2 := fun hu => cl243 p1 hu
    let p3 := fun hu => cl188 a0 hu
    let p4 := of_not_ne (fun hu => cl62 a3 hu p3)
    let p5 := fun hu => cl268 hu p4
    cl50 p2 p5 a2
  have cl523 : col 15 ≠ 0 → col 3 ≠ 1 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl373 hu
    let p1 := of_not_ne (fun hu => cl521 hu a0 a1 a2 a3)
    let p2 := fun hu => cl237 hu p1
    let p3 := fun hu => cl375 hu
    let p4 := of_not_ne (fun hu => cl34 p2 p3 hu)
    let p5 := fun hu => cl236 p4 hu
    let p6 := fun hu => cl478 hu p5 a0
    let p7 := fun hu => cl479 hu p6 a1 a0
    let p8 := of_not_ne (fun hu => cl26 p0 hu p7)
    let p9 := fun hu => cl211 p8 hu
    let p10 := fun hu => cl522 hu p9 p6 a0
    let p11 := of_not_ne (fun hu => cl14 hu a1 p10)
    let p12 := fun hu => cl189 p11 hu
    let p13 := fun hu => cl214 p8 hu
    let p14 := fun hu => cl449 hu a3 a2
    let p15 := of_not_ne (fun hu => cl46 hu p13 p14)
    let p16 := fun hu => cl261 p15 hu
    let p17 := fun hu => cl183 p11 hu
    let p18 := of_not_ne (fun hu => cl38 p17 p9 hu)
    let p19 := fun hu => cl248 p18 hu
    let p20 := of_not_ne (fun hu => cl94 p16 hu p19)
    let p21 := fun hu => cl334 p20 hu
    let p22 := of_not_ne (fun hu => cl106 p12 p21 hu)
    let p23 := fun hu => cl514 hu a0 a1 a2 a3
    let p24 := fun hu => cl258 p15 hu
    let p25 := of_not_ne (fun hu => cl382 p1 p24 a3 hu)
    let p26 := fun hu => cl227 p25 hu
    let p27 := of_not_ne (fun hu => cl82 p24 hu p26)
    let p28 := fun hu => cl316 p27 hu
    let p29 := of_not_ne (fun hu => cl110 p23 p28 hu)
    cl350 p22 p29
  have cl524 : col 3 ≠ 1 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl510 hu a1 a2)
    let p1 := fun hu => cl165 hu p0
    let p2 := of_not_ne (fun hu => cl523 hu a0 a1 a2)
    let p3 := fun hu => cl186 hu p2
    let p4 := of_not_ne (fun hu => cl14 p3 a0 hu)
    let p5 := fun hu => cl164 hu p4
    let p6 := of_not_ne (fun hu => cl6 p1 hu p5)
    let p7 := fun hu => cl172 p6 hu
    let p8 := fun hu => cl276 hu p0
    let p9 := fun hu => cl294 p2 hu
    let p10 := fun hu => cl169 p6 hu
    let p11 := of_not_ne (fun hu => cl74 p9 p10 hu)
    let p12 := fun hu => cl281 hu p11
    let p13 := of_not_ne (fun hu => cl54 p8 hu p12)
    let p14 := fun hu => cl286 p13 hu
    let p15 := fun hu => cl460 hu
    let p16 := of_not_ne (fun hu => cl142 hu p14 p15)
    let p17 := fun hu => cl308 p11 hu
    let p18 := fun hu => cl297 p2 hu
    let p19 := fun hu => cl400 hu p18 p17
    let p20 := fun hu => cl503 hu a2
    let p21 := of_not_ne (fun hu => cl18 hu p20 a2)
    let p22 := fun hu => cl150 hu p21
    let p23 := fun hu => cl518 p16 p17 hu p19 p22
    let p24 := of_not_ne (fun hu => cl110 hu p7 p23)
    let p25 := of_not_ne (fun hu => cl429 p24 p3 p5 hu)
    let p26 := fun hu => cl312 hu p24
    let p27 := fun hu => cl72 p0 hu
    cl490 p25 p3 p9 p19 p26 p1 p27 p22 a1 a2
  have cl525 : col 27 = 0 → col 18 ≠ 0 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl524 hu a2 a3)
    let p1 := fun hu => cl184 p0 hu
    let p2 := fun hu => cl348 hu a0
    let p3 := fun hu => cl190 p0 hu
    let p4 := of_not_ne (fun hu => cl106 p2 p3 hu)
    let p5 := fun hu => cl335 hu p4
    let p6 := fun hu => cl452 hu p1 p5
    let p7 := fun hu => cl449 hu a3 a2
    let p8 := of_not_ne (fun hu => cl46 hu p6 p7)
    let p9 := fun hu => cl261 p8 hu
    let p10 := of_not_ne (fun hu => cl94 p9 hu p5)
    let p11 := fun hu => cl337 p10 hu
    let p12 := fun hu => cl503 hu a3
    let p13 := of_not_ne (fun hu => cl18 hu p12 a3)
    let p14 := fun hu => cl198 p13 hu
    let p15 := of_not_ne (fun hu => cl134 p14 a2 hu)
    let p16 := fun hu => cl353 hu p15
    let p17 := of_not_ne (fun hu => cl114 hu p11 p16)
    let p18 := fun hu => cl15 hu p0
    let p19 := of_not_ne (fun hu => cl429 a0 p18 hu p3)
    let p20 := fun hu => cl170 p19 hu
    let p21 := of_not_ne (fun hu => cl74 a1 hu p20)
    let p22 := fun hu => cl280 hu p21
    let p23 := fun hu => cl320 hu p4
    let p24 := fun hu => cl312 hu a0
    let p25 := fun hu => cl321 hu p17
    let p26 := of_not_ne (fun hu => cl86 p25 hu p23)
    let p27 := fun hu => cl310 hu p26
    let p28 := of_not_ne (fun hu => cl78 p24 p27 hu)
    let p29 := fun hu => cl224 hu p28
    let p30 := fun hu => cl315 hu a0
    let p31 := fun hu => cl382 hu p30 a3 p29
    cl467 p17 p22 a1 p23 p29 p31
  have cl526 : col 19 = 2 → col 29 ≠ 0 → col 18 ≠ 0 → col 18 ≠ 2 → col 26 ≠ 1 → col 3 ≠ 2 → col 11 ≠ 2 → col 33 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl311 a0 hu
    let p1 := fun hu => cl224 hu a0
    cl472 a2 a3 a5 p0 p1 a1 a4 a6 a7
  have cl527 : col 29 ≠ 0 → col 18 ≠ 0 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl525 hu a1 a2 a3
    let p1 := of_not_ne (fun hu => cl510 hu a2 a3)
    let p2 := fun hu => cl165 hu p1
    let p3 := of_not_ne (fun hu => cl524 hu a2 a3)
    let p4 := fun hu => cl163 hu p3
    let p5 := of_not_ne (fun hu => cl6 p2 p4 hu)
    let p6 := fun hu => cl173 p5 hu
    let p7 := of_not_ne (fun hu => cl110 p0 hu p6)
    let p8 := fun hu => cl313 hu p7
    let p9 := fun hu => cl170 p5 hu
    let p10 := fun hu => cl190 p3 hu
    let p11 := fun hu => cl17 p3 hu
    let p12 := fun hu => cl449 hu a3 a2
    let p13 := fun hu => cl526 hu a0 a1 p9 p10 p11 p12 a2
    let p14 := of_not_ne (fun hu => cl78 hu p8 p13)
    let p15 := fun hu => cl503 hu a3
    let p16 := of_not_ne (fun hu => cl18 hu p15 a3)
    let p17 := fun hu => cl207 hu p14
    let p18 := of_not_ne (fun hu => cl381 p16 hu p17 p6 p8)
    let p19 := fun hu => cl462 hu p8 p18
    let p20 := fun hu => cl150 hu p16
    let p21 := fun hu => cl160 hu p7
    let p22 := of_not_ne (fun hu => cl2 p20 p21 hu)
    cl466 p14 p19 a0 p10 p4 p22 a2 a3
  have cl528 : col 18 ≠ 0 → col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl527 hu a0 a1 a2)
    let p1 := fun hu => cl228 hu p0
    let p2 := fun hu => cl503 hu a2
    let p3 := of_not_ne (fun hu => cl18 hu p2 a2)
    let p4 := fun hu => cl525 hu a0 a1 a2
    let p5 := of_not_ne (fun hu => cl510 hu a1 a2)
    let p6 := fun hu => cl165 hu p5
    let p7 := of_not_ne (fun hu => cl524 hu a1 a2)
    let p8 := fun hu => cl163 hu p7
    let p9 := of_not_ne (fun hu => cl6 p6 p8 hu)
    let p10 := fun hu => cl173 p9 hu
    let p11 := of_not_ne (fun hu => cl110 p4 hu p10)
    let p12 := fun hu => cl313 hu p11
    let p13 := fun hu => cl461 p0 p12 hu
    let p14 := of_not_ne (fun hu => cl381 p3 p13 hu p10 p12)
    let p15 := fun hu => cl201 p14 hu
    let p16 := fun hu => cl339 hu p0
    let p17 := fun hu => cl376 hu
    let p18 := of_not_ne (fun hu => cl98 p16 p17 hu)
    let p19 := fun hu => cl251 hu p18
    let p20 := of_not_ne (fun hu => cl42 p15 hu p19)
    let p21 := fun hu => cl220 hu p20
    let p22 := fun hu => cl207 p14 hu
    let p23 := of_not_ne (fun hu => cl78 p22 p12 hu)
    let p24 := fun hu => cl224 hu p23
    cl30 p1 p21 p24
  have cl529 : col 7 = 1 → col 29 = 0 → col 27 ≠ 2 → col 4 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl223 a0 hu
    let p1 := fun hu => cl461 a1 p0 hu
    let p2 := of_not_ne (fun hu => cl381 a3 p1 hu a2 p0)
    let p3 := fun hu => cl220 a0 hu
    let p4 := fun hu => cl339 hu a1
    let p5 := fun hu => cl376 hu
    let p6 := of_not_ne (fun hu => cl98 p4 p5 hu)
    let p7 := fun hu => cl251 hu p6
    let p8 := of_not_ne (fun hu => cl42 hu p3 p7)
    cl201 p2 p8
  have cl530 : col 19 = 1 → col 15 = 2 → col 15 ≠ 0 → col 27 ≠ 2 → col 28 ≠ 2 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl310 a0 hu
    let p1 := of_not_ne (fun hu => cl516 a1 p0 hu a2 a4 a5)
    let p2 := fun hu => cl313 a0 hu
    let p3 := of_not_ne (fun hu => cl110 hu p2 a3)
    cl348 p1 p3
  have cl531 : col 29 = 0 → col 19 ≠ 1 → col 27 ≠ 2 → col 4 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl461 a0 a1 hu
    let p1 := of_not_ne (fun hu => cl381 a3 p0 hu a2 a1)
    let p2 := fun hu => cl228 hu a0
    let p3 := fun hu => cl529 hu a0 a2 a3
    let p4 := of_not_ne (fun hu => cl30 p2 p3 hu)
    let p5 := fun hu => cl224 p4 hu
    let p6 := of_not_ne (fun hu => cl78 hu a1 p5)
    cl207 p1 p6
  have cl532 : col 19 = 0 → col 7 ≠ 1 → col 19 ≠ 1 → col 27 ≠ 2 → col 4 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl222 hu a0
    let p1 := fun hu => cl207 hu a0
    let p2 := of_not_ne (fun hu => cl381 a4 hu p1 a3 a2)
    let p3 := fun hu => cl462 hu a2 p2
    cl30 p0 a1 p3
  have cl533 : col 33 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl503 hu a1
    let p1 := of_not_ne (fun hu => cl18 hu p0 a1)
    let p2 := fun hu => cl150 hu p1
    let p3 := of_not_ne (fun hu => cl524 hu a0 a1)
    let p4 := fun hu => cl190 p3 hu
    let p5 := fun hu => cl198 p1 hu
    let p6 := of_not_ne (fun hu => cl134 p5 a0 hu)
    let p7 := fun hu => cl353 hu p6
    let p8 := of_not_ne (fun hu => cl528 hu a0 a1)
    let p9 := fun hu => cl294 hu p8
    let p10 := fun hu => cl187 p3 hu
    let p11 := of_not_ne (fun hu => cl62 p9 p10 hu)
    let p12 := of_not_ne (fun hu => cl510 hu a0 a1)
    let p13 := fun hu => cl165 hu p12
    let p14 := fun hu => cl163 hu p3
    let p15 := of_not_ne (fun hu => cl6 p13 p14 hu)
    let p16 := fun hu => cl173 p15 hu
    let p17 := fun hu => cl449 hu a1 a0
    let p18 := fun hu => cl530 hu p11 p9 p16 p7 p17
    let p19 := fun hu => cl531 hu p18 p16 p1
    let p20 := fun hu => cl269 hu p11
    let p21 := of_not_ne (fun hu => cl387 p8 p19 p20 hu)
    let p22 := fun hu => cl356 hu p21
    let p23 := of_not_ne (fun hu => cl118 p19 hu p22)
    let p24 := fun hu => cl229 hu p23
    let p25 := fun hu => cl532 hu p24 p18 p16 p1
    let p26 := of_not_ne (fun hu => cl78 p25 p18 hu)
    let p27 := fun hu => cl311 p26 hu
    let p28 := fun hu => cl224 hu p26
    let p29 := fun hu => cl473 hu p7 p8 p27 p28 p19 p14
    let p30 := fun hu => cl299 p11 hu
    let p31 := fun hu => cl477 hu p29 p30 p17
    let p32 := of_not_ne (fun hu => cl106 hu p4 p31)
    let p33 := fun hu => cl318 hu p32
    let p34 := fun hu => cl276 hu p12
    let p35 := fun hu => cl75 p8 hu
    let p36 := fun hu => cl475 p33 p29 p34 p35 p27 p28 p19 p4 p14 hu a0 a1
    let p37 := of_not_ne (fun hu => cl2 p2 hu p36)
    let p38 := fun hu => cl348 p32 hu
    let p39 := of_not_ne (fun hu => cl110 p38 hu p16)
    cl160 p37 p39
  have cl534 : col 28 ≠ 2 → col 23 ≠ 0 → col 19 = 2 → col 1 = 2 → col 29 ≠ 0 → col 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl114 hu a5 a0)
    let p1 := fun hu => cl321 hu p0
    let p2 := fun hu => cl311 a2 hu
    let p3 := of_not_ne (fun hu => cl86 p1 hu p2)
    let p4 := fun hu => cl325 p3 hu
    let p5 := fun hu => cl456 a4 hu
    let p6 := of_not_ne (fun hu => cl142 hu p4 p5)
    let p7 := fun hu => cl363 hu p6
    let p8 := fun hu => cl231 hu p6
    let p9 := fun hu => cl224 hu a2
    let p10 := of_not_ne (fun hu => cl30 p8 hu p9)
    let p11 := fun hu => cl229 p10 hu
    let p12 := of_not_ne (fun hu => cl118 a4 p11 hu)
    let p13 := fun hu => cl356 p12 hu
    let p14 := of_not_ne (fun hu => cl130 p7 hu p13)
    let p15 := fun hu => cl307 hu p14
    let p16 := fun hu => cl170 a3 hu
    let p17 := of_not_ne (fun hu => cl74 hu p15 p16)
    let p18 := fun hu => cl9 hu a3
    let p19 := of_not_ne (fun hu => cl465 p17 hu p13 a4 p18)
    let p20 := fun hu => cl184 hu p19
    let p21 := fun hu => cl164 a3 hu
    let p22 := of_not_ne (fun hu => cl14 hu p20 p21)
    let p23 := fun hu => cl319 p3 hu
    let p24 := fun hu => cl473 hu a0 p17 p2 p9 a4 p18
    let p25 := of_not_ne (fun hu => cl94 a1 p24 hu)
    let p26 := fun hu => cl335 p25 hu
    let p27 := of_not_ne (fun hu => cl106 hu p23 p26)
    cl189 p22 p27
  have cl535 : col 23 ≠ 0 → col 19 = 2 → col 1 = 2 → col 29 ≠ 0 → col 33 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl304 hu a4
    let p1 := fun hu => cl167 a2 hu
    let p2 := of_not_ne (fun hu => cl70 hu p0 p1)
    let p3 := fun hu => cl276 hu p2
    let p4 := fun hu => cl352 hu a4
    let p5 := of_not_ne (fun hu => cl534 hu a0 a1 a2 a3 p4)
    let p6 := fun hu => cl284 hu p5
    let p7 := of_not_ne (fun hu => cl54 p3 hu p6)
    let p8 := fun hu => cl286 p7 hu
    let p9 := fun hu => cl456 a3 hu
    let p10 := of_not_ne (fun hu => cl142 hu p8 p9)
    let p11 := fun hu => cl231 hu p10
    let p12 := fun hu => cl224 hu a1
    let p13 := of_not_ne (fun hu => cl30 p11 hu p12)
    let p14 := fun hu => cl8 hu a2
    let p15 := fun hu => cl407 hu p14 p0 p6
    let p16 := fun hu => cl170 a2 hu
    let p17 := of_not_ne (fun hu => cl74 hu p15 p16)
    let p18 := fun hu => cl338 hu p5
    let p19 := of_not_ne (fun hu => cl94 a0 hu p18)
    let p20 := fun hu => cl247 hu p19
    let p21 := fun hu => cl9 hu a2
    let p22 := of_not_ne (fun hu => cl465 p17 p20 hu a3 p21)
    let p23 := fun hu => cl356 hu p22
    let p24 := of_not_ne (fun hu => cl118 a3 hu p23)
    cl229 p13 p24
  have cl536 : col 19 = 2 → col 1 = 2 → col 29 ≠ 0 → col 33 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl304 hu a3
    let p1 := fun hu => cl167 a1 hu
    let p2 := of_not_ne (fun hu => cl70 hu p0 p1)
    let p3 := fun hu => cl276 hu p2
    let p4 := of_not_ne (fun hu => cl535 hu a0 a1 a2 a3)
    let p5 := fun hu => cl336 p4 hu
    let p6 := fun hu => cl352 hu a3
    let p7 := of_not_ne (fun hu => cl114 p5 p6 hu)
    let p8 := fun hu => cl284 hu p7
    let p9 := of_not_ne (fun hu => cl54 p3 hu p8)
    let p10 := fun hu => cl286 p9 hu
    let p11 := fun hu => cl456 a2 hu
    let p12 := of_not_ne (fun hu => cl142 hu p10 p11)
    let p13 := fun hu => cl231 hu p12
    let p14 := fun hu => cl224 hu a0
    let p15 := of_not_ne (fun hu => cl30 p13 hu p14)
    let p16 := fun hu => cl8 hu a1
    let p17 := fun hu => cl407 hu p16 p0 p8
    let p18 := fun hu => cl170 a1 hu
    let p19 := of_not_ne (fun hu => cl74 hu p17 p18)
    let p20 := fun hu => cl373 hu
    let p21 := fun hu => cl261 hu p4
    let p22 := fun hu => cl265 hu a3
    let p23 := of_not_ne (fun hu => cl46 p21 p22 hu)
    let p24 := fun hu => cl215 hu p23
    let p25 := of_not_ne (fun hu => cl26 p20 hu p24)
    let p26 := fun hu => cl211 p25 hu
    let p27 := fun hu => cl9 hu a1
    let p28 := of_not_ne (fun hu => cl465 p19 p26 hu a2 p27)
    let p29 := fun hu => cl356 hu p28
    let p30 := of_not_ne (fun hu => cl118 a2 hu p29)
    cl229 p15 p30
  have cl537 : col 1 = 2 → col 27 ≠ 2 → col 19 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl503 hu a3
    let p1 := of_not_ne (fun hu => cl18 hu p0 a3)
    let p2 := fun hu => cl531 hu a2 a1 p1
    let p3 := of_not_ne (fun hu => cl533 hu a3)
    let p4 := fun hu => cl536 hu a0 p2 p3
    let p5 := of_not_ne (fun hu => cl78 hu a2 p4)
    let p6 := of_not_ne (fun hu => cl532 p5 hu a2 a1 p1)
    let p7 := fun hu => cl232 p6 hu
    let p8 := fun hu => cl460 hu
    let p9 := of_not_ne (fun hu => cl142 hu p7 p8)
    let p10 := fun hu => cl363 hu p9
    let p11 := fun hu => cl229 p6 hu
    let p12 := of_not_ne (fun hu => cl118 p2 p11 hu)
    let p13 := fun hu => cl356 p12 hu
    let p14 := of_not_ne (fun hu => cl130 p10 hu p13)
    let p15 := fun hu => cl307 hu p14
    let p16 := fun hu => cl170 a0 hu
    let p17 := of_not_ne (fun hu => cl74 hu p15 p16)
    let p18 := fun hu => cl9 hu a0
    let p19 := of_not_ne (fun hu => cl465 p17 hu p13 p2 p18)
    let p20 := fun hu => cl184 hu p19
    let p21 := fun hu => cl164 a0 hu
    let p22 := of_not_ne (fun hu => cl14 hu p20 p21)
    let p23 := fun hu => cl189 p22 hu
    let p24 := fun hu => cl312 p5 hu
    let p25 := of_not_ne (fun hu => cl110 p24 hu a1)
    let p26 := fun hu => cl349 hu p25
    let p27 := fun hu => cl137 p3 hu
    let p28 := fun hu => cl41 p19 hu
    let p29 := fun hu => cl304 hu p3
    let p30 := of_not_ne (fun hu => cl436 a0 p27 hu p20 p28 p29)
    let p31 := fun hu => cl335 p30 hu
    cl106 p23 p26 p31
  have cl538 : col 27 = 1 → col 1 ≠ 2 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl503 hu a2
    let p1 := of_not_ne (fun hu => cl18 hu p0 a2)
    let p2 := fun hu => cl150 hu p1
    let p3 := fun hu => cl160 hu a0
    let p4 := of_not_ne (fun hu => cl2 p2 p3 hu)
    let p5 := fun hu => cl172 hu a0
    let p6 := of_not_ne (fun hu => cl6 hu p5 a1)
    let p7 := fun hu => cl165 p6 hu
    let p8 := of_not_ne (fun hu => cl533 hu a2)
    let p9 := fun hu => cl304 hu p8
    let p10 := of_not_ne (fun hu => cl70 p7 p9 hu)
    cl158 p4 p10
  have cl539 : col 7 = 1 → col 21 ≠ 2 → col 27 = 0 → col 1 ≠ 2 → col 29 ≠ 0 → col 11 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl232 a0 hu
    let p1 := fun hu => cl456 a4 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl324 hu p2
    let p4 := of_not_ne (fun hu => cl86 p3 hu a1)
    let p5 := fun hu => cl319 p4 hu
    let p6 := fun hu => cl229 a0 hu
    let p7 := of_not_ne (fun hu => cl118 a4 p6 hu)
    let p8 := fun hu => cl356 p7 hu
    let p9 := fun hu => cl425 hu a3 a5 p5 a4 p8
    cl429 a2 p9 a3 p5
  have cl540 : col 13 = 0 → col 27 = 0 → col 1 ≠ 2 → col 29 ≠ 0 → col 27 ≠ 2 → col 33 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl265 hu a5
    let p1 := fun hu => cl315 hu a1
    let p2 := fun hu => cl171 hu a1
    let p3 := of_not_ne (fun hu => cl6 p2 hu a2)
    let p4 := fun hu => cl163 p3 hu
    let p5 := fun hu => cl279 a0 hu
    let p6 := fun hu => cl304 hu a5
    let p7 := fun hu => cl56 a0 hu
    let p8 := fun hu => cl407 hu p2 p6 p7
    let p9 := of_not_ne (fun hu => cl74 p5 p8 hu)
    let p10 := fun hu => cl308 p9 hu
    let p11 := fun hu => cl418 hu p4 a2 a3 p10
    let p12 := fun hu => cl437 hu p1 a2 p11 a4
    let p13 := fun hu => cl282 a0 hu
    let p14 := fun hu => cl137 a5 hu
    let p15 := fun hu => cl415 hu p13 p14 p0
    cl438 p0 p12 a1 a2 p15 a3 p10
  have cl541 : col 27 ≠ 2 → col 19 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl537 hu a0 a1 a2
    let p1 := fun hu => cl538 hu p0 a2
    let p2 := of_not_ne (fun hu => cl110 hu p1 a0)
    let p3 := fun hu => cl312 hu p2
    let p4 := of_not_ne (fun hu => cl78 p3 a1 hu)
    let p5 := fun hu => cl311 p4 hu
    let p6 := fun hu => cl503 hu a2
    let p7 := of_not_ne (fun hu => cl18 hu p6 a2)
    let p8 := fun hu => cl531 hu a1 a0 p7
    let p9 := of_not_ne (fun hu => cl533 hu a2)
    let p10 := fun hu => cl265 hu p9
    let p11 := fun hu => cl539 hu p5 p2 p0 p8 p10
    let p12 := fun hu => cl224 hu p4
    let p13 := of_not_ne (fun hu => cl30 hu p11 p12)
    let p14 := fun hu => cl231 p13 hu
    let p15 := fun hu => cl460 hu
    let p16 := of_not_ne (fun hu => cl142 p14 hu p15)
    let p17 := fun hu => cl325 hu p16
    let p18 := of_not_ne (fun hu => cl86 hu p17 p5)
    let p19 := fun hu => cl321 p18 hu
    let p20 := fun hu => cl352 hu p9
    let p21 := fun hu => cl540 hu p2 p0 p8 a0 p9
    let p22 := fun hu => cl286 hu p16
    let p23 := of_not_ne (fun hu => cl54 p21 p22 hu)
    let p24 := fun hu => cl284 p23 hu
    cl114 p19 p20 p24
  have cl542 : col 12 ≠ 2 → col 15 ≠ 0 → col 3 ≠ 1 → col 23 ≠ 0 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl479 hu a0 a2 a1
    let p2 := of_not_ne (fun hu => cl26 p0 hu p1)
    let p3 := fun hu => cl211 p2 hu
    let p4 := fun hu => cl522 hu p3 a0 a1
    let p5 := of_not_ne (fun hu => cl14 hu a2 p4)
    let p6 := fun hu => cl189 p5 hu
    let p7 := of_not_ne (fun hu => cl106 p6 hu a4)
    let p8 := fun hu => cl334 hu p7
    let p9 := fun hu => cl183 p5 hu
    let p10 := of_not_ne (fun hu => cl38 p9 p3 hu)
    let p11 := fun hu => cl248 p10 hu
    cl94 a3 p8 p11
  have cl543 : col 13 = 2 → col 29 ≠ 0 → col 27 = 2 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl533 hu a3)
    let p1 := fun hu => cl304 hu p0
    let p2 := fun hu => cl278 a0 hu
    let p3 := of_not_ne (fun hu => cl70 hu p1 p2)
    let p4 := fun hu => cl165 hu p3
    let p5 := fun hu => cl173 hu a2
    let p6 := of_not_ne (fun hu => cl6 p4 hu p5)
    let p7 := fun hu => cl169 p6 hu
    let p8 := fun hu => cl281 a0 hu
    let p9 := of_not_ne (fun hu => cl74 hu p7 p8)
    let p10 := fun hu => cl306 p9 hu
    let p11 := fun hu => cl294 hu p9
    let p12 := fun hu => cl163 p6 hu
    let p13 := fun hu => cl352 hu p0
    let p14 := fun hu => cl284 a0 hu
    let p15 := of_not_ne (fun hu => cl114 hu p13 p14)
    let p16 := fun hu => cl336 hu p15
    let p17 := fun hu => cl350 hu a2
    let p18 := of_not_ne (fun hu => cl542 hu p11 p12 p16 p17)
    let p19 := of_not_ne (fun hu => cl478 p18 hu p11)
    let p20 := fun hu => cl332 p19 hu
    let p21 := of_not_ne (fun hu => cl130 p10 hu p20)
    let p22 := fun hu => cl503 hu a3
    let p23 := of_not_ne (fun hu => cl18 hu p22 a3)
    let p24 := fun hu => cl150 hu p23
    let p25 := fun hu => cl518 hu p20 a2 a1 p24
    let p26 := fun hu => cl287 a0 hu
    let p27 := of_not_ne (fun hu => cl142 p25 hu p26)
    cl364 p21 p27
  have cl544 : col 13 = 1 → col 29 ≠ 0 → col 19 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := fun hu => cl286 a0 hu
    let p2 := fun hu => cl456 a1 hu
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl541 hu a2 a3)
    let p5 := fun hu => cl503 hu a3
    let p6 := of_not_ne (fun hu => cl18 hu p5 a3)
    let p7 := fun hu => cl150 hu p6
    let p8 := of_not_ne (fun hu => cl518 p3 hu p4 a1 p7)
    let p9 := fun hu => cl308 hu p8
    let p10 := of_not_ne (fun hu => cl74 hu p0 p9)
    let p11 := fun hu => cl168 hu p10
    let p12 := fun hu => cl173 hu p4
    let p13 := of_not_ne (fun hu => cl6 p11 hu p12)
    let p14 := fun hu => cl373 hu
    let p15 := fun hu => cl332 hu p8
    let p16 := fun hu => cl294 hu p10
    let p17 := fun hu => cl478 hu p15 p16
    let p18 := fun hu => cl163 p13 hu
    let p19 := fun hu => cl479 hu p17 p18 p16
    let p20 := of_not_ne (fun hu => cl26 p14 hu p19)
    let p21 := fun hu => cl211 p20 hu
    let p22 := fun hu => cl522 hu p21 p17 p16
    let p23 := fun hu => cl112 hu p4
    let p24 := fun hu => cl350 hu p4
    let p25 := of_not_ne (fun hu => cl542 p17 p16 p18 hu p24)
    let p26 := fun hu => cl336 p25 hu
    let p27 := fun hu => cl283 a0 hu
    let p28 := of_not_ne (fun hu => cl114 p26 p27 hu)
    let p29 := fun hu => cl323 hu p28
    cl411 p13 p22 p23 a2 p29
  have cl545 : col 29 ≠ 0 → col 19 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl541 hu a1 a2)
    let p1 := fun hu => cl314 hu p0
    let p2 := of_not_ne (fun hu => cl78 hu a1 p1)
    let p3 := fun hu => cl309 p2 hu
    let p4 := fun hu => cl544 hu a0 a1 a2
    let p5 := fun hu => cl543 hu a0 p0 a2
    let p6 := of_not_ne (fun hu => cl54 hu p4 p5)
    let p7 := fun hu => cl282 p6 hu
    let p8 := fun hu => cl470 hu p7 p4
    let p9 := of_not_ne (fun hu => cl533 hu a2)
    let p10 := fun hu => cl352 hu p9
    let p11 := of_not_ne (fun hu => cl114 p7 p10 hu)
    let p12 := fun hu => cl323 hu p11
    cl86 p3 p8 p12
  have cl546 : col 18 = 2 → col 23 ≠ 0 → col 29 = 0 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl308 a0 hu
    let p1 := of_not_ne (fun hu => cl400 a2 hu p0)
    let p2 := fun hu => cl92 p1 hu
    let p3 := fun hu => cl297 hu p1
    let p4 := fun hu => cl478 hu p2 p3
    let p5 := of_not_ne (fun hu => cl542 p4 p3 hu a1 a3)
    let p6 := fun hu => cl296 hu a0
    let p7 := of_not_ne (fun hu => cl62 p3 hu p6)
    cl187 p5 p7
  have cl547 : col 28 ≠ 0 → col 29 = 0 → col 21 ≠ 0 → col 26 ≠ 2 → col 1 ≠ 2 → col 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl114 a0 a5 hu)
    let p1 := fun hu => cl323 hu p0
    let p2 := of_not_ne (fun hu => cl86 a2 hu p1)
    let p3 := of_not_ne (fun hu => cl470 p2 a0 hu)
    let p4 := fun hu => cl280 p3 hu
    let p5 := fun hu => cl319 p2 hu
    let p6 := of_not_ne (fun hu => cl106 hu p5 a3)
    let p7 := fun hu => cl333 hu p6
    let p8 := fun hu => cl546 hu p7 a1 a3
    let p9 := of_not_ne (fun hu => cl74 hu p4 p8)
    let p10 := fun hu => cl168 hu p9
    let p11 := of_not_ne (fun hu => cl6 p10 hu a4)
    let p12 := fun hu => cl237 hu a1
    let p13 := fun hu => cl375 hu
    let p14 := of_not_ne (fun hu => cl34 p12 p13 hu)
    let p15 := fun hu => cl236 p14 hu
    let p16 := fun hu => cl294 hu p9
    let p17 := fun hu => cl478 hu p15 p16
    let p18 := of_not_ne (fun hu => cl542 p17 p16 hu p7 a3)
    cl163 p11 p18
  have cl548 : col 18 = 0 → col 23 ≠ 0 → col 22 ≠ 2 → col 26 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl168 hu a0
    let p1 := of_not_ne (fun hu => cl6 p0 hu a4)
    let p2 := fun hu => cl294 hu a0
    let p3 := fun hu => cl478 hu a2 p2
    let p4 := of_not_ne (fun hu => cl542 p3 p2 hu a1 a3)
    cl163 p1 p4
  have cl549 : col 19 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl545 hu a0 a1)
    let p1 := of_not_ne (fun hu => cl541 hu a0 a1)
    let p2 := fun hu => cl314 hu p1
    let p3 := of_not_ne (fun hu => cl78 hu a0 p2)
    let p4 := fun hu => cl309 p3 hu
    let p5 := fun hu => cl350 hu p1
    let p6 := fun hu => cl173 hu p1
    let p7 := of_not_ne (fun hu => cl533 hu a1)
    let p8 := fun hu => cl352 hu p7
    let p9 := of_not_ne (fun hu => cl547 hu p0 p4 p5 p6 p8)
    let p10 := fun hu => cl336 hu p9
    let p11 := fun hu => cl237 hu p0
    let p12 := fun hu => cl375 hu
    let p13 := of_not_ne (fun hu => cl34 p11 p12 hu)
    let p14 := fun hu => cl236 p13 hu
    let p15 := fun hu => cl548 hu p10 p14 p5 p6
    let p16 := fun hu => cl546 hu p10 p0 p5
    let p17 := of_not_ne (fun hu => cl74 p15 hu p16)
    let p18 := fun hu => cl169 hu p17
    let p19 := of_not_ne (fun hu => cl6 hu p18 p6)
    let p20 := fun hu => cl165 p19 hu
    let p21 := fun hu => cl304 hu p7
    let p22 := fun hu => cl282 hu p9
    let p23 := fun hu => cl280 hu p17
    let p24 := of_not_ne (fun hu => cl54 p22 p23 hu)
    let p25 := fun hu => cl278 p24 hu
    cl70 p20 p21 p25
  have cl550 : col 13 = 1 → col 23 ≠ 0 → col 18 ≠ 0 → col 27 = 2 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl280 a0 hu
    let p1 := of_not_ne (fun hu => cl74 a2 p0 hu)
    let p2 := fun hu => cl286 a0 hu
    let p3 := fun hu => cl460 hu
    let p4 := of_not_ne (fun hu => cl142 hu p2 p3)
    let p5 := fun hu => cl308 p1 hu
    let p6 := of_not_ne (fun hu => cl518 p4 p5 a3 hu a4)
    let p7 := fun hu => cl350 hu a3
    cl546 p1 a1 p6 p7
  have cl551 : col 13 = 2 → col 18 ≠ 0 → col 1 ≠ 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl278 a0 hu
    let p1 := of_not_ne (fun hu => cl70 hu a3 p0)
    let p2 := fun hu => cl165 hu p1
    let p3 := fun hu => cl281 a0 hu
    let p4 := of_not_ne (fun hu => cl74 a1 hu p3)
    let p5 := fun hu => cl169 hu p4
    cl6 p2 p5 a2
  have cl552 : col 23 ≠ 0 → col 18 ≠ 0 → col 27 = 2 → col 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl549 hu a3)
    let p1 := fun hu => cl310 p0 hu
    let p2 := fun hu => cl503 hu a3
    let p3 := of_not_ne (fun hu => cl18 hu p2 a3)
    let p4 := fun hu => cl150 hu p3
    let p5 := fun hu => cl550 hu a0 a1 a2 p4
    let p6 := fun hu => cl173 hu a2
    let p7 := of_not_ne (fun hu => cl533 hu a3)
    let p8 := fun hu => cl304 hu p7
    let p9 := fun hu => cl551 hu a1 p6 p8
    let p10 := of_not_ne (fun hu => cl54 hu p5 p9)
    let p11 := fun hu => cl282 p10 hu
    let p12 := fun hu => cl352 hu p7
    let p13 := of_not_ne (fun hu => cl114 p11 p12 hu)
    let p14 := fun hu => cl323 hu p13
    let p15 := of_not_ne (fun hu => cl86 hu p1 p14)
    let p16 := fun hu => cl137 p7 hu
    let p17 := fun hu => cl265 hu p7
    let p18 := fun hu => cl415 hu p11 p16 p17
    let p19 := of_not_ne (fun hu => cl94 a0 hu p18)
    let p20 := fun hu => cl334 p19 hu
    let p21 := fun hu => cl350 hu a2
    let p22 := of_not_ne (fun hu => cl106 hu p20 p21)
    cl318 p15 p22
  have cl553 : col 18 ≠ 0 → col 27 = 2 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl552 hu a0 a1 a2)
    let p1 := fun hu => cl333 p0 hu
    let p2 := fun hu => cl350 hu a1
    let p3 := of_not_ne (fun hu => cl106 p1 hu p2)
    let p4 := fun hu => cl190 hu p3
    let p5 := fun hu => cl246 hu p0
    let p6 := fun hu => cl373 hu
    let p7 := fun hu => cl261 hu p0
    let p8 := of_not_ne (fun hu => cl533 hu a2)
    let p9 := fun hu => cl265 hu p8
    let p10 := of_not_ne (fun hu => cl46 p7 p9 hu)
    let p11 := fun hu => cl215 hu p10
    let p12 := of_not_ne (fun hu => cl26 p6 hu p11)
    let p13 := fun hu => cl211 p12 hu
    let p14 := of_not_ne (fun hu => cl38 p5 p13 hu)
    let p15 := fun hu => cl185 hu p14
    let p16 := of_not_ne (fun hu => cl14 hu p4 p15)
    let p17 := fun hu => cl186 p16 hu
    let p18 := fun hu => cl173 hu a1
    let p19 := fun hu => cl398 hu p4 p18 a0
    let p20 := of_not_ne (fun hu => cl62 p17 hu p19)
    let p21 := fun hu => cl245 p14 hu
    let p22 := of_not_ne (fun hu => cl392 p20 hu p21)
    let p23 := of_not_ne (fun hu => cl549 hu a2)
    let p24 := fun hu => cl310 p23 hu
    let p25 := fun hu => cl336 p0 hu
    let p26 := fun hu => cl352 hu p8
    let p27 := of_not_ne (fun hu => cl114 p25 p26 hu)
    let p28 := fun hu => cl323 hu p27
    let p29 := of_not_ne (fun hu => cl86 hu p24 p28)
    let p30 := fun hu => cl324 p29 hu
    let p31 := fun hu => cl460 hu
    let p32 := of_not_ne (fun hu => cl142 p30 hu p31)
    let p33 := fun hu => cl364 hu p32
    let p34 := fun hu => cl162 hu p16
    let p35 := fun hu => cl304 hu p8
    let p36 := fun hu => cl551 hu a0 p18 p35
    let p37 := fun hu => cl407 hu p34 p35 p36
    let p38 := of_not_ne (fun hu => cl74 a0 p37 hu)
    let p39 := fun hu => cl308 p38 hu
    let p40 := of_not_ne (fun hu => cl130 hu p33 p39)
    cl330 p22 p40
  have cl554 : col 35 = 0 → col 27 = 2 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl553 hu a1 a2)
    let p1 := of_not_ne (fun hu => cl533 hu a2)
    let p2 := fun hu => cl352 hu p1
    let p3 := fun hu => cl324 hu a0
    let p4 := of_not_ne (fun hu => cl549 hu a2)
    let p5 := fun hu => cl310 p4 hu
    let p6 := of_not_ne (fun hu => cl86 p3 p5 hu)
    let p7 := fun hu => cl323 p6 hu
    let p8 := of_not_ne (fun hu => cl114 hu p2 p7)
    let p9 := fun hu => cl336 hu p8
    let p10 := fun hu => cl350 hu a1
    let p11 := fun hu => cl173 hu a1
    let p12 := of_not_ne (fun hu => cl548 p0 p9 hu p10 p11)
    let p13 := fun hu => cl332 p12 hu
    let p14 := fun hu => cl92 hu p12
    let p15 := fun hu => cl400 hu p14 p13
    let p16 := fun hu => cl503 hu a2
    let p17 := of_not_ne (fun hu => cl18 hu p16 a2)
    let p18 := fun hu => cl150 hu p17
    cl518 a0 p13 a1 p15 p18
  have cl555 : col 27 = 2 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl553 hu a0 a1)
    let p1 := fun hu => cl306 p0 hu
    let p2 := fun hu => cl554 hu a0 a1
    let p3 := fun hu => cl460 hu
    let p4 := of_not_ne (fun hu => cl142 p2 hu p3)
    let p5 := fun hu => cl364 hu p4
    let p6 := of_not_ne (fun hu => cl130 p1 p5 hu)
    let p7 := fun hu => cl332 hu p6
    let p8 := fun hu => cl294 hu p0
    let p9 := fun hu => cl478 hu p7 p8
    let p10 := fun hu => cl168 hu p0
    let p11 := fun hu => cl173 hu a0
    let p12 := of_not_ne (fun hu => cl6 p10 hu p11)
    let p13 := fun hu => cl163 p12 hu
    let p14 := fun hu => cl350 hu a0
    let p15 := of_not_ne (fun hu => cl542 p9 p8 p13 hu p14)
    let p16 := of_not_ne (fun hu => cl533 hu a1)
    let p17 := fun hu => cl352 hu p16
    let p18 := fun hu => cl279 hu p0
    let p19 := fun hu => cl286 hu p4
    let p20 := of_not_ne (fun hu => cl54 p18 p19 hu)
    let p21 := fun hu => cl284 p20 hu
    let p22 := of_not_ne (fun hu => cl114 hu p17 p21)
    cl336 p15 p22
  have cl556 : col 28 = 2 → col 13 ≠ 0 → col 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := of_not_ne (fun hu => cl86 hu a2 p0)
    let p2 := fun hu => cl324 p1 hu
    let p3 := fun hu => cl284 hu a0
    let p4 := of_not_ne (fun hu => cl54 a1 hu p3)
    let p5 := fun hu => cl286 p4 hu
    let p6 := fun hu => cl460 hu
    cl142 p2 p5 p6
  have cl557 : col 26 ≠ 2 → col 21 = 2 → col 23 ≠ 0 → col 32 ≠ 0 → col 15 ≠ 0 → col 27 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl348 hu a5
    let p1 := of_not_ne (fun hu => cl106 p0 hu a0)
    let p2 := fun hu => cl190 hu p1
    let p3 := of_not_ne (fun hu => cl542 hu a4 p2 a2 a0)
    let p4 := fun hu => cl53 hu p3
    let p5 := fun hu => cl334 hu p1
    let p6 := of_not_ne (fun hu => cl94 a2 p5 hu)
    let p7 := fun hu => cl263 hu p6
    let p8 := of_not_ne (fun hu => cl485 a1 p4 p2 a3 a4 hu a5 p7)
    let p9 := of_not_ne (fun hu => cl478 p3 hu a4)
    let p10 := fun hu => cl92 hu p9
    let p11 := fun hu => cl332 p9 hu
    cl400 p8 p10 p11
  have cl558 : col 21 = 2 → col 23 ≠ 0 → col 27 = 0 → col 32 ≠ 0 → col 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl320 a0 hu
    cl557 p0 a0 a1 a3 a4 a2
  have cl559 : col 18 = 0 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl533 hu a1)
    let p1 := fun hu => cl352 hu p0
    let p2 := fun hu => cl279 hu a0
    let p3 := of_not_ne (fun hu => cl549 hu a1)
    let p4 := fun hu => cl310 p3 hu
    let p5 := fun hu => cl556 hu p2 p4
    let p6 := of_not_ne (fun hu => cl114 hu p1 p5)
    let p7 := fun hu => cl321 hu p6
    let p8 := fun hu => cl336 hu p6
    let p9 := fun hu => cl313 p3 hu
    let p10 := fun hu => cl555 hu a1
    let p11 := of_not_ne (fun hu => cl110 hu p9 p10)
    let p12 := fun hu => cl306 a0 hu
    let p13 := fun hu => cl294 hu a0
    let p14 := fun hu => cl558 hu p8 p11 p12 p13
    cl86 p7 p4 p14
  have cl560 : col 32 ≠ 0 → col 21 = 2 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl533 hu a2)
    let p1 := fun hu => cl352 hu p0
    let p2 := fun hu => cl323 a1 hu
    let p3 := of_not_ne (fun hu => cl114 hu p1 p2)
    let p4 := fun hu => cl336 hu p3
    let p5 := of_not_ne (fun hu => cl549 hu a2)
    let p6 := fun hu => cl313 p5 hu
    let p7 := fun hu => cl555 hu a2
    let p8 := of_not_ne (fun hu => cl110 hu p6 p7)
    let p9 := of_not_ne (fun hu => cl558 a1 p4 p8 a0 hu)
    let p10 := fun hu => cl297 p9 hu
    let p11 := fun hu => cl559 hu a2
    let p12 := fun hu => cl171 hu p8
    let p13 := fun hu => cl186 hu p9
    let p14 := fun hu => cl348 hu p8
    let p15 := fun hu => cl320 a1 hu
    let p16 := of_not_ne (fun hu => cl106 p14 hu p15)
    let p17 := fun hu => cl190 hu p16
    let p18 := of_not_ne (fun hu => cl14 p13 p17 hu)
    let p19 := fun hu => cl164 hu p18
    let p20 := of_not_ne (fun hu => cl6 p12 hu p19)
    let p21 := fun hu => cl169 p20 hu
    let p22 := of_not_ne (fun hu => cl74 p11 p21 hu)
    let p23 := fun hu => cl308 p22 hu
    let p24 := fun hu => cl400 hu p10 p23
    let p25 := of_not_ne (fun hu => cl130 a0 hu p23)
    let p26 := fun hu => cl355 hu p25
    let p27 := fun hu => cl282 hu p3
    let p28 := fun hu => cl304 hu p0
    let p29 := fun hu => cl551 hu p11 p19 p28
    let p30 := of_not_ne (fun hu => cl54 p27 hu p29)
    let p31 := fun hu => cl286 p30 hu
    let p32 := fun hu => cl326 a1 hu
    let p33 := of_not_ne (fun hu => cl142 hu p31 p32)
    let p34 := fun hu => cl231 hu p33
    let p35 := fun hu => cl223 hu p5
    let p36 := of_not_ne (fun hu => cl30 p34 p35 hu)
    let p37 := fun hu => cl230 p36 hu
    cl118 p24 p26 p37
  have cl561 : col 21 = 2 → col 4 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl549 hu a1)
    let p1 := fun hu => cl313 p0 hu
    let p2 := fun hu => cl555 hu a1
    let p3 := of_not_ne (fun hu => cl110 hu p1 p2)
    let p4 := fun hu => cl348 hu p3
    let p5 := fun hu => cl320 a0 hu
    let p6 := of_not_ne (fun hu => cl106 p4 hu p5)
    let p7 := fun hu => cl190 hu p6
    let p8 := of_not_ne (fun hu => cl533 hu a1)
    let p9 := fun hu => cl352 hu p8
    let p10 := fun hu => cl323 a0 hu
    let p11 := of_not_ne (fun hu => cl114 hu p9 p10)
    let p12 := fun hu => cl282 hu p11
    let p13 := of_not_ne (fun hu => cl560 hu a0 a1)
    let p14 := fun hu => cl363 p13 hu
    let p15 := fun hu => cl326 a0 hu
    let p16 := of_not_ne (fun hu => cl142 p14 hu p15)
    let p17 := fun hu => cl286 hu p16
    let p18 := of_not_ne (fun hu => cl54 p12 p17 hu)
    let p19 := fun hu => cl559 hu a1
    let p20 := fun hu => cl304 hu p8
    let p21 := of_not_ne (fun hu => cl551 p18 p19 hu p20)
    let p22 := fun hu => cl164 p21 hu
    let p23 := of_not_ne (fun hu => cl14 hu p7 p22)
    let p24 := fun hu => cl186 p23 hu
    let p25 := fun hu => cl281 p18 hu
    let p26 := of_not_ne (fun hu => cl74 p19 hu p25)
    let p27 := fun hu => cl295 hu p26
    let p28 := fun hu => cl336 hu p11
    let p29 := fun hu => cl334 hu p6
    let p30 := of_not_ne (fun hu => cl94 p28 p29 hu)
    let p31 := fun hu => cl263 hu p30
    let p32 := fun hu => cl508 hu p24 p6 p31
    cl62 p24 p27 p32
  have cl562 : col 4 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl549 hu a0)
    let p1 := fun hu => cl310 p0 hu
    let p2 := fun hu => cl561 hu a0
    let p3 := of_not_ne (fun hu => cl86 hu p1 p2)
    let p4 := fun hu => cl321 p3 hu
    let p5 := of_not_ne (fun hu => cl533 hu a0)
    let p6 := fun hu => cl352 hu p5
    let p7 := of_not_ne (fun hu => cl114 p4 p6 hu)
    let p8 := of_not_ne (fun hu => cl556 p7 hu p1)
    let p9 := fun hu => cl313 p0 hu
    let p10 := fun hu => cl555 hu a0
    let p11 := of_not_ne (fun hu => cl110 hu p9 p10)
    let p12 := fun hu => cl559 hu a0
    let p13 := fun hu => cl171 hu p11
    let p14 := fun hu => cl304 hu p5
    let p15 := fun hu => cl284 hu p7
    let p16 := fun hu => cl407 hu p13 p14 p15
    let p17 := of_not_ne (fun hu => cl74 p12 p16 hu)
    let p18 := fun hu => cl170 hu p17
    let p19 := of_not_ne (fun hu => cl540 p8 p11 p18 hu p10 p5)
    let p20 := fun hu => cl324 p3 hu
    let p21 := fun hu => cl460 hu
    let p22 := of_not_ne (fun hu => cl142 p20 hu p21)
    let p23 := fun hu => cl364 hu p22
    let p24 := fun hu => cl308 p17 hu
    let p25 := of_not_ne (fun hu => cl130 hu p23 p24)
    cl354 p19 p25
  have cl565 : col 0 = 2 → False := fun a0 =>
    let p0 := fun hu => cl152 a0 hu
    cl562 p0
  have cl566 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl194 hu a0
    cl562 p0
  have cl567 : col 16 = 2 → False := fun a0 =>
    let p0 := fun hu => cl197 hu a0
    cl562 p0
  have cl568 : col 33 = 2 → False := fun a0 =>
    let p0 := fun hu => cl137 hu a0
    let p1 := fun hu => cl200 hu a0
    cl533 p0 p1
  have cl569 : col 16 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl374 hu
    let p1 := fun hu => cl567 hu
    cl66 p0 a0 p1
  have cl570 : col 11 = 1 → False := fun a0 =>
    let p0 := fun hu => cl256 a0 hu
    cl569 p0
  have cl571 : col 17 = 1 → col 27 ≠ 2 → col 19 ≠ 0 → col 7 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl157 hu a0
    let p1 := fun hu => cl565 hu
    let p2 := of_not_ne (fun hu => cl2 hu p0 p1)
    let p3 := fun hu => cl159 p2 hu
    let p4 := of_not_ne (fun hu => cl110 p3 hu a1)
    let p5 := fun hu => cl316 hu p4
    let p6 := fun hu => cl304 a0 hu
    let p7 := fun hu => cl568 hu
    let p8 := of_not_ne (fun hu => cl134 hu p6 p7)
    let p9 := fun hu => cl264 hu p8
    let p10 := fun hu => cl570 hu
    let p11 := of_not_ne (fun hu => cl46 p9 p10 hu)
    let p12 := fun hu => cl260 p11 hu
    let p13 := of_not_ne (fun hu => cl82 hu p5 p12)
    let p14 := fun hu => cl225 hu p13
    let p15 := fun hu => cl313 hu p4
    let p16 := of_not_ne (fun hu => cl78 a2 p15 hu)
    let p17 := fun hu => cl224 hu p16
    cl30 p14 a3 p17
  have cl572 : col 32 = 0 → col 23 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl354 hu a0
    let p1 := fun hu => cl363 a0 hu
    let p2 := fun hu => cl456 p0 hu
    let p3 := of_not_ne (fun hu => cl142 p1 hu p2)
    let p4 := fun hu => cl325 hu p3
    let p5 := of_not_ne (fun hu => cl86 hu p4 a2)
    let p6 := fun hu => cl309 hu p5
    let p7 := fun hu => cl321 p5 hu
    let p8 := fun hu => cl568 hu
    let p9 := fun hu => cl570 hu
    let p10 := fun hu => cl415 hu p7 p8 p9
    let p11 := of_not_ne (fun hu => cl94 a1 hu p10)
    let p12 := fun hu => cl337 p11 hu
    let p13 := of_not_ne (fun hu => cl114 p7 p12 hu)
    let p14 := of_not_ne (fun hu => cl556 p13 hu p4)
    let p15 := fun hu => cl276 p14 hu
    let p16 := fun hu => cl318 p5 hu
    let p17 := fun hu => cl334 p11 hu
    let p18 := of_not_ne (fun hu => cl106 p16 p17 hu)
    let p19 := fun hu => cl350 p18 hu
    let p20 := fun hu => cl232 hu p3
    let p21 := fun hu => cl571 hu p19 p6 p20
    let p22 := of_not_ne (fun hu => cl70 p15 p21 hu)
    let p23 := fun hu => cl167 hu p22
    let p24 := fun hu => cl132 a0 hu
    let p25 := fun hu => cl425 hu p23 p9 p17 p0 p24
    let p26 := fun hu => cl429 hu p25 p23 p17
    let p27 := of_not_ne (fun hu => cl110 p26 hu p19)
    let p28 := fun hu => cl313 hu p27
    let p29 := of_not_ne (fun hu => cl78 p6 p28 hu)
    let p30 := fun hu => cl224 hu p29
    let p31 := fun hu => cl428 hu p0 p30
    let p32 := fun hu => cl160 hu p27
    let p33 := fun hu => cl565 hu
    let p34 := of_not_ne (fun hu => cl2 hu p32 p33)
    let p35 := fun hu => cl153 p34 hu
    let p36 := fun hu => cl413 hu p35 p28 p30
    let p37 := of_not_ne (fun hu => cl562 hu)
    let p38 := fun hu => cl453 p37 hu p32
    cl42 p31 p36 p38
  have cl573 : col 35 = 1 → col 28 ≠ 1 → col 27 ≠ 2 → col 32 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl232 hu a0
    let p1 := fun hu => cl325 hu a0
    let p2 := of_not_ne (fun hu => cl86 hu p1 a4)
    let p3 := fun hu => cl309 hu p2
    let p4 := fun hu => cl321 p2 hu
    let p5 := of_not_ne (fun hu => cl114 p4 a1 hu)
    let p6 := of_not_ne (fun hu => cl556 p5 hu p1)
    let p7 := fun hu => cl279 p6 hu
    let p8 := fun hu => cl364 hu a0
    let p9 := of_not_ne (fun hu => cl130 a3 p8 hu)
    let p10 := fun hu => cl308 hu p9
    let p11 := of_not_ne (fun hu => cl74 p7 hu p10)
    let p12 := fun hu => cl571 hu a2 p3 p0
    let p13 := fun hu => cl284 hu p5
    let p14 := of_not_ne (fun hu => cl407 p11 hu p12 p13)
    let p15 := fun hu => cl171 p14 hu
    let p16 := of_not_ne (fun hu => cl110 p15 hu a2)
    let p17 := fun hu => cl313 hu p16
    let p18 := of_not_ne (fun hu => cl78 p3 p17 hu)
    let p19 := fun hu => cl224 hu p18
    let p20 := of_not_ne (fun hu => cl30 hu p0 p19)
    let p21 := fun hu => cl160 hu p16
    let p22 := fun hu => cl565 hu
    let p23 := of_not_ne (fun hu => cl2 hu p21 p22)
    let p24 := fun hu => cl153 p23 hu
    let p25 := fun hu => cl413 hu p24 p17 p19
    let p26 := of_not_ne (fun hu => cl562 hu)
    let p27 := fun hu => cl453 p26 hu p21
    let p28 := of_not_ne (fun hu => cl42 hu p25 p27)
    cl219 p20 p28
  have cl574 : col 27 ≠ 0 → col 17 ≠ 1 → col 19 ≠ 1 → col 13 ≠ 0 → col 27 ≠ 2 → col 3 ≠ 2 → col 26 ≠ 0 → col 32 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => cl110 a0 hu a4)
    let p1 := fun hu => cl160 hu p0
    let p2 := fun hu => cl565 hu
    let p3 := of_not_ne (fun hu => cl2 hu p1 p2)
    let p4 := fun hu => cl156 p3 hu
    let p5 := of_not_ne (fun hu => cl70 p4 a1 hu)
    let p6 := fun hu => cl167 hu p5
    let p7 := of_not_ne (fun hu => cl440 p0 hu p6 a6)
    let p8 := fun hu => cl187 p7 hu
    let p9 := fun hu => cl172 hu p0
    let p10 := of_not_ne (fun hu => cl6 hu p9 p6)
    let p11 := fun hu => cl168 p10 hu
    let p12 := fun hu => cl278 hu p5
    let p13 := of_not_ne (fun hu => cl54 a3 hu p12)
    let p14 := fun hu => cl280 p13 hu
    let p15 := of_not_ne (fun hu => cl74 p11 p14 hu)
    let p16 := fun hu => cl296 hu p15
    let p17 := of_not_ne (fun hu => cl62 hu p8 p16)
    let p18 := fun hu => cl297 p17 hu
    let p19 := fun hu => cl308 p15 hu
    let p20 := fun hu => cl400 hu p18 p19
    let p21 := of_not_ne (fun hu => cl130 a7 hu p19)
    let p22 := fun hu => cl355 hu p21
    let p23 := of_not_ne (fun hu => cl118 p20 p22 hu)
    let p24 := fun hu => cl230 hu p23
    let p25 := fun hu => cl428 hu p20 p24
    let p26 := fun hu => cl153 p3 hu
    let p27 := fun hu => cl413 hu p26 a2 p24
    let p28 := fun hu => cl566 hu
    let p29 := fun hu => cl410 hu p26 p28
    cl42 p25 p27 p29
  have cl575 : col 27 = 0 → col 35 = 0 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl312 hu a0
    let p1 := fun hu => cl324 hu a1
    let p2 := of_not_ne (fun hu => cl86 p1 hu a2)
    let p3 := fun hu => cl310 hu p2
    let p4 := of_not_ne (fun hu => cl78 p0 p3 hu)
    let p5 := fun hu => cl231 hu a1
    let p6 := fun hu => cl224 hu p4
    let p7 := of_not_ne (fun hu => cl30 p5 hu p6)
    let p8 := fun hu => cl376 hu
    let p9 := fun hu => cl159 hu a0
    let p10 := fun hu => cl565 hu
    let p11 := of_not_ne (fun hu => cl2 p9 hu p10)
    let p12 := fun hu => cl154 p11 hu
    let p13 := fun hu => cl209 hu p4
    let p14 := of_not_ne (fun hu => cl22 hu p12 p13)
    let p15 := fun hu => cl201 p14 hu
    let p16 := fun hu => cl220 p7 hu
    let p17 := of_not_ne (fun hu => cl42 p15 p16 hu)
    let p18 := fun hu => cl251 p17 hu
    let p19 := of_not_ne (fun hu => cl98 hu p8 p18)
    let p20 := fun hu => cl339 p19 hu
    let p21 := fun hu => cl570 hu
    let p22 := of_not_ne (fun hu => cl539 p7 a2 a0 hu p20 p21)
    let p23 := fun hu => cl315 hu a0
    let p24 := fun hu => cl226 p7 hu
    let p25 := of_not_ne (fun hu => cl82 p23 p24 hu)
    let p26 := fun hu => cl260 hu p25
    let p27 := of_not_ne (fun hu => cl46 hu p21 p26)
    let p28 := fun hu => cl264 p27 hu
    let p29 := fun hu => cl568 hu
    let p30 := of_not_ne (fun hu => cl134 p28 hu p29)
    cl536 p4 p22 p20 p30
  have cl576 : col 26 = 2 → col 23 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl335 hu a0
    let p1 := of_not_ne (fun hu => cl94 a1 hu p0)
    let p2 := fun hu => cl337 p1 hu
    let p3 := fun hu => cl350 a0 hu
    let p4 := fun hu => cl572 hu a1 a2
    let p5 := fun hu => cl573 hu p2 p3 p4 a2
    let p6 := fun hu => cl460 hu
    let p7 := of_not_ne (fun hu => cl142 hu p5 p6)
    let p8 := fun hu => cl324 hu p7
    let p9 := of_not_ne (fun hu => cl86 p8 hu a2)
    let p10 := fun hu => cl575 hu p7 a2
    let p11 := fun hu => cl310 hu p9
    let p12 := fun hu => cl285 hu p7
    let p13 := fun hu => cl191 hu a0
    let p14 := fun hu => cl108 hu a0
    let p15 := of_not_ne (fun hu => cl574 p10 hu p11 p12 p3 p13 p14 p4 a2)
    let p16 := fun hu => cl277 hu p15
    let p17 := of_not_ne (fun hu => cl470 p9 hu p16)
    let p18 := fun hu => cl304 p15 hu
    let p19 := fun hu => cl568 hu
    let p20 := of_not_ne (fun hu => cl134 hu p18 p19)
    cl351 p17 p20
  have cl577 : col 17 = 1 → col 23 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl304 a0 hu
    let p1 := fun hu => cl568 hu
    let p2 := of_not_ne (fun hu => cl134 hu p0 p1)
    let p3 := fun hu => cl351 hu p2
    let p4 := fun hu => cl277 hu a0
    let p5 := fun hu => cl470 hu p3 p4
    let p6 := of_not_ne (fun hu => cl86 hu p5 a2)
    let p7 := fun hu => cl318 p6 hu
    let p8 := fun hu => cl570 hu
    let p9 := fun hu => cl415 hu p3 p1 p8
    let p10 := of_not_ne (fun hu => cl94 a1 hu p9)
    let p11 := fun hu => cl334 p10 hu
    let p12 := fun hu => cl576 hu a1 a2
    cl106 p7 p11 p12
  have cl578 : col 26 = 1 → col 23 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl334 hu a0
    let p1 := of_not_ne (fun hu => cl94 a1 p0 hu)
    let p2 := fun hu => cl319 hu a0
    let p3 := of_not_ne (fun hu => cl86 hu p2 a2)
    let p4 := fun hu => cl321 p3 hu
    let p5 := fun hu => cl568 hu
    let p6 := fun hu => cl570 hu
    cl415 p1 p4 p5 p6
  have cl580 : col 7 ≠ 2 → col 5 ≠ 0 → col 29 ≠ 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl428 hu a2 a0
    let p1 := fun hu => cl413 hu a1 a3 a0
    let p2 := of_not_ne (fun hu => cl42 p0 p1 hu)
    let p3 := fun hu => cl566 hu
    cl410 p2 a1 p3
  have cl582 : col 1 ≠ 2 → col 29 ≠ 2 → col 18 ≠ 1 → col 28 ≠ 0 → col 28 ≠ 1 → col 21 ≠ 0 → col 26 ≠ 2 → col 32 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl547 a3 hu a5 a6 a0 a4
    let p1 := of_not_ne (fun hu => cl118 p0 hu a1)
    let p2 := fun hu => cl355 p1 hu
    let p3 := of_not_ne (fun hu => cl130 a7 p2 hu)
    let p4 := fun hu => cl332 hu p3
    let p5 := fun hu => cl548 hu a8 p4 a6 a0
    let p6 := fun hu => cl308 hu p3
    cl74 p5 a2 p6
  have cl583 : col 1 = 2 → col 27 ≠ 0 → col 17 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl167 a0 hu
    let p1 := of_not_ne (fun hu => cl70 hu a2 p0)
    let p2 := fun hu => cl156 hu p1
    let p3 := fun hu => cl173 a0 hu
    let p4 := of_not_ne (fun hu => cl110 a1 hu p3)
    let p5 := fun hu => cl160 hu p4
    let p6 := fun hu => cl565 hu
    cl2 p2 p5 p6
  have cl584 : col 28 ≠ 0 → col 1 ≠ 2 → col 21 = 1 → col 27 ≠ 0 → col 21 ≠ 0 → col 26 ≠ 2 → col 32 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl470 a2 a0 hu)
    let p1 := fun hu => cl280 p0 hu
    let p2 := fun hu => cl322 a2 hu
    let p3 := of_not_ne (fun hu => cl582 a1 hu p1 a0 p2 a4 a5 a6 a7)
    let p4 := fun hu => cl230 hu p3
    let p5 := fun hu => cl547 a0 hu a4 a5 a1 p2
    let p6 := fun hu => cl310 hu a2
    let p7 := of_not_ne (fun hu => cl580 p4 hu p5 p6)
    let p8 := fun hu => cl153 hu p7
    let p9 := fun hu => cl565 hu
    let p10 := of_not_ne (fun hu => cl2 p8 hu p9)
    let p11 := fun hu => cl24 p7 hu
    let p12 := fun hu => cl401 hu p11 p8 p6
    let p13 := of_not_ne (fun hu => cl110 a3 hu p12)
    cl160 p10 p13
  have cl585 : col 29 = 2 → col 35 = 0 → col 19 ≠ 1 → col 27 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl230 hu a0
    let p1 := fun hu => cl120 hu a0
    let p2 := of_not_ne (fun hu => cl580 p0 hu p1 a2)
    let p3 := fun hu => cl153 hu p2
    let p4 := fun hu => cl565 hu
    let p5 := of_not_ne (fun hu => cl2 p3 hu p4)
    let p6 := fun hu => cl24 p2 hu
    let p7 := fun hu => cl401 hu p6 p3 a2
    let p8 := of_not_ne (fun hu => cl110 a3 hu p7)
    cl160 p5 p8
  have cl586 : col 18 = 2 → col 29 ≠ 2 → col 26 ≠ 2 → col 32 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl546 a0 a4 hu a2
    let p1 := of_not_ne (fun hu => cl118 p0 hu a1)
    let p2 := fun hu => cl308 a0 hu
    let p3 := of_not_ne (fun hu => cl130 a3 hu p2)
    cl355 p1 p3
  have cl587 : col 22 = 2 → col 29 ≠ 2 → col 32 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl92 hu a0
    let p1 := fun hu => cl332 a0 hu
    let p2 := fun hu => cl400 hu p0 p1
    let p3 := of_not_ne (fun hu => cl118 p2 hu a1)
    let p4 := of_not_ne (fun hu => cl130 a2 hu p1)
    cl355 p3 p4
  have cl588 : col 23 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl578 hu a0 a1
    let p1 := fun hu => cl576 hu a0 a1
    let p2 := of_not_ne (fun hu => cl106 hu p0 p1)
    let p3 := fun hu => cl348 p2 hu
    let p4 := fun hu => cl577 hu a0 a1
    let p5 := fun hu => cl583 hu p3 p4
    let p6 := fun hu => cl318 hu p2
    let p7 := of_not_ne (fun hu => cl86 p6 hu a1)
    let p8 := fun hu => cl572 hu a0 a1
    let p9 := of_not_ne (fun hu => cl584 hu p5 p7 p3 p6 p1 p8 a0)
    let p10 := fun hu => cl282 hu p9
    let p11 := fun hu => cl325 p7 hu
    let p12 := fun hu => cl460 hu
    let p13 := of_not_ne (fun hu => cl142 hu p11 p12)
    let p14 := fun hu => cl310 hu p7
    let p15 := fun hu => cl585 hu p13 p14 p3
    let p16 := fun hu => cl587 hu p15 p8
    let p17 := fun hu => cl548 hu a0 p16 p1 p5
    let p18 := fun hu => cl551 hu p17 p5 p4
    let p19 := of_not_ne (fun hu => cl54 p10 hu p18)
    let p20 := fun hu => cl586 hu p15 p1 p8 a0
    let p21 := of_not_ne (fun hu => cl74 p17 hu p20)
    cl280 p19 p21
  have cl589 : col 35 = 0 → col 19 ≠ 1 → col 27 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl324 hu a0
    let p1 := of_not_ne (fun hu => cl86 p0 hu a3)
    let p2 := of_not_ne (fun hu => cl588 hu a3)
    let p3 := fun hu => cl336 p2 hu
    let p4 := of_not_ne (fun hu => cl470 p1 p3 hu)
    let p5 := fun hu => cl277 p4 hu
    let p6 := fun hu => cl285 hu a0
    let p7 := fun hu => cl333 p2 hu
    let p8 := fun hu => cl319 p1 hu
    let p9 := of_not_ne (fun hu => cl106 p7 p8 hu)
    let p10 := fun hu => cl350 p9 hu
    let p11 := fun hu => cl191 hu p9
    let p12 := fun hu => cl363 hu a0
    cl574 a2 p5 a1 p6 p10 p11 p7 p12 a3
  have cl590 : col 19 ≠ 1 → col 27 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl588 hu a2)
    let p1 := fun hu => cl261 hu p0
    let p2 := fun hu => cl570 hu
    let p3 := of_not_ne (fun hu => cl46 p1 p2 hu)
    let p4 := fun hu => cl589 hu a0 a1 a2
    let p5 := fun hu => cl460 hu
    let p6 := of_not_ne (fun hu => cl142 p4 hu p5)
    let p7 := fun hu => cl325 hu p6
    let p8 := of_not_ne (fun hu => cl86 hu p7 a2)
    let p9 := fun hu => cl309 hu p8
    let p10 := of_not_ne (fun hu => cl78 p9 a0 hu)
    let p11 := fun hu => cl314 p10 hu
    let p12 := fun hu => cl232 hu p6
    let p13 := fun hu => cl571 hu p11 p9 p12
    let p14 := fun hu => cl583 hu a1 p13
    let p15 := fun hu => cl224 hu p10
    let p16 := of_not_ne (fun hu => cl30 hu p12 p15)
    let p17 := fun hu => cl225 p16 hu
    let p18 := fun hu => cl373 hu
    let p19 := fun hu => cl215 hu p3
    let p20 := of_not_ne (fun hu => cl26 p18 hu p19)
    let p21 := fun hu => cl211 p20 hu
    let p22 := of_not_ne (fun hu => cl395 p3 hu p14 p11 p17 p21)
    let p23 := of_not_ne (fun hu => cl110 a1 hu p11)
    let p24 := fun hu => cl333 p0 hu
    let p25 := of_not_ne (fun hu => cl440 p23 hu p14 p24)
    cl15 p22 p25
  have cl591 : col 13 ≠ 0 → col 17 ≠ 1 → col 13 ≠ 1 → col 21 ≠ 1 → col 28 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl54 a0 a2 hu)
    let p1 := fun hu => cl278 p0 hu
    let p2 := of_not_ne (fun hu => cl70 hu a1 p1)
    let p3 := fun hu => cl303 p2 hu
    let p4 := fun hu => cl284 p0 hu
    let p5 := of_not_ne (fun hu => cl114 a4 hu p4)
    let p6 := fun hu => cl352 p5 hu
    let p7 := fun hu => cl568 hu
    cl134 p3 p6 p7
  have cl592 : col 27 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl588 hu a1)
    let p1 := fun hu => cl333 p0 hu
    let p2 := of_not_ne (fun hu => cl590 hu a0 a1)
    let p3 := fun hu => cl313 p2 hu
    let p4 := of_not_ne (fun hu => cl110 a0 p3 hu)
    let p5 := fun hu => cl350 hu p4
    let p6 := of_not_ne (fun hu => cl106 p1 hu p5)
    let p7 := fun hu => cl190 hu p6
    let p8 := fun hu => cl246 hu p0
    let p9 := fun hu => cl373 hu
    let p10 := fun hu => cl261 hu p0
    let p11 := fun hu => cl570 hu
    let p12 := of_not_ne (fun hu => cl46 p10 p11 hu)
    let p13 := fun hu => cl215 hu p12
    let p14 := of_not_ne (fun hu => cl26 p9 hu p13)
    let p15 := fun hu => cl211 p14 hu
    let p16 := of_not_ne (fun hu => cl38 p8 p15 hu)
    let p17 := fun hu => cl185 hu p16
    let p18 := of_not_ne (fun hu => cl14 hu p7 p17)
    let p19 := fun hu => cl186 p18 hu
    let p20 := fun hu => cl173 hu p4
    let p21 := fun hu => cl162 hu p18
    let p22 := of_not_ne (fun hu => cl6 p21 hu p20)
    let p23 := fun hu => cl166 p22 hu
    let p24 := fun hu => cl310 p2 hu
    let p25 := of_not_ne (fun hu => cl86 hu p24 a1)
    let p26 := fun hu => cl324 p25 hu
    let p27 := fun hu => cl460 hu
    let p28 := of_not_ne (fun hu => cl142 p26 hu p27)
    let p29 := fun hu => cl286 hu p28
    let p30 := fun hu => cl336 p0 hu
    let p31 := of_not_ne (fun hu => cl591 hu p23 p29 p24 p30)
    let p32 := fun hu => cl279 p31 hu
    let p33 := fun hu => cl398 hu p7 p20 p32
    let p34 := of_not_ne (fun hu => cl62 p19 hu p33)
    let p35 := fun hu => cl245 p16 hu
    let p36 := of_not_ne (fun hu => cl392 p34 hu p35)
    let p37 := fun hu => cl364 hu p28
    let p38 := fun hu => cl169 p22 hu
    let p39 := of_not_ne (fun hu => cl74 p32 p38 hu)
    let p40 := fun hu => cl308 p39 hu
    let p41 := of_not_ne (fun hu => cl130 hu p37 p40)
    cl330 p36 p41
  have cl593 : col 21 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl588 hu a0)
    let p1 := fun hu => cl246 hu p0
    let p2 := fun hu => cl373 hu
    let p3 := fun hu => cl261 hu p0
    let p4 := fun hu => cl570 hu
    let p5 := of_not_ne (fun hu => cl46 p3 p4 hu)
    let p6 := fun hu => cl215 hu p5
    let p7 := of_not_ne (fun hu => cl26 p2 hu p6)
    let p8 := fun hu => cl211 p7 hu
    let p9 := of_not_ne (fun hu => cl38 p1 p8 hu)
    let p10 := of_not_ne (fun hu => cl592 hu a0)
    let p11 := fun hu => cl159 hu p10
    let p12 := fun hu => cl565 hu
    let p13 := of_not_ne (fun hu => cl2 p11 hu p12)
    let p14 := fun hu => cl157 p13 hu
    let p15 := fun hu => cl575 p10 hu a0
    let p16 := fun hu => cl460 hu
    let p17 := of_not_ne (fun hu => cl142 p15 hu p16)
    let p18 := fun hu => cl286 hu p17
    let p19 := fun hu => cl325 hu p17
    let p20 := fun hu => cl336 p0 hu
    let p21 := of_not_ne (fun hu => cl591 hu p14 p18 p19 p20)
    let p22 := fun hu => cl276 p21 hu
    let p23 := of_not_ne (fun hu => cl70 p22 p14 hu)
    let p24 := fun hu => cl167 hu p23
    let p25 := fun hu => cl112 p10 hu
    let p26 := fun hu => cl315 hu p10
    let p27 := of_not_ne (fun hu => cl395 p5 hu p24 p25 p26 p8)
    let p28 := fun hu => cl15 p27 hu
    let p29 := fun hu => cl364 hu p17
    let p30 := fun hu => cl279 p21 hu
    let p31 := fun hu => cl171 hu p10
    let p32 := fun hu => cl56 p21 hu
    let p33 := fun hu => cl407 hu p31 p14 p32
    let p34 := of_not_ne (fun hu => cl74 p30 p33 hu)
    let p35 := fun hu => cl308 p34 hu
    let p36 := of_not_ne (fun hu => cl130 hu p29 p35)
    let p37 := fun hu => cl354 hu p36
    cl418 p9 p28 p24 p37 p35
  have cl595 : col 21 = 1 → False := fun a0 =>
    let p0 := fun hu => cl89 a0 hu
    cl593 p0
  have cl596 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl311 a0 hu
    cl593 p0
  have cl597 : col 26 = 2 → False := fun a0 =>
    let p0 := fun hu => cl320 hu a0
    cl593 p0
  have cl598 : col 28 = 2 → False := fun a0 =>
    let p0 := fun hu => cl323 hu a0
    cl593 p0
  have cl599 : col 13 = 0 → col 17 ≠ 1 → col 32 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl282 a0 hu
    let p1 := fun hu => cl598 hu
    let p2 := of_not_ne (fun hu => cl114 p0 hu p1)
    let p3 := fun hu => cl337 hu p2
    let p4 := fun hu => cl568 hu
    let p5 := fun hu => cl570 hu
    let p6 := fun hu => cl415 hu p0 p4 p5
    let p7 := of_not_ne (fun hu => cl94 hu p3 p6)
    let p8 := fun hu => cl333 p7 hu
    let p9 := fun hu => cl597 hu
    let p10 := of_not_ne (fun hu => cl106 p8 hu p9)
    let p11 := fun hu => cl190 hu p10
    let p12 := fun hu => cl246 hu p7
    let p13 := fun hu => cl373 hu
    let p14 := fun hu => cl261 hu p7
    let p15 := of_not_ne (fun hu => cl46 p14 p5 hu)
    let p16 := fun hu => cl215 hu p15
    let p17 := of_not_ne (fun hu => cl26 p13 hu p16)
    let p18 := fun hu => cl211 p17 hu
    let p19 := of_not_ne (fun hu => cl38 p12 p18 hu)
    let p20 := fun hu => cl185 hu p19
    let p21 := of_not_ne (fun hu => cl14 hu p11 p20)
    let p22 := fun hu => cl186 p21 hu
    let p23 := fun hu => cl276 a0 hu
    let p24 := of_not_ne (fun hu => cl70 p23 a1 hu)
    let p25 := fun hu => cl167 hu p24
    let p26 := fun hu => cl279 a0 hu
    let p27 := fun hu => cl398 hu p11 p25 p26
    let p28 := of_not_ne (fun hu => cl62 p22 hu p27)
    let p29 := fun hu => cl245 p19 hu
    let p30 := of_not_ne (fun hu => cl392 p28 hu p29)
    let p31 := fun hu => cl162 hu p21
    let p32 := fun hu => cl56 a0 hu
    let p33 := fun hu => cl407 hu p31 a1 p32
    let p34 := of_not_ne (fun hu => cl74 p26 p33 hu)
    let p35 := fun hu => cl308 p34 hu
    let p36 := of_not_ne (fun hu => cl130 hu a2 p35)
    cl330 p30 p36
  have cl600 : col 18 ≠ 0 → col 23 ≠ 0 → col 13 = 2 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl551 a2 a0 hu a3)
    let p1 := of_not_ne (fun hu => cl583 p0 hu a3)
    let p2 := fun hu => cl348 hu p1
    let p3 := fun hu => cl597 hu
    let p4 := of_not_ne (fun hu => cl106 p2 hu p3)
    let p5 := fun hu => cl190 hu p4
    let p6 := fun hu => cl164 p0 hu
    let p7 := of_not_ne (fun hu => cl14 hu p5 p6)
    let p8 := fun hu => cl186 p7 hu
    let p9 := fun hu => cl281 a2 hu
    let p10 := of_not_ne (fun hu => cl74 a0 hu p9)
    let p11 := fun hu => cl295 hu p10
    let p12 := fun hu => cl334 hu p4
    let p13 := of_not_ne (fun hu => cl94 a1 p12 hu)
    let p14 := fun hu => cl263 hu p13
    let p15 := fun hu => cl508 hu p8 p4 p14
    cl62 p8 p11 p15
  have cl601 : col 17 ≠ 1 → col 35 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl364 hu a1
    let p1 := fun hu => cl599 hu a0 p0
    let p2 := fun hu => cl286 hu a1
    let p3 := fun hu => cl325 hu a1
    let p4 := of_not_ne (fun hu => cl591 p1 a0 p2 p3 hu)
    let p5 := fun hu => cl336 hu p4
    let p6 := of_not_ne (fun hu => cl54 p1 p2 hu)
    let p7 := of_not_ne (fun hu => cl600 hu p5 p6 a0)
    let p8 := fun hu => cl306 p7 hu
    let p9 := of_not_ne (fun hu => cl130 p8 p0 hu)
    let p10 := fun hu => cl332 hu p9
    let p11 := fun hu => cl294 hu p7
    let p12 := fun hu => cl478 hu p10 p11
    let p13 := fun hu => cl278 p6 hu
    let p14 := of_not_ne (fun hu => cl70 hu a0 p13)
    let p15 := fun hu => cl165 hu p14
    let p16 := of_not_ne (fun hu => cl593 hu)
    let p17 := fun hu => cl558 p16 p5 hu p8 p11
    let p18 := fun hu => cl583 hu p17 a0
    let p19 := of_not_ne (fun hu => cl6 p15 hu p18)
    let p20 := fun hu => cl163 p19 hu
    let p21 := fun hu => cl597 hu
    cl542 p12 p11 p20 p5 p21
  have cl602 : col 17 = 1 → col 19 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl166 hu a0
    let p1 := fun hu => cl79 hu a1
    let p2 := fun hu => cl223 hu a1
    let p3 := of_not_ne (fun hu => cl571 a0 hu p1 p2)
    let p4 := fun hu => cl173 hu p3
    let p5 := of_not_ne (fun hu => cl6 hu p0 p4)
    let p6 := fun hu => cl162 p5 hu
    let p7 := fun hu => cl304 a0 hu
    let p8 := fun hu => cl568 hu
    let p9 := of_not_ne (fun hu => cl134 hu p7 p8)
    let p10 := fun hu => cl351 hu p9
    let p11 := fun hu => cl598 hu
    let p12 := of_not_ne (fun hu => cl114 p10 hu p11)
    let p13 := fun hu => cl337 hu p12
    let p14 := fun hu => cl570 hu
    let p15 := fun hu => cl415 hu p10 p8 p14
    let p16 := of_not_ne (fun hu => cl94 hu p13 p15)
    let p17 := fun hu => cl333 p16 hu
    let p18 := fun hu => cl597 hu
    let p19 := of_not_ne (fun hu => cl106 p17 hu p18)
    let p20 := fun hu => cl190 hu p19
    let p21 := fun hu => cl246 hu p16
    let p22 := fun hu => cl373 hu
    let p23 := fun hu => cl264 hu p9
    let p24 := of_not_ne (fun hu => cl46 p23 p14 hu)
    let p25 := fun hu => cl215 hu p24
    let p26 := of_not_ne (fun hu => cl26 p22 hu p25)
    let p27 := fun hu => cl211 p26 hu
    let p28 := of_not_ne (fun hu => cl38 p21 p27 hu)
    let p29 := fun hu => cl185 hu p28
    cl14 p6 p20 p29
  have cl603 : col 28 ≠ 0 → col 17 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl601 a1 hu
    let p1 := fun hu => cl460 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl285 hu p2
    let p4 := fun hu => cl598 hu
    let p5 := of_not_ne (fun hu => cl114 a0 hu p4)
    let p6 := fun hu => cl283 hu p5
    let p7 := fun hu => cl595 hu
    cl591 p3 a1 p6 p7 a0
  have cl604 : col 18 = 0 → col 19 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl602 hu a1
    let p1 := fun hu => cl601 p0 hu
    let p2 := fun hu => cl460 hu
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := fun hu => cl231 hu p3
    let p5 := fun hu => cl223 hu a1
    let p6 := of_not_ne (fun hu => cl30 p4 p5 hu)
    let p7 := of_not_ne (fun hu => cl603 hu p0)
    let p8 := fun hu => cl336 hu p7
    let p9 := fun hu => cl597 hu
    let p10 := of_not_ne (fun hu => cl593 hu)
    let p11 := fun hu => cl306 a0 hu
    let p12 := fun hu => cl294 hu a0
    let p13 := fun hu => cl558 p10 p8 hu p11 p12
    let p14 := fun hu => cl583 hu p13 p0
    let p15 := of_not_ne (fun hu => cl548 a0 p8 hu p9 p14)
    let p16 := of_not_ne (fun hu => cl587 p15 hu p11)
    cl230 p6 p16
  have cl605 : col 19 = 1 → False := fun a0 =>
    let p0 := fun hu => cl604 hu a0
    let p1 := fun hu => cl602 hu a0
    let p2 := of_not_ne (fun hu => cl603 hu p1)
    let p3 := fun hu => cl282 hu p2
    let p4 := fun hu => cl336 hu p2
    let p5 := fun hu => cl600 p0 p4 hu p1
    let p6 := of_not_ne (fun hu => cl54 p3 hu p5)
    let p7 := fun hu => cl280 p6 hu
    let p8 := of_not_ne (fun hu => cl74 p0 p7 hu)
    let p9 := fun hu => cl601 p1 hu
    let p10 := fun hu => cl460 hu
    let p11 := of_not_ne (fun hu => cl142 hu p9 p10)
    let p12 := fun hu => cl231 hu p11
    let p13 := fun hu => cl223 hu a0
    let p14 := of_not_ne (fun hu => cl30 p12 p13 hu)
    let p15 := fun hu => cl230 p14 hu
    let p16 := fun hu => cl597 hu
    let p17 := fun hu => cl363 hu p11
    cl586 p8 p15 p16 p17 p4
  have cl606 : col 19 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl605 hu
    let p1 := fun hu => cl596 hu
    cl78 a0 p0 p1
  have cl609 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl312 hu a0
    cl606 p0
  have cl611 : col 17 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl603 hu a0)
    let p1 := fun hu => cl282 hu p0
    let p2 := fun hu => cl336 hu p0
    let p3 := fun hu => cl601 a0 hu
    let p4 := fun hu => cl460 hu
    let p5 := of_not_ne (fun hu => cl142 hu p3 p4)
    let p6 := fun hu => cl605 hu
    let p7 := fun hu => cl609 hu
    let p8 := fun hu => cl585 hu p5 p6 p7
    let p9 := fun hu => cl363 hu p5
    let p10 := fun hu => cl587 hu p8 p9
    let p11 := fun hu => cl597 hu
    let p12 := fun hu => cl583 hu p7 a0
    let p13 := fun hu => cl548 hu p2 p10 p11 p12
    let p14 := fun hu => cl551 hu p13 p12 a0
    let p15 := of_not_ne (fun hu => cl54 p1 hu p14)
    let p16 := fun hu => cl586 hu p8 p11 p9 p2
    let p17 := of_not_ne (fun hu => cl74 p13 hu p16)
    cl280 p15 p17
  have cl615 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl166 a0 hu
    cl611 p0
  have cl617 : col 33 = 1 → False := fun a0 =>
    let p0 := fun hu => cl304 hu a0
    cl611 p0
  have cl619 : col 33 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl617 hu
    let p1 := fun hu => cl568 hu
    cl134 a0 p0 p1
  have cl620 : col 11 = 0 → False := fun a0 =>
    let p0 := fun hu => cl264 a0 hu
    cl619 p0
  have cl621 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl351 a0 hu
    cl619 p0
  have cl622 : col 11 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl620 hu
    let p1 := fun hu => cl570 hu
    cl46 p0 p1 a0
  have cl623 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl263 hu a0
    cl622 p0
  have cl624 : col 28 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl621 hu
    let p1 := fun hu => cl598 hu
    cl114 p0 a0 p1
  have cl625 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl215 a0 hu
    cl622 p0
  have cl627 : col 23 = 1 → False := fun a0 =>
    let p0 := fun hu => cl337 a0 hu
    cl624 p0
  have cl628 : col 6 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl373 hu
    let p1 := fun hu => cl625 hu
    cl26 p0 a0 p1
  have cl629 : col 23 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl627 hu
    let p1 := fun hu => cl623 hu
    cl94 a0 p0 p1
  have cl630 : col 9 = 1 → False := fun a0 =>
    let p0 := fun hu => cl211 hu a0
    cl628 p0
  have cl631 : col 9 = 0 → False := fun a0 =>
    let p0 := fun hu => cl246 a0 hu
    cl629 p0
  have cl632 : col 26 = 0 → False := fun a0 =>
    let p0 := fun hu => cl333 hu a0
    cl629 p0
  have cl633 : col 9 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl631 hu
    let p1 := fun hu => cl630 hu
    cl38 p0 p1 a0
  have cl634 : col 26 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl632 hu
    let p1 := fun hu => cl597 hu
    cl106 p0 a0 p1
  have cl635 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl185 a0 hu
    cl633 p0
  have cl637 : col 3 = 1 → False := fun a0 =>
    let p0 := fun hu => cl190 a0 hu
    cl634 p0
  have cl638 : col 27 = 1 → False := fun a0 =>
    let p0 := fun hu => cl349 hu a0
    cl634 p0
  have cl639 : col 3 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl637 hu
    let p1 := fun hu => cl635 hu
    cl14 a0 p0 p1
  have cl640 : col 27 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl609 hu
    let p1 := fun hu => cl638 hu
    cl110 p0 p1 a0
  have cl641 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl162 a0 hu
    cl639 p0
  have cl643 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl173 a0 hu
    cl640 p0
  have cl644 : False := 
    let p0 := fun hu => cl641 hu
    let p1 := fun hu => cl615 hu
    let p2 := fun hu => cl643 hu
    cl6 p0 p1 p2
  exact cl644
