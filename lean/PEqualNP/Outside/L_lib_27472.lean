import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27472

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

end PEqualNP.Outside.L_lib_27472

open PEqualNP.Outside.L_lib_27472 in
theorem PEqualNP.Outside.L_lib_27472 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 7), (0, 12), (0, 24), (1, 9), (1, 30), (1, 32), (2, 19), (2, 20), (2, 35), (2, 36), (3, 7), (3, 12), (3, 22), (3, 38), (4, 16), (4, 19), (4, 20), (4, 26), (5, 10), (5, 25), (5, 33), (6, 21), (6, 23), (6, 33), (6, 37), (7, 17), (7, 28), (8, 13), (8, 22), (8, 27), (8, 38), (9, 12), (9, 14), (10, 19), (10, 21), (10, 37), (11, 30), (11, 32), (11, 35), (11, 36), (12, 18), (13, 16), (13, 26), (13, 29), (14, 18), (14, 23), (14, 26), (14, 29), (14, 32), (14, 35), (15, 19), (15, 25), (15, 37), (16, 27), (16, 28), (17, 20), (17, 36), (17, 38), (18, 22), (19, 33), (20, 28), (21, 25), (22, 29), (23, 25), (24, 27), (24, 28), (24, 30), (25, 31), (27, 34), (30, 34), (31, 33), (31, 37), (34, 36), (34, 38)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 9) (col0 14) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 7), (0, 12), (0, 24), (1, 9), (1, 30), (1, 32), (2, 19), (2, 20), (2, 35), (2, 36), (3, 7), (3, 12), (3, 22), (3, 38), (4, 16), (4, 19), (4, 20), (4, 26), (5, 10), (5, 25), (5, 33), (6, 21), (6, 23), (6, 33), (6, 37), (7, 17), (7, 28), (8, 13), (8, 22), (8, 27), (8, 38), (9, 12), (9, 14), (10, 19), (10, 21), (10, 37), (11, 30), (11, 32), (11, 35), (11, 36), (12, 18), (13, 16), (13, 26), (13, 29), (14, 18), (14, 23), (14, 26), (14, 29), (14, 32), (14, 35), (15, 19), (15, 25), (15, 37), (16, 27), (16, 28), (17, 20), (17, 36), (17, 38), (18, 22), (19, 33), (20, 28), (21, 25), (22, 29), (23, 25), (24, 27), (24, 28), (24, 30), (25, 31), (27, 34), (30, 34), (31, 33), (31, 37), (34, 36), (34, 38)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 9) (col0 14) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 9 = 0 := perm_left (col0 9) (col0 14)
  have cv0 : col 14 = 1 := perm_right (col0 9) (col0 14) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have cl0 : col 9 ≠ 0 → False := fun h => h cu0
  have cl1 : col 14 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl31 : col 7 = 0 → col 7 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl32 : col 7 = 0 → col 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl72 : col 17 = 0 → col 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl81 : col 19 = 1 → col 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl99 : col 24 = 0 → col 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl100 : col 24 = 0 → col 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl116 : col 28 = 0 → col 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl125 : col 30 = 1 → col 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl159 : col 0 = 1 → col 1 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl160 : col 0 = 2 → col 1 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl161 : col 0 = 0 → col 7 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl162 : col 0 = 1 → col 7 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl163 : col 0 = 2 → col 7 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl165 : col 0 = 1 → col 12 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl166 : col 0 = 2 → col 12 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl167 : col 0 = 0 → col 24 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl168 : col 0 = 1 → col 24 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl169 : col 0 = 2 → col 24 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl170 : col 1 = 0 → col 9 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl174 : col 1 = 1 → col 30 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl175 : col 1 = 2 → col 30 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl178 : col 1 = 2 → col 32 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl179 : col 2 = 0 → col 19 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl181 : col 2 = 2 → col 19 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl182 : col 2 = 0 → col 20 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl183 : col 2 = 1 → col 20 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl184 : col 2 = 2 → col 20 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl185 : col 2 = 0 → col 35 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl187 : col 2 = 2 → col 35 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl188 : col 2 = 0 → col 36 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl189 : col 2 = 1 → col 36 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl190 : col 2 = 2 → col 36 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl191 : col 3 = 0 → col 7 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl192 : col 3 = 1 → col 7 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl193 : col 3 = 2 → col 7 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl195 : col 3 = 1 → col 12 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl196 : col 3 = 2 → col 12 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl197 : col 3 = 0 → col 22 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl198 : col 3 = 1 → col 22 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl199 : col 3 = 2 → col 22 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl200 : col 3 = 0 → col 38 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl201 : col 3 = 1 → col 38 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl202 : col 3 = 2 → col 38 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl203 : col 4 = 0 → col 16 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl204 : col 4 = 1 → col 16 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl205 : col 4 = 2 → col 16 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl206 : col 4 = 0 → col 19 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl208 : col 4 = 2 → col 19 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl209 : col 4 = 0 → col 20 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl210 : col 4 = 1 → col 20 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl211 : col 4 = 2 → col 20 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl212 : col 4 = 0 → col 26 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl214 : col 4 = 2 → col 26 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl215 : col 5 = 0 → col 10 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl217 : col 5 = 2 → col 10 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl219 : col 5 = 1 → col 25 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl221 : col 5 = 0 → col 33 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl223 : col 5 = 2 → col 33 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl224 : col 6 = 0 → col 21 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl225 : col 6 = 1 → col 21 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl226 : col 6 = 2 → col 21 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl227 : col 6 = 0 → col 23 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl229 : col 6 = 2 → col 23 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl230 : col 6 = 0 → col 33 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl232 : col 6 = 2 → col 33 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl233 : col 6 = 0 → col 37 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl234 : col 6 = 1 → col 37 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl235 : col 6 = 2 → col 37 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl236 : col 7 = 0 → col 17 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl237 : col 7 = 1 → col 17 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl238 : col 7 = 2 → col 17 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl239 : col 7 = 0 → col 28 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl240 : col 7 = 1 → col 28 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl241 : col 7 = 2 → col 28 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl242 : col 8 = 0 → col 13 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl243 : col 8 = 1 → col 13 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl244 : col 8 = 2 → col 13 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl246 : col 8 = 1 → col 22 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl247 : col 8 = 2 → col 22 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl248 : col 8 = 0 → col 27 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl249 : col 8 = 1 → col 27 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl250 : col 8 = 2 → col 27 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl251 : col 8 = 0 → col 38 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl252 : col 8 = 1 → col 38 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl253 : col 8 = 2 → col 38 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl254 : col 9 = 0 → col 12 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl261 : col 10 = 1 → col 19 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl263 : col 10 = 0 → col 21 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl265 : col 10 = 2 → col 21 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl266 : col 10 = 0 → col 37 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl268 : col 10 = 2 → col 37 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl269 : col 11 = 0 → col 30 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl270 : col 11 = 1 → col 30 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl271 : col 11 = 2 → col 30 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl272 : col 11 = 0 → col 32 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl275 : col 11 = 0 → col 35 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl277 : col 11 = 2 → col 35 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl279 : col 11 = 1 → col 36 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl280 : col 11 = 2 → col 36 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl283 : col 12 = 2 → col 18 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl284 : col 13 = 0 → col 16 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl285 : col 13 = 1 → col 16 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl286 : col 13 = 2 → col 16 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl287 : col 13 = 0 → col 26 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl289 : col 13 = 2 → col 26 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl290 : col 13 = 0 → col 29 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl292 : col 13 = 2 → col 29 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl294 : col 14 = 1 → col 18 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl297 : col 14 = 1 → col 23 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl300 : col 14 = 1 → col 26 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl303 : col 14 = 1 → col 29 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl306 : col 14 = 1 → col 32 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl309 : col 14 = 1 → col 35 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl312 : col 15 = 1 → col 19 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl314 : col 15 = 0 → col 25 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl316 : col 15 = 2 → col 25 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl317 : col 15 = 0 → col 37 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl319 : col 15 = 2 → col 37 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl320 : col 16 = 0 → col 27 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl321 : col 16 = 1 → col 27 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl322 : col 16 = 2 → col 27 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl323 : col 16 = 0 → col 28 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl324 : col 16 = 1 → col 28 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl325 : col 16 = 2 → col 28 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl326 : col 17 = 0 → col 20 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl327 : col 17 = 1 → col 20 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl328 : col 17 = 2 → col 20 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl329 : col 17 = 0 → col 36 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl330 : col 17 = 1 → col 36 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl331 : col 17 = 2 → col 36 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl332 : col 17 = 0 → col 38 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl333 : col 17 = 1 → col 38 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl334 : col 17 = 2 → col 38 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl335 : col 18 = 0 → col 22 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl339 : col 19 = 1 → col 33 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl341 : col 20 = 0 → col 28 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl342 : col 20 = 1 → col 28 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl343 : col 20 = 2 → col 28 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl344 : col 21 = 0 → col 25 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl345 : col 21 = 1 → col 25 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl346 : col 21 = 2 → col 25 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl347 : col 22 = 0 → col 29 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl349 : col 22 = 2 → col 29 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl350 : col 23 = 0 → col 25 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl352 : col 23 = 2 → col 25 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl353 : col 24 = 0 → col 27 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl354 : col 24 = 1 → col 27 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl355 : col 24 = 2 → col 27 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl356 : col 24 = 0 → col 28 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl357 : col 24 = 1 → col 28 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl358 : col 24 = 2 → col 28 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl359 : col 24 = 0 → col 30 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl360 : col 24 = 1 → col 30 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl361 : col 24 = 2 → col 30 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl362 : col 25 = 0 → col 31 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl363 : col 25 = 1 → col 31 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl364 : col 25 = 2 → col 31 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl365 : col 27 = 0 → col 34 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl366 : col 27 = 1 → col 34 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl367 : col 27 = 2 → col 34 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl368 : col 30 = 0 → col 34 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl369 : col 30 = 1 → col 34 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl370 : col 30 = 2 → col 34 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl371 : col 31 = 0 → col 33 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl373 : col 31 = 2 → col 33 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl374 : col 31 = 0 → col 37 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl375 : col 31 = 1 → col 37 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl376 : col 31 = 2 → col 37 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl377 : col 34 = 0 → col 36 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl378 : col 34 = 1 → col 36 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl379 : col 34 = 2 → col 36 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl380 : col 34 = 0 → col 38 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl381 : col 34 = 1 → col 38 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl382 : col 34 = 2 → col 38 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl387 : col 1 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl170 a0 p0
  have cl388 : col 12 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl254 p0 a0
  have cl389 : col 18 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl294 p0 a0
  have cl390 : col 23 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl297 p0 a0
  have cl391 : col 26 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl300 p0 a0
  have cl392 : col 29 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl303 p0 a0
  have cl393 : col 32 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl306 p0 a0
  have cl394 : col 35 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl309 p0 a0
  have cl396 : col 19 = 1 → col 25 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl312 hu a0
    let p2 := fun hu => cl319 hu a2
    let p3 := of_not_ne (fun hu => cl62 hu p1 p2)
    let p4 := fun hu => cl314 p3 hu
    let p5 := of_not_ne (fun hu => cl102 p4 a1 hu)
    let p6 := fun hu => cl352 hu p5
    let p7 := of_not_ne (fun hu => cl94 hu p0 p6)
    let p8 := fun hu => cl227 hu p7
    let p9 := fun hu => cl261 hu a0
    let p10 := fun hu => cl268 hu a2
    let p11 := of_not_ne (fun hu => cl42 hu p9 p10)
    let p12 := fun hu => cl263 p11 hu
    let p13 := fun hu => cl346 hu p5
    let p14 := of_not_ne (fun hu => cl86 p12 hu p13)
    let p15 := fun hu => cl225 hu p14
    let p16 := fun hu => cl235 hu a2
    cl26 p8 p15 p16
  have cl399 : col 22 = 0 → col 3 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl197 hu a0
    let p2 := of_not_ne (fun hu => cl14 p1 hu a1)
    let p3 := fun hu => cl195 p2 hu
    let p4 := fun hu => cl335 hu a0
    let p5 := fun hu => cl389 hu
    let p6 := of_not_ne (fun hu => cl74 p4 p5 hu)
    let p7 := fun hu => cl283 hu p6
    cl50 p0 p3 p7
  have cl401 : col 28 = 0 → col 16 ≠ 2 → col 20 ≠ 1 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := of_not_ne (fun hu => cl66 p0 hu a1)
    let p2 := fun hu => cl204 hu p1
    let p3 := fun hu => cl341 hu a0
    let p4 := of_not_ne (fun hu => cl82 p3 a2 hu)
    let p5 := fun hu => cl211 hu p4
    cl18 a3 p2 p5
  have cl402 : col 28 = 1 → col 7 ≠ 0 → col 24 ≠ 2 → col 0 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl357 hu a0
    let p1 := of_not_ne (fun hu => cl98 hu p0 a2)
    let p2 := fun hu => cl167 hu p1
    let p3 := fun hu => cl240 hu a0
    let p4 := of_not_ne (fun hu => cl30 a1 p3 hu)
    let p5 := fun hu => cl163 hu p4
    cl2 p2 a3 p5
  have cl404 : col 7 = 0 → col 0 ≠ 1 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl191 hu a0
    let p2 := of_not_ne (fun hu => cl14 p1 hu a2)
    let p3 := fun hu => cl195 p2 hu
    let p4 := fun hu => cl161 hu a0
    let p5 := of_not_ne (fun hu => cl2 p4 a1 hu)
    let p6 := fun hu => cl166 p5 hu
    cl50 p0 p3 p6
  have cl405 : col 16 = 2 → col 13 ≠ 0 → col 27 ≠ 1 → col 8 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl322 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu a2 p0)
    let p2 := fun hu => cl248 hu p1
    let p3 := fun hu => cl286 hu a0
    let p4 := of_not_ne (fun hu => cl54 a1 hu p3)
    let p5 := fun hu => cl243 hu p4
    cl34 p2 p5 a3
  have cl406 : col 28 = 2 → col 20 ≠ 1 → col 7 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl343 hu a0
    let p1 := of_not_ne (fun hu => cl82 hu a1 p0)
    let p2 := fun hu => cl326 hu p1
    let p3 := fun hu => cl241 hu a0
    let p4 := of_not_ne (fun hu => cl30 a2 hu p3)
    let p5 := fun hu => cl237 p4 hu
    cl70 p2 p5 a3
  have cl407 : col 28 = 1 → col 0 ≠ 1 → col 27 ≠ 1 → col 38 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl202 hu a3
    let p1 := fun hu => cl404 hu a1 p0
    let p2 := of_not_ne (fun hu => cl402 a0 p1 hu a1)
    let p3 := fun hu => cl355 p2 hu
    let p4 := of_not_ne (fun hu => cl110 hu a2 p3)
    let p5 := fun hu => cl320 hu p4
    let p6 := fun hu => cl324 hu a0
    let p7 := of_not_ne (fun hu => cl66 p5 p6 hu)
    let p8 := fun hu => cl253 hu a3
    let p9 := of_not_ne (fun hu => cl405 p7 hu a2 p8)
    let p10 := fun hu => cl290 p9 hu
    let p11 := fun hu => cl392 hu
    let p12 := fun hu => cl399 hu p0
    let p13 := fun hu => cl248 hu p4
    let p14 := of_not_ne (fun hu => cl34 p13 hu p8)
    let p15 := fun hu => cl246 p14 hu
    let p16 := of_not_ne (fun hu => cl90 p12 p15 hu)
    let p17 := fun hu => cl349 p16 hu
    cl118 p10 p11 p17
  have cl408 : col 13 = 0 → col 38 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl202 hu a1
    let p1 := fun hu => cl399 hu p0
    let p2 := fun hu => cl242 hu a0
    let p3 := fun hu => cl253 hu a1
    let p4 := of_not_ne (fun hu => cl34 p2 hu p3)
    let p5 := fun hu => cl246 p4 hu
    let p6 := fun hu => cl290 a0 hu
    let p7 := fun hu => cl392 hu
    let p8 := of_not_ne (fun hu => cl118 p6 p7 hu)
    let p9 := fun hu => cl349 hu p8
    cl90 p1 p5 p9
  have cl409 : col 19 = 1 → col 5 ≠ 2 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl261 hu a0
    let p1 := fun hu => cl268 hu a2
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl215 hu p2
    let p4 := of_not_ne (fun hu => cl396 a0 hu a2)
    let p5 := fun hu => cl219 hu p4
    cl22 p3 p5 a1
  have cl410 : col 0 ≠ 1 → col 28 ≠ 0 → col 20 ≠ 1 → col 27 ≠ 1 → col 38 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl407 hu a0 a3 a4
    let p1 := fun hu => cl202 hu a4
    let p2 := fun hu => cl404 hu a0 p1
    let p3 := fun hu => cl334 hu a4
    let p4 := fun hu => cl406 hu a2 p2 p3
    cl114 a1 p0 p4
  have cl411 : col 19 = 0 → col 34 = 1 → col 2 ≠ 2 → col 38 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl366 hu a1
    let p1 := fun hu => cl369 hu a1
    let p2 := fun hu => cl387 hu
    let p3 := fun hu => cl408 hu a3
    let p4 := fun hu => cl253 hu a3
    let p5 := fun hu => cl405 hu p3 p0 p4
    let p6 := fun hu => cl179 hu a0
    let p7 := of_not_ne (fun hu => cl10 p6 hu a2)
    let p8 := fun hu => cl183 p7 hu
    let p9 := fun hu => cl206 hu a0
    let p10 := fun hu => cl401 hu p5 p8 p9
    let p11 := of_not_ne (fun hu => cl410 hu p10 p8 p0 a3)
    let p12 := fun hu => cl159 p11 hu
    let p13 := of_not_ne (fun hu => cl6 p2 p12 hu)
    let p14 := fun hu => cl175 p13 hu
    let p15 := of_not_ne (fun hu => cl122 hu p1 p14)
    let p16 := fun hu => cl359 hu p15
    let p17 := fun hu => cl168 p11 hu
    let p18 := of_not_ne (fun hu => cl98 p16 p17 hu)
    let p19 := fun hu => cl355 p18 hu
    let p20 := of_not_ne (fun hu => cl110 hu p0 p19)
    let p21 := fun hu => cl320 hu p20
    let p22 := fun hu => cl358 p18 hu
    let p23 := of_not_ne (fun hu => cl114 p10 hu p22)
    let p24 := fun hu => cl324 hu p23
    cl66 p21 p24 p5
  have cl412 : col 24 = 2 → col 28 ≠ 0 → col 16 ≠ 2 → col 27 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl355 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu a3 p0)
    let p2 := fun hu => cl320 hu p1
    let p3 := fun hu => cl358 a0 hu
    let p4 := of_not_ne (fun hu => cl114 a1 hu p3)
    let p5 := fun hu => cl324 hu p4
    cl66 p2 p5 a2
  have cl414 : col 19 = 1 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl396 a0 hu a1)
    let p1 := fun hu => cl363 p0 hu
    let p2 := fun hu => cl376 hu a1
    let p3 := of_not_ne (fun hu => cl126 hu p1 p2)
    let p4 := fun hu => cl339 a0 hu
    let p5 := of_not_ne (fun hu => cl409 a0 hu a1)
    let p6 := fun hu => cl223 p5 hu
    let p7 := of_not_ne (fun hu => cl134 hu p4 p6)
    cl371 p3 p7
  have cl415 : col 4 = 0 → col 16 ≠ 2 → col 13 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl203 a0 hu
    let p1 := of_not_ne (fun hu => cl66 p0 hu a1)
    let p2 := fun hu => cl285 hu p1
    let p3 := fun hu => cl212 a0 hu
    let p4 := fun hu => cl391 hu
    let p5 := of_not_ne (fun hu => cl106 p3 p4 hu)
    let p6 := fun hu => cl289 hu p5
    cl54 a2 p2 p6
  have cl416 : col 28 ≠ 0 → col 20 ≠ 1 → col 30 ≠ 1 → col 27 ≠ 1 → col 38 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl410 hu a0 a1 a3 a4)
    let p1 := fun hu => cl168 p0 hu
    let p2 := fun hu => cl408 hu a4
    let p3 := fun hu => cl253 hu a4
    let p4 := fun hu => cl405 hu p2 a3 p3
    let p5 := fun hu => cl412 hu a0 p4 a3
    let p6 := of_not_ne (fun hu => cl98 hu p1 p5)
    let p7 := fun hu => cl359 p6 hu
    let p8 := fun hu => cl387 hu
    let p9 := fun hu => cl159 p0 hu
    let p10 := of_not_ne (fun hu => cl6 p8 p9 hu)
    let p11 := fun hu => cl175 p10 hu
    cl122 p7 a2 p11
  have cl417 : col 34 = 1 → col 2 ≠ 2 → col 19 ≠ 1 → col 38 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl408 hu a3
    let p1 := fun hu => cl366 hu a0
    let p2 := fun hu => cl253 hu a3
    let p3 := fun hu => cl405 hu p0 p1 p2
    let p4 := fun hu => cl415 hu p3 p0
    let p5 := fun hu => cl411 hu a0 a1 a3
    let p6 := of_not_ne (fun hu => cl78 p5 a2 hu)
    let p7 := fun hu => cl208 hu p6
    let p8 := of_not_ne (fun hu => cl18 p4 hu p7)
    let p9 := fun hu => cl210 p8 hu
    let p10 := fun hu => cl401 hu p3 p9 p4
    let p11 := fun hu => cl369 hu a0
    cl416 p10 p9 p11 p1 a3
  have cl419 : col 20 = 1 → col 4 ≠ 0 → col 2 ≠ 2 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl183 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a2)
    let p2 := fun hu => cl179 p1 hu
    let p3 := fun hu => cl210 hu a0
    let p4 := of_not_ne (fun hu => cl18 a1 p3 hu)
    let p5 := fun hu => cl208 p4 hu
    cl78 p2 a3 p5
  have cl420 : col 30 = 1 → col 11 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl270 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu p0 a1)
    let p2 := fun hu => cl272 p1 hu
    let p3 := fun hu => cl393 hu
    let p4 := fun hu => cl387 hu
    let p5 := fun hu => cl174 hu a0
    let p6 := of_not_ne (fun hu => cl6 p4 p5 hu)
    let p7 := fun hu => cl178 p6 hu
    cl130 p2 p3 p7
  have cl421 : col 16 ≠ 2 → col 36 = 2 → col 19 ≠ 1 → col 38 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl408 hu a3
    let p1 := fun hu => cl415 hu a0 p0
    let p2 := fun hu => cl190 hu a1
    let p3 := fun hu => cl419 hu p1 p2 a2
    let p4 := fun hu => cl401 hu a0 p3 p1
    let p5 := fun hu => cl387 hu
    let p6 := fun hu => cl417 hu p2 a2 a3
    let p7 := fun hu => cl379 hu a1
    let p8 := of_not_ne (fun hu => cl138 hu p6 p7)
    let p9 := fun hu => cl368 hu p8
    let p10 := fun hu => cl280 hu a1
    let p11 := fun hu => cl420 hu p10
    let p12 := of_not_ne (fun hu => cl122 p9 p11 hu)
    let p13 := fun hu => cl175 hu p12
    let p14 := of_not_ne (fun hu => cl6 p5 hu p13)
    let p15 := fun hu => cl159 hu p14
    let p16 := fun hu => cl202 hu a3
    let p17 := fun hu => cl404 hu p15 p16
    let p18 := fun hu => cl331 hu a1
    let p19 := fun hu => cl406 hu p3 p17 p18
    let p20 := of_not_ne (fun hu => cl114 p4 hu p19)
    let p21 := fun hu => cl361 hu p12
    cl402 p20 p17 p21 p15
  have cl422 : col 36 = 2 → col 19 ≠ 1 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl421 hu a0 a1 a2)
    let p1 := fun hu => cl408 hu a2
    let p2 := fun hu => cl253 hu a2
    let p3 := of_not_ne (fun hu => cl405 p0 p1 hu p2)
    let p4 := fun hu => cl354 hu p3
    let p5 := fun hu => cl190 hu a0
    let p6 := fun hu => cl417 hu p5 a1 a2
    let p7 := fun hu => cl379 hu a0
    let p8 := of_not_ne (fun hu => cl138 hu p6 p7)
    let p9 := fun hu => cl368 hu p8
    let p10 := fun hu => cl280 hu a0
    let p11 := fun hu => cl420 hu p10
    let p12 := of_not_ne (fun hu => cl122 p9 p11 hu)
    let p13 := fun hu => cl361 hu p12
    let p14 := of_not_ne (fun hu => cl98 hu p4 p13)
    let p15 := fun hu => cl356 p14 hu
    let p16 := fun hu => cl325 p0 hu
    let p17 := of_not_ne (fun hu => cl114 p15 hu p16)
    let p18 := fun hu => cl387 hu
    let p19 := fun hu => cl175 hu p12
    let p20 := of_not_ne (fun hu => cl6 p18 hu p19)
    let p21 := fun hu => cl159 hu p20
    let p22 := fun hu => cl202 hu a2
    let p23 := fun hu => cl404 hu p21 p22
    cl402 p17 p23 p13 p21
  have cl423 : col 30 = 2 → col 7 ≠ 0 → col 24 ≠ 1 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl361 hu a0
    let p1 := of_not_ne (fun hu => cl98 hu a2 p0)
    let p2 := fun hu => cl356 p1 hu
    let p3 := fun hu => cl387 hu
    let p4 := fun hu => cl175 hu a0
    let p5 := of_not_ne (fun hu => cl6 p3 hu p4)
    let p6 := fun hu => cl159 hu p5
    let p7 := fun hu => cl402 hu a1 p0 p6
    cl114 p2 p7 a3
  have cl424 : col 16 = 2 → col 19 ≠ 1 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl408 hu a2
    let p2 := fun hu => cl253 hu a2
    let p3 := of_not_ne (fun hu => cl405 a0 p1 hu p2)
    let p4 := fun hu => cl366 p3 hu
    let p5 := fun hu => cl382 hu a2
    let p6 := of_not_ne (fun hu => cl138 hu p4 p5)
    let p7 := fun hu => cl368 hu p6
    let p8 := fun hu => cl377 p6 hu
    let p9 := fun hu => cl422 hu a1 a2
    let p10 := of_not_ne (fun hu => cl146 p8 hu p9)
    let p11 := fun hu => cl330 hu p10
    let p12 := fun hu => cl334 hu a2
    let p13 := of_not_ne (fun hu => cl70 hu p11 p12)
    let p14 := fun hu => cl236 hu p13
    let p15 := fun hu => cl354 hu p3
    let p16 := fun hu => cl325 a0 hu
    let p17 := fun hu => cl423 hu p14 p15 p16
    let p18 := of_not_ne (fun hu => cl122 p7 hu p17)
    let p19 := of_not_ne (fun hu => cl420 p18 hu)
    let p20 := fun hu => cl277 p19 hu
    let p21 := of_not_ne (fun hu => cl142 hu p0 p20)
    let p22 := fun hu => cl185 hu p21
    let p23 := fun hu => cl189 hu p10
    let p24 := of_not_ne (fun hu => cl10 p22 p23 hu)
    let p25 := fun hu => cl181 p24 hu
    let p26 := of_not_ne (fun hu => cl78 hu a1 p25)
    let p27 := fun hu => cl206 hu p26
    let p28 := fun hu => cl326 p13 hu
    let p29 := fun hu => cl184 p24 hu
    let p30 := of_not_ne (fun hu => cl82 p28 hu p29)
    let p31 := fun hu => cl210 hu p30
    let p32 := fun hu => cl205 hu a0
    cl18 p27 p31 p32
  have cl425 : col 30 = 1 → col 28 ≠ 2 → col 19 ≠ 1 → col 38 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl369 a0 hu
    let p1 := fun hu => cl382 hu a3
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl365 hu p2
    let p4 := fun hu => cl377 p2 hu
    let p5 := fun hu => cl422 hu a2 a3
    let p6 := of_not_ne (fun hu => cl146 p4 hu p5)
    let p7 := fun hu => cl330 hu p6
    let p8 := fun hu => cl334 hu a3
    let p9 := of_not_ne (fun hu => cl70 hu p7 p8)
    let p10 := fun hu => cl326 p9 hu
    let p11 := fun hu => cl394 hu
    let p12 := of_not_ne (fun hu => cl420 a0 hu)
    let p13 := fun hu => cl277 p12 hu
    let p14 := of_not_ne (fun hu => cl142 hu p11 p13)
    let p15 := fun hu => cl185 hu p14
    let p16 := fun hu => cl189 hu p6
    let p17 := of_not_ne (fun hu => cl10 p15 p16 hu)
    let p18 := fun hu => cl184 p17 hu
    let p19 := of_not_ne (fun hu => cl82 p10 hu p18)
    let p20 := fun hu => cl342 p19 hu
    let p21 := of_not_ne (fun hu => cl114 hu p20 a1)
    let p22 := fun hu => cl323 hu p21
    let p23 := fun hu => cl424 hu a2 a3
    let p24 := of_not_ne (fun hu => cl66 p22 hu p23)
    let p25 := fun hu => cl321 p24 hu
    let p26 := fun hu => cl356 hu p21
    let p27 := fun hu => cl360 hu a0
    let p28 := of_not_ne (fun hu => cl98 p26 p27 hu)
    let p29 := fun hu => cl355 p28 hu
    cl110 p3 p25 p29
  have cl427 : col 20 = 1 → col 30 ≠ 1 → col 19 ≠ 1 → col 38 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl424 hu a2 a3
    let p2 := fun hu => cl408 hu a3
    let p3 := fun hu => cl415 hu p1 p2
    let p4 := of_not_ne (fun hu => cl419 a0 p3 hu a2)
    let p5 := fun hu => cl187 p4 hu
    let p6 := of_not_ne (fun hu => cl142 hu p0 p5)
    let p7 := fun hu => cl275 hu p6
    let p8 := fun hu => cl327 hu a0
    let p9 := fun hu => cl334 hu a3
    let p10 := of_not_ne (fun hu => cl70 hu p8 p9)
    let p11 := fun hu => cl329 p10 hu
    let p12 := fun hu => cl422 hu a2 a3
    let p13 := of_not_ne (fun hu => cl146 p11 hu p12)
    let p14 := fun hu => cl279 hu p13
    let p15 := of_not_ne (fun hu => cl46 p7 p14 hu)
    let p16 := fun hu => cl378 hu p13
    let p17 := fun hu => cl382 hu a3
    let p18 := of_not_ne (fun hu => cl138 hu p16 p17)
    let p19 := fun hu => cl368 hu p18
    let p20 := of_not_ne (fun hu => cl122 p19 a1 hu)
    cl271 p15 p20
  have cl428 : col 28 ≠ 2 → col 19 ≠ 1 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl424 hu a1 a2
    let p1 := fun hu => cl425 hu a0 a1 a2
    let p2 := fun hu => cl427 hu p1 a1 a2
    let p3 := fun hu => cl408 hu a2
    let p4 := fun hu => cl415 hu p0 p3
    let p5 := fun hu => cl401 hu p0 p2 p4
    let p6 := of_not_ne (fun hu => cl416 p5 p2 p1 hu a2)
    let p7 := fun hu => cl366 p6 hu
    let p8 := fun hu => cl382 hu a2
    let p9 := of_not_ne (fun hu => cl138 hu p7 p8)
    let p10 := fun hu => cl368 hu p9
    let p11 := of_not_ne (fun hu => cl122 p10 p1 hu)
    let p12 := fun hu => cl354 hu p6
    let p13 := of_not_ne (fun hu => cl423 p11 hu p12 a0)
    let p14 := fun hu => cl377 p9 hu
    let p15 := fun hu => cl422 hu a1 a2
    let p16 := of_not_ne (fun hu => cl146 p14 hu p15)
    let p17 := fun hu => cl330 hu p16
    let p18 := fun hu => cl334 hu a2
    let p19 := of_not_ne (fun hu => cl70 hu p17 p18)
    cl236 p13 p19
  have cl429 : col 30 ≠ 1 → col 19 ≠ 1 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl428 hu a1 a2)
    let p1 := fun hu => cl116 hu p0
    let p2 := fun hu => cl427 hu a0 a1 a2
    let p3 := of_not_ne (fun hu => cl416 p1 p2 a0 hu a2)
    let p4 := fun hu => cl366 p3 hu
    let p5 := fun hu => cl382 hu a2
    let p6 := of_not_ne (fun hu => cl138 hu p4 p5)
    let p7 := fun hu => cl377 p6 hu
    let p8 := fun hu => cl334 hu a2
    let p9 := of_not_ne (fun hu => cl406 p0 p2 hu p8)
    let p10 := fun hu => cl236 p9 hu
    let p11 := of_not_ne (fun hu => cl70 p10 hu p8)
    let p12 := fun hu => cl330 p11 hu
    let p13 := fun hu => cl422 hu a1 a2
    cl146 p7 p12 p13
  have cl430 : col 19 ≠ 1 → col 38 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl429 hu a0 a1)
    let p1 := fun hu => cl360 hu p0
    let p2 := of_not_ne (fun hu => cl428 hu a0 a1)
    let p3 := fun hu => cl358 hu p2
    let p4 := of_not_ne (fun hu => cl98 hu p1 p3)
    let p5 := fun hu => cl167 hu p4
    let p6 := fun hu => cl387 hu
    let p7 := fun hu => cl174 hu p0
    let p8 := of_not_ne (fun hu => cl6 p6 p7 hu)
    let p9 := fun hu => cl160 hu p8
    let p10 := of_not_ne (fun hu => cl2 p5 hu p9)
    let p11 := fun hu => cl162 p10 hu
    let p12 := fun hu => cl241 hu p2
    let p13 := of_not_ne (fun hu => cl30 hu p11 p12)
    let p14 := fun hu => cl369 p0 hu
    let p15 := fun hu => cl382 hu a1
    let p16 := of_not_ne (fun hu => cl138 hu p14 p15)
    let p17 := fun hu => cl377 p16 hu
    let p18 := fun hu => cl422 hu a0 a1
    let p19 := of_not_ne (fun hu => cl146 p17 hu p18)
    let p20 := fun hu => cl330 hu p19
    let p21 := fun hu => cl334 hu a1
    let p22 := of_not_ne (fun hu => cl70 hu p20 p21)
    cl236 p13 p22
  have cl433 : col 37 = 1 → col 33 = 0 → col 25 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl230 hu a1
    let p2 := fun hu => cl234 hu a0
    let p3 := of_not_ne (fun hu => cl26 p1 p2 hu)
    let p4 := fun hu => cl229 p3 hu
    let p5 := of_not_ne (fun hu => cl94 hu p0 p4)
    let p6 := fun hu => cl371 hu a1
    let p7 := fun hu => cl375 hu a0
    let p8 := of_not_ne (fun hu => cl126 p6 p7 hu)
    let p9 := fun hu => cl364 hu p8
    let p10 := of_not_ne (fun hu => cl102 hu a2 p9)
    cl350 p5 p10
  have cl434 : col 33 = 0 → col 25 ≠ 1 → col 19 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl230 hu a0
    let p1 := fun hu => cl433 hu a0 a1
    let p2 := fun hu => cl414 a2 hu
    let p3 := of_not_ne (fun hu => cl150 hu p1 p2)
    let p4 := fun hu => cl317 hu p3
    let p5 := fun hu => cl312 hu a2
    let p6 := of_not_ne (fun hu => cl62 p4 p5 hu)
    let p7 := fun hu => cl316 p6 hu
    let p8 := of_not_ne (fun hu => cl102 hu a1 p7)
    let p9 := fun hu => cl344 hu p8
    let p10 := fun hu => cl266 hu p3
    let p11 := fun hu => cl261 hu a2
    let p12 := of_not_ne (fun hu => cl42 p10 p11 hu)
    let p13 := fun hu => cl265 p12 hu
    let p14 := of_not_ne (fun hu => cl86 p9 hu p13)
    let p15 := fun hu => cl225 hu p14
    let p16 := fun hu => cl350 hu p8
    let p17 := fun hu => cl390 hu
    let p18 := of_not_ne (fun hu => cl94 p16 p17 hu)
    let p19 := fun hu => cl229 hu p18
    cl26 p0 p15 p19
  have cl435 : col 25 = 0 → col 33 = 2 → col 19 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl344 hu a0
    let p1 := fun hu => cl362 a0 hu
    let p2 := fun hu => cl373 hu a1
    let p3 := of_not_ne (fun hu => cl126 p1 hu p2)
    let p4 := fun hu => cl375 p3 hu
    let p5 := fun hu => cl414 a2 hu
    let p6 := of_not_ne (fun hu => cl150 hu p4 p5)
    let p7 := fun hu => cl233 hu p6
    let p8 := fun hu => cl232 hu a1
    let p9 := of_not_ne (fun hu => cl26 p7 hu p8)
    let p10 := fun hu => cl225 p9 hu
    let p11 := fun hu => cl266 hu p6
    let p12 := fun hu => cl261 hu a2
    let p13 := of_not_ne (fun hu => cl42 p11 p12 hu)
    let p14 := fun hu => cl265 p13 hu
    cl86 p0 p10 p14
  have cl436 : col 25 ≠ 1 → col 19 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl434 hu a0 a1
    let p2 := fun hu => cl339 a1 hu
    let p3 := of_not_ne (fun hu => cl134 p1 p2 hu)
    let p4 := fun hu => cl435 hu p3 a1
    let p5 := of_not_ne (fun hu => cl102 p4 a0 hu)
    let p6 := fun hu => cl352 hu p5
    let p7 := of_not_ne (fun hu => cl94 hu p0 p6)
    let p8 := fun hu => cl227 hu p7
    let p9 := fun hu => cl232 hu p3
    let p10 := of_not_ne (fun hu => cl26 p8 hu p9)
    let p11 := fun hu => cl312 hu a1
    let p12 := fun hu => cl316 hu p5
    let p13 := of_not_ne (fun hu => cl62 hu p11 p12)
    let p14 := fun hu => cl317 p13 hu
    let p15 := fun hu => cl414 a1 hu
    let p16 := of_not_ne (fun hu => cl150 p14 hu p15)
    cl234 p10 p16
  have cl437 : col 33 = 2 → col 19 = 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl436 hu a1)
    let p1 := fun hu => cl363 p0 hu
    let p2 := fun hu => cl373 hu a0
    let p3 := of_not_ne (fun hu => cl126 hu p1 p2)
    let p4 := fun hu => cl374 p3 hu
    let p5 := fun hu => cl414 a1 hu
    let p6 := of_not_ne (fun hu => cl150 p4 hu p5)
    let p7 := fun hu => cl234 hu p6
    let p8 := fun hu => cl232 hu a0
    let p9 := of_not_ne (fun hu => cl26 hu p7 p8)
    let p10 := fun hu => cl345 hu p0
    let p11 := fun hu => cl219 hu p0
    let p12 := fun hu => cl223 hu a0
    let p13 := of_not_ne (fun hu => cl22 hu p11 p12)
    let p14 := fun hu => cl215 p13 hu
    let p15 := fun hu => cl261 hu a1
    let p16 := of_not_ne (fun hu => cl42 p14 p15 hu)
    let p17 := fun hu => cl265 p16 hu
    let p18 := of_not_ne (fun hu => cl86 hu p10 p17)
    cl224 p9 p18
  have cl438 : col 19 = 1 → False := fun a0 =>
    let p0 := fun hu => cl339 a0 hu
    let p1 := fun hu => cl437 hu a0
    let p2 := of_not_ne (fun hu => cl134 hu p0 p1)
    let p3 := fun hu => cl230 hu p2
    let p4 := fun hu => cl261 hu a0
    let p5 := fun hu => cl221 hu p2
    let p6 := of_not_ne (fun hu => cl436 hu a0)
    let p7 := fun hu => cl219 hu p6
    let p8 := of_not_ne (fun hu => cl22 p5 p7 hu)
    let p9 := fun hu => cl217 p8 hu
    let p10 := of_not_ne (fun hu => cl42 hu p4 p9)
    let p11 := fun hu => cl266 p10 hu
    let p12 := fun hu => cl414 a0 hu
    let p13 := of_not_ne (fun hu => cl150 p11 hu p12)
    let p14 := fun hu => cl234 hu p13
    let p15 := fun hu => cl263 p10 hu
    let p16 := fun hu => cl345 hu p6
    let p17 := of_not_ne (fun hu => cl86 p15 p16 hu)
    let p18 := fun hu => cl226 hu p17
    cl26 p3 p14 p18
  have cl439 : col 38 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl430 hu a0)
    cl438 p0
  have cl440 : col 17 = 0 → col 30 ≠ 1 → col 28 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl236 hu a0
    let p1 := fun hu => cl72 a0 hu
    let p2 := of_not_ne (fun hu => cl406 a2 hu p0 p1)
    let p3 := fun hu => cl438 hu
    let p4 := of_not_ne (fun hu => cl419 p2 hu a3 p3)
    let p5 := fun hu => cl203 p4 hu
    let p6 := fun hu => cl325 hu a2
    let p7 := of_not_ne (fun hu => cl66 p5 hu p6)
    let p8 := fun hu => cl321 p7 hu
    let p9 := of_not_ne (fun hu => cl415 p4 p6 hu)
    let p10 := fun hu => cl242 hu p9
    let p11 := fun hu => cl332 a0 hu
    let p12 := fun hu => cl439 hu
    let p13 := of_not_ne (fun hu => cl154 p11 hu p12)
    let p14 := fun hu => cl252 hu p13
    let p15 := of_not_ne (fun hu => cl34 p10 p14 hu)
    let p16 := fun hu => cl250 p15 hu
    let p17 := of_not_ne (fun hu => cl110 hu p8 p16)
    let p18 := fun hu => cl365 p17 hu
    let p19 := fun hu => cl381 hu p13
    let p20 := of_not_ne (fun hu => cl138 p18 p19 hu)
    let p21 := fun hu => cl370 hu p20
    let p22 := of_not_ne (fun hu => cl122 hu a1 p21)
    let p23 := fun hu => cl269 hu p22
    let p24 := fun hu => cl329 a0 hu
    let p25 := fun hu => cl379 p20 hu
    let p26 := of_not_ne (fun hu => cl146 p24 hu p25)
    let p27 := fun hu => cl279 hu p26
    let p28 := fun hu => cl183 hu p2
    let p29 := of_not_ne (fun hu => cl10 hu p28 a3)
    let p30 := fun hu => cl185 p29 hu
    let p31 := fun hu => cl394 hu
    let p32 := of_not_ne (fun hu => cl142 p30 p31 hu)
    let p33 := fun hu => cl277 hu p32
    cl46 p23 p27 p33
  have cl441 : col 34 = 2 → col 36 ≠ 2 → col 30 ≠ 1 → col 28 = 2 → col 19 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl370 hu a0
    let p1 := of_not_ne (fun hu => cl122 hu a2 p0)
    let p2 := fun hu => cl269 hu p1
    let p3 := fun hu => cl359 hu p1
    let p4 := fun hu => cl358 hu a3
    let p5 := of_not_ne (fun hu => cl98 p3 hu p4)
    let p6 := fun hu => cl354 p5 hu
    let p7 := fun hu => cl367 hu a0
    let p8 := of_not_ne (fun hu => cl110 hu p6 p7)
    let p9 := fun hu => cl320 hu p8
    let p10 := fun hu => cl325 hu a3
    let p11 := of_not_ne (fun hu => cl66 p9 hu p10)
    let p12 := fun hu => cl204 hu p11
    let p13 := fun hu => cl208 hu a4
    let p14 := of_not_ne (fun hu => cl18 hu p12 p13)
    let p15 := fun hu => cl209 p14 hu
    let p16 := fun hu => cl343 hu a3
    let p17 := of_not_ne (fun hu => cl82 p15 hu p16)
    let p18 := fun hu => cl183 hu p17
    let p19 := fun hu => cl181 hu a4
    let p20 := of_not_ne (fun hu => cl10 hu p18 p19)
    let p21 := fun hu => cl188 p20 hu
    let p22 := of_not_ne (fun hu => cl146 p21 hu a1)
    let p23 := fun hu => cl279 hu p22
    let p24 := fun hu => cl185 p20 hu
    let p25 := fun hu => cl394 hu
    let p26 := of_not_ne (fun hu => cl142 p24 p25 hu)
    let p27 := fun hu => cl277 hu p26
    cl46 p2 p23 p27
  have cl442 : col 34 = 0 → col 36 ≠ 2 → col 28 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl377 a0 hu
    let p1 := of_not_ne (fun hu => cl146 p0 hu a1)
    let p2 := fun hu => cl189 hu p1
    let p3 := of_not_ne (fun hu => cl10 hu p2 a3)
    let p4 := fun hu => cl182 p3 hu
    let p5 := fun hu => cl343 hu a2
    let p6 := of_not_ne (fun hu => cl82 p4 hu p5)
    let p7 := fun hu => cl438 hu
    let p8 := of_not_ne (fun hu => cl419 p6 hu a3 p7)
    let p9 := fun hu => cl325 hu a2
    let p10 := of_not_ne (fun hu => cl415 p8 p9 hu)
    let p11 := fun hu => cl242 hu p10
    let p12 := fun hu => cl380 a0 hu
    let p13 := fun hu => cl439 hu
    let p14 := of_not_ne (fun hu => cl154 p12 hu p13)
    let p15 := fun hu => cl252 hu p14
    let p16 := of_not_ne (fun hu => cl34 p11 p15 hu)
    let p17 := fun hu => cl365 hu a0
    let p18 := fun hu => cl203 p8 hu
    let p19 := of_not_ne (fun hu => cl66 p18 hu p9)
    let p20 := fun hu => cl321 p19 hu
    let p21 := of_not_ne (fun hu => cl110 p17 p20 hu)
    cl250 p16 p21
  have cl443 : col 0 = 1 → col 30 ≠ 1 → col 24 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl168 a0 hu
    let p1 := of_not_ne (fun hu => cl98 hu p0 a2)
    let p2 := fun hu => cl359 p1 hu
    let p3 := fun hu => cl387 hu
    let p4 := fun hu => cl159 a0 hu
    let p5 := of_not_ne (fun hu => cl6 p3 p4 hu)
    let p6 := fun hu => cl175 p5 hu
    cl122 p2 a1 p6
  have cl444 : col 36 ≠ 2 → col 22 ≠ 2 → col 30 = 0 → col 30 ≠ 1 → col 28 = 2 → col 19 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl368 a2 hu
    let p1 := fun hu => cl441 hu a0 a3 a4 a5
    let p2 := of_not_ne (fun hu => cl138 p0 hu p1)
    let p3 := fun hu => cl381 p2 hu
    let p4 := fun hu => cl81 hu a5
    let p5 := fun hu => cl430 p4 hu
    let p6 := of_not_ne (fun hu => cl154 hu p3 p5)
    let p7 := fun hu => cl251 hu p6
    let p8 := fun hu => cl378 p2 hu
    let p9 := of_not_ne (fun hu => cl146 hu p8 a0)
    let p10 := fun hu => cl188 hu p9
    let p11 := fun hu => cl181 hu a5
    let p12 := of_not_ne (fun hu => cl10 p10 hu p11)
    let p13 := fun hu => cl183 p12 hu
    let p14 := fun hu => cl343 hu a4
    let p15 := of_not_ne (fun hu => cl82 hu p13 p14)
    let p16 := fun hu => cl209 hu p15
    let p17 := fun hu => cl208 hu a5
    let p18 := of_not_ne (fun hu => cl18 p16 hu p17)
    let p19 := fun hu => cl204 p18 hu
    let p20 := fun hu => cl325 hu a4
    let p21 := of_not_ne (fun hu => cl66 hu p19 p20)
    let p22 := fun hu => cl320 p21 hu
    let p23 := fun hu => cl359 hu a2
    let p24 := fun hu => cl358 hu a4
    let p25 := of_not_ne (fun hu => cl98 p23 hu p24)
    let p26 := fun hu => cl354 p25 hu
    let p27 := of_not_ne (fun hu => cl110 p22 p26 hu)
    let p28 := fun hu => cl250 hu p27
    let p29 := of_not_ne (fun hu => cl34 p7 hu p28)
    let p30 := fun hu => cl246 p29 hu
    let p31 := of_not_ne (fun hu => cl90 hu p30 a1)
    let p32 := fun hu => cl347 p31 hu
    let p33 := fun hu => cl392 hu
    let p34 := fun hu => cl284 hu p21
    let p35 := fun hu => cl243 p29 hu
    let p36 := of_not_ne (fun hu => cl54 p34 p35 hu)
    let p37 := fun hu => cl292 p36 hu
    cl118 p32 p33 p37
  have cl445 : col 22 ≠ 2 → col 30 = 0 → col 30 ≠ 1 → col 28 = 2 → col 19 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl181 hu a4
    let p1 := fun hu => cl440 hu a2 a3 p0
    let p2 := of_not_ne (fun hu => cl444 hu a0 a1 a2 a3 a4)
    let p3 := fun hu => cl331 hu p2
    let p4 := of_not_ne (fun hu => cl70 p1 hu p3)
    let p5 := fun hu => cl333 p4 hu
    let p6 := fun hu => cl81 hu a4
    let p7 := fun hu => cl430 p6 hu
    let p8 := of_not_ne (fun hu => cl154 hu p5 p7)
    let p9 := fun hu => cl251 hu p8
    let p10 := fun hu => cl327 p4 hu
    let p11 := fun hu => cl343 hu a3
    let p12 := of_not_ne (fun hu => cl82 hu p10 p11)
    let p13 := fun hu => cl209 hu p12
    let p14 := fun hu => cl208 hu a4
    let p15 := of_not_ne (fun hu => cl18 p13 hu p14)
    let p16 := fun hu => cl204 p15 hu
    let p17 := fun hu => cl325 hu a3
    let p18 := of_not_ne (fun hu => cl66 hu p16 p17)
    let p19 := fun hu => cl320 p18 hu
    let p20 := fun hu => cl359 hu a1
    let p21 := fun hu => cl358 hu a3
    let p22 := of_not_ne (fun hu => cl98 p20 hu p21)
    let p23 := fun hu => cl354 p22 hu
    let p24 := of_not_ne (fun hu => cl110 p19 p23 hu)
    let p25 := fun hu => cl250 hu p24
    let p26 := of_not_ne (fun hu => cl34 p9 hu p25)
    let p27 := fun hu => cl246 p26 hu
    let p28 := of_not_ne (fun hu => cl90 hu p27 a0)
    let p29 := fun hu => cl347 p28 hu
    let p30 := fun hu => cl392 hu
    let p31 := fun hu => cl284 hu p18
    let p32 := fun hu => cl243 p26 hu
    let p33 := of_not_ne (fun hu => cl54 p31 p32 hu)
    let p34 := fun hu => cl292 p33 hu
    cl118 p29 p30 p34
  have cl446 : col 30 = 0 → col 30 ≠ 1 → col 28 = 2 → col 19 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl368 a0 hu
    let p1 := fun hu => cl181 hu a3
    let p2 := fun hu => cl440 hu a1 a2 p1
    let p3 := fun hu => cl358 hu a2
    let p4 := fun hu => cl443 hu a1 p3
    let p5 := of_not_ne (fun hu => cl445 hu a0 a1 a2 a3)
    let p6 := fun hu => cl199 hu p5
    let p7 := fun hu => cl404 hu p4 p6
    let p8 := fun hu => cl241 hu a2
    let p9 := of_not_ne (fun hu => cl30 p7 hu p8)
    let p10 := fun hu => cl237 p9 hu
    let p11 := of_not_ne (fun hu => cl70 p2 p10 hu)
    let p12 := fun hu => cl331 p11 hu
    let p13 := fun hu => cl441 hu p12 a1 a2 a3
    let p14 := of_not_ne (fun hu => cl138 p0 hu p13)
    let p15 := fun hu => cl192 hu p9
    let p16 := of_not_ne (fun hu => cl14 hu p15 p6)
    let p17 := fun hu => cl200 p16 hu
    let p18 := fun hu => cl81 hu a3
    let p19 := fun hu => cl430 p18 hu
    let p20 := of_not_ne (fun hu => cl154 p17 hu p19)
    cl381 p14 p20
  have cl447 : col 3 ≠ 2 → col 34 ≠ 2 → col 0 ≠ 1 → col 17 ≠ 0 → col 28 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl404 hu a2 a0
    let p1 := fun hu => cl241 hu a4
    let p2 := of_not_ne (fun hu => cl30 p0 hu p1)
    let p3 := fun hu => cl237 p2 hu
    let p4 := of_not_ne (fun hu => cl70 a3 p3 hu)
    let p5 := fun hu => cl331 p4 hu
    let p6 := fun hu => cl442 hu p5 a4 a5
    let p7 := of_not_ne (fun hu => cl138 p6 hu a1)
    let p8 := fun hu => cl192 hu p2
    let p9 := of_not_ne (fun hu => cl14 hu p8 a0)
    let p10 := fun hu => cl200 p9 hu
    let p11 := fun hu => cl439 hu
    let p12 := of_not_ne (fun hu => cl154 p10 hu p11)
    cl381 p7 p12
  have cl448 : col 36 ≠ 2 → col 30 ≠ 1 → col 28 = 2 → col 19 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl181 hu a3
    let p1 := fun hu => cl442 hu a0 a2 p0
    let p2 := fun hu => cl441 hu a0 a1 a2 a3
    let p3 := of_not_ne (fun hu => cl138 p1 hu p2)
    let p4 := fun hu => cl381 p3 hu
    let p5 := fun hu => cl81 hu a3
    let p6 := fun hu => cl430 p5 hu
    let p7 := of_not_ne (fun hu => cl154 hu p4 p6)
    let p8 := fun hu => cl251 hu p7
    let p9 := fun hu => cl378 p3 hu
    let p10 := of_not_ne (fun hu => cl146 hu p9 a0)
    let p11 := fun hu => cl188 hu p10
    let p12 := of_not_ne (fun hu => cl10 p11 hu p0)
    let p13 := fun hu => cl183 p12 hu
    let p14 := fun hu => cl343 hu a2
    let p15 := of_not_ne (fun hu => cl82 hu p13 p14)
    let p16 := fun hu => cl209 hu p15
    let p17 := fun hu => cl208 hu a3
    let p18 := of_not_ne (fun hu => cl18 p16 hu p17)
    let p19 := fun hu => cl204 p18 hu
    let p20 := fun hu => cl325 hu a2
    let p21 := of_not_ne (fun hu => cl66 hu p19 p20)
    let p22 := fun hu => cl320 p21 hu
    let p23 := fun hu => cl366 hu p3
    let p24 := of_not_ne (fun hu => cl110 p22 p23 hu)
    let p25 := fun hu => cl250 hu p24
    let p26 := of_not_ne (fun hu => cl34 p8 hu p25)
    let p27 := fun hu => cl246 p26 hu
    let p28 := fun hu => cl358 hu a2
    let p29 := fun hu => cl443 hu a1 p28
    let p30 := fun hu => cl440 hu a1 a2 p0
    let p31 := of_not_ne (fun hu => cl447 hu p2 p29 p30 a2 p0)
    let p32 := fun hu => cl199 p31 hu
    let p33 := of_not_ne (fun hu => cl90 hu p27 p32)
    let p34 := fun hu => cl347 p33 hu
    let p35 := fun hu => cl392 hu
    let p36 := fun hu => cl284 hu p21
    let p37 := fun hu => cl243 p26 hu
    let p38 := of_not_ne (fun hu => cl54 p36 p37 hu)
    let p39 := fun hu => cl292 p38 hu
    cl118 p34 p35 p39
  have cl449 : col 30 ≠ 1 → col 28 = 2 → col 19 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl181 hu a2
    let p1 := fun hu => cl440 hu a0 a1 p0
    let p2 := of_not_ne (fun hu => cl448 hu a0 a1 a2)
    let p3 := fun hu => cl331 hu p2
    let p4 := of_not_ne (fun hu => cl70 p1 hu p3)
    let p5 := fun hu => cl333 p4 hu
    let p6 := fun hu => cl81 hu a2
    let p7 := fun hu => cl430 p6 hu
    let p8 := of_not_ne (fun hu => cl154 hu p5 p7)
    let p9 := fun hu => cl251 hu p8
    let p10 := fun hu => cl327 p4 hu
    let p11 := fun hu => cl343 hu a1
    let p12 := of_not_ne (fun hu => cl82 hu p10 p11)
    let p13 := fun hu => cl209 hu p12
    let p14 := fun hu => cl208 hu a2
    let p15 := of_not_ne (fun hu => cl18 p13 hu p14)
    let p16 := fun hu => cl204 p15 hu
    let p17 := fun hu => cl325 hu a1
    let p18 := of_not_ne (fun hu => cl66 hu p16 p17)
    let p19 := fun hu => cl320 p18 hu
    let p20 := fun hu => cl380 hu p8
    let p21 := fun hu => cl446 hu a0 a1 a2
    let p22 := of_not_ne (fun hu => cl122 p21 a0 hu)
    let p23 := fun hu => cl370 p22 hu
    let p24 := of_not_ne (fun hu => cl138 p20 hu p23)
    let p25 := fun hu => cl366 hu p24
    let p26 := of_not_ne (fun hu => cl110 p19 p25 hu)
    let p27 := fun hu => cl250 hu p26
    let p28 := of_not_ne (fun hu => cl34 p9 hu p27)
    let p29 := fun hu => cl246 p28 hu
    let p30 := fun hu => cl358 hu a1
    let p31 := fun hu => cl443 hu a0 p30
    let p32 := of_not_ne (fun hu => cl447 hu p23 p31 p1 a1 p0)
    let p33 := fun hu => cl199 p32 hu
    let p34 := of_not_ne (fun hu => cl90 hu p29 p33)
    let p35 := fun hu => cl347 p34 hu
    let p36 := fun hu => cl392 hu
    let p37 := fun hu => cl284 hu p18
    let p38 := fun hu => cl243 p28 hu
    let p39 := of_not_ne (fun hu => cl54 p37 p38 hu)
    let p40 := fun hu => cl292 p39 hu
    cl118 p35 p36 p40
  have cl450 : col 28 = 2 → col 19 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl449 hu a0 a1)
    let p1 := fun hu => cl360 hu p0
    let p2 := fun hu => cl358 hu a0
    let p3 := of_not_ne (fun hu => cl98 hu p1 p2)
    let p4 := fun hu => cl167 hu p3
    let p5 := fun hu => cl387 hu
    let p6 := fun hu => cl174 hu p0
    let p7 := of_not_ne (fun hu => cl6 p5 p6 hu)
    let p8 := fun hu => cl160 hu p7
    let p9 := of_not_ne (fun hu => cl2 p4 hu p8)
    let p10 := fun hu => cl162 p9 hu
    let p11 := fun hu => cl241 hu a0
    let p12 := of_not_ne (fun hu => cl30 hu p10 p11)
    let p13 := fun hu => cl191 hu p12
    let p14 := fun hu => cl388 hu
    let p15 := fun hu => cl165 p9 hu
    let p16 := of_not_ne (fun hu => cl50 p14 p15 hu)
    let p17 := fun hu => cl196 hu p16
    let p18 := of_not_ne (fun hu => cl14 p13 hu p17)
    let p19 := fun hu => cl201 p18 hu
    let p20 := fun hu => cl81 hu a1
    let p21 := fun hu => cl430 p20 hu
    let p22 := of_not_ne (fun hu => cl154 hu p19 p21)
    let p23 := fun hu => cl251 hu p22
    let p24 := fun hu => cl353 p3 hu
    let p25 := of_not_ne (fun hu => cl420 p0 hu)
    let p26 := fun hu => cl280 p25 hu
    let p27 := fun hu => cl181 hu a1
    let p28 := fun hu => cl442 hu p26 a0 p27
    let p29 := fun hu => cl369 p0 hu
    let p30 := of_not_ne (fun hu => cl138 p28 p29 hu)
    let p31 := fun hu => cl367 hu p30
    let p32 := of_not_ne (fun hu => cl110 p24 hu p31)
    let p33 := fun hu => cl249 hu p32
    let p34 := fun hu => cl399 hu p17
    let p35 := fun hu => cl198 p18 hu
    let p36 := of_not_ne (fun hu => cl90 p34 p35 hu)
    let p37 := fun hu => cl247 hu p36
    cl34 p23 p33 p37
  have cl451 : col 22 = 2 → col 8 ≠ 0 → col 27 ≠ 2 → col 20 ≠ 1 → col 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl247 hu a0
    let p1 := of_not_ne (fun hu => cl34 a1 hu p0)
    let p2 := fun hu => cl249 p1 hu
    let p3 := of_not_ne (fun hu => cl110 hu p2 a2)
    let p4 := fun hu => cl353 hu p3
    let p5 := fun hu => cl392 hu
    let p6 := fun hu => cl349 a0 hu
    let p7 := of_not_ne (fun hu => cl118 hu p5 p6)
    let p8 := fun hu => cl290 hu p7
    let p9 := fun hu => cl405 hu p8 p2 p0
    let p10 := fun hu => cl415 hu p9 p8
    let p11 := fun hu => cl401 hu p9 a3 p10
    let p12 := fun hu => cl412 hu p11 p9 p2
    cl98 p4 a4 p12
  have cl452 : col 7 = 1 → col 17 ≠ 0 → col 20 ≠ 1 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl240 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a3)
    let p2 := fun hu => cl341 hu p1
    let p3 := fun hu => cl237 a0 hu
    let p4 := of_not_ne (fun hu => cl70 a1 p3 hu)
    let p5 := fun hu => cl328 p4 hu
    cl82 p2 a2 p5
  have cl453 : col 3 ≠ 2 → col 22 ≠ 2 → col 3 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl399 hu a0
    let p1 := of_not_ne (fun hu => cl14 a2 hu a0)
    let p2 := fun hu => cl198 p1 hu
    cl90 p0 p2 a1
  have cl454 : col 3 = 2 → col 7 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl193 a0 hu
    let p1 := of_not_ne (fun hu => cl30 hu a1 p0)
    let p2 := fun hu => cl161 hu p1
    let p3 := fun hu => cl388 hu
    let p4 := fun hu => cl196 a0 hu
    let p5 := of_not_ne (fun hu => cl50 p3 hu p4)
    let p6 := fun hu => cl165 hu p5
    cl2 p2 p6 a2
  have cl455 : col 3 ≠ 0 → col 3 ≠ 2 → col 27 ≠ 2 → col 20 ≠ 1 → col 24 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl453 a1 hu a0)
    let p1 := of_not_ne (fun hu => cl14 a0 hu a1)
    let p2 := fun hu => cl201 p1 hu
    let p3 := fun hu => cl439 hu
    let p4 := of_not_ne (fun hu => cl154 hu p2 p3)
    let p5 := fun hu => cl251 hu p4
    cl451 p0 p5 a2 a3 a4
  have cl456 : col 30 = 1 → col 19 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl394 hu
    let p1 := of_not_ne (fun hu => cl420 a0 hu)
    let p2 := fun hu => cl277 p1 hu
    let p3 := of_not_ne (fun hu => cl142 hu p0 p2)
    let p4 := fun hu => cl185 hu p3
    let p5 := fun hu => cl181 hu a1
    let p6 := of_not_ne (fun hu => cl10 p4 hu p5)
    let p7 := fun hu => cl189 p6 hu
    let p8 := fun hu => cl280 p1 hu
    let p9 := of_not_ne (fun hu => cl146 hu p7 p8)
    let p10 := fun hu => cl329 hu p9
    let p11 := fun hu => cl183 p6 hu
    let p12 := fun hu => cl450 hu a1
    let p13 := fun hu => cl452 hu p10 p11 p12
    let p14 := fun hu => cl387 hu
    let p15 := fun hu => cl174 hu a0
    let p16 := of_not_ne (fun hu => cl6 p14 p15 hu)
    let p17 := fun hu => cl160 hu p16
    let p18 := fun hu => cl454 hu p13 p17
    let p19 := fun hu => cl377 hu p9
    let p20 := fun hu => cl369 a0 hu
    let p21 := of_not_ne (fun hu => cl138 p19 p20 hu)
    let p22 := fun hu => cl367 hu p21
    let p23 := fun hu => cl360 hu a0
    let p24 := of_not_ne (fun hu => cl455 hu p18 p22 p11 p23)
    let p25 := fun hu => cl200 p24 hu
    let p26 := fun hu => cl81 hu a1
    let p27 := fun hu => cl430 p26 hu
    let p28 := of_not_ne (fun hu => cl154 p25 hu p27)
    let p29 := fun hu => cl333 hu p28
    let p30 := fun hu => cl191 p24 hu
    let p31 := of_not_ne (fun hu => cl30 p30 p13 hu)
    let p32 := fun hu => cl238 p31 hu
    cl70 p10 p29 p32
  have cl457 : col 30 = 0 → col 36 ≠ 0 → col 34 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl368 a0 hu
    let p1 := of_not_ne (fun hu => cl138 p0 a2 hu)
    let p2 := fun hu => cl379 p1 hu
    let p3 := of_not_ne (fun hu => cl146 a1 hu p2)
    let p4 := fun hu => cl189 hu p3
    let p5 := of_not_ne (fun hu => cl10 hu p4 a3)
    let p6 := fun hu => cl185 p5 hu
    let p7 := fun hu => cl394 hu
    let p8 := fun hu => cl269 hu a0
    let p9 := fun hu => cl279 hu p3
    let p10 := of_not_ne (fun hu => cl46 p8 p9 hu)
    let p11 := fun hu => cl277 p10 hu
    cl142 p6 p7 p11
  have cl458 : col 30 = 2 → col 3 = 0 → col 20 ≠ 1 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl200 a1 hu
    let p1 := fun hu => cl439 hu
    let p2 := of_not_ne (fun hu => cl154 p0 hu p1)
    let p3 := fun hu => cl252 hu p2
    let p4 := fun hu => cl381 hu p2
    let p5 := fun hu => cl370 a0 hu
    let p6 := of_not_ne (fun hu => cl138 hu p4 p5)
    let p7 := fun hu => cl365 hu p6
    let p8 := fun hu => cl191 a1 hu
    let p9 := of_not_ne (fun hu => cl423 a0 p8 hu a3)
    let p10 := fun hu => cl354 p9 hu
    let p11 := of_not_ne (fun hu => cl110 p7 p10 hu)
    let p12 := fun hu => cl250 hu p11
    let p13 := of_not_ne (fun hu => cl34 hu p3 p12)
    let p14 := fun hu => cl357 p9 hu
    let p15 := of_not_ne (fun hu => cl114 hu p14 a3)
    let p16 := fun hu => cl322 hu p11
    let p17 := of_not_ne (fun hu => cl401 p15 p16 a2 hu)
    let p18 := of_not_ne (fun hu => cl415 p17 p16 hu)
    cl242 p13 p18
  have cl459 : col 3 = 0 → col 20 ≠ 1 → col 19 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl191 a0 hu
    let p1 := fun hu => cl456 hu a2
    let p2 := fun hu => cl450 hu a2
    let p3 := fun hu => cl458 hu a0 a1 p2
    let p4 := of_not_ne (fun hu => cl122 hu p1 p3)
    let p5 := fun hu => cl200 a0 hu
    let p6 := fun hu => cl81 hu a2
    let p7 := fun hu => cl430 p6 hu
    let p8 := of_not_ne (fun hu => cl154 p5 hu p7)
    let p9 := fun hu => cl381 hu p8
    let p10 := fun hu => cl181 hu a2
    let p11 := of_not_ne (fun hu => cl457 p4 hu p9 p10)
    let p12 := fun hu => cl329 hu p11
    let p13 := fun hu => cl452 hu p12 a1 p2
    let p14 := of_not_ne (fun hu => cl30 p0 p13 hu)
    let p15 := fun hu => cl333 hu p8
    let p16 := of_not_ne (fun hu => cl70 p12 p15 hu)
    cl238 p14 p16
  have cl460 : col 3 ≠ 2 → col 20 ≠ 1 → col 19 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl392 hu
    let p1 := fun hu => cl459 hu a1 a2
    let p2 := of_not_ne (fun hu => cl453 a0 hu p1)
    let p3 := fun hu => cl349 p2 hu
    let p4 := of_not_ne (fun hu => cl118 hu p0 p3)
    let p5 := fun hu => cl290 hu p4
    let p6 := of_not_ne (fun hu => cl14 p1 hu a0)
    let p7 := fun hu => cl201 p6 hu
    let p8 := fun hu => cl81 hu a2
    let p9 := fun hu => cl430 p8 hu
    let p10 := of_not_ne (fun hu => cl154 hu p7 p9)
    let p11 := fun hu => cl251 hu p10
    let p12 := fun hu => cl247 hu p2
    let p13 := of_not_ne (fun hu => cl34 p11 hu p12)
    let p14 := fun hu => cl249 p13 hu
    let p15 := fun hu => cl405 hu p5 p14 p12
    let p16 := fun hu => cl415 hu p15 p5
    let p17 := fun hu => cl401 hu p15 a1 p16
    let p18 := fun hu => cl450 hu a2
    let p19 := of_not_ne (fun hu => cl114 p17 hu p18)
    let p20 := fun hu => cl456 hu a2
    let p21 := fun hu => cl412 hu p17 p15 p14
    let p22 := fun hu => cl443 hu p20 p21
    let p23 := fun hu => cl388 hu
    let p24 := fun hu => cl195 p6 hu
    let p25 := of_not_ne (fun hu => cl50 p23 p24 hu)
    let p26 := fun hu => cl166 hu p25
    let p27 := of_not_ne (fun hu => cl2 hu p22 p26)
    let p28 := fun hu => cl161 p27 hu
    cl402 p19 p28 p21 p22
  have cl461 : col 7 ≠ 0 → col 20 ≠ 1 → col 19 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl460 hu a1 a2)
    let p1 := fun hu => cl193 p0 hu
    let p2 := of_not_ne (fun hu => cl30 a0 hu p1)
    let p3 := fun hu => cl450 hu a2
    let p4 := of_not_ne (fun hu => cl452 p2 hu a1 p3)
    let p5 := fun hu => cl332 p4 hu
    let p6 := fun hu => cl81 hu a2
    let p7 := fun hu => cl430 p6 hu
    let p8 := of_not_ne (fun hu => cl154 p5 hu p7)
    let p9 := fun hu => cl252 hu p8
    let p10 := fun hu => cl381 hu p8
    let p11 := fun hu => cl329 p4 hu
    let p12 := fun hu => cl181 hu a2
    let p13 := fun hu => cl457 hu p11 p10 p12
    let p14 := fun hu => cl456 hu a2
    let p15 := of_not_ne (fun hu => cl122 p13 p14 hu)
    let p16 := fun hu => cl370 p15 hu
    let p17 := of_not_ne (fun hu => cl138 hu p10 p16)
    let p18 := fun hu => cl365 hu p17
    let p19 := of_not_ne (fun hu => cl423 p15 a0 hu p3)
    let p20 := fun hu => cl354 p19 hu
    let p21 := of_not_ne (fun hu => cl110 p18 p20 hu)
    let p22 := fun hu => cl250 hu p21
    let p23 := of_not_ne (fun hu => cl34 hu p9 p22)
    let p24 := fun hu => cl240 p2 hu
    let p25 := of_not_ne (fun hu => cl114 hu p24 p3)
    let p26 := fun hu => cl322 hu p21
    let p27 := of_not_ne (fun hu => cl401 p25 p26 a1 hu)
    let p28 := of_not_ne (fun hu => cl415 p27 p26 hu)
    cl242 p23 p28
  have cl462 : col 38 = 1 → col 34 ≠ 2 → col 17 ≠ 0 → col 20 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl333 hu a0
    let p1 := of_not_ne (fun hu => cl70 a2 p0 hu)
    let p2 := fun hu => cl328 p1 hu
    let p3 := of_not_ne (fun hu => cl82 hu a3 p2)
    let p4 := fun hu => cl182 hu p3
    let p5 := fun hu => cl381 hu a0
    let p6 := of_not_ne (fun hu => cl138 hu p5 a1)
    let p7 := fun hu => cl377 p6 hu
    let p8 := fun hu => cl331 p1 hu
    let p9 := of_not_ne (fun hu => cl146 p7 hu p8)
    let p10 := fun hu => cl189 hu p9
    cl10 p4 p10 a4
  have cl463 : col 20 ≠ 1 → col 19 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl461 hu a0 a1)
    let p1 := fun hu => cl239 p0 hu
    let p2 := fun hu => cl450 hu a1
    let p3 := of_not_ne (fun hu => cl114 p1 hu p2)
    let p4 := fun hu => cl357 hu p3
    let p5 := of_not_ne (fun hu => cl460 hu a0 a1)
    let p6 := fun hu => cl31 p0 hu
    let p7 := of_not_ne (fun hu => cl454 p5 p6 hu)
    let p8 := fun hu => cl169 p7 hu
    let p9 := of_not_ne (fun hu => cl98 hu p4 p8)
    let p10 := fun hu => cl359 p9 hu
    let p11 := fun hu => cl456 hu a1
    let p12 := of_not_ne (fun hu => cl122 p10 p11 hu)
    let p13 := fun hu => cl370 p12 hu
    let p14 := fun hu => cl236 p0 hu
    let p15 := fun hu => cl181 hu a1
    let p16 := fun hu => cl462 hu p13 p14 a0 p15
    let p17 := fun hu => cl81 hu a1
    let p18 := fun hu => cl430 p17 hu
    let p19 := of_not_ne (fun hu => cl154 hu p16 p18)
    let p20 := fun hu => cl251 hu p19
    let p21 := fun hu => cl353 p9 hu
    let p22 := fun hu => cl380 hu p19
    let p23 := of_not_ne (fun hu => cl138 p22 hu p13)
    let p24 := fun hu => cl366 hu p23
    let p25 := of_not_ne (fun hu => cl110 p21 p24 hu)
    let p26 := fun hu => cl250 hu p25
    let p27 := of_not_ne (fun hu => cl34 p20 hu p26)
    let p28 := fun hu => cl246 p27 hu
    let p29 := fun hu => cl199 p5 hu
    let p30 := of_not_ne (fun hu => cl90 hu p28 p29)
    let p31 := fun hu => cl347 p30 hu
    let p32 := fun hu => cl392 hu
    let p33 := fun hu => cl324 hu p3
    let p34 := fun hu => cl322 hu p25
    let p35 := of_not_ne (fun hu => cl66 hu p33 p34)
    let p36 := fun hu => cl284 hu p35
    let p37 := fun hu => cl243 p27 hu
    let p38 := of_not_ne (fun hu => cl54 p36 p37 hu)
    let p39 := fun hu => cl292 p38 hu
    cl118 p31 p32 p39
  have cl464 : col 38 = 0 → col 19 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl463 hu a1)
    let p1 := fun hu => cl183 hu p0
    let p2 := fun hu => cl181 hu a1
    let p3 := of_not_ne (fun hu => cl10 hu p1 p2)
    let p4 := fun hu => cl188 p3 hu
    let p5 := fun hu => cl332 hu a0
    let p6 := fun hu => cl327 hu p0
    let p7 := of_not_ne (fun hu => cl70 p5 p6 hu)
    let p8 := fun hu => cl331 p7 hu
    let p9 := of_not_ne (fun hu => cl146 p4 hu p8)
    let p10 := fun hu => cl378 hu p9
    let p11 := fun hu => cl457 hu p4 p10 p2
    let p12 := fun hu => cl456 hu a1
    let p13 := of_not_ne (fun hu => cl122 p11 p12 hu)
    let p14 := fun hu => cl380 hu a0
    let p15 := of_not_ne (fun hu => cl138 p14 p10 hu)
    cl370 p13 p15
  have cl465 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl464 hu a0
    let p1 := fun hu => cl81 hu a0
    let p2 := fun hu => cl430 p1 hu
    let p3 := of_not_ne (fun hu => cl154 p0 hu p2)
    let p4 := fun hu => cl252 hu p3
    let p5 := fun hu => cl381 hu p3
    let p6 := of_not_ne (fun hu => cl463 hu a0)
    let p7 := fun hu => cl183 hu p6
    let p8 := fun hu => cl181 hu a0
    let p9 := of_not_ne (fun hu => cl10 hu p7 p8)
    let p10 := fun hu => cl188 p9 hu
    let p11 := fun hu => cl457 hu p10 p5 p8
    let p12 := fun hu => cl456 hu a0
    let p13 := of_not_ne (fun hu => cl122 p11 p12 hu)
    let p14 := fun hu => cl370 p13 hu
    let p15 := of_not_ne (fun hu => cl138 hu p5 p14)
    let p16 := fun hu => cl365 hu p15
    let p17 := fun hu => cl342 p6 hu
    let p18 := fun hu => cl450 hu a0
    let p19 := of_not_ne (fun hu => cl114 hu p17 p18)
    let p20 := fun hu => cl239 hu p19
    let p21 := of_not_ne (fun hu => cl423 p13 p20 hu p18)
    let p22 := fun hu => cl354 p21 hu
    let p23 := of_not_ne (fun hu => cl110 p16 p22 hu)
    let p24 := fun hu => cl250 hu p23
    let p25 := of_not_ne (fun hu => cl34 hu p4 p24)
    let p26 := of_not_ne (fun hu => cl419 p6 hu p8 p1)
    let p27 := fun hu => cl322 hu p23
    let p28 := of_not_ne (fun hu => cl415 p26 p27 hu)
    cl242 p25 p28
  have cl466 : col 19 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl465 hu
    cl78 a0 p0 p1
  have cl467 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl179 a0 hu
    cl466 p0
  have cl468 : col 4 = 0 → False := fun a0 =>
    let p0 := fun hu => cl206 a0 hu
    cl466 p0
  have cl472 : col 36 = 1 → col 11 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl279 hu a0
    let p1 := of_not_ne (fun hu => cl46 hu p0 a1)
    let p2 := fun hu => cl275 p1 hu
    let p3 := fun hu => cl394 hu
    let p4 := fun hu => cl467 hu
    let p5 := fun hu => cl189 hu a0
    let p6 := of_not_ne (fun hu => cl10 p4 p5 hu)
    let p7 := fun hu => cl187 p6 hu
    cl142 p2 p3 p7
  have cl473 : col 30 = 2 → col 38 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl370 a0 hu
    let p1 := fun hu => cl468 hu
    let p2 := fun hu => cl381 hu a1
    let p3 := of_not_ne (fun hu => cl138 hu p2 p0)
    let p4 := fun hu => cl377 p3 hu
    let p5 := fun hu => cl271 hu a0
    let p6 := fun hu => cl472 hu p5
    let p7 := of_not_ne (fun hu => cl146 p4 p6 hu)
    let p8 := fun hu => cl190 hu p7
    let p9 := fun hu => cl438 hu
    let p10 := fun hu => cl419 hu p1 p8 p9
    let p11 := of_not_ne (fun hu => cl462 a1 p0 hu p10 p8)
    let p12 := fun hu => cl236 hu p11
    let p13 := fun hu => cl361 hu a0
    let p14 := fun hu => cl125 hu a0
    let p15 := fun hu => cl443 hu p14 p13
    let p16 := fun hu => cl402 hu p12 p13 p15
    let p17 := fun hu => cl331 hu p7
    let p18 := fun hu => cl406 hu p10 p12 p17
    let p19 := of_not_ne (fun hu => cl114 hu p16 p18)
    let p20 := of_not_ne (fun hu => cl401 p19 hu p10 p1)
    let p21 := fun hu => cl365 hu p3
    let p22 := of_not_ne (fun hu => cl423 a0 p12 hu p18)
    let p23 := fun hu => cl354 p22 hu
    let p24 := of_not_ne (fun hu => cl110 p21 p23 hu)
    cl322 p20 p24
  have cl474 : col 36 ≠ 0 → col 2 ≠ 2 → col 38 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl381 hu a2
    let p1 := fun hu => cl457 hu a0 p0 a1
    let p2 := fun hu => cl473 hu a2
    let p3 := of_not_ne (fun hu => cl122 p1 hu p2)
    let p4 := of_not_ne (fun hu => cl420 p3 hu)
    let p5 := fun hu => cl467 hu
    let p6 := of_not_ne (fun hu => cl10 p5 hu a1)
    let p7 := fun hu => cl189 p6 hu
    let p8 := of_not_ne (fun hu => cl146 a0 p7 hu)
    cl280 p4 p8
  have cl475 : col 28 = 2 → col 24 ≠ 0 → col 27 ≠ 2 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl358 hu a0
    let p1 := of_not_ne (fun hu => cl98 a1 hu p0)
    let p2 := fun hu => cl354 p1 hu
    let p3 := of_not_ne (fun hu => cl110 hu p2 a2)
    let p4 := fun hu => cl320 hu p3
    let p5 := fun hu => cl325 hu a0
    let p6 := of_not_ne (fun hu => cl66 p4 hu p5)
    let p7 := fun hu => cl285 hu p6
    let p8 := fun hu => cl248 hu p3
    let p9 := of_not_ne (fun hu => cl34 p8 a3 hu)
    let p10 := fun hu => cl244 p9 hu
    let p11 := of_not_ne (fun hu => cl54 hu p7 p10)
    let p12 := fun hu => cl287 p11 hu
    let p13 := fun hu => cl391 hu
    let p14 := fun hu => cl468 hu
    let p15 := fun hu => cl204 hu p6
    let p16 := of_not_ne (fun hu => cl18 p14 p15 hu)
    let p17 := fun hu => cl214 p16 hu
    cl106 p12 p13 p17
  have cl476 : col 24 ≠ 0 → col 28 ≠ 0 → col 27 ≠ 2 → col 7 ≠ 2 → col 17 ≠ 0 → col 20 ≠ 1 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl475 hu a0 a2 a6
    let p1 := of_not_ne (fun hu => cl114 a1 hu p0)
    let p2 := fun hu => cl240 hu p1
    let p3 := of_not_ne (fun hu => cl30 hu p2 a3)
    let p4 := fun hu => cl191 hu p3
    let p5 := fun hu => cl357 hu p1
    let p6 := of_not_ne (fun hu => cl98 a0 p5 hu)
    let p7 := fun hu => cl169 hu p6
    let p8 := fun hu => cl454 hu p2 p7
    cl455 p4 p8 a2 a5 p5
  have cl477 : col 2 ≠ 2 → col 38 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl467 hu
    let p1 := of_not_ne (fun hu => cl10 p0 hu a0)
    let p2 := fun hu => cl183 p1 hu
    let p3 := of_not_ne (fun hu => cl474 hu a0 a1)
    let p4 := fun hu => cl329 hu p3
    let p5 := fun hu => cl333 hu a1
    let p6 := of_not_ne (fun hu => cl70 p4 p5 hu)
    let p7 := fun hu => cl328 p6 hu
    let p8 := of_not_ne (fun hu => cl82 hu p2 p7)
    let p9 := fun hu => cl341 p8 hu
    let p10 := of_not_ne (fun hu => cl462 a1 hu p4 p2 a0)
    let p11 := fun hu => cl367 hu p10
    let p12 := fun hu => cl238 hu p6
    let p13 := fun hu => cl252 hu a1
    let p14 := of_not_ne (fun hu => cl476 hu p9 p11 p12 p4 p2 p13)
    let p15 := fun hu => cl167 hu p14
    let p16 := fun hu => cl387 hu
    let p17 := fun hu => cl359 p14 hu
    let p18 := fun hu => cl473 hu a1
    let p19 := of_not_ne (fun hu => cl122 p17 hu p18)
    let p20 := fun hu => cl174 hu p19
    let p21 := of_not_ne (fun hu => cl6 p16 p20 hu)
    let p22 := fun hu => cl160 hu p21
    let p23 := of_not_ne (fun hu => cl2 p15 hu p22)
    let p24 := fun hu => cl162 p23 hu
    let p25 := fun hu => cl454 hu p24 p22
    let p26 := fun hu => cl99 p14 hu
    let p27 := of_not_ne (fun hu => cl455 hu p25 p11 p2 p26)
    let p28 := of_not_ne (fun hu => cl30 hu p24 p12)
    cl191 p27 p28
  have cl478 : col 7 ≠ 1 → col 7 ≠ 2 → col 0 ≠ 2 → col 3 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl30 hu a0 a1)
    let p1 := fun hu => cl191 hu p0
    let p2 := fun hu => cl454 hu a0 a2
    cl14 p1 a3 p2
  have cl479 : col 27 ≠ 2 → col 24 ≠ 0 → col 7 = 1 → col 17 ≠ 0 → col 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl240 a2 hu
    let p1 := fun hu => cl475 hu a1 a0 a4
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl323 hu p2
    let p4 := fun hu => cl468 hu
    let p5 := of_not_ne (fun hu => cl452 a2 a3 hu p1)
    let p6 := fun hu => cl210 hu p5
    let p7 := of_not_ne (fun hu => cl18 p4 p6 hu)
    let p8 := fun hu => cl205 p7 hu
    let p9 := of_not_ne (fun hu => cl66 p3 hu p8)
    let p10 := fun hu => cl321 p9 hu
    let p11 := of_not_ne (fun hu => cl110 hu p10 a0)
    let p12 := fun hu => cl248 hu p11
    let p13 := fun hu => cl391 hu
    let p14 := fun hu => cl214 p7 hu
    let p15 := of_not_ne (fun hu => cl106 hu p13 p14)
    let p16 := fun hu => cl287 hu p15
    let p17 := fun hu => cl285 hu p9
    let p18 := of_not_ne (fun hu => cl54 p16 p17 hu)
    let p19 := fun hu => cl244 hu p18
    cl34 p12 a4 p19
  have cl480 : col 17 ≠ 0 → col 30 = 1 → col 38 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl333 hu a2
    let p1 := of_not_ne (fun hu => cl70 a0 p0 hu)
    let p2 := fun hu => cl238 hu p1
    let p3 := fun hu => cl387 hu
    let p4 := fun hu => cl174 hu a1
    let p5 := of_not_ne (fun hu => cl6 p3 p4 hu)
    let p6 := fun hu => cl160 hu p5
    let p7 := fun hu => cl201 hu a2
    let p8 := of_not_ne (fun hu => cl478 hu p2 p6 p7)
    let p9 := fun hu => cl162 hu p8
    let p10 := of_not_ne (fun hu => cl2 hu p9 p6)
    let p11 := fun hu => cl167 p10 hu
    let p12 := fun hu => cl360 hu a1
    let p13 := of_not_ne (fun hu => cl98 p11 p12 hu)
    let p14 := fun hu => cl252 hu a2
    let p15 := of_not_ne (fun hu => cl479 hu p11 p8 a0 p14)
    cl355 p13 p15
  have cl481 : col 24 = 2 → col 20 = 1 → col 8 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl342 a1 hu
    let p1 := fun hu => cl358 a0 hu
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl323 hu p2
    let p4 := fun hu => cl468 hu
    let p5 := fun hu => cl210 hu a1
    let p6 := of_not_ne (fun hu => cl18 p4 p5 hu)
    let p7 := fun hu => cl205 p6 hu
    let p8 := of_not_ne (fun hu => cl66 p3 hu p7)
    let p9 := fun hu => cl321 p8 hu
    let p10 := fun hu => cl355 a0 hu
    let p11 := of_not_ne (fun hu => cl110 hu p9 p10)
    let p12 := fun hu => cl248 hu p11
    let p13 := fun hu => cl391 hu
    let p14 := fun hu => cl214 p6 hu
    let p15 := of_not_ne (fun hu => cl106 hu p13 p14)
    let p16 := fun hu => cl287 hu p15
    let p17 := fun hu => cl285 hu p8
    let p18 := of_not_ne (fun hu => cl54 p16 p17 hu)
    let p19 := fun hu => cl244 hu p18
    cl34 p12 a2 p19
  have cl482 : col 30 = 1 → col 38 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl360 hu a0
    let p1 := of_not_ne (fun hu => cl480 hu a0 a1)
    let p2 := fun hu => cl326 p1 hu
    let p3 := of_not_ne (fun hu => cl477 hu a1)
    let p4 := fun hu => cl184 p3 hu
    let p5 := of_not_ne (fun hu => cl82 p2 hu p4)
    let p6 := fun hu => cl252 hu a1
    let p7 := fun hu => cl481 hu p5 p6
    let p8 := of_not_ne (fun hu => cl98 hu p0 p7)
    let p9 := fun hu => cl167 hu p8
    let p10 := fun hu => cl387 hu
    let p11 := fun hu => cl174 hu a0
    let p12 := of_not_ne (fun hu => cl6 p10 p11 hu)
    let p13 := fun hu => cl160 hu p12
    let p14 := of_not_ne (fun hu => cl2 p9 hu p13)
    let p15 := fun hu => cl162 p14 hu
    let p16 := fun hu => cl356 p8 hu
    let p17 := fun hu => cl342 p5 hu
    let p18 := of_not_ne (fun hu => cl114 p16 p17 hu)
    let p19 := fun hu => cl241 hu p18
    let p20 := fun hu => cl201 hu a1
    cl478 p15 p19 p13 p20
  have cl483 : col 20 ≠ 1 → col 38 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl482 hu a1
    let p1 := fun hu => cl473 hu a1
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl359 hu p2
    let p4 := of_not_ne (fun hu => cl477 hu a1)
    let p5 := fun hu => cl184 p4 hu
    let p6 := of_not_ne (fun hu => cl82 hu a0 p5)
    let p7 := fun hu => cl341 p6 hu
    let p8 := fun hu => cl368 p2 hu
    let p9 := fun hu => cl381 hu a1
    let p10 := of_not_ne (fun hu => cl138 p8 p9 hu)
    let p11 := fun hu => cl367 hu p10
    let p12 := fun hu => cl326 hu p6
    let p13 := fun hu => cl252 hu a1
    let p14 := of_not_ne (fun hu => cl476 p3 p7 p11 hu p12 a0 p13)
    let p15 := fun hu => cl333 hu a1
    let p16 := of_not_ne (fun hu => cl70 p12 p15 hu)
    cl238 p14 p16
  have cl484 : col 38 = 1 → False := fun a0 =>
    let p0 := fun hu => cl391 hu
    let p1 := fun hu => cl468 hu
    let p2 := of_not_ne (fun hu => cl483 hu a0)
    let p3 := fun hu => cl210 hu p2
    let p4 := of_not_ne (fun hu => cl18 p1 p3 hu)
    let p5 := fun hu => cl214 p4 hu
    let p6 := of_not_ne (fun hu => cl106 hu p0 p5)
    let p7 := fun hu => cl287 hu p6
    let p8 := fun hu => cl482 hu a0
    let p9 := fun hu => cl473 hu a0
    let p10 := of_not_ne (fun hu => cl122 hu p8 p9)
    let p11 := fun hu => cl359 hu p10
    let p12 := fun hu => cl252 hu a0
    let p13 := fun hu => cl481 hu p2 p12
    let p14 := of_not_ne (fun hu => cl98 p11 hu p13)
    let p15 := fun hu => cl354 p14 hu
    let p16 := fun hu => cl368 p10 hu
    let p17 := fun hu => cl381 hu a0
    let p18 := of_not_ne (fun hu => cl138 p16 p17 hu)
    let p19 := fun hu => cl367 hu p18
    let p20 := of_not_ne (fun hu => cl110 hu p15 p19)
    let p21 := fun hu => cl320 hu p20
    let p22 := fun hu => cl205 p4 hu
    let p23 := of_not_ne (fun hu => cl66 p21 hu p22)
    let p24 := fun hu => cl285 hu p23
    let p25 := fun hu => cl248 hu p20
    let p26 := of_not_ne (fun hu => cl34 p25 p12 hu)
    let p27 := fun hu => cl244 p26 hu
    cl54 p7 p24 p27
  have cl485 : col 38 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl484 hu
    let p1 := fun hu => cl439 hu
    cl154 a0 p0 p1
  have cl486 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl200 a0 hu
    cl485 p0
  have cl487 : col 8 = 0 → False := fun a0 =>
    let p0 := fun hu => cl251 a0 hu
    cl485 p0
  have cl488 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl332 a0 hu
    cl485 p0
  have cl489 : col 34 = 0 → False := fun a0 =>
    let p0 := fun hu => cl380 a0 hu
    cl485 p0
  have cl490 : col 24 ≠ 0 → col 8 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl487 hu
    let p1 := of_not_ne (fun hu => cl34 p0 a1 hu)
    let p2 := fun hu => cl250 p1 hu
    let p3 := fun hu => cl488 hu
    let p4 := fun hu => cl479 p2 a0 hu p3 a1
    let p5 := fun hu => cl247 p1 hu
    let p6 := fun hu => cl486 hu
    let p7 := of_not_ne (fun hu => cl453 hu p5 p6)
    let p8 := fun hu => cl193 p7 hu
    let p9 := of_not_ne (fun hu => cl30 hu p4 p8)
    let p10 := fun hu => cl239 p9 hu
    let p11 := of_not_ne (fun hu => cl476 a0 p10 p2 p8 p3 hu a1)
    let p12 := fun hu => cl475 hu a0 p2 a1
    let p13 := of_not_ne (fun hu => cl114 p10 hu p12)
    cl342 p11 p13
  have cl491 : col 8 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl387 hu
    let p1 := of_not_ne (fun hu => cl490 hu a0)
    let p2 := fun hu => cl359 p1 hu
    let p3 := fun hu => cl489 hu
    let p4 := fun hu => cl353 p1 hu
    let p5 := fun hu => cl487 hu
    let p6 := of_not_ne (fun hu => cl34 p5 a0 hu)
    let p7 := fun hu => cl250 p6 hu
    let p8 := of_not_ne (fun hu => cl110 p4 hu p7)
    let p9 := fun hu => cl366 p8 hu
    let p10 := of_not_ne (fun hu => cl138 p3 p9 hu)
    let p11 := fun hu => cl370 hu p10
    let p12 := of_not_ne (fun hu => cl122 p2 hu p11)
    let p13 := fun hu => cl174 hu p12
    let p14 := fun hu => cl167 hu p1
    let p15 := fun hu => cl388 hu
    let p16 := fun hu => cl247 p6 hu
    let p17 := fun hu => cl486 hu
    let p18 := of_not_ne (fun hu => cl453 hu p16 p17)
    let p19 := fun hu => cl196 p18 hu
    let p20 := of_not_ne (fun hu => cl50 p15 hu p19)
    let p21 := fun hu => cl165 hu p20
    let p22 := of_not_ne (fun hu => cl2 p14 p21 hu)
    let p23 := fun hu => cl160 p22 hu
    cl6 p0 p13 p23
  have cl493 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl243 hu a0
    cl491 p0
  have cl494 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl246 hu a0
    cl491 p0
  have cl495 : col 27 = 1 → False := fun a0 =>
    let p0 := fun hu => cl249 hu a0
    cl491 p0
  have cl496 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl468 hu
    let p1 := fun hu => cl493 hu
    let p2 := fun hu => cl494 hu
    let p3 := fun hu => cl486 hu
    let p4 := fun hu => cl388 hu
    let p5 := fun hu => cl167 hu a0
    let p6 := fun hu => cl489 hu
    let p7 := fun hu => cl353 a0 hu
    let p8 := fun hu => cl495 hu
    let p9 := of_not_ne (fun hu => cl110 p7 p8 hu)
    let p10 := fun hu => cl367 p9 hu
    let p11 := of_not_ne (fun hu => cl138 p6 hu p10)
    let p12 := fun hu => cl369 hu p11
    let p13 := fun hu => cl100 a0 hu
    let p14 := fun hu => cl443 hu p12 p13
    let p15 := of_not_ne (fun hu => cl2 p5 p14 hu)
    let p16 := fun hu => cl166 p15 hu
    let p17 := of_not_ne (fun hu => cl50 p4 hu p16)
    let p18 := fun hu => cl195 hu p17
    let p19 := of_not_ne (fun hu => cl14 p3 p18 hu)
    let p20 := fun hu => cl199 p19 hu
    let p21 := of_not_ne (fun hu => cl90 hu p2 p20)
    let p22 := fun hu => cl347 p21 hu
    let p23 := fun hu => cl392 hu
    let p24 := of_not_ne (fun hu => cl118 p22 p23 hu)
    let p25 := fun hu => cl292 hu p24
    let p26 := of_not_ne (fun hu => cl54 hu p1 p25)
    let p27 := fun hu => cl284 p26 hu
    let p28 := fun hu => cl322 hu p9
    let p29 := of_not_ne (fun hu => cl66 p27 hu p28)
    let p30 := fun hu => cl204 hu p29
    let p31 := fun hu => cl287 p26 hu
    let p32 := fun hu => cl391 hu
    let p33 := of_not_ne (fun hu => cl106 p31 p32 hu)
    let p34 := fun hu => cl214 hu p33
    cl18 p0 p30 p34
  have cl497 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl486 hu
    let p1 := fun hu => cl392 hu
    let p2 := fun hu => cl391 hu
    let p3 := fun hu => cl468 hu
    let p4 := fun hu => cl210 hu a0
    let p5 := of_not_ne (fun hu => cl18 p3 p4 hu)
    let p6 := fun hu => cl214 p5 hu
    let p7 := of_not_ne (fun hu => cl106 hu p2 p6)
    let p8 := fun hu => cl287 hu p7
    let p9 := fun hu => cl493 hu
    let p10 := of_not_ne (fun hu => cl54 p8 p9 hu)
    let p11 := fun hu => cl292 p10 hu
    let p12 := of_not_ne (fun hu => cl118 hu p1 p11)
    let p13 := fun hu => cl347 hu p12
    let p14 := fun hu => cl494 hu
    let p15 := of_not_ne (fun hu => cl90 p13 p14 hu)
    let p16 := fun hu => cl199 hu p15
    let p17 := of_not_ne (fun hu => cl14 p0 hu p16)
    let p18 := fun hu => cl192 p17 hu
    let p19 := fun hu => cl488 hu
    let p20 := fun hu => cl327 hu a0
    let p21 := of_not_ne (fun hu => cl70 p19 p20 hu)
    let p22 := fun hu => cl238 hu p21
    let p23 := of_not_ne (fun hu => cl30 hu p18 p22)
    let p24 := of_not_ne (fun hu => cl404 p23 hu p16)
    let p25 := fun hu => cl496 hu
    let p26 := fun hu => cl239 p23 hu
    let p27 := fun hu => cl205 p5 hu
    let p28 := fun hu => cl495 hu
    let p29 := fun hu => cl412 hu p26 p27 p28
    let p30 := of_not_ne (fun hu => cl98 p25 hu p29)
    cl168 p24 p30
  have cl498 : col 13 = 0 → col 16 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl468 hu
    let p1 := fun hu => cl284 a0 hu
    let p2 := of_not_ne (fun hu => cl66 p1 hu a1)
    let p3 := fun hu => cl204 hu p2
    let p4 := fun hu => cl287 a0 hu
    let p5 := fun hu => cl391 hu
    let p6 := of_not_ne (fun hu => cl106 p4 p5 hu)
    let p7 := fun hu => cl214 hu p6
    cl18 p0 p3 p7
  have cl499 : col 27 = 2 → col 7 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl486 hu
    let p1 := fun hu => cl392 hu
    let p2 := fun hu => cl322 hu a0
    let p3 := fun hu => cl498 hu p2
    let p4 := fun hu => cl493 hu
    let p5 := of_not_ne (fun hu => cl54 p3 p4 hu)
    let p6 := fun hu => cl292 p5 hu
    let p7 := of_not_ne (fun hu => cl118 hu p1 p6)
    let p8 := fun hu => cl347 hu p7
    let p9 := fun hu => cl494 hu
    let p10 := of_not_ne (fun hu => cl90 p8 p9 hu)
    let p11 := fun hu => cl199 hu p10
    let p12 := of_not_ne (fun hu => cl14 p0 hu p11)
    let p13 := fun hu => cl496 hu
    let p14 := fun hu => cl355 hu a0
    let p15 := of_not_ne (fun hu => cl98 p13 hu p14)
    let p16 := fun hu => cl168 hu p15
    let p17 := fun hu => cl404 hu p16 p11
    let p18 := of_not_ne (fun hu => cl30 p17 hu a1)
    cl192 p12 p18
  have cl500 : col 16 ≠ 2 → col 7 ≠ 2 → col 28 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl486 hu
    let p1 := fun hu => cl392 hu
    let p2 := fun hu => cl498 hu a0
    let p3 := fun hu => cl493 hu
    let p4 := of_not_ne (fun hu => cl54 p2 p3 hu)
    let p5 := fun hu => cl292 p4 hu
    let p6 := of_not_ne (fun hu => cl118 hu p1 p5)
    let p7 := fun hu => cl347 hu p6
    let p8 := fun hu => cl494 hu
    let p9 := of_not_ne (fun hu => cl90 p7 p8 hu)
    let p10 := fun hu => cl199 hu p9
    let p11 := of_not_ne (fun hu => cl14 p0 hu p10)
    let p12 := fun hu => cl496 hu
    let p13 := fun hu => cl495 hu
    let p14 := fun hu => cl412 hu a2 a0 p13
    let p15 := of_not_ne (fun hu => cl98 p12 hu p14)
    let p16 := fun hu => cl168 hu p15
    let p17 := fun hu => cl404 hu p16 p10
    let p18 := of_not_ne (fun hu => cl30 p17 hu a1)
    cl192 p11 p18
  have cl501 : col 7 ≠ 2 → col 28 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl487 hu
    let p1 := fun hu => cl499 hu a0
    let p2 := fun hu => cl497 hu
    let p3 := of_not_ne (fun hu => cl500 hu a0 a1)
    let p4 := fun hu => cl325 p3 hu
    let p5 := of_not_ne (fun hu => cl114 a1 hu p4)
    let p6 := fun hu => cl357 hu p5
    let p7 := fun hu => cl451 hu p0 p1 p2 p6
    let p8 := fun hu => cl486 hu
    let p9 := of_not_ne (fun hu => cl453 hu p7 p8)
    let p10 := fun hu => cl488 hu
    let p11 := fun hu => cl452 hu p10 p2 p4
    let p12 := of_not_ne (fun hu => cl454 p9 p11 hu)
    let p13 := fun hu => cl496 hu
    let p14 := of_not_ne (fun hu => cl98 p13 p6 hu)
    cl169 p12 p14
  have cl502 : col 28 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl496 hu
    let p1 := of_not_ne (fun hu => cl501 hu a0)
    let p2 := fun hu => cl241 p1 hu
    let p3 := of_not_ne (fun hu => cl114 a0 hu p2)
    let p4 := fun hu => cl357 hu p3
    let p5 := of_not_ne (fun hu => cl98 p0 p4 hu)
    let p6 := fun hu => cl193 hu p1
    let p7 := fun hu => cl486 hu
    let p8 := of_not_ne (fun hu => cl453 p6 hu p7)
    let p9 := fun hu => cl487 hu
    let p10 := fun hu => cl497 hu
    let p11 := of_not_ne (fun hu => cl451 p8 p9 hu p10 p4)
    cl355 p5 p11
  have cl505 : col 7 = 0 → False := fun a0 =>
    let p0 := fun hu => cl32 a0 hu
    let p1 := fun hu => cl239 a0 hu
    cl501 p0 p1
  have cl507 : col 20 = 0 → False := fun a0 =>
    let p0 := fun hu => cl341 a0 hu
    cl502 p0
  have cl508 : col 16 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl502 hu)
    let p1 := fun hu => cl497 hu
    let p2 := fun hu => cl468 hu
    cl401 p0 a0 p1 p2
  have cl509 : col 7 = 1 → False := fun a0 =>
    let p0 := fun hu => cl488 hu
    let p1 := fun hu => cl237 a0 hu
    let p2 := of_not_ne (fun hu => cl70 p0 p1 hu)
    let p3 := fun hu => cl507 hu
    let p4 := fun hu => cl497 hu
    let p5 := of_not_ne (fun hu => cl82 p3 p4 hu)
    cl328 p2 p5
  have cl513 : col 13 = 2 → False := fun a0 =>
    let p0 := fun hu => cl286 a0 hu
    cl508 p0
  have cl515 : col 13 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl493 hu
    let p1 := fun hu => cl513 hu
    cl54 a0 p0 p1
  have cl516 : col 7 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl505 hu
    let p1 := fun hu => cl509 hu
    cl30 p0 p1 a0
  have cl522 : col 29 = 0 → False := fun a0 =>
    let p0 := fun hu => cl290 hu a0
    cl515 p0
  have cl524 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl193 a0 hu
    cl516 p0
  have cl528 : col 29 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl522 hu
    let p1 := fun hu => cl392 hu
    cl118 p0 p1 a0
  have cl529 : col 22 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl399 a0 hu)
    cl524 p0
  have cl531 : col 22 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl529 hu
    let p1 := fun hu => cl494 hu
    cl90 p0 p1 a0
  have cl534 : False := 
    let p0 := of_not_ne (fun hu => cl531 hu)
    let p1 := of_not_ne (fun hu => cl528 hu)
    cl349 p0 p1
  exact cl534
