import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27433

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

end PEqualNP.Outside.L_lib_27433

open PEqualNP.Outside.L_lib_27433 in
theorem PEqualNP.Outside.L_lib_27433 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 17), (0, 21), (0, 29), (1, 4), (1, 28), (1, 32), (1, 33), (2, 4), (2, 6), (2, 23), (2, 35), (3, 9), (3, 11), (3, 14), (3, 24), (4, 15), (4, 25), (5, 7), (5, 15), (5, 26), (5, 34), (6, 15), (6, 19), (6, 34), (7, 9), (7, 11), (7, 31), (8, 16), (8, 17), (8, 29), (9, 18), (9, 35), (10, 12), (10, 16), (10, 28), (10, 32), (11, 21), (11, 34), (12, 23), (12, 26), (12, 30), (13, 18), (13, 29), (13, 33), (14, 18), (14, 29), (15, 28), (16, 20), (16, 30), (17, 22), (17, 30), (18, 25), (19, 22), (19, 23), (19, 30), (20, 29), (20, 32), (21, 22), (21, 24), (22, 34), (23, 31), (24, 29), (25, 33), (25, 35), (26, 28), (26, 31), (27, 29), (27, 32), (27, 33), (31, 35)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 0) (col0 29) (col0 n)
  have h : ∀ e ∈ [(0, 17), (0, 21), (0, 29), (1, 4), (1, 28), (1, 32), (1, 33), (2, 4), (2, 6), (2, 23), (2, 35), (3, 9), (3, 11), (3, 14), (3, 24), (4, 15), (4, 25), (5, 7), (5, 15), (5, 26), (5, 34), (6, 15), (6, 19), (6, 34), (7, 9), (7, 11), (7, 31), (8, 16), (8, 17), (8, 29), (9, 18), (9, 35), (10, 12), (10, 16), (10, 28), (10, 32), (11, 21), (11, 34), (12, 23), (12, 26), (12, 30), (13, 18), (13, 29), (13, 33), (14, 18), (14, 29), (15, 28), (16, 20), (16, 30), (17, 22), (17, 30), (18, 25), (19, 22), (19, 23), (19, 30), (20, 29), (20, 32), (21, 22), (21, 24), (22, 34), (23, 31), (24, 29), (25, 33), (25, 35), (26, 28), (26, 31), (27, 29), (27, 32), (27, 33), (31, 35)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 29) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 0 = 0 := perm_left (col0 0) (col0 29)
  have cv0 : col 29 = 1 := perm_right (col0 0) (col0 29) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e69 := (peel h).1
  have cl0 : col 0 ≠ 0 → False := fun h => h cu0
  have cl1 : col 29 ≠ 1 → False := fun h => h cv0
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl8 : col 1 = 0 → col 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl12 : col 2 = 0 → col 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl13 : col 2 = 1 → col 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl16 : col 3 = 0 → col 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl19 : col 4 = 0 → col 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl23 : col 5 = 0 → col 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl24 : col 5 = 0 → col 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl25 : col 5 = 1 → col 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl32 : col 7 = 0 → col 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl34 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := fun h0 h1 h2 => fc (col 8) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl39 : col 9 = 0 → col 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl43 : col 10 = 0 → col 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl45 : col 10 = 1 → col 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl63 : col 15 = 0 → col 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl64 : col 15 = 0 → col 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl65 : col 15 = 1 → col 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl76 : col 18 = 0 → col 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl81 : col 19 = 1 → col 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl93 : col 22 = 1 → col 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl95 : col 23 = 0 → col 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl105 : col 25 = 1 → col 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl107 : col 26 = 0 → col 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl114 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := fun h0 h1 h2 => fc (col 28) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl128 : col 31 = 0 → col 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl136 : col 33 = 0 → col 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl140 : col 34 = 0 → col 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 0 = 0 → col 17 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl149 : col 0 = 0 → col 21 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl155 : col 1 = 0 → col 4 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl156 : col 1 = 1 → col 4 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl157 : col 1 = 2 → col 4 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl158 : col 1 = 0 → col 28 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl159 : col 1 = 1 → col 28 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl160 : col 1 = 2 → col 28 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl161 : col 1 = 0 → col 32 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl162 : col 1 = 1 → col 32 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl163 : col 1 = 2 → col 32 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl164 : col 1 = 0 → col 33 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl165 : col 1 = 1 → col 33 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl166 : col 1 = 2 → col 33 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl167 : col 2 = 0 → col 4 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl168 : col 2 = 1 → col 4 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl169 : col 2 = 2 → col 4 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl170 : col 2 = 0 → col 6 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl171 : col 2 = 1 → col 6 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl172 : col 2 = 2 → col 6 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl173 : col 2 = 0 → col 23 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl174 : col 2 = 1 → col 23 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl175 : col 2 = 2 → col 23 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl176 : col 2 = 0 → col 35 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl177 : col 2 = 1 → col 35 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl178 : col 2 = 2 → col 35 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl180 : col 3 = 1 → col 9 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl181 : col 3 = 2 → col 9 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl182 : col 3 = 0 → col 11 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl183 : col 3 = 1 → col 11 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl184 : col 3 = 2 → col 11 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl185 : col 3 = 0 → col 14 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl187 : col 3 = 2 → col 14 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl188 : col 3 = 0 → col 24 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl191 : col 4 = 0 → col 15 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl192 : col 4 = 1 → col 15 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl193 : col 4 = 2 → col 15 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl194 : col 4 = 0 → col 25 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl195 : col 4 = 1 → col 25 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl196 : col 4 = 2 → col 25 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl197 : col 5 = 0 → col 7 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl198 : col 5 = 1 → col 7 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl199 : col 5 = 2 → col 7 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl200 : col 5 = 0 → col 15 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl201 : col 5 = 1 → col 15 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl202 : col 5 = 2 → col 15 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl203 : col 5 = 0 → col 26 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl204 : col 5 = 1 → col 26 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl205 : col 5 = 2 → col 26 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl206 : col 5 = 0 → col 34 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl207 : col 5 = 1 → col 34 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl208 : col 5 = 2 → col 34 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl209 : col 6 = 0 → col 15 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl210 : col 6 = 1 → col 15 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl211 : col 6 = 2 → col 15 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl212 : col 6 = 0 → col 19 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl213 : col 6 = 1 → col 19 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl214 : col 6 = 2 → col 19 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl215 : col 6 = 0 → col 34 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl216 : col 6 = 1 → col 34 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl217 : col 6 = 2 → col 34 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl218 : col 7 = 0 → col 9 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl219 : col 7 = 1 → col 9 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl220 : col 7 = 2 → col 9 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl221 : col 7 = 0 → col 11 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl222 : col 7 = 1 → col 11 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl223 : col 7 = 2 → col 11 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl224 : col 7 = 0 → col 31 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl225 : col 7 = 1 → col 31 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl226 : col 7 = 2 → col 31 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl227 : col 8 = 0 → col 16 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl232 : col 8 = 2 → col 17 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl234 : col 8 = 1 → col 29 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl236 : col 9 = 0 → col 18 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl237 : col 9 = 1 → col 18 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl238 : col 9 = 2 → col 18 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl239 : col 9 = 0 → col 35 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl240 : col 9 = 1 → col 35 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl241 : col 9 = 2 → col 35 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl242 : col 10 = 0 → col 12 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl243 : col 10 = 1 → col 12 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl244 : col 10 = 2 → col 12 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl245 : col 10 = 0 → col 16 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl246 : col 10 = 1 → col 16 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl247 : col 10 = 2 → col 16 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl248 : col 10 = 0 → col 28 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl249 : col 10 = 1 → col 28 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl250 : col 10 = 2 → col 28 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl251 : col 10 = 0 → col 32 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl252 : col 10 = 1 → col 32 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl253 : col 10 = 2 → col 32 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl255 : col 11 = 1 → col 21 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl256 : col 11 = 2 → col 21 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl257 : col 11 = 0 → col 34 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl258 : col 11 = 1 → col 34 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl259 : col 11 = 2 → col 34 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl260 : col 12 = 0 → col 23 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl261 : col 12 = 1 → col 23 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl262 : col 12 = 2 → col 23 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl263 : col 12 = 0 → col 26 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl264 : col 12 = 1 → col 26 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl265 : col 12 = 2 → col 26 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl266 : col 12 = 0 → col 30 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl267 : col 12 = 1 → col 30 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl268 : col 12 = 2 → col 30 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl269 : col 13 = 0 → col 18 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl271 : col 13 = 2 → col 18 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl273 : col 13 = 1 → col 29 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl275 : col 13 = 0 → col 33 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl277 : col 13 = 2 → col 33 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl278 : col 14 = 0 → col 18 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl280 : col 14 = 2 → col 18 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl282 : col 14 = 1 → col 29 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl284 : col 15 = 0 → col 28 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl285 : col 15 = 1 → col 28 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl286 : col 15 = 2 → col 28 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl287 : col 16 = 0 → col 20 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl289 : col 16 = 2 → col 20 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl290 : col 16 = 0 → col 30 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl291 : col 16 = 1 → col 30 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl292 : col 16 = 2 → col 30 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl294 : col 17 = 1 → col 22 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl295 : col 17 = 2 → col 22 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl297 : col 17 = 1 → col 30 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl298 : col 17 = 2 → col 30 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl299 : col 18 = 0 → col 25 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl300 : col 18 = 1 → col 25 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl301 : col 18 = 2 → col 25 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl302 : col 19 = 0 → col 22 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl303 : col 19 = 1 → col 22 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl304 : col 19 = 2 → col 22 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl305 : col 19 = 0 → col 23 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl306 : col 19 = 1 → col 23 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl307 : col 19 = 2 → col 23 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl308 : col 19 = 0 → col 30 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl309 : col 19 = 1 → col 30 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl310 : col 19 = 2 → col 30 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl312 : col 20 = 1 → col 29 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl314 : col 20 = 0 → col 32 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl316 : col 20 = 2 → col 32 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl318 : col 21 = 1 → col 22 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl319 : col 21 = 2 → col 22 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl322 : col 21 = 2 → col 24 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl323 : col 22 = 0 → col 34 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl324 : col 22 = 1 → col 34 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl325 : col 22 = 2 → col 34 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl326 : col 23 = 0 → col 31 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl327 : col 23 = 1 → col 31 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl328 : col 23 = 2 → col 31 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl330 : col 24 = 1 → col 29 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl332 : col 25 = 0 → col 33 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl333 : col 25 = 1 → col 33 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl334 : col 25 = 2 → col 33 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl335 : col 25 = 0 → col 35 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl336 : col 25 = 1 → col 35 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl337 : col 25 = 2 → col 35 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl338 : col 26 = 0 → col 28 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl339 : col 26 = 1 → col 28 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl340 : col 26 = 2 → col 28 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl341 : col 26 = 0 → col 31 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl342 : col 26 = 1 → col 31 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl343 : col 26 = 2 → col 31 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl345 : col 27 = 1 → col 29 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl347 : col 27 = 0 → col 32 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl349 : col 27 = 2 → col 32 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl350 : col 27 = 0 → col 33 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl352 : col 27 = 2 → col 33 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl353 : col 31 = 0 → col 35 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl354 : col 31 = 1 → col 35 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl355 : col 31 = 2 → col 35 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl360 : col 17 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl146 p0 a0
  have cl361 : col 21 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl149 p0 a0
  have cl362 : col 8 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl234 a0 p0
  have cl363 : col 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl273 a0 p0
  have cl364 : col 14 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl282 a0 p0
  have cl365 : col 20 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl312 a0 p0
  have cl366 : col 24 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl330 a0 p0
  have cl367 : col 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl345 a0 p0
  have cl368 : col 28 = 2 → col 15 ≠ 0 → col 26 ≠ 1 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl340 hu a0
    let p1 := of_not_ne (fun hu => cl106 hu a2 p0)
    let p2 := fun hu => cl203 hu p1
    let p3 := fun hu => cl286 hu a0
    let p4 := of_not_ne (fun hu => cl62 a1 hu p3)
    let p5 := fun hu => cl201 hu p4
    cl22 p2 p5 a3
  have cl369 : col 30 = 2 → col 26 ≠ 1 → col 32 = 2 → col 1 ≠ 2 → col 34 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl365 hu
    let p1 := fun hu => cl316 hu a2
    let p2 := of_not_ne (fun hu => cl82 hu p0 p1)
    let p3 := fun hu => cl287 hu p2
    let p4 := fun hu => cl292 hu a0
    let p5 := of_not_ne (fun hu => cl66 p3 hu p4)
    let p6 := fun hu => cl246 hu p5
    let p7 := fun hu => cl253 hu a2
    let p8 := of_not_ne (fun hu => cl42 hu p6 p7)
    let p9 := fun hu => cl248 p8 hu
    let p10 := fun hu => cl360 hu
    let p11 := fun hu => cl298 hu a0
    let p12 := of_not_ne (fun hu => cl70 p10 hu p11)
    let p13 := fun hu => cl294 p12 hu
    let p14 := fun hu => cl325 hu a4
    let p15 := of_not_ne (fun hu => cl90 hu p13 p14)
    let p16 := fun hu => cl302 hu p15
    let p17 := fun hu => cl310 hu a0
    let p18 := of_not_ne (fun hu => cl78 p16 hu p17)
    let p19 := fun hu => cl213 hu p18
    let p20 := fun hu => cl217 hu a4
    let p21 := of_not_ne (fun hu => cl26 hu p19 p20)
    let p22 := fun hu => cl209 p21 hu
    let p23 := fun hu => cl208 hu a4
    let p24 := fun hu => cl368 hu p22 a1 p23
    let p25 := of_not_ne (fun hu => cl114 p9 hu p24)
    let p26 := fun hu => cl159 hu p25
    let p27 := of_not_ne (fun hu => cl6 hu p26 a3)
    let p28 := fun hu => cl155 p27 hu
    let p29 := fun hu => cl170 hu p21
    let p30 := of_not_ne (fun hu => cl10 p29 hu a5)
    let p31 := fun hu => cl168 p30 hu
    let p32 := fun hu => cl285 hu p25
    let p33 := of_not_ne (fun hu => cl62 p22 p32 hu)
    let p34 := fun hu => cl193 hu p33
    cl18 p28 p31 p34
  have cl370 : col 6 = 0 → col 4 ≠ 2 → col 28 ≠ 2 → col 30 ≠ 2 → col 26 ≠ 1 → col 23 ≠ 1 → col 10 ≠ 2 → col 1 ≠ 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl212 a0 hu
    let p1 := fun hu => cl170 hu a0
    let p2 := of_not_ne (fun hu => cl10 p1 hu a8)
    let p3 := fun hu => cl168 p2 hu
    let p4 := of_not_ne (fun hu => cl18 hu p3 a1)
    let p5 := fun hu => cl155 hu p4
    let p6 := of_not_ne (fun hu => cl6 p5 hu a7)
    let p7 := fun hu => cl159 p6 hu
    let p8 := of_not_ne (fun hu => cl114 hu p7 a2)
    let p9 := fun hu => cl248 hu p8
    let p10 := of_not_ne (fun hu => cl42 p9 hu a6)
    let p11 := fun hu => cl243 p10 hu
    let p12 := fun hu => cl338 hu p8
    let p13 := of_not_ne (fun hu => cl106 p12 a4 hu)
    let p14 := fun hu => cl265 hu p13
    let p15 := of_not_ne (fun hu => cl50 hu p11 p14)
    let p16 := fun hu => cl266 p15 hu
    let p17 := of_not_ne (fun hu => cl122 p16 hu a3)
    let p18 := fun hu => cl309 hu p17
    let p19 := fun hu => cl260 p15 hu
    let p20 := of_not_ne (fun hu => cl94 p19 a5 hu)
    let p21 := fun hu => cl307 hu p20
    cl78 p0 p18 p21
  have cl371 : col 4 ≠ 2 → col 28 ≠ 2 → col 30 ≠ 2 → col 26 ≠ 1 → col 23 ≠ 1 → col 10 ≠ 2 → col 1 ≠ 2 → col 6 ≠ 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl370 hu a0 a1 a2 a3 a4 a5 a6 a8
    let p1 := of_not_ne (fun hu => cl26 p0 hu a7)
    let p2 := fun hu => cl171 hu p1
    let p3 := of_not_ne (fun hu => cl10 hu p2 a8)
    let p4 := fun hu => cl167 p3 hu
    let p5 := of_not_ne (fun hu => cl18 p4 hu a0)
    let p6 := fun hu => cl156 hu p5
    let p7 := of_not_ne (fun hu => cl6 hu p6 a6)
    let p8 := fun hu => cl158 p7 hu
    let p9 := of_not_ne (fun hu => cl114 p8 hu a1)
    let p10 := fun hu => cl249 hu p9
    let p11 := of_not_ne (fun hu => cl42 hu p10 a5)
    let p12 := fun hu => cl213 p1 hu
    let p13 := fun hu => cl173 p3 hu
    let p14 := of_not_ne (fun hu => cl94 p13 a4 hu)
    let p15 := fun hu => cl307 hu p14
    let p16 := of_not_ne (fun hu => cl78 hu p12 p15)
    let p17 := fun hu => cl308 p16 hu
    let p18 := of_not_ne (fun hu => cl122 p17 hu a2)
    let p19 := fun hu => cl267 hu p18
    let p20 := fun hu => cl262 hu p14
    let p21 := of_not_ne (fun hu => cl50 hu p19 p20)
    cl242 p11 p21
  have cl372 : col 6 = 1 → col 15 ≠ 2 → col 28 ≠ 2 → col 30 ≠ 2 → col 23 ≠ 1 → col 10 ≠ 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl210 a0 hu
    let p1 := of_not_ne (fun hu => cl62 hu p0 a1)
    let p2 := fun hu => cl284 p1 hu
    let p3 := of_not_ne (fun hu => cl114 p2 hu a2)
    let p4 := fun hu => cl249 hu p3
    let p5 := of_not_ne (fun hu => cl42 hu p4 a5)
    let p6 := fun hu => cl242 p5 hu
    let p7 := fun hu => cl171 hu a0
    let p8 := of_not_ne (fun hu => cl10 hu p7 a6)
    let p9 := fun hu => cl173 p8 hu
    let p10 := of_not_ne (fun hu => cl94 p9 a4 hu)
    let p11 := fun hu => cl262 hu p10
    let p12 := of_not_ne (fun hu => cl50 p6 hu p11)
    let p13 := fun hu => cl213 a0 hu
    let p14 := fun hu => cl307 hu p10
    let p15 := of_not_ne (fun hu => cl78 hu p13 p14)
    let p16 := fun hu => cl308 p15 hu
    let p17 := of_not_ne (fun hu => cl122 p16 hu a3)
    cl267 p12 p17
  have cl373 : col 28 ≠ 2 → col 30 ≠ 2 → col 26 ≠ 1 → col 23 ≠ 1 → col 10 ≠ 2 → col 1 ≠ 2 → col 34 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl217 hu a6
    let p1 := of_not_ne (fun hu => cl371 hu a0 a1 a2 a3 a4 a5 p0 a7)
    let p2 := fun hu => cl193 p1 hu
    let p3 := fun hu => cl372 hu p2 a0 a1 a3 a4 a7
    let p4 := of_not_ne (fun hu => cl26 hu p3 p0)
    let p5 := fun hu => cl212 p4 hu
    let p6 := fun hu => cl209 p4 hu
    let p7 := of_not_ne (fun hu => cl62 p6 hu p2)
    let p8 := fun hu => cl285 p7 hu
    let p9 := of_not_ne (fun hu => cl114 hu p8 a0)
    let p10 := fun hu => cl248 hu p9
    let p11 := of_not_ne (fun hu => cl42 p10 hu a4)
    let p12 := fun hu => cl243 p11 hu
    let p13 := fun hu => cl201 hu p7
    let p14 := fun hu => cl208 hu a6
    let p15 := of_not_ne (fun hu => cl22 hu p13 p14)
    let p16 := fun hu => cl203 p15 hu
    let p17 := of_not_ne (fun hu => cl106 p16 a2 hu)
    let p18 := fun hu => cl265 hu p17
    let p19 := of_not_ne (fun hu => cl50 hu p12 p18)
    let p20 := fun hu => cl266 p19 hu
    let p21 := of_not_ne (fun hu => cl122 p20 hu a1)
    let p22 := fun hu => cl309 hu p21
    let p23 := fun hu => cl260 p19 hu
    let p24 := of_not_ne (fun hu => cl94 p23 a3 hu)
    let p25 := fun hu => cl307 hu p24
    cl78 p5 p22 p25
  have cl374 : col 31 = 1 → col 32 = 2 → col 1 ≠ 2 → col 34 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl342 hu a0
    let p1 := fun hu => cl369 hu p0 a1 a2 a3 a4
    let p2 := fun hu => cl327 hu a0
    let p3 := fun hu => cl253 hu a1
    let p4 := of_not_ne (fun hu => cl373 hu p1 p0 p2 p3 a2 a3 a4)
    let p5 := fun hu => cl208 hu a3
    let p6 := of_not_ne (fun hu => cl368 p4 hu p0 p5)
    let p7 := fun hu => cl209 hu p6
    let p8 := fun hu => cl217 hu a3
    let p9 := of_not_ne (fun hu => cl26 p7 hu p8)
    let p10 := fun hu => cl213 p9 hu
    let p11 := fun hu => cl171 hu p9
    let p12 := of_not_ne (fun hu => cl10 hu p11 a4)
    let p13 := fun hu => cl173 p12 hu
    let p14 := of_not_ne (fun hu => cl94 p13 p2 hu)
    let p15 := fun hu => cl307 hu p14
    let p16 := of_not_ne (fun hu => cl78 hu p10 p15)
    let p17 := fun hu => cl308 p16 hu
    let p18 := fun hu => cl340 hu p4
    let p19 := of_not_ne (fun hu => cl106 hu p0 p18)
    let p20 := fun hu => cl263 hu p19
    let p21 := fun hu => cl262 hu p14
    let p22 := of_not_ne (fun hu => cl50 p20 hu p21)
    let p23 := fun hu => cl267 p22 hu
    cl122 p17 p23 p1
  have cl375 : col 28 = 2 → col 26 ≠ 0 → col 23 ≠ 0 → col 16 ≠ 0 → col 10 ≠ 2 → col 34 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl340 hu a0
    let p1 := of_not_ne (fun hu => cl106 a1 hu p0)
    let p2 := fun hu => cl264 hu p1
    let p3 := fun hu => cl204 hu p1
    let p4 := fun hu => cl208 hu a5
    let p5 := of_not_ne (fun hu => cl22 hu p3 p4)
    let p6 := fun hu => cl200 p5 hu
    let p7 := fun hu => cl286 hu a0
    let p8 := of_not_ne (fun hu => cl62 p6 hu p7)
    let p9 := fun hu => cl210 hu p8
    let p10 := fun hu => cl217 hu a5
    let p11 := of_not_ne (fun hu => cl26 hu p9 p10)
    let p12 := fun hu => cl170 hu p11
    let p13 := of_not_ne (fun hu => cl10 p12 hu a6)
    let p14 := fun hu => cl174 p13 hu
    let p15 := of_not_ne (fun hu => cl94 a2 p14 hu)
    let p16 := fun hu => cl262 hu p15
    let p17 := of_not_ne (fun hu => cl50 hu p2 p16)
    let p18 := fun hu => cl242 hu p17
    let p19 := of_not_ne (fun hu => cl42 p18 hu a4)
    let p20 := fun hu => cl246 p19 hu
    let p21 := fun hu => cl266 p17 hu
    let p22 := fun hu => cl212 p11 hu
    let p23 := fun hu => cl307 hu p15
    let p24 := of_not_ne (fun hu => cl78 p22 hu p23)
    let p25 := fun hu => cl309 p24 hu
    let p26 := of_not_ne (fun hu => cl122 p21 p25 hu)
    let p27 := fun hu => cl292 hu p26
    cl66 a3 p20 p27
  have cl376 : col 6 = 0 → col 30 ≠ 2 → col 12 ≠ 1 → col 23 ≠ 0 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl170 hu a0
    let p1 := of_not_ne (fun hu => cl10 p0 hu a4)
    let p2 := fun hu => cl174 p1 hu
    let p3 := of_not_ne (fun hu => cl94 a3 p2 hu)
    let p4 := fun hu => cl262 hu p3
    let p5 := of_not_ne (fun hu => cl50 hu a2 p4)
    let p6 := fun hu => cl266 p5 hu
    let p7 := fun hu => cl212 a0 hu
    let p8 := fun hu => cl307 hu p3
    let p9 := of_not_ne (fun hu => cl78 p7 hu p8)
    let p10 := fun hu => cl309 p9 hu
    cl122 p6 p10 a1
  have cl377 : col 26 = 1 → col 28 ≠ 2 → col 23 ≠ 0 → col 16 ≠ 0 → col 10 ≠ 2 → col 1 ≠ 2 → col 34 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl339 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a1)
    let p2 := fun hu => cl248 hu p1
    let p3 := of_not_ne (fun hu => cl42 p2 hu a4)
    let p4 := fun hu => cl246 p3 hu
    let p5 := of_not_ne (fun hu => cl66 a3 p4 hu)
    let p6 := fun hu => cl292 p5 hu
    let p7 := fun hu => cl264 hu a0
    let p8 := fun hu => cl376 hu p6 p7 a2 a7
    let p9 := fun hu => cl217 hu a6
    let p10 := of_not_ne (fun hu => cl26 p8 hu p9)
    let p11 := fun hu => cl171 hu p10
    let p12 := of_not_ne (fun hu => cl10 hu p11 a7)
    let p13 := fun hu => cl167 p12 hu
    let p14 := fun hu => cl158 hu p1
    let p15 := of_not_ne (fun hu => cl6 p14 hu a5)
    let p16 := fun hu => cl156 p15 hu
    let p17 := fun hu => cl204 hu a0
    let p18 := fun hu => cl208 hu a6
    let p19 := of_not_ne (fun hu => cl22 hu p17 p18)
    let p20 := fun hu => cl200 p19 hu
    let p21 := fun hu => cl210 p10 hu
    let p22 := of_not_ne (fun hu => cl62 p20 p21 hu)
    let p23 := fun hu => cl193 hu p22
    cl18 p13 p16 p23
  have cl378 : col 32 = 2 → col 1 ≠ 2 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl178 hu a3
    let p1 := fun hu => cl374 hu a0 a1 a2 p0
    let p2 := fun hu => cl355 hu a3
    let p3 := of_not_ne (fun hu => cl126 hu p1 p2)
    let p4 := fun hu => cl341 hu p3
    let p5 := fun hu => cl326 hu p3
    let p6 := fun hu => cl365 hu
    let p7 := fun hu => cl316 hu a0
    let p8 := of_not_ne (fun hu => cl82 hu p6 p7)
    let p9 := fun hu => cl287 hu p8
    let p10 := fun hu => cl253 hu a0
    let p11 := fun hu => cl375 hu p4 p5 p9 p10 a2 p0
    let p12 := fun hu => cl377 hu p11 p5 p9 p10 a1 a2 p0
    let p13 := fun hu => cl369 hu p12 a0 a1 a2 p0
    let p14 := of_not_ne (fun hu => cl373 p11 p13 p12 hu p10 a1 a2 p0)
    let p15 := fun hu => cl174 hu p14
    let p16 := of_not_ne (fun hu => cl10 hu p15 p0)
    let p17 := fun hu => cl167 p16 hu
    let p18 := fun hu => cl261 hu p14
    let p19 := of_not_ne (fun hu => cl106 p4 p12 hu)
    let p20 := fun hu => cl265 hu p19
    let p21 := of_not_ne (fun hu => cl50 hu p18 p20)
    let p22 := fun hu => cl242 hu p21
    let p23 := of_not_ne (fun hu => cl42 p22 hu p10)
    let p24 := fun hu => cl249 p23 hu
    let p25 := of_not_ne (fun hu => cl114 hu p24 p11)
    let p26 := fun hu => cl158 hu p25
    let p27 := of_not_ne (fun hu => cl6 p26 hu a1)
    let p28 := fun hu => cl156 p27 hu
    let p29 := fun hu => cl284 hu p25
    let p30 := fun hu => cl376 hu p13 p18 p5 p0
    let p31 := fun hu => cl217 hu a2
    let p32 := of_not_ne (fun hu => cl26 p30 hu p31)
    let p33 := fun hu => cl210 p32 hu
    let p34 := of_not_ne (fun hu => cl62 p29 p33 hu)
    let p35 := fun hu => cl193 hu p34
    cl18 p17 p28 p35
  have cl379 : col 12 = 0 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl266 a0 hu
    let p1 := of_not_ne (fun hu => cl122 p0 hu a1)
    let p2 := fun hu => cl291 hu p1
    let p3 := fun hu => cl242 hu a0
    let p4 := of_not_ne (fun hu => cl42 p3 a2 hu)
    let p5 := fun hu => cl247 p4 hu
    let p6 := of_not_ne (fun hu => cl66 hu p2 p5)
    let p7 := fun hu => cl227 hu p6
    let p8 := fun hu => cl362 hu
    let p9 := fun hu => cl360 hu
    let p10 := fun hu => cl297 hu p1
    let p11 := of_not_ne (fun hu => cl70 p9 p10 hu)
    let p12 := fun hu => cl232 hu p11
    cl34 p7 p8 p12
  have cl380 : col 12 = 2 → col 23 ≠ 0 → col 26 ≠ 1 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl265 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu a2 p0)
    let p2 := fun hu => cl341 p1 hu
    let p3 := fun hu => cl262 a0 hu
    let p4 := of_not_ne (fun hu => cl94 a1 hu p3)
    let p5 := fun hu => cl327 p4 hu
    cl126 p2 p5 a3
  have cl381 : col 30 ≠ 2 → col 12 ≠ 2 → col 23 ≠ 0 → col 19 ≠ 1 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl379 hu a0 a4
    let p1 := of_not_ne (fun hu => cl50 p0 hu a1)
    let p2 := fun hu => cl267 p1 hu
    let p3 := of_not_ne (fun hu => cl122 hu p2 a0)
    let p4 := fun hu => cl308 hu p3
    let p5 := fun hu => cl261 p1 hu
    let p6 := of_not_ne (fun hu => cl94 a2 p5 hu)
    let p7 := fun hu => cl307 hu p6
    cl78 p4 a3 p7
  have cl382 : col 6 = 1 → col 26 ≠ 1 → col 10 ≠ 1 → col 22 ≠ 2 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl213 a0 hu
    let p1 := fun hu => cl171 hu a0
    let p2 := fun hu => cl178 hu a4
    let p3 := of_not_ne (fun hu => cl10 hu p1 p2)
    let p4 := fun hu => cl173 p3 hu
    let p5 := fun hu => cl355 hu a4
    let p6 := fun hu => cl380 hu p4 a1 p5
    let p7 := of_not_ne (fun hu => cl381 hu p6 p4 p0 a2)
    let p8 := fun hu => cl310 hu p7
    let p9 := of_not_ne (fun hu => cl78 hu p0 p8)
    let p10 := fun hu => cl302 p9 hu
    let p11 := fun hu => cl360 hu
    let p12 := fun hu => cl298 hu p7
    let p13 := of_not_ne (fun hu => cl70 p11 hu p12)
    let p14 := fun hu => cl294 p13 hu
    cl90 p10 p14 a3
  have cl383 : col 26 ≠ 1 → col 33 = 2 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl367 hu
    let p1 := fun hu => cl352 hu a1
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl347 p2 hu
    let p4 := fun hu => cl166 hu a1
    let p5 := fun hu => cl378 hu p4 a2 a3
    let p6 := of_not_ne (fun hu => cl130 p3 hu p5)
    let p7 := fun hu => cl162 hu p6
    let p8 := of_not_ne (fun hu => cl6 hu p7 p4)
    let p9 := fun hu => cl155 p8 hu
    let p10 := fun hu => cl252 hu p6
    let p11 := fun hu => cl325 hu a2
    let p12 := fun hu => cl382 hu a0 p10 p11 a3
    let p13 := fun hu => cl217 hu a2
    let p14 := of_not_ne (fun hu => cl26 hu p12 p13)
    let p15 := fun hu => cl170 hu p14
    let p16 := fun hu => cl178 hu a3
    let p17 := of_not_ne (fun hu => cl10 p15 hu p16)
    let p18 := fun hu => cl168 p17 hu
    let p19 := of_not_ne (fun hu => cl18 p9 p18 hu)
    let p20 := fun hu => cl209 p14 hu
    let p21 := fun hu => cl158 p8 hu
    let p22 := fun hu => cl208 hu a2
    let p23 := fun hu => cl368 hu p20 a0 p22
    let p24 := of_not_ne (fun hu => cl114 p21 hu p23)
    let p25 := fun hu => cl285 hu p24
    let p26 := of_not_ne (fun hu => cl62 p20 p25 hu)
    cl193 p19 p26
  have cl384 : col 33 = 2 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl367 hu
    let p1 := fun hu => cl352 hu a0
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl347 p2 hu
    let p4 := fun hu => cl166 hu a0
    let p5 := fun hu => cl378 hu p4 a1 a2
    let p6 := of_not_ne (fun hu => cl130 p3 hu p5)
    let p7 := fun hu => cl252 hu p6
    let p8 := fun hu => cl162 hu p6
    let p9 := of_not_ne (fun hu => cl6 hu p8 p4)
    let p10 := fun hu => cl158 p9 hu
    let p11 := of_not_ne (fun hu => cl383 hu a0 a1 a2)
    let p12 := fun hu => cl339 p11 hu
    let p13 := of_not_ne (fun hu => cl114 p10 p12 hu)
    let p14 := fun hu => cl250 hu p13
    let p15 := of_not_ne (fun hu => cl42 hu p7 p14)
    let p16 := fun hu => cl107 hu p11
    let p17 := fun hu => cl342 p11 hu
    let p18 := fun hu => cl355 hu a2
    let p19 := of_not_ne (fun hu => cl126 hu p17 p18)
    let p20 := fun hu => cl326 hu p19
    let p21 := fun hu => cl178 hu a2
    let p22 := of_not_ne (fun hu => cl375 p13 p16 p20 hu p14 a1 p21)
    cl245 p15 p22
  have cl385 : col 28 = 2 → col 10 ≠ 1 → col 23 ≠ 0 → col 26 ≠ 0 → col 34 = 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl250 hu a0
    let p1 := of_not_ne (fun hu => cl42 hu a1 p0)
    let p2 := of_not_ne (fun hu => cl375 a0 a3 a2 hu p0 a4 a5)
    cl245 p1 p2
  have cl386 : col 3 = 0 → col 11 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl361 hu
    let p1 := fun hu => cl182 a0 hu
    let p2 := of_not_ne (fun hu => cl46 p1 hu a1)
    let p3 := fun hu => cl255 p2 hu
    let p4 := fun hu => cl188 a0 hu
    let p5 := fun hu => cl366 hu
    let p6 := of_not_ne (fun hu => cl98 p4 p5 hu)
    let p7 := fun hu => cl322 hu p6
    cl86 p0 p3 p7
  have cl387 : col 25 = 1 → col 18 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl333 a0 hu
    let p1 := of_not_ne (fun hu => cl134 hu p0 a2)
    let p2 := fun hu => cl275 hu p1
    let p3 := fun hu => cl363 hu
    let p4 := fun hu => cl300 hu a0
    let p5 := of_not_ne (fun hu => cl74 a1 p4 hu)
    let p6 := fun hu => cl271 hu p5
    cl54 p2 p3 p6
  have cl388 : col 25 = 0 → col 4 ≠ 1 → col 1 ≠ 0 → col 33 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl332 a0 hu
    let p1 := of_not_ne (fun hu => cl134 p0 hu a3)
    let p2 := fun hu => cl165 hu p1
    let p3 := fun hu => cl194 hu a0
    let p4 := of_not_ne (fun hu => cl18 p3 a1 hu)
    let p5 := fun hu => cl157 hu p4
    cl6 a2 p2 p5
  have cl389 : col 18 = 0 → col 3 ≠ 0 → col 9 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl236 hu a0
    let p1 := of_not_ne (fun hu => cl38 p0 hu a2)
    let p2 := fun hu => cl180 hu p1
    let p3 := fun hu => cl278 hu a0
    let p4 := fun hu => cl364 hu
    let p5 := of_not_ne (fun hu => cl58 p3 p4 hu)
    let p6 := fun hu => cl187 hu p5
    cl14 a1 p2 p6
  have cl390 : col 10 ≠ 1 → col 30 ≠ 2 → col 19 ≠ 1 → col 10 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl42 a3 a0 hu)
    let p1 := fun hu => cl244 p0 hu
    cl381 a1 p1 a4 a2 a0
  have cl391 : col 30 ≠ 2 → col 19 ≠ 1 → col 32 ≠ 2 → col 10 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl360 hu
    let p1 := of_not_ne (fun hu => cl390 hu a0 a1 a3 a4)
    let p2 := fun hu => cl246 p1 hu
    let p3 := fun hu => cl252 p1 hu
    let p4 := of_not_ne (fun hu => cl130 hu p3 a2)
    let p5 := fun hu => cl314 hu p4
    let p6 := fun hu => cl365 hu
    let p7 := of_not_ne (fun hu => cl82 p5 p6 hu)
    let p8 := fun hu => cl289 hu p7
    let p9 := of_not_ne (fun hu => cl66 hu p2 p8)
    let p10 := fun hu => cl290 p9 hu
    let p11 := of_not_ne (fun hu => cl122 p10 hu a0)
    let p12 := fun hu => cl297 hu p11
    let p13 := fun hu => cl227 hu p9
    let p14 := fun hu => cl362 hu
    let p15 := of_not_ne (fun hu => cl34 p13 p14 hu)
    let p16 := fun hu => cl232 p15 hu
    cl70 p0 p12 p16
  have cl392 : col 28 = 0 → col 23 ≠ 0 → col 25 = 0 → col 33 ≠ 2 → col 22 ≠ 2 → col 6 ≠ 2 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl158 hu a0
    let p1 := of_not_ne (fun hu => cl388 a2 hu p0 a3)
    let p2 := fun hu => cl168 hu p1
    let p3 := of_not_ne (fun hu => cl10 hu p2 a6)
    let p4 := fun hu => cl170 p3 hu
    let p5 := of_not_ne (fun hu => cl26 p4 hu a5)
    let p6 := fun hu => cl213 p5 hu
    let p7 := fun hu => cl156 hu p1
    let p8 := of_not_ne (fun hu => cl6 p0 p7 hu)
    let p9 := fun hu => cl163 p8 hu
    let p10 := fun hu => cl248 hu a0
    let p11 := of_not_ne (fun hu => cl391 hu p6 p9 p10 a1)
    let p12 := fun hu => cl310 hu p11
    let p13 := of_not_ne (fun hu => cl78 hu p6 p12)
    let p14 := fun hu => cl302 p13 hu
    let p15 := fun hu => cl360 hu
    let p16 := fun hu => cl298 hu p11
    let p17 := of_not_ne (fun hu => cl70 p15 hu p16)
    let p18 := fun hu => cl294 p17 hu
    cl90 p14 p18 a4
  have cl393 : col 26 = 1 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl259 hu a1
    let p1 := fun hu => cl386 hu p0
    let p2 := fun hu => cl241 hu a2
    let p3 := fun hu => cl389 hu p1 p2
    let p4 := fun hu => cl384 hu a1 a2
    let p5 := fun hu => cl387 hu p3 p4
    let p6 := fun hu => cl337 hu a2
    let p7 := of_not_ne (fun hu => cl102 hu p5 p6)
    let p8 := fun hu => cl332 p7 hu
    let p9 := of_not_ne (fun hu => cl134 p8 hu p4)
    let p10 := fun hu => cl165 hu p9
    let p11 := fun hu => cl342 a0 hu
    let p12 := fun hu => cl355 hu a2
    let p13 := of_not_ne (fun hu => cl126 hu p11 p12)
    let p14 := fun hu => cl326 hu p13
    let p15 := fun hu => cl325 hu a1
    let p16 := fun hu => cl217 hu a1
    let p17 := fun hu => cl178 hu a2
    let p18 := fun hu => cl392 hu p14 p7 p4 p15 p16 p17
    let p19 := fun hu => cl339 a0 hu
    let p20 := of_not_ne (fun hu => cl114 p18 p19 hu)
    let p21 := fun hu => cl160 hu p20
    let p22 := of_not_ne (fun hu => cl6 hu p10 p21)
    let p23 := fun hu => cl161 p22 hu
    let p24 := fun hu => cl107 hu a0
    let p25 := of_not_ne (fun hu => cl385 p20 hu p14 p24 a1 p17)
    let p26 := fun hu => cl252 p25 hu
    let p27 := fun hu => cl378 hu p21 a1 a2
    cl130 p23 p26 p27
  have cl394 : col 28 = 1 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl259 hu a1
    let p1 := fun hu => cl386 hu p0
    let p2 := fun hu => cl241 hu a2
    let p3 := fun hu => cl389 hu p1 p2
    let p4 := fun hu => cl384 hu a1 a2
    let p5 := fun hu => cl387 hu p3 p4
    let p6 := fun hu => cl337 hu a2
    let p7 := of_not_ne (fun hu => cl102 hu p5 p6)
    let p8 := fun hu => cl194 hu p7
    let p9 := fun hu => cl339 hu a0
    let p10 := fun hu => cl249 hu a0
    let p11 := fun hu => cl325 hu a1
    let p12 := fun hu => cl382 hu p9 p10 p11 a2
    let p13 := fun hu => cl217 hu a1
    let p14 := of_not_ne (fun hu => cl26 hu p12 p13)
    let p15 := fun hu => cl170 hu p14
    let p16 := fun hu => cl178 hu a2
    let p17 := of_not_ne (fun hu => cl10 p15 hu p16)
    let p18 := fun hu => cl168 p17 hu
    let p19 := fun hu => cl209 p14 hu
    let p20 := fun hu => cl285 hu a0
    let p21 := of_not_ne (fun hu => cl62 p19 p20 hu)
    let p22 := fun hu => cl193 hu p21
    cl18 p8 p18 p22
  have cl395 : col 28 = 2 → col 34 = 2 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl393 hu a1 a2
    let p1 := fun hu => cl340 hu a0
    let p2 := of_not_ne (fun hu => cl106 hu p0 p1)
    let p3 := fun hu => cl263 hu p2
    let p4 := fun hu => cl208 hu a1
    let p5 := of_not_ne (fun hu => cl368 a0 hu p0 p4)
    let p6 := fun hu => cl209 hu p5
    let p7 := fun hu => cl217 hu a1
    let p8 := of_not_ne (fun hu => cl26 p6 hu p7)
    let p9 := fun hu => cl325 hu a1
    let p10 := of_not_ne (fun hu => cl382 p8 p0 hu p9 a2)
    let p11 := fun hu => cl243 p10 hu
    let p12 := fun hu => cl171 hu p8
    let p13 := fun hu => cl178 hu a2
    let p14 := of_not_ne (fun hu => cl10 hu p12 p13)
    let p15 := fun hu => cl173 p14 hu
    let p16 := fun hu => cl355 hu a2
    let p17 := fun hu => cl380 hu p15 p0 p16
    cl50 p3 p11 p17
  have cl396 : col 34 = 2 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl394 hu a0 a1
    let p1 := fun hu => cl395 hu a0 a1
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl259 hu a0
    let p4 := fun hu => cl386 hu p3
    let p5 := fun hu => cl241 hu a1
    let p6 := fun hu => cl389 hu p4 p5
    let p7 := fun hu => cl384 hu a0 a1
    let p8 := fun hu => cl387 hu p6 p7
    let p9 := fun hu => cl337 hu a1
    let p10 := of_not_ne (fun hu => cl102 hu p8 p9)
    let p11 := fun hu => cl325 hu a0
    let p12 := fun hu => cl217 hu a0
    let p13 := fun hu => cl178 hu a1
    let p14 := of_not_ne (fun hu => cl392 p2 hu p10 p7 p11 p12 p13)
    let p15 := fun hu => cl173 hu p14
    let p16 := fun hu => cl158 hu p2
    let p17 := of_not_ne (fun hu => cl388 p10 hu p16 p7)
    let p18 := fun hu => cl168 hu p17
    cl10 p15 p18 p13
  have cl397 : col 2 = 0 → col 22 ≠ 2 → col 6 ≠ 2 → col 28 = 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl360 hu
    let p1 := fun hu => cl170 a0 hu
    let p2 := of_not_ne (fun hu => cl26 p1 hu a2)
    let p3 := fun hu => cl216 p2 hu
    let p4 := fun hu => cl396 hu a4
    let p5 := of_not_ne (fun hu => cl138 hu p3 p4)
    let p6 := fun hu => cl323 hu p5
    let p7 := of_not_ne (fun hu => cl90 p6 hu a1)
    let p8 := fun hu => cl294 hu p7
    let p9 := of_not_ne (fun hu => cl70 p0 p8 hu)
    let p10 := fun hu => cl298 p9 hu
    let p11 := fun hu => cl213 p2 hu
    let p12 := fun hu => cl158 hu a3
    let p13 := fun hu => cl167 a0 hu
    let p14 := fun hu => cl284 hu a3
    let p15 := fun hu => cl210 p2 hu
    let p16 := of_not_ne (fun hu => cl62 p14 p15 hu)
    let p17 := fun hu => cl193 hu p16
    let p18 := of_not_ne (fun hu => cl18 p13 hu p17)
    let p19 := fun hu => cl156 hu p18
    let p20 := of_not_ne (fun hu => cl6 p12 p19 hu)
    let p21 := fun hu => cl163 p20 hu
    let p22 := fun hu => cl248 hu a3
    let p23 := fun hu => cl173 a0 hu
    cl391 p10 p11 p21 p22 p23
  have cl398 : col 7 = 0 → col 5 ≠ 1 → col 26 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl224 a0 hu
    let p1 := of_not_ne (fun hu => cl126 p0 hu a3)
    let p2 := fun hu => cl342 hu p1
    let p3 := fun hu => cl197 hu a0
    let p4 := of_not_ne (fun hu => cl22 p3 a1 hu)
    let p5 := fun hu => cl205 p4 hu
    cl106 a2 p2 p5
  have cl399 : col 33 ≠ 2 → col 18 ≠ 0 → col 23 ≠ 0 → col 22 ≠ 2 → col 6 ≠ 2 → col 28 = 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl178 hu a6
    let p1 := fun hu => cl392 a5 a2 hu a0 a3 a4 p0
    let p2 := fun hu => cl387 hu a1 a0
    let p3 := fun hu => cl337 hu a6
    cl102 p1 p2 p3
  have cl400 : col 32 = 2 → col 23 ≠ 0 → col 6 = 0 → col 10 ≠ 0 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl365 hu
    let p1 := fun hu => cl316 hu a0
    let p2 := of_not_ne (fun hu => cl82 hu p0 p1)
    let p3 := fun hu => cl287 hu p2
    let p4 := fun hu => cl253 hu a0
    let p5 := of_not_ne (fun hu => cl42 a3 hu p4)
    let p6 := fun hu => cl246 p5 hu
    let p7 := of_not_ne (fun hu => cl66 p3 p6 hu)
    let p8 := fun hu => cl243 p5 hu
    let p9 := of_not_ne (fun hu => cl376 a2 hu p8 a1 a4)
    cl292 p7 p9
  have cl401 : col 18 = 0 → col 7 ≠ 0 → col 9 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl236 hu a0
    let p1 := of_not_ne (fun hu => cl38 p0 hu a2)
    let p2 := fun hu => cl219 hu p1
    let p3 := of_not_ne (fun hu => cl30 a1 p2 hu)
    let p4 := of_not_ne (fun hu => cl389 a0 hu a2)
    let p5 := of_not_ne (fun hu => cl386 p4 hu)
    cl223 p3 p5
  have cl402 : col 23 ≠ 0 → col 22 ≠ 2 → col 6 ≠ 2 → col 28 = 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl367 hu
    let p1 := fun hu => cl397 hu a1 a2 a3 a4
    let p2 := fun hu => cl178 hu a4
    let p3 := of_not_ne (fun hu => cl10 p1 hu p2)
    let p4 := fun hu => cl171 p3 hu
    let p5 := of_not_ne (fun hu => cl26 hu p4 a2)
    let p6 := fun hu => cl215 p5 hu
    let p7 := fun hu => cl396 hu a4
    let p8 := of_not_ne (fun hu => cl138 p6 hu p7)
    let p9 := fun hu => cl207 hu p8
    let p10 := fun hu => cl338 hu a3
    let p11 := fun hu => cl355 hu a4
    let p12 := fun hu => cl398 hu p9 p10 p11
    let p13 := fun hu => cl241 hu a4
    let p14 := fun hu => cl401 hu p12 p13
    let p15 := of_not_ne (fun hu => cl399 hu p14 a0 a1 a2 a3 a4)
    let p16 := fun hu => cl352 hu p15
    let p17 := of_not_ne (fun hu => cl110 hu p0 p16)
    let p18 := fun hu => cl347 p17 hu
    let p19 := fun hu => cl158 hu a3
    let p20 := fun hu => cl166 hu p15
    let p21 := of_not_ne (fun hu => cl6 p19 hu p20)
    let p22 := fun hu => cl162 p21 hu
    let p23 := fun hu => cl248 hu a3
    let p24 := fun hu => cl400 hu a0 p5 p23 p2
    cl130 p18 p22 p24
  have cl403 : col 33 = 2 → col 32 ≠ 2 → col 1 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl367 hu
    let p1 := fun hu => cl352 hu a0
    let p2 := of_not_ne (fun hu => cl110 hu p0 p1)
    let p3 := fun hu => cl347 p2 hu
    let p4 := fun hu => cl166 hu a0
    let p5 := of_not_ne (fun hu => cl6 a2 hu p4)
    let p6 := fun hu => cl162 p5 hu
    cl130 p3 p6 a1
  have cl404 : col 22 ≠ 2 → col 6 ≠ 2 → col 28 = 0 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl397 hu a0 a1 a2 a3
    let p1 := fun hu => cl178 hu a3
    let p2 := of_not_ne (fun hu => cl10 p0 hu p1)
    let p3 := fun hu => cl168 p2 hu
    let p4 := fun hu => cl158 hu a2
    let p5 := fun hu => cl248 hu a2
    let p6 := of_not_ne (fun hu => cl402 hu a0 a1 a2 a3)
    let p7 := fun hu => cl260 hu p6
    let p8 := fun hu => cl338 hu a2
    let p9 := fun hu => cl326 p6 hu
    let p10 := fun hu => cl355 hu a3
    let p11 := of_not_ne (fun hu => cl126 p9 hu p10)
    let p12 := fun hu => cl342 hu p11
    let p13 := of_not_ne (fun hu => cl106 p8 p12 hu)
    let p14 := fun hu => cl265 hu p13
    let p15 := of_not_ne (fun hu => cl50 p7 hu p14)
    let p16 := fun hu => cl243 hu p15
    let p17 := of_not_ne (fun hu => cl42 p5 p16 hu)
    let p18 := fun hu => cl253 p17 hu
    let p19 := fun hu => cl403 hu p18 p4
    let p20 := fun hu => cl388 hu p3 p4 p19
    let p21 := fun hu => cl171 p2 hu
    let p22 := of_not_ne (fun hu => cl26 hu p21 a1)
    let p23 := fun hu => cl215 p22 hu
    let p24 := fun hu => cl396 hu a3
    let p25 := of_not_ne (fun hu => cl138 p23 hu p24)
    let p26 := fun hu => cl207 hu p25
    let p27 := fun hu => cl398 hu p26 p8 p10
    let p28 := fun hu => cl241 hu a3
    let p29 := fun hu => cl401 hu p27 p28
    let p30 := fun hu => cl387 hu p29 p19
    let p31 := fun hu => cl337 hu a3
    cl102 p20 p30 p31
  have cl405 : col 2 = 1 → col 33 ≠ 2 → col 6 ≠ 2 → col 28 = 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl168 a0 hu
    let p1 := fun hu => cl158 hu a3
    let p2 := fun hu => cl388 hu p0 p1 a1
    let p3 := fun hu => cl337 hu a4
    let p4 := of_not_ne (fun hu => cl102 p2 hu p3)
    let p5 := of_not_ne (fun hu => cl387 p4 hu a1)
    let p6 := fun hu => cl241 hu a4
    let p7 := of_not_ne (fun hu => cl401 p5 hu p6)
    let p8 := fun hu => cl171 a0 hu
    let p9 := of_not_ne (fun hu => cl26 hu p8 a2)
    let p10 := fun hu => cl215 p9 hu
    let p11 := fun hu => cl396 hu a4
    let p12 := of_not_ne (fun hu => cl138 p10 hu p11)
    let p13 := fun hu => cl207 hu p12
    let p14 := fun hu => cl338 hu a3
    let p15 := fun hu => cl355 hu a4
    cl398 p7 p13 p14 p15
  have cl406 : col 2 = 0 → col 11 ≠ 1 → col 6 ≠ 2 → col 15 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl170 a0 hu
    let p1 := of_not_ne (fun hu => cl26 p0 hu a2)
    let p2 := fun hu => cl216 p1 hu
    let p3 := fun hu => cl396 hu a4
    let p4 := of_not_ne (fun hu => cl138 hu p2 p3)
    let p5 := fun hu => cl206 hu p4
    let p6 := fun hu => cl210 p1 hu
    let p7 := of_not_ne (fun hu => cl62 a3 p6 hu)
    let p8 := fun hu => cl202 hu p7
    let p9 := of_not_ne (fun hu => cl22 p5 hu p8)
    let p10 := fun hu => cl198 p9 hu
    let p11 := fun hu => cl257 hu p4
    let p12 := of_not_ne (fun hu => cl46 p11 a1 hu)
    let p13 := fun hu => cl223 hu p12
    let p14 := of_not_ne (fun hu => cl30 hu p10 p13)
    let p15 := fun hu => cl218 p14 hu
    let p16 := fun hu => cl241 hu a4
    let p17 := of_not_ne (fun hu => cl38 p15 hu p16)
    let p18 := fun hu => cl180 hu p17
    let p19 := fun hu => cl184 hu p12
    let p20 := of_not_ne (fun hu => cl14 hu p18 p19)
    let p21 := fun hu => cl185 p20 hu
    let p22 := fun hu => cl364 hu
    let p23 := fun hu => cl167 a0 hu
    let p24 := fun hu => cl193 hu p7
    let p25 := of_not_ne (fun hu => cl18 p23 hu p24)
    let p26 := fun hu => cl195 p25 hu
    let p27 := fun hu => cl337 hu a4
    let p28 := of_not_ne (fun hu => cl102 hu p26 p27)
    let p29 := fun hu => cl299 hu p28
    let p30 := fun hu => cl237 p17 hu
    let p31 := of_not_ne (fun hu => cl74 p29 p30 hu)
    let p32 := fun hu => cl280 hu p31
    cl58 p21 p22 p32
  have cl407 : col 6 ≠ 2 → col 28 = 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl338 hu a1
    let p1 := fun hu => cl361 hu
    let p2 := of_not_ne (fun hu => cl404 hu a0 a1 a2)
    let p3 := fun hu => cl319 hu p2
    let p4 := of_not_ne (fun hu => cl86 p1 hu p3)
    let p5 := fun hu => cl255 hu p4
    let p6 := fun hu => cl284 hu a1
    let p7 := fun hu => cl406 hu p5 a0 p6 a2
    let p8 := fun hu => cl178 hu a2
    let p9 := of_not_ne (fun hu => cl10 p7 hu p8)
    let p10 := of_not_ne (fun hu => cl405 p9 hu a0 a1 a2)
    let p11 := fun hu => cl158 hu a1
    let p12 := of_not_ne (fun hu => cl403 p10 hu p11)
    let p13 := fun hu => cl171 p9 hu
    let p14 := of_not_ne (fun hu => cl26 hu p13 a0)
    let p15 := fun hu => cl248 hu a1
    let p16 := of_not_ne (fun hu => cl400 p12 hu p14 p15 p8)
    let p17 := fun hu => cl326 p16 hu
    let p18 := fun hu => cl355 hu a2
    let p19 := of_not_ne (fun hu => cl126 p17 hu p18)
    let p20 := fun hu => cl342 hu p19
    let p21 := fun hu => cl260 hu p16
    let p22 := fun hu => cl253 hu p12
    let p23 := of_not_ne (fun hu => cl42 p15 hu p22)
    let p24 := fun hu => cl243 p23 hu
    let p25 := of_not_ne (fun hu => cl50 p21 p24 hu)
    let p26 := fun hu => cl265 p25 hu
    cl106 p0 p20 p26
  have cl408 : col 23 = 0 → col 12 ≠ 1 → col 26 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl326 a0 hu
    let p1 := of_not_ne (fun hu => cl126 p0 hu a3)
    let p2 := fun hu => cl342 hu p1
    let p3 := fun hu => cl260 hu a0
    let p4 := of_not_ne (fun hu => cl50 p3 a1 hu)
    let p5 := fun hu => cl265 p4 hu
    cl106 a2 p2 p5
  have cl409 : col 30 = 1 → col 22 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl309 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu p0 a2)
    let p2 := fun hu => cl302 p1 hu
    let p3 := fun hu => cl360 hu
    let p4 := fun hu => cl297 hu a0
    let p5 := of_not_ne (fun hu => cl70 p3 p4 hu)
    let p6 := fun hu => cl295 p5 hu
    cl90 p2 a1 p6
  have cl410 : col 33 ≠ 2 → col 18 ≠ 0 → col 4 ≠ 1 → col 1 ≠ 0 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl388 hu a2 a3 a0
    let p1 := fun hu => cl387 hu a1 a0
    cl102 p0 p1 a4
  have cl411 : col 22 = 1 → col 7 ≠ 0 → col 5 ≠ 1 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl324 a0 hu
    let p1 := of_not_ne (fun hu => cl138 hu p0 a3)
    let p2 := fun hu => cl257 hu p1
    let p3 := fun hu => cl361 hu
    let p4 := fun hu => cl318 hu a0
    let p5 := of_not_ne (fun hu => cl86 p3 p4 hu)
    let p6 := fun hu => cl256 hu p5
    let p7 := of_not_ne (fun hu => cl46 p2 hu p6)
    let p8 := fun hu => cl222 hu p7
    let p9 := fun hu => cl206 hu p1
    let p10 := of_not_ne (fun hu => cl22 p9 a2 hu)
    let p11 := fun hu => cl199 p10 hu
    cl30 a1 p8 p11
  have cl412 : col 28 = 0 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl248 hu a0
    let p1 := fun hu => cl284 hu a0
    let p2 := of_not_ne (fun hu => cl407 hu a0 a1)
    let p3 := fun hu => cl211 p2 hu
    let p4 := of_not_ne (fun hu => cl62 p1 hu p3)
    let p5 := fun hu => cl201 hu p4
    let p6 := fun hu => cl338 hu a0
    let p7 := fun hu => cl355 hu a1
    let p8 := fun hu => cl398 hu p5 p6 p7
    let p9 := fun hu => cl241 hu a1
    let p10 := fun hu => cl401 hu p8 p9
    let p11 := fun hu => cl192 hu p4
    let p12 := fun hu => cl158 hu a0
    let p13 := fun hu => cl337 hu a1
    let p14 := of_not_ne (fun hu => cl410 hu p10 p11 p12 p13)
    let p15 := of_not_ne (fun hu => cl403 p14 hu p12)
    let p16 := fun hu => cl253 hu p15
    let p17 := of_not_ne (fun hu => cl42 p0 hu p16)
    let p18 := fun hu => cl243 p17 hu
    let p19 := fun hu => cl408 hu p18 p6 p7
    let p20 := fun hu => cl396 hu a1
    let p21 := fun hu => cl411 hu p8 p5 p20
    let p22 := fun hu => cl214 p2 hu
    let p23 := fun hu => cl409 hu p21 p22
    let p24 := fun hu => cl365 hu
    let p25 := fun hu => cl316 hu p15
    let p26 := of_not_ne (fun hu => cl82 hu p24 p25)
    let p27 := fun hu => cl287 hu p26
    let p28 := fun hu => cl246 p17 hu
    let p29 := of_not_ne (fun hu => cl66 p27 p28 hu)
    let p30 := fun hu => cl292 p29 hu
    let p31 := of_not_ne (fun hu => cl122 hu p23 p30)
    let p32 := fun hu => cl308 hu p31
    let p33 := of_not_ne (fun hu => cl78 p32 hu p22)
    let p34 := fun hu => cl306 p33 hu
    let p35 := fun hu => cl266 hu p31
    let p36 := of_not_ne (fun hu => cl50 p35 p18 hu)
    let p37 := fun hu => cl262 p36 hu
    cl94 p19 p34 p37
  have cl413 : col 30 = 0 → col 23 ≠ 0 → col 12 ≠ 1 → col 19 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl308 hu a0
    let p1 := of_not_ne (fun hu => cl78 p0 hu a3)
    let p2 := fun hu => cl306 p1 hu
    let p3 := fun hu => cl266 hu a0
    let p4 := of_not_ne (fun hu => cl50 p3 a2 hu)
    let p5 := fun hu => cl262 p4 hu
    cl94 a1 p2 p5
  have cl414 : col 26 ≠ 0 → col 30 ≠ 1 → col 19 ≠ 2 → col 15 = 1 → col 18 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl412 hu a5
    let p1 := fun hu => cl285 a3 hu
    let p2 := of_not_ne (fun hu => cl114 p0 p1 hu)
    let p3 := fun hu => cl340 hu p2
    let p4 := of_not_ne (fun hu => cl106 a0 hu p3)
    let p5 := fun hu => cl264 hu p4
    let p6 := fun hu => cl355 hu a5
    let p7 := fun hu => cl408 hu p5 a0 p6
    let p8 := fun hu => cl413 hu p7 p5 a2
    let p9 := of_not_ne (fun hu => cl122 p8 a1 hu)
    let p10 := fun hu => cl268 hu p9
    let p11 := of_not_ne (fun hu => cl50 hu p5 p10)
    let p12 := fun hu => cl242 hu p11
    let p13 := fun hu => cl250 hu p2
    let p14 := of_not_ne (fun hu => cl42 p12 hu p13)
    let p15 := fun hu => cl246 p14 hu
    let p16 := fun hu => cl292 hu p9
    let p17 := of_not_ne (fun hu => cl66 hu p15 p16)
    let p18 := fun hu => cl287 p17 hu
    let p19 := fun hu => cl365 hu
    let p20 := of_not_ne (fun hu => cl82 p18 p19 hu)
    let p21 := fun hu => cl316 p20 hu
    let p22 := fun hu => cl252 p14 hu
    let p23 := of_not_ne (fun hu => cl130 hu p22 p21)
    let p24 := fun hu => cl161 hu p23
    let p25 := fun hu => cl403 hu p21 p24
    let p26 := fun hu => cl192 hu a3
    let p27 := fun hu => cl337 hu a5
    cl410 p25 a4 p26 p24 p27
  have cl415 : col 26 = 0 → col 28 = 2 → col 15 ≠ 0 → col 7 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl341 a0 hu
    let p1 := of_not_ne (fun hu => cl126 p0 hu a4)
    let p2 := fun hu => cl225 hu p1
    let p3 := fun hu => cl107 a0 hu
    let p4 := of_not_ne (fun hu => cl368 a1 a2 p3 hu)
    let p5 := fun hu => cl199 p4 hu
    cl30 a3 p2 p5
  have cl416 : col 19 ≠ 2 → col 26 ≠ 0 → col 22 ≠ 1 → col 15 = 1 → col 18 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl409 hu a2 a0
    cl414 a1 p0 a0 a3 a4 a5
  have cl417 : col 15 = 1 → col 7 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl210 hu a0
    let p1 := fun hu => cl412 hu a2
    let p2 := fun hu => cl285 a0 hu
    let p3 := of_not_ne (fun hu => cl114 p1 p2 hu)
    let p4 := fun hu => cl63 hu a0
    let p5 := fun hu => cl355 hu a2
    let p6 := fun hu => cl415 hu p3 p4 a1 p5
    let p7 := fun hu => cl201 hu a0
    let p8 := fun hu => cl396 hu a2
    let p9 := fun hu => cl411 hu a1 p7 p8
    let p10 := fun hu => cl241 hu a2
    let p11 := fun hu => cl401 hu a1 p10
    let p12 := of_not_ne (fun hu => cl416 hu p6 p9 a0 p11 a2)
    let p13 := fun hu => cl214 hu p12
    let p14 := of_not_ne (fun hu => cl26 hu p0 p13)
    let p15 := fun hu => cl310 p12 hu
    let p16 := fun hu => cl340 hu p3
    let p17 := of_not_ne (fun hu => cl106 p6 hu p16)
    let p18 := fun hu => cl264 hu p17
    let p19 := fun hu => cl408 hu p18 p6 p5
    let p20 := fun hu => cl178 hu a2
    cl376 p14 p15 p18 p19 p20
  have cl418 : col 15 = 2 → col 19 = 2 → col 18 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl412 hu a3
    let p1 := fun hu => cl286 a0 hu
    let p2 := of_not_ne (fun hu => cl114 p0 hu p1)
    let p3 := fun hu => cl339 hu p2
    let p4 := fun hu => cl249 hu p2
    let p5 := fun hu => cl304 a1 hu
    let p6 := fun hu => cl382 hu p3 p4 p5 a3
    let p7 := fun hu => cl211 hu a0
    let p8 := of_not_ne (fun hu => cl26 hu p6 p7)
    let p9 := fun hu => cl170 hu p8
    let p10 := fun hu => cl178 hu a3
    let p11 := of_not_ne (fun hu => cl10 p9 hu p10)
    let p12 := fun hu => cl168 p11 hu
    let p13 := fun hu => cl193 hu a0
    let p14 := of_not_ne (fun hu => cl18 hu p12 p13)
    let p15 := fun hu => cl155 hu p14
    let p16 := fun hu => cl159 hu p2
    let p17 := of_not_ne (fun hu => cl6 p15 p16 hu)
    let p18 := fun hu => cl337 hu a3
    let p19 := of_not_ne (fun hu => cl410 hu a2 p12 p15 p18)
    cl166 p17 p19
  have cl419 : col 19 = 2 → col 7 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl412 hu a2
    let p1 := fun hu => cl310 a0 hu
    let p2 := fun hu => cl417 hu a1 a2
    let p3 := fun hu => cl241 hu a2
    let p4 := fun hu => cl401 hu a1 p3
    let p5 := fun hu => cl418 hu a0 p4 a2
    let p6 := of_not_ne (fun hu => cl62 hu p2 p5)
    let p7 := fun hu => cl209 hu p6
    let p8 := fun hu => cl214 hu a0
    let p9 := of_not_ne (fun hu => cl26 p7 hu p8)
    let p10 := fun hu => cl171 hu p9
    let p11 := fun hu => cl178 hu a2
    let p12 := of_not_ne (fun hu => cl10 hu p10 p11)
    let p13 := fun hu => cl173 p12 hu
    let p14 := fun hu => cl216 p9 hu
    let p15 := fun hu => cl396 hu a2
    let p16 := of_not_ne (fun hu => cl138 hu p14 p15)
    let p17 := fun hu => cl323 hu p16
    let p18 := fun hu => cl304 a0 hu
    let p19 := of_not_ne (fun hu => cl90 p17 hu p18)
    let p20 := of_not_ne (fun hu => cl411 p19 a1 hu p15)
    let p21 := fun hu => cl204 p20 hu
    let p22 := fun hu => cl355 hu a2
    let p23 := fun hu => cl380 hu p13 p21 p22
    let p24 := fun hu => cl81 hu a0
    let p25 := of_not_ne (fun hu => cl381 p1 p23 p13 p24 hu)
    let p26 := fun hu => cl249 p25 hu
    let p27 := fun hu => cl307 a0 hu
    let p28 := of_not_ne (fun hu => cl94 p13 hu p27)
    let p29 := fun hu => cl327 p28 hu
    let p30 := of_not_ne (fun hu => cl126 hu p29 p22)
    let p31 := fun hu => cl341 hu p30
    let p32 := of_not_ne (fun hu => cl106 p31 p21 hu)
    let p33 := fun hu => cl340 p32 hu
    cl114 p0 p26 p33
  have cl420 : col 26 ≠ 1 → col 26 ≠ 2 → col 5 ≠ 0 → col 7 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl360 hu
    let p1 := of_not_ne (fun hu => cl106 hu a0 a1)
    let p2 := fun hu => cl341 p1 hu
    let p3 := fun hu => cl355 hu a4
    let p4 := of_not_ne (fun hu => cl126 p2 hu p3)
    let p5 := fun hu => cl225 hu p4
    let p6 := of_not_ne (fun hu => cl30 a3 p5 hu)
    let p7 := fun hu => cl199 hu p6
    let p8 := of_not_ne (fun hu => cl22 a2 hu p7)
    let p9 := fun hu => cl207 p8 hu
    let p10 := fun hu => cl396 hu a4
    let p11 := of_not_ne (fun hu => cl138 hu p9 p10)
    let p12 := fun hu => cl323 hu p11
    let p13 := fun hu => cl361 hu
    let p14 := fun hu => cl257 hu p11
    let p15 := fun hu => cl223 p6 hu
    let p16 := of_not_ne (fun hu => cl46 p14 hu p15)
    let p17 := fun hu => cl255 p16 hu
    let p18 := of_not_ne (fun hu => cl86 p13 p17 hu)
    let p19 := fun hu => cl319 p18 hu
    let p20 := of_not_ne (fun hu => cl90 p12 hu p19)
    let p21 := fun hu => cl294 hu p20
    let p22 := of_not_ne (fun hu => cl70 p0 p21 hu)
    let p23 := fun hu => cl298 p22 hu
    let p24 := fun hu => cl303 hu p20
    let p25 := fun hu => cl419 hu a3 a4
    let p26 := of_not_ne (fun hu => cl78 hu p24 p25)
    let p27 := fun hu => cl305 p26 hu
    let p28 := fun hu => cl380 hu p27 a0 p3
    let p29 := of_not_ne (fun hu => cl381 p23 p28 p27 p24 hu)
    let p30 := fun hu => cl263 hu p1
    let p31 := of_not_ne (fun hu => cl50 p30 hu p28)
    cl243 p29 p31
  have cl421 : col 28 = 2 → col 5 ≠ 0 → col 7 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl340 hu a0
    let p1 := of_not_ne (fun hu => cl420 hu p0 a1 a2 a3)
    let p2 := fun hu => cl264 hu p1
    let p3 := fun hu => cl107 hu p1
    let p4 := fun hu => cl355 hu a3
    let p5 := fun hu => cl408 hu p2 p3 p4
    let p6 := fun hu => cl419 hu a2 a3
    let p7 := fun hu => cl413 hu p5 p2 p6
    let p8 := fun hu => cl204 hu p1
    let p9 := fun hu => cl396 hu a3
    let p10 := fun hu => cl411 hu a2 p8 p9
    let p11 := fun hu => cl409 hu p10 p6
    let p12 := of_not_ne (fun hu => cl122 p7 p11 hu)
    let p13 := fun hu => cl268 hu p12
    let p14 := of_not_ne (fun hu => cl50 hu p2 p13)
    let p15 := fun hu => cl242 hu p14
    let p16 := fun hu => cl250 hu a0
    let p17 := of_not_ne (fun hu => cl42 p15 hu p16)
    let p18 := fun hu => cl252 p17 hu
    let p19 := fun hu => cl246 p17 hu
    let p20 := fun hu => cl292 hu p12
    let p21 := of_not_ne (fun hu => cl66 hu p19 p20)
    let p22 := fun hu => cl287 p21 hu
    let p23 := fun hu => cl365 hu
    let p24 := of_not_ne (fun hu => cl82 p22 p23 hu)
    let p25 := fun hu => cl316 p24 hu
    let p26 := of_not_ne (fun hu => cl130 hu p18 p25)
    let p27 := fun hu => cl161 hu p26
    let p28 := fun hu => cl160 hu a0
    let p29 := of_not_ne (fun hu => cl6 p27 hu p28)
    let p30 := fun hu => cl403 hu p25 p27
    let p31 := fun hu => cl241 hu a3
    let p32 := fun hu => cl401 hu a2 p31
    let p33 := fun hu => cl337 hu a3
    let p34 := of_not_ne (fun hu => cl410 p30 p32 hu p27 p33)
    cl156 p29 p34
  have cl422 : col 5 ≠ 0 → col 7 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl360 hu
    let p1 := fun hu => cl412 hu a2
    let p2 := fun hu => cl421 hu a0 a1 a2
    let p3 := of_not_ne (fun hu => cl114 p1 hu p2)
    let p4 := fun hu => cl339 hu p3
    let p5 := of_not_ne (fun hu => cl420 p4 hu a0 a1 a2)
    let p6 := fun hu => cl205 hu p5
    let p7 := of_not_ne (fun hu => cl22 a0 hu p6)
    let p8 := fun hu => cl207 p7 hu
    let p9 := fun hu => cl396 hu a2
    let p10 := of_not_ne (fun hu => cl138 hu p8 p9)
    let p11 := fun hu => cl323 hu p10
    let p12 := fun hu => cl361 hu
    let p13 := fun hu => cl257 hu p10
    let p14 := fun hu => cl198 p7 hu
    let p15 := of_not_ne (fun hu => cl30 a1 p14 hu)
    let p16 := fun hu => cl223 p15 hu
    let p17 := of_not_ne (fun hu => cl46 p13 hu p16)
    let p18 := fun hu => cl255 p17 hu
    let p19 := of_not_ne (fun hu => cl86 p12 p18 hu)
    let p20 := fun hu => cl319 p19 hu
    let p21 := of_not_ne (fun hu => cl90 p11 hu p20)
    let p22 := fun hu => cl294 hu p21
    let p23 := of_not_ne (fun hu => cl70 p0 p22 hu)
    let p24 := fun hu => cl298 p23 hu
    let p25 := fun hu => cl265 hu p5
    let p26 := fun hu => cl303 hu p21
    let p27 := fun hu => cl419 hu a1 a2
    let p28 := of_not_ne (fun hu => cl78 hu p26 p27)
    let p29 := fun hu => cl305 p28 hu
    let p30 := fun hu => cl249 hu p3
    cl381 p24 p25 p29 p26 p30
  have cl423 : col 7 ≠ 0 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl422 hu a0 a1)
    let p1 := fun hu => cl206 p0 hu
    let p2 := fun hu => cl396 hu a1
    let p3 := of_not_ne (fun hu => cl138 p1 hu p2)
    let p4 := fun hu => cl258 hu p3
    let p5 := fun hu => cl200 p0 hu
    let p6 := fun hu => cl417 hu a0 a1
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl211 hu p7
    let p9 := fun hu => cl406 hu p4 p8 p5 a1
    let p10 := fun hu => cl178 hu a1
    let p11 := of_not_ne (fun hu => cl10 p9 hu p10)
    let p12 := fun hu => cl168 p11 hu
    let p13 := fun hu => cl193 hu p7
    let p14 := of_not_ne (fun hu => cl18 hu p12 p13)
    let p15 := fun hu => cl155 hu p14
    let p16 := fun hu => cl412 hu a1
    let p17 := fun hu => cl286 p7 hu
    let p18 := of_not_ne (fun hu => cl114 p16 hu p17)
    let p19 := fun hu => cl159 hu p18
    let p20 := of_not_ne (fun hu => cl6 p15 p19 hu)
    let p21 := fun hu => cl241 hu a1
    let p22 := fun hu => cl401 hu a0 p21
    let p23 := fun hu => cl337 hu a1
    let p24 := of_not_ne (fun hu => cl410 hu p22 p12 p15 p23)
    cl166 p20 p24
  have cl424 : col 28 = 1 → col 15 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl423 hu a2)
    let p1 := fun hu => cl197 hu p0
    let p2 := fun hu => cl285 hu a0
    let p3 := of_not_ne (fun hu => cl62 a1 p2 hu)
    let p4 := fun hu => cl202 hu p3
    let p5 := of_not_ne (fun hu => cl22 p1 hu p4)
    let p6 := fun hu => cl207 p5 hu
    let p7 := fun hu => cl396 hu a2
    let p8 := of_not_ne (fun hu => cl138 hu p6 p7)
    let p9 := fun hu => cl215 hu p8
    let p10 := fun hu => cl211 hu p3
    let p11 := of_not_ne (fun hu => cl26 p9 hu p10)
    let p12 := fun hu => cl171 hu p11
    let p13 := fun hu => cl178 hu a2
    let p14 := of_not_ne (fun hu => cl10 hu p12 p13)
    let p15 := of_not_ne (fun hu => cl406 p14 hu p10 a1 a2)
    let p16 := fun hu => cl361 hu
    let p17 := fun hu => cl339 hu a0
    let p18 := fun hu => cl249 hu a0
    let p19 := of_not_ne (fun hu => cl382 p11 p17 p18 hu a2)
    let p20 := fun hu => cl319 hu p19
    let p21 := of_not_ne (fun hu => cl86 p16 hu p20)
    cl255 p15 p21
  have cl425 : col 22 = 1 → col 19 ≠ 2 → col 12 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl303 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu p0 a1)
    let p2 := fun hu => cl308 p1 hu
    let p3 := fun hu => cl360 hu
    let p4 := fun hu => cl294 hu a0
    let p5 := of_not_ne (fun hu => cl70 p3 p4 hu)
    let p6 := fun hu => cl298 p5 hu
    let p7 := of_not_ne (fun hu => cl122 p2 hu p6)
    let p8 := fun hu => cl267 hu p7
    let p9 := fun hu => cl305 p1 hu
    let p10 := of_not_ne (fun hu => cl423 hu a3)
    let p11 := fun hu => cl224 p10 hu
    let p12 := fun hu => cl355 hu a3
    let p13 := of_not_ne (fun hu => cl126 p11 hu p12)
    let p14 := fun hu => cl342 hu p13
    let p15 := fun hu => cl380 hu p9 p14 p12
    cl50 a2 p8 p15
  have cl426 : col 34 = 0 → col 15 ≠ 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl423 hu a2)
    let p1 := fun hu => cl218 p0 hu
    let p2 := fun hu => cl241 hu a2
    let p3 := of_not_ne (fun hu => cl38 p1 hu p2)
    let p4 := fun hu => cl237 p3 hu
    let p5 := fun hu => cl180 hu p3
    let p6 := fun hu => cl257 hu a0
    let p7 := fun hu => cl361 hu
    let p8 := fun hu => cl323 hu a0
    let p9 := fun hu => cl215 hu a0
    let p10 := fun hu => cl412 hu a2
    let p11 := fun hu => cl424 hu a1 a2
    let p12 := of_not_ne (fun hu => cl114 p10 p11 hu)
    let p13 := fun hu => cl286 hu p12
    let p14 := of_not_ne (fun hu => cl62 a1 hu p13)
    let p15 := fun hu => cl210 hu p14
    let p16 := of_not_ne (fun hu => cl26 p9 p15 hu)
    let p17 := fun hu => cl214 p16 hu
    let p18 := fun hu => cl201 hu p14
    let p19 := fun hu => cl355 hu a2
    let p20 := of_not_ne (fun hu => cl398 p0 p18 hu p19)
    let p21 := fun hu => cl263 hu p20
    let p22 := fun hu => cl425 hu p17 p21 a2
    let p23 := of_not_ne (fun hu => cl90 p8 p22 hu)
    let p24 := fun hu => cl319 hu p23
    let p25 := of_not_ne (fun hu => cl86 p7 hu p24)
    let p26 := fun hu => cl255 hu p25
    let p27 := of_not_ne (fun hu => cl46 p6 p26 hu)
    let p28 := fun hu => cl184 hu p27
    let p29 := of_not_ne (fun hu => cl14 hu p5 p28)
    let p30 := fun hu => cl185 p29 hu
    let p31 := fun hu => cl364 hu
    let p32 := of_not_ne (fun hu => cl58 p30 p31 hu)
    let p33 := fun hu => cl280 p32 hu
    let p34 := of_not_ne (fun hu => cl74 hu p4 p33)
    let p35 := fun hu => cl299 p34 hu
    let p36 := fun hu => cl337 hu a2
    let p37 := of_not_ne (fun hu => cl102 p35 hu p36)
    let p38 := fun hu => cl333 p37 hu
    let p39 := fun hu => cl269 hu p34
    let p40 := fun hu => cl363 hu
    let p41 := of_not_ne (fun hu => cl54 p39 p40 hu)
    let p42 := fun hu => cl277 p41 hu
    let p43 := of_not_ne (fun hu => cl134 hu p38 p42)
    let p44 := fun hu => cl164 hu p43
    let p45 := fun hu => cl160 hu p12
    let p46 := of_not_ne (fun hu => cl6 p44 hu p45)
    let p47 := fun hu => cl162 p46 hu
    let p48 := fun hu => cl350 hu p43
    let p49 := fun hu => cl367 hu
    let p50 := of_not_ne (fun hu => cl110 p48 p49 hu)
    let p51 := fun hu => cl349 p50 hu
    let p52 := of_not_ne (fun hu => cl130 hu p47 p51)
    let p53 := fun hu => cl251 hu p52
    let p54 := fun hu => cl250 hu p12
    let p55 := of_not_ne (fun hu => cl42 p53 hu p54)
    let p56 := fun hu => cl246 p55 hu
    let p57 := fun hu => cl314 hu p52
    let p58 := fun hu => cl365 hu
    let p59 := of_not_ne (fun hu => cl82 p57 p58 hu)
    let p60 := fun hu => cl289 hu p59
    let p61 := of_not_ne (fun hu => cl66 hu p56 p60)
    let p62 := fun hu => cl290 p61 hu
    let p63 := fun hu => cl409 hu p22 p17
    let p64 := fun hu => cl243 p55 hu
    let p65 := of_not_ne (fun hu => cl50 p21 p64 hu)
    let p66 := fun hu => cl268 p65 hu
    cl122 p62 p63 p66
  have cl427 : col 15 ≠ 0 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl360 hu
    let p1 := of_not_ne (fun hu => cl423 hu a1)
    let p2 := fun hu => cl218 p1 hu
    let p3 := fun hu => cl241 hu a1
    let p4 := of_not_ne (fun hu => cl38 p2 hu p3)
    let p5 := fun hu => cl237 p4 hu
    let p6 := fun hu => cl180 hu p4
    let p7 := fun hu => cl221 p1 hu
    let p8 := fun hu => cl426 hu a0 a1
    let p9 := fun hu => cl396 hu a1
    let p10 := of_not_ne (fun hu => cl138 p8 hu p9)
    let p11 := fun hu => cl258 hu p10
    let p12 := of_not_ne (fun hu => cl46 p7 p11 hu)
    let p13 := fun hu => cl184 hu p12
    let p14 := of_not_ne (fun hu => cl14 hu p6 p13)
    let p15 := fun hu => cl185 p14 hu
    let p16 := fun hu => cl364 hu
    let p17 := of_not_ne (fun hu => cl58 p15 p16 hu)
    let p18 := fun hu => cl280 p17 hu
    let p19 := of_not_ne (fun hu => cl74 hu p5 p18)
    let p20 := fun hu => cl299 p19 hu
    let p21 := fun hu => cl337 hu a1
    let p22 := of_not_ne (fun hu => cl102 p20 hu p21)
    let p23 := fun hu => cl333 p22 hu
    let p24 := fun hu => cl269 hu p19
    let p25 := fun hu => cl363 hu
    let p26 := of_not_ne (fun hu => cl54 p24 p25 hu)
    let p27 := fun hu => cl277 p26 hu
    let p28 := of_not_ne (fun hu => cl134 hu p23 p27)
    let p29 := fun hu => cl164 hu p28
    let p30 := fun hu => cl412 hu a1
    let p31 := fun hu => cl424 hu a0 a1
    let p32 := of_not_ne (fun hu => cl114 p30 p31 hu)
    let p33 := fun hu => cl160 hu p32
    let p34 := of_not_ne (fun hu => cl6 p29 hu p33)
    let p35 := fun hu => cl162 p34 hu
    let p36 := fun hu => cl350 hu p28
    let p37 := fun hu => cl367 hu
    let p38 := of_not_ne (fun hu => cl110 p36 p37 hu)
    let p39 := fun hu => cl349 p38 hu
    let p40 := of_not_ne (fun hu => cl130 hu p35 p39)
    let p41 := fun hu => cl251 hu p40
    let p42 := fun hu => cl250 hu p32
    let p43 := of_not_ne (fun hu => cl42 p41 hu p42)
    let p44 := fun hu => cl246 p43 hu
    let p45 := fun hu => cl314 hu p40
    let p46 := fun hu => cl365 hu
    let p47 := of_not_ne (fun hu => cl82 p45 p46 hu)
    let p48 := fun hu => cl289 hu p47
    let p49 := of_not_ne (fun hu => cl66 hu p44 p48)
    let p50 := fun hu => cl290 p49 hu
    let p51 := fun hu => cl207 hu p10
    let p52 := fun hu => cl355 hu a1
    let p53 := of_not_ne (fun hu => cl398 p1 p51 hu p52)
    let p54 := fun hu => cl263 hu p53
    let p55 := fun hu => cl243 p43 hu
    let p56 := of_not_ne (fun hu => cl50 p54 p55 hu)
    let p57 := fun hu => cl268 p56 hu
    let p58 := of_not_ne (fun hu => cl122 p50 hu p57)
    let p59 := fun hu => cl297 hu p58
    let p60 := fun hu => cl227 hu p49
    let p61 := fun hu => cl362 hu
    let p62 := of_not_ne (fun hu => cl34 p60 p61 hu)
    let p63 := fun hu => cl232 p62 hu
    cl70 p0 p59 p63
  have cl428 : col 18 = 0 → col 33 ≠ 0 → col 25 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl299 a0 hu
    let p1 := of_not_ne (fun hu => cl102 p0 hu a2)
    let p2 := fun hu => cl333 p1 hu
    let p3 := fun hu => cl269 hu a0
    let p4 := fun hu => cl363 hu
    let p5 := of_not_ne (fun hu => cl54 p3 p4 hu)
    let p6 := fun hu => cl277 p5 hu
    cl134 a1 p2 p6
  have cl429 : col 10 = 1 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl423 hu a1)
    let p1 := fun hu => cl221 p0 hu
    let p2 := fun hu => cl364 hu
    let p3 := fun hu => cl367 hu
    let p4 := fun hu => cl365 hu
    let p5 := fun hu => cl224 p0 hu
    let p6 := fun hu => cl355 hu a1
    let p7 := of_not_ne (fun hu => cl126 p5 hu p6)
    let p8 := fun hu => cl342 hu p7
    let p9 := fun hu => cl412 hu a1
    let p10 := fun hu => cl249 a0 hu
    let p11 := of_not_ne (fun hu => cl114 p9 p10 hu)
    let p12 := fun hu => cl340 hu p11
    let p13 := of_not_ne (fun hu => cl106 hu p8 p12)
    let p14 := fun hu => cl263 hu p13
    let p15 := fun hu => cl243 a0 hu
    let p16 := of_not_ne (fun hu => cl50 p14 p15 hu)
    let p17 := of_not_ne (fun hu => cl380 p16 hu p8 p6)
    let p18 := fun hu => cl305 hu p17
    let p19 := of_not_ne (fun hu => cl427 hu a1)
    let p20 := fun hu => cl209 hu p19
    let p21 := fun hu => cl173 hu p17
    let p22 := fun hu => cl178 hu a1
    let p23 := of_not_ne (fun hu => cl10 p21 hu p22)
    let p24 := fun hu => cl171 p23 hu
    let p25 := of_not_ne (fun hu => cl26 p20 p24 hu)
    let p26 := fun hu => cl214 p25 hu
    let p27 := of_not_ne (fun hu => cl78 p18 hu p26)
    let p28 := fun hu => cl309 p27 hu
    let p29 := fun hu => cl268 p16 hu
    let p30 := of_not_ne (fun hu => cl122 hu p28 p29)
    let p31 := fun hu => cl290 hu p30
    let p32 := fun hu => cl246 a0 hu
    let p33 := of_not_ne (fun hu => cl66 p31 p32 hu)
    let p34 := fun hu => cl289 p33 hu
    let p35 := of_not_ne (fun hu => cl82 hu p4 p34)
    let p36 := fun hu => cl314 p35 hu
    let p37 := fun hu => cl252 a0 hu
    let p38 := of_not_ne (fun hu => cl130 p36 p37 hu)
    let p39 := fun hu => cl349 hu p38
    let p40 := of_not_ne (fun hu => cl110 hu p3 p39)
    let p41 := fun hu => cl350 p40 hu
    let p42 := fun hu => cl337 hu a1
    let p43 := fun hu => cl428 hu p41 p42
    let p44 := fun hu => cl218 p0 hu
    let p45 := fun hu => cl241 hu a1
    let p46 := of_not_ne (fun hu => cl38 p44 hu p45)
    let p47 := fun hu => cl237 p46 hu
    let p48 := of_not_ne (fun hu => cl74 p43 p47 hu)
    let p49 := fun hu => cl280 hu p48
    let p50 := of_not_ne (fun hu => cl58 hu p2 p49)
    let p51 := fun hu => cl185 hu p50
    let p52 := fun hu => cl180 hu p46
    let p53 := of_not_ne (fun hu => cl14 p51 p52 hu)
    let p54 := fun hu => cl184 p53 hu
    let p55 := of_not_ne (fun hu => cl46 p1 hu p54)
    let p56 := fun hu => cl258 p55 hu
    let p57 := fun hu => cl396 hu a1
    let p58 := of_not_ne (fun hu => cl138 hu p56 p57)
    let p59 := fun hu => cl323 hu p58
    let p60 := fun hu => cl425 hu p26 p14 a1
    let p61 := fun hu => cl361 hu
    let p62 := fun hu => cl255 p55 hu
    let p63 := of_not_ne (fun hu => cl86 p61 p62 hu)
    let p64 := fun hu => cl319 p63 hu
    cl90 p59 p60 p64
  have cl430 : col 11 = 1 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl258 a0 hu
    let p1 := fun hu => cl396 hu a1
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl323 hu p2
    let p4 := fun hu => cl361 hu
    let p5 := fun hu => cl255 a0 hu
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl319 p6 hu
    let p8 := of_not_ne (fun hu => cl90 p3 hu p7)
    let p9 := of_not_ne (fun hu => cl427 hu a1)
    let p10 := fun hu => cl209 hu p9
    let p11 := of_not_ne (fun hu => cl423 hu a1)
    let p12 := fun hu => cl224 p11 hu
    let p13 := fun hu => cl355 hu a1
    let p14 := of_not_ne (fun hu => cl126 p12 hu p13)
    let p15 := fun hu => cl342 hu p14
    let p16 := fun hu => cl429 hu a1
    let p17 := fun hu => cl382 hu p15 p16 p7 a1
    let p18 := of_not_ne (fun hu => cl26 p10 p17 hu)
    let p19 := fun hu => cl214 p18 hu
    let p20 := fun hu => cl360 hu
    let p21 := fun hu => cl294 hu p8
    let p22 := of_not_ne (fun hu => cl70 p20 p21 hu)
    let p23 := fun hu => cl298 p22 hu
    let p24 := fun hu => cl379 hu p23 p16
    cl425 p8 p19 p24 a1
  have cl431 : col 35 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl423 hu a0)
    let p1 := fun hu => cl218 p0 hu
    let p2 := fun hu => cl241 hu a0
    let p3 := of_not_ne (fun hu => cl38 p1 hu p2)
    let p4 := fun hu => cl237 p3 hu
    let p5 := fun hu => cl180 hu p3
    let p6 := fun hu => cl221 p0 hu
    let p7 := fun hu => cl430 hu a0
    let p8 := of_not_ne (fun hu => cl46 p6 p7 hu)
    let p9 := fun hu => cl184 hu p8
    let p10 := of_not_ne (fun hu => cl14 hu p5 p9)
    let p11 := fun hu => cl185 p10 hu
    let p12 := fun hu => cl364 hu
    let p13 := of_not_ne (fun hu => cl58 p11 p12 hu)
    let p14 := fun hu => cl280 p13 hu
    let p15 := of_not_ne (fun hu => cl74 hu p4 p14)
    let p16 := fun hu => cl337 hu a0
    let p17 := of_not_ne (fun hu => cl428 p15 hu p16)
    let p18 := fun hu => cl164 hu p17
    let p19 := of_not_ne (fun hu => cl427 hu a0)
    let p20 := fun hu => cl191 hu p19
    let p21 := fun hu => cl299 p15 hu
    let p22 := of_not_ne (fun hu => cl102 p21 hu p16)
    let p23 := fun hu => cl195 hu p22
    let p24 := of_not_ne (fun hu => cl18 p20 p23 hu)
    let p25 := fun hu => cl157 hu p24
    let p26 := of_not_ne (fun hu => cl6 p18 hu p25)
    let p27 := fun hu => cl162 p26 hu
    let p28 := fun hu => cl350 hu p17
    let p29 := fun hu => cl367 hu
    let p30 := of_not_ne (fun hu => cl110 p28 p29 hu)
    let p31 := fun hu => cl349 p30 hu
    let p32 := of_not_ne (fun hu => cl130 hu p27 p31)
    let p33 := fun hu => cl251 hu p32
    let p34 := fun hu => cl429 hu a0
    let p35 := fun hu => cl412 hu a0
    let p36 := fun hu => cl159 p26 hu
    let p37 := of_not_ne (fun hu => cl114 p35 p36 hu)
    let p38 := fun hu => cl250 hu p37
    cl42 p33 p34 p38
  have cl432 : col 10 = 0 → col 32 ≠ 2 → col 4 ≠ 1 → col 1 ≠ 0 → col 15 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl251 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a1)
    let p2 := fun hu => cl162 hu p1
    let p3 := of_not_ne (fun hu => cl6 a3 p2 hu)
    let p4 := fun hu => cl157 p3 hu
    let p5 := of_not_ne (fun hu => cl18 hu a2 p4)
    let p6 := fun hu => cl191 p5 hu
    let p7 := fun hu => cl248 a0 hu
    let p8 := fun hu => cl160 p3 hu
    let p9 := of_not_ne (fun hu => cl114 p7 hu p8)
    let p10 := fun hu => cl285 hu p9
    cl62 p6 p10 a4
  have cl433 : col 15 = 1 → col 28 ≠ 2 → col 26 ≠ 1 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl285 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a1)
    let p2 := fun hu => cl338 hu p1
    let p3 := fun hu => cl201 hu a0
    let p4 := of_not_ne (fun hu => cl22 a3 p3 hu)
    let p5 := fun hu => cl205 p4 hu
    cl106 p2 a2 p5
  have cl434 : col 25 ≠ 2 → col 18 = 0 → col 26 ≠ 1 → col 15 ≠ 2 → col 5 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl428 a1 hu a0)
    let p1 := fun hu => cl164 hu p0
    let p2 := fun hu => cl350 hu p0
    let p3 := fun hu => cl367 hu
    let p4 := of_not_ne (fun hu => cl110 p2 p3 hu)
    let p5 := fun hu => cl349 p4 hu
    let p6 := fun hu => cl299 a1 hu
    let p7 := of_not_ne (fun hu => cl102 p6 hu a0)
    let p8 := fun hu => cl195 hu p7
    let p9 := fun hu => cl432 hu p5 p8 p1 a3
    let p10 := of_not_ne (fun hu => cl42 p9 a5 hu)
    let p11 := fun hu => cl250 p10 hu
    let p12 := fun hu => cl433 hu p11 a2 a4
    let p13 := of_not_ne (fun hu => cl62 hu p12 a3)
    let p14 := fun hu => cl284 p13 hu
    let p15 := of_not_ne (fun hu => cl114 p14 hu p11)
    let p16 := fun hu => cl159 hu p15
    let p17 := fun hu => cl191 hu p13
    let p18 := of_not_ne (fun hu => cl18 p17 p8 hu)
    let p19 := fun hu => cl157 hu p18
    cl6 p1 p16 p19
  have cl435 : col 31 = 0 → col 26 ≠ 1 → col 7 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl224 hu a0
    let p1 := of_not_ne (fun hu => cl30 p0 hu a2)
    let p2 := fun hu => cl198 hu p1
    let p3 := fun hu => cl341 hu a0
    let p4 := of_not_ne (fun hu => cl106 p3 a1 hu)
    let p5 := fun hu => cl205 hu p4
    cl22 a3 p2 p5
  have cl437 : col 4 ≠ 1 → col 18 = 0 → col 26 ≠ 1 → col 15 ≠ 2 → col 5 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl434 hu a1 a2 a3 a4 a5)
    let p1 := fun hu => cl196 hu p0
    let p2 := of_not_ne (fun hu => cl18 hu a0 p1)
    let p3 := fun hu => cl155 hu p2
    let p4 := fun hu => cl191 p2 hu
    let p5 := of_not_ne (fun hu => cl62 p4 hu a3)
    let p6 := of_not_ne (fun hu => cl433 p5 hu a2 a4)
    let p7 := fun hu => cl160 hu p6
    let p8 := of_not_ne (fun hu => cl6 p3 hu p7)
    let p9 := fun hu => cl165 p8 hu
    let p10 := fun hu => cl269 hu a1
    let p11 := fun hu => cl363 hu
    let p12 := of_not_ne (fun hu => cl54 p10 p11 hu)
    let p13 := fun hu => cl277 p12 hu
    let p14 := of_not_ne (fun hu => cl134 hu p9 p13)
    let p15 := fun hu => cl350 hu p14
    let p16 := fun hu => cl367 hu
    let p17 := fun hu => cl250 hu p6
    let p18 := of_not_ne (fun hu => cl42 hu a5 p17)
    let p19 := of_not_ne (fun hu => cl432 p18 hu a0 p3 a3)
    let p20 := fun hu => cl349 hu p19
    cl110 p15 p16 p20
  have cl438 : col 2 = 0 → col 31 ≠ 0 → col 23 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl176 a0 hu
    let p1 := fun hu => cl431 hu
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl354 hu p2
    let p4 := fun hu => cl173 a0 hu
    let p5 := of_not_ne (fun hu => cl94 p4 a2 hu)
    let p6 := fun hu => cl328 p5 hu
    cl126 a1 p3 p6
  have cl439 : col 18 = 2 → col 9 ≠ 0 → col 3 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl364 hu
    let p1 := fun hu => cl280 hu a0
    let p2 := of_not_ne (fun hu => cl58 hu p0 p1)
    let p3 := fun hu => cl185 hu p2
    let p4 := fun hu => cl238 hu a0
    let p5 := of_not_ne (fun hu => cl38 a1 hu p4)
    let p6 := fun hu => cl180 hu p5
    cl14 p3 p6 a2
  have cl440 : col 28 = 2 → col 1 ≠ 0 → col 33 ≠ 2 → col 4 ≠ 1 → col 15 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl160 hu a0
    let p1 := of_not_ne (fun hu => cl6 a1 hu p0)
    let p2 := fun hu => cl165 p1 hu
    let p3 := of_not_ne (fun hu => cl134 hu p2 a2)
    let p4 := fun hu => cl350 hu p3
    let p5 := fun hu => cl367 hu
    let p6 := fun hu => cl250 hu a0
    let p7 := of_not_ne (fun hu => cl42 hu a5 p6)
    let p8 := of_not_ne (fun hu => cl432 p7 hu a3 a1 a4)
    let p9 := fun hu => cl349 hu p8
    cl110 p4 p5 p9
  have cl441 : col 26 ≠ 1 → col 15 ≠ 2 → col 2 ≠ 2 → col 23 ≠ 1 → col 7 ≠ 2 → col 3 ≠ 2 → col 5 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl435 hu a0 a4 a6
    let p1 := fun hu => cl438 hu p0 a3
    let p2 := of_not_ne (fun hu => cl10 p1 hu a2)
    let p3 := fun hu => cl168 p2 hu
    let p4 := fun hu => cl177 p2 hu
    let p5 := fun hu => cl431 hu
    let p6 := of_not_ne (fun hu => cl142 hu p4 p5)
    let p7 := fun hu => cl335 hu p6
    let p8 := fun hu => cl437 p3 hu a0 a1 a6 a7
    let p9 := fun hu => cl239 hu p6
    let p10 := fun hu => cl439 hu p9 a5
    let p11 := of_not_ne (fun hu => cl74 p8 hu p10)
    let p12 := fun hu => cl300 p11 hu
    let p13 := of_not_ne (fun hu => cl102 p7 p12 hu)
    let p14 := fun hu => cl196 hu p13
    let p15 := of_not_ne (fun hu => cl18 hu p3 p14)
    let p16 := fun hu => cl191 p15 hu
    let p17 := of_not_ne (fun hu => cl62 p16 hu a1)
    let p18 := fun hu => cl155 hu p15
    let p19 := fun hu => cl334 p13 hu
    let p20 := fun hu => cl440 hu p18 p19 p3 a1 a7
    cl433 p17 p20 a0 a6
  have cl442 : col 33 = 2 → col 18 ≠ 2 → col 25 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl136 hu a0
    let p1 := fun hu => cl334 hu a0
    let p2 := fun hu => cl428 hu p0 p1
    let p3 := of_not_ne (fun hu => cl74 p2 hu a1)
    let p4 := of_not_ne (fun hu => cl102 a2 hu p1)
    cl300 p3 p4
  have cl443 : col 11 = 2 → col 34 = 0 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl361 hu
    let p1 := fun hu => cl256 a0 hu
    let p2 := of_not_ne (fun hu => cl86 p0 hu p1)
    let p3 := fun hu => cl318 p2 hu
    let p4 := fun hu => cl323 hu a1
    let p5 := of_not_ne (fun hu => cl90 p4 p3 hu)
    let p6 := fun hu => cl304 hu p5
    let p7 := fun hu => cl409 hu p3 p6
    let p8 := of_not_ne (fun hu => cl122 hu p7 a2)
    let p9 := fun hu => cl215 hu a1
    let p10 := fun hu => cl308 hu p8
    let p11 := of_not_ne (fun hu => cl78 p10 hu p6)
    let p12 := fun hu => cl213 hu p11
    let p13 := of_not_ne (fun hu => cl26 p9 p12 hu)
    let p14 := fun hu => cl211 p13 hu
    let p15 := fun hu => cl172 hu p13
    let p16 := fun hu => cl306 p11 hu
    let p17 := fun hu => cl223 hu a0
    let p18 := fun hu => cl184 hu a0
    let p19 := fun hu => cl206 hu a1
    let p20 := of_not_ne (fun hu => cl441 hu p14 p15 p16 p17 p18 p19 a3)
    let p21 := fun hu => cl264 hu p20
    let p22 := of_not_ne (fun hu => cl413 p8 hu p21 p6)
    let p23 := fun hu => cl173 hu p22
    let p24 := of_not_ne (fun hu => cl10 p23 hu p15)
    let p25 := fun hu => cl177 p24 hu
    let p26 := fun hu => cl431 hu
    let p27 := of_not_ne (fun hu => cl142 hu p25 p26)
    let p28 := fun hu => cl335 hu p27
    let p29 := fun hu => cl379 hu a2 a3
    let p30 := of_not_ne (fun hu => cl50 p29 p21 hu)
    let p31 := fun hu => cl244 hu p30
    let p32 := of_not_ne (fun hu => cl42 hu a3 p31)
    let p33 := fun hu => cl248 p32 hu
    let p34 := fun hu => cl339 p20 hu
    let p35 := of_not_ne (fun hu => cl114 p33 p34 hu)
    let p36 := fun hu => cl239 hu p27
    let p37 := fun hu => cl439 hu p36 p18
    let p38 := fun hu => cl442 hu p37 p28
    let p39 := fun hu => cl168 p24 hu
    let p40 := of_not_ne (fun hu => cl440 p35 hu p38 p39 p14 a3)
    let p41 := fun hu => cl164 p40 hu
    let p42 := of_not_ne (fun hu => cl134 p41 hu p38)
    let p43 := fun hu => cl333 hu p42
    let p44 := fun hu => cl155 p40 hu
    let p45 := of_not_ne (fun hu => cl18 p44 p39 hu)
    let p46 := fun hu => cl196 p45 hu
    cl102 p28 p43 p46
  have cl444 : col 35 = 1 → col 2 ≠ 2 → col 34 = 0 → col 34 ≠ 2 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl177 hu a0
    let p1 := of_not_ne (fun hu => cl10 hu p0 a1)
    let p2 := fun hu => cl173 p1 hu
    let p3 := fun hu => cl323 hu a2
    let p4 := fun hu => cl361 hu
    let p5 := fun hu => cl257 hu a2
    let p6 := fun hu => cl443 hu a2 a4 a5
    let p7 := of_not_ne (fun hu => cl46 p5 hu p6)
    let p8 := fun hu => cl255 p7 hu
    let p9 := of_not_ne (fun hu => cl86 p4 p8 hu)
    let p10 := fun hu => cl319 p9 hu
    let p11 := of_not_ne (fun hu => cl90 p3 hu p10)
    let p12 := fun hu => cl303 hu p11
    let p13 := of_not_ne (fun hu => cl381 a4 hu p2 p12 a5)
    let p14 := fun hu => cl240 hu a0
    let p15 := fun hu => cl386 hu p6
    let p16 := fun hu => cl183 hu p7
    let p17 := of_not_ne (fun hu => cl14 p15 p16 hu)
    let p18 := fun hu => cl181 p17 hu
    let p19 := of_not_ne (fun hu => cl38 hu p14 p18)
    let p20 := fun hu => cl218 hu p19
    let p21 := of_not_ne (fun hu => cl411 p11 p20 hu a3)
    let p22 := fun hu => cl204 p21 hu
    let p23 := fun hu => cl222 hu p7
    let p24 := of_not_ne (fun hu => cl30 p20 p23 hu)
    let p25 := fun hu => cl226 p24 hu
    cl380 p13 p2 p22 p25
  have cl445 : col 2 = 1 → col 34 = 0 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl323 hu a1
    let p1 := fun hu => cl361 hu
    let p2 := fun hu => cl257 hu a1
    let p3 := fun hu => cl443 hu a1 a2 a3
    let p4 := of_not_ne (fun hu => cl46 p2 hu p3)
    let p5 := fun hu => cl255 p4 hu
    let p6 := of_not_ne (fun hu => cl86 p1 p5 hu)
    let p7 := fun hu => cl319 p6 hu
    let p8 := of_not_ne (fun hu => cl90 p0 hu p7)
    let p9 := fun hu => cl303 hu p8
    let p10 := fun hu => cl215 hu a1
    let p11 := fun hu => cl171 a0 hu
    let p12 := of_not_ne (fun hu => cl26 p10 p11 hu)
    let p13 := fun hu => cl214 p12 hu
    let p14 := of_not_ne (fun hu => cl78 hu p9 p13)
    let p15 := fun hu => cl305 p14 hu
    let p16 := of_not_ne (fun hu => cl381 a2 hu p15 p9 a3)
    let p17 := fun hu => cl174 a0 hu
    let p18 := of_not_ne (fun hu => cl94 p15 p17 hu)
    cl262 p16 p18
  have cl446 : col 2 ≠ 2 → col 34 = 0 → col 34 ≠ 2 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl445 hu a1 a3 a4
    let p1 := of_not_ne (fun hu => cl10 hu p0 a0)
    let p2 := fun hu => cl444 hu a0 a1 a2 a3 a4
    let p3 := fun hu => cl431 hu
    let p4 := of_not_ne (fun hu => cl142 hu p2 p3)
    cl176 p1 p4
  have cl447 : col 35 = 0 → col 25 ≠ 1 → col 18 ≠ 0 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl239 hu a0
    let p1 := of_not_ne (fun hu => cl38 p0 hu a3)
    let p2 := fun hu => cl237 p1 hu
    let p3 := fun hu => cl335 hu a0
    let p4 := of_not_ne (fun hu => cl102 p3 a1 hu)
    let p5 := fun hu => cl301 hu p4
    cl74 a2 p2 p5
  have cl448 : col 28 = 2 → col 15 ≠ 1 → col 4 ≠ 2 → col 22 = 1 → col 18 ≠ 0 → col 9 ≠ 2 → col 7 ≠ 1 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl286 hu a0
    let p1 := of_not_ne (fun hu => cl62 hu a1 p0)
    let p2 := fun hu => cl191 hu p1
    let p3 := of_not_ne (fun hu => cl18 p2 hu a2)
    let p4 := fun hu => cl195 p3 hu
    let p5 := fun hu => cl447 hu p4 a4 a5
    let p6 := fun hu => cl431 hu
    let p7 := of_not_ne (fun hu => cl142 p5 hu p6)
    let p8 := fun hu => cl240 hu p7
    let p9 := of_not_ne (fun hu => cl38 hu p8 a5)
    let p10 := fun hu => cl218 hu p9
    let p11 := of_not_ne (fun hu => cl411 a3 p10 hu a7)
    let p12 := fun hu => cl204 p11 hu
    let p13 := fun hu => cl340 hu a0
    let p14 := of_not_ne (fun hu => cl106 hu p12 p13)
    let p15 := fun hu => cl354 hu p7
    let p16 := of_not_ne (fun hu => cl30 p10 a6 hu)
    let p17 := fun hu => cl226 p16 hu
    let p18 := of_not_ne (fun hu => cl126 hu p15 p17)
    cl341 p14 p18
  have cl449 : col 35 = 1 → col 34 = 0 → col 34 ≠ 2 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl354 hu a0
    let p1 := fun hu => cl240 hu a0
    let p2 := fun hu => cl443 hu a1 a3 a4
    let p3 := fun hu => cl386 hu p2
    let p4 := fun hu => cl257 hu a1
    let p5 := of_not_ne (fun hu => cl46 p4 hu p2)
    let p6 := fun hu => cl183 hu p5
    let p7 := of_not_ne (fun hu => cl14 p3 p6 hu)
    let p8 := fun hu => cl181 p7 hu
    let p9 := of_not_ne (fun hu => cl38 hu p1 p8)
    let p10 := fun hu => cl218 hu p9
    let p11 := fun hu => cl222 hu p5
    let p12 := of_not_ne (fun hu => cl30 p10 p11 hu)
    let p13 := fun hu => cl226 p12 hu
    let p14 := of_not_ne (fun hu => cl126 hu p0 p13)
    let p15 := fun hu => cl326 hu p14
    let p16 := fun hu => cl323 hu a1
    let p17 := fun hu => cl361 hu
    let p18 := fun hu => cl255 p5 hu
    let p19 := of_not_ne (fun hu => cl86 p17 p18 hu)
    let p20 := fun hu => cl319 p19 hu
    let p21 := of_not_ne (fun hu => cl90 p16 hu p20)
    let p22 := of_not_ne (fun hu => cl411 p21 p10 hu a2)
    let p23 := fun hu => cl204 p22 hu
    let p24 := fun hu => cl380 hu p15 p23 p13
    let p25 := fun hu => cl215 hu a1
    let p26 := of_not_ne (fun hu => cl446 hu a1 a2 a3 a4)
    let p27 := fun hu => cl172 p26 hu
    let p28 := of_not_ne (fun hu => cl26 p25 hu p27)
    let p29 := fun hu => cl213 p28 hu
    cl381 a3 p24 p15 p29 a4
  have cl450 : col 34 = 0 → col 34 ≠ 2 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl449 hu a0 a1 a2 a3
    let p1 := fun hu => cl431 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl443 hu a0 a2 a3
    let p4 := fun hu => cl386 hu p3
    let p5 := fun hu => cl257 hu a0
    let p6 := of_not_ne (fun hu => cl46 p5 hu p3)
    let p7 := fun hu => cl183 hu p6
    let p8 := of_not_ne (fun hu => cl14 p4 p7 hu)
    let p9 := fun hu => cl181 p8 hu
    let p10 := fun hu => cl389 hu p4 p9
    let p11 := of_not_ne (fun hu => cl447 p2 hu p10 p9)
    let p12 := of_not_ne (fun hu => cl387 p11 p10 hu)
    let p13 := fun hu => cl195 hu p11
    let p14 := of_not_ne (fun hu => cl446 hu a0 a1 a2 a3)
    let p15 := fun hu => cl169 p14 hu
    let p16 := of_not_ne (fun hu => cl18 hu p13 p15)
    let p17 := fun hu => cl155 hu p16
    let p18 := of_not_ne (fun hu => cl403 p12 hu p17)
    let p19 := fun hu => cl253 hu p18
    let p20 := of_not_ne (fun hu => cl42 hu a3 p19)
    let p21 := fun hu => cl166 hu p12
    let p22 := of_not_ne (fun hu => cl6 p17 hu p21)
    let p23 := fun hu => cl159 p22 hu
    let p24 := fun hu => cl215 hu a0
    let p25 := fun hu => cl172 p14 hu
    let p26 := of_not_ne (fun hu => cl26 p24 hu p25)
    let p27 := fun hu => cl210 p26 hu
    let p28 := fun hu => cl323 hu a0
    let p29 := fun hu => cl361 hu
    let p30 := fun hu => cl255 p6 hu
    let p31 := of_not_ne (fun hu => cl86 p29 p30 hu)
    let p32 := fun hu => cl319 p31 hu
    let p33 := of_not_ne (fun hu => cl90 p28 hu p32)
    let p34 := fun hu => cl222 hu p6
    let p35 := fun hu => cl448 hu p27 p15 p33 p10 p9 p34 a1
    let p36 := of_not_ne (fun hu => cl114 hu p23 p35)
    cl248 p20 p36
  have cl451 : col 1 ≠ 0 → col 28 ≠ 2 → col 33 = 2 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl403 a2 hu a0)
    let p1 := fun hu => cl253 hu p0
    let p2 := of_not_ne (fun hu => cl42 hu a3 p1)
    let p3 := fun hu => cl166 hu a2
    let p4 := of_not_ne (fun hu => cl6 a0 hu p3)
    let p5 := fun hu => cl159 p4 hu
    let p6 := of_not_ne (fun hu => cl114 hu p5 a1)
    cl248 p2 p6
  have cl452 : col 3 = 2 → col 4 ≠ 1 → col 9 ≠ 2 → col 35 = 0 → col 34 = 1 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl207 hu a4
    let p1 := fun hu => cl258 hu a4
    let p2 := fun hu => cl184 a0 hu
    let p3 := of_not_ne (fun hu => cl46 hu p1 p2)
    let p4 := fun hu => cl221 hu p3
    let p5 := fun hu => cl239 hu a3
    let p6 := of_not_ne (fun hu => cl38 p5 hu a2)
    let p7 := fun hu => cl219 hu p6
    let p8 := of_not_ne (fun hu => cl30 p4 p7 hu)
    let p9 := fun hu => cl199 hu p8
    let p10 := of_not_ne (fun hu => cl22 hu p0 p9)
    let p11 := fun hu => cl200 p10 hu
    let p12 := fun hu => cl353 hu a3
    let p13 := fun hu => cl226 p8 hu
    let p14 := of_not_ne (fun hu => cl126 p12 hu p13)
    let p15 := fun hu => cl342 hu p14
    let p16 := fun hu => cl368 hu p11 p15 p9
    let p17 := fun hu => cl16 hu a0
    let p18 := fun hu => cl389 hu p17 a2
    let p19 := of_not_ne (fun hu => cl447 a3 hu p18 a2)
    let p20 := of_not_ne (fun hu => cl387 p19 p18 hu)
    let p21 := of_not_ne (fun hu => cl451 hu p16 p20 a5)
    let p22 := fun hu => cl158 p21 hu
    let p23 := of_not_ne (fun hu => cl114 p22 hu p16)
    let p24 := fun hu => cl285 hu p23
    let p25 := fun hu => cl155 p21 hu
    let p26 := of_not_ne (fun hu => cl18 p25 a1 hu)
    let p27 := fun hu => cl193 p26 hu
    cl62 p11 p24 p27
  have cl453 : col 4 ≠ 1 → col 9 ≠ 2 → col 35 = 0 → col 34 = 1 → col 12 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl239 hu a2
    let p1 := of_not_ne (fun hu => cl38 p0 hu a1)
    let p2 := fun hu => cl237 p1 hu
    let p3 := fun hu => cl452 hu a0 a1 a2 a3 a5
    let p4 := fun hu => cl439 hu p0 p3
    let p5 := of_not_ne (fun hu => cl74 hu p2 p4)
    let p6 := of_not_ne (fun hu => cl401 p5 hu a1)
    let p7 := fun hu => cl197 hu p6
    let p8 := fun hu => cl207 hu a3
    let p9 := of_not_ne (fun hu => cl22 p7 p8 hu)
    let p10 := fun hu => cl202 p9 hu
    let p11 := of_not_ne (fun hu => cl437 a0 p5 hu p10 p7 a5)
    let p12 := fun hu => cl264 hu p11
    let p13 := of_not_ne (fun hu => cl50 a4 p12 hu)
    let p14 := fun hu => cl244 hu p13
    let p15 := of_not_ne (fun hu => cl42 hu a5 p14)
    let p16 := fun hu => cl248 p15 hu
    let p17 := fun hu => cl339 p11 hu
    let p18 := of_not_ne (fun hu => cl114 p16 p17 hu)
    let p19 := fun hu => cl335 hu a2
    let p20 := fun hu => cl442 hu p4 p19
    let p21 := of_not_ne (fun hu => cl440 p18 hu p20 a0 p10 a5)
    let p22 := fun hu => cl155 p21 hu
    let p23 := of_not_ne (fun hu => cl18 p22 a0 hu)
    let p24 := fun hu => cl164 p21 hu
    let p25 := of_not_ne (fun hu => cl428 p5 p24 hu)
    cl196 p23 p25
  have cl454 : col 9 ≠ 2 → col 35 = 0 → col 34 = 1 → col 12 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl453 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => cl195 p0 hu
    let p2 := of_not_ne (fun hu => cl447 a1 p1 hu a0)
    let p3 := of_not_ne (fun hu => cl401 p2 hu a0)
    let p4 := fun hu => cl197 hu p3
    let p5 := fun hu => cl207 hu a2
    let p6 := of_not_ne (fun hu => cl22 p4 p5 hu)
    let p7 := fun hu => cl216 hu a2
    let p8 := fun hu => cl176 hu a1
    let p9 := fun hu => cl168 hu p0
    let p10 := of_not_ne (fun hu => cl10 p8 p9 hu)
    let p11 := fun hu => cl172 p10 hu
    let p12 := of_not_ne (fun hu => cl26 hu p7 p11)
    let p13 := fun hu => cl209 p12 hu
    let p14 := fun hu => cl192 p0 hu
    let p15 := of_not_ne (fun hu => cl62 p13 p14 hu)
    cl202 p6 p15
  have cl455 : col 4 = 1 → col 15 ≠ 2 → col 2 ≠ 0 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl192 a0 hu
    let p1 := of_not_ne (fun hu => cl62 hu p0 a1)
    let p2 := fun hu => cl209 hu p1
    let p3 := fun hu => cl168 hu a0
    let p4 := of_not_ne (fun hu => cl10 a2 p3 hu)
    let p5 := fun hu => cl172 p4 hu
    cl26 p2 a3 p5
  have cl456 : col 5 = 2 → col 18 = 0 → col 33 ≠ 2 → col 2 ≠ 0 → col 6 ≠ 1 → col 12 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl202 a0 hu
    let p1 := fun hu => cl455 hu p0 a3 a4
    let p2 := fun hu => cl24 hu a0
    let p3 := of_not_ne (fun hu => cl437 p1 a1 hu p0 p2 a6)
    let p4 := fun hu => cl264 hu p3
    let p5 := of_not_ne (fun hu => cl50 a5 p4 hu)
    let p6 := fun hu => cl244 hu p5
    let p7 := of_not_ne (fun hu => cl42 hu a6 p6)
    let p8 := fun hu => cl248 p7 hu
    let p9 := fun hu => cl339 p3 hu
    let p10 := of_not_ne (fun hu => cl114 p8 p9 hu)
    let p11 := of_not_ne (fun hu => cl440 p10 hu a2 p1 p0 a6)
    let p12 := fun hu => cl155 p11 hu
    let p13 := of_not_ne (fun hu => cl18 p12 p1 hu)
    let p14 := fun hu => cl164 p11 hu
    let p15 := of_not_ne (fun hu => cl428 a1 p14 hu)
    cl196 p13 p15
  have cl457 : col 18 = 0 → col 35 = 0 → col 34 = 1 → col 12 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl207 hu a2
    let p1 := fun hu => cl76 a0 hu
    let p2 := fun hu => cl299 a0 hu
    let p3 := fun hu => cl442 hu p1 p2
    let p4 := fun hu => cl176 hu a1
    let p5 := fun hu => cl216 hu a2
    let p6 := fun hu => cl456 hu a0 p3 p4 p5 a3 a4
    let p7 := of_not_ne (fun hu => cl22 hu p0 p6)
    let p8 := fun hu => cl203 p7 hu
    let p9 := fun hu => cl353 hu a1
    let p10 := fun hu => cl197 p7 hu
    let p11 := of_not_ne (fun hu => cl454 hu a1 a2 a3 a4)
    let p12 := fun hu => cl220 hu p11
    let p13 := of_not_ne (fun hu => cl30 p10 hu p12)
    let p14 := fun hu => cl225 p13 hu
    let p15 := of_not_ne (fun hu => cl126 p9 p14 hu)
    let p16 := fun hu => cl343 hu p15
    let p17 := of_not_ne (fun hu => cl106 p8 hu p16)
    let p18 := fun hu => cl264 hu p17
    let p19 := of_not_ne (fun hu => cl50 a3 p18 hu)
    let p20 := fun hu => cl244 hu p19
    let p21 := of_not_ne (fun hu => cl42 hu a4 p20)
    let p22 := fun hu => cl248 p21 hu
    let p23 := fun hu => cl339 p17 hu
    let p24 := of_not_ne (fun hu => cl114 p22 p23 hu)
    let p25 := fun hu => cl286 hu p24
    let p26 := fun hu => cl455 hu p25 p4 p5
    let p27 := of_not_ne (fun hu => cl440 p24 hu p3 p26 p25 a4)
    let p28 := fun hu => cl155 p27 hu
    let p29 := of_not_ne (fun hu => cl18 p28 p26 hu)
    let p30 := fun hu => cl164 p27 hu
    let p31 := of_not_ne (fun hu => cl428 a0 p30 hu)
    cl196 p29 p31
  have cl458 : col 28 = 2 → col 4 ≠ 2 → col 33 ≠ 2 → col 2 ≠ 0 → col 6 ≠ 1 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl286 hu a0
    let p1 := fun hu => cl455 hu p0 a3 a4
    let p2 := of_not_ne (fun hu => cl18 hu p1 a1)
    let p3 := fun hu => cl155 hu p2
    cl440 a0 p3 a2 p1 p0 a5
  have cl459 : col 15 = 1 → col 28 ≠ 2 → col 7 ≠ 2 → col 31 ≠ 0 → col 12 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl285 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a1)
    let p2 := fun hu => cl248 hu p1
    let p3 := of_not_ne (fun hu => cl42 p2 a5 hu)
    let p4 := fun hu => cl244 p3 hu
    let p5 := of_not_ne (fun hu => cl50 a4 hu p4)
    let p6 := fun hu => cl264 p5 hu
    let p7 := of_not_ne (fun hu => cl433 a0 a1 p6 hu)
    let p8 := fun hu => cl197 p7 hu
    let p9 := of_not_ne (fun hu => cl30 p8 hu a2)
    let p10 := fun hu => cl338 hu p1
    let p11 := of_not_ne (fun hu => cl106 p10 p6 hu)
    let p12 := fun hu => cl343 p11 hu
    let p13 := of_not_ne (fun hu => cl126 a3 hu p12)
    cl225 p9 p13
  have cl460 : col 26 = 1 → col 28 ≠ 2 → col 12 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl339 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a1)
    let p2 := fun hu => cl248 hu p1
    let p3 := fun hu => cl264 hu a0
    let p4 := of_not_ne (fun hu => cl50 a2 p3 hu)
    let p5 := fun hu => cl244 hu p4
    cl42 p2 a3 p5
  have cl461 : col 26 ≠ 0 → col 26 ≠ 1 → col 7 ≠ 2 → col 31 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl106 a0 a1 hu)
    let p1 := fun hu => cl343 p0 hu
    let p2 := fun hu => cl398 hu a4 a0 p1
    let p3 := of_not_ne (fun hu => cl30 p2 hu a2)
    let p4 := of_not_ne (fun hu => cl126 a3 hu p1)
    cl225 p3 p4
  have cl462 : col 35 = 0 → col 34 = 1 → col 12 ≠ 0 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl335 hu a0
    let p1 := fun hu => cl457 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => cl454 hu a0 a1 a2 a3)
    let p3 := fun hu => cl238 p2 hu
    let p4 := of_not_ne (fun hu => cl74 p1 hu p3)
    let p5 := fun hu => cl300 p4 hu
    let p6 := of_not_ne (fun hu => cl102 p0 p5 hu)
    let p7 := fun hu => cl196 hu p6
    let p8 := fun hu => cl442 hu p3 p0
    let p9 := fun hu => cl176 hu a0
    let p10 := fun hu => cl216 hu a1
    let p11 := fun hu => cl458 hu p7 p8 p9 p10 a3
    let p12 := fun hu => cl460 hu p11 a2 a3
    let p13 := fun hu => cl220 hu p2
    let p14 := fun hu => cl353 hu a0
    let p15 := fun hu => cl207 hu a1
    let p16 := of_not_ne (fun hu => cl461 hu p12 p13 p14 p15)
    let p17 := fun hu => cl203 hu p16
    let p18 := of_not_ne (fun hu => cl22 p17 p15 hu)
    let p19 := fun hu => cl202 p18 hu
    let p20 := fun hu => cl455 hu p19 p9 p10
    let p21 := of_not_ne (fun hu => cl18 hu p20 p7)
    let p22 := fun hu => cl459 hu p11 p13 p14 a2 a3
    let p23 := of_not_ne (fun hu => cl62 hu p22 p19)
    cl191 p21 p23
  have cl463 : col 26 = 0 → col 26 ≠ 1 → col 28 ≠ 2 → col 2 ≠ 1 → col 22 ≠ 1 → col 6 ≠ 1 → col 5 ≠ 1 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl203 hu a0
    let p1 := fun hu => cl433 hu a2 a1 p0
    let p2 := of_not_ne (fun hu => cl22 p0 a6 hu)
    let p3 := fun hu => cl202 p2 hu
    let p4 := of_not_ne (fun hu => cl62 hu p1 p3)
    let p5 := fun hu => cl209 hu p4
    let p6 := of_not_ne (fun hu => cl26 p5 a5 hu)
    let p7 := fun hu => cl214 p6 hu
    let p8 := fun hu => cl409 hu a4 p7
    let p9 := of_not_ne (fun hu => cl122 hu p8 a7)
    let p10 := fun hu => cl172 hu p6
    let p11 := of_not_ne (fun hu => cl10 hu a3 p10)
    let p12 := fun hu => cl173 p11 hu
    let p13 := of_not_ne (fun hu => cl413 p9 p12 hu p7)
    let p14 := fun hu => cl341 a0 hu
    let p15 := of_not_ne (fun hu => cl438 p11 p14 hu)
    cl261 p13 p15
  have cl464 : col 28 ≠ 2 → col 34 = 1 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl379 hu a2 a3
    let p1 := fun hu => cl462 hu a1 p0 a3
    let p2 := fun hu => cl431 hu
    let p3 := of_not_ne (fun hu => cl142 p1 hu p2)
    let p4 := fun hu => cl336 hu p3
    let p5 := fun hu => cl177 hu p3
    let p6 := fun hu => cl354 hu p3
    let p7 := fun hu => cl460 hu a0 p0 a3
    let p8 := fun hu => cl324 hu a1
    let p9 := fun hu => cl216 hu a1
    let p10 := fun hu => cl207 hu a1
    let p11 := fun hu => cl463 hu p7 a0 p5 p8 p9 p10 a2
    let p12 := of_not_ne (fun hu => cl106 p11 p7 hu)
    let p13 := fun hu => cl343 p12 hu
    let p14 := of_not_ne (fun hu => cl126 hu p6 p13)
    let p15 := fun hu => cl326 hu p14
    let p16 := fun hu => cl265 hu p12
    let p17 := of_not_ne (fun hu => cl50 p0 hu p16)
    let p18 := fun hu => cl261 p17 hu
    let p19 := of_not_ne (fun hu => cl94 p15 p18 hu)
    let p20 := fun hu => cl175 hu p19
    let p21 := of_not_ne (fun hu => cl10 hu p5 p20)
    let p22 := fun hu => cl167 p21 hu
    let p23 := fun hu => cl205 hu p12
    let p24 := of_not_ne (fun hu => cl22 hu p10 p23)
    let p25 := fun hu => cl200 p24 hu
    let p26 := fun hu => cl170 p21 hu
    let p27 := of_not_ne (fun hu => cl26 p26 p9 hu)
    let p28 := fun hu => cl211 p27 hu
    let p29 := of_not_ne (fun hu => cl62 p25 hu p28)
    let p30 := fun hu => cl192 hu p29
    let p31 := of_not_ne (fun hu => cl18 p22 p30 hu)
    let p32 := fun hu => cl196 p31 hu
    let p33 := of_not_ne (fun hu => cl102 hu p4 p32)
    let p34 := fun hu => cl285 p29 hu
    let p35 := of_not_ne (fun hu => cl114 hu p34 a0)
    let p36 := fun hu => cl158 hu p35
    let p37 := fun hu => cl451 p36 a0 hu a3
    cl388 p33 p30 p36 p37
  have cl465 : col 2 = 0 → col 31 ≠ 0 → col 34 = 1 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl173 a0 hu
    let p1 := of_not_ne (fun hu => cl438 a0 a1 hu)
    let p2 := fun hu => cl261 hu p1
    let p3 := fun hu => cl170 a0 hu
    let p4 := fun hu => cl216 hu a2
    let p5 := of_not_ne (fun hu => cl26 p3 p4 hu)
    let p6 := fun hu => cl214 p5 hu
    let p7 := fun hu => cl413 hu p0 p2 p6
    let p8 := fun hu => cl324 hu a2
    let p9 := fun hu => cl409 hu p8 p6
    cl122 p7 p9 a3
  have cl466 : col 2 ≠ 0 → col 28 = 2 → col 25 ≠ 1 → col 2 ≠ 1 → col 6 ≠ 1 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl286 hu a1
    let p1 := fun hu => cl455 hu p0 a0 a4
    let p2 := of_not_ne (fun hu => cl10 a0 a3 hu)
    let p3 := fun hu => cl169 p2 hu
    let p4 := of_not_ne (fun hu => cl18 hu p1 p3)
    let p5 := fun hu => cl194 p4 hu
    let p6 := of_not_ne (fun hu => cl458 a1 p3 hu a0 a4 a5)
    let p7 := fun hu => cl334 hu p6
    cl102 p5 a2 p7
  have cl467 : col 34 = 1 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl324 hu a0
    let p1 := of_not_ne (fun hu => cl464 hu a0 a1 a2)
    let p2 := fun hu => cl379 hu a1 a2
    let p3 := fun hu => cl462 hu a0 p2 a2
    let p4 := fun hu => cl431 hu
    let p5 := of_not_ne (fun hu => cl142 p3 hu p4)
    let p6 := fun hu => cl336 hu p5
    let p7 := fun hu => cl177 hu p5
    let p8 := fun hu => cl216 hu a0
    let p9 := of_not_ne (fun hu => cl466 hu p1 p6 p7 p8 a2)
    let p10 := fun hu => cl170 p9 hu
    let p11 := of_not_ne (fun hu => cl26 p10 p8 hu)
    let p12 := fun hu => cl214 p11 hu
    let p13 := fun hu => cl409 hu p0 p12
    let p14 := of_not_ne (fun hu => cl122 hu p13 a1)
    let p15 := fun hu => cl173 p9 hu
    let p16 := of_not_ne (fun hu => cl465 p9 hu a0 a1)
    let p17 := fun hu => cl341 hu p16
    let p18 := fun hu => cl340 hu p1
    let p19 := of_not_ne (fun hu => cl106 p17 hu p18)
    let p20 := fun hu => cl264 hu p19
    cl413 p14 p15 p20 p12
  have cl468 : col 34 ≠ 2 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl450 hu a0 a1 a2
    let p1 := fun hu => cl467 hu a1 a2
    cl138 p0 p1 a0
  have cl469 : col 6 ≠ 1 → col 31 = 0 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl341 hu a1
    let p1 := of_not_ne (fun hu => cl468 hu a2 a3)
    let p2 := fun hu => cl217 hu p1
    let p3 := of_not_ne (fun hu => cl26 hu a0 p2)
    let p4 := fun hu => cl170 hu p3
    let p5 := fun hu => cl353 a1 hu
    let p6 := fun hu => cl224 hu a1
    let p7 := fun hu => cl423 p6 hu
    let p8 := of_not_ne (fun hu => cl142 p5 hu p7)
    let p9 := fun hu => cl336 hu p8
    let p10 := fun hu => cl177 hu p8
    let p11 := fun hu => cl466 p4 hu p9 p10 a0 a3
    let p12 := fun hu => cl379 hu a2 a3
    let p13 := fun hu => cl460 hu p11 p12 a3
    let p14 := of_not_ne (fun hu => cl106 p0 p13 hu)
    let p15 := fun hu => cl265 hu p14
    let p16 := fun hu => cl326 hu a1
    let p17 := of_not_ne (fun hu => cl10 p4 p10 hu)
    let p18 := fun hu => cl175 p17 hu
    let p19 := of_not_ne (fun hu => cl94 p16 hu p18)
    let p20 := fun hu => cl306 hu p19
    cl381 a2 p15 p16 p20 a3
  have cl470 : col 31 = 0 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl326 hu a0
    let p1 := of_not_ne (fun hu => cl469 hu a0 a1 a2)
    let p2 := fun hu => cl213 p1 hu
    let p3 := of_not_ne (fun hu => cl381 a1 hu p0 p2 a2)
    let p4 := fun hu => cl128 a0 hu
    let p5 := of_not_ne (fun hu => cl380 p3 p0 hu p4)
    let p6 := fun hu => cl204 hu p5
    let p7 := of_not_ne (fun hu => cl468 hu a1 a2)
    let p8 := fun hu => cl208 hu p7
    let p9 := of_not_ne (fun hu => cl22 hu p6 p8)
    let p10 := fun hu => cl210 p1 hu
    let p11 := fun hu => cl379 hu a1 a2
    let p12 := of_not_ne (fun hu => cl460 p5 hu p11 a2)
    let p13 := fun hu => cl286 hu p12
    let p14 := of_not_ne (fun hu => cl62 hu p10 p13)
    cl200 p9 p14
  have cl471 : col 7 = 0 → col 4 ≠ 0 → col 2 ≠ 1 → col 11 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl218 a0 hu
    let p1 := fun hu => cl386 hu a3
    let p2 := fun hu => cl221 a0 hu
    let p3 := of_not_ne (fun hu => cl46 p2 hu a3)
    let p4 := fun hu => cl183 hu p3
    let p5 := of_not_ne (fun hu => cl14 p1 p4 hu)
    let p6 := fun hu => cl181 p5 hu
    let p7 := of_not_ne (fun hu => cl38 p0 hu p6)
    let p8 := fun hu => cl240 p7 hu
    let p9 := fun hu => cl431 hu
    let p10 := of_not_ne (fun hu => cl142 hu p8 p9)
    let p11 := fun hu => cl389 hu p1 p6
    let p12 := of_not_ne (fun hu => cl447 p10 hu p11 p6)
    let p13 := fun hu => cl195 hu p12
    let p14 := fun hu => cl176 hu p10
    let p15 := of_not_ne (fun hu => cl10 p14 a2 hu)
    let p16 := fun hu => cl169 p15 hu
    cl18 a1 p13 p16
  have cl472 : col 15 = 0 → col 2 ≠ 1 → col 31 ≠ 0 → col 11 ≠ 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl191 hu a0
    let p1 := fun hu => cl471 hu p0 a1 a3
    let p2 := fun hu => cl200 hu a0
    let p3 := of_not_ne (fun hu => cl22 p2 hu a4)
    let p4 := fun hu => cl198 p3 hu
    let p5 := of_not_ne (fun hu => cl30 p1 p4 hu)
    let p6 := fun hu => cl226 p5 hu
    let p7 := of_not_ne (fun hu => cl126 a2 hu p6)
    let p8 := fun hu => cl327 hu p7
    let p9 := fun hu => cl438 hu a2 p8
    let p10 := of_not_ne (fun hu => cl10 p9 a1 hu)
    let p11 := fun hu => cl169 p10 hu
    let p12 := of_not_ne (fun hu => cl18 p0 hu p11)
    let p13 := fun hu => cl354 p7 hu
    let p14 := fun hu => cl431 hu
    let p15 := of_not_ne (fun hu => cl142 hu p13 p14)
    let p16 := fun hu => cl386 hu a3
    let p17 := fun hu => cl220 p5 hu
    let p18 := fun hu => cl389 hu p16 p17
    let p19 := of_not_ne (fun hu => cl447 p15 hu p18 p17)
    cl195 p12 p19
  have cl473 : col 9 = 2 → col 26 ≠ 1 → col 31 ≠ 0 → col 11 ≠ 2 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl386 hu a3
    let p1 := fun hu => cl181 hu a0
    let p2 := of_not_ne (fun hu => cl14 p0 hu p1)
    let p3 := fun hu => cl183 p2 hu
    let p4 := of_not_ne (fun hu => cl46 hu p3 a3)
    let p5 := fun hu => cl221 hu p4
    let p6 := fun hu => cl220 hu a0
    let p7 := of_not_ne (fun hu => cl30 p5 hu p6)
    let p8 := fun hu => cl198 hu p7
    let p9 := of_not_ne (fun hu => cl22 hu p8 a4)
    let p10 := of_not_ne (fun hu => cl461 hu a1 p6 a2 p8)
    cl203 p9 p10
  have cl474 : col 5 ≠ 1 → col 7 ≠ 2 → col 26 ≠ 1 → col 31 ≠ 0 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl22 hu a0 a4)
    let p1 := fun hu => cl203 p0 hu
    cl461 p1 a2 a1 a3 a0
  have cl475 : col 7 = 0 → col 9 ≠ 2 → col 28 ≠ 2 → col 2 ≠ 1 → col 11 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl471 a0 hu a3 a4)
    let p1 := fun hu => cl155 hu p0
    let p2 := fun hu => cl451 p1 a2 hu a5
    let p3 := fun hu => cl386 hu a4
    let p4 := fun hu => cl389 hu p3 a1
    let p5 := fun hu => cl19 p0 hu
    let p6 := fun hu => cl218 a0 hu
    let p7 := of_not_ne (fun hu => cl38 p6 hu a1)
    let p8 := fun hu => cl237 p7 hu
    let p9 := of_not_ne (fun hu => cl74 p4 p8 hu)
    let p10 := fun hu => cl301 p9 hu
    cl410 p2 p4 p5 p1 p10
  have cl476 : col 7 ≠ 2 → col 7 ≠ 0 → col 26 ≠ 1 → col 31 ≠ 0 → col 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl30 a1 hu a0)
    let p1 := fun hu => cl198 hu p0
    cl474 p1 a0 a2 a3 a4
  have cl477 : col 6 = 1 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl171 hu a0
    let p1 := fun hu => cl470 hu a1 a2
    let p2 := of_not_ne (fun hu => cl468 hu a1 a2)
    let p3 := fun hu => cl259 hu p2
    let p4 := fun hu => cl208 hu p2
    let p5 := fun hu => cl472 hu p0 p1 p3 p4
    let p6 := fun hu => cl210 a0 hu
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl286 p7 hu
    let p9 := fun hu => cl379 hu a1 a2
    let p10 := fun hu => cl460 hu p8 p9 a2
    let p11 := fun hu => cl473 hu p10 p1 p3 p4
    let p12 := fun hu => cl475 hu p11 p8 p0 p3 a2
    let p13 := of_not_ne (fun hu => cl476 hu p12 p10 p1 p4)
    let p14 := fun hu => cl226 p13 hu
    let p15 := of_not_ne (fun hu => cl126 p1 hu p14)
    let p16 := fun hu => cl354 p15 hu
    let p17 := fun hu => cl431 hu
    let p18 := of_not_ne (fun hu => cl142 hu p16 p17)
    let p19 := fun hu => cl386 hu p3
    let p20 := fun hu => cl389 hu p19 p11
    let p21 := of_not_ne (fun hu => cl447 p18 hu p20 p11)
    let p22 := of_not_ne (fun hu => cl387 p21 p20 hu)
    let p23 := of_not_ne (fun hu => cl451 hu p8 p22 a2)
    let p24 := fun hu => cl195 hu p21
    let p25 := fun hu => cl193 hu p7
    let p26 := of_not_ne (fun hu => cl18 hu p24 p25)
    cl155 p23 p26
  have cl478 : col 7 = 2 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl477 hu a1 a2
    let p1 := of_not_ne (fun hu => cl468 hu a1 a2)
    let p2 := fun hu => cl217 hu p1
    let p3 := of_not_ne (fun hu => cl26 hu p0 p2)
    let p4 := fun hu => cl209 p3 hu
    let p5 := fun hu => cl470 hu a1 a2
    let p6 := fun hu => cl226 a0 hu
    let p7 := of_not_ne (fun hu => cl126 p5 hu p6)
    let p8 := fun hu => cl342 hu p7
    let p9 := fun hu => cl199 hu a0
    let p10 := fun hu => cl368 hu p4 p8 p9
    let p11 := fun hu => cl354 p7 hu
    let p12 := fun hu => cl32 hu a0
    let p13 := fun hu => cl423 p12 hu
    let p14 := of_not_ne (fun hu => cl142 hu p11 p13)
    let p15 := fun hu => cl223 a0 hu
    let p16 := fun hu => cl386 hu p15
    let p17 := fun hu => cl220 a0 hu
    let p18 := fun hu => cl389 hu p16 p17
    let p19 := of_not_ne (fun hu => cl447 p14 hu p18 p17)
    let p20 := of_not_ne (fun hu => cl387 p19 p18 hu)
    let p21 := of_not_ne (fun hu => cl451 hu p10 p20 a2)
    let p22 := fun hu => cl158 p21 hu
    let p23 := of_not_ne (fun hu => cl114 p22 hu p10)
    let p24 := fun hu => cl285 hu p23
    let p25 := fun hu => cl155 p21 hu
    let p26 := fun hu => cl195 hu p19
    let p27 := of_not_ne (fun hu => cl18 p25 p26 hu)
    let p28 := fun hu => cl193 p27 hu
    cl62 p4 p24 p28
  have cl479 : col 28 ≠ 2 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl478 hu a1 a2
    let p1 := fun hu => cl379 hu a1 a2
    let p2 := fun hu => cl460 hu a0 p1 a2
    let p3 := fun hu => cl470 hu a1 a2
    let p4 := of_not_ne (fun hu => cl468 hu a1 a2)
    let p5 := fun hu => cl208 hu p4
    let p6 := of_not_ne (fun hu => cl476 p0 hu p2 p3 p5)
    let p7 := fun hu => cl259 hu p4
    let p8 := fun hu => cl473 hu p2 p3 p7 p5
    let p9 := of_not_ne (fun hu => cl475 p6 p8 a0 hu p7 a2)
    let p10 := fun hu => cl168 p9 hu
    let p11 := fun hu => cl477 hu a1 a2
    let p12 := fun hu => cl217 hu p4
    let p13 := of_not_ne (fun hu => cl26 hu p11 p12)
    let p14 := fun hu => cl209 p13 hu
    let p15 := fun hu => cl459 hu a0 p0 p3 p1 a2
    let p16 := of_not_ne (fun hu => cl62 p14 p15 hu)
    let p17 := fun hu => cl193 hu p16
    let p18 := of_not_ne (fun hu => cl18 hu p10 p17)
    let p19 := fun hu => cl155 hu p18
    let p20 := fun hu => cl386 hu p7
    let p21 := fun hu => cl389 hu p20 p8
    let p22 := fun hu => cl218 p6 hu
    let p23 := of_not_ne (fun hu => cl38 p22 hu p8)
    let p24 := fun hu => cl237 p23 hu
    let p25 := of_not_ne (fun hu => cl74 p21 p24 hu)
    let p26 := fun hu => cl301 p25 hu
    let p27 := of_not_ne (fun hu => cl410 hu p21 p10 p19 p26)
    cl451 p19 a0 p27 a2
  have cl480 : col 35 = 1 → col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl479 hu a1 a2)
    let p1 := fun hu => cl336 hu a0
    let p2 := fun hu => cl177 hu a0
    let p3 := fun hu => cl477 hu a1 a2
    let p4 := of_not_ne (fun hu => cl466 hu p0 p1 p2 p3 a2)
    let p5 := of_not_ne (fun hu => cl468 hu a1 a2)
    let p6 := fun hu => cl217 hu p5
    let p7 := of_not_ne (fun hu => cl26 hu p3 p6)
    cl170 p4 p7
  have cl481 : col 30 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl480 hu a0 a1
    let p1 := fun hu => cl431 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := fun hu => cl335 hu p2
    let p4 := of_not_ne (fun hu => cl479 hu a0 a1)
    let p5 := fun hu => cl239 hu p2
    let p6 := fun hu => cl477 hu a0 a1
    let p7 := of_not_ne (fun hu => cl468 hu a0 a1)
    let p8 := fun hu => cl217 hu p7
    let p9 := of_not_ne (fun hu => cl26 hu p6 p8)
    let p10 := fun hu => cl209 p9 hu
    let p11 := fun hu => cl286 hu p4
    let p12 := of_not_ne (fun hu => cl62 p10 hu p11)
    let p13 := fun hu => cl201 hu p12
    let p14 := fun hu => cl208 hu p7
    let p15 := of_not_ne (fun hu => cl22 hu p13 p14)
    let p16 := fun hu => cl197 p15 hu
    let p17 := fun hu => cl478 hu a0 a1
    let p18 := of_not_ne (fun hu => cl30 p16 hu p17)
    let p19 := fun hu => cl219 p18 hu
    let p20 := of_not_ne (fun hu => cl38 p5 p19 hu)
    let p21 := fun hu => cl238 p20 hu
    let p22 := fun hu => cl442 hu p21 p3
    let p23 := fun hu => cl176 hu p2
    let p24 := of_not_ne (fun hu => cl458 p4 hu p22 p23 p6 a1)
    let p25 := fun hu => cl196 p24 hu
    let p26 := of_not_ne (fun hu => cl102 p3 hu p25)
    let p27 := of_not_ne (fun hu => cl387 p26 hu p22)
    let p28 := fun hu => cl455 hu p11 p23 p6
    let p29 := of_not_ne (fun hu => cl440 p4 hu p22 p28 p11 a1)
    let p30 := fun hu => cl164 p29 hu
    cl428 p27 p30 p25
  have cl482 : col 34 = 2 → col 6 ≠ 1 → col 26 ≠ 1 → col 28 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl217 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu a1 p0)
    let p2 := fun hu => cl208 hu a0
    let p3 := of_not_ne (fun hu => cl368 a3 hu a2 p2)
    cl209 p1 p3
  have cl483 : col 34 = 0 → col 11 ≠ 2 → col 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl361 hu
    let p1 := fun hu => cl257 hu a0
    let p2 := of_not_ne (fun hu => cl46 p1 hu a1)
    let p3 := fun hu => cl255 p2 hu
    let p4 := fun hu => cl323 hu a0
    let p5 := of_not_ne (fun hu => cl90 p4 a2 hu)
    let p6 := fun hu => cl319 hu p5
    cl86 p0 p3 p6
  have cl484 : col 25 = 1 → col 28 = 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl250 hu a1
    let p1 := of_not_ne (fun hu => cl42 hu a2 p0)
    let p2 := fun hu => cl242 p1 hu
    let p3 := of_not_ne (fun hu => cl481 hu a2)
    let p4 := fun hu => cl268 hu p3
    let p5 := of_not_ne (fun hu => cl50 p2 hu p4)
    let p6 := fun hu => cl264 p5 hu
    let p7 := fun hu => cl105 a0 hu
    let p8 := fun hu => cl286 hu a1
    let p9 := fun hu => cl340 hu a1
    let p10 := of_not_ne (fun hu => cl106 hu p6 p9)
    let p11 := fun hu => cl203 hu p10
    let p12 := fun hu => cl434 p7 hu p6 p8 p11 a2
    let p13 := fun hu => cl300 hu a0
    let p14 := of_not_ne (fun hu => cl74 p12 p13 hu)
    let p15 := fun hu => cl336 a0 hu
    let p16 := fun hu => cl431 hu
    let p17 := of_not_ne (fun hu => cl142 hu p15 p16)
    let p18 := fun hu => cl239 hu p17
    let p19 := of_not_ne (fun hu => cl439 p14 p18 hu)
    let p20 := fun hu => cl184 p19 hu
    let p21 := fun hu => cl360 hu
    let p22 := fun hu => cl298 hu p3
    let p23 := of_not_ne (fun hu => cl70 p21 hu p22)
    let p24 := fun hu => cl294 p23 hu
    let p25 := fun hu => cl483 hu p20 p24
    let p26 := fun hu => cl462 p17 hu p2 a2
    let p27 := of_not_ne (fun hu => cl138 p25 p26 hu)
    let p28 := fun hu => cl208 hu p27
    let p29 := of_not_ne (fun hu => cl368 a1 hu p6 p28)
    let p30 := fun hu => cl353 hu p17
    let p31 := of_not_ne (fun hu => cl472 p29 hu p30 p20 p28)
    let p32 := of_not_ne (fun hu => cl482 p27 hu p6 a1)
    cl171 p31 p32
  have cl485 : col 34 = 2 → col 26 ≠ 1 → col 28 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl208 hu a0
    let p1 := of_not_ne (fun hu => cl368 a2 hu a1 p0)
    let p2 := of_not_ne (fun hu => cl482 a0 hu a1 a2)
    let p3 := fun hu => cl171 hu p2
    let p4 := fun hu => cl340 hu a2
    let p5 := of_not_ne (fun hu => cl106 hu a1 p4)
    let p6 := fun hu => cl341 p5 hu
    let p7 := fun hu => cl259 hu a0
    cl472 p1 p3 p6 p7 p0
  have cl486 : col 34 = 1 → col 28 = 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl484 hu a1 a2
    let p1 := fun hu => cl250 hu a1
    let p2 := of_not_ne (fun hu => cl42 hu a2 p1)
    let p3 := fun hu => cl242 p2 hu
    let p4 := fun hu => cl462 hu a0 p3 a2
    let p5 := fun hu => cl431 hu
    let p6 := of_not_ne (fun hu => cl142 p4 hu p5)
    let p7 := fun hu => cl177 hu p6
    let p8 := fun hu => cl216 hu a0
    let p9 := of_not_ne (fun hu => cl466 hu a1 p0 p7 p8 a2)
    let p10 := of_not_ne (fun hu => cl467 a0 hu a2)
    let p11 := fun hu => cl268 hu p10
    let p12 := of_not_ne (fun hu => cl50 p3 hu p11)
    let p13 := fun hu => cl264 p12 hu
    let p14 := fun hu => cl340 hu a1
    let p15 := of_not_ne (fun hu => cl106 hu p13 p14)
    let p16 := fun hu => cl341 p15 hu
    let p17 := fun hu => cl261 p12 hu
    cl438 p9 p16 p17
  have cl487 : col 28 = 2 → col 10 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl250 hu a0
    let p1 := of_not_ne (fun hu => cl42 hu a1 p0)
    let p2 := fun hu => cl242 p1 hu
    let p3 := of_not_ne (fun hu => cl481 hu a1)
    let p4 := fun hu => cl268 hu p3
    let p5 := of_not_ne (fun hu => cl50 p2 hu p4)
    let p6 := fun hu => cl261 p5 hu
    let p7 := fun hu => cl264 p5 hu
    let p8 := fun hu => cl286 hu a0
    let p9 := fun hu => cl486 hu a0 a1
    let p10 := fun hu => cl485 hu p7 a0
    let p11 := of_not_ne (fun hu => cl138 hu p9 p10)
    let p12 := fun hu => cl360 hu
    let p13 := fun hu => cl298 hu p3
    let p14 := of_not_ne (fun hu => cl70 p12 hu p13)
    let p15 := fun hu => cl294 p14 hu
    let p16 := of_not_ne (fun hu => cl483 p11 hu p15)
    let p17 := fun hu => cl223 hu p16
    let p18 := fun hu => cl184 hu p16
    let p19 := fun hu => cl340 hu a0
    let p20 := of_not_ne (fun hu => cl106 hu p7 p19)
    let p21 := fun hu => cl203 hu p20
    let p22 := of_not_ne (fun hu => cl441 p7 p8 hu p6 p17 p18 p21 a1)
    let p23 := fun hu => cl175 p22 hu
    let p24 := of_not_ne (fun hu => cl94 hu p6 p23)
    let p25 := fun hu => cl305 hu p24
    let p26 := fun hu => cl341 p20 hu
    let p27 := fun hu => cl438 hu p26 p6
    let p28 := fun hu => cl484 hu a0 a1
    let p29 := fun hu => cl13 hu p22
    let p30 := of_not_ne (fun hu => cl466 p27 a0 p28 p29 hu a1)
    let p31 := fun hu => cl213 p30 hu
    let p32 := fun hu => cl310 hu p3
    cl78 p25 p31 p32
  have cl488 : col 12 ≠ 0 → col 7 ≠ 2 → col 5 ≠ 0 → col 23 ≠ 0 → col 2 ≠ 1 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl487 hu a5
    let p1 := fun hu => cl460 hu p0 a0 a5
    let p2 := fun hu => cl435 hu p1 a1 a2
    let p3 := of_not_ne (fun hu => cl481 hu a5)
    let p4 := fun hu => cl268 hu p3
    let p5 := of_not_ne (fun hu => cl50 a0 hu p4)
    let p6 := fun hu => cl261 p5 hu
    let p7 := fun hu => cl438 hu p2 p6
    let p8 := of_not_ne (fun hu => cl10 p7 a4 hu)
    let p9 := of_not_ne (fun hu => cl94 a3 p6 hu)
    cl175 p8 p9
  have cl489 : col 26 ≠ 1 → col 31 ≠ 1 → col 26 ≠ 0 → col 7 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl435 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => cl106 a2 a0 hu)
    let p2 := fun hu => cl343 p1 hu
    cl126 p0 a1 p2
  have cl490 : col 26 = 1 → col 5 ≠ 0 → col 15 ≠ 1 → col 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl339 a0 hu
    let p1 := of_not_ne (fun hu => cl114 hu p0 a3)
    let p2 := fun hu => cl284 hu p1
    let p3 := fun hu => cl204 hu a0
    let p4 := of_not_ne (fun hu => cl22 a1 p3 hu)
    let p5 := fun hu => cl202 p4 hu
    cl62 p2 a2 p5
  have cl491 : col 6 = 1 → col 34 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl216 a0 hu
    let p1 := of_not_ne (fun hu => cl138 hu p0 a1)
    let p2 := fun hu => cl206 hu p1
    let p3 := fun hu => cl210 a0 hu
    let p4 := fun hu => cl487 hu a2
    let p5 := fun hu => cl490 hu p2 p3 p4
    let p6 := fun hu => cl360 hu
    let p7 := of_not_ne (fun hu => cl477 a0 hu a2)
    let p8 := fun hu => cl298 hu p7
    let p9 := of_not_ne (fun hu => cl70 p6 hu p8)
    let p10 := fun hu => cl294 p9 hu
    let p11 := of_not_ne (fun hu => cl483 p1 hu p10)
    let p12 := fun hu => cl223 hu p11
    let p13 := fun hu => cl435 hu p5 p12 p2
    let p14 := fun hu => cl213 a0 hu
    let p15 := fun hu => cl310 hu p7
    let p16 := of_not_ne (fun hu => cl78 hu p14 p15)
    let p17 := fun hu => cl305 p16 hu
    let p18 := fun hu => cl171 hu a0
    let p19 := of_not_ne (fun hu => cl488 hu p12 p2 p17 p18 a2)
    let p20 := fun hu => cl263 p19 hu
    let p21 := of_not_ne (fun hu => cl489 p5 hu p20 p12 p2)
    let p22 := fun hu => cl327 hu p21
    let p23 := fun hu => cl438 hu p13 p22
    let p24 := of_not_ne (fun hu => cl10 p23 p18 hu)
    let p25 := of_not_ne (fun hu => cl94 p17 p22 hu)
    cl175 p24 p25
  have cl492 : col 26 ≠ 1 → col 2 ≠ 2 → col 10 ≠ 1 → col 3 ≠ 2 → col 7 ≠ 2 → col 15 ≠ 2 → col 5 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl441 a0 a5 a1 hu a4 a3 a6 a2)
    let p1 := fun hu => cl95 hu p0
    let p2 := fun hu => cl174 hu p0
    let p3 := of_not_ne (fun hu => cl488 hu a4 a6 p1 p2 a2)
    let p4 := fun hu => cl327 p0 hu
    let p5 := of_not_ne (fun hu => cl489 a0 p4 hu a4 a6)
    cl263 p3 p5
  have cl493 : col 2 = 0 → col 25 ≠ 0 → col 4 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl176 a0 hu
    let p1 := fun hu => cl431 hu
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl336 hu p2
    let p4 := fun hu => cl167 a0 hu
    let p5 := of_not_ne (fun hu => cl18 p4 a2 hu)
    let p6 := fun hu => cl196 p5 hu
    cl102 a1 p3 p6
  have cl494 : col 34 = 0 → col 6 ≠ 1 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl215 hu a0
    let p1 := of_not_ne (fun hu => cl26 p0 a1 hu)
    let p2 := fun hu => cl172 hu p1
    let p3 := fun hu => cl360 hu
    let p4 := of_not_ne (fun hu => cl481 hu a2)
    let p5 := fun hu => cl298 hu p4
    let p6 := of_not_ne (fun hu => cl70 p3 hu p5)
    let p7 := fun hu => cl294 p6 hu
    let p8 := of_not_ne (fun hu => cl483 a0 hu p7)
    let p9 := fun hu => cl184 hu p8
    let p10 := fun hu => cl223 hu p8
    let p11 := fun hu => cl211 p1 hu
    let p12 := fun hu => cl206 hu a0
    let p13 := of_not_ne (fun hu => cl492 hu p2 a2 p9 p10 p11 p12)
    let p14 := fun hu => cl487 hu a2
    let p15 := of_not_ne (fun hu => cl490 p13 p12 hu p14)
    let p16 := fun hu => cl192 hu p15
    let p17 := fun hu => cl339 p13 hu
    let p18 := of_not_ne (fun hu => cl114 hu p17 p14)
    let p19 := fun hu => cl158 hu p18
    let p20 := fun hu => cl451 p19 p14 hu a2
    let p21 := fun hu => cl388 hu p16 p19 p20
    let p22 := fun hu => cl493 hu p21 p16
    let p23 := of_not_ne (fun hu => cl10 p22 hu p2)
    let p24 := fun hu => cl177 p23 hu
    let p25 := fun hu => cl431 hu
    let p26 := of_not_ne (fun hu => cl142 hu p24 p25)
    let p27 := fun hu => cl353 hu p26
    let p28 := fun hu => cl342 p13 hu
    let p29 := of_not_ne (fun hu => cl460 p13 p14 hu a2)
    let p30 := fun hu => cl260 p29 hu
    let p31 := fun hu => cl174 p23 hu
    let p32 := of_not_ne (fun hu => cl94 p30 p31 hu)
    let p33 := fun hu => cl328 p32 hu
    cl126 p27 p28 p33
  have cl495 : col 2 = 1 → col 34 = 1 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl177 a0 hu
    let p1 := fun hu => cl431 hu
    let p2 := of_not_ne (fun hu => cl142 hu p0 p1)
    let p3 := of_not_ne (fun hu => cl462 p2 a1 hu a2)
    let p4 := fun hu => cl263 p3 hu
    let p5 := fun hu => cl353 hu p2
    let p6 := fun hu => cl260 p3 hu
    let p7 := fun hu => cl174 a0 hu
    let p8 := of_not_ne (fun hu => cl94 p6 p7 hu)
    let p9 := fun hu => cl328 p8 hu
    let p10 := of_not_ne (fun hu => cl126 p5 hu p9)
    let p11 := fun hu => cl342 hu p10
    let p12 := fun hu => cl207 hu a1
    let p13 := of_not_ne (fun hu => cl461 p4 p11 hu p5 p12)
    let p14 := fun hu => cl223 p13 hu
    let p15 := fun hu => cl386 hu p14
    let p16 := fun hu => cl168 a0 hu
    let p17 := fun hu => cl220 p13 hu
    let p18 := fun hu => cl452 hu p16 p17 p2 a1 a2
    let p19 := of_not_ne (fun hu => cl14 p15 hu p18)
    let p20 := fun hu => cl239 hu p2
    let p21 := of_not_ne (fun hu => cl38 p20 hu p17)
    cl180 p19 p21
  have cl496 : col 35 = 0 → col 34 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl491 hu a1 a2
    let p1 := fun hu => cl176 hu a0
    let p2 := fun hu => cl494 hu p0 a2
    let p3 := of_not_ne (fun hu => cl138 p2 hu a1)
    let p4 := fun hu => cl495 hu p3 a2
    let p5 := of_not_ne (fun hu => cl10 p1 p4 hu)
    let p6 := fun hu => cl172 p5 hu
    let p7 := of_not_ne (fun hu => cl26 hu p0 p6)
    let p8 := fun hu => cl212 p7 hu
    let p9 := of_not_ne (fun hu => cl462 a0 p3 hu a2)
    let p10 := fun hu => cl260 p9 hu
    let p11 := fun hu => cl175 p5 hu
    let p12 := of_not_ne (fun hu => cl94 p10 hu p11)
    let p13 := fun hu => cl306 hu p12
    let p14 := of_not_ne (fun hu => cl481 hu a2)
    let p15 := fun hu => cl310 hu p14
    cl78 p8 p13 p15
  have cl498 : col 28 = 1 → col 15 ≠ 2 → col 26 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl285 hu a0
    let p1 := of_not_ne (fun hu => cl62 hu p0 a1)
    let p2 := fun hu => cl200 hu p1
    let p3 := fun hu => cl339 hu a0
    let p4 := of_not_ne (fun hu => cl106 a2 p3 hu)
    let p5 := fun hu => cl205 hu p4
    cl22 p2 a3 p5
  have cl499 : col 6 = 2 → col 26 ≠ 0 → col 34 = 1 → col 10 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl495 hu a2 a3
    let p1 := fun hu => cl172 hu a0
    let p2 := of_not_ne (fun hu => cl10 hu p0 p1)
    let p3 := fun hu => cl211 a0 hu
    let p4 := fun hu => cl207 hu a2
    let p5 := fun hu => cl498 hu p3 a1 p4
    let p6 := fun hu => cl487 hu a3
    let p7 := of_not_ne (fun hu => cl114 hu p5 p6)
    let p8 := fun hu => cl284 hu p7
    let p9 := of_not_ne (fun hu => cl62 p8 hu p3)
    let p10 := fun hu => cl192 hu p9
    let p11 := fun hu => cl158 hu p7
    let p12 := fun hu => cl451 p11 p6 hu a3
    let p13 := fun hu => cl388 hu p10 p11 p12
    cl493 p2 p13 p10
  have cl500 : col 12 = 0 → col 34 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl260 a0 hu
    let p1 := fun hu => cl491 hu a1 a2
    let p2 := fun hu => cl263 a0 hu
    let p3 := fun hu => cl494 hu p1 a2
    let p4 := of_not_ne (fun hu => cl138 p3 hu a1)
    let p5 := fun hu => cl499 hu p2 p4 a2
    let p6 := of_not_ne (fun hu => cl26 hu p1 p5)
    let p7 := fun hu => cl212 p6 hu
    let p8 := of_not_ne (fun hu => cl379 a0 hu a2)
    let p9 := fun hu => cl310 hu p8
    let p10 := of_not_ne (fun hu => cl78 p7 hu p9)
    let p11 := fun hu => cl306 p10 hu
    let p12 := fun hu => cl170 hu p6
    let p13 := fun hu => cl496 hu a1 a2
    let p14 := fun hu => cl431 hu
    let p15 := of_not_ne (fun hu => cl142 p13 hu p14)
    let p16 := fun hu => cl177 hu p15
    let p17 := of_not_ne (fun hu => cl10 p12 p16 hu)
    let p18 := fun hu => cl175 p17 hu
    cl94 p0 p11 p18
  have cl501 : col 6 = 0 → col 34 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl215 a0 hu
    let p1 := of_not_ne (fun hu => cl138 p0 hu a1)
    let p2 := fun hu => cl207 hu p1
    let p3 := fun hu => cl500 hu a1 a2
    let p4 := of_not_ne (fun hu => cl481 hu a2)
    let p5 := fun hu => cl268 hu p4
    let p6 := of_not_ne (fun hu => cl50 p3 hu p5)
    let p7 := fun hu => cl261 p6 hu
    let p8 := fun hu => cl170 hu a0
    let p9 := fun hu => cl496 hu a1 a2
    let p10 := fun hu => cl209 a0 hu
    let p11 := fun hu => cl427 p10 hu
    let p12 := of_not_ne (fun hu => cl142 p9 hu p11)
    let p13 := fun hu => cl177 hu p12
    let p14 := of_not_ne (fun hu => cl10 p8 p13 hu)
    let p15 := fun hu => cl175 p14 hu
    let p16 := of_not_ne (fun hu => cl94 hu p7 p15)
    let p17 := fun hu => cl326 p16 hu
    let p18 := fun hu => cl354 hu p12
    let p19 := of_not_ne (fun hu => cl126 p17 p18 hu)
    let p20 := fun hu => cl226 hu p19
    let p21 := fun hu => cl487 hu a2
    let p22 := fun hu => cl460 hu p21 p3 a2
    let p23 := of_not_ne (fun hu => cl474 p2 p20 p22 p17 hu)
    let p24 := fun hu => cl459 hu p21 p20 p17 p3 a2
    let p25 := of_not_ne (fun hu => cl62 p10 p24 hu)
    cl202 p23 p25
  have cl502 : col 34 ≠ 2 → col 10 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl496 hu a0 a1
    let p1 := fun hu => cl431 hu
    let p2 := of_not_ne (fun hu => cl142 p0 hu p1)
    let p3 := fun hu => cl177 hu p2
    let p4 := fun hu => cl501 hu a0 a1
    let p5 := fun hu => cl491 hu a0 a1
    let p6 := of_not_ne (fun hu => cl26 p4 p5 hu)
    let p7 := fun hu => cl172 hu p6
    let p8 := of_not_ne (fun hu => cl10 hu p3 p7)
    let p9 := fun hu => cl494 hu p5 a1
    let p10 := of_not_ne (fun hu => cl138 p9 hu a0)
    let p11 := of_not_ne (fun hu => cl499 p6 hu p10 a1)
    let p12 := fun hu => cl341 p11 hu
    let p13 := fun hu => cl500 hu a0 a1
    let p14 := of_not_ne (fun hu => cl481 hu a1)
    let p15 := fun hu => cl268 hu p14
    let p16 := of_not_ne (fun hu => cl50 p13 hu p15)
    let p17 := fun hu => cl261 p16 hu
    cl438 p8 p12 p17
  have cl503 : col 2 ≠ 1 → col 26 ≠ 1 → col 10 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl487 hu a2
    let p1 := fun hu => cl360 hu
    let p2 := of_not_ne (fun hu => cl481 hu a2)
    let p3 := fun hu => cl298 hu p2
    let p4 := of_not_ne (fun hu => cl70 p1 hu p3)
    let p5 := fun hu => cl294 p4 hu
    let p6 := of_not_ne (fun hu => cl502 hu a2)
    let p7 := fun hu => cl325 hu p6
    let p8 := of_not_ne (fun hu => cl90 hu p5 p7)
    let p9 := fun hu => cl302 hu p8
    let p10 := fun hu => cl310 hu p2
    let p11 := of_not_ne (fun hu => cl78 p9 hu p10)
    let p12 := fun hu => cl306 p11 hu
    let p13 := fun hu => cl213 hu p11
    let p14 := fun hu => cl217 hu p6
    let p15 := of_not_ne (fun hu => cl26 hu p13 p14)
    let p16 := fun hu => cl170 hu p15
    let p17 := of_not_ne (fun hu => cl10 p16 a0 hu)
    let p18 := fun hu => cl175 p17 hu
    let p19 := of_not_ne (fun hu => cl94 hu p12 p18)
    let p20 := fun hu => cl326 p19 hu
    let p21 := fun hu => cl259 hu p6
    let p22 := fun hu => cl208 hu p6
    let p23 := fun hu => cl473 hu a1 p20 p21 p22
    let p24 := fun hu => cl475 hu p23 p0 a0 p21 a2
    let p25 := of_not_ne (fun hu => cl476 hu p24 a1 p20 p22)
    let p26 := fun hu => cl226 p25 hu
    let p27 := of_not_ne (fun hu => cl126 p20 hu p26)
    let p28 := fun hu => cl354 p27 hu
    let p29 := fun hu => cl431 hu
    let p30 := of_not_ne (fun hu => cl142 hu p28 p29)
    let p31 := fun hu => cl386 hu p21
    let p32 := fun hu => cl389 hu p31 p23
    let p33 := of_not_ne (fun hu => cl447 p30 hu p32 p23)
    let p34 := of_not_ne (fun hu => cl387 p33 p32 hu)
    let p35 := of_not_ne (fun hu => cl451 hu p0 p34 a2)
    let p36 := fun hu => cl195 hu p33
    let p37 := fun hu => cl169 p17 hu
    let p38 := of_not_ne (fun hu => cl18 hu p36 p37)
    cl155 p35 p38
  have cl504 : col 26 ≠ 1 → col 10 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl503 hu a0 a1)
    let p1 := fun hu => cl171 p0 hu
    let p2 := of_not_ne (fun hu => cl502 hu a1)
    let p3 := fun hu => cl217 hu p2
    let p4 := of_not_ne (fun hu => cl26 hu p1 p3)
    let p5 := fun hu => cl209 p4 hu
    let p6 := fun hu => cl487 hu a1
    let p7 := fun hu => cl177 p0 hu
    let p8 := fun hu => cl431 hu
    let p9 := of_not_ne (fun hu => cl142 hu p7 p8)
    let p10 := fun hu => cl259 hu p2
    let p11 := fun hu => cl386 hu p10
    let p12 := fun hu => cl353 hu p9
    let p13 := fun hu => cl208 hu p2
    let p14 := fun hu => cl473 hu a0 p12 p10 p13
    let p15 := fun hu => cl389 hu p11 p14
    let p16 := of_not_ne (fun hu => cl447 p9 hu p15 p14)
    let p17 := of_not_ne (fun hu => cl387 p16 p15 hu)
    let p18 := of_not_ne (fun hu => cl451 hu p6 p17 a1)
    let p19 := fun hu => cl158 p18 hu
    let p20 := of_not_ne (fun hu => cl114 p19 hu p6)
    let p21 := fun hu => cl285 hu p20
    let p22 := fun hu => cl155 p18 hu
    let p23 := fun hu => cl168 p0 hu
    let p24 := of_not_ne (fun hu => cl18 p22 p23 hu)
    let p25 := fun hu => cl193 p24 hu
    cl62 p5 p21 p25
  have cl505 : col 10 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl504 hu a0)
    let p1 := fun hu => cl342 p0 hu
    let p2 := fun hu => cl487 hu a0
    let p3 := of_not_ne (fun hu => cl460 p0 p2 hu a0)
    let p4 := fun hu => cl260 p3 hu
    let p5 := fun hu => cl360 hu
    let p6 := of_not_ne (fun hu => cl481 hu a0)
    let p7 := fun hu => cl298 hu p6
    let p8 := of_not_ne (fun hu => cl70 p5 hu p7)
    let p9 := fun hu => cl294 p8 hu
    let p10 := of_not_ne (fun hu => cl502 hu a0)
    let p11 := fun hu => cl325 hu p10
    let p12 := of_not_ne (fun hu => cl90 hu p9 p11)
    let p13 := fun hu => cl302 hu p12
    let p14 := fun hu => cl310 hu p6
    let p15 := of_not_ne (fun hu => cl78 p13 hu p14)
    let p16 := fun hu => cl306 p15 hu
    let p17 := of_not_ne (fun hu => cl94 p4 p16 hu)
    let p18 := fun hu => cl328 p17 hu
    let p19 := of_not_ne (fun hu => cl126 hu p1 p18)
    let p20 := fun hu => cl353 p19 hu
    let p21 := fun hu => cl213 hu p15
    let p22 := fun hu => cl217 hu p10
    let p23 := of_not_ne (fun hu => cl26 hu p21 p22)
    let p24 := fun hu => cl170 hu p23
    let p25 := fun hu => cl175 hu p17
    let p26 := of_not_ne (fun hu => cl10 p24 hu p25)
    let p27 := fun hu => cl177 p26 hu
    let p28 := fun hu => cl431 hu
    cl142 p20 p27 p28
  have cl506 : col 10 = 0 → False := fun a0 =>
    let p0 := fun hu => cl43 a0 hu
    cl505 p0
  have cl507 : col 10 = 2 → False := fun a0 =>
    let p0 := fun hu => cl45 hu a0
    cl505 p0
  have cl508 : col 12 = 1 → False := fun a0 =>
    let p0 := fun hu => cl264 a0 hu
    let p1 := fun hu => cl243 hu a0
    cl504 p0 p1
  have cl509 : col 16 = 1 → False := fun a0 =>
    let p0 := fun hu => cl246 hu a0
    cl505 p0
  have cl510 : col 28 = 1 → False := fun a0 =>
    let p0 := fun hu => cl339 hu a0
    let p1 := fun hu => cl249 hu a0
    cl504 p0 p1
  have cl511 : col 32 = 1 → False := fun a0 =>
    let p0 := fun hu => cl252 hu a0
    cl505 p0
  have cl512 : col 11 ≠ 2 → col 33 ≠ 2 → col 5 ≠ 2 → col 26 ≠ 1 → col 35 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl386 hu a0
    let p1 := fun hu => cl353 hu a4
    let p2 := fun hu => cl473 hu a3 p1 a0 a2
    let p3 := fun hu => cl389 hu p0 p2
    let p4 := of_not_ne (fun hu => cl447 a4 hu p3 p2)
    cl387 p4 p3 a1
  have cl513 : col 11 = 2 → col 15 ≠ 0 → col 5 ≠ 2 → col 26 ≠ 1 → col 31 ≠ 0 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl223 hu a0
    let p1 := of_not_ne (fun hu => cl474 hu p0 a3 a4 a2)
    let p2 := fun hu => cl207 p1 hu
    let p3 := fun hu => cl259 a0 hu
    let p4 := of_not_ne (fun hu => cl138 hu p2 p3)
    let p5 := fun hu => cl215 hu p4
    let p6 := fun hu => cl201 p1 hu
    let p7 := of_not_ne (fun hu => cl62 a1 p6 hu)
    let p8 := fun hu => cl211 hu p7
    cl26 p5 a5 p8
  have cl514 : col 2 = 1 → col 12 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl266 a1 hu
    let p1 := fun hu => cl365 hu
    let p2 := fun hu => cl510 hu
    let p3 := fun hu => cl263 a1 hu
    let p4 := fun hu => cl177 a0 hu
    let p5 := fun hu => cl431 hu
    let p6 := of_not_ne (fun hu => cl142 hu p4 p5)
    let p7 := fun hu => cl353 hu p6
    let p8 := fun hu => cl260 a1 hu
    let p9 := fun hu => cl174 a0 hu
    let p10 := of_not_ne (fun hu => cl94 p8 p9 hu)
    let p11 := fun hu => cl328 p10 hu
    let p12 := of_not_ne (fun hu => cl126 p7 hu p11)
    let p13 := fun hu => cl342 hu p12
    let p14 := of_not_ne (fun hu => cl106 p3 p13 hu)
    let p15 := fun hu => cl340 p14 hu
    let p16 := of_not_ne (fun hu => cl114 hu p2 p15)
    let p17 := fun hu => cl284 hu p16
    let p18 := fun hu => cl205 hu p14
    let p19 := fun hu => cl171 a0 hu
    let p20 := fun hu => cl513 hu p17 p18 p13 p7 p19
    let p21 := of_not_ne (fun hu => cl512 p20 hu p18 p13 p6)
    let p22 := fun hu => cl158 hu p16
    let p23 := of_not_ne (fun hu => cl403 p21 hu p22)
    let p24 := fun hu => cl316 hu p23
    let p25 := of_not_ne (fun hu => cl82 hu p1 p24)
    let p26 := fun hu => cl287 hu p25
    let p27 := fun hu => cl509 hu
    let p28 := of_not_ne (fun hu => cl66 p26 p27 hu)
    let p29 := fun hu => cl292 p28 hu
    let p30 := of_not_ne (fun hu => cl122 p0 hu p29)
    let p31 := fun hu => cl242 hu a1
    let p32 := fun hu => cl13 a0 hu
    let p33 := fun hu => cl400 p23 p8 hu p31 p32
    let p34 := of_not_ne (fun hu => cl26 p33 p19 hu)
    let p35 := fun hu => cl211 p34 hu
    let p36 := of_not_ne (fun hu => cl62 p17 hu p35)
    let p37 := fun hu => cl201 hu p36
    let p38 := fun hu => cl398 hu p37 p3 p11
    let p39 := fun hu => cl166 hu p21
    let p40 := fun hu => cl374 p12 p23 p39 hu p32
    let p41 := fun hu => cl411 hu p38 p37 p40
    let p42 := fun hu => cl307 hu p10
    cl409 p30 p41 p42
  have cl515 : col 23 ≠ 1 → col 31 ≠ 0 → col 12 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl438 hu a1 a0
    let p1 := fun hu => cl514 hu a2
    let p2 := of_not_ne (fun hu => cl10 p0 p1 hu)
    let p3 := fun hu => cl260 a2 hu
    let p4 := of_not_ne (fun hu => cl94 p3 a0 hu)
    cl175 p2 p4
  have cl516 : col 33 = 2 → col 34 ≠ 0 → col 2 ≠ 2 → col 31 ≠ 0 → col 12 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl263 a4 hu
    let p1 := of_not_ne (fun hu => cl515 hu a3 a4)
    let p2 := fun hu => cl327 p1 hu
    let p3 := of_not_ne (fun hu => cl126 a3 p2 hu)
    let p4 := fun hu => cl343 hu p3
    let p5 := of_not_ne (fun hu => cl106 p0 hu p4)
    let p6 := fun hu => cl260 a4 hu
    let p7 := fun hu => cl365 hu
    let p8 := fun hu => cl367 hu
    let p9 := fun hu => cl352 hu a0
    let p10 := of_not_ne (fun hu => cl110 hu p8 p9)
    let p11 := fun hu => cl347 p10 hu
    let p12 := fun hu => cl511 hu
    let p13 := of_not_ne (fun hu => cl130 p11 p12 hu)
    let p14 := fun hu => cl316 hu p13
    let p15 := of_not_ne (fun hu => cl82 hu p7 p14)
    let p16 := fun hu => cl287 hu p15
    let p17 := fun hu => cl507 hu
    let p18 := fun hu => cl514 hu a4
    let p19 := of_not_ne (fun hu => cl10 hu p18 a2)
    let p20 := fun hu => cl509 hu
    let p21 := of_not_ne (fun hu => cl66 p16 p20 hu)
    let p22 := fun hu => cl292 p21 hu
    let p23 := fun hu => cl465 p19 a3 hu p22
    let p24 := of_not_ne (fun hu => cl138 a1 p23 hu)
    let p25 := fun hu => cl375 hu p0 p6 p16 p17 p24 a2
    let p26 := fun hu => cl166 hu a0
    cl377 p5 p25 p6 p16 p17 p26 p24 a2
  have cl517 : col 34 = 2 → col 15 ≠ 0 → col 2 = 0 → col 19 ≠ 1 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl510 hu
    let p1 := fun hu => cl170 a2 hu
    let p2 := fun hu => cl217 hu a0
    let p3 := of_not_ne (fun hu => cl26 p1 hu p2)
    let p4 := fun hu => cl210 p3 hu
    let p5 := of_not_ne (fun hu => cl62 a1 p4 hu)
    let p6 := fun hu => cl286 p5 hu
    let p7 := of_not_ne (fun hu => cl114 hu p0 p6)
    let p8 := fun hu => cl158 hu p7
    let p9 := fun hu => cl167 a2 hu
    let p10 := fun hu => cl193 hu p5
    let p11 := of_not_ne (fun hu => cl18 p9 hu p10)
    let p12 := fun hu => cl156 hu p11
    let p13 := of_not_ne (fun hu => cl6 p8 p12 hu)
    let p14 := fun hu => cl163 p13 hu
    let p15 := fun hu => cl506 hu
    let p16 := of_not_ne (fun hu => cl391 hu a3 p14 p15 a4)
    let p17 := fun hu => cl310 hu p16
    let p18 := of_not_ne (fun hu => cl78 hu a3 p17)
    let p19 := fun hu => cl302 p18 hu
    let p20 := fun hu => cl360 hu
    let p21 := fun hu => cl298 hu p16
    let p22 := of_not_ne (fun hu => cl70 p20 hu p21)
    let p23 := fun hu => cl294 p22 hu
    let p24 := fun hu => cl325 hu a0
    cl90 p19 p23 p24
  have cl518 : col 5 = 0 → col 2 ≠ 2 → col 31 ≠ 0 → col 12 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl514 hu a3
    let p1 := of_not_ne (fun hu => cl10 hu p0 a1)
    let p2 := fun hu => cl200 a0 hu
    let p3 := fun hu => cl170 p1 hu
    let p4 := fun hu => cl206 a0 hu
    let p5 := of_not_ne (fun hu => cl515 hu a2 a3)
    let p6 := fun hu => cl306 hu p5
    let p7 := fun hu => cl260 a3 hu
    let p8 := fun hu => cl517 hu p2 p1 p6 p7
    let p9 := of_not_ne (fun hu => cl138 p4 hu p8)
    let p10 := fun hu => cl216 hu p9
    let p11 := of_not_ne (fun hu => cl26 p3 p10 hu)
    let p12 := fun hu => cl211 p11 hu
    let p13 := of_not_ne (fun hu => cl62 p2 hu p12)
    let p14 := fun hu => cl192 hu p13
    let p15 := of_not_ne (fun hu => cl493 p1 hu p14)
    let p16 := fun hu => cl516 hu p4 a1 a2 a3
    let p17 := of_not_ne (fun hu => cl388 p15 p14 hu p16)
    let p18 := fun hu => cl511 hu
    let p19 := fun hu => cl509 hu
    let p20 := of_not_ne (fun hu => cl465 p1 a2 p9 hu)
    let p21 := fun hu => cl292 hu p20
    let p22 := of_not_ne (fun hu => cl66 hu p19 p21)
    let p23 := fun hu => cl287 p22 hu
    let p24 := fun hu => cl365 hu
    let p25 := of_not_ne (fun hu => cl82 p23 p24 hu)
    let p26 := fun hu => cl316 p25 hu
    let p27 := of_not_ne (fun hu => cl130 hu p18 p26)
    cl161 p17 p27
  have cl519 : col 4 ≠ 1 → col 32 ≠ 2 → col 2 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl493 a2 hu a0)
    let p1 := fun hu => cl511 hu
    let p2 := of_not_ne (fun hu => cl130 hu p1 a1)
    let p3 := fun hu => cl161 hu p2
    let p4 := of_not_ne (fun hu => cl388 p0 a0 p3 hu)
    cl403 p4 a1 p3
  have cl520 : col 32 ≠ 2 → col 5 ≠ 0 → col 2 = 0 → col 26 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl511 hu
    let p1 := of_not_ne (fun hu => cl130 hu p0 a0)
    let p2 := fun hu => cl161 hu p1
    let p3 := of_not_ne (fun hu => cl519 hu a0 a2)
    let p4 := fun hu => cl156 hu p3
    let p5 := of_not_ne (fun hu => cl6 p2 p4 hu)
    let p6 := fun hu => cl192 p3 hu
    let p7 := of_not_ne (fun hu => cl490 a3 a1 p6 hu)
    cl160 p5 p7
  have cl521 : col 2 ≠ 2 → col 31 ≠ 0 → col 12 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl514 hu a2
    let p1 := of_not_ne (fun hu => cl10 hu p0 a0)
    let p2 := fun hu => cl365 hu
    let p3 := fun hu => cl518 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => cl515 hu a1 a2)
    let p5 := fun hu => cl327 p4 hu
    let p6 := fun hu => cl263 a2 hu
    let p7 := of_not_ne (fun hu => cl126 a1 p5 hu)
    let p8 := fun hu => cl226 hu p7
    let p9 := of_not_ne (fun hu => cl489 hu p5 p6 p8 p3)
    let p10 := of_not_ne (fun hu => cl520 hu p3 p1 p9)
    let p11 := fun hu => cl316 hu p10
    let p12 := of_not_ne (fun hu => cl82 hu p2 p11)
    let p13 := fun hu => cl287 hu p12
    let p14 := fun hu => cl509 hu
    let p15 := of_not_ne (fun hu => cl66 p13 p14 hu)
    let p16 := fun hu => cl292 p15 hu
    let p17 := fun hu => cl465 p1 a1 hu p16
    let p18 := fun hu => cl204 hu p9
    let p19 := of_not_ne (fun hu => cl22 p3 p18 hu)
    let p20 := fun hu => cl208 p19 hu
    let p21 := of_not_ne (fun hu => cl138 hu p17 p20)
    let p22 := fun hu => cl323 hu p21
    let p23 := fun hu => cl360 hu
    let p24 := fun hu => cl266 a2 hu
    let p25 := of_not_ne (fun hu => cl122 p24 hu p16)
    let p26 := fun hu => cl297 hu p25
    let p27 := of_not_ne (fun hu => cl70 p23 p26 hu)
    let p28 := fun hu => cl295 p27 hu
    let p29 := of_not_ne (fun hu => cl90 p22 hu p28)
    let p30 := of_not_ne (fun hu => cl411 p29 hu p18 p20)
    let p31 := fun hu => cl167 p1 hu
    let p32 := of_not_ne (fun hu => cl471 p30 p31 p0 hu)
    let p33 := fun hu => cl361 hu
    let p34 := fun hu => cl318 hu p29
    let p35 := of_not_ne (fun hu => cl86 p33 p34 hu)
    cl256 p32 p35
  have cl522 : col 34 = 0 → col 5 = 2 → col 22 ≠ 2 → col 6 ≠ 2 → col 5 ≠ 1 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl323 hu a0
    let p1 := of_not_ne (fun hu => cl90 p0 hu a2)
    let p2 := fun hu => cl140 a0 hu
    let p3 := of_not_ne (fun hu => cl411 p1 hu a4 p2)
    let p4 := fun hu => cl215 hu a0
    let p5 := of_not_ne (fun hu => cl26 p4 hu a3)
    let p6 := fun hu => cl210 p5 hu
    let p7 := fun hu => cl202 a1 hu
    let p8 := of_not_ne (fun hu => cl62 hu p6 p7)
    let p9 := fun hu => cl191 hu p8
    let p10 := fun hu => cl361 hu
    let p11 := fun hu => cl318 hu p1
    let p12 := of_not_ne (fun hu => cl86 p10 p11 hu)
    let p13 := fun hu => cl256 hu p12
    cl471 p3 p9 a5 p13
  have cl523 : col 5 = 2 → col 22 ≠ 2 → col 33 ≠ 0 → col 1 ≠ 2 → col 6 ≠ 2 → col 4 ≠ 2 → col 2 ≠ 0 → col 5 ≠ 1 → col 7 ≠ 2 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl202 a0 hu
    let p1 := fun hu => cl522 hu a0 a1 a4 a7 a9
    let p2 := fun hu => cl208 a0 hu
    let p3 := of_not_ne (fun hu => cl138 p1 hu p2)
    let p4 := fun hu => cl216 hu p3
    let p5 := fun hu => cl455 hu p0 a6 p4
    let p6 := of_not_ne (fun hu => cl18 hu p5 a5)
    let p7 := fun hu => cl194 p6 hu
    let p8 := fun hu => cl155 hu p6
    let p9 := of_not_ne (fun hu => cl6 p8 hu a3)
    let p10 := fun hu => cl165 p9 hu
    let p11 := of_not_ne (fun hu => cl134 a2 p10 hu)
    let p12 := fun hu => cl334 hu p11
    let p13 := of_not_ne (fun hu => cl102 p7 hu p12)
    let p14 := fun hu => cl336 p13 hu
    let p15 := of_not_ne (fun hu => cl10 a6 a9 hu)
    let p16 := fun hu => cl178 p15 hu
    let p17 := of_not_ne (fun hu => cl142 hu p14 p16)
    let p18 := fun hu => cl239 hu p17
    let p19 := of_not_ne (fun hu => cl442 p11 hu p7)
    let p20 := fun hu => cl238 hu p19
    let p21 := of_not_ne (fun hu => cl38 p18 hu p20)
    let p22 := fun hu => cl219 hu p21
    let p23 := of_not_ne (fun hu => cl30 hu p22 a8)
    let p24 := fun hu => cl258 hu p3
    let p25 := of_not_ne (fun hu => cl439 p19 p18 hu)
    let p26 := fun hu => cl184 p25 hu
    let p27 := of_not_ne (fun hu => cl46 hu p24 p26)
    cl221 p23 p27
  have cl524 : col 4 = 0 → col 9 ≠ 1 → col 33 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl155 hu a0
    let p1 := of_not_ne (fun hu => cl6 p0 hu a3)
    let p2 := fun hu => cl165 p1 hu
    let p3 := of_not_ne (fun hu => cl134 a2 p2 hu)
    let p4 := fun hu => cl194 a0 hu
    let p5 := of_not_ne (fun hu => cl442 p3 hu p4)
    let p6 := fun hu => cl238 hu p5
    let p7 := of_not_ne (fun hu => cl38 hu a1 p6)
    let p8 := fun hu => cl334 hu p3
    let p9 := of_not_ne (fun hu => cl102 p4 hu p8)
    let p10 := fun hu => cl336 p9 hu
    let p11 := fun hu => cl191 a0 hu
    let p12 := fun hu => cl427 p11 hu
    let p13 := of_not_ne (fun hu => cl142 hu p10 p12)
    cl239 p7 p13
  have cl525 : col 22 ≠ 2 → col 33 ≠ 0 → col 2 ≠ 1 → col 1 ≠ 2 → col 6 ≠ 2 → col 4 ≠ 2 → col 2 ≠ 0 → col 5 ≠ 1 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl523 hu a0 a1 a3 a4 a5 a6 a7 a8 a2
    let p1 := of_not_ne (fun hu => cl22 hu a7 p0)
    let p2 := fun hu => cl197 p1 hu
    let p3 := of_not_ne (fun hu => cl30 p2 hu a8)
    let p4 := fun hu => cl219 p3 hu
    let p5 := fun hu => cl524 hu p4 a1 a3
    let p6 := of_not_ne (fun hu => cl18 p5 hu a5)
    let p7 := fun hu => cl156 hu p6
    let p8 := of_not_ne (fun hu => cl6 hu p7 a3)
    let p9 := fun hu => cl158 p8 hu
    let p10 := fun hu => cl510 hu
    let p11 := fun hu => cl200 p1 hu
    let p12 := fun hu => cl192 p6 hu
    let p13 := of_not_ne (fun hu => cl62 p11 p12 hu)
    let p14 := fun hu => cl286 p13 hu
    cl114 p9 p10 p14
  have cl526 : col 32 = 2 → col 31 ≠ 0 → col 12 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl360 hu
    let p1 := fun hu => cl266 a2 hu
    let p2 := fun hu => cl365 hu
    let p3 := fun hu => cl316 hu a0
    let p4 := of_not_ne (fun hu => cl82 hu p2 p3)
    let p5 := fun hu => cl287 hu p4
    let p6 := fun hu => cl509 hu
    let p7 := of_not_ne (fun hu => cl66 p5 p6 hu)
    let p8 := fun hu => cl292 p7 hu
    let p9 := of_not_ne (fun hu => cl122 p1 hu p8)
    let p10 := fun hu => cl297 hu p9
    let p11 := of_not_ne (fun hu => cl70 p0 p10 hu)
    let p12 := fun hu => cl367 hu
    let p13 := fun hu => cl349 hu a0
    let p14 := of_not_ne (fun hu => cl110 hu p12 p13)
    let p15 := fun hu => cl350 p14 hu
    let p16 := fun hu => cl514 hu a2
    let p17 := fun hu => cl163 hu a0
    let p18 := of_not_ne (fun hu => cl521 hu a1 a2)
    let p19 := fun hu => cl172 p18 hu
    let p20 := fun hu => cl169 p18 hu
    let p21 := fun hu => cl12 hu p18
    let p22 := fun hu => cl263 a2 hu
    let p23 := of_not_ne (fun hu => cl515 hu a1 a2)
    let p24 := fun hu => cl327 p23 hu
    let p25 := of_not_ne (fun hu => cl126 a1 p24 hu)
    let p26 := fun hu => cl343 hu p25
    let p27 := of_not_ne (fun hu => cl106 p22 hu p26)
    let p28 := fun hu => cl204 hu p27
    let p29 := fun hu => cl226 hu p25
    let p30 := of_not_ne (fun hu => cl525 hu p15 p16 p17 p19 p20 p21 p28 p29)
    cl295 p11 p30
  have cl527 : col 31 ≠ 0 → col 12 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl515 hu a0 a1)
    let p1 := fun hu => cl306 hu p0
    let p2 := fun hu => cl526 hu a0 a1
    let p3 := fun hu => cl242 hu a1
    let p4 := fun hu => cl260 a1 hu
    let p5 := of_not_ne (fun hu => cl391 hu p1 p2 p3 p4)
    let p6 := fun hu => cl310 hu p5
    let p7 := of_not_ne (fun hu => cl78 hu p1 p6)
    let p8 := fun hu => cl212 hu p7
    let p9 := of_not_ne (fun hu => cl521 hu a0 a1)
    let p10 := fun hu => cl172 p9 hu
    let p11 := of_not_ne (fun hu => cl26 p8 hu p10)
    let p12 := fun hu => cl210 p11 hu
    let p13 := fun hu => cl216 p11 hu
    let p14 := fun hu => cl302 p7 hu
    let p15 := fun hu => cl360 hu
    let p16 := fun hu => cl298 hu p5
    let p17 := of_not_ne (fun hu => cl70 p15 hu p16)
    let p18 := fun hu => cl294 p17 hu
    let p19 := of_not_ne (fun hu => cl90 p14 p18 hu)
    let p20 := fun hu => cl325 p19 hu
    let p21 := of_not_ne (fun hu => cl138 hu p13 p20)
    let p22 := fun hu => cl206 hu p21
    let p23 := fun hu => cl263 a1 hu
    let p24 := fun hu => cl327 p0 hu
    let p25 := of_not_ne (fun hu => cl126 a0 p24 hu)
    let p26 := fun hu => cl343 hu p25
    let p27 := of_not_ne (fun hu => cl106 p23 hu p26)
    let p28 := fun hu => cl204 hu p27
    let p29 := of_not_ne (fun hu => cl22 p22 p28 hu)
    let p30 := fun hu => cl202 p29 hu
    let p31 := of_not_ne (fun hu => cl62 hu p12 p30)
    let p32 := fun hu => cl191 hu p31
    let p33 := fun hu => cl511 hu
    let p34 := of_not_ne (fun hu => cl130 hu p33 p2)
    let p35 := fun hu => cl161 hu p34
    let p36 := of_not_ne (fun hu => cl490 p27 p22 p12 hu)
    let p37 := fun hu => cl160 hu p36
    let p38 := of_not_ne (fun hu => cl6 p35 hu p37)
    let p39 := fun hu => cl156 p38 hu
    let p40 := fun hu => cl169 p9 hu
    cl18 p32 p39 p40
  have cl528 : col 22 = 2 → col 5 ≠ 1 → col 1 ≠ 2 → col 12 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl260 a3 hu
    let p1 := fun hu => cl511 hu
    let p2 := fun hu => cl509 hu
    let p3 := fun hu => cl266 a3 hu
    let p4 := fun hu => cl93 hu a0
    let p5 := fun hu => cl304 hu a0
    let p6 := fun hu => cl409 hu p4 p5
    let p7 := of_not_ne (fun hu => cl122 p3 p6 hu)
    let p8 := fun hu => cl292 hu p7
    let p9 := of_not_ne (fun hu => cl66 hu p2 p8)
    let p10 := fun hu => cl287 p9 hu
    let p11 := fun hu => cl365 hu
    let p12 := of_not_ne (fun hu => cl82 p10 p11 hu)
    let p13 := fun hu => cl316 p12 hu
    let p14 := of_not_ne (fun hu => cl130 hu p1 p13)
    let p15 := fun hu => cl161 hu p14
    let p16 := of_not_ne (fun hu => cl6 p15 hu a2)
    let p17 := fun hu => cl156 p16 hu
    let p18 := fun hu => cl403 hu p13 p15
    let p19 := fun hu => cl388 hu p17 p15 p18
    let p20 := fun hu => cl493 hu p19 p17
    let p21 := fun hu => cl514 hu a3
    let p22 := of_not_ne (fun hu => cl10 p20 p21 hu)
    let p23 := fun hu => cl175 p22 hu
    let p24 := of_not_ne (fun hu => cl94 p0 hu p23)
    let p25 := fun hu => cl306 hu p24
    let p26 := of_not_ne (fun hu => cl78 hu p25 p5)
    let p27 := fun hu => cl212 hu p26
    let p28 := fun hu => cl172 p22 hu
    let p29 := of_not_ne (fun hu => cl26 p27 hu p28)
    let p30 := fun hu => cl216 p29 hu
    let p31 := fun hu => cl325 a0 hu
    let p32 := of_not_ne (fun hu => cl138 hu p30 p31)
    let p33 := fun hu => cl206 hu p32
    let p34 := fun hu => cl169 p22 hu
    let p35 := of_not_ne (fun hu => cl18 hu p17 p34)
    let p36 := fun hu => cl191 p35 hu
    let p37 := fun hu => cl210 p29 hu
    let p38 := of_not_ne (fun hu => cl62 p36 p37 hu)
    let p39 := fun hu => cl202 hu p38
    cl22 p33 a1 p39
  have cl529 : col 32 ≠ 2 → col 22 ≠ 2 → col 1 ≠ 2 → col 12 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl260 a3 hu
    let p1 := fun hu => cl511 hu
    let p2 := of_not_ne (fun hu => cl130 hu p1 a0)
    let p3 := fun hu => cl161 hu p2
    let p4 := of_not_ne (fun hu => cl6 p3 hu a2)
    let p5 := fun hu => cl156 p4 hu
    let p6 := fun hu => cl403 hu a0 p3
    let p7 := fun hu => cl388 hu p5 p3 p6
    let p8 := fun hu => cl493 hu p7 p5
    let p9 := fun hu => cl514 hu a3
    let p10 := of_not_ne (fun hu => cl10 p8 p9 hu)
    let p11 := fun hu => cl175 p10 hu
    let p12 := of_not_ne (fun hu => cl94 p0 hu p11)
    let p13 := fun hu => cl306 hu p12
    let p14 := fun hu => cl242 hu a3
    let p15 := of_not_ne (fun hu => cl391 hu p13 a0 p14 p0)
    let p16 := fun hu => cl310 hu p15
    let p17 := of_not_ne (fun hu => cl78 hu p13 p16)
    let p18 := fun hu => cl360 hu
    let p19 := fun hu => cl509 hu
    let p20 := fun hu => cl314 hu p2
    let p21 := fun hu => cl365 hu
    let p22 := of_not_ne (fun hu => cl82 p20 p21 hu)
    let p23 := fun hu => cl289 hu p22
    let p24 := of_not_ne (fun hu => cl66 hu p19 p23)
    let p25 := fun hu => cl227 hu p24
    let p26 := fun hu => cl362 hu
    let p27 := of_not_ne (fun hu => cl34 p25 p26 hu)
    let p28 := fun hu => cl232 p27 hu
    let p29 := of_not_ne (fun hu => cl70 p18 hu p28)
    let p30 := fun hu => cl294 p29 hu
    let p31 := of_not_ne (fun hu => cl90 hu p30 a1)
    cl302 p17 p31
  have cl530 : col 15 = 0 → col 6 ≠ 2 → col 22 ≠ 2 → col 5 ≠ 1 → col 2 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl200 hu a0
    let p1 := of_not_ne (fun hu => cl22 p0 a3 hu)
    let p2 := fun hu => cl522 hu p1 a2 a1 a3 a4
    let p3 := fun hu => cl209 hu a0
    let p4 := of_not_ne (fun hu => cl26 p3 hu a1)
    let p5 := fun hu => cl216 p4 hu
    let p6 := fun hu => cl208 p1 hu
    cl138 p2 p5 p6
  have cl531 : col 15 = 1 → col 6 ≠ 2 → col 30 ≠ 2 → col 4 ≠ 0 → col 23 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl210 hu a0
    let p1 := of_not_ne (fun hu => cl26 hu p0 a1)
    let p2 := fun hu => cl508 hu
    let p3 := fun hu => cl192 hu a0
    let p4 := of_not_ne (fun hu => cl18 a3 p3 hu)
    let p5 := fun hu => cl169 hu p4
    cl376 p1 a2 p2 a4 p5
  have cl532 : col 15 = 2 → col 4 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl510 hu
    let p1 := fun hu => cl286 a0 hu
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl158 hu p2
    let p4 := fun hu => cl193 hu a0
    let p5 := of_not_ne (fun hu => cl18 a1 hu p4)
    let p6 := fun hu => cl156 hu p5
    cl6 p3 p6 a2
  have cl533 : col 6 = 2 → col 30 = 1 → col 5 ≠ 1 → col 7 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl214 a0 hu
    let p1 := of_not_ne (fun hu => cl409 a1 hu p0)
    let p2 := fun hu => cl217 a0 hu
    cl411 p1 a3 a2 p2
  have cl534 : col 5 ≠ 1 → col 1 ≠ 2 → col 12 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl266 a2 hu
    let p1 := fun hu => cl365 hu
    let p2 := fun hu => cl528 hu a0 a1 a2
    let p3 := of_not_ne (fun hu => cl529 hu p2 a1 a2)
    let p4 := fun hu => cl316 hu p3
    let p5 := of_not_ne (fun hu => cl82 hu p1 p4)
    let p6 := fun hu => cl287 hu p5
    let p7 := fun hu => cl509 hu
    let p8 := of_not_ne (fun hu => cl66 p6 p7 hu)
    let p9 := fun hu => cl292 p8 hu
    let p10 := of_not_ne (fun hu => cl122 p0 hu p9)
    let p11 := of_not_ne (fun hu => cl527 hu a2)
    let p12 := fun hu => cl224 hu p11
    let p13 := fun hu => cl533 hu p10 a0 p12
    let p14 := fun hu => cl514 hu a2
    let p15 := fun hu => cl530 hu p13 p2 a0 p14
    let p16 := fun hu => cl353 p11 hu
    let p17 := fun hu => cl431 hu
    let p18 := of_not_ne (fun hu => cl142 p16 hu p17)
    let p19 := fun hu => cl240 hu p18
    let p20 := fun hu => cl367 hu
    let p21 := fun hu => cl349 hu p3
    let p22 := of_not_ne (fun hu => cl110 hu p20 p21)
    let p23 := fun hu => cl350 p22 hu
    let p24 := fun hu => cl524 hu p19 p23 a1
    let p25 := fun hu => cl260 a2 hu
    let p26 := fun hu => cl531 hu p13 p9 p24 p25
    let p27 := fun hu => cl532 hu p24 a1
    cl62 p15 p26 p27
  have cl535 : col 1 ≠ 2 → col 12 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl527 hu a1)
    let p1 := of_not_ne (fun hu => cl534 hu a0 a1)
    let p2 := fun hu => cl204 p1 hu
    let p3 := fun hu => cl23 hu p1
    let p4 := of_not_ne (fun hu => cl435 p0 p2 hu p3)
    let p5 := fun hu => cl223 p4 hu
    let p6 := fun hu => cl510 hu
    let p7 := fun hu => cl263 a1 hu
    let p8 := of_not_ne (fun hu => cl106 p7 p2 hu)
    let p9 := fun hu => cl340 p8 hu
    let p10 := of_not_ne (fun hu => cl114 hu p6 p9)
    let p11 := fun hu => cl284 hu p10
    let p12 := fun hu => cl201 p1 hu
    let p13 := of_not_ne (fun hu => cl62 p11 p12 hu)
    let p14 := of_not_ne (fun hu => cl532 p13 hu a0)
    let p15 := fun hu => cl353 p0 hu
    let p16 := fun hu => cl431 hu
    let p17 := of_not_ne (fun hu => cl142 p15 hu p16)
    let p18 := fun hu => cl240 hu p17
    let p19 := of_not_ne (fun hu => cl524 p14 p18 hu a0)
    let p20 := fun hu => cl350 hu p19
    let p21 := fun hu => cl367 hu
    let p22 := of_not_ne (fun hu => cl110 p20 p21 hu)
    let p23 := fun hu => cl349 p22 hu
    let p24 := of_not_ne (fun hu => cl529 p23 hu a0 a1)
    let p25 := fun hu => cl93 hu p24
    let p26 := fun hu => cl483 hu p5 p25
    let p27 := fun hu => cl207 p1 hu
    let p28 := fun hu => cl325 p24 hu
    cl138 p26 p27 p28
  have cl536 : col 5 = 1 → col 12 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl360 hu
    let p1 := fun hu => cl509 hu
    let p2 := fun hu => cl511 hu
    let p3 := of_not_ne (fun hu => cl535 hu a1)
    let p4 := fun hu => cl163 p3 hu
    let p5 := of_not_ne (fun hu => cl130 hu p2 p4)
    let p6 := fun hu => cl314 hu p5
    let p7 := fun hu => cl365 hu
    let p8 := of_not_ne (fun hu => cl82 p6 p7 hu)
    let p9 := fun hu => cl289 hu p8
    let p10 := of_not_ne (fun hu => cl66 hu p1 p9)
    let p11 := fun hu => cl227 hu p10
    let p12 := fun hu => cl362 hu
    let p13 := of_not_ne (fun hu => cl34 p11 p12 hu)
    let p14 := fun hu => cl232 p13 hu
    let p15 := of_not_ne (fun hu => cl70 p0 hu p14)
    let p16 := fun hu => cl294 p15 hu
    let p17 := of_not_ne (fun hu => cl527 hu a1)
    let p18 := fun hu => cl204 a0 hu
    let p19 := fun hu => cl23 hu a0
    let p20 := of_not_ne (fun hu => cl435 p17 p18 hu p19)
    let p21 := fun hu => cl223 p20 hu
    let p22 := fun hu => cl483 hu p21 p16
    let p23 := fun hu => cl207 a0 hu
    let p24 := of_not_ne (fun hu => cl138 p22 p23 hu)
    let p25 := fun hu => cl325 hu p24
    let p26 := of_not_ne (fun hu => cl90 hu p16 p25)
    let p27 := fun hu => cl302 hu p26
    let p28 := fun hu => cl266 a1 hu
    let p29 := fun hu => cl297 p15 hu
    let p30 := of_not_ne (fun hu => cl122 p28 p29 hu)
    let p31 := fun hu => cl310 hu p30
    let p32 := of_not_ne (fun hu => cl78 p27 hu p31)
    let p33 := fun hu => cl213 hu p32
    let p34 := fun hu => cl510 hu
    let p35 := fun hu => cl160 p3 hu
    let p36 := of_not_ne (fun hu => cl114 hu p34 p35)
    let p37 := fun hu => cl284 hu p36
    let p38 := fun hu => cl201 a0 hu
    let p39 := of_not_ne (fun hu => cl62 p37 p38 hu)
    let p40 := fun hu => cl211 hu p39
    let p41 := of_not_ne (fun hu => cl26 hu p33 p40)
    let p42 := fun hu => cl170 hu p41
    let p43 := fun hu => cl514 hu a1
    let p44 := fun hu => cl260 a1 hu
    let p45 := fun hu => cl306 p32 hu
    let p46 := of_not_ne (fun hu => cl94 p44 p45 hu)
    let p47 := fun hu => cl175 hu p46
    cl10 p42 p43 p47
  have cl537 : col 19 = 1 → col 12 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl510 hu
    let p1 := of_not_ne (fun hu => cl535 hu a1)
    let p2 := fun hu => cl160 p1 hu
    let p3 := of_not_ne (fun hu => cl114 hu p0 p2)
    let p4 := fun hu => cl284 hu p3
    let p5 := fun hu => cl163 p1 hu
    let p6 := fun hu => cl514 hu a1
    let p7 := fun hu => cl260 a1 hu
    let p8 := fun hu => cl306 a0 hu
    let p9 := of_not_ne (fun hu => cl94 p7 p8 hu)
    let p10 := fun hu => cl175 hu p9
    let p11 := of_not_ne (fun hu => cl10 hu p6 p10)
    let p12 := of_not_ne (fun hu => cl519 hu p5 p11)
    let p13 := fun hu => cl192 p12 hu
    let p14 := fun hu => cl170 p11 hu
    let p15 := fun hu => cl213 hu a0
    let p16 := of_not_ne (fun hu => cl26 p14 p15 hu)
    let p17 := fun hu => cl211 p16 hu
    cl62 p4 p13 p17
  have cl538 : col 15 = 1 → col 12 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl210 hu a0
    let p1 := fun hu => cl192 hu a0
    let p2 := of_not_ne (fun hu => cl535 hu a1)
    let p3 := fun hu => cl8 hu p2
    let p4 := fun hu => cl166 p2 hu
    let p5 := fun hu => cl388 hu p1 p3 p4
    let p6 := fun hu => cl493 hu p5 p1
    let p7 := fun hu => cl514 hu a1
    let p8 := of_not_ne (fun hu => cl10 p6 p7 hu)
    let p9 := fun hu => cl172 p8 hu
    let p10 := of_not_ne (fun hu => cl26 hu p0 p9)
    let p11 := fun hu => cl537 hu a1
    let p12 := fun hu => cl163 p2 hu
    let p13 := fun hu => cl242 hu a1
    let p14 := fun hu => cl260 a1 hu
    let p15 := of_not_ne (fun hu => cl391 hu p11 p12 p13 p14)
    let p16 := fun hu => cl310 hu p15
    let p17 := of_not_ne (fun hu => cl78 hu p11 p16)
    cl212 p10 p17
  have cl539 : col 12 = 0 → False := fun a0 =>
    let p0 := fun hu => cl536 hu a0
    let p1 := fun hu => cl510 hu
    let p2 := of_not_ne (fun hu => cl535 hu a0)
    let p3 := fun hu => cl160 p2 hu
    let p4 := of_not_ne (fun hu => cl114 hu p1 p3)
    let p5 := fun hu => cl284 hu p4
    let p6 := fun hu => cl538 hu a0
    let p7 := of_not_ne (fun hu => cl62 p5 p6 hu)
    let p8 := fun hu => cl202 hu p7
    let p9 := of_not_ne (fun hu => cl22 hu p0 p8)
    let p10 := fun hu => cl206 p9 hu
    let p11 := fun hu => cl537 hu a0
    let p12 := fun hu => cl163 p2 hu
    let p13 := fun hu => cl242 hu a0
    let p14 := fun hu => cl260 a0 hu
    let p15 := of_not_ne (fun hu => cl391 hu p11 p12 p13 p14)
    let p16 := fun hu => cl310 hu p15
    let p17 := of_not_ne (fun hu => cl78 hu p11 p16)
    let p18 := fun hu => cl212 hu p17
    let p19 := fun hu => cl211 hu p7
    let p20 := of_not_ne (fun hu => cl26 p18 hu p19)
    let p21 := fun hu => cl216 p20 hu
    let p22 := fun hu => cl302 p17 hu
    let p23 := fun hu => cl360 hu
    let p24 := fun hu => cl298 hu p15
    let p25 := of_not_ne (fun hu => cl70 p23 hu p24)
    let p26 := fun hu => cl294 p25 hu
    let p27 := of_not_ne (fun hu => cl90 p22 p26 hu)
    let p28 := fun hu => cl325 p27 hu
    cl138 p10 p21 p28
  have cl540 : col 12 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl539 hu
    let p1 := fun hu => cl508 hu
    cl50 p0 p1 a0
  have cl541 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl262 hu a0
    cl540 p0
  have cl542 : col 26 = 2 → False := fun a0 =>
    let p0 := fun hu => cl265 hu a0
    cl540 p0
  have cl543 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl268 hu a0
    cl540 p0
  have cl544 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl360 hu
    let p1 := fun hu => cl290 a0 hu
    let p2 := fun hu => cl543 hu
    let p3 := of_not_ne (fun hu => cl122 p1 hu p2)
    let p4 := fun hu => cl297 hu p3
    let p5 := fun hu => cl227 hu a0
    let p6 := fun hu => cl362 hu
    let p7 := of_not_ne (fun hu => cl34 p5 p6 hu)
    let p8 := fun hu => cl232 p7 hu
    cl70 p0 p4 p8
  have cl545 : col 16 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl544 hu
    let p1 := fun hu => cl509 hu
    cl66 p0 p1 a0
  have cl547 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl289 hu a0
    cl545 p0
  have cl549 : col 20 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl365 hu
    let p1 := fun hu => cl547 hu
    cl82 a0 p0 p1
  have cl550 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl314 hu a0
    cl549 p0
  have cl551 : col 32 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl550 hu
    let p1 := fun hu => cl511 hu
    cl130 p0 p1 a0
  have cl552 : col 1 = 2 → False := fun a0 =>
    let p0 := fun hu => cl163 a0 hu
    cl551 p0
  have cl553 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl349 a0 hu
    cl551 p0
  have cl554 : col 27 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl367 hu
    let p1 := fun hu => cl553 hu
    cl110 a0 p0 p1
  have cl555 : col 33 = 0 → False := fun a0 =>
    let p0 := fun hu => cl350 hu a0
    cl554 p0
  have cl556 : col 15 = 2 → False := fun a0 =>
    let p0 := fun hu => cl552 hu
    let p1 := of_not_ne (fun hu => cl532 a0 hu p0)
    let p2 := fun hu => cl555 hu
    let p3 := of_not_ne (fun hu => cl524 p1 hu p2 p0)
    let p4 := fun hu => cl240 p3 hu
    let p5 := fun hu => cl64 hu a0
    let p6 := fun hu => cl427 p5 hu
    let p7 := of_not_ne (fun hu => cl142 hu p4 p6)
    let p8 := fun hu => cl353 hu p7
    let p9 := fun hu => cl510 hu
    let p10 := fun hu => cl286 a0 hu
    let p11 := of_not_ne (fun hu => cl114 hu p9 p10)
    let p12 := fun hu => cl338 hu p11
    let p13 := fun hu => cl542 hu
    let p14 := of_not_ne (fun hu => cl106 p12 hu p13)
    let p15 := fun hu => cl342 p14 hu
    let p16 := fun hu => cl65 hu a0
    let p17 := of_not_ne (fun hu => cl490 p14 hu p16 p10)
    let p18 := fun hu => cl197 p17 hu
    let p19 := fun hu => cl219 hu p3
    let p20 := of_not_ne (fun hu => cl30 p18 p19 hu)
    let p21 := fun hu => cl226 p20 hu
    cl126 p8 p15 p21
  have cl557 : col 7 = 2 → col 23 = 0 → col 5 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl508 hu
    let p1 := fun hu => cl199 hu a0
    let p2 := of_not_ne (fun hu => cl22 hu a2 p1)
    let p3 := fun hu => cl203 p2 hu
    let p4 := fun hu => cl226 a0 hu
    cl408 a1 p0 p3 p4
  have cl558 : col 7 ≠ 2 → col 11 ≠ 2 → col 7 ≠ 1 → col 2 ≠ 1 → col 34 ≠ 0 → col 2 ≠ 0 → col 6 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => cl30 hu a2 a0)
    let p1 := fun hu => cl221 p0 hu
    let p2 := of_not_ne (fun hu => cl46 p1 hu a1)
    let p3 := fun hu => cl258 p2 hu
    let p4 := fun hu => cl197 hu p0
    let p5 := of_not_ne (fun hu => cl22 p4 a7 hu)
    let p6 := fun hu => cl208 p5 hu
    cl138 a4 p3 p6
  have cl559 : col 2 ≠ 1 → col 6 ≠ 2 → col 15 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl192 hu a2
    let p2 := fun hu => cl210 hu a2
    let p3 := of_not_ne (fun hu => cl26 hu p2 a1)
    let p4 := fun hu => cl170 hu p3
    let p5 := of_not_ne (fun hu => cl10 p4 a0 hu)
    let p6 := fun hu => cl169 p5 hu
    let p7 := of_not_ne (fun hu => cl18 hu p1 p6)
    let p8 := fun hu => cl155 hu p7
    let p9 := fun hu => cl552 hu
    let p10 := of_not_ne (fun hu => cl6 p8 hu p9)
    let p11 := fun hu => cl165 p10 hu
    let p12 := of_not_ne (fun hu => cl134 p0 p11 hu)
    let p13 := fun hu => cl194 p7 hu
    let p14 := of_not_ne (fun hu => cl442 p12 hu p13)
    let p15 := of_not_ne (fun hu => cl524 p7 hu p0 p9)
    let p16 := fun hu => cl39 hu p15
    let p17 := of_not_ne (fun hu => cl439 p14 p16 hu)
    let p18 := fun hu => cl184 p17 hu
    let p19 := fun hu => cl219 hu p15
    let p20 := fun hu => cl215 p3 hu
    let p21 := fun hu => cl201 hu a2
    let p22 := of_not_ne (fun hu => cl558 hu p18 p19 a0 p20 p4 a1 p21)
    let p23 := fun hu => cl557 p22 hu p21
    let p24 := fun hu => cl541 hu
    let p25 := of_not_ne (fun hu => cl94 p23 hu p24)
    let p26 := fun hu => cl240 p15 hu
    let p27 := fun hu => cl63 hu a2
    let p28 := fun hu => cl427 p27 hu
    let p29 := of_not_ne (fun hu => cl142 hu p26 p28)
    let p30 := fun hu => cl353 hu p29
    let p31 := fun hu => cl226 p22 hu
    let p32 := of_not_ne (fun hu => cl126 p30 hu p31)
    cl327 p25 p32
  have cl560 : col 4 = 0 → col 25 ≠ 0 → col 9 ≠ 0 → col 7 ≠ 2 → col 34 ≠ 0 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl552 hu
    let p2 := of_not_ne (fun hu => cl524 a0 hu p0 p1)
    let p3 := fun hu => cl219 hu p2
    let p4 := of_not_ne (fun hu => cl30 hu p3 a3)
    let p5 := fun hu => cl221 p4 hu
    let p6 := fun hu => cl155 hu a0
    let p7 := of_not_ne (fun hu => cl6 p6 hu p1)
    let p8 := fun hu => cl165 p7 hu
    let p9 := of_not_ne (fun hu => cl134 p0 p8 hu)
    let p10 := of_not_ne (fun hu => cl442 p9 hu a1)
    let p11 := of_not_ne (fun hu => cl439 p10 a2 hu)
    let p12 := fun hu => cl184 p11 hu
    let p13 := of_not_ne (fun hu => cl46 p5 hu p12)
    let p14 := fun hu => cl197 hu p4
    let p15 := of_not_ne (fun hu => cl22 p14 a5 hu)
    let p16 := fun hu => cl208 p15 hu
    let p17 := of_not_ne (fun hu => cl138 a4 hu p16)
    cl258 p13 p17
  have cl561 : col 6 ≠ 2 → col 15 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl210 hu a1
    let p1 := of_not_ne (fun hu => cl26 hu p0 a0)
    let p2 := fun hu => cl215 p1 hu
    let p3 := of_not_ne (fun hu => cl559 hu a0 a1)
    let p4 := fun hu => cl177 p3 hu
    let p5 := fun hu => cl63 hu a1
    let p6 := fun hu => cl427 p5 hu
    let p7 := of_not_ne (fun hu => cl142 hu p4 p6)
    let p8 := fun hu => cl239 hu p7
    let p9 := fun hu => cl335 hu p7
    let p10 := fun hu => cl543 hu
    let p11 := fun hu => cl508 hu
    let p12 := fun hu => cl13 p3 hu
    let p13 := of_not_ne (fun hu => cl376 p1 p10 p11 hu p12)
    let p14 := fun hu => cl201 hu a1
    let p15 := fun hu => cl557 hu p13 p14
    let p16 := fun hu => cl560 hu p9 p8 p15 p2 p14
    let p17 := fun hu => cl192 hu a1
    let p18 := of_not_ne (fun hu => cl18 p16 p17 hu)
    let p19 := fun hu => cl196 p18 hu
    let p20 := of_not_ne (fun hu => cl102 p9 hu p19)
    let p21 := fun hu => cl555 hu
    let p22 := fun hu => cl428 hu p21 p19
    let p23 := of_not_ne (fun hu => cl387 p20 p22 hu)
    let p24 := of_not_ne (fun hu => cl442 p23 hu p9)
    let p25 := fun hu => cl238 hu p24
    let p26 := of_not_ne (fun hu => cl38 p8 hu p25)
    let p27 := fun hu => cl219 hu p26
    let p28 := of_not_ne (fun hu => cl30 hu p27 p15)
    let p29 := fun hu => cl221 p28 hu
    let p30 := of_not_ne (fun hu => cl439 p24 p8 hu)
    let p31 := fun hu => cl184 p30 hu
    let p32 := of_not_ne (fun hu => cl46 p29 hu p31)
    let p33 := fun hu => cl258 p32 hu
    let p34 := fun hu => cl197 hu p28
    let p35 := of_not_ne (fun hu => cl22 p34 p14 hu)
    let p36 := fun hu => cl208 p35 hu
    cl138 p2 p33 p36
  have cl562 : col 18 = 2 → col 9 ≠ 0 → col 22 ≠ 1 → col 7 ≠ 2 → col 34 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl238 hu a0
    let p1 := of_not_ne (fun hu => cl38 a1 hu p0)
    let p2 := fun hu => cl219 hu p1
    let p3 := of_not_ne (fun hu => cl30 hu p2 a3)
    let p4 := fun hu => cl221 p3 hu
    let p5 := of_not_ne (fun hu => cl439 a0 a1 hu)
    let p6 := fun hu => cl184 p5 hu
    let p7 := fun hu => cl483 hu p6 a2
    let p8 := of_not_ne (fun hu => cl138 p7 hu a4)
    let p9 := fun hu => cl258 hu p8
    cl46 p4 p9 p6
  have cl563 : col 23 = 0 → col 15 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl173 hu a0
    let p2 := of_not_ne (fun hu => cl561 hu a1)
    let p3 := fun hu => cl172 hu p2
    let p4 := of_not_ne (fun hu => cl10 p1 hu p3)
    let p5 := fun hu => cl177 p4 hu
    let p6 := fun hu => cl63 hu a1
    let p7 := fun hu => cl427 p6 hu
    let p8 := of_not_ne (fun hu => cl142 hu p5 p7)
    let p9 := fun hu => cl239 hu p8
    let p10 := fun hu => cl305 hu a0
    let p11 := fun hu => cl214 p2 hu
    let p12 := of_not_ne (fun hu => cl78 p10 hu p11)
    let p13 := fun hu => cl303 p12 hu
    let p14 := fun hu => cl201 hu a1
    let p15 := fun hu => cl557 hu a0 p14
    let p16 := fun hu => cl217 p2 hu
    let p17 := fun hu => cl562 hu p9 p13 p15 p16
    let p18 := fun hu => cl335 hu p8
    let p19 := fun hu => cl442 hu p17 p18
    let p20 := of_not_ne (fun hu => cl134 p0 hu p19)
    let p21 := fun hu => cl165 hu p20
    let p22 := fun hu => cl552 hu
    let p23 := of_not_ne (fun hu => cl6 hu p21 p22)
    let p24 := fun hu => cl155 p23 hu
    let p25 := fun hu => cl192 hu a1
    let p26 := fun hu => cl333 hu p20
    let p27 := of_not_ne (fun hu => cl102 p18 p26 hu)
    let p28 := fun hu => cl196 hu p27
    cl18 p24 p25 p28
  have cl564 : col 15 = 1 → False := fun a0 =>
    let p0 := fun hu => cl361 hu
    let p1 := fun hu => cl563 hu a0
    let p2 := fun hu => cl508 hu
    let p3 := of_not_ne (fun hu => cl561 hu a0)
    let p4 := fun hu => cl214 p3 hu
    let p5 := fun hu => cl413 hu p1 p2 p4
    let p6 := fun hu => cl543 hu
    let p7 := of_not_ne (fun hu => cl122 p5 hu p6)
    let p8 := of_not_ne (fun hu => cl409 p7 hu p4)
    let p9 := fun hu => cl318 hu p8
    let p10 := fun hu => cl201 hu a0
    let p11 := fun hu => cl217 p3 hu
    let p12 := of_not_ne (fun hu => cl411 p8 hu p10 p11)
    let p13 := fun hu => cl541 hu
    let p14 := of_not_ne (fun hu => cl94 p1 hu p13)
    let p15 := fun hu => cl174 hu p14
    let p16 := fun hu => cl172 hu p3
    let p17 := of_not_ne (fun hu => cl10 hu p15 p16)
    let p18 := fun hu => cl167 p17 hu
    let p19 := of_not_ne (fun hu => cl471 p12 p18 p15 hu)
    let p20 := fun hu => cl256 p19 hu
    cl86 p0 p9 p20
  have cl565 : col 15 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl564 hu
    let p1 := fun hu => cl556 hu
    cl62 a0 p0 p1
  have cl566 : col 4 = 0 → False := fun a0 =>
    let p0 := fun hu => cl191 a0 hu
    cl565 p0
  have cl567 : col 5 = 0 → False := fun a0 =>
    let p0 := fun hu => cl200 a0 hu
    cl565 p0
  have cl568 : col 6 = 0 → False := fun a0 =>
    let p0 := fun hu => cl209 a0 hu
    cl565 p0
  have cl569 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl284 hu a0
    cl565 p0
  have cl570 : col 28 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl569 hu
    let p1 := fun hu => cl510 hu
    cl114 p0 p1 a0
  have cl571 : col 22 = 1 → col 5 ≠ 1 → col 2 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl567 hu
    let p1 := of_not_ne (fun hu => cl22 p0 a1 hu)
    let p2 := fun hu => cl208 p1 hu
    let p3 := of_not_ne (fun hu => cl411 a0 hu a1 p2)
    let p4 := fun hu => cl566 hu
    let p5 := fun hu => cl361 hu
    let p6 := fun hu => cl318 hu a0
    let p7 := of_not_ne (fun hu => cl86 p5 p6 hu)
    let p8 := fun hu => cl256 hu p7
    cl471 p3 p4 a2 p8
  have cl572 : col 19 ≠ 2 → col 22 ≠ 1 → col 23 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl409 hu a1 a0
    let p1 := fun hu => cl543 hu
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl508 hu
    cl413 p2 a2 p3 a0
  have cl573 : col 5 ≠ 1 → col 23 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl565 hu)
    let p1 := fun hu => cl541 hu
    let p2 := of_not_ne (fun hu => cl94 a1 hu p1)
    let p3 := fun hu => cl174 hu p2
    let p4 := fun hu => cl571 hu a0 p3
    let p5 := of_not_ne (fun hu => cl572 hu p4 a1)
    let p6 := fun hu => cl214 hu p5
    let p7 := fun hu => cl304 p5 hu
    cl530 p0 p6 p7 a0 p3
  have cl574 : col 23 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl361 hu
    let p1 := of_not_ne (fun hu => cl565 hu)
    let p2 := fun hu => cl541 hu
    let p3 := of_not_ne (fun hu => cl94 a0 hu p2)
    let p4 := fun hu => cl174 hu p3
    let p5 := of_not_ne (fun hu => cl540 hu)
    let p6 := of_not_ne (fun hu => cl573 hu a0)
    let p7 := fun hu => cl204 p6 hu
    let p8 := of_not_ne (fun hu => cl380 p5 a0 p7 hu)
    let p9 := fun hu => cl128 hu p8
    let p10 := fun hu => cl25 p6 hu
    let p11 := of_not_ne (fun hu => cl472 p1 p4 p9 hu p10)
    let p12 := fun hu => cl256 p11 hu
    let p13 := of_not_ne (fun hu => cl86 p0 hu p12)
    let p14 := fun hu => cl318 p13 hu
    let p15 := of_not_ne (fun hu => cl572 hu p14 a0)
    let p16 := fun hu => cl207 p6 hu
    let p17 := of_not_ne (fun hu => cl570 hu)
    let p18 := fun hu => cl485 hu p7 p17
    let p19 := of_not_ne (fun hu => cl138 hu p16 p18)
    let p20 := fun hu => cl323 hu p19
    let p21 := of_not_ne (fun hu => cl90 p20 p14 hu)
    cl304 p15 p21
  have cl576 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl173 a0 hu
    cl574 p0
  have cl577 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl305 a0 hu
    cl574 p0
  have cl578 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl326 hu a0
    cl574 p0
  have cl579 : col 22 ≠ 1 → col 5 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl566 hu
    let p2 := fun hu => cl556 hu
    let p3 := fun hu => cl576 hu
    let p4 := fun hu => cl577 hu
    let p5 := fun hu => cl207 a1 hu
    let p6 := fun hu => cl204 a1 hu
    let p7 := of_not_ne (fun hu => cl570 hu)
    let p8 := fun hu => cl485 hu p6 p7
    let p9 := of_not_ne (fun hu => cl138 hu p5 p8)
    let p10 := fun hu => cl323 hu p9
    let p11 := of_not_ne (fun hu => cl90 p10 a0 hu)
    let p12 := fun hu => cl304 hu p11
    let p13 := of_not_ne (fun hu => cl78 p4 hu p12)
    let p14 := fun hu => cl213 hu p13
    let p15 := fun hu => cl455 hu p2 p3 p14
    let p16 := of_not_ne (fun hu => cl18 p1 p15 hu)
    let p17 := fun hu => cl196 p16 hu
    let p18 := fun hu => cl428 hu p0 p17
    let p19 := of_not_ne (fun hu => cl483 p9 hu a0)
    let p20 := fun hu => cl223 hu p19
    let p21 := fun hu => cl578 hu
    let p22 := fun hu => cl25 a1 hu
    let p23 := of_not_ne (fun hu => cl476 p20 hu p6 p21 p22)
    let p24 := fun hu => cl218 p23 hu
    let p25 := fun hu => cl184 hu p19
    let p26 := fun hu => cl439 hu p24 p25
    let p27 := of_not_ne (fun hu => cl74 p18 hu p26)
    let p28 := fun hu => cl300 p27 hu
    let p29 := of_not_ne (fun hu => cl102 hu p28 p17)
    let p30 := fun hu => cl169 hu p16
    let p31 := of_not_ne (fun hu => cl10 p3 hu p30)
    let p32 := fun hu => cl177 p31 hu
    let p33 := fun hu => cl431 hu
    let p34 := of_not_ne (fun hu => cl142 hu p32 p33)
    cl335 p29 p34
  have cl580 : col 5 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl565 hu)
    let p1 := fun hu => cl578 hu
    let p2 := fun hu => cl361 hu
    let p3 := of_not_ne (fun hu => cl579 hu a0)
    let p4 := fun hu => cl318 hu p3
    let p5 := of_not_ne (fun hu => cl86 p2 p4 hu)
    let p6 := fun hu => cl256 hu p5
    let p7 := fun hu => cl25 a0 hu
    let p8 := of_not_ne (fun hu => cl472 p0 hu p1 p6 p7)
    let p9 := fun hu => cl568 hu
    let p10 := fun hu => cl577 hu
    let p11 := fun hu => cl303 hu p3
    let p12 := of_not_ne (fun hu => cl78 p10 p11 hu)
    let p13 := fun hu => cl214 hu p12
    let p14 := of_not_ne (fun hu => cl26 p9 hu p13)
    cl171 p8 p14
  have cl581 : col 5 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl567 hu
    let p1 := fun hu => cl580 hu
    cl22 p0 p1 a0
  have cl582 : col 7 = 2 → False := fun a0 =>
    let p0 := fun hu => cl199 hu a0
    cl581 p0
  have cl583 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl208 hu a0
    cl581 p0
  have cl584 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl580 hu
    let p1 := fun hu => cl583 hu
    let p2 := of_not_ne (fun hu => cl411 a0 hu p0 p1)
    let p3 := fun hu => cl566 hu
    let p4 := fun hu => cl361 hu
    let p5 := fun hu => cl318 hu a0
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl256 hu p6
    let p8 := of_not_ne (fun hu => cl471 p2 p3 hu p7)
    let p9 := fun hu => cl568 hu
    let p10 := fun hu => cl577 hu
    let p11 := fun hu => cl303 hu a0
    let p12 := of_not_ne (fun hu => cl78 p10 p11 hu)
    let p13 := fun hu => cl214 hu p12
    let p14 := of_not_ne (fun hu => cl26 p9 hu p13)
    cl171 p8 p14
  have cl585 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl566 hu
    let p2 := fun hu => cl168 a0 hu
    let p3 := of_not_ne (fun hu => cl18 p1 p2 hu)
    let p4 := fun hu => cl196 p3 hu
    let p5 := fun hu => cl428 hu p0 p4
    let p6 := fun hu => cl177 a0 hu
    let p7 := fun hu => cl431 hu
    let p8 := of_not_ne (fun hu => cl142 hu p6 p7)
    let p9 := fun hu => cl239 hu p8
    let p10 := fun hu => cl584 hu
    let p11 := fun hu => cl582 hu
    let p12 := fun hu => cl583 hu
    let p13 := fun hu => cl562 hu p9 p10 p11 p12
    let p14 := of_not_ne (fun hu => cl74 p5 hu p13)
    let p15 := fun hu => cl335 hu p8
    let p16 := of_not_ne (fun hu => cl102 p15 hu p4)
    cl300 p14 p16
  have cl586 : col 2 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl576 hu
    let p1 := fun hu => cl585 hu
    cl10 p0 p1 a0
  have cl587 : col 4 = 2 → False := fun a0 =>
    let p0 := fun hu => cl169 hu a0
    cl586 p0
  have cl588 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl172 hu a0
    cl586 p0
  have cl590 : col 22 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl555 hu
    let p1 := fun hu => cl585 hu
    let p2 := fun hu => cl552 hu
    let p3 := fun hu => cl588 hu
    let p4 := fun hu => cl587 hu
    let p5 := fun hu => cl576 hu
    let p6 := fun hu => cl580 hu
    let p7 := fun hu => cl582 hu
    cl525 a0 p0 p1 p2 p3 p4 p5 p6 p7
  have cl591 : col 6 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl568 hu
    let p1 := fun hu => cl588 hu
    cl26 p0 a0 p1
  have cl596 : col 19 = 2 → False := fun a0 =>
    let p0 := fun hu => cl304 a0 hu
    cl590 p0
  have cl598 : col 19 = 1 → False := fun a0 =>
    let p0 := fun hu => cl213 hu a0
    cl591 p0
  have cl602 : False := 
    let p0 := fun hu => cl577 hu
    let p1 := fun hu => cl598 hu
    let p2 := fun hu => cl596 hu
    cl78 p0 p1 p2
  exact cl602
