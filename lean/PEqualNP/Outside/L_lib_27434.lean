import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27434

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

end PEqualNP.Outside.L_lib_27434

open PEqualNP.Outside.L_lib_27434 in
theorem PEqualNP.Outside.L_lib_27434 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 17), (0, 19), (0, 22), (1, 6), (1, 18), (1, 21), (1, 35), (2, 11), (2, 21), (2, 25), (2, 35), (3, 9), (3, 10), (3, 15), (3, 26), (4, 16), (4, 20), (4, 24), (5, 24), (5, 30), (5, 33), (6, 17), (6, 29), (7, 8), (7, 11), (7, 21), (7, 27), (7, 34), (8, 11), (8, 16), (8, 19), (9, 16), (9, 20), (9, 23), (10, 22), (10, 24), (11, 12), (11, 14), (12, 25), (12, 30), (12, 33), (13, 17), (13, 31), (13, 33), (14, 20), (14, 31), (14, 33), (14, 34), (15, 16), (15, 17), (15, 22), (16, 24), (16, 33), (17, 18), (17, 28), (18, 31), (19, 20), (19, 23), (19, 32), (20, 26), (21, 29), (22, 32), (23, 24), (24, 26), (24, 32), (25, 27), (25, 34), (27, 29), (27, 30), (28, 29), (28, 30), (31, 35), (34, 35)] →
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
  let col : ℕ → Fin 3 := fun n => perm (col0 16) (col0 24) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 17), (0, 19), (0, 22), (1, 6), (1, 18), (1, 21), (1, 35), (2, 11), (2, 21), (2, 25), (2, 35), (3, 9), (3, 10), (3, 15), (3, 26), (4, 16), (4, 20), (4, 24), (5, 24), (5, 30), (5, 33), (6, 17), (6, 29), (7, 8), (7, 11), (7, 21), (7, 27), (7, 34), (8, 11), (8, 16), (8, 19), (9, 16), (9, 20), (9, 23), (10, 22), (10, 24), (11, 12), (11, 14), (12, 25), (12, 30), (12, 33), (13, 17), (13, 31), (13, 33), (14, 20), (14, 31), (14, 33), (14, 34), (15, 16), (15, 17), (15, 22), (16, 24), (16, 33), (17, 18), (17, 28), (18, 31), (19, 20), (19, 23), (19, 32), (20, 26), (21, 29), (22, 32), (23, 24), (24, 26), (24, 32), (25, 27), (25, 34), (27, 29), (27, 30), (28, 29), (28, 30), (31, 35), (34, 35)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 16) (col0 24) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 16 = 0 := perm_left (col0 16) (col0 24)
  have cv0 : col 24 = 1 := perm_right (col0 16) (col0 24) h_uv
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
  have e73 := (peel h).1
  have cl0 : col 16 ≠ 0 → False := fun h => h cu0
  have cl1 : col 24 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl8 : col 1 = 0 → col 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl12 : col 2 = 0 → col 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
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
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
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
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl148 : col 0 = 2 → col 4 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl149 : col 0 = 0 → col 17 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl153 : col 0 = 1 → col 19 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl155 : col 0 = 0 → col 22 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl156 : col 0 = 1 → col 22 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl158 : col 1 = 0 → col 6 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl159 : col 1 = 1 → col 6 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl160 : col 1 = 2 → col 6 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl161 : col 1 = 0 → col 18 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl163 : col 1 = 2 → col 18 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl164 : col 1 = 0 → col 21 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl165 : col 1 = 1 → col 21 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl166 : col 1 = 2 → col 21 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl167 : col 1 = 0 → col 35 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl168 : col 1 = 1 → col 35 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl169 : col 1 = 2 → col 35 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl170 : col 2 = 0 → col 11 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl171 : col 2 = 1 → col 11 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl172 : col 2 = 2 → col 11 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl173 : col 2 = 0 → col 21 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl174 : col 2 = 1 → col 21 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl175 : col 2 = 2 → col 21 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl176 : col 2 = 0 → col 25 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl177 : col 2 = 1 → col 25 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl178 : col 2 = 2 → col 25 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl179 : col 2 = 0 → col 35 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl180 : col 2 = 1 → col 35 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl181 : col 2 = 2 → col 35 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl184 : col 3 = 2 → col 9 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl185 : col 3 = 0 → col 10 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl189 : col 3 = 1 → col 15 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl193 : col 3 = 2 → col 26 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl194 : col 4 = 0 → col 16 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl199 : col 4 = 2 → col 20 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl201 : col 4 = 1 → col 24 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl204 : col 5 = 1 → col 24 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl206 : col 5 = 0 → col 30 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl211 : col 5 = 2 → col 33 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl213 : col 6 = 1 → col 17 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl214 : col 6 = 2 → col 17 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl215 : col 6 = 0 → col 29 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl217 : col 6 = 2 → col 29 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl218 : col 7 = 0 → col 8 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl219 : col 7 = 1 → col 8 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl220 : col 7 = 2 → col 8 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl221 : col 7 = 0 → col 11 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl222 : col 7 = 1 → col 11 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl223 : col 7 = 2 → col 11 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl224 : col 7 = 0 → col 21 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl225 : col 7 = 1 → col 21 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl226 : col 7 = 2 → col 21 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl227 : col 7 = 0 → col 27 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl228 : col 7 = 1 → col 27 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl229 : col 7 = 2 → col 27 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl230 : col 7 = 0 → col 34 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl231 : col 7 = 1 → col 34 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl232 : col 7 = 2 → col 34 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl234 : col 8 = 1 → col 11 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl235 : col 8 = 2 → col 11 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl236 : col 8 = 0 → col 16 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl241 : col 8 = 2 → col 19 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl242 : col 9 = 0 → col 16 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl246 : col 9 = 1 → col 20 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl250 : col 9 = 2 → col 23 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl253 : col 10 = 2 → col 22 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl255 : col 10 = 1 → col 24 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl257 : col 11 = 0 → col 12 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl258 : col 11 = 1 → col 12 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl259 : col 11 = 2 → col 12 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl260 : col 11 = 0 → col 14 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl261 : col 11 = 1 → col 14 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl262 : col 11 = 2 → col 14 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl263 : col 12 = 0 → col 25 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl264 : col 12 = 1 → col 25 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl265 : col 12 = 2 → col 25 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl266 : col 12 = 0 → col 30 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl267 : col 12 = 1 → col 30 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl268 : col 12 = 2 → col 30 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl270 : col 12 = 1 → col 33 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl271 : col 12 = 2 → col 33 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl272 : col 13 = 0 → col 17 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl273 : col 13 = 1 → col 17 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl274 : col 13 = 2 → col 17 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl275 : col 13 = 0 → col 31 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl276 : col 13 = 1 → col 31 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl279 : col 13 = 1 → col 33 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl280 : col 13 = 2 → col 33 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl281 : col 14 = 0 → col 20 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl284 : col 14 = 0 → col 31 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl285 : col 14 = 1 → col 31 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl286 : col 14 = 2 → col 31 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl288 : col 14 = 1 → col 33 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl289 : col 14 = 2 → col 33 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl291 : col 14 = 1 → col 34 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl292 : col 14 = 2 → col 34 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl293 : col 15 = 0 → col 16 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl298 : col 15 = 2 → col 17 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl300 : col 15 = 1 → col 22 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl301 : col 15 = 2 → col 22 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl305 : col 16 = 0 → col 33 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl309 : col 17 = 1 → col 18 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl310 : col 17 = 2 → col 18 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl312 : col 17 = 1 → col 28 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl314 : col 18 = 0 → col 31 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl315 : col 18 = 1 → col 31 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl316 : col 18 = 2 → col 31 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl317 : col 19 = 0 → col 20 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl318 : col 19 = 1 → col 20 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl320 : col 19 = 0 → col 23 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl325 : col 19 = 2 → col 32 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl326 : col 20 = 0 → col 26 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl329 : col 21 = 0 → col 29 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl330 : col 21 = 1 → col 29 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl331 : col 21 = 2 → col 29 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl332 : col 22 = 0 → col 32 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl336 : col 23 = 1 → col 24 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl339 : col 24 = 1 → col 26 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl342 : col 24 = 1 → col 32 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl344 : col 25 = 0 → col 27 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl345 : col 25 = 1 → col 27 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl346 : col 25 = 2 → col 27 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl347 : col 25 = 0 → col 34 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl348 : col 25 = 1 → col 34 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl349 : col 25 = 2 → col 34 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl350 : col 27 = 0 → col 29 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl351 : col 27 = 1 → col 29 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl352 : col 27 = 2 → col 29 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl354 : col 27 = 1 → col 30 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl355 : col 27 = 2 → col 30 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl356 : col 28 = 0 → col 29 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl358 : col 28 = 2 → col 29 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl359 : col 28 = 0 → col 30 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl361 : col 28 = 2 → col 30 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl363 : col 31 = 1 → col 35 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl364 : col 31 = 2 → col 35 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl365 : col 34 = 0 → col 35 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl366 : col 34 = 1 → col 35 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl367 : col 34 = 2 → col 35 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl372 : col 4 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl194 a0 p0
  have cl373 : col 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl201 a0 p0
  have cl374 : col 4 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl372 hu
    let p1 := fun hu => cl373 hu
    cl18 p0 p1 a0
  have cl375 : col 0 = 2 → False := fun a0 =>
    let p0 := fun hu => cl148 a0 hu
    cl374 p0
  have cl376 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl199 hu a0
    cl374 p0
  have cl377 : col 5 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl204 a0 p0
  have cl378 : col 8 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl236 a0 p0
  have cl379 : col 9 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl242 a0 p0
  have cl380 : col 10 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl255 a0 p0
  have cl381 : col 15 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl293 a0 p0
  have cl382 : col 33 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl305 p0 a0
  have cl383 : col 23 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl336 a0 p0
  have cl384 : col 26 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl339 p0 a0
  have cl385 : col 32 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl342 p0 a0
  have cl386 : col 29 = 2 → col 21 ≠ 0 → col 17 ≠ 0 → col 18 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl331 hu a0
    let p1 := of_not_ne (fun hu => cl86 a1 hu p0)
    let p2 := fun hu => cl165 hu p1
    let p3 := of_not_ne (fun hu => cl6 hu p2 a4)
    let p4 := fun hu => cl158 p3 hu
    let p5 := fun hu => cl217 hu a0
    let p6 := of_not_ne (fun hu => cl26 p4 hu p5)
    let p7 := fun hu => cl213 p6 hu
    let p8 := fun hu => cl161 p3 hu
    let p9 := of_not_ne (fun hu => cl74 p8 a3 hu)
    let p10 := fun hu => cl310 hu p9
    cl70 a2 p7 p10
  have cl387 : col 30 = 2 → col 29 ≠ 2 → col 27 ≠ 0 → col 17 ≠ 0 → col 18 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl355 hu a0
    let p1 := of_not_ne (fun hu => cl110 a2 hu p0)
    let p2 := fun hu => cl351 p1 hu
    let p3 := of_not_ne (fun hu => cl118 hu p2 a1)
    let p4 := fun hu => cl356 hu p3
    let p5 := fun hu => cl361 hu a0
    let p6 := of_not_ne (fun hu => cl114 p4 hu p5)
    let p7 := fun hu => cl312 hu p6
    let p8 := of_not_ne (fun hu => cl70 a3 p7 hu)
    let p9 := fun hu => cl310 p8 hu
    let p10 := of_not_ne (fun hu => cl74 hu a4 p9)
    let p11 := fun hu => cl161 hu p10
    let p12 := fun hu => cl215 hu p3
    let p13 := fun hu => cl214 hu p8
    let p14 := of_not_ne (fun hu => cl26 p12 hu p13)
    let p15 := fun hu => cl159 hu p14
    cl6 p11 p15 a5
  have cl388 : col 33 = 2 → col 34 = 1 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl377 hu
    let p1 := fun hu => cl211 hu a0
    let p2 := of_not_ne (fun hu => cl22 hu p0 p1)
    let p3 := fun hu => cl206 p2 hu
    let p4 := fun hu => cl231 hu a1
    let p5 := fun hu => cl291 hu a1
    let p6 := fun hu => cl289 hu a0
    let p7 := of_not_ne (fun hu => cl58 hu p5 p6)
    let p8 := fun hu => cl260 hu p7
    let p9 := fun hu => cl378 hu
    let p10 := fun hu => cl383 hu
    let p11 := fun hu => cl379 hu
    let p12 := fun hu => cl281 p7 hu
    let p13 := fun hu => cl376 hu
    let p14 := of_not_ne (fun hu => cl82 p12 hu p13)
    let p15 := fun hu => cl246 hu p14
    let p16 := of_not_ne (fun hu => cl38 p11 p15 hu)
    let p17 := fun hu => cl250 p16 hu
    let p18 := of_not_ne (fun hu => cl94 hu p10 p17)
    let p19 := fun hu => cl320 hu p18
    let p20 := fun hu => cl318 hu p14
    let p21 := of_not_ne (fun hu => cl78 p19 p20 hu)
    let p22 := fun hu => cl241 hu p21
    let p23 := of_not_ne (fun hu => cl34 p9 hu p22)
    let p24 := fun hu => cl234 p23 hu
    let p25 := of_not_ne (fun hu => cl46 p8 p24 hu)
    let p26 := fun hu => cl223 hu p25
    let p27 := of_not_ne (fun hu => cl30 hu p4 p26)
    let p28 := fun hu => cl224 p27 hu
    let p29 := fun hu => cl284 p7 hu
    let p30 := fun hu => cl364 hu a2
    let p31 := of_not_ne (fun hu => cl126 p29 hu p30)
    let p32 := fun hu => cl276 hu p31
    let p33 := fun hu => cl280 hu a0
    let p34 := of_not_ne (fun hu => cl54 hu p32 p33)
    let p35 := fun hu => cl272 p34 hu
    let p36 := fun hu => cl315 hu p31
    let p37 := fun hu => cl169 hu a2
    let p38 := fun hu => cl386 hu p28 p35 p36 p37
    let p39 := fun hu => cl227 p27 hu
    let p40 := fun hu => cl387 hu p38 p39 p35 p36 p37
    let p41 := of_not_ne (fun hu => cl122 p3 hu p40)
    let p42 := fun hu => cl267 hu p41
    let p43 := fun hu => cl271 hu a0
    let p44 := of_not_ne (fun hu => cl50 hu p42 p43)
    let p45 := fun hu => cl263 p44 hu
    let p46 := fun hu => cl348 hu a1
    let p47 := fun hu => cl354 hu p41
    let p48 := of_not_ne (fun hu => cl110 p39 p47 hu)
    let p49 := fun hu => cl346 hu p48
    cl102 p45 p46 p49
  have cl389 : col 25 = 0 → col 11 ≠ 0 → col 12 ≠ 1 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl176 hu a0
    let p1 := of_not_ne (fun hu => cl10 p0 hu a3)
    let p2 := fun hu => cl171 p1 hu
    let p3 := fun hu => cl263 hu a0
    let p4 := of_not_ne (fun hu => cl50 p3 a2 hu)
    let p5 := fun hu => cl259 hu p4
    cl46 a1 p2 p5
  have cl391 : col 7 = 2 → col 21 ≠ 0 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl226 a0 hu
    let p1 := of_not_ne (fun hu => cl86 a1 hu p0)
    let p2 := fun hu => cl174 hu p1
    let p3 := of_not_ne (fun hu => cl10 hu p2 a2)
    let p4 := fun hu => cl378 hu
    let p5 := fun hu => cl220 a0 hu
    let p6 := of_not_ne (fun hu => cl34 p4 hu p5)
    let p7 := fun hu => cl234 p6 hu
    let p8 := fun hu => cl223 a0 hu
    let p9 := of_not_ne (fun hu => cl46 hu p7 p8)
    cl170 p3 p9
  have cl392 : col 19 = 0 → False := fun a0 =>
    let p0 := fun hu => cl379 hu
    let p1 := fun hu => cl317 a0 hu
    let p2 := fun hu => cl376 hu
    let p3 := of_not_ne (fun hu => cl82 p1 hu p2)
    let p4 := fun hu => cl246 hu p3
    let p5 := fun hu => cl320 a0 hu
    let p6 := fun hu => cl383 hu
    let p7 := of_not_ne (fun hu => cl94 p5 p6 hu)
    let p8 := fun hu => cl250 hu p7
    cl38 p0 p4 p8
  have cl393 : col 18 ≠ 1 → col 17 ≠ 0 → col 30 = 2 → col 27 ≠ 0 → col 21 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl386 hu a4 a1 a0 a5
    cl387 a2 p0 a3 a1 a0 a5
  have cl394 : col 17 ≠ 0 → col 7 = 0 → col 35 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl382 hu
    let p1 := fun hu => cl230 a1 hu
    let p2 := fun hu => cl367 hu a2
    let p3 := of_not_ne (fun hu => cl138 p1 hu p2)
    let p4 := fun hu => cl388 hu p3 a2
    let p5 := of_not_ne (fun hu => cl134 p0 hu p4)
    let p6 := fun hu => cl270 hu p5
    let p7 := fun hu => cl221 a1 hu
    let p8 := fun hu => cl181 hu a2
    let p9 := fun hu => cl389 hu p7 p6 p8
    let p10 := fun hu => cl348 hu p3
    let p11 := of_not_ne (fun hu => cl102 p9 p10 hu)
    let p12 := fun hu => cl265 hu p11
    let p13 := of_not_ne (fun hu => cl50 hu p6 p12)
    let p14 := fun hu => cl266 p13 hu
    let p15 := fun hu => cl227 a1 hu
    let p16 := fun hu => cl346 p11 hu
    let p17 := of_not_ne (fun hu => cl110 p15 hu p16)
    let p18 := fun hu => cl354 p17 hu
    let p19 := of_not_ne (fun hu => cl122 p14 p18 hu)
    let p20 := fun hu => cl224 a1 hu
    let p21 := fun hu => cl169 hu a2
    let p22 := of_not_ne (fun hu => cl393 hu a0 p19 p15 p20 p21)
    let p23 := fun hu => cl315 p22 hu
    let p24 := fun hu => cl364 hu a2
    let p25 := of_not_ne (fun hu => cl126 hu p23 p24)
    let p26 := fun hu => cl275 hu p25
    let p27 := fun hu => cl279 hu p5
    let p28 := fun hu => cl309 hu p22
    let p29 := of_not_ne (fun hu => cl70 a0 p28 hu)
    let p30 := fun hu => cl274 hu p29
    cl54 p26 p27 p30
  have cl395 : col 7 = 0 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl379 hu
    let p1 := fun hu => cl230 a0 hu
    let p2 := fun hu => cl367 hu a1
    let p3 := of_not_ne (fun hu => cl138 p1 hu p2)
    let p4 := fun hu => cl291 hu p3
    let p5 := fun hu => cl221 a0 hu
    let p6 := fun hu => cl218 a0 hu
    let p7 := fun hu => cl392 hu
    let p8 := of_not_ne (fun hu => cl394 hu a0 a1)
    let p9 := fun hu => cl149 hu p8
    let p10 := fun hu => cl375 hu
    let p11 := of_not_ne (fun hu => cl2 p9 hu p10)
    let p12 := fun hu => cl153 p11 hu
    let p13 := of_not_ne (fun hu => cl78 p7 p12 hu)
    let p14 := fun hu => cl241 hu p13
    let p15 := of_not_ne (fun hu => cl34 p6 hu p14)
    let p16 := fun hu => cl234 p15 hu
    let p17 := of_not_ne (fun hu => cl46 p5 p16 hu)
    let p18 := fun hu => cl262 p17 hu
    let p19 := of_not_ne (fun hu => cl58 hu p4 p18)
    let p20 := fun hu => cl281 p19 hu
    let p21 := fun hu => cl376 hu
    let p22 := of_not_ne (fun hu => cl82 p20 hu p21)
    let p23 := fun hu => cl246 hu p22
    let p24 := fun hu => cl380 hu
    let p25 := fun hu => cl385 hu
    let p26 := fun hu => cl325 p13 hu
    let p27 := of_not_ne (fun hu => cl130 hu p25 p26)
    let p28 := fun hu => cl332 hu p27
    let p29 := fun hu => cl156 p11 hu
    let p30 := of_not_ne (fun hu => cl90 p28 p29 hu)
    let p31 := fun hu => cl253 hu p30
    let p32 := of_not_ne (fun hu => cl42 hu p24 p31)
    let p33 := fun hu => cl185 hu p32
    let p34 := fun hu => cl381 hu
    let p35 := fun hu => cl301 hu p30
    let p36 := of_not_ne (fun hu => cl62 p34 hu p35)
    let p37 := fun hu => cl189 hu p36
    let p38 := of_not_ne (fun hu => cl14 p33 p37 hu)
    let p39 := fun hu => cl184 p38 hu
    cl38 p0 p23 p39
  have cl396 : col 3 = 2 → False := fun a0 =>
    let p0 := fun hu => cl384 hu
    let p1 := fun hu => cl193 a0 hu
    let p2 := of_not_ne (fun hu => cl106 hu p0 p1)
    let p3 := fun hu => cl326 hu p2
    let p4 := fun hu => cl379 hu
    let p5 := fun hu => cl184 a0 hu
    let p6 := of_not_ne (fun hu => cl38 p4 hu p5)
    let p7 := fun hu => cl246 p6 hu
    let p8 := fun hu => cl376 hu
    cl82 p3 p7 p8
  have cl397 : col 22 = 2 → False := fun a0 =>
    let p0 := fun hu => cl380 hu
    let p1 := fun hu => cl253 hu a0
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl185 hu p2
    let p4 := fun hu => cl381 hu
    let p5 := fun hu => cl301 hu a0
    let p6 := of_not_ne (fun hu => cl62 p4 hu p5)
    let p7 := fun hu => cl189 hu p6
    let p8 := fun hu => cl396 hu
    cl14 p3 p7 p8
  have cl398 : col 0 = 1 → False := fun a0 =>
    let p0 := fun hu => cl156 a0 hu
    let p1 := fun hu => cl397 hu
    let p2 := of_not_ne (fun hu => cl90 hu p0 p1)
    let p3 := fun hu => cl332 p2 hu
    let p4 := fun hu => cl385 hu
    let p5 := fun hu => cl392 hu
    let p6 := fun hu => cl153 a0 hu
    let p7 := of_not_ne (fun hu => cl78 p5 p6 hu)
    let p8 := fun hu => cl325 p7 hu
    cl130 p3 p4 p8
  have cl399 : col 0 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl398 hu
    let p1 := fun hu => cl375 hu
    cl2 a0 p0 p1
  have cl400 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl149 hu a0
    cl399 p0
  have cl401 : col 22 = 0 → False := fun a0 =>
    let p0 := fun hu => cl155 hu a0
    cl399 p0
  have cl402 : col 22 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl401 hu
    let p1 := fun hu => cl397 hu
    cl90 p0 a0 p1
  have cl403 : col 15 = 1 → False := fun a0 =>
    let p0 := fun hu => cl300 a0 hu
    cl402 p0
  have cl404 : col 15 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl381 hu
    let p1 := fun hu => cl403 hu
    cl62 p0 p1 a0
  have cl405 : col 17 = 2 → False := fun a0 =>
    let p0 := fun hu => cl298 hu a0
    cl404 p0
  have cl406 : col 17 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl400 hu
    let p1 := fun hu => cl405 hu
    cl70 p0 a0 p1
  have cl407 : col 6 = 1 → False := fun a0 =>
    let p0 := fun hu => cl213 a0 hu
    cl406 p0
  have cl408 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl273 a0 hu
    cl406 p0
  have cl409 : col 18 = 1 → False := fun a0 =>
    let p0 := fun hu => cl309 hu a0
    cl406 p0
  have cl410 : col 28 = 1 → False := fun a0 =>
    let p0 := fun hu => cl312 hu a0
    cl406 p0
  have cl411 : col 12 = 2 → col 29 ≠ 0 → col 27 ≠ 2 → col 25 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl265 a0 hu
    let p1 := of_not_ne (fun hu => cl102 hu a3 p0)
    let p2 := fun hu => cl344 p1 hu
    let p3 := of_not_ne (fun hu => cl110 p2 hu a2)
    let p4 := fun hu => cl354 p3 hu
    let p5 := fun hu => cl268 a0 hu
    let p6 := of_not_ne (fun hu => cl122 hu p4 p5)
    let p7 := fun hu => cl359 hu p6
    let p8 := fun hu => cl410 hu
    let p9 := fun hu => cl351 p3 hu
    let p10 := of_not_ne (fun hu => cl118 a1 p9 hu)
    let p11 := fun hu => cl358 hu p10
    cl114 p7 p8 p11
  have cl412 : col 33 = 2 → col 14 ≠ 0 → col 31 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl408 hu
    let p1 := fun hu => cl280 hu a0
    let p2 := of_not_ne (fun hu => cl54 hu p0 p1)
    let p3 := fun hu => cl275 p2 hu
    let p4 := fun hu => cl289 hu a0
    let p5 := of_not_ne (fun hu => cl58 a1 hu p4)
    let p6 := fun hu => cl285 p5 hu
    cl126 p3 p6 a2
  have cl413 : col 11 = 0 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl221 hu a0
    let p1 := fun hu => cl170 hu a0
    let p2 := fun hu => cl181 hu a1
    let p3 := of_not_ne (fun hu => cl10 p1 hu p2)
    let p4 := fun hu => cl177 p3 hu
    let p5 := fun hu => cl257 a0 hu
    let p6 := fun hu => cl382 hu
    let p7 := fun hu => cl260 a0 hu
    let p8 := fun hu => cl364 hu a1
    let p9 := fun hu => cl412 hu p7 p8
    let p10 := of_not_ne (fun hu => cl134 p6 hu p9)
    let p11 := fun hu => cl270 hu p10
    let p12 := of_not_ne (fun hu => cl50 p5 p11 hu)
    let p13 := fun hu => cl265 p12 hu
    let p14 := of_not_ne (fun hu => cl102 hu p4 p13)
    let p15 := fun hu => cl347 p14 hu
    let p16 := fun hu => cl367 hu a1
    let p17 := of_not_ne (fun hu => cl138 p15 hu p16)
    let p18 := fun hu => cl231 hu p17
    let p19 := of_not_ne (fun hu => cl30 p0 p18 hu)
    let p20 := of_not_ne (fun hu => cl391 p19 hu p2)
    let p21 := fun hu => cl229 p19 hu
    let p22 := of_not_ne (fun hu => cl411 p12 hu p21 p4)
    cl329 p20 p22
  have cl414 : col 11 = 1 → col 7 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl222 hu a0
    let p1 := of_not_ne (fun hu => cl30 a1 p0 hu)
    let p2 := fun hu => cl378 hu
    let p3 := fun hu => cl234 hu a0
    let p4 := of_not_ne (fun hu => cl34 p2 p3 hu)
    cl220 p1 p4
  have cl415 : col 35 = 2 → False := fun a0 =>
    let p0 := fun hu => cl395 hu a0
    let p1 := fun hu => cl413 hu a0
    let p2 := fun hu => cl414 hu p0
    let p3 := of_not_ne (fun hu => cl46 p1 p2 hu)
    let p4 := fun hu => cl223 hu p3
    let p5 := of_not_ne (fun hu => cl30 p0 hu p4)
    let p6 := fun hu => cl378 hu
    let p7 := fun hu => cl235 hu p3
    let p8 := of_not_ne (fun hu => cl34 p6 hu p7)
    cl219 p5 p8
  have cl416 : col 7 ≠ 0 → col 7 ≠ 2 → col 11 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl378 hu
    let p1 := of_not_ne (fun hu => cl30 a0 hu a1)
    let p2 := fun hu => cl219 p1 hu
    let p3 := of_not_ne (fun hu => cl34 p0 p2 hu)
    let p4 := fun hu => cl222 p1 hu
    let p5 := of_not_ne (fun hu => cl46 a2 p4 hu)
    cl235 p3 p5
  have cl417 : col 2 = 0 → col 1 ≠ 0 → col 25 ≠ 2 → col 7 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl407 hu
    let p1 := fun hu => cl179 a0 hu
    let p2 := fun hu => cl395 a3 hu
    let p3 := of_not_ne (fun hu => cl142 p1 hu p2)
    let p4 := fun hu => cl168 hu p3
    let p5 := of_not_ne (fun hu => cl6 a1 p4 hu)
    let p6 := fun hu => cl160 p5 hu
    let p7 := of_not_ne (fun hu => cl26 hu p0 p6)
    let p8 := fun hu => cl215 p7 hu
    let p9 := fun hu => cl173 a0 hu
    let p10 := fun hu => cl166 p5 hu
    let p11 := of_not_ne (fun hu => cl86 p9 hu p10)
    let p12 := fun hu => cl330 p11 hu
    let p13 := fun hu => cl227 a3 hu
    let p14 := fun hu => cl176 a0 hu
    let p15 := of_not_ne (fun hu => cl102 p14 hu a2)
    let p16 := fun hu => cl345 p15 hu
    let p17 := of_not_ne (fun hu => cl110 p13 p16 hu)
    let p18 := fun hu => cl352 p17 hu
    cl118 p8 p12 p18
  have cl418 : col 14 ≠ 0 → col 11 = 2 → col 7 = 0 → col 11 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl409 hu
    let p1 := fun hu => cl382 hu
    let p2 := fun hu => cl262 a1 hu
    let p3 := of_not_ne (fun hu => cl58 a0 hu p2)
    let p4 := fun hu => cl288 p3 hu
    let p5 := of_not_ne (fun hu => cl134 p1 p4 hu)
    let p6 := of_not_ne (fun hu => cl412 p5 a0 hu)
    let p7 := fun hu => cl316 hu p6
    let p8 := of_not_ne (fun hu => cl74 hu p0 p7)
    let p9 := fun hu => cl161 hu p8
    let p10 := fun hu => cl230 a2 hu
    let p11 := fun hu => cl291 p3 hu
    let p12 := of_not_ne (fun hu => cl138 p10 p11 hu)
    let p13 := fun hu => cl349 hu p12
    let p14 := fun hu => cl417 hu p9 p13 a2
    let p15 := fun hu => cl172 hu a1
    let p16 := of_not_ne (fun hu => cl10 p14 hu p15)
    let p17 := fun hu => cl177 p16 hu
    let p18 := of_not_ne (fun hu => cl102 hu p17 p13)
    let p19 := of_not_ne (fun hu => cl389 p18 a3 hu p15)
    let p20 := fun hu => cl377 hu
    let p21 := fun hu => cl211 hu p5
    let p22 := of_not_ne (fun hu => cl22 hu p20 p21)
    let p23 := fun hu => cl206 p22 hu
    let p24 := fun hu => cl224 a2 hu
    let p25 := fun hu => cl174 p16 hu
    let p26 := of_not_ne (fun hu => cl86 p24 p25 hu)
    let p27 := fun hu => cl331 p26 hu
    let p28 := fun hu => cl227 a2 hu
    let p29 := fun hu => cl400 hu
    let p30 := fun hu => cl166 hu p26
    let p31 := fun hu => cl387 hu p27 p28 p29 p0 p30
    let p32 := of_not_ne (fun hu => cl122 p23 hu p31)
    cl267 p19 p32
  have cl419 : col 12 = 1 → col 30 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl267 a0 hu
    let p1 := of_not_ne (fun hu => cl122 hu p0 a1)
    let p2 := fun hu => cl206 hu p1
    let p3 := fun hu => cl377 hu
    let p4 := fun hu => cl382 hu
    let p5 := fun hu => cl270 a0 hu
    let p6 := of_not_ne (fun hu => cl134 p4 p5 hu)
    let p7 := fun hu => cl211 hu p6
    cl22 p2 p3 p7
  have cl420 : col 2 = 1 → col 11 = 2 → col 7 = 0 → col 11 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl227 a2 hu
    let p1 := fun hu => cl224 a2 hu
    let p2 := fun hu => cl174 a0 hu
    let p3 := of_not_ne (fun hu => cl86 p1 p2 hu)
    let p4 := fun hu => cl331 p3 hu
    let p5 := fun hu => cl400 hu
    let p6 := fun hu => cl409 hu
    let p7 := fun hu => cl166 hu p3
    let p8 := fun hu => cl387 hu p4 p0 p5 p6 p7
    let p9 := fun hu => cl419 hu p8
    let p10 := fun hu => cl259 a1 hu
    let p11 := of_not_ne (fun hu => cl50 hu p9 p10)
    let p12 := fun hu => cl266 p11 hu
    let p13 := of_not_ne (fun hu => cl122 p12 hu p8)
    let p14 := fun hu => cl354 hu p13
    let p15 := fun hu => cl263 p11 hu
    let p16 := fun hu => cl177 a0 hu
    let p17 := of_not_ne (fun hu => cl102 p15 p16 hu)
    let p18 := fun hu => cl346 p17 hu
    cl110 p0 p14 p18
  have cl421 : col 11 = 2 → col 7 = 0 → col 11 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl420 hu a0 a1 a2
    let p1 := fun hu => cl172 hu a0
    let p2 := of_not_ne (fun hu => cl10 hu p0 p1)
    let p3 := fun hu => cl230 a1 hu
    let p4 := fun hu => cl179 p2 hu
    let p5 := fun hu => cl395 a1 hu
    let p6 := of_not_ne (fun hu => cl142 p4 hu p5)
    let p7 := fun hu => cl366 hu p6
    let p8 := of_not_ne (fun hu => cl138 p3 p7 hu)
    let p9 := fun hu => cl349 hu p8
    let p10 := of_not_ne (fun hu => cl417 p2 hu p9 a1)
    let p11 := fun hu => cl409 hu
    let p12 := of_not_ne (fun hu => cl418 hu a0 a1 a2)
    let p13 := fun hu => cl284 p12 hu
    let p14 := fun hu => cl363 hu p6
    let p15 := of_not_ne (fun hu => cl126 p13 p14 hu)
    let p16 := fun hu => cl316 hu p15
    let p17 := of_not_ne (fun hu => cl74 hu p11 p16)
    cl161 p10 p17
  have cl422 : col 7 = 0 → col 11 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl230 a0 hu
    let p1 := fun hu => cl392 hu
    let p2 := fun hu => cl218 a0 hu
    let p3 := fun hu => cl421 hu a0 a1
    let p4 := of_not_ne (fun hu => cl46 a1 hu p3)
    let p5 := fun hu => cl234 hu p4
    let p6 := of_not_ne (fun hu => cl34 p2 p5 hu)
    let p7 := fun hu => cl241 p6 hu
    let p8 := of_not_ne (fun hu => cl78 p1 hu p7)
    let p9 := fun hu => cl318 p8 hu
    let p10 := fun hu => cl376 hu
    let p11 := of_not_ne (fun hu => cl82 hu p9 p10)
    let p12 := fun hu => cl281 hu p11
    let p13 := fun hu => cl261 p4 hu
    let p14 := of_not_ne (fun hu => cl58 p12 p13 hu)
    let p15 := fun hu => cl292 p14 hu
    let p16 := of_not_ne (fun hu => cl138 p0 hu p15)
    let p17 := fun hu => cl348 hu p16
    let p18 := fun hu => cl366 p16 hu
    let p19 := fun hu => cl395 a0 hu
    let p20 := of_not_ne (fun hu => cl142 hu p18 p19)
    let p21 := fun hu => cl179 hu p20
    let p22 := fun hu => cl171 hu p4
    let p23 := of_not_ne (fun hu => cl10 p21 p22 hu)
    let p24 := fun hu => cl178 p23 hu
    let p25 := of_not_ne (fun hu => cl102 hu p17 p24)
    let p26 := fun hu => cl263 hu p25
    let p27 := fun hu => cl258 p4 hu
    let p28 := of_not_ne (fun hu => cl50 p26 p27 hu)
    let p29 := fun hu => cl407 hu
    let p30 := fun hu => cl167 hu p20
    let p31 := fun hu => cl224 a0 hu
    let p32 := fun hu => cl175 p23 hu
    let p33 := of_not_ne (fun hu => cl86 p31 hu p32)
    let p34 := fun hu => cl165 hu p33
    let p35 := of_not_ne (fun hu => cl6 p30 p34 hu)
    let p36 := fun hu => cl160 p35 hu
    let p37 := of_not_ne (fun hu => cl26 hu p29 p36)
    let p38 := fun hu => cl215 p37 hu
    let p39 := of_not_ne (fun hu => cl411 p28 p38 hu p17)
    let p40 := fun hu => cl330 p33 hu
    let p41 := of_not_ne (fun hu => cl118 p38 p40 hu)
    cl352 p39 p41
  have cl423 : col 11 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl422 hu a0
    let p1 := of_not_ne (fun hu => cl416 p0 hu a0)
    let p2 := fun hu => cl414 hu p0
    let p3 := of_not_ne (fun hu => cl46 a0 p2 hu)
    cl223 p1 p3
  have cl426 : col 2 = 0 → False := fun a0 =>
    let p0 := fun hu => cl173 a0 hu
    let p1 := fun hu => cl12 a0 hu
    let p2 := fun hu => cl391 hu p0 p1
    let p3 := fun hu => cl170 a0 hu
    let p4 := of_not_ne (fun hu => cl416 hu p2 p3)
    cl422 p4 p3
  have cl427 : col 7 = 0 → False := fun a0 =>
    let p0 := fun hu => cl221 a0 hu
    cl422 a0 p0
  have cl428 : col 12 = 0 → False := fun a0 =>
    let p0 := fun hu => cl257 hu a0
    cl423 p0
  have cl429 : col 14 = 0 → False := fun a0 =>
    let p0 := fun hu => cl260 hu a0
    cl423 p0
  have cl430 : col 29 = 0 → col 1 ≠ 0 → col 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl329 hu a0
    let p1 := of_not_ne (fun hu => cl86 p0 hu a2)
    let p2 := fun hu => cl165 hu p1
    let p3 := fun hu => cl215 hu a0
    let p4 := fun hu => cl407 hu
    let p5 := of_not_ne (fun hu => cl26 p3 p4 hu)
    let p6 := fun hu => cl160 hu p5
    cl6 a1 p2 p6
  have cl431 : col 25 ≠ 1 → col 29 ≠ 0 → col 7 = 2 → col 25 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl429 hu
    let p1 := of_not_ne (fun hu => cl102 hu a0 a3)
    let p2 := fun hu => cl347 p1 hu
    let p3 := fun hu => cl232 a2 hu
    let p4 := of_not_ne (fun hu => cl138 p2 hu p3)
    let p5 := fun hu => cl291 hu p4
    let p6 := of_not_ne (fun hu => cl58 p0 p5 hu)
    let p7 := fun hu => cl382 hu
    let p8 := fun hu => cl263 hu p1
    let p9 := fun hu => cl229 a2 hu
    let p10 := fun hu => cl411 hu a1 p9 a0
    let p11 := of_not_ne (fun hu => cl50 p8 hu p10)
    let p12 := fun hu => cl270 p11 hu
    let p13 := of_not_ne (fun hu => cl134 p7 p12 hu)
    cl289 p6 p13
  have cl432 : col 1 ≠ 0 → col 7 = 2 → col 2 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl409 hu
    let p1 := fun hu => cl175 a2 hu
    let p2 := fun hu => cl430 hu a0 p1
    let p3 := fun hu => cl178 a2 hu
    let p4 := of_not_ne (fun hu => cl431 hu p2 a1 p3)
    let p5 := fun hu => cl348 p4 hu
    let p6 := fun hu => cl232 a1 hu
    let p7 := of_not_ne (fun hu => cl138 hu p5 p6)
    let p8 := fun hu => cl365 p7 hu
    let p9 := fun hu => cl181 a2 hu
    let p10 := of_not_ne (fun hu => cl142 p8 hu p9)
    let p11 := fun hu => cl168 hu p10
    let p12 := of_not_ne (fun hu => cl6 a0 p11 hu)
    let p13 := fun hu => cl163 p12 hu
    let p14 := of_not_ne (fun hu => cl74 hu p0 p13)
    let p15 := fun hu => cl363 hu p10
    let p16 := fun hu => cl429 hu
    let p17 := fun hu => cl382 hu
    let p18 := fun hu => cl428 hu
    let p19 := fun hu => cl264 hu p4
    let p20 := of_not_ne (fun hu => cl50 p18 p19 hu)
    let p21 := fun hu => cl271 p20 hu
    let p22 := of_not_ne (fun hu => cl134 p17 hu p21)
    let p23 := fun hu => cl288 hu p22
    let p24 := of_not_ne (fun hu => cl58 p16 p23 hu)
    let p25 := fun hu => cl286 p24 hu
    let p26 := of_not_ne (fun hu => cl126 hu p15 p25)
    cl314 p14 p26
  have cl433 : col 7 = 2 → col 2 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl432 hu a0 a1)
    let p1 := fun hu => cl167 p0 hu
    let p2 := fun hu => cl181 a1 hu
    let p3 := of_not_ne (fun hu => cl142 p1 hu p2)
    let p4 := fun hu => cl366 hu p3
    let p5 := fun hu => cl232 a0 hu
    let p6 := of_not_ne (fun hu => cl138 hu p4 p5)
    let p7 := fun hu => cl347 hu p6
    let p8 := fun hu => cl178 a1 hu
    let p9 := of_not_ne (fun hu => cl102 p7 hu p8)
    let p10 := fun hu => cl164 p0 hu
    let p11 := fun hu => cl175 a1 hu
    let p12 := of_not_ne (fun hu => cl86 p10 hu p11)
    let p13 := fun hu => cl330 p12 hu
    let p14 := fun hu => cl400 hu
    let p15 := fun hu => cl409 hu
    let p16 := fun hu => cl8 p0 hu
    let p17 := fun hu => cl386 hu p10 p14 p15 p16
    let p18 := of_not_ne (fun hu => cl118 hu p13 p17)
    let p19 := fun hu => cl350 hu p18
    let p20 := fun hu => cl229 a0 hu
    let p21 := of_not_ne (fun hu => cl110 p19 hu p20)
    cl345 p9 p21
  have cl434 : col 14 = 2 → col 2 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl433 hu a1
    let p2 := of_not_ne (fun hu => cl30 p0 hu p1)
    let p3 := fun hu => cl231 p2 hu
    let p4 := fun hu => cl292 a0 hu
    let p5 := of_not_ne (fun hu => cl138 hu p3 p4)
    let p6 := fun hu => cl365 p5 hu
    let p7 := fun hu => cl181 a1 hu
    let p8 := of_not_ne (fun hu => cl142 p6 hu p7)
    let p9 := fun hu => cl363 hu p8
    let p10 := fun hu => cl286 a0 hu
    let p11 := of_not_ne (fun hu => cl126 hu p9 p10)
    let p12 := fun hu => cl314 hu p11
    let p13 := fun hu => cl409 hu
    let p14 := fun hu => cl225 p2 hu
    let p15 := fun hu => cl175 a1 hu
    let p16 := of_not_ne (fun hu => cl86 hu p14 p15)
    let p17 := fun hu => cl164 hu p16
    let p18 := fun hu => cl168 hu p8
    let p19 := of_not_ne (fun hu => cl6 p17 p18 hu)
    let p20 := fun hu => cl163 p19 hu
    cl74 p12 p13 p20
  have cl435 : col 2 = 2 → False := fun a0 =>
    let p0 := fun hu => cl428 hu
    let p1 := fun hu => cl382 hu
    let p2 := fun hu => cl429 hu
    let p3 := fun hu => cl434 hu a0
    let p4 := of_not_ne (fun hu => cl58 p2 hu p3)
    let p5 := fun hu => cl288 p4 hu
    let p6 := of_not_ne (fun hu => cl134 p1 p5 hu)
    let p7 := fun hu => cl271 hu p6
    let p8 := of_not_ne (fun hu => cl50 p0 hu p7)
    let p9 := fun hu => cl264 p8 hu
    let p10 := fun hu => cl178 a0 hu
    let p11 := of_not_ne (fun hu => cl102 hu p9 p10)
    let p12 := fun hu => cl344 p11 hu
    let p13 := fun hu => cl427 hu
    let p14 := fun hu => cl433 hu a0
    let p15 := of_not_ne (fun hu => cl30 p13 hu p14)
    let p16 := fun hu => cl228 p15 hu
    let p17 := of_not_ne (fun hu => cl419 p8 hu)
    let p18 := fun hu => cl355 hu p17
    cl110 p12 p16 p18
  have cl436 : col 2 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl426 hu
    let p1 := fun hu => cl435 hu
    cl10 p0 a0 p1
  have cl438 : col 25 = 1 → False := fun a0 =>
    let p0 := fun hu => cl177 hu a0
    cl436 p0
  have cl439 : col 35 = 1 → False := fun a0 =>
    let p0 := fun hu => cl180 hu a0
    cl436 p0
  have cl440 : col 35 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl439 hu
    let p1 := fun hu => cl415 hu
    cl142 a0 p0 p1
  have cl441 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl167 a0 hu
    cl440 p0
  have cl443 : col 34 = 0 → False := fun a0 =>
    let p0 := fun hu => cl365 a0 hu
    cl440 p0
  have cl444 : col 34 = 1 → False := fun a0 =>
    let p0 := fun hu => cl428 hu
    let p1 := fun hu => cl382 hu
    let p2 := fun hu => cl429 hu
    let p3 := fun hu => cl291 hu a0
    let p4 := of_not_ne (fun hu => cl58 p2 p3 hu)
    let p5 := fun hu => cl289 p4 hu
    let p6 := of_not_ne (fun hu => cl134 p1 hu p5)
    let p7 := fun hu => cl270 hu p6
    let p8 := fun hu => cl348 hu a0
    let p9 := fun hu => cl441 hu
    let p10 := fun hu => cl427 hu
    let p11 := fun hu => cl231 hu a0
    let p12 := of_not_ne (fun hu => cl30 p10 p11 hu)
    let p13 := fun hu => cl226 p12 hu
    let p14 := fun hu => cl430 hu p9 p13
    let p15 := of_not_ne (fun hu => cl431 p8 p14 p12 hu)
    let p16 := fun hu => cl265 hu p15
    cl50 p0 p7 p16
  have cl445 : col 34 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl443 hu
    let p1 := fun hu => cl444 hu
    cl138 p0 p1 a0
  have cl446 : col 7 = 2 → False := fun a0 =>
    let p0 := fun hu => cl232 a0 hu
    cl445 p0
  have cl447 : col 14 = 2 → False := fun a0 =>
    let p0 := fun hu => cl292 a0 hu
    cl445 p0
  have cl448 : col 25 = 2 → False := fun a0 =>
    let p0 := fun hu => cl349 a0 hu
    cl445 p0
  have cl449 : col 7 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl446 hu
    cl30 p0 a0 p1
  have cl450 : col 14 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl429 hu
    let p1 := fun hu => cl447 hu
    cl58 p0 a0 p1
  have cl451 : col 25 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl448 hu
    cl102 a0 p0 p1
  have cl453 : col 27 = 1 → False := fun a0 =>
    let p0 := fun hu => cl228 hu a0
    cl449 p0
  have cl456 : col 33 = 1 → False := fun a0 =>
    let p0 := fun hu => cl288 hu a0
    cl450 p0
  have cl457 : col 27 = 0 → False := fun a0 =>
    let p0 := fun hu => cl344 hu a0
    cl451 p0
  have cl461 : col 33 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl382 hu
    let p1 := fun hu => cl456 hu
    cl134 p0 p1 a0
  have cl462 : col 27 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl457 hu
    let p1 := fun hu => cl453 hu
    cl110 p0 p1 a0
  have cl468 : col 12 = 2 → False := fun a0 =>
    let p0 := fun hu => cl271 a0 hu
    cl461 p0
  have cl470 : col 30 = 2 → False := fun a0 =>
    let p0 := fun hu => cl355 hu a0
    cl462 p0
  have cl476 : col 12 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl428 hu
    let p1 := fun hu => cl468 hu
    cl50 p0 a0 p1
  have cl477 : False := 
    let p0 := of_not_ne (fun hu => cl476 hu)
    let p1 := fun hu => cl470 hu
    cl419 p0 p1
  exact cl477
