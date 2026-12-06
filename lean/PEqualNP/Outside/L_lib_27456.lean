import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27456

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

end PEqualNP.Outside.L_lib_27456

open PEqualNP.Outside.L_lib_27456 in
theorem PEqualNP.Outside.L_lib_27456 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 11), (0, 24), (0, 29), (0, 35), (1, 5), (1, 15), (1, 27), (1, 30), (2, 12), (2, 14), (2, 33), (3, 8), (3, 12), (3, 33), (4, 9), (4, 22), (4, 29), (4, 35), (5, 17), (5, 24), (6, 14), (6, 21), (6, 34), (6, 36), (7, 15), (7, 17), (7, 27), (8, 21), (8, 28), (8, 36), (9, 17), (9, 23), (10, 14), (10, 18), (10, 33), (10, 36), (11, 17), (11, 27), (12, 25), (12, 28), (12, 31), (13, 18), (13, 25), (13, 28), (13, 36), (14, 31), (15, 26), (15, 37), (16, 20), (16, 23), (16, 26), (16, 37), (17, 18), (17, 19), (17, 20), (17, 29), (17, 30), (17, 32), (17, 37), (18, 21), (19, 24), (19, 35), (20, 22), (21, 33), (22, 23), (22, 32), (23, 34), (24, 27), (25, 34), (26, 30), (26, 34), (31, 34), (32, 35)] →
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
  let col : ℕ → Fin 3 := fun n => perm (col0 17) (col0 18) (col0 n)
  have h : ∀ e ∈ [(0, 11), (0, 24), (0, 29), (0, 35), (1, 5), (1, 15), (1, 27), (1, 30), (2, 12), (2, 14), (2, 33), (3, 8), (3, 12), (3, 33), (4, 9), (4, 22), (4, 29), (4, 35), (5, 17), (5, 24), (6, 14), (6, 21), (6, 34), (6, 36), (7, 15), (7, 17), (7, 27), (8, 21), (8, 28), (8, 36), (9, 17), (9, 23), (10, 14), (10, 18), (10, 33), (10, 36), (11, 17), (11, 27), (12, 25), (12, 28), (12, 31), (13, 18), (13, 25), (13, 28), (13, 36), (14, 31), (15, 26), (15, 37), (16, 20), (16, 23), (16, 26), (16, 37), (17, 18), (17, 19), (17, 20), (17, 29), (17, 30), (17, 32), (17, 37), (18, 21), (19, 24), (19, 35), (20, 22), (21, 33), (22, 23), (22, 32), (23, 34), (24, 27), (25, 34), (26, 30), (26, 34), (31, 34), (32, 35)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 17) (col0 18) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 17 = 0 := perm_left (col0 17) (col0 18)
  have cv0 : col 18 = 1 := perm_right (col0 17) (col0 18) h_uv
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
  have e72 := (peel h).1
  have cl0 : col 17 ≠ 0 → False := fun h => h cu0
  have cl1 : col 18 ≠ 1 → False := fun h => h cv0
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
  have cl53 : col 12 = 1 → col 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl54 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := fun h0 h1 h2 => fc (col 13) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl69 : col 16 = 1 → col 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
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
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl155 : col 0 = 1 → col 11 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl156 : col 0 = 2 → col 11 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl157 : col 0 = 0 → col 24 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl158 : col 0 = 1 → col 24 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl159 : col 0 = 2 → col 24 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl161 : col 0 = 1 → col 29 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl162 : col 0 = 2 → col 29 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl163 : col 0 = 0 → col 35 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl164 : col 0 = 1 → col 35 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl165 : col 0 = 2 → col 35 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl167 : col 1 = 1 → col 5 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl168 : col 1 = 2 → col 5 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl169 : col 1 = 0 → col 15 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl170 : col 1 = 1 → col 15 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl171 : col 1 = 2 → col 15 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl172 : col 1 = 0 → col 27 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl173 : col 1 = 1 → col 27 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl174 : col 1 = 2 → col 27 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl176 : col 1 = 1 → col 30 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl177 : col 1 = 2 → col 30 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl178 : col 2 = 0 → col 12 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl180 : col 2 = 2 → col 12 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl181 : col 2 = 0 → col 14 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl182 : col 2 = 1 → col 14 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl183 : col 2 = 2 → col 14 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl185 : col 2 = 1 → col 33 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl186 : col 2 = 2 → col 33 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl187 : col 3 = 0 → col 8 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl188 : col 3 = 1 → col 8 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl189 : col 3 = 2 → col 8 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl190 : col 3 = 0 → col 12 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl192 : col 3 = 2 → col 12 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl193 : col 3 = 0 → col 33 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl194 : col 3 = 1 → col 33 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl195 : col 3 = 2 → col 33 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl197 : col 4 = 1 → col 9 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl198 : col 4 = 2 → col 9 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl199 : col 4 = 0 → col 22 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl200 : col 4 = 1 → col 22 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl201 : col 4 = 2 → col 22 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl203 : col 4 = 1 → col 29 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl204 : col 4 = 2 → col 29 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl205 : col 4 = 0 → col 35 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl206 : col 4 = 1 → col 35 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl207 : col 4 = 2 → col 35 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl208 : col 5 = 0 → col 17 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl212 : col 5 = 1 → col 24 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl213 : col 5 = 2 → col 24 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl215 : col 6 = 1 → col 14 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl216 : col 6 = 2 → col 14 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl219 : col 6 = 2 → col 21 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl220 : col 6 = 0 → col 34 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl224 : col 6 = 1 → col 36 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl225 : col 6 = 2 → col 36 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl227 : col 7 = 1 → col 15 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl228 : col 7 = 2 → col 15 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl229 : col 7 = 0 → col 17 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl233 : col 7 = 1 → col 27 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl234 : col 7 = 2 → col 27 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl235 : col 8 = 0 → col 21 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl237 : col 8 = 2 → col 21 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl239 : col 8 = 1 → col 28 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl240 : col 8 = 2 → col 28 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl241 : col 8 = 0 → col 36 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl242 : col 8 = 1 → col 36 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl243 : col 8 = 2 → col 36 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl244 : col 9 = 0 → col 17 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl248 : col 9 = 1 → col 23 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl249 : col 9 = 2 → col 23 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl250 : col 10 = 0 → col 14 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl252 : col 10 = 2 → col 14 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl254 : col 10 = 1 → col 18 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl256 : col 10 = 0 → col 33 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl258 : col 10 = 2 → col 33 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl259 : col 10 = 0 → col 36 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl261 : col 10 = 2 → col 36 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl262 : col 11 = 0 → col 17 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl266 : col 11 = 1 → col 27 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl267 : col 11 = 2 → col 27 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl269 : col 12 = 1 → col 25 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl271 : col 12 = 0 → col 28 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl272 : col 12 = 1 → col 28 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl273 : col 12 = 2 → col 28 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl274 : col 12 = 0 → col 31 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl275 : col 12 = 1 → col 31 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl276 : col 12 = 2 → col 31 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl278 : col 13 = 1 → col 18 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl282 : col 13 = 2 → col 25 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl283 : col 13 = 0 → col 28 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl285 : col 13 = 2 → col 28 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl286 : col 13 = 0 → col 36 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl288 : col 13 = 2 → col 36 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl290 : col 14 = 1 → col 31 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl291 : col 14 = 2 → col 31 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl292 : col 15 = 0 → col 26 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl293 : col 15 = 1 → col 26 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl294 : col 15 = 2 → col 26 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl296 : col 15 = 1 → col 37 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl297 : col 15 = 2 → col 37 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl299 : col 16 = 1 → col 20 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl300 : col 16 = 2 → col 20 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl301 : col 16 = 0 → col 23 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl302 : col 16 = 1 → col 23 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl303 : col 16 = 2 → col 23 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl304 : col 16 = 0 → col 26 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl305 : col 16 = 1 → col 26 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl306 : col 16 = 2 → col 26 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl308 : col 16 = 1 → col 37 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl309 : col 16 = 2 → col 37 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl313 : col 17 = 0 → col 19 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl316 : col 17 = 0 → col 20 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl319 : col 17 = 0 → col 29 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl322 : col 17 = 0 → col 30 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl325 : col 17 = 0 → col 32 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl328 : col 17 = 0 → col 37 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl332 : col 18 = 1 → col 21 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl335 : col 19 = 1 → col 24 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl336 : col 19 = 2 → col 24 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl338 : col 19 = 1 → col 35 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl339 : col 19 = 2 → col 35 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl341 : col 20 = 1 → col 22 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl342 : col 20 = 2 → col 22 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl343 : col 21 = 0 → col 33 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl345 : col 21 = 2 → col 33 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl346 : col 22 = 0 → col 23 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl347 : col 22 = 1 → col 23 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl348 : col 22 = 2 → col 23 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl350 : col 22 = 1 → col 32 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl351 : col 22 = 2 → col 32 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl353 : col 23 = 1 → col 34 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl354 : col 23 = 2 → col 34 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl355 : col 24 = 0 → col 27 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl356 : col 24 = 1 → col 27 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl357 : col 24 = 2 → col 27 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl358 : col 25 = 0 → col 34 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl362 : col 26 = 1 → col 30 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl363 : col 26 = 2 → col 30 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl365 : col 26 = 1 → col 34 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl366 : col 26 = 2 → col 34 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl367 : col 31 = 0 → col 34 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl371 : col 32 = 1 → col 35 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl372 : col 32 = 2 → col 35 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl377 : col 5 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl208 a0 p0
  have cl378 : col 7 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl229 a0 p0
  have cl379 : col 9 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl244 a0 p0
  have cl380 : col 10 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl254 a0 p0
  have cl381 : col 11 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl262 a0 p0
  have cl382 : col 13 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl278 a0 p0
  have cl383 : col 19 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl313 p0 a0
  have cl384 : col 20 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl316 p0 a0
  have cl385 : col 29 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl319 p0 a0
  have cl386 : col 30 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl322 p0 a0
  have cl387 : col 32 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl325 p0 a0
  have cl388 : col 37 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl328 p0 a0
  have cl389 : col 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl332 p0 a0
  have cl390 : col 33 = 2 → col 12 ≠ 1 → col 36 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl389 hu
    let p1 := fun hu => cl345 hu a0
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl235 hu p2
    let p4 := fun hu => cl243 hu a2
    let p5 := of_not_ne (fun hu => cl34 p3 hu p4)
    let p6 := fun hu => cl188 hu p5
    let p7 := fun hu => cl195 hu a0
    let p8 := of_not_ne (fun hu => cl14 hu p6 p7)
    let p9 := fun hu => cl190 p8 hu
    let p10 := fun hu => cl382 hu
    let p11 := fun hu => cl288 hu a2
    let p12 := of_not_ne (fun hu => cl54 hu p10 p11)
    let p13 := fun hu => cl283 p12 hu
    let p14 := fun hu => cl239 p5 hu
    let p15 := of_not_ne (fun hu => cl114 p13 p14 hu)
    let p16 := fun hu => cl273 hu p15
    cl50 p9 a1 p16
  have cl391 : col 12 = 0 → col 2 ≠ 1 → col 31 ≠ 2 → col 14 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl274 a0 hu
    let p1 := of_not_ne (fun hu => cl126 p0 hu a2)
    let p2 := fun hu => cl290 hu p1
    let p3 := fun hu => cl178 hu a0
    let p4 := of_not_ne (fun hu => cl10 p3 a1 hu)
    let p5 := fun hu => cl183 p4 hu
    cl58 a3 p2 p5
  have cl393 : col 12 = 2 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl380 hu
    let p1 := fun hu => cl261 hu a1
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl256 p2 hu
    let p4 := fun hu => cl53 hu a0
    let p5 := fun hu => cl390 hu p4 a1
    let p6 := of_not_ne (fun hu => cl134 p3 hu p5)
    let p7 := fun hu => cl194 hu p6
    let p8 := fun hu => cl192 hu a0
    let p9 := of_not_ne (fun hu => cl14 hu p7 p8)
    let p10 := fun hu => cl382 hu
    let p11 := fun hu => cl288 hu a1
    let p12 := of_not_ne (fun hu => cl54 hu p10 p11)
    let p13 := fun hu => cl283 p12 hu
    let p14 := fun hu => cl273 a0 hu
    let p15 := of_not_ne (fun hu => cl114 p13 hu p14)
    let p16 := fun hu => cl239 hu p15
    let p17 := fun hu => cl243 hu a1
    let p18 := of_not_ne (fun hu => cl34 hu p16 p17)
    cl187 p9 p18
  have cl394 : col 22 = 0 → col 23 ≠ 1 → col 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl379 hu
    let p1 := fun hu => cl199 hu a0
    let p2 := of_not_ne (fun hu => cl18 p1 hu a2)
    let p3 := fun hu => cl197 p2 hu
    let p4 := fun hu => cl346 a0 hu
    let p5 := of_not_ne (fun hu => cl94 p4 a1 hu)
    let p6 := fun hu => cl249 hu p5
    cl38 p0 p3 p6
  have cl395 : col 23 ≠ 1 → col 35 = 2 → col 16 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl207 hu a1
    let p1 := fun hu => cl394 hu a0 p0
    let p2 := fun hu => cl387 hu
    let p3 := fun hu => cl372 hu a1
    let p4 := of_not_ne (fun hu => cl130 p2 hu p3)
    let p5 := fun hu => cl350 hu p4
    let p6 := of_not_ne (fun hu => cl90 p1 p5 hu)
    let p7 := fun hu => cl348 p6 hu
    let p8 := of_not_ne (fun hu => cl94 hu a0 p7)
    let p9 := fun hu => cl301 hu p8
    let p10 := fun hu => cl384 hu
    let p11 := fun hu => cl342 hu p6
    let p12 := of_not_ne (fun hu => cl82 p10 hu p11)
    let p13 := fun hu => cl299 hu p12
    cl66 p9 p13 a2
  have cl396 : col 34 = 0 → col 36 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl367 hu a0
    let p1 := fun hu => cl380 hu
    let p2 := fun hu => cl261 hu a1
    let p3 := of_not_ne (fun hu => cl42 hu p1 p2)
    let p4 := fun hu => cl250 p3 hu
    let p5 := fun hu => cl220 hu a0
    let p6 := fun hu => cl225 hu a1
    let p7 := of_not_ne (fun hu => cl26 p5 hu p6)
    let p8 := fun hu => cl215 p7 hu
    let p9 := of_not_ne (fun hu => cl58 p4 p8 hu)
    let p10 := fun hu => cl291 p9 hu
    let p11 := of_not_ne (fun hu => cl126 p0 hu p10)
    let p12 := fun hu => cl275 hu p11
    let p13 := fun hu => cl393 hu a1
    let p14 := of_not_ne (fun hu => cl50 hu p12 p13)
    let p15 := fun hu => cl256 p3 hu
    let p16 := fun hu => cl390 hu p12 a1
    let p17 := of_not_ne (fun hu => cl134 p15 hu p16)
    let p18 := fun hu => cl185 hu p17
    cl391 p14 p18 p10 p4
  have cl397 : col 27 = 1 → col 35 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl164 hu a1
    let p1 := fun hu => cl381 hu
    let p2 := fun hu => cl266 hu a0
    let p3 := of_not_ne (fun hu => cl46 p1 p2 hu)
    let p4 := fun hu => cl156 hu p3
    let p5 := of_not_ne (fun hu => cl2 hu p0 p4)
    let p6 := fun hu => cl356 hu a0
    let p7 := fun hu => cl383 hu
    let p8 := fun hu => cl338 hu a1
    let p9 := of_not_ne (fun hu => cl78 p7 p8 hu)
    let p10 := fun hu => cl336 p9 hu
    let p11 := of_not_ne (fun hu => cl98 hu p6 p10)
    cl157 p5 p11
  have cl398 : col 1 = 1 → col 26 ≠ 1 → col 15 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl170 a0 hu
    let p1 := of_not_ne (fun hu => cl62 hu p0 a2)
    let p2 := fun hu => cl292 p1 hu
    let p3 := fun hu => cl386 hu
    let p4 := fun hu => cl176 a0 hu
    let p5 := of_not_ne (fun hu => cl122 p3 p4 hu)
    let p6 := fun hu => cl363 hu p5
    cl106 p2 a1 p6
  have cl399 : col 1 = 0 → col 27 ≠ 1 → col 15 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl378 hu
    let p1 := fun hu => cl169 a0 hu
    let p2 := of_not_ne (fun hu => cl62 p1 hu a2)
    let p3 := fun hu => cl227 hu p2
    let p4 := fun hu => cl172 a0 hu
    let p5 := of_not_ne (fun hu => cl110 p4 a1 hu)
    let p6 := fun hu => cl234 hu p5
    cl30 p0 p3 p6
  have cl400 : col 35 = 1 → col 1 ≠ 1 → col 15 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl397 hu a0
    let p1 := fun hu => cl399 hu p0 a2
    let p2 := of_not_ne (fun hu => cl6 p1 a1 hu)
    let p3 := fun hu => cl174 p2 hu
    let p4 := of_not_ne (fun hu => cl110 hu p0 p3)
    let p5 := fun hu => cl355 hu p4
    let p6 := fun hu => cl377 hu
    let p7 := fun hu => cl168 p2 hu
    let p8 := of_not_ne (fun hu => cl22 p6 hu p7)
    let p9 := fun hu => cl212 p8 hu
    let p10 := fun hu => cl383 hu
    let p11 := fun hu => cl338 hu a0
    let p12 := of_not_ne (fun hu => cl78 p10 p11 hu)
    let p13 := fun hu => cl336 p12 hu
    cl98 p5 p9 p13
  have cl401 : col 0 = 2 → col 1 ≠ 1 → col 15 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl381 hu
    let p1 := fun hu => cl156 a0 hu
    let p2 := of_not_ne (fun hu => cl46 p0 hu p1)
    let p3 := fun hu => cl266 p2 hu
    let p4 := fun hu => cl399 hu p3 a2
    let p5 := of_not_ne (fun hu => cl6 p4 a1 hu)
    let p6 := fun hu => cl174 p5 hu
    let p7 := of_not_ne (fun hu => cl110 hu p3 p6)
    let p8 := fun hu => cl355 hu p7
    let p9 := fun hu => cl377 hu
    let p10 := fun hu => cl168 p5 hu
    let p11 := of_not_ne (fun hu => cl22 p9 hu p10)
    let p12 := fun hu => cl212 p11 hu
    let p13 := fun hu => cl159 a0 hu
    cl98 p8 p12 p13
  have cl402 : col 34 = 1 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl353 hu a0
    let p1 := fun hu => cl379 hu
    let p2 := fun hu => cl365 hu a0
    let p3 := fun hu => cl297 hu a1
    let p4 := fun hu => cl398 hu p2 p3
    let p5 := fun hu => cl400 hu p4 p3
    let p6 := fun hu => cl309 hu a1
    let p7 := fun hu => cl395 p0 hu p6
    let p8 := of_not_ne (fun hu => cl142 hu p5 p7)
    let p9 := fun hu => cl205 hu p8
    let p10 := fun hu => cl385 hu
    let p11 := fun hu => cl163 hu p8
    let p12 := fun hu => cl401 hu p4 p3
    let p13 := of_not_ne (fun hu => cl2 p11 hu p12)
    let p14 := fun hu => cl161 p13 hu
    let p15 := of_not_ne (fun hu => cl118 p10 p14 hu)
    let p16 := fun hu => cl204 hu p15
    let p17 := of_not_ne (fun hu => cl18 p9 hu p16)
    let p18 := fun hu => cl197 p17 hu
    let p19 := of_not_ne (fun hu => cl38 p1 p18 hu)
    let p20 := fun hu => cl249 p19 hu
    let p21 := of_not_ne (fun hu => cl94 hu p0 p20)
    let p22 := fun hu => cl301 hu p21
    let p23 := fun hu => cl384 hu
    let p24 := fun hu => cl394 hu p0 p16
    let p25 := fun hu => cl200 p17 hu
    let p26 := of_not_ne (fun hu => cl90 p24 p25 hu)
    let p27 := fun hu => cl342 hu p26
    let p28 := of_not_ne (fun hu => cl82 p23 hu p27)
    let p29 := fun hu => cl299 hu p28
    cl66 p22 p29 p6
  have cl403 : col 8 = 1 → col 28 ≠ 0 → col 36 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl242 a0 hu
    let p1 := of_not_ne (fun hu => cl146 hu p0 a2)
    let p2 := fun hu => cl286 hu p1
    let p3 := fun hu => cl382 hu
    let p4 := fun hu => cl239 a0 hu
    let p5 := of_not_ne (fun hu => cl114 a1 p4 hu)
    let p6 := fun hu => cl285 hu p5
    cl54 p2 p3 p6
  have cl404 : col 8 = 0 → col 34 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl220 hu a1
    let p1 := fun hu => cl241 a0 hu
    let p2 := fun hu => cl396 a1 hu
    let p3 := of_not_ne (fun hu => cl146 p1 hu p2)
    let p4 := fun hu => cl224 hu p3
    let p5 := fun hu => cl235 a0 hu
    let p6 := fun hu => cl389 hu
    let p7 := of_not_ne (fun hu => cl86 p5 p6 hu)
    let p8 := fun hu => cl219 hu p7
    cl26 p0 p4 p8
  have cl405 : col 12 = 0 → col 34 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl220 hu a1
    let p1 := fun hu => cl380 hu
    let p2 := fun hu => cl389 hu
    let p3 := fun hu => cl404 hu a1
    let p4 := fun hu => cl271 a0 hu
    let p5 := fun hu => cl396 a1 hu
    let p6 := fun hu => cl403 hu p4 p5
    let p7 := of_not_ne (fun hu => cl34 p3 p6 hu)
    let p8 := fun hu => cl237 p7 hu
    let p9 := of_not_ne (fun hu => cl86 hu p2 p8)
    let p10 := fun hu => cl343 p9 hu
    let p11 := fun hu => cl190 hu a0
    let p12 := fun hu => cl189 hu p7
    let p13 := of_not_ne (fun hu => cl14 p11 hu p12)
    let p14 := fun hu => cl194 p13 hu
    let p15 := of_not_ne (fun hu => cl134 p10 p14 hu)
    let p16 := fun hu => cl258 hu p15
    let p17 := of_not_ne (fun hu => cl42 hu p1 p16)
    let p18 := fun hu => cl259 p17 hu
    let p19 := of_not_ne (fun hu => cl146 p18 hu p5)
    let p20 := fun hu => cl224 hu p19
    let p21 := fun hu => cl250 p17 hu
    let p22 := fun hu => cl178 hu a0
    let p23 := fun hu => cl186 hu p15
    let p24 := of_not_ne (fun hu => cl10 p22 hu p23)
    let p25 := fun hu => cl182 p24 hu
    let p26 := of_not_ne (fun hu => cl58 p21 p25 hu)
    let p27 := fun hu => cl216 hu p26
    cl26 p0 p20 p27
  have cl406 : col 12 = 1 → col 34 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl404 hu a1
    let p1 := fun hu => cl382 hu
    let p2 := fun hu => cl358 hu a1
    let p3 := fun hu => cl269 a0 hu
    let p4 := of_not_ne (fun hu => cl102 p2 p3 hu)
    let p5 := fun hu => cl282 hu p4
    let p6 := of_not_ne (fun hu => cl54 hu p1 p5)
    let p7 := fun hu => cl283 p6 hu
    let p8 := fun hu => cl396 a1 hu
    let p9 := fun hu => cl403 hu p7 p8
    let p10 := of_not_ne (fun hu => cl34 p0 p9 hu)
    let p11 := fun hu => cl272 a0 hu
    let p12 := of_not_ne (fun hu => cl114 p7 p11 hu)
    cl240 p10 p12
  have cl407 : col 14 = 0 → col 33 ≠ 0 → col 2 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl181 hu a0
    let p1 := of_not_ne (fun hu => cl10 p0 hu a2)
    let p2 := fun hu => cl185 p1 hu
    let p3 := fun hu => cl250 hu a0
    let p4 := fun hu => cl380 hu
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl258 p5 hu
    cl134 a1 p2 p6
  have cl408 : col 14 = 2 → col 34 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl380 hu
    let p1 := fun hu => cl252 hu a0
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl259 p2 hu
    let p4 := fun hu => cl220 hu a1
    let p5 := fun hu => cl216 hu a0
    let p6 := of_not_ne (fun hu => cl26 p4 hu p5)
    let p7 := fun hu => cl224 p6 hu
    let p8 := fun hu => cl396 a1 hu
    cl146 p3 p7 p8
  have cl409 : col 34 = 0 → False := fun a0 =>
    let p0 := fun hu => cl404 hu a0
    let p1 := fun hu => cl367 hu a0
    let p2 := fun hu => cl405 hu a0
    let p3 := fun hu => cl406 hu a0
    let p4 := of_not_ne (fun hu => cl50 p2 p3 hu)
    let p5 := fun hu => cl276 p4 hu
    let p6 := of_not_ne (fun hu => cl126 p1 hu p5)
    let p7 := fun hu => cl290 hu p6
    let p8 := fun hu => cl408 hu a0
    let p9 := of_not_ne (fun hu => cl58 hu p7 p8)
    let p10 := fun hu => cl180 hu p4
    let p11 := of_not_ne (fun hu => cl407 p9 hu p10)
    let p12 := fun hu => cl193 hu p11
    let p13 := fun hu => cl192 hu p4
    let p14 := of_not_ne (fun hu => cl14 p12 hu p13)
    let p15 := fun hu => cl188 p14 hu
    let p16 := fun hu => cl343 hu p11
    let p17 := fun hu => cl389 hu
    let p18 := of_not_ne (fun hu => cl86 p16 p17 hu)
    let p19 := fun hu => cl237 hu p18
    cl34 p0 p15 p19
  have cl410 : col 16 = 1 → col 1 ≠ 1 → col 37 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl297 hu a2
    let p1 := fun hu => cl400 hu a1 p0
    let p2 := fun hu => cl302 a0 hu
    let p3 := fun hu => cl69 a0 hu
    let p4 := fun hu => cl395 p2 hu p3
    let p5 := of_not_ne (fun hu => cl142 hu p1 p4)
    let p6 := fun hu => cl205 hu p5
    let p7 := fun hu => cl409 hu
    let p8 := fun hu => cl402 hu a2
    let p9 := of_not_ne (fun hu => cl138 p7 p8 hu)
    let p10 := fun hu => cl354 hu p9
    let p11 := of_not_ne (fun hu => cl94 hu p2 p10)
    let p12 := fun hu => cl346 hu p11
    let p13 := fun hu => cl384 hu
    let p14 := fun hu => cl299 a0 hu
    let p15 := of_not_ne (fun hu => cl82 p13 p14 hu)
    let p16 := fun hu => cl342 p15 hu
    let p17 := of_not_ne (fun hu => cl90 p12 hu p16)
    let p18 := fun hu => cl200 hu p17
    let p19 := fun hu => cl385 hu
    let p20 := fun hu => cl163 hu p5
    let p21 := fun hu => cl401 hu a1 p0
    let p22 := of_not_ne (fun hu => cl2 p20 hu p21)
    let p23 := fun hu => cl161 p22 hu
    let p24 := of_not_ne (fun hu => cl118 p19 p23 hu)
    let p25 := fun hu => cl204 hu p24
    cl18 p6 p18 p25
  have cl411 : col 1 ≠ 1 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl410 hu a0 a1
    let p1 := fun hu => cl309 hu a1
    let p2 := of_not_ne (fun hu => cl66 hu p0 p1)
    let p3 := fun hu => cl304 p2 hu
    let p4 := fun hu => cl409 hu
    let p5 := fun hu => cl402 hu a1
    let p6 := of_not_ne (fun hu => cl138 p4 p5 hu)
    let p7 := fun hu => cl366 hu p6
    let p8 := of_not_ne (fun hu => cl106 p3 hu p7)
    let p9 := fun hu => cl293 hu p8
    let p10 := fun hu => cl297 hu a1
    let p11 := of_not_ne (fun hu => cl62 hu p9 p10)
    let p12 := fun hu => cl169 hu p11
    let p13 := fun hu => cl386 hu
    let p14 := fun hu => cl362 p8 hu
    let p15 := of_not_ne (fun hu => cl122 p13 p14 hu)
    let p16 := fun hu => cl177 hu p15
    cl6 p12 a0 p16
  have cl412 : col 0 = 1 → col 1 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl158 a0 hu
    let p1 := fun hu => cl377 hu
    let p2 := fun hu => cl167 a1 hu
    let p3 := of_not_ne (fun hu => cl22 p1 p2 hu)
    let p4 := fun hu => cl213 p3 hu
    let p5 := of_not_ne (fun hu => cl98 hu p0 p4)
    let p6 := fun hu => cl173 a1 hu
    let p7 := fun hu => cl381 hu
    let p8 := fun hu => cl155 a0 hu
    let p9 := of_not_ne (fun hu => cl46 p7 p8 hu)
    let p10 := fun hu => cl267 p9 hu
    let p11 := of_not_ne (fun hu => cl110 hu p6 p10)
    cl355 p5 p11
  have cl413 : col 35 = 1 → col 23 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl206 hu a0
    let p1 := fun hu => cl379 hu
    let p2 := fun hu => cl248 hu a1
    let p3 := of_not_ne (fun hu => cl38 p1 p2 hu)
    let p4 := fun hu => cl198 hu p3
    let p5 := of_not_ne (fun hu => cl18 hu p0 p4)
    let p6 := fun hu => cl347 hu a1
    let p7 := fun hu => cl387 hu
    let p8 := fun hu => cl371 hu a0
    let p9 := of_not_ne (fun hu => cl130 p7 p8 hu)
    let p10 := fun hu => cl351 hu p9
    let p11 := of_not_ne (fun hu => cl90 hu p6 p10)
    cl199 p5 p11
  have cl414 : col 35 = 0 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl379 hu
    let p1 := fun hu => cl205 hu a0
    let p2 := fun hu => cl385 hu
    let p3 := fun hu => cl163 hu a0
    let p4 := of_not_ne (fun hu => cl411 hu a1)
    let p5 := fun hu => cl412 hu p4
    let p6 := of_not_ne (fun hu => cl2 p3 p5 hu)
    let p7 := fun hu => cl162 p6 hu
    let p8 := of_not_ne (fun hu => cl118 p2 hu p7)
    let p9 := fun hu => cl203 hu p8
    let p10 := of_not_ne (fun hu => cl18 p1 p9 hu)
    let p11 := fun hu => cl198 p10 hu
    let p12 := of_not_ne (fun hu => cl38 p0 hu p11)
    let p13 := fun hu => cl297 hu a1
    let p14 := of_not_ne (fun hu => cl398 p4 hu p13)
    let p15 := fun hu => cl305 hu p14
    let p16 := fun hu => cl309 hu a1
    let p17 := of_not_ne (fun hu => cl66 hu p15 p16)
    let p18 := fun hu => cl301 p17 hu
    let p19 := fun hu => cl409 hu
    let p20 := fun hu => cl402 hu a1
    let p21 := of_not_ne (fun hu => cl138 p19 p20 hu)
    let p22 := fun hu => cl354 hu p21
    let p23 := of_not_ne (fun hu => cl94 p18 hu p22)
    cl248 p12 p23
  have cl415 : col 37 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl411 hu a0)
    let p1 := fun hu => cl412 hu p0
    let p2 := fun hu => cl414 hu a0
    let p3 := fun hu => cl297 hu a0
    let p4 := of_not_ne (fun hu => cl398 p0 hu p3)
    let p5 := fun hu => cl305 hu p4
    let p6 := fun hu => cl309 hu a0
    let p7 := of_not_ne (fun hu => cl66 hu p5 p6)
    let p8 := fun hu => cl301 p7 hu
    let p9 := fun hu => cl409 hu
    let p10 := fun hu => cl402 hu a0
    let p11 := of_not_ne (fun hu => cl138 p9 p10 hu)
    let p12 := fun hu => cl354 hu p11
    let p13 := of_not_ne (fun hu => cl94 p8 hu p12)
    let p14 := fun hu => cl413 hu p13
    let p15 := of_not_ne (fun hu => cl142 p2 p14 hu)
    let p16 := fun hu => cl165 hu p15
    let p17 := of_not_ne (fun hu => cl2 hu p1 p16)
    let p18 := fun hu => cl157 p17 hu
    let p19 := fun hu => cl383 hu
    let p20 := fun hu => cl339 hu p15
    let p21 := of_not_ne (fun hu => cl78 p19 hu p20)
    let p22 := fun hu => cl335 p21 hu
    let p23 := fun hu => cl377 hu
    let p24 := fun hu => cl167 p0 hu
    let p25 := of_not_ne (fun hu => cl22 p23 p24 hu)
    let p26 := fun hu => cl213 p25 hu
    cl98 p18 p22 p26
  have cl416 : col 37 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl388 hu
    let p1 := fun hu => cl415 hu
    cl150 p0 a0 p1
  have cl417 : col 15 = 1 → False := fun a0 =>
    let p0 := fun hu => cl296 a0 hu
    cl416 p0
  have cl418 : col 16 = 1 → False := fun a0 =>
    let p0 := fun hu => cl308 a0 hu
    cl416 p0
  have cl419 : col 1 = 2 → col 26 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl417 hu
    let p1 := fun hu => cl171 a0 hu
    let p2 := of_not_ne (fun hu => cl62 hu p0 p1)
    let p3 := fun hu => cl292 p2 hu
    let p4 := fun hu => cl386 hu
    let p5 := fun hu => cl177 a0 hu
    let p6 := of_not_ne (fun hu => cl122 p4 hu p5)
    let p7 := fun hu => cl362 hu p6
    cl106 p3 p7 a1
  have cl420 : col 1 = 0 → col 27 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl378 hu
    let p1 := fun hu => cl172 a0 hu
    let p2 := of_not_ne (fun hu => cl110 p1 hu a1)
    let p3 := fun hu => cl233 hu p2
    let p4 := fun hu => cl169 a0 hu
    let p5 := fun hu => cl417 hu
    let p6 := of_not_ne (fun hu => cl62 p4 p5 hu)
    let p7 := fun hu => cl228 hu p6
    cl30 p0 p3 p7
  have cl421 : col 26 = 2 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl306 hu a0
    let p1 := of_not_ne (fun hu => cl395 hu a1 p0)
    let p2 := fun hu => cl409 hu
    let p3 := fun hu => cl366 a0 hu
    let p4 := of_not_ne (fun hu => cl138 p2 hu p3)
    cl353 p1 p4
  have cl422 : col 27 = 2 → col 35 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl381 hu
    let p1 := fun hu => cl267 hu a0
    let p2 := of_not_ne (fun hu => cl46 p0 hu p1)
    let p3 := fun hu => cl155 hu p2
    let p4 := fun hu => cl165 hu a1
    let p5 := of_not_ne (fun hu => cl2 hu p3 p4)
    let p6 := fun hu => cl383 hu
    let p7 := fun hu => cl339 hu a1
    let p8 := of_not_ne (fun hu => cl78 p6 hu p7)
    let p9 := fun hu => cl335 p8 hu
    let p10 := fun hu => cl357 hu a0
    let p11 := of_not_ne (fun hu => cl98 hu p9 p10)
    cl157 p5 p11
  have cl423 : col 35 = 2 → False := fun a0 =>
    let p0 := fun hu => cl422 hu a0
    let p1 := fun hu => cl420 hu p0
    let p2 := fun hu => cl421 hu a0
    let p3 := fun hu => cl419 hu p2
    let p4 := of_not_ne (fun hu => cl6 p1 hu p3)
    let p5 := fun hu => cl412 hu p4
    let p6 := fun hu => cl165 hu a0
    let p7 := of_not_ne (fun hu => cl2 hu p5 p6)
    let p8 := fun hu => cl157 p7 hu
    let p9 := fun hu => cl383 hu
    let p10 := fun hu => cl339 hu a0
    let p11 := of_not_ne (fun hu => cl78 p9 hu p10)
    let p12 := fun hu => cl335 p11 hu
    let p13 := fun hu => cl377 hu
    let p14 := fun hu => cl167 p4 hu
    let p15 := of_not_ne (fun hu => cl22 p13 p14 hu)
    let p16 := fun hu => cl213 p15 hu
    cl98 p8 p12 p16
  have cl424 : col 16 = 2 → col 4 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl384 hu
    let p1 := fun hu => cl300 a0 hu
    let p2 := of_not_ne (fun hu => cl82 p0 hu p1)
    let p3 := fun hu => cl341 p2 hu
    let p4 := fun hu => cl201 a1 hu
    let p5 := of_not_ne (fun hu => cl90 hu p3 p4)
    let p6 := fun hu => cl379 hu
    let p7 := fun hu => cl198 a1 hu
    let p8 := of_not_ne (fun hu => cl38 p6 hu p7)
    let p9 := fun hu => cl248 p8 hu
    let p10 := fun hu => cl303 a0 hu
    let p11 := of_not_ne (fun hu => cl94 hu p9 p10)
    cl346 p5 p11
  have cl425 : col 0 = 2 → col 24 ≠ 2 → col 27 ≠ 2 → col 1 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl377 hu
    let p1 := fun hu => cl381 hu
    let p2 := fun hu => cl156 a0 hu
    let p3 := of_not_ne (fun hu => cl46 p1 hu p2)
    let p4 := fun hu => cl266 p3 hu
    let p5 := of_not_ne (fun hu => cl110 hu p4 a2)
    let p6 := fun hu => cl355 hu p5
    let p7 := of_not_ne (fun hu => cl98 p6 hu a1)
    let p8 := fun hu => cl212 hu p7
    let p9 := of_not_ne (fun hu => cl22 p0 p8 hu)
    let p10 := fun hu => cl168 hu p9
    let p11 := of_not_ne (fun hu => cl6 a3 hu p10)
    let p12 := fun hu => cl409 hu
    let p13 := fun hu => cl418 hu
    let p14 := fun hu => cl385 hu
    let p15 := fun hu => cl162 a0 hu
    let p16 := of_not_ne (fun hu => cl118 p14 hu p15)
    let p17 := fun hu => cl203 hu p16
    let p18 := of_not_ne (fun hu => cl18 a4 p17 hu)
    let p19 := fun hu => cl424 hu p18
    let p20 := of_not_ne (fun hu => cl66 hu p13 p19)
    let p21 := fun hu => cl301 p20 hu
    let p22 := fun hu => cl379 hu
    let p23 := fun hu => cl198 p18 hu
    let p24 := of_not_ne (fun hu => cl38 p22 hu p23)
    let p25 := fun hu => cl248 p24 hu
    let p26 := of_not_ne (fun hu => cl94 p21 p25 hu)
    let p27 := fun hu => cl354 p26 hu
    let p28 := of_not_ne (fun hu => cl138 p12 hu p27)
    let p29 := fun hu => cl365 hu p28
    let p30 := of_not_ne (fun hu => cl398 p11 p29 hu)
    let p31 := fun hu => cl304 p20 hu
    let p32 := of_not_ne (fun hu => cl106 p31 p29 hu)
    cl294 p30 p32
  have cl426 : col 0 = 1 → col 1 ≠ 0 → col 4 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl418 hu
    let p1 := fun hu => cl412 a0 hu
    let p2 := of_not_ne (fun hu => cl6 a1 p1 hu)
    let p3 := of_not_ne (fun hu => cl419 p2 hu)
    let p4 := fun hu => cl306 hu p3
    let p5 := of_not_ne (fun hu => cl66 hu p0 p4)
    let p6 := fun hu => cl301 p5 hu
    let p7 := fun hu => cl409 hu
    let p8 := fun hu => cl366 p3 hu
    let p9 := of_not_ne (fun hu => cl138 p7 hu p8)
    let p10 := fun hu => cl353 hu p9
    let p11 := fun hu => cl379 hu
    let p12 := fun hu => cl385 hu
    let p13 := fun hu => cl161 a0 hu
    let p14 := of_not_ne (fun hu => cl118 p12 p13 hu)
    let p15 := fun hu => cl204 hu p14
    let p16 := of_not_ne (fun hu => cl18 a2 hu p15)
    let p17 := fun hu => cl197 p16 hu
    let p18 := of_not_ne (fun hu => cl38 p11 p17 hu)
    let p19 := fun hu => cl249 p18 hu
    cl94 p6 p10 p19
  have cl427 : col 1 ≠ 0 → col 35 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl409 hu
    let p1 := fun hu => cl418 hu
    let p2 := fun hu => cl205 hu a1
    let p3 := fun hu => cl385 hu
    let p4 := fun hu => cl163 hu a1
    let p5 := fun hu => cl426 hu a0 p2
    let p6 := of_not_ne (fun hu => cl2 p4 p5 hu)
    let p7 := fun hu => cl162 p6 hu
    let p8 := of_not_ne (fun hu => cl118 p3 hu p7)
    let p9 := fun hu => cl203 hu p8
    let p10 := of_not_ne (fun hu => cl18 p2 p9 hu)
    let p11 := fun hu => cl424 hu p10
    let p12 := of_not_ne (fun hu => cl66 hu p1 p11)
    let p13 := fun hu => cl304 p12 hu
    let p14 := fun hu => cl386 hu
    let p15 := fun hu => cl159 p6 hu
    let p16 := of_not_ne (fun hu => cl425 p6 p15 hu a0 p2)
    let p17 := fun hu => cl174 hu p16
    let p18 := of_not_ne (fun hu => cl6 a0 hu p17)
    let p19 := fun hu => cl176 p18 hu
    let p20 := of_not_ne (fun hu => cl122 p14 p19 hu)
    let p21 := fun hu => cl363 hu p20
    let p22 := of_not_ne (fun hu => cl106 p13 hu p21)
    let p23 := fun hu => cl365 p22 hu
    let p24 := fun hu => cl301 p12 hu
    let p25 := fun hu => cl379 hu
    let p26 := fun hu => cl198 p10 hu
    let p27 := of_not_ne (fun hu => cl38 p25 hu p26)
    let p28 := fun hu => cl248 p27 hu
    let p29 := of_not_ne (fun hu => cl94 p24 p28 hu)
    let p30 := fun hu => cl354 p29 hu
    cl138 p0 p23 p30
  have cl428 : col 35 = 0 → False := fun a0 =>
    let p0 := fun hu => cl409 hu
    let p1 := fun hu => cl418 hu
    let p2 := fun hu => cl205 hu a0
    let p3 := fun hu => cl385 hu
    let p4 := fun hu => cl163 hu a0
    let p5 := fun hu => cl381 hu
    let p6 := of_not_ne (fun hu => cl427 hu a0)
    let p7 := of_not_ne (fun hu => cl420 p6 hu)
    let p8 := fun hu => cl267 hu p7
    let p9 := of_not_ne (fun hu => cl46 p5 hu p8)
    let p10 := fun hu => cl155 hu p9
    let p11 := of_not_ne (fun hu => cl2 p4 p10 hu)
    let p12 := fun hu => cl162 p11 hu
    let p13 := of_not_ne (fun hu => cl118 p3 hu p12)
    let p14 := fun hu => cl203 hu p13
    let p15 := of_not_ne (fun hu => cl18 p2 p14 hu)
    let p16 := fun hu => cl424 hu p15
    let p17 := of_not_ne (fun hu => cl66 hu p1 p16)
    let p18 := fun hu => cl304 p17 hu
    let p19 := fun hu => cl169 p6 hu
    let p20 := fun hu => cl417 hu
    let p21 := of_not_ne (fun hu => cl62 p19 p20 hu)
    let p22 := fun hu => cl294 p21 hu
    let p23 := of_not_ne (fun hu => cl106 p18 hu p22)
    let p24 := fun hu => cl365 p23 hu
    let p25 := fun hu => cl301 p17 hu
    let p26 := fun hu => cl379 hu
    let p27 := fun hu => cl198 p15 hu
    let p28 := of_not_ne (fun hu => cl38 p26 hu p27)
    let p29 := fun hu => cl248 p28 hu
    let p30 := of_not_ne (fun hu => cl94 p25 p29 hu)
    let p31 := fun hu => cl354 p30 hu
    cl138 p0 p24 p31
  have cl429 : col 35 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl428 hu
    let p1 := fun hu => cl423 hu
    cl142 p0 a0 p1
  have cl433 : col 32 = 1 → False := fun a0 =>
    let p0 := fun hu => cl371 a0 hu
    cl429 p0
  have cl435 : col 23 = 1 → False := fun a0 =>
    let p0 := fun hu => cl413 hu a0
    cl429 p0
  have cl437 : col 32 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl387 hu
    let p1 := fun hu => cl433 hu
    cl130 p0 p1 a0
  have cl439 : col 22 = 2 → False := fun a0 =>
    let p0 := fun hu => cl351 a0 hu
    cl437 p0
  have cl440 : col 15 ≠ 2 → col 26 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl398 hu a1 a0
    let p1 := fun hu => cl400 hu p0 a0
    cl429 p1
  have cl441 : col 26 ≠ 1 → col 26 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl106 a1 a0 hu)
    let p1 := fun hu => cl294 hu p0
    cl440 p1 a0
  have cl442 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl409 hu
    let p1 := fun hu => cl304 a0 hu
    let p2 := of_not_ne (fun hu => cl441 hu p1)
    let p3 := fun hu => cl365 p2 hu
    let p4 := fun hu => cl301 a0 hu
    let p5 := fun hu => cl435 hu
    let p6 := of_not_ne (fun hu => cl94 p4 p5 hu)
    let p7 := fun hu => cl354 p6 hu
    cl138 p0 p3 p7
  have cl443 : col 16 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl442 hu
    let p1 := fun hu => cl418 hu
    cl66 p0 p1 a0
  have cl444 : col 20 = 2 → False := fun a0 =>
    let p0 := fun hu => cl300 hu a0
    cl443 p0
  have cl445 : col 23 = 2 → False := fun a0 =>
    let p0 := fun hu => cl303 hu a0
    cl443 p0
  have cl448 : col 20 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl384 hu
    let p1 := fun hu => cl444 hu
    cl82 p0 a0 p1
  have cl449 : col 23 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl435 hu
    let p1 := fun hu => cl445 hu
    cl94 a0 p0 p1
  have cl452 : col 22 = 0 → False := fun a0 =>
    let p0 := fun hu => cl346 a0 hu
    cl449 p0
  have cl453 : col 22 = 1 → False := fun a0 =>
    let p0 := fun hu => cl341 hu a0
    cl448 p0
  have cl454 : False := 
    let p0 := fun hu => cl452 hu
    let p1 := fun hu => cl453 hu
    let p2 := fun hu => cl439 hu
    cl90 p0 p1 p2
  exact cl454
