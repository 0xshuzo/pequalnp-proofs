import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27463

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

end PEqualNP.Outside.L_lib_27463

open PEqualNP.Outside.L_lib_27463 in
theorem PEqualNP.Outside.L_lib_27463 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 13), (0, 26), (0, 33), (0, 35), (1, 17), (1, 25), (1, 28), (2, 14), (2, 19), (2, 22), (2, 36), (3, 17), (3, 31), (3, 37), (4, 8), (4, 10), (4, 13), (4, 26), (5, 9), (5, 18), (5, 20), (5, 21), (5, 27), (6, 17), (6, 20), (6, 31), (7, 12), (7, 13), (7, 20), (7, 21), (8, 9), (8, 17), (8, 32), (9, 10), (9, 16), (9, 30), (10, 12), (11, 12), (11, 13), (11, 24), (11, 33), (12, 16), (12, 26), (12, 32), (12, 35), (14, 17), (14, 25), (14, 32), (15, 17), (15, 19), (15, 22), (16, 33), (17, 18), (17, 23), (17, 27), (17, 29), (17, 36), (18, 22), (19, 25), (19, 29), (20, 34), (21, 22), (21, 36), (22, 23), (23, 24), (23, 28), (23, 34), (25, 37), (27, 34), (28, 31), (28, 37), (29, 37), (30, 32), (30, 33), (30, 35), (31, 34)] →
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
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 17) (col0 23) (col0 n)
  have h : ∀ e ∈ [(0, 13), (0, 26), (0, 33), (0, 35), (1, 17), (1, 25), (1, 28), (2, 14), (2, 19), (2, 22), (2, 36), (3, 17), (3, 31), (3, 37), (4, 8), (4, 10), (4, 13), (4, 26), (5, 9), (5, 18), (5, 20), (5, 21), (5, 27), (6, 17), (6, 20), (6, 31), (7, 12), (7, 13), (7, 20), (7, 21), (8, 9), (8, 17), (8, 32), (9, 10), (9, 16), (9, 30), (10, 12), (11, 12), (11, 13), (11, 24), (11, 33), (12, 16), (12, 26), (12, 32), (12, 35), (14, 17), (14, 25), (14, 32), (15, 17), (15, 19), (15, 22), (16, 33), (17, 18), (17, 23), (17, 27), (17, 29), (17, 36), (18, 22), (19, 25), (19, 29), (20, 34), (21, 22), (21, 36), (22, 23), (23, 24), (23, 28), (23, 34), (25, 37), (27, 34), (28, 31), (28, 37), (29, 37), (30, 32), (30, 33), (30, 35), (31, 34)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 17) (col0 23) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 17 = 0 := perm_left (col0 17) (col0 23)
  have cv0 : col 23 = 1 := perm_right (col0 17) (col0 23) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have e75 := (peel h).1
  have cl0 : col 17 ≠ 0 → False := fun h => h cu0
  have cl1 : col 23 ≠ 1 → False := fun h => h cv0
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
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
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
  have cl155 : col 0 = 1 → col 13 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl156 : col 0 = 2 → col 13 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl157 : col 0 = 0 → col 26 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl158 : col 0 = 1 → col 26 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl159 : col 0 = 2 → col 26 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl161 : col 0 = 1 → col 33 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl162 : col 0 = 2 → col 33 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl163 : col 0 = 0 → col 35 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl164 : col 0 = 1 → col 35 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl165 : col 0 = 2 → col 35 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl166 : col 1 = 0 → col 17 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl170 : col 1 = 1 → col 25 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl174 : col 1 = 2 → col 28 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl176 : col 2 = 1 → col 14 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl177 : col 2 = 2 → col 14 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl178 : col 2 = 0 → col 19 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl179 : col 2 = 1 → col 19 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl180 : col 2 = 2 → col 19 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl181 : col 2 = 0 → col 22 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl183 : col 2 = 2 → col 22 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl185 : col 2 = 1 → col 36 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl186 : col 2 = 2 → col 36 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl187 : col 3 = 0 → col 17 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl191 : col 3 = 1 → col 31 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl192 : col 3 = 2 → col 31 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl194 : col 3 = 1 → col 37 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl195 : col 3 = 2 → col 37 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl197 : col 4 = 1 → col 8 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl198 : col 4 = 2 → col 8 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl199 : col 4 = 0 → col 10 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl201 : col 4 = 2 → col 10 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl203 : col 4 = 1 → col 13 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl204 : col 4 = 2 → col 13 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl205 : col 4 = 0 → col 26 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl206 : col 4 = 1 → col 26 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl207 : col 4 = 2 → col 26 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl208 : col 5 = 0 → col 9 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl209 : col 5 = 1 → col 9 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl212 : col 5 = 1 → col 18 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl214 : col 5 = 0 → col 20 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl215 : col 5 = 1 → col 20 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl216 : col 5 = 2 → col 20 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl217 : col 5 = 0 → col 21 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl218 : col 5 = 1 → col 21 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl219 : col 5 = 2 → col 21 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl221 : col 5 = 1 → col 27 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl223 : col 6 = 0 → col 17 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl227 : col 6 = 1 → col 20 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl228 : col 6 = 2 → col 20 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl230 : col 6 = 1 → col 31 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl231 : col 6 = 2 → col 31 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl232 : col 7 = 0 → col 12 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl233 : col 7 = 1 → col 12 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl235 : col 7 = 0 → col 13 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl238 : col 7 = 0 → col 20 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl239 : col 7 = 1 → col 20 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl240 : col 7 = 2 → col 20 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl241 : col 7 = 0 → col 21 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl242 : col 7 = 1 → col 21 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl243 : col 7 = 2 → col 21 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl245 : col 8 = 1 → col 9 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl246 : col 8 = 2 → col 9 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl247 : col 8 = 0 → col 17 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl251 : col 8 = 1 → col 32 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl252 : col 8 = 2 → col 32 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl253 : col 9 = 0 → col 10 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl254 : col 9 = 1 → col 10 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl255 : col 9 = 2 → col 10 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl256 : col 9 = 0 → col 16 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl257 : col 9 = 1 → col 16 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl258 : col 9 = 2 → col 16 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl259 : col 9 = 0 → col 30 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl260 : col 9 = 1 → col 30 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl261 : col 9 = 2 → col 30 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl263 : col 10 = 1 → col 12 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl264 : col 10 = 2 → col 12 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl266 : col 11 = 1 → col 12 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl267 : col 11 = 2 → col 12 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl269 : col 11 = 1 → col 13 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl270 : col 11 = 2 → col 13 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl274 : col 11 = 0 → col 33 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl277 : col 12 = 0 → col 16 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl278 : col 12 = 1 → col 16 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl279 : col 12 = 2 → col 16 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl280 : col 12 = 0 → col 26 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl281 : col 12 = 1 → col 26 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl282 : col 12 = 2 → col 26 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl283 : col 12 = 0 → col 32 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl284 : col 12 = 1 → col 32 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl285 : col 12 = 2 → col 32 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl287 : col 12 = 1 → col 35 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl288 : col 12 = 2 → col 35 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl289 : col 14 = 0 → col 17 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl293 : col 14 = 1 → col 25 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl294 : col 14 = 2 → col 25 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl296 : col 14 = 1 → col 32 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl297 : col 14 = 2 → col 32 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl298 : col 15 = 0 → col 17 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl302 : col 15 = 1 → col 19 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl306 : col 15 = 2 → col 22 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl307 : col 16 = 0 → col 33 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl309 : col 16 = 2 → col 33 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl310 : col 17 = 0 → col 18 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl316 : col 17 = 0 → col 27 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl319 : col 17 = 0 → col 29 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl322 : col 17 = 0 → col 36 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl327 : col 18 = 2 → col 22 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl328 : col 19 = 0 → col 25 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl330 : col 19 = 2 → col 25 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl332 : col 19 = 1 → col 29 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl333 : col 19 = 2 → col 29 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl334 : col 20 = 0 → col 34 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl336 : col 20 = 2 → col 34 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl337 : col 21 = 0 → col 22 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl339 : col 21 = 2 → col 22 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl341 : col 21 = 1 → col 36 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl342 : col 21 = 2 → col 36 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl344 : col 22 = 1 → col 23 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl350 : col 23 = 1 → col 28 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl353 : col 23 = 1 → col 34 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl355 : col 25 = 0 → col 37 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl356 : col 25 = 1 → col 37 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl357 : col 25 = 2 → col 37 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl360 : col 27 = 2 → col 34 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl361 : col 28 = 0 → col 31 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl363 : col 28 = 2 → col 31 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl364 : col 28 = 0 → col 37 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl366 : col 28 = 2 → col 37 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl368 : col 29 = 1 → col 37 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl369 : col 29 = 2 → col 37 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl370 : col 30 = 0 → col 32 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl371 : col 30 = 1 → col 32 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl374 : col 30 = 1 → col 33 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl375 : col 30 = 2 → col 33 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl376 : col 30 = 0 → col 35 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl377 : col 30 = 1 → col 35 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl378 : col 30 = 2 → col 35 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl379 : col 31 = 0 → col 34 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl381 : col 31 = 2 → col 34 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl386 : col 1 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl166 a0 p0
  have cl387 : col 3 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl187 a0 p0
  have cl388 : col 6 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl223 a0 p0
  have cl389 : col 8 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl247 a0 p0
  have cl390 : col 14 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl289 a0 p0
  have cl391 : col 15 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl298 a0 p0
  have cl392 : col 18 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl310 p0 a0
  have cl393 : col 27 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl316 p0 a0
  have cl394 : col 29 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl319 p0 a0
  have cl395 : col 36 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl322 p0 a0
  have cl396 : col 22 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl344 a0 p0
  have cl398 : col 28 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl350 p0 a0
  have cl399 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl353 p0 a0
  have cl400 : col 32 = 2 → col 35 = 2 → col 36 = 2 → col 20 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl392 hu
    let p1 := fun hu => cl390 hu
    let p2 := fun hu => cl297 hu a0
    let p3 := of_not_ne (fun hu => cl58 p1 hu p2)
    let p4 := fun hu => cl176 hu p3
    let p5 := fun hu => cl186 hu a2
    let p6 := of_not_ne (fun hu => cl10 hu p4 p5)
    let p7 := fun hu => cl181 p6 hu
    let p8 := fun hu => cl396 hu
    let p9 := of_not_ne (fun hu => cl90 p7 p8 hu)
    let p10 := fun hu => cl327 hu p9
    let p11 := of_not_ne (fun hu => cl74 p0 hu p10)
    let p12 := fun hu => cl212 hu p11
    let p13 := fun hu => cl216 hu a3
    let p14 := of_not_ne (fun hu => cl22 hu p12 p13)
    let p15 := fun hu => cl217 p14 hu
    let p16 := fun hu => cl342 hu a2
    let p17 := of_not_ne (fun hu => cl86 p15 hu p16)
    let p18 := fun hu => cl242 hu p17
    let p19 := fun hu => cl240 hu a3
    let p20 := of_not_ne (fun hu => cl30 hu p18 p19)
    let p21 := fun hu => cl232 p20 hu
    let p22 := fun hu => cl285 hu a0
    let p23 := of_not_ne (fun hu => cl50 p21 hu p22)
    let p24 := fun hu => cl281 p23 hu
    let p25 := fun hu => cl263 hu p23
    let p26 := fun hu => cl208 p14 hu
    let p27 := fun hu => cl389 hu
    let p28 := fun hu => cl252 hu a0
    let p29 := of_not_ne (fun hu => cl34 p27 hu p28)
    let p30 := fun hu => cl245 p29 hu
    let p31 := of_not_ne (fun hu => cl38 p26 p30 hu)
    let p32 := fun hu => cl255 p31 hu
    let p33 := of_not_ne (fun hu => cl42 hu p25 p32)
    let p34 := fun hu => cl199 hu p33
    let p35 := fun hu => cl197 hu p29
    let p36 := of_not_ne (fun hu => cl18 p34 p35 hu)
    let p37 := fun hu => cl207 p36 hu
    let p38 := of_not_ne (fun hu => cl106 hu p24 p37)
    let p39 := fun hu => cl157 hu p38
    let p40 := fun hu => cl235 p20 hu
    let p41 := fun hu => cl204 p36 hu
    let p42 := of_not_ne (fun hu => cl54 p40 hu p41)
    let p43 := fun hu => cl155 hu p42
    let p44 := fun hu => cl165 hu a1
    cl2 p39 p43 p44
  have cl401 : col 26 = 0 → col 16 ≠ 2 → col 32 ≠ 2 → col 30 ≠ 2 → col 12 ≠ 2 → col 0 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl389 hu
    let p1 := fun hu => cl205 hu a0
    let p2 := fun hu => cl280 hu a0
    let p3 := of_not_ne (fun hu => cl50 p2 hu a4)
    let p4 := fun hu => cl233 hu p3
    let p5 := of_not_ne (fun hu => cl30 hu p4 a6)
    let p6 := fun hu => cl235 p5 hu
    let p7 := fun hu => cl157 hu a0
    let p8 := of_not_ne (fun hu => cl2 p7 hu a5)
    let p9 := fun hu => cl155 p8 hu
    let p10 := of_not_ne (fun hu => cl54 p6 p9 hu)
    let p11 := fun hu => cl204 hu p10
    let p12 := of_not_ne (fun hu => cl18 p1 hu p11)
    let p13 := fun hu => cl197 p12 hu
    let p14 := fun hu => cl278 p3 hu
    let p15 := of_not_ne (fun hu => cl66 hu p14 a1)
    let p16 := fun hu => cl256 hu p15
    let p17 := fun hu => cl284 p3 hu
    let p18 := of_not_ne (fun hu => cl130 hu p17 a2)
    let p19 := fun hu => cl370 hu p18
    let p20 := of_not_ne (fun hu => cl122 p19 hu a3)
    let p21 := fun hu => cl260 hu p20
    let p22 := of_not_ne (fun hu => cl38 p16 p21 hu)
    let p23 := fun hu => cl246 hu p22
    cl34 p0 p13 p23
  have cl402 : col 12 = 0 → col 16 ≠ 2 → col 32 ≠ 2 → col 30 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl283 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a2)
    let p2 := fun hu => cl371 hu p1
    let p3 := of_not_ne (fun hu => cl122 hu p2 a3)
    let p4 := fun hu => cl259 hu p3
    let p5 := fun hu => cl277 a0 hu
    let p6 := of_not_ne (fun hu => cl66 p5 hu a1)
    let p7 := fun hu => cl257 hu p6
    let p8 := fun hu => cl389 hu
    let p9 := fun hu => cl251 hu p1
    let p10 := of_not_ne (fun hu => cl34 p8 p9 hu)
    let p11 := fun hu => cl246 p10 hu
    cl38 p4 p7 p11
  have cl403 : col 16 ≠ 2 → col 32 ≠ 2 → col 7 ≠ 2 → col 30 ≠ 2 → col 12 ≠ 2 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl402 hu a0 a1 a3
    let p1 := of_not_ne (fun hu => cl50 p0 hu a4)
    let p2 := fun hu => cl263 hu p1
    let p3 := fun hu => cl278 p1 hu
    let p4 := of_not_ne (fun hu => cl66 hu p3 a0)
    let p5 := fun hu => cl256 hu p4
    let p6 := fun hu => cl284 p1 hu
    let p7 := of_not_ne (fun hu => cl130 hu p6 a1)
    let p8 := fun hu => cl370 hu p7
    let p9 := of_not_ne (fun hu => cl122 p8 hu a3)
    let p10 := fun hu => cl260 hu p9
    let p11 := of_not_ne (fun hu => cl38 p5 p10 hu)
    let p12 := fun hu => cl255 p11 hu
    let p13 := of_not_ne (fun hu => cl42 hu p2 p12)
    let p14 := fun hu => cl199 hu p13
    let p15 := fun hu => cl389 hu
    let p16 := fun hu => cl246 hu p11
    let p17 := of_not_ne (fun hu => cl34 p15 hu p16)
    let p18 := fun hu => cl197 hu p17
    let p19 := fun hu => cl401 hu a0 a1 a3 a4 a5 a2
    let p20 := fun hu => cl281 p1 hu
    let p21 := of_not_ne (fun hu => cl106 p19 p20 hu)
    let p22 := fun hu => cl207 hu p21
    cl18 p14 p18 p22
  have cl404 : col 12 = 1 → col 9 ≠ 2 → col 32 ≠ 2 → col 30 ≠ 2 → col 21 ≠ 2 → col 20 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl233 hu a0
    let p1 := fun hu => cl240 hu a5
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl241 p2 hu
    let p4 := of_not_ne (fun hu => cl86 p3 hu a4)
    let p5 := fun hu => cl218 hu p4
    let p6 := fun hu => cl216 hu a5
    let p7 := of_not_ne (fun hu => cl22 hu p5 p6)
    let p8 := fun hu => cl284 a0 hu
    let p9 := of_not_ne (fun hu => cl130 hu p8 a2)
    let p10 := fun hu => cl370 hu p9
    let p11 := of_not_ne (fun hu => cl122 p10 hu a3)
    let p12 := fun hu => cl260 hu p11
    let p13 := of_not_ne (fun hu => cl38 hu p12 a1)
    cl208 p7 p13
  have cl405 : col 35 = 2 → col 36 = 2 → col 20 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl400 hu a0 a1 a2
    let p1 := fun hu => cl240 hu a2
    let p2 := fun hu => cl378 hu a0
    let p3 := fun hu => cl288 hu a0
    let p4 := fun hu => cl165 hu a0
    let p5 := of_not_ne (fun hu => cl403 hu p0 p1 p2 p3 p4)
    let p6 := fun hu => cl258 hu p5
    let p7 := fun hu => cl342 hu a1
    let p8 := fun hu => cl404 hu p6 p0 p2 p7 a2
    let p9 := of_not_ne (fun hu => cl50 hu p8 p3)
    let p10 := fun hu => cl232 hu p9
    let p11 := of_not_ne (fun hu => cl30 p10 hu p1)
    let p12 := fun hu => cl242 p11 hu
    let p13 := of_not_ne (fun hu => cl86 hu p12 p7)
    let p14 := fun hu => cl217 hu p13
    let p15 := fun hu => cl216 hu a2
    let p16 := of_not_ne (fun hu => cl22 p14 hu p15)
    let p17 := fun hu => cl283 p9 hu
    let p18 := of_not_ne (fun hu => cl130 p17 hu p0)
    let p19 := fun hu => cl371 hu p18
    let p20 := of_not_ne (fun hu => cl122 hu p19 p2)
    let p21 := fun hu => cl259 hu p20
    let p22 := of_not_ne (fun hu => cl38 p21 hu p6)
    cl209 p16 p22
  have cl406 : col 9 = 1 → col 12 ≠ 1 → col 36 = 2 → col 20 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl254 a0 hu
    let p1 := fun hu => cl209 hu a0
    let p2 := fun hu => cl216 hu a3
    let p3 := of_not_ne (fun hu => cl22 hu p1 p2)
    let p4 := fun hu => cl217 p3 hu
    let p5 := fun hu => cl342 hu a2
    let p6 := of_not_ne (fun hu => cl86 p4 hu p5)
    let p7 := fun hu => cl242 hu p6
    let p8 := fun hu => cl240 hu a3
    let p9 := of_not_ne (fun hu => cl30 hu p7 p8)
    let p10 := fun hu => cl232 p9 hu
    let p11 := of_not_ne (fun hu => cl50 p10 a1 hu)
    let p12 := fun hu => cl264 hu p11
    let p13 := of_not_ne (fun hu => cl42 hu p0 p12)
    let p14 := fun hu => cl199 hu p13
    let p15 := fun hu => cl389 hu
    let p16 := fun hu => cl245 hu a0
    let p17 := of_not_ne (fun hu => cl34 p15 p16 hu)
    let p18 := fun hu => cl198 hu p17
    let p19 := of_not_ne (fun hu => cl18 p14 hu p18)
    let p20 := fun hu => cl206 p19 hu
    let p21 := fun hu => cl282 p11 hu
    let p22 := of_not_ne (fun hu => cl106 hu p20 p21)
    let p23 := fun hu => cl157 hu p22
    let p24 := fun hu => cl235 p9 hu
    let p25 := fun hu => cl203 p19 hu
    let p26 := of_not_ne (fun hu => cl54 p24 p25 hu)
    let p27 := fun hu => cl156 hu p26
    let p28 := of_not_ne (fun hu => cl2 p23 hu p27)
    let p29 := fun hu => cl164 p28 hu
    let p30 := fun hu => cl405 hu a2 a3
    let p31 := of_not_ne (fun hu => cl142 hu p29 p30)
    let p32 := fun hu => cl376 hu p31
    let p33 := fun hu => cl260 a0 hu
    let p34 := fun hu => cl257 a0 hu
    let p35 := fun hu => cl279 p11 hu
    let p36 := of_not_ne (fun hu => cl66 hu p34 p35)
    let p37 := fun hu => cl307 p36 hu
    let p38 := fun hu => cl161 p28 hu
    let p39 := of_not_ne (fun hu => cl134 p37 p38 hu)
    let p40 := fun hu => cl375 hu p39
    cl122 p32 p33 p40
  have cl407 : col 5 = 1 → col 21 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl218 a0 hu
    let p1 := of_not_ne (fun hu => cl86 hu p0 a1)
    let p2 := fun hu => cl337 p1 hu
    let p3 := fun hu => cl396 hu
    let p4 := fun hu => cl392 hu
    let p5 := fun hu => cl212 a0 hu
    let p6 := of_not_ne (fun hu => cl74 p4 p5 hu)
    let p7 := fun hu => cl327 p6 hu
    cl90 p2 p3 p7
  have cl408 : col 0 = 1 → col 26 ≠ 2 → col 4 ≠ 1 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl158 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu p0 a1)
    let p2 := fun hu => cl205 hu p1
    let p3 := fun hu => cl155 a0 hu
    let p4 := of_not_ne (fun hu => cl54 a3 p3 hu)
    let p5 := fun hu => cl204 hu p4
    cl18 p2 a2 p5
  have cl409 : col 12 ≠ 1 → col 32 ≠ 2 → col 36 = 2 → col 20 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl389 hu
    let p1 := fun hu => cl342 hu a2
    let p2 := fun hu => cl407 hu p1
    let p3 := fun hu => cl216 hu a3
    let p4 := of_not_ne (fun hu => cl22 hu p2 p3)
    let p5 := fun hu => cl208 p4 hu
    let p6 := fun hu => cl406 hu a0 a2 a3
    let p7 := of_not_ne (fun hu => cl38 p5 p6 hu)
    let p8 := fun hu => cl246 hu p7
    let p9 := of_not_ne (fun hu => cl34 p0 hu p8)
    let p10 := fun hu => cl251 p9 hu
    let p11 := of_not_ne (fun hu => cl130 hu p10 a1)
    let p12 := fun hu => cl370 hu p11
    let p13 := fun hu => cl261 p7 hu
    let p14 := of_not_ne (fun hu => cl122 p12 hu p13)
    let p15 := fun hu => cl374 p14 hu
    let p16 := fun hu => cl377 p14 hu
    let p17 := fun hu => cl405 hu a2 a3
    let p18 := of_not_ne (fun hu => cl142 hu p16 p17)
    let p19 := fun hu => cl163 hu p18
    let p20 := fun hu => cl258 p7 hu
    let p21 := fun hu => cl402 hu p20 a1 p13
    let p22 := of_not_ne (fun hu => cl50 p21 a0 hu)
    let p23 := fun hu => cl282 p22 hu
    let p24 := fun hu => cl197 hu p9
    let p25 := fun hu => cl217 p4 hu
    let p26 := of_not_ne (fun hu => cl86 p25 hu p1)
    let p27 := fun hu => cl242 hu p26
    let p28 := fun hu => cl240 hu a3
    let p29 := of_not_ne (fun hu => cl30 hu p27 p28)
    let p30 := fun hu => cl235 p29 hu
    let p31 := fun hu => cl408 hu p23 p24 p30
    let p32 := of_not_ne (fun hu => cl2 p19 p31 hu)
    let p33 := fun hu => cl162 p32 hu
    let p34 := of_not_ne (fun hu => cl134 hu p15 p33)
    let p35 := fun hu => cl274 hu p34
    let p36 := fun hu => cl156 p32 hu
    let p37 := of_not_ne (fun hu => cl54 p30 hu p36)
    let p38 := fun hu => cl269 hu p37
    let p39 := fun hu => cl267 hu p22
    cl46 p35 p38 p39
  have cl410 : col 0 = 2 → col 30 ≠ 0 → col 26 ≠ 1 → col 16 ≠ 1 → col 13 ≠ 0 → col 9 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl389 hu
    let p1 := fun hu => cl159 a0 hu
    let p2 := of_not_ne (fun hu => cl106 hu a2 p1)
    let p3 := fun hu => cl205 hu p2
    let p4 := fun hu => cl156 a0 hu
    let p5 := of_not_ne (fun hu => cl54 a4 hu p4)
    let p6 := fun hu => cl203 hu p5
    let p7 := of_not_ne (fun hu => cl18 p3 p6 hu)
    let p8 := fun hu => cl198 p7 hu
    let p9 := of_not_ne (fun hu => cl34 p0 hu p8)
    let p10 := fun hu => cl245 p9 hu
    let p11 := of_not_ne (fun hu => cl38 a5 p10 hu)
    let p12 := fun hu => cl258 p11 hu
    let p13 := of_not_ne (fun hu => cl66 hu a3 p12)
    let p14 := fun hu => cl307 p13 hu
    let p15 := fun hu => cl261 p11 hu
    let p16 := of_not_ne (fun hu => cl122 a1 hu p15)
    let p17 := fun hu => cl374 p16 hu
    let p18 := fun hu => cl162 a0 hu
    cl134 p14 p17 p18
  have cl411 : col 32 ≠ 2 → col 36 = 2 → col 20 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl409 hu a0 a1 a2)
    let p1 := fun hu => cl266 hu p0
    let p2 := fun hu => cl233 hu p0
    let p3 := fun hu => cl240 hu a2
    let p4 := of_not_ne (fun hu => cl30 hu p2 p3)
    let p5 := fun hu => cl235 p4 hu
    let p6 := fun hu => cl287 p0 hu
    let p7 := fun hu => cl405 hu a1 a2
    let p8 := of_not_ne (fun hu => cl142 hu p6 p7)
    let p9 := fun hu => cl163 hu p8
    let p10 := fun hu => cl284 p0 hu
    let p11 := of_not_ne (fun hu => cl130 hu p10 a0)
    let p12 := fun hu => cl370 hu p11
    let p13 := fun hu => cl281 p0 hu
    let p14 := fun hu => cl278 p0 hu
    let p15 := fun hu => cl342 hu a1
    let p16 := fun hu => cl407 hu p15
    let p17 := fun hu => cl216 hu a2
    let p18 := of_not_ne (fun hu => cl22 hu p16 p17)
    let p19 := fun hu => cl208 p18 hu
    let p20 := fun hu => cl410 hu p12 p13 p14 p5 p19
    let p21 := of_not_ne (fun hu => cl2 p9 hu p20)
    let p22 := fun hu => cl155 p21 hu
    let p23 := of_not_ne (fun hu => cl54 p5 p22 hu)
    let p24 := fun hu => cl270 hu p23
    let p25 := of_not_ne (fun hu => cl46 hu p1 p24)
    let p26 := fun hu => cl274 p25 hu
    let p27 := fun hu => cl161 p21 hu
    let p28 := of_not_ne (fun hu => cl134 p26 p27 hu)
    let p29 := fun hu => cl309 hu p28
    let p30 := fun hu => cl375 hu p28
    let p31 := fun hu => cl53 p0 hu
    cl403 p29 a0 p3 p30 p31 p20
  have cl412 : col 36 = 2 → col 20 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl342 hu a0
    let p1 := fun hu => cl407 hu p0
    let p2 := fun hu => cl216 hu a1
    let p3 := of_not_ne (fun hu => cl22 hu p1 p2)
    let p4 := fun hu => cl217 p3 hu
    let p5 := of_not_ne (fun hu => cl86 p4 hu p0)
    let p6 := fun hu => cl242 hu p5
    let p7 := fun hu => cl240 hu a1
    let p8 := of_not_ne (fun hu => cl30 hu p6 p7)
    let p9 := fun hu => cl232 p8 hu
    let p10 := of_not_ne (fun hu => cl411 hu a0 a1)
    let p11 := fun hu => cl285 hu p10
    let p12 := of_not_ne (fun hu => cl50 p9 hu p11)
    let p13 := fun hu => cl287 p12 hu
    let p14 := fun hu => cl405 hu a0 a1
    let p15 := of_not_ne (fun hu => cl142 hu p13 p14)
    let p16 := fun hu => cl163 hu p15
    let p17 := fun hu => cl376 hu p15
    let p18 := fun hu => cl281 p12 hu
    let p19 := fun hu => cl278 p12 hu
    let p20 := fun hu => cl235 p8 hu
    let p21 := fun hu => cl208 p3 hu
    let p22 := fun hu => cl410 hu p17 p18 p19 p20 p21
    let p23 := of_not_ne (fun hu => cl2 p16 hu p22)
    let p24 := fun hu => cl263 hu p12
    let p25 := fun hu => cl389 hu
    let p26 := fun hu => cl252 hu p10
    let p27 := of_not_ne (fun hu => cl34 p25 hu p26)
    let p28 := fun hu => cl245 p27 hu
    let p29 := of_not_ne (fun hu => cl38 p21 p28 hu)
    let p30 := fun hu => cl255 p29 hu
    let p31 := of_not_ne (fun hu => cl42 hu p24 p30)
    let p32 := fun hu => cl199 hu p31
    let p33 := fun hu => cl197 hu p27
    let p34 := of_not_ne (fun hu => cl18 p32 p33 hu)
    let p35 := fun hu => cl207 p34 hu
    cl408 p23 p35 p33 p20
  have cl413 : col 2 = 2 → col 37 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl394 hu
    let p1 := fun hu => cl369 hu a1
    let p2 := of_not_ne (fun hu => cl118 p0 hu p1)
    let p3 := fun hu => cl332 hu p2
    let p4 := fun hu => cl180 a0 hu
    let p5 := of_not_ne (fun hu => cl78 hu p3 p4)
    let p6 := fun hu => cl390 hu
    let p7 := fun hu => cl177 a0 hu
    let p8 := of_not_ne (fun hu => cl58 p6 hu p7)
    let p9 := fun hu => cl293 p8 hu
    let p10 := fun hu => cl357 hu a1
    let p11 := of_not_ne (fun hu => cl102 hu p9 p10)
    cl328 p5 p11
  have cl414 : col 37 = 2 → False := fun a0 =>
    let p0 := fun hu => cl395 hu
    let p1 := fun hu => cl399 hu
    let p2 := fun hu => cl398 hu
    let p3 := fun hu => cl366 hu a0
    let p4 := of_not_ne (fun hu => cl114 hu p2 p3)
    let p5 := fun hu => cl361 p4 hu
    let p6 := fun hu => cl387 hu
    let p7 := fun hu => cl195 hu a0
    let p8 := of_not_ne (fun hu => cl14 p6 hu p7)
    let p9 := fun hu => cl191 p8 hu
    let p10 := of_not_ne (fun hu => cl126 p5 p9 hu)
    let p11 := fun hu => cl381 p10 hu
    let p12 := of_not_ne (fun hu => cl138 hu p1 p11)
    let p13 := fun hu => cl334 hu p12
    let p14 := fun hu => cl388 hu
    let p15 := fun hu => cl231 hu p10
    let p16 := of_not_ne (fun hu => cl26 p14 hu p15)
    let p17 := fun hu => cl227 p16 hu
    let p18 := of_not_ne (fun hu => cl82 p13 p17 hu)
    let p19 := fun hu => cl412 hu p18
    let p20 := of_not_ne (fun hu => cl146 p0 hu p19)
    let p21 := fun hu => cl185 hu p20
    let p22 := fun hu => cl413 hu a0
    let p23 := of_not_ne (fun hu => cl10 hu p21 p22)
    let p24 := fun hu => cl181 p23 hu
    let p25 := fun hu => cl396 hu
    let p26 := of_not_ne (fun hu => cl90 p24 p25 hu)
    let p27 := fun hu => cl339 hu p26
    let p28 := fun hu => cl407 hu p27
    let p29 := fun hu => cl216 hu p18
    let p30 := of_not_ne (fun hu => cl22 hu p28 p29)
    let p31 := fun hu => cl341 hu p20
    let p32 := of_not_ne (fun hu => cl86 hu p31 p27)
    cl217 p30 p32
  have cl415 : col 19 = 2 → col 25 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl330 a0 hu
    let p1 := of_not_ne (fun hu => cl102 hu a1 p0)
    let p2 := fun hu => cl355 p1 hu
    let p3 := fun hu => cl394 hu
    let p4 := fun hu => cl333 a0 hu
    let p5 := of_not_ne (fun hu => cl118 p3 hu p4)
    let p6 := fun hu => cl368 p5 hu
    let p7 := fun hu => cl414 hu
    cl150 p2 p6 p7
  have cl416 : col 0 = 1 → col 9 ≠ 0 → col 30 ≠ 0 → col 12 = 1 → col 13 ≠ 0 → col 0 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl389 hu
    let p1 := fun hu => cl266 hu a3
    let p2 := fun hu => cl155 a0 hu
    let p3 := of_not_ne (fun hu => cl54 a4 p2 hu)
    let p4 := fun hu => cl270 hu p3
    let p5 := of_not_ne (fun hu => cl46 hu p1 p4)
    let p6 := fun hu => cl274 p5 hu
    let p7 := fun hu => cl161 a0 hu
    let p8 := of_not_ne (fun hu => cl134 p6 p7 hu)
    let p9 := fun hu => cl309 hu p8
    let p10 := fun hu => cl375 hu p8
    let p11 := fun hu => cl53 a3 hu
    let p12 := of_not_ne (fun hu => cl403 p9 hu a6 p10 p11 a5)
    let p13 := fun hu => cl252 hu p12
    let p14 := of_not_ne (fun hu => cl34 p0 hu p13)
    let p15 := fun hu => cl197 hu p14
    let p16 := fun hu => cl204 hu p3
    let p17 := of_not_ne (fun hu => cl18 hu p15 p16)
    let p18 := fun hu => cl263 hu a3
    let p19 := of_not_ne (fun hu => cl122 a2 hu p10)
    let p20 := fun hu => cl260 hu p19
    let p21 := of_not_ne (fun hu => cl38 a1 p20 hu)
    let p22 := fun hu => cl255 p21 hu
    let p23 := of_not_ne (fun hu => cl42 hu p18 p22)
    cl199 p17 p23
  have cl417 : col 9 ≠ 0 → col 30 ≠ 0 → col 12 = 1 → col 13 ≠ 0 → col 0 ≠ 2 → col 7 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl263 hu a2
    let p1 := fun hu => cl416 hu a0 a1 a2 a3 a4 a5
    let p2 := of_not_ne (fun hu => cl2 hu p1 a4)
    let p3 := fun hu => cl163 p2 hu
    let p4 := fun hu => cl287 a2 hu
    let p5 := of_not_ne (fun hu => cl142 p3 p4 hu)
    let p6 := fun hu => cl378 hu p5
    let p7 := of_not_ne (fun hu => cl122 a1 hu p6)
    let p8 := fun hu => cl260 hu p7
    let p9 := of_not_ne (fun hu => cl38 a0 p8 hu)
    let p10 := fun hu => cl255 p9 hu
    let p11 := of_not_ne (fun hu => cl42 hu p0 p10)
    let p12 := fun hu => cl199 hu p11
    let p13 := fun hu => cl389 hu
    let p14 := fun hu => cl246 hu p9
    let p15 := of_not_ne (fun hu => cl34 p13 hu p14)
    let p16 := fun hu => cl197 hu p15
    let p17 := fun hu => cl157 p2 hu
    let p18 := fun hu => cl281 a2 hu
    let p19 := of_not_ne (fun hu => cl106 p17 p18 hu)
    let p20 := fun hu => cl207 hu p19
    cl18 p12 p16 p20
  have cl418 : col 20 = 2 → col 31 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl399 hu
    let p1 := fun hu => cl336 a0 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl379 hu p2
    let p4 := fun hu => cl388 hu
    let p5 := fun hu => cl228 hu a0
    let p6 := of_not_ne (fun hu => cl26 p4 hu p5)
    let p7 := fun hu => cl230 p6 hu
    cl126 p3 p7 a1
  have cl419 : col 12 = 1 → col 13 ≠ 0 → col 0 ≠ 2 → col 20 ≠ 2 → col 7 ≠ 2 → col 5 ≠ 2 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl263 hu a0
    let p1 := fun hu => cl233 hu a0
    let p2 := of_not_ne (fun hu => cl30 hu p1 a4)
    let p3 := fun hu => cl238 p2 hu
    let p4 := of_not_ne (fun hu => cl82 p3 hu a3)
    let p5 := fun hu => cl215 hu p4
    let p6 := of_not_ne (fun hu => cl22 hu p5 a5)
    let p7 := fun hu => cl208 p6 hu
    let p8 := fun hu => cl389 hu
    let p9 := of_not_ne (fun hu => cl417 p7 hu a0 a1 a2 a4)
    let p10 := fun hu => cl370 p9 hu
    let p11 := of_not_ne (fun hu => cl130 p10 a6 hu)
    let p12 := fun hu => cl252 hu p11
    let p13 := of_not_ne (fun hu => cl34 p8 hu p12)
    let p14 := fun hu => cl245 p13 hu
    let p15 := of_not_ne (fun hu => cl38 p7 p14 hu)
    let p16 := fun hu => cl255 p15 hu
    let p17 := of_not_ne (fun hu => cl42 hu p0 p16)
    let p18 := fun hu => cl199 hu p17
    let p19 := fun hu => cl197 hu p13
    let p20 := of_not_ne (fun hu => cl18 p18 p19 hu)
    let p21 := fun hu => cl207 p20 hu
    let p22 := fun hu => cl408 hu p21 p19 a1
    let p23 := of_not_ne (fun hu => cl2 hu p22 a2)
    let p24 := fun hu => cl281 a0 hu
    let p25 := of_not_ne (fun hu => cl106 hu p24 p21)
    cl157 p23 p25
  have cl420 : col 0 = 0 → col 30 ≠ 0 → col 35 ≠ 2 → col 26 ≠ 2 → col 10 ≠ 2 → col 9 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl163 a0 hu
    let p1 := of_not_ne (fun hu => cl142 p0 hu a2)
    let p2 := fun hu => cl377 hu p1
    let p3 := of_not_ne (fun hu => cl122 a1 p2 hu)
    let p4 := fun hu => cl261 hu p3
    let p5 := of_not_ne (fun hu => cl38 a5 hu p4)
    let p6 := fun hu => cl254 p5 hu
    let p7 := of_not_ne (fun hu => cl42 hu p6 a4)
    let p8 := fun hu => cl199 hu p7
    let p9 := fun hu => cl157 a0 hu
    let p10 := of_not_ne (fun hu => cl106 p9 hu a3)
    let p11 := fun hu => cl206 hu p10
    let p12 := fun hu => cl389 hu
    let p13 := fun hu => cl245 hu p5
    let p14 := of_not_ne (fun hu => cl34 p12 p13 hu)
    let p15 := fun hu => cl198 hu p14
    cl18 p8 p11 p15
  have cl421 : col 20 = 1 → col 12 ≠ 1 → col 13 ≠ 0 → col 0 ≠ 2 → col 21 = 2 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl215 hu a0
    let p1 := fun hu => cl219 hu a4
    let p2 := of_not_ne (fun hu => cl22 hu p0 p1)
    let p3 := fun hu => cl208 p2 hu
    let p4 := fun hu => cl389 hu
    let p5 := fun hu => cl239 hu a0
    let p6 := fun hu => cl243 hu a4
    let p7 := of_not_ne (fun hu => cl30 hu p5 p6)
    let p8 := fun hu => cl232 p7 hu
    let p9 := of_not_ne (fun hu => cl50 p8 a1 hu)
    let p10 := fun hu => cl285 p9 hu
    let p11 := of_not_ne (fun hu => cl130 hu a5 p10)
    let p12 := fun hu => cl370 hu p11
    let p13 := fun hu => cl288 p9 hu
    let p14 := fun hu => cl282 p9 hu
    let p15 := fun hu => cl264 hu p9
    let p16 := fun hu => cl420 hu p12 p13 p14 p15 p3
    let p17 := of_not_ne (fun hu => cl2 p16 hu a3)
    let p18 := of_not_ne (fun hu => cl408 p17 p14 hu a2)
    let p19 := fun hu => cl197 p18 hu
    let p20 := of_not_ne (fun hu => cl34 p4 p19 hu)
    let p21 := fun hu => cl246 p20 hu
    let p22 := of_not_ne (fun hu => cl38 p3 hu p21)
    let p23 := fun hu => cl257 p22 hu
    let p24 := fun hu => cl279 p9 hu
    let p25 := of_not_ne (fun hu => cl66 hu p23 p24)
    let p26 := fun hu => cl307 p25 hu
    let p27 := fun hu => cl161 p17 hu
    let p28 := fun hu => cl260 p22 hu
    let p29 := of_not_ne (fun hu => cl122 p12 p28 hu)
    let p30 := fun hu => cl375 p29 hu
    cl134 p26 p27 p30
  have cl422 : col 20 = 0 → col 5 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl393 hu
    let p1 := fun hu => cl214 hu a0
    let p2 := of_not_ne (fun hu => cl22 p1 hu a1)
    let p3 := fun hu => cl221 p2 hu
    let p4 := fun hu => cl334 a0 hu
    let p5 := fun hu => cl399 hu
    let p6 := of_not_ne (fun hu => cl138 p4 p5 hu)
    let p7 := fun hu => cl360 hu p6
    cl110 p0 p3 p7
  have cl423 : col 0 ≠ 2 → col 20 ≠ 2 → col 21 = 2 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl219 hu a2
    let p1 := fun hu => cl422 hu p0
    let p2 := of_not_ne (fun hu => cl82 p1 hu a1)
    let p3 := fun hu => cl239 hu p2
    let p4 := fun hu => cl243 hu a2
    let p5 := of_not_ne (fun hu => cl30 hu p3 p4)
    let p6 := fun hu => cl235 p5 hu
    let p7 := fun hu => cl419 hu p6 a0 a1 p4 p0 a3
    cl421 p2 p7 p6 a0 a2 a3
  have cl424 : col 12 = 2 → col 11 ≠ 1 → col 4 ≠ 1 → col 33 ≠ 2 → col 9 ≠ 0 → col 32 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl285 a0 hu
    let p1 := of_not_ne (fun hu => cl130 hu a5 p0)
    let p2 := fun hu => cl370 hu p1
    let p3 := fun hu => cl267 hu a0
    let p4 := of_not_ne (fun hu => cl46 hu a1 p3)
    let p5 := fun hu => cl274 p4 hu
    let p6 := of_not_ne (fun hu => cl134 p5 hu a3)
    let p7 := fun hu => cl374 hu p6
    let p8 := of_not_ne (fun hu => cl122 p2 p7 hu)
    let p9 := fun hu => cl261 hu p8
    let p10 := of_not_ne (fun hu => cl38 a4 hu p9)
    let p11 := fun hu => cl254 p10 hu
    let p12 := fun hu => cl264 hu a0
    let p13 := of_not_ne (fun hu => cl42 hu p11 p12)
    let p14 := fun hu => cl199 hu p13
    let p15 := fun hu => cl389 hu
    let p16 := fun hu => cl245 hu p10
    let p17 := of_not_ne (fun hu => cl34 p15 p16 hu)
    let p18 := fun hu => cl198 hu p17
    cl18 p14 a2 p18
  have cl426 : col 2 = 0 → col 19 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl391 hu
    let p1 := fun hu => cl178 a0 hu
    let p2 := of_not_ne (fun hu => cl78 p1 hu a1)
    let p3 := fun hu => cl302 hu p2
    let p4 := fun hu => cl181 a0 hu
    let p5 := fun hu => cl396 hu
    let p6 := of_not_ne (fun hu => cl90 p4 p5 hu)
    let p7 := fun hu => cl306 hu p6
    cl62 p0 p3 p7
  have cl427 : col 12 = 1 → col 0 = 2 → col 7 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl281 a0 hu
    let p1 := fun hu => cl159 a1 hu
    let p2 := of_not_ne (fun hu => cl106 hu p0 p1)
    let p3 := fun hu => cl205 hu p2
    let p4 := fun hu => cl233 hu a0
    let p5 := of_not_ne (fun hu => cl30 hu p4 a2)
    let p6 := fun hu => cl235 p5 hu
    let p7 := fun hu => cl156 a1 hu
    let p8 := of_not_ne (fun hu => cl54 p6 hu p7)
    let p9 := fun hu => cl203 hu p8
    let p10 := of_not_ne (fun hu => cl18 p3 p9 hu)
    let p11 := fun hu => cl287 a0 hu
    let p12 := fun hu => cl165 a1 hu
    let p13 := of_not_ne (fun hu => cl142 hu p11 p12)
    let p14 := fun hu => cl376 hu p13
    let p15 := fun hu => cl278 a0 hu
    let p16 := of_not_ne (fun hu => cl410 a1 p14 p0 p15 p6 hu)
    let p17 := fun hu => cl253 p16 hu
    let p18 := fun hu => cl263 hu a0
    let p19 := of_not_ne (fun hu => cl42 p17 p18 hu)
    cl201 p10 p19
  have cl428 : col 31 = 2 → False := fun a0 =>
    let p0 := fun hu => cl398 hu
    let p1 := fun hu => cl363 hu a0
    let p2 := of_not_ne (fun hu => cl114 hu p0 p1)
    let p3 := fun hu => cl364 p2 hu
    let p4 := fun hu => cl387 hu
    let p5 := fun hu => cl192 hu a0
    let p6 := of_not_ne (fun hu => cl14 p4 hu p5)
    let p7 := fun hu => cl194 p6 hu
    let p8 := fun hu => cl414 hu
    cl150 p3 p7 p8
  have cl429 : col 20 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl418 a0 hu)
    cl428 p0
  have cl430 : col 0 = 2 → col 14 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl396 hu
    let p1 := fun hu => cl293 a1 hu
    let p2 := fun hu => cl415 hu p1
    let p3 := fun hu => cl426 hu p2
    let p4 := fun hu => cl176 hu a1
    let p5 := of_not_ne (fun hu => cl10 p3 p4 hu)
    let p6 := fun hu => cl183 p5 hu
    let p7 := of_not_ne (fun hu => cl90 hu p0 p6)
    let p8 := fun hu => cl337 hu p7
    let p9 := fun hu => cl395 hu
    let p10 := fun hu => cl186 p5 hu
    let p11 := of_not_ne (fun hu => cl146 p9 hu p10)
    let p12 := fun hu => cl341 hu p11
    let p13 := of_not_ne (fun hu => cl86 p8 p12 hu)
    let p14 := fun hu => cl219 hu p13
    let p15 := fun hu => cl422 hu p14
    let p16 := fun hu => cl429 hu
    let p17 := of_not_ne (fun hu => cl82 p15 hu p16)
    let p18 := fun hu => cl239 hu p17
    let p19 := fun hu => cl243 hu p13
    let p20 := of_not_ne (fun hu => cl30 hu p18 p19)
    let p21 := fun hu => cl232 p20 hu
    let p22 := fun hu => cl427 hu a0 p19
    let p23 := of_not_ne (fun hu => cl50 p21 p22 hu)
    let p24 := fun hu => cl235 p20 hu
    let p25 := fun hu => cl156 a0 hu
    let p26 := of_not_ne (fun hu => cl54 p24 hu p25)
    let p27 := fun hu => cl269 hu p26
    let p28 := fun hu => cl203 hu p26
    let p29 := fun hu => cl162 a0 hu
    let p30 := fun hu => cl215 hu p17
    let p31 := of_not_ne (fun hu => cl22 hu p30 p14)
    let p32 := fun hu => cl208 p31 hu
    let p33 := fun hu => cl296 a1 hu
    cl424 p23 p27 p28 p29 p32 p33
  have cl431 : col 14 = 1 → False := fun a0 =>
    let p0 := fun hu => cl396 hu
    let p1 := fun hu => cl293 a0 hu
    let p2 := fun hu => cl415 hu p1
    let p3 := fun hu => cl426 hu p2
    let p4 := fun hu => cl176 hu a0
    let p5 := of_not_ne (fun hu => cl10 p3 p4 hu)
    let p6 := fun hu => cl183 p5 hu
    let p7 := of_not_ne (fun hu => cl90 hu p0 p6)
    let p8 := fun hu => cl337 hu p7
    let p9 := fun hu => cl395 hu
    let p10 := fun hu => cl186 p5 hu
    let p11 := of_not_ne (fun hu => cl146 p9 hu p10)
    let p12 := fun hu => cl341 hu p11
    let p13 := fun hu => cl430 hu a0
    let p14 := fun hu => cl429 hu
    let p15 := fun hu => cl296 a0 hu
    let p16 := fun hu => cl423 p13 p14 hu p15
    cl86 p8 p12 p16
  have cl432 : col 14 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl390 hu
    let p1 := fun hu => cl431 hu
    cl58 p0 p1 a0
  have cl433 : col 2 = 2 → False := fun a0 =>
    let p0 := fun hu => cl177 a0 hu
    cl432 p0
  have cl434 : col 25 = 2 → False := fun a0 =>
    let p0 := fun hu => cl294 hu a0
    cl432 p0
  have cl437 : col 25 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl434 hu
    let p1 := of_not_ne (fun hu => cl102 hu a0 p0)
    let p2 := fun hu => cl328 hu p1
    let p3 := fun hu => cl415 hu a0
    let p4 := fun hu => cl426 hu p3
    let p5 := fun hu => cl433 hu
    let p6 := of_not_ne (fun hu => cl10 p4 hu p5)
    let p7 := fun hu => cl179 p6 hu
    cl78 p2 p7 p3
  have cl439 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl170 a0 hu
    cl437 p0
  have cl441 : col 37 = 1 → False := fun a0 =>
    let p0 := fun hu => cl356 hu a0
    cl437 p0
  have cl442 : col 1 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl386 hu
    let p1 := fun hu => cl439 hu
    cl6 p0 p1 a0
  have cl443 : col 37 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl414 hu
    cl150 a0 p0 p1
  have cl444 : col 28 = 2 → False := fun a0 =>
    let p0 := fun hu => cl174 hu a0
    cl442 p0
  have cl445 : col 28 = 0 → False := fun a0 =>
    let p0 := fun hu => cl364 a0 hu
    cl443 p0
  have cl446 : False := 
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl398 hu
    let p2 := fun hu => cl444 hu
    cl114 p0 p1 p2
  exact cl446
