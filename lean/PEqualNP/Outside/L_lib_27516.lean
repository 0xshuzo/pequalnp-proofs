import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27516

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

end PEqualNP.Outside.L_lib_27516

open PEqualNP.Outside.L_lib_27516 in
theorem PEqualNP.Outside.L_lib_27516 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 10), (0, 14), (0, 19), (0, 36), (1, 4), (1, 8), (1, 26), (1, 39), (2, 9), (2, 11), (2, 14), (2, 16), (2, 19), (2, 22), (2, 28), (2, 35), (2, 39), (3, 12), (3, 18), (3, 23), (3, 30), (4, 15), (4, 31), (4, 34), (5, 6), (5, 13), (5, 40), (6, 8), (6, 27), (6, 42), (7, 25), (7, 31), (7, 34), (7, 37), (7, 38), (8, 15), (8, 24), (9, 10), (9, 12), (9, 30), (9, 32), (10, 16), (10, 33), (11, 33), (11, 38), (12, 18), (12, 32), (13, 26), (13, 29), (13, 42), (14, 17), (15, 25), (15, 42), (16, 36), (17, 28), (17, 36), (17, 37), (18, 21), (19, 33), (20, 28), (20, 35), (20, 37), (20, 38), (21, 30), (21, 32), (22, 36), (22, 37), (23, 33), (23, 35), (23, 38), (24, 26), (24, 27), (24, 29), (25, 31), (25, 41), (26, 41), (27, 40), (29, 40), (31, 34), (34, 39), (39, 41), (41, 42)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 7) (col0 31) (col0 n)
  have h : ∀ e ∈ [(0, 10), (0, 14), (0, 19), (0, 36), (1, 4), (1, 8), (1, 26), (1, 39), (2, 9), (2, 11), (2, 14), (2, 16), (2, 19), (2, 22), (2, 28), (2, 35), (2, 39), (3, 12), (3, 18), (3, 23), (3, 30), (4, 15), (4, 31), (4, 34), (5, 6), (5, 13), (5, 40), (6, 8), (6, 27), (6, 42), (7, 25), (7, 31), (7, 34), (7, 37), (7, 38), (8, 15), (8, 24), (9, 10), (9, 12), (9, 30), (9, 32), (10, 16), (10, 33), (11, 33), (11, 38), (12, 18), (12, 32), (13, 26), (13, 29), (13, 42), (14, 17), (15, 25), (15, 42), (16, 36), (17, 28), (17, 36), (17, 37), (18, 21), (19, 33), (20, 28), (20, 35), (20, 37), (20, 38), (21, 30), (21, 32), (22, 36), (22, 37), (23, 33), (23, 35), (23, 38), (24, 26), (24, 27), (24, 29), (25, 31), (25, 41), (26, 41), (27, 40), (29, 40), (31, 34), (34, 39), (39, 41), (41, 42)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 7) (col0 31) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 7 = 0 := perm_left (col0 7) (col0 31)
  have cv0 : col 31 = 1 := perm_right (col0 7) (col0 31) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have cl0 : col 7 ≠ 0 → False := fun h => h cu0
  have cl1 : col 31 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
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
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl174 : col 0 = 0 → col 10 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl175 : col 0 = 1 → col 10 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl176 : col 0 = 2 → col 10 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl177 : col 0 = 0 → col 14 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl178 : col 0 = 1 → col 14 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl179 : col 0 = 2 → col 14 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl180 : col 0 = 0 → col 19 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl181 : col 0 = 1 → col 19 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl182 : col 0 = 2 → col 19 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl183 : col 0 = 0 → col 36 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl184 : col 0 = 1 → col 36 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl185 : col 0 = 2 → col 36 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl186 : col 1 = 0 → col 4 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl191 : col 1 = 2 → col 8 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl194 : col 1 = 2 → col 26 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl196 : col 1 = 1 → col 39 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl199 : col 2 = 1 → col 9 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl200 : col 2 = 2 → col 9 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl202 : col 2 = 1 → col 11 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl203 : col 2 = 2 → col 11 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl205 : col 2 = 1 → col 14 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl206 : col 2 = 2 → col 14 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl208 : col 2 = 1 → col 16 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl209 : col 2 = 2 → col 16 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl211 : col 2 = 1 → col 19 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl212 : col 2 = 2 → col 19 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl214 : col 2 = 1 → col 22 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl215 : col 2 = 2 → col 22 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl217 : col 2 = 1 → col 28 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl218 : col 2 = 2 → col 28 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl220 : col 2 = 1 → col 35 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl221 : col 2 = 2 → col 35 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl222 : col 2 = 0 → col 39 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl225 : col 3 = 0 → col 12 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl226 : col 3 = 1 → col 12 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl227 : col 3 = 2 → col 12 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl228 : col 3 = 0 → col 18 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl229 : col 3 = 1 → col 18 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl230 : col 3 = 2 → col 18 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl231 : col 3 = 0 → col 23 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl232 : col 3 = 1 → col 23 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl233 : col 3 = 2 → col 23 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl234 : col 3 = 0 → col 30 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl235 : col 3 = 1 → col 30 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl236 : col 3 = 2 → col 30 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl237 : col 4 = 0 → col 15 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl241 : col 4 = 1 → col 31 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl245 : col 4 = 2 → col 34 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl247 : col 5 = 1 → col 6 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl249 : col 5 = 0 → col 13 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl254 : col 5 = 2 → col 40 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl255 : col 6 = 0 → col 8 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl259 : col 6 = 1 → col 27 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl263 : col 6 = 2 → col 42 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl264 : col 7 = 0 → col 25 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl270 : col 7 = 0 → col 34 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl273 : col 7 = 0 → col 37 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl276 : col 7 = 0 → col 38 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl280 : col 8 = 1 → col 15 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl282 : col 8 = 0 → col 24 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl285 : col 9 = 0 → col 10 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl286 : col 9 = 1 → col 10 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl287 : col 9 = 2 → col 10 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl288 : col 9 = 0 → col 12 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl289 : col 9 = 1 → col 12 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl290 : col 9 = 2 → col 12 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl291 : col 9 = 0 → col 30 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl292 : col 9 = 1 → col 30 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl293 : col 9 = 2 → col 30 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl294 : col 9 = 0 → col 32 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl295 : col 9 = 1 → col 32 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl296 : col 9 = 2 → col 32 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl297 : col 10 = 0 → col 16 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl298 : col 10 = 1 → col 16 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl299 : col 10 = 2 → col 16 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl301 : col 10 = 1 → col 33 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl302 : col 10 = 2 → col 33 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl303 : col 11 = 0 → col 33 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl307 : col 11 = 1 → col 38 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl308 : col 11 = 2 → col 38 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl309 : col 12 = 0 → col 18 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl310 : col 12 = 1 → col 18 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl311 : col 12 = 2 → col 18 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl312 : col 12 = 0 → col 32 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl313 : col 12 = 1 → col 32 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl314 : col 12 = 2 → col 32 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl316 : col 13 = 1 → col 26 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl318 : col 13 = 0 → col 29 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl323 : col 13 = 2 → col 42 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl324 : col 14 = 0 → col 17 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl325 : col 14 = 1 → col 17 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl326 : col 14 = 2 → col 17 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl329 : col 15 = 2 → col 25 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl331 : col 15 = 1 → col 42 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl333 : col 16 = 0 → col 36 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl334 : col 16 = 1 → col 36 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl335 : col 16 = 2 → col 36 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl336 : col 17 = 0 → col 28 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl337 : col 17 = 1 → col 28 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl338 : col 17 = 2 → col 28 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl339 : col 17 = 0 → col 36 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl340 : col 17 = 1 → col 36 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl341 : col 17 = 2 → col 36 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl343 : col 17 = 1 → col 37 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl344 : col 17 = 2 → col 37 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl345 : col 18 = 0 → col 21 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl346 : col 18 = 1 → col 21 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl347 : col 18 = 2 → col 21 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl348 : col 19 = 0 → col 33 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl349 : col 19 = 1 → col 33 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl350 : col 19 = 2 → col 33 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl351 : col 20 = 0 → col 28 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl352 : col 20 = 1 → col 28 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl353 : col 20 = 2 → col 28 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl354 : col 20 = 0 → col 35 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl355 : col 20 = 1 → col 35 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl356 : col 20 = 2 → col 35 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl358 : col 20 = 1 → col 37 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl359 : col 20 = 2 → col 37 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl361 : col 20 = 1 → col 38 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl362 : col 20 = 2 → col 38 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl363 : col 21 = 0 → col 30 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl364 : col 21 = 1 → col 30 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl365 : col 21 = 2 → col 30 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl366 : col 21 = 0 → col 32 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl367 : col 21 = 1 → col 32 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl368 : col 21 = 2 → col 32 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl369 : col 22 = 0 → col 36 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl373 : col 22 = 1 → col 37 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl374 : col 22 = 2 → col 37 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl375 : col 23 = 0 → col 33 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl376 : col 23 = 1 → col 33 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl377 : col 23 = 2 → col 33 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl378 : col 23 = 0 → col 35 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl379 : col 23 = 1 → col 35 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl380 : col 23 = 2 → col 35 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl382 : col 23 = 1 → col 38 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl383 : col 23 = 2 → col 38 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl385 : col 24 = 1 → col 26 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl389 : col 24 = 2 → col 27 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl392 : col 24 = 2 → col 29 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl394 : col 25 = 1 → col 31 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl398 : col 25 = 2 → col 41 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl399 : col 26 = 0 → col 41 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl402 : col 27 = 0 → col 40 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl406 : col 29 = 1 → col 40 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl409 : col 31 = 1 → col 34 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl413 : col 34 = 2 → col 39 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl415 : col 39 = 1 → col 41 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl417 : col 41 = 0 → col 42 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl424 : col 4 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl241 a0 p0
  have cl425 : col 25 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl264 p0 a0
  have cl426 : col 34 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl270 p0 a0
  have cl427 : col 37 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl273 p0 a0
  have cl428 : col 38 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl276 p0 a0
  have cl429 : col 25 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl394 a0 p0
  have cl430 : col 25 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl429 hu
    cl102 p0 p1 a0
  have cl431 : col 15 = 2 → False := fun a0 =>
    let p0 := fun hu => cl329 a0 hu
    cl430 p0
  have cl432 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl398 hu a0
    cl430 p0
  have cl433 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl409 p0 a0
  have cl434 : col 34 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl426 hu
    let p1 := fun hu => cl433 hu
    cl138 p0 p1 a0
  have cl435 : col 4 = 2 → False := fun a0 =>
    let p0 := fun hu => cl245 a0 hu
    cl434 p0
  have cl436 : col 4 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl424 hu
    let p1 := fun hu => cl435 hu
    cl18 a0 p0 p1
  have cl437 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl186 a0 hu
    cl436 p0
  have cl438 : col 15 = 0 → False := fun a0 =>
    let p0 := fun hu => cl237 hu a0
    cl436 p0
  have cl439 : col 15 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl431 hu
    cl62 p0 a0 p1
  have cl440 : col 8 = 1 → False := fun a0 =>
    let p0 := fun hu => cl280 a0 hu
    cl439 p0
  have cl441 : col 42 = 1 → False := fun a0 =>
    let p0 := fun hu => cl331 hu a0
    cl439 p0
  have cl442 : col 39 = 2 → False := fun a0 =>
    let p0 := fun hu => cl413 hu a0
    cl434 p0
  have cl443 : col 33 = 2 → col 10 ≠ 0 → col 19 ≠ 1 → col 0 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl350 hu a0
    let p1 := of_not_ne (fun hu => cl78 hu a2 p0)
    let p2 := fun hu => cl180 hu p1
    let p3 := fun hu => cl302 hu a0
    let p4 := of_not_ne (fun hu => cl42 a1 hu p3)
    let p5 := fun hu => cl175 hu p4
    cl2 p2 p5 a3
  have cl444 : col 32 = 2 → col 30 ≠ 0 → col 12 ≠ 0 → col 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl314 hu a0
    let p1 := of_not_ne (fun hu => cl50 a2 hu p0)
    let p2 := fun hu => cl310 p1 hu
    let p3 := fun hu => cl226 hu p1
    let p4 := of_not_ne (fun hu => cl14 a3 p3 hu)
    let p5 := fun hu => cl230 p4 hu
    let p6 := of_not_ne (fun hu => cl74 hu p2 p5)
    let p7 := fun hu => cl345 p6 hu
    let p8 := fun hu => cl236 p4 hu
    let p9 := of_not_ne (fun hu => cl122 a1 hu p8)
    let p10 := fun hu => cl364 hu p9
    let p11 := fun hu => cl368 hu a0
    cl86 p7 p10 p11
  have cl445 : col 2 = 1 → col 36 = 2 → col 38 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl202 a0 hu
    let p1 := fun hu => cl308 hu a2
    let p2 := of_not_ne (fun hu => cl46 hu p0 p1)
    let p3 := fun hu => cl303 p2 hu
    let p4 := fun hu => cl208 a0 hu
    let p5 := fun hu => cl335 hu a1
    let p6 := of_not_ne (fun hu => cl66 hu p4 p5)
    let p7 := fun hu => cl297 hu p6
    let p8 := fun hu => cl211 a0 hu
    let p9 := fun hu => cl185 hu a1
    let p10 := fun hu => cl443 hu p7 p8 p9
    let p11 := of_not_ne (fun hu => cl134 p3 hu p10)
    let p12 := fun hu => cl376 hu p11
    let p13 := fun hu => cl383 hu a2
    let p14 := of_not_ne (fun hu => cl94 hu p12 p13)
    let p15 := fun hu => cl231 hu p14
    let p16 := fun hu => cl199 a0 hu
    let p17 := fun hu => cl301 hu p11
    let p18 := of_not_ne (fun hu => cl42 p7 p17 hu)
    let p19 := fun hu => cl287 hu p18
    let p20 := of_not_ne (fun hu => cl38 hu p16 p19)
    let p21 := fun hu => cl288 p20 hu
    let p22 := fun hu => cl294 p20 hu
    let p23 := fun hu => cl291 p20 hu
    let p24 := fun hu => cl444 hu p23 p21 p15
    let p25 := of_not_ne (fun hu => cl130 p22 hu p24)
    let p26 := fun hu => cl313 hu p25
    let p27 := of_not_ne (fun hu => cl50 p21 p26 hu)
    let p28 := fun hu => cl227 hu p27
    let p29 := of_not_ne (fun hu => cl14 p15 hu p28)
    let p30 := fun hu => cl229 p29 hu
    let p31 := fun hu => cl311 p27 hu
    let p32 := of_not_ne (fun hu => cl74 hu p30 p31)
    let p33 := fun hu => cl345 p32 hu
    let p34 := fun hu => cl367 hu p25
    let p35 := fun hu => cl235 p29 hu
    let p36 := of_not_ne (fun hu => cl122 p23 p35 hu)
    let p37 := fun hu => cl365 hu p36
    cl86 p33 p34 p37
  have cl446 : col 23 = 0 → col 30 = 2 → col 32 ≠ 2 → col 35 ≠ 2 → col 28 ≠ 2 → col 19 ≠ 2 → col 14 ≠ 2 → col 9 ≠ 2 → col 0 ≠ 2 → col 17 ≠ 2 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl231 hu a0
    let p1 := fun hu => cl236 hu a1
    let p2 := of_not_ne (fun hu => cl14 p0 hu p1)
    let p3 := fun hu => cl229 p2 hu
    let p4 := fun hu => cl378 a0 hu
    let p5 := of_not_ne (fun hu => cl142 p4 hu a3)
    let p6 := fun hu => cl355 hu p5
    let p7 := of_not_ne (fun hu => cl82 hu p6 a10)
    let p8 := fun hu => cl351 p7 hu
    let p9 := of_not_ne (fun hu => cl114 p8 hu a4)
    let p10 := fun hu => cl337 hu p9
    let p11 := of_not_ne (fun hu => cl70 hu p10 a9)
    let p12 := fun hu => cl324 hu p11
    let p13 := of_not_ne (fun hu => cl58 p12 hu a6)
    let p14 := fun hu => cl178 hu p13
    let p15 := of_not_ne (fun hu => cl2 hu p14 a8)
    let p16 := fun hu => cl174 p15 hu
    let p17 := fun hu => cl375 a0 hu
    let p18 := fun hu => cl180 p15 hu
    let p19 := of_not_ne (fun hu => cl78 p18 hu a5)
    let p20 := fun hu => cl349 p19 hu
    let p21 := of_not_ne (fun hu => cl134 p17 p20 hu)
    let p22 := fun hu => cl302 hu p21
    let p23 := of_not_ne (fun hu => cl42 p16 hu p22)
    let p24 := fun hu => cl286 hu p23
    let p25 := of_not_ne (fun hu => cl38 hu p24 a7)
    let p26 := fun hu => cl288 p25 hu
    let p27 := fun hu => cl226 p2 hu
    let p28 := of_not_ne (fun hu => cl50 p26 p27 hu)
    let p29 := fun hu => cl311 p28 hu
    let p30 := of_not_ne (fun hu => cl74 hu p3 p29)
    let p31 := fun hu => cl294 p25 hu
    let p32 := of_not_ne (fun hu => cl130 p31 hu a2)
    let p33 := fun hu => cl367 hu p32
    let p34 := fun hu => cl365 hu a1
    let p35 := of_not_ne (fun hu => cl86 hu p33 p34)
    cl345 p30 p35
  have cl447 : col 30 = 2 → col 32 ≠ 2 → col 35 ≠ 2 → col 28 ≠ 2 → col 19 ≠ 2 → col 14 ≠ 2 → col 9 ≠ 2 → col 0 ≠ 2 → col 17 ≠ 2 → col 38 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl362 hu a9
    let p1 := fun hu => cl446 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 p0
    let p2 := fun hu => cl383 hu a9
    let p3 := of_not_ne (fun hu => cl94 p1 hu p2)
    let p4 := fun hu => cl232 hu p3
    let p5 := fun hu => cl236 hu a0
    let p6 := of_not_ne (fun hu => cl14 hu p4 p5)
    let p7 := fun hu => cl228 p6 hu
    let p8 := fun hu => cl225 p6 hu
    let p9 := fun hu => cl379 p3 hu
    let p10 := of_not_ne (fun hu => cl142 hu p9 a2)
    let p11 := fun hu => cl354 hu p10
    let p12 := of_not_ne (fun hu => cl82 p11 hu p0)
    let p13 := fun hu => cl352 p12 hu
    let p14 := of_not_ne (fun hu => cl114 hu p13 a3)
    let p15 := fun hu => cl336 hu p14
    let p16 := of_not_ne (fun hu => cl70 p15 hu a8)
    let p17 := fun hu => cl325 hu p16
    let p18 := of_not_ne (fun hu => cl58 hu p17 a5)
    let p19 := fun hu => cl177 hu p18
    let p20 := of_not_ne (fun hu => cl2 p19 hu a7)
    let p21 := fun hu => cl181 p20 hu
    let p22 := of_not_ne (fun hu => cl78 hu p21 a4)
    let p23 := fun hu => cl348 p22 hu
    let p24 := fun hu => cl376 p3 hu
    let p25 := of_not_ne (fun hu => cl134 p23 p24 hu)
    let p26 := of_not_ne (fun hu => cl443 p25 hu p21 a7)
    let p27 := fun hu => cl285 hu p26
    let p28 := of_not_ne (fun hu => cl38 p27 hu a6)
    let p29 := fun hu => cl289 p28 hu
    let p30 := of_not_ne (fun hu => cl50 p8 p29 hu)
    let p31 := fun hu => cl311 p30 hu
    let p32 := of_not_ne (fun hu => cl74 p7 hu p31)
    let p33 := fun hu => cl295 p28 hu
    let p34 := of_not_ne (fun hu => cl130 hu p33 a1)
    let p35 := fun hu => cl366 hu p34
    let p36 := fun hu => cl365 hu a0
    let p37 := of_not_ne (fun hu => cl86 p35 hu p36)
    cl346 p32 p37
  have cl448 : col 23 = 1 → col 30 ≠ 2 → col 32 ≠ 2 → col 35 ≠ 2 → col 28 ≠ 2 → col 19 ≠ 2 → col 14 ≠ 2 → col 9 ≠ 2 → col 0 ≠ 2 → col 17 ≠ 2 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => cl379 a0 hu
    let p1 := of_not_ne (fun hu => cl142 hu p0 a3)
    let p2 := fun hu => cl354 hu p1
    let p3 := of_not_ne (fun hu => cl82 p2 hu a10)
    let p4 := fun hu => cl352 p3 hu
    let p5 := of_not_ne (fun hu => cl114 hu p4 a4)
    let p6 := fun hu => cl336 hu p5
    let p7 := of_not_ne (fun hu => cl70 p6 hu a9)
    let p8 := fun hu => cl325 hu p7
    let p9 := of_not_ne (fun hu => cl58 hu p8 a6)
    let p10 := fun hu => cl177 hu p9
    let p11 := of_not_ne (fun hu => cl2 p10 hu a8)
    let p12 := fun hu => cl181 p11 hu
    let p13 := of_not_ne (fun hu => cl78 hu p12 a5)
    let p14 := fun hu => cl348 p13 hu
    let p15 := fun hu => cl376 a0 hu
    let p16 := of_not_ne (fun hu => cl134 p14 p15 hu)
    let p17 := of_not_ne (fun hu => cl443 p16 hu p12 a8)
    let p18 := fun hu => cl285 hu p17
    let p19 := of_not_ne (fun hu => cl38 p18 hu a7)
    let p20 := fun hu => cl292 p19 hu
    let p21 := of_not_ne (fun hu => cl122 hu p20 a1)
    let p22 := fun hu => cl234 hu p21
    let p23 := fun hu => cl232 hu a0
    let p24 := of_not_ne (fun hu => cl14 p22 p23 hu)
    let p25 := fun hu => cl295 p19 hu
    let p26 := of_not_ne (fun hu => cl130 hu p25 a2)
    let p27 := fun hu => cl312 hu p26
    let p28 := fun hu => cl289 p19 hu
    let p29 := of_not_ne (fun hu => cl50 p27 p28 hu)
    cl227 p24 p29
  have cl449 : col 32 ≠ 2 → col 35 ≠ 2 → col 28 ≠ 2 → col 19 ≠ 2 → col 14 ≠ 2 → col 9 ≠ 2 → col 0 ≠ 2 → col 17 ≠ 2 → col 38 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => cl447 hu a0 a1 a2 a3 a4 a5 a6 a7 a8
    let p1 := fun hu => cl362 hu a8
    let p2 := fun hu => cl448 hu p0 a0 a1 a2 a3 a4 a5 a6 a7 p1
    let p3 := fun hu => cl383 hu a8
    let p4 := of_not_ne (fun hu => cl94 hu p2 p3)
    let p5 := fun hu => cl231 hu p4
    let p6 := fun hu => cl378 p4 hu
    let p7 := of_not_ne (fun hu => cl142 p6 hu a1)
    let p8 := fun hu => cl355 hu p7
    let p9 := of_not_ne (fun hu => cl82 hu p8 p1)
    let p10 := fun hu => cl351 p9 hu
    let p11 := of_not_ne (fun hu => cl114 p10 hu a2)
    let p12 := fun hu => cl337 hu p11
    let p13 := of_not_ne (fun hu => cl70 hu p12 a7)
    let p14 := fun hu => cl324 hu p13
    let p15 := of_not_ne (fun hu => cl58 p14 hu a4)
    let p16 := fun hu => cl178 hu p15
    let p17 := of_not_ne (fun hu => cl2 hu p16 a6)
    let p18 := fun hu => cl174 p17 hu
    let p19 := fun hu => cl375 p4 hu
    let p20 := fun hu => cl180 p17 hu
    let p21 := of_not_ne (fun hu => cl78 p20 hu a3)
    let p22 := fun hu => cl349 p21 hu
    let p23 := of_not_ne (fun hu => cl134 p19 p22 hu)
    let p24 := fun hu => cl302 hu p23
    let p25 := of_not_ne (fun hu => cl42 p18 hu p24)
    let p26 := fun hu => cl286 hu p25
    let p27 := of_not_ne (fun hu => cl38 hu p26 a5)
    let p28 := fun hu => cl291 p27 hu
    let p29 := of_not_ne (fun hu => cl122 p28 hu p0)
    let p30 := fun hu => cl235 hu p29
    let p31 := of_not_ne (fun hu => cl14 p5 p30 hu)
    let p32 := fun hu => cl288 p27 hu
    let p33 := fun hu => cl294 p27 hu
    let p34 := of_not_ne (fun hu => cl130 p33 hu a0)
    let p35 := fun hu => cl313 hu p34
    let p36 := of_not_ne (fun hu => cl50 p32 p35 hu)
    cl227 p31 p36
  have cl450 : col 23 = 0 → col 32 = 2 → col 35 ≠ 2 → col 28 ≠ 2 → col 19 ≠ 2 → col 14 ≠ 2 → col 9 ≠ 2 → col 0 ≠ 2 → col 17 ≠ 2 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => cl378 a0 hu
    let p1 := of_not_ne (fun hu => cl142 p0 hu a2)
    let p2 := fun hu => cl355 hu p1
    let p3 := of_not_ne (fun hu => cl82 hu p2 a9)
    let p4 := fun hu => cl351 p3 hu
    let p5 := of_not_ne (fun hu => cl114 p4 hu a3)
    let p6 := fun hu => cl337 hu p5
    let p7 := of_not_ne (fun hu => cl70 hu p6 a8)
    let p8 := fun hu => cl324 hu p7
    let p9 := of_not_ne (fun hu => cl58 p8 hu a5)
    let p10 := fun hu => cl178 hu p9
    let p11 := of_not_ne (fun hu => cl2 hu p10 a7)
    let p12 := fun hu => cl174 p11 hu
    let p13 := fun hu => cl375 a0 hu
    let p14 := fun hu => cl180 p11 hu
    let p15 := of_not_ne (fun hu => cl78 p14 hu a4)
    let p16 := fun hu => cl349 p15 hu
    let p17 := of_not_ne (fun hu => cl134 p13 p16 hu)
    let p18 := fun hu => cl302 hu p17
    let p19 := of_not_ne (fun hu => cl42 p12 hu p18)
    let p20 := fun hu => cl286 hu p19
    let p21 := of_not_ne (fun hu => cl38 hu p20 a6)
    let p22 := fun hu => cl291 p21 hu
    let p23 := fun hu => cl288 p21 hu
    let p24 := fun hu => cl231 hu a0
    cl444 a1 p22 p23 p24
  have cl451 : col 36 = 2 → col 17 ≠ 2 → col 38 = 2 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl445 hu a0 a2
    let p1 := of_not_ne (fun hu => cl10 a3 p0 hu)
    let p2 := fun hu => cl221 p1 hu
    let p3 := fun hu => cl218 p1 hu
    let p4 := fun hu => cl212 p1 hu
    let p5 := fun hu => cl206 p1 hu
    let p6 := fun hu => cl200 p1 hu
    let p7 := fun hu => cl185 hu a0
    let p8 := of_not_ne (fun hu => cl449 hu p2 p3 p4 p5 p6 p7 a1 a2)
    let p9 := fun hu => cl362 hu a2
    let p10 := fun hu => cl450 hu p8 p2 p3 p4 p5 p6 p7 a1 p9
    let p11 := fun hu => cl383 hu a2
    let p12 := of_not_ne (fun hu => cl94 p10 hu p11)
    let p13 := fun hu => cl379 p12 hu
    let p14 := of_not_ne (fun hu => cl142 hu p13 p2)
    let p15 := fun hu => cl354 hu p14
    let p16 := of_not_ne (fun hu => cl82 p15 hu p9)
    let p17 := fun hu => cl352 p16 hu
    let p18 := of_not_ne (fun hu => cl114 hu p17 p3)
    let p19 := fun hu => cl336 hu p18
    let p20 := of_not_ne (fun hu => cl70 p19 hu a1)
    let p21 := fun hu => cl325 hu p20
    let p22 := of_not_ne (fun hu => cl58 hu p21 p5)
    let p23 := fun hu => cl177 hu p22
    let p24 := of_not_ne (fun hu => cl2 p23 hu p7)
    let p25 := fun hu => cl181 p24 hu
    let p26 := of_not_ne (fun hu => cl78 hu p25 p4)
    let p27 := fun hu => cl348 p26 hu
    let p28 := fun hu => cl376 p12 hu
    let p29 := of_not_ne (fun hu => cl134 p27 p28 hu)
    let p30 := of_not_ne (fun hu => cl443 p29 hu p25 p7)
    let p31 := fun hu => cl285 hu p30
    let p32 := of_not_ne (fun hu => cl38 p31 hu p6)
    let p33 := fun hu => cl292 p32 hu
    let p34 := fun hu => cl289 p32 hu
    let p35 := fun hu => cl314 hu p8
    let p36 := of_not_ne (fun hu => cl50 hu p34 p35)
    let p37 := fun hu => cl225 hu p36
    let p38 := fun hu => cl232 hu p12
    let p39 := of_not_ne (fun hu => cl14 p37 p38 hu)
    let p40 := fun hu => cl236 p39 hu
    let p41 := of_not_ne (fun hu => cl122 hu p33 p40)
    let p42 := fun hu => cl363 hu p41
    let p43 := fun hu => cl309 p36 hu
    let p44 := fun hu => cl230 p39 hu
    let p45 := of_not_ne (fun hu => cl74 p43 hu p44)
    let p46 := fun hu => cl346 p45 hu
    let p47 := fun hu => cl368 hu p8
    cl86 p42 p46 p47
  have cl452 : col 12 = 0 → col 3 ≠ 1 → col 32 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl288 hu a0
    let p1 := fun hu => cl296 hu a2
    let p2 := of_not_ne (fun hu => cl38 p0 hu p1)
    let p3 := fun hu => cl292 p2 hu
    let p4 := fun hu => cl225 hu a0
    let p5 := of_not_ne (fun hu => cl14 p4 a1 hu)
    let p6 := fun hu => cl236 p5 hu
    let p7 := of_not_ne (fun hu => cl122 hu p3 p6)
    let p8 := fun hu => cl363 hu p7
    let p9 := fun hu => cl309 a0 hu
    let p10 := fun hu => cl230 p5 hu
    let p11 := of_not_ne (fun hu => cl74 p9 hu p10)
    let p12 := fun hu => cl346 p11 hu
    let p13 := fun hu => cl368 hu a2
    cl86 p8 p12 p13
  have cl453 : col 2 = 2 → col 16 ≠ 1 → col 35 ≠ 1 → col 36 ≠ 2 → col 17 ≠ 2 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl209 a0 hu
    let p1 := of_not_ne (fun hu => cl66 hu a1 p0)
    let p2 := fun hu => cl333 p1 hu
    let p3 := of_not_ne (fun hu => cl146 p2 hu a3)
    let p4 := fun hu => cl340 hu p3
    let p5 := of_not_ne (fun hu => cl70 hu p4 a4)
    let p6 := fun hu => cl221 a0 hu
    let p7 := of_not_ne (fun hu => cl142 hu a2 p6)
    let p8 := fun hu => cl354 hu p7
    let p9 := of_not_ne (fun hu => cl82 p8 hu a5)
    let p10 := fun hu => cl352 p9 hu
    let p11 := fun hu => cl218 a0 hu
    let p12 := of_not_ne (fun hu => cl114 hu p10 p11)
    cl336 p5 p12
  have cl454 : col 33 = 2 → col 10 ≠ 0 → col 35 ≠ 1 → col 36 ≠ 2 → col 22 ≠ 2 → col 17 ≠ 2 → col 20 ≠ 2 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl302 hu a0
    let p1 := of_not_ne (fun hu => cl42 a1 hu p0)
    let p2 := fun hu => cl298 p1 hu
    let p3 := fun hu => cl453 hu p2 a2 a3 a5 a6
    let p4 := of_not_ne (fun hu => cl10 a7 hu p3)
    let p5 := fun hu => cl205 p4 hu
    let p6 := fun hu => cl211 p4 hu
    let p7 := of_not_ne (fun hu => cl443 a0 a1 p6 hu)
    let p8 := fun hu => cl179 p7 hu
    let p9 := of_not_ne (fun hu => cl58 hu p5 p8)
    let p10 := fun hu => cl324 p9 hu
    let p11 := fun hu => cl214 p4 hu
    let p12 := of_not_ne (fun hu => cl90 hu p11 a4)
    let p13 := fun hu => cl369 p12 hu
    let p14 := of_not_ne (fun hu => cl146 p13 hu a3)
    let p15 := fun hu => cl340 hu p14
    cl70 p10 p15 a5
  have cl455 : col 23 = 1 → col 32 = 2 → col 37 = 2 → col 38 = 2 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl376 a0 hu
    let p1 := fun hu => cl232 hu a0
    let p2 := fun hu => cl452 hu p1 a1
    let p3 := fun hu => cl314 hu a1
    let p4 := of_not_ne (fun hu => cl50 p2 hu p3)
    let p5 := fun hu => cl289 hu p4
    let p6 := fun hu => cl296 hu a1
    let p7 := of_not_ne (fun hu => cl38 hu p5 p6)
    let p8 := fun hu => cl285 p7 hu
    let p9 := fun hu => cl379 a0 hu
    let p10 := fun hu => cl344 hu a2
    let p11 := fun hu => cl451 hu p10 a3 a4
    let p12 := fun hu => cl374 hu a2
    let p13 := fun hu => cl359 hu a2
    let p14 := fun hu => cl454 hu p8 p9 p11 p12 p10 p13 a4
    let p15 := of_not_ne (fun hu => cl134 hu p0 p14)
    let p16 := fun hu => cl303 hu p15
    let p17 := fun hu => cl308 hu a3
    let p18 := of_not_ne (fun hu => cl46 p16 hu p17)
    let p19 := fun hu => cl202 hu p18
    let p20 := of_not_ne (fun hu => cl10 a4 p19 hu)
    let p21 := of_not_ne (fun hu => cl453 p20 hu p9 p11 p10 p13)
    let p22 := fun hu => cl334 p21 hu
    let p23 := of_not_ne (fun hu => cl146 hu p22 p11)
    let p24 := fun hu => cl183 hu p23
    let p25 := fun hu => cl348 hu p15
    let p26 := fun hu => cl212 p20 hu
    let p27 := of_not_ne (fun hu => cl78 p25 hu p26)
    let p28 := fun hu => cl181 hu p27
    let p29 := fun hu => cl298 hu p21
    let p30 := of_not_ne (fun hu => cl42 p8 p29 hu)
    let p31 := fun hu => cl176 hu p30
    cl2 p24 p28 p31
  have cl456 : col 9 = 0 → col 3 ≠ 0 → col 32 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl291 a0 hu
    let p1 := fun hu => cl288 a0 hu
    cl444 a2 p0 p1 a1
  have cl457 : col 32 = 2 → col 37 = 2 → col 38 = 2 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl455 hu a0 a1 a2 a3
    let p1 := fun hu => cl383 hu a2
    let p2 := of_not_ne (fun hu => cl94 hu p0 p1)
    let p3 := fun hu => cl378 p2 hu
    let p4 := fun hu => cl231 hu p2
    let p5 := fun hu => cl456 hu p4 a0
    let p6 := fun hu => cl296 hu a0
    let p7 := of_not_ne (fun hu => cl38 p5 hu p6)
    let p8 := fun hu => cl199 hu p7
    let p9 := of_not_ne (fun hu => cl10 a3 p8 hu)
    let p10 := fun hu => cl221 p9 hu
    let p11 := of_not_ne (fun hu => cl142 p3 hu p10)
    let p12 := fun hu => cl355 hu p11
    let p13 := fun hu => cl359 hu a1
    let p14 := of_not_ne (fun hu => cl82 hu p12 p13)
    let p15 := fun hu => cl351 p14 hu
    let p16 := fun hu => cl218 p9 hu
    let p17 := of_not_ne (fun hu => cl114 p15 hu p16)
    let p18 := fun hu => cl337 hu p17
    let p19 := fun hu => cl344 hu a1
    let p20 := of_not_ne (fun hu => cl70 hu p18 p19)
    let p21 := fun hu => cl286 p7 hu
    let p22 := fun hu => cl212 p9 hu
    let p23 := fun hu => cl206 p9 hu
    let p24 := of_not_ne (fun hu => cl450 p2 a0 p10 p16 p22 p23 p6 hu p19 p13)
    let p25 := fun hu => cl176 p24 hu
    let p26 := of_not_ne (fun hu => cl42 hu p21 p25)
    let p27 := fun hu => cl297 p26 hu
    let p28 := fun hu => cl209 p9 hu
    let p29 := of_not_ne (fun hu => cl66 p27 hu p28)
    let p30 := fun hu => cl334 p29 hu
    let p31 := fun hu => cl451 hu p19 a2 a3
    let p32 := of_not_ne (fun hu => cl146 hu p30 p31)
    cl339 p20 p32
  have cl458 : col 9 ≠ 2 → col 9 ≠ 0 → col 37 = 2 → col 38 = 2 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl38 a1 hu a0)
    let p1 := fun hu => cl295 p0 hu
    let p2 := fun hu => cl457 hu a2 a3 a4
    let p3 := of_not_ne (fun hu => cl130 hu p1 p2)
    let p4 := fun hu => cl366 hu p3
    let p5 := fun hu => cl286 p0 hu
    let p6 := fun hu => cl199 hu p0
    let p7 := of_not_ne (fun hu => cl10 a4 p6 hu)
    let p8 := fun hu => cl221 p7 hu
    let p9 := fun hu => cl218 p7 hu
    let p10 := fun hu => cl212 p7 hu
    let p11 := fun hu => cl206 p7 hu
    let p12 := fun hu => cl344 hu a2
    let p13 := of_not_ne (fun hu => cl449 p2 p8 p9 p10 p11 a0 hu p12 a3)
    let p14 := fun hu => cl176 p13 hu
    let p15 := of_not_ne (fun hu => cl42 hu p5 p14)
    let p16 := fun hu => cl297 p15 hu
    let p17 := fun hu => cl209 p7 hu
    let p18 := of_not_ne (fun hu => cl66 p16 hu p17)
    let p19 := fun hu => cl334 p18 hu
    let p20 := fun hu => cl451 hu p12 a3 a4
    let p21 := of_not_ne (fun hu => cl146 hu p19 p20)
    let p22 := fun hu => cl339 hu p21
    let p23 := of_not_ne (fun hu => cl70 p22 hu p12)
    let p24 := fun hu => cl337 p23 hu
    let p25 := of_not_ne (fun hu => cl114 hu p24 p9)
    let p26 := fun hu => cl351 hu p25
    let p27 := fun hu => cl359 hu a2
    let p28 := of_not_ne (fun hu => cl82 p26 hu p27)
    let p29 := fun hu => cl355 p28 hu
    let p30 := of_not_ne (fun hu => cl142 hu p29 p8)
    let p31 := fun hu => cl378 hu p30
    let p32 := fun hu => cl383 hu a3
    let p33 := of_not_ne (fun hu => cl94 p31 hu p32)
    let p34 := fun hu => cl232 hu p33
    let p35 := fun hu => cl312 hu p3
    let p36 := fun hu => cl289 p0 hu
    let p37 := of_not_ne (fun hu => cl50 p35 p36 hu)
    let p38 := fun hu => cl227 hu p37
    let p39 := of_not_ne (fun hu => cl14 hu p34 p38)
    let p40 := fun hu => cl228 p39 hu
    let p41 := fun hu => cl311 p37 hu
    let p42 := of_not_ne (fun hu => cl74 p40 hu p41)
    let p43 := fun hu => cl346 p42 hu
    let p44 := fun hu => cl234 p39 hu
    let p45 := fun hu => cl292 p0 hu
    let p46 := of_not_ne (fun hu => cl122 p44 p45 hu)
    let p47 := fun hu => cl365 hu p46
    cl86 p4 p43 p47
  have cl459 : col 9 = 2 → col 37 = 2 → col 38 = 2 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl200 hu a0
    let p1 := of_not_ne (fun hu => cl10 a3 hu p0)
    let p2 := fun hu => cl214 p1 hu
    let p3 := fun hu => cl374 hu a1
    let p4 := of_not_ne (fun hu => cl90 hu p2 p3)
    let p5 := fun hu => cl369 p4 hu
    let p6 := fun hu => cl344 hu a1
    let p7 := fun hu => cl451 hu p6 a2 a3
    let p8 := of_not_ne (fun hu => cl146 p5 hu p7)
    let p9 := fun hu => cl184 hu p8
    let p10 := fun hu => cl340 hu p8
    let p11 := of_not_ne (fun hu => cl70 hu p10 p6)
    let p12 := fun hu => cl324 hu p11
    let p13 := fun hu => cl205 p1 hu
    let p14 := of_not_ne (fun hu => cl58 p12 p13 hu)
    let p15 := fun hu => cl179 hu p14
    let p16 := of_not_ne (fun hu => cl2 hu p9 p15)
    let p17 := fun hu => cl174 p16 hu
    let p18 := fun hu => cl287 a0 hu
    let p19 := of_not_ne (fun hu => cl42 p17 hu p18)
    let p20 := fun hu => cl202 p1 hu
    let p21 := fun hu => cl308 hu a2
    let p22 := of_not_ne (fun hu => cl46 hu p20 p21)
    let p23 := fun hu => cl303 p22 hu
    let p24 := fun hu => cl211 p1 hu
    let p25 := fun hu => cl443 hu p17 p24 p15
    let p26 := of_not_ne (fun hu => cl134 p23 hu p25)
    cl301 p19 p26
  have cl460 : col 3 = 1 → col 18 ≠ 2 → col 21 ≠ 1 → col 30 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl229 a0 hu
    let p1 := of_not_ne (fun hu => cl74 hu p0 a1)
    let p2 := fun hu => cl345 p1 hu
    let p3 := fun hu => cl235 a0 hu
    let p4 := of_not_ne (fun hu => cl122 a3 p3 hu)
    let p5 := fun hu => cl365 hu p4
    cl86 p2 a2 p5
  have cl461 : col 37 = 2 → col 38 = 2 → col 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl459 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => cl458 p0 hu a0 a1 a2)
    let p2 := fun hu => cl285 p1 hu
    let p3 := fun hu => cl288 p1 hu
    let p4 := fun hu => cl294 p1 hu
    let p5 := fun hu => cl457 hu a0 a1 a2
    let p6 := of_not_ne (fun hu => cl130 p4 hu p5)
    let p7 := fun hu => cl313 hu p6
    let p8 := of_not_ne (fun hu => cl50 p3 p7 hu)
    let p9 := fun hu => cl311 p8 hu
    let p10 := fun hu => cl367 hu p6
    let p11 := fun hu => cl291 p1 hu
    let p12 := fun hu => cl460 hu p9 p10 p11
    let p13 := fun hu => cl227 hu p8
    let p14 := of_not_ne (fun hu => cl14 hu p12 p13)
    let p15 := fun hu => cl231 p14 hu
    let p16 := fun hu => cl383 hu a1
    let p17 := of_not_ne (fun hu => cl94 p15 hu p16)
    let p18 := fun hu => cl376 p17 hu
    let p19 := fun hu => cl379 p17 hu
    let p20 := fun hu => cl344 hu a0
    let p21 := fun hu => cl451 hu p20 a1 a2
    let p22 := fun hu => cl374 hu a0
    let p23 := fun hu => cl359 hu a0
    let p24 := fun hu => cl454 hu p2 p19 p21 p22 p20 p23 a2
    let p25 := of_not_ne (fun hu => cl134 hu p18 p24)
    let p26 := fun hu => cl303 hu p25
    let p27 := fun hu => cl308 hu a1
    let p28 := of_not_ne (fun hu => cl46 p26 hu p27)
    let p29 := fun hu => cl202 hu p28
    let p30 := of_not_ne (fun hu => cl10 a2 p29 hu)
    let p31 := of_not_ne (fun hu => cl453 p30 hu p19 p21 p20 p23)
    let p32 := fun hu => cl298 hu p31
    let p33 := fun hu => cl221 p30 hu
    let p34 := fun hu => cl218 p30 hu
    let p35 := fun hu => cl212 p30 hu
    let p36 := fun hu => cl206 p30 hu
    let p37 := of_not_ne (fun hu => cl449 p5 p33 p34 p35 p36 p0 hu p20 a1)
    let p38 := fun hu => cl176 p37 hu
    cl42 p2 p32 p38
  have cl462 : col 23 = 1 → col 10 ≠ 0 → col 38 = 2 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl461 hu a2 a3
    let p2 := of_not_ne (fun hu => cl150 p0 hu p1)
    let p3 := fun hu => cl358 hu p2
    let p4 := fun hu => cl362 hu a2
    let p5 := of_not_ne (fun hu => cl82 hu p3 p4)
    let p6 := fun hu => cl354 p5 hu
    let p7 := fun hu => cl379 a0 hu
    let p8 := of_not_ne (fun hu => cl142 p6 p7 hu)
    let p9 := fun hu => cl221 hu p8
    let p10 := of_not_ne (fun hu => cl10 a3 hu p9)
    let p11 := fun hu => cl202 p10 hu
    let p12 := fun hu => cl308 hu a2
    let p13 := of_not_ne (fun hu => cl46 hu p11 p12)
    let p14 := fun hu => cl303 p13 hu
    let p15 := fun hu => cl376 a0 hu
    let p16 := of_not_ne (fun hu => cl134 p14 p15 hu)
    let p17 := fun hu => cl211 p10 hu
    let p18 := of_not_ne (fun hu => cl443 p16 a1 p17 hu)
    let p19 := fun hu => cl343 hu p2
    let p20 := fun hu => cl351 p5 hu
    let p21 := fun hu => cl217 p10 hu
    let p22 := of_not_ne (fun hu => cl114 p20 p21 hu)
    let p23 := fun hu => cl338 hu p22
    let p24 := of_not_ne (fun hu => cl70 hu p19 p23)
    let p25 := fun hu => cl324 hu p24
    let p26 := fun hu => cl205 p10 hu
    let p27 := of_not_ne (fun hu => cl58 p25 p26 hu)
    cl179 p18 p27
  have cl463 : col 9 = 0 → col 38 = 2 → col 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl285 a0 hu
    let p1 := fun hu => cl462 hu p0 a1 a2
    let p2 := fun hu => cl383 hu a1
    let p3 := of_not_ne (fun hu => cl94 hu p1 p2)
    let p4 := fun hu => cl231 hu p3
    let p5 := fun hu => cl288 a0 hu
    let p6 := fun hu => cl294 a0 hu
    let p7 := fun hu => cl291 a0 hu
    let p8 := fun hu => cl444 hu p7 p5 p4
    let p9 := of_not_ne (fun hu => cl130 p6 hu p8)
    let p10 := fun hu => cl313 hu p9
    let p11 := of_not_ne (fun hu => cl50 p5 p10 hu)
    let p12 := fun hu => cl311 p11 hu
    let p13 := fun hu => cl367 hu p9
    let p14 := fun hu => cl460 hu p12 p13 p7
    let p15 := fun hu => cl227 hu p11
    cl14 p4 p14 p15
  have cl464 : col 36 = 2 → col 38 = 2 → col 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl341 hu a0
    cl451 a0 p0 a1 a2
  have cl468 : col 2 = 2 → col 33 ≠ 0 → col 10 ≠ 0 → col 36 ≠ 2 → col 9 ≠ 0 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl215 a0 hu
    let p1 := of_not_ne (fun hu => cl90 hu a5 p0)
    let p2 := fun hu => cl369 p1 hu
    let p3 := of_not_ne (fun hu => cl146 p2 hu a3)
    let p4 := fun hu => cl184 hu p3
    let p5 := fun hu => cl200 a0 hu
    let p6 := of_not_ne (fun hu => cl38 a4 hu p5)
    let p7 := fun hu => cl286 p6 hu
    let p8 := of_not_ne (fun hu => cl42 a2 p7 hu)
    let p9 := fun hu => cl176 hu p8
    let p10 := of_not_ne (fun hu => cl2 hu p4 p9)
    let p11 := fun hu => cl180 p10 hu
    let p12 := fun hu => cl302 p8 hu
    let p13 := of_not_ne (fun hu => cl134 a1 hu p12)
    let p14 := fun hu => cl349 hu p13
    let p15 := fun hu => cl212 a0 hu
    cl78 p11 p14 p15
  have cl469 : col 10 ≠ 0 → col 38 = 2 → col 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl462 hu a0 a1 a2
    let p1 := fun hu => cl383 hu a1
    let p2 := of_not_ne (fun hu => cl94 hu p0 p1)
    let p3 := fun hu => cl375 p2 hu
    let p4 := fun hu => cl463 hu a1 a2
    let p5 := fun hu => cl464 hu a1 a2
    let p6 := fun hu => cl427 hu
    let p7 := fun hu => cl461 hu a1 a2
    let p8 := of_not_ne (fun hu => cl150 p6 hu p7)
    let p9 := fun hu => cl373 hu p8
    let p10 := fun hu => cl468 hu p3 a0 p5 p4 p9
    let p11 := of_not_ne (fun hu => cl10 a2 hu p10)
    let p12 := fun hu => cl199 p11 hu
    let p13 := of_not_ne (fun hu => cl38 p4 p12 hu)
    let p14 := fun hu => cl287 p13 hu
    let p15 := of_not_ne (fun hu => cl42 a0 hu p14)
    let p16 := fun hu => cl301 p15 hu
    let p17 := of_not_ne (fun hu => cl134 p3 p16 hu)
    let p18 := fun hu => cl211 p11 hu
    let p19 := fun hu => cl343 hu p8
    let p20 := fun hu => cl358 hu p8
    let p21 := fun hu => cl362 hu a1
    let p22 := of_not_ne (fun hu => cl82 hu p20 p21)
    let p23 := fun hu => cl351 p22 hu
    let p24 := fun hu => cl217 p11 hu
    let p25 := of_not_ne (fun hu => cl114 p23 p24 hu)
    let p26 := fun hu => cl338 hu p25
    let p27 := of_not_ne (fun hu => cl70 hu p19 p26)
    let p28 := fun hu => cl324 hu p27
    let p29 := fun hu => cl205 p11 hu
    let p30 := of_not_ne (fun hu => cl58 p28 p29 hu)
    let p31 := fun hu => cl179 hu p30
    cl443 p17 a0 p18 p31
  have cl470 : col 2 = 1 → col 14 ≠ 2 → col 28 ≠ 0 → col 17 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl205 a0 hu
    let p1 := of_not_ne (fun hu => cl58 hu p0 a1)
    let p2 := fun hu => cl324 p1 hu
    let p3 := fun hu => cl217 a0 hu
    let p4 := of_not_ne (fun hu => cl114 a2 p3 hu)
    let p5 := fun hu => cl338 hu p4
    cl70 p2 a3 p5
  have cl471 : col 2 = 2 → col 16 ≠ 0 → col 36 ≠ 2 → col 22 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl215 a0 hu
    let p1 := of_not_ne (fun hu => cl90 hu a3 p0)
    let p2 := fun hu => cl369 p1 hu
    let p3 := fun hu => cl209 a0 hu
    let p4 := of_not_ne (fun hu => cl66 a1 hu p3)
    let p5 := fun hu => cl334 p4 hu
    cl146 p2 p5 a2
  have cl472 : col 38 = 2 → col 2 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl461 hu a0 a1
    let p2 := of_not_ne (fun hu => cl150 p0 hu p1)
    let p3 := fun hu => cl343 hu p2
    let p4 := of_not_ne (fun hu => cl469 hu a0 a1)
    let p5 := fun hu => cl297 p4 hu
    let p6 := fun hu => cl464 hu a0 a1
    let p7 := fun hu => cl373 hu p2
    let p8 := fun hu => cl471 hu p5 p6 p7
    let p9 := of_not_ne (fun hu => cl10 a1 hu p8)
    let p10 := fun hu => cl358 hu p2
    let p11 := fun hu => cl362 hu a0
    let p12 := of_not_ne (fun hu => cl82 hu p10 p11)
    let p13 := fun hu => cl351 p12 hu
    let p14 := of_not_ne (fun hu => cl470 p9 hu p13 p3)
    let p15 := fun hu => cl326 p14 hu
    let p16 := of_not_ne (fun hu => cl70 hu p3 p15)
    let p17 := fun hu => cl339 p16 hu
    let p18 := fun hu => cl174 hu p4
    let p19 := fun hu => cl179 hu p14
    let p20 := of_not_ne (fun hu => cl2 p18 hu p19)
    let p21 := fun hu => cl184 p20 hu
    cl146 p17 p21 p6
  have cl473 : col 30 = 0 → col 3 ≠ 2 → col 9 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl363 hu a0
    let p1 := fun hu => cl234 hu a0
    let p2 := of_not_ne (fun hu => cl14 p1 hu a1)
    let p3 := fun hu => cl226 p2 hu
    let p4 := fun hu => cl290 a2 hu
    let p5 := of_not_ne (fun hu => cl50 hu p3 p4)
    let p6 := fun hu => cl312 p5 hu
    let p7 := fun hu => cl296 a2 hu
    let p8 := of_not_ne (fun hu => cl130 p6 hu p7)
    let p9 := fun hu => cl367 hu p8
    let p10 := fun hu => cl309 p5 hu
    let p11 := fun hu => cl229 p2 hu
    let p12 := of_not_ne (fun hu => cl74 p10 p11 hu)
    let p13 := fun hu => cl347 p12 hu
    cl86 p0 p9 p13
  have cl474 : col 3 ≠ 2 → col 9 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl473 hu a0 a1
    let p1 := fun hu => cl293 a1 hu
    let p2 := of_not_ne (fun hu => cl122 p0 hu p1)
    let p3 := fun hu => cl235 hu p2
    let p4 := of_not_ne (fun hu => cl14 hu p3 a0)
    let p5 := fun hu => cl225 p4 hu
    let p6 := fun hu => cl290 a1 hu
    let p7 := of_not_ne (fun hu => cl50 p5 hu p6)
    let p8 := fun hu => cl313 p7 hu
    let p9 := fun hu => cl296 a1 hu
    let p10 := of_not_ne (fun hu => cl130 hu p8 p9)
    let p11 := fun hu => cl366 hu p10
    let p12 := fun hu => cl364 hu p2
    let p13 := fun hu => cl228 p4 hu
    let p14 := fun hu => cl310 p7 hu
    let p15 := of_not_ne (fun hu => cl74 p13 p14 hu)
    let p16 := fun hu => cl347 p15 hu
    cl86 p11 p12 p16
  have cl475 : col 10 = 0 → col 17 ≠ 1 → col 2 = 1 → col 38 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl361 hu a3
    let p1 := fun hu => cl382 hu a3
    let p2 := fun hu => cl285 hu a0
    let p3 := fun hu => cl199 a2 hu
    let p4 := of_not_ne (fun hu => cl38 p2 p3 hu)
    let p5 := of_not_ne (fun hu => cl474 hu p4)
    let p6 := fun hu => cl233 p5 hu
    let p7 := of_not_ne (fun hu => cl94 hu p1 p6)
    let p8 := fun hu => cl378 p7 hu
    let p9 := fun hu => cl220 a2 hu
    let p10 := of_not_ne (fun hu => cl142 p8 p9 hu)
    let p11 := fun hu => cl356 hu p10
    let p12 := of_not_ne (fun hu => cl82 hu p0 p11)
    let p13 := fun hu => cl351 p12 hu
    let p14 := of_not_ne (fun hu => cl470 a2 hu p13 a1)
    let p15 := fun hu => cl326 p14 hu
    let p16 := of_not_ne (fun hu => cl70 hu a1 p15)
    let p17 := fun hu => cl339 p16 hu
    let p18 := fun hu => cl174 hu a0
    let p19 := fun hu => cl179 hu p14
    let p20 := of_not_ne (fun hu => cl2 p18 hu p19)
    let p21 := fun hu => cl184 p20 hu
    let p22 := fun hu => cl297 a0 hu
    let p23 := fun hu => cl208 a2 hu
    let p24 := of_not_ne (fun hu => cl66 p22 p23 hu)
    let p25 := fun hu => cl335 p24 hu
    cl146 p17 p21 p25
  have cl476 : col 9 = 2 → col 17 ≠ 1 → col 2 = 1 → col 38 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl382 hu a3
    let p1 := of_not_ne (fun hu => cl474 hu a0)
    let p2 := fun hu => cl233 p1 hu
    let p3 := of_not_ne (fun hu => cl94 hu p0 p2)
    let p4 := fun hu => cl375 p3 hu
    let p5 := fun hu => cl475 hu a1 a2 a3
    let p6 := fun hu => cl287 a0 hu
    let p7 := of_not_ne (fun hu => cl42 p5 hu p6)
    let p8 := fun hu => cl301 p7 hu
    let p9 := of_not_ne (fun hu => cl134 p4 p8 hu)
    let p10 := fun hu => cl211 a2 hu
    let p11 := of_not_ne (fun hu => cl443 p9 p5 p10 hu)
    let p12 := fun hu => cl179 p11 hu
    let p13 := fun hu => cl361 hu a3
    let p14 := fun hu => cl378 p3 hu
    let p15 := fun hu => cl220 a2 hu
    let p16 := of_not_ne (fun hu => cl142 p14 p15 hu)
    let p17 := fun hu => cl356 hu p16
    let p18 := of_not_ne (fun hu => cl82 hu p13 p17)
    let p19 := fun hu => cl351 p18 hu
    cl470 a2 p12 p19 a1
  have cl477 : col 3 ≠ 0 → col 9 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl288 a1 hu
    let p1 := fun hu => cl294 a1 hu
    let p2 := fun hu => cl291 a1 hu
    let p3 := fun hu => cl444 hu p2 p0 a0
    let p4 := of_not_ne (fun hu => cl130 p1 hu p3)
    let p5 := fun hu => cl313 hu p4
    let p6 := of_not_ne (fun hu => cl50 p0 p5 hu)
    let p7 := fun hu => cl311 p6 hu
    let p8 := fun hu => cl367 hu p4
    let p9 := fun hu => cl460 hu p7 p8 p2
    let p10 := fun hu => cl227 hu p6
    cl14 a0 p9 p10
  have cl478 : col 0 = 2 → col 33 ≠ 2 → col 10 ≠ 0 → col 19 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl182 a0 hu
    let p1 := of_not_ne (fun hu => cl78 hu a3 p0)
    let p2 := fun hu => cl348 p1 hu
    let p3 := fun hu => cl176 a0 hu
    let p4 := of_not_ne (fun hu => cl42 a2 hu p3)
    let p5 := fun hu => cl301 p4 hu
    cl134 p2 p5 a1
  have cl479 : col 17 ≠ 1 → col 2 = 1 → col 38 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl205 a1 hu
    let p1 := fun hu => cl217 a1 hu
    let p2 := fun hu => cl220 a1 hu
    let p3 := fun hu => cl199 a1 hu
    let p4 := fun hu => cl476 hu a0 a1 a2
    let p5 := of_not_ne (fun hu => cl38 hu p3 p4)
    let p6 := of_not_ne (fun hu => cl477 hu p5)
    let p7 := fun hu => cl231 p6 hu
    let p8 := fun hu => cl382 hu a2
    let p9 := of_not_ne (fun hu => cl94 p7 p8 hu)
    let p10 := fun hu => cl380 p9 hu
    let p11 := of_not_ne (fun hu => cl142 hu p2 p10)
    let p12 := fun hu => cl354 hu p11
    let p13 := fun hu => cl361 hu a2
    let p14 := of_not_ne (fun hu => cl82 p12 p13 hu)
    let p15 := fun hu => cl353 p14 hu
    let p16 := of_not_ne (fun hu => cl114 hu p1 p15)
    let p17 := fun hu => cl336 hu p16
    let p18 := of_not_ne (fun hu => cl70 p17 a0 hu)
    let p19 := fun hu => cl326 hu p18
    let p20 := of_not_ne (fun hu => cl58 hu p0 p19)
    let p21 := fun hu => cl177 hu p20
    let p22 := fun hu => cl377 p9 hu
    let p23 := fun hu => cl475 hu a0 a1 a2
    let p24 := fun hu => cl211 a1 hu
    let p25 := fun hu => cl478 hu p22 p23 p24
    let p26 := of_not_ne (fun hu => cl2 p21 hu p25)
    let p27 := fun hu => cl184 p26 hu
    let p28 := fun hu => cl341 p18 hu
    let p29 := of_not_ne (fun hu => cl146 hu p27 p28)
    let p30 := fun hu => cl333 hu p29
    let p31 := fun hu => cl208 a1 hu
    let p32 := fun hu => cl175 p26 hu
    let p33 := of_not_ne (fun hu => cl42 p23 p32 hu)
    let p34 := fun hu => cl299 p33 hu
    cl66 p30 p31 p34
  have cl480 : col 2 = 1 → col 38 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl208 a0 hu
    let p1 := fun hu => cl214 a0 hu
    let p2 := fun hu => cl427 hu
    let p3 := of_not_ne (fun hu => cl479 hu a0 a1)
    let p4 := fun hu => cl343 p3 hu
    let p5 := of_not_ne (fun hu => cl150 p2 p4 hu)
    let p6 := fun hu => cl374 hu p5
    let p7 := of_not_ne (fun hu => cl90 hu p1 p6)
    let p8 := fun hu => cl369 p7 hu
    let p9 := fun hu => cl340 p3 hu
    let p10 := of_not_ne (fun hu => cl146 p8 p9 hu)
    let p11 := fun hu => cl335 hu p10
    let p12 := of_not_ne (fun hu => cl66 hu p0 p11)
    let p13 := fun hu => cl297 hu p12
    let p14 := fun hu => cl382 hu a1
    let p15 := fun hu => cl361 hu a1
    let p16 := fun hu => cl359 hu p5
    let p17 := of_not_ne (fun hu => cl82 hu p15 p16)
    let p18 := fun hu => cl354 p17 hu
    let p19 := fun hu => cl220 a0 hu
    let p20 := of_not_ne (fun hu => cl142 p18 p19 hu)
    let p21 := fun hu => cl380 hu p20
    let p22 := of_not_ne (fun hu => cl94 hu p14 p21)
    let p23 := fun hu => cl375 p22 hu
    let p24 := fun hu => cl211 a0 hu
    let p25 := fun hu => cl185 hu p10
    let p26 := fun hu => cl443 hu p13 p24 p25
    let p27 := of_not_ne (fun hu => cl134 p23 hu p26)
    let p28 := fun hu => cl301 hu p27
    let p29 := fun hu => cl231 hu p22
    let p30 := fun hu => cl477 p29 hu
    let p31 := fun hu => cl199 a0 hu
    let p32 := of_not_ne (fun hu => cl38 p30 p31 hu)
    let p33 := fun hu => cl287 p32 hu
    cl42 p13 p28 p33
  have cl481 : col 17 = 1 → col 2 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl428 hu
    let p1 := fun hu => cl472 hu a1
    let p2 := of_not_ne (fun hu => cl154 p0 hu p1)
    let p3 := fun hu => cl361 hu p2
    let p4 := fun hu => cl427 hu
    let p5 := fun hu => cl343 a0 hu
    let p6 := of_not_ne (fun hu => cl150 p4 p5 hu)
    let p7 := fun hu => cl359 hu p6
    let p8 := of_not_ne (fun hu => cl82 hu p3 p7)
    let p9 := fun hu => cl351 p8 hu
    let p10 := fun hu => cl337 a0 hu
    let p11 := fun hu => cl480 hu p2
    let p12 := of_not_ne (fun hu => cl10 a1 p11 hu)
    let p13 := fun hu => cl218 p12 hu
    cl114 p9 p10 p13
  have cl482 : col 10 ≠ 0 → col 9 ≠ 0 → col 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl428 hu
    let p1 := fun hu => cl472 hu a2
    let p2 := of_not_ne (fun hu => cl154 p0 hu p1)
    let p3 := fun hu => cl480 hu p2
    let p4 := of_not_ne (fun hu => cl10 a2 p3 hu)
    let p5 := fun hu => cl307 hu p2
    let p6 := fun hu => cl203 p4 hu
    let p7 := of_not_ne (fun hu => cl46 hu p5 p6)
    let p8 := fun hu => cl303 p7 hu
    let p9 := fun hu => cl200 p4 hu
    let p10 := of_not_ne (fun hu => cl38 a1 hu p9)
    let p11 := fun hu => cl286 p10 hu
    let p12 := of_not_ne (fun hu => cl42 a0 p11 hu)
    let p13 := fun hu => cl302 p12 hu
    let p14 := of_not_ne (fun hu => cl134 p8 hu p13)
    let p15 := fun hu => cl349 hu p14
    let p16 := fun hu => cl212 p4 hu
    let p17 := of_not_ne (fun hu => cl78 hu p15 p16)
    let p18 := fun hu => cl180 hu p17
    let p19 := fun hu => cl176 hu p12
    let p20 := of_not_ne (fun hu => cl2 p18 hu p19)
    let p21 := fun hu => cl178 p20 hu
    let p22 := fun hu => cl206 p4 hu
    let p23 := of_not_ne (fun hu => cl58 hu p21 p22)
    let p24 := fun hu => cl324 p23 hu
    let p25 := fun hu => cl481 hu a2
    let p26 := of_not_ne (fun hu => cl70 p24 p25 hu)
    let p27 := fun hu => cl341 p26 hu
    let p28 := of_not_ne (fun hu => cl468 p4 p8 a0 p27 a1 hu)
    let p29 := fun hu => cl427 hu
    let p30 := fun hu => cl344 p26 hu
    let p31 := of_not_ne (fun hu => cl150 p29 hu p30)
    cl373 p28 p31
  have cl483 : col 36 = 2 → col 0 ≠ 0 → col 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl428 hu
    let p1 := fun hu => cl472 hu a2
    let p2 := of_not_ne (fun hu => cl154 p0 hu p1)
    let p3 := fun hu => cl480 hu p2
    let p4 := of_not_ne (fun hu => cl10 a2 p3 hu)
    let p5 := fun hu => cl481 hu a2
    let p6 := fun hu => cl341 hu a0
    let p7 := of_not_ne (fun hu => cl70 hu p5 p6)
    let p8 := fun hu => cl324 hu p7
    let p9 := fun hu => cl185 hu a0
    let p10 := of_not_ne (fun hu => cl2 a1 hu p9)
    let p11 := fun hu => cl178 p10 hu
    let p12 := of_not_ne (fun hu => cl58 p8 p11 hu)
    cl206 p4 p12
  have cl484 : col 10 = 0 → col 2 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl297 a0 hu
    let p1 := fun hu => cl428 hu
    let p2 := fun hu => cl472 hu a1
    let p3 := of_not_ne (fun hu => cl154 p1 hu p2)
    let p4 := fun hu => cl480 hu p3
    let p5 := of_not_ne (fun hu => cl10 a1 p4 hu)
    let p6 := fun hu => cl209 p5 hu
    let p7 := of_not_ne (fun hu => cl66 p0 hu p6)
    let p8 := fun hu => cl334 p7 hu
    let p9 := fun hu => cl174 hu a0
    let p10 := fun hu => cl483 hu p9 a1
    let p11 := of_not_ne (fun hu => cl146 hu p8 p10)
    let p12 := fun hu => cl339 hu p11
    let p13 := fun hu => cl481 hu a1
    let p14 := fun hu => cl427 hu
    let p15 := of_not_ne (fun hu => cl471 p5 p0 p10 hu)
    let p16 := fun hu => cl373 p15 hu
    let p17 := of_not_ne (fun hu => cl150 p14 p16 hu)
    let p18 := fun hu => cl344 hu p17
    cl70 p12 p13 p18
  have cl485 : col 2 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl427 hu
    let p1 := fun hu => cl428 hu
    let p2 := fun hu => cl472 hu a0
    let p3 := of_not_ne (fun hu => cl154 p1 hu p2)
    let p4 := fun hu => cl480 hu p3
    let p5 := of_not_ne (fun hu => cl10 a0 p4 hu)
    let p6 := fun hu => cl307 hu p3
    let p7 := fun hu => cl203 p5 hu
    let p8 := of_not_ne (fun hu => cl46 hu p6 p7)
    let p9 := fun hu => cl303 p8 hu
    let p10 := fun hu => cl484 hu a0
    let p11 := of_not_ne (fun hu => cl482 p10 hu a0)
    let p12 := of_not_ne (fun hu => cl477 hu p11)
    let p13 := fun hu => cl231 p12 hu
    let p14 := fun hu => cl382 hu p3
    let p15 := of_not_ne (fun hu => cl94 p13 p14 hu)
    let p16 := fun hu => cl377 p15 hu
    let p17 := of_not_ne (fun hu => cl134 p9 hu p16)
    let p18 := fun hu => cl349 hu p17
    let p19 := fun hu => cl212 p5 hu
    let p20 := of_not_ne (fun hu => cl78 hu p18 p19)
    let p21 := fun hu => cl180 hu p20
    let p22 := fun hu => cl478 hu p16 p10 p18
    let p23 := of_not_ne (fun hu => cl2 p21 hu p22)
    let p24 := fun hu => cl184 p23 hu
    let p25 := fun hu => cl483 hu p21 a0
    let p26 := of_not_ne (fun hu => cl146 hu p24 p25)
    let p27 := fun hu => cl333 hu p26
    let p28 := of_not_ne (fun hu => cl471 p5 p27 p25 hu)
    let p29 := fun hu => cl373 p28 hu
    let p30 := fun hu => cl178 p23 hu
    let p31 := fun hu => cl206 p5 hu
    let p32 := of_not_ne (fun hu => cl58 hu p30 p31)
    let p33 := fun hu => cl324 p32 hu
    let p34 := fun hu => cl481 hu a0
    let p35 := of_not_ne (fun hu => cl70 p33 p34 hu)
    let p36 := fun hu => cl344 p35 hu
    cl150 p0 p29 p36
  have cl496 : col 39 = 0 → False := fun a0 =>
    let p0 := fun hu => cl222 hu a0
    cl485 p0
  have cl497 : col 39 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl496 hu
    let p1 := fun hu => cl442 hu
    cl158 p0 a0 p1
  have cl498 : col 1 = 1 → False := fun a0 =>
    let p0 := fun hu => cl196 a0 hu
    cl497 p0
  have cl499 : col 41 = 1 → False := fun a0 =>
    let p0 := fun hu => cl415 hu a0
    cl497 p0
  have cl500 : col 1 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl437 hu
    let p1 := fun hu => cl498 hu
    cl6 p0 p1 a0
  have cl501 : col 41 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl499 hu
    let p1 := fun hu => cl432 hu
    cl166 a0 p0 p1
  have cl502 : col 8 = 2 → False := fun a0 =>
    let p0 := fun hu => cl191 hu a0
    cl500 p0
  have cl503 : col 26 = 2 → False := fun a0 =>
    let p0 := fun hu => cl194 hu a0
    cl500 p0
  have cl504 : col 26 = 0 → False := fun a0 =>
    let p0 := fun hu => cl399 a0 hu
    cl501 p0
  have cl505 : col 8 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl440 hu
    let p1 := fun hu => cl502 hu
    cl34 a0 p0 p1
  have cl506 : col 26 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl504 hu
    let p1 := fun hu => cl503 hu
    cl106 p0 a0 p1
  have cl507 : col 6 = 0 → False := fun a0 =>
    let p0 := fun hu => cl255 a0 hu
    cl505 p0
  have cl508 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl282 hu a0
    cl505 p0
  have cl509 : col 13 = 1 → False := fun a0 =>
    let p0 := fun hu => cl316 a0 hu
    cl506 p0
  have cl510 : col 24 = 1 → False := fun a0 =>
    let p0 := fun hu => cl385 a0 hu
    cl506 p0
  have cl511 : col 24 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl508 hu
    let p1 := fun hu => cl510 hu
    cl98 p0 p1 a0
  have cl512 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl389 hu a0
    cl511 p0
  have cl513 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl392 hu a0
    cl511 p0
  have cl514 : col 42 = 2 → False := fun a0 =>
    let p0 := fun hu => cl507 hu
    let p1 := fun hu => cl263 hu a0
    let p2 := of_not_ne (fun hu => cl26 p0 hu p1)
    let p3 := fun hu => cl259 p2 hu
    let p4 := fun hu => cl512 hu
    let p5 := of_not_ne (fun hu => cl110 hu p3 p4)
    let p6 := fun hu => cl402 p5 hu
    let p7 := fun hu => cl509 hu
    let p8 := fun hu => cl323 hu a0
    let p9 := of_not_ne (fun hu => cl54 hu p7 p8)
    let p10 := fun hu => cl318 p9 hu
    let p11 := fun hu => cl513 hu
    let p12 := of_not_ne (fun hu => cl118 p10 hu p11)
    let p13 := fun hu => cl406 p12 hu
    let p14 := fun hu => cl249 hu p9
    let p15 := fun hu => cl247 hu p2
    let p16 := of_not_ne (fun hu => cl22 p14 p15 hu)
    let p17 := fun hu => cl254 p16 hu
    cl162 p6 p13 p17
  have cl515 : col 42 = 0 → False := fun a0 =>
    let p0 := fun hu => cl417 hu a0
    cl501 p0
  have cl516 : False := 
    let p0 := fun hu => cl515 hu
    let p1 := fun hu => cl441 hu
    let p2 := fun hu => cl514 hu
    cl170 p0 p1 p2
  exact cl516
