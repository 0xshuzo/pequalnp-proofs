import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27512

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

end PEqualNP.Outside.L_lib_27512

open PEqualNP.Outside.L_lib_27512 in
theorem PEqualNP.Outside.L_lib_27512 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 7), (0, 23), (0, 32), (1, 19), (1, 21), (1, 25), (1, 39), (1, 41), (2, 4), (2, 22), (2, 26), (2, 30), (2, 32), (2, 38), (3, 17), (3, 28), (4, 12), (4, 21), (4, 25), (5, 15), (5, 23), (5, 30), (5, 39), (6, 18), (6, 27), (6, 31), (6, 33), (6, 37), (7, 28), (7, 29), (8, 14), (8, 15), (8, 20), (8, 24), (8, 28), (9, 10), (9, 14), (9, 28), (10, 11), (10, 19), (10, 26), (10, 34), (11, 17), (11, 27), (11, 37), (12, 28), (12, 38), (13, 14), (13, 20), (13, 28), (14, 22), (14, 26), (15, 18), (15, 35), (16, 24), (16, 28), (16, 30), (17, 32), (17, 34), (18, 20), (18, 25), (18, 39), (19, 36), (20, 22), (21, 28), (22, 25), (23, 29), (23, 40), (24, 33), (24, 36), (24, 37), (24, 40), (26, 27), (27, 38), (28, 31), (28, 33), (28, 34), (28, 35), (28, 41), (29, 39), (29, 41), (30, 35), (30, 40), (31, 38), (32, 36), (32, 37), (32, 40), (36, 38)] →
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
  have h_uv := (peel h0_cur).1
  let col : ℕ → Fin 3 := fun n => perm (col0 8) (col0 28) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 7), (0, 23), (0, 32), (1, 19), (1, 21), (1, 25), (1, 39), (1, 41), (2, 4), (2, 22), (2, 26), (2, 30), (2, 32), (2, 38), (3, 17), (3, 28), (4, 12), (4, 21), (4, 25), (5, 15), (5, 23), (5, 30), (5, 39), (6, 18), (6, 27), (6, 31), (6, 33), (6, 37), (7, 28), (7, 29), (8, 14), (8, 15), (8, 20), (8, 24), (8, 28), (9, 10), (9, 14), (9, 28), (10, 11), (10, 19), (10, 26), (10, 34), (11, 17), (11, 27), (11, 37), (12, 28), (12, 38), (13, 14), (13, 20), (13, 28), (14, 22), (14, 26), (15, 18), (15, 35), (16, 24), (16, 28), (16, 30), (17, 32), (17, 34), (18, 20), (18, 25), (18, 39), (19, 36), (20, 22), (21, 28), (22, 25), (23, 29), (23, 40), (24, 33), (24, 36), (24, 37), (24, 40), (26, 27), (27, 38), (28, 31), (28, 33), (28, 34), (28, 35), (28, 41), (29, 39), (29, 41), (30, 35), (30, 40), (31, 38), (32, 36), (32, 37), (32, 40), (36, 38)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 8) (col0 28) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 8 = 0 := perm_left (col0 8) (col0 28)
  have cv0 : col 28 = 1 := perm_right (col0 8) (col0 28) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e36, h⟩ := peel h
  have ⟨e37, h⟩ := peel h
  have ⟨e38, h⟩ := peel h
  have ⟨e39, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e41, h⟩ := peel h
  have ⟨e42, h⟩ := peel h
  have ⟨e43, h⟩ := peel h
  have ⟨e44, h⟩ := peel h
  have ⟨e45, h⟩ := peel h
  have ⟨e46, h⟩ := peel h
  have ⟨e47, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have ⟨e81, h⟩ := peel h
  have ⟨e82, h⟩ := peel h
  have ⟨e83, h⟩ := peel h
  have ⟨e84, h⟩ := peel h
  have ⟨e85, h⟩ := peel h
  have ⟨e86, h⟩ := peel h
  have ⟨e87, h⟩ := peel h
  have e88 := (peel h).1
  have cl0 : col 8 ≠ 0 → False := fun h => h cu0
  have cl1 : col 28 ≠ 1 → False := fun h => h cv0
  have cl2 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := fun h0 h1 h2 => fc (col 0) h0 h1 h2
  have cl6 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := fun h0 h1 h2 => fc (col 1) h0 h1 h2
  have cl10 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := fun h0 h1 h2 => fc (col 2) h0 h1 h2
  have cl11 : col 2 = 0 → col 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl12 : col 2 = 0 → col 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl14 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := fun h0 h1 h2 => fc (col 3) h0 h1 h2
  have cl18 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := fun h0 h1 h2 => fc (col 4) h0 h1 h2
  have cl22 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := fun h0 h1 h2 => fc (col 5) h0 h1 h2
  have cl25 : col 5 = 1 → col 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl26 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := fun h0 h1 h2 => fc (col 6) h0 h1 h2
  have cl30 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := fun h0 h1 h2 => fc (col 7) h0 h1 h2
  have cl38 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := fun h0 h1 h2 => fc (col 9) h0 h1 h2
  have cl42 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := fun h0 h1 h2 => fc (col 10) h0 h1 h2
  have cl46 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := fun h0 h1 h2 => fc (col 11) h0 h1 h2
  have cl48 : col 11 = 0 → col 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl50 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := fun h0 h1 h2 => fc (col 12) h0 h1 h2
  have cl58 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := fun h0 h1 h2 => fc (col 14) h0 h1 h2
  have cl62 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := fun h0 h1 h2 => fc (col 15) h0 h1 h2
  have cl66 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := fun h0 h1 h2 => fc (col 16) h0 h1 h2
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl93 : col 22 = 1 → col 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl98 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := fun h0 h1 h2 => fc (col 24) h0 h1 h2
  have cl102 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := fun h0 h1 h2 => fc (col 25) h0 h1 h2
  have cl106 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := fun h0 h1 h2 => fc (col 26) h0 h1 h2
  have cl110 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := fun h0 h1 h2 => fc (col 27) h0 h1 h2
  have cl113 : col 27 = 1 → col 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl118 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := fun h0 h1 h2 => fc (col 29) h0 h1 h2
  have cl122 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := fun h0 h1 h2 => fc (col 30) h0 h1 h2
  have cl126 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := fun h0 h1 h2 => fc (col 31) h0 h1 h2
  have cl130 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := fun h0 h1 h2 => fc (col 32) h0 h1 h2
  have cl133 : col 32 = 1 → col 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl134 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := fun h0 h1 h2 => fc (col 33) h0 h1 h2
  have cl138 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := fun h0 h1 h2 => fc (col 34) h0 h1 h2
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl146 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := fun h0 h1 h2 => fc (col 36) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 0 = 0 → col 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl172 : col 0 = 2 → col 3 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl173 : col 0 = 0 → col 7 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl175 : col 0 = 2 → col 7 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl176 : col 0 = 0 → col 23 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl177 : col 0 = 1 → col 23 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl178 : col 0 = 2 → col 23 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl179 : col 0 = 0 → col 32 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl180 : col 0 = 1 → col 32 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl181 : col 0 = 2 → col 32 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl185 : col 1 = 0 → col 21 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl187 : col 1 = 2 → col 21 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl188 : col 1 = 0 → col 25 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl189 : col 1 = 1 → col 25 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl190 : col 1 = 2 → col 25 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl191 : col 1 = 0 → col 39 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl192 : col 1 = 1 → col 39 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl193 : col 1 = 2 → col 39 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl194 : col 1 = 0 → col 41 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl196 : col 1 = 2 → col 41 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl197 : col 2 = 0 → col 4 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl198 : col 2 = 1 → col 4 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl199 : col 2 = 2 → col 4 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl200 : col 2 = 0 → col 22 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl201 : col 2 = 1 → col 22 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl202 : col 2 = 2 → col 22 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl203 : col 2 = 0 → col 26 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl205 : col 2 = 2 → col 26 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl206 : col 2 = 0 → col 30 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl207 : col 2 = 1 → col 30 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl208 : col 2 = 2 → col 30 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl209 : col 2 = 0 → col 32 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl210 : col 2 = 1 → col 32 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl211 : col 2 = 2 → col 32 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl212 : col 2 = 0 → col 38 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl213 : col 2 = 1 → col 38 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl214 : col 2 = 2 → col 38 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl215 : col 3 = 0 → col 17 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl217 : col 3 = 2 → col 17 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl219 : col 3 = 1 → col 28 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl221 : col 4 = 0 → col 12 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl223 : col 4 = 2 → col 12 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl224 : col 4 = 0 → col 21 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl226 : col 4 = 2 → col 21 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl227 : col 4 = 0 → col 25 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl228 : col 4 = 1 → col 25 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl229 : col 4 = 2 → col 25 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl231 : col 5 = 1 → col 15 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl232 : col 5 = 2 → col 15 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl233 : col 5 = 0 → col 23 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl234 : col 5 = 1 → col 23 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl235 : col 5 = 2 → col 23 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl236 : col 5 = 0 → col 30 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl237 : col 5 = 1 → col 30 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl238 : col 5 = 2 → col 30 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl239 : col 5 = 0 → col 39 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl240 : col 5 = 1 → col 39 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl241 : col 5 = 2 → col 39 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl244 : col 6 = 2 → col 18 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl246 : col 6 = 1 → col 27 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl247 : col 6 = 2 → col 27 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl248 : col 6 = 0 → col 31 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl250 : col 6 = 2 → col 31 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl251 : col 6 = 0 → col 33 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl254 : col 6 = 0 → col 37 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl255 : col 6 = 1 → col 37 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl256 : col 6 = 2 → col 37 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl258 : col 7 = 1 → col 28 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl260 : col 7 = 0 → col 29 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl262 : col 7 = 2 → col 29 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl263 : col 8 = 0 → col 14 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl266 : col 8 = 0 → col 15 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl269 : col 8 = 0 → col 20 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl272 : col 8 = 0 → col 24 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl278 : col 9 = 0 → col 10 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl283 : col 9 = 2 → col 14 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl285 : col 9 = 1 → col 28 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl287 : col 10 = 0 → col 11 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl288 : col 10 = 1 → col 11 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl289 : col 10 = 2 → col 11 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl293 : col 10 = 0 → col 26 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl294 : col 10 = 1 → col 26 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl295 : col 10 = 2 → col 26 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl296 : col 10 = 0 → col 34 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl298 : col 10 = 2 → col 34 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl299 : col 11 = 0 → col 17 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl300 : col 11 = 1 → col 17 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl301 : col 11 = 2 → col 17 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl302 : col 11 = 0 → col 27 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl303 : col 11 = 1 → col 27 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl304 : col 11 = 2 → col 27 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl305 : col 11 = 0 → col 37 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl307 : col 11 = 2 → col 37 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl309 : col 12 = 1 → col 28 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl311 : col 12 = 0 → col 38 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl313 : col 12 = 2 → col 38 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl324 : col 14 = 1 → col 22 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl325 : col 14 = 2 → col 22 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl327 : col 14 = 1 → col 26 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl328 : col 14 = 2 → col 26 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl330 : col 15 = 1 → col 18 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl331 : col 15 = 2 → col 18 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl334 : col 15 = 2 → col 35 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl337 : col 16 = 2 → col 24 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl339 : col 16 = 1 → col 28 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl341 : col 16 = 0 → col 30 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl344 : col 17 = 0 → col 32 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl345 : col 17 = 1 → col 32 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl346 : col 17 = 2 → col 32 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl347 : col 17 = 0 → col 34 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl349 : col 17 = 2 → col 34 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl351 : col 18 = 1 → col 20 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl352 : col 18 = 2 → col 20 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl353 : col 18 = 0 → col 25 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl354 : col 18 = 1 → col 25 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl355 : col 18 = 2 → col 25 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl356 : col 18 = 0 → col 39 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl357 : col 18 = 1 → col 39 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl358 : col 18 = 2 → col 39 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl363 : col 20 = 1 → col 22 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl364 : col 20 = 2 → col 22 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl366 : col 21 = 1 → col 28 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl368 : col 22 = 0 → col 25 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl369 : col 22 = 1 → col 25 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl370 : col 22 = 2 → col 25 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl371 : col 23 = 0 → col 29 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl372 : col 23 = 1 → col 29 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl373 : col 23 = 2 → col 29 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl374 : col 23 = 0 → col 40 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl375 : col 23 = 1 → col 40 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl376 : col 23 = 2 → col 40 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl379 : col 24 = 2 → col 33 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl381 : col 24 = 1 → col 36 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl384 : col 24 = 1 → col 37 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl385 : col 24 = 2 → col 37 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl387 : col 24 = 1 → col 40 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl388 : col 24 = 2 → col 40 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl389 : col 26 = 0 → col 27 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl390 : col 26 = 1 → col 27 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl391 : col 26 = 2 → col 27 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl392 : col 27 = 0 → col 38 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl393 : col 27 = 1 → col 38 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl396 : col 28 = 1 → col 31 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl399 : col 28 = 1 → col 33 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl402 : col 28 = 1 → col 34 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl405 : col 28 = 1 → col 35 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have cl408 : col 28 = 1 → col 41 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl410 : col 29 = 0 → col 39 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl411 : col 29 = 1 → col 39 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl412 : col 29 = 2 → col 39 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl413 : col 29 = 0 → col 41 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl415 : col 29 = 2 → col 41 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl416 : col 30 = 0 → col 35 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have cl419 : col 30 = 0 → col 40 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl420 : col 30 = 1 → col 40 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl421 : col 30 = 2 → col 40 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have cl422 : col 31 = 0 → col 38 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl424 : col 31 = 2 → col 38 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have cl425 : col 32 = 0 → col 36 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl427 : col 32 = 2 → col 36 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have cl428 : col 32 = 0 → col 37 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have cl429 : col 32 = 1 → col 37 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have cl430 : col 32 = 2 → col 37 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have cl431 : col 32 = 0 → col 40 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have cl432 : col 32 = 1 → col 40 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have cl433 : col 32 = 2 → col 40 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have cl434 : col 36 = 0 → col 38 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have cl436 : col 36 = 2 → col 38 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have cl441 : col 3 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl219 a0 p0
  have cl442 : col 7 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl258 a0 p0
  have cl443 : col 14 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl263 p0 a0
  have cl444 : col 15 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl266 p0 a0
  have cl445 : col 20 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl269 p0 a0
  have cl446 : col 24 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl272 p0 a0
  have cl447 : col 9 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl285 a0 p0
  have cl448 : col 12 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl309 a0 p0
  have cl450 : col 16 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl339 a0 p0
  have cl451 : col 21 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl366 a0 p0
  have cl452 : col 31 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl396 p0 a0
  have cl453 : col 33 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl399 p0 a0
  have cl454 : col 34 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl402 p0 a0
  have cl455 : col 35 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl405 p0 a0
  have cl456 : col 41 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl408 p0 a0
  have cl457 : col 25 = 1 → col 4 ≠ 0 → col 1 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl189 hu a0
    let p1 := of_not_ne (fun hu => cl6 hu p0 a2)
    let p2 := fun hu => cl185 p1 hu
    let p3 := fun hu => cl451 hu
    let p4 := fun hu => cl228 hu a0
    let p5 := of_not_ne (fun hu => cl18 a1 p4 hu)
    let p6 := fun hu => cl226 p5 hu
    cl86 p2 p3 p6
  have cl458 : col 14 = 2 → col 10 ≠ 2 → col 26 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl447 hu
    let p1 := fun hu => cl283 hu a0
    let p2 := of_not_ne (fun hu => cl38 hu p0 p1)
    let p3 := fun hu => cl278 p2 hu
    let p4 := fun hu => cl328 a0 hu
    let p5 := of_not_ne (fun hu => cl106 a2 hu p4)
    let p6 := fun hu => cl294 hu p5
    cl42 p3 p6 a1
  have cl459 : col 38 = 2 → col 39 = 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl448 hu
    let p1 := fun hu => cl313 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl221 hu p2
    let p4 := fun hu => cl193 hu a1
    let p5 := fun hu => cl457 hu p3 p4
    let p6 := fun hu => cl446 hu
    let p7 := fun hu => cl388 hu a2
    let p8 := of_not_ne (fun hu => cl98 p6 hu p7)
    let p9 := fun hu => cl381 p8 hu
    let p10 := fun hu => cl436 hu a0
    let p11 := of_not_ne (fun hu => cl146 hu p9 p10)
    let p12 := fun hu => cl425 hu p11
    let p13 := fun hu => cl433 hu a2
    let p14 := of_not_ne (fun hu => cl130 p12 hu p13)
    let p15 := fun hu => cl210 hu p14
    let p16 := fun hu => cl214 hu a0
    let p17 := of_not_ne (fun hu => cl10 hu p15 p16)
    let p18 := fun hu => cl200 p17 hu
    let p19 := fun hu => cl443 hu
    let p20 := fun hu => cl345 hu p14
    let p21 := fun hu => cl180 hu p14
    let p22 := fun hu => cl206 p17 hu
    let p23 := fun hu => cl421 hu a2
    let p24 := of_not_ne (fun hu => cl122 p22 hu p23)
    let p25 := fun hu => cl237 hu p24
    let p26 := fun hu => cl241 hu a1
    let p27 := of_not_ne (fun hu => cl22 hu p25 p26)
    let p28 := fun hu => cl233 p27 hu
    let p29 := fun hu => cl376 hu a2
    let p30 := of_not_ne (fun hu => cl94 p28 hu p29)
    let p31 := fun hu => cl372 p30 hu
    let p32 := fun hu => cl412 hu a1
    let p33 := of_not_ne (fun hu => cl118 hu p31 p32)
    let p34 := fun hu => cl260 hu p33
    let p35 := fun hu => cl442 hu
    let p36 := of_not_ne (fun hu => cl30 p34 p35 hu)
    let p37 := fun hu => cl175 hu p36
    let p38 := of_not_ne (fun hu => cl2 hu p21 p37)
    let p39 := fun hu => cl170 p38 hu
    let p40 := fun hu => cl441 hu
    let p41 := of_not_ne (fun hu => cl14 p39 p40 hu)
    let p42 := fun hu => cl217 p41 hu
    let p43 := of_not_ne (fun hu => cl70 hu p20 p42)
    let p44 := fun hu => cl347 p43 hu
    let p45 := fun hu => cl454 hu
    let p46 := of_not_ne (fun hu => cl138 p44 p45 hu)
    let p47 := fun hu => cl298 hu p46
    let p48 := fun hu => cl203 p17 hu
    let p49 := fun hu => cl458 hu p47 p48
    let p50 := of_not_ne (fun hu => cl58 p19 hu p49)
    let p51 := fun hu => cl324 p50 hu
    let p52 := of_not_ne (fun hu => cl90 p18 p51 hu)
    let p53 := fun hu => cl370 p52 hu
    let p54 := of_not_ne (fun hu => cl102 hu p5 p53)
    let p55 := fun hu => cl353 hu p54
    let p56 := fun hu => cl445 hu
    let p57 := fun hu => cl364 hu p52
    let p58 := of_not_ne (fun hu => cl82 p56 hu p57)
    let p59 := fun hu => cl351 hu p58
    let p60 := fun hu => cl358 hu a1
    cl74 p55 p59 p60
  have cl460 : col 2 = 0 → col 22 ≠ 1 → col 18 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl197 a0 hu
    let p1 := fun hu => cl457 hu p0 a3
    let p2 := fun hu => cl200 a0 hu
    let p3 := of_not_ne (fun hu => cl90 p2 a1 hu)
    let p4 := fun hu => cl370 p3 hu
    let p5 := of_not_ne (fun hu => cl102 hu p1 p4)
    let p6 := fun hu => cl353 hu p5
    let p7 := fun hu => cl445 hu
    let p8 := fun hu => cl364 hu p3
    let p9 := of_not_ne (fun hu => cl82 p7 hu p8)
    let p10 := fun hu => cl351 hu p9
    cl74 p6 p10 a2
  have cl461 : col 30 = 0 → col 5 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl444 hu
    let p1 := fun hu => cl236 hu a0
    let p2 := of_not_ne (fun hu => cl22 p1 hu a1)
    let p3 := fun hu => cl231 p2 hu
    let p4 := fun hu => cl416 a0 hu
    let p5 := fun hu => cl455 hu
    let p6 := of_not_ne (fun hu => cl142 p4 p5 hu)
    let p7 := fun hu => cl334 hu p6
    cl62 p0 p3 p7
  have cl462 : col 27 = 1 → col 6 ≠ 0 → col 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl393 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu p0 a2)
    let p2 := fun hu => cl422 hu p1
    let p3 := fun hu => cl452 hu
    let p4 := fun hu => cl246 hu a0
    let p5 := of_not_ne (fun hu => cl26 a1 p4 hu)
    let p6 := fun hu => cl250 p5 hu
    cl126 p2 p3 p6
  have cl464 : col 27 = 2 → col 11 ≠ 0 → col 10 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl443 hu
    let p1 := fun hu => cl304 hu a0
    let p2 := of_not_ne (fun hu => cl46 a1 hu p1)
    let p3 := fun hu => cl288 hu p2
    let p4 := of_not_ne (fun hu => cl42 hu p3 a2)
    let p5 := fun hu => cl293 p4 hu
    let p6 := fun hu => cl458 hu a2 p5
    let p7 := of_not_ne (fun hu => cl58 p0 hu p6)
    let p8 := fun hu => cl391 hu a0
    let p9 := of_not_ne (fun hu => cl106 p5 hu p8)
    cl327 p7 p9
  have cl465 : col 26 ≠ 0 → col 10 ≠ 2 → col 2 ≠ 1 → col 18 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl443 hu
    let p1 := fun hu => cl458 hu a1 a0
    let p2 := of_not_ne (fun hu => cl58 p0 hu p1)
    let p3 := fun hu => cl324 p2 hu
    let p4 := fun hu => cl460 hu p3 a3 a4
    let p5 := of_not_ne (fun hu => cl10 p4 a2 hu)
    let p6 := fun hu => cl327 p2 hu
    let p7 := of_not_ne (fun hu => cl106 a0 p6 hu)
    cl205 p5 p7
  have cl466 : col 34 = 2 → col 17 ≠ 1 → col 2 ≠ 1 → col 38 ≠ 2 → col 18 ≠ 2 → col 37 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl298 hu a0
    let p1 := of_not_ne (fun hu => cl465 hu p0 a2 a4 a6)
    let p2 := fun hu => cl389 p1 hu
    let p3 := fun hu => cl349 hu a0
    let p4 := of_not_ne (fun hu => cl70 hu a1 p3)
    let p5 := fun hu => cl299 hu p4
    let p6 := fun hu => cl464 hu p5 p0
    let p7 := of_not_ne (fun hu => cl110 p2 hu p6)
    let p8 := of_not_ne (fun hu => cl462 p7 hu a3)
    let p9 := fun hu => cl254 p8 hu
    let p10 := fun hu => cl293 hu p1
    let p11 := of_not_ne (fun hu => cl42 p10 hu p0)
    let p12 := fun hu => cl288 p11 hu
    let p13 := of_not_ne (fun hu => cl46 p5 p12 hu)
    let p14 := fun hu => cl307 p13 hu
    cl150 p9 a5 p14
  have cl467 : col 39 = 2 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl241 hu a0
    let p1 := fun hu => cl461 hu p0
    let p2 := fun hu => cl421 hu a1
    let p3 := of_not_ne (fun hu => cl122 p1 hu p2)
    let p4 := fun hu => cl237 hu p3
    let p5 := of_not_ne (fun hu => cl22 hu p4 p0)
    let p6 := fun hu => cl233 p5 hu
    let p7 := fun hu => cl376 hu a1
    let p8 := of_not_ne (fun hu => cl94 p6 hu p7)
    let p9 := fun hu => cl177 hu p8
    let p10 := fun hu => cl372 p8 hu
    let p11 := fun hu => cl412 hu a0
    let p12 := of_not_ne (fun hu => cl118 hu p10 p11)
    let p13 := fun hu => cl260 hu p12
    let p14 := fun hu => cl442 hu
    let p15 := of_not_ne (fun hu => cl30 p13 p14 hu)
    let p16 := fun hu => cl175 hu p15
    let p17 := of_not_ne (fun hu => cl2 hu p9 p16)
    let p18 := fun hu => cl179 p17 hu
    let p19 := fun hu => cl433 hu a1
    let p20 := of_not_ne (fun hu => cl130 p18 hu p19)
    let p21 := fun hu => cl345 hu p20
    let p22 := fun hu => cl170 p17 hu
    let p23 := fun hu => cl441 hu
    let p24 := of_not_ne (fun hu => cl14 p22 p23 hu)
    let p25 := fun hu => cl217 p24 hu
    let p26 := of_not_ne (fun hu => cl70 hu p21 p25)
    let p27 := fun hu => cl454 hu
    let p28 := fun hu => cl207 hu p3
    let p29 := fun hu => cl459 hu a0 a1 a2
    let p30 := fun hu => cl358 hu a0
    let p31 := fun hu => cl446 hu
    let p32 := fun hu => cl388 hu a1
    let p33 := of_not_ne (fun hu => cl98 p31 hu p32)
    let p34 := fun hu => cl384 p33 hu
    let p35 := fun hu => cl193 hu a0
    let p36 := fun hu => cl466 hu p21 p28 p29 p30 p34 p35
    let p37 := of_not_ne (fun hu => cl138 hu p27 p36)
    cl347 p26 p37
  have cl468 : col 29 = 1 → col 18 ≠ 2 → col 5 ≠ 1 → col 39 ≠ 2 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl444 hu
    let p1 := fun hu => cl411 a0 hu
    let p2 := of_not_ne (fun hu => cl158 hu p1 a3)
    let p3 := fun hu => cl356 hu p2
    let p4 := of_not_ne (fun hu => cl74 p3 hu a1)
    let p5 := fun hu => cl330 hu p4
    let p6 := fun hu => cl372 hu a0
    let p7 := of_not_ne (fun hu => cl94 hu p6 a4)
    let p8 := fun hu => cl233 hu p7
    let p9 := of_not_ne (fun hu => cl22 p8 a2 hu)
    let p10 := fun hu => cl232 p9 hu
    cl62 p0 p5 p10
  have cl469 : col 0 = 0 → col 17 ≠ 0 → col 32 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl179 a0 hu
    let p1 := of_not_ne (fun hu => cl130 p0 hu a2)
    let p2 := fun hu => cl345 hu p1
    let p3 := fun hu => cl170 a0 hu
    let p4 := fun hu => cl441 hu
    let p5 := of_not_ne (fun hu => cl14 p3 p4 hu)
    let p6 := fun hu => cl217 p5 hu
    cl70 a1 p2 p6
  have cl470 : col 32 = 1 → col 30 = 1 → col 34 = 0 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl296 hu a2
    let p1 := fun hu => cl207 hu a1
    let p2 := fun hu => cl442 hu
    let p3 := fun hu => cl347 hu a2
    let p4 := fun hu => cl133 a0 hu
    let p5 := fun hu => cl469 hu p3 p4
    let p6 := fun hu => cl180 hu a0
    let p7 := of_not_ne (fun hu => cl2 p5 p6 hu)
    let p8 := fun hu => cl175 p7 hu
    let p9 := of_not_ne (fun hu => cl30 hu p2 p8)
    let p10 := fun hu => cl260 p9 hu
    let p11 := fun hu => cl415 hu a4
    let p12 := of_not_ne (fun hu => cl118 p10 hu p11)
    let p13 := fun hu => cl411 p12 hu
    let p14 := fun hu => cl467 hu a3 a4
    let p15 := of_not_ne (fun hu => cl158 hu p13 p14)
    let p16 := fun hu => cl191 hu p15
    let p17 := fun hu => cl196 hu a4
    let p18 := of_not_ne (fun hu => cl6 p16 hu p17)
    let p19 := fun hu => cl189 p18 hu
    let p20 := fun hu => cl237 hu a1
    let p21 := fun hu => cl376 hu a3
    let p22 := of_not_ne (fun hu => cl468 p12 hu p20 p14 p21)
    let p23 := fun hu => cl355 p22 hu
    let p24 := of_not_ne (fun hu => cl102 hu p19 p23)
    let p25 := fun hu => cl368 hu p24
    let p26 := fun hu => cl445 hu
    let p27 := fun hu => cl352 p22 hu
    let p28 := of_not_ne (fun hu => cl82 p26 hu p27)
    let p29 := fun hu => cl363 p28 hu
    let p30 := of_not_ne (fun hu => cl90 p25 p29 hu)
    let p31 := fun hu => cl202 hu p30
    let p32 := of_not_ne (fun hu => cl10 hu p1 p31)
    let p33 := fun hu => cl203 p32 hu
    let p34 := fun hu => cl443 hu
    let p35 := fun hu => cl325 hu p30
    let p36 := of_not_ne (fun hu => cl58 p34 hu p35)
    let p37 := fun hu => cl327 p36 hu
    let p38 := of_not_ne (fun hu => cl106 p33 p37 hu)
    let p39 := fun hu => cl295 hu p38
    let p40 := of_not_ne (fun hu => cl42 p0 hu p39)
    let p41 := fun hu => cl288 p40 hu
    let p42 := fun hu => cl345 hu a0
    let p43 := of_not_ne (fun hu => cl70 p3 p42 hu)
    let p44 := fun hu => cl301 hu p43
    let p45 := of_not_ne (fun hu => cl46 hu p41 p44)
    let p46 := fun hu => cl302 p45 hu
    let p47 := fun hu => cl391 p38 hu
    let p48 := of_not_ne (fun hu => cl110 p46 hu p47)
    let p49 := fun hu => cl246 hu p48
    let p50 := fun hu => cl244 hu p22
    let p51 := of_not_ne (fun hu => cl26 hu p49 p50)
    let p52 := fun hu => cl248 p51 hu
    let p53 := fun hu => cl452 hu
    let p54 := fun hu => cl212 p32 hu
    let p55 := fun hu => cl393 p48 hu
    let p56 := of_not_ne (fun hu => cl154 p54 p55 hu)
    let p57 := fun hu => cl424 hu p56
    cl126 p52 p53 p57
  have cl471 : col 29 = 1 → col 22 ≠ 2 → col 5 ≠ 1 → col 39 ≠ 2 → col 23 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl445 hu
    let p1 := of_not_ne (fun hu => cl468 a0 hu a2 a3 a4)
    let p2 := fun hu => cl352 p1 hu
    let p3 := of_not_ne (fun hu => cl82 p0 hu p2)
    let p4 := fun hu => cl363 p3 hu
    let p5 := of_not_ne (fun hu => cl90 hu p4 a1)
    let p6 := fun hu => cl411 a0 hu
    let p7 := of_not_ne (fun hu => cl158 hu p6 a3)
    let p8 := fun hu => cl191 hu p7
    let p9 := of_not_ne (fun hu => cl6 p8 hu a5)
    let p10 := fun hu => cl189 p9 hu
    let p11 := fun hu => cl355 p1 hu
    let p12 := of_not_ne (fun hu => cl102 hu p10 p11)
    cl368 p5 p12
  have cl472 : col 29 = 0 → col 0 ≠ 0 → col 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl371 hu a0
    let p1 := of_not_ne (fun hu => cl94 p0 hu a2)
    let p2 := fun hu => cl177 hu p1
    let p3 := fun hu => cl260 hu a0
    let p4 := fun hu => cl442 hu
    let p5 := of_not_ne (fun hu => cl30 p3 p4 hu)
    let p6 := fun hu => cl175 hu p5
    cl2 a1 p2 p6
  have cl473 : col 30 = 1 → col 2 ≠ 0 → col 29 = 1 → col 39 ≠ 2 → col 23 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl207 hu a0
    let p1 := of_not_ne (fun hu => cl10 a1 p0 hu)
    let p2 := fun hu => cl237 hu a0
    let p3 := of_not_ne (fun hu => cl471 a2 hu p2 a3 a4 a5)
    cl202 p1 p3
  have cl474 : col 32 = 0 → col 29 = 1 → col 39 ≠ 2 → col 36 ≠ 1 → col 30 ≠ 2 → col 23 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl209 hu a0
    let p1 := fun hu => cl473 hu p0 a1 a2 a5 a6
    let p2 := of_not_ne (fun hu => cl122 hu p1 a4)
    let p3 := of_not_ne (fun hu => cl461 p2 hu)
    let p4 := fun hu => cl25 hu p3
    let p5 := of_not_ne (fun hu => cl471 a1 hu p4 a2 a5 a6)
    let p6 := fun hu => cl202 hu p5
    let p7 := of_not_ne (fun hu => cl10 p0 hu p6)
    let p8 := fun hu => cl213 p7 hu
    let p9 := fun hu => cl425 a0 hu
    let p10 := of_not_ne (fun hu => cl146 p9 a3 hu)
    let p11 := fun hu => cl436 p10 hu
    let p12 := of_not_ne (fun hu => cl154 hu p8 p11)
    let p13 := fun hu => cl311 hu p12
    let p14 := fun hu => cl448 hu
    let p15 := fun hu => cl411 a1 hu
    let p16 := of_not_ne (fun hu => cl158 hu p15 a2)
    let p17 := fun hu => cl191 hu p16
    let p18 := of_not_ne (fun hu => cl6 p17 hu a6)
    let p19 := fun hu => cl189 p18 hu
    let p20 := of_not_ne (fun hu => cl468 a1 hu p4 a2 a5)
    let p21 := fun hu => cl355 p20 hu
    let p22 := of_not_ne (fun hu => cl102 hu p19 p21)
    let p23 := fun hu => cl227 hu p22
    let p24 := fun hu => cl198 p7 hu
    let p25 := of_not_ne (fun hu => cl18 p23 p24 hu)
    let p26 := fun hu => cl223 p25 hu
    cl50 p13 p14 p26
  have cl475 : col 34 = 0 → col 40 = 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl347 hu a0
    let p1 := fun hu => cl433 hu a1
    let p2 := fun hu => cl469 hu p0 p1
    let p3 := fun hu => cl376 hu a1
    let p4 := fun hu => cl472 hu p2 p3
    let p5 := fun hu => cl415 hu a2
    let p6 := of_not_ne (fun hu => cl118 p4 hu p5)
    let p7 := fun hu => cl467 hu a1 a2
    let p8 := fun hu => cl446 hu
    let p9 := fun hu => cl388 hu a1
    let p10 := of_not_ne (fun hu => cl98 p8 hu p9)
    let p11 := fun hu => cl381 p10 hu
    let p12 := fun hu => cl421 hu a1
    let p13 := fun hu => cl196 hu a2
    let p14 := fun hu => cl474 hu p6 p7 p11 p12 p3 p13
    let p15 := of_not_ne (fun hu => cl130 p14 hu p1)
    let p16 := fun hu => cl470 p15 hu a0 a1 a2
    let p17 := of_not_ne (fun hu => cl122 hu p16 p12)
    let p18 := fun hu => cl206 hu p17
    let p19 := fun hu => cl210 hu p15
    let p20 := of_not_ne (fun hu => cl10 p18 p19 hu)
    let p21 := fun hu => cl202 p20 hu
    let p22 := of_not_ne (fun hu => cl461 p17 hu)
    let p23 := fun hu => cl25 hu p22
    cl471 p6 p21 p23 p7 p3 p13
  have cl476 : col 29 = 1 → col 17 ≠ 2 → col 39 ≠ 2 → col 36 ≠ 1 → col 32 ≠ 2 → col 30 ≠ 2 → col 23 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl474 hu a0 a2 a3 a5 a6 a7
    let p1 := of_not_ne (fun hu => cl130 p0 hu a4)
    let p2 := fun hu => cl345 hu p1
    let p3 := of_not_ne (fun hu => cl70 hu p2 a1)
    let p4 := fun hu => cl215 hu p3
    let p5 := fun hu => cl441 hu
    let p6 := fun hu => cl372 hu a0
    let p7 := of_not_ne (fun hu => cl94 hu p6 a6)
    let p8 := fun hu => cl176 hu p7
    let p9 := fun hu => cl180 hu p1
    let p10 := of_not_ne (fun hu => cl2 p8 p9 hu)
    let p11 := fun hu => cl172 p10 hu
    cl14 p4 p5 p11
  have cl477 : col 27 = 1 → col 38 ≠ 2 → col 11 ≠ 0 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl462 a0 hu a1)
    let p1 := fun hu => cl254 p0 hu
    let p2 := fun hu => cl303 hu a0
    let p3 := of_not_ne (fun hu => cl46 a2 p2 hu)
    let p4 := fun hu => cl307 p3 hu
    cl150 p1 a3 p4
  have cl478 : col 2 = 2 → col 11 ≠ 0 → col 10 ≠ 2 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl443 hu
    let p1 := fun hu => cl214 a0 hu
    let p2 := fun hu => cl477 hu p1 a1 a3
    let p3 := fun hu => cl464 hu a1 a2
    let p4 := of_not_ne (fun hu => cl110 hu p2 p3)
    let p5 := fun hu => cl389 hu p4
    let p6 := fun hu => cl458 hu a2 p5
    let p7 := of_not_ne (fun hu => cl58 p0 hu p6)
    let p8 := fun hu => cl205 a0 hu
    let p9 := of_not_ne (fun hu => cl106 p5 hu p8)
    cl327 p7 p9
  have cl479 : col 40 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl475 hu a0 a1
    let p1 := fun hu => cl454 hu
    let p2 := of_not_ne (fun hu => cl138 p0 p1 hu)
    let p3 := fun hu => cl349 hu p2
    let p4 := fun hu => cl467 hu a0 a1
    let p5 := fun hu => cl446 hu
    let p6 := fun hu => cl388 hu a0
    let p7 := of_not_ne (fun hu => cl98 p5 hu p6)
    let p8 := fun hu => cl381 p7 hu
    let p9 := fun hu => cl433 hu a0
    let p10 := fun hu => cl421 hu a0
    let p11 := fun hu => cl376 hu a0
    let p12 := fun hu => cl196 hu a1
    let p13 := fun hu => cl476 hu p3 p4 p8 p9 p10 p11 p12
    let p14 := fun hu => cl415 hu a1
    let p15 := of_not_ne (fun hu => cl118 hu p13 p14)
    let p16 := of_not_ne (fun hu => cl472 p15 hu p11)
    let p17 := fun hu => cl179 p16 hu
    let p18 := of_not_ne (fun hu => cl130 p17 hu p9)
    let p19 := fun hu => cl210 hu p18
    let p20 := of_not_ne (fun hu => cl469 p16 hu p9)
    let p21 := fun hu => cl299 hu p20
    let p22 := fun hu => cl298 hu p2
    let p23 := fun hu => cl384 p7 hu
    let p24 := fun hu => cl478 hu p21 p22 p23
    let p25 := of_not_ne (fun hu => cl10 hu p19 p24)
    let p26 := fun hu => cl203 p25 hu
    let p27 := of_not_ne (fun hu => cl465 p26 p22 p19 hu p12)
    let p28 := fun hu => cl410 p15 hu
    let p29 := of_not_ne (fun hu => cl158 p28 hu p4)
    let p30 := fun hu => cl192 hu p29
    let p31 := of_not_ne (fun hu => cl6 hu p30 p12)
    let p32 := fun hu => cl188 p31 hu
    let p33 := fun hu => cl197 p25 hu
    let p34 := fun hu => cl457 hu p33 p12
    let p35 := of_not_ne (fun hu => cl102 p32 p34 hu)
    cl355 p27 p35
  have cl480 : col 2 ≠ 1 → col 23 ≠ 0 → col 2 ≠ 2 → col 10 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl10 hu a0 a2)
    let p1 := fun hu => cl197 p0 hu
    let p2 := fun hu => cl196 hu a4
    let p3 := fun hu => cl457 hu p1 p2
    let p4 := fun hu => cl203 p0 hu
    let p5 := of_not_ne (fun hu => cl465 p4 a3 a0 hu p2)
    let p6 := fun hu => cl355 p5 hu
    let p7 := of_not_ne (fun hu => cl102 hu p3 p6)
    let p8 := fun hu => cl188 hu p7
    let p9 := of_not_ne (fun hu => cl6 p8 hu p2)
    let p10 := fun hu => cl192 p9 hu
    let p11 := fun hu => cl358 p5 hu
    let p12 := of_not_ne (fun hu => cl158 hu p10 p11)
    let p13 := fun hu => cl410 hu p12
    let p14 := fun hu => cl415 hu a4
    let p15 := of_not_ne (fun hu => cl118 p13 hu p14)
    let p16 := fun hu => cl372 hu p15
    let p17 := fun hu => cl239 hu p12
    let p18 := fun hu => cl444 hu
    let p19 := fun hu => cl331 hu p5
    let p20 := of_not_ne (fun hu => cl62 p18 hu p19)
    let p21 := fun hu => cl231 hu p20
    let p22 := of_not_ne (fun hu => cl22 p17 p21 hu)
    let p23 := fun hu => cl235 p22 hu
    cl94 a1 p16 p23
  have cl481 : col 24 = 1 → col 17 = 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl448 hu
    let p2 := fun hu => cl381 a0 hu
    let p3 := fun hu => cl344 a1 hu
    let p4 := fun hu => cl387 a0 hu
    let p5 := fun hu => cl479 hu a2
    let p6 := of_not_ne (fun hu => cl162 hu p4 p5)
    let p7 := fun hu => cl374 hu p6
    let p8 := fun hu => cl299 hu a1
    let p9 := fun hu => cl347 a1 hu
    let p10 := fun hu => cl454 hu
    let p11 := of_not_ne (fun hu => cl138 p9 p10 hu)
    let p12 := fun hu => cl298 hu p11
    let p13 := fun hu => cl384 a0 hu
    let p14 := fun hu => cl478 hu p8 p12 p13
    let p15 := of_not_ne (fun hu => cl480 hu p7 p14 p12 a2)
    let p16 := fun hu => cl210 p15 hu
    let p17 := of_not_ne (fun hu => cl130 p3 p16 hu)
    let p18 := fun hu => cl427 p17 hu
    let p19 := of_not_ne (fun hu => cl146 hu p2 p18)
    let p20 := fun hu => cl434 p19 hu
    let p21 := fun hu => cl213 p15 hu
    let p22 := of_not_ne (fun hu => cl154 p20 p21 hu)
    let p23 := fun hu => cl313 hu p22
    let p24 := of_not_ne (fun hu => cl50 hu p1 p23)
    let p25 := fun hu => cl221 hu p24
    let p26 := fun hu => cl198 p15 hu
    let p27 := of_not_ne (fun hu => cl18 p25 p26 hu)
    let p28 := fun hu => cl226 p27 hu
    let p29 := of_not_ne (fun hu => cl86 hu p0 p28)
    let p30 := fun hu => cl185 hu p29
    let p31 := fun hu => cl196 hu a2
    let p32 := of_not_ne (fun hu => cl6 p30 hu p31)
    let p33 := fun hu => cl192 p32 hu
    let p34 := fun hu => cl457 hu p25 p31
    let p35 := fun hu => cl229 p27 hu
    let p36 := of_not_ne (fun hu => cl102 hu p34 p35)
    let p37 := fun hu => cl353 hu p36
    let p38 := fun hu => cl445 hu
    let p39 := fun hu => cl368 hu p36
    let p40 := fun hu => cl201 p15 hu
    let p41 := of_not_ne (fun hu => cl90 p39 p40 hu)
    let p42 := fun hu => cl364 hu p41
    let p43 := of_not_ne (fun hu => cl82 p38 hu p42)
    let p44 := fun hu => cl351 hu p43
    let p45 := of_not_ne (fun hu => cl74 p37 p44 hu)
    let p46 := fun hu => cl358 p45 hu
    let p47 := of_not_ne (fun hu => cl158 hu p33 p46)
    let p48 := fun hu => cl239 hu p47
    let p49 := fun hu => cl444 hu
    let p50 := fun hu => cl331 hu p45
    let p51 := of_not_ne (fun hu => cl62 p49 hu p50)
    let p52 := fun hu => cl231 hu p51
    let p53 := fun hu => cl419 hu p6
    let p54 := fun hu => cl207 p15 hu
    let p55 := of_not_ne (fun hu => cl122 p53 p54 hu)
    let p56 := fun hu => cl238 hu p55
    cl22 p48 p52 p56
  have cl482 : col 18 = 2 → col 39 ≠ 2 → col 5 ≠ 2 → col 38 ≠ 1 → col 6 ≠ 0 → col 27 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl444 hu
    let p1 := fun hu => cl331 hu a0
    let p2 := of_not_ne (fun hu => cl62 p0 hu p1)
    let p3 := fun hu => cl231 hu p2
    let p4 := of_not_ne (fun hu => cl22 hu p3 a2)
    let p5 := fun hu => cl239 p4 hu
    let p6 := of_not_ne (fun hu => cl158 p5 hu a1)
    let p7 := fun hu => cl192 hu p6
    let p8 := of_not_ne (fun hu => cl6 hu p7 a6)
    let p9 := fun hu => cl188 p8 hu
    let p10 := fun hu => cl448 hu
    let p11 := fun hu => cl244 hu a0
    let p12 := of_not_ne (fun hu => cl26 a4 hu p11)
    let p13 := fun hu => cl246 p12 hu
    let p14 := of_not_ne (fun hu => cl110 hu p13 a5)
    let p15 := fun hu => cl392 p14 hu
    let p16 := of_not_ne (fun hu => cl154 p15 a3 hu)
    let p17 := fun hu => cl313 hu p16
    let p18 := of_not_ne (fun hu => cl50 hu p10 p17)
    let p19 := fun hu => cl221 hu p18
    let p20 := fun hu => cl457 hu p19 a6
    let p21 := fun hu => cl355 a0 hu
    cl102 p9 p20 p21
  have cl483 : col 25 = 0 → col 18 ≠ 2 → col 22 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl445 hu
    let p1 := fun hu => cl353 hu a0
    let p2 := of_not_ne (fun hu => cl74 p1 hu a1)
    let p3 := fun hu => cl351 p2 hu
    let p4 := fun hu => cl368 hu a0
    let p5 := of_not_ne (fun hu => cl90 p4 a2 hu)
    let p6 := fun hu => cl364 hu p5
    cl82 p0 p3 p6
  have cl485 : col 18 = 2 → col 5 ≠ 2 → col 38 ≠ 1 → col 6 ≠ 0 → col 27 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl358 a0 hu
    cl482 a0 p0 a1 a2 a3 a4 a5
  have cl486 : col 4 ≠ 0 → col 25 ≠ 0 → col 4 ≠ 1 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl457 hu a0 a3
    let p1 := of_not_ne (fun hu => cl18 a0 a2 hu)
    let p2 := fun hu => cl229 p1 hu
    cl102 a1 p0 p2
  have cl487 : col 2 = 1 → col 6 ≠ 0 → col 30 ≠ 0 → col 27 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl207 a0 hu
    let p1 := of_not_ne (fun hu => cl122 a2 p0 hu)
    let p2 := fun hu => cl238 hu p1
    let p3 := fun hu => cl213 a0 hu
    let p4 := fun hu => cl485 hu p2 p3 a1 a3 a4
    let p5 := fun hu => cl201 a0 hu
    let p6 := fun hu => cl483 hu p4 p5
    let p7 := fun hu => cl198 a0 hu
    let p8 := of_not_ne (fun hu => cl486 hu p6 p7 a4)
    let p9 := fun hu => cl221 p8 hu
    let p10 := fun hu => cl448 hu
    let p11 := of_not_ne (fun hu => cl50 p9 p10 hu)
    let p12 := fun hu => cl313 p11 hu
    let p13 := fun hu => cl462 hu a1 p12
    let p14 := of_not_ne (fun hu => cl110 hu p13 a3)
    let p15 := of_not_ne (fun hu => cl154 hu p3 p12)
    cl392 p14 p15
  have cl488 : col 2 ≠ 2 → col 17 = 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl453 hu
    let p1 := fun hu => cl446 hu
    let p2 := fun hu => cl481 hu a1 a2
    let p3 := of_not_ne (fun hu => cl98 p1 p2 hu)
    let p4 := fun hu => cl379 p3 hu
    let p5 := of_not_ne (fun hu => cl134 hu p0 p4)
    let p6 := fun hu => cl251 hu p5
    let p7 := fun hu => cl450 hu
    let p8 := fun hu => cl337 hu p3
    let p9 := of_not_ne (fun hu => cl66 hu p7 p8)
    let p10 := fun hu => cl341 p9 hu
    let p11 := fun hu => cl299 hu a1
    let p12 := fun hu => cl347 a1 hu
    let p13 := fun hu => cl454 hu
    let p14 := of_not_ne (fun hu => cl138 p12 p13 hu)
    let p15 := fun hu => cl298 hu p14
    let p16 := fun hu => cl464 hu p11 p15
    let p17 := fun hu => cl196 hu a2
    let p18 := fun hu => cl487 hu p6 p10 p16 p17
    let p19 := of_not_ne (fun hu => cl480 p18 hu a0 p15 a2)
    let p20 := fun hu => cl233 hu p19
    let p21 := fun hu => cl444 hu
    let p22 := of_not_ne (fun hu => cl10 hu p18 a0)
    let p23 := fun hu => cl203 p22 hu
    let p24 := of_not_ne (fun hu => cl465 p23 p15 p18 hu p17)
    let p25 := fun hu => cl331 hu p24
    let p26 := of_not_ne (fun hu => cl62 p21 hu p25)
    let p27 := fun hu => cl231 hu p26
    let p28 := of_not_ne (fun hu => cl22 p20 p27 hu)
    let p29 := fun hu => cl374 p19 hu
    let p30 := fun hu => cl479 hu a2
    let p31 := of_not_ne (fun hu => cl162 p29 hu p30)
    let p32 := fun hu => cl420 hu p31
    let p33 := of_not_ne (fun hu => cl122 p10 p32 hu)
    cl238 p28 p33
  have cl489 : col 17 = 0 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl344 a0 hu
    let p1 := of_not_ne (fun hu => cl488 hu a0 a1)
    let p2 := fun hu => cl211 p1 hu
    let p3 := of_not_ne (fun hu => cl130 p0 hu p2)
    let p4 := fun hu => cl299 hu a0
    let p5 := fun hu => cl347 a0 hu
    let p6 := fun hu => cl454 hu
    let p7 := of_not_ne (fun hu => cl138 p5 p6 hu)
    let p8 := fun hu => cl298 hu p7
    let p9 := of_not_ne (fun hu => cl478 p1 p4 p8 hu)
    cl429 p3 p9
  have cl490 : col 37 = 1 → col 2 = 2 → col 40 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl450 hu
    let p1 := fun hu => cl446 hu
    let p2 := fun hu => cl384 hu a0
    let p3 := of_not_ne (fun hu => cl98 p1 p2 hu)
    let p4 := fun hu => cl337 hu p3
    let p5 := of_not_ne (fun hu => cl66 hu p0 p4)
    let p6 := fun hu => cl341 p5 hu
    let p7 := fun hu => cl429 hu a0
    let p8 := fun hu => cl211 a1 hu
    let p9 := of_not_ne (fun hu => cl130 hu p7 p8)
    let p10 := fun hu => cl431 p9 hu
    let p11 := of_not_ne (fun hu => cl162 p10 hu a2)
    let p12 := fun hu => cl420 hu p11
    let p13 := fun hu => cl208 a1 hu
    cl122 p6 p12 p13
  have cl491 : col 2 = 2 → col 10 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl446 hu
    let p1 := fun hu => cl479 hu a2
    let p2 := fun hu => cl490 hu a0 p1
    let p3 := of_not_ne (fun hu => cl478 a0 hu a1 p2)
    let p4 := fun hu => cl305 p3 hu
    let p5 := of_not_ne (fun hu => cl150 p4 p2 hu)
    let p6 := fun hu => cl385 hu p5
    let p7 := of_not_ne (fun hu => cl98 p0 hu p6)
    let p8 := fun hu => cl387 p7 hu
    let p9 := of_not_ne (fun hu => cl162 hu p8 p1)
    let p10 := fun hu => cl374 hu p9
    let p11 := fun hu => cl489 hu a2
    let p12 := fun hu => cl211 a0 hu
    let p13 := fun hu => cl469 hu p11 p12
    let p14 := fun hu => cl431 hu p9
    let p15 := of_not_ne (fun hu => cl130 p14 hu p12)
    let p16 := fun hu => cl180 hu p15
    let p17 := of_not_ne (fun hu => cl2 p13 p16 hu)
    let p18 := fun hu => cl178 p17 hu
    let p19 := of_not_ne (fun hu => cl94 p10 hu p18)
    let p20 := fun hu => cl472 hu p13 p18
    let p21 := fun hu => cl415 hu a2
    let p22 := of_not_ne (fun hu => cl118 p20 hu p21)
    cl372 p19 p22
  have cl492 : col 37 = 2 → col 10 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl446 hu
    let p1 := fun hu => cl385 hu a0
    let p2 := of_not_ne (fun hu => cl98 p0 hu p1)
    let p3 := fun hu => cl387 p2 hu
    let p4 := fun hu => cl479 hu a2
    let p5 := of_not_ne (fun hu => cl162 hu p3 p4)
    let p6 := fun hu => cl374 hu p5
    let p7 := fun hu => cl491 hu a1 a2
    let p8 := of_not_ne (fun hu => cl480 hu p6 p7 a1 a2)
    let p9 := fun hu => cl431 hu p5
    let p10 := fun hu => cl430 hu a0
    let p11 := of_not_ne (fun hu => cl130 p9 hu p10)
    cl210 p8 p11
  have cl493 : col 37 = 1 → col 2 ≠ 2 → col 10 ≠ 2 → col 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl453 hu
    let p1 := fun hu => cl446 hu
    let p2 := fun hu => cl384 hu a0
    let p3 := of_not_ne (fun hu => cl98 p1 p2 hu)
    let p4 := fun hu => cl379 p3 hu
    let p5 := of_not_ne (fun hu => cl134 hu p0 p4)
    let p6 := fun hu => cl251 hu p5
    let p7 := fun hu => cl450 hu
    let p8 := fun hu => cl337 hu p3
    let p9 := of_not_ne (fun hu => cl66 hu p7 p8)
    let p10 := fun hu => cl341 p9 hu
    let p11 := fun hu => cl255 hu a0
    let p12 := of_not_ne (fun hu => cl26 p6 p11 hu)
    let p13 := fun hu => cl247 p12 hu
    let p14 := fun hu => cl487 hu p6 p10 p13 a3
    let p15 := of_not_ne (fun hu => cl10 hu p14 a1)
    let p16 := fun hu => cl203 p15 hu
    let p17 := fun hu => cl244 p12 hu
    cl465 p16 a2 p14 p17 a3
  have cl494 : col 30 ≠ 0 → col 10 ≠ 2 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl491 hu a1 a2
    let p1 := fun hu => cl196 hu a2
    let p2 := fun hu => cl493 hu p0 a1 p1
    let p3 := fun hu => cl492 hu a1 a2
    let p4 := of_not_ne (fun hu => cl150 hu p2 p3)
    let p5 := fun hu => cl254 hu p4
    let p6 := fun hu => cl305 hu p4
    let p7 := fun hu => cl464 hu p6 a1
    let p8 := fun hu => cl487 hu p5 a0 p7 p1
    let p9 := of_not_ne (fun hu => cl480 p8 hu p0 a1 a2)
    let p10 := fun hu => cl233 hu p9
    let p11 := fun hu => cl444 hu
    let p12 := of_not_ne (fun hu => cl10 hu p8 p0)
    let p13 := fun hu => cl203 p12 hu
    let p14 := of_not_ne (fun hu => cl465 p13 a1 p8 hu p1)
    let p15 := fun hu => cl331 hu p14
    let p16 := of_not_ne (fun hu => cl62 p11 hu p15)
    let p17 := fun hu => cl231 hu p16
    let p18 := of_not_ne (fun hu => cl22 p10 p17 hu)
    let p19 := fun hu => cl374 p9 hu
    let p20 := fun hu => cl479 hu a2
    let p21 := of_not_ne (fun hu => cl162 p19 hu p20)
    let p22 := fun hu => cl420 hu p21
    let p23 := of_not_ne (fun hu => cl122 a0 p22 hu)
    cl238 p18 p23
  have cl495 : col 30 = 0 → col 40 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl446 hu
    let p1 := fun hu => cl419 a0 hu
    let p2 := of_not_ne (fun hu => cl162 p1 hu a1)
    let p3 := fun hu => cl387 hu p2
    let p4 := fun hu => cl341 hu a0
    let p5 := fun hu => cl450 hu
    let p6 := of_not_ne (fun hu => cl66 p4 p5 hu)
    let p7 := fun hu => cl337 p6 hu
    cl98 p0 p3 p7
  have cl496 : col 32 ≠ 2 → col 40 = 0 → col 41 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl374 hu a1
    let p1 := fun hu => cl489 hu a2
    let p2 := fun hu => cl469 hu p1 a0
    let p3 := fun hu => cl431 hu a1
    let p4 := of_not_ne (fun hu => cl130 p3 hu a0)
    let p5 := fun hu => cl180 hu p4
    let p6 := of_not_ne (fun hu => cl2 p2 p5 hu)
    let p7 := fun hu => cl178 p6 hu
    let p8 := of_not_ne (fun hu => cl94 p0 hu p7)
    let p9 := fun hu => cl472 hu p2 p7
    let p10 := fun hu => cl415 hu a2
    let p11 := of_not_ne (fun hu => cl118 p9 hu p10)
    cl372 p8 p11
  have cl497 : col 24 = 1 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl384 a0 hu
    let p1 := fun hu => cl387 a0 hu
    let p2 := fun hu => cl479 hu a1
    let p3 := of_not_ne (fun hu => cl162 hu p1 p2)
    let p4 := of_not_ne (fun hu => cl496 hu p3 a1)
    let p5 := fun hu => cl430 p4 hu
    let p6 := of_not_ne (fun hu => cl150 hu p0 p5)
    let p7 := fun hu => cl305 hu p6
    let p8 := fun hu => cl489 hu a1
    let p9 := fun hu => cl346 hu p4
    let p10 := of_not_ne (fun hu => cl70 p8 hu p9)
    let p11 := fun hu => cl300 hu p10
    let p12 := fun hu => cl495 hu p2
    let p13 := of_not_ne (fun hu => cl494 p12 hu a1)
    let p14 := fun hu => cl289 p13 hu
    cl46 p7 p11 p14
  have cl498 : col 32 = 2 → col 41 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl453 hu
    let p1 := fun hu => cl446 hu
    let p2 := fun hu => cl497 hu a1
    let p3 := of_not_ne (fun hu => cl98 p1 p2 hu)
    let p4 := fun hu => cl379 p3 hu
    let p5 := of_not_ne (fun hu => cl134 hu p0 p4)
    let p6 := fun hu => cl251 hu p5
    let p7 := fun hu => cl433 a0 hu
    let p8 := fun hu => cl495 hu p7
    let p9 := fun hu => cl489 hu a1
    let p10 := fun hu => cl346 hu a0
    let p11 := of_not_ne (fun hu => cl70 p9 hu p10)
    let p12 := fun hu => cl300 hu p11
    let p13 := of_not_ne (fun hu => cl494 p8 hu a1)
    let p14 := fun hu => cl289 p13 hu
    let p15 := of_not_ne (fun hu => cl46 hu p12 p14)
    let p16 := fun hu => cl305 p15 hu
    let p17 := fun hu => cl430 a0 hu
    let p18 := of_not_ne (fun hu => cl150 p16 hu p17)
    let p19 := fun hu => cl255 hu p18
    let p20 := of_not_ne (fun hu => cl26 p6 p19 hu)
    let p21 := fun hu => cl247 p20 hu
    let p22 := fun hu => cl196 hu a1
    let p23 := fun hu => cl487 hu p6 p8 p21 p22
    let p24 := fun hu => cl211 hu a0
    let p25 := of_not_ne (fun hu => cl10 hu p23 p24)
    let p26 := fun hu => cl203 p25 hu
    let p27 := fun hu => cl302 p15 hu
    let p28 := of_not_ne (fun hu => cl110 p27 hu p21)
    let p29 := fun hu => cl390 hu p28
    let p30 := fun hu => cl295 p13 hu
    cl106 p26 p29 p30
  have cl499 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl453 hu
    let p1 := fun hu => cl446 hu
    let p2 := fun hu => cl497 hu a0
    let p3 := of_not_ne (fun hu => cl98 p1 p2 hu)
    let p4 := fun hu => cl379 p3 hu
    let p5 := of_not_ne (fun hu => cl134 hu p0 p4)
    let p6 := fun hu => cl251 hu p5
    let p7 := fun hu => cl498 hu a0
    let p8 := fun hu => cl496 p7 hu a0
    let p9 := fun hu => cl479 hu a0
    let p10 := of_not_ne (fun hu => cl162 p8 hu p9)
    let p11 := fun hu => cl432 hu p10
    let p12 := of_not_ne (fun hu => cl130 hu p11 p7)
    let p13 := fun hu => cl428 p12 hu
    let p14 := fun hu => cl385 p3 hu
    let p15 := of_not_ne (fun hu => cl150 p13 hu p14)
    let p16 := fun hu => cl255 hu p15
    let p17 := of_not_ne (fun hu => cl26 p6 p16 hu)
    let p18 := fun hu => cl209 hu p12
    let p19 := fun hu => cl495 hu p9
    let p20 := fun hu => cl420 hu p10
    let p21 := of_not_ne (fun hu => cl122 p19 p20 hu)
    let p22 := fun hu => cl208 hu p21
    let p23 := of_not_ne (fun hu => cl10 p18 hu p22)
    let p24 := fun hu => cl196 hu a0
    let p25 := of_not_ne (fun hu => cl487 p23 p6 p19 hu p24)
    cl247 p17 p25
  have cl500 : col 41 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl456 hu
    let p1 := fun hu => cl499 hu
    cl166 a0 p0 p1
  have cl501 : col 1 = 0 → False := fun a0 =>
    let p0 := fun hu => cl194 a0 hu
    cl500 p0
  have cl502 : col 29 = 0 → False := fun a0 =>
    let p0 := fun hu => cl413 a0 hu
    cl500 p0
  have cl503 : col 37 = 1 → col 2 ≠ 0 → col 40 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl453 hu
    let p1 := fun hu => cl446 hu
    let p2 := fun hu => cl384 hu a0
    let p3 := of_not_ne (fun hu => cl98 p1 p2 hu)
    let p4 := fun hu => cl379 p3 hu
    let p5 := of_not_ne (fun hu => cl134 hu p0 p4)
    let p6 := fun hu => cl251 hu p5
    let p7 := fun hu => cl255 hu a0
    let p8 := of_not_ne (fun hu => cl26 p6 p7 hu)
    let p9 := fun hu => cl244 p8 hu
    let p10 := fun hu => cl388 p3 hu
    let p11 := fun hu => cl490 a0 hu p10
    let p12 := of_not_ne (fun hu => cl10 a1 hu p11)
    let p13 := fun hu => cl201 p12 hu
    let p14 := fun hu => cl483 hu p9 p13
    let p15 := fun hu => cl495 hu p10
    let p16 := fun hu => cl247 p8 hu
    let p17 := of_not_ne (fun hu => cl487 p12 p6 p15 p16 hu)
    let p18 := fun hu => cl190 p17 hu
    let p19 := of_not_ne (fun hu => cl102 p14 hu p18)
    let p20 := fun hu => cl354 hu p19
    let p21 := of_not_ne (fun hu => cl74 hu p20 p9)
    let p22 := fun hu => cl356 p21 hu
    let p23 := fun hu => cl193 p17 hu
    let p24 := of_not_ne (fun hu => cl158 p22 hu p23)
    let p25 := fun hu => cl240 hu p24
    let p26 := fun hu => cl207 p12 hu
    let p27 := of_not_ne (fun hu => cl122 p15 p26 hu)
    let p28 := fun hu => cl238 hu p27
    let p29 := of_not_ne (fun hu => cl22 hu p25 p28)
    let p30 := fun hu => cl233 p29 hu
    let p31 := of_not_ne (fun hu => cl162 a2 hu p10)
    let p32 := fun hu => cl375 hu p31
    let p33 := fun hu => cl502 hu
    let p34 := fun hu => cl411 hu p24
    let p35 := of_not_ne (fun hu => cl118 p33 p34 hu)
    let p36 := fun hu => cl373 hu p35
    cl94 p30 p32 p36
  have cl504 : col 1 = 2 → col 22 ≠ 2 → col 4 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl451 hu
    let p1 := fun hu => cl187 a0 hu
    let p2 := of_not_ne (fun hu => cl86 hu p0 p1)
    let p3 := fun hu => cl224 hu p2
    let p4 := of_not_ne (fun hu => cl18 p3 hu a2)
    let p5 := fun hu => cl228 p4 hu
    let p6 := fun hu => cl190 a0 hu
    let p7 := of_not_ne (fun hu => cl102 hu p5 p6)
    let p8 := fun hu => cl353 hu p7
    let p9 := fun hu => cl445 hu
    let p10 := fun hu => cl368 hu p7
    let p11 := of_not_ne (fun hu => cl90 p10 hu a1)
    let p12 := fun hu => cl363 hu p11
    let p13 := of_not_ne (fun hu => cl82 p9 p12 hu)
    let p14 := fun hu => cl352 hu p13
    let p15 := of_not_ne (fun hu => cl74 p8 hu p14)
    let p16 := fun hu => cl357 p15 hu
    let p17 := fun hu => cl193 a0 hu
    let p18 := of_not_ne (fun hu => cl158 hu p16 p17)
    let p19 := fun hu => cl239 hu p18
    let p20 := fun hu => cl444 hu
    let p21 := fun hu => cl330 hu p15
    let p22 := of_not_ne (fun hu => cl62 p20 p21 hu)
    let p23 := fun hu => cl232 hu p22
    cl22 p19 a3 p23
  have cl505 : col 5 = 0 → col 39 ≠ 1 → col 23 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl502 hu
    let p1 := fun hu => cl233 a0 hu
    let p2 := of_not_ne (fun hu => cl94 p1 hu a2)
    let p3 := fun hu => cl372 p2 hu
    let p4 := fun hu => cl239 a0 hu
    let p5 := of_not_ne (fun hu => cl158 p4 a1 hu)
    let p6 := fun hu => cl412 hu p5
    cl118 p0 p3 p6
  have cl506 : col 30 = 1 → col 23 ≠ 2 → col 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl501 hu
    let p1 := fun hu => cl207 hu a0
    let p2 := of_not_ne (fun hu => cl10 a2 p1 hu)
    let p3 := fun hu => cl202 p2 hu
    let p4 := fun hu => cl199 p2 hu
    let p5 := fun hu => cl237 hu a0
    let p6 := fun hu => cl504 hu p3 p4 p5
    let p7 := of_not_ne (fun hu => cl6 p0 hu p6)
    let p8 := fun hu => cl189 p7 hu
    let p9 := fun hu => cl192 p7 hu
    let p10 := fun hu => cl505 hu p9 a1
    let p11 := of_not_ne (fun hu => cl22 p10 p5 hu)
    let p12 := fun hu => cl241 p11 hu
    let p13 := of_not_ne (fun hu => cl158 hu p9 p12)
    let p14 := fun hu => cl356 hu p13
    let p15 := fun hu => cl444 hu
    let p16 := fun hu => cl232 p11 hu
    let p17 := of_not_ne (fun hu => cl62 p15 hu p16)
    let p18 := fun hu => cl330 p17 hu
    let p19 := of_not_ne (fun hu => cl74 p14 p18 hu)
    let p20 := fun hu => cl355 p19 hu
    let p21 := of_not_ne (fun hu => cl102 hu p8 p20)
    let p22 := fun hu => cl368 hu p21
    let p23 := fun hu => cl445 hu
    let p24 := fun hu => cl352 p19 hu
    let p25 := of_not_ne (fun hu => cl82 p23 hu p24)
    let p26 := fun hu => cl363 p25 hu
    cl90 p22 p26 p3
  have cl507 : col 25 = 0 → col 22 ≠ 1 → col 38 ≠ 2 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl368 hu a0
    let p1 := of_not_ne (fun hu => cl90 p0 a1 hu)
    let p2 := fun hu => cl202 hu p1
    let p3 := of_not_ne (fun hu => cl10 a3 hu p2)
    let p4 := fun hu => cl213 p3 hu
    let p5 := of_not_ne (fun hu => cl154 hu p4 a2)
    let p6 := fun hu => cl311 hu p5
    let p7 := fun hu => cl448 hu
    let p8 := fun hu => cl227 hu a0
    let p9 := fun hu => cl198 p3 hu
    let p10 := of_not_ne (fun hu => cl18 p8 p9 hu)
    let p11 := fun hu => cl223 p10 hu
    cl50 p6 p7 p11
  have cl508 : col 4 = 2 → col 38 ≠ 2 → col 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl448 hu
    let p1 := fun hu => cl223 a0 hu
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl311 p2 hu
    let p4 := fun hu => cl199 hu a0
    let p5 := of_not_ne (fun hu => cl10 a2 hu p4)
    let p6 := fun hu => cl213 p5 hu
    cl154 p3 p6 a1
  have cl509 : col 2 = 1 → col 18 ≠ 1 → col 39 ≠ 2 → col 38 ≠ 2 → col 2 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl501 hu
    let p1 := fun hu => cl198 a0 hu
    let p2 := fun hu => cl508 hu a3 a4
    let p3 := of_not_ne (fun hu => cl18 hu p1 p2)
    let p4 := fun hu => cl224 p3 hu
    let p5 := fun hu => cl451 hu
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl187 hu p6
    let p8 := of_not_ne (fun hu => cl6 p0 hu p7)
    let p9 := fun hu => cl192 p8 hu
    let p10 := of_not_ne (fun hu => cl158 hu p9 a2)
    let p11 := fun hu => cl356 hu p10
    let p12 := fun hu => cl201 a0 hu
    let p13 := fun hu => cl507 hu p12 a3 a4
    let p14 := fun hu => cl189 p8 hu
    let p15 := of_not_ne (fun hu => cl102 p13 p14 hu)
    let p16 := fun hu => cl355 hu p15
    cl74 p11 a1 p16
  have cl510 : col 32 = 0 → col 40 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl501 hu
    let p1 := fun hu => cl209 hu a0
    let p2 := fun hu => cl444 hu
    let p3 := fun hu => cl446 hu
    let p4 := fun hu => cl428 a0 hu
    let p5 := fun hu => cl503 hu p1 a1
    let p6 := of_not_ne (fun hu => cl150 p4 p5 hu)
    let p7 := fun hu => cl385 hu p6
    let p8 := of_not_ne (fun hu => cl98 p3 hu p7)
    let p9 := fun hu => cl387 p8 hu
    let p10 := of_not_ne (fun hu => cl162 a1 p9 hu)
    let p11 := fun hu => cl376 hu p10
    let p12 := fun hu => cl506 hu p11 p1
    let p13 := fun hu => cl421 hu p10
    let p14 := of_not_ne (fun hu => cl122 hu p12 p13)
    let p15 := of_not_ne (fun hu => cl461 p14 hu)
    let p16 := fun hu => cl232 p15 hu
    let p17 := of_not_ne (fun hu => cl62 p2 hu p16)
    let p18 := fun hu => cl330 p17 hu
    let p19 := fun hu => cl241 p15 hu
    let p20 := fun hu => cl425 a0 hu
    let p21 := fun hu => cl381 p8 hu
    let p22 := of_not_ne (fun hu => cl146 p20 p21 hu)
    let p23 := fun hu => cl436 p22 hu
    let p24 := fun hu => cl509 hu p18 p19 p23 p1
    let p25 := of_not_ne (fun hu => cl10 p1 p24 hu)
    let p26 := fun hu => cl202 p25 hu
    let p27 := fun hu => cl508 hu p23 p1
    let p28 := fun hu => cl25 hu p15
    let p29 := fun hu => cl504 hu p26 p27 p28
    let p30 := of_not_ne (fun hu => cl6 p0 hu p29)
    let p31 := fun hu => cl189 p30 hu
    let p32 := fun hu => cl192 p30 hu
    let p33 := of_not_ne (fun hu => cl158 hu p32 p19)
    let p34 := fun hu => cl356 hu p33
    let p35 := of_not_ne (fun hu => cl74 p34 p18 hu)
    let p36 := fun hu => cl355 p35 hu
    let p37 := of_not_ne (fun hu => cl102 hu p31 p36)
    let p38 := fun hu => cl445 hu
    let p39 := fun hu => cl352 p35 hu
    let p40 := of_not_ne (fun hu => cl82 p38 hu p39)
    let p41 := fun hu => cl363 p40 hu
    cl507 p37 p41 p23 p1
  have cl511 : col 2 = 2 → col 23 ≠ 2 → col 30 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl501 hu
    let p1 := fun hu => cl202 a0 hu
    let p2 := fun hu => cl199 a0 hu
    let p3 := fun hu => cl12 hu a0
    let p4 := fun hu => cl506 hu a1 p3
    let p5 := of_not_ne (fun hu => cl122 hu p4 a2)
    let p6 := of_not_ne (fun hu => cl461 p5 hu)
    let p7 := fun hu => cl25 hu p6
    let p8 := fun hu => cl504 hu p1 p2 p7
    let p9 := of_not_ne (fun hu => cl6 p0 hu p8)
    let p10 := fun hu => cl189 p9 hu
    let p11 := fun hu => cl192 p9 hu
    let p12 := fun hu => cl241 p6 hu
    let p13 := of_not_ne (fun hu => cl158 hu p11 p12)
    let p14 := fun hu => cl356 hu p13
    let p15 := fun hu => cl444 hu
    let p16 := fun hu => cl232 p6 hu
    let p17 := of_not_ne (fun hu => cl62 p15 hu p16)
    let p18 := fun hu => cl330 p17 hu
    let p19 := of_not_ne (fun hu => cl74 p14 p18 hu)
    let p20 := fun hu => cl355 p19 hu
    let p21 := of_not_ne (fun hu => cl102 hu p10 p20)
    let p22 := fun hu => cl445 hu
    let p23 := fun hu => cl352 p19 hu
    let p24 := of_not_ne (fun hu => cl82 p22 hu p23)
    let p25 := fun hu => cl363 p24 hu
    let p26 := fun hu => cl214 a0 hu
    cl507 p21 p25 p26 p3
  have cl512 : col 26 = 2 → col 27 ≠ 1 → col 17 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl454 hu
    let p1 := fun hu => cl349 a2 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl296 hu p2
    let p4 := fun hu => cl295 hu a0
    let p5 := of_not_ne (fun hu => cl42 p3 hu p4)
    let p6 := fun hu => cl391 a0 hu
    let p7 := of_not_ne (fun hu => cl110 hu a1 p6)
    let p8 := fun hu => cl302 hu p7
    let p9 := fun hu => cl301 hu a2
    let p10 := of_not_ne (fun hu => cl46 p8 hu p9)
    cl288 p5 p10
  have cl513 : col 22 ≠ 2 → col 4 ≠ 2 → col 5 ≠ 1 → col 22 ≠ 0 → col 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl501 hu
    let p1 := fun hu => cl504 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => cl6 p0 hu p1)
    let p3 := fun hu => cl192 p2 hu
    let p4 := fun hu => cl505 hu p3 a4
    let p5 := of_not_ne (fun hu => cl22 p4 a2 hu)
    let p6 := fun hu => cl241 p5 hu
    let p7 := of_not_ne (fun hu => cl158 hu p3 p6)
    let p8 := fun hu => cl356 hu p7
    let p9 := fun hu => cl444 hu
    let p10 := fun hu => cl232 p5 hu
    let p11 := of_not_ne (fun hu => cl62 p9 hu p10)
    let p12 := fun hu => cl330 p11 hu
    let p13 := fun hu => cl445 hu
    let p14 := of_not_ne (fun hu => cl90 a3 hu a0)
    let p15 := fun hu => cl363 hu p14
    let p16 := of_not_ne (fun hu => cl82 p13 p15 hu)
    let p17 := fun hu => cl352 hu p16
    cl74 p8 p12 p17
  have cl514 : col 4 ≠ 2 → col 5 ≠ 1 → col 38 ≠ 0 → col 26 ≠ 0 → col 22 ≠ 0 → col 4 ≠ 0 → col 23 ≠ 2 → col 17 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => cl443 hu
    let p1 := of_not_ne (fun hu => cl513 hu a0 a1 a4 a6)
    let p2 := fun hu => cl325 hu p1
    let p3 := of_not_ne (fun hu => cl58 p0 hu p2)
    let p4 := fun hu => cl327 p3 hu
    let p5 := of_not_ne (fun hu => cl106 a3 p4 hu)
    let p6 := of_not_ne (fun hu => cl512 p5 hu a7)
    let p7 := fun hu => cl246 hu p6
    let p8 := of_not_ne (fun hu => cl18 a5 hu a0)
    let p9 := fun hu => cl228 p8 hu
    let p10 := fun hu => cl370 p1 hu
    let p11 := of_not_ne (fun hu => cl102 hu p9 p10)
    let p12 := fun hu => cl93 hu p1
    let p13 := of_not_ne (fun hu => cl483 p11 hu p12)
    let p14 := fun hu => cl244 hu p13
    let p15 := of_not_ne (fun hu => cl26 hu p7 p14)
    let p16 := fun hu => cl248 p15 hu
    let p17 := fun hu => cl452 hu
    let p18 := fun hu => cl393 p6 hu
    let p19 := of_not_ne (fun hu => cl154 a2 p18 hu)
    let p20 := fun hu => cl424 hu p19
    cl126 p16 p17 p20
  have cl515 : col 27 = 1 → col 38 ≠ 0 → col 11 ≠ 2 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl452 hu
    let p1 := fun hu => cl393 a0 hu
    let p2 := of_not_ne (fun hu => cl154 a1 p1 hu)
    let p3 := fun hu => cl424 hu p2
    let p4 := of_not_ne (fun hu => cl126 hu p0 p3)
    let p5 := fun hu => cl248 hu p4
    let p6 := fun hu => cl246 hu a0
    let p7 := fun hu => cl303 hu a0
    let p8 := of_not_ne (fun hu => cl46 hu p7 a2)
    let p9 := fun hu => cl305 p8 hu
    let p10 := of_not_ne (fun hu => cl150 p9 a3 hu)
    let p11 := fun hu => cl256 hu p10
    cl26 p5 p6 p11
  have cl516 : col 17 ≠ 0 → col 30 ≠ 2 → col 37 ≠ 1 → col 17 ≠ 1 → col 2 ≠ 1 → col 0 ≠ 1 → col 32 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl469 hu a0 a6
    let p1 := of_not_ne (fun hu => cl2 p0 a5 hu)
    let p2 := fun hu => cl178 p1 hu
    let p3 := fun hu => cl511 hu p2 a1
    let p4 := of_not_ne (fun hu => cl10 hu a4 p3)
    let p5 := fun hu => cl200 p4 hu
    let p6 := fun hu => cl443 hu
    let p7 := fun hu => cl203 p4 hu
    let p8 := fun hu => cl212 p4 hu
    let p9 := of_not_ne (fun hu => cl70 a0 a3 hu)
    let p10 := fun hu => cl301 hu p9
    let p11 := fun hu => cl515 hu p8 p10 a2
    let p12 := fun hu => cl512 hu p11 p9
    let p13 := of_not_ne (fun hu => cl106 p7 hu p12)
    let p14 := fun hu => cl327 hu p13
    let p15 := of_not_ne (fun hu => cl58 p6 p14 hu)
    let p16 := fun hu => cl325 p15 hu
    let p17 := of_not_ne (fun hu => cl90 p5 hu p16)
    let p18 := fun hu => cl369 p17 hu
    let p19 := fun hu => cl206 p4 hu
    let p20 := of_not_ne (fun hu => cl122 p19 hu a1)
    let p21 := fun hu => cl237 hu p20
    let p22 := fun hu => cl197 p4 hu
    let p23 := of_not_ne (fun hu => cl514 hu p21 p8 p7 p5 p22 p2 p9)
    let p24 := fun hu => cl229 p23 hu
    let p25 := of_not_ne (fun hu => cl102 hu p18 p24)
    let p26 := fun hu => cl353 hu p25
    let p27 := fun hu => cl445 hu
    let p28 := fun hu => cl363 hu p17
    let p29 := of_not_ne (fun hu => cl82 p27 p28 hu)
    let p30 := fun hu => cl352 hu p29
    let p31 := of_not_ne (fun hu => cl74 p26 hu p30)
    let p32 := fun hu => cl357 p31 hu
    let p33 := fun hu => cl505 hu p32 p2
    let p34 := of_not_ne (fun hu => cl22 p33 p21 hu)
    let p35 := fun hu => cl444 hu
    let p36 := fun hu => cl330 hu p31
    let p37 := of_not_ne (fun hu => cl62 p35 p36 hu)
    cl232 p34 p37
  have cl517 : col 32 ≠ 2 → col 40 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl502 hu
    let p1 := fun hu => cl510 hu a1
    let p2 := of_not_ne (fun hu => cl130 p1 hu a0)
    let p3 := fun hu => cl180 hu p2
    let p4 := fun hu => cl432 p2 hu
    let p5 := of_not_ne (fun hu => cl162 a1 p4 hu)
    let p6 := fun hu => cl421 hu p5
    let p7 := fun hu => cl429 p2 hu
    let p8 := fun hu => cl345 hu p2
    let p9 := fun hu => cl210 hu p2
    let p10 := of_not_ne (fun hu => cl516 hu p6 p7 p8 p9 p3 a0)
    let p11 := fun hu => cl215 hu p10
    let p12 := fun hu => cl441 hu
    let p13 := of_not_ne (fun hu => cl14 p11 p12 hu)
    let p14 := fun hu => cl172 hu p13
    let p15 := of_not_ne (fun hu => cl2 hu p3 p14)
    let p16 := fun hu => cl176 p15 hu
    let p17 := fun hu => cl376 hu p5
    let p18 := of_not_ne (fun hu => cl94 p16 hu p17)
    let p19 := fun hu => cl372 p18 hu
    let p20 := fun hu => cl173 p15 hu
    let p21 := fun hu => cl442 hu
    let p22 := of_not_ne (fun hu => cl30 p20 p21 hu)
    let p23 := fun hu => cl262 p22 hu
    cl118 p0 p19 p23
  have cl518 : col 2 ≠ 1 → col 10 ≠ 2 → col 5 = 1 → col 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl240 a2 hu
    let p1 := of_not_ne (fun hu => cl10 hu a0 a3)
    let p2 := fun hu => cl443 hu
    let p3 := fun hu => cl203 p1 hu
    let p4 := fun hu => cl458 hu a1 p3
    let p5 := of_not_ne (fun hu => cl58 p2 hu p4)
    let p6 := fun hu => cl324 p5 hu
    let p7 := fun hu => cl444 hu
    let p8 := fun hu => cl231 a2 hu
    let p9 := of_not_ne (fun hu => cl62 p7 p8 hu)
    let p10 := fun hu => cl331 p9 hu
    let p11 := of_not_ne (fun hu => cl460 p1 p6 p10 hu)
    let p12 := fun hu => cl193 p11 hu
    let p13 := of_not_ne (fun hu => cl158 hu p0 p12)
    let p14 := fun hu => cl356 hu p13
    let p15 := fun hu => cl445 hu
    let p16 := fun hu => cl200 p1 hu
    let p17 := of_not_ne (fun hu => cl90 p16 p6 hu)
    let p18 := fun hu => cl364 hu p17
    let p19 := of_not_ne (fun hu => cl82 p15 hu p18)
    let p20 := fun hu => cl351 hu p19
    cl74 p14 p20 p10
  have cl519 : col 10 ≠ 2 → col 5 = 1 → col 11 ≠ 0 → col 40 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl240 a1 hu
    let p1 := fun hu => cl25 a1 hu
    let p2 := fun hu => cl461 hu p1
    let p3 := fun hu => cl237 a1 hu
    let p4 := of_not_ne (fun hu => cl122 p2 p3 hu)
    let p5 := fun hu => cl208 hu p4
    let p6 := of_not_ne (fun hu => cl518 hu a0 a1 p5)
    let p7 := fun hu => cl11 hu p6
    let p8 := fun hu => cl503 hu p7 a3
    let p9 := of_not_ne (fun hu => cl517 hu a3)
    let p10 := fun hu => cl430 p9 hu
    let p11 := of_not_ne (fun hu => cl150 hu p8 p10)
    let p12 := fun hu => cl254 hu p11
    let p13 := fun hu => cl464 hu a2 a0
    let p14 := of_not_ne (fun hu => cl487 p6 p12 p2 p13 hu)
    let p15 := fun hu => cl193 p14 hu
    let p16 := of_not_ne (fun hu => cl158 hu p0 p15)
    let p17 := fun hu => cl356 hu p16
    let p18 := fun hu => cl444 hu
    let p19 := fun hu => cl231 a1 hu
    let p20 := of_not_ne (fun hu => cl62 p18 p19 hu)
    let p21 := fun hu => cl331 p20 hu
    let p22 := fun hu => cl201 p6 hu
    let p23 := fun hu => cl483 hu p21 p22
    let p24 := fun hu => cl190 p14 hu
    let p25 := of_not_ne (fun hu => cl102 p23 hu p24)
    let p26 := fun hu => cl354 hu p25
    cl74 p17 p26 p21
  have cl520 : col 10 = 2 → col 11 ≠ 0 → col 17 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl454 hu
    let p1 := fun hu => cl298 a0 hu
    let p2 := of_not_ne (fun hu => cl138 hu p0 p1)
    let p3 := fun hu => cl347 hu p2
    let p4 := fun hu => cl289 a0 hu
    let p5 := of_not_ne (fun hu => cl46 a1 hu p4)
    let p6 := fun hu => cl300 p5 hu
    cl70 p3 p6 a2
  have cl521 : col 11 ≠ 0 → col 40 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl453 hu
    let p1 := fun hu => cl446 hu
    let p2 := of_not_ne (fun hu => cl517 hu a1)
    let p3 := fun hu => cl433 p2 hu
    let p4 := of_not_ne (fun hu => cl162 a1 hu p3)
    let p5 := fun hu => cl387 hu p4
    let p6 := of_not_ne (fun hu => cl98 p1 p5 hu)
    let p7 := fun hu => cl379 p6 hu
    let p8 := of_not_ne (fun hu => cl134 hu p0 p7)
    let p9 := fun hu => cl251 hu p8
    let p10 := fun hu => cl495 hu p3
    let p11 := fun hu => cl346 hu p2
    let p12 := fun hu => cl520 hu a0 p11
    let p13 := fun hu => cl464 hu a0 p12
    let p14 := fun hu => cl519 p12 hu a0 a1
    let p15 := fun hu => cl420 hu p4
    let p16 := of_not_ne (fun hu => cl122 p10 p15 hu)
    let p17 := fun hu => cl238 hu p16
    let p18 := of_not_ne (fun hu => cl22 hu p14 p17)
    let p19 := fun hu => cl239 p18 hu
    let p20 := fun hu => cl502 hu
    let p21 := fun hu => cl233 p18 hu
    let p22 := fun hu => cl375 hu p4
    let p23 := of_not_ne (fun hu => cl94 p21 p22 hu)
    let p24 := fun hu => cl373 p23 hu
    let p25 := of_not_ne (fun hu => cl118 p20 hu p24)
    let p26 := fun hu => cl411 p25 hu
    let p27 := of_not_ne (fun hu => cl158 p19 p26 hu)
    let p28 := fun hu => cl193 hu p27
    let p29 := fun hu => cl487 hu p9 p10 p13 p28
    let p30 := fun hu => cl211 hu p2
    let p31 := of_not_ne (fun hu => cl10 hu p29 p30)
    let p32 := fun hu => cl203 p31 hu
    let p33 := fun hu => cl358 hu p27
    cl465 p32 p12 p29 p33 p28
  have cl522 : col 40 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl502 hu
    let p1 := of_not_ne (fun hu => cl521 hu a0)
    let p2 := fun hu => cl305 p1 hu
    let p3 := of_not_ne (fun hu => cl517 hu a0)
    let p4 := fun hu => cl430 p3 hu
    let p5 := of_not_ne (fun hu => cl150 p2 hu p4)
    let p6 := of_not_ne (fun hu => cl503 p5 hu a0)
    let p7 := fun hu => cl11 p6 hu
    let p8 := fun hu => cl203 p6 hu
    let p9 := fun hu => cl302 p1 hu
    let p10 := fun hu => cl453 hu
    let p11 := fun hu => cl446 hu
    let p12 := fun hu => cl384 hu p5
    let p13 := of_not_ne (fun hu => cl98 p11 p12 hu)
    let p14 := fun hu => cl379 p13 hu
    let p15 := of_not_ne (fun hu => cl134 hu p10 p14)
    let p16 := fun hu => cl251 hu p15
    let p17 := fun hu => cl255 hu p5
    let p18 := of_not_ne (fun hu => cl26 p16 p17 hu)
    let p19 := fun hu => cl247 p18 hu
    let p20 := of_not_ne (fun hu => cl110 p9 hu p19)
    let p21 := fun hu => cl390 hu p20
    let p22 := of_not_ne (fun hu => cl106 p8 p21 hu)
    let p23 := fun hu => cl295 hu p22
    let p24 := fun hu => cl211 hu p3
    let p25 := fun hu => cl518 p7 p23 hu p24
    let p26 := fun hu => cl433 p3 hu
    let p27 := fun hu => cl495 hu p26
    let p28 := of_not_ne (fun hu => cl162 a0 hu p26)
    let p29 := fun hu => cl420 hu p28
    let p30 := of_not_ne (fun hu => cl122 p27 p29 hu)
    let p31 := fun hu => cl238 hu p30
    let p32 := of_not_ne (fun hu => cl22 hu p25 p31)
    let p33 := fun hu => cl239 p32 hu
    let p34 := fun hu => cl244 p18 hu
    let p35 := of_not_ne (fun hu => cl465 p8 p23 p7 p34 hu)
    let p36 := fun hu => cl193 p35 hu
    let p37 := of_not_ne (fun hu => cl158 p33 hu p36)
    let p38 := fun hu => cl411 hu p37
    let p39 := fun hu => cl233 p32 hu
    let p40 := fun hu => cl375 hu p28
    let p41 := of_not_ne (fun hu => cl94 p39 p40 hu)
    let p42 := fun hu => cl373 p41 hu
    cl118 p0 p38 p42
  have cl525 : col 23 = 0 → False := fun a0 =>
    let p0 := fun hu => cl374 a0 hu
    cl522 p0
  have cl526 : col 30 = 0 → False := fun a0 =>
    let p0 := fun hu => cl419 a0 hu
    cl522 p0
  have cl527 : col 32 = 0 → False := fun a0 =>
    let p0 := fun hu => cl431 a0 hu
    cl510 a0 p0
  have cl528 : col 29 = 2 → col 0 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl442 hu
    let p1 := fun hu => cl262 hu a0
    let p2 := of_not_ne (fun hu => cl30 hu p0 p1)
    let p3 := fun hu => cl173 hu p2
    let p4 := fun hu => cl525 hu
    let p5 := fun hu => cl373 hu a0
    let p6 := of_not_ne (fun hu => cl94 p4 hu p5)
    let p7 := fun hu => cl177 hu p6
    cl2 p3 p7 a1
  have cl529 : col 32 = 2 → col 37 ≠ 0 → col 10 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl525 hu
    let p1 := fun hu => cl502 hu
    let p2 := fun hu => cl181 hu a0
    let p3 := fun hu => cl528 hu p2
    let p4 := of_not_ne (fun hu => cl118 p1 hu p3)
    let p5 := fun hu => cl372 hu p4
    let p6 := of_not_ne (fun hu => cl94 p0 p5 hu)
    let p7 := fun hu => cl235 hu p6
    let p8 := of_not_ne (fun hu => cl22 hu a3 p7)
    let p9 := fun hu => cl411 p4 hu
    let p10 := fun hu => cl430 a0 hu
    let p11 := of_not_ne (fun hu => cl150 a1 hu p10)
    let p12 := fun hu => cl211 hu a0
    let p13 := of_not_ne (fun hu => cl493 p11 p12 a2 hu)
    let p14 := fun hu => cl193 p13 hu
    let p15 := of_not_ne (fun hu => cl158 hu p9 p14)
    cl239 p8 p15
  have cl530 : col 11 = 0 → col 10 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl527 hu
    let p1 := fun hu => cl305 a0 hu
    let p2 := fun hu => cl529 hu p1 a1 a2
    let p3 := of_not_ne (fun hu => cl130 p0 hu p2)
    let p4 := fun hu => cl210 hu p3
    let p5 := fun hu => cl299 a0 hu
    let p6 := fun hu => cl429 p3 hu
    let p7 := fun hu => cl345 hu p3
    let p8 := fun hu => cl180 hu p3
    let p9 := of_not_ne (fun hu => cl516 p5 hu p6 p7 p4 p8 p2)
    let p10 := fun hu => cl208 hu p9
    let p11 := of_not_ne (fun hu => cl10 hu p4 p10)
    let p12 := fun hu => cl203 p11 hu
    let p13 := fun hu => cl287 hu a0
    let p14 := of_not_ne (fun hu => cl42 p13 hu a1)
    let p15 := fun hu => cl294 p14 hu
    let p16 := of_not_ne (fun hu => cl106 p12 p15 hu)
    let p17 := fun hu => cl302 a0 hu
    let p18 := fun hu => cl212 p11 hu
    let p19 := fun hu => cl48 a0 hu
    let p20 := fun hu => cl515 hu p18 p19 p6
    let p21 := of_not_ne (fun hu => cl110 p17 p20 hu)
    cl391 p16 p21
  have cl531 : col 39 = 2 → col 22 ≠ 1 → col 2 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl358 hu a0
    let p1 := fun hu => cl193 hu a0
    cl460 a2 a1 p0 p1
  have cl532 : col 17 = 2 → col 26 = 2 → col 38 ≠ 0 → col 37 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl512 a1 hu a0)
    let p1 := fun hu => cl301 hu a0
    cl515 p0 a2 p1 a3
  have cl533 : col 32 = 1 → col 10 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl502 hu
    let p1 := fun hu => cl345 hu a0
    let p2 := fun hu => cl210 hu a0
    let p3 := fun hu => cl530 hu a1 a2
    let p4 := fun hu => cl429 a0 hu
    let p5 := fun hu => cl478 hu p3 a1 p4
    let p6 := of_not_ne (fun hu => cl10 hu p2 p5)
    let p7 := fun hu => cl203 p6 hu
    let p8 := fun hu => cl443 hu
    let p9 := fun hu => cl458 hu a1 p7
    let p10 := of_not_ne (fun hu => cl58 p8 hu p9)
    let p11 := fun hu => cl327 p10 hu
    let p12 := of_not_ne (fun hu => cl106 p7 p11 hu)
    let p13 := fun hu => cl212 p6 hu
    let p14 := fun hu => cl532 hu p12 p13 p4
    let p15 := of_not_ne (fun hu => cl70 hu p1 p14)
    let p16 := fun hu => cl215 hu p15
    let p17 := fun hu => cl441 hu
    let p18 := of_not_ne (fun hu => cl14 p16 p17 hu)
    let p19 := fun hu => cl172 hu p18
    let p20 := fun hu => cl528 hu p19
    let p21 := of_not_ne (fun hu => cl118 p0 hu p20)
    let p22 := fun hu => cl411 p21 hu
    let p23 := fun hu => cl324 p10 hu
    let p24 := fun hu => cl531 hu p23 p6
    let p25 := of_not_ne (fun hu => cl158 hu p22 p24)
    let p26 := fun hu => cl239 hu p25
    let p27 := fun hu => cl525 hu
    let p28 := fun hu => cl372 hu p21
    let p29 := of_not_ne (fun hu => cl94 p27 p28 hu)
    let p30 := fun hu => cl235 hu p29
    cl22 p26 a2 p30
  have cl534 : col 10 ≠ 2 → col 5 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl527 hu
    let p1 := fun hu => cl533 hu a0 a1
    let p2 := of_not_ne (fun hu => cl130 p0 p1 hu)
    let p3 := of_not_ne (fun hu => cl529 p2 hu a0 a1)
    let p4 := fun hu => cl254 hu p3
    let p5 := fun hu => cl526 hu
    let p6 := fun hu => cl530 hu a0 a1
    let p7 := fun hu => cl464 hu p6 a0
    let p8 := fun hu => cl525 hu
    let p9 := fun hu => cl502 hu
    let p10 := fun hu => cl181 hu p2
    let p11 := fun hu => cl528 hu p10
    let p12 := of_not_ne (fun hu => cl118 p9 hu p11)
    let p13 := fun hu => cl372 hu p12
    let p14 := of_not_ne (fun hu => cl94 p8 p13 hu)
    let p15 := fun hu => cl235 hu p14
    let p16 := of_not_ne (fun hu => cl22 hu a1 p15)
    let p17 := fun hu => cl239 p16 hu
    let p18 := fun hu => cl411 p12 hu
    let p19 := of_not_ne (fun hu => cl158 p17 p18 hu)
    let p20 := fun hu => cl193 hu p19
    let p21 := fun hu => cl487 hu p4 p5 p7 p20
    let p22 := fun hu => cl211 hu p2
    let p23 := of_not_ne (fun hu => cl10 hu p21 p22)
    let p24 := fun hu => cl203 p23 hu
    let p25 := fun hu => cl358 hu p19
    cl465 p24 a0 p21 p25 p20
  have cl535 : col 32 = 2 → col 27 ≠ 1 → col 10 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl346 hu a0
    let p1 := of_not_ne (fun hu => cl520 a2 hu p0)
    let p2 := fun hu => cl305 p1 hu
    let p3 := fun hu => cl430 a0 hu
    let p4 := of_not_ne (fun hu => cl150 p2 hu p3)
    let p5 := fun hu => cl255 hu p4
    let p6 := fun hu => cl302 p1 hu
    let p7 := of_not_ne (fun hu => cl110 p6 a1 hu)
    let p8 := fun hu => cl247 hu p7
    let p9 := of_not_ne (fun hu => cl26 hu p5 p8)
    let p10 := fun hu => cl251 p9 hu
    let p11 := fun hu => cl453 hu
    let p12 := fun hu => cl446 hu
    let p13 := fun hu => cl384 hu p4
    let p14 := of_not_ne (fun hu => cl98 p12 p13 hu)
    let p15 := fun hu => cl379 p14 hu
    cl134 p10 p11 p15
  have cl536 : col 2 = 0 → col 5 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl200 a0 hu
    let p1 := fun hu => cl443 hu
    let p2 := fun hu => cl203 a0 hu
    let p3 := of_not_ne (fun hu => cl534 hu a1)
    let p4 := fun hu => cl295 p3 hu
    let p5 := of_not_ne (fun hu => cl106 p2 hu p4)
    let p6 := fun hu => cl327 hu p5
    let p7 := of_not_ne (fun hu => cl58 p1 p6 hu)
    let p8 := fun hu => cl325 p7 hu
    let p9 := of_not_ne (fun hu => cl90 p0 hu p8)
    let p10 := fun hu => cl369 p9 hu
    let p11 := fun hu => cl454 hu
    let p12 := fun hu => cl298 p3 hu
    let p13 := of_not_ne (fun hu => cl138 hu p11 p12)
    let p14 := fun hu => cl347 hu p13
    let p15 := fun hu => cl390 p5 hu
    let p16 := fun hu => cl535 hu p15 p3
    let p17 := fun hu => cl469 hu p14 p16
    let p18 := fun hu => cl209 a0 hu
    let p19 := of_not_ne (fun hu => cl130 p18 hu p16)
    let p20 := fun hu => cl180 hu p19
    let p21 := of_not_ne (fun hu => cl2 p17 p20 hu)
    let p22 := fun hu => cl178 p21 hu
    let p23 := of_not_ne (fun hu => cl513 p8 hu a1 p0 p22)
    let p24 := fun hu => cl229 p23 hu
    let p25 := of_not_ne (fun hu => cl102 hu p10 p24)
    let p26 := fun hu => cl353 hu p25
    let p27 := fun hu => cl429 p19 hu
    let p28 := fun hu => cl345 hu p19
    let p29 := fun hu => cl11 a0 hu
    let p30 := of_not_ne (fun hu => cl516 p14 hu p27 p28 p29 p20 p16)
    let p31 := fun hu => cl238 hu p30
    let p32 := of_not_ne (fun hu => cl22 hu a1 p31)
    let p33 := of_not_ne (fun hu => cl505 p32 hu p22)
    let p34 := fun hu => cl357 hu p33
    let p35 := fun hu => cl445 hu
    let p36 := fun hu => cl363 hu p9
    let p37 := of_not_ne (fun hu => cl82 p35 p36 hu)
    let p38 := fun hu => cl352 hu p37
    cl74 p26 p34 p38
  have cl537 : col 32 = 1 → col 5 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl536 hu a1
    let p1 := fun hu => cl210 hu a0
    let p2 := of_not_ne (fun hu => cl10 p0 p1 hu)
    let p3 := fun hu => cl208 p2 hu
    let p4 := fun hu => cl429 a0 hu
    let p5 := fun hu => cl345 hu a0
    let p6 := fun hu => cl180 hu a0
    let p7 := fun hu => cl133 a0 hu
    let p8 := of_not_ne (fun hu => cl516 hu p3 p4 p5 p1 p6 p7)
    let p9 := fun hu => cl454 hu
    let p10 := of_not_ne (fun hu => cl533 a0 hu a1)
    let p11 := fun hu => cl298 p10 hu
    let p12 := of_not_ne (fun hu => cl138 hu p9 p11)
    cl347 p8 p12
  have cl538 : col 5 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl536 hu a0
    let p1 := fun hu => cl527 hu
    let p2 := fun hu => cl537 hu a0
    let p3 := of_not_ne (fun hu => cl130 p1 p2 hu)
    let p4 := fun hu => cl211 hu p3
    let p5 := of_not_ne (fun hu => cl10 p0 hu p4)
    let p6 := fun hu => cl453 hu
    let p7 := fun hu => cl446 hu
    let p8 := of_not_ne (fun hu => cl534 hu a0)
    let p9 := fun hu => cl346 hu p3
    let p10 := of_not_ne (fun hu => cl520 p8 hu p9)
    let p11 := fun hu => cl305 p10 hu
    let p12 := fun hu => cl430 p3 hu
    let p13 := of_not_ne (fun hu => cl150 p11 hu p12)
    let p14 := fun hu => cl384 hu p13
    let p15 := of_not_ne (fun hu => cl98 p7 p14 hu)
    let p16 := fun hu => cl379 p15 hu
    let p17 := of_not_ne (fun hu => cl134 hu p6 p16)
    let p18 := fun hu => cl251 hu p17
    let p19 := fun hu => cl526 hu
    let p20 := of_not_ne (fun hu => cl535 p3 hu p8)
    let p21 := fun hu => cl113 p20 hu
    let p22 := fun hu => cl525 hu
    let p23 := fun hu => cl502 hu
    let p24 := fun hu => cl181 hu p3
    let p25 := fun hu => cl528 hu p24
    let p26 := of_not_ne (fun hu => cl118 p23 hu p25)
    let p27 := fun hu => cl372 hu p26
    let p28 := of_not_ne (fun hu => cl94 p22 p27 hu)
    let p29 := fun hu => cl235 hu p28
    let p30 := of_not_ne (fun hu => cl22 hu a0 p29)
    let p31 := fun hu => cl239 p30 hu
    let p32 := fun hu => cl411 p26 hu
    let p33 := of_not_ne (fun hu => cl158 p31 p32 hu)
    let p34 := fun hu => cl193 hu p33
    cl487 p5 p18 p19 p21 p34
  have cl541 : col 15 = 1 → False := fun a0 =>
    let p0 := fun hu => cl231 hu a0
    cl538 p0
  have cl542 : col 23 = 1 → False := fun a0 =>
    let p0 := fun hu => cl234 hu a0
    cl538 p0
  have cl543 : col 30 = 1 → False := fun a0 =>
    let p0 := fun hu => cl237 hu a0
    cl538 p0
  have cl544 : col 39 = 1 → False := fun a0 =>
    let p0 := fun hu => cl240 hu a0
    cl538 p0
  have cl545 : col 15 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl444 hu
    let p1 := fun hu => cl541 hu
    cl62 p0 p1 a0
  have cl546 : col 23 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl525 hu
    let p1 := fun hu => cl542 hu
    cl94 p0 p1 a0
  have cl547 : col 30 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl526 hu
    let p1 := fun hu => cl543 hu
    cl122 p0 p1 a0
  have cl548 : col 18 = 2 → False := fun a0 =>
    let p0 := fun hu => cl331 hu a0
    cl545 p0
  have cl550 : col 0 = 2 → False := fun a0 =>
    let p0 := fun hu => cl178 a0 hu
    cl546 p0
  have cl552 : col 2 = 2 → False := fun a0 =>
    let p0 := fun hu => cl208 a0 hu
    cl547 p0
  have cl557 : col 2 = 1 → col 37 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl544 hu
    let p1 := fun hu => cl453 hu
    let p2 := fun hu => cl446 hu
    let p3 := fun hu => cl384 hu a1
    let p4 := of_not_ne (fun hu => cl98 p2 p3 hu)
    let p5 := fun hu => cl379 p4 hu
    let p6 := of_not_ne (fun hu => cl134 hu p1 p5)
    let p7 := fun hu => cl251 hu p6
    let p8 := fun hu => cl526 hu
    let p9 := fun hu => cl255 hu a1
    let p10 := of_not_ne (fun hu => cl26 p7 p9 hu)
    let p11 := fun hu => cl247 p10 hu
    let p12 := of_not_ne (fun hu => cl487 a0 p7 p8 p11 hu)
    let p13 := fun hu => cl193 p12 hu
    let p14 := of_not_ne (fun hu => cl158 hu p0 p13)
    let p15 := fun hu => cl356 hu p14
    let p16 := fun hu => cl548 hu
    let p17 := fun hu => cl201 a0 hu
    let p18 := fun hu => cl483 hu p16 p17
    let p19 := fun hu => cl190 p12 hu
    let p20 := of_not_ne (fun hu => cl102 p18 hu p19)
    let p21 := fun hu => cl354 hu p20
    cl74 p15 p21 p16
  have cl558 : col 2 ≠ 1 → col 32 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl211 hu a1
    let p1 := of_not_ne (fun hu => cl10 hu a0 p0)
    let p2 := fun hu => cl203 p1 hu
    let p3 := of_not_ne (fun hu => cl538 hu)
    let p4 := of_not_ne (fun hu => cl518 a0 hu p3 p0)
    let p5 := of_not_ne (fun hu => cl535 a1 hu p4)
    let p6 := fun hu => cl390 hu p5
    let p7 := fun hu => cl295 p4 hu
    cl106 p2 p6 p7
  have cl559 : col 32 = 2 → False := fun a0 =>
    let p0 := fun hu => cl544 hu
    let p1 := of_not_ne (fun hu => cl558 hu a0)
    let p2 := fun hu => cl557 p1 hu
    let p3 := fun hu => cl430 a0 hu
    let p4 := of_not_ne (fun hu => cl150 hu p2 p3)
    let p5 := fun hu => cl254 hu p4
    let p6 := fun hu => cl433 a0 hu
    let p7 := fun hu => cl495 hu p6
    let p8 := fun hu => cl305 hu p4
    let p9 := fun hu => cl346 hu a0
    let p10 := fun hu => cl520 hu p8 p9
    let p11 := fun hu => cl464 hu p8 p10
    let p12 := of_not_ne (fun hu => cl487 p1 p5 p7 p11 hu)
    let p13 := fun hu => cl193 p12 hu
    let p14 := of_not_ne (fun hu => cl158 hu p0 p13)
    let p15 := fun hu => cl356 hu p14
    let p16 := fun hu => cl548 hu
    let p17 := fun hu => cl201 p1 hu
    let p18 := fun hu => cl483 hu p16 p17
    let p19 := fun hu => cl190 p12 hu
    let p20 := of_not_ne (fun hu => cl102 p18 hu p19)
    let p21 := fun hu => cl354 hu p20
    cl74 p15 p21 p16
  have cl560 : col 32 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl527 hu
    let p1 := fun hu => cl559 hu
    cl130 p0 a0 p1
  have cl561 : col 0 = 1 → False := fun a0 =>
    let p0 := fun hu => cl180 a0 hu
    cl560 p0
  have cl562 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl210 a0 hu
    cl560 p0
  have cl563 : col 17 = 1 → False := fun a0 =>
    let p0 := fun hu => cl345 a0 hu
    cl560 p0
  have cl566 : col 0 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl561 hu
    let p1 := fun hu => cl550 hu
    cl2 a0 p0 p1
  have cl568 : col 10 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl562 hu
    let p1 := of_not_ne (fun hu => cl534 a0 hu)
    let p2 := fun hu => cl552 hu
    cl518 p0 a0 p1 p2
  have cl569 : col 3 = 0 → False := fun a0 =>
    let p0 := fun hu => cl170 hu a0
    cl566 p0
  have cl571 : col 17 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl569 hu
    let p1 := fun hu => cl441 hu
    let p2 := of_not_ne (fun hu => cl14 p0 p1 hu)
    let p3 := fun hu => cl563 hu
    let p4 := of_not_ne (fun hu => cl70 a0 p3 hu)
    cl217 p2 p4
  have cl582 : col 34 = 2 → False := fun a0 =>
    let p0 := fun hu => cl298 hu a0
    cl568 p0
  have cl587 : col 34 = 0 → False := fun a0 =>
    let p0 := fun hu => cl347 hu a0
    cl571 p0
  have cl592 : False := 
    let p0 := fun hu => cl587 hu
    let p1 := fun hu => cl454 hu
    let p2 := fun hu => cl582 hu
    cl138 p0 p1 p2
  exact cl592
