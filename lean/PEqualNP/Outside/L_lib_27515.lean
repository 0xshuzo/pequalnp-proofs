import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27515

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

end PEqualNP.Outside.L_lib_27515

open PEqualNP.Outside.L_lib_27515 in
theorem PEqualNP.Outside.L_lib_27515 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 14), (0, 30), (0, 42), (1, 8), (1, 13), (1, 23), (1, 37), (2, 16), (2, 26), (2, 40), (3, 36), (3, 40), (4, 22), (4, 28), (4, 33), (4, 34), (5, 17), (5, 27), (5, 32), (5, 35), (6, 17), (6, 24), (6, 42), (7, 9), (7, 12), (7, 16), (7, 26), (8, 12), (8, 19), (8, 26), (9, 18), (9, 19), (9, 30), (10, 14), (10, 23), (10, 37), (10, 42), (11, 16), (11, 34), (11, 36), (12, 18), (12, 38), (13, 26), (13, 40), (14, 18), (14, 38), (15, 28), (15, 33), (15, 36), (16, 22), (16, 30), (17, 20), (17, 29), (18, 23), (19, 23), (19, 38), (20, 27), (20, 42), (21, 27), (21, 39), (21, 42), (22, 28), (22, 36), (24, 29), (24, 39), (24, 41), (25, 29), (25, 39), (25, 42), (27, 31), (29, 35), (30, 38), (31, 32), (31, 39), (31, 41), (32, 42), (33, 34), (34, 36), (35, 42), (37, 40), (40, 41)] →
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
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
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
  let col : ℕ → Fin 3 := fun n => perm (col0 34) (col0 36) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 14), (0, 30), (0, 42), (1, 8), (1, 13), (1, 23), (1, 37), (2, 16), (2, 26), (2, 40), (3, 36), (3, 40), (4, 22), (4, 28), (4, 33), (4, 34), (5, 17), (5, 27), (5, 32), (5, 35), (6, 17), (6, 24), (6, 42), (7, 9), (7, 12), (7, 16), (7, 26), (8, 12), (8, 19), (8, 26), (9, 18), (9, 19), (9, 30), (10, 14), (10, 23), (10, 37), (10, 42), (11, 16), (11, 34), (11, 36), (12, 18), (12, 38), (13, 26), (13, 40), (14, 18), (14, 38), (15, 28), (15, 33), (15, 36), (16, 22), (16, 30), (17, 20), (17, 29), (18, 23), (19, 23), (19, 38), (20, 27), (20, 42), (21, 27), (21, 39), (21, 42), (22, 28), (22, 36), (24, 29), (24, 39), (24, 41), (25, 29), (25, 39), (25, 42), (27, 31), (29, 35), (30, 38), (31, 32), (31, 39), (31, 41), (32, 42), (33, 34), (34, 36), (35, 42), (37, 40), (40, 41)], col e.1 ≠ col e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 34) (col0 36) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : col 34 = 0 := perm_left (col0 34) (col0 36)
  have cv0 : col 36 = 1 := perm_right (col0 34) (col0 36) h_uv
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
  have ⟨_, h⟩ := peel h
  have ⟨e79, h⟩ := peel h
  have ⟨e80, h⟩ := peel h
  have e81 := (peel h).1
  have cl0 : col 34 ≠ 0 → False := fun h => h cu0
  have cl1 : col 36 ≠ 1 → False := fun h => h cv0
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
  have cl70 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := fun h0 h1 h2 => fc (col 17) h0 h1 h2
  have cl74 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := fun h0 h1 h2 => fc (col 18) h0 h1 h2
  have cl78 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := fun h0 h1 h2 => fc (col 19) h0 h1 h2
  have cl79 : col 19 = 0 → col 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have cl81 : col 19 = 1 → col 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have cl82 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := fun h0 h1 h2 => fc (col 20) h0 h1 h2
  have cl86 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := fun h0 h1 h2 => fc (col 21) h0 h1 h2
  have cl90 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := fun h0 h1 h2 => fc (col 22) h0 h1 h2
  have cl94 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := fun h0 h1 h2 => fc (col 23) h0 h1 h2
  have cl95 : col 23 = 0 → col 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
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
  have cl142 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := fun h0 h1 h2 => fc (col 35) h0 h1 h2
  have cl150 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := fun h0 h1 h2 => fc (col 37) h0 h1 h2
  have cl154 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := fun h0 h1 h2 => fc (col 38) h0 h1 h2
  have cl158 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := fun h0 h1 h2 => fc (col 39) h0 h1 h2
  have cl162 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := fun h0 h1 h2 => fc (col 40) h0 h1 h2
  have cl164 : col 40 = 0 → col 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have cl166 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := fun h0 h1 h2 => fc (col 41) h0 h1 h2
  have cl170 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := fun h0 h1 h2 => fc (col 42) h0 h1 h2
  have cl174 : col 0 = 0 → col 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl176 : col 0 = 2 → col 3 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have cl177 : col 0 = 0 → col 14 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl178 : col 0 = 1 → col 14 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl179 : col 0 = 2 → col 14 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have cl180 : col 0 = 0 → col 30 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl182 : col 0 = 2 → col 30 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have cl183 : col 0 = 0 → col 42 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl184 : col 0 = 1 → col 42 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl185 : col 0 = 2 → col 42 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have cl186 : col 1 = 0 → col 8 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl187 : col 1 = 1 → col 8 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl188 : col 1 = 2 → col 8 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have cl189 : col 1 = 0 → col 13 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl190 : col 1 = 1 → col 13 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl191 : col 1 = 2 → col 13 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have cl192 : col 1 = 0 → col 23 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl193 : col 1 = 1 → col 23 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl194 : col 1 = 2 → col 23 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have cl195 : col 1 = 0 → col 37 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl196 : col 1 = 1 → col 37 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl197 : col 1 = 2 → col 37 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have cl199 : col 2 = 1 → col 16 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have cl201 : col 2 = 0 → col 26 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl203 : col 2 = 2 → col 26 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have cl204 : col 2 = 0 → col 40 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl206 : col 2 = 2 → col 40 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have cl208 : col 3 = 1 → col 36 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have cl210 : col 3 = 0 → col 40 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl212 : col 3 = 2 → col 40 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have cl215 : col 4 = 2 → col 22 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have cl217 : col 4 = 1 → col 28 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have cl220 : col 4 = 1 → col 33 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have cl222 : col 4 = 0 → col 34 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have cl225 : col 5 = 0 → col 17 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl226 : col 5 = 1 → col 17 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl227 : col 5 = 2 → col 17 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have cl228 : col 5 = 0 → col 27 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl229 : col 5 = 1 → col 27 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl230 : col 5 = 2 → col 27 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have cl231 : col 5 = 0 → col 32 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl232 : col 5 = 1 → col 32 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl233 : col 5 = 2 → col 32 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have cl234 : col 5 = 0 → col 35 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl235 : col 5 = 1 → col 35 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl236 : col 5 = 2 → col 35 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have cl237 : col 6 = 0 → col 17 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl238 : col 6 = 1 → col 17 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl239 : col 6 = 2 → col 17 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have cl240 : col 6 = 0 → col 24 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl241 : col 6 = 1 → col 24 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl242 : col 6 = 2 → col 24 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have cl243 : col 6 = 0 → col 42 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl244 : col 6 = 1 → col 42 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl245 : col 6 = 2 → col 42 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have cl246 : col 7 = 0 → col 9 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl248 : col 7 = 2 → col 9 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have cl249 : col 7 = 0 → col 12 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl250 : col 7 = 1 → col 12 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl251 : col 7 = 2 → col 12 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have cl253 : col 7 = 1 → col 16 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have cl255 : col 7 = 0 → col 26 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl257 : col 7 = 2 → col 26 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have cl258 : col 8 = 0 → col 12 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl259 : col 8 = 1 → col 12 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl260 : col 8 = 2 → col 12 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have cl261 : col 8 = 0 → col 19 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl262 : col 8 = 1 → col 19 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl263 : col 8 = 2 → col 19 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have cl264 : col 8 = 0 → col 26 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl265 : col 8 = 1 → col 26 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl266 : col 8 = 2 → col 26 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have cl267 : col 9 = 0 → col 18 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl268 : col 9 = 1 → col 18 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl269 : col 9 = 2 → col 18 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have cl270 : col 9 = 0 → col 19 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl271 : col 9 = 1 → col 19 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl272 : col 9 = 2 → col 19 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have cl273 : col 9 = 0 → col 30 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl275 : col 9 = 2 → col 30 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have cl276 : col 10 = 0 → col 14 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl277 : col 10 = 1 → col 14 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl278 : col 10 = 2 → col 14 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have cl279 : col 10 = 0 → col 23 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl280 : col 10 = 1 → col 23 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl281 : col 10 = 2 → col 23 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have cl282 : col 10 = 0 → col 37 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl283 : col 10 = 1 → col 37 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl284 : col 10 = 2 → col 37 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have cl285 : col 10 = 0 → col 42 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl286 : col 10 = 1 → col 42 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl287 : col 10 = 2 → col 42 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have cl290 : col 11 = 2 → col 16 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have cl291 : col 11 = 0 → col 34 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have cl295 : col 11 = 1 → col 36 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have cl297 : col 12 = 0 → col 18 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl298 : col 12 = 1 → col 18 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl299 : col 12 = 2 → col 18 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have cl300 : col 12 = 0 → col 38 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl301 : col 12 = 1 → col 38 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl302 : col 12 = 2 → col 38 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have cl303 : col 13 = 0 → col 26 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl304 : col 13 = 1 → col 26 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl305 : col 13 = 2 → col 26 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have cl306 : col 13 = 0 → col 40 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl307 : col 13 = 1 → col 40 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl308 : col 13 = 2 → col 40 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have cl309 : col 14 = 0 → col 18 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl310 : col 14 = 1 → col 18 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl311 : col 14 = 2 → col 18 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have cl312 : col 14 = 0 → col 38 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl313 : col 14 = 1 → col 38 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl314 : col 14 = 2 → col 38 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have cl315 : col 15 = 0 → col 28 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have cl320 : col 15 = 2 → col 33 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have cl322 : col 15 = 1 → col 36 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have cl324 : col 16 = 0 → col 22 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have cl328 : col 16 = 1 → col 30 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have cl330 : col 17 = 0 → col 20 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl331 : col 17 = 1 → col 20 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl332 : col 17 = 2 → col 20 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have cl333 : col 17 = 0 → col 29 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl334 : col 17 = 1 → col 29 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl335 : col 17 = 2 → col 29 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have cl336 : col 18 = 0 → col 23 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl337 : col 18 = 1 → col 23 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl338 : col 18 = 2 → col 23 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have cl339 : col 19 = 0 → col 23 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl340 : col 19 = 1 → col 23 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl341 : col 19 = 2 → col 23 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have cl342 : col 19 = 0 → col 38 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl343 : col 19 = 1 → col 38 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl344 : col 19 = 2 → col 38 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have cl345 : col 20 = 0 → col 27 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl346 : col 20 = 1 → col 27 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl347 : col 20 = 2 → col 27 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have cl348 : col 20 = 0 → col 42 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl349 : col 20 = 1 → col 42 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl350 : col 20 = 2 → col 42 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have cl351 : col 21 = 0 → col 27 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl352 : col 21 = 1 → col 27 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl353 : col 21 = 2 → col 27 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have cl354 : col 21 = 0 → col 39 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl355 : col 21 = 1 → col 39 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl356 : col 21 = 2 → col 39 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have cl357 : col 21 = 0 → col 42 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl358 : col 21 = 1 → col 42 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl359 : col 21 = 2 → col 42 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have cl362 : col 22 = 2 → col 28 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have cl364 : col 22 = 1 → col 36 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have cl366 : col 24 = 0 → col 29 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl367 : col 24 = 1 → col 29 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl368 : col 24 = 2 → col 29 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have cl369 : col 24 = 0 → col 39 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl370 : col 24 = 1 → col 39 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl371 : col 24 = 2 → col 39 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have cl372 : col 24 = 0 → col 41 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl373 : col 24 = 1 → col 41 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl374 : col 24 = 2 → col 41 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have cl375 : col 25 = 0 → col 29 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl376 : col 25 = 1 → col 29 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl377 : col 25 = 2 → col 29 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have cl378 : col 25 = 0 → col 39 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl379 : col 25 = 1 → col 39 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl380 : col 25 = 2 → col 39 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have cl381 : col 25 = 0 → col 42 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl382 : col 25 = 1 → col 42 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl383 : col 25 = 2 → col 42 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have cl384 : col 27 = 0 → col 31 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl385 : col 27 = 1 → col 31 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl386 : col 27 = 2 → col 31 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have cl387 : col 29 = 0 → col 35 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl388 : col 29 = 1 → col 35 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl389 : col 29 = 2 → col 35 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have cl390 : col 30 = 0 → col 38 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl392 : col 30 = 2 → col 38 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have cl393 : col 31 = 0 → col 32 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl394 : col 31 = 1 → col 32 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl395 : col 31 = 2 → col 32 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have cl396 : col 31 = 0 → col 39 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl397 : col 31 = 1 → col 39 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl398 : col 31 = 2 → col 39 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have cl399 : col 31 = 0 → col 41 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl400 : col 31 = 1 → col 41 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl401 : col 31 = 2 → col 41 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have cl402 : col 32 = 0 → col 42 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl403 : col 32 = 1 → col 42 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl404 : col 32 = 2 → col 42 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have cl405 : col 33 = 0 → col 34 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have cl411 : col 35 = 0 → col 42 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl412 : col 35 = 1 → col 42 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl413 : col 35 = 2 → col 42 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have cl414 : col 37 = 0 → col 40 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl415 : col 37 = 1 → col 40 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl416 : col 37 = 2 → col 40 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have cl417 : col 40 = 0 → col 41 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl418 : col 40 = 1 → col 41 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl419 : col 40 = 2 → col 41 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have cl424 : col 3 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl208 a0 p0
  have cl425 : col 4 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl222 a0 p0
  have cl426 : col 11 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl291 a0 p0
  have cl427 : col 11 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl295 a0 p0
  have cl428 : col 11 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl426 hu
    let p1 := fun hu => cl427 hu
    cl46 p0 p1 a0
  have cl429 : col 16 = 2 → False := fun a0 =>
    let p0 := fun hu => cl290 hu a0
    cl428 p0
  have cl430 : col 15 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl322 a0 p0
  have cl431 : col 22 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl1 hu)
    cl364 a0 p0
  have cl432 : col 33 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl0 hu)
    cl405 a0 p0
  have cl434 : col 9 = 2 → col 18 ≠ 0 → col 7 ≠ 1 → col 12 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl248 hu a0
    let p1 := of_not_ne (fun hu => cl30 hu a2 p0)
    let p2 := fun hu => cl249 p1 hu
    let p3 := fun hu => cl269 a0 hu
    let p4 := of_not_ne (fun hu => cl74 a1 hu p3)
    let p5 := fun hu => cl298 hu p4
    cl50 p2 p5 a3
  have cl435 : col 16 = 1 → col 38 = 2 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl328 a0 hu
    let p1 := fun hu => cl392 hu a1
    let p2 := of_not_ne (fun hu => cl122 hu p0 p1)
    let p3 := fun hu => cl273 hu p2
    let p4 := fun hu => cl180 hu p2
    let p5 := fun hu => cl185 hu a2
    let p6 := of_not_ne (fun hu => cl2 p4 hu p5)
    let p7 := fun hu => cl178 p6 hu
    let p8 := fun hu => cl314 hu a1
    let p9 := of_not_ne (fun hu => cl58 hu p7 p8)
    let p10 := fun hu => cl309 p9 hu
    let p11 := fun hu => cl253 hu a0
    let p12 := fun hu => cl302 hu a1
    let p13 := fun hu => cl434 hu p10 p11 p12
    let p14 := of_not_ne (fun hu => cl38 p3 hu p13)
    let p15 := fun hu => cl271 p14 hu
    let p16 := fun hu => cl344 hu a1
    let p17 := of_not_ne (fun hu => cl78 hu p15 p16)
    let p18 := fun hu => cl339 p17 hu
    let p19 := fun hu => cl276 hu p9
    let p20 := fun hu => cl287 hu a2
    let p21 := of_not_ne (fun hu => cl42 p19 hu p20)
    let p22 := fun hu => cl280 p21 hu
    let p23 := fun hu => cl268 p14 hu
    let p24 := of_not_ne (fun hu => cl74 p10 p23 hu)
    let p25 := fun hu => cl338 p24 hu
    cl94 p18 p22 p25
  have cl436 : col 22 = 2 → False := fun a0 =>
    let p0 := fun hu => cl425 hu
    let p1 := fun hu => cl215 hu a0
    let p2 := of_not_ne (fun hu => cl18 p0 hu p1)
    let p3 := fun hu => cl217 p2 hu
    let p4 := fun hu => cl362 a0 hu
    let p5 := of_not_ne (fun hu => cl114 hu p3 p4)
    let p6 := fun hu => cl315 hu p5
    let p7 := fun hu => cl430 hu
    let p8 := fun hu => cl432 hu
    let p9 := fun hu => cl220 p2 hu
    let p10 := of_not_ne (fun hu => cl134 p8 p9 hu)
    let p11 := fun hu => cl320 hu p10
    cl62 p6 p7 p11
  have cl437 : col 22 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl431 hu
    let p1 := fun hu => cl436 hu
    cl90 a0 p0 p1
  have cl438 : col 16 = 0 → False := fun a0 =>
    let p0 := fun hu => cl324 a0 hu
    cl437 p0
  have cl440 : col 16 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl438 hu
    let p1 := fun hu => cl429 hu
    cl66 p0 a0 p1
  have cl441 : col 7 = 1 → False := fun a0 =>
    let p0 := fun hu => cl253 a0 hu
    cl440 p0
  have cl442 : col 30 = 1 → False := fun a0 =>
    let p0 := fun hu => cl328 hu a0
    cl440 p0
  have cl443 : col 14 = 1 → col 18 = 2 → col 37 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl277 hu a0
    let p1 := fun hu => cl287 hu a3
    let p2 := of_not_ne (fun hu => cl42 hu p0 p1)
    let p3 := fun hu => cl279 p2 hu
    let p4 := fun hu => cl338 a1 hu
    let p5 := of_not_ne (fun hu => cl94 p3 hu p4)
    let p6 := fun hu => cl193 hu p5
    let p7 := fun hu => cl282 p2 hu
    let p8 := of_not_ne (fun hu => cl150 p7 a2 hu)
    let p9 := fun hu => cl197 hu p8
    let p10 := of_not_ne (fun hu => cl6 hu p6 p9)
    let p11 := fun hu => cl186 p10 hu
    let p12 := fun hu => cl313 a0 hu
    let p13 := of_not_ne (fun hu => cl440 hu)
    let p14 := fun hu => cl435 p13 hu a3
    let p15 := of_not_ne (fun hu => cl154 hu p12 p14)
    let p16 := fun hu => cl300 hu p15
    let p17 := fun hu => cl299 hu a1
    let p18 := of_not_ne (fun hu => cl50 p16 hu p17)
    let p19 := fun hu => cl259 hu p18
    let p20 := fun hu => cl342 hu p15
    let p21 := fun hu => cl340 hu p5
    let p22 := of_not_ne (fun hu => cl78 p20 p21 hu)
    let p23 := fun hu => cl263 hu p22
    cl34 p11 p19 p23
  have cl444 : col 18 = 2 → col 40 = 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl415 hu a1
    let p1 := fun hu => cl443 hu a0 p0 a2
    let p2 := fun hu => cl311 hu a0
    let p3 := of_not_ne (fun hu => cl58 hu p1 p2)
    let p4 := fun hu => cl312 p3 hu
    let p5 := of_not_ne (fun hu => cl440 hu)
    let p6 := fun hu => cl435 p5 hu a2
    let p7 := of_not_ne (fun hu => cl154 p4 hu p6)
    let p8 := fun hu => cl301 hu p7
    let p9 := fun hu => cl299 hu a0
    let p10 := of_not_ne (fun hu => cl50 hu p8 p9)
    let p11 := fun hu => cl258 hu p10
    let p12 := fun hu => cl276 hu p3
    let p13 := fun hu => cl287 hu a2
    let p14 := of_not_ne (fun hu => cl42 p12 hu p13)
    let p15 := fun hu => cl280 p14 hu
    let p16 := fun hu => cl338 a0 hu
    let p17 := of_not_ne (fun hu => cl94 hu p15 p16)
    let p18 := fun hu => cl339 hu p17
    let p19 := fun hu => cl343 hu p7
    let p20 := of_not_ne (fun hu => cl78 p18 p19 hu)
    let p21 := fun hu => cl263 hu p20
    let p22 := of_not_ne (fun hu => cl34 p11 hu p21)
    let p23 := fun hu => cl265 p22 hu
    let p24 := fun hu => cl249 hu p10
    let p25 := fun hu => cl441 hu
    let p26 := of_not_ne (fun hu => cl30 p24 p25 hu)
    let p27 := fun hu => cl257 p26 hu
    let p28 := of_not_ne (fun hu => cl106 hu p23 p27)
    let p29 := fun hu => cl303 hu p28
    let p30 := fun hu => cl307 hu a1
    let p31 := fun hu => cl192 hu p17
    let p32 := fun hu => cl187 hu p22
    let p33 := of_not_ne (fun hu => cl6 p31 p32 hu)
    let p34 := fun hu => cl191 p33 hu
    cl54 p29 p30 p34
  have cl445 : col 12 ≠ 2 → col 19 ≠ 1 → col 12 ≠ 1 → col 9 ≠ 1 → col 23 ≠ 1 → col 18 ≠ 0 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => cl50 hu a2 a0)
    let p1 := fun hu => cl258 hu p0
    let p2 := fun hu => cl249 hu p0
    let p3 := fun hu => cl441 hu
    let p4 := of_not_ne (fun hu => cl30 p2 p3 hu)
    let p5 := fun hu => cl248 p4 hu
    let p6 := of_not_ne (fun hu => cl38 hu a3 p5)
    let p7 := fun hu => cl270 p6 hu
    let p8 := of_not_ne (fun hu => cl78 p7 a1 hu)
    let p9 := fun hu => cl263 hu p8
    let p10 := of_not_ne (fun hu => cl34 p1 hu p9)
    let p11 := fun hu => cl265 p10 hu
    let p12 := fun hu => cl257 p4 hu
    let p13 := of_not_ne (fun hu => cl106 hu p11 p12)
    let p14 := fun hu => cl303 hu p13
    let p15 := fun hu => cl341 p8 hu
    let p16 := of_not_ne (fun hu => cl94 hu a4 p15)
    let p17 := fun hu => cl192 hu p16
    let p18 := fun hu => cl187 hu p10
    let p19 := of_not_ne (fun hu => cl6 p17 p18 hu)
    let p20 := fun hu => cl191 p19 hu
    cl54 p14 a6 p20
  have cl446 : col 19 ≠ 1 → col 12 ≠ 1 → col 13 ≠ 1 → col 9 ≠ 1 → col 23 ≠ 1 → col 18 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl441 hu
    let p1 := of_not_ne (fun hu => cl445 hu a0 a1 a3 a4 a5 a2)
    let p2 := fun hu => cl251 hu p1
    let p3 := of_not_ne (fun hu => cl30 hu p0 p2)
    let p4 := fun hu => cl246 p3 hu
    let p5 := of_not_ne (fun hu => cl38 p4 a3 hu)
    let p6 := fun hu => cl272 p5 hu
    let p7 := of_not_ne (fun hu => cl78 hu a0 p6)
    let p8 := fun hu => cl261 hu p7
    let p9 := fun hu => cl260 hu p1
    let p10 := of_not_ne (fun hu => cl34 p8 hu p9)
    let p11 := fun hu => cl187 hu p10
    let p12 := fun hu => cl339 p7 hu
    let p13 := of_not_ne (fun hu => cl94 p12 a4 hu)
    let p14 := fun hu => cl194 hu p13
    let p15 := of_not_ne (fun hu => cl6 hu p11 p14)
    let p16 := fun hu => cl189 p15 hu
    let p17 := fun hu => cl255 p3 hu
    let p18 := fun hu => cl265 p10 hu
    let p19 := of_not_ne (fun hu => cl106 p17 p18 hu)
    let p20 := fun hu => cl305 hu p19
    cl54 p16 a2 p20
  have cl448 : col 18 ≠ 0 → col 12 ≠ 1 → col 23 ≠ 1 → col 19 ≠ 1 → col 18 ≠ 2 → col 13 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => cl74 a0 hu a4)
    let p1 := fun hu => cl268 hu p0
    cl446 a3 a1 a5 p1 a2 a0
  have cl449 : col 12 ≠ 1 → col 23 ≠ 1 → col 13 ≠ 1 → col 19 ≠ 1 → col 18 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl448 hu a0 a1 a3 a4 a2)
    let p1 := fun hu => cl336 p0 hu
    let p2 := of_not_ne (fun hu => cl94 p1 a1 hu)
    let p3 := fun hu => cl341 hu p2
    let p4 := of_not_ne (fun hu => cl78 hu a3 p3)
    let p5 := fun hu => cl261 hu p4
    let p6 := fun hu => cl297 hu p0
    let p7 := of_not_ne (fun hu => cl50 p6 a0 hu)
    let p8 := fun hu => cl260 hu p7
    let p9 := of_not_ne (fun hu => cl34 p5 hu p8)
    let p10 := fun hu => cl187 hu p9
    let p11 := fun hu => cl194 hu p2
    let p12 := of_not_ne (fun hu => cl6 hu p10 p11)
    let p13 := fun hu => cl189 p12 hu
    let p14 := fun hu => cl441 hu
    let p15 := fun hu => cl251 hu p7
    let p16 := of_not_ne (fun hu => cl30 hu p14 p15)
    let p17 := fun hu => cl255 p16 hu
    let p18 := fun hu => cl265 p9 hu
    let p19 := of_not_ne (fun hu => cl106 p17 p18 hu)
    let p20 := fun hu => cl305 hu p19
    cl54 p13 a2 p20
  have cl450 : col 23 ≠ 1 → col 19 ≠ 1 → col 18 ≠ 2 → col 13 ≠ 1 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl449 hu a0 a3 a1 a2)
    let p1 := fun hu => cl301 p0 hu
    let p2 := of_not_ne (fun hu => cl154 hu p1 a4)
    let p3 := fun hu => cl342 hu p2
    let p4 := of_not_ne (fun hu => cl78 p3 a1 hu)
    let p5 := fun hu => cl298 p0 hu
    let p6 := of_not_ne (fun hu => cl74 hu p5 a2)
    let p7 := fun hu => cl336 p6 hu
    let p8 := of_not_ne (fun hu => cl94 p7 a0 hu)
    cl341 p4 p8
  have cl451 : col 12 = 1 → col 8 ≠ 0 → col 19 ≠ 1 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl301 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu p0 a3)
    let p2 := fun hu => cl342 hu p1
    let p3 := fun hu => cl259 hu a0
    let p4 := of_not_ne (fun hu => cl34 a1 p3 hu)
    let p5 := fun hu => cl263 p4 hu
    cl78 p2 a2 p5
  have cl452 : col 19 ≠ 1 → col 40 = 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl444 hu a1 a2
    let p2 := fun hu => cl307 hu a1
    let p3 := of_not_ne (fun hu => cl440 hu)
    let p4 := fun hu => cl435 p3 hu a2
    let p5 := of_not_ne (fun hu => cl450 hu a0 p1 p2 p4)
    let p6 := fun hu => cl337 hu p5
    let p7 := of_not_ne (fun hu => cl74 hu p6 p1)
    let p8 := fun hu => cl297 hu p7
    let p9 := fun hu => cl193 hu p5
    let p10 := fun hu => cl280 hu p5
    let p11 := fun hu => cl287 hu a2
    let p12 := of_not_ne (fun hu => cl42 hu p10 p11)
    let p13 := fun hu => cl282 p12 hu
    let p14 := fun hu => cl415 hu a1
    let p15 := of_not_ne (fun hu => cl150 p13 p14 hu)
    let p16 := fun hu => cl197 hu p15
    let p17 := of_not_ne (fun hu => cl6 hu p9 p16)
    let p18 := fun hu => cl186 p17 hu
    let p19 := fun hu => cl451 hu p18 a0 p4
    let p20 := of_not_ne (fun hu => cl50 p8 p19 hu)
    let p21 := fun hu => cl251 hu p20
    let p22 := of_not_ne (fun hu => cl30 hu p0 p21)
    let p23 := fun hu => cl255 p22 hu
    let p24 := fun hu => cl260 hu p20
    let p25 := of_not_ne (fun hu => cl34 p18 hu p24)
    let p26 := fun hu => cl265 p25 hu
    let p27 := fun hu => cl189 p17 hu
    let p28 := of_not_ne (fun hu => cl54 p27 p2 hu)
    let p29 := fun hu => cl305 p28 hu
    cl106 p23 p26 p29
  have cl453 : col 40 = 1 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl452 hu a0 a1)
    let p1 := fun hu => cl343 p0 hu
    let p2 := of_not_ne (fun hu => cl440 hu)
    let p3 := fun hu => cl435 p2 hu a1
    let p4 := of_not_ne (fun hu => cl154 hu p1 p3)
    let p5 := fun hu => cl300 hu p4
    let p6 := fun hu => cl271 hu p0
    let p7 := fun hu => cl390 hu p4
    let p8 := fun hu => cl442 hu
    let p9 := of_not_ne (fun hu => cl122 p7 p8 hu)
    let p10 := fun hu => cl275 hu p9
    let p11 := of_not_ne (fun hu => cl38 hu p6 p10)
    let p12 := fun hu => cl267 p11 hu
    let p13 := fun hu => cl444 hu a0 a1
    let p14 := of_not_ne (fun hu => cl74 p12 hu p13)
    let p15 := fun hu => cl298 hu p14
    let p16 := fun hu => cl246 hu p11
    let p17 := fun hu => cl441 hu
    let p18 := of_not_ne (fun hu => cl30 p16 p17 hu)
    let p19 := fun hu => cl251 p18 hu
    cl50 p5 p15 p19
  have cl454 : col 2 = 1 → False := fun a0 =>
    let p0 := fun hu => cl199 a0 hu
    cl440 p0
  have cl455 : col 19 = 1 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl340 a0 hu
    let p1 := fun hu => cl271 hu a0
    let p2 := fun hu => cl343 a0 hu
    let p3 := of_not_ne (fun hu => cl440 hu)
    let p4 := fun hu => cl435 p3 hu a1
    let p5 := of_not_ne (fun hu => cl154 hu p2 p4)
    let p6 := fun hu => cl390 hu p5
    let p7 := fun hu => cl442 hu
    let p8 := of_not_ne (fun hu => cl122 p6 p7 hu)
    let p9 := fun hu => cl275 hu p8
    let p10 := of_not_ne (fun hu => cl38 hu p1 p9)
    let p11 := fun hu => cl267 p10 hu
    let p12 := fun hu => cl300 hu p5
    let p13 := fun hu => cl246 hu p10
    let p14 := fun hu => cl441 hu
    let p15 := of_not_ne (fun hu => cl30 p13 p14 hu)
    let p16 := fun hu => cl251 p15 hu
    let p17 := of_not_ne (fun hu => cl50 p12 hu p16)
    let p18 := fun hu => cl298 p17 hu
    let p19 := of_not_ne (fun hu => cl74 p11 p18 hu)
    let p20 := fun hu => cl338 p19 hu
    let p21 := of_not_ne (fun hu => cl94 hu p0 p20)
    let p22 := fun hu => cl279 hu p21
    let p23 := fun hu => cl312 hu p5
    let p24 := fun hu => cl311 hu p19
    let p25 := of_not_ne (fun hu => cl58 p23 hu p24)
    let p26 := fun hu => cl277 hu p25
    let p27 := fun hu => cl287 hu a1
    cl42 p22 p26 p27
  have cl456 : col 12 = 1 → col 40 = 0 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl301 a0 hu
    let p1 := of_not_ne (fun hu => cl440 hu)
    let p2 := fun hu => cl435 p1 hu a2
    let p3 := of_not_ne (fun hu => cl154 hu p0 p2)
    let p4 := fun hu => cl312 hu p3
    let p5 := fun hu => cl455 hu a2
    let p6 := of_not_ne (fun hu => cl451 a0 hu p5 p2)
    let p7 := fun hu => cl186 hu p6
    let p8 := fun hu => cl306 hu a1
    let p9 := fun hu => cl264 p6 hu
    let p10 := fun hu => cl204 hu a1
    let p11 := fun hu => cl454 hu
    let p12 := of_not_ne (fun hu => cl10 p10 p11 hu)
    let p13 := fun hu => cl203 p12 hu
    let p14 := of_not_ne (fun hu => cl106 p9 hu p13)
    let p15 := fun hu => cl304 hu p14
    let p16 := of_not_ne (fun hu => cl54 p8 p15 hu)
    let p17 := fun hu => cl191 hu p16
    let p18 := of_not_ne (fun hu => cl6 p7 hu p17)
    let p19 := fun hu => cl193 p18 hu
    let p20 := of_not_ne (fun hu => cl450 p19 p5 hu p15 p2)
    let p21 := fun hu => cl196 p18 hu
    let p22 := fun hu => cl443 hu p20 p21 a2
    let p23 := fun hu => cl311 hu p20
    cl58 p4 p22 p23
  have cl457 : col 18 = 2 → col 40 = 0 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl456 hu a1 a2
    let p1 := fun hu => cl299 hu a0
    let p2 := of_not_ne (fun hu => cl50 hu p0 p1)
    let p3 := fun hu => cl258 hu p2
    let p4 := fun hu => cl300 p2 hu
    let p5 := of_not_ne (fun hu => cl440 hu)
    let p6 := fun hu => cl435 p5 hu a2
    let p7 := of_not_ne (fun hu => cl154 p4 hu p6)
    let p8 := fun hu => cl313 hu p7
    let p9 := fun hu => cl311 hu a0
    let p10 := of_not_ne (fun hu => cl58 hu p8 p9)
    let p11 := fun hu => cl276 hu p10
    let p12 := fun hu => cl287 hu a2
    let p13 := of_not_ne (fun hu => cl42 p11 hu p12)
    let p14 := fun hu => cl280 p13 hu
    let p15 := fun hu => cl338 a0 hu
    let p16 := of_not_ne (fun hu => cl94 hu p14 p15)
    let p17 := fun hu => cl192 hu p16
    let p18 := fun hu => cl414 hu a1
    let p19 := fun hu => cl283 p13 hu
    let p20 := of_not_ne (fun hu => cl150 p18 p19 hu)
    let p21 := fun hu => cl197 hu p20
    let p22 := of_not_ne (fun hu => cl6 p17 hu p21)
    let p23 := fun hu => cl187 p22 hu
    let p24 := fun hu => cl339 hu p16
    let p25 := fun hu => cl455 hu a2
    let p26 := of_not_ne (fun hu => cl78 p24 p25 hu)
    let p27 := fun hu => cl263 hu p26
    cl34 p3 p23 p27
  have cl458 : col 23 ≠ 1 → col 40 = 0 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl414 hu a1
    let p1 := fun hu => cl456 hu a1 a2
    let p2 := fun hu => cl455 hu a2
    let p3 := fun hu => cl457 hu a1 a2
    let p4 := of_not_ne (fun hu => cl449 p1 a0 hu p2 p3)
    let p5 := fun hu => cl304 p4 hu
    let p6 := fun hu => cl204 hu a1
    let p7 := fun hu => cl454 hu
    let p8 := of_not_ne (fun hu => cl10 p6 p7 hu)
    let p9 := fun hu => cl203 p8 hu
    let p10 := of_not_ne (fun hu => cl106 hu p5 p9)
    let p11 := fun hu => cl255 hu p10
    let p12 := fun hu => cl441 hu
    let p13 := of_not_ne (fun hu => cl30 p11 p12 hu)
    let p14 := fun hu => cl251 p13 hu
    let p15 := of_not_ne (fun hu => cl50 hu p1 p14)
    let p16 := fun hu => cl297 p15 hu
    let p17 := of_not_ne (fun hu => cl74 p16 hu p3)
    let p18 := fun hu => cl268 hu p17
    let p19 := fun hu => cl248 p13 hu
    let p20 := of_not_ne (fun hu => cl38 hu p18 p19)
    let p21 := fun hu => cl270 p20 hu
    let p22 := of_not_ne (fun hu => cl78 p21 p2 hu)
    let p23 := fun hu => cl341 p22 hu
    let p24 := of_not_ne (fun hu => cl94 hu a0 p23)
    let p25 := fun hu => cl279 hu p24
    let p26 := fun hu => cl287 hu a2
    let p27 := of_not_ne (fun hu => cl42 p25 hu p26)
    let p28 := fun hu => cl283 p27 hu
    let p29 := fun hu => cl192 hu p24
    let p30 := fun hu => cl190 hu p4
    let p31 := of_not_ne (fun hu => cl6 p29 p30 hu)
    let p32 := fun hu => cl197 p31 hu
    cl150 p0 p28 p32
  have cl459 : col 40 = 0 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl441 hu
    let p1 := of_not_ne (fun hu => cl458 hu a0 a1)
    let p2 := fun hu => cl337 hu p1
    let p3 := fun hu => cl457 hu a0 a1
    let p4 := of_not_ne (fun hu => cl74 hu p2 p3)
    let p5 := fun hu => cl297 hu p4
    let p6 := fun hu => cl456 hu a0 a1
    let p7 := of_not_ne (fun hu => cl50 p5 p6 hu)
    let p8 := fun hu => cl251 hu p7
    let p9 := of_not_ne (fun hu => cl30 hu p0 p8)
    let p10 := fun hu => cl255 p9 hu
    let p11 := fun hu => cl204 hu a0
    let p12 := fun hu => cl454 hu
    let p13 := of_not_ne (fun hu => cl10 p11 p12 hu)
    let p14 := fun hu => cl203 p13 hu
    let p15 := of_not_ne (fun hu => cl106 p10 hu p14)
    let p16 := fun hu => cl265 hu p15
    let p17 := fun hu => cl260 hu p7
    let p18 := of_not_ne (fun hu => cl34 hu p16 p17)
    let p19 := fun hu => cl186 hu p18
    let p20 := fun hu => cl193 hu p1
    let p21 := fun hu => cl306 hu a0
    let p22 := fun hu => cl304 hu p15
    let p23 := of_not_ne (fun hu => cl54 p21 p22 hu)
    let p24 := fun hu => cl191 hu p23
    cl6 p19 p20 p24
  have cl460 : col 5 = 2 → col 17 ≠ 0 → col 27 ≠ 1 → col 20 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl230 a0 hu
    let p1 := of_not_ne (fun hu => cl110 hu a2 p0)
    let p2 := fun hu => cl345 hu p1
    let p3 := fun hu => cl227 a0 hu
    let p4 := of_not_ne (fun hu => cl70 a1 hu p3)
    let p5 := fun hu => cl331 p4 hu
    cl82 p2 p5 a3
  have cl461 : col 39 = 2 → col 41 = 0 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl399 hu a1
    let p1 := fun hu => cl398 hu a0
    let p2 := of_not_ne (fun hu => cl126 p0 hu p1)
    let p3 := fun hu => cl394 p2 hu
    let p4 := fun hu => cl404 hu a2
    let p5 := of_not_ne (fun hu => cl130 hu p3 p4)
    let p6 := fun hu => cl231 hu p5
    let p7 := fun hu => cl372 hu a1
    let p8 := fun hu => cl371 hu a0
    let p9 := of_not_ne (fun hu => cl98 p7 hu p8)
    let p10 := fun hu => cl241 hu p9
    let p11 := fun hu => cl245 hu a2
    let p12 := of_not_ne (fun hu => cl26 hu p10 p11)
    let p13 := fun hu => cl237 p12 hu
    let p14 := fun hu => cl385 hu p2
    let p15 := fun hu => cl350 hu a2
    let p16 := fun hu => cl460 hu p13 p14 p15
    let p17 := of_not_ne (fun hu => cl22 p6 hu p16)
    let p18 := fun hu => cl235 p17 hu
    let p19 := fun hu => cl413 hu a2
    let p20 := of_not_ne (fun hu => cl142 hu p18 p19)
    let p21 := fun hu => cl387 hu p20
    let p22 := fun hu => cl367 p9 hu
    let p23 := fun hu => cl226 p17 hu
    let p24 := of_not_ne (fun hu => cl70 p13 p23 hu)
    let p25 := fun hu => cl335 p24 hu
    cl118 p21 p22 p25
  have cl462 : col 17 = 2 → col 29 ≠ 1 → col 5 ≠ 0 → col 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl335 a0 hu
    let p1 := of_not_ne (fun hu => cl118 hu a1 p0)
    let p2 := fun hu => cl387 p1 hu
    let p3 := fun hu => cl227 hu a0
    let p4 := of_not_ne (fun hu => cl22 a2 hu p3)
    let p5 := fun hu => cl235 p4 hu
    cl142 p2 p5 a3
  have cl463 : col 17 = 0 → col 29 ≠ 1 → col 24 ≠ 0 → col 6 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl237 hu a0
    let p1 := of_not_ne (fun hu => cl26 p0 hu a3)
    let p2 := fun hu => cl241 p1 hu
    let p3 := fun hu => cl333 a0 hu
    let p4 := of_not_ne (fun hu => cl118 p3 a1 hu)
    let p5 := fun hu => cl368 hu p4
    cl98 a2 p2 p5
  have cl464 : col 31 = 1 → col 41 = 0 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl394 a0 hu
    let p1 := fun hu => cl404 hu a2
    let p2 := of_not_ne (fun hu => cl130 hu p0 p1)
    let p3 := fun hu => cl231 hu p2
    let p4 := fun hu => cl397 a0 hu
    let p5 := fun hu => cl461 hu a1 a2
    let p6 := of_not_ne (fun hu => cl158 hu p4 p5)
    let p7 := fun hu => cl378 hu p6
    let p8 := fun hu => cl383 hu a2
    let p9 := of_not_ne (fun hu => cl102 p7 hu p8)
    let p10 := fun hu => cl376 p9 hu
    let p11 := fun hu => cl372 hu a1
    let p12 := fun hu => cl245 hu a2
    let p13 := fun hu => cl463 hu p10 p11 p12
    let p14 := fun hu => cl413 hu a2
    let p15 := fun hu => cl462 hu p10 p3 p14
    let p16 := of_not_ne (fun hu => cl70 p13 hu p15)
    let p17 := fun hu => cl226 hu p16
    let p18 := fun hu => cl385 hu a0
    let p19 := fun hu => cl350 hu a2
    let p20 := fun hu => cl460 hu p13 p18 p19
    cl22 p3 p17 p20
  have cl465 : col 29 ≠ 1 → col 17 ≠ 2 → col 41 = 0 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl372 hu a2
    let p1 := fun hu => cl245 hu a3
    let p2 := fun hu => cl463 hu a0 p0 p1
    let p3 := of_not_ne (fun hu => cl70 p2 hu a1)
    let p4 := fun hu => cl331 p3 hu
    let p5 := fun hu => cl350 hu a3
    let p6 := of_not_ne (fun hu => cl82 hu p4 p5)
    let p7 := fun hu => cl345 p6 hu
    let p8 := fun hu => cl399 hu a2
    let p9 := fun hu => cl464 hu a2 a3
    let p10 := of_not_ne (fun hu => cl126 p8 p9 hu)
    let p11 := fun hu => cl386 hu p10
    let p12 := of_not_ne (fun hu => cl110 p7 hu p11)
    let p13 := fun hu => cl352 hu p12
    let p14 := fun hu => cl359 hu a3
    let p15 := of_not_ne (fun hu => cl86 hu p13 p14)
    let p16 := fun hu => cl354 p15 hu
    let p17 := fun hu => cl461 hu a2 a3
    let p18 := of_not_ne (fun hu => cl158 p16 hu p17)
    let p19 := fun hu => cl379 hu p18
    let p20 := fun hu => cl383 hu a3
    let p21 := of_not_ne (fun hu => cl102 hu p19 p20)
    let p22 := fun hu => cl375 p21 hu
    let p23 := fun hu => cl370 hu p18
    let p24 := of_not_ne (fun hu => cl98 p0 p23 hu)
    let p25 := fun hu => cl368 p24 hu
    cl118 p22 a0 p25
  have cl466 : col 17 ≠ 2 → col 41 = 0 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl465 hu a0 a1 a2)
    let p1 := fun hu => cl376 hu p0
    let p2 := fun hu => cl383 hu a2
    let p3 := of_not_ne (fun hu => cl102 hu p1 p2)
    let p4 := fun hu => cl378 p3 hu
    let p5 := fun hu => cl461 hu a1 a2
    let p6 := of_not_ne (fun hu => cl158 p4 hu p5)
    let p7 := fun hu => cl355 hu p6
    let p8 := fun hu => cl359 hu a2
    let p9 := of_not_ne (fun hu => cl86 hu p7 p8)
    let p10 := fun hu => cl334 hu p0
    let p11 := of_not_ne (fun hu => cl70 hu p10 a0)
    let p12 := fun hu => cl330 p11 hu
    let p13 := fun hu => cl350 hu a2
    let p14 := of_not_ne (fun hu => cl82 p12 hu p13)
    let p15 := fun hu => cl346 p14 hu
    let p16 := fun hu => cl399 hu a1
    let p17 := fun hu => cl464 hu a1 a2
    let p18 := of_not_ne (fun hu => cl126 p16 p17 hu)
    let p19 := fun hu => cl386 hu p18
    let p20 := of_not_ne (fun hu => cl110 hu p15 p19)
    cl351 p9 p20
  have cl467 : col 29 = 1 → col 41 = 0 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl376 hu a0
    let p1 := fun hu => cl383 hu a2
    let p2 := of_not_ne (fun hu => cl102 hu p0 p1)
    let p3 := fun hu => cl378 p2 hu
    let p4 := fun hu => cl461 hu a1 a2
    let p5 := of_not_ne (fun hu => cl158 p3 hu p4)
    let p6 := fun hu => cl355 hu p5
    let p7 := fun hu => cl359 hu a2
    let p8 := of_not_ne (fun hu => cl86 hu p6 p7)
    let p9 := fun hu => cl388 a0 hu
    let p10 := fun hu => cl413 hu a2
    let p11 := of_not_ne (fun hu => cl142 hu p9 p10)
    let p12 := fun hu => cl234 hu p11
    let p13 := of_not_ne (fun hu => cl466 hu a1 a2)
    let p14 := fun hu => cl227 hu p13
    let p15 := of_not_ne (fun hu => cl22 p12 hu p14)
    let p16 := fun hu => cl229 p15 hu
    let p17 := fun hu => cl399 hu a1
    let p18 := fun hu => cl464 hu a1 a2
    let p19 := of_not_ne (fun hu => cl126 p17 p18 hu)
    let p20 := fun hu => cl386 hu p19
    let p21 := of_not_ne (fun hu => cl110 hu p16 p20)
    cl351 p8 p21
  have cl468 : col 41 = 0 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl466 hu a0 a1)
    let p1 := fun hu => cl467 hu a0 a1
    let p2 := fun hu => cl413 hu a1
    let p3 := of_not_ne (fun hu => cl462 p0 p1 hu p2)
    let p4 := fun hu => cl228 p3 hu
    let p5 := fun hu => cl399 hu a0
    let p6 := fun hu => cl464 hu a0 a1
    let p7 := of_not_ne (fun hu => cl126 p5 p6 hu)
    let p8 := fun hu => cl386 hu p7
    let p9 := of_not_ne (fun hu => cl110 p4 hu p8)
    let p10 := fun hu => cl352 hu p9
    let p11 := fun hu => cl359 hu a1
    let p12 := of_not_ne (fun hu => cl86 hu p10 p11)
    let p13 := fun hu => cl335 p0 hu
    let p14 := of_not_ne (fun hu => cl118 hu p1 p13)
    let p15 := fun hu => cl375 hu p14
    let p16 := fun hu => cl383 hu a1
    let p17 := of_not_ne (fun hu => cl102 p15 hu p16)
    let p18 := fun hu => cl379 p17 hu
    let p19 := fun hu => cl461 hu a0 a1
    let p20 := of_not_ne (fun hu => cl158 hu p18 p19)
    cl354 p12 p20
  have cl469 : col 27 = 1 → col 39 ≠ 1 → col 29 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl346 hu a0
    let p1 := fun hu => cl350 hu a3
    let p2 := of_not_ne (fun hu => cl82 hu p0 p1)
    let p3 := fun hu => cl330 hu p2
    let p4 := fun hu => cl468 hu a3
    let p5 := fun hu => cl459 hu a3
    let p6 := fun hu => cl453 hu a3
    let p7 := of_not_ne (fun hu => cl162 p5 p6 hu)
    let p8 := fun hu => cl419 p7 hu
    let p9 := of_not_ne (fun hu => cl166 p4 hu p8)
    let p10 := fun hu => cl373 hu p9
    let p11 := fun hu => cl352 hu a0
    let p12 := fun hu => cl359 hu a3
    let p13 := of_not_ne (fun hu => cl86 hu p11 p12)
    let p14 := fun hu => cl354 p13 hu
    let p15 := of_not_ne (fun hu => cl158 p14 a1 hu)
    let p16 := fun hu => cl371 hu p15
    let p17 := of_not_ne (fun hu => cl98 hu p10 p16)
    let p18 := fun hu => cl240 hu p17
    let p19 := fun hu => cl245 hu a3
    let p20 := of_not_ne (fun hu => cl26 p18 hu p19)
    let p21 := fun hu => cl238 p20 hu
    let p22 := fun hu => cl366 p17 hu
    let p23 := of_not_ne (fun hu => cl118 p22 a2 hu)
    let p24 := fun hu => cl335 hu p23
    cl70 p3 p21 p24
  have cl470 : col 39 = 2 → col 27 ≠ 1 → col 29 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl468 hu a3
    let p1 := fun hu => cl459 hu a3
    let p2 := fun hu => cl453 hu a3
    let p3 := of_not_ne (fun hu => cl162 p1 p2 hu)
    let p4 := fun hu => cl419 p3 hu
    let p5 := of_not_ne (fun hu => cl166 p0 hu p4)
    let p6 := fun hu => cl400 hu p5
    let p7 := fun hu => cl398 hu a0
    let p8 := of_not_ne (fun hu => cl126 hu p6 p7)
    let p9 := fun hu => cl393 p8 hu
    let p10 := fun hu => cl404 hu a3
    let p11 := of_not_ne (fun hu => cl130 p9 hu p10)
    let p12 := fun hu => cl232 hu p11
    let p13 := fun hu => cl384 hu p8
    let p14 := of_not_ne (fun hu => cl110 p13 a1 hu)
    let p15 := fun hu => cl230 hu p14
    let p16 := of_not_ne (fun hu => cl22 hu p12 p15)
    let p17 := fun hu => cl373 hu p5
    let p18 := fun hu => cl371 hu a0
    let p19 := of_not_ne (fun hu => cl98 hu p17 p18)
    let p20 := fun hu => cl240 hu p19
    let p21 := fun hu => cl245 hu a3
    let p22 := of_not_ne (fun hu => cl26 p20 hu p21)
    let p23 := fun hu => cl238 p22 hu
    let p24 := fun hu => cl366 p19 hu
    let p25 := of_not_ne (fun hu => cl118 p24 a2 hu)
    let p26 := fun hu => cl335 hu p25
    let p27 := of_not_ne (fun hu => cl70 hu p23 p26)
    cl225 p16 p27
  have cl471 : col 39 ≠ 1 → col 29 ≠ 1 → col 42 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl469 hu a0 a1 a2
    let p1 := fun hu => cl470 hu p0 a1 a2
    let p2 := of_not_ne (fun hu => cl158 hu a0 p1)
    let p3 := fun hu => cl396 hu p2
    let p4 := fun hu => cl468 hu a2
    let p5 := fun hu => cl459 hu a2
    let p6 := fun hu => cl453 hu a2
    let p7 := of_not_ne (fun hu => cl162 p5 p6 hu)
    let p8 := fun hu => cl419 p7 hu
    let p9 := of_not_ne (fun hu => cl166 p4 hu p8)
    let p10 := fun hu => cl400 hu p9
    let p11 := of_not_ne (fun hu => cl126 p3 p10 hu)
    let p12 := fun hu => cl386 hu p11
    let p13 := of_not_ne (fun hu => cl110 hu p0 p12)
    let p14 := fun hu => cl228 hu p13
    let p15 := fun hu => cl369 hu p2
    let p16 := fun hu => cl245 hu a2
    let p17 := fun hu => cl463 hu a1 p15 p16
    let p18 := fun hu => cl350 hu a2
    let p19 := fun hu => cl460 hu p17 p0 p18
    let p20 := of_not_ne (fun hu => cl22 p14 hu p19)
    let p21 := fun hu => cl413 hu a2
    let p22 := fun hu => cl462 hu a1 p14 p21
    let p23 := of_not_ne (fun hu => cl70 p17 hu p22)
    cl226 p20 p23
  have cl472 : col 29 ≠ 1 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl471 hu a0 a1)
    let p1 := fun hu => cl397 hu p0
    let p2 := fun hu => cl355 hu p0
    let p3 := fun hu => cl359 hu a1
    let p4 := of_not_ne (fun hu => cl86 hu p2 p3)
    let p5 := fun hu => cl351 p4 hu
    let p6 := fun hu => cl370 hu p0
    let p7 := fun hu => cl379 hu p0
    let p8 := fun hu => cl383 hu a1
    let p9 := of_not_ne (fun hu => cl102 hu p7 p8)
    let p10 := fun hu => cl375 p9 hu
    let p11 := of_not_ne (fun hu => cl118 p10 a0 hu)
    let p12 := fun hu => cl368 hu p11
    let p13 := of_not_ne (fun hu => cl98 hu p6 p12)
    let p14 := fun hu => cl240 hu p13
    let p15 := fun hu => cl245 hu a1
    let p16 := of_not_ne (fun hu => cl26 p14 hu p15)
    let p17 := fun hu => cl238 p16 hu
    let p18 := fun hu => cl335 hu p11
    let p19 := of_not_ne (fun hu => cl70 hu p17 p18)
    let p20 := fun hu => cl330 p19 hu
    let p21 := fun hu => cl350 hu a1
    let p22 := of_not_ne (fun hu => cl82 p20 hu p21)
    let p23 := fun hu => cl346 p22 hu
    let p24 := of_not_ne (fun hu => cl110 p5 p23 hu)
    let p25 := fun hu => cl386 p24 hu
    let p26 := of_not_ne (fun hu => cl126 hu p1 p25)
    let p27 := fun hu => cl393 p26 hu
    let p28 := fun hu => cl225 hu p19
    let p29 := fun hu => cl230 hu p24
    let p30 := of_not_ne (fun hu => cl22 p28 hu p29)
    let p31 := fun hu => cl232 p30 hu
    let p32 := fun hu => cl404 hu a1
    cl130 p27 p31 p32
  have cl473 : col 27 = 2 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl468 hu a1
    let p1 := fun hu => cl459 hu a1
    let p2 := fun hu => cl453 hu a1
    let p3 := of_not_ne (fun hu => cl162 p1 p2 hu)
    let p4 := fun hu => cl419 p3 hu
    let p5 := of_not_ne (fun hu => cl166 p0 hu p4)
    let p6 := fun hu => cl400 hu p5
    let p7 := fun hu => cl386 a0 hu
    let p8 := of_not_ne (fun hu => cl126 hu p6 p7)
    let p9 := fun hu => cl393 p8 hu
    let p10 := of_not_ne (fun hu => cl472 hu a1)
    let p11 := fun hu => cl388 p10 hu
    let p12 := fun hu => cl413 hu a1
    let p13 := of_not_ne (fun hu => cl142 hu p11 p12)
    let p14 := fun hu => cl234 hu p13
    let p15 := fun hu => cl230 hu a0
    let p16 := of_not_ne (fun hu => cl22 p14 hu p15)
    let p17 := fun hu => cl232 p16 hu
    let p18 := fun hu => cl404 hu a1
    cl130 p9 p17 p18
  have cl474 : col 27 = 0 → col 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => cl384 a0 hu
    let p1 := fun hu => cl468 hu a1
    let p2 := fun hu => cl459 hu a1
    let p3 := fun hu => cl453 hu a1
    let p4 := of_not_ne (fun hu => cl162 p2 p3 hu)
    let p5 := fun hu => cl419 p4 hu
    let p6 := of_not_ne (fun hu => cl166 p1 hu p5)
    let p7 := fun hu => cl400 hu p6
    let p8 := of_not_ne (fun hu => cl126 p0 p7 hu)
    let p9 := of_not_ne (fun hu => cl472 hu a1)
    let p10 := fun hu => cl376 hu p9
    let p11 := fun hu => cl383 hu a1
    let p12 := of_not_ne (fun hu => cl102 hu p10 p11)
    let p13 := fun hu => cl378 p12 hu
    let p14 := fun hu => cl351 hu a0
    let p15 := fun hu => cl359 hu a1
    let p16 := of_not_ne (fun hu => cl86 p14 hu p15)
    let p17 := fun hu => cl355 p16 hu
    let p18 := of_not_ne (fun hu => cl158 p13 p17 hu)
    cl398 p8 p18
  have cl475 : col 42 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl472 hu a0)
    let p1 := fun hu => cl388 p0 hu
    let p2 := fun hu => cl413 hu a0
    let p3 := of_not_ne (fun hu => cl142 hu p1 p2)
    let p4 := fun hu => cl234 hu p3
    let p5 := fun hu => cl474 hu a0
    let p6 := fun hu => cl473 hu a0
    let p7 := of_not_ne (fun hu => cl110 p5 hu p6)
    let p8 := fun hu => cl229 hu p7
    let p9 := of_not_ne (fun hu => cl22 p4 p8 hu)
    let p10 := fun hu => cl346 hu p7
    let p11 := fun hu => cl350 hu a0
    let p12 := of_not_ne (fun hu => cl82 hu p10 p11)
    let p13 := fun hu => cl330 hu p12
    let p14 := fun hu => cl334 hu p0
    let p15 := of_not_ne (fun hu => cl70 p13 p14 hu)
    cl227 p9 p15
  have cl476 : col 23 = 1 → col 18 ≠ 2 → col 12 ≠ 1 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl337 hu a0
    let p1 := of_not_ne (fun hu => cl74 hu p0 a1)
    let p2 := fun hu => cl309 hu p1
    let p3 := fun hu => cl285 hu a3
    let p4 := fun hu => cl280 hu a0
    let p5 := of_not_ne (fun hu => cl42 p3 p4 hu)
    let p6 := fun hu => cl278 p5 hu
    let p7 := of_not_ne (fun hu => cl58 p2 hu p6)
    let p8 := fun hu => cl313 p7 hu
    let p9 := fun hu => cl297 hu p1
    let p10 := of_not_ne (fun hu => cl50 p9 a2 hu)
    let p11 := fun hu => cl302 p10 hu
    let p12 := of_not_ne (fun hu => cl154 hu p8 p11)
    let p13 := fun hu => cl390 hu p12
    let p14 := fun hu => cl442 hu
    let p15 := fun hu => cl183 hu a3
    let p16 := fun hu => cl178 hu p7
    let p17 := of_not_ne (fun hu => cl2 p15 p16 hu)
    let p18 := fun hu => cl182 p17 hu
    cl122 p13 p14 p18
  have cl477 : col 38 = 0 → col 19 ≠ 2 → col 9 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl342 hu a0
    let p1 := of_not_ne (fun hu => cl78 p0 hu a1)
    let p2 := fun hu => cl271 hu p1
    let p3 := fun hu => cl390 hu a0
    let p4 := fun hu => cl442 hu
    let p5 := of_not_ne (fun hu => cl122 p3 p4 hu)
    let p6 := fun hu => cl275 hu p5
    cl38 a2 p2 p6
  have cl478 : col 23 = 2 → col 12 = 2 → col 23 ≠ 1 → col 18 ≠ 2 → col 12 ≠ 1 → col 40 ≠ 0 → col 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl341 hu a0
    let p1 := fun hu => cl441 hu
    let p2 := fun hu => cl251 hu a1
    let p3 := of_not_ne (fun hu => cl30 hu p1 p2)
    let p4 := fun hu => cl246 p3 hu
    let p5 := fun hu => cl477 hu p0 p4
    let p6 := fun hu => cl302 a1 hu
    let p7 := of_not_ne (fun hu => cl154 p5 hu p6)
    let p8 := fun hu => cl343 hu p7
    let p9 := of_not_ne (fun hu => cl449 a4 a2 hu p8 a3)
    let p10 := fun hu => cl190 hu p9
    let p11 := fun hu => cl194 hu a0
    let p12 := of_not_ne (fun hu => cl6 hu p10 p11)
    let p13 := fun hu => cl195 p12 hu
    let p14 := fun hu => cl281 hu a0
    let p15 := of_not_ne (fun hu => cl42 a6 hu p14)
    let p16 := fun hu => cl283 p15 hu
    let p17 := fun hu => cl307 p9 hu
    let p18 := of_not_ne (fun hu => cl162 a5 p17 hu)
    let p19 := fun hu => cl416 hu p18
    cl150 p13 p16 p19
  have cl479 : col 12 = 2 → col 23 ≠ 1 → col 18 ≠ 2 → col 12 ≠ 1 → col 40 ≠ 0 → col 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl478 hu a0 a1 a2 a3 a4 a5
    let p1 := of_not_ne (fun hu => cl94 hu a1 p0)
    let p2 := fun hu => cl339 hu p1
    let p3 := fun hu => cl441 hu
    let p4 := fun hu => cl251 hu a0
    let p5 := of_not_ne (fun hu => cl30 hu p3 p4)
    let p6 := fun hu => cl246 p5 hu
    let p7 := fun hu => cl336 hu p1
    let p8 := of_not_ne (fun hu => cl74 p7 hu a2)
    let p9 := fun hu => cl268 hu p8
    let p10 := of_not_ne (fun hu => cl38 p6 p9 hu)
    let p11 := fun hu => cl272 p10 hu
    let p12 := of_not_ne (fun hu => cl78 p2 hu p11)
    let p13 := fun hu => cl477 hu p11 p6
    let p14 := fun hu => cl302 a0 hu
    let p15 := of_not_ne (fun hu => cl154 p13 hu p14)
    cl343 p12 p15
  have cl480 : col 23 ≠ 1 → col 18 ≠ 2 → col 10 ≠ 0 → col 12 ≠ 1 → col 40 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl479 hu a0 a1 a3 a4 a2
    let p1 := of_not_ne (fun hu => cl50 hu a3 p0)
    let p2 := fun hu => cl300 p1 hu
    let p3 := fun hu => cl297 p1 hu
    let p4 := of_not_ne (fun hu => cl74 p3 hu a1)
    let p5 := fun hu => cl268 hu p4
    let p6 := fun hu => cl441 hu
    let p7 := fun hu => cl434 hu p3 p6 p0
    let p8 := of_not_ne (fun hu => cl38 hu p5 p7)
    let p9 := fun hu => cl273 p8 hu
    let p10 := fun hu => cl442 hu
    let p11 := of_not_ne (fun hu => cl122 p9 p10 hu)
    let p12 := fun hu => cl392 p11 hu
    let p13 := of_not_ne (fun hu => cl154 p2 hu p12)
    let p14 := fun hu => cl343 hu p13
    let p15 := of_not_ne (fun hu => cl446 p14 a3 hu p5 a0 p3)
    let p16 := fun hu => cl304 p15 hu
    let p17 := fun hu => cl249 hu p1
    let p18 := of_not_ne (fun hu => cl30 p17 p6 hu)
    let p19 := fun hu => cl257 p18 hu
    let p20 := of_not_ne (fun hu => cl106 hu p16 p19)
    let p21 := fun hu => cl201 hu p20
    let p22 := fun hu => cl454 hu
    let p23 := fun hu => cl307 p15 hu
    let p24 := of_not_ne (fun hu => cl162 a4 p23 hu)
    let p25 := fun hu => cl206 hu p24
    cl10 p21 p22 p25
  have cl481 : col 18 ≠ 2 → col 12 ≠ 1 → col 40 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl476 hu a0 a1 a3
    let p1 := fun hu => cl285 hu a3
    cl480 p0 a0 p1 a1 a2
  have cl482 : col 8 = 1 → col 1 ≠ 0 → col 26 ≠ 2 → col 40 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl265 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu p0 a2)
    let p2 := fun hu => cl303 hu p1
    let p3 := fun hu => cl187 hu a0
    let p4 := of_not_ne (fun hu => cl6 a1 p3 hu)
    let p5 := fun hu => cl191 p4 hu
    let p6 := of_not_ne (fun hu => cl54 p2 hu p5)
    let p7 := fun hu => cl307 p6 hu
    let p8 := fun hu => cl201 hu p1
    let p9 := fun hu => cl454 hu
    let p10 := of_not_ne (fun hu => cl10 p8 p9 hu)
    let p11 := fun hu => cl206 p10 hu
    cl162 a3 p7 p11
  have cl483 : col 19 = 1 → col 38 ≠ 0 → col 9 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl271 hu a0
    let p1 := of_not_ne (fun hu => cl38 hu p0 a2)
    let p2 := fun hu => cl273 p1 hu
    let p3 := fun hu => cl442 hu
    let p4 := fun hu => cl343 a0 hu
    let p5 := of_not_ne (fun hu => cl154 a1 p4 hu)
    let p6 := fun hu => cl392 hu p5
    cl122 p2 p3 p6
  have cl484 : col 40 = 2 → col 1 ≠ 1 → col 12 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl454 hu
    let p1 := fun hu => cl206 hu a0
    let p2 := of_not_ne (fun hu => cl10 hu p0 p1)
    let p3 := fun hu => cl201 p2 hu
    let p4 := fun hu => cl249 hu a2
    let p5 := fun hu => cl441 hu
    let p6 := of_not_ne (fun hu => cl30 p4 p5 hu)
    let p7 := fun hu => cl257 p6 hu
    let p8 := of_not_ne (fun hu => cl106 p3 hu p7)
    let p9 := fun hu => cl304 hu p8
    let p10 := fun hu => cl308 hu a0
    let p11 := of_not_ne (fun hu => cl54 hu p9 p10)
    let p12 := fun hu => cl189 hu p11
    let p13 := fun hu => cl258 hu a2
    let p14 := fun hu => cl265 hu p8
    let p15 := of_not_ne (fun hu => cl34 p13 p14 hu)
    let p16 := fun hu => cl188 hu p15
    cl6 p12 a1 p16
  have cl485 : col 23 = 1 → col 12 = 0 → col 40 ≠ 0 → col 10 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl193 hu a0
    let p1 := fun hu => cl484 hu p0 a1
    let p2 := of_not_ne (fun hu => cl162 a2 hu p1)
    let p3 := fun hu => cl415 hu p2
    let p4 := fun hu => cl280 hu a0
    let p5 := of_not_ne (fun hu => cl42 a3 p4 hu)
    let p6 := fun hu => cl284 p5 hu
    let p7 := of_not_ne (fun hu => cl150 hu p3 p6)
    let p8 := fun hu => cl195 hu p7
    let p9 := of_not_ne (fun hu => cl6 p8 p0 hu)
    let p10 := fun hu => cl258 hu a1
    let p11 := fun hu => cl249 hu a1
    let p12 := fun hu => cl441 hu
    let p13 := of_not_ne (fun hu => cl30 p11 p12 hu)
    let p14 := fun hu => cl257 p13 hu
    let p15 := fun hu => cl482 hu p8 p14 a2
    let p16 := of_not_ne (fun hu => cl34 p10 p15 hu)
    cl188 p9 p16
  have cl486 : col 12 ≠ 1 → col 40 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl481 hu a0 a1 a2)
    let p1 := fun hu => cl299 hu p0
    let p2 := of_not_ne (fun hu => cl50 hu a0 p1)
    let p3 := fun hu => cl258 hu p2
    let p4 := fun hu => cl285 hu a2
    let p5 := fun hu => cl485 hu p2 a1 p4
    let p6 := fun hu => cl338 p0 hu
    let p7 := of_not_ne (fun hu => cl94 hu p5 p6)
    let p8 := fun hu => cl192 hu p7
    let p9 := fun hu => cl249 hu p2
    let p10 := fun hu => cl441 hu
    let p11 := of_not_ne (fun hu => cl30 p9 p10 hu)
    let p12 := fun hu => cl257 p11 hu
    let p13 := fun hu => cl482 hu p8 p12 a1
    let p14 := of_not_ne (fun hu => cl34 p3 p13 hu)
    let p15 := fun hu => cl339 hu p7
    let p16 := fun hu => cl300 p2 hu
    let p17 := fun hu => cl269 hu p0
    let p18 := fun hu => cl483 hu p16 p17
    let p19 := of_not_ne (fun hu => cl78 p15 p18 hu)
    cl263 p14 p19
  have cl487 : col 23 = 0 → col 19 ≠ 2 → col 12 = 1 → col 0 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl339 hu a0
    let p1 := of_not_ne (fun hu => cl78 p0 hu a1)
    let p2 := fun hu => cl336 hu a0
    let p3 := fun hu => cl250 hu a2
    let p4 := fun hu => cl53 a2 hu
    let p5 := fun hu => cl434 hu p2 p3 p4
    let p6 := of_not_ne (fun hu => cl483 p1 hu p5)
    let p7 := fun hu => cl312 hu p6
    let p8 := fun hu => cl298 a2 hu
    let p9 := of_not_ne (fun hu => cl74 p2 p8 hu)
    let p10 := fun hu => cl311 hu p9
    let p11 := of_not_ne (fun hu => cl58 p7 hu p10)
    let p12 := fun hu => cl178 hu p11
    let p13 := fun hu => cl271 hu p1
    let p14 := of_not_ne (fun hu => cl38 hu p13 p5)
    let p15 := fun hu => cl273 p14 hu
    let p16 := fun hu => cl442 hu
    let p17 := of_not_ne (fun hu => cl122 p15 p16 hu)
    let p18 := fun hu => cl182 hu p17
    cl2 a3 p12 p18
  have cl488 : col 8 = 2 → col 1 ≠ 0 → col 12 = 1 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl298 a2 hu
    let p1 := fun hu => cl263 a0 hu
    let p2 := fun hu => cl183 hu a3
    let p3 := fun hu => cl487 hu p1 a2 p2
    let p4 := fun hu => cl188 hu a0
    let p5 := of_not_ne (fun hu => cl6 a1 hu p4)
    let p6 := fun hu => cl193 p5 hu
    let p7 := of_not_ne (fun hu => cl94 p3 p6 hu)
    let p8 := fun hu => cl338 hu p7
    let p9 := of_not_ne (fun hu => cl74 hu p0 p8)
    let p10 := fun hu => cl309 hu p9
    let p11 := fun hu => cl285 hu a3
    let p12 := fun hu => cl281 hu p7
    let p13 := of_not_ne (fun hu => cl42 p11 hu p12)
    let p14 := fun hu => cl277 p13 hu
    let p15 := of_not_ne (fun hu => cl58 p10 p14 hu)
    let p16 := fun hu => cl267 hu p9
    let p17 := fun hu => cl477 hu p1 p16
    let p18 := fun hu => cl301 a2 hu
    let p19 := of_not_ne (fun hu => cl154 p17 p18 hu)
    cl314 p15 p19
  have cl489 : col 38 = 2 → col 14 ≠ 0 → col 23 ≠ 0 → col 19 ≠ 0 → col 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl314 hu a0
    let p1 := of_not_ne (fun hu => cl58 a1 hu p0)
    let p2 := fun hu => cl277 hu p1
    let p3 := of_not_ne (fun hu => cl42 a4 p2 hu)
    let p4 := fun hu => cl344 hu a0
    let p5 := of_not_ne (fun hu => cl78 a3 hu p4)
    let p6 := fun hu => cl340 p5 hu
    let p7 := of_not_ne (fun hu => cl94 a2 p6 hu)
    cl281 p3 p7
  have cl490 : col 18 ≠ 2 → col 23 ≠ 0 → col 13 ≠ 1 → col 19 ≠ 0 → col 12 = 1 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl285 hu a5
    let p1 := fun hu => cl301 a4 hu
    let p2 := fun hu => cl298 a4 hu
    let p3 := of_not_ne (fun hu => cl74 hu p2 a0)
    let p4 := fun hu => cl309 hu p3
    let p5 := fun hu => cl489 hu p4 a1 a3 p0
    let p6 := of_not_ne (fun hu => cl154 hu p1 p5)
    let p7 := fun hu => cl267 hu p3
    let p8 := of_not_ne (fun hu => cl477 p6 hu p7)
    let p9 := fun hu => cl81 hu p8
    let p10 := of_not_ne (fun hu => cl450 hu p9 a0 a2 p5)
    let p11 := fun hu => cl280 hu p10
    let p12 := of_not_ne (fun hu => cl42 p0 p11 hu)
    let p13 := fun hu => cl183 hu a5
    let p14 := fun hu => cl390 hu p6
    let p15 := fun hu => cl442 hu
    let p16 := of_not_ne (fun hu => cl122 p14 p15 hu)
    let p17 := fun hu => cl182 hu p16
    let p18 := of_not_ne (fun hu => cl2 p13 hu p17)
    let p19 := fun hu => cl178 p18 hu
    let p20 := of_not_ne (fun hu => cl58 p4 p19 hu)
    cl278 p12 p20
  have cl491 : col 23 ≠ 0 → col 13 ≠ 1 → col 19 ≠ 0 → col 12 = 1 → col 42 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl183 hu a4
    let p1 := fun hu => cl301 a3 hu
    let p2 := of_not_ne (fun hu => cl490 hu a0 a1 a2 a3 a4)
    let p3 := fun hu => cl338 p2 hu
    let p4 := of_not_ne (fun hu => cl94 a0 hu p3)
    let p5 := fun hu => cl340 hu p4
    let p6 := of_not_ne (fun hu => cl78 a2 p5 hu)
    let p7 := fun hu => cl344 p6 hu
    let p8 := of_not_ne (fun hu => cl154 hu p1 p7)
    let p9 := fun hu => cl312 hu p8
    let p10 := fun hu => cl311 hu p2
    let p11 := of_not_ne (fun hu => cl58 p9 hu p10)
    let p12 := fun hu => cl178 hu p11
    let p13 := fun hu => cl390 hu p8
    let p14 := fun hu => cl442 hu
    let p15 := of_not_ne (fun hu => cl122 p13 p14 hu)
    let p16 := fun hu => cl182 hu p15
    cl2 p0 p12 p16
  have cl492 : col 23 = 0 → col 12 = 1 → col 0 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl301 a1 hu
    let p1 := of_not_ne (fun hu => cl487 a0 hu a1 a2)
    let p2 := fun hu => cl344 p1 hu
    let p3 := of_not_ne (fun hu => cl154 hu p0 p2)
    let p4 := fun hu => cl312 hu p3
    let p5 := fun hu => cl336 hu a0
    let p6 := fun hu => cl298 a1 hu
    let p7 := of_not_ne (fun hu => cl74 p5 p6 hu)
    let p8 := fun hu => cl311 hu p7
    let p9 := of_not_ne (fun hu => cl58 p4 hu p8)
    let p10 := fun hu => cl178 hu p9
    let p11 := fun hu => cl390 hu p3
    let p12 := fun hu => cl442 hu
    let p13 := of_not_ne (fun hu => cl122 p11 p12 hu)
    let p14 := fun hu => cl182 hu p13
    cl2 a2 p10 p14
  have cl493 : col 13 = 1 → col 26 ≠ 2 → col 40 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl304 a0 hu
    let p1 := of_not_ne (fun hu => cl106 hu p0 a1)
    let p2 := fun hu => cl201 hu p1
    let p3 := fun hu => cl454 hu
    let p4 := fun hu => cl307 a0 hu
    let p5 := of_not_ne (fun hu => cl162 a2 p4 hu)
    let p6 := fun hu => cl206 hu p5
    cl10 p2 p3 p6
  have cl494 : col 13 ≠ 1 → col 40 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl285 hu a2
    let p1 := of_not_ne (fun hu => cl486 hu a1 a2)
    let p2 := fun hu => cl183 hu a2
    let p3 := fun hu => cl492 hu p1 p2
    let p4 := of_not_ne (fun hu => cl491 p3 a0 hu p1 a2)
    let p5 := fun hu => cl261 hu p4
    let p6 := fun hu => cl259 hu p1
    let p7 := of_not_ne (fun hu => cl34 p5 p6 hu)
    let p8 := of_not_ne (fun hu => cl488 p7 hu p1 a2)
    let p9 := fun hu => cl195 p8 hu
    let p10 := fun hu => cl189 p8 hu
    let p11 := of_not_ne (fun hu => cl54 p10 a0 hu)
    let p12 := fun hu => cl308 p11 hu
    let p13 := of_not_ne (fun hu => cl162 a1 hu p12)
    let p14 := fun hu => cl415 hu p13
    let p15 := of_not_ne (fun hu => cl150 p9 p14 hu)
    let p16 := fun hu => cl284 hu p15
    let p17 := of_not_ne (fun hu => cl42 p0 hu p16)
    let p18 := fun hu => cl277 p17 hu
    let p19 := fun hu => cl79 p4 hu
    let p20 := of_not_ne (fun hu => cl451 p1 p5 p19 hu)
    let p21 := fun hu => cl314 hu p20
    let p22 := of_not_ne (fun hu => cl58 hu p18 p21)
    let p23 := fun hu => cl309 p22 hu
    let p24 := fun hu => cl298 p1 hu
    let p25 := fun hu => cl280 p17 hu
    let p26 := of_not_ne (fun hu => cl94 p3 p25 hu)
    let p27 := fun hu => cl338 hu p26
    cl74 p23 p24 p27
  have cl495 : col 40 ≠ 0 → col 42 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl183 hu a1
    let p1 := of_not_ne (fun hu => cl486 hu a0 a1)
    let p2 := fun hu => cl301 p1 hu
    let p3 := fun hu => cl259 hu p1
    let p4 := of_not_ne (fun hu => cl494 hu a0 a1)
    let p5 := of_not_ne (fun hu => cl493 p4 hu a0)
    let p6 := fun hu => cl266 hu p5
    let p7 := of_not_ne (fun hu => cl34 hu p3 p6)
    let p8 := fun hu => cl261 p7 hu
    let p9 := fun hu => cl492 hu p1 p0
    let p10 := fun hu => cl186 hu p7
    let p11 := fun hu => cl190 hu p4
    let p12 := of_not_ne (fun hu => cl6 p10 p11 hu)
    let p13 := fun hu => cl194 p12 hu
    let p14 := of_not_ne (fun hu => cl94 p9 hu p13)
    let p15 := fun hu => cl340 hu p14
    let p16 := of_not_ne (fun hu => cl78 p8 p15 hu)
    let p17 := fun hu => cl344 p16 hu
    let p18 := of_not_ne (fun hu => cl154 hu p2 p17)
    let p19 := fun hu => cl312 hu p18
    let p20 := fun hu => cl285 hu a1
    let p21 := fun hu => cl280 hu p14
    let p22 := of_not_ne (fun hu => cl42 p20 p21 hu)
    let p23 := fun hu => cl278 p22 hu
    let p24 := of_not_ne (fun hu => cl58 p19 hu p23)
    let p25 := fun hu => cl178 hu p24
    let p26 := fun hu => cl390 hu p18
    let p27 := fun hu => cl442 hu
    let p28 := of_not_ne (fun hu => cl122 p26 p27 hu)
    let p29 := fun hu => cl182 hu p28
    cl2 p0 p25 p29
  have cl496 : col 42 = 0 → col 5 = 2 → col 24 ≠ 0 → col 41 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl243 hu a0
    let p1 := of_not_ne (fun hu => cl495 hu a0)
    let p2 := fun hu => cl417 p1 hu
    let p3 := of_not_ne (fun hu => cl166 p2 hu a3)
    let p4 := fun hu => cl373 hu p3
    let p5 := of_not_ne (fun hu => cl98 a2 p4 hu)
    let p6 := fun hu => cl242 hu p5
    let p7 := of_not_ne (fun hu => cl26 p0 hu p6)
    let p8 := fun hu => cl411 hu a0
    let p9 := fun hu => cl236 a1 hu
    let p10 := of_not_ne (fun hu => cl142 p8 hu p9)
    let p11 := fun hu => cl388 hu p10
    let p12 := fun hu => cl463 hu p11 a2 p6
    let p13 := fun hu => cl227 a1 hu
    let p14 := of_not_ne (fun hu => cl70 p12 hu p13)
    cl238 p7 p14
  have cl497 : col 5 = 2 → col 39 = 0 → col 41 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl369 hu a1
    let p1 := fun hu => cl496 hu a0 p0 a2
    let p2 := fun hu => cl475 hu
    let p3 := of_not_ne (fun hu => cl170 p1 hu p2)
    let p4 := fun hu => cl412 hu p3
    let p5 := fun hu => cl236 a0 hu
    let p6 := of_not_ne (fun hu => cl142 hu p4 p5)
    let p7 := fun hu => cl387 hu p6
    let p8 := fun hu => cl378 hu a1
    let p9 := fun hu => cl382 hu p3
    let p10 := of_not_ne (fun hu => cl102 p8 p9 hu)
    let p11 := fun hu => cl377 p10 hu
    let p12 := of_not_ne (fun hu => cl118 p7 hu p11)
    let p13 := fun hu => cl334 hu p12
    let p14 := fun hu => cl227 a0 hu
    let p15 := of_not_ne (fun hu => cl70 hu p13 p14)
    let p16 := fun hu => cl237 hu p15
    let p17 := fun hu => cl244 hu p3
    let p18 := fun hu => cl367 hu p12
    let p19 := of_not_ne (fun hu => cl98 p0 p18 hu)
    let p20 := fun hu => cl242 hu p19
    cl26 p16 p17 p20
  have cl498 : col 39 = 0 → col 31 = 2 → col 27 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl229 hu a2
    let p1 := fun hu => cl401 a1 hu
    let p2 := fun hu => cl497 hu a0 p1
    let p3 := of_not_ne (fun hu => cl22 hu p0 p2)
    let p4 := fun hu => cl231 p3 hu
    let p5 := fun hu => cl395 a1 hu
    let p6 := of_not_ne (fun hu => cl130 p4 hu p5)
    let p7 := fun hu => cl403 p6 hu
    let p8 := fun hu => cl475 hu
    let p9 := of_not_ne (fun hu => cl170 hu p7 p8)
    let p10 := fun hu => cl243 hu p9
    let p11 := fun hu => cl225 p3 hu
    let p12 := fun hu => cl348 hu p9
    let p13 := fun hu => cl346 hu a2
    let p14 := of_not_ne (fun hu => cl82 p12 p13 hu)
    let p15 := fun hu => cl332 hu p14
    let p16 := of_not_ne (fun hu => cl70 p11 hu p15)
    let p17 := fun hu => cl238 hu p16
    let p18 := of_not_ne (fun hu => cl26 p10 p17 hu)
    let p19 := fun hu => cl369 hu a0
    let p20 := of_not_ne (fun hu => cl495 hu p9)
    let p21 := fun hu => cl417 p20 hu
    let p22 := of_not_ne (fun hu => cl166 p21 hu p1)
    let p23 := fun hu => cl373 hu p22
    let p24 := of_not_ne (fun hu => cl98 p19 p23 hu)
    cl242 p18 p24
  have cl499 : col 17 = 1 → col 29 ≠ 2 → col 6 ≠ 0 → col 24 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl334 a0 hu
    let p1 := of_not_ne (fun hu => cl118 hu p0 a1)
    let p2 := fun hu => cl366 hu p1
    let p3 := fun hu => cl238 hu a0
    let p4 := of_not_ne (fun hu => cl26 a2 p3 hu)
    let p5 := fun hu => cl242 p4 hu
    cl98 p2 a3 p5
  have cl500 : col 42 = 0 → col 39 = 1 → col 27 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl411 hu a0
    let p1 := fun hu => cl381 hu a0
    let p2 := fun hu => cl379 hu a1
    let p3 := of_not_ne (fun hu => cl102 p1 p2 hu)
    let p4 := fun hu => cl377 p3 hu
    let p5 := fun hu => cl243 hu a0
    let p6 := fun hu => cl370 hu a1
    let p7 := fun hu => cl499 hu p4 p5 p6
    let p8 := fun hu => cl348 hu a0
    let p9 := fun hu => cl346 hu a2
    let p10 := of_not_ne (fun hu => cl82 p8 p9 hu)
    let p11 := fun hu => cl332 hu p10
    let p12 := of_not_ne (fun hu => cl70 hu p7 p11)
    let p13 := fun hu => cl333 p12 hu
    let p14 := of_not_ne (fun hu => cl118 p13 hu p4)
    let p15 := fun hu => cl388 p14 hu
    let p16 := fun hu => cl225 hu p12
    let p17 := fun hu => cl229 hu a2
    let p18 := of_not_ne (fun hu => cl22 p16 p17 hu)
    let p19 := fun hu => cl236 p18 hu
    cl142 p0 p15 p19
  have cl501 : col 8 ≠ 0 → col 12 = 1 → col 23 ≠ 0 → col 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl301 a1 hu
    let p1 := of_not_ne (fun hu => cl154 hu p0 a3)
    let p2 := of_not_ne (fun hu => cl451 a1 a0 hu a3)
    let p3 := fun hu => cl81 p2 hu
    let p4 := of_not_ne (fun hu => cl477 p1 p3 hu)
    let p5 := fun hu => cl267 p4 hu
    let p6 := fun hu => cl298 a1 hu
    let p7 := fun hu => cl340 p2 hu
    let p8 := of_not_ne (fun hu => cl94 a2 p7 hu)
    let p9 := fun hu => cl338 hu p8
    cl74 p5 p6 p9
  have cl502 : col 12 = 1 → col 23 ≠ 0 → col 38 ≠ 2 → col 26 ≠ 2 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl301 a0 hu
    let p1 := of_not_ne (fun hu => cl154 hu p0 a2)
    let p2 := of_not_ne (fun hu => cl501 hu a0 a1 a2)
    let p3 := fun hu => cl186 hu p2
    let p4 := fun hu => cl264 p2 hu
    let p5 := of_not_ne (fun hu => cl106 p4 hu a3)
    let p6 := fun hu => cl304 hu p5
    let p7 := of_not_ne (fun hu => cl54 a4 p6 hu)
    let p8 := fun hu => cl191 hu p7
    let p9 := of_not_ne (fun hu => cl6 p3 hu p8)
    let p10 := fun hu => cl193 p9 hu
    let p11 := of_not_ne (fun hu => cl94 a1 p10 hu)
    let p12 := fun hu => cl341 hu p11
    let p13 := of_not_ne (fun hu => cl477 p1 p12 hu)
    let p14 := fun hu => cl298 a0 hu
    let p15 := fun hu => cl338 hu p11
    let p16 := of_not_ne (fun hu => cl74 hu p14 p15)
    cl267 p13 p16
  have cl503 : col 8 = 0 → col 12 ≠ 1 → col 9 ≠ 2 → col 26 ≠ 2 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl186 hu a0
    let p1 := fun hu => cl264 a0 hu
    let p2 := of_not_ne (fun hu => cl106 p1 hu a3)
    let p3 := fun hu => cl304 hu p2
    let p4 := of_not_ne (fun hu => cl54 a4 p3 hu)
    let p5 := fun hu => cl191 hu p4
    let p6 := of_not_ne (fun hu => cl6 p0 hu p5)
    let p7 := fun hu => cl193 p6 hu
    let p8 := fun hu => cl441 hu
    let p9 := fun hu => cl258 a0 hu
    let p10 := of_not_ne (fun hu => cl50 p9 a1 hu)
    let p11 := fun hu => cl251 hu p10
    let p12 := of_not_ne (fun hu => cl30 hu p8 p11)
    let p13 := fun hu => cl246 p12 hu
    let p14 := of_not_ne (fun hu => cl38 p13 hu a2)
    let p15 := fun hu => cl271 p14 hu
    let p16 := fun hu => cl299 p10 hu
    cl449 a1 p7 p3 p15 p16
  have cl504 : col 19 = 1 → col 8 ≠ 0 → col 12 ≠ 1 → col 9 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => cl483 a0 hu a3)
    let p1 := fun hu => cl300 hu p0
    let p2 := fun hu => cl262 hu a0
    let p3 := of_not_ne (fun hu => cl34 a1 p2 hu)
    let p4 := fun hu => cl260 p3 hu
    cl50 p1 a2 p4
  have cl505 : col 19 = 2 → col 8 ≠ 0 → col 12 ≠ 1 → col 23 ≠ 0 → col 38 ≠ 2 → col 14 ≠ 0 → col 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => cl263 hu a0
    let p1 := of_not_ne (fun hu => cl34 a1 hu p0)
    let p2 := fun hu => cl265 p1 hu
    let p3 := of_not_ne (fun hu => cl106 hu p2 a6)
    let p4 := fun hu => cl255 hu p3
    let p5 := fun hu => cl441 hu
    let p6 := of_not_ne (fun hu => cl30 p4 p5 hu)
    let p7 := fun hu => cl251 p6 hu
    let p8 := of_not_ne (fun hu => cl50 hu a2 p7)
    let p9 := fun hu => cl300 p8 hu
    let p10 := of_not_ne (fun hu => cl154 p9 hu a4)
    let p11 := fun hu => cl313 hu p10
    let p12 := fun hu => cl297 p8 hu
    let p13 := fun hu => cl341 a0 hu
    let p14 := of_not_ne (fun hu => cl94 a3 hu p13)
    let p15 := fun hu => cl337 hu p14
    let p16 := of_not_ne (fun hu => cl74 p12 p15 hu)
    let p17 := fun hu => cl311 hu p16
    cl58 a5 p11 p17
  have cl506 : col 23 ≠ 0 → col 38 ≠ 2 → col 9 ≠ 2 → col 14 ≠ 0 → col 26 ≠ 2 → col 13 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => cl441 hu
    let p1 := fun hu => cl502 hu a0 a1 a4 a5
    let p2 := fun hu => cl503 hu p1 a2 a4 a5
    let p3 := fun hu => cl504 hu p2 p1 a2
    let p4 := fun hu => cl505 hu p2 p1 a0 a1 a3 a4
    let p5 := of_not_ne (fun hu => cl78 hu p3 p4)
    let p6 := fun hu => cl270 hu p5
    let p7 := of_not_ne (fun hu => cl38 p6 hu a2)
    let p8 := fun hu => cl268 p7 hu
    let p9 := fun hu => cl342 p5 hu
    let p10 := of_not_ne (fun hu => cl154 p9 hu a1)
    let p11 := fun hu => cl313 hu p10
    let p12 := of_not_ne (fun hu => cl58 a3 p11 hu)
    let p13 := fun hu => cl311 p12 hu
    let p14 := of_not_ne (fun hu => cl74 hu p8 p13)
    let p15 := fun hu => cl297 hu p14
    let p16 := of_not_ne (fun hu => cl50 p15 p1 hu)
    let p17 := fun hu => cl251 hu p16
    let p18 := of_not_ne (fun hu => cl30 hu p0 p17)
    let p19 := fun hu => cl255 p18 hu
    let p20 := fun hu => cl260 hu p16
    let p21 := of_not_ne (fun hu => cl34 p2 hu p20)
    let p22 := fun hu => cl265 p21 hu
    cl106 p19 p22 a4
  have cl507 : col 40 = 0 → col 42 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl184 hu a1
    let p1 := fun hu => cl210 hu a0
    let p2 := fun hu => cl424 hu
    let p3 := of_not_ne (fun hu => cl14 p1 p2 hu)
    let p4 := fun hu => cl176 hu p3
    let p5 := of_not_ne (fun hu => cl2 hu p0 p4)
    let p6 := fun hu => cl177 p5 hu
    let p7 := fun hu => cl180 p5 hu
    let p8 := fun hu => cl442 hu
    let p9 := of_not_ne (fun hu => cl122 p7 p8 hu)
    let p10 := fun hu => cl392 p9 hu
    let p11 := fun hu => cl275 hu p9
    let p12 := fun hu => cl204 hu a0
    let p13 := fun hu => cl454 hu
    let p14 := of_not_ne (fun hu => cl10 p12 p13 hu)
    let p15 := fun hu => cl203 p14 hu
    let p16 := fun hu => cl306 hu a0
    let p17 := of_not_ne (fun hu => cl506 hu p10 p11 p6 p15 p16)
    let p18 := fun hu => cl279 hu p17
    let p19 := fun hu => cl286 hu a1
    let p20 := of_not_ne (fun hu => cl42 p18 p19 hu)
    let p21 := fun hu => cl278 p20 hu
    let p22 := of_not_ne (fun hu => cl58 p6 hu p21)
    let p23 := fun hu => cl313 p22 hu
    let p24 := of_not_ne (fun hu => cl154 hu p23 p10)
    let p25 := fun hu => cl300 hu p24
    let p26 := fun hu => cl336 hu p17
    let p27 := fun hu => cl310 p22 hu
    let p28 := of_not_ne (fun hu => cl74 p26 p27 hu)
    let p29 := fun hu => cl299 hu p28
    let p30 := of_not_ne (fun hu => cl50 p25 hu p29)
    let p31 := fun hu => cl259 hu p30
    let p32 := fun hu => cl192 hu p17
    let p33 := fun hu => cl414 hu a0
    let p34 := fun hu => cl284 p20 hu
    let p35 := of_not_ne (fun hu => cl150 p33 hu p34)
    let p36 := fun hu => cl196 hu p35
    let p37 := of_not_ne (fun hu => cl6 p32 p36 hu)
    let p38 := fun hu => cl188 p37 hu
    let p39 := of_not_ne (fun hu => cl34 hu p31 p38)
    let p40 := fun hu => cl191 p37 hu
    let p41 := of_not_ne (fun hu => cl54 p16 hu p40)
    let p42 := fun hu => cl304 p41 hu
    let p43 := of_not_ne (fun hu => cl106 hu p42 p15)
    cl264 p39 p43
  have cl508 : col 23 = 0 → col 38 ≠ 0 → col 40 = 2 → col 40 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl424 hu
    let p1 := fun hu => cl212 hu a2
    let p2 := of_not_ne (fun hu => cl14 hu p0 p1)
    let p3 := fun hu => cl174 hu p2
    let p4 := fun hu => cl492 a0 hu p3
    let p5 := fun hu => cl95 a0 hu
    let p6 := fun hu => cl279 hu a0
    let p7 := of_not_ne (fun hu => cl480 p5 hu p6 p4 a3)
    let p8 := fun hu => cl299 hu p7
    let p9 := of_not_ne (fun hu => cl50 hu p4 p8)
    let p10 := of_not_ne (fun hu => cl484 a2 hu p9)
    let p11 := fun hu => cl258 hu p9
    let p12 := fun hu => cl339 hu a0
    let p13 := fun hu => cl269 hu p7
    let p14 := fun hu => cl483 hu a1 p13
    let p15 := of_not_ne (fun hu => cl78 p12 p14 hu)
    let p16 := fun hu => cl263 hu p15
    let p17 := of_not_ne (fun hu => cl34 p11 hu p16)
    cl187 p10 p17
  have cl509 : col 12 ≠ 2 → col 12 ≠ 1 → col 23 ≠ 0 → col 38 ≠ 0 → col 40 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl50 hu a1 a0)
    let p1 := of_not_ne (fun hu => cl484 a4 hu p0)
    let p2 := fun hu => cl193 p1 hu
    let p3 := fun hu => cl190 p1 hu
    let p4 := fun hu => cl249 hu p0
    let p5 := fun hu => cl441 hu
    let p6 := of_not_ne (fun hu => cl30 p4 p5 hu)
    let p7 := fun hu => cl248 p6 hu
    let p8 := fun hu => cl483 hu a3 p7
    let p9 := of_not_ne (fun hu => cl94 a2 p2 hu)
    let p10 := fun hu => cl338 hu p9
    cl449 a1 p2 p3 p8 p10
  have cl510 : col 12 ≠ 1 → col 38 ≠ 0 → col 14 ≠ 2 → col 40 = 2 → col 40 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl508 hu a1 a3 a4
    let p1 := of_not_ne (fun hu => cl509 hu a0 p0 a1 a3)
    let p2 := fun hu => cl302 p1 hu
    let p3 := of_not_ne (fun hu => cl154 a1 hu p2)
    let p4 := fun hu => cl313 hu p3
    let p5 := of_not_ne (fun hu => cl58 hu p4 a2)
    let p6 := fun hu => cl309 p5 hu
    let p7 := fun hu => cl299 p1 hu
    let p8 := of_not_ne (fun hu => cl74 p6 hu p7)
    let p9 := fun hu => cl276 hu p5
    let p10 := of_not_ne (fun hu => cl480 hu p7 p9 a0 a4)
    cl337 p8 p10
  have cl511 : col 23 = 1 → col 19 ≠ 2 → col 8 ≠ 1 → col 13 ≠ 2 → col 40 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => cl193 hu a0
    let p1 := fun hu => cl340 hu a0
    let p2 := of_not_ne (fun hu => cl78 hu p1 a1)
    let p3 := fun hu => cl261 hu p2
    let p4 := of_not_ne (fun hu => cl34 p3 a2 hu)
    let p5 := fun hu => cl188 hu p4
    let p6 := of_not_ne (fun hu => cl6 hu p0 p5)
    let p7 := fun hu => cl266 p4 hu
    let p8 := fun hu => cl493 hu p7 a4
    let p9 := of_not_ne (fun hu => cl54 hu p8 a3)
    cl189 p6 p9
  have cl512 : col 40 = 2 → col 42 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl286 hu a1
    let p1 := fun hu => cl442 hu
    let p2 := fun hu => cl424 hu
    let p3 := fun hu => cl212 hu a0
    let p4 := of_not_ne (fun hu => cl14 hu p2 p3)
    let p5 := fun hu => cl174 hu p4
    let p6 := fun hu => cl184 hu a1
    let p7 := of_not_ne (fun hu => cl2 p5 p6 hu)
    let p8 := fun hu => cl182 p7 hu
    let p9 := of_not_ne (fun hu => cl122 hu p1 p8)
    let p10 := fun hu => cl390 p9 hu
    let p11 := fun hu => cl164 hu a0
    let p12 := fun hu => cl508 hu p10 a0 p11
    let p13 := fun hu => cl179 p7 hu
    let p14 := of_not_ne (fun hu => cl510 hu p10 p13 a0 p11)
    let p15 := fun hu => cl301 p14 hu
    let p16 := of_not_ne (fun hu => cl154 p10 p15 hu)
    let p17 := fun hu => cl344 hu p16
    let p18 := fun hu => cl259 hu p14
    let p19 := fun hu => cl308 hu a0
    let p20 := fun hu => cl511 hu p17 p18 p19 p11
    let p21 := of_not_ne (fun hu => cl94 p12 p20 hu)
    let p22 := fun hu => cl281 hu p21
    let p23 := of_not_ne (fun hu => cl42 hu p0 p22)
    let p24 := fun hu => cl282 p23 hu
    let p25 := fun hu => cl416 hu a0
    let p26 := of_not_ne (fun hu => cl150 p24 hu p25)
    let p27 := fun hu => cl196 hu p26
    let p28 := fun hu => cl194 hu p21
    let p29 := of_not_ne (fun hu => cl6 hu p27 p28)
    let p30 := fun hu => cl189 p29 hu
    let p31 := of_not_ne (fun hu => cl54 p30 hu p19)
    let p32 := fun hu => cl186 p29 hu
    let p33 := of_not_ne (fun hu => cl34 p32 p18 hu)
    let p34 := fun hu => cl266 p33 hu
    cl493 p31 p34 p11
  have cl513 : col 31 = 2 → col 27 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl498 hu a0 a1
    let p1 := fun hu => cl398 a0 hu
    let p2 := of_not_ne (fun hu => cl158 p0 hu p1)
    let p3 := fun hu => cl500 hu p2 a1
    let p4 := fun hu => cl475 hu
    let p5 := of_not_ne (fun hu => cl170 p3 hu p4)
    let p6 := fun hu => cl244 hu p5
    let p7 := fun hu => cl507 hu p5
    let p8 := fun hu => cl512 hu p5
    let p9 := of_not_ne (fun hu => cl162 p7 hu p8)
    let p10 := fun hu => cl418 p9 hu
    let p11 := fun hu => cl401 a0 hu
    let p12 := of_not_ne (fun hu => cl166 hu p10 p11)
    let p13 := fun hu => cl372 hu p12
    let p14 := fun hu => cl370 hu p2
    let p15 := of_not_ne (fun hu => cl98 p13 p14 hu)
    let p16 := fun hu => cl242 hu p15
    let p17 := of_not_ne (fun hu => cl26 hu p6 p16)
    let p18 := fun hu => cl237 p17 hu
    let p19 := fun hu => cl412 hu p5
    let p20 := fun hu => cl403 hu p5
    let p21 := fun hu => cl395 a0 hu
    let p22 := of_not_ne (fun hu => cl130 hu p20 p21)
    let p23 := fun hu => cl231 hu p22
    let p24 := fun hu => cl229 hu a1
    let p25 := of_not_ne (fun hu => cl22 p23 p24 hu)
    let p26 := fun hu => cl236 p25 hu
    let p27 := of_not_ne (fun hu => cl142 hu p19 p26)
    let p28 := fun hu => cl387 hu p27
    let p29 := fun hu => cl368 p15 hu
    let p30 := of_not_ne (fun hu => cl118 p28 hu p29)
    let p31 := fun hu => cl334 hu p30
    let p32 := fun hu => cl227 p25 hu
    cl70 p18 p31 p32
  have cl514 : col 24 ≠ 1 → col 29 ≠ 2 → col 24 ≠ 2 → col 17 ≠ 0 → col 6 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => cl98 hu a0 a2)
    let p1 := fun hu => cl240 hu p0
    let p2 := of_not_ne (fun hu => cl26 p1 a4 hu)
    let p3 := fun hu => cl499 hu a1 p1 a0
    let p4 := of_not_ne (fun hu => cl70 a3 p3 hu)
    cl239 p2 p4
  have cl515 : col 40 ≠ 0 → col 27 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl229 hu a1
    let p1 := fun hu => cl385 a1 hu
    let p2 := fun hu => cl513 hu a1
    let p3 := of_not_ne (fun hu => cl126 hu p1 p2)
    let p4 := fun hu => cl393 p3 hu
    let p5 := fun hu => cl495 a0 hu
    let p6 := fun hu => cl475 hu
    let p7 := of_not_ne (fun hu => cl170 p5 hu p6)
    let p8 := fun hu => cl403 hu p7
    let p9 := of_not_ne (fun hu => cl130 p4 p8 hu)
    let p10 := fun hu => cl233 hu p9
    let p11 := of_not_ne (fun hu => cl22 hu p0 p10)
    let p12 := fun hu => cl234 p11 hu
    let p13 := fun hu => cl412 hu p7
    let p14 := of_not_ne (fun hu => cl142 p12 p13 hu)
    let p15 := fun hu => cl389 hu p14
    let p16 := fun hu => cl399 p3 hu
    let p17 := fun hu => cl512 hu p7
    let p18 := of_not_ne (fun hu => cl162 a0 hu p17)
    let p19 := fun hu => cl418 p18 hu
    let p20 := of_not_ne (fun hu => cl166 p16 p19 hu)
    let p21 := fun hu => cl374 hu p20
    let p22 := fun hu => cl225 p11 hu
    let p23 := fun hu => cl244 hu p7
    let p24 := of_not_ne (fun hu => cl514 hu p15 p21 p22 p23)
    let p25 := fun hu => cl367 p24 hu
    let p26 := of_not_ne (fun hu => cl118 hu p25 p15)
    let p27 := fun hu => cl375 hu p26
    let p28 := fun hu => cl382 hu p7
    let p29 := fun hu => cl396 p3 hu
    let p30 := fun hu => cl370 p24 hu
    let p31 := of_not_ne (fun hu => cl158 p29 p30 hu)
    let p32 := fun hu => cl380 hu p31
    cl102 p27 p28 p32
  have cl516 : col 27 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl515 hu a0)
    let p1 := fun hu => cl507 p0 hu
    let p2 := fun hu => cl475 hu
    let p3 := of_not_ne (fun hu => cl170 hu p1 p2)
    let p4 := fun hu => cl357 hu p3
    let p5 := fun hu => cl352 hu a0
    let p6 := of_not_ne (fun hu => cl86 p4 p5 hu)
    let p7 := fun hu => cl385 a0 hu
    let p8 := fun hu => cl513 hu a0
    let p9 := of_not_ne (fun hu => cl126 hu p7 p8)
    let p10 := fun hu => cl396 p9 hu
    let p11 := fun hu => cl500 p3 hu a0
    let p12 := of_not_ne (fun hu => cl158 p10 p11 hu)
    cl356 p6 p12
  have cl517 : col 24 = 1 → col 17 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl402 hu a2
    let p1 := fun hu => cl516 hu
    let p2 := fun hu => cl348 hu a2
    let p3 := fun hu => cl243 hu a2
    let p4 := fun hu => cl241 hu a0
    let p5 := of_not_ne (fun hu => cl26 p3 p4 hu)
    let p6 := fun hu => cl239 p5 hu
    let p7 := of_not_ne (fun hu => cl70 a1 hu p6)
    let p8 := fun hu => cl331 p7 hu
    let p9 := of_not_ne (fun hu => cl82 p2 p8 hu)
    let p10 := fun hu => cl347 p9 hu
    let p11 := of_not_ne (fun hu => cl110 hu p1 p10)
    let p12 := fun hu => cl384 p11 hu
    let p13 := of_not_ne (fun hu => cl495 hu a2)
    let p14 := fun hu => cl417 p13 hu
    let p15 := fun hu => cl373 a0 hu
    let p16 := of_not_ne (fun hu => cl166 p14 p15 hu)
    let p17 := fun hu => cl401 hu p16
    let p18 := of_not_ne (fun hu => cl126 p12 hu p17)
    let p19 := fun hu => cl394 p18 hu
    let p20 := fun hu => cl228 hu p11
    let p21 := fun hu => cl226 hu p7
    let p22 := of_not_ne (fun hu => cl22 p20 p21 hu)
    let p23 := fun hu => cl233 p22 hu
    cl130 p0 p19 p23
  have cl518 : col 6 ≠ 1 → col 5 ≠ 0 → col 17 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl516 hu
    let p1 := fun hu => cl243 hu a3
    let p2 := of_not_ne (fun hu => cl26 p1 a0 hu)
    let p3 := fun hu => cl239 p2 hu
    let p4 := of_not_ne (fun hu => cl70 a2 hu p3)
    let p5 := fun hu => cl226 hu p4
    let p6 := of_not_ne (fun hu => cl22 a1 p5 hu)
    let p7 := fun hu => cl230 p6 hu
    let p8 := of_not_ne (fun hu => cl110 hu p0 p7)
    let p9 := fun hu => cl384 p8 hu
    let p10 := fun hu => cl402 hu a3
    let p11 := fun hu => cl233 p6 hu
    let p12 := of_not_ne (fun hu => cl130 p10 hu p11)
    let p13 := fun hu => cl394 hu p12
    let p14 := fun hu => cl517 hu a2 a3
    let p15 := fun hu => cl242 p2 hu
    let p16 := of_not_ne (fun hu => cl98 hu p14 p15)
    let p17 := fun hu => cl369 p16 hu
    let p18 := fun hu => cl381 hu a3
    let p19 := of_not_ne (fun hu => cl514 p14 hu p15 a2 a0)
    let p20 := fun hu => cl377 hu p19
    let p21 := of_not_ne (fun hu => cl102 p18 hu p20)
    let p22 := fun hu => cl379 p21 hu
    let p23 := of_not_ne (fun hu => cl158 p17 p22 hu)
    let p24 := fun hu => cl398 hu p23
    cl126 p9 p13 p24
  have cl519 : col 31 = 1 → col 29 ≠ 2 → col 24 ≠ 1 → col 42 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => cl381 hu a3
    let p1 := of_not_ne (fun hu => cl495 hu a3)
    let p2 := fun hu => cl417 p1 hu
    let p3 := fun hu => cl400 a0 hu
    let p4 := of_not_ne (fun hu => cl166 p2 p3 hu)
    let p5 := fun hu => cl374 hu p4
    let p6 := of_not_ne (fun hu => cl98 hu a2 p5)
    let p7 := fun hu => cl366 p6 hu
    let p8 := of_not_ne (fun hu => cl118 p7 hu a1)
    let p9 := fun hu => cl376 hu p8
    let p10 := fun hu => cl369 p6 hu
    let p11 := fun hu => cl397 a0 hu
    let p12 := of_not_ne (fun hu => cl158 p10 p11 hu)
    let p13 := fun hu => cl380 hu p12
    cl102 p0 p9 p13
  have cl520 : col 5 ≠ 0 → col 17 ≠ 0 → col 42 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl517 hu a1 a2
    let p1 := of_not_ne (fun hu => cl518 hu a0 a1 a2)
    let p2 := fun hu => cl238 p1 hu
    let p3 := of_not_ne (fun hu => cl70 a1 p2 hu)
    let p4 := fun hu => cl335 p3 hu
    let p5 := fun hu => cl519 hu p4 p0 a2
    let p6 := fun hu => cl402 hu a2
    let p7 := fun hu => cl227 hu p3
    let p8 := of_not_ne (fun hu => cl22 a0 hu p7)
    let p9 := fun hu => cl232 p8 hu
    let p10 := of_not_ne (fun hu => cl130 p6 p9 hu)
    let p11 := fun hu => cl395 hu p10
    let p12 := of_not_ne (fun hu => cl126 hu p5 p11)
    let p13 := fun hu => cl396 p12 hu
    let p14 := fun hu => cl357 hu a2
    let p15 := fun hu => cl384 hu p12
    let p16 := fun hu => cl516 hu
    let p17 := of_not_ne (fun hu => cl110 p15 p16 hu)
    let p18 := fun hu => cl353 hu p17
    let p19 := of_not_ne (fun hu => cl86 p14 hu p18)
    let p20 := fun hu => cl355 p19 hu
    let p21 := of_not_ne (fun hu => cl158 p13 p20 hu)
    let p22 := fun hu => cl371 hu p21
    let p23 := of_not_ne (fun hu => cl98 hu p0 p22)
    let p24 := fun hu => cl366 p23 hu
    let p25 := fun hu => cl381 hu a2
    let p26 := fun hu => cl380 hu p21
    let p27 := of_not_ne (fun hu => cl102 p25 hu p26)
    let p28 := fun hu => cl376 p27 hu
    cl118 p24 p28 p4
  have cl521 : col 17 ≠ 0 → col 42 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl517 hu a0 a1
    let p1 := fun hu => cl348 hu a1
    let p2 := of_not_ne (fun hu => cl520 hu a0 a1)
    let p3 := fun hu => cl228 p2 hu
    let p4 := fun hu => cl516 hu
    let p5 := of_not_ne (fun hu => cl110 p3 p4 hu)
    let p6 := fun hu => cl347 hu p5
    let p7 := of_not_ne (fun hu => cl82 p1 hu p6)
    let p8 := fun hu => cl331 hu p7
    let p9 := of_not_ne (fun hu => cl70 a0 p8 hu)
    let p10 := fun hu => cl335 p9 hu
    let p11 := fun hu => cl519 hu p10 p0 a1
    let p12 := fun hu => cl386 p5 hu
    let p13 := of_not_ne (fun hu => cl126 hu p11 p12)
    let p14 := fun hu => cl396 p13 hu
    let p15 := fun hu => cl357 hu a1
    let p16 := fun hu => cl353 hu p5
    let p17 := of_not_ne (fun hu => cl86 p15 hu p16)
    let p18 := fun hu => cl355 p17 hu
    let p19 := of_not_ne (fun hu => cl158 p14 p18 hu)
    let p20 := fun hu => cl371 hu p19
    let p21 := of_not_ne (fun hu => cl98 hu p0 p20)
    let p22 := fun hu => cl366 p21 hu
    let p23 := fun hu => cl381 hu a1
    let p24 := fun hu => cl380 hu p19
    let p25 := of_not_ne (fun hu => cl102 p23 hu p24)
    let p26 := fun hu => cl376 p25 hu
    cl118 p22 p26 p10
  have cl522 : col 31 = 0 → col 42 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl381 hu a1
    let p1 := fun hu => cl396 a0 hu
    let p2 := fun hu => cl357 hu a1
    let p3 := fun hu => cl384 hu a0
    let p4 := fun hu => cl516 hu
    let p5 := of_not_ne (fun hu => cl110 p3 p4 hu)
    let p6 := fun hu => cl353 hu p5
    let p7 := of_not_ne (fun hu => cl86 p2 hu p6)
    let p8 := fun hu => cl355 p7 hu
    let p9 := of_not_ne (fun hu => cl158 p1 p8 hu)
    let p10 := fun hu => cl380 hu p9
    let p11 := of_not_ne (fun hu => cl102 p0 hu p10)
    let p12 := of_not_ne (fun hu => cl521 hu a1)
    let p13 := fun hu => cl333 p12 hu
    let p14 := fun hu => cl411 hu a1
    let p15 := fun hu => cl225 hu p12
    let p16 := fun hu => cl230 hu p5
    let p17 := of_not_ne (fun hu => cl22 p15 hu p16)
    let p18 := fun hu => cl235 p17 hu
    let p19 := of_not_ne (fun hu => cl142 p14 p18 hu)
    let p20 := fun hu => cl389 hu p19
    let p21 := of_not_ne (fun hu => cl118 p13 hu p20)
    cl376 p11 p21
  have cl523 : col 31 = 1 → col 24 ≠ 1 → col 42 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => cl521 hu a2)
    let p1 := fun hu => cl225 hu p0
    let p2 := fun hu => cl402 hu a2
    let p3 := fun hu => cl394 a0 hu
    let p4 := of_not_ne (fun hu => cl130 p2 p3 hu)
    let p5 := fun hu => cl233 hu p4
    let p6 := of_not_ne (fun hu => cl22 p1 hu p5)
    let p7 := fun hu => cl411 hu a2
    let p8 := of_not_ne (fun hu => cl519 a0 hu a1 a2)
    let p9 := fun hu => cl389 p8 hu
    let p10 := of_not_ne (fun hu => cl142 p7 hu p9)
    cl235 p6 p10
  have cl524 : col 31 = 2 → col 42 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => cl381 hu a1
    let p1 := of_not_ne (fun hu => cl521 hu a1)
    let p2 := fun hu => cl225 hu p1
    let p3 := fun hu => cl402 hu a1
    let p4 := fun hu => cl395 a0 hu
    let p5 := of_not_ne (fun hu => cl130 p3 hu p4)
    let p6 := fun hu => cl232 hu p5
    let p7 := of_not_ne (fun hu => cl22 p2 p6 hu)
    let p8 := fun hu => cl401 a0 hu
    let p9 := fun hu => cl497 p7 hu p8
    let p10 := fun hu => cl398 a0 hu
    let p11 := of_not_ne (fun hu => cl158 p9 hu p10)
    let p12 := fun hu => cl379 hu p11
    let p13 := of_not_ne (fun hu => cl102 p0 p12 hu)
    let p14 := fun hu => cl333 p1 hu
    let p15 := fun hu => cl411 hu a1
    let p16 := fun hu => cl236 p7 hu
    let p17 := of_not_ne (fun hu => cl142 p15 hu p16)
    let p18 := fun hu => cl388 hu p17
    let p19 := of_not_ne (fun hu => cl118 p14 p18 hu)
    cl377 p13 p19
  have cl525 : col 42 = 0 → False := fun a0 =>
    let p0 := fun hu => cl411 hu a0
    let p1 := of_not_ne (fun hu => cl521 hu a0)
    let p2 := fun hu => cl225 hu p1
    let p3 := fun hu => cl402 hu a0
    let p4 := fun hu => cl522 hu a0
    let p5 := fun hu => cl524 hu a0
    let p6 := of_not_ne (fun hu => cl126 p4 hu p5)
    let p7 := fun hu => cl394 p6 hu
    let p8 := of_not_ne (fun hu => cl130 p3 p7 hu)
    let p9 := fun hu => cl233 hu p8
    let p10 := of_not_ne (fun hu => cl22 p2 hu p9)
    let p11 := fun hu => cl235 p10 hu
    let p12 := fun hu => cl333 p1 hu
    let p13 := of_not_ne (fun hu => cl523 p6 hu a0)
    let p14 := fun hu => cl367 p13 hu
    let p15 := of_not_ne (fun hu => cl118 p12 p14 hu)
    let p16 := fun hu => cl389 p15 hu
    cl142 p0 p11 p16
  have cl526 : col 42 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl525 hu
    let p1 := fun hu => cl475 hu
    cl170 p0 a0 p1
  have cl528 : col 6 = 1 → False := fun a0 =>
    let p0 := fun hu => cl244 a0 hu
    cl526 p0
  have cl530 : col 20 = 1 → False := fun a0 =>
    let p0 := fun hu => cl349 a0 hu
    cl526 p0
  have cl531 : col 21 = 1 → False := fun a0 =>
    let p0 := fun hu => cl358 a0 hu
    cl526 p0
  have cl532 : col 25 = 1 → False := fun a0 =>
    let p0 := fun hu => cl382 a0 hu
    cl526 p0
  have cl534 : col 35 = 1 → False := fun a0 =>
    let p0 := fun hu => cl412 a0 hu
    cl526 p0
  have cl535 : col 40 = 0 → False := fun a0 =>
    let p0 := fun hu => cl507 a0 hu
    cl526 p0
  have cl536 : col 40 = 2 → False := fun a0 =>
    let p0 := fun hu => cl512 a0 hu
    cl526 p0
  have cl537 : col 40 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl535 hu
    let p1 := fun hu => cl536 hu
    cl162 p0 a0 p1
  have cl540 : col 41 = 1 → False := fun a0 =>
    let p0 := fun hu => cl418 hu a0
    cl537 p0
  have cl541 : col 29 = 2 → col 39 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => cl530 hu
    let p1 := fun hu => cl531 hu
    let p2 := fun hu => cl532 hu
    let p3 := fun hu => cl377 hu a0
    let p4 := of_not_ne (fun hu => cl102 hu p2 p3)
    let p5 := fun hu => cl378 p4 hu
    let p6 := of_not_ne (fun hu => cl158 p5 a1 hu)
    let p7 := fun hu => cl356 hu p6
    let p8 := of_not_ne (fun hu => cl86 hu p1 p7)
    let p9 := fun hu => cl351 p8 hu
    let p10 := fun hu => cl516 hu
    let p11 := of_not_ne (fun hu => cl110 p9 p10 hu)
    let p12 := fun hu => cl347 hu p11
    let p13 := of_not_ne (fun hu => cl82 hu p0 p12)
    let p14 := fun hu => cl330 hu p13
    let p15 := fun hu => cl534 hu
    let p16 := fun hu => cl389 a0 hu
    let p17 := of_not_ne (fun hu => cl142 hu p15 p16)
    let p18 := fun hu => cl234 hu p17
    let p19 := fun hu => cl230 hu p11
    let p20 := of_not_ne (fun hu => cl22 p18 hu p19)
    let p21 := fun hu => cl226 p20 hu
    let p22 := fun hu => cl335 hu a0
    cl70 p14 p21 p22
  have cl542 : col 39 = 2 → col 24 ≠ 1 → col 29 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl371 hu a0
    let p1 := fun hu => cl528 hu
    let p2 := of_not_ne (fun hu => cl514 a1 a2 p0 hu p1)
    let p3 := fun hu => cl330 p2 hu
    let p4 := fun hu => cl530 hu
    let p5 := fun hu => cl531 hu
    let p6 := fun hu => cl356 hu a0
    let p7 := of_not_ne (fun hu => cl86 hu p5 p6)
    let p8 := fun hu => cl351 p7 hu
    let p9 := fun hu => cl516 hu
    let p10 := of_not_ne (fun hu => cl110 p8 p9 hu)
    let p11 := fun hu => cl347 hu p10
    cl82 p3 p4 p11
  have cl543 : col 24 ≠ 1 → col 17 ≠ 1 → col 39 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => cl528 hu
    let p1 := fun hu => cl541 hu a2
    let p2 := fun hu => cl542 hu a0 p1
    let p3 := of_not_ne (fun hu => cl158 hu a2 p2)
    let p4 := fun hu => cl369 hu p3
    let p5 := of_not_ne (fun hu => cl98 p4 a0 hu)
    let p6 := fun hu => cl242 hu p5
    let p7 := of_not_ne (fun hu => cl26 hu p0 p6)
    let p8 := fun hu => cl237 p7 hu
    let p9 := of_not_ne (fun hu => cl70 p8 a1 hu)
    let p10 := fun hu => cl516 hu
    let p11 := fun hu => cl354 hu p3
    let p12 := fun hu => cl531 hu
    let p13 := of_not_ne (fun hu => cl86 p11 p12 hu)
    let p14 := fun hu => cl353 p13 hu
    let p15 := of_not_ne (fun hu => cl110 hu p10 p14)
    let p16 := fun hu => cl345 hu p15
    let p17 := fun hu => cl530 hu
    let p18 := of_not_ne (fun hu => cl82 p16 p17 hu)
    cl332 p9 p18
  have cl544 : col 17 ≠ 1 → col 39 ≠ 1 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => cl543 hu a0 a1)
    let p1 := fun hu => cl367 p0 hu
    let p2 := fun hu => cl541 hu a1
    let p3 := of_not_ne (fun hu => cl118 hu p1 p2)
    let p4 := fun hu => cl375 hu p3
    let p5 := fun hu => cl532 hu
    let p6 := of_not_ne (fun hu => cl102 p4 p5 hu)
    let p7 := fun hu => cl380 p6 hu
    let p8 := of_not_ne (fun hu => cl158 hu a1 p7)
    let p9 := fun hu => cl354 hu p8
    let p10 := fun hu => cl531 hu
    let p11 := of_not_ne (fun hu => cl86 p9 p10 hu)
    let p12 := fun hu => cl530 hu
    let p13 := fun hu => cl333 hu p3
    let p14 := of_not_ne (fun hu => cl70 p13 a0 hu)
    let p15 := fun hu => cl332 p14 hu
    let p16 := of_not_ne (fun hu => cl82 hu p12 p15)
    let p17 := fun hu => cl345 p16 hu
    let p18 := fun hu => cl516 hu
    let p19 := of_not_ne (fun hu => cl110 p17 p18 hu)
    cl353 p11 p19
  have cl545 : col 39 ≠ 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => cl544 hu a0)
    let p1 := fun hu => cl334 p0 hu
    let p2 := fun hu => cl541 hu a0
    let p3 := of_not_ne (fun hu => cl118 hu p1 p2)
    let p4 := fun hu => cl375 hu p3
    let p5 := fun hu => cl532 hu
    let p6 := of_not_ne (fun hu => cl102 p4 p5 hu)
    let p7 := fun hu => cl380 p6 hu
    let p8 := of_not_ne (fun hu => cl158 hu a0 p7)
    let p9 := fun hu => cl354 hu p8
    let p10 := fun hu => cl531 hu
    let p11 := of_not_ne (fun hu => cl86 p9 p10 hu)
    let p12 := fun hu => cl226 hu p0
    let p13 := fun hu => cl387 p3 hu
    let p14 := fun hu => cl534 hu
    let p15 := of_not_ne (fun hu => cl142 p13 p14 hu)
    let p16 := fun hu => cl236 hu p15
    let p17 := of_not_ne (fun hu => cl22 hu p12 p16)
    let p18 := fun hu => cl228 p17 hu
    let p19 := fun hu => cl516 hu
    let p20 := of_not_ne (fun hu => cl110 p18 p19 hu)
    cl353 p11 p20
  have cl548 : col 24 = 1 → False := fun a0 =>
    let p0 := fun hu => cl370 a0 hu
    cl545 p0
  have cl549 : col 31 = 1 → False := fun a0 =>
    let p0 := fun hu => cl397 a0 hu
    cl545 p0
  have cl550 : col 31 = 0 → False := fun a0 =>
    let p0 := fun hu => cl534 hu
    let p1 := fun hu => cl548 hu
    let p2 := fun hu => cl399 a0 hu
    let p3 := fun hu => cl540 hu
    let p4 := of_not_ne (fun hu => cl166 p2 p3 hu)
    let p5 := fun hu => cl374 hu p4
    let p6 := fun hu => cl530 hu
    let p7 := fun hu => cl384 hu a0
    let p8 := fun hu => cl516 hu
    let p9 := of_not_ne (fun hu => cl110 p7 p8 hu)
    let p10 := fun hu => cl347 hu p9
    let p11 := of_not_ne (fun hu => cl82 hu p6 p10)
    let p12 := fun hu => cl330 hu p11
    let p13 := fun hu => cl528 hu
    let p14 := of_not_ne (fun hu => cl514 p1 hu p5 p12 p13)
    let p15 := fun hu => cl389 p14 hu
    let p16 := of_not_ne (fun hu => cl142 hu p0 p15)
    let p17 := fun hu => cl234 hu p16
    let p18 := of_not_ne (fun hu => cl98 hu p1 p5)
    let p19 := fun hu => cl240 hu p18
    let p20 := of_not_ne (fun hu => cl26 p19 p13 hu)
    let p21 := fun hu => cl239 p20 hu
    let p22 := of_not_ne (fun hu => cl70 p12 hu p21)
    let p23 := fun hu => cl226 hu p22
    let p24 := fun hu => cl230 hu p9
    cl22 p17 p23 p24
  have cl551 : col 31 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl550 hu
    let p1 := fun hu => cl549 hu
    cl126 p0 p1 a0
  have cl552 : col 27 = 2 → False := fun a0 =>
    let p0 := fun hu => cl386 a0 hu
    cl551 p0
  have cl554 : col 41 = 2 → False := fun a0 =>
    let p0 := fun hu => cl401 hu a0
    cl551 p0
  have cl555 : col 27 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl516 hu
    let p1 := fun hu => cl552 hu
    cl110 a0 p0 p1
  have cl557 : col 41 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl540 hu
    let p1 := fun hu => cl554 hu
    cl166 a0 p0 p1
  have cl558 : col 5 = 0 → False := fun a0 =>
    let p0 := fun hu => cl228 a0 hu
    cl555 p0
  have cl559 : col 20 = 0 → False := fun a0 =>
    let p0 := fun hu => cl345 a0 hu
    cl555 p0
  have cl561 : col 24 = 0 → False := fun a0 =>
    let p0 := fun hu => cl372 a0 hu
    cl557 p0
  have cl562 : col 20 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl559 hu
    let p1 := fun hu => cl530 hu
    cl82 p0 p1 a0
  have cl564 : col 24 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl561 hu
    let p1 := fun hu => cl548 hu
    cl98 p0 p1 a0
  have cl565 : col 17 = 2 → False := fun a0 =>
    let p0 := fun hu => cl332 a0 hu
    cl562 p0
  have cl566 : col 6 = 2 → False := fun a0 =>
    let p0 := fun hu => cl242 a0 hu
    cl564 p0
  have cl567 : col 29 = 2 → False := fun a0 =>
    let p0 := fun hu => cl368 hu a0
    cl564 p0
  have cl568 : col 6 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl528 hu
    let p1 := fun hu => cl566 hu
    cl26 a0 p0 p1
  have cl569 : col 17 = 0 → False := fun a0 =>
    let p0 := fun hu => cl237 hu a0
    cl568 p0
  have cl570 : col 17 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => cl569 hu
    let p1 := fun hu => cl565 hu
    cl70 p0 a0 p1
  have cl571 : col 5 = 1 → False := fun a0 =>
    let p0 := fun hu => cl226 a0 hu
    cl570 p0
  have cl572 : col 29 = 1 → False := fun a0 =>
    let p0 := fun hu => cl334 hu a0
    cl570 p0
  have cl573 : col 5 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => cl558 hu
    let p1 := fun hu => cl571 hu
    cl22 p0 p1 a0
  have cl574 : col 29 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => cl572 hu
    let p1 := fun hu => cl567 hu
    cl118 a0 p0 p1
  have cl575 : col 35 = 2 → False := fun a0 =>
    let p0 := fun hu => cl236 hu a0
    cl573 p0
  have cl577 : col 35 = 0 → False := fun a0 =>
    let p0 := fun hu => cl387 hu a0
    cl574 p0
  have cl578 : False := 
    let p0 := fun hu => cl577 hu
    let p1 := fun hu => cl534 hu
    let p2 := fun hu => cl575 hu
    cl142 p0 p1 p2
  exact cl578
